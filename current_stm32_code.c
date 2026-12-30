/* USER CODE BEGIN Header */
/**
  ******************************************************************************
  * @file           : main.c
  * @brief          : Main program body
  ******************************************************************************
  * @attention
  *
  * Copyright (c) 2025 STMicroelectronics.
  * All rights reserved.
  *
  * This software is licensed under terms that can be found in the LICENSE file
  * in the root directory of this software component.
  * If no LICENSE file comes with this software, it is provided AS-IS.
  *
  ******************************************************************************
  */
/* USER CODE END Header */
/* Includes ------------------------------------------------------------------*/
#include "main.h"
#include <string.h>
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>  // Add this line for malloc/free
/* Private includes ----------------------------------------------------------*/
/* USER CODE BEGIN Includes */

/* USER CODE END Includes */

/* Private typedef -----------------------------------------------------------*/
/* USER CODE BEGIN PTD */

/* USER CODE END PTD */

/* Private define ------------------------------------------------------------*/
/* USER CODE BEGIN PD */
#define IOUPDATE_HIGH() HAL_GPIO_WritePin(GPIOD, GPIO_PIN_6, GPIO_PIN_SET)
#define IOUPDATE_LOW()  HAL_GPIO_WritePin(GPIOD, GPIO_PIN_6, GPIO_PIN_RESET)
/* USER CODE END PD */

/* Private macro -------------------------------------------------------------*/
/* USER CODE BEGIN PM */

/* USER CODE END PM */

/* Private variables ---------------------------------------------------------*/

TIM_HandleTypeDef htim2;
DMA_HandleTypeDef hdma_tim2_ch1;

UART_HandleTypeDef huart3;
DMA_HandleTypeDef hdma_usart3_tx;

/* USER CODE BEGIN PV */
#define MAX_TIMESTAMPS 16384//8192//1024//4096//
#define GATE_PIN  GPIO_PIN_3//15 //3 is the same as gate, 15 is some added one.
#define GATE_PORT GPIOB

//__attribute__((section(".dtcmram"), aligned(32))) // Place in DTCM
uint32_t tim2_ic_buffer[MAX_TIMESTAMPS];
volatile uint32_t captured_count = 0;
volatile uint8_t gating_active = 0;
volatile uint8_t transmission_in_progress = 0;
volatile uint8_t data_ready_to_clear = 0;

// old kmeans variables
// K-means clustering variables
uint32_t cluster1_center = 1000;  // Initial guess
uint32_t cluster2_center = 2000;  // Initial guess
uint32_t cluster1_sum, cluster2_sum;
uint16_t cluster1_count, cluster2_count;
uint32_t gate1_cluster1_center = 0;
uint32_t gate1_cluster2_center = 0;

#define KM_MAX_ITER        20
#define KM_MAD_K           30   /* outlier gate, in MAD units        */
#define KM_MIN_CLUSTER_PCT  5   /* reject clusters smaller than this */

typedef struct {
    uint32_t center1;
    uint32_t center2;
    uint32_t count1;
    uint32_t count2;
    uint32_t separation;
    uint32_t trimmed;       /* points discarded as outliers */
    uint8_t  iterations;
    uint8_t  valid;         /* 0 = do not trust the centers */
} kmedians_result_t;

/* USER CODE END PV */

/* Private function prototypes -----------------------------------------------*/
void SystemClock_Config(void);
static void MPU_Config(void);
static void MX_GPIO_Init(void);
static void MX_DMA_Init(void);
static void MX_USART3_UART_Init(void);
static void MX_TIM2_Init(void);
/* USER CODE BEGIN PFP */

/* ---- helpers ---------------------------------------------------- */

static uint32_t abs_diff(uint32_t a, uint32_t b){
    return (a > b) ? (a - b) : (b - a);
}

/* Overflow-safe midpoint of two uint32_t. */
static uint32_t midpoint(uint32_t a, uint32_t b){
    return (a < b) ? a + (b - a) / 2 : b + (a - b) / 2;
}

/* Median of the already-sorted half-open range [lo, hi). */
static uint32_t median_sorted(const uint32_t *a, uint32_t lo, uint32_t hi)
{
    uint32_t len = hi - lo;
    uint32_t mid = lo + len / 2;
    if (len & 1u) return a[mid];
    return midpoint(a[mid - 1], a[mid]);
}

/* First index in [lo, hi) whose value is >= key; hi if none. */
static uint32_t lower_bound(const uint32_t *a, uint32_t lo,
                           uint32_t hi, uint32_t key){
    while (lo < hi) {
        uint32_t mid = lo + (hi - lo) / 2;
        if (a[mid] < key) lo = mid + 1;
        else              hi = mid;
    }
    return lo;
}

/*
 * MAD of sorted data, using no extra memory.
 * Deviations from the median fall as you walk left and rise as you walk
 * right, so a two-pointer merge outward from the centre visits them in
 * ascending order. The (n/2)-th one popped is the MAD.
 */
static uint32_t mad_sorted(const uint32_t *a, uint32_t n, uint32_t med){
    int32_t  l = (int32_t)(n / 2);
    uint32_t r = n / 2;
    uint32_t target = n / 2;
    uint32_t dev = 0;

    for (uint32_t taken = 0; taken <= target; taken++) {
        uint32_t dl = (l >= 0) ? abs_diff(a[l], med) : UINT32_MAX;
        uint32_t dr = (r < n)  ? abs_diff(a[r], med) : UINT32_MAX;
        if (dl == UINT32_MAX && dr == UINT32_MAX) break;
        if (dl <= dr) { dev = dl; l--; }
        else          { dev = dr; r++; }
    }
    return dev;
}

/* ---- main routine ----------------------------------------------- */

/*
 * NOTE: this sorts `data` in place. Pass a copy if the original arrival
 * order must be preserved.
 */

void perform_kmedians_clustering(uint32_t *data, uint32_t count,
                                 kmedians_result_t *res){
    if (!data || !res) return;

    res->center1 = res->center2 = 0;
    res->count1  = res->count2  = 0;
    res->separation = 0;
    res->trimmed    = 0;
    res->iterations = 0;
    res->valid      = 0;

    if (count < 8) return;              /* too few points to cluster */

    /* --- 1. trim outliers (MAD gate) ---------------------------- */
    uint32_t lo = 0, hi = count;        /* half-open working window  */
    uint32_t med = median_sorted(data, 0, count);
    uint32_t mad = mad_sorted(data, count, med);

    if (mad > 0) {
        uint32_t thr = (mad > UINT32_MAX / KM_MAD_K)
                     ? UINT32_MAX : KM_MAD_K * mad;
        uint32_t low  = (med > thr) ? med - thr : 0;
        uint32_t high = (med > UINT32_MAX - thr) ? UINT32_MAX : med + thr;

        lo = lower_bound(data, 0, count, low);
        hi = lower_bound(data, 0, count, high + 1);
    }
    /* mad == 0 means >half the samples are identical: keep everything
       rather than discarding all but one value. Check timer resolution
       if this happens. */

    uint32_t n = hi - lo;
    res->trimmed = count - n;
    if (n < 8) return;

    /* --- 2. seed from the data, not from magic constants --------- */
    uint32_t c1 = data[lo + n / 4];
    uint32_t c2 = data[lo + (3 * n) / 4];
    if (c1 == c2) return;               /* degenerate: single value  */

    /* --- 3. Lloyd iterations ------------------------------------ */
    uint32_t split = lo;
    uint8_t  iter;

    for (iter = 0; iter < KM_MAX_ITER; iter++) {
        /* Sorted data => assignment is a single cut at the midpoint. */
        uint32_t boundary = midpoint(c1, c2);
        split = lower_bound(data, lo, hi, boundary);

        /* Empty cluster: seeds collapsed. Bail rather than pretend we
           converged, which is what the original code did. */
        if (split == lo || split == hi) return;

        uint32_t n1 = median_sorted(data, lo, split);
        uint32_t n2 = median_sorted(data, split, hi);

        if (n1 == c1 && n2 == c2) { c1 = n1; c2 = n2; break; }
        c1 = n1;
        c2 = n2;
    }

    /* --- 4. validate before reporting --------------------------- */
    res->count1     = split - lo;
    res->count2     = hi - split;
    res->center1    = c1;
    res->center2    = c2;
    res->separation = abs_diff(c2, c1);
    res->iterations = iter;

    uint32_t floor_n = (n * KM_MIN_CLUSTER_PCT) / 100;
    if (floor_n < 2) floor_n = 2;
    res->valid = (res->count1 >= floor_n && res->count2 >= floor_n);
}

// old kmedians, without MAD and inefficient clustering
//void perform_kmedians_clustering(uint32_t* data, uint32_t count, kmedians_result_t* res) {
//    res->center1 = res->center2 = 0;
//    res->count1  = res->count2  = 0;
//    res->separation = 0;
//    res->trimmed    = 0;
//    res->iterations = 0;
//    res->valid      = 0;
//
//    uint32_t cluster1_center = data[count / 4];  // Initial guess
//    uint32_t cluster2_center = data[3 * count / 4];  // Initial guess
//
//    uint8_t changed;
//    uint32_t new_cluster1, new_cluster2;
//    uint32_t* cluster1_data = malloc(count * sizeof(uint32_t));  // Store cluster assignments
//    uint32_t* cluster2_data = malloc(count * sizeof(uint32_t));
//    uint32_t cluster1_idx, cluster2_idx;
//
//    if (!cluster1_data || !cluster2_data) {
//        if (cluster1_data) free(cluster1_data);
//        if (cluster2_data) free(cluster2_data);
//        return;
//    }
//
//    // Perform up to 10 iterations
//    for (uint8_t iter = 0; iter < 10; iter++) {
//        cluster1_idx = 0;
//        cluster2_idx = 0;
//
//        // Assign each point to nearest cluster
//        for (uint32_t i = 0; i < count; i++) {
//            uint32_t diff1 = (data[i] > cluster1_center) ? (data[i] - cluster1_center) : (cluster1_center - data[i]);
//            uint32_t diff2 = (data[i] > cluster2_center) ? (data[i] - cluster2_center) : (cluster2_center - data[i]);
//
//            if (diff1 < diff2) {
//                cluster1_data[cluster1_idx++] = data[i];
//            } else {
//                cluster2_data[cluster2_idx++] = data[i];
//            }
//        }
//
//        // Calculate new centers using median
//        new_cluster1 = (cluster1_idx > 0) ? median_sorted(cluster1_data, 0, cluster1_idx) : cluster1_center;
//        new_cluster2 = (cluster2_idx > 0) ? median_sorted(cluster2_data, 0, cluster2_idx) : cluster2_center;
//
//        // Check for convergence
//        changed = (new_cluster1 != cluster1_center) || (new_cluster2 != cluster2_center);
//        cluster1_center = new_cluster1;
//        cluster2_center = new_cluster2;
//
//        if (!changed) break;
//    }
//    res->center1    = cluster1_center;
//    res->center2    = cluster2_center;
//
//    free(cluster1_data);
//    free(cluster2_data);
//}

// old kmeans algorithm
//void perform_kmeans_clustering(uint32_t* data, uint32_t count) {
//    // Default fallbacks (adjust based on your expected range)
//    uint32_t default_cluster1 = 1000;
//    uint32_t default_cluster2 = 2000;
//
//    // Step 1: Find min, max, and midpoint of the dataset
//    uint32_t min_val = UINT32_MAX;
//    uint32_t max_val = 0;
//    uint32_t sum = 0;
//
//    for (uint32_t i = 0; i < count; i++) {
//        if (data[i] < min_val) min_val = data[i];
//        if (data[i] > max_val) max_val = data[i];
//        sum += data[i];
//    }
//
//    // Step 2: Initialize clusters
//    // If the dataset is too small or clustered, use defaults
//    if (count < 20 || (max_val - min_val) < 10) {
//        cluster1_center = default_cluster1;
//        cluster2_center = default_cluster2;
//    }
//    else {
//        // Initialize clusters at min + 25% range and max - 25% range
////        uint32_t range = max_val - min_val;
//        cluster1_center = min_val; //+ (range / 4);  // 25% from min
//        cluster2_center = max_val; //- (range / 4);  // 25% from max
//    }
//
//    // Step 3: Run k-means iterations (same as before)
//    uint8_t changed;
//    uint32_t new_cluster1, new_cluster2;
//
//    for (uint8_t iter = 0; iter < 20; iter++) {
//        cluster1_sum = 0;
//        cluster2_sum = 0;
//        cluster1_count = 0;
//        cluster2_count = 0;
//
//        // Assign points to nearest cluster
//        for (uint32_t i = 0; i < count; i++) {
//            uint32_t diff1 = abs(data[i] - cluster1_center);
//            uint32_t diff2 = abs(data[i] - cluster2_center);
//
//            if (diff1 < diff2) {
//                cluster1_sum += data[i];
//                cluster1_count++;
//            } else {
//                cluster2_sum += data[i];
//                cluster2_count++;
//            }
//        }
//
//        // Update centers
//        new_cluster1 = (cluster1_count > 0) ? (cluster1_sum / cluster1_count) : cluster1_center;
//        new_cluster2 = (cluster2_count > 0) ? (cluster2_sum / cluster2_count) : cluster2_center;
//
//        // Check for convergence
//        changed = (new_cluster1 != cluster1_center) || (new_cluster2 != cluster2_center);
//        cluster1_center = new_cluster1;
//        cluster2_center = new_cluster2;
//
//        if (!changed) break;
//    }
//
//    // Step 4: Post-processing
//    // Ensure clusters are sufficiently separated (adjust threshold as needed)
//    uint32_t separation_threshold = 50;  // Minimum separation in ticks
//
//    if (abs(cluster1_center - cluster2_center) < separation_threshold) {
//        // If clusters are too close, fall back to min/max
//        cluster1_center = min_val;
//        cluster2_center = max_val;
//    }
//}
/* USER CODE END PFP */

/* Private user code ---------------------------------------------------------*/
/* USER CODE BEGIN 0 */
void IOUpdate() {
    IOUPDATE_HIGH();
    HAL_Delay(1);
    IOUPDATE_LOW();
}
/* USER CODE END 0 */

/**
  * @brief  The application entry point.
  * @retval int
  */
int main(void)
{

  /* USER CODE BEGIN 1 */

  /* USER CODE END 1 */

  /* MPU Configuration--------------------------------------------------------*/
  MPU_Config();

  /* MCU Configuration--------------------------------------------------------*/

  /* Reset of all peripherals, Initializes the Flash interface and the Systick. */
  HAL_Init();

  /* USER CODE BEGIN Init */

  /* USER CODE END Init */

  /* Configure the system clock */
  SystemClock_Config();

  /* USER CODE BEGIN SysInit */

  /* USER CODE END SysInit */

  /* Initialize all configured peripherals */
  MX_GPIO_Init();
  MX_DMA_Init();
  MX_USART3_UART_Init();
  MX_TIM2_Init();
  /* USER CODE BEGIN 2 */

  /* USER CODE END 2 */

  /* Infinite loop */
  /* USER CODE BEGIN WHILE */
  while (1)
  {
      GPIO_PinState gate_state = HAL_GPIO_ReadPin(GATE_PORT, GATE_PIN);

      if (gate_state == GPIO_PIN_SET && !gating_active)
      {
          data_ready_to_clear = 0;
          gating_active = 1;
          HAL_GPIO_WritePin(GPIOB, LED_GREEN_Pin, GPIO_PIN_SET); // LED on

          //reset the timer
          __HAL_TIM_SET_COUNTER(&htim2, 0);
          //start capture
          IOUPDATE_HIGH();		// oscilloscope: to indicate start of capture
          HAL_TIM_IC_Start_DMA(&htim2, TIM_CHANNEL_1, (uint32_t*)tim2_ic_buffer, MAX_TIMESTAMPS);
      }
      else if (gate_state == GPIO_PIN_RESET && gating_active) {
          gating_active = 0;
          HAL_GPIO_WritePin(GPIOB, LED_GREEN_Pin, GPIO_PIN_RESET);

          HAL_TIM_IC_Stop_DMA(&htim2, TIM_CHANNEL_1);
          IOUPDATE_LOW();		// oscilloscope: to indicate end of capture

          captured_count = MAX_TIMESTAMPS - __HAL_DMA_GET_COUNTER(htim2.hdma[TIM_DMA_ID_CC1]);

          kmedians_result_t r;
          perform_kmedians_clustering(tim2_ic_buffer, captured_count, &r);

//          // old: kmeans
//          perform_kmeans_clustering(tim2_ic_buffer, captured_count);
//          gate1_cluster1_center = cluster1_center;
//          gate1_cluster2_center = cluster2_center;

          IOUpdate();		// oscilloscope: to indicate processing time

          // Send the number of timestamps (4 bytes)
          transmission_in_progress = 1;
          HAL_UART_Transmit_DMA(&huart3, (uint8_t*)&captured_count, sizeof(uint32_t));
          while (transmission_in_progress) {
              __NOP();
          }

          // Send cluster data - now includes validity flag
          // Format: center1 (4), center2 (4), separation (4), valid_flag (1)
          uint8_t cluster_data[13];  // 3 uint32_t (12 bytes) + 1 uint8_t (1 byte)
          uint8_t valid_flag = r.valid;  // 0 or 1

          // Pack the data
          memcpy(cluster_data, &r.center1, 4);
          memcpy(cluster_data + 4, &r.center2, 4);
          memcpy(cluster_data + 8, &r.separation, 4);
          cluster_data[12] = valid_flag;

          transmission_in_progress = 1;
          HAL_UART_Transmit_DMA(&huart3, cluster_data, 13);  // 13 bytes total
          while (transmission_in_progress) {
              __NOP();
          }

//          // Send cluster centers (8 bytes), kmedians no MAD and old clustering
//          uint8_t cluster_data[8];
//          memcpy(cluster_data, &r.center1, 4);
//          memcpy(cluster_data + 4, &r.center2, 4);
//          transmission_in_progress = 1;
//          HAL_UART_Transmit_DMA(&huart3, cluster_data, 8);
//			while (transmission_in_progress) {
//				__NOP();
//			}

//          // Send cluster centers (8 bytes), kmeans
//          uint8_t cluster_data[8];
//          memcpy(cluster_data, &gate1_cluster1_center, 4);
//          memcpy(cluster_data + 4, &gate1_cluster2_center, 4);
//          transmission_in_progress = 1;
//          HAL_UART_Transmit_DMA(&huart3, cluster_data, 8);
//			while (transmission_in_progress) {
//				__NOP();
//			}

          // Send timestamp data
          transmission_in_progress = 1;
          HAL_UART_Transmit_DMA(&huart3, (uint8_t*)tim2_ic_buffer, captured_count * sizeof(uint32_t));
          while (transmission_in_progress) {
              __NOP();
          }

          // Send stopword (0xFFFFFFFF)
          uint32_t stopword = 0xFFFFFFFF;
          transmission_in_progress = 1;
          HAL_UART_Transmit_DMA(&huart3, (uint8_t*)&stopword, sizeof(uint32_t));
          while (transmission_in_progress) {
              __NOP();
          }

          IOUpdate();		// oscilloscope: to indicate transmission time

          data_ready_to_clear = 1;
          memset(tim2_ic_buffer, 0, sizeof(tim2_ic_buffer));
      }
  }
  /* USER CODE END 3 */
}

/**
  * @brief System Clock Configuration
  * @retval None
  */
void SystemClock_Config(void)
{
  RCC_OscInitTypeDef RCC_OscInitStruct = {0};
  RCC_ClkInitTypeDef RCC_ClkInitStruct = {0};

  /** Supply configuration update enable
  */
  HAL_PWREx_ConfigSupply(PWR_LDO_SUPPLY);

  /** Configure the main internal regulator output voltage
  */
  __HAL_PWR_VOLTAGESCALING_CONFIG(PWR_REGULATOR_VOLTAGE_SCALE0);

  while(!__HAL_PWR_GET_FLAG(PWR_FLAG_VOSRDY)) {}

  /** Initializes the RCC Oscillators according to the specified parameters
  * in the RCC_OscInitTypeDef structure.
  */
  RCC_OscInitStruct.OscillatorType = RCC_OSCILLATORTYPE_HSI;
  RCC_OscInitStruct.HSIState = RCC_HSI_DIV1;
  RCC_OscInitStruct.HSICalibrationValue = 64;
  RCC_OscInitStruct.PLL.PLLState = RCC_PLL_ON;
  RCC_OscInitStruct.PLL.PLLSource = RCC_PLLSOURCE_HSI;
  RCC_OscInitStruct.PLL.PLLM = 4;
  RCC_OscInitStruct.PLL.PLLN = 34;
  RCC_OscInitStruct.PLL.PLLP = 1;
  RCC_OscInitStruct.PLL.PLLQ = 4;
  RCC_OscInitStruct.PLL.PLLR = 2;
  RCC_OscInitStruct.PLL.PLLRGE = RCC_PLL1VCIRANGE_3;
  RCC_OscInitStruct.PLL.PLLVCOSEL = RCC_PLL1VCOWIDE;
  RCC_OscInitStruct.PLL.PLLFRACN = 3072;
  if (HAL_RCC_OscConfig(&RCC_OscInitStruct) != HAL_OK)
  {
    Error_Handler();
  }

  /** Initializes the CPU, AHB and APB buses clocks
  */
  RCC_ClkInitStruct.ClockType = RCC_CLOCKTYPE_HCLK|RCC_CLOCKTYPE_SYSCLK
                              |RCC_CLOCKTYPE_PCLK1|RCC_CLOCKTYPE_PCLK2
                              |RCC_CLOCKTYPE_D3PCLK1|RCC_CLOCKTYPE_D1PCLK1;
  RCC_ClkInitStruct.SYSCLKSource = RCC_SYSCLKSOURCE_PLLCLK;
  RCC_ClkInitStruct.SYSCLKDivider = RCC_SYSCLK_DIV1;
  RCC_ClkInitStruct.AHBCLKDivider = RCC_HCLK_DIV2;
  RCC_ClkInitStruct.APB3CLKDivider = RCC_APB3_DIV2;
  RCC_ClkInitStruct.APB1CLKDivider = RCC_APB1_DIV2;
  RCC_ClkInitStruct.APB2CLKDivider = RCC_APB2_DIV2;
  RCC_ClkInitStruct.APB4CLKDivider = RCC_APB4_DIV2;

  if (HAL_RCC_ClockConfig(&RCC_ClkInitStruct, FLASH_LATENCY_3) != HAL_OK)
  {
    Error_Handler();
  }
}

/**
  * @brief TIM2 Initialization Function
  * @param None
  * @retval None
  */
static void MX_TIM2_Init(void)
{

  /* USER CODE BEGIN TIM2_Init 0 */

  /* USER CODE END TIM2_Init 0 */

  TIM_SlaveConfigTypeDef sSlaveConfig = {0};
  TIM_MasterConfigTypeDef sMasterConfig = {0};
  TIM_IC_InitTypeDef sConfigIC = {0};

  /* USER CODE BEGIN TIM2_Init 1 */

  /* USER CODE END TIM2_Init 1 */
  htim2.Instance = TIM2;
  htim2.Init.Prescaler = 0;
  htim2.Init.CounterMode = TIM_COUNTERMODE_UP;
  htim2.Init.Period = 4294967295;
  htim2.Init.ClockDivision = TIM_CLOCKDIVISION_DIV1;
  htim2.Init.AutoReloadPreload = TIM_AUTORELOAD_PRELOAD_DISABLE;
  if (HAL_TIM_Base_Init(&htim2) != HAL_OK)
  {
    Error_Handler();
  }
  if (HAL_TIM_IC_Init(&htim2) != HAL_OK)
  {
    Error_Handler();
  }
  sSlaveConfig.SlaveMode = TIM_SLAVEMODE_GATED;
  sSlaveConfig.InputTrigger = TIM_TS_TI2FP2;
  sSlaveConfig.TriggerPolarity = TIM_INPUTCHANNELPOLARITY_RISING;
  sSlaveConfig.TriggerFilter = 0;
  if (HAL_TIM_SlaveConfigSynchro(&htim2, &sSlaveConfig) != HAL_OK)
  {
    Error_Handler();
  }
  sMasterConfig.MasterOutputTrigger = TIM_TRGO_RESET;
  sMasterConfig.MasterSlaveMode = TIM_MASTERSLAVEMODE_DISABLE;
  if (HAL_TIMEx_MasterConfigSynchronization(&htim2, &sMasterConfig) != HAL_OK)
  {
    Error_Handler();
  }
  sConfigIC.ICPolarity = TIM_INPUTCHANNELPOLARITY_RISING;
  sConfigIC.ICSelection = TIM_ICSELECTION_DIRECTTI;
  sConfigIC.ICPrescaler = TIM_ICPSC_DIV1;
  sConfigIC.ICFilter = 0;
  if (HAL_TIM_IC_ConfigChannel(&htim2, &sConfigIC, TIM_CHANNEL_1) != HAL_OK)
  {
    Error_Handler();
  }
  sConfigIC.ICSelection = TIM_ICSELECTION_INDIRECTTI;
  if (HAL_TIM_IC_ConfigChannel(&htim2, &sConfigIC, TIM_CHANNEL_2) != HAL_OK)
  {
    Error_Handler();
  }
  /* USER CODE BEGIN TIM2_Init 2 */

  /* USER CODE END TIM2_Init 2 */

}

/**
  * @brief USART3 Initialization Function
  * @param None
  * @retval None
  */
static void MX_USART3_UART_Init(void)
{

  /* USER CODE BEGIN USART3_Init 0 */

  /* USER CODE END USART3_Init 0 */

  /* USER CODE BEGIN USART3_Init 1 */

  /* USER CODE END USART3_Init 1 */
  huart3.Instance = USART3;
  huart3.Init.BaudRate = 921600;
  huart3.Init.WordLength = UART_WORDLENGTH_8B;
  huart3.Init.StopBits = UART_STOPBITS_1;
  huart3.Init.Parity = UART_PARITY_NONE;
  huart3.Init.Mode = UART_MODE_TX_RX;
  huart3.Init.HwFlowCtl = UART_HWCONTROL_NONE;
  huart3.Init.OverSampling = UART_OVERSAMPLING_16;
  huart3.Init.OneBitSampling = UART_ONE_BIT_SAMPLE_DISABLE;
  huart3.Init.ClockPrescaler = UART_PRESCALER_DIV1;
  huart3.AdvancedInit.AdvFeatureInit = UART_ADVFEATURE_NO_INIT;
  if (HAL_UART_Init(&huart3) != HAL_OK)
  {
    Error_Handler();
  }
  if (HAL_UARTEx_SetTxFifoThreshold(&huart3, UART_TXFIFO_THRESHOLD_1_8) != HAL_OK)
  {
    Error_Handler();
  }
  if (HAL_UARTEx_SetRxFifoThreshold(&huart3, UART_RXFIFO_THRESHOLD_1_8) != HAL_OK)
  {
    Error_Handler();
  }
  if (HAL_UARTEx_DisableFifoMode(&huart3) != HAL_OK)
  {
    Error_Handler();
  }
  /* USER CODE BEGIN USART3_Init 2 */

  /* USER CODE END USART3_Init 2 */

}

/**
  * Enable DMA controller clock
  */
static void MX_DMA_Init(void)
{

  /* DMA controller clock enable */
  __HAL_RCC_DMA1_CLK_ENABLE();

  /* DMA interrupt init */
  /* DMA1_Stream0_IRQn interrupt configuration */
  HAL_NVIC_SetPriority(DMA1_Stream0_IRQn, 0, 0);
  HAL_NVIC_EnableIRQ(DMA1_Stream0_IRQn);
  /* DMA1_Stream1_IRQn interrupt configuration */
  HAL_NVIC_SetPriority(DMA1_Stream1_IRQn, 0, 0);
  HAL_NVIC_EnableIRQ(DMA1_Stream1_IRQn);

}

/**
  * @brief GPIO Initialization Function
  * @param None
  * @retval None
  */
static void MX_GPIO_Init(void)
{
  GPIO_InitTypeDef GPIO_InitStruct = {0};
  /* USER CODE BEGIN MX_GPIO_Init_1 */

  /* USER CODE END MX_GPIO_Init_1 */

  /* GPIO Ports Clock Enable */
  __HAL_RCC_GPIOC_CLK_ENABLE();
  __HAL_RCC_GPIOA_CLK_ENABLE();
  __HAL_RCC_GPIOB_CLK_ENABLE();
  __HAL_RCC_GPIOD_CLK_ENABLE();
  __HAL_RCC_GPIOE_CLK_ENABLE();

  /*Configure GPIO pin Output Level */
  HAL_GPIO_WritePin(GPIOB, LED_GREEN_Pin|LED_RED_Pin, GPIO_PIN_RESET);

  /*Configure GPIO pin Output Level */
  HAL_GPIO_WritePin(LED_YELLOW_GPIO_Port, LED_YELLOW_Pin, GPIO_PIN_RESET);

  /*Configure GPIO pin : B1_Pin */
  GPIO_InitStruct.Pin = B1_Pin;
  GPIO_InitStruct.Mode = GPIO_MODE_INPUT;
  GPIO_InitStruct.Pull = GPIO_NOPULL;
  HAL_GPIO_Init(B1_GPIO_Port, &GPIO_InitStruct);

  /*Configure GPIO pins : LED_GREEN_Pin LED_RED_Pin */
  GPIO_InitStruct.Pin = LED_GREEN_Pin|LED_RED_Pin;
  GPIO_InitStruct.Mode = GPIO_MODE_OUTPUT_PP;
  GPIO_InitStruct.Pull = GPIO_NOPULL;
  GPIO_InitStruct.Speed = GPIO_SPEED_FREQ_LOW;
  HAL_GPIO_Init(GPIOB, &GPIO_InitStruct);

  /*Configure GPIO pin : PB3 */
  GPIO_InitStruct.Pin = GPIO_PIN_3;
  GPIO_InitStruct.Mode = GPIO_MODE_INPUT;
  GPIO_InitStruct.Pull = GPIO_NOPULL;
  HAL_GPIO_Init(GPIOB, &GPIO_InitStruct);

  /*Configure GPIO pins : PD6 */
  GPIO_InitStruct.Pin = GPIO_PIN_6;
  GPIO_InitStruct.Mode = GPIO_MODE_OUTPUT_PP;
  GPIO_InitStruct.Pull = GPIO_NOPULL;
  GPIO_InitStruct.Speed = GPIO_SPEED_FREQ_LOW;
  HAL_GPIO_Init(GPIOD, &GPIO_InitStruct);

  /*Configure GPIO pin : LED_YELLOW_Pin */
  GPIO_InitStruct.Pin = LED_YELLOW_Pin;
  GPIO_InitStruct.Mode = GPIO_MODE_OUTPUT_PP;
  GPIO_InitStruct.Pull = GPIO_NOPULL;
  GPIO_InitStruct.Speed = GPIO_SPEED_FREQ_LOW;
  HAL_GPIO_Init(LED_YELLOW_GPIO_Port, &GPIO_InitStruct);

  /* USER CODE BEGIN MX_GPIO_Init_2 */

  /* USER CODE END MX_GPIO_Init_2 */
}

/* USER CODE BEGIN 4 */
void HAL_UART_TxCpltCallback(UART_HandleTypeDef *huart)
{
    if (huart == &huart3)
    {
        transmission_in_progress = 0;
        if (data_ready_to_clear == 1){
            memset(tim2_ic_buffer, 0, sizeof(tim2_ic_buffer));
            captured_count = 0;
        }
    }
}

/* USER CODE END 4 */

 /* MPU Configuration */

void MPU_Config(void)
{
  MPU_Region_InitTypeDef MPU_InitStruct = {0};

  /* Disables the MPU */
  HAL_MPU_Disable();

  /** Initializes and configures the Region and the memory to be protected
  */
  MPU_InitStruct.Enable = MPU_REGION_ENABLE;
  MPU_InitStruct.Number = MPU_REGION_NUMBER0;
  MPU_InitStruct.BaseAddress = 0x0;
  MPU_InitStruct.Size = MPU_REGION_SIZE_4GB;
  MPU_InitStruct.SubRegionDisable = 0x87;
  MPU_InitStruct.TypeExtField = MPU_TEX_LEVEL0;
  MPU_InitStruct.AccessPermission = MPU_REGION_NO_ACCESS;
  MPU_InitStruct.DisableExec = MPU_INSTRUCTION_ACCESS_DISABLE;
  MPU_InitStruct.IsShareable = MPU_ACCESS_SHAREABLE;
  MPU_InitStruct.IsCacheable = MPU_ACCESS_NOT_CACHEABLE;
  MPU_InitStruct.IsBufferable = MPU_ACCESS_NOT_BUFFERABLE;

  HAL_MPU_ConfigRegion(&MPU_InitStruct);
  /* Enables the MPU */
  HAL_MPU_Enable(MPU_PRIVILEGED_DEFAULT);

}

/**
  * @brief  This function is executed in case of error occurrence.
  * @retval None
  */
void Error_Handler(void)
{
  /* USER CODE BEGIN Error_Handler_Debug */
  /* User can add his own implementation to report the HAL error return state */
  __disable_irq();
  while (1)
  {
  }
  /* USER CODE END Error_Handler_Debug */
}

#ifdef  USE_FULL_ASSERT
/**
  * @brief  Reports the name of the source file and the source line number
  *         where the assert_param error has occurred.
  * @param  file: pointer to the source file name
  * @param  line: assert_param error line source number
  * @retval None
  */
void assert_failed(uint8_t *file, uint32_t line)
{
  /* USER CODE BEGIN 6 */
  /* User can add his own implementation to report the file name and line number,
     ex: printf("Wrong parameters value: file %s on line %d\r\n", file, line) */
  /* USER CODE END 6 */
}
#endif /* USE_FULL_ASSERT */
