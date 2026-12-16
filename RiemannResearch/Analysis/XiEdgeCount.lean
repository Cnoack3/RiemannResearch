import RiemannResearch.Analysis.XiEvenGridCertificate
import RiemannResearch.Analysis.XiEvenGridLayers
import RiemannResearch.Analysis.RealXiPrimeCountBudget
import RiemannResearch.Analysis.XiFirstOrdinatePrimeTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Two rational grids for the full-stream edge bound

The count uses 28 nodes beginning at 14. The signed residual uses 56
nodes beginning at 38. Its multiplier is the square of the last centered
abscissa plus (14128/1000)^2. Each layer shares the order-six differences.
-/

noncomputable section
open Zeta23 Zeta23.XiPrime
open scoped BigOperators ArithmeticFunction
namespace RiemannResearch.Analysis.XiEvenGridCertificate

open ActualZeroReciprocalConstant InterlacedXiKernels RealXiPrimeCountBudget
open IntegerPrimeDirichletTail ShiftedXiPrimeEvaluation XiFirstOrdinatePrimeTest

set_option maxHeartbeats 250000000 in
set_option maxRecDepth 65536 in
theorem edge_count_twenty_eight :
    evenDifference 14 27 <
      18090000 / 10^97 := by
  have h14 := edge_grid_input 6
  have h16 := edge_grid_input 7
  have h18 := edge_grid_input 8
  have h20 := edge_grid_input 9
  have h22 := edge_grid_input 10
  have h24 := edge_grid_input 11
  have h26 := edge_grid_input 12
  have h28 := edge_grid_input 13
  have h30 := edge_grid_input 14
  have h32 := edge_grid_input 15
  have h34 := edge_grid_input 16
  have h36 := edge_grid_input 17
  have h38 := edge_grid_input 18
  have h40 := edge_grid_input 19
  have h42 := edge_grid_input 20
  have h44 := edge_grid_input 21
  have h46 := edge_grid_input 22
  have h48 := edge_grid_input 23
  have h50 := edge_grid_input 24
  have h52 := edge_grid_input 25
  have h54 := edge_grid_input 26
  have h56 := edge_grid_input 27
  have h58 := edge_grid_input 28
  have h60 := edge_grid_input 29
  have h62 := edge_grid_input 30
  have h64 := edge_grid_input 31
  have h66 := edge_grid_input 32
  have h68 := edge_grid_input 33
  norm_num [harmonic, Finset.sum_range_succ] at h14 h16 h18 h20 h22 h24 h26 h28 h30 h32 h34 h36 h38 h40 h42 h44 h46 h48 h50 h52 h54 h56 h58 h60 h62 h64 h66 h68
  have e6_14 := evenDifference_layer 14 0 6
  have e6_16 := evenDifference_layer 16 0 6
  have e6_18 := evenDifference_layer 18 0 6
  have e6_20 := evenDifference_layer 20 0 6
  have e6_22 := evenDifference_layer 22 0 6
  have e6_24 := evenDifference_layer 24 0 6
  have e6_26 := evenDifference_layer 26 0 6
  have e6_28 := evenDifference_layer 28 0 6
  have e6_30 := evenDifference_layer 30 0 6
  have e6_32 := evenDifference_layer 32 0 6
  have e6_34 := evenDifference_layer 34 0 6
  have e6_36 := evenDifference_layer 36 0 6
  have e6_38 := evenDifference_layer 38 0 6
  have e6_40 := evenDifference_layer 40 0 6
  have e6_42 := evenDifference_layer 42 0 6
  have e6_44 := evenDifference_layer 44 0 6
  have e6_46 := evenDifference_layer 46 0 6
  have e6_48 := evenDifference_layer 48 0 6
  have e6_50 := evenDifference_layer 50 0 6
  have e6_52 := evenDifference_layer 52 0 6
  have e6_54 := evenDifference_layer 54 0 6
  have e6_56 := evenDifference_layer 56 0 6
  norm_num [evenLayer, evenGrid, evenDifference_zero, xiReading] at e6_14 e6_16 e6_18 e6_20 e6_22 e6_24 e6_26 e6_28 e6_30 e6_32 e6_34 e6_36 e6_38 e6_40 e6_42 e6_44 e6_46 e6_48 e6_50 e6_52 e6_54 e6_56
  have e12_14 := evenDifference_layer 14 6 6
  have e12_16 := evenDifference_layer 16 6 6
  have e12_18 := evenDifference_layer 18 6 6
  have e12_20 := evenDifference_layer 20 6 6
  have e12_22 := evenDifference_layer 22 6 6
  have e12_24 := evenDifference_layer 24 6 6
  have e12_26 := evenDifference_layer 26 6 6
  have e12_28 := evenDifference_layer 28 6 6
  have e12_30 := evenDifference_layer 30 6 6
  have e12_32 := evenDifference_layer 32 6 6
  have e12_34 := evenDifference_layer 34 6 6
  have e12_36 := evenDifference_layer 36 6 6
  have e12_38 := evenDifference_layer 38 6 6
  have e12_40 := evenDifference_layer 40 6 6
  have e12_42 := evenDifference_layer 42 6 6
  have e12_44 := evenDifference_layer 44 6 6
  norm_num [evenLayer, evenGrid] at e12_14 e12_16 e12_18 e12_20 e12_22 e12_24 e12_26 e12_28 e12_30 e12_32 e12_34 e12_36 e12_38 e12_40 e12_42 e12_44
  have e18_14 := evenDifference_layer 14 12 6
  have e18_16 := evenDifference_layer 16 12 6
  have e18_18 := evenDifference_layer 18 12 6
  have e18_20 := evenDifference_layer 20 12 6
  have e18_22 := evenDifference_layer 22 12 6
  have e18_24 := evenDifference_layer 24 12 6
  have e18_26 := evenDifference_layer 26 12 6
  have e18_28 := evenDifference_layer 28 12 6
  have e18_30 := evenDifference_layer 30 12 6
  have e18_32 := evenDifference_layer 32 12 6
  norm_num [evenLayer, evenGrid] at e18_14 e18_16 e18_18 e18_20 e18_22 e18_24 e18_26 e18_28 e18_30 e18_32
  have e24_14 := evenDifference_layer 14 18 6
  have e24_16 := evenDifference_layer 16 18 6
  have e24_18 := evenDifference_layer 18 18 6
  have e24_20 := evenDifference_layer 20 18 6
  norm_num [evenLayer, evenGrid] at e24_14 e24_16 e24_18 e24_20
  have e27_14 := evenDifference_layer 14 24 3
  norm_num [evenLayer, evenGrid] at e27_14
  linarith only [e6_14, e6_16, e6_18, e6_20, e6_22, e6_24, e6_26, e6_28,
    e6_30, e6_32, e6_34, e6_36, e6_38, e6_40, e6_42, e6_44,
    e6_46, e6_48, e6_50, e6_52, e6_54, e6_56, e12_14, e12_16,
    e12_18, e12_20, e12_22, e12_24, e12_26, e12_28, e12_30, e12_32,
    e12_34, e12_36, e12_38, e12_40, e12_42, e12_44, e18_14, e18_16,
    e18_18, e18_20, e18_22, e18_24, e18_26, e18_28, e18_30, e18_32,
    e24_14, e24_16, e24_18, e24_20, e27_14, h14.2, h16.1, h18.2,
    h20.1, h22.2, h24.1, h26.2, h28.1, h30.2, h32.1, h34.2,
    h36.1, h38.2, h40.1, h42.2, h44.1, h46.2, h48.1, h50.2,
    h52.1, h54.2, h56.1, h58.2, h60.1, h62.2, h64.1, h66.2,
    h68.1, edge_gamma_interval.1, log_pi_lower]

#print axioms edge_count_twenty_eight

end RiemannResearch.Analysis.XiEvenGridCertificate
