import RiemannResearch.Analysis.XiEvenGridCertificate
import RiemannResearch.Analysis.XiEvenGridLayers
import RiemannResearch.Analysis.RealXiPrimeCountBudget
import RiemannResearch.Analysis.XiFirstOrdinatePrimeTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A negative cubic reading from 44 even nodes

The numerator in the squared ordinate has roots 14.12², 14.36², 22.1².
All three coefficients after the leading term use the Newton basis
from the last three nodes. The shared gamma and log pi constants are
kept until the final signed combination, as in XiEdgeResidual.
-/

noncomputable section
open Zeta23 Zeta23.XiPrime
open scoped BigOperators ArithmeticFunction
namespace RiemannResearch.Analysis.XiEvenGridCertificate

open ActualZeroReciprocalConstant InterlacedXiKernels RealXiPrimeCountBudget
open IntegerPrimeDirichletTail ShiftedXiPrimeEvaluation XiFirstOrdinatePrimeTest

set_option maxHeartbeats 850000000 in
set_option maxRecDepth 65536 in
theorem cubic_negative :
    evenDifference 20 40 - (4129843 / 125) * evenDifference 20 41 +
      (2360194086432589 / 6250000) * evenDifference 20 42 -
      (466336084282000941037 / 312500000) * evenDifference 20 43 < 0 := by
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
  have h70 := edge_grid_input 34
  have h72 := edge_grid_input 35
  have h74 := edge_grid_input 36
  have h76 := edge_grid_input 37
  have h78 := edge_grid_input 38
  have h80 := edge_grid_input 39
  have h82 := edge_grid_input 40
  have h84 := edge_grid_input 41
  have h86 := edge_grid_input 42
  have h88 := edge_grid_input 43
  have h90 := edge_grid_input 44
  have h92 := edge_grid_input 45
  have h94 := edge_grid_input 46
  have h96 := edge_grid_input 47
  have h98 := edge_grid_input 48
  have h100 := edge_grid_input 49
  have h102 := edge_grid_input 50
  have h104 := edge_grid_input 51
  have h106 := edge_grid_input 52
  norm_num [harmonic, Finset.sum_range_succ] at h20 h22 h24 h26 h28 h30 h32 h34 h36 h38 h40 h42 h44 h46 h48 h50 h52 h54 h56 h58 h60 h62 h64 h66 h68 h70 h72 h74 h76 h78 h80 h82 h84 h86 h88 h90 h92 h94 h96 h98 h100 h102 h104 h106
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
  have e6_58 := evenDifference_layer 58 0 6
  have e6_60 := evenDifference_layer 60 0 6
  have e6_62 := evenDifference_layer 62 0 6
  have e6_64 := evenDifference_layer 64 0 6
  have e6_66 := evenDifference_layer 66 0 6
  have e6_68 := evenDifference_layer 68 0 6
  have e6_70 := evenDifference_layer 70 0 6
  have e6_72 := evenDifference_layer 72 0 6
  have e6_74 := evenDifference_layer 74 0 6
  have e6_76 := evenDifference_layer 76 0 6
  have e6_78 := evenDifference_layer 78 0 6
  have e6_80 := evenDifference_layer 80 0 6
  have e6_82 := evenDifference_layer 82 0 6
  have e6_84 := evenDifference_layer 84 0 6
  have e6_86 := evenDifference_layer 86 0 6
  have e6_88 := evenDifference_layer 88 0 6
  have e6_90 := evenDifference_layer 90 0 6
  have e6_92 := evenDifference_layer 92 0 6
  have e6_94 := evenDifference_layer 94 0 6
  norm_num [evenLayer, evenGrid, evenDifference_zero, xiReading] at e6_20 e6_22 e6_24 e6_26 e6_28 e6_30 e6_32 e6_34 e6_36 e6_38 e6_40 e6_42 e6_44 e6_46 e6_48 e6_50 e6_52 e6_54 e6_56 e6_58 e6_60 e6_62 e6_64 e6_66 e6_68 e6_70 e6_72 e6_74 e6_76 e6_78 e6_80 e6_82 e6_84 e6_86 e6_88 e6_90 e6_92 e6_94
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
  have e12_46 := evenDifference_layer 46 6 6
  have e12_48 := evenDifference_layer 48 6 6
  have e12_50 := evenDifference_layer 50 6 6
  have e12_52 := evenDifference_layer 52 6 6
  have e12_54 := evenDifference_layer 54 6 6
  have e12_56 := evenDifference_layer 56 6 6
  have e12_58 := evenDifference_layer 58 6 6
  have e12_60 := evenDifference_layer 60 6 6
  have e12_62 := evenDifference_layer 62 6 6
  have e12_64 := evenDifference_layer 64 6 6
  have e12_66 := evenDifference_layer 66 6 6
  have e12_68 := evenDifference_layer 68 6 6
  have e12_70 := evenDifference_layer 70 6 6
  have e12_72 := evenDifference_layer 72 6 6
  have e12_74 := evenDifference_layer 74 6 6
  have e12_76 := evenDifference_layer 76 6 6
  have e12_78 := evenDifference_layer 78 6 6
  have e12_80 := evenDifference_layer 80 6 6
  have e12_82 := evenDifference_layer 82 6 6
  norm_num [evenLayer, evenGrid] at e12_20 e12_22 e12_24 e12_26 e12_28 e12_30 e12_32 e12_34 e12_36 e12_38 e12_40 e12_42 e12_44 e12_46 e12_48 e12_50 e12_52 e12_54 e12_56 e12_58 e12_60 e12_62 e12_64 e12_66 e12_68 e12_70 e12_72 e12_74 e12_76 e12_78 e12_80 e12_82
  have e18_20 := evenDifference_layer 20 12 6
  have e18_22 := evenDifference_layer 22 12 6
  have e18_24 := evenDifference_layer 24 12 6
  have e18_26 := evenDifference_layer 26 12 6
  have e18_28 := evenDifference_layer 28 12 6
  have e18_30 := evenDifference_layer 30 12 6
  have e18_32 := evenDifference_layer 32 12 6
  have e18_34 := evenDifference_layer 34 12 6
  have e18_36 := evenDifference_layer 36 12 6
  have e18_38 := evenDifference_layer 38 12 6
  have e18_40 := evenDifference_layer 40 12 6
  have e18_42 := evenDifference_layer 42 12 6
  have e18_44 := evenDifference_layer 44 12 6
  have e18_46 := evenDifference_layer 46 12 6
  have e18_48 := evenDifference_layer 48 12 6
  have e18_50 := evenDifference_layer 50 12 6
  have e18_52 := evenDifference_layer 52 12 6
  have e18_54 := evenDifference_layer 54 12 6
  have e18_56 := evenDifference_layer 56 12 6
  have e18_58 := evenDifference_layer 58 12 6
  have e18_60 := evenDifference_layer 60 12 6
  have e18_62 := evenDifference_layer 62 12 6
  have e18_64 := evenDifference_layer 64 12 6
  have e18_66 := evenDifference_layer 66 12 6
  have e18_68 := evenDifference_layer 68 12 6
  have e18_70 := evenDifference_layer 70 12 6
  norm_num [evenLayer, evenGrid] at e18_20 e18_22 e18_24 e18_26 e18_28 e18_30 e18_32 e18_34 e18_36 e18_38 e18_40 e18_42 e18_44 e18_46 e18_48 e18_50 e18_52 e18_54 e18_56 e18_58 e18_60 e18_62 e18_64 e18_66 e18_68 e18_70
  have e24_20 := evenDifference_layer 20 18 6
  have e24_22 := evenDifference_layer 22 18 6
  have e24_24 := evenDifference_layer 24 18 6
  have e24_26 := evenDifference_layer 26 18 6
  have e24_28 := evenDifference_layer 28 18 6
  have e24_30 := evenDifference_layer 30 18 6
  have e24_32 := evenDifference_layer 32 18 6
  have e24_34 := evenDifference_layer 34 18 6
  have e24_36 := evenDifference_layer 36 18 6
  have e24_38 := evenDifference_layer 38 18 6
  have e24_40 := evenDifference_layer 40 18 6
  have e24_42 := evenDifference_layer 42 18 6
  have e24_44 := evenDifference_layer 44 18 6
  have e24_46 := evenDifference_layer 46 18 6
  have e24_48 := evenDifference_layer 48 18 6
  have e24_50 := evenDifference_layer 50 18 6
  have e24_52 := evenDifference_layer 52 18 6
  have e24_54 := evenDifference_layer 54 18 6
  have e24_56 := evenDifference_layer 56 18 6
  have e24_58 := evenDifference_layer 58 18 6
  norm_num [evenLayer, evenGrid] at e24_20 e24_22 e24_24 e24_26 e24_28 e24_30 e24_32 e24_34 e24_36 e24_38 e24_40 e24_42 e24_44 e24_46 e24_48 e24_50 e24_52 e24_54 e24_56 e24_58
  have e30_20 := evenDifference_layer 20 24 6
  have e30_22 := evenDifference_layer 22 24 6
  have e30_24 := evenDifference_layer 24 24 6
  have e30_26 := evenDifference_layer 26 24 6
  have e30_28 := evenDifference_layer 28 24 6
  have e30_30 := evenDifference_layer 30 24 6
  have e30_32 := evenDifference_layer 32 24 6
  have e30_34 := evenDifference_layer 34 24 6
  have e30_36 := evenDifference_layer 36 24 6
  have e30_38 := evenDifference_layer 38 24 6
  have e30_40 := evenDifference_layer 40 24 6
  have e30_42 := evenDifference_layer 42 24 6
  have e30_44 := evenDifference_layer 44 24 6
  have e30_46 := evenDifference_layer 46 24 6
  norm_num [evenLayer, evenGrid] at e30_20 e30_22 e30_24 e30_26 e30_28 e30_30 e30_32 e30_34 e30_36 e30_38 e30_40 e30_42 e30_44 e30_46
  have e36_20 := evenDifference_layer 20 30 6
  have e36_22 := evenDifference_layer 22 30 6
  have e36_24 := evenDifference_layer 24 30 6
  have e36_26 := evenDifference_layer 26 30 6
  have e36_28 := evenDifference_layer 28 30 6
  have e36_30 := evenDifference_layer 30 30 6
  have e36_32 := evenDifference_layer 32 30 6
  have e36_34 := evenDifference_layer 34 30 6
  norm_num [evenLayer, evenGrid] at e36_20 e36_22 e36_24 e36_26 e36_28 e36_30 e36_32 e36_34
  have e40_20 := evenDifference_layer 20 36 4
  have e40_22 := evenDifference_layer 22 36 4
  have e40_24 := evenDifference_layer 24 36 4
  have e40_26 := evenDifference_layer 26 36 4
  norm_num [evenLayer, evenGrid] at e40_20 e40_22 e40_24 e40_26
  have e41_20 := evenDifference_layer 20 40 1
  have e41_22 := evenDifference_layer 22 40 1
  have e41_24 := evenDifference_layer 24 40 1
  norm_num [evenLayer, evenGrid] at e41_20 e41_22 e41_24
  have e42_20 := evenDifference_layer 20 41 1
  have e42_22 := evenDifference_layer 22 41 1
  norm_num [evenLayer, evenGrid] at e42_20 e42_22
  have e43_20 := evenDifference_layer 20 42 1
  norm_num [evenLayer, evenGrid] at e43_20
  linarith only [e6_20, e6_22, e6_24, e6_26, e6_28, e6_30, e6_32, e6_34,
    e6_36, e6_38, e6_40, e6_42, e6_44, e6_46, e6_48, e6_50,
    e6_52, e6_54, e6_56, e6_58, e6_60, e6_62, e6_64, e6_66,
    e6_68, e6_70, e6_72, e6_74, e6_76, e6_78, e6_80, e6_82,
    e6_84, e6_86, e6_88, e6_90, e6_92, e6_94, e12_20, e12_22,
    e12_24, e12_26, e12_28, e12_30, e12_32, e12_34, e12_36, e12_38,
    e12_40, e12_42, e12_44, e12_46, e12_48, e12_50, e12_52, e12_54,
    e12_56, e12_58, e12_60, e12_62, e12_64, e12_66, e12_68, e12_70,
    e12_72, e12_74, e12_76, e12_78, e12_80, e12_82, e18_20, e18_22,
    e18_24, e18_26, e18_28, e18_30, e18_32, e18_34, e18_36, e18_38,
    e18_40, e18_42, e18_44, e18_46, e18_48, e18_50, e18_52, e18_54,
    e18_56, e18_58, e18_60, e18_62, e18_64, e18_66, e18_68, e18_70,
    e24_20, e24_22, e24_24, e24_26, e24_28, e24_30, e24_32, e24_34,
    e24_36, e24_38, e24_40, e24_42, e24_44, e24_46, e24_48, e24_50,
    e24_52, e24_54, e24_56, e24_58, e30_20, e30_22, e30_24, e30_26,
    e30_28, e30_30, e30_32, e30_34, e30_36, e30_38, e30_40, e30_42,
    e30_44, e30_46, e36_20, e36_22, e36_24, e36_26, e36_28, e36_30,
    e36_32, e36_34, e40_20, e40_22, e40_24, e40_26, e41_20, e41_22,
    e41_24, e42_20, e42_22, e43_20, h20.1, h22.2, h24.1, h26.2,
    h28.1, h30.2, h32.1, h34.2, h36.1, h38.2, h40.1, h42.2,
    h44.1, h46.2, h48.1, h50.2, h52.1, h54.2, h56.1, h58.2,
    h60.1, h62.2, h64.1, h66.2, h68.1, h70.2, h72.1, h74.2,
    h76.1, h78.2, h80.1, h82.2, h84.1, h86.2, h88.1, h90.2,
    h92.1, h94.2, h96.1, h98.2, h100.1, h102.2, h104.1, h106.2,
    edge_gamma_interval.2, log_pi_upper]

/-- info: 'RiemannResearch.Analysis.XiEvenGridCertificate.cubic_negative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cubic_negative

end RiemannResearch.Analysis.XiEvenGridCertificate
