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

set_option maxHeartbeats 850000000 in
set_option maxRecDepth 65536 in
theorem edge_residual_fifty_six :
    evenDifference 38 54 - (1372240649 / 62500) * evenDifference 38 55 <
      13921000 / 10^223 := by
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
  have h108 := edge_grid_input 53
  have h110 := edge_grid_input 54
  have h112 := edge_grid_input 55
  have h114 := edge_grid_input 56
  have h116 := edge_grid_input 57
  have h118 := edge_grid_input 58
  have h120 := edge_grid_input 59
  have h122 := edge_grid_input 60
  have h124 := edge_grid_input 61
  have h126 := edge_grid_input 62
  have h128 := edge_grid_input 63
  have h130 := edge_grid_input 64
  have h132 := edge_grid_input 65
  have h134 := edge_grid_input 66
  have h136 := edge_grid_input 67
  have h138 := edge_grid_input 68
  have h140 := edge_grid_input 69
  have h142 := edge_grid_input 70
  have h144 := edge_grid_input 71
  have h146 := edge_grid_input 72
  have h148 := edge_grid_input 73
  norm_num [harmonic, Finset.sum_range_succ] at h38 h40 h42 h44 h46 h48 h50 h52 h54 h56 h58 h60 h62 h64 h66 h68 h70 h72 h74 h76 h78 h80 h82 h84 h86 h88 h90 h92 h94 h96 h98 h100 h102 h104 h106 h108 h110 h112 h114 h116 h118 h120 h122 h124 h126 h128 h130 h132 h134 h136 h138 h140 h142 h144 h146 h148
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
  have e6_96 := evenDifference_layer 96 0 6
  have e6_98 := evenDifference_layer 98 0 6
  have e6_100 := evenDifference_layer 100 0 6
  have e6_102 := evenDifference_layer 102 0 6
  have e6_104 := evenDifference_layer 104 0 6
  have e6_106 := evenDifference_layer 106 0 6
  have e6_108 := evenDifference_layer 108 0 6
  have e6_110 := evenDifference_layer 110 0 6
  have e6_112 := evenDifference_layer 112 0 6
  have e6_114 := evenDifference_layer 114 0 6
  have e6_116 := evenDifference_layer 116 0 6
  have e6_118 := evenDifference_layer 118 0 6
  have e6_120 := evenDifference_layer 120 0 6
  have e6_122 := evenDifference_layer 122 0 6
  have e6_124 := evenDifference_layer 124 0 6
  have e6_126 := evenDifference_layer 126 0 6
  have e6_128 := evenDifference_layer 128 0 6
  have e6_130 := evenDifference_layer 130 0 6
  have e6_132 := evenDifference_layer 132 0 6
  have e6_134 := evenDifference_layer 134 0 6
  have e6_136 := evenDifference_layer 136 0 6
  norm_num [evenLayer, evenGrid, evenDifference_zero, xiReading] at e6_38 e6_40 e6_42 e6_44 e6_46 e6_48 e6_50 e6_52 e6_54 e6_56 e6_58 e6_60 e6_62 e6_64 e6_66 e6_68 e6_70 e6_72 e6_74 e6_76 e6_78 e6_80 e6_82 e6_84 e6_86 e6_88 e6_90 e6_92 e6_94 e6_96 e6_98 e6_100 e6_102 e6_104 e6_106 e6_108 e6_110 e6_112 e6_114 e6_116 e6_118 e6_120 e6_122 e6_124 e6_126 e6_128 e6_130 e6_132 e6_134 e6_136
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
  have e12_84 := evenDifference_layer 84 6 6
  have e12_86 := evenDifference_layer 86 6 6
  have e12_88 := evenDifference_layer 88 6 6
  have e12_90 := evenDifference_layer 90 6 6
  have e12_92 := evenDifference_layer 92 6 6
  have e12_94 := evenDifference_layer 94 6 6
  have e12_96 := evenDifference_layer 96 6 6
  have e12_98 := evenDifference_layer 98 6 6
  have e12_100 := evenDifference_layer 100 6 6
  have e12_102 := evenDifference_layer 102 6 6
  have e12_104 := evenDifference_layer 104 6 6
  have e12_106 := evenDifference_layer 106 6 6
  have e12_108 := evenDifference_layer 108 6 6
  have e12_110 := evenDifference_layer 110 6 6
  have e12_112 := evenDifference_layer 112 6 6
  have e12_114 := evenDifference_layer 114 6 6
  have e12_116 := evenDifference_layer 116 6 6
  have e12_118 := evenDifference_layer 118 6 6
  have e12_120 := evenDifference_layer 120 6 6
  have e12_122 := evenDifference_layer 122 6 6
  have e12_124 := evenDifference_layer 124 6 6
  norm_num [evenLayer, evenGrid] at e12_38 e12_40 e12_42 e12_44 e12_46 e12_48 e12_50 e12_52 e12_54 e12_56 e12_58 e12_60 e12_62 e12_64 e12_66 e12_68 e12_70 e12_72 e12_74 e12_76 e12_78 e12_80 e12_82 e12_84 e12_86 e12_88 e12_90 e12_92 e12_94 e12_96 e12_98 e12_100 e12_102 e12_104 e12_106 e12_108 e12_110 e12_112 e12_114 e12_116 e12_118 e12_120 e12_122 e12_124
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
  have e18_72 := evenDifference_layer 72 12 6
  have e18_74 := evenDifference_layer 74 12 6
  have e18_76 := evenDifference_layer 76 12 6
  have e18_78 := evenDifference_layer 78 12 6
  have e18_80 := evenDifference_layer 80 12 6
  have e18_82 := evenDifference_layer 82 12 6
  have e18_84 := evenDifference_layer 84 12 6
  have e18_86 := evenDifference_layer 86 12 6
  have e18_88 := evenDifference_layer 88 12 6
  have e18_90 := evenDifference_layer 90 12 6
  have e18_92 := evenDifference_layer 92 12 6
  have e18_94 := evenDifference_layer 94 12 6
  have e18_96 := evenDifference_layer 96 12 6
  have e18_98 := evenDifference_layer 98 12 6
  have e18_100 := evenDifference_layer 100 12 6
  have e18_102 := evenDifference_layer 102 12 6
  have e18_104 := evenDifference_layer 104 12 6
  have e18_106 := evenDifference_layer 106 12 6
  have e18_108 := evenDifference_layer 108 12 6
  have e18_110 := evenDifference_layer 110 12 6
  have e18_112 := evenDifference_layer 112 12 6
  norm_num [evenLayer, evenGrid] at e18_38 e18_40 e18_42 e18_44 e18_46 e18_48 e18_50 e18_52 e18_54 e18_56 e18_58 e18_60 e18_62 e18_64 e18_66 e18_68 e18_70 e18_72 e18_74 e18_76 e18_78 e18_80 e18_82 e18_84 e18_86 e18_88 e18_90 e18_92 e18_94 e18_96 e18_98 e18_100 e18_102 e18_104 e18_106 e18_108 e18_110 e18_112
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
  have e24_60 := evenDifference_layer 60 18 6
  have e24_62 := evenDifference_layer 62 18 6
  have e24_64 := evenDifference_layer 64 18 6
  have e24_66 := evenDifference_layer 66 18 6
  have e24_68 := evenDifference_layer 68 18 6
  have e24_70 := evenDifference_layer 70 18 6
  have e24_72 := evenDifference_layer 72 18 6
  have e24_74 := evenDifference_layer 74 18 6
  have e24_76 := evenDifference_layer 76 18 6
  have e24_78 := evenDifference_layer 78 18 6
  have e24_80 := evenDifference_layer 80 18 6
  have e24_82 := evenDifference_layer 82 18 6
  have e24_84 := evenDifference_layer 84 18 6
  have e24_86 := evenDifference_layer 86 18 6
  have e24_88 := evenDifference_layer 88 18 6
  have e24_90 := evenDifference_layer 90 18 6
  have e24_92 := evenDifference_layer 92 18 6
  have e24_94 := evenDifference_layer 94 18 6
  have e24_96 := evenDifference_layer 96 18 6
  have e24_98 := evenDifference_layer 98 18 6
  have e24_100 := evenDifference_layer 100 18 6
  norm_num [evenLayer, evenGrid] at e24_38 e24_40 e24_42 e24_44 e24_46 e24_48 e24_50 e24_52 e24_54 e24_56 e24_58 e24_60 e24_62 e24_64 e24_66 e24_68 e24_70 e24_72 e24_74 e24_76 e24_78 e24_80 e24_82 e24_84 e24_86 e24_88 e24_90 e24_92 e24_94 e24_96 e24_98 e24_100
  have e30_38 := evenDifference_layer 38 24 6
  have e30_40 := evenDifference_layer 40 24 6
  have e30_42 := evenDifference_layer 42 24 6
  have e30_44 := evenDifference_layer 44 24 6
  have e30_46 := evenDifference_layer 46 24 6
  have e30_48 := evenDifference_layer 48 24 6
  have e30_50 := evenDifference_layer 50 24 6
  have e30_52 := evenDifference_layer 52 24 6
  have e30_54 := evenDifference_layer 54 24 6
  have e30_56 := evenDifference_layer 56 24 6
  have e30_58 := evenDifference_layer 58 24 6
  have e30_60 := evenDifference_layer 60 24 6
  have e30_62 := evenDifference_layer 62 24 6
  have e30_64 := evenDifference_layer 64 24 6
  have e30_66 := evenDifference_layer 66 24 6
  have e30_68 := evenDifference_layer 68 24 6
  have e30_70 := evenDifference_layer 70 24 6
  have e30_72 := evenDifference_layer 72 24 6
  have e30_74 := evenDifference_layer 74 24 6
  have e30_76 := evenDifference_layer 76 24 6
  have e30_78 := evenDifference_layer 78 24 6
  have e30_80 := evenDifference_layer 80 24 6
  have e30_82 := evenDifference_layer 82 24 6
  have e30_84 := evenDifference_layer 84 24 6
  have e30_86 := evenDifference_layer 86 24 6
  have e30_88 := evenDifference_layer 88 24 6
  norm_num [evenLayer, evenGrid] at e30_38 e30_40 e30_42 e30_44 e30_46 e30_48 e30_50 e30_52 e30_54 e30_56 e30_58 e30_60 e30_62 e30_64 e30_66 e30_68 e30_70 e30_72 e30_74 e30_76 e30_78 e30_80 e30_82 e30_84 e30_86 e30_88
  have e36_38 := evenDifference_layer 38 30 6
  have e36_40 := evenDifference_layer 40 30 6
  have e36_42 := evenDifference_layer 42 30 6
  have e36_44 := evenDifference_layer 44 30 6
  have e36_46 := evenDifference_layer 46 30 6
  have e36_48 := evenDifference_layer 48 30 6
  have e36_50 := evenDifference_layer 50 30 6
  have e36_52 := evenDifference_layer 52 30 6
  have e36_54 := evenDifference_layer 54 30 6
  have e36_56 := evenDifference_layer 56 30 6
  have e36_58 := evenDifference_layer 58 30 6
  have e36_60 := evenDifference_layer 60 30 6
  have e36_62 := evenDifference_layer 62 30 6
  have e36_64 := evenDifference_layer 64 30 6
  have e36_66 := evenDifference_layer 66 30 6
  have e36_68 := evenDifference_layer 68 30 6
  have e36_70 := evenDifference_layer 70 30 6
  have e36_72 := evenDifference_layer 72 30 6
  have e36_74 := evenDifference_layer 74 30 6
  have e36_76 := evenDifference_layer 76 30 6
  norm_num [evenLayer, evenGrid] at e36_38 e36_40 e36_42 e36_44 e36_46 e36_48 e36_50 e36_52 e36_54 e36_56 e36_58 e36_60 e36_62 e36_64 e36_66 e36_68 e36_70 e36_72 e36_74 e36_76
  have e42_38 := evenDifference_layer 38 36 6
  have e42_40 := evenDifference_layer 40 36 6
  have e42_42 := evenDifference_layer 42 36 6
  have e42_44 := evenDifference_layer 44 36 6
  have e42_46 := evenDifference_layer 46 36 6
  have e42_48 := evenDifference_layer 48 36 6
  have e42_50 := evenDifference_layer 50 36 6
  have e42_52 := evenDifference_layer 52 36 6
  have e42_54 := evenDifference_layer 54 36 6
  have e42_56 := evenDifference_layer 56 36 6
  have e42_58 := evenDifference_layer 58 36 6
  have e42_60 := evenDifference_layer 60 36 6
  have e42_62 := evenDifference_layer 62 36 6
  have e42_64 := evenDifference_layer 64 36 6
  norm_num [evenLayer, evenGrid] at e42_38 e42_40 e42_42 e42_44 e42_46 e42_48 e42_50 e42_52 e42_54 e42_56 e42_58 e42_60 e42_62 e42_64
  have e48_38 := evenDifference_layer 38 42 6
  have e48_40 := evenDifference_layer 40 42 6
  have e48_42 := evenDifference_layer 42 42 6
  have e48_44 := evenDifference_layer 44 42 6
  have e48_46 := evenDifference_layer 46 42 6
  have e48_48 := evenDifference_layer 48 42 6
  have e48_50 := evenDifference_layer 50 42 6
  have e48_52 := evenDifference_layer 52 42 6
  norm_num [evenLayer, evenGrid] at e48_38 e48_40 e48_42 e48_44 e48_46 e48_48 e48_50 e48_52
  have e54_38 := evenDifference_layer 38 48 6
  have e54_40 := evenDifference_layer 40 48 6
  norm_num [evenLayer, evenGrid] at e54_38 e54_40
  have e55_38 := evenDifference_layer 38 54 1
  norm_num [evenLayer, evenGrid] at e55_38
  linarith only [e6_38, e6_40, e6_42, e6_44, e6_46, e6_48, e6_50, e6_52,
    e6_54, e6_56, e6_58, e6_60, e6_62, e6_64, e6_66, e6_68,
    e6_70, e6_72, e6_74, e6_76, e6_78, e6_80, e6_82, e6_84,
    e6_86, e6_88, e6_90, e6_92, e6_94, e6_96, e6_98, e6_100,
    e6_102, e6_104, e6_106, e6_108, e6_110, e6_112, e6_114, e6_116,
    e6_118, e6_120, e6_122, e6_124, e6_126, e6_128, e6_130, e6_132,
    e6_134, e6_136, e12_38, e12_40, e12_42, e12_44, e12_46, e12_48,
    e12_50, e12_52, e12_54, e12_56, e12_58, e12_60, e12_62, e12_64,
    e12_66, e12_68, e12_70, e12_72, e12_74, e12_76, e12_78, e12_80,
    e12_82, e12_84, e12_86, e12_88, e12_90, e12_92, e12_94, e12_96,
    e12_98, e12_100, e12_102, e12_104, e12_106, e12_108, e12_110, e12_112,
    e12_114, e12_116, e12_118, e12_120, e12_122, e12_124, e18_38, e18_40,
    e18_42, e18_44, e18_46, e18_48, e18_50, e18_52, e18_54, e18_56,
    e18_58, e18_60, e18_62, e18_64, e18_66, e18_68, e18_70, e18_72,
    e18_74, e18_76, e18_78, e18_80, e18_82, e18_84, e18_86, e18_88,
    e18_90, e18_92, e18_94, e18_96, e18_98, e18_100, e18_102, e18_104,
    e18_106, e18_108, e18_110, e18_112, e24_38, e24_40, e24_42, e24_44,
    e24_46, e24_48, e24_50, e24_52, e24_54, e24_56, e24_58, e24_60,
    e24_62, e24_64, e24_66, e24_68, e24_70, e24_72, e24_74, e24_76,
    e24_78, e24_80, e24_82, e24_84, e24_86, e24_88, e24_90, e24_92,
    e24_94, e24_96, e24_98, e24_100, e30_38, e30_40, e30_42, e30_44,
    e30_46, e30_48, e30_50, e30_52, e30_54, e30_56, e30_58, e30_60,
    e30_62, e30_64, e30_66, e30_68, e30_70, e30_72, e30_74, e30_76,
    e30_78, e30_80, e30_82, e30_84, e30_86, e30_88, e36_38, e36_40,
    e36_42, e36_44, e36_46, e36_48, e36_50, e36_52, e36_54, e36_56,
    e36_58, e36_60, e36_62, e36_64, e36_66, e36_68, e36_70, e36_72,
    e36_74, e36_76, e42_38, e42_40, e42_42, e42_44, e42_46, e42_48,
    e42_50, e42_52, e42_54, e42_56, e42_58, e42_60, e42_62, e42_64,
    e48_38, e48_40, e48_42, e48_44, e48_46, e48_48, e48_50, e48_52,
    e54_38, e54_40, e55_38, h38.1, h40.2, h42.1, h44.2, h46.1,
    h48.2, h50.1, h52.2, h54.1, h56.2, h58.1, h60.2, h62.1,
    h64.2, h66.1, h68.2, h70.1, h72.2, h74.1, h76.2, h78.1,
    h80.2, h82.1, h84.2, h86.1, h88.2, h90.1, h92.2, h94.1,
    h96.2, h98.1, h100.2, h102.1, h104.2, h106.1, h108.2, h110.1,
    h112.2, h114.1, h116.2, h118.1, h120.2, h122.1, h124.2, h126.1,
    h128.2, h130.1, h132.2, h134.1, h136.2, h138.1, h140.2, h142.1,
    h144.2, h146.1, h148.2, edge_gamma_interval.2, log_pi_upper]

#print axioms edge_residual_fifty_six

end RiemannResearch.Analysis.XiEvenGridCertificate
