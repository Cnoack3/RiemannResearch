/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.BrownianMeshBridgeMean

/-! # Brownian mesh interpolation on the physical passage clock

Starting at -1, each row has 3m intervals of length 1/m. Standardizing a
cell multiplies its path increment by sqrt m. The same operation multiplies
its bridge error by sqrt m exactly. The resulting common physical error is
integrable and has mean O(log(2+m)/sqrt m).
-/

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Topology NNReal
namespace RiemannResearch.Analysis.BrownianFiniteCrossing
open PrimePhasePassage.Cells

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def standardCell (m r : ℕ) (v : Ω → C(ℝ,ℝ)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.sqrt m * (v ω (meshPoint m r (t:ℝ)) - v ω (meshTime m r))

theorem standardCell_brownian {m : ℕ} (hm : 0<m) (r : ℕ) (v : Ω → C(ℝ,ℝ))
    (hv : IsBrownianReal (fun (t : ℝ≥0) ω => v ω ((t:ℝ)-1)-v ω (-1)) μ) :
    IsBrownianReal (standardCell m r v) μ := by
  let c := (m:ℝ≥0)⁻¹
  let s := (r:ℝ≥0)*c
  have hmn : (m:ℝ≥0) ≠ 0 := by exact_mod_cast hm.ne'
  have hc : c ≠ 0 := inv_ne_zero hmn
  have hscale : (Real.sqrt (c:ℝ))⁻¹ = Real.sqrt (m:ℝ) := by
    simp [c,Real.sqrt_inv]
  have hstart : (s:ℝ)-1 = meshTime m r := by
    dsimp [s,c,meshTime]
    push_cast
    ring
  have htime (t : ℝ≥0) : ((s+c*t:ℝ≥0):ℝ)-1 = meshPoint m r (t:ℝ) := by
    dsimp [s,c,meshPoint]
    push_cast
    ring
  have he : (fun (t : ℝ≥0) (ω : Ω) => (Real.sqrt (c:ℝ))⁻¹ *
      ((v ω (((s+c*t:ℝ≥0):ℝ)-1)-v ω (-1)) - (v ω ((s:ℝ)-1)-v ω (-1)))) = standardCell m r v := by
    funext t ω
    simp only [standardCell,hscale,htime,hstart,sub_sub_sub_cancel_right]
  rw [← he]
  exact (hv.shift s).smul hc

def physicalBridgeError (m : ℕ) (v : Ω → C(ℝ,ℝ)) (ω : Ω) : ℝ :=
  bridgeMaximum (fun r : Fin (3*m) => standardCell m r v) ω / Real.sqrt m

theorem bridgeValue_standardCell (m : ℕ) (v : Ω → C(ℝ,ℝ)) (r : Fin (3*m))
    (ω : Ω) (u : unitInterval) :
    bridgeValue (fun k : Fin (3*m) => standardCell m k v) r ω u =
      Real.sqrt m * |blend (u:ℝ) (v ω (meshTime m r)) (v ω (meshTime m ((r:ℕ)+1))) -
        v ω (meshPoint m r (u:ℝ))| := by
  unfold bridgeValue standardCell
  simp only [NNReal.coe_zero,NNReal.coe_one,meshPoint_zero,meshPoint_one,sub_self,mul_zero,elapsed]
  let g := Real.sqrt (m:ℝ)
  let a := v ω (meshTime m r)
  let b := v ω (meshTime m ((r:ℕ)+1))
  let y := v ω (meshPoint m r (u:ℝ))
  change |blend (u:ℝ) 0 (g*(b-a)) - g*(y-a)| = g * |blend (u:ℝ) a b-y|
  have he : blend (u:ℝ) 0 (g*(b-a)) - g*(y-a) = g*(blend (u:ℝ) a b-y) := by
    unfold blend
    ring
  rw [he,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]

theorem physicalBridgeError_dominates {m : ℕ} (hm : 0<m) (v : Ω → C(ℝ,ℝ))
    (hv : IsBrownianReal (fun (t : ℝ≥0) ω => v ω ((t:ℝ)-1)-v ω (-1)) μ) :
    ∀ᵐ ω ∂μ, ∀ (r : Fin (3*m)) (t : ℝ), t ∈ Icc (0:ℝ) 1 →
      |blend t (v ω (meshTime m r)) (v ω (meshTime m ((r:ℕ)+1)))-v ω (meshPoint m r t)| ≤
        physicalBridgeError m v ω := by
  have h := bridgeMaximum_dominates (fun r : Fin (3*m) => standardCell_brownian hm r v hv)
  have hs : 0 < Real.sqrt (m:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  filter_upwards [h] with ω h r t ht
  have hh := h r (⟨t,ht⟩ : unitInterval)
  rw [bridgeValue_standardCell,mul_comm] at hh
  exact (le_div_iff₀ hs).mpr hh

def physicalBridgeConstant := 2+(3+2*Real.log 12)/Real.log 2

theorem physicalBridgeError_mean {m : ℕ} (hm : 0<m) (v : Ω → C(ℝ,ℝ))
    (hv : IsBrownianReal (fun (t : ℝ≥0) ω => v ω ((t:ℝ)-1)-v ω (-1)) μ) :
    Integrable (physicalBridgeError m v) μ ∧ (∫ ω, physicalBridgeError m v ω ∂μ) ≤
      physicalBridgeConstant * Real.log (2+(m:ℝ)) / Real.sqrt m := by
  have hm0 : 0<(m:ℝ) := by exact_mod_cast hm
  obtain ⟨hi,he⟩ := bridgeMaximum_mean (k:=3*m) (by omega)
    (fun r : Fin (3*m) => standardCell_brownian hm r v hv)
  refine ⟨hi.div_const (Real.sqrt (m:ℝ)),?_⟩
  change (∫ ω, bridgeMaximum (fun r : Fin (3*m) => standardCell m r v) ω / Real.sqrt m ∂μ) ≤ _
  rw [integral_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply he.trans
  push_cast
  rw [show 4*(3*(m:ℝ)) = 12*(m:ℝ) by ring,Real.log_mul (by norm_num) hm0.ne']
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have h12 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 12)
  have hm' := Real.log_le_log hm0 (show (m:ℝ)≤2+(m:ℝ) by linarith)
  have h2' := Real.log_le_log (by norm_num : (0:ℝ)<2) (show 2≤2+(m:ℝ) by linarith)
  have hbudget : 3+2*Real.log 12 ≤ ((3+2*Real.log 12)/Real.log 2)*Real.log (2+(m:ℝ)) := calc
    _ = ((3+2*Real.log 12)/Real.log 2)*Real.log 2 := (div_mul_cancel₀ _ h2.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left h2' (div_nonneg (by linarith) h2.le)
  unfold physicalBridgeConstant
  rw [add_mul]
  linarith only [hbudget,hm']

end RiemannResearch.Analysis.BrownianFiniteCrossing
