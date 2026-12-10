import RiemannResearch.Analysis.NativeBrownianKMTProduct
import Mathlib.MeasureTheory.Measure.Real

/-! # Simultaneous grid and compact-window errors on the cubic prime mesh

The grid tail comes from the scalar KMT certificate. The between-mesh error
uses the repository's finite Brownian bridge bound on the physical clock.
Both probabilities refer to the joint comparison law constructed in
`productRowKMTAtMesh`. The compact sup norm costs no union over endpoints.
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators NNReal

namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
open Cells BrownianFiniteCrossing

variable {K : Set (ℝ × ℝ)} [CompactSpace K] [MeasurableSpace C(K, ℝ)]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {n : ℕ} {law : ProbabilityMeasure C(K, ℝ)} {C D rate : ℝ}

/-- The simultaneous KMT error costs a single factor of the number of rows. -/
theorem KMTAtMesh.grid_failure (s : KMTAtMesh μ K n law C D rate) {x : ℝ} (hx : 0 < x) :
    μ.real (⋃ i, {ω | C * Real.log (3 * ((n^3 : ℕ) : ℝ)) + x <
      Real.sqrt (n^3 : ℕ) * s.error i ω}) ≤ (n:ℝ) * (D * Real.exp (-rate*x)) := by
  apply (measureReal_iUnion_fintype_le _).trans
  exact (Finset.sum_le_sum fun i _ => s.tail i x hx).trans_eq (by simp)

/-- The logarithmic excess makes the probability of any bad row at most
the scalar prefactor times n to the power minus a. -/
theorem KMTAtMesh.grid_polynomial (s : KMTAtMesh μ K n law C D rate) (hn : 1 < n)
    {a : ℝ} (ha : 0 < a) (hr : 0 < rate) :
    μ.real (⋃ i, {ω | C * Real.log (3 * ((n^3 : ℕ) : ℝ)) + (a+1)*Real.log n/rate <
      Real.sqrt (n^3 : ℕ) * s.error i ω}) ≤ D * (n:ℝ)^(-a) := by
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hp := zero_lt_one.trans hn'
  have hx : 0 < (a+1)*Real.log n/rate := div_pos (mul_pos (by linarith) (Real.log_pos hn')) hr
  have h := s.grid_failure hx
  have he : -rate * ((a+1)*Real.log n/rate) = -Real.log n + Real.log n * (-a) := by
    field_simp; ring
  rw [he,Real.exp_add,Real.exp_neg,Real.exp_log hp,← Real.rpow_def_of_pos hp] at h
  exact h.trans_eq (by field_simp)

variable [IsProbabilityMeasure μ]

/-- On the stated endpoint window the same bound controls the pair consisting
of the native scalar average and the entire passage field in sup norm. -/
theorem KMTAtMesh.compact_pair_tail (s : KMTAtMesh μ K n law C D rate) (hn : 0 < n)
    (hclock : ∀ z : K, -1 ≤ RowCoupling.left n z.1.1 ∧
      RowCoupling.left n z.1.1 ≤ RowCoupling.right n z.1.2 ∧ RowCoupling.right n z.1.2 ≤ 2)
    {x : ℝ} (hx : 0 < x) (y : ℝ) :
    μ.real {ω | 2 * (n:ℝ)^(1/6:ℝ) * n *
        ((C * Real.log (3 * ((n^3:ℕ):ℝ)) + x + y) / Real.sqrt (n^3:ℕ)) <
      dist (RowCoupling.pair K (scalarWalk (fun c => s.reward c ω)))
        (RowCoupling.pair K (s.motion ω))} ≤
      (n:ℝ) * (D * Real.exp (-rate*x)) + n * ((3*((n^3:ℕ):ℝ)) * (4*Real.exp (1/2-y/2))) := by
  let m := n^3
  have hm : 0 < m := pow_pos hn _
  have hs : 0 < Real.sqrt (m:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  let u := C * Real.log (3*(m:ℝ)) + x
  let G := ⋃ i, {ω | u < Real.sqrt m * s.error i ω}
  let B := ⋃ i : Fin n, {ω | y < bridgeMaximum
    (fun r : Fin (3*m) => standardCell m r (fun z => s.motion z i)) ω}
  have hG : μ.real G ≤ _ := s.grid_failure hx
  have hB : μ.real B ≤ (n:ℝ) * ((3*(m:ℝ)) * (4*Real.exp (1/2-y/2))) := by
    apply (measureReal_iUnion_fintype_le _).trans
    have hi (i : Fin n) := bridgeMaximum_tail (k:=3*m) (by omega)
      (fun r => standardCell_brownian hm r (fun z => s.motion z i) (s.brownian i)) y
    exact (Finset.sum_le_sum fun i _ => hi i).trans_eq (by simp)
  apply le_trans _ ((measureReal_union_le G B).trans (add_le_add hG hB))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  have hb := ae_all_iff.mpr (fun i => physicalBridgeError_dominates hm
    (fun z => s.motion z i) (s.brownian i))
  filter_upwards [s.bound,hb] with ω hgrid hbridge
  intro hdist
  by_contra h
  have hg (i : Fin n) : s.error i ω ≤ u / Real.sqrt m := by
    apply (le_div_iff₀ hs).2
    rw [mul_comm]
    exact le_of_not_gt (fun hi => h (Or.inl (mem_iUnion.mpr ⟨i,hi⟩)))
  have hb' (i : Fin n) : physicalBridgeError m (fun z => s.motion z i) ω ≤ y / Real.sqrt m :=
    div_le_div_of_nonneg_right (le_of_not_gt (fun hi => h (Or.inr (mem_iUnion.mpr ⟨i,hi⟩)))) hs.le
  have hpair := RowCoupling.pair_dist_le K hn (scalarWalk (fun c => s.reward c ω)) (s.motion ω)
    (fun _ => (u+y)/Real.sqrt m) hclock (fun i t ht =>
      (interpolated_row_error hm (readMesh (fun c => s.reward c ω)) i (s.motion ω i)
        (hgrid i) (hbridge i) ht).trans ((add_le_add (hg i) (hb' i)).trans_eq (add_div ..).symm))
  exact (not_lt_of_ge (hpair.trans_eq (by simp [u, m, mul_assoc]))) hdist

/-- Compact comparison radius after allocating polynomial failure probability
to the mesh and bridge errors. -/
def cubicKMTRadius (n : ℕ) (C rate a : ℝ) : ℝ :=
  2 * (n:ℝ)^(-(1/3):ℝ) * ((C*Real.log 3 + 1 + 2*Real.log 12) +
    (3*C + (a+1)/rate + 2*(a+4))*Real.log n)

/-- Cubic schedule, with explicit polynomial confidence for the whole window. -/
theorem KMTAtMesh.compact_pair_polynomial (s : KMTAtMesh μ K n law C D rate) (hn : 1 < n)
    (hclock : ∀ z : K, -1 ≤ RowCoupling.left n z.1.1 ∧
      RowCoupling.left n z.1.1 ≤ RowCoupling.right n z.1.2 ∧ RowCoupling.right n z.1.2 ≤ 2)
    {a : ℝ} (ha : 0 < a) (hr : 0 < rate) :
    μ.real {ω | cubicKMTRadius n C rate a <
      dist (RowCoupling.pair K (scalarWalk (fun c => s.reward c ω)))
        (RowCoupling.pair K (s.motion ω))} ≤ (D+1) * (n:ℝ)^(-a) := by
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := zero_lt_one.trans hn'
  let x := (a+1)*Real.log n / rate
  let y := 1+2*Real.log 12+2*(a+4)*Real.log n
  have hx : 0 < x := div_pos (mul_pos (by linarith) (Real.log_pos hn')) hr
  have hg : -rate*x = -Real.log n + Real.log n * (-a) := by dsimp [x]; field_simp; ring
  have hb : 1/2-y/2 = -Real.log (12*(n:ℝ)^4) + Real.log n * (-a) := by
    rw [Real.log_mul (by norm_num) (pow_ne_zero _ hp.ne'), Real.log_pow]
    dsimp [y]
    ring
  have ht := s.compact_pair_tail (Nat.zero_lt_of_lt hn) hclock hx y
  rw [hg,hb,Real.exp_add,Real.exp_add,Real.exp_neg,Real.exp_neg,Real.exp_log hp,
    Real.exp_log (by positivity), ← Real.rpow_def_of_pos hp] at ht
  have hprob : (n:ℝ) * (D * ((n:ℝ)⁻¹ * (n:ℝ)^(-a))) +
      n * ((3*((n^3:ℕ):ℝ)) * (4*((12*(n:ℝ)^4)⁻¹ * (n:ℝ)^(-a)))) =
      (D+1)*(n:ℝ)^(-a) := by push_cast; field_simp; ring
  have hscale : (n:ℝ)^(1/6:ℝ) * n / Real.sqrt ((n:ℝ)^3) = (n:ℝ)^(-(1/3):ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (n:ℝ) 3, ← Real.rpow_mul hp.le]
    calc
      _ = (n:ℝ)^((1/6:ℝ)+1-(3:ℝ)*(1/2)) := by
        rw [Real.rpow_sub hp, Real.rpow_add hp, Real.rpow_one]
        norm_num
      _ = _ := by norm_num
  have hrad : 2 * (n:ℝ)^(1/6:ℝ) * n *
      ((C*Real.log (3*((n^3:ℕ):ℝ)) + x + y) / Real.sqrt (n^3:ℕ)) =
      2 * (n:ℝ)^(-(1/3):ℝ) * ((C*Real.log 3+1+2*Real.log 12) +
        (3*C+(a+1)/rate+2*(a+4))*Real.log n) := by
    push_cast
    rw [← hscale, Real.log_mul (by norm_num) (pow_ne_zero _ hp.ne'), Real.log_pow]
    dsimp [x,y]
    ring
  simpa only [cubicKMTRadius,hrad,hprob] using ht

/-- Project the same coupling estimate to the sup norm on the entire compact
endpoint window. -/
theorem KMTAtMesh.compact_field_polynomial (s : KMTAtMesh μ K n law C D rate) (hn : 1 < n)
    (hclock : ∀ z : K, -1 ≤ RowCoupling.left n z.1.1 ∧
      RowCoupling.left n z.1.1 ≤ RowCoupling.right n z.1.2 ∧ RowCoupling.right n z.1.2 ≤ 2)
    {a : ℝ} (ha : 0 < a) (hr : 0 < rate) :
    μ.real {ω | cubicKMTRadius n C rate a <
      dist (RowCoupling.field K (scalarWalk (fun c => s.reward c ω)))
        (RowCoupling.field K (s.motion ω))} ≤ (D+1) * (n:ℝ)^(-a) := by
  apply (measureReal_mono ?_).trans (s.compact_pair_polynomial hn hclock ha hr)
  intro ω hω
  change cubicKMTRadius n C rate a < dist (RowCoupling.field K (scalarWalk (fun c => s.reward c ω)))
    (RowCoupling.field K (s.motion ω)) at hω
  change cubicKMTRadius n C rate a < max _ _
  exact hω.trans_le (le_max_right _ _)

/-- Every fixed affine logarithmic radius in the polynomial-confidence
bound tends to zero on the native cubic mesh. -/
theorem cubic_log_radius_tendsto_zero (b d : ℝ) :
    Tendsto (fun n : ℕ => 2 * (n:ℝ)^(-(1/3):ℝ) * (b+d*Real.log n)) atTop (𝓝 0) := by
  have hcast := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hpower := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/3)).comp hcast
  have hlog := (isLittleO_log_rpow_rpow_atTop (1:ℝ)
    (by norm_num : (0:ℝ)<1/3)).tendsto_div_nhds_zero.comp hcast
  simp only [Function.comp_def,Real.rpow_one] at hpower hlog
  have h := (hpower.const_mul (2*b)).add (hlog.const_mul (2*d))
  simp only [mul_zero,add_zero] at h
  apply h.congr'
  filter_upwards with n
  rw [Real.rpow_neg (Nat.cast_nonneg n)]
  ring

theorem cubicKMTRadius_tendsto_zero (C rate a : ℝ) :
    Tendsto (fun n : ℕ => cubicKMTRadius n C rate a) atTop (𝓝 0) :=
  cubic_log_radius_tendsto_zero _ _

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
