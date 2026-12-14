import RiemannResearch.Analysis.PrimeMellinExteriorEnergy
import RiemannResearch.Analysis.MontgomeryLocalMass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import RiemannResearch.Analysis.OrdinateCollisionRemainder
import RiemannResearch.Analysis.MarkedFourierTail
import RiemannResearch.Analysis.ActualZeroTailReflection
import RiemannResearch.Analysis.ActualInghamSharpDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An unconditional upper estimate at logarithmic frequency

Source: user-provided argument, Prime Windows and Fixed Zeros, §1.
Use a discrete layer decomposition of mesh 1/(2 log T). It costs an
absolute factor and avoids differentiating the counting function.
-/

noncomputable section
open Filter Zeta23
namespace RiemannResearch.Analysis.PrimeMellinWindowEnergy
open ActualZeroOrdinate ActualZeroCoshMass PrimeMellinJumps MontgomeryFormFactor
open OrdinateCollisionCertificate MontgomeryPoisson MontgomeryLocalMass MarkedFourierTail

theorem sinc_cauchy {R : ℝ} (hR : 1 ≤ R) (x : ℝ) :
    sincSquared R x ≤ 2*cauchyWeight x := by
  have h : sincSquared R x * x^2 ≤ 4 := by
    by_cases hx : x = 0
    · simp [hx]
    have hp := zero_lt_one.trans_le hR
    have hi := (le_div_iff₀ (by positivity : 0 < R^2*x^2)).mp
      (sincSquared_le_inverse_square hp.ne' hx)
    refine le_trans ?_ hi
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hR))
      (sincSquared_nonneg _ _)
  rw [cauchyWeight,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have hh : sincSquared R x ≤ 1 := by
    simpa only [sincSquared,sq_abs,one_pow] using
      pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sinc_le_one (R*x/2)) 2
  nlinarith

private theorem sumCopies (T : ℝ) (f : ℂ → ℝ) :
    (∑ i : Copies T, f i.1.1) = realSum T f := by
  classical
  simp [Copies,Fintype.sum_sigma,realSum,
    ← Finset.sum_attach (cutoff T) (fun z => (zeroMult z:ℝ) * f z)]

theorem weighted_prefix {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (T u : ℝ) (f : ℝ → ℝ) :
    (∑ t : ↥(prefixHeights T), jumpExcess A u t * f t) =
    ∑ i : Copies T, coshDefect u i.1.1 * f (copyOrdinate T i) := by
  change _ = ∑ i : Copies T, coshDefect u i.1.1 * f i.1.1.im
  rw [sumCopies T (fun z => coshDefect u z * f z.im),realSum,prefix_fibers]
  apply Finset.sum_congr rfl
  intro t _
  rw [jumpExcess,prime_jump_excess_eq hA hb,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z hz
  rw [(Finset.mem_filter.mp hz).2,singleCharge,mul_assoc]

theorem energy_copies {A R : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hR : 0 < R) (T u : ℝ) :
    windowEnergy (prefixHeights T) (jumpExcess A u) R =
      ∑ i : Copies T, ∑ k : Copies T, sincSquared R (copyOrdinate T i - copyOrdinate T k) *
        coshDefect u i.1.1 * coshDefect u k.1.1 := by
  rw [windowEnergy_eq _ _ hR,Fintype.sum_prod_type]
  let f := fun x => ∑ t : ↥(prefixHeights T), jumpExcess A u t * sincSquared R (x-t)
  calc
    _ = ∑ t : ↥(prefixHeights T), jumpExcess A u t * f t := by
      simp only [f,Finset.mul_sum,mul_assoc]
    _ = _ := by
      rw [weighted_prefix hA hb]
      apply Finset.sum_congr rfl
      intro i _
      unfold f
      rw [weighted_prefix hA hb T u (fun y => sincSquared R (copyOrdinate T i-y)),Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring

theorem energy_schur :
    ∃ C : ℝ, 0 < C ∧ ∀ {A T R : ℝ}, 0 < A → cutoff A = ∅ → 0 ≤ T → 1 ≤ R →
      ∀ u : ℝ, windowEnergy (prefixHeights T) (jumpExcess A u) R ≤
        C * Real.log (T+3) * realSum T (fun z => coshDefect u z ^ 2) := by
  obtain ⟨C,hC,hrow⟩ := exists_actual_cauchy_row_bound
  refine ⟨2*C,by positivity,?_⟩
  intro A T R hA hb hT hR u
  rw [energy_copies hA hb (zero_lt_one.trans_le hR),← sumCopies]
  apply symmetric_kernel_quadratic_le_row_bound Finset.univ
    (fun i : Copies T => coshDefect u i.1.1)
    (fun i k => sincSquared R (copyOrdinate T i - copyOrdinate T k))
  · exact fun _ _ _ _ => sincSquared_nonneg _ _
  · intro i _ k _
    rw [sincSquared,sincSquared,
      show R * (copyOrdinate T i - copyOrdinate T k) / 2 =
        -(R * (copyOrdinate T k - copyOrdinate T i) / 2) by ring, Real.sinc_neg]
  · intro i _
    apply (Finset.sum_le_sum fun k _ => sinc_cauchy hR (copyOrdinate T i-copyOrdinate T k)).trans
    rw [← Finset.mul_sum,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hrow T hT _) (by norm_num)

/-- The exponent maximum, with an exact nonnegative gap. -/
theorem ingham_gap {a : ℝ} (ha : a ≤ 1 / 2) :
    6 - 2*Real.sqrt 6 - (3*(1-(1/2+a))/(2-(1/2+a)) + 2*a) =
      (2*(3/2-a)-Real.sqrt 6)^2 / (2*(3/2-a)) := by
  have hd : 0 < 3/2-a := by linarith
  rw [show 2-(1/2+a) = 3/2-a by ring]
  have hp : 0 < 3-2*a := by linarith
  field_simp [hp.ne']
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]

private theorem one_layer {T C : ℝ} (hL : 1 ≤ Real.log T) (hT : 1 ≤ T) (hC : 0 < C)
    (h : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 1, let q := 3 * (1 - σ) / (2 - σ)
      rightInclusiveCount T σ ≤ C * T ^ q * (Real.log T) ^ (3 + q)) (a : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) :
    rightInclusiveCount T (1/2+a) * (Real.exp 1 * T^(2*a)) ≤
      Real.exp 1 * C * T^(6-2*Real.sqrt 6) * (Real.log T)^4 := by
  let q := 3*(1-(1/2+a))/(2-(1/2+a))
  have hq : q ≤ 1 := by
    unfold q
    rw [div_le_iff₀ (by linarith : (0:ℝ) < 2-(1/2+a))]
    linarith
  have hx : q+2*a ≤ 6-2*Real.sqrt 6 := by
    apply sub_nonneg.mp
    unfold q
    rw [ingham_gap ha']
    exact div_nonneg (sq_nonneg _) (by linarith)
  have h₁ := h (1/2+a) ⟨by linarith,by linarith⟩
  have h₂ : (Real.log T)^(3+q) ≤ (Real.log T)^4 := by
    convert Real.rpow_le_rpow_of_exponent_le hL (show 3+q ≤ (4:ℝ) by linarith) using 1
    norm_cast
  have htp := zero_lt_one.trans_le hT
  have hlp := zero_lt_one.trans_le hL
  apply (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ Real.exp 1 * T^(2*a))).trans
  calc
    _ = Real.exp 1 * C * T^(q+2*a) * (Real.log T)^(3+q) := by
      rw [Real.rpow_add htp]
      unfold q
      ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hT hx) (by positivity)) h₂ (by positivity) (by positivity)

private def layerWeight (T : ℝ) (k : ℕ) (z : ℂ) :=
  (if 1/2 + (k:ℝ)/(2*Real.log T) ≤ z.re then (1:ℝ) else 0) *
    (Real.exp 1 * T^(2*((k:ℝ)/(2*Real.log T))))

private theorem layer_nonneg {T : ℝ} (hT : 1 ≤ T) (k : ℕ) (z : ℂ) :
    0 ≤ layerWeight T k z := by
  have ht := zero_lt_one.trans_le hT
  unfold layerWeight
  split <;> positivity

private theorem layer_majorant {T : ℝ} (hL : 1 ≤ Real.log T) (hT : 1 ≤ T)
    {z : ℂ} (hz : z ∈ cutoff T) (hr : 1 / 2 ≤ z.re) :
    Real.exp (2*Real.log T*(z.re-1/2)) ≤
      ∑ k ∈ Finset.range (⌊Real.log T⌋₊+1), layerWeight T k z := by
  let L := Real.log T
  let x := 2*L*(z.re-1/2)
  have hp : 0 < L := zero_lt_one.trans_le hL
  have hx : 0 ≤ x := mul_nonneg (by positivity) (sub_nonneg.mpr hr)
  have hx' : x ≤ L := by
    unfold x
    nlinarith [mul_nonneg hp.le (sub_nonneg.mpr (mem_cutoff.mp hz).1.2.2.le)]
  have hk : ⌊x⌋₊ ∈ Finset.range (⌊Real.log T⌋₊+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hx'))
  apply le_trans _ (Finset.single_le_sum (f:=fun k => layerWeight T k z)
    (fun k _ => layer_nonneg hT k z) hk)
  have he : 1/2 + (⌊x⌋₊:ℝ)/(2*L) ≤ z.re := by
    rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
    exact (Nat.floor_le hx).trans_eq (mul_comm _ _)
  rw [layerWeight,if_pos he,one_mul,Real.rpow_def_of_pos (zero_lt_one.trans_le hT),
    ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change x ≤ 1 + L*(2*((⌊x⌋₊:ℝ)/(2*L)))
  rw [show L*(2*((⌊x⌋₊:ℝ)/(2*L))) = ⌊x⌋₊ by field_simp]
  linarith [Nat.lt_floor_add_one x]

private theorem layer_sum {T C : ℝ} (hL : 1 ≤ Real.log T) (hT : 1 ≤ T) (hC : 0 < C)
    (h : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 1, let q := 3 * (1 - σ) / (2 - σ)
      rightInclusiveCount T σ ≤ C * T ^ q * (Real.log T) ^ (3 + q)) :
    realSum T (fun z => ∑ k ∈ Finset.range (⌊Real.log T⌋₊+1), layerWeight T k z) ≤
      2 * Real.exp 1 * C * T^(6-2*Real.sqrt 6) * (Real.log T)^5 := by
  let L := Real.log T
  have hp : 0 < L := zero_lt_one.trans_le hL
  have ht := zero_lt_one.trans_le hT
  let K := Finset.range (⌊L⌋₊+1)
  let B := Real.exp 1 * C * T^(6-2*Real.sqrt 6) * L^4
  have hl (k : ℕ) (hk : k ∈ K) : realSum T (layerWeight T k) ≤ B := by
    have hk' : (k:ℝ) ≤ L :=
      (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).trans (Nat.floor_le hp.le)
    have hu : (k:ℝ)/(2*L) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hn : 0 ≤ (k:ℝ)/(2*L) := by positivity
    unfold layerWeight
    rw [realSum_mul_const]
    exact one_layer hL hT hC h _ hn hu
  have he : realSum T (fun z => ∑ k ∈ K, layerWeight T k z) =
      ∑ k ∈ K, realSum T (layerWeight T k) := by
    simp only [realSum,Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [he]
  apply (Finset.sum_le_sum hl).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  have hc : (K.card:ℝ) ≤ 2*L := by
    simp only [K,Finset.card_range,Nat.cast_add,Nat.cast_one]
    change 1 ≤ L at hL
    linarith [Nat.floor_le hp.le]
  apply (mul_le_mul_of_nonneg_right hc (show 0 ≤ B by unfold B; positivity)).trans_eq
  unfold B L
  ring

theorem energy_ingham :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ {A R : ℝ}, 0 < A → cutoff A = ∅ → 1 ≤ R →
      windowEnergy (prefixHeights T) (jumpExcess A (Real.log T)) R ≤
        C * T^(6-2*Real.sqrt 6) * (Real.log T)^6 := by
  obtain ⟨C,hC,h⟩ := exists_ingham_density_sharp_log_profile
  obtain ⟨D,hD,hs⟩ := energy_schur
  refine ⟨8 * D * Real.exp 1 * C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 16),eventually_ge_atTop (3:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with T hT h3 hL
  intro A R hA hb hR
  have ht : 1 ≤ T := by linarith
  have ht' : 0 < T := by linarith
  have hL' : 0 < Real.log T := by linarith
  let f := fun z => ∑ k ∈ Finset.range (⌊Real.log T⌋₊+1), layerWeight T k z
  have hf (z : ℂ) : 0 ≤ f z := Finset.sum_nonneg fun k _ => layer_nonneg ht k z
  have point (z : ℂ) (hz : z ∈ cutoff T) :
      coshDefect (Real.log T) z ^ 2 ≤ f z + f (reflect z) := by
    have aux (w : ℂ) (hw : w ∈ cutoff T) (hr : 1 / 2 ≤ w.re) :
        coshDefect (Real.log T) w ^ 2 ≤ f w := by
      apply le_trans _ (layer_majorant hL ht hw hr)
      let x := Real.log T*(w.re-1/2)
      have hx : 0 ≤ x := mul_nonneg hL'.le (sub_nonneg.mpr hr)
      have h₁ : coshDefect (Real.log T) w ≤ Real.exp x := by
        change Real.cosh x - 1 ≤ Real.exp x
        rw [Real.cosh_eq]
        linarith [Real.exp_le_exp.mpr (show -x ≤ x by linarith)]
      apply (pow_le_pow_left₀ (coshDefect_nonneg _ _) h₁ 2).trans_eq
      rw [pow_two,← Real.exp_add]
      unfold x
      congr 1
      ring
    rcases le_total (1/2) z.re with hr|hr
    · exact le_add_of_le_of_nonneg (aux z hz hr) (hf _)
    · have he : coshDefect (Real.log T) z = coshDefect (Real.log T) (reflect z) := by
        rw [coshDefect,coshDefect,reflect_re,
          show Real.log T*(1-z.re-1/2) = -(Real.log T*(z.re-1/2)) by ring,Real.cosh_neg]
      rw [he]
      exact le_add_of_nonneg_of_le (hf _) (aux _ (reflect_mem hz) (by rw [reflect_re]; linarith))
  have hsum := realSum_mono T _ _ point
  rw [realSum_add,realSum_reflect] at hsum
  have hl := layer_sum hL ht hC (h T hT)
  have hlog : Real.log (T+3) ≤ 2*Real.log T := by
    rw [two_mul,← Real.log_mul ht'.ne' ht'.ne']
    exact Real.log_le_log (by linarith) (by nlinarith)
  apply (hs hA hb ht'.le hR _).trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hlog hD.le)
    (hsum.trans (add_le_add hl hl)) (realSum_nonneg _ _ fun _ _ => sq_nonneg _)
      (by positivity)).trans_eq
  ring

end RiemannResearch.Analysis.PrimeMellinWindowEnergy
