import RiemannResearch.Analysis.FMZDistinctComparison
import RiemannResearch.Analysis.FMZTwinDiagonal
import RiemannResearch.Analysis.FMZCopySampling
import RiemannResearch.Analysis.FMZUnitSampling
import RiemannResearch.Analysis.FMZTwinFrequencies
import RiemannResearch.Analysis.PrimeWordTowerMoments
import RiemannResearch.Analysis.ActualZeroCountUpper
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Distinct heights recover the number of twins at the square cutoff

Source: FMZ · Haar · Primes, equal-heights. The sieved estimate allows the
square cutoff itself. No simplicity, spacing, or pair-law input.
-/

noncomputable section
open Zeta23 Filter
open scoped Topology
namespace RiemannResearch.Analysis.FMZSampling
open ActualZeroOrdinate PrimeWordSampling

private theorem log_sq_over :
    Tendsto (fun x : ℝ => (Real.log x)^2 / x) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp Real.tendsto_log_atTop
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  simp [Real.exp_neg, Real.exp_log hx, div_eq_mul_inv]

private theorem ratio_loglog :
    Tendsto (fun x : ℝ => (1 + Real.log (Real.log (3*x))) / Real.log x) atTop (𝓝 0) := by
  have h3 : Tendsto (fun x : ℝ => 3*x) atTop atTop :=
    tendsto_atTop_mono' _ (by filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx;
                              exact show id x ≤ 3 * x by dsimp; linarith) tendsto_id
  have hu := Real.tendsto_log_atTop.comp h3
  have h : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hv := ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hu).add (h.comp hu)
  have hw := ((tendsto_const_nhds (x := Real.log 3)).div_atTop
    Real.tendsto_log_atTop).add (tendsto_const_nhds (x := (1:ℝ)))
  have hr := hv.mul hw
  rw [zero_add,zero_mul] at hr
  apply hr.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have hx0 := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have ht := Real.log_pos (by norm_num : (1:ℝ) < 3)
  have hp := add_pos ht hl
  dsimp only [Function.comp_apply]
  rw [Real.log_mul (by norm_num : (3:ℝ) ≠ 0) hx0.ne']
  field_simp

theorem noise_zero (C : ℝ) :
    Tendsto (fun X : ℕ => noise X (discrepancy X ((X:ℝ)^2) C)) atTop (𝓝 0) := by
  let f := fun x : ℝ => (1 + Real.log (Real.log (3*x))) / Real.log x
  have h : Tendsto f atTop (𝓝 0) := ratio_loglog
  have hh := ((h.const_mul (6 * Real.log 4 * C)).add
    (((h.pow 2).mul log_sq_over).const_mul (C^2))).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  norm_num at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 2] with X hX
  have hx : (1:ℝ) < X := by exact_mod_cast hX
  have hl := Real.log_pos hx
  have hx0 := zero_lt_one.trans hx
  simp only [Function.comp_apply, f, noise, discrepancy]
  field_simp
  ring

private theorem upper_square (A : ℝ) (hA : 1 ≤ A) :
    ∃ D : ℝ, ∀ X : ℕ, 3 ≤ X →
    let T := (X:ℝ)^2
    let B := A * Real.log (T+3)
    upper X T B B ≤ Real.sqrt (D / X) := by
  obtain ⟨C,hC,h⟩ := exists_count_le_height_log
  let J := 6 * Real.sqrt (2 * Real.pi) * Real.exp (1 / 2 : ℝ)
  refine ⟨2 * C * (4 * A)^3 * (18 * J) * 4 * ((2 * Real.pi)^2 * 4)^2,?_⟩
  intro X hx T B
  have hr : (3:ℝ) ≤ X := by exact_mod_cast hx
  have h0 : 0 < (X:ℝ) := by linarith
  have hl : 0 < Real.log X := Real.log_pos (by linarith)
  have ht : 9 ≤ T := by unfold T; nlinarith
  have ha : 0 < A := by linarith
  have hB : 0 ≤ B := mul_nonneg ha.le (Real.log_nonneg (by linarith))
  have hN := h T ht
  have he : Real.log T = 2 * Real.log X := by unfold T; rw [Real.log_pow]; norm_num
  rw [he] at hN
  have hu : B ≤ 4 * A * Real.log X := by
    have hu := Real.log_le_log (by linarith : 0 < T+3) (show T+3 ≤ T*T by nlinarith)
    rw [Real.log_mul (by linarith) (by linarith), he] at hu
    unfold B
    linarith only [mul_le_mul_of_nonneg_left hu ha.le]
  have hc : cost (T + 1 + 4 * ((X:ℝ) + 1)^2) ≤ J * (18 * T) := by
    unfold cost
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    dsimp [T]
    nlinarith
  have hs : siteSq X T ≤ (2 * Real.pi)^2 * (4 * X) / (T * Real.log X)^2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      (sq_nonneg _)
  have hc0 : 0 ≤ cost (T + 1 + 4 * ((X:ℝ) + 1)^2) := by
    unfold cost; positivity
  have hs0 : 0 ≤ siteSq X T := by unfold siteSq; positivity
  unfold upper
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ C * T * (2 * Real.log X) * (4 * A * Real.log X) ^ 2 *
        (4 * A * Real.log X * (J * (18 * T) *
        (4 * ((X:ℝ) * ((2 * Real.pi)^2 * (4 * X) / (T * Real.log X)^2)^2)))) := by
      have hj : 0 ≤ J := by unfold J; positivity
      gcongr
    _ = _ := by
      dsimp only [T]
      field_simp

/-- Uniform quantitative input for summing signed errors over dyadic blocks. -/
theorem square_decay (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      |distinct X ((X:ℝ)^2) - twinCount (block X)| ≤
        C * ((1 + Real.log (Real.log (3*X))) / Real.log X) := by
  obtain ⟨C,A,hC,hA,he⟩ := signed_comparison rh
  obtain ⟨D,hD⟩ := upper_square A hA
  have hq := ratio_loglog.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hz := log_sq_over.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hk := Real.log_pos (by norm_num : (1:ℝ) < 4)
  refine ⟨6 * Real.log 4 * C + C^2 + Real.sqrt |D|,by positivity,?_⟩
  filter_upwards [he, eventually_ge_atTop 3, hq.eventually (gt_mem_nhds zero_lt_one),
    hz.eventually (gt_mem_nhds zero_lt_one), (Real.tendsto_log_atTop.comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (1:ℝ))]
    with X hx hX hq' hz' hl
  let T := (X:ℝ)^2
  have hr : (3:ℝ) ≤ X := by exact_mod_cast hX
  have ht : 9 ≤ T := by unfold T; nlinarith
  have htop := Real.log_le_log (by linarith : 0 < T+3) (show T+3 ≤ T*T by nlinarith)
  rw [Real.log_mul (by linarith) (by linarith),
    show Real.log T = 2 * Real.log X by unfold T; rw [Real.log_pow]; norm_num] at htop
  have h := hx T ht (by linarith) _ (Or.inl rfl)
  let L := Real.log X
  let R := 1 + Real.log (Real.log (3*X))
  let q := R/L
  have hL : 1 ≤ L := hl
  have hL0 : 0 < L := by linarith
  have h0 : (0:ℝ) < X := by linarith
  have hR : 1 ≤ R := le_add_of_nonneg_right (Real.log_nonneg (hL.trans
    (Real.log_le_log h0 (by linarith))))
  have hq1 : q ≤ 1 := le_of_lt hq'
  have hq0 : 0 ≤ q := div_nonneg (by linarith) hL0.le
  have hz1 : L^2 / X ≤ 1 := le_of_lt hz'
  have hsmall : R^2 / X ≤ q := by
    calc
      _ = q^2 * (L^2/X) := by dsimp only [q]; field_simp
      _ ≤ q * 1 := mul_le_mul (by nlinarith : q^2 ≤ q)
        hz1 (by positivity) hq0
      _ = q := mul_one _
  have hnoise : noise X (discrepancy X T C) =
      6 * Real.log 4 * C * q + C^2 * (R^2 / X) := by
    change C * X * R / T * (2 * (Real.log 4 * (3 * X) / L)) +
      X * (C * X * R / T)^2 = _
    dsimp only [q,T]
    field_simp
    ring
  have hroot : Real.sqrt (D / X) ≤ Real.sqrt |D| * q := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow, Real.sq_sqrt (abs_nonneg D)]
    refine (div_le_div_of_nonneg_right (le_abs_self D) h0.le).trans ?_
    rw [div_eq_mul_one_div]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have hxl : L^2 ≤ X := by simpa using (div_le_iff₀ h0).mp hz1
    dsimp only [q]
    rw [div_pow]
    rw [div_le_div_iff₀ h0 (by positivity), one_mul]
    exact hxl.trans (le_mul_of_one_le_left h0.le (by nlinarith))
  refine h.trans ((add_le_add le_rfl (hD X hX)).trans ?_)
  rw [hnoise, add_mul, add_mul]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsmall (by positivity))) hroot

theorem potential_zero :
    Tendsto (fun x : ℝ => (1 + Real.log (Real.log (3*x)))^2 / Real.log x) atTop (𝓝 0) := by
  have hg : Tendsto (fun x : ℝ => 3*x) atTop atTop :=
    tendsto_atTop_mono' _ (by filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
                              exact show id x ≤ 3 * x by dsimp; linarith) tendsto_id
  have hp := Real.tendsto_log_atTop.comp hg
  have he : Tendsto (fun x : ℝ => Real.exp 1 * Real.log (3*x)) atTop atTop := by
    apply tendsto_atTop_mono' _ _ hp
    filter_upwards [hp.eventually (eventually_ge_atTop (0:ℝ))] with x hx
    exact le_mul_of_one_le_left hx (Real.one_le_exp_iff.mpr zero_le_one)
  have hv := ((tendsto_const_nhds (x := Real.log 3)).div_atTop
    Real.tendsto_log_atTop).add (tendsto_const_nhds (x := (1:ℝ)))
  have hs := ((log_sq_over.comp he).mul_const (Real.exp 1)).mul hv
  rw [zero_mul,zero_mul] at hs
  apply hs.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have h0 := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have hp' := Real.log_pos (by linarith : 1 < 3*x)
  simp only [Function.comp_apply]
  rw [Real.log_mul (Real.exp_pos _).ne' hp'.ne', Real.log_exp]
  rw [Real.log_mul (by norm_num : (3:ℝ) ≠ 0) h0.ne'] at hp' ⊢
  field_simp

theorem recovery (rh : RiemannHypothesis) :
    Tendsto (fun X : ℕ => distinct X ((X:ℝ)^2) - twinCount (block X)) atTop (𝓝 0) := by
  obtain ⟨C,_,he⟩ := square_decay rh
  have h := (ratio_loglog.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C
  rw [mul_zero] at h
  apply squeeze_zero_norm' _ h
  filter_upwards [he] with X hx
  rw [Real.norm_eq_abs]
  exact hx

theorem signed_lower (rh : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, -ε < distinct X ((X:ℝ)^2) := by
  filter_upwards [(recovery rh).eventually (lt_mem_nhds (neg_lt_zero.mpr hε))] with X hX
  have hp := Nat.cast_nonneg (α := ℝ) (twinCount (block X))
  change -ε < distinct X ((X:ℝ)^2) - twinCount (block X) at hX
  linarith

theorem twins_iff_distinct (rh : RiemannHypothesis) :
    Twins ↔ ∀ N : ℕ, ∃ j ≥ N, 1/2 < distinct (2^j) (((2^j:ℕ):ℝ)^2) := by
  have hp : Tendsto (fun j : ℕ => (2:ℕ)^j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<2)
  have h := ((recovery rh).comp hp).norm
  rw [norm_zero] at h
  obtain ⟨M,hM⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)))
  apply twins_iff_moments (M := M)
  intro j hj
  have hu := hM j hj
  change ‖distinct (2^j) (((2^j:ℕ):ℝ)^2) - twinCount (block (2^j))‖ < 1/2 at hu
  simpa only [Real.norm_eq_abs, block, dyadic, mul_comm (2:ℕ) (2^j)] using hu

end RiemannResearch.Analysis.FMZSampling
