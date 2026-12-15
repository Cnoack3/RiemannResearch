import RiemannResearch.Analysis.FZVerticalAssembly
import RiemannResearch.Analysis.FZShiftUniformity
import Mathlib.Tactic

/-!
# Two ordinary logarithmic tapers supply the vertical moment

Li and Radziwiłł, IMRN 2015, Theorem 3 (https://arxiv.org/abs/1208.2684)
is a fixed-shift theorem. We keep the uniform approximation and the
restriction inequality separate from that fixed-shift input.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

open InghamMollifier
open scoped ENNReal

def logStep (k : ℕ) := Real.log ((k : ℝ) + 1) - Real.log k

theorem taper_clear {X Y : ℕ} (hx : 1 ≤ X) (hy : X < Y) (s : ℂ) :
    ((Real.log Y - Real.log X : ℝ) : ℂ) * flatError X Y s =
      ∑ k ∈ Finset.Ico X Y, (logStep k : ℂ) * (riemannZeta s * mollifier k s - 1) := by
  have hp := Real.log_lt_log (by exact_mod_cast hx : 0 < (X : ℝ))
    (show (X : ℝ) < (Y : ℝ) by exact_mod_cast hy)
  rw [flat_error_sum hx hy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, ← Complex.ofReal_mul, taperWeight, mul_div_cancel₀ _ (sub_pos.mpr hp).ne']
  rfl

theorem two_taper_identity {X Y : ℕ} (hx : 1 < X) (hy : X < Y) (t : ℝ) :
    ((Real.log Y - Real.log X : ℝ) : ℂ) * productError X Y t =
      (Real.log Y : ℂ) * productError 1 Y t - (Real.log X : ℂ) * productError 1 X t := by
  have h₁ := taper_clear (le_refl 1) hx (linePoint t)
  have h₂ := taper_clear (le_refl 1) (hx.trans hy) (linePoint t)
  simp only [Nat.cast_one, Real.log_one, sub_zero] at h₁ h₂
  change _ * flatError X Y (linePoint t) = _ * flatError 1 Y (linePoint t) -
    _ * flatError 1 X (linePoint t)
  rw [taper_clear hx.le hy, h₁, h₂, eq_sub_iff_add_eq, add_comm]
  exact Finset.sum_Ico_consecutive _ hx.le hy.le

theorem two_taper_square {X Y : ℕ} (hx : 1 < X) (hy : X < Y) {D : ℝ}
    (hd : Real.log Y ≤ D * (Real.log Y - Real.log X)) (t : ℝ) :
    ‖productError X Y t‖ ^ 2 ≤
      2 * D ^ 2 * (‖productError 1 X t‖ ^ 2 + ‖productError 1 Y t‖ ^ 2) := by
  have h0 : 0 < Real.log X := Real.log_pos (by exact_mod_cast hx)
  have hp := Real.log_lt_log (by exact_mod_cast hx.le : 0 < (X : ℝ))
    (show (X : ℝ) < (Y : ℝ) by exact_mod_cast hy)
  have h := norm_sub_le ((Real.log Y : ℂ) * productError 1 Y t)
    ((Real.log X : ℂ) * productError 1 X t)
  rw [← two_taper_identity hx hy] at h
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hp),
    abs_of_pos h0, abs_of_pos (h0.trans hp)] at h
  have h' : ‖productError X Y t‖ ≤ D * (‖productError 1 X t‖ + ‖productError 1 Y t‖) := by
    apply (mul_le_mul_iff_right₀ (sub_pos.mpr hp)).mp
    linarith only [h, mul_le_mul_of_nonneg_right hd (norm_nonneg (productError 1 Y t)),
      mul_le_mul_of_nonneg_right (hp.le.trans hd) (norm_nonneg (productError 1 X t))]
  refine (pow_le_pow_left₀ (norm_nonneg _) h' 2).trans ?_
  linarith only [mul_nonneg (sq_nonneg D)
    (sq_nonneg (‖productError 1 X t‖ - ‖productError 1 Y t‖))]

def TaperSamples (α θ U : ℝ) : Prop :=
  ∃ D B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∃ X Y : ℕ,
    1 < X ∧ X < Y ∧ (Y : ℝ) ≤ shellRadius n ∧ shellRadius n ^ θ ≤ 2 * X ∧
    Real.log Y ≤ D * (Real.log Y - Real.log X) ∧
    ∀ u : ℝ, |u| ≤ U →
      shellMoment α (shellRadius n) u 1 X ≤ B * shellRadius n ∧
      shellMoment α (shellRadius n) u 1 Y ≤ B * shellRadius n

theorem flat_of_taper {α θ U : ℝ} (h : TaperSamples α θ U) :
    FlatSamples α θ U := by
  obtain ⟨D, B, hB, h⟩ := h
  refine ⟨4 * D ^ 2 * B, by positivity, ?_⟩
  filter_upwards [h] with n hn
  obtain ⟨X, Y, hx, hy, hy', hx', hd, hs⟩ := hn
  refine ⟨X, Y, hx.le, hy, hy', hx', fun u hu => ?_⟩
  obtain ⟨hsx, hsy⟩ := hs u hu
  unfold shellMoment at *
  refine (Finset.sum_le_sum (fun (j : ℤ) _ => two_taper_square hx hy hd ((j : ℝ) / α + u))).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  exact (mul_le_mul_of_nonneg_left (add_le_add hsx hsy) (by positivity : 0 ≤ 2 * D ^ 2)).trans_eq
    (by ring)

theorem verticalMoment_of_tapers {α κ H : ℝ} (ha : 0 < α) (hk : 6 < κ)
    (hs : TaperSamples α (6 / κ) (H + 1 / α)) : VerticalMoment α κ 8 H :=
  verticalMoment_of_flat ha hk (flat_of_taper hs)

/-- Uncentered sample sum for an ordinary logarithmic taper. -/
def ordinaryEnergy (α R u : ℝ) (K : ℕ) :=
  ∑ j ∈ heightShell R, ‖riemannZeta (linePoint ((j : ℝ) / α + u)) *
    flatMollifier 1 K (linePoint ((j : ℝ) / α + u))‖ ^ 2

theorem error_le_energy (α u : ℝ) {R : ℝ} (hr : 1 ≤ R) (K : ℕ) :
    shellMoment α R u 1 K ≤ 2 * ordinaryEnergy α R u K + 8 * R := by
  have hc : ((heightShell R).card : ℝ) ≤ 4 * R := by
    unfold heightShell
    have hm : ⌈R⌉ ≤ ⌈4 / 3 * R⌉ := Int.ceil_mono (by linarith)
    rw [Int.card_Ico, ← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (by omega)]
    push_cast
    linarith [Int.le_ceil R, Int.ceil_lt_add_one (4 / 3 * R)]
  have h (x : ℂ) : ‖x - 1‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x 1) 2).trans ?_
    rw [norm_one]
    nlinarith [sq_nonneg (‖x‖ - 1)]
  unfold shellMoment productError ordinaryEnergy
  refine (Finset.sum_le_sum (fun (j : ℤ) _ => h (riemannZeta (linePoint ((j : ℝ) / α + u)) *
    flatMollifier 1 K (linePoint ((j : ℝ) / α + u))))).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  linarith

/-- The comparison variable F can be the smoothed periodization minus
its integral. Translates may be reduced modulo one before comparison.
The analytic hypotheses are pointwise decay, uniform approximation
and restriction on sets of large measure. -/
def ShiftCertificate (α U : ℝ) (K : ℕ → ℕ) : Prop :=
  ∃ (D : ℝ) (F P : ℕ → ℝ → ℝ) (r : ℕ → ℝ) (m : ℝ≥0∞),
    0 ≤ D ∧ m < volume (Icc (0 : ℝ) 1) ∧ Tendsto r atTop atTop ∧
    (∀ n, Measurable (P n)) ∧
    (∀ v ∈ Icc (0 : ℝ) 1, ∀ᶠ n in atTop, |F n v| ≤ 1 / (r n) ^ 2) ∧
    (∀ᶠ n in atTop, ∀ v ∈ Icc (0 : ℝ) 1, |F n v - P n v| ≤ 1 / (r n) ^ 2) ∧
    (∀ᶠ n in atTop, Restriction (P n) m (r n)) ∧
    ∀ᶠ n in atTop, ∀ u : ℝ, |u| ≤ U → ∃ v ∈ Icc (0 : ℝ) 1,
      ordinaryEnergy α (shellRadius n) u (K n) ≤ (D + F n v) * shellRadius n

theorem uniform_of_certificate {α U : ℝ} {K : ℕ → ℕ} (h : ShiftCertificate α U K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ u : ℝ, |u| ≤ U →
      shellMoment α (shellRadius n) u 1 (K n) ≤ B * shellRadius n := by
  obtain ⟨D, F, P, r, m, hD, hm, hr, hP, hF, ha, hb, hc⟩ := h
  refine ⟨2 * (D + 1) + 8, by positivity, ?_⟩
  filter_upwards [fixed_to_uniform hm hr hP hF ha hb, hc, hr.eventually (eventually_ge_atTop 3)]
    with n hn hu h3
  intro u hu'
  obtain ⟨v, hv, he⟩ := hu u hu'
  have hd : F n v ≤ 1 := (le_abs_self _).trans ((hn v hv).trans
    ((div_le_one (by linarith : 0 < r n)).mpr h3))
  linarith only [mul_le_mul_of_nonneg_right hd (zero_le_one.trans (shell_one n)),
    he, error_le_energy α u (shell_one n) (K n)]

theorem taper_of_certificates {α U θ D : ℝ} {X Y : ℕ → ℕ}
    (hx : ShiftCertificate α U X) (hy : ShiftCertificate α U Y)
    (h : ∀ᶠ n in atTop, 1 < X n ∧ X n < Y n ∧ (Y n : ℝ) ≤ shellRadius n ∧
      shellRadius n ^ θ ≤ 2 * X n ∧ Real.log (Y n) ≤ D * (Real.log (Y n) - Real.log (X n))) :
    TaperSamples α θ U := by
  obtain ⟨A, hA, hs⟩ := uniform_of_certificate hx
  obtain ⟨B, hB, ht⟩ := uniform_of_certificate hy
  refine ⟨D, A + B, by positivity, ?_⟩
  filter_upwards [h, hs, ht] with n hn h₁ h₂
  obtain ⟨h1, h2, h3, h4, h5⟩ := hn
  refine ⟨X n, Y n, h1, h2, h3, h4, h5, fun u hu => ?_⟩
  have hr := zero_le_one.trans (shell_one n)
  exact ⟨(h₁ u hu).trans (mul_le_mul_of_nonneg_right (by linarith) hr),
    (h₂ u hu).trans (mul_le_mul_of_nonneg_right (by linarith) hr)⟩

end RiemannResearch.Analysis.FZInterval
