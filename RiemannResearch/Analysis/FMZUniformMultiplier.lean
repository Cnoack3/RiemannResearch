/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.FMZSplitFrequencyTails
import RiemannResearch.Analysis.FMZSmallFrequencyNecessity
import RiemannResearch.Analysis.FMZCriticalSobolev
import RiemannResearch.Analysis.FMZOrdinateBlock
import RiemannResearch.Analysis.FMZSignedRowNorm
import RiemannResearch.Analysis.FMZPrimeQuantitativeEndpoint
import RiemannResearch.Analysis.CriticalSobolevOrdinateLaw
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Uniform signed Fourier multipliers for the orbit Gram law

We use the actual-ordinate split bound and the reciprocal-height lower bound
in the project. The arithmetic multiplier comes from Ford–Meng–Zaharescu,
https://arxiv.org/abs/1511.06814. The comparison below is pointwise in
the mode. Its Sobolev exponent is independent of the dimension because
one does not sum the errors in this step.
-/

noncomputable section
open Filter Zeta23 RiemannResearch.Fourier
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.OrbitGram
open GeneralFrequencyFMZ ActualZeroOrdinate FMZCriticalSobolev FMZQuantitativeEndpoint

variable {d : ℕ}

/-- Weight on a Fourier amplitude, before squaring in the Sobolev energy. -/
def cost (s : ℝ) (k : Mode d) : ℝ := (1 + ‖k‖) ^ s

theorem one_le_cost {s : ℝ} (hs : 0 ≤ s) (k : Mode d) : 1 ≤ cost s k :=
  Real.one_le_rpow (by simp) hs

theorem cost_pos (s : ℝ) (k : Mode d) : 0 < cost s k :=
  Real.rpow_pos_of_pos (by positivity) _

theorem cost_sub_le {s : ℝ} (hs : 0 ≤ s) (k l : Mode d) :
    cost s (k - l) ≤ cost s k * cost s l := by
  unfold cost
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  exact Real.rpow_le_rpow (by positivity)
    (by nlinarith [norm_sub_le k l, mul_nonneg (norm_nonneg k) (norm_nonneg l)]) hs

/-- Punctured small-divisor condition, allowing a different budget for each
occurrence of a frequency. The threshold must work for every index. -/
def Small {ι : Type*} (u w : ι → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ i, 0 < |u i| →
    |u i| ≤ Real.exp (-X) → X ≤ ε * w i

/-- Uniform control of the signed multiplier after the arithmetic subtraction. -/
def Uniform {ι : Type*} (u w : ι → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ i, ‖signedMode T (u i)‖ ≤ ε * w i

/-- At reciprocal height no near-constant, nonzero frequency can escape. -/
theorem signed_window_lower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop,
    ∀ u : ℝ, 0 < |u| → |u| ≤ Real.exp (-X) → c * X ≤ ‖signedMode (Real.exp X) u‖ := by
  obtain ⟨c, hc, hlo⟩ := exists_ordinate_small_frequency_lower
  let b := 1 / (Real.pi * Real.exp 1)
  refine ⟨c / 2, by positivity, ?_⟩
  filter_upwards [hlo, eventually_ge_atTop (2 * b / c)] with X hx hb u hi hi'
  have h1 := hx _ hi hi'
  have h2 : ‖ordinateMode (Real.exp X) u‖ ≤ ‖signedMode (Real.exp X) u‖ + b := by
    calc
      _ = ‖signedMode (Real.exp X) u + mainMode u‖ := by simp [signedMode]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl (norm_mainMode_le _))
  linarith only [h1, h2, (div_le_iff₀ hc).mp hb]

/-- Necessity uses only real-frequency phases up to height exp X. -/
theorem Uniform.small {ι : Type*} {u w : ι → ℝ} (h : Uniform u w) : Small u w := by
  obtain ⟨c, hc, hlo⟩ := signed_window_lower
  intro ε hε
  filter_upwards [hlo, Real.tendsto_exp_atTop.eventually (h (c * ε) (by positivity))]
    with X hx hu i hi hi'
  apply le_of_mul_le_mul_left _ hc
  rw [← mul_assoc]
  exact (hx _ hi hi').trans (hu i)

/-- Interpolate the horizontal error between the second moment and its cutoff.
No lattice-point count is needed. -/
theorem cap_bound {C p m L y : ℝ} (hC : 0 ≤ C) (hp : 1 < p) (hp' : p ≤ 2)
    (hL : 0 < L) (hm : 0 ≤ m) (hml : m ≤ L) (hmy : m ≤ y) :
    C / L * m^2 ≤ (C / L^(p-1)) * y^p := by
  have hy : 0 ≤ y := hm.trans hmy
  have h0 : 0 ≤ p := by linarith
  have hb : m^2 ≤ L^((2:ℝ)-p) * y^p := by
    rcases hm.eq_or_lt with h | h
    · rw [← h]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
    calc
      _ = m^((2:ℝ)-p) * m^p := by rw [← Real.rpow_add h, sub_add_cancel, Real.rpow_two]
      _ ≤ _ := mul_le_mul (Real.rpow_le_rpow hm hml (sub_nonneg.mpr hp'))
        (Real.rpow_le_rpow hm hmy h0) (by positivity) (by positivity)
  have he : L^((2:ℝ)-p) * L^(p-1) = L := by
    rw [← Real.rpow_add hL, show 2 - p + (p-1) = 1 by ring, Real.rpow_one]
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ C / L)).trans_eq ?_
  rw [← mul_assoc]
  congr 1
  rw [div_mul_eq_mul_div, div_eq_div_iff (ne_of_gt hL) (by positivity),
    mul_assoc, he]

private theorem clipped_uniform (α : Fin d → ℝ) {s b ε : ℝ} (hs : 1 < s)
    (hε : 0 < ε) : ∀ᶠ T : ℝ in atTop, ∀ k : Mode d,
      min ‖signedMode T (angularHom α k)‖ b ≤ ε * cost s k := by
  obtain ⟨R, hR⟩ := exists_nat_gt (b / ε)
  have hf (k : Mode d) : ∀ᶠ T : ℝ in atTop, ‖signedMode T (angularHom α k)‖ ≤ ε := by
    have h : Tendsto (fun T : ℝ => ‖signedMode T (angularHom α k)‖) atTop (𝓝 0) := by
      simpa [signedMode] using
        ((ordinateMode_limit (angularHom α k)).sub_const (mainMode (angularHom α k))).norm
    exact h.eventually (ge_mem_nhds hε)
  filter_upwards [(eventually_all_finset (latticeCube d R)
    (p := fun k (T : ℝ) => ‖signedMode T (angularHom α k)‖ ≤ ε)).mpr
      (fun k _ => hf k)] with T hT k
  by_cases hk : ‖k‖ ≤ (R : ℝ)
  · exact (min_le_left ..).trans ((hT k (mem_latticeCube k hk)).trans
      (le_mul_of_one_le_right hε.le (one_le_cost (by linarith : 0 ≤ s) k)))
  refine (min_le_right ..).trans ?_
  rw [mul_comm]
  apply (div_le_iff₀ hε).mp
  have h : 1 + ‖k‖ ≤ cost s k := by
    simpa only [cost, Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by simp : (1:ℝ) ≤ 1 + ‖k‖) hs.le
  linarith

/-- Uniform control away from the punctured window, with the entire
possible excess confined to that window. -/
theorem uniform_window {ι : Type*} (α : Fin d → ℝ) {s : ℝ} (hs : 1 < s)
    (k : ι → Mode d) (w : ι → ℝ) (hw : ∀ i, cost s (k i) ≤ w i) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ i,
      let v := angularHom α (k i)
      ‖signedMode T v‖ ≤ ε * w i +
        if 0 < |v| ∧ |v| ≤ Real.exp (-(Real.log T / 4)) then A * Real.log T else 0 := by
  obtain ⟨b, A, K, _, hA, hK, hsplit⟩ := eventually_signedMode_split_frequency
  refine ⟨A, hA, ?_⟩
  intro ε hε
  let p := min s 2
  have hp : 1 < p := lt_min hs (by norm_num)
  have hp' : p ≤ 2 := min_le_right ..
  let M := (2*Real.pi)*∑ j, |α j|
  have hM : 0 ≤ M := by unfold M; positivity
  let δ := ε / 2
  have hd : 0 < δ := by unfold δ; positivity
  let rate := fun T : ℝ => K * ((Real.log (Real.log T))^2 / (Real.log T)^(p-1)) * M^p
  have hr : Tendsto rate atTop (𝓝 0) := by
    have hr' := (isLittleO_log_rpow_rpow_atTop (2:ℝ)
      (sub_pos.mpr hp)).tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
    simpa only [rate, Function.comp_def, Real.rpow_two, mul_zero, zero_mul]
      using (hr'.const_mul K).mul_const (M^p)
  have hc := clipped_uniform α (s := s) (b := b) hs hd
  filter_upwards [hsplit, hc, hr.eventually (ge_mem_nhds hd),
    Real.tendsto_log_atTop.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1]
    with T he hclip hrate hL hlog i
  let L := Real.log T
  let J := L / (16 * Real.log L)
  let u := angularHom α (k i)
  let m := min |u| J
  change 1 ≤ L at hL
  change 1 ≤ Real.log L at hlog
  have hL' : 0 < L := by linarith
  have hj : 0 ≤ J := div_nonneg hL'.le (by linarith)
  have hm : 0 ≤ m := le_min (abs_nonneg _) hj
  have hmL : m ≤ L := (min_le_right ..).trans (div_le_self hL'.le (by linarith))
  have hmu : m ≤ M * (1 + ‖k i‖) :=
    (min_le_left ..).trans ((angularFrequency_bound α (k i)).trans
      (mul_le_mul_of_nonneg_left (by linarith) hM))
  have h1 := (hclip (k i)).trans (mul_le_mul_of_nonneg_left (hw i) hd.le)
  have h3 : K * horizontalLogRate T * m^2 ≤ δ * w i := by
    have hh := mul_le_mul_of_nonneg_left
      (cap_bound (sq_nonneg (Real.log L)) hp hp' hL' hm hmL hmu) hK
    rw [Real.mul_rpow hM (by positivity), ← mul_assoc, ← mul_assoc, ← mul_assoc] at hh
    have hw'' : (1 + ‖k i‖) ^ p ≤ w i :=
      (Real.rpow_le_rpow_of_exponent_le (by simp) (min_le_left s 2)).trans (hw i)
    exact hh.trans (mul_le_mul hrate hw'' (by positivity) hd.le)
  have h4 := he u
  change ‖signedMode T u‖ ≤ min ‖signedMode T u‖ b +
    (if 0 < |u| ∧ |u| ≤ Real.exp (-(L / 4)) then A * L else 0) +
    K * horizontalLogRate T * m^2 at h4
  refine h4.trans ((add_le_add (add_le_add h1 le_rfl) h3).trans_eq ?_)
  change δ * w i + _ + δ * w i = ε * w i + _
  unfold δ; ring

/-- Any family of labels, with repetitions, and any budgets dominating
the costs of the labels. In particular labels can be differences, with the
product of the costs of their two endpoints as budget. -/
theorem uniform_iff_small {ι : Type*} (α : Fin d → ℝ) {s : ℝ} (hs : 1 < s)
    (k : ι → Mode d) (w : ι → ℝ) (hw : ∀ i, cost s (k i) ≤ w i) :
    Uniform (fun i => angularHom α (k i)) w ↔ Small (fun i => angularHom α (k i)) w := by
  refine ⟨Uniform.small, ?_⟩
  intro h ε hε
  obtain ⟨A, hA, he⟩ := uniform_window α hs k w hw
  let δ := ε / 2
  have hd : 0 < δ := by unfold δ; positivity
  have hX : Tendsto (fun T : ℝ => Real.log T / 4) atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const (by norm_num)
  filter_upwards [he δ hd,
    hX.eventually (h (δ / (4 * (A + 1))) (by positivity)),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with T hh hnear hL i
  let L := Real.log T
  let u := angularHom α (k i)
  change 1 ≤ L at hL
  have hw' : 0 < w i := (cost_pos s _).trans_le (hw i)
  have h2 : (if 0 < |u| ∧ |u| ≤ Real.exp (-(L / 4)) then A * L else 0) ≤ δ * w i := by
    split_ifs with hu
    · have hh := hnear i hu.1 hu.2
      change L / 4 ≤ δ / (4 * (A + 1)) * w i at hh
      rw [div_mul_eq_mul_div] at hh
      linarith only [(le_div_iff₀ (by positivity : 0 < 4 * (A + 1))).mp hh, hL]
    · positivity
  refine (hh i).trans ((add_le_add le_rfl h2).trans_eq ?_)
  unfold δ; ring

/-- A stretched-exponential floor of any order q strictly below s suffices.
Only the active, nonconstant frequencies need a lower bound. -/
theorem small_of_floor {ι : Type*} {u w r : ι → ℝ} {q s A : ℝ}
    (hs : q < s) (ha : 0 < A) (hr : ∀ i, 0 < r i)
    (hw : ∀ i, (r i) ^ s ≤ w i) (hq : 0 ≤ q)
    (hf : ∀ i, u i ≠ 0 → Real.exp (-(A * (r i) ^ q)) ≤ |u i|) :
    Small u w := by
  intro ε hε
  obtain ⟨R, hR⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop (sub_pos.mpr hs)).eventually_ge_atTop (A / ε))
  filter_upwards [eventually_gt_atTop (A * (max R 1)^q)] with X hX i hi hi'
  have hb : X ≤ A * (r i) ^ q :=
    neg_le_neg_iff.mp (Real.exp_le_exp.mp ((hf i (abs_pos.mp hi)).trans hi'))
  have hri : R ≤ r i := by
    by_contra! h
    exact (not_le.mpr hX) (hb.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hr i).le (h.le.trans (le_max_left _ _)) hq) ha.le))
  have hh : A ≤ ε * (r i)^(s - q) := by
    rw [mul_comm]
    exact (div_le_iff₀ hε).mp (hR _ hri)
  calc
    X ≤ A * (r i) ^ q := hb
    _ ≤ ε * (r i)^(s - q) * (r i) ^ q :=
      mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg (hr i).le _)
    _ = ε * (r i) ^ s := by rw [mul_assoc, ← Real.rpow_add (hr i), sub_add_cancel]
    _ ≤ ε * w i := mul_le_mul_of_nonneg_left (hw i) hε.le

/-- info: 'RiemannResearch.Analysis.OrbitGram.uniform_iff_small' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uniform_iff_small

end RiemannResearch.Analysis.OrbitGram
