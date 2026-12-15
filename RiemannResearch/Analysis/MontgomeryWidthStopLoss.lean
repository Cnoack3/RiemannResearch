import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Two consecutive widths with asymmetric stop-loss allowances

The error is measured in unscaled second moments. A positive excursion
is passed to larger widths. Once that part vanishes, the remaining
negative excursion is passed to smaller widths. All iterations have
finite length before taking the limit in height.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryWidthLoss

def surplus (X : ℝ → ℝ → ℝ) (T r : ℝ) := max (X T r) 0
def shortfall (X : ℝ → ℝ → ℝ) (T r : ℝ) := max (-X T r) 0

theorem split_error (X : ℝ → ℝ → ℝ) (T r : ℝ) :
    X T r = surplus X T r - shortfall X T r := by
  unfold surplus shortfall
  grind

def Balance (X : ℝ → ℝ → ℝ) (b : ℝ → ℝ) (k : ℝ) : Prop :=
  ∀ q : ℚ, 0 < q → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
    8 * surplus X T q + 2 * shortfall X T (2 * q) + shortfall X T (4 * q) ≤
      b q * (2 * surplus X T (2 * q) + surplus X T (4 * q)) + k * shortfall X T q + ε

def Vanishing (Y : ℝ → ℝ → ℝ) : Prop :=
  ∀ q : ℚ, 0 < q → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, Y T q ≤ ε

/-- Only the value of the envelope at this fixed rational enters the final limit. -/
theorem vanish_of_iterates {Y : ℝ → ℝ → ℝ} {d : ℝ} (hd : 0 ≤ d) (hd' : d < 1)
    (W : ℝ → ℝ)
    (h : ∀ n : ℕ, ∀ q : ℚ, 0 < q → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ T : ℝ in atTop, Y T q ≤ d^n * W q + ε) : Vanishing Y := by
  intro q hq ε he
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hd hd').mul_const (W q)
  rw [zero_mul] at ht
  obtain ⟨n, hn⟩ := (ht.eventually_le_const (half_pos he)).exists
  filter_upwards [h n q hq _ (half_pos he)] with T hu
  linarith only [hu, hn]

/-- The pointwise test uses P at the base and a sum of P at the next two widths. -/
structure UpperControl (X : ℝ → ℝ → ℝ) (b : ℝ → ℝ) (W : ℝ → ℝ) (d : ℝ) : Prop where
  nonneg : ∀ r : ℝ, 0 < r → 0 ≤ b r
  small : ∀ r : ℝ, 0 < r → 3 * b r ≤ 8
  bound : ∀ r : ℝ, 0 < r → ∀ᶠ T : ℝ in atTop, surplus X T r ≤ W r
  step : ∀ r : ℝ, 0 < r → b r * (2 * W (2 * r) + W (4 * r)) ≤ 8 * d * W r
  rate : 0 ≤ d ∧ d < 1

variable {X : ℝ → ℝ → ℝ} {b W : ℝ → ℝ} {k d : ℝ}

theorem Balance.surplus_step (h : Balance X b k) (hb : ∀ r : ℝ, 0 < r → 0 ≤ b r)
    (q : ℚ) (hq : 0 < q) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, 8 * surplus X T q ≤
      b q * (2 * surplus X T (2 * q) + surplus X T (4 * q)) + ε := by
  have hr : (0:ℝ) < q := by exact_mod_cast hq
  filter_upwards [h q hq ε he] with T ht
  rcases le_total (X T q) 0 with hx|hx
  · rw [surplus, max_eq_right hx, mul_zero]
    have : 0 ≤ b q := hb _ hr
    unfold surplus
    positivity
  · rw [show shortfall X T q = 0 by unfold shortfall; exact max_eq_right (neg_nonpos.mpr hx)] at ht
    linarith only [ht, show 0 ≤ shortfall X T (2 * q) from le_max_right _ _,
      show 0 ≤ shortfall X T (4 * q) from le_max_right _ _]

theorem Balance.surplus_vanish (h : Balance X b k) (hc : UpperControl X b W d) :
    Vanishing (surplus X) := by
  apply vanish_of_iterates hc.rate.1 hc.rate.2 W
  intro n
  induction n with
  | zero =>
    intro q hq ε he
    have hr : (0:ℝ) < q := by exact_mod_cast hq
    filter_upwards [hc.bound _ hr] with T ht
    simpa only [pow_zero, one_mul] using ht.trans (le_add_of_nonneg_right he.le)
  | succ n ih =>
    intro q hq ε he
    have hr : (0:ℝ) < q := by exact_mod_cast hq
    have h₂ := ih (2 * q) (by positivity) _ (half_pos he)
    have h₄ := ih (4 * q) (by positivity) _ (half_pos he)
    push_cast at h₂ h₄
    filter_upwards [h.surplus_step hc.nonneg q hq ε he, h₂, h₄] with T hs hu hv
    have hsum := mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)) hv) (hc.nonneg _ hr)
    have hstep := mul_le_mul_of_nonneg_left (hc.step _ hr) (pow_nonneg hc.rate.1 n)
    rw [pow_succ]
    linarith only [hs, hsum, hstep, mul_le_mul_of_nonneg_right (hc.small _ hr) he.le, he]

theorem Balance.shortfall_step (h : Balance X b k) (hc : UpperControl X b W d)
    (q : ℚ) (hq : 0 < q) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, 2 * shortfall X T (2 * q) + shortfall X T (4 * q) ≤
      k * shortfall X T q + ε := by
  have hr : (0:ℝ) < q := by exact_mod_cast hq
  have h₂ := h.surplus_vanish hc (2 * q) (by positivity) (ε / 16) (by positivity)
  have h₄ := h.surplus_vanish hc (4 * q) (by positivity) (ε / 16) (by positivity)
  push_cast at h₂ h₄
  filter_upwards [h q hq _ (half_pos he), h₂, h₄] with T hs hu hv
  have hsum := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)) hv) (hc.nonneg _ hr)
  linarith only [hs, hsum, mul_le_mul_of_nonneg_right (hc.small _ hr) he.le,
    show 0 ≤ surplus X T q from le_max_right _ _]

def QuarticBound (X : ℝ → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ T : ℝ in atTop, shortfall X T r ≤ C * r^4 + ε

def combined (X : ℝ → ℝ → ℝ) (s T r : ℝ) :=
  (s + 2) * shortfall X T r + shortfall X T (2 * r)

/-- Keep both successors. Dropping the nearer one would only give the cutoff 256. -/
theorem Balance.combined_step (h : Balance X b k) (hc : UpperControl X b W d)
    {s : ℝ} (hs : k ≤ s * (s + 2)) (q : ℚ) (hq : 0 < q) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, combined X s T (2 * q) ≤ s * combined X s T q + ε := by
  filter_upwards [h.shortfall_step hc q hq ε he] with T ht
  rw [combined, combined, show 2 * (2 * (q:ℝ)) = 4 * q by ring]
  linarith only [ht, mul_le_mul_of_nonneg_right hs (show 0 ≤ shortfall X T q from le_max_right _ _)]

theorem Balance.shortfall_vanish (h : Balance X b k) (hc : UpperControl X b W d)
    (hl : QuarticBound X) (hk : 0 ≤ k) (hk' : k < 288) : Vanishing (shortfall X) := by
  obtain ⟨C, hC, hB⟩ := hl
  let s := (k + 256) / 34
  have hs : 0 < s := by unfold s; positivity
  have hs' : s < 16 := by unfold s; linarith
  have hsk : k ≤ s * (s + 2) := by
    have h₀ : k = 34 * s - 256 := by unfold s; ring
    linarith only [h₀, sq_nonneg (s - 16)]
  have hv : Vanishing (combined X s) := by
    apply vanish_of_iterates (show 0 ≤ s / 16 by positivity) (show s / 16 < 1 by linarith)
      (fun r => (s + 18) * C * r^4)
    intro n
    induction n with
    | zero =>
      intro q hq ε he
      have hr : (0:ℝ) < q := by exact_mod_cast hq
      have hp : 0 < ε / 20 := by positivity
      filter_upwards [hB _ hr _ hp, hB (2 * q) (by positivity) _ hp] with T hu hv
      rw [pow_zero, one_mul, combined]
      linarith only [mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ s + 2), hv,
        mul_le_mul_of_nonneg_right hs'.le he.le, he]
    | succ n ih =>
      intro q hq ε he
      have hu := ih (q / 2) (by positivity) (ε / 32) (by positivity)
      have hv := h.combined_step hc hsk (q / 2) (by positivity) _ (half_pos he)
      push_cast at hu hv
      rw [show 2 * ((q:ℝ) / 2) = q by ring] at hv
      filter_upwards [hu, hv] with T h₁ h₂
      rw [pow_succ]
      linarith only [h₂, mul_le_mul_of_nonneg_left h₁ hs.le,
        mul_le_mul_of_nonneg_right hs'.le he.le]
  intro q hq ε he
  filter_upwards [hv q hq ε he] with T ht
  unfold combined at ht
  have h₀ : 0 ≤ shortfall X T q := le_max_right _ _
  linarith only [ht, h₀, mul_nonneg hs.le h₀,
    show 0 ≤ shortfall X T (2 * q) from le_max_right _ _]

theorem Balance.limit (h : Balance X b k) (hc : UpperControl X b W d)
    (hl : QuarticBound X) (hk : 0 ≤ k) (hk' : k < 288) (q : ℚ) (hq : 0 < q) :
    Tendsto (fun T => X T q) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h.surplus_vanish hc q hq _ (half_pos he),
    h.shortfall_vanish hc hl hk hk' q hq _ (half_pos he)] with T hu hv
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor <;> linarith only [he, (max_le_iff.mp hu).1, (max_le_iff.mp hv).1]

theorem balance_of_limit (h : ∀ q : ℚ, 0 < q →
    Tendsto (fun T => X T q) atTop (𝓝 0)) (b : ℝ → ℝ) (k : ℝ) : Balance X b k := by
  intro q hq ε he
  have h₂ := h (2 * q) (by positivity)
  have h₄ := h (4 * q) (by positivity)
  push_cast at h₂ h₄
  have ho {r : ℝ} (hr : Tendsto (fun T => X T r) atTop (𝓝 0)) :
      Tendsto (fun T => surplus X T r) atTop (𝓝 0) := by
    simpa only [surplus, max_self] using hr.max (tendsto_const_nhds (x := (0:ℝ)))
  have hu {r : ℝ} (hr : Tendsto (fun T => X T r) atTop (𝓝 0)) :
      Tendsto (fun T => shortfall X T r) atTop (𝓝 0) := by
    simpa only [shortfall, neg_zero, max_self] using hr.neg.max (tendsto_const_nhds (x := (0:ℝ)))
  have hl := (((ho (h q hq)).const_mul 8).add ((hu h₂).const_mul 2)).add (hu h₄)
  have hr := ((((ho h₂).const_mul 2).add (ho h₄)).const_mul (b q)).add ((hu (h q hq)).const_mul k)
  have ht := hl.sub hr
  simp only [mul_zero, add_zero, sub_zero] at ht
  filter_upwards [ht.eventually_le_const he] with T hx
  linarith only [hx]

end RiemannResearch.Analysis.MontgomeryWidthLoss
