/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.FMZUniformMultiplier
import RiemannResearch.Analysis.TorusGramIdentity
import RiemannResearch.Analysis.PrimeTorusHaarSpecialization
import RiemannResearch.Analysis.FMZPrimeQuantitativeEndpoint
import RiemannResearch.Analysis.FMZOrdinateBlock
import RiemannResearch.Analysis.FMZSmallFrequencyNecessity
import RiemannResearch.Analysis.FMZSignedRowNorm
import RiemannResearch.Analysis.FMZGeneralFrequencyAssembly
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.ActualZeroOrdinate

/-!
# Equivalent uniform laws for orbit covariance and the second spectral moment

The scalar criterion tests only differences of allowed labels. The threshold
is independent of the rank, the choice of labels, the translation and the
complex profile. The converse already follows from two labels.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.OrbitGram
open GeneralFrequencyFMZ ActualZeroOrdinate FMZQuantitativeEndpoint PrimeTorusHaar

variable {d : ℕ} {L : Type*} {I : Type*} [Fintype I]

/-- Squared Sobolev norm of the amplitude list, counting repeated labels separately. -/
def budget (s : ℝ) (k : I → Mode d) (a : I → ℂ) : ℝ :=
  ∑ i, (‖a i‖ * cost s (k i)) ^ 2

def pairCost (s : ℝ) (k : L → Mode d) (p : L × L) := cost s (k p.1) * cost s (k p.2)

/-- Only differences inside the allowed family are tested. -/
def PairSmall (α : Fin d → ℝ) (k : L → Mode d) (s : ℝ) : Prop :=
  Small (fun p : L × L => gap α k p.1 p.2) (pairCost s k)

theorem pair_uniform_iff (α : Fin d → ℝ) (k : L → Mode d) {s : ℝ} (hs : 1 < s) :
    Uniform (fun p : L × L => gap α k p.1 p.2) (pairCost s k) ↔ PairSmall α k s :=
  uniform_iff_small α hs (fun p : L × L => k p.1 - k p.2) (pairCost s k)
    (fun _ => cost_sub_le (by linarith) _ _)

/-- Finite-dimensional bound with constant one. -/
theorem abs_pairSum_le (α : Fin d → ℝ) (k : I → Mode d) (a : I → ℂ)
    {s δ : ℝ} {f : ℝ → ℝ}
    (h : ∀ i j, |f (gap α k i j)| ≤ δ * (cost s (k i) * cost s (k j)) ^ 2) :
    |pairSum α k a f| ≤ δ * (budget s k a) ^ 2 := by
  unfold pairSum budget
  rw [sq (∑ i, (‖a i‖ * cost s (k i)) ^ 2), Finset.sum_mul, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖a i‖ ^ 2 * ‖a j‖ ^ 2)]
  exact (mul_le_mul_of_nonneg_left (h i j) (by positivity)).trans_eq (by ring)

/-- Uniform pair estimate for all finite systems drawn from the allowed labels.
Its homogeneous formulation includes vectors of arbitrary norm. -/
def PairLimit (α : Fin d → ℝ) (k : L → Mode d) (s : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ (I : Type) [Fintype I] [DecidableEq I]
    (p : I → L) (a : I → ℂ),
      |pairSum α (k ∘ p) a (f T)| ≤ ε * (budget s (k ∘ p) a) ^ 2

/-- A balanced two-character system recovers an individual pair to within
a factor of two. The two labels need not generate the orbit. -/
theorem two_character_bound (α : Fin d → ℝ) (k : L → Mode d) (s : ℝ)
    {f : ℝ → ℝ} (hf : ∀ u, f (-u) = f u) (hz : f 0 = 0) {δ : ℝ}
    (h : ∀ (p : Bool → L) (a : Bool → ℂ),
      |pairSum α (k ∘ p) a f| ≤ δ * (budget s (k ∘ p) a) ^ 2)
    (i j : L) : |f (gap α k i j)| ≤ 2 * δ * (cost s (k i) * cost s (k j)) ^ 2 := by
  let p := fun b : Bool => if b then i else j
  let a := fun b : Bool => if b then (cost s (k j) : ℂ) else (cost s (k i) : ℂ)
  have hi := cost_pos s (k i)
  have hj := cost_pos s (k j)
  have hg : (angularHom α) (k j - k i) = -gap α k i j := gap_swap α k i j
  have hq := h p a
  simp only [pairSum, budget, Fintype.sum_bool, p, a, if_true, Bool.false_eq_true, if_false,
    Function.comp_apply, gap, sub_self, map_zero, hz, mul_zero, zero_add, add_zero,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hi, abs_of_pos hj] at hq
  rw [hg, hf] at hq
  let z := cost s (k i) * cost s (k j)
  have hp : 0 < z := mul_pos hi hj
  change |cost s (k j) ^ 2 * cost s (k i) ^ 2 * f (gap α k i j) +
      cost s (k i) ^ 2 * cost s (k j) ^ 2 * f (gap α k i j)| ≤ _ at hq
  rw [show cost s (k j) ^ 2 * cost s (k i) ^ 2 * f (gap α k i j) +
      cost s (k i) ^ 2 * cost s (k j) ^ 2 * f (gap α k i j) =
        2 * z^2 * f (gap α k i j) by unfold z; ring, abs_mul,
      abs_of_pos (by positivity : 0 < 2 * z^2)] at hq
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * z^2)
  exact hq.trans_eq (by unfold z; ring)

def SquareLimit {ι : Type*} (u w : ι → ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ i, |f T (u i)| ≤ ε * (w i) ^ 2

theorem pairLimit_iff (α : Fin d → ℝ) (k : L → Mode d) (s : ℝ)
    {f : ℝ → ℝ → ℝ} (hf : ∀ T u, f T (-u) = f T u) (hz : ∀ T, f T 0 = 0) :
    PairLimit α k s f ↔ SquareLimit (fun p : L × L => gap α k p.1 p.2) (pairCost s k) f := by
  constructor
  · intro h ε hε
    filter_upwards [h (ε / 2) (by positivity)] with T hT p
    have hl := two_character_bound α k s (hf T) (hz T) (hT Bool) p.1 p.2
    rwa [show 2 * (ε / 2) = ε by ring] at hl
  · intro h ε hε
    filter_upwards [h ε hε] with T hT J _ _ p a
    exact abs_pairSum_le α (k ∘ p) a (s := s) (fun i j => hT (p i, p j))

private theorem ordinate_neg (T u : ℝ) :
    ordinateMode T (-u) = star (ordinateMode T u) := by
  by_cases h : u = 0
  · simp [h, ordinateMode, orient]
  simp [ordinateMode_eq, h, ordinateSum_neg, star_div₀]

private theorem main_neg (u : ℝ) : mainMode (-u) = star (mainMode u) := by
  by_cases h : u = 0 <;> simp [mainMode, orient, h]

private theorem signed_neg (T u : ℝ) : signedMode T (-u) = star (signedMode T u) := by
  rw [signedMode, ordinate_neg, main_neg, signedMode, star_sub]

variable {ι : Type*} {u w : ι → ℝ}

theorem square_signed_iff (hw : ∀ i, 0 < w i) :
    SquareLimit u w (fun T v => ‖signedMode T v‖^2) ↔ Uniform u w := by
  constructor
  · intro h ε hε
    filter_upwards [h (ε^2) (by positivity)] with T hT i
    have hh := hT i
    rw [abs_of_nonneg (sq_nonneg _), ← mul_pow] at hh
    exact le_of_sq_le_sq hh (mul_pos hε (hw i)).le
  · intro h ε hε
    filter_upwards [h (Real.sqrt ε) (Real.sqrt_pos.mpr hε)] with T hT i
    rw [abs_of_nonneg (sq_nonneg _)]
    simpa only [mul_pow, Real.sq_sqrt hε.le] using
      pow_le_pow_left₀ (norm_nonneg _) (hT i) 2

theorem powerError_le {T v δ z : ℝ} (h1 : δ ≤ 1) (hw : 1 ≤ z)
    (herr : ‖signedMode T v‖ ≤ δ * z) :
    |powerError T v| ≤ δ * (1 + 2 * (1 / (Real.pi * Real.exp 1))) * z^2 := by
  let b := 1 / (Real.pi * Real.exp 1)
  have hb : 0 ≤ b := by unfold b; positivity
  let r := ‖ordinateMode T v‖
  let m := ‖mainMode v‖
  have hm : m ≤ b := norm_mainMode_le _
  have hi : |r - m| ≤ δ * z :=
    (abs_norm_sub_norm_le _ _).trans herr
  have hw' : 0 < z := zero_lt_one.trans_le hw
  have hsum : r + m ≤ (1 + 2*b) * z := by
    nlinarith only [(abs_le.mp hi).2, hm, mul_le_mul_of_nonneg_right h1 hw'.le,
      mul_le_mul_of_nonneg_left hw hb]
  change |r^2 - m^2| ≤ _
  rw [sq_sub_sq, abs_mul,
    abs_of_nonneg (show 0 ≤ r + m from add_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc
    _ ≤ ((1 + 2*b) * z) * (δ * z) :=
      mul_le_mul hsum hi (abs_nonneg _) (by positivity)
    _ = δ * (1 + 2*b) * z^2 := by ring

theorem Uniform.power (hw : ∀ i, 1 ≤ w i) (h : Uniform u w) :
    SquareLimit u w powerError := by
  intro ε hε
  let b := 1 / (Real.pi * Real.exp 1)
  have hb : 0 ≤ b := by unfold b; positivity
  let δ := min 1 (ε / (1 + 2*b))
  have hd : 0 < δ := by unfold δ; positivity
  have h1 : δ ≤ 1 := min_le_left ..
  have h2 : δ * (1 + 2*b) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  filter_upwards [h δ hd] with T hT i
  exact (powerError_le h1 (hw i) (hT i)).trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))

/-- The trace law by itself detects all obstructing near resonances.
Even after squaring there is no loss in the small-divisor criterion. -/
theorem small_of_power (hw : ∀ i, 0 < w i) (h : SquareLimit u w powerError) :
    Small u w := by
  intro ε hε
  obtain ⟨c, hc, hlo⟩ := exists_ordinate_small_frequency_lower
  let b := 1 / (Real.pi * Real.exp 1)
  have hb : 0 ≤ b := by unfold b; positivity
  let δ := c * ε / 2
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [hlo, eventually_ge_atTop (2 * b / c),
    Real.tendsto_exp_atTop.eventually (h (δ^2) (by positivity))] with X hX hcut hT i hi hi'
  have h1 := hX _ hi hi'
  have h2 := (abs_le.mp (hT i)).2
  unfold powerError at h2
  have h3 : ‖mainMode (u i)‖^2 ≤ b^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_mainMode_le _) 2
  have hdw := mul_pos hd (hw i)
  have hr : ‖ordinateMode (Real.exp X) (u i)‖ ≤ b + δ * w i := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [h2, h3, mul_nonneg hb hdw.le]
  apply le_of_mul_le_mul_left _ hc
  unfold δ at hr
  linarith only [hr, h1, (div_le_iff₀ hc).mp hcut]

/-- Squared Hilbert–Schmidt error of the centered, scaled sample matrix. -/
def CovarianceLaw (α : Fin d → ℝ) (k : L → Mode d) (s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ (J : Type) [Fintype J] [DecidableEq J]
    (p : J → L) (a : J → ℂ) (x : Torus (Fin d)),
      hsSq (residual α (k ∘ p) a x T) ≤ ε * (budget s (k ∘ p) a) ^ 2

/-- Uniform second-order accuracy of the spectral moment, scaled by (N/T)². -/
def SecondMomentLaw (α : Fin d → ℝ) (k : L → Mode d) (s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ (J : Type) [Fintype J] [DecidableEq J]
    (p : J → L) (a : J → ℂ) (x : Torus (Fin d)),
      |traceError α (k ∘ p) a x T| ≤ ε * (budget s (k ∘ p) a) ^ 2

private theorem covariance_iff_pair (α : Fin d → ℝ) (k : L → Mode d) (s : ℝ) :
    CovarianceLaw α k s ↔ PairLimit α k s (fun T v => ‖signedMode T v‖^2) := by
  constructor
  · intro h ε hε
    filter_upwards [h ε hε, eventually_count_pos] with T hT hn J _ _ p a
    rw [← hsSq_residual α (k ∘ p) a 0 hn, abs_of_nonneg]
    · exact hT J p a 0
    · unfold hsSq; positivity
  · intro h ε hε
    filter_upwards [h ε hε, eventually_count_pos] with T hT hn J _ _ p a x
    rw [hsSq_residual α (k ∘ p) a x hn]
    exact (le_abs_self _).trans (hT J p a)

private theorem moment_iff_pair (α : Fin d → ℝ) (k : L → Mode d) (s : ℝ) :
    SecondMomentLaw α k s ↔ PairLimit α k s powerError := by
  constructor
  · intro h ε hε
    filter_upwards [h ε hε, eventually_count_pos, eventually_gt_atTop (0:ℝ)]
      with T hT hn ht J _ _ p a
    rw [← traceError_eq α (k ∘ p) a 0 hn ht]
    exact hT J p a 0
  · intro h ε hε
    filter_upwards [h ε hε, eventually_count_pos, eventually_gt_atTop (0:ℝ)]
      with T hT hn ht J _ _ p a x
    rw [traceError_eq α (k ∘ p) a x hn ht]
    exact hT J p a

/-- Uniform first correction in Hilbert–Schmidt norm, with necessity. -/
theorem covariance_iff_small (α : Fin d → ℝ) (k : L → Mode d) {s : ℝ} (hs : 1 < s) :
    CovarianceLaw α k s ↔ PairSmall α k s := by
  rw [covariance_iff_pair, pairLimit_iff α k s
    (f := fun T v => ‖signedMode T v‖^2)
    (by intros; rw [signed_neg, norm_star])
    (by intro T; simp [signedMode, ordinateMode, mainMode, orient])]
  exact (square_signed_iff (fun _ => mul_pos (cost_pos _ _) (cost_pos _ _))).trans
    (pair_uniform_iff α k hs)

/-- The exact same punctured condition characterizes the second spectral moment. -/
theorem secondMoment_iff_small (α : Fin d → ℝ) (k : L → Mode d) {s : ℝ} (hs : 1 < s) :
    SecondMomentLaw α k s ↔ PairSmall α k s := by
  rw [moment_iff_pair, pairLimit_iff α k s (f := powerError)
    (by intros; simp only [powerError, ordinate_neg, main_neg, norm_star])
    (by intro T; simp [powerError, ordinateMode, mainMode, orient])]
  have hn : 0 ≤ s := by linarith
  have hw (p : L × L) : 1 ≤ pairCost s k p :=
    one_le_mul_of_one_le_of_one_le (one_le_cost hn _) (one_le_cost hn _)
  exact ⟨small_of_power (fun i => zero_lt_one.trans_le (hw i)),
    fun h => Uniform.power hw ((pair_uniform_iff α k hs).mpr h)⟩

/-- A simple sufficient condition requiring a floor only on active differences.
Every order q < s is allowed, including q = 1. -/
theorem laws_of_floor (α : Fin d → ℝ) (k : L → Mode d) {s q A : ℝ}
    (hs : 1 < s) (ha : 0 < A) (hq : 0 ≤ q) (hqs : q < s)
    (hf : ∀ i j, gap α k i j ≠ 0 →
      Real.exp (-(A * (1 + ‖k i - k j‖) ^ q)) ≤ |gap α k i j|) :
    CovarianceLaw α k s ∧ SecondMomentLaw α k s := by
  have h : PairSmall α k s :=
    small_of_floor (r := fun p : L × L => 1 + ‖k p.1 - k p.2‖) hqs ha
      (fun _ => by positivity) (fun _ => cost_sub_le (by linarith) _ _) hq
      (fun p => hf p.1 p.2)
  exact ⟨(covariance_iff_small α k hs).mpr h, (secondMoment_iff_small α k hs).mpr h⟩

/-- info: 'RiemannResearch.Analysis.OrbitGram.covariance_iff_small' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms covariance_iff_small

/-- info: 'RiemannResearch.Analysis.OrbitGram.secondMoment_iff_small' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms secondMoment_iff_small

end RiemannResearch.Analysis.OrbitGram
