import RiemannResearch.Analysis.PrimeWindowFredholmCriterion
import RiemannResearch.Analysis.SineGridCollision
import RiemannResearch.Analysis.JointSignGrid
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Joint parity moments of the unit-density sine process

Source for the piecewise-constant counting determinant: Charlier,
https://arxiv.org/abs/1906.11079, (1.1), after rescaling to unit intensity.
We derive the negative multiplier directly from factorial moments, without
applying a positive-parameter asymptotic at a negative parameter.
-/

noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace RiemannResearch.Analysis.SineParity
open PrimeCountingWindow FixedRankContour SineGridCollision

/-- The Fredholm minor integrated over a bounded Borel set. -/
def coeff (B : Set ℝ) (k : ℕ) : ℝ :=
  (∫ x in (univ.pi fun _ : Fin k => B), (stationarySineGram x).det) / k.factorial

/-- The Fredholm series for det(I + z K_B). -/
def determinant (B : Set ℝ) (z : ℝ) : ℝ := ∑' k : ℕ, z^k * coeff B k

theorem coeff_bounds {q : ℝ} (hq : 0 ≤ q) {B : Set ℝ} (hb : B ⊆ Ioc 0 q) (k : ℕ) :
    0 ≤ coeff B k ∧ coeff B k ≤ q^k / k.factorial := by
  let C := univ.pi (fun _ : Fin k => B)
  let D := univ.pi (fun _ : Fin k => Ioc 0 q)
  have hcd : C ⊆ D := fun _ hx j hj => hb (hx j hj)
  have hf : volume D ≠ ⊤ := by simp [D, Real.volume_pi_Ioc]
  have hv : (volume D).toReal = q^k := by
    simpa [D] using Real.volume_pi_Ioc_toReal (a := fun _ : Fin k => (0 : ℝ))
      (b := fun _ => q) (fun _ => hq)
  have hi : IntegrableOn (fun _ : Fin k → ℝ => (1 : ℝ)) C :=
    (integrableOn_const hf : IntegrableOn (fun _ => (1 : ℝ)) D).mono_set hcd
  have h := norm_integral_le_of_norm_le (μ := volume.restrict C)
    (f := fun x => (stationarySineGram x).det) hi (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (stationarySineGram_det_bounds x).1]
      exact (stationarySineGram_det_bounds x).2)
  unfold coeff
  constructor
  · exact div_nonneg (integral_nonneg fun x => (stationarySineGram_det_bounds x).1)
      (Nat.cast_nonneg _)
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [Real.norm_eq_abs, setIntegral_const, smul_eq_mul, mul_one] at h
    exact (le_abs_self _).trans (h.trans ((ENNReal.toReal_mono hf (measure_mono hcd)).trans_eq hv))

theorem summable_coeff {q : ℝ} (hq : 0 ≤ q) {B : Set ℝ} (hb : B ⊆ Ioc 0 q) (z : ℝ) :
    Summable (fun k : ℕ => z^k * coeff B k) := by
  apply (NormedSpace.expSeries_div_hasSum_exp (|z| * q)).summable.of_norm_bounded
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (coeff_bounds hq hb k).1,
    mul_pow, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (coeff_bounds hq hb k).2 (by positivity)

open Classical in
def number (X : Finset ℝ) (B : Set ℝ) : ℕ := (X.filter (· ∈ B)).card

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → Finset ℝ} {q : ℝ}

/-- Only the defining sine factorial moment data on subsets of one
bounded window. No generating function or independence is assumed. -/
def SineLaw (μ : Measure Ω) (X : Ω → Finset ℝ) (q : ℝ) : Prop :=
  ∀ B : Set ℝ, MeasurableSet B → B ⊆ Ioc 0 q →
    Measurable (fun ω => number (X ω) B) ∧ ∀ k : ℕ,
    Integrable (fun ω => ((number (X ω) B).choose k : ℝ)) μ ∧
    (∫ ω, ((number (X ω) B).choose k : ℝ) ∂μ) = coeff B k

private theorem binomial_tsum (n : ℕ) (z : ℝ) :
    (∑' k : ℕ, z^k * (n.choose k : ℝ)) = (1+z)^n := by
  rw [tsum_eq_sum (s := Finset.range (n+1)), add_comm (1 : ℝ), add_pow]
  · simp
  · intro k hk
    simp only [Finset.mem_range, not_lt] at hk
    simp [Nat.choose_eq_zero_of_lt (show n < k by omega)]


theorem generating (h : SineLaw μ X q) (hq : 0 ≤ q) {B : Set ℝ}
    (hm : MeasurableSet B) (hb : B ⊆ Ioc 0 q) (z : ℝ) (hz : |1 + z| ≤ 1) :
    Integrable (fun ω => (1+z)^number (X ω) B) μ ∧
    (∫ ω, (1+z)^number (X ω) B ∂μ) = determinant B z := by
  let f (k : ℕ) (ω : Ω) := z^k * ((number (X ω) B).choose k : ℝ)
  have hi (k : ℕ) : Integrable (f k) μ := ((h B hm hb).2 k).1.const_mul _
  have hs : Summable (fun k => ∫ ω, ‖f k ω‖ ∂μ) := by
    simp only [f, Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast, integral_const_mul,
      fun k => ((h B hm hb).2 k).2]
    exact summable_coeff hq hb |z|
  have he : (fun ω => (1+z)^number (X ω) B) = (fun ω => ∑' k, f k ω) :=
    funext fun ω => (binomial_tsum _ _).symm
  constructor
  · have hc : Measurable (fun n : ℕ => (1+z)^n) := measurable_of_countable _
    refine (integrable_const (1:ℝ)).mono' (hc.comp (h B hm hb).1).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hz
  rw [he, ← integral_tsum_of_summable_integral_norm hi hs]
  simp only [f, integral_const_mul, fun k => ((h B hm hb).2 k).2, determinant]

/-- Multiplier of the selected prefix intervals. -/
def weight (d : ℝ) (A : Finset ℕ) (x : ℝ) : ℝ :=
  ∏ j ∈ A, if x ∈ Ioc 0 ((↑(j+1 : ℕ) : ℝ)*d) then (-1 : ℝ) else 1

def oddSet (d : ℝ) (A : Finset ℕ) := {x | weight d A x = -1}

theorem measurable_oddSet (d : ℝ) (A : Finset ℕ) : MeasurableSet (oddSet d A) := by
  have hw : Measurable (weight d A) := by
    unfold weight
    exact Finset.measurable_fun_prod _ fun _ _ =>
      Measurable.ite measurableSet_Ioc measurable_const measurable_const
  exact hw (measurableSet_singleton _)

theorem oddSet_subset {d : ℝ} (hd : 0 ≤ d) {m : ℕ} {A : Finset ℕ}
    (ha : A ⊆ Finset.range m) : oddSet d A ⊆ Ioc 0 ((m:ℝ)*d) := by
  intro x hx
  by_contra hn
  have he : weight d A x = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    apply if_neg
    intro hh
    exact hn ⟨hh.1,hh.2.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.mem_range.mp (ha hj))) hd)⟩
  change weight d A x = -1 at hx
  linarith

def configSigns (d : ℝ) (Y : Finset ℝ) (j : ℕ) : ℝ :=
  (-1 : ℝ)^number Y (Ioc 0 (j*d))

open Classical in
private theorem parity_prod (Y : Finset ℝ) (B : Set ℝ) :
    (-1 : ℝ)^number Y B = ∏ x ∈ Y, if x ∈ B then (-1 : ℝ) else 1 := by
  rw [← Finset.prod_filter]
  simp [number]

theorem weight_cases (d : ℝ) (A : Finset ℕ) (x : ℝ) :
    weight d A x = 1 ∨ weight d A x = -1 := by
  unfold weight
  rw [← Finset.prod_filter, Finset.prod_const]
  exact neg_one_pow_eq_or ℝ _

theorem config_joint (d : ℝ) (Y : Finset ℝ) (A : Finset ℕ) :
    (∏ j ∈ A, configSigns d Y 0 * configSigns d Y (j+1)) =
      (-1 : ℝ)^number Y (oddSet d A) := by
  classical
  have h0 : configSigns d Y 0 = 1 := by simp [configSigns, number]
  simp only [h0, one_mul]
  simp only [configSigns, parity_prod]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun x _ => ?_
  trans weight d A x
  · unfold weight
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> rfl
  rcases weight_cases d A x with h|h <;> norm_num [oddSet, h]

/-- Exact joint sign expectation. The set in the determinant is the symmetric
difference of the marked prefixes, including their right endpoints. -/
theorem joint_fredholm {d : ℝ} (hd : 0 ≤ d) {m : ℕ} (h : SineLaw μ X (m * d))
    {A : Finset ℕ} (ha : A ⊆ Finset.range m) :
    Integrable (fun ω => ∏ j ∈ A, configSigns d (X ω) 0 * configSigns d (X ω) (j+1)) μ ∧
    (∫ ω, ∏ j ∈ A, configSigns d (X ω) 0 * configSigns d (X ω) (j+1) ∂μ) =
      determinant (oddSet d A) (-2) := by
  simp_rw [config_joint]
  simpa only [show (1:ℝ) + -2 = -1 by norm_num] using
    generating h (by positivity) (measurable_oddSet d A) (oddSet_subset hd ha) (-2) (by norm_num)

def gridMass (m : ℕ) (d : ℝ) : ℝ :=
  (∑ A ∈ (Finset.range m).powerset, (1 - determinant (oddSet d A) (-2))) / 2^m

theorem grid_fredholm {d : ℝ} (hd : 0 ≤ d) {m : ℕ} (h : SineLaw μ X (m * d)) :
    Integrable (fun ω => signGrid m (configSigns d (X ω))) μ ∧
    (∫ ω, signGrid m (configSigns d (X ω)) ∂μ) = gridMass m d := by
  let f (A : Finset ℕ) (ω : Ω) :=
    1 - ∏ j ∈ A, configSigns d (X ω) 0 * configSigns d (X ω) (j+1)
  have hi (A) (ha : A ∈ (Finset.range m).powerset) : Integrable (f A) μ :=
    (integrable_const 1).sub (joint_fredholm hd h (Finset.mem_powerset.mp ha)).1
  simp_rw [signGrid_expand]
  refine ⟨(integrable_finsetSum _ hi).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ hi, gridMass]
  congr 1
  refine Finset.sum_congr rfl fun A ha => ?_
  obtain ⟨hi',he⟩ := joint_fredholm hd h (Finset.mem_powerset.mp ha)
  unfold f
  rw [integral_sub (integrable_const _) hi', he]
  simp

/-- Evaluate the order-two minor without an additional pair hypothesis. -/
theorem coeff_pair {a b : ℝ} (hab : a ≤ b) : coeff (Ioc a b) 2 = cellPairBudget a b := by
  let e := (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ)
  let B := Ioc a b
  let F := fun p : ℝ × ℝ => 1 - Real.sinc (Real.pi * (p.1 - p.2))^2
  have he : e ⁻¹' (B ×ˢ B) = univ.pi (fun _ : Fin 2 => B) := by
    ext x
    change (x 0 ∈ B ∧ x 1 ∈ B) ↔ _
    simp [Set.mem_pi, Fin.forall_fin_two]
  have hf (x : Fin 2 → ℝ) : (stationarySineGram x).det = F (e x) := by
    rw [Matrix.det_fin_two]
    change _ = 1 - Real.sinc (Real.pi * (x 0 - x 1))^2
    simp only [stationarySineGram, Matrix.of_apply, sub_self, mul_zero, Real.sinc_zero,
      one_mul, show Real.pi * (x 1 - x 0) = -(Real.pi * (x 0 - x 1)) by ring,
      Real.sinc_neg, sq]
  have hc : Continuous F := continuous_const.sub
    ((Real.continuous_sinc.comp (continuous_const.mul (continuous_fst.sub continuous_snd))).pow 2)
  have hi : IntegrableOn F (B ×ˢ B) (volume.prod volume) :=
    (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hh := (volume_preserving_finTwoArrow ℝ).setIntegral_preimage_emb
    e.measurableEmbedding F (B ×ˢ B)
  change (∫ x in e ⁻¹' (B ×ˢ B), F (e x)) = ∫ p in B ×ˢ B, F p ∂(volume.prod volume) at hh
  rw [he, setIntegral_prod F hi] at hh
  unfold coeff cellPairBudget
  simp_rw [hf, intervalIntegral.integral_of_le hab]
  rw [show ((2 : ℕ).factorial : ℝ) = 2 by norm_num [Nat.factorial]]
  exact congrArg (fun v : ℝ => v/2) hh

def cell (d : ℝ) (j : ℕ) := Ioc ((j:ℝ)*d) ((↑(j+1 : ℕ) : ℝ)*d)

private theorem split_count (Y : Finset ℝ) {d : ℝ} (hd : 0 ≤ d) (j : ℕ) :
    number Y (Ioc 0 ((↑(j+1 : ℕ) : ℝ)*d)) =
      number Y (Ioc 0 ((j:ℝ)*d)) + number Y (cell d j) := by
  classical
  have hj : (j:ℝ)*d ≤ (↑(j+1 : ℕ) : ℝ)*d := by push_cast; nlinarith
  have h₀ : 0 ≤ (j:ℝ)*d := by positivity
  unfold number
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, cell, mem_Ioc]
    grind
  · rw [Finset.disjoint_left]
    intro x h₁ h₂
    simp only [Finset.mem_filter, cell, mem_Ioc] at h₁ h₂
    exact not_lt.mpr h₁.2.2 h₂.2.1

theorem miss_pointwise (Y : Finset ℝ) {d : ℝ} (hd : 0 ≤ d) (m : ℕ) :
    let R := 1 - (0:ℝ)^number Y (Ioc 0 ((m:ℝ)*d)) - signGrid m (configSigns d Y)
    0 ≤ R ∧ R ≤ ∑ j ∈ Finset.range m, ((number Y (cell d j)).choose 2 : ℝ) := by
  have h0 : configSigns d Y 0 = 1 := by simp [configSigns, number]
  dsimp only
  rw [signGrid_eq _ (configSigns d Y) (fun _ => neg_one_pow_eq_or ℝ _)]
  have hsum : 0 ≤ ∑ j ∈ Finset.range m, ((number Y (cell d j)).choose 2 : ℝ) := by positivity
  by_cases hn : number Y (Ioc 0 ((m:ℝ)*d)) = 0
  · have he (j : ℕ) (hj : j ≤ m) : configSigns d Y j = configSigns d Y 0 := by
      have hle : number Y (Ioc 0 ((j:ℝ)*d)) ≤ number Y (Ioc 0 ((m:ℝ)*d)) :=
        by
          unfold number
          apply Finset.card_le_card
          intro x hx
          simp only [Finset.mem_filter, mem_Ioc] at hx ⊢
          obtain ⟨hy,ha,hb⟩ := hx
          exact ⟨hy,ha,hb.trans
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hd)⟩
      rw [h0, configSigns, Nat.eq_zero_of_le_zero (hle.trans hn.le), pow_zero]
    rw [if_pos he, hn, pow_zero]
    exact ⟨by norm_num, by simpa using hsum⟩
  rw [zero_pow hn, sub_zero]
  split
  · rename_i hs
    rw [sub_zero]
    refine ⟨zero_le_one, ?_⟩
    by_contra! hl
    have hz (j : ℕ) (hj : j ≤ m) : number Y (Ioc 0 ((j:ℝ)*d)) = 0 := by
      induction j with
      | zero => simp [number]
      | succ j ih =>
        have hs' := hs (j+1) hj
        rw [h0, configSigns, split_count Y hd, ih (by omega), zero_add] at hs'
        have hlt : number Y (cell d j) < 2 := by
          by_contra! hge
          have hp : 1 ≤ ((number Y (cell d j)).choose 2 : ℝ) := by
            exact_mod_cast (show 1 ≤ (number Y (cell d j)).choose 2 from Nat.choose_pos hge)
          exact hl.not_ge (hp.trans (Finset.single_le_sum
            (f := fun i => ((number Y (cell d i)).choose 2 : ℝ))
            (fun _ _ => by positivity) (Finset.mem_range.mpr hj)))
        have hne : number Y (cell d j) ≠ 1 := by intro e; norm_num [e] at hs'
        rw [split_count Y hd, ih (by omega), zero_add]
        omega
    exact hn (hz m le_rfl)
  · rw [sub_self]
    exact ⟨le_rfl, hsum⟩

/-- The missed sine mass is nonnegative. Only pairs within one cell
are charged. The formula also works for zero width and an empty grid. -/
theorem grid_miss {d : ℝ} (hd : 0 ≤ d) {m : ℕ} (h : SineLaw μ X (m * d)) :
    let R := 1 - sineFredholmVoid (m*d) - gridMass m d
    0 ≤ R ∧ R ≤ m * (Real.pi^2 * d^4 / 36) := by
  let q := (m:ℝ)*d
  let f (j : ℕ) (ω : Ω) := ((number (X ω) (cell d j)).choose 2 : ℝ)
  have hp (j) (hj : j ∈ Finset.range m) :
      Integrable (f j) μ ∧ (∫ ω, f j ω ∂μ) ≤ Real.pi^2 * d^4 / 36 := by
    have hsub : cell d j ⊆ Ioc 0 q := fun x hx =>
      ⟨lt_of_le_of_lt (by positivity) hx.1, hx.2.trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Finset.mem_range.mp hj)) hd)⟩
    obtain ⟨hi,he⟩ := (h _ measurableSet_Ioc hsub).2 2
    have hj' : (j:ℝ)*d ≤ (↑(j+1 : ℕ) : ℝ)*d := by push_cast; nlinarith
    refine ⟨hi, he.trans_le ?_⟩
    rw [coeff_pair hj']
    refine (cellPairBudget_le hj').trans_eq ?_
    push_cast
    ring
  obtain ⟨hi,he⟩ := grid_fredholm hd h
  have hq : 0 ≤ q := by unfold q; positivity
  obtain ⟨hv,hv'⟩ := generating h hq measurableSet_Ioc (Set.Subset.rfl) (-1) (by norm_num)
  rw [add_neg_cancel] at hv hv'
  let r := fun ω => 1 - (0:ℝ)^number (X ω) (Ioc 0 q) - signGrid m (configSigns d (X ω))
  have hr : Integrable r μ := ((integrable_const 1).sub hv).sub hi
  have hr' : (∫ ω, r ω ∂μ) = 1 - sineFredholmVoid q - gridMass m d := by
    have hw : Integrable (fun ω => 1 - (0:ℝ)^number (X ω) (Ioc 0 q)) μ :=
      (integrable_const 1).sub hv
    unfold r
    rw [integral_sub hw hi, he]
    unfold q
    rw [integral_sub (integrable_const _) hv, hv', integral_const, probReal_univ, one_smul]
    rfl
  change 0 ≤ 1 - sineFredholmVoid q - gridMass m d ∧
    1 - sineFredholmVoid q - gridMass m d ≤ _
  rw [← hr']
  refine ⟨integral_nonneg fun ω => (miss_pointwise (X ω) hd m).1, ?_⟩
  have hi' := fun j hj => (hp j hj).1
  refine (integral_mono hr (integrable_finsetSum _ hi')
    (fun ω => (miss_pointwise (X ω) hd m).2)).trans ?_
  rw [integral_finsetSum _ hi']
  exact (Finset.sum_le_sum (fun j hj => (hp j hj).2)).trans_eq (by simp)

end RiemannResearch.Analysis.SineParity
