import RiemannResearch.Analysis.FZAnnularEquivalence
import RiemannResearch.Analysis.FiniteStrictTail
import RiemannResearch.Analysis.FZMetricAnnular
import Mathlib.Tactic

/-!
# Uniform Selberg tails in a phase window

The analytic input is isolated in `PhaseSelberg`. The strict tail omits
all line zeros at level zero, so the unweighted term must remain separate.
See RH/FZPhaseSelberg.md for the analytic argument and its sources.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

def arcCopies (α T z W : ℝ) : Finset (Copies T) :=
  Finset.univ.filter (fun i => Real.log T * |offset (point α T i) z| ≤ W)

def scaledMark (T : ℝ) (i : Copies T) := Real.log T * copyDisplacement T i

def phaseStrictTail (α T z W s : ℝ) :=
  FiniteStrictTail.tail (arcCopies α T z W) (scaledMark T) s

/-- Uniform in the phase and simultaneously in all nonnegative thresholds. -/
def PhaseSelberg (α W b : ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℝ in atTop, ∀ z ∈ Icc (0 : ℝ) 1,
    phaseWindow α 0 T z W ≤ K * T ∧
      ∀ s : ℝ, 0 ≤ s → phaseStrictTail α T z W s ≤ K * T * Real.exp (-b * s)

theorem phaseWindow_eq_arc (α c T z W : ℝ) :
    phaseWindow α c T z W =
      ∑ i ∈ arcCopies α T z W, Real.exp (c * scaledMark T i) := by
  simp only [phaseWindow, arcCopies, Finset.sum_filter, tilt, scaledMark, mul_assoc]

/-- Exact finite layer cake, retaining the entire critical-line atom. -/
theorem phaseWindow_layerCake {T : ℝ} (ht : 1 ≤ T) (α c z W : ℝ) :
    phaseWindow α c T z W = phaseWindow α 0 T z W +
      ∫ s in (0 : ℝ)..(Real.log T / 2),
        phaseStrictTail α T z W s * (c * Real.exp (c * s)) := by
  have hl := Real.log_nonneg ht
  let S := arcCopies α T z W
  let x := scaledMark T
  have hx (i : Copies T) : 0 ≤ x i := mul_nonneg hl (abs_nonneg _)
  have hx' (i : Copies T) : x i ≤ Real.log T / 2 := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (displacement_lt_half i.1.2).le hl
  have h := FiniteStrictTail.layerCake S x (fun t => Real.exp (c*t))
    (fun t => c * Real.exp (c*t)) (by fun_prop)
    (fun t => by
      simpa only [Function.comp_def, mul_one, mul_comm] using
        (Real.hasDerivAt_exp (c*t)).comp t ((hasDerivAt_id t).const_mul c))
    0 (Real.log T / 2) (by positivity) (fun i _ => hx' i)
  simp only [mul_zero, Real.exp_zero, one_mul] at h
  rw [phaseWindow_eq_arc, phaseWindow_eq_arc]
  change (∑ i ∈ S, Real.exp (c * x i)) = (∑ i ∈ S, Real.exp (0 * x i)) +
    ∫ s in (0 : ℝ)..(Real.log T / 2),
      FiniteStrictTail.tail S x s * (c * Real.exp (c * s))
  have hh := (eq_sub_iff_add_eq.mpr (by exact (add_comm _ _).trans h.symm :
      (∫ s in (0 : ℝ)..(Real.log T / 2), FiniteStrictTail.tail S x s *
        (c * Real.exp (c * s))) + FiniteStrictTail.tail S x 0 =
        FiniteStrictTail.badSum S x (fun t => Real.exp (c*t)) 0))
  rw [hh, ← add_sub_assoc, eq_sub_iff_add_eq]
  unfold FiniteStrictTail.tail FiniteStrictTail.badSum
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases (hx i).eq_or_lt with hi|hi
  · simp [← hi]
  simp [hi, add_comm]

/-- The upper endpoint yields a finite negative correction. -/
theorem phaseWindow_of_tail {α T z W b c K : ℝ} (ht : 1 ≤ T)
    (hc : 0 ≤ c) (hcb : c < b)
    (h : ∀ s : ℝ, 0 ≤ s → phaseStrictTail α T z W s ≤ K * Real.exp (-b * s)) :
    phaseWindow α c T z W ≤ phaseWindow α 0 T z W +
      K * c * ((1 - Real.exp (-(b-c) * (Real.log T / 2))) / (b-c)) := by
  have hl := Real.log_nonneg ht
  have hd := sub_pos.mpr hcb
  have he := Real.integral_neg_exp 0 (Real.log T / 2) (b-c) hd.ne'
  rw [mul_zero, Real.exp_zero] at he
  rw [phaseWindow_layerCake ht, ← he]
  refine add_le_add le_rfl ?_
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by positivity)
    (FiniteStrictTail.intervalIntegrable_tail_mul _ _ (fun s => c * Real.exp (c*s))
      (by fun_prop) 0 _) (by apply Continuous.intervalIntegrable; fun_prop)
  intro s hs
  refine (mul_le_mul_of_nonneg_right (h s hs.1)
    (by positivity : 0 ≤ c * Real.exp (c*s))).trans_eq ?_
  rw [mul_mul_mul_comm, ← Real.exp_add]
  rw [show -b*s + c*s = -(b-c)*s by ring]

theorem weighted_of_phaseSelberg {α W b c : ℝ} (hc : 0 ≤ c) (hcb : c < b)
    (h : PhaseSelberg α W b) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ T : ℝ in atTop, ∀ z ∈ Icc (0 : ℝ) 1,
      phaseWindow α c T z W ≤ D * T := by
  obtain ⟨K, hK, he⟩ := h
  have hd := sub_pos.mpr hcb
  refine ⟨K * (1 + c / (b-c)), by positivity, ?_⟩
  filter_upwards [he, eventually_ge_atTop (1 : ℝ)] with T hT ht
  intro z hz
  obtain ⟨hm, hn⟩ := hT z hz
  have ht' : 0 ≤ T := zero_le_one.trans ht
  refine (phaseWindow_of_tail ht hc hcb hn).trans ?_
  refine (add_le_add hm (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (sub_le_self 1 (Real.exp_nonneg _)) hd.le)
    (by positivity : 0 ≤ K*T*c))).trans_eq ?_
  ring

/-- A strong moment gives a weak tail even at its own exponent. -/
theorem phaseStrictTail_markov {b : ℝ} (hb : 0 ≤ b) (α T z W s : ℝ) :
    phaseStrictTail α T z W s ≤ phaseWindow α b T z W * Real.exp (-b * s) := by
  unfold phaseStrictTail FiniteStrictTail.tail
  rw [phaseWindow_eq_arc, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  split
  · rename_i hi
    rw [← Real.exp_add, Real.one_le_exp_iff]
    linarith only [mul_le_mul_of_nonneg_left hi.le hb]
  exact mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)

theorem phaseSelberg_of_localMass {α W b A : ℝ} (hw : 0 ≤ W) (hb : 0 ≤ b)
    (hm : LocalMass α b A) : PhaseSelberg α W b := by
  refine ⟨(1+W)^2 * |A|, by positivity, ?_⟩
  filter_upwards [hm, eventually_gt_atTop (1 : ℝ)] with T hT ht
  have hl := Real.log_nonneg ht.le
  intro z hz
  have h : phaseWindow α b T z W ≤ (1+W)^2 * |A| * T := by
    rw [mul_assoc]
    exact (phaseWindow_le_soft ht hw α b z).trans
      (mul_le_mul_of_nonneg_left ((hT z hz).trans
        (mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith))) (sq_nonneg _))
  refine ⟨le_trans ?_ h, fun s _ => (phaseStrictTail_markov hb α T z W s).trans
    (mul_le_mul_of_nonneg_right h (Real.exp_nonneg _))⟩
  rw [phaseWindow_eq_arc, phaseWindow_eq_arc]
  apply Finset.sum_le_sum
  intro i _
  rw [zero_mul, Real.exp_le_exp]
  exact mul_nonneg hb (mul_nonneg hl (abs_nonneg _))

/-- The widened window at T + 2 pays for every outer disk. -/
theorem full_of_phaseSelberg {α b c : ℝ} (ha : 0 < α) (hc : 0 ≤ c) (hcb : c < b)
    (h : PhaseSelberg α (2 * α * outerScale α) b) : FullAnnularBound α c := by
  obtain ⟨D, hD, he⟩ := weighted_of_phaseSelberg hc hcb h
  have hF := annularFactor_nonneg (outerScale_pos ha).le c
  have hb := lowerCost_nonneg α
  refine ⟨annularFactor (outerScale α) c * (2*D + lowerCost α), by positivity, ?_⟩
  filter_upwards [fullAnnuli_le_window ha hc, eventually_ge_atTop (2 : ℝ),
    (tendsto_atTop_add_const_right atTop 2 tendsto_id).eventually he] with T hw ht hd
  intro z hz
  refine (hw z hz).trans ?_
  rw [mul_assoc (annularFactor _ _), add_mul]
  apply mul_le_mul_of_nonneg_left _ hF
  refine add_le_add ((hd z hz).trans ?_) (le_mul_of_one_le_right hb (by linarith))
  change D * (T + 2) ≤ 2 * D * T
  linarith only [mul_le_mul_of_nonneg_left ht hD]

theorem annularComparison_of_phaseSelberg {α b c : ℝ} (ha : 0 < α) (hc : 0 ≤ c)
    (hcb : c < b) (h : PhaseSelberg α (2 * α * outerScale α) b) :
    AnnularComparison α c :=
  (annularComparison_iff_clipped ha hc).mpr (clipped_of_full (full_of_phaseSelberg ha hc hcb h))

/-- The equivalence is for the entire open range. The converse at a single
tilt uses a strictly stronger tail exponent. -/
theorem annularFamily_iff_phaseSelberg {α : ℝ} (ha : 0 < α) :
    (∀ c : ℝ, 0 ≤ c → c < 1 → AnnularComparison α c) ↔
      ∀ b : ℝ, 0 < b → b < 1 → PhaseSelberg α (2 * α * outerScale α) b := by
  constructor
  · intro h b hb hb'
    obtain ⟨A, hm⟩ := localMass_of_annularComparison ha hb.le hb' (h b hb.le hb')
    have hk := outerScale_pos ha
    exact phaseSelberg_of_localMass (by positivity) hb.le hm
  intro h c hc hc'
  obtain ⟨b, hcb, hb⟩ := exists_between hc'
  exact annularComparison_of_phaseSelberg ha hc hcb (h b (hc.trans_lt hcb) hb)

#print axioms phaseWindow_layerCake
#print axioms annularFamily_iff_phaseSelberg

/-- A single exceptional set works simultaneously for every phase width
and every nonnegative tail rate below one. -/
theorem phaseSelberg_ae :
    ∀ᵐ α : ℝ, ∀ W : ℝ, 0 ≤ W → ∀ b : ℝ, 0 ≤ b → b < 1 → PhaseSelberg α W b := by
  filter_upwards [localMass_ae] with α h
  intro W hw b hb hb'
  obtain ⟨A, hm⟩ := h b hb hb'
  exact phaseSelberg_of_localMass hw hb hm

#print axioms phaseSelberg_ae

end RiemannResearch.Analysis.FZInterval
