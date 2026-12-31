import Lean.Util.CollectAxioms
import RiemannResearch.Analysis.OrdinateTailInterpolation
import RiemannResearch.Analysis.PrimePhaseTorus
import RiemannResearch.Analysis.PhaseDecoding
import RiemannResearch.Analysis.TiltedBandwidth
import RiemannResearch.Analysis.TiltedPrimeOrdinate
import RiemannResearch.Analysis.TiltedSilent
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Attained two-prime Mellin tests for the silent tilt

Source: the user's proposal to combine actual ordinate rigidity with 2 and 3.
We fit the inverse squared torus distance on the *distinct* nonzero gaps.
All labels, including repeated ones, remain in the sums. One fit works for
every tilt, even if the permitted ordinates start beyond the entire sample.
The coefficient estimate below concerns every passing fit, not just an
exact minimizer. Neither interpolation nor this necessary estimate proves
cofinal strict passage.
-/

noncomputable section
open Finset Filter Zeta23
namespace RiemannResearch.Analysis.TwoPrimeTail
open PrimePhaseTorus OrdinateRigidity TiltedPrimeOrdinate ActualZeroOrdinate

/-- Squared distance to the identity on the two-prime torus. -/
def weight (d : ℝ) : ℝ :=
  dist (primePhase 2 d) 0 ^ 2 + dist (primePhase 3 d) 0 ^ 2

theorem weight_sub (s t : ℝ) :
    weight (s - t) = dist (primePhase 2 s) (primePhase 2 t) ^ 2 +
      dist (primePhase 3 s) (primePhase 3 t) ^ 2 := by
  simp only [weight, primePhase, mul_sub, AddCircle.coe_sub, dist_eq_norm_sub,
    sub_zero]

theorem weight_eq_zero (s t : ℝ) : weight (s - t) = 0 ↔ s = t := by
  rw [weight_sub, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]
  simp only [sq_eq_zero_iff, dist_eq_zero]
  exact ⟨fun h => two_prime_phase_injective Nat.prime_two Nat.prime_three
    (by decide) (Prod.ext h.1 h.2), fun h => by subst t; exact ⟨rfl,rfl⟩⟩

structure Fit (H : ℝ) where
  support : Finset (TailIndex H)
  coeff : TailIndex H → ℝ

variable {H : ℝ}

def Fit.value (f : Fit H) (d : ℝ) : ℝ :=
  ∑ z ∈ f.support, f.coeff z * component z d

def Fit.mass (f : Fit H) : ℝ := ∑ z ∈ f.support, |f.coeff z|

def Fit.loss (f : Fit H) (d : ℝ) : ℝ := (1 - weight d * f.value d) ^ 2

theorem Fit.loss_zero (f : Fit H) : f.loss 0 = 1 := by
  have h : weight 0 = 0 := by simpa using (weight_eq_zero 0 0).mpr rfl
  simp [Fit.loss, h]

variable {ι : Type*} [Fintype ι]

def Fit.cost (f : Fit H) (y u : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, f.loss (y i - y j) * Real.exp ((u i + u j)/2)

/-- The full residual, including both orientations of every nontied pair. -/
theorem Fit.cost_eq (f : Fit H) (y u : ι → ℝ) :
    f.cost y u = tieMass y u +
      ∑ i, ∑ j ∈ univ.filter (fun j => y j ≠ y i),
        f.loss (y i - y j) * Real.exp ((u i + u j)/2) := by
  unfold Fit.cost tieMass
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : y j = y i
  · simp [h, f.loss_zero]
  · simp [h]

theorem Fit.tieMass_le (f : Fit H) (y u : ι → ℝ) : tieMass y u ≤ f.cost y u := by
  rw [f.cost_eq]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)

/-- Finite attainment, simultaneously in all tilts. Repeated differences are
interpolated once. Their multiplicities are retained in the energy. -/
theorem attained (H : ℝ) (y : ι → ℝ) :
    ∃ f : Fit H, ∀ u : ι → ℝ, f.cost y u = tieMass y u := by
  classical
  let gaps := univ.image (fun p : ι × ι => y p.1 - y p.2)
  obtain ⟨s,c,h⟩ := interpolate H (fun d : ↥gaps => (d : ℝ))
    Subtype.val_injective (fun d => (weight d.val)⁻¹)
  let f : Fit H := ⟨s,c⟩
  refine ⟨f, fun u => ?_⟩
  rw [f.cost_eq, add_eq_left]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j hj => ?_
  have hd : y i - y j ∈ gaps := mem_image.mpr ⟨(i,j), mem_univ _, rfl⟩
  have hv : f.value (y i - y j) = (weight (y i - y j))⁻¹ := h ⟨_,hd⟩
  have hw : weight (y i - y j) ≠ 0 :=
    (weight_eq_zero _ _).not.mpr (Ne.symm (mem_filter.mp hj).2)
  rw [Fit.loss, hv, mul_inv_cancel₀ hw]
  simp

theorem band_iff (H : ℝ) (y u : ι → ℝ) (B : ℝ) :
    (∃ R : ℝ, 0 < R ∧ max (energy y u R) (energy y (-u) R) < B) ↔
      ∃ f : Fit H, max (f.cost y u) (f.cost y (-u)) < B := by
  rw [common_band_iff]
  constructor
  · intro h
    obtain ⟨f,hf⟩ := attained H y
    exact ⟨f, by rwa [hf, hf]⟩
  · rintro ⟨f,h⟩
    exact lt_of_le_of_lt (max_le_max (f.tieMass_le _ _) (f.tieMass_le _ _)) h

theorem pass_iff (H : ℝ) (X : ℕ) (T : ℝ) :
    Silent.Pass X T ↔ ∃ f : Fit H,
      max (f.cost (copyOrdinate T) (Silent.shift X T))
          (f.cost (copyOrdinate T) (-(Silent.shift X T))) < (Ncount 0 T : ℝ) + 2 :=
  band_iff H _ _ _

theorem reduced_iff (cut : ℕ → ℝ → ℝ) :
    Silent.Reduced ↔ ∃ᶠ X : ℕ in atTop, ∃ᶠ T : ℝ in atTop, ∃ f : Fit (cut X T),
      max (f.cost (copyOrdinate T) (Silent.shift X T))
          (f.cost (copyOrdinate T) (-(Silent.shift X T))) < (Ncount 0 T : ℝ) + 2 := by
  unfold Silent.Reduced
  exact frequently_congr (Eventually.of_forall fun X =>
    frequently_congr (Eventually.of_forall fun T => pass_iff (cut X T) X T))

theorem Fit.abs_value_le (f : Fit H) (d : ℝ) : |f.value d| ≤ f.mass := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  have hp : ‖phase d z.1.val‖ = 1 := by
    simp [phase, Complex.norm_exp]
  have hc : |component z d| ≤ 1 := by
    rw [← hp, component]
    split
    · exact Complex.abs_re_le_norm _
    · exact Complex.abs_im_le_norm _
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) hc

private theorem neutral_le (f : Fit H) (y u : ι → ℝ) :
    2 * (∑ i, ∑ j, f.loss (y i - y j)) ≤ f.cost y u + f.cost y (-u) := by
  unfold Fit.cost
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_add, mul_comm (2 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simp only [Pi.neg_apply]
  linarith [Real.add_one_le_exp ((u i + u j) / 2),
    Real.add_one_le_exp ((-u i + -u j) / 2)]

private theorem near_loss (f : Fit H) {s t : ℝ} {m : ℕ} (hm : 0 < m)
    (hb : f.mass ≤ (m : ℝ) ^ 2 / 8)
    (h₂ : dist (primePhase 2 s) (primePhase 2 t) < 1 / (m : ℝ))
    (h₃ : dist (primePhase 3 s) (primePhase 3 t) < 1 / (m : ℝ)) :
    1/2 ≤ f.loss (s-t) := by
  have hw : weight (s-t) ≤ 2 * (1 / (m : ℝ)) ^ 2 := by
    rw [weight_sub, two_mul]
    exact add_le_add (pow_le_pow_left₀ dist_nonneg h₂.le 2)
      (pow_le_pow_left₀ dist_nonneg h₃.le 2)
  have h : weight (s-t) * f.value (s-t) ≤ 1/4 := by
    have hn : 0 ≤ weight (s-t) := by unfold weight; positivity
    calc
      _ ≤ weight (s-t) * ((m : ℝ) ^ 2 / 8) := mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans ((f.abs_value_le _).trans hb)) hn
      _ ≤ 2 * (1 / (m : ℝ)) ^ 2 * ((m : ℝ) ^ 2 / 8) :=
        mul_le_mul_of_nonneg_right hw (by positivity)
      _ = 1/4 := by
        have : 0 < (m : ℝ) := by positivity
        field_simp
        ring
  unfold Fit.loss
  nlinarith [sq_nonneg (weight (s-t) * f.value (s-t) - 1/4)]

/-- Quantitative obstruction for every passing fit. The total off-diagonal
loss is below two, so at most three rows can cost at least one half each.
The remaining labels must occupy separate cells of the two-prime torus if
the coefficient mass is at most m²/8. No height bound on the modes is used. -/
theorem mass_needed (y u : ι → ℝ) (f : Fit H) {m : ℕ} (hm : 0 < m)
    (hc : m ^ 2 + 3 < Fintype.card ι)
    (hp : max (f.cost y u) (f.cost y (-u)) < (Fintype.card ι : ℝ) + 2) :
    (m : ℝ) ^ 2 / 8 < f.mass := by
  classical
  by_contra! hb
  let row (i : ι) := ∑ j ∈ univ.erase i, f.loss (y i - y j)
  have hr (i : ι) : 0 ≤ row i := sum_nonneg fun _ _ => sq_nonneg _
  have he : (∑ i, ∑ j, f.loss (y i - y j)) = ∑ i, (row i + 1) := by
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_erase_add _ _ (mem_univ i), sub_self, f.loss_zero]
  have hsum : ∑ i, row i < 2 := by
    have hn := neutral_le f y u
    rw [he, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] at hn
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hp
    linarith
  let good := univ.filter fun i => row i < 1/2
  have hbad : (univ \ good).card ≤ 3 := by
    have h : ((univ \ good).card : ℝ) * (1/2) < 2 := calc
      _ = ∑ _i ∈ univ \ good, (1/2 : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ univ \ good, row i := by
        refine sum_le_sum fun i hi => le_of_not_gt fun hlt => ?_
        exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _, hlt⟩)
      _ ≤ ∑ i, row i := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hr i)
      _ < 2 := hsum
    have h4 : (univ \ good).card < 4 := by
      exact_mod_cast (show ((univ \ good).card : ℝ) < 4 by linarith)
    omega
  rw [card_sdiff_of_subset (subset_univ _), card_univ] at hbad
  let a (i : ↥good) (b : Bool) := Real.log (if b then 2 else 3) / (2*Real.pi) * y i.val
  have hn : m ^ Fintype.card Bool < Fintype.card ↥good := by
    rw [Fintype.card_bool, Fintype.card_coe]
    omega
  obtain ⟨i,j,hij,hclose⟩ := PhaseDecoding.finite_phase_collision a m hm hn
  have hlo : 1/2 ≤ f.loss (y i.val - y j.val) :=
    near_loss f hm hb (by simpa [a,primePhase] using hclose true)
      (by simpa [a,primePhase] using hclose false)
  have hmem : j.val ∈ univ.erase i.val :=
    mem_erase.mpr ⟨fun h => hij (Subtype.ext h.symm), mem_univ _⟩
  have hle : f.loss (y i.val - y j.val) ≤ row i.val :=
    single_le_sum (f := fun k => f.loss (y i.val - y k)) (fun _ _ => sq_nonneg _) hmem
  exact (not_lt_of_ge (hlo.trans hle)) (mem_filter.mp i.property).2

/-- Even when the tail cutoff, tilt and fit are chosen after seeing the
sample, no fixed bound on the coefficient mass permits cofinal passage. -/
theorem bounded_mass_eventually_fails (B : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ (H : ℝ) (f : Fit H) (u : Copies T → ℝ), f.mass ≤ B →
      (Ncount 0 T : ℝ) + 2 ≤
        max (f.cost (copyOrdinate T) u) (f.cost (copyOrdinate T) (-u)) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max (8 * B) 1)
  have hm' : 1 < (m : ℝ) := (le_max_right _ _).trans_lt hm
  have hm0 : 0 < m := by exact_mod_cast (show (0 : ℝ) < m by linarith)
  have hB : B ≤ (m : ℝ) ^ 2 / 8 := by
    nlinarith [(le_max_left _ _).trans_lt hm]
  let b := ((m ^ 2 + 4 : ℕ) : ℝ)
  have hp : 0 < 16 * Real.pi := by positivity
  filter_upwards [eventually_count_ge_log, eventually_ge_atTop (b * (16 * Real.pi)),
    Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop (0 : ℝ)]
    with T hN hT hL hT0
  have ht : ((m ^ 2 + 4 : ℕ) : ℝ) ≤ (Ncount 0 T : ℝ) := calc
    b ≤ T / (16 * Real.pi) := (le_div_iff₀ hp).mpr hT
    _ ≤ T / (16 * Real.pi) * Real.log T :=
      le_mul_of_one_le_right (div_nonneg hT0 hp.le) hL
    _ = 1 / (16 * Real.pi) * T * Real.log T := by ring
    _ ≤ _ := hN
  intro H f u hf
  by_contra! h
  have hc : m ^ 2 + 4 ≤ Ncount 0 T := by exact_mod_cast ht
  rw [← card_copies] at h hc
  exact (not_lt_of_ge (hf.trans hB)) (mass_needed (copyOrdinate T) u f hm0 (by omega) h)

end RiemannResearch.Analysis.TwoPrimeTail

run_cmd do
  for decl in [``RiemannResearch.Analysis.TwoPrimeTail.attained,
      ``RiemannResearch.Analysis.TwoPrimeTail.reduced_iff,
      ``RiemannResearch.Analysis.TwoPrimeTail.mass_needed,
      ``RiemannResearch.Analysis.TwoPrimeTail.bounded_mass_eventually_fails] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {axiomName}"
