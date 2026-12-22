import RiemannResearch.RH.IntegerDPPConductorCutoff
import RiemannResearch.RH.IntegerDPPVacancyCertificates
import RiemannResearch.Analysis.ProjectionTrialEnergy
import RiemannResearch.Analysis.LiCriterionImport.Lc.LiCriterion.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# The logarithmic first-site vacancy and the cost of one repeated zero

Source: Pareto Holes, Sections 13 and 14, supplied by the user, and the
first-site question of December 2026. The finite zero lower estimates
and the evaluated linear mass are explicit analytic inputs. A location
hypothesis alone supplies neither an upper estimate nor a simple-zero law.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.RH.Pareto.IntegerDPP.SharpVacancy
open CoefficientStabilization CoefficientStabilization.TailCapacity
open RiemannResearch.Analysis.ExhaustiveWalk
open LiCriterion (NontrivialZero)

/-- Stage n uses conductors through n+1. -/
def scale (n : ℕ) : ℝ := Real.log ((n : ℝ) + 1)
def cost (n : ℕ) : ℝ := scale n * vacancy n
def target : ℝ := Real.log (27 / (4 * Real.pi)) - Real.eulerMascheroniConstant

/-- A cofinal upper estimate, including when the full sequence is unbounded. -/
def Upper (b : ℝ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, cost n < b + ε

theorem scale_nonneg (n : ℕ) : 0 ≤ scale n :=
  Real.log_nonneg (by simp)

theorem trial_identity {n : ℕ} {f : ThresholdHilbert} (hf : f ∈ finiteSpace n) :
    2 * scale n * ‖paretoPointHilbert 0 - f‖ ^ 2 = cost n +
      2 * scale n * ‖(finiteSpace n).starProjection (paretoPointHilbert 0) - f‖ ^ 2 := by
  rw [RiemannResearch.Analysis.projection_trial_energy (finiteSpace n) _ f hf,
    cost, vacancy_eq_projection_residual]
  ring

theorem trial_le {n : ℕ} {f : ThresholdHilbert} (hf : f ∈ finiteSpace n) :
    cost n ≤ 2 * scale n * ‖paretoPointHilbert 0 - f‖ ^ 2 := by
  rw [trial_identity hf]
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num)
    (scale_nonneg n)) (sq_nonneg _))

def mass (ρ : NontrivialZero) : ℝ :=
  2 * ‖paretoMellin (paretoPointHilbert 0) ρ.val‖ ^ 2
def copies (ρ : NontrivialZero) : ℝ := zeroMult ρ.val

theorem mass_pos (rh : RiemannHypothesis) (ρ : NontrivialZero) : 0 < mass ρ := by
  have hs : 0 < ρ.val.re := by rw [RH_implies_on_line rh ρ.property]; norm_num
  exact mul_pos (by norm_num) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr
    (firstPoint_mellin_positiveHalfPlane_ne_zero _ hs)))

theorem copies_ge (ρ : NontrivialZero) : 1 ≤ copies ρ := by
  unfold copies
  exact_mod_cast zetaSeam.one_le_mult ρ.val ρ.property

/-- Separate finite lower estimates. No infinite sum with squared multiplicity
is required as an input. -/
def FiniteLower : Prop := ∀ S : Finset NontrivialZero, ∀ ε : ℝ, 0 < ε →
  ∀ᶠ n in atTop, (∑ z ∈ S, copies z ^ 2 * mass z) ≤ cost n + ε

def LinearMass : Prop := HasSum (fun z => copies z * mass z) target

theorem finite_budget {b : ℝ} (low : FiniteLower) (up : Upper b)
    (S : Finset NontrivialZero) : (∑ z ∈ S, copies z ^ 2 * mass z) ≤ b := by
  by_contra! h
  let e := ((∑ z ∈ S, copies z ^ 2 * mass z) - b) / 2
  have he : 0 < e := by unfold e; linarith
  obtain ⟨n, hn, hl⟩ := ((up e he).and_eventually (low S e he)).exists
  unfold e at hn hl
  linarith

/-- The exact extra charge of any one specified zero survives the finite
set limit, even when the zero has arbitrarily large height. -/
theorem one_zero_budget {b : ℝ} (rh : RiemannHypothesis) (low : FiniteLower)
    (hm : LinearMass) (up : Upper b) (ρ : NontrivialZero) :
    target + copies ρ * (copies ρ - 1) * mass ρ ≤ b := by
  classical
  unfold LinearMass at hm
  apply le_of_tendsto (hm.add_const (copies ρ * (copies ρ - 1) * mass ρ))
  filter_upwards [eventually_ge_atTop ({ρ} : Finset NontrivialZero)] with S hS
  have hρ : ρ ∈ S := hS (Finset.mem_singleton_self _)
  have he : copies ρ * (copies ρ - 1) * mass ρ ≤
      ∑ z ∈ S, copies z * (copies z - 1) * mass z :=
    Finset.single_le_sum (f := fun z => copies z * (copies z - 1) * mass z)
      (fun z _ => mul_nonneg (mul_nonneg (by linarith [copies_ge z])
        (sub_nonneg.mpr (copies_ge z))) (mass_pos rh z).le) hρ
  apply (add_le_add le_rfl he).trans
  refine le_trans ?_ (finite_budget low up S)
  rw [← Finset.sum_add_distrib]
  exact le_of_eq (Finset.sum_congr rfl (fun z _ => by ring))

theorem simple_of_upper (rh : RiemannHypothesis) (low : FiniteLower)
    (hm : LinearMass) (up : Upper target) :
    ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1 := by
  intro z hz
  let ρ : NontrivialZero := ⟨z, hz⟩
  have h := one_zero_budget rh low hm up ρ
  have he : copies ρ = 1 := by
    by_contra hne
    have ht : 1 < copies ρ := lt_of_le_of_ne (copies_ge ρ) (Ne.symm hne)
    have hp := mul_pos (mul_pos (lt_trans zero_lt_one ht) (sub_pos.mpr ht)) (mass_pos rh ρ)
    linarith
  change (zeroMult z : ℝ) = 1 at he
  exact_mod_cast he

open RiemannResearch.Analysis.FiniteGramCapacity
open RiemannResearch.Analysis.FiniteHilbertConstraints

/-- Exact signed Gram test. Every off-diagonal term is included in E.
The factor of 2 on the left and the 2E on the right come from the
first-site normalization and the finite projection formula. -/
def GramWindows (b : ℝ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop,
    ∃ c : Fin n → ℝ, 0 < finiteTrialEnergy n c ∧
      2 * scale n * finiteTrialEnergy n c <
        (b + ε) * (finiteTrialSource n c ^ 2 + 2 * finiteTrialEnergy n c)

theorem upper_iff_gram (b : ℝ) : Upper b ↔ GramWindows b := by
  constructor
  · intro hup ε hε
    have ht : Tendsto scale atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_atTop_mono (fun n : ℕ =>
        show (n : ℝ) ≤ (n : ℝ) + 1 by linarith) tendsto_natCast_atTop_atTop)
    apply ((hup ε hε).and_eventually (ht.eventually (eventually_ge_atTop (b+ε)))).mono
    rintro n ⟨hn, hL⟩
    have hC : 0 < tailCapacity n := by
      by_contra! hc
      have he := le_antisymm hc (tailCapacity_nonneg n)
      rw [cost, vacancy_eq_capacity, he] at hn
      norm_num at hn
      exact (not_lt_of_ge hL) hn
    let c := inverseSource (finiteTailAtom_independent n) (reciprocalSource n)
    have hA : finiteTrialSource n c = tailCapacity n := rfl
    have hE : finiteTrialEnergy n c = tailCapacity n := by
      change ‖minimumVector (finiteTailAtom_independent n) (reciprocalSource n)‖ ^ 2 =
        capacity (finiteTailAtom_independent n) (reciprocalSource n)
      exact (capacity_eq_norm_sq (finiteTailAtom_independent n) (reciprocalSource n)).symm
    refine ⟨c, hE.symm ▸ hC, ?_⟩
    rw [cost, vacancy_eq_capacity, ← mul_div_assoc] at hn
    have h := (div_lt_iff₀ (by linarith : 0 < tailCapacity n + 2)).mp hn
    rw [hE, hA]
    linarith only [mul_lt_mul_of_pos_right h hC]
  · intro hw ε hε
    apply (hw ε hε).mono
    rintro n ⟨c, he, h⟩
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (vacancy_le_finiteTrial_bound n c he) (scale_nonneg n)) ?_
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    linarith only [h]

/-- Using real liminf requires an upper cofinal bound, since real sSup
is totalized even for unbounded sets. Upper supplies this automatically. -/
theorem liminf_le {b : ℝ} (h : Upper b) : liminf cost atTop ≤ b := by
  by_contra! ht
  let e := (liminf cost atTop - b) / 2
  have he : 0 < e := by unfold e; linarith
  have hb : IsBoundedUnder (· ≥ ·) atTop cost :=
    isBoundedUnder_of_eventually_ge (a := 0) (Eventually.of_forall fun n =>
      mul_nonneg (scale_nonneg n) (vacancy_pos n).le)
  have hp := (h e he).mono (fun n hn => hn.le)
  have hle : liminf cost atTop ≤ b + e := liminf_le_of_frequently_le hp hb
  unfold e at hle
  linarith

theorem upper_of_liminf {b : ℝ} (hc : IsCoboundedUnder (· ≥ ·) atTop cost)
    (h : liminf cost atTop ≤ b) : Upper b := by
  intro ε hε
  exact frequently_lt_of_liminf_lt hc (by linarith)

theorem upper_cobounded {b : ℝ} (h : Upper b) :
    IsCoboundedUnder (· ≥ ·) atTop cost := by
  refine ⟨b + 1, ?_⟩
  intro a ha
  change ∀ᶠ n in atTop, a ≤ cost n at ha
  obtain ⟨n, hn, hl⟩ := ((h 1 one_pos).and_eventually ha).exists
  exact hl.trans hn.le

theorem sharp_and_simple (rh : RiemannHypothesis) (low : FiniteLower)
    (hm : LinearMass) (windows : GramWindows target) :
    liminf cost atTop = target ∧ ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1 := by
  have up := (upper_iff_gram target).mpr windows
  refine ⟨le_antisymm (liminf_le up) ?_, simple_of_upper rh low hm up⟩
  have hlo := upper_of_liminf (upper_cobounded up) (le_refl _)
  unfold LinearMass at hm
  apply le_of_tendsto hm
  exact Eventually.of_forall fun S => le_trans (Finset.sum_le_sum fun z _ =>
    mul_le_mul_of_nonneg_right (by nlinarith [copies_ge z] : copies z ≤ copies z ^ 2)
      (mass_pos rh z).le) (finite_budget low hlo S)

/-! ## A logarithmically tapered Möbius trial -/

def atomAt (d : ℕ) : ThresholdHilbert :=
  if 2 ≤ d then residueAtom (d - 2) else 0

theorem atomAt_mem {n d : ℕ} (hd : d ≤ n + 1) : atomAt d ∈ finiteSpace n := by
  unfold atomAt
  split_ifs with h
  · change residueAtom _ ∈ Submodule.span ℝ (Set.range (fun i : Fin n => residueAtom i.val))
    exact Submodule.subset_span ⟨⟨d-2, by omega⟩, rfl⟩
  · exact Submodule.zero_mem _

theorem atomAt_value (d k : ℕ) (hd : 0 < d) :
    hilbertSequence (atomAt d) k = (k : ℝ) / d - ((k / d : ℕ) : ℝ) := by
  unfold atomAt
  split_ifs with h
  · rw [residueAtom, normalizedResidueHilbert_sequence, Nat.sub_add_cancel h]
    unfold ArithmeticCumulative.residueFraction
    have hk : ((k % d : ℕ) : ℝ) + d * ((k / d : ℕ) : ℝ) = k := by
      exact_mod_cast Nat.mod_add_div k d
    have hd' : (d : ℝ) ≠ 0 := by positivity
    field_simp
    linarith
  · have : d = 1 := by omega
    subst d
    change hilbertSequenceLinear 0 k = _
    simp

def slope (a : ℕ → ℝ) (M : ℕ) : ℝ := ∑ d ∈ Finset.Icc 1 M, a d / d

/-- The final conductor K absorbs the entire linear drift. -/
def corrected (a : ℕ → ℝ) (M K : ℕ) : ThresholdHilbert :=
  (∑ d ∈ Finset.Icc 1 M, a d • (atomAt (2*d) - atomAt d)) +
    ((K : ℝ) / 2 * (slope a M - 1)) • atomAt K

theorem corrected_mem (a : ℕ → ℝ) {n M K : ℕ} (hM : 2*M ≤ n+1) (hK : K ≤ n+1) :
    corrected a M K ∈ finiteSpace n := by
  refine Submodule.add_mem _ (Submodule.sum_mem _ ?_) (Submodule.smul_mem _ _ (atomAt_mem hK))
  intro d hd
  have h := (Finset.mem_Icc.mp hd).2
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (atomAt_mem (by omega)) (atomAt_mem (by omega)))

/-- Full floor formula, including the boundary correction at every k ≥ K. -/
theorem corrected_value (a : ℕ → ℝ) (M K k : ℕ) (hK : 0 < K) :
    hilbertSequence (corrected a M K) k = -(k : ℝ) / 2 +
      (∑ d ∈ Finset.Icc 1 M, a d * (((k / d : ℕ) : ℝ) - ((k / (2*d) : ℕ) : ℝ))) -
      (K : ℝ) / 2 * (slope a M - 1) * ((k / K : ℕ) : ℝ) := by
  have hrow (d : ℕ) (hd : d ∈ Finset.Icc 1 M) :
      a d * (hilbertSequence (atomAt (2*d)) k - hilbertSequence (atomAt d) k) =
      a d * (((k / d : ℕ) : ℝ) - ((k / (2*d) : ℕ) : ℝ)) - k / (2 : ℝ) * (a d / d) := by
    have hd0 : 0 < d := (Finset.mem_Icc.mp hd).1
    rw [atomAt_value _ _ (by positivity), atomAt_value _ _ hd0]
    push_cast
    ring
  change hilbertSequenceLinear (corrected a M K) k = _
  simp only [corrected, map_add, map_sum, map_smul, map_sub, Finset.sum_apply,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  change (∑ d ∈ Finset.Icc 1 M, a d * (hilbertSequence (atomAt (2*d)) k -
    hilbertSequence (atomAt d) k)) + (K : ℝ) / 2 * (slope a M - 1) *
      hilbertSequence (atomAt K) k = _
  rw [Finset.sum_congr rfl hrow, Finset.sum_sub_distrib, ← Finset.mul_sum,
    atomAt_value K k hK]
  have hK' : (K : ℝ) ≠ 0 := by positivity
  unfold slope
  field_simp
  ring

def taper (y : ℝ) (d : ℕ) : ℝ :=
  (ArithmeticFunction.moebius d : ℝ) * (y - Real.log d)

def trial (y : ℝ) (M : ℕ) : ThresholdHilbert := y⁻¹ • corrected (taper y) M (2*M)

theorem trial_mem (y : ℝ) {n M : ℕ} (h : 2*M ≤ n+1) : trial y M ∈ finiteSpace n :=
  Submodule.smul_mem _ _ (corrected_mem _ h h)

def meanTrial {J : ℕ} (y : Fin J → ℝ) (M : Fin J → ℕ) : ThresholdHilbert :=
  (J : ℝ)⁻¹ • ∑ j, trial (y j) (M j)

theorem meanTrial_mem {J n : ℕ} (y : Fin J → ℝ) (M : Fin J → ℕ)
    (h : ∀ j, 2 * M j ≤ n+1) : meanTrial y M ∈ finiteSpace n := by
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => trial_mem _ (h j))

/-- A split of the actual averaged residual into a head and a small tail.
The two pieces need not be orthogonal. -/
def TaperWindows (b : ℝ) : Prop := ∀ δ : ℝ, 0 < δ → ∃ᶠ n in atTop,
    ∃ (J : ℕ) (y : Fin J → ℝ) (M : Fin J → ℕ) (p : ThresholdHilbert),
      0 < J ∧ (∀ j, 0 < y j ∧ M j = ⌊Real.exp (y j)⌋₊ ∧ 2 * M j ≤ n+1) ∧
      2 * scale n * ‖p‖ ^ 2 ≤ b + δ ∧
      2 * scale n * ‖paretoPointHilbert 0 - meanTrial y M - p‖ ^ 2 ≤ δ ^ 2

theorem upper_of_taper {b : ℝ} (hw : TaperWindows b) : Upper b := by
  intro ε he
  let δ := min 1 (ε / (|b| + 5))
  have hd : 0 < δ := by unfold δ; positivity
  have hd1 : δ ≤ 1 := min_le_left _ _
  have he' : δ * (|b| + 5) ≤ ε := (le_div_iff₀ (by positivity : 0 < |b| + 5)).mp
    (min_le_right _ _)
  apply (hw δ hd).mono
  rintro n ⟨J, y, M, p, _, hm, hp, ht⟩
  let t := paretoPointHilbert 0 - meanTrial y M - p
  have hr := trial_le (meanTrial_mem y M (n := n) (fun j => (hm j).2.2))
  have hnorm : ‖paretoPointHilbert 0 - meanTrial y M‖ ≤ ‖p‖ + ‖t‖ := by
    rw [← show p + t = paretoPointHilbert 0 - meanTrial y M by unfold t; abel]
    exact norm_add_le _ _
  have hs : 0 ≤ 2 * scale n := mul_nonneg (by norm_num) (scale_nonneg n)
  have hsq := mul_le_mul_of_nonneg_left (sq_le_sq₀ (norm_nonneg _)
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) |>.mpr hnorm) hs
  change 2 * scale n * ‖t‖ ^ 2 ≤ δ ^ 2 at ht
  have hy : δ * cost n ≤ (δ + δ^2) * (b + δ) + (δ + 1) * δ^2 := by
    linarith only [mul_le_mul_of_nonneg_left (hr.trans hsq) hd.le,
      mul_nonneg hs (sq_nonneg (δ * ‖p‖ - ‖t‖)),
      mul_le_mul_of_nonneg_left hp (show 0 ≤ δ + δ^2 by positivity),
      mul_le_mul_of_nonneg_left ht (show 0 ≤ δ + 1 by positivity)]
  refine lt_of_mul_lt_mul_left ?_ hd.le
  linarith only [hy, mul_le_mul_of_nonneg_left he' hd.le,
    mul_le_mul_of_nonneg_left (le_abs_self b) (sq_nonneg δ),
    mul_le_mul_of_nonneg_left hd1 (sq_nonneg δ), pow_pos hd 2]

theorem sharp_and_simple_of_taper (rh : RiemannHypothesis) (low : FiniteLower)
    (hm : LinearMass) (hw : TaperWindows target) :
    liminf cost atTop = target ∧ ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1 :=
  sharp_and_simple rh low hm ((upper_iff_gram target).mp (upper_of_taper hw))

end RiemannResearch.RH.Pareto.IntegerDPP.SharpVacancy
