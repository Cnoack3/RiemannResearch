import RiemannResearch.Analysis.HankelWindow
import RiemannResearch.Analysis.ActualZeroDiscrepancy
import RiemannResearch.Analysis.CompanionEndpoint
import RiemannResearch.Analysis.CompanionCriticalScale
import RiemannResearch.Analysis.RealXiPrimeCountBudget
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.RH.WeilExplicitFormula.RvM.Statement
import RiemannResearch.RH.WeilExplicitFormula.GammaFacts.Complete
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The distinct count from the largest nonzero localized Hankel determinant

Source: user-provided SquarefreeXiMoments for the squared Vandermonde
mechanism. Localization before taking the rank makes the cutoff exact at a
zero. The classical all-copy main term uses the project's Zeta23 theorem.
-/

noncomputable section
open Zeta23 LiCriterion Filter
open scoped BigOperators
namespace RiemannResearch.Analysis.HankelWindow
open ActualZeroOrdinate

def block (b : ℕ → ℝ) (T : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => localMoment b T (i.val + j.val)

def distinct (b : ℕ → ℝ) (T : ℝ) : ℕ :=
  sSup {n : ℕ | (block b T n).det ≠ 0}

private theorem points_inj (rh : RiemannHypothesis) (T : ℝ) :
    Function.Injective (fun z : ↥(cutoff T) => point z.val.im) := by
  intro z w he
  obtain ⟨hz,hp,_⟩ := mem_cutoff.mp z.property
  obtain ⟨hw,hr,_⟩ := mem_cutoff.mp w.property
  apply Subtype.ext
  apply Complex.ext
  · exact (RH_implies_on_line rh hz).trans (RH_implies_on_line rh hw).symm
  · change point z.val.im = point w.val.im at he
    unfold point at he
    rw [div_eq_div_iff (by positivity) (by positivity)] at he
    nlinarith

private def coord (T : ℝ) : Fin (Ndist 0 T) ≃ ↥(cutoff T) :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe]
    exact (Set.ncard_eq_toFinset_card _ (zerosIn_finite 0 T)).symm)).symm

def nodes (T : ℝ) (i : Fin (Ndist 0 T)) := point (coord T i).val.im
def orders (T : ℝ) (i : Fin (Ndist 0 T)) : ℝ := zeroMult (coord T i).val

private def table (T : ℝ) (n : ℕ) : Matrix (Fin (Ndist 0 T)) (Fin n) ℝ :=
  Matrix.of fun i j => nodes T i ^ j.val

theorem factorization (rh : RiemannHypothesis) {T : ℝ} (hT : 0 ≤ T) (n : ℕ) :
    block moment T n =
      (table T n).transpose * Matrix.diagonal (orders T) * table T n := by
  ext i j
  rw [block, Matrix.of_apply, localMoment_eq rh hT,
    ← (coord T).sum_comp (fun z : ↥(cutoff T) =>
      (zeroMult z.val : ℝ) * point z.val.im ^ (i.val + j.val)), Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  simp only [table, Matrix.of_apply, orders, nodes, pow_add]
  ring

theorem determinant (rh : RiemannHypothesis) {T : ℝ} (hT : 0 ≤ T) :
    (block moment T (Ndist 0 T)).det =
      (Matrix.vandermonde (nodes T)).det ^ 2 * ∏ i, orders T i := by
  rw [factorization rh hT, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, Matrix.det_diagonal]
  have he : table T (Ndist 0 T) = Matrix.vandermonde (nodes T) := by
    ext i j
    simp [table, Matrix.vandermonde_apply]
  rw [he]
  ring

theorem top_nonzero (rh : RiemannHypothesis) {T : ℝ} (hT : 0 ≤ T) :
    (block moment T (Ndist 0 T)).det ≠ 0 := by
  rw [determinant rh hT]
  refine mul_ne_zero (pow_ne_zero _ (Matrix.det_vandermonde_ne_zero_iff.mpr ?_))
    (Finset.prod_ne_zero_iff.mpr ?_)
  · exact (points_inj rh T).comp (coord T).injective
  · intro i _
    have h := multiplicity_pos (coord T i).property
    unfold orders
    exact_mod_cast h.ne'

theorem size_le (rh : RiemannHypothesis) {T : ℝ} (hT : 0 ≤ T) {n : ℕ}
    (h : (block moment T n).det ≠ 0) : n ≤ Ndist 0 T := by
  have hi := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
  have hr := Matrix.rank_of_isUnit _ hi
  rw [Fintype.card_fin, factorization rh hT] at hr
  have hb := (Matrix.rank_mul_le_right
    ((table T n).transpose * Matrix.diagonal (orders T)) (table T n)).trans
      (Matrix.rank_le_card_height _)
  rwa [hr, Fintype.card_fin] at hb

theorem distinct_eq (rh : RiemannHypothesis) {T : ℝ} (hT : 0 ≤ T) :
    distinct moment T = Ndist 0 T := by
  have h : IsGreatest {n : ℕ | (block moment T n).det ≠ 0} (Ndist 0 T) :=
    ⟨top_nonzero rh hT, fun _ hn => size_le rh hT hn⟩
  exact h.csSup_eq

theorem mass_eq (rh : RiemannHypothesis) {T : ℝ} (hT : 0 ≤ T) :
    localMoment moment T 0 = (Ncount 0 T : ℝ) := by
  rw [localMoment_eq rh hT]
  simpa only [pow_zero, mul_one] using RealXiPrimeCountBudget.cutoff_multiplicity_sum_real T

def excess (b : ℕ → ℝ) (T : ℝ) := localMoment b T 0 - (distinct b T : ℝ)

theorem excess_eq (rh : RiemannHypothesis) {T : ℝ} (hT : 0 ≤ T) :
    excess moment T = ∑ z ∈ cutoff T, ((zeroMult z : ℝ) - 1) := by
  have hd : (cutoff T).card = Ndist 0 T :=
    (Set.ncard_eq_toFinset_card _ (zerosIn_finite 0 T)).symm
  rw [excess, mass_eq rh hT, distinct_eq rh hT, count_eq_sum, Finset.sum_sub_distrib]
  simp [hd]

theorem excess_mono (rh : RiemannHypothesis) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    excess moment a ≤ excess moment b := by
  rw [excess_eq rh ha, excess_eq rh (ha.trans hab)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro z hz
    obtain ⟨h,p,t⟩ := mem_cutoff.mp hz
    exact mem_cutoff.mpr ⟨h,p,t.trans hab⟩
  · intro z hz _
    exact sub_nonneg.mpr (by exact_mod_cast multiplicity_pos hz)

theorem simple_below (rh : RiemannHypothesis) {T : ℝ} (hT : 0 ≤ T)
    (h : excess moment T < 1) {z : ℂ} (hz : z ∈ cutoff T) : zeroMult z = 1 := by
  rw [excess_eq rh hT] at h
  have he : (zeroMult z : ℝ) - 1 ≤ ∑ w ∈ cutoff T, ((zeroMult w : ℝ) - 1) :=
    Finset.single_le_sum (f := fun w => (zeroMult w : ℝ) - 1)
      (fun w hw => sub_nonneg.mpr (by
        have hp : 1 ≤ zeroMult w := multiplicity_pos hw
        exact_mod_cast hp)) hz
  have ht : (zeroMult z : ℝ) < 2 := by linarith
  have hn : zeroMult z < 2 := by exact_mod_cast ht
  have hp := multiplicity_pos hz
  omega

theorem simple_iff (rh : RiemannHypothesis) :
    (∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1) ↔
      ∀ A : ℝ, ∃ T : ℝ, A ≤ T ∧ 0 ≤ T ∧ excess moment T < 1 := by
  constructor
  · intro h A
    refine ⟨max A 0, le_max_left _ _, le_max_right _ _, ?_⟩
    rw [excess_eq rh (le_max_right _ _), Finset.sum_eq_zero (fun z hz => by
      simp [h z (mem_cutoff.mp hz).1])]
    norm_num
  · intro h
    suffices hcut : ∀ T : ℝ, ∀ z ∈ cutoff T, z.re = 1/2 ∧ zeroMult z = 1 from
      (MontgomeryFormFactor.all_cutoffs_critical_simple_iff_global.mp hcut).2
    intro T z hz
    obtain ⟨t,ht,ht0,he⟩ := h T
    obtain ⟨hm,hp,hu⟩ := mem_cutoff.mp hz
    exact ⟨RH_implies_on_line rh hm,
      simple_below rh ht0 he (mem_cutoff.mpr ⟨hm,hp,hu.trans ht⟩)⟩


/-- One determinant at the total mass certifies the whole closed interval. -/
def saturated (b : ℕ → ℝ) (T : ℝ) : Prop :=
  ∃ n : ℕ, localMoment b T 0 = (n : ℝ) ∧ (block b T n).det ≠ 0

theorem saturated_iff (rh : RiemannHypothesis) {T : ℝ} (hT : 0 ≤ T) :
    saturated moment T ↔ ∀ z ∈ cutoff T, zeroMult z = 1 := by
  constructor
  · rintro ⟨n,hn,hd⟩ z hz
    apply simple_below rh hT _ hz
    have hle : (n : ℝ) ≤ (Ndist 0 T : ℝ) := by exact_mod_cast size_le rh hT hd
    rw [excess, hn, distinct_eq rh hT]
    linarith
  · intro h
    refine ⟨Ndist 0 T, ?_, top_nonzero rh hT⟩
    have he := excess_eq rh hT
    rw [Finset.sum_eq_zero (fun z hz => by simp [h z hz]),
      excess, distinct_eq rh hT] at he
    exact sub_eq_zero.mp he

theorem simple_iff_saturated (rh : RiemannHypothesis) :
    (∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1) ↔
      ∀ A : ℝ, ∃ T : ℝ, A ≤ T ∧ 0 ≤ T ∧ saturated moment T := by
  constructor
  · intro h A
    refine ⟨max A 0, le_max_left _ _, le_max_right _ _,
      (saturated_iff rh (le_max_right _ _)).mpr ?_⟩
    exact fun z hz => h z (mem_cutoff.mp hz).1
  · intro h
    apply (simple_iff rh).mpr
    intro A
    obtain ⟨T,ht,h0,hs⟩ := h A
    refine ⟨T,ht,h0,?_⟩
    have he := (saturated_iff rh h0).mp hs
    rw [excess_eq rh h0, Finset.sum_eq_zero (fun z hz => by simp [he z hz])]
    norm_num

open ActualZeroDiscrepancy

theorem count_exact (rh : RiemannHypothesis) {T : ℝ} (hT : 0 ≤ T) :
    (Ndist 0 T : ℝ) = smoothCount T + discrepancy T - excess moment T := by
  rw [excess, mass_eq rh hT, distinct_eq rh hT, discrepancy]
  ring

theorem contour (rh : RiemannHypothesis) {a b : ℝ} (ha : 1 ≤ a) (hab : a < b)
    (ga : RvM.GoodHeight a) (gb : RvM.GoodHeight b) :
    (distinct moment b : ℝ) - distinct moment a =
      smoothCount b - smoothCount a +
      (1 / Real.pi) * (RvM.halfContour (_root_.logDeriv riemannZeta) a b).im -
      (excess moment b - excess moment a) := by
  have ha' : 0 ≤ a := by linarith
  have hb := ha'.trans hab.le
  rw [distinct_eq rh hb, distinct_eq rh ha', count_exact rh hb, count_exact rh ha',
    ← discrepancy_sub_eq_zeta_halfContour ha hab ga gb]
  ring

theorem global_bound (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 0 ≤ T →
      |(Ndist 0 T : ℝ) - smoothCount T + excess moment T| ≤ C * (1 + Real.log (T + 4)) := by
  obtain ⟨C,hC,h⟩ := exists_abs_discrepancy_le_log
  refine ⟨C,hC,fun T hT => ?_⟩
  rw [count_exact rh hT, show smoothCount T + discrepancy T - excess moment T -
    smoothCount T + excess moment T = discrepancy T by ring]
  exact h T hT

theorem dyadic_bound (rh : RiemannHypothesis) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |(distinct moment (2*T) : ℝ) - distinct moment T -
        T / (2 * Real.pi) * ell1 T + (excess moment (2*T) - excess moment T)|
        ≤ C * Real.log T := by
  obtain ⟨C,U,h⟩ := (RvM.riemannVonMangoldt gammaFacts).main
  refine ⟨C, max 0 U, fun T hT => ?_⟩
  obtain ⟨ht,hu⟩ := max_le_iff.mp hT
  have h2 : T ≤ 2*T := by linarith
  have hn := h T hu
  rw [zetaZeroConfig_N] at hn
  have he : (Ncount 0 (2*T) : ℝ) = (Ncount 0 T : ℝ) + Ncount T (2*T) := by
    exact_mod_cast Ncount_add ht h2
  rw [excess, excess, mass_eq rh (ht.trans h2), mass_eq rh ht, he]
  convert hn using 2
  ring

theorem critical_link (rh : RiemannHypothesis) {c : ℝ} (hc : 1 / 48 < c) :
    CompanionPoisson.cofinal_margin c ↔
      ∀ A : ℝ, ∃ T : ℝ, A ≤ T ∧ 0 ≤ T ∧ excess moment T < 1 :=
  (CompanionPoisson.simple_iff_margin rh hc).symm.trans (simple_iff rh)

/-- info: 'RiemannResearch.Analysis.HankelWindow.distinct_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms distinct_eq

/-- info: 'RiemannResearch.Analysis.HankelWindow.global_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms global_bound

/-- info: 'RiemannResearch.Analysis.HankelWindow.critical_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms critical_link

end RiemannResearch.Analysis.HankelWindow
