import Lean.Util.CollectAxioms
import RiemannResearch.Analysis.TwinPowerTransfer
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-!
# A linear Cauchy transform of the normalized Mangoldt coefficients

The nodes are 1/m. The height 1/(8n²) resolves two neighboring
integer positions. A telescoping majorant bounds the total leakage
on both sides of the diagonal. No pair products enter the input.
-/

namespace RiemannResearch.Analysis.MellinPrimeResolvent
noncomputable section
open Filter Finset ArithmeticFunction
open scoped Topology ArithmeticFunction

def coeff (m : ℕ) := Λ m / Real.log m

theorem prime_one {m : ℕ} (hp : m.Prime) : coeff m = 1 := by
  have hl := Real.log_pos (show (1 : ℝ) < m by exact_mod_cast hp.one_lt)
  rw [coeff, vonMangoldt_apply_prime hp, div_self hl.ne']

theorem composite_bound {m : ℕ} (hp : ¬m.Prime) :
    0 ≤ coeff m ∧ coeff m ≤ 1 / 2 := by
  by_cases hc : IsPrimePow m
  · obtain ⟨p,k,hp',hk,rfl⟩ := (TwinPowerTransfer.proper_iff m).mp ⟨hc,hp⟩
    have hl := Real.log_pos (show (1 : ℝ) < p by exact_mod_cast hp'.one_lt)
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hk₀ : (0 : ℝ) < k := by linarith
    rw [coeff, vonMangoldt_apply_pow (show k ≠ 0 by omega), vonMangoldt_apply_prime hp',
      Nat.cast_pow, Real.log_pow]
    constructor
    · positivity
    · rw [div_le_iff₀ (by positivity)]
      nlinarith
  · rw [coeff, vonMangoldt_eq_zero_iff.mpr hc, zero_div]
    norm_num

theorem coeff_bounds (m : ℕ) : 0 ≤ coeff m ∧ coeff m ≤ 1 := by
  by_cases hp : m.Prime
  · rw [prime_one hp]
    norm_num
  exact ⟨(composite_bound hp).1,(composite_bound hp).2.trans (by norm_num)⟩

def mass (m : ℕ) : ℝ := if m = 0 then 0 else coeff m + coeff (m + 2)

theorem mass_bounds (m : ℕ) : 0 ≤ mass m ∧ mass m ≤ 2 := by
  unfold mass
  split
  · norm_num
  · constructor <;> linarith [(coeff_bounds m).1,(coeff_bounds m).2,
      (coeff_bounds (m + 2)).1,(coeff_bounds (m + 2)).2]

theorem mass_dichotomy {n : ℕ} (hn : 1 < n) :
    (n.Prime ∧ (n + 2).Prime → mass n = 2) ∧
    (¬(n.Prime ∧ (n + 2).Prime) → mass n ≤ 3 / 2) := by
  rw [mass, if_neg (show n ≠ 0 by omega)]
  constructor
  · rintro ⟨hp,hq⟩
    rw [prime_one hp, prime_one hq]
    norm_num
  · intro ha
    by_cases hp : n.Prime
    · have hq : ¬ (n + 2).Prime := fun h => ha ⟨hp,h⟩
      linarith [(composite_bound hq).2,(coeff_bounds n).2]
    · linarith [(composite_bound hp).2,(coeff_bounds (n + 2)).2]

def term (n m : ℕ) : ℝ :=
  mass m / (64 * ((m : ℝ) - n) ^ 2 + ((m : ℝ) / n) ^ 2)

theorem term_nonneg (n m : ℕ) : 0 ≤ term n m :=
  div_nonneg (mass_bounds m).1 (by positivity)

theorem term_diag {n : ℕ} (hn : 1 < n) : term n n = mass n := by
  have hp : (n : ℝ) ≠ 0 := by positivity
  simp [term, div_self hp]

private def potential (n m : ℕ) : ℝ :=
  if m ≤ n then 1 / (16 * ((n : ℝ) - m + 1))
  else 1 / 8 - 1 / (16 * ((m : ℝ) - n))

private theorem step_bound {c d e : ℝ} (hc : c ≤ 2) (hd : 1 ≤ d) (he : 0 ≤ e) :
    c / (64 * d ^ 2 + e) ≤ 1 / (16 * d) - 1 / (16 * (d + 1)) := by
  have hp : 0 < d := by linarith
  have h : c / (64 * d ^ 2 + e) ≤ 2 / (64 * d ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [he, mul_le_mul_of_nonneg_right hc (sq_nonneg d)]
  refine h.trans ?_
  field_simp
  linarith

private theorem leakage {n : ℕ} (hn : 1 < n) (m : ℕ) :
    term n m ≤ potential n (m + 1) - potential n m + (if m = n then mass n else 0) := by
  rcases lt_trichotomy m n with hl | h | hr
  · rw [if_neg hl.ne, add_zero, potential, potential, if_pos (show m + 1 ≤ n from hl), if_pos hl.le,
      Nat.cast_add, Nat.cast_one, show (n : ℝ) - (m + 1) + 1 = n - (m : ℝ) by ring]
    have hd : 1 ≤ (n : ℝ) - m := by
      rw [le_sub_iff_add_le]
      exact_mod_cast (show 1 + m ≤ n by omega)
    rw [term, ← neg_sub (n : ℝ) m, neg_sq]
    exact step_bound (mass_bounds m).2 hd (sq_nonneg _)
  · subst m
    rw [term_diag hn, if_pos rfl, potential, potential, if_neg (by omega), if_pos le_rfl,
      Nat.cast_add, Nat.cast_one]
    norm_num
  · rw [if_neg hr.ne', add_zero, potential, potential, if_neg (by omega), if_neg hr.not_ge,
      Nat.cast_add, Nat.cast_one, sub_sub_sub_cancel_left,
      show (m : ℝ) + 1 - n = m - (n : ℝ) + 1 by ring]
    have hd : 1 ≤ (m : ℝ) - n := by
      rw [le_sub_iff_add_le]
      exact_mod_cast (show 1 + n ≤ m by omega)
    exact step_bound (mass_bounds m).2 hd (sq_nonneg _)

theorem total_bound {n : ℕ} (hn : 1 < n) (N : ℕ) :
    (∑ m ∈ range N, term n m) ≤ mass n + 1 / 8 := by
  have h := sum_le_sum (s := range N) (fun m _ => leakage hn m)
  rw [sum_add_distrib, sum_range_sub, sum_ite_eq'] at h
  have ha : 0 ≤ potential n 0 := by
    rw [potential, if_pos (Nat.zero_le _), Nat.cast_zero, sub_zero]
    positivity
  have hb : potential n N ≤ 1 / 8 := by
    unfold potential
    split
    next hN =>
      have hj : (N : ℝ) ≤ n := by exact_mod_cast hN
      apply one_div_le_one_div_of_le (by norm_num)
      linarith
    next hN =>
      have hj : (n : ℝ) < N := by exact_mod_cast lt_of_not_ge hN
      exact sub_le_self _ (by have := sub_pos.mpr hj; positivity)
  split at h <;> linarith only [h,ha,hb,(mass_bounds n).1]

def reading (n : ℕ) := ∑' m, term n m

theorem term_summable {n : ℕ} (hn : 1 < n) : Summable (term n) :=
  summable_of_sum_range_le (term_nonneg n) (total_bound hn)

theorem reading_bounds {n : ℕ} (hn : 1 < n) :
    mass n ≤ reading n ∧ reading n ≤ mass n + 1 / 8 := by
  constructor
  · rw [← term_diag hn]
    exact (term_summable hn).le_tsum n (fun i _ => term_nonneg n i)
  · exact le_of_tendsto (term_summable hn).hasSum.tendsto_sum_nat
      (Eventually.of_forall (total_bound hn))

theorem reading_iff {n : ℕ} (hn : 1 < n) :
    7 / 4 < reading n ↔ n.Prime ∧ (n + 2).Prime := by
  obtain ⟨ha,hb⟩ := reading_bounds hn
  constructor
  · intro h
    by_contra hp
    linarith only [h,hb,(mass_dichotomy hn).2 hp]
  · intro hp
    linarith only [ha,(mass_dichotomy hn).1 hp]


/-- The discrete measure has an atom of mass mass(m)/m² at 1/m.
The term with m = 0 vanishes. -/
def cauchyTerm (z : ℂ) (m : ℕ) : ℂ :=
  ((mass m / (m : ℝ) ^ 2 : ℝ) : ℂ) / (((1 / (m : ℝ) : ℝ) : ℂ) - z)

def probe (n : ℕ) : ℂ := ((1 / (n : ℝ) : ℝ) : ℂ) +
  ((1 / (8 * (n : ℝ) ^ 2) : ℝ) : ℂ) * Complex.I

theorem imaginary_term {n : ℕ} (hn : 1 < n) (m : ℕ) :
    (cauchyTerm (probe n) m).im / 8 = term n m := by
  by_cases hm : m = 0
  · subst m
    simp [cauchyTerm, term, mass]
  have hm' : (0 : ℝ) < m := by positivity
  have hn' : (0 : ℝ) < n := by positivity
  simp only [cauchyTerm, probe, Complex.div_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.normSq_apply, zero_mul, mul_zero,
    mul_one, add_zero, zero_add, zero_sub, sub_zero, term]
  field_simp
  ring

theorem imaginary_limit {n : ℕ} (hn : 1 < n) :
    Tendsto (fun N => (∑ m ∈ range N, cauchyTerm (probe n) m).im / 8)
      atTop (𝓝 (reading n)) := by
  refine (term_summable hn).hasSum.tendsto_sum_nat.congr ?_
  intro N
  rw [Complex.im_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun m _ => (imaginary_term hn m).symm

end
end RiemannResearch.Analysis.MellinPrimeResolvent

run_cmd do
  for decl in [``RiemannResearch.Analysis.MellinPrimeResolvent.prime_one,
      ``RiemannResearch.Analysis.MellinPrimeResolvent.composite_bound,
      ``RiemannResearch.Analysis.MellinPrimeResolvent.coeff_bounds,
      ``RiemannResearch.Analysis.MellinPrimeResolvent.mass_bounds,
      ``RiemannResearch.Analysis.MellinPrimeResolvent.mass_dichotomy,
      ``RiemannResearch.Analysis.MellinPrimeResolvent.term_nonneg,
      ``RiemannResearch.Analysis.MellinPrimeResolvent.term_diag,
      ``RiemannResearch.Analysis.MellinPrimeResolvent.total_bound,
      ``RiemannResearch.Analysis.MellinPrimeResolvent.term_summable,
      ``RiemannResearch.Analysis.MellinPrimeResolvent.reading_bounds,
      ``RiemannResearch.Analysis.MellinPrimeResolvent.reading_iff,
      ``RiemannResearch.Analysis.MellinPrimeResolvent.imaginary_term,
      ``RiemannResearch.Analysis.MellinPrimeResolvent.imaginary_limit] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {axiomName}"
