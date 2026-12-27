import RiemannResearch.Analysis.DirichletContourReadout
import RiemannResearch.Analysis.TernaryTwinCriterion
import RiemannResearch.Analysis.TernaryPairReadout
import RiemannResearch.Analysis.TernarySignedEnergy
import RiemannResearch.Analysis.ParetoCharacterTrace
import RiemannResearch.Analysis.TwinJointGram
import Mathlib.Algebra.IsPrimePow
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-!
# A signed ternary test using the actual Dirichlet residues with contour correction

Source: TP-06 signed energy question. The left edge is part of the reading.
This is a site-polarized test, distinct from one fixed smooth test of the zeros.
-/
noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.DirichletTernaryTest
open RiemannResearch.NumberTheory.GRHProgressions.Goldbach
open ParetoCharacterTrace TernarySignedEnergy TernaryPairReadout TernaryTwinCriterion
open TwinJointGram DirichletContourReadout
variable {h : ℕ} [NeZero h]

def boxes (grh : GRH) (χ : Char h) := (all_sites grh χ).choose

def limitSite (grh : GRH) (χ : Char h) (n : ℕ) : ℂ :=
  limUnder atTop (site χ (boxes grh χ) n)

theorem limit_eq (grh : GRH) (χ : Char h) {n : ℕ} (hn : 3 ≤ n) :
    limitSite grh χ n = χ n * (ArithmeticFunction.vonMangoldt n : ℂ) :=
  ((all_sites grh χ).choose_spec n hn).limUnder_eq

def powerFree (n : ℕ) := ¬ ∃ a k : ℕ, 2 ≤ k ∧ a^k = n

lemma keep_prime {n : ℕ} (hp : n.Prime) : powerFree n := by
  rintro ⟨a, k, hk, he⟩
  have hd : a ∣ n := he ▸ dvd_pow_self a (by omega : k ≠ 0)
  rcases (Nat.dvd_prime hp).mp hd with h | h
  · rw [h, one_pow] at he
    exact hp.ne_one he.symm
  · rw [h] at he
    have hl : n^1 < n^k := pow_lt_pow_right₀ hp.one_lt (by omega)
    rw [he, pow_one] at hl
    exact (lt_irrefl _) hl

lemma keep_composite {n : ℕ} (hn : powerFree n) (hp : ¬ n.Prime) : ¬ IsPrimePow n := by
  intro h
  obtain ⟨p,k,hp',hk,he⟩ := (isPrimePow_nat_iff _).mp h
  by_cases hk' : k = 1
  · rw [hk', pow_one] at he
    exact hp (he ▸ hp')
  · exact hn ⟨p,k,by omega,he⟩

open scoped Classical in
def clean (grh : GRH) (n : ℕ) (χ : Char h) : ℂ :=
  if powerFree n then limitSite grh χ n / (Real.log n : ℂ) else 0

theorem clean_eq (grh : GRH) {n : ℕ} (hn : 3 ≤ n) :
    clean (h := h) grh n = atom (n : ZMod h) (mask 0 n) := by
  funext χ
  unfold clean
  rw [limit_eq grh χ hn]
  by_cases hp : n.Prime
  · have hl : (Real.log n : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
    rw [if_pos (keep_prime hp), ArithmeticFunction.vonMangoldt_apply_prime hp,
      mul_div_cancel_right₀ _ hl]
    simp [atom, mask, hp]
  · split
    · next hv =>
      rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (keep_composite hv hp)]
      simp [atom, mask, hp]
    · simp [atom, mask, hp]

theorem exact_total (grh : GRH) {X : ℕ} (hx : 3 ≤ X) (hh : h ≤ X)
    {a r : ZMod h} (ha : IsUnit a) (hb : IsUnit (a + r))
    (hc : IsUnit (a + r + r)) (hr : r ≠ 0) (h3 : r + r + r = 0) :
    total X a r (clean grh) = entry X (mask 0) (mask 2) := by
  apply total_eq hx hh ha hb hc hr h3
  intro n hn _
  rw [clean_eq grh (by omega : 3 ≤ n)]

theorem signed_nonneg (grh : GRH) {X : ℕ} (hx : 3 ≤ X) (hh : h ≤ X)
    {a r : ZMod h} (ha : IsUnit a) (hb : IsUnit (a + r))
    (hc : IsUnit (a + r + r)) (hr : r ≠ 0) (h3 : r + r + r = 0) :
    0 ≤ total X a r (clean grh) := by
  rw [exact_total grh hx hh ha hb hc hr h3, entry]
  apply Finset.sum_nonneg
  intro n _
  unfold mask
  split <;> split <;> norm_num

theorem strict_iff (grh : GRH) {X : ℕ} (hx : 3 ≤ X) (hh : h ≤ X)
    {a r : ZMod h} (ha : IsUnit a) (hb : IsUnit (a + r))
    (hc : IsUnit (a + r + r)) (hr : r ≠ 0) (h3 : r + r + r = 0) :
    0 < total X a r (clean grh) ↔
      ∃ n ∈ Finset.Ioc X (2 * X), n.Prime ∧ (n + 2).Prime := by
  rw [exact_total grh hx hh ha hb hc hr h3, prime_entry_iff]

theorem cofinal (grh : GRH) {a r : ZMod h}
    (ha : IsUnit a) (hb : IsUnit (a + r)) (hc : IsUnit (a + r + r))
    (hr : r ≠ 0) (h3 : r + r + r = 0)
    (strict : ∀ N : ℕ, ∃ X ≥ N, 0 < total X a r (clean grh)) :
    ∀ N : ℕ, ∃ p > N, p.Prime ∧ (p + 2).Prime := by
  intro N
  obtain ⟨X, hx, he⟩ := strict (max N (max h 3))
  obtain ⟨p, hp, hp1, hp2⟩ :=
    (strict_iff grh (by omega : 3 ≤ X) (by omega : h ≤ X) ha hb hc hr h3).mp he
  exact ⟨p, lt_of_le_of_lt (by omega : N ≤ X) (Finset.mem_Ioc.mp hp).1, hp1, hp2⟩

/-- A fixed modulus and triple suffice for the contour-corrected test. -/
theorem level72 (grh : GRH) {X : ℕ} (hx : 72 ≤ X) :
    total X (1 : ZMod 72) 24 (clean grh) = entry X (mask 0) (mask 2) := by
  have h25 : IsUnit (1 + 24 : ZMod 72) := by
    rw [show (1 + 24 : ZMod 72) = ((25 : ℕ) : ZMod 72) by decide,
      ZMod.isUnit_iff_coprime]
    decide
  have h49 : IsUnit (1 + 24 + 24 : ZMod 72) := by
    rw [show (1 + 24 + 24 : ZMod 72) = ((49 : ℕ) : ZMod 72) by decide,
      ZMod.isUnit_iff_coprime]
    decide
  exact exact_total grh (by omega) hx isUnit_one h25 h49 (by decide) (by decide)

open scoped Classical in
def finiteSite (grh : GRH) (j n : ℕ) (χ : Char h) : ℂ :=
  if powerFree n then site χ (boxes grh χ) n j / (Real.log n : ℂ) else 0

theorem finiteSite_limit (grh : GRH) {n : ℕ} (hn : 3 ≤ n) :
    Tendsto (fun j => finiteSite (h := h) grh j n) atTop (𝓝 (clean grh n)) := by
  apply tendsto_pi_nhds.mpr
  intro χ
  by_cases hp : powerFree n
  · simp only [finiteSite, clean, if_pos hp, limit_eq grh χ hn]
    exact ((all_sites grh χ).choose_spec n hn).div_const _
  · simp only [finiteSite, clean, if_neg hp]
    exact tendsto_const_nhds

theorem continuous_amp (a r : ZMod h) : Continuous (amp a r) := by
  unfold amp ParetoJointPhase.projected sector
  fun_prop

theorem continuous_pair (ξ : ℂ) :
    Continuous (fun z : ℂ × ℂ => paired ξ z.1 z.2) := by
  simp only [paired_eq]
  fun_prop

private theorem finite_sum_limit {V : Type} [TopologicalSpace V]
    {X : ℕ} (hx : 3 ≤ X) (A : V → ℂ) (B : ℂ → ℂ → ℝ)
    (ha : Continuous A) (hb : Continuous (fun z : ℂ × ℂ => B z.1 z.2))
    (F : ℕ → ℕ → V) (G : ℕ → V)
    (ht : ∀ n ≥ 3, Tendsto (fun j => F j n) atTop (𝓝 (G n))) :
    Tendsto (fun j => ∑ n ∈ candidates X, B (A (F j n)) (A (F j (n+2)))) atTop
      (𝓝 (∑ n ∈ candidates X, B (A (G n)) (A (G (n+2))))) := by
  apply tendsto_finsetSum
  intro n hn
  have hn' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
  have hu := (ha.tendsto (G n)).comp (ht n (by omega))
  have hv := (ha.tendsto (G (n+2))).comp (ht (n+2) (by omega))
  exact (hb.tendsto (A (G n), A (G (n+2)))).comp (hu.prodMk_nhds hv)

theorem finite_at_level (grh : GRH) {X : ℕ} (hx : 3 ≤ X) (a r : ZMod h) :
    Tendsto (fun j => total X a r (finiteSite grh j)) atTop
      (𝓝 (total X a r (clean grh))) :=
  finite_sum_limit hx (amp a r) (paired (ζ a)) (continuous_amp a r) (continuous_pair (ζ a))
    (finiteSite grh) (clean grh) (fun _ hn => finiteSite_limit grh hn)

theorem finite_limit (grh : GRH) {X : ℕ} (hx : 72 ≤ X) :
    Tendsto (fun j => total X (1 : ZMod 72) 24 (finiteSite grh j)) atTop
      (𝓝 (entry X (mask 0) (mask 2))) := by
  rw [← level72 grh hx]
  exact finite_at_level grh (by omega) _ _

theorem half_test (grh : GRH) {X : ℕ} (hx : 72 ≤ X) :
    ∀ᶠ j : ℕ in atTop, 1/2 < total X (1 : ZMod 72) 24 (finiteSite grh j) ↔
      ∃ n ∈ Finset.Ioc X (2 * X), n.Prime ∧ (n + 2).Prime := by
  have ht := finite_limit grh hx
  by_cases hp : ∃ n ∈ Finset.Ioc X (2 * X), n.Prime ∧ (n + 2).Prime
  · obtain ⟨p, hm, h1, h2⟩ := hp
    have hle : 1 ≤ entry X (mask 0) (mask 2) := by
      rw [entry]
      have he : (1:ℝ) = mask 0 p * mask 2 p := by simp [mask, h1, h2]
      rw [he]
      exact Finset.single_le_sum (f := fun n => mask 0 n * mask 2 n)
        (fun n _ => by unfold mask; split <;> split <;> norm_num) hm
    filter_upwards [ht.eventually (Ioi_mem_nhds (by linarith :
      (1:ℝ)/2 < entry X (mask 0) (mask 2)))] with j hj
    exact iff_of_true hj ⟨p, hm, h1, h2⟩
  · have hle := not_lt.mp (mt (prime_entry_iff X).mp hp)
    filter_upwards [ht.eventually (Iio_mem_nhds (by linarith :
      entry X (mask 0) (mask 2) < (1:ℝ)/2))] with j hj
    exact iff_of_false (not_lt.mpr (le_of_lt hj)) hp

/--
info: 'RiemannResearch.Analysis.DirichletTernaryTest.level72' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms level72

/--
info: 'RiemannResearch.Analysis.DirichletTernaryTest.half_test' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms half_test

end RiemannResearch.Analysis.DirichletTernaryTest
