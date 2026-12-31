import Lean.Util.CollectAxioms
import RiemannResearch.Analysis.SilentPrimeTrace
import RiemannResearch.Analysis.SilentFirstTrace
import RiemannResearch.Analysis.SilentLowerPassage
import RiemannResearch.Analysis.TiltedSilentSeparation
import RiemannResearch.Analysis.TiltedSilent
import RiemannResearch.Analysis.TiltedPrimeOrdinate
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.TwinJointNeighbours
import RiemannResearch.Analysis.TwinDeltaVariation
import RiemannResearch.Analysis.ActualRationalFMZLimits
import RiemannResearch.Analysis.FMZFixedRationalSynthesis
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Mellin products on occupied sites and the composite contribution

Source: the user's question about strict first crossings and the primes
2 and 3. For every fixed block, every nonconstant product of its occupied
ratios has zero height-normalized response at the actual zeta ordinates,
even with arbitrary powers of 2 and 3. A different family of multipliers
detects the loss from composite companions. The strict cofinal inequality
for the remaining mass is open.
-/

noncomputable section
open Filter Finset ArithmeticFunction
open scoped Topology ArithmeticFunction
namespace RiemannResearch.Analysis.SilentPrimeTrace
open ActualZeroOrdinate CalibratedTwins TiltedPrimeOrdinate

/-- Each used ratio is taken in one of its two orientations,
and can subsequently be raised to any positive power. -/
def Oriented (X n a b : ℕ) : Prop :=
  n ∈ sites X ∧ (n.Prime ∨ (n+2).Prime) ∧
    ((a = n ∧ b = n+2) ∨ (a = n+2 ∧ b = n))

theorem Oriented.swap {X n a b : ℕ} (h : Oriented X n a b) : Oriented X n b a :=
  ⟨h.1,h.2.1,h.2.2.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)⟩

theorem Oriented.data {X n a b : ℕ} (h : Oriented X n a b) :
    X < a ∧ a ≤ 2 * X + 1 ∧ (a % 6 = 1 ∨ a % 6 = 5) ∧
      (a.Prime ∨ b.Prime) := by
  obtain ⟨hl,hu,hr⟩ := sites_mem h.1
  rcases h.2.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨by omega,by omega,by omega,h.2.1⟩
  · exact ⟨by omega,by omega,by omega,h.2.1.symm⟩

theorem Oriented.ne {X n m a b c d : ℕ}
    (h : Oriented X n a b) (g : Oriented X m c d)
    (he : n = m → a = c) : a ≠ d := by
  obtain ⟨_,_,hr⟩ := sites_mem h.1
  obtain ⟨_,_,hs⟩ := sites_mem g.1
  have hx := h.2.2
  have hy := g.2.2
  omega

private theorem coprime_large {X a b : ℕ} (ha : X < a) (hb : X < b)
    (hu : b ≤ 2 * X + 1) (hp : a.Prime) (hne : a ≠ b) : a.Coprime b := by
  rw [hp.coprime_iff_not_dvd]
  intro hd
  exact hne (Nat.eq_of_dvd_of_lt_two_mul (by omega) hd (by omega)).symm

private theorem coprime23 {a : ℕ} (ha : a % 6 = 1 ∨ a % 6 = 5) (u v : ℕ) :
    a.Coprime (2^u * 3^v) := by
  have h₂ := Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬ 2 ∣ a by omega)
  have h₃ := Nat.prime_three.coprime_iff_not_dvd.mpr (show ¬ 3 ∣ a by omega)
  exact (h₂.symm.pow_right u).mul_right (h₃.symm.pow_right v)

/-- Products of occupied ratios with any nonnegative powers of two and three
in the numerator or denominator. Empty support is deliberately excluded. -/
def side (s : Finset ℕ) (a e : ℕ → ℕ) (u v : ℕ) : ℕ :=
  (2^u * 3^v) * ∏ n ∈ s, a n ^ e n

private theorem side_pos {X : ℕ} {s : Finset ℕ} {a b : ℕ → ℕ}
    (h : ∀ n ∈ s, Oriented X n (a n) (b n)) (e : ℕ → ℕ) (u v : ℕ) :
    0 < side s a e u v := by
  unfold side
  apply Nat.mul_pos (by positivity)
  exact prod_pos fun n hn => pow_pos (lt_of_le_of_lt (Nat.zero_le _) (h n hn).data.1) _

theorem side_not_dvd {X : ℕ} (hx : 6 ≤ X) {s : Finset ℕ} (hs : s.Nonempty)
    {a b e : ℕ → ℕ} (h : ∀ n ∈ s, Oriented X n (a n) (b n))
    (he : ∀ n ∈ s, 0 < e n) (u v r t : ℕ) :
    ¬ side s a e u v ∣ side s b e r t := by
  have hne (n : ℕ) (hn : n ∈ s) (m : ℕ) (hm : m ∈ s) : a n ≠ b m :=
    (h n hn).ne (h m hm) (fun hh => congrArg a hh)
  have hcop : ∃ n ∈ s, (a n).Coprime (side s b e r t) := by
    by_cases hp : ∃ n ∈ s, (a n).Prime
    · obtain ⟨n,hn,hp⟩ := hp
      refine ⟨n, hn, (coprime23 (h n hn).data.2.2.1 r t).mul_right ?_⟩
      apply Nat.coprime_prod_right_iff.mpr
      intro m hm
      obtain ⟨hl,hu,_⟩ := (h m hm).swap.data
      exact (coprime_large (h n hn).data.1 hl hu hp (hne n hn m hm)).pow_right _
    · obtain ⟨n,hn⟩ := hs
      refine ⟨n,hn,(coprime23 (h n hn).data.2.2.1 r t).mul_right ?_⟩
      apply Nat.coprime_prod_right_iff.mpr
      intro m hm
      have hb := (h m hm).data.2.2.2.resolve_left (fun h' => hp ⟨m,hm,h'⟩)
      obtain ⟨hl,hu,_⟩ := (h n hn).data
      exact (coprime_large (h m hm).swap.data.1 hl hu hb (hne n hn m hm).symm).symm.pow_right _
  obtain ⟨n,hn,hc⟩ := hcop
  have hd : a n ∣ side s a e u v := by
    unfold side
    apply dvd_mul_of_dvd_right
    exact dvd_trans (dvd_pow_self _ (he n hn).ne') (dvd_prod_of_mem (fun i => a i ^ e i) hn)
  intro hh
  have h1 := hc.eq_one_of_dvd (hd.trans hh)
  have := (h n hn).data.1
  omega

/-- No integral resonance in either direction, even with arbitrary
powers of the two anchor primes. The sum counts actual occurrences. -/
theorem occupied_word_limit {X : ℕ} (hx : 6 ≤ X) {s : Finset ℕ} (hs : s.Nonempty)
    {a b e : ℕ → ℕ} (h : ∀ n ∈ s, Oriented X n (a n) (b n))
    (he : ∀ n ∈ s, 0 < e n) (u v r t : ℕ) :
    Tendsto (fun T : ℝ => ordinateSum T
      (Real.log ((side s a e u v : ℝ) / side s b e r t)) / (T : ℂ)) atTop (𝓝 0) := by
  have g (n : ℕ) (hn : n ∈ s) := (h n hn).swap
  have ha := side_pos h e u v
  have hb := side_pos g e r t
  have hd := side_not_dvd hx hs h he u v r t
  have hf := side_not_dvd hx hs g he r t u v
  rcases lt_trichotomy (side s b e r t) (side s a e u v) with hl | hl | hl
  · have hm := tendsto_rational_ordinate_div_vonMangoldt hb hl
    rwa [if_neg hf, Complex.ofReal_zero, neg_zero] at hm
  · exact (hd (dvd_of_eq hl.symm)).elim
  · have hm := tendsto_rational_ordinate_div_vonMangoldt ha hl
    rw [if_neg hd, Complex.ofReal_zero, neg_zero] at hm
    have ha' : (side s a e u v : ℝ) ≠ 0 := by positivity
    have hb' : (side s b e r t : ℝ) ≠ 0 := by positivity
    have hl' : Real.log ((side s a e u v : ℝ) / side s b e r t) =
        - Real.log ((side s b e r t : ℝ) / side s a e u v) := by
      rw [Real.log_div ha' hb', Real.log_div hb' ha']
      ring
    simpa [hl', ordinateSum_neg] using hm.star

/-- On a prime start, only one integer multiplier in the block can
turn the fundamental ratio into an integer. -/
theorem unique_multiplier {X n q : ℕ} (hn : n ∈ sites X)
    (hp : n.Prime) (hq : q ∈ Ioc X (2 * X + 1)) :
    n + 2 ∣ q * n ↔ q = n + 2 := by
  obtain ⟨hl,hu,hr⟩ := sites_mem hn
  obtain ⟨hql,hqu⟩ := mem_Ioc.mp hq
  have hc := coprime_large (X := X) hl (show X < n + 2 by omega) (by omega) hp (by omega)
  constructor
  · intro he
    have hd := hc.symm.dvd_of_dvd_mul_right he
    exact Nat.eq_of_dvd_of_lt_two_mul (by omega) hd (by omega)
  · rintro rfl
    exact Nat.dvd_mul_right _ _

def response (n q : ℕ) (T : ℝ) : ℝ :=
  -(2 * Real.pi * Real.sqrt n / Real.log n) *
    ((ordinateSum T (Real.log (((q*n : ℕ) : ℝ) / (↑(n+2 : ℕ) : ℝ))) / (T : ℂ)).re)

theorem response_limit {X n q : ℕ} (hx : 6 ≤ X) (hn : n ∈ sites X)
    (hp : n.Prime) (hq : q ∈ Ioc X (2 * X + 1)) :
    Tendsto (response n q) atTop (𝓝 (if q = n+2 then 1 else 0)) := by
  have hl := (sites_mem hn).1
  have hq' := (mem_Ioc.mp hq).1
  have hlt : n + 2 < q * n := by nlinarith
  have hm := tendsto_rational_ordinate_div_vonMangoldt (by omega) hlt
  have h := ((Complex.continuous_re.tendsto _).comp hm).const_mul
    (-(2 * Real.pi * Real.sqrt n / Real.log n))
  simp only [Function.comp_def, Complex.neg_re, Complex.ofReal_re] at h
  unfold response
  by_cases he : q = n+2
  · have hdiv := (unique_multiplier hn hp hq).mpr he
    rw [if_pos hdiv, he, Nat.mul_div_cancel_left _ (by omega), vonMangoldt_apply_prime hp] at h
    have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hlog := Real.log_pos hn'
    have hn0 : (0 : ℝ) < n := by linarith
    have hs := Real.sqrt_pos.mpr hn0
    have hm' : (↑((n+2)*n : ℕ) : ℝ) / (↑(n+2 : ℕ) : ℝ) = n := by
      push_cast
      field_simp
    rw [hm'] at h
    rw [if_pos he, he, hm']
    have hu : -(2 * Real.pi * Real.sqrt n / Real.log n) *
        -(Real.log n / (2 * Real.pi * Real.sqrt n)) = 1 := by field_simp
    rwa [hu] at h
  · rw [if_neg ((unique_multiplier hn hp hq).not.mpr he), neg_zero, mul_zero] at h
    rw [if_neg he]
    exact h

/-- Test all composite multipliers in a common interval. Neither the
outer nor inner index set involves a simultaneous primality test. -/
def compositeBand (X : ℕ) := (Ioc X (2 * X + 1)).filter fun q => ¬ q.Prime

def residualCount (X : ℕ) (T : ℝ) : ℝ :=
  ∑ n ∈ (sites X).filter Nat.Prime, (1 - ∑ q ∈ compositeBand X, response n q T)

theorem residualCount_limit {X : ℕ} (hx : 6 ≤ X) :
    Tendsto (residualCount X) atTop (𝓝 (TwinDelta.delta X : ℝ)) := by
  have hh : ((sites X).filter Nat.Prime).filter (fun n => (n+2).Prime) =
      TwinJointGram.twinSites X := by
    ext n
    constructor
    · intro h
      obtain ⟨ha,hb⟩ := mem_filter.mp h
      obtain ⟨hc,hd⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨(mem_filter.mp hc).1,hd,hb⟩
    · intro h
      obtain ⟨_,_,ho,ht⟩ := TwinJointGram.twin_site_data hx h
      obtain ⟨ha,hb,hc⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨ha,by omega⟩,hb⟩,hc⟩
  change Tendsto _ _ (𝓝 ((TwinJointGram.twinSites X).card : ℝ))
  rw [← hh, ← sum_boole]
  unfold residualCount
  refine tendsto_finsetSum _ fun n hn => ?_
  obtain ⟨hn,hp⟩ := mem_filter.mp hn
  obtain ⟨hl,hu,hr⟩ := sites_mem hn
  have h := (tendsto_finsetSum (compositeBand X) fun q hq =>
    response_limit hx hn hp (mem_filter.mp hq).1).const_sub (1:ℝ)
  have he : n + 2 ∈ compositeBand X ↔ ¬ (n+2).Prime := by
    have hmem : n + 2 ∈ Ioc X (2 * X + 1) := mem_Ioc.mpr ⟨by omega,by omega⟩
    simp only [compositeBand, mem_filter, hmem, true_and]
  rw [sum_ite_eq'] at h
  by_cases hp' : (n+2).Prime <;> simpa [he,hp'] using h

/-- The margin may depend on the block, but must precede the height
limit. In particular a sequence converging to equality is insufficient. -/
theorem early_iff_residual :
    (∃ᶠ k : ℕ in atTop, ∃ X, Silent.FirstTrace k X ∧
      Silent.S / 2 < Real.log X ^ 2 / X * (k : ℝ)) ↔
    ∃ᶠ X : ℕ in atTop, ∃ c : ℝ, Silent.S / 2 < c ∧
      ∀ᶠ T : ℝ in atTop, c < Real.log X ^ 2 / X * residualCount X T := by
  rw [Silent.early_iff_rate]
  apply frequently_congr
  filter_upwards [eventually_ge_atTop 6] with X hx
  have hl : Tendsto (fun T : ℝ => Real.log X ^ 2 / X * residualCount X T)
      atTop (𝓝 (rate twin X)) := by
    rw [twin_rate]
    exact (residualCount_limit hx).const_mul _
  constructor
  · intro h
    obtain ⟨c,hc,hc'⟩ := exists_between h
    exact ⟨c,hc,(tendsto_order.mp hl).1 _ hc'⟩
  · rintro ⟨c,hc,h⟩
    exact hc.trans_le (ge_of_tendsto hl (h.mono fun _ hT => hT.le))

theorem twins_of_residual
    (h : ∃ᶠ X : ℕ in atTop, ∃ c : ℝ, Silent.S / 2 < c ∧
      ∀ᶠ T : ℝ in atTop, c < Real.log X ^ 2 / X * residualCount X T) :
    CalibratedTwins.Twins :=
  Silent.twins_of_lower (Silent.lower_of_early_trace (early_iff_residual.mpr h))

end RiemannResearch.Analysis.SilentPrimeTrace

run_cmd do
  for decl in [``RiemannResearch.Analysis.SilentPrimeTrace.occupied_word_limit,
      ``RiemannResearch.Analysis.SilentPrimeTrace.unique_multiplier,
      ``RiemannResearch.Analysis.SilentPrimeTrace.response_limit,
      ``RiemannResearch.Analysis.SilentPrimeTrace.residualCount_limit,
      ``RiemannResearch.Analysis.SilentPrimeTrace.early_iff_residual,
      ``RiemannResearch.Analysis.SilentPrimeTrace.twins_of_residual] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {axiomName}"
