import RiemannResearch.Analysis.TiltedJointCriteria
import Lean.Util.CollectAxioms
import RiemannResearch.Analysis.TiltedSilent
import RiemannResearch.Analysis.TiltedConverse
import RiemannResearch.Analysis.TiltedPrimeOrdinate
import RiemannResearch.Analysis.UnifiedPrimeOrdinate
import RiemannResearch.Analysis.OpenAIConductors
import RiemannResearch.Analysis.CriticalLineFamilies
import RiemannResearch.NumberTheory.GRHProgressions.Progression
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.Tactic.NormNum
import RiemannResearch.Analysis.MontgomeryPhysicalGapTransfer
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.ActualZeroCollisionCertificate
import RiemannResearch.Analysis.OrdinateCollisionCertificate
import RiemannResearch.Analysis.PrimeTupleCountLaws
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A closed tilted test with a sharp singleton condition

Source: user-provided argument, joint research notebook, note 12 (30 December 2026).
The two signs share a bandwidth. The singleton condition only requires cofinal
heights at each sufficiently large integer scale. The other tests retain
eventual heights. The rounding obstruction is proved by bounding consecutive
increments. The conclusions about the zeros and primes are conditional.
-/

noncomputable section
open Filter Finset Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.TiltedPrimeOrdinate.Weak
open ActualZeroOrdinate ActualZeroCollisionCertificate OrdinateCollisionCertificate
open UnifiedPrimeOrdinate PrimeTupleCountLaws ArithmeticKPZ AllConductorPrimorial
open RiemannResearch.NumberTheory.GRHProgressions

/-- A closed test at a single height, with the same positive R for both signs. -/
def Pass (D : Finset ℕ) (p : Probe) (b : ℝ) (X : ℕ) (T E : ℝ) : Prop :=
  ∃ R : ℝ, 0 < R ∧
    max (energy (copyOrdinate T) (tilt D X p b T) R)
        (energy (copyOrdinate T) (-(tilt D X p b T)) R) ≤ (Ncount 0 T : ℝ) + E

def Test (D : Finset ℕ) (p : Probe) (C : ℝ) : Prop :=
  ∀ b : ℝ, 0 < b → ∀ᶠ X : ℕ in atTop, ∀ᶠ T : ℝ in atTop, Pass D p b X T C

/-- Only the zero probe, at b = 1, needs this smaller allowance.
The quantifier in T here is frequent, not eventual. -/
def Sharp (c : ℝ) : Prop :=
  ∀ᶠ X : ℕ in atTop, ∃ᶠ T : ℝ in atTop, Pass {1} silent 1 X T (2 + c * Real.log X / X)

/-- The same constant works for all anchored patterns and singleton probes. -/
def Criterion (C c : ℝ) : Prop :=
  Sharp c ∧ (∀ D : Finset ℕ, 1 ∈ D → 0 ∉ D → Test D silent C) ∧
    ∀ p : Probe, Test {1} p C

/-- Tracking n/log n within c < 1 / 2 would force every sufficiently late
upward increment of the integer sequence to be strictly less than one. -/
theorem no_rounding (A : ℕ → ℕ) {c : ℝ} (hc : c < 1 / 2)
    (h : ∀ᶠ n : ℕ in atTop, |(A n : ℝ) - (n : ℝ) / Real.log n| ≤ c) : False := by
  have hd : 0 < 1 - 2 * c := by linarith
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hcast
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((h.and (hlog.eventually (eventually_gt_atTop (1 / (1 - 2 * c))))).and
      (eventually_ge_atTop (1 : ℕ)))
  have hp (n : ℕ) (hn : N ≤ n) : 0 < Real.log (n : ℝ) :=
    lt_trans (div_pos zero_lt_one hd) (hN n hn).1.2
  have hpos (n : ℕ) (hn : N ≤ n) : 0 < (n : ℝ) := by
    exact_mod_cast (show 0 < n from (hN n hn).2)
  have hstep (n : ℕ) (hn : N ≤ n) : A (n + 1) ≤ A n := by
    have hm : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log (hpos n hn) (by simp)
    have hi : ((n + 1 : ℕ) : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) ≤
        (n : ℝ) / Real.log n + 1 / Real.log n := by
      rw [← add_div, ← Nat.cast_one (R := ℝ), ← Nat.cast_add]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (hp n hn) hm
    have hs : 1 / Real.log (n : ℝ) < 1 - 2 * c := by
      rw [div_lt_iff₀ (hp n hn), mul_comm (1 - 2 * c)]
      exact (div_lt_iff₀ hd).mp (hN n hn).1.2
    have hr : (A (n + 1) : ℝ) < (A n : ℝ) + 1 := by
      linarith only [hi, hs, (abs_le.mp (hN n hn).1.1).1,
        (abs_le.mp (hN (n + 1) (Nat.le.step hn)).1.1).2]
    exact Nat.le_of_lt_succ (by exact_mod_cast hr)
  have hbound (n : ℕ) (hn : N ≤ n) : A n ≤ A N := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact (hstep n hn).trans ih
  have hl : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_pow_atTop (1:ℝ) 1 (by norm_num)
  have hz := (hl.comp hcast).const_mul ((A N : ℝ) + c)
  rw [mul_zero] at hz
  obtain ⟨n, hn, hsmall⟩ := ((eventually_ge_atTop N).and
    (hz.eventually (gt_mem_nhds zero_lt_one))).exists
  have ha : (A n : ℝ) ≤ A N := by exact_mod_cast hbound n hn
  have hb : (n : ℝ) / Real.log n ≤ (A N : ℝ) + c := by
    linarith only [ha, (abs_le.mp (hN n hn).1.1).1]
  change ((A N : ℝ) + c) * (Real.log n / n) < 1 at hsmall
  rw [← mul_div_assoc, div_lt_iff₀ (hpos n hn), one_mul] at hsmall
  exact (not_lt_of_ge ((div_le_iff₀ (hp n hn)).mp hb)) hsmall

theorem singleton_series : tupleSingularSeries {1} = 1 := by
  have he (p : Nat.Primes) : 1 - 1 / (p.val : ℝ) ≠ 0 := by
    have hp : (1:ℝ) < p.val := by exact_mod_cast p.property.one_lt
    exact ne_of_gt (sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < (p.val : ℝ))).mpr
      (by linarith)))
  have hdiv (p : Nat.Primes) :
      (1 - 1 / (p.val : ℝ)) / (1 - 1 / (p.val : ℝ)) = 1 := div_self (he p)
  simp only [tupleSingularSeries, image_singleton, card_singleton, Nat.cast_one, pow_one,
    hdiv, tprod_one]

/-- Keep both ordered entries of one tied pair and all diagonal entries.
The exact expansion in `energy_exact` leaves a nonnegative remainder. -/
theorem collision_lower {ι : Type*} [Fintype ι] {y : ι → ℝ} (u : ι → ℝ) (R : ℝ)
    {i j : ι} (hij : i ≠ j) (hy : y i = y j) :
    (Fintype.card ι : ℝ) + 2 + |(∑ k, u k) + u i + u j| ≤
      max (energy y u R) (energy y (-u) R) := by
  classical
  have signed (v : ι → ℝ) :
      (Fintype.card ι : ℝ) + 2 + ((∑ k, v k) + v i + v j) ≤ energy y v R := by
    let r (k : ι) := (Real.exp (v k) - (1 + v k)) +
      ∑ l ∈ (univ : Finset ι).erase k, pair y v R k l
    have hd (k : ι) : 0 ≤ Real.exp (v k) - (1 + v k) := by
      rw [sub_nonneg, add_comm]
      exact Real.add_one_le_exp _
    have hn (k l : ι) : 0 ≤ pair y v R k l :=
      mul_nonneg (sincSquared_nonneg _ _) (Real.exp_pos _).le
    have hr (k : ι) : 0 ≤ r k := add_nonneg (hd k) (sum_nonneg fun l _ => hn k l)
    have hpair (k l : ι) (hne : k ≠ l) : pair y v R k l ≤ r k := by
      apply le_trans _ (le_add_of_nonneg_left (hd k))
      exact single_le_sum (f := fun z => pair y v R k z) (fun z _ => hn k z)
        (mem_erase.mpr ⟨hne.symm, mem_univ l⟩)
    have hrest : pair y v R i j + pair y v R j i ≤ remainder y v R := by
      change _ ≤ ∑ k, r k
      rw [← sum_erase_add _ _ (mem_univ j)]
      exact add_le_add ((hpair i j hij).trans (single_le_sum (f := r) (fun k _ => hr k)
        (mem_erase.mpr ⟨hij, mem_univ i⟩))) (hpair j i hij.symm)
    simp only [pair, hy, sub_self, sincSquared_zero, one_mul] at hrest
    rw [energy_exact]
    linarith only [hrest, Real.add_one_le_exp ((v i + v j) / 2),
      Real.add_one_le_exp ((v j + v i) / 2)]
  by_cases h : 0 ≤ (∑ k, u k) + u i + u j
  · rw [abs_of_nonneg h]
    exact (signed u).trans (le_max_left _ _)
  · rw [abs_of_neg (lt_of_not_ge h)]
    apply le_trans _ (le_max_right _ _)
    have hm := signed (-u)
    simp only [Pi.neg_apply, sum_neg_distrib] at hm
    linarith only [hm]

/-- Uniformity in the copy label avoids any choice of identifications between
the finite index types at different heights. -/
theorem small_marks {X : ℕ} (hx : 1 ≤ X) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ i : Copies T, |tilt {1} X silent 1 T i| < ε := by
  let C := |rate {1} X - 1| + 1
  have hz : Tendsto (fun T : ℝ => C / (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
    simpa only [pow_zero, mul_zero, ← mul_div_assoc, mul_one] using
      (polylog_count 0).const_mul C
  filter_upwards [uniform_signal {1} hx zero_lt_one, hz.eventually (gt_mem_nhds he)]
    with T hsig hT i
  have hr : response silent T i = 1 := by simp [response, test, silent]
  rw [tilt, hr, model, silent_target, singleton_series, add_zero, mul_one, mul_one,
    one_mul, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ Ncount 0 T from Nat.cast_nonneg _)]
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg (Ncount 0 T))) hT
  unfold C
  linarith only [hsig (copyOrdinate T i),
    abs_sub_le (signal {1} X T (copyOrdinate T i)) (rate {1} X) 1]

/-- A collision at every sufficiently large height forces a closed bound
at each fixed scale where the sharp test succeeds cofinally. -/
theorem collision_rate {X : ℕ} (hx : 1 ≤ X) {d : ℝ}
    (hbad : ∀ᶠ T : ℝ in atTop, ¬Function.Injective (copyOrdinate T))
    (h : ∃ᶠ T : ℝ in atTop, Pass {1} silent 1 X T (2 + d)) :
    |rate {1} X - 1| ≤ d := by
  have hz : Tendsto (bulk silent) atTop (𝓝 (target silent)) := by
    rw [silent_target, show bulk silent = fun _ => 0 from funext silent_bulk]
    exact tendsto_const_nhds
  have hl : Tendsto (moment {1} X silent) atTop (𝓝 (rate {1} X)) := by
    simpa only [silent_target, add_zero, mul_one] using moment_limit {1} hx hz
  by_contra! hgt
  let ε := (|rate {1} X - 1| - d) / 3
  have he : 0 < ε := by unfold ε; linarith
  have hgap : d + 2 * ε < |rate {1} X - 1| := by unfold ε; linarith
  obtain ⟨T, ⟨R, _, hR⟩, ht, hn, hu, hm⟩ := (h.and_eventually (hbad.and
    (eventually_count_pos.and ((small_marks hx he).and
      (((hl.sub_const 1).abs).eventually (lt_mem_nhds hgap)))))).exists
  unfold Function.Injective at ht
  push Not at ht
  obtain ⟨i, j, hy, hij⟩ := ht
  have hlow := collision_lower (tilt {1} X silent 1 T) R hij hy
  rw [card_copies, tilt_sum _ _ _ _ hn, model, silent_target, singleton_series,
    add_zero, mul_one, one_mul] at hlow
  have hb := hlow.trans hR
  change d + 2 * ε < |moment {1} X silent T - 1| at hm
  have hi := abs_lt.mp (hu i)
  have hj := abs_lt.mp (hu j)
  rcases lt_abs.mp hm with hp | hp
  · linarith only [hb, hi.1, hj.1, hp,
      le_abs_self (moment {1} X silent T - 1 + tilt {1} X silent 1 T i + tilt {1} X silent 1 T j)]
  · linarith only [hb, hi.2, hj.2, hp,
      neg_le_abs (moment {1} X silent T - 1 + tilt {1} X silent 1 T i + tilt {1} X silent 1 T j)]

/-- The sharp singleton condition alone rules out any repeated ordinate.
Neither a fixed-pattern asymptotic nor a correlation law is used. -/
theorem sharp_critical_simple {c : ℝ} (hc : c < 1 / 2) (h : Sharp c) :
    RiemannHypothesis ∧ Silent.SimpleZeros := by
  have hgood : ∃ᶠ T : ℝ in atTop, Function.Injective (copyOrdinate T) := by
    by_contra hfail
    have hbad : ∀ᶠ T : ℝ in atTop, ¬Function.Injective (copyOrdinate T) :=
      not_frequently.mp hfail
    apply no_rounding (fun X => (actual {1} X).card) hc
    unfold Sharp at h
    filter_upwards [h, eventually_gt_atTop (1 : ℕ)] with X hX hx
    have hrate := collision_rate hx.le hbad hX
    have hx' : (1 : ℝ) < X := by exact_mod_cast hx
    have hl := Real.log_pos hx'
    have hp : (0 : ℝ) < X := by linarith
    have hf : 0 < Real.log X / X := div_pos hl hp
    rw [rate, scale, card_singleton, pow_one] at hrate
    have hid : Real.log X / X * ((actual {1} X).card - (X : ℝ) / Real.log X) =
        Real.log X / X * (actual {1} X).card - 1 := by
      rw [mul_sub]
      field_simp
    rw [← hid, abs_mul, abs_of_pos hf, mul_div_assoc c, mul_comm c] at hrate
    exact le_of_mul_le_mul_left hrate hf
  apply MontgomeryFormFactor.all_cutoffs_critical_simple_iff_global.mp
  intro H ρ hρ
  obtain ⟨T, ht, hT⟩ := (hgood.and_eventually (eventually_ge_atTop H)).exists
  obtain ⟨hz, hp, hH⟩ := mem_cutoff.mp hρ
  exact (copyOrdinate_injective_iff T).mp ht ρ
    (mem_cutoff.mpr ⟨hz, hp, hH.trans hT⟩)

/-- Closed tests control the moment even when there are collisions. -/
theorem moment_le {D : Finset ℕ} {p : Probe} {X : ℕ} {b T C : ℝ}
    (hb : 0 < b) (hn : 0 < Ncount 0 T) (h : Pass D p b X T C) :
    |moment D X p T - model D p| ≤ C / b := by
  obtain ⟨R, _, hr⟩ := h
  obtain ⟨hp, hm⟩ := max_le_iff.mp hr
  rw [energy_exact, card_copies] at hp hm
  simp only [Pi.neg_apply, sum_neg_distrib] at hm
  rw [le_div_iff₀ hb, mul_comm, ← abs_of_pos hb, ← abs_mul, ← tilt_sum _ _ _ _ hn]
  have hp' := remainder_nonneg (copyOrdinate T) (tilt D X p b T) R
  have hm' := remainder_nonneg (copyOrdinate T) (-(tilt D X p b T)) R
  exact abs_le.mpr ⟨by linarith only [hm, hm'], by linarith only [hp, hp']⟩

theorem moment_small {D : Finset ℕ} {p : Probe} {C ε : ℝ} (hC : 2 ≤ C)
    (h : Test D p C) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ᶠ T : ℝ in atTop, |moment D X p T - model D p| < ε := by
  have hb : 0 < (C + 1) / ε := div_pos (by linarith) he
  filter_upwards [h _ hb] with X hX
  filter_upwards [hX, eventually_count_pos] with T hT hn
  refine (moment_le hb hn hT).trans_lt ((div_lt_iff₀ hb).mpr ?_)
  rw [mul_comm, div_mul_cancel₀ _ he.ne']
  linarith

/-- Only the silent probe at D is needed. -/
theorem hl_of_test {D : Finset ℕ} {C : ℝ} (hC : 2 ≤ C)
    (h : Test D silent C) : HardyLittlewood D := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have he' : 0 < ε / 2 := half_pos he
  filter_upwards [moment_small hC h he', eventually_ge_atTop 1] with X hX hx
  obtain ⟨T,hm,hn,hs⟩ := (hX.and
    (eventually_count_pos.and (uniform_signal D hx he'))).exists
  have hq := transfer_error silent hn hs
  rw [silent_bulk, add_zero, mul_one, mul_one] at hq
  rw [model, silent_target, add_zero, mul_one] at hm
  rw [Real.dist_eq]
  have ha := abs_sub_le (rate D X) (moment D X silent T) (tupleSingularSeries D)
  rw [abs_sub_comm (rate D X) (moment D X silent T)] at ha
  linarith

/-- Absorb the unbounded rooted statistic using the singleton series one. -/
theorem gue_of_tests {C : ℝ} (hC : 2 ≤ C) (h : ∀ p : Probe, Test {1} p C) : GUE := by
  intro p
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let δ := tolerance 1 (target p) ε
  have hd : 0 < δ := tolerance_pos zero_lt_one he
  have hl : Tendsto (rate {1}) atTop (𝓝 (tupleSingularSeries {1})) :=
    hl_of_test hC (h silent)
  obtain ⟨X,hX,hx,hr⟩ := ((moment_small hC (h p) hd).and
    ((eventually_ge_atTop 1).and ((Metric.tendsto_nhds.mp hl) δ hd))).exists
  rw [Real.dist_eq] at hr
  filter_upwards [hX, eventually_count_pos, uniform_signal {1} hx hd] with T ht hn hsig
  have hB : 0 ≤ bulk p T :=
    div_nonneg (sum_nonneg fun _ _ => p.positive _) (Nat.cast_nonneg _)
  rw [Real.dist_eq]
  exact absorb (I := target p) zero_lt_one singleton_series.ge he hB hr ht
    (transfer_error p hn hsig)

/-- Strict Tilt implies the closed tests, including C = 2 and c = 0. -/
theorem of_full {C c : ℝ} (hC : 2 ≤ C) (hc : 0 ≤ c)
    (h : ∀ D : Finset ℕ, 1 ∈ D → 0 ∉ D → Bound D) : Criterion C c := by
  have weaken {D : Finset ℕ} (hb : Bound D) (p : Probe) : Test D p C := by
    intro b hpos
    filter_upwards [hb p b hpos] with X hX
    filter_upwards [hX] with T hT
    obtain ⟨R, hr, he⟩ := hT
    exact ⟨R, hr, he.le.trans (add_le_add le_rfl hC)⟩
  have h1 := h {1} (by simp) (by simp)
  refine ⟨?_, fun D hd hz => weaken (h D hd hz) silent, weaken h1⟩
  unfold Sharp
  filter_upwards [h1 silent 1 zero_lt_one, eventually_ge_atTop (1 : ℕ)] with X hX hx
  apply Eventually.frequently
  filter_upwards [hX] with T hT
  obtain ⟨R, hr, he⟩ := hT
  have hl := Real.log_nonneg (show 1 ≤ (X : ℝ) by exact_mod_cast hx)
  exact ⟨R, hr, he.le.trans (add_le_add le_rfl (le_add_of_nonneg_right
    (div_nonneg (mul_nonneg hc hl) (Nat.cast_nonneg _))))⟩

/-- The reduced collection of probes and the cofinal sharp singleton test
are equivalent to full Tilt, for each choice of constants in the range. -/
theorem criterion_iff_full {C c : ℝ} (hC : 2 ≤ C) (hc : 0 ≤ c) (hc' : c < 1 / 2) :
    Criterion C c ↔ ∀ D : Finset ℕ, 1 ∈ D → 0 ∉ D → Bound D := by
  refine ⟨?_, of_full hC hc⟩
  rintro ⟨hsharp, hsil, hprobe⟩
  obtain ⟨rh, hs⟩ := sharp_critical_simple hc' hsharp
  exact pattern_bounds_iff.mpr ⟨rh, hs, gue_of_tests hC hprobe,
    fun D hd hz => hl_of_test hC (hsil D hd hz)⟩

/-- Cyclotomic lines enter only for Dirichlet GRH. GUE denotes the rooted
correlation limits of UnifiedPrimeOrdinate. -/
theorem five_goals_iff {C c : ℝ} (hC : 2 ≤ C) (hc : 0 ≤ c) (hc' : c < 1 / 2) :
    ((∀ (q : ℕ) [NeZero q] (Z : ℂ → ℂ),
        ContinuedZeta (CyclotomicField q ℚ) Z → StripLine Z) ∧ Criterion C c) ↔
    Goldbach.GRH ∧ RiemannHypothesis ∧ Silent.SimpleZeros ∧ GUE ∧
      ∀ D : Finset ℕ, 1 ∈ D → 0 ∉ D → HardyLittlewood D :=
  (and_congr Iff.rfl (criterion_iff_full hC hc hc')).trans
    TiltedPrimeOrdinate.five_goals_iff

/-- Specialization with RH, Dirichlet GRH and rooted GUE already granted. -/
theorem under_background {C c : ℝ} (hC : 2 ≤ C) (hc : 0 ≤ c) (hc' : c < 1 / 2)
    (rh : RiemannHypothesis) (grh : Goldbach.GRH) (hg : GUE) :
    Criterion C c ↔ Silent.SimpleZeros ∧
      ∀ D : Finset ℕ, 1 ∈ D → 0 ∉ D → HardyLittlewood D := by
  have h := five_goals_iff hC hc hc'
  constructor
  · intro ht
    obtain ⟨_, _, hs, _, hl⟩ := h.mp ⟨grh_iff_cyclotomic_lines.mp grh, ht⟩
    exact ⟨hs, hl⟩
  · rintro ⟨hs, hl⟩
    exact (h.mpr ⟨grh, rh, hs, hg, hl⟩).2

/-- Page 4 of *Tilt and Cyclotomic Lines* (30 December 2026), with both
allowances quantified inside the statement. One common C works for all
moment tests. Only the singleton collision test uses the cofinal heights.
The forward direction uses the three tests separately. In the reverse
direction the witnesses can always be chosen to be C = 2 and c = 0. -/
theorem exists_criterion_iff_five_goals :
    ((∀ (q : ℕ) [NeZero q] (Z : ℂ → ℂ),
        ContinuedZeta (CyclotomicField q ℚ) Z → StripLine Z) ∧
      ∃ C c : ℝ, 2 ≤ C ∧ 0 ≤ c ∧ c < 1 / 2 ∧ Criterion C c) ↔
    Goldbach.GRH ∧ RiemannHypothesis ∧ Silent.SimpleZeros ∧ GUE ∧
      ∀ D : Finset ℕ, 1 ∈ D → 0 ∉ D → HardyLittlewood D := by
  constructor
  · rintro ⟨hcyc, C, c, hC, _, hc, hsharp, hsil, hprobes⟩
    obtain ⟨rh, hs⟩ := sharp_critical_simple hc hsharp
    exact ⟨grh_iff_cyclotomic_lines.mpr hcyc, rh, hs, gue_of_tests hC hprobes,
      fun D hd hz => hl_of_test hC (hsil D hd hz)⟩
  · intro h
    obtain ⟨hcyc, hfull⟩ := TiltedPrimeOrdinate.five_goals_iff.mpr h
    exact ⟨hcyc, 2, 0, le_rfl, le_rfl, by norm_num, of_full le_rfl le_rfl hfull⟩

/--
info: 'RiemannResearch.Analysis.TiltedPrimeOrdinate.Weak.sharp_critical_simple' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sharp_critical_simple

/--
info: 'RiemannResearch.Analysis.TiltedPrimeOrdinate.Weak.criterion_iff_full' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms criterion_iff_full

/--
info: 'RiemannResearch.Analysis.TiltedPrimeOrdinate.Weak.five_goals_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms five_goals_iff

/--
info: 'RiemannResearch.Analysis.TiltedPrimeOrdinate.Weak.under_background' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms under_background

/--
info: 'RiemannResearch.Analysis.TiltedPrimeOrdinate.Weak.exists_criterion_iff_five_goals' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_criterion_iff_five_goals

end RiemannResearch.Analysis.TiltedPrimeOrdinate.Weak
