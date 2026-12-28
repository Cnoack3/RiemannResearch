import RiemannResearch.Analysis.TwinDivisorSurvivors
import RiemannResearch.Analysis.TwinDivisorTerminalBound
import RiemannResearch.Analysis.SignedFourLimits
import RiemannResearch.Analysis.TwinDivisorSurplus
import RiemannResearch.Analysis.TwinDivisorCutoff
import RiemannResearch.Analysis.TwinDivisorProgressions
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.LogarithmicPrimePairSieve
import RiemannResearch.Analysis.TwinMobiusScreen
import RiemannResearch.Analysis.DirichletContourReadout
import RiemannResearch.Analysis.SignedJumpRigidity
import RiemannResearch.Analysis.DirichletBlockGram
import RiemannResearch.Analysis.ParetoCharacterTrace
import RiemannResearch.NumberTheory.GRHProgressions.Progression
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms

/-!
# Signed contour jumps on the proper-divisor screen

Source: user's single-pair question and the signed window in Mixed paper-4553.
Use the actual signed left integral, principal term and zero multiplicities
in DirichletContourReadout.site. Finite heights are simultaneous for a fixed
block. No interchange between the height and block limits is needed.
-/

noncomputable section
open Filter Finset ArithmeticFunction
open scoped Topology ArithmeticFunction
namespace RiemannResearch.Analysis.TwinDivisorProgressions
open RiemannResearch.NumberTheory.GRHProgressions.Goldbach
open DirichletContourReadout ParetoCharacterTrace SignedJumpRigidity
variable {q : ℕ} [NeZero q]

open scoped Classical in
def siteTarget (q n : ℕ) : ℝ := if IsUnit (n : ZMod q) then Λ n else 0

theorem siteReading_limit (g : GRH) (χ : Char q) {n : ℕ} (hn : 3 ≤ n) :
    Tendsto (jump g χ n) atTop (𝓝 (siteTarget q n)) := by
  classical
  have ht : Tendsto (jump g χ n) atTop
      (𝓝 ((χ ((n : ZMod q)⁻¹) * (χ n * (Λ n : ℂ))).re)) :=
    (Complex.continuous_re.tendsto _).comp
      (((all_sites g χ).choose_spec n hn).const_mul (χ ((n : ZMod q)⁻¹)))
  by_cases hu : IsUnit (n : ZMod q)
  · rw [← mul_assoc, ← map_mul, ZMod.inv_mul_of_unit _ hu, map_one, one_mul,
      Complex.ofReal_re] at ht
    rwa [siteTarget, if_pos hu]
  · simpa [siteTarget, hu, MulChar.map_nonunit χ hu] using ht

theorem siteTarget_prime {n : ℕ} (hq : q < n) (hp : n.Prime) :
    siteTarget q n = Real.log n := by
  have hu : IsUnit (n : ZMod q) := by
    rw [ZMod.isUnit_iff_coprime]
    exact hp.coprime_iff_not_dvd.mpr fun hd => hq.not_ge (Nat.le_of_dvd (NeZero.pos q) hd)
  rw [siteTarget, if_pos hu, vonMangoldt_apply_prime hp]

omit [NeZero q] in
theorem siteTarget_nonprime {n : ℕ} (hn : 3 ≤ n) (hp : ¬ n.Prime) :
    siteTarget q n ≤ Real.log n / 2 := by
  unfold siteTarget
  split
  · exact DirichletBlockGram.composite_bound hn hp
  · have h := Real.log_pos (show (1:ℝ) < n by exact_mod_cast (show 1 < n by omega))
    linarith

theorem zeta_high (g : GRH) {n : ℕ} (hn : 3 ≤ n) :
    ∀ᶠ j : ℕ in atTop, (3 * Real.log n / 4 < jump g (1 : Char 1) n j ↔ n.Prime) := by
  have ht := siteReading_limit g (1 : Char 1) hn
  have hl := Real.log_pos (show (1:ℝ) < n by exact_mod_cast (show 1 < n by omega))
  by_cases hp : n.Prime
  · rw [siteTarget_prime (by omega : 1 < n) hp] at ht
    filter_upwards [ht.eventually (lt_mem_nhds (show 3 * Real.log n / 4 < Real.log n by linarith))]
      with j hj
    exact iff_of_true hj hp
  · have h : siteTarget 1 n < 3 * Real.log n / 4 := by
      linarith only [siteTarget_nonprime (q := 1) hn hp, hl]
    filter_upwards [ht.eventually (gt_mem_nhds h)] with j hj
    exact iff_of_false (not_lt.mpr (le_of_lt hj)) hp

private theorem prime_gap_bounds {n : ℕ} (hn : 3 ≤ n) :
    1 < (n:ℝ) * (Real.log (n+2 : ℕ) - Real.log n) ∧
    (n:ℝ) * (Real.log (n+2 : ℕ) - Real.log n) < 3 := by
  have hx : (2:ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  have hp : (0:ℝ) < n := by linarith
  push_cast
  rw [← Real.log_div (by positivity) hp.ne']
  have hl := Real.one_sub_inv_le_log_of_pos (div_pos (by positivity : 0 < (n:ℝ)+2) hp)
  rw [inv_div] at hl
  have hu := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < (n:ℝ)+2) hp)
  constructor
  · refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hl hp.le)
    field_simp
    linarith
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu hp.le) ?_
    field_simp
    linarith

/-- Once the initial site is a prime, every rejected companion gives a
strictly negative limiting jump, even if it is a square. -/
theorem delta_test (g : GRH) (χ : Char q) {n : ℕ}
    (hn : 3 ≤ n) (hq : q < n + 2) (hp : n.Prime) :
    ∀ᶠ j : ℕ in atTop, (signed g χ n j ∈ Set.Ioo (1:ℝ) 3 ↔ (n+2).Prime) ∧
      (0 < signed g χ n j ↔ (n+2).Prime) := by
  have ht : Tendsto (signed g χ n) atTop
      (𝓝 ((n:ℝ) * (siteTarget q (n+2) - Real.log n))) := by
    have hl := siteReading_limit g (1 : Char 1) hn
    rw [siteTarget_prime (by omega : 1 < n) hp] at hl
    exact ((siteReading_limit g χ (by omega : 3 ≤ n+2)).sub hl).const_mul _
  by_cases h : (n+2).Prime
  · rw [siteTarget_prime hq h] at ht
    obtain ⟨ha,hb⟩ := prime_gap_bounds hn
    filter_upwards [ht.eventually (Ioo_mem_nhds ha hb)] with j hj
    exact ⟨iff_of_true hj h, iff_of_true (lt_trans zero_lt_one hj.1) h⟩
  · have hx : (2:ℝ) < n := by exact_mod_cast (show 2 < n by omega)
    have hlt : Real.log (n+2 : ℕ) < 2 * Real.log n := by
      have e : (↑(n+2 : ℕ) : ℝ) < (n:ℝ)^2 := by push_cast; nlinarith
      have he := Real.log_lt_log (by positivity) e
      rw [Real.log_pow] at he
      norm_num at he
      simpa using he
    have hneg : (n:ℝ) * (siteTarget q (n+2) - Real.log n) < 0 := by
      apply mul_neg_of_pos_of_neg (by linarith : (0:ℝ) < n)
      linarith only [siteTarget_nonprime (q := q) (by omega : 3 ≤ n+2) h, hlt]
    filter_upwards [ht.eventually (gt_mem_nhds hneg)] with j hj
    have he : signed g χ n j < 0 := hj
    exact ⟨iff_of_false (fun a => (not_lt_of_ge he.le) (zero_lt_one.trans a.1)) h,
      iff_of_false (not_lt.mpr he.le) h⟩

/-- Finite contour candidates use only the prime-start jump and proper
divisors through D. In particular no terminal prime bit is supplied. -/
def jumpCandidates (g : GRH) (X j : ℕ) :=
  (TwinPowerTransfer.block X).filter fun n : ℕ =>
    3 * Real.log n / 4 < jump g (1 : Char 1) n j ∧
    OneOrdinate.MobiusScreen.hits (cutoff X) n = 0

def positiveRows (g : GRH) (χ : Char q) (X j : ℕ) :=
  (jumpCandidates g X j).filter fun n => 0 < signed g χ n j

def windowRows (g : GRH) (χ : Char q) (X j : ℕ) :=
  (jumpCandidates g X j).filter fun n => signed g χ n j ∈ Set.Ioo (1:ℝ) 3

open TwinPowerTransfer CalibratedTwins LogarithmicPrimePairs OneOrdinate.MobiusScreen

/-- A single truncation index works on the entire fixed block. -/
theorem contour_partition (g : GRH) (χ : Char q) {X : ℕ}
    (hx : 2 ≤ X) (hq : q ≤ X) (hd : cutoff X ≤ X) :
    ∀ᶠ j : ℕ in atTop, jumpCandidates g X j = survivors X ∧
      positiveRows g χ X j = windowRows g χ X j ∧
      windowRows g χ X j = (block X).filter (fun p => p.Prime ∧ (p+2).Prime) ∧
      (jumpCandidates g X j).card = (positiveRows g χ X j).card + (chargedRows X).card := by
  have h1 : ∀ᶠ j : ℕ in atTop, ∀ n ∈ block X, (3 * Real.log n / 4 <
      jump g (1 : Char 1) n j ↔ n.Prime) := by
    apply (Filter.eventually_all_finset (block X)).mpr
    intro n hn
    have := (mem_Ioc.mp hn).1
    exact zeta_high g (by omega)
  have h2 : ∀ᶠ j : ℕ in atTop, ∀ n ∈ survivors X,
      (signed g χ n j ∈ Set.Ioo (1:ℝ) 3 ↔ (n+2).Prime) ∧
      (0 < signed g χ n j ↔ (n+2).Prime) := by
    apply (Filter.eventually_all_finset (survivors X)).mpr
    intro n hn
    obtain ⟨hb,hp,_⟩ := mem_survivors.mp hn
    have := (mem_Ioc.mp hb).1
    exact delta_test g χ (by omega) (by omega) hp
  filter_upwards [h1,h2] with j ha hb
  have e : jumpCandidates g X j = survivors X := by
    ext n
    rw [jumpCandidates, mem_filter, mem_survivors]
    by_cases hn : n ∈ block X
    · rw [ha n hn]
    · simp [hn]
  have he : positiveRows g χ X j = windowRows g χ X j := by
    rw [positiveRows,windowRows,e]
    exact filter_congr fun n hn => (hb n hn).2.trans (hb n hn).1.symm
  have hw : windowRows g χ X j = (block X).filter fun p => p.Prime ∧ (p+2).Prime := by
    rw [windowRows,e]
    ext n
    rw [mem_filter,mem_filter]
    constructor
    · rintro ⟨h,h'⟩
      exact ⟨(mem_survivors.mp h).1,(mem_survivors.mp h).2.1,(hb n h).1.mp h'⟩
    · rintro ⟨h,hp,hp'⟩
      have := (mem_Ioc.mp h).1
      have hm := mem_survivors.mpr ⟨h,hp,hits_zero (by omega : cutoff X < n+2) hp'⟩
      exact ⟨hm,(hb n hm).1.mpr hp'⟩
  refine ⟨e,he,hw,?_⟩
  rw [e,he,hw]
  exact survivor_split hd

theorem signed_jump_mass (g : GRH) (χ : Char q) {X : ℕ}
    (hx : 2 ≤ X) (hq : q ≤ X) (hd : cutoff X ≤ X) (C : ℝ) :
    ∀ᶠ j : ℕ in atTop,
      restore C X - (properMass X - lower C X (cutoff X)) -
        signedError X (cutoff X) - leakage X =
        ∑ n ∈ windowRows g χ X j, Real.log n * Real.log (n+2 : ℕ) := by
  filter_upwards [contour_partition g χ hx hq hd] with j hj
  rw [hj.2.2.1]
  change deficit C properMass X - _ - _ = _
  rw [proper_deficit, show measured X - signedError X (cutoff X) - leakage X =
    correctedSurplus X by unfold correctedSurplus; ring,
    correctedSurplus_exact (hd.trans (Nat.le_succ _)),
    primeOnlyBlock, ← sum_filter]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨_,hp,hp'⟩ := mem_filter.mp hn
  rw [vonMangoldt_apply_prime hp, vonMangoldt_apply_prime hp']

/-- The jump budget is evaluated before asking for a positive difference. -/
theorem budget_crossing (g : GRH) (χ : Char q) (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ᶠ j : ℕ in atTop,
      terminalConstant * X * Real.log (Real.log X) / Real.log X ^ 3 <
          ((jumpCandidates g X j).card : ℝ) →
      (windowRows g χ X j).Nonempty ∧
      properMass X - lower C X (cutoff X) <
        restore C X - signedError X (cutoff X) - leakage X := by
  filter_upwards [terminal_bound,cutoff_le,eventually_ge_atTop (2:ℕ),
    eventually_ge_atTop q] with X hb hd hx hq
  filter_upwards [contour_partition g χ hx hq hd.1] with j hj
  intro hs
  have hh := Nat.cast_lt.mp (hb.trans_lt hs)
  refine ⟨card_pos.mp ?_, (signed_card_iff hx hd.1 C).mpr (hj.1 ▸ hh)⟩
  rw [hj.2.2.2,hj.2.1] at hh
  omega

theorem cofinal_jumps (g : GRH) (χ : Char q) :
    Twins ↔ ∃ᶠ X : ℕ in atTop, ∀ᶠ j : ℕ in atTop, (windowRows g χ X j).Nonempty := by
  rw [← count_iff block_covers]
  have h : ∀ᶠ X : ℕ in atTop,
      0 < count (block X) ↔ ∀ᶠ j : ℕ in atTop, (windowRows g χ X j).Nonempty := by
    filter_upwards [cutoff_le, eventually_ge_atTop (2:ℕ), eventually_ge_atTop q]
      with X hd hx hq
    have hc := contour_partition g χ hx hq hd.1
    constructor
    · intro hX
      filter_upwards [hc] with j hj
      rw [hj.2.2.1,← card_pos]
      exact hX
    · intro hX
      obtain ⟨j,he,hn⟩ := (hc.and hX).exists
      rw [he.2.2.1,← card_pos] at hn
      exact hn
  exact ⟨fun hf => (hf.and_eventually h).mono fun _ hh => hh.2.mp hh.1,
    fun hf => (hf.and_eventually h).mono fun _ hh => hh.2.mpr hh.1⟩

run_cmd do
  for decl in [``siteReading_limit,
      ``siteTarget_prime,
      ``siteTarget_nonprime,
      ``zeta_high,
      ``delta_test,
      ``contour_partition,
      ``signed_jump_mass,
      ``budget_crossing,
      ``cofinal_jumps] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.TwinDivisorProgressions
end
