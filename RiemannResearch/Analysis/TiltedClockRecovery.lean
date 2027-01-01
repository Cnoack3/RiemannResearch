import RiemannResearch.Analysis.TiltedWindowRigidity
import RiemannResearch.Analysis.TiltedFixedCalibration
import RiemannResearch.Analysis.TiltedPrimeOrdinate
import RiemannResearch.Analysis.TiltedOneSignArithmetic
import RiemannResearch.Analysis.UnifiedPrimeOrdinate
import RiemannResearch.Analysis.GallagherArithmeticInput
import RiemannResearch.Analysis.GallagherEulerTail
import RiemannResearch.Analysis.GallagherSeriesFloor
import RiemannResearch.Analysis.PrimeTupleCountLaws
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.TwoPrimeTailEnergy
import Mathlib.Topology.Algebra.Support
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms

/-!
# Relative errors and exact arithmetic counts from the actual ordinate moments

A refinement of any recovery clock works for an arbitrary prescribed
finite family at each block. We can read every count by half-integer
comparisons, uniformly in the rooted probe. Obstructed patterns have
strictly smaller error than the singleton with the same probe. A moving
admissible pair shows why one must fix the pattern in RelativeUpper.

Source for the target: the signed two-prime window criterion. The moving
pair is from TiltedPrimeOrdinate.no_uniform_rate.
-/

noncomputable section
open Filter Finset MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.TiltedPrimeOrdinate.FixedCalibration
open UnifiedPrimeOrdinate PrimeTupleCountLaws

/-- Preserve a recovery clock while imposing a separate tolerance for
each pattern in a prescribed finite family at each block. -/
theorem Clock.refine_finite {t : ℕ → ℝ} (ht : Clock t)
    (S : ℕ → Finset (Finset ℕ)) (δ : ℕ → Finset ℕ → ℝ)
    (hδ : ∀ X : ℕ, 2 ≤ X → ∀ D ∈ S X, 0 < δ X D) :
    ∃ u : ℕ → ℝ, Clock u ∧ t ≤ u ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ T : ℝ, u X ≤ T → ∀ D ∈ S X, ∀ p : Probe,
        |moment D X p T / (1 + bulk p T) - rate D X| < δ X D := by
  have hX (X : ℕ) : ∃ A : ℝ, ∀ T ≥ A, 2 ≤ X → ∀ D ∈ S X, ∀ p : Probe,
      |moment D X p T / (1 + bulk p T) - rate D X| < δ X D := by
    by_cases hx : 2 ≤ X
    · have all (F : Finset (Finset ℕ)) (hF : F ⊆ S X) :
          ∀ᶠ T : ℝ in atTop, ∀ D ∈ F, ∀ p : Probe,
            |moment D X p T / (1 + bulk p T) - rate D X| < δ X D := by
        induction F using Finset.induction_on with
        | empty => exact Eventually.of_forall fun _ D h => (notMem_empty D h).elim
        | @insert D F _ ih =>
          have hh := insert_subset_iff.mp hF
          filter_upwards [ih hh.2, quotient_uniform D (by omega : 1 ≤ X)
            (hδ X hx D hh.1)] with T hT hD E he
          rcases mem_insert.mp he with rfl | h
          · exact hD
          · exact hT E h
      obtain ⟨A,hA⟩ := eventually_atTop.mp (all (S X) (by exact fun _ h => h))
      exact ⟨A,fun T hT _ => hA T hT⟩
    exact ⟨0,fun _ _ h => (hx h).elim⟩
  choose a ha using hX
  let u := fun X => t X + ∑ i ∈ range (X + 1), |a i|
  have htu : t ≤ u := fun X => le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)
  have hmono : StrictMono u := by
    apply strictMono_nat_of_lt_succ
    intro n
    unfold u
    rw [sum_range_succ (fun i => |a i|) (n+1)]
    exact add_lt_add_of_lt_of_le (ht.1 (Nat.lt_succ_self n))
      (le_add_of_nonneg_right (abs_nonneg _))
  refine ⟨u,⟨hmono,fun n => (ht.2.1 n).trans (htu n),?_⟩,htu,?_⟩
  · intro D ε he
    filter_upwards [ht.2.2 D ε he] with X h T hT
    exact h T ((htu X).trans hT)
  · intro X hx T hT
    have hp := ht.2.1 X
    have hsum : 0 ≤ ∑ i ∈ range X, |a i| := sum_nonneg fun _ _ => abs_nonneg _
    unfold u at hT
    rw [sum_range_succ] at hT
    exact ha X T (by linarith [le_abs_self (a X),Nat.cast_nonneg (α := ℝ) X]) hx

/-- The target tolerance is below half a count and also below one
third of the nonzero singleton discrepancy. -/
def precision (X : ℕ) (D : Finset ℕ) : ℝ :=
  min (scale D X / ((X : ℝ) + 1)) (|rate {1} X - tupleSingularSeries {1}| / 3)

private theorem scale_pos {X : ℕ} (hx : 2 ≤ X) (D : Finset ℕ) : 0 < scale D X := by
  have hX : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  exact div_pos (pow_pos (Real.log_pos hX) _) (by linarith)

theorem precision_pos {X : ℕ} (hx : 2 ≤ X) (D : Finset ℕ) : 0 < precision X D := by
  have hp := scale_pos hx D
  have ha := abs_pos.mpr (sub_ne_zero.mpr (OneSign.singleton_ne (X := X) (by omega)))
  unfold precision
  exact lt_min (by positivity) (by positivity)

/-- One late reading of any probe determines the exact integer count. -/
theorem count_threshold {X : ℕ} (hx : 2 ≤ X) {D : Finset ℕ} {T : ℝ} {p : Probe}
    (hq : |moment D X p T / (1 + bulk p T) - rate D X| < precision X D) (k : ℕ) :
    k < (actual D X).card ↔
      ((k : ℝ) + 1 / 2) * scale D X < moment D X p T / (1 + bulk p T) := by
  have hs := scale_pos hx D
  have hX : (2 : ℝ) ≤ X := by exact_mod_cast hx
  have hu : precision X D ≤ scale D X / 2 :=
    (min_le_left _ _).trans (div_le_div_of_nonneg_left hs.le (by norm_num) (by linarith))
  have h := abs_lt.mp (hq.trans_le hu)
  unfold rate at h
  constructor
  · intro hlt
    have hc : (k : ℝ) + 1 ≤ (actual D X).card := by
      exact_mod_cast (show k + 1 ≤ (actual D X).card from hlt)
    linarith only [h.1,mul_le_mul_of_nonneg_left hc hs.le]
  · intro hr
    by_contra! hn
    have hc : ((actual D X).card : ℝ) ≤ k := by exact_mod_cast hn
    linarith only [hr,h.2,mul_le_mul_of_nonneg_left hc hs.le]

/-- One schedule for moving finite families gives exact count recovery
and a strict favorable comparison for all locally obstructed patterns.
Taking p silent proves their relative upper estimate with zero tolerance. -/
theorem Clock.counts_and_obstructions {t : ℕ → ℝ} (ht : Clock t)
    (S : ℕ → Finset (Finset ℕ)) :
    ∃ u : ℕ → ℝ, Clock u ∧ t ≤ u ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ T : ℝ, u X ≤ T → ∀ D ∈ S X, ∀ p : Probe,
        (∀ k : ℕ, k < (actual D X).card ↔
          ((k : ℝ) + 1 / 2) * scale D X < moment D X p T / (1 + bulk p T)) ∧
        (0 ∉ D → ¬ Gallagher.Admissible D → D.card ≤ X →
          error D X p T < error {1} X p T) := by
  classical
  obtain ⟨u,hu,hut,hq⟩ := ht.refine_finite (fun X => insert {1} (S X)) precision
    (fun _ hx D _ => precision_pos hx D)
  refine ⟨u,hu,hut,?_⟩
  intro X hx T hT D hD p
  have h := hq X hx T hT D (mem_insert.mpr (Or.inr hD))
  refine ⟨count_threshold hx (h p),?_⟩
  intro h₀ hn hc
  have h1 := hq X hx T hT {1} (mem_insert_self _ _) silent
  have hd := h silent
  rw [silent_bulk,add_zero,div_one] at h1 hd
  unfold precision at h1 hd
  have ha := h1.trans_le (min_le_right _ _)
  have hb := hd.trans_le (min_le_right _ _)
  rw [OneSign.obstructed_rate_zero h₀ hn hc] at hb
  have htri := abs_sub_le (rate {1} X) (moment {1} X silent T) (tupleSingularSeries {1})
  rw [abs_sub_comm (rate {1} X) (moment {1} X silent T)] at htri
  unfold error
  rw [Gallagher.singular_series_zero_of_obstruction hn]
  linarith only [ha,hb,htri,abs_nonneg (rate {1} X - tupleSingularSeries {1})]

/-- A single cofinal readout for the fixed pair {1,3} can be taken at
an arbitrary height and with an arbitrary probe above the refined clock. -/
theorem Clock.twin_threshold {t : ℕ → ℝ} (ht : Clock t) :
    ∃ u : ℕ → ℝ, Clock u ∧ t ≤ u ∧ ∀ X : ℕ, 2 ≤ X → ∀ T : ℝ, u X ≤ T →
      ∀ p : Probe, (actual twin X).Nonempty ↔
        (Real.log X) ^ 2 / (2 * X) < moment twin X p T / (1 + bulk p T) := by
  obtain ⟨u,hu,hut,h⟩ := ht.counts_and_obstructions (fun _ => {twin})
  refine ⟨u,hu,hut,?_⟩
  intro X hx T hT p
  have he := (h X hx T hT twin (mem_singleton_self _) p).1 0
  rw [← card_pos,he]
  have hc : twin.card = 2 := by simp [twin]
  rw [scale,hc,Nat.cast_zero,zero_add]
  have hx0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  rw [show (1 : ℝ) / 2 * (Real.log X ^ 2 / X) = Real.log X ^ 2 / (2 * X) by
    field_simp]

/-- The same precision cannot make RelativeUpper uniform over admissible
pairs. On a refinement, each late block admits a pair defeating every
probe throughout the entire height tail. -/
theorem Clock.moving_pair {t : ℕ → ℝ} (ht : Clock t) :
    ∃ u : ℕ → ℝ, Clock u ∧ t ≤ u ∧ ∀ᶠ X : ℕ in atTop,
      ∃ D : Finset ℕ, D.card = 2 ∧ 1 ∈ D ∧ 0 ∉ D ∧ Gallagher.Admissible D ∧
        ∀ T : ℝ, u X ≤ T → ∀ p : Probe,
          tupleSingularSeries twin / 2 < error D X p T - error {1} X silent T := by
  classical
  have hm (X : ℕ) := no_uniform_rate (r := 2) (X := X+1) le_rfl (by omega)
  choose D hD using hm
  let δ := tupleSingularSeries twin / 4
  have hp : 0 < δ := div_pos twin_series_pos (by norm_num)
  obtain ⟨u,hu,hut,hq⟩ := ht.refine_finite (fun X => {D (X-1)}) (fun _ _ => δ)
    (fun _ _ _ _ => hp)
  obtain ⟨f,hf⟩ := silent_profile hu (fun _ => 0)
  refine ⟨u,hu,hut,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ),hf {1} (Or.inl rfl) δ hp] with X hx hX
  obtain ⟨hc,h₁,h₀,ha,_,hl⟩ := hD (X-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ X),← twin_series_eq_floor] at hl
  refine ⟨D (X-1),hc,h₁,h₀,ha,?_⟩
  intro T hT p
  have hq' := hq X hx T hT _ (mem_singleton_self _) silent
  rw [silent_bulk,add_zero,div_one] at hq'
  have hs := (hX T hT).2.2
  have hbase : error {1} X silent T < δ := by
    unfold score collisions at hs
    linarith only [hs,(f T).tieMass_le (ActualZeroOrdinate.copyOrdinate T) 0]
  let E := D (X-1)
  have htri := abs_sub_le (rate E X) (moment E X silent T) (tupleSingularSeries E)
  rw [abs_sub_comm (rate E X) (moment E X silent T)] at htri
  have he : |moment E X silent T - tupleSingularSeries E| ≤ error E X p T :=
    le_add_of_nonneg_right (abs_nonneg _)
  change |moment E X silent T - rate E X| < δ at hq'
  change tupleSingularSeries twin ≤ |rate E X - tupleSingularSeries E| at hl
  change tupleSingularSeries twin / 2 < error E X p T - error {1} X silent T
  unfold δ at hq' hbase
  linarith only [hq',hbase,hl,htri,he]

/-- Remove the response of the silent reference at the fixed block (2,4].
The extra unit in each marked response cancels exactly. -/
def centered (p : Probe) (T : ℝ) : ℝ :=
  moment {1} 2 p T - moment {1} 2 silent T - Real.log 2 / 2 * target p

theorem amplify (p : Probe) {a : ℝ} (ha : 0 < a) :
    ∃ q : Probe, ∀ T : ℝ, centered q T = a * centered p T := by
  let q : Probe := ⟨p.k,fun x => a * p.f x,fun _ => mul_nonneg ha.le (p.positive _),
    continuous_const.mul p.continuous,
    p.compact.mul_left (f := fun _ => a)⟩
  have hi : target q = a * target p := by
    change (∫ x, a * p.f x * sineDensity x) = a * ∫ x, p.f x * sineDensity x
    simp_rw [mul_assoc]
    rw [MeasureTheory.integral_const_mul]
  refine ⟨q, ?_⟩
  intro T
  have hresp (i : ActualZeroOrdinate.Copies T) :
      response q T i - response silent T i = a * (response p T i - response silent T i) := by
    have hz : response silent T i = 1 := by simp [response,test,silent]
    rw [hz,response,response,add_sub_cancel_left,add_sub_cancel_left,Finset.mul_sum]
    rfl
  have he : moment {1} 2 q T - moment {1} 2 silent T =
      a * (moment {1} 2 p T - moment {1} 2 silent T) := by
    unfold moment
    rw [← sub_div,← sub_div,← mul_div_assoc,← sum_sub_distrib,← sum_sub_distrib,mul_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sub,← mul_sub,hresp]
    ring
  unfold centered
  rw [he,hi]
  ring

/-- Just one fixed tolerance for every probe suffices. The starting
height can depend on the probe, including its amplitude. -/
theorem gue_iff_unit_cap :
    GUE ↔ ∀ p : Probe, ∀ᶠ T : ℝ in atTop, |centered p T| < 1 := by
  have hs : Tendsto (moment {1} 2 silent) atTop (𝓝 (Real.log 2 / 2)) := by
    have hz : Tendsto (bulk silent) atTop (𝓝 (target silent)) := by
      rw [silent_target,show bulk silent = fun _ => 0 from funext silent_bulk]
      exact tendsto_const_nhds
    simpa only [silent_target,add_zero,mul_one] using (calibrated_iff silent).mpr hz
  constructor
  · intro hg p
    have ht := (((calibrated_iff p).mpr (hg p)).sub hs).sub_const (Real.log 2 / 2 * target p)
    rw [show Real.log 2 / 2 * (1 + target p) - Real.log 2 / 2 -
        Real.log 2 / 2 * target p = 0 by ring] at ht
    filter_upwards [Metric.tendsto_nhds.mp ht 1 zero_lt_one] with T hT
    rw [Real.dist_eq,sub_zero] at hT
    exact hT
  · intro h p
    have hc : Tendsto (centered p) atTop (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro ε he
      obtain ⟨q,hq⟩ := amplify p (inv_pos.mpr he)
      filter_upwards [h q] with T hT
      rw [hq,abs_mul,abs_of_pos (inv_pos.mpr he),inv_mul_lt_iff₀ he,mul_one] at hT
      rwa [Real.dist_eq,sub_zero]
    apply (calibrated_iff p).mp
    have ht := (hc.add hs).add_const (Real.log 2 / 2 * target p)
    rw [show 0 + Real.log 2 / 2 + Real.log 2 / 2 * target p =
        Real.log 2 / 2 * (1 + target p) by ring] at ht
    apply ht.congr'
    filter_upwards with T
    change centered p T + moment {1} 2 silent T + Real.log 2 / 2 * target p = _
    unfold centered
    ring

/-- A test at just the left endpoint recovers the entire arithmetic
condition. Singletons and locally obstructed patterns need no input. -/
theorem relative_iff_endpoint {t : ℕ → ℝ} (ht : Clock t) :
    RelativeUpper t ↔
      (∀ p : Probe, ∀ᶠ T : ℝ in atTop, |centered p T| < 1) ∧
      ∀ D : Finset ℕ, 1 ∈ D → 0 ∉ D → D ≠ {1} → Gallagher.Admissible D →
        Tendsto (fun X : ℕ => moment D X silent (t X)) atTop (𝓝 (tupleSingularSeries D)) := by
  rw [relative_iff_limits ht,gue_iff_unit_cap]
  have recover (D : Finset ℕ) : Tendsto (fun X : ℕ => moment D X silent (t X) - rate D X)
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [ht.2.2 D ε he] with X h
    simpa only [Real.dist_eq,sub_zero,silent_bulk,add_zero,div_one] using h (t X) le_rfl silent
  apply and_congr_right
  intro _
  constructor
  · intro h D h₁ h₀ _ _
    have hr : Tendsto (rate D) atTop (𝓝 (tupleSingularSeries D)) := h D h₁ h₀
    simpa only [zero_add,sub_add_cancel] using (recover D).add hr
  · intro h D h₁ h₀
    by_cases he : D = {1}
    · subst D
      exact OneSign.singleton_rate
    by_cases ha : Gallagher.Admissible D
    · have hr := (h D h₁ h₀ he ha).sub (recover D)
      rw [sub_zero] at hr
      apply hr.congr'
      filter_upwards with X
      exact sub_sub_cancel _ _
    exact OneSign.hl_obstructed h₀ ha

run_cmd do
  for decl in [``Clock.refine_finite,``precision_pos,``count_threshold,
      ``Clock.counts_and_obstructions,``Clock.twin_threshold,``Clock.moving_pair,
      ``amplify,``gue_iff_unit_cap,``relative_iff_endpoint] do
    for ax in (← Lean.collectAxioms decl) do
      unless ax == `propext || ax == `Classical.choice || ax == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {ax}"

end RiemannResearch.Analysis.TiltedPrimeOrdinate.FixedCalibration
