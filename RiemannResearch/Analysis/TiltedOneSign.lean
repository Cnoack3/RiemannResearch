import RiemannResearch.Analysis.TiltedWeakSingleton
import RiemannResearch.Analysis.TiltedBandwidth
import Lean.Util.CollectAxioms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# One signed energy for the full tilted bound

The target is TiltedPrimeOrdinate.Bound, with the original order of limits.
For the silent test the sign is fixed before the height is chosen. The
singleton probe test may use arbitrarily large blocks. The proof builds
on the integer obstruction in TiltedWeakSingleton and the uniform signal
theorem in TiltedPrimeOrdinate. The analytic estimates in Criterion are open.
-/

noncomputable section
open Filter Finset Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.TiltedPrimeOrdinate.OneSign
open ActualZeroOrdinate ActualZeroCollisionCertificate OrdinateCollisionCertificate
open UnifiedPrimeOrdinate PrimeTupleCountLaws

/-- A single exponential energy at the closed threshold. -/
def Pass (D : Finset ℕ) (p : Probe) (b : ℝ) (X : ℕ) (T z : ℝ) : Prop :=
  ∃ R : ℝ, 0 < R ∧
    energy (copyOrdinate T)
      (if 0 ≤ z then tilt D X p b T else -(tilt D X p b T)) R ≤
        (Ncount 0 T : ℝ) + 2

/-- The silent sign depends only on the block, and the heights may be sparse. -/
def Blocks (D : Finset ℕ) : Prop :=
  ∃ᶠ b : ℝ in atTop, ∀ᶠ X : ℕ in atTop, ∃ᶠ T : ℝ in atTop,
    Pass D silent b X T (rate D X - tupleSingularSeries D)

/-- On the singleton, select the sign of the observed first moment.
Here blocks may be sparse but the height requirement is eventual. -/
def Probes (p : Probe) : Prop :=
  ∃ᶠ b : ℝ in atTop, ∃ᶠ X : ℕ in atTop, ∀ᶠ T : ℝ in atTop,
    Pass {1} p b X T (moment {1} X p T - model {1} p)

def Criterion : Prop :=
  (∀ D : Finset ℕ, 1 ∈ D → 0 ∉ D → Blocks D) ∧ ∀ p : Probe, Probes p

theorem first_moment {D : Finset ℕ} {p : Probe} {b T z : ℝ} {X : ℕ}
    (hn : 0 < Ncount 0 T) (h : Pass D p b X T z) :
    (if 0 ≤ z then b * (moment D X p T - model D p)
      else -(b * (moment D X p T - model D p))) ≤ 2 := by
  obtain ⟨R, _, hR⟩ := h
  split_ifs at hR ⊢ with hz
  · rw [energy_exact, card_copies, tilt_sum _ _ _ _ hn] at hR
    linarith only [hR, remainder_nonneg (copyOrdinate T) (tilt D X p b T) R]
  · rw [energy_exact, card_copies] at hR
    simp only [Pi.neg_apply, sum_neg_distrib, tilt_sum _ _ _ _ hn] at hR
    linarith only [hR, remainder_nonneg (copyOrdinate T) (-(tilt D X p b T)) R]

/-- Cofinal heights suffice when the sign is chosen by the exact block count. -/
theorem blocks_limit {D : Finset ℕ} (h : Blocks D) : HardyLittlewood D := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have he' := half_pos he
  obtain ⟨b,hb,hbig⟩ := (h.and_eventually (eventually_gt_atTop (2 / (ε / 2)))).exists
  have bp : 0 < b := lt_trans (by positivity) hbig
  have hlarge := (div_lt_iff₀ he').mp hbig
  filter_upwards [hb, eventually_ge_atTop 1] with X hX hx
  obtain ⟨T,hT,hn,hs⟩ := (hX.and_eventually
    (eventually_count_pos.and (uniform_signal D hx he'))).exists
  have herr := transfer_error silent hn hs
  rw [silent_bulk, add_zero, mul_one, mul_one] at herr
  have hfirst := first_moment hn hT
  rw [model, silent_target, add_zero, mul_one] at hfirst
  rw [Real.dist_eq]
  have hm := abs_le.mp herr
  by_cases hz : 0 ≤ rate D X - tupleSingularSeries D
  · rw [if_pos hz] at hfirst
    rw [abs_of_nonneg hz]
    have hu := lt_of_mul_lt_mul_left (hfirst.trans_lt hlarge) bp.le
    linarith only [hu,hm.1]
  · rw [if_neg hz, ← mul_neg] at hfirst
    rw [abs_of_neg (lt_of_not_ge hz)]
    have hu := lt_of_mul_lt_mul_left (hfirst.trans_lt hlarge) bp.le
    linarith only [hu,hm.2]

/-- Positive marks strictly raise the unweighted energy by the diagonal. -/
theorem strict_energy {ι : Type*} [Fintype ι] (y u : ι → ℝ) (R : ℝ)
    (i₀ : ι) (hu : ∀ i, 0 < u i) : sincEnergy y R < energy y u R := by
  have hp (i j : ι) : sincSquared R (y i - y j) ≤ pair y u R i j := by
    unfold pair
    exact le_mul_of_one_le_right (sincSquared_nonneg _ _)
      (Real.one_le_exp_iff.mpr (half_pos (add_pos (hu i) (hu j))).le)
  unfold sincEnergy kernelEnergy energy
  refine sum_lt_sum (fun i _ => sum_le_sum fun j _ => hp i j) ?_
  refine ⟨i₀, mem_univ _, sum_lt_sum (fun j _ => hp i₀ j) ?_⟩
  refine ⟨i₀, mem_univ _, ?_⟩
  rw [pair, sub_self, sincSquared_zero, one_mul, add_self_div_two]
  exact Real.one_lt_exp_iff.mpr (hu i₀)

/-- At a block with nonzero discrepancy, the chosen marks are eventually positive. -/
theorem silent_inj {D : Finset ℕ} {X : ℕ} {b : ℝ} (hx : 1 ≤ X) (hb : 0 < b)
    (hd : rate D X ≠ tupleSingularSeries D)
    (h : ∃ᶠ T : ℝ in atTop, Pass D silent b X T (rate D X - tupleSingularSeries D)) :
    ∃ᶠ T : ℝ in atTop, Function.Injective (copyOrdinate T) := by
  have he : 0 < |rate D X - tupleSingularSeries D| := abs_pos.mpr (sub_ne_zero.mpr hd)
  apply Frequently.mono (h.and_eventually
    (eventually_count_pos.and (uniform_signal D hx he)))
  rintro T ⟨⟨R,_,hR⟩,hn,hs⟩
  have hcard : 0 < Fintype.card (Copies T) := by rwa [card_copies]
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hcard
  apply sinc_certificate _ R
  rw [card_copies]
  refine lt_of_lt_of_le (strict_energy _ _ R i₀ ?_) hR
  intro i
  have ht := abs_lt.mp (hs (copyOrdinate T i))
  have hr : response silent T i = 1 := by simp [response, test, silent]
  have hn' : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast hn
  by_cases hz : 0 ≤ rate D X - tupleSingularSeries D
  · rw [if_pos hz, tilt, hr, model, silent_target, add_zero, mul_one, mul_one]
    rw [abs_of_nonneg hz] at ht
    exact div_pos (mul_pos hb (by linarith only [ht.1])) hn'
  · rw [if_neg hz, Pi.neg_apply, tilt, hr, model, silent_target, add_zero, mul_one, mul_one,
      ← neg_div, ← mul_neg]
    rw [abs_of_neg (lt_of_not_ge hz)] at ht
    exact div_pos (mul_pos hb (by linarith only [ht.2])) hn'

/-- The integer obstruction prevents exact equality on a singleton tail. -/
theorem critical_simple (h : Blocks {1}) : RiemannHypothesis ∧ Silent.SimpleZeros := by
  obtain ⟨b,hb,hpos⟩ := (h.and_eventually (eventually_gt_atTop (0 : ℝ))).exists
  have hgood : ∃ᶠ T : ℝ in atTop, Function.Injective (copyOrdinate T) := by
    by_contra hbad
    apply Weak.no_rounding (fun X => (actual {1} X).card) (c := 0) (by norm_num)
    filter_upwards [hb, eventually_gt_atTop (1 : ℕ)] with X hX hx
    have heq : rate {1} X = tupleSingularSeries {1} := by
      by_contra hne
      exact hbad (silent_inj hx.le hpos hne hX)
    rw [Weak.singleton_series, rate, scale, card_singleton, pow_one] at heq
    have hx' : (1 : ℝ) < X := by exact_mod_cast hx
    have hl := Real.log_pos hx'
    have hp : (0 : ℝ) < X := by linarith
    have hcount : ((actual {1} X).card : ℝ) = (X : ℝ) / Real.log X := by
      rw [eq_div_iff hl.ne']
      rw [div_mul_eq_mul_div, div_eq_iff hp.ne'] at heq
      linarith only [heq]
    simp [hcount]
  apply MontgomeryFormFactor.all_cutoffs_critical_simple_iff_global.mp
  intro H ρ hρ
  obtain ⟨T, ht, hT⟩ := (hgood.and_eventually (eventually_ge_atTop H)).exists
  obtain ⟨hz, hp, hH⟩ := mem_cutoff.mp hρ
  exact (copyOrdinate_injective_iff T).mp ht ρ
    (mem_cutoff.mpr ⟨hz, hp, hH.trans hT⟩)

theorem probes_limit (hs : Blocks {1}) (h : ∀ p : Probe, Probes p) : GUE := by
  intro p
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let δ := tolerance 1 (target p) ε
  have hd : 0 < δ := tolerance_pos zero_lt_one he
  have hl : Tendsto (rate {1}) atTop (𝓝 (tupleSingularSeries {1})) := blocks_limit hs
  obtain ⟨b,hb,hbig⟩ := ((h p).and_eventually (eventually_gt_atTop (2 / δ))).exists
  have hp : 0 < b := lt_trans (by positivity) hbig
  obtain ⟨X,hX,hx,hr⟩ := (hb.and_eventually ((eventually_ge_atTop 1).and
    (Metric.tendsto_nhds.mp hl δ hd))).exists
  rw [Real.dist_eq] at hr
  filter_upwards [hX, eventually_count_pos, uniform_signal {1} hx hd] with T ht hn hsig
  have hm := first_moment hn ht
  have hm' : |moment {1} X p T - model {1} p| < δ := by
    apply lt_of_mul_lt_mul_left _ hp.le
    refine lt_of_le_of_lt ?_ ((div_lt_iff₀ hd).mp hbig)
    split_ifs at hm with hz
    · rwa [abs_of_nonneg hz]
    · rwa [abs_of_neg (lt_of_not_ge hz), mul_neg]
  have hB : 0 ≤ bulk p T :=
    div_nonneg (sum_nonneg fun _ _ => p.positive _) (Nat.cast_nonneg _)
  rw [Real.dist_eq]
  exact absorb (I := target p) zero_lt_one Weak.singleton_series.ge he hB hr hm'
    (transfer_error p hn hsig)

/-- Recover both signs at a common bandwidth on the original full tails. -/
theorem bound_of_criterion (h : Criterion) (D : Finset ℕ) (h₁ : 1 ∈ D)
    (h₀ : 0 ∉ D) : Bound D := by
  have hs := h.1 {1} (by simp) (by simp)
  obtain ⟨rh,hz⟩ := critical_simple hs
  exact bound_of_conclusions rh hz (probes_limit hs h.2) (blocks_limit (h.1 D h₁ h₀))

theorem criterion_iff_full :
    Criterion ↔ ∀ D : Finset ℕ, 1 ∈ D → 0 ∉ D → Bound D := by
  refine ⟨bound_of_criterion, ?_⟩
  intro h
  have one {D : Finset ℕ} (hd : Bound D) (p : Probe) (b : ℝ) (hb : 0 < b) :
      ∀ᶠ X : ℕ in atTop, ∀ᶠ T : ℝ in atTop, ∀ z : ℝ, Pass D p b X T z := by
    filter_upwards [hd p b hb] with X hX
    filter_upwards [hX] with T hT z
    obtain ⟨R,hr,hmax⟩ := hT
    obtain ⟨hplus,hminus⟩ := max_lt_iff.mp hmax
    refine ⟨R,hr,?_⟩
    split_ifs
    · exact hplus.le
    · exact hminus.le
  constructor
  · intro D h₁ h₀
    unfold Blocks
    apply Eventually.frequently
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
    filter_upwards [one (h D h₁ h₀) silent b hb] with X hX
    exact (hX.mono fun _ hT => hT _).frequently
  · intro p
    unfold Probes
    apply Eventually.frequently
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
    apply Eventually.frequently
    filter_upwards [one (h {1} (by simp) (by simp)) p b hb] with X hX
    exact hX.mono fun _ hT => hT _

/-- info: 'RiemannResearch.Analysis.TiltedPrimeOrdinate.OneSign.bound_of_criterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bound_of_criterion
/-- info: 'RiemannResearch.Analysis.TiltedPrimeOrdinate.OneSign.criterion_iff_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms criterion_iff_full

end RiemannResearch.Analysis.TiltedPrimeOrdinate.OneSign
