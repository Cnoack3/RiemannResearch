import RiemannResearch.Analysis.TiltedOneSignArithmetic
import RiemannResearch.Analysis.TiltedPrimeOrdinate
import RiemannResearch.Analysis.TiltedConverse
import RiemannResearch.Analysis.TiltedJointCriteria
import RiemannResearch.Analysis.TiltedSilent
import RiemannResearch.Analysis.PrimeTupleCountLaws
import RiemannResearch.Analysis.UnifiedPrimeOrdinate
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCollisionCertificate
import RiemannResearch.Analysis.MontgomeryPhysicalGapTransfer
import RiemannResearch.Analysis.OrdinateCollisionCertificate
import Mathlib.Analysis.SpecialFunctions.Exp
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

/-!
## Individual tests

The singleton count tends to one and never equals one. A tie leaves room
for only two vanishing marks. Each probe therefore detects the critical
line, simplicity and its own rooted limit. For each nonempty pattern of
positive singular series, its block test detects the critical line,
simplicity and its own prime-pattern limit.
-/

/-- Uniform decay over the growing set of labels, using the polylogarithmic
response estimate as in TiltedConverse.taylor_small. -/
theorem marks_small (D : Finset ℕ) {X : ℕ} (hx : 1 ≤ X) (p : Probe)
    {b ε : ℝ} (hb : 0 < b) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ i, |tilt D X p b T i| < ε := by
  obtain ⟨A,hA,h⟩ := response_bound p
  let C := b * ((|rate D X| + 1)*A + |model D p|)
  have hC : 0 < C := by unfold C; positivity
  have h₁ := (polylog_count p.k).const_mul C
  simp only [mul_zero, zero_mul, zero_div] at h₁
  filter_upwards [h,uniform_signal D hx zero_lt_one, eventually_count_pos,
    Real.tendsto_log_atTop.eventually_ge_atTop 1,
    h₁.eventually (gt_mem_nhds he)]
      with T hF hs hn hl ht
  let u := tilt D X p b T
  let H := C * (Real.log T)^p.k
  have hH : H / (Fintype.card (Copies T) : ℝ) < ε := by
    rw [card_copies]
    unfold H
    rw [mul_div_assoc]
    exact ht
  have hu (i : Copies T) : |u i| ≤ H / (Fintype.card (Copies T) : ℝ) := by
    unfold u tilt
    rw [card_copies, abs_div, abs_of_pos (by positivity : 0 < (Ncount 0 T : ℝ)),
      abs_mul, abs_of_pos hb]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hs' : |signal D X T (copyOrdinate T i)| ≤ |rate D X| + 1 := by
      linarith [abs_sub_abs_le_abs_sub (signal D X T (copyOrdinate T i)) (rate D X),
        hs (copyOrdinate T i)]
    unfold H C
    rw [mul_assoc b, add_mul]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) hb.le
    rw [abs_mul, abs_of_nonneg (response_nonneg p T i), mul_assoc]
    exact add_le_add (mul_le_mul hs' (hF i) (response_nonneg p T i) (by positivity))
      (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hl))
  exact fun i => (hu i).trans_lt hH

/-- The single-sign part of Weak.collision_lower, before maximizing. -/
private theorem signed_lower {ι : Type*} [Fintype ι] {y : ι → ℝ}
    (v : ι → ℝ) (R : ℝ) {i j : ι} (hij : i ≠ j) (hy : y i = y j) :
    (Fintype.card ι : ℝ) + 2 + ((∑ k, v k) + v i + v j) ≤ energy y v R := by
  classical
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

/-- Under a tie the entire signed moment must fit into two individual marks. -/
theorem tie_budget {D : Finset ℕ} {p : Probe} {X : ℕ} {T b : ℝ}
    (hn : 0 < Ncount 0 T) (h : Pass D p b X T (moment D X p T - model D p))
    {i j : Copies T} (hij : i ≠ j) (hy : copyOrdinate T i = copyOrdinate T j) :
    b * |moment D X p T - model D p| ≤
      |tilt D X p b T i| + |tilt D X p b T j| := by
  obtain ⟨R,_,hR⟩ := h
  split_ifs at hR with hz
  · have hlow := (signed_lower (tilt D X p b T) R hij hy).trans hR
    rw [card_copies, tilt_sum _ _ _ _ hn] at hlow
    rw [abs_of_nonneg hz]
    linarith only [hlow, neg_le_abs (tilt D X p b T i), neg_le_abs (tilt D X p b T j)]
  · have hlow := (signed_lower (-(tilt D X p b T)) R hij hy).trans hR
    simp only [card_copies, Pi.neg_apply, sum_neg_distrib, tilt_sum _ _ _ _ hn] at hlow
    rw [abs_of_neg (lt_of_not_ge hz), mul_neg]
    linarith only [hlow, le_abs_self (tilt D X p b T i), le_abs_self (tilt D X p b T j)]

/-- A single probe gives its own rooted limit. No block test is assumed. -/
theorem limit_of_probe {p : Probe} (h : Probes p) :
    Tendsto (bulk p) atTop (𝓝 (target p)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let δ := tolerance 1 (target p) ε
  have hd : 0 < δ := tolerance_pos zero_lt_one he
  have hl : Tendsto (rate {1}) atTop (𝓝 (tupleSingularSeries {1})) := singleton_rate
  obtain ⟨b,hb,hbig⟩ := (h.and_eventually (eventually_gt_atTop (2 / δ))).exists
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

/-- Once the probe has a limit, at each fixed singleton block a retained
tie eventually defeats the signed test at every positive bandwidth. -/
theorem probe_detects_ties {p : Probe} (hg : Tendsto (bulk p) atTop (𝓝 (target p)))
    {X : ℕ} (hx : 1 ≤ X) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ T : ℝ in atTop, Pass {1} p b X T (moment {1} X p T - model {1} p) →
      Function.Injective (copyOrdinate T) := by
  have ht : 0 ≤ target p := by
    apply ge_of_tendsto hg
    exact Eventually.of_forall fun T =>
      div_nonneg (sum_nonneg fun _ _ => p.positive _) (Nat.cast_nonneg _)
  let L := b * |rate {1} X * (1 + target p) - model {1} p|
  have hl : 0 < L := by
    unfold L model
    rw [← sub_mul]
    exact mul_pos hb (abs_pos.mpr (mul_ne_zero (sub_ne_zero.mpr (singleton_ne hx))
      (by positivity)))
  have hlim : Tendsto (fun T => b * |moment {1} X p T - model {1} p|) atTop (𝓝 L) :=
    (((moment_limit {1} hx hg).sub_const (model {1} p)).abs.const_mul b)
  filter_upwards [eventually_count_pos,
    marks_small {1} hx p hb (show 0 < L/4 by positivity),
    hlim.eventually (lt_mem_nhds (half_lt_self hl))] with T hn hu hd hT i j hy
  by_contra hij
  have hbound := (tie_budget hn hT hij hy).trans_lt (add_lt_add (hu i) (hu j))
  change L/2 < b * |moment {1} X p T - model {1} p| at hd
  linarith only [hbound,hd]

/-- For any pattern whose rate is known and any single probe whose limit is
known, the diagonal and bandwidth estimates hold at every injective height
on the ordered tails. Compare TiltedConverse.bound_of_conclusions. -/
theorem pass_of_injective {D : Finset ℕ} (hl : HardyLittlewood D) {p : Probe}
    (hg : Tendsto (bulk p) atTop (𝓝 (target p))) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ X : ℕ in atTop, ∀ᶠ T : ℝ in atTop,
      Function.Injective (copyOrdinate T) → ∀ z : ℝ, Pass D p b X T z := by
  have h₁ : Tendsto (fun X => rate D X * (1 + target p)) atTop (𝓝 (model D p)) :=
    (show Tendsto (rate D) atTop (𝓝 (tupleSingularSeries D)) from hl).mul_const _
  filter_upwards [eventually_ge_atTop (1:ℕ),
    Metric.tendsto_nhds.mp h₁ (1/b/2) (by positivity)] with X hx hX
  filter_upwards [eventually_count_pos, taylor_small D hx p hb,
    Metric.tendsto_nhds.mp (moment_limit D hx hg) (1/b/2) (by positivity)]
    with T hn ht hT
  intro hi z
  suffices h : ∃ R : ℝ, 0 < R ∧
      max (energy (copyOrdinate T) (tilt D X p b T) R)
          (energy (copyOrdinate T) (-(tilt D X p b T)) R) < (Ncount 0 T : ℝ) + 2 by
    obtain ⟨R,hr,hmax⟩ := h
    refine ⟨R,hr,?_⟩
    split_ifs
    · exact (max_lt_iff.mp hmax).1.le
    · exact (max_lt_iff.mp hmax).2.le
  rw [← card_copies, common_band_exact]
  refine ⟨hi,?_⟩
  rw [card_copies]
  have hm : |moment D X p T - model D p| < 1 / b := by
    rw [← Real.dist_eq]
    refine (dist_triangle _ (rate D X * (1 + target p)) _).trans_lt ?_
    linarith
  have hsum : |∑ i, tilt D X p b T i| < 1 := by
    rw [tilt_sum _ _ _ _ hn, abs_mul, abs_of_pos hb, mul_comm b]
    exact (lt_div_iff₀ hb).mp hm
  exact ht.trans (by linarith)

/-- The ordinary prime number theorem supplies the singleton's arithmetic
input. On each late block the test then detects injectivity exactly. -/
theorem probe_tail_iff {p : Probe} (hg : Tendsto (bulk p) atTop (𝓝 (target p)))
    {b : ℝ} (hb : 0 < b) :
    ∀ᶠ X : ℕ in atTop, ∀ᶠ T : ℝ in atTop,
      Pass {1} p b X T (moment {1} X p T - model {1} p) ↔
        Function.Injective (copyOrdinate T) := by
  filter_upwards [pass_of_injective singleton_rate hg hb, eventually_ge_atTop 1] with X hX hx
  filter_upwards [hX, probe_detects_ties hg hx hb] with T hT hi
  exact ⟨hi,fun hinj => hT hinj _⟩

private theorem silent_tends : Tendsto (bulk silent) atTop (𝓝 (target silent)) := by
  rw [silent_target, show bulk silent = fun _ => 0 from funext silent_bulk]
  exact tendsto_const_nhds

/-- At the silent probe there is no correlation hypothesis. -/
theorem silent_probe_tail_iff {b : ℝ} (hb : 0 < b) :
    ∀ᶠ X : ℕ in atTop, ∀ᶠ T : ℝ in atTop,
      Pass {1} silent b X T (moment {1} X silent T - model {1} silent) ↔
        Function.Injective (copyOrdinate T) :=
  probe_tail_iff silent_tends hb

private theorem global_iff :
    (∃ᶠ T : ℝ in atTop, Function.Injective (copyOrdinate T)) ↔
      RiemannHypothesis ∧ Silent.SimpleZeros := by
  constructor
  · intro hgood
    apply MontgomeryFormFactor.all_cutoffs_critical_simple_iff_global.mp
    intro H ρ hρ
    obtain ⟨T, ht, hT⟩ := (hgood.and_eventually (eventually_ge_atTop H)).exists
    obtain ⟨hz, hp, hH⟩ := mem_cutoff.mp hρ
    exact (copyOrdinate_injective_iff T).mp ht ρ
      (mem_cutoff.mpr ⟨hz, hp, hH.trans hT⟩)
  · rintro ⟨rh,hs⟩
    apply Eventually.frequently
    refine Eventually.of_forall fun T => ?_
    apply (copyOrdinate_injective_iff T).mpr
    intro ρ hρ
    exact ⟨RH_implies_on_line rh (mem_cutoff.mp hρ).1,hs _ (mem_cutoff.mp hρ).1⟩

private theorem injective_at (rh : RiemannHypothesis) (hs : Silent.SimpleZeros) (T : ℝ) :
    Function.Injective (copyOrdinate T) := by
  apply (copyOrdinate_injective_iff T).mpr
  intro ρ hρ
  exact ⟨RH_implies_on_line rh (mem_cutoff.mp hρ).1,hs _ (mem_cutoff.mp hρ).1⟩

/-- Exact strength of each individual probe, with no other tests assumed. -/
theorem probe_iff (p : Probe) :
    Probes p ↔ (RiemannHypothesis ∧ Silent.SimpleZeros) ∧
      Tendsto (bulk p) atTop (𝓝 (target p)) := by
  constructor
  · intro h
    have hg := limit_of_probe h
    obtain ⟨b,hb,hpos⟩ := (h.and_eventually (eventually_gt_atTop (0 : ℝ))).exists
    obtain ⟨X,hX,hiff⟩ := (hb.and_eventually (probe_tail_iff hg hpos)).exists
    refine ⟨global_iff.mp ?_,hg⟩
    exact ((hX.and hiff).mono fun _ hT => hT.2.mp hT.1).frequently
  · rintro ⟨⟨rh,hs⟩,hg⟩
    unfold Probes
    apply Eventually.frequently
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
    apply Eventually.frequently
    filter_upwards [probe_tail_iff hg hb] with X hX
    exact hX.mono fun T hT => hT.mpr (injective_at rh hs T)

theorem silent_probe_iff :
    Probes silent ↔ RiemannHypothesis ∧ Silent.SimpleZeros :=
  (probe_iff silent).trans ⟨And.left,fun h => ⟨h,silent_tends⟩⟩

/-- With the critical line and simple zeros, the arithmetic rate suffices
for the silent test. No correlation limit is used. -/
theorem blocks_of_rate (rh : RiemannHypothesis) (hs : Silent.SimpleZeros)
    {D : Finset ℕ} (hl : HardyLittlewood D) : Blocks D := by
  unfold Blocks
  apply Eventually.frequently
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
  filter_upwards [pass_of_injective hl silent_tends hb] with X hX
  apply Eventually.frequently
  filter_upwards [hX] with T hT
  exact hT (injective_at rh hs T) _

/-- A single positive-series pattern detects criticality and simplicity.
This does not require a test at any other pattern. -/
theorem blocks_iff {D : Finset ℕ} (hd : D.Nonempty) (hpos : 0 < tupleSingularSeries D) :
    Blocks D ↔ (RiemannHypothesis ∧ Silent.SimpleZeros) ∧ HardyLittlewood D := by
  constructor
  · intro h
    obtain ⟨b,hb,hbpos⟩ := (h.and_eventually (eventually_gt_atTop (0 : ℝ))).exists
    obtain ⟨X,hne,hX,hx⟩ := ((discrepancy_often hd hpos).and_eventually
      (hb.and (eventually_ge_atTop 1))).exists
    exact ⟨global_iff.mp (silent_inj hx hbpos hne hX), blocks_limit h⟩
  · rintro ⟨⟨rh,hs⟩,hl⟩
    exact blocks_of_rate rh hs hl

theorem singleton_blocks_iff :
    Blocks {1} ↔ RiemannHypothesis ∧ Silent.SimpleZeros := by
  exact ⟨critical_simple,fun h => blocks_of_rate h.1 h.2 singleton_rate⟩

theorem probes_iff_singleton :
    (∀ p : Probe, Probes p) ↔ Bound {1} := by
  constructor
  · intro h
    obtain ⟨rh,hs⟩ := silent_probe_iff.mp (h silent)
    exact bound_of_conclusions rh hs (fun p => limit_of_probe (h p)) singleton_rate
  · intro h p
    unfold Probes
    apply Eventually.frequently
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hpos
    apply Eventually.frequently
    filter_upwards [h p b hpos] with X hX
    filter_upwards [hX] with T hT
    obtain ⟨R,hr,hmax⟩ := hT
    refine ⟨R,hr,?_⟩
    split_ifs
    · exact (max_lt_iff.mp hmax).1.le
    · exact (max_lt_iff.mp hmax).2.le

/-- The singleton and obstructed patterns can be removed from the block
family altogether. Only admissible patterns of size at least two remain. -/
theorem reduced_iff_full :
    ((∀ p : Probe, Probes p) ∧
      ∀ D : Finset ℕ, 1 ∈ D → 0 ∉ D → 2 ≤ D.card → Gallagher.Admissible D → Blocks D) ↔
      ∀ D : Finset ℕ, 1 ∈ D → 0 ∉ D → Bound D := by
  refine Iff.trans ?_ criterion_iff_full
  constructor
  · rintro ⟨hp,hb⟩
    obtain ⟨rh,hs⟩ := silent_probe_iff.mp (hp silent)
    refine ⟨?_,hp⟩
    intro D h₁ h₀
    by_cases ha : Gallagher.Admissible D
    · by_cases hc : 2 ≤ D.card
      · exact hb D h₁ h₀ hc ha
      · have he : ({1} : Finset ℕ) = D := by
          apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr h₁)
          rw [card_singleton]
          omega
        rw [← he]
        exact singleton_blocks_iff.mpr ⟨rh,hs⟩
    · exact blocks_of_rate rh hs (hl_obstructed h₀ ha)
  · rintro ⟨hb,hp⟩
    exact ⟨hp,fun D h₁ h₀ _ _ => hb D h₁ h₀⟩

/-- At the twin pattern the silent family and singleton probes split the
two independent tasks. No other patterns or extra conjectures are inputs. -/
theorem twin_bound_iff_split :
    Bound twin ↔ Blocks twin ∧ ∀ p : Probe, Probes p := by
  constructor
  · intro h
    obtain ⟨rh,hs,hg,hl⟩ := twin_bound_iff_with_rh.mp h
    exact ⟨blocks_of_rate rh hs hl, fun p => (probe_iff p).mpr ⟨⟨rh,hs⟩,hg p⟩⟩
  · rintro ⟨h,hp⟩
    obtain ⟨rh,hs⟩ := silent_probe_iff.mp (hp silent)
    exact bound_of_conclusions rh hs (fun p => limit_of_probe (hp p)) (blocks_limit h)

/-- info: 'RiemannResearch.Analysis.TiltedPrimeOrdinate.OneSign.silent_probe_tail_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms silent_probe_tail_iff

/-- info: 'RiemannResearch.Analysis.TiltedPrimeOrdinate.OneSign.probe_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probe_iff

/-- info: 'RiemannResearch.Analysis.TiltedPrimeOrdinate.OneSign.blocks_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blocks_iff

/-- info: 'RiemannResearch.Analysis.TiltedPrimeOrdinate.OneSign.singleton_blocks_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms singleton_blocks_iff

/-- info: 'RiemannResearch.Analysis.TiltedPrimeOrdinate.OneSign.silent_probe_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms silent_probe_iff

/-- info: 'RiemannResearch.Analysis.TiltedPrimeOrdinate.OneSign.probes_iff_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probes_iff_singleton

/-- info: 'RiemannResearch.Analysis.TiltedPrimeOrdinate.OneSign.reduced_iff_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reduced_iff_full

/-- info: 'RiemannResearch.Analysis.TiltedPrimeOrdinate.OneSign.twin_bound_iff_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twin_bound_iff_split

end RiemannResearch.Analysis.TiltedPrimeOrdinate.OneSign
