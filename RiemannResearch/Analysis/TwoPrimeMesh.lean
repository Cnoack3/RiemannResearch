import RiemannResearch.Analysis.TwoPrimeMellinReadout
import RiemannResearch.Analysis.TiltedOneSign
import RiemannResearch.Analysis.TiltedSilent
import RiemannResearch.Analysis.UnifiedPrimeOrdinate
import RiemannResearch.Analysis.OpenAIConductors
import RiemannResearch.Analysis.CriticalLineFamilies
import RiemannResearch.Analysis.CyclotomicZeroOrders
import RiemannResearch.Analysis.CharacterConductorUnfolding
import RiemannResearch.RH.RiemannHypothesisStrip
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import RiemannResearch.RH.WeilExplicitFormula.ThmE.Statement
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Data.Nat.PrimeFin
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import RiemannResearch.RH.WeilExplicitFormula.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# A finite sampling test for the two-prime readout

Use the principal character at level six. This deletes the Euler factors
at 2 and 3 without changing any strip multiplicity. Translate an h-net by h
to the right and compare the modulus with A h times the k-th power of
the horizontal distance from the line. A zero to the right or a line zero
of order greater than k bounds the score of every sufficiently fine net,
even with moving centers. The converse gives uniform passage on compact boxes.
Each bounded critical segment passes for some finite k. The target is k = 1.

The equivalence for the strip does not assume ERH. The line-only argument
uses ArithmeticKPZ.FieldLines as an explicit hypothesis via OpenAIConductors.
The finite sampling inequalities at k = 1 for unbounded A remain open.
-/

noncomputable section
open Filter Zeta23 Zeta23.ThmE
open scoped Topology
namespace RiemannResearch.Analysis.TwoPrimeMesh
open TiltedPrimeOrdinate UnifiedPrimeOrdinate TwoPrimeTail ArithmeticKPZ AllConductorPrimorial

/-- Lift of the trivial character. Only the Euler factors at 2 and 3 disappear. -/
def chi : DirichletCharacter ℂ 6 :=
  (1 : DirichletCharacter ℂ 1).changeLevel (one_dvd 6)

def F : ℂ → ℂ := chi.LFunction

theorem euler23 {s : ℂ} (hs : s ≠ 1) :
    F s = (1 - (2 : ℂ) ^ (-s)) * (1 - (3 : ℂ) ^ (-s)) * riemannZeta s := by
  rw [F, chi, DirichletCharacter.changeLevel_one]
  have hp : Nat.primeFactors 6 = {2, 3} := by
    change Nat.primeFactors (2 * 3) = _
    rw [Nat.primeFactors_mul (by decide) (by decide),
      Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
    simp
  change DirichletCharacter.LFunctionTrivChar 6 s = _
  rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs, hp, Finset.prod_insert (by decide),
    Finset.prod_singleton]
  norm_num

theorem series {s : ℂ} (hs : 1 < s.re) :
    F s = LSeries (fun n : ℕ => if n.Coprime 6 then (1 : ℂ) else 0) s := by
  rw [F, chi.LFunction_eq_LSeries hs]
  congr 1
  funext n
  rw [chi, DirichletCharacter.changeLevel_one]
  split_ifs with h
  · exact MulChar.one_apply ((ZMod.isUnit_iff_coprime n 6).mpr h)
  · exact MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime n 6).mp h)

theorem orders {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    AnalyticAt ℂ F s ∧ analyticOrderAt F s = ↑(zeroMult s) := by
  have hs : s ≠ 1 := by intro e; simp [e] at h1
  have he : zeroMultL chi s = zeroMult s := by
    rw [chi, ImprimitiveEuler.zeroMultL_changeLevel (one_dvd 6) _ h0 hs]
    simp only [zeroMultL, zeroMult, DirichletCharacter.LFunction_modOne_eq]
  have h := L_order chi hs
  rw [he] at h
  exact h

theorem rh_of_fieldLines (erh : FieldLines) : RiemannHypothesis := by
  apply RiemannResearch.RH.riemannHypothesis_iff_strip_zeros_on_line.mpr
  intro s hz h0 h1
  apply of_openAI_erh erh 1 (1 : DirichletCharacter ℂ 1) s h0 h1
  simpa only [DirichletCharacter.LFunction_modOne_eq] using hz

/-- Closed right half of a disk, cut at b to stay away from the pole.
At b = 1/2 this is just a segment of the critical line. -/
def box (T b : ℝ) : Set ℂ :=
  {z | ‖z‖ ≤ T ∧ 1 / 2 ≤ z.re ∧ z.re ≤ b}

theorem compact_box (T b : ℝ) : IsCompact (box T b) := by
  have he : box T b = Metric.closedBall (0 : ℂ) T ∩
      {z : ℂ | 1 / 2 ≤ z.re ∧ z.re ≤ b} := by
    ext z
    simp [box, Metric.mem_closedBall]
  rw [he]
  exact (isCompact_closedBall _ _).inter_right
    ((isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le Complex.continuous_re continuous_const))

/-- Centers are in the box. The test evaluates the Mellin function at
the centers translated to the right by exactly the covering radius. -/
def Net (K : Set ℂ) (h : ℝ) (S : Finset ℂ) : Prop :=
  (∀ z ∈ S, z ∈ K) ∧ ∀ s ∈ K, ∃ z ∈ S, ‖z - s‖ < h

def Pass (k : ℕ) (A h : ℝ) (z : ℂ) : Prop :=
  A * h * (z.re - 1 / 2 + h) ^ k < ‖F (z + (h : ℂ))‖

/-- The score need only be unbounded along a subsequence of mesh sizes.
The size is chosen separately on each compact box. -/
def Escapes (k : ℕ) (K : Set ℂ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ᶠ h : ℝ in 𝓝[>] 0, ∃ S : Finset ℂ, Net K h S ∧ ∀ z ∈ S, Pass k A h z

def StripTest : Prop := ∀ T b : ℝ, 1 / 2 ≤ b → b < 1 → Escapes 1 (box T b)

def LineTest : Prop := ∀ T : ℝ, Escapes 1 (box T (1 / 2))

private theorem shift_near {s z : ℂ} {h : ℝ} (hp : 0 < h) (hz : ‖z - s‖ < h) :
    ‖z + (h : ℂ) - s‖ < 2 * h ∧ s.re - 1 / 2 < z.re - 1 / 2 + h := by
  constructor
  · rw [add_sub_right_comm]
    have hn : ‖(h : ℂ)‖ = h := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
    linarith [norm_add_le (z - s) (h : ℂ)]
  · have hr := Complex.abs_re_le_norm (z - s)
    rw [Complex.sub_re] at hr
    linarith [(abs_lt.mp (hr.trans_lt hz)).1]

/-- Local power bound with the actual zeta multiplicity, including for
the imprimitive character. -/
private theorem local_power {s : ℂ} (hs : IsNontrivialZero s) {k : ℕ}
    (hk : k ≤ zeroMult s) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ w : ℂ in 𝓝 s, ‖F w‖ ≤ ‖w - s‖ ^ k * C := by
  obtain ⟨ha, ho⟩ := orders hs.2.1 hs.2.2
  obtain ⟨g, hg, _, he⟩ := ha.analyticOrderAt_eq_natCast.mp ho
  refine ⟨‖g s‖ + 1, by positivity, ?_⟩
  filter_upwards [he, hg.continuousAt.norm.eventually
    (gt_mem_nhds (show ‖g s‖ < ‖g s‖ + 1 by linarith)),
    Metric.ball_mem_nhds s (zero_lt_one : (0 : ℝ) < 1)] with w hw hgw hd
  rw [hw, smul_eq_mul, norm_mul, norm_pow]
  rw [Metric.mem_ball, dist_eq_norm] at hd
  exact mul_le_mul (pow_le_pow_of_le_one (norm_nonneg _) hd.le hk)
    (le_of_lt hgw) (norm_nonneg _) (by positivity)

/-- A single bad point bounds the minimum score of every sufficiently fine
net. The centers need not follow any particular sequence or alignment. -/
theorem blocks_all_nets {k : ℕ} {T b : ℝ} {s : ℂ} (hs : IsNontrivialZero s) (hm : s ∈ box T b)
    (hbad : 1 / 2 < s.re ∨ k + 1 ≤ zeroMult s) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ S, Net (box T b) h S → ∃ z ∈ S, ¬ Pass k A h z := by
  by_cases hr : 1 / 2 < s.re
  · obtain ⟨C, hC, hc⟩ := local_power hs (zetaSeam.one_le_mult s hs)
    obtain ⟨d, hd, hl⟩ := Metric.eventually_nhds_iff.mp hc
    have hs' : 0 < s.re - 1 / 2 := by linarith
    let A := 2 * C / (s.re - 1 / 2) ^ k
    have ha : 0 < A := by unfold A; positivity
    have he : A * (s.re - 1 / 2) ^ k = 2 * C := div_mul_cancel₀ _ (by positivity)
    refine ⟨A, ha, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hd))] with h hp hsmall
    change 0 < h at hp
    change h < d / 2 at hsmall
    intro S hS
    obtain ⟨z, hz, hzs⟩ := hS.2 s hm
    obtain ⟨hnear, hre⟩ := shift_near hp hzs
    have hw := hl (show dist (z + (h : ℂ)) s < d by rw [dist_eq_norm]; linarith)
    refine ⟨z, hz, not_lt.mpr ?_⟩
    rw [pow_one] at hw
    calc
      _ ≤ _ := hw
      _ ≤ 2 * h * C := mul_le_mul_of_nonneg_right hnear.le hC.le
      _ = A * h * (s.re - 1 / 2) ^ k := by rw [mul_right_comm A h, he]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs'.le hre.le k) (by positivity)
  · obtain ⟨C, hC, hc⟩ := local_power hs (hbad.resolve_left hr)
    obtain ⟨d, hd, hl⟩ := Metric.eventually_nhds_iff.mp hc
    refine ⟨2 ^ (k + 1) * C, by positivity, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hd))] with h hp hsmall
    change 0 < h at hp
    change h < d / 2 at hsmall
    intro S hS
    obtain ⟨z, hz, hzs⟩ := hS.2 s hm
    have hnear := (shift_near hp hzs).1
    have hw := hl (show dist (z + (h : ℂ)) s < d by rw [dist_eq_norm]; linarith)
    have hre : 1 / 2 ≤ z.re := (hS.1 z hz).2.1
    refine ⟨z, hz, not_lt.mpr ?_⟩
    calc
      _ ≤ _ := hw
      _ ≤ (2 * h) ^ (k + 1) * C := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) hnear.le (k + 1)) hC.le
      _ = 2 ^ (k + 1) * C * h * h ^ k := by rw [mul_pow, pow_succ h]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le (by linarith) k) (by positivity)

theorem good_of_escapes {k : ℕ} {T b : ℝ} (h : Escapes k (box T b)) {s : ℂ}
    (hs : IsNontrivialZero s) (hm : s ∈ box T b) :
    s.re = 1 / 2 ∧ zeroMult s ≤ k := by
  have hn : ¬ (1 / 2 < s.re ∨ k + 1 ≤ zeroMult s) := by
    intro hb
    obtain ⟨A, ha, he⟩ := blocks_all_nets hs hm hb
    obtain ⟨h, ⟨S, hS, hp⟩, hf⟩ := ((h A ha).and_eventually he).exists
    obtain ⟨z, hz, hn⟩ := hf S hS
    exact hn (hp z hz)
  have hl := hm.2.1
  exact ⟨le_antisymm (le_of_not_gt fun he => hn (.inl he)) hl,
    Nat.le_of_not_gt fun he => hn (.inr he)⟩

theorem rh_simple_of_strip (h : StripTest) : RiemannHypothesis ∧ Silent.SimpleZeros := by
  have hh (s : ℂ) (hs : IsNontrivialZero s) (hr : 1 / 2 ≤ s.re) :
      s.re = 1 / 2 ∧ zeroMult s = 1 := by
    have he := good_of_escapes (h ‖s‖ s.re hr hs.2.2) hs ⟨le_rfl, hr, le_rfl⟩
    exact ⟨he.1, le_antisymm he.2 (zetaSeam.one_le_mult s hs)⟩
  have rh : RiemannHypothesis := by
    apply RiemannResearch.RH.riemannHypothesis_iff_strip_zeros_on_line.mpr
    intro s hz h0 h1
    have hs : IsNontrivialZero s := ⟨hz,h0,h1⟩
    rcases le_total (1 / 2) s.re with hr | hr
    · exact (hh s hs hr).1
    have hr' : 1 / 2 ≤ (reflect s).re := by rw [reflect_re]; linarith
    have he := (hh _ (zetaSeam.reflect_zero s hs) hr').1
    rw [reflect_re] at he
    linarith
  exact ⟨rh, fun s hs => (hh s hs (RH_implies_on_line rh hs).ge).2⟩

theorem simple_of_line (erh : FieldLines) (h : LineTest) : Silent.SimpleZeros := by
  intro s hs
  have he := RH_implies_on_line (rh_of_fieldLines erh) hs
  exact le_antisymm (good_of_escapes (h ‖s‖) hs ⟨le_rfl, he.ge, he.le⟩).2
    (zetaSeam.one_le_mult s hs)

theorem exists_net {K : Set ℂ} (hc : IsCompact K) {h : ℝ} (hp : 0 < h) :
    ∃ S : Finset ℂ, Net K h S := by
  classical
  obtain ⟨t, ht, hf, hc⟩ := hc.finite_cover_balls hp
  refine ⟨hf.toFinset, fun z hz => ht (hf.mem_toFinset.mp hz), ?_⟩
  intro s hs
  obtain ⟨z, hz, he⟩ := Set.mem_iUnion₂.mp (hc hs)
  refine ⟨z, hf.mem_toFinset.mpr hz, ?_⟩
  rwa [Metric.mem_ball, dist_comm, dist_eq_norm] at he

private theorem local_slope {k : ℕ} {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1)
    (hgood : IsNontrivialZero s → s.re = 1 / 2 ∧ zeroMult s ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ w : ℂ in 𝓝 s, 1 / 2 ≤ w.re → c * (w.re - 1 / 2) ^ k ≤ ‖F w‖ := by
  obtain ⟨ha, ho⟩ := orders h0 h1
  by_cases hz : riemannZeta s = 0
  · have ht : IsNontrivialZero s := ⟨hz,h0,h1⟩
    obtain ⟨hr, hk⟩ := hgood ht
    obtain ⟨g, hg, hg0, he⟩ := ha.analyticOrderAt_eq_natCast.mp ho
    have hpos := norm_pos_iff.mpr hg0
    refine ⟨‖g s‖ / 2, half_pos hpos, ?_⟩
    filter_upwards [he, hg.continuousAt.norm.eventually
      (lt_mem_nhds (half_lt_self hpos)), Complex.continuous_re.continuousAt.eventually
        (gt_mem_nhds h1)] with w hw hgw hwr hw0
    change w.re < 1 at hwr
    have hd := Complex.re_le_norm (w - s)
    rw [Complex.sub_re, hr] at hd
    rw [hw, smul_eq_mul, norm_mul, norm_pow, mul_comm _ ‖g w‖]
    have hw1 : 0 ≤ w.re - 1 / 2 := sub_nonneg.mpr hw0
    have hp := (pow_le_pow_of_le_one hw1 (show w.re - 1 / 2 ≤ 1 by linarith) hk).trans
      (pow_le_pow_left₀ hw1 hd (zeroMult s))
    exact mul_le_mul (le_of_lt hgw) hp (by positivity) (norm_nonneg _)
  · have hne : s ≠ 1 := by intro he; simp [he] at h1
    have haz := (L_order (1 : DirichletCharacter ℂ 1) hne).1
    rw [DirichletCharacter.LFunction_modOne_eq] at haz
    have hm : zeroMult s = 0 := by
      rw [zeroMult, haz.analyticOrderAt_eq_zero.mpr hz]
      rfl
    rw [hm, Nat.cast_zero] at ho
    have hpos := norm_pos_iff.mpr (ha.analyticOrderAt_eq_zero.mp ho)
    refine ⟨‖F s‖ / 2, half_pos hpos, ?_⟩
    filter_upwards [ha.continuousAt.norm.eventually (lt_mem_nhds (half_lt_self hpos)),
      Complex.continuous_re.continuousAt.eventually (gt_mem_nhds h1)] with w hw hwr hw0
    change w.re < 1 at hwr
    have hp : (w.re - 1 / 2) ^ k ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr hw0) (by linarith)
    exact (mul_le_of_le_one_right (half_pos hpos).le hp).trans (le_of_lt hw)

/-- The implication in this direction holds uniformly over all possible
nets, including ones with additional sample points. -/
theorem uniform_pass {k : ℕ} {T b : ℝ} (hb : b < 1)
    (hgood : ∀ s ∈ box T b, IsNontrivialZero s → s.re = 1 / 2 ∧ zeroMult s ≤ k)
    (A : ℝ) (ha : 0 < A) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ z ∈ box T b, Pass k A h z := by
  let p := fun K : Set ℂ => ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ z ∈ K, z ∈ box T b → Pass k A h z
  suffices hh : p (box T b) by
    filter_upwards [hh] with h hh z hz
    exact hh z hz hz
  refine (compact_box T b).induction_on (p := p) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun _ z hz => (Set.notMem_empty z hz).elim
  · intro s t hst ht
    exact ht.mono fun h hh z hz => hh z (hst hz)
  · intro s t hs' ht
    filter_upwards [hs', ht] with h hS hT z hz
    exact hz.elim (hS z) (hT z)
  · intro s hsb
    obtain ⟨c, hc, hloc⟩ := local_slope
      (show 0 < s.re by linarith [hsb.2.1]) (hsb.2.2.trans_lt hb) (hgood s hsb)
    obtain ⟨d, hd, hbound⟩ := Metric.eventually_nhds_iff.mp hloc
    refine ⟨Metric.ball s (d / 2), mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds _ (half_pos hd)), ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (half_pos hd)), mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (div_pos hc ha))] with h hp hd' hc' z hz hzb
    change 0 < h at hp
    change h < d / 2 at hd'
    change h < c / A at hc'
    have hm : A * h < c := (lt_div_iff₀' ha).mp hc'
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hdist : dist (z + (h : ℂ)) s < d := by
      rw [dist_eq_norm, add_sub_right_comm]
      have hn := norm_add_le (z - s) (h : ℂ)
      rw [Complex.norm_of_nonneg hp.le] at hn
      linarith
    have he := hbound hdist (by rw [Complex.add_re, Complex.ofReal_re]; linarith [hzb.2.1])
    rw [Complex.add_re, Complex.ofReal_re, add_sub_right_comm] at he
    have hd' : 0 < z.re - 1 / 2 + h := by linarith [hzb.2.1]
    exact (mul_lt_mul_of_pos_right hm (pow_pos hd' k)).trans_le he

/-- Exact local order test. No global zero hypothesis is needed. -/
theorem escapes_iff {T b : ℝ} (hb : b < 1) (k : ℕ) :
    Escapes k (box T b) ↔
      ∀ s ∈ box T b, IsNontrivialZero s → s.re = 1 / 2 ∧ zeroMult s ≤ k := by
  refine ⟨fun h _ hm hs => good_of_escapes h hs hm, ?_⟩
  intro hgood A ha
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin, uniform_pass hb hgood A ha] with h hp hh
  obtain ⟨S, hS⟩ := exists_net (compact_box T b) (show 0 < h from hp)
  exact ⟨S, hS, fun z hz => hh z (hS.1 z hz)⟩

/-- Every bounded critical segment passes at some finite exponent.
This does not assume any global upper bound on orders. -/
theorem finite_exponent (T : ℝ) : ∃ k : ℕ, Escapes k (box T (1 / 2)) := by
  classical
  let S := (zetaSeam.finite_window (-T - 1) T).toFinset
  refine ⟨S.sup zeroMult, (escapes_iff (by norm_num) _).mpr ?_⟩
  intro s hm hs
  refine ⟨le_antisymm hm.2.2 hm.2.1, Finset.le_sup (f := zeroMult) ?_⟩
  have hi := (Complex.abs_im_le_norm s).trans hm.1
  exact (zetaSeam.finite_window (-T - 1) T).mem_toFinset.mpr
    ⟨hs, by linarith [(abs_le.mp hi).1], (abs_le.mp hi).2⟩

/-- The field hypothesis proves passage at a finite exponent throughout
each strip box, with no assumption on simplicity. -/
theorem finite_strip_exponent (erh : FieldLines) (T b : ℝ) (hb : b < 1) :
    ∃ k : ℕ, Escapes k (box T b) := by
  obtain ⟨k, hk⟩ := finite_exponent T
  refine ⟨k, (escapes_iff hb k).mpr ?_⟩
  intro s hm hs
  have hr := RH_implies_on_line (rh_of_fieldLines erh) hs
  exact good_of_escapes hk hs ⟨hm.1, hr.ge, hr.le⟩

theorem strip_of_rh_simple (rh : RiemannHypothesis) (hs : Silent.SimpleZeros) :
    StripTest := by
  intro T b _ hb
  exact (escapes_iff hb 1).mpr fun s _ hz => ⟨RH_implies_on_line rh hz, (hs s hz).le⟩

/-- No prior zero-location hypothesis enters the strip test. -/
theorem strip_iff_silent : StripTest ↔ OneSign.Probes silent := by
  rw [OneSign.silent_probe_iff]
  exact ⟨rh_simple_of_strip, fun h => strip_of_rh_simple h.1 h.2⟩

/-- Under the field hypothesis the disks collapse to vertical segments.
On these segments the threshold is exactly A h². -/
theorem line_iff_silent (erh : FieldLines) : LineTest ↔ OneSign.Probes silent := by
  constructor
  · intro h
    exact OneSign.silent_probe_iff.mpr ⟨rh_of_fieldLines erh, simple_of_line erh h⟩
  · intro h T
    exact (strip_iff_silent.mpr h) T (1 / 2) le_rfl (by norm_num)

theorem strip_iff_readout (cut : ℝ → ℝ) :
    StripTest ↔ ∃ᶠ T : ℝ in atTop, ∃ U : ℝ, cut T < U ∧
      0 < edge U 0 ∧ readout T (ratio23 U) < (Ncount 0 T : ℝ) + 2 :=
  strip_iff_silent.trans (silent_iff_readout cut)

theorem line_iff_readout (erh : FieldLines) (cut : ℝ → ℝ) :
    LineTest ↔ ∃ᶠ T : ℝ in atTop, ∃ U : ℝ, cut T < U ∧
      0 < edge U 0 ∧ readout T (ratio23 U) < (Ncount 0 T : ℝ) + 2 :=
  (line_iff_silent erh).trans (silent_iff_readout cut)

run_cmd do
  for decl in [``RiemannResearch.Analysis.TwoPrimeMesh.euler23,
      ``RiemannResearch.Analysis.TwoPrimeMesh.series,
      ``RiemannResearch.Analysis.TwoPrimeMesh.blocks_all_nets,
      ``RiemannResearch.Analysis.TwoPrimeMesh.uniform_pass,
      ``RiemannResearch.Analysis.TwoPrimeMesh.escapes_iff,
      ``RiemannResearch.Analysis.TwoPrimeMesh.finite_exponent,
      ``RiemannResearch.Analysis.TwoPrimeMesh.finite_strip_exponent,
      ``RiemannResearch.Analysis.TwoPrimeMesh.strip_iff_readout,
      ``RiemannResearch.Analysis.TwoPrimeMesh.line_iff_readout] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {axiomName}"

end RiemannResearch.Analysis.TwoPrimeMesh
