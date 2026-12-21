import RiemannResearch.Analysis.HankelWindow
import RiemannResearch.Analysis.HankelDistinctCount
import RiemannResearch.Analysis.VerticalWindowCounts
import RiemannResearch.RH.ParetoGramHeight
import RiemannResearch.Analysis.ActualZeroDiscrepancy
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Multiplicity by polynomial localization of the original moments

This gives a correction independent of the determinant rank and of the
classical counting function. The strict finite polynomial test uses only
the first 2n + 1 global moments. The required cofinal bound is open.
-/

noncomputable section
open Zeta23 LiCriterion Filter
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.HankelWindow
open ActualZeroOrdinate

def peak (x : ℝ) (n : ℕ) : Polynomial ℝ :=
  (1 - (Polynomial.X - Polynomial.C x)^2)^n

def probe (b : ℕ → ℝ) (x : ℝ) (n : ℕ) := applyMom b (peak x n)

def copiesAt (b : ℕ → ℝ) (x : ℝ) := (limUnder atTop (probe b x)) / x

def correction (b : ℕ → ℝ) (T : ℝ) :=
  ∑' x : ℝ, if point T ≤ x ∧ x ≤ 1 then max 0 (copiesAt b x - 1) else 0

private theorem probe_sum (rh : RiemannHypothesis) (x : ℝ) (n : ℕ) :
    HasSum (fun z : NontrivialZero => atom z * (1 - (point z.val.im - x)^2)^n)
      (probe moment x n) := by
  simpa [probe,peak] using applyMom_sum rh (peak x n)

private theorem base_bounds {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (y : ℝ) :
    1 - (point y - x)^2 ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hp,hq⟩ := hx
  constructor
  · nlinarith [point_pos y, point_le y,
      mul_nonneg (show 0 ≤ 1 - (point y - x) by linarith [point_le y])
        (show 0 ≤ 1 + (point y - x) by linarith [point_pos y])]
  · linarith [sq_nonneg (point y - x)]

theorem probe_limit (rh : RiemannHypothesis) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (probe moment x) atTop
      (𝓝 (∑' z : NontrivialZero, if point z.val.im = x then atom z else 0)) := by
  have ht : Tendsto (fun n : ℕ => ∑' z : NontrivialZero,
      atom z * (1 - (point z.val.im - x)^2)^n) atTop
      (𝓝 (∑' z : NontrivialZero, if point z.val.im = x then atom z else 0)) := by
    apply tendsto_tsum_of_dominated_convergence (summable_atom rh)
    · intro z
      by_cases he : point z.val.im = x
      · simp [he]
      · have hlt : 1 - (point z.val.im - x)^2 < 1 := by
          linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr he)]
        simpa only [if_neg he, mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (base_bounds hx z.val.im).1 hlt).const_mul
            (atom z)
    · filter_upwards with n z
      obtain ⟨hh,h1⟩ := base_bounds hx z.val.im
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (atom_nonneg z) (pow_nonneg hh _))]
      exact mul_le_of_le_one_right (atom_nonneg _) (pow_le_one₀ hh h1)
  exact ht.congr' (Eventually.of_forall fun n => (probe_sum rh x n).tsum_eq)

private theorem same_node (rh : RiemannHypothesis) {z w : ℂ}
    (hz : IsNontrivialZero z) (hw : IsNontrivialZero w)
    (hp : 0 < z.im) (hq : 0 < w.im) (he : point z.im = point w.im) : z = w := by
  apply Complex.ext ((RH_implies_on_line rh hz).trans (RH_implies_on_line rh hw).symm)
  unfold point at he
  rw [div_eq_div_iff (by positivity) (by positivity)] at he
  nlinarith

theorem copies_eq (rh : RiemannHypothesis) {z : ℂ} (hz : IsNontrivialZero z)
    (hp : 0 < z.im) : copiesAt moment (point z.im) = (zeroMult z : ℝ) := by
  let w : NontrivialZero := ⟨z,hz⟩
  have ht := probe_limit rh (x := point z.im) ⟨(point_pos _).le,point_le _⟩
  rw [copiesAt, ht.limUnder_eq, tsum_eq_single w (by
    intro v hv
    by_cases he : point v.val.im = point z.im
    · have hn : ¬ 0 < v.val.im := fun hy =>
        hv (Subtype.ext (same_node rh v.property hz hy hp he))
      simp [atom,hn]
    · simp [he])]
  simp [w,atom,hp,(point_pos z.im).ne']

theorem probe_antitone (rh : RiemannHypothesis) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : Antitone (probe moment x) := by
  intro n m h
  rw [← (probe_sum rh x m).tsum_eq, ← (probe_sum rh x n).tsum_eq]
  exact (probe_sum rh x m).summable.tsum_le_tsum
    (fun z => mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (base_bounds hx z.val.im).1 (base_bounds hx z.val.im).2 h)
      (atom_nonneg z)) (probe_sum rh x n).summable

theorem correction_eq (rh : RiemannHypothesis) {T : ℝ} (hT : 0 ≤ T) :
    correction moment T = excess moment T := by
  classical
  let f : ℂ → ℝ := fun z => point z.im
  have hi : Set.InjOn f (cutoff T : Set ℂ) := by
    intro z hz w hw he
    obtain ⟨ha,hp,_⟩ := mem_cutoff.mp hz
    obtain ⟨hb,hq,_⟩ := mem_cutoff.mp hw
    exact same_node rh ha hb hp hq he
  rw [excess_eq rh hT, correction, tsum_eq_sum (s := (cutoff T).image f) (by
    intro x hx
    split
    next he =>
      have ht := probe_limit rh (x:=x) ⟨(point_pos T).le.trans he.1,he.2⟩
      have hzero : (∑' z : NontrivialZero, if point z.val.im = x then atom z else 0) = 0 := by
        rw [tsum_eq_sum (s := ∅) (by
          intro z _
          by_cases hp : 0 < z.val.im
          · have hn : point z.val.im ≠ x := by
              intro hy
              have hle := (point_iff hT hp).mp (he.1.trans_eq hy.symm)
              exact hx (Finset.mem_image.mpr ⟨z.val,mem_cutoff.mpr ⟨z.property,hp,hle⟩,hy⟩)
            simp [hn]
          · simp [atom,hp]), Finset.sum_empty]
      simp [copiesAt, ht.limUnder_eq,hzero]
    next => rfl), Finset.sum_image hi]
  refine Finset.sum_congr rfl fun z hz => ?_
  obtain ⟨ha,hp,ht⟩ := mem_cutoff.mp hz
  have hpos : (1 : ℝ) ≤ zeroMult z := by exact_mod_cast zetaSeam.one_le_mult z ha
  dsimp only [f]
  rw [if_pos ⟨(point_iff hT hp).mpr ht,point_le _⟩, copies_eq rh ha hp,
    max_eq_right (sub_nonneg.mpr hpos)]

def test (b : ℕ → ℝ) (T : ℝ) : Prop :=
  ∃ n : ℕ, ∀ x ∈ Set.Icc (point T) 1, probe b x n < 2*x

set_option maxHeartbeats 1200000 in
-- The compactness argument combines the series bounds and the directed cover.
theorem test_iff (rh : RiemannHypothesis) {T : ℝ} (hT : 0 ≤ T) :
    test moment T ↔ saturated moment T := by
  classical
  rw [saturated_iff rh hT]
  have hi {x : ℝ} (hx : x ∈ Set.Icc (point T) 1) : x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(point_pos T).le.trans hx.1,hx.2⟩
  constructor
  · rintro ⟨n,hn⟩ z hz
    obtain ⟨ha,hp,ht⟩ := mem_cutoff.mp hz
    have hx : point z.im ∈ Set.Icc (point T) 1 := ⟨(point_iff hT hp).mpr ht,point_le _⟩
    have hl := probe_limit rh (hi hx)
    have hu := le_of_tendsto hl
      (show ∀ᶠ m in atTop, probe moment (point z.im) m ≤ probe moment (point z.im) n from
        (eventually_ge_atTop n).mono fun _ h => probe_antitone rh (hi hx) h)
    have hs := copies_eq rh ha hp
    rw [copiesAt, hl.limUnder_eq] at hs
    have hm : (zeroMult z : ℝ) < 2 := by
      rw [← hs,div_lt_iff₀ (point_pos _)]
      exact hu.trans_lt (hn _ hx)
    have h2 : zeroMult z < 2 := by exact_mod_cast hm
    have h1 := multiplicity_pos hz
    omega
  · intro hs
    let I := Set.Icc (point T) 1
    let U : ℕ → Set I := fun n => {x | probe moment x.val n < 2*x.val}
    have ho (n : ℕ) : IsOpen (U n) := by
      have hc : Continuous (fun x : I => probe moment x.val n) := by
        have eq : (fun x : I => probe moment x.val n) =
            fun x : I => ∑' z : NontrivialZero, atom z * (1 - (point z.val.im - x.val)^2)^n :=
          funext fun x => (probe_sum rh x.val n).tsum_eq.symm
        rw [eq]
        refine continuous_tsum (fun _ => by fun_prop) (summable_atom rh) ?_
        intro z x
        obtain ⟨hh,h1⟩ := base_bounds (hi x.property) z.val.im
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (atom_nonneg z) (pow_nonneg hh _))]
        exact mul_le_of_le_one_right (atom_nonneg _) (pow_le_one₀ hh h1)
      exact isOpen_lt hc (by fun_prop : Continuous (fun x : I => 2*x.val))
    have hc : (Set.univ : Set I) ⊆ ⋃ n, U n := by
      intro x _
      have hl := probe_limit rh (hi x.property)
      have hxp := (point_pos T).trans_le x.property.1
      have hu : (∑' z : NontrivialZero, if point z.val.im = x.val then atom z else 0) <
          2*x.val := by
        by_cases he : ∃ z ∈ cutoff T, point z.im = x.val
        · obtain ⟨z,hz,he⟩ := he
          have ha := copies_eq rh (mem_cutoff.mp hz).1 (mem_cutoff.mp hz).2.1
          rw [he,hs z hz,Nat.cast_one,copiesAt,hl.limUnder_eq,div_eq_iff hxp.ne'] at ha
          rw [ha]
          linarith
        · have hz (z : NontrivialZero) : (if point z.val.im = x.val then atom z else 0) = 0 := by
            by_cases hp : 0 < z.val.im
            · have hn : point z.val.im ≠ x.val := fun hy =>
                he ⟨z.val,mem_cutoff.mpr ⟨z.property,hp,
                  (point_iff hT hp).mp (x.property.1.trans_eq hy.symm)⟩,hy⟩
              simp [hn]
            · simp [atom,hp]
          simp_rw [hz]
          rw [tsum_zero]
          positivity
      obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds hu)).exists
      exact Set.mem_iUnion.mpr ⟨n,hn⟩
    have hd : Directed (· ⊆ ·) U := by
      intro m n
      refine ⟨max m n,fun x hx => ?_,fun x hx => ?_⟩
      · exact lt_of_le_of_lt (probe_antitone rh (hi x.property) (le_max_left m n)) hx
      · exact lt_of_le_of_lt (probe_antitone rh (hi x.property) (le_max_right m n)) hx
    obtain ⟨n,hn⟩ := isCompact_univ.elim_directed_cover U ho hc hd
    refine ⟨n, ?_⟩
    intro x hx
    change (⟨x,hx⟩ : I) ∈ U n
    exact hn (Set.mem_univ _)

theorem simple_iff_test (rh : RiemannHypothesis) :
    (∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1) ↔
    ∀ A : ℝ, ∃ T : ℝ, A ≤ T ∧ 0 ≤ T ∧ test moment T := by
  rw [simple_iff_saturated rh]
  constructor
  · intro h A
    obtain ⟨T,hT,ht,hs⟩ := h A
    exact ⟨T,hT,ht,(test_iff rh ht).mpr hs⟩
  · intro h A
    obtain ⟨T,hT,ht,hs⟩ := h A
    exact ⟨T,hT,ht,(test_iff rh ht).mp hs⟩

theorem independent_count (rh : RiemannHypothesis) {T : ℝ} (hT : 0 ≤ T) :
    (distinct moment T : ℝ) = ActualZeroDiscrepancy.smoothCount T +
      ActualZeroDiscrepancy.discrepancy T - correction moment T := by
  rw [distinct_eq rh hT, correction_eq rh hT, count_exact rh hT]


/-- Concrete application of the existing two-zero certificate. This
transfers the known height, without improving that numerical record. -/
theorem two_nodes (rh : RiemannHypothesis) :
    (block moment (224961 / 10000) 2).det ≠ 0 ∧ test moment (224961 / 10000) := by
  have ht : (0 : ℝ) ≤ 224961 / 10000 := by norm_num
  have hs := (saturated_iff rh ht).mpr
    (RiemannResearch.RH.Pareto.GramTransport.simple_through_224961 rh)
  refine ⟨?_,(test_iff rh ht).mpr hs⟩
  obtain ⟨n,hn,hd⟩ := hs
  rw [mass_eq rh ht, (VerticalWindows.count_second rh).2] at hn
  have he : 2 = n := by exact_mod_cast hn
  rwa [he]

theorem independent_bound (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 0 ≤ T →
      |(distinct moment T : ℝ) - ActualZeroDiscrepancy.smoothCount T +
        correction moment T| ≤ C * (1 + Real.log (T + 4)) := by
  obtain ⟨C,hC,h⟩ := global_bound rh
  refine ⟨C,hC,fun T hT => ?_⟩
  rw [distinct_eq rh hT, correction_eq rh hT]
  exact h T hT

/-- info: 'RiemannResearch.Analysis.HankelWindow.independent_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms independent_bound

/-- info: 'RiemannResearch.Analysis.HankelWindow.simple_iff_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms simple_iff_test

/-- info: 'RiemannResearch.Analysis.HankelWindow.two_nodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_nodes

end RiemannResearch.Analysis.HankelWindow
