import RiemannResearch.Analysis.HankelMultiplicity
import RiemannResearch.Analysis.HankelWindow
import RiemannResearch.Analysis.HankelDistinctCount
import RiemannResearch.Analysis.VerticalWindowWitness
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# One scalar from the original moments

The difference kernel is (1 - (X-Y)^2/4)^n. Subtract one copy of the
diagonal, not the entire diagonal. A double zero at the cutoff contributes
at least 2 x(T)^2, already at every finite stage.
-/

noncomputable section
open Filter Zeta23 LiCriterion
open scoped Topology
namespace RiemannResearch.Analysis.HankelWindow
open ActualZeroOrdinate

def row (b : ℕ → ℝ) (x : ℝ) : ℕ → ℕ → ℝ
  | 0, l => b l
  | n+1, l => row b x n l -
      (x^2 * row b x n l - 2*x * row b x n (l+1) + row b x n (l+2))/4

def pairMoment (b : ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, k, l => b k * b l
  | n+1, k, l => pairMoment b n k l -
      (pairMoment b n (k+2) l - 2 * pairMoment b n (k+1) (l+1) +
       pairMoment b n k (l+2))/4

def energy (b : ℕ → ℝ) (n : ℕ) := pairMoment b n 0 0 - b 1

def node (z : NontrivialZero) := point z.val.im

def kernel (x y : ℝ) := 1 - (x-y)^2/4

theorem kernel_bounds (z w : NontrivialZero) :
    kernel (node z) (node w) ∈ Set.Icc (0 : ℝ) 1 := by
  have h : -1 ≤ node z - node w ∧ node z - node w ≤ 1 := by
    unfold node
    constructor <;> linarith [point_le z.val.im,point_le w.val.im,point_pos z.val.im,
      point_pos w.val.im]
  unfold kernel
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr h.1)]
  · linarith [sq_nonneg (node z - node w)]

theorem row_sum (rh : RiemannHypothesis) (x : ℝ) (n l : ℕ) :
    HasSum (fun w : NontrivialZero => term l w * kernel x (node w) ^ n)
      (row moment x n l) := by
  induction n generalizing l with
  | zero => simpa [row] using moment_sum rh l
  | succ n ih =>
    rw [row, div_eq_mul_inv]
    refine ((ih l).sub (((((ih l).mul_left (x^2)).sub
      ((ih (l+1)).mul_left (2*x))).add (ih (l+2))).mul_right (4:ℝ)⁻¹)).congr_fun ?_
    intro w
    simp only [term, node, pow_succ]
    unfold kernel
    ring

theorem pair_sum (rh : RiemannHypothesis) (n k l : ℕ) :
    HasSum (fun z : NontrivialZero => term k z * row moment (node z) n l)
      (pairMoment moment n k l) := by
  induction n generalizing k l with
  | zero => simpa only [pairMoment,row] using (moment_sum rh k).mul_right (moment l)
  | succ n ih =>
    rw [pairMoment, div_eq_mul_inv]
    refine ((ih k l).sub ((((ih (k+2) l).sub
      ((ih (k+1) (l+1)).mul_left 2)).add (ih k (l+2))).mul_right (4:ℝ)⁻¹)).congr_fun ?_
    intro z
    simp only [row, term, node, pow_add]
    ring

theorem row_zero_sum (rh : RiemannHypothesis) (z : NontrivialZero) (n : ℕ) :
    HasSum (fun w : NontrivialZero => atom w * kernel (node z) (node w)^n)
      (row moment (node z) n 0) := by
  simpa only [term,pow_zero,mul_one] using row_sum rh (node z) n 0

theorem row_bounds (rh : RiemannHypothesis) (n : ℕ) (z : NontrivialZero) :
    atom z ≤ row moment (node z) n 0 ∧ row moment (node z) n 0 ≤ moment 0 := by
  have h := row_zero_sum rh z n
  rw [← h.tsum_eq]
  constructor
  · have ha := h.summable.le_tsum z (fun w _ =>
      mul_nonneg (atom_nonneg w) (pow_nonneg (kernel_bounds z w).1 n))
    simpa [kernel] using ha
  · have h0 : HasSum atom (moment 0) := by
      apply (moment_sum rh 0).congr_fun
      intro w
      simp [term]
    rw [← h0.tsum_eq]
    exact h.summable.tsum_le_tsum (fun w => mul_le_of_le_one_right (atom_nonneg w)
      (pow_le_one₀ (kernel_bounds z w).1 (kernel_bounds z w).2)) (summable_atom rh)

def charge (n : ℕ) (z : NontrivialZero) :=
  atom z * (row moment (node z) n 0 - node z)

theorem energy_sum (rh : RiemannHypothesis) (n : ℕ) :
    HasSum (charge n) (energy moment n) := by
  refine ((pair_sum rh n 0 0).sub (moment_sum rh 1)).congr_fun ?_
  intro z
  simp [term,node,charge,mul_sub]

theorem atom_ge {z : NontrivialZero} (hz : 0 < z.val.im) : node z ≤ atom z := by
  have hm : (1 : ℝ) ≤ zeroMult z.val := by exact_mod_cast zetaSeam.one_le_mult z.val z.property
  rw [atom,if_pos hz]
  exact le_mul_of_one_le_left (point_pos _).le hm

theorem charge_nonneg (rh : RiemannHypothesis) (n : ℕ) (z : NontrivialZero) :
    0 ≤ charge n z := by
  by_cases h : 0 < z.val.im
  · exact mul_nonneg (atom_nonneg _) (sub_nonneg.mpr
      ((atom_ge h).trans (row_bounds rh n z).1))
  · simp [charge,atom,h]

theorem energy_nonneg (rh : RiemannHypothesis) (n : ℕ) : 0 ≤ energy moment n := by
  rw [← (energy_sum rh n).tsum_eq]
  exact tsum_nonneg (charge_nonneg rh n)

theorem energy_anti (rh : RiemannHypothesis) : Antitone (energy moment) := by
  intro n m hnm
  rw [← (energy_sum rh m).tsum_eq, ← (energy_sum rh n).tsum_eq]
  refine (energy_sum rh m).summable.tsum_le_tsum (fun z => ?_) (energy_sum rh n).summable
  apply mul_le_mul_of_nonneg_left _ (atom_nonneg z)
  exact sub_le_sub (by
    rw [← (row_zero_sum rh z m).tsum_eq, ← (row_zero_sum rh z n).tsum_eq]
    exact (row_zero_sum rh z m).summable.tsum_le_tsum (fun w => mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (kernel_bounds z w).1 (kernel_bounds z w).2 hnm)
        (atom_nonneg w)) (row_zero_sum rh z n).summable) le_rfl

theorem row_limit (rh : RiemannHypothesis) (z : NontrivialZero) (hp : 0 < z.val.im) :
    Tendsto (fun n => row moment (node z) n 0) atTop (𝓝 (atom z)) := by
  have he : (∑' w : NontrivialZero, if node w = node z then atom w else 0) = atom z := by
    have hv := copies_eq rh z.property hp
    have hu := probe_limit rh (x := node z) ⟨(point_pos _).le,point_le _⟩
    change copiesAt moment (node z) = _ at hv
    rw [copiesAt, hu.limUnder_eq, div_eq_iff (show node z ≠ 0 from (point_pos z.val.im).ne')] at hv
    rw [atom,if_pos hp]
    exact hv
  rw [← he]
  have hh : Tendsto (fun n : ℕ => ∑' w : NontrivialZero, atom w *
      kernel (node z) (node w)^n) atTop
      (𝓝 (∑' w : NontrivialZero, if node w = node z then atom w else 0)) := by
    apply tendsto_tsum_of_dominated_convergence (summable_atom rh)
    · intro w
      by_cases hn : node w = node z
      · simp [hn,kernel]
      · have hlt : kernel (node z) (node w) < 1 := by
          unfold kernel
          linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hn))]
        simpa only [if_neg hn,mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (kernel_bounds z w).1 hlt).const_mul (atom w)
    · filter_upwards with n w
      obtain ⟨ha,hb⟩ := kernel_bounds z w
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (atom_nonneg w) (pow_nonneg ha n))]
      exact mul_le_of_le_one_right (atom_nonneg _) (pow_le_one₀ ha hb)
  exact hh.congr' (Eventually.of_forall fun n => (row_zero_sum rh z n).tsum_eq)

def repeated (z : NontrivialZero) := atom z * (atom z - node z)

theorem repeated_nonneg (z : NontrivialZero) : 0 ≤ repeated z := by
  by_cases hz : 0 < z.val.im
  · exact mul_nonneg (atom_nonneg z) (sub_nonneg.mpr (atom_ge hz))
  · simp [repeated,atom,hz]

theorem repeated_le (rh : RiemannHypothesis) (n : ℕ) (z : NontrivialZero) :
    repeated z ≤ charge n z :=
  mul_le_mul_of_nonneg_left (sub_le_sub (row_bounds rh n z).1 le_rfl) (atom_nonneg _)

theorem repeated_sum (rh : RiemannHypothesis) : Summable repeated :=
  Summable.of_nonneg_of_le repeated_nonneg (repeated_le rh 0) (energy_sum rh 0).summable

theorem energy_limit (rh : RiemannHypothesis) :
    Tendsto (energy moment) atTop (𝓝 (∑' z, repeated z)) := by
  have ht : Tendsto (fun n => ∑' z, charge n z) atTop (𝓝 (∑' z, repeated z)) := by
    apply tendsto_tsum_of_dominated_convergence (energy_sum rh 0).summable
    · intro z
      by_cases hp : 0 < z.val.im
      · exact ((row_limit rh z hp).sub_const (node z)).const_mul (atom z)
      · simp [charge,repeated,atom,hp]
    · filter_upwards with n z
      rw [Real.norm_eq_abs,abs_of_nonneg (charge_nonneg rh _ _)]
      apply mul_le_mul_of_nonneg_left _ (atom_nonneg z)
      simpa [row] using sub_le_sub (row_bounds rh n z).2 (le_refl (node z))
  exact ht.congr' (Eventually.of_forall fun n => (energy_sum rh n).tsum_eq)

/-- A single extra copy forces a uniform, sharp lower bound. -/
theorem multiple_floor (rh : RiemannHypothesis) {T : ℝ} (hT : 0 ≤ T)
    {u : ℂ} (hu : u ∈ cutoff T) (hm : zeroMult u ≠ 1) (n : ℕ) :
    2 * point T ^ 2 ≤ energy moment n := by
  obtain ⟨ha,hp,ht⟩ := mem_cutoff.mp hu
  let z : NontrivialZero := ⟨u,ha⟩
  have hm' : (2:ℝ) ≤ zeroMult u := by
    have he : 1 ≤ zeroMult u := zetaSeam.one_le_mult u ha
    exact_mod_cast (show 2 ≤ zeroMult u by omega)
  have h1 : point T ≤ node z := (point_iff hT hp).mpr ht
  have h2 : 2 * node z ≤ atom z := by
    simp only [z,atom,hp,if_true,node]
    exact mul_le_mul_of_nonneg_right hm' (point_pos _).le
  calc
    2 * point T ^ 2 = (2 * point T) * point T := by ring
    _ ≤ repeated z := mul_le_mul (show 2 * point T ≤ atom z by linarith)
      (show point T ≤ atom z - node z by linarith) (point_pos _).le (atom_nonneg _)
    _ ≤ charge n z := repeated_le rh n z
    _ ≤ energy moment n := by
      rw [← (energy_sum rh n).tsum_eq]
      exact (energy_sum rh n).summable.le_tsum z (fun w _ => charge_nonneg rh n w)

theorem energy_test (rh : RiemannHypothesis) {T : ℝ} (hT : 0 ≤ T)
    {n : ℕ} (h : energy moment n < 2 * point T ^ 2) : test moment T := by
  rw [test_iff rh hT,saturated_iff rh hT]
  intro u hu
  by_contra hm
  exact h.not_ge (multiple_floor rh hT hu hm n)

theorem energy_iff_simple (rh : RiemannHypothesis) :
    Tendsto (energy moment) atTop (𝓝 0) ↔
      ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1 := by
  constructor
  · intro he
    apply (simple_iff_test rh).mpr
    intro A
    let T := max A 0
    have ht : 0 < 2 * point T ^ 2 := by have := point_pos T; positivity
    obtain ⟨n,hn⟩ := (he.eventually (gt_mem_nhds ht)).exists
    exact ⟨T,le_max_left _ _,le_max_right _ _,energy_test rh (le_max_right _ _) hn⟩
  · intro hs
    have h : repeated = fun _ => 0 := by
      funext z
      by_cases hp : 0 < z.val.im <;> simp [repeated,node,atom,hp,hs z.val z.property]
    simpa only [h,tsum_zero] using energy_limit rh

theorem test_through_2583 (rh : RiemannHypothesis) :
    test moment (2583 / 100) := by
  have h : (0 : ℝ) ≤ 2583 / 100 := by norm_num
  rw [test_iff rh h,saturated_iff rh h]
  exact VerticalWindows.simple_through_2583 rh

/-- info: 'RiemannResearch.Analysis.HankelWindow.energy_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms energy_limit

/-- info: 'RiemannResearch.Analysis.HankelWindow.energy_iff_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms energy_iff_simple

/-- info: 'RiemannResearch.Analysis.HankelWindow.test_through_2583' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms test_through_2583

end RiemannResearch.Analysis.HankelWindow
