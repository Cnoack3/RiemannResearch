import RiemannResearch.Analysis.FiniteWienerStack
import RiemannResearch.Analysis.FinitePassageConcatenation
import RiemannResearch.Analysis.BrownianFiniteCrossing
import RiemannResearch.Analysis.BrownianPassageBridgeTail
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A positive lower bound for finite Wiener passage barriers

On each short clock interval ask for a nonpositive net increment and for
oscillation about the starting value at most four standard deviations.
The former condition prevents the errors from accumulating across cells.
Use disjoint increments within each row and product independence across rows.
This is a sufficient event, with no eigenvalue or Airy-process input.
-/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
open RiemannResearch.Analysis.BrownianFiniteCrossing
namespace RiemannResearch.Analysis.PrimePhasePassage.FiniteStack

variable {c : ℝ≥0} (d : ℕ → Iic c)

/-- Read only countably many coordinates, for measurability on a product. -/
def oneCell (d : ℕ → Iic c) : Set (Iic c → ℝ) :=
  {f | f ⟨c,Set.mem_Iic.mpr le_rfl⟩ ≤ f ⟨0,Set.mem_Iic.mpr (show (0:ℝ≥0) ≤ c by exact bot_le)⟩ ∧
        ∀ k, |f (d k) - f ⟨0,Set.mem_Iic.mpr (show (0:ℝ≥0) ≤ c by exact bot_le)⟩| ≤ 4 * Real.sqrt c}

def pastCell (c : ℝ≥0) (w : ℝ≥0 → ℝ) (t : Iic c) := w t.val
def afterCell (c : ℝ≥0) (w : ℝ≥0 → ℝ) (t : ℝ≥0) := w (c + t) - w c

def descendingCells (d : ℕ → Iic c) : ℕ → Set (ℝ≥0 → ℝ)
  | 0 => univ
  | n + 1 => pastCell c ⁻¹' oneCell d ∩ afterCell c ⁻¹' descendingCells d n

theorem oneCell_meas : MeasurableSet (oneCell d) := by
  simp only [oneCell, Set.ofPred_and, Set.ofPred_forall]
  refine MeasurableSet.inter ?_ (MeasurableSet.iInter fun k => ?_)
  · exact measurableSet_le (by fun_prop) (by fun_prop)
  · exact measurableSet_le (by fun_prop) measurable_const

theorem descendingCells_meas (n : ℕ) : MeasurableSet (descendingCells d n) := by
  induction n with
  | zero => exact MeasurableSet.univ
  | succ n ih =>
    have hm : Measurable (pastCell c) := measurable_pi_lambda _ fun t => measurable_pi_apply _
    have hn : Measurable (afterCell c) := measurable_pi_lambda _ fun t =>
      (measurable_pi_apply _).sub (measurable_pi_apply _)
    exact (hm (oneCell_meas d)).inter (hn ih)

private theorem exp_cell_price : 4 * Real.exp (1 / 2 - 4) ≤ 1 / 4 := by
  have ha := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7 / 16 + 1)
    (Real.add_one_le_exp (7 / 16)) 8
  rw [← Real.exp_nat_mul, show ((8 : ℕ) : ℝ) * (7 / 16) = 7 / 2 by norm_num] at ha
  have hb : 16 ≤ Real.exp (7 / 2) := le_trans (by norm_num) ha
  rw [show (1 / 2 - 4 : ℝ) = -(7 / 2) by norm_num,Real.exp_neg,← div_eq_mul_inv,
    div_le_div_iff₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 4)]
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

theorem oneCell_lower (hc : c ≠ 0) (hB : IsBrownianReal B μ) :
    (1 : ℝ) / 4 ≤ μ.real {ω | pastCell c (fun t => B t ω) ∈ oneCell d} := by
  let X := fun t ω => (Real.sqrt (c:ℝ))⁻¹ * (B (0 + c * t) ω - B 0 ω)
  have hX : IsBrownianReal X μ := (hB.shift 0).smul hc
  have hp : 0 < Real.sqrt (c:ℝ) := by positivity
  have hhalf : 1 / 2 ≤ μ.real {ω | 0 ≤ (-X) 1 ω} := by
    have h := hX.neg.hasLaw_eval 1
    change 1 / 2 ≤ μ.real ((-X) 1 ⁻¹' Ici 0)
    rw [← map_measureReal_apply_of_aemeasurable h.aemeasurable measurableSet_Ici,h.map_eq]
    exact gaussian_nonnegative_half _
  have hs : {ω | 0 ≤ (-X) 1 ω} ⊆ {ω | pastCell c (fun t => B t ω) ∈ oneCell d} ∪
      absoluteClockEvent X 4 := by
    intro ω hw
    by_cases h : ω ∈ absoluteClockEvent X 4
    · exact Or.inr h
    left
    constructor
    · change 0 ≤ - (X 1 ω) at hw
      simp only [X,zero_add,mul_one,neg_nonneg] at hw
      exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hw (inv_pos.mpr hp))
    · intro k
      have hv : (d k).val / c ≤ 1 := (div_le_one (pos_of_ne_zero hc)).mpr (d k).property
      have he : |X ((d k).val / c) ω| ≤ 4 :=
        le_of_not_gt fun hu => h ⟨_,hv,hu⟩
      simp only [X,zero_add,mul_div_cancel₀ _ hc,abs_mul,abs_of_pos (inv_pos.mpr hp)] at he
      rw [inv_mul_le_iff₀ hp, mul_comm] at he
      exact he
  have hbad := (brownian_absolute_clock hX 4).trans exp_cell_price
  linarith only [hhalf.trans ((measureReal_mono hs).trans (measureReal_union_le _ _)),hbad]

theorem descendingCells_lower (hc : c ≠ 0) (hB : IsBrownianReal B μ) (n : ℕ) :
    (1 / 4 : ℝ) ^ n ≤ μ.real {ω | (fun t => B t ω) ∈ descendingCells d n} := by
  induction n generalizing B with
  | zero => simp [descendingCells, probReal_univ]
  | succ n ih =>
    let X := fun ω (t : Iic c) => B t.val ω
    let Y := fun ω (t : ℝ≥0) => B (c + t) ω - B c ω
    have hind : IndepFun X Y μ := (hB.indepFun_shift c).symm
    change (1 / 4 : ℝ) ^ (n + 1) ≤ μ.real (X ⁻¹' oneCell d ∩ Y ⁻¹' descendingCells d n)
    rw [Measure.real, hind.measure_inter_preimage_eq_mul _ _ (oneCell_meas d)
      (descendingCells_meas d n), ENNReal.toReal_mul, pow_succ']
    exact mul_le_mul (oneCell_lower d hc hB) (ih (hB.shift c))
      (by positivity) ENNReal.toReal_nonneg

theorem descendingCells_at {n i : ℕ} (hi : i < n) {w : ℝ≥0 → ℝ}
    (hw : w ∈ descendingCells d n) :
    w ((i + 1 : ℕ) * c) ≤ w (i * c) ∧
      ∀ k, |w (i * c + (d k).val) - w (i * c)| ≤ 4 * Real.sqrt c := by
  induction n generalizing w i with
  | zero => omega
  | succ n ih =>
    obtain ⟨h₀,h₁⟩ := (show pastCell c w ∈ oneCell d ∧
      afterCell c w ∈ descendingCells d n from hw)
    cases i with
    | zero =>
      change w c ≤ w 0 ∧ ∀ k, |w (d k).val - w 0| ≤ 4 * Real.sqrt c at h₀
      simpa using h₀
    | succ i =>
      have h := ih (Nat.lt_of_succ_lt_succ hi) h₁
      have e (j : ℕ) : ((j + 1 : ℕ) : ℝ≥0) * c = c + j * c := by push_cast; ring
      simp only [afterCell, sub_le_sub_iff_right, sub_sub_sub_cancel_right,
        ← add_assoc] at h
      rw [e (i + 1), e i]
      rw [e i] at h
      exact h

theorem cell_path_bounds (hd : DenseRange d) {n i : ℕ} (hi : i < n) {w : Row}
    (hw : (fun t => w t) ∈ descendingCells d n) (t : ℝ≥0) (ht : t ≤ c) :
    |w (i * c + t) - w (i * c)| ≤ 4 * Real.sqrt c := by
  have h := (descendingCells_at d hi hw).2
  exact isClosed_property (p := fun x : Iic c =>
      |w (i * c + x.val) - w (i * c)| ≤ 4 * Real.sqrt c)
    hd (isClosed_le (by fun_prop) continuous_const) h ⟨t,ht⟩

def stackedCells (d : ℕ → Iic c) (n r : ℕ) : Set Stack :=
  ⋂ j ∈ Finset.range r, {ω | (fun t => ω j t) ∈ descendingCells d n}

/-- Tensorize only after the per-row estimate. -/
theorem stackedCells_lower (hc : c ≠ 0) (n r : ℕ) :
    (1 / 4 : ℝ) ^ (n * r) ≤ law.real (stackedCells d n r) := by
  let F : Set Row := {w | (fun t => w t) ∈ descendingCells d n}
  have hf : MeasurableSet F := (measurable_pi_lambda
    (fun w : Row => fun t => w t) fun t => (continuous_eval_const t).measurable)
      (descendingCells_meas d n)
  have he := iIndepFun_iff_measure_inter_preimage_eq_mul.mp iid_rows (Finset.range r)
    (sets := fun _ => F) (fun _ _ => hf)
  unfold stackedCells Measure.real
  rw [show (⋂ j ∈ Finset.range r, {ω : Stack | (fun t => ω j t) ∈ descendingCells d n}) =
      ⋂ j ∈ Finset.range r, (fun ω : Stack => ω j) ⁻¹' F from rfl,
    he, ENNReal.toReal_prod, pow_mul]
  calc
    _ = ∏ _j ∈ Finset.range r, (1 / 4 : ℝ) ^ n := by simp
    _ ≤ _ := Finset.prod_le_prod (by intros; positivity) (fun j _ =>
      descendingCells_lower d hc (brownian_row j) n)

/-- Each complete cell has nonpositive gain. Only the initial and final
partial cells can contribute to a positive increment. -/
theorem descending_gain (hd : DenseRange d) (hc : 0 < c) {n : ℕ} {w : Row}
    (hw : (fun t => w t) ∈ descendingCells d n) {a b : ℝ≥0} (hab : a ≤ b)
    (hend : b < (n : ℝ≥0) * c) :
    w b - w a ≤ 8 * Real.sqrt c := by
  let idx (t : ℝ≥0) := ⌊t / c⌋₊
  have hij : idx a ≤ idx b := Nat.floor_mono (div_le_div_of_nonneg_right hab hc.le)
  have hj : idx b < n := (Nat.floor_lt (by positivity : 0 ≤ b / c)).mpr
    ((div_lt_iff₀ hc).mpr hend)
  have part (t : ℝ≥0) (ht : idx t < n) :
      |w t - w ((idx t : ℝ≥0) * c)| ≤ 4 * Real.sqrt c := by
    have h₁ : (idx t : ℝ≥0) * c ≤ t := (le_div_iff₀ hc).mp (Nat.floor_le (by positivity))
    have h₂ : t < ((idx t : ℝ≥0) + 1) * c := (div_lt_iff₀ hc).mp (Nat.lt_floor_add_one _)
    have hs : t - (idx t : ℝ≥0) * c ≤ c := by
      rw [tsub_le_iff_right, add_comm]
      simpa only [add_mul,one_mul] using h₂.le
    have hh := cell_path_bounds d hd ht hw _ hs
    rwa [add_tsub_cancel_of_le h₁] at hh
  have descend (j : ℕ) (h₁ : idx a ≤ j) (h₂ : j ≤ idx b) :
      w (j * c) ≤ w (idx a * c) := by
    induction j, h₁ using Nat.le_induction with
    | base => exact le_rfl
    | succ j h ih =>
      exact (descendingCells_at d (show j < n by omega) hw).1.trans (ih (by omega))
  linarith only [(abs_le.mp (part b hj)).2, (abs_le.mp (part a (hij.trans_lt hj))).1,
    descend _ hij le_rfl]

theorem descending_block (hd : DenseRange d) (hc : 0 < c) {n r : ℕ} (hr : 0 < r)
    {ω : Stack} (hw : ω ∈ stackedCells d n r) {t : ℝ} (ht : 0 ≤ t)
    (hend : t.toNNReal < (n : ℝ≥0) * c) :
    block 0 r 0 t ω ≤ (r : ℝ) * (8 * Real.sqrt c) := by
  obtain ⟨u,⟨_,hv,hmono⟩,hopt⟩ :=
    optimal_schedule (afterRows (rows ω) 0) (fun i => rows_cont ω _) hr ht
  unfold block
  rw [hopt,reward]
  calc
    _ ≤ ∑ _j ∈ Finset.range r, 8 * Real.sqrt c := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      have hh := mem_iInter₂.mp hw j hj
      simp only [afterRows, zero_add, rows]
      exact descending_gain d hd hc (w := ω j) hh
        (Real.toNNReal_mono (hmono j (j + 1) (by omega) (by omega)))
        ((Real.toNNReal_mono ((hmono (j + 1) r (by omega) le_rfl).trans hv.le)).trans_lt hend)
    _ = _ := by simp

/-- A simultaneous floor at every endpoint in [0,3]. -/
theorem low_passage_probability {r : ℕ} (hr : 0 < r) :
    (1 / 4 : ℝ) ^ ((192 * r + 1) * r) ≤
      law.real {ω | ∀ t ∈ Icc (0 : ℝ) 3, block 0 r 0 t ω ≤ Real.sqrt r} := by
  let c : ℝ≥0 := 1 / (64 * r)
  have hc : 0 < c := by unfold c; positivity
  let _ : Nonempty (Iic c) := ⟨⟨c,Set.mem_Iic.mpr le_rfl⟩⟩
  obtain ⟨v,hv⟩ := TopologicalSpace.exists_dense_seq (Iic c)
  have ht : 3 < ((192 * r + 1 : ℕ) : ℝ≥0) * c := by
    unfold c
    rw [← mul_div_assoc,lt_div_iff₀ (by positivity)]
    push_cast
    have he : (3 : ℝ≥0) * (64 * r) = 192 * r := by ring
    rw [he,mul_one]
    exact lt_add_one _
  have hsq : (r : ℝ) * (8 * Real.sqrt c) = Real.sqrt r := by
    have hr' : (0 : ℝ) < r := by positivity
    unfold c
    push_cast
    rw [Real.sqrt_div (by norm_num),Real.sqrt_mul (by norm_num),Real.sqrt_one,
      show Real.sqrt 64 = 8 by norm_num]
    field_simp
    <;> simp [Real.sq_sqrt hr'.le]
  refine (stackedCells_lower v hc.ne' (192 * r + 1) r).trans (measureReal_mono ?_)
  intro ω hω t ht'
  have hle : t.toNNReal ≤ 3 := by
    apply NNReal.coe_le_coe.mp
    rw [Real.coe_toNNReal _ ht'.1]
    simpa using ht'.2
  exact (descending_block v hv hc hr hω ht'.1 (hle.trans_lt ht)).trans_eq hsq

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.FiniteStack.oneCell_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms oneCell_lower
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.FiniteStack.descendingCells_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms descendingCells_lower
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.FiniteStack.low_passage_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms low_passage_probability

end RiemannResearch.Analysis.PrimePhasePassage.FiniteStack
