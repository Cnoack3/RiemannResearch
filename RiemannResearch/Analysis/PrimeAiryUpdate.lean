import RiemannResearch.Analysis.PrimeAiryKSZ
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Borel measurability of the KSZ exponential update

The support may be any subset of the real line. If the conditional
increment is continuous on its support for each mark, a countable
dense set suffices to test the minorants. Approximate both coefficients
from below, since the constraints have nonnegative multipliers.
-/

open Filter Topology TopologicalSpace MeasureTheory Set
noncomputable section
namespace RiemannResearch.Analysis.PrimeAiryLattice
open KSZ.Model
variable {V : Set ℝ} {r : Rule} {γ : ℝ}

theorem minor_meas (h : ∀ u, ContinuousOn (r.θ u) V) (γ c d : ℝ) :
    MeasurableSet {u | Minor V r γ u c d} := by
  obtain ⟨A,ha,hd⟩ := TopologicalSpace.exists_countable_dense (↥V)
  let F := {u | 0 ≤ c ∧ 0 ≤ d ∧ c ≤ Real.exp (γ * r.a u) ∧ d ≤ Real.exp (γ * r.b u)}
  let G := fun v : ↥V => {u | c + d * Real.exp (γ * v.val) ≤ Real.exp (γ * r.θ u v.val)}
  have he : {u | Minor V r γ u c d} = F ∩ ⋂ v ∈ A, G v := by
    ext u
    constructor
    · intro hu
      exact ⟨⟨hu.west,hu.south,hu.left,hu.right⟩,mem_iInter₂.mpr fun v _ => hu.bulk v v.property⟩
    · rintro ⟨⟨hc,hd',hl,hr⟩,hg⟩
      refine ⟨hc,hd',hl,hr,?_⟩
      let B := {v : ↥V | c + d * Real.exp (γ * v.val) ≤ Real.exp (γ * r.θ u v.val)}
      have hθ : Continuous (fun v : ↥V => r.θ u v.val) := continuousOn_iff_continuous_domRestrict.mp (h u)
      have hb : IsClosed B := isClosed_le
        (continuous_const.add (continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val))))
        (Real.continuous_exp.comp (continuous_const.mul hθ))
      have sub : A ⊆ B := fun v hv => mem_iInter₂.mp hg v hv
      exact fun v hv => closure_minimal sub hb (hd ⟨v,hv⟩)
  rw [he]
  have hf : MeasurableSet F :=
    (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      ((measurableSet_le measurable_const (measurable_const.mul r.ha).exp).inter
        (measurableSet_le measurable_const (measurable_const.mul r.hb).exp)))
  refine hf.inter (MeasurableSet.biInter ha fun v _ => ?_)
  exact measurableSet_le measurable_const
    (measurable_const.mul (r.hθ.comp (measurable_id.prodMk measurable_const))).exp

def down (x : ℝ) (n : ℕ) := (⌊x * N n⌋₊ : ℝ) / N n

theorem down_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ down x n ∧ down x n ≤ x :=
  ⟨div_nonneg (Nat.cast_nonneg _) (Npos n).le,
   (div_le_iff₀ (Npos n)).mpr (Nat.floor_le (mul_nonneg hx (Npos n).le))⟩

theorem down_limit (x : ℝ) (hx : 0 ≤ x) : Tendsto (down x) atTop (𝓝 x) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) ?_ (tendsto_const_nhds.div_atTop (a := (1 : ℝ)) N_top)
  intro n
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (down_le hx n).2),neg_sub,down]
  have hp := Npos n
  field_simp
  linarith [Nat.lt_floor_add_one (x * N n)]

theorem update_test (b : Scales) (u x y t : ℝ) :
    t < update V r b γ u x y ↔
    ∃ n i j : ℕ,
      let c := (i : ℝ) / N n
      let d := (j : ℝ) / N n
      Minor V r γ u c d ∧ t < west b γ c * x + south b γ d * y := by
  let f (c d : ℝ) := west b γ c * x + south b γ d * y
  let A := {z | ∃ c d, Minor V r γ u c d ∧ f c d = z}
  have h₀ : Minor V r γ u 0 0 :=
    ⟨le_rfl,le_rfl,(Real.exp_pos _).le,(Real.exp_pos _).le,fun v _ => by simp [Real.exp_nonneg]⟩
  have hne : A.Nonempty := ⟨f 0 0,0,0,h₀,rfl⟩
  have hbd : BddAbove A := by
    refine ⟨west b γ (Real.exp (γ * r.a u)) * |x| +
      south b γ (Real.exp (γ * r.b u)) * |y|,?_⟩
    rintro _ ⟨c,d,m,rfl⟩
    have hc : 0 ≤ west b γ c := mul_nonneg m.west (Real.exp_pos _).le
    have hd : 0 ≤ south b γ d := mul_nonneg m.south (Real.exp_pos _).le
    exact add_le_add
      ((mul_le_mul_of_nonneg_left (le_abs_self _) hc).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right m.left (Real.exp_pos _).le) (abs_nonneg _)))
      ((mul_le_mul_of_nonneg_left (le_abs_self _) hd).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right m.right (Real.exp_pos _).le) (abs_nonneg _)))
  change t < sSup A ↔ _
  constructor
  · intro h
    obtain ⟨_,⟨c,d,m,rfl⟩,ht⟩ := exists_lt_of_lt_csSup hne h
    have hf : Tendsto (fun n => f (down c n) (down d n)) atTop (𝓝 (f c d)) :=
      (((down_limit _ m.west).mul_const _).mul_const _).add
        (((down_limit _ m.south).mul_const _).mul_const _)
    obtain ⟨n,hn⟩ := (hf.eventually (lt_mem_nhds ht)).exists
    obtain ⟨hc,hc'⟩ := down_le m.west n
    obtain ⟨hd,hd'⟩ := down_le m.south n
    refine ⟨n,⌊c * N n⌋₊,⌊d * N n⌋₊,⟨hc,hd,hc'.trans m.left,hd'.trans m.right,?_⟩,hn⟩
    intro v hv
    exact (add_le_add hc' (mul_le_mul_of_nonneg_right hd' (Real.exp_pos _).le)).trans (m.bulk v hv)
  · rintro ⟨n,i,j,m,h⟩
    exact h.trans_le (le_csSup hbd ⟨_,_,m,rfl⟩)

theorem update_meas (h : ∀ u, ContinuousOn (r.θ u) V) (b : Scales) (γ : ℝ) :
    UpdateMeas V r b γ := by
  unfold UpdateMeas
  apply measurable_of_Ioi
  intro t
  let E (n i j : ℕ) := {p : ℝ × ℝ × ℝ | Minor V r γ p.1 ((i : ℝ) / N n) ((j : ℝ) / N n) ∧
    t < west b γ ((i : ℝ) / N n) * p.2.1 + south b γ ((j : ℝ) / N n) * p.2.2}
  have he : (fun p : ℝ × ℝ × ℝ => update V r b γ p.1 p.2.1 p.2.2) ⁻¹' Ioi t =
      ⋃ n, ⋃ i, ⋃ j, E n i j := by
    ext p
    simp only [mem_preimage,mem_Ioi,update_test,mem_iUnion,E,mem_ofPred_eq]
  rw [he]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun i =>
    MeasurableSet.iUnion fun j => ?_
  exact (measurable_fst (minor_meas h γ _ _)).inter
    (measurableSet_lt measurable_const ((measurable_const.mul measurable_snd.fst).add
      (measurable_const.mul measurable_snd.snd)))

open KSZ RiemannResearch.Analysis PrimeAiryCorrection
local instance : MetricSpace Kernel := metrizableSpaceMetric Kernel
variable {b : Scales} {I : Type} [TopologicalSpace I] [CompactSpace I]
    [SecondCountableTopology C(I, ℝ)] [SecondCountableTopology I] [T2Space I]
    {e : Environment} {P : Law} {m : ℕ → ℕ}

/-- Continuous support version. No measurability of the supremum over
admissible forms, geometric schedule or path-law input is needed. -/
theorem ksz_continuous_limit [(P : Measure Kernel).InnerRegularCompactLTTop]
    (conv : Tendsto (laws r b e) atTop (𝓝 P))
    (comp : ∀ᵐ K ∂(P : Measure Kernel), Composes K)
    (D : LAT11 r e b) {γ : ℝ} (hg : 0 < γ)
    (shift : ∀ K : ℝ, 0 ≤ K → MeasurePreserving (shear (2 * K))
      (sheetLaw P : Measure Sheet) (sheetLaw P : Measure Sheet))
    (ac : (sheetLaw P : Measure Sheet).map pinned ≪ PrimeAiryBrownian.W)
    (hm : Tendsto m atTop atTop)
    (rate : Tendsto (fun n => (m n : ℝ) / N n ^ (2 / 3 : ℝ)) atTop (𝓝 0))
    {d : ℕ → ℤ} (hd : ∀ᶠ n in atTop, |(d n : ℝ) - space b n / m n| ≤ 1)
    (eval : ∀ᵐ ω ∂(e.law : Measure Noise), Evaluation V r γ ω)
    (hc : ∀ u, ContinuousOn (r.θ u) V) (a : ℝ) (y : C(I, ℝ)) {M : ℝ} (hy : ∀ i, |y i| ≤ M) :
    Tendsto (fun n => lawOf (e.law : Measure Noise) ((field_meas r b n).prodMk
      (correction_meas (update_meas hc b γ) (magnify b γ m n) a n (d n) y))) atTop
      (𝓝 (independent (pairLaw P) measurable_fst (continuous_common I a).measurable)) :=
  ksz_limit conv comp D hg shift ac hm rate hd eval (update_meas hc b γ) a y hy

end RiemannResearch.Analysis.PrimeAiryLattice
