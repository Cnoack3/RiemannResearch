import RiemannResearch.Analysis.PrimeAiryOrder
import RiemannResearch.Analysis.PrimeAirySchedule
import RiemannResearch.Analysis.PrimeAiryTwoSource
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Simultaneous limit for the KSZ supporting-form update

Minor, Evaluates and the finite-source update are adapted under
Apache-2.0 from Forms.lean, Evaluate.lean and FiniteSources.lean,
AI-generated lattice work prompted by Kołodziejek, Sorensen and Zeng,
https://github.com/EvSorensen/DL-convergence-generalized-lattice-models/tree/73720f858a73670f0093dbc481926fa3c3893da9/Lean/KSZ .
See KSZ-APACHE-LICENSE.md. We use only the support interval of Boundary,
use layer/station coordinates, and center the two-source evolution.
The upstream proofs and the identification of the Airy law are separate.
-/

open Filter Topology TopologicalSpace MeasureTheory ProbabilityTheory Set
noncomputable section
namespace RiemannResearch.Analysis.PrimeAiryLattice
open KSZ KSZ.Model RiemannResearch.Analysis PrimeAiryCorrection

local instance : MetricSpace Kernel := metrizableSpaceMetric Kernel

structure Minor (V : Set ℝ) (r : Rule) (γ u c d : ℝ) : Prop where
  west : 0 ≤ c
  south : 0 ≤ d
  left : c ≤ Real.exp (γ * r.a u)
  right : d ≤ Real.exp (γ * r.b u)
  bulk : ∀ v ∈ V, c + d * Real.exp (γ * v) ≤ Real.exp (γ * r.θ u v)

def Evaluates (V : Set ℝ) (r : Rule) (γ u x y z : ℝ) : Prop :=
  (∀ c d, Minor V r γ u c d → c * x + d * y ≤ z) ∧
  ∃ c d, Minor V r γ u c d ∧ c * x + d * y = z

open scoped Classical in
def Z (r : Rule) (γ : ℝ) (ω : Noise) : Weights :=
  fun k i l j => if Feasible k i l j then Real.exp (γ * raw r ω k i l j) else 0

def mark (ω : Noise) (l j : ℤ) := ω (j,l + 1 - j)

/-- KSZ.Model.evaluation at every predecessor layer and station. -/
def Evaluation (V : Set ℝ) (r : Rule) (γ : ℝ) (ω : Noise) :=
  ∀ l j k i : ℤ, k ≤ l → Evaluates V r γ (mark ω l j)
    (Z r γ ω k i l (j - 1)) (Z r γ ω k i l j) (Z r γ ω k i (l + 1) j)

def centering (b : Scales) (γ : ℝ) (k i l j : ℤ) :=
  Real.exp (-γ * (b.mx * ((j - i : ℤ) : ℝ) + b.my * ((l - j - (k - i) : ℤ) : ℝ)))

def west (b : Scales) (γ c : ℝ) := c * Real.exp (-γ * b.mx)
def south (b : Scales) (γ d : ℝ) := d * Real.exp (-γ * b.my)

variable {V : Set ℝ} {r : Rule} {b : Scales} {γ : ℝ} {ω : Noise}

theorem center_Z (k i l j : ℤ) :
    weight r b γ ω k i l j = centering b γ k i l j * Z r γ ω k i l j := by
  unfold weight Z
  split
  · rw [centering,← Real.exp_add,logScore]
    congr 1
    ring
  · rw [mul_zero]

theorem centered_form (b : Scales) (l j k i : ℤ) (c d : ℝ) :
    west b γ c * weight r b γ ω k i l (j - 1) + south b γ d * weight r b γ ω k i l j =
    centering b γ k i (l + 1) j *
      (c * Z r γ ω k i l (j - 1) + d * Z r γ ω k i l j) := by
  have ex : Real.exp (-γ * b.mx) * centering b γ k i l (j - 1) = centering b γ k i (l + 1) j := by
    unfold centering
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  have ey : Real.exp (-γ * b.my) * centering b γ k i l j = centering b γ k i (l + 1) j := by
    unfold centering
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [center_Z,center_Z,west,south]
  linear_combination c * Z r γ ω k i l (j - 1) * ex + d * Z r γ ω k i l j * ey

theorem Evaluation.center (h : Evaluation V r γ ω) (b : Scales) (l j k i : ℤ) (hk : k ≤ l) :
    let f := fun c d => west b γ c * weight r b γ ω k i l (j - 1) +
      south b γ d * weight r b γ ω k i l j
    (∀ c d, Minor V r γ (mark ω l j) c d → f c d ≤ weight r b γ ω k i (l + 1) j) ∧
    ∃ c d, Minor V r γ (mark ω l j) c d ∧ f c d = weight r b γ ω k i (l + 1) j := by
  dsimp only
  obtain ⟨lo,c,d,m,eq⟩ := h l j k i hk
  constructor
  · intro u v hm
    rw [centered_form,center_Z (k := k) (i := i) (l := l + 1)]
    exact mul_le_mul_of_nonneg_left (lo u v hm) (Real.exp_pos _).le
  · exact ⟨c,d,m,by rw [centered_form,eq,center_Z]⟩

theorem Evaluation.supports (h : Evaluation V r γ ω) (b : Scales) :
    Supports (weight r b γ ω) := by
  intro l j k i hk
  obtain ⟨c,d,m,eq⟩ := (h.center b l j k i hk).2
  exact ⟨west b γ c,south b γ d,mul_nonneg m.west (Real.exp_pos _).le,
    mul_nonneg m.south (Real.exp_pos _).le,eq.symm,
    fun _ _ hl => (h.center b l j _ _ hl).1 c d m⟩

/-- The exact KSZ supremum, with one centering factor per incoming edge. -/
def update (V : Set ℝ) (r : Rule) (b : Scales) (γ u x y : ℝ) :=
  sSup {z : ℝ | ∃ c d, Minor V r γ u c d ∧ west b γ c * x + south b γ d * y = z}

def evolve (V : Set ℝ) (r : Rule) (b : Scales) (γ : ℝ) (ω : Noise)
    (d : ℤ) (q : ℝ) : ℕ → ℤ → ℝ
  | 0,j => (if j = 0 then 1 else 0) + (if j = d then q else 0)
  | l + 1,j => update V r b γ (mark ω l j) (evolve V r b γ ω d q l (j - 1))
      (evolve V r b γ ω d q l j)

theorem sandwich (h : Evaluation V r γ ω) (b : Scales) (d : ℤ) {q : ℝ} (hq : 0 ≤ q)
    (l : ℕ) (j : ℤ) :
    let W := weight r b γ ω
    let U := evolve V r b γ ω d q l j
    max (W 0 0 l j) (q * W 0 d l j) ≤ U ∧ U ≤ W 0 0 l j + q * W 0 d l j := by
  let W := weight r b γ ω
  let U := evolve V r b γ ω d q
  induction l generalizing j with
  | zero =>
    have z (i : ℤ) : W 0 i 0 j = if j = i then 1 else 0 := by
      by_cases e : j = i
      · rw [e,if_pos rfl]; exact weight_self _ _
      · have g : ¬ Feasible 0 i 0 j := by unfold Feasible; omega
        simp [W,weight,g,e]
    change max (W 0 0 0 j) (q * W 0 d 0 j) ≤ evolve V r b γ ω d q 0 j ∧
      evolve V r b γ ω d q 0 j ≤ W 0 0 0 j + q * W 0 d 0 j
    simp only [z,evolve]
    split_ifs <;> simp [hq]
  | succ l ih =>
    let f := fun c t => west b γ c * U l (j - 1) + south b γ t * U l j
    let A := {z : ℝ | ∃ c t, Minor V r γ (mark ω l j) c t ∧ f c t = z}
    let x := W 0 0 (l + 1) j
    let y := W 0 d (l + 1) j
    change max x (q * y) ≤ sSup A ∧ sSup A ≤ x + q * y
    have e := h.center b l j 0 0 (by omega)
    have g := h.center b l j 0 d (by omega)
    have nw (c t) (m : Minor V r γ (mark ω l j) c t) : 0 ≤ west b γ c :=
      mul_nonneg m.west (Real.exp_pos _).le
    have ns (c t) (m : Minor V r γ (mark ω l j) c t) : 0 ≤ south b γ t :=
      mul_nonneg m.south (Real.exp_pos _).le
    have hj (i : ℤ) : max (W 0 0 l i) (q * W 0 d l i) ≤ U l i ∧
        U l i ≤ W 0 0 l i + q * W 0 d l i := ih i
    have upper (z : ℝ) (hz : z ∈ A) : z ≤ x + q * y := by
      obtain ⟨c,t,m,rfl⟩ := hz
      have h₁ := mul_le_mul_of_nonneg_left (hj (j - 1)).2 (nw _ _ m)
      have h₂ := mul_le_mul_of_nonneg_left (hj j).2 (ns _ _ m)
      have h₃ := e.1 c t m
      have h₄ := mul_le_mul_of_nonneg_left (g.1 c t m) hq
      dsimp [x,y,W,f,U] at h₁ h₂ ⊢
      linarith only [h₁,h₂,h₃,h₄]
    have bd : BddAbove A := ⟨_,upper⟩
    obtain ⟨c,t,m,hx⟩ := e.2
    have mem : f c t ∈ A := ⟨c,t,m,rfl⟩
    refine ⟨max_le ?_ ?_,csSup_le ⟨_,mem⟩ upper⟩
    · refine le_trans ?_ (le_csSup bd mem)
      change weight r b γ ω 0 0 (l + 1) j ≤ _
      rw [← hx]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left _ _ |>.trans (hj _).1) (nw _ _ m))
        (mul_le_mul_of_nonneg_left (le_max_left _ _ |>.trans (hj _).1) (ns _ _ m))
    · obtain ⟨c,t,m,hy⟩ := g.2
      have mem' : f c t ∈ A := ⟨c,t,m,rfl⟩
      refine le_trans ?_ (le_csSup bd mem')
      have h₁ := mul_le_mul_of_nonneg_left (le_max_right _ _ |>.trans (hj (j - 1)).1) (nw _ _ m)
      have h₂ := mul_le_mul_of_nonneg_left (le_max_right _ _ |>.trans (hj j).1) (ns _ _ m)
      have h₃ := congrArg (fun z => q * z) hy
      dsimp [x,y,W,f,U] at h₁ h₂ h₃ ⊢
      linarith only [h₁,h₂,h₃]

theorem log_max {X Y z : ℝ} (h : max (Real.exp X) (Real.exp Y) ≤ z ∧
    z ≤ Real.exp X + Real.exp Y) :
    max X Y ≤ Real.log z ∧ Real.log z ≤ max X Y + Real.log 2 := by
  have hp := (Real.exp_pos _).trans_le ((le_max_left _ _).trans h.1)
  constructor
  · rw [Real.le_log_iff_exp_le hp]
    rcases le_total X Y with g | g
    · rw [max_eq_right g]; exact (le_max_right _ _).trans h.1
    · rw [max_eq_left g]; exact (le_max_left _ _).trans h.1
  · rw [Real.log_le_iff_le_exp hp,Real.exp_add,Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    linarith [h.2,Real.exp_le_exp.mpr (le_max_left X Y),Real.exp_le_exp.mpr (le_max_right X Y)]

def value (V : Set ℝ) (r : Rule) (b : Scales) (γ u a : ℝ) (n : ℕ) (d : ℤ)
    (ω : Noise) (z : ℤ) :=
  Real.log (evolve V r b γ ω d (Real.exp (-(a / u))) (n + 1) z)

theorem pair_value (h : Evaluation V r γ ω) (b : Scales) (u a : ℝ) {n : ℕ} {d z : ℤ}
    (h₀ : Feasible 0 0 (layer n) z) (h₁ : Feasible 0 d (layer n) z) :
    PairBound (logScore r b γ ω 0 0 (layer n) z) (logScore r b γ ω 0 d (layer n) z)
      (value V r b γ u a n d ω z) a u := by
  have hs := sandwich h b d (Real.exp_pos (-(a / u))).le (n + 1) z
  unfold layer at h₀ h₁
  simp only [weight,if_pos h₀,if_pos h₁,← Real.exp_add,neg_add_eq_sub] at hs
  exact log_max hs

variable {I : Type} [TopologicalSpace I]

def correction (V : Set ℝ) (r : Rule) (b : Scales) (γ u a : ℝ) (n : ℕ) (d : ℤ)
    (y : C(I, ℝ)) (ω : Noise) : C(I, ℝ) :=
  ⟨fun i => lin (fun z => u * (value V r b γ u a n d ω z - logScore r b γ ω 0 0 (layer n) z))
      (station b n (layer n) (y i)),
    lin_cont (f := fun z _ => u * (value V r b γ u a n d ω z - logScore r b γ ω 0 0 (layer n) z))
      (fun _ => continuous_const) (continuous_const.add (continuous_const.mul y.continuous))⟩

theorem actual_output (h : Evaluation V r γ ω) (b : Scales) (u a : ℝ) (n : ℕ) (d : ℤ)
    (y : C(I, ℝ)) :
    Output r b γ u a n d y ω (correction V r b γ u a n d y ω) :=
  ⟨value V r b γ u a n d ω, fun _ _ => pair_value h b u a, fun _ => rfl⟩

def UpdateMeas (V : Set ℝ) (r : Rule) (b : Scales) (γ : ℝ) :=
  Measurable (fun p : ℝ × ℝ × ℝ => update V r b γ p.1 p.2.1 p.2.2)

theorem evolve_meas (h : UpdateMeas V r b γ) (d : ℤ) (q : ℝ) (n : ℕ) (z : ℤ) :
    Measurable (fun ω => evolve V r b γ ω d q n z) := by
  unfold UpdateMeas at h
  induction n generalizing z with
  | zero => simp only [evolve]; exact measurable_const
  | succ n ih =>
    simp only [evolve]
    exact h.comp ((measurable_pi_apply _).prodMk ((ih _).prodMk (ih _)))

variable [CompactSpace I]
    [SecondCountableTopology C(I, ℝ)] [SecondCountableTopology I] [T2Space I]
    {e : Environment} {P : Law} {m : ℕ → ℕ}

theorem correction_meas (h : UpdateMeas V r b γ) (u a : ℝ) (n : ℕ) (d : ℤ)
    (y : C(I, ℝ)) : Measurable (correction V r b γ u a n d y) := by
  apply (ProbabilityTheory.ContinuousMap.measurable_iff_eval (correction V r b γ u a n d y)).mpr
  intro i
  change Measurable (fun ω => lin
    (fun z => u * (value V r b γ u a n d ω z - logScore r b γ ω 0 0 (layer n) z))
    (station b n (layer n) (y i)))
  refine lin_meas (fun z => measurable_const.mul ((evolve_meas h d _ _ z).log.sub ?_)) _
  exact measurable_const.mul ((height_meas r _ _ _).sub measurable_const)

/-- Main specialization. The only local probability estimates are the
two raw KSZ boxes. The single-source evaluation is used to deduce both
the limiting quadrangle inequality and the finite two-source comparison.
The observable is the centered exponential evolution at the two stated
sources, with the same marks used in the full field. -/
theorem ksz_limit [(P : Measure Kernel).InnerRegularCompactLTTop]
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
    (meas : UpdateMeas V r b γ) (a : ℝ) (y : C(I, ℝ)) {M : ℝ} (hy : ∀ i, |y i| ≤ M) :
    Tendsto (fun n => lawOf (e.law : Measure Noise) ((field_meas r b n).prodMk
      (correction_meas meas (magnify b γ m n) a n (d n) y))) atTop
      (𝓝 (independent (pairLaw P) measurable_fst (continuous_common I a).measurable)) := by
  have pc := eval.mono fun _ h => h.supports b
  exact simultaneous_lattice conv comp D hg (ordered_limit conv hg pc) shift ac hm rate hd
    pc (a := a) (y := y) hy
    (fun n => correction_meas meas (magnify b γ m n) a n (d n) y)
    (Eventually.of_forall fun n => eval.mono fun _ h => actual_output h b _ a n (d n) y)

end RiemannResearch.Analysis.PrimeAiryLattice
