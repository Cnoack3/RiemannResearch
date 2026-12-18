import RiemannResearch.Analysis.PrimeAiryCorrection
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

open Filter MeasureTheory Set Topology
open scoped Real
noncomputable section

open scoped BoundedContinuousFunction

/-!
# Early cuts and simultaneous two-source scaling

Transfer lemmas for the prime-phase lattice application in KPZ Lattice
Paths. The maximum of nonnegative linear forms is from §3.1 of the
lattice manuscript, revision 73720f85, prompted by Kołodziejek, Sorensen
and Zeng (https://github.com/EvSorensen/DL-convergence-generalized-lattice-models).
No backward stationary law is needed. The hypotheses describing short
slabs, localization probabilities and their couplings are separate from
the deterministic estimates and the weak convergence argument.
-/

namespace RiemannResearch.Analysis.PrimeAiryCut

/-- Every term is a raw score times the polymer exponent. The form
frozen for B keeps at least half of its mass on s. Evaluating this
form at A gives a lower bound for the fully optimized A output. -/
def Retains {ι : Type*} (s : Finset ι) (B A : ι → ℝ) (Y X : ℝ) : Prop :=
  ∃ w : ι → ℝ, (∀ z ∈ s, 0 ≤ w z) ∧
    Real.exp Y ≤ 2 * ∑ z ∈ s, w z * Real.exp (B z) ∧
    (∑ z ∈ s, w z * Real.exp (A z)) ≤ Real.exp X

theorem cut_upper {ι : Type*} {s : Finset ι} {A B : ι → ℝ} {X Y u : ℝ}
    (h : Retains s B A Y X) (hu : ∀ z ∈ s, B z - A z ≤ u) :
    Y - X ≤ u + Real.log 2 := by
  obtain ⟨w, hw, hy, hx⟩ := h
  have hsum : (∑ z ∈ s, w z * Real.exp (B z)) ≤
      Real.exp u * ∑ z ∈ s, w z * Real.exp (A z) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z hz => ?_
    calc
      _ ≤ w z * Real.exp (u + A z) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hu z hz])) (hw z hz)
      _ = _ := by rw [Real.exp_add]; ring
  apply sub_le_iff_le_add.2
  apply Real.exp_le_exp.mp
  rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ 2 * (Real.exp u * Real.exp X) :=
      hy.trans (mul_le_mul_of_nonneg_left
        (hsum.trans (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le)) (by norm_num))
    _ = _ := by ring

/-- A single common signal b controls the two-source output at every
target. r is the conversion factor from log weights to magnified heights. -/
theorem cut_correction {ι : Type*} {s : Finset ι} {A B : ι → ℝ}
    {X Y H a b r δ : ℝ} (hr : 0 < r) (hd : 0 ≤ δ)
    (hA : Retains s A B X Y) (hB : Retains s B A Y X)
    (band : ∀ z ∈ s, |r * (B z - A z) - b| ≤ δ)
    (height : max X (Y - a / r) ≤ H ∧ H ≤ max X (Y - a / r) + Real.log 2) :
    |r * (H - X) - max 0 (b - a)| ≤ δ + 2 * r * Real.log 2 := by
  have h1 := cut_upper hB (u := (b + δ) / r) (fun z hz =>
    (le_div_iff₀ hr).2 (by linarith [(abs_le.1 (band z hz)).2]))
  have h2 := cut_upper hA (u := (δ - b) / r) (fun z hz =>
    (le_div_iff₀ hr).2 (by linarith [(abs_le.1 (band z hz)).1]))
  have u : r * (Y - X) ≤ b + δ + r * Real.log 2 := by
    have hz := mul_le_mul_of_nonneg_left h1 hr.le
    rw [mul_add, show r * ((b + δ) / r) = b + δ by field_simp] at hz
    exact hz
  have l : r * (X - Y) ≤ δ - b + r * Real.log 2 := by
    have hz := mul_le_mul_of_nonneg_left h2 hr.le
    rw [mul_add, show r * ((δ - b) / r) = δ - b by field_simp] at hz
    exact hz
  have la := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans height.1) hr.le
  have lb := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans height.1) hr.le
  have ua := mul_le_mul_of_nonneg_left height.2 hr.le
  have zp : 0 ≤ r * Real.log 2 := mul_nonneg hr.le (Real.log_nonneg (by norm_num))
  have za : r * (a / r) = a := by field_simp
  rw [abs_le]
  constructor
  · rcases le_total 0 (b - a) with h|h
    · rw [max_eq_right h]
      linarith [hd]
    · rw [max_eq_left h]
      linarith
  · rcases le_total X (Y - a / r) with h|h
    · rw [max_eq_right h] at ua
      linarith [le_max_right (0 : ℝ) (b - a)]
    · rw [max_eq_left h] at ua
      linarith [le_max_left (0 : ℝ) (b - a)]

/-- A prefix of a supported path, conditional on a later vertex, keeps
the original backward probabilities. This elementary total probability
bound is used at each successively earlier cut. -/
theorem earlier {ι : Type*} (s : Finset ι) (p bad : ι → ℝ)
    (outside : ι → Prop) [DecidablePred outside] (q ε : ℝ)
    (hp : ∀ z ∈ s, 0 ≤ p z) (mass : ∑ z ∈ s, p z = 1)
    (herr : 0 ≤ ε)
    (h : ∀ z ∈ s, bad z ≤ 1)
    (cond : ∀ z ∈ s, ¬outside z → bad z ≤ ε)
    (late : (∑ z ∈ s, if outside z then p z else 0) ≤ q) :
    (∑ z ∈ s, p z * bad z) ≤ q + ε := by
  calc
    _ ≤ ∑ z ∈ s, ((if outside z then p z else 0) + p z * ε) := by
      refine Finset.sum_le_sum fun z hz => ?_
      by_cases ho : outside z
      · rw [if_pos ho]
        exact (mul_le_of_le_one_right (hp z hz) (h z hz)).trans
          (le_add_of_nonneg_right (mul_nonneg (hp z hz) herr))
      · rw [if_neg ho, zero_add]
        exact mul_le_mul_of_nonneg_left (cond z hz ho) (hp z hz)
    _ ≤ _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, mass, one_mul]; gcongr

/-- A summable budget at the different time scales suffices, uniformly
in the number of scales. The indexing starts at the earliest cut. -/
theorem chain {J : ℕ} (p ε : ℕ → ℝ) (terminal : p J = 0)
    (step : ∀ j < J, p j ≤ p (j + 1) + ε j)
    (small : (∑ j ∈ Finset.range J, ε j) ≤ 1 / 2) : p 0 ≤ 1 / 2 := by
  have haux : ∀ k ≤ J, p 0 ≤ p k + ∑ j ∈ Finset.range k, ε j := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ]
      linarith [step k hk, ih (Nat.le_of_succ_le hk)]
  linarith [haux J le_rfl]

/-- Parabolic identity used on each pair of nested slabs. -/
theorem bridge_identity (x y z l : ℝ) (hl : 0 < l) (hl' : l < 1) :
    (z - x) ^ 2 / l + (y - z) ^ 2 / (1 - l) - (y - x) ^ 2 =
    (z - ((1 - l) * x + l * y)) ^ 2 / (l * (1 - l)) := by
  have : 0 < 1 - l := by linarith
  field_simp
  ring

theorem bridge_gap {x y z l d err a b c : ℝ} (hl : 0 < l) (hl' : l < 1)
    (ha : -(y - x) ^ 2 - err ≤ a) (hb : b ≤ -(z - x) ^ 2 / l + err)
    (hc : c ≤ -(y - z) ^ 2 / (1 - l) + err)
    (hz : d ^ 2 ≤ (z - ((1 - l) * x + l * y)) ^ 2) :
    4 * d ^ 2 - 3 * err ≤ a - b - c := by
  have hpos : 0 < l * (1 - l) := mul_pos hl (sub_pos.mpr hl')
  have hq : 4 * d ^ 2 ≤ (z - ((1 - l) * x + l * y)) ^ 2 / (l * (1 - l)) := by
    rw [le_div_iff₀ hpos]
    nlinarith [mul_nonneg (sq_nonneg d) (sq_nonneg (2 * l - 1))]
  rw [← bridge_identity x y z l hl hl'] at hq
  rw [neg_div] at hb hc
  linarith

/-- The sharp signal scale is the reciprocal square root of the
transverse separation, up to deterministic normalization. -/
theorem sqrt_ratio {u v : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) (_hv : ∀ n, 0 < v n)
    (h : Tendsto (fun n => u n / v n) atTop (𝓝 0)) :
    Tendsto (fun n => Real.sqrt (u n) / Real.sqrt (v n)) atTop (𝓝 0) := by
  have t := (Real.continuous_sqrt.tendsto _).comp h
  rw [Real.sqrt_zero] at t
  exact t.congr' (Eventually.of_forall fun n => Real.sqrt_div (hu n) _)

/-- A scalar grid value arises from two prefix profiles on a good
set s. Both optimizing forms retain half their mass there. -/
def Produced (a r b δ v : ℝ) : Prop :=
  ∃ (s : Finset ℕ) (A B : ℕ → ℝ) (X Y H : ℝ),
    Retains s A B X Y ∧ Retains s B A Y X ∧
    (∀ z ∈ s, |r * (B z - A z) - b| ≤ δ) ∧
    (max X (Y - a / r) ≤ H ∧ H ≤ max X (Y - a / r) + Real.log 2) ∧ v = r * (H - X)

variable {I : Type*} [TopologicalSpace I] [CompactSpace I]

def Bracket (a r b δ : ℝ) (f : C(I, ℝ)) : Prop :=
  ∀ t, ∃ u v, u ≤ f t ∧ f t ≤ v ∧ Produced a r b δ u ∧ Produced a r b δ v

theorem bracket_distance {a r b δ : ℝ} {f : C(I, ℝ)}
    (hr : 0 < r) (hd : 0 ≤ δ) (h : Bracket a r b δ f) :
    dist f (ContinuousMap.const I (max 0 (b - a))) ≤ δ + 2 * r * Real.log 2 := by
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hv : ∀ v, Produced a r b δ v → |v - max 0 (b - a)| ≤ δ + 2 * r * Real.log 2 := by
    rintro _ ⟨_, _, _, _, _, _, hA, hB, band, ht, rfl⟩
    exact cut_correction hr hd hA hB band ht
  apply (ContinuousMap.dist_le (by positivity : 0 ≤ δ + 2 * r * Real.log 2)).mpr
  intro t
  obtain ⟨u, v, h1, h2, hu, hv'⟩ := h t
  rw [Real.dist_eq, ContinuousMap.const_apply, abs_le]
  constructor <;> linarith [(abs_le.mp (hv u hu)).1, (abs_le.mp (hv v hv')).2]

section Tests
variable {Ω Y : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [MetricSpace Y]

/-- Passage to the limit by bounded Lipschitz functions. The right hand
side quantifies the tradeoff between bad environments and displacement. -/
theorem mean_error {U V : Ω → Y} {f : Y → ℝ} {K C ρ : ℝ}
    (hf : Integrable (fun x => f (U x)) μ) (hg : Integrable (fun x => f (V x)) μ)
    (osc : ∀ x y, dist (f x) (f y) ≤ C)
    (lip : ∀ x y, dist (f x) (f y) ≤ K * dist x y) (hk : 0 ≤ K)
    (hρ : 0 ≤ ρ) (D : Set Ω) (hd : MeasurableSet D)
    (close : ∀ x ∉ D, dist (U x) (V x) ≤ ρ) :
    |(∫ x, f (U x) ∂μ) - ∫ x, f (V x) ∂μ| ≤ K * ρ + μ.real D * C := by
  rw [← integral_sub hf hg, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi : Integrable (D.indicator (fun _ => C)) μ := (integrable_const _).indicator hd
  calc
    _ ≤ ∫ x, (K * ρ + D.indicator (fun _ => C) x) ∂μ := by
      refine integral_mono (hf.sub hg).norm ((integrable_const _).add hi) ?_
      intro x
      change ‖f (U x) - f (V x)‖ ≤ K * ρ + D.indicator (fun _ => C) x
      rw [← dist_eq_norm]
      by_cases h : x ∈ D
      · rw [indicator_of_mem h]
        exact (osc _ _).trans (le_add_of_nonneg_left (mul_nonneg hk hρ))
      · rw [indicator_of_notMem h, add_zero]
        exact (lip _ _).trans (mul_le_mul_of_nonneg_left (close _ h) hk)
    _ = _ := by
      rw [integral_add (integrable_const _) hi, integral_indicator hd, setIntegral_const]
      simp

end Tests

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace C(I, ℝ)] [BorelSpace C(I, ℝ)]

def realizes {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (m : Measure Ω) (X : Ω → Y) (P : ProbabilityMeasure Y) : Prop :=
  ∀ f : Y →ᵇ ℝ, Integrable (fun ω => f (X ω)) m ∧
    (∫ y, f y ∂(P : Measure Y)) = ∫ ω, f (X ω) ∂m

/-- A coupling at one block size. The same scalar b works for all
outputs. Nothing in this predicate requires convergence of P or Q. -/
def Block (m : Measure Ω) (a r δ : ℝ) (P Q : ProbabilityMeasure (E × C(I, ℝ))) : Prop :=
  ∃ (M : Ω → E) (H : Ω → C(I, ℝ)) (b : Ω → ℝ) (D : Set Ω),
    realizes m (fun ω => (M ω, H ω)) P ∧
    realizes m (fun ω => (M ω, ContinuousMap.const I (max 0 (b ω - a)))) Q ∧
    MeasurableSet D ∧ m.real D ≤ δ ∧ ∀ ω ∉ D, Bracket a r (b ω) δ (H ω)

/-- Converging together with a *fixed* short slab parameter k at each
inner limit. Neither the long field nor the short field needs a rate. -/
theorem simultaneous [SecondCountableTopology C(I, ℝ)] {a : ℝ} {r : ℕ → ℝ}
    {P : ℕ → ProbabilityMeasure (E × C(I, ℝ))}
    {Q : ℕ → ℕ → ProbabilityMeasure (E × C(I, ℝ))}
    {q : ℕ → ProbabilityMeasure (E × C(I, ℝ))} {p : ProbabilityMeasure (E × C(I, ℝ))}
    (hr : ∀ᶠ n in atTop, 0 < r n) (hz : Tendsto r atTop (𝓝 0))
    (slab : ∀ k, Tendsto (fun n => Q n k) atTop (𝓝 (q k)))
    (outer : Tendsto q atTop (𝓝 p))
    (cuts : ∀ δ : ℝ, 0 < δ → ∀ j : ℕ, ∃ k ≥ j,
      ∀ᶠ n in atTop, Block μ a (r n) δ (P n) (Q n k)) :
    Tendsto P atTop (𝓝 p) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro f ho hl
  obtain ⟨C, hC⟩ := ho
  obtain ⟨K, hK⟩ := hl
  let F : (E × C(I, ℝ)) →ᵇ ℝ :=
    { toFun := f, continuous_toFun := hK.continuous, map_bounded' := ⟨C, hC⟩ }
  let T := fun ν : ProbabilityMeasure (E × C(I, ℝ)) =>
    ∫ y, f y ∂(ν : Measure (E × C(I, ℝ)))
  change Tendsto (fun n => T (P n)) atTop (𝓝 (T p))
  have out : Tendsto (fun k => T (q k)) atTop (𝓝 (T p)) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp outer F
  apply Metric.tendsto_nhds.2
  intro ε hε
  let A : ℝ := 2 * (K : ℝ) + |C| + 1
  have hA : 0 < A := by unfold A; positivity
  let δ := (ε / 3) / A
  have hd : 0 < δ := by unfold δ; positivity
  have scale : (2 * (K : ℝ) + |C| + 1) * δ = ε / 3 := by
    change A * (ε / 3 / A) = ε / 3
    field_simp
  have he : 0 < ε / 3 := by positivity
  obtain ⟨j, hj⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 out _ he)
  obtain ⟨k, hk, hcut⟩ := cuts δ hd j
  have inner : Tendsto (fun n => T (Q n k)) atTop (𝓝 (T (q k))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (slab k) F
  have hlog : Tendsto (fun n => 2 * r n * Real.log 2) atTop (𝓝 0) := by
    simpa using (hz.const_mul 2).mul_const (Real.log 2)
  filter_upwards [hr, hcut, hlog.eventually (gt_mem_nhds hd),
    Metric.tendsto_nhds.1 inner _ he] with n hn hB hn' hin
  obtain ⟨M, H, b, D, hP, hQ, hD, hsmall, hbr⟩ := hB
  have e : dist (T (P n)) (T (Q n k)) ≤ ε / 3 := by
    rw [Real.dist_eq]
    change |(∫ y, F y ∂(P n : Measure (E × C(I, ℝ)))) -
      ∫ y, F y ∂(Q n k : Measure (E × C(I, ℝ)))| ≤ ε / 3
    rw [(hP F).2, (hQ F).2]
    have hclose : ∀ ω ∉ D,
        dist (M ω, H ω) (M ω, ContinuousMap.const I (max 0 (b ω - a))) ≤ 2 * δ := by
      intro ω hω
      rw [Prod.dist_eq, dist_self]
      exact max_le (by positivity) ((bracket_distance hn hd.le (hbr ω hω)).trans (by linarith))
    refine (mean_error (f := f) (U := fun ω => (M ω, H ω))
      (V := fun ω => (M ω, ContinuousMap.const I (max 0 (b ω - a))))
      (hP F).1 (hQ F).1 (fun x y => (hC x y).trans (le_abs_self C))
      hK.dist_le_mul (by positivity) (by positivity : 0 ≤ 2 * δ) D hD hclose).trans ?_
    linarith [mul_le_mul_of_nonneg_right hsmall (abs_nonneg C)]
  have h1 := dist_triangle (T (P n)) (T (Q n k)) (T p)
  have h2 := dist_triangle (T (Q n k)) (T (q k)) (T p)
  linarith [hj k hk]

open RiemannResearch.Analysis.PrimeAiryCorrection

/-- Magnification into log-weight units, with c = γ α. -/
def factor (c : ℝ) (m : ℕ → ℕ) (n : ℕ) :=
  Real.sqrt ((m n : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)) / c

/-- For each fixed k, the short block has asymptotic relative duration
((k+1)/m)^(3/2). Its central ray observation and the long kernel have a
joint limit. The good-slab comparison requires only one sufficiently large
fixed k per tolerance, with exceptional probability at most that tolerance.

The two probabilistic inputs 'slab' and 'cuts' are not consequences of
unquantified weak convergence of a general triangular array. -/
theorem mesoscopic_limit [SecondCountableTopology E] [SecondCountableTopology C(I, ℝ)]
    {Ξ X : Type*} [MeasurableSpace Ξ] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {W : Measure X} [IsProbabilityMeasure W] [W.WeaklyRegular]
    {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (R : Reference W) {L : Ξ → E} {ray : Ξ → X}
    (hL : Measurable L) (hray : Measurable ray) (ac : ν.map ray ≪ W)
    {P : ℕ → ProbabilityMeasure (E × C(I, ℝ))}
    {Q : ℕ → ℕ → ProbabilityMeasure (E × C(I, ℝ))}
    {m : ℕ → ℕ} {c a : ℝ} (hc : 0 < c) (hm : Tendsto m atTop atTop)
    (rate : Tendsto (fun n => (m n : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)) atTop (𝓝 0))
    (slab : ∀ k, Tendsto (fun n => Q n k) atTop
      (𝓝 (lawOf ν (hL.prodMk ((continuous_common I a).measurable.comp
        ((R.mz k).comp hray))))))
    (cuts : ∀ δ : ℝ, 0 < δ → ∀ j : ℕ, ∃ k ≥ j,
      ∀ᶠ n in atTop, k + 1 < m n → Block μ a (factor c m n) δ (P n) (Q n k)) :
    Tendsto P atTop (𝓝 (independent ν hL (continuous_common I a).measurable)) := by
  have h0 : Tendsto (factor c m) atTop (𝓝 0) := by
    have ht := ((Real.continuous_sqrt.tendsto _).comp rate).div_const c
    rw [Real.sqrt_zero, zero_div] at ht
    exact ht
  have hp : ∀ᶠ n in atTop, 0 < factor c m n := by
    filter_upwards [hm.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with n hn hn'
    unfold factor
    positivity
  refine simultaneous (μ := μ) (a := a) hp h0 slab ?_ ?_
  · refine R.joint (μ := ν) hL hray (continuous_common I a).measurable
      (fun k => (continuous_common I a).measurable.comp ((R.mz k).comp hray)) ac ?_
    exact ae_of_all ν fun _ => Eventually.of_forall fun _ => rfl
  · intro δ hd j
    obtain ⟨k, hk, hcut⟩ := cuts δ hd j
    exact ⟨k, hk, (hm.eventually (eventually_gt_atTop (k + 1))).mp hcut⟩

end RiemannResearch.Analysis.PrimeAiryCut
