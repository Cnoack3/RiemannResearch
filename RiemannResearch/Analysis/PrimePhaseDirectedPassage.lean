import RiemannResearch.Analysis.ConsecutiveRatioGapDecoder
import RiemannResearch.Analysis.PrimePhasePassageSchedules
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Moments.Covariance
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Directed passage through prime-phase rows sampled at one ordinate

The partition, interpolation, centering and common-path removal follow
RH/PrimePhasePassageAirySheet.md. The Brownian scaling convention is that of
Dauvergne–Ortmann–Virág, https://arxiv.org/abs/1812.00309, Theorem 1.3.
-/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimePhasePassage
open ActualInfinitePrimeTorus

/-- The fixed compact simplex of switching times in unit coordinates. -/
def cuts (n : ℕ) : Set (Fin (n + 1) → unitInterval) :=
  {s | s 0 = 0 ∧ s (Fin.last n) = 1 ∧ Monotone s}

theorem compact_cuts (n : ℕ) : IsCompact (cuts n) := by
  have hc : IsClosed {s : Fin (n + 1) → unitInterval | Monotone s} := by
    simp only [Monotone, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply i) (continuous_apply j)
  exact ((isClosed_eq (continuous_apply 0) continuous_const).inter
    ((isClosed_eq (continuous_apply (Fin.last n)) continuous_const).inter hc)).isCompact

theorem cuts_nonempty {n : ℕ} (hn : 0 < n) : (cuts n).Nonempty := by
  refine ⟨fun i => if i = 0 then 0 else 1, ?_, ?_, ?_⟩
  · simp
  · simp [Fin.ext_iff, hn.ne']
  · intro i j hij
    by_cases hj : j = 0
    · subst j
      have hi : i = 0 := le_antisymm hij (Fin.zero_le _)
      simp [hi]
    · simp [hj]; split <;> simp

def cutTime (a b : ℝ) (v : unitInterval) : ℝ := a + (b-a)*(v:ℝ)

def score {n : ℕ} (w : Fin n → ℝ → ℝ) (a b : ℝ) (s : Fin (n + 1) → unitInterval) : ℝ :=
  ∑ i, (w i (cutTime a b (s i.succ)) - w i (cutTime a b (s i.castSucc)))

def passage {n : ℕ} (w : Fin n → ℝ → ℝ) (a b : ℝ) : ℝ :=
  sSup (score w a b '' cuts n)

/-- Ordered passage depends only on row increments in the endpoint window. -/
theorem passage_eq_of_increment_eq {n : ℕ} (w v : Fin n → ℝ → ℝ)
    {a b : ℝ} (hab : a ≤ b)
    (hinc : ∀ i u z, a ≤ u → u ≤ z → z ≤ b →
      w i z - w i u = v i z - v i u) :
    passage w a b = passage v a b := by
  have htime (u : unitInterval) : cutTime a b u ∈ Icc a b := by
    have hlo := mul_nonneg (sub_nonneg.mpr hab) u.property.1
    have hhi := mul_le_mul_of_nonneg_left u.property.2 (sub_nonneg.mpr hab)
    rw [mul_one] at hhi
    unfold cutTime
    exact ⟨by linarith, by linarith⟩
  have hscore (s : Fin (n + 1) → unitInterval) (hs : s ∈ cuts n) :
      score w a b s = score v a b s := by
    unfold score
    apply Finset.sum_congr rfl
    intro i _
    refine hinc i _ _ (htime (s i.castSucc)).1 ?_ (htime (s i.succ)).2
    have hle : (s i.castSucc : ℝ) ≤ (s i.succ : ℝ) :=
      hs.2.2 Fin.castSucc_lt_succ.le
    unfold cutTime
    exact add_le_add (le_refl a) (mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hab))
  have himage : score w a b '' cuts n = score v a b '' cuts n := by
    ext r
    constructor
    · rintro ⟨s, hs, hsr⟩
      exact ⟨s, hs, (hscore s hs).symm.trans hsr⟩
    · rintro ⟨s, hs, hsr⟩
      exact ⟨s, hs, (hscore s hs).trans hsr⟩
  unfold passage
  rw [himage]

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.passage_eq_of_increment_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms passage_eq_of_increment_eq

/-- Reanchor a continuous row at physical time `-1`, extending it constantly to the left. -/
def anchoredRay (w : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  ⟨fun t => w (max (-1) t) - w (-1), by
    have hc : Continuous (fun t : ℝ => max (-1) t) := by fun_prop
    exact (w.continuous.comp hc).sub continuous_const⟩

/-- On an ordered window in the physical half-line, left anchoring preserves passage. -/
theorem passage_eq_anchoredRay {n : ℕ} (w : Fin n → C(ℝ, ℝ))
    {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) :
    passage (fun i t => anchoredRay (w i) t) a b = passage (fun i t => w i t) a b := by
  apply passage_eq_of_increment_eq _ _ hab
  intro i u z hau huz _
  have hu : (-1 : ℝ) ≤ u := ha.trans hau
  have hz : (-1 : ℝ) ≤ z := hu.trans huz
  change w i (max (-1) z) - w i (-1) - (w i (max (-1) u) - w i (-1)) =
    w i z - w i u
  rw [max_eq_right hz, max_eq_right hu]
  ring

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.passage_eq_anchoredRay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms passage_eq_anchoredRay

/-- Joint continuity in endpoints and any continuous parameter of the paths. -/
theorem continuous_passage {X : Type*} [TopologicalSpace X] {n : ℕ}
    (w : X → Fin n → ℝ → ℝ) (hw : ∀ i, Continuous (fun q : X × ℝ => w q.1 i q.2))
    (a b : X → ℝ) (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => passage (w x) (a x) (b x)) := by
  apply (compact_cuts n).continuous_sSup
  change Continuous (fun q : X × (Fin (n + 1) → unitInterval) => score (w q.1) (a q.1) (b q.1) q.2)
  unfold score cutTime
  fun_prop (disch := assumption)

/-- The finite-row maximum is attained, also for coincident endpoints. -/
theorem exists_max_score {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ → ℝ)
    (hw : ∀ i, Continuous (w i)) (a b : ℝ) :
    ∃ s ∈ cuts n, passage w a b = score w a b s ∧
      ∀ t ∈ cuts n, score w a b t ≤ score w a b s := by
  apply (compact_cuts n).exists_sSup_image_eq_and_ge (cuts_nonempty hn)
  apply Continuous.continuousOn
  unfold score cutTime
  fun_prop

private theorem telescoping {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0 := by
  have h := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
  rw [Finset.sum_sub_distrib]
  linarith

/-- A common path contributes only its single endpoint increment, for every partition. -/
theorem score_add_common {n : ℕ} (w : Fin n → ℝ → ℝ) (g : ℝ → ℝ) (a b : ℝ)
    {s : Fin (n + 1) → unitInterval} (hs : s ∈ cuts n) :
    score (fun i x => w i x + g x) a b s = score w a b s + (g b-g a) := by
  obtain ⟨h0,h1,_⟩ := hs
  unfold score
  simp_rw [add_sub_add_comm, Finset.sum_add_distrib]
  rw [telescoping (fun i => g (cutTime a b (s i)))]
  simp [h0,h1,cutTime]

/-- Removing the common Brownian path changes the entire endpoint field by the
corresponding endpoint increment, identically for each sample. -/
theorem passage_add_common {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ → ℝ)
    (hw : ∀ i, Continuous (w i)) (g : ℝ → ℝ) (hg : Continuous g) (a b : ℝ) :
    passage (fun i x => w i x + g x) a b = passage w a b + (g b-g a) := by
  obtain ⟨s,hs,he,hmax⟩ := exists_max_score hn w hw a b
  obtain ⟨t,ht,hf,hmax'⟩ := exists_max_score hn (fun i x => w i x + g x)
    (fun i => (hw i).add hg) a b
  have h := hmax' s hs
  rw [score_add_common w g a b hs, score_add_common w g a b ht] at h
  rw [he,hf,score_add_common w g a b ht]
  linarith [hmax t ht]

/-- Uniform comparison, with row errors required only between the two endpoints. -/
theorem passage_stability {n : ℕ} (hn : 0 < n) (w v : Fin n → ℝ → ℝ)
    (hw : ∀ i, Continuous (w i)) (hv : ∀ i, Continuous (v i))
    {a b : ℝ} (hab : a ≤ b) (e : Fin n → ℝ)
    (he : ∀ i x, x ∈ Icc a b → |w i x - v i x| ≤ e i) :
    |passage w a b - passage v a b| ≤ 2 * ∑ i, e i := by
  have htime (u : unitInterval) : cutTime a b u ∈ Icc a b := by
    unfold cutTime
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hab) u.property.1,
      mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr u.property.2)]
  have herr (s : Fin (n + 1) → unitInterval) :
      |score w a b s - score v a b s| ≤ 2 * ∑ i, e i := by
    unfold score
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    have h₁ := abs_le.mp (he i _ (htime (s i.succ)))
    have h₂ := abs_le.mp (he i _ (htime (s i.castSucc)))
    apply abs_le.mpr
    constructor <;> linarith
  obtain ⟨s,hs,hsw,hws⟩ := exists_max_score hn w hw a b
  obtain ⟨t,ht,htv,hvt⟩ := exists_max_score hn v hv a b
  rw [hsw,htv,abs_le]
  constructor <;> linarith [(abs_le.mp (herr s)).2, (abs_le.mp (herr t)).1, hws t ht, hvt s hs]

/-- If the difference of each pair of rows changes by at most ε per unit
of time, every path pays at most ε times its total duration. The bound
is independent of the number of switching times. -/
theorem passage_stability_of_increment_bound {n : ℕ} (hn : 0 < n)
    (w v : Fin n → ℝ → ℝ) (hw : ∀ i, Continuous (w i)) (hv : ∀ i, Continuous (v i))
    {a b ε : ℝ} (hab : a ≤ b)
    (hinc : ∀ i u z, a ≤ u → u ≤ z → z ≤ b →
      |(w i z - w i u) - (v i z - v i u)| ≤ ε * (z - u)) :
    |passage w a b - passage v a b| ≤ ε * (b - a) := by
  have hscores (s : Fin (n + 1) → unitInterval) (hs : s ∈ cuts n) :
      |score w a b s - score v a b s| ≤ ε * (b - a) := by
    obtain ⟨hzero, hlast, hmono⟩ := hs
    let t := fun i => cutTime a b (s i)
    have htime : Monotone t := by
      intro i j hij
      have hij' : (s i : ℝ) ≤ (s j : ℝ) := hmono hij
      exact add_le_add (le_refl a) (mul_le_mul_of_nonneg_left hij' (sub_nonneg.mpr hab))
    have hleft : t 0 = a := by simp [t, cutTime, hzero]
    have hright : t (Fin.last n) = b := by simp [t, cutTime, hlast]
    unfold score
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ i : Fin n, ε * (t i.succ - t i.castSucc) := by
        apply Finset.sum_le_sum
        intro i _
        exact hinc i (t i.castSucc) (t i.succ)
          (hleft.ge.trans (htime (Fin.zero_le i.castSucc)))
          (htime Fin.castSucc_lt_succ.le) ((htime (Fin.le_last i.succ)).trans hright.le)
      _ = ε * (b - a) := by rw [← Finset.mul_sum, telescoping, hleft, hright]
  obtain ⟨s, hs, hwEq, hwMax⟩ := exists_max_score hn w hw a b
  obtain ⟨t, ht, hvEq, hvMax⟩ := exists_max_score hn v hv a b
  rw [hwEq, hvEq, abs_le]
  constructor <;> linarith [(abs_le.mp (hscores s hs)).2, (abs_le.mp (hscores t ht)).1,
    hwMax t ht, hvMax s hs]

/-- With the edge scaling, removing a common path g/√n costs at most
2 n^(-1/3) M whenever the two endpoint values of g have absolute value at most M. -/
theorem edge_common_path_error {n : ℕ} (hn : 0 < n)
    (w : Fin n → ℝ → ℝ) (hw : ∀ i, Continuous (w i))
    (g : ℝ → ℝ) (hg : Continuous g) (a b center M : ℝ)
    (ha : |g a| ≤ M) (hb : |g b| ≤ M) :
    |(n:ℝ)^(1/6:ℝ) * (passage (fun i t => w i t + g t / Real.sqrt n) a b - center) -
      (n:ℝ)^(1/6:ℝ) * (passage w a b - center)| ≤ 2*(n:ℝ)^(-1/3:ℝ)*M := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [passage_add_common hn w hw (fun t => g t / Real.sqrt n) (hg.div_const _) a b]
  have he : (n:ℝ)^(1/6:ℝ) / Real.sqrt n = (n:ℝ)^(-1/3:ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn']; congr 1; norm_num
  have hdiff : |g b-g a| ≤ 2*M := abs_le.mpr (by
    constructor <;> linarith [(abs_le.mp ha).1, (abs_le.mp ha).2,
      (abs_le.mp hb).1, (abs_le.mp hb).2])
  calc
    _ = |((n:ℝ)^(1/6:ℝ) / Real.sqrt n) * (g b-g a)| := by congr 1; ring
    _ = (n:ℝ)^(-1/3:ℝ)*|g b-g a| := by rw [he, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hn' _)]
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hdiff (Real.rpow_nonneg hn'.le (-1/3:ℝ))]

/-- For mesh m=n³, the scaled uniform error from n row couplings of size
O(log n / sqrt m) tends to zero. -/
theorem edge_row_coupling_rate :
    Tendsto (fun n : ℕ => (n:ℝ)^(1/6:ℝ) * n *
      (Real.log (n:ℝ) / Real.sqrt ((n:ℝ)^3))) atTop (𝓝 0) := by
  have hlim := (isLittleO_log_rpow_rpow_atTop (1:ℝ)
    (by norm_num : (0:ℝ)<1/3)).tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  simp only [Real.rpow_one, Function.comp_def] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (n:ℝ) 3, ← Real.rpow_mul hn'.le]
  have he : (n:ℝ)^(1/6:ℝ) * n / (n:ℝ)^((3:ℝ)*(1/2:ℝ)) = 1/(n:ℝ)^(1/3:ℝ) := by
    calc
      _ = (n:ℝ)^((1/6:ℝ) + 1 - 3*(1/2)) := by
        rw [Real.rpow_sub hn', Real.rpow_add hn', Real.rpow_one]
      _ = _ := by
        rw [show (1/6:ℝ)+1-3*(1/2) = -(1/3) by norm_num, Real.rpow_neg hn'.le]
        simp only [one_div]
  calc
    _ = Real.log (n:ℝ) * (1/(n:ℝ)^(1/3:ℝ)) := by ring
    _ = _ := by rw [← he]; ring

/-- Arithmetic mean as a continuous linear functional on one vector of row values. -/
def rowAverage (n : ℕ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ((n:ℝ)⁻¹) • ∑ i : Fin n, (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)

theorem rowAverage_apply (n : ℕ) (v : Fin n → ℝ) :
    rowAverage n v = (n:ℝ)⁻¹ * ∑ i, v i := by simp [rowAverage]

/-- For jointly Gaussian rows with identical covariance kernels and zero
cross-row covariances, the common path is independent of the entire residual
process. Time may be an arbitrary index set. -/
theorem gaussian_average_indep_residual {n : ℕ} (hn : 0 < n)
    {S Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (B : S → Ω → Fin n → ℝ) (hB : IsGaussianProcess B μ) (kernel : S → S → ℝ)
    (hc : ∀ s t i j, covariance (fun ω => B s ω i) (fun ω => B t ω j) μ =
      if i = j then kernel s t else 0) :
    IndepFun (fun ω s => rowAverage n (B s ω))
      (fun ω (p : Fin n × S) => B p.2 ω p.1 - rowAverage n (B p.2 ω)) μ := by
  classical
  let A := fun s ω => rowAverage n (B s ω)
  let R := fun (p : Fin n × S) ω => B p.2 ω p.1 - A p.2 ω
  let sel : S ⊕ (Fin n × S) → S := Sum.elim id Prod.snd
  let L : S ⊕ (Fin n × S) → ((Fin n → ℝ) →L[ℝ] ℝ) :=
    Sum.elim (fun _ => rowAverage n) (fun p => ContinuousLinearMap.proj p.1 - rowAverage n)
  have hG : IsGaussianProcess (Sum.elim A R) μ := by
    have h := (hB.comp_right sel).comp_left L
    apply h.congr
    intro z; cases z <;> exact ae_of_all _ (fun _ => rfl)
  have hi (s : S) (i : Fin n) : MemLp (fun ω => B s ω i) 2 μ :=
    ((hB.hasGaussianLaw_eval s).map (ContinuousLinearMap.proj i)).memLp_two
  have hA (s : S) : MemLp (A s) 2 μ := ((hB.hasGaussianLaw_eval s).map (rowAverage n)).memLp_two
  have hcross (s t : S) (j : Fin n) : covariance (A s) (fun ω => B t ω j) μ =
      (n:ℝ)⁻¹ * kernel s t := by
    dsimp only [A]
    simp_rw [rowAverage_apply]
    rw [covariance_const_mul_left, covariance_fun_sum_left (hi s) (hi t j)]
    simp [hc]
  apply hG.indepFun_of_covariance_eq_zero (fun s => hG.aemeasurable (.inl s))
    (fun p => hG.aemeasurable (.inr p))
  intro s p
  change covariance (A s) (fun ω => B p.2 ω p.1 - A p.2 ω) μ = 0
  rw [covariance_fun_sub_right (hA s) (hi p.2 p.1) (hA p.2), hcross]
  have he : covariance (A s) (A p.2) μ = (n:ℝ)⁻¹ * kernel s p.2 := by
    change covariance (A s) (fun ω => rowAverage n (B p.2 ω)) μ = _
    simp_rw [rowAverage_apply]
    rw [covariance_const_mul_right, covariance_fun_sum_right (hi p.2) (hA s)]
    simp only [hcross, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  rw [he, sub_self]

/-- Row-major unit-variance steps. All entries use the same real ordinate. -/
def primeStep (m j r : ℕ) (γ : ℝ) : ℝ :=
  Real.sqrt 2 * Real.cos (γ * Real.log ((orderedPrime (j*(3*m)+r) : ℕ) : ℝ))

/-- The clipped affine ramp is the fraction of one mesh step traversed at time x. -/
def primeRow (m : ℕ) (γ : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  (∑ r ∈ Finset.range (3*m), primeStep m j r γ *
    max 0 (min 1 ((m:ℝ)*(x+1)-r))) / Real.sqrt m

def primeScalar (n m : ℕ) (γ : ℝ) : ℝ :=
  (∑ j ∈ Finset.range n, ∑ r ∈ Finset.range (3*m), primeStep m j r γ) /
    Real.sqrt (3*n*m)

@[simp] theorem primeRow_left (m j : ℕ) (γ : ℝ) : primeRow m γ j (-1) = 0 := by
  unfold primeRow
  rw [Finset.sum_eq_zero]
  · simp
  · intro r _
    simp

/-- At the right endpoint the interpolation has accumulated all 3m increments. -/
theorem primeRow_right (m j : ℕ) (γ : ℝ) :
    primeRow m γ j 2 = (∑ r ∈ Finset.range (3*m), primeStep m j r γ) / Real.sqrt m := by
  unfold primeRow
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  have h : (r:ℝ)+1 ≤ 3*(m:ℝ) := by exact_mod_cast (Finset.mem_range.mp hr)
  have hc : (1:ℝ) ≤ m*(2+1)-r := by linarith
  rw [min_eq_left hc, max_eq_right (by norm_num), mul_one]

theorem primeScalar_eq_row_displacements (n m : ℕ) (γ : ℝ) :
    primeScalar n m γ = (∑ j ∈ Finset.range n, (primeRow m γ j 2 - primeRow m γ j (-1))) /
      Real.sqrt (3*n) := by
  simp only [primeRow_left, primeRow_right, sub_zero, ← Finset.sum_div, primeScalar]
  rw [Real.sqrt_mul (by positivity : (0:ℝ) ≤ 3*n)]
  ring

/-- The original Lean array uses increasing prime rows. Equation (1) of the
analytic note uses decreasing rows. The scalar always uses the entire array. -/
inductive RowOrder where
  | increasing
  | decreasing

def RowOrder.index {n : ℕ} (order : RowOrder) (j : Fin n) : Fin n :=
  match order with
  | .increasing => j
  | .decreasing => j.rev

/-- Edge field with n rows, m steps per unit interval and a fixed traversal order. -/
def edgeField (n m : ℕ) (γ x y : ℝ) (order : RowOrder := .increasing) : ℝ :=
  (n:ℝ)^(1/6:ℝ) * (passage (fun j : Fin n => primeRow m γ (order.index j))
    (2*x*(n:ℝ)^(-1/3:ℝ)) (1+2*y*(n:ℝ)^(-1/3:ℝ)) -
    2*Real.sqrt n - 2*(y-x)*(n:ℝ)^(1/6:ℝ))

theorem continuous_edgeField (n m : ℕ) (order : RowOrder := .increasing) :
    Continuous (fun q : ℝ × (ℝ × ℝ) => edgeField n m q.1 q.2.1 q.2.2 order) := by
  have hp := continuous_passage (X := ℝ × (ℝ × ℝ))
    (fun q (i : Fin n) => primeRow m q.1 (order.index i))
    (fun i => by unfold primeRow primeStep; fun_prop)
    (fun q => 2*q.2.1*(n:ℝ)^(-1/3:ℝ)) (fun q => 1+2*q.2.2*(n:ℝ)^(-1/3:ℝ))
    (by fun_prop) (by fun_prop)
  exact continuous_const.mul ((hp.sub continuous_const).sub (by fun_prop))

/-- Full field as a continuous function on a compact endpoint set. -/
def restrictedField (K : Set (ℝ × ℝ)) (n m : ℕ) (γ : ℝ)
    (order : RowOrder := .increasing) : C(K, ℝ) :=
  let field : C(ℝ × (ℝ × ℝ), ℝ) := ⟨_, continuous_edgeField n m order⟩
  let includePoint : C(K, ℝ × (ℝ × ℝ)) := ⟨fun z => (γ, z.val),
    continuous_const.prodMk continuous_subtype_val⟩
  field.comp includePoint

theorem edgeField_origin (n m : ℕ) (γ : ℝ) (order : RowOrder := .increasing) :
    edgeField n m γ 0 0 order = (n:ℝ)^(1/6:ℝ) *
      (passage (fun i : Fin n => primeRow m γ (order.index i)) 0 1 - 2 * Real.sqrt n) := by
  simp [edgeField]

/-- The entire prime array and both observables use one uniformly sampled zero copy. -/
def jointLaw (K : Set (ℝ × ℝ)) [CompactSpace K] [MeasurableSpace C(K, ℝ)]
    (n m : ℕ) (T : ℝ) (order : RowOrder := .increasing) : ProbabilityMeasure (ℝ × C(K, ℝ)) := by
  classical
  let obs := fun γ => (primeScalar n m γ, restrictedField K n m γ order)
  by_cases h : Nonempty (ActualZeroOrdinate.Copies T)
  · letI := h
    let p := (PMF.uniformOfFintype (ActualZeroOrdinate.Copies T)).map
      (fun c => obs (ActualZeroOrdinate.copyOrdinate T c))
    exact ⟨p.toMeasure, inferInstance⟩
  · exact ⟨Measure.dirac (obs 0), inferInstance⟩

/-- Three eventual bounded-Lipschitz comparisons for the law of the actual pair,
the Haar array, the Brownian array and the Gaussian times residual-field law. -/
def JointComparisons (K : Set (ℝ × ℝ)) [CompactSpace K] [MeasurableSpace C(K, ℝ)]
    (rows mesh : ℝ → ℕ) (haar brownian : ℝ → ProbabilityMeasure (ℝ × C(K, ℝ)))
    (residual : ℝ → ProbabilityMeasure C(K, ℝ)) (δ : Fin 3 → ℝ → ℝ)
    (order : RowOrder := .increasing) : Prop :=
  ∀ f : (ℝ × C(K, ℝ)) → ℝ,
      (∃ M : ℝ, ∀ x y, dist (f x) (f y) ≤ M) →
      (∃ L, LipschitzWith L f) →
      ∃ c : ℝ, ∀ᶠ T : ℝ in atTop,
        |(∫ x, f x ∂(jointLaw K (rows T) (mesh T) T order)) - ∫ x, f x ∂(haar T)| ≤ c * δ 0 T ∧
        |(∫ x, f x ∂(haar T)) - ∫ x, f x ∂(brownian T)| ≤ c * δ 1 T ∧
        |(∫ x, f x ∂(brownian T)) -
          ∫ x, f x ∂(ProbabilityMeasure.prod
            (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ)
            (residual T))| ≤ c * δ 2 T

/-- Vanishing comparison errors and convergence of the residual law imply the
Gaussian product law on the entire continuous-function space. -/
theorem jointLaw_tendsto_product_of_comparisons {order : RowOrder} (K : Set (ℝ × ℝ))
    [CompactSpace K] [MeasurableSpace C(K, ℝ)] [BorelSpace C(K, ℝ)] [SecondCountableTopology C(K, ℝ)]
    (rows mesh : ℝ → ℕ)
    (haar brownian : ℝ → ProbabilityMeasure (ℝ × C(K, ℝ)))
    (residual : ℝ → ProbabilityMeasure C(K, ℝ)) (sheet : ProbabilityMeasure C(K, ℝ))
    (hfield : Tendsto residual atTop (𝓝 sheet))
    (δ : Fin 3 → ℝ → ℝ) (hδ : ∀ i, Tendsto (δ i) atTop (𝓝 0))
    (hcompare : JointComparisons K rows mesh haar brownian residual δ order) :
    Tendsto (fun T => jointLaw K (rows T) (mesh T) T order) atTop
      (𝓝 (ProbabilityMeasure.prod
        (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ) sheet)) := by
  let G : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
  have hp : Tendsto (fun T => G.prod (residual T)) atTop (𝓝 (G.prod sheet)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds hfield)
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro f hb hl
  have hi := tendsto_iff_forall_lipschitz_integral_tendsto.mp hp f hb hl
  obtain ⟨c,hc⟩ := hcompare f hb hl
  have hz : Tendsto (fun T => c*δ 0 T + c*δ 1 T + c*δ 2 T) atTop (𝓝 0) := by
    simpa using (((hδ 0).const_mul c).add ((hδ 1).const_mul c)).add ((hδ 2).const_mul c)
  have he : Tendsto (fun T => (∫ x, f x ∂(jointLaw K (rows T) (mesh T) T order)) -
      ∫ x, f x ∂(G.prod (residual T))) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hz
    filter_upwards [hc] with T hT
    rw [Real.norm_eq_abs, abs_le]
    obtain ⟨h₀,h₁,h₂⟩ := hT
    change |(∫ x, f x ∂(brownian T)) - ∫ x, f x ∂(G.prod (residual T))| ≤ _ at h₂
    constructor <;> linarith [(abs_le.mp h₀).1, (abs_le.mp h₀).2,
      (abs_le.mp h₁).1, (abs_le.mp h₁).2, (abs_le.mp h₂).1, (abs_le.mp h₂).2]
  change Tendsto _ atTop (𝓝 (∫ x, f x ∂(G.prod sheet)))
  simpa only [sub_add_cancel, zero_add] using he.add hi

/-- The concrete errors from Fejér smoothing plus Fourier counting, KMT row
coupling, and common-path removal, in the order of the three comparisons. -/
def comparisonErrors (rows mesh : ℝ → ℕ) : Fin 3 → ℝ → ℝ :=
  ![fun T => fejerError (rows T) (mesh T) + modeError (rows T) (mesh T) T,
    fun T => brownianError (rows T) (mesh T), fun T => (rows T : ℝ)^(-(1/3):ℝ)]

theorem comparisonErrors_tendsto {rows mesh : ℝ → ℕ} (hs : ScheduleLimits rows mesh) :
    ∀ i, Tendsto (comparisonErrors rows mesh i) atTop (𝓝 0) := by
  have hcommon := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/3)).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hs.rows_atTop)
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
  exact ⟨by simpa [comparisonErrors] using hs.smoothing.add hs.modes,
    by simpa [comparisonErrors] using hs.coupling,
    by simpa [comparisonErrors, Function.comp_def] using hcommon, fun i => i.elim0⟩

/-- Testing the third comparison on the field coordinate transfers the full
Brownian marginal limit to the residual field. DOV supplies the full marginal. -/
theorem residual_tendsto_of_brownian_marginal {order : RowOrder} (K : Set (ℝ × ℝ)) [CompactSpace K]
    [MeasurableSpace C(K, ℝ)] [BorelSpace C(K, ℝ)] [SecondCountableTopology C(K, ℝ)]
    (rows mesh : ℝ → ℕ) (haar brownian : ℝ → ProbabilityMeasure (ℝ × C(K, ℝ)))
    (residual : ℝ → ProbabilityMeasure C(K, ℝ)) (sheet : ProbabilityMeasure C(K, ℝ))
    (δ : Fin 3 → ℝ → ℝ) (hδ : Tendsto (δ 2) atTop (𝓝 0))
    (hfield : Tendsto (fun T => (brownian T).map measurable_snd.aemeasurable) atTop (𝓝 sheet))
    (hcompare : JointComparisons K rows mesh haar brownian residual δ order) :
    Tendsto residual atTop (𝓝 sheet) := by
  let G : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro f hb hl
  have hi := tendsto_iff_forall_lipschitz_integral_tendsto.mp hfield f hb hl
  obtain ⟨M, hM⟩ := hb
  obtain ⟨L, hL⟩ := hl
  obtain ⟨c, hc⟩ := hcompare (fun x => f x.2) ⟨M, fun x y => hM x.2 y.2⟩
    ⟨_, hL.comp LipschitzWith.prod_snd⟩
  have hm (μ : ProbabilityMeasure (ℝ × C(K, ℝ))) :
      (∫ y, f y ∂(μ.map measurable_snd.aemeasurable)) =
        ∫ x : ℝ × C(K, ℝ), f x.2 ∂(μ : Measure (ℝ × C(K, ℝ))) :=
    integral_map measurable_snd.aemeasurable hL.continuous.aestronglyMeasurable
  have hp (T : ℝ) : (∫ x : ℝ × C(K, ℝ), f x.2 ∂(G.prod (residual T))) =
      ∫ y, f y ∂(residual T) := by
    rw [← hm (G.prod (residual T)), ProbabilityMeasure.map_snd_prod]
  have he : Tendsto (fun T => (∫ y, f y ∂((brownian T).map measurable_snd.aemeasurable)) -
      ∫ y, f y ∂(residual T)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa only [mul_zero] using hδ.const_mul c)
    filter_upwards [hc] with T hT
    rw [Real.norm_eq_abs, hm (brownian T), ← hp T]
    exact hT.2.2
  simpa only [sub_sub_cancel, sub_zero] using hi.sub he

/-- The quarter and sub-three-tenths schedules supply all numerical rates.
The field-limit premise is the full Brownian marginal in DOV's theorem. -/
theorem jointLaw_tendsto_product_of_schedule {order : RowOrder} (K : Set (ℝ × ℝ)) [CompactSpace K]
    [MeasurableSpace C(K, ℝ)] [BorelSpace C(K, ℝ)] [SecondCountableTopology C(K, ℝ)]
    (rows mesh : ℝ → ℕ)
    (haar brownian : ℝ → ProbabilityMeasure (ℝ × C(K, ℝ)))
    (residual : ℝ → ProbabilityMeasure C(K, ℝ)) (sheet : ProbabilityMeasure C(K, ℝ))
    (hs : ScheduleLimits rows mesh)
    (hfield : Tendsto (fun T => (brownian T).map measurable_snd.aemeasurable) atTop (𝓝 sheet))
    (hcompare : JointComparisons K rows mesh haar brownian residual
      (comparisonErrors rows mesh) order) :
    Tendsto (fun T => jointLaw K (rows T) (mesh T) T order) atTop
      (𝓝 (ProbabilityMeasure.prod
        (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ) sheet)) :=
  jointLaw_tendsto_product_of_comparisons K rows mesh haar brownian residual sheet
    (residual_tendsto_of_brownian_marginal K rows mesh haar brownian residual sheet _
      (comparisonErrors_tendsto hs 2) hfield hcompare) _ (comparisonErrors_tendsto hs) hcompare

/-- The quarter schedule for the literal row ordering of the analytic paper.
Only the three law comparisons and the Brownian field limit are supplied. -/
theorem quarter_jointLaw_tendsto_product (K : Set (ℝ × ℝ)) [CompactSpace K]
    [MeasurableSpace C(K, ℝ)] [BorelSpace C(K, ℝ)] [SecondCountableTopology C(K, ℝ)]
    (haar brownian : ℝ → ProbabilityMeasure (ℝ × C(K, ℝ)))
    (residual : ℝ → ProbabilityMeasure C(K, ℝ)) (sheet : ProbabilityMeasure C(K, ℝ))
    (hfield : Tendsto (fun T => (brownian T).map measurable_snd.aemeasurable) atTop (𝓝 sheet)) :
    let rows := rowCount (1 / 4)
    let mesh := fun T => (rows T) ^ 2 * ⌈Real.sqrt (rows T)⌉₊
    JointComparisons K rows mesh haar brownian residual (comparisonErrors rows mesh) .decreasing →
    Tendsto (fun T => jointLaw K (rows T) (mesh T) T .decreasing) atTop
      (𝓝 (ProbabilityMeasure.prod
        (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ) sheet)) := by
  dsimp only
  intro hcompare
  exact jointLaw_tendsto_product_of_schedule K _ _ haar brownian residual sheet
    quarter_schedule hfield hcompare

/-- Evaluation of the field marginal at any fixed endpoint pair preserves weak
convergence. At the origin DOV identify the sheet evaluation law with F₂. -/
theorem one_point_of_joint_limit {order : RowOrder} (K : Set (ℝ × ℝ)) [CompactSpace K]
    [MeasurableSpace C(K, ℝ)] [BorelSpace C(K, ℝ)]
    (rows mesh : ℝ → ℕ) (z : K) (sheet : ProbabilityMeasure C(K, ℝ)) (F : ProbabilityMeasure ℝ)
    (hjoint : Tendsto (fun T => jointLaw K (rows T) (mesh T) T order) atTop (𝓝
      (ProbabilityMeasure.prod (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ) sheet)))
    (hpoint : sheet.map (f := fun f : C(K, ℝ) => f z)
      (continuous_eval_const z).measurable.aemeasurable = F) :
    Tendsto (fun T => ((jointLaw K (rows T) (mesh T) T order).map measurable_snd.aemeasurable).map
      (f := fun f : C(K, ℝ) => f z) (continuous_eval_const z).measurable.aemeasurable)
      atTop (𝓝 F) := by
  let G : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hjoint
    (f := (Prod.snd : ℝ × C(K, ℝ) → C(K, ℝ))) continuous_snd
  change Tendsto (fun T => (jointLaw K (rows T) (mesh T) T order).map measurable_snd.aemeasurable)
    atTop (𝓝 ((G.prod sheet).map measurable_snd.aemeasurable)) at hm
  erw [ProbabilityMeasure.map_snd_prod] at hm
  rw [← hpoint]
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hm
    (continuous_eval_const z)

end RiemannResearch.Analysis.PrimePhasePassage
