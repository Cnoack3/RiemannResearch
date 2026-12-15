import RiemannResearch.Analysis.DyadicParetoGap
import RiemannResearch.Analysis.DyadicGapCoordinates
import RiemannResearch.Analysis.ActualOrdinatePathLaw
import RiemannResearch.Analysis.ActualInfiniteConsecutiveGapPatch
import RiemannResearch.Analysis.ActualSinePalmThreePrimeFirstGap
import RiemannResearch.Analysis.InfiniteDyadicPrimePath
import RiemannResearch.Analysis.UniformLabelLimits
import RiemannResearch.Analysis.SinePalmFirstGapFredholm
import RiemannResearch.Analysis.SignedPrimeTwoGapPalm
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import RiemannResearch.RH.ParetoReflectedGap
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational survival tests and weak limits of Pareto gaps

Source: Christian Noack, user-provided reflected Landau rows note, §3,
15 December 2026. These are comparisons on one occurrence sample. The
sine-Palm value of either set of actual tests is a separate problem.
-/

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ParetoGap
open RiemannResearch.RH.Pareto.ReflectedTransport
open ActualOrdinatePath MontgomeryPositiveGap PrimeCountingWindow SinePalmGapBlockSieve
open InfiniteDyadicPrimePath (count count_atTop)

def tail (T : ℝ) (g : ℕ → ℝ) (s : ℝ) :=
  mean T (fun j => if s < g j then (1 : ℝ) else 0)

/-- Eventual lower tests, equivalently the liminf lower bound at every
strictly positive rational width. -/
def Lower (F : ℝ → ℝ → ℝ) (H : ℝ → ℝ) : Prop :=
  ∀ s : ℚ, 0 < s → ∀ b : ℝ, b < H s → ∀ᶠ T in atTop, b ≤ F T s

def RightTest (H : ℝ → ℝ) : Prop :=
  ∀ s : ℚ, 0 < s → ∀ b : ℝ, b < H s → ∃ u : ℚ, s < u ∧ b < H u

theorem lower_iff {X Y : ℝ → ℕ → ℝ} {H : ℝ → ℝ} (hh : RightTest H)
    (hle : ∀ᶠ T in atTop, ∀ j, Y T j ≤ X T j)
    (hclose : ∀ s u : ℝ, s < u → ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ T in atTop, tail T (X T) u ≤ tail T (Y T) s + e T) :
    Lower (fun T => tail T (Y T)) H ↔ Lower (fun T => tail T (X T)) H := by
  constructor
  · intro h s hs b hb
    filter_upwards [hle, h s hs b hb] with T ht hT
    apply hT.trans
    apply mean_mono
    intro j _
    split_ifs <;> norm_num
    linarith [ht j]
  · intro h s hs b hb
    obtain ⟨u, hu, hbu⟩ := hh s hs b hb
    obtain ⟨c, hc, hc'⟩ := exists_between hbu
    obtain ⟨e, he, hte⟩ := hclose s u (by exact_mod_cast hu)
    filter_upwards [h u (hs.trans hu) c hc', hte, he.eventually_lt_const (sub_pos.mpr hc)]
      with T ht hT he'
    linarith

def projection {d : ℕ} (r : Fin d → ℤ) (a : Fin d → ℝ) (x : ℤ → ℝ) := ∑ i, a i * x (r i)

theorem projection_le {E : Sites} (hE : HasTwo E) {T : ℝ} (ht : 1 < T)
    {d : ℕ} (r : Fin d → ℤ) {a : Fin d → ℝ} (ha : ∀ i, 0 ≤ a i) (j : ℕ) :
    projection r a (rowGap E T j) ≤ projection r a (realGap T j) :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (row_sandwich hE ht j (r i)).2 (ha i)

theorem clip_sum {d : ℕ} (x a : Fin d → ℝ) (hx : ∀ i, 0 ≤ x i) (ha : ∀ i, 0 ≤ a i) :
    min 1 (∑ i, a i * x i) ≤ ∑ i, (a i + 1) * min 1 (x i) := by
  by_cases h : ∀ i, x i ≤ 1
  · apply (min_le_right _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [min_eq_right (h i)]
    exact mul_le_mul_of_nonneg_right (by linarith) (hx i)
  push Not at h
  obtain ⟨i, hi⟩ := h
  apply (min_le_left _ _).trans
  apply le_trans _ (Finset.single_le_sum
    (f := fun i => (a i + 1) * min 1 (x i))
    (fun k _ => mul_nonneg (add_nonneg (ha k) zero_le_one) (le_min zero_le_one (hx k)))
    (Finset.mem_univ i))
  rw [min_eq_left hi.le, mul_one]
  linarith [ha i]

theorem projected_lower_iff {E : Sites} (hE : HasTwo E) {d : ℕ}
    (r : Fin d → ℤ) {a : Fin d → ℝ} (ha : ∀ i, 0 ≤ a i)
    {H : ℝ → ℝ} (hh : RightTest H) :
    Lower (fun T => tail T (fun j => projection r a (rowGap E T j))) H ↔
    Lower (fun T => tail T (fun j => projection r a (realGap T j))) H := by
  apply lower_iff hh
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with T ht j
    exact projection_le hE ht r ha j
  intro s u hsu
  let c := min 1 (u - s)
  have hc : 0 < c := lt_min zero_lt_one (sub_pos.mpr hsu)
  let D := fun T j => ∑ i, (a i + 1) * clipped E T j (r i)
  refine ⟨fun T => (1 / c) * mean T (D T), ?_, ?_⟩
  · simpa only [mul_zero] using
      (block_clipped_limit hE r (fun i => a i + 1)).const_mul (1 / c)
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T ht
  rw [tail, tail, ← mean_mul, ← mean_add]
  apply mean_mono
  intro j _
  have hx (i : Fin d) : 0 ≤ err E T j (r i) :=
    sub_nonneg.mpr (row_sandwich hE ht j _).2
  have hd : 0 ≤ D T j := Finset.sum_nonneg fun i _ =>
    mul_nonneg (add_nonneg (ha i) zero_le_one) (le_min zero_le_one (hx i))
  have hn : 0 ≤ 1 / c * D T j := by positivity
  split_ifs with hu hs hs
  · linarith
  · have hdiff : u - s ≤ ∑ i, a i * err E T j (r i) := by
      simp only [err, mul_sub, Finset.sum_sub_distrib]
      unfold projection at hu hs
      linarith
    rw [zero_add, one_div, inv_mul_eq_div, le_div_iff₀ hc, one_mul]
    exact (min_le_min le_rfl hdiff).trans (clip_sum _ _ hx ha)
  · linarith
  · linarith

def angularTail (E : Sites) (T s : ℝ) : ℝ := mean T (fun j =>
  if s^2 / unfoldingScale T ^ 2 * moment (E T j 0) (point T j 0) (point T j 1) 2 <
    energy (E T j 0) (point T j 0) (point T j 1) then 1 else 0)

theorem angularTail_eq {E : Sites} (hE : HasTwo E) {T s : ℝ} (ht : 1 < T) (hs : 0 ≤ s) :
    angularTail E T s = tail T (fun j => rowGap E T j 0) s := by
  unfold angularTail tail
  apply congrArg (mean T)
  funext j
  exact if_congr (threshold_iff (hE T j 0) (point_strip T j 0) (point_strip T j 1)
    (positive_scale ht) hs).symm rfl rfl

theorem palm_right : RightTest (palmTwoGapVoid 0) := by
  intro s hs b hb
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  have hcont := continuousOn_palmFirstGapCDF.continuousAt (Ici_mem_nhds hs')
  have ht : ContinuousAt (palmTwoGapVoid 0) (s : ℝ) := by
    have he : palmTwoGapVoid 0 = (fun _ => (1 : ℝ)) - palmFirstGapCDF := by
      funext x
      simp [palmFirstGapCDF]
    rw [he]
    exact continuousAt_const.sub hcont
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp (ht.eventually (Ioi_mem_nhds hb))
  obtain ⟨u, hu, hu'⟩ := exists_rat_btwn (show (s : ℝ) < s + δ by linarith)
  refine ⟨u, by exact_mod_cast hu, hd ?_⟩
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu)]
  linarith

/-- Equation (6), in both directions, for every changing family of restrictions. -/
theorem angular_palm_iff {E : Sites} (hE : HasTwo E) :
    Lower (angularTail E) (palmTwoGapVoid 0) ↔
      Lower (fun T => tail T (fun j => realGap T j 0)) (palmTwoGapVoid 0) := by
  have h := projected_lower_iff hE (fun _ : Fin 1 => (0 : ℤ))
    (a := fun _ => 1) (fun _ => zero_le_one) palm_right
  simp only [projection, Fin.sum_univ_one, one_mul] at h
  rw [← h]
  unfold Lower
  apply forall_congr'
  intro s
  apply forall_congr'
  intro hs
  have he : ∀ᶠ T : ℝ in atTop,
      angularTail E T s = tail T (fun j => rowGap E T j 0) s := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T ht
    exact angularTail_eq hE ht (by exact_mod_cast hs.le)
  exact forall_congr' fun b => forall_congr' fun _ =>
    eventually_congr (he.mono fun T ht => by rw [ht])

open ThreePrimeFirstGap

private theorem path_test {V : ℕ → ProbabilityMeasure Path} {Q : ProbabilityMeasure Path}
    (h : ∀ d (r : Fin (d + 1) → ℤ),
      Tendsto (fun n => (V n).map (measurable_select r).aemeasurable) atTop
        (𝓝 (Q.map (measurable_select r).aemeasurable))) :
    Tendsto V atTop (𝓝 Q) := by
  let e := Equiv.intEquivNat
  let enum (W : ProbabilityMeasure Path) := W.map (measurable_select e.symm).aemeasurable
  have he (W : ProbabilityMeasure Path) (d : ℕ) :
      (enum W).map (continuous_projectBlock d).measurable.aemeasurable =
        W.map (measurable_select (fun i : Fin (d + 1) => e.symm i.val)).aemeasurable := by
    apply Subtype.ext
    change Measure.map (projectBlock d) (Measure.map (select e.symm) (W : Measure Path)) = _
    rw [Measure.map_map (continuous_projectBlock d).measurable (measurable_select e.symm)]
    rfl
  have henum : Tendsto (fun n => enum (V n)) atTop (𝓝 (enum Q)) := by
    apply tendsto_of_prefix_laws
    intro d
    simp only [he]
    exact h d _
  have hback (W : ProbabilityMeasure Path) :
      (enum W).map (measurable_select e).aemeasurable = W := by
    apply Subtype.ext
    change Measure.map (select e) (Measure.map (select e.symm) (W : Measure Path)) = _
    rw [Measure.map_map (measurable_select e) (measurable_select e.symm)]
    have hid : select (E := ℝ) e ∘ select e.symm = (id : Path → Path) := by
      funext x k
      simp [select]
    rw [hid, Measure.map_id]
    rfl
  simpa only [hback] using ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ henum
    (continuous_select (E := ℝ) e)

theorem block_laws_iff {E : Sites} (hE : HasTwo E) {d : ℕ} (r : Fin d → ℤ)
    (t : ℕ → ℝ) (ht : Tendsto t atTop atTop) (Q : ProbabilityMeasure (Fin d → ℝ)) :
    Tendsto (fun n => UniformLabels.law (count (t n))
      (fun j => select r (rowGap E (t n) j))) atTop (𝓝 Q) ↔
    Tendsto (fun n => UniformLabels.law (count (t n))
      (fun j => select r (realGap (t n) j))) atTop (𝓝 Q) := by
  rw [tendsto_iff_forall_lipschitz_integral_tendsto, tendsto_iff_forall_lipschitz_integral_tendsto]
  refine forall_congr' fun f => forall_congr' fun hb => forall_congr' fun hl => ?_
  obtain ⟨C,hC⟩ := hb
  obtain ⟨L,hL⟩ := hl
  let M := |C| + (L : ℝ)
  have hdiff : Tendsto (fun n =>
      (∫ z, f z ∂UniformLabels.law (count (t n)) (fun j => select r (realGap (t n) j))) -
      ∫ z, f z ∂UniformLabels.law (count (t n)) (fun j => select r (rowGap E (t n) j)))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ ((block_clipped_limit hE r (fun _ => M)).comp ht)
    filter_upwards [ht.eventually_gt_atTop 1, (count_atTop.comp ht).eventually_gt_atTop 0]
      with n hn hm
    change 0 < count (t n) at hm
    simp only [Function.comp_apply, mean]
    rw [UniformLabels.integral_law _ hm _ _ hL.continuous.measurable,
      UniformLabels.integral_law _ hm _ _ hL.continuous.measurable, ← sub_div,
      ← Finset.sum_sub_distrib, Real.norm_eq_abs, abs_div,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (count (t n)))]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro j _
    let x := select r (realGap (t n) j)
    let y := select r (rowGap E (t n) j)
    change |f x - f y| ≤ _
    rw [← Real.dist_eq]
    have hx (i : Fin d) : 0 ≤ err E (t n) j (r i) :=
      sub_nonneg.mpr (row_sandwich hE hn j _).2
    have hM : 0 ≤ M := by unfold M; positivity
    rw [← Finset.mul_sum]
    by_cases h : ∀ i, err E (t n) j (r i) ≤ 1
    · apply (hL.dist_le_mul x y).trans
      apply mul_le_mul (le_add_of_nonneg_left (abs_nonneg _)) _ dist_nonneg hM
      apply (dist_pi_le_iff (show 0 ≤ ∑ i, clipped E (t n) j (r i) from
        Finset.sum_nonneg fun i _ => le_min zero_le_one (hx i))).mpr
      intro i
      have hi : dist (x i) (y i) = clipped E (t n) j (r i) := by
        rw [Real.dist_eq, clipped, min_eq_right (h i), ← abs_of_nonneg (hx i)]
        rfl
      rw [hi]
      exact Finset.single_le_sum (fun k _ => le_min zero_le_one (hx k)) (Finset.mem_univ i)
    push Not at h
    obtain ⟨i, hi⟩ := h
    have hu : 1 ≤ ∑ i, clipped E (t n) j (r i) := by
      apply le_trans _ (Finset.single_le_sum
        (f := fun k => clipped E (t n) j (r k))
        (fun k _ => le_min zero_le_one (hx k)) (Finset.mem_univ i))
      exact le_min le_rfl hi.le
    exact (hC x y).trans ((le_abs_self C).trans
      ((le_add_of_nonneg_right (show 0 ≤ (L : ℝ) by positivity)).trans
        (le_mul_of_one_le_right hM hu)))
  constructor
  · intro h
    simpa using hdiff.add h
  · intro h
    simpa using h.sub hdiff

/-- Same subsequential weak limits on all of ℤ, with no arithmetic hypotheses. -/
theorem path_laws_iff {E : Sites} (hE : HasTwo E) (t : ℕ → ℝ) (ht : Tendsto t atTop atTop)
    (Q : ProbabilityMeasure Path) :
    Tendsto (fun n => UniformLabels.law (count (t n)) (rowGap E (t n))) atTop (𝓝 Q) ↔
    Tendsto (fun n => UniformLabels.law (count (t n)) (realGap (t n))) atTop (𝓝 Q) := by
  constructor
  · intro h
    apply path_test
    intro d r
    have hh := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h (continuous_select r)
    simp only [UniformLabels.map_law _ _ (measurable_select r)] at hh ⊢
    exact (block_laws_iff hE r t ht _).mp hh
  · intro h
    apply path_test
    intro d r
    have hh := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h (continuous_select r)
    simp only [UniformLabels.map_law _ _ (measurable_select r)] at hh ⊢
    exact (block_laws_iff hE r t ht _).mpr hh

end RiemannResearch.Analysis.ParetoGap
