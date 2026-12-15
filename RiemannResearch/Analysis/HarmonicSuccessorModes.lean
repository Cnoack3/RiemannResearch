/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.HarmonicFejerBackground
import RiemannResearch.Analysis.FixedScaleHarmonicBackground
import RiemannResearch.Analysis.FixedBandGapModes
import RiemannResearch.Analysis.DyadicParetoGap
import RiemannResearch.Analysis.InfiniteDyadicPrimePath
import RiemannResearch.Analysis.DyadicGapCoordinates
import RiemannResearch.Analysis.ActualOrdinatePathLaw
import RiemannResearch.Analysis.AriasRodgersHeightCondition
import RiemannResearch.Analysis.ParetoGapJoint
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import RiemannResearch.Analysis.FejerFrequencyGrid
import RiemannResearch.Analysis.HarmonicSubcriticalBands
import RiemannResearch.Analysis.UniformLabelLimits
import RiemannResearch.RH.ParetoPalmModes
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! # Consecutive Fejér modes and the independent harmonic background

Source: the proposed Haar–FMZ comparison and the fixed-band Pareto tests
in FixedBandGapModes. Rounding the grid costs only the first moment
of a gap. The underlying labels include all multiplicities.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.HarmonicGap
open ParetoGap ActualOrdinatePath MontgomeryPositiveGap FejerFrequencyGrid
open RiemannResearch.RH.Pareto.ResidueMellin (mode mode_triangle)
open InfiniteDyadicPrimePath (count count_atTop)

/-- Mode recovered from a harmonic difference of two *specified* ranks. -/
def probe (α b T : ℝ) (k : ℤ) (j : ℕ) (r : ℤ) :=
  gridKernel (bins α b T) (Real.pi * α * edgeGap T j r - Real.pi * k / bins α b T)

theorem mode_unit (k : ℤ) (y : ℝ) : 0 ≤ mode k y ∧ mode k y ≤ 1 := by
  unfold mode
  refine ⟨sq_nonneg _,?_⟩
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _)

theorem mode_lipschitz (k : ℤ) (x y : ℝ) :
    |mode k x - mode k y| ≤ 4 * Real.pi * |x-y| := by
  let f := fun a u : ℝ => 2*(1-u)*Real.cos ((2*Real.pi*a-2*Real.pi*k)*u)
  have hi a : IntegrableOn (f a) (Set.Ioc 0 1) :=
    (Continuous.integrableOn_Icc (by unfold f; fun_prop)).mono_set Set.Ioc_subset_Icc_self
  rw [mode_triangle,mode_triangle,← integral_sub (hi x) (hi y),← Real.norm_eq_abs]
  have hb (u : ℝ) (hu : u ∈ Set.Ioc (0:ℝ) 1) :
      ‖f x u - f y u‖ ≤ 4 * Real.pi * |x-y| := by
    unfold f
    rw [Real.norm_eq_abs,← mul_sub,abs_mul,abs_of_nonneg
      (mul_nonneg (by norm_num) (sub_nonneg.mpr hu.2))]
    have h := Real.abs_cos_sub_cos_le ((2*Real.pi*x-2*Real.pi*k)*u)
      ((2*Real.pi*y-2*Real.pi*k)*u)
    rw [show (2*Real.pi*x-2*Real.pi*k)*u-(2*Real.pi*y-2*Real.pi*k)*u =
      2*Real.pi*(x-y)*u by ring,abs_mul,abs_of_pos hu.1,abs_mul,
      abs_of_pos (by positivity : 0 < 2*Real.pi)] at h
    refine (mul_le_mul (by linarith [hu.1] : 2*(1-u) ≤ 2)
      (h.trans (mul_le_of_le_one_right (by positivity) hu.2)) (abs_nonneg _)
        (by norm_num)).trans_eq ?_
    ring
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (f := fun u => f x u - f y u) (g := fun _ => 4*Real.pi*|x-y|)
    zero_le_one (ae_of_all _ hb) (intervalIntegrable_const)
  rw [intervalIntegral.integral_const,sub_zero,one_smul,
    intervalIntegral.integral_of_le zero_le_one] at h
  exact h

theorem grid_error {M : ℕ} (hm : 0 < M) (x : ℝ) :
    |gridKernel M x - Real.sinc (M*x)^2| ≤ |x| := by
  have h := gridKernel_sub_sinc_sq_bounds M hm x
  rw [abs_of_nonneg h.1]
  rcases le_total |x| 1 with hx|hx
  · apply h.2.trans
    nlinarith only [mul_le_mul_of_nonneg_left hx (abs_nonneg x),abs_nonneg x,sq_abs x]
  exact (sub_le_self _ (sq_nonneg _)).trans ((gridKernel_mem_unit M hm x).2.trans hx)

/-- A linear cost in the physical gap suffices. -/
theorem probe_error {α b T : ℝ} (ha : 0 < α) (hb : 0 < b) (ht : 1 < T)
    (hm : 0 < bins α b T) (k : ℤ) (j : ℕ) (r : ℤ) :
    |probe α b T k j r - mode k (b * realGap T j r)| ≤
      5 * Real.pi * α * edgeGap T j r + Real.pi * |(k:ℝ)| / bins α b T := by
  let M := bins α b T
  let x := Real.pi * α * edgeGap T j r - Real.pi * k / M
  have hp : 0 < (M : ℝ) := Nat.cast_pos.mpr hm
  have he := edgeGap_nonneg T j r
  have h1 : |x| ≤ Real.pi * α * edgeGap T j r + Real.pi * |(k:ℝ)| / M := by
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (by positivity : 0 ≤ Real.pi*α*edgeGap T j r),abs_div,
      abs_mul,abs_of_pos Real.pi_pos,abs_of_pos hp]
  have h2 : |M*α*edgeGap T j r - b * realGap T j r| ≤ α * edgeGap T j r := by
    have hl : (M:ℝ) * α ≤ b * unfoldingScale T :=
      (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg
        (mul_nonneg hb.le (positive_scale ht).le) ha.le))
    have hh : b * unfoldingScale T < ((M:ℝ)+1)*α :=
      (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one _)
    rw [realGap, ← mul_assoc b,← sub_mul,abs_mul,abs_of_nonneg he]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) he
  have h3 : |probe α b T k j r - mode k (M*α*edgeGap T j r)| ≤ |x| := by
    have heq : (M:ℝ)*x = Real.pi * (M*α*edgeGap T j r - k) := by
      unfold x
      field_simp
    have h := grid_error hm x
    rw [show (bins α b T:ℝ)*x = _ from heq] at h
    exact h
  exact (abs_sub_le _ _ _).trans ((add_le_add (h3.trans h1)
    ((mode_lipschitz k _ _).trans (mul_le_mul_of_nonneg_left h2 (by positivity)))).trans_eq
      (by change _ = _ + Real.pi * |(k:ℝ)| / M; ring))

/-- Product continuity in mean for any fixed tuple, with no joint moment assumption. -/
theorem product_bound {ι : Type*} (s : Finset ι) (f g : ι → ℝ) (K : ℝ) (hk : 1 ≤ K)
    (hf : ∀ i, |f i| ≤ K) (hg : ∀ i, |g i| ≤ 1) :
    |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| ≤ K^s.card * ∑ i ∈ s, |f i - g i| := by
  classical
  have hp : 0 ≤ K := zero_le_one.trans hk
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hprod : |∏ j ∈ s, g j| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => hg _)
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.sum_insert hi,
      Finset.card_insert_of_notMem hi,pow_succ]
    rw [show f i * (∏ j ∈ s, f j) - g i * (∏ j ∈ s, g j) =
      (f i-g i) * (∏ j ∈ s, g j) + f i * ((∏ j ∈ s, f j) - ∏ j ∈ s, g j) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,mul_add]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hprod).trans
      (le_mul_of_one_le_left (abs_nonneg _) (one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ hk) hk))) ((mul_le_mul (hf i) ih (abs_nonneg _) hp).trans_eq (by ring))

def averages {d : ℕ} (r : Fin d → ℤ) (k : Fin d → ℤ)
    (f : ℝ → ℤ → ℕ → ℤ → ℝ) (T : ℝ) :=
  mean T fun j => ∏ i, f T (k i) j (r i)

def exactMode (b T : ℝ) (k : ℤ) (j : ℕ) (r : ℤ) := mode k (b * realGap T j r)

theorem average_exact (b : ℝ) {d : ℕ} (r k : Fin d → ℤ) {T : ℝ} (hc : 0 < count T) :
    averages r k (exactMode b) T = frequencies b r (actualLaw T) k := by
  have hm : Measurable (fun x : Path => ∏ i, mode (k i) (b * x (r i))) :=
    (show Continuous (fun x : Path => ∏ i, mode (k i) (b * x (r i))) by
      unfold mode; fun_prop).measurable
  rw [frequencies,actualLaw,UniformLabels.integral_law _ hc _ _ hm]
  rfl

theorem averages_error (b : ℝ) (f : ℝ → ℤ → ℕ → ℤ → ℝ) {K : ℝ} (hK : 1 ≤ K)
    (hf : ∀ᶠ T in atTop, ∀ k j r, |f T k j r| ≤ K)
    (he : ∀ k r, Tendsto (fun T => mean T fun j => |f T k j r - exactMode b T k j r|)
      atTop (𝓝 0)) {d : ℕ} (r k : Fin d → ℤ) :
    Tendsto (fun T => averages r k f T - frequencies b r (actualLaw T) k) atTop (𝓝 0) := by
  have h := (tendsto_finsetSum Finset.univ (fun i _ => he (k i) (r i))).const_mul (K^d)
  simp only [Finset.sum_const_zero,mul_zero] at h
  apply squeeze_zero_norm' _ h
  filter_upwards [hf,count_atTop.eventually_gt_atTop 0] with T hT hc
  rw [← average_exact b r k hc,Real.norm_eq_abs,← mean_sum T
    (fun i j => |f T (k i) j (r i) - exactMode b T (k i) j (r i)|), ← mean_mul]
  unfold averages mean
  rw [← sub_div,← Finset.sum_sub_distrib,abs_div,Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  have hg (i : Fin d) : |exactMode b T (k i) j (r i)| ≤ 1 := by
    have h' := mode_unit (k i) (b * realGap T j (r i))
    exact (abs_of_nonneg h'.1).le.trans h'.2
  simpa only [Finset.card_univ,Fintype.card_fin] using product_bound Finset.univ
    (fun i => f T (k i) j (r i)) _ K hK (fun _ => hT _ _ _) hg

theorem mean_edge (r : ℤ) :
    Tendsto (fun T => mean T fun j => edgeGap T j r) atTop (𝓝 0) := by
  apply ((mean_gap r).div_atTop scale_limit).congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
  simp only [realGap,mean_mul]
  exact mul_div_cancel_left₀ _ (positive_scale ht).ne'

theorem probe_mean_error {α b : ℝ} (ha : 0 < α) (hb : 0 < b) (k r : ℤ) :
    Tendsto (fun T => mean T fun j => |probe α b T k j r - exactMode b T k j r|)
      atTop (𝓝 0) := by
  have hu := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp (bins_grow ha hb)
  have hx := ((mean_edge r).const_mul (5 * Real.pi * α)).add
    (hu.const_div_atTop (Real.pi * |(k:ℝ)|))
  simp only [mul_zero,zero_add,Function.comp_def] at hx
  apply squeeze_zero' (Eventually.of_forall fun _ => mean_nonneg fun _ _ => abs_nonneg _) _ hx
  filter_upwards [(bins_grow ha hb).eventually_gt_atTop 0,eventually_gt_atTop (1:ℝ),
    count_atTop.eventually_gt_atTop 0] with T hm ht hc
  refine (mean_mono (fun j _ => probe_error ha hb ht hm k j r)).trans_eq ?_
  rw [mean_add,mean_mul,mean_const hc]

/-- All multiplicity-preserving joint probes at the selected actual offsets. -/
theorem probe_limit {α b : ℝ} (ha : 0 < α) (hb : 0 < b)
    {d : ℕ} (r k : Fin d → ℤ) :
    Tendsto (fun T => averages r k (probe α b) T - frequencies b r (actualLaw T) k)
      atTop (𝓝 0) := by
  refine averages_error b _ (le_refl 1) ?_ (probe_mean_error ha hb) r k
  filter_upwards [(bins_grow ha hb).eventually_gt_atTop 0] with T hm k j r
  unfold probe
  rw [abs_of_nonneg (gridKernel_mem_unit _ hm _).1]
  exact (gridKernel_mem_unit _ hm _).2

/-- The shift that would be seen if the second rank were independently
redrawn conditional on the first. -/
def shift (α b T : ℝ) (k : ℤ) (j : ℕ) (r : ℤ) :=
  -(Real.pi*α*(point T j r).im) - Real.pi*k / bins α b T

def centered (α b T : ℝ) (k : ℤ) (j : ℕ) (r : ℤ) :=
  probe α b T k j r - independent α T (bins α b T) (shift α b T k j r)

theorem centered_identity (α b T : ℝ) (k : ℤ) (j : ℕ) (r : ℤ) :
    centered α b T k j r =
      gridKernel (bins α b T) (Real.pi * α * (point T j (r+1)).im + shift α b T k j r) -
      mean T (fun n => gridKernel (bins α b T) (Real.pi * α * height T n + shift α b T k j r)) := by
  rw [centered,independent,probe,← edge_eq]
  congr 2
  unfold shift
  ring

theorem independent_bound {α b : ℝ} (ha : 0 < α) (hb : 0 < b)
    (hs : HorizontalCircle.ThreeSums b α) :
    ∀ᶠ T in atTop, ∀ z, |independent α T (bins α b T) z| ≤ 2 / bins α b T := by
  filter_upwards [independent_relative ha hb hs 1 one_pos,
    (bins_grow ha hb).eventually_gt_atTop 0] with T h hm z
  have hx := abs_le.mp (h _ hm le_rfl z)
  rw [le_div_iff₀ (by positivity),mul_comm,← abs_of_pos
    (Nat.cast_pos.mpr hm : (0:ℝ) < bins α b T),← abs_mul]
  exact abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩


/-- The same comparison at every prescribed scale. The independent term
has absolute decay there, with no assertion about its relative error. -/
theorem centered_limit {α b : ℝ} (ha : 0 < α) (hb : 0 < b)
    {d : ℕ} (r k : Fin d → ℤ) :
    Tendsto (fun T => averages r k (centered α b) T - frequencies b r (actualLaw T) k)
      atTop (𝓝 0) := by
  have hdecay := fun {ε : ℝ} (he : 0 < ε) => fixed_scale_decay ha (bins_grow ha hb) he
  have he (l s : ℤ) : Tendsto (fun T => mean T fun j =>
      |centered α b T l j s - exactMode b T l j s|) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hp := (probe_mean_error ha hb l s).eventually_lt_const (half_pos hε)
    filter_upwards [hdecay (half_pos hε),hp,count_atTop.eventually_gt_atTop 0] with T h hT hc
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (mean_nonneg (fun _ _ => abs_nonneg _))]
    calc
      _ ≤ mean T (fun j => |probe α b T l j s - exactMode b T l j s| + ε/2) := by
        apply mean_mono
        intro j _
        rw [centered,sub_right_comm]
        exact (abs_sub _ _).trans (add_le_add le_rfl (h _).le)
      _ < ε := by rw [mean_add,mean_const hc]; linarith only [hT]
  refine averages_error b _ (by norm_num : (1:ℝ) ≤ 2) ?_ he r k
  filter_upwards [hdecay one_pos,(bins_grow ha hb).eventually_gt_atTop 0] with T h hm l j s
  rw [centered]
  have hh : |probe α b T l j s| ≤ 1 := by
    unfold probe
    rw [abs_of_nonneg (gridKernel_mem_unit _ hm _).1]
    exact (gridKernel_mem_unit _ hm _).2
  exact (abs_sub _ _).trans ((add_le_add hh (h _).le).trans_eq (by norm_num))
/-- The sharper subcritical result resolves the first correction even for
moving root offsets and moving mode numbers. -/
theorem ae_relative_successor :
    ∀ᵐ α : ℝ ∂volume, 0 < α → ∀ b : ℝ, 0 < b → b < 2 →
      ∀ k r : ℝ → ℤ, Tendsto (fun T =>
        (bins α b T : ℝ) * (mean T (fun j => probe α b T (k T) j (r T)) -
          mean T (fun j => centered α b T (k T) j (r T)))) atTop (𝓝 1) := by
  filter_upwards [HorizontalCircle.ae_all_subcritical] with α h ha b hb hb' k r
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [independent_relative ha hb (h ha b hb.le hb') _ (half_pos he),
    (bins_grow ha hb).eventually_gt_atTop 0,count_atTop.eventually_gt_atTop 0]
    with T hh hm hc
  let F (j : ℕ) := independent α T (bins α b T) (shift α b T (k T) j (r T))
  have hid : mean T (fun j => probe α b T (k T) j (r T)) -
      mean T (fun j => centered α b T (k T) j (r T)) = mean T F := by
    unfold centered ParetoGap.mean F
    rw [Finset.sum_sub_distrib,sub_div,sub_sub_cancel]
  rw [hid,← mean_mul,Real.dist_eq]
  refine lt_of_le_of_lt (abs_le.mpr ⟨?_,?_⟩) (half_lt_self he)
  · have hx : mean T (fun _ => 1-ε/2) ≤ mean T (fun j => (bins α b T:ℝ)*F j) := by
      apply mean_mono
      intro j _
      have ht : |(bins α b T:ℝ)*F j - 1| ≤ ε/2 := hh _ hm le_rfl (shift α b T (k T) j (r T))
      linarith only [(abs_le.mp ht).1]
    rw [mean_const hc] at hx
    linarith only [hx]
  · have hx : mean T (fun j => (bins α b T:ℝ)*F j) ≤ mean T (fun _ => 1+ε/2) := by
      apply mean_mono
      intro j _
      have ht : |(bins α b T:ℝ)*F j - 1| ≤ ε/2 := hh _ hm le_rfl (shift α b T (k T) j (r T))
      linarith only [(abs_le.mp ht).2]
    rw [mean_const hc] at hx
    linarith only [hx]

/--
info: 'RiemannResearch.Analysis.HarmonicGap.ae_relative_successor'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ae_relative_successor

/--
info: 'RiemannResearch.Analysis.HarmonicGap.centered_identity'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms centered_identity

/--
info: 'RiemannResearch.Analysis.HarmonicGap.centered_limit'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms centered_limit

/--
info: 'RiemannResearch.Analysis.HarmonicGap.averages_error'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms averages_error

/--
info: 'RiemannResearch.Analysis.HarmonicGap.probe_limit'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms probe_limit

/--
info: 'RiemannResearch.Analysis.HarmonicGap.mode_lipschitz'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mode_lipschitz

/--
info: 'RiemannResearch.Analysis.HarmonicGap.probe_error'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms probe_error

end RiemannResearch.Analysis.HarmonicGap
