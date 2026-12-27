import RiemannResearch.Analysis.GramPoissonWindow

/-!
# Moving Poisson probes of the actual dyadic zeta-zero occurrence process

Source: user-provided criterion (G). Repeating a test location encodes an
integer weight. No restriction on the number of zeros in a probe is used.
The arithmetic factorial coefficient comparison remains an explicit input.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.GramPoisson
open AriasRodgersHeight ZetaFockScaling WeightedFactorialTest DysonFourPoint MontgomeryPositiveGap

abbrev Kernel := ℝ → ℝ → ℝ

def analytic : Kernel := fun T => G (width T)
def rational : Kernel := fun _ => P

def probe (K : Kernel) (T : ℝ) (s : List ℝ) (y : ℝ) : ℝ :=
  if |y| ≤ radius T then (s.map (fun x => K T (x-y))).sum else 0

def cloud (T t : ℝ) : List ℝ :=
  (weightLabels T (radius T)).toList.map (scaledPosition T t)

def field (K : Kernel) (s : List ℝ) (T t : ℝ) :=
  ((cloud T t).map (probe K T s)).sum

def LT (K : Kernel) (s : List ℝ) (T : ℝ) :=
  ∫ t, Real.exp (-field K s T t) ∂heightMeasure T

private theorem sum_relative {α : Type*} (l : List α) (a b : α → ℝ) (ε : ℝ)
    (h : ∀ x, |a x - b x| ≤ ε * b x) :
    |(l.map a).sum - (l.map b).sum| ≤ ε * (l.map b).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [add_sub_add_comm, mul_add]
    exact (abs_add_le _ _).trans (add_le_add (h x) ih)

theorem probe_relative (s : List ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T in atTop, ∀ y,
      |probe analytic T s y - probe rational T s y| ≤ ε * probe rational T s y := by
  induction s with
  | nil => simp [probe]
  | cons x s ih =>
    filter_upwards [ih, growing x he] with T hT hx y
    have h := hT y
    by_cases hy : |y| ≤ radius T
    · simp only [probe, if_pos hy, List.map_cons, List.sum_cons] at h ⊢
      rw [add_sub_add_comm, mul_add]
      exact (abs_add_le _ _).trans (add_le_add
        (hx (x-y) ((abs_sub _ _).trans (add_le_add le_rfl hy))) h)
    · simp [probe, hy]

theorem field_relative (s : List ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T in atTop, ∀ t,
      |field analytic s T t - field rational s T t| ≤ ε * field rational s T t := by
  filter_upwards [probe_relative s he] with T h t
  exact sum_relative _ _ _ _ h

private theorem sum_pos {α : Type*} (l : List α) (f : α → ℝ) (h : ∀ a, 0 ≤ f a) :
    0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => exact add_nonneg (h a) ih

theorem probe_pos {K : Kernel} (h : ∀ T u, 0 ≤ K T u)
    (s : List ℝ) (T y : ℝ) : 0 ≤ probe K T s y := by
  unfold probe
  split
  · exact sum_pos _ _ fun x => h T (x-y)
  · exact le_rfl

theorem field_pos {K : Kernel} (h : ∀ T u, 0 ≤ K T u)
    (s : List ℝ) (T t : ℝ) : 0 ≤ field K s T t :=
  sum_pos _ _ (probe_pos h s T)

theorem uniform_laplace (s : List ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T in atTop, ∀ t, |Real.exp (-field analytic s T t) -
      Real.exp (-field rational s T t)| ≤ ε := by
  let d := min (ε/2) (1/2)
  have hd : 0 < d := by unfold d; positivity
  filter_upwards [field_relative s hd] with T h t
  exact (exp_stability (field_pos (K := rational) (fun _ u => (P_pos u).le) s T t)
    hd.le (min_le_right _ _) (h t)).trans
    (by linarith [show d ≤ ε/2 from min_le_left _ _])

private theorem kernel_cont {T : ℝ} (hT : 1 < T) :
    Continuous (analytic T) ∧ Continuous (rational T) := by
  have hw : 0 < width T := inv_pos.mpr (div_pos (Real.log_pos hT) (by positivity))
  have hc : Continuous (fun u => riemannZeta (1 + (width T : ℂ) * z u)) := by
    refine continuous_iff_continuousAt.mpr fun u => ?_
    have hn : 1 + (width T : ℂ) * z u ≠ 1 := by
      simpa using mul_ne_zero (Complex.ofReal_ne_zero.mpr hw.ne') (z_ne u)
    have hm : Continuous (fun u => 1 + (width T : ℂ) * z u) := by unfold z; fun_prop
    have hmu := (differentiableAt_riemannZeta hn).continuousAt.comp
      (f := fun v : ℝ => 1 + (width T : ℂ) * z v) (x := u) hm.continuousAt
    exact hmu
  constructor
  · exact ((hc.div_const _).norm.pow 2).div_const _
  · unfold rational P
    exact continuous_const.div (by fun_prop) (fun x => by positivity)

private theorem meas_probe {K : Kernel} {T : ℝ} (hc : Continuous (K T)) (s : List ℝ) :
    Measurable (probe K T s) := by
  have ha : Continuous (fun y => (s.map (fun x => K T (x-y))).sum) := by
    induction s with
    | nil => simp [continuous_const]
    | cons x l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (hc.comp (continuous_const.sub continuous_id)).add ih
  exact ha.measurable.ite (measurableSet_le measurable_id.abs measurable_const) measurable_const

private theorem meas_field {K : Kernel} {T : ℝ} (hc : Continuous (K T)) (s : List ℝ) :
    Measurable (field K s T) := by
  unfold field cloud
  generalize (weightLabels T (radius T)).toList = l
  induction l with
  | nil => simp [measurable_const]
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    have hj : Measurable (fun t => scaledPosition T t i) := by unfold scaledPosition; fun_prop
    exact ((meas_probe hc s).comp hj).add ih

private theorem exp_integrable {K : Kernel} {T : ℝ} (hT : 1 < T)
    (hc : Continuous (K T)) (hp : ∀ v u, 0 ≤ K v u) (s : List ℝ) :
    Integrable (fun t => Real.exp (-field K s T t)) (heightMeasure T) := by
  let _ := heightMeasure_probability (show 0 < T by linarith)
  refine (integrable_const (1:ℝ)).mono'
    (meas_field hc s).neg.exp.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (field_pos hp _ _ _))

theorem laplace_error (s : List ℝ) :
    Tendsto (fun T => LT analytic s T - LT rational s T) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [uniform_laplace s (half_pos he), eventually_gt_atTop (1:ℝ)] with T h hT
  let _ := heightMeasure_probability (show 0 < T by linarith)
  obtain ⟨hc,hd⟩ := kernel_cont hT
  rw [Real.dist_eq, sub_zero, LT, LT, ← integral_sub
    (exp_integrable (K := analytic) hT hc (fun v u => G_nonneg _ _) s)
    (exp_integrable (K := rational) hT hd (fun v u => (P_pos _).le) s), ← Real.norm_eq_abs]
  have hb := norm_integral_le_of_norm_le_const
    (μ := heightMeasure T) (f := fun t =>
      Real.exp (-field analytic s T t) - Real.exp (-field rational s T t))
    (C := ε/2) (ae_of_all _ fun t => by simpa only [Real.norm_eq_abs] using h t)
  simp at hb
  exact hb.trans_lt (half_lt_self he)

theorem gram_iff_poisson (s : List ℝ) (c : ℝ) :
    Tendsto (LT analytic s) atTop (𝓝 c) ↔ Tendsto (LT rational s) atTop (𝓝 c) := by
  constructor
  · intro h
    simpa only [sub_sub_cancel, sub_zero] using h.sub (laplace_error s)
  · intro h
    simpa only [sub_add_cancel, zero_add] using (laplace_error s).add h


def mark (T : ℝ) (s : List ℝ) (y : ℝ) :=
  1 - Real.exp (-probe rational T s y)

def marks (s : List ℝ) (T t : ℝ) :=
  physicalMarks (weightLabels T (radius T)) (mark T s) T t

theorem mark_unit (T : ℝ) (s : List ℝ) (y : ℝ) : mark T s y ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (probe_pos (K := rational) (fun _ x => (P_pos x).le) s T y))),
   sub_le_self _ (Real.exp_pos _).le⟩

theorem survival_eq (s : List ℝ) (T t : ℝ) :
    survival (marks s T t) = Real.exp (-field rational s T t) := by
  simpa only [marks, physicalMarks, mark, field, cloud, List.map_map, Function.comp_def]
    using survival_of_laplace_marks ((cloud T t).map (probe rational T s))

/-- The arithmetic hypothesis is on actual occurrence labels at a common center.
The reference Q and η are the mass and normalized law of the limiting mark. -/
theorem gram_laplace_of_coefficients (s : List ℝ)
    (η : ProbabilityMeasure ℝ) (Q : ℝ) (hQ : 0 ≤ Q)
    (hmatch : ∀ k : ℕ,
      Tendsto (fun T => ∫ t, coefficient (marks s T t) k ∂heightMeasure T)
        atTop (𝓝 (Q^k / k.factorial * windowMean η k))) :
    Tendsto (LT analytic s) atTop (𝓝 (windowSeries η Q)) := by
  let μ : ℝ → Measure ℝ := fun T => if 1 < T then heightMeasure T else 0
  have hw (T t a : ℝ) (ha : a ∈ marks s T t) : a ∈ Set.Icc (0:ℝ) 1 := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    exact mark_unit _ _ _
  have hi (T : ℝ) :
      (∀ k, Integrable (fun t => coefficient (marks s T t) k) (μ T)) ∧
        Integrable (fun t => survival (marks s T t)) (μ T) := by
    by_cases ht : 1 < T
    · simp only [μ, if_pos ht]
      let _ := heightMeasure_probability (show 0 < T by linarith)
      have hm : Measurable (mark T s) :=
        measurable_const.sub (meas_probe (K := rational) (kernel_cont ht).2 s).neg.exp
      exact finite_mark_integrable (heightMeasure T)
        (fun j t => mark T s (scaledPosition T t j))
        (fun _ => hm.comp (continuous_const.mul (continuous_const.sub continuous_id)).measurable)
        (fun _ _ => mark_unit _ _ _) (weightLabels T (radius T)).toList
    · simp [μ,ht]
  apply (gram_iff_poisson _ _).mpr
  have hc (k : ℕ) : Tendsto (fun T => ∫ t, coefficient (marks s T t) k ∂μ T)
      atTop (𝓝 (Q^k / k.factorial * windowMean η k)) := by
    apply (hmatch k).congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
    simp [μ,hT]
  apply (laplace_product_tendsto_of_sine_coefficients μ (marks s) hw
    (fun T => (hi T).1) (fun T => (hi T).2) η Q hQ hc).congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  simp only [μ, if_pos hT, LT, survival_eq]

/-- The exact distinct-label term, with equal ordinates retained. -/
def off (f g : ℝ → ℝ) : List ℝ → ℝ
  | [] => 0
  | x :: l => off f g l + f x * (l.map g).sum + g x * (l.map f).sum

theorem product_split (f g : ℝ → ℝ) (l : List ℝ) :
    (l.map f).sum * (l.map g).sum =
      (l.map (fun x => f x * g x)).sum + off f g l := by
  induction l with
  | nil => simp [off]
  | cons x l ih =>
    simp only [off,List.map_cons,List.sum_cons]
    rw [add_mul, mul_add, mul_add, ih]
    ring

theorem centered_pair (K : Kernel) (T t h : ℝ) :
    (field K [0] T t - 1) * (field K [h] T t - 1) =
      ((cloud T t).map (fun y => probe K T [0] y * probe K T [h] y)).sum +
      off (probe K T [0]) (probe K T [h]) (cloud T t) -
      field K [0] T t - field K [h] T t + 1 := by
  unfold field
  rw [← product_split]
  ring

/-- No bound on the number of occurrences is needed for the relative
two-point comparison. -/
theorem pair_relative (h : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T in atTop, ∀ t, |field analytic [0] T t * field analytic [h] T t -
        field rational [0] T t * field rational [h] T t| ≤
      (2*ε+ε^2) * (field rational [0] T t * field rational [h] T t) := by
  filter_upwards [field_relative [0] he, field_relative [h] he] with T h1 h2 t
  let a := field analytic [0] T t
  let b := field analytic [h] T t
  let x := field rational [0] T t
  let y := field rational [h] T t
  have hx : 0 ≤ x := field_pos (K := rational) (fun _ w => (P_pos w).le) _ _ _
  have hy : 0 ≤ y := field_pos (K := rational) (fun _ w => (P_pos w).le) _ _ _
  have ha : |a-x| ≤ ε*x := h1 t
  have hb : |b-y| ≤ ε*y := h2 t
  change |a*b-x*y| ≤ (2*ε+ε^2)*(x*y)
  calc
    _ = |(a-x)*(b-y) + ((a-x)*y + x*(b-y))| := by congr 1; ring
    _ ≤ |(a-x)*(b-y)| + (|(a-x)*y| + |x*(b-y)|) :=
      (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    _ ≤ (ε*x)*(ε*y) + ((ε*x)*y + x*(ε*y)) := by
      simp only [abs_mul,abs_of_nonneg hx, abs_of_nonneg hy]
      exact add_le_add (mul_le_mul ha hb (abs_nonneg _) (by positivity))
        (add_le_add (mul_le_mul_of_nonneg_right ha hy) (mul_le_mul_of_nonneg_left hb hx))
    _ = _ := by ring

end RiemannResearch.Analysis.GramPoisson
