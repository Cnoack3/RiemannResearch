import RiemannResearch.Analysis.NegativeModeApproximation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Negative modes identify finite nonnegative blocks off the target lattice

Source: user-provided argument, *Inverse Mellin coordinates after Palm
conditioning*, §3. Approximate one factor at a time, then remove a common
cutoff by its total mass. Only the target must give the lattice mass zero.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.NegativeModes
open RiemannResearch.RH.Pareto.ResidueMellin (mode)

variable {Ω : Type*} [MeasurableSpace Ω] {P : ℝ → ProbabilityMeasure Ω}
  {Q : ProbabilityMeasure Ω} {Y W : Ω → ℝ}

def Matches (P : ℝ → ProbabilityMeasure Ω) (Q : ProbabilityMeasure Ω) (f : Ω → ℝ) :=
  Tendsto (fun T => ∫ x, f x ∂P T) atTop (𝓝 (∫ x, f x ∂Q))

def Good (P : ℝ → ProbabilityMeasure Ω) (Q : ProbabilityMeasure Ω)
    (Y W : Ω → ℝ) (f : ℝ → ℝ) :=
  (∀ R : ProbabilityMeasure Ω, Integrable (fun x => W x * f (Y x)) (R : Measure Ω)) ∧
    Matches P Q (fun x => W x * f (Y x))

theorem good_stable (P : ℝ → ProbabilityMeasure Ω) (Q : ProbabilityMeasure Ω)
    (Y W : Ω → ℝ) : Stable (Approximable (Good P Q Y W)) := by
  apply approx_stable
  · simp [Good,Matches]
  · intro f g hf hg
    constructor
    · intro R
      simp only [mul_add]
      exact (hf.1 R).add (hg.1 R)
    · simp only [Matches,mul_add,integral_add (hf.1 _) (hg.1 _)]
      exact hf.2.add hg.2
  · intro a f hf
    constructor
    · intro R
      simp_rw [mul_left_comm (W _) a]
      exact (hf.1 R).const_mul _
    · simp only [Matches,mul_left_comm (W _) a,integral_const_mul]
      exact hf.2.const_mul a

theorem approx_good {f : ℝ → ℝ} (h : Approximable (Good P Q Y W) f)
    (hy : ∀ x, 0 ≤ Y x) (hw : ∀ x, |W x| ≤ 1)
    (hi : ∀ R : ProbabilityMeasure Ω, Integrable (fun x => W x*f (Y x)) (R : Measure Ω)) :
    Matches P Q (fun x => W x * f (Y x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨g,hg,he'⟩ := h (ε/3) (by positivity)
  have hb (R : ProbabilityMeasure Ω) :
      |(∫ x, W x*f (Y x) ∂R) - ∫ x, W x*g (Y x) ∂R| ≤ ε/3 := by
    rw [← integral_sub (hi R) (hg.1 R),← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    apply (integral_mono_ae ((hi R).sub (hg.1 R)).norm (integrable_const (ε/3)) _).trans
    · simp
    filter_upwards with x
    rw [Pi.sub_apply,Real.norm_eq_abs,← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hw x)).trans (he' _ (hy x))
  filter_upwards [Metric.tendsto_nhds.mp hg.2 (ε/3) (by positivity)] with T ht
  rw [Real.dist_eq] at ht ⊢
  rw [abs_lt] at ht ⊢
  constructor <;> linarith [(abs_le.mp (hb Q)).1,(abs_le.mp (hb Q)).2,
    (abs_le.mp (hb (P T))).1,(abs_le.mp (hb (P T))).2]

theorem integrable_unit (R : ProbabilityMeasure Ω) {f : Ω → ℝ}
    (hf : Measurable f) (hb : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    Integrable f (R : Measure Ω) := by
  apply (integrable_const (μ := (R : Measure Ω)) (1:ℝ)).mono' hf.aestronglyMeasurable
  exact ae_of_all _ fun x => (Real.norm_of_nonneg (hb x).1).le.trans (hb x).2

theorem mode_mem (k : ℤ) (y : ℝ) : mode k y ∈ Icc (0 : ℝ) 1 :=
  by simpa [mode,PalmDilation.sample] using PalmDilation.sample_bounds (y-k) 1

theorem unit_mul {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    x*y ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg hx.1 hy.1,mul_le_one₀ hx.2 hy.1 hy.2⟩
def trunc (δ c y : ℝ) := clip δ y * damp c y

theorem trunc_mem {δ c y : ℝ} (hd : 0 < δ) (hc : 0 ≤ c) (hy : 0 ≤ y) :
    trunc δ c y ∈ Icc (0 : ℝ) 1 :=
  unit_mul (clip_mem hd hy) (damp_mem hc hy)

theorem trunc_cont {δ : ℝ} (hd : 0 < δ) (c : ℝ) : Continuous (trunc δ c) :=
  (clip_cont hd).mul (by unfold damp; fun_prop)

theorem truncate_one (hy : Measurable Y) (hy' : ∀ x, 0 ≤ Y x)
    (hw : Measurable W) (hw' : ∀ x, W x ∈ Icc (0 : ℝ) 1)
    (hh : ∀ m : ℕ, 0 < m → Matches P Q (fun x => W x * mode (-(m:ℤ)) (Y x)))
    {δ c : ℝ} (hd : 0 < δ) (hc : 0 ≤ c) :
    Matches P Q (fun x => W x * trunc δ c (Y x)) := by
  have h : Known (Approximable (Good P Q Y W)) := by
    intro m hm
    apply approx_of
    refine ⟨fun R => integrable_unit R ?_ (fun x => unit_mul (hw' x) (mode_mem _ _)),hh m hm⟩
    exact hw.mul ((show Continuous (mode (-(m:ℤ))) by unfold mode; fun_prop).measurable.comp hy)
  apply approx_good ((good_stable P Q Y W).clipped h hd hc) hy'
    (fun x => (abs_of_nonneg (hw' x).1).le.trans (hw' x).2)
  exact fun R => integrable_unit R (hw.mul ((trunc_cont hd c).measurable.comp hy))
    (fun x => unit_mul (hw' x) (trunc_mem hd hc (hy' x)))

variable {d : ℕ} {X : Ω → Fin d → ℝ}

def Negative (P : ℝ → ProbabilityMeasure Ω) (Q : ProbabilityMeasure Ω)
    (X : Ω → Fin d → ℝ) :=
  ∀ m : Fin d → ℕ, (∀ i, 0 < m i) →
    Matches P Q (fun x => ∏ i, mode (-(m i:ℤ)) (X x i))

theorem unit_prod (s : Finset (Fin d)) (f : Fin d → ℝ) (hf : ∀ i, f i ∈ Icc (0 : ℝ) 1) :
    (∏ i ∈ s, f i) ∈ Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg fun i _ => (hf i).1,
    Finset.prod_le_one (fun i _ => (hf i).1) fun i _ => (hf i).2⟩
theorem replace_product (hm : ∀ i, Measurable (fun x => X x i)) (hx : ∀ x i, 0 ≤ X x i)
    (f : ℕ → ℝ → ℝ) (g : Fin d → ℝ → ℝ) (hf : ∀ m, Continuous (f m))
    (hg : ∀ i, Continuous (g i))
    (hf' : ∀ m y, 0 ≤ y → f m y ∈ Icc (0 : ℝ) 1)
    (hg' : ∀ i y, 0 ≤ y → g i y ∈ Icc (0 : ℝ) 1)
    (h : ∀ m : Fin d → ℕ, (∀ i, 0 < m i) → Matches P Q (fun x => ∏ i, f (m i) (X x i)))
    (step : ∀ (i : Fin d) (W : Ω → ℝ), Measurable W → (∀ x, W x ∈ Icc (0 : ℝ) 1) →
      (∀ n : ℕ, 0 < n → Matches P Q (fun x => W x * f n (X x i))) →
      Matches P Q (fun x => W x * g i (X x i))) :
    Matches P Q (fun x => ∏ i, g i (X x i)) := by
  let L (s : Finset (Fin d)) (m : Fin d → ℕ) (x : Ω) (i : Fin d) :=
    if i ∈ s then g i (X x i) else f (m i) (X x i)
  have H (s : Finset (Fin d)) : ∀ m : Fin d → ℕ, (∀ i, 0 < m i) →
      Matches P Q (fun x => ∏ i, L s m x i) := by
    induction s using Finset.induction_on with
    | empty =>
      intro m hpos
      simpa only [L,Finset.notMem_empty,if_false] using h m hpos
    | @insert i s hi ih =>
      intro m hpos
      let U := Finset.univ.erase i
      let W := fun x => ∏ j ∈ U, L s m x j
      have hw : Measurable W := by
        apply Finset.measurable_prod
        intro j _
        by_cases hj : j ∈ s
        · simp only [L,if_pos hj]
          exact (hg j).measurable.comp (hm j)
        · simp only [L,if_neg hj]
          exact (hf _).measurable.comp (hm j)
      have hw' (x) : W x ∈ Icc (0 : ℝ) 1 := by
        apply unit_prod
        intro j
        unfold L
        split
        · exact hg' _ _ (hx x j)
        · exact hf' _ _ (hx x j)
      have hn (n : ℕ) (hn : 0 < n) :
          Matches P Q (fun x => W x * f n (X x i)) := by
        have he : (fun x => W x * f n (X x i)) =
            fun x => ∏ j, L s (Function.update m i n) x j := by
          funext x
          rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
          congr 1
          · apply Finset.prod_congr rfl
            intro j hj
            simp only [L, Function.update_of_ne (Finset.mem_erase.mp hj).1]
          · simp [L,hi]
        rw [he]
        apply ih
        intro j
        by_cases hj : j = i
        · subst j; simpa
        · rw [Function.update_of_ne hj]; exact hpos j
      have he : (fun x => ∏ j, L (insert i s) m x j) =
          fun x => W x * g i (X x i) := by
        funext x
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
        congr 1
        · apply Finset.prod_congr rfl
          intro j hj
          simp [L,(Finset.mem_erase.mp hj).1]
        · simp [L]
      rw [he]
      exact step i W hw hw' hn
  simpa only [L,Finset.mem_univ,if_true] using H Finset.univ (fun _ => 1) (fun _ => one_pos)

theorem Negative.product (h : Negative P Q X)
    (hm : ∀ i, Measurable (fun x => X x i)) (hx : ∀ x i, 0 ≤ X x i)
    {δ : ℝ} (hd : 0 < δ) (c : Fin d → ℝ) (hc : ∀ i, 0 ≤ c i) :
    Matches P Q (fun x => ∏ i, trunc δ (c i) (X x i)) := by
  apply replace_product hm hx (fun m => mode (-(m:ℤ))) (fun i => trunc δ (c i))
    (fun _ => by unfold mode; fun_prop) (fun i => trunc_cont hd (c i))
    (fun m y _ => mode_mem _ _) (fun i _ hy => trunc_mem hd (hc i) hy) h
  exact fun i _ hw hw' hn => truncate_one (hm i) (fun x => hx x i) hw hw' hn hd (hc i)
private theorem cutoff_error (R : ProbabilityMeasure Ω) {D F : Ω → ℝ}
    (hd : Measurable D) (hd' : ∀ x, D x ∈ Icc (0 : ℝ) 1)
    (hf : Measurable F) (hf' : ∀ x, F x ∈ Icc (0 : ℝ) 1) :
    |(∫ x, F x ∂R) - ∫ x, D x*F x ∂R| ≤ 1 - ∫ x, D x ∂R := by
  have hi := integrable_unit R hd hd'
  have hj := integrable_unit R hf hf'
  have hk := integrable_unit R (hd.mul hf) (fun x => unit_mul (hd' x) (hf' x))
  change Integrable (fun x => D x * F x) (R : Measure Ω) at hk
  have h : (∫ _x : Ω, (1:ℝ) ∂(R : Measure Ω)) = 1 := by simp
  rw [← integral_sub hj hk,← h,← integral_sub (integrable_const _) hi,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae (hj.sub hk).norm ((integrable_const _).sub hi)
  filter_upwards with x
  change ‖F x - D x*F x‖ ≤ 1-D x
  have hn := sub_nonneg.mpr (hd' x).2
  rw [show F x-D x*F x = (1-D x)*F x by ring,
    Real.norm_of_nonneg (mul_nonneg hn (hf' x).1)]
  exact mul_le_of_le_one_right hn (hf' x).2

def gate (X : Ω → Fin d → ℝ) (δ : ℝ) (x : Ω) := ∏ i, clip δ (X x i)

theorem Negative.laplace (h : Negative P Q X)
    (hm : ∀ i, Measurable (fun x => X x i)) (hx : ∀ x i, 0 ≤ X x i)
    (hq : ∀ᵐ x ∂(Q : Measure Ω), ∀ i, osc (X x i) ≠ 0)
    (c : Fin d → ℝ) (hc : ∀ i, 0 ≤ c i) :
    Matches P Q (fun x => ∏ i, damp (c i) (X x i)) := by
  let F (x : Ω) := ∏ i, damp (c i) (X x i)
  have hf : Measurable F := by
    apply Finset.measurable_prod
    intro i _
    exact (show Continuous (damp (c i)) by unfold damp; fun_prop).measurable.comp (hm i)
  have hf' (x) : F x ∈ Icc (0 : ℝ) 1 := unit_prod _ _ fun i => damp_mem (hc i) (hx x i)
  have hd {δ : ℝ} (hd : 0 < δ) : Measurable (gate X δ) :=
    Finset.measurable_prod _ fun i _ => (clip_cont hd).measurable.comp (hm i)
  have hd' {δ : ℝ} (hd : 0 < δ) (x) : gate X δ x ∈ Icc (0 : ℝ) 1 :=
    unit_prod _ _ fun i => clip_mem hd (hx x i)
  have ht : Tendsto (fun δ => ∫ x, gate X δ x ∂Q) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have hp : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
    have ht := tendsto_integral_filter_of_dominated_convergence
      (μ := (Q : Measure Ω)) (F := gate X) (f := fun _ => (1:ℝ)) (fun _ => (1:ℝ))
      (hp.mono fun _ he => (hd he).aestronglyMeasurable)
      (hp.mono fun _ he => ae_of_all _ fun x =>
        (Real.norm_of_nonneg (hd' he x).1).le.trans (hd' he x).2)
      (integrable_const _) (hq.mono fun x hne => by
        simpa only [gate,Finset.prod_const_one] using
          tendsto_finsetProd Finset.univ (fun i _ => clip_limit (hne i)))
    simpa using ht
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hδ,he'⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
    (ht.eventually_const_lt (show 1-ε/4 < 1 by linarith))).exists
  have h1 : Matches P Q (gate X δ) := by
    unfold gate
    simpa [trunc,damp] using h.product hm hx hδ (fun _ => 0) (fun _ => le_rfl)
  have h2 : Matches P Q (fun x => gate X δ x * F x) := by
    simpa only [trunc,Finset.prod_mul_distrib,gate,F] using h.product hm hx hδ c hc
  filter_upwards [h1.eventually_const_lt he',
    Metric.tendsto_nhds.mp h2 (ε/4) (by positivity)] with T hT hT'
  change dist (∫ x, F x ∂P T) (∫ x, F x ∂Q) < ε
  rw [Real.dist_eq,abs_lt] at hT' ⊢
  have h₁ := abs_le.mp (cutoff_error Q (hd hδ) (hd' hδ) hf hf')
  have h₂ := abs_le.mp (cutoff_error (P T) (hd hδ) (hd' hδ) hf hf')
  constructor <;> linarith
open RiemannResearch.RH.Pareto.ResidueMellin
  (modeWeight tailMode modeWeight_nonneg modeWeight_one neg_mode)

def adjacent (m : ℕ) (y : ℝ) := modeWeight y m

theorem adjacent_mem (m : ℕ) {y : ℝ} (hy : 0 ≤ y) : adjacent m y ∈ Icc (0 : ℝ) 1 := by
  refine ⟨modeWeight_nonneg hy _,?_⟩
  have hm := modeWeight_one hy
  exact (hm.summable.le_tsum m (fun j _ => modeWeight_nonneg hy j)).trans_eq hm.tsum_eq

theorem adjacent_cont (m : ℕ) : Continuous (adjacent m) := by
  have hc (k : ℕ) : Continuous (fun y => tailMode y k) := by
    by_cases hk : k = 0
    · simp only [tailMode,hk,if_true]
      exact continuous_const
    · simp only [tailMode,if_neg hk,mode]; fun_prop
  exact (hc m).sub (hc _)

theorem adjacent_known {C : (ℝ → ℝ) → Prop} (h : Stable C)
    (ha : ∀ m : ℕ, 0 < m → C (adjacent m)) : Known C := by
  intro m hm
  have hc (n : ℕ) : C (fun y => ∑ i ∈ Finset.range n, adjacent (m+i) y) := by
    induction n with
    | zero => simpa using h.zero
    | succ n ih =>
      simp_rw [Finset.sum_range_succ]
      exact h.add ih (ha _ (by omega))
  apply h.close
  intro ε he
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  refine ⟨_,hc n,?_⟩
  intro y hy
  have hs : (∑ i ∈ Finset.range n, adjacent (m+i) y) =
      tailMode y m - tailMode y (m+n) := by
    simpa only [adjacent,modeWeight,Nat.add_assoc,Nat.add_zero] using
      Finset.sum_range_sub' (fun i => tailMode y (m+i)) n
  rw [hs,tailMode,tailMode,if_neg hm.ne',if_neg (by omega : m+n ≠ 0),sub_sub_cancel,
    abs_of_nonneg (mode_mem _ _).1,neg_mode hy (by omega)]
  have hy' : 1 ≤ y+((m+n:ℕ):ℝ) := by
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    push_cast; linarith
  have hπ : 1 ≤ Real.pi^2 := by nlinarith [Real.pi_gt_three]
  have hl : (n:ℝ) ≤ Real.pi^2*(y+((m+n:ℕ):ℝ))^2 := by
    apply le_trans _ (le_mul_of_one_le_left (sq_nonneg _) hπ)
    push_cast at *
    nlinarith
  have hn' := (div_lt_iff₀ he).mp hn
  have hpos : 0 < Real.pi^2*(y+((m+n:ℕ):ℝ))^2 := by nlinarith
  rw [div_le_iff₀ hpos]
  exact (osc_mem y).2.trans (hn'.le.trans (by rw [mul_comm]; gcongr))
theorem negative_from_adjacent (hm : ∀ i, Measurable (fun x => X x i))
    (hx : ∀ x i, 0 ≤ X x i)
    (h : ∀ m : Fin d → ℕ, (∀ i, 0 < m i) → Matches P Q (fun x => ∏ i, adjacent (m i) (X x i))) :
    Negative P Q X := by
  intro m hpos
  apply replace_product hm hx adjacent (fun i => mode (-(m i:ℤ))) adjacent_cont
    (fun i => by unfold mode; fun_prop) (fun k y hy => adjacent_mem k hy)
    (fun i y _ => mode_mem _ _) h
  intro i W hw hw' hn
  have ha : ∀ n : ℕ, 0 < n → Approximable (Good P Q (fun x => X x i) W) (adjacent n) := by
    intro n hn'
    apply approx_of
    refine ⟨?_,hn n hn'⟩
    exact fun R => integrable_unit R (hw.mul ((adjacent_cont n).measurable.comp (hm i)))
      (fun x => unit_mul (hw' x) (adjacent_mem _ (hx x i)))
  apply approx_good (adjacent_known (good_stable P Q _ W) ha _ (hpos i)) (fun x => hx x i)
    (fun x => (abs_of_nonneg (hw' x).1).le.trans (hw' x).2)
  exact fun R => integrable_unit R (hw.mul ((show Continuous (mode (-(m i:ℤ))) by
    unfold mode; fun_prop).measurable.comp (hm i))) (fun x => unit_mul (hw' x) (mode_mem _ _))
end RiemannResearch.Analysis.NegativeModes
