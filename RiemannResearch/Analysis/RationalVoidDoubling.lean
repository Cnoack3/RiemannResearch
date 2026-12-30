import RiemannResearch.Analysis.ActualRationalJointVoid
import RiemannResearch.Probability.SineProcessExistence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Two rational widths for a void law

Source: user-provided argument, *Inverse Mellin coordinates after Palm
conditioning*, §5. Keep the two endpoint remainders separate. No uniform
arithmetic estimate over a growing list of widths is needed.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace RiemannResearch.Analysis.VoidDoubling

/-- Epsilon formulation of a lower limit comparison at two widths. -/
def Lower (F : ℝ → ℚ → ℝ) (V : ℚ → ℝ) : Prop :=
  ∀ q : ℚ, 0 < q → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
    V q - V (2*q) - ε ≤ F T q - F T (2*q)

/-- A fixed finite chain. The error budget is split anew at every step. -/
theorem chain {F : ℝ → ℚ → ℝ} {V : ℚ → ℝ} (h : Lower F V) (n : ℕ)
    {q : ℚ} (hq : 0 < q) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, V q - V (2^n*q) - ε ≤ F T q - F T (2^n*q) := by
  induction n generalizing ε with
  | zero => simp [he.le]
  | succ n ih =>
    filter_upwards [ih (half_pos he), h (2^n*q) (by positivity) _ (half_pos he)] with T ht hu
    rw [show (2:ℚ)^(n+1)*q = 2*(2^n*q) by ring]
    linarith

/-- Equivalent to all void probabilities along the ray. The conditions
on V are only needed along each fixed dyadic orbit. -/
theorem lower_iff {F : ℝ → ℚ → ℝ} {V : ℚ → ℝ}
    (bounds : ∀ q : ℚ, 0 < q → ∀ᶠ T : ℝ in atTop, F T q ∈ Icc (0:ℝ) 1)
    (wide : ∀ q : ℚ, 0 < q → Tendsto (fun n : ℕ => V (2^n*q)) atTop (𝓝 0))
    (thin : ∀ q : ℚ, 0 < q → Tendsto (fun n : ℕ => V (q/2^n)) atTop (𝓝 1)) :
    Lower F V ↔ ∀ q : ℚ, 0 < q → Tendsto (fun T => F T q) atTop (𝓝 (V q)) := by
  constructor
  · intro h q hq
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨n, hn⟩ := ((wide q hq).eventually_lt_const (half_pos he)).exists
    obtain ⟨m, hm⟩ := ((thin q hq).eventually_const_lt
      (show 1 - ε/2 < 1 by linarith)).exists
    have hp : 0 < q / 2^m := by positivity
    filter_upwards [chain h n hq (half_pos he), chain h m hp (half_pos he),
      bounds (2^n*q) (by positivity), bounds _ hp] with T h₁ h₂ h₃ h₄
    rw [show (2:ℚ)^m*(q/2^m) = q by field_simp] at h₂
    rw [Real.dist_eq, abs_lt]
    constructor
    · linarith [h₃.1]
    · linarith [h₄.2]
  · intro h q hq ε he
    exact (((h q hq).sub (h _ (by positivity : (0:ℚ) < 2*q))).eventually_const_lt
      (show V q - V (2*q) - ε < V q - V (2*q) by linarith)).mono fun _ ht => ht.le

end RiemannResearch.Analysis.VoidDoubling

namespace RiemannResearch.Analysis.AriasRodgersHeight
open RiemannResearch.Probability.OrderedPalm VoidDoubling

/-- The left endpoints stay fixed, even when components merge. A length
zero represents an omitted interval. -/
def ends {k : ℕ} (a l : Fin k → ℚ) (q : ℚ) := fun i => a i + q*l i

def holes {k : ℕ} (a l : Fin k → ℚ) (T : ℝ) (q : ℚ) :=
  (unfoldedLaw T).real {m | m (rationalUnionWindow a (ends a l q)).carrier = 0}

def reference {k : ℕ} (a l : Fin k → ℚ) (q : ℚ) :=
  rationalSineHole a (ends a l q)

private theorem ref_limit {P : Measure Config} [IsProbabilityMeasure P]
    (hs : SineVoidLaw P) {k : ℕ} (a l : Fin k → ℚ) (u : ℕ → ℚ) (c : ℝ)
    (h : ∀ x : Config, ∀ᶠ n in atTop,
      (void (rationalUnionWindow a (ends a l (u n))).carrier).indicator
        (fun _ => (1:ℝ)) x = c) :
    Tendsto (fun n => reference a l (u n)) atTop (𝓝 c) := by
  classical
  let E := fun n => void (rationalUnionWindow a (ends a l (u n))).carrier
  have hm (n : ℕ) : MeasurableSet (E n) :=
    measurableSet_void (rationalUnionWindow a (ends a l (u n))).measurable
  have hd := tendsto_integral_of_dominated_convergence
    (μ := P) (F := fun n => (E n).indicator (fun _ => (1:ℝ))) (f := fun _ => c)
    (fun _ => (1:ℝ)) (fun n => (measurable_const.indicator (hm n)).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun x => by
      by_cases hx : x ∈ E n <;> simp [hx])
    (ae_of_all _ fun x => tendsto_const_nhds.congr' ((h x).mono fun _ hx => hx.symm))
  simpa only [reference, rationalSineHole_eq_law hs, integral_indicator (hm _),
    integral_const, probReal_univ, smul_eq_mul, one_mul, mul_one,
    measureReal_restrict_apply MeasurableSet.univ, univ_inter, E] using hd

private theorem no_close_point (x : Config) (a : ℝ) :
    ∃ b > a, ∀ i, pos x i ∉ Ioc a b := by
  obtain ⟨j,hj⟩ := x.property.2.2.2.2 a
  have hex : ∃ n : ℕ, a < pos x (j+n) := by
    obtain ⟨i,hi⟩ := x.property.2.2.2.1 a
    exact ⟨(i-j).toNat, hi.trans_le (x.property.1.monotone (by omega))⟩
  let n := Nat.find hex
  obtain ⟨b,hb,hb'⟩ := exists_between (show a < pos x (j+n) from Nat.find_spec hex)
  refine ⟨b,hb,?_⟩
  rintro i ⟨hi,hi'⟩
  have hji : j < i := x.property.1.lt_iff_lt.mp (hj.trans hi)
  have hij : i < j+n := x.property.1.lt_iff_lt.mp (hi'.trans_lt hb')
  exact Nat.find_min hex (show (i-j).toNat < n by omega) (by
    rw [show j+((i-j).toNat : ℤ) = i by omega]; exact hi)

theorem reference_thin {P : Measure Config} [IsProbabilityMeasure P]
    (hs : SineVoidLaw P) {k : ℕ} (a l : Fin k → ℚ) (q : ℚ) :
    Tendsto (fun n : ℕ => reference a l (q/2^n)) atTop (𝓝 1) := by
  apply ref_limit hs
  intro x
  have ha (i : Fin k) : ∀ᶠ n : ℕ in atTop, ∀ j, pos x j ∉
      Ioc (a i : ℝ) (ends a l (q/2^n) i : ℝ) := by
    obtain ⟨b,hb,hb'⟩ := no_close_point x (a i)
    have hlim : Tendsto (fun n : ℕ => (ends a l (q/2^n) i : ℝ)) atTop (𝓝 (a i : ℝ)) := by
      simp only [ends, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
      simpa using (((tendsto_const_nhds (x := (q:ℝ))).div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))).mul_const
          (l i : ℝ)).const_add (a i : ℝ)
    filter_upwards [hlim.eventually_lt_const hb] with n hn j hj
    exact hb' j ⟨hj.1, hj.2.trans hn.le⟩
  filter_upwards [eventually_all.mpr ha] with n hn
  apply Set.indicator_of_mem
  intro j hj
  simp only [rationalUnionWindow, mem_iUnion, Finset.mem_univ, exists_prop, true_and] at hj
  obtain ⟨i,hi⟩ := hj
  exact hn i j hi

theorem reference_wide {P : Measure Config} [IsProbabilityMeasure P]
    (hs : SineVoidLaw P) {k : ℕ} (a l : Fin k → ℚ) (hl : ∃ i, 0 < l i)
    {q : ℚ} (hq : 0 < q) :
    Tendsto (fun n : ℕ => reference a l (2^n*q)) atTop (𝓝 0) := by
  apply ref_limit hs
  intro x
  obtain ⟨i,hi⟩ := hl
  obtain ⟨j,hj⟩ := x.property.2.2.2.1 (a i)
  have hlim : Tendsto (fun n : ℕ => (ends a l (2^n*q) i : ℝ)) atTop atTop := by
    simp only [ends, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat]
    have hg := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
    exact tendsto_atTop_add_const_left _ _ ((hg.atTop_mul_const
      (by exact_mod_cast hq : 0 < (q:ℝ))).atTop_mul_const (by exact_mod_cast hi : 0 < (l i:ℝ)))
  filter_upwards [hlim.eventually_ge_atTop (pos x j)] with n hn
  apply Set.indicator_of_notMem
  intro hm
  apply hm j
  exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨Finset.mem_univ _, hj, hn⟩⟩

/-- One comparison per rational list. Empty components have no effect. -/
def doubledHoleLower : Prop :=
  ∀ (k : ℕ) (a l : Fin k → ℚ), (∀ i, 0 ≤ l i) → (∃ i, 0 < l i) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
      reference a l 1 - reference a l 2 - ε ≤ holes a l T 1 - holes a l T 2

/-- Equation (15) with its full quantifiers, expressed using the actual
dyadic occurrence law. The realization is only used on the reference side. -/
theorem actualRationalHoleLimit_iff_doubled :
    actualRationalHoleLimit ↔ doubledHoleLower := by
  have hr := (ordinarySine_spec).1
  constructor
  · intro h k a l hl _ ε he
    have ht (q : ℚ) (hq : 0 < q) :
        Tendsto (fun T => holes a l T q) atTop (𝓝 (reference a l q)) :=
      h k a (ends a l q) fun i => le_add_of_nonneg_right (mul_nonneg hq.le (hl i))
    exact (((ht 1 one_pos).sub (ht 2 (by norm_num))).eventually_const_lt
      (show reference a l 1 - reference a l 2 - ε < reference a l 1 - reference a l 2
        by linarith)).mono fun _ hx => hx.le
  intro h k a b hab
  by_cases hp : ∃ i, a i < b i
  · let l := fun i => b i - a i
    have hl (i) : 0 ≤ l i := sub_nonneg.mpr (hab i)
    obtain ⟨i,hi⟩ := hp
    have hi' : 0 < l i := sub_pos.mpr hi
    have hlo : Lower (holes a l) (reference a l) := by
      intro q hq ε he
      have heq (u : ℚ) : ends a (fun j => q*l j) u = ends a l (u*q) := by
        funext j; unfold ends; ring
      have ht := h k a (fun j => q*l j) (fun j => mul_nonneg hq.le (hl j))
        ⟨i,mul_pos hq hi'⟩ ε he
      simpa only [holes, reference, heq, one_mul] using ht
    have hb : ∀ q : ℚ, 0 < q → ∀ᶠ T : ℝ in atTop, holes a l T q ∈ Icc (0:ℝ) 1 := by
      intro q _
      filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
      let _ := unfoldedLaw_probability ht
      exact ⟨measureReal_nonneg, measureReal_le_one⟩
    have ht := (lower_iff hb (fun q hq => reference_wide hr a l ⟨i,hi'⟩ hq)
      (fun q _ => reference_thin hr a l q)).mp hlo 1 one_pos
    have he : ends a l 1 = b := by funext j; simp [ends,l]
    simpa only [holes, reference, he] using ht
  · have hem : (rationalUnionWindow a b).carrier = ∅ := by
      ext x
      simp only [rationalUnionWindow, mem_iUnion, Finset.mem_univ, exists_prop, true_and,
        mem_Ioc, notMem_empty, iff_false]
      rintro ⟨i,hi,hj⟩
      exact hp ⟨i,by exact_mod_cast hi.trans_le hj⟩
    rw [rationalSineHole_eq_law hr, hem, show void ∅ = univ by ext x; simp [void],
      probReal_univ]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
    let _ := unfoldedLaw_probability ht
    simp

end RiemannResearch.Analysis.AriasRodgersHeight
