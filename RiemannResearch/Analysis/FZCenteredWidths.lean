import RiemannResearch.Analysis.FZTwoWidths
import Mathlib.Tactic

/-!
# Two arbitrary incommensurable widths suffice

Each box average may carry an unknown additive constant depending on
height and width. The two constants can vary independently. The proof
uses only differences, endpoint anchoring and the positive Euclidean
algorithm. See Ford–Soundararajan–Zaharescu, Conjecture 1,
https://arxiv.org/abs/0805.2745.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate


def FlatBox (α : ℝ) (G : ℝ → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∃ m : ℝ, ∀ x : ℝ, 0 ≤ x →
    x + c / Real.log T ≤ 1 → |slide (residual α G T) (c / Real.log T) x - m| ≤ ε

theorem smaller_flat {F : ℝ → ℝ} (hi : Integrable F unitMeasure)
    {d e ε u v m : ℝ} (hd : 0 < d) (he : 0 < e) (hsmall : d + e ≤ 1 / 2)
    (hm : d * m = (d + e) * u - e * v)
    (hu : ∀ x : ℝ, 0 ≤ x → x + (d + e) ≤ 1 → |slide F (d + e) x - u| ≤ ε)
    (hv : ∀ x : ℝ, 0 ≤ x → x + e ≤ 1 → |slide F e x - v| ≤ ε)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x + d ≤ 1) :
    d * |slide F d x - m| ≤ (d + 2 * e) * ε := by
  have aux (a b : ℝ) (ha : |a - u| ≤ ε) (hb : |b - v| ≤ ε)
      (hs : (d + e) * a = d * slide F d x + e * b) : d * |slide F d x - m| ≤ (d + 2 * e) * ε := by
    rw [show d * |slide F d x - m| = |d * (slide F d x - m)| by rw [abs_mul, abs_of_pos hd],
      show d * (slide F d x - m) = (d + e) * (a - u) - e * (b - v) by linarith]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < d + e), abs_of_pos he]
    linarith [mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ d + e),
      mul_le_mul_of_nonneg_left hb he.le]
  by_cases ht : x ≤ 1 / 2
  · exact aux _ _ (hu x hx (by linarith)) (hv (x + d) (by linarith) (by linarith))
      (slide_split hi hx hd he (by linarith))
  · apply aux _ _ (hu (x - e) (by linarith) (by linarith)) (hv (x - e) (by linarith) (by linarith))
    have hs := slide_split hi (x := x - e) (by linarith) he hd (by linarith)
    rw [sub_add_cancel, add_comm e d] at hs
    linarith

theorem flat_sub {α c a : ℝ} {G : ℝ → ℝ} (hg : Continuous G)
    (ha : 0 < a) (hac : a < c) (h : FlatBox α G c) (h' : FlatBox α G a) :
    FlatBox α G (c - a) := by
  intro ε hε
  have hc := ha.trans hac
  let η := (c - a) * ε / (c + a)
  have hp : 0 < η := div_pos (mul_pos (sub_pos.mpr hac) hε) (by positivity)
  filter_upwards [h η hp, h' η hp, Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (2 * c))] with T hu hv hl
  let L := Real.log T
  have hL : 0 < L := by unfold L; linarith
  have he : (c - a) / L + a / L = c / L := by ring
  have hi : Integrable (residual α G T) unitMeasure :=
    (int_M α T).sub' (on_unit hg)
  have hd := div_pos (sub_pos.mpr hac) hL
  have hs : (c - a) / L + a / L ≤ 1 / 2 := by
    rw [he, div_le_iff₀ hL]
    change 2 * c ≤ L at hl
    linarith
  obtain ⟨u, hu⟩ := hu
  obtain ⟨v, hv⟩ := hv
  let d := (c - a) / L
  let e := a / L
  let m := ((d + e) * u - e * v) / d
  have hm : d * m = (d + e) * u - e * v := mul_div_cancel₀ _ hd.ne'
  refine ⟨m, fun x hx hx' => ?_⟩
  have hh := smaller_flat hi hd (div_pos ha hL) hs hm (by rw [he]; exact hu) hv hx hx'
  refine (mul_le_mul_iff_right₀ hd).mp (hh.trans_eq ?_)
  unfold η
  field_simp
  ring

theorem flat_of_small {α c : ℝ} {G : ℝ → ℝ} (h : BoxSmall α G c) :
    FlatBox α G c := by
  intro ε he
  filter_upwards [h ε he] with T ht
  exact ⟨0, fun x hx hx' => by simpa using ht x hx hx'⟩

theorem ramps_of_flat {α c : ℝ} {G : ℝ → ℝ} (h : FlatBox α G c) :
    RampUpper α G c 0 := by
  intro ε hε
  filter_upwards [h (ε / 2) (by positivity)] with T ht
  obtain ⟨m, ht⟩ := ht
  intro x hx hx'
  have hs : c / Real.log T ≤ 1 := by linarith
  have h1 := abs_le.mp (ht x hx hx')
  have h2 := abs_le.mp (ht (1 - c / Real.log T) (by linarith) (by linarith))
  have h3 := abs_le.mp (ht 0 le_rfl (by linarith))
  constructor <;> linarith

/-- A subtraction-closed set of positive reals either approaches zero or
has a positive generator. -/
theorem small_of_irrational_pair {S : Set ℝ} (hp : ∀ x ∈ S, 0 < x)
    (hs : ∀ x ∈ S, ∀ y ∈ S, y < x → x - y ∈ S) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S)
    (hi : Irrational (a / b)) {δ : ℝ} (hd : 0 < δ) : ∃ w ∈ S, w < δ := by
  by_contra! h
  have hne : S.Nonempty := ⟨a, ha⟩
  have hbd : BddBelow S := ⟨δ, h⟩
  obtain ⟨w, hw, hw'⟩ := exists_lt_of_csInf_lt hne (show sInf S < sInf S + δ by linarith)
  have hw0 := hp w hw
  have hmin (x : ℝ) (hx : x ∈ S) : w ≤ x := by
    by_contra! hh
    linarith [csInf_le hbd hx, h (w - x) (hs w hw x hx hh)]
  have mult (n : ℕ) (x : ℝ) (hx : x ∈ S) (hn : x ≤ (n : ℝ) * w) :
      ∃ j : ℕ, 0 < j ∧ x = (j : ℝ) * w := by
    induction n generalizing x with
    | zero => norm_num at hn; linarith [hp x hx]
    | succ n ih =>
      rcases (hmin x hx).eq_or_lt with he|he
      · exact ⟨1, by decide, by simpa using he.symm⟩
      push_cast at hn
      obtain ⟨j, hj, hj'⟩ := ih (x - w) (hs x hx w hw he) (by linarith)
      exact ⟨j + 1, by omega, by push_cast; linarith⟩
  have allmult (x : ℝ) (hx : x ∈ S) : ∃ j : ℕ, 0 < j ∧ x = (j : ℝ) * w := by
    obtain ⟨n, hn⟩ := exists_nat_gt (x / w)
    exact mult n x hx ((div_lt_iff₀ hw0).mp hn).le
  obtain ⟨i, hi', hiw⟩ := allmult a ha
  obtain ⟨j, hj', hjw⟩ := allmult b hb
  apply hi
  refine ⟨(i : ℚ) / j, ?_⟩
  rw [hiw, hjw]
  push_cast
  field_simp

theorem interval_iff_irrational_boxes {α a b : ℝ} {G : ℝ → ℝ} (hg : ContDiff ℝ 1 G)
    (h0 : G 0 = 0) (h1 : G 1 = 0) (ha : 0 < a) (hb : 0 < b) (hi : Irrational (a / b)) :
    IntervalLaw α G ↔ FlatBox α G a ∧ FlatBox α G b := by
  rw [interval_iff_uniform h0]
  refine ⟨fun h => ⟨flat_of_small (box_of_uniform ha h), flat_of_small (box_of_uniform hb h)⟩, ?_⟩
  rintro ⟨hu, hv⟩
  apply uniform_of_ramps hg h0 h1
  intro ε he
  let S := {x : ℝ | 0 < x ∧ FlatBox α G x}
  have hs : ∀ x ∈ S, ∀ y ∈ S, y < x → x - y ∈ S :=
    fun _ hx _ hy h => ⟨sub_pos.mpr h, flat_sub hg.continuous hy.1 h hx.2 hy.2⟩
  obtain ⟨w, hw, hlt⟩ := small_of_irrational_pair (S := S) (fun _ hx => hx.1) hs
    ⟨ha, hu⟩ ⟨hb, hv⟩ hi (by positivity : 0 < ε * (2 * Real.pi))
  exact ⟨w, 0, hw.1, le_rfl, by rw [zero_add]; exact (div_lt_iff₀ (by positivity)).mpr hlt,
    ramps_of_flat hw.2⟩

end RiemannResearch.Analysis.FZInterval
