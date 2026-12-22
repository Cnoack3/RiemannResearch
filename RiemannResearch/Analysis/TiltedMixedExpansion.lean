/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TiltedColumn
import RiemannResearch.Analysis.TiltedBandwidth
import RiemannResearch.Analysis.TiltedPrimeOrdinate
import RiemannResearch.Analysis.TiltedPrimorial
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.UnifiedPrimeOrdinate
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The tilted expansion with all tied labels retained

Source: Sections 4 and 6 of THEOREM_CATALOG_TILTED_PRIME_ORDINATE_20261222.md.
The finite enclosure keeps separate the arithmetic, marking and exponential errors.
-/

noncomputable section
open Filter Finset Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.TiltedPrimeOrdinate
open ActualZeroOrdinate UnifiedPrimeOrdinate OrdinateCollisionCertificate

theorem exp_quadratic (x : ℝ) :
    Real.exp x ≤ 1 + x + x^2 * Real.exp |x| / 2 := by
  let C := Real.exp |x|
  let f (t : ℝ) := 1 + t + t^2 * C / 2 - Real.exp t
  have hd (t : ℝ) : HasDerivAt f (1 + t*C - Real.exp t) t := by
    have ht := hasDerivAt_id' t
    convert (((ht.const_add 1).add (((ht.pow 2).mul_const C).div_const 2)).sub
      (Real.hasDerivAt_exp t)) using 1
    <;> first | rfl | ring
  have h0 : f 0 = 0 := by simp [f]
  suffices h : f 0 ≤ f x by
    rw [h0] at h
    exact sub_nonneg.mp h
  rcases le_total 0 x with hx|hx
  · have hm : MonotoneOn f (Set.Icc 0 x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun t _ => (hd t).continuousAt.continuousWithinAt
      · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
      intro t ht
      obtain ⟨ht₀,ht₁⟩ := Set.mem_Icc.mp (interior_subset ht)
      rw [(hd t).deriv]
      have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at he
      have hc : Real.exp t ≤ C := Real.exp_le_exp.mpr (ht₁.trans (le_abs_self x))
      nlinarith [mul_le_mul_of_nonneg_left hc ht₀]
    exact hm ⟨le_rfl,hx⟩ ⟨hx,le_rfl⟩ hx
  · have hm : AntitoneOn f (Set.Icc x 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · exact fun t _ => (hd t).continuousAt.continuousWithinAt
      · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
      intro t ht
      have ht₁ := (Set.mem_Icc.mp (interior_subset ht)).2
      rw [(hd t).deriv]
      have hc : 1 ≤ C := Real.one_le_exp_iff.mpr (abs_nonneg x)
      nlinarith [mul_le_mul_of_nonpos_left hc ht₁, Real.add_one_le_exp t]
    exact hm ⟨le_rfl,hx⟩ ⟨hx,le_rfl⟩ hx

section Finite
variable {ι : Type*} [Fintype ι]

def multiplicity (y : ι → ℝ) (i : ι) : ℝ :=
  ((univ.filter fun j => y j = y i).card : ℝ)

def weighted (y v : ι → ℝ) : ℝ := ∑ i, multiplicity y i * v i

def collision (y : ι → ℝ) : ℝ := ∑ i, (multiplicity y i - 1)

def quadError (y u : ι → ℝ) := weighted y fun i => (u i)^2 * Real.exp |u i| / 2

theorem weighted_avg (y v : ι → ℝ) :
    (∑ i, ∑ j ∈ univ.filter (fun j => y j = y i), (v i + v j)/2) = weighted y v := by
  have hl : (∑ i, ∑ _j ∈ univ.filter (fun j => y j = y i), v i) = weighted y v := by
    simp only [weighted, multiplicity, sum_const, nsmul_eq_mul]
  have hr : (∑ i, ∑ j ∈ univ.filter (fun j => y j = y i), v j) = weighted y v := by
    rw [← hl]
    simp only [sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      by_cases he : y i = y j
      · rw [if_pos he, if_pos he.symm]
      · rw [if_neg he, if_neg (Ne.symm he)]
  simp only [← sum_div, sum_add_distrib, hl, hr, add_self_div_two]

theorem linear_eval (y u : ι → ℝ) :
    weighted y (fun i => 1 + u i) =
      (Fintype.card ι : ℝ) + collision y + weighted y u := by
  simp only [weighted, collision, mul_add, mul_one, sum_add_distrib, sum_sub_distrib,
    sum_const, card_univ, nsmul_eq_mul]
  ring

theorem tie_enclosure (y u : ι → ℝ) :
    (Fintype.card ι : ℝ) + collision y + weighted y u ≤ tieMass y u ∧
    tieMass y u ≤ (Fintype.card ι : ℝ) + collision y + weighted y u + quadError y u := by
  rw [← linear_eval, ← weighted_avg, tieMass, quadError, ← weighted_avg]
  constructor
  · refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    linarith [Real.add_one_le_exp ((u i + u j)/2)]
  · rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have h := sq_nonneg (Real.exp (u i/2) - Real.exp (u j/2))
    have hs (x : ℝ) : Real.exp (x/2)^2 = Real.exp x := by
      rw [pow_two, ← Real.exp_add, add_halves]
    rw [sub_sq, hs, hs,
      show (2:ℝ) * Real.exp (u i/2) * Real.exp (u j/2) =
        2 * Real.exp ((u i + u j)/2) by rw [add_div, Real.exp_add, mul_assoc]] at h
    linarith [exp_quadratic (u i), exp_quadratic (u j)]

def excessInf (y u : ι → ℝ) : ℝ :=
  sInf {z : ℝ | ∃ R : ℝ, 0 < R ∧ max (energy y u R) (energy y (-u) R) = z} -
    (Fintype.card ι : ℝ)

theorem two_sign_error (y u : ι → ℝ) :
    0 ≤ excessInf y u - (collision y + |weighted y u|) ∧
    excessInf y u - (collision y + |weighted y u|) ≤ quadError y u := by
  obtain ⟨hp,hp'⟩ := tie_enclosure y u
  obtain ⟨hm,hm'⟩ := tie_enclosure y (-u)
  have hneg : weighted y (-u) = -weighted y u := by
    simp only [weighted, Pi.neg_apply, mul_neg, sum_neg_distrib]
  have he : quadError y (-u) = quadError y u := by
    simp only [quadError, Pi.neg_apply, neg_sq, abs_neg]
  rw [hneg] at hm hm'
  rw [he] at hm'
  rw [excessInf, common_band_inf]
  have h1 := le_max_left (tieMass y u) (tieMass y (-u))
  have h2 := le_max_right (tieMass y u) (tieMass y (-u))
  constructor
  · rcases le_total 0 (weighted y u) with h|h
    · rw [abs_of_nonneg h]
      linarith
    · rw [abs_of_nonpos h]
      linarith
  · rcases le_total (tieMass y u) (tieMass y (-u)) with h|h
    · rw [max_eq_right h]
      linarith [neg_le_abs (weighted y u)]
    · rw [max_eq_left h]
      linarith [le_abs_self (weighted y u)]

/-- Retain the exact multiplicity and the two sources of mark error. -/
theorem mixed_enclosure (y u : ι → ℝ) {b N S L A δ ε : ℝ} (hb : 0 < b) (hn : 0 < N)
    (F P : ι → ℝ) (hf : ∀ i, 0 ≤ F i)
    (hu : ∀ i, u i = b * (P i * F i - S) / N)
    (hp : ∀ i, |P i - A| ≤ δ) (ha : |A - L| ≤ ε) :
    let U := weighted y F / N
    let V := weighted y (fun _ => 1) / N
    |excessInf y u - (collision y + b * |L * U - S * V|)| ≤
      quadError y u + b * (δ + ε) * U := by
  dsimp only
  let v (i : ι) := b * (L * F i - S) / N
  have hv : weighted y v = b * (L * (weighted y F / N) -
      S * (weighted y (fun _ => 1) / N)) := by
    unfold weighted
    rw [sum_div, sum_div, mul_sum, mul_sum, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun i _ => by unfold v; ring
  have hsmall : |weighted y u - weighted y v| ≤
      b * (δ+ε) * (weighted y F / N) := by
    unfold weighted
    rw [← sum_sub_distrib, ← mul_div_assoc, mul_sum, sum_div]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    have h := (abs_sub_le (P i) A L).trans (add_le_add (hp i) ha)
    have hmi : 0 ≤ multiplicity y i := by unfold multiplicity; positivity
    rw [hu, show multiplicity y i * (b * (P i * F i - S) / N) -
        multiplicity y i * v i = (P i - L) * (b * (multiplicity y i * F i) / N) by
          unfold v; ring, abs_mul, abs_of_nonneg
            (div_nonneg (mul_nonneg hb.le (mul_nonneg hmi (hf i))) hn.le)]
    refine (mul_le_mul_of_nonneg_right h
      (div_nonneg (mul_nonneg hb.le (mul_nonneg hmi (hf i))) hn.le)).trans ?_
    exact le_of_eq (by ring)
  have hr := (abs_sub_abs_le_abs_sub (weighted y u) (weighted y v)).trans hsmall
  have hl := abs_sub_abs_le_abs_sub (weighted y v) (weighted y u)
  rw [abs_sub_comm (weighted y v)] at hl
  have hl' := hl.trans hsmall
  rw [hv, abs_mul, abs_of_pos hb] at hr hl'
  obtain ⟨hh,hh'⟩ := two_sign_error y u
  rw [abs_le]
  constructor <;> linarith only [hh, hh', hr,hl']

end Finite

open TiltedPrimorial

def U (p : Probe) (T : ℝ) := weighted (copyOrdinate T) (response p T) / (Ncount 0 T : ℝ)
def Vzero (T : ℝ) := weighted (copyOrdinate T) (fun _ => 1) / (Ncount 0 T : ℝ)

theorem Vzero_eq {T : ℝ} (hn : 0 < Ncount 0 T) :
    Vzero T = 1 + collision (copyOrdinate T) / (Ncount 0 T : ℝ) := by
  have he := linear_eval (copyOrdinate T) (fun _ => 0)
  simp only [add_zero, card_copies] at he
  have hz : weighted (copyOrdinate T) (fun _ => 0) = 0 := by simp [weighted]
  rw [hz, add_zero] at he
  rw [Vzero, he, add_div, div_self (by positivity : (Ncount 0 T : ℝ) ≠ 0)]

def markError (C : ℝ) (X : ℕ) (T : ℝ) : ℝ :=
  let δ := columnBudget C (3*X) T (Real.log X)
  (Real.log X)^twin.card * ((twin.card : ℝ)*δ*(1+δ)^(twin.card - 1))

/-- Finite form of (5). The estimate holds at every sufficiently large X
and at *all* heights at least nine with nonempty occurrence list. -/
theorem mixed_error_RH (rh : RiemannHypothesis) {c : ℝ} (hc : Comparison c) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ T : ℝ, 9 ≤ T →
      0 < Ncount 0 T → ∀ (p : Probe) (b : ℝ), 0 < b →
      let y := copyOrdinate T
      let u := tilt twin X p b T
      |excessInf y u - (collision y + b * |(mainTerm X + residual X) * U p T -
        model twin p * Vzero T|)| ≤ quadError y u +
          b * (markError C X T + K * Real.exp (-c * M X)) * U p T := by
  obtain ⟨C,hC,h⟩ := signal_budget_RH rh
  obtain ⟨K,hK,hK'⟩ := expansion hc
  refine ⟨C,K,hC,hK,?_⟩
  filter_upwards [eventually_gt_atTop 1, hK'] with X hx ha
  intro T ht hn p b hb
  have hd : ∀ d ∈ twin, d - 1 ≤ X := by
    intro d hD
    simp [twin] at hD
    omega
  exact mixed_enclosure (copyOrdinate T) (tilt twin X p b T)
    (S := model twin p) (δ := markError C X T) hb
    (by positivity : (0:ℝ) < Ncount 0 T) (response p T)
    (fun i => signal twin X T (copyOrdinate T i))
    (response_nonneg p T) (fun _ => rfl) (fun i => h twin X T _ hx ht hd) ha

end RiemannResearch.Analysis.TiltedPrimeOrdinate
