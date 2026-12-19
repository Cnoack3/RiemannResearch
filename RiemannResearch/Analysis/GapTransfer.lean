import RiemannResearch.Analysis.RankedParity
import RiemannResearch.Analysis.AlternatingRanks
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # From many short forward gaps to an alternating lower bound

Source: user discussion of the signed pair identity. The finite inequality
is independent of any zeta hypothesis. For the external short-gap input
see Durkan and Pearce-Crump, arXiv:2610.28527, Theorem 2.
-/

noncomputable section
open Finset MeasureTheory
namespace RiemannResearch.Analysis.AlternatingGaps
variable {Ω : Type*}

/-- The total pair contribution has no sign ambiguity even for a union
of windows. Selection takes place before the points are ranked. -/
theorem debt_identity (s : Finset ℝ) (C : ℝ → Set Ω) (t : Ω)
    [DecidablePred (fun x => t ∈ C x)] :
    (∑ x ∈ s, ∑ y ∈ s with x < y, pairTerm s C x y t) =
      ((((s.filter (fun x => t ∈ C x)).card / 2 : ℕ)) : ℝ) := by
  have he : (∑ x ∈ s, active C t x) = ((s.filter (fun x => t ∈ C x)).card : ℝ) := by
    simp [active, Set.indicator]
  have hp := pair_expansion s C t
  rw [parity_eq, he] at hp
  have hq := parity_series (s.filter (fun x => t ∈ C x)).card 0
  rw [rank_exact] at hq
  linarith

/-- A site need only have some later partner in the test. A later site
can serve more than once. The maximum active site never contributes. -/
theorem partner_count (u d : Finset ℝ) (f : ℝ → ℝ)
    (hd : ∀ x ∈ d, x ∈ u ∧ x < f x ∧ f x ∈ u) :
    d.card ≤ 2 * (u.card / 2) := by
  by_cases h : u.Nonempty
  · have hsub : d ⊆ u := fun x hx => (hd x hx).1
    have hn : u.max' h ∉ d := by
      intro hx
      obtain ⟨_,hlt,hmem⟩ := hd _ hx
      exact hlt.not_ge (le_max' u _ hmem)
    have hc : d.card < u.card := card_lt_card ⟨hsub,fun e => hn (e (max'_mem u h))⟩
    omega
  · have hsub : d ⊆ u := fun x hx => (hd x hx).1
    have hc := card_le_card hsub
    rw [not_nonempty_iff_eq_empty.mp h] at hc ⊢
    simpa using hc

def score (s : Finset ℝ) (h : ℝ) :=
  ∑ x ∈ s, ∑ y ∈ s with x < y, (-1 : ℝ)^(middle s x y).card * max (h - (y-x)) 0

/-- A finite transfer from counts of short forward gaps to the alternating
score. No uniform upper bound on local occupancy is used. -/
theorem partner_floor (s d : Finset ℝ) (f : ℝ → ℝ)
    {h a : ℝ}
    (hd : ∀ x ∈ d, x ∈ s ∧ f x ∈ s ∧ x < f x ∧ f x - x ≤ a) :
    (d.card : ℝ) * (h-a) ≤ 2 * score s h := by
  classical
  let b (x : ℝ) := (Set.Ico (f x-h) x).indicator (fun _ => (1 : ℝ))
  let g (x t : ℝ) := ∑ y ∈ s with x < y, pairTerm s (slide h) x y t
  have hib (x : ℝ) : Integrable (b x) :=
    (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (by simp))
  have hig (x : ℝ) : Integrable (g x) :=
    integrable_finsetSum _ fun y _ =>
      pair_int s (C := slide h) (fun _ => measurableSet_Ico) (fun _ => by simp [slide]) x y
  have hc (t : ℝ) : (∑ x ∈ d, b x t) ≤ 2 * ∑ x ∈ s, g x t := by
    unfold g
    rw [debt_identity]
    have he : (∑ x ∈ d, b x t) = ((d.filter fun x => t ∈ Set.Ico (f x-h) x).card : ℝ) := by
      simp [b, Set.indicator]
    rw [he]
    have hsub : ∀ x ∈ d.filter (fun x => t ∈ Set.Ico (f x-h) x),
        x ∈ s.filter (fun z => t ∈ slide h z) ∧ x < f x ∧
        f x ∈ s.filter (fun z => t ∈ slide h z) := by
      intro x hx
      obtain ⟨hxd, hxt⟩ := mem_filter.mp hx
      obtain ⟨hxs, hfs, hxf, _⟩ := hd x hxd
      exact ⟨mem_filter.mpr ⟨hxs, (sub_le_sub_right hxf.le h).trans hxt.1, hxt.2⟩, hxf,
        mem_filter.mpr ⟨hfs,hxt.1,hxt.2.trans hxf⟩⟩
    exact_mod_cast partner_count _ _ f hsub
  have hi := integral_mono (integrable_finsetSum d fun x _ => hib x)
    ((integrable_finsetSum s fun x _ => hig x).const_mul 2) hc
  rw [integral_const_mul, integral_finsetSum _ (fun x _ => hib x),
    integral_finsetSum _ (fun x _ => hig x)] at hi
  have hg (x : ℝ) : (∫ t, g x t) =
      ∑ y ∈ s with x < y, (-1 : ℝ)^(middle s x y).card * max (h - (y-x)) 0 := by
    unfold g
    rw [integral_finsetSum _ (fun y _ => pair_int s (C := slide h)
      (fun _ => measurableSet_Ico) (fun _ => by simp [slide]) x y)]
    refine sum_congr rfl fun y hy => ?_
    have he : pairTerm s (slide h) x y =
        (Set.Ico (y-h) x).indicator (fun _ => (-1 : ℝ)^(middle s x y).card) :=
      funext (slide_pair s h x y (mem_filter.mp hy).2)
    rw [he, integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ico, mul_comm, show x - (y-h) = h - (y-x) by ring]
  simp_rw [hg] at hi
  apply le_trans _ hi
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun x hx => ?_
  unfold b
  rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul,
    mul_one, Real.volume_real_Ico]
  exact le_max_of_le_left (by linarith [(hd x hx).2.2.2])

/-- Exact triangular test of the signed pair measure, without an assumption
on ties among distances and with the zero weights at the edges retained. -/
theorem score_curvature (s : Finset ℝ) (h : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    score s (h+r) - 2 * score s h + score s (h-r) =
      ∑ x ∈ s, ∑ y ∈ s with x < y,
        (-1 : ℝ)^(middle s x y).card * max (r - |h - (y-x)|) 0 := by
  have ramp (d : ℝ) : max (h+r-d) 0 - 2 * max (h-d) 0 + max (h-r-d) 0 =
      max (r - |h-d|) 0 := by
    rcases le_total d (h-r) with h1 | h1
    · rw [abs_of_nonneg (by linarith : 0 ≤ h-d), max_eq_left (by linarith : 0 ≤ h+r-d),
        max_eq_left (by linarith : 0 ≤ h-d), max_eq_left (by linarith : 0 ≤ h-r-d),
        max_eq_right (by linarith : r-(h-d) ≤ 0)]
      ring
    rcases le_total d h with h2 | h2
    · rw [abs_of_nonneg (by linarith : 0 ≤ h-d), max_eq_left (by linarith : 0 ≤ h+r-d),
        max_eq_left (by linarith : 0 ≤ h-d), max_eq_right (by linarith : h-r-d ≤ 0),
        max_eq_left (by linarith : 0 ≤ r-(h-d))]
      ring
    rcases le_total d (h+r) with h3 | h3
    · rw [abs_of_nonpos (by linarith : h-d ≤ 0), max_eq_left (by linarith : 0 ≤ h+r-d),
        max_eq_right (by linarith : h-d ≤ 0), max_eq_right (by linarith : h-r-d ≤ 0),
        max_eq_left (by linarith : 0 ≤ r-(-(h-d)))]
      ring
    · rw [abs_of_nonpos (by linarith : h-d ≤ 0), max_eq_right (by linarith : h+r-d ≤ 0),
        max_eq_right (by linarith : h-d ≤ 0), max_eq_right (by linarith : h-r-d ≤ 0),
        max_eq_right (by linarith : r-(-(h-d)) ≤ 0)]
      ring
  unfold score
  rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [← ramp]
  ring

end RiemannResearch.Analysis.AlternatingGaps
