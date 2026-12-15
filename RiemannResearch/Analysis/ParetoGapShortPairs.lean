import RiemannResearch.Analysis.ParetoGapPairing
import RiemannResearch.Analysis.ParetoGapObstruction
import RiemannResearch.Analysis.ParetoGapSurvival
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.InfiniteDyadicPrimePath
import RiemannResearch.Analysis.DyadicGapRoundingThreshold
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import RiemannResearch.Analysis.SignedPrimeTwoGapPalm
import RiemannResearch.RH.ParetoReflectedGap
import RiemannResearch.RH.ParetoReflectedTransport
import RiemannResearch.RH.ParetoWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A moment-free comparison by pairing only close singleton heights

Variant of §4 of Christian Noack's reflected Landau rows note. The cutoff
bounds the sum of squared moves by the cutoff times the available length.
Skipped pairs cost at most twice the available length divided by the cutoff
in the tie estimate. This gives an unconditional separation at width 1/2.
-/

noncomputable section
open Filter
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ParetoComparison
open RiemannResearch.RH.Pareto RiemannResearch.RH.Pareto.ReflectedTransport
open PrimeCountingWindow ActualZeroOrdinate MontgomeryPositiveGap ParetoGap
open InfiniteDyadicPrimePath (count count_atTop)

/-- A certificate of disjoint midpoint replacements, with exact squared cost. -/
inductive Edit : List ℂ → List ℂ → ℝ → Prop
  | nil : Edit [] [] 0
  | keep {x y c} (p : List ℂ) (h : Edit x y c) : Edit (p ++ x) (p ++ y) c
  | move {x y c} (s t : ℝ) (h : Edit x y c) :
      Edit (line s :: line t :: x) (line ((s + t) / 2) :: line ((s + t) / 2) :: y)
        ((t - s) ^ 2 + c)

variable {x y : List ℂ} {c : ℝ}

theorem Edit.same (h : Edit x y c) : y.map Complex.re = x.map Complex.re := by
  induction h with
  | nil => rfl
  | keep _ _ ih => simp [ih]
  | move s t _ ih => simp [line, ih]

theorem Edit.radial (h : Edit x y c) :
    y.map rootAmplitude = x.map rootAmplitude := by
  induction h with
  | nil => rfl
  | keep _ _ ih => simp [ih]
  | move s t _ ih =>
    simp only [List.map_cons, ih]
    rfl

theorem Edit.bound {V : Type*} [NormedAddCommGroup V] (h : Edit x y c) (f : ℂ → V) (K : ℝ)
    (hf : ∀ s t, ‖(f (line ((s + t) / 2)) + f (line ((s + t) / 2))) -
      (f (line s) + f (line t))‖ ≤ K * (t - s) ^ 2) :
    ‖total f y - total f x‖ ≤ K * c := by
  induction h with
  | nil => simp
  | keep p h ih => simpa only [total, List.map_append, List.sum_append,
      add_sub_add_left_eq_sub] using ih
  | move s t _ ih =>
    rw [mul_add]
    simp only [total, List.map_cons, List.sum_cons, ← add_assoc]
    rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add (hf s t) ih)

theorem Edit.ordered (h : Edit x y c) (ho : ParetoComparison.ordered x) :
    ParetoComparison.ordered y ∧ ∀ a : ℝ, (∀ z ∈ x, a ≤ z.im) → ∀ z ∈ y, a ≤ z.im := by
  induction h with
  | nil => simp [ParetoComparison.ordered]
  | keep p _ ih =>
    rw [ParetoComparison.ordered, List.pairwise_append] at ho
    obtain ⟨hh,hl⟩ := ih ho.2.1
    refine ⟨List.pairwise_append.mpr ⟨ho.1,hh,fun z hz => hl _ (ho.2.2 z hz)⟩, ?_⟩
    simp only [List.forall_mem_append]
    exact fun a h => ⟨h.1,hl a h.2⟩
  | @move x y c s t _ ih =>
    simp only [ParetoComparison.ordered, List.pairwise_cons, List.forall_mem_cons, line] at ho ⊢
    obtain ⟨hh,hl⟩ := ih ho.2.2
    have hm : ∀ z ∈ y, (s + t) / 2 ≤ z.im :=
      hl _ fun z hz => by linarith [ho.1.1, ho.2.1 z hz]
    refine ⟨⟨⟨le_rfl,hm⟩,hm,hh⟩, fun a h => ?_⟩
    exact ⟨by linarith [h.1,h.2.1], by linarith [h.1,h.2.1], hl _ h.2.2⟩

open ActualZeroOrdinate

/-- On each changed singleton the raw Landau multiplier is a pure phase. -/
def landau (u : ℝ) (z : ℂ) := Complex.exp ((u : ℂ) * (z - 1 / 2))

theorem landau_single (u t : ℝ) : landau u (line t) = ZeroOrdinate.phase u t := by
  rw [landau, exp_centered_eq]
  simp [line]

theorem Edit.landau_bound (h : Edit x y c) (u : ℝ) :
    ‖total (landau u) y - total (landau u) x‖ ≤ u ^ 2 / 4 * c := by
  apply h.bound
  intro a b
  simp only [landau_single]
  exact mid_phase _ _ _

/-- One fixed cutoff. The upper endpoint may be larger than the last height. -/
theorem edit_exists {δ : ℝ} (hδ : 0 < δ) (l : List Level) (a b : ℝ) (hab : a ≤ b)
    (ho : ordered (raw l)) (hi : ∀ z ∈ raw l, a ≤ z.im ∧ z.im ≤ b) :
    ∃ y c, Edit (raw l) y c ∧ 0 ≤ c ∧ c ≤ δ * (b - a) ∧
      ((raw l).length : ℝ) ≤ 3 * ties y + 1 + 2 * (b - a) / δ := by
  fun_induction paired l generalizing a with
  | case1 =>
    have hp : 0 ≤ 2 * (b - a) / δ := by have := sub_nonneg.mpr hab; positivity
    exact ⟨[],0,.nil,le_rfl,mul_nonneg hδ.le (sub_nonneg.mpr hab),by
      simp only [raw,List.length_nil,Nat.cast_zero,ties]; linarith⟩
  | case2 t =>
    have hp : 0 ≤ 2 * (b - a) / δ := by have := sub_nonneg.mpr hab; positivity
    refine ⟨[line t],0,Edit.keep [line t] .nil,le_rfl,
      mul_nonneg hδ.le (sub_nonneg.mpr hab),?_⟩
    simp only [raw,List.length_cons,List.length_nil,Nat.cast_add,Nat.cast_zero,Nat.cast_one,ties]
    linarith
  | case3 s t l ih =>
    simp only [raw, ordered, List.pairwise_cons, List.forall_mem_cons, line] at ho hi
    have hs : a ≤ s := hi.1.1
    have ht : s ≤ t := ho.1.1
    obtain ⟨y,c,h,hc,hc',hn⟩ := ih t hi.2.1.2 ho.2.2
      (fun z hz => ⟨ho.2.1 z hz,(hi.2.2 z hz).2⟩)
    rw [raw,raw]
    by_cases hd : t - s ≤ δ
    · refine ⟨_,_,Edit.move s t h,by positivity,?_,?_⟩
      · linarith [mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr ht),
          mul_le_mul_of_nonneg_left hs hδ.le]
      · have ht' := ties_mono [line ((s + t) / 2)] y
        rw [List.singleton_append] at ht'
        have he := (Nat.cast_le (α := ℝ)).mpr ht'
        rw [ties, if_pos rfl, List.length_cons, List.length_cons]
        push_cast
        linarith [div_le_div_of_nonneg_right (show 2 * (b - t) ≤ 2 * (b - a) by linarith) hδ.le]
    · refine ⟨_,_,Edit.keep [line s,line t] h,hc,?_,?_⟩
      · exact hc'.trans (mul_le_mul_of_nonneg_left (by linarith) hδ.le)
      · have he : (ties y : ℝ) ≤ ties ([line s,line t] ++ y) := by
          exact_mod_cast ties_mono [line s,line t] y
        rw [List.length_cons, List.length_cons]
        push_cast
        have hd' : 2 * (b - t) / δ + 2 ≤ 2 * (b - a) / δ := by
          field_simp
          linarith
        linarith
  | case4 s t p q v l ih =>
    simp only [raw,ordered,List.pairwise_cons,List.pairwise_append,List.forall_mem_cons,
      List.forall_mem_append] at ho hi
    obtain ⟨y,c,h,hc,hc',hn⟩ := ih a hab ho.2.2.1 hi.2.2
    refine ⟨_,_,Edit.keep (line s :: fibre t (p :: q :: v)) h,hc,hc',?_⟩
    have hu := ties_mono [line s] (fibre t (p :: q :: v) ++ y)
    have hv := fibre_ties t p (q :: v) y
    rw [List.singleton_append] at hu
    rw [List.length_cons] at hv
    have hu' := (Nat.cast_le (α := ℝ)).mpr hu
    have hv' := (Nat.cast_le (α := ℝ)).mpr hv
    simp only [raw, List.cons_append, List.length_cons, List.length_append,
      show (fibre t (p :: q :: v)).length = v.length + 2 by simp [fibre]]
    push_cast at hv' ⊢
    linarith [Nat.cast_nonneg (α := ℝ) v.length]
  | case5 t p q v l ih =>
    simp only [raw,ordered,List.pairwise_append,List.forall_mem_append] at ho hi
    obtain ⟨y,c,h,hc,hc',hn⟩ := ih a hab ho.2.1 hi.2
    refine ⟨_,_,Edit.keep (fibre t (p :: q :: v)) h,hc,hc',?_⟩
    have hv := fibre_ties t p (q :: v) y
    rw [List.length_cons] at hv
    have hv' := (Nat.cast_le (α := ℝ)).mpr hv
    rw [raw, List.length_append, show (fibre t (p :: q :: v)).length = v.length + 2 by simp [fibre]]
    push_cast at hv' ⊢
    linarith [Nat.cast_nonneg (α := ℝ) v.length]

def discrepancyTerm (x y : List ℂ) (n : ℕ) : ℝ :=
  paretoWeight n * ‖total (fun z => row z n) y - total (fun z => row z n) x‖ ^ 2

theorem Edit.norm_le (h : Edit x y c) (hc : 0 ≤ c) :
    Summable (discrepancyTerm x y) ∧
    Real.sqrt (∑' n, discrepancyTerm x y n) ≤ Real.sqrt fourth / 4 * c := by
  have hs := fourth_summable.mul_right ((c / 4)^2)
  have he (n : ℕ) : discrepancyTerm x y n ≤ paretoWeight n * ell n ^ 4 * (c / 4)^2 := by
    have hb := h.bound (fun z => row z n) (ell n ^ 2 / 4)
      (fun a b => by simp only [line_row]; exact mid_phase a b _)
    apply (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hb 2) (paretoWeight_pos n).le).trans_eq
    ring
  have hf : Summable (discrepancyTerm x y) := Summable.of_nonneg_of_le
    (fun n => mul_nonneg (paretoWeight_pos _).le (sq_nonneg _)) he hs
  refine ⟨hf, ?_⟩
  have hu := Real.sqrt_le_sqrt (hf.tsum_le_tsum he hs)
  have hn : 0 ≤ fourth :=
    tsum_nonneg fun n => mul_nonneg (paretoWeight_pos n).le (by positivity)
  rw [tsum_mul_right, ← fourth, Real.sqrt_mul hn, Real.sqrt_sq (by positivity)] at hu
  exact hu.trans_eq (by ring)

def budget := 8 * (2 * Real.pi + 1)

theorem edit_sample :
    ∀ᶠ T : ℝ in atTop, ∃ (y : List ℂ) (c : ℝ),
      Edit (sample T) y c ∧ 0 ≤ c ∧ c ≤ budget * T / Real.log T ∧ ordered y ∧
      y.length = count T ∧ ∀ L u : ℝ,
        (survivors L (1 / 2) u y : ℝ) / count T ≤ 5 / 6 := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), count_atTop.eventually_ge_atTop 4,
    ActualOrdinatePath.dyadic_gap_cost.eventually_lt_const
      (show 2 * Real.pi < 2 * Real.pi + 1 by linarith)] with T ht hn hb
  have ht' : 0 < T := by linarith
  have hl := Real.log_pos ht
  have hn' : (4 : ℝ) ≤ count T := by exact_mod_cast hn
  have hp : 0 < (count T : ℝ) := by linarith
  let δ := 8 * T / (count T : ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  have ho : ordered (raw (levels T)) := by rw [raw_levels]; exact sample_ordered T
  have hi : ∀ z ∈ raw (levels T), T ≤ z.im ∧ z.im ≤ 2 * T := by
    rw [raw_levels]
    intro z hz
    obtain ⟨ha,hb⟩ := (sample_mem _ _).mp hz
    exact ⟨hb.le,(mem_cutoff.mp ha).2.2⟩
  obtain ⟨y,c,h,hc,hc',hy⟩ := edit_exists hδ _ T (2 * T) (by linarith) ho hi
  rw [raw_levels] at h hy
  have he : y.length = count T := by
    have hh := congrArg List.length h.same
    simpa only [List.length_map, sample_length ht'.le] using hh
  refine ⟨y,c,h,hc,hc'.trans ?_,(h.ordered (sample_ordered T)).1,he,?_⟩
  · unfold budget δ
    rw [div_lt_iff₀ hp] at hb
    field_simp
    linarith [mul_lt_mul_of_pos_right hb ht']
  intro L u
  rw [sample_length ht'.le, show 2 * (2 * T - T) / δ = (count T : ℝ) / 4 by
    unfold δ; field_simp; ring] at hy
  have hh := survivors_ties L u (by norm_num : (0 : ℝ) ≤ 1 / 2) y
  rw [he] at hh
  have hh' := (Nat.cast_le (α := ℝ)).mpr hh
  rw [Nat.cast_add] at hh'
  rw [div_le_iff₀ hp]
  linarith

/-- A single modified sample works for every smooth test and the full
Pareto norm. The constants are independent of the test apart from M. -/
theorem moment_free :
    ∃ Y : ℝ → List ℂ,
      (∀ᶠ T : ℝ in atTop, ordered (Y T) ∧ (Y T).length = count T ∧
        (Y T).map rootAmplitude = (sample T).map rootAmplitude ∧
        Summable (discrepancyTerm (sample T) (Y T)) ∧
        Real.sqrt (∑' n, discrepancyTerm (sample T) (Y T) n) / T ≤
          Real.sqrt fourth / 4 * budget / Real.log T ∧
        ∀ (f g h : ℝ → ℝ), (∀ t, HasDerivAt f (g t) t) → (∀ t, HasDerivAt g (h t) t) →
          ∀ M, (∀ t, |h t| ≤ M) →
          |total (fun z => f z.im) (Y T) - total (fun z => f z.im) (sample T)| / T ≤
            M / 4 * budget / Real.log T) ∧
      ∀ u : ℝ → ℝ, ¬ Lower (fun T s =>
        (survivors (unfoldingScale T) s (u T) (Y T) : ℝ) / count T) (palmTwoGapVoid 0) := by
  classical
  obtain ⟨S,hS,he⟩ := eventually_iff_exists_mem.mp edit_sample
  let Y (T : ℝ) := if ht : T ∈ S then (he T ht).choose else []
  refine ⟨Y, ?_, ?_⟩
  · filter_upwards [hS, eventually_gt_atTop (1 : ℝ)] with T ht ht'
    have hp : 0 < T := by linarith
    rw [show Y T = _ from dif_pos ht]
    obtain ⟨c,h,hc,hb,ho,hn,_⟩ := (he T ht).choose_spec
    obtain ⟨hs,hq⟩ := h.norm_le hc
    refine ⟨ho,hn,h.radial,hs,?_,?_⟩
    · rw [div_le_iff₀ hp]
      exact hq.trans ((mul_le_mul_of_nonneg_left hb
        (by positivity : 0 ≤ Real.sqrt fourth / 4)).trans_eq (by ring))
    intro f g k hf hg M hM
    have hm : 0 ≤ M := (abs_nonneg _).trans (hM 0)
    rw [div_le_iff₀ hp, ← Real.norm_eq_abs]
    exact (h.bound (fun z => f z.im) (M / 4) (fun a b => by
      rw [Real.norm_eq_abs]; exact midpoint_smooth f g k hf hg hM a b)).trans
        ((mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ M / 4)).trans_eq (by ring))
  intro u h
  obtain ⟨b,hb,hb'⟩ := exists_between palm_half
  obtain ⟨T,ht,hT⟩ := ((show ∀ᶠ t in atTop, t ∈ S from hS).and
    (h (1 / 2) (by norm_num) b (by norm_num; exact hb'))).exists
  obtain ⟨_,_,_,_,_,_,hu⟩ := (he T ht).choose_spec
  change b ≤ (survivors _ _ _ (Y T) : ℝ) / _ at hT
  simp only [Y, dif_pos ht, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hT
  exact (not_le.mpr hb) (hT.trans (hu _ _))

end RiemannResearch.Analysis.ParetoComparison
