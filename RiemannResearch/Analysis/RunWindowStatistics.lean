import RiemannResearch.Analysis.RunWindowMedian
import RiemannResearch.Analysis.RunTriangleWindows
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# The middle order statistics and the polynomial lower test

Source: user-provided argument, Prime Windows and Fixed Zeros, §§2, 5.
-/

noncomputable section
open Filter
open scoped Topology ENNReal
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray

theorem polynomial_windows_iff_RH :
    (∃ᶠ j : ℕ in atTop, ∃ k : ℝ, 0 < k ∧ ∃ᶠ n : ℕ in atTop,
      (n:ℝ)^(-k) ≤ smallProbability j n) ↔ RiemannHypothesis := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨j,⟨k,hk,hp⟩,hj,hd⟩ := (h.and_eventually
      ((eventually_ge_atTop 4).and (above_threshold hn))).exists
    let a := (slopeRate j-1/j)/(jetOrder j:ℝ)
    have ha : 0 < a := div_pos (sub_pos.mpr hd)
      (Nat.cast_pos.mpr (jetOrder_pos ((by positivity : (0:ℝ) < 1/j).trans hd)))
    obtain ⟨C,hC,hdec⟩ := smallProbability_decay hj hd
    have ht := (((tendsto_const_nhds (x:=Real.log C)).div_atTop tendsto_natCast_atTop_atTop).add
      ((Real.log_div_self_tendsto_zero.comp tendsto_natCast_atTop_atTop).const_mul k))
    rw [mul_zero,add_zero] at ht
    obtain ⟨n,h₁,h₂,h₃,h₄⟩ := (hp.and_eventually (hdec.and
      ((ht.eventually_lt_const ha).and (eventually_gt_atTop 0)))).exists
    have hn' := Nat.cast_pos (α:=ℝ) |>.mpr h₄
    change Real.log C/n + k*(Real.log n/n) < a at h₃
    rw [← mul_div_assoc,← add_div,div_lt_iff₀ hn'] at h₃
    change smallProbability j n ≤ C * Real.exp (-(n*a)) at h₂
    have hl := Real.log_le_log (by positivity) (h₁.trans h₂)
    rw [Real.log_rpow hn',Real.log_mul hC.ne' (Real.exp_pos _).ne',Real.log_exp] at hl
    linarith
  · intro h
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop 4] with j hj
    refine ⟨1,one_pos,Eventually.frequently ?_⟩
    filter_upwards [smallProbability_of_RH h hj,eventually_ge_atTop 1] with n hn hn'
    rw [hn,Real.rpow_neg_one]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hn')

private theorem lower_middle {α : Type*} [LinearOrder α] (f : ℕ → α)
    (s : Finset ℕ) (hs : s.Nonempty) :
    ∃ i ∈ s, s.card ≤ 2*(s.filter (fun m => f m ≤ f i)).card ∧
      s.card < 2*(s.filter (fun m => f i ≤ f m)).card := by
  classical
  let L := fun i => s.filter (fun m => f m ≤ f i)
  let S := s.filter (fun i => s.card ≤ 2*(L i).card)
  obtain ⟨j,hj,hj'⟩ := Finset.exists_max_image s f hs
  have he : L j = s := Finset.filter_true_of_mem hj'
  have hn : S.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨hj,by rw [he]; omega⟩⟩
  obtain ⟨i,hi,hi'⟩ := Finset.exists_min_image S f hn
  obtain ⟨hm,hc⟩ := Finset.mem_filter.mp hi
  refine ⟨i,hm,hc,?_⟩
  let R := s.filter (fun m => f i ≤ f m)
  let T := s.filter (fun m => ¬f i ≤ f m)
  have hc' : R.card + T.card = s.card := Finset.card_filter_add_card_filter_not _
  change s.card < 2*R.card
  by_contra! h
  have ht : T.Nonempty := Finset.card_pos.mp (by have := Finset.card_pos.mpr hs; omega)
  obtain ⟨k,hk,hk'⟩ := Finset.exists_max_image T f ht
  have hsub : T ⊆ L k := by
    intro m hm'
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm').1,hk' m hm'⟩
  have hk'' : k ∈ S := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1,
    by have := Finset.card_le_card hsub; omega⟩
  exact (Finset.mem_filter.mp hk).2 (hi' k hk'')

/-- Both middle choices exist at every nonempty cutoff. -/
theorem middle_choices {M : ℕ} (hM : 2 ≤ M) :
    (∃ i ∈ Finset.Icc 2 M, IsWindowMedian M (windowExponent (i^2)) ∧
      (Finset.Icc 2 M).card < 2*(squareHead
        (fun m => windowExponent (i^2) ≤ windowExponent (m^2)) M).card) ∧
    (∃ i ∈ Finset.Icc 2 M, IsWindowMedian M (windowExponent (i^2)) ∧
      (Finset.Icc 2 M).card < 2*(squareHead
        (fun m => windowExponent (m^2) ≤ windowExponent (i^2)) M).card) := by
  classical
  have hs : (Finset.Icc 2 M).Nonempty := ⟨2,Finset.mem_Icc.mpr ⟨le_rfl,hM⟩⟩
  have hfilter (P : ℕ → Prop) [DecidablePred P] :
      ((Finset.Icc 2 M).filter P) = squareHead P M := by
    ext m
    rw [Finset.mem_filter,Finset.mem_Icc,mem_squareHead]
  constructor
  · obtain ⟨i,hi,hl,hr⟩ := lower_middle (fun m => windowExponent (m^2)) _ hs
    rw [hfilter] at hl hr
    exact ⟨i,hi,⟨hl,hr.le⟩,hr⟩
  · obtain ⟨i,hi,hl,hr⟩ := lower_middle
      (fun m => OrderDual.toDual (windowExponent (m^2))) _ hs
    rw [hfilter] at hl hr
    exact ⟨i,hi,⟨hr.le,hl⟩,hr⟩

end RiemannResearch.Analysis.PrimeRuns
