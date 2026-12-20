import RiemannResearch.Analysis.FZEdgeContour
import RiemannResearch.Analysis.FZEdgeDeletion
import RiemannResearch.Analysis.ActualZeroCountNormalization
import RiemannResearch.Analysis.ActualConsecutiveOrdinates
import RiemannResearch.Analysis.MicroscopicPairDeletion
import Mathlib.Tactic

/-!
# Removing the height averages without a spacing assumption

The discrepancy of the two cutoffs is a signed weight supported on at
most N(2H)+N(T+H)-N(T) labels among the copies through 2T. We first
select a rank and then make the fixed ratio H/T small.
-/
noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.AnnularPairs
open ActualZeroOrdinate ZeroOrdinate MontgomeryPrimeTrace MontgomeryPositiveGap
open MicroscopicSelbergPrimeTrace MicroscopicRankDeletion DyadicAnchoredSinePairs

def trimMark (T H y : ℝ) := (if y ≤ T then (1:ℝ) else 0) - ramp T H y + ramp H H y

theorem trimMark_abs {T H : ℝ} (hh : 0 < H) (y : ℝ) : |trimMark T H y| ≤ 1 := by
  obtain ⟨ha,hb⟩ := ramp_bounds (X:=T) hh y
  obtain ⟨hc,hd⟩ := ramp_bounds (X:=H) hh y
  unfold trimMark
  by_cases h : y ≤ T
  · rw [if_pos h,ramp_full hh h]
    rw [abs_le]; constructor <;> linarith
  rw [if_neg h,abs_le]
  constructor <;> linarith

private theorem subcut {X T : ℝ} (h : X ≤ T) :
    cutoff X = (cutoff T).filter (fun ρ => ρ.im ≤ X) := by
  ext ρ
  simp only [mem_cutoff,Finset.mem_filter]
  exact ⟨fun hx => ⟨⟨hx.1,hx.2.1,hx.2.2.trans h⟩,hx.2.2⟩,
    fun hx => ⟨hx.1.1,hx.1.2.1,hx.2⟩⟩

private theorem average_through {T X H : ℝ} (hh : 0 < H) (hh' : H ≤ X)
    (hx : X ≤ T) (u : ℝ) :
    heightAverage X (slope X H) (fun t => ordinateSum t u) =
      sum (2 * T) (fun ρ => (ramp X H ρ.im : ℂ) * phase u ρ.im) := by
  rw [show (fun t => ordinateSum t u) = (fun t => sum t (fun ρ => phase u ρ.im)) from rfl,
    (average_cutoff (hh.trans_le hh') (slope_cont X H) _).1,sum,sum,
    subcut (show 2*X ≤ 2*T by linarith),Finset.sum_filter]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  by_cases hy : ρ.im ≤ 2*X
  · rw [if_pos hy,ramp_eq hh hh' _ hy]
  rw [if_neg hy,ramp_empty (by linarith : X+H ≤ ρ.im)]
  simp

theorem sharp_difference {T H : ℝ} (hh : 0 < H) (hh' : H ≤ T) (x : ℝ) :
    ordinateSum T (x * Real.log T) - trimmedWave T H (x * Real.log T) =
      markedWave (Finset.range (Ncount 0 (2 * T)))
        (fun i => Real.log T * cutoffOrdinate (2 * T) i)
        (fun i => trimMark T H (cutoffOrdinate (2 * T) i)) x := by
  let u := x*Real.log T
  have hzero : ordinateSum T u =
      sum (2*T) (fun ρ => ((if ρ.im ≤ T then (1:ℝ) else 0):ℂ) * phase u ρ.im) := by
    rw [ordinateSum,sum,sum,subcut (show T ≤ 2*T by linarith),Finset.sum_filter]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    by_cases h : ρ.im ≤ T <;> simp [h]
  have he : markedWave (Finset.range (Ncount 0 (2*T)))
        (fun i => Real.log T * cutoffOrdinate (2*T) i)
        (fun i => trimMark T H (cutoffOrdinate (2*T) i)) x =
      sum (2*T) (fun ρ => (trimMark T H ρ.im:ℂ) * phase u ρ.im) := by
    rw [sum_eq_copies]
    have h := cutoffOrdinate_sum (2*T) (fun y => (trimMark T H y:ℂ) * phase u y)
    simpa only [markedWave,u,phase,mul_assoc,copyOrdinate] using h
  rw [he,trimmedWave,average_through hh hh' le_rfl,average_through hh le_rfl hh',hzero]
  simp only [sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  by_cases h : ρ.im ≤ T <;> simp [trimMark,h,u] <;> ring

def trimSet (T H : ℝ) :=
  (Finset.range (Ncount 0 (2*T))).filter fun i => trimMark T H (cutoffOrdinate (2*T) i) ≠ 0

private theorem boundary_count {X T : ℝ} (h : X ≤ T) :
    (∑ i ∈ Finset.range (Ncount 0 T), if cutoffOrdinate T i ≤ X then (1:ℝ) else 0) =
      (Ncount 0 X:ℝ) := by
  have he := cutoffOrdinate_sum T (fun y => if y ≤ X then (1:ℝ) else 0)
  refine he.trans ?_
  change (∑ c : Copies T, (fun ρ : ℂ => if ρ.im ≤ X then (1:ℝ) else 0) c.1.1) = _
  rw [← realSum_eq_copies T (fun ρ => if ρ.im ≤ X then (1:ℝ) else 0),
    realSum,count_eq_sum,subcut h,Finset.sum_filter]
  simp [mul_ite]

theorem trim_card {T H : ℝ} (hh : 0 < H) (hh' : H ≤ T) :
    ((trimSet T H).card:ℝ) ≤ (Ncount 0 (2 * H):ℝ) + (Ncount 0 (T + H):ℝ) - Ncount 0 T := by
  rw [← boundary_count (show 2*H ≤ 2*T by linarith),
    ← boundary_count (show T+H ≤ 2*T by linarith),← boundary_count (show T ≤ 2*T by linarith),
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  have hcard : ((trimSet T H).card:ℝ) = ∑ i ∈ Finset.range (Ncount 0 (2*T)),
      if trimMark T H (cutoffOrdinate (2*T) i) ≠ 0 then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter]; simp [trimSet]
  rw [hcard]
  apply Finset.sum_le_sum
  intro i _
  generalize cutoffOrdinate (2*T) i = y
  by_cases h₁ : y ≤ 2*H
  · have h₂ : y ≤ T+H := by linarith
    rw [if_pos h₁,if_pos h₂]
    split_ifs <;> norm_num
  have h3 : H+H ≤ y := by linarith
  by_cases h₂ : y ≤ T
  · have he : trimMark T H y = 0 := by rw [trimMark,if_pos h₂,ramp_full hh h₂,ramp_empty h3]; ring
    have h₄ : y ≤ T+H := by linarith
    simp [he,h₁,h₂,h₄]
  by_cases h₄ : y ≤ T+H
  · simp only [h₁,h₂,h₄,if_false,if_true]
    split <;> norm_num
  have he : trimMark T H y = 0 := by
    rw [trimMark,if_neg h₂,ramp_empty (le_of_not_ge h₄),ramp_empty h3]; ring
  simp [he,h₁,h₂,h₄]

theorem scaled_count {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T : ℝ => (Ncount 0 (c * T):ℝ) / (T * Real.log T)) atTop
      (𝓝 (c / (2 * Real.pi))) := by
  have h := tendsto_count_div_mainTerm.comp (tendsto_id.const_mul_atTop hc)
  have h' := (Real.tendsto_log_atTop.const_div_atTop (Real.log c)).add_const 1
  rw [zero_add] at h'
  have ht := (h.mul h').mul_const (c/(2*Real.pi))
  rw [one_mul,one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_id.const_mul_atTop hc).eventually (eventually_gt_atTop (1:ℝ))] with T ht hct
  have hp := zero_lt_one.trans ht
  have hL := Real.log_pos ht
  have hct' : 1 < c*T := hct
  have h₀ := Real.log_pos hct'
  rw [Real.log_mul hc.ne' hp.ne'] at h₀
  simp only [Function.comp_apply,id_eq,Real.log_mul hc.ne' hp.ne']
  have hπ := Real.pi_pos
  field_simp

theorem boundary_fraction {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) :
    ∀ᶠ T : ℝ in atTop, ((trimSet T (d * T)).card:ℝ) ≤ 4 * d * (T * Real.log T) := by
  have h := ((scaled_count (show 0 < 2*d by positivity)).add
    (scaled_count (show 0 < 1+d by positivity))).sub (scaled_count zero_lt_one)
  have he : 2*d/(2*Real.pi)+(1+d)/(2*Real.pi)-1/(2*Real.pi) < 4*d := by
    rw [← add_div,← sub_div,div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three]
  filter_upwards [h.eventually_le_const he,eventually_gt_atTop (1:ℝ)] with T ht hT
  have hp := zero_lt_one.trans hT
  have hl := Real.log_pos hT
  apply (trim_card (mul_pos hd hp) (mul_le_of_le_one_left hp.le hd')).trans
  rw [← add_div,← sub_div,div_le_iff₀ (by positivity),mul_assoc (2:ℝ) d,add_mul (1:ℝ) d,
    one_mul] at ht
  exact ht

private theorem choose_width {C ε : ℝ} (he : 0 < ε) :
    ∃ J : ℕ, 0 < J ∧ ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧
      512 * ((1 + 4 * (J:ℝ)) * (4 * d) + 4 * (C / J)) ≤ ε := by
  have h : Tendsto (fun J : ℕ => C/(J:ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  obtain ⟨J,hJ,hj⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (h.eventually_le_const (by positivity : (0:ℝ) < ε/4096))).exists
  let d := min 1 (ε/(4096*(1+4*(J:ℝ))))
  refine ⟨J,hJ,d,by unfold d; positivity,min_le_left _ _,?_⟩
  have hd := (le_div_iff₀ (by positivity : 0 < 4096*(1+4*(J:ℝ)))).mp
    (show d ≤ ε/(4096*(1+4*(J:ℝ))) from min_le_right _ _)
  linarith only [hj,hd]

theorem sharp_loss {ε : ℝ} (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ᶠ T : ℝ in atTop, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 2 →
      (∫ x in a..b, ‖ordinateSum T (x * Real.log T) - trimmedWave T (d * T) (x * Real.log T)‖ ^ 2) ≤
        ε * (T * Real.log T) := by
  obtain ⟨C,hC,hc⟩ := deletedPairMass_rank_bound (show (0:ℝ) < 1 by norm_num) 1
  obtain ⟨J,hJ,d,hd,hd',hsmall⟩ := choose_width (C:=C) he
  refine ⟨d,hd,hd',?_⟩
  filter_upwards [boundary_fraction hd hd',
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)).eventually hc,
    eventually_ge_atTop (2:ℝ)] with T hcard ht hT
  intro a b ha hab hb
  have hp : 0 < T := by linarith
  have hl := Real.log_pos (by linarith : 1 < T)
  have hh := mul_pos hd hp
  have hh' := mul_le_of_le_one_left hp.le hd'
  let D := trimSet T (d*T)
  have hD : D ⊆ Finset.range (Ncount 0 (2*T)) := Finset.filter_subset _ _
  let w := fun i => trimMark T (d*T) (cutoffOrdinate (2*T) i)
  simp_rw [sharp_difference hh hh']
  apply (marked_rank hT D hD w (fun i => trimMark_abs hh _)
    (fun i hi h => Finset.mem_filter.mpr ⟨hi,h⟩) ha hab hb).trans
  let Z := 2*T*unfoldingScale (2*T)
  have hz : 0 < Z := mul_pos (by positivity) (scale_pos (by linarith))
  have hu : Z ≤ 4*(T*Real.log T) := by
    have hlog : Real.log (2*T) ≤ 2*Real.log T := by
      rw [Real.log_mul (by norm_num) hp.ne']
      linarith [Real.log_le_log (by norm_num : (0:ℝ) < 2) hT]
    have hπ : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
    have h := div_le_self (Real.log_nonneg (show 1 ≤ 2*T by linarith)) hπ
    unfold Z unfoldingScale
    linarith only [mul_le_mul_of_nonneg_left (h.trans hlog) hp.le]
  have ht' := ht J hJ D hD
  let P := deletedPairCount (Ncount 0 (2*T)) D (cutoffOrdinate (2*T)) (1/unfoldingScale (2*T))
  change 2*(P/Z) ≤ 4*(J:ℝ)*((D.card:ℝ)/Z)+C/(J:ℝ)^1 at ht'
  have hP := mul_le_mul_of_nonneg_right ht' hz.le
  rw [pow_one,add_mul,mul_assoc (2:ℝ) _ Z,div_mul_cancel₀ _ hz.ne',
    mul_assoc (4*(J:ℝ)) _ Z,div_mul_cancel₀ _ hz.ne'] at hP
  have hk := mul_le_mul_of_nonneg_left hu (show 0 ≤ C/(J:ℝ) by positivity)
  have hw := mul_le_mul_of_nonneg_left hcard (by positivity : 0 ≤ 1+4*(J:ℝ))
  change (1+4*(J:ℝ))*(D.card:ℝ) ≤ _ at hw
  change 512*((D.card:ℝ)+2*P) ≤ _
  linarith only [hP,hk,hw,mul_le_mul_of_nonneg_right hsmall (mul_pos hp hl).le]

/-- info: 'RiemannResearch.Analysis.AnnularPairs.sharp_difference' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sharp_difference

/-- info: 'RiemannResearch.Analysis.AnnularPairs.trim_card' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms trim_card

/-- info: 'RiemannResearch.Analysis.AnnularPairs.sharp_loss' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sharp_loss

end RiemannResearch.Analysis.AnnularPairs
