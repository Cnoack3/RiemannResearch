import RiemannResearch.Analysis.MeanPositiveRowTrace
import RiemannResearch.Analysis.ReflectedRowContourDiagonal

/-!
# A growing dyadic average measures the global displacement

At level K take 2ᵏ as the height for 0 ≤ k ≤ K and 2ᴷ as the array
size. At each height first average the positive part of the signed row
contour, then normalize this mean by one plus the zero-frequency
contour at the same height. The normalization is one plus the number
of occurrences in the prefix, counting analytic multiplicities. Sum
the results with geometric weights 2⁻ᵏ⁻¹. The scalar is defined by
complete signed Landau rectangles, with inclusive upper endpoints.

The logarithmic growth exponent of one plus this scalar is exactly the
supremum of all absolute horizontal displacements. Each fixed column
of the table persists at a constant weight. Its lower bound eventually
exposes the displacement of any zero in that column. The upper bound
is uniform in height after normalization by the occurrence count.
No effectiveness or uniformity in the simultaneous return times is
needed. The construction uses the deterministic positive row fraction
in MeanPositiveRowTrace and the dyadic exhaustion in
ReflectedRowContourDiagonal. The criterion leaves open the cofinal
bound for the actual signed contours.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate PrimeCountingWindow

def dyadicTraceWeight (k : ℕ) : ℝ := (1/2:ℝ)^(k+1)

theorem dyadicTraceWeight_pos (k : ℕ) : 0 < dyadicTraceWeight k := by
  unfold dyadicTraceWeight
  positivity

theorem sum_dyadicTraceWeight (m : ℕ) :
    ∑ k ∈ Finset.range m, dyadicTraceWeight k = 1 - (1/2:ℝ)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,ih,dyadicTraceWeight,pow_succ]
    ring

def normalizedPositiveContour (H : ℝ) (n : ℕ) : ℝ :=
  ((∑ j : Fin n, max (reflectedPrimeRowContour 1 H n j) 0) / (n : ℝ)) / (1 + primePrefix 1 H)

theorem normalizedPositiveContour_eq (H : ℝ) (n : ℕ) :
    normalizedPositiveContour H n = meanPositiveRowTrace H n / (1 + (Ncount 0 H:ℝ)) := by
  have hb := ActualZeroReciprocalConstant.cutoff_one_empty
  have hA : (0:ℝ) < 1 := by norm_num
  unfold normalizedPositiveContour meanPositiveRowTrace
  simp only [reflectedPrimeRowContour_eq_trace hA hb, primePrefix_eq_count hA hb]

theorem normalizedPositiveContour_nonneg (H : ℝ) (n : ℕ) : 0 ≤ normalizedPositiveContour H n := by
  rw [normalizedPositiveContour_eq]
  exact div_nonneg (meanPositiveRowTrace_nonneg H n) (by positivity)

/-- The full statistic at level K. All weights are fixed in advance. -/
def dyadicPositiveContour (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (K+1), dyadicTraceWeight k * normalizedPositiveContour ((2:ℝ)^k) (2^K)

theorem dyadicPositiveContour_nonneg (K : ℕ) : 0 ≤ dyadicPositiveContour K :=
  Finset.sum_nonneg (fun k _ => mul_nonneg (dyadicTraceWeight_pos k).le (normalizedPositiveContour_nonneg _ _))

theorem normalizedPositiveContour_le_dyadic {k K : ℕ} (h : k ≤ K) :
    dyadicTraceWeight k * normalizedPositiveContour ((2:ℝ)^k) (2^K) ≤ dyadicPositiveContour K := by
  exact Finset.single_le_sum (s := Finset.range (K+1))
    (f := fun i => dyadicTraceWeight i * normalizedPositiveContour ((2:ℝ)^i) (2^K))
    (fun i _ => mul_nonneg (dyadicTraceWeight_pos i).le (normalizedPositiveContour_nonneg _ _))
    (Finset.mem_range.mpr (by omega))

theorem fixedPrefixDisplacement_le_maximal (H : ℝ) : fixedPrefixDisplacement H ≤ maximalDisplacement := by
  rcases eq_or_lt_of_le (fixedPrefixDisplacement_nonneg H) with hz|hd
  · rw [← hz]
    exact maximalDisplacement_nonneg
  obtain ⟨ρ,hρ,he⟩ := exists_max_fixedPrefixDisplacement hd
  rw [← he]
  exact displacement_le_maximal hρ

theorem normalizedPositiveContour_upper (H : ℝ) (n : ℕ) :
    normalizedPositiveContour H n ≤ Real.exp (maximalDisplacement * lastLog n) := by
  rw [normalizedPositiveContour_eq]
  apply (div_le_iff₀ (show (0:ℝ) < 1 + (Ncount 0 H:ℝ) by positivity)).mpr
  calc
    _ ≤ (Ncount 0 H:ℝ) * Real.exp (fixedPrefixDisplacement H * lastLog n) := meanPositiveRowTrace_upper H n
    _ ≤ (Ncount 0 H:ℝ) * Real.exp (maximalDisplacement * lastLog n) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (fixedPrefixDisplacement_le_maximal H) (lastLog_pos n).le)) (Nat.cast_nonneg _)
    _ ≤ _ := by nlinarith only [Real.exp_pos (maximalDisplacement * lastLog n)]

theorem dyadicPositiveContour_upper (K : ℕ) :
    dyadicPositiveContour K ≤ Real.exp (maximalDisplacement * lastLog (2^K)) := by
  let y := Real.exp (maximalDisplacement * lastLog (2^K))
  have hy : 0 ≤ y := (Real.exp_pos _).le
  calc
    _ ≤ ∑ k ∈ Finset.range (K+1), dyadicTraceWeight k * y :=
      Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (normalizedPositiveContour_upper _ _) (dyadicTraceWeight_pos k).le)
    _ = (1 - (1/2:ℝ)^(K+1)) * y := by rw [← Finset.sum_mul,sum_dyadicTraceWeight]
    _ ≤ 1 * y := mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) hy
    _ = _ := one_mul _

theorem rowLevel_tendsto_atTop : Tendsto (fun K : ℕ => (2:ℕ)^K) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop k] with K hK
  exact hK.trans (rowLevel_lt_two_pow K).le

theorem eventually_dyadicPositiveContour_lower {H : ℝ} {ρ : ℂ} (hρ : ρ ∈ ActualZeroOrdinate.cutoff H) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ K : ℕ in atTop,
      a * Real.exp (|ρ.re-1/2| * lastLog (2^K)) ≤ dyadicPositiveContour K := by
  obtain ⟨k,hk⟩ := exists_dyadic_row_height H
  let T := (2:ℝ)^k
  obtain ⟨hz,hp,hh⟩ := ActualZeroOrdinate.mem_cutoff.mp hρ
  have hm : ρ ∈ ActualZeroOrdinate.cutoff T := ActualZeroOrdinate.mem_cutoff.mpr ⟨hz,hp,hh.trans hk⟩
  obtain ⟨c,hc,hl⟩ := eventually_meanPositiveRowTrace_lower_of_mem hm
  let N := (1:ℝ) + (Ncount 0 T:ℝ)
  have hN : 0 < N := by unfold N; positivity
  have hw := dyadicTraceWeight_pos k
  refine ⟨dyadicTraceWeight k * c / N,by positivity,?_⟩
  filter_upwards [rowLevel_tendsto_atTop.eventually hl,eventually_ge_atTop k] with K hlow hK
  let y := Real.exp (|ρ.re-1/2| * lastLog (2^K))
  change c*y ≤ _ at hlow
  calc
    _ = dyadicTraceWeight k * (c*y/N) := by change _ * y = _; ring
    _ ≤ dyadicTraceWeight k * normalizedPositiveContour T (2^K) := by
      rw [normalizedPositiveContour_eq]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlow hN.le) hw.le
    _ ≤ _ := normalizedPositiveContour_le_dyadic hK

private theorem exists_prefix_displacement_gt {b : ℝ} (hb : 0 ≤ b) (hd : b < maximalDisplacement) :
    ∃ H : ℝ, ∃ ρ ∈ ActualZeroOrdinate.cutoff H, b < |ρ.re-1/2| := by
  by_contra! h
  apply hd.not_ge
  apply csSup_le (show positiveDisplacements.Nonempty from ⟨0,Or.inl rfl⟩)
  rintro _ (rfl|⟨H,ρ,hρ,rfl⟩)
  · exact hb
  · exact h H ρ hρ

/-- The exact global exponent of one prescribed growing statistic. -/
theorem dyadicPositiveContour_log_growth :
    Tendsto (fun K : ℕ => Real.log (1 + dyadicPositiveContour K) / lastLog (2^K))
      atTop (𝓝 maximalDisplacement) := by
  have hL : Tendsto (fun K : ℕ => lastLog (2^K)) atTop atTop := lastLog_tendsto_atTop.comp rowLevel_tendsto_atTop
  apply tendsto_order.mpr
  constructor
  · intro b hb
    by_cases hb0 : 0 ≤ b
    · obtain ⟨H,ρ,hρ,hd⟩ := exists_prefix_displacement_gt hb0 hb
      obtain ⟨a,ha,hl⟩ := eventually_dyadicPositiveContour_lower hρ
      let d := |ρ.re-1/2|
      have hd' : 0 < d-b := sub_pos.mpr hd
      filter_upwards [hl,hL.eventually_gt_atTop (-Real.log a/(d-b))] with K h₁ h₂
      have h₃ : a * Real.exp (d * lastLog (2^K)) ≤ 1 + dyadicPositiveContour K := h₁.trans (by linarith)
      have hlog := Real.log_le_log (mul_pos ha (Real.exp_pos _)) h₃
      rw [Real.log_mul ha.ne' (Real.exp_ne_zero _),Real.log_exp] at hlog
      apply (lt_div_iff₀ (lastLog_pos _)).mpr
      nlinarith only [hlog,(div_lt_iff₀ hd').mp h₂]
    · filter_upwards with K
      have hl := Real.log_nonneg (show 1 ≤ 1 + dyadicPositiveContour K by linarith only [dyadicPositiveContour_nonneg K])
      exact (lt_of_not_ge hb0).trans_le (div_nonneg hl (lastLog_pos _).le)
  · intro b hb
    have hd : 0 < b - maximalDisplacement := sub_pos.mpr hb
    filter_upwards [hL.eventually_gt_atTop (Real.log 2/(b-maximalDisplacement))] with K hK
    let y := maximalDisplacement * lastLog (2^K)
    have hy : 1 ≤ Real.exp y := Real.one_le_exp (mul_nonneg maximalDisplacement_nonneg (lastLog_pos _).le)
    have hu : 1 + dyadicPositiveContour K ≤ 2 * Real.exp y := by
      have h : dyadicPositiveContour K ≤ Real.exp y := dyadicPositiveContour_upper K
      linarith only [h,hy]
    have hp : 0 < 1 + dyadicPositiveContour K := by linarith only [dyadicPositiveContour_nonneg K]
    have hlog := Real.log_le_log hp hu
    rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _),Real.log_exp] at hlog
    dsimp [y] at hlog
    apply (div_lt_iff₀ (lastLog_pos _)).mpr
    nlinarith only [hlog,(div_lt_iff₀ hd).mp hK]

theorem dyadicPositiveContour_zero_growth_iff_RH :
    Tendsto (fun K : ℕ => Real.log (1 + dyadicPositiveContour K) / lastLog (2^K)) atTop (𝓝 0) ↔
      RiemannHypothesis := by
  rw [← maximalDisplacement_eq_zero_iff_RH]
  have h := dyadicPositiveContour_log_growth
  exact ⟨tendsto_nhds_unique h,fun he => by rwa [he] at h⟩

theorem dyadicPositiveContour_le_one_of_RH (h : RiemannHypothesis) (K : ℕ) :
    dyadicPositiveContour K ≤ 1 := by
  simpa only [maximalDisplacement_eq_zero_iff_RH.mpr h,zero_mul,Real.exp_zero] using dyadicPositiveContour_upper K

theorem dyadicPositiveContour_diverges_of_not_RH (h : ¬ RiemannHypothesis) :
    Tendsto dyadicPositiveContour atTop atTop := by
  have hd : 0 < maximalDisplacement :=
    lt_of_le_of_ne maximalDisplacement_nonneg (fun he => h (maximalDisplacement_eq_zero_iff_RH.mp he.symm))
  obtain ⟨H,ρ,hρ,hp⟩ := exists_prefix_displacement_gt (le_refl 0) hd
  obtain ⟨a,ha,hl⟩ := eventually_dyadicPositiveContour_lower hρ
  have hL : Tendsto (fun K : ℕ => lastLog (2^K)) atTop atTop := lastLog_tendsto_atTop.comp rowLevel_tendsto_atTop
  apply tendsto_atTop.mpr
  intro b
  let d := |ρ.re-1/2|
  have hd' : 0 < d := hp
  filter_upwards [hl,hL.eventually_ge_atTop ((b/a)/d)] with K hlow hK
  have h₁ : b/a ≤ d * lastLog (2^K) := by
    rw [mul_comm]
    exact (div_le_iff₀ hd').mp hK
  have h₂ : b/a ≤ Real.exp (d * lastLog (2^K)) := by
    linarith only [h₁,Real.add_one_le_exp (d * lastLog (2^K))]
  have h₃ : b ≤ a * Real.exp (d * lastLog (2^K)) := by
    rw [mul_comm]
    exact (div_le_iff₀ ha).mp h₂
  exact h₃.trans hlow

/-- A single scalar at each level suffices. Under RH it always stays at
most one. If RH fails it tends to infinity along all levels. -/
theorem cofinal_dyadicPositiveContour_bound_iff_RH {B : ℝ} (hB : 1 ≤ B) :
    (∀ L : ℕ, ∃ K : ℕ, L ≤ K ∧ dyadicPositiveContour K ≤ B) ↔ RiemannHypothesis := by
  constructor
  · intro h
    by_contra hnot
    obtain ⟨L,hL⟩ := eventually_atTop.1 ((dyadicPositiveContour_diverges_of_not_RH hnot).eventually_gt_atTop B)
    obtain ⟨K,hK,hb⟩ := h L
    exact (not_lt.mpr hb) (hL K hK)
  · intro h L
    exact ⟨L,le_rfl,(dyadicPositiveContour_le_one_of_RH h L).trans hB⟩

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.cofinal_dyadicPositiveContour_bound_iff_RH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cofinal_dyadicPositiveContour_bound_iff_RH
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.dyadicPositiveContour_log_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dyadicPositiveContour_log_growth
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.dyadicPositiveContour_zero_growth_iff_RH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dyadicPositiveContour_zero_growth_iff_RH

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
