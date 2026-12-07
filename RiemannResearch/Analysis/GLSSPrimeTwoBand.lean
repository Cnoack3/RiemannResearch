import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.ConsecutivePrimeKernelBandwidth
import RiemannResearch.Analysis.GaussianGapTests
import RiemannResearch.Analysis.InghamBandTieDensity
import RiemannResearch.Analysis.PrimeTwoDyadicSine
import RiemannResearch.Analysis.PurePrimePowerCollisionBandwidth

/-!
# A single-prime test on the original edges of the Ingham band

The criterion targets density one of simple critical zeros as in GLSS Parts I
and II (doi:10.1112/mtk.70127 and doi:10.1016/j.jnt.2026.05.010). The
prime-two gap kernel, eight-unit gap bound and wide Ingham band are the
repository's. The exterior estimate here holds simultaneously at every
positive bandwidth. For the external simple-critical proportion see Pratt,
Robles, Zaharescu and Zeindler, doi:10.1007/s40687-019-0199-8, section 8.
For the unconditional positive proportion of large gaps see Simonič, Trudgian
and Turnage-Butterbaugh, arXiv:2010.10675, Theorem 1.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology Classical
namespace RiemannResearch.Analysis.GLSSPrimeTwoBand

open ActualZeroOrdinate ActualZeroCollisionCertificate ActualInfinitePrimeTorus
open ConsecutiveTwoPrimeCollision PurePrimePowerCollision MontgomeryPositiveGap

/-- Raw Fourier score from powers of two, over original consecutive edges. -/
def edgeScore (T : ℝ) (H : ℕ) (s : Finset ℕ) : ℝ :=
  ∑ j ∈ s, primeKernel 2 H (cutoffGap T j)

def fullScore (T : ℝ) (H : ℕ) := edgeScore T H (edges T)
def bandScore (T g : ℝ) (H : ℕ) := edgeScore T H (originalBandEdges T g)

theorem fullScore_eq_averageScore (T : ℝ) (H : ℕ) :
    fullScore T H = averageScore T 1 H := by
  simp [fullScore, edgeScore, averageScore_eq_prime_sum, PrimeOrbitCosine.firstPrimes,
    Finset.range_one, Nat.nth_prime_zero_eq_two]

theorem ties_le_fullScore (T : ℝ) {H : ℕ} (hH : 0 < H) :
    (zeroInteriorGapCount T : ℝ) ≤ fullScore T H := by
  rw [fullScore_eq_averageScore]
  exact ((resonanceMass_bounds T (by decide : 0 < 1)).1).trans (resonanceMass_le_score T 1 hH)

theorem fullScore_tendsto (T : ℝ) :
    Tendsto (fun m : ℕ => fullScore T (m+1)) atTop (𝓝 (zeroInteriorGapCount T : ℝ)) := by
  simpa only [fullScore_eq_averageScore] using prime_two_limit T

/-- Keep original edges after deleting the occurrence labels in E. -/
def keptEdges (T : ℝ) (E : Finset (Copies T)) := edges T \ touchedStarts T 1 E

def keptScore (T : ℝ) (E : Finset (Copies T)) (H : ℕ) := edgeScore T H (keptEdges T E)

/-- Finite signed identity for the score lost in the band restriction. -/
theorem deleted_exact (T : ℝ) (E : Finset (Copies T)) (H : ℕ) :
    fullScore T H - keptScore T E H =
      edgeScore T H (edges T \ keptEdges T E) := by
  have hs : keptEdges T E ⊆ edges T := Finset.sdiff_subset
  have he := Finset.sum_sdiff hs (f := fun j => primeKernel 2 H (cutoffGap T j))
  unfold fullScore keptScore edgeScore
  linarith only [he]

theorem deleted_bounds (T : ℝ) (E : Finset (Copies T)) {H : ℕ} (hH : 0 < H) :
    0 ≤ fullScore T H - keptScore T E H ∧
      fullScore T H - keptScore T E H ≤
        2 * (E.card : ℝ) := by
  rw [deleted_exact]
  have hs : edges T \ keptEdges T E ⊆ touchedStarts T 1 E := by
    intro j hj
    obtain ⟨hin, hout⟩ := Finset.mem_sdiff.mp hj
    by_contra h
    exact hout (Finset.mem_sdiff.mpr ⟨hin,h⟩)
  have hc : (edges T \ keptEdges T E).card ≤ 2 * E.card :=
    (Finset.card_le_card hs).trans (touchedStarts_card_le T 1 E)
  unfold edgeScore
  refine ⟨Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _, ?_⟩
  calc
    _ ≤ ∑ _j ∈ edges T \ keptEdges T E, (1:ℝ) :=
      Finset.sum_le_sum fun j _ => primeKernel_le_one 2 H hH _
    _ = ((edges T \ keptEdges T E).card : ℝ) := by simp
    _ ≤ 2 * (E.card : ℝ) := by exact_mod_cast hc

/-- All bandwidths share the same exceptional-height threshold. -/
theorem uniform_deleted (E : (T : ℝ) → Finset (Copies T))
    (hd : Tendsto (fun T => ((E T).card : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ H : ℕ, 0 < H →
      (fullScore T H - keptScore T (E T) H) / (Ncount 0 T : ℝ) < ε := by
  have he := hd.const_mul 2
  have he' : ∀ᶠ T : ℝ in atTop,
      2 * (((E T).card : ℝ) / (Ncount 0 T : ℝ)) < ε :=
    he.eventually_lt_const (by simpa using hε)
  filter_upwards [he'] with T ht H hH
  have hb := div_le_div_of_nonneg_right (deleted_bounds T (E T) hH).2
    (by positivity : 0 ≤ (Ncount 0 T : ℝ))
  rw [mul_div_assoc] at hb
  exact hb.trans_lt ht

/-- After deleting a vanishing fraction of labels, a single positive
width at each sufficiently large height suffices for a density conclusion. -/
theorem density_iff_keptScore (E : (T : ℝ) → Finset (Copies T))
    (hd : Tendsto (fun T => ((E T).card : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / Ncount 0 T) atTop (𝓝 1) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∃ H : ℕ, 0 < H ∧
        keptScore T (E T) H / (Ncount 0 T : ℝ) < ε := by
  rw [← zeroInteriorGapDensity_zero_iff_simpleCriticalDensity_one]
  constructor
  · intro ht ε hε
    filter_upwards [ht.eventually_lt_const hε] with T hT
    have hl := (fullScore_tendsto T).div_const (Ncount 0 T : ℝ)
    obtain ⟨m, hm⟩ := (hl.eventually_lt_const hT).exists
    refine ⟨m+1, Nat.succ_pos m, ?_⟩
    exact (div_le_div_of_nonneg_right (sub_nonneg.mp (deleted_bounds T (E T) (Nat.succ_pos m)).1)
      (Nat.cast_nonneg _)).trans_lt hm
  · intro hu
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hu (ε/2) (half_pos hε), uniform_deleted E hd (ε/2) (half_pos hε)]
      with T hin he
    obtain ⟨H,hH,hb⟩ := hin
    have ha := he H hH
    rw [sub_div] at ha
    have hc := div_le_div_of_nonneg_right (ties_le_fullScore T hH)
      (by positivity : 0 ≤ (Ncount 0 T : ℝ))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    linarith only [hc,ha,hb]

theorem exterior_bounds (T g : ℝ) {H : ℕ} (hH : 0 < H) :
    0 ≤ fullScore T H - bandScore T g H ∧
      fullScore T H - bandScore T g H ≤
        2 * ((Finset.univ \ wideInghamPairBand T g).card : ℝ) :=
  deleted_bounds T _ hH

theorem uniform_exterior (g : ℝ → ℝ) (hg : ∀ᶠ T in atTop, 0 ≤ g T) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ H : ℕ, 0 < H →
      (fullScore T H - bandScore T (g T) H) / (Ncount 0 T : ℝ) < ε :=
  uniform_deleted _ (wideIngham_exterior_fraction_zero g hg) ε hε

theorem density_iff_bandScore (g : ℝ → ℝ) (hg : ∀ᶠ T in atTop, 0 ≤ g T) :
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / Ncount 0 T) atTop (𝓝 1) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∃ H : ℕ, 0 < H ∧
        bandScore T (g T) H / (Ncount 0 T : ℝ) < ε :=
  density_iff_keptScore _ (wideIngham_exterior_fraction_zero g hg)

/-- A finite-width witness at every cutoff with positive count. The only
external datum needed for a numerical asymptotic saving is a lower
proportion of simple critical zeros. -/
theorem finite_mode_saving {T : ℝ} (hN : 0 < Ncount 0 T) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, fullScore T (m+1) / (Ncount 0 T : ℝ) <
        1 - (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ) + η := by
  have hp : (0:ℝ) < Ncount 0 T := Nat.cast_pos.mpr hN
  have hs := (simpleCriticalCount_le_criticalLineCount T).trans (criticalLineCount_le_count T)
  have hnat := (zeroInteriorGapCount_bounds_simpleCriticalDeficit T).1
  have hr : (zeroInteriorGapCount T : ℝ) ≤ (Ncount 0 T : ℝ) - simpleCriticalCount T := by
    rw [← Nat.cast_sub hs]
    exact_mod_cast hnat
  have hdiv := div_le_div_of_nonneg_right hr hp.le
  rw [sub_div, div_self hp.ne'] at hdiv
  exact ((fullScore_tendsto T).div_const (Ncount 0 T : ℝ)).eventually_lt_const (by linarith)

/-- One mean spacing or more forces a definite loss in the first logarithmic
prime-two window. This explicit sine bound is uniform on the whole tail. -/
theorem sinc_sq_tail {x : ℝ} (hx : Real.pi ≤ x) :
    Real.sinc x ^ 2 ≤ (1 / (1 + Real.pi))^2 := by
  have hxp : 0 < x := Real.pi_pos.trans_le hx
  have hsin : |Real.sin x| ≤ x - Real.pi := by
    have h := Real.abs_sin_sub_sin_le x Real.pi
    simpa only [Real.sin_pi, sub_zero, abs_of_nonneg (sub_nonneg.mpr hx)] using h
  have hmod := Real.abs_sin_le_one x
  have hπ := Real.pi_pos
  have hratio : |Real.sin x| / x ≤ 1 / (1 + Real.pi) := by
    apply (div_le_div_iff₀ hxp (by positivity)).2
    nlinarith only [hsin, mul_le_mul_of_nonneg_left hmod hπ.le]
  rw [Real.sinc_of_ne_zero hxp.ne']
  calc
    (Real.sin x / x)^2 = (|Real.sin x| / x)^2 := by rw [div_pow, div_pow, sq_abs]
    _ ≤ _ := pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hxp.le) hratio 2

/-- Edges whose prime-two angle after averaging reaches the first zero of sinc. -/
def resolvedEdges (T : ℝ) (H : ℕ) :=
  (edges T).filter fun j => Real.pi ≤ (H:ℝ) * (Real.log 2 * cutoffGap T j / 2)

/-- A deterministic saving at a prescribed width, expressed using an actual
large-gap count rather than an upper bound on ties. -/
theorem resolved_mode_saving (T : ℝ) {H : ℕ} (hH : 0 < H) :
    fullScore T H + (1 - (1/(1+Real.pi))^2 - 65/(H:ℝ)^2) *
      ((resolvedEdges T H).card : ℝ) ≤ ((Ncount 0 T - 1 : ℕ) : ℝ) := by
  let c : ℝ := 1 - (1/(1+Real.pi))^2 - 65/(H:ℝ)^2
  have hpoint (j : ℕ) (hj : j ∈ edges T) :
      primeKernel 2 H (cutoffGap T j) + (if j ∈ resolvedEdges T H then c else 0) ≤ 1 := by
    by_cases h : j ∈ resolvedEdges T H
    · rw [if_pos h]
      have hi := Finset.mem_range.mp hj
      have he := PrimeTwoDyadicSine.packet_error hH (cutoffGap_nonneg T j)
        (actual_gap_le_eight T (j := j) (by omega))
      have hb := sinc_sq_tail (Finset.mem_filter.mp h).2
      dsimp only at he
      dsimp only [c]
      linarith only [he.2, hb]
    · rw [if_neg h, add_zero]
      exact primeKernel_le_one 2 H hH _
  have hs := Finset.sum_le_sum (s := edges T) hpoint
  rw [Finset.sum_add_distrib, ← Finset.sum_filter] at hs
  have heq : (edges T).filter (fun j => j ∈ resolvedEdges T H) = resolvedEdges T H := by
    ext j
    simp [resolvedEdges]
  simpa [fullScore, edgeScore, heq, edges, c, sub_mul, mul_comm] using hs

/-- The maximum over positive bandwidths is attained at one mode. -/
theorem fullScore_width_one (T : ℝ) :
    fullScore T 1 = ((Ncount 0 T - 1 : ℕ) : ℝ) := by
  simp [fullScore, edgeScore, edges, primeKernel, Finset.range_one]

theorem fullScore_le_width_one (T : ℝ) {H : ℕ} (hH : 0 < H) :
    fullScore T H ≤ fullScore T 1 := by
  rw [fullScore_width_one]
  calc
    _ ≤ ∑ _j ∈ edges T, (1 : ℝ) :=
      Finset.sum_le_sum fun j _ => primeKernel_le_one 2 H hH (cutoffGap T j)
    _ = _ := by simp [edges]

/-- Finite exact endpoints of the set of scores at positive widths. -/
theorem fullScore_width_extrema (T : ℝ) :
    IsGreatest (Set.range fun m : ℕ => fullScore T (m+1))
      ((Ncount 0 T - 1 : ℕ) : ℝ) ∧
    IsGLB (Set.range fun m : ℕ => fullScore T (m+1)) (zeroInteriorGapCount T : ℝ) := by
  constructor
  · refine ⟨⟨0, fullScore_width_one T⟩, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact (fullScore_le_width_one T (Nat.succ_pos m)).trans_eq (fullScore_width_one T)
  · constructor
    · rintro _ ⟨m, rfl⟩
      exact ties_le_fullScore T (Nat.succ_pos m)
    · intro b hb
      apply ge_of_tendsto (fullScore_tendsto T)
      exact Filter.Eventually.of_forall fun m => hb (Set.mem_range_self m)

/-- The unit upper bound holds uniformly, including on an empty prefix. -/
theorem normalized_score_le_one (T g : ℝ) {H : ℕ} (hH : 0 < H) :
    bandScore T g H / Ncount 0 T ≤ fullScore T H / Ncount 0 T ∧
    fullScore T H / Ncount 0 T ≤ 1 := by
  refine ⟨div_le_div_of_nonneg_right (sub_nonneg.mp (exterior_bounds T g hH).1)
    (Nat.cast_nonneg _), ?_⟩
  have hle := (fullScore_le_width_one T hH).trans_eq (fullScore_width_one T)
  by_cases hN : Ncount 0 T = 0
  · simp [hN]
  · apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))).2
    rw [one_mul]
    exact hle.trans (by exact_mod_cast Nat.sub_le (Ncount 0 T) 1)

/-- The total physical span controls the loss at every positive bandwidth. -/
theorem width_deficit_le_span {T : ℝ} (hT : 0 ≤ T) {H : ℕ} (hH : 0 < H) :
    fullScore T 1 - fullScore T H ≤ ((H : ℝ) * Real.log 2 / 2) * T := by
  let b := (H : ℝ) * Real.log 2 / 2
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hpoint (j : ℕ) (hj : j ∈ edges T) :
      1 - primeKernel 2 H (cutoffGap T j) ≤ b * cutoffGap T j := by
    have hi := Finset.mem_range.mp hj
    have hd := cutoffGap_nonneg T j
    have h8 := actual_gap_le_eight T (j := j) (by omega)
    have hs := (PrimeTwoDyadicSine.packet_error hH hd h8).1
    let x := (H : ℝ) * (Real.log 2 * cutoffGap T j / 2)
    change Real.sinc x ^ 2 ≤ _ at hs
    have hx : 0 ≤ x := by dsimp [x]; positivity
    have hl : 1 - Real.sinc x ^ 2 ≤ x := by
      by_cases h : x ≤ 1
      · nlinarith [GaussianGapTests.one_sub_sinc_sq_le x, mul_nonneg hx (sub_nonneg.mpr h)]
      · linarith [sq_nonneg (Real.sinc x)]
    have he : x = b * cutoffGap T j := by dsimp [b,x]; ring
    linarith only [hs,hl,he]
  have h0 : 0 ≤ cutoffOrdinate T 0 := by
    by_cases hn : 0 < Ncount 0 T
    · exact (cutoffOrdinate_bounds hn).1.le
    · rw [cutoffOrdinate_of_count_le (le_of_not_gt hn)]
      exact hT
  have hspan : ∑ j ∈ edges T, cutoffGap T j ≤ T := by
    simp only [edges, cutoffGap, Finset.sum_range_sub]
    linarith only [h0, cutoffOrdinate_le T (Ncount 0 T - 1)]
  have hs := Finset.sum_le_sum (s := edges T) hpoint
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
  calc
    _ ≤ b * ∑ j ∈ edges T, cutoffGap T j := by
      rw [fullScore_width_one]
      simpa [fullScore, edgeScore, edges] using hs
    _ ≤ b * T := mul_le_mul_of_nonneg_left hspan hb

/-- Taking height to infinity first yields one at each fixed positive width. -/
theorem fixed_width_limit {H : ℕ} (hH : 0 < H) :
    Tendsto (fun T : ℝ => fullScore T H / Ncount 0 T) atTop (𝓝 1) := by
  let b := (H : ℝ) * Real.log 2 / 2
  have hz := tendsto_height_div_count.const_mul (1 + b)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := hz.eventually_lt_const (by simpa using hε : (1+b)*0 < ε)
  filter_upwards [he, eventually_gt_atTop (1 : ℝ), eventually_count_ge_log] with T hsmall ht hc
  have hlog := Real.log_pos ht
  have htpos : 0 < T := zero_lt_one.trans ht
  have hn : (0 : ℝ) < Ncount 0 T :=
    (by positivity : 0 < (1 / (16 * Real.pi)) * T * Real.log T).trans_le hc
  have hone : 1 ≤ Ncount 0 T := Nat.cast_pos.mp hn
  have hwidth := width_deficit_le_span htpos.le hH
  rw [fullScore_width_one, Nat.cast_sub hone, Nat.cast_one] at hwidth
  have hnorm := (normalized_score_le_one T 0 hH).2
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hnorm), neg_sub]
  calc
    1 - fullScore T H / Ncount 0 T = ((Ncount 0 T : ℝ) - fullScore T H) / Ncount 0 T := by
      rw [sub_div, div_self hn.ne']
    _ ≤ ((1+b) * T) / Ncount 0 T := by
      apply div_le_div_of_nonneg_right _ hn.le
      change (Ncount 0 T : ℝ) - 1 - fullScore T H ≤ b*T at hwidth
      linarith only [hwidth,ht]
    _ < ε := by simpa only [mul_div_assoc] using hsmall

/-- Every pair of height and bandwidth thresholds admits scores arbitrarily
close to one. Together with the uniform upper bound this gives joint limsup one. -/
theorem cofinal_score_near_one (T₀ : ℝ) (H₀ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T ≥ T₀, ∃ H > H₀, 1 - ε < fullScore T H / Ncount 0 T := by
  have hl : ∀ᶠ T : ℝ in atTop, 1 - ε < fullScore T (H₀+1) / Ncount 0 T :=
    (fixed_width_limit (Nat.succ_pos H₀)).eventually_const_lt
      (sub_lt_self (1 : ℝ) hε)
  obtain ⟨T,ht,hs⟩ := ((eventually_ge_atTop T₀).and hl).exists
  exact ⟨T,ht,H₀+1,Nat.lt_succ_self _,hs⟩

/-- Deleting the exterior labels preserves the fixed-width height limit. -/
theorem band_fixed_width_limit (g : ℝ → ℝ) (hg : ∀ᶠ T in atTop, 0 ≤ g T)
    {H : ℕ} (hH : 0 < H) :
    Tendsto (fun T : ℝ => bandScore T (g T) H / Ncount 0 T) atTop (𝓝 1) := by
  have he : Tendsto (fun T : ℝ => (fullScore T H - bandScore T (g T) H) / Ncount 0 T)
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [uniform_exterior g hg ε hε] with T hT
    have hn := div_nonneg (exterior_bounds T (g T) hH).1 (Nat.cast_nonneg (Ncount 0 T))
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hn] using hT H hH
  simpa only [sub_div, sub_sub_cancel, sub_zero] using (fixed_width_limit hH).sub he

/-- Positive mass before the first sinc zero gives a lower bound on the
score, as used with the small-gap part of arXiv:2010.10675, Theorem 1. -/
theorem short_edge_score_floor {D : ℝ} (hD : 0 < D) (hπ : D < 2 * Real.pi) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (T : ℝ) (H : ℕ), 0 < H → ∀ s ⊆ edges T,
      (∀ j ∈ s, (H : ℝ) * (Real.log 2 * cutoffGap T j) ≤ D) →
      δ * (s.card : ℝ) ≤ fullScore T H := by
  obtain ⟨δ,hδ,hfloor⟩ := primeKernel_first_lobe_floor hD hπ
  refine ⟨δ,hδ,?_⟩
  intro T H hH s hsub hshort
  calc
    δ * (s.card : ℝ) = ∑ _j ∈ s, δ := by simp [mul_comm]
    _ ≤ ∑ j ∈ s, primeKernel 2 H (cutoffGap T j) := by
      apply Finset.sum_le_sum
      intro j hj
      exact hfloor 2 H hH _ (mul_nonneg (Real.log_nonneg (by norm_num)) (cutoffGap_nonneg T j))
        (hshort j hj)
    _ ≤ fullScore T H := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ => Complex.normSq_nonneg _)

/-- A stop-loss lower bound for the prime-two score on the original band
edges. The strike, after conversion to the prime-two angle, lies inside
the first lobe. The put includes ties and uses the project's unfolding. -/
theorem band_score_ge_stopLoss {D : ℝ} (hD : 0 < D) (hπ : D < 2 * Real.pi) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (T g q : ℝ) (H : ℕ), 1 < T → 0 < q → 0 < H →
      (H : ℝ) * Real.log 2 * q ≤ D * unfoldingScale T →
      δ * originalBandShortfall T g q ≤ q * (bandScore T g H / Ncount 0 T) := by
  obtain ⟨δ,hδ,hfloor⟩ := primeKernel_first_lobe_floor hD hπ
  refine ⟨δ,hδ,?_⟩
  intro T g q H ht hq hH hangle
  have hscale : 0 < unfoldingScale T := div_pos (Real.log_pos ht) (by positivity)
  let b := (H : ℝ) * Real.log 2
  have hb : 0 ≤ b := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  have hedge (j : ℕ) :
      δ * max (q - unfoldingScale T * cutoffGap T j) 0 ≤ q * primeKernel 2 H (cutoffGap T j) := by
    have hd := cutoffGap_nonneg T j
    by_cases hshort : unfoldingScale T * cutoffGap T j ≤ q
    · have hang : b * cutoffGap T j ≤ D := by
        apply le_of_mul_le_mul_right _ hscale
        calc
          _ = b * (unfoldingScale T * cutoffGap T j) := by ring
          _ ≤ b*q := mul_le_mul_of_nonneg_left hshort hb
          _ ≤ _ := hangle
      have hk := hfloor 2 H hH (cutoffGap T j)
        (mul_nonneg (Real.log_nonneg (by norm_num)) hd) (by simpa [b, mul_assoc] using hang)
      rw [max_eq_left (sub_nonneg.mpr hshort)]
      calc
        _ ≤ δ * q := mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg hscale.le hd)) hδ.le
        _ ≤ _ := by simpa [mul_comm] using mul_le_mul_of_nonneg_left hk hq.le
    · rw [max_eq_right (sub_nonpos.mpr (lt_of_not_ge hshort).le), mul_zero]
      exact mul_nonneg hq.le (Complex.normSq_nonneg _)
  have hs := Finset.sum_le_sum (s := originalBandEdges T g) fun j _ => hedge j
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hs
  simpa only [originalBandShortfall, bandScore, edgeScore, mul_div_assoc] using
    div_le_div_of_nonneg_right hs (Nat.cast_nonneg (Ncount 0 T))

/-- A count of gaps below a smaller strike gives a lower bound on the
adjacent put. This is the finite transfer from a published small-gap density. -/
theorem short_edges_le_band_stopLoss (T g q μ : ℝ) (s : Finset ℕ)
    (hsub : s ⊆ originalBandEdges T g)
    (hsmall : ∀ j ∈ s, unfoldingScale T * cutoffGap T j ≤ μ) :
    (q - μ) * ((s.card : ℝ) / Ncount 0 T) ≤ originalBandShortfall T g q := by
  have hp (j : ℕ) (hj : j ∈ s) :
      q - μ ≤ max (q - unfoldingScale T * cutoffGap T j) 0 :=
    (sub_le_sub_left (hsmall j hj) q).trans (le_max_left _ _)
  have hs := (Finset.sum_le_sum hp).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun j _ _ => le_max_right (q - unfoldingScale T * cutoffGap T j) 0))
  rw [← mul_div_assoc, originalBandShortfall]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm (q - μ)] using hs

/-- A lower bound on the strict adjacent put in terms of the actual
simple-critical count, the two-edge deletion cost and the physical span. -/
theorem strict_band_stopLoss_lower {T : ℝ} (ht : 1 < T) (g q : ℝ) (hq : 0 ≤ q) :
    (q * ((simpleCriticalCount T : ℝ) - 1 -
      2 * ((Finset.univ \ wideInghamPairBand T g).card : ℝ)) - unfoldingScale T * T) /
        (Ncount 0 T : ℝ) ≤ strictOriginalBandShortfall T g q := by
  classical
  let s := originalBandEdges T g
  have hscale : 0 ≤ unfoldingScale T := (div_pos (Real.log_pos ht) (by positivity)).le
  have hT : 0 ≤ T := zero_le_one.trans ht.le
  have h0 : 0 ≤ cutoffOrdinate T 0 := by
    by_cases hn : 0 < Ncount 0 T
    · exact (cutoffOrdinate_bounds hn).1.le
    · rw [cutoffOrdinate_of_count_le (le_of_not_gt hn)]
      exact hT
  have hsub : s ⊆ Finset.range (Ncount 0 T) :=
    Finset.sdiff_subset.trans (Finset.range_mono (Nat.sub_le _ _))
  have hspan : ∑ j ∈ s, cutoffGap T j ≤ T := by
    calc
      _ ≤ ∑ j ∈ Finset.range (Ncount 0 T), cutoffGap T j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => cutoffGap_nonneg T j)
      _ ≤ T := by rw [sum_cutoffGap]; linarith
  have hsum := Finset.sum_le_sum (s := s) fun j _ =>
    le_max_left (q - unfoldingScale T * cutoffGap T j) (0 : ℝ)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  have he := (exterior_bounds T g (by decide : 0 < 1)).2
  rw [fullScore_width_one] at he
  have hcard : bandScore T g 1 = (s.card : ℝ) := by
    simp [bandScore, edgeScore, primeKernel, Finset.range_one, s]
  rw [hcard] at he
  have hcrit := (simpleCriticalCount_le_criticalLineCount T).trans (criticalLineCount_le_count T)
  have hties : (originalBandTieCount T g : ℝ) ≤ (Ncount 0 T : ℝ) - simpleCriticalCount T := by
    rw [← Nat.cast_sub hcrit]
    exact_mod_cast (originalBandTieCount_bounds T g).1.trans
      (zeroInteriorGapCount_bounds_simpleCriticalDeficit T).1
  have hn : (Ncount 0 T : ℝ) ≤ ((Ncount 0 T - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show Ncount 0 T ≤ (Ncount 0 T - 1) + 1 by omega)
  have hc : (simpleCriticalCount T : ℝ) - 1 -
      2 * ((Finset.univ \ wideInghamPairBand T g).card : ℝ) + originalBandTieCount T g ≤
      (s.card : ℝ) := by linarith only [he, hties, hn]
  have hraw : q * ((simpleCriticalCount T : ℝ) - 1 -
      2 * ((Finset.univ \ wideInghamPairBand T g).card : ℝ)) - unfoldingScale T * T +
      q * originalBandTieCount T g ≤
      ∑ j ∈ s, max (q - unfoldingScale T * cutoffGap T j) 0 := by
    linarith only [mul_le_mul_of_nonneg_left hc hq, hsum, mul_le_mul_of_nonneg_left hspan hscale]
  have h := div_le_div_of_nonneg_right hraw (Nat.cast_nonneg (Ncount 0 T))
  change _ ≤ originalBandShortfall T g q at h
  rw [add_div, mul_div_assoc q, originalBandShortfall_split T g q hq] at h
  linarith only [h]

end RiemannResearch.Analysis.GLSSPrimeTwoBand
