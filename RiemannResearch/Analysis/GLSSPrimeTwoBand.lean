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

end RiemannResearch.Analysis.GLSSPrimeTwoBand
