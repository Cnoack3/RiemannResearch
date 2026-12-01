import RiemannResearch.Analysis.ActualDyadicJointLaws
import RiemannResearch.Analysis.DyadicJointGaussianModes
import RiemannResearch.Analysis.DyadicJointSignedTests
import RiemannResearch.RH.WeilExplicitFormula.RvM.NcountWindow

/-!
# Rank intervals for the actual dyadic zero law

A bin in relative height is paired with its empirical rank interval.
Both intervals use the open-left, closed-right convention of the zero count.
The statements below account for all analytic multiplicities and hold at
every sufficiently large real window height. The rank estimate is the
uniform Riemann–von Mangoldt estimate in `ActualDyadicJointLaws`.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology ENNReal
namespace RiemannResearch.Analysis.ActualDyadicJointLaws
open DyadicZeroWasserstein ActualZeroOrdinate MontgomeryLocalMass

/-- Empirical CDF of the relative heights in the actual window (U,2U]. -/
def relativeHeightRank (U r : ℝ) : ℝ :=
  (Ncount U (U * (1 + r)) : ℝ) / mass U

/-- Length of a rank interval equals the full normalized mass of its bin,
including every label at the right endpoint and none at the left. -/
theorem relativeHeightRank_sub {U l r : ℝ} (hU : 0 ≤ U) (hl : 0 ≤ l) (hlr : l ≤ r) :
    relativeHeightRank U r - relativeHeightRank U l =
      (Ncount (U * (1 + l)) (U * (1 + r)) : ℝ) / mass U := by
  have h₁ : U ≤ U * (1 + l) := by nlinarith [mul_nonneg hU hl]
  have h₂ : U * (1 + l) ≤ U * (1 + r) :=
    mul_le_mul_of_nonneg_left (by linarith) hU
  unfold relativeHeightRank
  rw [Ncount_add h₁ h₂, Nat.cast_add]
  ring

theorem relativeHeightRank_zero (U : ℝ) : relativeHeightRank U 0 = 0 := by
  have hadd := Ncount_add (le_refl U) (le_refl U)
  have hc : Ncount U U = 0 := by omega
  simp [relativeHeightRank, hc]

theorem relativeHeightRank_one {U : ℝ} (hn : 0 < Ncount U (2 * U)) :
    relativeHeightRank U 1 = 1 := by
  have hc : (Ncount U (2 * U) : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [relativeHeightRank, mass, show (1 : ℝ) + 1 = 2 by norm_num, mul_comm U 2, hc]

theorem relativeHeightRank_monotoneOn {U : ℝ} (hU : 0 ≤ U) :
    MonotoneOn (relativeHeightRank U) (Ici 0) := by
  intro l hl r _ hlr
  rw [← sub_nonneg, relativeHeightRank_sub hU hl hlr]
  unfold mass
  positivity

/-- Uniform mass of each target rank interval is exactly the normalized
arithmetic bin count, including bins of zero total weight. -/
theorem relativeHeightRank_interval_mass {U l r : ℝ}
    (hU : 0 ≤ U) (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1)
    (hn : 0 < Ncount U (2 * U)) :
    unif (Ioc (relativeHeightRank U l) (relativeHeightRank U r)) =
      ENNReal.ofReal ((Ncount (U * (1 + l)) (U * (1 + r)) : ℝ) / mass U) := by
  have hMono := relativeHeightRank_monotoneOn hU
  have hLow : 0 ≤ relativeHeightRank U l := by
    rw [← relativeHeightRank_zero U]
    exact hMono (by simp) hl hl
  have hHigh : relativeHeightRank U r ≤ 1 := by
    rw [← relativeHeightRank_one hn]
    exact hMono (hl.trans hlr) (by simp) hr
  have hSubset : Ioc (relativeHeightRank U l) (relativeHeightRank U r) ⊆ Ioc 0 1 :=
    fun x hx => ⟨hLow.trans_lt hx.1, hx.2.trans hHigh⟩
  rw [unif, Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr hSubset,
    Real.volume_Ioc, relativeHeightRank_sub hU hl hlr]

/-- The rank-interval measures, with their original masses, sum to exactly
uniform height. This telescopes even across consecutive empty source bins. -/
theorem sum_rankBin_target_measures {U : ℝ} (hU : 0 ≤ U)
    (hn : 0 < Ncount U (2 * U)) {G : ℕ} (hG : 0 < G) :
    (∑ j ∈ Finset.range G, volume.restrict
      (Ioc (relativeHeightRank U ((j : ℝ) / G))
        (relativeHeightRank U (((j : ℝ) + 1) / G)))) = unif := by
  let e : ℕ → ℝ := fun i => relativeHeightRank U ((i : ℝ) / G)
  have hG' : (0 : ℝ) < G := by exact_mod_cast hG
  have he : Monotone e := by
    intro i j hij
    exact relativeHeightRank_monotoneOn hU
      (show 0 ≤ (i : ℝ) / G from div_nonneg (Nat.cast_nonneg _) hG'.le)
      (show 0 ≤ (j : ℝ) / G from div_nonneg (Nat.cast_nonneg _) hG'.le)
      (div_le_div_of_nonneg_right (by exact_mod_cast hij) hG'.le)
  have hPrefix (k : ℕ) : (∑ j ∈ Finset.range k, volume.restrict (Ioc (e j) (e (j + 1)))) =
      volume.restrict (Ioc (e 0) (e k)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have hDis : Disjoint (Ioc (e 0) (e k)) (Ioc (e k) (e (k + 1))) :=
        Set.disjoint_left.mpr (fun x hx hy => (not_lt_of_ge hx.2) hy.1)
      rw [← Measure.restrict_union hDis measurableSet_Ioc]
      congr 1
      ext x
      constructor
      · rintro (hx | hx)
        · exact ⟨hx.1, hx.2.trans (he (Nat.le_succ k))⟩
        · exact ⟨(he (Nat.zero_le k)).trans_lt hx.1, hx.2⟩
      · rintro ⟨hx₀, hx₁⟩
        by_cases hx : x ≤ e k
        · exact Or.inl ⟨hx₀, hx⟩
        · exact Or.inr ⟨lt_of_not_ge hx, hx₁⟩
  have he0 : e 0 = 0 := by simp [e, relativeHeightRank_zero]
  have heG : e G = 1 := by simp [e, hG'.ne', relativeHeightRank_one hn]
  have hTotal := hPrefix G
  rw [he0, heG] at hTotal
  simpa [e, unif] using hTotal

/-- Source and target relative heights belong to a bin and its rank interval. -/
def rankBinRelated (U : ℝ) (G : ℕ) (s v : ℝ) : Prop :=
  ∃ b : Fin G,
    s ∈ Ioc ((b.val : ℝ) / G) (((b.val : ℝ) + 1) / G) ∧
    v ∈ Ioc (relativeHeightRank U ((b.val : ℝ) / G))
      (relativeHeightRank U (((b.val : ℝ) + 1) / G))

/-- Pointwise upward height cost on a bin paired with its rank interval.
The bound uses the inclusive CDF and applies to all bin counts simultaneously. -/
theorem eventually_rankBin_upward :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ U : ℝ in atTop, ∀ (G : ℕ) (s v : ℝ),
      rankBinRelated U G s v → 2 * max (v - s) 0 ≤ 2 * ((G : ℝ)⁻¹ + A / U) := by
  obtain ⟨A, hA, hRank⟩ := eventually_height_rank_upper
  refine ⟨A, hA, ?_⟩
  filter_upwards [hRank, eventually_gt_atTop (0 : ℝ)] with U hRU hU
  rintro G s v ⟨b, hs, hv⟩
  have hG : (0 : ℝ) < G := by exact_mod_cast (Nat.zero_lt_of_lt b.isLt)
  have hb : (b.val : ℝ) + 1 ≤ G := by exact_mod_cast (Nat.succ_le_of_lt b.isLt)
  have hEnd : ((b.val : ℝ) + 1) / G ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by positivity) hG.le, (div_le_iff₀ hG).2 (by simpa using hb)⟩
  have hUpper : v ≤ ((b.val : ℝ) + 1) / G + A / U := hv.2.trans (hRU _ hEnd)
  have hWidth : ((b.val : ℝ) + 1) / G = (b.val : ℝ) / G + (G : ℝ)⁻¹ := by ring
  rw [hWidth] at hUpper
  have hLower : (b.val : ℝ) / G < s := hs.1
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact max_le (by linarith) (add_nonneg (inv_nonneg.mpr hG.le) (div_nonneg hA hU.le))

/-- Integrated upward height cost for any probability coupling respecting
the bin-to-rank support. The two angular marginals can be coupled arbitrarily. -/
theorem eventually_rankBin_upward_integral :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ U : ℝ in atTop, ∀ (P : Finset ℕ) (G : ℕ)
      (π : Measure (Space P × Space P)) [IsProbabilityMeasure π],
      (∀ᵐ xy ∂π, rankBinRelated U G xy.1.2.1 xy.2.2.1) →
      (∫ xy, 2 * max (xy.2.2.1 - xy.1.2.1) 0 ∂π) ≤ 2 * ((G : ℝ)⁻¹ + A / U) := by
  obtain ⟨A, hA, hPoint⟩ := eventually_rankBin_upward
  refine ⟨A, hA, ?_⟩
  filter_upwards [hPoint] with U hU
  intro P G π hπ hSupport
  let C : ℝ := 2 * ((G : ℝ)⁻¹ + A / U)
  have hBound : (∀ᵐ xy ∂π, 2 * max (xy.2.2.1 - xy.1.2.1) 0 ≤ C) :=
    hSupport.mono (fun xy h => hU G _ _ h)
  have hPos : (∀ᵐ xy ∂π, 0 ≤ 2 * max (xy.2.2.1 - xy.1.2.1) 0) :=
    Filter.Eventually.of_forall (fun xy => mul_nonneg (by norm_num) (le_max_right _ _))
  calc
    _ ≤ ∫ _xy : Space P × Space P, C ∂π :=
      integral_mono_of_nonneg hPos (integrable_const C) hBound
    _ = C := by simp

/-- Polynomial size of the exact radian frequency array used in the dyadic
Gaussian estimate, with the zero mode removed. -/
theorem frequencyGrid_card_bound (d n : ℕ) :
    ((frequencyGrid d n).card : ℝ) ≤ 3 ^ d * ((n : ℝ) + 1) ^ (2 * d) := by
  classical
  let H : ℤ := ((n + 1 : ℕ) : ℤ) ^ 2
  let box := Fintype.piFinset (fun _ : Fin d => Finset.Icc (-H) H)
  have hcard : (frequencyGrid d n).card ≤ box.card :=
    Finset.card_image_le.trans (Finset.card_le_card (Finset.erase_subset _ _))
  have hc : (Finset.Icc (-H) H).card = 2 * (n + 1) ^ 2 + 1 := by
    rw [Int.card_Icc, show H = (((n + 1) ^ 2 : ℕ) : ℤ) by simp [H]]
    omega
  have hb : box.card = (2 * (n + 1) ^ 2 + 1) ^ d := by
    simp [box, Fintype.card_piFinset, hc]
  rw [hb] at hcard
  have hh : ((frequencyGrid d n).card : ℝ) ≤ (2 * ((n : ℝ) + 1) ^ 2 + 1) ^ d :=
    by exact_mod_cast hcard
  apply hh.trans
  have hbase : 2 * ((n : ℝ) + 1) ^ 2 + 1 ≤ 3 * ((n : ℝ) + 1) ^ 2 :=
    by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  simpa only [mul_pow, pow_mul] using pow_le_pow_left₀ (by positivity) hbase d

/-- Sum the absolute Fourier discrepancies separately over the bins. This
bounds the total unmatched angular mass after binwise polynomial smoothing. -/
theorem ae_binned_absolute_modes (d : ℕ) :
    ∀ᵐ a : (Fin d → ℝ) ∂volume, ∀ᶠ n : ℕ in atTop,
      ∀ (B : ℕ) (left right : Fin B → ℝ),
        (∀ j, left j ∈ Icc (0 : ℝ) (512 * (256 : ℝ) ^ n)) →
        (∀ j, right j ∈ Icc (0 : ℝ) (512 * (256 : ℝ) ^ n)) →
        (∑ j, ∑ h ∈ frequencyGrid d n, ‖ordinateSum (right j) (∑ k, h k * a k) -
          ordinateSum (left j) (∑ k, h k * a k)‖) ≤
          B * ((frequencyGrid d n).card * (4 * (128 : ℝ) ^ n)) := by
  filter_upwards [ae_all_real_fourier_blocks d] with a ha
  filter_upwards [ha] with n hn B left right hl hr
  calc
    _ ≤ ∑ _j : Fin B, ∑ _h ∈ frequencyGrid d n, 4 * (128 : ℝ) ^ n := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro h hh
      apply (norm_sub_le _ _).trans
      linarith [hn _ (hl j) h hh, hn _ (hr j) h hh]
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem eventually_polynomial_mode_budget (d : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, 4 * (3 : ℝ) ^ d * ((n : ℝ) + 1) ^ (2 * d + 4) ≤
      c * (2 : ℝ) ^ n := by
  let k := 2 * d + 4
  let C : ℝ := 4 * (3 : ℝ) ^ d * 2 ^ k
  have hC : 0 < C := by dsimp [C]; positivity
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1 : ℝ) < 2)
  have hSmall := hlim.eventually_le_const (show (0 : ℝ) < c / C from div_pos hc hC)
  filter_upwards [hSmall, eventually_ge_atTop 1] with n hn hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hBase : (n : ℝ) + 1 ≤ 2 * n := by linarith
  have hPow := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ n + 1) hBase k
  rw [mul_pow] at hPow
  have hMain : (n : ℝ) ^ k * C ≤ c * 2 ^ n :=
    (div_le_div_iff₀ (by positivity) hC).mp hn
  calc
    _ ≤ 4 * (3 : ℝ) ^ d * (2 ^ k * (n : ℝ) ^ k) :=
      mul_le_mul_of_nonneg_left hPow (by positivity)
    _ = (n : ℝ) ^ k * C := by dsimp [C]; ring
    _ ≤ _ := hMain

/-- With (n+1)^2 height bins, normalized binwise angular Fourier discrepancies
are at most (n+1)⁻² simultaneously on the entire real block [256^n,256^(n+1)].
The Fourier estimates give this for Lebesgue-almost every fixed scale vector. -/
theorem ae_normalized_bin_modes (d : ℕ) :
    ∀ᵐ a : (Fin d → ℝ) ∂volume, ∀ᶠ n : ℕ in atTop, ∀ U : ℝ,
      (256 : ℝ) ^ n ≤ U → U ≤ (256 : ℝ) ^ (n + 1) →
      ∀ (left right : Fin ((n + 1) ^ 2) → ℝ),
        (∀ j, left j ∈ Icc U (2 * U)) → (∀ j, right j ∈ Icc U (2 * U)) →
        (∑ j, ∑ h ∈ frequencyGrid d n, ‖ordinateSum (right j) (∑ k, h k * a k) -
          ordinateSum (left j) (∑ k, h k * a k)‖) / mass U ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
  obtain ⟨c, _, hc, _, hMass⟩ := dyadic_mass_bounds
  have hLargeU : ∀ᶠ U : ℝ in atTop, c * U ≤ mass U := by
    filter_upwards [hMass, Real.tendsto_log_atTop.eventually_ge_atTop 1,
      eventually_ge_atTop (0 : ℝ)] with U hm hl hu
    apply le_trans _ hm.1
    simpa using mul_le_mul_of_nonneg_left hl (mul_nonneg hc.le hu)
  obtain ⟨t, ht⟩ := eventually_atTop.1 hLargeU
  have ht' : ∀ᶠ n : ℕ in atTop, t ≤ (256 : ℝ) ^ n :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 256)).eventually_ge_atTop t
  filter_upwards [ae_binned_absolute_modes d] with a ha
  filter_upwards [ha, ht', eventually_polynomial_mode_budget d hc] with n hFourier hT hPoly
  intro U hU₀ hU₁ left right hl hr
  have hUpos : 0 < U := lt_of_lt_of_le (by positivity) hU₀
  have hM := ht U (hT.trans hU₀)
  have hMpos : 0 < mass U := (mul_pos hc hUpos).trans_le hM
  have hWindow : Icc U (2 * U) ⊆ Icc (0 : ℝ) (512 * (256 : ℝ) ^ n) := by
    intro x hx
    have htop : 2 * U ≤ 512 * (256 : ℝ) ^ n := by
      rw [pow_succ] at hU₁
      linarith
    exact ⟨hUpos.le.trans hx.1, hx.2.trans htop⟩
  have hsum := hFourier ((n + 1) ^ 2) left right (fun j => hWindow (hl j)) (fun j => hWindow (hr j))
  push_cast at hsum
  apply (div_le_div_iff₀ hMpos (by positivity)).2
  rw [one_mul]
  calc
    _ ≤ ((n : ℝ) + 1) ^ 2 * ((frequencyGrid d n).card * (4 * (128 : ℝ) ^ n)) *
        ((n : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_right hsum (by positivity)
    _ ≤ ((n : ℝ) + 1) ^ 2 * ((3 ^ d * ((n : ℝ) + 1) ^ (2 * d)) *
          (4 * (128 : ℝ) ^ n)) * ((n : ℝ) + 1) ^ 2 := by
      gcongr
      exact frequencyGrid_card_bound d n
    _ = (4 * (3 : ℝ) ^ d * ((n : ℝ) + 1) ^ (2 * d + 4)) * (128 : ℝ) ^ n := by
      rw [pow_add ((n : ℝ) + 1) (2 * d) 4]
      ring
    _ ≤ (c * (2 : ℝ) ^ n) * (128 : ℝ) ^ n := mul_le_mul_of_nonneg_right hPoly (by positivity)
    _ = c * (256 : ℝ) ^ n := by rw [mul_assoc, ← mul_pow]; norm_num
    _ ≤ c * U := mul_le_mul_of_nonneg_left hU₀ hc.le
    _ ≤ mass U := hM

/-- The Gaussian estimates are indexed by Fin d and the joint transport law
by Finset.range d. Reindexing Lebesgue scales preserves every a.e. assertion. -/
theorem ae_range_scales_of_fin (d : ℕ) {good : (Fin d → ℝ) → Prop}
    (h : ∀ᵐ a : (Fin d → ℝ) ∂volume, good a) :
    ∀ᵐ a : (↥(Finset.range d) → ℝ) ∂volume,
      good (fun j : Fin d => a ⟨j.val, Finset.mem_range.mpr j.isLt⟩) := by
  let e : (↥(Finset.range d)) ≃ Fin d :=
    { toFun := fun j => ⟨j.val, Finset.mem_range.mp j.property⟩
      invFun := fun j => ⟨j.val, Finset.mem_range.mpr j.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (volume_measurePreserving_piCongrLeft (fun _ : Fin d => ℝ) e).quasiMeasurePreserving.ae h

/-- A single set of generic scales works for all sufficiently large real U.
Each U has a block, a square bin count, and a normalized binwise Fourier
error at most (log 256)^2/(log U)^2. -/
theorem ae_all_real_normalized_bin_modes (d : ℕ) :
    ∀ᵐ a : (Fin d → ℝ) ∂volume, ∀ᶠ U : ℝ in atTop, ∃ n : ℕ,
      (256 : ℝ) ^ n ≤ U ∧ U < (256 : ℝ) ^ (n + 1) ∧
      ∀ (left right : Fin ((n + 1) ^ 2) → ℝ),
        (∀ j, left j ∈ Icc U (2 * U)) → (∀ j, right j ∈ Icc U (2 * U)) →
        (∑ j, ∑ h ∈ frequencyGrid d n, ‖ordinateSum (right j) (∑ k, h k * a k) -
          ordinateSum (left j) (∑ k, h k * a k)‖) / mass U ≤
          (Real.log 256) ^ 2 / (Real.log U) ^ 2 := by
  filter_upwards [ae_normalized_bin_modes d] with a ha
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ha
  filter_upwards [eventually_ge_atTop ((256 : ℝ) ^ n₀),
    eventually_gt_atTop (1 : ℝ)] with U h₀ hU
  obtain ⟨n, hBegin, hEnd⟩ := exists_nat_pow_near hU.le (by norm_num : (1 : ℝ) < 256)
  have hN : n₀ ≤ n := by
    by_contra! h
    have hP : (256 : ℝ) ^ (n + 1) ≤ (256 : ℝ) ^ n₀ :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  refine ⟨n, hBegin, hEnd, ?_⟩
  intro left right hl hr
  apply (hn₀ n hN U hBegin hEnd.le left right hl hr).trans
  have hUpos : 0 < U := lt_trans zero_lt_one hU
  have hLog : Real.log U ≤ ((n : ℝ) + 1) * Real.log 256 := by
    simpa [Real.log_pow] using Real.log_le_log hUpos hEnd.le
  have hLogPos := Real.log_pos hU
  apply (div_le_div_iff₀ (by positivity) (sq_pos_of_pos hLogPos)).2
  rw [one_mul]
  exact (pow_le_pow_left₀ hLogPos.le hLog 2).trans_eq (by ring)

/-- The Fourier coefficient of a physical bin is a sum over the labelled
occurrences of the same dyadic window, including all ties at the right end. -/
theorem bin_mode_eq_copies {U l r : ℝ} (hU : 0 < U) (hl : l ∈ Icc (0 : ℝ) 1)
    (hr : r ∈ Icc (0 : ℝ) 1) (hlr : l ≤ r) (u : ℝ) :
    (∑ i : Occ U, if height U i.1.val.im ∈ Ioc l r then
        ZeroOrdinate.phase u i.1.val.im else 0) =
      ordinateSum (U * (1 + r)) u - ordinateSum (U * (1 + l)) u := by
  classical
  calc
    _ = (∑ i : Occ U, if height U i.1.val.im ≤ r then ZeroOrdinate.phase u i.1.val.im else 0) -
        (∑ i : Occ U, if height U i.1.val.im ≤ l then ZeroOrdinate.phase u i.1.val.im else 0) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hilo : height U i.1.val.im ≤ l
      · simp [Set.mem_Ioc, hilo, hilo.trans hlr, not_lt_of_ge hilo]
      · by_cases hihi : height U i.1.val.im ≤ r <;>
          simp [Set.mem_Ioc, hilo, hihi, lt_of_not_ge hilo]
    _ = _ := by
      rw [prefix_eq_copies hU hr u, prefix_eq_copies hU hl u]
      ring

end RiemannResearch.Analysis.ActualDyadicJointLaws
