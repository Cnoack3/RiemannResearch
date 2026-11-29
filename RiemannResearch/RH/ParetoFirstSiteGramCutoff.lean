import RiemannResearch.RH.ParetoFirstSiteGramPrefix
import RiemannResearch.RH.ParetoFirstSiteGramTrialTail
import RiemannResearch.RH.ParetoOrdinateCenteredFluctuations

/-! # Endpoint cutoff for the moving first-site trial

Source: user-provided endpoint cutoff argument. The final conditional
criterion uses the exact vanishing of high-conductor functionals on every
lower fit. The signed column-energy product remains an open estimate.
-/

noncomputable section
open Filter
open scoped BigOperators Topology
namespace RiemannResearch.RH.Pareto.OrdinateCosine
open CoefficientStabilization RiemannResearch.Analysis

/-- A load bound with exponent a removes every cutoff 0 < b ≤ 2a/3,
uniformly in the rank. At equality the decay comes from the little-o estimate. -/
theorem firstSiteGram_moving_head_of_load {a b D : ℝ} (hb : 0 < b)
    (hba : 3 * b ≤ 2 * a) (hD : 0 ≤ D)
    (hload : ∀ᶠ N : ℕ in atTop,
      firstSiteLoadBound N ≤ D * Real.exp (-a * firstSiteConductorProfile N))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ r,
      ∑ i ∈ firstSiteGramConductors r (firstSiteConductorCutoff b N),
        |firstSiteGramTerm N r i| < ε := by
  let t := ε / (D + 1)
  have ht : 0 < t := by dsimp [t]; positivity
  have hK := firstSiteConductorCutoff_tendsto hb
  filter_upwards [hload, hK.eventually (firstSiteGramPrefixMass_uniform_little_o ht),
    firstSiteConductorProfile_tendsto.eventually_ge_atTop (0 : ℝ)] with N hN hmass hp
  intro r
  let K := firstSiteConductorCutoff b N
  let φ := firstSiteConductorProfile N
  have hfloor : (K : ℝ) ≤ Real.exp (b * φ) := Nat.floor_le (Real.exp_pos _).le
  have hs : Real.sqrt K ≤ Real.exp (b * φ / 2) := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨(Real.exp_pos _).le, ?_⟩
    rw [sq, ← Real.exp_add]
    convert hfloor using 2
    ring
  have hcancel : (K : ℝ) * Real.sqrt K * Real.exp (-a * φ) ≤ 1 := calc
    _ ≤ Real.exp (b * φ) * Real.exp (b * φ / 2) * Real.exp (-a * φ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hfloor hs (Real.sqrt_nonneg _) (Real.exp_pos _).le)
        (Real.exp_pos _).le
    _ ≤ 1 := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
      have h := mul_le_mul_of_nonneg_right hba hp
      dsimp only [φ]
      linarith
  calc
    _ ≤ ∑ i ∈ firstSiteGramConductors r K, |firstSiteGramCoefficients r i| *
        firstSiteLoadBound N := by
      apply Finset.sum_le_sum
      intro i _
      rw [firstSiteGramTerm, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (firstSiteMobius_residue_load_le N i.val) (abs_nonneg _)
    _ = firstSiteGramPrefixMass r K * firstSiteLoadBound N := (Finset.sum_mul ..).symm
    _ ≤ (t * ((K : ℝ) * Real.sqrt K)) * (D * Real.exp (-a * φ)) :=
      mul_le_mul (hmass r) hN (Real.sqrt_nonneg _) (by positivity)
    _ = (t * D) * ((K : ℝ) * Real.sqrt K * Real.exp (-a * φ)) := by ring
    _ ≤ t * D := by simpa using mul_le_mul_of_nonneg_left hcancel (mul_nonneg ht.le hD)
    _ < ε := by
      have he : t * (D + 1) = ε := div_mul_cancel₀ _ (by linarith : D + 1 ≠ 0)
      linarith

/-- The two signed limits at every admissible exponent. -/
theorem firstSiteGram_moving_limits_of_load {a b D : ℝ} (hb : 0 < b)
    (hba : 3 * b ≤ 2 * a) (hD : 0 ≤ D)
    (hload : ∀ᶠ N : ℕ in atTop,
      firstSiteLoadBound N ≤ D * Real.exp (-a * firstSiteConductorProfile N)) :
    Tendsto (fun N => firstSiteGramTail N (2*N+1) (firstSiteConductorCutoff b N))
        atTop (𝓝 (-‖firstSiteResidual‖ ^ 2)) ∧
      Tendsto (fun N => firstSiteGramTailPairing (2*N+1) (firstSiteConductorCutoff b N)
        (firstSiteMobiusTrial N)) atTop (𝓝 (‖firstSiteResidual‖ ^ 2)) := by
  let r := fun N : ℕ => 2*N+1
  let K := firstSiteConductorCutoff b
  have hr : Tendsto r atTop atTop := tendsto_atTop.mpr fun n =>
    (eventually_ge_atTop n).mono fun k hk => (show n ≤ 2*k+1 by omega)
  have hs : Tendsto (fun N => ∑ i ∈ firstSiteGramConductors (r N) (K N),
      firstSiteGramTerm N (r N) i) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [firstSiteGram_moving_head_of_load hb hba hD hload hε] with N hN
    rw [Real.dist_eq, sub_zero]
    exact (Finset.abs_sum_le_sum_abs _ _).trans_lt (hN (r N))
  have hres := ((finiteSiteResidual_tendsto.comp hr).norm.pow 2).neg.sub hs
  rw [sub_zero] at hres
  have htail : Tendsto (fun N => firstSiteGramTail N (r N) (K N)) atTop
      (𝓝 (-‖firstSiteResidual‖ ^ 2)) := by
    apply hres.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have hx := firstSiteGram_conductor_split N (r N) (K N) hN le_rfl
    change -‖finiteSiteResidual (r N)‖ ^ 2 -
      ∑ i ∈ firstSiteGramConductors (r N) (K N), firstSiteGramTerm N (r N) i =
        firstSiteGramTail N (r N) (K N)
    linarith only [hx]
  refine ⟨htail, ?_⟩
  have hK := firstSiteConductorCutoff_tendsto hb
  have hdiff := ((firstSiteGramReciprocalTail_tendsto r hK).const_mul (1 / 2 : ℝ)).sub htail
  rw [mul_zero, zero_sub, neg_neg] at hdiff
  apply hdiff.congr'
  filter_upwards [hK.eventually_gt_atTop 0] with N hN
  rw [firstSiteGramTail_eq_reciprocal_sub_trial _ _ _ hN]
  ring

/-- The unconditional Mertens exponent supplies the whole closed upper range. -/
theorem firstSiteGram_moving_cutoffs :
    ∃ a : ℝ, 0 < a ∧ ∃ D : ℝ, 0 ≤ D ∧
      (∀ᶠ N : ℕ in atTop, firstSiteLoadBound N ≤ D * Real.exp (-a * firstSiteConductorProfile N)) ∧
      ∀ b : ℝ, 0 < b → 3*b ≤ 2*a →
        Tendsto (fun N => firstSiteGramTail N (2*N+1) (firstSiteConductorCutoff b N))
          atTop (𝓝 (-‖firstSiteResidual‖ ^ 2)) ∧
        Tendsto (fun N => firstSiteGramTailPairing (2*N+1) (firstSiteConductorCutoff b N)
          (firstSiteMobiusTrial N)) atTop (𝓝 (‖firstSiteResidual‖ ^ 2)) := by
  obtain ⟨a, ha, D, hD, hload⟩ := firstSiteLoadBound_stretched
  exact ⟨a, ha, D, hD, hload, fun _ hb hba => firstSiteGram_moving_limits_of_load hb hba hD hload⟩

/-- The high-conductor trial (or any test) acts only on the increment of the
fit from a rank below the cutoff. The whole signed column difference is
formed before its dual energy is taken. -/
theorem firstSiteGramTailPairing_sq_le_columnEnergy (r K m : ℕ) (hm : m + 1 ≤ K)
    (f : ThresholdHilbert) :
    (firstSiteGramTailPairing r K f) ^ 2 ≤
      ‖firstSiteGramProjection r - firstSiteGramProjection m‖ ^ 2 *
        mobiusColumnEnergy (Finset.univ \ firstSiteGramConductors r K)
          (fun i => inner ℝ (residueAtom i.val) f) (r+1) := by
  let S := Finset.univ \ firstSiteGramConductors r K
  let w : Fin r → ℝ := fun i => inner ℝ (residueAtom i.val) f
  have low (i : Fin r) (hi : i ∈ S) : coefficientCLM (i.val+2) (firstSiteGramProjection m) = 0 := by
    have hn := (Finset.mem_sdiff.mp hi).2
    have hd : K < i.val+2 := by
      by_contra! h
      exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rw [firstSiteGramProjection, firstSiteGram_synthesis, map_sum]
    apply Finset.sum_eq_zero
    intro j _
    have hj := j.isLt
    simp [map_smul, coefficientCLM_biorthogonal, show i.val ≠ j.val by omega]
  have he : firstSiteGramTailPairing r K f = ∑ i ∈ S,
      w i * coefficientCLM (i.val+2) (firstSiteGramProjection r - firstSiteGramProjection m) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_sub, low i hi, sub_zero, firstSiteGramProjection, firstSiteGram_synthesis,
      coefficient_finite_sum]
  rw [he]
  exact mobiusColumn_pairing_sq_le S (fun i _ => by have := i.isLt; omega) w _

/-- Dual energy of the actual dyadic trial loads at rank 2N+1. -/
def firstSiteTrialColumnEnergy (N K : ℕ) : ℝ :=
  mobiusColumnEnergy (Finset.univ \ firstSiteGramConductors (2 * N + 1) K)
    (fun i => inner ℝ (residueAtom i.val) (firstSiteMobiusTrial N)) (2 * N + 1 + 1)

/-- The remaining analytic estimate can be a product: growth of the
signed dual energy is allowed if the actual projection increment offsets it. -/
theorem firstSiteResidual_zero_of_columnEnergy_product {a b D : ℝ} (hb : 0 < b)
    (hba : 3 * b ≤ 2 * a) (hD : 0 ≤ D)
    (hload : ∀ᶠ N : ℕ in atTop,
      firstSiteLoadBound N ≤ D * Real.exp (-a * firstSiteConductorProfile N))
    (m : ℕ → ℕ) (hm : ∀ᶠ N : ℕ in atTop, m N + 1 ≤ firstSiteConductorCutoff b N)
    (hproduct : Tendsto (fun N : ℕ =>
      ‖firstSiteGramProjection (2 * N + 1) - firstSiteGramProjection (m N)‖ ^ 2 *
        firstSiteTrialColumnEnergy N (firstSiteConductorCutoff b N))
        atTop (𝓝 0)) : firstSiteResidual = 0 := by
  have ht := (firstSiteGram_moving_limits_of_load hb hba hD hload).2.pow 2
  have hz := le_of_tendsto_of_tendsto ht hproduct
    (hm.mono fun N hN => firstSiteGramTailPairing_sq_le_columnEnergy _ _ _ hN _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg _))))

/-- If the defect is nonzero, the transposed trial energy must diverge along
the full cutoff sequence. Boundedness on any cofinal subsequence would force RH. -/
theorem firstSiteTrialColumnEnergy_tendsto_of_not_rh {a b D : ℝ} (hb : 0 < b)
    (hba : 3 * b ≤ 2 * a) (hD : 0 ≤ D)
    (hload : ∀ᶠ N : ℕ in atTop,
      firstSiteLoadBound N ≤ D * Real.exp (-a * firstSiteConductorProfile N))
    (hn : ¬ RiemannHypothesis) :
    Tendsto (fun N => firstSiteTrialColumnEnergy N (firstSiteConductorCutoff b N))
      atTop atTop := by
  let K := firstSiteConductorCutoff b
  let r := fun N : ℕ => 2 * N + 1
  let m := fun N => K N - 1
  have hK := firstSiteConductorCutoff_tendsto hb
  have hm : Tendsto m atTop atTop := tendsto_atTop.mpr fun t =>
    (hK.eventually_ge_atTop (t + 1)).mono fun N h => by
      change t + 1 ≤ K N at h
      change t ≤ K N - 1
      omega
  have hr : Tendsto r atTop atTop := tendsto_atTop.mpr fun t =>
    (eventually_ge_atTop t).mono fun N h => (show t ≤ 2 * N + 1 by omega)
  have hx : Tendsto firstSiteGramProjection atTop
      (𝓝 (closedSpace.starProjection (paretoPointHilbert 0))) :=
    ExhaustiveWalk.walkProjection_tendsto residueAtom id Function.surjective_id _
  have hdiff := (hx.comp hr).sub (hx.comp hm)
  rw [sub_self] at hdiff
  have hgap := hdiff.norm.pow 2
  rw [norm_zero, zero_pow (by decide : 2 ≠ 0)] at hgap
  have hpos : 0 < ‖firstSiteResidual‖ :=
    norm_pos_iff.mpr (fun h => hn (firstSiteResidual_zero_iff.mp h))
  have hp := (firstSiteGram_moving_limits_of_load hb hba hD hload).2.pow 2
  let t := (‖firstSiteResidual‖ ^ 2) ^ 2 / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have ht' : t < (‖firstSiteResidual‖ ^ 2) ^ 2 := by
    exact half_lt_self (sq_pos_of_pos (sq_pos_of_pos hpos))
  apply tendsto_atTop.mpr
  intro C
  have hC := hgap.mul_const C
  rw [zero_mul] at hC
  filter_upwards [hC.eventually_lt_const ht, hp.eventually_const_lt ht',
    hK.eventually_gt_atTop 0] with N hsmall hlarge hKpos
  by_contra! hE
  have hmK : m N + 1 ≤ K N := by
    change K N - 1 + 1 ≤ K N
    change 0 < K N at hKpos
    omega
  have hbound := firstSiteGramTailPairing_sq_le_columnEnergy (r N) (K N) (m N)
    hmK (firstSiteMobiusTrial N)
  have habs := hbound.trans (mul_le_mul_of_nonneg_left hE.le (sq_nonneg _))
  exact (not_lt_of_ge habs) (hsmall.trans hlarge)

/--
info: 'RiemannResearch.RH.Pareto.OrdinateCosine.firstSiteGram_moving_cutoffs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms firstSiteGram_moving_cutoffs

/--
info: 'RiemannResearch.RH.Pareto.OrdinateCosine.firstSiteResidual_zero_of_columnEnergy_product' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms firstSiteResidual_zero_of_columnEnergy_product

/--
info: 'RiemannResearch.RH.Pareto.OrdinateCosine.firstSiteTrialColumnEnergy_tendsto_of_not_rh' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms firstSiteTrialColumnEnergy_tendsto_of_not_rh

private theorem firstSiteGramProjection_inner_error (N r : ℕ) :
    inner ℝ (firstSiteGramProjection r) (firstSiteMobiusError N) =
      ∑ i : Fin r, firstSiteGramTerm N r i := by
  rw [firstSiteGramProjection, firstSiteGram_synthesis, sum_inner]
  simp [firstSiteGramTerm, real_inner_smul_left, mul_comm]

/-- The signed increment pairs with the complete exact-head error. The only
correction to the finite defect is the signed load of the lower fit. -/
theorem firstSiteGram_increment_error_exact (N r m : ℕ) (hN : 0 < N) (hr : 2*N+1 ≤ r) :
    inner ℝ (firstSiteGramProjection r - firstSiteGramProjection m) (firstSiteMobiusError N) =
      -‖finiteSiteResidual r‖ ^ 2 - ∑ i : Fin m, firstSiteGramTerm N m i := by
  rw [inner_sub_left, firstSiteGramProjection_inner_error, firstSiteGramProjection_inner_error]
  have h := firstSiteMobius_signed_gram N r hN hr
  change ‖finiteSiteResidual r‖ ^ 2 = -(∑ i : Fin r, firstSiteGramTerm N r i) at h
  linarith

/-- For every eligible lower fit, the signed error pairing tends to the negative
first-site defect. No rate of convergence for the projection is required here. -/
theorem firstSiteGram_increment_error_limit {a b D : ℝ} (hb : 0 < b)
    (hba : 3*b ≤ 2*a) (hD : 0 ≤ D)
    (hload : ∀ᶠ N : ℕ in atTop, firstSiteLoadBound N ≤ D * Real.exp (-a * firstSiteConductorProfile N))
    (m : ℕ → ℕ) (hm : ∀ᶠ N : ℕ in atTop, m N + 1 ≤ firstSiteConductorCutoff b N) :
    Tendsto (fun N => inner ℝ (firstSiteGramProjection (2*N+1) - firstSiteGramProjection (m N))
      (firstSiteMobiusError N)) atTop (𝓝 (-‖firstSiteResidual‖ ^ 2)) := by
  have hsmall : Tendsto (fun N => ∑ i : Fin (m N), firstSiteGramTerm N (m N) i)
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hm, firstSiteGram_moving_head_of_load hb hba hD hload hε] with N hN hbound
    have hall : firstSiteGramConductors (m N) (firstSiteConductorCutoff b N) = Finset.univ := by
      ext i
      have hi := i.isLt
      simp [firstSiteGramConductors, show i.val + 2 ≤ firstSiteConductorCutoff b N by omega]
    have h := hbound (m N)
    rw [hall] at h
    rw [Real.dist_eq, sub_zero]
    exact (Finset.abs_sum_le_sum_abs _ _).trans_lt h
  have hr : Tendsto (fun N : ℕ => 2*N+1) atTop atTop := tendsto_atTop.mpr fun k =>
    (eventually_ge_atTop k).mono fun n hn => (show k ≤ 2*n+1 by omega)
  have h := ((finiteSiteResidual_tendsto.comp hr).norm.pow 2).neg.sub hsmall
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  exact (firstSiteGram_increment_error_exact N (2*N+1) (m N) hN le_rfl).symm

/-- Only the physical tail of the increment enters Cauchy–Schwarz. The full
error energy is exactly (N+1) times the squared raw load bound. -/
theorem firstSiteGram_increment_error_sq_le (N r m : ℕ) :
    (inner ℝ (firstSiteGramProjection r - firstSiteGramProjection m) (firstSiteMobiusError N))^2 ≤
      ‖hilbertTailShift (firstSiteGramProjection r - firstSiteGramProjection m) N‖^2 *
        (((N : ℝ)+1) * (firstSiteLoadBound N)^2) := by
  have he : ((N : ℝ)+1) * (firstSiteLoadBound N)^2 = ‖firstSiteMobiusError N‖^2 := by
    rw [firstSiteLoadBound, Real.sq_sqrt (by positivity)]
    field_simp
  rw [he]
  exact hilbertTailShift_inner_sq_le _ _ N (firstSiteMobiusError_head N)

/-- An arbitrarily small tail-gain product along cofinally many ranks forces RH.
Its arithmetic smallness remains open. -/
theorem riemannHypothesis_of_frequently_small_firstSiteTailGain {a b D : ℝ} (hb : 0 < b)
    (hba : 3*b ≤ 2*a) (hD : 0 ≤ D)
    (hload : ∀ᶠ N : ℕ in atTop, firstSiteLoadBound N ≤ D * Real.exp (-a * firstSiteConductorProfile N))
    (m : ℕ → ℕ) (hm : ∀ᶠ N : ℕ in atTop, m N + 1 ≤ firstSiteConductorCutoff b N)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop,
      ‖hilbertTailShift (firstSiteGramProjection (2*N+1) - firstSiteGramProjection (m N)) N‖^2 *
        (((N : ℝ)+1) * (firstSiteLoadBound N)^2) < ε) : RiemannHypothesis := by
  apply firstSiteResidual_zero_iff.mp
  by_contra hn
  have hp : 0 < (‖firstSiteResidual‖ ^ 2)^2 := by
    have := norm_pos_iff.mpr hn
    positivity
  have ht := (firstSiteGram_increment_error_limit hb hba hD hload m hm).pow 2
  rw [neg_sq] at ht
  have hev := ht.eventually_const_lt (half_lt_self hp)
  obtain ⟨N, hN, hlarge⟩ := ((hsmall _ (half_pos hp)).and_eventually hev).exists
  exact (not_lt_of_ge (firstSiteGram_increment_error_sq_le N (2*N+1) (m N))) (hN.trans hlarge)

/--
info: 'RiemannResearch.RH.Pareto.OrdinateCosine.riemannHypothesis_of_frequently_small_firstSiteTailGain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms riemannHypothesis_of_frequently_small_firstSiteTailGain

end RiemannResearch.RH.Pareto.OrdinateCosine
