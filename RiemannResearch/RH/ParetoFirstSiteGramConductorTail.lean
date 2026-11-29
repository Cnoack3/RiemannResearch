import RiemannResearch.RH.ParetoFirstSiteGramGrowth
import RiemannResearch.RH.CanonicalMobiusStretchedEnergy
import RiemannResearch.Analysis.LogProductPowerBounds

/-! # Conductor ranges in the signed first-site Möbius Gram sum

The quantitative Mertens estimate controls the complete Möbius trial error.
Biorthogonality bounds each actual projection coefficient independently of the
legal rank. Together these estimates remove an explicit growing range of
conductors in absolute value. The exact signed contribution of the remaining
conductors still has the full first-site residual as its limit.
-/

noncomputable section
open Filter
open scoped BigOperators Topology
namespace RiemannResearch.RH.Pareto.OrdinateCosine
open CoefficientStabilization RiemannResearch.Analysis

private theorem dualCoeff_abs_bound (d j : ℕ) : |(dualCoeff d j : ℝ)| ≤ 2 := by
  have h (k : ℕ) :
      |(if k ∣ d then ArithmeticFunction.moebius (d / k) else 0 : ℤ)| ≤ 1 := by
    split_ifs
    · exact ArithmeticFunction.abs_moebius_le_one
    · norm_num
  have hi : |dualCoeff d j| ≤ (2 : ℤ) := by
    unfold dualCoeff
    exact (abs_sub _ _).trans (by linarith only [h j, h (j + 1)])
  exact_mod_cast hi

private theorem coefficientNorm_le (d : ℕ) (hd : 0 < d) :
    ‖coefficientCLM d‖ ≤ 2 * ((d : ℝ) + 1) ^ 2 := by
  rw [coefficientCLM, norm_neg]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mobiusDifferenceCLM_norm_sq d hd]
  calc
    _ ≤ ∑ _j ∈ Finset.Icc 1 d, ((d : ℝ) + 1) ^ 2 * 4 := by
      apply Finset.sum_le_sum
      intro j hj
      have hle : (j : ℝ) ≤ d := by exact_mod_cast (Finset.mem_Icc.mp hj).2
      have hprod : (j : ℝ) * (j + 1) ≤ ((d : ℝ) + 1) ^ 2 := by
        rw [sq]
        exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      have hs := pow_le_pow_left₀ (abs_nonneg _) (dualCoeff_abs_bound d j) 2
      rw [sq_abs] at hs
      norm_num at hs
      exact mul_le_mul hprod hs (sq_nonneg _) (by positivity)
    _ = (d : ℝ) * (((d : ℝ) + 1) ^ 2 * 4) := by simp [Nat.card_Icc]
    _ ≤ ((d : ℝ) + 1) ^ 2 * (((d : ℝ) + 1) ^ 2 * 4) :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (d : ℝ)]) (by positivity)
    _ = _ := by ring

/-- A bound for the actual coefficient at conductor i+2, uniform in the legal rank. -/
theorem firstSiteGramCoefficient_le (r : ℕ) (i : Fin r) :
    |firstSiteGramCoefficients r i| ≤
      2 * (((i.val + 2 : ℕ) : ℝ) + 1) ^ 2 * ‖paretoPointHilbert 0‖ := by
  let x := (finiteSpace r).starProjection (paretoPointHilbert 0)
  have h : coefficientCLM (i.val + 2) x = firstSiteGramCoefficients r i := by
    dsimp only [x]
    rw [firstSiteGram_synthesis, coefficient_finite_sum]
  rw [← h]
  exact ((coefficientCLM (i.val + 2)).le_opNorm x).trans
    (mul_le_mul (coefficientNorm_le _ (by omega))
      ((finiteSpace r).norm_starProjection_apply_le _) (norm_nonneg _) (by positivity))

/-- The contribution of one residue to the signed first-site Gram pairing. -/
def firstSiteGramTerm (N r : ℕ) (i : Fin r) : ℝ :=
  inner ℝ (residueAtom i.val) (firstSiteMobiusError N) * firstSiteGramCoefficients r i

/-- Indices of those legal atoms whose physical conductor is at most K. -/
def firstSiteGramConductors (r K : ℕ) : Finset (Fin r) :=
  Finset.univ.filter fun i => i.val + 2 ≤ K

/-- The signed sum over all conductors strictly above K. -/
def firstSiteGramTail (N r K : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ \ firstSiteGramConductors r K, firstSiteGramTerm N r i

/-- Exact split at an arbitrary conductor, with the sign of every term retained. -/
theorem firstSiteGram_conductor_split (N r K : ℕ) (hN : 0 < N) (hr : 2 * N + 1 ≤ r) :
    firstSiteGramTail N r K + ∑ i ∈ firstSiteGramConductors r K, firstSiteGramTerm N r i =
      -‖finiteSiteResidual r‖ ^ 2 := by
  rw [firstSiteGramTail, Finset.sum_sdiff (Finset.subset_univ _),
    firstSiteMobius_signed_gram N r hN hr, neg_neg]
  rfl

private theorem conductor_card (r K : ℕ) : (firstSiteGramConductors r K).card ≤ K := by
  let S := firstSiteGramConductors r K
  have h : S.image Fin.val ⊆ Finset.range K := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    have hd : i.val + 2 ≤ K := (Finset.mem_filter.mp hi).2
    exact Finset.mem_range.mpr (by omega)
  simpa only [Finset.card_range, Finset.card_image_of_injective _ Fin.val_injective]
    using Finset.card_le_card h

/-- Uniform total absolute contribution of the entire prefix, at every rank and cutoff. -/
theorem firstSiteGram_head_abs_le (N r K : ℕ) :
    ∑ i ∈ firstSiteGramConductors r K, |firstSiteGramTerm N r i| ≤
      2 * ‖paretoPointHilbert 0‖ * ((K : ℝ) + 1) ^ 3 * firstSiteLoadBound N := by
  let S := firstSiteGramConductors r K
  let L := firstSiteLoadBound N
  let E := ‖paretoPointHilbert 0‖
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hE : 0 ≤ E := norm_nonneg _
  have hcard : (S.card : ℝ) ≤ (K : ℝ) + 1 := by
    have hc : (S.card : ℝ) ≤ K := by exact_mod_cast conductor_card r K
    linarith
  have hc (i : Fin r) (hi : i ∈ S) : |firstSiteGramTerm N r i| ≤
      L * (2 * ((K : ℝ) + 1) ^ 2 * E) := by
    have hcond : i.val + 2 ≤ K := (Finset.mem_filter.mp hi).2
    have hk : ((i.val + 2 : ℕ) : ℝ) + 1 ≤ (K : ℝ) + 1 := by exact_mod_cast (by omega :
      i.val + 2 + 1 ≤ K + 1)
    have hs := pow_le_pow_left₀ (by positivity) hk 2
    rw [firstSiteGramTerm, abs_mul]
    exact mul_le_mul (firstSiteMobius_residue_load_le N i.val)
      ((firstSiteGramCoefficient_le r i).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 2)) hE)) (abs_nonneg _) hL
  calc
    _ ≤ ∑ _i ∈ S, L * (2 * ((K : ℝ) + 1) ^ 2 * E) := Finset.sum_le_sum hc
    _ = (S.card : ℝ) * (L * (2 * ((K : ℝ) + 1) ^ 2 * E)) := by simp
    _ ≤ ((K : ℝ) + 1) * (L * (2 * ((K : ℝ) + 1) ^ 2 * E)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by dsimp only [L, E]; ring

/-- The stretched logarithmic profile in the repository's unconditional Mertens bound. -/
def firstSiteConductorProfile (N : ℕ) : ℝ :=
  logProductPower (1 / 11) (6 + Real.log (N : ℝ))

private theorem profile_nonneg (N : ℕ) (hN : 1 ≤ N) : 0 ≤ firstSiteConductorProfile N := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hl := Real.log_nonneg hn
  have hs : (1 : ℝ) ≤ 6 + Real.log (N : ℝ) := by linarith
  exact Real.rpow_nonneg (mul_nonneg (by linarith) (Real.log_nonneg hs)) _

theorem firstSiteConductorProfile_tendsto : Tendsto firstSiteConductorProfile atTop atTop :=
  (tendsto_logProductPower_atTop (1 / 11) (by norm_num)).comp
    (tendsto_atTop_add_const_left atTop 6
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

/-- The complete tail load has an unconditional stretched-exponential bound. -/
theorem firstSiteLoadBound_stretched :
    ∃ a : ℝ, 0 < a ∧ ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ N : ℕ in atTop,
      firstSiteLoadBound N ≤ D * Real.exp (-a * firstSiteConductorProfile N) := by
  obtain ⟨a, ha, C, hC, henergy⟩ := canonicalMobiusResidual_eventual_stretched_energy
  let t := min a 1
  have ht : 0 < t := lt_min ha zero_lt_one
  refine ⟨t / 2, by positivity, Real.sqrt (32 * Real.exp 6 + 4 * C), Real.sqrt_nonneg _, ?_⟩
  filter_upwards [henergy, eventually_ge_atTop (1 : ℕ)] with N hen hN
  let φ := firstSiteConductorProfile N
  let E := Real.exp (-t * φ)
  have hφ : 0 ≤ φ := profile_nonneg N hN
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one hn
  have hφ' : t * φ ≤ 6 + Real.log (N : ℝ) := calc
    _ ≤ φ := by simpa only [one_mul] using
                  mul_le_mul_of_nonneg_right (min_le_right a (1 : ℝ)) hφ
    _ ≤ _ := logProductPower_le_self (by norm_num) (by norm_num) (by linarith [Real.log_nonneg hn])
  have hsmall : 1 / ((N : ℝ) + 1) ≤ Real.exp 6 * E := calc
    _ ≤ 1 / (N : ℝ) := one_div_le_one_div_of_le hp (by linarith)
    _ = Real.exp (-Real.log (N : ℝ)) := by rw [Real.exp_neg, Real.exp_log hp, one_div]
    _ ≤ Real.exp (6 + -t * φ) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := Real.exp_add _ _
  have hunit : 1 ≤ Real.exp 6 * E * ((N : ℝ) + 1) := (div_le_iff₀ (by positivity)).mp hsmall
  have he : Real.exp (-a * φ) ≤ E := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right (min_le_left a (1 : ℝ)) hφ]
  have hterm : C * (N : ℝ) * Real.exp (-a * φ) ≤ C * ((N : ℝ) + 1) * E := by
    exact mul_le_mul (by nlinarith) he (Real.exp_pos _).le (by positivity)
  have hen' : ‖hilbertOne - canonicalMobiusHilbert N‖ ^ 2 ≤
      8 + C * (N : ℝ) * Real.exp (-a * φ) := hen
  have hh := pow_le_pow_left₀ (norm_nonneg _) (firstSiteMobiusError_norm_le N) 2
  have hsq : (firstSiteLoadBound N) ^ 2 ≤ (32 * Real.exp 6 + 4 * C) * E := by
    rw [firstSiteLoadBound, Real.sq_sqrt (by positivity)]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [hh, hen', hunit, hterm]
  have hex : (Real.exp (-(t / 2) * φ)) ^ 2 = E := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  apply (sq_le_sq₀ (show 0 ≤ firstSiteLoadBound N from Real.sqrt_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)).mp
  calc
    _ ≤ _ := hsq
    _ = (Real.sqrt (32 * Real.exp 6 + 4 * C) * Real.exp (-(t / 2) * φ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), hex]

/-- Conductor cutoff with exponent b on the unconditional Mertens profile. -/
def firstSiteConductorCutoff (b : ℝ) (N : ℕ) : ℕ :=
  ⌊Real.exp (b * firstSiteConductorProfile N)⌋₊

theorem firstSiteConductorCutoff_tendsto {b : ℝ} (hb : 0 < b) :
    Tendsto (firstSiteConductorCutoff b) atTop atTop := by
  have h : Tendsto (fun N => Real.exp (b * firstSiteConductorProfile N)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hb firstSiteConductorProfile_tendsto)
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [h.eventually_ge_atTop (k : ℝ)] with N hN
  exact Nat.le_floor hN

private theorem profile_sq_le (N : ℕ) (hN : 1 ≤ N) :
    firstSiteConductorProfile N ^ 2 ≤ 6 + Real.log (N : ℝ) := by
  let s := 6 + Real.log (N : ℝ)
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hs : 6 ≤ s := by dsimp [s]; linarith [Real.log_nonneg hNR]
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hp : firstSiteConductorProfile N ≤ s ^ (2 * (1 / 11 : ℝ)) :=
    logProductPower_upper _ (by norm_num) hs
  calc
    _ ≤ (s ^ (2 * (1 / 11 : ℝ))) ^ (2 : ℕ) :=
      pow_le_pow_left₀ (profile_nonneg N hN) hp 2
    _ = s ^ (4 / 11 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs0]
      norm_num
    _ ≤ s := Real.rpow_le_self_of_one_le hs1 (by norm_num)

/-- The cutoff grows more slowly than every positive power of the Möbius cutoff. -/
theorem firstSiteConductorCutoff_subpower (b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ => (firstSiteConductorCutoff b N : ℝ) / (N : ℝ) ^ ε)
      atTop (𝓝 0) := by
  have hl : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdec : Tendsto (fun N : ℕ => Real.exp (-(ε / 2) * Real.log (N : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_comp_nhds_zero.mpr (hl.const_mul_atTop_of_neg (by linarith))
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ hdec
  filter_upwards [hl.eventually_ge_atTop ((6 * ε ^ 2 + 4 * b ^ 2) / ε ^ 2),
    eventually_ge_atTop (1 : ℕ)] with N hbig hN
  have hp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlarge := (div_le_iff₀ (sq_pos_of_pos hε)).mp hbig
  have hlog : b * firstSiteConductorProfile N ≤ (ε / 2) * Real.log (N : ℝ) := by
    apply (mul_le_mul_iff_right₀ (show 0 < 4 * ε by positivity)).mp
    nlinarith only [sq_nonneg (ε * firstSiteConductorProfile N - 2 * b),
      mul_le_mul_of_nonneg_left (profile_sq_le N hN) (sq_nonneg ε), hlarge]
  calc
    _ ≤ Real.exp (b * firstSiteConductorProfile N) / (N : ℝ) ^ ε :=
      div_le_div_of_nonneg_right (Nat.floor_le (Real.exp_pos _).le) (by positivity)
    _ ≤ Real.exp ((ε / 2) * Real.log (N : ℝ)) / (N : ℝ) ^ ε :=
      div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hlog) (by positivity)
    _ = _ := by
      rw [Real.rpow_def_of_pos hp, ← Real.exp_sub]
      congr 1
      ring

/-- Even the sum of absolute values vanishes on the growing conductor range.
The constant and the estimate are uniform over all projection ranks. -/
theorem firstSiteGram_moving_head_estimate :
    ∃ b : ℝ, 0 < b ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ r : ℕ,
      ∑ i ∈ firstSiteGramConductors r (firstSiteConductorCutoff b N), |firstSiteGramTerm N r i| ≤
        C * Real.exp (-(3 * b) * firstSiteConductorProfile N) := by
  obtain ⟨a, ha, D, hD, hbound⟩ := firstSiteLoadBound_stretched
  let b := a / 6
  have hb : 0 < b := by dsimp [b]; positivity
  let C := 16 * ‖paretoPointHilbert 0‖ * D
  refine ⟨b, hb, C, by dsimp [C]; positivity, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop (1 : ℕ)] with N hN hNpos
  intro r
  let φ := firstSiteConductorProfile N
  let T := Real.exp (b * φ)
  have hT : 1 ≤ T := Real.one_le_exp (mul_nonneg hb.le (profile_nonneg N hNpos))
  have hK : ((firstSiteConductorCutoff b N : ℕ) : ℝ) ≤ T :=
    Nat.floor_le (Real.exp_pos _).le
  have hK' : ((firstSiteConductorCutoff b N : ℕ) : ℝ) + 1 ≤ 2 * T := by linarith
  have hK3 := pow_le_pow_left₀ (by positivity) hK' 3
  have he : T ^ 3 * Real.exp (-a * φ) = Real.exp (-(3 * b) * φ) := by
    dsimp only [T]
    rw [pow_succ, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp only [b]
    ring
  calc
    _ ≤ _ := firstSiteGram_head_abs_le N r (firstSiteConductorCutoff b N)
    _ ≤ (2 * ‖paretoPointHilbert 0‖ * (2 * T) ^ 3) * (D * Real.exp (-a * φ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hK3 (by positivity)) hN (Real.sqrt_nonneg _)
        (by dsimp only [T]; positivity)
    _ = C * (T ^ 3 * Real.exp (-a * φ)) := by dsimp only [C]; ring
    _ = _ := by rw [he]

/-- On the requested ranks, all of the limiting signed pairing is carried by
conductors above the growing cutoff. The value of the limiting defect is retained. -/
theorem firstSiteGram_moving_tail_limit :
    ∃ b : ℝ, 0 < b ∧
      (∀ r : ℕ → ℕ, Tendsto (fun N =>
        ∑ i ∈ firstSiteGramConductors (r N) (firstSiteConductorCutoff b N),
          |firstSiteGramTerm N (r N) i|) atTop (𝓝 0)) ∧
      Tendsto (fun N => firstSiteGramTail N (2 * N + 1) (firstSiteConductorCutoff b N))
        atTop (𝓝 (-‖firstSiteResidual‖ ^ 2)) := by
  obtain ⟨b, hb, C, hC, hbound⟩ := firstSiteGram_moving_head_estimate
  have hdecay : Tendsto (fun N => Real.exp (-(3 * b) * firstSiteConductorProfile N))
      atTop (𝓝 0) := Real.tendsto_exp_comp_nhds_zero.mpr
    (firstSiteConductorProfile_tendsto.const_mul_atTop_of_neg (by linarith))
  have hup : Tendsto (fun N => C * Real.exp (-(3 * b) * firstSiteConductorProfile N))
      atTop (𝓝 0) := by simpa only [mul_zero] using hdecay.const_mul C
  have hhead (r : ℕ → ℕ) : Tendsto (fun N =>
      ∑ i ∈ firstSiteGramConductors (r N) (firstSiteConductorCutoff b N),
        |firstSiteGramTerm N (r N) i|) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (hbound.mono fun N hN => hN (r N)) hup
  refine ⟨b, hb, hhead, ?_⟩
  let r : ℕ → ℕ := fun N => 2 * N + 1
  let K := firstSiteConductorCutoff b
  have hr : Tendsto r atTop atTop := tendsto_atTop.mpr fun n =>
    (eventually_ge_atTop n).mono fun k hk => (show n ≤ 2 * k + 1 by omega)
  have hs : Tendsto (fun N => ∑ i ∈ firstSiteGramConductors (r N) (K N),
      firstSiteGramTerm N (r N) i) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero, Real.norm_eq_abs]
    exact squeeze_zero (fun _ => abs_nonneg _) (fun N => Finset.abs_sum_le_sum_abs _ _) (hhead r)
  have hres := ((finiteSiteResidual_tendsto.comp hr).norm.pow 2).neg.sub hs
  rw [sub_zero] at hres
  apply hres.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hx := firstSiteGram_conductor_split N (r N) (K N) hN le_rfl
  change -‖finiteSiteResidual (r N)‖ ^ 2 -
    ∑ i ∈ firstSiteGramConductors (r N) (K N), firstSiteGramTerm N (r N) i =
      firstSiteGramTail N (r N) (K N)
  linarith only [hx]

/--
info: 'RiemannResearch.RH.Pareto.OrdinateCosine.firstSiteGram_moving_tail_limit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms firstSiteGram_moving_tail_limit

end RiemannResearch.RH.Pareto.OrdinateCosine
