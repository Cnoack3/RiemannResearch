import RiemannResearch.Analysis.DyadicJointPrimalAssembly
import RiemannResearch.Analysis.DyadicMarkedAtomSmoothing
import RiemannResearch.Analysis.DyadicRangeBinDiscrepancy
import RiemannResearch.Analysis.PrimePhaseTensorJackson
import RiemannResearch.Analysis.DyadicFejerPacket

/-!
# The actual dyadic W₁ coupling at generic scale vectors

The height bins are sent to their empirical rank intervals. Their labelled
conditional angular laws are smoothed by tensor Jackson kernels, coupled to
Haar, and attached independently to the corresponding rank heights. The
cost bound holds for all sufficiently large real U and every finite dimension.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped BigOperators ENNReal NNReal Topology
namespace RiemannResearch.Analysis.ActualDyadicJointLaws
open DyadicZeroWasserstein ActualZeroOrdinate MontgomeryLocalMass PrimeTorusHaar
  DyadicBinSmoothing DyadicAngularCoupling PrimePhasePassage

private def mesh (n : ℕ) : ℕ := (n + 1)^2
private def jacksonWidth (n : ℕ) : ℕ := mesh n / 2 + 1
private def binLeft {G : ℕ} (b : Fin G) : ℝ := (b.val : ℝ) / G
private def binRight {G : ℕ} (b : Fin G) : ℝ := ((b.val + 1 : ℕ) : ℝ) / G

private theorem edges_mem {G : ℕ} (b : Fin G) :
    binLeft b ∈ Icc (0 : ℝ) 1 ∧ binRight b ∈ Icc (0 : ℝ) 1 ∧ binLeft b ≤ binRight b := by
  have hG : (0 : ℝ) < G := by exact_mod_cast Nat.zero_lt_of_lt b.isLt
  have hr : binRight b ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) hG.le, (div_le_iff₀ hG).2 ?_⟩
    rw [one_mul]
    exact_mod_cast Nat.succ_le_of_lt b.isLt
  have hlr : binLeft b ≤ binRight b :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ b.val) hG.le
  exact ⟨⟨div_nonneg (Nat.cast_nonneg _) hG.le, hlr.trans hr.2⟩, hr, hlr⟩

private theorem log_mesh_bound {U : ℝ} (hu : 1 < U) {n : ℕ}
    (hnext : U < (256 : ℝ) ^ (n + 1)) :
    (mesh n : ℝ)⁻¹ ≤ Real.log 256 ^ 2 / Real.log U ^ 2 := by
  have hpos := Real.log_pos hu
  have hg : 0 < (mesh n : ℝ) := by unfold mesh; positivity
  have ht : Real.log U ≤ ((n : ℝ)+1) * Real.log 256 := by
    simpa [Real.log_pow] using Real.log_le_log (zero_lt_one.trans hu) hnext.le
  rw [← one_div]
  apply (div_le_div_iff₀ hg (sq_pos_of_pos hpos)).2
  rw [one_mul]
  apply (pow_le_pow_left₀ hpos.le ht 2).trans_eq
  simp [mesh, mul_pow, mul_comm]

private theorem width_moment_budget (d n : ℕ) :
    (d : ℝ) / jacksonWidth n ≤ 2 * d * (mesh n : ℝ)⁻¹ := by
  have hg : 0 < (mesh n : ℝ) := by unfold mesh; positivity
  have hw : 0 < (jacksonWidth n : ℝ) := by unfold jacksonWidth; positivity
  have hn : mesh n ≤ 2 * jacksonWidth n := by unfold jacksonWidth; omega
  have h : (mesh n : ℝ) ≤ 2 * jacksonWidth n := by exact_mod_cast hn
  rw [← div_eq_mul_inv]
  apply (div_le_div_iff₀ hw hg).2
  calc
    (d : ℝ) * mesh n ≤ d * (2 * jacksonWidth n) :=
      mul_le_mul_of_nonneg_left h (Nat.cast_nonneg d)
    _ = _ := by ring

private theorem width_frequencies (n : ℕ) :
    2 * ((jacksonWidth n - 1 : ℕ) : ℤ) ≤ ((n+1 : ℕ) : ℤ)^2 := by
  have h : 2 * (jacksonWidth n - 1) ≤ (n+1)^2 := by
    unfold jacksonWidth mesh
    omega
  exact_mod_cast h

private theorem log_sq_le_four (U : ℝ) (hu : 1 < U) : Real.log U ^ 2 ≤ 4 * U := by
  have hu' := zero_lt_one.trans hu
  have hs := Real.sqrt_pos.2 hu'
  have hsq := Real.sq_sqrt hu'.le
  have hlog : Real.log U = 2 * Real.log (Real.sqrt U) := by
    calc
      _ = Real.log ((Real.sqrt U)^2) := by rw [hsq]
      _ = _ := by rw [Real.log_pow]; norm_num
  have h : Real.log U ≤ 2 * Real.sqrt U := by
    rw [hlog]
    linarith [Real.log_le_sub_one_of_pos hs]
  calc
    _ ≤ (2 * Real.sqrt U)^2 := pow_le_pow_left₀ (Real.log_pos hu).le h 2
    _ = _ := by rw [mul_pow,hsq]; norm_num

private def complexExtension {P : Finset ℕ} (K : C(Torus P, ℝ)) : C(Torus P, ℂ) :=
  ⟨fun x => (K x : ℂ), Complex.continuous_ofReal.comp K.continuous⟩

private def conditionalError (P : Finset ℕ) (a : P → ℝ) (U : ℝ) {G : ℕ} (b : Fin G)
    (K : C(Torus P, ℝ)) : ℝ := ∫ y : Torus P, ‖conditionalDensity U (binLeft b) (binRight b) a
      (complexExtension K) y - 1‖ ∂haar P

private theorem conditional_mixture_error (P : Finset ℕ) (a : P → ℝ) (U : ℝ)
    {G : ℕ} (b : Fin G) (K : C(Torus P, ℝ)) :
    (∫ y : Torus P, |1 - mixtureDensity (actualBinOccurrences U b)
      (fun _ => ((actualBinOccurrences U b).card : ℝ≥0)⁻¹) (actualObservedPoint P a U)
      (fun x : Space P => x.2.2) K y| ∂haar P) =
      conditionalError P a U b K := by
  apply integral_congr_ae
  filter_upwards with y
  let s := actualBinOccurrences U b
  let mix := mixtureDensity s (fun _ => (s.card : ℝ≥0)⁻¹) (actualObservedPoint P a U)
    (fun x : Space P => x.2.2) K y
  have hmix : (mix : ℂ) = conditionalDensity U (binLeft b) (binRight b) a
      (complexExtension K) y := by
    dsimp only [mix]
    rw [equal_weight_mixture, conditionalDensity]
    simp only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
    rfl
  change |1 - mix| = _
  rw [abs_sub_comm, ← hmix, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]

private theorem probability_from_second (P : Finset ℕ) (π : Measure (Space P × Torus P))
    (h : π.map Prod.snd = haar P) : IsProbabilityMeasure π := by
  constructor
  have h' := congrArg (fun m : Measure (Torus P) => m univ) h
  simpa [Measure.map_apply measurable_snd MeasurableSet.univ] using h'

/-- Conditional plans retain all multiplicity labels before projecting their
original marks. A zero-mass bin contributes neither to the law nor to its cost. -/
private theorem actual_conditional_plan (P : Finset ℕ) (a : P → ℝ) {U : ℝ}
    (hu : 0 < U) (hn : 0 < Ncount U (2 * U)) {G : ℕ} (b : Fin G)
    (K : C(Torus P, ℝ)) (hpos : ∀ x, 0 ≤ K x) (hmass : ∫ x, K x ∂haar P = 1)
    (M : ℝ) (hM : (∫ x, K x * ∑ j, ‖x j‖ ∂haar P) ≤ M) :
    ∃ σ : Measure (Space P × Torus P), IsProbabilityMeasure σ ∧
      actualRankHeight U b univ • σ.map Prod.fst = (scaleLaw P a U).restrict (actualSourceBin P b) ∧
      σ.map Prod.snd = haar P ∧
      (actualRankHeight U b univ).toReal * (∫ z, observedAngularCost P z ∂σ) ≤
        (actualRankHeight U b univ).toReal *
          (M + (Fintype.card P / 4 : ℝ) * conditionalError P a U b K) := by
  classical
  let s := actualBinOccurrences U b
  by_cases hs : s.card = 0
  · have he : actualBinOccurrences U b = ∅ := Finset.card_eq_zero.mp hs
    let f : Torus P → Space P × Torus P := fun t => ((0, 0, 0), t)
    let σ := (haar P).map f
    have hm : Measurable f := measurable_const.prodMk measurable_id
    have hσ : σ.map Prod.snd = haar P := by
      rw [show σ = (haar P).map f from rfl, Measure.map_map measurable_snd hm]
      exact Measure.map_id
    have hzero : actualRankHeight U b univ = 0 := by
      simp [actualRankHeight_atoms_weight hu hn b, he]
    refine ⟨σ, probability_from_second P σ hσ, ?_, hσ, ?_⟩
    · simp [hzero,actualSourceBin_restrict_atoms,he]
    · simp [hzero]
  · let w := fun _ : Occ U => (s.card : ℝ≥0)⁻¹
    let mark := actualObservedPoint P a U
    let angle := fun x : Space P => x.2.2
    have hm : Measurable angle := measurable_snd.comp measurable_snd
    obtain ⟨σ,hfirst,hsecond,hcost⟩ := finite_atoms_to_haar s w mark angle hm
      (equal_weights_sum s (Nat.pos_of_ne_zero hs)) K
      hpos hmass
    refine ⟨σ, probability_from_second P σ hsecond, ?_, hsecond, ?_⟩
    · rw [hfirst]
      exact actualBin_equal_atomWeights_firstMarginal P a hu hn b hs
    · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      change (∫ z, angularCost (angle z.1,z.2) ∂σ) ≤ _
      calc
        _ ≤ _ := hcost
        _ ≤ _ := by
          rw [show (∫ y : Torus P, |1 - mixtureDensity s w mark angle
            K y| ∂haar P) = conditionalError P a U b K from
              conditional_mixture_error P a U b K]
          exact add_le_add hM le_rfl

private theorem rank_weights_sum {U : ℝ} (hu : 0 < U) (hn : 0 < Ncount U (2 * U))
    {G : ℕ} (hG : 0 < G) : (∑ b : Fin G, (actualRankHeight U b univ).toReal) = 1 := by
  have h := congrArg (fun m : Measure ℝ => m univ) (actualRankHeight_sum hu.le hn hG)
  change (Measure.sum (fun b : Fin G => actualRankHeight U b)) univ = unif univ at h
  rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype] at h
  have ht := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_sum (fun b _ => measure_ne_top (actualRankHeight U b) univ)] at ht
  simpa [unif, Real.volume_Ioc] using ht

private theorem weighted_conditional_sum (P : Finset ℕ) (a : P → ℝ) {U : ℝ}
    (hu : 0 < U) (hn : 0 < Ncount U (2 * U)) (G : ℕ) (K : C(Torus P, ℝ)) :
    (∑ b : Fin G, (actualRankHeight U b univ).toReal * conditionalError P a U b K) =
    ∑ b : Fin G, ∫ y : Torus P, ‖binDensity U (binLeft b) (binRight b) a
      (complexExtension K) y -
        (binWeight U (binLeft b) (binRight b) : ℂ)‖ ∂haar P := by
  apply Finset.sum_congr rfl
  intro b _
  have hw : (actualRankHeight U b univ).toReal = binWeight U (binLeft b) (binRight b) := by
    simpa only [binLeft,binRight,Nat.cast_add,Nat.cast_one] using actualRankHeight_toReal hu hn b
  rw [hw]
  exact weighted_conditional_l1 U (binLeft b) (binRight b) a (complexExtension K)

private theorem eventually_window_nonempty : ∀ᶠ U : ℝ in atTop, 0 < Ncount U (2 * U) := by
  obtain ⟨c,_,hc,_,hMass⟩ := dyadic_mass_bounds
  filter_upwards [hMass,eventually_gt_atTop (1 : ℝ)] with U hm hu
  have hU := zero_lt_one.trans hu
  have hlog := Real.log_pos hu
  have hM : 0 < mass U := lt_of_lt_of_le (by positivity) hm.1
  unfold mass at hM
  exact_mod_cast hM

private theorem range_card (d : ℕ) : (Fintype.card ↥(Finset.range d) : ℝ) = d := by simp

private def angularBudget (d : ℕ) : ℝ := (1 + 3 * d) * Real.log 256 ^ 2

private theorem ae_rank_angular_budget (d : ℕ) :
    ∀ᵐ a : (↥(Finset.range d) → ℝ) ∂volume, ∀ᶠ U : ℝ in atTop,
      ∃ (G : ℕ) (_ : 0 < G) (σ : Fin G → Measure (Space (Finset.range d) × Torus (Finset.range d))),
        (∀ b, IsProbabilityMeasure (σ b)) ∧ (G : ℝ)⁻¹ ≤ angularBudget d / (Real.log U)^2 ∧
        (∀ b, actualRankHeight U b univ • (σ b).map Prod.fst =
          (scaleLaw _ a U).restrict (actualSourceBin _ b)) ∧
        (∀ b, (σ b).map Prod.snd = haar (Finset.range d)) ∧
        (∑ b, (actualRankHeight U b univ).toReal * ∫ w, observedAngularCost _ w ∂σ b) ≤
          angularBudget d / (Real.log U)^2 := by
  classical
  filter_upwards [ae_range_summed_deviation_le d] with a ha
  filter_upwards [ha,eventually_window_nonempty,eventually_gt_atTop (1 : ℝ)] with U h hn hu
  let P := Finset.range d
  have hU := zero_lt_one.trans hu
  obtain ⟨n,_,hnext,hraw⟩ := h
  let G := mesh n
  let H := jacksonWidth n
  have hG : 0 < G := by dsimp [G,mesh]; positivity
  have hH : 0 < H := by dsimp [H,jacksonWidth]; positivity
  let K := TensorJackson.kernel P H
  let s := TensorJackson.nonzeroModes P H
  have hs : ∀ k ∈ s, (fun j : Fin d => k (rangeIndex d j)) ∈ cubeModes d n := by
    intro k hk
    obtain ⟨hne,hbd⟩ := (TensorJackson.mem_nonzeroModes H k).1 hk
    refine (mem_cubeModes _).2 ⟨?_, fun j => (hbd (rangeIndex d j)).trans (width_frequencies n)⟩
    intro hz
    apply hne
    funext i
    have h := congrFun hz ((rangeIndex d).symm i)
    simpa using h
  have hfull : complexExtension K = packet s (TensorJackson.coefficient H) :=
    TensorJackson.complexKernel_eq_packet P hH
  let L := Real.log 256 ^ 2 / Real.log U ^ 2
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hsum : (∑ b : Fin G, (actualRankHeight U b univ).toReal *
      conditionalError P a U b K) ≤ L := by
    rw [weighted_conditional_sum P a hU hn G K, hfull]
    exact hraw (binLeft (G:=G)) binRight (fun b => (edges_mem b).1)
      (fun b => (edges_mem b).2.1) (fun b => (edges_mem b).2.2) s hs
      (TensorJackson.coefficient H) (fun k _ => TensorJackson.coefficient_norm_le_one hH k)
  choose σ hprob hsrc htgt hcost using
    (fun b : Fin G => actual_conditional_plan P a hU hn b K
      (TensorJackson.kernel_nonneg hH) (TensorJackson.kernel_mass P hH) _
      (TensorJackson.kernel_geodesicCost_le P hH))
  have hgrid : (G : ℝ)⁻¹ ≤ L := log_mesh_bound hu hnext
  have hbound : angularBudget d / (Real.log U)^2 = (1+3*(d:ℝ))*L := by
    dsimp [angularBudget,L]
    ring
  refine ⟨G,hG,σ,hprob,?_,hsrc,htgt,?_⟩
  · rw [hbound]
    exact hgrid.trans (by nlinarith [mul_nonneg (Nat.cast_nonneg d) hL])
  · let w := fun b : Fin G => (actualRankHeight U b univ).toReal
    let E := fun b : Fin G => conditionalError P a U b K
    have hweights : (∑ b, w b) = 1 := rank_weights_sum hU hn hG
    have hcard : (Fintype.card P : ℝ) = d := range_card d
    have hmom : (d : ℝ) / H ≤ 2 * d * L := (width_moment_budget d n).trans
      (mul_le_mul_of_nonneg_left hgrid (by positivity))
    calc
      _ ≤ ∑ b, w b * ((d:ℝ)/H + (d/4 : ℝ)*E b) :=
        Finset.sum_le_sum (fun b _ => by simpa only [hcard] using hcost b)
      _ = (d:ℝ)/H + (d/4 : ℝ) * ∑ b, w b * E b := by
        simp only [mul_add, Finset.sum_add_distrib]
        rw [← Finset.sum_mul, hweights, one_mul, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro b _
        ring
      _ ≤ _ := by
        rw [hbound]
        have he := mul_le_mul_of_nonneg_left hsum (show 0 ≤ (d/4 : ℝ) by positivity)
        change (d/4 : ℝ) * (∑ b, w b * E b) ≤ (d/4 : ℝ)*L at he
        nlinarith [mul_nonneg (Nat.cast_nonneg d) hL]


/-- Integrated absolute deviation of the mass-weighted smoothed bin laws.
The unnormalized densities include empty bins with zero contribution. -/
def fejerBinL1 (d n : ℕ) (a : ↥(Finset.range d) → ℝ) (U : ℝ) : ℝ :=
  let P := Finset.range d
  let K := DyadicFejerPacket.complexDensity P (mesh n - 1)
  ∑ b : Fin (mesh n), ∫ x : Torus P, ‖binDensity U (binLeft b) (binRight b) a K x -
    (binWeight U (binLeft b) (binRight b) : ℂ)‖ ∂haar P

/-- The common-density correction costs at most the torus diameter times
half this L¹ budget. The exponentially small term uses the full lower bound
on the number of occurrence labels, including its extra logarithm. -/
theorem ae_fejer_block_l1 (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ a : (↥(Finset.range d) → ℝ) ∂volume, ∀ᶠ n : ℕ in atTop,
      ∀ U : ℝ, (256:ℝ)^n ≤ U → U ≤ (256:ℝ)^(n+1) →
      fejerBinL1 d n a U ≤ min (1/((n:ℝ)+1)^2)
        (C*((n:ℝ)+1)^(2*d+1)/(2:ℝ)^n) := by
  classical
  obtain ⟨c₀,_,hc₀,_,hmass⟩ := dyadic_mass_bounds
  have hlog : 0 < Real.log 256 := Real.log_pos (by norm_num)
  let C := 8*(3:ℝ)^d/(c₀*Real.log 256)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  obtain ⟨t,ht⟩ := eventually_atTop.1 hmass
  have hlarge := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<256)).eventually_ge_atTop t
  filter_upwards [ae_range_scales_of_fin d (ae_normalized_bin_modes d),
    ae_range_scales_of_fin d (ae_binned_absolute_modes d)] with a hnrm habs
  filter_upwards [hnrm,habs,hlarge,eventually_ge_atTop 1] with n hnorm hraw hlarge hn
  intro U hbegin hend
  let P := Finset.range d
  let G := mesh n
  let D := G-1
  have hU : 0 < U := (show 0 < (256:ℝ)^n by positivity).trans_le hbegin
  obtain ⟨s,c,hpacket,hs,hc⟩ := DyadicFejerPacket.packet_representation P D
  have hcub : ∀ k ∈ s, (fun j : Fin d => k (rangeIndex d j)) ∈ cubeModes d n := by
    intro k hk
    obtain ⟨hne,hbd⟩ := hs k hk
    apply (mem_cubeModes _).2
    constructor
    · intro hz
      apply hne
      funext i
      simpa using congrFun hz ((rangeIndex d).symm i)
    · intro j
      apply (hbd (rangeIndex d j)).trans
      have h : D ≤ (n+1)^2 := Nat.sub_le _ _
      exact_mod_cast h
  let left := fun b : Fin G => U*(1+binLeft b)
  let right := fun b : Fin G => U*(1+binRight b)
  have hendpoint (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) : U*(1+v) ∈ Icc U (2*U) :=
    ⟨by nlinarith [mul_nonneg hU.le hv.1],by nlinarith [mul_nonneg hU.le (sub_nonneg.mpr hv.2)]⟩
  have hl (b : Fin G) : left b ∈ Icc U (2*U) := hendpoint _ (edges_mem b).1
  have hr (b : Fin G) : right b ∈ Icc U (2*U) := hendpoint _ (edges_mem b).2.1
  change (∑ b : Fin G, ∫ x : Torus P, ‖binDensity U (binLeft b) (binRight b) a
    (DyadicFejerPacket.complexDensity P D) x - (binWeight U (binLeft b) (binRight b) : ℂ)‖
    ∂haar P) ≤ _
  rw [hpacket]
  apply (equiv_summed_deviation_le_grid (rangeIndex d) hU binLeft binRight
    (fun b => (edges_mem b).1) (fun b => (edges_mem b).2.1)
    (fun b => (edges_mem b).2.2) a s hcub c hc).trans
  apply le_min
  · exact hnorm U hbegin hend left right hl hr
  have hwide : Icc U (2*U) ⊆ Icc (0:ℝ) (512*(256:ℝ)^n) := by
    intro x hx
    rw [pow_succ] at hend
    exact ⟨hU.le.trans hx.1,by linarith [hx.2]⟩
  have hab := hraw G left right (fun b => hwide (hl b)) (fun b => hwide (hr b))
  let x := (n:ℝ)+1
  have hx : 0 < x := by dsimp [x]; positivity
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hlogU : x*Real.log 256/2 ≤ Real.log U := by
    have h := Real.log_le_log (by positivity) hbegin
    rw [Real.log_pow] at h
    dsimp [x]
    nlinarith [mul_nonneg (sub_nonneg.mpr hn') hlog.le]
  have hlo : c₀*(x*Real.log 256/2)*(256:ℝ)^n ≤ mass U := by
    apply le_trans _ (ht U (hlarge.trans hbegin)).1
    rw [mul_right_comm]
    gcongr
  have hM : 0 < mass U := lt_of_lt_of_le (by positivity) hlo
  apply (div_le_div_iff₀ hM (by positivity : (0:ℝ)<2^n)).2
  apply (mul_le_mul_of_nonneg_right hab (by positivity : (0:ℝ) ≤ 2^n)).trans
  have hg : (G:ℝ) = x^2 := by simp [G,mesh,x]
  rw [hg]
  calc
    _ ≤ (x^2 * ((3^d*x^(2*d))*(4*(128:ℝ)^n))) * 2^n := by
      gcongr
      exact frequencyGrid_card_bound d n
    _ = (C*x^(2*d+1))*(c₀*(x*Real.log 256/2)*(256:ℝ)^n) := by
      have he : (128:ℝ)^n * 2^n = 256^n := by rw [← mul_pow]; norm_num
      rw [← he, pow_succ x (2*d)]
      dsimp [C]
      field_simp [hc₀.ne',hlog.ne']
      <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by dsimp [C]; positivity)

private theorem mesh_le_block (n : ℕ) : (mesh n : ℝ) ≤ (256:ℝ)^n := by
  induction n with
  | zero => norm_num [mesh]
  | succ n ih =>
    have h : (mesh (n+1) : ℝ) ≤ 4 * (mesh n : ℝ) := by
      unfold mesh
      push_cast
      nlinarith [Nat.cast_nonneg (α:=ℝ) n]
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 4),
      (show 0 ≤ (256:ℝ)^n by positivity)]

/-- A primal plan constructed with ordinary Fejér width and bin count both
`(n+1)^2`. The same generic vector works for every real endpoint in every
sufficiently large block, including the endpoints shared by two blocks. -/
theorem ae_fejer_block_primal_excess (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ a : (↥(Finset.range d) → ℝ) ∂volume, ∀ᶠ n : ℕ in atTop,
      ∀ U : ℝ, (256:ℝ)^n ≤ U → U ≤ (256:ℝ)^(n+1) →
      ∃ π : Measure (Space (Finset.range d) × Space (Finset.range d)),
        π.map Prod.fst = scaleLaw _ a U ∧ π.map Prod.snd = nu _ ∧
        (∫ z, cost (Finset.range d) z.1 z.2 ∂π) =
          horizontalMean U + (heightMean U - 1/2) +
            ∫ z, upwardAngular (Finset.range d) z.1 z.2 ∂π ∧
        (∫ z, upwardAngular (Finset.range d) z.1 z.2 ∂π) ≤
          (C + 3 * d * Real.log ((n:ℝ)+1)) / ((n:ℝ)+1)^2 := by
  classical
  obtain ⟨A,hA,hplans⟩ := eventually_actualBinPlan_excess
  let C := 2*(1+A) + (d:ℝ)/4 + (3*(d:ℝ)/2)*Real.log 2
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  obtain ⟨t, ht⟩ := eventually_atTop.1 (hplans.and eventually_window_nonempty)
  have hlarge := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 256)).eventually_ge_atTop t
  obtain ⟨_,_,hl1⟩ := ae_fejer_block_l1 d
  filter_upwards [hl1] with a ha
  filter_upwards [ha,hlarge] with n hraw hlarge
  intro U hbegin hend
  let P := Finset.range d
  let G := mesh n
  let D := G - 1
  have hG : 0 < G := by dsimp [G,mesh]; positivity
  have hgr : (0:ℝ) < G := by exact_mod_cast hG
  have hDG : D+1 = G := Nat.sub_add_cancel hG
  have hU : 0 < U := (show 0 < (256:ℝ)^n by positivity).trans_le hbegin
  obtain ⟨hp, hn⟩ := ht U (hlarge.trans hbegin)
  let K := DyadicFejerPacket.density P D
  let w := fun b : Fin G => (actualRankHeight U b univ).toReal
  let E := fun b : Fin G => conditionalError P a U b K
  have hsum : (∑ b, w b * E b) ≤ 1 / (G : ℝ) := by
    change (∑ b : Fin G, (actualRankHeight U b univ).toReal * conditionalError P a U b K) ≤ _
    rw [weighted_conditional_sum P a hU hn G K]
    change fejerBinL1 d n a U ≤ 1/(G:ℝ)
    rw [show (G:ℝ) = ((n:ℝ)+1)^2 by simp [G,mesh]]
    exact (hraw U hbegin hend).trans (min_le_left _ _)
  let M : ℝ := d * (6 * Real.log (1 + (G:ℝ)/2) / G / 4)
  have hmoment : (∫ x, K x * ∑ j, ‖x j‖ ∂haar P) ≤ M := by
    simpa only [M,hDG,range_card,P] using DyadicFejerPacket.geodesic_moment P D
  choose σ hprob hsrc htgt hcost using fun b : Fin G =>
    actual_conditional_plan P a hU hn b K (DyadicFejerPacket.density_nonneg P D)
      (DyadicFejerPacket.density_mass P D) M hmoment
  let _ := hprob
  obtain ⟨hf,hsnd,hex⟩ := hp P a hG σ hsrc htgt
  refine ⟨actualBinPlan P U σ,hf,hsnd,coupling_cost_exact P a hn _ hf hsnd,?_⟩
  have hweights : ∑ b, w b = 1 := rank_weights_sum hU hn hG
  have hangle : (∑ b, w b * ∫ z, observedAngularCost P z ∂σ b) ≤ M + (d:ℝ)/4/G := by
    calc
      _ ≤ ∑ b, w b * (M + (d:ℝ)/4 * E b) := Finset.sum_le_sum fun b _ =>
        by simpa only [P,range_card] using hcost b
      _ = M + (d:ℝ)/4 * ∑ b, w b * E b := by
        simp only [mul_add, Finset.sum_add_distrib]
        rw [← Finset.sum_mul,hweights,one_mul,Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro b _
        ring
      _ ≤ _ := by simpa [div_eq_mul_inv] using
          add_le_add (le_refl M) (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (d:ℝ)/4))
  have hGU := (mesh_le_block n).trans hbegin
  have hAU : A/U ≤ A/(G:ℝ) := div_le_div_of_nonneg_left hA hgr hGU
  have hg1 : (1:ℝ) ≤ G := by exact_mod_cast hG
  have hgEq : (G:ℝ) = ((n:ℝ)+1)^2 := by simp [G,mesh]
  have hlog : Real.log (1+(G:ℝ)/2) ≤ Real.log 2 + 2*Real.log ((n:ℝ)+1) := by
    calc
      _ ≤ Real.log (2 * (G:ℝ)) := Real.log_le_log (by positivity) (by linarith)
      _ = _ := by rw [Real.log_mul (by norm_num) hgr.ne',hgEq,Real.log_pow]; norm_num
  apply hex.trans
  calc
    _ ≤ 2*((G:ℝ)⁻¹ + A/G) + (M + (d:ℝ)/4/G) :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hAU) (by norm_num)) hangle
    _ = (2*(1+A) + (3*(d:ℝ)/2)*Real.log (1+(G:ℝ)/2) + d/4) / G := by
      dsimp [M]; ring
    _ ≤ _ := by
      rw [← hgEq]
      apply div_le_div_of_nonneg_right _ hgr.le
      dsimp [C]
      linarith [mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 3*(d:ℝ)/2)]

/-- The ordinary Fejér plans satisfy the original primal small-coupling
criterion along all real heights. -/
theorem fejer_small_couplings (d : ℕ) :
    ∀ᵐ a : (↥(Finset.range d) → ℝ) ∂volume, ∀ ε : ℝ, 0 < ε → ∀ᶠ U : ℝ in atTop,
      ∃ π : Measure (Space (Finset.range d) × Space (Finset.range d)),
        π.map Prod.fst = scaleLaw _ a U ∧ π.map Prod.snd = nu _ ∧
        Real.log U * (∫ z, upwardAngular (Finset.range d) z.1 z.2 ∂π) < ε := by
  obtain ⟨C,hC,h⟩ := ae_fejer_block_primal_excess d
  have hx : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_atTop (r:=1) (by norm_num)).tendsto_div_nhds_zero
  have hlim : Tendsto (fun n : ℕ => Real.log 256 *
      (C*((n:ℝ)+1)⁻¹ + 3*d*(Real.log ((n:ℝ)+1)/((n:ℝ)+1)))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (((tendsto_inv_atTop_zero.comp hx).const_mul C).add
      ((hl.comp hx).const_mul (3*(d:ℝ)))).const_mul (Real.log 256)
  filter_upwards [h] with a ha
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (ha.and (hlim.eventually_lt_const hε))
  filter_upwards [eventually_ge_atTop ((256:ℝ)^n₀),eventually_gt_atTop (1:ℝ)] with U hU hu
  obtain ⟨n,hlo,hhi⟩ := exists_nat_pow_near hu.le (by norm_num : (1:ℝ)<256)
  have hn : n₀ ≤ n := by
    by_contra! hlt
    have hpow : (256:ℝ)^(n+1) ≤ (256:ℝ)^n₀ := pow_le_pow_right₀ (by norm_num) hlt
    linarith
  obtain ⟨hb,he⟩ := hn₀ n hn
  obtain ⟨π,hf,hs,_,hex⟩ := hb U hlo hhi.le
  refine ⟨π,hf,hs,lt_of_le_of_lt ?_ he⟩
  have ht : Real.log U ≤ ((n:ℝ)+1)*Real.log 256 := by
    simpa [Real.log_pow] using Real.log_le_log (zero_lt_one.trans hu) hhi.le
  have hn1 : (1:ℝ) ≤ (n:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hnon : 0 ≤ (C+3*d*Real.log ((n:ℝ)+1))/((n:ℝ)+1)^2 :=
    div_nonneg (add_nonneg hC (mul_nonneg (by positivity) (Real.log_nonneg hn1))) (sq_nonneg _)
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hex (Real.log_pos hu).le
    _ ≤ _ := mul_le_mul_of_nonneg_right ht hnon
    _ = _ := by field_simp [show (n:ℝ)+1 ≠ 0 by positivity] <;> ring

/-- The concrete height-bin and marked-atom angular plans exist at generic
scales with a scale-uniform inverse-log-square cost bound. -/
theorem actualBinAngularPlans (d : ℕ) : HasActualBinAngularPlans d := by
  filter_upwards [ae_rank_angular_budget d] with a ha
  exact ⟨angularBudget d, by unfold angularBudget; positivity, ha⟩

/-- The actual dyadic metric joint law holds in every finite generic scale
dimension, with multiplicity and along all sufficiently large real windows. -/
theorem actual_metricJointLaw (d : ℕ) : MetricJointLaw d :=
  metricJointLaw_of_small_couplings d (fejer_small_couplings d)

/-- One genuine primal plan in each window simultaneously realizes both
marginals, the exact marginal cost decomposition, and a scale-uniform
inverse-log-square bound on its nonnegative excess. -/
theorem ae_actual_primal_excess_bound (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ a : (↥(Finset.range d) → ℝ) ∂volume, ∀ᶠ U : ℝ in atTop,
      ∃ π : Measure (Space (Finset.range d) × Space (Finset.range d)),
        π.map Prod.fst = scaleLaw (Finset.range d) a U ∧ π.map Prod.snd = nu (Finset.range d) ∧
        (∫ z, cost (Finset.range d) z.1 z.2 ∂π) = horizontalMean U + (heightMean U-1/2) +
          (∫ z, upwardAngular (Finset.range d) z.1 z.2 ∂π) ∧
        (∫ z, upwardAngular (Finset.range d) z.1 z.2 ∂π) ≤ C / (Real.log U)^2 := by
  obtain ⟨A,hA,hplan⟩ := eventually_actualBinPlan_excess
  let B := angularBudget d
  have hB : 0 ≤ B := by dsimp [B,angularBudget]; positivity
  refine ⟨3*B+8*A,by positivity,?_⟩
  filter_upwards [ae_rank_angular_budget d] with a ha
  filter_upwards [ha,hplan,eventually_window_nonempty,eventually_gt_atTop (1:ℝ)] with U hU hp hn hu
  obtain ⟨G,hG,σ,hprob,hmesh,hsrc,htgt,hcost⟩ := hU
  let _ := hprob
  let P := Finset.range d
  obtain ⟨hfst,hsnd,hex⟩ := hp P a hG σ hsrc htgt
  let π := actualBinPlan P U σ
  refine ⟨π,hfst,hsnd,coupling_cost_exact P a hn π hfst hsnd,?_⟩
  have hlog := Real.log_pos hu
  have hA' : A/U ≤ (4*A)/(Real.log U)^2 := by
    apply (div_le_div_iff₀ (zero_lt_one.trans hu) (sq_pos_of_pos hlog)).2
    have hv := mul_le_mul_of_nonneg_left (log_sq_le_four U hu) hA
    nlinarith
  calc
    _ ≤ _ := hex
    _ ≤ 2*(B/(Real.log U)^2 + (4*A)/(Real.log U)^2) + B/(Real.log U)^2 := by
      gcongr
    _ = _ := by ring

/-- Quantitative upper and lower bounds for W₁ itself after subtracting the
exact horizontal and normalized height means. The constant is independent
of the generic scale vector and of the real height. -/
theorem ae_actual_wasserstein_excess_bound (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ a : (↥(Finset.range d) → ℝ) ∂volume, ∀ᶠ U : ℝ in atTop,
      let P := Finset.range d
      let v := transportOne P (scaleLaw P a U) (nu P) - (horizontalMean U + (heightMean U-1/2))
      0 ≤ v ∧ v ≤ C / (Real.log U)^2 := by
  obtain ⟨C,hC,h⟩ := ae_actual_primal_excess_bound d
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with a ha
  filter_upwards [ha,eventually_window_nonempty] with U hplan hn
  obtain ⟨π,h₁,h₂,_,hbudget⟩ := hplan
  let P := Finset.range d
  let m := ∫ z, upwardAngular P z.1 z.2 ∂π
  have hm : m ∈ excessCosts P a U := ⟨π,h₁,h₂,rfl⟩
  have hnon : ∀ r ∈ excessCosts P a U, 0 ≤ r := by
    rintro _ ⟨q,_,_,rfl⟩
    apply integral_nonneg
    intro z
    unfold upwardAngular
    positivity
  change 0 ≤ transportOne P (scaleLaw P a U) (nu P) - _ ∧ _ ≤ _
  rw [transport_exact P a hn,add_sub_cancel_left]
  exact ⟨le_csInf ⟨m,hm⟩ hnon, (csInf_le ⟨0,hnon⟩ hm).trans hbudget⟩

end RiemannResearch.Analysis.ActualDyadicJointLaws
