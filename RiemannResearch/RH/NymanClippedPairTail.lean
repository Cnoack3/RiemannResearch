import RiemannResearch.Analysis.SawtoothPairTail
import RiemannResearch.RH.NymanPeriodReflection
import RiemannResearch.RH.NymanPrimeMoments
import RiemannResearch.RH.NymanPrimeFloorKernel
import Mathlib.Data.Complex.BigOperators

/-! Reciprocal tail estimates for Nyman trials with prescribed moments. -/

noncomputable section
open Set MeasureTheory
open RiemannResearch.Analysis.PeriodicWeightedTailIntegral RiemannResearch.Analysis.SawtoothPairTail
open RiemannResearch.RH.Pareto.PrimePowerSchur
namespace RiemannResearch.RH.Burnol.ContinuousNyman.PairTail

/-! ## The exact slice, the Hilbert norm and the finite quadratic form -/

variable {ι : Type*} (S : Finset ι) (a : ι → ℝ) (c : ι → ℂ)

def coeff (i j : ι) := (c i * star (c j)).re

def energy := ‖unitVector - ∑ i ∈ S, c i • generator (a i)‖^2

def headLoss (T : ℝ) : ℝ := ∫ u in (1:ℝ)..T, reciprocalTrialLoss S a c u / u^2

def pairIntegral (a b T : ℝ) : ℝ := ∫ u in Ioi T, row a u * row b u / u^2

def meanForm (K : ι → ι → ℝ) :=
  ∑ i ∈ S, ∑ j ∈ S, coeff c i j * (K i j / 12)

theorem residual_rows (hs : ∑ i ∈ S, c i = 2)
    (ht : ∑ i ∈ S, c i * (a i : ℂ) = 0) (u : ℝ) :
    reciprocalResidual S a c u = -(∑ i ∈ S, c i * (row (a i) u : ℂ)) := by
  have he (i : ι) : ((a i * ⌊u⌋ - ⌊a i*u⌋ : ℝ) : ℂ) =
      ((row (a i) u : ℂ) + 1/2) - (a i : ℂ) * ((Int.fract u : ℝ) : ℂ) := by
    unfold row Int.fract
    push_cast
    ring
  simp only [reciprocalResidual, he, mul_sub, mul_add, ← mul_assoc, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.sum_mul, ht, hs]
  ring

theorem residual_floors (ht : ∑ i ∈ S, c i * (a i : ℂ) = 0) (u : ℝ) :
    reciprocalResidual S a c u = 1 + ∑ i ∈ S, c i * (⌊a i*u⌋ : ℂ) := by
  simp only [reciprocalResidual, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_intCast,
    mul_sub, ← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul, ht, zero_mul, zero_sub,
    sub_neg_eq_add]

theorem loss_rows (hs : ∑ i ∈ S, c i = 2)
    (ht : ∑ i ∈ S, c i * (a i : ℂ) = 0) (u : ℝ) :
    reciprocalTrialLoss S a c u =
      ∑ i ∈ S, ∑ j ∈ S, coeff c i j * (row (a i) u * row (a j) u) := by
  have sqre (z : ℂ) : ‖z‖^2 = (z * star z).re := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  change ‖reciprocalResidual S a c u‖^2 = _
  rw [residual_rows S a c hs ht, norm_neg, sqre, star_sum, Finset.sum_mul_sum]
  simp only [Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  simp [coeff, Complex.star_def, Complex.mul_re, Complex.mul_im] <;> ring

theorem capacity_le_energy (ha : ∀ i ∈ S, a i ∈ Ioo (0:ℝ) 1) :
    1 - (⨆ K, normalizedLegalTailMeanCapacity K) ≤ energy S a c := by
  let x : Hilbert := ∑ i ∈ S, c i • generator (a i)
  have hx : x ∈ closedSpace := closedSpace.sum_mem fun i hi =>
    closedSpace.smul_mem _ (generator_mem_closedSpace (ha i hi))
  have hmin : ‖unitVector - closedSpace.starProjection unitVector‖ ≤ ‖unitVector - x‖ := by
    rw [Submodule.starProjection_minimal]
    exact ciInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact norm_nonneg _⟩ (⟨x, hx⟩ : closedSpace)
  have hproj := Submodule.norm_sq_eq_add_norm_sq_starProjection unitVector closedSpace
  rw [Submodule.starProjection_orthogonal_val, unitVector_norm] at hproj
  rw [normalizedLegalTailMeanCapacity_iSup_eq_nymanProjection]
  change _ ≤ ‖unitVector - x‖^2
  nlinarith only [hproj, pow_le_pow_left₀ (norm_nonneg _) hmin 2]

lemma pair_integrable (α β : ℝ) {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun u => row α u * row β u / u^2) (Ioi T) := by
  apply integrable_tail (M := (1/2)*(1/2)) hT ((row_meas α).mul (row_meas β))
  intro u
  change |row α u * row β u| ≤ _
  rw [abs_mul]
  exact mul_le_mul (row_abs _ _) (row_abs _ _) (abs_nonneg _) (by norm_num)

theorem pairIntegral_sub (α β K : ℝ) {T : ℝ} (hT : 0 < T) :
    pairIntegral α β T - (K/12)/T = ∫ u in Ioi T, centered α β K u / u^2 := by
  have he : (fun u => centered α β K u / u^2) =
      (fun u => row α u * row β u / u^2 - (K/12)*(u^2)⁻¹) := by
    ext u
    simp only [centered, sub_div, div_eq_mul_inv, sub_mul]
  unfold pairIntegral
  rw [he, integral_sub (pair_integrable α β hT) ((int2 hT).const_mul (K/12)),
    integral_const_mul, mass2 hT, div_eq_mul_inv (K/12) T]

/-- Splitting the trial norm at a real cutoff requires no coefficient moments. -/
theorem energy_sub_head_eq_tail {T : ℝ} (hT : 1 ≤ T) :
    energy S a c - headLoss S a c T =
      ∫ u in Ioi T, reciprocalTrialLoss S a c u / u^2 := by
  obtain ⟨he, hi⟩ := reciprocalTrial_full_integral S a c
  have hfull : energy S a c = ∫ u in Ioi (1:ℝ), reciprocalTrialLoss S a c u / u^2 := by
    unfold energy
    rw [finiteTrialResidual_norm_sq_eq_integral, ← integral_Ici_eq_integral_Ioi]
    exact he
  have hsplit := intervalIntegral.integral_Ioi_sub_Ioi (hi.mono_set Ioi_subset_Ici_self) hT
  rw [hfull]
  unfold headLoss
  linarith only [hsplit]

/-- The complete next periods of a reflection-balanced trial are controlled
by its unweighted mean square, uniformly in its coefficient mass. -/
theorem aligned_period_error {Q n : ℕ} (hQ : 0 < Q) (hn : 0 < n)
    (ha : ∀ i ∈ S, a i ∈ Ioo (0:ℝ) 1) (hp : ∀ i ∈ S, ∃ z : ℤ, a i * Q = z)
    (hbal : reflectionSum S a c = 0) :
    let T := (n:ℝ)*Q
    let V := (∫ x in (0:ℝ)..Q, reciprocalTrialLoss S a c x) / Q
    (1-(Q:ℝ)^2/(2*T+Q)^2) * (V/T) ≤ energy S a c - headLoss S a c T ∧
    energy S a c - headLoss S a c T ≤ (1+(Q:ℝ)^2/(2*T*(T+Q))) * (V/T) := by
  have hT : (1:ℝ) ≤ (n:ℝ)*Q := by exact_mod_cast Nat.mul_pos hn hQ
  dsimp only
  rw [energy_sub_head_eq_tail S a c hT]
  exact reflected_trial_tail S a c hQ hn ha hp hbal

/-- A common-period certificate at the first aligned cutoff. -/
theorem capacity_deficit_le_aligned_period {Q : ℕ} (hQ : 0 < Q)
    (ha : ∀ i ∈ S, a i ∈ Ioo (0:ℝ) 1) (hp : ∀ i ∈ S, ∃ z : ℤ, a i * Q = z)
    (hbal : reflectionSum S a c = 0) :
    1 - (⨆ K, normalizedLegalTailMeanCapacity K) ≤ headLoss S a c Q +
      (5/4) * ((∫ x in (0:ℝ)..Q, reciprocalTrialLoss S a c x) / (Q:ℝ)^2) := by
  have h := (aligned_period_error S a c hQ (n := 1) (by decide) ha hp hbal).2
  simp only [Nat.cast_one, one_mul] at h
  have hq : (0:ℝ) < Q := by positivity
  have hf : 1+(Q:ℝ)^2/(2*Q*(Q+Q)) = 5/4 := by field_simp <;> ring
  rw [hf] at h
  calc
    _ ≤ energy S a c := capacity_le_energy S a c ha
    _ ≤ headLoss S a c Q + _ := by
      rw [sq, ← div_div]
      linarith only [h]

theorem head_tail_form (hs : ∑ i ∈ S, c i = 2)
    (ht : ∑ i ∈ S, c i * (a i : ℂ) = 0) {T : ℝ} (hT : 1 ≤ T) :
    energy S a c - headLoss S a c T =
      ∑ i ∈ S, ∑ j ∈ S, coeff c i j * pairIntegral (a i) (a j) T := by
  have hT' := zero_lt_one.trans_le hT
  have htail := energy_sub_head_eq_tail S a c hT
  let f : ι → ι → ℝ → ℝ :=
    fun i j u => coeff c i j * (row (a i) u * row (a j) u / u^2)
  have hfi (i j : ι) : Integrable (f i j) (volume.restrict (Ioi T)) :=
    (pair_integrable (a i) (a j) hT').const_mul _
  have hrow (i : ι) :
      Integrable (fun u => ∑ j ∈ S, f i j u) (volume.restrict (Ioi T)) :=
    integrable_finsetSum S fun j _ => hfi i j
  rw [htail]
  calc
    _ = ∫ u in Ioi T, ∑ i ∈ S, ∑ j ∈ S, f i j u := by
      apply integral_congr_ae
      filter_upwards with u
      simp only [loss_rows S a c hs ht, Finset.sum_div, f, mul_div_assoc]
    _ = _ := by
      rw [integral_finsetSum S (fun i _ => hrow i)]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum S (fun j _ => hfi i j)]
      simp only [f, integral_const_mul, pairIntegral]

/-- The signed remainder after the GCD mean, with every covariance retained. -/
theorem centered_head_tail_form (K : ι → ι → ℝ) {T : ℝ} (hT : 1 ≤ T)
    (hs : ∑ i ∈ S, c i = 2) (ht : ∑ i ∈ S, c i * (a i : ℂ) = 0) :
    energy S a c - headLoss S a c T - meanForm S c K / T =
      ∑ i ∈ S, ∑ j ∈ S, coeff c i j *
        ∫ u in Ioi T, centered (a i) (a j) (K i j) u / u ^ 2 := by
  rw [head_tail_form S a c hs ht hT]
  simp only [meanForm, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_div_assoc, ← mul_sub, pairIntegral_sub _ _ _ (zero_lt_one.trans_le hT)]

/-- Aggregation keeps the real part of the signed pairing. -/
theorem aggregate_clip (K B : ι → ι → ℝ) {T : ℝ} (hT : 1 ≤ T)
    (hs : ∑ i ∈ S, c i = 2) (ht : ∑ i ∈ S, c i * (a i : ℂ) = 0)
    (hp : ∀ i ∈ S, ∀ j ∈ S,
      |∫ u in Ioi T, centered (a i) (a j) (K i j) u / u^2| ≤ B i j) :
    |energy S a c - headLoss S a c T - meanForm S c K/T| ≤
      ∑ i ∈ S, ∑ j ∈ S, |coeff c i j| * B i j := by
  rw [centered_head_tail_form S a c K hT hs ht]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hp i hi j hj) (abs_nonneg _)

/-- Purely arithmetic data. All integral identities follow from these inputs. -/
structure PairData (K L : ι → ι → ℝ) : Prop where
  positive : ∀ i ∈ S, 0 < a i
  diag_one : ∀ i ∈ S, K i i = 1
  period_pos : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 0 < L i j
  reduced : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ m.Coprime n ∧ a i * L i j = m ∧
      a j * L i j = n ∧ K i j = 1 / ((m:ℝ)*n)

def pairPeriod (b p : ι → ℕ) (i j : ι) : ℝ :=
  (p i:ℝ)*p j / (Nat.gcd (b i*p j) (b j*p i) : ℝ)

def kernel (b p : ι → ℕ) (i j : ι) : ℝ :=
  primeFloorKernel (b i) (p i) (b j) (p j)

lemma rational_data (b p : ι → ℕ) (hb : ∀ i ∈ S, 0 < b i) (hp : ∀ i ∈ S, 0 < p i) :
    PairData S (fun i => (b i:ℝ) / p i) (kernel b p) (pairPeriod b p) := by
  constructor
  · intro i hi
    exact div_pos (by exact_mod_cast hb i hi) (by exact_mod_cast hp i hi)
  · intro i hi
    exact primeFloorKernel_self (hb i hi) (hp i hi)
  · intro i hi j hj _
    have hg := Nat.gcd_pos_of_pos_left (b j*p i) (Nat.mul_pos (hb i hi) (hp j hj))
    have hpi := hp i hi
    have hpj := hp j hj
    unfold pairPeriod
    positivity
  · intro i hi j hj _
    let g := Nat.gcd (b i*p j) (b j*p i)
    have hpi := hp i hi
    have hpj := hp j hj
    have hX := Nat.mul_pos (hb i hi) hpj
    have hY := Nat.mul_pos (hb j hj) hpi
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hX
    obtain ⟨m,hm⟩ : g ∣ b i*p j := Nat.gcd_dvd_left _ _
    obtain ⟨n,hn⟩ : g ∣ b j*p i := Nat.gcd_dvd_right _ _
    have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h => hX.ne' (by simpa [h] using hm))
    have hn0 : 0 < n := Nat.pos_of_ne_zero (fun h => hY.ne' (by simpa [h] using hn))
    have hc : m.Coprime n := by
      change Nat.gcd m n = 1
      apply Nat.eq_of_mul_eq_mul_left hg
      rw [Nat.mul_one, ← Nat.gcd_mul_left]
      exact (congrArg₂ Nat.gcd hm hn).symm
    have rm : (b i:ℝ)*p j = (g:ℝ)*m := by exact_mod_cast hm
    have rn : (b j:ℝ)*p i = (g:ℝ)*n := by exact_mod_cast hn
    refine ⟨m, n, hm0, hn0, hc, ?_, ?_, ?_⟩
    · change (b i:ℝ)/p i * ((p i:ℝ)*p j/g) = (m:ℝ)
      field_simp
      <;> nlinarith only [rm]
    · change (b j:ℝ)/p j * ((p i:ℝ)*p j/g) = (n:ℝ)
      field_simp
      <;> nlinarith only [rn]
    · change (g:ℝ)^2 / ((b i:ℝ)*p j*b j*p i) = _
      rw [mul_assoc ((b i:ℝ)*p j), rm, rn]
      field_simp
      <;> ring

def clipCost [DecidableEq ι] (K L : ι → ι → ℝ) (T : ℝ) (i j : ι) : ℝ :=
  if i = j then min (((a i)⁻¹ * (1 / (36 * Real.sqrt 3) +
    |bernoulliPrimitive (Int.fract (a i * T))|)) / T^2) ((1/6)/T)
  else min (((9 - (K i j) ^ 2) * L i j / 72) / T ^ 2) (((3 + K i j) / 12) / T)

theorem clipped_tail [DecidableEq ι] (K L : ι → ι → ℝ) (data : PairData S a K L)
    {T : ℝ} (hT : 1 ≤ T) (hs : ∑ i ∈ S, c i = 2)
    (ht : ∑ i ∈ S, c i * (a i : ℂ) = 0) :
    |energy S a c - headLoss S a c T - meanForm S c K/T| ≤
      ∑ i ∈ S, ∑ j ∈ S, |coeff c i j| * clipCost a K L T i j := by
  apply aggregate_clip S a c K (clipCost a K L T) hT hs ht
  intro i hi j hj
  have hT' := zero_lt_one.trans_le hT
  by_cases hij : i = j
  · subst j
    rw [clipCost, if_pos rfl, data.diag_one i hi]
    exact diagonal_clip_phase (data.positive i hi) hT'
  · rw [clipCost, if_neg hij]
    obtain ⟨m, n, hm, hn, hc, ham, hbn, hK⟩ := data.reduced i hi j hj hij
    rw [hK]
    have hmn : (1:ℝ) ≤ (m:ℝ)*n := by
      exact_mod_cast (show 1 ≤ m*n from Nat.mul_pos hm hn)
    exact pair_clip hT' (data.period_pos i hi j hj hij)
      ⟨m, by simpa using ham⟩ ⟨n, by simpa using hbn⟩
      ⟨by positivity, (div_le_one (by positivity)).mpr hmn⟩
      (centered_mean (data.positive i hi) hm hn hc ham hbn)

/-- The clipped estimate on the actual kernel for arbitrary positive
rational parameters. The prime restriction is needed only for near-isometry. -/
theorem rational_clipped_tail [DecidableEq ι] (b p : ι → ℕ)
    (hb : ∀ i ∈ S, 0 < b i) (hp : ∀ i ∈ S, 0 < p i)
    {T : ℝ} (hT : 1 ≤ T) (hs : ∑ i ∈ S, c i = 2)
    (ht : ∑ i ∈ S, c i * (((b i:ℝ)/p i : ℝ) : ℂ) = 0) :
    let α := fun i => (b i:ℝ) / p i
    |energy S α c - headLoss S α c T - meanForm S c (kernel b p)/T| ≤
      ∑ i ∈ S, ∑ j ∈ S, |coeff c i j| * clipCost α (kernel b p) (pairPeriod b p) T i j :=
  clipped_tail S _ c _ _ (rational_data S b p hb hp) hT hs ht

/-! ## Direct prime budget independent of the signed Fourier window -/

def primeBudget [DecidableEq ι] (b p : ι → ℕ) (T : ℝ) : ℝ :=
  let α := fun i => (b i:ℝ) / p i
  headLoss S α c T +
    (((∑ i ∈ S, ‖c i‖^2) + (∑ i ∈ S, ‖c i‖ / p i)^2)/12)/T +
    ∑ i ∈ S, ∑ j ∈ S, |coeff c i j| * clipCost α (kernel b p) (pairPeriod b p) T i j

theorem prime_budget_bound [DecidableEq ι] (b p : ι → ℕ)
    (hp : ∀ i ∈ S, (p i).Prime) (hb : ∀ i ∈ S, 0 < b i ∧ b i < p i)
    (hsep : Set.InjOn p (S : Set ι)) {T : ℝ} (hT : 1 ≤ T)
    (hs : ∑ i ∈ S, c i = 2)
    (ht : ∑ i ∈ S, c i * (((b i:ℝ)/p i : ℝ) : ℂ) = 0) :
    1 - (⨆ K, normalizedLegalTailMeanCapacity K) ≤ primeBudget S c b p T := by
  let α := fun i => (b i:ℝ) / p i
  have hα (i : ι) (hi : i ∈ S) : α i ∈ Ioo (0:ℝ) 1 := by
    have h0 : 0 < (p i:ℝ) := by exact_mod_cast (hp i hi).pos
    exact ⟨div_pos (by exact_mod_cast (hb i hi).1) h0,
      (div_lt_one h0).mpr (by exact_mod_cast (hb i hi).2)⟩
  have hK := (abs_le.mp (primeFloorKernel_energy_error S b p c hp hb hsep)).2
  have hv : meanForm S c (kernel b p) ≤
      ((∑ i ∈ S, ‖c i‖^2) + (∑ i ∈ S, ‖c i‖ / p i)^2)/12 := by
    have he : meanForm S c (kernel b p) =
        (∑ i ∈ S, ∑ j ∈ S, primeFloorKernel (b i) (p i) (b j) (p j) *
          (c i * star (c j)).re) / 12 := by
      simp only [meanForm, kernel, coeff, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [he]
    linarith only [hK]
  have hu := div_le_div_of_nonneg_right hv (zero_le_one.trans hT)
  have ht' := (abs_le.mp (rational_clipped_tail S c b p (fun i hi => (hb i hi).1)
    (fun i hi => (hp i hi).pos) hT hs ht)).2
  apply (capacity_le_energy S α c hα).trans
  unfold primeBudget
  dsimp only [α] at *
  linarith only [hu, ht']

theorem capacity_of_prime_budgets
    (h : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (U : Finset (Fin n)) (z : Fin n → ℂ)
      (b p : Fin n → ℕ) (T : ℝ), 1 ≤ T ∧ (∀ i ∈ U, (p i).Prime) ∧
      (∀ i ∈ U, 0 < b i ∧ b i < p i) ∧ Set.InjOn p (U : Set (Fin n)) ∧
      (∑ i ∈ U, z i) = 2 ∧ (∑ i ∈ U, z i * (((b i:ℝ)/p i : ℝ) : ℂ)) = 0 ∧
      primeBudget U z b p T < ε) :
    (⨆ K, normalizedLegalTailMeanCapacity K) = 1 := by
  refine le_antisymm (ciSup_le fun K => (legalTailMeanCapacity_normalized_bounds K).2) ?_
  by_contra! hlt
  obtain ⟨n, U, z, b, p, T, hT, hp, hb, hsep, hs, ht, hcost⟩ :=
    h (1 - (⨆ K, normalizedLegalTailMeanCapacity K)) (by linarith)
  exact hcost.not_ge (prime_budget_bound U z b p hp hb hsep hT hs ht)

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.PairTail.centered_head_tail_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms centered_head_tail_form

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.PairTail.rational_clipped_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rational_clipped_tail

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.PairTail.prime_budget_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms prime_budget_bound

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.PairTail.capacity_of_prime_budgets' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms capacity_of_prime_budgets

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.PairTail.aligned_period_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms aligned_period_error

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.PairTail.capacity_deficit_le_aligned_period' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms capacity_deficit_le_aligned_period

end RiemannResearch.RH.Burnol.ContinuousNyman.PairTail
