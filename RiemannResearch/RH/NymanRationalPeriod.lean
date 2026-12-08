import RiemannResearch.RH.NymanGeneratorModulus
import RiemannResearch.RH.NymanFiniteTrialResidual
import RiemannResearch.RH.LegalTailNymanProjection
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# One-period error bounds for rational Nyman trials

The full residual is bounded by four times its integral over the first
period in reciprocal coordinates. On each cell whose left endpoint in that
variable is divisible by every denominator, the trial vanishes identically.
The resulting loss applies to free numerators and complex coefficients.
-/

noncomputable section
open Set MeasureTheory
open scoped BigOperators

namespace RiemannResearch.RH.Burnol.ContinuousNyman

private theorem generator_zero_cell {N : ℕ} {a t : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hNa : ∃ z : ℤ, a * N = z) (hlo : (N : ℝ) ≤ 1 / t) (hhi : 1 / t < N + 1) :
    generatorFunction a t = 0 := by
  obtain ⟨z, hz⟩ := hNa
  have hn : ⌊1 / t⌋ = (N : ℤ) := Int.floor_eq_iff.mpr (by simpa using And.intro hlo hhi)
  have hlow : (z : ℝ) ≤ a/t := by
    rw [← hz]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hlo ha.1
  have hhigh : a/t < (z : ℝ)+1 := by
    have he : a/t = a*N + a*(1 / t-N) := by ring
    rw [he, hz]
    have h := mul_le_mul_of_nonneg_right ha.2 (sub_nonneg.mpr hlo)
    linarith
  have hf : ⌊a/t⌋ = z := Int.floor_eq_iff.mpr ⟨hlow, hhigh⟩
  unfold generatorFunction
  rw [realGenerator_eq_floor_difference, hn, hf, Int.cast_natCast, hz, sub_self,
    Complex.ofReal_zero]

/-- All forced zero cells contribute to the squared error, without any
bound on coefficients or a reciprocal-numerator restriction. -/
theorem rationalTrial_periodic_error_lower {ι : Type*} (S : Finset ι)
    (a : ι → ℝ) (c : ι → ℂ) (Q : ℕ) (hQ : 0 < Q)
    (ha : ∀ i ∈ S, a i ∈ Icc (0 : ℝ) 1)
    (hQa : ∀ i ∈ S, ∃ z : ℤ, a i * Q = z) :
    (∑' k : ℕ, 1 / ((((k+1 : ℕ)*Q : ℕ) : ℝ) * (((k+1 : ℕ)*Q : ℕ) + 1))) ≤
      ∫ t in Ioc (0 : ℝ) 1, ‖1 - ∑ i ∈ S, c i * generatorFunction (a i) t‖ ^ 2 := by
  let N (k : ℕ) := (k+1)*Q
  let C (k : ℕ) := Ioc (1/((N k : ℝ)+1)) (1/(N k : ℝ))
  let e (t : ℝ) := ‖1 - ∑ i ∈ S, c i * generatorFunction (a i) t‖^2
  have hp (k) : 0 < N k := Nat.mul_pos (Nat.succ_pos k) hQ
  have hp' (k) : 0 < (N k : ℝ) := by exact_mod_cast hp k
  have sub : (⋃ k, C k) ⊆ Ioc 0 1 := by
    intro t ht
    obtain ⟨k, hk⟩ := mem_iUnion.mp ht
    have h1 : (1 : ℝ) ≤ N k := by exact_mod_cast hp k
    exact ⟨lt_trans (by positivity : 0 < 1/((N k : ℝ)+1)) hk.1,
      hk.2.trans ((div_le_one (hp' k)).mpr h1)⟩
  have sep {i j : ℕ} (h : i < j) : Disjoint (C j) (C i) := by
    apply Ioc_disjoint_Ioc_of_le
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (show N i + 1 ≤ N j from Nat.succ_le_of_lt
      (Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ h) hQ))
  have hd : Pairwise (fun i j => Disjoint (C i) (C j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact (sep h).symm
    · exact sep h
  have hm := (memLp_const (1 : ℂ) (μ := intervalMeasure) (p := 2)).sub
    (memLp_finsetSum S fun i _ => (generatorFunction_memLp (a i)).const_mul (c i))
  have he : IntegrableOn e (Ioc 0 1) volume := (memLp_two_iff_integrable_sq_norm hm.1).mp hm
  have hc (k : ℕ) : (∫ t in C k, e t) = 1 / ((N k : ℝ)*((N k : ℝ)+1)) := by
    have hcell : ∀ t ∈ C k, e t = 1 := by
      intro t ht
      have ht0 := (show 0 < 1 / ((N k : ℝ)+1) by positivity).trans ht.1
      have hl := (le_div_iff₀ (hp' k)).mp ht.2
      have hu := (div_lt_iff₀ (show 0 < (N k : ℝ)+1 by positivity)).mp ht.1
      have hg (i) (hi : i ∈ S) : generatorFunction (a i) t = 0 := by
        apply generator_zero_cell (N := N k) (ha i hi)
        · obtain ⟨z, hz⟩ := hQa i hi
          refine ⟨(k+1 : ℤ)*z, ?_⟩
          simp only [N, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Int.cast_mul,
            Int.cast_natCast, Int.cast_add, Int.cast_one]
          rw [show a i * (((k : ℝ)+1)*Q) = (k+1)*(a i*Q) by ring, hz]
        · exact (le_div_iff₀ ht0).mpr (by linarith only [hl, mul_comm t (N k : ℝ)])
        · exact (div_lt_iff₀ ht0).mpr (by linarith only [hu, mul_comm t ((N k : ℝ)+1)])
      have hsum : (∑ i ∈ S, c i * generatorFunction (a i) t) = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hg i hi, mul_zero]
      simp [e, hsum]
    have hle := one_div_le_one_div_of_le (hp' k) (show (N k : ℝ) ≤ N k+1 by linarith)
    rw [setIntegral_congr_fun measurableSet_Ioc hcell, setIntegral_const,
      Real.volume_real_Ioc_of_le hle]
    simp only [smul_eq_mul, mul_one]
    field_simp [(hp' k).ne', (show 0 < (N k : ℝ)+1 by positivity).ne']
    ring
  have hle := setIntegral_mono_set he (ae_of_all _ fun _ => sq_nonneg _)
    (ae_of_all _ fun _ ht => sub ht)
  change (∫ t in ⋃ k, C k, e t) ≤ _ at hle
  rw [integral_iUnion (fun _ => measurableSet_Ioc) hd (he.mono_set sub)] at hle
  calc
    _ = ∑' k : ℕ, ∫ t in C k, e t := tsum_congr fun k => (hc k).symm
    _ ≤ _ := hle

/-- Squared residual in reciprocal coordinates, defined even at zero. -/
def reciprocalTrialLoss {ι : Type*} (S : Finset ι) (a : ι → ℝ) (c : ι → ℂ) (u : ℝ) : ℝ :=
  ‖1 - ∑ i ∈ S, c i * ((a i * ⌊u⌋ - ⌊a i*u⌋ : ℝ) : ℂ)‖ ^ 2

private theorem reciprocalTrialLoss_periodic {ι : Type*} (S : Finset ι)
    (a : ι → ℝ) (c : ι → ℂ) (Q : ℕ) (hQa : ∀ i ∈ S, ∃ z : ℤ, a i * Q = z) :
    Function.Periodic (reciprocalTrialLoss S a c) (Q : ℝ) := by
  intro u
  unfold reciprocalTrialLoss
  congr 3
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨z, hz⟩ := hQa i hi
  rw [mul_add, hz, Int.floor_add_intCast, Int.floor_add_natCast]
  push_cast
  have hz' : (a i : ℂ) * Q = z := by exact_mod_cast hz
  rw [← hz']
  ring

/-- An integrable nonnegative periodic loss divided by u² is bounded by
a multiple of its integral over the first period starting at one. -/
private theorem periodic_weighted_prefix {Q : ℕ} (hQ : 0 < Q)
    (A : ℝ) (hA : A = 4 ∨ (A = 2 ∧ 3 ≤ Q)) {d : ℝ → ℝ}
    (hp : Function.Periodic d (Q : ℝ)) (hd : ∀ x, 0 ≤ d x)
    (hi : IntegrableOn (fun x => d x / x ^ 2) (Ici 1) volume) :
    ∀ n : ℕ, (∫ u in Ici (1 : ℝ), d u / u^2) ≤
      (∫ u in Ioc (1 : ℝ) (1 + (n : ℝ) * Q), d u / u^2) +
      A * (∫ u in Ioc (1 : ℝ) (1+Q), d u / u^2) / (n+1) := by
  let F := fun x : ℝ => d x / x ^ 2
  let b := fun k : ℕ => 1 + (k : ℝ)*Q
  let C := fun k : ℕ => Ioc (b k) (b (k+1))
  have hq : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hqp : (0 : ℝ) < Q := by positivity
  have hb : StrictMono b := by
    intro i j h
    dsimp [b]
    have hij : (i : ℝ) < j := by exact_mod_cast h
    linarith only [mul_lt_mul_of_pos_right hij hqp]
  have hu : (⋃ k, C k) = Ioi 1 := by
    ext x
    constructor
    · intro h
      obtain ⟨k,hk⟩ := mem_iUnion.mp h
      exact (show 1 ≤ b k by dsimp [b]; exact le_add_of_nonneg_right (by positivity)).trans_lt hk.1
    · intro hx
      change 1 < x at hx
      have hex : ∃ n : ℕ, x ≤ b n := by
        obtain ⟨n, hn⟩ := exists_nat_gt x
        refine ⟨n, ?_⟩
        dsimp [b]
        nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (sub_nonneg.mpr hq)]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hex ≠ 0 by
        intro he
        have h := Nat.find_spec hex
        rw [he] at h
        exact hx.not_ge (by simpa [b] using h))
      apply mem_iUnion.mpr
      refine ⟨k, ?_, ?_⟩
      · exact lt_of_not_ge (Nat.find_min hex (hk ▸ Nat.lt_succ_self k))
      · simpa only [hk] using Nat.find_spec hex
  have hpair : Pairwise (fun i j => Disjoint (C i) (C j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact Ioc_disjoint_Ioc_of_le (hb.monotone (Nat.succ_le_of_lt h))
    · exact (Ioc_disjoint_Ioc_of_le (hb.monotone (Nat.succ_le_of_lt h))).symm
  have hi' : IntegrableOn F (⋃ k, C k) volume := hu ▸ hi.mono_set Ioi_subset_Ici_self
  have hsum := hasSum_integral_iUnion (fun _ => measurableSet_Ioc) hpair hi'
  rw [hu, ← integral_Ici_eq_integral_Ioi] at hsum
  let J := ∫ u in Ioc (1:ℝ) (1+Q), F u
  have hJ : 0 ≤ J := integral_nonneg fun u => div_nonneg (hd u) (sq_nonneg _)
  have hj : IntegrableOn F (Ioc 1 (1+(Q:ℝ))) volume := hi.mono_set fun _ h => h.1.le
  have hbound (k : ℕ) : (∫ u in C k, F u) ≤
      A*J*(1/((k:ℝ)+1) - 1/(k+2)) := by
    let v := (k : ℝ)*Q
    have hv : 0 ≤ v := by dsimp [v]; positivity
    have he : (∫ u in C k, F u) = ∫ u in Ioc (1:ℝ) (1+Q), F (u+v) := by
      rw [← intervalIntegral.integral_of_le (hb.monotone (Nat.le_succ k)),
        ← intervalIntegral.integral_of_le (by linarith : (1:ℝ) ≤ 1+Q),
        intervalIntegral.integral_comp_add_right]
      congr 2
      dsimp [b, v]
      push_cast
      ring
    have hc : IntegrableOn (fun u => F (u+v)) (Ioc (1:ℝ) (1+Q)) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : (1:ℝ) ≤ 1+Q)]
      rw [IntervalIntegrable.comp_add_right_iff]
      apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
      exact hi.mono_set fun _ h => (le_add_of_nonneg_right hv).trans h.1.le
    let w := A*(1/((k:ℝ)+1) - 1/(k+2))
    have hcomp (u : ℝ) (h : u ∈ Ioc (1:ℝ) (1+Q)) : F (u+v) ≤ w*F u := by
      have hper : d (u+v) = d u := by
        simpa [v, nsmul_eq_mul] using (hp.nat_mul k) u
      have h0 : 0 < u := by linarith [h.1]
      have hs : u^2*((k:ℝ)+1)*(k+2) ≤ A*(u+v)^2 := by
        rcases hA with rfl | ⟨rfl, h3⟩
        · have hum : u*((k:ℝ)+2) ≤ 2*(u+v) := by
            dsimp [v]
            have hQu : 0 ≤ 2 * (Q : ℝ) - u := by linarith [h.2]
            nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hQu]
          nlinarith [mul_nonneg (sq_nonneg u) (show 0 ≤ (k:ℝ)+2 by positivity),
            mul_nonneg (sub_nonneg.mpr hum) (show 0 ≤ 2*(u+v)+u*((k:ℝ)+2) by positivity)]
        · have hq3 : (3 : ℝ) ≤ Q := by exact_mod_cast h3
          have hum : u*(3*(k:ℝ)+4) ≤ 4*(u+v) := by
            dsimp [v]
            have hQu : 0 ≤ 4 * (Q : ℝ) - 3*u := by linarith [h.2]
            nlinarith only [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hQu]
          nlinarith only [sq_nonneg (u*(k:ℝ)),
            mul_nonneg (sub_nonneg.mpr hum) (show 0 ≤ 4*(u+v)+u*(3*(k:ℝ)+4) by positivity)]
      have he' : 1/(u+v)^2 ≤ w*(1/u^2) := by
        dsimp [w]
        field_simp
        nlinarith [hs]
      dsimp [F]
      rw [hper]
      simpa only [div_eq_mul_inv, one_mul, mul_left_comm w] using
        mul_le_mul_of_nonneg_left he' (hd u)
    rw [he]
    calc
      _ ≤ ∫ u in Ioc (1:ℝ) (1+Q), w * F u := setIntegral_mono_on hc (hj.const_mul w)
        measurableSet_Ioc hcomp
      _ = _ := by rw [integral_const_mul]; dsimp [J, w]; ring
  intro n
  have hA0 : 0 ≤ A := by rcases hA with rfl | ⟨rfl, _⟩ <;> norm_num
  have hjoin (m : ℕ) : (∑ k ∈ Finset.range m, ∫ u in C k, F u) =
      ∫ u in Ioc (1 : ℝ) (b m), F u := by
    induction m with
    | zero => simp [b]
    | succ m ih =>
      have h0 : (1 : ℝ) ≤ b m := by dsimp [b]; exact le_add_of_nonneg_right (by positivity)
      have h1 := hb.monotone (Nat.le_succ m)
      have hreg (i j : ℝ) (hij : i ≤ j) (hi1 : 1 ≤ i) :
          IntervalIntegrable F volume i j :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hij).mpr
          (hi.mono_set fun _ hx => hi1.trans hx.1.le)
      rw [Finset.sum_range_succ, ih, ← intervalIntegral.integral_of_le h0,
        show (∫ u in C m, F u) = ∫ u in b m..b (m+1), F u from
          (intervalIntegral.integral_of_le h1).symm,
        intervalIntegral.integral_add_adjacent_intervals (hreg _ _ h0 le_rfl) (hreg _ _ h1 h0),
        intervalIntegral.integral_of_le (h0.trans h1)]
  let P := fun m : ℕ => ∑ k ∈ Finset.range m, ∫ u in C k, F u
  have htel (m : ℕ) (hm : n ≤ m) :
      P m ≤ P n + A*J*(1/((n:ℝ)+1) - 1/((m:ℝ)+1)) := by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hs : P (m+1) = P m + ∫ u in C m, F u := Finset.sum_range_succ _ _
      rw [hs]
      push_cast
      exact (add_le_add ih (hbound m)).trans_eq (by ring)
  change _ ≤ (∫ u in Ioc (1 : ℝ) (b n), F u) + A * J / (n+1)
  rw [← hjoin]
  apply le_of_tendsto hsum.tendsto_sum_nat
  filter_upwards [Filter.eventually_ge_atTop n] with m hm
  exact (htel m hm).trans (by
    have ht := mul_le_mul_of_nonneg_left
      (sub_le_self (1 / ((n : ℝ)+1)) (show 0 ≤ 1 / ((m : ℝ)+1) by positivity))
      (mul_nonneg hA0 hJ)
    exact (add_le_add_right ht (P n)).trans_eq (by ring))

/-- Inversion gives the full reciprocal integral, including its integrability,
for every finite trial and every coefficient choice. -/
theorem reciprocalTrial_full_integral {ι : Type*} (S : Finset ι)
    (a : ι → ℝ) (c : ι → ℂ) :
    (∫ t in Ioc (0 : ℝ) 1, ‖1 - ∑ i ∈ S, c i * generatorFunction (a i) t‖ ^ 2) =
      (∫ u in Ici (1 : ℝ), reciprocalTrialLoss S a c u / u ^ 2) ∧
      IntegrableOn (fun u => reciprocalTrialLoss S a c u / u ^ 2) (Ici (1 : ℝ)) volume := by
  let e (t : ℝ) := ‖1 - ∑ i ∈ S, c i * generatorFunction (a i) t‖^2
  let d := reciprocalTrialLoss S a c
  have hm := (memLp_const (1 : ℂ) (μ := intervalMeasure) (p := 2)).sub
    (memLp_finsetSum S fun i _ => (generatorFunction_memLp (a i)).const_mul (c i))
  have he : IntegrableOn e (Ioc 0 1) volume := (memLp_two_iff_integrable_sq_norm hm.1).mp hm
  have him : (fun u : ℝ => u⁻¹) '' Ici 1 = Ioc 0 1 := by
    ext t
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨inv_pos.mpr (zero_lt_one.trans_le hu), inv_le_one_of_one_le₀ hu⟩
    · intro ht
      exact ⟨t⁻¹, (one_le_inv₀ ht.1).mpr ht.2, inv_inv t⟩
  have hder (u : ℝ) (hu : u ∈ Ici 1) :
      HasDerivWithinAt (fun y : ℝ => y⁻¹) (-(u ^ 2)⁻¹) (Ici 1) u :=
    (hasDerivAt_inv (zero_lt_one.trans_le hu).ne').hasDerivWithinAt
  have heq (u : ℝ) : |-(u^2)⁻¹| • e u⁻¹ = d u/u^2 := by
    have hg (i : ι) : generatorFunction (a i) u⁻¹ = ((a i*⌊u⌋ - ⌊a i*u⌋ : ℝ) : ℂ) := by
      simp [generatorFunction, realGenerator_eq_floor_difference, div_inv_eq_mul]
    simp [e, d, reciprocalTrialLoss, hg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg u)),
      div_eq_mul_inv, mul_comm]
  rw [← him] at he
  have hj := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ici hder
    (inv_injective.injOn) e).mp he
  simp_rw [heq] at hj
  refine ⟨?_, hj⟩
  change (∫ t in Ioc (0 : ℝ) 1, e t) = _
  rw [← him, integral_image_eq_integral_abs_deriv_smul measurableSet_Ici hder inv_injective.injOn]
  simp_rw [heq]
  rfl

/-- Certified truncation after any number of complete periods, uniform in all coefficients. -/
theorem rationalTrial_prefix_upper {ι : Type*} (S : Finset ι) (a : ι → ℝ)
    (c : ι → ℂ) (Q n : ℕ) (hQ : 3 ≤ Q)
    (hQa : ∀ i ∈ S, ∃ z : ℤ, a i * Q = z) :
    ‖unitVector - ∑ i ∈ S, c i • generator (a i)‖ ^ 2 ≤
      (∫ u in Ioc (1 : ℝ) (1 + (n : ℝ) * Q), reciprocalTrialLoss S a c u / u^2) +
      2 * (∫ u in Ioc (1 : ℝ) (1+Q), reciprocalTrialLoss S a c u / u^2) / (n+1) := by
  obtain ⟨he, hi⟩ := reciprocalTrial_full_integral S a c
  rw [finiteTrialResidual_norm_sq_eq_integral]
  change (∫ t in Ioc (0 : ℝ) 1, ‖1 - ∑ i ∈ S, c i * generatorFunction (a i) t‖ ^ 2) ≤ _
  rw [he]
  exact periodic_weighted_prefix (by omega : 0 < Q) 2 (.inr ⟨rfl, hQ⟩)
    (reciprocalTrialLoss_periodic S a c Q hQa) (fun _ => sq_nonneg _) hi n

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.rationalTrial_prefix_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rationalTrial_prefix_upper

/-- A complete one-period witness certificate for rational parameters with
arbitrary complex coefficients. There is no coefficient-size factor. -/
private theorem rationalTrial_period_bound {ι : Type*} (S : Finset ι)
    (a : ι → ℝ) (c : ι → ℂ) (Q : ℕ) (hQ : 0 < Q)
    (A : ℝ) (hA : A = 4 ∨ (A = 2 ∧ 3 ≤ Q))
    (hQa : ∀ i ∈ S, ∃ z : ℤ, a i * Q = z) :
    (∫ t in Ioc (0 : ℝ) 1, ‖1 - ∑ i ∈ S, c i * generatorFunction (a i) t‖ ^ 2) ≤
      A * ∫ u in Ioc (1 : ℝ) (1+Q), reciprocalTrialLoss S a c u / u^2 := by
  obtain ⟨he, hj⟩ := reciprocalTrial_full_integral S a c
  rw [he]
  simpa using periodic_weighted_prefix hQ A hA (reciprocalTrialLoss_periodic S a c Q hQa)
    (fun u => sq_nonneg _) hj 0

open RiemannResearch.RH.Pareto.PrimePowerSchur in
/-- Each legal rational trial yields a computable upper bound on the actual
limiting capacity deficit, using only its first reciprocal period. -/
private theorem capacity_period_bound {ι : Type*} (S : Finset ι)
    (a : ι → ℝ) (c : ι → ℂ) (Q : ℕ) (hQ : 0 < Q)
    (A : ℝ) (hA : A = 4 ∨ (A = 2 ∧ 3 ≤ Q))
    (ha : ∀ i ∈ S, a i ∈ Ioo (0 : ℝ) 1)
    (hQa : ∀ i ∈ S, ∃ z : ℤ, a i * Q = z) :
    1 - (⨆ K, normalizedLegalTailMeanCapacity K) ≤
      A * ∫ u in Ioc (1 : ℝ) (1 + Q), reciprocalTrialLoss S a c u / u^2 := by
  let x : Hilbert := ∑ i ∈ S, c i • generator (a i)
  have hx : x ∈ closedSpace := closedSpace.sum_mem fun i hi =>
    closedSpace.smul_mem _ (generator_mem_closedSpace (ha i hi))
  have hmin : ‖unitVector - closedSpace.starProjection unitVector‖ ≤ ‖unitVector - x‖ := by
    rw [Submodule.starProjection_minimal]
    exact ciInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact norm_nonneg _⟩ (⟨x, hx⟩ : closedSpace)
  have hp := Submodule.norm_sq_eq_add_norm_sq_starProjection unitVector closedSpace
  rw [Submodule.starProjection_orthogonal_val, unitVector_norm] at hp
  rw [normalizedLegalTailMeanCapacity_iSup_eq_nymanProjection]
  calc
    _ ≤ ‖unitVector - x‖^2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hmin 2
      nlinarith only [hp, hsq]
    _ = _ := finiteTrialResidual_norm_sq_eq_integral S c a
    _ ≤ _ := rationalTrial_period_bound S a c Q hQ A hA hQa

/-- A complete one-period witness certificate for rational parameters with
arbitrary complex coefficients. There is no coefficient-size factor. -/
theorem rationalTrial_one_period_upper {ι : Type*} (S : Finset ι)
    (a : ι → ℝ) (c : ι → ℂ) (Q : ℕ) (hQ : 0 < Q)
    (hQa : ∀ i ∈ S, ∃ z : ℤ, a i * Q = z) :
    (∫ t in Ioc (0 : ℝ) 1, ‖1 - ∑ i ∈ S, c i * generatorFunction (a i) t‖ ^ 2) ≤
      4 * ∫ u in Ioc (1 : ℝ) (1+Q), reciprocalTrialLoss S a c u / u^2 :=
  rationalTrial_period_bound S a c Q hQ 4 (.inl rfl) hQa

open RiemannResearch.RH.Pareto.PrimePowerSchur in
/-- Each legal rational trial yields a computable upper bound on the actual
limiting capacity deficit, using only its first reciprocal period. -/
theorem capacity_deficit_le_one_period {ι : Type*} (S : Finset ι)
    (a : ι → ℝ) (c : ι → ℂ) (Q : ℕ) (hQ : 0 < Q)
    (ha : ∀ i ∈ S, a i ∈ Ioo (0 : ℝ) 1)
    (hQa : ∀ i ∈ S, ∃ z : ℤ, a i * Q = z) :
    1 - (⨆ K, normalizedLegalTailMeanCapacity K) ≤
      4 * ∫ u in Ioc (1 : ℝ) (1 + Q), reciprocalTrialLoss S a c u / u^2 :=
  capacity_period_bound S a c Q hQ 4 (.inl rfl) ha hQa

/-- A complete one-period witness certificate for rational parameters with
arbitrary complex coefficients. There is no coefficient-size factor. -/
theorem rationalTrial_one_period_upper_two {ι : Type*} (S : Finset ι)
    (a : ι → ℝ) (c : ι → ℂ) (Q : ℕ) (hQ : 3 ≤ Q)
    (hQa : ∀ i ∈ S, ∃ z : ℤ, a i * Q = z) :
    (∫ t in Ioc (0 : ℝ) 1, ‖1 - ∑ i ∈ S, c i * generatorFunction (a i) t‖ ^ 2) ≤
      2 * ∫ u in Ioc (1 : ℝ) (1+Q), reciprocalTrialLoss S a c u / u^2 :=
  rationalTrial_period_bound S a c Q (by omega) 2 (.inr ⟨rfl, hQ⟩) hQa

open RiemannResearch.RH.Pareto.PrimePowerSchur in
/-- Each legal rational trial yields a computable upper bound on the actual
limiting capacity deficit, using only its first reciprocal period. -/
theorem capacity_deficit_le_one_period_two {ι : Type*} (S : Finset ι)
    (a : ι → ℝ) (c : ι → ℂ) (Q : ℕ) (hQ : 3 ≤ Q)
    (ha : ∀ i ∈ S, a i ∈ Ioo (0 : ℝ) 1)
    (hQa : ∀ i ∈ S, ∃ z : ℤ, a i * Q = z) :
    1 - (⨆ K, normalizedLegalTailMeanCapacity K) ≤
      2 * ∫ u in Ioc (1 : ℝ) (1 + Q), reciprocalTrialLoss S a c u / u^2 :=
  capacity_period_bound S a c Q (by omega) 2 (.inr ⟨rfl, hQ⟩) ha hQa

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.rationalTrial_one_period_upper_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rationalTrial_one_period_upper_two

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.capacity_deficit_le_one_period_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms capacity_deficit_le_one_period_two

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.capacity_deficit_le_one_period' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms capacity_deficit_le_one_period

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.rationalTrial_periodic_error_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rationalTrial_periodic_error_lower

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.rationalTrial_one_period_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rationalTrial_one_period_upper

end RiemannResearch.RH.Burnol.ContinuousNyman
