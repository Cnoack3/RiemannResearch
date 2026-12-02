import RiemannResearch.RH.NymanCommonZeros
import Mathlib.Analysis.Analytic.Order
import RiemannResearch.RH.NymanContinuousSpace

/-!
# A lower bound for Nyman trials with small parameters

On the first two reciprocal cells a parameter below their common cutoff
contributes a scalar multiple of the floor function. Minimizing the resulting
two-cell error gives a coefficient-independent obstruction. Summing all available
reciprocal cells gives a harmonic lower bound. Burnol's equation (2.3) also
identifies the analytic order of the explicit symbol via its nonzero numerator.
See https://arxiv.org/abs/math/9910055.
-/
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace RiemannResearch.RH.Burnol.ContinuousNyman

private theorem smallParameter_cell {a t : ℝ} {n : ℤ} (ha : 0 ≤ a) (hat : a < t)
    (hn : ⌊1 / t⌋ = n) : realGenerator a t = a * n := by
  have ht : 0 < t := lt_of_le_of_lt ha hat
  have hz : ⌊a / t⌋ = 0 := Int.floor_eq_zero_iff.mpr
    ⟨div_nonneg ha ht.le, (div_lt_one ht).mpr hat⟩
  rw [realGenerator, Int.fract, Int.fract, hz, hn]
  push_cast
  ring

/-- Any finite trial supported on parameters at most A has this two-cell lower
bound for its full squared error. The coefficients may be complex. -/
theorem smallParameter_trial_error {ι : Type*} (S : Finset ι) (c : ι → ℂ) (a : ι → ℝ)
    {A : ℝ} (hl : 1 / 3 ≤ A) (hu : A ≤ 1 / 2)
    (ha : ∀ i ∈ S, 0 ≤ a i ∧ a i ≤ A) :
    (1/2-A)/(1+8*(1/2-A)) ≤
      ∫ t in Ioc (0 : ℝ) 1, ‖1 - ∑ i ∈ S, c i * generatorFunction (a i) t‖ ^ 2 := by
  let z := ∑ i ∈ S, c i * (a i : ℂ)
  let e := fun t : ℝ => ‖1 - ∑ i ∈ S, c i * generatorFunction (a i) t‖ ^ 2
  have hmem : MemLp (fun t : ℝ => ∑ i ∈ S, c i * generatorFunction (a i) t) 2 intervalMeasure := by
    apply memLp_finsetSum
    intro i hi
    exact (generatorFunction_memLp (a i)).const_smul (c i)
  have hm := (memLp_const (1 : ℂ) (μ := intervalMeasure) (p := 2)).sub hmem
  have hInt : IntegrableOn e (Ioc 0 1) volume :=
    (memLp_two_iff_integrable_sq_norm hm.1).mp hm
  have hcell {t : ℝ} (ht : A < t) (n : ℤ) (hn : ⌊1 / t⌋ = n) :
      e t = ‖1 - z * n‖ ^ 2 := by
    apply congrArg (fun u : ℂ => ‖1-u‖^2)
    unfold z
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [generatorFunction, smallParameter_cell (ha i hi).1
      (lt_of_le_of_lt (ha i hi).2 ht) hn, Complex.ofReal_mul, Complex.ofReal_intCast, mul_assoc]
  have hcut {l r : ℝ} (hlr : l ≤ r) (v : ℝ) (he : ∀ t ∈ Ioc l r, e t = v) :
      (∫ t in Ioc l r, e t) = (r-l)*v := by
    rw [setIntegral_congr_fun measurableSet_Ioc he, setIntegral_const,
      Real.volume_real_Ioc_of_le hlr]
    simp
  have h1 : (∫ t in Ioc (1/2 : ℝ) 1, e t) = (1/2)*‖1-z‖ ^ 2 := by
    rw [show (1/2 : ℝ) * ‖1-z‖^2 = (1-1/2) * ‖1-z‖^2 by ring]
    apply hcut (by norm_num)
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have h := hcell (lt_of_le_of_lt hu ht.1) 1 (Int.floor_eq_iff.mpr
      ⟨by push_cast; exact (le_div_iff₀ ht0).mpr (by linarith [ht.2]),
       by push_cast; exact (div_lt_iff₀ ht0).mpr (by linarith [ht.1])⟩)
    simpa using h
  have h2 : (∫ t in Ioc A (1/2 : ℝ), e t) = (1/2-A)*‖1-z*2‖ ^ 2 := by
    apply hcut hu
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have h := hcell ht.1 2 (Int.floor_eq_iff.mpr
      ⟨by push_cast; exact (le_div_iff₀ ht0).mpr (by linarith [ht.2]),
       by push_cast; exact (div_lt_iff₀ ht0).mpr (by linarith [ht.1])⟩)
    simpa using h
  have hA : 0 ≤ A := by linarith
  have hhalf : (1/2 : ℝ) ≤ 1 := by norm_num
  have sub : Ioc A (1 : ℝ) ⊆ Ioc 0 1 := Ioc_subset_Ioc_left hA
  have hs := setIntegral_mono_set hInt (ae_of_all _ fun t => sq_nonneg _)
    (ae_of_all _ fun _ h => sub h)
  change (∫ t in Ioc A (1 : ℝ), e t) ≤ ∫ t in Ioc (0 : ℝ) 1, e t at hs
  rw [← Ioc_union_Ioc_eq_Ioc hu hhalf, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
    measurableSet_Ioc (hInt.mono_set (Ioc_subset_Ioc hA hhalf))
    (hInt.mono_set (Ioc_subset_Ioc_left (by norm_num))), h2, h1] at hs
  change _ ≤ ∫ t in Ioc (0 : ℝ) 1, e t
  apply le_trans _ hs
  let v : ℝ := 1/2-A
  have hv : 0 ≤ v := sub_nonneg.mpr hu
  have hd : 0 < 1+8*v := by positivity
  change v/(1+8*v) ≤ v*‖1-z*2‖^2 + (1/2)*‖1-z‖^2
  rw [div_le_iff₀ hd, Complex.sq_norm, Complex.sq_norm]
  simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  nlinarith [sq_nonneg ((1+8*v)*z.re-(1+4*v)),
    mul_nonneg (sq_nonneg z.im) (sq_nonneg (1+8*v))]

/-- Exact energy cost on the first N complete cells, with arbitrary coefficients.
This also gives an all-conductor bound on a finite mesh. -/
theorem smallParameter_prefix_error {ι : Type*} (S : Finset ι) (c : ι → ℂ) (a : ι → ℝ)
    (N : ℕ) (ha : ∀ i ∈ S, 0 ≤ a i ∧ a i ≤ 1 / (N+1 : ℝ)) :
    (∑ j ∈ Finset.range N, (1/(j+1 : ℝ) - 1/(j+2 : ℝ)) *
      ‖1 - (∑ i ∈ S, c i * (a i : ℂ)) * (j+1 : ℂ)‖ ^ 2) ≤
      ∫ t in Ioc (0 : ℝ) 1, ‖1 - ∑ i ∈ S, c i * generatorFunction (a i) t‖ ^ 2 := by
  let z := ∑ i ∈ S, c i * (a i : ℂ)
  let e := fun t : ℝ => ‖1 - ∑ i ∈ S, c i * generatorFunction (a i) t‖ ^ 2
  have hm := (memLp_const (1 : ℂ) (μ := intervalMeasure) (p := 2)).sub
    (memLp_finsetSum S (fun i _ => (generatorFunction_memLp (a i)).const_mul (c i)))
  have hi : IntegrableOn e (Ioc 0 1) volume := (memLp_two_iff_integrable_sq_norm hm.1).mp hm
  let u := fun j : ℕ => 1 / (j+1 : ℝ)
  have hu : Antitone u := fun i j h => by
    dsimp [u]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)
  have hpos (j) : 0 ≤ u j := by dsimp [u]; positivity
  have hzero : u 0 = 1 := by norm_num [u]
  have hid (k : ℕ) (hk : k ≤ N) :
      (∫ t in Ioc (u k) 1, e t) = ∑ j ∈ Finset.range k,
        (u j - u (j+1)) * ‖1 - z * (j+1 : ℂ)‖^2 := by
    induction k with
    | zero => simp [hzero]
    | succ k ih =>
      have hle := hu (Nat.le_succ k)
      have h1 : u k ≤ 1 := hzero ▸ hu (Nat.zero_le k)
      have sub : Ioc (u (k+1)) (u k) ⊆ Ioc 0 1 := Ioc_subset_Ioc (hpos _) h1
      have hcell : (∫ t in Ioc (u (k+1)) (u k), e t) =
          (u k-u (k+1))*‖1-z*(k+1 : ℂ)‖^2 := by
        have he (t : ℝ) (ht : t ∈ Ioc (u (k+1)) (u k)) : e t = ‖1-z*(k+1 : ℂ)‖^2 := by
          apply congrArg (fun x : ℂ => ‖1-x‖^2)
          dsimp [z]
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i hit
          have ht0 := lt_of_le_of_lt (hpos _) ht.1
          have hlo := (le_div_iff₀ (by positivity : (0:ℝ) < k+1)).mp ht.2
          have hhi := (div_lt_iff₀ (by positivity : (0:ℝ) < (k+1:ℕ)+1)).mp ht.1
          have hn : ⌊1/t⌋ = (k : ℤ)+1 := by
            apply Int.floor_eq_iff.mpr
            push_cast
            constructor
            · apply (le_div_iff₀ ht0).mpr
              linarith only [hlo]
            · apply (div_lt_iff₀ ht0).mpr
              push_cast at hhi
              linarith only [hhi]
          have h := smallParameter_cell (ha i hit).1
            (lt_of_le_of_lt ((ha i hit).2.trans (hu hk)) ht.1) hn
          simp [generatorFunction, h, mul_assoc]
        rw [setIntegral_congr_fun measurableSet_Ioc he, setIntegral_const,
          Real.volume_real_Ioc_of_le hle, smul_eq_mul]
      rw [← Ioc_union_Ioc_eq_Ioc hle h1, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
        measurableSet_Ioc (hi.mono_set sub) (hi.mono_set (Ioc_subset_Ioc_left (hpos _))),
        hcell, ih (Nat.le_of_succ_le hk), Finset.sum_range_succ, add_comm]
  have hs : (∫ t in Ioc (u N) 1, e t) ≤ ∫ t in Ioc (0 : ℝ) 1, e t :=
    setIntegral_mono_set hi (ae_of_all _ fun t => sq_nonneg _)
      (ae_of_all _ fun _ h => Ioc_subset_Ioc_left (hpos N) h)
  rw [hid N le_rfl] at hs
  norm_num [u, z, Nat.cast_add, add_assoc, e] at hs ⊢
  exact hs


/-- The harmonic sum H_(N+1)-1 appears as the first weighted moment of the cell floor. -/
def cellHarmonic (N : ℕ) : ℝ := ∑ j ∈ Finset.range N, 1/(j+2 : ℝ)

private theorem prefix_quadratic (N : ℕ) (z : ℂ) :
    (∑ j ∈ Finset.range N, (1/(j+1 : ℝ)-1/(j+2 : ℝ))*‖1-z*(j+1 : ℂ)‖^2) =
      (N : ℝ)/(N+1) - 2*cellHarmonic N*z.re + ((N : ℝ)-cellHarmonic N)*Complex.normSq z := by
  induction N with
  | zero => simp [cellHarmonic]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hh : cellHarmonic (n+1) = cellHarmonic n + 1/(n+2 : ℝ) := Finset.sum_range_succ ..
    rw [hh, Complex.sq_norm]
    simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Nat.cast_succ]
    field_simp [show (n : ℝ)+1 ≠ 0 by positivity, show (n : ℝ)+2 ≠ 0 by positivity,
      show (n : ℝ)+1+1 ≠ 0 by positivity]
    ring

/-- The least possible squared error on the first N reciprocal cells after
minimizing over the common complex scalar. Applies to every finite rational mesh
with all parameters at most 1/(N+1). -/
theorem smallParameter_harmonic_error {ι : Type*} (S : Finset ι) (c : ι → ℂ) (a : ι → ℝ)
    (N : ℕ) (hN : 0 < N) (ha : ∀ i ∈ S, 0 ≤ a i ∧ a i ≤ 1 / (N+1 : ℝ)) :
    (N : ℝ)/(N+1) - cellHarmonic N ^ 2 / ((N : ℝ)-cellHarmonic N) ≤
      ∫ t in Ioc (0 : ℝ) 1, ‖1 - ∑ i ∈ S, c i * generatorFunction (a i) t‖ ^ 2 := by
  have hg : cellHarmonic N ≤ N*(1/2 : ℝ) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range N, (1/2 : ℝ) :=
        Finset.sum_le_sum fun j _ => one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) j])
      _ = _ := by simp
  have hd : 0 < (N : ℝ)-cellHarmonic N := by
    have := Nat.cast_pos (α := ℝ).mpr hN
    linarith
  have h := smallParameter_prefix_error S c a N ha
  rw [prefix_quadratic] at h
  let z := ∑ i ∈ S, c i * (a i : ℂ)
  apply le_trans _ h
  change _ ≤ (N : ℝ)/(N+1)-2*cellHarmonic N*z.re+((N : ℝ)-cellHarmonic N)*Complex.normSq z
  have hs : cellHarmonic N ^ 2 / ((N : ℝ)-cellHarmonic N) ≥
      2*cellHarmonic N*z.re-((N : ℝ)-cellHarmonic N)*Complex.normSq z := by
    apply (le_div_iff₀ hd).mpr
    rw [Complex.normSq_apply]
    nlinarith [sq_nonneg (((N : ℝ)-cellHarmonic N)*z.re-cellHarmonic N),
      sq_nonneg (((N : ℝ)-cellHarmonic N)*z.im)]
  linarith

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.smallParameter_trial_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms smallParameter_trial_error

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.smallParameter_prefix_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms smallParameter_prefix_error

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.smallParameter_harmonic_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms smallParameter_harmonic_error

end RiemannResearch.RH.Burnol.ContinuousNyman

namespace RiemannResearch.RH.Burnol

/-- Every individual numerator is bounded away from zero at any fixed
abscissa to the left of one, uniformly in the ordinate. -/
theorem numerator_reverse_triangle {a : ℝ} (ha : 0 < a) (s : ℂ) :
    a ^ s.re - a ≤ ‖nymanNumerator a s‖ := by
  have h := norm_sub_norm_le ((a : ℂ)^s) (a : ℂ)
  simpa [nymanNumerator, norm_sub_rev ((a : ℂ)^s), Complex.norm_cpow_eq_rpow_re_of_pos ha,
    abs_of_pos ha] using h

/-- The analytic zero order of each individual symbol agrees with zeta on
the punctured half-plane Re(s)<1. No restriction on zero multiplicity. -/
theorem symbol_order_left_of_one {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {s : ℂ} (hs : s.re < 1) (hs0 : s ≠ 0) :
    analyticOrderAt (nymanMellinSymbol a) s = analyticOrderAt riemannZeta s := by
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have hpow : a < a ^ s.re := by
    rw [Real.rpow_def_of_pos ha]
    nth_rewrite 1 [← Real.exp_log ha]
    apply Real.exp_lt_exp.mpr
    nlinarith [mul_neg_of_neg_of_pos (Real.log_neg ha ha1) (sub_pos.mpr hs)]
  have hn : nymanNumerator a s ≠ 0 := norm_pos_iff.mp
    (lt_of_lt_of_le (sub_pos.mpr hpow) (numerator_reverse_triangle ha s))
  let u := fun z : ℂ => nymanNumerator a z / z
  have hu : AnalyticAt ℂ u s := by
    unfold u nymanNumerator
    simp_rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne')]
    exact (analyticAt_const.sub ((analyticAt_const.mul analyticAt_id).cexp)).div analyticAt_id hs0
  change analyticOrderAt (u * riemannZeta) s = _
  have hz : AnalyticAt ℂ riemannZeta s := by
    have hd : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
      fun z h => (differentiableAt_riemannZeta h).differentiableWithinAt
    exact hd.analyticAt (IsOpen.mem_nhds isOpen_compl_singleton hs1)
  rw [analyticOrderAt_mul hu hz,
    hu.analyticOrderAt_eq_zero.mpr (div_ne_zero hn hs0), zero_add]

/--
info: 'RiemannResearch.RH.Burnol.numerator_reverse_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms numerator_reverse_triangle

/--
info: 'RiemannResearch.RH.Burnol.symbol_order_left_of_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms symbol_order_left_of_one

end RiemannResearch.RH.Burnol
