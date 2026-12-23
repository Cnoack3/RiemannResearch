import RiemannResearch.Analysis.PrimePassageSqrtBand
import RiemannResearch.Analysis.SquaredAngularCoupling
import RiemannResearch.Analysis.PrimePhaseJacksonEnergy
import RiemannResearch.Analysis.PrimePhasePassageSchedules

/-!
# Cubic prime-phase transport at the exponential bandwidth

Source: RH/PrimePhaseEntropy.md. The factor 64 in the cutoff leaves slack
for a uniform exponential bound on the size of the signed frequency box.
-/

noncomputable section
open Filter Real
namespace RiemannResearch.Analysis.PrimePhasePassage
open PrimeOrbitCosine

def cubicDim (n : ℕ) := dimension n (n ^ 3)

def width (n : ℕ) := ⌊Real.exp (2 * (n : ℝ) / 3) / 64⌋₊

def rate (n : ℕ) := Real.exp (-4 * (n : ℝ) / 3)

theorem cubic_dim (n : ℕ) : (cubicDim n : ℝ) = 3 * (n : ℝ) ^ 4 := by
  unfold cubicDim dimension
  push_cast
  ring

theorem row_count_fifth {T : ℝ} (hx : 0 ≤ log (log T)) :
    (rowCount (1/5) T : ℝ) ^ 5 ≤ log (log T) := by
  have hh := Nat.floor_le (Real.rpow_nonneg hx (1/5 : ℝ))
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hh 5).trans_eq ?_
  rw [← Real.rpow_mul_natCast hx]
  norm_num

theorem width_estimate {n : ℕ} (hn : 192 ≤ (n : ℝ)) :
    0 < width n ∧ 1 / (width n : ℝ) ^ 2 ≤ 16384 * rate n ∧
      4 * (width n : ℝ) + 1 ≤ exp (2 * (n : ℝ) / 3 - 1) := by
  let x := 2 * (n : ℝ) / 3
  have hx : 128 ≤ exp x := by
    have := Real.add_one_le_exp x
    unfold x at *
    linarith
  have hu : (width n : ℝ) ≤ exp x / 64 := Nat.floor_le (by positivity)
  have hl : exp x / 64 < (width n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hw : 0 < (width n : ℝ) := by linarith
  refine ⟨by exact_mod_cast hw, ?_, ?_⟩
  · have hi : exp x ≤ 128 * (width n : ℝ) := by linarith
    rw [rate, show -4 * (n : ℝ) / 3 = -(x + x) by unfold x; ring,
      exp_neg, exp_add, ← sq]
    field_simp
    nlinarith only [pow_le_pow_left₀ (exp_pos x).le hi 2]
  · change _ ≤ exp (x - 1)
    rw [exp_sub, le_div_iff₀ (exp_pos _)]
    have he : exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    nlinarith only [hx, hu, he, mul_le_mul_of_nonneg_left he hw.le]

theorem mode_budget {T : ℝ} (hT : 1 < T) {n : ℕ} (hn : 192 ≤ (n : ℝ))
    (hx : (n : ℝ) ^ 5 ≤ log (log T)) :
    (4 * (width n : ℝ) + 1) ^ cubicDim n ≤ (log T) ^ 2 * (rate n) ^ 2 := by
  have hl := Real.log_pos hT
  refine (pow_le_pow_left₀ (by positivity) (width_estimate hn).2.2 (cubicDim n)).trans ?_
  have hs : (n : ℝ) ≤ (n : ℝ) ^ 4 :=
    le_self_pow₀ (by linarith) (by decide)
  rw [← exp_nat_mul, cubic_dim, rate, ← exp_nat_mul,
    show (log T) ^ 2 = exp (log (log T) + log (log T)) by rw [exp_add, exp_log hl, sq],
    ← exp_add, exp_le_exp]
  push_cast
  linarith only [hs,hx,hn]

theorem character_budget {T : ℝ} (hT : 1 < T) {n : ℕ} (hn : 192 ≤ (n : ℝ))
    (hx : (n : ℝ) ^ 5 ≤ log (log T)) :
    2 * (width n : ℝ) * (∑ p ∈ firstPrimes (cubicDim n), log p) ≤ sqrt (log T) := by
  obtain ⟨hc,hp⟩ := firstPrimes_spec (cubicDim n)
  have hsum : (∑ p ∈ firstPrimes (cubicDim n), log p) ≤ (cubicDim n : ℝ)^2 := by
    refine (Finset.sum_le_sum (fun p h => (hp p h).2)).trans_eq ?_
    simp [hc, sq]
  have hu : (width n : ℝ) ≤ exp (2 * (n : ℝ) / 3) / 64 := Nat.floor_le (by positivity)
  have hn' : (n : ℝ) ≤ exp n := by linarith [Real.add_one_le_exp n]
  have hs : 18 * (n : ℝ) ≤ (n : ℝ)^5 := by
    have h := pow_le_pow_left₀ (by norm_num) hn 4
    nlinarith only [hn, mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
  rw [cubic_dim]
  calc
    _ ≤ 2 * (exp (2 * (n : ℝ) / 3) / 64) * (3 * (exp n) ^ 4) ^ 2 := by gcongr
    _ = 18 / 64 * exp (2 * (n : ℝ) / 3 + (8:ℕ) * (n : ℝ)) := by
      rw [exp_add, exp_nat_mul]
      ring
    _ ≤ exp (2 * (n : ℝ) / 3 + (8:ℕ) * (n : ℝ)) :=
      mul_le_of_le_one_left (exp_pos _).le (by norm_num)
    _ ≤ sqrt (log T) := by
      apply Real.le_sqrt_of_sq_le
      rw [← exp_nat_mul, ← Real.le_log_iff_exp_le (Real.log_pos hT)]
      push_cast
      linarith

end RiemannResearch.Analysis.PrimePhasePassage

open MeasureTheory Filter Zeta23
open scoped NNReal
namespace RiemannResearch.Analysis.PrimePhasePassage
open PrimeOrbitCosine PrimeTorusHaar ActualZeroOrdinate ActualPrimeTorusFMZ
open TensorJackson DyadicAngularCoupling

/-- Wrapped angular distortion in radians, with no division by dimension. -/
def radiansSq {ι : Type*} [Fintype ι] (x y : Torus ι) : ℝ :=
  (2 * Real.pi)^2 * sqCost (x,y)

/-- The full finite coupling certificate, retaining the input index. -/
theorem jackson_plan {ι I : Type*} [Fintype ι] [Fintype I] [Nonempty I]
    [MeasurableSpace I] [DiscreteMeasurableSpace I]
    (a : I → Torus ι) {H : ℕ} (hH : 0 < H) {b d : ℝ} (hd : 0 < d)
    (hb : ∀ k ∈ nonzeroModes ι H, ‖empirical a k‖ ≤ b)
    (hE : (4 * (H : ℝ) + 1) ^ Fintype.card ι * b ^ 2 ≤ d ^ 2) :
    ∃ μ : Measure (I × Torus ι), IsProbabilityMeasure μ ∧
      μ.map Prod.fst = atomLaw Finset.univ (fun _ : I => (Fintype.card I : ℝ≥0)⁻¹) id ∧
      μ.map Prod.snd = haar ι ∧
      (∫ z, radiansSq (a z.1) z.2 ∂μ) ≤
        (2 * Real.pi)^2 * (Fintype.card ι * (1 / (H : ℝ)^2 + d / 4)) := by
  have hw : (∑ _i : I, (Fintype.card I : ℝ≥0)⁻¹) = 1 := by
    simpa only [Finset.card_univ] using equal_weights_sum (Finset.univ : Finset I)
      (by simp [Fintype.card_pos])
  obtain ⟨μ,hf,hs,hc⟩ := finite_atoms_sq Finset.univ
    (fun _ : I => (Fintype.card I : ℝ≥0)⁻¹) id a Measurable.of_discrete hw
    (kernel ι H) (kernel_nonneg hH) (kernel_mass ι hH)
  have hp : IsProbabilityMeasure μ := by
    constructor
    have h := congrArg (fun m : Measure (Torus ι) => m Set.univ) hs
    simpa [Measure.map_apply measurable_snd MeasurableSet.univ] using h
  refine ⟨μ,hp,hf,hs,?_⟩
  unfold radiansSq
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine hc.trans ?_
  have hL := mixture_l1 a H hd ((mixture_energy a hH hb).trans hE)
  refine (add_le_add (kernel_second ι hH) (mul_le_mul_of_nonneg_left hL
    (show 0 ≤ (Fintype.card ι : ℝ) / 4 by positivity))).trans_eq ?_
  ring

def actualAngles (T : ℝ) (P : Finset ℕ) (i : Copies T) : Torus P :=
  primeOrbit P (copyOrdinate T i)

theorem actual_empirical (T : ℝ) (P : Finset ℕ) (k : P → ℤ) :
    empirical (actualAngles T P) k =
      sampleFunctional P T (character k) / (Ncount 0 T : ℂ) := by
  rw [empirical, card_copies, sampleFunctional_apply, sum_eq_copies]
  rfl

/-- A single constant works at every sufficiently large real height.
The first marginal is uniform over analytic copies, even at a repeated ordinate. -/
theorem cubic_coupling :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ T : ℝ in atTop,
      let n := rowCount (1/5) T
      let P := firstPrimes (cubicDim n)
      letI : MeasurableSpace (Copies T) := ⊤
      ∃ μ : Measure (Copies T × Torus P), IsProbabilityMeasure μ ∧
        μ.map Prod.fst = atomLaw Finset.univ
          (fun _ : Copies T => (Ncount 0 T : ℝ≥0)⁻¹) id ∧
        μ.map Prod.snd = haar P ∧
        (∫ z, radiansSq (actualAngles T P z.1) z.2 ∂μ) ≤
          A * (cubicDim n : ℝ) * Real.exp (-4 * (n : ℝ) / 3) := by
  obtain ⟨C,hC,hchar⟩ := uniform_character
  refine ⟨(2 * Real.pi)^2 * (16384 + C / 4), by positivity, ?_⟩
  filter_upwards [hchar, eventually_count_ge_log, eventually_gt_atTop (1 : ℝ),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 0,
    (rowCount_tendsto (α := 1/5) (by norm_num)).eventually_ge_atTop 192]
    with T hcharT hcount hT hx hn
  let n := rowCount (1/5) T
  let P := firstPrimes (cubicDim n)
  letI : MeasurableSpace (Copies T) := ⊤
  letI : DiscreteMeasurableSpace (Copies T) := ⟨fun _ => trivial⟩
  have hL := Real.log_pos hT
  have hpos : 0 < T := by linarith
  have hN : 0 < (Ncount 0 T : ℝ) := lt_of_lt_of_le (by positivity) hcount
  letI : Nonempty (Copies T) := Fintype.card_pos_iff.mp (by
    rw [card_copies]
    exact_mod_cast hN)
  have hn' : 192 ≤ (n : ℝ) := by exact_mod_cast hn
  have hX : (n : ℝ)^5 ≤ Real.log (Real.log T) := row_count_fifth hx
  obtain ⟨hw,hwi,_⟩ := width_estimate hn'
  have hD : Fintype.card P = cubicDim n := (Fintype.card_coe P).trans (firstPrimes_spec _).1
  have hP : ∀ p ∈ P, p.Prime := fun p hp => ((firstPrimes_spec _).2 p hp).1
  have hb : ∀ k ∈ nonzeroModes P (width n),
      ‖empirical (actualAngles T P) k‖ ≤ C / Real.log T := by
    intro k hk
    obtain ⟨hk0,hk'⟩ := (mem_nonzeroModes _ _).mp hk
    rw [actual_empirical]
    apply hcharT P hP _ (character_budget hT hn' hX) k hk0
    intro p
    have hu : |k p| ≤ 2 * (width n : ℤ) := by have := hk' p; omega
    exact_mod_cast hu
  have hE : (4 * (width n : ℝ) + 1) ^ Fintype.card P * (C / Real.log T) ^ 2 ≤
      (C * rate n) ^ 2 := by
    rw [hD]
    refine (mul_le_mul_of_nonneg_right (mode_budget hT hn' hX) (sq_nonneg _)).trans_eq ?_
    field_simp
  obtain ⟨μ,hprob,hf,hs,hcost⟩ := jackson_plan (actualAngles T P) hw
    (by unfold rate; positivity : 0 < C * rate n) hb hE
  rw [card_copies] at hf
  refine ⟨μ,hprob,hf,hs,hcost.trans ?_⟩
  rw [hD]
  calc
    _ ≤ (2 * Real.pi)^2 * ((cubicDim n : ℝ) * (16384 * rate n + C * rate n / 4)) := by
      gcongr
    _ = _ := by unfold rate; ring

/--
info: 'RiemannResearch.Analysis.PrimePhasePassage.jackson_plan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms jackson_plan

/--
info: 'RiemannResearch.Analysis.PrimePhasePassage.cubic_coupling' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cubic_coupling

end RiemannResearch.Analysis.PrimePhasePassage
