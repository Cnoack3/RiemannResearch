import RiemannResearch.Analysis.ActualSelbergOne
import RiemannResearch.Analysis.FMZGeneralFrequencyAssembly
import RiemannResearch.Analysis.FMZRealBandContour
import RiemannResearch.Analysis.FZPrimeScale
import Lean.Util.CollectAxioms

/-!
# Compact Orbit — the global pair Fourier endpoint

The page's pair-phase endpoint uses a tail of order o(J⁻²).
Apply the one-point quadratic synthesis theorem on the squared weight
and squared bandwidth. We keep the self-pair subtraction before the limit.
The finite and infinite series statements both avoid RH. The latter uses
the proved slope-one Selberg density bound for horizontal transfer.
-/

noncomputable section
open Filter Zeta23 RiemannResearch.Fourier
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.GeneralFrequencyFMZ
open ActualZeroOrdinate

/-- At zero frequency the centered pair count is exactly zero.
Away from it only identical copies are deleted, retaining every height tie. -/
def orbitPair (T u : ℝ) : ℂ :=
  if u = 0 then 0 else distinctCopyDifferenceMode T u / (T : ℂ) ^ 2

def pairCoefficient (u : ℝ) : ℂ := mainMode u * star (mainMode u)

theorem orbitPair_eq (T u : ℝ) :
    orbitPair T u = ordinateMode T u * star (ordinateMode T u) -
      if u = 0 then 0 else (Ncount 0 T : ℂ) / (T : ℂ) ^ 2 := by
  by_cases hu : u = 0
  · simp [hu, orbitPair, ordinateMode, orient]
  rw [orbitPair, if_neg hu, if_neg hu, ordinateMode_eq, if_neg hu, sub_zero,
    distinctCopyDifferenceMode_eq, sub_div]
  simp [div_mul_div_comm, sq]

theorem orbitPair_limit (u : ℝ) :
    Tendsto (fun T => orbitPair T u) atTop (𝓝 (pairCoefficient u)) := by
  by_cases hu : u = 0
  · simp [hu, orbitPair, pairCoefficient, mainMode, orient]
  have h := ordinateMode_limit u
  simp only [ordinateMode_eq, if_neg hu, sub_zero] at h
  simpa only [orbitPair, if_neg hu, pairCoefficient] using
    distinctCopyDifferenceMode_div_sq_of_limit h

theorem finite_orbit_pairs {ι : Type*} (s : Finset ι) (a : ι → ℂ) (u : ι → ℝ) :
    Tendsto (fun T => ∑ i ∈ s, a i * orbitPair T (u i)) atTop
      (𝓝 (∑ i ∈ s, a i * pairCoefficient (u i))) :=
  tendsto_finsetSum _ fun i _ => (orbitPair_limit (u i)).const_mul (a i)

private theorem diagonal_small :
    Tendsto (fun T : ℝ => (Ncount 0 T : ℂ) / (T : ℂ) ^ 2) atTop (𝓝 0) := by
  have h := ordinateMode_limit 1
  have hd := (h.mul h.star).sub (orbitPair_limit 1)
  simp only [pairCoefficient, sub_self, orbitPair_eq, if_neg (one_ne_zero : (1:ℝ) ≠ 0),
    sub_sub_cancel] at hd
  exact hd

theorem orbitPair_norm (T u : ℝ) :
    ‖orbitPair T u‖ ≤ ‖ordinateSum T |u| / (T : ℂ)‖ ^ 2 +
      ‖(Ncount 0 T : ℂ) / (T : ℂ) ^ 2‖ := by
  by_cases hu : u = 0
  · rw [orbitPair, if_pos hu, norm_zero]
    positivity
  have hw : ‖ordinateMode T u‖ ≤ ‖ordinateSum T |u| / (T : ℂ)‖ := by
    unfold ordinateMode orient
    split_ifs <;> simp
  rw [orbitPair_eq, if_neg hu]
  refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
  rw [norm_mul, norm_star, ← sq]
  exact pow_le_pow_left₀ (norm_nonneg _) hw 2

/-- A second-order weak tail is precisely the first-order weak tail
for squared weights. -/
theorem square_weight_tail {ι : Type*} (a : ι → ℂ) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (ht : Tendsto (fun x : ℝ => x ^ 2 * modeTail a w x) atTop (𝓝 0)) :
    Tendsto (fun x : ℝ => x * modeTail a (fun i => w i ^ 2) x) atTop (𝓝 0) := by
  apply (ht.comp Real.tendsto_sqrt_atTop).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  simp only [Function.comp_apply, Real.sq_sqrt hx, modeTail]
  congr 1
  apply tsum_congr
  intro i
  simp only [Real.sqrt_lt hx (hw i)]

theorem orbit_pairs_of_square_tail {ι : Type*}
    (a : ι → ℂ) (w u : ι → ℝ)
    {A M : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M) (hw : ∀ i, 0 ≤ w i)
    (ha : Summable fun i => ‖a i‖)
    (ht : Tendsto (fun x : ℝ => x ^ 2 * modeTail a w x) atTop (𝓝 0))
    (hu : ∀ i, a i ≠ 0 → |u i| ≤ M * w i)
    (hfloor : ∀ i, a i ≠ 0 → u i ≠ 0 → Real.exp (-(A * (1 + w i))) ≤ |u i|) :
    Tendsto (fun T => ∑' i, a i * orbitPair T (u i)) atTop
      (𝓝 (∑' i, a i * pairCoefficient (u i))) := by
  classical
  let v := fun i => if a i = 0 then (0 : ℝ) else u i
  let B := 8 * (1 + A + M)
  have hB : 0 < B := by unfold B; positivity
  let J := fun T => Real.log T / B
  have hJ : Tendsto J atTop atTop := Real.tendsto_log_atTop.atTop_div_const hB
  obtain ⟨C,hC,hland⟩ := realLandauBand_unconditional
  obtain ⟨N,hN,hcount⟩ := exists_normalized_ordinate_bound
  obtain ⟨D,hD,hdense⟩ := eventually_ordinate_landau_error_of_uniform_density_width
    1 (1 / 2) (by norm_num) (by norm_num) uniformSelbergDensity_one
  let K := 2 * C ^ 2 + 2 * (D * M ^ 2) ^ 2 + (N * B) ^ 2 + 1
  have hK : 0 ≤ K := by unfold K; positivity
  have hband : ∀ᶠ T : ℝ in atTop, ∀ i,
      (w i ^ 2 ≤ J T ^ 2 → ‖orbitPair T (v i)‖ ≤ K * (1 + (w i ^ 2) ^ 2 / J T ^ 2)) ∧
      ‖orbitPair T (v i)‖ ≤ K * J T ^ 2 := by
    filter_upwards [hland, hdense, eventually_ge_atTop (9:ℝ), hJ.eventually_ge_atTop 1,
      Real.tendsto_log_atTop.eventually_ge_atTop (8 * A),
      diagonal_small.norm.eventually_le_const (by simp : ‖(0:ℂ)‖ < 1)] with T hl hdensity h₉ hj hLA hd
    have hjp : 0 < J T := by linarith
    have hJL : J T * B = Real.log T := div_mul_cancel₀ _ hB.ne'
    intro i
    constructor
    · intro hi
      by_cases hv : v i = 0
      · rw [orbitPair, if_pos hv, norm_zero]
        positivity
      have hact : a i ≠ 0 := fun hh => hv (by simp [v, hh])
      have hvu : v i = u i := if_neg hact
      have ht' : w i ≤ J T := by nlinarith [hw i]
      have hb (X : ℝ) (hx : 0 ≤ X) (hx' : X ≤ B / 8) : X * w i ≤ Real.log T / 8 := by
        linarith only [mul_le_mul_of_nonneg_left ht' hx, mul_le_mul_of_nonneg_right hx' hjp.le, hJL]
      have hmJ := hb M hM (by unfold B; linarith)
      have hAJ := hb A hA (by unfold B; linarith)
      have hhi := (hu i hact).trans hmJ
      have hlo := (Real.exp_le_exp.mpr (by linarith only [hAJ,hLA] :
        -(Real.log T) / 4 ≤ -(A * (1 + w i)))).trans (hfloor i hact (hvu ▸ hv))
      have herr := hdensity |u i| (by rw [abs_abs]; linarith [Real.log_pos (by linarith : 1 < T)])
      have hJL' : J T ≤ Real.log T := by
        have hB1 : 1 ≤ B := by unfold B; linarith
        linarith only [mul_le_mul_of_nonneg_left hB1 hjp.le, hJL]
      let y := w i ^ 2 / J T
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (hu i hact) 2
      have hdiv := div_le_div₀ (sq_nonneg _) hsq hjp hJL'
      have hz : ‖ordinateSum T |u i| / (T : ℂ)‖ ≤ D * M ^ 2 * y + C := by
        calc
          _ = ‖(ordinateSum T |u i| - landauSum T |u i|) / (T : ℂ) +
              landauSum T |u i| / (T : ℂ)‖ := by congr 1; ring
          _ ≤ D * |u i| ^ 2 / Real.log T + C :=
            (norm_add_le _ _).trans (add_le_add herr (hl _ hlo hhi))
          _ = D * (|u i| ^ 2 / Real.log T) + C := by ring
          _ ≤ D * ((M * w i) ^ 2 / J T) + C :=
            add_le_add (mul_le_mul_of_nonneg_left hdiv hD) le_rfl
          _ = _ := by unfold y; ring
      rw [hvu, ← div_pow]
      refine (orbitPair_norm T (u i)).trans ?_
      have h1 : 2 * C ^ 2 + 1 ≤ K := by
        unfold K
        linarith [sq_nonneg (D * M ^ 2), sq_nonneg (N * B)]
      have h2 : 2 * (D * M ^ 2) ^ 2 ≤ K := by
        unfold K
        linarith [sq_nonneg C, sq_nonneg (N * B)]
      calc
        _ ≤ (D * M ^ 2 * y + C) ^ 2 + 1 :=
          add_le_add (pow_le_pow_left₀ (norm_nonneg _) hz 2) hd
        _ ≤ K * (1 + y ^ 2) := by
          linarith only [sq_nonneg (D * M ^ 2 * y - C), h1,
            mul_le_mul_of_nonneg_right h2 (sq_nonneg y)]
    · refine (orbitPair_norm T (v i)).trans ?_
      have hn : ‖ordinateSum T |v i| / (T : ℂ)‖ ≤ N * B * J T := by
        refine (hcount T _ h₉).trans_eq ?_
        rw [← hJL]; ring
      calc
        _ ≤ (N * B * J T) ^ 2 + 1 := add_le_add (pow_le_pow_left₀ (norm_nonneg _) hn 2) hd
        _ ≤ _ := by
          unfold K
          linarith only [sq_nonneg (C * J T), sq_nonneg (D * M ^ 2 * J T),
            mul_le_mul_of_nonneg_left hj hjp.le, hj]
  have hs := synthesis_of_quadratic_band a (fun i => w i ^ 2)
    (fun T i => orbitPair T (v i)) (fun i => pairCoefficient (v i)) (fun T => J T ^ 2)
    ha (fun i => sq_nonneg _) (square_weight_tail a w hw ht)
    ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hJ) hK
    (fun i => orbitPair_limit _) hband
  have hv (f : ℝ → ℂ) : (∑' i, a i * f (v i)) = ∑' i, a i * f (u i) := by
    apply tsum_congr
    intro i
    by_cases h : a i = 0 <;> simp [v, h]
  simp_rw [hv] at hs
  exact hs

end RiemannResearch.Analysis.GeneralFrequencyFMZ

namespace RiemannResearch.Analysis.FZInterval
open GeneralFrequencyFMZ

/-- The centered coefficient is even. -/
theorem pairCoefficient_even (u : ℝ) : pairCoefficient (-u) = pairCoefficient u := by
  unfold pairCoefficient mainMode orient
  rcases lt_trichotomy u 0 with hn | rfl | hp
  · simp [hn.ne, neg_pos.mpr hn, not_lt.mpr hn.le]
  · simp
  · simp [hp, hp.ne', not_lt.mpr (neg_nonpos.mpr hp.le)]

/-- Resonant Poisson coefficients. The ratio of successive harmonics
is the square of the one-point radius. -/
theorem pairCoefficient_multiple {p a q j : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hq : 0 < q) (hj : 0 < j) :
    pairCoefficient (omega (scale p a q) ((j : ℤ) * q)) =
      (((Real.pi * q * amplitude p q) ^ 2 * (radius p a ^ 2) ^ j : ℝ) : ℂ) := by
  have h := main_mul hp ha hq hj
  rw [neg_eq_iff_eq_neg] at h
  rw [pairCoefficient, h, star_neg, Complex.star_def, Complex.conj_ofReal, neg_mul_neg]
  rw [← Complex.ofReal_mul, ← sq, mul_pow, ← pow_mul, ← pow_mul, mul_comm j 2]

theorem pairCoefficient_miss {p a q n : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hq : 0 < q) (hc : a.Coprime q) (hn : 0 < n) (hm : ¬ q ∣ n) :
    pairCoefficient (omega (scale p a q) n) = 0 := by
  obtain ⟨hr,hl⟩ := radius_mem hp ha
  have h := mode_pos hp ha hq hc hn
  rw [resonant, bias_mode_miss hr hl _ hq hn hm, mul_zero] at h
  have hz := neg_eq_zero.mp h.symm
  rw [pairCoefficient, hz, zero_mul]

theorem flat_pair_polynomial {α : ℝ} (ha : 0 < α) (hn : Nonresonant α)
    (s : Finset ℤ) (a : ℤ → ℂ) :
    Tendsto (fun T => ∑ n ∈ s, a n * orbitPair T (omega α n)) atTop (𝓝 0) := by
  have hz (n : ℤ) : pairCoefficient (omega α n) = 0 := by
    by_cases h : n = 0
    · simp [h, omega, pairCoefficient, mainMode, orient]
    have hh := (flat_profile ha hn).modes n h
    simp [pair] at hh
    simp [pairCoefficient, hh]
  simpa only [hz, mul_zero, Finset.sum_const_zero] using finite_orbit_pairs s a (omega α)


open Lean in
run_cmd do
  for decl in [``orbitPair_limit,
               ``finite_orbit_pairs,
               ``orbit_pairs_of_square_tail,
               ``pairCoefficient_multiple,
               ``pairCoefficient_miss,
               ``flat_pair_polynomial] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end RiemannResearch.Analysis.FZInterval
