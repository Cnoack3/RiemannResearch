import RiemannResearch.Analysis.FMZDistinctLimit
import RiemannResearch.Analysis.FMZDistinctComparison
import RiemannResearch.Analysis.FMZSievedBands
import RiemannResearch.Analysis.FMZBandLagTransfer
import Mathlib.Analysis.Real.Sqrt

/-!
# Absolute lag-two recovery from the existing sieved FMZBands.reading

The same masked `FMZBands.reading` as in FMZBandReconstruction is used. The sharper
estimate and sparse-noise limit are supplied by the existing sieved Landau
development; no simplicity or pair-correlation hypothesis is added.
-/

set_option autoImplicit false

noncomputable section
open Zeta23 Filter Finset
open scoped Topology

namespace RiemannResearch.Analysis.FMZSampling
open FMZBands PrimeWordSampling

/-- The raw masked prefix pair statistic has the existing sparse-noise budget
at the square cutoff, before subtracting any equal-height diagonal. -/
theorem raw_pair_square_bound (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      |pairMoment (FMZBands.reading ((X : ℝ) ^ 2)) (block X) -
          (twinCount (block X) : ℝ)| ≤
        noise X (discrepancy X ((X : ℝ) ^ 2) C) := by
  obtain ⟨C, hC, h⟩ := sieved_reading rh
  refine ⟨C, hC, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,
    eventually_ge_atTop 3,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (1 : ℝ))] with X hX hx hlg
  have hr : (3 : ℝ) ≤ X := by exact_mod_cast hx
  have hx0 : 0 < (X : ℝ) := by linarith
  have ht : 9 ≤ (X : ℝ) ^ 2 := by nlinarith
  have ht0 : 0 < (X : ℝ) ^ 2 := by positivity
  have hT : Real.log ((X : ℝ) ^ 2 + 3) ≤ 4 * Real.log X := by
    calc
      _ ≤ Real.log ((X : ℝ) ^ 4) :=
        Real.log_le_log (by positivity)
          (by nlinarith [sq_nonneg ((X : ℝ) ^ 2 - 1)])
      _ = _ := by rw [Real.log_pow]; norm_num
  have hlog : 0 ≤ Real.log (Real.log (3 * X)) :=
    Real.log_nonneg (hlg.trans (Real.log_le_log hx0 (by linarith)))
  have he (n : ℕ) (hn : X ≤ n) (hn' : n ≤ 3 * X) :
      |FMZBands.reading ((X : ℝ) ^ 2) n - primeBit n| ≤
        discrepancy X ((X : ℝ) ^ 2) C := by
    have hz := hX ((X : ℝ) ^ 2) (.inr ht) hT n
      (by exact_mod_cast hn) (by exact_mod_cast hn')
    rw [← mul_sub, abs_mul, abs_of_pos ht0, mul_comm ((X : ℝ) ^ 2)] at hz
    exact (le_div_iff₀ ht0).mpr hz
  have hs : |pairMoment (FMZBands.reading ((X : ℝ) ^ 2)) (block X) -
      (twinCount (block X) : ℝ)| ≤
        discrepancy X ((X : ℝ) ^ 2) C *
          (∑ n ∈ block X, (primeBit n + primeBit (n + 2))) +
        ((block X).card : ℝ) * (discrepancy X ((X : ℝ) ^ 2) C) ^ 2 := by
    apply sparseError
    intro n hn
    obtain ⟨a, b⟩ := mem_Ioc.mp hn
    exact ⟨he n (by omega) (by omega), he (n + 2) (by omega) (by omega)⟩
  exact hs.trans (sparse_noise (by omega : 2 ≤ X)
    (e := discrepancy X ((X : ℝ) ^ 2) C) (by unfold discrepancy; positivity))

/-- Absolute error tends to zero for the raw masked pair statistic itself.
No simplicity, pair correlation, diagonal correction, or new provider. -/
theorem raw_pair_square_recovery (rh : RiemannHypothesis) :
    Tendsto (fun X : ℕ => pairMoment (FMZBands.reading ((X : ℝ) ^ 2)) (block X) -
      (twinCount (block X) : ℝ)) atTop (𝓝 0) := by
  obtain ⟨C, _, he⟩ := raw_pair_square_bound rh
  refine squeeze_zero_norm' ?_ (noise_zero C)
  filter_upwards [he] with X hX
  simpa only [Real.norm_eq_abs] using hX

end RiemannResearch.Analysis.FMZSampling

noncomputable section
open Zeta23 Filter Finset
open scoped Topology

namespace RiemannResearch.Analysis.FMZBands
open PrimeWordSampling FMZSampling

def fullPrefixStarts (N : ℕ) : Finset ℕ := Icc 2 (N - 2)

def roughSquareError (C : ℝ) (N : ℕ) : ℝ :=
  C * Real.log (N : ℝ) / (N : ℝ)

def smallPrefixSqrtBudget (C : ℝ) (N : ℕ) : ℝ :=
  2 * (Nat.sqrt N : ℝ) * roughSquareError C N +
    (N : ℝ) * (roughSquareError C N) ^ 2

/-- Above the natural square root, the existing sieved estimate applies at
the site's own scale even though the common height is the full cutoff squared. -/
theorem full_prefix_reading_bounds (rh : RiemannHypothesis) :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ n : ℕ, 1 < n → n ≤ N →
        |FMZBands.reading ((N : ℝ) ^ 2) n - primeBit n| ≤ roughSquareError C₀ N ∧
        (Nat.sqrt N < n →
          |FMZBands.reading ((N : ℝ) ^ 2) n - primeBit n| ≤
            discrepancy N ((N : ℝ) ^ 2) C₁) := by
  obtain ⟨C₀, hC₀, hrough⟩ := reading_bound rh
  obtain ⟨C₁, hC₁, hsharp⟩ := sieved_reading rh
  obtain ⟨U, hU⟩ := eventually_atTop.1 hsharp
  let B : ℕ := max 3 (Nat.ceil U)
  refine ⟨C₀, C₁, hC₀, hC₁, ?_⟩
  filter_upwards [eventually_ge_atTop (max 3 (B ^ 2))] with N hN
  intro n hn hnN
  have hNge : 3 ≤ N := (le_max_left 3 (B ^ 2)).trans hN
  have hBs : B ≤ Nat.sqrt N :=
    Nat.le_sqrt'.mpr ((le_max_right 3 (B ^ 2)).trans hN)
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hNge
  have hT : 9 ≤ (N : ℝ) ^ 2 := by nlinarith
  have hT0 : 0 < (N : ℝ) ^ 2 := by positivity
  constructor
  · have h := hrough (N : ℝ) ((N : ℝ) ^ 2)
      (.inr (by linarith)) le_rfl (by linarith) n hn (by exact_mod_cast hnN)
    rw [← mul_sub, abs_mul, abs_of_pos hT0] at h
    change |FMZBands.reading ((N : ℝ) ^ 2) n - primeBit n| ≤
      C₀ * Real.log (N : ℝ) / (N : ℝ)
    apply (le_div_iff₀ hN0).mpr
    by_contra hh
    have hm := mul_lt_mul_of_pos_right (lt_of_not_ge hh) hN0
    nlinarith only [h, hm]
  · intro hlarge
    have hBn : B ≤ n := hBs.trans hlarge.le
    have hn3 : 3 ≤ n := (le_max_left 3 (Nat.ceil U)).trans hBn
    have hn3r : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hn0 : 0 < (n : ℝ) := by linarith
    have hUn : U ≤ (n : ℝ) :=
      (Nat.le_ceil U).trans (by exact_mod_cast
        (le_max_right 3 (Nat.ceil U)).trans hBn)
    have hlogn : 1 ≤ Real.log (n : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have hheight : Real.log ((N : ℝ) ^ 2 + 3) ≤ 4 * Real.log (n : ℝ) := by
      have hnsqNat : N + 1 ≤ n ^ 2 := Nat.succ_le_of_lt (Nat.sqrt_lt'.mp hlarge)
      have hnsq : (N : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by exact_mod_cast hnsqNat
      have hp := pow_le_pow_left₀ (show 0 ≤ (N : ℝ) + 1 by positivity) hnsq 2
      have hpoly : (N : ℝ) ^ 2 + 3 ≤ (n : ℝ) ^ 4 := by
        nlinarith only [hp, hNr]
      have ht := Real.log_le_log (by positivity : 0 < (N : ℝ) ^ 2 + 3) hpoly
      simpa only [Real.log_pow, Nat.cast_ofNat] using ht
    have hs := hU (n : ℝ) hUn ((N : ℝ) ^ 2) (.inr hT) hheight
      n le_rfl (by linarith)
    have hln3 : 1 ≤ Real.log (3 * (n : ℝ)) :=
      hlogn.trans (Real.log_le_log hn0 (by linarith))
    have hRn : 0 ≤ 1 + Real.log (Real.log (3 * (n : ℝ))) := by
      linarith [Real.log_nonneg hln3]
    have hloglog : Real.log (Real.log (3 * (n : ℝ))) ≤
        Real.log (Real.log (3 * (N : ℝ))) :=
      Real.log_le_log (by linarith)
        (Real.log_le_log (by positivity)
          (by exact_mod_cast Nat.mul_le_mul_left 3 hnN))
    have hnum : (n : ℝ) * (1 + Real.log (Real.log (3 * (n : ℝ)))) ≤
        (N : ℝ) * (1 + Real.log (Real.log (3 * (N : ℝ)))) :=
      mul_le_mul (by exact_mod_cast hnN) (add_le_add (le_refl 1) hloglog)
        hRn (Nat.cast_nonneg N)
    rw [← mul_sub, abs_mul, abs_of_pos hT0] at hs
    change |FMZBands.reading ((N : ℝ) ^ 2) n - primeBit n| ≤
      C₁ * N * (1 + Real.log (Real.log (3 * N))) / (N : ℝ) ^ 2
    apply (le_div_iff₀ hT0).mpr
    nlinarith only [hs, mul_le_mul_of_nonneg_left hnum hC₁.le]

private theorem log_div_sqrt_zero :
    Tendsto (fun N : ℕ => Real.log (N : ℝ) / Real.sqrt (N : ℝ)) atTop (𝓝 0) := by
  have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul 2
  rw [mul_zero] at h
  apply h.congr'
  exact Eventually.of_forall fun N => by
    simp only [Function.comp_apply, id_eq, Real.log_sqrt (Nat.cast_nonneg N)]
    ring

/-- Quantitative small-frequency budget; this is O(log N / sqrt N). -/
theorem smallPrefixSqrtBudget_le {C : ℝ} (hC : 0 ≤ C) {N : ℕ} (hN : 1 ≤ N) :
    smallPrefixSqrtBudget C N ≤
      2 * C * (Real.log (N : ℝ) / Real.sqrt (N : ℝ)) +
        C ^ 2 * (Real.log (N : ℝ) / Real.sqrt (N : ℝ)) ^ 2 := by
  let x : ℝ := N
  let r := Real.sqrt x
  let L := Real.log x
  have hx0 : 0 < x := by
    change (0 : ℝ) < (N : ℝ)
    exact_mod_cast (show 0 < N by omega)
  have hr0 : 0 < r := Real.sqrt_pos_of_pos hx0
  have hr2 : r ^ 2 = x := Real.sq_sqrt hx0.le
  have hL : 0 ≤ L := Real.log_nonneg (by
    change (1 : ℝ) ≤ (N : ℝ)
    exact_mod_cast hN)
  have he : 0 ≤ C * L / x := by positivity
  have hroot : (Nat.sqrt N : ℝ) ≤ r := Real.nat_sqrt_le_real_sqrt
  have hm := mul_le_mul_of_nonneg_right hroot (show 0 ≤ 2 * (C * L / x) by positivity)
  have hs : 2 * (Nat.sqrt N : ℝ) * (C * L / x) ≤ 2 * r * (C * L / x) := by
    nlinarith only [hm]
  have hid : 2 * r * (C * L / x) + x * (C * L / x) ^ 2 =
      2 * C * (L / r) + C ^ 2 * (L / r) ^ 2 := by
    rw [← hr2]
    field_simp [hr0.ne']
  change 2 * (Nat.sqrt N : ℝ) * (C * L / x) + x * (C * L / x) ^ 2 ≤ _
  exact (add_le_add hs (le_refl (x * (C * L / x) ^ 2))).trans_eq hid

theorem smallPrefixSqrtBudget_zero {C : ℝ} (hC : 0 ≤ C) :
    Tendsto (smallPrefixSqrtBudget C) atTop (𝓝 0) := by
  have h := (log_div_sqrt_zero.const_mul (2 * C)).add
    ((log_div_sqrt_zero.pow 2).const_mul (C ^ 2))
  norm_num only [zero_pow, mul_zero, zero_add] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hx0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hL : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ smallPrefixSqrtBudget C N by
    unfold smallPrefixSqrtBudget roughSquareError; positivity)]
  exact smallPrefixSqrtBudget_le hC hN

/-- Full prefix, all natural cutoffs, exact same raw FMZBands.reading at height N^2.
The mixed finite error is controlled by the small-root budget and existing noise. -/
theorem full_prefix_square_bound (rh : RiemannHypothesis) :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ ∀ᶠ N : ℕ in atTop,
      |pairMoment (FMZBands.reading ((N : ℝ) ^ 2)) (fullPrefixStarts N) -
          (twinCount (fullPrefixStarts N) : ℝ)| ≤
        smallPrefixSqrtBudget C₀ N + noise N (discrepancy N ((N : ℝ) ^ 2) C₁) := by
  obtain ⟨C₀, C₁, hC₀, hC₁, hread⟩ := full_prefix_reading_bounds rh
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨C₀, C₁, hC₀, hC₁, ?_⟩
  filter_upwards [hread, eventually_prime_count_upper (Real.log 4) hlog4,
    eventually_ge_atTop 3,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (1 : ℝ))] with N hr hpi hNge hLN
  let I := fullPrefixStarts N
  let e₀ := roughSquareError C₀ N
  let e₁ := discrepancy N ((N : ℝ) ^ 2) C₁
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  change 1 ≤ Real.log (N : ℝ) at hLN
  have hlogN : 0 < Real.log (N : ℝ) := by linarith
  have hLL : 0 ≤ Real.log (Real.log (3 * (N : ℝ))) :=
    Real.log_nonneg (hLN.trans (Real.log_le_log hN0 (by linarith)))
  have he₀ : 0 ≤ e₀ := by unfold e₀ roughSquareError; positivity
  have he₁ : 0 ≤ e₁ := by unfold e₁ discrepancy; positivity
  have hI : ∀ n ∈ I, 1 < n ∧ n + 2 ≤ N := by
    intro n hn
    obtain ⟨a, b⟩ := mem_Icc.mp hn
    omega
  have hP₀ : (∑ n ∈ I, primeBit n) ≤ (N.primeCounting : ℝ) := by
    rw [← prime_interval_card N]
    exact primeBit_injective_mass I (Icc 2 N) (fun n => n)
      (fun _ _ he => he) (fun n hn =>
        mem_Icc.mpr ⟨by have := (hI n hn).1; omega,
          by have := (hI n hn).2; omega⟩)
  have hP₂ : (∑ n ∈ I, primeBit (n + 2)) ≤ (N.primeCounting : ℝ) := by
    rw [← prime_interval_card N]
    exact primeBit_injective_mass I (Icc 2 N) (fun n => n + 2)
      (fun _ _ he => Nat.add_right_cancel he) (fun n hn =>
        mem_Icc.mpr ⟨by omega, (hI n hn).2⟩)
  have hrough : ∀ n ∈ I,
      |FMZBands.reading ((N : ℝ) ^ 2) n - primeBit n| ≤ e₀ ∧
      |FMZBands.reading ((N : ℝ) ^ 2) (n + 2) - primeBit (n + 2)| ≤ e₀ := by
    intro n hn
    obtain ⟨a, b⟩ := hI n hn
    exact ⟨(hr n a (by omega)).1, (hr (n + 2) (by omega) b).1⟩
  have hsharp : ∀ n ∈ I, Nat.sqrt N < n →
      |FMZBands.reading ((N : ℝ) ^ 2) n - primeBit n| ≤ e₁ ∧
      |FMZBands.reading ((N : ℝ) ^ 2) (n + 2) - primeBit (n + 2)| ≤ e₁ := by
    intro n hn hl
    obtain ⟨a, b⟩ := hI n hn
    exact ⟨(hr n a (by omega)).2 hl, (hr (n + 2) (by omega) b).2 (by omega)⟩
  have hmix := mixed_sparse_pairMoment_error
    (FMZBands.reading ((N : ℝ) ^ 2)) I (Nat.sqrt N) N (N.primeCounting : ℝ) e₀ e₁
    he₀ he₁ hI hP₀ hP₂ hrough hsharp
  have hPm : (N.primeCounting : ℝ) ≤
      Real.log 4 * (3 * (N : ℝ)) / Real.log N := by
    refine hpi.trans (div_le_div_of_nonneg_right ?_ hlogN.le)
    nlinarith only [mul_nonneg hlog4.le hN0.le]
  have hlinear : 2 * (N.primeCounting : ℝ) * e₁ ≤ noise N e₁ := by
    have hl := mul_le_mul_of_nonneg_right hPm (show 0 ≤ 2 * e₁ by positivity)
    have hq : 0 ≤ (N : ℝ) * e₁ ^ 2 := by positivity
    unfold noise
    nlinarith only [hl, hq]
  change |pairMoment (FMZBands.reading ((N : ℝ) ^ 2)) I - (twinCount I : ℝ)| ≤
    (2 * (Nat.sqrt N : ℝ) * e₀ + (N : ℝ) * e₀ ^ 2) + noise N e₁
  linarith

/-- Vanishing absolute error at every square cutoff for the full raw prefix. -/
theorem full_prefix_square_recovery (rh : RiemannHypothesis) :
    Tendsto (fun N : ℕ =>
      pairMoment (FMZBands.reading ((N : ℝ) ^ 2)) (fullPrefixStarts N) -
        (twinCount (fullPrefixStarts N) : ℝ)) atTop (𝓝 0) := by
  obtain ⟨C₀, C₁, hC₀, _, he⟩ := full_prefix_square_bound rh
  have htotal := (smallPrefixSqrtBudget_zero hC₀.le).add (noise_zero C₁)
  rw [zero_add] at htotal
  refine squeeze_zero_norm' ?_ htotal
  filter_upwards [he] with N hN
  simpa only [Real.norm_eq_abs] using hN

end RiemannResearch.Analysis.FMZBands

noncomputable section
open Finset MeasureTheory Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.FMZBands
open PrimeWordSampling
local notation "μ" => (@AddCircle.haarAddCircle 1 inferInstance)

/-- Actual full-prefix reconstruction, uniform over a frequency-dependent
balanced family. The width hypothesis is exactly X^(3/2) log X / D -> 0. -/
theorem balanced_lag_square_recovery (rh : RiemannHypothesis)
    (D : ℕ → ℝ) (K : ℕ → ℕ)
    (w : (X : ℕ) → AddCircle (1 : ℝ) → Fin (K X) → Fin (K X) → ℝ)
    (hwidth : Tendsto
      (fun X : ℕ => (X : ℝ) * Real.sqrt X * Real.log X / D X) atTop (𝓝 0))
    (hheight : ∀ᶠ X : ℕ in atTop,
      1 < D X ∧ 0 < K X ∧ (K X : ℝ) * D X = (X : ℝ) ^ 2)
    (hbalanced : ∀ X x, Balanced (fun _ : Fin (K X) => (K X : ℝ)⁻¹) (w X x))
    (hint : ∀ X, Integrable
      (fun x => fourier (-2) x * (bandField X (D X) (K X) (w X) x : ℂ)) μ) :
    Tendsto (fun X : ℕ => bandLagTwo X (D X) (K X) (w X) -
      ((twinCount (fullPrefixStarts X) : ℝ) : ℂ)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hc⟩ := actual_prefix_lag_two rh
  have hbudget : Tendsto
      (fun X : ℕ => (X : ℝ) * (2 * C * X * Real.log X / D X) ^ 2)
      atTop (𝓝 0) := by
    have hh := (hwidth.pow 2).const_mul ((2 * C) ^ 2)
    norm_num only [zero_pow, mul_zero] at hh
    apply hh.congr'
    exact Eventually.of_forall fun X => by
      simp only [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg X)]
      ring
  have hband : Tendsto (fun X : ℕ => bandLagTwo X (D X) (K X) (w X) -
      ((pairMoment (FMZBands.reading ((X : ℝ) ^ 2)) (fullPrefixStarts X) : ℝ) : ℂ))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hbudget
    filter_upwards [hheight, eventually_ge_atTop 1] with X hh hX
    have hv := hc X (D X) (K X) hX hh.1 hh.2.1 hh.2.2.le
      (w X) (hbalanced X) (hint X)
    simpa only [hh.2.2, fullPrefixStarts] using hv
  have hprefix : Tendsto
      (fun X : ℕ => ((pairMoment (FMZBands.reading ((X : ℝ) ^ 2)) (fullPrefixStarts X) -
        (twinCount (fullPrefixStarts X) : ℝ) : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp (full_prefix_square_recovery rh)
  simpa only [Complex.ofReal_sub, sub_add_sub_cancel, zero_add] using hband.add hprefix

/-- The unique integer within one half of the real lag coefficient is the
actual twin count, eventually for every balanced family in the stated regime. -/
theorem balanced_lag_square_integer_recovery (rh : RiemannHypothesis)
    (D : ℕ → ℝ) (K : ℕ → ℕ)
    (w : (X : ℕ) → AddCircle (1 : ℝ) → Fin (K X) → Fin (K X) → ℝ)
    (hwidth : Tendsto
      (fun X : ℕ => (X : ℝ) * Real.sqrt X * Real.log X / D X) atTop (𝓝 0))
    (hheight : ∀ᶠ X : ℕ in atTop,
      1 < D X ∧ 0 < K X ∧ (K X : ℝ) * D X = (X : ℝ) ^ 2)
    (hbalanced : ∀ X x, Balanced (fun _ : Fin (K X) => (K X : ℝ)⁻¹) (w X x))
    (hint : ∀ X, Integrable
      (fun x => fourier (-2) x * (bandField X (D X) (K X) (w X) x : ℂ)) μ) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℤ,
      |(bandLagTwo X (D X) (K X) (w X)).re - (k : ℝ)| < 1 / 2 ↔
        k = (twinCount (fullPrefixStarts X) : ℤ) := by
  have h := balanced_lag_square_recovery rh D K w hwidth hheight hbalanced hint
  have hr : Tendsto
      (fun X : ℕ => (bandLagTwo X (D X) (K X) (w X)).re -
        (twinCount (fullPrefixStarts X) : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.sub_re, Complex.ofReal_re, Complex.zero_re] using
      (Complex.continuous_re.tendsto (0 : ℂ)).comp h
  exact lag_eventually_integer_recovery hr

end RiemannResearch.Analysis.FMZBands

/--
info: 'RiemannResearch.Analysis.FMZBands.full_prefix_square_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms RiemannResearch.Analysis.FMZBands.full_prefix_square_recovery

/--
info: 'RiemannResearch.Analysis.FMZBands.balanced_lag_square_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms RiemannResearch.Analysis.FMZBands.balanced_lag_square_recovery

/--
info: 'RiemannResearch.Analysis.FMZBands.balanced_lag_square_integer_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms RiemannResearch.Analysis.FMZBands.balanced_lag_square_integer_recovery
