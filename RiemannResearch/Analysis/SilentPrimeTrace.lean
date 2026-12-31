import Lean.Util.CollectAxioms
import RiemannResearch.Analysis.FMZFixedRationalSynthesis
import RiemannResearch.Analysis.ActualRationalFMZLimits
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution
import RiemannResearch.Analysis.TwinJointNeighbours
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.TiltedPrimeOrdinate
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-!
# A signed prime trace at actual zeta ordinates

Source: the user's question about the silent lower test and the primes 2 and 3.
At fixed X use the frequencies log((n+2)/n). The ratio of any two different
modes is strictly between 1/2 and 2. Thus neither orientation has an integer
Landau term. We retain the full finite-height error and show it is o(T),
before dividing by the count. No claim of uniformity in X is made here.
-/

noncomputable section
open Filter Finset Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.SilentPrimeTrace
open ActualZeroOrdinate ZeroOrdinate CalibratedTwins TiltedPrimeOrdinate

def freq (n : ℕ) : ℝ := Real.log (((n : ℝ) + 2) / n)

def cross (T : ℝ) (n m : ℕ) : ℝ :=
  (ordinateSum T (freq n - freq m)).re - if n = m then (Ncount 0 T : ℝ) else 0

theorem cross_symm (T : ℝ) (n m : ℕ) : cross T n m = cross T m n := by
  unfold cross
  rw [show freq n - freq m = -(freq m - freq n) by ring, ordinateSum_neg]
  by_cases he : n = m
  · subst m; simp
  · simp [he, Ne.symm he]

theorem ratio_log {n m : ℕ} (hn : 2 < n) (hm : 2 < m) :
    freq n - freq m = Real.log ((↑((n + 2) * m : ℕ) : ℝ) / ↑(n * (m + 2) : ℕ)) := by
  unfold freq
  rw [← Real.log_div (by positivity) (by positivity)]
  push_cast
  congr 1
  field_simp

theorem ratio_data {n m : ℕ} (hn : 2 < n) (h : n < m) :
    1 ≤ n * (m + 2) ∧ n * (m + 2) < (n + 2) * m ∧
    (n + 2) * m < 2 * (n * (m + 2)) ∧ ¬ n * (m + 2) ∣ (n + 2) * m := by
  have hp : 1 ≤ n * (m + 2) := by
    have : 0 < n * (m + 2) := by positivity
    omega
  have hl : n * (m + 2) < (n + 2) * m := by nlinarith
  have hu : (n + 2) * m < 2 * (n * (m + 2)) := by
    nlinarith [Nat.mul_le_mul_right m (show 2 ≤ n by omega)]
  refine ⟨hp,hl,hu,?_⟩
  rintro ⟨k,hk⟩
  have hk' : 2 ≤ k := by
    by_contra! hsmall
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;> simp at hk <;> omega
  have hh := Nat.mul_le_mul_left (n * (m + 2)) hk'
  omega

private theorem cross_lt {n m : ℕ} (hn : 2 < n) (h : n < m) :
    Tendsto (fun T : ℝ => cross T n m / T) atTop (𝓝 0) := by
  obtain ⟨hp,hl,_,hd⟩ := ratio_data hn h
  have hlm := tendsto_rational_ordinate_div_vonMangoldt hp hl
  rw [if_neg hd, Complex.ofReal_zero, neg_zero] at hlm
  simpa only [cross, ratio_log hn (hn.trans h), if_neg (ne_of_lt h), sub_zero,
    Function.comp_def, Complex.div_ofReal_re, Complex.zero_re] using
    (Complex.continuous_re.tendsto (0 : ℂ)).comp hlm

/-- Cancellation at the height scale, including the centered diagonal. -/
theorem cross_limit {n m : ℕ} (hn : 2 < n) (hm : 2 < m) :
    Tendsto (fun T : ℝ => cross T n m / T) atTop (𝓝 0) := by
  rcases lt_trichotomy n m with h | rfl | h
  · exact cross_lt hn h
  · simp [cross]
  · simpa only [cross_symm _ m n] using cross_lt hm h

def packet (s : Finset ℕ) (w : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ n ∈ s, (w n : ℂ) * phase (freq n) t

def powerSum (s : Finset ℕ) (w : ℕ → ℝ) (T : ℝ) : ℝ :=
  ∑ i : Copies T, Complex.normSq (packet s w (copyOrdinate T i))

def residual (s : Finset ℕ) (w : ℕ → ℝ) (T : ℝ) : ℝ :=
  ∑ n ∈ s, ∑ m ∈ s, w n * w m * cross T n m

private theorem packet_sq (s : Finset ℕ) (w : ℕ → ℝ) (t : ℝ) :
    Complex.normSq (packet s w t) =
      ∑ n ∈ s, ∑ m ∈ s, w n * w m * (phase (freq n - freq m) t).re := by
  have h (z : ℂ) : Complex.normSq z = (z * star z).re := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  rw [h, packet, star_sum, Finset.sum_mul_sum, Complex.re_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [Complex.re_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [sub_eq_add_neg, phase_add, phase_neg]
  simp only [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem power_identity (s : Finset ℕ) (w : ℕ → ℝ) (T : ℝ) :
    powerSum s w T = (Ncount 0 T : ℝ) * (∑ n ∈ s, w n ^ 2) + residual s w T := by
  have ho (u : ℝ) :
      (∑ i : Copies T, (phase u (copyOrdinate T i)).re) = (ordinateSum T u).re := by
    rw [ordinateSum, sum_eq_copies]
    exact (Complex.re_sum _ _).symm
  unfold powerSum residual
  simp only [packet_sq]
  rw [sum_comm, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  rw [sum_comm]
  simp only [← Finset.mul_sum, ho, cross, mul_sub, sum_sub_distrib]
  simp only [mul_ite, mul_zero, sum_ite_eq, if_pos hn]
  ring

theorem height_error {s : Finset ℕ} (hs : ∀ n ∈ s, 2 < n) (w : ℕ → ℝ) :
    Tendsto (fun T : ℝ => residual s w T / T) atTop (𝓝 0) := by
  have he := tendsto_finsetSum s (fun n hn => tendsto_finsetSum s (fun m hm =>
    (cross_limit (hs n hn) (hs m hm)).const_mul (w n * w m)))
  simpa only [residual, sum_div, mul_div_assoc, mul_zero, sum_const_zero] using he

theorem power_limit {s : Finset ℕ} (hs : ∀ n ∈ s, 2 < n) (w : ℕ → ℝ) :
    Tendsto (fun T : ℝ => powerSum s w T / (Ncount 0 T : ℝ)) atTop
      (𝓝 (∑ n ∈ s, w n ^ 2)) := by
  have he : Tendsto (fun T : ℝ => residual s w T / (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
    have hh := (height_error hs w).norm
    rw [norm_zero] at hh
    apply squeeze_zero_norm' _ hh
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_count_ge_log,
      Real.tendsto_log_atTop.eventually_ge_atTop (16 * Real.pi)] with T ht hc hl
    have hle : T ≤ (Ncount 0 T : ℝ) := calc
      _ = 1 / (16 * Real.pi) * T * (16 * Real.pi) := by field_simp
      _ ≤ _ := (mul_le_mul_of_nonneg_left hl (by positivity :
        0 ≤ 1 / (16 * Real.pi) * T)).trans hc
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div,
      abs_of_pos ht, abs_of_pos (ht.trans_le hle)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) ht hle
  have h := he.const_add (∑ n ∈ s, w n ^ 2)
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_count_pos] with T hn
  have hp : (Ncount 0 T : ℝ) ≠ 0 := by positivity
  rw [power_identity, add_div, mul_div_cancel_left₀ _ hp]

/-- Only candidate starts congruent to −1 modulo 6 can contribute. -/
def sites (X : ℕ) := (Ioc X (2 * X)).filter fun n => n % 6 = 5

def imbalance (n : ℕ) : ℝ := indicator n - indicator (n + 2)

def endpoints (X : ℕ) : ℝ :=
  ∑ n ∈ sites X, (indicator n + indicator (n + 2))

/-- The statistic uses only sums of individual prime observations and
the squared modulus of a signed Mellin sum on the actual occurrences. -/
def deficit (X : ℕ) (T : ℝ) : ℝ :=
  endpoints X - powerSum (sites X) imbalance T / (Ncount 0 T : ℝ)

theorem sites_mem {X n : ℕ} (h : n ∈ sites X) : X < n ∧ n ≤ 2 * X ∧ n % 6 = 5 := by
  obtain ⟨hi,he⟩ := mem_filter.mp h
  exact ⟨(mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2,he⟩

theorem sites_card {X : ℕ} (hx : 24 ≤ X) : 4 * (sites X).card ≤ X := by
  have h : (sites X).card ≤ (Ioc (X / 6) (2 * X / 6 + 1)).card := by
    apply card_le_card_of_injOn (fun n : ℕ => n / 6 + 1)
    · intro n hn
      obtain ⟨hl,hu,he⟩ := sites_mem hn
      change n / 6 + 1 ∈ Ioc (X / 6) (2 * X / 6 + 1)
      exact mem_Ioc.mpr ⟨by omega, by omega⟩
    · intro n hn m hm h
      have h₁ := (sites_mem hn).2.2
      have h₂ := (sites_mem hm).2.2
      change n / 6 + 1 = m / 6 + 1 at h
      omega
  rw [Nat.card_Ioc] at h
  omega

theorem endpoint_identity {X : ℕ} (hx : 6 ≤ X) :
    endpoints X - (∑ n ∈ sites X, imbalance n ^ 2) =
      2 * (TwinJointGram.twinSites X).card := by
  have h : (sites X).filter (fun n => n.Prime ∧ (n+2).Prime) =
      TwinJointGram.twinSites X := by
    ext n
    constructor
    · intro hn
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hn).1).1,(mem_filter.mp hn).2⟩
    · intro hn
      obtain ⟨_,_,ho,ht⟩ := TwinJointGram.twin_site_data hx hn
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hn).1,by omega⟩,(mem_filter.mp hn).2⟩
  calc
    _ = ∑ n ∈ sites X, if n.Prime ∧ (n+2).Prime then (2:ℝ) else 0 := by
      rw [endpoints, ← sum_sub_distrib]
      refine sum_congr rfl fun n _ => ?_
      by_cases hp : n.Prime <;> by_cases hq : (n+2).Prime <;>
        norm_num [imbalance,indicator,hp,hq]
    _ = _ := by rw [← sum_filter, h, sum_const, nsmul_eq_mul, mul_comm]

theorem deficit_exact {X : ℕ} (hx : 6 ≤ X) {T : ℝ} (hn : 0 < Ncount 0 T) :
    deficit X T = 2 * (TwinJointGram.twinSites X).card -
      residual (sites X) imbalance T / (Ncount 0 T : ℝ) := by
  have hp : (Ncount 0 T : ℝ) ≠ 0 := by positivity
  rw [deficit, power_identity, add_div, mul_div_cancel_left₀ _ hp, ← sub_sub,
    endpoint_identity hx]

theorem deficit_limit {X : ℕ} (hx : 6 ≤ X) :
    Tendsto (deficit X) atTop (𝓝 (2 * (TwinJointGram.twinSites X).card : ℝ)) := by
  rw [← endpoint_identity hx]
  exact (power_limit (s := sites X) (fun n hn =>
    lt_trans (by omega : 2 < X) (sites_mem hn).1) imbalance).const_sub _

end RiemannResearch.Analysis.SilentPrimeTrace

run_cmd do
  for decl in [``RiemannResearch.Analysis.SilentPrimeTrace.height_error,
      ``RiemannResearch.Analysis.SilentPrimeTrace.deficit_exact,
      ``RiemannResearch.Analysis.SilentPrimeTrace.deficit_limit] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {axiomName}"
