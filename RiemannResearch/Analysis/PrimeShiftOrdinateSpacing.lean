import RiemannResearch.Analysis.PrimeSpectrumHeight
import RiemannResearch.Analysis.PrimeWordSampling
import RiemannResearch.Analysis.PrimeShiftRank
import RiemannResearch.Analysis.PrimeShiftRigidity
import RiemannResearch.Analysis.PrimeShiftMellin
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution
import RiemannResearch.Analysis.FMZPrimeRHComparison
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Modular phases of actual positive ordinate pairs

Source: user-provided question on ordinate spacing and the modular map.
The complex estimate adapts the real score estimate of PrimeSpectrumHeight
using the same checked integer_landau_bound before taking real parts.
The pair sum uses every ordered pair with multiplicity, including the
diagonal. No hypothesis about the existence of special zero gaps is made.
-/
noncomputable section
open Filter Finset Zeta23
open scoped ArithmeticFunction Topology ComplexConjugate
namespace RiemannResearch.Analysis.PrimeShift.OrdinateSpacing
open PrimeWordSampling ActualZeroOrdinate GeneralFrequencyFMZ ZeroOrdinate FMZQuantitativeEndpoint

def scale (T : ℝ) (n : ℕ) : ℝ :=
  -(2 * Real.pi) * Real.exp (Real.log n / 2) / (T * Real.log n)

def signal (T : ℝ) (n : ℕ) : ℂ :=
  (scale T n : ℂ) * ordinateSum T (Real.log n)

theorem signal_re (T : ℝ) (n : ℕ) : (signal T n).re = spectralScore T n := by
  rw [signal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, scale, spectralScore]
  ring

theorem signal_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ (X T : ℝ), 1 < T → T ≤ X ^ 2 →
      (∀ ρ ∈ cutoff T, ρ.re = 1 / 2) → ∀ n : ℕ, 1 < n → (n : ℝ) ≤ X →
      ‖signal T n - (score n:ℂ)‖ * T ≤ K * X * Real.log X := by
  obtain ⟨C, hC, h⟩ := integer_landau_bound
  refine ⟨2 * Real.pi * (48 * C), by positivity, ?_⟩
  intro X T hT hsq hline n hn hnX
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hx : 0 < X := by linarith
  have hT0 : 0 < T := by linarith
  have hl : 1 / 2 ≤ Real.log n := by
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num : (0 : ℝ) < 2) hn2]
  have hv : 0 < Real.log n := by linarith
  have hnx := Real.log_le_log hn0 hnX
  have hlx := hv.trans_le hnx
  have hlT := Real.log_le_log hT0 hsq
  rw [Real.log_pow, Nat.cast_ofNat] at hlT
  have hsum : Real.log 2 + Real.log n + Real.log T ≤ 4 * Real.log X := by
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hn2]
  have hs0 : 0 ≤ Real.log 2 + Real.log n + Real.log T := by
    linarith [Real.log_pos hT, Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
  have hratio : (n : ℝ) * Real.log X ≤ 3 * X * Real.log n := by
    have hq := Real.log_le_sub_one_of_pos (div_pos hx hn0)
    rw [Real.log_div hx.ne' hn0.ne'] at hq
    have hu := (le_div_iff₀ hn0).mp (show Real.log X - Real.log n + 1 ≤ X / n by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hnX hv.le,
      mul_le_mul_of_nonneg_left hl hx.le]
  specialize h T hT n hn
  have hub : ‖(Real.exp (Real.log n / 2) : ℂ) * landauSum T (Real.log n) +
        (((Λ n : ℝ) / (2 * Real.pi) : ℝ) : ℂ) * (T : ℂ)‖ ≤
        48 * C * X * Real.log X * Real.log n := by
    refine h.trans ?_
    calc
      _ ≤ C * n * (4 * Real.log X) ^ 2 := by gcongr
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_left hratio
          (show 0 ≤ 16 * C * Real.log X by positivity)]
  have hpi := Real.pi_pos
  have he : signal T n - (score n:ℂ) =
      ((-(2 * Real.pi) / (T * Real.log n) : ℝ) : ℂ) *
        ((Real.exp (Real.log n / 2) : ℂ) * landauSum T (Real.log n) +
          (((Λ n : ℝ) / (2 * Real.pi) : ℝ) : ℂ) * (T : ℂ)) := by
    rw [signal, scale, score, landau_eq_ordinate_of_cutoff T _ hline]
    push_cast
    have hT' : (T:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT0.ne'
    have hl' : (Real.log n:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
    have hpi' : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi.ne'
    field_simp
    ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg,
    abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_of_pos (mul_pos hT0 hv)]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hub (by positivity)) hT0.le).trans ?_
  apply le_of_eq
  field_simp

theorem uniform_signal (rh : RiemannHypothesis) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℝ in atTop, ∀ n : ℕ, 1 < n → (n : ℝ) ≤ X →
      ‖signal (A * X * Real.log X) n - (score n:ℂ)‖ ≤ 1 / 16 := by
  obtain ⟨K, hK, h⟩ := signal_bound
  let A := 16 * K
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A, hA, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop ((2 * A) ^ 2),
    eventually_ge_atTop (4 / A)] with X hx hxA hxB n hn hxn
  have hx0 : 0 < X := by linarith
  have hl : 1 / 2 ≤ Real.log X := by
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx]
  have hbig : 1 < A * X * Real.log X := by
    have hb : 4 ≤ X * A := (div_le_iff₀ hA).mp hxB
    nlinarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ X * A by positivity)]
  have hX : A * X * Real.log X ≤ X ^ 2 := by
    have hr := Real.sqrt_pos_of_pos hx0
    have hsm := Real.log_le_sub_one_of_pos hr
    rw [Real.log_sqrt hx0.le] at hsm
    have ha : 2 * A ≤ Real.sqrt X := (Real.le_sqrt (by positivity) hx0.le).2 hxA
    have hu : A * Real.log X ≤ X := by
      nlinarith [mul_le_mul_of_nonneg_left hsm hA.le, Real.sq_sqrt hx0.le,
        mul_le_mul_of_nonneg_right ha hr.le]
    nlinarith [mul_le_mul_of_nonneg_right hu hx0.le]
  have he := h X _ hbig hX (fun ρ hr => RH_implies_on_line rh (mem_cutoff.mp hr).1) n hn hxn
  have ht0 : 0 < A * X * Real.log X := by positivity
  apply le_of_mul_le_mul_right _ ht0
  exact he.trans (by unfold A; apply le_of_eq; ring)


/-- The zero spacing multiplies the midpoint of the two log sites.
The mean ordinate multiplies the commutator gap. -/
def angle (n : ℕ) (u v : ℝ) : ℝ :=
  (v-u) * ((Real.log n + Real.log ((n:ℝ)+2))/2) + ((u+v)/2) * gap n

theorem angle_eq (n : ℕ) (u v : ℝ) :
    angle n u v = Real.log (n+2:ℝ) * v - Real.log n * u := by
  unfold angle gap
  ring

theorem angle_mod (n : ℕ) (u v : ℝ) (k : ℤ) :
    Real.cos (angle n u v + k * (2 * Real.pi)) = Real.cos (angle n u v) := by
  exact Real.cos_add_int_mul_two_pi _ _

def pairCode (T : ℝ) (n : ℕ) : ℝ :=
  scale T n * scale T (n+2) *
    ∑ a ∈ cutoff T, ∑ b ∈ cutoff T,
      (zeroMult a : ℝ) * (zeroMult b : ℝ) * Real.cos (angle n a.im b.im)

theorem phase_angle (n : ℕ) (u v : ℝ) :
    (conj (phase (Real.log n) u) * phase (Real.log ((n+2:ℕ):ℝ)) v).re =
      Real.cos (angle n u v) := by
  rw [angle_eq, phase, phase, ← Complex.exp_conj, ← Complex.exp_add]
  rw [show conj (((Real.log n * u : ℝ) : ℂ) * Complex.I) +
      (((Real.log ((n+2:ℕ):ℝ) * v : ℝ) : ℂ) * Complex.I) =
      ((Real.log (n+2:ℝ) * v - Real.log n * u : ℝ) : ℂ) * Complex.I by
        rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
        push_cast
        ring]
  rw [Complex.exp_re]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero,
    Real.exp_zero, one_mul]

theorem pairCode_eq (T : ℝ) (n : ℕ) :
    pairCode T n = (conj (signal T n) * signal T (n+2)).re := by
  rw [signal, signal, map_mul, Complex.conj_ofReal, mul_mul_mul_comm,
    ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  unfold pairCode ordinateSum ActualZeroOrdinate.sum
  rw [map_sum, sum_mul, Complex.re_sum]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum, Complex.re_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [map_mul, map_natCast, mul_mul_mul_comm,
    ← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, phase_angle]

theorem score_range {n : ℕ} (hn : 1 < n) :
    0 ≤ score n ∧ score n ≤ 1 ∧ (n.Prime → score n = 1) ∧
      (¬ n.Prime → score n ≤ 1 / 2) := by
  have hl := Real.log_pos (show (1 : ℝ) < n by exact_mod_cast hn)
  have h : 0 ≤ score n := div_nonneg ArithmeticFunction.vonMangoldt_nonneg hl.le
  have ha (hp : n.Prime) : score n = 1 := by
    rw [score, ArithmeticFunction.vonMangoldt_apply_prime hp, div_self hl.ne']
  have hb (hp : ¬ n.Prime) : score n ≤ 1 / 2 :=
    (div_le_iff₀ hl).2 (by linarith [nonprime_half hn hp])
  refine ⟨h,?_,ha,hb⟩
  by_cases hp : n.Prime
  · exact (ha hp).le
  · linarith [hb hp]

theorem code_error {n : ℕ} {T : ℝ} (hn : 1 < n)
    (ha : ‖signal T n - (score n : ℂ)‖ ≤ 1 / 16)
    (hb : ‖signal T (n + 2) - (score (n + 2) : ℂ)‖ ≤ 1 / 16) :
    |pairCode T n - score n * score (n+2)| ≤ 33 / 256 := by
  obtain ⟨a,b,_⟩ := score_range hn
  obtain ⟨c,d,_⟩ := score_range (by omega : 1 < n+2)
  have h1 : ‖conj (signal T n) - (score n : ℂ)‖ ≤ 1 / 16 := by
    simpa only [map_sub, Complex.conj_ofReal] using
      (Complex.norm_conj (signal T n - (score n : ℂ))).le.trans ha
  have h2 : ‖signal T (n + 2)‖ ≤ 17 / 16 := by
    have h := norm_add_le (signal T (n + 2) - (score (n + 2) : ℂ)) (score (n + 2) : ℂ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg c] at h
    linarith
  have h3 : ‖(score n : ℂ)‖ ≤ 1 := by simpa [abs_of_nonneg a] using b
  rw [pairCode_eq, ← Complex.ofReal_re (score n * score (n+2)), ← Complex.sub_re,
    Complex.ofReal_mul]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [show conj (signal T n) * signal T (n + 2) - (score n : ℂ) * (score (n + 2) : ℂ) =
        (conj (signal T n) - (score n : ℂ)) * signal T (n + 2) +
        (score n : ℂ) * (signal T (n + 2) - (score (n + 2) : ℂ)) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact (add_le_add (mul_le_mul h1 h2 (norm_nonneg _) (by norm_num))
    (mul_le_mul h3 hb (norm_nonneg _) (by norm_num))).trans (by norm_num)

theorem decode_code {n : ℕ} {T : ℝ} (hn : 1 < n)
    (ha : ‖signal T n - (score n : ℂ)‖ ≤ 1 / 16)
    (hb : ‖signal T (n + 2) - (score (n + 2) : ℂ)‖ ≤ 1 / 16) :
    (Twin n → 223 / 256 ≤ pairCode T n) ∧ (¬ Twin n → pairCode T n ≤ 161 / 256) := by
  obtain ⟨a,b,e,f⟩ := score_range hn
  obtain ⟨c,d,g,h⟩ := score_range (by omega : 1 < n+2)
  obtain ⟨h1,h2⟩ := abs_le.mp (code_error hn ha hb)
  constructor
  · rintro ⟨hp,hq⟩
    rw [e hp, g hq] at h1
    linarith
  · intro ht
    by_cases hp : n.Prime
    · have hq : ¬ (n+2).Prime := fun hq => ht ⟨hp,hq⟩
      rw [e hp] at h2
      linarith [h hq]
    · linarith [mul_le_mul (f hp) d c (by norm_num : (0:ℝ) ≤ 1 / 2)]

def pairs (T : ℝ) (X : ℕ) := (Icc 2 (X-2)).filter fun n => 3/4 < pairCode T n

theorem pairs_eq (rh : RiemannHypothesis) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℕ in atTop, pairs (A * X * Real.log X) X = starts X := by
  obtain ⟨A,hA,he⟩ := uniform_signal rh
  refine ⟨A,hA,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually he] with X hX
  ext n
  rw [pairs, mem_filter, mem_Icc, mem_starts]
  by_cases hn : 2 ≤ n ∧ n ≤ X-2
  · have hu : n+2 ≤ X := by omega
    obtain ⟨yes,no⟩ := decode_code hn.1 (hX n hn.1 (by exact_mod_cast (show n ≤ X by omega)))
      (hX (n+2) (by omega) (Nat.cast_le.mpr hu))
    by_cases ht : Twin n
    · exact iff_of_true ⟨hn,by linarith [yes ht]⟩ ⟨ht,hu⟩
    · exact iff_of_false (fun h => by linarith [no ht,h.2]) (fun h => ht h.1)
  · exact iff_of_false (fun h => hn h.1) (fun h => hn ⟨h.1.1.two_le,by omega⟩)

end RiemannResearch.Analysis.PrimeShift.OrdinateSpacing
