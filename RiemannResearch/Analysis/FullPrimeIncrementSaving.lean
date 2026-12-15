import RiemannResearch.Analysis.MicroscopicSelbergMeanSquare
import RiemannResearch.Analysis.MicroscopicSelbergEdge
import RiemannResearch.Analysis.MicroscopicSelbergRates
import RiemannResearch.Analysis.SievedSelbergEdge
import RiemannResearch.Analysis.SievedGUE2
import RiemannResearch.Analysis.SelbergPrimeCubeIncrement
import RiemannResearch.RH.WeilExplicitFormula.Chebyshev
import Mathlib.Tactic

/-!
# Full-length Selberg increments, uniformly in the shift

Keep the arithmetic diagonal until after the two measured covariances
are combined. The Montgomery–Vaughan bound in
`MicroscopicSelbergMeanSquare` can use the number of primes instead of
the length of the polynomial. This saves one logarithm at every shift.
At small unfolded widths the quadratic response is also retained.
-/
noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
open ActualZeroOrdinate

def incrementOffDiagonal (T Y h : ℝ) :=
  incrementCovariance T h (polynomial (primeCutoff Y)) (polynomial (primeCutoff Y)) -
    primeDiagonal T h (primeCutoff Y)

theorem prefix_prime_card {T Y : ℝ} (ht : 1 < T) (hy : Y ≤ 2*T) :
    (primeCutoff Y).card * Real.log T ≤ (2 + 4*(Real.log 4+4))*T := by
  have ht0 := zero_lt_one.trans ht
  have hs := Real.sqrt_pos.mpr ht0
  have hl := Real.log_pos ht
  let s := primeCutoff Y
  let f := fun p : ℕ => (p:ℝ) ≤ Real.sqrt T
  have hsmall : ((s.filter f).card : ℝ) ≤ Real.sqrt T := by
    have hsub : s.filter f ⊆ Finset.Ioc 0 ⌊Real.sqrt T⌋₊ := by
      intro p hp
      obtain ⟨hm,hu⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Ioc.mpr ⟨(Finset.mem_filter.mp hm).2.pos,
        Nat.le_floor hu⟩
    have hc := Finset.card_le_card hsub
    simp only [Nat.card_Ioc,Nat.sub_zero] at hc
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le hs.le)
  have h₁ : ((s.filter f).card : ℝ) * Real.log T ≤ 2*T := by
    have he := Real.log_le_sub_one_of_pos hs
    rw [Real.log_sqrt ht0.le] at he
    calc
      _ ≤ Real.sqrt T * (2 * Real.sqrt T) :=
        mul_le_mul hsmall (by linarith) hl.le hs.le
      _ = 2*T := by rw [← mul_assoc, mul_comm (Real.sqrt T) 2, mul_assoc,
        Real.mul_self_sqrt ht0.le]
  have h₂ : ((s.filter (fun p => ¬ f p)).card : ℝ) * Real.log T ≤
      2 * ((Real.log 4+4)*(2*T)) := by
    let u := s.filter (fun p => ¬ f p)
    have hsub : u ⊆ Finset.Ioc 0 ⌊2*T⌋₊ := by
      intro p hp
      have h := Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      exact Finset.mem_Ioc.mpr ⟨h.1,h.2.trans (Nat.floor_mono hy)⟩
    calc
      _ = ∑ _p ∈ u, Real.log T := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ 2 * ∑ p ∈ u, ArithmeticFunction.vonMangoldt p := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨hm,hu⟩ := Finset.mem_filter.mp hp
        rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hm).2]
        have hle := Real.log_le_log hs (lt_of_not_ge hu).le
        rw [Real.log_sqrt ht0.le] at hle
        linarith only [hle]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)).trans
            (Zeta23.Cheb.sum_vonMangoldt_le (by positivity : 0 ≤ 2*T))) (by norm_num)
  have hcard : ((s.filter f).card:ℝ) + (s.filter (fun p => ¬ f p)).card = s.card := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := s) f)
  change (s.card:ℝ) * Real.log T ≤ _
  rw [← hcard,add_mul]
  linarith only [h₁,h₂]

theorem incrementOffDiagonal_uniform {T Y : ℝ} (ht : 1 < T) (hy : Y ≤ 2 * T) (h : ℝ) :
    |incrementOffDiagonal T Y h| ≤
      (104 * (2 + 4*(Real.log 4+4)) / Real.pi^2) / Real.log T := by
  have hp := zero_lt_one.trans ht
  have hl := Real.log_pos ht
  have hc := (le_div_iff₀ hl).mpr (prefix_prime_card ht hy)
  apply (prime_increment_error_cosine hp Y h).trans
  have hsum : (∑ n ∈ primeCutoff Y, 2*(1-Real.cos (h*Real.log n))) ≤
      4*((2 + 4*(Real.log 4+4))*T / Real.log T) := by
    calc
      _ ≤ ∑ _n ∈ primeCutoff Y, (4:ℝ) :=
        Finset.sum_le_sum fun n _ => by linarith only [Real.neg_one_le_cos (h*Real.log n)]
      _ = 4*((primeCutoff Y).card:ℝ) := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (by norm_num)
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ) ≤ 26))
    (by positivity : 0 ≤ Real.pi^2*T)).trans_eq (by field_simp; ring)

theorem incrementOffDiagonal_quadratic {T Y : ℝ} (ht : 1 < T) (hy : 1 ≤ Y)
    (hyt : Y ≤ 2 * T) (q : ℝ) :
    |incrementOffDiagonal T Y (shift T q)| ≤
      (208 * (Real.log 4 + 4) * (1 + Real.log 2 / Real.log T) / Real.log T) * q^2 := by
  have hp := zero_lt_one.trans ht
  have hl := Real.log_pos ht
  have hb : (Real.log 4 + 4)*Y*Real.log Y ≤ (Real.log 4 + 4)*(2*T)*Real.log (2*T) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hyt (by positivity))
      (Real.log_le_log (zero_lt_one.trans_le hy) hyt) (Real.log_nonneg hy) (by positivity)
  apply (prime_increment_error hp hy (shift T q)).trans
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hb (sq_nonneg (shift T q))) (by norm_num : (0:ℝ) ≤ 26))
      (by positivity : 0 ≤ Real.pi^2*T)).trans_eq
  rw [shift,Real.log_mul (by norm_num) hp.ne']
  field_simp
  ring

theorem offDiagonal_saving {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ Y : ℝ, 1 ≤ Y → Y ≤ 2*T → ∀ q : ℝ,
      |incrementOffDiagonal T Y (shift T q)| ≤ ε * min 1 (q^2) := by
  have hl := Real.tendsto_log_atTop
  have hu := hl.const_div_atTop (104 * (2 + 4*(Real.log 4+4)) / Real.pi^2)
  have hs := (((hl.const_div_atTop (Real.log 2)).const_add 1).const_mul
    (208 * (Real.log 4 + 4))).div_atTop hl
  filter_upwards [hu.eventually_lt_const he,hs.eventually_lt_const he,
    eventually_gt_atTop (1:ℝ)] with T ha hb ht
  intro Y hy hyt q
  rw [mul_min_of_nonneg _ _ he.le,mul_one]
  exact le_min ((incrementOffDiagonal_uniform ht hyt _).trans ha.le)
    ((incrementOffDiagonal_quadratic ht hy hyt q).trans
      (mul_le_mul_of_nonneg_right hb.le (sq_nonneg _)))

theorem landau_saving {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ Y : ℝ, Y ≤ 2*T → ∀ q : ℝ,
      cutoffLandauAbs T Y q ≤ ε * min 1 (q^2) := by
  have hlim := edge_variation_tendsto.const_mul (4 * Real.pi)
  rw [mul_zero] at hlim
  filter_upwards [uniform_landau_variation ε he, hlim.eventually_lt_const he,
    eventually_gt_atTop (1:ℝ)] with T hu hb ht
  intro Y hy q
  have hs : primeCutoff Y ⊆ primeCutoff (2*T) := by
    intro p hp
    obtain ⟨hm,hp'⟩ := Finset.mem_filter.mp hp
    obtain ⟨h0,hle⟩ := Finset.mem_Ioc.mp hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h0,hle.trans (Nat.floor_mono hy)⟩,hp'⟩
  have hh : cutoffLandauAbs T Y q ≤ cutoffLandauAbs T (2*T) q :=
    Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)
  apply hh.trans
  rw [mul_min_of_nonneg _ _ he.le,mul_one]
  refine le_min (hu _).le ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right hb.le (sq_nonneg _))
  rw [mul_right_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  rw [traceWeight_mul_modeError ht (Finset.mem_filter.mp hp).2,abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [response,abs_of_nonneg (by positivity)]
  apply mul_le_of_le_one_right (by positivity)
  simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _)
    (Real.abs_sinc_le_one (Real.pi*q*(Real.log p/Real.log T))) 2

end RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
