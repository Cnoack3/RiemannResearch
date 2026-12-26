import RiemannResearch.Analysis.FZTiltedKernel
import RiemannResearch.Analysis.FZMetricPacket
import RiemannResearch.Analysis.FZWeakLimits

/-!
# Exact fourth moment of the smoothing packet

For the interval approximation in Ford, Soundararajan and Zaharescu,
arXiv:0805.2745v3, Theorem 2. The difference of successive unnormalized
Fejér kernels reproduces all frequencies between -n and n. This gives
a recurrence for the fourth moment without explicit convolution counts.
-/

noncomputable section
open Set MeasureTheory
open scoped BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.FZInterval

def packetDelta (n : ℕ) (x t : ℝ) :=
  ‖packet (n + 1) x 0 t‖^2 - ‖packet n x 0 t‖^2

private theorem mode_delta_int (n : ℕ) (x : ℝ) (j : ℤ)
    (hj : -(n : ℤ) ≤ j) (hj' : j ≤ n) :
    (∫ t, mode x 0 t j * (packetDelta n x t : ℂ) ∂unitMeasure) = 1 := by
  have hi (k : ℤ) : Integrable (fun t => mode x 0 t k) unitMeasure :=
    (mode_cont x 0 k).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he (t : ℝ) : mode x 0 t j * (packetDelta n x t : ℂ) =
      (∑ k ∈ Finset.range n, mode x 0 t (j + n - k)) +
        ∑ k ∈ Finset.range (n + 1), mode x 0 t (j + k - n) := by
    have hd : (packetDelta n x t : ℂ) =
        mode x 0 t n * conj (packet n x 0 t) + packet (n + 1) x 0 t * conj (mode x 0 t n) := by
      simp only [packetDelta, Complex.ofReal_sub, ← Complex.normSq_eq_norm_sq,
        ← Complex.mul_conj, packet, Finset.sum_range_succ, map_add]
      ring
    rw [hd, mul_add]
    simp only [packet, map_sum, Finset.sum_mul, Finset.mul_sum, mode_conj, neg_zero,
      mode_add, sub_eq_add_neg, add_assoc]
  simp_rw [he]
  rw [integral_add (integrable_finsetSum _ fun _ _ => hi _)
    (integrable_finsetSum _ fun _ _ => hi _), integral_finsetSum _ (fun _ _ => hi _),
    integral_finsetSum _ (fun _ _ => hi _)]
  simp_rw [mode_int]
  by_cases h : j < 0
  · have hz : (∑ k ∈ Finset.range (n + 1),
        if j + (k : ℤ) - n = 0 then (1 : ℂ) else 0) = 0 := by
      exact Finset.sum_eq_zero fun k hk => if_neg (by rw [Finset.mem_range] at hk; omega)
    rw [hz, add_zero, Finset.sum_eq_single_of_mem (j + n).toNat (Finset.mem_range.mpr (by omega))]
    · rw [if_pos (by omega)]
    · intro k _ hk
      rw [if_neg (by omega)]
  · have hz : (∑ k ∈ Finset.range n,
        if j + (n : ℤ) - k = 0 then (1 : ℂ) else 0) = 0 := by
      exact Finset.sum_eq_zero fun k hk => if_neg (by rw [Finset.mem_range] at hk; omega)
    rw [hz, zero_add, Finset.sum_eq_single_of_mem ((n : ℤ) - j).toNat
      (Finset.mem_range.mpr (by omega))]
    · rw [if_pos (by omega)]
    · intro k _ hk
      rw [if_neg (by omega)]

theorem packet_delta_mass (n m : ℕ) (x : ℝ) (hm : m ≤ n + 1) :
    (∫ t, ‖packet m x 0 t‖^2 * packetDelta n x t ∂unitMeasure) = (m : ℝ) ^ 2 := by
  have hd : Continuous (fun t => (packetDelta n x t : ℂ)) :=
    Complex.continuous_ofReal.comp (((packet_cont (n + 1) x 0).norm.pow 2).sub
      ((packet_cont n x 0).norm.pow 2))
  let F := fun i j : ℕ => fun t => mode x 0 t ((j : ℤ) - i) * (packetDelta n x t : ℂ)
  have hi (i j : ℕ) : Integrable (F i j) unitMeasure :=
    ((mode_cont x 0 ((j : ℤ) - i)).mul hd).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he (t : ℝ) : ((‖packet m x 0 t‖^2 * packetDelta n x t : ℝ) : ℂ) =
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, F i j t := by
    rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_assoc]
    simp only [packet, map_sum, Finset.sum_mul, Finset.mul_sum, mode_conj, neg_zero]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, mode_add, ← sub_eq_add_neg]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  refine Eq.trans (b := ∑ _i ∈ Finset.range m, ∑ _j ∈ Finset.range m, (1 : ℂ))
    (Finset.sum_congr rfl fun i hi' => ?_) (by simp [sq])
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  refine Finset.sum_congr rfl fun j hj' => ?_
  rw [Finset.mem_range] at hi' hj'
  exact mode_delta_int n x ((j : ℤ) - i) (by omega) (by omega)

theorem fourth_exact (n : ℕ) (x : ℝ) :
    (∫ t, ‖packet n x 0 t‖^4 ∂unitMeasure) = (2 * (n : ℝ) ^ 3 + n) / 3 := by
  have hi (m : ℕ) : Integrable (fun t => ‖packet m x 0 t‖^4) unitMeasure :=
    ((packet_cont m x 0).norm.pow 4).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  induction n with
  | zero => simp [packet]
  | succ n ih =>
    have hd : Continuous (packetDelta n x) :=
      ((packet_cont (n + 1) x 0).norm.pow 2).sub ((packet_cont n x 0).norm.pow 2)
    have h (m : ℕ) : Integrable (fun t => ‖packet m x 0 t‖^2 * packetDelta n x t)
        unitMeasure :=
      (((packet_cont m x 0).norm.pow 2).mul hd).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have he (t : ℝ) : ‖packet (n + 1) x 0 t‖^4 - ‖packet n x 0 t‖^4 =
        ‖packet (n + 1) x 0 t‖^2 * packetDelta n x t + ‖packet n x 0 t‖^2 * packetDelta n x t := by
      unfold packetDelta
      ring
    have hh : (∫ t, ‖packet (n + 1) x 0 t‖^4 - ‖packet n x 0 t‖^4 ∂unitMeasure) =
        ((n + 1 : ℕ) : ℝ) ^ 2 + (n : ℝ) ^ 2 := by
      simp_rw [he]
      rw [integral_add (h _) (h _),packet_delta_mass _ _ _ le_rfl,
        packet_delta_mass _ _ _ (Nat.le_succ _)]
    rw [integral_sub (hi _) (hi _), ih] at hh
    push_cast at hh ⊢
    linarith

theorem fourth_lower (n : ℕ) (x : ℝ) :
    (n : ℝ) ^ 3 / 2 ≤ ∫ t, ‖packet n x 0 t‖^4 ∂unitMeasure := by
  rw [fourth_exact]
  linarith [show 0 ≤ (n : ℝ) ^ 3 by positivity, show 0 ≤ (n : ℝ) by positivity]

end RiemannResearch.Analysis.FZInterval

end

/-!
# Fourier control of the fourth-power packet

For the interval problem in Ford, Soundararajan and Zaharescu,
arXiv:0805.2745v3, Theorem 2. Fixing three indices leaves an injective
map from the fourth index to the integer frequency. This bounds the
averaged test by the sum of the absolute Fourier coefficients on the band.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.FZInterval

theorem fourth_upper {F : ℝ → ℝ} (hi : Integrable F unitMeasure) (n : ℕ) (x : ℝ) :
    |∫ t, F t * ‖packet n x 0 t‖^4 ∂unitMeasure| ≤
      (∑ k ∈ Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ)), ‖pair F (wave k)‖) * (n : ℝ) ^ 3 := by
  let g := fun s : ℤ => fun t : ℝ => mode x 0 0 s * ((F t : ℂ) * wave (-s) t)
  let v := fun i j k l : ℕ => (i : ℤ) + ((j : ℤ) + (-(k : ℤ) + -(l : ℤ)))
  have hg (s : ℤ) : Integrable (g s) unitMeasure :=
    (int_cont_pair hi (wave_cont (-s))).const_mul _
  have he (t : ℝ) : ((F t * ‖packet n x 0 t‖^4 : ℝ) : ℂ) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
        ∑ l ∈ Finset.range n, g (v i j k l) t := by
    rw [Complex.ofReal_mul, show ‖packet n x 0 t‖^4 = ‖(packet n x 0 t) ^ 2‖^2 by
      rw [norm_pow]; ring, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp only [sq, packet, map_mul, map_sum, mul_assoc]
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum, mode_conj, neg_zero, mode_add]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    change (F t : ℂ) * mode x 0 t (v i j k l) = _
    rw [mode_shift x 0 t]
    unfold g
    ring
  have hv (s : ℤ) : ‖∫ t, g s t ∂unitMeasure‖ = ‖pair F (wave (-s))‖ := by
    unfold g pair
    rw [integral_const_mul, norm_mul, mode_norm, zero_mul, Real.exp_zero, one_mul]
  let B := ∑ k ∈ Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ)), ‖pair F (wave k)‖
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← integral_complex_ofReal]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hg (v i j k l))]
  refine (_root_.norm_sum_le _ _).trans ?_
  refine le_trans (b := ∑ _i ∈ Finset.range n, ∑ _j ∈ Finset.range n,
    ∑ _k ∈ Finset.range n, B) ?_ (by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, B]
      exact le_of_eq (by ring))
  refine Finset.sum_le_sum fun i hi' => ?_
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun k _ =>
    integrable_finsetSum _ fun l _ => hg (v i j k l))]
  refine (_root_.norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun l _ => hg (v i j k l))]
  refine (_root_.norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [integral_finsetSum _ (fun l _ => hg (v i j k l))]
  refine (_root_.norm_sum_le _ _).trans ?_
  simp_rw [hv]
  let u := fun l => -v i j k l
  have hu : Function.Injective u := by
    intro a b hab
    unfold u v at hab
    omega
  change (∑ l ∈ Finset.range n, ‖pair F (wave (u l))‖) ≤ B
  rw [← Finset.sum_image (f := fun k => ‖pair F (wave k)‖) hu.injOn]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
  intro d hd
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hd
  simp only [Finset.mem_range] at hi' hj hk hl
  rw [Finset.mem_Icc]
  unfold u v
  constructor <;> omega

end RiemannResearch.Analysis.FZInterval

end
