import RiemannResearch.RH.SparseParetoArithmeticCore
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Growth of the actual least eligible Pareto conductor

Source: the arithmetic-core paper, Section 4. A finite block of candidates and
the full diagonal estimate give an exponential upper bound for the selector.
-/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal BigOperators Topology

namespace RiemannResearch.RH.Pareto.SparseMellin.ArithmeticCore
open MellinFrequency MellinSpectralMass

private theorem finite_frequency_box (k : ℕ) :
    IsFiniteMeasure (frequencyMeasure.restrict (box k)) := by
  apply isFiniteMeasure_restrict.2
  simp only [frequencyMeasure, box, Measure.smul_apply, smul_eq_mul, Real.volume_Icc]
  finiteness

theorem frequency_box_real (k : ℕ) : frequencyMeasure.real (box k) = (k : ℝ) / Real.pi := by
  have hk : 0 ≤ (k : ℝ) - -(k : ℝ) := by
    have hn : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
    linarith
  simp only [measureReal_def, frequencyMeasure, box, Measure.smul_apply, smul_eq_mul,
    Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / (2 * Real.pi)),
    ENNReal.toReal_ofReal hk]
  field_simp [Real.pi_ne_zero] <;> ring

private theorem quadratic_budget (n : ℕ) :
    (n : ℝ) ^ 2 + 2 * n + 3 ≤ 4 * (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ (2 : ℝ), Nat.cast_succ]
    nlinarith [sq_nonneg (n : ℝ)]

private theorem log_block_bound (k : ℕ) :
    Real.log (2 * (4096 * (4 : ℝ) ^ k) + 1) ≤ 12 + 2 * (k + 1 : ℕ) := by
  have hpow : 1 ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  calc
    _ ≤ Real.log (4096 * (4 : ℝ) ^ (k + 1)) := by
      apply Real.log_le_log (by positivity)
      rw [pow_succ]
      linarith
    _ = ((12 : ℝ) + 2 * (k + 1 : ℕ)) * Real.log 2 := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
        show (4096 : ℝ) = 2 ^ 12 by norm_num, show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.log_pow, Real.log_pow]
      push_cast
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])

private theorem block_budget (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * (4 * Real.log (2 * (4096 * (4 : ℝ) ^ k) + 1) + 256) <
      (4096 * (4 : ℝ) ^ k) * (1 / 2 : ℝ) ^ (k + 1) := by
  let n : ℝ := (k + 1 : ℕ)
  have hn : 0 ≤ n := by dsimp [n]; positivity
  have hlog : Real.log (2 * (4096 * (4 : ℝ) ^ k) + 1) ≤ 12 + 2 * n := log_block_bound k
  have hq : n ^ 2 + 2 * n + 3 ≤ 4 * (2 : ℝ) ^ (k + 1) := quadratic_budget _
  have hconst : (4096 * (4 : ℝ) ^ k) * (1 / 2 : ℝ) ^ (k + 1) = 1024 * (2 : ℝ) ^ (k + 1) := by
    rw [pow_succ, pow_succ (2 : ℝ)]
    rw [show (2 : ℝ) ^ k = (4 : ℝ) ^ k * (1 / 2 : ℝ) ^ k by rw [← mul_pow]; norm_num]
    ring
  rw [hconst]
  change n * _ < _
  calc
    _ ≤ n * (4 * (12 + 2 * n) + 256) := mul_le_mul_of_nonneg_left (by linarith) hn
    _ ≤ 152 * (n ^ 2 + 2 * n + 3) := by nlinarith [sq_nonneg n]
    _ ≤ 152 * (4 * (2 : ℝ) ^ (k + 1)) := by linarith
    _ < _ := by
      have hp : 0 < (2 : ℝ) ^ (k + 1) := by positivity
      linarith

/-- The least acceptable index is reached inside an explicit finite block. -/
theorem selected_conductor_bound : IndexBoundTarget := by
  intro k
  induction k with
  | zero => norm_num
  | succ k ih =>
    let M : ℕ := 4096 * 4 ^ k
    let a : ℕ → ℝ := localMellinModeMass (box (k + 1))
    let := finite_frequency_box (k + 1)
    have ha (j : ℕ) : 0 ≤ a j := integral_nonneg (fun _ => sq_nonneg _)
    have hM : 0 < M := by dsimp [M]; positivity
    have hm : ∃ r < M, a (M + r) ≤ (1 / 2 : ℝ) ^ (k + 1) := by
      by_contra! h
      have hlo : (M : ℝ) * (1 / 2 : ℝ) ^ (k + 1) ≤ ∑ r ∈ Finset.range M, a (M + r) := by
        calc
          _ = ∑ _r ∈ Finset.range M, (1 / 2 : ℝ) ^ (k + 1) := by simp
          _ ≤ _ := Finset.sum_le_sum (fun r hr => (h r (Finset.mem_range.mp hr)).le)
      have hsub : (∑ r ∈ Finset.range M, a (M + r)) ≤ ∑ j ∈ Finset.range (2 * M), a j := by
        rw [two_mul, Finset.sum_range_add]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => ha j)
      have hup := full_box_mass_bound (k + 1) (2 * M)
      rw [frequency_box_real] at hup
      have hπ : ((k + 1 : ℕ) : ℝ) / Real.pi ≤ ((k + 1 : ℕ) : ℝ) :=
        div_le_self (by positivity) (by linarith [Real.pi_gt_three])
      have hlog : 0 ≤ 4 * Real.log (((2 * M : ℕ) : ℝ) + 1) + 256 := by
        have hx : 0 ≤ ((2 * M : ℕ) : ℝ) := by positivity
        have hl := Real.log_nonneg (by linarith : 1 ≤ ((2 * M : ℕ) : ℝ) + 1)
        linarith
      have hle := (hlo.trans hsub).trans (hup.trans (mul_le_mul_of_nonneg_right hπ hlog))
      have hlt := block_budget k
      dsimp only [M] at hle
      push_cast at hle
      push_cast at hlt
      linarith
    obtain ⟨r, hr, hmass⟩ := hm
    have hsep : index k + 2 ≤ M + r := ih.trans (Nat.le_add_right M r)
    have hle := index_le_candidate k (M + r) hsep hmass
    change index (k + 1) + 2 ≤ 4096 * 4 ^ (k + 1)
    rw [pow_succ, ← Nat.mul_assoc]
    change index (k + 1) + 2 ≤ M * 4
    omega

/-! ## Entire representatives and their strip norm -/
open CoefficientStabilization

def complexSymbol (i : ℕ) (z : ℂ) : ℂ :=
  1 / ((i + 2 : ℕ) : ℂ) - ((i + 2 : ℕ) : ℂ) ^ (-((1 / 2 : ℂ) + z * Complex.I))

def coreEntire (k : ℕ) (z : ℂ) : ℂ :=
  ∑ i : Fin (index k + 1), (modeMatrix (index k + 1) (Fin.last (index k)) i : ℂ) *
    complexSymbol i.val z

theorem coreEntire_real (k : ℕ) (t : ℝ) : coreEntire k t = arithmeticCore k t := rfl

theorem differentiable_coreEntire (k : ℕ) : Differentiable ℂ (coreEntire k) := by
  have hs (i : ℕ) : Differentiable ℂ (complexSymbol i) := by
    have hn : ((i + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    unfold complexSymbol
    apply (differentiable_const _).sub
    apply Differentiable.const_cpow
    · fun_prop
    · exact Or.inl hn
  exact Differentiable.fun_sum fun i _ => (differentiable_const _).mul (hs i.val)

private theorem coefficient_abs_bound {n : ℕ} (j i : Fin n) :
    |modeMatrix n j i| ≤ 2 * (((i.val + 2 : ℕ) : ℝ) + 1) * Real.sqrt (i.val + 2 : ℕ) := by
  let q := i.val + 2
  have hpair : inner ℝ (residueMode j.val) (coefficientDual i.val) = modeMatrix n j i := by
    rw [real_inner_comm]
    simp only [coefficientDual, inner_neg_left, mobiusRieszHilbert_inner,
      modeMatrix, modeCoefficient, coefficientCLM, _root_.neg_apply]
  have hle : |modeMatrix n j i| ≤ ‖coefficientDual i.val‖ := by
    simpa only [← hpair, ← Real.norm_eq_abs, residueMode_orthonormal.norm_eq_one j.val, one_mul]
      using norm_inner_le_norm (𝕜 := ℝ) (residueMode j.val) (coefficientDual i.val)
  refine hle.trans ?_
  change ‖coefficientDual i.val‖ ≤ 2 * ((q : ℝ) + 1) * Real.sqrt q
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [coefficientDual_norm_sq, mul_pow, Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ _a ∈ Finset.Icc 1 q, 4 * ((q : ℝ) + 1) ^ 2 := by
      apply Finset.sum_le_sum
      intro a ha
      have hq : (a : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ha).2
      have hb : (a : ℝ) * ((a : ℝ) + 1) ≤ ((q : ℝ) + 1) ^ 2 := by
        rw [sq]
        exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      have hd := pow_le_pow_left₀ (abs_nonneg _) (dualCoeff_abs_le_two (i.val + 2) a) 2
      rw [sq_abs] at hd
      exact (mul_le_mul hb hd (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)
    _ = _ := by simp [q, Nat.card_Icc]; ring

private theorem symbol_strip_bound (i : ℕ) {z : ℂ} (hz : z.im ≤ 1) :
    ‖complexSymbol i z‖ ≤ 2 * Real.sqrt (i + 2 : ℕ) := by
  let q : ℝ := (i + 2 : ℕ)
  have hq : 1 ≤ q := by
    dsimp only [q]
    exact_mod_cast (show 1 ≤ i + 2 by omega)
  have hp : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have ha : (-(1 / 2 + z * Complex.I)).re ≤ (1 / 2 : ℝ) := by
    simp [Complex.mul_re] <;> linarith
  have hpow : ‖(q : ℂ) ^ (-(1 / 2 + z * Complex.I))‖ ≤ Real.sqrt q := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hp, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hq ha
  have hrec : ‖1 / (q : ℂ)‖ ≤ 1 := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp.le]
    exact (div_le_one hp).2 hq
  have hroot : 1 ≤ Real.sqrt q := by simpa using Real.sqrt_le_sqrt hq
  change ‖1 / (q : ℂ) - (q : ℂ) ^ (-(1 / 2 + z * Complex.I))‖ ≤ 2 * Real.sqrt q
  exact (norm_sub_le _ _).trans (by linarith)

theorem coreEntire_strip_conductor (k : ℕ) {z : ℂ} (hz : z.im ≤ 1) :
    ‖coreEntire k z‖ ≤ 8 * ((index k + 2 : ℕ) : ℝ) ^ 3 := by
  let n := index k + 1
  let L : ℝ := (index k + 2 : ℕ)
  have hL : 1 ≤ L := by
    dsimp only [L]
    exact_mod_cast (show 1 ≤ index k + 2 by omega)
  have hterm (i : Fin n) : ‖(modeMatrix n (Fin.last (index k)) i : ℂ) * complexSymbol i.val z‖ ≤
      8 * L ^ 2 := by
    let q : ℝ := (i.val + 2 : ℕ)
    have hq : q ≤ L := by
      dsimp only [q, L]
      exact_mod_cast (show i.val + 2 ≤ index k + 2 by have hi := i.isLt; dsimp [n] at hi; omega)
    have hroot := Real.sqrt_le_sqrt hq
    have hc : |modeMatrix n (Fin.last (index k)) i| ≤ 4 * L * Real.sqrt L :=
      (coefficient_abs_bound _ _).trans (mul_le_mul (by change 2 * (q + 1) ≤ 4 * L; linarith)
        hroot (Real.sqrt_nonneg _) (by linarith))
    have hs := (symbol_strip_bound i.val hz).trans (mul_le_mul_of_nonneg_left hroot (by norm_num : (0 : ℝ) ≤ 2))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul hc hs (norm_nonneg _) (by positivity)).trans_eq ?_
    calc
      _ = 8 * L * (Real.sqrt L) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt (by linarith : 0 ≤ L)]; ring
  unfold coreEntire
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hterm i).trans ?_)
  change (∑ _i : Fin n, 8 * L ^ 2) ≤ 8 * L ^ 3
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn : (n : ℝ) ≤ L := by
    dsimp only [L]
    exact_mod_cast (show n ≤ index k + 2 by dsimp [n]; omega)
  exact (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 8 * L ^ 2)).trans_eq (by ring)

theorem coreEntire_strip_bound (k : ℕ) {z : ℂ} (hz : z.im ≤ 1) :
    ‖coreEntire k z‖ ≤ (2 : ℝ) ^ (39 + 6 * k) := by
  have h : ((index k + 2 : ℕ) : ℝ) ≤ 4096 * (4 : ℝ) ^ k := by
    exact_mod_cast selected_conductor_bound k
  refine (coreEntire_strip_conductor k hz).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) h 3) (by norm_num : (0 : ℝ) ≤ 8)).trans_eq ?_)
  calc
    _ = (8 * 4096 ^ 3 : ℝ) * (4 ^ 3 : ℝ) ^ k := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm k 3, pow_mul]
      ring
    _ = _ := by rw [pow_add, pow_mul]; norm_num

/-- Taylor coefficients in complex frequency about a real center. -/
def coreTaylorCoeff (k : ℕ) (c : ℝ) (n : ℕ) : ℂ :=
  (n.factorial : ℂ)⁻¹ * iteratedDeriv n (coreEntire k) (c : ℂ)

theorem coreTaylorCoeff_norm (k : ℕ) (c : ℝ) (n : ℕ) :
    ‖coreTaylorCoeff k c n‖ ≤ (2 : ℝ)^(39 + 6*k) := by
  have hs (z : ℂ) (hz : z ∈ Metric.sphere (c : ℂ) 1) :
      ‖coreEntire k z‖ ≤ (2 : ℝ)^(39 + 6*k) := by
    have h := Complex.abs_im_le_norm (z - (c : ℂ))
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero, mem_sphere_iff_norm.mp hz] at h
    exact coreEntire_strip_bound k ((le_abs_self _).trans h)
  have he := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
    (by norm_num : (0 : ℝ) < 1) (differentiable_coreEntire k).diffContOnCl hs
  simp only [one_pow, div_one] at he
  rw [coreTaylorCoeff, norm_mul, norm_inv, Complex.norm_natCast, ← div_eq_inv_mul]
  exact (div_le_iff₀ (by positivity)).2 (he.trans_eq (mul_comm _ _))

theorem coreTaylor_tail (k : ℕ) (c t : ℝ) (N : ℕ) {ρ : ℝ} (hd : |t-c| ≤ ρ) (hr : ρ ≤ 1/2) :
    ‖arithmeticCore k t - ∑ n ∈ Finset.range N, coreTaylorCoeff k c n *
        ((t : ℂ) - (c : ℂ)) ^ n‖ ≤ (2 : ℝ)^(39+6*k) * (2 * ρ^N) := by
  let B : ℝ := 2^(39+6*k)
  let g (n : ℕ) := coreTaylorCoeff k c n * ((t : ℂ) - (c : ℂ)) ^ n
  have hρ := (abs_nonneg _).trans hd
  have hgeo : HasSum (fun n : ℕ => B * ρ^(n+N)) (B * ((1-ρ)⁻¹ * ρ^N)) := by
    simpa only [pow_add] using
      ((hasSum_geometric_of_lt_one hρ (by linarith : ρ < 1)).mul_right (ρ^N)).mul_left B
  have hdist : ‖(t : ℂ) - (c : ℂ)‖ ≤ ρ := by
    rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hg (n : ℕ) : ‖g n‖ ≤ B * ρ^n := by
    change ‖coreTaylorCoeff k c n * ((t : ℂ) - (c : ℂ)) ^ n‖ ≤ _
    rw [norm_mul, norm_pow]
    exact mul_le_mul (coreTaylorCoeff_norm k c n) (pow_le_pow_left₀ (norm_nonneg _) hdist n)
      (by positivity) (by dsimp [B]; positivity)
  have hs : HasSum g (arithmeticCore k t) := by
    simpa only [g, coreTaylorCoeff, smul_eq_mul, coreEntire_real, mul_assoc, mul_left_comm, mul_comm]
      using Complex.hasSum_taylorSeries_of_entire (differentiable_coreEntire k) (c : ℂ) (t : ℂ)
  have hsplit := hs.summable.sum_add_tsum_nat_add N
  rw [hs.tsum_eq] at hsplit
  have htail : arithmeticCore k t - ∑ n ∈ Finset.range N, g n = ∑' n : ℕ, g (n + N) := by
    rw [← hsplit]; abel
  change ‖arithmeticCore k t - ∑ n ∈ Finset.range N, g n‖ ≤ _
  rw [htail]
  have habs := Summable.of_nonneg_of_le (fun n => norm_nonneg (g (n+N))) (fun n => hg (n+N)) hgeo.summable
  refine (norm_tsum_le_tsum_norm habs).trans ((habs.tsum_le_tsum (fun n => hg _) hgeo.summable).trans ?_)
  rw [hgeo.tsum_eq]
  have hinv : (1-ρ)⁻¹ ≤ 2 := by
    rw [← one_div, div_le_iff₀ (by linarith : 0 < 1-ρ)]
    linarith
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv (by positivity)) (by dsimp [B]; positivity)

/-- The degree `39 + 7 * k` Taylor polynomial resolves the k-th core to its
mass-budget scale. Cauchy's estimate is taken on unit circles about real centers. -/
theorem core_taylor_approximation : TaylorApproximationTarget := by
  intro k c r _ hr
  let d := 39 + 7 * k
  let a := coreTaylorCoeff k c
  let P : Polynomial ℂ := ∑ n ∈ Finset.range (d + 1),
    Polynomial.C (a n) * (Polynomial.X - Polynomial.C (c : ℂ)) ^ n
  refine ⟨P, ?_, ?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro n hn
    have hdeg : (Polynomial.X - Polynomial.C (c : ℂ)).natDegree ≤ 1 :=
      (Polynomial.natDegree_X_sub_C (c : ℂ)).le
    calc
      _ ≤ ((Polynomial.X - Polynomial.C (c : ℂ)) ^ n).natDegree := Polynomial.natDegree_C_mul_le ..
      _ ≤ n * (Polynomial.X - Polynomial.C (c : ℂ)).natDegree := Polynomial.natDegree_pow_le
      _ ≤ d := (Nat.mul_le_mul_left n hdeg).trans (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hn))
  · intro t ht
    let g (n : ℕ) := a n * ((t : ℂ) - (c : ℂ)) ^ n
    have hdist : |t - c| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have heval : P.eval (t : ℂ) = ∑ n ∈ Finset.range (d + 1), g n := by
      simp [P, g, Polynomial.eval_finsetSum]
    rw [heval]
    refine (coreTaylor_tail k c t (d+1) hdist le_rfl).trans ?_
    change 2 ^ (39 + 6 * k) * (2 * (1 / 2 : ℝ) ^ (39 + 7 * k + 1)) ≤ _
    rw [show 39 + 7 * k + 1 = (39 + 6 * k) + k + 1 by omega,
      pow_succ (1 / 2 : ℝ) ((39 + 6 * k) + k), pow_add (1 / 2 : ℝ) (39 + 6 * k) k]
    have hc : (2 : ℝ) ^ (39 + 6 * k) * (1 / 2 : ℝ) ^ (39 + 6 * k) = 1 := by
      rw [← mul_pow]; norm_num
    apply le_of_eq
    calc
      _ = ((2 : ℝ) ^ (39 + 6 * k) * (1 / 2 : ℝ) ^ (39 + 6 * k)) * (1 / 2 : ℝ) ^ k := by ring
      _ = _ := by rw [hc, one_mul]

/-- At every finite-order zero the envelope also has a matching lower bound
on a full interval. This supplies the weighted local norm in the paper. -/
theorem envelope_local_norm_lower (c : ℝ) (m : ℕ)
    (hm : analyticOrderAt riemannZeta (criticalPoint c) = m) :
    ∃ b r : ℝ, 0 < b ∧ 0 < r ∧ ∀ t, |t - c| < r →
      b * |t - c| ^ m ≤ ‖zetaEnvelope t‖ := by
  obtain ⟨g, hg, hn, he⟩ := zetaEnvelope_local_factor c m hm
  let b := ‖g (criticalPoint c)‖ / 2
  have hpos : 0 < ‖g (criticalPoint c)‖ := norm_pos_iff.mpr hn
  have hc : Continuous criticalPoint := by unfold criticalPoint; fun_prop
  have hb : ∀ᶠ t in 𝓝 c, b < ‖g (criticalPoint t)‖ :=
    (hg.continuousAt.norm.tendsto.comp (hc.tendsto c)).eventually
      (Ioi_mem_nhds (by dsimp [b]; linarith))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (he.and hb)
  refine ⟨b, r, by dsimp [b]; positivity, hr, fun t ht => ?_⟩
  obtain ⟨heq, hlt⟩ := hball (by rwa [Metric.mem_ball, Real.dist_eq])
  rw [heq, norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left hlt.le (pow_nonneg (abs_nonneg _) _))

theorem volume_feature_mass (J : Set ℝ) (k : ℕ) :
    (∫ t in J, ‖feature k t‖ ^ 2) = (2 * Real.pi) * mass J k := by
  change _ = (2 * Real.pi) * ∫ t in J, ‖feature k t‖ ^ 2 ∂frequencyMeasure
  rw [frequencyMeasure, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  field_simp [Real.pi_ne_zero]

/-- The selected local mass budget holds on a fixed interval at every rank
after a constant absorbs its finite initial prefix. -/
theorem interval_mass_budget (c r : ℝ) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ k : ℕ,
      (∫ t in Set.Icc (c - r) (c + r), ‖feature k t‖ ^ 2) ≤ S * (1 / 2 : ℝ) ^ k := by
  let J := Set.Icc (c - r) (c + r)
  obtain ⟨R, hR⟩ := exists_nat_ge (|c| + |r|)
  let a (j : ℕ) := mass J j / (1 / 2 : ℝ) ^ j
  let S := 1 + ∑ j ∈ Finset.range R, a j
  have ha (j : ℕ) : 0 ≤ a j := div_nonneg (mass_nonneg J j) (by positivity)
  have hS : 1 ≤ S := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => ha j)
  refine ⟨2 * Real.pi * S, mul_nonneg (by positivity) (by linarith), fun k => ?_⟩
  rw [volume_feature_mass, mul_assoc (2 * Real.pi) S]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases hk : k < R
  · apply (div_le_iff₀ (by positivity)).1
    exact (Finset.single_le_sum (fun j _ => ha j) (Finset.mem_range.mpr hk)).trans
      (le_add_of_nonneg_left zero_le_one)
  · have hsub : J ⊆ box k := by
      have hRk : (R : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_not_gt hk
      intro t ht
      constructor <;> linarith [ht.1, ht.2, le_abs_self c, neg_abs_le c, le_abs_self r]
    exact ((mass_mono hsub k).trans (mass_box k)).trans
      (le_mul_of_one_le_left (by positivity) hS)

/-- Transfer the weighted physical mass to the approximating polynomial.
The error constant is uniform in the selected mode and its polynomial. -/
private theorem weighted_approximation_energy {m : ℕ} {c r b : ℝ} (hr : r ≤ 1)
    (hb : 0 < b) (henv : ∀ x ∈ Set.Icc (c-r) (c+r), b * |x-c| ^ m ≤ ‖zetaEnvelope x‖) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (k : ℕ) (P : Polynomial ℂ),
      (∀ x ∈ Set.Icc (c-r) (c+r), ‖arithmeticCore k x - P.eval (x : ℂ)‖ ≤ (1 / 2 : ℝ)^k) →
      (∫ x in Set.Icc (c-r) (c+r), |x-c| ^ (2*m) * ‖P.eval (x : ℂ)‖ ^ 2) ≤ M * (1 / 2 : ℝ)^k := by
  let J := Set.Icc (c-r) (c+r)
  obtain ⟨S, hS, hs⟩ := interval_mass_budget c r
  let B := 2 * b⁻¹ ^ 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B * S + 2 * volume.real J, by positivity, fun k P hP => ?_⟩
  let e := (1 / 2 : ℝ)^k
  have he : 0 ≤ e := by dsimp [e]; positivity
  have he1 : e ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hleft : Continuous (fun x : ℝ => |x-c| ^ (2*m) * ‖P.eval (x : ℂ)‖ ^ 2) :=
    ((continuous_id.sub continuous_const).abs.pow _).mul ((P.continuous.comp Complex.continuous_ofReal).norm.pow _)
  have hf : Continuous (fun x => ‖feature k x‖ ^ 2) := (modeFeature_continuous (index k)).norm.pow 2
  have hfI := (hf.const_mul B).integrableOn_Icc (μ := volume) (a := c-r) (b := c+r)
  have hcI : IntegrableOn (fun _ : ℝ => 2 * e ^ 2) J volume :=
    continuous_const.integrableOn_Icc
  have hle (x : ℝ) (hx : x ∈ J) : |x-c| ^ (2*m) * ‖P.eval (x : ℂ)‖ ^ 2 ≤
      B * ‖feature k x‖ ^ 2 + 2 * e ^ 2 := by
    let w := |x-c| ^ m
    have hw : 0 ≤ w := pow_nonneg (abs_nonneg _) _
    have hw1 : w ≤ 1 := pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    have hden : w ≤ b⁻¹ * ‖zetaEnvelope x‖ := by
      rw [← div_eq_inv_mul]
      exact (le_div_iff₀ hb).2 ((mul_comm _ _).le.trans (henv x hx))
    have hph : ‖feature k x‖ = ‖zetaEnvelope x‖ * ‖arithmeticCore k x‖ := by
      rw [feature_factorization, norm_mul]
    have heval : ‖P.eval (x : ℂ)‖ ≤ ‖arithmeticCore k x‖ + e := by
      have hn := norm_sub_norm_le (P.eval (x : ℂ)) (arithmeticCore k x)
      rw [norm_sub_rev] at hn
      linarith [hP x hx]
    have hl : w * ‖P.eval (x : ℂ)‖ ≤ b⁻¹ * ‖feature k x‖ + e := by
      calc
        _ ≤ w * (‖arithmeticCore k x‖ + e) := mul_le_mul_of_nonneg_left heval hw
        _ ≤ (b⁻¹ * ‖zetaEnvelope x‖) * ‖arithmeticCore k x‖ + e := by
          rw [mul_add]
          exact add_le_add (mul_le_mul_of_nonneg_right hden (norm_nonneg _))
            (mul_le_of_le_one_left he hw1)
        _ = _ := by rw [hph]; ring
    have hsquare := pow_le_pow_left₀ (mul_nonneg hw (norm_nonneg _)) hl 2
    have hpow : |x-c| ^ (2*m) = w ^ 2 := by rw [Nat.mul_comm 2 m, pow_mul]
    rw [hpow]
    dsimp only [B]
    nlinarith only [hsquare, sq_nonneg (b⁻¹ * ‖feature k x‖ - e)]
  calc
    _ ≤ ∫ x in J, B * ‖feature k x‖ ^ 2 + 2 * e ^ 2 :=
      setIntegral_mono_on hleft.integrableOn_Icc (hfI.add hcI) measurableSet_Icc hle
    _ = B * (∫ x in J, ‖feature k x‖ ^ 2) + volume.real J * (2 * e ^ 2) := by
      rw [integral_add hfI hcI, integral_const_mul, setIntegral_const, smul_eq_mul]
    _ ≤ B * (S * e) + volume.real J * (2 * e) :=
      add_le_add (mul_le_mul_of_nonneg_left (hs k) hB)
        (mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg he (sub_nonneg.mpr he1)]) (by positivity))
    _ = _ := by ring

/-- The remaining real-variable inequality alone suffices for the sharp local
estimate. The factorization order and quantitative Taylor approximation are internal. -/
theorem localModeEstimate_of_weightedPolynomial (hw : WeightedPolynomialTarget) : LocalModeEstimateTarget := by
  intro c m hm
  obtain ⟨b, δ, hb, hδ, henv⟩ := envelope_local_norm_lower c m hm
  let r := min (δ / 2) (1 / 2)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  have hrδ : r < δ := (min_le_left _ _).trans_lt (by linarith)
  have hr2 : r ≤ 1 / 2 := min_le_right _ _
  have hen : ∀ x ∈ Set.Icc (c-r) (c+r), b * |x-c| ^ m ≤ ‖zetaEnvelope x‖ := by
    intro x hx
    exact henv x (abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  obtain ⟨M, hM, henergy⟩ := weighted_approximation_energy (by linarith : r ≤ 1) hb hen
  obtain ⟨C, hC, hpoly⟩ := hw r m hr
  let a := 2*m+1
  let D := 2 * ((C * (40 : ℝ)^a)^2 * M + 1)
  refine ⟨r, hr, D, by dsimp [D]; positivity, fun k t ht => ?_⟩
  obtain ⟨P, hdeg, hP⟩ := core_taylor_approximation k c r hr hr2
  let e := (1 / 2 : ℝ)^k
  let v := ((k : ℝ)+1)^a
  let I := ∫ x in Set.Icc (c-r) (c+r), |x-c|^(2*m) * ‖P.eval (x : ℂ)‖^2
  have hI : 0 ≤ I := integral_nonneg fun _ => by positivity
  have hv : 1 ≤ v := one_le_pow₀ (by have hn := Nat.cast_nonneg (α := ℝ) k; linarith)
  have hv0 : 0 ≤ v := zero_le_one.trans hv
  have he : 0 ≤ e := by dsimp [e]; positivity
  have he1 : e ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hd : (P.natDegree : ℝ) + 1 ≤ 40 * ((k : ℝ) + 1) := by
    have hd' : (P.natDegree : ℝ) ≤ 39 + 7 * (k : ℝ) := by exact_mod_cast hdeg
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hp : ‖P.eval (t : ℂ)‖ ≤ (C * 40^a) * v * Real.sqrt I := by
    refine (hpoly c P t ht).trans ?_
    rw [show C * 40^a * v = C * (40 * ((k : ℝ)+1))^a by dsimp [v]; rw [mul_pow]; ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hd a) hC.le) (Real.sqrt_nonneg _)
  have hp2 := pow_le_pow_left₀ (norm_nonneg _) hp 2
  rw [mul_pow, Real.sq_sqrt hI] at hp2
  have hbound : ‖P.eval (t : ℂ)‖^2 ≤ ((C * 40^a) * v)^2 * (M * e) :=
    hp2.trans (mul_le_mul_of_nonneg_left (henergy k P hP) (sq_nonneg _))
  have hh := norm_sub_norm_le (arithmeticCore k t) (P.eval (t : ℂ))
  have hAP : ‖arithmeticCore k t‖ ≤ ‖P.eval (t : ℂ)‖ + e := by linarith [hP t ht]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hAP 2
  have he2 : e^2 ≤ e := by nlinarith [mul_nonneg he (sub_nonneg.mpr he1)]
  have hev : e ≤ v^2 * e := le_mul_of_one_le_left he (one_le_pow₀ hv)
  have hvpow : ((k : ℝ)+1)^(4*m+2) = v^2 := by
    rw [show 4*m+2 = a*2 by dsimp [a]; omega, pow_mul]
  rw [hvpow]
  change ‖arithmeticCore k t‖ ^ 2 ≤ (2 * ((C * 40 ^ a) ^ 2 * M + 1)) * v ^ 2 * e
  nlinarith only [hsq, hbound, he2, hev, sq_nonneg (‖P.eval (t : ℂ)‖ - e)]

theorem zeta_order_finite (c : ℝ) : ∃ m : ℕ, analyticOrderAt riemannZeta (criticalPoint c) = m := by
  let o := analyticOrderAt riemannZeta (criticalPoint c)
  refine ⟨o.toNat, (ENat.coe_toNat ?_).symm⟩
  intro h
  have hc : Continuous criticalPoint := by unfold criticalPoint; fun_prop
  have he := (hc.tendsto c).eventually (analyticOrderAt_eq_top.mp h)
  have hv : ∀ᵐ t ∂(volume : Measure ℝ), riemannZeta (criticalPoint t) ≠ 0 :=
    (Measure.ae_ennreal_smul_measure_iff (c := ENNReal.ofReal (1 / (2 * Real.pi)))
      (by positivity)).1 zeta_ne_zero_ae
  have hd := Measure.dense_of_ae hv
  have hfreq : ∃ᶠ t in 𝓝 c, riemannZeta (criticalPoint t) ≠ 0 :=
    mem_closure_iff_frequently.mp (hd c)
  exact hfreq (he.mono fun _ ht hn => hn ht)

private theorem summable_shifted_pow (d : ℕ) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) ^ d * (1 / 2 : ℝ) ^ k) := by
  have h := (summable_nat_add_iff 1).2
    (summable_pow_mul_geometric_of_norm_lt_one d (r := (1 / 2 : ℝ)) (by norm_num))
  refine (h.mul_right 2).congr fun k => ?_
  change ((↑(k + 1) : ℝ) ^ d * (1 / 2 : ℝ) ^ (k + 1)) * 2 =
    ((k : ℝ) + 1) ^ d * (1 / 2 : ℝ) ^ k
  rw [Nat.cast_add, Nat.cast_one, pow_succ (1 / 2 : ℝ) k]
  ring

theorem summable_finite_majorant {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (h : ∀ i, Summable (f i)) : Summable (fun k => ∑ i ∈ s, f i k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (h i).add ih

/-- Finitely many neighborhoods suffice for summability on every bounded window. -/
theorem compactSquare_of_local (hlocal : LocalModeEstimateTarget) : CompactSquareTarget := by
  classical
  choose m hm using zeta_order_finite
  choose r hr D hD hle using fun c => hlocal c (m c) (hm c)
  let U (c : ℝ) := Set.Ioo (c - r c) (c + r c)
  let v (c : ℝ) (k : ℕ) := D c * (((k : ℝ) + 1) ^ (4 * m c + 2) * (1 / 2 : ℝ) ^ k)
  have hs (c : ℝ) : Summable (v c) := (summable_shifted_pow _).mul_left _
  intro R
  obtain ⟨s, hcover⟩ := (isCompact_Icc : IsCompact (box R)).elim_finite_subcover U
    (fun _ => isOpen_Ioo) (fun t _ => Set.mem_iUnion.2 ⟨t, by
      change t - r t < t ∧ t < t + r t
      constructor <;> linarith [hr t]⟩)
  refine ⟨fun k => ∑ c ∈ s, v c k, summable_finite_majorant s v hs, ?_⟩
  intro k t ht
  obtain ⟨c, hc⟩ := Set.mem_iUnion.mp (hcover ht)
  obtain ⟨hcS, htc⟩ := Set.mem_iUnion.mp hc
  have hb := hle c k t ⟨htc.1.le, htc.2.le⟩
  refine (hb.trans_eq (mul_assoc _ _ _)).trans ?_
  exact Finset.single_le_sum (f := fun a => v a k)
    (fun a _ => by
      have hpos := hD a
      dsimp [v]
      positivity) hcS

/-- A compact squared-mode majorant suffices for local uniform convergence and
joint continuity of the canonical Gram representative. -/
theorem uniformKernel_of_compact (h : CompactSquareTarget) : UniformKernelTarget := by
  let f (k : ℕ) (p : ℝ × ℝ) := arithmeticCore k p.1 * star (arithmeticCore k p.2)
  have hsum (p : ℝ × ℝ) : (∑' k, f k p) = coreKernel p.1 p.2 :=
    (core_kernel_hasSum (coreGood_everywhere_of_compact h p.1)
      (coreGood_everywhere_of_compact h p.2)).tsum_eq
  have hbox (R : ℕ) : ContinuousOn (fun p : ℝ × ℝ => coreKernel p.1 p.2) ((box R) ×ˢ (box R)) ∧
      TendstoUniformlyOn (fun N (p : ℝ × ℝ) => coreKernelN N p.1 p.2)
        (fun p => coreKernel p.1 p.2) atTop ((box R) ×ˢ (box R)) := by
    obtain ⟨M, hm, hb⟩ := h R
    have hf (k) (p : ℝ × ℝ) (hp : p ∈ (box R) ×ˢ (box R)) : ‖f k p‖ ≤ M k := by
      change ‖arithmeticCore k p.1 * star (arithmeticCore k p.2)‖ ≤ M k
      rw [norm_mul, norm_star]
      nlinarith [sq_nonneg (‖arithmeticCore k p.1‖ - ‖arithmeticCore k p.2‖),
        hb k p.1 hp.1, hb k p.2 hp.2]
    have hc (k) : Continuous (f k) :=
      ((coreMode_continuous k).comp continuous_fst).mul
        (((coreMode_continuous k).comp continuous_snd).star)
    constructor
    · simpa only [hsum] using continuousOn_tsum (fun k => (hc k).continuousOn) hm hf
    · simpa only [hsum, coreKernelN, f] using tendstoUniformlyOn_tsum_nat hm hf
  refine ⟨continuous_iff_continuousAt.mpr ?_, fun R => (hbox R).2⟩
  intro p
  obtain ⟨R, hR⟩ := exists_nat_gt (max |p.1| |p.2|)
  have h1 := abs_lt.mp ((le_max_left _ _).trans_lt hR)
  have h2 := abs_lt.mp ((le_max_right _ _).trans_lt hR)
  exact ((hbox R).1 p (show p ∈ (box R) ×ˢ (box R) from
    ⟨⟨h1.1.le, h1.2.le⟩, ⟨h2.1.le, h2.2.le⟩⟩)).continuousAt
    (prod_mem_nhds (Icc_mem_nhds h1.1 h1.2) (Icc_mem_nhds h2.1 h2.2))

end RiemannResearch.RH.Pareto.SparseMellin.ArithmeticCore
