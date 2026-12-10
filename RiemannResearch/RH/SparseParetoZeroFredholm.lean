import RiemannResearch.RH.SparseParetoZeroQuadrature
import RiemannResearch.RH.SparseParetoCoreLimits
import RiemannResearch.RH.ParetoOccupationFredholm
import RiemannResearch.Probability.BernoulliFiniteSelection
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Simultaneous rank and height limits for zero quadrature

The all-height sparse-core estimate supplies one summable upper bound for
the squared features on the macroscopic unit window. Each empirical Gram
minor obeys Hadamard's inequality for this same bound. Dominated convergence
over finite subsets removes any rate restriction between the mode cutoff and
the height cutoff.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology BigOperators ComplexConjugate

namespace RiemannResearch.RH.Pareto.SparseMellin.ZeroQuadrature
open RiemannResearch.Analysis.ActualZeroOrdinate
open MellinFrequency
open RiemannResearch.Probability.FiniteSelection

private def entry (T : ℝ) (i j : ℕ) : ℂ :=
  quadrature T (fun t => conj (feature i t) * feature j t)

private def empiricalMinor (T : ℝ) (s : Finset ℕ) : ℂ :=
  (Matrix.of (fun i j : s => entry T i.val j.val)).det

private theorem empiricalMinor_tendsto (s : Finset ℕ) :
    Tendsto (fun T => empiricalMinor T s) atTop (𝓝 (localMinor (Ioc 0 1) s)) := by
  let B : Set ℝ := Ioc 0 1
  have hlim : Tendsto (fun T => Matrix.of (fun i j : s => entry T i.val j.val)) atTop
      (𝓝 (Matrix.gram ℂ (fun i : s => column B i.val))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    have hc (k : ℕ) : Continuous (feature k) := modeFeature_continuous (index k)
    have h := quadrature_tendsto (fun t => conj (feature i.val t) * feature j.val t)
      ((Complex.continuous_conj.comp (hc i.val)).mul (hc j.val))
    have he : (∫ t in B, conj (feature i.val t) * feature j.val t ∂frequencyMeasure) =
        inner ℂ (column B i.val) (column B j.val) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [column_ae B i.val, column_ae B j.val] with t hi hj
      rw [hi, hj]
      simp [RCLike.inner_apply, mul_comm]
    change Tendsto (fun T => entry T i.val j.val) atTop
      (𝓝 (inner ℂ (column B i.val) (column B j.val)))
    rw [← he]
    exact h
  exact (continuous_id.matrix_det.tendsto _).comp hlim

private theorem feature_majorant :
    ∃ M : ℕ → ℝ, Summable M ∧ (∀ k, 0 ≤ M k) ∧
      ∀ k x, x ∈ Icc (0 : ℝ) 1 → ‖feature k x‖ ^ 2 ≤ M k := by
  obtain ⟨A, hA, hpoint⟩ := ArithmeticCore.compactSquare 1
  obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).bddAbove_image
    (ArithmeticCore.continuous_envelope.norm.pow 2).continuousOn
  have hbox (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : x ∈ box 1 := by
    change -((1 : ℕ) : ℝ) ≤ x ∧ x ≤ ((1 : ℕ) : ℝ)
    exact ⟨(by norm_num : -((1 : ℕ) : ℝ) ≤ 0).trans hx.1, by simpa using hx.2⟩
  have hA0 (k) : 0 ≤ A k := (sq_nonneg _).trans (hpoint k 0 (hbox 0 ⟨le_rfl, zero_le_one⟩))
  refine ⟨fun k => |C| * A k, hA.mul_left _, fun k => mul_nonneg (abs_nonneg _) (hA0 k), ?_⟩
  intro k x hx
  rw [feature_factorization, norm_mul, mul_pow]
  exact mul_le_mul ((hC ⟨x,hx,rfl⟩).trans (le_abs_self C)) (hpoint k x (hbox x hx))
    (sq_nonneg _) (abs_nonneg _)

private theorem empiricalMinor_bound {M : ℕ → ℝ} (hM : ∀ k x, x ∈ Icc (0 : ℝ) 1 →
    ‖feature k x‖ ^ 2 ≤ M k) {T : ℝ} (hT : 0 < T) (hD : 0 < Ncount 0 T) (s : Finset ℕ) :
    ‖empiricalMinor T s‖ ≤ ∏ k ∈ s, (1 / (2 * Real.pi)) * M k := by
  classical
  let d : ℝ := (1 / (2 * Real.pi)) * (Ncount 0 T : ℝ)⁻¹
  let raw (k : ℕ) : EuclideanSpace ℂ (Copies T) :=
    WithLp.toLp 2 (fun c => feature k (copyOrdinate T c / T))
  let v (k : ℕ) : EuclideanSpace ℂ (Copies T) := (Real.sqrt d : ℂ) • raw k
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hs : (Real.sqrt d : ℂ) * (Real.sqrt d : ℂ) = (d : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hd
  have hraw (i j : ℕ) : inner ℂ (raw i) (raw j) =
      ∑ c : Copies T, conj (feature i (copyOrdinate T c / T)) *
        feature j (copyOrdinate T c / T) := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro c _
    change feature j (copyOrdinate T c / T) * conj (feature i (copyOrdinate T c / T)) = _
    exact mul_comm _ _
  have he (i j : ℕ) : inner ℂ (v i) (v j) = entry T i j := by
    change inner ℂ ((Real.sqrt d : ℂ) • raw i) ((Real.sqrt d : ℂ) • raw j) = _
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, hs, hraw]
    simp only [entry, quadrature, Complex.real_smul, d, Complex.ofReal_mul, mul_assoc]
  have hvs (k : ℕ) : ‖v k‖ ^ 2 ≤ (1 / (2 * Real.pi)) * M k := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), he]
    change (entry T k k).re ≤ (1 / (2 * Real.pi)) * M k
    have hself (z : ℂ) : conj z * z = ((‖z‖^2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [entry, quadrature, hself, Complex.smul_re, Complex.re_sum, Complex.ofReal_re,
      smul_eq_mul]
    have hsum : (∑ c : Copies T, ‖feature k (copyOrdinate T c / T)‖ ^ 2) ≤
        (Ncount 0 T : ℝ) * M k := by
      calc
        _ ≤ ∑ _ : Copies T, M k := by
          apply Finset.sum_le_sum
          intro c _
          have hm := mem_cutoff.mp c.1.property
          exact hM k _ ⟨div_nonneg hm.2.1.le hT.le, (div_le_one hT).mpr hm.2.2⟩
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, card_copies, nsmul_eq_mul]
    have hN : (Ncount 0 T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hD).ne'
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ (Ncount 0 T : ℝ)⁻¹ * ((Ncount 0 T : ℝ) * M k) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by field_simp
  have hG : Matrix.of (fun i j : s => entry T i.val j.val) = Matrix.gram ℂ (fun i : s => v i.val) := by
    ext i j
    exact (he i.val j.val).symm
  rw [empiricalMinor, hG]
  calc
    _ ≤ ∏ i : s, ‖v i.val‖ ^ 2 := gram_det_bound (fun i : s => v i.val)
    _ ≤ ∏ i : s, (1 / (2 * Real.pi)) * M i.val :=
      Finset.prod_le_prod (fun i _ => sq_nonneg _) (fun i _ => hvs i.val)
    _ = _ := Finset.prod_coe_sort s (fun k : ℕ => (1 / (2 * Real.pi)) * M k)

private theorem empirical_expansion (N : ℕ) (T : ℝ) (w : ℂ) :
    occurrenceDet N T w 1 =
      ∑ s ∈ (Finset.range N).powerset, w ^ s.card * empiricalMinor T s := by
  let e : Fin N ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have hJ : Finset.univ.map e = Finset.range N := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_range.mpr i.isLt
    · intro hx
      exact Finset.mem_map.mpr ⟨⟨x, Finset.mem_range.mp hx⟩, Finset.mem_univ _, rfl⟩
  have hG : occurrenceGram N T 1 =
      Matrix.of (fun i j : Fin N => entry T (e i) (e j)) := by
    ext i j
    simp only [occurrenceGram, Pi.one_apply, Complex.ofReal_one, one_mul,
      Matrix.of_apply, entry, quadrature, e, Function.Embedding.coeFn_mk]
  rw [occurrenceDet, hG]
  exact OccupationLaw.det_labelled_minors (entry T) e (Finset.range N) hJ w

/-- Every diverging rank schedule works at every complex parameter, on the same
actual zero samples. The coordinate is the macroscopic height divided by the cutoff. -/
theorem occurrenceDet_tendsto_fredholm {rank : ℝ → ℕ} (hr : Tendsto rank atTop atTop) (w : ℂ) :
    Tendsto (fun T => occurrenceDet (rank T) T w 1) atTop
      (𝓝 (localFredholm (Ioc 0 1) w)) := by
  classical
  obtain ⟨M,hs,h0,hM⟩ := feature_majorant
  let A (k : ℕ) := ‖w‖ * ((1 / (2 * Real.pi)) * M k)
  have hA : Summable A := (hs.mul_left (1 / (2 * Real.pi))).mul_left ‖w‖
  have hA0 (k : ℕ) : 0 ≤ A k := by exact mul_nonneg (norm_nonneg w) (mul_nonneg (by positivity) (h0 k))
  let f (T : ℝ) (s : Finset ℕ) := if s ⊆ Finset.range (rank T) then
    w ^ s.card * empiricalMinor T s else 0
  have hsum (T : ℝ) : (∑' s : Finset ℕ, f T s) = occurrenceDet (rank T) T w 1 := by
    rw [empirical_expansion, tsum_eq_sum (s := (Finset.range (rank T)).powerset)]
    · exact Finset.sum_congr rfl fun s hs' => if_pos (Finset.mem_powerset.mp hs')
    · intro s hs'
      exact if_neg (fun h => hs' (Finset.mem_powerset.mpr h))
  have hterm (s : Finset ℕ) : Tendsto (fun T => f T s) atTop
      (𝓝 (minorTerm (Ioc 0 1) w s)) := by
    apply ((empiricalMinor_tendsto s).const_mul (w ^ s.card)).congr'
    filter_upwards [hr.eventually_ge_atTop (s.sup id + 1)] with T hT
    apply (if_pos ?_).symm
    intro k hk
    exact Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)) hT)
  have hbound : ∀ᶠ T : ℝ in atTop, ∀ s : Finset ℕ, ‖f T s‖ ≤ ∏ k ∈ s, A k := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_count_pos] with T hT hD s
    by_cases h : s ⊆ Finset.range (rank T)
    · simp only [f, if_pos h, norm_mul, norm_pow]
      calc
        _ ≤ ‖w‖ ^ s.card * ∏ k ∈ s, (1 / (2 * Real.pi)) * M k :=
          mul_le_mul_of_nonneg_left (empiricalMinor_bound hM hT hD s) (by positivity)
        _ = _ := by simp [A, Finset.prod_mul_distrib]
    · simp only [f, if_neg h, norm_zero]
      exact Finset.prod_nonneg (fun k _ => hA0 k)
  have h := tendsto_tsum_of_dominated_convergence (summable_products A hA0 hA) hterm hbound
  simpa only [hsum, localFredholm] using h

end RiemannResearch.RH.Pareto.SparseMellin.ZeroQuadrature
