import RiemannResearch.RH.WeilExplicitFormula.ZeroSide.RankTraceMult

/-!
# A trace lower bound for isolated singletons

Use the multiplicity inequality after an exact centering within each
cluster. The residual cost is quadratic in the distance to the centroid.
The matrix estimate allows an indefinite exterior of bounded positive
index. The application to Gabor vectors is in the detector note.
-/

noncomputable section
open Matrix RHLinalg Zeta23.ZeroSide.RankTraceMult
open scoped BigOperators
namespace RiemannResearch.Analysis.CriticalSignDetector

variable {𝕜 : Type*} [RCLike 𝕜] {n ι : Type*}
  {J : ι → Type*} [∀ i, Fintype (J i)]

def clusterWeight (J : ι → Type*) [∀ i, Fintype (J i)] : ι ⊕ Sigma J → ℝ :=
  Sum.elim (fun i => (Fintype.card (J i) : ℝ)) (fun _ => 1)

theorem clusterWeight_nonneg (j : ι ⊕ Sigma J) : 0 ≤ clusterWeight J j := by
  cases j <;> simp [clusterWeight]

def clusterRows (μ : ι → n → 𝕜) (e : Sigma J → n → 𝕜) (j : Sigma J) : n → 𝕜 :=
  μ j.1 + e j

theorem cluster_entry (μ : ι → n → 𝕜) (e : Sigma J → n → 𝕜)
    (he : ∀ i a, ∑ j : J i, e ⟨i, j⟩ a = 0) (a b : n) (i : ι) :
    (∑ j : J i, clusterRows μ e ⟨i, j⟩ a * starRingEnd 𝕜 (clusterRows μ e ⟨i, j⟩ b)) =
      (Fintype.card (J i) : 𝕜) * (μ i a * starRingEnd 𝕜 (μ i b)) +
        ∑ j : J i, e ⟨i, j⟩ a * starRingEnd 𝕜 (e ⟨i, j⟩ b) := by
  simp only [clusterRows, Pi.add_apply, map_add, add_mul, mul_add,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← map_sum,
    he, map_zero, mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

variable [Fintype ι]

/-- Exact covariance decomposition before any estimate. -/
theorem cluster_Pmat [Finite n] (μ : ι → n → 𝕜) (e : Sigma J → n → 𝕜)
    (he : ∀ i a, ∑ j : J i, e ⟨i, j⟩ a = 0) :
    Pmat (fun _ => 1) (clusterRows μ e) = Pmat (clusterWeight J) (Sum.elim μ e) := by
  classical
  letI := Fintype.ofFinite n
  ext a b
  rw [Pmat_apply (fun _ => zero_le_one), Pmat_apply clusterWeight_nonneg,
    Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [clusterWeight, Sum.elim_inl, Sum.elim_inr, RCLike.ofReal_one, one_mul,
    RCLike.ofReal_natCast, cluster_entry μ e he, Finset.sum_add_distrib, Fintype.sum_sigma]

private theorem center_charge (m : ℕ) (hm : 1 ≤ m) (p : ℝ) (hp : m = 1 → p ≤ 1) :
    kc 2 (m * p) ≤ 2 * m + (if m = 1 then 1 else 0) := by
  by_cases h : m = 1
  · subst m
    simp only [Nat.cast_one, one_mul, if_true]
    exact (kc_mono (by norm_num) (hp rfl)).trans (by rw [kc_two_one]; norm_num)
  · have hu : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
    rw [if_neg h, kc]
    linarith only [hu, sq_nonneg (max (2 - (m : ℝ) * p) 0)]

theorem residual_charge (p : ℝ) : kc 2 p ≤ 4 * p := by
  rcases le_total p 2 with h|h
  · rw [kc_of_le h]
    linarith [sq_nonneg p]
  · rw [kc_of_ge h]
    linarith

variable [Fintype n] [DecidableEq n]

/-- N counts all copies including the exterior. An exterior occupying
two copies per positive direction is allowed at no extra charge. -/
theorem cluster_trace (μ : ι → n → 𝕜) (e : Sigma J → n → 𝕜)
    (he : ∀ i a, ∑ j : J i, e ⟨i, j⟩ a = 0)
    (hm : ∀ i, 1 ≤ Fintype.card (J i))
    (hs : ∀ i, Fintype.card (J i) = 1 → xsq μ i ≤ 1)
    {Q : Matrix n n 𝕜} (hQ : Q.IsHermitian) {b : ℕ} (hb : posIndex hQ ≤ b)
    {N : ℝ} (hN : (∑ i, (Fintype.card (J i) : ℝ)) + 2 * b ≤ N) :
    4 * rtrace (Pmat (fun _ => 1) (clusterRows μ e) + Q) -
      frobSq (Pmat (fun _ => 1) (clusterRows μ e) + Q) - 2 * N ≤
      (∑ i, if Fintype.card (J i) = 1 then (1 : ℝ) else 0) + 4 * ∑ j, xsq e j := by
  classical
  rw [cluster_Pmat μ e he]
  have h := rank_trace_mult_k (clusterWeight_nonneg (J := J))
    (Sum.elim μ e) hQ hb (by norm_num : (0 : ℝ) < 2)
  rw [Fintype.sum_sum_type] at h
  have hx (i : ι) : xsq (Sum.elim μ e) (.inl i) = xsq μ i := rfl
  have hy (j : Sigma J) : xsq (Sum.elim μ e) (.inr j) = xsq e j := rfl
  simp only [clusterWeight, Sum.elim_inl, Sum.elim_inr, hx, hy, one_mul] at h
  have hc := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => center_charge _ (hm i) (xsq μ i) (hs i))
  have hr := Finset.sum_le_sum (s := Finset.univ) (fun j _ => residual_charge (xsq e j))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hc
  rw [← Finset.mul_sum] at hr
  unfold clusterWeight
  linarith only [h, hc, hr, hN]

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.cluster_Pmat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cluster_Pmat

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.cluster_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cluster_trace

end RiemannResearch.Analysis.CriticalSignDetector
