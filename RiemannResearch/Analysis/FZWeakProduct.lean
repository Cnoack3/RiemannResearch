import RiemannResearch.Analysis.FZProductControl
import Mathlib.Tactic

/-!
# LocalMass from a distribution bound on the sampled product levels

The strong first moment of A in the proposed proof of RH/FZEndpointEstimates.md
§2 is dispensable. Count indices in disjoint logarithmic bins. A bound by
B T exp(-b n) suffices whenever c κ < b, including weak L¹ for b = 1.
The estimates on actual sampled products remain hypotheses.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

def logBand (J : Finset ℤ) (A : ℤ → ℝ) (n : ℕ) :=
  J.filter fun j => ⌊Real.log (A j)⌋₊ = n

/-- Exact decomposition. The last occupied bin is retained. -/
theorem logBand_sum (J : Finset ℤ) (A f : ℤ → ℝ) :
    ∑ j ∈ J, f j =
      ∑ n ∈ Finset.range (J.sup (fun j => ⌊Real.log (A j)⌋₊) + 1),
        ∑ j ∈ logBand J A n, f j := by
  simp only [logBand,Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hm : ⌊Real.log (A j)⌋₊ ∈ Finset.range (J.sup (fun k => ⌊Real.log (A k)⌋₊) + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup
      (f:=fun k => ⌊Real.log (A k)⌋₊) hj))
  simp [hm]

theorem finite_exp_sum (g : ℝ) (N : ℕ) :
    (1 - Real.exp (-g)) * ∑ n ∈ Finset.range N, Real.exp (-g * (n : ℝ)) =
      1 - Real.exp (-g * (N : ℝ)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add,ih,Nat.cast_succ,mul_add (-g),mul_one,
      Real.exp_add]
    ring

theorem band_price {A κ c d : ℝ} {n : ℕ} (hk : 0 < κ)
    (hd : 0 < d) (hcd : c < d) (hn : ⌊Real.log A⌋₊ = n) :
    κ * (1 + Real.log A) * Real.exp (c * (κ * (1 + Real.log A))) ≤
      ((d-c)⁻¹ * Real.exp (2*d*κ)) * Real.exp (d*κ*(n : ℝ)) := by
  let r := κ * (1 + Real.log A)
  have hdc := sub_pos.mpr hcd
  have he : r ≤ (d-c)⁻¹ * Real.exp ((d-c)*r) := by
    rw [le_inv_mul_iff₀ hdc]
    linarith [Real.add_one_le_exp ((d-c)*r)]
  have hl : Real.log A < (n : ℝ) + 1 := hn ▸ Nat.lt_floor_add_one (Real.log A)
  have hr : r ≤ κ * (2 + (n : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) hk.le
  calc
    _ ≤ ((d-c)⁻¹ * Real.exp ((d-c)*r)) * Real.exp (c*r) :=
      mul_le_mul_of_nonneg_right he (Real.exp_nonneg _)
    _ = (d-c)⁻¹ * Real.exp (d*r) := by
      rw [mul_assoc,← Real.exp_add,show (d-c)*r+c*r = d*r by ring]
    _ ≤ (d-c)⁻¹ * Real.exp (d*(κ*(2+(n:ℝ)))) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hr hd.le)) (by positivity)
    _ = _ := by
      rw [mul_assoc,← Real.exp_add]
      ring_nf

theorem weak_price {κ c b : ℝ} (hk : 0 < κ) (hc : 0 ≤ c) (hcost : c * κ < b) :
    ∃ D : ℝ, 0 < D ∧ ∀ (J : Finset ℤ) (A : ℤ → ℝ) (M : ℝ), 0 ≤ M →
      (∀ n : ℕ, ((logBand J A n).card : ℝ) ≤ M * Real.exp (-b*(n : ℝ))) →
      ∑ j ∈ J, κ * (1 + Real.log (A j)) * Real.exp (c * (κ * (1 + Real.log (A j)))) ≤
        D * M := by
  obtain ⟨d,hcd,hdb⟩ := exists_between ((lt_div_iff₀ hk).mpr hcost)
  have hd := hc.trans_lt hcd
  have hdc := sub_pos.mpr hcd
  let g := b-d*κ
  have hg : 0 < g := sub_pos.mpr ((lt_div_iff₀ hk).mp hdb)
  have he : 0 < 1 - Real.exp (-g) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  let C := (d-c)⁻¹ * Real.exp (2*d*κ)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C * (1-Real.exp (-g))⁻¹,by positivity,?_⟩
  intro J A M hM h
  let N := J.sup (fun j => ⌊Real.log (A j)⌋₊) + 1
  have hs : ∑ n ∈ Finset.range N, Real.exp (-g*(n:ℝ)) ≤ (1-Real.exp (-g))⁻¹ := by
    rw [← one_div,le_div_iff₀ he,mul_comm,finite_exp_sum]
    exact sub_le_self _ (Real.exp_nonneg _)
  rw [logBand_sum J A]
  refine le_trans (b := ∑ n ∈ Finset.range N, C*M*Real.exp (-g*(n:ℝ))) ?_ ?_
  · refine Finset.sum_le_sum fun n _ => ?_
    refine (Finset.sum_le_sum (fun j hj => band_price hk hd hcd
      (A := A j) (n:=n) (Finset.mem_filter.mp hj).2)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (h n)
      (mul_nonneg hC.le (Real.exp_nonneg _))).trans_eq ?_
    change M * Real.exp (-b * (n:ℝ)) * (C * Real.exp (d*κ*(n:ℝ))) = _
    rw [mul_mul_mul_comm,← Real.exp_add,mul_comm M C]
    unfold g
    ring_nf
  · rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hs (mul_nonneg hC.le hM)).trans_eq (by ring)


/-- Only the number of samples in each log bin is constrained. -/
def WeakProductBudget (α κ K b : ℝ) (δ : ℝ → ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ T : ℝ in atTop, ∀ z ∈ Icc (0 : ℝ) 1,
    ∃ A : ℤ → ℝ,
      (∀ j ∈ nodes α T z, 1 ≤ A j ∧
        ProductControl T (δ T) (node α z j) (halfWidth α T) κ K (A j)) ∧
      ∀ n : ℕ, ((logBand (nodes α T z) A n).card : ℝ) ≤ B*T * Real.exp (-b*(n:ℝ))

theorem paid_of_weak {α κ K b c : ℝ} {δ : ℝ → ℝ}
    (hk : 1 ≤ κ) (hc : 0 ≤ c) (hcost : c * κ < b)
    (hp : WeakProductBudget α κ K b δ) : PaidBudget α κ K c δ := by
  obtain ⟨D,hD,hd⟩ := weak_price (zero_lt_one.trans_le hk) hc hcost
  obtain ⟨B,hB,hp⟩ := hp
  refine ⟨D*B,by positivity,?_⟩
  filter_upwards [hp,eventually_gt_atTop (0 : ℝ)] with T ht hT
  intro z hz
  obtain ⟨A,hA,hs⟩ := ht z hz
  refine ⟨A,hA,?_⟩
  rw [mul_assoc]
  exact hd _ A (B*T) (by positivity) hs

theorem localMass_of_weak_product {α κ K b c : ℝ}
    (hα : 0 < α) (hk : 1 ≤ κ) (hK : 0 ≤ K) (hw : 1 ≤ 2 * α * κ)
    (hc : 0 ≤ c) (hca : c < 4 / 3) (hcost : c * κ < b)
    (hp : WeakProductBudget α κ K b (coreRadius c)) : ∃ H : ℝ, LocalMass α c H :=
  localMass_of_lattice hα hc hca (lattice_of_paid hα hk hK hw
    ((coreRadius_tendsto c).eventually_le_const (by norm_num)) (paid_of_weak hk hc hcost hp))

theorem hlawka_of_weak_product {α κ K b c D K' : ℝ}
    (hα : 0 < α) (hk : 1 ≤ κ) (hK : 0 ≤ K) (hw : 1 ≤ 2 * α * κ)
    (hc : 0 ≤ c) (hca : c < 4 / 3) (hcost : c * κ < b)
    (hp : WeakProductBudget α κ K b (coreRadius c))
    (hk' : 0 ≤ K') (hs : SmoothMajorant α c D K') :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, starD α T ≤ C / Real.log T := by
  obtain ⟨H,hm⟩ := localMass_of_weak_product hα hk hK hw hc hca hcost hp
  exact hlawka_of_endpoints hk' hm hs

theorem ac_of_weak_product {α κ K b c D K' : ℝ}
    (hα : 0 < α) (hk : 1 ≤ κ) (hK : 0 ≤ K) (hw : 1 ≤ 2 * α * κ)
    (hc : 0 ≤ c) (hca : c < 4 / 3) (hcost : c * κ < b)
    (hp : WeakProductBudget α κ K b (coreRadius c))
    (hk' : 0 ≤ K') (hs : SmoothMajorant α c D K')
    {G : ℝ → ℝ} (h : Profile α G)
    (hG : AbsolutelyContinuousOnInterval G 0 1) (h0 : G 0 = 0) (h1 : G 1 = 0)
    {f : ℝ → ℂ} (hf : AbsolutelyContinuousOnInterval f 0 1) (he : f 1 = f 0) :
    Tendsto (fun T => reading α T f) atTop
      (𝓝 (∫ x, (↑(deriv G x : ℝ) : ℂ) * f x ∂unitMeasure)) := by
  obtain ⟨H,hm⟩ := localMass_of_weak_product hα hk hK hw hc hca hcost hp
  exact ac_of_endpoints hα hk' hm hs h hG h0 h1 hf he

#print axioms weak_price
#print axioms localMass_of_weak_product
#print axioms hlawka_of_weak_product
#print axioms ac_of_weak_product


end RiemannResearch.Analysis.FZInterval
