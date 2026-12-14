import RiemannResearch.Analysis.FMZSmallFrequencySufficiency

/-!
# Small-divisor mass and separation on an injective ordinate orbit

This module formalizes the arithmetic criterion in Section 5 of
*Critical Sobolev tests for the signed FMZ ordinate law*. A lattice mesh
map gives the packing estimate without decomposing into annuli.
-/

noncomputable section
open scoped BigOperators
namespace RiemannResearch.Analysis.FMZEndpointArithmetic
open GeneralFrequencyFMZ

abbrev Lattice (d : ℕ) := Fin d → ℤ

def weight {d : ℕ} (k : Lattice d) : ℝ := (1 + ‖k‖) ^ (d + 2)

private theorem weight_one_le {d : ℕ} (k : Lattice d) : 1 ≤ weight k := by
  unfold weight
  exact one_le_pow₀ (by linarith [norm_nonneg k] : 1 ≤ 1 + ‖k‖)

private theorem weight_pos {d : ℕ} (k : Lattice d) : 0 < weight k :=
  zero_lt_one.trans_le (weight_one_le k)

private theorem inverseWeight_summable (d : ℕ) :
    Summable (fun k : Lattice d => (weight k)⁻¹) := by
  have h := ActualPrimeTorusFMZ.summable_pi_int_one_add_norm_rpow
    (ι := Fin d) (-((d + 2 : ℕ) : ℝ)) (by simp)
  refine h.congr fun k => ?_
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, weight]

theorem cutoff_summable {d : ℕ} (v : Lattice d → ℝ) (X : ℝ) :
    Summable (fun k => if 0 < |v k| ∧ |v k| ≤ Real.exp (-X) then (weight k)⁻¹ else 0) := by
  apply (inverseWeight_summable d).of_norm_bounded
  intro k
  split_ifs
  · rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (weight_pos k))]
  · simpa only [norm_zero] using (inv_pos.mpr (weight_pos k)).le

/-- A single term of the inverse mass forces the lower exponential bound.
This direction allows exact integer relations. -/
theorem exponential_floor_of_bounded_inverseMass {d : ℕ} (v : Lattice d → ℝ)
    {K : ℝ} (hK : ∀ X : ℝ, 1 ≤ X → X^2 * smallFrequencyInverseMass v X ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, v k ≠ 0 →
      Real.exp (-(C * Real.sqrt (weight k))) ≤ |v k| := by
  let C := max 1 (Real.sqrt K)
  have hC : 1 ≤ C := le_max_left ..
  refine ⟨C, zero_lt_one.trans_le hC, ?_⟩
  intro k hk
  have hu : 0 < |v k| := abs_pos.mpr hk
  have hw : 1 ≤ Real.sqrt (weight k) := by
    simpa using Real.sqrt_le_sqrt (weight_one_le k)
  let X := -Real.log |v k|
  have he : Real.exp (-X) = |v k| := by simpa only [X, neg_neg] using Real.exp_log hu
  rw [← he]
  apply Real.exp_le_exp.mpr
  by_cases hx : 1 ≤ X
  · have hs := (cutoff_summable v X).sum_le_tsum {k} (fun j _ => by
      split_ifs <;> first | exact (inv_pos.mpr (weight_pos j)).le | exact le_rfl)
    have hk' : 0 < |v k| ∧ |v k| ≤ Real.exp (-X) := ⟨hu, he.ge⟩
    simp only [Finset.sum_singleton, if_pos hk'] at hs
    change (weight k)⁻¹ ≤ smallFrequencyInverseMass v X at hs
    have hh := (mul_le_mul_of_nonneg_left hs (sq_nonneg X)).trans (hK X hx)
    rw [← div_eq_mul_inv, div_le_iff₀ (weight_pos k)] at hh
    have hK0 : 0 ≤ K := nonneg_of_mul_nonneg_right (by simpa only [mul_comm] using (sq_nonneg X).trans hh) (weight_pos k)
    have hsqrt := Real.sqrt_le_sqrt hh
    rw [Real.sqrt_sq (by linarith), Real.sqrt_mul hK0] at hsqrt
    have h := mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) (Real.sqrt K))
      (Real.sqrt_nonneg (weight k))
    change Real.sqrt K * Real.sqrt (weight k) ≤ C * Real.sqrt (weight k) at h
    linarith
  · have h := one_le_mul_of_one_le_of_one_le hC hw
    linarith

private def cell {d : ℕ} (b : ℝ) (k : Lattice d) : Lattice d :=
  fun i => ⌊(k i : ℝ) / b⌋

private theorem same_cell {d : ℕ} {b : ℝ} (hb : 0 < b) {k l : Lattice d}
    (h : cell b k = cell b l) : ‖k - l‖ ≤ b := by
  apply (pi_norm_le_iff_of_nonneg hb.le).mpr
  intro i
  rw [Pi.sub_apply, Int.norm_eq_abs, Int.cast_sub, abs_le]
  let x := (k i : ℝ) / b
  let y := (l i : ℝ) / b
  have he : ⌊x⌋ = ⌊y⌋ := congrFun h i
  have hx₁ := Int.floor_le x
  have hx₂ := Int.lt_floor_add_one x
  rw [he] at hx₁ hx₂
  have hxy : x - y ≤ 1 := by linarith [Int.floor_le y]
  have hyx : y - x ≤ 1 := by linarith [Int.lt_floor_add_one y]
  dsimp [x, y] at hxy hyx
  rw [← sub_div, div_le_iff₀ hb, one_mul] at hxy hyx
  constructor <;> linarith

private theorem cell_norm {d : ℕ} {b : ℝ} (hb : 0 < b) (k : Lattice d) :
    ‖cell b k‖ ≤ ‖k‖ / b + 1 := by
  apply (pi_norm_le_iff_of_nonneg (show 0 ≤ ‖k‖ / b + 1 by positivity)).mpr
  intro i
  rw [Int.norm_eq_abs]
  let x := (k i : ℝ) / b
  change |(⌊x⌋ : ℝ)| ≤ _
  have h := norm_le_pi_norm k i
  rw [Int.norm_eq_abs] at h
  have hx : |x| ≤ ‖k‖ / b := by
    dsimp [x]
    rw [abs_div, abs_of_pos hb]
    exact div_le_div_of_nonneg_right h hb.le
  obtain ⟨hl, hr⟩ := abs_le.mp hx
  exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one x],
    by linarith [Int.floor_le x]⟩

/-- A separated finite set away from the origin has inverse mass of order
the mesh to the power minus (d+2). -/
theorem separated_inverse_mass {d : ℕ} {b : ℝ} (hb : 0 < b) (s : Finset (Lattice d))
    (hr : ∀ k ∈ s, b ≤ ‖k‖)
    (hsep : ∀ k ∈ s, ∀ l ∈ s, k ≠ l → b < ‖k - l‖) :
    b^(d+2) * ∑ k ∈ s, (weight k)⁻¹ ≤
      3^(d+2) * ∑' k : Lattice d, (weight k)⁻¹ := by
  classical
  have hterm (k) (hk : k ∈ s) :
      b^(d+2) * (weight k)⁻¹ ≤ (3:ℝ)^(d+2) * (weight (cell b k))⁻¹ := by
    have hc := cell_norm hb k
    have hc' := (mul_le_mul_of_nonneg_right hc hb.le)
    rw [add_mul, div_mul_cancel₀ _ hb.ne', one_mul] at hc'
    have h : b * (1 + ‖cell b k‖) ≤ 3 * (1+‖k‖) := by
      nlinarith [hr k hk]
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ b * (1 + ‖cell b k‖)) h (d+2)
    rw [mul_pow, mul_pow] at hp
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (weight_pos k) (weight_pos _)]
    exact hp
  have hi : Set.InjOn (cell b) (s : Set (Lattice d)) := by
    intro k hk l hl he
    by_contra hne
    exact (not_lt_of_ge (same_cell hb he)) (hsep k hk l hl hne)
  calc
    _ = ∑ k ∈ s, b^(d+2) * (weight k)⁻¹ := Finset.mul_sum ..
    _ ≤ ∑ k ∈ s, (3:ℝ)^(d+2) * (weight (cell b k))⁻¹ :=
      Finset.sum_le_sum hterm
    _ = (3:ℝ)^(d+2) * ∑ j ∈ s.image (cell b), (weight j)⁻¹ := by
      rw [← Finset.mul_sum, Finset.sum_image hi]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((inverseWeight_summable d).sum_le_tsum _ (fun k _ => (inv_pos.mpr (weight_pos k)).le))
      (by positivity)

private theorem size_of_difference {d : ℕ} {C X : ℝ} (_hC : 0 < C) (hX : 1 ≤ X)
    (v : Lattice d →+ ℝ) (hv : Function.Injective v)
    (hf : ∀ k, v k ≠ 0 → Real.exp (-(C * Real.sqrt (weight k))) ≤ |v k|)
    {k l : Lattice d} (hkl : k ≠ l) (hk : |v k| ≤ Real.exp (-X))
    (hl : |v l| ≤ Real.exp (-X)) :
    X^2 ≤ (C + Real.log 2)^2 * weight (k-l) := by
  have hn : v (k-l) ≠ 0 := fun he => hkl (hv (sub_eq_zero.mp ((map_sub v k l).symm.trans he)))
  have hh : Real.exp (-(C * Real.sqrt (weight (k-l)))) ≤
      Real.exp (Real.log 2 - X) := by
    rw [sub_eq_add_neg (Real.log 2) X, Real.exp_add, Real.exp_log (by norm_num)]
    refine (hf _ hn).trans ?_
    rw [map_sub]
    have hsub := norm_sub_le (v k) (v l)
    simp only [Real.norm_eq_abs] at hsub
    linarith
  have hh' := Real.exp_le_exp.mp hh
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hw : 1 ≤ Real.sqrt (weight (k-l)) := by
    simpa using Real.sqrt_le_sqrt (weight_one_le (k-l))
  have hg := mul_le_mul_of_nonneg_left hw hlog
  have hz : X ≤ (C + Real.log 2) * Real.sqrt (weight (k-l)) := by nlinarith
  have hp := pow_le_pow_left₀ (by linarith : 0 ≤ X) hz 2
  simpa only [mul_pow, Real.sq_sqrt (weight_pos _).le] using hp

/-- Abstract finite packing step. The arithmetic input is a lower bound on
the weight of every nonzero difference, including differences from zero. -/
theorem finite_inverseMass_of_pair_separation {d : ℕ} {X A : ℝ} (hA : 0 ≤ A)
    (s : Finset (Lattice d)) (hz : ∀ k ∈ s, k ≠ 0)
    (hsize : ∀ k ∈ insert 0 s, ∀ l ∈ insert 0 s, k ≠ l →
      X ^ 2 ≤ A * weight (k - l)) :
    X ^ 2 * ∑ k ∈ s, (weight k)⁻¹ ≤
      A * 12 ^ (d + 2) * ∑' k : Lattice d, (weight k)⁻¹ := by
  classical
  let S := ∑' k : Lattice d, (weight k)⁻¹
  have hS : 0 ≤ S := tsum_nonneg fun k => (inv_pos.mpr (weight_pos k)).le
  let m := ∑ k ∈ s, (weight k)⁻¹
  have hm : 0 ≤ m := Finset.sum_nonneg fun k _ => (inv_pos.mpr (weight_pos k)).le
  change X ^ 2 * m ≤ A * 12 ^ (d + 2) * S
  by_cases hne : s.Nonempty
  swap
  · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have he' : m = 0 := by simp [m, he]
    rw [he', mul_zero]
    positivity
  let t := insert 0 s
  let P := (t ×ˢ t).filter (fun p => p.1 ≠ p.2)
  let D := P.image (fun p => ‖p.1 - p.2‖)
  have hP {k l : Lattice d} (hk : k ∈ t) (hl : l ∈ t) (hkl : k ≠ l) : (k,l) ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hk,hl⟩, hkl⟩
  have h0t : 0 ∈ t := Finset.mem_insert_self ..
  have ht' (k) (hk : k ∈ s) : k ∈ t := Finset.mem_insert_of_mem hk
  obtain ⟨k₀, hk₀⟩ := hne
  have hD : D.Nonempty := ⟨‖k₀ - 0‖,
    Finset.mem_image.mpr ⟨(k₀,0), hP (ht' _ hk₀) h0t (hz _ hk₀), rfl⟩⟩
  let δ := D.min' hD
  have hδ : δ ∈ D := Finset.min'_mem _ _
  obtain ⟨⟨k,l⟩, hmem, heq⟩ := Finset.mem_image.mp hδ
  have hne' : k ≠ l := (Finset.mem_filter.mp hmem).2
  have hmem' : k ∈ t ∧ l ∈ t := Finset.mem_product.mp (Finset.mem_filter.mp hmem).1
  have h := hsize k hmem'.1 l hmem'.2 hne'
  change ‖k - l‖ = δ at heq
  change X ^ 2 ≤ A * (1 + ‖k - l‖) ^ (d + 2) at h
  rw [heq] at h
  have hδ0 : 0 ≤ δ := heq ▸ norm_nonneg (k-l)
  have hdist (i j : Lattice d) (hi : i ∈ t) (hj : j ∈ t) (hij : i ≠ j) :
      δ ≤ ‖i-j‖ := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(i,j), hP hi hj hij, rfl⟩)
  by_cases hδ₁ : 1 ≤ δ
  · let b := δ / 2
    have hb : 0 < b := by dsimp [b]; linarith
    have hbδ : b < δ := by dsimp [b]; linarith
    have hpacking := separated_inverse_mass hb s (fun i hi => by
      simpa using (hbδ.le.trans (hdist i 0 (ht' i hi) h0t (hz i hi))))
      (fun i hi j hj hij => hbδ.trans_le (hdist i j (ht' i hi) (ht' j hj) hij))
    change b ^ (d + 2) * m ≤ 3 ^ (d + 2) * S at hpacking
    have hδb : 1 + δ ≤ 4 * b := by dsimp [b]; linarith
    have hscale := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + δ) hδb (d+2)
    rw [mul_pow] at hscale
    calc
      _ ≤ (A * ((4 : ℝ) ^ (d + 2) * b ^ (d + 2))) * m :=
        mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left hscale hA)) hm
      _ = (A * (4 : ℝ) ^ (d + 2)) * (b ^ (d + 2) * m) := by ring
      _ ≤ (A * (4 : ℝ) ^ (d + 2)) * (3 ^ (d + 2) * S) :=
        mul_le_mul_of_nonneg_left hpacking (by positivity)
      _ = _ := by rw [show (12 : ℝ) = 4 * 3 by norm_num, mul_pow]; ring
  · have hmS : m ≤ S := (inverseWeight_summable d).sum_le_tsum _
      (fun i _ => (inv_pos.mpr (weight_pos i)).le)
    have hdX := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + δ)
      (by linarith : 1 + δ ≤ 12) (d+2)
    exact mul_le_mul (h.trans (mul_le_mul_of_nonneg_left hdX hA)) hmS hm (by positivity)

private theorem finite_mass {d : ℕ} {C X : ℝ} (hC : 0 < C) (hX : 1 ≤ X)
    (v : Lattice d →+ ℝ) (hv : Function.Injective v)
    (hf : ∀ k, v k ≠ 0 → Real.exp (-(C * Real.sqrt (weight k))) ≤ |v k|)
    (s : Finset (Lattice d)) (hs : ∀ k ∈ s, 0 < |v k| ∧ |v k| ≤ Real.exp (-X)) :
    X^2 * ∑ k ∈ s, (weight k)⁻¹ ≤
      (C + Real.log 2)^2 * 12^(d+2) * ∑' k : Lattice d, (weight k)⁻¹ := by
  classical
  have hz (k) (hk : k ∈ s) : k ≠ 0 := by
    intro he
    have hu := (hs k hk).1
    simp [he] at hu
  have hsmall (k) (hk : k ∈ insert 0 s) : |v k| ≤ Real.exp (-X) := by
    rcases Finset.mem_insert.mp hk with rfl | hks
    · simpa only [map_zero, abs_zero] using (Real.exp_pos (-X)).le
    · exact (hs k hks).2
  exact finite_inverseMass_of_pair_separation (sq_nonneg _) s hz
    (fun k hk l hl hne => size_of_difference hC hX v hv hf hne (hsmall k hk) (hsmall l hl))

/-- The mass condition is equivalent to a pointwise stretched exponential
floor on an injective lattice frequency. -/
theorem bounded_inverseMass_iff_floor {d : ℕ} (v : Lattice d →+ ℝ) (hv : Function.Injective v) :
    (∃ K : ℝ, ∀ X : ℝ, 1 ≤ X → X^2 * smallFrequencyInverseMass v X ≤ K) ↔
    (∃ C : ℝ, 0 < C ∧ ∀ k, v k ≠ 0 →
      Real.exp (-(C * Real.sqrt (weight k))) ≤ |v k|) := by
  constructor
  · rintro ⟨K,hK⟩
    exact exponential_floor_of_bounded_inverseMass v hK
  · rintro ⟨C,hC,hf⟩
    refine ⟨(C + Real.log 2)^2 * 12^(d+2) * ∑' k : Lattice d, (weight k)⁻¹, ?_⟩
    intro X hX
    change X^2 * (∑' k, if 0 < |v k| ∧ |v k| ≤ Real.exp (-X) then (weight k)⁻¹ else 0) ≤ _
    rw [← tsum_mul_left]
    apply Real.tsum_le_of_sum_le
    · intro k
      change 0 ≤ X^2 * (if 0 < |v k| ∧ |v k| ≤ Real.exp (-X) then (weight k)⁻¹ else 0)
      apply mul_nonneg (sq_nonneg X)
      split_ifs <;> first | exact (inv_pos.mpr (weight_pos k)).le | exact le_rfl
    · intro s
      let p := fun k => 0 < |v k| ∧ |v k| ≤ Real.exp (-X)
      let t := s.filter p
      have h := finite_mass hC hX v hv hf t (fun _ hk => (Finset.mem_filter.mp hk).2)
      rw [← Finset.mul_sum]
      simpa only [t, Finset.sum_filter, p] using h

private def angularHom {d : ℕ} (α : Fin d → ℝ) : Lattice d →+ ℝ where
  toFun := angularFrequency α
  map_zero' := by simp [angularFrequency]
  map_add' k l := by
    simp only [angularFrequency, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib,
      mul_add]

/-- Criterion (3), in the angular-frequency coordinates of the signed FMZ law. -/
theorem angular_inverseMass_iff_diophantine {d : ℕ} (α : Fin d → ℝ)
    (hα : Function.Injective (angularFrequency α)) :
    (∃ K : ℝ, ∀ X : ℝ, 1 ≤ X → X^2 * smallFrequencyInverseMass (angularFrequency α) X ≤ K) ↔
    (∃ C : ℝ, 0 < C ∧ ∀ k, k ≠ 0 →
      Real.exp (-(C * (1 + ‖k‖)^(((d : ℝ)+2)/2))) ≤ |angularFrequency α k|) := by
  have h := bounded_inverseMass_iff_floor (angularHom α) hα
  have hs (k : Lattice d) : Real.sqrt (weight k) = (1+‖k‖)^(((d : ℝ)+2)/2) := by
    rw [weight, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    ring
  have hn (k : Lattice d) : (angularHom α) k ≠ 0 ↔ k ≠ 0 := by
    constructor
    · intro hk h0
      exact hk (h0 ▸ (angularHom α).map_zero)
    · intro hk he
      exact hk (hα (he.trans (angularHom α).map_zero.symm))
  simp_rw [hs, hn] at h
  exact h

/-!
## Vanishing inverse mass and subcritical exponential spacing

This strengthens the bounded criterion above to a vanishing criterion. The
exponential constant can be arbitrarily small, at the cost of a positive
prefactor depending on that constant. Sources: the user-provided endpoint
note, Section 5, for the packing strategy; the vanishing refinement below
is derived from that argument.
-/

open Filter
open scoped Topology

/-- A prefactor costs only a fixed threshold in X. Unlike the all-height
bound, the coefficient is proportional to the square of ε, with no fixed
`log 2` loss. This is the quantitative input for uniform convergence. -/
theorem inverseMass_le_of_prefactor_floor {d : ℕ} (v : Lattice d →+ ℝ)
    (hv : Function.Injective v) {ε c X : ℝ} (hε : 0 ≤ ε) (hc : 0 < c)
    (hf : ∀ k, v k ≠ 0 → c * Real.exp (-(ε * Real.sqrt (weight k))) ≤ |v k|)
    (hX : 0 ≤ X) (hcut : 2 * (Real.log 2 - Real.log c) ≤ X) :
    X ^ 2 * smallFrequencyInverseMass v X ≤
      (2 * ε) ^ 2 * 12 ^ (d + 2) * ∑' k : Lattice d, (weight k)⁻¹ := by
  classical
  have hsize {k l : Lattice d} (hne : k ≠ l)
      (hk : |v k| ≤ Real.exp (-X)) (hl : |v l| ≤ Real.exp (-X)) :
      X ^ 2 ≤ (2 * ε) ^ 2 * weight (k - l) := by
    have hn : v (k - l) ≠ 0 := by
      intro he
      exact hne (sub_eq_zero.mp (hv (he.trans v.map_zero.symm)))
    have hfreq : |v (k - l)| ≤ 2 * Real.exp (-X) := by
      rw [map_sub]
      have hh := norm_sub_le (v k) (v l)
      simp only [Real.norm_eq_abs] at hh
      linarith
    have hbound := (hf (k-l) hn).trans hfreq
    have hexp : Real.exp (Real.log c - ε * Real.sqrt (weight (k-l))) ≤
        Real.exp (Real.log 2 - X) := by
      simpa only [sub_eq_add_neg, Real.exp_add, Real.exp_log hc,
        Real.exp_log (by norm_num : (0 : ℝ) < 2)] using hbound
    have hh := Real.exp_le_exp.mp hexp
    have hlin : X ≤ (2 * ε) * Real.sqrt (weight (k-l)) := by linarith
    have hsq := pow_le_pow_left₀ hX hlin 2
    simpa only [mul_pow, Real.sq_sqrt (weight_pos _).le] using hsq
  change X ^ 2 * (∑' k, if 0 < |v k| ∧ |v k| ≤ Real.exp (-X) then
    (weight k)⁻¹ else 0) ≤ _
  rw [← tsum_mul_left]
  apply Real.tsum_le_of_sum_le
  · intro k
    apply mul_nonneg (sq_nonneg X)
    split_ifs <;> first | exact (inv_pos.mpr (weight_pos k)).le | exact le_rfl
  · intro s
    let P := fun k : Lattice d => 0 < |v k| ∧ |v k| ≤ Real.exp (-X)
    let t := s.filter P
    have hz (k) (hk : k ∈ t) : k ≠ 0 := by
      intro he
      have hpos := (Finset.mem_filter.mp hk).2.1
      simpa [he] using hpos
    have hsmall (k) (hk : k ∈ insert 0 t) : |v k| ≤ Real.exp (-X) := by
      rcases Finset.mem_insert.mp hk with rfl | hkt
      · simpa only [map_zero, abs_zero] using (Real.exp_pos (-X)).le
      · exact (Finset.mem_filter.mp hkt).2.2
    have h := finite_inverseMass_of_pair_separation (X := X) (sq_nonneg (2*ε)) t hz
      (fun k hk l hl hne => hsize hne (hsmall k hk) (hsmall l hl))
    rw [← Finset.mul_sum]
    simpa only [t, Finset.sum_filter, P] using h

/-- Necessity uses only a single mode and allows an arbitrary frequency map
with exact zero modes. No injectivity or additive structure is needed. -/
theorem subcritical_floor_of_vanishing_inverseMass {d : ℕ} (v : Lattice d → ℝ)
    (h : Tendsto (fun X : ℝ => X ^ 2 * smallFrequencyInverseMass v X) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ k, v k ≠ 0 →
      c * Real.exp (-(ε * Real.sqrt (weight k))) ≤ |v k| := by
  intro ε hε
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.1 (h.eventually_lt_const (sq_pos_of_pos hε))
  let B := max X₀ 0
  have hB : 0 ≤ B := le_max_right _ _
  refine ⟨Real.exp (-B), Real.exp_pos _, ?_⟩
  intro k hk
  have hu : 0 < |v k| := abs_pos.mpr hk
  let X := -Real.log |v k|
  have he : Real.exp (-X) = |v k| := by
    simpa only [X, neg_neg] using Real.exp_log hu
  rw [← he, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  by_cases hx : B ≤ X
  · have hX : 0 ≤ X := hB.trans hx
    have hs := (cutoff_summable v X).sum_le_tsum {k} (fun j _ => by
      split_ifs <;> first | exact (inv_pos.mpr (weight_pos j)).le | exact le_rfl)
    have hk' : 0 < |v k| ∧ |v k| ≤ Real.exp (-X) := ⟨hu, he.ge⟩
    simp only [Finset.sum_singleton, if_pos hk'] at hs
    change (weight k)⁻¹ ≤ smallFrequencyInverseMass v X at hs
    have hh := (mul_le_mul_of_nonneg_left hs (sq_nonneg X)).trans
      (hX₀ X ((le_max_left _ _).trans hx)).le
    rw [← div_eq_mul_inv, div_le_iff₀ (weight_pos k)] at hh
    have hsqrt := Real.sqrt_le_sqrt hh
    rw [Real.sqrt_sq hX, Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le] at hsqrt
    linarith
  · have hnonneg : 0 ≤ ε * Real.sqrt (weight k) := mul_nonneg hε.le (Real.sqrt_nonneg _)
    linarith

/-- The arithmetic criterion for uniform convergence on the critical unit
ball. Its prefactor may depend on ε; every positive ε must be allowed. -/
theorem vanishing_inverseMass_iff_subcritical_floor {d : ℕ} (v : Lattice d →+ ℝ)
    (hv : Function.Injective v) :
    Tendsto (fun X : ℝ => X ^ 2 * smallFrequencyInverseMass v X) atTop (𝓝 0) ↔
      ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ k, v k ≠ 0 →
        c * Real.exp (-(ε * Real.sqrt (weight k))) ≤ |v k| := by
  constructor
  · exact subcritical_floor_of_vanishing_inverseMass v
  · intro hf
    let K := (12 : ℝ) ^ (d + 2) * ∑' k : Lattice d, (weight k)⁻¹
    have hK : 0 ≤ K := mul_nonneg (by positivity)
      (tsum_nonneg fun k => (inv_pos.mpr (weight_pos k)).le)
    apply tendsto_order.2
    constructor
    · intro y hy
      apply Eventually.of_forall
      intro X
      apply hy.trans_le
      apply mul_nonneg (sq_nonneg X)
      change 0 ≤ ∑' k, if 0 < |v k| ∧ |v k| ≤ Real.exp (-X) then (weight k)⁻¹ else 0
      exact tsum_nonneg fun k => by
        split_ifs <;> first | exact (inv_pos.mpr (weight_pos k)).le | exact le_rfl
    · intro y hy
      let ε := Real.sqrt (y / (4 * (K + 1)))
      have hq : 0 < y / (4 * (K + 1)) := div_pos hy (by positivity)
      have hε : 0 < ε := Real.sqrt_pos.2 hq
      have heq : ε ^ 2 * (4 * (K + 1)) = y := by
        dsimp only [ε]
        rw [Real.sq_sqrt hq.le, div_mul_cancel₀ _ (by positivity : 4 * (K + 1) ≠ 0)]
      obtain ⟨c, hc, hfloor⟩ := hf ε hε
      filter_upwards [eventually_ge_atTop (0 : ℝ),
        eventually_ge_atTop (2 * (Real.log 2 - Real.log c))] with X hX hcut
      have hmass := inverseMass_le_of_prefactor_floor v hv hε.le hc hfloor hX hcut
      have hbound : (2 * ε) ^ 2 * K < y := by nlinarith only [heq, sq_pos_of_pos hε]
      have hmass' : X ^ 2 * smallFrequencyInverseMass v X ≤ (2 * ε) ^ 2 * K := by
        simpa only [K, mul_assoc] using hmass
      exact hmass'.trans_lt hbound


end RiemannResearch.Analysis.FMZEndpointArithmetic
