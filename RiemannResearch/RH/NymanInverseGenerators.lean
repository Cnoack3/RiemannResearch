import RiemannResearch.RH.NymanInverseTrial
import RiemannResearch.RH.NymanDilationDifference
import RiemannResearch.RH.NymanPrimeDenominatorTrials
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Generator coefficients, rational heights and prime conversion for inverse trials

The prime approximation step uses the distinct-prime theorem of
`NymanPrimeDenominatorTrials` with the coefficient list grouped at each iterate.
-/

noncomputable section
open Set
namespace RiemannResearch.RH.Burnol.Volterra.NymanRange
open ContinuousNyman

variable {b : ℝ} (hb : b ∈ Ioc (0 : ℝ) 1) (c : ℂ)
variable (T : Hilbert →L[ℂ] Hilbert) (f : ℕ → ℝ) (x : Hilbert)

variable {n : ℕ} (a : Fin n → ℝ) (d : Fin n → ℂ)

def genSum := ∑ i, d i • generator (a i)

def slopeSum := ∑ i, d i * (a i : ℂ)

include hb in
private theorem parameter_mul_pow (hb1 : b < 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (j : ℕ) : t * b^j ∈ Ioo (0 : ℝ) 1 := by
  have ht0 := ht.1
  have hb0 := hb.1
  exact ⟨by positivity, (mul_le_of_le_one_right ht0.le
    (pow_le_one₀ hb0.le hb1.le)).trans_lt ht.2⟩

include hb in
private theorem pow_parameter (hb1 : b < 1) (j : ℕ) :
    b^(j+1) ∈ Ioo (0 : ℝ) 1 := by
  rw [pow_succ']
  exact parameter_mul_pow hb hb1 ⟨hb.1,hb1⟩ j

theorem step_pow_generator (hb1 : b < 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (j : ℕ) :
    (stepMap hb c ^ (j+1)) (generator t) =
      c^(j+1) • (generator (t*b^(j+1)) - (t : ℂ) • generator (b^(j+1))) := by
  induction j with
  | zero =>
    simp only [zero_add, pow_one, stepMap, smul_apply,
      dilation_generator ht hb]
  | succ j ih =>
    rw [pow_succ' (stepMap hb c), mul_apply_eq_comp, ih, map_smul, map_sub,
      map_smul]
    simp only [stepMap, smul_apply,
      dilation_generator (parameter_mul_pow hb hb1 ht (j+1)) hb,
      dilation_generator (pow_parameter hb hb1 j) hb, Complex.ofReal_mul]
    rw [pow_succ b (j+1), ← mul_assoc t, pow_succ c (j+1)]
    module

def layerCoeff (c : ℂ) (f : ℕ → ℝ) (m j : ℕ) : ℂ := f (m-j) • c^j

theorem layerCoeff_norm (m j : ℕ) :
    ‖layerCoeff c f m j‖ = |f (m-j)| * ‖c‖^j := by
  rw [layerCoeff, norm_smul, Real.norm_eq_abs, norm_pow]

theorem invTrial_layer (hb1 : b < 1) (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1) (m j : ℕ) :
    f (m-(j+1)) • (stepMap hb c ^ (j+1)) (genSum a d) =
      (∑ i, (layerCoeff c f m (j+1) * d i) • generator (a i*b^(j+1))) +
      (-(layerCoeff c f m (j+1) * slopeSum a d)) • generator (b^(j+1)) := by
  simp only [genSum, map_sum, map_smul, Finset.smul_sum, slopeSum, Finset.mul_sum,
    ← Finset.sum_neg_distrib, Finset.sum_smul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [step_pow_generator hb c hb1 (ha i), layerCoeff]
  simp only [smul_mul_assoc, smul_assoc, neg_smul, smul_sub]
  module

/-- The input has n parameters. Each positive iterate adds just one shared
correction after summing its signed coefficients. -/
abbrev LayerIndex (n m : ℕ) := (Fin (m+1) × Fin n) ⊕ Fin m

def layerParam (b : ℝ) (a : Fin n → ℝ) (m : ℕ) : LayerIndex n m → ℝ
  | .inl (j,i) => a i * b^j.val
  | .inr j => b^(j.val+1)

def layerScalar (c : ℂ) (f : ℕ → ℝ) (m : ℕ) (a : Fin n → ℝ) (d : Fin n → ℂ) :
    LayerIndex n m → ℂ
  | .inl (j,i) => layerCoeff c f (m+1) j.val * d i
  | .inr j => -(layerCoeff c f (m+1) (j.val+1) * slopeSum a d)

include hb in
theorem layerParam_mem (hb1 : b < 1) (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1) (m : ℕ)
    (i : LayerIndex n m) : layerParam b a m i ∈ Ioo (0 : ℝ) 1 := by
  rcases i with ⟨j,i⟩|j
  · exact parameter_mul_pow hb hb1 (ha i) _
  · exact pow_parameter hb hb1 _

theorem invTrial_generators (hb1 : b < 1) (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1) (m : ℕ) :
    invTrial (stepMap hb c) f (genSum a d) (m+1) =
      ∑ i, layerScalar c f m a d i • generator (layerParam b a m i) := by
  rw [invTrial_eq_sum, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [layerScalar, layerParam]
  rw [Fin.sum_univ_eq_sum_range (fun j =>
        ∑ i, (layerCoeff c f (m+1) j * d i) • generator (a i * b^j)),
      Fin.sum_univ_eq_sum_range (fun j =>
        (-(layerCoeff c f (m+1) (j+1) * slopeSum a d)) • generator (b^(j+1))),
      Finset.sum_range_succ', Finset.sum_range_succ' (fun j =>
        ∑ i, (layerCoeff c f (m+1) j * d i) • generator (a i * b^j))]
  rw [add_right_comm _ _ (∑ j ∈ Finset.range m,
      (-(layerCoeff c f (m+1) (j+1) * slopeSum a d)) • generator (b^(j+1))),
    ← Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl (fun j _ => invTrial_layer hb c f a d hb1 ha (m+1) j)
  · simp only [pow_zero, one_apply_eq_self, mul_one, genSum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [layerCoeff, pow_zero, smul_mul_assoc, one_mul, smul_assoc]

theorem layer_mass (m : ℕ) :
    (∑ i, ‖layerScalar c f m a d i‖) =
      (∑ j ∈ Finset.range (m+1), |f (m+1-j)| * ‖c‖^j) * (∑ i, ‖d i‖) +
      (∑ j ∈ Finset.range m, |f (m+1-(j+1))| * ‖c‖^(j+1)) * ‖slopeSum a d‖ := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [layerScalar, norm_neg, norm_mul, layerCoeff_norm]
  rw [Finset.sum_mul, Finset.sum_mul]
  congr 1
  · rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
  · rw [← Fin.sum_univ_eq_sum_range]

private theorem prime_finite {P : Set ℕ} (hP : ∀ k : ℕ, ∃ p ∈ P, p.Prime ∧ k < p)
    {ι : Type} [Fintype ι] (s : ι → ℝ) (w : ι → ℂ)
    (hs : ∀ i, s i ∈ Ioo (0:ℝ) 1) (B : ℕ) {q : ℝ} (hq : 1 ≤ q) :
    ∃ y : Hilbert, PrimeTrial P B y ∧
      ‖y - ∑ i, w i • generator (s i)‖ ≤ (∑ i, ‖w i‖)/q := by
  let e := (Fintype.equivFin ι).symm
  obtain ⟨y,hy,he⟩ := exists_primeTrial_norm_sub_le hP (fun i => s (e i))
    (fun i => w (e i)) (fun i => hs _) B hq
  refine ⟨y,hy,?_⟩
  rw [← Equiv.sum_comp e (fun i => w i • generator (s i)),
      ← Equiv.sum_comp e (fun i => ‖w i‖)]
  exact he

/-- Quantitative conversion of the polynomial itself, with no loss other than
the prime mesh times the mass of the grouped coefficient list. -/
theorem invTrial_prime {P : Set ℕ} (hP : ∀ k : ℕ, ∃ p ∈ P, p.Prime ∧ k < p)
    (hb1 : b < 1) (ha : ∀ i, a i ∈ Ioo (0:ℝ) 1)
    (m B : ℕ) {q : ℝ} (hq : 1 ≤ q) :
    ∃ y : Hilbert, PrimeTrial P B y ∧
      ‖y - invTrial (stepMap hb c) f (genSum a d) (m+1)‖ ≤
        (∑ i, ‖layerScalar c f m a d i‖)/q := by
  rw [invTrial_generators hb c f a d hb1 ha]
  exact prime_finite hP _ _ (layerParam_mem hb a hb1 ha m) B hq

theorem quadTaper_prime {P : Set ℕ} (hP : ∀ k : ℕ, ∃ p ∈ P, p.Prime ∧ k < p)
    (hb1 : b < 1) (hc : ‖c‖ * Real.sqrt b = 1) (ha : ∀ i, a i ∈ Ioo (0:ℝ) 1)
    (m B : ℕ) {q : ℝ} (hq : 1 ≤ q) :
    ∃ y : Hilbert, PrimeTrial P B y ∧
      ‖unitVector - y‖ ≤ Real.sqrt ((1+Real.sqrt b)/(1-Real.sqrt b) *
        (2 * (2*((m+1:ℕ):ℝ)+3) / (3*((m+1:ℕ)+1:ℝ)*((m+1:ℕ)+2:ℝ)))) +
        ((m+1:ℕ):ℝ)/3 * ‖unitVector - stepMap hb c unitVector - genSum a d‖ +
        (∑ i, ‖layerScalar c (quadTaper (m+2)) m a d i‖)/q := by
  obtain ⟨y,hy,h⟩ := invTrial_prime hb c (quadTaper (m+2)) a d hP hb1 ha m B hq
  refine ⟨y,hy,?_⟩
  rw [norm_sub_rev] at h
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (quadTaper_bound hb c _ hb1 hc (m+1)) h)

/-- Rational data give the exact reduced fraction. The unreduced denominator
divides the common horizon bound whenever D divides the initial denominator L. -/
theorem layer_fraction {A D U V L : ℕ} (hD : 0 < D) (hV : 0 < V) (hL : D ∣ L)
    {j m : ℕ} (hj : j ≤ m) :
    let N := A * U^j
    let Q := D * V^j
    let g := Nat.gcd N Q
    (A:ℝ)/D * ((U:ℝ)/V)^j = ((N/g : ℕ):ℝ) / (Q/g : ℕ) ∧
      Nat.Coprime (N/g) (Q/g) ∧ (Q/g) ∣ Q ∧ Q ∣ L * V^m := by
  let N := A * U^j
  let Q := D * V^j
  let g := Nat.gcd N Q
  have hQ : 0 < Q := by unfold Q; positivity
  have hg : 0 < g := Nat.gcd_pos_of_pos_right N hQ
  have hd := Nat.gcd_dvd_right N Q
  refine ⟨?_, Nat.coprime_div_gcd_div_gcd hg, Nat.div_dvd_of_dvd hd,
    mul_dvd_mul hL (pow_dvd_pow V hj)⟩
  have hN : ((N/g : ℕ):ℝ) * (g:ℝ) = N := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left N Q)
  have hQ' : ((Q/g : ℕ):ℝ) * (g:ℝ) = Q := by
    exact_mod_cast Nat.div_mul_cancel hd
  change _ = ((N/g : ℕ):ℝ) / (Q/g : ℕ)
  rw [← mul_div_mul_right ((N/g : ℕ):ℝ) ((Q/g : ℕ):ℝ)
    (show (g:ℝ) ≠ 0 by positivity), hN, hQ']
  simp [N, Q, div_pow, div_mul_div_comm]

theorem layer_full_denominator {A D U V : ℕ}
    (had : A.Coprime D) (hav : A.Coprime V) (hud : U.Coprime D)
    (huv : U.Coprime V) (j : ℕ) :
    (A*U^j).Coprime (D*V^j) :=
  (had.mul_right (hav.pow_right j)).mul_left
    ((hud.pow_left j).mul_right ((huv.pow_left j).pow_right j))

/-- Any strict tolerance above the optimized polynomial bound is also
achievable over the prescribed prime supply. The coefficient mass determines
the mesh. This includes the zero polynomial when the balancing point is small. -/
theorem optimized_prime_recovery {P : Set ℕ}
    (hP : ∀ k : ℕ, ∃ p ∈ P, p.Prime ∧ k < p)
    (hb1 : b < 1) (hc : ‖c‖ * Real.sqrt b = 1) (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1)
    (B : ℕ) {ε η : ℝ} (he : 0 < ε) (hη : 0 < η)
    (hx : ‖unitVector - stepMap hb c unitVector - genSum a d‖ ≤ ε)
    (hbudget : 9 * ((1 + Real.sqrt b) / (1 - Real.sqrt b)) ^ 2 * ε ^ 2 < η ^ 6) :
    ∃ y : Hilbert, PrimeTrial P B y ∧ ‖unitVector - y‖ ≤ η := by
  let A := (1 + Real.sqrt b) / (1 - Real.sqrt b)
  let M := ⌊(3*A/ε^2) ^ (1/3 : ℝ)⌋₊
  have hu : ‖unitVector - invTrial (stepMap hb c) (quadTaper (M+1)) (genSum a d) M‖ < η := by
    by_contra! h
    exact (not_lt_of_ge (pow_le_pow_left₀ hη.le h 6))
      ((quadTaper_optimized hb c (genSum a d) hb1 hc he hx).trans_lt hbudget)
  generalize M = m at hu
  cases m with
  | zero => exact ⟨0, PrimeTrial.zero B, hu.le⟩
  | succ m =>
    let v := invTrial (stepMap hb c) (quadTaper (m+2)) (genSum a d) (m+1)
    let H := ∑ i, ‖layerScalar c (quadTaper (m+2)) m a d i‖
    let τ := η - ‖unitVector - v‖
    have ht : 0 < τ := sub_pos.mpr hu
    let Q := max 1 (H/τ)
    have hQ : 1 ≤ Q := le_max_left _ _
    obtain ⟨y,hy,h⟩ := invTrial_prime hb c (quadTaper (m+2)) a d hP hb1 ha m B hQ
    have hm : H/Q ≤ τ := by
      apply (div_le_iff₀ (zero_lt_one.trans_le hQ)).mpr
      rw [mul_comm]
      exact (div_le_iff₀ ht).mp (le_max_right _ _)
    have hv : ‖v-y‖ ≤ τ := by rw [norm_sub_rev]; exact h.trans hm
    refine ⟨y,hy,(norm_sub_le_norm_sub_add_norm_sub _ v _).trans ?_⟩
    exact (add_le_add le_rfl hv).trans_eq (by unfold τ; ring)

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.invTrial_generators' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms invTrial_generators

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.layer_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms layer_mass

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.layer_fraction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms layer_fraction

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.quadTaper_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms quadTaper_prime

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.optimized_prime_recovery' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms optimized_prime_recovery

end RiemannResearch.RH.Burnol.Volterra.NymanRange
