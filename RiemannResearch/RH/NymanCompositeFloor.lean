import RiemannResearch.RH.NymanIntegerCellEnergy
import RiemannResearch.RH.NymanPrimeInteractions
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Rational approximation with missing prime interactions

Source: user-provided argument. The full reciprocal-square mass of a
normalized witness is Q. Deleting the atom at one leaves Q - 1, while
the actual physical first cell has inverse mass (1 + h) / h.
-/

noncomputable section
open Set MeasureTheory
namespace RiemannResearch.RH.Burnol.ContinuousNyman

variable {ι : Type*} (S : Finset ι) (b d : ι → ℕ) (c : ι → ℂ)

private theorem remove_one {f : ℕ → ℝ} {x : ℝ}
    (hf : HasSum (fun k : ℕ => f k / (k : ℝ) ^ 2) x) :
    HasSum (fun n : ℕ => f (n + 2) / (↑(n + 2 : ℕ) : ℝ) ^ 2) (x - f 1) := by
  simpa [Finset.sum_range_succ] using (hasSum_nat_add_iff' 2).mpr hf

private theorem tail_pos {g : ℕ → ℝ} {Q : ℝ} (hg : g 1 = 1)
    (hm : HasSum (fun k : ℕ => g k / (k : ℝ) ^ 2) 0)
    (hs : HasSum (fun k : ℕ => (g k) ^ 2 / (k : ℝ) ^ 2) Q) : 0 < Q - 1 := by
  have hz : 0 ≤ jumpZeta := tsum_nonneg (fun _ => by positivity)
  have z := remove_one (f := fun _ => 1) jumpZeta_sum
  have m := remove_one hm
  have u := remove_one (f := fun k => (g k) ^ 2) hs
  rw [hg] at m
  rw [hg, one_pow] at u
  have y := (z.add (m.mul_left (2 * jumpZeta))).add (u.mul_left (jumpZeta ^ 2))
  have hy : 0 ≤ (jumpZeta - 1 + 2 * jumpZeta * (0 - 1)) + jumpZeta ^ 2 * (Q - 1) := by
    apply hasSum_le _ hasSum_zero y
    intro k
    refine le_trans (div_nonneg (sq_nonneg (1 + jumpZeta * g (k + 2)))
      (sq_nonneg (↑(k + 2 : ℕ) : ℝ))) (le_of_eq ?_)
    ring
  by_contra! h
  linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg jumpZeta) h]

private theorem weighted_jump (A : ℂ) (L : ℂ →+ ℝ)
    {g : ℕ → ℝ} (h1 : g 1 = 1) (hd : ∀ i ∈ S, 1 < d i)
    (hm : HasSum (fun k : ℕ => g k / (k : ℝ) ^ 2) 0)
    (hg : ∀ i ∈ S, HasSum (fun k : ℕ => g k * (if d i ∣ k then 1 else 0) / (k : ℝ) ^ 2) 0) :
    HasSum (fun n : ℕ => g (n + 2) * L (jumpDefect S d c A (n + 2)) / (↑(n + 2 : ℕ) : ℝ) ^ 2)
      (-L A) := by
  have term (i) (hi : i ∈ S) :
      HasSum (fun k : ℕ => g k * L (if d i ∣ k then c i else 0) / (k : ℝ) ^ 2) 0 := by
    have h := (hg i hi).mul_right (L (c i))
    rw [zero_mul] at h
    apply h.congr_fun
    intro k
    split_ifs <;> simp
    ring
  have sum := hasSum_sum term
  rw [Finset.sum_const_zero] at sum
  have full : HasSum (fun k : ℕ => g k * L (jumpDefect S d c A k) / (k : ℝ) ^ 2) 0 := by
    have h := (hm.mul_right (L A)).sub sum
    rw [zero_mul, sub_zero] at h
    apply h.congr_fun
    intro k
    rw [jumpDefect, map_sub, map_sum, mul_sub, Finset.mul_sum, sub_div]
    simp only [div_eq_mul_inv, Finset.sum_mul]
    ring
  have first : jumpDefect S d c A 1 = A := by
    rw [jumpDefect, Finset.sum_eq_zero, sub_zero]
    exact fun i hi => if_neg (fun ht => (hd i hi).not_ge (Nat.le_of_dvd (by decide) ht))
  simpa only [first, h1, one_mul, zero_sub] using
    (remove_one (f := fun k => g k * L (jumpDefect S d c A k)) full)

private theorem norm_components (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- Cauchy on k ≥ 2 with the exact atom subtraction, for any normalized contrast. -/
theorem jump_tail_lower (A : ℂ) {g : ℕ → ℝ} {Q : ℝ}
    (h1 : g 1 = 1) (hd : ∀ i ∈ S, 1 < d i)
    (hm : HasSum (fun k : ℕ => g k / (k : ℝ) ^ 2) 0)
    (hg : ∀ i ∈ S, HasSum (fun k : ℕ => g k * (if d i ∣ k then 1 else 0) / (k : ℝ) ^ 2) 0)
    (hs : HasSum (fun k : ℕ => (g k) ^ 2 / (k : ℝ) ^ 2) Q)
    (ht : Summable (fun n : ℕ => ‖jumpDefect S d c A (n + 2)‖ ^ 2 / (↑(n + 2 : ℕ) : ℝ) ^ 2)) :
    ‖A‖ ^ 2 / (Q - 1) ≤ ∑' n : ℕ, ‖jumpDefect S d c A (n + 2)‖ ^ 2 / (↑(n + 2 : ℕ) : ℝ) ^ 2 := by
  let D := Q - 1
  have hD : 0 < D := tail_pos h1 hm hs
  let J := jumpDefect S d c A
  let t (n : ℕ) := ‖J (n + 2)‖ ^ 2 / (↑(n + 2 : ℕ) : ℝ) ^ 2
  let T := ∑' n, t n
  have hT : HasSum t T := ht.hasSum
  have hR : HasSum (fun n : ℕ =>
      g (n + 2) * (J (n + 2)).re / (↑(n + 2 : ℕ) : ℝ) ^ 2) (-A.re) :=
    weighted_jump S d c A Complex.reAddGroupHom h1 hd hm hg
  have hI : HasSum (fun n : ℕ =>
      g (n + 2) * (J (n + 2)).im / (↑(n + 2 : ℕ) : ℝ) ^ 2) (-A.im) :=
    weighted_jump S d c A Complex.imAddGroupHom h1 hd hm hg
  have u := remove_one (f := fun k => (g k) ^ 2) hs
  rw [h1, one_pow] at u
  have y := (((hT.mul_left (D ^ 2)).add (hR.mul_left (2 * D * A.re))).add
    (hI.mul_left (2 * D * A.im))).add (u.mul_left (‖A‖ ^ 2))
  have hy : 0 ≤ D ^ 2 * T + 2 * D * A.re * (-A.re) + 2 * D * A.im * (-A.im) + ‖A‖ ^ 2 * D := by
    apply hasSum_le _ hasSum_zero y
    intro n
    refine le_trans (div_nonneg
      (add_nonneg (sq_nonneg (D * (J (n + 2)).re + g (n + 2) * A.re))
        (sq_nonneg (D * (J (n + 2)).im + g (n + 2) * A.im)))
      (sq_nonneg (↑(n + 2 : ℕ) : ℝ))) (le_of_eq ?_)
    simp only [t, norm_components]
    ring
  change ‖A‖ ^ 2 / D ≤ T
  apply (div_le_iff₀ hD).2
  apply le_of_mul_le_mul_left _ hD
  rw [norm_components] at hy ⊢
  linarith only [hy]

/-- Exact scalar minimization, retaining the nonnegative square. -/
theorem jump_minimum_identity (A : ℂ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (‖1 - A‖ ^ 2 / u + ‖A‖ ^ 2 / v) * (u + v) =
      1 + (((u + v) * A.re - v) ^ 2 + ((u + v) * A.im) ^ 2) / (u * v) := by
  simp only [norm_components, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  field_simp
  ring

/-- General floor with a normalized arithmetic contrast. -/
theorem contrast_error_floor {B Q : ℝ} (hB : 2 ≤ B)
    (hb : ∀ i ∈ S, 0 < b i) (hp : ∀ i ∈ S, b i < d i)
    (hc : ∀ i ∈ S, (d i).Coprime (b i)) (hcap : ∀ i ∈ S, (b i : ℝ) ≤ B)
    {g : ℕ → ℝ} (h1 : g 1 = 1)
    (hm : HasSum (fun k : ℕ => g k / (k : ℝ) ^ 2) 0)
    (hg : ∀ i ∈ S, HasSum (fun k : ℕ => g k * (if d i ∣ k then 1 else 0) / (k : ℝ) ^ 2) 0)
    (hs : HasSum (fun k : ℕ => (g k) ^ 2 / (k : ℝ) ^ 2) Q) :
    1 / (B * (2 * Q - 1) + 1) ≤ ‖unitVector - ∑ i ∈ S, c i • generator ((b i : ℝ) / d i)‖ ^ 2 := by
  have hpos : 0 < B := by linarith
  let h := 1 / B
  have hh : 0 < h := by unfold h; positivity
  have H := integer_cell_energy S b d c hh (one_div_le_one_div_of_le (by norm_num) hB)
    hb hp hc (fun i hi => by
      unfold h
      rw [mul_one_div]
      exact (div_le_one hpos).2 (hcap i hi))
  let A := rationalSlope S b d c
  have hd (i) (hi : i ∈ S) : 1 < d i := lt_of_le_of_lt (hb i hi) (hp i hi)
  have ht := jump_tail_lower S d c A h1 hd hm hg hs H.1
  have hQ := tail_pos h1 hm hs
  let u := 1 + h
  let v := 2 * (Q - 1)
  have hu : 0 < u := by dsimp [u]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have he := jump_minimum_identity A hu hv
  have hl : 1 / (u + v) ≤ ‖1 - A‖ ^ 2 / u + ‖A‖ ^ 2 / v := by
    apply (div_le_iff₀ (by positivity)).2
    rw [he]
    exact le_add_of_nonneg_right (by positivity)
  have e : 1 / (B * (2 * Q - 1) + 1) = h * (1 / (u + v)) := by
    rw [show B * (2 * Q - 1) + 1 = B * (u + v) by dsimp [u, v, h]; field_simp; ring]
    unfold h
    have huv : 0 < u + v := by positivity
    field_simp
  rw [e]
  refine le_trans (mul_le_mul_of_nonneg_left hl hh.le) (le_trans ?_ H.2)
  apply mul_le_mul_of_nonneg_left _ hh.le
  apply add_le_add_right
  rw [show ‖A‖ ^ 2 / v = ‖A‖ ^ 2 / (Q - 1) / 2 by unfold v; field_simp]
  exact div_le_div_of_nonneg_right ht (by norm_num)

/-- Finite orthogonal family, with exact reciprocal-cost improvement. -/
theorem multi_contrast_floor {B : ℝ} (hB : 2 ≤ B)
    (hb : ∀ i ∈ S, 0 < b i) (hp : ∀ i ∈ S, b i < d i)
    (hc : ∀ i ∈ S, (d i).Coprime (b i)) (hcap : ∀ i ∈ S, (b i : ℝ) ≤ B)
    {T : Finset (Finset ℕ)} (hne : T.Nonempty) (hT : ∀ F ∈ T, ∀ p ∈ F, Nat.Prime p)
    (hF : ∀ F ∈ T, F.Nonempty) (hmiss : ∀ F ∈ T, ∀ i ∈ S, ∃ p ∈ F, ¬ p ∣ d i) :
    1 / (B * (2 * (jumpZeta / contrastMass T) - 1) + 1) ≤
      ‖unitVector - ∑ i ∈ S, c i • generator ((b i : ℝ) / d i)‖ ^ 2 := by
  let m := contrastMass T
  have hm : 0 < m :=
    Finset.sum_pos (fun F h => one_div_pos.mpr (contrastCost_pos (hT F h))) hne
  let g k := combinedContrast T k / m
  have h1 : g 1 = 1 := by unfold g; rw [combinedContrast_one hT]; exact div_self hm.ne'
  apply contrast_error_floor S b d c hB hb hp hc hcap h1
  · have hz := hasSum_sum (fun F hf =>
      (primeContrast_mean (hT F hf) (hF F hf)).div_const (contrastCost F))
    have hz' := hz.div_const m
    simp only [zero_div, Finset.sum_const_zero] at hz'
    apply hz'.congr_fun
    intro k
    unfold g combinedContrast
    simp only [div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · intro i hi
    have hz := hasSum_sum (fun F hf =>
      (primeContrast_dvd (hT F hf) (hmiss F hf i hi)).div_const (contrastCost F))
    have hz' := hz.div_const m
    simp only [zero_div, Finset.sum_const_zero] at hz'
    apply hz'.congr_fun
    intro k
    unfold g combinedContrast
    simp only [div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · have hz := (combinedContrast_sq hT).div_const (m ^ 2)
    change HasSum _ (jumpZeta * m / m ^ 2) at hz
    rw [show jumpZeta * m / m ^ 2 = jumpZeta / m by field_simp] at hz
    exact hz.congr_fun fun k => by unfold g; ring

/-- A single missing interaction. No pairwise coprimality is required. -/
theorem missing_interaction_floor {B : ℝ} (hB : 2 ≤ B)
    (hb : ∀ i ∈ S, 0 < b i) (hp : ∀ i ∈ S, b i < d i)
    (hc : ∀ i ∈ S, (d i).Coprime (b i)) (hcap : ∀ i ∈ S, (b i : ℝ) ≤ B)
    {F : Finset ℕ} (hne : F.Nonempty) (hF : ∀ p ∈ F, Nat.Prime p)
    (hmiss : ∀ i ∈ S, ∃ p ∈ F, ¬ p ∣ d i) :
    1 / (B * (2 * (jumpZeta * contrastCost F) - 1) + 1) ≤
      ‖unitVector - ∑ i ∈ S, c i • generator ((b i : ℝ) / d i)‖ ^ 2 :=
  contrast_error_floor S b d c hB hb hp hc hcap (primeContrast_one hF)
    (primeContrast_mean hF hne) (fun i hi => primeContrast_dvd hF (hmiss i hi))
    (primeContrast_sq F hF)

/-- Uniform prime-factor complexity, regardless of overlap or multiplicity. -/
theorem composite_numerator_floor {B : ℝ} (hB : 2 ≤ B)
    (hb : ∀ i ∈ S, 0 < b i) (hp : ∀ i ∈ S, b i < d i)
    (hc : ∀ i ∈ S, (d i).Coprime (b i)) (hcap : ∀ i ∈ S, (b i : ℝ) ≤ B)
    {r : ℕ} (hr : ∀ i ∈ S, (d i).primeFactors.card ≤ r)
    {F : Finset ℕ} (hcard : F.card = r + 1) (hF : ∀ p ∈ F, Nat.Prime p) :
    1 / (B * (2 * (jumpZeta * contrastCost F) - 1) + 1) ≤
      ‖unitVector - ∑ i ∈ S, c i • generator ((b i : ℝ) / d i)‖ ^ 2 := by
  apply missing_interaction_floor S b d c hB hb hp hc hcap
    (Finset.card_pos.mp (by omega : 0 < F.card)) hF
  intro i hi
  have lt : (d i).primeFactors.card < F.card := by rw [hcard]; exact Nat.lt_succ_of_le (hr i hi)
  obtain ⟨p, hp', hn⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  exact ⟨p, hp', fun he => hn (Nat.mem_primeFactors.mpr
    ⟨hF p hp', he, ((hb i hi).trans (hp i hi)).ne'⟩)⟩

/-- The same obstruction holds for the full closed span, including infinite dictionaries. -/
theorem closed_composite_floor {B : ℝ} (hB : 2 ≤ B)
    (hb : ∀ i, 0 < b i) (hp : ∀ i, b i < d i)
    (hc : ∀ i, (d i).Coprime (b i)) (hcap : ∀ i, (b i : ℝ) ≤ B)
    {r : ℕ} (hr : ∀ i, (d i).primeFactors.card ≤ r)
    {F : Finset ℕ} (hcard : F.card = r + 1) (hF : ∀ p ∈ F, Nat.Prime p)
    {x : Hilbert} (hx : x ∈ (Submodule.span ℂ
      (Set.range (fun i => generator ((b i : ℝ) / d i)))).topologicalClosure) :
    1 / (B * (2 * (jumpZeta * contrastCost F) - 1) + 1) ≤ ‖unitVector - x‖ ^ 2 := by
  let D := Submodule.span ℂ (Set.range (fun i => generator ((b i : ℝ) / d i)))
  let H := {y : Hilbert |
    1 / (B * (2 * (jumpZeta * contrastCost F) - 1) + 1) ≤ ‖unitVector - y‖ ^ 2}
  have hcl : IsClosed H := isClosed_le continuous_const (by fun_prop)
  have hd : (D : Set Hilbert) ⊆ H := by
    intro y hy
    obtain ⟨v, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy
    exact composite_numerator_floor v.support b d v hB (fun i _ => hb i)
      (fun i _ => hp i) (fun i _ => hc i) (fun i _ => hcap i) (fun i _ => hr i) hcard hF
  exact closure_minimal hd hcl hx

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.jump_tail_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms jump_tail_lower

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.jump_minimum_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms jump_minimum_identity

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.contrast_error_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contrast_error_floor

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.multi_contrast_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms multi_contrast_floor

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.missing_interaction_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms missing_interaction_floor

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.composite_numerator_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms composite_numerator_floor

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.closed_composite_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms closed_composite_floor

end RiemannResearch.RH.Burnol.ContinuousNyman
