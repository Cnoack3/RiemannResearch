import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Centered products for the reciprocal-square law

Source: user-provided argument. We multiply each centered factor by p² so
the product is 1 at 1. The weight at 0 vanishes by totalized division.
Only finite sets of primes are needed. Scaling a summation index proves
the cancellation even for indicators involving higher powers of other primes.
-/

noncomputable section
open Set
namespace RiemannResearch.RH.Burnol.ContinuousNyman

/-- Unnormalized mass of the positive integers. -/
def jumpZeta : ℝ := ∑' k : ℕ, 1 / (k : ℝ) ^ 2

/-- Scaled centered divisibility product. -/
def primeContrast (F : Finset ℕ) (k : ℕ) : ℝ :=
  ∏ p ∈ F, if p ∣ k then 1 - (p : ℝ) ^ 2 else 1

/-- Squared norm with probability normalization. -/
def contrastCost (F : Finset ℕ) : ℝ := ∏ p ∈ F, ((p : ℝ) ^ 2 - 1)

theorem jumpZeta_sum : HasSum (fun k : ℕ => 1 / (k : ℝ) ^ 2) jumpZeta :=
  (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).hasSum

theorem contrastCost_pos {F : Finset ℕ} (hF : ∀ p ∈ F, Nat.Prime p) :
    0 < contrastCost F := by
  apply Finset.prod_pos
  intro p hp
  have h : (2 : ℝ) ≤ p := by exact_mod_cast (hF p hp).two_le
  nlinarith

theorem primeContrast_one {F : Finset ℕ} (hF : ∀ p ∈ F, Nat.Prime p) :
    primeContrast F 1 = 1 := by
  apply Finset.prod_eq_one
  intro p hp
  simp [Nat.dvd_one, (hF p hp).ne_one]

private theorem contrast_mul {p : ℕ} {F : Finset ℕ} (hp : Nat.Prime p)
    (hF : ∀ q ∈ F, Nat.Prime q) (hn : p ∉ F) (k : ℕ) :
    primeContrast F (p * k) = primeContrast F k := by
  apply Finset.prod_congr rfl
  intro q hq
  have hc := (Nat.coprime_primes (hF q hq) hp).2 (show q ≠ p by rintro rfl; contradiction)
  simp only [hc.dvd_mul_left]

private theorem bounded_contrast (F : Finset ℕ) :
    ∃ M : ℝ, ∀ k, |primeContrast F k| ≤ M := by
  refine ⟨∏ p ∈ F, (1 + (p : ℝ) ^ 2), fun k => ?_⟩
  unfold primeContrast
  rw [Finset.abs_prod]
  apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
  intro p _
  split_ifs <;> rw [abs_le] <;> constructor <;> nlinarith [sq_nonneg (p : ℝ)]

private theorem sum_bounded {f : ℕ → ℝ} {M : ℝ} (hf : ∀ k, |f k| ≤ M) :
    Summable (fun k => f k / (k : ℝ) ^ 2) := by
  apply Summable.of_norm_bounded (g := fun k : ℕ => M * (1 / (k : ℝ) ^ 2))
    (jumpZeta_sum.summable.mul_left M)
  intro k
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (k : ℝ)), mul_one_div]
  exact div_le_div_of_nonneg_right (hf k) (sq_nonneg _)

/-- Under invariance by multiplication by p, the mass of the multiples
is exactly p⁻² times the total. No assumption of density is needed. -/
theorem multiples_hasSum {p : ℕ} (hp : 0 < p) {f : ℕ → ℝ} {a : ℝ}
    (hf : HasSum (fun k => f k / (k : ℝ) ^ 2) a) (hinv : ∀ k, f (p * k) = f k) :
    HasSum (fun k : ℕ => (if p ∣ k then f k else 0) / (k : ℝ) ^ 2) (a / (p : ℝ) ^ 2) := by
  have hi : Function.Injective (fun k : ℕ => p * k) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hp h
  refine (hi.hasSum_iff (fun k hk => ?_)).mp ?_
  · have h : ¬p ∣ k := fun ⟨m, hm⟩ => hk ⟨m, hm.symm⟩
    simp [h]
  · apply (hf.div_const ((p : ℝ) ^ 2)).congr_fun
    intro k
    simp only [Function.comp_apply, dvd_mul_right, if_true, hinv, Nat.cast_mul, mul_pow]
    ring

private theorem centered_insert {p : ℕ} (hp : Nat.Prime p) {f : ℕ → ℝ} {a : ℝ}
    (hf : HasSum (fun k => f k / (k : ℝ) ^ 2) a) (hinv : ∀ k, f (p * k) = f k) :
    HasSum (fun k : ℕ => (if p ∣ k then 1 - (p : ℝ) ^ 2 else 1) * f k / (k : ℝ) ^ 2) 0 := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have h := hf.sub ((multiples_hasSum hp.pos hf hinv).mul_left ((p : ℝ) ^ 2))
  rw [show a - (p : ℝ) ^ 2 * (a / (p : ℝ) ^ 2) = 0 by field_simp <;> ring] at h
  apply h.congr_fun
  intro k
  split_ifs <;> ring

/-- One prime invisible to f suffices, even if f depends on all other primes. -/
theorem primeContrast_orthogonal {F : Finset ℕ} (hF : ∀ q ∈ F, Nat.Prime q)
    {p : ℕ} (hp : p ∈ F) {f : ℕ → ℝ} {M : ℝ} (hf : ∀ k, |f k| ≤ M)
    (hinv : ∀ k, f (p * k) = f k) :
    HasSum (fun k : ℕ => primeContrast F k * f k / (k : ℝ) ^ 2) 0 := by
  let G := F.erase p
  have hG (q) (hq : q ∈ G) := hF q (Finset.mem_of_mem_erase hq)
  obtain ⟨L, hL⟩ := bounded_contrast G
  let u k := primeContrast G k * f k
  have hu (k) : |u k| ≤ L * M := by
    unfold u
    rw [abs_mul]
    exact mul_le_mul (hL k) (hf k) (abs_nonneg _) ((abs_nonneg _).trans (hL k))
  have hui (k) : u (p * k) = u k := by
    unfold u
    rw [hinv, contrast_mul (hF p hp) hG (Finset.notMem_erase _ _)]
  apply (centered_insert (hF p hp) (sum_bounded hu).hasSum hui).congr_fun
  intro k
  have he : primeContrast F k = (if p ∣ k then 1 - (p:ℝ) ^ 2 else 1) * primeContrast G k := by
    unfold primeContrast G
    exact (Finset.mul_prod_erase _ _ hp).symm
  rw [he, mul_assoc]

/-- Works for repeated and overlapping denominators, including prime powers. -/
theorem primeContrast_dvd {F : Finset ℕ} (hF : ∀ q ∈ F, Nat.Prime q)
    {d : ℕ} (hmiss : ∃ p ∈ F, ¬ p ∣ d) :
    HasSum (fun k : ℕ => primeContrast F k * (if d ∣ k then 1 else 0) / (k : ℝ) ^ 2) 0 := by
  obtain ⟨p, hp, hn⟩ := hmiss
  apply primeContrast_orthogonal hF hp (M := 1)
  · intro k
    split_ifs <;> norm_num
  · intro k
    simp only [((hF p hp).coprime_iff_not_dvd.mpr hn).symm.dvd_mul_left]

theorem primeContrast_mean {F : Finset ℕ} (hF : ∀ q ∈ F, Nat.Prime q) (hne : F.Nonempty) :
    HasSum (fun k : ℕ => primeContrast F k / (k : ℝ) ^ 2) 0 := by
  obtain ⟨p, hp⟩ := hne
  simpa using (primeContrast_dvd hF (d := 1) ⟨p, hp, by simp [(hF p hp).ne_one]⟩)

/-- Exact unnormalized second moment. -/
theorem primeContrast_sq (F : Finset ℕ) (hF : ∀ q ∈ F, Nat.Prime q) :
    HasSum (fun k : ℕ => (primeContrast F k) ^ 2 / (k : ℝ) ^ 2) (jumpZeta * contrastCost F) := by
  induction F using Finset.induction_on with
  | empty => simpa [primeContrast, contrastCost] using jumpZeta_sum
  | @insert p F hp ih =>
    have hp' := hF p (Finset.mem_insert_self _ _)
    have hG (q) (hq : q ∈ F) := hF q (Finset.mem_insert_of_mem hq)
    have h := ih hG
    have inv (k) : (primeContrast F (p * k)) ^ 2 = (primeContrast F k) ^ 2 := by
      rw [contrast_mul hp' hG hp]
    have hc := centered_insert hp' h inv
    have hsum := (h.mul_left ((p : ℝ) ^ 2 - 1)).add (hc.mul_left (2 - (p : ℝ) ^ 2))
    rw [show contrastCost (insert p F) = ((p:ℝ) ^ 2 - 1) * contrastCost F from
      Finset.prod_insert hp]
    rw [mul_zero, add_zero, mul_left_comm] at hsum
    apply hsum.congr_fun
    intro k
    rw [show primeContrast (insert p F) k =
        (if p ∣ k then 1 - (p : ℝ) ^ 2 else 1) * primeContrast F k from Finset.prod_insert hp]
    split_ifs <;> ring

theorem primeContrast_cross {F G : Finset ℕ} (hF : ∀ q ∈ F, Nat.Prime q)
    (hG : ∀ q ∈ G, Nat.Prime q) (hne : F ≠ G) :
    HasSum (fun k : ℕ => primeContrast F k * primeContrast G k / (k : ℝ) ^ 2) 0 := by
  have aux {U V : Finset ℕ} (hU : ∀ q ∈ U, Nat.Prime q)
      (hV : ∀ q ∈ V, Nat.Prime q) (hn : ¬ U ⊆ V) :
      HasSum (fun k : ℕ => primeContrast U k * primeContrast V k / (k : ℝ) ^ 2) 0 := by
    obtain ⟨p, hp, hv⟩ := Finset.not_subset.mp hn
    obtain ⟨M, hM⟩ := bounded_contrast V
    exact primeContrast_orthogonal hU hp hM (contrast_mul (hU p hp) hV hv)
  by_cases h : F ⊆ G
  · exact (aux hG hF (fun h' => hne (Finset.Subset.antisymm h h'))).congr_fun
      (fun k => by rw [mul_comm])
  exact aux hF hG h

/-- Sum of reciprocal costs of the selected interactions. -/
def contrastMass (T : Finset (Finset ℕ)) : ℝ := ∑ F ∈ T, 1 / contrastCost F

/-- The coefficients optimizing the ratio of value squared at 1 to second moment. -/
def combinedContrast (T : Finset (Finset ℕ)) (k : ℕ) : ℝ :=
  ∑ F ∈ T, primeContrast F k / contrastCost F

theorem combinedContrast_one {T : Finset (Finset ℕ)}
    (hT : ∀ F ∈ T, ∀ q ∈ F, Nat.Prime q) : combinedContrast T 1 = contrastMass T := by
  exact Finset.sum_congr rfl fun F hF => by rw [primeContrast_one (hT F hF)]

theorem combinedContrast_sq {T : Finset (Finset ℕ)}
    (hT : ∀ F ∈ T, ∀ q ∈ F, Nat.Prime q) :
    HasSum (fun k : ℕ => (combinedContrast T k) ^ 2 / (k : ℝ) ^ 2) (jumpZeta * contrastMass T) := by
  have row (F) (hF : F ∈ T) :
      HasSum (fun k : ℕ => combinedContrast T k * primeContrast F k / (k : ℝ) ^ 2) jumpZeta := by
    have term (G) (hG : G ∈ T) :
        HasSum (fun k : ℕ => (primeContrast G k / contrastCost G) * primeContrast F k / (k : ℝ) ^ 2)
          (if G = F then jumpZeta else 0) := by
      split_ifs with he
      · subst G
        have h := (primeContrast_sq F (hT F hF)).div_const (contrastCost F)
        rw [mul_div_cancel_right₀ _ (contrastCost_pos (hT F hF)).ne'] at h
        exact h.congr_fun fun k => by ring
      · have h := (primeContrast_cross (hT G hG) (hT F hF) he).div_const (contrastCost G)
        rw [zero_div] at h
        exact h.congr_fun fun k => by ring
    have h := hasSum_sum term
    rw [Finset.sum_ite_eq' _ _ _, if_pos hF] at h
    exact h.congr_fun fun k => by simp only [combinedContrast, div_eq_mul_inv, Finset.sum_mul]
  have h := hasSum_sum (fun F hF => (row F hF).div_const (contrastCost F))
  rw [contrastMass, Finset.mul_sum]
  simp only [mul_one_div]
  apply h.congr_fun
  intro k
  rw [sq, show combinedContrast T k * combinedContrast T k =
      ∑ F ∈ T, combinedContrast T k * (primeContrast F k / contrastCost F) from
        Finset.mul_sum _ _ _, div_eq_mul_inv _ ((k:ℝ) ^ 2), Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring


/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.primeContrast_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms primeContrast_dvd

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.primeContrast_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms primeContrast_sq

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.primeContrast_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms primeContrast_cross

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.combinedContrast_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms combinedContrast_sq

end RiemannResearch.RH.Burnol.ContinuousNyman
