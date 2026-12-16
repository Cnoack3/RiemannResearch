import RiemannResearch.RH.NymanPeriodReflection
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Integer jumps of rational Nyman trials

Finite differences of the reciprocal residual detect reduced denominators.
The seven disjoint cells at 1, 2, 3 and 6 give a numerator-dependent energy bound.
-/

noncomputable section
open Set MeasureTheory
namespace RiemannResearch.RH.Burnol.ContinuousNyman

private theorem edge_floors (b p k : ℕ) (hp : 0 < p) {h : ℝ}
    (hh : 0 < h) (hs : (b : ℝ) * h < 1) (hb : 0 < b) :
    ⌊((b : ℝ)/p)*(k+h)⌋ = ((b*k/p : ℕ) : ℤ) ∧
    ⌊((b : ℝ)/p)*(k-h)⌋ =
      ((b*k/p : ℕ) : ℤ) - (if p ∣ b*k then 1 else 0) := by
  have hp' : (0 : ℝ) < p := by positivity
  have hb' : 0 < (b : ℝ) * h := by positivity
  have hd : ((b*k/p : ℕ) : ℝ)*p + ((b*k%p : ℕ) : ℝ) = (b : ℝ)*k := by
    exact_mod_cast Nat.div_add_mod' (b*k) p
  have hr : ((b*k%p : ℕ) : ℝ)+1 ≤ p := by exact_mod_cast Nat.mod_lt (b*k) hp
  have hz : (0 : ℝ) ≤ (b*k%p : ℕ) := by positivity
  have eq (v : ℝ) : (b : ℝ)/p*v = (b*v)/p := by ring
  constructor
  · apply Int.floor_eq_iff.mpr
    rw [eq]
    simp only [Int.cast_natCast, Int.cast_sub, Int.cast_one]
    constructor
    · apply (le_div_iff₀ hp').2
      nlinarith only [hd,hz,hb'.le]
    · apply (div_lt_iff₀ hp').2
      nlinarith only [hd,hr,hs]
  · by_cases h : p ∣ b*k
    · rw [if_pos h]
      have hr0 := Nat.mod_eq_zero_of_dvd h
      rw [hr0] at hd
      push_cast at hd
      apply Int.floor_eq_iff.mpr
      rw [eq]
      simp only [Int.cast_natCast, Int.cast_sub, Int.cast_one]
      constructor
      · apply (le_div_iff₀ hp').2
        have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast hp
        nlinarith only [hd,hs,hp1]
      · apply (div_lt_iff₀ hp').2
        nlinarith only [hd,hb']
    · rw [if_neg h, sub_zero]
      have hn : b*k%p ≠ 0 := fun hz => h (Nat.dvd_of_mod_eq_zero hz)
      have hr1 : 1 ≤ ((b*k%p : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      apply Int.floor_eq_iff.mpr
      rw [eq]
      simp only [Int.cast_natCast, Int.cast_sub, Int.cast_one]
      constructor
      · apply (le_div_iff₀ hp').2
        nlinarith only [hd,hr1,hs]
      · apply (div_lt_iff₀ hp').2
        nlinarith only [hd,hr,hb']

variable {ι : Type*} (S : Finset ι) (b p : ι → ℕ) (c : ι → ℂ)

/-- The step across k isolates the denominators dividing k, with the
parameter-weighted coefficient sum retained. The fractions are reduced. -/
theorem rational_residual_jump (k : ℕ) {h : ℝ} (hh : 0 < h) (hh1 : h < 1)
    (hb : ∀ i ∈ S, 0 < b i) (hp : ∀ i ∈ S, 0 < p i)
    (hc : ∀ i ∈ S, (p i).Coprime (b i)) (hs : ∀ i ∈ S, (b i : ℝ) * h < 1) :
    let a := fun i => (b i : ℝ)/p i
    reciprocalResidual S a c (k+h) - reciprocalResidual S a c (k-h) =
      (∑ i ∈ S, if p i ∣ k then c i else 0) - ∑ i ∈ S, c i*(a i : ℂ) := by
  dsimp only
  have h1 := edge_floors 1 1 k (by decide) hh (by simpa using hh1) (by decide)
  simp only [Nat.cast_one, div_one, one_mul, Nat.div_one, one_dvd, if_true] at h1
  unfold reciprocalResidual
  rw [show ∀ x y : ℂ, 1-x-(1-y) = y-x by intros; ring]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have he := edge_floors (b i) (p i) k (hp i hi) hh (hs i hi) (hb i hi)
  rw [h1.1, h1.2, he.1, he.2]
  have hd : p i ∣ b i*k ↔ p i ∣ k := ⟨(hc i hi).dvd_of_dvd_mul_left, fun ht => dvd_mul_of_dvd_right ht _⟩
  simp only [hd]
  split_ifs <;> push_cast <;> ring


/-- Four jumps recover exactly the total coefficient at reduced denominator six. -/
theorem six_residual_contrast {h : ℝ} (hh : 0 < h) (hh1 : h < 1)
    (hb : ∀ i ∈ S, 0 < b i) (hproper : ∀ i ∈ S, b i < p i)
    (hc : ∀ i ∈ S, (p i).Coprime (b i)) (hs : ∀ i ∈ S, (b i : ℝ) * h < 1) :
    let R := reciprocalResidual S (fun i => (b i : ℝ)/p i) c
    R (1+h) - (R (2+h)-R (2-h)) - (R (3+h)-R (3-h)) + (R (6+h)-R (6-h)) =
      1 + ∑ i ∈ S, if p i = 6 then c i else 0 := by
  let a := fun i => (b i : ℝ)/p i
  let R := reciprocalResidual S a c
  have hp (i) (hi : i ∈ S) := (hb i hi).trans (hproper i hi)
  have hR : R (1-h) = 1 := by
    have hu : ⌊1-h⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
    have hz (i) (hi : i ∈ S) : ⌊a i*(1-h)⌋ = 0 := by
      apply Int.floor_eq_zero_iff.mpr
      have ha0 : 0 < a i := div_pos (by exact_mod_cast hb i hi) (by exact_mod_cast hp i hi)
      have ha1 : a i < 1 := (div_lt_one (by exact_mod_cast hp i hi)).2 (by exact_mod_cast hproper i hi)
      exact ⟨mul_nonneg ha0.le (by linarith), (mul_lt_of_lt_one_left (by linarith : 0 < 1-h) ha1).trans (by linarith)⟩
    change 1 - ∑ i ∈ S, c i * ((a i * ⌊1-h⌋ - ⌊a i*(1-h)⌋ : ℝ) : ℂ) = 1
    rw [Finset.sum_eq_zero (fun i hi => by rw [hu,hz i hi]; simp), sub_zero]
  let B (k : ℕ) := ∑ i ∈ S, if p i ∣ k then c i else 0
  have hB : B 1 - B 2 - B 3 + B 6 = ∑ i ∈ S, if p i = 6 then c i else 0 := by
    unfold B
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    generalize p i = d
    by_cases hd : d ≤ 6
    · interval_cases d <;> norm_num
    · have hn {k : ℕ} (h0 : 0 < k) (h6 : k ≤ 6) : ¬d ∣ k := fun h => hd ((Nat.le_of_dvd h0 h).trans h6)
      simp [hn (k := 1) (by decide) (by decide),hn (k := 2) (by decide) (by decide),
        hn (k := 3) (by decide) (by decide),hn (k := 6) (by decide) le_rfl, Nat.ne_of_gt (Nat.lt_of_not_ge hd)]
  have hj (k : ℕ) : R (k+h)-R (k-h) = B k - ∑ i ∈ S, c i*(a i : ℂ) :=
    rational_residual_jump S b p c k hh hh1 hb hp hc hs
  have h₁ := hj 1
  have h₂ := hj 2
  have h₃ := hj 3
  have h₆ := hj 6
  norm_num only [Nat.cast_one,Nat.cast_ofNat] at h₁ h₂ h₃ h₆
  rw [hR] at h₁
  change R _ - (R _ - R _) - (R _ - R _) + (R _ - R _) = _
  linear_combination h₁ - h₂ - h₃ + h₆ + hB


/-- The reciprocal residual is separately constant on the two open jump-free cells. -/
theorem rational_residual_edge_const (k : ℕ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hu1 : u < 1) (hv1 : v < 1) (hb : ∀ i ∈ S, 0 < b i) (hp : ∀ i ∈ S, 0 < p i)
    (hsu : ∀ i ∈ S, (b i : ℝ)*u < 1) (hsv : ∀ i ∈ S, (b i : ℝ)*v < 1) :
    let R := reciprocalResidual S (fun i => (b i : ℝ)/p i) c
    R (k+u) = R (k+v) ∧ R (k-u) = R (k-v) := by
  have one (t : ℝ) (ht : 0 < t) (ht1 : t < 1) := edge_floors 1 1 k (by decide) ht (by simpa using ht1) (by decide)
  have h := one u hu hu1
  have g := one v hv hv1
  simp only [Nat.cast_one, div_one, one_mul, Nat.div_one, one_dvd, if_true] at h g
  dsimp only
  unfold reciprocalResidual
  constructor <;> congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi
  · rw [h.1,g.1,(edge_floors _ _ k (hp i hi) hu (hsu i hi) (hb i hi)).1,
      (edge_floors _ _ k (hp i hi) hv (hsv i hi) (hb i hi)).1]
  · rw [h.2,g.2,(edge_floors _ _ k (hp i hi) hu (hsu i hi) (hb i hi)).2,
      (edge_floors _ _ k (hp i hi) hv (hsv i hi) (hb i hi)).2]

private def sites : Fin 7 → ℕ := ![1,2,2,3,3,6,6]
private def leftSide : Fin 7 → Bool := ![false,true,false,true,false,true,false]
private def leftEdge (h : ℝ) (i : Fin 7) := (sites i : ℝ) - if leftSide i then h else 0

/-- The squared denominator-six contrast is controlled by the full physical
error and the reciprocal width of a rational jump-free cell. -/
theorem two_six_contrast_energy {h : ℝ} (hh : 0 < h) (hh2 : h ≤ 1/2)
    (hb : ∀ i ∈ S, 0 < b i) (hproper : ∀ i ∈ S, b i < p i)
    (hc : ∀ i ∈ S, (p i).Coprime (b i)) (hs : ∀ i ∈ S, (b i : ℝ) * h ≤ 1) :
    max (‖1 - ∑ i ∈ S, (if p i = 2 then c i else 0)‖^2)
        (‖1 + ∑ i ∈ S, (if p i = 6 then c i else 0)‖^2) ≤
      (99/h+1)*‖unitVector - ∑ i ∈ S, c i • generator ((b i : ℝ)/p i)‖^2 := by
  let a := fun i => (b i : ℝ)/p i
  let R := reciprocalResidual S a c
  let f := fun u => reciprocalTrialLoss S a c u / u^2
  let l := leftEdge h
  let z := fun i => R (l i + h/2)
  let w := fun i => l i * (l i+h)/h
  let I := fun i => Ioo (l i) (l i+h)
  have hp (i) (hi : i ∈ S) := (hb i hi).trans (hproper i hi)
  have small {v : ℝ} (hv : v < h) (i) (hi : i ∈ S) : (b i : ℝ)*v < 1 :=
    (mul_lt_mul_of_pos_left hv (by exact_mod_cast hb i hi)).trans_le (hs i hi)
  have hl (i : Fin 7) : 1 ≤ l i := by
    fin_cases i <;> norm_num [l,leftEdge,leftSide,sites] <;> linarith
  have hreg := (reciprocalTrial_full_integral S a c).2
  have subset (i) : I i ⊆ Ici (1:ℝ) := fun x hx => (hl i).trans hx.1.le
  have mass (i : Fin 7) : (∫ u in I i, f u) = ‖z i‖^2 / w i := by
    have hi : 0 < l i := zero_lt_one.trans_le (hl i)
    have he (u : ℝ) (hu : u ∈ I i) : R u = z i := by
      change l i < u ∧ u < l i + h at hu
      by_cases hj : leftSide i = true
      · have hl' : l i = (sites i : ℝ)-h := by simp [l,leftEdge,hj]
        rw [hl'] at hu
        have hv : 0 < (sites i : ℝ)-u := by linarith [hu.2]
        have hv' : (sites i : ℝ)-u < h := by linarith [hu.1]
        have hg := (rational_residual_edge_const S b p c (sites i) hv (v := h/2) (by linarith)
          (by linarith) (by linarith) hb hp (small hv') (small (by linarith))).2
        change R _ = R _ at hg
        dsimp only [z]
        rw [hl']
        convert hg using 2 <;> ring
      · have hl' : l i = (sites i : ℝ) := by simp [l,leftEdge,hj]
        rw [hl'] at hu
        have hv : 0 < u-(sites i : ℝ) := by linarith [hu.1]
        have hv' : u-(sites i : ℝ) < h := by linarith [hu.2]
        have hg := (rational_residual_edge_const S b p c (sites i) hv (v := h/2) (by linarith)
          (by linarith) (by linarith) hb hp (small hv') (small (by linarith))).1
        change R _ = R _ at hg
        dsimp only [z]
        rw [hl']
        convert hg using 2 <;> ring
    calc
      _ = ∫ u in I i, ‖z i‖^2 * (1/u^2) := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro u hu
        change ‖R u‖^2 / u^2 = _
        rw [he u hu]
        ring
      _ = _ := by
        change (∫ u in Ioo (l i) (l i+h), _) = _
        rw [integral_const_mul, ← integral_Icc_eq_integral_Ioo]
        have hv := Zeta23.MV.Adm.integral_inv_sq_Icc (a := l i) (b := l i+h) (c := 0)
          (by linarith) (Or.inl hi)
        simp only [sub_zero] at hv
        simp only [one_div] at hv ⊢
        rw [hv]
        dsimp [w]
        field_simp <;> ring
  have dis : Pairwise (fun i j => Disjoint (I i) (I j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro u hu hv
    change l i < u ∧ u < l i+h at hu
    change l j < u ∧ u < l j+h at hv
    fin_cases i <;> fin_cases j <;> norm_num [l,leftEdge,leftSide,sites] at hu hv hij <;> linarith
  have bound : (∑ i, ‖z i‖^2 / w i) ≤ ‖unitVector - ∑ i ∈ S, c i • generator (a i)‖^2 := by
    simp_rw [← mass]
    rw [← integral_iUnion_fintype (fun i => measurableSet_Ioo) dis (fun i => hreg.mono_set (subset i))]
    rw [finiteTrialResidual_norm_sq_eq_integral]
    change _ ≤ ∫ t in Ioc (0:ℝ) 1, _
    unfold trialResidualFunction
    rw [(reciprocalTrial_full_integral S a c).1]
    apply setIntegral_mono_set hreg (ae_of_all _ (fun u => div_nonneg (sq_nonneg _) (sq_nonneg _)))
    exact ae_of_all _ (iUnion_subset subset)
  have hw i : 0 < w i := by
    have : 0 < l i := zero_lt_one.trans_le (hl i)
    dsimp [w]; positivity
  have hsum : ∑ i, w i = 99/h+1 := by
    simp [w,l,leftEdge,leftSide,sites,Fin.sum_univ_succ]
    field_simp <;> ring
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 7))
    (fun i => Real.sqrt (w i)) (fun i => ‖z i‖/Real.sqrt (w i))
  have h₁ i : Real.sqrt (w i) * (‖z i‖/Real.sqrt (w i)) = ‖z i‖ := by
    field_simp [(Real.sqrt_pos.mpr (hw i)).ne']
  simp only [h₁,div_pow,Real.sq_sqrt (hw _).le,hsum] at cs
  have hid := six_residual_contrast S b p c (h := h/2) (by linarith) (by linarith)
    hb hproper hc (small (by linarith))
  let signs : Fin 7 → ℂ := ![1,1,-1,1,-1,-1,1]
  have he : 1 + (∑ i ∈ S, if p i = 6 then c i else 0) = ∑ i, signs i*z i := by
    dsimp only at hid
    rw [← hid]
    simp [signs,z,l,leftEdge,sites,leftSide,Fin.sum_univ_succ,R,a]
    ring_nf
  have hj (k : ℕ) := rational_residual_jump S b p c k (h := h/2) (by linarith)
    (by linarith) hb hp hc (small (by linarith))
  have hstart : R (1+h/2) = 1-∑ i ∈ S, c i*(a i : ℂ) := by
    have hf : ⌊1+h/2⌋ = 1 := Int.floor_eq_iff.mpr (by norm_num; constructor <;> linarith)
    unfold R reciprocalResidual
    rw [hf]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hp0 : 0 < p i := hp i hi
    have he := (edge_floors (b i) (p i) 1 hp0 (h := h/2) (by linarith)
      (small (by linarith) i hi) (hb i hi)).1
    simp only [Nat.cast_one,mul_one,Nat.div_eq_of_lt (hproper i hi),Nat.cast_zero] at he
    change c i * (((b i : ℝ)/p i * (1 : ℤ) - ⌊((b i : ℝ)/p i)*(1+h/2)⌋ : ℝ) : ℂ) = _
    rw [he]; simp [a]
  have j2 := hj 2
  change R ((2:ℕ)+h/2) - R ((2:ℕ)-h/2) = _ at j2
  norm_num only [Nat.cast_ofNat] at j2
  have sum2 : (∑ i ∈ S, if p i ∣ 2 then c i else 0) = ∑ i ∈ S, if p i = 2 then c i else 0 := by
    apply Finset.sum_congr rfl
    intro i hi
    have h1 : p i ≠ 1 := by have := hb i hi; have := hproper i hi; omega
    simp [Nat.dvd_prime Nat.prime_two, h1]
  rw [sum2] at j2
  let signs2 : Fin 7 → ℂ := ![1,1,-1,0,0,0,0]
  have he2 : 1 - (∑ i ∈ S, if p i = 2 then c i else 0) = ∑ i, signs2 i*z i := by
    have hh : 1 - (∑ i ∈ S, if p i = 2 then c i else 0) =
        R (1+h/2) - (R (2+h/2)-R (2-h/2)) := by linear_combination -hstart + j2
    rw [hh]
    simp [signs2,z,l,leftEdge,sites,leftSide,Fin.sum_univ_succ] <;> ring_nf
  have estimate (v : Fin 7 → ℂ) (hv : ∀ j, ‖v j‖ ≤ 1) :
      ‖∑ i, v i*z i‖^2 ≤ (99/h+1)*‖unitVector - ∑ i ∈ S, c i • generator (a i)‖^2 := by
    have htri := norm_sum_le Finset.univ (fun i => v i*z i)
    have hle : ‖∑ i, v i*z i‖ ≤ ∑ i, ‖z i‖ := htri.trans (Finset.sum_le_sum fun i _ => by
      rw [norm_mul]; simpa using mul_le_mul_of_nonneg_right (hv i) (norm_nonneg (z i)))
    exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans
      (cs.trans (mul_le_mul_of_nonneg_left bound (by positivity)))
  rw [he, he2]
  exact max_le (estimate signs2 (fun i => by fin_cases i <;> simp [signs2]))
    (estimate signs (fun i => by fin_cases i <;> simp [signs]))

/-- A numerator bound for dictionaries missing at least one of two and six.
This includes all prime denominators, with repetitions allowed. -/
theorem missing_denominator_numerator_floor {B : ℝ} (hB : 2 ≤ B)
    (hb : ∀ i ∈ S, 0 < b i) (hproper : ∀ i ∈ S, b i < p i)
    (hc : ∀ i ∈ S, (p i).Coprime (b i)) (hcap : ∀ i ∈ S, (b i : ℝ) ≤ B)
    (hmiss : (∀ i ∈ S, p i ≠ 2) ∨ (∀ i ∈ S, p i ≠ 6)) :
    1/(99*B+1) ≤ ‖unitVector - ∑ i ∈ S, c i • generator ((b i : ℝ)/p i)‖^2 := by
  have hpos : 0 < B := by linarith
  have h := two_six_contrast_energy S b p c (h := 1/B) (by positivity)
    (one_div_le_one_div_of_le (by norm_num) hB) hb hproper hc (fun i hi => by
      rw [mul_one_div]; exact (div_le_one hpos).2 (hcap i hi))
  have scale : (99:ℝ)/(1/B)+1 = 99*B+1 := by simp [div_eq_mul_inv]
  rw [scale] at h
  apply (div_le_iff₀ (by positivity)).2
  rw [mul_comm]
  rcases hmiss with h2 | h6
  · have g := (le_max_left _ _).trans h
    simpa [Finset.sum_eq_zero (fun i hi => if_neg (h2 i hi))] using g
  · have g := (le_max_right _ _).trans h
    simpa [Finset.sum_eq_zero (fun i hi => if_neg (h6 i hi))] using g


/-- A family of pairwise coprime reduced denominators omits either two or six. -/
theorem coprime_numerator_floor {B : ℝ} (hB : 2 ≤ B)
    (hb : ∀ i ∈ S, 0 < b i) (hproper : ∀ i ∈ S, b i < p i)
    (hc : ∀ i ∈ S, (p i).Coprime (b i)) (hcap : ∀ i ∈ S, (b i : ℝ) ≤ B)
    (hpair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (p i).Coprime (p j)) :
    1/(99*B+1) ≤ ‖unitVector - ∑ i ∈ S, c i • generator ((b i : ℝ)/p i)‖^2 := by
  by_cases h6 : ∀ i ∈ S, p i ≠ 6
  · exact missing_denominator_numerator_floor S b p c hB hb hproper hc hcap (Or.inr h6)
  push_neg at h6
  obtain ⟨j,hj,hj6⟩ := h6
  have h2 (i) (hi : i ∈ S) : p i ≠ 2 := by
    intro hi2
    have hij : i ≠ j := by rintro rfl; omega
    have h := hpair i hi j hj hij
    rw [hi2,hj6] at h
    exact (by decide : ¬Nat.Coprime 2 6) h
  exact missing_denominator_numerator_floor S b p c hB hb hproper hc hcap (Or.inl h2)


/-- The floor persists throughout the closed span of any fixed dictionary
omitting two or six. The index set and the denominators may be unbounded. -/
theorem closed_dictionary_error_floor {B : ℝ} (hB : 2 ≤ B)
    (hb : ∀ i, 0 < b i) (hproper : ∀ i, b i < p i)
    (hc : ∀ i, (p i).Coprime (b i)) (hcap : ∀ i, (b i : ℝ) ≤ B)
    (hmiss : (∀ i, p i ≠ 2) ∨ (∀ i, p i ≠ 6)) {x : Hilbert}
    (hx : x ∈ (Submodule.span ℂ (Set.range (fun i => generator ((b i : ℝ)/p i)))).topologicalClosure) :
    1/(99*B+1) ≤ ‖unitVector-x‖^2 := by
  let D := Submodule.span ℂ (Set.range (fun i => generator ((b i : ℝ)/p i)))
  let F := {y : Hilbert | 1/(99*B+1) ≤ ‖unitVector-y‖^2}
  have hf : IsClosed F := isClosed_le continuous_const (by fun_prop)
  have hd : (D : Set Hilbert) ⊆ F := by
    intro y hy
    obtain ⟨v,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy
    exact missing_denominator_numerator_floor v.support b p v hB (fun i _ => hb i)
      (fun i _ => hproper i) (fun i _ => hc i) (fun i _ => hcap i)
      (hmiss.imp (fun h i _ => h i) (fun h i _ => h i))
  exact closure_minimal hd hf hx

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.rational_residual_jump' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rational_residual_jump

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.six_residual_contrast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms six_residual_contrast

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.two_six_contrast_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms two_six_contrast_energy

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.missing_denominator_numerator_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms missing_denominator_numerator_floor

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.coprime_numerator_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms coprime_numerator_floor

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.closed_dictionary_error_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms closed_dictionary_error_floor

end RiemannResearch.RH.Burnol.ContinuousNyman
