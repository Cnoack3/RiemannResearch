import RiemannResearch.Analysis.DiskPowerDetection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear detection horizon for a conjugate family

We use twice the unnormalized triangular sum throughout. The even terms at
scale 2L dominate twice the sum at L. The kernel itself costs at most four
times as much after doubling. The two facts force incompatible bounds on
the weighted squared deviation of the even readings from two.

Source: ShortDeterminantHorizon.md, including the 128N variance argument.
Keeping the square in the boundary estimate and using its even terms
together with the even terms of the original square and one doubling
deficit gives the signed estimate, with horizons 8N and 10N.
-/

noncomputable section
open scoped BigOperators ComplexConjugate

namespace RiemannResearch.Analysis.LinearPowerDefect
open DiskPowerDetection

def W (J : ℕ) (f : ℕ → ℝ) := 2 * triangle J f

theorem w_const (J : ℕ) (c : ℝ) :
    W J (fun _ => c) = (J:ℝ) * ((J:ℝ)-1) * c := by
  rw [W, triangle_const]
  ring

private theorem w_add (J : ℕ) (f g : ℕ → ℝ) :
    W J (fun m => f m + g m) = W J f + W J g := by
  simp only [W, triangle, Finset.sum_add_distrib, mul_add]

private theorem w_sub (J : ℕ) (f g : ℕ → ℝ) :
    W J (fun m => f m - g m) = W J f - W J g := by
  simp only [W, triangle, Finset.sum_sub_distrib, mul_sub]

private theorem w_mul (J : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    W J (fun m => c * f m) = c * W J f := by
  simp only [W, triangle, ← Finset.mul_sum]
  ring

theorem w_le {J : ℕ} {f g : ℕ → ℝ}
    (h : ∀ m : ℕ, 0 < m → m < J → f m ≤ g m) : W J f ≤ W J g := by
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 2)
  exact Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun m hm =>
    h (m+1) (Nat.succ_pos _) (lt_of_le_of_lt (Finset.mem_range.mp hm) (Finset.mem_range.mp hj))

private theorem even_prefix (f : ℕ → ℝ) (j : ℕ)
    (h : ∀ m : ℕ, 0 < m → m ≤ 2*j → 0 ≤ f m) :
    ∑ m ∈ Finset.range j, f (2*(m+1)) ≤ ∑ m ∈ Finset.range (2*j), f (m+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2*(j+1) = 2*j+1+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ]
    rw [show 2*(j+1) = 2*j+1+1 by omega]
    exact add_le_add (le_trans (ih (fun m hm hM => h m hm (by omega)))
      (le_add_of_nonneg_right (h _ (by omega) (by omega)))) le_rfl

private theorem even_weight (f : ℕ → ℝ) (J : ℕ)
    (h : ∀ m : ℕ, 0 < m → m < 2*J → 0 ≤ f m) :
    2 * W J (fun m => f (2*m)) ≤ W (2*J) f := by
  have ht : 2 * triangle J (fun m => f (2*m)) ≤ triangle (2*J) f := by
    induction J with
    | zero => simp [triangle]
    | succ J ih =>
      have hi := ih (fun m hm hM => h m hm (by omega))
      have he := even_prefix f J (fun m hm hM => h m hm (by omega))
      unfold triangle at hi ⊢
      rw [show 2*(J+1) = 2*J+1+1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      linarith only [hi, he, h (2*J+1) (by omega) (by omega)]
  unfold W
  linarith only [ht]

private theorem geometric_bound (J : ℕ) (r b : ℝ) (hr : 0 ≤ r) (hb : 0 ≤ b)
    (he : r + r * b = b) : W J (fun m => r^m) ≤ 2 * (J:ℝ) * b := by
  have h (j : ℕ) : ∑ m ∈ Finset.range j, r^(m+1) ≤ b := by
    induction j with
    | zero => simpa using hb
    | succ j ih =>
      rw [Finset.sum_range_succ']
      have hs (k : ℕ) : r^(k+1+1) = r * r^(k+1) := pow_succ' r _
      simp only [hs, ← Finset.mul_sum, zero_add, pow_one]
      linarith only [he, mul_le_mul_of_nonneg_left ih hr]
  unfold W triangle
  have hs := Finset.sum_le_sum (s := Finset.range J) (fun j _ => h j)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  linarith only [hs]

private theorem kernel_step (z : ℂ) (j : ℕ) :
    kernel (j+1) z = kernel j z + 1 + 2 * (z * chain z j).re := by
  unfold kernel triangle
  rw [Finset.sum_range_succ]
  have ha : (z * chain z j).re = ∑ m ∈ Finset.range j, (z^(m+1)).re := by
    simp only [chain, Finset.mul_sum, Complex.re_sum, pow_succ' z]
  rw [ha, Nat.cast_add, Nat.cast_one]
  ring

private theorem kernel_join (z : ℂ) (u v : ℕ) :
    kernel (u+v) z = kernel u z + kernel v z + 2 * (z * chain z u * chain z v).re := by
  induction v with
  | zero => simp [kernel, chain, triangle]
  | succ v ih =>
    have hc : chain z (u+v) = chain z v + z^v * chain z u := by
      rw [Nat.add_comm u v]
      simp only [chain, Finset.sum_range_add, pow_add, Finset.mul_sum]
    have hs : chain z (v+1) = chain z v + z^v := by unfold chain; rw [Finset.sum_range_succ]
    rw [← Nat.add_assoc, kernel_step, ih, kernel_step, hs, hc,
      show z * (chain z v + z^v * chain z u) = z * chain z v + z * chain z u * z^v by ring,
      mul_add (z * chain z u), Complex.add_re, Complex.add_re]
    ring

theorem kernel_double {z : ℂ} (hz : ‖z‖ ≤ 1) (L : ℕ) :
    kernel (2*L) z ≤ 4 * kernel L z := by
  have hb : ‖chain z L‖^2 ≤ kernel L z := by
    rw [kernel_identity]
    exact le_add_of_nonneg_right (mul_nonneg (by nlinarith [norm_nonneg z])
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  have he : (z * chain z L * chain z L).re ≤ ‖chain z L‖^2 := by
    refine (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans ?_)
    rw [norm_mul, norm_mul, mul_assoc, sq]
    exact mul_le_of_le_one_left (by positivity) hz
  rw [two_mul L, kernel_join]
  linarith only [hb,he]

variable {ι : Type*} [Fintype ι]

def U (z : ι → ℂ) (m : ℕ) := 2 * ∑ j, (z j ^ m).re

private theorem w_sum (J : ℕ) (f : ι → ℕ → ℝ) :
    W J (fun m => ∑ i, f i m) = ∑ i, W J (f i) := by
  unfold W triangle
  rw [← Finset.mul_sum]
  congr 1
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]

private theorem pair_kernel (J : ℕ) (a b : ℂ) :
    W J (fun m => (a^m).re * (2 * (b^m).re)) =
      kernel J (a*b) + kernel J (conj a*b) - 2 * (J:ℝ) := by
  have he (m : ℕ) : (a^m).re * (2 * (b^m).re) = ((a*b)^m).re + ((conj a*b)^m).re := by
    rw [mul_pow, mul_pow, ← map_pow]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  simp only [he, w_add]
  unfold kernel W
  ring

private theorem w_square_nonneg (J : ℕ) (f : ℕ → ℝ) :
    0 ≤ W J (fun m => f m ^ 2) := by
  have h : W J (fun _ => 0) ≤ W J (fun m => f m ^ 2) :=
    w_le fun _ _ _ => sq_nonneg _
  simpa only [w_const, mul_zero] using h

/-- Retain the full squared error against a multiple of one boundary mode. -/
theorem boundary_remainder (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) (i : ι) (hi : ‖z i‖ = 1)
    (p : ℕ → ℝ) (J : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (hp : ∀ m : ℕ, 0 < m → m < J → |p m - U z m| ≤ (1/3:ℝ)^m) :
    (2*c - c^2/2) * ((J:ℝ)^2 + kernel J (z i * z i)) -
      4*c * (Fintype.card ι:ℝ) * J + (c^2 - 2*c) * J +
      W J (fun m => (p m - c * (z i ^ m).re)^2) ≤ W J (fun m => p m ^ 2) := by
  let a := z i
  let t := fun m : ℕ => (a^m).re
  have ha : ‖a‖ = 1 := hi
  have hunit : conj a * a = 1 := by
    rw [mul_comm, Complex.mul_conj, ← Complex.sq_norm, ha]
    norm_num
  have hu : W J (fun m => t m * U z m) =
      ∑ j, (kernel J (a*z j) + kernel J (conj a*z j) - 2 * (J:ℝ)) := by
    unfold t U
    simp only [Finset.mul_sum]
    rw [w_sum J (fun j m => (a^m).re * (2 * (z j ^ m).re))]
    simp only [pair_kernel]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hu
  have hlo : kernel J (a*a) + (J:ℝ)^2 ≤
      ∑ j, (kernel J (a*z j) + kernel J (conj a*z j)) := by
    have hh := Finset.single_le_sum
      (f := fun j => kernel J (a*z j) + kernel J (conj a*z j))
      (fun j _ => add_nonneg (kernel_nonneg (by rw [norm_mul, ha, one_mul]; exact hz j) J)
        (kernel_nonneg (by rw [norm_mul, Complex.norm_conj, ha, one_mul]; exact hz j) J))
      (Finset.mem_univ i)
    change kernel J (a*a) + kernel J (conj a*a) ≤ _ at hh
    rwa [hunit, kernel_one] at hh
  have hsq : 2 * W J (fun m => t m ^ 2) =
      kernel J (a*a) + (J:ℝ)^2 - 2 * (J:ℝ) := by
    rw [← w_mul, ← kernel_one J, ← hunit, ← pair_kernel]
    apply congrArg (W J)
    funext m
    unfold t
    ring
  have ht : W J (fun m => 2*c * (t m * U z m) - c^2 * (t m ^ 2) -
      2*c * ((1/3:ℝ)^m) + (p m - c * t m)^2) ≤ W J (fun m => p m ^ 2) := by
    apply w_le
    intro m hm hM
    have htm : |t m| ≤ 1 := by
      exact (Complex.abs_re_le_norm _).trans (by rw [norm_pow, ha, one_pow])
    have hd : |t m * (p m - U z m)| ≤ (1/3:ℝ)^m := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) htm).trans (hp m hm hM)
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hd).1 hc]
  rw [w_add, w_sub, w_sub, w_mul, w_mul, w_mul] at ht
  have hg := geometric_bound J (1/3) (1/2) (by norm_num) (by norm_num) (by norm_num)
  change (2*c - c^2/2) * ((J:ℝ)^2 + kernel J (a*a)) -
      4*c * (Fintype.card ι:ℝ) * J + (c^2 - 2*c) * J +
      W J (fun m => (p m - c * t m)^2) ≤ _
  linarith only [ht, mul_le_mul_of_nonneg_left hg hc, congrArg (c * ·) hu,
    mul_le_mul_of_nonneg_left hlo hc, congrArg (c^2 * ·) hsq]

/-- The same boundary occurrence and its conjugate both contribute. -/
theorem boundary_square (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) (i : ι) (hi : ‖z i‖ = 1)
    (p : ℕ → ℝ) (J : ℕ)
    (hp : ∀ m : ℕ, 0 < m → m < J → |p m - U z m| ≤ (1/3:ℝ)^m) :
    2 * (J:ℝ)^2 - 8 * (Fintype.card ι:ℝ) * J ≤ W J (fun m => p m ^ 2) := by
  have h := boundary_remainder z hz i hi p J 2 (by norm_num) hp
  have hk : 0 ≤ kernel J (z i * z i) := kernel_nonneg (by rw [norm_mul, hi, one_mul]) J
  linarith only [h, hk, w_square_nonneg J (fun m => p m - 2 * (z i ^ m).re)]

private theorem even_trace (z : ι → ℂ) (J : ℕ) :
    W J (fun m => U z (2*m)) =
      2 * ((∑ j, kernel J (z j ^ 2)) - (Fintype.card ι:ℝ) * J) := by
  unfold U
  rw [w_mul, w_sum J (fun j m => (z j ^ (2*m)).re)]
  simp only [kernel, pow_mul, W, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

private theorem compare_even (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) (J : ℕ) :
    W (2*J) (fun m => U z (2*m)) ≤
      4 * W J (fun m => U z (2*m)) + 4 * (Fintype.card ι:ℝ) * J := by
  have hh : (∑ j, kernel (2*J) (z j ^ 2)) ≤ ∑ j, 4 * kernel J (z j ^ 2) := by
    refine Finset.sum_le_sum fun j _ => kernel_double ?_ _
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hz j)
  rw [← Finset.mul_sum] at hh
  rw [even_trace, even_trace]
  push_cast
  linarith only [hh]

private theorem even_error (z : ι → ℂ) (p : ℕ → ℝ) (J : ℕ)
    (hp : ∀ m : ℕ, 0 < m → m < J → |p (2*m) - U z (2*m)| ≤ (1/3:ℝ)^(2*m)) :
    |W J (fun m => p (2*m)) - W J (fun m => U z (2*m))| ≤ (J:ℝ)/4 := by
  have hg := geometric_bound J (1/9) (1/8) (by norm_num) (by norm_num) (by norm_num)
  have he (m : ℕ) (hm : 0 < m) (hM : m < J) :
      |p (2*m) - U z (2*m)| ≤ (1/9:ℝ)^m := by
    have hh := hp m hm hM
    rwa [pow_mul, show (1/3:ℝ)^2 = 1/9 by norm_num] at hh
  have h₁ : W J (fun m => U z (2*m) - p (2*m)) ≤ W J (fun m => (1/9:ℝ)^m) := by
    refine w_le fun m hm hM => ?_
    linarith only [(abs_le.mp (he m hm hM)).1]
  have h₂ : W J (fun m => p (2*m) - U z (2*m)) ≤ W J (fun m => (1/9:ℝ)^m) :=
    w_le fun m hm hM => (abs_le.mp (he m hm hM)).2
  rw [w_sub] at h₁ h₂
  exact abs_le.mpr ⟨by linarith only [h₁,hg], by linarith only [h₂,hg]⟩

private theorem compare_readings (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1)
    (p : ℕ → ℝ) (L : ℕ)
    (hp : ∀ m : ℕ, 0 < m → m < 2*L → |p (2*m) - U z (2*m)| ≤ (1/3:ℝ)^(2*m)) :
    W (2*L) (fun m => p (2*m)) ≤ 4 * W L (fun m => p (2*m)) +
      4 * (Fintype.card ι:ℝ) * L + 3 * (L:ℝ)/2 := by
  have h₃ := (abs_le.mp (even_error z p L (fun m hm hM => hp m hm (by omega)))).1
  have h₄ := (abs_le.mp (even_error z p (2*L) hp)).2
  push_cast at h₄
  linarith only [compare_even z hz L, h₃, h₄]

private theorem variance_upper (q : ℕ → ℝ) (J : ℕ) (δ : ℝ)
    (h₁ : ∀ m : ℕ, 0 < m → m < 2*J → 0 ≤ q m + δ)
    (h₂ : ∀ m : ℕ, 0 < m → m < J → q m ^ 2 ≤ q (2*m) + δ) :
    2 * W J (fun m => (q m - 2)^2) ≤ W (2*J) q +
      ((2*J:ℕ):ℝ) * (((2*J:ℕ):ℝ)-1) * δ - 8 * W J q +
      8 * (J:ℝ) * ((J:ℝ)-1) := by
  have h := even_weight (fun m => q m + δ) J h₁
  have hb : W J (fun m => (q m - 2)^2) ≤
      W J (fun m => (q (2*m) + δ) - 4 * q m + 4) := by
    apply w_le
    intro m hm hM
    linarith only [h₂ m hm hM]
  rw [w_add, w_sub, w_mul, w_const] at hb
  rw [w_add (2*J), w_const] at h
  linarith only [h, hb]

private theorem variance_lower (q : ℕ → ℝ) (J : ℕ)
    (h : ∀ m : ℕ, 0 < m → m < J → q m ^ 2 ≤ q (2*m) + 1/50) :
    16 * W J q - 2 * (J:ℝ) * ((J:ℝ)-1) * (13+2/50) ≤
      W (2*J) (fun m => (q m - 2)^2) := by
  have hb : W J (fun m => 8 * q m - (13 + 2/50)) ≤
      W J (fun m => (q (2*m) - 2)^2) := by
    apply w_le
    intro m hm hM
    linarith only [h m hm hM, sq_nonneg (q m - 2), sq_nonneg (q (2*m) - 3)]
  rw [w_sub, w_mul, w_const] at hb
  have ht := even_weight (fun m => (q m - 2)^2) J (fun _ _ _ => sq_nonneg _)
  linarith only [ht,hb]

/-- Detection on the unit disk with geometrically shrinking error. -/
theorem normalized_defect (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) (i : ι) (hi : ‖z i‖ = 1)
    (p : ℕ → ℝ)
    (hp : ∀ m : ℕ, 0 < m → m ≤ 256 * Fintype.card ι → |p m - U z m| ≤ (1/3:ℝ)^m) :
    ∃ m : ℕ, 0 < m ∧ m < 128 * Fintype.card ι ∧ 1/50 < p m ^ 2 - p (2*m) := by
  by_contra! h
  let N := Fintype.card ι
  let J := 32*N
  let L := 2*J
  have hL : 2*L = 128 * Fintype.card ι := by unfold L J N; ring
  have hJ : 2*(2*L) = 256 * Fintype.card ι := by rw [hL]; ring
  let q := fun m => p (2*m)
  have h₀ (m : ℕ) (hm : 0 < m) (hM : m < 2*L) : p m ^ 2 ≤ q m + 1/50 := by
    unfold q
    linarith only [h m hm (hL ▸ hM)]
  have h₁ (m : ℕ) (hm : 0 < m) (hM : m < 2*L) : 0 ≤ q m + 1/50 :=
    (sq_nonneg _).trans (h₀ m hm hM)
  have h₂ (m : ℕ) (hm : 0 < m) (hM : m < L) : q m ^ 2 ≤ q (2*m) + 1/50 :=
    h₀ (2*m) (by omega) (by omega)
  have lower (r : ℕ) (hr : r ≤ L) :
      2 * (r:ℝ)^2 - 8 * (Fintype.card ι:ℝ) * r ≤
        W r q + (r:ℝ) * ((r:ℝ)-1) * (1/50) := by
    have he := boundary_square z hz i hi p r (fun m hm hM => hp m hm (by omega))
    have hv : W r (fun m => p m ^ 2) ≤ W r (fun m => q m + 1/50) :=
      w_le fun m hm hM => h₀ m hm (by omega)
    rw [w_add, w_const] at hv
    exact he.trans hv
  have hq : W (2*L) q ≤ 4 * W L q + 4 * (Fintype.card ι:ℝ) * L + 3 * (L:ℝ)/2 := by
    exact compare_readings z hz p L (fun m hm hM => hp (2*m) (by omega) (by omega))
  have hv := variance_upper q L (1/50) h₁ h₂
  have hw := variance_lower q J (fun m hm hM => h₂ m hm (by unfold L; omega))
  have hx := lower J (by unfold L; omega)
  have hy := lower L le_rfl
  have hn : (0:ℝ) < Fintype.card ι := by
    exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty ι from ⟨i⟩)
  have hlow : 4/5 * (L:ℝ)^2 ≤ 2 * W L (fun m => (q m - 2)^2) := by
    dsimp only [L,J,N] at hw hx ⊢
    push_cast at hw hx ⊢
    linarith only [hw,hx,hn]
  have hupp : 2 * W L (fun m => (q m - 2)^2) ≤ 289/400 * (L:ℝ)^2 := by
    dsimp only [L,J,N] at hv hy hq ⊢
    push_cast at hv hy hq ⊢
    linarith only [hv,hy,hq,hn]
  have hl : (0:ℝ) < L := by
    dsimp only [L,J,N]
    push_cast
    linarith only [hn]
  linarith only [hlow,hupp,sq_pos_of_pos hl]

/-- At length 2J the only extra readings are the even indices below 4J. -/
def PairedIndex (J r : ℕ) : Prop := r < 2*J ∨ ∃ m : ℕ, r = 2*m ∧ m < 2*J

/-- Keep one mode of the nonnegative doubling deficit, in the same
orientation as its contribution to the boundary square. -/
private theorem compare_kept (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) (i : ι)
    (p : ℕ → ℝ) (J : ℕ)
    (hp : ∀ m : ℕ, 0 < m → m < 2*J → |p (2*m) - U z (2*m)| ≤ (1/3:ℝ)^(2*m)) :
    W (2*J) (fun m => p (2*m)) + 2 * (4 * kernel J (z i * z i) -
        kernel (2*J) (z i * z i)) ≤ 4 * W J (fun m => p (2*m)) +
        4 * (Fintype.card ι:ℝ) * J + 3 * (J:ℝ)/2 := by
  have hh := Finset.single_le_sum
    (f := fun j => 4 * kernel J (z j ^ 2) - kernel (2*J) (z j ^ 2))
    (fun j _ => sub_nonneg.mpr (kernel_double
      (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hz j)) J))
    (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hh
  have h₃ := (abs_le.mp (even_error z p J (fun m hm hM => hp m hm (by omega)))).1
  have h₄ := (abs_le.mp (even_error z p (2*J) hp)).2
  rw [even_trace] at h₃ h₄
  rw [← sq (z i)]
  push_cast at h₄
  linarith only [hh,h₃,h₄]

/-- The two even contributions share a square centered at 1 + t. -/
theorem even_square_identity (J : ℕ) (q t : ℕ → ℝ) :
    W J (fun m => (q m - 2 * t m)^2) + W J (fun m => q m ^ 2) =
      4 * W J q - 4 * W J t - 2 * (J:ℝ) * ((J:ℝ)-1) +
      2 * W J (fun m => t m ^ 2) + 2 * W J (fun m => (q m - t m - 1)^2) := by
  rw [← w_add, ← w_mul, ← w_mul, ← w_mul, ← w_mul,
    show 2 * (J:ℝ) * ((J:ℝ)-1) = W J (fun _ => 2) by rw [w_const]; ring,
    ← w_sub, ← w_sub, ← w_add, ← w_add]
  apply congrArg (W J)
  funext m
  ring

/-- A lower bound for the signed sum itself. No pointwise determinant
hypothesis is used. The centered even square is retained. -/
theorem triangular_defect (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) (i : ι) (hi : ‖z i‖ = 1)
    (p : ℕ → ℝ) (J : ℕ)
    (hp : ∀ m : ℕ, 0 < m → PairedIndex J m → |p m - U z m| ≤ (1/3:ℝ)^m) :
    3 * (J:ℝ)^2 - 12 * (Fintype.card ι:ℝ) * J + 5 * (J:ℝ)/2 +
      2 * W J (fun m => (p (2*m) - ((z i * z i)^m).re - 1)^2) ≤
        W (2*J) (fun m => p m ^ 2 - p (2*m)) := by
  let t := fun m : ℕ => ((z i * z i)^m).re
  let q := fun m : ℕ => p (2*m)
  have hb := boundary_remainder z hz i hi p (2*J) 2 (by norm_num)
    (fun m hm hM => hp m hm (Or.inl hM))
  have hc := compare_kept z hz i p J
    (fun m hm hM => hp (2*m) (by omega) (Or.inr ⟨m,rfl,hM⟩))
  have he := even_weight (fun m => (p m - 2 * (z i ^ m).re)^2) J
    (fun _ _ _ => sq_nonneg _)
  have he' := even_weight (fun m => p m ^ 2) J (fun _ _ _ => sq_nonneg _)
  have ht : W J t = kernel J (z i * z i) - (J:ℝ) := by unfold W t kernel; ring
  have hu : ‖z i * z i‖ = 1 := by rw [norm_mul, hi, one_mul]
  have hs : (J:ℝ)^2 - 2 * (J:ℝ) ≤ 2 * W J (fun m => t m ^ 2) := by
    have ha : conj (z i * z i) * (z i * z i) = 1 := by
      rw [mul_comm, Complex.mul_conj, ← Complex.sq_norm, hu]
      norm_num
    have hk := kernel_nonneg (z := (z i * z i) * (z i * z i))
      (by rw [norm_mul, hu, one_mul]) J
    rw [← w_mul, show (fun m => 2 * t m ^ 2) = fun m => t m * (2 * t m) by
      funext m; ring]
    unfold t
    rw [pair_kernel, ha, kernel_one]
    linarith only [hk]
  have hd := kernel_double (z := z i * z i) hu.le J
  have hsum := even_square_identity J q t
  rw [w_sub]
  simp only [pow_mul (z i) 2, sq (z i)] at he
  dsimp only [q,t] at hsum ht hs
  push_cast at hb
  linarith only [hb,hc,he,he',ht,hs,hd,hsum]

/-- General horizon-margin tradeoff with no division by a possibly
vanishing triangular mass. -/
theorem defect_of_budget (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) (i : ι) (hi : ‖z i‖ = 1)
    (p : ℕ → ℝ) (J : ℕ)
    (hp : ∀ m : ℕ, 0 < m → PairedIndex J m → |p m - U z m| ≤ (1/3:ℝ)^m)
    {δ : ℝ} (hd : (2*(J:ℝ)) * (2*(J:ℝ)-1) * δ <
      3 * (J:ℝ)^2 - 12 * (Fintype.card ι:ℝ) * J + 5 * (J:ℝ)/2) :
    ∃ m : ℕ, 0 < m ∧ m < 2*J ∧ δ < p m ^ 2 - p (2*m) := by
  by_contra! h
  have hu : W (2*J) (fun m => p m ^ 2 - p (2*m)) ≤ W (2*J) (fun _ => δ) := w_le h
  rw [w_const] at hu
  push_cast at hu
  have hn := w_square_nonneg J (fun m => p (2*m) - ((z i * z i)^m).re - 1)
  linarith only [hu,hn,hd,triangular_defect z hz i hi p J hp]

theorem eight_defect (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) (i : ι) (hi : ‖z i‖ = 1)
    (p : ℕ → ℝ)
    (hp : ∀ m : ℕ, 0 < m → PairedIndex (4 * Fintype.card ι) m → |p m - U z m| ≤ (1/3:ℝ)^m) :
    ∃ m : ℕ, 0 < m ∧ m < 8 * Fintype.card ι ∧
      5 / (32 * (Fintype.card ι:ℝ)) < p m ^ 2 - p (2*m) := by
  rw [show 8 * Fintype.card ι = 2 * (4 * Fintype.card ι) by ring]
  apply defect_of_budget z hz i hi p _ hp
  have hn : (0:ℝ) < Fintype.card ι := by
    exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty ι from ⟨i⟩)
  push_cast
  field_simp
  linarith only [hn]

def ReadIndex (N r : ℕ) : Prop := PairedIndex (5*N) r

theorem ReadIndex.lt {N r : ℕ} (h : ReadIndex N r) : r < 20*N := by
  rcases h with h|⟨m,rfl,h⟩ <;> omega

theorem normalized_remainder_defect
    (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) (i : ι) (hi : ‖z i‖ = 1) (p : ℕ → ℝ)
    (hp : ∀ m : ℕ, 0 < m → ReadIndex (Fintype.card ι) m → |p m - U z m| ≤ (1/3:ℝ)^m) :
    ∃ m : ℕ, 0 < m ∧ m < 10 * Fintype.card ι ∧ 1/8 < p m ^ 2 - p (2*m) := by
  rw [show 10 * Fintype.card ι = 2 * (5 * Fintype.card ι) by ring]
  apply defect_of_budget z hz i hi p _ hp
  have hn : (0:ℝ) < Fintype.card ι := by
    exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty ι from ⟨i⟩)
  push_cast
  linarith only [hn,sq_nonneg (Fintype.card ι:ℝ)]

private theorem normalize_paired (z : ι → ℂ) (i : ι) {s : ℝ} (hs : 0 < s)
    (hi : 3*s ≤ ‖z i‖) (P : ℕ → ℝ) (J : ℕ)
    (hP : ∀ m : ℕ, 0 < m → PairedIndex J m →
      |P m - 2 * (∑ j, (z j ^ m).re)| ≤ s^m) :
    ∃ (R : ℝ) (w : ι → ℂ) (a : ι), ‖z i‖ ≤ R ∧ 0 < R ∧
      (∀ j, ‖w j‖ ≤ 1) ∧ ‖w a‖ = 1 ∧
      ∀ m : ℕ, 0 < m → PairedIndex J m → |P m / R^m - U w m| ≤ (1/3:ℝ)^m := by
  classical
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ (fun j => ‖z j‖)
    (show (Finset.univ : Finset ι).Nonempty from ⟨i,Finset.mem_univ _⟩)
  let R := ‖z a‖
  have hmax : ‖z i‖ ≤ R := ha i (Finset.mem_univ i)
  have hg : 3*s ≤ R := hi.trans hmax
  have hpos : 0 < R := by linarith
  let w := fun j => z j / (R : ℂ)
  have hw (j : ι) : ‖w j‖ ≤ 1 := by
    dsimp only [w]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    exact (div_le_one hpos).mpr (ha j (Finset.mem_univ j))
  have hunit : ‖w a‖ = 1 := by
    dsimp only [w]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    exact div_self hpos.ne'
  let p := fun m : ℕ => P m / R^m
  have hp (m : ℕ) (hm : 0 < m) (hM : PairedIndex J m) :
      |p m - U w m| ≤ (1/3:ℝ)^m := by
    have hs : 2 * (∑ j, (z j ^ m).re) = R^m * U w m := by
      unfold U
      rw [mul_left_comm (R^m) 2]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hid : z j = (R:ℂ) * w j := by
        dsimp only [w]
        field_simp [show (R:ℂ) ≠ 0 by exact_mod_cast hpos.ne']
      conv_lhs => rw [hid, mul_pow, ← Complex.ofReal_pow, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have h := hP m hm hM
    rw [hs] at h
    have hid : p m - U w m = (P m - R^m * U w m) / R^m := by
      unfold p
      field_simp
    rw [hid, abs_div, abs_of_pos (pow_pos hpos m)]
    refine (div_le_div_of_nonneg_right h (pow_pos hpos m).le).trans ?_
    rw [← div_pow]
    exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hpos).mpr (by linarith only [hg])) m
  exact ⟨R,w,a,hmax,hpos,hw,hunit,hp⟩

/-- One signed triangular sum at some radius above the proposed scale.
The radius may be taken to be the largest modulus of the family. -/
theorem radius_defect (z : ι → ℂ) (i : ι) {s : ℝ} (hs : 0 < s)
    (hi : 3*s ≤ ‖z i‖) (P : ℕ → ℝ) (J : ℕ) (hJ : 5 * Fintype.card ι ≤ J)
    (hP : ∀ m : ℕ, 0 < m → PairedIndex J m →
      |P m - 2 * (∑ j, (z j ^ m).re)| ≤ s^m) :
    ∃ R : ℝ, ‖z i‖ ≤ R ∧ (J:ℝ)^2 / 2 <
      W (2*J) (fun m => (P m ^ 2 - P (2*m)) / R^(2*m)) := by
  obtain ⟨R,w,a,hmax,hpos,hw,hunit,hp⟩ := normalize_paired z i hs hi P J hP
  refine ⟨R,hmax,?_⟩
  let p := fun m : ℕ => P m / R^m
  have he : (fun m => (P m ^ 2 - P (2*m)) / R^(2*m)) =
      (fun m => p m ^ 2 - p (2*m)) := by
    funext m
    unfold p
    rw [show R^(2*m) = (R^m)^2 by rw [two_mul m, pow_add, sq], div_pow, sub_div]
  rw [he]
  have hn : (0:ℝ) < Fintype.card ι := by
    exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty ι from ⟨i⟩)
  have hj : 5 * (Fintype.card ι:ℝ) ≤ J := by exact_mod_cast hJ
  have hv := w_square_nonneg J (fun m => p (2*m) - ((w a * w a)^m).re - 1)
  linarith only [triangular_defect w hw a hunit p J hp, hv, hn, hj, sq_nonneg (J:ℝ),
    mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg (α := ℝ) J)]

/-- Errors may grow geometrically. At a maximizing index the margin
is R^(2m)/8 even when each error is as large as (R/3)^r. -/
theorem paired_power_defect (z : ι → ℂ) (i : ι) {s : ℝ} (hs : 0 < s)
    (hi : 3*s ≤ ‖z i‖) (P : ℕ → ℝ)
    (hP : ∀ m : ℕ, 0 < m → ReadIndex (Fintype.card ι) m →
      |P m - 2 * (∑ j, (z j ^ m).re)| ≤ s^m) :
    ∃ m : ℕ, 0 < m ∧ m < 10 * Fintype.card ι ∧ ‖z i‖^(2*m) / 8 < P m ^ 2 - P (2*m) := by
  obtain ⟨R,w,a,hmax,hpos,hw,hunit,hp⟩ := normalize_paired z i hs hi P (5 * Fintype.card ι) hP
  let p := fun m : ℕ => P m / R^m
  obtain ⟨m,hm,hM,hb⟩ := normalized_remainder_defect w hw a hunit p hp
  refine ⟨m,hm,hM,?_⟩
  have he := mul_lt_mul_of_pos_left hb (pow_pos hpos (2*m))
  have hmul : R^(2*m) * (p m ^ 2 - p (2*m)) = P m ^ 2 - P (2*m) := by
    unfold p
    rw [show R^(2*m) = (R^m)^2 by rw [two_mul m, pow_add, sq]]
    field_simp
  rw [hmul] at he
  linarith only [he, pow_le_pow_left₀ (norm_nonneg _) hmax (2*m)]

/-- A family with radius at least three forces a negative two-index determinant.
The additive error is at most one through index 256N. -/
theorem linear_power_defect (z : ι → ℂ) (i : ι) (hi : 3 ≤ ‖z i‖) (P : ℕ → ℝ)
    (hP : ∀ m : ℕ, 0 < m → m ≤ 256 * Fintype.card ι →
      |P m - 2 * (∑ j, (z j ^ m).re)| ≤ 1) :
    ∃ m : ℕ, 0 < m ∧ m < 128 * Fintype.card ι ∧ ‖z i‖^(2*m) / 50 < P m ^ 2 - P (2*m) := by
  obtain ⟨m,hm,hM,hd⟩ := paired_power_defect z i (s := 1) zero_lt_one
    (by simpa using hi) P (fun m hm hM => by
      rw [one_pow]
      exact hP m hm (by have := hM.lt; omega))
  refine ⟨m,hm,by omega,?_⟩
  linarith only [hd,pow_nonneg (norm_nonneg (z i)) (2*m)]

#print axioms even_square_identity
#print axioms triangular_defect
#print axioms eight_defect
#print axioms radius_defect
#print axioms normalized_defect
#print axioms paired_power_defect
#print axioms linear_power_defect

end RiemannResearch.Analysis.LinearPowerDefect
