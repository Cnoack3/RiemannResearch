import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparse widths and a direct short-interval range

Ford, Soundararajan and Zaharescu, arXiv:0805.2745v3, Conjecture 4
supplies the normalization. The finite mesh works for any monotone
summatory function. The unconditional range uses the actual coefficients
in Mathlib's second Chebyshev function. Neither result requires RH.
-/

noncomputable section
namespace FSZShort
open Filter Finset Asymptotics

def err (P : ℝ → ℝ) (x y : ℝ) : ℝ := P (x + y) - P x - y

def width (H h : ℝ) (k : ℕ) : ℝ := min H ((k : ℝ) * h)

/-- A final clipped width keeps every test in range. Monotonicity costs
at most the mesh spacing, independently of the sizes of the jumps. -/
theorem mesh_bound {P : ℝ → ℝ} (hp : Monotone P) {x H h E : ℝ} (hh : 0 < h)
    (test : ∀ k : ℕ, k ≤ ⌊H / h⌋₊ + 1 → |err P x (width H h k)| ≤ E)
    {y : ℝ} (hy : 0 ≤ y) (hH : y ≤ H) : |err P x y| ≤ E + h := by
  let k := ⌊y / h⌋₊
  have hk : k ≤ ⌊H / h⌋₊ := Nat.floor_mono (div_le_div_of_nonneg_right hH hh.le)
  have hl : (k : ℝ) * h ≤ y := (le_div_iff₀ hh).mp (Nat.floor_le (by positivity : 0 ≤ y / h))
  have hr : y ≤ ((k : ℝ) + 1) * h := ((div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (y / h))).le
  have hlo : width H h k = (k : ℝ) * h := min_eq_right (hl.trans hH)
  have hhi : y ≤ width H h (k + 1) :=
    le_min hH (by simpa only [Nat.cast_add, Nat.cast_one] using hr)
  have hu : width H h (k + 1) ≤ ((k : ℝ) + 1) * h := by
    simpa only [width, Nat.cast_add, Nat.cast_one] using
      (min_le_right H (((k + 1 : ℕ) : ℝ) * h))
  have h₁ := (abs_le.mp (test k (by omega))).1
  have h₂ := (abs_le.mp (test (k + 1) (by omega))).2
  rw [hlo] at h₁
  unfold err at h₁ h₂ ⊢
  rw [abs_le]
  constructor
  · linarith [hp (show x + (k : ℝ) * h ≤ x + y by linarith)]
  · linarith [hp (show x + y ≤ x + width H h (k + 1) by linarith)]

def scale (x : ℝ) : ℝ := Real.sqrt x / Real.log (Real.log x)

/-- The uniform error estimate in FSZ Conjecture 4 up to a general width. -/
def Uniform (H : ℝ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, 0 ≤ y → y ≤ H x →
    |err Chebyshev.psi x y| ≤ η * scale x

def ConjectureFour : Prop := ∀ δ : ℝ, 0 < δ → Uniform (fun x => x ^ (1 - δ))

def Mesh (H : ℝ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ x : ℝ in atTop,
    ∀ k : ℕ, k ≤ ⌊H x / (η * scale x)⌋₊ + 1 →
      |err Chebyshev.psi x (width (H x) (η * scale x) k)| ≤ η * scale x

theorem uniform_iff_mesh {H : ℝ → ℝ} (hH : ∀ᶠ x : ℝ in atTop, 0 ≤ H x) :
    Uniform H ↔ Mesh H := by
  have hσ : ∀ᶠ x : ℝ in atTop, 0 < scale x := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually
        (eventually_gt_atTop 0)] with x hx hl
    exact div_pos (Real.sqrt_pos.mpr hx) hl
  constructor
  · intro h η hη
    filter_upwards [hH,hσ,h η hη] with x hp hs hb
    intro k _
    exact hb (width (H x) (η * scale x) k) (le_min hp (by positivity)) (min_le_left _ _)
  · intro h η hη
    filter_upwards [hσ,h (η / 2) (by positivity)] with x hs hb
    intro y hy hy'
    exact (mesh_bound Chebyshev.psi_mono (by positivity : 0 < η / 2 * scale x) hb hy hy').trans_eq
      (by ring)

theorem four_iff_mesh :
    ConjectureFour ↔ ∀ δ : ℝ, 0 < δ → Mesh (fun x => x ^ (1 - δ)) := by
  have hh (δ : ℝ) : Uniform (fun x => x ^ (1 - δ)) ↔ Mesh (fun x => x ^ (1 - δ)) := by
    apply uniform_iff_mesh
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact Real.rpow_nonneg hx _
  exact ⟨fun h δ hd => (hh δ).mp (h δ hd), fun h δ hd => (hh δ).mpr (h δ hd)⟩

/-- Real endpoints with all prime powers included. -/
theorem psi_increment {x y : ℝ} (hy : 0 ≤ y) :
    Chebyshev.psi (x + y) - Chebyshev.psi x =
      ∑ n ∈ Ioc ⌊x⌋₊ ⌊x + y⌋₊, ArithmeticFunction.vonMangoldt n := by
  have h := Nat.floor_mono (show x ≤ x + y by linarith)
  have he : Icc 0 ⌊x + y⌋₊ = Icc 0 ⌊x⌋₊ ∪ Ioc ⌊x⌋₊ ⌊x + y⌋₊ := by
    ext n
    simp only [mem_Icc, mem_union, mem_Ioc]
    omega
  have hd : Disjoint (Icc 0 ⌊x⌋₊) (Ioc ⌊x⌋₊ ⌊x + y⌋₊) := by
    rw [disjoint_left]
    exact fun _ ha hb => not_lt_of_ge (mem_Icc.mp ha).2 (mem_Ioc.mp hb).1
  rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.psi_eq_sum_Icc, he, sum_union hd]
  ring

theorem psi_error_bound {x y : ℝ} (hx : 2 ≤ x) (hl : 1 ≤ Real.log x)
    (hy : 0 ≤ y) (hy' : y ≤ x) :
    |err Chebyshev.psi x y| ≤ 2 * (y + 1) * Real.log x := by
  have hx' : 0 < x := by linarith
  have hle : x ≤ x + y := by linarith
  have hlog : Real.log (x + y) ≤ 2 * Real.log x := by
    have h := Real.log_le_log (by positivity : 0 < x + y)
      (show x + y ≤ x ^ 2 by nlinarith)
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hcount : ((Ioc ⌊x⌋₊ ⌊x + y⌋₊).card : ℝ) ≤ y + 1 := by
    rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono hle)]
    linarith [Nat.floor_le (by positivity : 0 ≤ x + y), Nat.lt_floor_add_one x]
  have hsum : Chebyshev.psi (x + y) - Chebyshev.psi x ≤ (y + 1) * (2 * Real.log x) := by
    rw [psi_increment hy]
    calc
      _ ≤ ∑ _n ∈ Ioc ⌊x⌋₊ ⌊x + y⌋₊, 2 * Real.log x := by
        refine sum_le_sum fun n hn => ArithmeticFunction.vonMangoldt_le_log.trans ?_
        have hn' := mem_Ioc.mp hn
        have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        have hnle : (n : ℝ) ≤ (⌊x + y⌋₊:ℝ) := by exact_mod_cast hn'.2
        exact (Real.log_le_log hn0 (hnle.trans
          (Nat.floor_le (by positivity : 0 ≤ x + y)))).trans hlog
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcount (by linarith)
  unfold err
  rw [abs_le]
  constructor
  · linarith [Chebyshev.psi_mono hle,
      mul_le_mul_of_nonneg_left hl (show 0 ≤ y + 1 by linarith)]
  · linarith

/-- Unconditional C4 on all widths o(√x / (log x log log x)).
The extra 1 from real endpoints is retained in the finite estimate. -/
theorem uniform_short {H : ℝ → ℝ}
    (hH : H =o[atTop] (fun x => Real.sqrt x / (Real.log x * Real.log (Real.log x)))) :
    Uniform H := by
  have hs : (fun x : ℝ => (Real.log x) ^ 2) =o[atTop] (fun x => Real.sqrt x) := by
    simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using
      isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1 / 2)
  intro η hη
  filter_upwards [eventually_ge_atTop (2 : ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1,
    hH.bound (by positivity : 0 < η / 4),hH.bound (by norm_num : (0 : ℝ) < 1),
    hs.bound (by positivity : 0 < η / 4)] with x hx hl hll hu hv ha
  change 1 ≤ Real.log (Real.log x) at hll
  have hx' : 1 ≤ x := by linarith
  have hl' : 0 < Real.log x := by linarith
  have hll' : 0 < Real.log (Real.log x) := by linarith
  let D := Real.log x * Real.log (Real.log x)
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le hl hll
  have hd : 0 < D := by linarith
  have hp : 0 ≤ Real.sqrt x / D := by positivity
  change ‖H x‖ ≤ η / 4 * ‖Real.sqrt x / D‖ at hu
  change ‖H x‖ ≤ 1 * ‖Real.sqrt x / D‖ at hv
  rw [Real.norm_of_nonneg hp, Real.norm_eq_abs] at hu hv
  change ‖(Real.log x) ^ 2‖ ≤ η / 4 * ‖Real.sqrt x‖ at ha
  rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (Real.sqrt_nonneg _)] at ha
  have hsmall : D ≤ η / 4 * Real.sqrt x := by
    unfold D
    apply le_trans _ ha
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos hl']) hl'.le
  intro y hy hY
  have hy₀ := hY.trans (le_abs_self (H x))
  have hyx : y ≤ x := by
    have hr : Real.sqrt x ≤ x := by nlinarith [Real.sq_sqrt (zero_le_one.trans hx')]
    exact hy₀.trans (hv.trans (by rw [one_mul]; exact
      (div_le_self (Real.sqrt_nonneg _) hD).trans hr))
  refine (psi_error_bound hx hl hy hyx).trans ?_
  rw [← mul_div_assoc, le_div_iff₀ hd] at hu
  unfold scale
  rw [← mul_div_assoc, le_div_iff₀ hll']
  have ht := mul_le_mul_of_nonneg_right hy₀ hd.le
  unfold D at ht hu hsmall
  linarith only [ht,hu,hsmall]

end FSZShort

end

section
namespace FSZShort

/-- A finite test also in the basepoint. Over a block [A,A+R] test pairs of
grid nodes only. The tested lengths extend at most two steps beyond H.
No mesh interval needs a bound on the number of atoms it contains. -/
theorem block_mesh {P : ℝ → ℝ} (hp : Monotone P) {A R H h E : ℝ} (hh : 0 < h)
    (hE : 0 ≤ E)
    (test : ∀ i j : ℕ, i ≤ j → j ≤ ⌊(R + H) / h⌋₊ + 1 →
      (j : ℝ) * h - i * h ≤ H + 2 * h →
      |P (A + j * h) - P (A + i * h) - ((j : ℝ) * h - i * h)| ≤ E)
    {x y : ℝ} (hx : A ≤ x) (hx' : x ≤ A + R) (hy : 0 ≤ y) (hy' : y ≤ H) :
    |err P x y| ≤ E + 2 * h := by
  let i := ⌊(x - A) / h⌋₊
  let j := ⌊(x + y - A) / h⌋₊
  have bracket (z : ℝ) (hz : A ≤ z) :
      A + (⌊(z - A) / h⌋₊:ℝ) * h ≤ z ∧ z ≤ A + ((⌊(z - A) / h⌋₊:ℝ) + 1) * h := by
    have h₀ := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hz) hh.le))
    have h₁ := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one ((z - A) / h))
    constructor <;> linarith
  have hi : A + (i : ℝ) * h ≤ x ∧ x ≤ A + ((i : ℝ) + 1) * h := bracket x hx
  have hj : A + (j : ℝ) * h ≤ x + y ∧ x + y ≤ A + ((j : ℝ) + 1) * h := bracket (x + y) (by linarith)
  have hle : i ≤ j := Nat.floor_mono
    (div_le_div_of_nonneg_right (by linarith : x - A ≤ x + y - A) hh.le)
  have hmax : j ≤ ⌊(R + H) / h⌋₊ := Nat.floor_mono
    (div_le_div_of_nonneg_right (by linarith : x + y - A ≤ R + H) hh.le)
  unfold err
  rw [abs_le]
  constructor
  · by_cases hlt : i < j
    · have hb := (abs_le.mp (test (i + 1) j hlt (by omega)
        (by push_cast; linarith [hi.2,hj.1]))).1
      push_cast at hb
      linarith [hp hi.2,hp hj.1,hi.1,hj.2]
    have he : i = j := by omega
    rw [he] at hi
    linarith [hi.1,hj.2,hp (show x ≤ x + y by linarith)]
  · have hb := (abs_le.mp (test i (j + 1) (by omega) (by omega)
      (by push_cast; linarith [hi.2,hj.1]))).2
    push_cast at hb
    linarith [hp hi.1,hp hj.2,hi.2,hj.1]

end FSZShort

end
