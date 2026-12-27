import RiemannResearch.Analysis.MellinInverseSquare
import RiemannResearch.Analysis.MellinWindowMajority
import RiemannResearch.Analysis.MellinWindowRecovery
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A two-sided cubic mask for the full Mellin window

Source: the user's request for a second, upper mask bound in TP-01.
The response and inverse-square criterion come from MellinInverseSquare.
The row normalizer evaluates the kernel at p + 2 whether or not p + 2 is prime.
All finite estimates below are unconditional. No cofinal crossing is assumed
in the estimates or established by the final equivalence.
-/

noncomputable section
open Filter
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.TwinMellinWindow.ResidueMask

abbrev window (X : ℝ) := fullWindow X (X / 8)

def weight (X : ℝ) (m p q : ℕ) : ℝ :=
  if q % m = (p + 2) % m then 1 / max (1/2) (pairValue X p (p + 2)) else 0

def z (X : ℝ) (m p q : ℕ) := weight X m p q * pairValue X p q

def delta (m : ℕ) : ℝ := 2 / (m : ℝ)^4

def cubic (a y : ℝ) := y * (4*y-3*a)^2

def height (m : ℕ) := (4 - 3 * delta m)^2

def score (X : ℝ) (m : ℕ) :=
  ∑ p ∈ window X, ∑ q ∈ window X, cubic (delta m) (z X m p q)

def count (X : ℝ) :=
  ∑ p ∈ window X, ∑ q ∈ window X, if q = p + 2 then (1:ℝ) else 0

def budget (X : ℝ) (m : ℕ) := ((window X).card:ℝ)^2 * delta m ^ 3

/-- Only three orders of the box integral occur. -/
def moment (X : ℝ) (m k : ℕ) :=
  ∑ p ∈ window X, ∑ q ∈ window X, weight X m p q ^ k *
    boxCos (4*k) 0 (Real.pi / 2 * (X * (Real.log q - Real.log p) - 2))

theorem moment_eq (X : ℝ) (m k : ℕ) :
    moment X m k = ∑ p ∈ window X, ∑ q ∈ window X, z X m p q ^ k := by
  simp only [moment, z, boxCos_eval, Real.cos_zero, one_mul, pow_mul, pairValue,
    response, mul_pow]

theorem three_moments (X : ℝ) (m : ℕ) :
    score X m = 16 * moment X m 3 - 24 * delta m * moment X m 2 +
      9 * delta m ^ 2 * moment X m 1 := by
  simp only [moment_eq, score, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  unfold cubic
  ring

theorem residue_separation {a b m : ℕ} (h : a % m = b % m) (hne : a ≠ b) :
    a + m ≤ b ∨ b + m ≤ a := by
  have hu := Nat.mod_add_div a m
  have hv := Nat.mod_add_div b m
  rcases lt_trichotomy (a/m) (b/m) with ht|ht|ht
  · have hh := Nat.mul_le_mul_left m (Nat.succ_le_of_lt ht)
    rw [Nat.mul_succ] at hh
    omega
  · rw [ht] at hu
    omega
  · have hh := Nat.mul_le_mul_left m (Nat.succ_le_of_lt ht)
    rw [Nat.mul_succ] at hh
    omega

theorem tail {m : ℕ} (hm : 6 ≤ m) {u : ℝ} (hu : 2/3 * (m:ℝ) ≤ |u-2|) :
    response u ≤ (1 / (m:ℝ))^4 := by
  let v := Real.pi / 2 * (u-2)
  have hm' : (6:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  have hv : (m:ℝ) ≤ |v| := by
    unfold v
    rw [abs_mul, abs_of_pos (half_pos Real.pi_pos)]
    linarith only [mul_le_mul_of_nonneg_left hu (half_pos Real.pi_pos).le,
      mul_le_mul_of_nonneg_right Real.pi_gt_three.le hm0.le]
  have hv' := hm0.trans_le hv
  have hs : |Real.sinc v| ≤ 1 / (m:ℝ) := by
    rw [Real.sinc_of_ne_zero (abs_pos.mp hv'), abs_div, div_le_div_iff₀ hv' hm0]
    linarith only [mul_le_mul_of_nonneg_right (Real.abs_sin_le_one v) hm0.le,hv]
  have he := pow_le_pow_left₀ (abs_nonneg _) hs 4
  rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ Real.sinc v ^ 4)] at he
  exact he

theorem true_value {X : ℝ} (hx : 0 < X) {p : ℕ} (hp : p ∈ window X)
    (hq : p + 2 ∈ window X) (m : ℕ) : z X m p (p + 2) = 1 := by
  have hw : PrimeWindow X (1 / 8) (window X) := by
    intro n hn
    rw [show X * (1 + 1/8) = X + X / 8 by ring]
    exact (mem_fullWindow (by positivity)).mp hn
  have hb : 1/2 ≤ pairValue X p (p + 2) := by linarith only [twin_loss hw hx hp hq]
  rw [z, weight, if_pos rfl, max_eq_right hb, one_div, inv_mul_cancel₀ (by linarith)]

theorem false_value {X : ℝ} (hx : 0 < X) {m : ℕ} (hm : 6 ≤ m)
    {p q : ℕ} (hp : p ∈ window X) (hq : q ∈ window X) (hn : q ≠ p + 2) :
    0 ≤ z X m p q ∧ z X m p q ≤ delta m := by
  unfold z weight
  split
  · rename_i hr
    obtain ⟨_,hp₁,hp₂⟩ := (mem_fullWindow (by positivity : 0 ≤ X + X / 8)).mp hp
    obtain ⟨_,hq₁,hq₂⟩ := (mem_fullWindow (by positivity : 0 ≤ X + X / 8)).mp hq
    have hm' : (6:ℝ) ≤ m := by exact_mod_cast hm
    have hv : pairValue X p q ≤ (1 / (m:ℝ))^4 := by
      apply tail hm
      rcases residue_separation hr hn with h|h
      · have ha : (q : ℝ) + m ≤ p + 2 := by exact_mod_cast h
        have hg := relative_coordinates hx hq₁ (by linarith : (q : ℝ) ≤ p) hp₂
        exact le_trans (by linarith) (neg_le_abs _)
      · have ha : (p:ℝ) + 2 + m ≤ q := by exact_mod_cast h
        have hg := relative_coordinates hx hp₁ (by linarith : (p:ℝ) ≤ q) hq₂
        exact le_trans (by linarith) (le_abs_self _)
    have hw : 1 / max (1/2) (pairValue X p (p + 2)) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [le_max_left (1/2:ℝ) (pairValue X p (p + 2))]
    have h0 : 0 ≤ pairValue X p q := response_nonneg _
    refine ⟨mul_nonneg (by positivity) h0, (mul_le_mul hw hv h0 (by norm_num)).trans ?_⟩
    simp only [delta, div_pow, one_pow, ← mul_div_assoc, mul_one, le_refl]
  · rw [zero_mul]
    exact ⟨le_rfl, by unfold delta; positivity⟩

theorem cubic_gap (a y : ℝ) :
    a^3 - cubic a y = (a-y) * (4*y-a)^2 := by unfold cubic; ring

/-- Optimal uniform leakage among cubics nonnegative on the whole false interval.
The four interpolation nodes alternate between the two extremal values for cubic.
This assertion is about scalar polynomials. -/
theorem cubic_optimal {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1) (b c d e : ℝ)
    (f : ℝ → ℝ) (hf : ∀ t, f t = b*t^3 + c*t^2 + d*t + e)
    (hn : ∀ t, 0 ≤ t → t ≤ a → 0 ≤ f t) :
    a^3 * f 1 ≤ (4-3*a)^2 * max (f (a/4)) (f a) := by
  let w := (16/3:ℝ) * (1-a/4) * (1-3*a/4)
  let v := (32/3:ℝ) * (1-3*a/4) * (1-a)
  let u := (32/3:ℝ) * (1-a/4) * (1-a)
  have hw : 0 ≤ w := by
    unfold w
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  have hv : 0 ≤ v := by
    unfold v
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  have hu' : 0 ≤ u := by
    unfold u
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  have hi : a^3 * f 1 =
      v * f (a/4) + w * f a - w*(1-a) * f 0 - u * f (3*a/4) := by
    simp only [hf, w, u, v]
    ring
  have he : (4-3*a)^2 = v + w := by unfold v w; ring
  rw [hi, he, add_mul]
  have h₀ := mul_nonneg (mul_nonneg hw (sub_nonneg.mpr hu)) (hn 0 le_rfl ha)
  have h₃ := mul_nonneg hu' (hn (3*a/4) (by linarith) (by linarith))
  linarith only [h₀,h₃,mul_le_mul_of_nonneg_left (le_max_left (f (a/4)) (f a)) hv,
    mul_le_mul_of_nonneg_left (le_max_right (f (a/4)) (f a)) hw]
theorem height_bounds {m : ℕ} (hm : 6 ≤ m) :
    9 ≤ height m ∧ delta m ^ 3 < height m := by
  have hm' : (6:ℝ) ≤ m := by exact_mod_cast hm
  have ha : delta m ≤ 1/3 := by
    unfold delta
    rw [div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (by norm_num) hm' 4]
  have h : 9 ≤ height m := by
    unfold height
    nlinarith only [ha, sq_nonneg (1-3*delta m)]
  exact ⟨h, by linarith only [h, pow_le_pow_left₀ (by unfold delta; positivity) ha 3]⟩

/-- The upper and lower majorizations retain the exact contribution of each hit. -/
theorem sandwich {X : ℝ} (hx : 0 < X) {m : ℕ} (hm : 6 ≤ m) :
    height m * count X ≤ score X m ∧
    score X m ≤ (height m - delta m ^ 3) * count X + budget X m := by
  have h (p : ℕ) (hp : p ∈ window X) (q : ℕ) (hq : q ∈ window X) :
      height m * (if q = p + 2 then (1:ℝ) else 0) ≤ cubic (delta m) (z X m p q) ∧
      cubic (delta m) (z X m p q) ≤
        (height m - delta m ^ 3) * (if q = p + 2 then (1:ℝ) else 0) + delta m ^ 3 := by
    by_cases hn : q = p + 2
    · subst q
      rw [true_value hx hp hq, if_pos rfl, cubic, height]
      constructor <;> linarith
    · rw [if_neg hn, mul_zero, mul_zero, zero_add]
      have hz := false_value hx hm hp hq hn
      refine ⟨mul_nonneg hz.1 (sq_nonneg _), sub_nonneg.mp ?_⟩
      rw [cubic_gap]
      exact mul_nonneg (sub_nonneg.mpr hz.2) (sq_nonneg _)
  have hb : budget X m = ∑ _p ∈ window X, ∑ _q ∈ window X, delta m ^ 3 := by
    simp only [budget, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hb]
  simp only [score, count, Finset.mul_sum, ← Finset.sum_add_distrib]
  constructor
  · exact Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => (h p hp q hq).1
  · exact Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => (h p hp q hq).2

def lower (X : ℝ) (m : ℕ) := (score X m - budget X m) / (height m - delta m ^ 3)
def upper (X : ℝ) (m : ℕ) := score X m / height m

theorem endpoints {X : ℝ} (hx : 0 < X) {m : ℕ} (hm : 6 ≤ m) :
    lower X m ≤ count X ∧ count X ≤ upper X m := by
  obtain ⟨hh,ha⟩ := height_bounds hm
  obtain ⟨h₁,h₂⟩ := sandwich hx hm
  rw [lower, upper, div_le_iff₀ (by linarith), le_div_iff₀ (by linarith)]
  constructor <;> linarith

theorem budget_bound {X : ℝ} (hx : 2 < X) {m : ℕ} (hm : 6 ≤ m)
    (hs : 4 * X ≤ (m : ℝ) ^ 3) :
    budget X m ≤ 1 / (8 * X^2) := by
  have hx' : 0 < X := by linarith
  have hc : ((window X).card:ℝ) ≤ 2 * X :=
    (fullWindow_card (by linarith : 0 ≤ X) (by positivity)).trans (by linarith)
  have hm' : (6:ℝ) ≤ m := by exact_mod_cast hm
  have hb := pow_le_pow_left₀ (by positivity) hs 4
  unfold budget delta
  rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have ha := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc 2)
    (show 0 ≤ (X:ℝ)^2 by positivity)
  linarith only [ha,hb]

/-- A uniform radius about the shifted upper endpoint. -/
theorem midpoint {X : ℝ} (hx : 2 < X) {m : ℕ} (hm : 6 ≤ m)
    (hs : 4 * X ≤ (m : ℝ) ^ 3) :
    |count X - (upper X m - budget X m / (2 * height m))| ≤
      budget X m / (2 * height m) ∧
    budget X m / (2 * height m) ≤ 1 / (144 * X^2) := by
  have hx' : 0 < X := by linarith
  obtain ⟨hh,_⟩ := height_bounds hm
  have hp : 0 < height m := by linarith
  obtain ⟨h₁,h₂⟩ := sandwich hx' hm
  have hn : 0 ≤ count X := by
    refine Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => ?_
    split <;> norm_num
  have hz : 0 ≤ delta m ^ 3 * count X := mul_nonneg (by unfold delta; positivity) hn
  constructor
  · rw [abs_le, upper]
    constructor <;> field_simp <;> linarith
  · have hb := budget_bound hx hm hs
    rw [le_div_iff₀ (by positivity)] at hb
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hb,hh]

theorem count_cases {X : ℝ} :
    ((∃ p ∈ window X, p + 2 ∈ window X) → 1 ≤ count X) ∧
    ((¬ ∃ p ∈ window X, p + 2 ∈ window X) → count X = 0) := by
  constructor
  · rintro ⟨p,hp,hq⟩
    unfold count
    refine le_trans ?_ (Finset.single_le_sum (f := fun i =>
      ∑ j ∈ window X, if j = i+2 then (1:ℝ) else 0) ?_ hp)
    · simpa using Finset.single_le_sum
        (f := fun j => if j = p + 2 then (1:ℝ) else 0)
        (fun j _ => by split <;> norm_num) hq
    · intro i _
      exact Finset.sum_nonneg fun j _ => by split <;> norm_num
  · intro hn
    refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => ?_
    exact if_neg (by rintro rfl; exact hn ⟨p,hp,hq⟩)

/-- Midpoint of the tighter interval, with the known zero floor. -/
theorem tight_midpoint {X : ℝ} (hx : 2 < X) {m : ℕ} (hm : 6 ≤ m)
    (hs : 4 * X ≤ (m : ℝ) ^ 3) :
    let L := max 0 (lower X m)
    let U := upper X m
    |count X - (L+U)/2| ≤ (U-L)/2 ∧ (U-L)/2 ≤ 1 / (144 * X^2) := by
  dsimp only
  have hn : 0 ≤ count X := by
    refine Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => ?_
    split <;> norm_num
  obtain ⟨ha,hb⟩ := endpoints (by linarith : 0 < X) hm
  have hL := max_le hn ha
  have h₀ := le_max_left (0:ℝ) (lower X m)
  have h₁ := le_max_right (0:ℝ) (lower X m)
  obtain ⟨hh,hd⟩ := height_bounds hm
  constructor
  · rw [abs_le]
    constructor <;> linarith
  · refine le_trans ?_ (midpoint hx hm hs).2
    have h₃ : score X m - budget X m ≤ max 0 (lower X m) * (height m - delta m ^ 3) :=
      (div_le_iff₀ (by linarith : 0 < height m - delta m ^ 3)).mp h₁
    have he := mul_nonneg (show 0 ≤ delta m ^ 3 by unfold delta; positivity) h₀
    have hp : 0 < height m := by linarith
    rw [upper]
    field_simp
    linarith only [he,h₃]

/-- The threshold is small even in comparison to one hit. -/
theorem crossing {X : ℝ} (hx : 2 < X) {m : ℕ} (hm : 6 ≤ m)
    (hs : 4 * X ≤ (m : ℝ) ^ 3) :
    budget X m < score X m ↔ ∃ p ∈ window X, p + 2 ∈ window X := by
  have hx' : 0 < X := by linarith
  obtain ⟨h₁,h₂⟩ := sandwich hx' hm
  constructor
  · intro h
    by_contra hn
    rw [count_cases.2 hn, mul_zero, zero_add] at h₂
    exact (not_lt_of_ge h₂) h
  · intro h
    have hb := budget_bound hx hm hs
    have hsmall : 1 / (8 * X^2) < (9:ℝ) := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have hh := (height_bounds hm).1
    have ht : 9 ≤ height m * count X := by
      simpa using mul_le_mul hh (count_cases.1 h) (by norm_num) (by linarith : 0 ≤ height m)
    exact (hb.trans_lt hsmall).trans_le (ht.trans h₁)

/-- A concrete sublinear modulus for the finite-window test. -/
def modulus (X : ℝ) : ℕ := max 6 ⌈(4*X) ^ ((1:ℝ)/3)⌉₊

theorem modulus_size {X : ℝ} (hx : 0 < X) : 4 * X ≤ (modulus X:ℝ)^3 := by
  have h : (4*X) ^ ((1:ℝ)/3) ≤ (modulus X:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hb := pow_le_pow_left₀ (by positivity) h 3
  rw [← Real.rpow_mul_natCast (by positivity), show (1:ℝ) / 3 * (↑(3:ℕ):ℝ) = 1 by norm_num,
    Real.rpow_one] at hb
  exact hb

theorem tp01_window {X : ℝ} (hx : 2 < X) (hl : 1000000 ≤ Real.log X)
    {d : ℕ} (ho : Odd d) (hd : 42 / 25 * Real.log X ≤ d) :
    1 / X^2 ≤ majorityEnergy (window X) X d ↔
      budget X (modulus X) < score X (modulus X) :=
  (inverse_square_detection hx hl ho hd).trans
    (crossing hx (le_max_left _ _) (modulus_size (by linarith))).symm

def cofinal : Prop := ∀ A : ℝ, ∃ X : ℝ, A < X ∧ budget X (modulus X) < score X (modulus X)

theorem tp01_iff (D : ℝ → ℕ) (ho : ∀ᶠ x in atTop, Odd (D x))
    (hs : Tendsto (fun x => (D x : ℝ) / Real.log x) atTop (𝓝 (1687 / 1000 : ℝ))) :
    (∀ A : ℝ, ∃ X : ℝ, A < X ∧ 1 / X^2 ≤ majorityEnergy (window X) X (D X)) ↔
      cofinal := by
  obtain ⟨U,hU⟩ := eventually_atTop.1 (eventually_inverse_square D ho hs)
  have h (X : ℝ) (hu : max U 2 < X) :
      1 / X^2 ≤ majorityEnergy (window X) X (D X) ↔
        budget X (modulus X) < score X (modulus X) := by
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hu
    exact (hU X h₁.le).trans
      (crossing h₂ (le_max_left _ _) (modulus_size (by linarith))).symm
  constructor
  · intro g A
    obtain ⟨X,hX,hg⟩ := g (max A (max U 2))
    obtain ⟨ha,hu⟩ := max_lt_iff.mp hX
    exact ⟨X,ha,(h X hu).mp hg⟩
  · intro g A
    obtain ⟨X,hX,hg⟩ := g (max A (max U 2))
    obtain ⟨ha,hu⟩ := max_lt_iff.mp hX
    exact ⟨X,ha,(h X hu).mpr hg⟩

theorem tp06_iff :
    (∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ (p + 2).Prime) ↔ cofinal := by
  constructor
  · intro h A
    obtain ⟨B,hB⟩ := exists_nat_gt (max A (max 2 16))
    obtain ⟨p,hp,hp',hq⟩ := h B
    have h₀ := hB.trans (show (B:ℝ) < p by exact_mod_cast hp)
    obtain ⟨ha,h₁⟩ := max_lt_iff.mp h₀
    obtain ⟨hu,hv⟩ := max_lt_iff.mp h₁
    refine ⟨p,ha,(crossing hu (le_max_left _ _) (modulus_size (by linarith))).mpr ⟨p,?_,?_⟩⟩
    · exact (mem_fullWindow (by positivity)).mpr ⟨hp',le_rfl,by linarith⟩
    · exact (mem_fullWindow (by positivity)).mpr ⟨hq,by push_cast; linarith,by push_cast; linarith⟩
  · intro h B
    obtain ⟨X,hX,he⟩ := h (max B 2)
    obtain ⟨hb,hu⟩ := max_lt_iff.mp hX
    obtain ⟨p,hp,hq⟩ := (crossing hu (le_max_left _ _) (modulus_size (by linarith))).mp he
    have hx : 0 < X := lt_of_le_of_lt (Nat.cast_nonneg B) hb
    have hw := (mem_fullWindow (by positivity : 0 ≤ X + X / 8) (p := p)).mp hp
    exact ⟨p,by exact_mod_cast hb.trans_le hw.2.1,hw.1,
      ((mem_fullWindow (by positivity : 0 ≤ X + X / 8)).mp hq).1⟩

/-- For the original log-weighted energy keep the whole residue class,
without row rescaling or a change of degree. -/
def masked (X : ℝ) (m d : ℕ) :=
  ∑ p ∈ window X, ∑ q ∈ window X, if q % m = (p + 2) % m then
    Real.log p * Real.log q * majority d (pairValue X p q) else 0

def outside (X : ℝ) (m d : ℕ) :=
  ∑ p ∈ window X, ∑ q ∈ window X, if q % m = (p + 2) % m then 0 else
    Real.log p * Real.log q * majority d (pairValue X p q)

theorem split_energy (X : ℝ) (m d : ℕ) :
    majorityEnergy (window X) X d = masked X m d + outside X m d := by
  simp only [majorityEnergy, masked, outside, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  split <;> simp

/-- Apply the two envelopes of inverse_square_leakage only to discarded terms. -/
theorem outside_le {X : ℝ} (hx : 2 < X)
    (m d : ℕ) :
    outside X m d ≤
      2 * X * (2 * Real.log X)^2 * (1 / 6 : ℝ)^d +
      (2 * X)^2 * (2 * Real.log X)^2 * (1 / 12 : ℝ)^d := by
  let P := fullWindow X (X / 8)
  let L := 2 * Real.log X
  have hx' : 0 < X := by linarith
  have hc : (P.card : ℝ) ≤ 2 * X :=
    (fullWindow_card hx'.le (by positivity)).trans (by linarith)
  have hl (p : ℕ) (hp : p ∈ P) : 0 ≤ Real.log p ∧ Real.log p ≤ L := by
    obtain ⟨_,ha,hb⟩ := (mem_fullWindow (by positivity : 0 ≤ X + X / 8)).mp hp
    have hp' : (p:ℝ) ≤ X^2 := by nlinarith
    refine ⟨Real.log_nonneg (by linarith), ?_⟩
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (hx'.trans_le ha) hp'
  have hrow (p : ℕ) (hp : p ∈ P) :
      (∑ q ∈ P, if q % m = (p + 2) % m then 0 else
        Real.log p * Real.log q * majority d (pairValue X p q)) ≤
      L^2 * ((1 / 6 : ℝ)^d + 2 * X * (1 / 12 : ℝ)^d) := by
    calc
      _ ≤ ∑ q ∈ P, L^2 * ((if q = p + 4 then (1 / 6 : ℝ)^d else 0) +
          (1 / 12 : ℝ)^d) := by
        refine Finset.sum_le_sum fun q hq => ?_
        by_cases hr : q % m = (p + 2) % m
        · rw [if_pos hr]
          split <;> positivity
        rw [if_neg hr]
        have hs := nontwin_envelope hx hp hq (by rintro rfl; exact hr rfl) d
        refine (mul_le_mul_of_nonneg_left hs (mul_nonneg (hl p hp).1 (hl q hq).1)).trans ?_
        apply mul_le_mul_of_nonneg_right
        · rw [sq]
          exact mul_le_mul (hl p hp).2 (hl q hq).2 (hl q hq).1 ((hl p hp).1.trans (hl p hp).2)
        · split <;> positivity
      _ ≤ _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        apply add_le_add _ (mul_le_mul_of_nonneg_right hc (by positivity))
        split <;> first | exact le_rfl | positivity
  have hb := Finset.sum_le_sum hrow
  rw [Finset.sum_const, nsmul_eq_mul] at hb
  refine hb.trans ((mul_le_mul_of_nonneg_right hc (by positivity :
    0 ≤ L^2 * ((1 / 6 : ℝ)^d + 2 * X * (1 / 12 : ℝ)^d))).trans ?_)
  unfold L
  exact le_of_eq (by ring)

theorem energy_bounds {X : ℝ} (hx : 2 < X) (hl : 1000000 ≤ Real.log X)
    {d : ℕ} (hd : 42 / 25 * Real.log X ≤ d) (m : ℕ) :
    masked X m d ≤ majorityEnergy (window X) X d ∧
    majorityEnergy (window X) X d < masked X m d + 1 / X^2 := by
  have hx' : 0 < X := by linarith
  have hn (n : ℕ) (h : n ∈ window X) : 0 ≤ Real.log n :=
    Real.log_nonneg (le_trans (by linarith : 1 ≤ X)
      ((mem_fullWindow (by positivity : 0 ≤ X + X / 8)).mp h).2.1)
  rw [split_energy X m d]
  refine ⟨le_add_of_nonneg_right ?_, add_lt_add_right
    ((outside_le hx m d).trans_lt (inverse_square_budget hx hl hd)) _⟩
  refine Finset.sum_nonneg fun p hp => Finset.sum_nonneg fun q hq => ?_
  split
  · exact le_rfl
  · exact mul_nonneg (mul_nonneg (hn p hp) (hn q hq))
      (majority_tilt (response_nonneg _) (response_le_one _) d).1

theorem energy_midpoint {X : ℝ} (hx : 2 < X) (hl : 1000000 ≤ Real.log X)
    {d : ℕ} (hd : 42 / 25 * Real.log X ≤ d) (m : ℕ) :
    |majorityEnergy (window X) X d - (masked X m d + 1 / X^2 / 2)| ≤ 1 / X^2 / 2 := by
  obtain ⟨ha,hb⟩ := energy_bounds hx hl hd m
  rw [abs_le]
  constructor <;> linarith

/-! ## The companion mask in Mixed papers 27, 33 and 3330

Use a parameter R for the required ratio, in particular R = U^(1/24).
Dropping the lower cutoff on the smaller prime enlarges the support.
The exclusion therefore applies to the original separated products too.
-/

/-- On the central divisor band even the enlarged companion support is empty. -/
theorem band_exclusion {X U R : ℝ} {n q : ℕ} (hx : X < n) (hu : (n : ℝ) ≤ U)
    (hq : q.Prime) (hqx : (q : ℝ) < X) (hd : q ∣ n)
    (hl : U ≤ R * (q : ℝ) ^ 2) (hh : (q : ℝ) ^ 2 ≤ X * R) :
    ¬ (n.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ n = a*b ∧ R * a < (b:ℝ)) := by
  rintro (hn|⟨a,b,ha,hb,rfl,hsep⟩)
  · have he := (Nat.prime_dvd_prime_iff_eq hq hn).mp hd
    subst q
    linarith
  · push_cast at hx hu
    have ha' : (0:ℝ) < a := by exact_mod_cast ha.pos
    have hb' : (0:ℝ) < b := by exact_mod_cast hb.pos
    rcases hq.dvd_mul.mp hd with h|h
    · have he := (Nat.prime_dvd_prime_iff_eq hq ha).mp h
      subst q
      linarith only [hl,hu,mul_lt_mul_of_pos_right hsep ha']
    · have he := (Nat.prime_dvd_prime_iff_eq hq hb).mp h
      subst q
      have hx' : 0 < X := by linarith [Nat.cast_nonneg (α := ℝ) b]
      have hr : 0 < R := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hh) hx'.le
      linarith only [hh,mul_lt_mul_of_pos_right hx hr,mul_lt_mul_of_pos_right hsep hb']

/-- Exact signed mass accounting. A and B denote the total prime and separated
product companions among rough starts. T and S restrict the starts to primes. -/
theorem signed_middle (T S A B a : ℝ) (ht : 0 ≤ T) (hs : 0 ≤ S) :
    let M := T + S
    let bias := a * (A-B)
    let D := (1-a)*T - (1-a)*S - a*(A-T) + a*(B-S)
    (-M-bias ≤ D ∧ D ≤ M-bias) ∧
    |D - (-bias)| = M - 2 * min T S ∧
    (D > -M-bias ↔ T > 0) := by
  dsimp only
  have he : (1-a)*T - (1-a)*S - a*(A-T) + a*(B-S) - -(a*(A-B)) = T-S := by ring
  refine ⟨⟨by linarith, by linarith⟩, ?_, by constructor <;> intro h <;> linarith⟩
  rw [he]
  rcases le_total T S with h|h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

/-- info: 'RiemannResearch.Analysis.TwinMellinWindow.ResidueMask.cubic_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cubic_optimal

/-- info: 'RiemannResearch.Analysis.TwinMellinWindow.ResidueMask.three_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms three_moments

/-- info: 'RiemannResearch.Analysis.TwinMellinWindow.ResidueMask.endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms endpoints

/-- info: 'RiemannResearch.Analysis.TwinMellinWindow.ResidueMask.tight_midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tight_midpoint

/-- info: 'RiemannResearch.Analysis.TwinMellinWindow.ResidueMask.tp01_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tp01_window

/-- info: 'RiemannResearch.Analysis.TwinMellinWindow.ResidueMask.tp01_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tp01_iff

/-- info: 'RiemannResearch.Analysis.TwinMellinWindow.ResidueMask.tp06_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tp06_iff

/-- info: 'RiemannResearch.Analysis.TwinMellinWindow.ResidueMask.energy_midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms energy_midpoint

/-- info: 'RiemannResearch.Analysis.TwinMellinWindow.ResidueMask.band_exclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms band_exclusion

/-- info: 'RiemannResearch.Analysis.TwinMellinWindow.ResidueMask.signed_middle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signed_middle

end RiemannResearch.Analysis.TwinMellinWindow.ResidueMask

end
