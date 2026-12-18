import RiemannResearch.Analysis.PrimeAiryKernel
import RiemannResearch.Analysis.PrimeAiryCells
import RiemannResearch.Analysis.PrimeAiryWindows
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# From raw KSZ box tails to the simultaneous split deficit

The two probability inputs below follow LAT11.box and LAT11.two_box_upper
with box multiplier A, time origin zero, and gap parameters one.
Feasible, movingPos, InBox and centeredHeight are adapted from LAT10.
Source: AI-generated lattice project prompted by B. Kołodziejek,
E. Sorensen and X. Zeng, Apache-2.0, see KSZ-APACHE-LICENSE.md.
https://github.com/EvSorensen/DL-convergence-generalized-lattice-models/tree/73720f858a73670f0093dbc481926fa3c3893da9/Lean/KSZ/Work
Use the speed as parameter via LAT05.velocity_tilt_of_mem. The two
coefficients X,Y are the tilted means. The upstream proofs are outside
this dependency graph. This file constructs the grouped bad events and
the concrete rows on the law of the lattice marks.
-/

open Filter Topology MeasureTheory Set
noncomputable section
namespace RiemannResearch.Analysis.PrimeAiryLattice
open KSZ.Model RiemannResearch.Analysis.PrimeAiryWindows
open RiemannResearch.Analysis.PrimeAiryCells


def Feasible (k i l j : ℤ) : Prop := i ≤ j ∧ k - i ≤ l - j

def movingPos (v : ℝ) (k i : ℤ) : ℝ := (i : ℝ) - v * (k : ℝ)

def InBox (v k₀ w₀ Wk Ww : ℝ) (k i : ℤ) : Prop :=
  (k : ℝ) ∈ Icc k₀ (k₀ + Wk) ∧ movingPos v k i ∈ Icc w₀ (w₀ + Ww)

def raw (r : Rule) (ω : Noise) (k i l j : ℤ) :=
  height r ω (i, k - i) (l - k).toNat (j - i).toNat

def plane (X Y : ℝ → ℝ) (v : ℝ) (k i l j : ℤ) :=
  ((j - i : ℤ) : ℝ) * X v + ((l - j - (k - i) : ℤ) : ℝ) * Y v

def centeredHeight (r : Rule) (X Y : ℝ → ℝ) (v : ℝ) (ω : Noise) (k i l j : ℤ) :=
  raw r ω k i l j - plane X Y v k i l j

def boxFail (r : Rule) (X Y : ℝ → ℝ) (A C v w T a : ℝ) : Set Noise :=
  {ω | ∃ k i l j : ℤ,
    InBox v 0 w (A * T) (A * T ^ (2 / 3 : ℝ)) k i ∧ InBox v 0 w (A * T) (A * T ^ (2 / 3 : ℝ)) l j ∧
    Feasible k i l j ∧ T ≤ (l : ℝ) - k ∧
    C * a * T ^ (1 / 3 : ℝ) < |centeredHeight r X Y v ω k i l j|}

def upperFail (r : Rule) (X Y : ℝ → ℝ) (A C c v w₁ w₂ T a : ℝ) : Set Noise :=
  {ω | ∃ k i l j : ℤ,
    InBox v 0 w₁ (A * T) (A * T ^ (2 / 3 : ℝ)) k i ∧
    InBox v 0 w₂ (A * T) (A * T ^ (2 / 3 : ℝ)) l j ∧
    Feasible k i l j ∧ (l : ℝ) - k ≤ T ∧
    C * a * T ^ (1 / 3 : ℝ) -
      c * ((w₂ + A * T ^ (2 / 3 : ℝ) / 2) - (w₁ + A * T ^ (2 / 3 : ℝ) / 2)) ^ 2 / T <
      centeredHeight r X Y v ω k i l j}

/-- Fixed-velocity interval form of LAT11, in raw units. -/
structure LAT11 (r : Rule) (e : Environment) (b : Scales) where
  η : ℝ
  eta : 0 < η
  X : ℝ → ℝ
  Y : ℝ → ℝ
  A : ℝ
  time : 1 ≤ A
  width : 4 * b.β ≤ A
  C₁ : ℝ
  c₁ : ℝ
  C₂ : ℝ
  c₂ : ℝ
  p₁ : 0 < C₁
  q₁ : 0 < c₁
  p₂ : 0 < C₂
  q₂ : 0 < c₂
  box : ∀ v, |v - b.v| < η → ∀ w T a, 1 ≤ T → 1 ≤ a →
    (e.law : Measure Noise).real (boxFail r X Y A C₁ v w T a) ≤ C₁ * Real.exp (-(c₁ * a))
  upper : ∀ v, |v - b.v| < η → ∀ w₁ w₂ T a, 1 ≤ T → 1 ≤ a →
    (e.law : Measure Noise).real (upperFail r X Y A C₂ c₂ v w₁ w₂ T a) ≤
      C₂ * Real.exp (-(c₂ * a))

variable {r : Rule} {e : Environment} {b : Scales}

/-- A split at layer H with terminal layer T. Every station is a lattice integer. -/
structure Step where
  H : ℤ
  T : ℤ
  t : ℝ
  l : ℝ
  R : ℝ
  ht : 1 ≤ t
  cube : (T : ℝ) = t ^ 3
  split : (H : ℝ) = l * t ^ 3
  hl : 1 / 4 ≤ l
  hi : l ≤ 1 / 2
  hr : R ^ 3 = l ^ 2

def Step.vel (s : Step) (b : Scales) (u : ℝ) := b.v + b.β * (u / s.t)
def Step.z (s : Step) (b : Scales) (k i : ℤ) := movingPos b.v k i / (b.β * s.t ^ 2)
def Step.w (s : Step) (b : Scales) (A d : ℝ) := b.β * s.t ^ 2 * d - A * s.t ^ 2 / 2

theorem Step.third (s : Step) : (s.T : ℝ) ^ (1 / 3 : ℝ) = s.t := by
  rw [s.cube,← Real.rpow_natCast_mul (by linarith [s.ht] : 0 ≤ s.t)]
  norm_num

theorem Step.twoThird (s : Step) : (s.T : ℝ) ^ (2 / 3 : ℝ) = s.t ^ 2 := by
  rw [s.cube,← Real.rpow_natCast_mul (by linarith [s.ht] : 0 ≤ s.t)]
  norm_num

theorem Step.big (s : Step) : 1 ≤ (s.T : ℝ) := s.cube.symm ▸ one_le_pow₀ s.ht

theorem Step.time_range (s : Step) : 0 ≤ (s.H : ℝ) ∧ (s.H : ℝ) ≤ s.T := by
  rw [s.split,s.cube]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right s.hl
    (pow_nonneg (by linarith [s.ht] : 0 ≤ s.t) 3),mul_le_mul_of_nonneg_right s.hi
    (pow_nonneg (by linarith [s.ht] : 0 ≤ s.t) 3)]

theorem Step.fits (s : Step) (D : LAT11 r e b) {k i : ℤ} {q u d : ℝ}
    (hk : 0 ≤ (k : ℝ)) (hu : (k : ℝ) ≤ s.T)
    (eq : (k : ℝ) = q * s.t ^ 3) (hd : |s.z b k i - q * u - d| ≤ 2) :
    InBox (s.vel b u) 0 (s.w b D.A d) (D.A * s.T) (D.A * (s.T : ℝ) ^ (2 / 3 : ℝ)) k i := by
  have ht : 0 < s.t := by linarith [s.ht]
  have hb := b.hb
  have hm : movingPos (s.vel b u) k i - b.β * s.t ^ 2 * d =
      b.β * s.t ^ 2 * (s.z b k i - q * u - d) := by
    simp only [movingPos,z,vel]
    rw [eq]
    field_simp
    ring
  have h : |movingPos (s.vel b u) k i - b.β * s.t ^ 2 * d| ≤ b.β * s.t ^ 2 * 2 := by
    rw [hm,abs_mul,abs_of_nonneg (by positivity : 0 ≤ b.β * s.t ^ 2)]
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  have hw := mul_le_mul_of_nonneg_right D.width (sq_nonneg s.t)
  have ha := mul_le_mul_of_nonneg_right D.time (by linarith [s.big] : 0 ≤ (s.T : ℝ))
  rw [InBox,s.twoThird]
  rw [abs_le] at h
  unfold w
  constructor <;> constructor <;> linarith


abbrev Triple := ℤ × ℤ × ℤ
def sites (p : ℕ) : Triple := (Encodable.decode (α := Triple) p).getD (0,0,0)

def Step.ok (s : Step) (b : Scales) (i z j : ℤ) :=
  |s.z b 0 i| ≤ 2 ∧ Feasible 0 i s.H z ∧ Feasible s.H z s.T j

theorem Step.bound (s : Step) {i z j : ℤ} (h : s.ok b i z j) :
    |s.z b s.H z| ≤ 2 + (s.T : ℝ) / (b.β * s.t ^ 2) := by
  have h0 : 0 < b.β * s.t ^ 2 := mul_pos b.hb (pow_pos (by linarith [s.ht]) _)
  obtain ⟨hs,⟨h1,h2⟩,_⟩ := h
  have ha : (i : ℝ) ≤ z := by exact_mod_cast h1
  have hb : (z : ℝ) ≤ i + s.H := by exact_mod_cast (show z ≤ i + s.H by omega)
  have hv := mul_nonneg b.hv.1.le s.time_range.1
  have hw := mul_le_of_le_one_left s.time_range.1 b.hv.2.le
  simp only [Step.z,movingPos,Int.cast_zero,mul_zero,sub_zero,abs_div,abs_of_pos h0,
    div_le_iff₀ h0,abs_le] at hs ⊢
  rw [add_mul,div_mul_cancel₀ _ h0.ne']
  constructor <;> linarith [s.time_range.2]

def Step.row (s : Step) (D : LAT11 r e b) (γ : ℝ) : Row Noise where
  valid p := s.ok b (sites p).1 (sites p).2.1 (sites p).2.2
  t := s.t
  ht := s.ht
  l := s.l
  r := s.R
  Z := 2 + (s.T : ℝ) / (b.β * s.t ^ 2)
  hl := s.hl
  hi := s.hi
  hr := s.hr
  y p := s.z b s.T (sites p).2.2
  z p := s.z b s.H (sites p).2.1
  bounded _ h := s.bound h
  whole ω p := γ * raw r ω 0 (sites p).1 s.T (sites p).2.2 / s.t
  left ω p := γ * raw r ω 0 (sites p).1 s.H (sites p).2.1 / s.t
  right ω p := γ * raw r ω s.H (sites p).2.1 s.T (sites p).2.2 / s.t
  a u p := γ * plane D.X D.Y (s.vel b u) 0 (sites p).1 s.H (sites p).2.1 / s.t
  b u p := γ * plane D.X D.Y (s.vel b u) s.H (sites p).2.1 s.T (sites p).2.2 / s.t

theorem Step.ends (s : Step) (D : LAT11 r e b) {u : ℝ} {i z j : ℤ}
    (ho : s.ok b i z j) (hy : |s.z b s.T j - u| ≤ 1) :
    InBox (s.vel b u) 0 (s.w b D.A 0) (D.A * s.T) (D.A * (s.T : ℝ) ^ (2 / 3 : ℝ)) 0 i ∧
    InBox (s.vel b u) 0 (s.w b D.A 0) (D.A * s.T) (D.A * (s.T : ℝ) ^ (2 / 3 : ℝ)) s.T j := by
  constructor
  · exact s.fits D (q := 0) (by simp) (by rw [Int.cast_zero]; linarith [s.big])
      (by simp) (by simpa using ho.1)
  · exact s.fits D (q := 1) (by linarith [s.big]) le_rfl (by simpa using s.cube)
      (by simpa using hy.trans (by norm_num : (1 : ℝ) ≤ 2))

theorem Step.mid (s : Step) (D : LAT11 r e b) {z : ℤ} {u : ℝ} {m : ℕ}
    (hs : |(|s.z b s.H z - s.l * u|) - (m : ℝ)| ≤ 1) :
    ∃ d : ℝ, (d = m ∨ d = -(m : ℝ)) ∧
      InBox (s.vel b u) 0 (s.w b D.A d) (D.A * s.T) (D.A * (s.T : ℝ) ^ (2 / 3 : ℝ)) s.H z := by
  rcases le_total 0 (s.z b s.H z - s.l * u) with h|h
  · rw [abs_of_nonneg h] at hs
    exact ⟨m,Or.inl rfl,s.fits D s.time_range.1 s.time_range.2 s.split (by linarith)⟩
  · rw [abs_of_nonpos h] at hs
    refine ⟨-(m : ℝ),Or.inr rfl,s.fits D s.time_range.1 s.time_range.2 s.split ?_⟩
    rw [abs_le] at hs ⊢
    constructor <;> linarith


def LAT11.C (D : LAT11 r e b) (γ : ℝ) := 6 + 5 * (D.C₁ + D.C₂) + γ * (D.C₁ + D.C₂)
def LAT11.c (D : LAT11 r e b) (γ : ℝ) := min D.c₁ (min D.c₂ (γ * D.c₂ * b.β ^ 2))

variable {γ : ℝ}

theorem LAT11.posC (D : LAT11 r e b) (hg : 0 < γ) : 6 ≤ D.C γ := by
  unfold LAT11.C
  linarith [D.p₁,D.p₂,mul_pos hg (add_pos D.p₁ D.p₂)]

theorem LAT11.posc (D : LAT11 r e b) (hg : 0 < γ) : 0 < D.c γ :=
  lt_min D.q₁ (lt_min D.q₂ (mul_pos (mul_pos hg D.q₂) (pow_pos b.hb _)))

def Step.central (s : Step) (D : LAT11 r e b) (u B : ℝ) : Set Noise :=
  boxFail r D.X D.Y D.A D.C₁ (s.vel b u) (s.w b D.A 0) s.T B

def Step.pair (s : Step) (D : LAT11 r e b) (u a x y : ℝ) : Set Noise :=
  upperFail r D.X D.Y D.A D.C₂ D.c₂ (s.vel b u) (s.w b D.A x) (s.w b D.A y) s.T a

def Step.both (s : Step) (D : LAT11 r e b) (u a d : ℝ) :=
  s.pair D u a 0 d ∪ s.pair D u a d 0

def Step.fail (s : Step) (D : LAT11 r e b) (u B : ℝ) (m : ℕ) : Set Noise :=
  toMeasurable (e.law : Measure Noise) ((if m = 0 then s.central D u B else ∅) ∪
    (s.both D u (B + m) m ∪ s.both D u (B + m) (-(m : ℝ))))

theorem Step.tail (s : Step) (D : LAT11 r e b) (hg : 0 < γ)
    {u B : ℝ} (hv : |s.vel b u - b.v| < D.η) (hb : 1 ≤ B) (m : ℕ) :
    (e.law : Measure Noise).real (s.fail D u B m) ≤
      D.C γ * Real.exp (-(D.c γ * (B + m))) := by
  let μ := (e.law : Measure Noise)
  let L := Real.exp (-(D.c γ * (B + m)))
  have hl : 0 < L := Real.exp_pos _
  have ha : 1 ≤ B + m := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have a0 : 0 ≤ B + m := by linarith
  have p₀ : μ.real (if m = 0 then s.central D u B else ∅) ≤ D.C₁ * L := by
    split
    · next h =>
        refine (D.box _ hv (s.w b D.A 0) _ _ s.big hb).trans ?_
        unfold L
        simp only [h,Nat.cast_zero,add_zero]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)))) D.p₁.le
    · simpa using (mul_pos D.p₁ hl).le
  have hp (x y : ℝ) : μ.real (s.pair D u (B + m) x y) ≤ D.C₂ * L := by
    refine (D.upper _ hv (s.w b D.A x) (s.w b D.A y) _ _ s.big ha).trans ?_
    have hh : D.c γ ≤ D.c₂ := (min_le_right _ _).trans (min_le_left _ _)
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hh a0))) D.p₂.le
  have pb (d : ℝ) : μ.real (s.both D u (B + m) d) ≤ D.C₂ * L + D.C₂ * L :=
    (measureReal_union_le _ _).trans (add_le_add (hp _ _) (hp _ _))
  have hh : D.C₁ + 4 * D.C₂ ≤ D.C γ := by
    unfold LAT11.C
    linarith [D.p₁,D.p₂,mul_pos hg (add_pos D.p₁ D.p₂)]
  unfold Step.fail Measure.real
  rw [measure_toMeasurable]
  refine (measureReal_union_le _ _).trans ((add_le_add p₀
    ((measureReal_union_le _ _).trans (add_le_add (pb _) (pb _)))).trans ?_)
  change D.C₁ * L + _ ≤ D.C γ * L
  linarith [mul_le_mul_of_nonneg_right hh hl.le]


theorem Step.one_score (s : Step) (D : LAT11 r e b) (hg : 0 < γ)
    {u B : ℝ} (hB : 1 ≤ B) {ω : Noise} (hω : ω ∉ s.fail D u B 0) (p : ℕ)
    (hv : (s.row D γ).valid p) (hy : |(s.row D γ).y p - u| ≤ 1) :
    -(D.C γ * B) ≤ (s.row D γ).whole ω p -
      ((s.row D γ).a u p + (s.row D γ).b u p) := by
  have hx := s.ends D hv hy
  have h : ω ∉ s.central D u B := by
    intro a
    apply hω
    apply subset_toMeasurable
    exact Or.inl (by simpa using a)
  have he : Feasible 0 (sites p).1 s.T (sites p).2.2 :=
    ⟨hv.2.1.1.trans hv.2.2.1,hv.2.1.2.trans hv.2.2.2⟩
  have bound : |centeredHeight r D.X D.Y (s.vel b u) ω
      0 (sites p).1 s.T (sites p).2.2| ≤ D.C₁ * B * (s.T : ℝ) ^ (1 / 3 : ℝ) :=
    le_of_not_gt fun gt => h ⟨_,_,_,_,hx.1,hx.2,he,by simp,gt⟩
  rw [s.third,abs_le] at bound
  have ht : 0 < s.t := by linarith [s.ht]
  have hh : γ * D.C₁ ≤ D.C γ := by
    unfold LAT11.C
    nlinarith [D.p₁,D.p₂]
  have h1 := mul_le_mul_of_nonneg_left bound.1 hg.le
  have h2 := mul_le_mul_of_nonneg_right hh (show 0 ≤ B * s.t by nlinarith)
  simp only [row, centeredHeight,plane,Int.cast_sub,Int.cast_zero] at h1 ⊢
  field_simp
  linarith

theorem Step.upper_score (s : Step) (D : LAT11 r e b) (hg : 0 < γ)
    {u B x y : ℝ} {m : ℕ} (hB : 1 ≤ B) {ω : Noise}
    (hω : ω ∉ s.pair D u (B + m) x y)
    {k i l j : ℤ}
    (hx : InBox (s.vel b u) 0 (s.w b D.A x) (D.A * s.T) (D.A * (s.T : ℝ) ^ (2 / 3 : ℝ)) k i)
    (hy : InBox (s.vel b u) 0 (s.w b D.A y) (D.A * s.T) (D.A * (s.T : ℝ) ^ (2 / 3 : ℝ)) l j)
    (hf : Feasible k i l j) (hl : (l : ℝ) - k ≤ s.T) (hxy : (y - x) ^ 2 = (m : ℝ) ^ 2) :
    γ * raw r ω k i l j / s.t - γ * plane D.X D.Y (s.vel b u) k i l j / s.t ≤
      D.C γ * (B + m) - D.c γ * (m : ℝ) ^ 2 := by
  have ht : 0 < s.t := by linarith [s.ht]
  have hh : γ * D.C₂ ≤ D.C γ := by unfold LAT11.C; nlinarith [D.p₁,D.p₂]
  have hc : D.c γ ≤ γ * D.c₂ * b.β ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
  apply normalize_upper ht hg (by linarith) hh hc
  have hv : centeredHeight r D.X D.Y (s.vel b u) ω k i l j ≤
      D.C₂ * (B + m) * (s.T : ℝ) ^ (1 / 3 : ℝ) - D.c₂ *
      ((s.w b D.A y + D.A * (s.T : ℝ) ^ (2 / 3 : ℝ) / 2) -
       (s.w b D.A x + D.A * (s.T : ℝ) ^ (2 / 3 : ℝ) / 2)) ^ 2 / (s.T : ℝ) :=
    le_of_not_gt fun gt => hω ⟨k,i,l,j,hx,hy,hf,hl,gt⟩
  have eq : (s.w b D.A y - s.w b D.A x) ^ 2 = (b.β * s.t ^ 2 * m) ^ 2 := by
    unfold w
    rw [sub_sub_sub_cancel_right, ← mul_sub, mul_pow, hxy, ← mul_pow]
  rw [add_sub_add_right_eq_sub,eq,s.third,s.cube] at hv
  exact hv


theorem Step.two_score (s : Step) (D : LAT11 r e b) (hg : 0 < γ)
    {u B : ℝ} {m : ℕ} (hB : 1 ≤ B) {ω : Noise} (hω : ω ∉ s.fail D u B m) (p : ℕ)
    (hv : (s.row D γ).valid p) (hy : |(s.row D γ).y p - u| ≤ 1)
    (hs : (s.row D γ).strip p u m) :
    (s.row D γ).left ω p - (s.row D γ).a u p ≤ D.C γ * (B + m) - D.c γ * (m : ℝ) ^ 2 ∧
    (s.row D γ).right ω p - (s.row D γ).b u p ≤ D.C γ * (B + m) - D.c γ * (m : ℝ) ^ 2 := by
  have hx := s.ends D hv hy
  obtain ⟨d, hd, he⟩ := s.mid D (z := (sites p).2.1) (u := u) (m := m) hs
  have hb : ω ∉ s.both D u (B + m) d := by
    intro a
    apply hω
    apply subset_toMeasurable
    right
    rcases hd with hd|hd <;> subst d
    · exact Or.inl a
    · exact Or.inr a
  have hsq : d ^ 2 = (m : ℝ) ^ 2 := by rcases hd with hd|hd <;> simp [hd]
  constructor
  · exact s.upper_score D hg hB (not_or.mp hb).1 hx.1 he hv.2.1
      (by simpa using s.time_range.2) (by simpa using hsq)
  · exact s.upper_score D hg hB (not_or.mp hb).2 he hx.2 hv.2.2
      (by linarith [s.time_range.1]) (by simpa using hsq)


theorem admissible_center {B : ℝ} (hB : 1 ≤ B) {i : ℕ} (hi : i ∈ bins B) :
    |center B i| ≤ B + 2 := by
  have he := Finset.mem_range.mp hi
  have hg := Nat.ceil_lt_add_one (show 0 ≤ 2 * B + 3 by linarith)
  have hk : (i : ℝ) ≤ (⌈2 * B + 3⌉₊:ℝ) - 1 := by
    have ht : i + 1 ≤ ⌈2 * B + 3⌉₊ := he
    rw [le_sub_iff_add_le]
    exact_mod_cast ht
  unfold RiemannResearch.Analysis.PrimeAiryCells.center
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) i],by linarith⟩

def LAT11.cover (D : LAT11 r e b) (hg : 0 < γ) (S : ℕ → Step)
    {K : ℝ} (hk : 32 ≤ K) {J : ℕ}
    (dbl : ∀ i < J, 2 * (S i).t ^ 3 ≤ (S (i + 1)).t ^ 3)
    (big : b.β * (K ^ 3 / (S 0).t) < D.η) : Cells (e.law : Measure Noise) (D.C γ) (D.c γ) K J where
  hC := D.posC hg
  hk := by linarith
  row j := (S j).row D γ
  D j i m := (S j).fail D (center (radius K j) i) (radius K j) m
  meas _ _ _ _ _ _ := measurableSet_toMeasurable _ _
  tail j hj i hi m _ := by
    have hb : 1 ≤ radius K j := by unfold radius; linarith [Nat.cast_nonneg (α := ℝ) j]
    exact (S j).tail D hg (velocities (t := fun i => (S i).t) hk
      (fun i _ => by linarith [(S i).ht]) dbl b.v b.β D.η b.hb.le big j hj.le _
      (admissible_center hb hi)) hb m
  one j _ _ _ _ hw p hp hy :=
    (S j).one_score D hg (by unfold radius; linarith [Nat.cast_nonneg (α := ℝ) j]) hw p hp hy
  two j _ _ _ _ _ _ hw p hp hy hs :=
    (S j).two_score D hg (by unfold radius; linarith [Nat.cast_nonneg (α := ℝ) j]) hw p hp hy hs

/-- No abstract rows or covering data remain. Feasible triples use integer
coordinates and the original KSZ point height on the given environment. -/
theorem uniform_height (D : LAT11 r e b) (hg : 0 < γ) (S : ℕ → Step)
    {K : ℝ} (hk : Large (D.C γ) (D.c γ) K) {J : ℕ}
    (dbl : ∀ i < J, 2 * (S i).t ^ 3 ≤ (S (i + 1)).t ^ 3)
    (big : b.β * (K ^ 3 / (S 0).t) < D.η) :
    ∃ F : Set Noise, MeasurableSet F ∧
      (e.law : Measure Noise).real F ≤
        cost (inflate (D.C γ) (D.c γ)) (D.c γ) / K * Real.exp (-(D.c γ / 2 * K)) ∧
      ∀ ω ∉ F, ∀ a < J, ∀ i z j : ℤ,
        let s := S a
        s.ok b i z j → |s.z b s.T j| ≤ radius K a + 1 →
        s.R * radius K a ≤ |s.z b s.H z| →
        D.c γ / 6400 * s.t * radius K a ^ 2 ≤
          γ * (raw r ω 0 i s.T j - raw r ω 0 i s.H z - raw r ω s.H z s.T j) := by
  let U := D.cover hg S (by linarith [hk.1] : 32 ≤ K) dbl big
  obtain ⟨F,hF,hm,hp⟩ := U.uniform (D.posc hg) hk
  refine ⟨F,hF,hm,?_⟩
  intro ω hω a ha i z j s hv hy hz
  let p := Encodable.encode (i,z,j)
  have ep : sites p = (i,z,j) := by
    unfold sites p
    rw [Encodable.encodek]
    rfl
  have hv' : (U.row a).need (radius K a) p := by
    change ((S a).row D γ).need (radius K a) p
    simp only [Row.need,Step.row,ep]
    exact ⟨hv,hy,hz⟩
  have bound := hp ω hω a ha p hv'
  change D.c γ / 6400 * s.t * radius K a ^ 2 ≤ (s.row D γ).loss ω p at bound
  have ht : 0 < s.t := by linarith [s.ht]
  refine bound.trans_eq ?_
  simp only [Row.loss,Step.row,ep]
  field_simp
  <;> ring

end RiemannResearch.Analysis.PrimeAiryLattice
