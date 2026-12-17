import RiemannResearch.RH.PrimeTreeFractionalMellin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic
/-!
# Independent powers in the fractional-part law
Source: the supplied *Random prime powers and zeta ordinates*, pp. 1–3.
The density is written in the reciprocal coordinate u, relative to
u^(-1-σ) du.  Multiplication of the original variable by a replaces
a profile f(u) by a^(-σ) f(a u).  Thus the k-th summand below has
multiplier (r*a^(-σ))^k. The factor (1-r) is absorbed in the residual.
-/
open Filter MeasureTheory Set
open scoped Topology
noncomputable section
namespace RiemannResearch.RH.PrimePowerLaw
open PrimeTreeMellinLaws

/-- An exact density expansion with a nonnegative residual profile. -/
def Geometric (a b : ℝ) (f g : ℝ → ℝ) : Prop :=
  ∀ u : ℝ, 0 < u → 0 ≤ g u ∧ HasSum (fun k : ℕ => b^k * g (a^k*u)) (f u)

def remove (a b : ℝ) (f : ℝ → ℝ) (u : ℝ) : ℝ := f u - b * f (a*u)

theorem residual_unique {a b : ℝ} {f g : ℝ → ℝ} (ha : 0 < a)
    (h : Geometric a b f g) {u : ℝ} (hu : 0 < u) :
    g u = remove a b f u := by
  have hs := (h u hu).2
  have hd := ((h (a*u) (mul_pos ha hu)).2).mul_left b
  have ht : HasSum (fun k : ℕ => b^(k+1) * g (a^(k+1)*u)) (b * f (a*u)) := by
    simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hd
  have hsum := (hasSum_nat_add_iff' 1).mpr hs
  simp only [Finset.sum_range_one, pow_zero, one_mul] at hsum
  unfold remove
  linarith [ht.unique hsum]

theorem remove_sum {a b : ℝ} {f : ℝ → ℝ} (ha : 0 < a)
    (hb : 0 ≤ b) (hb' : b < 1)
    {C : ℝ} (hf : ∀ u : ℝ, 0 < u → |f u| ≤ C)
    {u : ℝ} (hu : 0 < u) :
    HasSum (fun k : ℕ => b^k * remove a b f (a^k*u)) (f u) := by
  let t (k : ℕ) := b^k * f (a^k*u)
  have h : Summable t := by
    apply Summable.of_norm_bounded ((summable_geometric_of_lt_one hb hb').mul_right C)
    intro k
    simpa only [t, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hb k)]
      using mul_le_mul_of_nonneg_left (hf _ (mul_pos (pow_pos ha k) hu)) (pow_nonneg hb k)
  have hh := h.hasSum.sub ((hasSum_nat_add_iff' 1).mpr h.hasSum)
  simp only [Finset.sum_range_one, sub_sub_cancel] at hh
  have ht (k : ℕ) : b^k * remove a b f (a^k*u) = t k - t (k+1) := by
    simp only [t, remove, pow_succ' a, pow_succ b, mul_assoc, mul_sub]
  simp_rw [ht]
  simpa [t] using hh

theorem radix_le {p : ℕ} (hp : 0 < p) {u : ℝ} (hu : 0 ≤ u) :
    Int.fract ((p : ℝ) * u) / p ≤ Int.fract u := by
  have h := staircase_nonneg p u
  rw [staircase_eq_fract p hp u hu] at h
  exact sub_nonneg.mp h

theorem single_iff {a b : ℝ} (ha : 1 < a) (hb : 0 < b) (hb' : b < 1) :
    (∃ g, Geometric a b Int.fract g) ↔ (∃ p : ℕ, (p : ℝ) = a) ∧ b * a ≤ 1 := by
  have ha0 : 0 < a := by linarith
  constructor
  · rintro ⟨g,hg⟩
    have hh (u : ℝ) (hu : 0 < u) : b * Int.fract (a*u) ≤ Int.fract u := by
      have h := (hg u hu).1
      rw [residual_unique ha0 hg hu, remove] at h
      exact sub_nonneg.mp h
    have h1 := hh 1 zero_lt_one
    rw [mul_one, Int.fract_one] at h1
    have h0 : Int.fract a = 0 := le_antisymm (nonpos_of_mul_nonpos_right h1 hb)
      (Int.fract_nonneg a)
    refine ⟨⟨⌊a⌋.toNat, ?_⟩, ?_⟩
    · rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.floor_nonneg.mpr ha0.le)]
      unfold Int.fract at h0
      linarith
    · let u := (2*a)⁻¹
      have hu : 0 < u := by unfold u; positivity
      have hau : a*u = 1/2 := by unfold u; field_simp
      have hu1 : u < 1 := by nlinarith
      have h := hh u hu
      rw [Int.fract_eq_self.mpr ⟨(mul_pos ha0 hu).le, by linarith⟩,
        Int.fract_eq_self.mpr ⟨hu.le,hu1⟩] at h
      exact le_of_mul_le_mul_right (by simpa only [mul_assoc, one_mul] using h :
        b*a*u ≤ 1*u) hu
  · rintro ⟨⟨p,rfl⟩,h⟩
    have hp : 0 < p := by exact_mod_cast ha0
    refine ⟨remove p b Int.fract, fun u hu => ⟨?_,remove_sum ha0 hb.le hb'
      (C := 1) (fun x _ => by rw [abs_of_nonneg (Int.fract_nonneg _)]; exact
        (Int.fract_lt_one _).le) hu⟩⟩
    apply sub_nonneg.mpr
    calc
      _ ≤ (1 / (p:ℝ)) * Int.fract (p*u) :=
        mul_le_mul_of_nonneg_right ((le_div_iff₀ ha0).mpr h) (Int.fract_nonneg _)
      _ ≤ _ := by rw [one_div, inv_mul_eq_div]; exact radix_le hp hu.le

/-- The exponent constraint in the original geometric parameter. -/
theorem ratio_iff {a r σ : ℝ} (ha : 1 < a) (hr : 0 < r) (hr' : r < 1) (hσ : 0 < σ) :
    (∃ g, Geometric a (r / a^σ) Int.fract g) ↔
      (∃ p : ℕ, (p : ℝ) = a) ∧ r ≤ a^(σ-1) := by
  have h0 : 0 < a := by linarith
  have h1 := Real.rpow_pos_of_pos h0 σ
  rw [single_iff ha (div_pos hr h1)
    ((div_lt_one h1).mpr (hr'.trans_le (Real.one_le_rpow ha.le hσ.le))),
    Real.rpow_sub_one h0.ne', div_mul_eq_mul_div, div_le_iff₀ h1, one_mul, le_div_iff₀ h0]

def pair (p q : ℕ) (v w u : ℝ) : ℝ :=
  Int.fract u - v * (Int.fract (p*u) / p) - w * (Int.fract (q*u) / q) +
    v*w*(Int.fract (p*(q*u)) / (p*q))

theorem pair_iff {p q : ℕ} (hp : 1 < p) (hq : 1 < q) {v w : ℝ} (hv : 0 ≤ v)
    (hw : 0 ≤ w) :
    (∀ u : ℝ, 0 < u → 0 ≤ pair p q v w u) ↔ v+w ≤ 1 := by
  have hp' : (1:ℝ) < p := by exact_mod_cast hp
  have hq' : (1:ℝ) < q := by exact_mod_cast hq
  constructor
  · intro h
    let u : ℝ := ((p:ℝ)*q)⁻¹
    have hu : 0 < u := by unfold u; positivity
    have h1 : (p:ℝ)*(q*u) = 1 := by unfold u; field_simp
    have h2 : (p:ℝ)*u < 1 := by nlinarith [show (q:ℝ)*(p*u) = 1 by rw [mul_left_comm,h1]]
    have h3 : (q:ℝ)*u < 1 := by nlinarith
    have h4 : u < 1 := by nlinarith
    have hb := h u hu
    rw [pair,h1, Int.fract_one, Int.fract_eq_self.mpr ⟨hu.le,h4⟩,
      Int.fract_eq_self.mpr ⟨by positivity,h2⟩, Int.fract_eq_self.mpr ⟨by positivity,h3⟩,
      mul_div_cancel_left₀ _ (by positivity : (p:ℝ) ≠ 0),
      mul_div_cancel_left₀ _ (by positivity : (q:ℝ) ≠ 0)] at hb
    simp only [zero_div,mul_zero,add_zero] at hb
    exact le_of_mul_le_mul_right (by linarith : (v+w)*u ≤ 1*u) hu
  · intro h u hu
    unfold pair
    have ht := mul_le_mul_of_nonneg_right h (Int.fract_nonneg u)
    have hlast : 0 ≤ v*w*(Int.fract (p*(q*u)) / ((p:ℝ)*q)) := by
      have hnn := Int.fract_nonneg ((p:ℝ)*(q*u))
      positivity
    linarith [mul_le_mul_of_nonneg_left (radix_le (by omega : 0 < p) hu.le) hv,
      mul_le_mul_of_nonneg_left (radix_le (by omega : 0 < q) hu.le) hw]

theorem mark_tails {p : ℕ} (hp : 0 < p) {u : ℝ} (hu : 0 < u) (k : ℕ) :
    Int.fract ((p:ℝ)^(k+1)*u) / (p^(k+1)*u) ≤
      Int.fract ((p:ℝ)^k*u) / (p^k*u) := by
  rw [pow_succ', mul_assoc, ← div_div]
  exact div_le_div_of_nonneg_right (radix_le hp (by positivity)) (by positivity)


def TwoFactors (p q : ℕ) (v w : ℝ) : Prop :=
  ∃ f g, Geometric p (v / p) Int.fract f ∧ Geometric q (w / q) f g

theorem pair_remove (p q : ℕ) (v w u : ℝ) :
    remove q (w/q) (remove p (v/p) Int.fract) u = pair p q v w u := by
  simp only [remove, pair, div_eq_mul_inv, mul_inv_rev]
  ring

theorem twoFactors_iff {p q : ℕ} (hp : 1 < p) (hq : 1 < q) {v w : ℝ}
    (hv : 0 < v) (hw : 0 < w) : TwoFactors p q v w ↔ v+w ≤ 1 := by
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp
  have hq1 : (1:ℝ) < q := by exact_mod_cast hq
  have hp0 : (0:ℝ) < p := by linarith
  have hq0 : (0:ℝ) < q := by linarith
  constructor
  · rintro ⟨f,g,hf,hg⟩
    refine (pair_iff hp hq hv.le hw.le).mp (fun u hu => ?_)
    have h := (hg u hu).1
    rw [residual_unique hq0 hg hu, remove, residual_unique hp0 hf hu,
      residual_unique hp0 hf (mul_pos hq0 hu)] at h
    rw [← pair_remove]
    exact h
  · intro h
    obtain ⟨f,hf⟩ := (single_iff hp1 (div_pos hv hp0)
      ((div_lt_one hp0).mpr (by linarith : v < p))).mpr
        ⟨⟨p,rfl⟩,by rw [div_mul_cancel₀ _ hp0.ne']; linarith⟩
    have hbound (u : ℝ) (hu : 0 < u) : |f u| ≤ 1 := by
      rw [abs_of_nonneg (hf u hu).1, residual_unique hp0 hf hu, remove]
      exact (sub_le_self _ (mul_nonneg (by positivity) (Int.fract_nonneg _))).trans
        (Int.fract_lt_one _).le
    refine ⟨f,remove q (w/q) f,hf,fun u hu => ⟨?_,remove_sum hq0
      (by positivity) ((div_lt_one hq0).mpr (by linarith)) hbound hu⟩⟩
    have hpair := (pair_iff hp hq hv.le hw.le).mpr h u hu
    rw [← pair_remove] at hpair
    rw [remove,residual_unique hp0 hf hu,residual_unique hp0 hf (mul_pos hq0 hu)]
    exact hpair

/-- Every pair at ratios p^(-3/2) and q^(-3/2) passes, even allowing p=q. -/
theorem inverse_pair (p q : ℕ) (hp : 1 < p) (hq : 1 < q) :
    TwoFactors p q (1 / p) (1 / q) := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (by omega : 2 ≤ p)
  have hq2 : (2:ℝ) ≤ q := by exact_mod_cast (by omega : 2 ≤ q)
  apply (twoFactors_iff hp hq (by positivity) (by positivity)).mpr
  linarith [one_div_le_one_div_of_le (by norm_num) hp2, one_div_le_one_div_of_le
    (by norm_num) hq2]

/-- The conditional tails form an actual probability mass sequence. -/
def markMass (p : ℕ) (u : ℝ) (k : ℕ) : ℝ :=
  Int.fract ((p:ℝ)^k*u) / (p^k*u) -
    Int.fract ((p:ℝ)^(k+1)*u) / (p^(k+1)*u)

theorem mark_law {p : ℕ} (hp : 1 < p) {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    (∀ k, 0 ≤ markMass p u k) ∧ HasSum (markMass p u) 1 := by
  refine ⟨fun k => sub_nonneg.mpr (mark_tails (by omega) hu k), ?_⟩
  have h : Summable (fun k : ℕ => Int.fract ((p:ℝ)^k*u) / (p^k*u)) := by
    have hp' : (1:ℝ) < p := by exact_mod_cast hp
    apply Summable.of_nonneg_of_le (fun k => div_nonneg (Int.fract_nonneg _) (by positivity))
      _ ((summable_geometric_of_lt_one (inv_nonneg.mpr (by positivity : (0:ℝ) ≤ p))
        (inv_lt_one_of_one_lt₀ hp')).mul_right (1/u))
    intro k
    rw [inv_pow, ← one_div, one_div_mul_one_div]
    exact div_le_div_of_nonneg_right (Int.fract_lt_one _).le (by positivity)
  have hs := h.hasSum.sub ((hasSum_nat_add_iff' 1).mpr h.hasSum)
  simp only [Finset.sum_range_one,sub_sub_cancel] at hs
  unfold markMass
  simpa only [pow_zero,one_mul,Int.fract_eq_self.mpr ⟨hu.le,hu'⟩,div_self hu.ne'] using hs

theorem mark_recover {H count : ℕ → ℝ} {u : ℝ} (hu : 0 < u)
    (h : Tendsto (fun n => count n / H n) atTop (𝓝 (1 / (2 * u)))) :
    Tendsto (fun n => H n / (2*count n)) atTop (𝓝 u) := by
  have hh := (tendsto_const_nhds (x := (2:ℝ)) |>.mul h).inv₀ (by positivity)
  rw [show ((2:ℝ)*(1 / (2 * u)))⁻¹ = u by field_simp] at hh
  apply hh.congr'
  exact Eventually.of_forall fun n => by simp [div_eq_mul_inv,mul_inv_rev,mul_assoc,mul_comm,
    mul_left_comm]

/-- A finite ordered list of inverse dilations with weights λ(p)/p. -/
def peel (w : ℕ → ℝ) : List ℕ → ℝ → ℝ
  | [] => Int.fract
  | p :: l => remove p (w p / p) (peel w l)

def admissible (w : ℕ → ℝ) : List ℕ → (ℝ → ℝ) → Prop
  | [], f => f = Int.fract
  | p :: l, f => ∃ g, admissible w l g ∧ Geometric p (w p / p) g f

theorem budget {w : ℕ → ℝ} (l : List ℕ) (hp : ∀ p ∈ l, 1 < p)
    (hw : ∀ p ∈ l, 0 ≤ w p) (hs : (l.map w).sum ≤ 1) :
    admissible w l (peel w l) ∧ ∀ u : ℝ, 0 < u →
      (1 - (l.map w).sum) * Int.fract u ≤ peel w l u ∧
      peel w l u ≤ Int.fract u := by
  induction l with
  | nil => simp [admissible, peel]
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons] at hs ⊢
    have hwp := hw p (List.mem_cons_self ..)
    have hp' : (1:ℝ) < p := by exact_mod_cast hp p (List.mem_cons_self ..)
    have hp0 : (0:ℝ) < p := by linarith
    have hw' (q) (hq : q ∈ l) := hw q (List.mem_cons_of_mem _ hq)
    have hs' : 0 ≤ (l.map w).sum := List.sum_nonneg (by
      intro x hx
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
      exact hw' q hq)
    obtain ⟨ha,hb⟩ := ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)) hw' (by linarith)
    have hnn (u : ℝ) (hu : 0 < u) : 0 ≤ peel w l u :=
      (mul_nonneg (by linarith) (Int.fract_nonneg _)).trans (hb u hu).1
    have hlow (u : ℝ) (hu : 0 < u) :
        (1 - (w p + (l.map w).sum)) * Int.fract u ≤ peel w (p :: l) u := by
      have h := ((div_le_div_of_nonneg_right (hb (p*u) (mul_pos hp0 hu)).2 hp0.le).trans
        (radix_le (by exact_mod_cast hp0 : 0 < p) hu.le))
      rw [peel, remove, div_mul_eq_mul_div, mul_div_assoc]
      linarith [mul_le_mul_of_nonneg_left h hwp, (hb u hu).1]
    refine ⟨⟨peel w l, ha, fun u hu => ⟨(mul_nonneg (by linarith)
      (Int.fract_nonneg _)).trans (hlow u hu), ?_⟩⟩, fun u hu => ⟨hlow u hu, ?_⟩⟩
    · apply remove_sum hp0 (by positivity) ((div_lt_one hp0).mpr (by linarith)) (C:=1) _ hu
      intro v hv
      rw [abs_of_nonneg (hnn v hv)]
      exact (hb v hv).2.trans (Int.fract_lt_one _).le
    · rw [peel, remove]
      exact (sub_le_self _ (mul_nonneg (by positivity) (hnn _ (mul_pos hp0 hu)))).trans
        (hb u hu).2

theorem peel_unique {l : List ℕ} {w : ℕ → ℝ} {f : ℝ → ℝ}
    (hp : ∀ p ∈ l, 1 < p) (hf : admissible w l f) {u : ℝ} (hu : 0 < u) :
    f u = peel w l u ∧ 0 ≤ f u := by
  induction l generalizing f u with
  | nil =>
    change f = Int.fract at hf
    exact ⟨by rw [hf,peel], by rw [hf]; exact Int.fract_nonneg _⟩
  | cons p l ih =>
    obtain ⟨g,hg,h⟩ := hf
    have hp' : 0 < (p:ℝ) := by
      exact_mod_cast (lt_trans Nat.zero_lt_one (hp p (List.mem_cons_self ..)))
    have hi {v : ℝ} (hv : 0 < v) := ih (f := g) (fun q hq =>
      hp q (List.mem_cons_of_mem _ hq)) hg hv
    refine ⟨?_, (h u hu).1⟩
    rw [residual_unique hp' h hu, peel, remove, remove,
      (hi hu).1, (hi (mul_pos hp' hu)).1]

def mobiusWeight (p : ℕ) : ℝ := 1 / p

/-- A finite obstruction, independent of Landau's theorem. -/
theorem four_sign : peel mobiusWeight [11,5,3,2] (1/6) = -31/18150 := by
  norm_num [peel, remove, mobiusWeight, Int.fract]

theorem four_impossible : ¬ ∃ f, admissible mobiusWeight [11,5,3,2] f := by
  rintro ⟨f,h⟩
  have hh := peel_unique (by norm_num) h (by norm_num : (0:ℝ) < 1/6)
  linarith [hh.1, hh.2, four_sign]

/-- A negative right limit excludes even almost-everywhere nonnegativity. -/
theorem peel_right (w : ℕ → ℝ) (l : List ℕ) (x c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun h : ℝ => peel w l (x+c*h)) (𝓝[>] 0) (𝓝 (peel w l x)) := by
  induction l generalizing x c with
  | nil =>
    have hi : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have ht := (hi.const_mul c).const_add (Int.fract x)
    rw [mul_zero,add_zero] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds (Int.fract_lt_one x))]
      with h hh hlt
    have hh' : 0 < h := hh
    rw [peel, show x+c*h = (Int.fract x + c*h) + ↑⌊x⌋ by rw [Int.fract]; ring,
      Int.fract_add_intCast, Int.fract_eq_self.mpr
        ⟨add_nonneg (Int.fract_nonneg _) (mul_nonneg hc hh'.le), hlt⟩]
  | cons p l ih =>
    have ht := (ih x c hc).sub ((ih (p*x) (p*c) (by positivity)).const_mul (w p / p))
    simpa only [peel, remove, mul_add, mul_assoc] using ht

theorem four_interval :
    ∃ ε : ℝ, 0 < ε ∧ ∀ h : ℝ, 0 < h → h < ε →
      peel mobiusWeight [11,5,3,2] (1/6+h) < 0 := by
  have ht := peel_right mobiusWeight [11,5,3,2] (1/6) 1 zero_le_one
  simp only [one_mul,four_sign] at ht
  obtain ⟨ε,hε,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (ht (gt_mem_nhds (by norm_num : (-31/18150:ℝ) < 0)))
  exact ⟨ε,hε,fun h h0 h1 => hh ⟨h0,h1⟩⟩

theorem natural_fract (k : ℕ) (u : ℝ) :
    Int.fract ((k:ℝ)*u) = Int.fract ((k:ℝ)*Int.fract u) := by
  have h : (k:ℝ)*u = (k:ℝ)*Int.fract u + (((k:ℤ)*⌊u⌋ : ℤ) : ℝ) := by
    rw [Int.fract]; push_cast; ring
  rw [h, Int.fract_add_intCast]

theorem triple_identity (u : ℝ) :
    peel mobiusWeight [5,3,2] u =
    Int.fract u - Int.fract (2*u)/4 - Int.fract (3*u)/9 - Int.fract (5*u)/25 +
    Int.fract (6*u)/36 + Int.fract (10*u)/100 + Int.fract (15*u)/225 -
    Int.fract (30*u)/900 := by
  norm_num only [peel, remove, mobiusWeight, Nat.cast_ofNat]
  ring_nf

theorem triple_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ peel mobiusWeight [5,3,2] u := by
  have h2 := radix_le (by decide : 0 < 2) hu.le
  have h3 := radix_le (by decide : 0 < 3) hu.le
  have h5 := radix_le (by decide : 0 < 5) hu.le
  have h30 := radix_le (by decide : 0 < 5) (show 0 ≤ 6*u by positivity)
  norm_num at h2 h3 h5 h30
  rw [show 5*(6*u) = 30*u by ring] at h30
  have h6 := Int.fract_nonneg (6*u)
  have h10 := Int.fract_nonneg (10*u)
  have h15 := Int.fract_nonneg (15*u)
  have h0 := Int.fract_nonneg u
  have h1 := Int.fract_lt_one u
  rw [triple_identity]
  by_cases hs : Int.fract u < 1/6
  · have h := natural_fract 6 u
    norm_num at h
    rw [Int.fract_eq_self.mpr (show 0 ≤ 6*Int.fract u ∧ 6*Int.fract u < 1 from
      ⟨by linarith,by linarith⟩)] at h
    linarith
  by_cases ht : Int.fract u < 1/5
  · have h := natural_fract 10 u
    norm_num at h
    have he : Int.fract (10*Int.fract u) = 10*Int.fract u-1 := by
      rw [Int.fract, Int.floor_eq_iff.mpr (show ((1:ℤ):ℝ) ≤ 10*Int.fract u ∧
        10*Int.fract u < ((1:ℤ):ℝ)+1 from ⟨by push_cast; linarith, by push_cast; linarith⟩)]
      norm_num
    linarith
  · have h := natural_fract 5 u
    norm_num at h
    have hf : (1:ℤ) ≤ ⌊5*Int.fract u⌋ :=
      Int.le_floor.mpr (by push_cast; linarith)
    have hh : (1:ℝ) ≤ (⌊5*Int.fract u⌋:ℝ) := by exact_mod_cast hf
    have hf2 : Int.fract (5*Int.fract u) ≤ 5*Int.fract u - 1 := by
      rw [Int.fract]; exact sub_le_sub_left hh _
    linarith

theorem triple_235 : admissible mobiusWeight [5,3,2] (peel mobiusWeight [5,3,2]) := by
  obtain ⟨ha,hb⟩ := budget (w := mobiusWeight) [3,2] (by norm_num)
    (by norm_num [mobiusWeight]) (by norm_num [mobiusWeight])
  refine ⟨_,ha,fun u hu => ⟨triple_nonneg hu,?_⟩⟩
  apply remove_sum (by norm_num : (0:ℝ) < (5:ℕ)) (by norm_num [mobiusWeight])
    (by norm_num [mobiusWeight]) (C:=1) _ hu
  intro v hv
  have h := (peel_unique (by norm_num) ha hv).2
  rw [abs_of_nonneg h]
  exact (hb v hv).2.trans (Int.fract_lt_one _).le

/-- Sorted triples suffice since the dilation operators commute. -/
theorem every_triple {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) :
    admissible mobiusWeight [r,q,p] (peel mobiusWeight [r,q,p]) := by
  have hp2 := hp.two_le
  by_cases h : 7 ≤ r
  · refine (budget _ ?_ ?_ ?_).1
    · simp only [List.mem_cons, List.not_mem_nil]
      intro k hk
      rcases hk with hkr | hkq | hkp | hf
      · omega
      · omega
      · omega
      · exact False.elim hf
    · exact fun k _ => by unfold mobiusWeight; positivity
    · have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp2
      have h3 : (3:ℝ) ≤ q := by exact_mod_cast (by omega : 3 ≤ q)
      have h7 : (7:ℝ) ≤ r := by exact_mod_cast h
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,mobiusWeight]
      linarith [one_div_le_one_div_of_le (by norm_num) h2,
        one_div_le_one_div_of_le (by norm_num) h3,
        one_div_le_one_div_of_le (by norm_num) h7]
  have hr6 : r ≠ 6 := by rintro rfl; norm_num at hr
  have hr4 : r ≠ 4 := by rintro rfl; norm_num at hr
  have hq4 : q ≠ 4 := by rintro rfl; norm_num at hq
  have r5 : r = 5 := by omega
  have q3 : q = 3 := by omega
  have : p = 2 := by omega
  subst p; subst q; subst r
  exact triple_235

theorem mellin_zeros {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    mellin (fun u : ℝ => ((Int.fract u : ℝ) : ℂ)) (-s) = 0 ↔ riemannZeta s = 0 := by
  have hs : s ≠ 0 := by intro e; simp [e] at h0
  rw [mellin_fract_zeta s h0 h1, div_eq_zero_iff]
  simp [hs]

end RiemannResearch.RH.PrimePowerLaw
