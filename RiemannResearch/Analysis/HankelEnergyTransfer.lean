import RiemannResearch.Analysis.HankelPairEnergy
import RiemannResearch.Analysis.HankelMultiplicity
import RiemannResearch.Analysis.HankelWindow
import RiemannResearch.Analysis.HankelDistinctCount

/-!
# Direct finite transfer to the polynomial of the same order

The small-energy condition forces the *specified* even degree, with no
asymptotic loss in the two-copy threshold. No minimum gap is assumed.
-/

noncomputable section
open Zeta23 LiCriterion
namespace RiemannResearch.Analysis.HankelWindow
open ActualZeroOrdinate

private def bump (x : ℝ) (n : ℕ) (z : NontrivialZero) := (1 - (node z - x)^2)^n

private def piece (x : ℝ) (n : ℕ) (z : NontrivialZero) := node z * bump x n z

private theorem bsum (rh : RiemannHypothesis) (x : ℝ) (n : ℕ) :
    HasSum (fun z => atom z * bump x n z) (probe moment x n) := by
  simpa [probe,peak,node,bump] using applyMom_sum rh (peak x n)

private theorem b0 {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (z : NontrivialZero) :
    0 ≤ 1 - (node z - x)^2 := by
  have ha : 0 < node z := point_pos _
  have hb : node z ≤ 1 := point_le _
  have h1 : -1 ≤ node z - x := by linarith [hx.2]
  have h2 : node z - x ≤ 1 := by linarith [hx.1]
  nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h1)]

private theorem b01 {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) (z : NontrivialZero) :
    bump x n z ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨pow_nonneg (b0 hx z) _,pow_le_one₀ (b0 hx z) (by linarith [sq_nonneg (node z - x)])⟩

private theorem bdouble (x : ℝ) (n : ℕ) (z : NontrivialZero) :
    bump x (2 * n) z = bump x n z ^ 2 := by
  unfold bump
  rw [mul_comm 2 n, pow_mul]

private theorem compareSum {f g : NontrivialZero → ℝ} {a b : ℝ}
    (ha : HasSum f a) (hb : HasSum g b) (h : ∀ z, f z ≤ g z) : a ≤ b := by
  rw [← ha.tsum_eq,← hb.tsum_eq]
  exact ha.summable.tsum_le_tsum h hb.summable

private theorem cross {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (n : ℕ)
    (z w : NontrivialZero) :
    bump x n z * bump x n w ≤ kernel (node z) (node w) ^ (2 * n) := by
  unfold bump
  rw [← mul_pow, pow_mul]
  apply pow_le_pow_left₀ (mul_nonneg (b0 hx z) (b0 hx w))
  let u := 1 - (node z - x)^2
  let v := 1 - (node w - x)^2
  have he : u+v ≤ 2*kernel (node z) (node w) := by
    unfold u v kernel
    nlinarith [sq_nonneg (node z+node w-2*x)]
  have hh : 0 ≤ u+v := add_nonneg (b0 hx z) (b0 hx w)
  change u*v ≤ _
  nlinarith [sq_nonneg (u-v),pow_le_pow_left₀ hh he 2]

/-- Retain one complete diagonal copy before subtracting it. -/
private theorem row_lower (rh : RiemannHypothesis) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (z : NontrivialZero) (hp : 0 < z.val.im) :
    bump x n z * probe moment x n + node z * (1 - bump x n z ^ 2) ≤
      row moment (node z) (2 * n) 0 := by
  classical
  refine compareSum (((bsum rh x n).mul_left (bump x n z)).add
    (hasSum_ite_eq z (node z * (1 - bump x n z ^ 2))))
    (row_zero_sum rh z (2 * n)) ?_
  intro w
  by_cases hw : w = z
  · subst w
    simp only [if_true,kernel,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,zero_div,sub_zero,one_pow,mul_one]
    have hb := b01 hx n z
    nlinarith [mul_nonneg (sub_nonneg.mpr (atom_ge hp))
      (sub_nonneg.mpr (show bump x n z ^ 2 ≤ 1 from pow_le_one₀ hb.1 hb.2))]
  · simp only [if_neg hw,add_zero]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (cross hx n z w) (atom_nonneg w)

private theorem charge_lower (rh : RiemannHypothesis) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) (z : NontrivialZero) :
    atom z * bump x n z * (probe moment x n - piece x n z) ≤ charge (2 * n) z := by
  by_cases hp : 0 < z.val.im
  · unfold charge piece
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (atom_nonneg z)
    nlinarith [row_lower rh hx n z hp]
  · simp [atom,hp,charge]

private theorem light (rh : RiemannHypothesis) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (n : ℕ)
    (hall : ∀ z : NontrivialZero, 0 < z.val.im → piece x n z ≤ x) :
    probe moment x n * (probe moment x n - x) ≤ energy moment (2 * n) := by
  refine compareSum ((bsum rh x n).mul_right _) (energy_sum rh (2 * n)) ?_
  intro z
  by_cases hp : 0 < z.val.im
  · exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl (hall z hp))
      (mul_nonneg (atom_nonneg _) (b01 hx n z).1)) (charge_lower rh hx n z)
  · simp [atom,hp,charge]

private theorem two_pieces (rh : RiemannHypothesis) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) {z w : NontrivialZero}
    (hp : 0 < z.val.im) (hq : 0 < w.val.im) (hne : w ≠ z) :
    piece x n z + piece x n w ≤ probe moment x n := by
  classical
  refine compareSum ((hasSum_ite_eq z (piece x n z)).add
    (hasSum_ite_eq w (piece x n w))) (bsum rh x n) ?_
  intro v
  by_cases hv : v = z
  · subst v
    simp only [if_true,if_neg hne.symm,add_zero]
    exact mul_le_mul_of_nonneg_right (atom_ge hp) (b01 hx n z).1
  · by_cases hw : v = w
    · subst v
      simp only [if_true,if_neg hne,zero_add]
      exact mul_le_mul_of_nonneg_right (atom_ge hq) (b01 hx n w).1
    · simp only [if_neg hv,if_neg hw,zero_add]
      exact mul_nonneg (atom_nonneg v) (b01 hx n v).1

private theorem heavy (rh : RiemannHypothesis) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) {z : NontrivialZero}
    (hp : 0 < z.val.im) (he : atom z = node z) :
    2 * (piece x n z * (probe moment x n - piece x n z)) ≤ energy moment (2 * n) := by
  classical
  let v := piece x n z
  let p := probe moment x n
  have h : 2 * (v * (p-v)) = (p-v)*v + v*(p-v) := by ring
  rw [h]
  refine compareSum ((((bsum rh x n).sub (hasSum_ite_eq z v)).mul_right v).add
    (hasSum_ite_eq z (v*(p-v)))) (energy_sum rh (2 * n)) ?_
  intro w
  by_cases hw : w = z
  · subst w
    have hval : atom z * bump x n z = v := by rw [he]; rfl
    simp only [if_true,hval,sub_self,zero_mul,zero_add]
    simpa only [hval] using charge_lower rh hx n z
  · simp only [if_neg hw,sub_zero,add_zero]
    by_cases hq : 0 < w.val.im
    · have hle : v ≤ p - piece x n w := le_sub_iff_add_le.mpr (two_pieces rh hx n hp hq hw)
      exact le_trans (mul_le_mul_of_nonneg_left hle
        (mul_nonneg (atom_nonneg w) (b01 hx n w).1)) (charge_lower rh hx n w)
    · simp [charge,atom,hq]

private theorem remove_one (rh : RiemannHypothesis) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) (z : NontrivialZero) (he : atom z = node z) :
    probe moment x (2 * n) - piece x (2 * n) z ≤ probe moment x n - piece x n z := by
  classical
  refine compareSum ((bsum rh x (2 * n)).sub (hasSum_ite_eq z (piece x (2 * n) z)))
    ((bsum rh x n).sub (hasSum_ite_eq z (piece x n z))) ?_
  intro w
  by_cases hw : w = z
  · subst w
    simp [he,piece]
  · simp only [if_neg hw,sub_zero]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (b0 hx w) (by linarith [sq_nonneg (node w-x)])
        (show n ≤ 2*n by omega)) (atom_nonneg _)

private theorem single_bound {x y a N : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hn : 2 ≤ N * x^2)
    (hb : a * (1 + N * (y-x)^2) ≤ 1) (hv : x < y*a) :
    x^2 ≤ y*a * (2*x - y*a^2) := by
  have hN : 0 < N := pos_of_mul_pos_left (by linarith : 0 < N*x^2) (sq_nonneg _)
  have hw : y*a^2 ≤ y*a := by
    nlinarith [mul_nonneg (show 0 ≤ y*a by positivity) (sub_nonneg.mpr ha1)]
  by_cases h : y*a^2 ≤ x
  · nlinarith [mul_le_mul_of_nonneg_left (show x ≤ 2*x-y*a^2 by linarith)
      (show 0 ≤ y*a by positivity)]
  let e := y*a^2-x
  have he : 0 < e := sub_pos.mpr (lt_of_not_ge h)
  have hed : e ≤ y-x := by unfold e; nlinarith
  have hd : 0 < y-x := he.trans_le hed
  have hsmall : y-x ≤ x/2 := by
    have hmul := mul_lt_mul_of_pos_right hv (show 0 < 1 + N*(y-x)^2 by positivity)
    have htop := mul_le_mul_of_nonneg_left hb hy.le
    have hh : N*x*(y-x) < 1 := by
      apply lt_of_mul_lt_mul_right _ hd.le
      nlinarith
    by_contra! hh'
    nlinarith [mul_le_mul_of_nonneg_left hh'.le (show 0 ≤ N*x by positivity)]
  have hsmall' : e ≤ x/2 := hed.trans hsmall
  have hrem : 1 ≤ N*(x^2-e^2) := by
    have he2 : e^2 ≤ x^2/4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left he2 hN.le]
  have hlo : (1+N*e^2) * (y*a^2) ≤ y*a := by
    have he2 := pow_le_pow_left₀ he.le hed 2
    have h1 : a*(1+N*e^2) ≤ 1 := le_trans
      (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left he2 hN.le)) ha) hb
    nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ y*a by positivity)]
  calc
    x^2 ≤ (1+N*e^2) * (x^2-e^2) := by
      nlinarith [mul_le_mul_of_nonneg_left hrem (sq_nonneg e)]
    _ = (1+N*e^2)*(y*a^2) * (2*x-y*a^2) := by unfold e; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hlo (by dsimp [e] at hsmall'; linarith)

private theorem decay {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (z : NontrivialZero) (n : ℕ) :
    bump x n z * (1 + (n : ℝ) * (node z-x)^2) ≤ 1 := by
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ (node z-x)^2 by
    linarith [sq_nonneg (node z-x)]) n
  refine le_trans (mul_le_mul_of_nonneg_left h (b01 hx n z).1) ?_
  unfold bump
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg (b0 hx z) (by positivity))
    (by nlinarith [sq_nonneg ((node z-x)^2)])

/-- An explicit successful order for the original strict polynomial
test, with one scalar condition and no minimum spacing parameter. -/
theorem strict_same_order (rh : RiemannHypothesis) {T : ℝ} (hT : 0 ≤ T)
    {n : ℕ} (hn : 2 ≤ (n : ℝ) * point T ^ 2)
    (he : energy moment (2 * n) < 2 * point T ^ 2) :
    ∀ x ∈ Set.Icc (point T) 1, probe moment x (2 * n) < 2*x := by
  intro x hx
  have hxp := (point_pos T).trans_le hx.1
  have hi : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hxp.le,hx.2⟩
  have hx2 := pow_le_pow_left₀ (point_pos T).le hx.1 2
  have hxN := hn.trans (mul_le_mul_of_nonneg_left hx2 (Nat.cast_nonneg n))
  have hxE : energy moment (2 * n) < 2*x^2 := lt_of_lt_of_le he (by linarith)
  by_contra! h
  by_cases hall : ∀ z : NontrivialZero, 0 < z.val.im → piece x n z ≤ x
  · have hle := light rh hi n hall
    have hv := h.trans (probe_antitone rh hi (show n ≤ 2*n by omega))
    nlinarith [mul_nonneg (sub_nonneg.mpr hv)
      (show 0 ≤ probe moment x n + x by linarith)]
  push Not at hall
  obtain ⟨z,hp,hv⟩ := hall
  have hb := b01 hi n z
  have hzp : 0 < node z := point_pos _
  have hz : x < node z := hv.trans_le (mul_le_of_le_one_right hzp.le hb.2)
  have hu : z.val ∈ cutoff T := mem_cutoff.mpr ⟨z.property,hp,
    (point_iff hT hp).mp (hx.1.trans hz.le)⟩
  have hs : zeroMult z.val = 1 := by
    by_contra hm
    exact he.not_ge (multiple_floor rh hT hu hm (2 * n))
  have hat : atom z = node z := by simp [atom,node,hp,hs]
  have hv2 : x^2 ≤ piece x n z * (2*x - piece x (2 * n) z) := by
    unfold piece
    rw [bdouble]
    exact single_bound hxp hzp hb.1 hb.2 hxN (decay hi z n) hv
  have hr := remove_one rh hi n z hat
  have hsmall := hv2.trans (mul_le_mul_of_nonneg_left
    (le_trans (sub_le_sub h le_rfl) hr) (hxp.trans hv).le)
  linarith [heavy rh hi n hp hat]

/-- info: 'RiemannResearch.Analysis.HankelWindow.strict_same_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms strict_same_order

end RiemannResearch.Analysis.HankelWindow
