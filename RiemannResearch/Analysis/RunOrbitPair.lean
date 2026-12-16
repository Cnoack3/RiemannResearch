import RiemannResearch.Analysis.RunOrbitSmall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unequal amplitudes on a two-frequency orbit

Source: user-provided argument about noncancellation on every connected
component. We work with powers of the two rotations. An irrational
character and its conjugate cannot coincide at a positive power. At most
one orientation of the second character can therefore join the first.
-/

noncomputable section
open Filter
open scoped ComplexConjugate
namespace RiemannResearch.Analysis.PrimeRuns.Orbit
variable {X : Type*}

def Separated (z w : ℂ) : Prop := ∀ d : ℕ, 0 < d → z ^ d ≠ w ^ d

private theorem oriented (z w : ℂ) (A B : X → ℂ) {a b : ℝ}
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (ha : ∀ x, ‖A x‖ = a) (hb : ∀ x, ‖B x‖ = b)
    (ha' : 0 < a) (hne : a ≠ b) (hzz : Separated z (conj z))
    (hzw : Separated z (conj w)) :
    Rare (fun t x n => |2 * (A x * z ^ n).re + 2 * (B x * w ^ n).re| < t) := by
  let q := fun i : ℕ => if i = 0 then conj z else if i = 1 then conj w else w
  let c := fun (i : ℕ) (x : X) => if i = 0 then conj (A x) else
    if i = 1 then conj (B x) else B x
  have hq (i : ℕ) : ‖q i‖ = 1 := by
    dsimp only [q]
    split_ifs <;> simp [hz,hw]
  have hid (x : X) (n : ℕ) :
      ‖A x * z ^ n + B x * w ^ n + (conj (A x) * conj z ^ n + conj (B x) * conj w ^ n)‖ =
        |2 * (A x * z ^ n).re + 2 * (B x * w ^ n).re| := by
    rw [← map_pow,← map_mul,← map_pow,← map_mul,
      add_add_add_comm,Complex.add_conj,Complex.add_conj,← Complex.ofReal_add,
      Complex.norm_real,Real.norm_eq_abs]
  by_cases hs : Separated z w
  · have hsep : ∀ i ∈ ({0,1,2} : Finset ℕ), Separated z (q i) := by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact hzz
      · exact hzw
      · exact hs
    have hr := small_power_sum {0,1,2} q c (z := z) (m := 1) one_pos
      (fun i _ => hq i) hsep (fun x n => A x * z ^ n)
      (fun _ _ _ _ => by rw [pow_add,mul_assoc])
      ⟨a,ha',fun x n => by simp [norm_pow,ha,hz]⟩
    refine hr.mono ?_
    intro t _ x n h
    rw [← hid x n] at h
    simpa [q,c,add_assoc,add_left_comm,add_comm] using h
  · unfold Separated at hs
    push Not at hs
    obtain ⟨m,hm,he⟩ := hs
    let p := fun (x : X) (n : ℕ) => A x * z ^ n + B x * w ^ n
    have hstep (x : X) (n d : ℕ) (hd : m ∣ d) : p x (n+d) = p x n * z ^ d := by
      have hd' : z ^ d = w ^ d := by
        obtain ⟨k,rfl⟩ := hd
        rw [pow_mul,he,pow_mul]
      unfold p
      rw [pow_add,pow_add,← hd',add_mul,mul_assoc,mul_assoc]
    have hmin (x : X) (n : ℕ) : |a-b| ≤ ‖p x n‖ := by
      have h := abs_norm_sub_norm_le (A x * z ^ n) (-(B x * w ^ n))
      rw [norm_neg,norm_mul,norm_mul,norm_pow,norm_pow,hz,hw,one_pow,
        mul_one,mul_one,ha,hb,sub_neg_eq_add] at h
      exact h
    have hsep : ∀ i ∈ ({0,1} : Finset ℕ), Separated z (q i) := by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact hzz
      · exact hzw
    have hr := small_power_sum {0,1} q c hm (fun i _ => hq i)
      hsep p hstep ⟨|a-b|,abs_pos.mpr (sub_ne_zero.mpr hne),hmin⟩
    refine hr.mono ?_
    intro t _ x n h
    rw [← hid x n] at h
    simpa [p,q,c] using h

theorem small_pair_left (z w : ℂ) (A B : X → ℂ) {a b : ℝ}
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (ha : ∀ x, ‖A x‖ = a) (hb : ∀ x, ‖B x‖ = b)
    (ha' : 0 < a) (hne : a ≠ b) (hzz : Separated z (conj z)) :
    Rare (fun t x n => |2 * (A x * z ^ n).re + 2 * (B x * w ^ n).re| < t) := by
  by_cases h : Separated z (conj w)
  · exact oriented z w A B hz hw ha hb ha' hne hzz h
  unfold Separated at h
  push Not at h
  obtain ⟨m,hm,he⟩ := h
  have hsep : Separated z w := by
    intro d hd e
    apply hzz (d*m) (Nat.mul_pos hd hm)
    have h₁ : z ^ (d*m) = w ^ (d*m) := by rw [pow_mul,e,pow_mul]
    have h₂ : z ^ (d*m) = conj w ^ (d*m) := by rw [mul_comm,pow_mul,he,pow_mul]
    rw [h₂,← map_pow,← h₁,map_pow]
  have hr := oriented z (conj w) A (fun x => conj (B x)) hz
    (by rwa [Complex.norm_conj]) ha (fun x => by simp [hb]) ha' hne hzz
    (by simpa using hsep)
  refine hr.mono ?_
  intro t _ x n h
  rw [← map_pow,← map_mul,Complex.conj_re]
  exact h

def rot (θ : ℝ) := Complex.exp ((θ : ℂ) * Complex.I)

theorem rot_norm (θ : ℝ) : ‖rot θ‖ = 1 := by
  simp [rot,Complex.norm_exp,Complex.mul_re]

theorem rot_pow (θ : ℝ) (n : ℕ) : rot θ ^ n = rot (n * θ) := by
  unfold rot
  rw [← Complex.exp_nat_mul]
  push_cast
  rw [mul_assoc]

theorem rot_irrational {θ : ℝ} (h : Irrational (θ / (2 * Real.pi))) :
    Separated (rot θ) (conj (rot θ)) := by
  intro d hd he
  rw [← map_pow,rot_pow] at he
  have him : Real.sin (d * θ) = -Real.sin (d * θ) := by
    simpa [rot,Complex.exp_im,Complex.mul_re,Complex.mul_im] using congrArg Complex.im he
  obtain ⟨n,hn⟩ := Real.sin_eq_zero_iff.mp
    (show Real.sin (d * θ) = 0 by linarith)
  apply h.ne_rational n (2 * (d : ℤ))
  push_cast
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linarith only [hn]

theorem small_pair {θ φ a b : ℝ} (A B : X → ℂ)
    (ha : ∀ x, ‖A x‖ = a) (hb : ∀ x, ‖B x‖ = b)
    (ha' : 0 < a) (hb' : 0 < b) (hne : a ≠ b)
    (hirr : Irrational (θ / (2 * Real.pi)) ∨ Irrational (φ / (2 * Real.pi))) :
    Rare (fun t x n => |2 * (A x * rot θ ^ n).re + 2 * (B x * rot φ ^ n).re| < t) := by
  rcases hirr with h | h
  · exact small_pair_left _ _ A B (rot_norm θ) (rot_norm φ) ha hb ha' hne (rot_irrational h)
  · simpa only [add_comm] using
      small_pair_left _ _ B A (rot_norm φ) (rot_norm θ) hb ha hb' hne.symm (rot_irrational h)

#print axioms small_pair
end RiemannResearch.Analysis.PrimeRuns.Orbit
