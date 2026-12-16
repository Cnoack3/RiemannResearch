import RiemannResearch.Analysis.RunOrbitPair
import RiemannResearch.Analysis.RunOrbitSmall
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Half-step cosine waves and the exact periodic alternative

Source: user-provided orbit problem. For rational angles the product
of the two reduced denominators suffices. The last incomplete period
is retained, including its starting phase.
-/

noncomputable section
open Filter
namespace RiemannResearch.Analysis.PrimeRuns.Orbit

def pairWave (a b θ φ : ℝ) (r : ℕ) : ℝ :=
  2 * a * Real.cos (((r : ℝ)+1/2)*θ) + 2 * b * Real.cos (((r : ℝ)+1/2)*φ)

private theorem phase_re (a θ : ℝ) (r n : ℕ) :
    2 * (((a : ℂ) * rot (((r : ℝ)+1/2)*θ)) * rot θ ^ n).re =
      2 * a * Real.cos ((((r+n : ℕ):ℝ)+1/2)*θ) := by
  rw [rot_pow,mul_assoc]
  have he : rot (((r : ℝ)+1/2)*θ) * rot ((n : ℝ)*θ) =
      rot ((((r+n : ℕ):ℝ)+1/2)*θ) := by
    unfold rot
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he]
  simp [rot,Complex.exp_re,Complex.mul_re,Complex.mul_im,mul_assoc]

theorem pairWave_small {a b θ φ : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b)
    (hirr : Irrational (θ / (2 * Real.pi)) ∨ Irrational (φ / (2 * Real.pi))) :
    Rare (fun t r n => |pairWave a b θ φ (r + n)| < t) := by
  let A := fun r : ℕ => (a : ℂ) * rot (((r : ℝ)+1/2)*θ)
  let B := fun r : ℕ => (b : ℂ) * rot (((r : ℝ)+1/2)*φ)
  have hA (r : ℕ) : ‖A r‖ = a := by
    simp [A,rot_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  have hB (r : ℕ) : ‖B r‖ = b := by
    simp [B,rot_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb]
  simpa only [A,B,phase_re,pairWave] using small_pair A B hA hB ha hb hne hirr

private theorem rational_cos {θ : ℝ} {p : ℚ} (hp : θ / (2 * Real.pi) = (p : ℝ)) :
    Function.Periodic (fun r : ℕ => Real.cos (((r : ℝ)+1/2)*θ)) p.den := by
  have hpos : (0 : ℝ) < p.den := by exact_mod_cast p.den_pos
  rw [Rat.cast_def,div_eq_div_iff (by positivity) hpos.ne'] at hp
  intro r
  push_cast
  rw [show ((r : ℝ)+p.den+1/2)*θ = ((r : ℝ)+1/2)*θ + p.num * (2 * Real.pi)
    by linarith only [hp],Real.cos_add_int_mul_two_pi]

theorem pairWave_periodic {θ φ : ℝ} {p q : ℚ}
    (hp : θ / (2 * Real.pi) = (p : ℝ)) (hq : φ / (2 * Real.pi) = (q : ℝ)) (a b : ℝ) :
    Function.Periodic (pairWave a b θ φ) (p.den*q.den) := by
  have h₁ : Function.Periodic (fun r : ℕ => Real.cos (((r : ℝ)+1/2)*θ)) (p.den*q.den) := by
    simpa only [Nat.cast_id,mul_comm q.den] using (rational_cos hp).nat_mul q.den
  have h₂ : Function.Periodic (fun r : ℕ => Real.cos (((r : ℝ)+1/2)*φ)) (p.den*q.den) := by
    simpa only [Nat.cast_id] using (rational_cos hq).nat_mul p.den
  intro r
  unfold pairWave
  exact congrArg₂ (· + ·) (congrArg (fun u => 2 * a * u) (h₁ r))
    (congrArg (fun u => 2 * b * u) (h₂ r))

theorem finite_gap {f : ℕ → ℝ} {m : ℕ} (hm : 0 < m) (hf : Function.Periodic f m) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℕ, |f r| < ε ↔ f r = 0 := by
  let g := fun i => if f i = 0 then (1 : ℝ) else |f i|
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image (Finset.range m) g
    ⟨0,Finset.mem_range.mpr hm⟩
  have hp : 0 < g i := by
    unfold g
    split
    · exact one_pos
    · exact abs_pos.mpr (by assumption)
  refine ⟨g i,hp,fun r => ⟨fun h => ?_,fun h => by rwa [h,abs_zero]⟩⟩
  by_contra hne
  have hl := hi (r%m) (Finset.mem_range.mpr (Nat.mod_lt r hm))
  unfold g at hl
  rw [hf.map_mod_nat,if_neg hne] at hl
  exact h.not_ge hl

def zeros (f : ℕ → ℝ) (r K : ℕ) : ℕ :=
  ((Finset.range K).filter fun n => f (r + n) = 0).card

theorem zeros_add (f : ℕ → ℝ) (r k l : ℕ) :
    zeros f r (k+l) = zeros f r k + zeros f (r+k) l := by
  simp only [zeros,Finset.card_filter,Finset.sum_range_add,add_assoc]

theorem zeros_period {f : ℕ → ℝ} {m : ℕ} (hf : Function.Periodic f m) (r : ℕ) :
    zeros f r m = zeros f 0 m := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have h := zeros_add f r m 1
    rw [add_comm m 1,zeros_add f r 1 m,ih] at h
    have he : zeros f (r+m) 1 = zeros f r 1 := by
      simp only [zeros,Finset.card_filter,Finset.range_one,Finset.sum_singleton,
        Nat.add_zero,hf r]
    rw [he,add_comm (zeros f 0 m)] at h
    exact Nat.add_left_cancel h

theorem zeros_exact {f : ℕ → ℝ} {m : ℕ} (hf : Function.Periodic f m) (r K : ℕ) :
    zeros f r K = K / m * zeros f 0 m + zeros f r (K%m) := by
  have h (q s : ℕ) : zeros f r (s+m * q) = q * zeros f 0 m + zeros f r s := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ,← add_assoc,zeros_add,ih,zeros_period hf (r + (s + m * q)),Nat.succ_mul]
      omega
  exact (congrArg (zeros f r) (Nat.mod_add_div K m)).symm.trans (h _ _)

#print axioms pairWave_small
#print axioms pairWave_periodic
#print axioms finite_gap
#print axioms zeros_exact
end RiemannResearch.Analysis.PrimeRuns.Orbit
