import RiemannResearch.Analysis.TernarySignedEnergy
import RiemannResearch.Analysis.ParetoCharacterTrace
import RiemannResearch.Analysis.ParetoJointPhase
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Reading an individual pair by polarization

Source: TP-06 signed Gauss sector question. Each input to the readout
is a full character vector. The arithmetic sampling hypothesis for a
zero transform is kept separate from the finite identity.
-/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace RiemannResearch.Analysis.TernaryPairReadout
open ParetoCharacterTrace ParetoJointPhase TernarySignedEnergy
variable {h : ℕ} [NeZero h]

def atom (n : ZMod h) (x : ℝ) (χ : Char h) : ℂ := χ n * (x : ℂ)

def evenWave (a n : ZMod h) : ℂ := (ζ (a*n) + ζ (-(a*n))) / 2

lemma even_atom {a n : ZMod h} (ha : IsUnit a) (hn : IsUnit n) (x : ℝ) :
    sector (atom n x) 1 a / (h.totient : ℂ) = evenWave a n * x := by
  have hr (b : ZMod h) (hb : IsUnit b) :
      row (atom n x) b = (h.totient : ℂ) * ζ (b*n) * x := by
    obtain ⟨b, rfl⟩ := hb
    rw [← recover b hn, row, row, sum_mul]
    exact sum_congr rfl (fun χ _ => (mul_assoc _ _ _).symm)
  have ht : (h.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos h)).ne'
  rw [parity_projection, hr a ha, hr (-a) ha.neg, neg_mul, evenWave]
  field_simp

lemma projected_wave {a n r : ZMod h} (hr : r ≠ 0) (h3 : r + r + r = 0)
    (hn : r * n = -r) :
    projected (ζ r) (evenWave a n) (evenWave (a + r) n) (evenWave (a + r + r) n) =
      ζ (a*n) / 2 := by
  have hs := (root_data hr h3).1
  have hp := (root_data hr h3).2
  have hz : ζ (-r) = conj (ζ r) := (add_conj r).symm
  have h1 : (a + r)*n = a*n + -r := by rw [add_mul, hn]
  have h2 : (a + r + r)*n = a*n + r := by
    rw [add_mul, h1, hn, add_assoc, ← neg_add, eq_neg_of_add_eq_zero_left h3, neg_neg]
  have hc : -(a*n + -r) = -(a*n) + r := by simp [add_comm]
  have hd : -(a*n + r) = -(a*n) + -r := by simp [add_comm]
  have hadd (b c : ZMod h) : ζ (b+c) = ζ b * ζ c := AddChar.map_add_eq_mul _ _ _
  simp only [projected, evenWave, h1, h2, hc, hd, hadd, hz]
  have hz2 : ζ r ^ 2 + conj (ζ r) ^ 2 = -1 := by
    linear_combination (ζ r + conj (ζ r) - 1) * hs - 2 * hp
  linear_combination (ζ (a*n) / 3) * hp + (ζ (-(a*n)) / 6) * hz2

lemma wave_neg (a n : ZMod h) : evenWave a (-n) = evenWave a n := by
  rw [evenWave, evenWave, mul_neg, neg_neg, add_comm]

lemma atom_amp {a n r : ZMod h} (ha : IsUnit a) (hb : IsUnit (a + r))
    (hc : IsUnit (a + r + r)) (hr : r ≠ 0) (h3 : r + r + r = 0)
    (hn : IsUnit n) (hm : r * n = -r) (x : ℝ) :
    amp a r (atom n x) = ζ (a*n) / 2 * x := by
  rw [amp, even_atom ha hn, even_atom hb hn, even_atom hc hn,
    ← projected_wave hr h3 hm]
  unfold projected
  ring

lemma amp_neg (a r n : ZMod h) (ha : IsUnit a) (hb : IsUnit (a + r))
    (hc : IsUnit (a + r + r)) (hn : IsUnit n) (x : ℝ) :
    amp a r (atom (-n) x) = amp a r (atom n x) := by
  rw [amp, amp, even_atom ha hn.neg, even_atom hb hn.neg, even_atom hc hn.neg,
    even_atom ha hn, even_atom hb hn, even_atom hc hn, wave_neg, wave_neg, wave_neg]

theorem exact_pair {a n r : ZMod h} (ha : IsUnit a) (hb : IsUnit (a + r))
    (hc : IsUnit (a + r + r)) (hr : r ≠ 0) (h3 : r + r + r = 0)
    (hn : IsUnit n) (hn' : IsUnit (n + 2)) (hm : r * n = -r) (x y : ℝ) :
    paired (ζ a) (amp a r (atom n x)) (amp a r (atom (n + 2) y)) = x*y := by
  have hm' : r * (-(n + 2)) = -r := by
    rw [mul_neg, mul_add, hm, mul_two, ← add_assoc, neg_add_cancel, zero_add]
  have hv : ζ a ^ 2 * ζ (a*n) * ζ (a*(-(n + 2))) = 1 := by
    unfold ζ
    rw [sq, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
      show a+a+a*n+a*(-(n + 2)) = 0 by ring]
    simp
  rw [paired_eq, atom_amp ha hb hc hr h3 hn hm,
    ← amp_neg a r (n + 2) ha hb hc hn', atom_amp ha hb hc hr h3 hn'.neg hm']
  rw [show ζ a ^ 2 * (ζ (a*n) / 2 * x) * (ζ (a*(-(n + 2))) / 2 * y) =
      ((x*y/4 : ℝ) : ℂ) by
        push_cast
        linear_combination ((x:ℂ) * y / 4) * hv, Complex.ofReal_re]
  ring

omit [NeZero h] in
theorem weight_two {r : ZMod h} {n : ℕ} (hr : r + r + r = 0) (hn : 3 ∣ n + 1) :
    r*(n : ZMod h) = -r := by
  obtain ⟨k, hk⟩ := hn
  have hv : (n : ZMod h) + 1 = 3 * (k : ZMod h) := by
    simpa using congrArg (fun t : ℕ => (t : ZMod h)) hk
  apply eq_neg_of_add_eq_zero_left
  have hz : r * 3 = 0 := by
    linear_combination hr
  calc
    r*(n : ZMod h)+r = r*((n : ZMod h)+1) := by ring
    _ = 0 := by rw [hv, ← mul_assoc, hz, zero_mul]

end RiemannResearch.Analysis.TernaryPairReadout
