import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Finite energy of the enlarged wheel

Source: DirichletTernaryTest.md §3. The support is signed. The term
at frequency -1 is the self-pair of the trivial-zero correction.
-/
noncomputable section
open Finset
namespace RiemannResearch.Analysis.SignedWheelEnergy
variable {h : ℕ} [NeZero h]

def mode (k : ℤ) (a : ZMod h) : ℂ := ZMod.stdAddChar (a * (k : ZMod h))

lemma mode_add (k l : ℤ) (a : ZMod h) :
    mode (k + l) a = mode k a * mode l a := by
  simp only [mode, Int.cast_add, mul_add, AddChar.map_add_eq_mul]

lemma zero_mode (J : Finset (ZMod h)) (r : ZMod h)
    (ht : ∀ a ∈ J, a + r ∈ J) (k : ℤ) (hk : mode k r ≠ 1) :
    ∑ a ∈ J, mode k a = 0 := by
  have he : ∑ a ∈ J, mode k (a + r) = ∑ a ∈ J, mode k a := by
    have hs : J.image (fun a => a + r) = J := by
      refine eq_of_subset_of_card_le ?_ ?_
      · intro b hb
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
        exact ht a ha
      · rw [card_image_of_injective _ (add_left_injective r)]
    conv => rhs; rw [← hs, sum_image (add_left_injective r).injOn]
  have hm : (∑ a ∈ J, mode k a) * (mode k r - 1) = 0 := by
    rw [mul_sub, mul_one, sum_mul, ← he]
    simp only [mode, add_mul, AddChar.map_add_eq_mul, sub_self]
  exact (mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr hk)

def wave (S : Finset ℤ) (b : ℤ → ℝ) (a : ZMod h) : ℂ :=
  -(∑ n ∈ S, (b n : ℂ) * mode n a) / 2

def score (J : Finset (ZMod h)) (D : ZMod h → ℂ) : ℝ :=
  (2 * (∑ a ∈ J, mode 2 a * D a ^ 2) / (J.card : ℂ)).re

def pair (S : Finset ℤ) (b : ℤ → ℝ) (n : ℤ) : ℝ :=
  if -2 - n ∈ S then b n * b (-2 - n) else 0

theorem expansion (S : Finset ℤ) (b : ℤ → ℝ) (a : ZMod h) :
    mode 2 a * wave S b a ^ 2 =
      ∑ n ∈ S, ∑ m ∈ S, ((b n * b m : ℝ) : ℂ) / 4 * mode (2 + n + m) a := by
  rw [wave, div_pow, neg_sq, sq, ← mul_div_assoc]
  simp only [sum_mul, mul_sum, sum_div, mode_add, Complex.ofReal_mul]
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro m _
  ring

theorem read_mode (S : Finset ℤ) (b : ℤ → ℝ) (J : Finset (ZMod h))
    (cancel : ∀ n ∈ S, ∀ m ∈ S, 2 + n + m ≠ 0 → ∑ a ∈ J, mode (2 + n + m) a = 0)
    (n : ℤ) (hn : n ∈ S) :
    (∑ m ∈ S, ∑ a ∈ J, ((b n * b m : ℝ) : ℂ) / 4 * mode (2 + n + m) a) =
      (J.card : ℂ) * (pair S b n : ℂ) / 4 := by
  by_cases he : -2 - n ∈ S
  · rw [sum_eq_single_of_mem (-2 - n) he]
    · rw [pair, if_pos he, show (2+n+(-2 - n) : ℤ) = 0 by ring]
      simp [mode, nsmul_eq_mul]
      ring
    · intro m hm hne
      rw [← mul_sum, cancel n hn m hm (by omega), mul_zero]
  · rw [pair, if_neg he, Complex.ofReal_zero, mul_zero, zero_div]
    apply sum_eq_zero
    intro m hm
    have hne : m ≠ -2 - n := by rintro rfl; exact he hm
    rw [← mul_sum, cancel n hn m hm (by omega), mul_zero]

theorem evaluate (S : Finset ℤ) (b : ℤ → ℝ) (J : Finset (ZMod h)) (hJ : J.Nonempty)
    (cancel : ∀ n ∈ S, ∀ m ∈ S, 2 + n + m ≠ 0 → ∑ a ∈ J, mode (2 + n + m) a = 0) :
    score J (wave S b) = (∑ n ∈ S, pair S b n) / 2 := by
  have hj : (J.card : ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr hJ).ne'
  have he : (∑ a ∈ J, mode 2 a * wave S b a ^ 2) =
      (J.card : ℂ) * ((∑ n ∈ S, pair S b n : ℝ) : ℂ) / 4 := by
    simp only [expansion, Complex.ofReal_sum, mul_sum, sum_div]
    rw [sum_comm]
    apply sum_congr rfl
    intro n hn
    rw [sum_comm]
    exact read_mode S b J cancel n hn
  rw [score, he, show 2 * ((J.card : ℂ) * ((∑ n ∈ S, pair S b n : ℝ) : ℂ) / 4) /
    (J.card : ℂ) = (((∑ n ∈ S, pair S b n) / 2 : ℝ) : ℂ) by push_cast; field_simp; ring]
  exact Complex.ofReal_re _

theorem separate (S : Finset ℤ) (b : ℤ → ℝ) (J : Finset (ZMod h)) (hJ : J.Nonempty)
    (cancel : ∀ n ∈ S, ∀ m ∈ S, 2 + n + m ≠ 0 → ∑ a ∈ J, mode (2 + n + m) a = 0)
    (hs : -1 ∈ S) :
    score J (wave S b) = b (-1)^2 / 2 + (∑ n ∈ S.erase (-1), pair S b n) / 2 := by
  rw [evaluate S b J hJ cancel, ← add_sum_erase S (pair S b) hs, add_div]
  simp [pair, hs, sq]

theorem excess_iff (S : Finset ℤ) (b : ℤ → ℝ) (J : Finset (ZMod h)) (hJ : J.Nonempty)
    (cancel : ∀ n ∈ S, ∀ m ∈ S, 2 + n + m ≠ 0 → ∑ a ∈ J, mode (2 + n + m) a = 0)
    (hs : -1 ∈ S) (hb : ∀ n ∈ S, 0 < b n) :
    b (-1)^2 / 2 < score J (wave S b) ↔
      ∃ n ∈ S, n ≠ -1 ∧ -2 - n ∈ S := by
  rw [separate S b J hJ cancel hs, lt_add_iff_pos_right]
  constructor
  · intro hp
    by_contra hn
    have hzero : ∑ n ∈ S.erase (-1), pair S b n = 0 := by
      apply sum_eq_zero
      intro n hmem
      obtain ⟨hne, hnn⟩ := mem_erase.mp hmem
      exact if_neg (fun hw => hn ⟨n,hnn,hne,hw⟩)
    rw [hzero, zero_div] at hp
    exact lt_irrefl _ hp
  · rintro ⟨n,hn,hne,hw⟩
    apply div_pos _ (by norm_num)
    apply sum_pos'
    · intro m hm
      unfold pair
      split
      · next hk => exact (mul_pos (hb m (mem_erase.mp hm).2) (hb _ hk)).le
      · exact le_rfl
    · refine ⟨n, mem_erase.mpr ⟨hne, hn⟩, ?_⟩
      rw [pair, if_pos hw]
      exact mul_pos (hb n hn) (hb _ hw)

open scoped Classical in
def units (h : ℕ) [NeZero h] : Finset (ZMod h) := univ.filter fun a => IsUnit a

lemma units_nonempty : (units h).Nonempty := by
  exact ⟨1, mem_filter.mpr ⟨mem_univ _, isUnit_one⟩⟩

lemma square_cancel {R : ℕ} (hh : R ^ 2 = h) (k : ℤ) (hk : k ≠ 0) (hl : k.natAbs < R) :
    ∑ a ∈ units h, mode k a = 0 := by
  apply zero_mode (units h) (R : ZMod h)
  · intro a ha
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    obtain ⟨u, rfl⟩ := (mem_filter.mp ha).2
    have hn : IsNilpotent ((↑(u⁻¹) : ZMod h) * R) := by
      refine ⟨2, ?_⟩
      rw [mul_pow, ← Nat.cast_pow, hh, ZMod.natCast_self, mul_zero]
    simpa only [mul_add, mul_one, ← mul_assoc, Units.mul_inv, one_mul] using
      u.isUnit.mul hn.isUnit_one_add
  · intro he
    have hz : (R : ZMod h) * (k : ZMod h) = 0 := by
      apply ZMod.injective_stdAddChar
      simpa [mode] using he
    have hd : (h : ℤ) ∣ (R : ℤ) * k := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact hz
    rw [← hh, Nat.cast_pow, sq] at hd
    have hr : (R : ℤ) ≠ 0 := by omega
    obtain ⟨w, hw⟩ := hd
    rw [mul_assoc] at hw
    have hd' : (R : ℤ) ∣ k := ⟨w, mul_left_cancel₀ hr hw⟩
    exact hk (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd'
      (by simpa using hl))

theorem square_energy {R : ℕ} (hh : R ^ 2 = h)
    (S : Finset ℤ) (b : ℤ → ℝ) (hs : -1 ∈ S)
    (hl : ∀ n ∈ S, ∀ m ∈ S, (2 + n + m).natAbs < R) :
    score (units h) (wave S b) =
      b (-1)^2 / 2 + (∑ n ∈ S.erase (-1), pair S b n) / 2 :=
  separate S b (units h) units_nonempty
    (fun n hn m hm hk => square_cancel hh _ hk (hl n hn m hm)) hs

theorem square_excess {R : ℕ} (hh : R ^ 2 = h)
    (S : Finset ℤ) (b : ℤ → ℝ) (P : Finset ℕ)
    (hs : ∀ n : ℤ, n ∈ S ↔ n.natAbs = 1 ∨ n.natAbs ∈ P)
    (hp : ∀ n ∈ P, 3 < n) (hb : ∀ n ∈ S, 0 < b n)
    (hl : ∀ n ∈ S, ∀ m ∈ S, (2 + n + m).natAbs < R) :
    b (-1)^2 / 2 < score (units h) (wave S b) ↔ ∃ p ∈ P, p + 2 ∈ P := by
  have h1 : -1 ∈ S := (hs _).mpr (Or.inl rfl)
  rw [excess_iff S b (units h) units_nonempty
    (fun n hn m hm hk => square_cancel hh _ hk (hl n hn m hm)) h1 hb]
  have step (n : ℤ) (hn : n ∈ S) (hm : -2 - n ∈ S) (h0 : 0 ≤ n) :
      ∃ p ∈ P, p + 2 ∈ P := by
    have hq := ((hs _).mp hm).resolve_left (by omega)
    have ht := hp _ hq
    have hpp := ((hs _).mp hn).resolve_left (by omega)
    exact ⟨n.natAbs, hpp, (show (-2 - n).natAbs = n.natAbs + 2 by omega) ▸ hq⟩
  constructor
  · rintro ⟨n,hn,hne,hm⟩
    by_cases h0 : 0 ≤ n
    · exact step n hn hm h0
    · exact step (-2 - n) hm (by rwa [show -2 - (-2 - n) = n by ring]) (by omega)
  · rintro ⟨p,hp1,hp2⟩
    refine ⟨p, (hs _).mpr (Or.inr ?_), by omega, (hs _).mpr (Or.inr ?_)⟩
    · simpa using hp1
    · rwa [show (-2 - (p : ℤ)).natAbs = p + 2 by omega]

theorem square_positive {R : ℕ} (hh : R ^ 2 = h)
    (S : Finset ℤ) (b : ℤ → ℝ) (hs : -1 ∈ S) (hb : ∀ n ∈ S, 0 < b n)
    (hl : ∀ n ∈ S, ∀ m ∈ S, (2 + n + m).natAbs < R) :
    0 < score (units h) (wave S b) := by
  rw [square_energy hh S b hs hl]
  apply add_pos_of_pos_of_nonneg (div_pos (pow_pos (hb _ hs) _) (by norm_num))
  apply div_nonneg _ (by norm_num)
  apply sum_nonneg
  intro m hm
  unfold pair
  split
  · next hk => exact (mul_pos (hb m (mem_erase.mp hm).2) (hb _ hk)).le
  · exact le_rfl

end RiemannResearch.Analysis.SignedWheelEnergy
