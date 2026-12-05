import RiemannResearch.Analysis.PrimeTupleCountLaws

/-! # Integer-anchor voids and the forward gap at a prime

The finite difference in window length counts prime-rooted gaps. Both
boundary indicators are retained, including gaps that cross the sample cutoff.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical
namespace RiemannResearch.Analysis.PrimeGapVoid
open PrimeTupleCountLaws LogarithmicPrimePairs

def emptyAt (n h : ℕ) : ℝ := if (shifts n h).card = 0 then 1 else 0
def voidCount (X h : ℕ) := ∑ n ∈ Ioc 0 X, emptyAt n h
def primeStarts (X : ℕ) := (Ioc 0 X).filter Nat.Prime
def gapCount (X h : ℕ) := ∑ p ∈ primeStarts X, emptyAt p h

theorem void_frequency (X h : ℕ) : countMass (Ioc 0 X) (fun _ => h) 0 = voidCount X h / X := by
  simp only [countMass,average,voidCount,emptyAt,Nat.card_Ioc,Nat.sub_zero]

theorem emptyAt_eq_gap (n h : ℕ) : emptyAt n h = if h < nextPrimeGap n then 1 else 0 := by
  simp only [emptyAt, shifts_empty_iff_gap]

private theorem empty_step (n h : ℕ) : (shifts n (h+1)).card = 0 ↔
    ¬ (n+1).Prime ∧ (shifts (n+1) h).card = 0 := by
  simp only [card_eq_zero,eq_empty_iff_forall_notMem]
  constructor
  · intro hem
    refine ⟨fun hp => hem 1 (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by decide,by omega⟩,hp⟩),?_⟩
    intro d hd
    obtain ⟨hi,hp⟩ := mem_filter.mp hd
    have := (mem_Ioc.mp hi).2
    exact hem (d+1) (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,by rw [show n+(d+1) = n+1+d by omega]; exact hp⟩)
  · rintro ⟨hn,hem⟩ d hd
    obtain ⟨hi,hp⟩ := mem_filter.mp hd
    obtain ⟨hpos,hle⟩ := mem_Ioc.mp hi
    cases d with
    | zero => omega
    | succ d =>
      cases d with
      | zero => exact hn hp
      | succ d =>
        exact hem (d+1) (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,
          by rw [show n+1+(d+1) = n+(d+1+1) by omega]; exact hp⟩)

theorem void_difference (X h : ℕ) :
    voidCount X h - voidCount X (h+1) =
      gapCount X h + emptyAt 0 (h+1) - emptyAt X (h+1) := by
  have step (n : ℕ) : emptyAt (n+1) h - emptyAt n (h+1) =
      if (n+1).Prime then emptyAt (n+1) h else 0 := by
    simp only [emptyAt,empty_step]
    split_ifs <;> simp_all
  have I (f : ℕ → ℝ) (k : ℕ) : (∑ i ∈ Ioc 0 k, f i) = ∑ i ∈ range k, f (i+1) := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_Ioc_succ_top (Nat.zero_le k),sum_range_succ,ih]
  have h1 : (∑ n ∈ range X, (emptyAt (n+1) h - emptyAt n (h+1))) =
      ∑ n ∈ range X, if (n+1).Prime then emptyAt (n+1) h else 0 :=
    sum_congr rfl fun n _ => step n
  rw [sum_sub_distrib, ← I (fun n => emptyAt n h) X] at h1
  have h2 := sum_range_sub (fun n => emptyAt n (h+1)) X
  rw [sum_sub_distrib, ← I (fun n => emptyAt n (h+1)) X] at h2
  unfold voidCount gapCount primeStarts
  rw [sum_filter, I (fun i => if i.Prime then emptyAt i h else 0)]
  linarith

private theorem gapCount_anti (X : ℕ) : Antitone (gapCount X) := by
  intro h k hhk
  apply sum_le_sum
  intro p _
  rw [emptyAt_eq_gap,emptyAt_eq_gap]
  split_ifs <;> norm_num <;> omega

/-- Discrete secants bracket both endpoint gap counts up to one boundary anchor. -/
theorem void_secants (X a b : ℕ) (hab : a ≤ b) :
    ((b:ℝ)-a)*(gapCount X b-1) ≤ voidCount X a - voidCount X b ∧
    voidCount X a - voidCount X b ≤ ((b:ℝ)-a)*(gapCount X a+1) := by
  have hind (n h : ℕ) : 0 ≤ emptyAt n h ∧ emptyAt n h ≤ 1 := by
    unfold emptyAt; split_ifs <;> norm_num
  let d := b-a
  have hd : a+d=b := by dsimp [d]; omega
  have hsum : (∑ j ∈ range d, (voidCount X (a+j) - voidCount X (a+j+1))) =
      voidCount X a - voidCount X b := by
    have h := sum_range_sub (fun j => -voidCount X (a+j)) d
    simpa [Nat.add_assoc, hd, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h
  have hbounds (j : ℕ) (hj : j ∈ range d) :
      gapCount X b - 1 ≤ voidCount X (a+j)-voidCount X (a+j+1) ∧
      voidCount X (a+j)-voidCount X (a+j+1) ≤ gapCount X a + 1 := by
    have hj' := mem_range.mp hj
    have h₁ := gapCount_anti X (show a+j ≤ b by omega)
    have h₂ := gapCount_anti X (Nat.le_add_right a j)
    have he := void_difference X (a+j)
    have hl := hind 0 (a+j+1)
    have hr := hind X (a+j+1)
    constructor <;> linarith
  have hl := sum_le_sum fun j hj => (hbounds j hj).1
  have hu := sum_le_sum fun j hj => (hbounds j hj).2
  simp only [hsum,sum_const,card_range,nsmul_eq_mul] at hl hu
  have hcast : (d:ℝ) = (b:ℝ)-a := Nat.cast_sub hab
  rw [hcast] at hl hu
  exact ⟨hl,hu⟩

end RiemannResearch.Analysis.PrimeGapVoid
