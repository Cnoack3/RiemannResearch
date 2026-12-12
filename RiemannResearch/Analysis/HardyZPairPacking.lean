import RiemannResearch.RH.WeilExplicitFormula.ZeroSide.RankTraceMult
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Pair rotations with a packing condition

On simple rows use the sum and difference with weights 1/2. The frame
operator is unchanged and each disjoint pair saves twice the squared
overlap in the capped quadratic bound. The induction also allows
unmatched rows of arbitrary multiplicity.
-/
noncomputable section
open Finset Matrix RHLinalg Zeta23.ZeroSide.RankTraceMult
namespace RiemannResearch.Analysis.CriticalSignDetector

variable {ι d : Type*} [Fintype ι] [Fintype d]

private lemma sum_two_replace {R : Type*} [AddCommGroup R] (f g : ι → R)
    {i j : ι} (hne : i ≠ j) (he : ∀ k, k ≠ i → k ≠ j → g k = f k) :
    ∑ k, g k = (∑ k, f k) - f i - f j + g i + g j := by
  classical
  have h : ∑ k ∈ ({i,j} : Finset ι)ᶜ, g k = ∑ k ∈ ({i,j} : Finset ι)ᶜ, f k := by
    refine sum_congr rfl fun k hk => ?_
    simp only [mem_compl, mem_insert, mem_singleton, not_or] at hk
    exact he k hk.1 hk.2
  rw [← sum_add_sum_compl ({i,j} : Finset ι) g, ← sum_add_sum_compl ({i,j} : Finset ι) f, h]
  simp only [sum_insert (show i ∉ ({j} : Finset ι) by simpa using hne), sum_singleton]
  abel

/-- A large full correlation, expressed by bounds for both projected rows.
No lower approximation to a truncated norm is required. -/
def rotationBound (δ : ℝ) (x y : d → ℂ) : Prop :=
  ∃ t : ℝ, δ ≤ |t| ∧
    (1/2:ℝ) * (∑ k, ‖x k + y k‖ ^ 2) ≤ 1+t ∧
    (1/2:ℝ) * (∑ k, ‖x k - y k‖ ^ 2) ≤ 1-t

private theorem pair_charge {δ : ℝ} (hd : 0 ≤ δ) {x y : d → ℂ}
    (h : rotationBound δ x y) :
    kc 2 ((1/2:ℝ) * (∑ k, ‖x k + y k‖ ^ 2)) +
      kc 2 ((1/2:ℝ) * (∑ k, ‖x k - y k‖ ^ 2)) ≤ 6 - 2*δ^2 := by
  obtain ⟨t,ht,hp,hm⟩ := h
  have hp' : 0 ≤ 1+t := le_trans (by positivity) hp
  have hm' : 0 ≤ 1-t := le_trans (by positivity) hm
  refine (add_le_add (kc_mono (by norm_num : (0:ℝ) ≤ 2) hp)
    (kc_mono (by norm_num : (0:ℝ) ≤ 2) hm)).trans ?_
  rw [kc_of_le (by linarith : 1+t ≤ 2), kc_of_le (by linarith : 1-t ≤ 2)]
  nlinarith [sq_abs t]

omit [Fintype d] in
private theorem frame_eq [Finite d] {m m' : ι → ℝ} {v v' : ι → d → ℂ}
    (hm : ∀ k, 0 ≤ m k) (hm' : ∀ k, 0 ≤ m' k) {i j : ι} (hij : i ≠ j)
    (hi : m i = 1) (hj : m j = 1) (hi' : m' i = 1/2) (hj' : m' j = 1/2)
    (hvi : v' i = v i + v j) (hvj : v' j = v i - v j)
    (hk : ∀ k, k ≠ i → k ≠ j → m' k = m k ∧ v' k = v k) :
    Pmat m' v' = Pmat m v := by
  classical
  letI := Fintype.ofFinite d
  have he : (RCLike.ofReal (1/2 : ℝ) : ℂ) = 1/2 := by
    change (((1/2 : ℝ) : ℂ)) = _
    norm_num
  ext a b
  rw [Pmat_apply hm', Pmat_apply hm]
  conv_lhs =>
    rw [sum_two_replace (fun k => (RCLike.ofReal (m k) : ℂ) * (v k a * starRingEnd ℂ (v k b))) _ hij
      (fun k hki hkj => by rw [(hk k hki hkj).1, (hk k hki hkj).2])]
  simp only [hi, hj, hi', hj', hvi, hvj, Pi.add_apply, Pi.sub_apply,
    map_add, map_sub, RCLike.ofReal_one, he]
  ring

/-- A hereditary bound on unmatched rows is sufficient. -/
theorem packed_frame [DecidableEq d] {δ : ℝ} (hd : 0 ≤ δ) {M : ℕ} (s : Finset ι)
    (m : ι → ℝ) (v : ι → d → ℂ) (budget : ι → ℝ) (hm : ∀ i, 0 ≤ m i)
    (hb : ∀ i, kc 2 (m i * xsq v i) ≤ budget i)
    (hs : ∀ i ∈ s, m i = 1 ∧ budget i = 3)
    (hp : ∀ a ⊆ s, M < a.card →
      ∃ i ∈ a, ∃ j ∈ a, i ≠ j ∧ rotationBound δ (v i) (v j))
    {Q : Matrix d d ℂ} (hQ : Q.IsHermitian) {b : ℕ} (hq : posIndex hQ ≤ b) :
    4 * rtrace (Pmat m v + Q) - frobSq (Pmat m v + Q) ≤
      (∑ k, budget k) + 4*b - δ^2*((s.card : ℝ) - M) := by
  classical
  induction s using Finset.strongInductionOn generalizing m v budget with
  | _ s ih =>
    by_cases h : M < s.card
    · obtain ⟨i,hi,j,hj,hij,hrot⟩ := hp s (Subset.rfl) h
      let a := (s.erase i).erase j
      have hj' : j ∈ s.erase i := mem_erase.mpr ⟨hij.symm,hj⟩
      have has : a ⊂ s := (erase_ssubset hj').trans (erase_ssubset hi)
      have hac : (a.card : ℝ) + 2 = s.card := by
        have he : a.card + 2 = s.card := by
          rw [show a.card + 2 = a.card + 1 + 1 by rfl, card_erase_add_one hj',
            card_erase_add_one hi]
        exact_mod_cast he
      let m' := fun k => if k=i ∨ k=j then (1/2:ℝ) else m k
      let v' := fun k => if k=i then v i + v j else if k=j then v i - v j else v k
      let B := fun k => if k=i ∨ k=j then kc 2 (m' k * xsq v' k) else budget k
      have hm' : ∀ k, 0 ≤ m' k := fun k => by
        unfold m'; split <;> first | exact hm k | norm_num
      have hk (k : ι) (hki : k ≠ i) (hkj : k ≠ j) :
          m' k = m k ∧ v' k = v k ∧ B k = budget k := by simp [m',v',B,hki,hkj]
      have hb' (k : ι) : kc 2 (m' k * xsq v' k) ≤ B k := by
        by_cases h' : k=i ∨ k=j
        · simp [B,h']
        obtain ⟨hki,hkj⟩ := not_or.mp h'
        obtain ⟨hmk,hvk,hbk⟩ := hk k hki hkj
        simpa only [hmk,hbk,xsq,hvk] using hb k
      have ha (k : ι) (hka : k ∈ a) : k ≠ i ∧ k ≠ j := by
        simp only [a, mem_erase] at hka
        exact ⟨hka.2.1,hka.1⟩
      have hs' (k : ι) (hka : k ∈ a) : m' k = 1 ∧ B k = 3 := by
        obtain ⟨hki,hkj⟩ := ha k hka
        rw [(hk k hki hkj).1, (hk k hki hkj).2.2]
        exact hs k (has.1 hka)
      have hp' : ∀ u ⊆ a, M < u.card →
          ∃ k ∈ u, ∃ l ∈ u, k ≠ l ∧ rotationBound δ (v' k) (v' l) := by
        intro u hu hu'
        obtain ⟨k,hk',l,hl,hkl,hkl'⟩ := hp u (hu.trans has.1) hu'
        obtain ⟨hki,hkj⟩ := ha k (hu hk')
        obtain ⟨hli,hlj⟩ := ha l (hu hl)
        exact ⟨k,hk',l,hl,hkl,by rw [(hk k hki hkj).2.1,(hk l hli hlj).2.1]; exact hkl'⟩
      have H := ih a has m' v' B hm' hb' hs' hp'
      rw [frame_eq hm hm' hij (hs i hi).1 (hs j hj).1 (by simp [m']) (by simp [m'])
        (by simp [v']) (by simp [v',hij.symm])
        (fun k hki hkj => ⟨(hk k hki hkj).1,(hk k hki hkj).2.1⟩)] at H
      have hsum := sum_two_replace budget B hij (fun k hki hkj => (hk k hki hkj).2.2)
      rw [(hs i hi).2,(hs j hj).2] at hsum
      have hg : B i + B j ≤ 6 - 2*δ^2 := by
        simpa [B,m',xsq,v',hij.symm] using pair_charge hd hrot
      linarith only [H,hsum,hg,congrArg (fun t : ℝ => δ^2*t) hac]
    · have h₀ := rank_trace_mult_k hm v hQ hq (by norm_num : (0:ℝ) < 2)
      have h₁ := sum_le_sum (s := univ) (fun i _ => hb i)
      have h₂ : (s.card : ℝ) ≤ M := by exact_mod_cast le_of_not_gt h
      linarith only [h₀,h₁,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg δ) (sub_nonpos.mpr h₂)]

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.packed_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms packed_frame

end RiemannResearch.Analysis.CriticalSignDetector
