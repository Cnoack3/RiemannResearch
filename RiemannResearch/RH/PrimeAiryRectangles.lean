/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.RH.PrimeAiryPinning
import RiemannResearch.RH.PrimeAiryMargin
import RiemannResearch.RH.PrimeAiryGrid
import RiemannResearch.Analysis.PrimeMomentBlocks
import RiemannResearch.RH.LegalTailPrimeMoments

/-!
# Prime rectangles at every scale

The definitions below implement the statistics at
https://critical-line-kpz.dreamymeter1.chatgpt.site/primes.html#counts
directly from the project's prime deficit. Both signs and the cell may
be chosen after inspection of the entire rectangle.
-/

noncomputable section
open Filter
open scoped Topology
open RiemannResearch.Analysis.PrimeMomentBlocks
open RiemannResearch.RH.Burnol.PrimeMomentCapacity

namespace RiemannResearch.RH.Burnol.PrimeAiryGrid.Rectangle

def cells (S : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Ico S (2*S)) ×ˢ (Finset.Ico (S^4) (2*S^4))

theorem mem_cells {S : ℕ} {c : ℕ × ℕ} :
    c ∈ cells S ↔ (S ≤ c.1 ∧ c.1 < 2*S) ∧ (S^4 ≤ c.2 ∧ c.2 < 2*S^4) := by
  simp only [cells, Finset.mem_product, Finset.mem_Ico]

theorem card_cells (S : ℕ) : (cells S).card = S^5 := by
  rw [cells, Finset.card_product, Nat.card_Ico, Nat.card_Ico,
    show 2*S-S=S by omega, show 2*S^4-S^4=S^4 by omega]
  ring

def value (c : ℕ × ℕ) : ℝ := deficit c.1 (testRadius c.1) (c.2-1)

def threshold (j : ℕ) : ℝ := Real.exp ((j:ℝ)^(2/3:ℝ)) - 1

def V (S : ℕ) : ℝ :=
  (((cells S).filter fun c => threshold c.2 < value c).card : ℝ) / (cells S).card

def U (S : ℕ) : ℝ :=
  (((cells S).filter fun c => |value c| ≤ threshold c.2).card : ℝ) / (cells S).card

def E (s : ℕ) : ℕ :=
  ((Finset.Ico ⌈(s:ℝ)^3 * Real.log s⌉₊ (s^4)).filter fun j => 0 < height s j).card

theorem cell_small_RH (hRH : RiemannHypothesis) {S : ℕ} (hS : 3 ≤ S)
    {c : ℕ × ℕ} (hc : c ∈ cells S) : |value c| < threshold c.2 := by
  obtain ⟨⟨hl,hu⟩,hj,_⟩ := mem_cells.mp hc
  have ha : Real.log (1 + |value c|) < (9/10:ℝ) * (c.2:ℝ)^(2/3:ℝ) :=
    absolute_cell_RH hRH hS hl hu hj
  have hp : 0 ≤ (c.2:ℝ)^(2/3:ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hl' : Real.log (1 + |value c|) < (c.2:ℝ)^(2/3:ℝ) := by linarith only [ha,hp]
  have he := (Real.log_lt_iff_lt_exp (by positivity : 0 < 1 + |value c|)).mp hl'
  unfold threshold
  linarith only [he]

theorem counts_RH (hRH : RiemannHypothesis) {S : ℕ} (hS : 3 ≤ S) :
    V S = 0 ∧ U S = 1 := by
  have hv : ((cells S).filter fun c => threshold c.2 < value c) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro c hc
    obtain ⟨hm,ht⟩ := Finset.mem_filter.mp hc
    exact (lt_of_le_of_lt (le_abs_self _) (cell_small_RH hRH hS hm)).not_ge ht.le
  have hu : ((cells S).filter fun c => |value c| ≤ threshold c.2) = cells S := by
    apply Finset.ext
    intro c
    rw [Finset.mem_filter]
    exact ⟨And.left, fun hm => ⟨hm,(cell_small_RH hRH hS hm).le⟩⟩
  have hp : 0 < S := by omega
  constructor
  · rw [V,hv]
    simp
  · rw [U, hu, card_cells, div_self (by positivity)]

/-- The single-row test uses orders below s⁴ and follows from pinning. -/
theorem row_RH (hRH : RiemannHypothesis) {s : ℕ} (hs : 3 ≤ s) : E s = 0 := by
  unfold E
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  have h := (Finset.mem_filter.mp hj).2
  have he := (unique_origin_RH hRH hs j).mp h.le
  subst j
  simp [height, signal, Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0)] at h

/-- The two coordinates of the signed log law. True selects the positive part. -/
def reading (c : ℕ × ℕ) (b : Bool) : ℝ :=
  ((c.1:ℝ) / c.2) * Real.log (1 + max (if b then value c else -value c) 0)

def envelope (S : ℕ) : ℝ :=
  (2 / (S:ℝ)^3) * Real.log (1 + 256 * (S:ℝ)^4)

theorem reading_bound_RH (hRH : RiemannHypothesis) {S : ℕ} (hS : 3 ≤ S)
    {c : ℕ × ℕ} (hc : c ∈ cells S) (b : Bool) :
    0 ≤ reading c b ∧ reading c b ≤ envelope S := by
  obtain ⟨⟨hl,hu⟩,hj,_⟩ := mem_cells.mp hc
  have h1 : 1 < c.2 :=
    lt_of_lt_of_le (by norm_num : 1 < (3:ℕ)^4) ((Nat.pow_le_pow_left hS 4).trans hj)
  have hp : 0 < (S:ℝ) := Nat.cast_pos.mpr (by omega)
  have hq : 0 < (c.2:ℝ) := Nat.cast_pos.mpr (by omega)
  have hu' : (c.1:ℝ) ≤ 2*S := by exact_mod_cast hu.le
  have hj' : (S:ℝ)^4 ≤ c.2 := by exact_mod_cast hj
  have hd : |value c| ≤ 256 * (S:ℝ)^4 := by
    refine (polynomial_budget_RH hRH c.1 (hS.trans hl) (c.2-1) (by omega)).trans ?_
    calc
      _ ≤ 16 * (2*(S:ℝ))^4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hu' 4) (by norm_num)
      _ = _ := by ring
  have hsign : max (if b then value c else -value c) 0 ≤ |value c| := by
    refine max_le ?_ (abs_nonneg _)
    split
    · exact le_abs_self _
    · exact neg_le_abs _
  have hratio : (c.1:ℝ)/c.2 ≤ 2 / (S:ℝ)^3 := by
    rw [div_le_div_iff₀ hq (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hu' (pow_nonneg hp.le 3),hj']
  have hpos : 1 ≤ 1 + max (if b then value c else -value c) 0 :=
    le_add_of_nonneg_right (le_max_right _ _)
  unfold reading envelope
  refine ⟨mul_nonneg (by positivity) (Real.log_nonneg hpos),?_⟩
  exact mul_le_mul hratio
    (Real.log_le_log (zero_lt_one.trans_le hpos) (add_le_add le_rfl (hsign.trans hd)))
    (Real.log_nonneg hpos) (by positivity)

theorem envelope_le {S : ℕ} (hS : 3 ≤ S) : envelope S ≤ 40 / (S:ℝ)^2 := by
  have h : 1 ≤ (S:ℝ) := by exact_mod_cast (show 1 ≤ S by omega)
  have hp : 0 < (S:ℝ) := zero_lt_one.trans_le h
  have hle : 1 + 256 * (S:ℝ)^4 ≤ (5*(S:ℝ))^4 := by
    nlinarith only [one_le_pow₀ h (n := 4)]
  have hlog := Real.log_le_log (by positivity) hle
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  have hh : Real.log (1 + 256 * (S:ℝ)^4) ≤ 20 * S := by
    linarith only [hlog,Real.log_le_sub_one_of_pos (show (0:ℝ) < 5*S by positivity)]
  unfold envelope
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2 / (S:ℝ)^3)).trans_eq ?_
  field_simp
  ring

/-- The bounds hold simultaneously for all cells and both signs. -/
theorem uniform_signed_RH (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ S : ℕ in atTop, ∀ c ∈ cells S, ∀ b : Bool, |reading c b| < ε := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (40/ε)
  filter_upwards [eventually_ge_atTop (3:ℕ), ht] with S hS hlarge
  intro c hc b
  obtain ⟨h₀,h₁⟩ := reading_bound_RH hRH hS hc b
  have h : 1 ≤ (S:ℝ) := by exact_mod_cast (show 1 ≤ S by omega)
  have hp := zero_lt_one.trans_le h
  rw [abs_of_nonneg h₀]
  refine lt_of_le_of_lt (h₁.trans (envelope_le hS)) ?_
  rw [div_lt_iff₀ (by positivity : 0 < (S:ℝ)^2)]
  have hh := (div_lt_iff₀ hε).mp hlarge
  nlinarith only [hh,mul_le_mul_of_nonneg_left (show (S:ℝ) ≤ (S:ℝ)^2 by nlinarith) hε.le]

/-- Both coordinates converge jointly along every adaptive choice of cells. -/
theorem adaptive_signed_RH (hRH : RiemannHypothesis) {c : ℕ → ℕ × ℕ}
    (hc : ∀ᶠ S : ℕ in atTop, c S ∈ cells S) :
    Tendsto (fun S => (reading (c S) true, reading (c S) false)) atTop (𝓝 ((0:ℝ), (0:ℝ))) := by
  have ht (b : Bool) : Tendsto (fun S => reading (c S) b) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hc, uniform_signed_RH hRH hε] with S hm hb
    simpa only [Real.dist_eq, sub_zero] using hb (c S) hm b
  exact (ht true).prodMk_nhds (ht false)

end RiemannResearch.RH.Burnol.PrimeAiryGrid.Rectangle
