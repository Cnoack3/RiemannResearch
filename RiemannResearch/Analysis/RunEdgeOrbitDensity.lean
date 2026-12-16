import RiemannResearch.Analysis.RunRiseOrbit
import RiemannResearch.Analysis.RunRiseBlockLower
import RiemannResearch.Analysis.RunEdgeStrip
import RiemannResearch.Analysis.RunBlocks
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.RunSmallValues
import RiemannResearch.Analysis.RunResonance
import RiemannResearch.Analysis.ActualZeroTailReflection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Uniform lower interval densities for full-stream rises

The one extra boundary edge and a fixed initial prefix disappear in
the density. The bound is pointwise in the slope and valuation.
-/

noncomputable section
open Filter Zeta23
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate

/-- Every positive density strictly below 1/Q holds on all sufficiently
long intervals, including intervals starting in the initial prefix. -/
theorem density_of_stride_counts {v : ℕ} {P : ℕ → Prop}
    (h : ∀ δ : ℝ, 0 < δ → ∃ A N : ℕ, ∀ a K : ℕ, A ≤ a → N ≤ K →
      K ≤ runCount P a (2 ^ (v + 1) * K + 1) + ⌊δ * K⌋₊)
    {ρ : ℝ} (hp : 0 < ρ) (hlt : ρ * (2 : ℝ) ^ (v + 1) < 1) :
    ∃ N : ℕ, ∀ a L : ℕ, N ≤ L → ρ ≤ runFraction P a L := by
  classical
  let Q := (2 : ℕ)^(v + 1)
  have hq : 0 < Q := by unfold Q; positivity
  have hh : ρ * (Q : ℝ) < 1 := by simpa [Q] using hlt
  let δ := (1 - ρ * (Q : ℝ))/2
  have hd : 0 < δ := half_pos (sub_pos.mpr hh)
  obtain ⟨A,M,hM⟩ := h δ hd
  obtain ⟨B,hB⟩ := exists_nat_gt (ρ * ((A : ℝ)+1+Q) / δ)
  refine ⟨A+1+Q*(M+B),fun a L hL => ?_⟩
  let K := (L-(A+1))/Q
  have hk : M+B ≤ K := (Nat.le_div_iff_mul_le hq).mpr (by rw [mul_comm]; omega)
  have hlo : Q*K ≤ L-(A+1) := Nat.mul_div_le _ _
  have hhi : L < A+1+Q*(K+1) := by
    have h' := Nat.mod_lt (L-(A+1)) hq
    have he : (L-(A+1))%Q + Q*K = L-(A+1) := Nat.mod_add_div _ _
    rw [Nat.mul_succ]
    omega
  have hcount := hM (a+A) K (by omega) (by omega)
  have hsub : runCount P (a+A) (Q*K+1) ≤ runCount P a L := by
    apply Finset.card_le_card
    intro n hn
    obtain ⟨hl,hn,he⟩ := Finset.mem_filter.mp hn
    have := Finset.mem_range.mp hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega,he⟩
  have hcost : (K : ℝ) ≤ (runCount P a L : ℝ) + δ * K := by
    have hc : K ≤ runCount P a L + ⌊δ * K⌋₊ :=
      hcount.trans (Nat.add_le_add_right hsub _)
    exact (show (K : ℝ) ≤ (runCount P a L : ℝ) + (⌊δ * K⌋₊ : ℝ)
      by exact_mod_cast hc).trans (add_le_add le_rfl (Nat.floor_le (by positivity)))
  have herr : ρ * ((A : ℝ)+1+Q) < (K : ℝ)*δ :=
    (div_lt_iff₀ hd).mp (hB.trans_le (Nat.cast_le.mpr (by omega : B ≤ K)))
  have hlen : (L : ℝ) < (A : ℝ)+1+Q*((K : ℝ)+1) := by exact_mod_cast hhi
  rw [runFraction,le_div_iff₀ (by exact_mod_cast (by omega : 0 < L) : (0 : ℝ) < L)]
  unfold δ at herr hcost
  linarith only [hcost,herr,mul_lt_mul_of_pos_left hlen hp]

theorem EdgeBlocks.density {v : ℕ} {C b : ℝ} (h : EdgeBlocks v C b)
    {ρ : ℝ} (hp : 0 < ρ) (hlt : ρ * (2 : ℝ) ^ (v + 1) < 1) :
    ∃ N : ℕ, ∀ a L : ℕ, N ≤ L → ρ ≤ runFraction (edgeRise C b) a L :=
  density_of_stride_counts h hp hlt

/-- Even two fully rational phases can occur on at most one valuation,
since a single nonzero frequency suffices to separate any two strides. -/
theorem two_stride_irrational {v w : ℕ} (hne : v ≠ w) {x : ℝ} (hx : x ≠ 0) :
    Irrational (stride v * x / (2 * Real.pi)) ∨
    Irrational (stride w * x / (2 * Real.pi)) := by
  by_contra! h
  obtain ⟨p,hp⟩ := (not_not.mp h.1 : stride v * x / (2 * Real.pi) ∈
    Set.range (Rat.cast : ℚ → ℝ))
  obtain ⟨q,hq⟩ := (not_not.mp h.2 : stride w * x / (2 * Real.pi) ∈
    Set.range (Rat.cast : ℚ → ℝ))
  have hp0 : (0 : ℝ) < p.den := by exact_mod_cast p.den_pos
  have hq0 : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [Rat.cast_def,div_eq_div_iff hp0.ne' (by positivity)] at hp
  rw [Rat.cast_def,div_eq_div_iff hq0.ne' (by positivity)] at hq
  have hq' : q.num ≠ 0 := by
    intro he
    rw [he,Int.cast_zero,zero_mul] at hq
    exact (mul_ne_zero (mul_ne_zero (stride_pos w).ne' hx) hq0.ne') hq.symm
  apply hne
  apply stride_int_unique (a := q.num * (p.den : ℤ)) (b := p.num * (q.den : ℤ))
    (mul_ne_zero hq' (by exact_mod_cast p.den_pos.ne'))
  apply mul_right_cancel₀ hx
  push_cast
  linarith only [congrArg (fun u : ℝ => q.num * u) hp,
    congrArg (fun u : ℝ => p.num * u) hq]

/-- One exceptional valuation suffices simultaneously for all exponents. -/
theorem unequal_except_one {j : ℕ} (hj : 4 ≤ j)
    {d : ℝ} (hmx : ∀ u ∈ modes j, rate j u ≤ d)
    {z w : ℂ} (hne : z ≠ w) (hl : leaders j d = {z,w}) (hm : zeroMult z ≠ zeroMult w) :
    ∃ u : ℕ, ∀ v : ℕ, v ≠ u → 0 < v → 4 + (v + 1).factorization 2 = j →
      ∀ b : ℝ, 0 ≤ b → b < d → SparseMisses v b ∧ ∀ C, EdgeBlocks v C b := by
  have hz : z ∈ leaders j d := by rw [hl]; simp
  have hx := freq_pos hj (Finset.mem_filter.mp hz).1
  have he : ∃ u : ℕ, ∀ v : ℕ, v ≠ u → Irrational (stride v * freq j z / (2 * Real.pi)) := by
    by_cases h : ∀ v : ℕ, Irrational (stride v * freq j z / (2 * Real.pi))
    · exact ⟨0,fun v _ => h v⟩
    obtain ⟨u,hu⟩ := not_forall.mp h
    exact ⟨u,fun _ hv => (two_stride_irrational hv hx.ne').resolve_right hu⟩
  obtain ⟨u,hu⟩ := he
  refine ⟨u,?_⟩
  intro v hn hv hs b hb hp
  have hw := waveOn_small_of_unequal hne hl hm (Or.inl (hu v hn))
  exact ⟨sparseMisses_of_wave hv hs hmx hw hb hp,edgeBlocks_of_wave hv hs hmx hw hb hp⟩

/-- The first two admissible valuations suffice for unequal leaders.
The selected valuation is independent of C, b, and the density tolerance. -/
theorem first_two_unequal {j q : ℕ} (hj : 5 ≤ j) (hq : q = 2 ^ (2 ^ (j - 4)))
    {d : ℝ} (hmx : ∀ u ∈ modes j, rate j u ≤ d)
    {z w : ℂ} (hne : z ≠ w) (hl : leaders j d = {z,w}) (hm : zeroMult z ≠ zeroMult w) :
    ∃ v : ℕ, 0 < v ∧ 4 + (v + 1).factorization 2 = j ∧
      (2 ^ (v + 1) = q ∨ 2 ^ (v + 1) = q^3) ∧
      ∀ b : ℝ, 0 ≤ b → b < d → SparseMisses v b ∧ ∀ C, EdgeBlocks v C b := by
  obtain ⟨v,u,hv,hu,hvu,hvo,_,hvs,hus⟩ := first_two_valuations hj
  obtain ⟨e,he⟩ := unequal_except_one (by omega : 4 ≤ j) hmx hne hl hm
  by_cases h : v = e
  · exact ⟨u,by omega,hus,Or.inr (by rw [hu,mul_comm 3,pow_mul,hq]),
      he u (by omega) (by omega) hus⟩
  · obtain ⟨i,hi⟩ := hvo
    exact ⟨v,by omega,hvs,Or.inl (by rw [hv,hq]),he v h (by omega) hvs⟩

/-- Specialization of the full-stream sparse-interval test. -/
theorem edgeBlocks_iff_below {C b : ℝ} (hC : 0 < C) (hb : 0 ≤ b) :
    (∃ v : ℕ, 0 < v ∧ EdgeBlocks v C b) ↔ b < maximalDisplacement := by
  constructor
  · rintro ⟨v,_,hv⟩
    by_contra! hd
    let ρ := 1 / (2 * (2 : ℝ) ^ (v + 1))
    have hp : 0 < ρ := by unfold ρ; positivity
    have hlt : ρ * (2 : ℝ) ^ (v + 1) < 1 := by
      unfold ρ
      field_simp
      norm_num
    obtain ⟨N,hN⟩ := hv.density hp hlt
    obtain ⟨a,L,_,hL,hs⟩ := (edgeRise_sparse_iff_strip hC hb).mpr hd ρ hp 0 N
    exact hs.not_ge (hN a L hL.le)
  · intro hd
    obtain ⟨j,hj,hp⟩ := ((eventually_ge_atTop 4).and
      (slopeRate_tendsto.eventually_const_lt hd)).exists
    obtain ⟨B,_,hB⟩ := edgeBlocks_all_leaders hj (hb.trans_lt hp)
    obtain ⟨v,hs,hv,hn⟩ := ((frequent_slope j hj).and_eventually
      ((eventually_gt_atTop 0).and (eventually_gt_atTop (B.sup id)))).exists
    exact ⟨v,hv,hB v (fun h => hn.not_ge (Finset.le_sup (f := id) h)) hv hs b hb hp C⟩

theorem edgeBlocks_iff_not_RH {C : ℝ} (hC : 0 < C) :
    (∃ v : ℕ, 0 < v ∧ EdgeBlocks v C 0) ↔ ¬ RiemannHypothesis := by
  rw [edgeBlocks_iff_below hC le_rfl,← maximalDisplacement_eq_zero_iff_RH]
  exact ⟨fun h => h.ne',fun h => lt_of_le_of_ne maximalDisplacement_nonneg (Ne.symm h)⟩

#print axioms EdgeBlocks.density
#print axioms two_stride_irrational
#print axioms unequal_except_one
#print axioms first_two_unequal
#print axioms edgeBlocks_iff_below
#print axioms edgeBlocks_iff_not_RH
end RiemannResearch.Analysis.PrimeRuns
