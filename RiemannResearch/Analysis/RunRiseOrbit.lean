import RiemannResearch.Analysis.RunOrbitFinite
import RiemannResearch.Analysis.RunOrbitPair
import RiemannResearch.Analysis.RunOrbitSmall
import RiemannResearch.Analysis.RunRiseBlockLower
import RiemannResearch.Analysis.RunCubeSpectrum
import RiemannResearch.Analysis.RunCubeTest
import RiemannResearch.Analysis.RunUniformDensity
import RiemannResearch.Analysis.RunEdgeStrip
import RiemannResearch.Analysis.RunGapLog
import RiemannResearch.Analysis.RunBlocks
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.RunSmallValues
import RiemannResearch.Analysis.RunPairLog
import RiemannResearch.Analysis.RunTransfer
import RiemannResearch.Analysis.RunPrimeReading
import RiemannResearch.Analysis.RunFiniteDifference
import RiemannResearch.Analysis.ActualZeroTailReflection
import RiemannResearch.Analysis.RunResonance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Upward prime differences from small-value estimates

Source: user-provided leading-wave argument. The observation threshold
and the start cutoff are chosen before the length and the location of
the block. We count distinct incident edges at the even-endpoint scale.
-/

noncomputable section
open Filter Zeta23
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate Orbit

def waveOn (j v : ℕ) (d : ℝ) (r : ℕ) : ℝ :=
  leadingWave j d (runCenter (runIndex v r))

theorem waveOn_pair {j : ℕ} {d : ℝ} {z w : ℂ} (hne : z ≠ w)
    (hl : leaders j d = {z,w}) (v : ℕ) :
    waveOn j v d = pairWave (zeroMult z) (zeroMult w) (stride v * freq j z)
      (stride v * freq j w) := by
  funext r
  rw [waveOn,leadingWave,hl,Finset.sum_pair hne,wave,wave,runCenter_on,pairWave]
  ring_nf

/-- The two multiplicities may have any positive unequal values.
No condition is imposed on the ratio or the difference of the angles. -/
theorem waveOn_small_of_unequal {j v : ℕ} {d : ℝ} {z w : ℂ} (hne : z ≠ w)
    (hl : leaders j d = {z,w}) (hm : zeroMult z ≠ zeroMult w)
    (hi : Irrational (stride v * freq j z / (2 * Real.pi)) ∨
      Irrational (stride v * freq j w / (2 * Real.pi))) :
    Rare (fun t r n => |waveOn j v d (r + n)| < t) := by
  have hz : z ∈ leaders j d := by rw [hl]; simp
  have hw : w ∈ leaders j d := by rw [hl]; simp
  rw [waveOn_pair hne hl]
  exact pairWave_small (Nat.cast_pos.mpr (multiplicity_pos (Finset.mem_filter.mp hz).1))
    (Nat.cast_pos.mpr (multiplicity_pos (Finset.mem_filter.mp hw).1))
    (by exact_mod_cast hm) hi

def SparseMisses (v : ℕ) (b : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ R N : ℕ, ∀ K : ℕ, N ≤ K → ∀ r : ℕ, R ≤ r →
    ((Finset.range K).filter fun i => jumpLog (runIndex v (r + i)) ≤ b).card ≤ ⌊δ * K⌋₊

theorem sparseMisses_of_wave {j v : ℕ} (hv : 0 < v)
    (hs : 4 + (v + 1).factorization 2 = j) {d : ℝ} (hmx : ∀ u ∈ modes j, rate j u ≤ d)
    (hw : Rare (fun t r n => |waveOn j v d (r + n)| < t))
    {b : ℝ} (hb : 0 ≤ b) (hp : b < d) : SparseMisses v b := by
  intro δ hd
  obtain ⟨e,he,hh⟩ := hw δ hd
  obtain ⟨N,hN⟩ := eventually_atTop.mp hh
  obtain ⟨R,hR⟩ := eventually_atTop.mp (leadingWave_small_of_jumpLog_le hv hs hmx hb hp he)
  refine ⟨R,N+1,fun K hK r hr => ?_⟩
  have hpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have h := hN K (by omega) e he le_rfl r
  rw [fraction_zero,div_lt_iff₀ hpos] at h
  refine le_trans (Finset.card_le_card ?_) (Nat.le_floor h.le)
  intro i hi
  obtain ⟨hi,hb'⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hi,hR _ (by omega : R ≤ r+i) hb'⟩

theorem sparseMisses_of_uniform {v : ℕ} {b : ℝ}
    (h : UniformNegligible (fun r => jumpLog (runIndex v r) ≤ b)) :
    SparseMisses v b := by
  intro δ hd
  obtain ⟨N,hN⟩ := h δ hd
  refine ⟨0,N+1,fun K hK r _ => ?_⟩
  have hpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hl := (div_lt_iff₀ hpos).mp (hN r K (by omega))
  let S := (Finset.range K).filter fun i => jumpLog (runIndex v (r + i)) ≤ b
  have he : S.card = (S.image (fun i => r+i)).card :=
    (Finset.card_image_of_injective _ (fun _ _ he => Nat.add_left_cancel he)).symm
  refine he.le.trans (le_trans ?_ (Nat.le_floor hl.le))
  classical
  apply Finset.card_le_card
  intro n hn
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hn
  obtain ⟨hi,hb⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.add_lt_add_left
    (Finset.mem_range.mp hi) r),Nat.le_add_right _ _,hb⟩

theorem SparseMisses.rises {v : ℕ} (hv : 0 < v) {b : ℝ} (hb : 0 ≤ b)
    (h : SparseMisses v b) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ a : ℕ in atTop, K ≤
      runCount (fun n => Real.exp ((n : ℝ)*b) < runDifference 1 (sampled runReading) n)
        a (2 ^ (v + 1) * K + 1) + ⌊δ * K⌋₊ := by
  obtain ⟨R,N,hh⟩ := h δ hd
  filter_upwards [eventually_ge_atTop N] with K hK
  exact rise_block_of_few_misses hv hb _ _ (eventually_atTop.mpr ⟨R,hh K hK⟩)

private theorem edge_incident {v : ℕ} (hv : 0 < v) {b c : ℝ}
    (hb : 0 ≤ b) (hbc : b < c) (C : ℝ) :
    ∀ᶠ r : ℕ in atTop, c < jumpLog (runIndex v r) →
      ∃ n, n ≤ runIndex v r ∧ runIndex v r ≤ n+1 ∧ edgeRise C b n := by
  have ht := (runCenter_tendsto.comp (runIndex_tendsto v)).atTop_mul_const (sub_pos.mpr hbc)
  filter_upwards [(Real.tendsto_exp_atTop.comp ht).eventually (eventually_ge_atTop C)]
    with r hr hl
  let m := runIndex v r
  have hm : 2 ∣ m := dvd_mul_of_dvd_left (dvd_pow_self 2 hv.ne') _
  obtain ⟨n,hn,hn',he⟩ := incident_of_jumpLog (runIndex_pos v r) (hb.trans hbc.le) hl
  change n ≤ m at hn
  change m ≤ n+1 at hn'
  have hc : evenEdgeCenter n = runCenter m := by
    unfold evenEdgeCenter
    split <;> congr 1 <;> omega
  refine ⟨n,hn,hn',?_⟩
  change C ≤ Real.exp (runCenter m * (c-b)) at hr
  rw [edgeRise,hc]
  refine lt_of_le_of_lt ((mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le).trans_eq ?_) he
  rw [← Real.exp_add,mul_sub,sub_add_cancel]

/-- All sufficiently long blocks, with one common start cutoff. -/
def EdgeBlocks (v : ℕ) (C b : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ A N : ℕ, ∀ a K : ℕ, A ≤ a → N ≤ K →
    K ≤ runCount (edgeRise C b) a (2 ^ (v + 1) * K + 1) + ⌊δ * K⌋₊

theorem SparseMisses.edges {v : ℕ} (hv : 0 < v) {b c : ℝ} (hb : 0 ≤ b)
    (hc : b < c) (h : SparseMisses v c) (C : ℝ) : EdgeBlocks v C b := by
  intro δ hd
  obtain ⟨R,N,hh⟩ := h δ hd
  obtain ⟨S,hs⟩ := eventually_atTop.mp (edge_incident hv hb hc C)
  refine ⟨runIndex v (max R S),N,fun a K ha hK => ?_⟩
  exact runCount_of_incident hv K _ (max R S) _
    (fun r hr => hh K hK r ((le_max_left _ _).trans hr))
    (fun r hr => hs r ((le_max_right _ _).trans hr)) a ha

theorem edgeBlocks_of_wave {j v : ℕ} (hv : 0 < v)
    (hs : 4 + (v + 1).factorization 2 = j) {d : ℝ} (hmx : ∀ u ∈ modes j, rate j u ≤ d)
    (hw : Rare (fun t r n => |waveOn j v d (r + n)| < t))
    {b : ℝ} (hb : 0 ≤ b) (hp : b < d) (C : ℝ) : EdgeBlocks v C b := by
  obtain ⟨c,hc,hc'⟩ := exists_between hp
  exact (sparseMisses_of_wave hv hs hmx hw (hb.trans hc.le) hc').edges hv hb hc C

/-- At a fixed admissible valuation there is no loss from using the
even-edge normalization or a fixed multiplicative prefactor. -/
theorem edgeBlocks_unequal {j v : ℕ} (hv : 0 < v)
    (hs : 4 + (v + 1).factorization 2 = j) {d : ℝ} (hmx : ∀ u ∈ modes j, rate j u ≤ d)
    {z w : ℂ} (hne : z ≠ w) (hl : leaders j d = {z,w}) (hm : zeroMult z ≠ zeroMult w)
    (hi : Irrational (stride v * freq j z / (2 * Real.pi)) ∨
      Irrational (stride v * freq j w / (2 * Real.pi)))
    {b : ℝ} (hb : 0 ≤ b) (hp : b < d) (C : ℝ) : EdgeBlocks v C b :=
  edgeBlocks_of_wave hv hs hmx (waveOn_small_of_unequal hne hl hm hi) hb hp C

/-- Count complete zero periods. The remaining fragment costs at most
the smaller of its length and the zero count of one full period.
At a zero, lower-order terms may still give a jump. -/
theorem edge_periodic {j v : ℕ} (hv : 0 < v)
    (hs : 4 + (v + 1).factorization 2 = j) {d : ℝ} (hmx : ∀ u ∈ modes j, rate j u ≤ d)
    {m : ℕ} (hm : 0 < m) (hf : Function.Periodic (waveOn j v d) m)
    {b : ℝ} (hb : 0 ≤ b) (hp : b < d) (C : ℝ) :
    ∃ A : ℕ, ∀ a : ℕ, A ≤ a → ∀ K : ℕ,
      K ≤ runCount (edgeRise C b) a (2 ^ (v + 1) * K + 1) +
        (K / m * zeros (waveOn j v d) 0 m +
          min (K % m) (zeros (waveOn j v d) 0 m)) := by
  obtain ⟨c,hc,hc'⟩ := exists_between hp
  obtain ⟨e,he,he'⟩ := finite_gap hm hf
  obtain ⟨R,hR⟩ := eventually_atTop.mp (leadingWave_small_of_jumpLog_le hv hs hmx
    (hb.trans hc.le) hc' he)
  obtain ⟨S,hS⟩ := eventually_atTop.mp (edge_incident hv hb hc C)
  refine ⟨runIndex v (max R S),fun a ha K => ?_⟩
  refine runCount_of_incident hv K _ (max R S) _ ?_
    (fun r hr => hS r ((le_max_right _ _).trans hr)) a ha
  intro r hr
  have hl : zeros (waveOn j v d) r K ≤ K / m * zeros (waveOn j v d) 0 m +
          min (K % m) (zeros (waveOn j v d) 0 m) := by
    rw [zeros_exact hf r K]
    apply Nat.add_le_add_left
    apply le_min
    · unfold zeros
      exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    · have hlt := Nat.mod_lt K hm
      have he := zeros_add (waveOn j v d) r (K % m) (m - K % m)
      rw [Nat.add_sub_of_le hlt.le,zeros_period hf r] at he
      omega
  refine (Finset.card_le_card ?_).trans hl
  intro i hi
  obtain ⟨hi,hb'⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hi,(he' _).mp (hR (r + i) (by omega) hb')⟩

theorem waveOn_rational {j v : ℕ} {d : ℝ} {z w : ℂ} (hne : z ≠ w)
    (hl : leaders j d = {z,w}) {p q : ℚ}
    (hp : stride v * freq j z / (2 * Real.pi) = (p : ℝ))
    (hq : stride v * freq j w / (2 * Real.pi) = (q : ℝ)) :
    Function.Periodic (waveOn j v d) (p.den * q.den) := by
  rw [waveOn_pair hne hl]
  exact pairWave_periodic hp hq _ _

/-- The pre-existing recurrent-cube estimate applies to arbitrary
multiplicities and any number of leaders. It omits at most 2s−1
valuations at slope j with s leading modes. -/
theorem edgeBlocks_all_leaders {j : ℕ} (hj : 4 ≤ j) (hp : 0 < slopeRate j) :
    ∃ B : Finset ℕ, B.card < (signedLeaders j).card ∧
      ∀ v ∉ B, 0 < v → 4 + (v + 1).factorization 2 = j →
        ∀ b : ℝ, 0 ≤ b → b < slopeRate j → ∀ C, EdgeBlocks v C b := by
  obtain ⟨B,hB,hu⟩ := subcritical_uniform_all_slopes hj hp
  refine ⟨B,hB,?_⟩
  intro v hn hv hs b hb hlt C
  obtain ⟨c,hc,hc'⟩ := exists_between hlt
  exact (sparseMisses_of_uniform (hu v hn hv hs c (hb.trans hc.le) hc')).edges hv hb hc C

#print axioms edgeBlocks_unequal
#print axioms edge_periodic
#print axioms edgeBlocks_all_leaders
end RiemannResearch.Analysis.PrimeRuns
