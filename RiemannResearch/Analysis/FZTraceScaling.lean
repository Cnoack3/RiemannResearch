import RiemannResearch.Analysis.FZNearTwists
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-!
# Rational invariance of the prescribed trace criterion

An exact residue split of the nonnegative Gaussian samples keeps the
same cutoff X. The trace criterion at a rational multiple of a frequency
is therefore equivalent to the criterion at the original frequency.
-/

noncomputable section
open Filter Set
open scoped Real Topology
namespace RiemannResearch.Analysis.FZInterval

set_option maxHeartbeats 700000 in
-- Reindexing the Gaussian series unfolds the integer division equivalence and both lattice scales.
theorem sample_residues {α S : ℝ} {X d : ℕ} (ha : 0 < α) (hs : 1 ≤ S)
    (hx : 1 < X) (hX : (X : ℝ) ≤ S) (hd : 0 < d) (v : ℝ) :
    sampledSquare (d * α) S X v =
      ∑ r : Fin d, sampledSquare α S X ((v + r.val) / d) := by
  let : NeZero d := ⟨hd.ne'⟩
  let e : Fin d × ℤ ≃ ℤ := (Equiv.prodComm _ _).trans (Int.divModEquiv d).symm
  obtain ⟨C,hc,hC⟩ := weightedTaper_band
  have hs' := zero_lt_one.trans_le hs
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hb := hC (mul_pos hd' ha) hs hx hX
  have h : Summable (gaussianSample (d*α) S X v) :=
    (hb.lattice (by positivity) (by positivity) (by positivity) v).norm.congr (fun j => by
      rw [sample_eq, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (show 0 ≤ gaussianSample (d*α) S X v j by unfold gaussianSample; positivity)])
  have he : Summable (fun z => gaussianSample (d * α) S X v (e z)) := e.summable_iff.mpr h
  rw [sampledSquare, ← e.tsum_eq, he.tsum_prod, tsum_fintype]
  refine Finset.sum_congr rfl fun r _ => tsum_congr fun j => ?_
  simp only [e, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap,
    Int.divModEquiv_symm_apply]
  unfold gaussianSample node
  push_cast
  have he₁ : (v + (j * (d:ℝ) + r.val)) / (d * α * S) =
      ((v + r.val) / d + j) / (α * S) := by field_simp; ring
  have he₂ : (j * (d:ℝ) + r.val + v) / (d * α) =
      (j + (v + r.val) / d) / α := by field_simp; ring
  rw [he₁,he₂]

def GaussianTwists (α l u : ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ S : ℝ in atTop, ∃ X : ℕ,
    1 < X ∧ l * Real.log S ≤ Real.log X ∧ Real.log X ≤ u * Real.log S ∧
      ∀ v : ℝ, sampledSquare α S X v ≤ B * S

private theorem length_le {X : ℕ} {S u : ℝ} (hu : u ≤ 1) (hs : 1 ≤ S)
    (hx : 1 < X) (h : Real.log X ≤ u * Real.log S) : (X:ℝ) ≤ S :=
  (Real.log_le_log_iff (by exact_mod_cast zero_lt_one.trans hx) (zero_lt_one.trans_le hs)).mp
    (h.trans (mul_le_of_le_one_left (Real.log_nonneg hs) hu))

theorem signed_iff_gaussian {α l u : ℝ} (ha : 0 < α) (hu : u ≤ 1) :
    SignedTwists α l u ↔ GaussianTwists α l u := by
  obtain ⟨A,hA,he⟩ := sample_trace_diff ha
  constructor <;> rintro ⟨B,hB,h⟩ <;> refine ⟨B+A, by positivity, ?_⟩
  · filter_upwards [h, eventually_ge_atTop (1:ℝ)] with S hS hs
    obtain ⟨X,hx,hl,hX,hv⟩ := hS
    refine ⟨X,hx,hl,hX,fun v => ?_⟩
    linarith only [(abs_le.mp (he hs hx (length_le hu hs hx hX) v)).2,
      hv v, mul_le_mul_of_nonneg_left hs hA]
  · filter_upwards [h, eventually_ge_atTop (1:ℝ)] with S hS hs
    obtain ⟨X,hx,hl,hX,hv⟩ := hS
    refine ⟨X,hx,hl,hX,fun v => ?_⟩
    linarith only [(abs_le.mp (he hs hx (length_le hu hs hx hX) v)).1,
      hv v, mul_le_mul_of_nonneg_left hs hA]

theorem signed_nat_mul {α l u : ℝ} {d : ℕ} (ha : 0 < α) (hu : u ≤ 1) (hd : 0 < d) :
    SignedTwists (d * α) l u ↔ SignedTwists α l u := by
  rw [signed_iff_gaussian (by positivity) hu, signed_iff_gaussian ha hu]
  constructor <;> rintro ⟨B,hB,h⟩
  · refine ⟨B,hB,?_⟩
    filter_upwards [h, eventually_ge_atTop (1:ℝ)] with S hS hs
    obtain ⟨X,hx,hl,hX,hv⟩ := hS
    refine ⟨X,hx,hl,hX,fun v => ?_⟩
    have h' := hv (v*d)
    rw [sample_residues ha hs hx (length_le hu hs hx hX) hd] at h'
    have hp (t : ℝ) : 0 ≤ sampledSquare α S X t :=
      tsum_nonneg fun j => by unfold gaussianSample; positivity
    have hle := (Finset.single_le_sum (f := fun r : Fin d =>
      sampledSquare α S X ((v*d + r.val)/d)) (fun i _ => hp _)
        (Finset.mem_univ (⟨0,hd⟩ : Fin d))).trans h'
    simpa [show (d:ℝ) ≠ 0 by positivity] using hle
  · refine ⟨d*B,by positivity,?_⟩
    filter_upwards [h, eventually_ge_atTop (1:ℝ)] with S hS hs
    obtain ⟨X,hx,hl,hX,hv⟩ := hS
    refine ⟨X,hx,hl,hX,fun v => ?_⟩
    rw [sample_residues ha hs hx (length_le hu hs hx hX) hd]
    exact (Finset.sum_le_sum (fun r _ => hv ((v + r.val)/d))).trans_eq (by simp [mul_assoc])

theorem signed_rational_iff {α β l u : ℝ} {a q : ℕ}
    (ha : 0 < α) (hb : 0 < β) (hu : u ≤ 1) (ha' : 0 < a) (hq : 0 < q)
    (he : q * α = a * β) : SignedTwists α l u ↔ SignedTwists β l u := by
  rw [← signed_nat_mul ha hu hq, he, signed_nat_mul hb hu ha']

/-- Quantitative transfer for the same S and X, with no denominator
loss in the leading constant. The error is uniform in both variables. -/
theorem trace_rational_bound {α β : ℝ} {a q : ℕ} (ha : 0 < α) (hb : 0 < β)
    (ha' : 0 < a) (hq : 0 < q) (he : q * α = a * β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S B : ℝ} {X : ℕ}, 1 ≤ S → 1 < X → (X:ℝ) ≤ S →
      (∀ v : ℝ, (twistTrace β S X v).re ≤ B) →
        ∀ v : ℝ, ‖twistTrace α S X v‖ ≤ a*B + C := by
  obtain ⟨A,hA,h⟩ := twist_trace_error ha
  obtain ⟨D,hD,h'⟩ := sample_trace_diff hb
  refine ⟨A+a*D,by positivity,?_⟩
  intro S B X hs hx hX hβ v
  have hp (t : ℝ) : 0 ≤ sampledSquare α S X t :=
    tsum_nonneg fun j => by unfold gaussianSample; positivity
  have hsub : sampledSquare α S X v ≤ sampledSquare (q * α) S X (v*q) := by
    rw [sample_residues ha hs hx hX hq]
    have hh := Finset.single_le_sum (f := fun r : Fin q =>
      sampledSquare α S X ((v*q + r.val)/q)) (fun i _ => hp _)
        (Finset.mem_univ (⟨0,hq⟩ : Fin q))
    simpa [show (q:ℝ) ≠ 0 by positivity] using hh
  have hβ' (w : ℝ) : sampledSquare β S X w ≤ B+D := by
    linarith only [(abs_le.mp (h' hs hx hX w)).2, hβ w]
  rw [he,sample_residues hb hs hx hX ha'] at hsub
  have hh : sampledSquare α S X v ≤ a * (B+D) := hsub.trans
    ((Finset.sum_le_sum (fun r _ => hβ' ((v*q + r.val)/a))).trans_eq (by simp [mul_add]))
  have hn := norm_le_norm_add_norm_sub (sampledSquare α S X v:ℂ) (twistTrace α S X v)
  rw [Complex.norm_real, Real.norm_of_nonneg (hp v)] at hn
  linarith only [hn,hh,h hs hx hX v]

theorem near_rational_iff {α β l u δ ε : ℝ} {a q : ℕ}
    (ha : 0 < α) (hb : 0 < β) (hu : u ≤ 1 / 2) (ha' : 0 < a) (hq : 0 < q)
    (he : q * α = a * β) (hd : 0 < δ) (hd' : δ ≤ 10 / twistRate α)
    (heps : 0 < ε) (heps' : ε ≤ 10 / twistRate β) :
    NearTwists α δ l u ↔ NearTwists β ε l u := by
  rw [← signed_iff_near ha hd hd' hu, ← signed_iff_near hb heps heps' hu]
  exact signed_rational_iff ha hb (by linarith) ha' hq he

#print axioms trace_rational_bound
#print axioms near_rational_iff
#print axioms sample_residues
#print axioms signed_rational_iff

end RiemannResearch.Analysis.FZInterval
