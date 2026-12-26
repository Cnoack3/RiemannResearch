import RiemannResearch.Analysis.ZetaFockKernel
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Instances.Matrix
import RiemannResearch.RH.ParetoMellinFiniteGram
import RiemannResearch.RH.ParetoMellinGramDeterminant
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The Cauchy limit of the prime-power coherent Gram

Source: user-provided scaling argument. We specialize the existing
Pareto Mellin determinant at the reflected line of real part one. Labels need not be distinct. Here
`t = 2ε` and the physical ordinates are `a + t * x i`.
-/
noncomputable section
open Filter Topology Matrix
namespace RiemannResearch.Analysis.ZetaFockScaling
open RiemannResearch.RH.Pareto

def z (u : ℝ) : ℂ := 1 + (u : ℂ) * Complex.I

theorem z_ne (u : ℝ) : z u ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [z] at this

def entry (t u : ℝ) : ℂ :=
  riemannZeta (1 + (t : ℂ) * z u) / riemannZeta (1 + (t : ℂ))

def site (t a u : ℝ) : ℂ :=
  1 / 2 + (t : ℂ) / 2 + ((a + t * u : ℝ) : ℂ) * Complex.I

theorem site_re {t : ℝ} (ht : 0 < t) (a u : ℝ) : 1 / 2 < (site t a u).re := by
  simp [site, div_eq_mul_inv]
  linarith

theorem normalized_inner {t : ℝ} (ht : 0 < t) (a u v : ℝ) :
    inner ℂ (ZetaFockKernel.coherent (site t a u) (site_re ht a u))
      (ZetaFockKernel.coherent (site t a v) (site_re ht a v)) /
        riemannZeta (1 + (t : ℂ)) = entry t (v - u) := by
  rw [ZetaFockKernel.coherent_inner, entry]
  congr 2
  simp [site, z]
  ring

variable {α : Type*} {l : Filter α} {t u : α → ℝ} {v : ℝ}

theorem residue (ht : Tendsto t l (𝓝 0)) (hp : ∀ᶠ a in l, 0 < t a)
    (hu : Tendsto u l (𝓝 v)) :
    Tendsto (fun a => (t a : ℂ) * z (u a) * riemannZeta (1 + (t a : ℂ) * z (u a)))
      l (𝓝 1) := by
  have hz : Tendsto (fun a => z (u a)) l (𝓝 (z v)) :=
    tendsto_const_nhds.add (hu.ofReal.mul tendsto_const_nhds)
  have h : Tendsto (fun a => 1 + (t a : ℂ) * z (u a)) l (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_const_nhds (x := (1 : ℂ))).add (ht.ofReal.mul hz)
    · filter_upwards [hp] with a ha
      change 1 + (t a : ℂ) * z (u a) ≠ 1
      simpa using mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') (z_ne (u a))
  simpa [Function.comp_def] using riemannZeta_residue_one.comp h

theorem entry_tendsto (ht : Tendsto t l (𝓝 0)) (hp : ∀ᶠ a in l, 0 < t a)
    (hu : Tendsto u l (𝓝 v)) :
    Tendsto (fun a => entry (t a) (u a)) l (𝓝 (1 / z v)) := by
  have hb : Tendsto (fun a => (t a : ℂ) * riemannZeta (1 + (t a : ℂ))) l (𝓝 1) := by
    simpa [z] using residue ht hp (tendsto_const_nhds (x := (0 : ℝ)))
  have hz : Tendsto (fun a => z (u a)) l (𝓝 (z v)) :=
    tendsto_const_nhds.add (hu.ofReal.mul tendsto_const_nhds)
  have hh := (residue ht hp hu).div (hz.mul hb) (mul_ne_zero (z_ne v) one_ne_zero)
  rw [mul_one] at hh
  apply hh.congr'
  filter_upwards [hp] with a ha
  simp only [Pi.div_apply, entry]
  rw [← mul_assoc (z (u a)), mul_comm (z (u a)) (t a : ℂ),
    mul_div_mul_left _ _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') (z_ne _))]

variable {n : ℕ}

def gram (t : ℝ) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => entry t (x j - x i)

def model (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => 1 / z (x j - x i)

theorem det_tie (t : ℝ) (x : Fin n → ℝ) {i j : Fin n} (hne : i ≠ j)
    (he : x i = x j) : (gram t x).det = 0 :=
  Matrix.det_zero_of_column_eq hne (fun k => by simp [gram, he])

/-- Product in the order i < j used in the continuous Mellin Gram. -/
def pairs (f : ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∏ j : Fin n, ∏ i : Fin j.val, f (x j - x ⟨i.val, lt_trans i.isLt j.isLt⟩)

def profile (x : Fin n → ℝ) : ℝ := pairs (fun d => d^2 / (1 + d^2)) x

theorem profile_vandermonde (x : Fin n → ℝ) :
    profile x = pairs (fun d => d^2) x / pairs (fun d => 1 + d^2) x := by
  simp only [profile, pairs, Finset.prod_div_distrib]

def reflected (u : ℝ) : ℂ := 1 - (u : ℂ) * Complex.I

theorem model_eq_mellin (x : Fin n → ℝ) :
    model x = mellinCauchyGram (fun i => reflected (x i)) := by
  apply Matrix.ext
  intro i j
  rw [mellinCauchyGram_entry_re_im]
  simp [model, z, reflected]
  ring

private theorem node_dist (u v : ℝ) :
    ‖reflected u - reflected v‖ ^ 2 = (u - v)^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [reflected]
  ring

private theorem cross_dist (u v : ℝ) :
    ‖reflected u + starRingEnd ℂ (reflected v) - 1‖ ^ 2 = 1 + (u - v)^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [reflected]
  ring

theorem det_model (x : Fin n → ℝ) : (model x).det = (profile x : ℂ) := by
  have hr (u : ℝ) : (reflected u).re = 1 := by simp [reflected]
  rw [model_eq_mellin, mellinCauchyGram_det_vandermonde n _
    (fun i => by rw [hr]; norm_num), profile_vandermonde]
  simp only [mellinGramVandermonde, mellinGramCrossDenominator, pairs,
    node_dist, cross_dist, hr, mul_one, show (2 : ℝ) - 1 = 1 by norm_num,
    Finset.prod_const_one, one_mul]

theorem det_tendsto {x : α → Fin n → ℝ} {y : Fin n → ℝ}
    (ht : Tendsto t l (𝓝 0)) (hp : ∀ᶠ a in l, 0 < t a)
    (hx : ∀ i, Tendsto (fun a => x a i) l (𝓝 (y i))) :
    Tendsto (fun a => (gram (t a) (x a)).det) l (𝓝 (profile y : ℂ)) := by
  have h : Tendsto (fun a => gram (t a) (x a)) l (𝓝 (model y)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact entry_tendsto ht hp ((hx j).sub (hx i))
  rw [← det_model]
  exact (continuous_id.matrix_det.tendsto _).comp h

theorem profile_continuous : Continuous (profile (n := n)) := by
  unfold profile pairs
  fun_prop (disch := intro x; positivity)

private theorem uniform_on_compact {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) (P : ℝ → X → Prop)
    (h : ∀ y ∈ K, ∀ᶠ p in (𝓝[>] (0 : ℝ)) ×ˢ (𝓝 y), P p.1 p.2) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ K, P t x := by
  refine hK.induction_on (p := fun S =>
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ S, P t x) ?_ ?_ ?_ ?_
  · simp
  · intro s u hsu hu
    exact hu.mono fun _ h' x hx => h' x (hsu hx)
  · intro s u hs hu
    filter_upwards [hs, hu] with t ht ht' x hx
    exact hx.elim (ht x) (ht' x)
  · intro y hy
    obtain ⟨u, hu, v, hv, huv⟩ := Filter.mem_prod_iff.mp (h y hy)
    refine ⟨v, mem_nhdsWithin_of_mem_nhds hv, ?_⟩
    filter_upwards [hu] with t ht x hx
    exact @huv (t, x) ⟨ht, hx⟩

/-- Absolute convergence is uniform over compact sets, including diagonals. -/
theorem det_uniform {K : Set (Fin n → ℝ)} (hK : IsCompact K) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ K, ‖(gram t x).det - (profile x : ℂ)‖ < η := by
  refine uniform_on_compact hK (fun t x => ‖(gram t x).det - (profile x : ℂ)‖ < η) ?_
  intro y _
  let L := (𝓝[>] (0 : ℝ)) ×ˢ (𝓝 y)
  have ht : Tendsto Prod.fst L (𝓝 (0 : ℝ)) := tendsto_fst.mono_right nhdsWithin_le_nhds
  have hp : ∀ᶠ p in L, 0 < p.1 :=
    tendsto_fst.eventually (show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from self_mem_nhdsWithin)
  have hx : Tendsto Prod.snd L (𝓝 y) := tendsto_snd
  have hg := det_tendsto (x := Prod.snd) (y := y) ht hp
    (fun i => ((continuous_apply i).tendsto y).comp hx)
  have hd := (hg.sub ((profile_continuous.tendsto y).comp hx).ofReal).norm
  rw [sub_self, norm_zero] at hd
  have hb : ∀ᶠ p in L, ‖(gram p.1 p.2).det - (profile p.2 : ℂ)‖ < η :=
    hd.eventually (gt_mem_nhds hη)
  exact hb

end RiemannResearch.Analysis.ZetaFockScaling
