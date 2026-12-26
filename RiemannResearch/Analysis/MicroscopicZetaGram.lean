import RiemannResearch.Analysis.ZetaFockScaling
import Mathlib.Tactic

/-!
# Adjacent coherent Gram minors at one fixed positive width

Use the scaling theorem of ZetaFockScaling, with inverse local density t.
All mixed powers retain the order of the gaps. These are deterministic
limits along convergent gap blocks, not asymptotics of empirical moments.
-/
noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.MicroscopicZetaGram
open ZetaFockScaling

def kernel (a t x : ℝ) : ℂ := entry (t * a) (x / a)

theorem gram_entry {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (b x y : ℝ) :
    inner ℂ (ZetaFockKernel.coherent (site (t * a) b (x / a)) (site_re (mul_pos ht ha) b _))
      (ZetaFockKernel.coherent (site (t * a) b (y / a)) (site_re (mul_pos ht ha) b _)) /
        riemannZeta (1 + ((t * a : ℝ) : ℂ)) = kernel a t (y - x) := by
  rw [normalized_inner (mul_pos ht ha), kernel, sub_div]

theorem kernel_eq {a : ℝ} (ha : 0 < a) (t x : ℝ) :
    kernel a t x = riemannZeta (1 + t * ((a : ℂ) + x * Complex.I)) /
      riemannZeta (1 + (t : ℂ) * a) := by
  have hn := Complex.ofReal_ne_zero.mpr ha.ne'
  unfold kernel entry z
  push_cast
  congr 2
  field_simp

variable {α : Type*} {l : Filter α} {t u : α → ℝ} {v a : ℝ}

theorem kernel_limit (ha : 0 < a)
    (ht : Tendsto t l (𝓝 0)) (hp : ∀ᶠ i in l, 0 < t i) (hu : Tendsto u l (𝓝 v)) :
    Tendsto (fun i => kernel a (t i) (u i)) l (𝓝 ((a : ℂ) / (a + v * Complex.I))) := by
  have ht' : Tendsto (fun i => t i * a) l (𝓝 0) := by simpa using ht.mul_const a
  have hp' : ∀ᶠ i in l, 0 < t i * a := hp.mono fun _ h => mul_pos h ha
  have h := entry_tendsto ht' hp' (hu.div_const a)
  have he : 1 / z (v / a) = (a : ℂ) / (a + v * Complex.I) := by
    have hn := Complex.ofReal_ne_zero.mpr ha.ne'
    have hz : z (v / a) = ((a : ℂ) + v * Complex.I) / a := by
      rw [z, Complex.ofReal_div]
      field_simp
    rw [hz, one_div, inv_div]
  rw [he] at h
  exact h

theorem minor_limit (ha : 0 < a)
    (ht : Tendsto t l (𝓝 0)) (hp : ∀ᶠ i in l, 0 < t i) (hu : Tendsto u l (𝓝 v)) :
    Tendsto (fun i => 1 - ‖kernel a (t i) (u i)‖ ^ 2) l
      (𝓝 (v ^ 2 / (a ^ 2 + v ^ 2))) := by
  have hd : 0 < a ^ 2 + v ^ 2 := by positivity
  have he : 1 - ‖(a : ℂ) / (a + v * Complex.I)‖ ^ 2 = v ^ 2 / (a ^ 2 + v ^ 2) := by
    rw [norm_div, div_pow, Complex.sq_norm, Complex.sq_norm]
    simp [Complex.normSq_apply, ← pow_two]
    field_simp
    ring
  rw [← he]
  exact tendsto_const_nhds.sub ((kernel_limit ha ht hp hu).norm.pow 2)

/-- Deterministic mixed moments of the adjacent two-vector Gram minors,
including ties and zero powers. -/
theorem mixed_minor_limit {m : ℕ} (k : Fin m → ℕ) (ha : 0 < a)
    (ht : Tendsto t l (𝓝 0)) (hp : ∀ᶠ i in l, 0 < t i)
    {x : α → Fin m → ℝ} {y : Fin m → ℝ}
    (hx : ∀ j, Tendsto (fun i => x i j) l (𝓝 (y j))) :
    Tendsto (fun i => ∏ j, (1 - ‖kernel a (t i) (x i j)‖ ^ 2) ^ k j) l
      (𝓝 (∏ j, (y j ^ 2 / (a ^ 2 + y j ^ 2)) ^ k j)) := by
  exact tendsto_finsetProd _ fun j _ => (minor_limit ha ht hp (hx j)).pow (k j)

end RiemannResearch.Analysis.MicroscopicZetaGram
