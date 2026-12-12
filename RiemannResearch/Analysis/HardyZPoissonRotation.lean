import RiemannResearch.Analysis.HardyZCosineOverlap
import RiemannResearch.Analysis.HardyZPairPacking
import RiemannResearch.RH.WeilExplicitFormula.ZeroSide.Mult
import RiemannResearch.RH.WeilExplicitFormula.ThmD.ZeroSideD

/-!
# Compression of a pair of Poisson rows

The two signs are projected separately. This retains the saving from
a full inner product even at the edges of the sampled interval.
-/
noncomputable section
open MeasureTheory Filter Zeta23 Zeta23.ThmD Real
open scoped Topology
namespace RiemannResearch.Analysis.CriticalSignDetector

open Finset ZeroSide

private theorem rotate_poisson {d : ℕ} {c e δ : ℝ} (hc : 0 < c)
    (x y : ℤ → ℝ) (v w : Fin d → ℂ)
    (vx : ∀ k : Fin d, v k = (x k : ℂ) / (Real.sqrt c : ℂ))
    (wy : ∀ k : Fin d, w k = (y k : ℂ) / (Real.sqrt c : ℂ))
    (hx : HasSum (fun k => x k ^ 2) c) (hy : HasSum (fun k => y k ^ 2) c)
    (hxy : HasSum (fun k => x k * y k) e) (he : δ*c ≤ |e|) :
    rotationBound δ v w := by
  let f : Fin d ↪ ℤ := ⟨fun k => ((k : ℕ) : ℤ), fun a b h => Fin.ext (by
    have h' : ((a : ℕ) : ℤ) = ((b : ℕ) : ℤ) := h
    exact_mod_cast h')⟩
  have hr (a : ℝ) : ‖(a : ℂ) / (Real.sqrt c : ℂ)‖^2 = a^2/c := by
    rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, div_pow, sq_abs, sq_abs, Real.sq_sqrt hc.le]
  refine ⟨e/c, by rwa [abs_div, abs_of_pos hc, le_div_iff₀ hc], ?_, ?_⟩
  · have hh : HasSum (fun k => (x k + y k)^2) (c+c+(e+e)) := by
      convert (hx.add hy).add (hxy.add hxy) using 1
      funext k
      ring
    have h := sum_le_hasSum (univ.map f) (fun i _ => sq_nonneg _) hh
    rw [sum_map] at h
    change ∑ k : Fin d, (x k + y k)^2 ≤ _ at h
    simp_rw [vx, wy, ← add_div, ← Complex.ofReal_add, hr]
    rw [← Finset.sum_div]
    field_simp
    linarith
  · have hh : HasSum (fun k => (x k - y k)^2) (c+c-(e+e)) := by
      rw [show (fun k => (x k - y k)^2) =
          (fun k => x k ^ 2 + y k ^ 2 - (x k*y k + x k*y k)) by funext k; ring]
      exact (hx.add hy).sub (hxy.add hxy)
    have h := sum_le_hasSum (univ.map f) (fun i _ => sq_nonneg _) hh
    rw [sum_map] at h
    change ∑ k : Fin d, (x k - y k)^2 ≤ _ at h
    simp_rw [vx, wy, ← sub_div, ← Complex.ofReal_sub, hr]
    rw [← Finset.sum_div]
    field_simp
    linarith

variable (Z : ZeroConfig) {P : Params} {T : ℝ}

theorem rotation_of_overlap (hP : P.Valid) (h8 : 8 * P.w ≤ P.L T)
    (ha : 0 < (P.atD T).a T) (ha' : (P.atD T).a T ≤ 1)
    (hconj : PhiHatConj T (P.atD T))
    (i j : (blockData Z T (P.atD T) hconj).onLine)
    (he : overlapRate * P.L T ≤ |AdmWindow.VPhiR (P.phiD T)
      (((i.val : ℂ).im) - (j.val : ℂ).im)|) :
    let D := blockData Z T (P.atD T) hconj
    let c := (P.atD T).a T * P.L T ^ 2
    rotationBound overlapRate (D.vhat c i) (D.vhat c j) := by
  let D := blockData Z T (P.atD T) hconj
  let R := P.atD T
  let c := R.a T * P.L T ^ 2
  let x (z : D.onLine) (k : ℤ) := R.phiHatR T ((z.val : ℂ).im - R.tau T k)
  have hL : 0 < P.L T := by linarith [hP.one_le_w]
  have hc : 0 < c := mul_pos ha (pow_pos hL 2)
  have hv (z : D.onLine) (k : Fin (R.d T)) :
      D.vhat c z k = (x z k : ℂ) / (Real.sqrt c : ℂ) := by
    have hz := z.property
    rw [ZeroBlockData.mem_onLine] at hz
    have hz' : (z.val : ℂ).re = 1 / 2 := (mkData_σ_eq_iff Z T _ _ z.val).mp hz
    simp only [ZeroBlockData.vhat,D,blockData,mkData_v,evalVec]
    rw [gammaOf_of_re_eq_half hz', ← Complex.ofReal_sub, GzGp.phiHat_ofReal]
  let A := AdmWindow.VPhiR (P.phiD T) ((i.val : ℂ).im - (j.val : ℂ).im)
  have hxy : HasSum (fun k => x i k * x j k) (P.L T * A) := by
    simp only [x,R,atD_phiHatR hP,atD_tau_eq]
    exact (admWindow_params hP h8).hasSum_vHatR_mul T _ _
  have hh (z : D.onLine) : HasSum (fun k => x z k ^ 2) c :=
    poissonSqD hP h8 (z.val : ℂ).im
  refine rotate_poisson hc (x i) (x j) _ _ (hv i) (hv j) (hh i) (hh j) hxy ?_
  rw [abs_mul, abs_of_pos hL]
  have hr : 0 ≤ overlapRate := by unfold overlapRate; norm_num
  calc
    overlapRate*c ≤ overlapRate*(1 * P.L T ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha' (sq_nonneg _)) hr
    _ = P.L T * (overlapRate * P.L T) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he hL.le

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.rotation_of_overlap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rotation_of_overlap

end RiemannResearch.Analysis.CriticalSignDetector
