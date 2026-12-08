import RiemannResearch.RH.WeilExplicitFormula.LinAlg.Sylvester
import RiemannResearch.Probability.ContinuousProjectionCompression
import RiemannResearch.RH.WeilExplicitFormula.Tail.RankOne
import Mathlib.Analysis.Matrix.Order
import Mathlib.Order.Interval.Finset.Fin

/-!
# Comparing finite Hermitian window compressions

The min–max argument uses the positive spectral subspace above a threshold
and Sylvester's dimension bound. Source: user-provided finite-window comparison.
The two global Gram matrices may differ. A change to orthonormal coordinates
is made separately for each dictionary.
-/

noncomputable section
open Matrix RHLinalg Finset
open scoped MatrixOrder BigOperators ComplexOrder
namespace RiemannResearch.WindowComparison

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Mat (ι : Type*) := Matrix ι ι ℂ

def energy (x : ι → ℂ) := ∑ i, ‖x i‖^2

omit [DecidableEq ι] in
private theorem energy_pos {x : ι → ℂ} (h : x ≠ 0) : 0 < energy x := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by simpa [funext_iff] using h
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ i, pow_pos (norm_pos_iff.mpr hi) _⟩

private theorem positive_above {A : Mat ι} (hA : A.IsHermitian) (t : ℝ)
    {W : Submodule ℂ (ι → ℂ)} (hw : ∀ x ∈ W, x ≠ 0 → t * energy x < hermForm A x) :
    Module.finrank ℂ W ≤ posIndexAbove hA t := by
  let P := specMap hA (fun r => (r-t)⁺)
  have hp : P.PosSemidef := specMap_posSemidef hA (fun _ => posPart_nonneg _)
  have he (x : ι → ℂ) : hermForm A x - t * energy x ≤ hermForm P x := by
    have hi := hermForm_specMap hA id x
    rw [specMap_id] at hi
    change hermForm A x = _ at hi
    have hj := hermForm_specMap hA (fun r => (r-t)⁺) x
    change hermForm P x = _ at hj
    rw [hi, hj, energy, ← sum_normSq_unitary_mulVec hA x, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => by
      rw [← sub_mul]
      exact mul_le_mul_of_nonneg_right (le_posPart _) (sq_nonneg _)
  have h := finrank_le_posIndex_of_posDefOn hp.isHermitian
    (W := W) (fun x hx hn => (sub_pos.mpr (hw x hx hn)).trans_le (he x))
  rw [posIndex_eq_rank_of_posSemidef hp] at h
  exact h.trans_eq (finrank_range_truncPos hA t)

private theorem ordered_le_of_threshold {A B : Mat ι} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (U : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (j : Fin (Fintype.card ι)) (s : ℝ)
    (h : ∀ x ≠ 0, s * energy x < hermForm B x →
      hA.eigenvalues₀ j * energy (U x) < hermForm A (U x)) :
    hB.eigenvalues₀ j ≤ s := by
  classical
  let t := hA.eigenvalues₀ j
  have count : posIndexAbove hB s ≤ posIndexAbove hA t := by
    let W := LinearMap.range (specMap hB (fun r => (r-s)⁺)).mulVecLin
    have inW : ∀ x ∈ W, x ≠ 0 → s * energy x < hermForm B x :=
      hermForm_gt_on_range_truncPos hB s
    rw [← finrank_range_truncPos hB s]
    change Module.finrank ℂ W ≤ _
    rw [(U.submoduleMap W).finrank_eq]
    apply positive_above hA t
    rintro _ ⟨x,hx,rfl⟩ hn
    have hxn : x ≠ 0 := fun he => hn (by simp [he])
    exact h x hxn (inW x hx hxn)
  by_contra! hlt
  unfold posIndexAbove at count
  rw [card_eigenvalues_reindex, card_eigenvalues_reindex] at count
  let S := Finset.univ.filter fun k => s < hB.eigenvalues₀ k
  let T := Finset.univ.filter fun k => t < hA.eigenvalues₀ k
  have hl : Iic j ⊆ S := by
    intro k hk
    exact mem_filter.mpr ⟨mem_univ _,hlt.trans_le (hB.eigenvalues₀_antitone (mem_Iic.mp hk))⟩
  have hu : T ⊆ Iio j := by
    intro k hk
    apply mem_Iio.mpr
    by_contra! hkj
    exact (not_lt_of_ge (hA.eigenvalues₀_antitone hkj)) (mem_filter.mp hk).2
  have hfalse := (card_le_card hl).trans (count.trans (card_le_card hu))
  simp at hfalse

/-- Loewner order gives coordinatewise order of the descending spectra. -/
theorem _root_.Matrix.IsHermitian.eigenvalues₀_le_of_sub_posSemidef
    {A B : Mat ι} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAB : (B - A).PosSemidef) (j : Fin (Fintype.card ι)) :
    hA.eigenvalues₀ j ≤ hB.eigenvalues₀ j := by
  apply ordered_le_of_threshold hB hA (LinearEquiv.refl ℂ (ι → ℂ)) j
  intro x _ hx
  have hn := hermForm_nonneg_of_posSemidef hAB x
  rw [hermForm_sub] at hn
  simpa only [LinearEquiv.refl_apply] using
    hx.trans_le (sub_nonneg.mp hn)

private theorem ordered_upper {A B : Mat ι} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (U : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)) {c : ℝ} (hc : 0 < c)
    (hr : ∀ x ≠ 0, hermForm B x / energy x ≤ c * (hermForm A (U x) / energy (U x))) :
    ∀ j, hB.eigenvalues₀ j ≤ c*hA.eigenvalues₀ j := by
  intro j
  apply ordered_le_of_threshold hA hB U j
  intro x hx h
  have hu : U x ≠ 0 := fun e => hx (U.injective (e.trans (map_zero U).symm))
  exact (lt_div_iff₀ (energy_pos hu)).mp ((mul_lt_mul_iff_right₀ hc).mp
    (((lt_div_iff₀ (energy_pos hx)).mpr h).trans_le (hr x hx)))

/-- An orthonormalization in coefficient space, constructed for every positive Gram matrix. -/
theorem exists_frame {G : Mat ι} (hG : G.PosDef) :
    ∃ J : (Mat ι)ˣ, (J : Mat ι)ᴴ * G * J = 1 := by
  let P := CFC.sqrt G
  have hs : P^2 = G := CFC.sq_sqrt G hG.posSemidef.nonneg
  have hu : IsUnit P := (isUnit_pow_iff (by decide : 2 ≠ 0)).mp (hs ▸ hG.isUnit)
  obtain ⟨u,he⟩ := hu
  have hg : (u:Mat ι)ᴴ * (u:Mat ι) = G := by
    rw [he, (CFC.sqrt_nonneg G).posSemidef.isHermitian.eq, ← sq, hs]
  refine ⟨u⁻¹,?_⟩
  rw [← hg, ← Matrix.mul_assoc, ← Matrix.conjTranspose_mul, Units.mul_inv,
    Matrix.conjTranspose_one, Matrix.one_mul, Units.mul_inv]

def frame {G : Mat ι} (hG : G.PosDef) := (exists_frame hG).choose

def compression {G : Mat ι} (hG : G.PosDef) (H : Mat ι) : Mat ι :=
  (frame hG : Mat ι)ᴴ * H * frame hG

theorem compression_pos {G H : Mat ι} (hG : G.PosDef) (hH : H.PosSemidef) :
    (compression hG H).PosSemidef := hH.conjTranspose_mul_mul_same _

private def coordinates (J : (Mat ι)ˣ) : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ) :=
  LinearEquiv.ofLinear (J:Mat ι).mulVecLin (↑J⁻¹ : Mat ι).mulVecLin
    (by apply LinearMap.ext; intro x; change (J:Mat ι) *ᵥ ((↑J⁻¹:Mat ι) *ᵥ x) = x
        rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec])
    (by apply LinearMap.ext; intro x; change (↑J⁻¹:Mat ι) *ᵥ ((J:Mat ι) *ᵥ x) = x
        rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec])

private theorem frame_energy {G : Mat ι} (hg : G.PosDef) (x : ι → ℂ) :
    hermForm G (coordinates (frame hg) x) = energy x := by
  change hermForm G ((frame hg : Mat ι) *ᵥ x) = _
  rw [← hermForm_conj, frame, (exists_frame hg).choose_spec, hermForm_one, energy]

private def coefficientChange {G G' : Mat ι} (hg : G.PosDef) (hg' : G'.PosDef) :
    (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ) :=
  (coordinates (frame hg')).trans (coordinates (frame hg)).symm

private theorem coefficientChange_coord {G G' : Mat ι} (hg : G.PosDef) (hg' : G'.PosDef)
    (x : ι → ℂ) :
    coordinates (frame hg) (coefficientChange hg hg' x) = coordinates (frame hg') x :=
  (coordinates (frame hg)).apply_symm_apply (coordinates (frame hg') x)

private theorem compression_form {G : Mat ι} (hg : G.PosDef) (H : Mat ι) (x : ι → ℂ) :
    hermForm (compression hg H) x = hermForm H (coordinates (frame hg) x) := by
  change hermForm ((frame hg : Mat ι)ᴴ * H * (frame hg : Mat ι)) x =
    hermForm H ((frame hg : Mat ι) *ᵥ x)
  exact hermForm_conj H (frame hg : Mat ι) x

/-- Compare a single ordered eigenvalue by transferring strict superlevel
subspaces of the two generalized Rayleigh quotients in coefficient coordinates. -/
theorem compression_eigen_le_of_threshold {G G' H H' : Mat ι}
    (hg : G.PosDef) (hg' : G'.PosDef) (hh : H.PosSemidef) (hh' : H'.PosSemidef)
    (j : Fin (Fintype.card ι)) (s : ℝ)
    (h : ∀ z ≠ 0, s * hermForm G' z < hermForm H' z →
      (compression_pos hg hh).isHermitian.eigenvalues₀ j * hermForm G z < hermForm H z) :
    (compression_pos hg' hh').isHermitian.eigenvalues₀ j ≤ s := by
  let U := coefficientChange hg hg'
  apply ordered_le_of_threshold (compression_pos hg hh).isHermitian
    (compression_pos hg' hh').isHermitian U j s
  intro x hx hpos
  let z := coordinates (frame hg') x
  have hz : z ≠ 0 := fun e => hx ((coordinates (frame hg')).injective
    (e.trans (map_zero _).symm))
  have he : coordinates (frame hg) (U x) = z := coefficientChange_coord hg hg' x
  rw [← frame_energy hg' x, compression_form] at hpos
  rw [← frame_energy hg (U x), compression_form, he]
  exact h z hz hpos

private theorem rayleigh_div_bound {u v m n a b : ℝ} (hv : 0 ≤ v) (hn : 0 < n)
    (ha : 0 < a) (hb : 0 < b) (huv : u ≤ b * v) (hnm : a * n ≤ m) :
    u / m ≤ (b / a) * (v / n) := by
  calc
    u / m ≤ b * v / (a * n) := div_le_div₀ (mul_nonneg hb.le hv) huv (mul_pos ha hn) hnm
    _ = _ := by simp only [div_eq_mul_inv, _root_.mul_inv_rev]; ring

private theorem compression_rayleigh {G G' H H' : Mat ι} (hg : G.PosDef) (hg' : G'.PosDef)
    (hh : H.PosSemidef) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hglobal : ∀ z, a * hermForm G z ≤ hermForm G' z)
    (hlocal : ∀ z, hermForm H' z ≤ b * hermForm H z) (x : ι → ℂ) (hx : x ≠ 0) :
    hermForm (compression hg' H') x / energy x ≤
      (b / a) * (hermForm (compression hg H) (coefficientChange hg hg' x) /
        energy (coefficientChange hg hg' x)) := by
  let U : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ) := coefficientChange hg hg'
  let z : ι → ℂ := coordinates (frame hg') x
  have e (A : Mat ι) : hermForm A (coordinates (frame hg) (U x)) = hermForm A z :=
    congrArg (hermForm A) (coefficientChange_coord hg hg' x)
  have en : hermForm G z = energy (U x) := (e G).symm.trans (frame_energy hg (U x))
  have em : hermForm G' z = energy x := frame_energy hg' x
  have hn : U x ≠ 0 := fun h => hx (U.injective (h.trans (map_zero U).symm))
  have hglob := hglobal z
  rw [en, em] at hglob
  have hcomp : hermForm (compression hg H) (U x) = hermForm H z :=
    (compression_form hg H (U x)).trans (e H)
  have hcomp' : hermForm (compression hg' H') x = hermForm H' z := compression_form hg' H' x
  change hermForm (compression hg' H') x / energy x ≤
    (b / a) * (hermForm (compression hg H) (U x) / energy (U x))
  rw [hcomp', hcomp]
  exact rayleigh_div_bound (hermForm_nonneg_of_posSemidef hh z) (energy_pos hn) ha hb
    (hlocal z) hglob

/-- One-sided generalized Courant–Fischer comparison in separately normalized coordinates. -/
theorem compression_eigen_upper {G G' H H' : Mat ι} (hg : G.PosDef) (hg' : G'.PosDef)
    (hh : H.PosSemidef) (hh' : H'.PosSemidef) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hglobal : ∀ z, a * hermForm G z ≤ hermForm G' z)
    (hlocal : ∀ z, hermForm H' z ≤ b * hermForm H z) (j : Fin (Fintype.card ι)) :
    (compression_pos hg' hh').isHermitian.eigenvalues₀ j ≤
      (b / a) * (compression_pos hg hh).isHermitian.eigenvalues₀ j :=
  ordered_upper (A := compression hg H) (B := compression hg' H')
    (compression_pos hg hh).isHermitian (compression_pos hg' hh').isHermitian
    (coefficientChange hg hg') (div_pos hb ha)
    (compression_rayleigh hg hg' hh ha hb hglobal hlocal) j

theorem traceNorm_eq_trace {A : Mat ι} (hA : A.PosSemidef) :
    Zeta23.Tail.traceNorm hA.isHermitian = rtrace A := by
  rw [Zeta23.Tail.traceNorm_def, rtrace_eq_sum_eigenvalues hA.isHermitian]
  exact sum_congr rfl fun i _ => abs_of_nonneg (hA.eigenvalues_nonneg i)

theorem spectral_moments_upper {A B : Mat ι} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {c : ℝ} (_hc : 0 ≤ c)
    (he : ∀ j, hB.isHermitian.eigenvalues₀ j ≤ c * hA.isHermitian.eigenvalues₀ j) :
    rtrace B ≤ c*rtrace A ∧ frobSq B ≤ c^2*frobSq A := by
  have e (i : ι) : hB.isHermitian.eigenvalues i ≤ c * hA.isHermitian.eigenvalues i :=
    he ((eigEquiv (n := ι)).symm i)
  constructor
  · rw [rtrace_eq_sum_eigenvalues hB.isHermitian, rtrace_eq_sum_eigenvalues hA.isHermitian, mul_sum]
    exact sum_le_sum fun i _ => e i
  · rw [frobSq_hermitian_eq_sum_sq_eigenvalues hB.isHermitian,
      frobSq_hermitian_eq_sum_sq_eigenvalues hA.isHermitian, mul_sum]
    exact sum_le_sum fun i _ => by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (hB.eigenvalues_nonneg i) (e i) _

omit [Fintype ι] [DecidableEq ι] in
private theorem prod_dist_bound (z : ι → ℂ) (S : Finset ι) :
    ‖(∏ i ∈ S, (1+z i))-1‖ ≤ Real.exp (∑ i ∈ S, ‖z i‖)-1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi, sum_insert hi, Real.exp_add]
    let P := ∏ j ∈ S, (1+z j)
    let u := Real.exp (∑ j ∈ S, ‖z j‖)
    have h1 : ‖1+z i‖ ≤ 1+‖z i‖ := by simpa using norm_add_le (1:ℂ) (z i)
    have h2 : 1+‖z i‖ ≤ Real.exp ‖z i‖ := by simpa [add_comm] using Real.add_one_le_exp ‖z i‖
    change ‖(1+z i)*P-1‖ ≤ Real.exp ‖z i‖ *u-1
    calc
      _ = ‖(1+z i)*(P-1)+z i‖ := by congr 1; ring
      _ ≤ ‖1+z i‖ * ‖P-1‖ + ‖z i‖ := by
        simpa only [norm_mul] using (norm_add_le ((1+z i)*(P-1)) (z i))
      _ ≤ (1+‖z i‖)*(u-1)+‖z i‖ := add_le_add_left
        (mul_le_mul h1 ih (norm_nonneg _) (by positivity)) _
      _ = (1+‖z i‖)*u-1 := by ring
      _ ≤ _ := sub_le_sub_right (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le) _

theorem det_distance_le_exp_trace {A : Mat ι} (hA : A.PosSemidef) (w : ℂ) :
    ‖(1 + w • A).det - 1‖ ≤ Real.exp (‖w‖*rtrace A)-1 := by
  rw [hA.isHermitian.det_one_add_smul_eq_prod_complex]
  have hh := prod_dist_bound (fun i => w*(hA.isHermitian.eigenvalues i:ℂ)) univ
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hA.eigenvalues_nonneg _),
    ← mul_sum, rtrace_eq_sum_eigenvalues hA.isHermitian] using hh

open Filter in
theorem trace_zero_transfer {K : ℝ} {a b : ℕ → ℝ} (hK : 0 < K)
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (h : ∀ n, K⁻¹ * a n ≤ b n ∧ b n ≤ K * a n) :
    Tendsto a atTop (nhds 0) ↔ Tendsto b atTop (nhds 0) := by
  constructor
  · intro hlim
    exact squeeze_zero hb (fun n => (h n).2) (by simpa using hlim.const_mul K)
  · intro hlim
    apply squeeze_zero ha _ (by simpa using hlim.const_mul K)
    intro n
    have h1 := (h n).1
    rw [inv_mul_eq_div, div_le_iff₀ hK] at h1
    simpa only [mul_comm] using h1

open Filter in
theorem det_tendsto_one {n : ℕ → ℕ} (A : (k : ℕ) → Mat (Fin (n k)))
    (hA : ∀ k, (A k).PosSemidef) (h : Tendsto (fun k => rtrace (A k)) atTop (nhds 0)) (w : ℂ) :
    Tendsto (fun k => (1 + w • A k).det) atTop (nhds 1) := by
  have hlim : Tendsto (fun k => Real.exp (‖w‖*rtrace (A k))-1) atTop (nhds 0) := by
    simpa using ((Real.continuous_exp.tendsto _).comp (h.const_mul ‖w‖)).sub_const 1
  have hz := squeeze_zero_norm (fun k => det_distance_le_exp_trace (hA k) w) hlim
  simpa using hz.add_const 1

/-- Eigenvalue comparison controls the trace norm and the squared Hilbert–Schmidt norm. -/
theorem trace_and_HS_bounds {A B : Mat ι} (ha : A.PosSemidef) (hb : B.PosSemidef)
    {K : ℝ} (hK : 0 < K) (e : ∀ j,
      K⁻¹ * ha.isHermitian.eigenvalues₀ j ≤ hb.isHermitian.eigenvalues₀ j ∧
        hb.isHermitian.eigenvalues₀ j ≤ K * ha.isHermitian.eigenvalues₀ j) :
    (K⁻¹ * rtrace A ≤ rtrace B ∧ rtrace B ≤ K * rtrace A) ∧
      ((K^2)⁻¹ * frobSq A ≤ frobSq B ∧ frobSq B ≤ K^2 * frobSq A) := by
  have hup := spectral_moments_upper ha hb hK.le fun j => (e j).2
  have hlo := spectral_moments_upper hb ha hK.le (fun j => by
    have h := (e j).1
    rw [inv_mul_eq_div, div_le_iff₀ hK] at h
    simpa only [mul_comm] using h)
  refine ⟨⟨?_,hup.1⟩,⟨?_,hup.2⟩⟩
  · rw [inv_mul_eq_div, div_le_iff₀ hK]
    simpa only [mul_comm] using hlo.1
  · rw [inv_mul_eq_div, div_le_iff₀ (sq_pos_of_pos hK)]
    simpa only [mul_comm] using hlo.2

open Filter in
theorem empty_traceNorm_iff {n : ℕ → ℕ} {A B : (m : ℕ) → Mat (Fin (n m))}
    (a : ∀ m, (A m).PosSemidef) (b : ∀ m, (B m).PosSemidef) {K : ℝ} (hK : 0 < K)
    (e : ∀ m j, K⁻¹ * (a m).isHermitian.eigenvalues₀ j ≤ (b m).isHermitian.eigenvalues₀ j ∧
      (b m).isHermitian.eigenvalues₀ j ≤ K * (a m).isHermitian.eigenvalues₀ j) :
    Tendsto (fun m => Zeta23.Tail.traceNorm (a m).isHermitian) atTop (nhds 0) ↔
      Tendsto (fun m => Zeta23.Tail.traceNorm (b m).isHermitian) atTop (nhds 0) := by
  apply trace_zero_transfer hK (fun m => Zeta23.Tail.traceNorm_nonneg _)
    (fun m => Zeta23.Tail.traceNorm_nonneg _)
  intro m
  rw [traceNorm_eq_trace (a m), traceNorm_eq_trace (b m)]
  exact (trace_and_HS_bounds (a m) (b m) hK (e m)).1

end RiemannResearch.WindowComparison
