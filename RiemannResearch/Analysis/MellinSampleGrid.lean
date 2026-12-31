import RiemannResearch.Analysis.MellinSampleProjection
import RiemannResearch.Analysis.MellinSampleSharp
import RiemannResearch.Analysis.MellinSampleRows
import RiemannResearch.Analysis.MellinSampleAlternation
import RiemannResearch.Analysis.MellinSampleUniqueness
import RiemannResearch.Analysis.MellinSampleGaussian
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sign balance on centered half-period grids

Use the sharp angular Jensen estimate for the entire projection through
each base point. A repeated sign costs one distinct zero of this real
projection. Exact zeros at grid points are avoided almost everywhere.
-/
noncomputable section
open Filter MeasureTheory Set
namespace RiemannResearch.Analysis.UnitProbe.MellinSampling
open MellinSampleRows MellinSampleAlternation MellinSampleSharp

private theorem grid_ae {P Q : Law} (hne : P ≠ Q) (d : ℝ) :
    ∀ᵐ x ∂volume, ∀ k : ℤ, gap P Q (x + k * d) ≠ 0 := by
  apply ae_all_iff.mpr
  intro k
  exact (measurePreserving_add_right volume ((k:ℝ)*d)).quasiMeasurePreserving.ae
    (gap_ae (gap_nonzero hne))

private theorem signed_index (k n : ℕ) :
    (-1 : ℝ) ^ ((k:ℤ) - ↑(2*n)) = (-1 : ℝ)^k := by
  rw [zpow_sub₀ (by norm_num : (-1:ℝ) ≠ 0), zpow_natCast, zpow_natCast,
    pow_mul, neg_one_sq, one_pow, div_one]

theorem grid_bound {P Q : Law} (hne : P ≠ Q) :
    ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) (Real.pi/carrier)), ∀ᶠ n : ℕ in atTop,
      |row (Real.pi/carrier) (gap P Q) n x| / (4*(n:ℝ)) ≤ 0.000000377192 := by
  let d := Real.pi/carrier
  obtain ⟨hc,hc'⟩ := carrier_bound MellinSampleGaussian.shift_bounds.1
  have hd : 0 < d := div_pos Real.pi_pos hc
  have ha : 0 < bandHalf := half_pos (Real.log_pos (lt_add_of_pos_right _ (Real.exp_pos _)))
  let b := 2*0.000000377191/d
  have hb : 2*Real.exp 1*bandHalf/Real.pi < b := by
    unfold b d
    field_simp
    linarith
  have hb' : b * d = 2*0.000000377191 := div_mul_cancel₀ _ hd.ne'
  filter_upwards [ae_restrict_of_ae (grid_ae hne d), ae_restrict_mem measurableSet_Ioc]
    with x hx hxd
  obtain ⟨f,C,hf,hC,hg,him,hval⟩ := projection P Q x
  have hn : f x ≠ 0 := by
    have hn' : gap P Q x ≠ 0 := by simpa using hx 0
    have h0 : gap P Q x = (f x).re := by simpa using hval 0
    intro h
    exact hn' (by rw [h0,h,Complex.zero_re])
  let G := fun t : ℝ => (f t).re
  have hG : Continuous G := Complex.continuous_re.comp (hf.continuous.comp Complex.continuous_ofReal)
  have hcount := sharp_count f hf hC ha.le hg ⟨x,hn⟩ hb
  obtain ⟨r,hr⟩ := eventually_atTop.1 hcount
  obtain ⟨N,hN⟩ := exists_nat_gt (r / d)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (1000000000000 : ℕ)] with n hN' hn'
  have hn1 : (1000000000000:ℝ) ≤ n := by exact_mod_cast hn'
  have hn0 : (0:ℝ) < n := by linarith
  let R := 2*(n:ℝ)*d+d
  have hrR : r ≤ R := by
    have hn2 : r/d < (n:ℝ) := hN.trans_le (Nat.cast_le.mpr hN')
    unfold R
    nlinarith [(div_lt_iff₀ hd).mp hn2]
  let v := x - 2*(n:ℝ)*d
  have hl : -R ≤ v := by unfold R v; linarith [hxd.1]
  have hu : v + ((4*n:ℕ):ℝ)*d ≤ R := by
    have hx' : x ≤ d := hxd.2
    unfold R v
    push_cast
    linarith
  have he (k : ℕ) : v + k*d = x + ((↑k - ↑(2*n) : ℤ):ℝ) * d := by
    unfold v
    push_cast
    ring
  have hv (k : ℕ) (_ : k < 4*n) :
      gap P Q (v+k*d) = (-1:ℝ)^k * G (v+k*d) := by
    rw [he]
    have h := hval ((k:ℤ) - ↑(2*n))
    rw [signed_index] at h
    exact h
  have hz (k : ℕ) (_ : k < 4*n) : gap P Q (v+k*d) ≠ 0 := by
    rw [he]
    exact hx _
  obtain ⟨S,hS,hS'⟩ := alternate hd hl hu G (gap P Q) hG hv hz
  have hs : (S.card : ℝ) ≤ b * R := by
    apply hr R hrR
    intro t ht
    obtain ⟨ht',h₀⟩ := hS t ht
    exact ⟨ht', Complex.ext h₀ (him t)⟩
  apply (div_le_iff₀ (by positivity : 0 < 4*(n:ℝ))).mpr
  apply hS'.trans
  rw [show b*R = 2*(n:ℝ)*(b*d)+b*d by unfold R; ring, hb'] at hs
  linarith

end RiemannResearch.Analysis.UnitProbe.MellinSampling
