import RiemannResearch.Analysis.IntegratedThetaGaussianLocalization

/-! # Large values of the unsmoothed integrated-zero trace below every cutoff

Every actual zero to the right of the critical line gives power growth near
each sufficiently large logarithmic cutoff. The calculation concerns the
integrated zero trace. Relating it to Chebyshev's functions is a separate
explicit formula. -/

noncomputable section
open scoped BigOperators
namespace RiemannResearch.Analysis.IntegratedThetaHeatTrace

/-- Strict exponential separation with a threshold obtained from exp(x) ≥ 1+x. -/
theorem eventual_exponential_gap (A C q ell : ℝ) (hA : 0 < A) (hC : 0 ≤ C)
    (hgap : ell < q) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ t : ℝ, V ≤ t → C*Real.exp (ell*t) < A*Real.exp (q*t) := by
  let V := (C/A)/(q-ell)
  have hd : 0 < q-ell := sub_pos.mpr hgap
  refine ⟨V, div_nonneg (div_nonneg hC hA.le) hd.le, fun t ht => ?_⟩
  have hc : C ≤ (t*(q-ell))*A := (div_le_iff₀ hA).mp ((div_le_iff₀ hd).mp ht)
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((q-ell)*t)) hA.le
  have hg : C < A * Real.exp ((q-ell)*t) := by nlinarith
  have h := mul_lt_mul_of_pos_right hg (Real.exp_pos (ell*t))
  rw [mul_assoc A, ← Real.exp_add, show (q-ell)*t+ell*t=q*t by ring] at h
  exact h

/-- A fixed finite set of shifts, with explicit dominance, provides an
unsmoothed point near every large cutoff T. -/
theorem positive_at_all_targets (ρ₀ : ActualZero) (b ell k h : ℝ)
    (hb : 0 < b) (he : ell < rate b ρ₀) (hk : 0 ≤ k)
    (herror : 1/2-k*h+b*(k+1/2)^2 ≤ ell) :
    ∃ B V : ℝ, 0 ≤ B ∧ 0 ≤ V ∧ ∀ T : ℝ, B+V+1 ≤ T →
      ∃ r : ℝ, 0 ≤ r ∧ r ≤ B ∧ ∃ u : ℝ,
        |u-(T-r)| ≤ h*(T-r) ∧ Real.exp (ell*(T-r)) < trace 0 u := by
  classical
  let M := ∑' ρ : ActualZero, coeffRe ρ
  have hM : 0 ≤ M := tsum_nonneg fun ρ => (coeffRe_pos ρ).le
  obtain ⟨S,hpos,hS⟩ := finite_shift_lower b ell hb ρ₀ he
  let B := ∑ r ∈ S, r
  have hB : 0 ≤ B := Finset.sum_nonneg fun r hr => (hpos r hr).le
  have hA : 0 < coeffRe ρ₀/15 := div_pos (coeffRe_pos ρ₀) (by norm_num)
  obtain ⟨V,hV,hg⟩ := eventual_exponential_gap (coeffRe ρ₀/15) (1+6*M) (rate b ρ₀) ell
    hA (by positivity) he
  refine ⟨B,V,hB,hV,fun T hT => ?_⟩
  obtain ⟨r,hr,hread⟩ := hS T (by linarith)
  have hrB : r ≤ B := Finset.single_le_sum (f:=fun r : ℝ => r)
    (fun x hx => (hpos x hx).le) hr
  let t := T-r
  have htV : V ≤ t := by dsimp [t]; linarith
  have ht := hV.trans htV
  have hread' : coeffRe ρ₀/15 * Real.exp (rate b ρ₀*t) -
    M*(2*Real.exp (ell*t)) ≤ trace b t := hread ht
  have htail : Real.exp (t/2-k*(h*t)+b*t*(k+1/2)^2) ≤ Real.exp (ell*t) := by
    apply Real.exp_le_exp.mpr
    have hx := mul_le_mul_of_nonneg_right herror ht
    nlinarith only [hx]
  have htail' := mul_le_mul_of_nonneg_left htail (show 0 ≤ 4*M by positivity)
  have hlarge := hg t htV
  have hmargin : Real.exp (ell*t) + 4*M*Real.exp (t/2-k*(h*t)+b*t*(k+1/2)^2) <
      trace b t := by nlinarith only [hread',hlarge,htail']
  obtain ⟨u,hu,hv⟩ := exists_positive_trace_zero b t k (h*t) (Real.exp (ell*t))
    hb.le ht hk (Real.exp_pos _).le hmargin
  exact ⟨r,(hpos r hr).le,hrB,u,hu,hv⟩

/-- A sufficiently small positive heat scale preserves any strict displacement
threshold. The same choice absorbs the Gaussian tail with radius ηt/2. -/
theorem choose_scale (ρ : ActualZero) (ell η : ℝ) (hη : 0 < η) (he : 0 ≤ ell)
    (hg : ell < displacement ρ) :
    ∃ b k : ℝ, 0 < b ∧ 0 ≤ k ∧ ell < rate b ρ ∧
      1/2-k*(η/2)+b*(k+1/2)^2 ≤ ell := by
  let k := 4/η
  let s := displacement ρ ^ 2 - (ρ : ℂ).im^2
  let A := |s| + (k+1/2)^2 + 1
  have hA : 0 < A := by dsimp [A]; positivity
  have hη' : η ≠ 0 := ne_of_gt hη
  have hk : 0 ≤ k := div_nonneg (by norm_num) hη.le
  have hkk : k*(η/2)=2 := by dsimp [k]; field_simp <;> ring
  let m := min 1 (displacement ρ - ell)
  have hm : 0 < m := lt_min (by norm_num) (sub_pos.mpr hg)
  let b := m/(2*A)
  have hb : 0 < b := div_pos hm (by positivity)
  have hbA : b*A = m/2 := by dsimp [b]; field_simp <;> ring
  have hbs := mul_le_mul_of_nonneg_left (show |s| ≤ A by dsimp [A]; linarith [sq_nonneg (k+1/2)]) hb.le
  have hbk := mul_le_mul_of_nonneg_left (show (k+1/2)^2 ≤ A by
    dsimp [A]; linarith [abs_nonneg s]) hb.le
  have hneg := mul_le_mul_of_nonneg_left (neg_abs_le s) hb.le
  have hm₁ : m ≤ 1 := min_le_left _ _
  have hm₂ : m ≤ displacement ρ - ell := min_le_right _ _
  refine ⟨b,k,hb,hk,?_,?_⟩
  · change ell < displacement ρ + b*s
    nlinarith
  · rw [hkk]
    linarith

/-- If an actual zero has displacement δ>0 then every sufficiently large
logarithmic cutoff U contains an unsmoothed trace value exceeding exp(lam U).
The location is [ (1-2η)U, U ]. -/
theorem positive_below_every_cutoff (ρ : ActualZero) (η lam : ℝ) (hη : 0 < η)
    (hη' : η < 1) (hlam : 0 ≤ lam) (hgap : lam < (1-η)*displacement ρ) :
    ∃ U₀ : ℝ, ∀ U : ℝ, U₀ ≤ U → ∃ u : ℝ,
      (1-2*η)*U ≤ u ∧ u ≤ U ∧ Real.exp (lam*U) < trace 0 u := by
  have hηp : 0 < 1-η := sub_pos.mpr hη'
  have hq := (div_lt_iff₀ hηp).mpr (show lam < displacement ρ*(1-η) by linarith)
  obtain ⟨ell,hl,he⟩ := exists_between hq
  have hlamGap : lam < (1-η)*ell := by
    have hx := (div_lt_iff₀ hηp).mp hl; linarith
  have hell : 0 < ell := lt_of_le_of_lt (div_nonneg hlam hηp.le) hl
  obtain ⟨b,k,hb,hk,hrate,herror⟩ := choose_scale ρ ell η hη hell.le he
  obtain ⟨B,V,hB,hV,hS⟩ := positive_at_all_targets ρ b ell k (η/2) hb hrate hk herror
  let U₀ := max 0 (max ((B+V+1)/(1-η)) (max (2*B/η) (ell*B/((1-η)*ell-lam))))
  refine ⟨U₀,fun U hU => ?_⟩
  have hh : 0 ≤ U ∧ ((B+V+1)/(1-η) ≤ U ∧
       (2*B/η ≤ U ∧ ell*B/((1-η)*ell-lam) ≤ U)) := by
    simpa only [U₀,max_le_iff] using hU
  have hT := (div_le_iff₀ hηp).mp hh.2.1
  have hBU := (div_le_iff₀ hη).mp hh.2.2.1
  have hGU := (div_le_iff₀ (sub_pos.mpr hlamGap)).mp hh.2.2.2
  let T := (1-η)*U
  have hT' : B+V+1 ≤ T := by dsimp [T]; linarith
  obtain ⟨r,hr,hrB,u,hu,hval⟩ := hS T hT'
  have ht : 0 ≤ T-r := by linarith
  have htU : T-r ≤ U := by
    dsimp [T]; nlinarith [mul_nonneg hη.le hh.1]
  have hR := mul_le_mul_of_nonneg_left htU (show 0 ≤ η/2 by positivity)
  have hlog := mul_le_mul_of_nonneg_left hrB hell.le
  have hab := abs_le.mp hu
  refine ⟨u,?_,?_,?_⟩
  · dsimp [T] at hab hR
    nlinarith only [hab.1,hR,hrB,hBU]
  · dsimp [T] at hab hR
    nlinarith only [hab.2,hR,hr,hη.le,hh.1,mul_nonneg hη.le hh.1]
  · apply lt_of_le_of_lt (Real.exp_le_exp.mpr ?_) hval
    dsimp [T]; nlinarith only [hGU,hlog]

#print axioms positive_below_every_cutoff
end RiemannResearch.Analysis.IntegratedThetaHeatTrace
