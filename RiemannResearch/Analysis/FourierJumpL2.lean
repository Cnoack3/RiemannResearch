import RiemannResearch.Analysis.FourierJumpMoment

/-! # Translation energy and the half-order form domain, on all of L² -/

noncomputable section
open MeasureTheory Filter Set FourierTransform SchwartzMap
open scoped Real Topology SchwartzMap

namespace RiemannResearch.Analysis.FourierJumpMoment

abbrev FrequencyL2 := Lp ℂ 2 (volume : Measure ℝ)

private def phase (h t : ℝ) : ℂ := Complex.exp (((2*Real.pi*h*t : ℝ) : ℂ)*Complex.I)

private theorem phase_norm (h t : ℝ) : ‖phase h t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem phase_mem (h : ℝ) (u : FrequencyL2) : MemLp (fun t => phase h t*u t) 2 := by
  apply (Lp.memLp u).of_le
  · exact (by unfold phase; fun_prop : Continuous (phase h)).aestronglyMeasurable.mul (Lp.memLp u).aestronglyMeasurable
  · exact ae_of_all _ fun t => by rw [norm_mul,phase_norm,one_mul]

private def modulate (h : ℝ) (u : FrequencyL2) : FrequencyL2 :=
  (phase_mem h u).toLp (fun t => phase h t*u t)

private theorem modulate_ae (h : ℝ) (u : FrequencyL2) :
    (fun t => modulate h u t) =ᵐ[volume] fun t => phase h t*u t := (phase_mem h u).coeFn_toLp

private def modulation (h : ℝ) : FrequencyL2 →ₗᵢ[ℂ] FrequencyL2 where
  toFun := modulate h
  map_add' u v := by
    apply Lp.ext
    filter_upwards [modulate_ae h (u+v),Lp.coeFn_add u v,
      Lp.coeFn_add (modulate h u) (modulate h v),modulate_ae h u,modulate_ae h v] with t h₁ h₂ h₃ h₄ h₅
    simp only [Pi.add_apply] at *
    rw [h₁,h₂,h₃,h₄,h₅,mul_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [modulate_ae h (c • u),Lp.coeFn_smul c u,Lp.coeFn_smul c (modulate h u),
      modulate_ae h u] with t h₁ h₂ h₃ h₄
    simp only [Pi.smul_apply,smul_eq_mul] at *
    change (modulate h (c • u)) t = (c • modulate h u) t
    rw [h₁,h₂,h₃,h₄]
    ring
  norm_map' u := by
    have hp : ∀ᵐ t ∂volume, ‖modulate h u t‖ = ‖u t‖ := by
      filter_upwards [modulate_ae h u] with t ht
      rw [ht,norm_mul,phase_norm,one_mul]
    exact le_antisymm (Lp.norm_le_norm_of_ae_le (hp.mono fun _ ht => ht.le))
      (Lp.norm_le_norm_of_ae_le (hp.mono fun _ ht => ht.ge))

private def shift (h : ℝ) : FrequencyL2 →ₗᵢ[ℂ] FrequencyL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun t : ℝ => t+h) (measurePreserving_add_right volume h)

private theorem fourier_shift_l2 (h : ℝ) (u : FrequencyL2) :
    (fun t => (𝓕 (shift h u) : FrequencyL2) t) =ᵐ[volume] fun t => phase h t*(𝓕 u) t := by
  have heq (v : FrequencyL2) : 𝓕 (shift h v) = modulation h (𝓕 v) := by
    apply DenseRange.induction_on (p := fun v : FrequencyL2 => 𝓕 (shift h v) = modulation h (𝓕 v))
      (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) v
    · exact isClosed_eq (continuous_fourier.comp (shift h).continuous)
        ((modulation h).continuous.comp continuous_fourier)
    intro f
    change 𝓕 (shift h (f.toLp 2)) = modulation h (𝓕 (f.toLp 2))
    let g := fun t => f (t+h)
    have hi : Integrable g := ((measurePreserving_add_right volume h).integrable_comp f.continuous.aestronglyMeasurable).mpr f.integrable
    have hm := (f.memLp 2 (volume : Measure ℝ)).comp_measurePreserving (measurePreserving_add_right volume h)
    have hshift : shift h (f.toLp 2) = hm.toLp g := by
      apply Lp.ext
      have hmp := measurePreserving_add_right (volume : Measure ℝ) h
      filter_upwards [Lp.coeFn_compMeasurePreserving (f.toLp 2) hmp,
        hmp.quasiMeasurePreserving.ae (f.coeFn_toLp 2 volume),hm.coeFn_toLp] with t h₁ h₂ h₃
      exact h₁.trans (h₂.trans h₃.symm)
    apply Lp.ext
    rw [hshift]
    filter_upwards [fourier_toLp_ae_eq_of_integrable hi hm,
      fourier_toLp_ae_eq_of_integrable f.integrable (f.memLp 2 volume),
      modulate_ae h (𝓕 (f.toLp 2))] with t ht hf hP
    change (𝓕 (hm.toLp g)) t = modulate h (𝓕 (f.toLp 2)) t
    change (𝓕 (f.toLp 2) : FrequencyL2) t = 𝓕 (⇑f : ℝ → ℂ) t at hf
    rw [ht,hP,hf]
    exact shifted_spectrum f h t
  rw [heq]
  exact modulate_ae h (𝓕 u)

private theorem l2_energy (u : FrequencyL2) : (∫ x, ‖u x‖^2) = ‖u‖^2 := by
  have h := L2.inner_def (𝕜 := ℂ) u u
  simp only [inner_self_eq_norm_sq_to_K] at h
  norm_cast at h
  exact h.symm

/-- Plancherel with translation, even when the original profile fails to be in L¹. -/
theorem translate_energy_l2 (f : ℝ → ℂ) (hf : MemLp f 2) (h : ℝ) :
    (∫ x, ‖f (x+h)-f x‖^2) =
      ∫ t, (chord (2*Real.pi*h*t))^2 * ‖(𝓕 (hf.toLp f) : FrequencyL2) t‖^2 := by
  let u := hf.toLp f
  have hm := measurePreserving_add_right (volume : Measure ℝ) h
  have he := hm.quasiMeasurePreserving.ae (hf.coeFn_toLp)
  have ht : (fun x => (shift h u-u) x) =ᵐ[volume] fun x => f (x+h)-f x := by
    filter_upwards [Lp.coeFn_sub (shift h u) u,Lp.coeFn_compMeasurePreserving u hm,he,hf.coeFn_toLp] with x h₁ h₂ h₃ h₄
    exact h₁.trans (congrArg₂ (·-·) (h₂.trans h₃) h₄)
  have HS : 𝓕 (shift h u-u) = 𝓕 (shift h u) - 𝓕 u := (Lp.fourierTransformₗᵢ ℝ ℂ).map_sub _ _
  calc
    _ = ∫ x, ‖(shift h u-u) x‖^2 :=
      integral_congr_ae (ht.symm.mono fun _ hx => congrArg (fun z : ℂ => ‖z‖^2) hx)
    _ = ‖shift h u-u‖^2 := l2_energy _
    _ = ‖𝓕 (shift h u-u)‖^2 := by rw [Lp.norm_fourier_eq]
    _ = ∫ t, ‖(𝓕 (shift h u-u) : FrequencyL2) t‖^2 := (l2_energy _).symm
    _ = _ := by
      rw [HS]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (𝓕 (shift h u)) (𝓕 u),fourier_shift_l2 h u] with t h₁ h₂
      rw [h₁]
      change ‖(𝓕 (shift h u)) t-(𝓕 u) t‖^2 = _
      rw [h₂,← sub_one_mul,norm_mul,mul_pow]
      rfl

theorem not_integrable_l2_moment_of_jump (f : ℝ → ℂ) (hf : MemLp f 2)
    {a δ c : ℝ} (hd : 0 < δ) (hc : 0 < c)
    (hl : ∀ x ∈ Ioo (a-δ) a, f x = 0) (hr : ∀ x ∈ Ioo a (a+δ), c ≤ ‖f x‖) :
    ¬ Integrable (fun t : ℝ => |t| *‖(𝓕 (hf.toLp f) : FrequencyL2) t‖^2) := by
  intro hM
  let h := fun n : ℕ => 1/((n:ℝ)+1)
  have hp (n : ℕ) : 0 < h n := by dsimp [h]; positivity
  have h0 : Tendsto h atTop (𝓝 0) := by
    simpa only [h,one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp
      (show Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop from
        tendsto_atTop_mono (fun _ => by linarith) tendsto_natCast_atTop_atTop)
  have H := spectral_shift_limit (Lp.memLp (𝓕 (hf.toLp f) : FrequencyL2)).aestronglyMeasurable hM hp h0
  obtain ⟨n,hn,he⟩ := ((h0.eventually_lt_const hd).and (H.eventually_lt_const (sq_pos_of_pos hc))).exists
  rw [← translate_energy_l2 f hf] at he
  exact (not_lt_of_ge (jump_translation_lower f hf hc hl hr (hp n) hn))
    ((div_lt_iff₀ (hp n)).mp he)

end RiemannResearch.Analysis.FourierJumpMoment
