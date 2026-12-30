import RiemannResearch.Analysis.UnitProbeMellinTail
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The one-sided Mellin sampling test

Source: *Mellin sampling at zeta ordinates*, pp. 6–7 (theorem C).
We work with probability laws on the compact unit interval. Separate estimates
for line crossings, the transfer to zero counts, and small values are inputs.
All counts use the original labelled ordinates, including repetitions.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe.MellinSampling
open AriasRodgersHeight PoissonWindow ActualZeroOrdinate
open ThreePrimeFirstGap MontgomeryPositiveGap MicroscopicRankCover
open RiemannResearch.Probability.OrderedPalm

abbrev Law := ProbabilityMeasure unitInterval

def probe (u : ℝ) : C(unitInterval, ℝ) :=
  ⟨fun y => Real.cos (u * Real.log (Real.exp (4 * Real.pi) + (y : ℝ))), by
    refine Real.continuous_cos.comp (continuous_const.mul ?_)
    apply (continuous_const.add continuous_subtype_val).log
    intro y
    exact (add_pos_of_pos_of_nonneg (Real.exp_pos _) y.property.1).ne'⟩

def sample (u : ℝ) (P : Law) : ℝ := ∫ y, probe u y ∂(P : Measure unitInterval)

def gap (P Q : Law) (u : ℝ) : ℝ := sample u P - sample u Q

theorem continuous_gap (Q : Law) (u : ℝ) :
    Continuous (fun P => gap P Q u) :=
  (ProbabilityMeasure.continuous_integral_continuousMap (probe u)).sub continuous_const

theorem sample_bound (u : ℝ) (P : Law) : |sample u P| ≤ 1 := by
  change |∫ y, probe u y ∂(P : Measure unitInterval)| ≤ _
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi : Integrable (fun y => probe u y) (P : Measure unitInterval) :=
    (integrable_const (1 : ℝ)).mono' (probe u).continuous.aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have h := integral_mono hi.norm (integrable_const (1 : ℝ)) (fun y => by
    rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  simpa using h

theorem gap_bound (P Q : Law) (u : ℝ) : |gap P Q u| ≤ 2 := by
  unfold gap
  exact (abs_sub _ _).trans (by linarith [sample_bound u P, sample_bound u Q])

/-- The scalar product of the width-one unit readings. -/
def scalar (s : Finset Center) : C(Cube, unitInterval) :=
  ⟨fun z => ⟨product s z, by
    rw [product_apply]
    exact ⟨Finset.prod_nonneg fun i _ => (z i).property.1,
      Finset.prod_le_one (fun i _ => (z i).property.1) (fun i _ => (z i).property.2)⟩⟩,
    (product s).continuous.subtype_mk _⟩

variable {Ω : Type} [MeasurableSpace Ω]

def push (R : Readings Ω) (s : Finset Center) (h : IsProbabilityMeasure R.μ) : Law :=
  letI := h
  ⟨R.μ.map (fun x => scalar s (R.sample x)), Measure.isProbabilityMeasure_map
    ((scalar s).continuous.measurable.comp R.meas).aemeasurable⟩

theorem push_integral (R : Readings Ω) (s : Finset Center) (h : IsProbabilityMeasure R.μ)
    (g : C(unitInterval, ℝ)) :
    (∫ y, g y ∂(push R s h : Measure unitInterval)) = R.avg (g.comp (scalar s)) := by
  have hm : Measurable (fun x => scalar s (R.sample x)) :=
    (scalar s).continuous.measurable.comp R.meas
  change (∫ y, g y ∂(R.μ.map (fun x => scalar s (R.sample x)))) = _
  rw [integral_map hm.aemeasurable g.continuous.aestronglyMeasurable]
  rfl

def target (s : Finset Center) : Law :=
  push (readings sineCloud ordinarySine) s (by
    change IsProbabilityMeasure (ordinarySine : Measure Config)
    infer_instance)

theorem heights_probability {T : ℝ} (ht : 0 < T) : IsProbabilityMeasure (heights T).μ :=
  heightMeasure_probability ht

def actualLaw (s : Finset Center) (T : ℝ) : Law :=
  if ht : 0 < T then push (heights T) s (heights_probability ht) else target s

def discrepancy (s : Finset Center) (T u : ℝ) : ℝ := gap (actualLaw s T) (target s) u

theorem discrepancy_eq (s : Finset Center) {T : ℝ} (ht : 0 < T) (u : ℝ) :
    discrepancy s T u = (heights T).avg ((probe u).comp (scalar s)) -
      (readings sineCloud ordinarySine).avg ((probe u).comp (scalar s)) := by
  unfold discrepancy gap sample actualLaw target
  rw [dif_pos ht, push_integral, push_integral]

theorem discrepancy_tendsto (rh : RiemannHypothesis) (h : UnitLimit ordinarySine)
    (s : Finset Center) (u : ℝ) : Tendsto (fun T => discrepancy s T u) atTop (𝓝 0) := by
  obtain ⟨law, hc⟩ := ordinarySine_spec
  have hl := xi_continuous_limit rh (sine_finite law hc) h ((probe u).comp (scalar s))
  unfold Converges at hl
  have hz := hl.sub_const ((readings sineCloud ordinarySine).avg ((probe u).comp (scalar s)))
  rw [sub_self] at hz
  exact hz.congr' ((eventually_gt_atTop (0:ℝ)).mono fun _ ht => (discrepancy_eq s ht u).symm)

theorem unit_of_laws (rh : RiemannHypothesis)
    (h : ∀ s, Tendsto (actualLaw s) atTop (𝓝 (target s))) :
    UnitLimit ordinarySine := by
  intro s
  let f : C(unitInterval, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  have ht := (ProbabilityMeasure.continuous_integral_continuousMap f).continuousAt.tendsto.comp (h s)
  simp only [Function.comp_def] at ht
  unfold target at ht
  rw [push_integral] at ht
  rw [unit_transform]
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  rw [xiReading_eq rh hT, unit_transform, actualLaw, dif_pos (zero_lt_one.trans hT), push_integral]
  rfl

def hits (p : ℝ → Prop) (R : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (Ncount 0 R)).filter (fun j => p (ordinate j))

def fraction (p : ℝ → Prop) (R : ℝ) : ℝ :=
  ((hits p R).card : ℝ) / (Ncount 0 R : ℝ)

theorem mem_hits (p : ℝ → Prop) (R : ℝ) (j : ℕ) :
    j ∈ hits p R ↔ ordinate j ≤ R ∧ p (ordinate j) := by
  classical
  simp only [hits, Finset.mem_filter, Finset.mem_range, ordinate_le_iff_count]

theorem fraction_nonneg (p : ℝ → Prop) (R : ℝ) : 0 ≤ fraction p R := by
  unfold fraction
  positivity

theorem count_cover (p : ℝ → Prop) (F : ℝ → ℝ) (d : ℝ → ℝ)
    (hp : ∀ u, p u → F u ≤ d u) (R : ℝ) :
    fraction p R + fraction (fun u => 0 < F u) R ≤
      1 + fraction (fun u => |F u| ≤ d u) R := by
  classical
  let A := hits p R
  let B := hits (fun u => 0 < F u) R
  let C := hits (fun u => |F u| ≤ d u) R
  have hu : A ∪ B ⊆ Finset.range (Ncount 0 R) := by
    intro j hj
    rw [Finset.mem_range, ← ordinate_le_iff_count]
    rcases Finset.mem_union.mp hj with h | h
    · exact ((mem_hits p R j).mp h).1
    · exact ((mem_hits (fun u => 0 < F u) R j).mp h).1
  have hi : A ∩ B ⊆ C := by
    intro j hj
    obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hj
    obtain ⟨hl, hs⟩ := (mem_hits p R j).mp ha
    have hpos := ((mem_hits (fun u => 0 < F u) R j).mp hb).2
    exact (mem_hits (fun u => |F u| ≤ d u) R j).mpr ⟨hl, (abs_of_pos hpos).trans_le (hp _ hs)⟩
  have hc : A.card + B.card ≤ Ncount 0 R + C.card := by
    rw [← Finset.card_union_add_card_inter]
    exact Nat.add_le_add ((Finset.card_le_card hu).trans_eq (Finset.card_range _))
      (Finset.card_le_card hi)
  by_cases hn : Ncount 0 R = 0
  · simp [fraction, hn]
  have hn' : (0 : ℝ) < Ncount 0 R := by exact_mod_cast Nat.pos_of_ne_zero hn
  change (A.card : ℝ) / _ + (B.card : ℝ) / _ ≤ 1 + (C.card : ℝ) / _
  rw [← add_div, ← div_self hn'.ne', ← add_div, div_le_div_iff_of_pos_right hn']
  exact_mod_cast hc

def bandHalf : ℝ := Real.log (1 + Real.exp (-(4 * Real.pi))) / 2
def carrier : ℝ := 4 * Real.pi + bandHalf

def lengthRatio (F : ℝ → ℝ) (R : ℝ) :=
  volume.real {u | u ∈ Set.Ioc 0 R ∧ 0 < F u} / R

/-- Analytic tasks on pages 6-7. V is the integrated number of line crossings. -/
structure SignInputs (F : ℝ → ℝ) : Prop where
  crossings : ∃ V : ℝ → ℝ, ∃ K : ℝ, ∀ᶠ R : ℝ in atTop,
    carrier * (1 - 2 * lengthRatio F R) ≤ (Real.pi + V R) / R ∧
    V R ≤ Real.exp 1 * bandHalf * R + K
  transfer : Tendsto (fun R => fraction (fun u => 0 < F u) R - lengthRatio F R) atTop (𝓝 0)
  small : ∀ c : ℝ, 0 < c → Tendsto
    (fraction (fun u => |F u| ≤ Real.exp (-c * u))) atTop (𝓝 0)

theorem carrier_bound (he : 286751.31 < Real.exp (4 * Real.pi)) :
    0 < carrier ∧ Real.exp 1 * bandHalf < 0.00000037719 * carrier := by
  have hp := Real.exp_pos (-(4 * Real.pi))
  have hx : Real.exp (-(4 * Real.pi)) < 0.000003487344 := by
    rw [Real.exp_neg, inv_eq_one_div, div_lt_iff₀ (Real.exp_pos _)]
    linarith only [he]
  have ha : 0 < bandHalf := by
    unfold bandHalf
    exact half_pos (Real.log_pos (by linarith))
  have hb : bandHalf < 0.000001743672 := by
    unfold bandHalf
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp (-(4 * Real.pi)) by positivity)]
  have hπ : 12.56637 < carrier := by
    unfold carrier
    linarith [Real.pi_gt_d20]
  have h1 : Real.exp 1 < 2.718282 := by linarith only [Real.exp_one_lt_d9]
  have h2 := mul_lt_mul_of_pos_right h1 ha
  constructor <;> linarith only [hπ, h2, hb]

theorem upper_density (he : 286751.31 < Real.exp (4 * Real.pi))
    {F : ℝ → ℝ} (h : SignInputs F) (p : ℝ → Prop) {c : ℝ} (hc : 0 < c)
    (hp : ∀ u, p u → F u ≤ Real.exp (-c * u)) :
    limsup (fraction p) atTop ≤ 0.5000001886 := by
  obtain ⟨hB, hnum⟩ := carrier_bound he
  obtain ⟨V, K, hV⟩ := h.crossings
  have hzero : Tendsto (fun R : ℝ => (Real.pi + K) / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hε : 0 < 0.000000000002 * carrier := by positivity
  refine limsup_le_of_le (isCoboundedUnder_le_of_le _ (fraction_nonneg p)) ?_
  filter_upwards [hV, hzero.eventually (gt_mem_nhds hε),
    h.transfer.eventually (lt_mem_nhds (show (-0.000000000001 : ℝ) < 0 by norm_num)),
    (h.small c hc).eventually (gt_mem_nhds (show (0:ℝ) < 0.000000000001 by norm_num)),
    eventually_gt_atTop (0:ℝ)] with R hv hsmall htrans hthin hR
  have hu : (Real.pi + V R) / R ≤ Real.exp 1 * bandHalf + (Real.pi + K) / R := by
    rw [div_le_iff₀ hR, add_mul, div_mul_cancel₀ _ hR.ne']
    linarith only [hv.2]
  have hlen : 0.499999811404 ≤ lengthRatio F R := by
    apply le_of_mul_le_mul_left _ hB
    linarith only [hv.1, hu, hnum, hsmall]
  have hcount := count_cover p F (fun u => Real.exp (-c * u)) hp R
  change -0.000000000001 < fraction (fun u => 0 < F u) R - lengthRatio F R at htrans
  change fraction (fun u => |F u| ≤ Real.exp (-c * u)) R < 0.000000000001 at hthin
  linarith only [hcount, htrans, hthin, hlen]

def pass (s : Finset Center) (c u : ℝ) : Prop :=
  limsup (fun T => discrepancy s T u) atTop ≤ Real.exp (-c * u)

def criterion : Prop :=
  ∀ s : Finset Center, ∃ c > (0:ℝ), 0.50000019 ≤ limsup (fraction (pass s c)) atTop

theorem law_of_pass (he : 286751.31 < Real.exp (4 * Real.pi))
    {s : Finset Center} (hinput : ∀ P : Law, P ≠ target s → SignInputs (gap P (target s)))
    {c : ℝ} (hc : 0 < c) (hd : 0.50000019 ≤ limsup (fraction (pass s c)) atTop) :
    Tendsto (actualLaw s) atTop (𝓝 (target s)) := by
  apply tendsto_nhds_of_unique_mapClusterPt
  intro P hP
  by_contra hne
  have hu := upper_density he (hinput P hne) (pass s c) hc (by
    intro u h
    have hl : MapClusterPt (gap P (target s) u) atTop (fun T => discrepancy s T u) :=
      hP.continuousAt_comp (continuous_gap (target s) u).continuousAt
    have hb : ∀ᶠ T in atTop, discrepancy s T u ≤ 2 :=
      Eventually.of_forall fun T => (le_abs_self _).trans (gap_bound _ _ _)
    exact (hl.le_limsup (isBoundedUnder_of_eventually_le hb)).trans h)
  linarith only [hd, hu]

theorem unit_of_criterion (rh : RiemannHypothesis)
    (he : 286751.31 < Real.exp (4 * Real.pi))
    (hinput : ∀ s : Finset Center, ∀ P : Law, P ≠ target s → SignInputs (gap P (target s)))
    (h : criterion) : UnitLimit ordinarySine := by
  apply unit_of_laws rh
  intro s
  obtain ⟨_, hc, hd⟩ := h s
  exact law_of_pass he (hinput s) hc hd

theorem all_pass {p : ℝ → Prop} (hp : ∀ u, p u) :
    Tendsto (fraction p) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (ordinate 0)] with R hR
  have hn : (0:ℝ) < Ncount 0 R := by exact_mod_cast (ordinate_le_iff_count 0 R).mp hR
  have he : hits p R = Finset.range (Ncount 0 R) := by
    ext j
    rw [mem_hits, Finset.mem_range, ordinate_le_iff_count, and_iff_left (hp _)]
  unfold fraction
  rw [he, Finset.card_range, div_self hn.ne']

theorem criterion_of_unit (rh : RiemannHypothesis) (h : UnitLimit ordinarySine) :
    criterion := by
  intro s
  refine ⟨1, one_pos, ?_⟩
  have hp (u : ℝ) : pass s 1 u := by
    unfold pass
    rw [(discrepancy_tendsto rh h s u).limsup_eq]
    exact (Real.exp_pos _).le
  rw [(all_pass hp).limsup_eq]
  norm_num

end RiemannResearch.Analysis.UnitProbe.MellinSampling
