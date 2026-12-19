import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Exact finite major-arc certificate for the Prime Atlas signed filter (§ Contrast 9,
margin-certificate.txt). The analytic major-arc limit is a separate input.
No floating point evaluation or native decision procedure.
-/

set_option autoImplicit false
noncomputable section
namespace RiemannResearch.Analysis.FMZArcMargin

abbrev Row := ℕ × List ℕ

def primes : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101]

def rows0 : List Row :=
  [(5, [5]),
   (7, [7]),
   (9, [3]),
   (11, [11]),
   (13, [13]),
   (15, [3, 5]),
   (17, [17])]

def rows1 : List Row :=
  [(19, [19]),
   (21, [3, 7]),
   (23, [23]),
   (25, [5]),
   (27, [3]),
   (29, [29]),
   (31, [31])]

def rows2 : List Row :=
  [(33, [3, 11]),
   (35, [5, 7]),
   (37, [37]),
   (39, [3, 13]),
   (41, [41]),
   (43, [43]),
   (45, [3, 5])]

def rows3 : List Row :=
  [(47, [47]),
   (49, [7]),
   (51, [3, 17]),
   (53, [53]),
   (55, [5, 11]),
   (57, [3, 19]),
   (59, [59])]

def rows4 : List Row :=
  [(61, [61]),
   (63, [3, 7]),
   (65, [5, 13]),
   (67, [67]),
   (69, [3, 23]),
   (71, [71]),
   (73, [73])]

def rows5 : List Row :=
  [(75, [3, 5]),
   (77, [7, 11]),
   (79, [79]),
   (81, [3]),
   (83, [83]),
   (85, [5, 17]),
   (87, [3, 29])]

def rows6 : List Row :=
  [(89, [89]),
   (91, [7, 13]),
   (93, [3, 31]),
   (95, [5, 19]),
   (97, [97]),
   (99, [3, 11]),
   (101, [101])]

def rows : List Row := rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6

theorem primes_exact : primes = ((List.range 102).drop 3).filter Nat.Prime := by
  decide +kernel

theorem rows_exact : rows = (List.range 49).map (fun i =>
    (2*i+5, primes.filter (fun p => (2*i+5) % p == 0))) := by
  decide +kernel

def euler : ℝ := (355/113 : ℝ)^2 / 8 *
    (primes.map fun (p : ℕ) => 1 + 1 / ((p : ℝ)^2 * (p - 2 : ℝ))).prod /
    (1 - 1 / (2*101*103)) - 1 - 2/9

-- Allow exact normalization of large rational products.
set_option maxHeartbeats 2000000 in
theorem euler_upper : euler < 17552/100000 := by
  norm_num [euler, primes, List.prod_cons]

def envelope (a b j : ℕ) : ℝ :=
  let r := (a*j) % b
  let x : ℝ := 355/113 * (min r (b-r) : ℕ) / b
  min 1 (x - x^3/6 + x^5/120)

def term (a b : ℕ) (row : Row) : ℝ :=
  let j : ℝ := row.1
  let g : ℝ := (row.2.map fun (p : ℕ) => ((p : ℝ)-1) / ((p : ℝ)-2)).prod
  g/j^2 * (1 - (1 - 9/j^2) * envelope a b row.1 ^ 4)

def saving (a b : ℕ) (rs : List Row) : ℝ := (rs.map (term a b)).sum

def total (a b : ℕ) : ℝ :=
    saving a b rows0 +
    saving a b rows1 +
    saving a b rows2 +
    saving a b rows3 +
    saving a b rows4 +
    saving a b rows5 +
    saving a b rows6

theorem total_eq (a b : ℕ) : total a b = saving a b rows := by
  simp only [total, saving, rows, List.map_append, List.sum_append]

def gain (a b : ℕ) : ℝ := (1 - ((355/113 : ℝ)*a/b)^2/6)^4
def loss (a b : ℕ) : ℝ :=
  (17552/100000 - total a b) / (8 * ((333/106 : ℝ)*a/b)^4)

-- Allow exact normalization of large rational products.
set_option maxHeartbeats 3000000 in
theorem block3_0 : saving 3 25 rows0 = 4134588759520672717710857196807876757083690763632481224753397918319906873995739/44419883001395009314584516339642469315858771995911232473477634429931640625000000 := by
  norm_num [saving, rows0, term, envelope, List.sum_cons, List.prod_cons, min_def]

-- Allow exact normalization of large rational products.
set_option maxHeartbeats 3000000 in
theorem block3_1 : saving 3 25 rows1 = 10698024452209946625082551199345257487298712536829331631028225353614451070789298706875391/1246298475010114720940467179558940599915396245220663076832161698144996231079101562500000000 := by
  norm_num [saving, rows1, term, envelope, List.sum_cons, List.prod_cons, min_def]

-- Allow exact normalization of large rational products.
set_option maxHeartbeats 3000000 in
theorem block3_2 : saving 3 25 rows2 = 15071752408943771804925266005749591514727641337980154984878710093555628608289211230498608253501/2831034753017709515751425339534575008737510701404169620209094333480015121443077087402343750000000 := by
  norm_num [saving, rows2, term, envelope, List.sum_cons, List.prod_cons, min_def]

-- Allow exact normalization of large rational products.
set_option maxHeartbeats 3000000 in
theorem block3_3 : saving 3 25 rows3 = 880594443353598357303319953008807892831572007766651306073368165214774188033703951128972645897089817/343228761438616486865729551922038858258284077030553215617594364403730818789536955162048339843750000000 := by
  norm_num [saving, rows3, term, envelope, List.sum_cons, List.prod_cons, min_def]

-- Allow exact normalization of large rational products.
set_option maxHeartbeats 3000000 in
theorem block3_4 : saving 3 25 rows4 = 1006758456589572642786628780513840706967553177972971810493196866344455040210356302098982198526280550455679/885562366538639192682077814590119424097562586489778222902004006574038330494267835821521934509277343750000000 := by
  norm_num [saving, rows4, term, envelope, List.sum_cons, List.prod_cons, min_def]

-- Allow exact normalization of large rational products.
set_option maxHeartbeats 3000000 in
theorem block3_5 : saving 3 25 rows5 = 63232373149201367293271618556414915319162815481149209326266023515109846300488327038747708881165381/53363801057939163327002832004644641526949006310404466179142664528943453390376223770141601562500000000 := by
  norm_num [saving, rows5, term, envelope, List.sum_cons, List.prod_cons, min_def]

-- Allow exact normalization of large rational products.
set_option maxHeartbeats 3000000 in
theorem block3_6 : saving 3 25 rows6 = 45780267756355077903499145269271277186721868168895383129367653052369568512041134662881537005714087512161927953/55170046180690593539543852728355258819804391933206402048744878361703567880945811192601210413303375244140625000000 := by
  norm_num [saving, rows6, term, envelope, List.sum_cons, List.prod_cons, min_def]

-- Allow exact normalization of large rational products.
set_option maxHeartbeats 2000000 in
theorem margin3 : 5197/10000 < gain 3 25 - loss 3 25 := by
  norm_num [gain, loss, total, block3_0, block3_1, block3_2, block3_3, block3_4, block3_5, block3_6]

-- Allow exact normalization of large rational products.
set_option maxHeartbeats 3000000 in
theorem block19_0 : saving 19 100 rows0 = 10435654899496486513115990142078788013204129808672180836858007330085705236546683947658312703/97680355728966598340483007235451921430680022977105607266631489159168000000000000000000000000 := by
  norm_num [saving, rows0, term, envelope, List.sum_cons, List.prod_cons, min_def]

-- Allow exact normalization of large rational products.
set_option maxHeartbeats 3000000 in
theorem block19_1 : saving 19 100 rows1 = 135776171636065536936928158366338178823168060652242735328008594997501215735762804425339579012244321972307/11238334152196756495181782301259119955591918445543032965475780668993055665223106560000000000000000000000000 := by
  norm_num [saving, rows1, term, envelope, List.sum_cons, List.prod_cons, min_def]

-- Allow exact normalization of large rational products.
set_option maxHeartbeats 3000000 in
theorem block19_2 : saving 19 100 rows2 = 43072449387227758381969048939679203767576130165179615052519244829459801426861984384671862494563769657/10892596895316928129877993291284517699985127145135627599975186221282121164521472000000000000000000000000 := by
  norm_num [saving, rows2, term, envelope, List.sum_cons, List.prod_cons, min_def]

-- Allow exact normalization of large rational products.
set_option maxHeartbeats 3000000 in
theorem block19_3 : saving 19 100 rows3 = 302933628009695382541401434136280923759613813841895488773238778970496836293263236855911756264626367144591586739/125794671396304530993042941327862684830763488590828446196497428250276728071540354509176832000000000000000000000000 := by
  norm_num [saving, rows3, term, envelope, List.sum_cons, List.prod_cons, min_def]

-- Allow exact normalization of large rational products.
set_option maxHeartbeats 3000000 in
theorem block19_4 : saving 19 100 rows4 = 55799448646019993731679589259234828577522677698776755102551969191724213525503178915187582086762573919673996101358527/36062448856669108649845255006736256675398026640941216290674777325951655178650736548201566830592000000000000000000000000 := by
  norm_num [saving, rows4, term, envelope, List.sum_cons, List.prod_cons, min_def]

-- Allow exact normalization of large rational products.
set_option maxHeartbeats 3000000 in
theorem block19_5 : saving 19 100 rows5 = 2141844251181891079258271286174065618479363749687067303032860419728248232807453873084531730528079632471607/2235715583201086738212635558329092325778528734160132241029168202116617615558274187264000000000000000000000000 := by
  norm_num [saving, rows5, term, envelope, List.sum_cons, List.prod_cons, min_def]

-- Allow exact normalization of large rational products.
set_option maxHeartbeats 3000000 in
theorem block19_6 : saving 19 100 rows6 = 34950352119097162727718063280892316584913355561465747291008481884124568717108883309014291130371315045186952271378450896695137/44221218207563382409084603733720577535230049669846974191444241446305241505429751442503947480976966287360000000000000000000000000 := by
  norm_num [saving, rows6, term, envelope, List.sum_cons, List.prod_cons, min_def]

-- Allow exact normalization of large rational products.
set_option maxHeartbeats 2000000 in
theorem margin19 : 7365/10000 < gain 19 100 - loss 19 100 := by
  norm_num [gain, loss, total, block19_0, block19_1, block19_2, block19_3, block19_4, block19_5, block19_6]

open Real Filter
open scoped BigOperators Topology

private theorem cos_four {x : ℝ} (hx : 0 < x) :
    cos x < 1 - x^2/2 + x^4/24 := by
  let f (t : ℝ) := 1 - t^2/2 + t^4/24 - cos t
  have hd (t : ℝ) : deriv f t = sin t - (t - t^3/6) := by
    simp (disch := fun_prop) [f]
    ring
  have hm : StrictMonoOn f (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop)
    rw [interior_Ici]
    intro t ht
    rw [hd]
    exact sub_pos.mpr (sin_gt_sub_cube ht)
  have he := hm (show (0:ℝ) ∈ Set.Ici 0 by simp) hx.le hx
  simpa [f] using he

private theorem sin_le_sub_cube_add_pow_five {x : ℝ} (hx : 0 ≤ x) :
    sin x ≤ x - x^3/6 + x^5/120 := by
  rcases hx.eq_or_lt with h|h
  · subst x; simp
  let f (t : ℝ) := t - t^3/6 + t^5/120 - sin t
  have hd (t : ℝ) : deriv f t = 1 - t^2/2 + t^4/24 - cos t := by
    simp (disch := fun_prop) [f]
    ring
  have hm : StrictMonoOn f (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop)
    rw [interior_Ici]
    intro t ht
    rw [hd]
    exact sub_pos.mpr (cos_four ht)
  have he := hm (show (0:ℝ) ∈ Set.Ici 0 by simp) hx h
  simpa [f] using he.le

theorem piBounds : (333:ℝ)/106 < π ∧ π < 355/113 := by
  constructor <;> linarith [Real.pi_gt_d6, Real.pi_lt_d20]

def base (a b : ℕ) : ℝ := π*a/b

def rowAt (n : ℕ) : Row :=
  (2*n+5, primes.filter (fun p => (2*n+5) % p == 0))

def weight (row : Row) : ℝ :=
  (row.2.map fun (p : ℕ) => ((p : ℝ)-1) / ((p : ℝ)-2)).prod / (row.1 : ℝ)^2

def retained (a b n : ℕ) : ℝ :=
  let j : ℝ := (rowAt n).1
  (1 - 9/j^2) * sin (base a b * j)^4

theorem retained_bounds (a b n : ℕ) : 0 ≤ retained a b n ∧ retained a b n ≤ 1 := by
  let j : ℝ := (rowAt n).1
  have hj : 5 ≤ j := by simp [j,rowAt]
  have hu : 9 / j^2 ≤ 1 := (div_le_iff₀ (by nlinarith : 0 < j^2)).mpr (by nlinarith)
  have hs : sin (base a b * j)^4 ≤ 1 := by
    simpa only [← abs_pow, abs_of_nonneg (show 0 ≤ sin (base a b * j)^4 by positivity), one_pow] using
        pow_le_pow_left₀ (abs_nonneg _) (abs_sin_le_one (base a b * j)) 4
  exact ⟨mul_nonneg (sub_nonneg.mpr hu) (by positivity),
    mul_le_one₀ (sub_le_self _ (by positivity)) (by positivity) hs⟩

def SmallRemainders (a b : ℕ) : Prop :=
  ∀ n : Fin 49, 100 * min ((a*(2*n.val+5)) % b) (b - ((a*(2*n.val+5)) % b)) ≤ 49*b

theorem small3 : SmallRemainders 3 25 := by unfold SmallRemainders; decide +kernel
theorem small19 : SmallRemainders 19 100 := by unfold SmallRemainders; decide +kernel

theorem folded (a b j : ℕ) (hb : 0 < b)
    (hd : 100 * min (a*j % b) (b - a*j % b) ≤ 49*b) :
    |sin (base a b * j)| ≤ envelope a b j := by
  let r := a*j % b
  let k := a*j / b
  let d := min r (b-r)
  have hr : r < b := Nat.mod_lt _ hb
  have he : r + b*k = a*j := Nat.mod_add_div _ _
  have hbr : 0 < (b:ℝ) := by positivity
  have hd' : (100:ℝ)*d ≤ 49*b := by exact_mod_cast hd
  have harg : base a b * j = π*r/b + k*π := by
    have hc : (r:ℝ) + b*k = (a:ℝ)*j := by exact_mod_cast he
    unfold base
    field_simp
    nlinarith [congrArg (fun z : ℝ => π*z) hc]
  have hfold : sin (π*r/b) = sin (π*d/b) := by
    rcases le_total r (b-r) with h|h
    · simp [d, min_eq_left h]
    · have hsub : π*(d:ℝ)/b = π - π*r/b := by
        rw [show d = b-r from min_eq_right h, Nat.cast_sub hr.le]
        field_simp
      rw [hsub, sin_pi_sub]
  let x : ℝ := 355/113*d/b
  have h0 : 0 ≤ π*d/b := by positivity
  have h1 : π*d/b ≤ x := by
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right piBounds.2.le (Nat.cast_nonneg d)) hbr.le
  have h2 : x ≤ π/2 := by
    apply (div_le_iff₀ hbr).mpr
    nlinarith [mul_lt_mul_of_pos_right piBounds.1 hbr]
  rw [harg, sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, hfold, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos]))]
  exact le_min (sin_le_one _) ((sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [pi_pos]) h2 h1).trans (sin_le_sub_cube_add_pow_five (h0.trans h1)))

theorem total_as_sum (a b : ℕ) :
    total a b = ∑ n ∈ Finset.range 49, term a b (rowAt n) := by
  have he (m : ℕ) : saving a b ((List.range m).map rowAt) =
      ∑ n ∈ Finset.range m, term a b (rowAt n) := by
    induction m with
    | zero => simp [saving]
    | succ m ih =>
      rw [List.range_succ, Finset.sum_range_succ, ← ih]
      simp [saving]
  rw [total_eq, rows_exact]
  exact he 49

/-- G n is g(2n+5)/(2n+5)^2. Only the Euler tail bound and initial values
are needed. The oscillating factors are evaluated at their original angles. -/
theorem series_bounds {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hw : 2 * a ≤ b)
    (hd : SmallRemainders a b) {G : ℕ → ℝ} (hg : ∀ n, 0 ≤ G n)
    (hp : ∀ n < 49, G n = weight (rowAt n)) (hs : Summable G)
    (he : ∑' n, G n ≤ euler) :
    gain a b ≤ (sin (base a b) / base a b)^4 ∧
      (∑' n, G n * retained a b n) / (8 * base a b ^ 4) ≤ loss a b := by
  have hR : Summable (fun n => G n * retained a b n) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (hg n) (retained_bounds a b n).1)
      (fun n => mul_le_of_le_one_right (hg n) (retained_bounds a b n).2) hs
  have hterm (n : ℕ) (hn : n ∈ Finset.range 49) :
      term a b (rowAt n) ≤ G n - G n * retained a b n := by
    have hn' := Finset.mem_range.mp hn
    let j := (rowAt n).1
    have hsin := folded a b j hb (hd ⟨n,hn'⟩)
    have hj : (5:ℝ) ≤ j := by simp [j,rowAt]
    have hc : 0 ≤ 1 - 9/(j:ℝ)^2 :=
      sub_nonneg.mpr ((div_le_iff₀ (by nlinarith : 0 < (j:ℝ)^2)).mpr (by nlinarith))
    have h4 : sin (base a b * j)^4 ≤ envelope a b j ^ 4 := by
      simpa only [← abs_pow, abs_of_nonneg (show 0 ≤ sin (base a b * j)^4 by positivity), one_pow] using
        pow_le_pow_left₀ (abs_nonneg _) hsin 4
    rw [← mul_one_sub]
    change weight (rowAt n) * _ ≤ _
    rw [← hp n hn']
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left
      (mul_le_mul_of_nonneg_left h4 hc) _) (hg n)
  have hu := (Finset.sum_le_sum hterm).trans
    ((hs.sub hR).sum_le_tsum (Finset.range 49) (fun n _ =>
      sub_nonneg.mpr (mul_le_of_le_one_right (hg n) (retained_bounds a b n).2)))
  rw [← total_as_sum, hs.tsum_sub hR] at hu
  have ha' : 0 < base a b := by unfold base; positivity
  have hb' : 0 < (b:ℝ) := by positivity
  have hlo : (333/106:ℝ)*a/b ≤ base a b :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right piBounds.1.le
      (Nat.cast_nonneg a)) hb'.le
  have hhi : base a b ≤ (355/113:ℝ)*a/b :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right piBounds.2.le
      (Nat.cast_nonneg a)) hb'.le
  constructor
  · have hh : (355/113:ℝ)*a/b ≤ 355/226 := by
      rw [div_le_iff₀ hb']
      linarith [show (2:ℝ)*a ≤ b by exact_mod_cast hw]
    apply pow_le_pow_left₀ (by nlinarith [pow_le_pow_left₀ (ha'.le.trans hhi) hh 2] : 0 ≤ 1 - ((355/113:ℝ)*a/b)^2/6)
    apply (le_div_iff₀ ha').mpr
    nlinarith [sin_ge_sub_cube ha'.le, mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ ha'.le hhi 2) ha'.le]
  · have hn : 0 ≤ ∑' n, G n * retained a b n :=
      tsum_nonneg fun n => mul_nonneg (hg n) (retained_bounds a b n).1
    unfold loss
    refine le_trans (div_le_div_of_nonneg_left hn (by positivity :
      0 < 8 * ((333/106:ℝ)*a/b)^4) ?_) ?_
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlo 4) (by norm_num)
    · exact div_le_div_of_nonneg_right (by linarith [euler_upper]) (by positivity)

/-- Upper gain envelope at the lower rational endpoint. -/
def gainCap (a b : ℕ) : ℝ :=
  let u := (333/106 : ℝ)*a/b
  (1 - u^2/6 + u^4/120)^4

theorem gain_le_cap {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hw : 2*a ≤ b) :
    (sin (base a b) / base a b)^4 ≤ gainCap a b := by
  let u : ℝ := (333/106 : ℝ)*a/b
  have h0 : 0 < base a b := by unfold base; positivity
  have hu : 0 ≤ u := by unfold u; positivity
  have hlo : u ≤ base a b :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right piBounds.1.le
      (Nat.cast_nonneg a)) (by positivity)
  have hh : base a b ≤ π/2 := by
    have hw' : (2:ℝ)*a ≤ b := by exact_mod_cast hw
    unfold base
    rw [div_le_iff₀ (by positivity : 0 < (b : ℝ))]
    nlinarith [mul_le_mul_of_nonneg_left hw' pi_pos.le]
  have hx := sin_nonneg_of_nonneg_of_le_pi h0.le (by linarith [pi_pos])
  apply pow_le_pow_left₀ (div_nonneg hx h0.le)
  change sin (base a b) / base a b ≤ 1 - u^2/6 + u^4/120
  rw [div_le_iff₀ h0]
  have ht : base a b ^ 2 + u^2 ≤ 20 := by
    nlinarith [piBounds.2, pow_le_pow_left₀ hu hlo 2]
  have hm := mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hu hlo 2))
    (sub_nonneg.mpr ht)
  nlinarith [mul_nonneg hm h0.le, sin_le_sub_cube_add_pow_five h0.le]

theorem original_numbers :
    gainCap 3 25 < 90920/100000 ∧ loss 3 25 < 38878/100000 := by
  norm_num [gainCap, loss, total, block3_0, block3_1, block3_2, block3_3,
    block3_4, block3_5, block3_6]

theorem wider_numbers :
    gainCap 19 100 < 78635/100000 ∧ loss 19 100 < 4624/100000 := by
  norm_num [gainCap, loss, total, block19_0, block19_1, block19_2, block19_3,
    block19_4, block19_5, block19_6]

/-- Normalized minor integral, main term and the exact finite residuals.
The sieve excess and major-arc error are signed. -/
theorem signed_balance (a D twins cost major minor : ℝ)
    (h : minor + major = a * twins - cost) :
    minor + a + 3*D = a * twins - (cost - 4*D) - (major - (a-D)) := by
  linarith

theorem sieve_floor {a D twins cost major minor ε η : ℝ}
    (h : minor + major = a * twins - cost)
    (ha : 0 ≤ a) (ht : 0 ≤ twins)
    (hc : cost ≤ 4*D + ε) (hm : major ≤ a-D + η) :
    -a - 3*D - ε - η ≤ minor := by
  linarith [mul_nonneg ha ht]

/-- A successful signed estimate has a quantitative price even if all
negative pair costs are discarded. -/
theorem original_necessity {a twins cost major minor ε η : ℝ}
    (h : minor + major = a * twins - cost)
    (ha : a ≤ 90920/100000) (ht : 0 ≤ twins) (hc : 0 ≤ cost)
    (hm : 5197/10000 - η ≤ major) (hs : -51/100 - ε ≤ minor) :
    97/10000 - ε - η ≤ (90920/100000)*twins := by
  linarith [mul_le_mul_of_nonneg_right ha ht]

/-- If even the limiting major constant and minor threshold are known
with vanishing slack, the normalized dyadic twin count must often exceed
0.0106. -/
theorem frequent_price (a : ℝ) (twins cost major minor : ℕ → ℝ)
    (ha : a ≤ 90920/100000)
    (ht : ∀ n, 0 ≤ twins n) (hc : ∀ n, 0 ≤ cost n)
    (h : ∀ n, minor n + major n = a * twins n - cost n)
    (hm : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, 5197/10000 - η ≤ major n)
    (hs : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, -51/100 - ε ≤ minor n) :
    ∃ᶠ n in atTop, 106/10000 < twins n := by
  apply ((hs (1/100000) (by norm_num)).and_eventually
    (hm (1/100000) (by norm_num))).mono
  intro n hn
  linarith [original_necessity (h n) ha (ht n) (hc n) hn.2 hn.1]

/-- First 25 odd primes, with the factor pi squared kept exact. -/
def headProduct : ℝ :=
  (primes.map fun (p : ℕ) => 1 + 1 / ((p : ℝ)^2 * (p - 2 : ℝ))).prod

def budget (k : ℕ) : ℝ := 1 / (206 * (101 + 2*(k:ℝ)))

def step (k : ℕ) : ℝ :=
  let p : ℝ := 103 + 2*(k:ℝ)
  if Nat.Prime (103 + 2*k) then 1 / (p^2 * (p-2)) else 0

def tailProduct : ℕ → ℝ
  | 0 => 1
  | k+1 => tailProduct k * (1 + step k)

theorem step_bound (k : ℕ) :
    0 ≤ step k ∧ step k ≤ budget k - budget (k+1) := by
  let p : ℝ := 103 + 2*(k:ℝ)
  have hp : 103 ≤ p := by unfold p; linarith [Nat.cast_nonneg (α := ℝ) k]
  have he : budget k - budget (k+1) = 1 / (103*p*(p-2)) := by
    have e1 : budget k = 1 / (206 * (p-2)) := by
      unfold budget p
      ring
    have e2 : budget (k+1) = 1 / (206 * p) := by
      unfold budget p
      push_cast
      ring
    rw [e1, e2]
    have hp' : 0 < p := by linarith
    have ht' : 0 < p-2 := by linarith
    field_simp
    <;> ring
  rw [he]
  have ht : 0 < p-2 := by linarith
  have hp0 : 0 < p := by linarith
  change 0 ≤ (if Nat.Prime (103+2*k) then 1/(p^2*(p-2)) else (0:ℝ)) ∧ _
  by_cases h : Nat.Prime (103+2*k)
  · simp only [step, h, if_true]
    change 0 ≤ 1/(p^2*(p-2)) ∧ 1/(p^2*(p-2)) ≤ _
    exact ⟨by positivity, one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (by nlinarith) ht.le)⟩
  · simp only [step, h, if_false]
    exact ⟨le_rfl, by positivity⟩

theorem product_budget (k : ℕ) :
    tailProduct k * (1 - budget 0) ≤ 1 - budget k := by
  induction k with
  | zero => simp [tailProduct]
  | succ k ih =>
    obtain ⟨hs,hu⟩ := step_bound k
    have hb : 0 ≤ budget k := by unfold budget; positivity
    rw [tailProduct]
    nlinarith [mul_le_mul_of_nonneg_right ih hs, mul_nonneg hb hs]

theorem finite_euler (k : ℕ) :
    π^2 / 8 * headProduct * tailProduct k - 1 - 2/9 ≤ euler := by
  have hh : 0 ≤ headProduct := by norm_num [headProduct, primes, List.prod_cons]
  have hd : 0 < 1 - budget 0 := by norm_num [budget]
  have hd0 : budget 0 = 1 / (2*101*103) := by norm_num [budget]
  unfold euler
  rw [← hd0]
  change π^2 / 8 * headProduct * tailProduct k - 1 - 2/9 ≤
    (355/113 : ℝ)^2 / 8 * headProduct / (1 - budget 0) - 1 - 2/9
  refine sub_le_sub (sub_le_sub ?_ le_rfl) le_rfl
  have hb : 0 ≤ budget k := by unfold budget; positivity
  rw [le_div_iff₀ hd, mul_assoc (π^2 / 8 * headProduct)]
  calc
    _ ≤ π^2 / 8 * headProduct * 1 :=
      mul_le_mul_of_nonneg_left ((product_budget k).trans (by linarith)) (by positivity)
    _ ≤ _ := by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ pi_pos.le piBounds.2.le 2)
          (by norm_num)) hh

def constantTerm (a b : ℕ) (G : ℕ → ℝ) : ℝ :=
  (sin (base a b) / base a b)^4 -
    (∑' n, G n * retained a b n) / (8 * base a b ^ 4)

open Finset

/-- Increasing list of odd primes at most 2k+1. -/
def sieve : ℕ → List ℕ
  | 0 => []
  | k+1 => if Nat.Prime (2*k+3) then sieve k ++ [2*k+3] else sieve k

theorem sieve_spec (k p : ℕ) :
    p ∈ sieve k ↔ Nat.Prime p ∧ 3 ≤ p ∧ p ≤ 2*k+1 := by
  induction k with
  | zero => simp [sieve]; omega
  | succ k ih =>
    have he : Nat.Prime (2*k+2) → k = 0 := by
      intro hp
      have hd : 2 ∣ 2*k+2 := by omega
      have := (Nat.dvd_prime hp).mp hd
      omega
    rw [sieve]
    split <;> simp only [List.mem_append, List.mem_singleton, ih] <;> grind

def factors (k j : ℕ) := (sieve k).filter (fun p => j % p == 0)
def W (k j : ℕ) : ℝ := weight (j, factors k j)

theorem W_pos (k j : ℕ) : 0 ≤ W k j := by
  let f : ℕ → ℝ := fun p => ((p:ℝ)-1)/((p:ℝ)-2)
  have hprod (l : List ℕ) (hl : ∀ p ∈ l, 3 ≤ p) : 0 ≤ (l.map f).prod := by
    induction l with
    | nil => simp
    | cons p l ih =>
      rw [List.map_cons, List.prod_cons]
      have hp : (3:ℝ) ≤ p := by exact_mod_cast hl p (by simp)
      exact mul_nonneg (div_nonneg (by linarith) (by linarith))
        (ih (fun q hq => hl q (by simp [hq])))
  exact div_nonneg (hprod (factors k j) (fun p hp =>
    ((sieve_spec k p).mp (List.mem_filter.mp hp).1).2.1)) (sq_nonneg _)

theorem W_step (k j : ℕ) (hp : Nat.Prime (2*k+3)) :
    W (k+1) j = W k j +
      (if 2*k+3 ∣ j then W k j else 0) / (((2*k+3:ℕ):ℝ)-2) := by
  have ht : ((2*k+3:ℕ):ℝ)-2 ≠ 0 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
  by_cases hd : 2*k+3 ∣ j
  · have hf : factors (k+1) j = factors k j ++ [2*k+3] := by
      simp [factors, sieve, hp, Nat.mod_eq_zero_of_dvd hd]
    rw [if_pos hd]
    unfold W weight
    simp only [hf, List.map_append, List.prod_append, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have hj : (j:ℝ) = 0 ∨ (j:ℝ) ≠ 0 := eq_or_ne _ _
    rcases hj with h|h
    · simp [h]
    · field_simp
      <;> ring
  · have hm : j % (2*k+3) ≠ 0 := fun he => hd (Nat.dvd_of_mod_eq_zero he)
    have hf : factors (k+1) j = factors k j := by simp [factors,sieve,hp,hm]
    simp [W, hf, hd]

theorem W_mul (k j : ℕ) (hp : Nat.Prime (2*k+3)) :
    W k ((2*k+3)*j) = W k j / ((2*k+3:ℕ):ℝ)^2 := by
  have hf : factors k ((2*k+3)*j) = factors k j := by
    apply List.filter_congr
    intro q hq
    obtain ⟨hq,_,hu⟩ := (sieve_spec k q).mp hq
    have hn : ¬ q ∣ 2*k+3 := by
      intro hd
      have := (Nat.dvd_prime hp).mp hd
      have := hq.two_le
      omega
    simp [← Nat.dvd_iff_mod_eq_zero, hq.dvd_mul, hn]
  unfold W weight
  simp only [hf, Nat.cast_mul, mul_pow]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

def oddSet (m : ℕ) := (range m).image (fun i => 2*i+1)
def mass (k m : ℕ) : ℝ := ∑ j ∈ oddSet m, W k j

theorem scaled (k m : ℕ) (hp : Nat.Prime (2*k+3)) :
    (∑ j ∈ (oddSet m).filter (fun j => 2*k+3 ∣ j), W k j) ≤
      mass k m / ((2*k+3:ℕ):ℝ)^2 := by
  let p := 2*k+3
  have hsub : (oddSet m).filter (fun j => p ∣ j) ⊆ (oddSet m).image (p * ·) := by
    intro j hj
    obtain ⟨hs,q,rfl⟩ := mem_filter.mp hj
    obtain ⟨i,hi,he⟩ := mem_image.mp hs
    have ho : Odd (p*q) := ⟨i,he.symm⟩
    obtain ⟨u,rfl⟩ := (Nat.odd_mul.mp ho).2
    have hq : 2*u+1 ≤ p*(2*u+1) := Nat.le_mul_of_pos_left _ hp.pos
    change 2*i+1 = p*(2*u+1) at he
    rw [← he] at hq
    exact mem_image.mpr ⟨_, mem_image.mpr ⟨u, mem_range.mpr (by
      have := mem_range.mp hi
      omega), rfl⟩, rfl⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => W_pos k j)).trans ?_
  rw [sum_image (by exact fun i _ j _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
  unfold mass
  rw [Finset.sum_div]
  exact le_of_eq (sum_congr rfl fun j _ => W_mul k j hp)

def prodAt (k : ℕ) : ℝ :=
  ((sieve k).map fun (p : ℕ) => 1 + 1 / ((p:ℝ)^2 * ((p:ℝ)-2))).prod

theorem base_mass (m : ℕ) : mass 0 m ≤ π^2/8 := by
  let f := fun n : ℕ => (1:ℝ)/(n:ℝ)^2
  have hs : HasSum f (π^2/6) := hasSum_zeta_two
  have he : HasSum (fun n => f (2*n)) (π^2/6/4) := by
    have heq : (fun n => f (2*n)) = (fun n => f n / 4) := by
      funext n
      simp only [f, Nat.cast_mul, Nat.cast_ofNat, mul_pow, div_eq_mul_inv, mul_inv_rev]
      ring
    rw [heq]
    exact hs.div_const 4
  have ho : Summable (fun n => f (2*n+1)) :=
    hs.summable.comp_injective (show Function.Injective (fun n : ℕ => 2*n+1) by
      intro n n' h
      change 2*n+1 = 2*n'+1 at h
      omega)
  have hh := tsum_even_add_odd (f := f) he.summable ho
  rw [he.tsum_eq, hs.tsum_eq] at hh
  unfold mass oddSet
  rw [sum_image (by intro i _ j _ h; change 2*i+1 = 2*j+1 at h; omega)]
  have ht := ho.sum_le_tsum (range m) (fun n _ => by unfold f; positivity)
  have ht' : (∑ n ∈ range m, f (2*n+1)) ≤ π^2/8 := by linarith
  simpa [W, weight, factors, sieve, f] using ht'

theorem mass_bound (k m : ℕ) : mass k m ≤ π^2/8 * prodAt k := by
  induction k with
  | zero => simpa [prodAt,sieve] using base_mass m
  | succ k ih =>
    by_cases hp : Nat.Prime (2*k+3)
    · let p : ℝ := ((2*k+3:ℕ):ℝ)
      have hp0 : 0 < p := by unfold p; positivity
      have hp2 : 0 < p-2 := by unfold p; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
      have he : prodAt (k+1) = prodAt k * (1+1/(p^2*(p-2))) := by
        simp [prodAt,sieve,hp,p]
      have hm : mass (k+1) m = mass k m +
          (∑ j ∈ (oddSet m).filter (fun j => 2*k+3 ∣ j), W k j) / (p-2) := by
        simp only [mass, W_step k _ hp, sum_add_distrib, ← Finset.sum_div, ← sum_filter, p]
      rw [hm, he, ← mul_assoc, mul_add, mul_one]
      refine add_le_add ih ?_
      refine (div_le_div_of_nonneg_right (scaled k m hp) hp2.le).trans ?_
      refine (div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right ih (sq_nonneg p)) hp2.le).trans_eq ?_
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    · simpa [mass,W,factors,prodAt,sieve,hp] using ih


theorem prod_split (k : ℕ) :
    prodAt (50+k) = headProduct * tailProduct k := by
  induction k with
  | zero =>
    have he : sieve 50 = primes := by decide +kernel
    simp [prodAt,he,headProduct,tailProduct]
  | succ k ih =>
    have he : 2*(50+k)+3 = 103+2*k := by omega
    have hh : prodAt (50+k+1) = prodAt (50+k) * (1 + step k) := by
      by_cases hp : Nat.Prime (103+2*k)
      · simp [prodAt,sieve,he,hp,step]
      · simp [prodAt,sieve,he,hp,step]
    rw [show 50+k.succ = 50+k+1 by omega, hh, ih, tailProduct, mul_assoc]

theorem stable (j k : ℕ) (hj : 0 < j) (hu : j ≤ 2*k+1) :
    ∀ l ≥ k, W l j = W k j := by
  intro l hl
  induction l, hl using Nat.le_induction with
  | base => rfl
  | succ l hl ih =>
    by_cases hp : Nat.Prime (2*l+3)
    · have hn : ¬ 2*l+3 ∣ j := fun h => by have := Nat.le_of_dvd hj h; omega
      rw [W_step l j hp, if_neg hn, zero_div, add_zero, ih]
    · simpa [W,factors,sieve,hp] using ih

def arithmetic (n : ℕ) := W (n+2) (2*n+5)

theorem partial_estimate (m : ℕ) :
    ∑ n ∈ range m, arithmetic n ≤ euler := by
  have he := mass_bound (50+m) (m+2)
  unfold mass oddSet at he
  rw [sum_image (by intro i _ j _ h; change 2*i+1 = 2*j+1 at h; omega), show m+2 = 2+m by omega, Finset.sum_range_add] at he
  have hw1 : W (50+m) 1 = 1 := by
    rw [stable 1 0 (by decide) (by decide) _ (by omega)]
    norm_num [W, weight, factors, sieve]
  have hw3 : W (50+m) 3 = 2/9 := by
    rw [stable 3 1 (by decide) (by decide) _ (by omega)]
    have h : sieve 1 = [3] := by decide +kernel
    norm_num [W, weight, factors, h]
  have heq : (∑ i ∈ range m, W (50+m) (2*(2+i)+1)) = ∑ i ∈ range m, arithmetic i := by
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [show 2*(2+i)+1 = 2*i+5 by omega]
    exact stable (2*i+5) (i+2) (by omega) (by omega) (50+m) (by omega)
  rw [heq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    prod_split] at he
  norm_num only [Nat.reduceMul, Nat.reduceAdd, hw1, hw3] at he
  rw [← mul_assoc (π^2/8)] at he
  linarith [finite_euler m]

set_option maxRecDepth 4096 in
theorem prefix_factors : ∀ n : Fin 49,
    factors 50 (2*n.val+5) = (rowAt n.val).2 := by decide +kernel

def mainGain (a b : ℕ) : ℝ := (sin (base a b) / base a b)^4

def penalty (a b : ℕ) : ℝ :=
  (∑' n, arithmetic n * retained a b n) / (8 * base a b ^ 4)

theorem arithmetic_bounds {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hw : 2*a ≤ b)
    (hd : SmallRemainders a b) :
    gain a b ≤ mainGain a b ∧ penalty a b ≤ loss a b := by
  have hn : ∀ n, 0 ≤ arithmetic n := fun n => W_pos _ _
  have hs := summable_of_sum_range_le hn partial_estimate
  have he := Real.tsum_le_of_sum_range_le hn partial_estimate
  have hp (n : ℕ) (h : n < 49) : arithmetic n = weight (rowAt n) := by
    unfold arithmetic
    rw [← stable (2*n+5) (n+2) (by omega) (by omega) 50 (by omega)]
    unfold W
    rw [show factors 50 (2*n+5) = (rowAt n).2 from prefix_factors ⟨n,h⟩]
    rfl
  exact series_bounds ha hb hw hd hn hp hs he

theorem arithmetic_margins :
    5197/10000 < constantTerm 3 25 arithmetic ∧
    7365/10000 < constantTerm 19 100 arithmetic := by
  obtain ⟨h₁,h₂⟩ := arithmetic_bounds (by decide) (by decide) (by decide) small3
  obtain ⟨h₃,h₄⟩ := arithmetic_bounds (by decide) (by decide) (by decide) small19
  exact ⟨margin3.trans_le (sub_le_sub h₁ h₂), margin19.trans_le (sub_le_sub h₃ h₄)⟩

theorem original_caps :
    mainGain 3 25 < 90920/100000 ∧ penalty 3 25 < 38878/100000 :=
  ⟨lt_of_le_of_lt (gain_le_cap (a := 3) (b := 25) (by decide) (by decide) (by decide)) original_numbers.1,
    (arithmetic_bounds (by decide) (by decide) (by decide) small3).2.trans_lt original_numbers.2⟩

theorem wider_caps :
    mainGain 19 100 < 78635/100000 ∧ penalty 19 100 < 4624/100000 :=
  ⟨lt_of_le_of_lt (gain_le_cap (a := 19) (b := 100) (by decide) (by decide) (by decide)) wider_numbers.1,
    (arithmetic_bounds (by decide) (by decide) (by decide) small19).2.trans_lt wider_numbers.2⟩

theorem original_minor_floor {twins cost major minor ε η : ℝ}
    (h : minor + major = mainGain 3 25 * twins - cost)
    (ht : 0 ≤ twins) (hc : cost ≤ 4 * penalty 3 25 + ε)
    (hm : major ≤ mainGain 3 25 - penalty 3 25 + η) :
    -2076/1000 - ε - η < minor := by
  have ha : 0 ≤ mainGain 3 25 := by unfold mainGain; positivity
  linarith [sieve_floor h ha ht hc hm, original_caps.1, original_caps.2]

theorem wider_minor_floor {twins cost major minor ε η : ℝ}
    (h : minor + major = mainGain 19 100 * twins - cost)
    (ht : 0 ≤ twins) (hc : cost ≤ 4 * penalty 19 100 + ε)
    (hm : major ≤ mainGain 19 100 - penalty 19 100 + η) :
    -926/1000 - ε - η < minor := by
  have ha : 0 ≤ mainGain 19 100 := by unfold mainGain; positivity
  linarith [sieve_floor h ha ht hc hm, wider_caps.1, wider_caps.2]

end RiemannResearch.Analysis.FMZArcMargin
