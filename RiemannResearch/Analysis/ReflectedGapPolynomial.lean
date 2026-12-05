/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SixLineGapWeights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Polynomial sign for the six reflected Poisson kernels

After clearing the six positive denominators the variables are the squared
horizontal displacement (u=(2β-1)^2) and the squared vertical displacement
(v=4(t-γ)^2). Clearing the denominators gives an integer polynomial. We bound its
coefficients as polynomials in $u$ on $[0,1]$. The resulting polynomial in
$x=v-64$ has a positive expansion on $[0,192]$, $[192,960]$ and $[960,∞)$.
The two bounded intervals use the products $(x-a)^j(b-x)^{11-j}$. -/

noncomputable section
namespace RiemannResearch.Analysis.ReflectedGapPolynomial
private def den (a v u : ℝ) := (v + a^2 + u)^2 - 4*a^2*u
/-- Negative of the reflected numerator, with its common factor four removed. -/
def numerator (v u : ℝ) : ℝ :=
  (1005) * (v + 25 - u) * den 9 v u * den 13 v u * den 17 v u * den 21 v u * den 25 v u + (-51606)
      * (v + 81 - u) * den 5 v u * den 13 v u * den 17 v u * den 21 v u * den 25 v u + (246870) *
      (v + 169 - u) * den 5 v u * den 9 v u * den 17 v u * den 21 v u * den 25 v u + (-451333) *
      (v + 289 - u) * den 5 v u * den 9 v u * den 13 v u * den 21 v u * den 25 v u + (366051) * (v
      + 441 - u) * den 5 v u * den 9 v u * den 13 v u * den 17 v u * den 25 v u + (-110975) * (v +
      625 - u) * den 5 v u * den 9 v u * den 13 v u * den 17 v u * den 21 v u
private def lower (x : ℝ) : ℝ :=
  (19033241615237797416599046588 + x * (28467185290925640027474000852 + x *
      (1087085730089427763698889596 + x * (16086627145520847601699416 + x *
      (112871121308583075416640 + x * (376195057031298865224 + x * (447090645858196680 + x *
      (-433711052034120 + x * (-1204389117840 + x * (60722964 + x * (847620 + x * 12)))))))))))

set_option maxHeartbeats 8000000 in
-- Allow the kernel to check the full polynomial or finite rational identity below.
private theorem lower_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ lower x := by
  by_cases h1 : x ≤ 192
  · have ha : 0 ≤ x - 0 := by linarith
    have hb : 0 ≤ 192 - x := by linarith
    have hid : (192:ℝ)^11 * lower x = 19033241615237797416599046588 * (x - 0)^0 * (192 - x)^11 +
        5675065233625338656857597676052 * (x - 0)^1 * (192 - x)^10 +
        95778152401431972791658895265124 * (x - 0)^2 * (192 - x)^9 +
        723625266200018013129974080764204 * (x - 0)^3 * (192 - x)^8 +
        3169102219221465623942456453534808 * (x - 0)^4 * (192 - x)^7 +
        8882759078347086180001885109813064 * (x - 0)^5 * (192 - x)^6 +
        16644096328187390644208898415072584 * (x - 0)^6 * (192 - x)^5 +
        21122297315956465308539290283833944 * (x - 0)^7 * (192 - x)^4 +
        17938123110369483627764276606471724 * (x - 0)^8 * (192 - x)^3 +
        9763505602305846748814378909436516 * (x - 0)^9 * (192 - x)^2 +
        3077786181595095778064888605679892 * (x - 0)^10 * (192 - x)^1 +
        427042853827139171847654719285436 * (x - 0)^11 * (192 - x)^0 := by unfold lower; ring
    have he := show 0 ≤ (192:ℝ)^11 * lower x from hid.symm ▸ (by positivity)
    exact nonneg_of_mul_nonneg_right he (by norm_num)
  · by_cases h2 : x ≤ 960
    · have ha : 0 ≤ x - 192 := by linarith
      have hb : 0 ≤ 960 - x := by linarith
      have hid : (768:ℝ)^11 * lower x = 427042853827139171847654719285436 * (x - 192)^0 * (960 -
          x)^11 + 11176212234112271339361455137979412 * (x - 192)^1 * (960 - x)^10 +
          127842777330190753658577580432480356 * (x - 192)^2 * (960 - x)^9 +
          839405197603377125035318971682704684 * (x - 192)^3 * (960 - x)^8 +
          3490611329684877724522036007807361624 * (x - 192)^4 * (960 - x)^7 +
          9558630029242324292803176767924190024 * (x - 192)^5 * (960 - x)^6 +
          17340935747489396009450879386805736264 * (x - 192)^6 * (960 - x)^5 +
          20407489997880317123605868574576458328 * (x - 192)^7 * (960 - x)^4 +
          14799196220899304024304821627220271404 * (x - 192)^8 * (960 - x)^3 +
          6064121824824997697226011470995836004 * (x - 192)^9 * (960 - x)^2 +
          1307475631010188206351312349761820692 * (x - 192)^10 * (960 - x)^1 +
          186323379575073209228410031906514108 * (x - 192)^11 * (960 - x)^0 := by
        unfold lower
        ring
      have he := show 0 ≤ (768:ℝ)^11 * lower x from hid.symm ▸ (by positivity)
      exact nonneg_of_mul_nonneg_right he (by norm_num)
    · have ha : 0 ≤ x - 960 := by linarith
      rw [show lower x = (186323379575073209228410031906514108 + (x - 960) *
          (966252010827626425991143230741972 + (x - 960) * (5488334471557858176804334391676 + (x -
          960) * (25795244369141007987675581016 + (x - 960) * (71608201195133413960011840 + (x -
          960) * (119887690965863645310024 + (x - 960) * (126670614404268014280 + (x - 960) *
          (85685026509361080 + (x - 960) * (36224531211120 + (x - 960) * (8806130964 + (x - 960) *
          (974340 + (x - 960) * 12))))))))))) by unfold lower; ring]
      positivity

set_option maxHeartbeats 10000000 in
-- Allow the kernel to check the full polynomial or finite rational identity below.
theorem numerator_nonneg {v u : ℝ} (hv : 64 ≤ v) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ numerator v u := by
  let x := v - 64
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hu' : 0 ≤ 1-u := by linarith
  have hl := lower_nonneg hx
  have hid : numerator v u = lower x + ((u * (103239522929494537147408593660 + u *
      (286360320078475365880701204 + u * (307628924356771294475844 + u * (u *
      (51899342029608403800 + u * (2275043367121987752 + u * (u * (u * (594758892 + u *
      832260)))))))))) + x * ((u * (4583625402520540156223422920 + u * (1684975208356812973534404
      + u * (u * (u * (11997349992819618864 + u * (27744556466041896 + u * (u * (u *
      1781064))))))))) + x * ((u * (68889321116550792709694268 + u * (u * (u * (u *
      148054393543928136))))) + x * ((u * (295728562834506259718112 + u * (u * (u *
      (205681722755623848 + u * 285308373985824))))) + x * ((u * (u * (u * (57718343443309656 + u
      * 572532414419304)))) + x * ((u * (u * (u * (419881799518752 + u * 66196184472)))) + x * ((u
      * (u * (102133158416016 + u * (212603568816 + u * (u * 504))))) + x * ((u * (u *
      (129097054224 + u * (u * 1080)))) + x * ((u * (26951142924 + u * (u * 900))) + x * ((u *
      (1903944 + u * 420)) + x * (u * 108))))))))))) + (1-u) * ((149022010508020547064912 + u *
      (149022010508020547064912 + u * (149022010508020547064912 + u * (149022010508020547064912 +
      u * (2020861039663560 + u * (2020861039663560 + u * (2020861039663560 + u * (2800013111376 +
      u * (12 + u * (12 + u * 12)))))))))) + x * ((429511518375834991545648 + u *
      (429511518375834991545648 + u * (429511518375834991545648 + u * (3477152919055557446928 + u
      * (38299309182360 + u * (38299309182360 + u * (38299309182360 + u * (27766067832 + u * (108
      + u * 108))))))))) + x * ((505387314047636580059544 + u * (505387314047636580059544 + u *
      (9857232945060748117608 + u * (1910831263731451800 + u * (10145884057200 + u *
      (10145884057200 + u * (152514403584 + u * (14865648 + u * 420)))))))) + x *
      ((9828878614354587217764 + u * (9828878614354587217764 + u * (46286669137296817716 + u *
      (298625754324 + u * (298625754324 + u * (298625754324 + u * (83169828 + u * 900))))))) + x *
      ((1510797321713131449144 + u * (52034052191791764144 + u * (218795745672 + u * (218795745672
      + u * (218795745672 + u * (191122416 + u * 1080)))))) + x * ((14430262915048270944 + u *
      (60649516095996048 + u * (247318344 + u * (247318344 + u * (247318344 + u * 504))))) + x *
      ((31405372932789216 + u * (190476216 + u * (190476216 + u * 190476216))) + x *
      ((6250897418688 + u * (82431648 + u * 82431648)) + x * (14450508 + u * 14450508))))))))) := by
    have he : v = x + 64 := by dsimp [x]; ring
    rw [he]
    unfold numerator den lower
    ring
  rw [hid]
  positivity


private theorem den_factor (a b v : ℝ) :
    den a v (b^2) = ((a-b)^2+v)*((a+b)^2+v) := by unfold den; ring

private theorem reflected_pair {s b y : ℝ} (hy : 16 ≤ y^2) :
    (s-b)/((s-b)^2+y^2) + (s-(1-b))/((s-(1-b))^2+y^2) =
    4*(2*s-1)*(4*y^2+(2*s-1)^2-(2*b-1)^2)/den (2*s-1) (4*y^2) ((2*b-1)^2) := by
  have hl : 0 < (s-b)^2+y^2 := by nlinarith [sq_nonneg (s-b)]
  have hr : 0 < (s-(1-b))^2+y^2 := by nlinarith [sq_nonneg (s-(1-b))]
  have hd : den (2*s-1) (4*y^2) ((2*b-1)^2) =
      16*((s-b)^2+y^2)*((s-(1-b))^2+y^2) := by unfold den; ring
  rw [hd]
  field_simp [hl.ne',hr.ne']
  <;> ring

/-- Both members of a reflected pair are retained throughout the critical strip. -/
theorem six_reflected_nonpos {b y : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (hy : 16 ≤ y^2) :
    SixLineGap.six (fun (s : ℕ) => ((s:ℝ)-b)/(((s:ℝ)-b)^2+y^2) +
      ((s:ℝ)-(1-b))/(((s:ℝ)-(1-b))^2+y^2)) ≤ 0 := by
  let v := 4*y^2
  let u := (2*b-1)^2
  have hv : 64 ≤ v := by dsimp [v]; linarith
  have hu : 0 ≤ u := sq_nonneg _
  have hu1 : u ≤ 1 := by dsimp [u]; nlinarith [mul_nonneg hb (sub_nonneg.mpr hb1)]
  have hd (a : ℝ) : 0 < den a v u := by
    dsimp only [u]; rw [den_factor]
    exact mul_pos (by nlinarith [sq_nonneg (a-(2*b-1))]) (by nlinarith [sq_nonneg (a+(2*b-1))])
  let D := den 5 v u * den 9 v u * den 13 v u * den 17 v u * den 21 v u * den 25 v u
  have hD : 0 < D := by dsimp only [D]; exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (hd _) (hd _)) (hd _)) (hd _)) (hd _)) (hd _)
  have H := numerator_nonneg hv hu hu1
  unfold SixLineGap.six
  simp only [reflected_pair hy, Nat.cast_ofNat]
  norm_num only [show (2:ℝ)*3-1 = 5 by norm_num, show (2:ℝ)*5-1 = 9 by norm_num,
    show (2:ℝ)*7-1 = 13 by norm_num, show (2:ℝ)*9-1 = 17 by norm_num,
    show (2:ℝ)*11-1 = 21 by norm_num, show (2:ℝ)*13-1 = 25 by norm_num]
  change (-201)*(20*(v+25-u)/den 5 v u) +
    (5734)*(36*(v+81-u)/den 9 v u) +
    (-18990)*(52*(v+169-u)/den 13 v u) +
    (26549)*(68*(v+289-u)/den 17 v u) +
    (-17431)*(84*(v+441-u)/den 21 v u) +
    (4439)*(100*(v+625-u)/den 25 v u) ≤ 0
  apply (mul_le_mul_iff_of_pos_right hD).mp
  rw [zero_mul]
  calc
    _ = -4 * numerator v u := by
      dsimp only [D, numerator]
      field_simp [(hd 5).ne',(hd 9).ne',(hd 13).ne',(hd 17).ne',(hd 21).ne',(hd 25).ne']
      <;> ring
    _ ≤ 0 := by linarith

end RiemannResearch.Analysis.ReflectedGapPolynomial
