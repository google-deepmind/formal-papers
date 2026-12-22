module

public import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.PrawitzKernel

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.PrawitzGaussianSmoothing

/-!
# Certified Fixed-Point Arithmetic and Kernel/Integral Enclosures

This module provides a kernel-reducible natural-number fixed-point arithmetic layer
(`fpScale = 1000000`) together with certified upper and lower enclosures for:

1. **Elementary arithmetic and roots**: `mulLo`, `mulHi`, `divLo`, `divHi`, `powHi`,
   `fastSqrtLo`, `fastSqrtHi`.
2. **Exponential and trigonometric functions**: `expNegHi`, `expNegLo`, `expPosHi`,
   `oneSubCosLoOn4TwoPi`, `cosTaylorHi`, `sinTaylorLo`, `absCosHiOn`.
3. **Prawitz kernel and Gaussian moment integrals**: `kHiPoint`, `intKHi`, `uKHiOn`, `kDiffHi`,
   `intExpNegHalfSqHi`, `intT2ExpNegASqHi`, `intT3ExpNegASqHi`.

These primitives and soundness theorems support certified numerical enclosures for Prawitz
smoothing and Gaussian tail integrals in Berry–Esseen bounds under standard Lean axioms.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace PaperLib.Probability.CentralLimitTheorem.BerryEsseen

/-! ### Part I: Computable Fixed-Point Primitives -/

/-- Fixed-point scaling factor `10^6`. -/
@[expose] def fpScale : ℕ := 1000000

/-- Lower 6-digit fixed-point bound for `π`. -/
@[expose] def piLo : ℕ := 3141592

/-- Upper 6-digit fixed-point bound for `π`. -/
@[expose] def piHi : ℕ := 3141593

/-- Lower 6-digit fixed-point bound for `π / 2`. -/
@[expose] def halfPiLo : ℕ := 1570796

/-- Upper 6-digit fixed-point bound for `π / 2`. -/
@[expose] def halfPiHi : ℕ := 1570797

/-- Upper 6-digit fixed-point bound for `1 / π`. -/
@[expose] def invPiHi : ℕ := 318310

/-- Lower 6-digit fixed-point bound for `2π`. -/
@[expose] def twoPiLo : ℕ := 6283185

/-- Upper 6-digit fixed-point bound for `2π`. -/
@[expose] def twoPiHi : ℕ := 6283186

/-- Upper 6-digit fixed-point bound for `1 / (2π)`. -/
@[expose] def invTwoPiHi : ℕ := 159155

/-- Upper 6-digit fixed-point bound for `1 / (2π^2)`. -/
@[expose] def invTwoPiSqHi : ℕ := 50661

/-- Fixed-point rounded-down multiplication. -/
@[expose] def mulLo (a b : ℕ) : ℕ := (a * b) / fpScale

/-- Fixed-point rounded-up multiplication. -/
@[expose] def mulHi (a b : ℕ) : ℕ := (a * b + fpScale - 1) / fpScale

/-- Fixed-point rounded-down division (returning `0` on division by `0`). -/
@[expose] def divLo (a b : ℕ) : ℕ := if b = 0 then 0 else (a * fpScale) / b

/-- Fixed-point rounded-up division (returning `fpScale * 10000` on division by `0`). -/
@[expose] def divHi (a b : ℕ) : ℕ :=
  if b = 0 then fpScale * 10000 else (a * fpScale + b - 1) / b

/-- Fixed-point rounded-up binary exponentiation (structurally recursive fuel helper). -/
@[expose] def powHiAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, acc, _, _ => acc
  | k + 1, acc, base, n =>
    if n = 0 then acc
    else
      let acc' := if n % 2 = 1 then mulHi acc base else acc
      powHiAux k acc' (mulHi base base) (n / 2)

/-- Fixed-point rounded-up binary exponentiation. -/
@[expose] def powHi (a n : ℕ) : ℕ := powHiAux (Nat.log2 n + 1) fpScale a n

/-- Fixed-step Newton iteration for integer square root. -/
@[expose] def fastSqrtIter : ℕ → ℕ → ℕ → ℕ
  | 0, _, r => r
  | k + 1, n, r => if r = 0 then 0 else fastSqrtIter k n ((r + n / r) / 2)

/-- Fast integer square-root approximation initialized at `1 <<< (log2 n / 2 + 1)`. -/
@[expose] def fastSqrtCore (n : ℕ) : ℕ :=
  if n = 0 then 0
  else
    let init := 1 <<< ((Nat.log2 n) / 2 + 1)
    fastSqrtIter 12 n init

/-- Fixed-point rounded-down square root of `x / fpScale`. -/
@[expose] def fastSqrtLo (x : ℕ) : ℕ :=
  let n := x * fpScale
  let r := fastSqrtCore n
  if r * r ≤ n then r else 0

/-- Fixed-point rounded-up square root of `x / fpScale`. -/
@[expose] def fastSqrtHi (x : ℕ) : ℕ :=
  let n := x * fpScale
  let r := fastSqrtCore n
  let r' := if r * r < n then r + 1 else r
  if n ≤ r' * r' then r' else x + fpScale

/-- Fixed-point upper bound for `exp (-(x / fpScale))` via 32-fold argument halving. -/
@[expose] def expNegHi (x : ℕ) : ℕ :=
  let y := x / 32
  let y2 := mulLo y y
  let y3 := mulLo y2 y
  let y4 := mulLo y3 y
  let denom := fpScale + y + y2 / 2 + y3 / 6 + y4 / 24
  let r0 := divHi fpScale denom
  let r1 := mulHi r0 r0
  let r2 := mulHi r1 r1
  let r3 := mulHi r2 r2
  let r4 := mulHi r3 r3
  let r5 := mulHi r4 r4
  min r5 fpScale

/-- Fixed-point lower bound for `exp (-(x / fpScale))` via 32-fold argument halving. -/
@[expose] def expNegLo (x : ℕ) : ℕ :=
  let y := (x + 31) / 32
  let y2 := mulLo y y
  let y3 := mulHi (mulHi y y) y
  let pos := fpScale + y2 / 2
  let neg := y + (y3 + 5) / 6
  if pos ≤ neg then 0
  else
    let r0 := pos - neg
    let r1 := mulLo r0 r0
    let r2 := mulLo r1 r1
    let r3 := mulLo r2 r2
    let r4 := mulLo r3 r3
    mulLo r4 r4

/-- Fixed-point upper bound for `exp (x / fpScale)` via 16-fold argument halving. -/
@[expose] def expPosHi (x : ℕ) : ℕ :=
  let y := (x + 15) / 16
  if y > fpScale then 1000 * fpScale
  else
    let y2 := mulHi y y
    let y3 := mulHi y2 y
    let y4 := mulHi y3 y
    let y5 := mulHi y4 y
    let r0 := fpScale + y + (y2 + 1) / 2 + (y3 + 5) / 6 + (y4 + 23) / 24 + (y5 + 59) / 60
    let r1 := mulHi r0 r0
    let r2 := mulHi r1 r1
    let r3 := mulHi r2 r2
    mulHi r3 r3

/-- Fixed-point lower bound for `1 - cos v` on `[4, 2π]` via eighth-order Taylor at `2π`. -/
@[expose] def oneSubCosLoOn4TwoPi (vHi : ℕ) : ℕ :=
  if vHi ≥ twoPiLo then 0
  else
    let y := twoPiLo - vHi
    let y2l := mulLo y y
    let y2h := mulHi y y
    let y4h := mulHi y2h y2h
    let y6l := mulLo (mulLo y2l y2l) y2l
    let y8h := mulHi y4h y4h
    let pos := y2l / 2 + y6l / 720
    let neg := (y4h + 23) / 24 + (y8h + 40319) / 40320
    pos - neg

/-- Fixed-point eighth-order Taylor upper bound for `cos (x / fpScale)` on `x ≥ 0`. -/
@[expose] def cosTaylorHi (x : ℕ) : ℕ :=
  let x2l := mulLo x x
  let x2h := mulHi x x
  let x4h := mulHi x2h x2h
  let x6l := mulLo (mulLo x2l x2l) x2l
  let x8h := mulHi x4h x4h
  let pos := fpScale + (x4h + 23) / 24 + (x8h + 40319) / 40320
  let neg := x2l / 2 + x6l / 720
  min fpScale (pos - neg)

/-- Fixed-point seventh-order Taylor lower bound for `sin (x / fpScale)` on `x ≥ 0`. -/
@[expose] def sinTaylorLo (x : ℕ) : ℕ :=
  let x2l := mulLo x x
  let x2h := mulHi x x
  let x3h := mulHi x2h x
  let x5l := mulLo (mulLo x2l x2l) x
  let x7h := mulHi (mulHi x2h x2h) x3h
  let pos := x + x5l / 120
  let neg := (x3h + 5) / 6 + (x7h + 5039) / 5040
  pos - neg

/-- Fixed-point upper bound for `|cos s|` on `[sLo / fpScale, sHi / fpScale]`. -/
@[expose] def absCosHiOn (sLo sHi : ℕ) : ℕ :=
  if sHi ≤ halfPiLo then cosTaylorHi sLo
  else if halfPiHi ≤ sLo ∧ sHi ≤ piLo then cosTaylorHi (piLo - sHi)
  else if sLo ≤ halfPiHi ∧ halfPiLo ≤ sHi ∧ sHi ≤ piLo then
    max (cosTaylorHi sLo) (cosTaylorHi (piLo - sHi))
  else if piHi ≤ sLo ∧ sHi ≤ piLo + halfPiLo then cosTaylorHi (sLo - piHi)
  else fpScale

/-- Fixed-point upper bound for `‖prawitzComplexWeight (u / fpScale)‖`.

Combines the global bound `u * ‖K(u)‖ ≤ 0.3264` (`326400 / fpScale`) with direct
trigonometric evaluation on `u ≤ 1/2` (`500000 / fpScale`) and the quadratic envelope
`prawitzSinWeight u ≤ (π / 2) * (1 - u)²` on `u > 1/2`. -/
@[expose] def kHiPoint (u : ℕ) : ℕ :=
  let b := divHi 326400 u
  if u ≤ 500000 then
    let xLo := mulLo piLo u
    let sl := sinTaylorLo xLo
    if 0 < sl then
      let wsHi := divHi (mulHi (fpScale - u) (cosTaylorHi xLo)) sl + invPiHi
      min b (fastSqrtHi (mulHi (fpScale - u) (fpScale - u) + mulHi wsHi wsHi))
    else b
  else
    let om := fpScale - u
    let q := mulHi halfPiHi om
    min b (mulHi om (fastSqrtHi (fpScale + mulHi q q)))

/-- Fixed-point upper bound for `∫ u in Ioo (ua/S) (ub/S), ‖prawitzComplexWeight u‖`.

Uses monotonicity of `‖K‖` on `(0, 1)` together with the linear envelope
`‖K(u)‖ ≤ (1 - u) * √(1 + (π / 2 * (1 - ua / S))²)` when `ua / S ≥ 1/2` (`500000`). -/
@[expose] def intKHi (ua ub : ℕ) : ℕ :=
  let b := mulHi (kHiPoint ua) (ub - ua)
  if 500000 ≤ ua then
    let omA := fpScale - ua
    let omB := fpScale - ub
    let q := mulHi halfPiHi omA
    let fac := fastSqrtHi (fpScale + mulHi q q)
    min b (mulHi fac (mulHi ((omA + omB + 1) / 2) (ub - ua)))
  else b

/-- Fixed-point upper bound for `u * ‖prawitzComplexWeight u‖` on `[ua/S, ub/S]`.

Combines the small-`u` bound `1 / π + 0.53 * u²` (`530000 / fpScale`), the global bound
`0.3264` (`326400 / fpScale`), and the endpoint product `(ub / S) * kHiPoint ua`. -/
@[expose] def uKHiOn (ua ub : ℕ) : ℕ :=
  let b := min (invPiHi + mulHi 530000 (mulHi ub ub)) 326400
  if 0 < ua then min b (mulHi ub (kHiPoint ua)) else b

/-- Fixed-point upper bound for `‖prawitzComplexWeight u - I / (π u)‖` on `[uLo/S, uHi/S]`.

Combines the global linear envelope `1 - 0.68 * u` (`680000 / fpScale`), the refined
quadratic bound `1 - u + 0.55 * u²` (`550000 / fpScale`) valid for `u ≤ 0.9` (`900000`),
and the trivial bound `1`. -/
@[expose] def kDiffHi (uLo uHi : ℕ) : ℕ :=
  let b := fpScale - mulLo 680000 uLo
  let b' := if uHi ≤ 900000 then min b (fpScale - uLo + mulHi 550000 (mulHi uLo uLo)) else b
  min b' fpScale

/-- Fixed-point upper bound for `∫ t in Ioo (a/S) (b/S), exp (-t² / 2)`. -/
@[expose] def intExpNegHalfSqHi (a b : ℕ) : ℕ :=
  let rect := mulHi (expNegHi (mulLo a a / 2)) (b - a)
  let c := (a + b) / 2
  let d1 := mulHi c (c - a)
  if c = 0 ∨ (d1 + 15) / 16 > fpScale then rect
  else
    let e0 := expNegHi (mulLo c c / 2)
    let ep := expPosHi d1
    let em := expNegLo (mulHi c (b - c))
    min rect (divHi (mulHi e0 (ep - em)) c)

/-- Fixed-point upper bound for `∫ t in Ioo (a/S) (b/S), t² * exp (-aLo/S * t²)`. -/
@[expose] def intT2ExpNegASqHi (aLo a b : ℕ) : ℕ :=
  let ub3 := mulHi (mulHi b b) b
  let ua3 := mulLo (mulLo a a) a
  let rect := mulHi (expNegHi (mulLo aLo (mulLo a a))) ((ub3 - ua3 + 2) / 3)
  let c := (a + b) / 2
  let lam := 2 * mulLo aLo c
  let d1 := mulHi lam (c - a)
  if lam = 0 ∨ (d1 + 15) / 16 > fpScale then rect
  else
    let laHi := mulHi lam a
    let lbLo := mulLo lam b
    let paHi := mulHi laHi laHi + 2 * laHi + 2 * fpScale
    let pbLo := mulLo lbLo lbLo + 2 * lbLo + 2 * fpScale
    let ep := expPosHi d1
    let em := expNegLo (mulHi lam (b - c))
    let t1 := mulHi paHi ep
    let t2 := mulLo pbLo em
    let e0 := expNegHi (mulLo lam c / 2)
    let lam3Lo := mulLo (mulLo lam lam) lam
    if lam3Lo = 0 then rect else min rect (divHi (mulHi e0 (t1 - t2)) lam3Lo)

/-- Fixed-point upper bound for `∫ t in Ioo (a/S) (b/S), t³ * exp (-aLo/S * t²)`. -/
@[expose] def intT3ExpNegASqHi (aLo a b : ℕ) : ℕ :=
  let ub4 := mulHi (mulHi b b) (mulHi b b)
  let ua4 := mulLo (mulLo a a) (mulLo a a)
  let rect := mulHi (expNegHi (mulLo aLo (mulLo a a))) ((ub4 - ua4 + 3) / 4)
  if aLo = 0 then rect
  else
    let aa2Lo := mulLo aLo (mulLo a a)
    let aa2Hi := mulHi aLo (mulHi a a)
    let ab2Lo := mulLo aLo (mulLo b b)
    let ab2Hi := mulHi aLo (mulHi b b)
    let t1 := mulHi (aa2Hi + fpScale) (expNegHi aa2Lo)
    let t2 := mulLo (ab2Lo + fpScale) (expNegLo ab2Hi)
    let den := 2 * mulLo aLo aLo
    if den = 0 then rect else min rect (divHi (t1 - t2) den)

/-! ### Part II: Real-Valued Scaling and Arithmetic Soundness -/

/-- Real value `(m : ℝ) / fpScale` represented by a fixed-point natural `m`. -/
noncomputable def sc (m : ℕ) : ℝ := (m : ℝ) / fpScale

lemma sc_eq_div (m : ℕ) : sc m = (m : ℝ) / 1000000 := by
  simp only [sc, fpScale]; norm_num

lemma fpScale_pos : (0 : ℝ) < (fpScale : ℝ) := by norm_num [fpScale]

lemma sc_nonneg (m : ℕ) : 0 ≤ sc m := by simp only [sc]; positivity

lemma sc_pos {m : ℕ} (hm : 0 < m) : 0 < sc m := by
  simp only [sc]; exact div_pos (by exact_mod_cast hm) fpScale_pos

lemma sc_mono {a b : ℕ} (hab : a ≤ b) : sc a ≤ sc b := by
  simp only [sc]; exact div_le_div_of_nonneg_right (by exact_mod_cast hab) fpScale_pos.le

lemma sc_lt {a b : ℕ} (hab : a < b) : sc a < sc b := by
  simp only [sc]; exact div_lt_div_of_pos_right (by exact_mod_cast hab) fpScale_pos

lemma sc_zero : sc 0 = 0 := by simp [sc]

lemma sc_fpScale : sc fpScale = 1 := by simp [sc, fpScale_pos.ne']

lemma sc_add (a b : ℕ) : sc (a + b) = sc a + sc b := by
  simp only [sc]; push_cast; ring

lemma sc_sub {a b : ℕ} (h : b ≤ a) : sc (a - b) = sc a - sc b := by
  simp only [sc, Nat.cast_sub h, sub_div]

lemma sc_min (a b : ℕ) : sc (min a b) = min (sc a) (sc b) := by
  rcases le_total a b with h | h
  · simp [min_eq_left h, min_eq_left (sc_mono h)]
  · simp [min_eq_right h, min_eq_right (sc_mono h)]

lemma sc_max (a b : ℕ) : sc (max a b) = max (sc a) (sc b) := by
  rcases le_total a b with h | h
  · simp [max_eq_right h, max_eq_right (sc_mono h)]
  · simp [max_eq_left h, max_eq_left (sc_mono h)]

lemma mulLo_le (a b : ℕ) : sc (mulLo a b) ≤ sc a * sc b := by
  simp only [sc, mulLo, fpScale]
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  have h : ((a * b) / 1000000 : ℕ) * 1000000 ≤ a * b := Nat.div_mul_le_self _ _
  have hr : (((a * b) / 1000000 : ℕ) : ℝ) * 1000000 ≤ (a : ℝ) * b := by exact_mod_cast h
  linarith

lemma le_mulHi (a b : ℕ) : sc a * sc b ≤ sc (mulHi a b) := by
  simp only [sc, mulHi, fpScale]
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  have h : a * b ≤ ((a * b + 1000000 - 1) / 1000000) * 1000000 := by omega
  have hr : (a : ℝ) * b ≤ (((a * b + 1000000 - 1) / 1000000 : ℕ) : ℝ) * 1000000 := by
    exact_mod_cast h
  linarith

private lemma nat_le_ceil_mul (m d : ℕ) (hd : 0 < d) : m ≤ ((m + d - 1) / d) * d := by
  have hdm := Nat.div_add_mod (m + d - 1) d
  rw [mul_comm] at hdm
  have hm := Nat.mod_lt (m + d - 1) hd
  omega

lemma divLo_le (a : ℕ) {b : ℕ} (hb : 0 < b) : sc (divLo a b) ≤ sc a / sc b := by
  simp only [sc, divLo, hb.ne', ↓reduceIte, fpScale]
  push_cast
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_div_div_cancel_right₀ (by norm_num), div_le_div_iff₀ (by positivity) hbR]
  exact_mod_cast Nat.div_mul_le_self (a * 1000000) b

lemma le_divHi (a : ℕ) {b : ℕ} (hb : 0 < b) : sc a / sc b ≤ sc (divHi a b) := by
  simp only [sc, divHi, hb.ne', ↓reduceIte, fpScale]
  push_cast
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_div_div_cancel_right₀ (by norm_num), div_le_div_iff₀ hbR (by positivity)]
  exact_mod_cast nat_le_ceil_mul (a * 1000000) b hb

private lemma powHiAux_spec : ∀ (k acc base n : ℕ) {x y : ℝ},
    n < 2 ^ k → 0 ≤ x → x ≤ sc acc → 0 ≤ y → y ≤ sc base →
    x * y ^ n ≤ sc (powHiAux k acc base n) := by
  intro k
  induction k with
  | zero =>
    intro acc base n x y hkn _ hx _ _
    have hn0 : n = 0 := by simp at hkn; omega
    subst hn0; simpa [powHiAux] using hx
  | succ k ih =>
    intro acc base n x y hkn hx0 hx hy0 hy
    rw [powHiAux]
    have hdiv : n / 2 < 2 ^ k := by rw [pow_succ'] at hkn; omega
    split_ifs with hn0 hodd
    · subst hn0; simpa using hx
    · have h1 : x * y ^ n = (x * y) * (y ^ 2) ^ (n / 2) := by
        rw [← pow_mul, show x * y * y ^ (2 * (n / 2)) = x * (y ^ (2 * (n / 2)) * y) by ring,
          ← pow_succ, show 2 * (n / 2) + 1 = n by omega]
      rw [h1]
      exact ih _ _ (n / 2) hdiv (mul_nonneg hx0 hy0)
        ((mul_le_mul hx hy hy0 (sc_nonneg acc)).trans (le_mulHi acc base))
        (sq_nonneg y) ((pow_le_pow_left₀ hy0 hy 2).trans (by simpa [sq] using le_mulHi base base))
    · have h1 : x * y ^ n = x * (y ^ 2) ^ (n / 2) := by
        rw [← pow_mul, show 2 * (n / 2) = n by omega]
      rw [h1]
      exact ih _ _ (n / 2) hdiv hx0 hx (sq_nonneg y)
        ((pow_le_pow_left₀ hy0 hy 2).trans (by simpa [sq] using le_mulHi base base))

lemma pow_le_powHi {a n : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ sc a) :
    x ^ n ≤ sc (powHi a n) := by
  have hlog : n < 2 ^ (Nat.log2 n + 1) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  simpa [powHi] using
    powHiAux_spec (Nat.log2 n + 1) fpScale a n (x := 1) (y := x)
      hlog zero_le_one (by rw [sc_fpScale]) hx0 hx

lemma fastSqrtLo_le (x : ℕ) : sc (fastSqrtLo x) ^ 2 ≤ sc x := by
  simp only [fastSqrtLo]
  split_ifs with h
  · simp only [sc, fpScale]; push_cast
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hr : ((fastSqrtCore (x * 1000000) * fastSqrtCore (x * 1000000) : ℕ) : ℝ) ≤
        ((x * 1000000 : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at hr; linarith
  · simp only [sc, Nat.cast_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]; positivity

lemma le_fastSqrtHi (x : ℕ) : sc x ≤ sc (fastSqrtHi x) ^ 2 := by
  simp only [fastSqrtHi]
  set r := fastSqrtCore (x * fpScale)
  set r' := if r * r < x * fpScale then r + 1 else r
  split_ifs with h
  · simp only [sc, fpScale]; push_cast
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hr : ((x * fpScale : ℕ) : ℝ) ≤ ((r' * r' : ℕ) : ℝ) := by exact_mod_cast h
    simp only [fpScale] at hr; push_cast at hr; linarith
  · simp only [sc, fpScale]; push_cast
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

lemma fastSqrtLo_le_sqrt {x : ℕ} {y : ℝ} (hxy : sc x ≤ y) :
    sc (fastSqrtLo x) ≤ Real.sqrt y :=
  Real.le_sqrt_of_sq_le ((fastSqrtLo_le x).trans hxy)

lemma sqrt_le_fastSqrtHi {x : ℕ} {y : ℝ} (hyx : y ≤ sc x) :
    Real.sqrt y ≤ sc (fastSqrtHi x) :=
  Real.sqrt_le_iff.mpr ⟨sc_nonneg _, hyx.trans (le_fastSqrtHi x)⟩

lemma fpScale_eq : fpScale = 1000000 := rfl

@[simp] lemma mulLo_zero_right (a : ℕ) : mulLo a 0 = 0 := by simp [mulLo]

@[simp] lemma divHi_zero (a : ℕ) : divHi a 0 = fpScale * 10000 := rfl

lemma divLo_pos_of_le {a b : ℕ} (hb : 0 < b) (h : b ≤ a * fpScale) : 0 < divLo a b := by
  simp only [divLo, hb.ne', ↓reduceIte]
  exact Nat.div_pos h hb

lemma sc_piLo : sc piLo = 3141592 / 1000000 := by norm_num [sc, piLo, fpScale]

lemma sc_piHi : sc piHi = 3141593 / 1000000 := by norm_num [sc, piHi, fpScale]

lemma piLo_lt_pi : sc piLo < Real.pi := by
  have h := Real.pi_gt_d20; norm_num [sc, piLo, fpScale]; linarith

lemma pi_lt_piHi : Real.pi < sc piHi := by
  have h := Real.pi_lt_d20; norm_num [sc, piHi, fpScale]; linarith

lemma halfPiLo_lt_halfPi : sc halfPiLo < Real.pi / 2 := by
  have h := Real.pi_gt_d20; norm_num [sc, halfPiLo, fpScale]; linarith

lemma halfPi_lt_halfPiHi : Real.pi / 2 < sc halfPiHi := by
  have h := Real.pi_lt_d20; norm_num [sc, halfPiHi, fpScale]; linarith

lemma inv_pi_lt_invPiHi : 1 / Real.pi < sc invPiHi := by
  rw [div_lt_iff₀ Real.pi_pos]
  have h := Real.pi_gt_d20; norm_num [sc, invPiHi, fpScale]; linarith

lemma twoPiLo_lt_twoPi : sc twoPiLo < 2 * Real.pi := by
  have h := Real.pi_gt_d20; norm_num [sc, twoPiLo, fpScale]; linarith

lemma twoPi_lt_twoPiHi : 2 * Real.pi < sc twoPiHi := by
  have h := Real.pi_lt_d20; norm_num [sc, twoPiHi, fpScale]; linarith

lemma inv_twoPi_lt_invTwoPiHi : 1 / (2 * Real.pi) < sc invTwoPiHi := by
  rw [div_lt_iff₀ (by positivity)]
  have h := Real.pi_gt_d20; norm_num [sc, invTwoPiHi, fpScale]; linarith

lemma inv_twoPiSq_lt_invTwoPiSqHi : 1 / (2 * Real.pi ^ 2) < sc invTwoPiSqHi := by
  rw [div_lt_iff₀ (by positivity)]
  have h := Real.pi_gt_d20
  have h2 : (98696044 / 10000000 : ℝ) < Real.pi ^ 2 := by nlinarith
  norm_num [sc, invTwoPiSqHi, fpScale]; linarith

/-- Fixed-point floor division by `d > 0` lower-bounds `sc m / d`. -/
lemma nat_div_sc_le (m d : ℕ) (hd : 0 < d) : sc (m / d) ≤ sc m / d := by
  simp only [sc]
  rw [div_div, div_le_div_iff₀ fpScale_pos (mul_pos fpScale_pos (by exact_mod_cast hd))]
  have h : (m / d) * (fpScale * d) ≤ m * fpScale := calc
    (m / d) * (fpScale * d) = ((m / d) * d) * fpScale := by ring
    _ ≤ m * fpScale := Nat.mul_le_mul_right fpScale (Nat.div_mul_le_self m d)
  exact_mod_cast h

/-- Fixed-point ceiling division by `d > 0` upper-bounds `sc m / d`. -/
lemma sc_div_le_nat_ceil (m d : ℕ) (hd : 0 < d) :
    sc m / d ≤ sc ((m + d - 1) / d) := by
  simp only [sc]
  rw [div_div, div_le_div_iff₀ (mul_pos fpScale_pos (by exact_mod_cast hd)) fpScale_pos]
  have h : m * fpScale ≤ ((m + d - 1) / d) * (fpScale * d) := calc
    m * fpScale ≤ (((m + d - 1) / d) * d) * fpScale :=
      Nat.mul_le_mul_right fpScale (nat_le_ceil_mul m d hd)
    _ = ((m + d - 1) / d) * (fpScale * d) := by ring
  exact_mod_cast h

private lemma exp_neg_le_poly4 {v : ℝ} (hv : 0 ≤ v) :
    1 + v + v ^ 2 / 2 + v ^ 3 / 6 + v ^ 4 / 24 ≤ Real.exp v := by
  have h := Real.sum_le_exp_of_nonneg hv 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h; linarith

private lemma poly3_le_exp_neg {v : ℝ} (hv : 0 ≤ v) :
    1 - v + v ^ 2 / 2 - v ^ 3 / 6 ≤ Real.exp (-v) := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.exp (-t) - (1 - t) := fun t _ ↦ by
    linarith [Real.add_one_le_exp (-t)]
  have h2 : MonotoneOn (fun t : ℝ ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ 1 - s + s ^ 2 / 2 - Real.exp (-s))
          (t - 1 + Real.exp (-t)) t :=
        ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
          ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_neg t).exp)).congr_deriv
          (by dsimp; ring)
      rw [interior_Ici] at ht; rw [hd.deriv]; linarith [h1 t ht.le]
  have h2_le : ∀ t : ℝ, 0 ≤ t → 0 ≤ 1 - t + t ^ 2 / 2 - Real.exp (-t) := fun t ht ↦ by
    have := h2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht; norm_num at this; linarith
  have h3 : MonotoneOn (fun t : ℝ ↦ Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6))
      (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-s) - (1 - s + s ^ 2 / 2 - s ^ 3 / 6))
          (1 - t + t ^ 2 / 2 - Real.exp (-t)) t :=
        (((hasDerivAt_neg t).exp).sub
          ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
            ((hasDerivAt_pow 2 t).div_const 2)).sub
            ((hasDerivAt_pow 3 t).div_const 6))).congr_deriv (by dsimp; ring)
      rw [interior_Ici] at ht; rw [hd.deriv]; exact h2_le t ht.le
  have h3_le := h3 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hv) hv
  norm_num at h3_le; linarith

private lemma exp_le_poly5_of_le_one {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    Real.exp v ≤ 1 + v + v ^ 2 / 2 + v ^ 3 / 6 + v ^ 4 / 24 + v ^ 5 / 60 := by
  have hb := Real.exp_bound (x := v) (n := 5) (by rw [abs_of_nonneg hv0]; exact hv1) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
  have h1 := (abs_le.mp hb).2
  rw [abs_of_nonneg hv0] at h1
  have hv5 : 0 ≤ v ^ 5 := pow_nonneg hv0 5
  norm_num at h1; linarith

lemma exp_neg_le_expNegHi {x : ℕ} {u : ℝ} (hux : sc x ≤ u) :
    Real.exp (-u) ≤ sc (expNegHi x) := by
  refine (Real.exp_le_exp.mpr (neg_le_neg hux)).trans ?_
  simp only [expNegHi]
  set y := x / 32; set y2 := mulLo y y; set y3 := mulLo y2 y; set y4 := mulLo y3 y
  set denom := fpScale + y + y2 / 2 + y3 / 6 + y4 / 24
  have hy_le : sc y ≤ sc x / 32 := nat_div_sc_le x 32 (by norm_num)
  have hy2 : sc y2 ≤ sc y ^ 2 := (mulLo_le y y).trans_eq (by ring)
  have hy3 : sc y3 ≤ sc y ^ 3 := (mulLo_le y2 y).trans (by nlinarith [sc_nonneg y])
  have hy4 : sc y4 ≤ sc y ^ 4 :=
    (mulLo_le y3 y).trans (by nlinarith [sc_nonneg y, pow_nonneg (sc_nonneg y) 2])
  have hden_le : sc denom ≤ Real.exp (sc y) := by
    have h2 := nat_div_sc_le y2 2 (by norm_num)
    have h3 := nat_div_sc_le y3 6 (by norm_num)
    have h4 := nat_div_sc_le y4 24 (by norm_num)
    have hsc_den : sc denom = 1 + sc y + sc (y2 / 2) + sc (y3 / 6) + sc (y4 / 24) := by
      simp only [denom, sc_add, sc_fpScale]
    exact (by linarith : sc denom ≤ 1 + sc y + sc y ^ 2 / 2 + sc y ^ 3 / 6 + sc y ^ 4 / 24).trans
      (exp_neg_le_poly4 (sc_nonneg y))
  have hden_pos : 0 < denom := by simp [denom, fpScale]
  set r0 := divHi fpScale denom
  have hr0 : Real.exp (-sc y) ≤ sc r0 := by
    have h1 := div_le_div_of_nonneg_left zero_le_one (sc_pos hden_pos) hden_le
    rw [Real.exp_neg, inv_eq_one_div]
    refine h1.trans ?_
    rw [← sc_fpScale]
    exact le_divHi fpScale hden_pos
  have hsq : ∀ {m : ℕ} {a : ℝ}, 0 ≤ a → a ≤ sc m → a ^ 2 ≤ sc (mulHi m m) :=
    fun {_ _} ha hm ↦ (pow_le_pow_left₀ ha hm 2).trans (by simpa [sq] using le_mulHi _ _)
  have h5 := hsq (sq_nonneg _) (hsq (sq_nonneg _) (hsq (sq_nonneg _)
    (hsq (sq_nonneg _) (hsq (Real.exp_pos _).le hr0))))
  have hexp32 : Real.exp (-(32 * sc y)) = (((((Real.exp (-sc y) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) := by
    simp only [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have h32 : Real.exp (-sc x) ≤ Real.exp (-(32 * sc y)) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [sc_min, sc_fpScale]
  exact le_min (h32.trans (hexp32.symm ▸ h5))
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sc_nonneg x)))

lemma expNegLo_le_exp_neg {x : ℕ} {u : ℝ} (hux : u ≤ sc x) :
    sc (expNegLo x) ≤ Real.exp (-u) := by
  refine le_trans ?_ (Real.exp_le_exp.mpr (neg_le_neg hux))
  simp only [expNegLo]
  set y := (x + 31) / 32; set y2 := mulLo y y; set y3 := mulHi (mulHi y y) y
  set pos := fpScale + y2 / 2; set neg := y + (y3 + 5) / 6
  have hy_ge : sc x / 32 ≤ sc y := by
    have h := sc_div_le_nat_ceil x 32 (by norm_num)
    rw [show x + 32 - 1 = x + 31 by omega] at h; norm_num at h; exact h
  split_ifs with hpn
  · rw [sc_zero]; exact (Real.exp_pos _).le
  · have hpos_le : sc pos ≤ 1 + sc y ^ 2 / 2 := by
      have hy2 : sc y2 ≤ sc y ^ 2 := (mulLo_le y y).trans_eq (by ring)
      have hd := nat_div_sc_le y2 2 (by norm_num)
      rw [show pos = fpScale + y2 / 2 from rfl, sc_add, sc_fpScale]; linarith
    have hneg_ge : sc y + sc y ^ 3 / 6 ≤ sc neg := by
      have hy3 : sc y ^ 3 ≤ sc y3 :=
        (by nlinarith [le_mulHi y y, sc_nonneg y] : sc y ^ 3 ≤ sc (mulHi y y) * sc y).trans
          (le_mulHi (mulHi y y) y)
      have hd := sc_div_le_nat_ceil y3 6 (by norm_num)
      rw [show y3 + 6 - 1 = y3 + 5 by omega] at hd
      rw [show neg = y + (y3 + 5) / 6 from rfl, sc_add]; linarith
    have hr0 : sc (pos - neg) ≤ Real.exp (-sc y) := by
      rw [sc_sub (le_of_not_ge hpn)]
      exact (by linarith : sc pos - sc neg ≤ 1 - sc y + sc y ^ 2 / 2 - sc y ^ 3 / 6).trans
        (poly3_le_exp_neg (sc_nonneg y))
    have hsq : ∀ {m : ℕ} {a : ℝ}, sc m ≤ a → sc (mulLo m m) ≤ a ^ 2 := fun {_ _} hm ↦
      (mulLo_le _ _).trans (by simpa [sq] using pow_le_pow_left₀ (sc_nonneg _) hm 2)
    have h5 := hsq (hsq (hsq (hsq (hsq hr0))))
    have hexp32 : Real.exp (-sc y) ^ 32 = Real.exp (-(32 * sc y)) := by
      simp only [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    refine h5.trans ?_
    rw [show (((((Real.exp (-sc y) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) = Real.exp (-sc y) ^ 32 by ring,
      hexp32]
    exact Real.exp_le_exp.mpr (by linarith)

lemma exp_pos_le_expPosHi {x : ℕ} {u : ℝ} (hux : u ≤ sc x)
    (hy_le : (x + 15) / 16 ≤ fpScale) :
    Real.exp u ≤ sc (expPosHi x) := by
  refine (Real.exp_le_exp.mpr hux).trans ?_
  simp only [expPosHi]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd hy_le (not_le.mpr h)]
  set y := (x + 15) / 16
  have hy_ge : sc x / 16 ≤ sc y := by
    have h := sc_div_le_nat_ceil x 16 (by norm_num)
    rw [show x + 16 - 1 = x + 15 by omega] at h; norm_num at h; exact h
  have hy1 : sc y ≤ 1 := by rw [← sc_fpScale]; exact sc_mono hy_le
  set y2 := mulHi y y; set y3 := mulHi y2 y; set y4 := mulHi y3 y; set y5 := mulHi y4 y
  have h2 : sc y ^ 2 ≤ sc y2 := by simpa [sq] using le_mulHi y y
  have h3 : sc y ^ 3 ≤ sc y3 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one]
    exact (mul_le_mul_of_nonneg_right h2 (sc_nonneg y)).trans (le_mulHi y2 y)
  have h4 : sc y ^ 4 ≤ sc y4 := by
    rw [show (4 : ℕ) = 3 + 1 by rfl, pow_add, pow_one]
    exact (mul_le_mul_of_nonneg_right h3 (sc_nonneg y)).trans (le_mulHi y3 y)
  have h5 : sc y ^ 5 ≤ sc y5 := by
    rw [show (5 : ℕ) = 4 + 1 by rfl, pow_add, pow_one]
    exact (mul_le_mul_of_nonneg_right h4 (sc_nonneg y)).trans (le_mulHi y4 y)
  have hr0 : Real.exp (sc y) ≤
      sc (fpScale + y + (y2 + 1) / 2 + (y3 + 5) / 6 + (y4 + 23) / 24 + (y5 + 59) / 60) := by
    have hp := exp_le_poly5_of_le_one (sc_nonneg y) hy1
    have hd2 := sc_div_le_nat_ceil y2 2 (by norm_num)
    have hd3 := sc_div_le_nat_ceil y3 6 (by norm_num)
    have hd4 := sc_div_le_nat_ceil y4 24 (by norm_num)
    have hd5 := sc_div_le_nat_ceil y5 60 (by norm_num)
    rw [show y2 + 2 - 1 = y2 + 1 by omega] at hd2
    rw [show y3 + 6 - 1 = y3 + 5 by omega] at hd3
    rw [show y4 + 24 - 1 = y4 + 23 by omega] at hd4
    rw [show y5 + 60 - 1 = y5 + 59 by omega] at hd5
    simp only [sc_add, sc_fpScale]
    linarith
  have hsq : ∀ {m : ℕ} {a : ℝ}, 0 ≤ a → a ≤ sc m → a ^ 2 ≤ sc (mulHi m m) :=
    fun {_ _} ha hm ↦ (pow_le_pow_left₀ ha hm 2).trans (by simpa [sq] using le_mulHi _ _)
  have h16 := hsq (sq_nonneg _) (hsq (sq_nonneg _) (hsq (sq_nonneg _)
    (hsq (Real.exp_pos _).le hr0)))
  have hexp16 : Real.exp (16 * sc y) = ((((Real.exp (sc y) ^ 2) ^ 2) ^ 2) ^ 2) := by
    simp only [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hsc_le : sc x ≤ 16 * sc y := by linarith
  refine (Real.exp_le_exp.mpr hsc_le).trans ?_
  rw [hexp16]; exact h16

private lemma deriv_nonneg_of_step' {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hdf : ∀ t, HasDerivAt f (f' t) t) (hf' : ∀ t, 0 ≤ t → 0 ≤ f' t) :
    ∀ t, 0 ≤ t → 0 ≤ f t := fun t ht ↦ by
  have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (continuous_iff_continuousAt.mpr fun s ↦ (hdf s).continuousAt).continuousOn
    (fun s _ ↦ (hdf s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
      rw [interior_Ici] at hs; rw [(hdf s).deriv]; exact hf' s hs.le
  linarith [hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht]

private lemma trig_taylor_bounds {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x ∧
      x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x ∧
      Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have h1 := deriv_nonneg_of_step' (f := fun t ↦ t - Real.sin t) (by norm_num)
    (fun t ↦ (hasDerivAt_id t).sub (Real.hasDerivAt_sin t))
    (fun t _ ↦ sub_nonneg.mpr (Real.cos_le_one t))
  have h2 := deriv_nonneg_of_step' (f := fun t ↦ Real.cos t - (1 - t ^ 2 / 2)) (by norm_num)
    (fun t ↦ ((Real.hasDerivAt_cos t).sub ((hasDerivAt_const t 1).sub
      ((hasDerivAt_pow 2 t).div_const 2))).congr_deriv (by ring)) h1
  have h3 := deriv_nonneg_of_step' (f := fun t ↦ Real.sin t - (t - t ^ 3 / 6)) (by norm_num)
    (fun t ↦ ((Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).sub
      ((hasDerivAt_pow 3 t).div_const 6))).congr_deriv (by ring)) h2
  have h4 := deriv_nonneg_of_step' (f := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t)
    (by norm_num) (fun t ↦ ((((hasDerivAt_const t 1).sub ((hasDerivAt_pow 2 t).div_const 2)).add
      ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)).congr_deriv (by ring)) h3
  have h5 := deriv_nonneg_of_step' (f := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t)
    (by norm_num) (fun t ↦ ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
      ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t)).congr_deriv (by ring)) h4
  have h6 := deriv_nonneg_of_step'
    (f := fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)) (by norm_num)
    (fun t ↦ ((Real.hasDerivAt_cos t).sub ((((hasDerivAt_const t 1).sub
      ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 4 t).div_const 24)).sub
      ((hasDerivAt_pow 6 t).div_const 720))).congr_deriv (by ring)) h5
  have h7 := deriv_nonneg_of_step'
    (f := fun t ↦ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)) (by norm_num)
    (fun t ↦ ((Real.hasDerivAt_sin t).sub ((((hasDerivAt_id t).sub
      ((hasDerivAt_pow 3 t).div_const 6)).add ((hasDerivAt_pow 5 t).div_const 120)).sub
      ((hasDerivAt_pow 7 t).div_const 5040))).congr_deriv (by ring)) h6
  have h8 := deriv_nonneg_of_step'
    (f := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - Real.cos t)
    (by norm_num) (fun t ↦ (((((hasDerivAt_const t 1).sub ((hasDerivAt_pow 2 t).div_const 2)).add
      ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
      ((hasDerivAt_pow 8 t).div_const 40320)).sub (Real.hasDerivAt_cos t) |>.congr_deriv (by ring))
    h7
  exact ⟨by linarith [h6 x hx], by linarith [h7 x hx], by linarith [h8 x hx]⟩

lemma cos_le_cosTaylorHi (x : ℕ) : Real.cos (sc x) ≤ sc (cosTaylorHi x) := by
  simp only [cosTaylorHi]
  set x2l := mulLo x x; set x2h := mulHi x x; set x4h := mulHi x2h x2h
  set x6l := mulLo (mulLo x2l x2l) x2l; set x8h := mulHi x4h x4h
  set pos := fpScale + (x4h + 23) / 24 + (x8h + 40319) / 40320
  set neg := x2l / 2 + x6l / 720
  have hx0 := sc_nonneg x
  have hb := (trig_taylor_bounds hx0).2.2
  have hx2l : sc x2l ≤ sc x ^ 2 := (mulLo_le x x).trans_eq (by ring)
  have hx2h : sc x ^ 2 ≤ sc x2h := (by ring : sc x ^ 2 = sc x * sc x).le.trans (le_mulHi x x)
  have hx4h : sc x ^ 4 ≤ sc x4h :=
    (by nlinarith [sq_nonneg (sc x)] : sc x ^ 4 ≤ sc x2h * sc x2h).trans (le_mulHi x2h x2h)
  have hx6l : sc x6l ≤ sc x ^ 6 := by
    have h4 : sc (mulLo x2l x2l) ≤ sc x ^ 4 :=
      (mulLo_le x2l x2l).trans (by nlinarith [sc_nonneg x2l])
    exact (mulLo_le (mulLo x2l x2l) x2l).trans
      (by nlinarith [sc_nonneg x2l, sc_nonneg (mulLo x2l x2l)])
  have hx8h : sc x ^ 8 ≤ sc x8h :=
    (by nlinarith [pow_nonneg hx0 4] : sc x ^ 8 ≤ sc x4h * sc x4h).trans (le_mulHi x4h x4h)
  have hpos_ge : 1 + sc x ^ 4 / 24 + sc x ^ 8 / 40320 ≤ sc pos := by
    have h4 := sc_div_le_nat_ceil x4h 24 (by norm_num)
    have h8 := sc_div_le_nat_ceil x8h 40320 (by norm_num)
    rw [show x4h + 24 - 1 = x4h + 23 by omega] at h4
    rw [show x8h + 40320 - 1 = x8h + 40319 by omega] at h8
    simp only [pos, sc_add, sc_fpScale]; linarith
  have hneg_le : sc neg ≤ sc x ^ 2 / 2 + sc x ^ 6 / 720 := by
    have h2 := nat_div_sc_le x2l 2 (by norm_num)
    have h6 := nat_div_sc_le x6l 720 (by norm_num)
    simp only [neg, sc_add]; linarith
  have hsub : sc pos - sc neg ≤ sc (pos - neg) := by
    by_cases h : neg ≤ pos
    · rw [sc_sub h]
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), sc_zero]
      exact sub_nonpos.mpr (sc_mono (le_of_not_ge h))
  rw [sc_min, sc_fpScale]
  exact le_min (Real.cos_le_one _) (by linarith)

lemma sinTaylorLo_le_sin {x : ℕ} (hx_pi : sc x ≤ Real.pi) :
    sc (sinTaylorLo x) ≤ Real.sin (sc x) := by
  simp only [sinTaylorLo]
  set x2l := mulLo x x; set x2h := mulHi x x; set x3h := mulHi x2h x
  set x5l := mulLo (mulLo x2l x2l) x; set x7h := mulHi (mulHi x2h x2h) x3h
  set pos := x + x5l / 120; set neg := (x3h + 5) / 6 + (x7h + 5039) / 5040
  by_cases hpn : pos ≤ neg
  · rw [Nat.sub_eq_zero_of_le hpn, sc_zero]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (sc_nonneg x) hx_pi
  · push Not at hpn
    have hx0 := sc_nonneg x
    have hb := (trig_taylor_bounds hx0).2.1
    have hx2l : sc x2l ≤ sc x ^ 2 := (mulLo_le x x).trans_eq (by ring)
    have hx2h : sc x ^ 2 ≤ sc x2h := (by ring : sc x ^ 2 = sc x * sc x).le.trans (le_mulHi x x)
    have hx3h : sc x ^ 3 ≤ sc x3h :=
      (by nlinarith : sc x ^ 3 ≤ sc x2h * sc x).trans (le_mulHi x2h x)
    have hx5l : sc x5l ≤ sc x ^ 5 := by
      have h4 : sc (mulLo x2l x2l) ≤ sc x ^ 4 :=
        (mulLo_le x2l x2l).trans (by nlinarith [sc_nonneg x2l])
      exact (mulLo_le (mulLo x2l x2l) x).trans (by nlinarith [sc_nonneg (mulLo x2l x2l)])
    have hx7h : sc x ^ 7 ≤ sc x7h := by
      have h4 : sc x ^ 4 ≤ sc (mulHi x2h x2h) :=
        (by nlinarith : sc x ^ 4 ≤ sc x2h * sc x2h).trans (le_mulHi x2h x2h)
      have h7 : sc x ^ 7 ≤ sc (mulHi x2h x2h) * sc x3h := by
        rw [show (7 : ℕ) = 4 + 3 by rfl, pow_add]
        exact mul_le_mul h4 hx3h (by positivity) (sc_nonneg _)
      exact h7.trans (le_mulHi (mulHi x2h x2h) x3h)
    have hpos_le : sc pos ≤ sc x + sc x ^ 5 / 120 := by
      have h5 := nat_div_sc_le x5l 120 (by norm_num)
      simp only [pos, sc_add]; linarith
    have hneg_ge : sc x ^ 3 / 6 + sc x ^ 7 / 5040 ≤ sc neg := by
      have h3 := sc_div_le_nat_ceil x3h 6 (by norm_num)
      have h7 := sc_div_le_nat_ceil x7h 5040 (by norm_num)
      rw [show x3h + 6 - 1 = x3h + 5 by omega] at h3
      rw [show x7h + 5040 - 1 = x7h + 5039 by omega] at h7
      simp only [neg, sc_add]; linarith
    rw [sc_sub hpn.le]; linarith

lemma oneSubCosLoOn4TwoPi_le {vHi : ℕ} {v : ℝ}
    (hv4 : 4 ≤ v) (hvHi : v ≤ sc vHi) (hv2pi : sc vHi ≤ 2 * Real.pi) :
    sc (oneSubCosLoOn4TwoPi vHi) ≤ 1 - Real.cos v := by
  simp only [oneSubCosLoOn4TwoPi]
  split_ifs with h2p
  · rw [sc_zero]; linarith [Real.cos_le_one v]
  · push Not at h2p
    set y := twoPiLo - vHi
    have hy0 : 0 ≤ sc y := sc_nonneg y
    have hy_eq : sc y = sc twoPiLo - sc vHi := sc_sub h2p.le
    have hy_le : sc y ≤ 2 * Real.pi - v := by linarith [twoPiLo_lt_twoPi]
    have hy_pi : sc y ≤ Real.pi := by linarith [twoPiLo_lt_twoPi, Real.pi_lt_four]
    have h2pv_pi : 2 * Real.pi - v ≤ Real.pi := by linarith [Real.pi_lt_four]
    have hcos_mono : Real.cos v ≤ Real.cos (sc y) := by
      rw [← Real.cos_two_pi_sub v]
      exact Real.strictAntiOn_cos.antitoneOn ⟨hy0, hy_pi⟩
        ⟨by linarith [twoPi_lt_twoPiHi], h2pv_pi⟩ hy_le
    have hcos_hi := (trig_taylor_bounds hy0).2.2
    set y2l := mulLo y y; set y2h := mulHi y y; set y4h := mulHi y2h y2h
    set y6l := mulLo (mulLo y2l y2l) y2l; set y8h := mulHi y4h y4h
    set pos := y2l / 2 + y6l / 720; set neg := (y4h + 23) / 24 + (y8h + 40319) / 40320
    by_cases hpn : pos ≤ neg
    · rw [Nat.sub_eq_zero_of_le hpn, sc_zero]; linarith [Real.cos_le_one v]
    · push Not at hpn
      have hy2l : sc y2l ≤ sc y ^ 2 := (mulLo_le y y).trans_eq (by ring)
      have hy2h : sc y ^ 2 ≤ sc y2h := (by ring : sc y ^ 2 = sc y * sc y).le.trans (le_mulHi y y)
      have hy4h : sc y ^ 4 ≤ sc y4h :=
        (by nlinarith : sc y ^ 4 ≤ sc y2h * sc y2h).trans (le_mulHi y2h y2h)
      have hy6l : sc y6l ≤ sc y ^ 6 := by
        have h4 : sc (mulLo y2l y2l) ≤ sc y ^ 4 :=
          (mulLo_le y2l y2l).trans (by nlinarith [sc_nonneg y2l])
        exact (mulLo_le (mulLo y2l y2l) y2l).trans
          (by nlinarith [sc_nonneg y2l, sc_nonneg (mulLo y2l y2l)])
      have hy8h : sc y ^ 8 ≤ sc y8h :=
        (by nlinarith [pow_nonneg hy0 4] : sc y ^ 8 ≤ sc y4h * sc y4h).trans (le_mulHi y4h y4h)
      have hpos_le : sc pos ≤ sc y ^ 2 / 2 + sc y ^ 6 / 720 := by
        have h2 := nat_div_sc_le y2l 2 (by norm_num)
        have h6 := nat_div_sc_le y6l 720 (by norm_num)
        simp only [pos, sc_add]; linarith
      have hneg_ge : sc y ^ 4 / 24 + sc y ^ 8 / 40320 ≤ sc neg := by
        have h4 := sc_div_le_nat_ceil y4h 24 (by norm_num)
        have h8 := sc_div_le_nat_ceil y8h 40320 (by norm_num)
        rw [show y4h + 24 - 1 = y4h + 23 by omega] at h4
        rw [show y8h + 40320 - 1 = y8h + 40319 by omega] at h8
        simp only [neg, sc_add]; linarith
      rw [sc_sub hpn.le]; linarith

lemma abs_cos_le_absCosHiOn {sLo sHi : ℕ} {s : ℝ} (hsLo : sc sLo ≤ s) (hsHi : s ≤ sc sHi) :
    |Real.cos s| ≤ sc (absCosHiOn sLo sHi) := by
  simp only [absCosHiOn]
  split_ifs with h1 h2 h3 h4
  · have hs_le : s ≤ Real.pi / 2 := hsHi.trans ((sc_mono h1).trans halfPiLo_lt_halfPi.le)
    have hcos0 : 0 ≤ Real.cos s := Real.cos_nonneg_of_mem_Icc ⟨by linarith [sc_nonneg sLo], hs_le⟩
    rw [abs_of_nonneg hcos0]
    exact (Real.strictAntiOn_cos.antitoneOn ⟨sc_nonneg sLo, by linarith [Real.pi_pos]⟩
      ⟨by linarith [sc_nonneg sLo], by linarith [Real.pi_pos]⟩ hsLo).trans (cos_le_cosTaylorHi sLo)
  · have hs_ge : Real.pi / 2 ≤ s :=
      halfPi_lt_halfPiHi.le.trans ((sc_mono h2.1).trans hsLo)
    have hs_le : s ≤ Real.pi := hsHi.trans ((sc_mono h2.2).trans piLo_lt_pi.le)
    have hcos0 : Real.cos s ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hs_ge
      (hs_le.trans (by linarith [Real.pi_pos]))
    rw [abs_of_nonpos hcos0, ← Real.cos_pi_sub]
    have hy : sc (piLo - sHi) ≤ Real.pi - s := by rw [sc_sub h2.2]; linarith [piLo_lt_pi]
    exact (Real.strictAntiOn_cos.antitoneOn ⟨sc_nonneg _, by linarith [piLo_lt_pi]⟩
      ⟨by linarith, by linarith⟩ hy).trans (cos_le_cosTaylorHi (piLo - sHi))
  · have hs_le_pi : s ≤ Real.pi := hsHi.trans ((sc_mono h3.2.2).trans piLo_lt_pi.le)
    rw [sc_max]
    rcases le_total s (Real.pi / 2) with hsp | hsp
    · have hcos0 : 0 ≤ Real.cos s := Real.cos_nonneg_of_mem_Icc ⟨by linarith [sc_nonneg sLo], hsp⟩
      rw [abs_of_nonneg hcos0]
      exact ((Real.strictAntiOn_cos.antitoneOn ⟨sc_nonneg sLo, by linarith⟩
        ⟨by linarith [sc_nonneg sLo], by linarith [Real.pi_pos]⟩ hsLo).trans
        (cos_le_cosTaylorHi sLo)).trans (le_max_left _ _)
    · have hcos0 : Real.cos s ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hsp (hs_le_pi.trans (by linarith [Real.pi_pos]))
      rw [abs_of_nonpos hcos0, ← Real.cos_pi_sub]
      have hy : sc (piLo - sHi) ≤ Real.pi - s := by rw [sc_sub h3.2.2]; linarith [piLo_lt_pi]
      exact ((Real.strictAntiOn_cos.antitoneOn ⟨sc_nonneg _, by linarith [piLo_lt_pi]⟩
        ⟨by linarith, by linarith⟩ hy).trans (cos_le_cosTaylorHi (piLo - sHi))).trans
        (le_max_right _ _)
  · have hs_ge : Real.pi ≤ s := pi_lt_piHi.le.trans ((sc_mono h4.1).trans hsLo)
    have hs_le : s ≤ Real.pi + Real.pi / 2 := by
      have hsc : sc sHi ≤ sc piLo + sc halfPiLo := by rw [← sc_add]; exact sc_mono h4.2
      linarith [piLo_lt_pi, halfPiLo_lt_halfPi]
    have hcos0 : Real.cos s ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le
      (by linarith [Real.pi_pos]) hs_le
    rw [abs_of_nonpos hcos0, ← Real.cos_sub_pi]
    have hy : sc (sLo - piHi) ≤ s - Real.pi := by rw [sc_sub h4.1]; linarith [pi_lt_piHi]
    exact (Real.strictAntiOn_cos.antitoneOn ⟨sc_nonneg _, by linarith⟩
      ⟨by linarith, by linarith [Real.pi_pos]⟩ hy).trans (cos_le_cosTaylorHi (sLo - piHi))
  · rw [sc_fpScale]; exact Real.abs_cos_le_one s

private lemma prawitzSinWeight_eq {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    PrawitzSmoothing.prawitzSinWeight u =
      (1 - u) * (Real.cos (Real.pi * u) / Real.sin (Real.pi * u)) + 1 / Real.pi := by
  have h1 := PrawitzSmoothing.prawitzKernel_eq_cos_add_sin hu (Real.pi / 2) (1 / u)
  have h2 := prawitzKernel_of_mem_Ioo hu (Real.pi / 2) (1 / u)
  have hu_mul : 1 / u * u * (Real.pi / 2) = Real.pi / 2 := by field_simp [hu.1.ne']
  rw [hu_mul, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, zero_add, mul_one] at h1
  rw [hu_mul, Real.sin_add_pi_div_two, Real.sin_pi_div_two, mul_div_assoc] at h2
  exact h1.symm.trans h2

private lemma prawitzComplexWeight_norm_sq {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ‖PrawitzSmoothing.prawitzComplexWeight u‖ ^ 2 =
      (1 - u) ^ 2 + PrawitzSmoothing.prawitzSinWeight u ^ 2 := by
  have hre : (PrawitzSmoothing.prawitzComplexWeight u).re = 1 - u := by
    have h := (PrawitzSmoothing.prawitzKernel_eq_re_complexWeight hu 0 0).symm.trans
      (PrawitzSmoothing.prawitzKernel_eq_cos_add_sin hu 0 0)
    simpa using h
  have him : (PrawitzSmoothing.prawitzComplexWeight u).im =
      PrawitzSmoothing.prawitzSinWeight u := by
    have h := (PrawitzSmoothing.prawitzKernel_eq_re_complexWeight hu (Real.pi / 2)
      (1 / u)).symm.trans
      (PrawitzSmoothing.prawitzKernel_eq_cos_add_sin hu (Real.pi / 2) (1 / u))
    have hu_mul : 1 / u * u * (Real.pi / 2) = Real.pi / 2 := by field_simp [hu.1.ne']
    rw [hu_mul, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, zero_add, mul_one] at h
    simpa [Complex.mul_re, Complex.exp_re, Complex.exp_im] using h
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him, sq, sq]

lemma norm_prawitzComplexWeight_le_kHiPoint {u : ℕ} (hu0 : 0 < u) (hu1 : u < fpScale) :
    ‖PrawitzSmoothing.prawitzComplexWeight (sc u)‖ ≤ sc (kHiPoint u) := by
  have huR : sc u ∈ Set.Ioo (0 : ℝ) 1 := ⟨sc_pos hu0, by rw [← sc_fpScale]; exact sc_lt hu1⟩
  have hb : ‖PrawitzSmoothing.prawitzComplexWeight (sc u)‖ ≤ sc (divHi 326400 u) := by
    have hmul := mul_norm_prawitzComplexWeight_le_const huR
    have hsc3264 : sc 326400 = (3264 / 10000 : ℝ) := by norm_num [sc, fpScale]
    have hdiv : ‖PrawitzSmoothing.prawitzComplexWeight (sc u)‖ ≤ sc 326400 / sc u := by
      rw [hsc3264]; exact (le_div_iff₀' huR.1).mpr hmul
    exact hdiv.trans (le_divHi 326400 hu0)
  simp only [kHiPoint]
  split_ifs with hu50 hsl
  · have hu_le_half : sc u ≤ 1 / 2 := by
      rw [sc, div_le_iff₀ fpScale_pos]; norm_num [fpScale]; exact_mod_cast hu50
    set xLo := mulLo piLo u
    have hxLo_le : sc xLo ≤ Real.pi * sc u :=
      (mulLo_le piLo u).trans (mul_le_mul_of_nonneg_right piLo_lt_pi.le huR.1.le)
    have hpu_le : Real.pi * sc u ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hxLo_pi : sc xLo ≤ Real.pi := hxLo_le.trans (by linarith [Real.pi_pos])
    have hsl_le : sc (sinTaylorLo xLo) ≤ Real.sin (Real.pi * sc u) :=
      (sinTaylorLo_le_sin hxLo_pi).trans (Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos, sc_nonneg xLo], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos, mul_nonneg Real.pi_pos.le huR.1.le], hpu_le⟩ hxLo_le)
    have hsl_pos : 0 < sc (sinTaylorLo xLo) := sc_pos hsl
    have hcos_le : Real.cos (Real.pi * sc u) ≤ sc (cosTaylorHi xLo) :=
      (Real.strictAntiOn_cos.antitoneOn ⟨sc_nonneg xLo, hxLo_pi⟩
        ⟨mul_nonneg Real.pi_pos.le huR.1.le, by linarith [Real.pi_pos]⟩ hxLo_le).trans
        (cos_le_cosTaylorHi xLo)
    have hcos_nn : 0 ≤ Real.cos (Real.pi * sc u) :=
      Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [Real.pi_pos, mul_nonneg Real.pi_pos.le huR.1.le], hpu_le⟩
    have h1u : sc (fpScale - u) = 1 - sc u := by rw [sc_sub hu1.le, sc_fpScale]
    have hws_le : PrawitzSmoothing.prawitzSinWeight (sc u) ≤
        sc (divHi (mulHi (fpScale - u) (cosTaylorHi xLo)) (sinTaylorLo xLo) + invPiHi) := by
      rw [prawitzSinWeight_eq huR, sc_add]
      have hnum : (1 - sc u) * Real.cos (Real.pi * sc u) ≤
          sc (mulHi (fpScale - u) (cosTaylorHi xLo)) :=
        (mul_le_mul (le_of_eq h1u.symm) hcos_le hcos_nn (sc_nonneg _)).trans (le_mulHi _ _)
      have hdiv : (1 - sc u) * (Real.cos (Real.pi * sc u) / Real.sin (Real.pi * sc u)) ≤
          sc (divHi (mulHi (fpScale - u) (cosTaylorHi xLo)) (sinTaylorLo xLo)) := by
        rw [← mul_div_assoc]
        exact (div_le_div₀ (sc_nonneg _) hnum hsl_pos hsl_le).trans (le_divHi _ hsl)
      linarith [inv_pi_lt_invPiHi]
    have hws_pos := PrawitzSmoothing.prawitzSinWeight_pos huR
    set wsHi := divHi (mulHi (fpScale - u) (cosTaylorHi xLo)) (sinTaylorLo xLo) + invPiHi
    have hnorm_sq : ‖PrawitzSmoothing.prawitzComplexWeight (sc u)‖ ^ 2 ≤
        sc (mulHi (fpScale - u) (fpScale - u) + mulHi wsHi wsHi) := by
      rw [prawitzComplexWeight_norm_sq huR, sc_add]
      have hsq1 : (1 - sc u) ^ 2 ≤ sc (mulHi (fpScale - u) (fpScale - u)) := by
        rw [← h1u, sq]; exact le_mulHi _ _
      have hsq2 : PrawitzSmoothing.prawitzSinWeight (sc u) ^ 2 ≤ sc (mulHi wsHi wsHi) :=
        (pow_le_pow_left₀ hws_pos.le hws_le 2).trans (by simpa [sq] using le_mulHi wsHi wsHi)
      linarith
    have hnorm_le : ‖PrawitzSmoothing.prawitzComplexWeight (sc u)‖ ≤
        sc (fastSqrtHi (mulHi (fpScale - u) (fpScale - u) + mulHi wsHi wsHi)) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact sqrt_le_fastSqrtHi hnorm_sq
    rw [sc_min]; exact le_min hb hnorm_le
  · exact hb
  · push Not at hu50
    have hu_ge_half : 1 / 2 ≤ sc u := by
      rw [sc, le_div_iff₀ fpScale_pos]; norm_num [fpScale]; exact_mod_cast hu50.le
    have hsin_le := prawitzSinWeight_le_half_pi_mul_sq ⟨hu_ge_half, huR.2⟩
    have hsin_nn := (PrawitzSmoothing.prawitzSinWeight_pos huR).le
    set om := fpScale - u; set q := mulHi halfPiHi om
    have hom : sc om = 1 - sc u := by rw [sc_sub hu1.le, sc_fpScale]
    have hq : (Real.pi / 2) * (1 - sc u) ≤ sc q :=
      (mul_le_mul halfPi_lt_halfPiHi.le hom.symm.le (by linarith [huR.2])
        (sc_nonneg halfPiHi)).trans (le_mulHi _ _)
    have hsq : ‖PrawitzSmoothing.prawitzComplexWeight (sc u)‖ ^ 2 ≤
        (1 - sc u) ^ 2 * sc (fpScale + mulHi q q) := by
      rw [prawitzComplexWeight_norm_sq huR, sc_add, sc_fpScale]
      have h1 : PrawitzSmoothing.prawitzSinWeight (sc u) ^ 2 ≤
          ((Real.pi / 2) * (1 - sc u) ^ 2) ^ 2 := pow_le_pow_left₀ hsin_nn hsin_le 2
      have h2 : ((Real.pi / 2) * (1 - sc u)) ^ 2 ≤ sc (mulHi q q) :=
        (pow_le_pow_left₀ (mul_nonneg (by linarith [Real.pi_pos]) (by linarith [huR.2])) hq 2).trans
          (by simpa [sq] using le_mulHi q q)
      nlinarith [sq_nonneg (1 - sc u)]
    have hrt : ‖PrawitzSmoothing.prawitzComplexWeight (sc u)‖ ≤
        (1 - sc u) * sc (fastSqrtHi (fpScale + mulHi q q)) := by
      have hl : ‖PrawitzSmoothing.prawitzComplexWeight (sc u)‖ =
          Real.sqrt (‖PrawitzSmoothing.prawitzComplexWeight (sc u)‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
      rw [hl]
      refine (Real.sqrt_le_sqrt hsq).trans ?_
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith [huR.2] : 0 ≤ 1 - sc u)]
      exact mul_le_mul_of_nonneg_left (sqrt_le_fastSqrtHi le_rfl) (by linarith [huR.2])
    rw [sc_min]
    exact le_min hb (hrt.trans (by rw [← hom]; exact le_mulHi _ _))

lemma integrableOn_norm_prawitzComplexWeight {a b : ℝ} (ha : 0 < a) (hb : b ≤ 1) :
    IntegrableOn (fun u : ℝ ↦ ‖PrawitzSmoothing.prawitzComplexWeight u‖) (Set.Ioo a b) := by
  by_cases ha1 : a ≤ 1
  · have hdir := integrableOn_norm_prawitzComplexWeight_mul_norm_charFun
      (ν := Measure.dirac (0 : ℝ)) 0 ⟨ha, ha1⟩
    have h1 : IntegrableOn (fun u : ℝ ↦ ‖PrawitzSmoothing.prawitzComplexWeight u‖)
        (Set.Ioo a 1) := by
      refine hdir.congr_fun (fun u _ ↦ ?_) measurableSet_Ioo
      simp
    exact h1.mono_set (Set.Ioo_subset_Ioo_right hb)
  · rw [Set.Ioo_eq_empty (by linarith)]; exact integrableOn_empty

lemma setIntegral_norm_prawitzComplexWeight_le_intKHi {ua ub : ℕ}
    (hua : 0 < ua) (hab : ua ≤ ub) (hub : ub < fpScale) :
    ∫ u in Set.Ioo (sc ua) (sc ub), ‖PrawitzSmoothing.prawitzComplexWeight u‖ ≤
      sc (intKHi ua ub) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [sc_nonneg]
  have huaR : sc ua ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨sc_pos hua, by rw [← sc_fpScale]; exact sc_lt (hlt.trans hub)⟩
  have hubR : sc ub ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨huaR.1.trans (sc_lt hlt), by rw [← sc_fpScale]; exact sc_lt hub⟩
  have hlen : sc ub - sc ua = sc (ub - ua) := (sc_sub hab).symm
  have hint_const : IntegrableOn (fun _ : ℝ ↦ sc (kHiPoint ua)) (Set.Ioo (sc ua) (sc ub)) :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hint_lhs : IntegrableOn (fun u : ℝ ↦ ‖PrawitzSmoothing.prawitzComplexWeight u‖)
      (Set.Ioo (sc ua) (sc ub)) :=
    integrableOn_norm_prawitzComplexWeight huaR.1 hubR.2.le
  have hb : ∫ u in Set.Ioo (sc ua) (sc ub), ‖PrawitzSmoothing.prawitzComplexWeight u‖ ≤
      sc (mulHi (kHiPoint ua) (ub - ua)) := by
    refine (setIntegral_mono_on hint_lhs hint_const measurableSet_Ioo fun u hu ↦
      (antitoneOn_norm_prawitzComplexWeight huaR ⟨huaR.1.trans hu.1, hu.2.trans hubR.2⟩
        hu.1.le).trans (norm_prawitzComplexWeight_le_kHiPoint hua (hlt.trans hub))).trans ?_
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (sc_mono hab), mul_comm, hlen]
    exact le_mulHi _ _
  simp only [intKHi]
  split_ifs with hua50
  · set omA := fpScale - ua; set omB := fpScale - ub
    set q := mulHi halfPiHi omA; set fac := fastSqrtHi (fpScale + mulHi q q)
    have homA : sc omA = 1 - sc ua := by rw [sc_sub (hlt.trans hub).le, sc_fpScale]
    have homB : sc omB = 1 - sc ub := by rw [sc_sub hub.le, sc_fpScale]
    have hhalf : 1 / 2 ≤ sc ua := by
      rw [sc, le_div_iff₀ fpScale_pos]; norm_num [fpScale]; exact_mod_cast hua50
    have hq_le : (Real.pi / 2) * (1 - sc ua) ≤ sc q :=
      (mul_le_mul halfPi_lt_halfPiHi.le homA.symm.le (by linarith [huaR.2])
        (sc_nonneg halfPiHi)).trans (le_mulHi _ _)
    have hfac_sq : 1 + ((Real.pi / 2) * (1 - sc ua)) ^ 2 ≤ sc (fpScale + mulHi q q) := by
      have h1 := (pow_le_pow_left₀ (mul_nonneg (by linarith [Real.pi_pos])
        (by linarith [huaR.2])) hq_le 2).trans (by simpa [sq] using le_mulHi q q)
      rw [sc_add, sc_fpScale]; linarith
    have hfac_pos : 0 ≤ sc fac := sc_nonneg fac
    have hpt : ∀ u ∈ Set.Ioo (sc ua) (sc ub),
        ‖PrawitzSmoothing.prawitzComplexWeight u‖ ≤ sc fac * (1 - u) := fun u hu ↦ by
      have hu_ge : 1 / 2 ≤ u := hhalf.trans hu.1.le
      have hu_lt : u < 1 := hu.2.trans hubR.2
      have hsin := prawitzSinWeight_le_half_pi_mul_sq ⟨hu_ge, hu_lt⟩
      have hsin_nn := (PrawitzSmoothing.prawitzSinWeight_pos ⟨huaR.1.trans hu.1, hu_lt⟩).le
      have h1u : 1 - u ≤ 1 - sc ua := by linarith [hu.1]
      have hsq : ‖PrawitzSmoothing.prawitzComplexWeight u‖ ^ 2 ≤ (sc fac * (1 - u)) ^ 2 := by
        rw [prawitzComplexWeight_norm_sq ⟨huaR.1.trans hu.1, hu_lt⟩]
        have h1 : PrawitzSmoothing.prawitzSinWeight u ^ 2 ≤
            ((Real.pi / 2) * (1 - sc ua)) ^ 2 * (1 - u) ^ 2 := by
          have : PrawitzSmoothing.prawitzSinWeight u ≤ ((Real.pi / 2) * (1 - sc ua)) * (1 - u) :=
            hsin.trans (by
              rw [show (Real.pi / 2) * (1 - u) ^ 2 = ((Real.pi / 2) * (1 - u)) * (1 - u) by ring]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h1u (by linarith [Real.pi_pos])) (by linarith))
          exact (pow_le_pow_left₀ hsin_nn this 2).trans_eq (by ring)
        have h2 : 1 + ((Real.pi / 2) * (1 - sc ua)) ^ 2 ≤ sc fac ^ 2 :=
          hfac_sq.trans (le_fastSqrtHi _)
        nlinarith [sq_nonneg (1 - u)]
      exact le_of_sq_le_sq hsq (mul_nonneg hfac_pos (by linarith))
    have hint_lin : IntegrableOn (fun u : ℝ ↦ sc fac * (1 - u)) (Set.Ioo (sc ua) (sc ub)) :=
      (by fun_prop : Continuous fun u : ℝ ↦ sc fac * (1 - u)).continuousOn.integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self
    have heval : ∫ u in Set.Ioo (sc ua) (sc ub), sc fac * (1 - u) =
        sc fac * (((1 - sc ua) + (1 - sc ub)) / 2 * (sc ub - sc ua)) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (sc_mono hab)]
      have hd : ∀ u ∈ Set.uIcc (sc ua) (sc ub),
          HasDerivAt (fun t : ℝ ↦ -sc fac * (1 - t) ^ 2 / 2) (sc fac * (1 - u)) u := fun u _ ↦
        ((((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).pow 2).const_mul
          (-sc fac)).div_const 2 |>.congr_deriv (by dsimp; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun u : ℝ ↦ sc fac * (1 - u)).intervalIntegrable _ _)]
      ring
    have havg : ((1 - sc ua) + (1 - sc ub)) / 2 ≤ sc ((omA + omB + 1) / 2) := by
      have hd := sc_div_le_nat_ceil (omA + omB) 2 (by norm_num)
      rw [show omA + omB + 2 - 1 = omA + omB + 1 by omega] at hd
      rw [← homA, ← homB, ← sc_add]; norm_num at hd ⊢; exact hd
    have hmul := (setIntegral_mono_on hint_lhs hint_lin measurableSet_Ioo hpt).trans_eq heval
    rw [sc_min]
    refine le_min hb (hmul.trans ?_)
    rw [hlen]
    exact (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right havg (sc_nonneg (ub - ua))).trans (le_mulHi _ _)) hfac_pos).trans
      (le_mulHi _ _)
  · exact hb

lemma mul_norm_prawitzComplexWeight_le_uKHiOn {ua ub : ℕ} {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) (hua : sc ua ≤ u) (hub : u ≤ sc ub) :
    u * ‖PrawitzSmoothing.prawitzComplexWeight u‖ ≤ sc (uKHiOn ua ub) := by
  have huR : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu0, hu1⟩
  have hb1 : u * ‖PrawitzSmoothing.prawitzComplexWeight u‖ ≤
      sc (invPiHi + mulHi 530000 (mulHi ub ub)) := by
    have h1 := mul_norm_prawitzComplexWeight_le_inv_pi_add_sq huR
    have h2 : u ^ 2 ≤ sc (mulHi ub ub) := (pow_le_pow_left₀ hu0.le hub 2).trans
      (by simpa [sq] using le_mulHi ub ub)
    have h3 : (53 / 100 : ℝ) * u ^ 2 ≤ sc (mulHi 530000 (mulHi ub ub)) := by
      have : (53 / 100 : ℝ) = sc 530000 := by norm_num [sc, fpScale]
      rw [this]; exact (mul_le_mul_of_nonneg_left h2 (sc_nonneg _)).trans (le_mulHi _ _)
    rw [sc_add]; linarith [inv_pi_lt_invPiHi]
  have hb2 : u * ‖PrawitzSmoothing.prawitzComplexWeight u‖ ≤ sc 326400 := by
    have h := mul_norm_prawitzComplexWeight_le_const huR
    norm_num [sc, fpScale] at h ⊢; exact h
  have hb : u * ‖PrawitzSmoothing.prawitzComplexWeight u‖ ≤
      sc (min (invPiHi + mulHi 530000 (mulHi ub ub)) 326400) := by
    rw [sc_min]; exact le_min hb1 hb2
  simp only [uKHiOn]
  split_ifs with hua0
  · have huaR : sc ua ∈ Set.Ioo (0 : ℝ) 1 := ⟨sc_pos hua0, hua.trans_lt hu1⟩
    have hua1 : ua < fpScale := by
      have : sc ua < 1 := huaR.2
      rw [sc, div_lt_one fpScale_pos] at this; exact_mod_cast this
    have hk := (antitoneOn_norm_prawitzComplexWeight huaR huR hua).trans
      (norm_prawitzComplexWeight_le_kHiPoint hua0 hua1)
    rw [sc_min]
    exact le_min hb ((mul_le_mul hub hk (norm_nonneg _) (sc_nonneg ub)).trans (le_mulHi _ _))
  · exact hb

lemma norm_prawitzComplexWeight_sub_I_div_le_kDiffHi {uLo uHi : ℕ} {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) (huLo : sc uLo ≤ u) (huHi : u ≤ sc uHi) :
    ‖PrawitzSmoothing.prawitzComplexWeight u - Complex.I / ((Real.pi * u : ℝ) : ℂ)‖ ≤
      sc (kDiffHi uLo uHi) := by
  have huR : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu0, hu1⟩
  have hlin : ‖PrawitzSmoothing.prawitzComplexWeight u - Complex.I / ((Real.pi * u : ℝ) : ℂ)‖ ≤
      sc (fpScale - mulLo 680000 uLo) := by
    have h1 := norm_prawitzComplexWeight_sub_I_div_le_lin huR
    have h2 : sc (mulLo 680000 uLo) ≤ (68 / 100 : ℝ) * u :=
      (mulLo_le 680000 uLo).trans (by
        have : sc 680000 = 68 / 100 := by norm_num [sc, fpScale]
        rw [this]; exact mul_le_mul_of_nonneg_left huLo (by norm_num))
    by_cases hle : mulLo 680000 uLo ≤ fpScale
    · rw [sc_sub hle, sc_fpScale]; linarith
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hle), sc_zero]
      have : 1 ≤ sc (mulLo 680000 uLo) := by rw [← sc_fpScale]; exact sc_mono (le_of_not_ge hle)
      linarith [norm_nonneg (PrawitzSmoothing.prawitzComplexWeight u -
        Complex.I / ((Real.pi * u : ℝ) : ℂ))]
  have hone : ‖PrawitzSmoothing.prawitzComplexWeight u - Complex.I / ((Real.pi * u : ℝ) : ℂ)‖ ≤
      sc fpScale := by
    rw [sc_fpScale]; exact norm_prawitzComplexWeight_sub_I_div_le_one huR
  simp only [kDiffHi]
  split_ifs with h90
  · have huHi_le : sc uHi ≤ 9 / 10 := by
      rw [sc, div_le_iff₀ fpScale_pos]; norm_num [fpScale]; exact_mod_cast h90
    have hquad := norm_prawitzComplexWeight_sub_I_div_le_quad huR
    have hanti : 1 - u + (55 / 100 : ℝ) * u ^ 2 ≤ 1 - sc uLo + (55 / 100 : ℝ) * sc uLo ^ 2 := by
      have hid : (1 - sc uLo + (55 / 100 : ℝ) * sc uLo ^ 2) - (1 - u + (55 / 100 : ℝ) * u ^ 2) =
          (u - sc uLo) * (1 - (55 / 100 : ℝ) * (u + sc uLo)) := by ring
      have hpos : 0 ≤ 1 - (55 / 100 : ℝ) * (u + sc uLo) := by linarith
      nlinarith [hid, mul_nonneg (sub_nonneg.mpr huLo) hpos]
    have huLo_le : uLo ≤ fpScale := by
      have : sc uLo < 1 := huLo.trans_lt hu1
      rw [sc, div_lt_one fpScale_pos] at this; exact_mod_cast this.le
    have hsc_q : 1 - sc uLo + (55 / 100 : ℝ) * sc uLo ^ 2 ≤
        sc (fpScale - uLo + mulHi 550000 (mulHi uLo uLo)) := by
      have h2 : sc uLo ^ 2 ≤ sc (mulHi uLo uLo) := by simpa [sq] using le_mulHi uLo uLo
      have h3 : (55 / 100 : ℝ) * sc uLo ^ 2 ≤ sc (mulHi 550000 (mulHi uLo uLo)) := by
        have : sc 550000 = 55 / 100 := by norm_num [sc, fpScale]
        rw [← this]; exact (mul_le_mul_of_nonneg_left h2 (sc_nonneg _)).trans (le_mulHi _ _)
      rw [sc_add, sc_sub huLo_le, sc_fpScale]; linarith
    rw [sc_min, sc_min]; exact le_min (le_min hlin (hquad.trans (hanti.trans hsc_q))) hone
  · rw [sc_min]; exact le_min hlin hone

private lemma divHi_mulHi_sub_le {e0 t1 t2 den : ℕ} {a x y c r : ℝ}
    (hden : 0 < den) (ht : t2 ≤ t1) (hxy : 0 ≤ x - y)
    (he0 : a ≤ sc e0) (hx : x ≤ sc t1) (hy : sc t2 ≤ y) (hd : sc den ≤ c)
    (hdiv : r ≤ a * (x - y) / c) :
    r ≤ sc (divHi (mulHi e0 (t1 - t2)) den) := by
  have hsub : x - y ≤ sc (t1 - t2) := by rw [sc_sub ht]; linarith
  have hnum : a * (x - y) ≤ sc (mulHi e0 (t1 - t2)) :=
    (mul_le_mul he0 hsub hxy (sc_nonneg _)).trans (le_mulHi _ _)
  exact hdiv.trans ((div_le_div₀ (sc_nonneg _) hnum (sc_pos hden) hd).trans (le_divHi _ hden))

lemma setIntegral_exp_neg_half_sq_le_intExpNegHalfSqHi {a b : ℕ} (hab : a ≤ b) :
    ∫ t in Set.Ioo (sc a) (sc b), Real.exp (-(t ^ 2 / 2)) ≤ sc (intExpNegHalfSqHi a b) := by
  have habR : sc a ≤ sc b := sc_mono hab
  have hlen : sc b - sc a = sc (b - a) := (sc_sub hab).symm
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-(t ^ 2 / 2))) (Set.Ioo (sc a) (sc b)) :=
    (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(t ^ 2 / 2))
      ).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hrect : ∫ t in Set.Ioo (sc a) (sc b), Real.exp (-(t ^ 2 / 2)) ≤
      sc (mulHi (expNegHi (mulLo a a / 2)) (b - a)) := by
    have hconst : IntegrableOn (fun _ : ℝ ↦ sc (expNegHi (mulLo a a / 2)))
        (Set.Ioo (sc a) (sc b)) := integrableOn_const (hs := measure_Ioo_lt_top.ne)
    refine (setIntegral_mono_on hint hconst measurableSet_Ioo fun t ht ↦ ?_).trans ?_
    · have ha2 : sc (mulLo a a / 2) ≤ t ^ 2 / 2 := by
        have h1 := nat_div_sc_le (mulLo a a) 2 (by norm_num)
        have h2 : sc (mulLo a a) ≤ sc a ^ 2 := by simpa [sq] using mulLo_le a a
        have h3 : sc a ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (sc_nonneg a) ht.1.le 2
        linarith
      exact exp_neg_le_expNegHi ha2
    · rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le habR, mul_comm, hlen]
      exact le_mulHi _ _
  simp only [intExpNegHalfSqHi]
  split_ifs with hcond
  · exact hrect
  · push Not at hcond
    rcases hcond with ⟨hc0, hd1⟩
    set c := (a + b) / 2
    have hc_pos : 0 < sc c := sc_pos (Nat.pos_of_ne_zero hc0)
    have hca : a ≤ c := by omega
    have hbc : c ≤ b := by omega
    have htan := setIntegral_exp_neg_half_sq_Ioo_le_tangent habR hc_pos
    have he0 : Real.exp (-(sc c ^ 2 / 2)) ≤ sc (expNegHi (mulLo c c / 2)) := by
      refine exp_neg_le_expNegHi ((nat_div_sc_le (mulLo c c) 2 (by norm_num)).trans ?_)
      have := mulLo_le c c; linarith
    have hep : Real.exp (sc c * (sc c - sc a)) ≤ sc (expPosHi (mulHi c (c - a))) := by
      refine exp_pos_le_expPosHi ?_ hd1
      rw [← sc_sub hca]; exact le_mulHi _ _
    have hem : sc (expNegLo (mulHi c (b - c))) ≤ Real.exp (-(sc c * (sc b - sc c))) := by
      refine expNegLo_le_exp_neg ?_
      rw [← sc_sub hbc]; exact le_mulHi _ _
    have hem_le_hep : expNegLo (mulHi c (b - c)) ≤ expPosHi (mulHi c (c - a)) := by
      have h1 : sc (expNegLo (mulHi c (b - c))) ≤ 1 := hem.trans
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc_pos.le
          (sub_nonneg.mpr (sc_mono hbc)))))
      have h2 : 1 ≤ sc (expPosHi (mulHi c (c - a))) :=
        (Real.one_le_exp (mul_nonneg hc_pos.le (sub_nonneg.mpr (sc_mono hca)))).trans hep
      exact_mod_cast (div_le_div_iff_of_pos_right fpScale_pos).mp (h1.trans h2)
    have hxy : 0 ≤ Real.exp (sc c * (sc c - sc a)) - Real.exp (-(sc c * (sc b - sc c))) := by
      have h1 : Real.exp (-(sc c * (sc b - sc c))) ≤ 1 := Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg hc_pos.le (sub_nonneg.mpr (sc_mono hbc))))
      have h2 : 1 ≤ Real.exp (sc c * (sc c - sc a)) :=
        Real.one_le_exp (mul_nonneg hc_pos.le (sub_nonneg.mpr (sc_mono hca)))
      linarith
    rw [sc_min]
    exact le_min hrect (divHi_mulHi_sub_le (Nat.pos_of_ne_zero hc0) hem_le_hep
      hxy he0 hep hem le_rfl htan)

lemma setIntegral_sq_mul_exp_neg_le_intT2ExpNegASqHi {aLo a b : ℕ} {A : ℝ}
    (hA0 : 0 ≤ A) (hA : sc aLo ≤ A) (hab : a ≤ b) :
    ∫ t in Set.Ioo (sc a) (sc b), t ^ 2 * Real.exp (-(A * t ^ 2)) ≤
      sc (intT2ExpNegASqHi aLo a b) := by
  have habR : sc a ≤ sc b := sc_mono hab
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ 2 * Real.exp (-(A * t ^ 2)))
      (Set.Ioo (sc a) (sc b)) :=
    (by fun_prop : Continuous fun t : ℝ ↦ t ^ 2 * Real.exp (-(A * t ^ 2))
      ).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hrect : ∫ t in Set.Ioo (sc a) (sc b), t ^ 2 * Real.exp (-(A * t ^ 2)) ≤
      sc (mulHi (expNegHi (mulLo aLo (mulLo a a))) ((mulHi (mulHi b b) b - mulLo (mulLo a a) a +
        2) / 3)) := by
    have ha3 : sc (mulLo (mulLo a a) a) ≤ sc a ^ 3 :=
      (mulLo_le (mulLo a a) a).trans
        (by nlinarith [mulLo_le a a, sc_nonneg a, sc_nonneg (mulLo a a)])
    have hb3 : sc b ^ 3 ≤ sc (mulHi (mulHi b b) b) :=
      (by nlinarith [le_mulHi b b, sc_nonneg b] : sc b ^ 3 ≤ sc (mulHi b b) * sc b).trans
        (le_mulHi (mulHi b b) b)
    have hcub_le : mulLo (mulLo a a) a ≤ mulHi (mulHi b b) b :=
      Nat.le_of_not_lt fun hlt ↦ by
        have : sc (mulHi (mulHi b b) b) < sc (mulLo (mulLo a a) a) := by
          simp only [sc]; exact div_lt_div_of_pos_right (by exact_mod_cast hlt) fpScale_pos
        linarith [pow_le_pow_left₀ (sc_nonneg a) habR 3]
    have hint_t2 : ∫ t in Set.Ioo (sc a) (sc b), t ^ 2 = (sc b ^ 3 - sc a ^ 3) / 3 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le habR,
        integral_pow]; ring
    have hmono : ∫ t in Set.Ioo (sc a) (sc b), t ^ 2 * Real.exp (-(A * t ^ 2)) ≤
        ∫ t in Set.Ioo (sc a) (sc b), sc (expNegHi (mulLo aLo (mulLo a a))) * t ^ 2 := by
      refine setIntegral_mono_on hint ((by fun_prop : Continuous fun t : ℝ ↦
          sc (expNegHi (mulLo aLo (mulLo a a))) * t ^ 2).continuousOn.integrableOn_Icc.mono_set
          Set.Ioo_subset_Icc_self) measurableSet_Ioo fun t ht ↦ ?_
      rw [mul_comm (sc _) (t ^ 2)]
      refine mul_le_mul_of_nonneg_left (exp_neg_le_expNegHi ?_) (sq_nonneg t)
      exact (mulLo_le aLo (mulLo a a)).trans (mul_le_mul hA ((mulLo_le a a).trans
        (by rw [← sq]; exact pow_le_pow_left₀ (sc_nonneg a) ht.1.le 2)) (sc_nonneg _) hA0)
    rw [integral_const_mul, hint_t2] at hmono
    have hdiff : (sc b ^ 3 - sc a ^ 3) / 3 ≤
        sc ((mulHi (mulHi b b) b - mulLo (mulLo a a) a + 2) / 3) := by
      have h1 : (sc b ^ 3 - sc a ^ 3) / 3 ≤ sc (mulHi (mulHi b b) b - mulLo (mulLo a a) a) / 3 := by
        rw [sc_sub hcub_le]; linarith
      exact h1.trans (by
        rw [show mulHi (mulHi b b) b - mulLo (mulLo a a) a + 2 =
          (mulHi (mulHi b b) b - mulLo (mulLo a a) a) + 3 - 1 by omega]
        exact sc_div_le_nat_ceil _ 3 (by norm_num))
    exact hmono.trans ((mul_le_mul_of_nonneg_left hdiff (sc_nonneg _)).trans (le_mulHi _ _))
  simp only [intT2ExpNegASqHi]
  split_ifs with hcond hlam3
  · exact hrect
  · exact hrect
  · push Not at hcond
    rcases hcond with ⟨hlam_ne, hd1⟩
    set c := (a + b) / 2
    set lam := 2 * mulLo aLo c
    have hlam_pos : 0 < lam := Nat.pos_of_ne_zero hlam_ne
    have hlamR_pos : 0 < sc lam := sc_pos hlam_pos
    have haLo_pos : 0 < aLo := by
      by_contra h0; simp [lam, Nat.eq_zero_of_not_pos h0, mulLo] at hlam_ne
    have hA_pos : 0 < A := (sc_pos haLo_pos).trans_le hA
    have hca : a ≤ c := by omega
    have hbc : c ≤ b := by omega
    have hc_pos : 0 < sc c := by
      by_contra hc0
      have : c = 0 := by by_contra hne; exact hc0 (sc_pos (Nat.pos_of_ne_zero hne))
      simp [lam, this, mulLo] at hlam_ne
    have hlam_le : sc lam ≤ 2 * A * sc c := by
      have h1 : sc lam = 2 * sc (mulLo aLo c) := by
        rw [show lam = mulLo aLo c + mulLo aLo c by omega, sc_add]; ring
      rw [h1]
      exact (mul_le_mul_of_nonneg_left ((mulLo_le aLo c).trans
        (mul_le_mul_of_nonneg_right hA (sc_nonneg c))) zero_le_two).trans_eq (by ring)
    have htan := setIntegral_sq_mul_exp_neg_Ioo_le_tangent hA_pos habR hc_pos hlamR_pos hlam_le
    set laHi := mulHi lam a; set lbLo := mulLo lam b
    set paHi := mulHi laHi laHi + 2 * laHi + 2 * fpScale
    set pbLo := mulLo lbLo lbLo + 2 * lbLo + 2 * fpScale
    have hla : sc lam * sc a ≤ sc laHi := le_mulHi lam a
    have hlb : sc lbLo ≤ sc lam * sc b := mulLo_le lam b
    have hpa : (sc lam * sc a) ^ 2 + 2 * (sc lam * sc a) + 2 ≤ sc paHi := by
      have hsq : (sc lam * sc a) ^ 2 ≤ sc (mulHi laHi laHi) :=
        (pow_le_pow_left₀ (mul_nonneg hlamR_pos.le (sc_nonneg a)) hla 2).trans
          (by simpa [sq] using le_mulHi laHi laHi)
      have hsc : sc paHi = sc (mulHi laHi laHi) + 2 * sc laHi + 2 := by
        simp only [paHi, show 2 * laHi = laHi + laHi by omega,
          show 2 * fpScale = fpScale + fpScale by omega, sc_add, sc_fpScale]; ring
      linarith
    have hpb : sc pbLo ≤ (sc lam * sc b) ^ 2 + 2 * (sc lam * sc b) + 2 := by
      have hsq : sc (mulLo lbLo lbLo) ≤ (sc lam * sc b) ^ 2 :=
        (mulLo_le lbLo lbLo).trans (by simpa [sq] using pow_le_pow_left₀ (sc_nonneg lbLo) hlb 2)
      have hsc : sc pbLo = sc (mulLo lbLo lbLo) + 2 * sc lbLo + 2 := by
        simp only [pbLo, show 2 * lbLo = lbLo + lbLo by omega,
          show 2 * fpScale = fpScale + fpScale by omega, sc_add, sc_fpScale]; ring
      linarith
    have hep : Real.exp (sc lam * (sc c - sc a)) ≤ sc (expPosHi (mulHi lam (c - a))) := by
      refine exp_pos_le_expPosHi ?_ hd1
      rw [← sc_sub hca]; exact le_mulHi _ _
    have hem : sc (expNegLo (mulHi lam (b - c))) ≤ Real.exp (-(sc lam * (sc b - sc c))) := by
      refine expNegLo_le_exp_neg ?_
      rw [← sc_sub hbc]; exact le_mulHi _ _
    set t1 := mulHi paHi (expPosHi (mulHi lam (c - a)))
    set t2 := mulLo pbLo (expNegLo (mulHi lam (b - c)))
    have ht1 : ((sc lam * sc a) ^ 2 + 2 * (sc lam * sc a) + 2) * Real.exp (sc lam * (sc c - sc a)) ≤
        sc t1 := (mul_le_mul hpa hep (Real.exp_pos _).le (sc_nonneg _)).trans (le_mulHi _ _)
    have ht2 : sc t2 ≤
        ((sc lam * sc b) ^ 2 + 2 * (sc lam * sc b) + 2) * Real.exp (-(sc lam * (sc b - sc c))) :=
      (mulLo_le _ _).trans (mul_le_mul hpb hem (sc_nonneg _)
        (by nlinarith [mul_nonneg hlamR_pos.le (sc_nonneg b)]))
    rw [sc_min]
    by_cases ht12 : t1 ≤ t2
    · have hdiff0 : ((sc lam * sc a) ^ 2 + 2 * (sc lam * sc a) + 2) *
          Real.exp (sc lam * (sc c - sc a)) -
          ((sc lam * sc b) ^ 2 + 2 * (sc lam * sc b) + 2) *
          Real.exp (-(sc lam * (sc b - sc c))) ≤ 0 := by
        have := sc_mono ht12; linarith
      have htan0 : ∫ t in Set.Ioo (sc a) (sc b), t ^ 2 * Real.exp (-(A * t ^ 2)) ≤ 0 :=
        htan.trans (div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hdiff0) (pow_pos hlamR_pos 3).le)
      exact le_min hrect (htan0.trans (sc_nonneg _))
    · push Not at ht12
      have he0 : Real.exp (-(sc lam * sc c / 2)) ≤ sc (expNegHi (mulLo lam c / 2)) :=
        exp_neg_le_expNegHi ((nat_div_sc_le (mulLo lam c) 2 (by norm_num)).trans
          (by linarith [mulLo_le lam c]))
      have hlam3_le : sc (mulLo (mulLo lam lam) lam) ≤ sc lam ^ 3 :=
        (mulLo_le (mulLo lam lam) lam).trans
          (by nlinarith [mulLo_le lam lam, sc_nonneg lam, sc_nonneg (mulLo lam lam)])
      have hdiff_nn : 0 ≤ ((sc lam * sc a) ^ 2 + 2 * (sc lam * sc a) + 2) *
          Real.exp (sc lam * (sc c - sc a)) -
          ((sc lam * sc b) ^ 2 + 2 * (sc lam * sc b) + 2) *
          Real.exp (-(sc lam * (sc b - sc c))) := by
        have hint_nn : 0 ≤ ∫ t in Set.Ioo (sc a) (sc b), t ^ 2 * Real.exp (-(A * t ^ 2)) :=
          setIntegral_nonneg measurableSet_Ioo fun t _ ↦ by positivity
        have hpos_div : 0 ≤ Real.exp (-(sc lam * sc c / 2)) *
            (((sc lam * sc a) ^ 2 + 2 * (sc lam * sc a) + 2) *
              Real.exp (sc lam * (sc c - sc a)) -
              ((sc lam * sc b) ^ 2 + 2 * (sc lam * sc b) + 2) *
              Real.exp (-(sc lam * (sc b - sc c)))) / sc lam ^ 3 := hint_nn.trans htan
        have hpos_mul := (div_nonneg_iff.mp hpos_div).elim (fun k ↦ k.1)
          (fun k ↦ absurd k.2 (not_le.mpr (pow_pos hlamR_pos 3)))
        exact (mul_nonneg_iff.mp hpos_mul).elim (fun k ↦ k.2)
          (fun k ↦ absurd k.1 (Real.exp_pos _).not_ge)
      exact le_min hrect (divHi_mulHi_sub_le (Nat.pos_of_ne_zero hlam3) ht12.le
        hdiff_nn he0 ht1 ht2 hlam3_le htan)

lemma setIntegral_cube_mul_exp_neg_le_intT3ExpNegASqHi {aLo a b : ℕ} {A : ℝ}
    (hA0 : 0 ≤ A) (hA : sc aLo ≤ A) (hab : a ≤ b) :
    ∫ t in Set.Ioo (sc a) (sc b), t ^ 3 * Real.exp (-(A * t ^ 2)) ≤
      sc (intT3ExpNegASqHi aLo a b) := by
  have habR : sc a ≤ sc b := sc_mono hab
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ 3 * Real.exp (-(A * t ^ 2)))
      (Set.Ioo (sc a) (sc b)) :=
    (by fun_prop : Continuous fun t : ℝ ↦ t ^ 3 * Real.exp (-(A * t ^ 2))
      ).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hrect : ∫ t in Set.Ioo (sc a) (sc b), t ^ 3 * Real.exp (-(A * t ^ 2)) ≤
      sc (mulHi (expNegHi (mulLo aLo (mulLo a a))) ((mulHi (mulHi b b) (mulHi b b) -
        mulLo (mulLo a a) (mulLo a a) + 3) / 4)) := by
    have ha4 : sc (mulLo (mulLo a a) (mulLo a a)) ≤ sc a ^ 4 :=
      (mulLo_le (mulLo a a) (mulLo a a)).trans
        (by nlinarith [mulLo_le a a, sc_nonneg (mulLo a a)])
    have hb4 : sc b ^ 4 ≤ sc (mulHi (mulHi b b) (mulHi b b)) :=
      (by nlinarith [le_mulHi b b, sq_nonneg (sc b)] :
        sc b ^ 4 ≤ sc (mulHi b b) * sc (mulHi b b)).trans (le_mulHi (mulHi b b) (mulHi b b))
    have h4_le : mulLo (mulLo a a) (mulLo a a) ≤ mulHi (mulHi b b) (mulHi b b) :=
      Nat.le_of_not_lt fun hlt ↦ by
        have : sc (mulHi (mulHi b b) (mulHi b b)) < sc (mulLo (mulLo a a) (mulLo a a)) := by
          simp only [sc]; exact div_lt_div_of_pos_right (by exact_mod_cast hlt) fpScale_pos
        linarith [pow_le_pow_left₀ (sc_nonneg a) habR 4]
    have hint_t3 : ∫ t in Set.Ioo (sc a) (sc b), t ^ 3 = (sc b ^ 4 - sc a ^ 4) / 4 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le habR,
        integral_pow]; ring
    have hmono : ∫ t in Set.Ioo (sc a) (sc b), t ^ 3 * Real.exp (-(A * t ^ 2)) ≤
        ∫ t in Set.Ioo (sc a) (sc b), sc (expNegHi (mulLo aLo (mulLo a a))) * t ^ 3 := by
      refine setIntegral_mono_on hint ((by fun_prop : Continuous fun t : ℝ ↦
          sc (expNegHi (mulLo aLo (mulLo a a))) * t ^ 3).continuousOn.integrableOn_Icc.mono_set
          Set.Ioo_subset_Icc_self) measurableSet_Ioo fun t ht ↦ ?_
      rw [mul_comm (sc _) (t ^ 3)]
      refine mul_le_mul_of_nonneg_left (exp_neg_le_expNegHi ?_)
        (pow_nonneg ((sc_nonneg a).trans ht.1.le) 3)
      exact (mulLo_le aLo (mulLo a a)).trans (mul_le_mul hA ((mulLo_le a a).trans
        (by rw [← sq]; exact pow_le_pow_left₀ (sc_nonneg a) ht.1.le 2)) (sc_nonneg _) hA0)
    rw [integral_const_mul, hint_t3] at hmono
    have hdiff : (sc b ^ 4 - sc a ^ 4) / 4 ≤
        sc ((mulHi (mulHi b b) (mulHi b b) - mulLo (mulLo a a) (mulLo a a) + 3) / 4) := by
      have h1 : (sc b ^ 4 - sc a ^ 4) / 4 ≤
          sc (mulHi (mulHi b b) (mulHi b b) - mulLo (mulLo a a) (mulLo a a)) / 4 := by
        rw [sc_sub h4_le]; linarith
      exact h1.trans (by
        rw [show mulHi (mulHi b b) (mulHi b b) - mulLo (mulLo a a) (mulLo a a) + 3 =
          (mulHi (mulHi b b) (mulHi b b) - mulLo (mulLo a a) (mulLo a a)) + 4 - 1 by omega]
        exact sc_div_le_nat_ceil _ 4 (by norm_num))
    exact hmono.trans ((mul_le_mul_of_nonneg_left hdiff (sc_nonneg _)).trans (le_mulHi _ _))
  simp only [intT3ExpNegASqHi]
  split_ifs with ha0 hden
  · exact hrect
  · exact hrect
  · have haLo_pos : 0 < sc aLo := sc_pos (Nat.pos_of_ne_zero ha0)
    have hmonoA : ∫ t in Set.Ioo (sc a) (sc b), t ^ 3 * Real.exp (-(A * t ^ 2)) ≤
        ∫ t in Set.Ioo (sc a) (sc b), t ^ 3 * Real.exp (-(sc aLo * t ^ 2)) :=
      setIntegral_mono_on hint ((by fun_prop : Continuous fun t : ℝ ↦
        t ^ 3 * Real.exp (-(sc aLo * t ^ 2))).continuousOn.integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self) measurableSet_Ioo fun t ht ↦
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t]))
          (pow_nonneg ((sc_nonneg a).trans ht.1.le) 3)
    have hexact := setIntegral_cube_mul_exp_neg_Ioo_eq haLo_pos habR
    set aa2Lo := mulLo aLo (mulLo a a); set aa2Hi := mulHi aLo (mulHi a a)
    set ab2Lo := mulLo aLo (mulLo b b); set ab2Hi := mulHi aLo (mulHi b b)
    have haa2Lo : sc aa2Lo ≤ sc aLo * sc a ^ 2 :=
      (mulLo_le aLo _).trans (mul_le_mul_of_nonneg_left (by simpa [sq] using mulLo_le a a)
        haLo_pos.le)
    have haa2Hi : sc aLo * sc a ^ 2 ≤ sc aa2Hi :=
      (mul_le_mul_of_nonneg_left (by simpa [sq] using le_mulHi a a) haLo_pos.le).trans
        (le_mulHi aLo _)
    have hab2Lo : sc ab2Lo ≤ sc aLo * sc b ^ 2 :=
      (mulLo_le aLo _).trans (mul_le_mul_of_nonneg_left (by simpa [sq] using mulLo_le b b)
        haLo_pos.le)
    have hab2Hi : sc aLo * sc b ^ 2 ≤ sc ab2Hi :=
      (mul_le_mul_of_nonneg_left (by simpa [sq] using le_mulHi b b) haLo_pos.le).trans
        (le_mulHi aLo _)
    set t1 := mulHi (aa2Hi + fpScale) (expNegHi aa2Lo)
    set t2 := mulLo (ab2Lo + fpScale) (expNegLo ab2Hi)
    have ht1 : (sc aLo * sc a ^ 2 + 1) * Real.exp (-(sc aLo * sc a ^ 2)) ≤ sc t1 := by
      have hsc : sc (aa2Hi + fpScale) = sc aa2Hi + 1 := by rw [sc_add, sc_fpScale]
      exact (mul_le_mul (by linarith) (exp_neg_le_expNegHi haa2Lo)
        (Real.exp_pos _).le (sc_nonneg _)).trans (le_mulHi _ _)
    have ht2 : sc t2 ≤ (sc aLo * sc b ^ 2 + 1) * Real.exp (-(sc aLo * sc b ^ 2)) := by
      have hsc : sc (ab2Lo + fpScale) = sc ab2Lo + 1 := by rw [sc_add, sc_fpScale]
      exact (mulLo_le _ _).trans (mul_le_mul (by linarith) (expNegLo_le_exp_neg hab2Hi)
        (sc_nonneg _) (by positivity))
    rw [sc_min]
    by_cases ht12 : t1 ≤ t2
    · have hnum0 : (sc aLo * sc a ^ 2 + 1) * Real.exp (-(sc aLo * sc a ^ 2)) -
          (sc aLo * sc b ^ 2 + 1) * Real.exp (-(sc aLo * sc b ^ 2)) ≤ 0 := by
        have := sc_mono ht12; linarith
      have h0 : ∫ t in Set.Ioo (sc a) (sc b), t ^ 3 * Real.exp (-(sc aLo * t ^ 2)) ≤ 0 := by
        rw [hexact]; exact div_nonpos_of_nonpos_of_nonneg hnum0 (by positivity)
      exact le_min hrect ((hmonoA.trans h0).trans (sc_nonneg _))
    · push Not at ht12
      have hden_le : sc (2 * mulLo aLo aLo) ≤ 2 * sc aLo ^ 2 := by
        rw [show 2 * mulLo aLo aLo = mulLo aLo aLo + mulLo aLo aLo by omega, sc_add]
        linarith [mulLo_le aLo aLo]
      have hden_pos : 0 < sc (2 * mulLo aLo aLo) := sc_pos (Nat.pos_of_ne_zero hden)
      refine le_min hrect ((hmonoA.trans_eq hexact).trans ?_)
      have hnum : (sc aLo * sc a ^ 2 + 1) * Real.exp (-(sc aLo * sc a ^ 2)) -
          (sc aLo * sc b ^ 2 + 1) * Real.exp (-(sc aLo * sc b ^ 2)) ≤ sc (t1 - t2) := by
        rw [sc_sub ht12.le]; linarith
      exact (div_le_div₀ (sc_nonneg _) hnum hden_pos hden_le).trans
        (le_divHi _ (Nat.pos_of_ne_zero hden))

end PaperLib.Probability.CentralLimitTheorem.BerryEsseen
