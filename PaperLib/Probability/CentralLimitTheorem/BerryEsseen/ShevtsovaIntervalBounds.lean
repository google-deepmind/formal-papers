module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.ShevtsovaIntervalArithmetic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.CharFunThirdMoment
import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.PrawitzGaussianSmoothing
import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.SharpCharFun

/-!
# Certified Characteristic-Function Decay and High-Frequency Tail Bounds

This module defines computable fixed-point upper bounds on characteristic-function moduli
(`radModHi`), cosine-majorant and Rademacher power decay bounds (`phiPowHi`), and high-frequency
Prawitz integral tail and partition bounds (`evalI2Tail`, `evalI2Loop`), and proves their
soundness under standard Lean axioms (`norm_charFun_le_radModHi`,
`norm_charFun_pow_le_phiPowHi`, `evalI2_tail_sound`, and `evalI2Loop_sound`).

## Main definitions

* `CosMajorantTriple`, `SampleSizeMode`, `SampleSizeMode.minN`, `ThirdMomentBounds`
* `radModHi`, `tripleEndpointLo`, `phiApplyDiff`, `phiStepTriple`, `phiPowHi`
* `evalI2Tail`, `evalI2Loop`

## Main results

* `norm_charFun_le_radModHi`: fixed-point Rademacher perturbation bound on `‖charFun μ s‖`.
* `norm_charFun_pow_le_phiPowHi`: fixed-point upper bound on
  `‖charFun μ (2 * π * u / (τ * √n))‖ ^ n` for arbitrary cosine majorant triples, optional
  third-moment bounds, and sample-size modes.
* `evalI2_tail_sound`: fixed-point upper bound on the high-frequency Prawitz integral tail.
* `evalI2Loop_sound`: inductive partition bound for the `N`-subinterval sum `evalI2Loop`.

## References

* V. V. Petrov, *Sums of Independent Random Variables*, Springer, 1975.
* H. Prawitz, *Limits for a distribution, if the characteristic function is given in a finite
  domain*, Scand. Actuar. J. 1972(2), 138–154.
* V. Yu. Korolev and I. G. Shevtsova, *On the upper bound for the absolute constant in the
  Berry–Esseen inequality*, Theory Probab. Appl. 54(4) (2010), 638–658.
* V. Yu. Korolev and I. G. Shevtsova, *A new moment-type estimate of the closeness of
  characteristic functions and its application to the Berry–Esseen inequality*,
  Theory Probab. Appl. 56(4) (2012), 682–711.
* I. G. Shevtsova, *On the absolute constants in the Berry–Esseen-type inequalities*,
  Dokl. Math. 89(3) (2014), 378–381.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open PaperLib.Probability.CentralLimitTheorem.BerryEsseen.CharFunThirdMoment

namespace PaperLib.Probability.CentralLimitTheorem.BerryEsseen

/-- Fixed-point cosine majorant triple `(a, bNeg, c)` representing
`cos t ≤ sc a - sc bNeg * t ^ 2 + sc c * |t| ^ 3`. -/
@[ext]
structure CosMajorantTriple where
  /-- Scaled constant term `a` (representing `sc a ≥ 1`). -/
  a : ℕ
  /-- Scaled negated quadratic coefficient `bNeg` (representing `-sc bNeg`). -/
  bNeg : ℕ
  /-- Scaled cubic coefficient `c` (representing `sc c`). -/
  c : ℕ
  deriving DecidableEq

/-- Sample-size regime for fixed-point characteristic-function power bounds. -/
inductive SampleSizeMode where
  /-- Exact sample size `n = n₀`. -/
  | fixed (n : ℕ)
  /-- Asymptotic regime `n ≥ nMin`. -/
  | atLeast (nMin : ℕ)
  deriving DecidableEq

/-- Minimum sample size encoded by a `SampleSizeMode`. -/
@[expose] def SampleSizeMode.minN : SampleSizeMode → ℕ
  | .fixed n => n
  | .atLeast nMin => nMin

/-- Fixed-point interval bounds on the third absolute moment `β₃ = ∫ |x| ^ 3 ∂μ`:
`sc b1Lo ≤ β₃ + 1 ≤ sc b1Hi` (with `0 < b1Lo`) and `β₃ - 1 ≤ sc b3m1Hi`. -/
@[ext]
structure ThirdMomentBounds where
  /-- Scaled positive lower bound `b1Lo` for `β₃ + 1`. -/
  b1Lo : ℕ
  /-- Scaled upper bound `b1Hi` for `β₃ + 1`. -/
  b1Hi : ℕ
  /-- Scaled upper bound `b3m1Hi` for `β₃ - 1`. -/
  b3m1Hi : ℕ
  deriving DecidableEq

/-- Fixed-point upper bound on `‖charFun μ (s)‖` via the Rademacher perturbation bound
for `s ∈ [sLo / fpScale, sHi / fpScale]`, `1 + β₃ ≤ b1Hi / fpScale`, and
`β₃ - 1 ≤ b3m1Hi / fpScale`. -/
@[expose] def radModHi (sLo sHi b1Hi b3m1Hi : ℕ) : ℕ :=
  let cHi := absCosHiOn sLo sHi
  let b3p2Hi := b1Hi + fpScale
  let s3Hi := mulHi (mulHi sHi sHi) sHi
  let reHi := cHi + mulHi ((s3Hi + 5) / 6) b3m1Hi
  let imHi := mulHi ((s3Hi + 5) / 6) (fastSqrtHi (mulHi b3m1Hi b3p2Hi))
  fastSqrtHi (mulHi reHi reHi + mulHi imHi imHi)

/-- Lower fixed-point bound on `2 * bNeg * v² - 2 * c * v³` at endpoint `v`. -/
@[expose] def tripleEndpointLo (bNeg c v : ℕ) : ℕ :=
  2 * mulLo (mulLo v v) (bNeg - mulHi c v)

/-- Fixed-point decay step updating an upper bound `res` on `‖charFun μ s‖ ^ n` from a lower
bound `sc dLo ≤ d` in `‖charFun μ s‖ ^ 2 ≤ 1 - d / (β₃ + 1) ^ 2`.
In `.fixed n₀` mode, when `b1Hi? = some b1Hi` bounds `β₃ + 1 ≤ sc b1Hi`, applies
`(√(1 - xLo)) ^ n₀` (returning `0` when `1 ≤ xLo`); when `b1Hi? = none`, returns `res`.
In `.atLeast _` mode, uses `n / (β₃ + 1) ^ 2 = 1 / τ ^ 2` to apply `1 - x ≤ exp (-x)` when
`b1Hi? = none`, and `1 - x ≤ exp (-x * (1 + x / 2))` when `b1Hi? = some b1Hi`. -/
@[expose] def phiApplyDiff (mode : SampleSizeMode) (b1Hi? : Option ℕ)
    (tau2Hi res dLo : ℕ) : ℕ :=
  match mode with
  | .fixed n₀ =>
    match b1Hi? with
    | some b1Hi =>
      let xLo := divLo dLo (mulHi b1Hi b1Hi)
      if fpScale ≤ xLo then 0 else min res (powHi (fastSqrtHi (fpScale - xLo)) n₀)
    | none => res
  | .atLeast _ =>
    let expo0 := divLo dLo (2 * tau2Hi)
    let expo :=
      match b1Hi? with
      | some b1Hi =>
        let xLo := min fpScale (divLo dLo (mulHi b1Hi b1Hi))
        mulLo expo0 (fpScale + xLo / 2)
      | none => expo0
    min res (expNegHi expo)

/-- Fixed-point step applying a cosine majorant triple `t` on `[vLo / fpScale, vHi / fpScale]`
to refine an upper bound `res` on `‖charFun μ s‖ ^ n`. -/
@[expose] def phiStepTriple (mode : SampleSizeMode) (b1Hi? : Option ℕ)
    (tau2Hi vLo vHi res : ℕ) (t : CosMajorantTriple) : ℕ :=
  let dLo0 := min (tripleEndpointLo t.bNeg t.c vLo) (tripleEndpointLo t.bNeg t.c vHi)
  if t.a ≤ fpScale then
    phiApplyDiff mode b1Hi? tau2Hi res dLo0
  else
    match b1Hi? with
    | none => res
    | some b1Hi =>
      let pen := mulHi (t.a - fpScale) (mulHi b1Hi b1Hi)
      if dLo0 ≤ pen then res
      else phiApplyDiff mode b1Hi? tau2Hi res (dLo0 - pen)

/-- Fixed-point upper bound on `‖charFun μ (2π u / (τ √n))‖ ^ n` on
`u ∈ [ua / fpScale, ub / fpScale]`, chaining `triples`, the tangent-cosine bound on `[4, 2π]`,
and (when `beta3?` is provided) the Rademacher perturbation bound. -/
@[expose] def phiPowHi (mode : SampleSizeMode) (beta3? : Option ThirdMomentBounds)
    (tau2Hi : ℕ) (triples : List CosMajorantTriple) (ua ub : ℕ) : ℕ :=
  let b1Hi? := beta3?.map ThirdMomentBounds.b1Hi
  let vLo := mulLo twoPiLo ua
  let vHi := mulHi twoPiHi ub
  let rTriples := triples.foldl (phiStepTriple mode b1Hi? tau2Hi vLo vHi) fpScale
  let rCos :=
    if 4 * fpScale ≤ vLo ∧ vHi ≤ twoPiLo then
      phiApplyDiff mode b1Hi? tau2Hi rTriples (2 * oneSubCosLoOn4TwoPi vHi)
    else rTriples
  match beta3? with
  | some b =>
    let sLo := divLo vLo b.b1Hi
    let sHi := divHi vHi b.b1Lo
    let rRad := radModHi sLo sHi b.b1Hi b.b3m1Hi
    if rRad < fpScale then min rCos (powHi rRad mode.minN) else rCos
  | none => rCos

/-- Fixed-point upper bound on the high-frequency tail integral of `I₂` over
`(uTailS / fpScale, 1)` from kernel slope bound `kSlopeHi`, cosine lower coefficient `cCosLo`,
and `τ ^ 2 ≤ tau2Hi / fpScale`. -/
@[expose] def evalI2Tail (uTailS kSlopeHi cCosLo tau2Hi : ℕ) : ℕ :=
  let d := fpScale - uTailS
  let d2 := mulHi d d
  let triv := (mulHi kSlopeHi d2 + 1) / 2
  let aTailLo := divLo cCosLo tau2Hi
  if 0 < aTailLo then
    min (divHi (mulHi ((kSlopeHi + 1) / 2) (fpScale - expNegLo (mulHi aTailLo d2))) aTailLo)
      triv
  else triv

/-- Recursive partition sum of `I₂` over `N` equal subintervals of
`[u0S / fpScale, (u0S + w) / fpScale]`. -/
@[expose] def evalI2Loop (mode : SampleSizeMode) (beta3? : Option ThirdMomentBounds)
    (tau2Hi : ℕ) (triples : List CosMajorantTriple) (u0S w N : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let prev := evalI2Loop mode beta3? tau2Hi triples u0S w N k
    let ua := u0S + (w * k) / N
    let ub := u0S + (w * (k + 1)) / N
    prev + mulHi (intKHi ua ub) (phiPowHi mode beta3? tau2Hi triples ua ub)

@[simp] lemma evalI2Loop_zero (mode : SampleSizeMode) (beta3? : Option ThirdMomentBounds)
    (tau2Hi : ℕ) (triples : List CosMajorantTriple) (u0S w N : ℕ) :
    evalI2Loop mode beta3? tau2Hi triples u0S w N 0 = 0 := rfl

/-- Soundness of `radModHi`: fixed-point Rademacher perturbation bound on `‖charFun μ s‖`. -/
lemma norm_charFun_le_radModHi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1)
    {sLo sHi b1Hi b3m1Hi : ℕ} {s : ℝ}
    (hsLo : sc sLo ≤ s) (hsHi : s ≤ sc sHi)
    (hb1 : (∫ x : ℝ, |x| ^ 3 ∂μ) + 1 ≤ sc b1Hi)
    (hb3m1 : (∫ x : ℝ, |x| ^ 3 ∂μ) - 1 ≤ sc b3m1Hi) :
    ‖charFun μ s‖ ≤ sc (radModHi sLo sHi b1Hi b3m1Hi) := by
  set β3 := ∫ x : ℝ, |x| ^ 3 ∂μ
  have hβ3 : 1 ≤ β3 := one_le_integral_abs_cube hint hvar
  have hs0 : 0 ≤ s := (sc_nonneg sLo).trans hsLo
  have hrad := norm_charFun_le_rademacher hint hmean hvar hs0
  simp only [radModHi]
  set cHi := absCosHiOn sLo sHi
  set b3p2Hi := b1Hi + fpScale
  set s3Hi := mulHi (mulHi sHi sHi) sHi
  set reHi := cHi + mulHi ((s3Hi + 5) / 6) b3m1Hi
  set imHi := mulHi ((s3Hi + 5) / 6) (fastSqrtHi (mulHi b3m1Hi b3p2Hi))
  have hc : |Real.cos s| ≤ sc cHi := abs_cos_le_absCosHiOn hsLo hsHi
  have hs3 : s ^ 3 ≤ sc s3Hi := by
    have h2 : s ^ 2 ≤ sc (mulHi sHi sHi) :=
      (pow_le_pow_left₀ hs0 hsHi 2).trans (by simpa [sq] using le_mulHi sHi sHi)
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one]
    exact (mul_le_mul h2 hsHi hs0 (sc_nonneg _)).trans (le_mulHi _ _)
  have hs3_6 : s ^ 3 / 6 ≤ sc ((s3Hi + 5) / 6) := by
    have h1 : s ^ 3 / 6 ≤ sc s3Hi / 6 := div_le_div_of_nonneg_right hs3 (by norm_num)
    have h2 : sc s3Hi / 6 ≤ sc ((s3Hi + 5) / 6) := by
      have := sc_div_le_nat_ceil s3Hi 6 (by norm_num)
      rw [show s3Hi + 6 - 1 = s3Hi + 5 by omega] at this; norm_num at this; exact this
    exact h1.trans h2
  have hre : |Real.cos s| + s ^ 3 / 6 * (β3 - 1) ≤ sc reHi := by
    have hm := mul_le_mul hs3_6 hb3m1 (by linarith) (sc_nonneg _)
    rw [show reHi = cHi + mulHi ((s3Hi + 5) / 6) b3m1Hi from rfl, sc_add]
    exact add_le_add hc (hm.trans (le_mulHi _ _))
  have hb3p2 : β3 + 2 ≤ sc b3p2Hi := by
    rw [show b3p2Hi = b1Hi + fpScale from rfl, sc_add, sc_fpScale]; linarith
  have hsq_rt : Real.sqrt ((β3 - 1) * (β3 + 2)) ≤ sc (fastSqrtHi (mulHi b3m1Hi b3p2Hi)) :=
    sqrt_le_fastSqrtHi ((mul_le_mul hb3m1 hb3p2 (by linarith) (sc_nonneg _)).trans (le_mulHi _ _))
  have him : s ^ 3 / 6 * Real.sqrt ((β3 - 1) * (β3 + 2)) ≤ sc imHi :=
    (mul_le_mul hs3_6 hsq_rt (Real.sqrt_nonneg _) (sc_nonneg _)).trans (le_mulHi _ _)
  have hsum : (|Real.cos s| + s ^ 3 / 6 * (β3 - 1)) ^ 2 +
      (s ^ 3 / 6 * Real.sqrt ((β3 - 1) * (β3 + 2))) ^ 2 ≤
      sc (mulHi reHi reHi + mulHi imHi imHi) := by
    have hr2 := (pow_le_pow_left₀ (by positivity) hre 2).trans
      (by simpa [sq] using le_mulHi reHi reHi)
    have hi2 := (pow_le_pow_left₀ (by positivity) him 2).trans
      (by simpa [sq] using le_mulHi imHi imHi)
    rw [sc_add]; linarith
  exact hrad.trans (sqrt_le_fastSqrtHi hsum)

private lemma triple_endpoint_min_le {bNeg c vLo v vHi : ℝ}
    (hvLo : 0 ≤ vLo) (h1 : vLo ≤ v) (h2 : v ≤ vHi) (hc : 0 ≤ c) :
    min (2 * bNeg * vLo ^ 2 - 2 * c * vLo ^ 3) (2 * bNeg * vHi ^ 2 - 2 * c * vHi ^ 3) ≤
      2 * bNeg * v ^ 2 - 2 * c * v ^ 3 := by
  by_contra hlt
  push Not at hlt
  rcases lt_min_iff.mp hlt with ⟨hA, hB⟩
  have hv_lt : vLo < v := lt_of_le_of_ne h1 (fun h ↦ by subst h; linarith)
  have hv_lt2 : v < vHi := lt_of_le_of_ne h2 (fun h ↦ by subst h; linarith)
  have hstep1 : (v ^ 2 - vLo ^ 2) * bNeg < (v ^ 3 - vLo ^ 3) * c := by nlinarith
  have hstep2 : (vHi ^ 3 - v ^ 3) * c < (vHi ^ 2 - v ^ 2) * bNeg := by nlinarith
  have hdiff1 : v - vLo > 0 := sub_pos.mpr hv_lt
  have hdiff2 : vHi - v > 0 := sub_pos.mpr hv_lt2
  have hq1 : (v + vLo) * bNeg < (v ^ 2 + v * vLo + vLo ^ 2) * c := by
    have : (v ^ 2 - vLo ^ 2) * bNeg = (v - vLo) * ((v + vLo) * bNeg) := by ring
    have : (v ^ 3 - vLo ^ 3) * c = (v - vLo) * ((v ^ 2 + v * vLo + vLo ^ 2) * c) := by ring
    nlinarith [hdiff1]
  have hq2 : (vHi ^ 2 + vHi * v + v ^ 2) * c < (vHi + v) * bNeg := by
    have : (vHi ^ 2 - v ^ 2) * bNeg = (vHi - v) * ((vHi + v) * bNeg) := by ring
    have : (vHi ^ 3 - v ^ 3) * c = (vHi - v) * ((vHi ^ 2 + vHi * v + v ^ 2) * c) := by ring
    nlinarith [hdiff2]
  have hcross : (vHi + v) * ((v + vLo) * bNeg) < (vHi + v) * ((v ^ 2 + v * vLo + vLo ^ 2) * c) :=
    mul_lt_mul_of_pos_left hq1 (by linarith)
  have hcross2 : (v + vLo) * ((vHi ^ 2 + vHi * v + v ^ 2) * c) < (v + vLo) * ((vHi + v) * bNeg) :=
    mul_lt_mul_of_pos_left hq2 (by linarith)
  have hdiff : (vHi + v) * (v ^ 2 + v * vLo + vLo ^ 2) * c ≤
      (v + vLo) * (vHi ^ 2 + vHi * v + v ^ 2) * c := by
    refine mul_le_mul_of_nonneg_right ?_ hc
    have hid : (v + vLo) * (vHi ^ 2 + vHi * v + v ^ 2) -
        (vHi + v) * (v ^ 2 + v * vLo + vLo ^ 2) =
        (vHi - vLo) * (v * (vHi + vLo) + vLo * vHi) := by ring
    have hnn : 0 ≤ (vHi - vLo) * (v * (vHi + vLo) + vLo * vHi) :=
      mul_nonneg (by linarith) (by nlinarith [hvLo, h1, h2])
    linarith [hid, hnn]
  linarith

private lemma phiPow_applyDiff_sound {μ : Measure ℝ}
    {mode : SampleSizeMode} {b1Hi? : Option ℕ} {n res dLo tau2Hi : ℕ}
    {s τ β3 d : ℝ}
    (hnMin : 1 ≤ mode.minN)
    (hn : match mode with | .fixed n₀ => n = n₀ | .atLeast n₀ => n₀ ≤ n)
    (hres : ‖charFun μ s‖ ^ n ≤ sc res)
    (hsq : ‖charFun μ s‖ ^ 2 ≤ 1 - d / (β3 + 1) ^ 2)
    (hdLo : sc dLo ≤ d) (hβ1_pos : 0 < β3 + 1) (hτ_pos : 0 < τ)
    (hτ_rel : (β3 + 1) / Real.sqrt (n : ℝ) = τ)
    (htau2 : τ ^ 2 ≤ sc tau2Hi)
    (hb1 : ∀ b1Hi, b1Hi? = some b1Hi → β3 + 1 ≤ sc b1Hi) :
    ‖charFun μ s‖ ^ n ≤ sc (phiApplyDiff mode b1Hi? tau2Hi res dLo) := by
  have hd0 : 0 ≤ d := (sc_nonneg dLo).trans hdLo
  cases mode with
  | fixed n₀ =>
    dsimp only at hn
    dsimp only [SampleSizeMode.minN] at hnMin
    have hn_pos : 0 < n := by omega
    subst hn
    cases hopt : b1Hi? with
    | none => simp only [phiApplyDiff]; exact hres
    | some b1Hi =>
      have hb1Hi : β3 + 1 ≤ sc b1Hi := hb1 b1Hi hopt
      have hb1_sq : (β3 + 1) ^ 2 ≤ sc (mulHi b1Hi b1Hi) :=
        (pow_le_pow_left₀ hβ1_pos.le hb1Hi 2).trans (by simpa [sq] using le_mulHi b1Hi b1Hi)
      have hmul_pos : 0 < mulHi b1Hi b1Hi := by
        have hpos : 0 < sc (mulHi b1Hi b1Hi) := lt_of_lt_of_le (pow_pos hβ1_pos 2) hb1_sq
        by_contra h0; simp [Nat.eq_zero_of_not_pos h0, sc_zero] at hpos
      by_cases hxLo : fpScale ≤ divLo dLo (mulHi b1Hi b1Hi)
      · simp only [phiApplyDiff, hxLo, ↓reduceIte, sc_zero]
        have h1 : (1 : ℝ) ≤ sc (divLo dLo (mulHi b1Hi b1Hi)) := by
          rw [← sc_fpScale]; exact sc_mono hxLo
        have hx_ge1 : 1 ≤ d / (β3 + 1) ^ 2 :=
          h1.trans ((divLo_le dLo hmul_pos).trans (div_le_div₀ hd0 hdLo (pow_pos hβ1_pos 2) hb1_sq))
        have hnorm0 : ‖charFun μ s‖ ^ 2 ≤ 0 := by linarith
        have hn0 : ‖charFun μ s‖ = 0 := by
          nlinarith [hnorm0, sq_nonneg ‖charFun μ s‖, norm_nonneg (charFun μ s)]
        rw [hn0, zero_pow hn_pos.ne']
      · simp only [phiApplyDiff, hxLo, ↓reduceIte, sc_min]
        refine le_min hres ?_
        push Not at hxLo
        set xLo := divLo dLo (mulHi b1Hi b1Hi)
        have hx_ge : sc xLo ≤ d / (β3 + 1) ^ 2 :=
          (divLo_le dLo hmul_pos).trans (div_le_div₀ hd0 hdLo (pow_pos hβ1_pos 2) hb1_sq)
        have h1x : ‖charFun μ s‖ ^ 2 ≤ sc (fpScale - xLo) := by
          rw [sc_sub hxLo.le, sc_fpScale]; linarith
        have hrt : ‖charFun μ s‖ ≤ sc (fastSqrtHi (fpScale - xLo)) := by
          rw [← Real.sqrt_sq (norm_nonneg _)]; exact sqrt_le_fastSqrtHi h1x
        exact pow_le_powHi (norm_nonneg _) hrt
  | atLeast n₀ =>
    dsimp only at hn
    dsimp only [SampleSizeMode.minN] at hnMin
    have hn_pos : 0 < n := by omega
    have hτ2_pos : 0 < 2 * tau2Hi := by
      have hpos : 0 < sc tau2Hi := (sq_pos_of_pos hτ_pos).trans_le htau2
      by_contra h0
      have : tau2Hi = 0 := by omega
      simp [this, sc_zero] at hpos
    have hexpo0 : sc (divLo dLo (2 * tau2Hi)) ≤ (n : ℝ) * (d / (β3 + 1) ^ 2) / 2 := by
      have hdiv := divLo_le dLo hτ2_pos
      have h2t : 2 * τ ^ 2 ≤ sc (2 * tau2Hi) := by
        rw [show 2 * tau2Hi = tau2Hi + tau2Hi by omega, sc_add]; linarith
      have h1 : sc dLo / sc (2 * tau2Hi) ≤ d / (2 * τ ^ 2) :=
        div_le_div₀ hd0 hdLo (by positivity) h2t
      have heq : d / (2 * τ ^ 2) = (n : ℝ) * (d / (β3 + 1) ^ 2) / 2 := by
        rw [← hτ_rel, div_pow, Real.sq_sqrt (by positivity)]
        field_simp [hβ1_pos.ne']
      linarith
    simp only [phiApplyDiff, sc_min]
    cases hopt : b1Hi? with
    | none =>
      refine le_min hres ?_
      have hpow_le : ‖charFun μ s‖ ^ n ≤ Real.exp (-((n : ℝ) * (d / (β3 + 1) ^ 2) / 2)) := by
        have hsq_exp : ‖charFun μ s‖ ^ 2 ≤ Real.exp (-(d / (β3 + 1) ^ 2)) :=
          hsq.trans (by linarith [Real.add_one_le_exp (-(d / (β3 + 1) ^ 2))])
        have h1 : ‖charFun μ s‖ ≤ Real.exp (-(d / (β3 + 1) ^ 2) / 2) := by
          rw [← Real.sqrt_sq (norm_nonneg _)]
          exact (Real.sqrt_le_sqrt hsq_exp).trans_eq (by rw [← Real.exp_half])
        calc ‖charFun μ s‖ ^ n
            ≤ Real.exp (-(d / (β3 + 1) ^ 2) / 2) ^ n := pow_le_pow_left₀ (norm_nonneg _) h1 n
          _ = Real.exp (-((n : ℝ) * (d / (β3 + 1) ^ 2) / 2)) := by
            rw [← Real.exp_natCast_mul]; congr 1; ring
      exact hpow_le.trans (exp_neg_le_expNegHi hexpo0)
    | some b1Hi =>
      refine le_min hres ?_
      set x := d / (β3 + 1) ^ 2
      have hx0 : 0 ≤ x := div_nonneg hd0 (sq_nonneg _)
      by_cases hx1 : 1 ≤ x
      · have hnorm0 : ‖charFun μ s‖ ^ 2 ≤ 0 := by linarith
        have hn0 : ‖charFun μ s‖ = 0 := by
          nlinarith [hnorm0, sq_nonneg ‖charFun μ s‖, norm_nonneg (charFun μ s)]
        rw [hn0, zero_pow hn_pos.ne']; exact sc_nonneg _
      · push Not at hx1
        have hsq_exp : ‖charFun μ s‖ ^ 2 ≤ Real.exp (-(x + x ^ 2 / 2)) :=
          hsq.trans (one_sub_le_exp_neg_sub_half_sq ⟨hx0, hx1⟩)
        have h1 : ‖charFun μ s‖ ≤ Real.exp (-((x * (1 + x / 2)) / 2)) := by
          rw [← Real.sqrt_sq (norm_nonneg _)]
          exact (Real.sqrt_le_sqrt hsq_exp).trans_eq (by rw [← Real.exp_half]; congr 1; ring)
        have hpow_le : ‖charFun μ s‖ ^ n ≤ Real.exp (-((n : ℝ) * x * (1 + x / 2) / 2)) := by
          calc ‖charFun μ s‖ ^ n
              ≤ Real.exp (-((x * (1 + x / 2)) / 2)) ^ n := pow_le_pow_left₀ (norm_nonneg _) h1 n
            _ = Real.exp (-((n : ℝ) * x * (1 + x / 2) / 2)) := by
              rw [← Real.exp_natCast_mul]; congr 1; ring
        have hb1_sq : (β3 + 1) ^ 2 ≤ sc (mulHi b1Hi b1Hi) :=
          (pow_le_pow_left₀ hβ1_pos.le (hb1 b1Hi hopt) 2).trans
            (by simpa [sq] using le_mulHi b1Hi b1Hi)
        have hmul_pos : 0 < mulHi b1Hi b1Hi := by
          have hpos : 0 < sc (mulHi b1Hi b1Hi) := lt_of_lt_of_le (pow_pos hβ1_pos 2) hb1_sq
          by_contra h0; simp [Nat.eq_zero_of_not_pos h0, sc_zero] at hpos
        set xLo := min fpScale (divLo dLo (mulHi b1Hi b1Hi))
        have hxLo_le : sc xLo ≤ x := by
          rw [sc_min, sc_fpScale]
          exact min_le_of_right_le
            ((divLo_le dLo hmul_pos).trans (div_le_div₀ hd0 hdLo (pow_pos hβ1_pos 2) hb1_sq))
        have hfac : sc (fpScale + xLo / 2) ≤ 1 + x / 2 := by
          rw [sc_add, sc_fpScale]
          have h2 := nat_div_sc_le xLo 2 (by norm_num)
          norm_num at h2; linarith
        have hexpo : sc (mulLo (divLo dLo (2 * tau2Hi)) (fpScale + xLo / 2)) ≤
            (n : ℝ) * x * (1 + x / 2) / 2 := by
          refine (mulLo_le _ _).trans ?_
          have h_eq : (n : ℝ) * x * (1 + x / 2) / 2 = ((n : ℝ) * x / 2) * (1 + x / 2) := by ring
          rw [h_eq]
          exact mul_le_mul hexpo0 hfac (sc_nonneg _) (by positivity)
        exact hpow_le.trans (exp_neg_le_expNegHi hexpo)

/-- Soundness of `phiPowHi`: fixed-point upper bound on
`‖charFun μ (2 * π * u / (τ * √n))‖ ^ n` over `u ∈ [sc ua, sc ub]`. -/
lemma norm_charFun_pow_le_phiPowHi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1)
    (mode : SampleSizeMode) (beta3? : Option ThirdMomentBounds)
    (triples : List CosMajorantTriple)
    {n tau2Hi ua ub : ℕ} {τ u : ℝ}
    (hnMin : 1 ≤ mode.minN)
    (hn : match mode with | .fixed n₀ => n = n₀ | .atLeast n₀ => n₀ ≤ n)
    (hτ_rel : ((∫ x : ℝ, |x| ^ 3 ∂μ) + 1) / Real.sqrt (n : ℝ) = τ)
    (hτ_pos : 0 < τ) (htau2 : τ ^ 2 ≤ sc tau2Hi)
    (hbeta3 : ∀ b, beta3? = some b →
      sc b.b1Lo ≤ (∫ x : ℝ, |x| ^ 3 ∂μ) + 1 ∧ 0 < b.b1Lo ∧
      (∫ x : ℝ, |x| ^ 3 ∂μ) + 1 ≤ sc b.b1Hi ∧ (∫ x : ℝ, |x| ^ 3 ∂μ) - 1 ≤ sc b.b3m1Hi)
    (htriples : ∀ tr ∈ triples, fpScale ≤ tr.a ∧
      ∀ t : ℝ, Real.cos t ≤ sc tr.a - sc tr.bNeg * t ^ 2 + sc tr.c * |t| ^ 3)
    (hua : sc ua ≤ u) (hub : u ≤ sc ub) :
    ‖charFun μ (2 * Real.pi * u / (τ * Real.sqrt (n : ℝ)))‖ ^ n ≤
      sc (phiPowHi mode beta3? tau2Hi triples ua ub) := by
  set β3 := ∫ x : ℝ, |x| ^ 3 ∂μ
  have hβ3 : 1 ≤ β3 := one_le_integral_abs_cube hint hvar
  have hβ1_pos : 0 < β3 + 1 := by linarith
  have hn_pos : 0 < n := by
    cases mode with
    | fixed n₀ => dsimp only at hn; dsimp only [SampleSizeMode.minN] at hnMin; omega
    | atLeast n₀ => dsimp only at hn; dsimp only [SampleSizeMode.minN] at hnMin; omega
  have hn_ge : mode.minN ≤ n := by
    cases mode with
    | fixed n₀ => dsimp only at hn; dsimp only [SampleSizeMode.minN]; omega
    | atLeast n₀ => dsimp only at hn; dsimp only [SampleSizeMode.minN]; omega
  have hs_eq : 2 * Real.pi * u / (τ * Real.sqrt (n : ℝ)) = (2 * Real.pi * u) / (β3 + 1) := by
    rw [← hτ_rel, div_mul_cancel₀ _ (Real.sqrt_pos.mpr (by exact_mod_cast hn_pos)).ne']
  rw [hs_eq]
  set v : ℝ := 2 * Real.pi * u
  set s : ℝ := v / (β3 + 1)
  have hv_lo : sc (mulLo twoPiLo ua) ≤ v :=
    (mulLo_le twoPiLo ua).trans (mul_le_mul twoPiLo_lt_twoPi.le hua (sc_nonneg ua)
      (by linarith [Real.pi_pos]))
  have hv_hi : v ≤ sc (mulHi twoPiHi ub) :=
    (mul_le_mul twoPi_lt_twoPiHi.le hub ((sc_nonneg ua).trans hua) (sc_nonneg twoPiHi)).trans
      (le_mulHi _ _)
  have hs0 : 0 ≤ s := div_nonneg (mul_nonneg (by linarith [Real.pi_pos])
    ((sc_nonneg ua).trans hua)) hβ1_pos.le
  simp only [phiPowHi]
  set b1Hi? := beta3?.map ThirdMomentBounds.b1Hi
  set vLo := mulLo twoPiLo ua
  set vHi := mulHi twoPiHi ub
  have hb1Hi : ∀ b1Hi, b1Hi? = some b1Hi → β3 + 1 ≤ sc b1Hi := by
    intro b1Hi hb1
    rcases Option.map_eq_some_iff.mp hb1 with ⟨b, hb_eq, rfl⟩
    obtain ⟨_, _, hb1Hi_le, _⟩ := hbeta3 b hb_eq
    exact hb1Hi_le
  have stepTriple_sound : ∀ {res : ℕ} {tr : CosMajorantTriple},
      ‖charFun μ s‖ ^ n ≤ sc res →
      fpScale ≤ tr.a →
      (∀ t : ℝ, Real.cos t ≤ sc tr.a - sc tr.bNeg * t ^ 2 + sc tr.c * |t| ^ 3) →
      ‖charFun μ s‖ ^ n ≤
        sc (phiStepTriple mode b1Hi? tau2Hi vLo vHi res tr) := by
    intro res tr hres ha_ge hcos_bd
    simp only [phiStepTriple]
    set dLo0 := min (tripleEndpointLo tr.bNeg tr.c vLo) (tripleEndpointLo tr.bNeg tr.c vHi)
    have hpt : ∀ w : ℕ, 0 < tripleEndpointLo tr.bNeg tr.c w →
        sc (tripleEndpointLo tr.bNeg tr.c w) ≤
          2 * sc tr.bNeg * sc w ^ 2 - 2 * sc tr.c * sc w ^ 3 := by
      intro w hw
      have hlt : mulHi tr.c w < tr.bNeg := by
        by_contra hle; push Not at hle
        have hsub : tr.bNeg - mulHi tr.c w = 0 := by omega
        simp [tripleEndpointLo, hsub] at hw
      have hw1 : sc (mulLo w w) ≤ sc w ^ 2 := (mulLo_le w w).trans_eq (by ring)
      have hw2 : sc (tr.bNeg - mulHi tr.c w) ≤ sc tr.bNeg - sc tr.c * sc w := by
        rw [sc_sub hlt.le]; linarith [le_mulHi tr.c w]
      have hmul := (mulLo_le (mulLo w w) (tr.bNeg - mulHi tr.c w)).trans
        (mul_le_mul hw1 hw2 (sc_nonneg _) (sq_nonneg _))
      have h2eq : sc (2 * mulLo (mulLo w w) (tr.bNeg - mulHi tr.c w)) =
          2 * sc (mulLo (mulLo w w) (tr.bNeg - mulHi tr.c w)) := by
        rw [show 2 * mulLo (mulLo w w) (tr.bNeg - mulHi tr.c w) =
          mulLo (mulLo w w) (tr.bNeg - mulHi tr.c w) +
            mulLo (mulLo w w) (tr.bNeg - mulHi tr.c w) by omega,
          sc_add]; ring
      rw [tripleEndpointLo, h2eq]
      nlinarith
    have hcos' : ∀ t : ℝ, Real.cos t ≤ sc tr.a + (-sc tr.bNeg) * t ^ 2 + sc tr.c * |t| ^ 3 :=
      fun t ↦ by linarith [hcos_bd t]
    have hcf_sq := norm_charFun_sq_le_of_cos_bound hint hmean hvar (sc_nonneg tr.c) hcos' hs0
    have hs_eq2 : s ^ 2 = v ^ 2 / (β3 + 1) ^ 2 := by dsimp [s]; rw [div_pow]
    have hs_eq3 : (β3 + 1) * s ^ 3 = v ^ 3 / (β3 + 1) ^ 2 := by
      dsimp [s]; rw [div_pow]; field_simp [hβ1_pos.ne']
    have hcf_sq' : ‖charFun μ s‖ ^ 2 ≤
        sc tr.a - (2 * sc tr.bNeg * v ^ 2 - 2 * sc tr.c * v ^ 3) / (β3 + 1) ^ 2 := by
      rw [hs_eq2, show 2 * sc tr.c * (∫ x : ℝ, |x| ^ 3 ∂μ + 1) * s ^ 3 =
        2 * sc tr.c * ((β3 + 1) * s ^ 3) by ring, hs_eq3] at hcf_sq
      rw [sub_div, show (2 * sc tr.bNeg * v ^ 2) / (β3 + 1) ^ 2 =
        -(2 * -sc tr.bNeg * (v ^ 2 / (β3 + 1) ^ 2)) by ring,
        show (2 * sc tr.c * v ^ 3) / (β3 + 1) ^ 2 =
        2 * sc tr.c * (v ^ 3 / (β3 + 1) ^ 2) by ring]
      linarith
    by_cases ha_le : tr.a ≤ fpScale
    · simp only [ha_le, ↓reduceIte]
      by_cases hd0 : dLo0 = 0
      · have h1sq : ‖charFun μ s‖ ^ 2 ≤ 1 - (0 : ℝ) / (β3 + 1) ^ 2 := by
          simpa using pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one _) (n := 2)
        rw [hd0]
        exact phiPow_applyDiff_sound hnMin hn hres h1sq (by rw [sc_zero]) hβ1_pos hτ_pos hτ_rel
          htau2 hb1Hi
      · have hd_pos : 0 < dLo0 := Nat.pos_of_ne_zero hd0
        have hL := hpt vLo (lt_of_lt_of_le hd_pos (min_le_left _ _))
        have hR := hpt vHi (lt_of_lt_of_le hd_pos (min_le_right _ _))
        have hdLo_le : sc dLo0 ≤ 2 * sc tr.bNeg * v ^ 2 - 2 * sc tr.c * v ^ 3 := by
          rw [sc_min]
          exact (min_le_min hL hR).trans
            (triple_endpoint_min_le (sc_nonneg vLo) hv_lo hv_hi (sc_nonneg tr.c))
        have ha_eq1 : sc tr.a = 1 := by rw [Nat.le_antisymm ha_le ha_ge, sc_fpScale]
        rw [ha_eq1] at hcf_sq'
        exact phiPow_applyDiff_sound hnMin hn hres hcf_sq' hdLo_le hβ1_pos hτ_pos hτ_rel
          htau2 hb1Hi
    · simp only [ha_le, ↓reduceIte]
      cases hopt : b1Hi? with
      | none => exact hres
      | some b1Hi =>
        simp only
        set pen := mulHi (tr.a - fpScale) (mulHi b1Hi b1Hi)
        by_cases hpen : dLo0 ≤ pen
        · simp only [hpen, ↓reduceIte]; exact hres
        · simp only [hpen, ↓reduceIte]
          have hpen_pos : pen < dLo0 := lt_of_not_ge hpen
          have hd_pos : 0 < dLo0 := lt_of_le_of_lt (Nat.zero_le _) hpen_pos
          have hL := hpt vLo (lt_of_lt_of_le hd_pos (min_le_left _ _))
          have hR := hpt vHi (lt_of_lt_of_le hd_pos (min_le_right _ _))
          have hdLo_le : sc dLo0 ≤ 2 * sc tr.bNeg * v ^ 2 - 2 * sc tr.c * v ^ 3 := by
            rw [sc_min]
            exact (min_le_min hL hR).trans
              (triple_endpoint_min_le (sc_nonneg vLo) hv_lo hv_hi (sc_nonneg tr.c))
          have hpen_ge : (sc tr.a - 1) * (β3 + 1) ^ 2 ≤ sc pen := by
            have hb1_sq : (β3 + 1) ^ 2 ≤ sc (mulHi b1Hi b1Hi) :=
              (pow_le_pow_left₀ hβ1_pos.le (hb1Hi b1Hi hopt) 2).trans
                (by simpa [sq] using le_mulHi b1Hi b1Hi)
            have ha_sub : sc tr.a - 1 = sc (tr.a - fpScale) := by rw [sc_sub ha_ge, sc_fpScale]
            rw [ha_sub]
            exact (mul_le_mul_of_nonneg_left hb1_sq (sc_nonneg _)).trans (le_mulHi _ _)
          have hcf_sq'' : ‖charFun μ s‖ ^ 2 ≤
              1 - (2 * sc tr.bNeg * v ^ 2 - 2 * sc tr.c * v ^ 3 - (sc tr.a - 1) * (β3 + 1) ^ 2) /
                (β3 + 1) ^ 2 := by
            have h1 : (sc tr.a - 1) * (β3 + 1) ^ 2 / (β3 + 1) ^ 2 = sc tr.a - 1 := by
              field_simp [hβ1_pos.ne']
            linarith [sub_div (2 * sc tr.bNeg * v ^ 2 - 2 * sc tr.c * v ^ 3)
              ((sc tr.a - 1) * (β3 + 1) ^ 2) ((β3 + 1) ^ 2)]
          have hd_sub : sc (dLo0 - pen) ≤
              2 * sc tr.bNeg * v ^ 2 - 2 * sc tr.c * v ^ 3 - (sc tr.a - 1) * (β3 + 1) ^ 2 := by
            rw [sc_sub hpen_pos.le]; linarith
          rw [hopt] at hb1Hi
          exact phiPow_applyDiff_sound hnMin hn hres hcf_sq'' hd_sub hβ1_pos hτ_pos hτ_rel
            htau2 hb1Hi
  have hfold : ∀ (l : List CosMajorantTriple) (res : ℕ),
      ‖charFun μ s‖ ^ n ≤ sc res →
      (∀ tr ∈ l, fpScale ≤ tr.a ∧
        ∀ t : ℝ, Real.cos t ≤ sc tr.a - sc tr.bNeg * t ^ 2 + sc tr.c * |t| ^ 3) →
      ‖charFun μ s‖ ^ n ≤
        sc (l.foldl (phiStepTriple mode b1Hi? tau2Hi vLo vHi) res) := by
    intro l
    induction l with
    | nil => intro res hres _; exact hres
    | cons tr ts ih =>
      intro res hres hl
      simp only [List.foldl_cons]
      have htr := hl tr (by simp)
      exact ih _ (stepTriple_sound hres htr.1 htr.2) fun t ht ↦ hl t (by simp [ht])
  have hr0 : ‖charFun μ s‖ ^ n ≤ sc fpScale := by
    rw [sc_fpScale]; exact pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one _)
  have hrTriples := hfold triples fpScale hr0 htriples
  set rTriples := triples.foldl (phiStepTriple mode b1Hi? tau2Hi vLo vHi) fpScale
  set rCos :=
    if 4 * fpScale ≤ vLo ∧ vHi ≤ twoPiLo then
      phiApplyDiff mode b1Hi? tau2Hi rTriples (2 * oneSubCosLoOn4TwoPi vHi)
    else rTriples
  have hrCos : ‖charFun μ s‖ ^ n ≤ sc rCos := by
    dsimp only [rCos]
    split_ifs with hcos_rng
    · have hv4 : 4 ≤ v := by
        have h4 : (4 : ℝ) = sc (4 * fpScale) := by
          rw [sc_eq_div, fpScale_eq]; norm_num
        exact h4 ▸ (sc_mono hcos_rng.1).trans hv_lo
      have hv2pi_hi : sc vHi ≤ 2 * Real.pi := (sc_mono hcos_rng.2).trans twoPiLo_lt_twoPi.le
      have hv_mem : v ∈ Set.Icc (4 : ℝ) (2 * Real.pi) := ⟨hv4, hv_hi.trans hv2pi_hi⟩
      have hsq_cos := norm_charFun_sq_le_cosine hint hmean hvar hs0 (by
        have heq : (β3 + 1) * s = v := by dsimp [s]; field_simp [hβ1_pos.ne']
        rwa [heq])
      have heq_v : (β3 + 1) * s = v := by dsimp [s]; field_simp [hβ1_pos.ne']
      rw [heq_v] at hsq_cos
      have hd_cos : sc (2 * oneSubCosLoOn4TwoPi vHi) ≤ 2 * (1 - Real.cos v) := by
        rw [show 2 * oneSubCosLoOn4TwoPi vHi =
          oneSubCosLoOn4TwoPi vHi + oneSubCosLoOn4TwoPi vHi by omega, sc_add]
        linarith [oneSubCosLoOn4TwoPi_le hv4 hv_hi hv2pi_hi]
      exact phiPow_applyDiff_sound hnMin hn hrTriples hsq_cos hd_cos hβ1_pos hτ_pos hτ_rel
        htau2 hb1Hi
    · exact hrTriples
  rcases hbeta : beta3? with _ | b
  · exact hrCos
  · obtain ⟨hb1Lo, hb1Lo_pos, hb1Hi_le, hb3m1⟩ := hbeta3 b hbeta
    by_cases hrad_lt : radModHi (divLo vLo b.b1Hi) (divHi vHi b.b1Lo) b.b1Hi b.b3m1Hi < fpScale
    · simp only [hrad_lt, ↓reduceIte, sc_min]
      set sLo := divLo vLo b.b1Hi
      set sHi := divHi vHi b.b1Lo
      have hb1Hi_pos : 0 < b.b1Hi := by
        have hpos : 0 < sc b.b1Hi := hβ1_pos.trans_le hb1Hi_le
        by_contra h0; simp [Nat.eq_zero_of_not_pos h0, sc_zero] at hpos
      have hsLo : sc sLo ≤ s :=
        (divLo_le vLo hb1Hi_pos).trans (div_le_div₀ (mul_nonneg (by linarith [Real.pi_pos])
          ((sc_nonneg ua).trans hua)) hv_lo hβ1_pos hb1Hi_le)
      have hsHi : s ≤ sc sHi :=
        (div_le_div₀ (hv_hi.trans' ((sc_nonneg vLo).trans hv_lo)) hv_hi
          (sc_pos hb1Lo_pos) hb1Lo).trans (le_divHi vHi hb1Lo_pos)
      have hrad := norm_charFun_le_radModHi hint hmean hvar hsLo hsHi hb1Hi_le hb3m1
      have hpow : ‖charFun μ s‖ ^ n ≤ ‖charFun μ s‖ ^ mode.minN :=
        pow_le_pow_of_le_one (norm_nonneg _) (norm_charFun_le_one _) hn_ge
      exact le_min hrCos (hpow.trans (pow_le_powHi (norm_nonneg _) hrad))
    · simp only [hrad_lt, ↓reduceIte]
      exact hrCos

private lemma one_sub_exp_div_antitone {α c₁ c₂ : ℝ} (hα : 0 ≤ α) (hc₁ : 0 < c₁) (hcc : c₁ ≤ c₂) :
    (1 - Real.exp (-(α * c₂))) / c₂ ≤ (1 - Real.exp (-(α * c₁))) / c₁ := by
  have heq : ∀ c : ℝ, 0 < c → (1 - Real.exp (-(α * c))) / c =
      ∫ t in Set.Ioo 0 α, Real.exp (-(t * c)) := fun c hc ↦ by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hα]
    have hd : ∀ t ∈ Set.uIcc 0 α, HasDerivAt (fun s : ℝ ↦ -Real.exp (-(s * c)) / c)
        (Real.exp (-(t * c))) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ -(s * c)) (-c) t :=
        ((hasDerivAt_id t).mul_const c).neg.congr_deriv (by ring)
      exact ((h1.exp).neg.div_const c).congr_deriv (by field_simp [hc.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(t * c))).intervalIntegrable _ _)]
    simp only [zero_mul, neg_zero, Real.exp_zero]; ring
  rw [heq c₂ (hc₁.trans_le hcc), heq c₁ hc₁]
  exact setIntegral_mono_on
    ((by fun_prop : Continuous fun t : ℝ ↦
      Real.exp (-(t * c₂))).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
    ((by fun_prop : Continuous fun t : ℝ ↦
      Real.exp (-(t * c₁))).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
    measurableSet_Ioo fun t ht ↦ Real.exp_le_exp.mpr (by nlinarith [ht.1])

/-- Soundness of `evalI2Tail`: fixed-point upper bound on the high-frequency Prawitz tail
integral over `(sc uTailS, 1)`. -/
lemma evalI2_tail_sound {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n uTailS kSlopeHi cCosLo tau2Hi : ℕ} (hn : 1 ≤ n)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1)
    {τ T : ℝ} (hτ_def : ((∫ x : ℝ, |x| ^ 3 ∂μ) + 1) / Real.sqrt (n : ℝ) = τ)
    (hT_def : 2 * Real.pi / τ = T) (hτ_pos : 0 < τ) (htau2 : τ ^ 2 ≤ sc tau2Hi)
    (huTail : uTailS ≤ fpScale)
    (hkSlope : ∀ u ∈ Set.Ioo (sc uTailS) 1,
      ‖PrawitzSmoothing.prawitzComplexWeight u‖ ≤ sc kSlopeHi * (1 - u))
    (hcosLo : 0 < divLo cCosLo tau2Hi → ∀ u ∈ Set.Ioo (sc uTailS) 1,
      2 * Real.pi * u ∈ Set.Icc (4 : ℝ) (2 * Real.pi) ∧
      sc cCosLo * (1 - u) ^ 2 ≤ 1 - Real.cos (2 * Real.pi * u))
    (hf : IntegrableOn (fun u : ℝ ↦ ‖PrawitzSmoothing.prawitzComplexWeight u‖ *
      ‖charFun μ (T * u / Real.sqrt (n : ℝ))‖ ^ n) (Set.Ioo (sc uTailS) 1)) :
    ∫ u in Set.Ioo (sc uTailS) 1,
      ‖PrawitzSmoothing.prawitzComplexWeight u‖ *
        ‖charFun μ (T * u / Real.sqrt (n : ℝ))‖ ^ n ≤
      sc (evalI2Tail uTailS kSlopeHi cCosLo tau2Hi) := by
  set β3 := ∫ x : ℝ, |x| ^ 3 ∂μ
  have hβ3 : 1 ≤ β3 := one_le_integral_abs_cube hint hvar
  have hβ1_pos : 0 < β3 + 1 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have huTail_le : sc uTailS ≤ 1 := by rw [← sc_fpScale]; exact sc_mono huTail
  set d := fpScale - uTailS
  set d2 := mulHi d d
  set triv := (mulHi kSlopeHi d2 + 1) / 2
  have hd_eq : 1 - sc uTailS = sc d := by rw [← sc_fpScale, sc_sub huTail]
  have hd2_ge : (1 - sc uTailS) ^ 2 ≤ sc d2 := by
    rw [hd_eq, sq]; exact le_mulHi d d
  have htriv : ∫ u in Set.Ioo (sc uTailS) 1,
      ‖PrawitzSmoothing.prawitzComplexWeight u‖ *
        ‖charFun μ (T * u / Real.sqrt (n : ℝ))‖ ^ n ≤ sc triv := by
    have hpt : ∀ u ∈ Set.Ioo (sc uTailS) 1,
        ‖PrawitzSmoothing.prawitzComplexWeight u‖ *
          ‖charFun μ (T * u / Real.sqrt (n : ℝ))‖ ^ n ≤ sc kSlopeHi * (1 - u) := fun u hu ↦ by
      have hK := hkSlope u hu
      have hcf : ‖charFun μ (T * u / Real.sqrt (n : ℝ))‖ ^ n ≤ 1 :=
        pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one _)
      exact (mul_le_mul hK hcf (pow_nonneg (norm_nonneg _) n)
        (mul_nonneg (sc_nonneg _) (by linarith [hu.2]))).trans_eq (by ring)
    have hint_lin : IntegrableOn (fun u : ℝ ↦ sc kSlopeHi * (1 - u))
        (Set.Ioo (sc uTailS) 1) :=
      (by fun_prop : Continuous fun u : ℝ ↦ sc kSlopeHi * (1 - u)
        ).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have heval : ∫ u in Set.Ioo (sc uTailS) 1, sc kSlopeHi * (1 - u) =
        sc kSlopeHi * (1 - sc uTailS) ^ 2 / 2 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le huTail_le]
      have hd : ∀ u ∈ Set.uIcc (sc uTailS) 1,
          HasDerivAt (fun s : ℝ ↦ -(sc kSlopeHi) * (1 - s) ^ 2 / 2)
            (sc kSlopeHi * (1 - u)) u := fun u _ ↦
        ((((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).pow 2).const_mul
          (-(sc kSlopeHi))).div_const 2 |>.congr_deriv (by dsimp; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun u : ℝ ↦ sc kSlopeHi * (1 - u)).intervalIntegrable _ _)]
      ring
    have hmul_le : sc kSlopeHi * (1 - sc uTailS) ^ 2 / 2 ≤ sc triv := by
      have h1 : sc kSlopeHi * (1 - sc uTailS) ^ 2 ≤ sc (mulHi kSlopeHi d2) :=
        (mul_le_mul_of_nonneg_left hd2_ge (sc_nonneg _)).trans (le_mulHi _ _)
      have h2 : sc (mulHi kSlopeHi d2) / 2 ≤ sc triv := by
        have hceil := sc_div_le_nat_ceil (mulHi kSlopeHi d2) 2 (by norm_num)
        rw [show mulHi kSlopeHi d2 + 2 - 1 = mulHi kSlopeHi d2 + 1 by omega] at hceil
        norm_num at hceil; exact hceil
      linarith
    exact ((setIntegral_mono_on hf hint_lin measurableSet_Ioo hpt).trans_eq heval).trans hmul_le
  dsimp only [evalI2Tail]
  set aTailLo := divLo cCosLo tau2Hi
  split_ifs with haPos
  · rw [sc_min]
    refine le_min ?_ htriv
    have htau2_pos : 0 < tau2Hi := by
      have hpos : 0 < sc tau2Hi := (sq_pos_of_pos hτ_pos).trans_le htau2
      by_contra h0
      have htz : tau2Hi = 0 := by omega
      rw [htz, sc_zero] at hpos
      exact lt_irrefl 0 hpos
    have hcCos_pos : 0 < cCosLo := by
      have hpos : 0 < sc aTailLo := sc_pos haPos
      have hle : sc aTailLo ≤ sc cCosLo / sc tau2Hi := divLo_le cCosLo htau2_pos
      by_contra h0
      have hcz : cCosLo = 0 := by omega
      rw [hcz, sc_zero, zero_div] at hle
      exact lt_irrefl 0 (lt_of_lt_of_le hpos hle)
    set C : ℝ := sc cCosLo / τ ^ 2
    have hC_pos : 0 < C := div_pos (sc_pos hcCos_pos) (sq_pos_of_pos hτ_pos)
    have haLo_le : sc aTailLo ≤ C :=
      (divLo_le cCosLo htau2_pos).trans
        (div_le_div_of_nonneg_left (sc_nonneg _) (sq_pos_of_pos hτ_pos) htau2)
    have hpt : ∀ u ∈ Set.Ioo (sc uTailS) 1,
        ‖PrawitzSmoothing.prawitzComplexWeight u‖ *
          ‖charFun μ (T * u / Real.sqrt (n : ℝ))‖ ^ n ≤
          sc kSlopeHi * ((1 - u) * Real.exp (-(C * (1 - u) ^ 2))) := fun u hu ↦ by
      have hK := hkSlope u hu
      obtain ⟨hv_mem, hcos_le⟩ := hcosLo haPos u hu
      have hu_nonneg : 0 ≤ u := (sc_nonneg uTailS).trans hu.1.le
      have hT_pos : 0 < T := by
        rw [← hT_def]; exact div_pos (mul_pos two_pos Real.pi_pos) hτ_pos
      have hs_eq : T * u / Real.sqrt (n : ℝ) = (2 * Real.pi * u) / (β3 + 1) := by
        rw [← hT_def, ← hτ_def]; field_simp [hsqn_pos.ne', hβ1_pos.ne']
      have heq_arg : (β3 + 1) * (T * u / Real.sqrt (n : ℝ)) = 2 * Real.pi * u := by
        rw [hs_eq]; field_simp [hβ1_pos.ne']
      have hsq := norm_charFun_sq_le_cosine hint hmean hvar
        (s := T * u / Real.sqrt (n : ℝ))
        (div_nonneg (mul_nonneg hT_pos.le hu_nonneg) hsqn_pos.le)
        (by rw [heq_arg]; exact hv_mem)
      rw [heq_arg] at hsq
      set c := 2 * (1 - Real.cos (2 * Real.pi * u)) / (β3 + 1) ^ 2
      have hsq_exp : ‖charFun μ (T * u / Real.sqrt (n : ℝ))‖ ^ 2 ≤ Real.exp (-c) :=
        hsq.trans (by linarith [Real.add_one_le_exp (-c)])
      have h1 : ‖charFun μ (T * u / Real.sqrt (n : ℝ))‖ ≤ Real.exp (-(c / 2)) := by
        rw [← Real.sqrt_sq (norm_nonneg _)]
        exact (Real.sqrt_le_sqrt hsq_exp).trans_eq (by rw [← Real.exp_half]; congr 1; ring)
      have hpow_le : ‖charFun μ (T * u / Real.sqrt (n : ℝ))‖ ^ n ≤
          Real.exp (-((n : ℝ) * c / 2)) := by
        calc ‖charFun μ (T * u / Real.sqrt (n : ℝ))‖ ^ n
            ≤ Real.exp (-(c / 2)) ^ n := pow_le_pow_left₀ (norm_nonneg _) h1 n
          _ = Real.exp (-((n : ℝ) * c / 2)) := by rw [← Real.exp_natCast_mul]; congr 1; ring
      have hc_ge : C * (1 - u) ^ 2 ≤ (n : ℝ) * c / 2 := by
        have hid : (n : ℝ) * c / 2 = (1 - Real.cos (2 * Real.pi * u)) / τ ^ 2 := by
          dsimp only [c]; rw [← hτ_def, div_pow, Real.sq_sqrt hn_pos.le]
          field_simp [hβ1_pos.ne', hn_pos.ne']
        rw [hid]; dsimp only [C]
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hcos_le (sq_nonneg τ)
      have hpow := hpow_le.trans (Real.exp_le_exp.mpr (neg_le_neg hc_ge))
      exact (mul_le_mul hK hpow (pow_nonneg (norm_nonneg _) n)
        (mul_nonneg (sc_nonneg _) (by linarith [hu.2]))).trans_eq (by ring)
    have hmono := setIntegral_mono_on hf
      ((by fun_prop : Continuous fun u : ℝ ↦
        sc kSlopeHi * ((1 - u) * Real.exp (-(C * (1 - u) ^ 2)))
        ).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
      measurableSet_Ioo hpt
    have heval : ∫ u in Set.Ioo (sc uTailS) 1, (1 - u) * Real.exp (-(C * (1 - u) ^ 2)) =
        (1 - Real.exp (-(C * (1 - sc uTailS) ^ 2))) / (2 * C) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le huTail_le]
      have hd : ∀ u ∈ Set.uIcc (sc uTailS) 1,
          HasDerivAt (fun s : ℝ ↦ Real.exp (-(C * (1 - s) ^ 2)) / (2 * C))
            ((1 - u) * Real.exp (-(C * (1 - u) ^ 2))) u := fun u _ ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ -(C * (1 - s) ^ 2)) (2 * C * (1 - u)) u :=
          (((((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).pow 2).const_mul C).neg
            ).congr_deriv (by dsimp; ring)
        exact ((h1.exp).div_const (2 * C)).congr_deriv (by field_simp [hC_pos.ne'])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun u : ℝ ↦
          (1 - u) * Real.exp (-(C * (1 - u) ^ 2))).intervalIntegrable _ _)]
      norm_num; ring
    rw [integral_const_mul, heval] at hmono
    have h_alpha : (1 - Real.exp (-(C * (1 - sc uTailS) ^ 2))) / (2 * C) ≤
        (1 - Real.exp (-(C * sc d2))) / (2 * C) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have h_exp : Real.exp (-(C * sc d2)) ≤ Real.exp (-(C * (1 - sc uTailS) ^ 2)) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hd2_ge hC_pos.le))
      linarith
    have hanti := one_sub_exp_div_antitone (sc_nonneg d2) (sc_pos haPos) haLo_le
    have hmul_anti : sc kSlopeHi * ((1 - Real.exp (-(C * (1 - sc uTailS) ^ 2))) / (2 * C)) ≤
        (sc kSlopeHi / 2) * ((1 - Real.exp (-(sc d2 * sc aTailLo))) / sc aTailLo) := by
      have h1 : sc kSlopeHi * ((1 - Real.exp (-(C * (1 - sc uTailS) ^ 2))) / (2 * C)) ≤
          sc kSlopeHi * ((1 - Real.exp (-(C * sc d2))) / (2 * C)) :=
        mul_le_mul_of_nonneg_left h_alpha (sc_nonneg _)
      have h2 : sc kSlopeHi * ((1 - Real.exp (-(C * sc d2))) / (2 * C)) =
          (sc kSlopeHi / 2) * ((1 - Real.exp (-(sc d2 * C))) / C) := by
        rw [mul_comm C (sc d2)]; ring
      have h3 : (sc kSlopeHi / 2) * ((1 - Real.exp (-(sc d2 * C))) / C) ≤
          (sc kSlopeHi / 2) * ((1 - Real.exp (-(sc d2 * sc aTailLo))) / sc aTailLo) :=
        mul_le_mul_of_nonneg_left hanti (div_nonneg (sc_nonneg _) (by norm_num))
      exact h1.trans (h2.symm ▸ h3)
    have hk2 : sc kSlopeHi / 2 ≤ sc ((kSlopeHi + 1) / 2) := by
      have hceil := sc_div_le_nat_ceil kSlopeHi 2 (by norm_num)
      rw [show kSlopeHi + 2 - 1 = kSlopeHi + 1 by omega] at hceil
      norm_num at hceil; exact hceil
    have hfrac_nn : 0 ≤ (1 - Real.exp (-(sc d2 * sc aTailLo))) / sc aTailLo := by
      refine div_nonneg ?_ (sc_pos haPos).le
      have : Real.exp (-(sc d2 * sc aTailLo)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sc_nonneg _) (sc_nonneg _)))
      linarith
    have hmul_k : (sc kSlopeHi / 2) * ((1 - Real.exp (-(sc d2 * sc aTailLo))) / sc aTailLo) ≤
        sc ((kSlopeHi + 1) / 2) * ((1 - Real.exp (-(sc d2 * sc aTailLo))) / sc aTailLo) :=
      mul_le_mul_of_nonneg_right hk2 hfrac_nn
    have hexp_lo : sc (expNegLo (mulHi aTailLo d2)) ≤
        Real.exp (-(sc d2 * sc aTailLo)) := by
      refine expNegLo_le_exp_neg ?_
      rw [mul_comm]; exact le_mulHi aTailLo d2
    have hexp_le1 : expNegLo (mulHi aTailLo d2) ≤ fpScale := by
      have h1 : sc (expNegLo (mulHi aTailLo d2)) ≤ 1 :=
        hexp_lo.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sc_nonneg _)
          (sc_nonneg _))))
      rw [← sc_fpScale] at h1
      exact Nat.le_of_not_lt fun hlt ↦ absurd (sc_lt hlt) (not_lt.mpr h1)
    have hnum_le : sc ((kSlopeHi + 1) / 2) * (1 - Real.exp (-(sc d2 * sc aTailLo))) ≤
        sc (mulHi ((kSlopeHi + 1) / 2) (fpScale - expNegLo (mulHi aTailLo d2))) := by
      have hsub : 1 - Real.exp (-(sc d2 * sc aTailLo)) ≤
          sc (fpScale - expNegLo (mulHi aTailLo d2)) := by
        rw [sc_sub hexp_le1, sc_fpScale]; linarith
      exact (mul_le_mul_of_nonneg_left hsub (sc_nonneg _)).trans (le_mulHi _ _)
    have hdiv_le : sc ((kSlopeHi + 1) / 2) *
        ((1 - Real.exp (-(sc d2 * sc aTailLo))) / sc aTailLo) ≤
        sc (divHi (mulHi ((kSlopeHi + 1) / 2) (fpScale - expNegLo (mulHi aTailLo d2)))
          aTailLo) := by
      rw [← mul_div_assoc]
      exact (div_le_div_of_nonneg_right hnum_le (sc_pos haPos).le).trans (le_divHi _ haPos)
    exact hmono.trans (hmul_anti.trans (hmul_k.trans hdiv_le))
  · exact htriv

/-- Soundness of `evalI2Loop`: inductive upper bound on the partial `I₂` integral over
`(sc u0S, sc (u0S + (w * k) / N))` for every `k ≤ N`. -/
lemma evalI2Loop_sound {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1)
    (mode : SampleSizeMode) (beta3? : Option ThirdMomentBounds)
    (triples : List CosMajorantTriple)
    {n tau2Hi u0S w N : ℕ} {τ T : ℝ}
    (hnMin : 1 ≤ mode.minN)
    (hn : match mode with | .fixed n₀ => n = n₀ | .atLeast n₀ => n₀ ≤ n)
    (hτ_rel : ((∫ x : ℝ, |x| ^ 3 ∂μ) + 1) / Real.sqrt (n : ℝ) = τ)
    (hT_rel : 2 * Real.pi / τ = T)
    (hτ_pos : 0 < τ) (htau2 : τ ^ 2 ≤ sc tau2Hi)
    (hbeta3 : ∀ b, beta3? = some b →
      sc b.b1Lo ≤ (∫ x : ℝ, |x| ^ 3 ∂μ) + 1 ∧ 0 < b.b1Lo ∧
      (∫ x : ℝ, |x| ^ 3 ∂μ) + 1 ≤ sc b.b1Hi ∧ (∫ x : ℝ, |x| ^ 3 ∂μ) - 1 ≤ sc b.b3m1Hi)
    (htriples : ∀ tr ∈ triples, fpScale ≤ tr.a ∧
      ∀ t : ℝ, Real.cos t ≤ sc tr.a - sc tr.bNeg * t ^ 2 + sc tr.c * |t| ^ 3)
    (hu0 : 0 < u0S) (huw : u0S + w < fpScale)
    (hf : IntegrableOn (fun u : ℝ ↦ ‖PrawitzSmoothing.prawitzComplexWeight u‖ *
      ‖charFun μ (T * u / Real.sqrt (n : ℝ))‖ ^ n) (Set.Ioo (sc u0S) (sc (u0S + w)))) :
    ∀ k ≤ N,
      ∫ u in Set.Ioo (sc u0S) (sc (u0S + (w * k) / N)),
        ‖PrawitzSmoothing.prawitzComplexWeight u‖ *
          ‖charFun μ (T * u / Real.sqrt (n : ℝ))‖ ^ n ≤
        sc (evalI2Loop mode beta3? tau2Hi triples u0S w N k) := by
  intro k
  induction k with
  | zero =>
    intro _; simp [evalI2Loop, sc_nonneg]
  | succ k ih =>
    intro hk
    have hk_le : k ≤ N := by omega
    set ua := u0S + (w * k) / N
    set ub := u0S + (w * (k + 1)) / N
    have hua_le : ua ≤ ub :=
      Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_left w (by omega))) u0S
    have hub_le : ub ≤ u0S + w := by
      have hmul : w * (k + 1) ≤ N * w := (Nat.mul_le_mul_left w hk).trans_eq (mul_comm w N)
      have hdiv : (w * (k + 1)) / N ≤ w := Nat.div_le_of_le_mul hmul
      dsimp [ub]; omega
    have hu0_ua : u0S ≤ ua := Nat.le_add_right u0S _
    have hua_pos : 0 < ua := lt_of_lt_of_le hu0 hu0_ua
    have hub_lt : ub < fpScale := lt_of_le_of_lt hub_le huw
    have hf_sub : IntegrableOn (fun u : ℝ ↦ ‖PrawitzSmoothing.prawitzComplexWeight u‖ *
        ‖charFun μ (T * u / Real.sqrt (n : ℝ))‖ ^ n) (Set.Ioo (sc u0S) (sc ub)) :=
      hf.mono_set (Set.Ioo_subset_Ioo_right (sc_mono hub_le))
    have hf_left := hf_sub.mono_set (Set.Ioo_subset_Ioo_right (sc_mono hua_le))
    have hf_right := hf_sub.mono_set (Set.Ioo_subset_Ioo_left (sc_mono hu0_ua))
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (sc_mono (hu0_ua.trans hua_le)),
      ← intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le (sc_mono hu0_ua)).mpr hf_left)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le (sc_mono hua_le)).mpr hf_right),
      intervalIntegral.integral_of_le (sc_mono hu0_ua),
      intervalIntegral.integral_of_le (sc_mono hua_le),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    have hstep : ∫ u in Set.Ioo (sc ua) (sc ub),
        ‖PrawitzSmoothing.prawitzComplexWeight u‖ *
          ‖charFun μ (T * u / Real.sqrt (n : ℝ))‖ ^ n ≤
        sc (mulHi (intKHi ua ub) (phiPowHi mode beta3? tau2Hi triples ua ub)) := by
      set phiHi := phiPowHi mode beta3? tau2Hi triples ua ub
      have hint_K : IntegrableOn (fun u : ℝ ↦ ‖PrawitzSmoothing.prawitzComplexWeight u‖)
          (Set.Ioo (sc ua) (sc ub)) :=
        integrableOn_norm_prawitzComplexWeight (sc_pos hua_pos)
          (by rw [← sc_fpScale]; exact (sc_lt hub_lt).le)
      have hmono := setIntegral_mono_on hf_right
        (hint_K.mul_const (sc phiHi)) measurableSet_Ioo fun u hu ↦ by
        have hp := norm_charFun_pow_le_phiPowHi hint hmean hvar mode beta3? triples
          hnMin hn hτ_rel hτ_pos htau2 hbeta3 htriples hu.1.le hu.2.le
        rw [← hT_rel, show 2 * Real.pi / τ * u / Real.sqrt (n : ℝ) =
          2 * Real.pi * u / (τ * Real.sqrt (n : ℝ)) by ring]
        exact mul_le_mul_of_nonneg_left hp (norm_nonneg _)
      rw [integral_mul_const] at hmono
      exact hmono.trans ((mul_le_mul_of_nonneg_right
        (setIntegral_norm_prawitzComplexWeight_le_intKHi hua_pos hua_le hub_lt)
        (sc_nonneg phiHi)).trans (le_mulHi _ _))
    have hloop : sc (evalI2Loop mode beta3? tau2Hi triples u0S w N (k + 1)) =
        sc (evalI2Loop mode beta3? tau2Hi triples u0S w N k) +
        sc (mulHi (intKHi ua ub) (phiPowHi mode beta3? tau2Hi triples ua ub)) :=
      sc_add _ _
    rw [hloop]
    exact add_le_add (ih hk_le) hstep

end PaperLib.Probability.CentralLimitTheorem.BerryEsseen
