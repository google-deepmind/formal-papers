module

public import PaperLib.Analysis.BanachLocalTheory.Kahane
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Lower Weak Parallelogram Spaces, Bynum--Drew Inequality, and Rademacher `p`-Type

This module develops three interconnected topics in the geometry of Banach spaces:

1. **Lower `p`-weak parallelogram spaces (`p`-LWP(`C`), Cheng & Ross 2015):** A seminormed additive
   commutative group `X` is `p`-LWP(`C`) (`1 < p`, `0 < C`) if
   `‖x + y‖ ^ p + C * ‖x - y‖ ^ p ≤ 2 ^ (p - 1) * (‖x‖ ^ p + ‖y‖ ^ p)` for all `x, y : X`.
   Every `InnerProductSpaceable` normed group satisfies the exact parallelogram identity and is
   therefore `2`-LWP(`1`).
2. **Bynum--Drew inequality on `ℓ^p` (`1 < p < 2`, Bynum & Drew 1972):** For every index type `ι`,
   every scalar field `𝕜` with `[RCLike 𝕜]`, and `1 < p < 2`, every pair `x, y : lp _ (ofReal p)`
   satisfies `‖x + y‖ ^ 2 + (p - 1) * ‖x - y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)`. Consequently,
   `lp (fun _ : ι ↦ 𝕜) (ENNReal.ofReal p)` is `2`-LWP(`p - 1`).
3. **Rademacher `p`-type (`BanachSpace.HasRademacherTypeP`, Albiac & Kalton 2016, §6.2):** Defined
   via `(𝔼 ε, ‖∑ j, ε j • x j‖ ^ p) ^ (1 / p) ≤ C * (∑ j, ‖x j‖ ^ p) ^ (1 / p)`,
   with optimal constant `BanachSpace.rademacherTypePConst X p`. We establish nonnegativity, the
   sharp lower bound `1 ≤ rademacherTypePConst X p` for nontrivial spaces, the `n = 2` upper weak
   parallelogram bound, Rademacher `2`-type with constant `1` for inner product spaces (with exact
   witness `rademacherTypePConst ℝ 2 = 1`), and comparison with `TauCeti.HasType` via the
   Khintchine--Kahane moment bounds.

## Main declarations

- `BanachSpace.IsLowerWeakParallelogram`, `BanachSpace.isLowerWeakParallelogram_def`,
  `BanachSpace.isLowerWeakParallelogram_iff`,
  `BanachSpace.isLowerWeakParallelogram_two_one_of_innerProductSpaceable`: lower `p`-weak
  parallelogram spaces and the `2`-LWP(`1`) property of `InnerProductSpaceable` spaces.
- `lp.norm_add_sq_add_mul_norm_sub_sq_le`, `lp.isLowerWeakParallelogram_two_sub_one`: the
  Bynum--Drew inequality on `ℓ^p` (`1 < p < 2`) over `[RCLike 𝕜]` and its `2`-LWP(`p - 1`)
  consequence.
- `BanachSpace.HasRademacherTypeP`, `BanachSpace.hasRademacherTypeP_def`,
  `BanachSpace.hasRademacherTypeP_iff`, `BanachSpace.rademacherTypePConst`,
  `BanachSpace.rademacherTypePConst_def`, `BanachSpace.rademacherTypePConst_nonneg`,
  `BanachSpace.one_le_rademacherTypePConst`, `BanachSpace.rademacherTypePConst_spec`,
  `BanachSpace.rpow_add_rpow_le_two_mul_rademacherTypePConst_rpow`,
  `BanachSpace.hasRademacherTypeP_two_one_of_innerProductSpace`,
  `BanachSpace.hasRademacherTypeP_of_hasType`, `BanachSpace.rademacherTypePConst_real_two`:
  Rademacher `p`-type, its optimal constant, weak parallelogram specialization, Hilbert base
  case, and comparison with `TauCeti.HasType`.

## References

* K. Mahesh Krishna, *Nonlinear Maccone-Pati Uncertainty Principle*, arXiv:2402.08591 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset
open scoped BigOperators ENNReal NNReal

/-! ### Lower weak parallelogram spaces -/

namespace BanachSpace

/-- A seminormed additive commutative group `X` is a *lower `p`-weak parallelogram space with
constant `C`* (`p`-LWP(`C`)) if `0 < C`, `1 < p`, and
`‖x + y‖ ^ p + C * ‖x - y‖ ^ p ≤ 2 ^ (p - 1) * (‖x‖ ^ p + ‖y‖ ^ p)` for all `x, y : X`. -/
def IsLowerWeakParallelogram (X : Type*) [SeminormedAddCommGroup X] (p C : ℝ) : Prop :=
  0 < C ∧ 1 < p ∧ ∀ x y : X, ‖x + y‖ ^ p + C * ‖x - y‖ ^ p ≤ 2 ^ (p - 1) * (‖x‖ ^ p + ‖y‖ ^ p)

/-- Characterization of `BanachSpace.IsLowerWeakParallelogram`. -/
@[simp]
theorem isLowerWeakParallelogram_iff {X : Type*} [SeminormedAddCommGroup X] {p C : ℝ} :
    IsLowerWeakParallelogram X p C ↔
      0 < C ∧ 1 < p ∧
        ∀ x y : X, ‖x + y‖ ^ p + C * ‖x - y‖ ^ p ≤ 2 ^ (p - 1) * (‖x‖ ^ p + ‖y‖ ^ p) :=
  Iff.rfl

/-- Unfolding lemma for `BanachSpace.IsLowerWeakParallelogram`. -/
theorem isLowerWeakParallelogram_def (X : Type*) [SeminormedAddCommGroup X] (p C : ℝ) :
    IsLowerWeakParallelogram X p C =
      (0 < C ∧ 1 < p ∧
        ∀ x y : X, ‖x + y‖ ^ p + C * ‖x - y‖ ^ p ≤ 2 ^ (p - 1) * (‖x‖ ^ p + ‖y‖ ^ p)) :=
  propext isLowerWeakParallelogram_iff

/-- Every `InnerProductSpaceable` normed additive commutative group is a lower `2`-weak
parallelogram space with constant `1`. -/
theorem isLowerWeakParallelogram_two_one_of_innerProductSpaceable
    (X : Type*) [NormedAddCommGroup X] [InnerProductSpaceable X] :
    IsLowerWeakParallelogram X 2 1 := by
  refine ⟨zero_lt_one, one_lt_two, fun x y ↦ ?_⟩
  have hpar := InnerProductSpaceable.parallelogram_identity x y
  simp only [Real.rpow_two, sq, one_mul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  linarith

end BanachSpace

/-! ### Bynum--Drew inequality on `ℓ^p` (`1 < p < 2`) -/

section BynumDrew

private lemma rpow_weighted_concavity {q u v lam : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hl0 : 0 < lam) (hl1 : lam < 1) :
    lam * u ^ q + (1 - lam) * v ^ q ≤ (lam * u + (1 - lam) * v) ^ q := by
  have h1l : 0 < 1 - lam := sub_pos.2 hl1
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp only [Real.zero_rpow hq0.ne', mul_zero, zero_add, Real.mul_rpow h1l.le hv]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hv _)
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge h1l (sub_le_self 1 hl0.le) hq1
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · simp only [Real.zero_rpow hq0.ne', mul_zero, add_zero, Real.mul_rpow hl0.le hu_pos.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hu_pos.le _)
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hl0 hl1.le hq1
  rcases eq_or_lt_of_le hq1 with rfl | hq_lt
  · simp
  set w : ℝ := lam * u + (1 - lam) * v
  have hw_pos : 0 < w := by positivity
  have huw : (u / w) ^ q ≤ q * (u / w) + (1 - q) := by
    have h := Real.geom_mean_le_arith_mean2_weighted hq0.le (sub_nonneg.2 hq1)
      (div_nonneg hu_pos.le hw_pos.le) zero_le_one (add_sub_cancel q 1)
    simpa [Real.one_rpow, mul_one] using h
  have hvw : (v / w) ^ q ≤ q * (v / w) + (1 - q) := by
    have h := Real.geom_mean_le_arith_mean2_weighted hq0.le (sub_nonneg.2 hq1)
      (div_nonneg hv_pos.le hw_pos.le) zero_le_one (add_sub_cancel q 1)
    simpa [Real.one_rpow, mul_one] using h
  have hcomb : lam * (u / w) ^ q + (1 - lam) * (v / w) ^ q ≤ 1 := by
    calc lam * (u / w) ^ q + (1 - lam) * (v / w) ^ q
        ≤ lam * (q * (u / w) + (1 - q)) + (1 - lam) * (q * (v / w) + (1 - q)) := by gcongr
      _ = q * ((lam * u + (1 - lam) * v) / w) + (1 - q) := by ring
      _ = 1 := by simp [w, div_self hw_pos.ne']
  rw [Real.div_rpow hu_pos.le hw_pos.le, Real.div_rpow hv_pos.le hw_pos.le] at hcomb
  have hmul := mul_le_mul_of_nonneg_right hcomb (Real.rpow_nonneg hw_pos.le q)
  have hwr : w ^ q ≠ 0 := (Real.rpow_pos_of_pos hw_pos q).ne'
  calc lam * u ^ q + (1 - lam) * v ^ q
      = (lam * (u ^ q / w ^ q) + (1 - lam) * (v ^ q / w ^ q)) * w ^ q := by
          field_simp [hwr]
    _ ≤ 1 * w ^ q := hmul
    _ = w ^ q := one_mul _

private lemma finset_reverse_minkowski {ι : Type*} (s : Finset ι) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q ≤ 1) {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) :
    (∑ i ∈ s, f i ^ q) ^ (1 / q) + (∑ i ∈ s, g i ^ q) ^ (1 / q) ≤
      (∑ i ∈ s, (f i + g i) ^ q) ^ (1 / q) := by
  set A : ℝ := (∑ i ∈ s, f i ^ q) ^ (1 / q)
  set B : ℝ := (∑ i ∈ s, g i ^ q) ^ (1 / q)
  have hA0 : 0 ≤ A := Real.rpow_nonneg (sum_nonneg fun i hi ↦ Real.rpow_nonneg (hf i hi) q) _
  have hB0 : 0 ≤ B := Real.rpow_nonneg (sum_nonneg fun i hi ↦ Real.rpow_nonneg (hg i hi) q) _
  have hAq : A ^ q = ∑ i ∈ s, f i ^ q := by
    rw [← Real.rpow_mul (sum_nonneg fun i hi ↦ Real.rpow_nonneg (hf i hi) q),
      one_div_mul_cancel hq0.ne', Real.rpow_one]
  have hBq : B ^ q = ∑ i ∈ s, g i ^ q := by
    rw [← Real.rpow_mul (sum_nonneg fun i hi ↦ Real.rpow_nonneg (hg i hi) q),
      one_div_mul_cancel hq0.ne', Real.rpow_one]
  rcases eq_or_lt_of_le hA0 with hA_eq | hA_pos
  · have hf0 : ∀ i ∈ s, f i = 0 := by
      have hsum0 : ∑ i ∈ s, f i ^ q = 0 := by rw [← hAq, ← hA_eq, Real.zero_rpow hq0.ne']
      rw [sum_eq_zero_iff_of_nonneg fun i hi ↦ Real.rpow_nonneg (hf i hi) q] at hsum0
      intro i hi
      exact (Real.rpow_eq_zero (hf i hi) hq0.ne').1 (hsum0 i hi)
    rw [← hA_eq, zero_add]
    refine le_of_eq ?_
    dsimp only [B]
    congr 1
    exact sum_congr rfl fun i hi ↦ by rw [hf0 i hi, zero_add]
  rcases eq_or_lt_of_le hB0 with hB_eq | hB_pos
  · have hg0 : ∀ i ∈ s, g i = 0 := by
      have hsum0 : ∑ i ∈ s, g i ^ q = 0 := by rw [← hBq, ← hB_eq, Real.zero_rpow hq0.ne']
      rw [sum_eq_zero_iff_of_nonneg fun i hi ↦ Real.rpow_nonneg (hg i hi) q] at hsum0
      intro i hi
      exact (Real.rpow_eq_zero (hg i hi) hq0.ne').1 (hsum0 i hi)
    rw [← hB_eq, add_zero]
    refine le_of_eq ?_
    dsimp only [A]
    congr 1
    exact sum_congr rfl fun i hi ↦ by rw [hg0 i hi, add_zero]
  set S : ℝ := A + B
  have hS_pos : 0 < S := add_pos hA_pos hB_pos
  set lam : ℝ := A / S
  have hl0 : 0 < lam := div_pos hA_pos hS_pos
  have h1l_eq : 1 - lam = B / S := by
    rw [sub_div' hS_pos.ne', one_mul]
    simp [S]
  have hl1 : lam < 1 := by
    rw [← sub_pos, h1l_eq]
    exact div_pos hB_pos hS_pos
  have hterm : ∀ i ∈ s,
      lam * (f i / A) ^ q + (1 - lam) * (g i / B) ^ q ≤ ((f i + g i) / S) ^ q := by
    intro i hi
    have hconc := rpow_weighted_concavity hq0 hq1 (div_nonneg (hf i hi) hA_pos.le)
      (div_nonneg (hg i hi) hB_pos.le) hl0 hl1
    have hlin : lam * (f i / A) + (1 - lam) * (g i / B) = (f i + g i) / S := by
      rw [h1l_eq]
      simp only [lam]
      field_simp [hA_pos.ne', hB_pos.ne', hS_pos.ne']
    rwa [hlin] at hconc
  have hsum := sum_le_sum hterm
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
  have hdiv_f : ∑ i ∈ s, (f i / A) ^ q = (∑ i ∈ s, f i ^ q) / A ^ q := by
    rw [sum_div]
    exact sum_congr rfl fun i hi ↦ Real.div_rpow (hf i hi) hA_pos.le q
  have hdiv_g : ∑ i ∈ s, (g i / B) ^ q = (∑ i ∈ s, g i ^ q) / B ^ q := by
    rw [sum_div]
    exact sum_congr rfl fun i hi ↦ Real.div_rpow (hg i hi) hB_pos.le q
  have hdiv_fg : ∑ i ∈ s, ((f i + g i) / S) ^ q = (∑ i ∈ s, (f i + g i) ^ q) / S ^ q := by
    rw [sum_div]
    exact sum_congr rfl fun i hi ↦ Real.div_rpow (add_nonneg (hf i hi) (hg i hi)) hS_pos.le q
  rw [hdiv_f, hdiv_g, hdiv_fg, ← hAq, ← hBq, div_self (Real.rpow_pos_of_pos hA_pos q).ne',
    div_self (Real.rpow_pos_of_pos hB_pos q).ne', mul_one, mul_one,
    add_sub_cancel] at hsum
  have hSq_le : S ^ q ≤ ∑ i ∈ s, (f i + g i) ^ q :=
    (one_le_div (Real.rpow_pos_of_pos hS_pos q)).1 hsum
  calc A + B = S := rfl
    _ = (S ^ q) ^ (1 / q) := by
          rw [← Real.rpow_mul hS_pos.le, mul_one_div_cancel hq0.ne', Real.rpow_one]
    _ ≤ (∑ i ∈ s, (f i + g i) ^ q) ^ (1 / q) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hS_pos.le q) hSq_le (one_div_nonneg.2 hq0.le)

private lemma rclike_bynum_drew_coord {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} (hp2 : p < 2) (u v : 𝕜) :
    ‖u + v‖ ^ 2 + (p - 1) * ‖u - v‖ ^ 2 ≤
      p * (‖u‖ ^ 2 + ‖v‖ ^ 2) + 2 * (2 - p) * ‖u‖ * ‖v‖ := by
  have hadd : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * RCLike.re (inner 𝕜 u v) + ‖v‖ ^ 2 := by
    simpa [pow_two] using norm_add_sq (𝕜 := 𝕜) u v
  have hsub : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * RCLike.re (inner 𝕜 u v) + ‖v‖ ^ 2 := by
    simpa [pow_two] using norm_sub_sq (𝕜 := 𝕜) u v
  have hid : ‖u + v‖ ^ 2 + (p - 1) * ‖u - v‖ ^ 2 =
      p * (‖u‖ ^ 2 + ‖v‖ ^ 2) + 2 * (2 - p) * RCLike.re (inner 𝕜 u v) := by
    rw [hadd, hsub]
    ring
  rw [hid]
  have hcs : RCLike.re (inner 𝕜 u v) ≤ ‖u‖ * ‖v‖ := re_inner_le_norm u v
  have h2p : 0 ≤ 2 * (2 - p) := by linarith
  nlinarith

private noncomputable def bdKernel (p u v : ℝ) : ℝ :=
  (p * (u ^ (2 / p) + v ^ (2 / p)) + 2 * (2 - p) * (u ^ (1 / p) * v ^ (1 / p))) ^ (p / 2)

private noncomputable def bdProfile (r t : ℝ) : ℝ :=
  (2 / r) ^ (1 / r) *
    (t ^ r + (1 - t) ^ r + 2 * (r - 1) * (t ^ (r / 2) * (1 - t) ^ (r / 2))) ^ (1 / r)

private lemma concaveOn_bdProfile {r : ℝ} (hr1 : 1 < r) (hr2 : r < 2) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (bdProfile r) := by
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hr2_pos : 0 < r / 2 := half_pos hr0
  set c₀ : ℝ := (2 / r) ^ (1 / r)
  have hc₀ : 0 < c₀ := Real.rpow_pos_of_pos (div_pos two_pos hr0) _
  let h : ℝ → ℝ := fun t ↦
    t ^ r + (1 - t) ^ r + 2 * (r - 1) * (t ^ (r / 2) * (1 - t) ^ (r / 2))
  let h₁ : ℝ → ℝ := fun t ↦
    r * t ^ (r - 1) - r * (1 - t) ^ (r - 1) +
      r * (r - 1) * (t ^ (r / 2 - 1) * (1 - t) ^ (r / 2)) -
      r * (r - 1) * (t ^ (r / 2) * (1 - t) ^ (r / 2 - 1))
  let h₂ : ℝ → ℝ := fun t ↦
    r * (r - 1) * t ^ (r - 2) + r * (r - 1) * (1 - t) ^ (r - 2) +
      r * (r - 1) * ((r / 2 - 1) * (t ^ (r / 2 - 2) * (1 - t) ^ (r / 2)) -
        r * (t ^ (r / 2 - 1) * (1 - t) ^ (r / 2 - 1)) +
        (r / 2 - 1) * (t ^ (r / 2) * (1 - t) ^ (r / 2 - 2)))
  let g₁ : ℝ → ℝ := fun t ↦ c₀ * ((1 / r) * h t ^ (1 / r - 1) * h₁ t)
  let g₂ : ℝ → ℝ := fun t ↦
    c₀ * ((1 / r) * ((1 / r - 1) * h t ^ (1 / r - 2) * h₁ t ^ 2 + h t ^ (1 / r - 1) * h₂ t))
  have hh_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < h t := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
    have hcross : 0 ≤ 2 * (r - 1) * (t ^ (r / 2) * (1 - t) ^ (r / 2)) := by
      have : 0 < r - 1 := sub_pos.2 hr1
      positivity
    have hsum_pos : 0 < t ^ r + (1 - t) ^ r := by
      rcases lt_or_ge t (1 / 2) with hlt | hge
      · exact add_pos_of_nonneg_of_pos (Real.rpow_nonneg ht0 r)
          (Real.rpow_pos_of_pos (by linarith) r)
      · exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (by linarith) r)
          (Real.rpow_nonneg ht1 r)
    linarith
  have hh_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt h (h₁ t) t := by
    intro t ht
    have ht0 : t ≠ 0 := ht.1.ne'
    have ht1 : 1 - t ≠ 0 := (sub_pos.2 ht.2).ne'
    have h1s : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ r) (r * t ^ (r - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht0)
    have hd2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ r) (-r * (1 - t) ^ (r - 1)) t := by
      have hcomp := (Real.hasDerivAt_rpow_const (p := r) (Or.inl ht1)).comp t h1s
      convert hcomp using 1
      · ext; rfl
      · ring
    have hd3a : HasDerivAt (fun s : ℝ ↦ s ^ (r / 2)) ((r / 2) * t ^ (r / 2 - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht0)
    have hd3b : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ (r / 2))
        (-(r / 2) * (1 - t) ^ (r / 2 - 1)) t := by
      have hcomp := (Real.hasDerivAt_rpow_const (p := r / 2) (Or.inl ht1)).comp t h1s
      convert hcomp using 1
      · ext; rfl
      · ring
    have hd3 := (hd3a.mul hd3b).const_mul (2 * (r - 1))
    convert (hd1.add hd2).add hd3 using 1
    simp only [h₁]
    ring
  have hh₁_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt h₁ (h₂ t) t := by
    intro t ht
    have ht0 : t ≠ 0 := ht.1.ne'
    have ht1 : 1 - t ≠ 0 := (sub_pos.2 ht.2).ne'
    have hd1 : HasDerivAt (fun s : ℝ ↦ r * s ^ (r - 1))
        (r * ((r - 1) * t ^ (r - 1 - 1))) t :=
      (Real.hasDerivAt_rpow_const (Or.inl ht0)).const_mul r
    have hd2 : HasDerivAt (fun s : ℝ ↦ r * (1 - s) ^ (r - 1))
        (r * ((r - 1) * (1 - t) ^ (r - 1 - 1) * (-1))) t :=
      ((Real.hasDerivAt_rpow_const (p := r - 1) (Or.inl ht1)).comp t
        ((hasDerivAt_id t).const_sub 1)).const_mul r
    have hda1 : HasDerivAt (fun s : ℝ ↦ s ^ (r / 2 - 1))
        ((r / 2 - 1) * t ^ (r / 2 - 1 - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht0)
    have hdb1 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ (r / 2))
        ((r / 2) * (1 - t) ^ (r / 2 - 1) * (-1)) t :=
      (Real.hasDerivAt_rpow_const (p := r / 2) (Or.inl ht1)).comp t
        ((hasDerivAt_id t).const_sub 1)
    have hd3 := (hda1.mul hdb1).const_mul (r * (r - 1))
    have hda2 : HasDerivAt (fun s : ℝ ↦ s ^ (r / 2)) ((r / 2) * t ^ (r / 2 - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht0)
    have hdb2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ (r / 2 - 1))
        ((r / 2 - 1) * (1 - t) ^ (r / 2 - 1 - 1) * (-1)) t :=
      (Real.hasDerivAt_rpow_const (p := r / 2 - 1) (Or.inl ht1)).comp t
        ((hasDerivAt_id t).const_sub 1)
    have hd4 := (hda2.mul hdb2).const_mul (r * (r - 1))
    convert ((hd1.sub hd2).add hd3).sub hd4 using 1
    simp only [h₂, show r - 1 - 1 = r - 2 by ring, show r / 2 - 1 - 1 = r / 2 - 2 by ring]
    ring
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (bdProfile r) (g₁ t) t := by
    intro t ht
    have hht : h t ≠ 0 := (hh_pos t (Set.Ioo_subset_Icc_self ht)).ne'
    have hpow := (Real.hasDerivAt_rpow_const (p := 1 / r) (Or.inl hht)).comp t (hh_deriv t ht)
    convert hpow.const_mul c₀ using 1
    rfl
  have hg₁_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g₁ (g₂ t) t := by
    intro t ht
    have hht : h t ≠ 0 := (hh_pos t (Set.Ioo_subset_Icc_self ht)).ne'
    have hpow := (Real.hasDerivAt_rpow_const (p := 1 / r - 1) (Or.inl hht)).comp t (hh_deriv t ht)
    have hprod := (hpow.const_mul (1 / r)).mul (hh₁_deriv t ht)
    convert hprod.const_mul c₀ using 1
    · ext; dsimp only [g₁, Pi.mul_apply, Function.comp_apply]
    · dsimp only [g₂, Function.comp_apply]
      rw [show 1 / r - 1 - 1 = 1 / r - 2 by ring]
      ring
  have hcont : ContinuousOn (bdProfile r) (Set.Icc 0 1) := by
    have hh_cont : ContinuousOn h (Set.Icc 0 1) := by
      refine ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr hr0.le).add
        ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hr0.le)).add ?_
      refine continuousOn_const.mul ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr hr2_pos.le).mul
        ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hr2_pos.le))
    exact continuousOn_const.mul (hh_cont.rpow_const fun t ht ↦ Or.inl (hh_pos t ht).ne')
  have hd_on : DifferentiableOn ℝ (bdProfile r) (interior (Set.Icc 0 1)) := by
    rw [interior_Icc]
    exact fun t ht ↦ (hg_deriv t ht).differentiableAt.differentiableWithinAt
  have hd2_on : DifferentiableOn ℝ (deriv (bdProfile r)) (interior (Set.Icc 0 1)) := by
    rw [interior_Icc]
    have heq : Set.EqOn (deriv (bdProfile r)) g₁ (Set.Ioo 0 1) :=
      fun t ht ↦ (hg_deriv t ht).deriv
    have hdiff : DifferentiableOn ℝ g₁ (Set.Ioo 0 1) :=
      fun t ht ↦ (hg₁_deriv t ht).differentiableAt.differentiableWithinAt
    exact hdiff.congr heq
  have hd2_le : ∀ t ∈ interior (Set.Icc 0 1), deriv^[2] (bdProfile r) t ≤ 0 := by
    rw [interior_Icc]
    intro t ht
    have heq : Set.EqOn (deriv (bdProfile r)) g₁ (Set.Ioo 0 1) :=
      fun s hs ↦ (hg_deriv s hs).deriv
    have hderiv2 : deriv^[2] (bdProfile r) t = g₂ t := by
      change deriv (deriv (bdProfile r)) t = g₂ t
      rw [(heq.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2)).deriv_eq]
      exact (hg₁_deriv t ht).deriv
    rw [hderiv2]
    set u : ℝ := t
    set w : ℝ := 1 - t
    have hu_pos : 0 < u := ht.1
    have hw_pos : 0 < w := sub_pos.2 ht.2
    set x : ℝ := u ^ (r / 2)
    set y : ℝ := w ^ (r / 2)
    have hx_pos : 0 < x := Real.rpow_pos_of_pos hu_pos _
    have hy_pos : 0 < y := Real.rpow_pos_of_pos hw_pos _
    have hx2 : u ^ r = x ^ 2 := by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hu_pos.le]; norm_num
    have hy2 : w ^ r = y ^ 2 := by
      rw [← Real.rpow_natCast y 2, ← Real.rpow_mul hw_pos.le]; norm_num
    have hur1 : u ^ (r - 1) = x ^ 2 / u := by
      rw [← hx2, Real.rpow_sub hu_pos, Real.rpow_one]
    have hwr1 : w ^ (r - 1) = y ^ 2 / w := by
      rw [← hy2, Real.rpow_sub hw_pos, Real.rpow_one]
    have hur2 : u ^ (r - 2) = x ^ 2 / u ^ 2 := by
      rw [← hx2, Real.rpow_sub hu_pos, Real.rpow_two]
    have hwr2 : w ^ (r - 2) = y ^ 2 / w ^ 2 := by
      rw [← hy2, Real.rpow_sub hw_pos, Real.rpow_two]
    have hurh1 : u ^ (r / 2 - 1) = x / u := by
      rw [Real.rpow_sub hu_pos, Real.rpow_one]
    have hwrh1 : w ^ (r / 2 - 1) = y / w := by
      rw [Real.rpow_sub hw_pos, Real.rpow_one]
    have hurh2 : u ^ (r / 2 - 2) = x / u ^ 2 := by
      rw [Real.rpow_sub hu_pos, Real.rpow_two]
    have hwrh2 : w ^ (r / 2 - 2) = y / w ^ 2 := by
      rw [Real.rpow_sub hw_pos, Real.rpow_two]
    set N₁ : ℝ := w * x ^ 2 - u * y ^ 2 + (r - 1) * (w - u) * x * y
    set N₂ : ℝ := w ^ 2 * x ^ 2 + u ^ 2 * y ^ 2 +
      ((r / 2 - 1) * (u ^ 2 + w ^ 2) - r * u * w) * x * y
    have hh_eq : h t = x ^ 2 + y ^ 2 + 2 * (r - 1) * x * y := by
      dsimp only [h]
      change u ^ r + w ^ r + 2 * (r - 1) * (x * y) = _
      rw [hx2, hy2]
      ring
    have hh₁_eq : h₁ t = r * N₁ / (u * w) := by
      dsimp only [h₁]
      change r * u ^ (r - 1) - r * w ^ (r - 1) +
        r * (r - 1) * (u ^ (r / 2 - 1) * w ^ (r / 2)) -
        r * (r - 1) * (u ^ (r / 2) * w ^ (r / 2 - 1)) = _
      rw [hur1, hwr1, hurh1, hwrh1]
      dsimp only [N₁]
      field_simp [hu_pos.ne', hw_pos.ne']
      ring
    have hh₂_eq : h₂ t = r * (r - 1) * N₂ / (u ^ 2 * w ^ 2) := by
      dsimp only [h₂]
      change r * (r - 1) * u ^ (r - 2) + r * (r - 1) * w ^ (r - 2) +
        r * (r - 1) * ((r / 2 - 1) * (u ^ (r / 2 - 2) * w ^ (r / 2)) -
          r * (u ^ (r / 2 - 1) * w ^ (r / 2 - 1)) +
          (r / 2 - 1) * (u ^ (r / 2) * w ^ (r / 2 - 2))) = _
      rw [hur2, hwr2, hurh2, hwrh2, hurh1, hwrh1]
      dsimp only [N₂]
      field_simp [hu_pos.ne', hw_pos.ne']
      ring
    have hnum : h t * N₂ - N₁ ^ 2 = -(1 - r / 2) * x * y * (x - y) ^ 2 := by
      rw [hh_eq]
      have huw : u + w = 1 := by simp [u, w]
      calc (x ^ 2 + y ^ 2 + 2 * (r - 1) * x * y) * N₂ - N₁ ^ 2
          = (x ^ 2 + y ^ 2 + 2 * (r - 1) * x * y) * N₂ - N₁ ^ 2 -
              ((r / 2 - 1) * (x ^ 3 * y + x * y ^ 3) + (2 - r) * x ^ 2 * y ^ 2) *
                ((u + w) ^ 2 - 1) := by rw [huw]; ring
        _ = -(1 - r / 2) * x * y * (x - y) ^ 2 := by dsimp only [N₁, N₂]; ring
    have hbrack :
        (1 / r - 1) * h t ^ (1 / r - 2) * h₁ t ^ 2 + h t ^ (1 / r - 1) * h₂ t =
          h t ^ (1 / r - 2) * (r * (r - 1) / (u ^ 2 * w ^ 2)) *
            (-(1 - r / 2) * x * y * (x - y) ^ 2) := by
      have hht_pos : 0 < h t := hh_pos t (Set.Ioo_subset_Icc_self ht)
      have hh_split : h t ^ (1 / r - 1) = h t ^ (1 / r - 2) * h t := by
        rw [show 1 / r - 1 = (1 / r - 2) + 1 by ring, Real.rpow_add hht_pos, Real.rpow_one]
      rw [hh_split, hh₁_eq, hh₂_eq, ← hnum]
      field_simp [hr0.ne', hu_pos.ne', hw_pos.ne']
      ring
    dsimp only [g₂]
    rw [hbrack]
    have hht_pos : 0 < h t := hh_pos t (Set.Ioo_subset_Icc_self ht)
    have hfactor_pos : 0 < c₀ * (1 / r) *
        (h t ^ (1 / r - 2) * (r * (r - 1) / (u ^ 2 * w ^ 2))) := by
      have : 0 < r - 1 := sub_pos.2 hr1
      positivity
    have hxy : 0 ≤ x * y * (x - y) ^ 2 :=
      mul_nonneg (mul_nonneg hx_pos.le hy_pos.le) (sq_nonneg (x - y))
    have h1r2 : 0 ≤ 1 - r / 2 := by linarith
    have hnonpos : -(1 - r / 2) * x * y * (x - y) ^ 2 ≤ 0 := by
      have heq : -(1 - r / 2) * x * y * (x - y) ^ 2 =
          -((1 - r / 2) * (x * y * (x - y) ^ 2)) := by ring
      rw [heq]
      exact neg_nonpos.2 (mul_nonneg h1r2 hxy)
    calc c₀ * (1 / r * (h t ^ (1 / r - 2) * (r * (r - 1) / (u ^ 2 * w ^ 2)) *
            (-(1 - r / 2) * x * y * (x - y) ^ 2)))
        = (c₀ * (1 / r) * (h t ^ (1 / r - 2) * (r * (r - 1) / (u ^ 2 * w ^ 2)))) *
            (-(1 - r / 2) * x * y * (x - y) ^ 2) := by ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hfactor_pos.le hnonpos
  exact concaveOn_of_deriv2_nonpos (convex_Icc 0 1) hcont hd_on hd2_on hd2_le

private lemma bdKernel_zero_zero {p : ℝ} (hp1 : 1 < p) : bdKernel p 0 0 = 0 := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have h1p : (0 : ℝ) ^ p⁻¹ = 0 := Real.zero_rpow (inv_ne_zero hp0.ne')
  have h2p : (0 : ℝ) ^ (2 / p) = 0 := Real.zero_rpow (div_pos two_pos hp0).ne'
  simp [bdKernel, h1p, h2p, Real.zero_rpow (half_pos hp0).ne']

private lemma bdKernel_smul {p s u v : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hs : 0 ≤ s) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    bdKernel p (s * u) (s * v) = s * bdKernel p u v := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp [bdKernel_zero_zero hp1]
  simp only [bdKernel, Real.mul_rpow hs hu, Real.mul_rpow hs hv]
  have h1 : s ^ (1 / p) * u ^ (1 / p) * (s ^ (1 / p) * v ^ (1 / p)) =
      s ^ (2 / p) * (u ^ (1 / p) * v ^ (1 / p)) := by
    calc s ^ (1 / p) * u ^ (1 / p) * (s ^ (1 / p) * v ^ (1 / p))
        = (s ^ (1 / p) * s ^ (1 / p)) * (u ^ (1 / p) * v ^ (1 / p)) := by ring
      _ = s ^ (1 / p + 1 / p) * (u ^ (1 / p) * v ^ (1 / p)) := by
          rw [← Real.rpow_add hs_pos]
      _ = s ^ (2 / p) * (u ^ (1 / p) * v ^ (1 / p)) := by ring_nf
  rw [h1]
  have h2 : p * (s ^ (2 / p) * u ^ (2 / p) + s ^ (2 / p) * v ^ (2 / p)) +
      2 * (2 - p) * (s ^ (2 / p) * (u ^ (1 / p) * v ^ (1 / p))) =
      s ^ (2 / p) * (p * (u ^ (2 / p) + v ^ (2 / p)) +
        2 * (2 - p) * (u ^ (1 / p) * v ^ (1 / p))) := by ring
  rw [h2, Real.mul_rpow (Real.rpow_nonneg hs _)
    (by
      have : 0 ≤ 2 - p := sub_nonneg.2 hp2.le
      positivity)]
  rw [← Real.rpow_mul hs, div_mul_div_cancel₀ hp0.ne', div_self two_ne_zero, Real.rpow_one]

private lemma bdKernel_eq_bdProfile {p t : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    bdKernel p t (1 - t) = bdProfile (2 / p) t := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  set r : ℝ := 2 / p
  have hr0 : 0 < r := div_pos two_pos hp0
  have hpr : 2 / r = p := by simp [r]
  have h1r : 1 / r = p / 2 := by simp [r]
  have hr2 : r / 2 = 1 / p := by simp only [r, div_div]; ring
  have h2r : 2 * (r - 1) = 2 * (2 - p) / p := by
    simp only [r]
    field_simp [hp0.ne']
  have hsum_nonneg : 0 ≤ t ^ r + (1 - t) ^ r +
      2 * (r - 1) * (t ^ (r / 2) * (1 - t) ^ (r / 2)) := by
    have : 0 ≤ 1 - t := sub_nonneg.2 ht1
    have : 0 ≤ r - 1 := sub_nonneg.2 ((one_le_div hp0).2 hp2.le)
    positivity
  simp only [bdKernel, bdProfile, hpr, h1r]
  rw [← Real.mul_rpow hp0.le hsum_nonneg]
  congr 1
  simp only [r] at hr2 h2r ⊢
  rw [hr2, h2r]
  field_simp [hp0.ne']

private lemma bdKernel_add_le {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    {u₁ v₁ u₂ v₂ : ℝ} (hu₁ : 0 ≤ u₁) (hv₁ : 0 ≤ v₁) (hu₂ : 0 ≤ u₂) (hv₂ : 0 ≤ v₂) :
    bdKernel p u₁ v₁ + bdKernel p u₂ v₂ ≤ bdKernel p (u₁ + u₂) (v₁ + v₂) := by
  set S₁ : ℝ := u₁ + v₁
  set S₂ : ℝ := u₂ + v₂
  have hS₁ : 0 ≤ S₁ := add_nonneg hu₁ hv₁
  have hS₂ : 0 ≤ S₂ := add_nonneg hu₂ hv₂
  rcases eq_or_lt_of_le hS₁ with hS₁0 | hS₁_pos
  · have hu₁0 : u₁ = 0 := by linarith
    have hv₁0 : v₁ = 0 := by linarith
    simp [hu₁0, hv₁0, bdKernel_zero_zero hp1]
  rcases eq_or_lt_of_le hS₂ with hS₂0 | hS₂_pos
  · have hu₂0 : u₂ = 0 := by linarith
    have hv₂0 : v₂ = 0 := by linarith
    simp [hu₂0, hv₂0, bdKernel_zero_zero hp1]
  set S : ℝ := S₁ + S₂
  have hS_pos : 0 < S := add_pos hS₁_pos hS₂_pos
  set r : ℝ := 2 / p
  have hr1 : 1 < r := (one_lt_div (zero_lt_one.trans hp1)).2 hp2
  have hr2 : r < 2 := (div_lt_iff₀ (zero_lt_one.trans hp1)).2 (by linarith)
  have hconc := concaveOn_bdProfile hr1 hr2
  set t₁ : ℝ := u₁ / S₁
  set t₂ : ℝ := u₂ / S₂
  have ht₁_mem : t₁ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hu₁ hS₁_pos.le, (div_le_one hS₁_pos).2 (by simp [S₁, hv₁])⟩
  have ht₂_mem : t₂ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hu₂ hS₂_pos.le, (div_le_one hS₂_pos).2 (by simp [S₂, hv₂])⟩
  set a : ℝ := S₁ / S
  set b : ℝ := S₂ / S
  have ha0 : 0 ≤ a := div_nonneg hS₁_pos.le hS_pos.le
  have hb0 : 0 ≤ b := div_nonneg hS₂_pos.le hS_pos.le
  have hab : a + b = 1 := by simp [a, b, S, ← add_div, div_self hS_pos.ne']
  have hmid : a • t₁ + b • t₂ = (u₁ + u₂) / S := by
    simp only [smul_eq_mul, a, b, t₁, t₂]
    field_simp [hS₁_pos.ne', hS₂_pos.ne', hS_pos.ne']
  have h1t₁ : 1 - t₁ = v₁ / S₁ := by
    rw [sub_div' hS₁_pos.ne', one_mul]; simp [S₁]
  have h1t₂ : 1 - t₂ = v₂ / S₂ := by
    rw [sub_div' hS₂_pos.ne', one_mul]; simp [S₂]
  have h1mid : 1 - (u₁ + u₂) / S = (v₁ + v₂) / S := by
    rw [sub_div' hS_pos.ne', one_mul]; simp [S, S₁, S₂]; ring
  have hk₁ : bdKernel p u₁ v₁ = S₁ * bdProfile r t₁ := by
    have heq : bdKernel p u₁ v₁ = bdKernel p (S₁ * t₁) (S₁ * (1 - t₁)) := by
      rw [h1t₁]
      simp [t₁, mul_div_cancel₀ _ hS₁_pos.ne']
    rw [heq, bdKernel_smul hp1 hp2 hS₁_pos.le ht₁_mem.1 (sub_nonneg.2 ht₁_mem.2),
      bdKernel_eq_bdProfile hp1 hp2 ht₁_mem.1 ht₁_mem.2]
  have hk₂ : bdKernel p u₂ v₂ = S₂ * bdProfile r t₂ := by
    have heq : bdKernel p u₂ v₂ = bdKernel p (S₂ * t₂) (S₂ * (1 - t₂)) := by
      rw [h1t₂]
      simp [t₂, mul_div_cancel₀ _ hS₂_pos.ne']
    rw [heq, bdKernel_smul hp1 hp2 hS₂_pos.le ht₂_mem.1 (sub_nonneg.2 ht₂_mem.2),
      bdKernel_eq_bdProfile hp1 hp2 ht₂_mem.1 ht₂_mem.2]
  have hmid_mem : (u₁ + u₂) / S ∈ Set.Icc (0 : ℝ) 1 := by
    rw [← hmid]
    exact (convex_Icc 0 1) ht₁_mem ht₂_mem ha0 hb0 hab
  have hk12 : bdKernel p (u₁ + u₂) (v₁ + v₂) = S * bdProfile r ((u₁ + u₂) / S) := by
    have heq : bdKernel p (u₁ + u₂) (v₁ + v₂) =
        bdKernel p (S * ((u₁ + u₂) / S)) (S * (1 - (u₁ + u₂) / S)) := by
      rw [h1mid]
      simp [mul_div_cancel₀ _ hS_pos.ne']
    rw [heq, bdKernel_smul hp1 hp2 hS_pos.le hmid_mem.1 (sub_nonneg.2 hmid_mem.2),
      bdKernel_eq_bdProfile hp1 hp2 hmid_mem.1 hmid_mem.2]
  have hineq := hconc.2 ht₁_mem ht₂_mem ha0 hb0 hab
  rw [hmid] at hineq
  have hmul := mul_le_mul_of_nonneg_left hineq hS_pos.le
  rw [hk₁, hk₂, hk12]
  calc S₁ * bdProfile r t₁ + S₂ * bdProfile r t₂
      = S * (a • bdProfile r t₁ + b • bdProfile r t₂) := by
          simp only [smul_eq_mul, a, b]
          field_simp [hS_pos.ne']
    _ ≤ S * bdProfile r ((u₁ + u₂) / S) := hmul

private lemma sum_bdKernel_le {ι : Type*} (s : Finset ι) {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    {u v : ι → ℝ} (hu : ∀ i ∈ s, 0 ≤ u i) (hv : ∀ i ∈ s, 0 ≤ v i) :
    ∑ i ∈ s, bdKernel p (u i) (v i) ≤ bdKernel p (∑ i ∈ s, u i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bdKernel_zero_zero hp1]
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, sum_insert ha, add_comm (bdKernel p (u a) (v a)),
      add_comm (u a), add_comm (v a)]
    have hua := hu a (mem_insert_self a s)
    have hva := hv a (mem_insert_self a s)
    have hus := fun i hi ↦ hu i (mem_insert_of_mem hi)
    have hvs := fun i hi ↦ hv i (mem_insert_of_mem hi)
    exact (add_le_add_left (ih hus hvs) _).trans
      (bdKernel_add_le hp1 hp2 (sum_nonneg hus) (sum_nonneg hvs) hua hva)

private lemma bdKernel_rpow_two_div_le {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) :
    bdKernel p U V ^ (2 / p) ≤ 2 * (U ^ (2 / p) + V ^ (2 / p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hinner : 0 ≤ p * (U ^ (2 / p) + V ^ (2 / p)) +
      2 * (2 - p) * (U ^ (1 / p) * V ^ (1 / p)) := by
    have : 0 ≤ 2 - p := sub_nonneg.2 hp2.le
    positivity
  have hpow : bdKernel p U V ^ (2 / p) =
      p * (U ^ (2 / p) + V ^ (2 / p)) + 2 * (2 - p) * (U ^ (1 / p) * V ^ (1 / p)) := by
    rw [bdKernel, ← Real.rpow_mul hinner, div_mul_div_cancel₀ two_ne_zero, div_self hp0.ne',
      Real.rpow_one]
  rw [hpow]
  have hsq : U ^ (2 / p) = (U ^ (1 / p)) ^ 2 := by
    rw [← Real.rpow_natCast (U ^ (1 / p)) 2, ← Real.rpow_mul hU]; ring_nf
  have hsqV : V ^ (2 / p) = (V ^ (1 / p)) ^ 2 := by
    rw [← Real.rpow_natCast (V ^ (1 / p)) 2, ← Real.rpow_mul hV]; ring_nf
  rw [hsq, hsqV]
  nlinarith [sq_nonneg (U ^ (1 / p) - V ^ (1 / p))]

namespace lp

/-- **Bynum--Drew inequality (`1 < p < 2`).** For every index type `ι`, every scalar field `𝕜`
with `[RCLike 𝕜]`, and `1 < p < 2`, every pair `x, y : lp (fun _ : ι ↦ 𝕜) (ENNReal.ofReal p)`
satisfies `‖x + y‖ ^ 2 + (p - 1) * ‖x - y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)`. -/
theorem norm_add_sq_add_mul_norm_sub_sq_le {ι 𝕜 : Type*} [RCLike 𝕜] {p : ℝ}
    (hp1 : 1 < p) (hp2 : p < 2) (x y : lp (fun _ : ι ↦ 𝕜) (ENNReal.ofReal p)) :
    ‖x + y‖ ^ 2 + (p - 1) * ‖x - y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  let instFact : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp1.le⟩
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : 0 < p / 2 := half_pos hp0
  have hq1 : p / 2 ≤ 1 := by linarith
  have hp_sub : 0 < p - 1 := sub_pos.2 hp1
  have hofReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hp_toReal : 0 < (ENNReal.ofReal p).toReal := by rwa [hofReal]
  have hfin : ∀ s : Finset ι,
      (∑ i ∈ s, ‖(x + y) i‖ ^ p) ^ (2 / p) +
        (p - 1) * (∑ i ∈ s, ‖(x - y) i‖ ^ p) ^ (2 / p) ≤
        2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    intro s
    set f : ι → ℝ := fun i ↦ ‖(x + y) i‖ ^ 2
    set g : ι → ℝ := fun i ↦ (p - 1) * ‖(x - y) i‖ ^ 2
    have hf : ∀ i ∈ s, 0 ≤ f i := fun i _ ↦ sq_nonneg (‖(x + y) i‖)
    have hg : ∀ i ∈ s, 0 ≤ g i := fun i _ ↦ mul_nonneg hp_sub.le (sq_nonneg (‖(x - y) i‖))
    have hmink := finset_reverse_minkowski s hq0 hq1 hf hg
    have h1div : 1 / (p / 2) = 2 / p := one_div_div p 2
    rw [h1div] at hmink
    have hflhs : (∑ i ∈ s, f i ^ (p / 2)) ^ (2 / p) = (∑ i ∈ s, ‖(x + y) i‖ ^ p) ^ (2 / p) := by
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [f]
      rw [← Real.rpow_natCast ‖(x + y) i‖ 2, ← Real.rpow_mul (norm_nonneg ((x + y) i)),
        Nat.cast_ofNat, mul_div_cancel₀ p two_ne_zero]
    have hglhs : (∑ i ∈ s, g i ^ (p / 2)) ^ (2 / p) =
        (p - 1) * (∑ i ∈ s, ‖(x - y) i‖ ^ p) ^ (2 / p) := by
      have hterm : ∀ i ∈ s, g i ^ (p / 2) = (p - 1) ^ (p / 2) * ‖(x - y) i‖ ^ p := by
        intro i _
        simp only [g]
        rw [Real.mul_rpow hp_sub.le (sq_nonneg (‖(x - y) i‖)),
          ← Real.rpow_natCast ‖(x - y) i‖ 2, ← Real.rpow_mul (norm_nonneg ((x - y) i)),
          Nat.cast_ofNat, mul_div_cancel₀ p two_ne_zero]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
        Real.mul_rpow (Real.rpow_nonneg hp_sub.le (p / 2))
          (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg ((x - y) i)) p),
        ← Real.rpow_mul hp_sub.le, div_mul_div_cancel₀ two_ne_zero, div_self hp0.ne',
        Real.rpow_one]
    rw [hflhs, hglhs] at hmink
    have hcoord : ∑ i ∈ s, (f i + g i) ^ (p / 2) ≤
        ∑ i ∈ s, bdKernel p (‖x i‖ ^ p) (‖y i‖ ^ p) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hc := rclike_bynum_drew_coord hp2 (x i) (y i)
      have hxr : (‖x i‖ ^ p) ^ (2 / p) = ‖x i‖ ^ 2 := by
        rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hp0.ne', Real.rpow_two]
      have hyr : (‖y i‖ ^ p) ^ (2 / p) = ‖y i‖ ^ 2 := by
        rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hp0.ne', Real.rpow_two]
      have hxr1 : (‖x i‖ ^ p) ^ (1 / p) = ‖x i‖ := by
        rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
      have hyr1 : (‖y i‖ ^ p) ^ (1 / p) = ‖y i‖ := by
        rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
      simp only [bdKernel, hxr, hyr, hxr1, hyr1, f, g, FunLike.coe_add, FunLike.coe_sub,
        Pi.add_apply, Pi.sub_apply]
      have hmul_assoc : 2 * (2 - p) * (‖x i‖ * ‖y i‖) = 2 * (2 - p) * ‖x i‖ * ‖y i‖ := by ring
      rw [hmul_assoc]
      exact Real.rpow_le_rpow (add_nonneg (sq_nonneg _) (mul_nonneg hp_sub.le (sq_nonneg _)))
        hc hq0.le
    have hker := hcoord.trans (sum_bdKernel_le s hp1 hp2
      (fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
    have hker_rpow := Real.rpow_le_rpow
      (sum_nonneg fun i hi ↦ Real.rpow_nonneg (add_nonneg (hf i hi) (hg i hi)) _)
      hker (div_nonneg zero_le_two hp0.le)
    have hU0 : 0 ≤ ∑ i ∈ s, ‖x i‖ ^ p := sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hV0 : 0 ≤ ∑ i ∈ s, ‖y i‖ ^ p := sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hU_le : (∑ i ∈ s, ‖x i‖ ^ p) ^ (2 / p) ≤ ‖x‖ ^ 2 := by
      have hsx := lp.sum_rpow_le_norm_rpow hp_toReal x s
      rw [hofReal] at hsx
      have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
      calc (∑ i ∈ s, ‖x i‖ ^ p) ^ (2 / p)
          ≤ (‖x‖ ^ p) ^ (2 / p) :=
            Real.rpow_le_rpow hU0 hsx (div_nonneg zero_le_two hp0.le)
        _ = ‖x‖ ^ 2 := by
            rw [← Real.rpow_mul hx0, mul_div_cancel₀ _ hp0.ne', Real.rpow_two]
    have hV_le : (∑ i ∈ s, ‖y i‖ ^ p) ^ (2 / p) ≤ ‖y‖ ^ 2 := by
      have hsy := lp.sum_rpow_le_norm_rpow hp_toReal y s
      rw [hofReal] at hsy
      have hy0 : 0 ≤ ‖y‖ := norm_nonneg y
      calc (∑ i ∈ s, ‖y i‖ ^ p) ^ (2 / p)
          ≤ (‖y‖ ^ p) ^ (2 / p) :=
            Real.rpow_le_rpow hV0 hsy (div_nonneg zero_le_two hp0.le)
        _ = ‖y‖ ^ 2 := by
            rw [← Real.rpow_mul hy0, mul_div_cancel₀ _ hp0.ne', Real.rpow_two]
    exact hmink.trans (hker_rpow.trans
      ((bdKernel_rpow_two_div_le hp1 hp2 hU0 hV0).trans (by gcongr)))
  set M : ℝ := 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)
  have hstep1 : ∀ s₂ : Finset ι,
      ‖x + y‖ ^ 2 + (p - 1) * (∑ i ∈ s₂, ‖(x - y) i‖ ^ p) ^ (2 / p) ≤ M := by
    classical
    intro s₂
    set B₂ : ℝ := (p - 1) * (∑ i ∈ s₂, ‖(x - y) i‖ ^ p) ^ (2 / p)
    have hB₂_le : B₂ ≤ M := by
      have h0 := hfin s₂
      have h1 : 0 ≤ (∑ i ∈ s₂, ‖(x + y) i‖ ^ p) ^ (2 / p) :=
        Real.rpow_nonneg (sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _
      linarith
    have hsum_xy : Summable fun i ↦ ‖(x + y) i‖ ^ p := by
      simpa [hofReal] using (lp.memℓp (x + y)).summable hp_toReal
    have htsum_xy : ∑' i, ‖(x + y) i‖ ^ p ≤ (M - B₂) ^ (p / 2) := by
      refine Real.tsum_le_of_sum_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun s₁ ↦ ?_
      have h12 := hfin (s₁ ∪ s₂)
      have hs1_le : (∑ i ∈ s₁, ‖(x + y) i‖ ^ p) ^ (2 / p) ≤
          (∑ i ∈ s₁ ∪ s₂, ‖(x + y) i‖ ^ p) ^ (2 / p) :=
        Real.rpow_le_rpow (sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          (sum_le_sum_of_subset_of_nonneg subset_union_left
            fun i _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          (div_nonneg zero_le_two hp0.le)
      have hs2_le : B₂ ≤ (p - 1) * (∑ i ∈ s₁ ∪ s₂, ‖(x - y) i‖ ^ p) ^ (2 / p) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            (sum_le_sum_of_subset_of_nonneg subset_union_right
              fun i _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            (div_nonneg zero_le_two hp0.le)) hp_sub.le
      have hbound : (∑ i ∈ s₁, ‖(x + y) i‖ ^ p) ^ (2 / p) ≤ M - B₂ := by linarith
      calc ∑ i ∈ s₁, ‖(x + y) i‖ ^ p
          = ((∑ i ∈ s₁, ‖(x + y) i‖ ^ p) ^ (2 / p)) ^ (p / 2) := by
              rw [← Real.rpow_mul (sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
                div_mul_div_cancel₀ hp0.ne', div_self two_ne_zero, Real.rpow_one]
        _ ≤ (M - B₂) ^ (p / 2) :=
              Real.rpow_le_rpow
                (Real.rpow_nonneg (sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)
                hbound hq0.le
    have hnorm_xy : ‖x + y‖ ^ p ≤ (M - B₂) ^ (p / 2) := by
      have hn := lp.norm_rpow_eq_tsum hp_toReal (x + y)
      rw [hofReal] at hn
      rwa [hn]
    have hnorm_xy2 : ‖x + y‖ ^ 2 ≤ M - B₂ := by
      have hxy0 : 0 ≤ ‖x + y‖ := norm_nonneg (x + y)
      have hxy_pow : (‖x + y‖ ^ p) ^ (2 / p) = ‖x + y‖ ^ 2 := by
        rw [← Real.rpow_mul hxy0, mul_div_cancel₀ _ hp0.ne', Real.rpow_two]
      have hmb_pow : ((M - B₂) ^ (p / 2)) ^ (2 / p) = M - B₂ := by
        rw [← Real.rpow_mul (sub_nonneg.2 hB₂_le), div_mul_div_cancel₀ two_ne_zero,
          div_self hp0.ne', Real.rpow_one]
      calc ‖x + y‖ ^ 2 = (‖x + y‖ ^ p) ^ (2 / p) := hxy_pow.symm
        _ ≤ ((M - B₂) ^ (p / 2)) ^ (2 / p) :=
              Real.rpow_le_rpow (Real.rpow_nonneg hxy0 _) hnorm_xy
                (div_nonneg zero_le_two hp0.le)
        _ = M - B₂ := hmb_pow
    linarith
  have hrem_nonneg : 0 ≤ (M - ‖x + y‖ ^ 2) / (p - 1) := by
    have h0 := hstep1 ∅
    simp only [sum_empty, Real.zero_rpow (div_pos two_pos hp0).ne', mul_zero, add_zero] at h0
    exact div_nonneg (sub_nonneg.2 h0) hp_sub.le
  have hsum_sub : Summable fun i ↦ ‖(x - y) i‖ ^ p := by
    simpa [hofReal] using (lp.memℓp (x - y)).summable hp_toReal
  have htsum_sub : ∑' i, ‖(x - y) i‖ ^ p ≤ ((M - ‖x + y‖ ^ 2) / (p - 1)) ^ (p / 2) := by
    refine Real.tsum_le_of_sum_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun s₂ ↦ ?_
    have hs := hstep1 s₂
    have hbound : (∑ i ∈ s₂, ‖(x - y) i‖ ^ p) ^ (2 / p) ≤ (M - ‖x + y‖ ^ 2) / (p - 1) :=
      (le_div_iff₀' hp_sub).2 (by linarith)
    calc ∑ i ∈ s₂, ‖(x - y) i‖ ^ p
        = ((∑ i ∈ s₂, ‖(x - y) i‖ ^ p) ^ (2 / p)) ^ (p / 2) := by
            rw [← Real.rpow_mul (sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
              div_mul_div_cancel₀ hp0.ne', div_self two_ne_zero, Real.rpow_one]
      _ ≤ ((M - ‖x + y‖ ^ 2) / (p - 1)) ^ (p / 2) :=
            Real.rpow_le_rpow
              (Real.rpow_nonneg (sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)
              hbound hq0.le
  have hnorm_sub : ‖x - y‖ ^ p ≤ ((M - ‖x + y‖ ^ 2) / (p - 1)) ^ (p / 2) := by
    have hn := lp.norm_rpow_eq_tsum hp_toReal (x - y)
    rw [hofReal] at hn
    rwa [hn]
  have hnorm_sub2 : ‖x - y‖ ^ 2 ≤ (M - ‖x + y‖ ^ 2) / (p - 1) := by
    have hsub0 : 0 ≤ ‖x - y‖ := norm_nonneg (x - y)
    have hsub_pow : (‖x - y‖ ^ p) ^ (2 / p) = ‖x - y‖ ^ 2 := by
      rw [← Real.rpow_mul hsub0, mul_div_cancel₀ _ hp0.ne', Real.rpow_two]
    have hrem_pow : (((M - ‖x + y‖ ^ 2) / (p - 1)) ^ (p / 2)) ^ (2 / p) =
        (M - ‖x + y‖ ^ 2) / (p - 1) := by
      rw [← Real.rpow_mul hrem_nonneg, div_mul_div_cancel₀ two_ne_zero,
        div_self hp0.ne', Real.rpow_one]
    calc ‖x - y‖ ^ 2 = (‖x - y‖ ^ p) ^ (2 / p) := hsub_pow.symm
      _ ≤ (((M - ‖x + y‖ ^ 2) / (p - 1)) ^ (p / 2)) ^ (2 / p) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hsub0 _) hnorm_sub
              (div_nonneg zero_le_two hp0.le)
      _ = (M - ‖x + y‖ ^ 2) / (p - 1) := hrem_pow
  have hmul := (le_div_iff₀' hp_sub).1 hnorm_sub2
  linarith

/-- For `1 < p < 2`, every sequence space `lp (fun _ : ι ↦ 𝕜) (ENNReal.ofReal p)` over `[RCLike 𝕜]`
is a lower `2`-weak parallelogram space with constant `p - 1`. -/
theorem isLowerWeakParallelogram_two_sub_one (ι 𝕜 : Type*) [RCLike 𝕜] {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp1 : 1 < p) (hp2 : p < 2) :
    BanachSpace.IsLowerWeakParallelogram (lp (fun _ : ι ↦ 𝕜) (ENNReal.ofReal p)) 2 (p - 1) := by
  refine ⟨sub_pos.2 hp1, one_lt_two, fun x y ↦ ?_⟩
  simpa only [Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using
    norm_add_sq_add_mul_norm_sub_sq_le hp1 hp2 x y

end lp

end BynumDrew

/-! ### Rademacher `p`-type (`Albiac--Kalton §6.2`) -/

namespace BanachSpace
open PaperLib.BanachLocalTheory

/-- A seminormed additive commutative group `X` has *Rademacher `p`-type with constant `C`* if
`0 < C` and `(𝔼 ε : Fin n → ℤˣ, ‖∑ j, ε j • x j‖ ^ p) ^ (1 / p) ≤ C * (∑ j, ‖x j‖ ^ p) ^ (1 / p)`
for every `n : ℕ` and every `x : Fin n → X`. -/
def HasRademacherTypeP (X : Type*) [SeminormedAddCommGroup X] (p C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (x : Fin n → X),
    (𝔼 ε : Fin n → ℤˣ, ‖∑ j, ε j • x j‖ ^ p) ^ (1 / p) ≤ C * (∑ j, ‖x j‖ ^ p) ^ (1 / p)

/-- Characterization of `BanachSpace.HasRademacherTypeP`. -/
@[simp]
theorem hasRademacherTypeP_iff {X : Type*} [SeminormedAddCommGroup X] {p C : ℝ} :
    HasRademacherTypeP X p C ↔
      0 < C ∧ ∀ (n : ℕ) (x : Fin n → X),
        (𝔼 ε : Fin n → ℤˣ, ‖∑ j, ε j • x j‖ ^ p) ^ (1 / p) ≤ C * (∑ j, ‖x j‖ ^ p) ^ (1 / p) :=
  Iff.rfl

/-- Unfolding lemma for `BanachSpace.HasRademacherTypeP`. -/
theorem hasRademacherTypeP_def (X : Type*) [SeminormedAddCommGroup X] (p C : ℝ) :
    HasRademacherTypeP X p C =
      (0 < C ∧ ∀ (n : ℕ) (x : Fin n → X),
        (𝔼 ε : Fin n → ℤˣ, ‖∑ j, ε j • x j‖ ^ p) ^ (1 / p) ≤ C * (∑ j, ‖x j‖ ^ p) ^ (1 / p)) :=
  propext hasRademacherTypeP_iff

/-- The optimal Rademacher `p`-type constant `T_p(X)` of `X`, defined as the infimum of all
admissible constants `C > 0` witnessing `HasRademacherTypeP X p C`. -/
@[expose] noncomputable def rademacherTypePConst
    (X : Type*) [SeminormedAddCommGroup X] (p : ℝ) : ℝ :=
  sInf {C : ℝ | HasRademacherTypeP X p C}

/-- Defining formula for `BanachSpace.rademacherTypePConst`. -/
theorem rademacherTypePConst_def (X : Type*) [SeminormedAddCommGroup X] (p : ℝ) :
    rademacherTypePConst X p = sInf {C : ℝ | HasRademacherTypeP X p C} :=
  rfl

/-- The optimal Rademacher `p`-type constant is always nonnegative. -/
theorem rademacherTypePConst_nonneg (X : Type*) [SeminormedAddCommGroup X] (p : ℝ) :
    0 ≤ rademacherTypePConst X p :=
  Real.sInf_nonneg fun _ hC ↦ hC.1.le

/-- In any nontrivial normed additive commutative group admitting a Rademacher `p`-type constant
(`0 < p`), the optimal Rademacher `p`-type constant satisfies `1 ≤ rademacherTypePConst X p`. -/
theorem one_le_rademacherTypePConst {X : Type*} [NormedAddCommGroup X]
    [Nontrivial X] {p C : ℝ} (hp : 0 < p) (h : HasRademacherTypeP X p C) :
    1 ≤ rademacherTypePConst X p := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.2 hx₀
  refine le_csInf ⟨C, h⟩ fun C' hC' ↦ ?_
  have hineq := hC'.2 1 (fun _ ↦ x₀)
  have hlhs : (𝔼 ε : Fin 1 → ℤˣ, ‖∑ j : Fin 1, ε j • x₀‖ ^ p) ^ (1 / p) = ‖x₀‖ := by
    have hconst : ∀ ε ∈ (univ : Finset (Fin 1 → ℤˣ)),
        ‖∑ j : Fin 1, ε j • x₀‖ ^ p = ‖x₀‖ ^ p := fun ε _ ↦ by
      simp
    rw [expect_congr rfl hconst, expect_const univ_nonempty (‖x₀‖ ^ p),
      ← Real.rpow_mul (norm_nonneg x₀), mul_one_div_cancel hp.ne', Real.rpow_one]
  have hrhs : (∑ _ : Fin 1, ‖x₀‖ ^ p) ^ (1 / p) = ‖x₀‖ := by
    rw [Fin.sum_univ_one, ← Real.rpow_mul (norm_nonneg x₀), mul_one_div_cancel hp.ne',
      Real.rpow_one]
  rw [hlhs, hrhs] at hineq
  exact le_of_mul_le_mul_right (by simpa using hineq) hx₀_pos

/-- The optimal constant `rademacherTypePConst X p` satisfies the `p`-th power Rademacher type
inequality whenever `{C | HasRademacherTypeP X p C}` is nonempty (`0 < p`). -/
theorem rademacherTypePConst_spec {X : Type*} [SeminormedAddCommGroup X] {p C : ℝ}
    (hp : 0 < p) (h : HasRademacherTypeP X p C) (n : ℕ) (x : Fin n → X) :
    (𝔼 ε : Fin n → ℤˣ, ‖∑ j, ε j • x j‖ ^ p) ≤ rademacherTypePConst X p ^ p * ∑ j, ‖x j‖ ^ p := by
  set L : ℝ := (𝔼 ε : Fin n → ℤˣ, ‖∑ j, ε j • x j‖ ^ p) ^ (1 / p)
  set R : ℝ := (∑ j, ‖x j‖ ^ p) ^ (1 / p)
  have hL0 : 0 ≤ L :=
    Real.rpow_nonneg (expect_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _
  have hR0 : 0 ≤ R :=
    Real.rpow_nonneg (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _
  have hLp : L ^ p = 𝔼 ε : Fin n → ℤˣ, ‖∑ j, ε j • x j‖ ^ p := by
    rw [← Real.rpow_mul (expect_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      one_div_mul_cancel hp.ne', Real.rpow_one]
  have hRp : R ^ p = ∑ j, ‖x j‖ ^ p := by
    rw [← Real.rpow_mul (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      one_div_mul_cancel hp.ne', Real.rpow_one]
  have hLR : L ≤ rademacherTypePConst X p * R := by
    rcases eq_or_lt_of_le hR0 with hR_eq | hR_pos
    · have hL_le0 : L ≤ 0 := by
        have h2 : L ≤ C * R := h.2 n x
        rw [← hR_eq, mul_zero] at h2
        exact h2
      have hL_eq0 : L = 0 := le_antisymm hL_le0 hL0
      simp [hL_eq0, ← hR_eq]
    · have hdiv : L / R ≤ rademacherTypePConst X p :=
        le_csInf ⟨C, h⟩ fun C' hC' ↦ (div_le_iff₀ hR_pos).2 (hC'.2 n x)
      exact (div_le_iff₀ hR_pos).1 hdiv
  calc 𝔼 ε : Fin n → ℤˣ, ‖∑ j, ε j • x j‖ ^ p
      = L ^ p := hLp.symm
    _ ≤ (rademacherTypePConst X p * R) ^ p := Real.rpow_le_rpow hL0 hLR hp.le
    _ = rademacherTypePConst X p ^ p * ∑ j, ‖x j‖ ^ p := by
          rw [Real.mul_rpow (rademacherTypePConst_nonneg X p) hR0, hRp]

/-- Specializing `BanachSpace.rademacherTypePConst_spec` to `n = 2` yields the upper `p`-weak
parallelogram inequality
`‖x₁ + x₂‖ ^ p + ‖x₁ - x₂‖ ^ p ≤ 2 * rademacherTypePConst X p ^ p * (‖x₁‖ ^ p + ‖x₂‖ ^ p)`. -/
theorem rpow_add_rpow_le_two_mul_rademacherTypePConst_rpow {X : Type*} [SeminormedAddCommGroup X]
    {p C : ℝ} (hp : 0 < p) (h : HasRademacherTypeP X p C) (x₁ x₂ : X) :
    ‖x₁ + x₂‖ ^ p + ‖x₁ - x₂‖ ^ p ≤ 2 * rademacherTypePConst X p ^ p * (‖x₁‖ ^ p + ‖x₂‖ ^ p) := by
  have hspec := rademacherTypePConst_spec hp h 2 ![x₁, x₂]
  have hexp : (𝔼 ε : Fin 2 → ℤˣ, ‖∑ j : Fin 2, ε j • (![x₁, x₂] : Fin 2 → X) j‖ ^ p) =
      (‖x₁ + x₂‖ ^ p + ‖x₁ - x₂‖ ^ p) / 2 := by
    rw [TauCeti.expect_fin_succ_units ![x₁, x₂] (fun z ↦ ‖z‖ ^ p)]
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Fin.succ_zero_eq_one, Matrix.cons_val_one]
    have h1 : ∀ ε ∈ (univ : Finset (Fin 1 → ℤˣ)),
        (‖ε 0 • x₂ + x₁‖ ^ p + ‖ε 0 • x₂ - x₁‖ ^ p) / 2 =
          (‖x₁ + x₂‖ ^ p + ‖x₁ - x₂‖ ^ p) / 2 := by
      intro ε _
      rcases Int.units_eq_one_or (ε 0) with hε | hε
      · rw [hε, one_smul]
        have hneg : ‖x₂ - x₁‖ = ‖x₁ - x₂‖ := by rw [← norm_neg, neg_sub]
        rw [add_comm x₂ x₁, hneg]
      · rw [hε, Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul]
        have h1' : ‖-x₂ + x₁‖ = ‖x₁ - x₂‖ := by rw [neg_add_eq_sub]
        have h2' : ‖-x₂ - x₁‖ = ‖x₁ + x₂‖ := by
          rw [← norm_neg]
          congr 1
          abel
        rw [h1', h2', add_comm (‖x₁ - x₂‖ ^ p)]
    rw [expect_congr rfl h1, expect_const univ_nonempty]
  have hrhs : ∑ j : Fin 2, ‖(![x₁, x₂] : Fin 2 → X) j‖ ^ p = ‖x₁‖ ^ p + ‖x₂‖ ^ p := by
    simp [Fin.sum_univ_two]
  rw [hexp, hrhs] at hspec
  linarith

/-- Every inner product space over `[RCLike 𝕜]` has Rademacher `2`-type with constant `1`. -/
theorem hasRademacherTypeP_two_one_of_innerProductSpace {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] :
    HasRademacherTypeP H 2 1 := by
  refine ⟨zero_lt_one, fun n x ↦ ?_⟩
  simp only [Real.rpow_two, one_mul]
  rw [TauCeti.expect_norm_sum_units_smul_sq 𝕜 x]

/-- Every real normed space with `TauCeti.HasType X p C` (`1 ≤ p ≤ 2`, `0 < C`) has Rademacher
`p`-type with constant `PaperLib.BanachLocalTheory.khintchineUpperConst p * C`. -/
theorem hasRademacherTypeP_of_hasType {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p C : ℝ≥0} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hC : 0 < C) (h : TauCeti.HasType X p C) :
    HasRademacherTypeP X p (khintchineUpperConst p * C) := by
  have hp1R : (1 : ℝ) ≤ (p : ℝ) := NNReal.one_le_coe.2 hp1
  have hp2R : (p : ℝ) ≤ 2 := NNReal.coe_le_coe.2 hp2
  have hp0 : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans_le hp1R
  refine ⟨mul_pos (khintchineUpperConst_pos p) (NNReal.coe_pos.2 hC), fun n x ↦ ?_⟩
  have hkah := (kahane_rademacherMoment_bounds hp1R x).2
  have hceil : ⌈(p : ℝ) / 2⌉₊ = 1 := le_antisymm (Nat.ceil_le.2 (by linarith))
    (Nat.one_le_iff_ne_zero.2 (Nat.ceil_eq_zero.not.2 (by linarith)))
  rw [hceil] at hkah
  norm_num at hkah
  have htype := (TauCeti.hasType_iff.1 h) n x
  have hp_toReal : ((p : ℝ≥0∞)).toReal = (p : ℝ) := ENNReal.coe_toReal p
  rw [PiLp.norm_eq_sum (hp_toReal ▸ hp0), hp_toReal] at htype
  calc (𝔼 ε : Fin n → ℤˣ, ‖∑ j, ε j • x j‖ ^ (p : ℝ)) ^ (1 / (p : ℝ))
      = TauCeti.rademacherMomentKhintchine p x := by
          rw [TauCeti.rademacherMoment_def_khintchine, one_div]
    _ ≤ TauCeti.rademacherSecondMoment x := hkah
    _ ≤ C * (∑ j, ‖x j‖ ^ (p : ℝ)) ^ (1 / (p : ℝ)) := htype
    _ = (khintchineUpperConst p * C) * (∑ j, ‖x j‖ ^ (p : ℝ)) ^ (1 / (p : ℝ)) := by
          rw [khintchineUpperConst_of_le_two hp2R, one_mul]

/-- Concrete non-vacuity and sharpness witness: on `ℝ`, the optimal Rademacher `2`-type constant
equals `1`. -/
theorem rademacherTypePConst_real_two : rademacherTypePConst ℝ 2 = 1 := by
  have h21 : HasRademacherTypeP ℝ 2 1 :=
    hasRademacherTypeP_two_one_of_innerProductSpace (𝕜 := ℝ) (H := ℝ)
  refine le_antisymm ?_ (one_le_rademacherTypePConst zero_lt_two h21)
  exact csInf_le ⟨0, fun _ hC ↦ hC.1.le⟩ h21

end BanachSpace
