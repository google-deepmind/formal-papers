module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Symmetric Unimodal Distributions on `ℤ`, Wintner's Theorem, and Two-Sided Geometric Powers

This module develops symmetric unimodal real-valued sequences on `ℤ`, their exact total-variation
identity `∑' x : ℤ, |f x - f (x - 1)| = 2 * f 0`, Wintner's theorem for discrete convolution on `ℤ`,
and the explicit `d`-dimensional simple symmetric random walk two-sided geometric law
`twoSidedGeom d` together with its `m`-fold convolution powers `twoSidedGeomPow d m` (`d ≥ 2`).
Combining Wintner's unimodality preservation with Fourier inversion and an elementary
Bernoulli–`arctan` integral bound yields explicit `O(m⁻¹/²)` peak and total-variation decay
estimates for `twoSidedGeomPow d m`.

## Main declarations

- `PaperLib.ProbabilityTheory.IsSymmUnimodal`: symmetric, nonnegative, nonincreasing-in-modulus
  predicate on `ℤ → ℝ`, with `isSymmUnimodal_def`, projection lemmas (`symm`, `nonneg`,
  `antitoneOn`, `le_of_abs_le`, `le_zero`), and `IsSymmUnimodal.tsum_abs_sub`
  (`∑' x : ℤ, |f x - f (x - 1)| = 2 * f 0`).
- `PaperLib.ProbabilityTheory.intConv`: discrete convolution
  `(f ⋆ g) x := ∑' y : ℤ, f y * g (x - y)` on `ℤ`, with summability (`summable_intConv`),
  total-mass multiplicativity (`tsum_intConv`), commutativity (`intConv_comm`), delta-unit
  identities, cosine-transform multiplicativity, and **Wintner's theorem on `ℤ`**
  (`IsSymmUnimodal.intConv`).
- `PaperLib.ProbabilityTheory.twoSidedGeomRatio`, `PaperLib.ProbabilityTheory.twoSidedGeomNorm`,
  `PaperLib.ProbabilityTheory.twoSidedGeom`: two-sided geometric distribution `c * r ^ x.natAbs`
  (`r = d - √(d² - 1)`, `c = (d - 1) / √(d² - 1)`) for `d ≥ 2`, with `isSymmUnimodal_twoSidedGeom`,
  `tsum_twoSidedGeom`, discrete Helmholtz recurrence `twoSidedGeom_recurrence`, and exact Fourier
  transform `tsum_twoSidedGeom_mul_cos`.
- `PaperLib.ProbabilityTheory.twoSidedGeomPow`,
  `PaperLib.ProbabilityTheory.twoSidedGeomPeakConst`: `m`-fold discrete convolution of
  `twoSidedGeom d`, Fourier inversion at `0` (`twoSidedGeomPow_zero_eq_integral`), `O(m⁻¹/²)` peak
  estimate (`twoSidedGeomPow_zero_le`), and `O(m⁻¹/²)` total-variation estimate
  (`tsum_abs_sub_twoSidedGeomPow_le`).
- Concrete examples and counterexamples: `isSymmUnimodal_kroneckerDelta`,
  `not_isSymmUnimodal_asymmetric`, `not_isSymmUnimodal_nonmonotone`, `twoSidedGeom_two_zero_eq`.

## References

- I. A. Ibragimov, *On the composition of unimodal distributions*, Theory Probab. Appl. 1 (1956),
  255–260, DOI `10.1137/1101021`.
- K. Uchiyama, *Green's functions for random walks on ℤ^N*, Proc. London Math. Soc. 77 (1998),
  215–240, DOI `10.1112/s0024611598000458`.
- F. Spitzer, *Principles of Random Walk*, Graduate Texts in Mathematics, Springer, 1964,
  DOI `10.1007/978-1-4684-6257-9`.
-/

public section

open Filter Topology MeasureTheory
open scoped Real BigOperators

namespace PaperLib.ProbabilityTheory

/-! ### Private `ℤ` Indexing and Summability Helpers -/

private def intEquivNatSum (n : ℕ) : ℕ ⊕ ℕ ≃ ℤ where
  toFun := Sum.elim (fun k : ℕ ↦ (n : ℤ) - k) (fun k : ℕ ↦ (n : ℤ) + 1 + k)
  invFun x := if x ≤ (n : ℤ) then Sum.inl ((n : ℤ) - x).toNat
              else Sum.inr (x - (n : ℤ) - 1).toNat
  left_inv := by
    rintro (k | k)
    · simp only [Sum.elim_inl, sub_le_self_iff, Nat.cast_nonneg, ↓reduceIte, sub_sub_cancel,
        Int.toNat_natCast]
    · have h : ¬((n : ℤ) + 1 + (k : ℤ) ≤ (n : ℤ)) := by omega
      simp only [Sum.elim_inr, h, ↓reduceIte]
      rw [show (n : ℤ) + 1 + k - n - 1 = (k : ℤ) by ring, Int.toNat_natCast]
  right_inv x := by
    by_cases h : x ≤ (n : ℤ)
    · simp only [h, ↓reduceIte, Sum.elim_inl]
      rw [Int.toNat_of_nonneg (by omega)]; ring
    · simp only [h, ↓reduceIte, Sum.elim_inr]
      rw [Int.toNat_of_nonneg (by omega)]; ring

private lemma tsum_int_split (n : ℕ) {f : ℤ → ℝ} (hf : Summable f) :
    ∑' x : ℤ, f x = (∑' k : ℕ, f ((n : ℤ) - k)) + ∑' k : ℕ, f ((n : ℤ) + 1 + k) := by
  have hcomp : Summable (f ∘ intEquivNatSum n) := (intEquivNatSum n).summable_iff.mpr hf
  rw [← Equiv.tsum_eq (intEquivNatSum n) f]
  exact (hcomp.comp_injective Sum.inl_injective).tsum_sum (hcomp.comp_injective Sum.inr_injective)

private lemma summable_int_sub_nat (n : ℕ) {f : ℤ → ℝ} (hf : Summable f) :
    Summable (fun k : ℕ ↦ f ((n : ℤ) - k)) :=
  ((intEquivNatSum n).summable_iff.mpr hf).comp_injective Sum.inl_injective

private lemma summable_int_add_nat (n : ℕ) {f : ℤ → ℝ} (hf : Summable f) :
    Summable (fun k : ℕ ↦ f ((n : ℤ) + 1 + k)) :=
  ((intEquivNatSum n).summable_iff.mpr hf).comp_injective Sum.inr_injective

private lemma tsum_int_of_nat_neg_pos {f : ℤ → ℝ} (hf : Summable f) :
    ∑' x : ℤ, f x = (∑' k : ℕ, f (-(k : ℤ))) + ∑' k : ℕ, f ((k : ℤ) + 1) := by
  simpa only [Nat.cast_zero, zero_sub, zero_add, add_comm (1 : ℤ)] using tsum_int_split 0 hf

private lemma tsum_int_of_even {f : ℤ → ℝ} (hf : Summable f) (heven : ∀ x, f (-x) = f x) :
    ∑' x : ℤ, f x = f 0 + 2 * ∑' k : ℕ, f ((k : ℤ) + 1) := by
  rw [tsum_int_of_nat_neg_pos hf]
  have hneg : (fun k : ℕ ↦ f (-(k : ℤ))) = fun k : ℕ ↦ f (k : ℤ) := funext fun k ↦ heven k
  rw [hneg]
  have hf_nat : Summable (fun k : ℕ ↦ f (k : ℤ)) := hf.comp_injective Int.ofNat_injective
  rw [hf_nat.tsum_eq_zero_add]
  simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one]
  ring

private lemma summable_mul_bdd {ι : Type*} {f g : ι → ℝ} (hf : Summable f)
    (hf0 : ∀ i, 0 ≤ f i) (hg : ∀ i, |g i| ≤ 1) :
    Summable (fun i ↦ f i * g i) :=
  hf.of_norm_bounded fun i ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf0 i)]
    exact mul_le_of_le_one_right (hf0 i) (hg i)

/-! ### Symmetric Unimodal Distributions on `ℤ` -/

section SymmUnimodal

/-- A real-valued sequence `f : ℤ → ℝ` is symmetric and unimodal (centered at `0`) if it is even,
nonnegative, and nonincreasing on `ℤ≥0`. -/
def IsSymmUnimodal (f : ℤ → ℝ) : Prop :=
  (∀ x : ℤ, f (-x) = f x) ∧ (∀ x : ℤ, 0 ≤ f x) ∧
    (∀ ⦃x y : ℤ⦄, 0 ≤ y → y ≤ x → f x ≤ f y)

/-- Definitional expansion of `IsSymmUnimodal`. -/
theorem isSymmUnimodal_def (f : ℤ → ℝ) :
    IsSymmUnimodal f = ((∀ x : ℤ, f (-x) = f x) ∧ (∀ x : ℤ, 0 ≤ f x) ∧
      (∀ ⦃x y : ℤ⦄, 0 ≤ y → y ≤ x → f x ≤ f y)) := (rfl)

/-- Equivalence characterization of `IsSymmUnimodal`. -/
theorem isSymmUnimodal_iff {f : ℤ → ℝ} :
    IsSymmUnimodal f ↔ (∀ x : ℤ, f (-x) = f x) ∧ (∀ x : ℤ, 0 ≤ f x) ∧
      (∀ ⦃x y : ℤ⦄, 0 ≤ y → y ≤ x → f x ≤ f y) := by
  exact Iff.rfl

theorem IsSymmUnimodal.symm {f : ℤ → ℝ} (hf : IsSymmUnimodal f) (x : ℤ) : f (-x) = f x := hf.1 x

theorem IsSymmUnimodal.nonneg {f : ℤ → ℝ} (hf : IsSymmUnimodal f) (x : ℤ) : 0 ≤ f x := hf.2.1 x

theorem IsSymmUnimodal.antitoneOn {f : ℤ → ℝ} (hf : IsSymmUnimodal f) :
    AntitoneOn f (Set.Ici 0) :=
  fun _ hy _ _ hxy ↦ hf.2.2 hy hxy

theorem IsSymmUnimodal.apply_abs {f : ℤ → ℝ} (hf : IsSymmUnimodal f) (x : ℤ) : f |x| = f x := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, hf.symm]

theorem IsSymmUnimodal.apply_natAbs {f : ℤ → ℝ} (hf : IsSymmUnimodal f) (x : ℤ) :
    f (x.natAbs : ℤ) = f x := by
  rw [← Int.abs_eq_natAbs, hf.apply_abs]

theorem IsSymmUnimodal.le_of_abs_le {f : ℤ → ℝ} (hf : IsSymmUnimodal f) {x y : ℤ}
    (h : |y| ≤ |x|) : f x ≤ f y := by
  rw [← hf.apply_abs x, ← hf.apply_abs y]
  exact hf.2.2 (abs_nonneg y) h

theorem IsSymmUnimodal.le_of_natAbs_le {f : ℤ → ℝ} (hf : IsSymmUnimodal f) {x y : ℤ}
    (h : y.natAbs ≤ x.natAbs) : f x ≤ f y := by
  refine hf.le_of_abs_le ?_
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
  exact_mod_cast h

theorem IsSymmUnimodal.le_zero {f : ℤ → ℝ} (hf : IsSymmUnimodal f) (x : ℤ) : f x ≤ f 0 :=
  hf.le_of_abs_le (by simp)

theorem IsSymmUnimodal.tendsto_atTop_zero {f : ℤ → ℝ} (hsum : Summable f) :
    Tendsto (fun n : ℕ ↦ f (n : ℤ)) atTop (nhds 0) :=
  (hsum.comp_injective Int.ofNat_injective).tendsto_atTop_zero

private lemma hasSum_telescoping_unimodal {f : ℤ → ℝ} (hf : IsSymmUnimodal f)
    (hsum : Summable f) :
    HasSum (fun n : ℕ ↦ f (n : ℤ) - f ((n : ℤ) + 1)) (f 0) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hpart : ∀ N : ℕ,
        ∑ n ∈ Finset.range N, (f (n : ℤ) - f ((n : ℤ) + 1)) = f 0 - f (N : ℤ) := by
      intro N; induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    simp_rw [hpart]
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (IsSymmUnimodal.tendsto_atTop_zero hsum)
  · intro n; exact sub_nonneg.mpr (hf.2.2 (by omega) (by omega))

/-- Summability of the first-difference total variation of a summable symmetric unimodal
sequence on `ℤ`. -/
theorem IsSymmUnimodal.summable_abs_sub {f : ℤ → ℝ} (hf : IsSymmUnimodal f)
    (hsum : Summable f) :
    Summable (fun x : ℤ ↦ |f x - f (x - 1)|) := by
  have ht : Summable (fun n : ℕ ↦ f (n : ℤ) - f ((n : ℤ) + 1)) :=
    (hasSum_telescoping_unimodal hf hsum).summable
  rw [← (intEquivNatSum 0).summable_iff]
  apply Summable.sum
  · refine ht.congr fun k ↦ ?_
    change f (k : ℤ) - f ((k : ℤ) + 1) = |f (0 - (k : ℤ)) - f (0 - (k : ℤ) - 1)|
    rw [zero_sub, hf.symm (k : ℤ), show -(k : ℤ) - 1 = -((k : ℤ) + 1) by ring,
      hf.symm ((k : ℤ) + 1), abs_of_nonneg (sub_nonneg.mpr (hf.2.2 (by omega) (by omega)))]
  · refine ht.congr fun k ↦ ?_
    change f (k : ℤ) - f ((k : ℤ) + 1) = |f ((0 : ℤ) + 1 + k) - f ((0 : ℤ) + 1 + k - 1)|
    rw [show (0 : ℤ) + 1 + k = (k : ℤ) + 1 by ring, show (k : ℤ) + 1 - 1 = (k : ℤ) by ring,
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hf.2.2 (by omega) (by omega)))]

/-- Exact total-variation identity: for any summable symmetric
unimodal sequence `f: ℤ → ℝ`, the `ℓ¹` discrete gradient equals `2 * f 0`. -/
theorem IsSymmUnimodal.tsum_abs_sub {f : ℤ → ℝ} (hf : IsSymmUnimodal f) (hsum : Summable f) :
    ∑' x : ℤ, |f x - f (x - 1)| = 2 * f 0 := by
  rw [tsum_int_of_nat_neg_pos (hf.summable_abs_sub hsum)]
  have h1 : (fun k : ℕ ↦ |f (-(k : ℤ)) - f (-(k : ℤ) - 1)|) =
      fun k : ℕ ↦ f (k : ℤ) - f ((k : ℤ) + 1) := funext fun k ↦ by
    rw [hf.symm (k : ℤ), show -(k : ℤ) - 1 = -((k : ℤ) + 1) by ring, hf.symm ((k : ℤ) + 1),
      abs_of_nonneg (sub_nonneg.mpr (hf.2.2 (by omega) (by omega)))]
  have h2 : (fun k : ℕ ↦ |f ((k : ℤ) + 1) - f ((k : ℤ) + 1 - 1)|) =
      fun k : ℕ ↦ f (k : ℤ) - f ((k : ℤ) + 1) := funext fun k ↦ by
    rw [add_sub_cancel_right, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (hf.2.2 (by omega) (by omega)))]
  rw [h1, h2, (hasSum_telescoping_unimodal hf hsum).tsum_eq]
  ring

/-- Forward-difference variant of `IsSymmUnimodal.tsum_abs_sub`. -/
theorem IsSymmUnimodal.tsum_abs_add_one_sub {f : ℤ → ℝ} (hf : IsSymmUnimodal f)
    (hsum : Summable f) :
    ∑' x : ℤ, |f (x + 1) - f x| = 2 * f 0 := by
  have hshift : ∑' x : ℤ, |f (x + 1) - f x| = ∑' x : ℤ, |f x - f (x - 1)| := by
    rw [← (Equiv.addRight (1 : ℤ)).tsum_eq (fun x ↦ |f x - f (x - 1)|)]
    refine tsum_congr fun x ↦ ?_
    change |f (x + 1) - f x| = |f (x + 1) - f (x + 1 - 1)|
    rw [add_sub_cancel_right]
  rw [hshift, hf.tsum_abs_sub hsum]

end SymmUnimodal

/-! ### Discrete Convolution on `ℤ` and Wintner's Theorem -/

section DiscreteConvolution

/-- Discrete convolution of two real-valued sequences on `ℤ`. -/
noncomputable def intConv (f g : ℤ → ℝ) (x : ℤ) : ℝ :=
  ∑' y : ℤ, f y * g (x - y)

/-- Definitional expansion of `intConv`. -/
theorem intConv_def (f g : ℤ → ℝ) :
    intConv f g = fun x : ℤ ↦ ∑' y : ℤ, f y * g (x - y) := (rfl)

theorem intConv_apply (f g : ℤ → ℝ) (x : ℤ) :
    intConv f g x = ∑' y : ℤ, f y * g (x - y) := (rfl)

private def convEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.2, p.1 - p.2)
  invFun q := (q.1 + q.2, q.1)
  left_inv p := by simp
  right_inv q := by simp

/-- Pointwise summability of the convolution summand for nonnegative summable sequences. -/
theorem summable_mul_sub_of_nonneg {f g : ℤ → ℝ} (hf : Summable f) (hg : Summable g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (x : ℤ) :
    Summable (fun y : ℤ ↦ f y * g (x - y)) := by
  have hprod : Summable (fun p : ℤ × ℤ ↦ f p.2 * g (p.1 - p.2)) :=
    (Summable.mul_of_nonneg hf hg hf0 hg0).comp_injective convEquiv.injective
  exact hprod.comp_injective (Prod.mk_right_injective x)

/-- Summability of the discrete convolution `intConv f g` of two nonnegative summable sequences. -/
theorem summable_intConv {f g : ℤ → ℝ} (hf : Summable f) (hg : Summable g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) :
    Summable (intConv f g) := by
  have hprod : Summable (fun p : ℤ × ℤ ↦ f p.2 * g (p.1 - p.2)) :=
    (Summable.mul_of_nonneg hf hg hf0 hg0).comp_injective convEquiv.injective
  exact hprod.prod

/-- Nonnegativity of discrete convolution of nonnegative sequences. -/
theorem intConv_nonneg {f g : ℤ → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (x : ℤ) :
    0 ≤ intConv f g x :=
  tsum_nonneg fun y ↦ mul_nonneg (hf0 y) (hg0 (x - y))

/-- Total mass of a discrete convolution is the product of the total masses. -/
theorem tsum_intConv {f g : ℤ → ℝ} (hf : Summable f) (hg : Summable g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) :
    ∑' x : ℤ, intConv f g x = (∑' x : ℤ, f x) * ∑' x : ℤ, g x := by
  have hprod : Summable (fun p : ℤ × ℤ ↦ f p.1 * g p.2) :=
    Summable.mul_of_nonneg hf hg hf0 hg0
  have hprod' : Summable (fun p : ℤ × ℤ ↦ f p.2 * g (p.1 - p.2)) :=
    hprod.comp_injective convEquiv.injective
  calc
    ∑' x : ℤ, intConv f g x
      = ∑' x : ℤ, ∑' y : ℤ, f y * g (x - y) := by rfl
    _ = ∑' p : ℤ × ℤ, f p.2 * g (p.1 - p.2) := hprod'.tsum_prod.symm
    _ = ∑' q : ℤ × ℤ, f q.1 * g q.2 := convEquiv.tsum_eq (fun q : ℤ × ℤ ↦ f q.1 * g q.2)
    _ = (∑' x : ℤ, f x) * ∑' x : ℤ, g x := (hf.tsum_mul_tsum hg hprod).symm

/-- Commutativity of discrete convolution on `ℤ`. -/
theorem intConv_comm (f g : ℤ → ℝ) (x : ℤ) : intConv f g x = intConv g f x := by
  rw [intConv_apply, intConv_apply, ← (Equiv.subLeft x).tsum_eq (fun y ↦ g y * f (x - y))]
  refine tsum_congr fun y ↦ ?_
  simp only [Equiv.subLeft_apply, sub_sub_cancel, mul_comm]

/-- Left unit law for `intConv` with the Kronecker delta at `0`. -/
@[simp]
theorem intConv_delta_left (g : ℤ → ℝ) (x : ℤ) :
    intConv (fun y : ℤ ↦ if y = 0 then (1 : ℝ) else 0) g x = g x := by
  rw [intConv_apply]
  simp only [ite_mul, one_mul, zero_mul, tsum_ite_eq, sub_zero]

/-- Right unit law for `intConv` with the Kronecker delta at `0`. -/
@[simp]
theorem intConv_delta_right (f : ℤ → ℝ) (x : ℤ) :
    intConv f (fun y : ℤ ↦ if y = 0 then (1 : ℝ) else 0) x = f x := by
  rw [intConv_comm, intConv_delta_left]

/-- Evenness of `intConv f g` when both `f` and `g` are even. -/
theorem intConv_neg {f g : ℤ → ℝ} (hf : ∀ x, f (-x) = f x) (hg : ∀ x, g (-x) = g x) (x : ℤ) :
    intConv f g (-x) = intConv f g x := by
  rw [intConv_apply, intConv_apply, ← (Equiv.neg ℤ).tsum_eq (fun y ↦ f y * g (-x - y))]
  refine tsum_congr fun y ↦ ?_
  simp only [Equiv.neg_apply, hf y]
  rw [show -x - -y = -(x - y) by ring, hg (x - y)]

/-- **Wintner's theorem on `ℤ`**: the discrete convolution of two
summable symmetric unimodal sequences on `ℤ` is symmetric unimodal. -/
theorem IsSymmUnimodal.intConv {f g : ℤ → ℝ} (hf : IsSymmUnimodal f) (hg : IsSymmUnimodal g)
    (hfs : Summable f) (hgs : Summable g) :
    IsSymmUnimodal (PaperLib.ProbabilityTheory.intConv f g) := by
  refine ⟨intConv_neg hf.symm hg.symm, intConv_nonneg hf.nonneg hg.nonneg, ?_⟩
  have hstep : ∀ n : ℕ,
      PaperLib.ProbabilityTheory.intConv f g ((n : ℤ) + 1) ≤
        PaperLib.ProbabilityTheory.intConv f g (n : ℤ) := by
    intro n
    have hsn := summable_mul_sub_of_nonneg hfs hgs hf.nonneg hg.nonneg (n : ℤ)
    have hsn1 := summable_mul_sub_of_nonneg hfs hgs hf.nonneg hg.nonneg ((n : ℤ) + 1)
    have hL1 := summable_int_sub_nat n hsn
    have hR1 := summable_int_add_nat n hsn
    have hL2 := summable_int_sub_nat n hsn1
    have hR2 := summable_int_add_nat n hsn1
    have hsumA : Summable (fun k : ℕ ↦
        f ((n : ℤ) - k) * g (k : ℤ) + f ((n : ℤ) + 1 + k) * g ((k : ℤ) + 1)) :=
      (hL1.add hR1).congr fun k ↦ by
        rw [sub_sub_cancel, show (n : ℤ) - ((n : ℤ) + 1 + k) = -((k : ℤ) + 1) by ring,
          hg.symm ((k : ℤ) + 1)]
    have hsumB : Summable (fun k : ℕ ↦
        f ((n : ℤ) - k) * g ((k : ℤ) + 1) + f ((n : ℤ) + 1 + k) * g (k : ℤ)) :=
      (hL2.add hR2).congr fun k ↦ by
        rw [show (n : ℤ) + 1 - ((n : ℤ) - k) = (k : ℤ) + 1 by ring,
          show (n : ℤ) + 1 - ((n : ℤ) + 1 + k) = -(k : ℤ) by ring, hg.symm (k : ℤ)]
    have hdiff : PaperLib.ProbabilityTheory.intConv f g (n : ℤ) -
        PaperLib.ProbabilityTheory.intConv f g ((n : ℤ) + 1) =
        ∑' k : ℕ, (f ((n : ℤ) - k) - f ((n : ℤ) + 1 + k)) * (g (k : ℤ) - g ((k : ℤ) + 1)) := by
      rw [intConv_apply, intConv_apply, tsum_int_split n hsn, tsum_int_split n hsn1,
        ← hL1.tsum_add hR1, ← hL2.tsum_add hR2]
      have hA : ∑' k : ℕ, (f ((n : ℤ) - k) * g ((n : ℤ) - ((n : ℤ) - k)) +
          f ((n : ℤ) + 1 + k) * g ((n : ℤ) - ((n : ℤ) + 1 + k))) =
          ∑' k : ℕ, (f ((n : ℤ) - k) * g (k : ℤ) + f ((n : ℤ) + 1 + k) * g ((k : ℤ) + 1)) :=
        tsum_congr fun k ↦ by
          rw [sub_sub_cancel, show (n : ℤ) - ((n : ℤ) + 1 + k) = -((k : ℤ) + 1) by ring,
            hg.symm ((k : ℤ) + 1)]
      have hB : ∑' k : ℕ, (f ((n : ℤ) - k) * g ((n : ℤ) + 1 - ((n : ℤ) - k)) +
          f ((n : ℤ) + 1 + k) * g ((n : ℤ) + 1 - ((n : ℤ) + 1 + k))) =
          ∑' k : ℕ, (f ((n : ℤ) - k) * g ((k : ℤ) + 1) + f ((n : ℤ) + 1 + k) * g (k : ℤ)) :=
        tsum_congr fun k ↦ by
          rw [show (n : ℤ) + 1 - ((n : ℤ) - k) = (k : ℤ) + 1 by ring,
            show (n : ℤ) + 1 - ((n : ℤ) + 1 + k) = -(k : ℤ) by ring, hg.symm (k : ℤ)]
      rw [hA, hB, ← hsumA.tsum_sub hsumB]
      exact tsum_congr fun k ↦ by ring
    have hnn : 0 ≤ PaperLib.ProbabilityTheory.intConv f g (n : ℤ) -
        PaperLib.ProbabilityTheory.intConv f g ((n : ℤ) + 1) := by
      rw [hdiff]
      exact tsum_nonneg fun k ↦ mul_nonneg (sub_nonneg.mpr (hf.le_of_abs_le (by
        rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ (n : ℤ) + 1 + k)]
        exact abs_le.mpr ⟨by omega, by omega⟩)))
        (sub_nonneg.mpr (hg.2.2 (by omega) (by omega)))
    linarith
  have hanti : Antitone (fun n : ℕ ↦ PaperLib.ProbabilityTheory.intConv f g (n : ℤ)) :=
    antitone_nat_of_succ_le (fun n ↦ by simpa only [Nat.cast_add, Nat.cast_one] using hstep n)
  intro x y hy hyx
  lift x to ℕ using (by omega)
  lift y to ℕ using hy
  exact hanti (Int.ofNat_le.mp hyx)

/-- Cosine Fourier transform turns discrete convolution of even summable nonnegative sequences
into pointwise multiplication. -/
theorem tsum_intConv_mul_cos {f g : ℤ → ℝ} (hf : Summable f) (hg : Summable g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (hfe : ∀ x, f (-x) = f x) (θ : ℝ) :
    ∑' x : ℤ, intConv f g x * Real.cos (x * θ) =
      (∑' y : ℤ, f y * Real.cos (y * θ)) * ∑' z : ℤ, g z * Real.cos (z * θ) := by
  have hprod_nn : Summable (fun p : ℤ × ℤ ↦ f p.1 * g p.2) :=
    Summable.mul_of_nonneg hf hg hf0 hg0
  have hprod_0 : ∀ p : ℤ × ℤ, 0 ≤ f p.1 * g p.2 := fun p ↦ mul_nonneg (hf0 p.1) (hg0 p.2)
  have hprod_cos : Summable (fun p : ℤ × ℤ ↦
      f p.1 * g p.2 * Real.cos (((p.1 + p.2 : ℤ) : ℝ) * θ)) :=
    summable_mul_bdd hprod_nn hprod_0 fun _ ↦ Real.abs_cos_le_one _
  have hconv_prod : Summable (fun p : ℤ × ℤ ↦ f p.2 * g (p.1 - p.2) * Real.cos ((p.1 : ℝ) * θ)) :=
    (hprod_cos.comp_injective convEquiv.injective).congr fun p ↦ by
      simp only [Function.comp_apply, convEquiv, Equiv.coe_fn_mk, add_sub_cancel]
  have hcos_f := summable_mul_bdd hf hf0 (fun y ↦ Real.abs_cos_le_one ((y : ℝ) * θ))
  have hsin_f := summable_mul_bdd hf hf0 (fun y ↦ Real.abs_sin_le_one ((y : ℝ) * θ))
  have hcos_g := summable_mul_bdd hg hg0 (fun z ↦ Real.abs_cos_le_one ((z : ℝ) * θ))
  have hsin_g := summable_mul_bdd hg hg0 (fun z ↦ Real.abs_sin_le_one ((z : ℝ) * θ))
  have hprod_cc : Summable (fun p : ℤ × ℤ ↦
      (f p.1 * Real.cos ((p.1 : ℝ) * θ)) * (g p.2 * Real.cos ((p.2 : ℝ) * θ))) :=
    (summable_mul_bdd (g := fun p : ℤ × ℤ ↦
        Real.cos ((p.1 : ℝ) * θ) * Real.cos ((p.2 : ℝ) * θ)) hprod_nn hprod_0 fun p ↦ by
      rw [abs_mul]
      exact (mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
        (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)).congr fun p ↦ by ring
  have hprod_ss : Summable (fun p : ℤ × ℤ ↦
      (f p.1 * Real.sin ((p.1 : ℝ) * θ)) * (g p.2 * Real.sin ((p.2 : ℝ) * θ))) :=
    (summable_mul_bdd (g := fun p : ℤ × ℤ ↦
        Real.sin ((p.1 : ℝ) * θ) * Real.sin ((p.2 : ℝ) * θ)) hprod_nn hprod_0 fun p ↦ by
      rw [abs_mul]
      exact (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
        (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)).congr fun p ↦ by ring
  have hsin_zero : ∑' y : ℤ, f y * Real.sin ((y : ℝ) * θ) = 0 := by
    have hneg : ∑' y : ℤ, f y * Real.sin ((y : ℝ) * θ) =
        ∑' y : ℤ, -(f y * Real.sin ((y : ℝ) * θ)) := by
      rw [← (Equiv.neg ℤ).tsum_eq (fun y ↦ f y * Real.sin ((y : ℝ) * θ))]
      exact tsum_congr fun y ↦ by
        simp only [Equiv.neg_apply, hfe y, Int.cast_neg, neg_mul, Real.sin_neg, mul_neg]
    rw [tsum_neg] at hneg
    linarith
  have hstep1 : ∑' x : ℤ, intConv f g x * Real.cos ((x : ℝ) * θ) =
      ∑' p : ℤ × ℤ, f p.2 * g (p.1 - p.2) * Real.cos ((p.1 : ℝ) * θ) := by
    rw [hconv_prod.tsum_prod]
    exact tsum_congr fun x ↦ by rw [intConv_apply, ← tsum_mul_right]
  have hstep2 : ∑' p : ℤ × ℤ, f p.2 * g (p.1 - p.2) * Real.cos ((p.1 : ℝ) * θ) =
      ∑' q : ℤ × ℤ, f q.1 * g q.2 * Real.cos (((q.1 + q.2 : ℤ) : ℝ) * θ) := by
    rw [← convEquiv.tsum_eq (fun q : ℤ × ℤ ↦
      f q.1 * g q.2 * Real.cos (((q.1 + q.2 : ℤ) : ℝ) * θ))]
    exact tsum_congr fun p ↦ by simp only [convEquiv, Equiv.coe_fn_mk, add_sub_cancel]
  have htrig : (fun q : ℤ × ℤ ↦ f q.1 * g q.2 * Real.cos (((q.1 + q.2 : ℤ) : ℝ) * θ)) =
      fun q : ℤ × ℤ ↦
        (f q.1 * Real.cos ((q.1 : ℝ) * θ)) * (g q.2 * Real.cos ((q.2 : ℝ) * θ)) -
        (f q.1 * Real.sin ((q.1 : ℝ) * θ)) * (g q.2 * Real.sin ((q.2 : ℝ) * θ)) := funext fun q ↦ by
    rw [Int.cast_add, add_mul, Real.cos_add]; ring
  rw [hstep1, hstep2, htrig, hprod_cc.tsum_sub hprod_ss,
    ← hcos_f.tsum_mul_tsum hcos_g hprod_cc, ← hsin_f.tsum_mul_tsum hsin_g hprod_ss,
    hsin_zero, zero_mul, sub_zero]

end DiscreteConvolution

/-! ### Two-Sided Geometric Law on `ℤ` -/

section TwoSidedGeom

/-- Decay ratio `r = d - √(d² - 1) ∈ (0, 1)` of the two-sided geometric law (`d ≥ 2`). -/
noncomputable def twoSidedGeomRatio (d : ℕ) : ℝ :=
  (d : ℝ) - Real.sqrt ((d : ℝ) ^ 2 - 1)

/-- Definitional expansion of `twoSidedGeomRatio`. -/
theorem twoSidedGeomRatio_def (d : ℕ) :
    twoSidedGeomRatio d = (d : ℝ) - Real.sqrt ((d : ℝ) ^ 2 - 1) := (rfl)

/-- Normalization constant `c = (d - 1) / √(d² - 1)` of the two-sided geometric law. -/
noncomputable def twoSidedGeomNorm (d : ℕ) : ℝ :=
  ((d : ℝ) - 1) / Real.sqrt ((d : ℝ) ^ 2 - 1)

/-- Definitional expansion of `twoSidedGeomNorm`. -/
theorem twoSidedGeomNorm_def (d : ℕ) :
    twoSidedGeomNorm d = ((d : ℝ) - 1) / Real.sqrt ((d : ℝ) ^ 2 - 1) := (rfl)

/-- Two-sided geometric probability mass function `c * r ^ |x|` on `ℤ` (`d ≥ 2`). -/
noncomputable def twoSidedGeom (d : ℕ) (x : ℤ) : ℝ :=
  twoSidedGeomNorm d * twoSidedGeomRatio d ^ x.natAbs

/-- Definitional expansion of `twoSidedGeom`. -/
theorem twoSidedGeom_def (d : ℕ) :
    twoSidedGeom d = fun x : ℤ ↦ twoSidedGeomNorm d * twoSidedGeomRatio d ^ x.natAbs := (rfl)

theorem twoSidedGeom_apply (d : ℕ) (x : ℤ) :
    twoSidedGeom d x = twoSidedGeomNorm d * twoSidedGeomRatio d ^ x.natAbs := (rfl)

private lemma sqrt_sq_sub_one_pos {d : ℕ} (hd : 2 ≤ d) :
    0 < Real.sqrt ((d : ℝ) ^ 2 - 1) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact Real.sqrt_pos.mpr (by nlinarith)

private lemma sq_sqrt_sq_sub_one {d : ℕ} (hd : 2 ≤ d) :
    Real.sqrt ((d : ℝ) ^ 2 - 1) ^ 2 = (d : ℝ) ^ 2 - 1 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact Real.sq_sqrt (by nlinarith)

theorem twoSidedGeomRatio_pos {d : ℕ} (hd : 2 ≤ d) : 0 < twoSidedGeomRatio d := by
  rw [twoSidedGeomRatio_def]
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : Real.sqrt ((d : ℝ) ^ 2 - 1) < (d : ℝ) :=
    (Real.sqrt_lt' (by linarith)).mpr (by nlinarith)
  linarith

theorem twoSidedGeomRatio_lt_one {d : ℕ} (hd : 2 ≤ d) : twoSidedGeomRatio d < 1 := by
  rw [twoSidedGeomRatio_def]
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : (d : ℝ) - 1 < Real.sqrt ((d : ℝ) ^ 2 - 1) :=
    (Real.lt_sqrt (by linarith)).mpr (by nlinarith)
  linarith

theorem twoSidedGeomRatio_sq {d : ℕ} (hd : 2 ≤ d) :
    twoSidedGeomRatio d ^ 2 - 2 * (d : ℝ) * twoSidedGeomRatio d + 1 = 0 := by
  rw [twoSidedGeomRatio_def]; nlinarith [sq_sqrt_sq_sub_one hd]

theorem twoSidedGeomNorm_pos {d : ℕ} (hd : 2 ≤ d) : 0 < twoSidedGeomNorm d := by
  rw [twoSidedGeomNorm_def]
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact div_pos (by linarith) (sqrt_sq_sub_one_pos hd)

theorem twoSidedGeomNorm_eq_ratio {d : ℕ} (hd : 2 ≤ d) :
    twoSidedGeomNorm d = (1 - twoSidedGeomRatio d) / (1 + twoSidedGeomRatio d) := by
  have hs := sqrt_sq_sub_one_pos hd
  have hr := twoSidedGeomRatio_pos hd
  rw [twoSidedGeomNorm_def, div_eq_div_iff hs.ne' (by linarith), twoSidedGeomRatio_def]
  nlinarith [sq_sqrt_sq_sub_one hd]

/-- `twoSidedGeom d` is symmetric and unimodal for `d ≥ 2`. -/
theorem isSymmUnimodal_twoSidedGeom {d : ℕ} (hd : 2 ≤ d) :
    IsSymmUnimodal (twoSidedGeom d) := by
  have hc := (twoSidedGeomNorm_pos hd).le
  have hr0 := (twoSidedGeomRatio_pos hd).le
  have hr1 := (twoSidedGeomRatio_lt_one hd).le
  refine ⟨fun x ↦ by simp only [twoSidedGeom_apply, Int.natAbs_neg],
    fun x ↦ mul_nonneg hc (pow_nonneg hr0 _), fun x y hy hyx ↦ ?_⟩
  rw [twoSidedGeom_apply, twoSidedGeom_apply]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1 (by omega)) hc

/-- Summability of `twoSidedGeom d` over `ℤ` for `d ≥ 2`. -/
theorem summable_twoSidedGeom {d : ℕ} (hd : 2 ≤ d) : Summable (twoSidedGeom d) := by
  have hgeom := summable_geometric_of_lt_one (twoSidedGeomRatio_pos hd).le
    (twoSidedGeomRatio_lt_one hd)
  rw [← (intEquivNatSum 0).summable_iff]
  apply Summable.sum
  · refine (hgeom.mul_left (twoSidedGeomNorm d)).congr fun k ↦ ?_
    change twoSidedGeomNorm d * twoSidedGeomRatio d ^ k = twoSidedGeom d ((0 : ℤ) - (k : ℤ))
    rw [zero_sub, twoSidedGeom_apply, Int.natAbs_neg, Int.natAbs_natCast]
  · refine ((hgeom.mul_left (twoSidedGeomRatio d)).mul_left (twoSidedGeomNorm d)).congr fun k ↦ ?_
    change twoSidedGeomNorm d * (twoSidedGeomRatio d * twoSidedGeomRatio d ^ k) =
      twoSidedGeom d ((0 : ℤ) + 1 + k)
    rw [zero_add, twoSidedGeom_apply, show (1 + (k : ℤ)).natAbs = k + 1 by omega, pow_succ']

/-- `twoSidedGeom d` is a probability distribution on `ℤ` (`∑' x, twoSidedGeom d x = 1`). -/
theorem tsum_twoSidedGeom {d : ℕ} (hd : 2 ≤ d) : ∑' x : ℤ, twoSidedGeom d x = 1 := by
  have hr0 := (twoSidedGeomRatio_pos hd).le
  have hr1 := twoSidedGeomRatio_lt_one hd
  rw [tsum_int_of_even (summable_twoSidedGeom hd) (isSymmUnimodal_twoSidedGeom hd).symm]
  have htail : ∑' k : ℕ, twoSidedGeom d ((k : ℤ) + 1) =
      twoSidedGeomNorm d * (twoSidedGeomRatio d * (1 - twoSidedGeomRatio d)⁻¹) := by
    have heq : (fun k : ℕ ↦ twoSidedGeom d ((k : ℤ) + 1)) =
        fun k : ℕ ↦ twoSidedGeomNorm d * (twoSidedGeomRatio d * twoSidedGeomRatio d ^ k) :=
      funext fun k ↦ by
        rw [twoSidedGeom_apply, show ((k : ℤ) + 1).natAbs = k + 1 by omega, pow_succ']
    rw [heq, tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  rw [htail, twoSidedGeom_apply, Int.natAbs_zero, pow_zero, mul_one,
    twoSidedGeomNorm_eq_ratio hd]
  have hne1 : 1 - twoSidedGeomRatio d ≠ 0 := by linarith
  have hne2 : 1 + twoSidedGeomRatio d ≠ 0 := by linarith
  field_simp [hne1, hne2]; ring

/-- Exact discrete Helmholtz difference equation for `twoSidedGeom d` (`d ≥ 2`). -/
theorem twoSidedGeom_recurrence {d : ℕ} (hd : 2 ≤ d) (x : ℤ) :
    2 * (d : ℝ) * twoSidedGeom d x - twoSidedGeom d (x + 1) - twoSidedGeom d (x - 1) =
      if x = 0 then 2 * ((d : ℝ) - 1) else 0 := by
  set r := twoSidedGeomRatio d
  set c := twoSidedGeomNorm d
  have hsq : r ^ 2 - 2 * (d : ℝ) * r + 1 = 0 := twoSidedGeomRatio_sq hd
  by_cases hx : x = 0
  · subst hx
    simp only [↓reduceIte, zero_add, zero_sub, twoSidedGeom_apply, Int.natAbs_zero, pow_zero,
      mul_one, Int.natAbs_one, Int.natAbs_neg, pow_one]
    have hs : Real.sqrt ((d : ℝ) ^ 2 - 1) ≠ 0 := (sqrt_sq_sub_one_pos hd).ne'
    have hcr : c * ((d : ℝ) - r) = (d : ℝ) - 1 := by
      change twoSidedGeomNorm d * ((d : ℝ) - twoSidedGeomRatio d) = (d : ℝ) - 1
      rw [twoSidedGeomNorm_def, twoSidedGeomRatio_def]; field_simp [hs]; ring
    linarith
  · simp only [hx, ↓reduceIte]
    set m := x.natAbs - 1
    have hxm : x.natAbs = m + 1 := (Nat.sub_add_cancel (Int.natAbs_pos.mpr hx)).symm
    have hpair : r ^ (x + 1).natAbs + r ^ (x - 1).natAbs = r ^ (m + 2) + r ^ m := by
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · rw [show (x + 1).natAbs = m by omega, show (x - 1).natAbs = m + 2 by omega, add_comm]
      · rw [show (x + 1).natAbs = m + 2 by omega, show (x - 1).natAbs = m by omega]
    rw [twoSidedGeom_apply, twoSidedGeom_apply, twoSidedGeom_apply, hxm,
      show 2 * (d : ℝ) * (c * r ^ (m + 1)) - c * r ^ (x + 1).natAbs - c * r ^ (x - 1).natAbs =
        c * (2 * (d : ℝ) * r ^ (m + 1) - (r ^ (x + 1).natAbs + r ^ (x - 1).natAbs)) by ring,
      hpair, show 2 * (d : ℝ) * r ^ (m + 1) - (r ^ (m + 2) + r ^ m) =
        -(r ^ 2 - 2 * (d : ℝ) * r + 1) * r ^ m by ring, hsq]
    ring

/-- Exact cosine Fourier transform of `twoSidedGeom d`
. -/
theorem tsum_twoSidedGeom_mul_cos {d : ℕ} (hd : 2 ≤ d) (θ : ℝ) :
    ∑' x : ℤ, twoSidedGeom d x * Real.cos ((x : ℝ) * θ) =
      ((d : ℝ) - 1) / ((d : ℝ) - Real.cos θ) := by
  set r : ℝ := twoSidedGeomRatio d
  set c : ℝ := twoSidedGeomNorm d
  have hr0 := twoSidedGeomRatio_pos hd
  have hr1 := twoSidedGeomRatio_lt_one hd
  have hsq : r ^ 2 - 2 * (d : ℝ) * r + 1 = 0 := twoSidedGeomRatio_sq hd
  set z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hznorm : ‖z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr1
  have hre_pow : ∀ n : ℕ, (z ^ n).re = r ^ n * Real.cos ((n : ℝ) * θ) := fun n ↦ by
    have hpow : z ^ n = ((r ^ n : ℝ) : ℂ) * Complex.exp ((((n : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
      rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_natCast_mul]; congr 2; push_cast; ring
    rw [hpow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  have hhas_re : HasSum (fun n : ℕ ↦ r ^ n * Real.cos ((n : ℝ) * θ)) ((1 - z)⁻¹).re :=
    (Complex.reCLM.hasSum (hasSum_geometric_of_norm_lt_one hznorm)).congr_fun
      fun n ↦ (hre_pow n).symm
  have hinv_re : ((1 - z)⁻¹).re = (1 - r * Real.cos θ) / (1 - 2 * r * Real.cos θ + r ^ 2) := by
    have hzre : z.re = r * Real.cos θ := by simpa using hre_pow 1
    have hzim : z.im = r * Real.sin θ := by
      rw [show z = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) from rfl, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
    rw [Complex.inv_re, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, hzre, hzim]
    congr 1; nlinarith [Real.sin_sq_add_cos_sq θ]
  have hsum_int : Summable (fun x : ℤ ↦ twoSidedGeom d x * Real.cos ((x : ℝ) * θ)) :=
    summable_mul_bdd (summable_twoSidedGeom hd) (isSymmUnimodal_twoSidedGeom hd).nonneg
      fun _ ↦ Real.abs_cos_le_one _
  have heven : ∀ x : ℤ, twoSidedGeom d (-x) * Real.cos (((-x : ℤ) : ℝ) * θ) =
      twoSidedGeom d x * Real.cos ((x : ℝ) * θ) := fun x ↦ by
    rw [(isSymmUnimodal_twoSidedGeom hd).symm x, Int.cast_neg, neg_mul, Real.cos_neg]
  rw [tsum_int_of_even hsum_int heven]
  have hzero : twoSidedGeom d 0 * Real.cos (((0 : ℤ) : ℝ) * θ) = c := by
    rw [twoSidedGeom_apply, Int.natAbs_zero, pow_zero, mul_one, Int.cast_zero, zero_mul,
      Real.cos_zero, mul_one]
  have htail : ∑' k : ℕ, twoSidedGeom d ((k : ℤ) + 1) * Real.cos ((((k : ℤ) + 1 : ℤ) : ℝ) * θ) =
      c * (((1 - z)⁻¹).re - 1) := by
    have hts : ∑' k : ℕ, r ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ) = ((1 - z)⁻¹).re - 1 := by
      have h0 : r ^ 0 * Real.cos (((0 : ℕ) : ℝ) * θ) = 1 := by simp
      linarith [hhas_re.tsum_eq, hhas_re.summable.tsum_eq_zero_add, h0]
    have heq : (fun k : ℕ ↦
        twoSidedGeom d ((k : ℤ) + 1) * Real.cos ((((k : ℤ) + 1 : ℤ) : ℝ) * θ)) =
        fun k : ℕ ↦ c * (r ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ)) := funext fun k ↦ by
      rw [twoSidedGeom_apply, show ((k : ℤ) + 1).natAbs = k + 1 by omega]
      push_cast; ring
    rw [heq, tsum_mul_left, hts]
  rw [hzero, htail, hinv_re]
  have hdenom_pos : 0 < (d : ℝ) - Real.cos θ := by
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith [Real.cos_le_one θ]
  have hdenom2 : 1 - 2 * r * Real.cos θ + r ^ 2 = 2 * r * ((d : ℝ) - Real.cos θ) := by
    linarith [hsq]
  have hdenom2_ne : 1 - 2 * r * Real.cos θ + r ^ 2 ≠ 0 := by
    rw [hdenom2]; exact mul_ne_zero (mul_ne_zero two_ne_zero hr0.ne') hdenom_pos.ne'
  have hs_pos := sqrt_sq_sub_one_pos hd
  have h1r2 : 1 - r ^ 2 = 2 * r * Real.sqrt ((d : ℝ) ^ 2 - 1) := by
    have hrdef : r = (d : ℝ) - Real.sqrt ((d : ℝ) ^ 2 - 1) := rfl
    nlinarith [hsq, hrdef]
  have hcs : c * Real.sqrt ((d : ℝ) ^ 2 - 1) = (d : ℝ) - 1 := by
    change twoSidedGeomNorm d * Real.sqrt ((d : ℝ) ^ 2 - 1) = (d : ℝ) - 1
    rw [twoSidedGeomNorm_def, div_mul_cancel₀ _ hs_pos.ne']
  have hrne : r ≠ 0 := hr0.ne'
  rw [show c + 2 * (c * ((1 - r * Real.cos θ) / (1 - 2 * r * Real.cos θ + r ^ 2) - 1)) =
      c * ((1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2)) by field_simp [hdenom2_ne]; ring,
    h1r2, hdenom2]
  field_simp [hrne, hdenom_pos.ne']
  linarith [hcs]

end TwoSidedGeom

/-! ### Iterated Convolutions `twoSidedGeomPow` and `O(m⁻¹/²)` Decay -/

section TwoSidedGeomPow

/-- `m`-fold discrete convolution power of `twoSidedGeom d` on `ℤ`. -/
noncomputable def twoSidedGeomPow (d : ℕ) : ℕ → ℤ → ℝ
  | 0 => fun x ↦ if x = 0 then 1 else 0
  | m + 1 => intConv (twoSidedGeom d) (twoSidedGeomPow d m)

@[simp]
theorem twoSidedGeomPow_zero (d : ℕ) (x : ℤ) :
    twoSidedGeomPow d 0 x = if x = 0 then 1 else 0 := (rfl)

theorem twoSidedGeomPow_succ (d m : ℕ) (x : ℤ) :
    twoSidedGeomPow d (m + 1) x = intConv (twoSidedGeom d) (twoSidedGeomPow d m) x := (rfl)

@[simp]
theorem twoSidedGeomPow_one (d : ℕ) (x : ℤ) : twoSidedGeomPow d 1 x = twoSidedGeom d x := by
  rw [twoSidedGeomPow_succ, twoSidedGeomPow]
  exact intConv_delta_right (twoSidedGeom d) x

/-- Explicit positive constant `π √(d - 1) / (2 √2)` in the `O(m⁻¹/²)` peak bound for
`twoSidedGeomPow d m 0`. -/
noncomputable def twoSidedGeomPeakConst (d : ℕ) : ℝ :=
  Real.pi * Real.sqrt ((d : ℝ) - 1) / (2 * Real.sqrt 2)

/-- Definitional expansion of `twoSidedGeomPeakConst`. -/
theorem twoSidedGeomPeakConst_def (d : ℕ) :
    twoSidedGeomPeakConst d = Real.pi * Real.sqrt ((d : ℝ) - 1) / (2 * Real.sqrt 2) := (rfl)

theorem twoSidedGeomPeakConst_pos {d : ℕ} (hd : 2 ≤ d) : 0 < twoSidedGeomPeakConst d := by
  rw [twoSidedGeomPeakConst_def]
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : 0 < Real.sqrt ((d : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
  positivity

/-- The Kronecker delta at `0` on `ℤ` is symmetric and unimodal. -/
theorem isSymmUnimodal_kroneckerDelta :
    IsSymmUnimodal (fun x : ℤ ↦ if x = 0 then (1 : ℝ) else 0) := by
  refine ⟨fun x ↦ by simp only [neg_eq_zero], fun x ↦ ?_, fun x y hy hyx ↦ ?_⟩
  · dsimp only; split_ifs <;> norm_num
  · dsimp only
    by_cases hy0 : y = 0
    · subst hy0
      by_cases hx0 : x = 0 <;> simp [hx0]
    · have hx0 : x ≠ 0 := by omega
      simp [hy0, hx0]

/-- Nonnegativity of `twoSidedGeomPow d m` for `d ≥ 2`. -/
theorem twoSidedGeomPow_nonneg {d : ℕ} (hd : 2 ≤ d) :
    ∀ m : ℕ, ∀ x : ℤ, 0 ≤ twoSidedGeomPow d m x
  | 0, x => by rw [twoSidedGeomPow_zero]; split_ifs <;> norm_num
  | m + 1, x => intConv_nonneg (isSymmUnimodal_twoSidedGeom hd).nonneg
      (twoSidedGeomPow_nonneg hd m) x

/-- Summability of `twoSidedGeomPow d m` for `d ≥ 2`. -/
theorem summable_twoSidedGeomPow {d : ℕ} (hd : 2 ≤ d) :
    ∀ m : ℕ, Summable (twoSidedGeomPow d m)
  | 0 => summable_of_ne_finset_zero (s := {0}) fun x hx ↦ by
      simp [twoSidedGeomPow_zero, Finset.mem_singleton.not.mp hx]
  | m + 1 =>
    summable_intConv (summable_twoSidedGeom hd) (summable_twoSidedGeomPow hd m)
      (isSymmUnimodal_twoSidedGeom hd).nonneg (twoSidedGeomPow_nonneg hd m)

/-- Every convolution power `twoSidedGeomPow d m` is symmetric and unimodal (`d ≥ 2`). -/
theorem isSymmUnimodal_twoSidedGeomPow {d : ℕ} (hd : 2 ≤ d) :
    ∀ m : ℕ, IsSymmUnimodal (twoSidedGeomPow d m)
  | 0 => isSymmUnimodal_kroneckerDelta
  | m + 1 =>
    (isSymmUnimodal_twoSidedGeom hd).intConv (isSymmUnimodal_twoSidedGeomPow hd m)
      (summable_twoSidedGeom hd) (summable_twoSidedGeomPow hd m)

/-- Every convolution power `twoSidedGeomPow d m` has total mass `1` (`d ≥ 2`). -/
theorem tsum_twoSidedGeomPow {d : ℕ} (hd : 2 ≤ d) :
    ∀ m : ℕ, ∑' x : ℤ, twoSidedGeomPow d m x = 1
  | 0 => by simp only [twoSidedGeomPow_zero, tsum_ite_eq]
  | m + 1 => by
    change ∑' x : ℤ, intConv (twoSidedGeom d) (twoSidedGeomPow d m) x = 1
    rw [tsum_intConv (summable_twoSidedGeom hd) (summable_twoSidedGeomPow hd m)
        (isSymmUnimodal_twoSidedGeom hd).nonneg (twoSidedGeomPow_nonneg hd m),
      tsum_twoSidedGeom hd, tsum_twoSidedGeomPow hd m, mul_one]

/-- Cosine Fourier transform of `twoSidedGeomPow d m` (`d ≥ 2`). -/
theorem tsum_twoSidedGeomPow_mul_cos {d : ℕ} (hd : 2 ≤ d) (θ : ℝ) :
    ∀ m : ℕ, ∑' x : ℤ, twoSidedGeomPow d m x * Real.cos ((x : ℝ) * θ) =
      (((d : ℝ) - 1) / ((d : ℝ) - Real.cos θ)) ^ m
  | 0 => by
    simp only [twoSidedGeomPow_zero, ite_mul, one_mul, zero_mul, tsum_ite_eq, Int.cast_zero,
      zero_mul, Real.cos_zero, pow_zero]
  | m + 1 => by
    change ∑' x : ℤ, intConv (twoSidedGeom d) (twoSidedGeomPow d m) x *
        Real.cos ((x : ℝ) * θ) = _
    rw [tsum_intConv_mul_cos (summable_twoSidedGeom hd) (summable_twoSidedGeomPow hd m)
        (isSymmUnimodal_twoSidedGeom hd).nonneg (twoSidedGeomPow_nonneg hd m)
        (isSymmUnimodal_twoSidedGeom hd).symm θ,
      tsum_twoSidedGeom_mul_cos hd θ, tsum_twoSidedGeomPow_mul_cos hd θ m, pow_succ']

private lemma integral_cos_int_mul (x : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Real.cos ((x : ℝ) * θ) =
      if x = 0 then 2 * Real.pi else 0 := by
  by_cases hx : x = 0
  · subst hx
    simp only [Int.cast_zero, zero_mul, Real.cos_zero, ↓reduceIte,
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  · simp only [hx, ↓reduceIte]
    have hx' : (x : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hx
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t : ℝ ↦ Real.sin ((x : ℝ) * t) / (x : ℝ))
          (Real.cos ((x : ℝ) * θ)) θ := fun θ _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ (x : ℝ) * t) (x : ℝ) θ := by
        simpa using (hasDerivAt_id' θ).const_mul (x : ℝ)
      convert ((Real.hasDerivAt_sin ((x : ℝ) * θ)).comp θ h1).div_const (x : ℝ) using 1
      · rfl
      · field_simp [hx']
    have hint : IntervalIntegrable (fun θ : ℝ ↦ Real.cos ((x : ℝ) * θ)) volume
        (-Real.pi) Real.pi :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
      mul_neg, Real.sin_neg, Real.sin_int_mul_pi]
    ring

/-- Fourier inversion formula at `0` for `twoSidedGeomPow d m` (`d ≥ 2`). -/
theorem twoSidedGeomPow_zero_eq_integral {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    twoSidedGeomPow d m 0 =
      (1 / (2 * Real.pi)) *
        ∫ θ in (-Real.pi)..Real.pi, (((d : ℝ) - 1) / ((d : ℝ) - Real.cos θ)) ^ m := by
  set f : ℤ → ℝ := twoSidedGeomPow d m
  have hf_sum := summable_twoSidedGeomPow hd m
  have hf_nn := twoSidedGeomPow_nonneg hd m
  have hhas : HasSum (fun x : ℤ ↦ ∫ θ in (-Real.pi)..Real.pi, f x * Real.cos ((x : ℝ) * θ))
      (∫ θ in (-Real.pi)..Real.pi, (((d : ℝ) - 1) / ((d : ℝ) - Real.cos θ)) ^ m) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun x _ ↦ f x)
      (fun x ↦ (continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).aestronglyMeasurable)
      (fun x ↦ Filter.Eventually.of_forall fun θ _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn x)]
        exact mul_le_of_le_one_right (hf_nn x) (Real.abs_cos_le_one _))
      (Filter.Eventually.of_forall fun _ _ ↦ hf_sum) intervalIntegrable_const
      (Filter.Eventually.of_forall fun θ _ ↦ by
        rw [← tsum_twoSidedGeomPow_mul_cos hd θ m]
        exact (summable_mul_bdd hf_sum hf_nn fun _ ↦ Real.abs_cos_le_one _).hasSum)
  have heval : (fun x : ℤ ↦ ∫ θ in (-Real.pi)..Real.pi, f x * Real.cos ((x : ℝ) * θ)) =
      fun x : ℤ ↦ if x = 0 then f 0 * (2 * Real.pi) else 0 := funext fun x ↦ by
    rw [intervalIntegral.integral_const_mul, integral_cos_int_mul]
    split_ifs with hx
    · subst hx; ring
    · simp
  have hts := hhas.tsum_eq
  rw [heval, tsum_ite_eq] at hts
  rw [← hts]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]

private lemma one_sub_cos_ge_sq {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi) :
    2 * (θ / Real.pi) ^ 2 ≤ 1 - Real.cos θ := by
  have hsin : θ / Real.pi ≤ Real.sin (θ / 2) := by
    have h := Real.mul_le_sin (show 0 ≤ θ / 2 by linarith) (show θ / 2 ≤ Real.pi / 2 by linarith)
    linarith [show 2 / Real.pi * (θ / 2) = θ / Real.pi by ring]
  have hcos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
  rw [hcos]
  have hnn : 0 ≤ θ / Real.pi := div_nonneg h0 Real.pi_pos.le
  nlinarith [sq_nonneg (Real.sin (θ / 2) - θ / Real.pi)]

/-- Peak decay bound: for `d ≥ 2` and `m ≥ 1`,
`twoSidedGeomPow d m 0 ≤ twoSidedGeomPeakConst d / √m`. -/
theorem twoSidedGeomPow_zero_le {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (hm : 1 ≤ m) :
    twoSidedGeomPow d m 0 ≤ twoSidedGeomPeakConst d / Real.sqrt (m : ℝ) := by
  rw [twoSidedGeomPow_zero_eq_integral hd m]
  set g : ℝ → ℝ := fun θ ↦ (((d : ℝ) - 1) / ((d : ℝ) - Real.cos θ)) ^ m
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : 0 < (d : ℝ) - 1 := by linarith
  have hden_pos : ∀ θ : ℝ, 0 < (d : ℝ) - Real.cos θ := fun θ ↦ by linarith [Real.cos_le_one θ]
  have hg_cont : Continuous g :=
    (Continuous.div continuous_const (continuous_const.sub Real.continuous_cos)
      fun θ ↦ (hden_pos θ).ne').pow m
  have heven_int : ∫ θ in (-Real.pi)..Real.pi, g θ = 2 * ∫ θ in (0 : ℝ)..Real.pi, g θ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (-Real.pi) 0) (hg_cont.intervalIntegrable 0 Real.pi)]
    have hneg : ∫ θ in (-Real.pi)..0, g θ = ∫ θ in (0 : ℝ)..Real.pi, g θ := by
      have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi) g
      simp only [neg_zero] at h
      rw [show (fun θ ↦ g (-θ)) = g from funext fun θ ↦ by simp only [g, Real.cos_neg]] at h
      exact h.symm
    linarith
  rw [heven_int]
  set c : ℝ := 2 / (((d : ℝ) - 1) * Real.pi ^ 2)
  have hc_pos : 0 < c := by positivity
  set a : ℝ := Real.sqrt ((m : ℝ) * c)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (mul_pos hm_pos hc_pos)
  have ha_sq : a ^ 2 = (m : ℝ) * c := Real.sq_sqrt (mul_pos hm_pos hc_pos).le
  have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, g θ ≤ 1 / (1 + (a * θ) ^ 2) := fun θ hθ ↦ by
    have hcos_lb := one_sub_cos_ge_sq hθ.1 hθ.2
    have hfrac_le : ((d : ℝ) - 1) / ((d : ℝ) - Real.cos θ) ≤ 1 / (1 + c * θ ^ 2) := by
      rw [div_le_div_iff₀ (hden_pos θ) (by positivity), one_mul]
      have hid : ((d : ℝ) - 1) * (1 + c * θ ^ 2) = (d : ℝ) - 1 + 2 * (θ / Real.pi) ^ 2 := by
        simp only [c]; field_simp [hd1.ne', Real.pi_pos.ne']
      linarith
    have hpow_le := pow_le_pow_left₀ (div_nonneg hd1.le (hden_pos θ).le) hfrac_le m
    have hbern : 1 + (m : ℝ) * (c * θ ^ 2) ≤ (1 + c * θ ^ 2) ^ m :=
      one_add_mul_le_pow (by linarith [mul_nonneg hc_pos.le (sq_nonneg θ)]) m
    refine hpow_le.trans ?_
    rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
    rw [mul_pow, ha_sq]; linarith [show (m : ℝ) * c * θ ^ 2 = (m : ℝ) * (c * θ ^ 2) by ring]
  have hint_r : IntervalIntegrable (fun θ : ℝ ↦ 1 / (1 + (a * θ) ^ 2)) volume 0 Real.pi :=
    (Continuous.div continuous_const
      (continuous_const.add ((continuous_const.mul continuous_id).pow 2))
      fun θ ↦ (by positivity : (0 : ℝ) < 1 + (a * θ) ^ 2).ne').intervalIntegrable _ _
  have hint_le := intervalIntegral.integral_mono_on Real.pi_pos.le
    (hg_cont.intervalIntegrable _ _) hint_r hpt
  have harctan : ∫ θ in (0 : ℝ)..Real.pi, 1 / (1 + (a * θ) ^ 2) =
      Real.arctan (a * Real.pi) / a := by
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun t : ℝ ↦ Real.arctan (a * t) / a) (1 / (1 + (a * θ) ^ 2)) θ := fun θ _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ a * t) a θ := by
        simpa using (hasDerivAt_id' θ).const_mul a
      convert ((Real.hasDerivAt_arctan (a * θ)).comp θ h1).div_const a using 1
      · rfl
      · field_simp [ha_pos.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_r, mul_zero,
      Real.arctan_zero, zero_div, sub_zero]
  have hbound : Real.arctan (a * Real.pi) / a ≤ Real.pi / (2 * a) := by
    calc
      Real.arctan (a * Real.pi) / a ≤ (Real.pi / 2) / a :=
        div_le_div_of_nonneg_right (Real.arctan_lt_pi_div_two (a * Real.pi)).le ha_pos.le
      _ = Real.pi / (2 * a) := by ring
  have hstep : (1 / (2 * Real.pi)) * (2 * ∫ θ in (0 : ℝ)..Real.pi, g θ) ≤ 1 / (2 * a) := by
    rw [show (1 / (2 * Real.pi)) * (2 * ∫ θ in (0 : ℝ)..Real.pi, g θ) =
        (∫ θ in (0 : ℝ)..Real.pi, g θ) / Real.pi by field_simp [Real.pi_pos.ne']]
    calc
      (∫ θ in (0 : ℝ)..Real.pi, g θ) / Real.pi
        ≤ (Real.pi / (2 * a)) / Real.pi :=
          div_le_div_of_nonneg_right (hint_le.trans (harctan ▸ hbound)) Real.pi_pos.le
      _ = 1 / (2 * a) := by field_simp [Real.pi_pos.ne']
  have ha_eval : 1 / (2 * a) = twoSidedGeomPeakConst d / Real.sqrt (m : ℝ) := by
    rw [twoSidedGeomPeakConst_def]
    have ha_eq : a = Real.sqrt (m : ℝ) * Real.sqrt 2 / (Real.sqrt ((d : ℝ) - 1) * Real.pi) := by
      refine (sq_eq_sq₀ ha_pos.le (by positivity)).mp ?_
      rw [ha_sq, div_pow, mul_pow, mul_pow, Real.sq_sqrt hm_pos.le,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hd1.le]
      simp only [c]; field_simp [hd1.ne', Real.pi_pos.ne']
    rw [ha_eq]
    have hsqd : Real.sqrt ((d : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr hd1).ne'
    have hsqm : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
    have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    field_simp [hsqd, hsqm, hsq2, Real.pi_pos.ne']
  exact ha_eval ▸ hstep

/-- `O(m⁻¹/²)` total-variation decay bound for `twoSidedGeomPow d m` (`d ≥ 2`, `m ≥ 1`). -/
theorem tsum_abs_sub_twoSidedGeomPow_le {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (hm : 1 ≤ m) :
    ∑' x : ℤ, |twoSidedGeomPow d m x - twoSidedGeomPow d m (x - 1)| ≤
      2 * twoSidedGeomPeakConst d / Real.sqrt (m : ℝ) := by
  rw [(isSymmUnimodal_twoSidedGeomPow hd m).tsum_abs_sub (summable_twoSidedGeomPow hd m)]
  linarith [twoSidedGeomPow_zero_le hd hm,
    mul_div_assoc (2 : ℝ) (twoSidedGeomPeakConst d) (Real.sqrt (m : ℝ))]

end TwoSidedGeomPow

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Negative witness: a shifted Kronecker delta at `1` is nonnegative but not even, hence fails
`IsSymmUnimodal`. -/
theorem not_isSymmUnimodal_asymmetric :
    ¬ IsSymmUnimodal (fun x : ℤ ↦ if x = 1 then (1 : ℝ) else 0) := by
  intro h; have hsym := h.symm 1; norm_num at hsym

/-- Negative witness: the indicator of `{±1}` is even and nonnegative, yet not nonincreasing on
`ℤ≥0`, so it fails `IsSymmUnimodal`. -/
theorem not_isSymmUnimodal_nonmonotone :
    ¬ IsSymmUnimodal (fun x : ℤ ↦ if |x| = 1 then (1 : ℝ) else 0) := by
  intro h; have hle := h.2.2 (x := (1 : ℤ)) (y := (0 : ℤ)) (by omega) (by omega); norm_num at hle

/-- Concrete evaluation witness for `d = 2`: `twoSidedGeom 2 0 = 1 / √3`. -/
theorem twoSidedGeom_two_zero_eq : twoSidedGeom 2 0 = 1 / Real.sqrt 3 := by
  rw [twoSidedGeom_apply, twoSidedGeomNorm_def, Int.natAbs_zero, pow_zero, mul_one]; norm_num

end Witnesses

end PaperLib.ProbabilityTheory
