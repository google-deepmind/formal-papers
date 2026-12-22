module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Barycentric Rational Representations, Generality, Froissart Doublets, and Eigenvalue Pencils

This module develops the algebraic foundations of barycentric rational approximation over an
arbitrary field `𝕜`: partial-fraction and polynomial-pair barycentric representations, nodal
interpolation and off-node equivalence, canonical polynomial barycentric weights, full
type-`(n, n)` representation generality, Froissart doublet cancellation and node removal,
`N × N` (`N = n + 1`) generalized eigenvalue pencils for poles and zeros, and concrete rational
and vanishing-weight witnesses.

## Main declarations

* `PaperLib.NumericalAnalysis.barycentricNum`, `PaperLib.NumericalAnalysis.barycentricDen`,
  `PaperLib.NumericalAnalysis.barycentricQuot`, `PaperLib.NumericalAnalysis.barycentricNodeProd`,
  `PaperLib.NumericalAnalysis.barycentricNumPoly`,
  `PaperLib.NumericalAnalysis.barycentricDenPoly`,
  `PaperLib.NumericalAnalysis.barycentricPolyQuot`,
  `PaperLib.NumericalAnalysis.barycentricRatFunc`:
  partial-fraction and polynomial-pair barycentric representations, nodal interpolation, off-node
  equivalence, and `RatFunc 𝕜` partial-fraction identity.
* `PaperLib.NumericalAnalysis.barycentricPolyWeights`,
  `PaperLib.NumericalAnalysis.barycentric_eq_of_natDegree_lt`,
  `PaperLib.NumericalAnalysis.exists_barycentric_weights_of_ratFunc`,
  `PaperLib.NumericalAnalysis.exists_barycentric_weights_of_poly_div`: canonical polynomial
  barycentric weights and representation generality for rational functions of degree `< #s`.
* `PaperLib.NumericalAnalysis.exists_barycentric_erase_of_froissartDoublet`,
  `PaperLib.NumericalAnalysis.barycentricPolePencilA`,
  `PaperLib.NumericalAnalysis.barycentricPolePencilB`,
  `PaperLib.NumericalAnalysis.barycentricZeroPencilA`,
  `PaperLib.NumericalAnalysis.det_barycentricPolePencilA_sub_smul`,
  `PaperLib.NumericalAnalysis.det_barycentricZeroPencilA_sub_smul`,
  `PaperLib.NumericalAnalysis.barycentricDen_eq_zero_iff_exists_generalizedEigenvector`,
  `PaperLib.NumericalAnalysis.barycentricNum_eq_zero_iff_exists_generalizedEigenvector`: Froissart
  doublet removal and `N × N` generalized eigenvalue pencils for poles and zeros.

## References

* William Mitchell, *Two intriguing variants of the AAA algorithm for rational approximation*,
  arXiv:2508.11169 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset Polynomial Matrix

namespace PaperLib.NumericalAnalysis

/-! ### 1. Partial-Fraction and Polynomial-Pair Barycentric Representations -/

section PartialFraction
variable {ι 𝕜 : Type*} [Field 𝕜]

/-- Partial-fraction barycentric numerator `∑ j ∈ s, w j * f j / (x - z j)`. -/
def barycentricNum (s : Finset ι) (z w f : ι → 𝕜) (x : 𝕜) : 𝕜 := ∑ j ∈ s, w j * f j / (x - z j)

/-- Unfolding lemma for `PaperLib.NumericalAnalysis.barycentricNum`. -/
theorem barycentricNum_def (s : Finset ι) (z w f : ι → 𝕜) (x : 𝕜) :
    barycentricNum s z w f x = ∑ j ∈ s, w j * f j / (x - z j) := by rfl

/-- Partial-fraction barycentric denominator `∑ j ∈ s, w j / (x - z j)`. -/
def barycentricDen (s : Finset ι) (z w : ι → 𝕜) (x : 𝕜) : 𝕜 := ∑ j ∈ s, w j / (x - z j)

/-- Unfolding lemma for `PaperLib.NumericalAnalysis.barycentricDen`. -/
theorem barycentricDen_def (s : Finset ι) (z w : ι → 𝕜) (x : 𝕜) :
    barycentricDen s z w x = ∑ j ∈ s, w j / (x - z j) := by rfl

/-- Partial-fraction barycentric quotient `barycentricNum s z w f x / barycentricDen s z w x`. -/
def barycentricQuot (s : Finset ι) (z w f : ι → 𝕜) (x : 𝕜) : 𝕜 :=
  barycentricNum s z w f x / barycentricDen s z w x

/-- Unfolding lemma for `PaperLib.NumericalAnalysis.barycentricQuot`. -/
theorem barycentricQuot_def (s : Finset ι) (z w f : ι → 𝕜) (x : 𝕜) :
    barycentricQuot s z w f x = barycentricNum s z w f x / barycentricDen s z w x := by rfl

/-- Monic nodal product polynomial `∏ k ∈ s, (X - C (z k))` associated with nodes `z` on `s`,
factored directly onto Mathlib's `Lagrange.nodal`. -/
@[expose]
noncomputable def barycentricNodeProd (s : Finset ι) (z : ι → 𝕜) : Polynomial 𝕜 :=
  Lagrange.nodal s z

/-- Unfolding lemma for `PaperLib.NumericalAnalysis.barycentricNodeProd`. -/
theorem barycentricNodeProd_def (s : Finset ι) (z : ι → 𝕜) :
    barycentricNodeProd s z = ∏ k ∈ s, (Polynomial.X - Polynomial.C (z k)) :=
  Lagrange.nodal_eq s z

/-- Expresses `barycentricNum` as `barycentricDen` with product weights `j ↦ w j * f j`. -/
theorem barycentricNum_eq_barycentricDen_mul (s : Finset ι) (z w f : ι → 𝕜) (x : 𝕜) :
    barycentricNum s z w f x = barycentricDen s z (fun j ↦ w j * f j) x := by rfl

/-- Identifies `barycentricNodeProd` with `Lagrange.nodal`. -/
theorem barycentricNodeProd_eq_nodal (s : Finset ι) (z : ι → 𝕜) :
    barycentricNodeProd s z = Lagrange.nodal s z := by rfl

/-- The barycentric numerator over the empty index set is `0`. -/
@[simp, grind =] theorem barycentricNum_empty (z w f : ι → 𝕜) (x : 𝕜) :
    barycentricNum ∅ z w f x = 0 := by simp [barycentricNum_def]

/-- The barycentric denominator over the empty index set is `0`. -/
@[simp, grind =] theorem barycentricDen_empty (z w : ι → 𝕜) (x : 𝕜) :
    barycentricDen ∅ z w x = 0 := by simp [barycentricDen_def]

/-- The barycentric quotient over the empty index set is `0`. -/
@[simp, grind =] theorem barycentricQuot_empty (z w f : ι → 𝕜) (x : 𝕜) :
    barycentricQuot ∅ z w f x = 0 := by simp [barycentricQuot_def]

/-- The nodal product over the empty index set is `1`. -/
@[simp, grind =] theorem barycentricNodeProd_empty (z : ι → 𝕜) :
    barycentricNodeProd ∅ z = 1 := Lagrange.nodal_empty

/-- The barycentric numerator on `{j}` is `w j * f j / (x - z j)`. -/
@[simp, grind =] theorem barycentricNum_singleton (j : ι) (z w f : ι → 𝕜) (x : 𝕜) :
    barycentricNum {j} z w f x = w j * f j / (x - z j) := by simp [barycentricNum_def]

/-- The barycentric denominator on `{j}` is `w j / (x - z j)`. -/
@[simp, grind =] theorem barycentricDen_singleton (j : ι) (z w : ι → 𝕜) (x : 𝕜) :
    barycentricDen {j} z w x = w j / (x - z j) := by simp [barycentricDen_def]

/-- On `{j}` with `w j ≠ 0` and `x ≠ z j`, `barycentricQuot` evaluates to `f j`. -/
@[simp, grind =] theorem barycentricQuot_singleton {j : ι} (z w f : ι → 𝕜) {x : 𝕜}
    (hw : w j ≠ 0) (hx : x ≠ z j) : barycentricQuot {j} z w f x = f j := by
  rw [barycentricQuot_def, barycentricNum_singleton, barycentricDen_singleton,
    div_div_div_cancel_right₀ (sub_ne_zero.mpr hx), mul_div_cancel_left₀ _ hw]

/-- The nodal product on `{j}` is `X - C (z j)`. -/
@[simp, grind =] theorem barycentricNodeProd_singleton (j : ι) (z : ι → 𝕜) :
    barycentricNodeProd {j} z = Polynomial.X - Polynomial.C (z j) := by
  simp [barycentricNodeProd_def]

/-- Scaling all weights by `c` scales `barycentricNum` by `c`. -/
@[simp, grind =] theorem barycentricNum_smul_weights (s : Finset ι) (z : ι → 𝕜) (c : 𝕜)
    (w f : ι → 𝕜) (x : 𝕜) : barycentricNum s z (c • w) f x = c * barycentricNum s z w f x := by
  simp only [barycentricNum_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_assoc, mul_div_assoc]

/-- Scaling all weights by `c` scales `barycentricDen` by `c`. -/
@[simp, grind =] theorem barycentricDen_smul_weights (s : Finset ι) (z : ι → 𝕜) (c : 𝕜)
    (w : ι → 𝕜) (x : 𝕜) : barycentricDen s z (c • w) x = c * barycentricDen s z w x := by
  simp only [barycentricDen_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_div_assoc]

/-- Scaling all weights by `c ≠ 0` leaves `barycentricQuot` invariant. -/
@[simp, grind =] theorem barycentricQuot_smul_weights (s : Finset ι) (z : ι → 𝕜) {c : 𝕜}
    (hc : c ≠ 0) (w f : ι → 𝕜) (x : 𝕜) :
    barycentricQuot s z (c • w) f x = barycentricQuot s z w f x := by
  rw [barycentricQuot_def, barycentricNum_smul_weights, barycentricDen_smul_weights,
    mul_div_mul_left _ _ hc, ← barycentricQuot_def]

/-- For constant data `fun _ ↦ c`, `barycentricNum` equals `c * barycentricDen`. -/
@[simp] theorem barycentricNum_const (s : Finset ι) (z w : ι → 𝕜) (c x : 𝕜) :
    barycentricNum s z w (fun _ ↦ c) x = c * barycentricDen s z w x := by
  simp only [barycentricNum_def, barycentricDen_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm (w j) c, mul_div_assoc]

/-- For constant data `fun _ ↦ c`, `barycentricQuot` reproduces `c` when `barycentricDen ≠ 0`. -/
theorem barycentricQuot_const {s : Finset ι} {z w : ι → 𝕜} (c : 𝕜) {x : 𝕜}
    (hden : barycentricDen s z w x ≠ 0) : barycentricQuot s z w (fun _ ↦ c) x = c := by
  rw [barycentricQuot_def, barycentricNum_const, mul_div_cancel_right₀ c hden]

/-- The degree of `barycentricNodeProd s z` is `#s`. -/
@[simp, grind =] theorem barycentricNodeProd_natDegree (s : Finset ι) (z : ι → 𝕜) :
    (barycentricNodeProd s z).natDegree = #s := Lagrange.natDegree_nodal

/-- The nodal product `barycentricNodeProd s z` is never the zero polynomial. -/
theorem barycentricNodeProd_ne_zero (s : Finset ι) (z : ι → 𝕜) :
    barycentricNodeProd s z ≠ 0 := Lagrange.nodal_ne_zero

/-- Evaluating `barycentricNodeProd s z` at `x` yields `∏ k ∈ s, (x - z k)`. -/
@[simp, grind =] theorem barycentricNodeProd_eval (s : Finset ι) (z : ι → 𝕜) (x : 𝕜) :
    (barycentricNodeProd s z).eval x = ∏ k ∈ s, (x - z k) := Lagrange.eval_nodal

/-- Away from `z '' s`, `barycentricNodeProd s z` evaluates to a nonzero element of `𝕜`. -/
theorem barycentricNodeProd_eval_ne_zero {s : Finset ι} {z : ι → 𝕜} {x : 𝕜}
    (hx : x ∉ z '' s) : (barycentricNodeProd s z).eval x ≠ 0 :=
  Lagrange.eval_nodal_not_at_node fun j hj hxj ↦ hx ⟨j, hj, hxj.symm⟩

end PartialFraction

section PolynomialPair
variable {ι 𝕜 : Type*} [DecidableEq ι] [Field 𝕜]

/-- Cleared-denominator barycentric numerator polynomial
`∑ j ∈ s, C (w j * f j) * ∏ k ∈ s.erase j, (X - C (z k))`. -/
noncomputable def barycentricNumPoly (s : Finset ι) (z w f : ι → 𝕜) : Polynomial 𝕜 :=
  ∑ j ∈ s, Polynomial.C (w j * f j) * ∏ k ∈ s.erase j, (Polynomial.X - Polynomial.C (z k))

/-- Unfolding lemma for `PaperLib.NumericalAnalysis.barycentricNumPoly`. -/
theorem barycentricNumPoly_def (s : Finset ι) (z w f : ι → 𝕜) :
    barycentricNumPoly s z w f =
      ∑ j ∈ s, Polynomial.C (w j * f j) * ∏ k ∈ s.erase j, (Polynomial.X - Polynomial.C (z k)) :=
  by rfl

/-- Cleared-denominator barycentric denominator polynomial
`∑ j ∈ s, C (w j) * ∏ k ∈ s.erase j, (X - C (z k))`. -/
noncomputable def barycentricDenPoly (s : Finset ι) (z w : ι → 𝕜) : Polynomial 𝕜 :=
  ∑ j ∈ s, Polynomial.C (w j) * ∏ k ∈ s.erase j, (Polynomial.X - Polynomial.C (z k))

/-- Unfolding lemma for `PaperLib.NumericalAnalysis.barycentricDenPoly`. -/
theorem barycentricDenPoly_def (s : Finset ι) (z w : ι → 𝕜) :
    barycentricDenPoly s z w =
      ∑ j ∈ s, Polynomial.C (w j) * ∏ k ∈ s.erase j, (Polynomial.X - Polynomial.C (z k)) := by
  rfl

/-- Polynomial-pair barycentric quotient `(barycentricNumPoly).eval x / (barycentricDenPoly).eval x`
extending the partial-fraction quotient across support nodes with nonzero weights. -/
noncomputable def barycentricPolyQuot (s : Finset ι) (z w f : ι → 𝕜) (x : 𝕜) : 𝕜 :=
  (barycentricNumPoly s z w f).eval x / (barycentricDenPoly s z w).eval x

/-- Unfolding lemma for `PaperLib.NumericalAnalysis.barycentricPolyQuot`. -/
theorem barycentricPolyQuot_def (s : Finset ι) (z w f : ι → 𝕜) (x : 𝕜) :
    barycentricPolyQuot s z w f x =
      (barycentricNumPoly s z w f).eval x / (barycentricDenPoly s z w).eval x := by rfl

/-- Canonical rational function in `RatFunc 𝕜` represented by the barycentric polynomial pair. -/
noncomputable def barycentricRatFunc (s : Finset ι) (z w f : ι → 𝕜) : RatFunc 𝕜 :=
  algebraMap (Polynomial 𝕜) (RatFunc 𝕜) (barycentricNumPoly s z w f) /
    algebraMap (Polynomial 𝕜) (RatFunc 𝕜) (barycentricDenPoly s z w)

/-- Unfolding lemma for `PaperLib.NumericalAnalysis.barycentricRatFunc`. -/
theorem barycentricRatFunc_def (s : Finset ι) (z w f : ι → 𝕜) :
    barycentricRatFunc s z w f =
      algebraMap (Polynomial 𝕜) (RatFunc 𝕜) (barycentricNumPoly s z w f) /
        algebraMap (Polynomial 𝕜) (RatFunc 𝕜) (barycentricDenPoly s z w) := by rfl

/-- Expresses `barycentricNumPoly` as `barycentricDenPoly` with product weights `j ↦ w j * f j`. -/
theorem barycentricNumPoly_eq_barycentricDenPoly_mul (s : Finset ι) (z w f : ι → 𝕜) :
    barycentricNumPoly s z w f = barycentricDenPoly s z (fun j ↦ w j * f j) := by rfl

/-- Erasing an index `k` of zero weight leaves `barycentricDen` unchanged. -/
@[simp, grind =] theorem barycentricDen_erase_of_weight_zero (s : Finset ι) (z : ι → 𝕜)
    {w : ι → 𝕜} {k : ι} (hw : w k = 0) (x : 𝕜) :
    barycentricDen (s.erase k) z w x = barycentricDen s z w x := by
  by_cases hk : k ∈ s
  · rw [barycentricDen_def, barycentricDen_def, ← Finset.add_sum_erase _ _ hk, hw, zero_div,
      zero_add]
  · rw [Finset.erase_eq_of_notMem hk]

/-- Erasing an index `k` of zero weight leaves `barycentricNum` unchanged. -/
@[simp, grind =] theorem barycentricNum_erase_of_weight_zero (s : Finset ι) (z : ι → 𝕜)
    {w : ι → 𝕜} (f : ι → 𝕜) {k : ι} (hw : w k = 0) (x : 𝕜) :
    barycentricNum (s.erase k) z w f x = barycentricNum s z w f x :=
  barycentricDen_erase_of_weight_zero s z (by simp [hw]) x

/-- Erasing an index `k` of zero weight leaves `barycentricQuot` unchanged. -/
@[simp, grind =] theorem barycentricQuot_erase_of_weight_zero (s : Finset ι) (z : ι → 𝕜)
    {w : ι → 𝕜} (f : ι → 𝕜) {k : ι} (hw : w k = 0) (x : 𝕜) :
    barycentricQuot (s.erase k) z w f x = barycentricQuot s z w f x := by
  rw [barycentricQuot_def, barycentricNum_erase_of_weight_zero _ _ _ hw,
    barycentricDen_erase_of_weight_zero _ _ hw, ← barycentricQuot_def]

/-- The barycentric numerator polynomial over the empty index set is `0`. -/
@[simp, grind =] theorem barycentricNumPoly_empty (z w f : ι → 𝕜) :
    barycentricNumPoly ∅ z w f = 0 := by simp [barycentricNumPoly_def]

/-- The barycentric denominator polynomial over the empty index set is `0`. -/
@[simp, grind =] theorem barycentricDenPoly_empty (z w : ι → 𝕜) :
    barycentricDenPoly ∅ z w = 0 := by simp [barycentricDenPoly_def]

/-- The polynomial barycentric quotient over the empty index set is `0`. -/
@[simp, grind =] theorem barycentricPolyQuot_empty (z w f : ι → 𝕜) (x : 𝕜) :
    barycentricPolyQuot ∅ z w f x = 0 := by simp [barycentricPolyQuot_def]

/-- The barycentric rational function over the empty index set is `0`. -/
@[simp, grind =] theorem barycentricRatFunc_empty (z w f : ι → 𝕜) :
    barycentricRatFunc ∅ z w f = 0 := by simp [barycentricRatFunc_def]

/-- The barycentric numerator polynomial on `{j}` is `C (w j * f j)`. -/
@[simp, grind =] theorem barycentricNumPoly_singleton (j : ι) (z w f : ι → 𝕜) :
    barycentricNumPoly {j} z w f = Polynomial.C (w j * f j) := by simp [barycentricNumPoly_def]

/-- The barycentric denominator polynomial on `{j}` is `C (w j)`. -/
@[simp, grind =] theorem barycentricDenPoly_singleton (j : ι) (z w : ι → 𝕜) :
    barycentricDenPoly {j} z w = Polynomial.C (w j) := by simp [barycentricDenPoly_def]

/-- On `{j}` with `w j ≠ 0`, `barycentricPolyQuot` evaluates identically to `f j`. -/
@[simp, grind =] theorem barycentricPolyQuot_singleton {j : ι} (z w f : ι → 𝕜) (x : 𝕜)
    (hw : w j ≠ 0) : barycentricPolyQuot {j} z w f x = f j := by
  rw [barycentricPolyQuot_def, barycentricNumPoly_singleton, barycentricDenPoly_singleton,
    Polynomial.eval_C, Polynomial.eval_C, mul_div_cancel_left₀ _ hw]

private theorem ratFunc_C_ne_zero {c : 𝕜} (hc : c ≠ 0) : RatFunc.C c ≠ 0 :=
  (map_ne_zero_iff (RatFunc.C (K := 𝕜)) RatFunc.C_injective).mpr hc

/-- On `{j}` with `w j ≠ 0`, `barycentricRatFunc` equals `RatFunc.C (f j)`. -/
@[simp, grind =] theorem barycentricRatFunc_singleton {j : ι} (z w f : ι → 𝕜) (hw : w j ≠ 0) :
    barycentricRatFunc {j} z w f = RatFunc.C (f j) := by
  rw [barycentricRatFunc_def, barycentricNumPoly_singleton, barycentricDenPoly_singleton,
    RatFunc.algebraMap_C, RatFunc.algebraMap_C, map_mul,
    mul_div_cancel_left₀ _ (ratFunc_C_ne_zero hw)]

/-- Scaling all weights by `c` scales `barycentricDenPoly` by `C c`. -/
@[simp, grind =] theorem barycentricDenPoly_smul_weights (s : Finset ι) (z : ι → 𝕜) (c : 𝕜)
    (w : ι → 𝕜) : barycentricDenPoly s z (c • w) = Polynomial.C c * barycentricDenPoly s z w := by
  simp only [barycentricDenPoly_def, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]

/-- Scaling all weights by `c` scales `barycentricNumPoly` by `C c`. -/
@[simp, grind =] theorem barycentricNumPoly_smul_weights (s : Finset ι) (z : ι → 𝕜) (c : 𝕜)
    (w f : ι → 𝕜) :
    barycentricNumPoly s z (c • w) f = Polynomial.C c * barycentricNumPoly s z w f := by
  rw [barycentricNumPoly_eq_barycentricDenPoly_mul, barycentricNumPoly_eq_barycentricDenPoly_mul,
    ← barycentricDenPoly_smul_weights]
  congr 1; ext j; exact mul_assoc c (w j) (f j)

/-- Scaling all weights by `c ≠ 0` leaves `barycentricPolyQuot` invariant. -/
@[simp, grind =] theorem barycentricPolyQuot_smul_weights (s : Finset ι) (z : ι → 𝕜) {c : 𝕜}
    (hc : c ≠ 0) (w f : ι → 𝕜) (x : 𝕜) :
    barycentricPolyQuot s z (c • w) f x = barycentricPolyQuot s z w f x := by
  rw [barycentricPolyQuot_def, barycentricNumPoly_smul_weights, barycentricDenPoly_smul_weights,
    Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, mul_div_mul_left _ _ hc,
    ← barycentricPolyQuot_def]

/-- Scaling all weights by `c ≠ 0` leaves `barycentricRatFunc` invariant. -/
@[simp, grind =] theorem barycentricRatFunc_smul_weights (s : Finset ι) (z : ι → 𝕜) {c : 𝕜}
    (hc : c ≠ 0) (w f : ι → 𝕜) : barycentricRatFunc s z (c • w) f = barycentricRatFunc s z w f := by
  rw [barycentricRatFunc_def, barycentricNumPoly_smul_weights, barycentricDenPoly_smul_weights,
    map_mul, map_mul, RatFunc.algebraMap_C, mul_div_mul_left _ _ (ratFunc_C_ne_zero hc),
    ← barycentricRatFunc_def]

/-- When `k ∈ s` has `w k = 0`, `barycentricDenPoly s z w` factors off `(X - C (z k))`. -/
theorem barycentricDenPoly_eq_mul_erase_of_weight_zero {s : Finset ι} (z : ι → 𝕜) {w : ι → 𝕜}
    {k : ι} (hk : k ∈ s) (hw : w k = 0) :
    barycentricDenPoly s z w =
      (Polynomial.X - Polynomial.C (z k)) * barycentricDenPoly (s.erase k) z w := by
  rw [barycentricDenPoly_def, ← Finset.add_sum_erase _ _ hk, hw, map_zero, zero_mul, zero_add,
    barycentricDenPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hkj : k ∈ s.erase j := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1.symm, hk⟩
  rw [← Finset.mul_prod_erase (s.erase j) _ hkj, Finset.erase_right_comm, ← mul_assoc,
    mul_comm (Polynomial.C (w j)), mul_assoc]

/-- When `k ∈ s` has `w k = 0`, `barycentricNumPoly s z w f` factors off `(X - C (z k))`. -/
theorem barycentricNumPoly_eq_mul_erase_of_weight_zero {s : Finset ι} (z : ι → 𝕜) {w : ι → 𝕜}
    (f : ι → 𝕜) {k : ι} (hk : k ∈ s) (hw : w k = 0) :
    barycentricNumPoly s z w f =
      (Polynomial.X - Polynomial.C (z k)) * barycentricNumPoly (s.erase k) z w f :=
  barycentricDenPoly_eq_mul_erase_of_weight_zero z hk (by simp [hw])

/-- Away from `z k`, erasing an index `k` of zero weight leaves `barycentricPolyQuot` unchanged. -/
theorem barycentricPolyQuot_erase_of_weight_zero (s : Finset ι) (z : ι → 𝕜) {w : ι → 𝕜}
    (f : ι → 𝕜) {k : ι} (hw : w k = 0) {x : 𝕜} (hx : x ≠ z k) :
    barycentricPolyQuot (s.erase k) z w f x = barycentricPolyQuot s z w f x := by
  by_cases hk : k ∈ s
  · have hxz : (Polynomial.X - Polynomial.C (z k)).eval x ≠ 0 := by simpa [sub_eq_zero] using hx
    rw [barycentricPolyQuot_def, barycentricPolyQuot_def,
      barycentricNumPoly_eq_mul_erase_of_weight_zero z f hk hw,
      barycentricDenPoly_eq_mul_erase_of_weight_zero z hk hw,
      Polynomial.eval_mul, Polynomial.eval_mul, mul_div_mul_left _ _ hxz]
  · rw [Finset.erase_eq_of_notMem hk]

/-- Erasing an index `k` of zero weight leaves `barycentricRatFunc` unchanged in `RatFunc 𝕜`. -/
@[simp, grind =] theorem barycentricRatFunc_erase_of_weight_zero (s : Finset ι) (z : ι → 𝕜)
    {w : ι → 𝕜} (f : ι → 𝕜) {k : ι} (hw : w k = 0) :
    barycentricRatFunc (s.erase k) z w f = barycentricRatFunc s z w f := by
  by_cases hk : k ∈ s
  · have hlin : algebraMap (Polynomial 𝕜) (RatFunc 𝕜) (Polynomial.X - Polynomial.C (z k)) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero (z k))
    rw [barycentricRatFunc_def, barycentricRatFunc_def,
      barycentricNumPoly_eq_mul_erase_of_weight_zero z f hk hw,
      barycentricDenPoly_eq_mul_erase_of_weight_zero z hk hw,
      map_mul, map_mul, mul_div_mul_left _ _ hlin]
  · rw [Finset.erase_eq_of_notMem hk]

/-- For nonempty `s`, `barycentricDenPoly s z w` has degree strictly less than `#s`. -/
theorem barycentricDenPoly_natDegree_lt {s : Finset ι} (hs : s.Nonempty) (z w : ι → 𝕜) :
    (barycentricDenPoly s z w).natDegree < #s := by
  refine lt_of_le_of_lt (Polynomial.natDegree_sum_le s _) ?_
  rw [Finset.fold_max_lt]; refine ⟨hs.card_pos, fun j hj ↦ ?_⟩
  dsimp only [Function.comp_apply]
  refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_le (w j) _) ?_
  change (Lagrange.nodal (s.erase j) z).natDegree < #s
  rw [Lagrange.natDegree_nodal, Finset.card_erase_of_mem hj]
  exact Nat.pred_lt (Finset.card_ne_zero_of_mem hj)

/-- For nonempty `s`, `barycentricNumPoly s z w f` has degree strictly less than `#s`. -/
theorem barycentricNumPoly_natDegree_lt {s : Finset ι} (hs : s.Nonempty) (z w f : ι → 𝕜) :
    (barycentricNumPoly s z w f).natDegree < #s :=
  barycentricDenPoly_natDegree_lt hs z (fun j ↦ w j * f j)

/-- Evaluating `barycentricDenPoly s z w` at `z j` (`j ∈ s`) yields
`w j * ∏ k ∈ s.erase j, (z j - z k)`. -/
theorem barycentricDenPoly_eval_node {s : Finset ι} (z w : ι → 𝕜) {j : ι} (hj : j ∈ s) :
    (barycentricDenPoly s z w).eval (z j) = w j * ∏ k ∈ s.erase j, (z j - z k) := by
  rw [barycentricDenPoly_def, Polynomial.eval_finsetSum, ← Finset.add_sum_erase _ _ hj,
    Finset.sum_eq_zero fun i hi ↦ by
      rw [Polynomial.eval_mul, Polynomial.eval_C]
      exact mul_eq_zero_of_right _ (Lagrange.eval_nodal_at_node
        (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1.symm, hj⟩)),
    add_zero, Polynomial.eval_mul, Polynomial.eval_C]
  exact congrArg (w j * ·) (@Lagrange.eval_nodal 𝕜 _ _ (s.erase j) z (z j))

/-- Evaluating `barycentricNumPoly s z w f` at `z j` (`j ∈ s`) yields
`w j * f j * ∏ k ∈ s.erase j, (z j - z k)`. -/
theorem barycentricNumPoly_eval_node {s : Finset ι} (z w f : ι → 𝕜) {j : ι} (hj : j ∈ s) :
    (barycentricNumPoly s z w f).eval (z j) = w j * f j * ∏ k ∈ s.erase j, (z j - z k) :=
  barycentricDenPoly_eval_node z (fun i ↦ w i * f i) hj

private theorem prod_erase_sub_ne_zero {s : Finset ι} {z : ι → 𝕜} (hz : Set.InjOn z s)
    {j : ι} (hj : j ∈ s) : ∏ k ∈ s.erase j, (z j - z k) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun k hk ↦ by
    rcases Finset.mem_erase.mp hk with ⟨hkj, hks⟩
    exact sub_ne_zero.mpr fun heq ↦ hkj (hz hks hj heq.symm)

/-- When `Set.InjOn z s` and `w j ≠ 0` for `j ∈ s`, `barycentricDenPoly s z w` is nonzero. -/
theorem barycentricDenPoly_ne_zero {s : Finset ι} {z : ι → 𝕜} (hz : Set.InjOn z s)
    {w : ι → 𝕜} {j : ι} (hj : j ∈ s) (hw : w j ≠ 0) : barycentricDenPoly s z w ≠ 0 := fun h0 ↦
  mul_ne_zero hw (prod_erase_sub_ne_zero hz hj)
    (by simpa [h0] using (barycentricDenPoly_eval_node z w hj).symm)

/-- At any node `z j` (`j ∈ s`) with `Set.InjOn z s` and `w j ≠ 0`, `barycentricPolyQuot` equals
`f j`. -/
theorem barycentricPolyQuot_eval_node {s : Finset ι} {z : ι → 𝕜} (hz : Set.InjOn z s)
    {w : ι → 𝕜} (f : ι → 𝕜) {j : ι} (hj : j ∈ s) (hw : w j ≠ 0) :
    barycentricPolyQuot s z w f (z j) = f j := by
  rw [barycentricPolyQuot_def, barycentricNumPoly_eval_node z w f hj,
    barycentricDenPoly_eval_node z w hj, mul_div_mul_right _ _ (prod_erase_sub_ne_zero hz hj),
    mul_div_cancel_left₀ _ hw]

/-- Off `z '' s`, `barycentricDenPoly` evaluates to `barycentricNodeProd * barycentricDen`. -/
theorem barycentricDenPoly_eval_eq_mul {s : Finset ι} {z : ι → 𝕜} (w : ι → 𝕜) {x : 𝕜}
    (hx : x ∉ z '' s) :
    (barycentricDenPoly s z w).eval x =
      (barycentricNodeProd s z).eval x * barycentricDen s z w x := by
  rw [barycentricDenPoly_def, barycentricDen_def, Polynomial.eval_finsetSum,
    barycentricNodeProd_eval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hxj : x - z j ≠ 0 := sub_ne_zero.mpr fun h ↦ hx ⟨j, hj, h.symm⟩
  rw [Polynomial.eval_mul, Polynomial.eval_C]
  change w j * (Lagrange.nodal (s.erase j) z).eval x = _
  rw [Lagrange.eval_nodal, ← Finset.mul_prod_erase s (fun k ↦ x - z k) hj,
    mul_comm (x - z j), mul_assoc, mul_div_cancel₀ _ hxj, mul_comm]

/-- Off `z '' s`, `barycentricNumPoly` evaluates to `barycentricNodeProd * barycentricNum`. -/
theorem barycentricNumPoly_eval_eq_mul {s : Finset ι} {z : ι → 𝕜} (w f : ι → 𝕜) {x : 𝕜}
    (hx : x ∉ z '' s) :
    (barycentricNumPoly s z w f).eval x =
      (barycentricNodeProd s z).eval x * barycentricNum s z w f x :=
  barycentricDenPoly_eval_eq_mul (fun j ↦ w j * f j) hx

/-- Off `z '' s`, `barycentricPolyQuot` coincides with `barycentricQuot`. -/
theorem barycentricPolyQuot_eq_barycentricQuot {s : Finset ι} {z : ι → 𝕜} (w f : ι → 𝕜) {x : 𝕜}
    (hx : x ∉ z '' s) : barycentricPolyQuot s z w f x = barycentricQuot s z w f x := by
  rw [barycentricPolyQuot_def, barycentricNumPoly_eval_eq_mul w f hx,
    barycentricDenPoly_eval_eq_mul w hx,
    mul_div_mul_left _ _ (barycentricNodeProd_eval_ne_zero hx), ← barycentricQuot_def]

/-- Off `z '' s`, `barycentricDenPoly` vanishes at `x` iff `barycentricDen` vanishes at `x`. -/
theorem barycentricDenPoly_eval_eq_zero_iff {s : Finset ι} {z : ι → 𝕜} (w : ι → 𝕜) {x : 𝕜}
    (hx : x ∉ z '' s) : (barycentricDenPoly s z w).eval x = 0 ↔ barycentricDen s z w x = 0 := by
  rw [barycentricDenPoly_eval_eq_mul w hx,
    mul_eq_zero_iff_left (barycentricNodeProd_eval_ne_zero hx)]

/-- Off `z '' s`, `barycentricNumPoly` vanishes at `x` iff `barycentricNum` vanishes at `x`. -/
theorem barycentricNumPoly_eval_eq_zero_iff {s : Finset ι} {z : ι → 𝕜} (w f : ι → 𝕜) {x : 𝕜}
    (hx : x ∉ z '' s) : (barycentricNumPoly s z w f).eval x = 0 ↔ barycentricNum s z w f x = 0 :=
  barycentricDenPoly_eval_eq_zero_iff (fun j ↦ w j * f j) hx

private theorem algebraMap_barycentricDenPoly_eq_mul (s : Finset ι) (z w : ι → 𝕜) :
    algebraMap (Polynomial 𝕜) (RatFunc 𝕜) (barycentricDenPoly s z w) =
      algebraMap (Polynomial 𝕜) (RatFunc 𝕜) (Lagrange.nodal s z) *
        ∑ j ∈ s, RatFunc.C (w j) / (RatFunc.X - RatFunc.C (z j)) := by
  rw [barycentricDenPoly_def, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hlin : RatFunc.X - RatFunc.C (z j) ≠ 0 := by
    rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
    exact RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero (z j))
  have hnodal : algebraMap (Polynomial 𝕜) (RatFunc 𝕜) (Lagrange.nodal s z) =
      (RatFunc.X - RatFunc.C (z j)) * algebraMap (Polynomial 𝕜) (RatFunc 𝕜)
        (∏ k ∈ s.erase j, (Polynomial.X - Polynomial.C (z k))) := by
    rw [Lagrange.nodal_eq_mul_nodal_erase hj, Lagrange.nodal_eq, map_mul, map_sub,
      RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [map_mul, RatFunc.algebraMap_C, hnodal, mul_comm (RatFunc.X - RatFunc.C (z j)),
    mul_assoc, mul_div_cancel₀ _ hlin, mul_comm]

/-- Equivalence in `RatFunc 𝕜` between `barycentricRatFunc` and the partial-fraction quotient. -/
theorem barycentricRatFunc_eq_div_sum (s : Finset ι) (z w f : ι → 𝕜) :
    barycentricRatFunc s z w f =
      (∑ j ∈ s, RatFunc.C (w j * f j) / (RatFunc.X - RatFunc.C (z j))) /
        (∑ j ∈ s, RatFunc.C (w j) / (RatFunc.X - RatFunc.C (z j))) := by
  rw [barycentricRatFunc_def, barycentricNumPoly_eq_barycentricDenPoly_mul,
    algebraMap_barycentricDenPoly_eq_mul s z (fun j ↦ w j * f j),
    algebraMap_barycentricDenPoly_eq_mul s z w,
    mul_div_mul_left _ _ (RatFunc.algebraMap_ne_zero Lagrange.nodal_ne_zero)]

/-- For constant data `fun _ ↦ c`, `barycentricNumPoly` equals `C c * barycentricDenPoly`. -/
@[simp] theorem barycentricNumPoly_const (s : Finset ι) (z w : ι → 𝕜) (c : 𝕜) :
    barycentricNumPoly s z w (fun _ ↦ c) = Polynomial.C c * barycentricDenPoly s z w := by
  simp only [barycentricNumPoly_def, barycentricDenPoly_def, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [mul_comm (Polynomial.C (w j)) (Polynomial.C c), mul_assoc]

/-- For constant data `fun _ ↦ c`, `barycentricPolyQuot` reproduces `c` when `denPoly.eval ≠ 0`. -/
theorem barycentricPolyQuot_const {s : Finset ι} {z w : ι → 𝕜} (c : 𝕜) {x : 𝕜}
    (hden : (barycentricDenPoly s z w).eval x ≠ 0) :
    barycentricPolyQuot s z w (fun _ ↦ c) x = c := by
  rw [barycentricPolyQuot_def, barycentricNumPoly_const, Polynomial.eval_mul, Polynomial.eval_C,
    mul_div_cancel_right₀ c hden]

/-- For constant data `fun _ ↦ c`, `barycentricRatFunc` equals `RatFunc.C c` when `denPoly ≠ 0`. -/
theorem barycentricRatFunc_const {s : Finset ι} {z w : ι → 𝕜} (c : 𝕜)
    (hden : barycentricDenPoly s z w ≠ 0) : barycentricRatFunc s z w (fun _ ↦ c) = RatFunc.C c := by
  rw [barycentricRatFunc_def, barycentricNumPoly_const, map_mul, RatFunc.algebraMap_C,
    mul_div_cancel_right₀ _ (RatFunc.algebraMap_ne_zero hden)]

end PolynomialPair

/-! ### 2. Canonical Polynomial Weights and Rational Representation Generality -/

section Generality
variable {ι 𝕜 : Type*} [DecidableEq ι] [Field 𝕜]

/-- Canonical polynomial barycentric weights `(∏ k ∈ s.erase j, (z j - z k))⁻¹`, factored
directly onto Mathlib's `Lagrange.nodalWeight`. -/
@[expose]
def barycentricPolyWeights (s : Finset ι) (z : ι → 𝕜) (j : ι) : 𝕜 :=
  Lagrange.nodalWeight s z j

/-- Unfolding lemma for `PaperLib.NumericalAnalysis.barycentricPolyWeights`. -/
theorem barycentricPolyWeights_def (s : Finset ι) (z : ι → 𝕜) (j : ι) :
    barycentricPolyWeights s z j = (∏ k ∈ s.erase j, (z j - z k))⁻¹ := by
  rw [barycentricPolyWeights, Lagrange.nodalWeight, Finset.prod_inv_distrib]

/-- Identifies `barycentricPolyWeights` with `Lagrange.nodalWeight`. -/
theorem barycentricPolyWeights_eq_nodalWeight (s : Finset ι) (z : ι → 𝕜) (j : ι) :
    barycentricPolyWeights s z j = Lagrange.nodalWeight s z j := by rfl

/-- Over the empty index set, `barycentricPolyWeights` equals `1`. -/
@[simp, grind =] theorem barycentricPolyWeights_empty (z : ι → 𝕜) (j : ι) :
    barycentricPolyWeights ∅ z j = 1 := by simp [barycentricPolyWeights_def]

/-- On `{j}`, `barycentricPolyWeights` at `j` equals `1`. -/
@[simp, grind =] theorem barycentricPolyWeights_singleton (z : ι → 𝕜) (j : ι) :
    barycentricPolyWeights {j} z j = 1 := by simp [barycentricPolyWeights_def]

/-- For pairwise distinct nodes `Set.InjOn z s` and `j ∈ s`, `barycentricPolyWeights s z j ≠ 0`. -/
theorem barycentricPolyWeights_ne_zero {s : Finset ι} {z : ι → 𝕜} (hz : Set.InjOn z s)
    {j : ι} (hj : j ∈ s) : barycentricPolyWeights s z j ≠ 0 := by
  rw [barycentricPolyWeights_eq_nodalWeight]; exact Lagrange.nodalWeight_ne_zero hz hj

/-- With `barycentricPolyWeights`, `barycentricNumPoly` coincides with `Lagrange.interpolate`. -/
theorem barycentricNumPoly_polyWeights_eq_interpolate (s : Finset ι) (z f : ι → 𝕜) :
    barycentricNumPoly s z (barycentricPolyWeights s z) f = Lagrange.interpolate s z f := by
  rw [barycentricNumPoly_def, Lagrange.interpolate_eq_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [barycentricPolyWeights_def, mul_comm _ (f j), ← div_eq_mul_inv]

/-- For nonempty `s` and injective `z` on `s`, `barycentricDenPoly` with `barycentricPolyWeights`
is identically equal to `1`. -/
theorem barycentricDenPoly_polyWeights_eq_one {s : Finset ι} (hs : s.Nonempty) {z : ι → 𝕜}
    (hz : Set.InjOn z s) : barycentricDenPoly s z (barycentricPolyWeights s z) = 1 := by
  have h1 : barycentricDenPoly s z (barycentricPolyWeights s z) =
      barycentricNumPoly s z (barycentricPolyWeights s z) 1 := by
    simp [barycentricNumPoly_def, barycentricDenPoly_def]
  rw [h1, barycentricNumPoly_polyWeights_eq_interpolate, Lagrange.interpolate_one hz hs]

/-- For nonempty `s` and injective `z` on `s`, `barycentricPolyQuot` with `barycentricPolyWeights`
evaluates `(Lagrange.interpolate s z f).eval x` at every `x : 𝕜`. -/
theorem barycentricPolyQuot_polyWeights_eq_eval {s : Finset ι} (hs : s.Nonempty) {z : ι → 𝕜}
    (hz : Set.InjOn z s) (f : ι → 𝕜) (x : 𝕜) :
    barycentricPolyQuot s z (barycentricPolyWeights s z) f x =
      (Lagrange.interpolate s z f).eval x := by
  rw [barycentricPolyQuot_def, barycentricNumPoly_polyWeights_eq_interpolate,
    barycentricDenPoly_polyWeights_eq_one hs hz, Polynomial.eval_one, div_one]

private theorem degree_lt_card_of_natDegree_lt {p : Polynomial 𝕜} {n : ℕ} (hp : p.natDegree < n) :
    p.degree < n := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  · rw [Polynomial.degree_eq_natDegree hp0]; exact WithBot.coe_lt_coe.mpr hp

/-- **Exact polynomial-pair barycentric representation**: if `z` is injective on `s`, `p` and `q`
have `natDegree < #s`, `q` never vanishes on `z '' s`, and `f j = p.eval (z j) / q.eval (z j)` on
`s`, then `w j = q.eval (z j) * barycentricPolyWeights s z j` is nonzero on `s` and satisfies
`barycentricNumPoly s z w f = p` and `barycentricDenPoly s z w = q`. -/
theorem barycentric_eq_of_natDegree_lt {s : Finset ι} {z : ι → 𝕜} (hz : Set.InjOn z s)
    {p q : Polynomial 𝕜} (hp : p.natDegree < #s) (hq : q.natDegree < #s)
    (hq_nz : ∀ j ∈ s, q.eval (z j) ≠ 0) {f : ι → 𝕜}
    (hf : ∀ j ∈ s, f j = p.eval (z j) / q.eval (z j)) :
    let w : ι → 𝕜 := fun j ↦ q.eval (z j) * barycentricPolyWeights s z j
    (∀ j ∈ s, w j ≠ 0) ∧ barycentricNumPoly s z w f = p ∧ barycentricDenPoly s z w = q := by
  dsimp only
  refine ⟨fun j hj ↦ mul_ne_zero (hq_nz j hj) (barycentricPolyWeights_ne_zero hz hj), ?_, ?_⟩
  · rw [show barycentricNumPoly s z (fun j ↦ q.eval (z j) * barycentricPolyWeights s z j) f =
        barycentricNumPoly s z (barycentricPolyWeights s z) (fun j ↦ p.eval (z j)) from
      Finset.sum_congr rfl fun j hj ↦ by
        dsimp only
        rw [hf j hj, mul_comm (q.eval (z j)), mul_assoc, mul_div_cancel₀ _ (hq_nz j hj)],
      barycentricNumPoly_polyWeights_eq_interpolate]
    exact (Lagrange.eq_interpolate hz (degree_lt_card_of_natDegree_lt hp)).symm
  · rw [show barycentricDenPoly s z (fun j ↦ q.eval (z j) * barycentricPolyWeights s z j) =
        barycentricNumPoly s z (barycentricPolyWeights s z) (fun j ↦ q.eval (z j)) from
      Finset.sum_congr rfl fun j _ ↦ by dsimp only; rw [mul_comm (q.eval (z j))],
      barycentricNumPoly_polyWeights_eq_interpolate]
    exact (Lagrange.eq_interpolate hz (degree_lt_card_of_natDegree_lt hq)).symm

/-- **Generality of barycentric rational representations (`RatFunc` form)**: every `r : RatFunc 𝕜`
with `r.num.natDegree < #s`, `r.denom.natDegree < #s`, and `r.denom.eval (z j) ≠ 0` on pairwise
distinct nodes `z` on `s` admits nonzero weights `w` on `s` with `barycentricRatFunc s z w f = r`,
`barycentricNumPoly s z w f = r.num`, and `barycentricDenPoly s z w = r.denom`. -/
theorem exists_barycentric_weights_of_ratFunc {s : Finset ι} {z : ι → 𝕜} (hz : Set.InjOn z s)
    {r : RatFunc 𝕜} (hnum : r.num.natDegree < #s) (hden : r.denom.natDegree < #s)
    (hden_nz : ∀ j ∈ s, r.denom.eval (z j) ≠ 0) {f : ι → 𝕜}
    (hf : ∀ j ∈ s, f j = r.num.eval (z j) / r.denom.eval (z j)) :
    ∃ w : ι → 𝕜, (∀ j ∈ s, w j ≠ 0) ∧ barycentricRatFunc s z w f = r ∧
      barycentricNumPoly s z w f = r.num ∧ barycentricDenPoly s z w = r.denom := by
  obtain ⟨hw, hnp, hdp⟩ := barycentric_eq_of_natDegree_lt hz hnum hden hden_nz hf
  exact ⟨_, hw, by rw [barycentricRatFunc_def, hnp, hdp, RatFunc.num_div_denom], hnp, hdp⟩

/-- **Generality of barycentric rational representations (unreduced polynomial quotient form)**:
for any `p, q : Polynomial 𝕜` with `q ≠ 0`, `p.natDegree < #s`, and `q.natDegree < #s` whose
reduced quotient `r = algebraMap p / algebraMap q` has no poles on `z '' s` and reduced nodal
values `f j`, there exist nonzero weights `w` on `s` representing `r` with
`barycentricNumPoly s z w f = r.num` and `barycentricDenPoly s z w = r.denom`. -/
theorem exists_barycentric_weights_of_poly_div {s : Finset ι} {z : ι → 𝕜} (hz : Set.InjOn z s)
    {p q : Polynomial 𝕜} (hq : q ≠ 0) (hp_deg : p.natDegree < #s) (hq_deg : q.natDegree < #s)
    (hden_nz : ∀ j ∈ s, (algebraMap (Polynomial 𝕜) (RatFunc 𝕜) p /
      algebraMap (Polynomial 𝕜) (RatFunc 𝕜) q).denom.eval (z j) ≠ 0)
    {f : ι → 𝕜} (hf : ∀ j ∈ s, f j =
      (algebraMap (Polynomial 𝕜) (RatFunc 𝕜) p /
        algebraMap (Polynomial 𝕜) (RatFunc 𝕜) q).num.eval (z j) /
      (algebraMap (Polynomial 𝕜) (RatFunc 𝕜) p /
        algebraMap (Polynomial 𝕜) (RatFunc 𝕜) q).denom.eval (z j)) :
    let r := algebraMap (Polynomial 𝕜) (RatFunc 𝕜) p / algebraMap (Polynomial 𝕜) (RatFunc 𝕜) q
    ∃ w : ι → 𝕜, (∀ j ∈ s, w j ≠ 0) ∧ barycentricRatFunc s z w f = r ∧
      barycentricNumPoly s z w f = r.num ∧ barycentricDenPoly s z w = r.denom := by
  dsimp only
  let r := algebraMap (Polynomial 𝕜) (RatFunc 𝕜) p / algebraMap (Polynomial 𝕜) (RatFunc 𝕜) q
  have hr_num : r.num.natDegree < #s := by
    rcases eq_or_ne p 0 with rfl | hp
    · simpa [r] using hp_deg
    · exact lt_of_le_of_lt (Polynomial.natDegree_le_of_dvd (RatFunc.num_div_dvd p hq) hp) hp_deg
  have hr_den : r.denom.natDegree < #s :=
    lt_of_le_of_lt (Polynomial.natDegree_le_of_dvd (RatFunc.denom_div_dvd p q) hq) hq_deg
  exact exists_barycentric_weights_of_ratFunc hz hr_num hr_den hden_nz hf

end Generality

/-! ### 3. Froissart Doublets and `N × N` Generalized Eigenvalue Pencils -/

section FroissartDoublets
variable {ι 𝕜 : Type*} [DecidableEq ι] [Field 𝕜]

/-- **Froissart doublet linear factor and support-point removal**: if `s` is nonempty, `z` is
injective on `s`, all weights `w j` on `s` are nonzero, and `Z ∉ z '' s` satisfies
`barycentricNum s z w f Z = 0` and `barycentricDen s z w Z = 0`, then `1 < #s`, `X - C Z` divides
both `barycentricNumPoly s z w f` and `barycentricDenPoly s z w`, and erasing any `i₀ ∈ s` yields
nonzero weights `w'` on `s.erase i₀` preserving `barycentricRatFunc`, `barycentricQuot`, and
denominator vanishing at all `x ∉ z '' s` with `x ≠ Z`. -/
theorem exists_barycentric_erase_of_froissartDoublet {s : Finset ι} (hs : s.Nonempty)
    {z : ι → 𝕜} (hz : Set.InjOn z s) {w : ι → 𝕜} (hw : ∀ j ∈ s, w j ≠ 0) (f : ι → 𝕜)
    {Z : 𝕜} (hZ : Z ∉ z '' s) (hnumZ : barycentricNum s z w f Z = 0)
    (hdenZ : barycentricDen s z w Z = 0) :
    1 < #s ∧ (Polynomial.X - Polynomial.C Z) ∣ barycentricNumPoly s z w f ∧
      (Polynomial.X - Polynomial.C Z) ∣ barycentricDenPoly s z w ∧
      ∀ i₀ ∈ s, ∃ w' : ι → 𝕜, (∀ j ∈ s.erase i₀, w' j ≠ 0) ∧
        barycentricRatFunc (s.erase i₀) z w' f = barycentricRatFunc s z w f ∧
        (∀ x, x ∉ z '' s → x ≠ Z →
          barycentricQuot (s.erase i₀) z w' f x = barycentricQuot s z w f x ∧
            (barycentricDen (s.erase i₀) z w' x = 0 ↔ barycentricDen s z w x = 0)) := by
  have hcard : 1 < #s := by
    by_contra! hle
    obtain ⟨j₀, hj₀⟩ := hs
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (le_antisymm hle (Finset.card_pos.mpr ⟨j₀, hj₀⟩))
    subst ha; rcases Finset.mem_singleton.mp hj₀ with rfl
    rw [barycentricDen_singleton] at hdenZ
    exact div_ne_zero (hw j₀ (Finset.mem_singleton_self _))
      (sub_ne_zero.mpr fun h ↦ hZ ⟨j₀, Finset.mem_singleton_self _, h.symm⟩) hdenZ
  have hdvd_num : (Polynomial.X - Polynomial.C Z) ∣ barycentricNumPoly s z w f :=
    Polynomial.dvd_iff_isRoot.mpr ((barycentricNumPoly_eval_eq_zero_iff w f hZ).mpr hnumZ)
  have hdvd_den : (Polynomial.X - Polynomial.C Z) ∣ barycentricDenPoly s z w :=
    Polynomial.dvd_iff_isRoot.mpr ((barycentricDenPoly_eval_eq_zero_iff w hZ).mpr hdenZ)
  refine ⟨hcard, hdvd_num, hdvd_den, fun i₀ hi₀ ↦ ?_⟩
  obtain ⟨p₁, hp₁⟩ := hdvd_num; obtain ⟨q₁, hq₁⟩ := hdvd_den
  have hcard_erase_pos : 0 < #(s.erase i₀) := by rw [Finset.card_erase_of_mem hi₀]; omega
  have hz' : Set.InjOn z (s.erase i₀) :=
    hz.mono (Finset.coe_subset.mpr (Finset.erase_subset i₀ s))
  have hlin_ne : Polynomial.X - Polynomial.C Z ≠ 0 := Polynomial.X_sub_C_ne_zero Z
  have hq₁_ne : q₁ ≠ 0 := fun h0 ↦
    barycentricDenPoly_ne_zero hz hi₀ (hw i₀ hi₀) (by simp [hq₁, h0])
  have hq₁_deg : q₁.natDegree < #(s.erase i₀) := by
    have hQ_deg := barycentricDenPoly_natDegree_lt hs z w
    rw [hq₁, Polynomial.natDegree_mul hlin_ne hq₁_ne, Polynomial.natDegree_X_sub_C] at hQ_deg
    rw [Finset.card_erase_of_mem hi₀]; omega
  have hp₁_deg : p₁.natDegree < #(s.erase i₀) := by
    rcases eq_or_ne p₁ 0 with rfl | hp₁_ne
    · simpa using hcard_erase_pos
    · have hP_deg := barycentricNumPoly_natDegree_lt hs z w f
      rw [hp₁, Polynomial.natDegree_mul hlin_ne hp₁_ne, Polynomial.natDegree_X_sub_C] at hP_deg
      rw [Finset.card_erase_of_mem hi₀]; omega
  have hq₁_nz : ∀ j ∈ s.erase i₀, q₁.eval (z j) ≠ 0 := fun j hj ↦ by
    have hjs : j ∈ s := Finset.mem_of_mem_erase hj
    have hQj : (barycentricDenPoly s z w).eval (z j) ≠ 0 := by
      rw [barycentricDenPoly_eval_node z w hjs]
      exact mul_ne_zero (hw j hjs) (prod_erase_sub_ne_zero hz hjs)
    rw [hq₁, Polynomial.eval_mul] at hQj; exact right_ne_zero_of_mul hQj
  have hf' : ∀ j ∈ s.erase i₀, f j = p₁.eval (z j) / q₁.eval (z j) := fun j hj ↦ by
    have hjs : j ∈ s := Finset.mem_of_mem_erase hj
    have hzZ : (Polynomial.X - Polynomial.C Z).eval (z j) ≠ 0 := by
      simpa [sub_eq_zero] using fun heq ↦ hZ ⟨j, hjs, heq⟩
    rw [← barycentricPolyQuot_eval_node hz f hjs (hw j hjs), barycentricPolyQuot_def, hp₁, hq₁,
      Polynomial.eval_mul, Polynomial.eval_mul, mul_div_mul_left _ _ hzZ]
  obtain ⟨hw', hnp', hdp'⟩ := barycentric_eq_of_natDegree_lt hz' hp₁_deg hq₁_deg hq₁_nz hf'
  refine ⟨_, hw', ?_, fun x hx hxZ ↦ ?_⟩
  · rw [barycentricRatFunc_def, barycentricRatFunc_def, hnp', hdp', hp₁, hq₁, map_mul, map_mul,
      mul_div_mul_left _ _ (RatFunc.algebraMap_ne_zero hlin_ne)]
  · have hx' : x ∉ z '' ↑(s.erase i₀) := fun ⟨j, hj, hxj⟩ ↦
      hx ⟨j, Finset.mem_of_mem_erase hj, hxj⟩
    have hxZ' : (Polynomial.X - Polynomial.C Z).eval x ≠ 0 := by simpa [sub_eq_zero] using hxZ
    refine ⟨?_, ?_⟩
    · rw [← barycentricPolyQuot_eq_barycentricQuot _ f hx',
        ← barycentricPolyQuot_eq_barycentricQuot w f hx,
        barycentricPolyQuot_def, barycentricPolyQuot_def, hnp', hdp', hp₁, hq₁,
        Polynomial.eval_mul, Polynomial.eval_mul, mul_div_mul_left _ _ hxZ']
    · rw [← barycentricDenPoly_eval_eq_zero_iff _ hx',
        ← barycentricDenPoly_eval_eq_zero_iff w hx, hdp', hq₁, Polynomial.eval_mul,
        mul_eq_zero_iff_left hxZ']

end FroissartDoublets

section EigenvaluePencils
variable {𝕜 : Type*} [Field 𝕜]

/-- The `N × N` (`N = n + 1`) pole-pencil matrix `A` for barycentric nodes `z` and weights `w`,
with top row `w j` and rows `i ≠ 0` having `-z 0` at `j = 0`, `z i` at `j = i`, and `0` else. -/
def barycentricPolePencilA {n : ℕ} (z w : Fin (n + 1) → 𝕜) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 :=
  Matrix.of fun i j ↦ if i = 0 then w j else if j = 0 then -z 0 else if j = i then z i else 0

/-- Unfolding lemma for `PaperLib.NumericalAnalysis.barycentricPolePencilA`. -/
theorem barycentricPolePencilA_def {n : ℕ} (z w : Fin (n + 1) → 𝕜) (i j : Fin (n + 1)) :
    barycentricPolePencilA z w i j =
      if i = 0 then w j else if j = 0 then -z 0 else if j = i then z i else 0 := by rfl

/-- Top-row entry of `barycentricPolePencilA`. -/
@[simp, grind =] theorem barycentricPolePencilA_apply_zero {n : ℕ} (z w : Fin (n + 1) → 𝕜)
    (j : Fin (n + 1)) : barycentricPolePencilA z w 0 j = w j := by simp [barycentricPolePencilA_def]

/-- Nonzero-row entry of `barycentricPolePencilA`. -/
@[simp, grind =] theorem barycentricPolePencilA_apply_of_ne_zero {n : ℕ} (z w : Fin (n + 1) → 𝕜)
    {i : Fin (n + 1)} (hi : i ≠ 0) (j : Fin (n + 1)) :
    barycentricPolePencilA z w i j = if j = 0 then -z 0 else if j = i then z i else 0 := by
  simp [barycentricPolePencilA_def, hi]

/-- The `N × N` (`N = n + 1`) companion matrix `B` for the barycentric generalized eigenvalue
pencil, with top row `0` and rows `i ≠ 0` having `-1` at `j = 0`, `1` at `j = i`, and `0` else. -/
def barycentricPolePencilB {n : ℕ} (_z : Fin (n + 1) → 𝕜) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 :=
  Matrix.of fun i j ↦ if i = 0 then 0 else if j = 0 then -1 else if j = i then 1 else 0

/-- Unfolding lemma for `PaperLib.NumericalAnalysis.barycentricPolePencilB`. -/
theorem barycentricPolePencilB_def {n : ℕ} (z : Fin (n + 1) → 𝕜) (i j : Fin (n + 1)) :
    barycentricPolePencilB z i j =
      if i = 0 then 0 else if j = 0 then -1 else if j = i then 1 else 0 := by rfl

/-- Top-row entry of `barycentricPolePencilB`. -/
@[simp, grind =] theorem barycentricPolePencilB_apply_zero {n : ℕ} (z : Fin (n + 1) → 𝕜)
    (j : Fin (n + 1)) : barycentricPolePencilB z 0 j = 0 := by simp [barycentricPolePencilB_def]

/-- Nonzero-row entry of `barycentricPolePencilB`. -/
@[simp, grind =] theorem barycentricPolePencilB_apply_of_ne_zero {n : ℕ} (z : Fin (n + 1) → 𝕜)
    {i : Fin (n + 1)} (hi : i ≠ 0) (j : Fin (n + 1)) :
    barycentricPolePencilB z i j = if j = 0 then -1 else if j = i then 1 else 0 := by
  simp [barycentricPolePencilB_def, hi]

/-- The `N × N` (`N = n + 1`) zero-pencil matrix `A` for barycentric nodes `z`, weights `w`, and
data `f`, with top row `w j * f j` and rows `i ≠ 0` matching `barycentricPolePencilA`. -/
def barycentricZeroPencilA {n : ℕ} (z w f : Fin (n + 1) → 𝕜) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 :=
  Matrix.of fun i j ↦ if i = 0 then w j * f j else if j = 0 then -z 0 else if j = i then z i else 0

/-- Unfolding lemma for `PaperLib.NumericalAnalysis.barycentricZeroPencilA`. -/
theorem barycentricZeroPencilA_def {n : ℕ} (z w f : Fin (n + 1) → 𝕜) (i j : Fin (n + 1)) :
    barycentricZeroPencilA z w f i j =
      if i = 0 then w j * f j else if j = 0 then -z 0 else if j = i then z i else 0 := by rfl

/-- Expresses `barycentricZeroPencilA` as `barycentricPolePencilA` with weights `j ↦ w j * f j`. -/
theorem barycentricZeroPencilA_eq_polePencilA {n : ℕ} (z w f : Fin (n + 1) → 𝕜) :
    barycentricZeroPencilA z w f = barycentricPolePencilA z (fun j ↦ w j * f j) := by rfl

/-- Top-row entry of `barycentricZeroPencilA`. -/
@[simp, grind =] theorem barycentricZeroPencilA_apply_zero {n : ℕ} (z w f : Fin (n + 1) → 𝕜)
    (j : Fin (n + 1)) : barycentricZeroPencilA z w f 0 j = w j * f j := by
  simp [barycentricZeroPencilA_def]

/-- Nonzero-row entry of `barycentricZeroPencilA`. -/
@[simp, grind =] theorem barycentricZeroPencilA_apply_of_ne_zero {n : ℕ} (z w f : Fin (n + 1) → 𝕜)
    {i : Fin (n + 1)} (hi : i ≠ 0) (j : Fin (n + 1)) :
    barycentricZeroPencilA z w f i j = if j = 0 then -z 0 else if j = i then z i else 0 := by
  simp [barycentricZeroPencilA_def, hi]

private theorem prod_neg_sub {α : Type*} (s : Finset α) (g : α → 𝕜) :
    (∏ a ∈ s, -g a) = (-1 : 𝕜) ^ #s * ∏ a ∈ s, g a := by
  simp_rw [← neg_one_mul (g _), Finset.prod_mul_distrib, Finset.prod_const]

private theorem succ_succAbove_succ {m : ℕ} (k : Fin (m + 1)) (u : Fin m) :
    k.succ.succAbove u.succ = (k.succAbove u).succ := by
  ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega

private theorem prod_erase_eq_prod_succAbove {m : ℕ} (g : Fin (m + 1) → 𝕜) (j : Fin (m + 1)) :
    ∏ r ∈ Finset.univ.erase j, g r = ∏ x : Fin m, g (j.succAbove x) := by
  have himg : Finset.univ.map j.succAboveEmb = Finset.univ.erase j := by
    ext r; simp [Fin.exists_succAbove_eq_iff]
  rw [← himg, Finset.prod_map]; rfl

/-- **Characteristic determinant of the `N × N` pole pencil**: for all `z, w : Fin (n + 1) → 𝕜`
and `lam : 𝕜`, `det (barycentricPolePencilA z w - lam • barycentricPolePencilB z)` equals
`(-1) ^ n * (barycentricDenPoly Finset.univ z w).eval lam`. -/
theorem det_barycentricPolePencilA_sub_smul {n : ℕ} (z w : Fin (n + 1) → 𝕜) (lam : 𝕜) :
    (barycentricPolePencilA z w - lam • barycentricPolePencilB z).det =
      (-1) ^ n * (barycentricDenPoly Finset.univ z w).eval lam := by
  let M := barycentricPolePencilA z w - lam • barycentricPolePencilB z
  have hM0 : ∀ j, M 0 j = w j := fun j ↦ by simp [M]
  have hM_succ : ∀ (a : Fin n) (j : Fin (n + 1)),
      M a.succ j = if j = 0 then lam - z 0 else if j = a.succ then z a.succ - lam else 0 := by
    intro a j
    simp only [M, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      barycentricPolePencilA_apply_of_ne_zero z w (Fin.succ_ne_zero a),
      barycentricPolePencilB_apply_of_ne_zero z (Fin.succ_ne_zero a)]
    split_ifs <;> ring
  rw [show (barycentricPolePencilA z w - lam • barycentricPolePencilB z) = M from rfl,
    Matrix.det_succ_row_zero, barycentricDenPoly_def, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heval : (Polynomial.C (w j) *
      ∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (z k))).eval lam =
        w j * ∏ k ∈ Finset.univ.erase j, (lam - z k) := by
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    exact congrArg (w j * ·) (@Lagrange.eval_nodal 𝕜 _ _ (Finset.univ.erase j) z lam)
  rw [heval, hM0 j]
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · have hsub0 : M.submatrix Fin.succ (0 : Fin (n + 1)).succAbove =
        Matrix.diagonal (fun a : Fin n ↦ z a.succ - lam) := by
      ext a b; by_cases hab : a = b <;> simp [hM_succ, hab, eq_comm]
    have hprod0 : (∏ a : Fin n, (z a.succ - lam)) =
        (-1 : 𝕜) ^ n * ∏ k ∈ Finset.univ.erase (0 : Fin (n + 1)), (lam - z k) := by
      have hneg : (∏ a : Fin n, (z a.succ - lam)) = ∏ a : Fin n, -(lam - z a.succ) :=
        Finset.prod_congr rfl fun a _ ↦ by ring
      rw [hneg, prod_neg_sub, Finset.card_univ, Fintype.card_fin,
        prod_erase_eq_prod_succAbove (fun r : Fin (n + 1) ↦ lam - z r) 0]; simp
    rw [Fin.val_zero, pow_zero, one_mul, hsub0, Matrix.det_diagonal, hprod0]; ring
  · cases n with
    | zero => exact Fin.elim0 k
    | succ m =>
      let N : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 := M.submatrix Fin.succ k.succ.succAbove
      have hk0 : k.succ.succAbove 0 = 0 := Fin.succAbove_of_castSucc_lt k.succ 0 (Fin.succ_pos k)
      have hN_det : N.det = (-1 : 𝕜) ^ (k : ℕ) * (lam - z 0) *
          ∏ u : Fin m, (z (k.succAbove u).succ - lam) := by
        rw [Matrix.det_succ_row N k, Fin.sum_univ_succ]
        have hN_k0 : N k 0 = lam - z 0 := by simp [N, hk0, hM_succ]
        have hN_ks : ∀ b : Fin m, N k b.succ = 0 := fun b ↦ by
          have hbs0 : k.succ.succAbove b.succ ≠ 0 := by
            rw [succ_succAbove_succ]; exact Fin.succ_ne_zero _
          rw [show N k b.succ = M k.succ (k.succ.succAbove b.succ) from rfl, hM_succ,
            ite_eq_right hbs0, ite_eq_right (Fin.succAbove_ne k.succ b.succ)]
        have hsum0 : (∑ x : Fin m, (-1 : 𝕜) ^ (k + x.succ : ℕ) * N k x.succ *
            (N.submatrix k.succAbove x.succ.succAbove).det) = 0 :=
          Finset.sum_eq_zero fun x _ ↦ by simp [hN_ks x]
        have hsubN : N.submatrix k.succAbove (0 : Fin (m + 1)).succAbove =
            Matrix.diagonal (fun u : Fin m ↦ z (k.succAbove u).succ - lam) := by
          ext u v; change M (k.succAbove u).succ (k.succ.succAbove v.succ) = _
          rw [succ_succAbove_succ, hM_succ, ite_eq_right (Fin.succ_ne_zero _)]
          by_cases huv : u = v
          · subst huv; simp
          · have hvuk : (k.succAbove v).succ ≠ (k.succAbove u).succ := fun h ↦
              huv (Fin.succAbove_right_injective (Fin.succ_inj.mp h)).symm
            rw [ite_eq_right hvuk, Matrix.diagonal_apply_ne _ huv]
        rw [hsum0, add_zero, Fin.val_zero, add_zero, hN_k0, hsubN, Matrix.det_diagonal]
      have hprod_k : (lam - z 0) * (∏ u : Fin m, (z (k.succAbove u).succ - lam)) =
          (-1 : 𝕜) ^ m * ∏ r ∈ Finset.univ.erase k.succ, (lam - z r) := by
        have h1 : (∏ u : Fin m, (z (k.succAbove u).succ - lam)) =
            ∏ u : Fin m, -(lam - z (k.succAbove u).succ) :=
          Finset.prod_congr rfl fun u _ ↦ by ring
        rw [h1, prod_neg_sub, Finset.card_univ, Fintype.card_fin,
          prod_erase_eq_prod_succAbove (fun r : Fin (m + 2) ↦ lam - z r) k.succ,
          Fin.prod_univ_succ]
        simp only [hk0, succ_succAbove_succ]; ring
      have hsign : (-1 : 𝕜) ^ (k.succ : ℕ) * (-1 : 𝕜) ^ (k : ℕ) = -1 := by
        rw [Fin.val_succ, ← pow_add]; exact Odd.neg_one_pow ⟨k, by omega⟩
      change (-1 : 𝕜) ^ (k.succ : ℕ) * w k.succ * N.det = _
      rw [hN_det, show (-1 : 𝕜) ^ (k.succ : ℕ) * w k.succ *
            ((-1 : 𝕜) ^ (k : ℕ) * (lam - z 0) * ∏ u : Fin m, (z (k.succAbove u).succ - lam)) =
          ((-1 : 𝕜) ^ (k.succ : ℕ) * (-1 : 𝕜) ^ (k : ℕ)) * w k.succ *
            ((lam - z 0) * ∏ u : Fin m, (z (k.succAbove u).succ - lam)) by ring,
        hsign, hprod_k, pow_succ]
      ring

/-- **Characteristic determinant of the `N × N` zero pencil**: for all `z, w, f : Fin (n + 1) → 𝕜`
and `lam : 𝕜`, `det (barycentricZeroPencilA z w f - lam • barycentricPolePencilB z)` equals
`(-1) ^ n * (barycentricNumPoly Finset.univ z w f).eval lam`. -/
theorem det_barycentricZeroPencilA_sub_smul {n : ℕ} (z w f : Fin (n + 1) → 𝕜) (lam : 𝕜) :
    (barycentricZeroPencilA z w f - lam • barycentricPolePencilB z).det =
      (-1) ^ n * (barycentricNumPoly Finset.univ z w f).eval lam :=
  det_barycentricPolePencilA_sub_smul z (fun j ↦ w j * f j) lam

/-- Off the support nodes (`lam ∉ Set.range z`), `barycentricDen Finset.univ z w lam = 0` iff
`lam` is a generalized eigenvalue of `(barycentricPolePencilA z w, barycentricPolePencilB z)`. -/
theorem barycentricDen_eq_zero_iff_exists_generalizedEigenvector {n : ℕ}
    (z w : Fin (n + 1) → 𝕜) {lam : 𝕜} (hlam : lam ∉ Set.range z) :
    barycentricDen Finset.univ z w lam = 0 ↔
      ∃ v : Fin (n + 1) → 𝕜, v ≠ 0 ∧
        barycentricPolePencilA z w *ᵥ v = lam • (barycentricPolePencilB z *ᵥ v) := by
  have hlam' : lam ∉ z '' (Finset.univ : Finset (Fin (n + 1))) := by simpa using hlam
  rw [← barycentricDenPoly_eval_eq_zero_iff w hlam']
  have hdet : (barycentricDenPoly Finset.univ z w).eval lam = 0 ↔
      (barycentricPolePencilA z w - lam • barycentricPolePencilB z).det = 0 := by
    rw [det_barycentricPolePencilA_sub_smul, mul_eq_zero_iff_left (pow_ne_zero n (by norm_num))]
  rw [hdet, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero]

/-- Off the support nodes (`lam ∉ Set.range z`), `barycentricNum Finset.univ z w f lam = 0` iff
`lam` is a generalized eigenvalue of `(barycentricZeroPencilA z w f, barycentricPolePencilB z)`. -/
theorem barycentricNum_eq_zero_iff_exists_generalizedEigenvector {n : ℕ}
    (z w f : Fin (n + 1) → 𝕜) {lam : 𝕜} (hlam : lam ∉ Set.range z) :
    barycentricNum Finset.univ z w f lam = 0 ↔
      ∃ v : Fin (n + 1) → 𝕜, v ≠ 0 ∧
        barycentricZeroPencilA z w f *ᵥ v = lam • (barycentricPolePencilB z *ᵥ v) :=
  barycentricDen_eq_zero_iff_exists_generalizedEigenvector z (fun j ↦ w j * f j) hlam

/-- When `z` is injective and every weight `w j` is nonzero, generalized eigenvalues of
`(barycentricPolePencilA z w, barycentricPolePencilB z)` across all `lam : 𝕜` correspond
bijectively to off-node zeros of `barycentricDen`. -/
theorem exists_generalizedEigenvector_polePencil_iff {n : ℕ} {z w : Fin (n + 1) → 𝕜}
    (hz : Function.Injective z) (hw : ∀ j, w j ≠ 0) (lam : 𝕜) :
    (∃ v : Fin (n + 1) → 𝕜, v ≠ 0 ∧
        barycentricPolePencilA z w *ᵥ v = lam • (barycentricPolePencilB z *ᵥ v)) ↔
      lam ∉ Set.range z ∧ barycentricDen Finset.univ z w lam = 0 := by
  by_cases hlam : lam ∈ Set.range z
  · refine ⟨fun ⟨v, hv, heq⟩ ↦ ?_, fun ⟨hnot, _⟩ ↦ (hnot hlam).elim⟩
    obtain ⟨j, rfl⟩ := hlam
    have hmul0 : (barycentricPolePencilA z w - z j • barycentricPolePencilB z) *ᵥ v = 0 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero]; exact heq
    have hdet0 : (barycentricPolePencilA z w - z j • barycentricPolePencilB z).det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, hmul0⟩
    rw [det_barycentricPolePencilA_sub_smul,
      mul_eq_zero_iff_left (pow_ne_zero n (by norm_num)),
      barycentricDenPoly_eval_node z w (Finset.mem_univ j)] at hdet0
    exact (mul_ne_zero (hw j) (prod_erase_sub_ne_zero hz.injOn (Finset.mem_univ j)) hdet0).elim
  · simp [hlam, (barycentricDen_eq_zero_iff_exists_generalizedEigenvector z w hlam).symm]

end EigenvaluePencils

/-! ### 4. Concrete Rational and Vanishing-Weight Witnesses -/

section Witnesses
variable {𝕜 : Type*} [Field 𝕜]

private theorem barycentricDenPoly_fin3_expand (z u : Fin 3 → 𝕜) :
    barycentricDenPoly Finset.univ z u =
      Polynomial.C (u 0) * ((Polynomial.X - Polynomial.C (z 1)) *
        (Polynomial.X - Polynomial.C (z 2))) +
      Polynomial.C (u 1) * ((Polynomial.X - Polynomial.C (z 0)) *
        (Polynomial.X - Polynomial.C (z 2))) +
      Polynomial.C (u 2) * ((Polynomial.X - Polynomial.C (z 0)) *
        (Polynomial.X - Polynomial.C (z 1))) := by
  have he0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have he1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  have he2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  rw [barycentricDenPoly_def, Fin.sum_univ_three, he0, he1, he2]
  simp only [Finset.prod_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
    Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({2} : Finset (Fin 3))),
    Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({1} : Finset (Fin 3))), Finset.prod_singleton]

variable [CharZero 𝕜]

/-- Concrete witness verifying the exact barycentric rational representation of `(z - 2)⁻²` on
the three support nodes `![0, 1, 3]` with weights `![8, -3, 1]` and nodal values `![4⁻¹, 1, 1]`. -/
private theorem barycentric_inv_sub_two_sq_witness :
    let z : Fin 3 → 𝕜 := ![0, 1, 3]; let w : Fin 3 → 𝕜 := ![8, -3, 1]
    let f : Fin 3 → 𝕜 := ![4⁻¹, 1, 1]
    barycentricNumPoly Finset.univ z w f = Polynomial.C 6 ∧
      barycentricDenPoly Finset.univ z w = Polynomial.C 6 * (Polynomial.X - Polynomial.C 2) ^ 2 ∧
      barycentricRatFunc Finset.univ z w f = ((RatFunc.X - RatFunc.C 2) ^ 2)⁻¹ ∧
      (∀ x : 𝕜, barycentricPolyQuot Finset.univ z w f x = ((x - 2) ^ 2)⁻¹) ∧
      (∀ x : 𝕜, x ≠ 0 → x ≠ 1 → x ≠ 3 →
        barycentricQuot Finset.univ z w f x = ((x - 2) ^ 2)⁻¹) := by
  dsimp only
  have hnum : barycentricNumPoly Finset.univ (![0, 1, 3] : Fin 3 → 𝕜) ![8, -3, 1] ![4⁻¹, 1, 1] =
      Polynomial.C 6 := by
    rw [barycentricNumPoly_eq_barycentricDenPoly_mul, barycentricDenPoly_fin3_expand]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, map_zero, sub_zero]
    rw [show (8 : 𝕜) * 4⁻¹ = 2 by norm_num]; simp only [map_ofNat, map_neg, map_one, mul_one]; ring
  have hden : barycentricDenPoly Finset.univ (![0, 1, 3] : Fin 3 → 𝕜) ![8, -3, 1] =
      Polynomial.C 6 * (Polynomial.X - Polynomial.C 2) ^ 2 := by
    rw [barycentricDenPoly_fin3_expand]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, map_zero, sub_zero, map_ofNat, map_neg, map_one]; ring
  have hrat : barycentricRatFunc Finset.univ (![0, 1, 3] : Fin 3 → 𝕜) ![8, -3, 1] ![4⁻¹, 1, 1] =
      ((RatFunc.X - RatFunc.C 2) ^ 2)⁻¹ := by
    have h6 : RatFunc.C (6 : 𝕜) ≠ 0 :=
      (map_ne_zero_iff (RatFunc.C (K := 𝕜)) RatFunc.C_injective).mpr (by norm_num)
    rw [barycentricRatFunc_def, hnum, hden, map_mul, map_pow, map_sub, RatFunc.algebraMap_C,
      RatFunc.algebraMap_X, RatFunc.algebraMap_C, ← mul_one (RatFunc.C (6 : 𝕜)), mul_assoc,
      mul_div_mul_left _ _ h6, one_mul, one_div]
  have hpq : ∀ x : 𝕜,
      barycentricPolyQuot Finset.univ (![0, 1, 3] : Fin 3 → 𝕜) ![8, -3, 1] ![4⁻¹, 1, 1] x =
        ((x - 2) ^ 2)⁻¹ := fun x ↦ by
    rw [barycentricPolyQuot_def, hnum, hden, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C,
      ← mul_one (6 : 𝕜), mul_assoc, mul_div_mul_left _ _ (by norm_num : (6 : 𝕜) ≠ 0),
      one_mul, one_div]
  refine ⟨hnum, hden, hrat, hpq, fun x hx0 hx1 hx3 ↦ ?_⟩
  have hx_notMem : x ∉ (![0, 1, 3] : Fin 3 → 𝕜) '' (Finset.univ : Finset (Fin 3)) := by
    rintro ⟨j, -, rfl⟩; fin_cases j <;> simp_all
  rw [← barycentricPolyQuot_eq_barycentricQuot _ _ hx_notMem, hpq]

/-- Concrete vanishing-weight witness on nodes `![0, 1]` with weights `![1, 0]` and data `![1, 2]`:
vanishing weight `w 1 = 0` drops the node `z 1 = 1`, collapsing `barycentricRatFunc` to the
constant `1` and breaking interpolation at `z 1` in `barycentricQuot`, `barycentricPolyQuot`, and
reduced `RatFunc.eval`. -/
private theorem barycentric_zero_weight_drops_node_witness :
    let z : Fin 2 → 𝕜 := ![0, 1]; let w : Fin 2 → 𝕜 := ![1, 0]; let f : Fin 2 → 𝕜 := ![1, 2]
    Function.Injective z ∧ w 1 = 0 ∧ barycentricRatFunc Finset.univ z w f = 1 ∧
      barycentricPolyQuot Finset.univ z w f (z 0) = f 0 ∧
      barycentricPolyQuot Finset.univ z w f (z 1) ≠ f 1 ∧
      barycentricQuot Finset.univ z w f (z 1) ≠ f 1 ∧
      RatFunc.eval (RingHom.id 𝕜) (z 1) (barycentricRatFunc Finset.univ z w f) ≠ f 1 := by
  dsimp only
  have hinj : Function.Injective (![0, 1] : Fin 2 → 𝕜) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hw1 : (![1, 0] : Fin 2 → 𝕜) 1 = 0 := rfl
  have hrat : barycentricRatFunc Finset.univ (![0, 1] : Fin 2 → 𝕜) ![1, 0] ![1, 2] = 1 := by
    rw [← barycentricRatFunc_erase_of_weight_zero Finset.univ _ _ hw1, herase,
      barycentricRatFunc_singleton _ _ _ (by simp : (![1, 0] : Fin 2 → 𝕜) 0 ≠ 0)]; simp
  refine ⟨hinj, hw1, hrat, ?_, ?_, ?_, ?_⟩
  · exact barycentricPolyQuot_eval_node hinj.injOn ![1, 2] (Finset.mem_univ 0) (by simp)
  · rw [barycentricPolyQuot_def, barycentricDenPoly_eval_node _ _ (Finset.mem_univ 1)]; simp
  · rw [← barycentricQuot_erase_of_weight_zero Finset.univ _ _ hw1, herase,
      barycentricQuot_singleton _ _ _ (by simp) (by simp)]; norm_num
  · rw [hrat, RatFunc.eval_one]; norm_num

end Witnesses

end PaperLib.NumericalAnalysis
