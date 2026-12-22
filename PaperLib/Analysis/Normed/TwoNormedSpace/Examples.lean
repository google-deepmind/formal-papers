module

public import PaperLib.Analysis.Normed.TwoNormedSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.RingTheory.Polynomial.Wronskian
public import TauCeti.Analysis.Normed.Lp.Finsupp

import Mathlib.LinearAlgebra.CrossProduct
import TauCeti.RingTheory.Polynomial.HasseWronskian

/-!
# Inner-Product and Hilbert 2-Norms, Counterexamples, and White's Wronskian Polynomial 2-Norm

This module constructs the canonical examples and sharpness counterexamples in the theory of linear
`2`-normed and `2`-Banach spaces over `RCLike` scalars (`ℝ` and `ℂ`), together with general
`2`-Banach completeness of finite-dimensional linear `2`-normed spaces:

1. **Finite-dimensional `2`-Banach completeness**: every finite-dimensional linear `2`-normed space
   over `𝕜` (`[RCLike 𝕜]`) is `2`-Banach
   (`PaperLib.NormedSpace.isTwoBanachSpace_of_finiteDimensional`).
2. **Canonical Gram / Cauchy--Schwarz `2`-norm on inner product spaces**: on any inner product
   space `H` over `𝕜` of dimension at least `2`, `PaperLib.NormedSpace.innerTwoNorm 𝕜 x y =
   √(‖x‖ ^ 2 * ‖y‖ ^ 2 - ‖⟪x, y⟫_𝕜‖ ^ 2)` defines a strictly convex linear `2`-norm satisfying
   the orthogonal-projection formula, the `2`-parallelogram law, Bessel two-sided norm bounds,
   equivalence of `twoNormTopology` with the norm topology, equivalence of `IsTwoCauchySeq` with
   `CauchySeq`, and `IsTwoBanachSpace 𝕜 H ↔ CompleteSpace H`, with global instances on
   `EuclideanSpace 𝕜 ι` (`[Fintype ι] [Nontrivial ι]` and `EuclideanSpace 𝕜 (Fin n)` under
   `[Fact (2 ≤ n)]`) and `lp (fun _ : ℕ ↦ 𝕜) 2`.
3. **Incomplete pre-Hilbert `2`-normed witness on `ℕ →₀ 𝕜`**: pulling back the Hilbert `2`-norm of
   `lp (fun _ : ℕ ↦ 𝕜) 2` along `Finsupp.toLp 2` makes `ℕ →₀ 𝕜` a strictly convex linear `2`-normed
   space that is not a `2`-Banach space (`PaperLib.NormedSpace.not_isTwoBanachSpace_finsupp`).
4. **Non-strictly-convex `ℓ^∞` cross-product `2`-norm on `Fin 3 → ℝ`**: equipping `Fin 3 → ℝ` with
   `PaperLib.NormedSpace.linfCrossTwoNorm x y = ‖x ⨯₃ y‖_∞` yields a `2`-Banach space over `ℝ`
   that is not strictly convex (`PaperLib.NormedSpace.not_isStrictlyConvexTwoNorm_fin_three`).
5. **White's Wronskian `2`-norm on polynomial spaces**: over characteristic-zero fields, the
   algebraic Wronskian `Polynomial.wronskian f g = f * g.derivative - f.derivative * g` vanishes
   if and only if `![f, g]` is linearly dependent (`PaperLib.Polynomial.wronskian_eq_zero_iff`)
   and has degree at most `2 * n - 2` on `Polynomial.degreeLE R n`
   (`PaperLib.Polynomial.natDegree_wronskian_le`). Summing `‖(wronskian f g).eval (t k)‖` across
   `2 * n` distinct nodes `t : Fin (2 * n) → 𝕜` defines a `2`-Banach space structure on
   `Polynomial.degreeLE 𝕜 n` for `1 ≤ n` (`PaperLib.NormedSpace.wronskianTwoNormedSpace`,
   `PaperLib.NormedSpace.isTwoBanachSpace_wronskianTwoNormedSpace`), which is strictly convex for
   `n = 1` (`PaperLib.NormedSpace.isStrictlyConvexTwoNorm_wronskianTwoNormedSpace_one`).

## Main definitions

* `PaperLib.NormedSpace.innerTwoNorm`,
  `PaperLib.NormedSpace.TwoNormedSpace.ofInnerProductSpace`: canonical Gram / Cauchy--Schwarz
  `2`-norm and inner-product `TwoNormedSpace` constructor, instantiated on `EuclideanSpace` and
  `lp (fun _ : ℕ ↦ 𝕜) 2`.
* `PaperLib.NormedSpace.linfCrossTwoNorm`: `ℓ^∞` cross-product `2`-norm on `Fin 3 → ℝ`.
* `PaperLib.NormedSpace.wronskianTwoNorm`, `PaperLib.NormedSpace.wronskianTwoNormedSpace`:
  White's nodal Wronskian `2`-norm and `TwoNormedSpace` structure on `Polynomial.degreeLE 𝕜 n`.

## Main results

* `PaperLib.NormedSpace.isTwoBanachSpace_of_finiteDimensional`: automatic `2`-Banach completeness
  of every finite-dimensional `TwoNormedSpace 𝕜 E` over `RCLike 𝕜`.
* `PaperLib.NormedSpace.innerTwoNorm_eq_norm_sub_inner_smul`,
  `PaperLib.NormedSpace.innerTwoNorm_eq_norm_mul`,
  `PaperLib.NormedSpace.innerTwoNorm_add_sq_add_sub_sq`,
  `PaperLib.NormedSpace.norm_sq_le_innerTwoNorm_sq_add`,
  `PaperLib.NormedSpace.norm_le_innerTwoNorm_add`: orthogonal-projection formulas,
  `2`-parallelogram law, and Bessel bounds.
* `PaperLib.NormedSpace.isStrictlyConvexTwoNorm_ofInnerProductSpace`,
  `PaperLib.NormedSpace.withSeminorms_ofInnerProductSpace`,
  `PaperLib.NormedSpace.isTwoCauchySeq_iff_cauchySeq_ofInnerProductSpace`,
  `PaperLib.NormedSpace.twoTendsto_iff_tendsto_ofInnerProductSpace`,
  `PaperLib.NormedSpace.isTwoBanachSpace_iff_completeSpace_ofInnerProductSpace`,
  `PaperLib.NormedSpace.twoNorm_euclideanSpace_fin_two`: Hilbert `2`-Banach characterization,
  strict convexity, topology equivalence, and planar determinant formula.
* `PaperLib.NormedSpace.not_isTwoBanachSpace_finsupp`: incompleteness of the pre-Hilbert
  `2`-normed space `ℕ →₀ 𝕜`.
* `PaperLib.NormedSpace.not_isStrictlyConvexTwoNorm_fin_three`: failure of strict convexity on
  `(Fin 3 → ℝ, linfCrossTwoNorm)`.
* `PaperLib.Polynomial.wronskian_smul_left`, `PaperLib.Polynomial.wronskian_smul_right`,
  `PaperLib.Polynomial.wronskian_eq_zero_iff`, `PaperLib.Polynomial.natDegree_wronskian_le`,
  `PaperLib.Polynomial.degree_wronskian_le`: algebraic Wronskian linear dependence criterion and
  sharp degree bound.
* `PaperLib.NormedSpace.isTwoBanachSpace_wronskianTwoNormedSpace`,
  `PaperLib.NormedSpace.isStrictlyConvexTwoNorm_wronskianTwoNormedSpace_one`: `2`-Banach
  completeness and `n = 1` strict convexity of White's Wronskian polynomial `2`-normed spaces.

## References

* S. Gähler, *Lineare 2-normierte Räume*, Math. Nachr. **28** (1964), 1–43.
* A. G. White, Jr., *2-Banach spaces*, Math. Nachr. **42** (1969), 43–60.
* C. Diminnie, S. Gähler, and A. White, *Strictly convex linear 2-normed spaces*,
  Math. Nachr. **59** (1974), 319–324.
* C. Diminnie, S. Gähler, and A. White, *2-inner product spaces II*,
  Demonstratio Math. **10** (1977), 169–188.
* Mehmet Acikgoz, *The best simultaneous approximation in linear 2-normed spaces*,
  arXiv:1205.3369 (2012) (source licensed under CC BY 3.0).
-/

public section

open Filter Function Set
open scoped Topology InnerProductSpace ComplexConjugate Polynomial Matrix ENNReal

namespace PaperLib.NormedSpace

/-! ### Section 1: General finite-dimensional 2-Banach completeness -/

section FiniteDimensionalTwoBanach

@[ext]
private structure PairDirWrapper (𝕜 : Type*) {E : Type*} (y z : E) where
  val : E

private instance {𝕜 E : Type*} [AddCommGroup E] (y z : E) :
    AddCommGroup (PairDirWrapper 𝕜 y z) where
  zero := ⟨0⟩
  add a b := ⟨a.val + b.val⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul n a := ⟨n • a.val⟩
  add_assoc a b c := by ext; exact add_assoc _ _ _
  zero_add a := by ext; exact zero_add _
  add_zero a := by ext; exact add_zero _
  add_comm a b := by ext; exact add_comm _ _
  neg_add_cancel a := by ext; exact neg_add_cancel _
  sub_eq_add_neg a b := by ext; exact sub_eq_add_neg _ _
  nsmul_zero a := by ext; exact zero_smul ℕ _
  nsmul_succ n a := by ext; exact succ_nsmul _ _
  zsmul_zero' a := by ext; exact zero_smul ℤ _
  zsmul_succ' n a := by ext; exact SubNegMonoid.zsmul_succ' n a.val
  zsmul_neg' n a := by ext; exact SubNegMonoid.zsmul_neg' n a.val

private instance {𝕜 E : Type*} [Semiring 𝕜] [AddCommGroup E] [Module 𝕜 E] (y z : E) :
    Module 𝕜 (PairDirWrapper 𝕜 y z) where
  smul c a := ⟨c • a.val⟩
  one_smul a := by ext; exact one_smul 𝕜 _
  mul_smul c d a := by ext; exact mul_smul c d _
  smul_zero c := by ext; exact smul_zero c
  smul_add c a b := by ext; exact smul_add c _ _
  add_smul c d a := by ext; exact add_smul c d _
  zero_smul a := by ext; exact zero_smul 𝕜 _

private def pairDirLinearEquiv (𝕜 : Type*) {E : Type*} [Semiring 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (y z : E) : PairDirWrapper 𝕜 y z ≃ₗ[𝕜] E where
  toFun a := a.val
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private instance {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TwoNormedSpace 𝕜 E]
    (y z : E) : TwoNormedSpace 𝕜 (PairDirWrapper 𝕜 y z) where
  twoNorm' a b := twoNorm 𝕜 a.val b.val
  exists_linearIndependent_pair := by
    obtain ⟨u, v, huv⟩ := TwoNormedSpace.exists_linearIndependent_pair (𝕜 := 𝕜) (E := E)
    refine ⟨⟨u⟩, ⟨v⟩, ?_⟩
    have hcomp : (![(⟨u⟩ : PairDirWrapper 𝕜 y z), ⟨v⟩]) =
        (pairDirLinearEquiv 𝕜 y z).symm ∘ ![u, v] := by
      ext i; fin_cases i <;> rfl
    rw [hcomp]
    exact huv.map' _ (LinearEquiv.ker _)
  twoNorm_eq_zero_iff' a b := by
    rw [twoNorm_eq_zero_iff]
    refine not_congr ?_
    have hcomp : (![a.val, b.val]) = (pairDirLinearEquiv 𝕜 y z).toLinearMap ∘ ![a, b] := by
      ext i; fin_cases i <;> rfl
    rw [hcomp, LinearMap.linearIndependent_iff _ (LinearEquiv.ker _)]
  twoNorm_comm' a b := twoNorm_comm a.val b.val
  twoNorm_smul_left' c a b := twoNorm_smul_left c a.val b.val
  twoNorm_add_le' a b c := twoNorm_add_le a.val b.val c.val

private instance {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TwoNormedSpace 𝕜 E]
    (y z : E) : Norm (PairDirWrapper 𝕜 y z) where
  norm a := twoNorm 𝕜 a.val y + twoNorm 𝕜 a.val z

private lemma pairDir_norm_core {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TwoNormedSpace 𝕜 E] {y z : E} (hyz : LinearIndependent 𝕜 ![y, z]) :
    _root_.NormedSpace.Core 𝕜 (PairDirWrapper 𝕜 y z) where
  norm_nonneg a := add_nonneg (twoNorm_nonneg a.val y) (twoNorm_nonneg a.val z)
  norm_smul c a := by
    change twoNorm 𝕜 (c • a.val) y + twoNorm 𝕜 (c • a.val) z =
      ‖c‖ * (twoNorm 𝕜 a.val y + twoNorm 𝕜 a.val z)
    rw [twoNorm_smul_left, twoNorm_smul_left, mul_add]
  norm_triangle a b := by
    change twoNorm 𝕜 (a.val + b.val) y + twoNorm 𝕜 (a.val + b.val) z ≤
      (twoNorm 𝕜 a.val y + twoNorm 𝕜 a.val z) + (twoNorm 𝕜 b.val y + twoNorm 𝕜 b.val z)
    have h1 := twoNorm_add_le (𝕜 := 𝕜) a.val b.val y
    have h2 := twoNorm_add_le (𝕜 := 𝕜) a.val b.val z
    linarith
  norm_eq_zero_iff a := by
    change twoNorm 𝕜 a.val y + twoNorm 𝕜 a.val z = 0 ↔ a = 0
    constructor
    · intro h0
      have nn1 := twoNorm_nonneg (𝕜 := 𝕜) a.val y
      have nn2 := twoNorm_nonneg (𝕜 := 𝕜) a.val z
      have hay : twoNorm 𝕜 a.val y = 0 := by linarith
      have haz : twoNorm 𝕜 a.val z = 0 := by linarith
      rw [twoNorm_eq_zero_iff] at hay haz
      by_contra ha0
      have haval : a.val ≠ 0 := fun h ↦ ha0 (PairDirWrapper.ext (𝕜 := 𝕜) h)
      rw [LinearIndependent.pair_iff' haval, not_forall] at hay haz
      obtain ⟨cy, hcy⟩ := hay
      obtain ⟨cz, hcz⟩ := haz
      rw [not_not] at hcy hcz
      have hy0 : y ≠ 0 := by simpa using hyz.ne_zero (0 : Fin 2)
      have hcy0 : cy ≠ 0 := by
        rintro rfl
        exact hy0 (by simpa using hcy.symm)
      have hdep : (cz * cy⁻¹) • y = z := by
        rw [← hcy, smul_smul, mul_assoc, inv_mul_cancel₀ hcy0, mul_one, hcz]
      exact (LinearIndependent.pair_iff' hy0).mp hyz (cz * cy⁻¹) hdep
    · rintro rfl
      change twoNorm 𝕜 (0 : E) y + twoNorm 𝕜 (0 : E) z = 0
      simp

private noncomputable instance {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TwoNormedSpace 𝕜 E] (y z : E) [Fact (LinearIndependent 𝕜 ![y, z])] :
    NormedAddCommGroup (PairDirWrapper 𝕜 y z) :=
  NormedAddCommGroup.ofCore (pairDir_norm_core Fact.out)

private noncomputable instance {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TwoNormedSpace 𝕜 E] (y z : E) [Fact (LinearIndependent 𝕜 ![y, z])] :
    NormedSpace 𝕜 (PairDirWrapper 𝕜 y z) :=
  _root_.NormedSpace.ofCore (pairDir_norm_core Fact.out)

/-- Every finite-dimensional linear `2`-normed space over `𝕜` (`[RCLike 𝕜]`) is a `2`-Banach
space. -/
theorem isTwoBanachSpace_of_finiteDimensional {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TwoNormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] :
    IsTwoBanachSpace 𝕜 E := by
  refine ⟨fun u hu ↦ ?_⟩
  rw [isTwoCauchySeq_iff] at hu
  obtain ⟨y, z, hyz, hy_lim, hz_lim⟩ := hu
  have : Fact (LinearIndependent 𝕜 ![y, z]) := ⟨hyz⟩
  have : FiniteDimensional 𝕜 (PairDirWrapper 𝕜 y z) :=
    (pairDirLinearEquiv 𝕜 y z).symm.finiteDimensional
  let u' : ℕ → PairDirWrapper 𝕜 y z := fun n ↦ ⟨u n⟩
  have hcauchy : CauchySeq u' := by
    rw [Metric.cauchySeq_iff]
    have hsum : Filter.Tendsto
        (fun p : ℕ × ℕ ↦ twoNorm 𝕜 (u p.1 - u p.2) y + twoNorm 𝕜 (u p.1 - u p.2) z)
        Filter.atTop (𝓝 0) := by
      simpa using hy_lim.add hz_lim
    simp only [Metric.tendsto_atTop, Prod.exists, Prod.forall, Prod.mk_le_mk, Real.dist_eq,
      sub_zero] at hsum
    intro ε hε
    obtain ⟨N₁, N₂, hN⟩ := hsum ε hε
    refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
    have hmn := hN m n ⟨by omega, by omega⟩
    rw [abs_of_nonneg (add_nonneg (twoNorm_nonneg _ _) (twoNorm_nonneg _ _))] at hmn
    rw [dist_eq_norm]
    exact hmn
  have : CompleteSpace (PairDirWrapper 𝕜 y z) :=
    FiniteDimensional.completeSpace 𝕜 (PairDirWrapper 𝕜 y z)
  obtain ⟨x', hx'⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hws : WithSeminorms (twoNormSeminormFamily 𝕜 (PairDirWrapper 𝕜 y z)) :=
    withSeminorms_twoNormSeminormFamily_of_finiteDimensional
  have htwo' : TwoTendsto 𝕜 u' x' := (twoTendsto_iff_tendsto hws).mpr hx'
  exact ⟨x'.val, fun w ↦ htwo' ⟨w⟩⟩

end FiniteDimensionalTwoBanach

/-! ### Section 2: Canonical inner-product and Hilbert 2-normed spaces -/

section InnerProductTwoNorm

/-- The canonical Gram / Cauchy--Schwarz binary `2`-norm
`√(‖x‖ ^ 2 * ‖y‖ ^ 2 - ‖⟪x, y⟫_𝕜‖ ^ 2)` on an inner product space `H` over `𝕜`. -/
@[expose]
noncomputable def innerTwoNorm (𝕜 : Type*) {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (x y : H) : ℝ :=
  √(‖x‖ ^ 2 * ‖y‖ ^ 2 - ‖⟪x, y⟫_𝕜‖ ^ 2)

/-- Definitional unfolding of `innerTwoNorm` as a binary function. -/
theorem innerTwoNorm_def (𝕜 : Type*) {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] :
    innerTwoNorm 𝕜 (H := H) = fun x y : H ↦ √(‖x‖ ^ 2 * ‖y‖ ^ 2 - ‖⟪x, y⟫_𝕜‖ ^ 2) := rfl

@[simp, grind =]
theorem innerTwoNorm_apply {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (x y : H) :
    innerTwoNorm 𝕜 x y = √(‖x‖ ^ 2 * ‖y‖ ^ 2 - ‖⟪x, y⟫_𝕜‖ ^ 2) := rfl

private lemma gramRadicand_nonneg {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (x y : H) :
    0 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 - ‖⟪x, y⟫_𝕜‖ ^ 2 := by
  have hcs : ‖⟪x, y⟫_𝕜‖ ≤ ‖x‖ * ‖y‖ := norm_inner_le_norm x y
  have hsq : ‖⟪x, y⟫_𝕜‖ ^ 2 ≤ (‖x‖ * ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hcs 2
  linarith [mul_pow ‖x‖ ‖y‖ 2]

/-- Squared Gram identity `(innerTwoNorm 𝕜 x y) ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 - ‖⟪x, y⟫_𝕜‖ ^ 2`. -/
theorem innerTwoNorm_sq {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (x y : H) :
    innerTwoNorm 𝕜 x y ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 - ‖⟪x, y⟫_𝕜‖ ^ 2 :=
  Real.sq_sqrt (gramRadicand_nonneg x y)

/-- Nonnegativity of `innerTwoNorm 𝕜 x y`. -/
theorem innerTwoNorm_nonneg {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (x y : H) :
    0 ≤ innerTwoNorm 𝕜 x y :=
  Real.sqrt_nonneg _

/-- Upper bound `innerTwoNorm 𝕜 x y ≤ ‖x‖ * ‖y‖` by dropping `- ‖⟪x, y⟫_𝕜‖ ^ 2`. -/
theorem innerTwoNorm_le_norm_mul {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (x y : H) :
    innerTwoNorm 𝕜 x y ≤ ‖x‖ * ‖y‖ := by
  rw [innerTwoNorm_apply, ← Real.sqrt_sq (mul_nonneg (norm_nonneg x) (norm_nonneg y))]
  refine Real.sqrt_le_sqrt ?_
  linarith [mul_pow ‖x‖ ‖y‖ 2, sq_nonneg ‖⟪x, y⟫_𝕜‖]

/-- Symmetry of `innerTwoNorm 𝕜`. -/
theorem innerTwoNorm_comm {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (x y : H) :
    innerTwoNorm 𝕜 x y = innerTwoNorm 𝕜 y x := by
  rw [innerTwoNorm_apply, innerTwoNorm_apply, mul_comm (‖x‖ ^ 2), norm_inner_symm]

/-- Left scalar homogeneity of `innerTwoNorm 𝕜`. -/
theorem innerTwoNorm_smul_left {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (c : 𝕜) (x y : H) :
    innerTwoNorm 𝕜 (c • x) y = ‖c‖ * innerTwoNorm 𝕜 x y := by
  rw [innerTwoNorm_apply, innerTwoNorm_apply, norm_smul, inner_smul_left, norm_mul,
    RCLike.norm_conj]
  have hrad : (‖c‖ * ‖x‖) ^ 2 * ‖y‖ ^ 2 - (‖c‖ * ‖⟪x, y⟫_𝕜‖) ^ 2 =
      ‖c‖ ^ 2 * (‖x‖ ^ 2 * ‖y‖ ^ 2 - ‖⟪x, y⟫_𝕜‖ ^ 2) := by ring
  rw [hrad, Real.sqrt_mul (sq_nonneg ‖c‖), Real.sqrt_sq (norm_nonneg c)]

/-- Right scalar homogeneity of `innerTwoNorm 𝕜`. -/
theorem innerTwoNorm_smul_right {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (c : 𝕜) (x y : H) :
    innerTwoNorm 𝕜 x (c • y) = ‖c‖ * innerTwoNorm 𝕜 x y := by
  rw [innerTwoNorm_comm, innerTwoNorm_smul_left, innerTwoNorm_comm]

/-- **Orthogonal-projection formula for unit directions**: if `‖u‖ = 1`, then
`innerTwoNorm 𝕜 x u = ‖x - ⟪u, x⟫_𝕜 • u‖`. -/
theorem innerTwoNorm_eq_norm_sub_inner_smul {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {u : H} (hu : ‖u‖ = 1) (x : H) :
    innerTwoNorm 𝕜 x u = ‖x - ⟪u, x⟫_𝕜 • u‖ := by
  have horth : ⟪x - ⟪u, x⟫_𝕜 • u, ⟪u, x⟫_𝕜 • u⟫_𝕜 = 0 := by
    rw [inner_sub_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hu]
    simp [mul_comm]
  have hpyth : ‖x‖ ^ 2 = ‖x - ⟪u, x⟫_𝕜 • u‖ ^ 2 + ‖⟪u, x⟫_𝕜‖ ^ 2 := by
    have hmul : ‖x‖ * ‖x‖ =
        ‖x - ⟪u, x⟫_𝕜 • u‖ * ‖x - ⟪u, x⟫_𝕜 • u‖ + ‖⟪u, x⟫_𝕜 • u‖ * ‖⟪u, x⟫_𝕜 • u‖ := by
      have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
        (x - ⟪u, x⟫_𝕜 • u) (⟪u, x⟫_𝕜 • u) horth
      rwa [sub_add_cancel] at h1
    rw [norm_smul, hu, mul_one] at hmul
    linarith [sq ‖x‖, sq ‖x - ⟪u, x⟫_𝕜 • u‖, sq ‖⟪u, x⟫_𝕜‖]
  rw [innerTwoNorm_apply, hu, one_pow, mul_one, norm_inner_symm, hpyth, add_sub_cancel_right,
    Real.sqrt_sq (norm_nonneg _)]

/-- **Orthogonal-projection formula for nonzero directions**: if `u ≠ 0`, then
`innerTwoNorm 𝕜 x u = ‖u‖ * ‖x - ⟪(‖u‖⁻¹ : 𝕜) • u, x⟫_𝕜 • ((‖u‖⁻¹ : 𝕜) • u)‖`. -/
theorem innerTwoNorm_eq_norm_mul {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {u : H} (hu : u ≠ 0) (x : H) :
    innerTwoNorm 𝕜 x u = ‖u‖ * ‖x - ⟪(‖u‖⁻¹ : 𝕜) • u, x⟫_𝕜 • ((‖u‖⁻¹ : 𝕜) • u)‖ := by
  have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set v : H := (‖u‖⁻¹ : 𝕜) • u
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hunorm, inv_mul_cancel₀ hunorm.ne']
  have hscale : innerTwoNorm 𝕜 x v = ‖u‖⁻¹ * innerTwoNorm 𝕜 x u := by
    rw [innerTwoNorm_smul_right, norm_inv, RCLike.norm_ofReal, abs_of_pos hunorm]
  rw [← innerTwoNorm_eq_norm_sub_inner_smul hv x, hscale, ← mul_assoc,
    mul_inv_cancel₀ hunorm.ne', one_mul]

/-- **The `2`-parallelogram identity** on inner product spaces:
`innerTwoNorm 𝕜 (x + y) z ^ 2 + innerTwoNorm 𝕜 (x - y) z ^ 2 =
2 * (innerTwoNorm 𝕜 x z ^ 2 + innerTwoNorm 𝕜 y z ^ 2)`. -/
theorem innerTwoNorm_add_sq_add_sub_sq {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (x y z : H) :
    innerTwoNorm 𝕜 (x + y) z ^ 2 + innerTwoNorm 𝕜 (x - y) z ^ 2 =
      2 * (innerTwoNorm 𝕜 x z ^ 2 + innerTwoNorm 𝕜 y z ^ 2) := by
  simp only [innerTwoNorm_sq, inner_add_left, inner_sub_left]
  have hpH : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    have h := parallelogram_law_with_norm (𝕜 := 𝕜) x y
    linarith [sq ‖x + y‖, sq ‖x - y‖, sq ‖x‖, sq ‖y‖]
  have hpK : ‖⟪x, z⟫_𝕜 + ⟪y, z⟫_𝕜‖ ^ 2 + ‖⟪x, z⟫_𝕜 - ⟪y, z⟫_𝕜‖ ^ 2 =
      2 * (‖⟪x, z⟫_𝕜‖ ^ 2 + ‖⟪y, z⟫_𝕜‖ ^ 2) := by
    have h := parallelogram_law_with_norm (𝕜 := 𝕜) ⟪x, z⟫_𝕜 ⟪y, z⟫_𝕜
    linarith [sq ‖⟪x, z⟫_𝕜 + ⟪y, z⟫_𝕜‖, sq ‖⟪x, z⟫_𝕜 - ⟪y, z⟫_𝕜‖,
      sq ‖⟪x, z⟫_𝕜‖, sq ‖⟪y, z⟫_𝕜‖]
  linear_combination ‖z‖ ^ 2 * hpH - hpK

/-- Subadditivity of `innerTwoNorm 𝕜` in its first argument. -/
theorem innerTwoNorm_add_le {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (x y z : H) :
    innerTwoNorm 𝕜 (x + y) z ≤ innerTwoNorm 𝕜 x z + innerTwoNorm 𝕜 y z := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [innerTwoNorm_eq_norm_mul hz (x + y), innerTwoNorm_eq_norm_mul hz x,
      innerTwoNorm_eq_norm_mul hz y, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)
    set v : H := (‖z‖⁻¹ : 𝕜) • z
    have hlin : x + y - ⟪v, x + y⟫_𝕜 • v = (x - ⟪v, x⟫_𝕜 • v) + (y - ⟪v, y⟫_𝕜 • v) := by
      rw [inner_add_right, add_smul]
      abel
    rw [hlin]
    exact norm_add_le _ _

/-- `innerTwoNorm 𝕜 x y = 0` if and only if `![x, y]` is not `𝕜`-linearly independent. -/
theorem innerTwoNorm_eq_zero_iff {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {x y : H} :
    innerTwoNorm 𝕜 x y = 0 ↔ ¬ LinearIndependent 𝕜 ![x, y] := by
  rw [innerTwoNorm_apply, Real.sqrt_eq_zero (gramRadicand_nonneg x y), sub_eq_zero,
    ← mul_pow, sq_eq_sq₀ (mul_nonneg (norm_nonneg x) (norm_nonneg y)) (norm_nonneg _), eq_comm]
  by_cases hx : x = 0
  · subst hx
    simp only [inner_zero_left, norm_zero, zero_mul, true_iff]
    exact fun hli ↦ hli.ne_zero (0 : Fin 2) rfl
  by_cases hy : y = 0
  · subst hy
    simp only [inner_zero_right, norm_zero, mul_zero, true_iff]
    exact fun hli ↦ hli.ne_zero (1 : Fin 2) rfl
  rw [norm_inner_eq_norm_iff hx hy, LinearIndependent.pair_iff' hx]
  push Not
  constructor
  · rintro ⟨r, _, rfl⟩
    exact ⟨r, rfl⟩
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_, hr.symm⟩
    rintro rfl
    exact hy (by simpa using hr.symm)

/-- **Bessel quadratic lower bound** for `innerTwoNorm`: for any orthonormal pair `e₁, e₂` in `H`
and any `x : H`, `‖x‖ ^ 2 ≤ innerTwoNorm 𝕜 x e₁ ^ 2 + innerTwoNorm 𝕜 x e₂ ^ 2`. -/
theorem norm_sq_le_innerTwoNorm_sq_add {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {e₁ e₂ : H} (he : Orthonormal 𝕜 ![e₁, e₂]) (x : H) :
    ‖x‖ ^ 2 ≤ innerTwoNorm 𝕜 x e₁ ^ 2 + innerTwoNorm 𝕜 x e₂ ^ 2 := by
  have hbessel : ∑ i : Fin 2, ‖⟪![e₁, e₂] i, x⟫_𝕜‖ ^ 2 ≤ ‖x‖ ^ 2 :=
    he.sum_inner_products_le (s := Finset.univ) x
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at hbessel
  have he₁ : ‖e₁‖ = 1 := he.norm_eq_one (0 : Fin 2)
  have he₂ : ‖e₂‖ = 1 := he.norm_eq_one (1 : Fin 2)
  rw [innerTwoNorm_sq, innerTwoNorm_sq, he₁, he₂, one_pow, mul_one,
    norm_inner_symm x e₁, norm_inner_symm x e₂]
  linarith

/-- **Bessel `ℓ^1` lower bound** for `innerTwoNorm`: for any orthonormal pair `e₁, e₂` in `H` and
any `x : H`, `‖x‖ ≤ innerTwoNorm 𝕜 x e₁ + innerTwoNorm 𝕜 x e₂`. -/
theorem norm_le_innerTwoNorm_add {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {e₁ e₂ : H} (he : Orthonormal 𝕜 ![e₁, e₂]) (x : H) :
    ‖x‖ ≤ innerTwoNorm 𝕜 x e₁ + innerTwoNorm 𝕜 x e₂ := by
  have hsq := norm_sq_le_innerTwoNorm_sq_add he x
  have h1 : 0 ≤ innerTwoNorm 𝕜 x e₁ := innerTwoNorm_nonneg x e₁
  have h2 : 0 ≤ innerTwoNorm 𝕜 x e₂ := innerTwoNorm_nonneg x e₂
  have hsum_sq : ‖x‖ ^ 2 ≤ (innerTwoNorm 𝕜 x e₁ + innerTwoNorm 𝕜 x e₂) ^ 2 := by nlinarith
  exact (abs_le_of_sq_le_sq' hsum_sq (add_nonneg h1 h2)).2

/-- Canonical `TwoNormedSpace` constructor on any inner product space `H` over `𝕜` admitting a
`𝕜`-linearly independent pair. -/
@[expose, instance_reducible]
noncomputable def TwoNormedSpace.ofInnerProductSpace {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (h : ∃ u v : H, LinearIndependent 𝕜 ![u, v]) : TwoNormedSpace 𝕜 H where
  twoNorm' := innerTwoNorm 𝕜
  exists_linearIndependent_pair := h
  twoNorm_eq_zero_iff' _ _ := innerTwoNorm_eq_zero_iff
  twoNorm_comm' := innerTwoNorm_comm
  twoNorm_smul_left' := innerTwoNorm_smul_left
  twoNorm_add_le' := innerTwoNorm_add_le

private lemma exists_orthonormal_in_span_pair {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {y z : H}
    (hyz : LinearIndependent 𝕜 ![y, z]) :
    ∃ e₁ e₂ : H, Orthonormal 𝕜 ![e₁, e₂] ∧
      (∃ a₁ b₁ : 𝕜, e₁ = a₁ • y + b₁ • z) ∧ (∃ a₂ b₂ : 𝕜, e₂ = a₂ • y + b₂ • z) := by
  have hy0 : y ≠ 0 := by simpa using hyz.ne_zero (0 : Fin 2)
  have hynorm : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  set e₁ : H := (‖y‖⁻¹ : 𝕜) • y
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hynorm, inv_mul_cancel₀ hynorm.ne']
  set c : 𝕜 := ⟪e₁, z⟫_𝕜
  set w : H := z - c • e₁
  have hw0 : w ≠ 0 := by
    intro hw
    have hz_eq : (c * (‖y‖⁻¹ : 𝕜)) • y = z := by
      have h1 : z = c • e₁ := sub_eq_zero.mp hw
      exact (smul_smul c (‖y‖⁻¹ : 𝕜) y).symm.trans h1.symm
    exact (LinearIndependent.pair_iff' hy0).mp hyz (c * (‖y‖⁻¹ : 𝕜)) hz_eq
  have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  set e₂ : H := (‖w‖⁻¹ : 𝕜) • w
  have he₂_norm : ‖e₂‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hwnorm, inv_mul_cancel₀ hwnorm.ne']
  have horth12 : ⟪e₁, e₂⟫_𝕜 = 0 := by
    simp only [e₂, w, c, inner_smul_right, inner_sub_right, inner_self_eq_norm_sq_to_K, he₁_norm]
    simp
  have horth : Orthonormal 𝕜 ![e₁, e₂] := by
    rw [orthonormal_vecCons_iff]
    refine ⟨he₁_norm, ?_, ?_⟩
    · intro i
      fin_cases i
      exact horth12
    · rw [orthonormal_subsingleton_iff]
      intro i
      fin_cases i
      exact he₂_norm
  refine ⟨e₁, e₂, horth, ⟨(‖y‖⁻¹ : 𝕜), 0, by simp [e₁]⟩,
    ⟨-((‖w‖⁻¹ : 𝕜) * (c * (‖y‖⁻¹ : 𝕜))), (‖w‖⁻¹ : 𝕜), ?_⟩⟩
  simp only [e₂, w, e₁, smul_sub, smul_smul, neg_smul]
  abel

private lemma isStrictlyConvexTwoNorm_of_twoNorm_eq_innerTwoNorm {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [TwoNormedSpace 𝕜 H]
    (htwo : ∀ x y : H, twoNorm 𝕜 x y = innerTwoNorm 𝕜 x y) :
    IsStrictlyConvexTwoNorm 𝕜 H := by
  refine ⟨fun {x y z} hxz hyz hxyz hz ↦ ?_⟩
  have hp := innerTwoNorm_add_sq_add_sub_sq (𝕜 := 𝕜) x y z
  simp only [← htwo] at hp
  rw [hxz, hyz, hxyz] at hp
  have hsub_sq : twoNorm 𝕜 (x - y) z ^ 2 = 0 := by linarith
  have hsub0 : twoNorm 𝕜 z (x - y) = 0 := by
    rw [twoNorm_comm]
    exact sq_eq_zero_iff.mp hsub_sq
  rw [twoNorm_eq_zero_iff] at hsub0
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hxz
  rw [LinearIndependent.pair_iff' hz0, not_forall] at hsub0
  obtain ⟨c, hc⟩ := hsub0
  rw [not_not] at hc
  by_cases hc0 : c = 0
  · rw [hc0, zero_smul] at hc
    exact sub_eq_zero.mp hc.symm
  · exfalso
    apply hz
    have hmem_x : x ∈ Submodule.span 𝕜 ({x, y} : Set H) := Submodule.subset_span (by simp)
    have hmem_y : y ∈ Submodule.span 𝕜 ({x, y} : Set H) := Submodule.subset_span (by simp)
    have hz_eq : z = c⁻¹ • (x - y) := by
      rw [← hc, inv_smul_smul₀ hc0]
    rw [hz_eq]
    exact Submodule.smul_mem _ c⁻¹ (Submodule.sub_mem _ hmem_x hmem_y)

private lemma withSeminorms_of_twoNorm_eq_innerTwoNorm {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [TwoNormedSpace 𝕜 H]
    (htwo : ∀ x y : H, twoNorm 𝕜 x y = innerTwoNorm 𝕜 x y) :
    WithSeminorms (twoNormSeminormFamily 𝕜 H) := by
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
  refine le_antisymm ?_ ?_
  · simp_rw [le_iInf_iff, ← tendsto_iff_comap]
    intro b
    have hlim : Filter.Tendsto (fun x : H ↦ ‖x‖ * ‖b‖) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_norm.tendsto (0 : H)).mul_const ‖b‖
    refine squeeze_zero (fun x ↦ twoNorm_nonneg x b) (fun x ↦ ?_) hlim
    rw [twoNormSeminormFamily_apply, twoNormSeminorm_apply, htwo]
    exact innerTwoNorm_le_norm_mul x b
  · obtain ⟨u, v, huv⟩ := TwoNormedSpace.exists_linearIndependent_pair (𝕜 := 𝕜) (E := H)
    obtain ⟨e₁, e₂, horth, -, -⟩ := exists_orthonormal_in_span_pair huv
    set F : Filter H := (𝓝 (0 : ℝ)).comap (twoNormSeminormFamily 𝕜 H e₁) ⊓
      (𝓝 (0 : ℝ)).comap (twoNormSeminormFamily 𝕜 H e₂)
    refine le_trans (le_inf (iInf_le _ e₁) (iInf_le _ e₂)) ?_
    rw [← tendsto_id', tendsto_zero_iff_norm_tendsto_zero]
    have ht1 : Filter.Tendsto (fun x : H ↦ twoNorm 𝕜 x e₁) F (𝓝 0) :=
      tendsto_comap.mono_left inf_le_left
    have ht2 : Filter.Tendsto (fun x : H ↦ twoNorm 𝕜 x e₂) F (𝓝 0) :=
      tendsto_comap.mono_left inf_le_right
    have hsum : Filter.Tendsto (fun x : H ↦ twoNorm 𝕜 x e₁ + twoNorm 𝕜 x e₂) F (𝓝 0) := by
      simpa using ht1.add ht2
    refine squeeze_zero (fun x ↦ norm_nonneg x) (fun x ↦ ?_) hsum
    rw [htwo, htwo]
    exact norm_le_innerTwoNorm_add horth x

private lemma isTwoCauchySeq_iff_cauchySeq_of_twoNorm_eq_innerTwoNorm {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [TwoNormedSpace 𝕜 H]
    (htwo : ∀ x y : H, twoNorm 𝕜 x y = innerTwoNorm 𝕜 x y) {u : ℕ → H} :
    IsTwoCauchySeq 𝕜 u ↔ CauchySeq u := by
  rw [isTwoCauchySeq_iff]
  constructor
  · rintro ⟨y, z, hyz, hy_lim, hz_lim⟩
    obtain ⟨e₁, e₂, horth, ⟨a₁, b₁, he₁⟩, ⟨a₂, b₂, he₂⟩⟩ := exists_orthonormal_in_span_pair hyz
    have hlim_comb : ∀ a b : 𝕜,
        Filter.Tendsto (fun p : ℕ × ℕ ↦ twoNorm 𝕜 (u p.1 - u p.2) (a • y + b • z))
          Filter.atTop (𝓝 0) := by
      intro a b
      have hsum : Filter.Tendsto
          (fun p : ℕ × ℕ ↦ ‖a‖ * twoNorm 𝕜 (u p.1 - u p.2) y + ‖b‖ * twoNorm 𝕜 (u p.1 - u p.2) z)
          Filter.atTop (𝓝 0) := by
        simpa using (hy_lim.const_mul ‖a‖).add (hz_lim.const_mul ‖b‖)
      refine squeeze_zero (fun _ ↦ twoNorm_nonneg _ _) (fun p ↦ ?_) hsum
      calc
        twoNorm 𝕜 (u p.1 - u p.2) (a • y + b • z)
          ≤ twoNorm 𝕜 (u p.1 - u p.2) (a • y) + twoNorm 𝕜 (u p.1 - u p.2) (b • z) :=
            twoNorm_add_right_le _ _ _
        _ = ‖a‖ * twoNorm 𝕜 (u p.1 - u p.2) y + ‖b‖ * twoNorm 𝕜 (u p.1 - u p.2) z := by
            rw [twoNorm_smul_right, twoNorm_smul_right]
    have he₁_lim : Filter.Tendsto (fun p : ℕ × ℕ ↦ twoNorm 𝕜 (u p.1 - u p.2) e₁)
        Filter.atTop (𝓝 0) := he₁ ▸ hlim_comb a₁ b₁
    have he₂_lim : Filter.Tendsto (fun p : ℕ × ℕ ↦ twoNorm 𝕜 (u p.1 - u p.2) e₂)
        Filter.atTop (𝓝 0) := he₂ ▸ hlim_comb a₂ b₂
    have he_sum : Filter.Tendsto
        (fun p : ℕ × ℕ ↦ twoNorm 𝕜 (u p.1 - u p.2) e₁ + twoNorm 𝕜 (u p.1 - u p.2) e₂)
        Filter.atTop (𝓝 0) := by
      simpa using he₁_lim.add he₂_lim
    have hnorm_lim : Filter.Tendsto (fun p : ℕ × ℕ ↦ ‖u p.1 - u p.2‖) Filter.atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) he_sum
      rw [htwo, htwo]
      exact norm_le_innerTwoNorm_add horth (u p.1 - u p.2)
    rw [Metric.cauchySeq_iff]
    simp only [Metric.tendsto_atTop, Prod.exists, Prod.forall, Prod.mk_le_mk, Real.dist_eq,
      sub_zero, abs_norm] at hnorm_lim
    intro ε hε
    obtain ⟨N₁, N₂, hN⟩ := hnorm_lim ε hε
    exact ⟨max N₁ N₂, fun m hm n hn ↦ by
      rw [dist_eq_norm]
      exact hN m n ⟨by omega, by omega⟩⟩
  · intro hc
    obtain ⟨y, z, hyz⟩ := TwoNormedSpace.exists_linearIndependent_pair (𝕜 := 𝕜) (E := H)
    rw [Metric.cauchySeq_iff] at hc
    have hnorm_lim : Filter.Tendsto (fun p : ℕ × ℕ ↦ ‖u p.1 - u p.2‖) Filter.atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := hc ε hε
      refine ⟨(N, N), fun p hp ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_norm, ← dist_eq_norm]
      exact hN p.1 hp.1 p.2 hp.2
    have hdir : ∀ w : H,
        Filter.Tendsto (fun p : ℕ × ℕ ↦ twoNorm 𝕜 (u p.1 - u p.2) w) Filter.atTop (𝓝 0) := by
      intro w
      have hw_lim : Filter.Tendsto (fun p : ℕ × ℕ ↦ ‖u p.1 - u p.2‖ * ‖w‖) Filter.atTop (𝓝 0) := by
        simpa using hnorm_lim.mul_const ‖w‖
      refine squeeze_zero (fun _ ↦ twoNorm_nonneg _ _) (fun p ↦ ?_) hw_lim
      rw [htwo]
      exact innerTwoNorm_le_norm_mul (u p.1 - u p.2) w
    exact ⟨y, z, hyz, hdir y, hdir z⟩

/-- Every inner product space equipped with `TwoNormedSpace.ofInnerProductSpace` is strictly
convex. -/
theorem isStrictlyConvexTwoNorm_ofInnerProductSpace {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (h : ∃ u v : H, LinearIndependent 𝕜 ![u, v]) :
    @IsStrictlyConvexTwoNorm 𝕜 H _ _ _ (TwoNormedSpace.ofInnerProductSpace h) :=
  @isStrictlyConvexTwoNorm_of_twoNorm_eq_innerTwoNorm 𝕜 H _ _ _
    (TwoNormedSpace.ofInnerProductSpace h) (fun _ _ ↦ rfl)

/-- Under `TwoNormedSpace.ofInnerProductSpace`, the directional seminorm topology coincides with
the ambient norm topology of `H`. -/
theorem withSeminorms_ofInnerProductSpace {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (h : ∃ u v : H, LinearIndependent 𝕜 ![u, v]) :
    @WithSeminorms 𝕜 H H _ _ _
      (@twoNormSeminormFamily 𝕜 H _ _ _ (TwoNormedSpace.ofInnerProductSpace h)) _ :=
  @withSeminorms_of_twoNorm_eq_innerTwoNorm 𝕜 H _ _ _
    (TwoNormedSpace.ofInnerProductSpace h) (fun _ _ ↦ rfl)

/-- Under `TwoNormedSpace.ofInnerProductSpace`, a sequence is `2`-Cauchy if and only if it is
Cauchy in the norm of `H`. -/
theorem isTwoCauchySeq_iff_cauchySeq_ofInnerProductSpace {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (h : ∃ u v : H, LinearIndependent 𝕜 ![u, v]) {u : ℕ → H} :
    @IsTwoCauchySeq 𝕜 H _ _ _ (TwoNormedSpace.ofInnerProductSpace h) u ↔ CauchySeq u :=
  @isTwoCauchySeq_iff_cauchySeq_of_twoNorm_eq_innerTwoNorm 𝕜 H _ _ _
    (TwoNormedSpace.ofInnerProductSpace h) (fun _ _ ↦ rfl) u

/-- Under `TwoNormedSpace.ofInnerProductSpace`, `2`-convergence coincides with norm convergence in
`H`. -/
theorem twoTendsto_iff_tendsto_ofInnerProductSpace {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (h : ∃ u v : H, LinearIndependent 𝕜 ![u, v]) {u : ℕ → H} {x : H} :
    @TwoTendsto 𝕜 H _ _ _ (TwoNormedSpace.ofInnerProductSpace h) u x ↔
      Filter.Tendsto u Filter.atTop (𝓝 x) :=
  @twoTendsto_iff_tendsto 𝕜 H _ _ _ (TwoNormedSpace.ofInnerProductSpace h) _
    (withSeminorms_ofInnerProductSpace h) u x

/-- An inner product space equipped with `TwoNormedSpace.ofInnerProductSpace` is a `2`-Banach space
if and only if `H` is complete (`CompleteSpace H`, i.e. a Hilbert space). -/
theorem isTwoBanachSpace_iff_completeSpace_ofInnerProductSpace {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (h : ∃ u v : H, LinearIndependent 𝕜 ![u, v]) :
    @IsTwoBanachSpace 𝕜 H _ _ _ (TwoNormedSpace.ofInnerProductSpace h) ↔ CompleteSpace H := by
  constructor
  · intro hbanach
    refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
    have hu2 : @IsTwoCauchySeq 𝕜 H _ _ _ (TwoNormedSpace.ofInnerProductSpace h) u :=
      (isTwoCauchySeq_iff_cauchySeq_ofInnerProductSpace h).mpr hu
    obtain ⟨x, hx⟩ := @IsTwoBanachSpace.exists_twoTendsto_of_isTwoCauchySeq 𝕜 H _ _ _
      (TwoNormedSpace.ofInnerProductSpace h) hbanach u hu2
    exact ⟨x, (twoTendsto_iff_tendsto_ofInnerProductSpace h).mp hx⟩
  · intro hcomp
    refine @IsTwoBanachSpace.mk 𝕜 H _ _ _ (TwoNormedSpace.ofInnerProductSpace h) fun u hu ↦ ?_
    have hc : CauchySeq u := (isTwoCauchySeq_iff_cauchySeq_ofInnerProductSpace h).mp hu
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
    exact ⟨x, (twoTendsto_iff_tendsto_ofInnerProductSpace h).mpr hx⟩

end InnerProductTwoNorm

/-! ### Section 3: Concrete global instances on `EuclideanSpace` and `lp (fun _ : ℕ ↦ 𝕜) 2` -/

section ConcreteHilbertInstances

private lemma exists_linearIndependent_pair_euclideanSpace {𝕜 ι : Type*} [RCLike 𝕜]
    [Nontrivial ι] :
    ∃ u v : EuclideanSpace 𝕜 ι, LinearIndependent 𝕜 ![u, v] := by
  classical
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  refine ⟨EuclideanSpace.single i (1 : 𝕜), EuclideanSpace.single j (1 : 𝕜), ?_⟩
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have hi : a = 0 := by
    have h := congr_fun (congr_arg WithLp.ofLp hab) i
    simpa [hij.symm] using h
  have hj : b = 0 := by
    have h := congr_fun (congr_arg WithLp.ofLp hab) j
    simpa [hij] using h
  exact ⟨hi, hj⟩

/-- Canonical Gram `TwoNormedSpace` instance on `EuclideanSpace 𝕜 ι` over `[Fintype ι]` with
`[Nontrivial ι]`. -/
noncomputable instance instTwoNormedSpaceEuclideanSpace {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [Nontrivial ι] : TwoNormedSpace 𝕜 (EuclideanSpace 𝕜 ι) :=
  TwoNormedSpace.ofInnerProductSpace (by
    obtain ⟨u, v, huv⟩ := exists_linearIndependent_pair_euclideanSpace (𝕜 := 𝕜) (ι := ι)
    exact ⟨u, v, huv⟩)

/-- Canonical Gram `TwoNormedSpace` instance on `EuclideanSpace 𝕜 (Fin n)` for `[Fact (2 ≤ n)]`. -/
noncomputable instance instTwoNormedSpaceEuclideanSpaceFin {𝕜 : Type*} {n : ℕ} [RCLike 𝕜]
    [Fact (2 ≤ n)] : TwoNormedSpace 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
  TwoNormedSpace.ofInnerProductSpace (by
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr Fact.out
    obtain ⟨u, v, huv⟩ := exists_linearIndependent_pair_euclideanSpace (𝕜 := 𝕜) (ι := Fin n)
    exact ⟨u, v, huv⟩)

/-- `twoNorm 𝕜` on `EuclideanSpace 𝕜 ι` equals `innerTwoNorm 𝕜`. -/
theorem twoNorm_euclideanSpace_eq {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [Nontrivial ι]
    (x y : EuclideanSpace 𝕜 ι) :
    twoNorm 𝕜 x y = innerTwoNorm 𝕜 x y := rfl

/-- Strict convexity of `EuclideanSpace 𝕜 ι` (`[Fintype ι] [Nontrivial ι]`). -/
instance instIsStrictlyConvexTwoNormEuclideanSpace {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [Nontrivial ι] : IsStrictlyConvexTwoNorm 𝕜 (EuclideanSpace 𝕜 ι) :=
  isStrictlyConvexTwoNorm_of_twoNorm_eq_innerTwoNorm (fun _ _ ↦ rfl)

/-- Strict convexity of `EuclideanSpace 𝕜 (Fin n)` (`[Fact (2 ≤ n)]`). -/
instance instIsStrictlyConvexTwoNormEuclideanSpaceFin {𝕜 : Type*} {n : ℕ} [RCLike 𝕜]
    [Fact (2 ≤ n)] : IsStrictlyConvexTwoNorm 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
  isStrictlyConvexTwoNorm_of_twoNorm_eq_innerTwoNorm (fun _ _ ↦ rfl)

private lemma isTwoBanachSpace_of_twoNorm_eq_innerTwoNorm {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [TwoNormedSpace 𝕜 H]
    (htwo : ∀ x y : H, twoNorm 𝕜 x y = innerTwoNorm 𝕜 x y) :
    IsTwoBanachSpace 𝕜 H := by
  refine ⟨fun u hu ↦ ?_⟩
  have hc : CauchySeq u :=
    (isTwoCauchySeq_iff_cauchySeq_of_twoNorm_eq_innerTwoNorm htwo).mp hu
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨x, (twoTendsto_iff_tendsto (withSeminorms_of_twoNorm_eq_innerTwoNorm htwo)).mpr hx⟩

/-- `2`-Banach completeness of `EuclideanSpace 𝕜 ι` (`[Fintype ι] [Nontrivial ι]`). -/
instance instIsTwoBanachSpaceEuclideanSpace {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [Nontrivial ι] : IsTwoBanachSpace 𝕜 (EuclideanSpace 𝕜 ι) :=
  isTwoBanachSpace_of_twoNorm_eq_innerTwoNorm (fun _ _ ↦ rfl)

/-- `2`-Banach completeness of `EuclideanSpace 𝕜 (Fin n)` (`[Fact (2 ≤ n)]`). -/
instance instIsTwoBanachSpaceEuclideanSpaceFin {𝕜 : Type*} {n : ℕ} [RCLike 𝕜]
    [Fact (2 ≤ n)] : IsTwoBanachSpace 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
  isTwoBanachSpace_of_twoNorm_eq_innerTwoNorm (fun _ _ ↦ rfl)

/-- The norm topology of `EuclideanSpace 𝕜 (Fin n)` (`[Fact (2 ≤ n)]`) is induced by
`twoNormSeminormFamily 𝕜 (EuclideanSpace 𝕜 (Fin n))`. -/
theorem withSeminorms_euclideanSpace_twoNorm {𝕜 : Type*} {n : ℕ} [RCLike 𝕜] [Fact (2 ≤ n)] :
    WithSeminorms (twoNormSeminormFamily 𝕜 (EuclideanSpace 𝕜 (Fin n))) :=
  withSeminorms_of_twoNorm_eq_innerTwoNorm (fun _ _ ↦ rfl)

/-- **Planar determinant formula**: on `EuclideanSpace 𝕜 (Fin 2)`,
`twoNorm 𝕜 x y = ‖x 0 * y 1 - x 1 * y 0‖`. -/
theorem twoNorm_euclideanSpace_fin_two {𝕜 : Type*} [RCLike 𝕜]
    (x y : EuclideanSpace 𝕜 (Fin 2)) :
    twoNorm 𝕜 x y = ‖x 0 * y 1 - x 1 * y 0‖ := by
  rw [twoNorm_euclideanSpace_eq, innerTwoNorm_apply]
  have hx : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_two]
  have hy : ‖y‖ ^ 2 = ‖y 0‖ ^ 2 + ‖y 1‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_two]
  have hxy : ⟪x, y⟫_𝕜 = y 0 * conj (x 0) + y 1 * conj (x 1) := by
    simp [EuclideanSpace.inner_eq_star_dotProduct]
  have hlagrange : (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) * (‖y 0‖ ^ 2 + ‖y 1‖ ^ 2) -
      ‖y 0 * conj (x 0) + y 1 * conj (x 1)‖ ^ 2 = ‖x 0 * y 1 - x 1 * y 0‖ ^ 2 := by
    simp only [RCLike.norm_sq_eq_def, map_add, map_sub, RCLike.mul_re, RCLike.mul_im,
      RCLike.conj_re, RCLike.conj_im]
    ring
  rw [hx, hy, hxy, hlagrange, Real.sqrt_sq (norm_nonneg _)]

private lemma orthonormal_lp_single_zero_one (𝕜 : Type*) [RCLike 𝕜] :
    Orthonormal 𝕜 ![lp.single (E := fun _ : ℕ ↦ 𝕜) 2 0 1,
      lp.single (E := fun _ : ℕ ↦ 𝕜) 2 1 1] := by
  rw [orthonormal_vecCons_iff]
  refine ⟨?_, ?_, ?_⟩
  · simp [lp.norm_single]
  · intro i
    fin_cases i
    simp [lp.inner_single_left]
  · rw [orthonormal_subsingleton_iff]
    intro i
    fin_cases i
    simp [lp.norm_single]

private lemma exists_linearIndependent_pair_lp_two (𝕜 : Type*) [RCLike 𝕜] :
    ∃ u v : lp (fun _ : ℕ ↦ 𝕜) 2, LinearIndependent 𝕜 ![u, v] :=
  ⟨_, _, (orthonormal_lp_single_zero_one 𝕜).linearIndependent⟩

/-- Canonical Gram `TwoNormedSpace` instance on the sequence Hilbert space
`lp (fun _ : ℕ ↦ 𝕜) 2`. -/
noncomputable instance instTwoNormedSpaceLpTwo {𝕜 : Type*} [RCLike 𝕜] :
    TwoNormedSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) :=
  TwoNormedSpace.ofInnerProductSpace (by
    obtain ⟨u, v, huv⟩ := exists_linearIndependent_pair_lp_two 𝕜
    exact ⟨u, v, huv⟩)

/-- `twoNorm 𝕜` on `lp (fun _ : ℕ ↦ 𝕜) 2` equals `innerTwoNorm 𝕜`. -/
theorem twoNorm_lp_two_eq {𝕜 : Type*} [RCLike 𝕜] (x y : lp (fun _ : ℕ ↦ 𝕜) 2) :
    twoNorm 𝕜 x y = innerTwoNorm 𝕜 x y := rfl

/-- Strict convexity of `lp (fun _ : ℕ ↦ 𝕜) 2`. -/
instance instIsStrictlyConvexTwoNormLpTwo {𝕜 : Type*} [RCLike 𝕜] :
    IsStrictlyConvexTwoNorm 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) :=
  isStrictlyConvexTwoNorm_ofInnerProductSpace (exists_linearIndependent_pair_lp_two 𝕜)

/-- `2`-Banach completeness of `lp (fun _ : ℕ ↦ 𝕜) 2`. -/
instance instIsTwoBanachSpaceLpTwo {𝕜 : Type*} [RCLike 𝕜] :
    IsTwoBanachSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) :=
  (isTwoBanachSpace_iff_completeSpace_ofInnerProductSpace
    (exists_linearIndependent_pair_lp_two 𝕜)).mpr inferInstance

/-- The norm topology of `lp (fun _ : ℕ ↦ 𝕜) 2` is induced by
`twoNormSeminormFamily 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)`. -/
theorem withSeminorms_lp_two_twoNorm {𝕜 : Type*} [RCLike 𝕜] :
    WithSeminorms (twoNormSeminormFamily 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) :=
  withSeminorms_of_twoNorm_eq_innerTwoNorm (fun _ _ ↦ rfl)

end ConcreteHilbertInstances

/-! ### Section 4: Incomplete strictly convex pre-Hilbert 2-normed witness on `ℕ →₀ 𝕜` -/

section IncompleteFinsuppWitness

private lemma linearIndependent_pair_toLp_iff {𝕜 : Type*} [RCLike 𝕜] (u v : ℕ →₀ 𝕜) :
    LinearIndependent 𝕜 ![Finsupp.toLp (2 : ℝ≥0∞) u, Finsupp.toLp (2 : ℝ≥0∞) v] ↔
      LinearIndependent 𝕜 ![u, v] := by
  simp only [LinearIndependent.pair_iff]
  refine forall₂_congr fun a b ↦ ?_
  rw [← Finsupp.toLp_smul, ← Finsupp.toLp_smul, ← map_add,
    ← map_zero (Finsupp.toLp (α := ℕ) (E := 𝕜) (2 : ℝ≥0∞)),
    (Finsupp.toLp_injective (α := ℕ) (E := 𝕜) 2).eq_iff]

private lemma linearIndependent_finsupp_single_zero_one (𝕜 : Type*) [RCLike 𝕜] :
    LinearIndependent 𝕜 ![Finsupp.single (0 : ℕ) (1 : 𝕜), Finsupp.single (1 : ℕ) (1 : 𝕜)] := by
  rw [← linearIndependent_pair_toLp_iff, Finsupp.toLp_single, Finsupp.toLp_single]
  exact (orthonormal_lp_single_zero_one 𝕜).linearIndependent

/-- Pre-Hilbert `TwoNormedSpace` instance on `ℕ →₀ 𝕜`, pulled back from `lp (fun _ : ℕ ↦ 𝕜) 2`
along `Finsupp.toLp 2`. -/
noncomputable instance instTwoNormedSpaceFinsupp {𝕜 : Type*} [RCLike 𝕜] :
    TwoNormedSpace 𝕜 (ℕ →₀ 𝕜) where
  twoNorm' u v := twoNorm 𝕜 (Finsupp.toLp (2 : ℝ≥0∞) u) (Finsupp.toLp (2 : ℝ≥0∞) v)
  exists_linearIndependent_pair := by
    exact ⟨_, _, linearIndependent_finsupp_single_zero_one 𝕜⟩
  twoNorm_eq_zero_iff' u v := by
    rw [twoNorm_eq_zero_iff, linearIndependent_pair_toLp_iff]
  twoNorm_comm' u v := twoNorm_comm _ _
  twoNorm_smul_left' c u v := by rw [Finsupp.toLp_smul, twoNorm_smul_left]
  twoNorm_add_le' u v w := by rw [map_add]; exact twoNorm_add_le _ _ _

/-- `twoNorm 𝕜` on `ℕ →₀ 𝕜` is the pullback of `twoNorm 𝕜` on `lp (fun _ : ℕ ↦ 𝕜) 2`. -/
theorem twoNorm_finsupp_eq {𝕜 : Type*} [RCLike 𝕜] (u v : ℕ →₀ 𝕜) :
    twoNorm 𝕜 u v = twoNorm 𝕜 (Finsupp.toLp (2 : ℝ≥0∞) u) (Finsupp.toLp (2 : ℝ≥0∞) v) := rfl

/-- Strict convexity of the pre-Hilbert `2`-normed space `ℕ →₀ 𝕜`. -/
instance instIsStrictlyConvexTwoNormFinsupp {𝕜 : Type*} [RCLike 𝕜] :
    IsStrictlyConvexTwoNorm 𝕜 (ℕ →₀ 𝕜) where
  eq_of_twoNorm_add_eq {x y z} hxz hyz hxyz hz := by
    apply Finsupp.toLp_injective (α := ℕ) (E := 𝕜) 2
    rw [twoNorm_finsupp_eq] at hxz hyz hxyz
    rw [map_add] at hxyz
    refine IsStrictlyConvexTwoNorm.eq_of_twoNorm_add_eq hxz hyz hxyz ?_
    intro hmem
    apply hz
    rw [Submodule.mem_span_pair] at hmem ⊢
    obtain ⟨a, b, hab⟩ := hmem
    refine ⟨a, b, Finsupp.toLp_injective (α := ℕ) (E := 𝕜) 2 ?_⟩
    simpa only [map_add, Finsupp.toLp_smul] using hab

/-- **Incompleteness of `ℕ →₀ 𝕜`**: the strictly convex pre-Hilbert `2`-normed space of finitely
supported sequences over `𝕜` (`[RCLike 𝕜]`) is not a `2`-Banach space, witnessed by the geometric
partial sums `∑ k ∈ Finset.range (n + 1), ((2 : 𝕜)⁻¹) ^ k • Finsupp.single k 1`. -/
theorem not_isTwoBanachSpace_finsupp {𝕜 : Type*} [RCLike 𝕜] :
    ¬ IsTwoBanachSpace 𝕜 (ℕ →₀ 𝕜) := by
  intro hbanach
  let u : ℕ → (ℕ →₀ 𝕜) := fun n ↦
    ∑ k ∈ Finset.range (n + 1), ((2 : 𝕜)⁻¹) ^ k • Finsupp.single k (1 : 𝕜)
  let termLp : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2 := fun k ↦
    ((2 : 𝕜)⁻¹) ^ k • lp.single (E := fun _ : ℕ ↦ 𝕜) 2 k 1
  have hmap_u : ∀ n : ℕ, Finsupp.toLp (2 : ℝ≥0∞) (u n) = ∑ k ∈ Finset.range (n + 1), termLp k := by
    intro n
    simp only [u, termLp, map_sum, Finsupp.toLp_smul, Finsupp.toLp_single]
  have hnorm_half : ‖(2 : 𝕜)⁻¹‖ = (2 : ℝ)⁻¹ := by
    have h2 : (2 : 𝕜) = ((2 : ℝ) : 𝕜) := by norm_cast
    rw [norm_inv, h2, RCLike.norm_ofReal, abs_of_pos two_pos]
  have hsummable : Summable (fun k : ℕ ↦ ‖termLp k‖) := by
    have hcongr : (fun k : ℕ ↦ ‖termLp k‖) = fun k : ℕ ↦ (1 / 2 : ℝ) ^ k := by
      ext k
      rw [norm_smul, norm_pow, hnorm_half, lp.norm_single zero_lt_two, norm_one, mul_one, one_div]
    rw [hcongr]
    exact summable_geometric_two
  have hcauchy_lp : CauchySeq (fun n : ℕ ↦ Finsupp.toLp (2 : ℝ≥0∞) (u n)) := by
    have hsum_term : Summable termLp := .of_norm hsummable
    have htend : Filter.Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), termLp k)
        Filter.atTop (𝓝 (∑' k, termLp k)) :=
      (hsum_term.hasSum.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
    simpa only [hmap_u] using htend.cauchySeq
  have hnorm_lim : Filter.Tendsto
      (fun p : ℕ × ℕ ↦ ‖Finsupp.toLp (2 : ℝ≥0∞) (u p.1) - Finsupp.toLp (2 : ℝ≥0∞) (u p.2)‖)
      Filter.atTop (𝓝 0) := by
    rw [Metric.cauchySeq_iff] at hcauchy_lp
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy_lp ε hε
    refine ⟨(N, N), fun p hp ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_norm, ← dist_eq_norm]
    exact hN p.1 hp.1 p.2 hp.2
  have hcauchy2_fin : IsTwoCauchySeq 𝕜 u := by
    rw [isTwoCauchySeq_iff]
    refine ⟨Finsupp.single 0 1, Finsupp.single 1 1,
      linearIndependent_finsupp_single_zero_one 𝕜, ?_, ?_⟩
    · refine squeeze_zero (fun _ ↦ twoNorm_nonneg _ _) (fun p ↦ ?_) hnorm_lim
      rw [twoNorm_finsupp_eq, map_sub, twoNorm_lp_two_eq]
      have h1 : ‖Finsupp.toLp (2 : ℝ≥0∞) (Finsupp.single (0 : ℕ) (1 : 𝕜))‖ = 1 := by
        simp [Finsupp.toLp_single, lp.norm_single]
      simpa only [h1, mul_one] using
        innerTwoNorm_le_norm_mul
          (Finsupp.toLp (2 : ℝ≥0∞) (u p.1) - Finsupp.toLp (2 : ℝ≥0∞) (u p.2))
          (Finsupp.toLp (2 : ℝ≥0∞) (Finsupp.single 0 1))
    · refine squeeze_zero (fun _ ↦ twoNorm_nonneg _ _) (fun p ↦ ?_) hnorm_lim
      rw [twoNorm_finsupp_eq, map_sub, twoNorm_lp_two_eq]
      have h1 : ‖Finsupp.toLp (2 : ℝ≥0∞) (Finsupp.single (1 : ℕ) (1 : 𝕜))‖ = 1 := by
        simp [Finsupp.toLp_single, lp.norm_single]
      simpa only [h1, mul_one] using
        innerTwoNorm_le_norm_mul
          (Finsupp.toLp (2 : ℝ≥0∞) (u p.1) - Finsupp.toLp (2 : ℝ≥0∞) (u p.2))
          (Finsupp.toLp (2 : ℝ≥0∞) (Finsupp.single 1 1))
  obtain ⟨x, hx⟩ := IsTwoBanachSpace.exists_twoTendsto_of_isTwoCauchySeq hcauchy2_fin
  have hx_sum : Filter.Tendsto
      (fun n : ℕ ↦ twoNorm 𝕜 (u n - x) (Finsupp.single 0 1) +
        twoNorm 𝕜 (u n - x) (Finsupp.single 1 1)) Filter.atTop (𝓝 0) := by
    simpa using (hx (Finsupp.single 0 1)).add (hx (Finsupp.single 1 1))
  have hnorm_to_zero : Filter.Tendsto
      (fun n : ℕ ↦ ‖Finsupp.toLp (2 : ℝ≥0∞) (u n - x)‖) Filter.atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hx_sum
    have hb := norm_le_innerTwoNorm_add (orthonormal_lp_single_zero_one 𝕜)
      (Finsupp.toLp (2 : ℝ≥0∞) (u n - x))
    rw [twoNorm_finsupp_eq, twoNorm_finsupp_eq, twoNorm_lp_two_eq, twoNorm_lp_two_eq,
      Finsupp.toLp_single, Finsupp.toLp_single]
    exact hb
  let k : ℕ := x.support.sup id + 1
  have hxk : x k = 0 := by
    rw [← Finsupp.notMem_support_iff]
    intro hmem
    have hle : k ≤ x.support.sup id := Finset.le_sup (f := id) hmem
    omega
  have hcoord_to_zero : Filter.Tendsto
      (fun n : ℕ ↦ ‖(u n - x) k‖) Filter.atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hnorm_to_zero
    have hle := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (Finsupp.toLp (2 : ℝ≥0∞) (u n - x)) k
    simpa [Finsupp.toLp_apply] using hle
  have hev : ∀ᶠ n : ℕ in Filter.atTop, ‖(u n - x) k‖ = ((2 : ℝ)⁻¹) ^ k := by
    filter_upwards [Filter.eventually_ge_atTop k] with n hn
    have huk : u n k = ((2 : 𝕜)⁻¹) ^ k := by
      change FunLike.evalLinearMap 𝕜 (ℕ →₀ 𝕜) k (u n) = _
      simp only [u, map_sum, FunLike.evalLinearMap_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one, mul_zero]
      simp [show k < n + 1 by omega]
    rw [FunLike.coe_sub, Pi.sub_apply, huk, hxk, sub_zero, norm_pow, hnorm_half]
  have hconst_lim : Filter.Tendsto (fun _ : ℕ ↦ ((2 : ℝ)⁻¹) ^ k) Filter.atTop (𝓝 0) :=
    hcoord_to_zero.congr' hev
  have hzero : ((2 : ℝ)⁻¹) ^ k = 0 := tendsto_nhds_unique tendsto_const_nhds hconst_lim
  have hpos : (0 : ℝ) < ((2 : ℝ)⁻¹) ^ k := by positivity
  linarith

end IncompleteFinsuppWitness

/-! ### Section 5: Non-strictly-convex `ℓ^∞` cross-product 2-norm on `Fin 3 → ℝ` -/

section LinfCrossTwoNorm

/-- The `ℓ^∞` cross-product binary `2`-norm on `Fin 3 → ℝ`:
`max (max |x 1 * y 2 - x 2 * y 1| |x 2 * y 0 - x 0 * y 2|) |x 0 * y 1 - x 1 * y 0|`. -/
@[expose]
def linfCrossTwoNorm (x y : Fin 3 → ℝ) : ℝ :=
  max (max |x 1 * y 2 - x 2 * y 1| |x 2 * y 0 - x 0 * y 2|) |x 0 * y 1 - x 1 * y 0|

/-- Definitional unfolding of `linfCrossTwoNorm` as a binary function. -/
theorem linfCrossTwoNorm_def :
    linfCrossTwoNorm = fun x y : Fin 3 → ℝ ↦
      max (max |x 1 * y 2 - x 2 * y 1| |x 2 * y 0 - x 0 * y 2|) |x 0 * y 1 - x 1 * y 0| := rfl

@[simp, grind =]
theorem linfCrossTwoNorm_apply (x y : Fin 3 → ℝ) :
    linfCrossTwoNorm x y =
      max (max |x 1 * y 2 - x 2 * y 1| |x 2 * y 0 - x 0 * y 2|) |x 0 * y 1 - x 1 * y 0| := rfl

private lemma linfCrossTwoNorm_eq_norm_crossProduct (x y : Fin 3 → ℝ) :
    linfCrossTwoNorm x y = ‖x ⨯₃ y‖ := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [Pi.norm_def, huniv]
  simp only [Finset.sup_insert, Finset.sup_singleton, NNReal.coe_max, coe_nnNorm, Real.norm_eq_abs,
    cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, linfCrossTwoNorm_apply]
  ac_rfl

private lemma exists_linearIndependent_pair_fin_three :
    ∃ u v : Fin 3 → ℝ, LinearIndependent ℝ ![u, v] := by
  refine ⟨![1, 0, 0], ![0, 1, 0], ?_⟩
  rw [← crossProduct_ne_zero_iff_linearIndependent]
  intro h0
  have h2 := congr_fun h0 2
  norm_num [cross_apply] at h2

/-- Global `TwoNormedSpace` instance on `Fin 3 → ℝ` given by `linfCrossTwoNorm`. -/
instance instTwoNormedSpaceFinThree : TwoNormedSpace ℝ (Fin 3 → ℝ) where
  twoNorm' := linfCrossTwoNorm
  exists_linearIndependent_pair := by
    obtain ⟨u, v, huv⟩ := exists_linearIndependent_pair_fin_three
    exact ⟨u, v, huv⟩
  twoNorm_eq_zero_iff' x y := by
    classical
    rw [linfCrossTwoNorm_eq_norm_crossProduct, norm_eq_zero,
      ← not_iff_not, ← ne_eq, crossProduct_ne_zero_iff_linearIndependent, not_not]
  twoNorm_comm' x y := by
    rw [linfCrossTwoNorm_eq_norm_crossProduct, linfCrossTwoNorm_eq_norm_crossProduct,
      ← cross_anticomm, norm_neg]
  twoNorm_smul_left' c x y := by
    rw [linfCrossTwoNorm_eq_norm_crossProduct, linfCrossTwoNorm_eq_norm_crossProduct,
      LinearMap.map_smul₂, norm_smul]
  twoNorm_add_le' x y z := by
    rw [linfCrossTwoNorm_eq_norm_crossProduct, linfCrossTwoNorm_eq_norm_crossProduct,
      linfCrossTwoNorm_eq_norm_crossProduct, LinearMap.map_add₂]
    exact norm_add_le _ _

/-- `twoNorm ℝ` on `Fin 3 → ℝ` equals `linfCrossTwoNorm`. -/
theorem twoNorm_fin_three_eq (x y : Fin 3 → ℝ) :
    twoNorm ℝ x y = linfCrossTwoNorm x y := rfl

/-- `(Fin 3 → ℝ)` with `linfCrossTwoNorm` is a `2`-Banach space over `ℝ`. -/
instance instIsTwoBanachSpaceFinThree : IsTwoBanachSpace ℝ (Fin 3 → ℝ) :=
  isTwoBanachSpace_of_finiteDimensional

/-- The standard topology on `Fin 3 → ℝ` is induced by `twoNormSeminormFamily ℝ (Fin 3 → ℝ)`. -/
theorem withSeminorms_fin_three_twoNorm :
    WithSeminorms (twoNormSeminormFamily ℝ (Fin 3 → ℝ)) :=
  withSeminorms_twoNormSeminormFamily_of_finiteDimensional

/-- **Failure of strict convexity in dimension `3`**: `(Fin 3 → ℝ, linfCrossTwoNorm)` is a
`2`-Banach space over `ℝ` that is not strictly convex, witnessed by `![1, 0, 0]`, `![1, 1, 0]`,
and `![0, 0, 1]`. -/
theorem not_isStrictlyConvexTwoNorm_fin_three :
    ¬ IsStrictlyConvexTwoNorm ℝ (Fin 3 → ℝ) := by
  intro hsc
  let x : Fin 3 → ℝ := ![1, 0, 0]
  let y : Fin 3 → ℝ := ![1, 1, 0]
  let z : Fin 3 → ℝ := ![0, 0, 1]
  have hxz : twoNorm ℝ x z = 1 := by
    norm_num [twoNorm_fin_three_eq, linfCrossTwoNorm_apply, x, z]
  have hyz : twoNorm ℝ y z = 1 := by
    norm_num [twoNorm_fin_three_eq, linfCrossTwoNorm_apply, y, z]
  have hxyz : twoNorm ℝ (x + y) z = 2 := by
    norm_num [twoNorm_fin_three_eq, linfCrossTwoNorm_apply, x, y, z]
  have hz_nmem : z ∉ Submodule.span ℝ ({x, y} : Set (Fin 3 → ℝ)) := by
    rw [Submodule.mem_span_pair]
    rintro ⟨a, b, hab⟩
    have h2 := congr_fun hab 2
    norm_num [x, y, z] at h2
  have hxy_eq : x = y := IsStrictlyConvexTwoNorm.eq_of_twoNorm_add_eq hxz hyz hxyz hz_nmem
  have h1 := congr_fun hxy_eq 1
  norm_num [x, y] at h1

end LinfCrossTwoNorm

end PaperLib.NormedSpace

/-! ### Section 6: Algebraic Wronskian dependence and degree bound -/

namespace PaperLib.Polynomial

open _root_.Polynomial

/-- Left `R`-scalar linearity of `Polynomial.wronskian`. -/
@[simp, grind =]
theorem wronskian_smul_left {R : Type*} [CommRing R] (c : R) (f g : R[X]) :
    wronskian (c • f) g = c • wronskian f g :=
  (wronskianBilin R).map_smul₂ c f g

/-- Right `R`-scalar linearity of `Polynomial.wronskian`. -/
@[simp, grind =]
theorem wronskian_smul_right {R : Type*} [CommRing R] (c : R) (f g : R[X]) :
    wronskian f (c • g) = c • wronskian f g :=
  (wronskianBilin R f).map_smul c g

/-- **Algebraic Wronskian criterion for linear dependence**: over a field `K` of characteristic
zero, `wronskian f g = 0` in `K[X]` if and only if `![f, g]` is not `K`-linearly independent. -/
theorem wronskian_eq_zero_iff {K : Type*} [Field K] [CharZero K] {f g : K[X]} :
    wronskian f g = 0 ↔ ¬ LinearIndependent K ![f, g] := by
  rw [linearIndependent_iff_hasseWronskian_ne_zero, hasseWronskian_fin_two]
  simp

/-- **Sharp Wronskian degree bound on `Polynomial.degreeLE`**: for `1 ≤ n` and
`f, g ∈ Polynomial.degreeLE R n`, `(wronskian f g).natDegree ≤ 2 * n - 2` due to cancellation of
the top `X ^ (2 * n - 1)` coefficients. -/
theorem natDegree_wronskian_le {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    {f g : R[X]} (hf : f ∈ degreeLE R n) (hg : g ∈ degreeLE R n) :
    (wronskian f g).natDegree ≤ 2 * n - 2 := by
  have hf_coeff : ∀ i : ℕ, n < i → f.coeff i = 0 := fun i hi ↦
    coeff_eq_zero_of_degree_lt ((mem_degreeLE.mp hf).trans_lt (WithBot.coe_lt_coe.mpr hi))
  have hg_coeff : ∀ j : ℕ, n < j → g.coeff j = 0 := fun j hj ↦
    coeff_eq_zero_of_degree_lt ((mem_degreeLE.mp hg).trans_lt (WithBot.coe_lt_coe.mpr hj))
  have hdf_coeff : ∀ i : ℕ, n ≤ i → f.derivative.coeff i = 0 := by
    intro i hi
    rw [coeff_derivative, hf_coeff (i + 1) (by omega), zero_mul]
  have hdg_coeff : ∀ j : ℕ, n ≤ j → g.derivative.coeff j = 0 := by
    intro j hj
    rw [coeff_derivative, hg_coeff (j + 1) (by omega), zero_mul]
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  change (f * g.derivative - f.derivative * g).coeff k = 0
  rw [coeff_sub]
  have hn1 : n - 1 + 1 = n := by omega
  have hcast : ((n - 1 : ℕ) : R) + 1 = (n : R) := by
    simpa using congr_arg (Nat.cast (R := R)) hn1
  rcases eq_or_lt_of_le (show 2 * n - 1 ≤ k by omega) with rfl | hk2
  · have hleft : (f * g.derivative).coeff (2 * n - 1) = f.coeff n * (g.coeff n * (n : R)) := by
      rw [coeff_mul, Finset.sum_eq_single (n, n - 1)]
      · rw [coeff_derivative, hn1, hcast]
      · rintro ⟨a, b⟩ hab hne
        rw [Finset.mem_antidiagonal] at hab
        by_cases ha : n < a
        · rw [hf_coeff a ha, zero_mul]
        · have hb : n ≤ b := by
            by_cases han : a = n
            · exfalso; apply hne; ext <;> omega
            · omega
          rw [hdg_coeff b hb, mul_zero]
      · intro hmem
        exfalso
        exact hmem (Finset.mem_antidiagonal.mpr (by omega))
    have hright : (f.derivative * g).coeff (2 * n - 1) = (f.coeff n * (n : R)) * g.coeff n := by
      rw [coeff_mul, Finset.sum_eq_single (n - 1, n)]
      · rw [coeff_derivative, hn1, hcast]
      · rintro ⟨a, b⟩ hab hne
        rw [Finset.mem_antidiagonal] at hab
        by_cases hb : n < b
        · rw [hg_coeff b hb, mul_zero]
        · have ha : n ≤ a := by
            by_cases hbn : b = n
            · exfalso; apply hne; ext <;> omega
            · omega
          rw [hdf_coeff a ha, zero_mul]
      · intro hmem
        exfalso
        exact hmem (Finset.mem_antidiagonal.mpr (by omega))
    rw [hleft, hright]
    ring
  · have hleft0 : (f * g.derivative).coeff k = 0 := by
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ ?_
      rw [Finset.mem_antidiagonal] at hab
      by_cases ha : n < a
      · rw [hf_coeff a ha, zero_mul]
      · rw [hdg_coeff b (by omega), mul_zero]
    have hright0 : (f.derivative * g).coeff k = 0 := by
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ ?_
      rw [Finset.mem_antidiagonal] at hab
      by_cases hb : n < b
      · rw [hg_coeff b hb, mul_zero]
      · rw [hdf_coeff a (by omega), zero_mul]
    rw [hleft0, hright0, sub_zero]

/-- `WithBot ℕ` degree version of `PaperLib.Polynomial.natDegree_wronskian_le`: for `1 ≤ n` and
`f, g ∈ Polynomial.degreeLE R n`, `(wronskian f g).degree ≤ (2 * n - 2 : ℕ)`. -/
theorem degree_wronskian_le {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    {f g : R[X]} (hf : f ∈ degreeLE R n) (hg : g ∈ degreeLE R n) :
    (wronskian f g).degree ≤ (2 * n - 2 : ℕ) :=
  degree_le_natDegree.trans (WithBot.coe_le_coe.mpr (natDegree_wronskian_le hn hf hg))

end PaperLib.Polynomial

/-! ### Section 7: White's nodal Wronskian 2-norm on `Polynomial.degreeLE 𝕜 n` -/

namespace PaperLib.NormedSpace

section WronskianTwoNorm

/-- **White's nodal Wronskian `2`-norm** on `Polynomial.degreeLE 𝕜 n` associated with `2 * n`
evaluation nodes `t : Fin (2 * n) → 𝕜`. -/
@[expose]
noncomputable def wronskianTwoNorm (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (t : Fin (2 * n) → 𝕜)
    (f g : _root_.Polynomial.degreeLE 𝕜 n) : ℝ :=
  ∑ k : Fin (2 * n), ‖(_root_.Polynomial.wronskian (f : 𝕜[X]) (g : 𝕜[X])).eval (t k)‖

/-- Definitional unfolding of `wronskianTwoNorm` as a binary function. -/
theorem wronskianTwoNorm_def (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (t : Fin (2 * n) → 𝕜) :
    wronskianTwoNorm 𝕜 n t = fun f g : _root_.Polynomial.degreeLE 𝕜 n ↦
      ∑ k : Fin (2 * n), ‖(_root_.Polynomial.wronskian (f : 𝕜[X]) (g : 𝕜[X])).eval (t k)‖ := rfl

@[simp, grind =]
theorem wronskianTwoNorm_apply {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (t : Fin (2 * n) → 𝕜)
    (f g : _root_.Polynomial.degreeLE 𝕜 n) :
    wronskianTwoNorm 𝕜 n t f g =
      ∑ k : Fin (2 * n), ‖(_root_.Polynomial.wronskian (f : 𝕜[X]) (g : 𝕜[X])).eval (t k)‖ := rfl

/-- Pointwise determinant formula for `wronskianTwoNorm` in terms of polynomial and derivative
evaluations at the nodes `t k`. -/
theorem wronskianTwoNorm_eval_deriv {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (t : Fin (2 * n) → 𝕜)
    (f g : _root_.Polynomial.degreeLE 𝕜 n) :
    wronskianTwoNorm 𝕜 n t f g =
      ∑ k : Fin (2 * n),
        ‖(f : 𝕜[X]).eval (t k) * (g : 𝕜[X]).derivative.eval (t k) -
          (f : 𝕜[X]).derivative.eval (t k) * (g : 𝕜[X]).eval (t k)‖ := by
  rw [wronskianTwoNorm_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change ‖((f : 𝕜[X]) * (g : 𝕜[X]).derivative -
    (f : 𝕜[X]).derivative * (g : 𝕜[X])).eval (t k)‖ = _
  simp [_root_.Polynomial.eval_sub, _root_.Polynomial.eval_mul]

private noncomputable def degreeLEEquivFin (R : Type*) [Semiring R] (n : ℕ) :
    _root_.Polynomial.degreeLE R n ≃ₗ[R] Fin (n + 1) → R :=
  (LinearEquiv.ofEq _ _ _root_.Polynomial.degreeLT_succ_eq_degreeLE.symm).trans
    (_root_.Polynomial.degreeLTEquiv R (n + 1))

private instance instFiniteDimensionalDegreeLE {K : Type*} [DivisionRing K] (n : ℕ) :
    FiniteDimensional K (_root_.Polynomial.degreeLE K n) :=
  (degreeLEEquivFin K n).symm.finiteDimensional

private lemma finrank_degreeLE_eq {K : Type*} [DivisionRing K] (n : ℕ) :
    Module.finrank K (_root_.Polynomial.degreeLE K n) = n + 1 := by
  rw [(degreeLEEquivFin K n).finrank_eq, Module.finrank_fin_fun]

/-- **White's Wronskian `TwoNormedSpace` structure** on `Polynomial.degreeLE 𝕜 n` for `1 ≤ n` and
pairwise distinct evaluation nodes `t : Fin (2 * n) → 𝕜`. -/
@[expose, instance_reducible]
noncomputable def wronskianTwoNormedSpace {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 1 ≤ n)
    {t : Fin (2 * n) → 𝕜} (ht : Function.Injective t) :
    TwoNormedSpace 𝕜 (_root_.Polynomial.degreeLE 𝕜 n) where
  twoNorm' := wronskianTwoNorm 𝕜 n t
  exists_linearIndependent_pair := by
    let p₀ : _root_.Polynomial.degreeLE 𝕜 n :=
      ⟨1, _root_.Polynomial.mem_degreeLE.mpr (by simp)⟩
    let p₁ : _root_.Polynomial.degreeLE 𝕜 n :=
      ⟨_root_.Polynomial.X, _root_.Polynomial.mem_degreeLE.mpr
        (by simpa using WithBot.coe_le_coe.mpr hn)⟩
    refine ⟨p₀, p₁, ?_⟩
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have hval : a • (1 : 𝕜[X]) + b • (_root_.Polynomial.X : 𝕜[X]) = 0 :=
      congr_arg Subtype.val hab
    have ha : a = 0 := by
      have h0 := congr_arg (fun q : 𝕜[X] ↦ q.coeff 0) hval
      simpa [_root_.Polynomial.coeff_one] using h0
    have hb : b = 0 := by
      have h1 := congr_arg (fun q : 𝕜[X] ↦ q.coeff 1) hval
      simpa [_root_.Polynomial.coeff_one] using h1
    exact ⟨ha, hb⟩
  twoNorm_eq_zero_iff' f g := by
    rw [wronskianTwoNorm_apply,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ norm_nonneg _)]
    simp only [Finset.mem_univ, forall_true_left, norm_eq_zero]
    have hli_sub : LinearIndependent 𝕜 ![f, g] ↔
        LinearIndependent 𝕜 ![(f : 𝕜[X]), (g : 𝕜[X])] := by
      have hcomp : ![(f : 𝕜[X]), (g : 𝕜[X])] =
          (_root_.Polynomial.degreeLE 𝕜 n).subtype ∘ ![f, g] := by
        ext i; fin_cases i <;> rfl
      rw [hcomp, LinearMap.linearIndependent_iff _ (Submodule.ker_subtype _)]
    rw [hli_sub, ← PaperLib.Polynomial.wronskian_eq_zero_iff]
    constructor
    · intro heval
      refine _root_.Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ ht heval ?_
      have hdeg := PaperLib.Polynomial.natDegree_wronskian_le hn f.property g.property
      simp only [Fintype.card_fin]
      omega
    · intro hw k
      rw [hw, _root_.Polynomial.eval_zero]
  twoNorm_comm' f g := by
    rw [wronskianTwoNorm_apply, wronskianTwoNorm_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← _root_.Polynomial.wronskian_neg_eq, _root_.Polynomial.eval_neg, norm_neg]
  twoNorm_smul_left' c f g := by
    rw [wronskianTwoNorm_apply, wronskianTwoNorm_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Submodule.coe_smul_of_tower, PaperLib.Polynomial.wronskian_smul_left,
      _root_.Polynomial.smul_eq_C_mul, _root_.Polynomial.eval_mul, _root_.Polynomial.eval_C,
      norm_mul]
  twoNorm_add_le' f₁ f₂ g := by
    rw [wronskianTwoNorm_apply, wronskianTwoNorm_apply, wronskianTwoNorm_apply,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [Submodule.coe_add, _root_.Polynomial.wronskian_add_left, _root_.Polynomial.eval_add]
    exact norm_add_le _ _

/-- **White's Wronskian `2`-Banach theorem**: for every `1 ≤ n` and pairwise distinct nodes
`t : Fin (2 * n) → 𝕜`, `(Polynomial.degreeLE 𝕜 n, wronskianTwoNorm 𝕜 n t)` is a `2`-Banach space
over `𝕜`. -/
theorem isTwoBanachSpace_wronskianTwoNormedSpace {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 1 ≤ n)
    {t : Fin (2 * n) → 𝕜} (ht : Function.Injective t) :
    @IsTwoBanachSpace 𝕜 (_root_.Polynomial.degreeLE 𝕜 n) _ _ _ (wronskianTwoNormedSpace hn ht) :=
  @isTwoBanachSpace_of_finiteDimensional 𝕜 (_root_.Polynomial.degreeLE 𝕜 n) _ _ _
    (wronskianTwoNormedSpace hn ht) _

/-- For `n = 1` and two distinct evaluation nodes `t : Fin 2 → 𝕜`, White's Wronskian `2`-norm on
the two-dimensional space `Polynomial.degreeLE 𝕜 (1 : ℕ)` is strictly convex. -/
theorem isStrictlyConvexTwoNorm_wronskianTwoNormedSpace_one {𝕜 : Type*} [RCLike 𝕜]
    {t : Fin (2 * 1) → 𝕜} (ht : Function.Injective t) :
    @IsStrictlyConvexTwoNorm 𝕜 (_root_.Polynomial.degreeLE 𝕜 (1 : ℕ)) _ _ _
      (wronskianTwoNormedSpace le_rfl ht) :=
  @isStrictlyConvexTwoNorm_of_finrank_eq_two 𝕜 (_root_.Polynomial.degreeLE 𝕜 (1 : ℕ)) _ _ _
    (wronskianTwoNormedSpace le_rfl ht) (finrank_degreeLE_eq 1)

end WronskianTwoNorm

end PaperLib.NormedSpace
