module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.LSeries.AbstractFuncEq
public import TauCeti.Algebra.Module.ZLattice.Covolume

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.Poisson.Lattice
import Mathlib.Analysis.Fourier.PoissonSummation
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Basic
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Inversion

/-!
# Epstein Zeta Functions of Positive Definite Matrices

For a positive integer $n \ge 1$ and a symmetric positive definite matrix
$u \in M_n(\mathbb{R})$, the **Epstein zeta function** is defined on $\mathrm{Re}(s) > n/2$ by the
Dirichlet series
\[
  \mathcal{E}(u, s)
  \;=\; \sum_{x \in \mathbb{Z}^n \setminus \{0\}} \bigl(x^\top u\,x\bigr)^{-s}.
\]
Factoring $u = A^\top A$ via the symmetric positive definite matrix square root $A = u^{1/2}$
identifies the quadratic form $x^\top u\,x$ with the Euclidean squared norm $\|A x\|^2$ on the
full lattice $\Lambda_u = A \mathbb{Z}^n \subset \mathbb{R}^n$, which has covolume
$\det(u)^{1/2}$ and dual lattice $\Lambda_u^\vee = \Lambda_{u^{-1}}$. Applying multivariate
Poisson summation to the Gaussian $t$-theta series
\[
  \vartheta_u(t) \;=\; \sum_{x \in \mathbb{Z}^n} \exp\bigl(-\pi t\,x^\top u\,x\bigr)
  \qquad (t > 0)
\]
gives the theta inversion law $\vartheta_u(1 / t) = \det(u)^{-1/2}\,t^{n/2}\,\vartheta_{u^{-1}}(t)$
for every dimension $n \ge 1$ (even or odd). Packaging $(\vartheta_u, \vartheta_{u^{-1}})$ as a
`WeakFEPair` yields the completed Epstein zeta function $\Lambda_u(s)$, its functional equation
$\Lambda_u(n/2 - s) = \det(u)^{-1/2}\,\Lambda_{u^{-1}}(s)$, its Mellin identity
$\Lambda_u(s) = \pi^{-s} \Gamma(s)\,\mathcal{E}(u, s)$ on $\mathrm{Re}(s) > n/2$, and the
meromorphic continuation `Matrix.epsteinZetaCont` to all of $\mathbb{C}$ with a single simple pole
at $s = n/2$.

## Main declarations

* `Matrix.epsteinZeta`, `Matrix.epsteinZeta_def`, `Matrix.epsteinZeta_apply`: the Epstein zeta
  Dirichlet series over $\mathbb{Z}^n \setminus \{0\}$.
* `Matrix.epsteinTheta`, `Matrix.epsteinTheta_def`, `Matrix.epsteinTheta_apply`: the real lattice
  theta series $\vartheta_u(t)$ for $t > 0$.
* `ZLattice.epsteinLattice`, `ZLattice.discreteTopology_epsteinLattice`,
  `ZLattice.isZLattice_epsteinLattice`, `ZLattice.covolume_epsteinLattice`,
  `ZLattice.dual_epsteinLattice`: the Euclidean lattice $\Lambda_u = u^{1/2}\mathbb{Z}^n$, its
  discreteness, full-lattice property, covolume $\sqrt{\det u}$, and dual $\Lambda_{u^{-1}}$.
* `Matrix.summable_norm_epsteinZeta`, `Matrix.summable_epsteinZeta`: absolute convergence of
  $\mathcal{E}(u, s)$ on $\mathrm{Re}(s) > n/2$.
* `Matrix.summable_epsteinTheta`, `Matrix.epsteinTheta_inv`: convergence and theta inversion for
  $\vartheta_u(t)$ in every dimension $n$.
* `Matrix.epsteinWeakFEPair`, `Matrix.epsteinCompleted`, `Matrix.epsteinCompleted_def`:
  the `WeakFEPair` packaging and completed Epstein zeta function $\Lambda_u(s)$, together with
  holomorphy away from $\{0, n/2\}$, Mellin evaluation, functional equation, and residues.
* `Matrix.epsteinZetaCont`, `Matrix.epsteinZetaCont_def`, `Matrix.epsteinZetaCont_eq_epsteinZeta`:
  the meromorphic continuation of $\mathcal{E}(u, s)$, holomorphic on
  $\mathbb{C} \setminus \{n/2\}$, equal to $-1$ at $s = 0$, vanishing at negative integers, with
  simple pole at $s = n/2$ and the Taylor functional equation.
* `Matrix.upperHalfPlaneGram`, `Matrix.upperHalfPlaneGram_posDef`,
  `Matrix.det_upperHalfPlaneGram`, `Matrix.upperHalfPlaneGram_quadratic`: canonical $2 \times 2$
  positive definite Gram matrix attached to $\tau \in \mathbb{H}$.
* `Matrix.not_summable_epsteinZeta_half_dim_fin_two`,
  `Matrix.not_summable_epsteinTheta_zero_matrix`: sharpness witnesses.

## References

* Michael Montoro, *The Hlawka Zeta Function as a Respectable Object*, arXiv:1810.00382 (2018)
  (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Module Set Submodule
open scoped FourierTransform MatrixOrder Real RealInnerProductSpace Topology

/-! ### 1. Definitions of Epstein Zeta, Epstein Theta, and Associated Euclidean Lattice -/

namespace Matrix

/-- The **Epstein zeta function** of a matrix `u : Matrix (Fin n) (Fin n) ℝ`, defined by the
Dirichlet series $\sum_{x \in \mathbb{Z}^n \setminus \{0\}} (x^\top u x)^{-s}$. -/
@[expose] def epsteinZeta {n : ℕ} (u : Matrix (Fin n) (Fin n) ℝ) (s : ℂ) : ℂ :=
  ∑' x : Fin n → ℤ,
    if x = 0 then 0
    else ((dotProduct (fun i ↦ (x i : ℝ)) (u *ᵥ fun i ↦ (x i : ℝ)) : ℝ) : ℂ) ^ (-s)

/-- Definitional equation for `Matrix.epsteinZeta`. -/
theorem epsteinZeta_def {n : ℕ} (u : Matrix (Fin n) (Fin n) ℝ) (s : ℂ) :
    epsteinZeta u s =
      ∑' x : Fin n → ℤ,
        if x = 0 then 0
        else ((dotProduct (fun i ↦ (x i : ℝ)) (u *ᵥ fun i ↦ (x i : ℝ)) : ℝ) : ℂ) ^ (-s) :=
  rfl

/-- Pointwise evaluation of `Matrix.epsteinZeta` over nonzero lattice vectors. -/
theorem epsteinZeta_apply {n : ℕ} (u : Matrix (Fin n) (Fin n) ℝ) (s : ℂ) :
    epsteinZeta u s =
      ∑' x : {x : Fin n → ℤ // x ≠ 0},
        ((dotProduct (fun i ↦ ((x : Fin n → ℤ) i : ℝ))
          (u *ᵥ fun i ↦ ((x : Fin n → ℤ) i : ℝ)) : ℝ) : ℂ) ^ (-s) := by
  rw [epsteinZeta_def]
  refine (tsum_subtype_eq_of_support_subset (s := {x : Fin n → ℤ | x ≠ 0}) fun x hx ↦ ?_).symm.trans
    (tsum_congr fun x ↦ by
      have hne : (x : Fin n → ℤ) ≠ 0 := x.property
      simp [hne])
  intro hx0
  simp [hx0] at hx

/-- The **Epstein theta series** of `u : Matrix (Fin n) (Fin n) ℝ` at `t : ℝ`, defined by
$\vartheta_u(t) = \sum_{x \in \mathbb{Z}^n} \exp(-\pi t\, x^\top u x)$. -/
@[expose] def epsteinTheta {n : ℕ} (u : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : ℝ :=
  ∑' x : Fin n → ℤ,
    Real.exp (-Real.pi * t * dotProduct (fun i ↦ (x i : ℝ)) (u *ᵥ fun i ↦ (x i : ℝ)))

/-- Definitional equation for `Matrix.epsteinTheta`. -/
theorem epsteinTheta_def {n : ℕ} (u : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    epsteinTheta u t =
      ∑' x : Fin n → ℤ,
        Real.exp (-Real.pi * t * dotProduct (fun i ↦ (x i : ℝ)) (u *ᵥ fun i ↦ (x i : ℝ))) :=
  rfl

/-- Pointwise evaluation of `Matrix.epsteinTheta`. -/
theorem epsteinTheta_apply {n : ℕ} (u : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    epsteinTheta u t =
      ∑' x : Fin n → ℤ,
        Real.exp (-Real.pi * t * dotProduct (fun i ↦ (x i : ℝ)) (u *ᵥ fun i ↦ (x i : ℝ))) :=
  rfl

end Matrix

namespace ZLattice

/-- The **Euclidean lattice** $\Lambda_u = u^{1/2} \mathbb{Z}^n \subset \mathbb{R}^n$ attached to
a real matrix `u : Matrix (Fin n) (Fin n) ℝ` via its continuous-functional-calculus square root
`CFC.sqrt u`. -/
@[expose] def epsteinLattice {n : ℕ} (u : Matrix (Fin n) (Fin n) ℝ) :
    Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℤ (Set.range fun i : Fin n ↦ WithLp.toLp 2 ((CFC.sqrt u).col i))

/-- Definitional equation for `ZLattice.epsteinLattice`. -/
theorem epsteinLattice_def {n : ℕ} (u : Matrix (Fin n) (Fin n) ℝ) :
    epsteinLattice u =
      Submodule.span ℤ (Set.range fun i : Fin n ↦ WithLp.toLp 2 ((CFC.sqrt u).col i)) :=
  rfl

end ZLattice

/-! ### 2. Structural Properties of `ZLattice.epsteinLattice` and Summability -/

section LatticeStructure

open Matrix

variable {n : ℕ} {u : Matrix (Fin n) (Fin n) ℝ}

private lemma cfcSqrt_posSemidef : (CFC.sqrt u).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg u)

private lemma cfcSqrt_mul_self (hu : u.PosDef) : CFC.sqrt u * CFC.sqrt u = u :=
  CFC.sqrt_mul_sqrt_self u hu.posSemidef.nonneg

private lemma cfcSqrt_isSymm : (CFC.sqrt u)ᵀ = CFC.sqrt u := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact cfcSqrt_posSemidef.isHermitian.eq

private lemma cfcSqrt_det_eq_sqrt (hu : u.PosDef) : (CFC.sqrt u).det = Real.sqrt u.det := by
  simpa [RCLike.sqrt_of_nonneg hu.det_pos.le] using hu.posSemidef.det_sqrt

private lemma cfcSqrt_det_pos (hu : u.PosDef) : 0 < (CFC.sqrt u).det := by
  rw [cfcSqrt_det_eq_sqrt hu]
  exact Real.sqrt_pos.mpr hu.det_pos

private lemma cfcSqrt_det_ne_zero (hu : u.PosDef) : (CFC.sqrt u).det ≠ 0 :=
  (cfcSqrt_det_pos hu).ne'

private noncomputable def cfcSqrtCLE (hu : u.PosDef) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (CFC.sqrt u).toEuclideanCLE (cfcSqrt_det_ne_zero hu)

private lemma cfcSqrtCLE_apply (hu : u.PosDef) (x : EuclideanSpace ℝ (Fin n)) :
    cfcSqrtCLE hu x = (CFC.sqrt u).toEuclideanLin x :=
  Matrix.toEuclideanCLE_apply (CFC.sqrt u) (cfcSqrt_det_ne_zero hu) x

private lemma cfcSqrtCLE_basisFun (hu : u.PosDef) (i : Fin n) :
    cfcSqrtCLE hu (EuclideanSpace.basisFun (Fin n) ℝ i) =
      WithLp.toLp 2 ((CFC.sqrt u).col i) := by
  rw [cfcSqrtCLE_apply, EuclideanSpace.basisFun_apply]
  ext j
  simp [Matrix.toLpLin_apply]

private lemma epsteinLattice_eq_comap (hu : u.PosDef) :
    ZLattice.epsteinLattice u =
      ZLattice.comap ℝ (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ)))
        (cfcSqrtCLE hu).symm.toLinearMap := by
  have hmap :
      Submodule.map ((cfcSqrtCLE hu).toLinearMap.restrictScalars ℤ)
          (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ))) =
        ZLattice.epsteinLattice u := by
    rw [ZLattice.epsteinLattice_def, Submodule.map_span, ← Set.range_comp]
    rw [show ((cfcSqrtCLE hu).toLinearMap.restrictScalars ℤ ∘
        ⇑(EuclideanSpace.basisFun (Fin n) ℝ)) =
        fun i : Fin n ↦ WithLp.toLp 2 ((CFC.sqrt u).col i) from
      funext fun i ↦ cfcSqrtCLE_basisFun hu i]
  rw [← hmap]
  ext y
  rw [ZLattice.mem_comap]
  change y ∈ Submodule.map ((cfcSqrtCLE hu).toLinearMap.restrictScalars ℤ)
      (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ))) ↔
    (cfcSqrtCLE hu).symm y ∈ Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ))
  rw [Submodule.mem_map]
  refine ⟨fun ⟨z, hz, hy⟩ ↦ ?_,
    fun hy ↦ ⟨(cfcSqrtCLE hu).symm y, hy, (cfcSqrtCLE hu).apply_symm_apply y⟩⟩
  rw [← hy]
  simpa using hz

private lemma norm_sq_cfcSqrtCLE (hu : u.PosDef) (v : Fin n → ℝ) :
    ‖cfcSqrtCLE hu (WithLp.toLp 2 v)‖ ^ 2 = dotProduct v (u *ᵥ v) := by
  have h1 :
      ‖cfcSqrtCLE hu (WithLp.toLp 2 v)‖ ^ 2 =
        inner ℝ ((CFC.sqrt u).toEuclideanLin (WithLp.toLp 2 v))
          ((CFC.sqrt u).toEuclideanLin (WithLp.toLp 2 v)) := by
    rw [cfcSqrtCLE_apply, real_inner_self_eq_norm_sq]
  have h2 :
      inner ℝ ((CFC.sqrt u).toEuclideanLin (WithLp.toLp 2 v))
          ((CFC.sqrt u).toEuclideanLin (WithLp.toLp 2 v)) =
        inner ℝ (WithLp.toLp 2 v) (u.toEuclideanLin (WithLp.toLp 2 v)) := by
    have hinner := Matrix.inner_toEuclideanLin_toEuclideanLin (CFC.sqrt u)
      (1 : Matrix (Fin n) (Fin n) ℝ) (WithLp.toLp 2 v)
    simp only [Matrix.toLpLin_apply, Matrix.one_mulVec, Matrix.mul_one] at hinner ⊢
    rw [hinner, Matrix.conjTranspose_eq_transpose_of_trivial, cfcSqrt_isSymm, cfcSqrt_mul_self hu]
  rw [h1, h2, PiLp.inner_apply]
  simp only [Matrix.toLpLin_apply, RCLike.inner_apply, conj_trivial]
  simp_rw [dotProduct, mul_comm]

private lemma mem_stdIntLattice_iff (w : EuclideanSpace ℝ (Fin n)) :
    w ∈ Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ)) ↔
      ∃ x : Fin n → ℤ, w = WithLp.toLp 2 (fun i ↦ (x i : ℝ)) := by
  rw [← (EuclideanSpace.basisFun (Fin n) ℝ).coe_toBasis,
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.mem_span_iff_repr_mem ℤ]
  simp only [EuclideanSpace.basisFun_toBasis, PiLp.basisFun_repr, Set.mem_range]
  refine ⟨fun h ↦ ?_, ?_⟩
  · choose x hx using h
    refine ⟨x, ?_⟩
    ext i
    exact (hx i).symm
  · rintro ⟨x, rfl⟩ i
    exact ⟨x i, rfl⟩

private lemma symm_mem_stdIntLattice_of_mem_epsteinLattice (hu : u.PosDef)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ ZLattice.epsteinLattice u) :
    (cfcSqrtCLE hu).symm y ∈ Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ)) := by
  rw [epsteinLattice_eq_comap hu, ZLattice.mem_comap] at hy
  exact hy

private noncomputable def epsteinLatticeEquiv (hu : u.PosDef) :
    (Fin n → ℤ) ≃ ZLattice.epsteinLattice u where
  toFun x := ⟨cfcSqrtCLE hu (WithLp.toLp 2 (fun i ↦ (x i : ℝ))), by
    rw [epsteinLattice_eq_comap hu, ZLattice.mem_comap]
    simp [(mem_stdIntLattice_iff _).mpr ⟨x, rfl⟩]⟩
  invFun y := Classical.choose <|
    (mem_stdIntLattice_iff ((cfcSqrtCLE hu).symm y)).mp
      (symm_mem_stdIntLattice_of_mem_epsteinLattice hu y.property)
  left_inv x := by
    have hmem : (cfcSqrtCLE hu).symm (cfcSqrtCLE hu (WithLp.toLp 2 (fun i ↦ (x i : ℝ)))) ∈
        Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ)) := by
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact (mem_stdIntLattice_iff _).mpr ⟨x, rfl⟩
    have hspec := Classical.choose_spec <|
      (mem_stdIntLattice_iff ((cfcSqrtCLE hu).symm
        (cfcSqrtCLE hu (WithLp.toLp 2 (fun i ↦ (x i : ℝ)))))).mp hmem
    have hspec' : WithLp.toLp 2 (fun i ↦ (x i : ℝ)) =
        WithLp.toLp 2 (fun i ↦ (Classical.choose ((mem_stdIntLattice_iff _).mp hmem) i : ℝ)) := by
      simpa [ContinuousLinearEquiv.symm_apply_apply] using hspec
    ext i
    exact Int.cast_injective (α := ℝ)
      (congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) hspec').symm
  right_inv y := by
    have hspec := Classical.choose_spec <|
      (mem_stdIntLattice_iff ((cfcSqrtCLE hu).symm y)).mp
        (symm_mem_stdIntLattice_of_mem_epsteinLattice hu y.property)
    apply Subtype.ext
    change cfcSqrtCLE hu (WithLp.toLp 2 (fun i ↦ _)) = (y : EuclideanSpace ℝ (Fin n))
    rw [← hspec, ContinuousLinearEquiv.apply_symm_apply]

private lemma coe_epsteinLatticeEquiv (hu : u.PosDef) (x : Fin n → ℤ) :
    (epsteinLatticeEquiv hu x : EuclideanSpace ℝ (Fin n)) =
      cfcSqrtCLE hu (WithLp.toLp 2 (fun i ↦ (x i : ℝ))) :=
  rfl

private lemma epsteinLatticeEquiv_zero (hu : u.PosDef) : epsteinLatticeEquiv hu 0 = 0 := by
  apply Subtype.ext
  rw [coe_epsteinLatticeEquiv]
  simp only [Pi.zero_apply, Int.cast_zero, ZeroMemClass.coe_zero]
  change cfcSqrtCLE hu 0 = 0
  exact map_zero _

private lemma epsteinLatticeEquiv_eq_zero_iff (hu : u.PosDef) (x : Fin n → ℤ) :
    epsteinLatticeEquiv hu x = 0 ↔ x = 0 := by
  rw [← epsteinLatticeEquiv_zero hu]
  exact (epsteinLatticeEquiv hu).injective.eq_iff

private noncomputable def epsteinLatticeSubtypeEquiv (hu : u.PosDef) :
    {x : Fin n → ℤ // x ≠ 0} ≃ {v : ZLattice.epsteinLattice u // v ≠ 0} :=
  (epsteinLatticeEquiv hu).subtypeEquiv fun x ↦ by
    rw [not_iff_not, epsteinLatticeEquiv_eq_zero_iff hu x]

private lemma norm_sq_epsteinLatticeEquiv (hu : u.PosDef) (x : Fin n → ℤ) :
    ‖(epsteinLatticeEquiv hu x : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
      dotProduct (fun i ↦ (x i : ℝ)) (u *ᵥ fun i ↦ (x i : ℝ)) := by
  rw [coe_epsteinLatticeEquiv, norm_sq_cfcSqrtCLE hu]

end LatticeStructure

namespace ZLattice

variable {n : ℕ} {u : Matrix (Fin n) (Fin n) ℝ}

/-- The lattice `ZLattice.epsteinLattice u` is discrete whenever `u` is positive definite. -/
theorem discreteTopology_epsteinLattice (hu : u.PosDef) :
    DiscreteTopology (epsteinLattice u) := by
  rw [epsteinLattice_eq_comap hu]
  exact comap_discreteTopology ℝ _
    ((cfcSqrtCLE hu).symm.continuous) ((cfcSqrtCLE hu).symm.injective)

/-- The lattice `ZLattice.epsteinLattice u` spans `EuclideanSpace ℝ (Fin n)` over `ℝ` whenever
`u` is positive definite. -/
theorem span_top_epsteinLattice (hu : u.PosDef) :
    Submodule.span ℝ (epsteinLattice u : Set (EuclideanSpace ℝ (Fin n))) = ⊤ := by
  refine eq_top_iff.mpr fun y _ ↦ ?_
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map (cfcSqrtCLE hu).toLinearEquiv
  have hmem : y ∈ Submodule.span ℝ (Set.range b) := by
    rw [b.span_eq]
    trivial
  refine Submodule.span_mono ?_ hmem
  rintro _ ⟨i, rfl⟩
  rw [epsteinLattice_def]
  refine Submodule.subset_span ⟨i, ?_⟩
  change WithLp.toLp 2 ((CFC.sqrt u).col i) = cfcSqrtCLE hu (EuclideanSpace.basisFun (Fin n) ℝ i)
  exact (cfcSqrtCLE_basisFun hu i).symm

/-- The lattice `ZLattice.epsteinLattice u` is a full $\mathbb{Z}$-lattice in
`EuclideanSpace ℝ (Fin n)` whenever `u` is positive definite. -/
theorem isZLattice_epsteinLattice (hu : u.PosDef) [DiscreteTopology (epsteinLattice u)] :
    IsZLattice ℝ (epsteinLattice u) :=
  ⟨span_top_epsteinLattice hu⟩

/-- The covolume of `ZLattice.epsteinLattice u` equals $\sqrt{\det u}$. -/
@[simp, grind =]
theorem covolume_epsteinLattice (hu : u.PosDef) :
    covolume (epsteinLattice u) = Real.sqrt u.det := by
  let _ := discreteTopology_epsteinLattice hu
  let _ := isZLattice_epsteinLattice hu
  have hcom := covolume_comap_continuousLinearEquiv
    (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ))) (cfcSqrtCLE hu).symm
  have hstd : covolume (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ))) = 1 :=
    (isUnimodular_span_orthonormalBasis (EuclideanSpace.basisFun (Fin n) ℝ)).covolume_eq_one
  rw [← epsteinLattice_eq_comap hu, hstd, mul_one] at hcom
  have hdet : ((cfcSqrtCLE hu).symm.toLinearMap).det = ((CFC.sqrt u).det)⁻¹ := by
    have hmul : ((cfcSqrtCLE hu).symm.toLinearMap).det * ((cfcSqrtCLE hu).toLinearMap).det = 1 := by
      rw [← LinearMap.det_comp]
      have hid : (cfcSqrtCLE hu).symm.toLinearMap.comp (cfcSqrtCLE hu).toLinearMap =
          LinearMap.id := by
        ext x
        simp
      rw [hid, LinearMap.det_id]
    rw [eq_inv_of_mul_eq_one_left hmul]
    simp [cfcSqrtCLE]
  rw [hdet, abs_inv, inv_inv, cfcSqrt_det_eq_sqrt hu, abs_of_nonneg (Real.sqrt_nonneg _)] at hcom
  exact hcom

/-- The dual lattice of `ZLattice.epsteinLattice u` equals `ZLattice.epsteinLattice u⁻¹`. -/
@[simp, grind =]
theorem dual_epsteinLattice (hu : u.PosDef) :
    dual (epsteinLattice u) = epsteinLattice u⁻¹ := by
  have hinv : (CFC.sqrt u)⁻¹ = CFC.sqrt u⁻¹ := by
    rw [hu.posSemidef.inv_sqrt, Matrix.nonsing_inv_eq_ringInverse]
  have hcle : (cfcSqrtCLE hu.inv).symm = cfcSqrtCLE hu := by
    ext x i
    change ((cfcSqrtCLE hu.inv).symm x) i = (cfcSqrtCLE hu x) i
    rw [cfcSqrtCLE, Matrix.toEuclideanCLE_symm_apply, cfcSqrtCLE_apply]
    have hinv' : (CFC.sqrt u⁻¹)⁻¹ = CFC.sqrt u := by
      rw [← hinv]
      let _ : Invertible (CFC.sqrt u).det := (cfcSqrt_det_pos hu).ne'.isUnit.invertible
      let _ : Invertible (CFC.sqrt u) := Matrix.invertibleOfDetInvertible (CFC.sqrt u)
      exact Matrix.inv_inv_of_invertible (CFC.sqrt u)
    rw [hinv']
  have hadj : ContinuousLinearMap.adjoint ((cfcSqrtCLE hu : EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n))) = cfcSqrtCLE hu := by
    rw [cfcSqrtCLE, Matrix.coe_toEuclideanCLE, Matrix.adjoint_toEuclideanCLM,
      Matrix.conjTranspose_eq_transpose_of_trivial, cfcSqrt_isSymm]
  rw [epsteinLattice_eq_comap hu, dual_comap_continuousLinearEquiv,
    ContinuousLinearEquiv.symm_symm, dual_span_orthonormalBasis, hadj,
    epsteinLattice_eq_comap hu.inv, hcle]
  rfl

end ZLattice

/-! ### 3. Absolute Convergence and Theta Inversion -/

namespace Matrix

variable {n : ℕ} {u : Matrix (Fin n) (Fin n) ℝ}

/-- Absolute summability of the Epstein zeta series on the half-plane $\mathrm{Re}(s) > n / 2$. -/
theorem summable_norm_epsteinZeta (hu : u.PosDef) {s : ℂ} (hs : (n : ℝ) / 2 < s.re) :
    Summable fun x : Fin n → ℤ ↦
      ‖if x = 0 then (0 : ℂ)
        else ((dotProduct (fun i ↦ (x i : ℝ)) (u *ᵥ fun i ↦ (x i : ℝ)) : ℝ) : ℂ) ^ (-s)‖ := by
  let _ := ZLattice.discreteTopology_epsteinLattice hu
  let _ := ZLattice.isZLattice_epsteinLattice hu
  have hrank : (Module.finrank ℤ (ZLattice.epsteinLattice u) : ℝ) = n := by
    rw [ZLattice.rank ℝ (ZLattice.epsteinLattice u), finrank_euclideanSpace_fin]
  have hnorm_sum : Summable fun v : ZLattice.epsteinLattice u ↦
      ‖(v : EuclideanSpace ℝ (Fin n))‖ ^ (-2 * s.re) := by
    refine (ZLattice.summable_norm_rpow (ZLattice.epsteinLattice u) (-2 * s.re) ?_).congr
      fun v ↦ rfl
    rw [hrank]
    linarith
  have hsub : Summable fun x : {x : Fin n → ℤ // x ≠ 0} ↦
      ‖((dotProduct (fun i ↦ ((x : Fin n → ℤ) i : ℝ))
        (u *ᵥ fun i ↦ ((x : Fin n → ℤ) i : ℝ)) : ℝ) : ℂ) ^ (-s)‖ := by
    refine (hnorm_sum.subtype (· ≠ 0) |>.comp_injective
      (epsteinLatticeSubtypeEquiv hu).injective).congr fun x ↦ ?_
    have hq_pos : 0 < dotProduct (fun i ↦ ((x : Fin n → ℤ) i : ℝ))
        (u *ᵥ fun i ↦ ((x : Fin n → ℤ) i : ℝ)) := by
      refine hu.dotProduct_mulVec_pos ?_
      intro h0
      exact x.property (funext fun i ↦ Int.cast_eq_zero.mp (congrFun h0 i))
    change ‖((epsteinLatticeSubtypeEquiv hu x : ZLattice.epsteinLattice u) :
        EuclideanSpace ℝ (Fin n))‖ ^ (-2 * s.re) = _
    have hcoe_eq :
        ((epsteinLatticeSubtypeEquiv hu x : ZLattice.epsteinLattice u) :
          EuclideanSpace ℝ (Fin n)) =
        (epsteinLatticeEquiv hu x.val : EuclideanSpace ℝ (Fin n)) := rfl
    rw [hcoe_eq, norm_cpow_eq_rpow_re_of_pos hq_pos, neg_re, ← norm_sq_epsteinLatticeEquiv hu x.val,
      ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    ring
  have hind : Summable ({x : Fin n → ℤ | x ≠ 0}.indicator fun x : Fin n → ℤ ↦
      ‖((dotProduct (fun i ↦ (x i : ℝ))
        (u *ᵥ fun i ↦ (x i : ℝ)) : ℝ) : ℂ) ^ (-s)‖) :=
    (summable_subtype_iff_indicator (s := {x : Fin n → ℤ | x ≠ 0})).mp hsub
  refine hind.congr fun x ↦ ?_
  by_cases hx : x = 0 <;> simp [hx]

/-- Summability of the Epstein zeta series on the half-plane $\mathrm{Re}(s) > n / 2$. -/
theorem summable_epsteinZeta (hu : u.PosDef) {s : ℂ} (hs : (n : ℝ) / 2 < s.re) :
    Summable fun x : Fin n → ℤ ↦
      if x = 0 then (0 : ℂ)
      else ((dotProduct (fun i ↦ (x i : ℝ)) (u *ᵥ fun i ↦ (x i : ℝ)) : ℝ) : ℂ) ^ (-s) :=
  (summable_norm_epsteinZeta hu hs).of_norm

/-- Summability of the Epstein theta series $\vartheta_u(t)$ for every $t > 0$. -/
theorem summable_epsteinTheta (hu : u.PosDef) {t : ℝ} (ht : 0 < t) :
    Summable fun x : Fin n → ℤ ↦
      Real.exp (-Real.pi * t * dotProduct (fun i ↦ (x i : ℝ)) (u *ᵥ fun i ↦ (x i : ℝ))) := by
  let _ := ZLattice.discreteTopology_epsteinLattice hu
  have hlat := ZLattice.summable_exp_neg_mul_norm_add_sq (ZLattice.epsteinLattice u)
    (c := Real.pi * t) (mul_pos Real.pi_pos ht) 0
  refine (hlat.comp_injective (epsteinLatticeEquiv hu).injective).congr fun x ↦ ?_
  simp only [Function.comp_def, zero_add, norm_sq_epsteinLatticeEquiv hu]
  congr 1
  ring_nf

private lemma epsteinTheta_eq_tsum_lattice (hu : u.PosDef) {t : ℝ} :
    epsteinTheta u t =
      ∑' v : ZLattice.epsteinLattice u,
        Real.exp (-Real.pi * t * ‖(v : EuclideanSpace ℝ (Fin n))‖ ^ 2) := by
  rw [epsteinTheta_def, ← (epsteinLatticeEquiv hu).tsum_eq]
  refine tsum_congr fun x ↦ ?_
  rw [norm_sq_epsteinLatticeEquiv hu]

private lemma ofReal_epsteinTheta_eq_thetaSeries (hu : u.PosDef) {t : ℝ} (ht : 0 < t) :
    (epsteinTheta u t : ℂ) =
      ZLattice.thetaSeries (ZLattice.epsteinLattice u)
        (UpperHalfPlane.ofComplex (Complex.I * t)) := by
  rw [epsteinTheta_eq_tsum_lattice hu, ZLattice.thetaSeries_apply, Complex.ofReal_tsum]
  refine tsum_congr fun v ↦ ?_
  have him : 0 < (Complex.I * (t : ℂ)).im := by simpa using ht
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos him, Complex.ofReal_exp]
  congr 1
  push_cast
  ring_nf
  simp [Complex.I_sq]

/-- **Epstein theta inversion** in arbitrary dimension $n \in \mathbb{N}$: for any positive
definite symmetric matrix $u \in M_n(\mathbb{R})$ and $t > 0$,
$\vartheta_u(1 / t) = (\det u)^{-1/2}\,t^{n / 2}\,\vartheta_{u^{-1}}(t)$. -/
theorem epsteinTheta_inv (hu : u.PosDef) {t : ℝ} (ht : 0 < t) :
    epsteinTheta u (1 / t) =
      (Real.sqrt u.det)⁻¹ * (t ^ ((n : ℝ) / 2)) * epsteinTheta u⁻¹ t := by
  let _ := ZLattice.discreteTopology_epsteinLattice hu
  let _ := ZLattice.isZLattice_epsteinLattice hu
  have hb : 0 < ((Real.pi * (1 / t) : ℝ) : ℂ).re := by
    simpa using mul_pos Real.pi_pos (one_div_pos.mpr ht)
  let g : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ := SchwartzMap.gaussian hb
  have hg_apply (w : EuclideanSpace ℝ (Fin n)) :
      (g : EuclideanSpace ℝ (Fin n) → ℂ) w =
        (Real.exp (-Real.pi * (1 / t) * ‖w‖ ^ 2) : ℂ) := by
    rw [SchwartzMap.gaussian_apply, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hF (m : EuclideanSpace ℝ (Fin n)) :
      𝓕 (g : EuclideanSpace ℝ (Fin n) → ℂ) m =
        ((t ^ ((n : ℝ) / 2) : ℝ) : ℂ) * (Real.exp (-Real.pi * t * ‖m‖ ^ 2) : ℂ) := by
    have hcoe : (g : EuclideanSpace ℝ (Fin n) → ℂ) =
        fun w ↦ Complex.exp (-((Real.pi * (1 / t) : ℝ) : ℂ) * ‖w‖ ^ 2) := by
      ext w
      exact SchwartzMap.gaussian_apply hb w
    rw [hcoe, fourier_gaussian_innerProductSpace hb m, finrank_euclideanSpace_fin]
    have hpi_div : (Real.pi : ℂ) / ((Real.pi * (1 / t) : ℝ) : ℂ) = (t : ℂ) := by
      push_cast
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpi, ht.ne']
    have hpow : (t : ℂ) ^ ((n : ℂ) / 2) = ((t ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow ht.le]
      push_cast
      rfl
    have hexp :
        Complex.exp (-(Real.pi : ℂ) ^ 2 * ‖m‖ ^ 2 / ((Real.pi * (1 / t) : ℝ) : ℂ)) =
          (Real.exp (-Real.pi * t * ‖m‖ ^ 2) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpi, ht.ne']
    rw [hpi_div, hpow, hexp]
  have hps := SchwartzMap.tsum_eq_tsum_dual_fourier g (ZLattice.epsteinLattice u) 0
  simp only [zero_add, inner_zero_left] at hps
  rw [ZLattice.covolume_epsteinLattice hu, ZLattice.dual_epsteinLattice hu] at hps
  have hlhs :
      ∑' ℓ : ZLattice.epsteinLattice u, (g : EuclideanSpace ℝ (Fin n) → ℂ) ℓ =
        (epsteinTheta u (1 / t) : ℂ) := by
    rw [epsteinTheta_eq_tsum_lattice hu, Complex.ofReal_tsum]
    exact tsum_congr fun ℓ ↦ hg_apply (ℓ : EuclideanSpace ℝ (Fin n))
  have hrhs :
      ∑' m : ZLattice.epsteinLattice u⁻¹,
          𝓕 (g : EuclideanSpace ℝ (Fin n) → ℂ) m * Complex.exp (2 * Real.pi * Complex.I * (0 : ℝ)) =
        ((t ^ ((n : ℝ) / 2) : ℝ) : ℂ) * (epsteinTheta u⁻¹ t : ℂ) := by
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    rw [epsteinTheta_eq_tsum_lattice hu.inv, Complex.ofReal_tsum, ← tsum_mul_left]
    exact tsum_congr fun m ↦ hF (m : EuclideanSpace ℝ (Fin n))
  rw [hlhs, hrhs] at hps
  exact Complex.ofReal_injective (by simpa [mul_assoc] using hps)

end Matrix

/-! ### 4. Weak FE-Pair, Completed Epstein Zeta, and Meromorphic Continuation -/

namespace Matrix

section FunctionalEquation

variable {n : ℕ} [NeZero n] {u : Matrix (Fin n) (Fin n) ℝ}

omit [NeZero n] in
lemma continuousOn_epsteinTheta (hu : u.PosDef) :
    ContinuousOn (fun t : ℝ ↦ (epsteinTheta u t : ℂ)) (Set.Ioi 0) := by
  let _ := ZLattice.discreteTopology_epsteinLattice hu
  have hdiff : ContinuousOn
      (fun t : ℝ ↦ ZLattice.thetaSeries (ZLattice.epsteinLattice u)
        (UpperHalfPlane.ofComplex (Complex.I * t))) (Set.Ioi 0) := by
    refine (ZLattice.differentiableOn_thetaSeries (ZLattice.epsteinLattice u)).continuousOn.comp
      (Continuous.continuousOn (continuous_const.mul Complex.continuous_ofReal)) ?_
    intro t ht
    simpa using ht
  exact hdiff.congr fun t ht ↦ ofReal_epsteinTheta_eq_thetaSeries hu ht

lemma epsteinTheta_sub_one_isBigO_atTop (hu : u.PosDef) (r : ℝ) :
    (fun t : ℝ ↦ (epsteinTheta u t : ℂ) - 1) =O[atTop] (· ^ r) := by
  have hnorm_pos :
      0 < ‖((cfcSqrtCLE hu).symm :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ := by
    rw [norm_pos_iff]
    intro h0
    have h1 : (cfcSqrtCLE hu).symm (cfcSqrtCLE hu (EuclideanSpace.single ⟨0, NeZero.pos n⟩ 1)) =
        0 := by
      change (((cfcSqrtCLE hu).symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
        (cfcSqrtCLE hu (EuclideanSpace.single ⟨0, NeZero.pos n⟩ 1))) = 0
      rw [h0, zero_apply]
    rw [ContinuousLinearEquiv.symm_apply_apply] at h1
    have hne :
        EuclideanSpace.single ⟨0, NeZero.pos n⟩ (1 : ℝ) ≠ (0 : EuclideanSpace ℝ (Fin n)) := by
      intro hz
      have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, NeZero.pos n⟩) hz
      simp at hcoord
    exact hne h1
  set c₁ : ℝ := ‖((cfcSqrtCLE hu).symm :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖⁻¹ ^ 2
  have hc₁ : 0 < c₁ := sq_pos_of_pos (inv_pos.mpr hnorm_pos)
  have hq_lb : ∀ x : Fin n → ℤ, x ≠ 0 →
      c₁ ≤ dotProduct (fun i ↦ (x i : ℝ)) (u *ᵥ fun i ↦ (x i : ℝ)) := by
    intro x hx
    have hne : ∃ i₀ : Fin n, x i₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext h)
    obtain ⟨i₀, hi₀⟩ := hne
    let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ (x i : ℝ))
    have hw_sq : 1 ≤ ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h1 : (1 : ℝ) ≤ ‖w.ofLp i₀‖ ^ 2 := by
        change (1 : ℝ) ≤ ‖(x i₀ : ℝ)‖ ^ 2
        rw [Real.norm_eq_abs, sq_abs]
        have hi1 : (1 : ℤ) ≤ |x i₀| := Int.one_le_abs hi₀
        have hi1' : (1 : ℝ) ≤ |(x i₀ : ℝ)| := by exact_mod_cast hi1
        rw [← sq_abs (x i₀ : ℝ)]
        exact one_le_pow₀ hi1'
      exact h1.trans (Finset.single_le_sum (fun i _ ↦ sq_nonneg (‖w.ofLp i‖)) (Finset.mem_univ i₀))
    have hle : ‖w‖ ≤ ‖((cfcSqrtCLE hu).symm :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ * ‖cfcSqrtCLE hu w‖ := by
      calc ‖w‖ = ‖(cfcSqrtCLE hu).symm (cfcSqrtCLE hu w)‖ := by
            rw [ContinuousLinearEquiv.symm_apply_apply]
        _ ≤ _ := ContinuousLinearMap.le_opNorm
            ((cfcSqrtCLE hu).symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
            (cfcSqrtCLE hu w)
    have hsq_le :
        1 ≤ ‖((cfcSqrtCLE hu).symm :
          EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ^ 2 *
            ‖cfcSqrtCLE hu w‖ ^ 2 := by
      have hsq' : ‖w‖ ^ 2 ≤ (‖((cfcSqrtCLE hu).symm :
          EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ * ‖cfcSqrtCLE hu w‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
      linarith [show (‖((cfcSqrtCLE hu).symm :
          EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ * ‖cfcSqrtCLE hu w‖) ^ 2 =
        ‖((cfcSqrtCLE hu).symm :
          EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ^ 2 *
          ‖cfcSqrtCLE hu w‖ ^ 2 by ring]
    rw [← norm_sq_cfcSqrtCLE hu (fun i ↦ (x i : ℝ))]
    change c₁ ≤ ‖cfcSqrtCLE hu w‖ ^ 2
    rw [show c₁ = ‖((cfcSqrtCLE hu).symm :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖⁻¹ ^ 2 by rfl]
    rw [inv_pow]
    have hinv_le := (inv_mul_le_iff₀ (sq_pos_of_pos hnorm_pos)).mpr hsq_le
    simpa [mul_one] using hinv_le
  have hsum1 := summable_epsteinTheta hu zero_lt_one
  have hbound :
      (fun t : ℝ ↦ epsteinTheta u t - 1) =O[atTop] fun t : ℝ ↦ Real.exp (-(Real.pi * c₁) * t) := by
    refine Asymptotics.IsBigO.of_bound
        (Real.exp (Real.pi * c₁) * (epsteinTheta u 1 - 1)) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hsumt := summable_epsteinTheta hu (lt_of_lt_of_le zero_lt_one ht)
    have hsplit (s : ℝ) (hs : Summable fun x : Fin n → ℤ ↦
        Real.exp (-Real.pi * s * dotProduct (fun i ↦ (x i : ℝ)) (u *ᵥ fun i ↦ (x i : ℝ)))) :
        epsteinTheta u s - 1 =
          ∑' x : Fin n → ℤ, if x = 0 then 0 else
            Real.exp (-Real.pi * s * dotProduct (fun i ↦ (x i : ℝ)) (u *ᵥ fun i ↦ (x i : ℝ))) := by
      rw [epsteinTheta_def]
      have h0 : Real.exp (-Real.pi * s *
          dotProduct (fun i ↦ ((0 : Fin n → ℤ) i : ℝ))
            (u *ᵥ fun i ↦ ((0 : Fin n → ℤ) i : ℝ))) = 1 := by
        simp
      have hupd := hs.tsum_eq_add_tsum_ite (0 : Fin n → ℤ)
      rw [h0] at hupd
      linarith
    have hle_term : ∀ x : Fin n → ℤ,
        (if x = 0 then 0 else
          Real.exp (-Real.pi * t * dotProduct (fun i ↦ (x i : ℝ)) (u *ᵥ fun i ↦ (x i : ℝ)))) ≤
        Real.exp (-Real.pi * c₁ * (t - 1)) *
          (if x = 0 then 0 else
            Real.exp (-Real.pi * 1 * dotProduct (fun i ↦ (x i : ℝ)) (u *ᵥ fun i ↦ (x i : ℝ)))) := by
      intro x
      by_cases hx : x = 0
      · simp [hx]
      · simp only [hx, ↓reduceIte]
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hq := hq_lb x hx
        have ht1 : 0 ≤ Real.pi * (t - 1) := mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ht)
        nlinarith
    have hsub_nonneg : 0 ≤ epsteinTheta u t - 1 := by
      rw [hsplit t hsumt]
      refine tsum_nonneg fun x ↦ ?_
      split_ifs <;> positivity
    have htsum_le :
        epsteinTheta u t - 1 ≤ Real.exp (-Real.pi * c₁ * (t - 1)) * (epsteinTheta u 1 - 1) := by
      rw [hsplit t hsumt, hsplit 1 hsum1, ← tsum_mul_left]
      refine Summable.tsum_le_tsum hle_term ?_ ?_
      · exact (hsumt.indicator {x | x ≠ 0}).congr fun x ↦ by
          by_cases hx : x = 0 <;> simp [hx]
      · exact ((hsum1.indicator {x | x ≠ 0}).congr fun x ↦ by
          by_cases hx : x = 0 <;> simp [hx]).mul_left _
    have hnorm_lhs : ‖epsteinTheta u t - 1‖ = epsteinTheta u t - 1 :=
      Real.norm_of_nonneg hsub_nonneg
    have hnorm_rhs : ‖Real.exp (-(Real.pi * c₁) * t)‖ = Real.exp (-(Real.pi * c₁) * t) :=
      Real.norm_of_nonneg (Real.exp_pos _).le
    rw [hnorm_lhs, hnorm_rhs]
    calc epsteinTheta u t - 1
        ≤ Real.exp (-Real.pi * c₁ * (t - 1)) * (epsteinTheta u 1 - 1) := htsum_le
      _ = Real.exp (Real.pi * c₁) * (epsteinTheta u 1 - 1) * Real.exp (-(Real.pi * c₁) * t) := by
          rw [show -Real.pi * c₁ * (t - 1) = Real.pi * c₁ + -(Real.pi * c₁) * t by ring,
            Real.exp_add]
          ring
  have hcoe : (fun t : ℝ ↦ (epsteinTheta u t : ℂ) - 1) =
      fun t : ℝ ↦ ((epsteinTheta u t - 1 : ℝ) : ℂ) := by
    ext t
    push_cast
    rfl
  rw [hcoe]
  exact Complex.isBigO_ofReal_left.mpr <|
    hbound.trans (isLittleO_exp_neg_mul_rpow_atTop (mul_pos Real.pi_pos hc₁) r).isBigO

/-- The `WeakFEPair` attached to a positive definite symmetric matrix `u : Matrix (Fin n) (Fin n) ℝ`
(with `0 < n`), pairing $\vartheta_u$ and $\vartheta_{u^{-1}}$ with weight $k = n / 2$, root
number $\varepsilon = (\det u)^{-1/2}$, and constant terms $f_0 = g_0 = 1$. -/
def epsteinWeakFEPair (hu : u.PosDef) : WeakFEPair ℂ where
  f t := (epsteinTheta u t : ℂ)
  g t := (epsteinTheta u⁻¹ t : ℂ)
  k := (n : ℝ) / 2
  ε := ((Real.sqrt u.det : ℂ)⁻¹)
  f₀ := 1
  g₀ := 1
  hf_int := (continuousOn_epsteinTheta hu).locallyIntegrableOn measurableSet_Ioi
  hg_int := (continuousOn_epsteinTheta hu.inv).locallyIntegrableOn measurableSet_Ioi
  hk := div_pos (Nat.cast_pos.mpr (NeZero.pos n)) two_pos
  hε := inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hu.det_pos).ne')
  h_feq t ht := by
    simp only [smul_eq_mul]
    have ht' : 0 < t := ht
    have hinv := epsteinTheta_inv hu ht'
    have hpow : (t : ℂ) ^ (((n : ℝ) / 2 : ℝ) : ℂ) = ((t ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow ht'.le]
    have hinvC : ((epsteinTheta u (1 / t) : ℝ) : ℂ) =
        (((Real.sqrt u.det)⁻¹ * (t ^ ((n : ℝ) / 2)) * epsteinTheta u⁻¹ t : ℝ) : ℂ) := by
      exact_mod_cast hinv
    simpa [hpow] using hinvC
  hf_top := epsteinTheta_sub_one_isBigO_atTop hu
  hg_top := epsteinTheta_sub_one_isBigO_atTop hu.inv

@[simp]
theorem epsteinWeakFEPair_f (hu : u.PosDef) (t : ℝ) :
    (epsteinWeakFEPair hu).f t = (epsteinTheta u t : ℂ) := by
  rw [epsteinWeakFEPair]

@[simp]
theorem epsteinWeakFEPair_g (hu : u.PosDef) (t : ℝ) :
    (epsteinWeakFEPair hu).g t = (epsteinTheta u⁻¹ t : ℂ) := by
  rw [epsteinWeakFEPair]

@[simp]
theorem epsteinWeakFEPair_k (hu : u.PosDef) :
    (epsteinWeakFEPair hu).k = (n : ℝ) / 2 := by
  rw [epsteinWeakFEPair]

@[simp]
theorem epsteinWeakFEPair_ε (hu : u.PosDef) :
    (epsteinWeakFEPair hu).ε = ((Real.sqrt u.det : ℂ)⁻¹) := by
  rw [epsteinWeakFEPair]

@[simp]
theorem epsteinWeakFEPair_f₀ (hu : u.PosDef) : (epsteinWeakFEPair hu).f₀ = 1 := by
  rw [epsteinWeakFEPair]

@[simp]
theorem epsteinWeakFEPair_g₀ (hu : u.PosDef) : (epsteinWeakFEPair hu).g₀ = 1 := by
  rw [epsteinWeakFEPair]

private lemma epsteinWeakFEPair_symm_Λ (hu : u.PosDef) (s : ℂ) :
    (epsteinWeakFEPair hu).symm.Λ s = (epsteinWeakFEPair hu.inv).Λ s := by
  have hε : (epsteinWeakFEPair hu).symm.ε = (epsteinWeakFEPair hu.inv).ε := by
    simp only [WeakFEPair.symm_ε, epsteinWeakFEPair_ε, inv_inv]
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Real.sqrt_inv, Complex.ofReal_inv, inv_inv]
  have hf_modif : (epsteinWeakFEPair hu).symm.f_modif = (epsteinWeakFEPair hu.inv).f_modif := by
    ext t
    simp only [WeakFEPair.f_modif, Pi.add_apply, WeakFEPair.symm_f, WeakFEPair.symm_f₀,
      WeakFEPair.symm_g₀, WeakFEPair.symm_k, epsteinWeakFEPair_g, epsteinWeakFEPair_f,
      epsteinWeakFEPair_g₀, epsteinWeakFEPair_f₀, epsteinWeakFEPair_k]
    rw [hε]
  have hΛ₀ : (epsteinWeakFEPair hu).symm.Λ₀ s = (epsteinWeakFEPair hu.inv).Λ₀ s := by
    rw [WeakFEPair.Λ₀, WeakFEPair.Λ₀, hf_modif]
  simp only [WeakFEPair.Λ, hΛ₀, hε, WeakFEPair.symm_f₀, WeakFEPair.symm_g₀, WeakFEPair.symm_k,
    epsteinWeakFEPair_f₀, epsteinWeakFEPair_g₀, epsteinWeakFEPair_k]

/-- The **completed Epstein zeta function** $\Lambda_u(s) = \pi^{-s}\Gamma(s)\,\mathcal{E}(u, s)$
(when $\mathrm{Re}(s) > n/2$), extended meromorphically to $\mathbb{C}$ via `epsteinWeakFEPair`
(returning `0` if `u` is not positive definite). -/
def epsteinCompleted (u : Matrix (Fin n) (Fin n) ℝ) (s : ℂ) : ℂ := by
  classical
  exact if hu : u.PosDef then (epsteinWeakFEPair hu).Λ s else 0

/-- Definitional evaluation of `Matrix.epsteinCompleted` for positive definite `u`. -/
theorem epsteinCompleted_def (hu : u.PosDef) (s : ℂ) :
    epsteinCompleted u s = (epsteinWeakFEPair hu).Λ s := by
  classical
  rw [epsteinCompleted, dite_eq_left]

/-- On the half-plane $\mathrm{Re}(s) > n / 2$, `epsteinCompleted u s` equals the Mellin transform
of $\vartheta_u(t) - 1$. -/
theorem epsteinCompleted_eq_mellin (hu : u.PosDef) {s : ℂ} (hs : (n : ℝ) / 2 < s.re) :
    epsteinCompleted u s = mellin (fun t : ℝ ↦ (epsteinTheta u t : ℂ) - 1) s := by
  rw [epsteinCompleted_def hu]
  have hs' : (epsteinWeakFEPair hu).k < s.re := by simpa using hs
  simpa using ((epsteinWeakFEPair hu).hasMellin hs').2.symm

/-- On $\mathrm{Re}(s) > n / 2$, the completed Epstein zeta function factors as
$\Lambda_u(s) = \pi^{-s} \Gamma(s)\,\mathcal{E}(u, s)$. -/
theorem epsteinCompleted_eq_gamma_mul_epsteinZeta (hu : u.PosDef) {s : ℂ}
    (hs : (n : ℝ) / 2 < s.re) :
    epsteinCompleted u s = (Real.pi : ℂ) ^ (-s) * Complex.Gamma s * epsteinZeta u s := by
  rw [epsteinCompleted_eq_mellin hu hs]
  have hs0 : 0 < s.re := by
    have hn : (0 : ℝ) < (n : ℝ) / 2 := div_pos (Nat.cast_pos.mpr (NeZero.pos n)) two_pos
    exact hn.trans hs
  have hF : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasSum (fun x : {x : Fin n → ℤ // x ≠ 0} ↦
        (1 : ℂ) * Real.exp (-Real.pi *
          dotProduct (fun i ↦ ((x : Fin n → ℤ) i : ℝ))
            (u *ᵥ fun i ↦ ((x : Fin n → ℤ) i : ℝ)) * t))
        ((epsteinTheta u t : ℂ) - 1) := by
    intro t ht
    have hsumt := summable_epsteinTheta hu ht
    have h0 : Real.exp (-Real.pi * t *
        dotProduct (fun i ↦ ((0 : Fin n → ℤ) i : ℝ))
          (u *ᵥ fun i ↦ ((0 : Fin n → ℤ) i : ℝ))) = 1 := by simp
    have hsplit : epsteinTheta u t - 1 =
        ∑' x : {x : Fin n → ℤ // x ≠ 0},
          Real.exp (-Real.pi * t *
            dotProduct (fun i ↦ ((x : Fin n → ℤ) i : ℝ))
              (u *ᵥ fun i ↦ ((x : Fin n → ℤ) i : ℝ))) := by
      have hupd := hsumt.tsum_eq_add_tsum_ite (0 : Fin n → ℤ)
      rw [← epsteinTheta_def, h0] at hupd
      have hsub : (∑' x : Fin n → ℤ, if x = 0 then (0 : ℝ) else
          Real.exp (-Real.pi * t *
            dotProduct (fun i ↦ (x i : ℝ)) (u *ᵥ fun i ↦ (x i : ℝ)))) =
          ∑' x : {x : Fin n → ℤ // x ≠ 0},
            Real.exp (-Real.pi * t *
              dotProduct (fun i ↦ ((x : Fin n → ℤ) i : ℝ))
                (u *ᵥ fun i ↦ ((x : Fin n → ℤ) i : ℝ))) := by
        refine (tsum_subtype_eq_of_support_subset
            (s := {x : Fin n → ℤ | x ≠ 0}) fun x hx ↦ ?_).symm.trans
          (tsum_congr fun x ↦ by
            have hne : (x : Fin n → ℤ) ≠ 0 := x.property
            simp [hne])
        intro hx0
        simp [hx0] at hx
      linarith
    have hhas : HasSum (fun x : {x : Fin n → ℤ // x ≠ 0} ↦
        Real.exp (-Real.pi * t *
          dotProduct (fun i ↦ ((x : Fin n → ℤ) i : ℝ))
            (u *ᵥ fun i ↦ ((x : Fin n → ℤ) i : ℝ))))
        (epsteinTheta u t - 1) := by
      rw [hsplit]
      exact (hsumt.subtype (· ≠ 0)).hasSum
    have hhasC : HasSum (fun x : {x : Fin n → ℤ // x ≠ 0} ↦
        ((Real.exp (-Real.pi * t *
          dotProduct (fun i ↦ ((x : Fin n → ℤ) i : ℝ))
            (u *ᵥ fun i ↦ ((x : Fin n → ℤ) i : ℝ))) : ℝ) : ℂ))
        ((epsteinTheta u t : ℂ) - 1) := by
      simpa using Complex.hasSum_ofReal.mpr hhas
    refine hhasC.congr_fun fun x ↦ ?_
    simp only [one_mul, Complex.ofReal_exp]
    congr 2
    ring
  have hq_pos (x : {x : Fin n → ℤ // x ≠ 0}) :
      0 < dotProduct (fun i ↦ ((x : Fin n → ℤ) i : ℝ))
        (u *ᵥ fun i ↦ ((x : Fin n → ℤ) i : ℝ)) := by
    refine hu.dotProduct_mulVec_pos ?_
    intro h0
    have hx0 : (x : Fin n → ℤ) = 0 := funext fun i ↦ by
      have hi : ((x.val i : ℤ) : ℝ) = (0 : ℝ) := congrFun h0 i
      exact Int.cast_eq_zero.mp hi
    exact x.property hx0
  have h_sum : Summable fun x : {x : Fin n → ℤ // x ≠ 0} ↦
      ‖(1 : ℂ)‖ /
        (dotProduct (fun i ↦ ((x : Fin n → ℤ) i : ℝ))
          (u *ᵥ fun i ↦ ((x : Fin n → ℤ) i : ℝ))) ^ s.re := by
    have hnorm := (summable_norm_epsteinZeta hu hs).subtype (· ≠ 0)
    refine hnorm.congr fun x ↦ ?_
    change ‖if x.val = 0 then (0 : ℂ)
        else ((dotProduct (fun i ↦ ((x.val i : ℤ) : ℝ))
          (u *ᵥ fun i ↦ ((x.val i : ℤ) : ℝ)) : ℝ) : ℂ) ^ (-s)‖ = _
    simp only [x.property, ↓reduceIte, norm_one, one_div]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (hq_pos x), neg_re,
      Real.rpow_neg (hq_pos x).le]
  have hm := (hasSum_mellin_pi_mul (a := fun _ : {x : Fin n → ℤ // x ≠ 0} ↦ (1 : ℂ))
    (q := fun x ↦ dotProduct (fun i ↦ ((x : Fin n → ℤ) i : ℝ))
      (u *ᵥ fun i ↦ ((x : Fin n → ℤ) i : ℝ)))
    (fun x ↦ Or.inr (hq_pos x)) hs0 hF h_sum).tsum_eq.symm
  rw [hm, epsteinZeta_apply, ← tsum_mul_left]
  refine tsum_congr fun x ↦ ?_
  rw [mul_one, mul_div_assoc, div_eq_mul_inv, ← Complex.cpow_neg, mul_assoc]

/-- Holomorphy of `epsteinCompleted u` on $\mathbb{C} \setminus \{0, n / 2\}$. -/
theorem differentiableAt_epsteinCompleted (hu : u.PosDef) {s : ℂ} (hs0 : s ≠ 0)
    (hsn : s ≠ (n : ℂ) / 2) : DifferentiableAt ℂ (epsteinCompleted u) s := by
  have hfun : epsteinCompleted u = (epsteinWeakFEPair hu).Λ := by
    ext z
    exact epsteinCompleted_def hu z
  rw [hfun]
  have hsn' : s ≠ ((epsteinWeakFEPair hu).k : ℂ) := by simpa using hsn
  exact (epsteinWeakFEPair hu).differentiableAt_Λ (Or.inl hs0) (Or.inl hsn')

/-- Functional equation of the completed Epstein zeta function:
$\Lambda_u(n/2 - s) = (\det u)^{-1/2}\,\Lambda_{u^{-1}}(s)$ for all $s \in \mathbb{C}$. -/
theorem epsteinCompleted_functional_equation (hu : u.PosDef) (s : ℂ) :
    epsteinCompleted u ((n : ℂ) / 2 - s) =
      (Real.sqrt u.det : ℂ)⁻¹ * epsteinCompleted u⁻¹ s := by
  rw [epsteinCompleted_def hu, epsteinCompleted_def hu.inv,
    ← epsteinWeakFEPair_symm_Λ hu s]
  have hk : ((n : ℂ) / 2 - s) = ((epsteinWeakFEPair hu).k : ℂ) - s := by simp
  rw [hk]
  simpa [smul_eq_mul] using (epsteinWeakFEPair hu).functional_equation s

/-- Residue of `epsteinCompleted u` at the simple pole $s = n / 2$:
$\lim_{s \to n/2} (s - n/2)\,\Lambda_u(s) = (\det u)^{-1/2}$. -/
theorem epsteinCompleted_residue_top (hu : u.PosDef) :
    Tendsto (fun s : ℂ ↦ (s - (n : ℂ) / 2) * epsteinCompleted u s)
      (𝓝[≠] ((n : ℂ) / 2)) (𝓝 ((Real.sqrt u.det : ℂ)⁻¹)) := by
  have hcongr : (fun s : ℂ ↦ (s - (n : ℂ) / 2) * epsteinCompleted u s) =
      fun s : ℂ ↦ (s - ((epsteinWeakFEPair hu).k : ℂ)) • (epsteinWeakFEPair hu).Λ s := by
    ext s
    simp [epsteinCompleted_def hu, smul_eq_mul]
  have hk : ((n : ℂ) / 2) = ((epsteinWeakFEPair hu).k : ℂ) := by simp
  rw [hcongr, hk]
  simpa using (epsteinWeakFEPair hu).Λ_residue_k

/-- Residue of `epsteinCompleted u` at the simple pole $s = 0$:
$\lim_{s \to 0} s\,\Lambda_u(s) = -1$. -/
theorem epsteinCompleted_residue_zero (hu : u.PosDef) :
    Tendsto (fun s : ℂ ↦ s * epsteinCompleted u s) (𝓝[≠] 0) (𝓝 (-1 : ℂ)) := by
  have hcongr : (fun s : ℂ ↦ s * epsteinCompleted u s) =
      fun s : ℂ ↦ s • (epsteinWeakFEPair hu).Λ s := by
    ext s
    simp [epsteinCompleted_def hu, smul_eq_mul]
  rw [hcongr]
  simpa using (epsteinWeakFEPair hu).Λ_residue_zero

/-- The **meromorphic continuation of the Epstein zeta function** $\mathcal{E}(u, s)$ to
$\mathbb{C}$, defined as $\pi^s \Gamma(s)^{-1} \Lambda_u(s)$ for $s \neq 0$ and $-1$ at $s = 0$
(when `u` is positive definite, and `0` otherwise). -/
def epsteinZetaCont (u : Matrix (Fin n) (Fin n) ℝ) (s : ℂ) : ℂ := by
  classical
  exact if u.PosDef then
    Function.update
      (fun z ↦ epsteinCompleted u z / ((Real.pi : ℂ) ^ (-z) * Complex.Gamma z)) 0 (-1) s
  else 0

/-- Definitional evaluation of `Matrix.epsteinZetaCont` for positive definite `u`. -/
theorem epsteinZetaCont_def (hu : u.PosDef) (s : ℂ) :
    epsteinZetaCont u s =
      Function.update
        (fun z ↦ epsteinCompleted u z / ((Real.pi : ℂ) ^ (-z) * Complex.Gamma z)) 0 (-1) s := by
  classical
  rw [epsteinZetaCont, ite_eq_left]
  exact hu

/-- Value of the continued Epstein zeta function at $s = 0$: $\mathcal{E}(u, 0) = -1$. -/
@[simp, grind =]
theorem epsteinZetaCont_zero (hu : u.PosDef) : epsteinZetaCont u 0 = -1 := by
  rw [epsteinZetaCont_def hu, Function.update_self]

/-- Pointwise evaluation of `Matrix.epsteinZetaCont` for $s \neq 0$. -/
theorem epsteinZetaCont_apply_of_ne_zero (hu : u.PosDef) {s : ℂ} (hs : s ≠ 0) :
    epsteinZetaCont u s = epsteinCompleted u s / ((Real.pi : ℂ) ^ (-s) * Complex.Gamma s) := by
  rw [epsteinZetaCont_def hu, Function.update_of_ne hs]

/-- Trivial zeros of the continued Epstein zeta function at negative integers $-(m + 1)$. -/
theorem epsteinZetaCont_neg_nat_add_one (hu : u.PosDef) (m : ℕ) :
    epsteinZetaCont u (-((m + 1 : ℕ) : ℂ)) = 0 := by
  have hne : (-((m + 1 : ℕ) : ℂ)) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [neg_re, natCast_re, zero_re] at hre
    linarith [show (0 : ℝ) < (m + 1 : ℕ) by positivity]
  rw [epsteinZetaCont_apply_of_ne_zero hu hne, Complex.Gamma_neg_nat_eq_zero, mul_zero, div_zero]

/-- Relation to `epsteinCompleted` away from nonpositive integers. -/
theorem mul_Gamma_mul_epsteinZetaCont (hu : u.PosDef) {s : ℂ}
    (hs : ∀ m : ℕ, s ≠ -(m : ℂ)) :
    (Real.pi : ℂ) ^ (-s) * Complex.Gamma s * epsteinZetaCont u s = epsteinCompleted u s := by
  have hs0 : s ≠ 0 := by simpa using hs 0
  have hpi : (Real.pi : ℂ) ^ (-s) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero hs
  rw [epsteinZetaCont_apply_of_ne_zero hu hs0, mul_div_cancel₀ _ (mul_ne_zero hpi hG)]

/-- On the half-plane $\mathrm{Re}(s) > n / 2$, `epsteinZetaCont u s` agrees with the convergent
Dirichlet series `epsteinZeta u s`. -/
theorem epsteinZetaCont_eq_epsteinZeta (hu : u.PosDef) {s : ℂ} (hs : (n : ℝ) / 2 < s.re) :
    epsteinZetaCont u s = epsteinZeta u s := by
  have hs0_re : 0 < s.re :=
    (div_pos (Nat.cast_pos.mpr (NeZero.pos n)) two_pos).trans hs
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs0_re
  have hpi : (Real.pi : ℂ) ^ (-s) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs0_re
  rw [epsteinZetaCont_apply_of_ne_zero hu hs0, epsteinCompleted_eq_gamma_mul_epsteinZeta hu hs,
    mul_div_cancel_left₀ _ (mul_ne_zero hpi hG)]

private lemma tendsto_epsteinZetaCont_nhdsWithin_zero (hu : u.PosDef) :
    Tendsto (fun z : ℂ ↦ epsteinCompleted u z / ((Real.pi : ℂ) ^ (-z) * Complex.Gamma z))
      (𝓝[≠] 0) (𝓝 (-1 : ℂ)) := by
  have hpi : Tendsto (fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z)) (𝓝[≠] 0) (𝓝 1) := by
    have hcont : Continuous fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z) :=
      Continuous.const_cpow continuous_neg (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    have h0 : (Real.pi : ℂ) ^ (-(0 : ℂ)) = 1 := by simp
    exact h0 ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z) * (z * Complex.Gamma z))
      (𝓝[≠] 0) (𝓝 (1 * 1)) :=
    hpi.mul Complex.tendsto_self_mul_Gamma_nhds_zero
  have hdiv := (epsteinCompleted_residue_zero hu).div hden (by norm_num)
  rw [mul_one, div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  dsimp only [Pi.div_apply]
  rw [mul_left_comm ((Real.pi : ℂ) ^ (-z)) z (Complex.Gamma z),
    mul_div_mul_left (epsteinCompleted u z) ((Real.pi : ℂ) ^ (-z) * Complex.Gamma z) hz]

/-- Holomorphy of the continued Epstein zeta function on $\mathbb{C} \setminus \{n / 2\}$. -/
theorem differentiableAt_epsteinZetaCont (hu : u.PosDef) {s : ℂ} (hsn : s ≠ (n : ℂ) / 2) :
    DifferentiableAt ℂ (epsteinZetaCont u) s := by
  have hfun : epsteinZetaCont u =
      Function.update
        (fun z ↦ epsteinCompleted u z / ((Real.pi : ℂ) ^ (-z) * Complex.Gamma z)) 0 (-1) := by
    ext z
    exact epsteinZetaCont_def hu z
  rw [hfun]
  let f : ℂ → ℂ := fun z ↦ epsteinCompleted u z / ((Real.pi : ℂ) ^ (-z) * Complex.Gamma z)
  have hf_eq (z : ℂ) : f z = epsteinCompleted u z * ((Real.pi : ℂ) ^ z * (Complex.Gamma z)⁻¹) := by
    simp only [f, div_eq_mul_inv, mul_inv]
    rw [Complex.cpow_neg, inv_inv]
  have hf_diff : ∀ z : ℂ, z ≠ 0 → z ≠ (n : ℂ) / 2 → DifferentiableAt ℂ f z := by
    intro z hz0 hzn
    have hcp : DifferentiableAt ℂ (fun w : ℂ ↦ (Real.pi : ℂ) ^ w) z :=
      (Differentiable.const_cpow differentiable_id
        (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))) z
    have hinv : DifferentiableAt ℂ (fun w : ℂ ↦ (Complex.Gamma w)⁻¹) z :=
      Complex.differentiable_one_div_Gamma z
    have heq : f = fun w ↦ epsteinCompleted u w * ((Real.pi : ℂ) ^ w * (Complex.Gamma w)⁻¹) :=
      funext hf_eq
    rw [heq]
    exact (differentiableAt_epsteinCompleted hu hz0 hzn).mul (hcp.mul hinv)
  rcases ne_or_eq s 0 with hs0 | rfl
  · refine (hf_diff s hs0 hsn).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hs0] with z hz
    exact Function.update_of_ne hz _ _
  · have hlim := tendsto_epsteinZetaCont_nhdsWithin_zero hu
    have hS : {((n : ℂ) / 2)}ᶜ ∈ 𝓝 (0 : ℂ) := isOpen_compl_singleton.mem_nhds hsn
    have hrem : DifferentiableOn ℂ (Function.update f 0 (limUnder (𝓝[≠] 0) f))
        {((n : ℂ) / 2)}ᶜ := by
      refine Complex.differentiableOn_update_limUnder_of_isLittleO hS
        (fun z hz ↦ (hf_diff z hz.2 hz.1).differentiableWithinAt) ?_
      have hf0 : f 0 = 0 := by simp [f]
      simp_rw [hf0, sub_zero]
      refine (Asymptotics.isBigO_const_of_tendsto hlim (one_ne_zero' ℂ)).trans_isLittleO ?_
      rw [Asymptotics.isLittleO_iff_tendsto']
      · exact Tendsto.congr (fun x ↦ by simp) nhdsWithin_le_nhds
      · exact eventually_of_mem self_mem_nhdsWithin fun x hx hx' ↦
          (hx (inv_eq_zero.mp (by simpa using hx'))).elim
    rw [← hlim.limUnder_eq]
    exact (hrem 0 hsn).differentiableAt hS

/-- Residue of `epsteinZetaCont u` at its simple pole $s = n / 2$:
$\lim_{s \to n/2} (s - n/2)\,\mathcal{E}(u, s) = \frac{\pi^{n/2}}{\Gamma(n/2)\,\sqrt{\det u}}$. -/
theorem epsteinZetaCont_residue (hu : u.PosDef) :
    Tendsto (fun s : ℂ ↦ (s - (n : ℂ) / 2) * epsteinZetaCont u s)
      (𝓝[≠] ((n : ℂ) / 2))
      (𝓝 ((Real.pi : ℂ) ^ ((n : ℂ) / 2) /
        (Complex.Gamma ((n : ℂ) / 2) * (Real.sqrt u.det : ℂ)))) := by
  have hn0 : (n : ℂ) / 2 ≠ 0 := by
    have : (0 : ℝ) < (n : ℝ) / 2 := div_pos (Nat.cast_pos.mpr (NeZero.pos n)) two_pos
    exact fun h ↦ this.ne' (by simpa using congrArg Complex.re h)
  have hpi : Tendsto (fun s : ℂ ↦ (Real.pi : ℂ) ^ s)
      (𝓝[≠] ((n : ℂ) / 2)) (𝓝 ((Real.pi : ℂ) ^ ((n : ℂ) / 2))) := by
    have hcont : Continuous fun s : ℂ ↦ (Real.pi : ℂ) ^ s :=
      Continuous.const_cpow continuous_id (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hgam : Tendsto (fun s : ℂ ↦ (Complex.Gamma s)⁻¹)
      (𝓝[≠] ((n : ℂ) / 2)) (𝓝 ((Complex.Gamma ((n : ℂ) / 2))⁻¹)) :=
    (Complex.differentiable_one_div_Gamma ((n : ℂ) / 2)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hprod := (epsteinCompleted_residue_top hu).mul (hpi.mul hgam)
  have hlim_eq :
      (Real.sqrt u.det : ℂ)⁻¹ *
          ((Real.pi : ℂ) ^ ((n : ℂ) / 2) * (Complex.Gamma ((n : ℂ) / 2))⁻¹) =
        (Real.pi : ℂ) ^ ((n : ℂ) / 2) /
          (Complex.Gamma ((n : ℂ) / 2) * (Real.sqrt u.det : ℂ)) := by
    ring
  rw [hlim_eq] at hprod
  refine hprod.congr' ?_
  filter_upwards [inter_mem self_mem_nhdsWithin
    (nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hn0))] with s hs
  have hs0 : s ≠ 0 := hs.2
  rw [epsteinZetaCont_apply_of_ne_zero hu hs0]
  have hpi_s : (Real.pi : ℂ) ^ s = ((Real.pi : ℂ) ^ (-s))⁻¹ := by
    rw [← Complex.cpow_neg, neg_neg]
  have hden : ((Real.pi : ℂ) ^ (-s))⁻¹ * (Complex.Gamma s)⁻¹ =
      ((Real.pi : ℂ) ^ (-s) * Complex.Gamma s)⁻¹ :=
    (mul_inv ((Real.pi : ℂ) ^ (-s)) (Complex.Gamma s)).symm
  rw [hpi_s]
  calc (s - (n : ℂ) / 2) * epsteinCompleted u s *
        (((Real.pi : ℂ) ^ (-s))⁻¹ * (Complex.Gamma s)⁻¹)
      = (s - (n : ℂ) / 2) * (epsteinCompleted u s *
          (((Real.pi : ℂ) ^ (-s))⁻¹ * (Complex.Gamma s)⁻¹)) := by ring
    _ = (s - (n : ℂ) / 2) * (epsteinCompleted u s *
          ((Real.pi : ℂ) ^ (-s) * Complex.Gamma s)⁻¹) := by rw [hden]
    _ = (s - (n : ℂ) / 2) *
          (epsteinCompleted u s / ((Real.pi : ℂ) ^ (-s) * Complex.Gamma s)) := by
          rw [← div_eq_mul_inv]

/-- Symmetric functional equation for `epsteinZetaCont` away from poles of $\Gamma$:
for all $s \in \mathbb{C}$ with $s, n/2 - s \notin \mathbb{Z}_{\le 0}$,
$\pi^{-(n/2 - s)} \Gamma(n/2 - s)\,\mathcal{E}(u, n/2 - s) =
(\det u)^{-1/2}\,\pi^{-s}\Gamma(s)\,\mathcal{E}(u^{-1}, s)$. -/
theorem mul_Gamma_mul_epsteinZetaCont_functional_equation (hu : u.PosDef) {s : ℂ}
    (hs₁ : ∀ m : ℕ, s ≠ -(m : ℂ)) (hs₂ : ∀ m : ℕ, (n : ℂ) / 2 - s ≠ -(m : ℂ)) :
    (Real.pi : ℂ) ^ (-((n : ℂ) / 2 - s)) * Complex.Gamma ((n : ℂ) / 2 - s) *
        epsteinZetaCont u ((n : ℂ) / 2 - s) =
      (Real.sqrt u.det : ℂ)⁻¹ *
        ((Real.pi : ℂ) ^ (-s) * Complex.Gamma s * epsteinZetaCont u⁻¹ s) := by
  rw [mul_Gamma_mul_epsteinZetaCont hu hs₂, mul_Gamma_mul_epsteinZetaCont hu.inv hs₁,
    epsteinCompleted_functional_equation hu s]

/-- **Taylor functional equation** for the continued Epstein zeta function:
for all $s \in \mathbb{C}$ with $s, n/2 - s \notin \mathbb{Z}_{\le 0}$,
$\mathcal{E}(u, n/2 - s) =
(\det u)^{-1/2}\,\pi^{n/2 - 2s}\,\frac{\Gamma(s)}{\Gamma(n/2 - s)}\,\mathcal{E}(u^{-1}, s)$. -/
theorem epsteinZetaCont_functional_equation (hu : u.PosDef) {s : ℂ}
    (hs₁ : ∀ m : ℕ, s ≠ -(m : ℂ)) (hs₂ : ∀ m : ℕ, (n : ℂ) / 2 - s ≠ -(m : ℂ)) :
    epsteinZetaCont u ((n : ℂ) / 2 - s) =
      (Real.sqrt u.det : ℂ)⁻¹ * (Real.pi : ℂ) ^ ((n : ℂ) / 2 - 2 * s) *
        (Complex.Gamma s / Complex.Gamma ((n : ℂ) / 2 - s)) * epsteinZetaCont u⁻¹ s := by
  have hpi₁ : (Real.pi : ℂ) ^ (-((n : ℂ) / 2 - s)) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hG₂ : Complex.Gamma ((n : ℂ) / 2 - s) ≠ 0 := Complex.Gamma_ne_zero hs₂
  have hsym := mul_Gamma_mul_epsteinZetaCont_functional_equation hu hs₁ hs₂
  have hpow : ((Real.pi : ℂ) ^ (-((n : ℂ) / 2 - s)))⁻¹ * (Real.pi : ℂ) ^ (-s) =
      (Real.pi : ℂ) ^ ((n : ℂ) / 2 - 2 * s) := by
    rw [← Complex.cpow_neg, neg_neg, ← Complex.cpow_add _ _
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
    congr 1
    ring
  calc epsteinZetaCont u ((n : ℂ) / 2 - s)
      = ((Real.pi : ℂ) ^ (-((n : ℂ) / 2 - s)))⁻¹ * (Complex.Gamma ((n : ℂ) / 2 - s))⁻¹ *
          ((Real.pi : ℂ) ^ (-((n : ℂ) / 2 - s)) * Complex.Gamma ((n : ℂ) / 2 - s) *
            epsteinZetaCont u ((n : ℂ) / 2 - s)) := by
          have hpi_c : ((Real.pi : ℂ) ^ (-((n : ℂ) / 2 - s)))⁻¹ *
              (Real.pi : ℂ) ^ (-((n : ℂ) / 2 - s)) = 1 := inv_mul_cancel₀ hpi₁
          have hG_c : (Complex.Gamma ((n : ℂ) / 2 - s))⁻¹ *
              Complex.Gamma ((n : ℂ) / 2 - s) = 1 := inv_mul_cancel₀ hG₂
          calc epsteinZetaCont u ((n : ℂ) / 2 - s)
              = 1 * (1 * epsteinZetaCont u ((n : ℂ) / 2 - s)) := by ring
            _ = (((Real.pi : ℂ) ^ (-((n : ℂ) / 2 - s)))⁻¹ *
                  (Real.pi : ℂ) ^ (-((n : ℂ) / 2 - s))) *
                  (((Complex.Gamma ((n : ℂ) / 2 - s))⁻¹ *
                    Complex.Gamma ((n : ℂ) / 2 - s)) *
                    epsteinZetaCont u ((n : ℂ) / 2 - s)) := by
                  rw [hpi_c, hG_c]
            _ = _ := by ring
    _ = ((Real.pi : ℂ) ^ (-((n : ℂ) / 2 - s)))⁻¹ * (Complex.Gamma ((n : ℂ) / 2 - s))⁻¹ *
          ((Real.sqrt u.det : ℂ)⁻¹ *
            ((Real.pi : ℂ) ^ (-s) * Complex.Gamma s * epsteinZetaCont u⁻¹ s)) := by rw [hsym]
    _ = (Real.sqrt u.det : ℂ)⁻¹ *
          (((Real.pi : ℂ) ^ (-((n : ℂ) / 2 - s)))⁻¹ * (Real.pi : ℂ) ^ (-s)) *
          (Complex.Gamma s / Complex.Gamma ((n : ℂ) / 2 - s)) * epsteinZetaCont u⁻¹ s := by
          rw [div_eq_mul_inv]
          ring
    _ = _ := by rw [hpow]

end FunctionalEquation

/-! ### 5. Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- **Non-vacuity witness** on a non-unimodular $2 \times 2$ positive definite matrix
$u = \mathrm{diag}(1, 2)$: $\det u = 2$, the lattice $\Lambda_u$ has covolume $\sqrt{2}$ and dual
$\Lambda_{u^{-1}}$, $\mathcal{E}(u, 0) = -1$, $\mathcal{E}(u, -1) = 0$, and the simple pole at
$s = 1$ has residue $\pi / \sqrt{2}$. -/
private theorem exists_non_unimodular_epsteinZeta_witness :
    ∃ (u : Matrix (Fin 2) (Fin 2) ℝ) (_hu : u.PosDef),
      u.det = 2 ∧
      u ≠ u⁻¹ ∧
      ZLattice.covolume (ZLattice.epsteinLattice u) = Real.sqrt 2 ∧
      ZLattice.dual (ZLattice.epsteinLattice u) = ZLattice.epsteinLattice u⁻¹ ∧
      epsteinZetaCont u 0 = -1 ∧
      epsteinZetaCont u (-1) = 0 ∧
      Tendsto (fun s : ℂ ↦ (s - 1) * epsteinZetaCont u s)
        (𝓝[≠] 1) (𝓝 ((Real.pi : ℂ) / (Real.sqrt 2 : ℂ))) := by
  let u : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  have hu : u.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hdet : u.det = 2 := by
    simp [u, Matrix.det_diagonal]
  have hne : u ≠ u⁻¹ := by
    intro h
    have hmul : (u * u⁻¹) 1 1 = 1 := by
      have hunit : IsUnit u.det := hu.det_pos.ne'.isUnit
      rw [Matrix.mul_nonsing_inv u hunit]
      simp
    have hmul' : (u * u) 1 1 = 1 := by
      calc (u * u) 1 1 = (u * u⁻¹) 1 1 := by nth_rw 2 [h]
        _ = 1 := hmul
    have hu11 : (u * u) 1 1 = 4 := by
      simp [u, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    linarith
  refine ⟨u, hu, hdet, hne, ?_, ZLattice.dual_epsteinLattice hu,
    epsteinZetaCont_zero hu, ?_, ?_⟩
  · rw [ZLattice.covolume_epsteinLattice hu, hdet]
  · simpa using epsteinZetaCont_neg_nat_add_one hu 0
  · simpa [hdet, Complex.Gamma_one] using epsteinZetaCont_residue hu

/-- **Odd-dimension witness** ($n = 3$, $u = I_3$): theta inversion, completed functional
equation at $s \mapsto 3/2 - s$, and holomorphy of `epsteinZetaCont` away from $s = 3/2$. -/
private theorem epsteinZeta_odd_dim_witness :
    let u : Matrix (Fin 3) (Fin 3) ℝ := 1
    u.PosDef ∧
      (∀ t : ℝ, 0 < t → epsteinTheta u (1 / t) = t ^ ((3 : ℝ) / 2) * epsteinTheta u t) ∧
      (∀ s : ℂ, epsteinCompleted u ((3 : ℂ) / 2 - s) = epsteinCompleted u s) ∧
      (∀ s : ℂ, s ≠ (3 : ℂ) / 2 → DifferentiableAt ℂ (epsteinZetaCont u) s) := by
  let u : Matrix (Fin 3) (Fin 3) ℝ := 1
  have hu : u.PosDef := Matrix.PosDef.one
  refine ⟨hu, fun t ht ↦ ?_, fun s ↦ ?_, fun s hs ↦ ?_⟩
  · simpa [u] using epsteinTheta_inv hu ht
  · simpa [u] using epsteinCompleted_functional_equation hu s
  · simpa using differentiableAt_epsteinZetaCont hu (by simpa using hs)

/-- **Sharpness of $\mathrm{Re}(s) > n/2$**: for $n = 2$ and $u = I_2$, the Epstein zeta series
diverges at the critical boundary point $s = 1 = 2 / 2$. -/
theorem not_summable_epsteinZeta_half_dim_fin_two :
    ¬ Summable fun x : Fin 2 → ℤ ↦
      if x = 0 then (0 : ℂ)
      else ((dotProduct (fun i ↦ (x i : ℝ))
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ fun i ↦ (x i : ℝ)) : ℝ) : ℂ) ^ (-(1 : ℂ)) := by
  intro hsum
  have hnorm : Summable fun x : Fin 2 → ℤ ↦
      ‖if x = 0 then (0 : ℂ)
        else ((dotProduct (fun i ↦ (x i : ℝ))
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ fun i ↦ (x i : ℝ)) : ℝ) : ℂ) ^ (-(1 : ℂ))‖ :=
    hsum.norm
  let φ : ℕ × ℕ → Fin 2 → ℤ := fun p ↦ ![((p.1 + 1 : ℕ) : ℤ), (p.2 : ℤ)]
  have hφ : Function.Injective φ := by
    intro p q hpq
    have h0 := congrFun hpq 0
    have h1 := congrFun hpq 1
    simp only [φ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    ext <;> omega
  have hprod : Summable fun p : ℕ × ℕ ↦
      (((p.1 + 1 : ℕ) : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ := by
    refine (hnorm.comp_injective hφ).congr fun p ↦ ?_
    have hne : φ p ≠ 0 := by
      intro hz
      have h0 := congrFun hz 0
      simp only [φ, Matrix.cons_val_zero, Pi.zero_apply] at h0
      omega
    have hq_pos : 0 < ((p.1 + 1 : ℕ) : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by positivity
    have hdot : dotProduct (fun i ↦ ((φ p i : ℤ) : ℝ))
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ fun i ↦ ((φ p i : ℤ) : ℝ)) =
        ((p.1 + 1 : ℕ) : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
      simp [φ, dotProduct, Fin.sum_univ_two, pow_two]
    simp only [Function.comp_apply, hne, ↓reduceIte, hdot]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hq_pos, neg_re, one_re, Real.rpow_neg_one]
  have hharm : Summable fun k : ℕ ↦ (1 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ)⁻¹ := by
    have hbd : ∀ s : Finset ℕ, ∑ k ∈ s, (1 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ)⁻¹ ≤
        ∑' p : ℕ × ℕ, (((p.1 + 1 : ℕ) : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ := by
      intro s
      have hle1 : ∑ k ∈ s, (1 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ)⁻¹ ≤
          ∑ k ∈ s, ∑ b ∈ Finset.range (k + 1),
            (((k + 1 : ℕ) : ℝ) ^ 2 + (b : ℝ) ^ 2)⁻¹ := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hterm : ∀ b ∈ Finset.range (k + 1),
            (2 * ((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (((k + 1 : ℕ) : ℝ) ^ 2 + (b : ℝ) ^ 2)⁻¹ := by
          intro b hb
          rw [Finset.mem_range] at hb
          have hbk : (b : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hb.le
          rw [inv_le_inv₀ (by positivity) (by positivity)]
          nlinarith [sq_nonneg (b : ℝ)]
        calc (1 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ)⁻¹
            = (k + 1 : ℝ) * (2 * ((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
              have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              push_cast
              field_simp [hk]
          _ = ∑ _b ∈ Finset.range (k + 1), (2 * ((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ b ∈ Finset.range (k + 1), (((k + 1 : ℕ) : ℝ) ^ 2 + (b : ℝ) ^ 2)⁻¹ :=
              Finset.sum_le_sum hterm
      have hle2 : (∑ k ∈ s, ∑ b ∈ Finset.range (k + 1),
            (((k + 1 : ℕ) : ℝ) ^ 2 + (b : ℝ) ^ 2)⁻¹) =
          ∑ p ∈ s.sigma (fun k ↦ Finset.range (k + 1)),
            (((p.1 + 1 : ℕ) : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ := by
        rw [Finset.sum_sigma']
      have hle3 : ∑ p ∈ s.sigma (fun k ↦ Finset.range (k + 1)),
            (((p.1 + 1 : ℕ) : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ ≤
          ∑' p : ℕ × ℕ, (((p.1 + 1 : ℕ) : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ := by
        let emb : (Σ k : ℕ, ℕ) ↪ ℕ × ℕ :=
          ⟨fun x ↦ (x.1, x.2), fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by cases h; rfl⟩
        have hmap : ∑ p ∈ s.sigma (fun k ↦ Finset.range (k + 1)),
              (((p.1 + 1 : ℕ) : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ =
            ∑ p ∈ (s.sigma (fun k ↦ Finset.range (k + 1))).map emb,
              (((p.1 + 1 : ℕ) : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ := by
          rw [Finset.sum_map]
          rfl
        rw [hmap]
        exact hprod.sum_le_tsum _ fun _ _ ↦ by positivity
      exact hle1.trans (hle2.trans_le hle3)
    exact summable_of_sum_le (fun _ ↦ by positivity) hbd
  have hharm' : Summable fun k : ℕ ↦ (k : ℝ)⁻¹ := by
    rw [← summable_nat_add_iff 1]
    have := hharm.mul_left 2
    simpa [← mul_assoc] using this
  exact Real.not_summable_natCast_inv hharm'

/-- **Sharpness of positive definiteness**: for the zero positive semidefinite matrix
$u = 0 \in M_2(\mathbb{R})$, the Epstein theta series fails to converge at $t = 1$. -/
theorem not_summable_epsteinTheta_zero_matrix :
    ¬ Summable fun x : Fin 2 → ℤ ↦
      Real.exp (-Real.pi * 1 * dotProduct (fun i ↦ (x i : ℝ))
        ((0 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ fun i ↦ (x i : ℝ))) := by
  intro h
  have hconst : Summable fun _x : Fin 2 → ℤ ↦ (1 : ℝ) := by
    refine h.congr fun x ↦ ?_
    simp
  have htend : Tendsto (fun _ : Fin 2 → ℤ ↦ (1 : ℝ)) Filter.cofinite (𝓝 0) :=
    hconst.tendsto_cofinite_zero
  have h1 : (1 : ℝ) = 0 :=
    tendsto_nhds_unique
      (tendsto_const_nhds : Tendsto (fun _ : Fin 2 → ℤ ↦ (1 : ℝ)) Filter.cofinite (𝓝 1)) htend
  exact one_ne_zero h1

end Witnesses

/-! ### 6. Two-Dimensional Lattice Gram Matrices on the Upper Half-Plane -/

section UpperHalfPlaneGram

/-- The symmetric positive definite $2 \times 2$ Gram matrix attached to $\tau = x + i y \in
\mathbb{H}$ for the lattice $\mathbb{Z} + \mathbb{Z}\tau \subset \mathbb{C}$, with quadratic
form $(m, n) \mapsto |m + n\tau|^2$:
$$G(\tau) = \begin{pmatrix} 1 & x \\ x & x^2 + y^2 \end{pmatrix}.$$ -/
@[expose] def upperHalfPlaneGram (τ : UpperHalfPlane) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, τ.re], ![τ.re, τ.re ^ 2 + τ.im ^ 2]]

/-- Definitional formula for `Matrix.upperHalfPlaneGram`. -/
theorem upperHalfPlaneGram_def (τ : UpperHalfPlane) :
    upperHalfPlaneGram τ = Matrix.of ![![1, τ.re], ![τ.re, τ.re ^ 2 + τ.im ^ 2]] :=
  rfl

@[simp]
theorem upperHalfPlaneGram_apply_zero_zero (τ : UpperHalfPlane) :
    upperHalfPlaneGram τ 0 0 = 1 := by
  simp [upperHalfPlaneGram]

@[simp]
theorem upperHalfPlaneGram_apply_zero_one (τ : UpperHalfPlane) :
    upperHalfPlaneGram τ 0 1 = τ.re := by
  simp [upperHalfPlaneGram]

@[simp]
theorem upperHalfPlaneGram_apply_one_zero (τ : UpperHalfPlane) :
    upperHalfPlaneGram τ 1 0 = τ.re := by
  simp [upperHalfPlaneGram]

@[simp]
theorem upperHalfPlaneGram_apply_one_one (τ : UpperHalfPlane) :
    upperHalfPlaneGram τ 1 1 = τ.re ^ 2 + τ.im ^ 2 := by
  simp [upperHalfPlaneGram]

/-- `upperHalfPlaneGram τ` is symmetric. -/
theorem upperHalfPlaneGram_transpose (τ : UpperHalfPlane) :
    (upperHalfPlaneGram τ)ᵀ = upperHalfPlaneGram τ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The determinant of `upperHalfPlaneGram τ` equals $\mathrm{Im}(\tau)^2$. -/
@[simp, grind =]
theorem det_upperHalfPlaneGram (τ : UpperHalfPlane) :
    (upperHalfPlaneGram τ).det = τ.im ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [upperHalfPlaneGram_apply_zero_zero, upperHalfPlaneGram_apply_zero_one,
    upperHalfPlaneGram_apply_one_zero, upperHalfPlaneGram_apply_one_one]
  ring

/-- The quadratic form of `upperHalfPlaneGram τ` on `v : Fin 2 → ℝ` equals
$|v_0 + v_1 \tau|^2$. -/
theorem upperHalfPlaneGram_quadratic (τ : UpperHalfPlane) (v : Fin 2 → ℝ) :
    dotProduct v (upperHalfPlaneGram τ *ᵥ v) =
      ‖(v 0 : ℂ) + (v 1 : ℂ) * (τ : ℂ)‖ ^ 2 := by
  rw [dotProduct, Fin.sum_univ_two]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, upperHalfPlaneGram_apply_zero_zero,
    upperHalfPlaneGram_apply_zero_one, upperHalfPlaneGram_apply_one_zero,
    upperHalfPlaneGram_apply_one_one, Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
    Complex.add_im, Complex.mul_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  ring

/-- `upperHalfPlaneGram τ` is symmetric positive definite for every $\tau \in \mathbb{H}$. -/
theorem upperHalfPlaneGram_posDef (τ : UpperHalfPlane) :
    (upperHalfPlaneGram τ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact upperHalfPlaneGram_transpose τ
  · rw [star_trivial, upperHalfPlaneGram_quadratic]
    refine sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hx ?_)
    have him := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      UpperHalfPlane.coe_im, zero_mul, add_zero, zero_add, Complex.zero_im] at him
    have hx1 : x 1 = 0 := (mul_eq_zero.mp him).resolve_right τ.im_ne_zero
    have hre := congrArg Complex.re h0
    simp only [hx1, Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_re,
      Complex.zero_re] at hre
    ext i
    fin_cases i <;> simp [hre, hx1]

end UpperHalfPlaneGram

end Matrix
