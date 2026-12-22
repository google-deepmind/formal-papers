/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Determinant.Pfaffian
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.LieDeriv
public import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap

import PaperLib.GroupTheory.ComplexReflectionGroup.MolienSeries
import TauCeti.Geometry.Lie.InvariantVectorField.Basic
import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# Exterior-Power Lefschetz Determinants, Fixed-Point Signs, and Cartan Localization

This module formalizes the local fixed-point signs, exterior-power Lefschetz determinant formulas,
abstract and differential-geometric Cartan equivariant calculus, Berline–Vergne algebraic
localization primitives, and tangent rotation Pfaffian weight products underlying equivariant
fixed-point and index localization:

1. **Local Lefschetz determinants and signs** (`TauCeti.localLefschetzDet`,
   `TauCeti.localLefschetzSign`): for a self-map $f : M \to M$ at a fixed point $x \in M$ on a real
   manifold, $\delta(f, x) = \det_{\mathbb{R}}(\mathrm{id}_{T_x M} - df_x) \in \mathbb{R}$ and its
   sign $\varepsilon(f, x) \in \{-1, 0, 1\}$. On finite-dimensional models, a differentiable fixed
   point is nondegenerate if and only if $\delta(f, x) \neq 0$, equivalently
   $\varepsilon(f, x)^2 = 1$. On the unit circle $S^1 \subset \mathbb{C}$, inversion
   $z \mapsto z^{-1}$ has nondegenerate fixed points at $1$ and $-1$ with local Lefschetz
   determinant $2$ and sign $1$, whereas $\mathrm{id}_{S^1}$ fixes every point degenerately with
   local Lefschetz determinant $0$.
2. **Alternating exterior-power traces and holomorphic positivity**: over any commutative ring $R$
   and finite free $R$-module $V$, $\sum_{k=0}^{\mathrm{finrank}_R V} (-1)^k
   \mathrm{tr}_R(\bigwedge^k T) = \det_R(\mathrm{id}_V - T)$, and likewise for the dual transpose
   $T^* : V^* \to V^*$. For any $\mathbb{C}$-linear endomorphism $B : W \to W$, restriction of
   scalars to $\mathbb{R}$ satisfies $\det_{\mathbb{R}}(\mathrm{id}_W - B_{\mathbb{R}}) =
   |\det_{\mathbb{C}}(\mathrm{id}_W - B)|^2 \ge 0$, which is strictly positive in finite dimensions
   if and only if $\ker(\mathrm{id}_W - B) = \{0\}$.
3. **Cartan curvature, equivariant moment-map closure, Berline–Vergne primitive, and rotation
   Pfaffians**:
   - for $R$-linear endomorphisms $d, \iota : A \to A$ with $d^2 = 0$ and $\iota^2 = 0$, the
     Cartan equivariant differential $d_\iota = d - \iota$ satisfies $d_\iota^2 = -\mathcal{L}$
     where $\mathcal{L} = d \circ \iota + \iota \circ d$, commutes with $\mathcal{L}$, restricts to
     a square-zero differential on $\ker \mathcal{L}$, and annihilates moment cocycles
     $\alpha + \mu$ ($d\alpha = 0$, $\iota\alpha = d\mu$, $\iota\mu = 0$);
   - on a smooth manifold $M$ with a closed smooth $2$-form $\sigma$ and a moment map
     $\mu : M \to \mathfrak{g}^*$ of an infinitesimal Lie-algebra action $a$, the equivariant pair
     $(\sigma, \mu^Z)$ satisfies $d\sigma = 0$, $d\mu^Z - \iota_{Z_M}\sigma = 0$, and
     $\mathcal{L}_{Z_M}\sigma = 0$;
   - for any unit $c \in R^\times$ and elements $\theta, \eta \in B$ of a commutative $R$-algebra,
     the truncated Berline–Vergne primitive $\Pi_{K, c}(\theta, \eta) = -\sum_{r=0}^{K-1}
     (c^{-1})^{r+1} \eta^r \theta$ satisfies $(c \cdot 1_B - \eta)\Pi_{K, c}(\theta, \eta) =
     -\theta + (c^{-1})^K \eta^K \theta$ and $D(\Pi_{K, c}(\theta, \eta)) = 1_B - (c^{-1})^K \eta^K$
     under $D(\eta^r \theta) = \eta^{r+1} - c \cdot \eta^r$;
   - the $2m \times 2m$ block-diagonal rotation matrix `TauCeti.rotationSkewMatrix w` is
     alternating with Pfaffian $\prod_{j=0}^{m-1} w_j$ and determinant $\prod_{j=0}^{m-1} w_j^2$.

## Main declarations

* `TauCeti.localLefschetzDet`, `TauCeti.localLefschetzSign`,
  `TauCeti.isNondegenerateFixedPt_iff_localLefschetzDet_ne_zero`,
  `TauCeti.isNondegenerateFixedPt_iff_localLefschetzSign_sq_eq_one`,
  `TauCeti.isNondegenerateFixedPt_circle_inv_one`,
  `TauCeti.isNondegenerateFixedPt_circle_inv_neg_one`,
  `TauCeti.not_isNondegenerateFixedPt_circle_id`.
* `TauCeti.alternating_sum_trace_exteriorPower_map`,
  `TauCeti.alternating_sum_trace_exteriorPower_dualMap`,
  `TauCeti.det_id_sub_restrictScalars_real`,
  `TauCeti.det_id_sub_restrictScalars_real_nonneg`,
  `TauCeti.det_id_sub_restrictScalars_real_pos_iff`.
* `TauCeti.cartanLieOperator`, `TauCeti.cartanEquivariantDiff`, `TauCeti.cartanInvariantDiff`,
  `TauCeti.cartanEquivariantDiff_comp_self`, `TauCeti.cartanInvariantDiff_comp_self`,
  `TauCeti.cartanEquivariantDiff_and_mem_ker_cartanLieOperator_of_moment`,
  `TauCeti.SmoothTwoForm.IsMomentMap.mextDeriv_sub_interior_eq_zero`,
  `TauCeti.SmoothTwoForm.IsMomentMap.mlieDerivForm_eq_zero`,
  `TauCeti.SmoothTwoForm.IsMomentMap.cartan_closure`.
* `TauCeti.berlineVergnePrimitive`, `TauCeti.mul_berlineVergnePrimitive`,
  `TauCeti.map_berlineVergnePrimitive`, `TauCeti.map_berlineVergnePrimitive_of_pow_eq_zero`.
* `TauCeti.rotationSkewBlock`, `TauCeti.rotationSkewMatrix`,
  `TauCeti.isAlternating_rotationSkewMatrix`, `TauCeti.pfaffian_rotationSkewMatrix`,
  `TauCeti.det_rotationSkewMatrix`.
-/

@[expose] public section

open scoped Manifold ContDiff

namespace TauCeti

/-! ### 1. Local Lefschetz determinants and fixed-point signs -/

section LocalLefschetz

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]

/-- The **local Lefschetz determinant**
$\delta(f, x) = \det_{\mathbb{R}}(\mathrm{id}_{T_x M} - df_x)$ of a map $f : M \to M$ at a fixed
point $x : \{x // f\,x = x\}$. -/
noncomputable def localLefschetzDet (f : M → M) (x : {x // f x = x}) : ℝ :=
  LinearMap.det (LinearMap.id - fixedPointDerivative I f x)

/-- Definitional unfolding of `TauCeti.localLefschetzDet`. -/
theorem localLefschetzDet_def (f : M → M) (x : {x // f x = x}) :
    localLefschetzDet I f x = LinearMap.det (LinearMap.id - fixedPointDerivative I f x) :=
  rfl

/-- The **local Lefschetz sign** $\varepsilon(f, x) \in \{-1, 0, 1\} \subset \mathbb{Z}$ of $f$ at a
fixed point $x$, equal to $1$ when $\delta(f, x) > 0$, $-1$ when $\delta(f, x) < 0$, and $0$ when
$\delta(f, x) = 0$. -/
noncomputable def localLefschetzSign (f : M → M) (x : {x // f x = x}) : ℤ :=
  if 0 < localLefschetzDet I f x then 1
  else if localLefschetzDet I f x < 0 then -1
  else 0

/-- Definitional unfolding of `TauCeti.localLefschetzSign`. -/
theorem localLefschetzSign_def (f : M → M) (x : {x // f x = x}) :
    localLefschetzSign I f x =
      if 0 < localLefschetzDet I f x then 1
      else if localLefschetzDet I f x < 0 then -1
      else 0 :=
  rfl

variable {I} {f : M → M} {x : {x // f x = x}}

/-- When the local Lefschetz determinant is strictly positive, the local Lefschetz sign equals
$1$. -/
@[simp, grind =]
theorem localLefschetzSign_of_pos (h : 0 < localLefschetzDet I f x) :
    localLefschetzSign I f x = 1 := by
  simp [localLefschetzSign_def, h]

/-- When the local Lefschetz determinant is strictly negative, the local Lefschetz sign equals
$-1$. -/
@[simp, grind =]
theorem localLefschetzSign_of_neg (h : localLefschetzDet I f x < 0) :
    localLefschetzSign I f x = -1 := by
  simp [localLefschetzSign_def, h, not_lt_of_gt h]

/-- When the local Lefschetz determinant vanishes, the local Lefschetz sign equals $0$. -/
@[simp, grind =]
theorem localLefschetzSign_of_eq_zero (h : localLefschetzDet I f x = 0) :
    localLefschetzSign I f x = 0 := by
  simp [localLefschetzSign_def, h]

/-- The local Lefschetz determinant is nonzero if and only if the local Lefschetz sign is $1$ or
$-1$. -/
theorem localLefschetzDet_ne_zero_iff_sign_eq_one_or_neg_one :
    localLefschetzDet I f x ≠ 0 ↔
      localLefschetzSign I f x = 1 ∨ localLefschetzSign I f x = -1 := by
  rcases lt_trichotomy (localLefschetzDet I f x) 0 with hneg | hzero | hpos
  · simp [ne_of_lt hneg, localLefschetzSign_of_neg hneg]
  · simp [hzero]
  · simp [ne_of_gt hpos, localLefschetzSign_of_pos hpos]

/-- The local Lefschetz determinant is nonzero if and only if the square of the local Lefschetz sign
equals $1$. -/
theorem localLefschetzDet_ne_zero_iff_sign_sq_eq_one :
    localLefschetzDet I f x ≠ 0 ↔ localLefschetzSign I f x ^ 2 = 1 := by
  rcases lt_trichotomy (localLefschetzDet I f x) 0 with hneg | hzero | hpos
  · simp [ne_of_lt hneg, localLefschetzSign_of_neg hneg]
  · simp [hzero]
  · simp [ne_of_gt hpos, localLefschetzSign_of_pos hpos]

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- On a manifold modelled on a finite-dimensional real normed space $E$, a fixed point $x$ at which
$f$ is differentiable is nondegenerate if and only if $\delta(f, x) \neq 0$. -/
theorem isNondegenerateFixedPt_iff_localLefschetzDet_ne_zero
    (x : {x // f x = x}) (hf : MDifferentiableAt I I f x.val) :
    IsNondegenerateFixedPt I f x.val ↔ localLefschetzDet I f x ≠ 0 :=
  isNondegenerateFixedPt_iff_det_id_sub_ne_zero x hf

/-- On a manifold modelled on a finite-dimensional real normed space $E$, a differentiable fixed
point $x$ is nondegenerate if and only if $\varepsilon(f, x) \in \{1, -1\}$. -/
theorem isNondegenerateFixedPt_iff_localLefschetzSign_eq_one_or_neg_one
    (x : {x // f x = x}) (hf : MDifferentiableAt I I f x.val) :
    IsNondegenerateFixedPt I f x.val ↔
      localLefschetzSign I f x = 1 ∨ localLefschetzSign I f x = -1 :=
  (isNondegenerateFixedPt_iff_localLefschetzDet_ne_zero x hf).trans
    localLefschetzDet_ne_zero_iff_sign_eq_one_or_neg_one

/-- On a manifold modelled on a finite-dimensional real normed space $E$, a differentiable fixed
point $x$ is nondegenerate if and only if $\varepsilon(f, x)^2 = 1$. -/
theorem isNondegenerateFixedPt_iff_localLefschetzSign_sq_eq_one
    (x : {x // f x = x}) (hf : MDifferentiableAt I I f x.val) :
    IsNondegenerateFixedPt I f x.val ↔ localLefschetzSign I f x ^ 2 = 1 :=
  (isNondegenerateFixedPt_iff_localLefschetzDet_ne_zero x hf).trans
    localLefschetzDet_ne_zero_iff_sign_sq_eq_one

end FiniteDimensional

end LocalLefschetz

/-! ### 2. Domain-authentic fixed-point witnesses on `Circle` -/

section CircleWitnesses

attribute [local instance] finrank_real_complex_fact'

/-- Group inversion on `Circle` fixes $-1 \in S^1$. -/
theorem isFixedPt_circle_inv_neg_one :
    Function.IsFixedPt (Inv.inv : Circle → Circle) (-1 : Circle) := by
  ext
  simp

private lemma mfderiv_circle_inv_of_isFixedPt {g : Circle}
    (hg : Function.IsFixedPt (Inv.inv : Circle → Circle) g) (v : TangentSpace (𝓡 1) g) :
    mfderiv (𝓡 1) (𝓡 1) (Inv.inv : Circle → Circle) g v = -v := by
  let L : Circle → Circle := (g * ·)
  have hgg : g * g = 1 := by nth_rw 2 [← hg]; exact mul_inv_cancel g
  have hL1 : L 1 = g := mul_one g
  have hLL : L ∘ L = id := funext fun z ↦ by
    change g * (g * z) = z
    rw [← mul_assoc, hgg, one_mul]
  have hcomm : (Inv.inv : Circle → Circle) ∘ L = L ∘ Inv.inv := funext fun z ↦ by
    change (g * z)⁻¹ = g * z⁻¹
    rw [mul_inv, hg]
  have hdL : ∀ z, MDifferentiableAt (𝓡 1) (𝓡 1) L z :=
    fun z ↦ (contMDiff_mul_left (I := 𝓡 1) (G := Circle) (n := 1)).mdifferentiableAt one_ne_zero
  have hdinv : ∀ z, MDifferentiableAt (𝓡 1) (𝓡 1) (Inv.inv : Circle → Circle) z :=
    fun z ↦ (contMDiff_inv (𝓡 1) 1 (G := Circle)).mdifferentiableAt one_ne_zero
  obtain ⟨u, rfl⟩ : ∃ u : TangentSpace (𝓡 1) (1 : Circle), mfderiv (𝓡 1) (𝓡 1) L 1 u = v := by
    refine ⟨mfderiv (𝓡 1) (𝓡 1) L g v, ?_⟩
    have hc := mfderiv_comp_apply_of_eq g (hdL 1) (hdL g) hgg v
    rw [hLL, mfderiv_id, ContinuousLinearMap.id_apply] at hc
    exact hc.symm
  have hc1 := mfderiv_comp_apply_of_eq (1 : Circle) (hdinv g) (hdL 1) hL1 u
  have hc2 := mfderiv_comp_apply_of_eq (1 : Circle) (hdL 1) (hdinv 1) inv_one u
  have hinv1 : mfderiv (𝓡 1) (𝓡 1) (Inv.inv : Circle → Circle) 1 u = -u :=
    GroupLieAlgebra.mfderiv_inv_one_apply (I := 𝓡 1) (G := Circle) u
  have hmid :
      (mfderiv (𝓡 1) (𝓡 1) ((Inv.inv : Circle → Circle) ∘ L) 1 u : EuclideanSpace ℝ (Fin 1)) =
        (mfderiv (𝓡 1) (𝓡 1) (L ∘ (Inv.inv : Circle → Circle)) 1 u : EuclideanSpace ℝ (Fin 1)) := by
    rw [hcomm]
  have hc1' :
      (mfderiv (𝓡 1) (𝓡 1) ((Inv.inv : Circle → Circle) ∘ L) 1 u : EuclideanSpace ℝ (Fin 1)) =
        (mfderiv (𝓡 1) (𝓡 1) (Inv.inv : Circle → Circle) g (mfderiv (𝓡 1) (𝓡 1) L 1 u) :
          EuclideanSpace ℝ (Fin 1)) := hc1
  have hc2' :
      (mfderiv (𝓡 1) (𝓡 1) (L ∘ (Inv.inv : Circle → Circle)) 1 u : EuclideanSpace ℝ (Fin 1)) =
        -(mfderiv (𝓡 1) (𝓡 1) L 1 u : EuclideanSpace ℝ (Fin 1)) := by
    change _ = -(mfderiv (𝓡 1) (𝓡 1) L 1 u)
    rw [hc2, hinv1, map_neg]
  exact hc1'.symm.trans (hmid.trans hc2')

private lemma localLefschetzDet_circle_inv_of_isFixedPt
    (g : {z : Circle // (Inv.inv : Circle → Circle) z = z}) :
    localLefschetzDet (𝓡 1) (Inv.inv : Circle → Circle) g = 2 := by
  have hfpd : fixedPointDerivative (𝓡 1) (Inv.inv : Circle → Circle) g = -LinearMap.id := by
    ext v
    rw [fixedPointDerivative_apply, mfderiv_circle_inv_of_isFixedPt g.property, LinearMap.neg_apply,
      LinearMap.id_apply]
  have h2 : (LinearMap.id - (-LinearMap.id) :
      TangentSpace (𝓡 1) g.val →ₗ[ℝ] TangentSpace (𝓡 1) g.val) = (2 : ℝ) • LinearMap.id := by
    ext v
    simp [two_smul]
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 1) g.val) = 1 :=
    finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)
  rw [localLefschetzDet_def, hfpd, h2, LinearMap.det_smul, LinearMap.det_id, hdim, pow_one,
    mul_one]

/-- At $(1 : \mathrm{Circle})$, group inversion has local Lefschetz determinant $2$. -/
@[simp]
theorem localLefschetzDet_circle_inv_one :
    localLefschetzDet (𝓡 1) (Inv.inv : Circle → Circle) ⟨1, inv_one⟩ = 2 :=
  localLefschetzDet_circle_inv_of_isFixedPt ⟨1, inv_one⟩

/-- At $(-1 : \mathrm{Circle})$, group inversion has local Lefschetz determinant $2$. -/
@[simp]
theorem localLefschetzDet_circle_inv_neg_one :
    localLefschetzDet (𝓡 1) (Inv.inv : Circle → Circle) ⟨-1, isFixedPt_circle_inv_neg_one⟩ = 2 :=
  localLefschetzDet_circle_inv_of_isFixedPt ⟨-1, isFixedPt_circle_inv_neg_one⟩

/-- At $(1 : \mathrm{Circle})$, group inversion has local Lefschetz sign $1$. -/
theorem localLefschetzSign_circle_inv_one :
    localLefschetzSign (𝓡 1) (Inv.inv : Circle → Circle) ⟨1, inv_one⟩ = 1 :=
  localLefschetzSign_of_pos (by rw [localLefschetzDet_circle_inv_one]; norm_num)

/-- At $(-1 : \mathrm{Circle})$, group inversion has local Lefschetz sign $1$. -/
theorem localLefschetzSign_circle_inv_neg_one :
    localLefschetzSign (𝓡 1) (Inv.inv : Circle → Circle) ⟨-1, isFixedPt_circle_inv_neg_one⟩ = 1 :=
  localLefschetzSign_of_pos (by rw [localLefschetzDet_circle_inv_neg_one]; norm_num)

/-- Positive manifold fixed-point witness: $(1 : \mathrm{Circle})$ is a nondegenerate fixed point of
inversion $z \mapsto z^{-1}$ on `Circle`. -/
theorem isNondegenerateFixedPt_circle_inv_one :
    IsNondegenerateFixedPt (𝓡 1) (Inv.inv : Circle → Circle) (1 : Circle) := by
  rw [isNondegenerateFixedPt_iff_localLefschetzDet_ne_zero ⟨1, inv_one⟩
    ((contMDiff_inv (𝓡 1) 1 (G := Circle)).mdifferentiableAt one_ne_zero),
    localLefschetzDet_circle_inv_one]
  exact two_ne_zero

/-- Positive manifold fixed-point witness: $(-1 : \mathrm{Circle})$ is a nondegenerate fixed point
of inversion $z \mapsto z^{-1}$ on `Circle`. -/
theorem isNondegenerateFixedPt_circle_inv_neg_one :
    IsNondegenerateFixedPt (𝓡 1) (Inv.inv : Circle → Circle) (-1 : Circle) := by
  rw [isNondegenerateFixedPt_iff_localLefschetzDet_ne_zero ⟨-1, isFixedPt_circle_inv_neg_one⟩
    ((contMDiff_inv (𝓡 1) 1 (G := Circle)).mdifferentiableAt one_ne_zero),
    localLefschetzDet_circle_inv_neg_one]
  exact two_ne_zero

/-- The identity map on `Circle` has local Lefschetz determinant $0$ at every point $z \in S^1$. -/
@[simp]
theorem localLefschetzDet_circle_id (z : Circle) :
    localLefschetzDet (𝓡 1) (id : Circle → Circle) ⟨z, rfl⟩ = 0 := by
  have hfpd : fixedPointDerivative (𝓡 1) (id : Circle → Circle) ⟨z, rfl⟩ = LinearMap.id := by
    ext v
    rw [fixedPointDerivative_apply, mfderiv_id, ContinuousLinearMap.id_apply, LinearMap.id_apply]
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 1) z) = 1 :=
    finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)
  have h0 : (0 : TangentSpace (𝓡 1) z →ₗ[ℝ] TangentSpace (𝓡 1) z) = (0 : ℝ) • LinearMap.id := by
    ext v
    simp
  rw [localLefschetzDet_def, hfpd, sub_self, h0, LinearMap.det_smul, LinearMap.det_id, hdim,
    zero_pow one_ne_zero, zero_mul]

/-- The identity map on `Circle` has local Lefschetz sign $0$ at every point $z \in S^1$. -/
theorem localLefschetzSign_circle_id (z : Circle) :
    localLefschetzSign (𝓡 1) (id : Circle → Circle) ⟨z, rfl⟩ = 0 :=
  localLefschetzSign_of_eq_zero (localLefschetzDet_circle_id z)

/-- Negative manifold fixed-point witness: every point $z \in S^1$ is a degenerate fixed point of
`id : Circle → Circle`. -/
theorem not_isNondegenerateFixedPt_circle_id (z : Circle) :
    ¬ IsNondegenerateFixedPt (𝓡 1) (id : Circle → Circle) z := by
  rw [isNondegenerateFixedPt_iff_localLefschetzDet_ne_zero ⟨z, rfl⟩ mdifferentiableAt_id,
    localLefschetzDet_circle_id]
  exact not_not.mpr rfl

end CircleWitnesses

/-! ### 3. Alternating exterior-power traces and holomorphic determinant positivity -/

section ExteriorTracesAndHolomorphic

/-- **Alternating exterior-power trace formula.** Over any commutative ring $R$ and finite free
$R$-module $V$, $\sum_{k=0}^{\mathrm{finrank}_R V} (-1)^k \mathrm{tr}_R(\bigwedge^k T) =
\det_R(\mathrm{id}_V - T)$. -/
theorem alternating_sum_trace_exteriorPower_map {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] [Module.Free R V] [Module.Finite R V] (T : V →ₗ[R] V) :
    ∑ k ∈ Finset.range (Module.finrank R V + 1),
      (-1 : R) ^ k * LinearMap.trace R (⋀[R]^k V) (exteriorPower.map k T) =
      LinearMap.det (LinearMap.id - T) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using
    ComplexReflectionGroup.sum_pow_mul_trace_exteriorPower_map_finrank T (-1 : R)

/-- **Dual alternating exterior-power trace formula.** Over any commutative ring $R$ and finite free
$R$-module $V$, the alternating sum of traces on exterior powers of $V^*$ of the dual transpose
$T^* : V^* \to V^*$ equals $\det_R(\mathrm{id}_V - T)$. -/
theorem alternating_sum_trace_exteriorPower_dualMap {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] [Module.Free R V] [Module.Finite R V] (T : V →ₗ[R] V) :
    ∑ k ∈ Finset.range (Module.finrank R V + 1),
      (-1 : R) ^ k * LinearMap.trace R (⋀[R]^k (Module.Dual R V))
        (exteriorPower.map k (Module.Dual.transpose T)) =
      LinearMap.det (LinearMap.id - T) := by
  have : Fintype (Module.Free.ChooseBasisIndex R V) := Module.Free.ChooseBasisIndex.fintype R V
  have hfin : Module.finrank R V = Module.finrank R (Module.Dual R V) :=
    (Module.Free.chooseBasis R V).toDualEquiv.finrank_eq
  have hsub : LinearMap.id - Module.Dual.transpose (R := R) T = (LinearMap.id - T).dualMap := by
    rw [LinearMap.dualMap_def, map_sub, ← LinearMap.dualMap_def LinearMap.id, LinearMap.dualMap_id]
  rw [hfin, alternating_sum_trace_exteriorPower_map (Module.Dual.transpose (R := R) T), hsub,
    LinearMap.det_dualMap]

/-- **Holomorphic Lefschetz determinant norm-square identity.** For any $\mathbb{C}$-linear
endomorphism $B : W \to W$, restricting scalars to $\mathbb{R}$ satisfies
$\det_{\mathbb{R}}(\mathrm{id}_W - B_{\mathbb{R}}) = |\det_{\mathbb{C}}(\mathrm{id}_W - B)|^2$. -/
theorem det_id_sub_restrictScalars_real {W : Type*} [AddCommGroup W] [Module ℂ W]
    (B : W →ₗ[ℂ] W) :
    LinearMap.det ((LinearMap.id : W →ₗ[ℝ] W) - B.restrictScalars ℝ) =
      Complex.normSq (LinearMap.det (LinearMap.id - B)) :=
  LinearMap.det_restrictScalars_eq_normSq (LinearMap.id - B)

/-- For any $\mathbb{C}$-linear endomorphism $B : W \to W$, the real Lefschetz determinant
$\det_{\mathbb{R}}(\mathrm{id}_W - B_{\mathbb{R}})$ is nonnegative. -/
theorem det_id_sub_restrictScalars_real_nonneg {W : Type*} [AddCommGroup W] [Module ℂ W]
    (B : W →ₗ[ℂ] W) :
    0 ≤ LinearMap.det ((LinearMap.id : W →ₗ[ℝ] W) - B.restrictScalars ℝ) :=
  LinearMap.det_restrictScalars_nonneg (LinearMap.id - B)

/-- **Holomorphic Lefschetz positivity criterion.** On a finite-dimensional $\mathbb{C}$-vector
space $W$, $\det_{\mathbb{R}}(\mathrm{id}_W - B_{\mathbb{R}}) > 0$ if and only if $1$ is not an
eigenvalue of $B$ ($\ker(\mathrm{id}_W - B) = \bot$). -/
theorem det_id_sub_restrictScalars_real_pos_iff {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (B : W →ₗ[ℂ] W) :
    0 < LinearMap.det ((LinearMap.id : W →ₗ[ℝ] W) - B.restrictScalars ℝ) ↔
      LinearMap.ker (LinearMap.id - B) = ⊥ := by
  rw [det_id_sub_restrictScalars_real, Complex.normSq_pos, Ne, LinearMap.det_eq_zero_iff_ker_ne_bot,
    not_not]

end ExteriorTracesAndHolomorphic

/-! ### 4. Abstract Cartan equivariant differential and smooth moment-map closure -/

section CartanAlgebra

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- The **Cartan Lie operator** $\mathcal{L} = d \circ \iota + \iota \circ d \in \mathrm{End}_R(A)$
associated to two $R$-linear endomorphisms $d, \iota : A \to A$. -/
def cartanLieOperator (d ι : A →ₗ[R] A) : A →ₗ[R] A :=
  d.comp ι + ι.comp d

/-- Definitional unfolding of `TauCeti.cartanLieOperator`. -/
theorem cartanLieOperator_def (d ι : A →ₗ[R] A) :
    cartanLieOperator d ι = d.comp ι + ι.comp d :=
  rfl

/-- Pointwise action of `TauCeti.cartanLieOperator`. -/
@[simp, grind =]
theorem cartanLieOperator_apply (d ι : A →ₗ[R] A) (x : A) :
    cartanLieOperator d ι x = d (ι x) + ι (d x) :=
  rfl

/-- The **Cartan equivariant differential** $d_\iota = d - \iota \in \mathrm{End}_R(A)$ associated
to two $R$-linear endomorphisms $d, \iota : A \to A$. -/
def cartanEquivariantDiff (d ι : A →ₗ[R] A) : A →ₗ[R] A :=
  d - ι

/-- Definitional unfolding of `TauCeti.cartanEquivariantDiff`. -/
theorem cartanEquivariantDiff_def (d ι : A →ₗ[R] A) :
    cartanEquivariantDiff d ι = d - ι :=
  rfl

/-- Pointwise action of `TauCeti.cartanEquivariantDiff`. -/
@[simp, grind =]
theorem cartanEquivariantDiff_apply (d ι : A →ₗ[R] A) (x : A) :
    cartanEquivariantDiff d ι x = d x - ι x :=
  rfl

/-- **Cartan curvature identity**: when $d^2 = 0$ and $\iota^2 = 0$, the Cartan equivariant
differential satisfies $d_\iota^2 = -\mathcal{L}$. -/
theorem cartanEquivariantDiff_comp_self {d ι : A →ₗ[R] A}
    (hd : d.comp d = 0) (hι : ι.comp ι = 0) :
    (cartanEquivariantDiff d ι).comp (cartanEquivariantDiff d ι) = -cartanLieOperator d ι := by
  ext x
  have hdx : d (d x) = 0 := LinearMap.congr_fun hd x
  have hιx : ι (ι x) = 0 := LinearMap.congr_fun hι x
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, cartanEquivariantDiff_apply,
    cartanLieOperator_apply, map_sub, hdx, hιx]
  abel

/-- When $d^2 = 0$, $d$ commutes with the Cartan Lie operator $\mathcal{L} = d \circ \iota +
\iota \circ d$. -/
theorem comp_cartanLieOperator_comm_left {d ι : A →ₗ[R] A} (hd : d.comp d = 0) :
    d.comp (cartanLieOperator d ι) = (cartanLieOperator d ι).comp d := by
  ext x
  have hd1 : d (d (ι x)) = 0 := LinearMap.congr_fun hd (ι x)
  have hd2 : d (d x) = 0 := LinearMap.congr_fun hd x
  simp [hd1, hd2]

/-- When $\iota^2 = 0$, $\iota$ commutes with the Cartan Lie operator $\mathcal{L} = d \circ \iota +
\iota \circ d$. -/
theorem comp_cartanLieOperator_comm_right {d ι : A →ₗ[R] A} (hι : ι.comp ι = 0) :
    ι.comp (cartanLieOperator d ι) = (cartanLieOperator d ι).comp ι := by
  ext x
  have hι1 : ι (ι (d x)) = 0 := LinearMap.congr_fun hι (d x)
  have hι2 : ι (ι x) = 0 := LinearMap.congr_fun hι x
  simp [hι1, hι2]

/-- When $d^2 = 0$ and $\iota^2 = 0$, the Cartan equivariant differential $d_\iota = d - \iota$
commutes with the Cartan Lie operator $\mathcal{L}$. -/
theorem cartanEquivariantDiff_comp_cartanLieOperator {d ι : A →ₗ[R] A}
    (hd : d.comp d = 0) (hι : ι.comp ι = 0) :
    (cartanEquivariantDiff d ι).comp (cartanLieOperator d ι) =
      (cartanLieOperator d ι).comp (cartanEquivariantDiff d ι) := by
  rw [cartanEquivariantDiff_def, LinearMap.sub_comp, LinearMap.comp_sub,
    comp_cartanLieOperator_comm_left hd, comp_cartanLieOperator_comm_right hι]

/-- Restriction of the Cartan equivariant differential $d_\iota$ to the $\mathcal{L}$-invariant
submodule $\ker \mathcal{L} \subseteq A$ when $d^2 = 0$ and $\iota^2 = 0$. -/
def cartanInvariantDiff {d ι : A →ₗ[R] A} (hd : d.comp d = 0) (hι : ι.comp ι = 0) :
    LinearMap.ker (cartanLieOperator d ι) →ₗ[R] LinearMap.ker (cartanLieOperator d ι) :=
  (cartanEquivariantDiff d ι).restrict fun x hx ↦ by
    rw [LinearMap.mem_ker] at hx ⊢
    have hcomm := LinearMap.congr_fun (cartanEquivariantDiff_comp_cartanLieOperator hd hι) x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hx, map_zero] at hcomm
    exact hcomm.symm

@[simp, grind =]
theorem coe_cartanInvariantDiff_apply {d ι : A →ₗ[R] A}
    (hd : d.comp d = 0) (hι : ι.comp ι = 0) (x : LinearMap.ker (cartanLieOperator d ι)) :
    (cartanInvariantDiff hd hι x : A) = d x.val - ι x.val :=
  rfl

/-- On the $\mathcal{L}$-invariant submodule $\ker \mathcal{L}$, the restricted Cartan equivariant
differential squares to zero: $(d_\iota|_{\ker \mathcal{L}})^2 = 0$. -/
@[simp]
theorem cartanInvariantDiff_comp_self {d ι : A →ₗ[R] A}
    (hd : d.comp d = 0) (hι : ι.comp ι = 0) :
    (cartanInvariantDiff hd hι).comp (cartanInvariantDiff hd hι) = 0 := by
  ext ⟨x, hx⟩
  simp only [LinearMap.comp_apply, coe_cartanInvariantDiff_apply, ← cartanEquivariantDiff_apply,
    LinearMap.zero_apply, ZeroMemClass.coe_zero]
  have hsq := LinearMap.congr_fun (cartanEquivariantDiff_comp_self hd hι) x
  rw [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.mem_ker.mp hx, neg_zero] at hsq
  exact hsq

/-- **Algebraic moment-map cocycle relation**: if $d\alpha = 0$, $\iota\alpha = d\mu$, and
$\iota\mu = 0$, then $d_\iota(\alpha + \mu) = 0$. -/
theorem cartanEquivariantDiff_add_eq_zero_of_moment (d ι : A →ₗ[R] A) {α μ : A}
    (hdα : d α = 0) (hια : ι α = d μ) (hιμ : ι μ = 0) :
    cartanEquivariantDiff d ι (α + μ) = 0 := by
  rw [cartanEquivariantDiff_apply, map_add, map_add, hdα, hια, hιμ, zero_add, add_zero, sub_self]

/-- When $d^2 = 0$ and $\iota^2 = 0$, any pair $(\alpha, \mu)$ satisfying $d\alpha = 0$,
$\iota\alpha = d\mu$, and $\iota\mu = 0$ defines an $\mathcal{L}$-invariant Cartan cocycle:
$d_\iota(\alpha + \mu) = 0$ and $\alpha + \mu \in \ker \mathcal{L}$. -/
theorem cartanEquivariantDiff_and_mem_ker_cartanLieOperator_of_moment {d ι : A →ₗ[R] A}
    (hd : d.comp d = 0) (hι : ι.comp ι = 0) {α μ : A}
    (hdα : d α = 0) (hια : ι α = d μ) (hιμ : ι μ = 0) :
    cartanEquivariantDiff d ι (α + μ) = 0 ∧ α + μ ∈ LinearMap.ker (cartanLieOperator d ι) := by
  have hdiff := cartanEquivariantDiff_add_eq_zero_of_moment d ι hdα hια hιμ
  refine ⟨hdiff, LinearMap.mem_ker.mpr ?_⟩
  have hsq := LinearMap.congr_fun (cartanEquivariantDiff_comp_self hd hι) (α + μ)
  rw [LinearMap.comp_apply, hdiff, map_zero, LinearMap.neg_apply] at hsq
  exact neg_eq_zero.mp hsq.symm

end CartanAlgebra

namespace SmoothTwoForm

section MomentCartanClosure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
  {σ : SmoothTwoForm I M} {a : InfinitesimalAction 𝔤 I M} {μ : M → Module.Dual ℝ 𝔤}

/-- **Equivariant Cartan moment-map relation** in degree $1$: for a moment map
$\mu : M \to \mathfrak{g}^*$ of an infinitesimal action $a$ with respect to $\sigma$,
$d\mu^Z - \iota_{Z_M}\sigma = 0$ for every $Z \in \mathfrak{g}$. -/
theorem IsMomentMap.mextDeriv_sub_interior_eq_zero (hμ : σ.IsMomentMap a μ) (Z : 𝔤) :
    mextDeriv (RoughForm.ofFunction I (fun x ↦ μ x Z)) - RoughForm.interior (a Z) σ.val = 0 :=
  sub_eq_zero.mpr (isHamiltonianVectorField_iff_interior_eq.mp (hμ.isHamiltonianVectorField Z)).symm

/-- **Lie-derivative invariance of a closed two-form admitting a moment map**: if $\sigma$ is closed
and $\mu$ is a moment map of $a$ for $\sigma$, then $\mathcal{L}_{Z_M}\sigma = 0$ for every
$Z \in \mathfrak{g}$. -/
theorem IsMomentMap.mlieDerivForm_eq_zero (hσ : σ.IsClosed) (hμ : σ.IsMomentMap a μ) (Z : 𝔤) :
    mlieDerivForm (a Z) σ.val = 0 := by
  have hV : MDifferentiable I I.tangent (fun y ↦ (a Z y : TangentBundle I M)) :=
    (a.contMDiff Z).mdifferentiable (by simp)
  rw [SmoothForm.mlieDerivForm_eq_mextDeriv_interior hV hσ,
    isHamiltonianVectorField_iff_interior_eq.mp (hμ.isHamiltonianVectorField Z),
    mextDeriv_mextDeriv_ofFunction ((hμ.contMDiff Z).of_le (by simp))]

/-- **Smooth moment-map Cartan closure**: for a closed smooth $2$-form $\sigma$ and a moment map
$\mu$ of an infinitesimal Lie-algebra action $a$, the equivariant pair $(\sigma, \mu^Z)$ satisfies
$d\sigma = 0$, $d\mu^Z - \iota_{Z_M}\sigma = 0$, and $\mathcal{L}_{Z_M}\sigma = 0$ for every
$Z \in \mathfrak{g}$. -/
theorem IsMomentMap.cartan_closure (hσ : σ.IsClosed) (hμ : σ.IsMomentMap a μ) (Z : 𝔤) :
    mextDeriv σ.val = 0 ∧
      mextDeriv (RoughForm.ofFunction I (fun x ↦ μ x Z)) - RoughForm.interior (a Z) σ.val = 0 ∧
      mlieDerivForm (a Z) σ.val = 0 :=
  ⟨(SmoothForm.isClosed_def σ).mp hσ, hμ.mextDeriv_sub_interior_eq_zero Z,
    hμ.mlieDerivForm_eq_zero hσ Z⟩

end MomentCartanClosure

end SmoothTwoForm

/-! ### 5. Berline–Vergne algebraic localization primitive -/

section BerlineVergne

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]

/-- The **truncated Berline–Vergne localization primitive**
$\Pi_{K, c}(\theta, \eta) = -\sum_{r=0}^{K-1} (c^{-1})^{r+1} \eta^r \theta \in B$ of
$(\theta, \eta)$ at an invertible scalar $c \in R^\times$ and truncation order $K$. -/
def berlineVergnePrimitive (c : Rˣ) (K : ℕ) (θ η : B) : B :=
  -∑ r ∈ Finset.range K, ((↑(c⁻¹) : R) ^ (r + 1)) • (η ^ r * θ)

/-- Definitional unfolding of `TauCeti.berlineVergnePrimitive`. -/
theorem berlineVergnePrimitive_def (c : Rˣ) (K : ℕ) (θ η : B) :
    berlineVergnePrimitive c K θ η =
      -∑ r ∈ Finset.range K, ((↑(c⁻¹) : R) ^ (r + 1)) • (η ^ r * θ) :=
  rfl

/-- At truncation order $K = 0$, `TauCeti.berlineVergnePrimitive` vanishes. -/
@[simp, grind =]
theorem berlineVergnePrimitive_zero (c : Rˣ) (θ η : B) :
    berlineVergnePrimitive c 0 θ η = 0 := by
  simp [berlineVergnePrimitive_def]

/-- **Berline–Vergne algebraic telescoping identity**: for every unit $c \in R^\times$, truncation
order $K \in \mathbb{N}$, and elements $\theta, \eta \in B$,
$(c \cdot 1_B - \eta)\,\Pi_{K, c}(\theta, \eta) = -\theta + (c^{-1})^K \eta^K \theta$. -/
theorem mul_berlineVergnePrimitive (c : Rˣ) (K : ℕ) (θ η : B) :
    (algebraMap R B c.val - η) * berlineVergnePrimitive c K θ η =
      -θ + ((↑(c⁻¹) : R) ^ K) • (η ^ K * θ) := by
  rw [berlineVergnePrimitive_def, mul_neg, Finset.mul_sum]
  have hterm : ∀ r : ℕ,
      (algebraMap R B c.val - η) * (((↑(c⁻¹) : R) ^ (r + 1)) • (η ^ r * θ)) =
        ((↑(c⁻¹) : R) ^ r) • (η ^ r * θ) - ((↑(c⁻¹) : R) ^ (r + 1)) • (η ^ (r + 1) * θ) := by
    intro r
    rw [sub_mul, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_pow, map_pow]
    have hunit : algebraMap R B c.val * algebraMap R B (↑(c⁻¹) : R) ^ (r + 1) =
        algebraMap R B (↑(c⁻¹) : R) ^ r := by
      rw [pow_succ', ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
    have h1 : algebraMap R B c.val * (algebraMap R B (↑(c⁻¹) : R) ^ (r + 1) * (η ^ r * θ)) =
        algebraMap R B (↑(c⁻¹) : R) ^ r * (η ^ r * θ) := by
      rw [← mul_assoc, hunit]
    have h2 : η * (algebraMap R B (↑(c⁻¹) : R) ^ (r + 1) * (η ^ r * θ)) =
        algebraMap R B (↑(c⁻¹) : R) ^ (r + 1) * (η ^ (r + 1) * θ) := by
      rw [pow_succ']
      ring
    rw [h1, h2]
  simp_rw [hterm]
  rw [Finset.sum_range_sub']
  simp [sub_eq_add_neg, add_comm]

/-- **Berline–Vergne differential inverse identity**: if an $R$-linear map $D : B \to B$ satisfies
$D(\eta^r \theta) = \eta^{r+1} - c \cdot \eta^r$ for all $0 \le r < K$, then
$D(\Pi_{K, c}(\theta, \eta)) = 1_B - (c^{-1})^K \eta^K$. -/
theorem map_berlineVergnePrimitive (c : Rˣ) (K : ℕ) (θ η : B) (D : B →ₗ[R] B)
    (hD : ∀ r < K, D (η ^ r * θ) = η ^ (r + 1) - (c.val : R) • η ^ r) :
    D (berlineVergnePrimitive c K θ η) = 1 - ((↑(c⁻¹) : R) ^ K) • η ^ K := by
  rw [berlineVergnePrimitive_def, map_neg, map_sum]
  have hterm : ∀ r ∈ Finset.range K,
      D (((↑(c⁻¹) : R) ^ (r + 1)) • (η ^ r * θ)) =
        ((↑(c⁻¹) : R) ^ (r + 1)) • η ^ (r + 1) - ((↑(c⁻¹) : R) ^ r) • η ^ r := by
    intro r hr
    rw [map_smul, hD r (Finset.mem_range.mp hr), smul_sub, smul_smul]
    have hunit : (↑(c⁻¹) : R) ^ (r + 1) * c.val = (↑(c⁻¹) : R) ^ r := by
      rw [pow_succ, mul_assoc, Units.inv_mul, mul_one]
    rw [hunit]
  rw [Finset.sum_congr rfl hterm,
    Finset.sum_range_sub (fun r ↦ ((↑(c⁻¹) : R) ^ r) • η ^ r) K]
  simp [sub_eq_add_neg]

/-- When $\eta^K = 0$ and $D(\eta^r \theta) = \eta^{r+1} - c \cdot \eta^r$ for all $0 \le r < K$,
the Berline–Vergne primitive satisfies $D(\Pi_{K, c}(\theta, \eta)) = 1_B$. -/
theorem map_berlineVergnePrimitive_of_pow_eq_zero (c : Rˣ) (K : ℕ) (θ η : B) (D : B →ₗ[R] B)
    (hD : ∀ r < K, D (η ^ r * θ) = η ^ (r + 1) - (c.val : R) • η ^ r) (hη : η ^ K = 0) :
    D (berlineVergnePrimitive c K θ η) = 1 := by
  rw [map_berlineVergnePrimitive c K θ η D hD, hη, smul_zero, sub_zero]

end BerlineVergne

/-! ### 6. Tangent rotation alternating matrix and Pfaffian weight product -/

section RotationPfaffian

/-- Elementary $2 \times 2$ skew-rotation block $\begin{psmallmatrix} 0 & w \\ -w & 0
\end{psmallmatrix}$ indexed on `Fin (2 * 1)`. -/
def rotationSkewBlock {R : Type*} [Neg R] [Zero R] (w : R) :
    Matrix (Fin (2 * 1)) (Fin (2 * 1)) R :=
  Matrix.of fun i j : Fin (2 * 1) ↦
    if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then w
    else if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then -w
    else 0

/-- Definitional unfolding of `TauCeti.rotationSkewBlock`. -/
theorem rotationSkewBlock_def {R : Type*} [Neg R] [Zero R] (w : R) :
    rotationSkewBlock w = Matrix.of fun i j : Fin (2 * 1) ↦
      if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then w
      else if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then -w
      else 0 :=
  rfl

@[simp, grind =]
theorem rotationSkewBlock_apply {R : Type*} [Neg R] [Zero R] (w : R) (i j : Fin (2 * 1)) :
    rotationSkewBlock w i j =
      if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then w
      else if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then -w
      else 0 :=
  rfl

/-- Standard $2m \times 2m$ block-diagonal skew-rotation generator $J_R(w)$, built recursively on
$m$ via `Matrix.blockDiagEven` from the $2 \times 2$ blocks `rotationSkewBlock (w j)`. -/
def rotationSkewMatrix {R : Type*} [Neg R] [Zero R] :
    ∀ {m : ℕ}, (Fin m → R) → Matrix (Fin (2 * m)) (Fin (2 * m)) R
  | 0, _ => 0
  | m + 1, w =>
    Matrix.reindex (finCongr (show 2 * (1 + m) = 2 * (m + 1) by omega))
      (finCongr (show 2 * (1 + m) = 2 * (m + 1) by omega))
      (Matrix.blockDiagEven (rotationSkewBlock (w 0))
        (rotationSkewMatrix (fun j : Fin m ↦ w j.succ)))

/-- Definitional zero-dimensional equation for `TauCeti.rotationSkewMatrix`. -/
@[simp, grind =]
theorem rotationSkewMatrix_zero {R : Type*} [Neg R] [Zero R] (w : Fin 0 → R) :
    rotationSkewMatrix w = 0 :=
  rfl

/-- Definitional recursive equation for `TauCeti.rotationSkewMatrix` at `m + 1`. -/
theorem rotationSkewMatrix_def {R : Type*} [Neg R] [Zero R] {m : ℕ} (w : Fin (m + 1) → R) :
    rotationSkewMatrix w =
      Matrix.reindex (finCongr (show 2 * (1 + m) = 2 * (m + 1) by omega))
        (finCongr (show 2 * (1 + m) = 2 * (m + 1) by omega))
        (Matrix.blockDiagEven (rotationSkewBlock (w 0))
          (rotationSkewMatrix (fun j : Fin m ↦ w j.succ))) :=
  rfl

/-- Every $2 \times 2$ skew-rotation block `rotationSkewBlock w` is alternating. -/
theorem isAlternating_rotationSkewBlock {R : Type*} [AddGroup R] (w : R) :
    (rotationSkewBlock w).IsAlternating := by
  rw [Matrix.isAlternating_iff]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp,
    fun i ↦ by fin_cases i <;> simp⟩

/-- For every weight tuple $w \in R^m$, the $2m \times 2m$ rotation generator `rotationSkewMatrix w`
is an alternating matrix. -/
theorem isAlternating_rotationSkewMatrix {R : Type*} [AddGroup R] :
    ∀ {m : ℕ} (w : Fin m → R), (rotationSkewMatrix w).IsAlternating
  | 0, _ => Matrix.isAlternating_zero
  | _ + 1, w =>
    ((isAlternating_rotationSkewBlock (w 0)).blockDiagEven
      (isAlternating_rotationSkewMatrix (fun j ↦ w j.succ))).reindex _

/-- **Tangent rotation Pfaffian weight product.** Over any commutative ring $R$, the Pfaffian of
the $2m \times 2m$ block-diagonal rotation matrix `rotationSkewMatrix w` equals
$\prod_{j=0}^{m-1} w_j$. -/
@[simp]
theorem pfaffian_rotationSkewMatrix {R : Type*} [CommRing R] :
    ∀ {m : ℕ} (w : Fin m → R),
      (isAlternating_rotationSkewMatrix w).pfaffian = ∏ j : Fin m, w j
  | 0, _ => by simp
  | m + 1, w => by
    rw [Fin.prod_univ_succ, ← pfaffian_rotationSkewMatrix (fun j : Fin m ↦ w j.succ)]
    have htwo : (isAlternating_rotationSkewBlock (w 0)).pfaffian = w 0 := by
      rw [Matrix.IsAlternating.pfaffian_one]
      simp
    rw [← htwo, ← Matrix.IsAlternating.pfaffian_blockDiagEven]
    exact Matrix.IsAlternating.pfaffian_eq_of_eq _ _ (Nat.add_comm m 1) fun i j ↦ by
      simp [rotationSkewMatrix_def]

/-- **Determinant of the tangent rotation matrix.** Over any commutative ring $R$,
$\det(J_R(w)) = \prod_{j=0}^{m-1} w_j^2$. -/
@[simp]
theorem det_rotationSkewMatrix {R : Type*} [CommRing R] {m : ℕ} (w : Fin m → R) :
    (rotationSkewMatrix w).det = ∏ j : Fin m, w j ^ 2 := by
  rw [← (isAlternating_rotationSkewMatrix w).pfaffian_sq_eq_det, pfaffian_rotationSkewMatrix,
    Finset.prod_pow]

end RotationPfaffian

end TauCeti
