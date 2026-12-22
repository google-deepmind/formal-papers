module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization
public import TauCeti.RingTheory.MvPolynomial.LinearSubst
public import TauCeti.RingTheory.MvPolynomial.OrderAt

import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.FieldTheory.Finite.Irreducible
import TauCeti.RingTheory.MvPolynomial.CommonZero
import TauCeti.RingTheory.TensorProduct.IsDomain

/-!
# Absolute Irreducibility, Geometric Integrality, Nonsingular Cones, and Norm Obstructions

For $f \in k[X_\sigma]$ over a field $k$, *absolute irreducibility*
(`MvPolynomial.IsAbsolutelyIrreducible`) requires irreducibility over $\overline{k}$
(`AlgebraicClosure k`). Combining descent along field extensions with tensor-product domain
persistence over algebraically closed fields (`TauCeti.isDomain_tensorProduct_of_isAlgClosed`),
absolute irreducibility is equivalent to irreducibility over *every* field extension $L / k$ and
over *some* algebraically closed extension $\Omega / k$, and for $f \neq 0$ characterizes geometric
integrality (`AlgebraicGeometry.GeometricallyIntegral`) of
$\mathrm{Spec}(k[X_\sigma]/(f)) \to \mathrm{Spec}\,k$.

Absolute irreducibility is invariant under unit scaling, variable bijections, affine translations
(`MvPolynomial.taylor`), invertible linear substitutions (`MvPolynomial.linearSubst`), and chart
dehomogenization (`TauCeti.dehomogenize`). Homogeneous polynomials of positive degree in at least
three variables with a nonsingular geometric cone (`MvPolynomial.HasNonsingularCone`) — including
nondegenerate diagonal forms (`MvPolynomial.diagonalForm`) — are absolutely irreducible. In one
variable, absolute irreducibility collapses to $\deg_{\mathrm{tot}}(f) = 1$, while conjugate-factor
norm quadratics over finite fields $\mathbb{F}_q$ are irreducible over $\mathbb{F}_q$, split over
$\overline{\mathbb{F}}_q$, and have rational locus of codimension $2$ and cardinality $q^{n-2}$.

## Main declarations

* `MvPolynomial.IsAbsolutelyIrreducible`, `MvPolynomial.HasNonsingularCone`: absolute irreducibility
  and geometric cone nonsingularity away from the origin.
* `MvPolynomial.irreducible_of_irreducible_map`, `MvPolynomial.irreducible_map_of_isAlgClosed`,
  `MvPolynomial.isAbsolutelyIrreducible_iff_of_isAlgClosed`,
  `MvPolynomial.isAbsolutelyIrreducible_iff_forall_field`,
  `MvPolynomial.isAbsolutelyIrreducible_iff_forall_field_ulift`: field-extension characterizations.
* `MvPolynomial.isAbsolutelyIrreducible_C_mul_iff`,
  `MvPolynomial.isAbsolutelyIrreducible_rename_iff`,
  `MvPolynomial.isAbsolutelyIrreducible_taylor_iff`,
  `MvPolynomial.isAbsolutelyIrreducible_linearSubst_iff`,
  `MvPolynomial.isAbsolutelyIrreducible_dehomogenize_iff`: symmetry and chart invariance.
* `AlgebraicGeometry.geometricallyIntegral_spec_quotient_span_iff`,
  `AlgebraicGeometry.geometricallyIntegral_spec_quotient_span_zero_and_not_isAbsolutelyIrreducible`:
  affine geometric integrality equivalence and sharpness at $f = 0$.
* `MvPolynomial.HasNonsingularCone.isAbsolutelyIrreducible`, `MvPolynomial.diagonalForm`,
  `MvPolynomial.hasNonsingularCone_diagonalForm`,
  `MvPolynomial.isAbsolutelyIrreducible_diagonalForm`: smooth cones and diagonal hypersurfaces.
* `MvPolynomial.isAbsolutelyIrreducible_iff_totalDegree_eq_one`,
  `MvPolynomial.IsAbsolutelyIrreducible.existsUnique_aeval_eq_zero`,
  `MvPolynomial.exists_irreducible_fin_one_not_isAbsolutelyIrreducible`,
  `MvPolynomial.exists_irreducible_isHomogeneous_two_not_isAbsolutelyIrreducible`,
  `MvPolynomial.exists_irreducible_isHomogeneous_two_fintypeCard`: dimension-zero Lang-Weil collapse
  and conjugate-factor norm obstructions.

## References

* Clemens Fuchs, Sebastian Heintze, *Approximation of values of algebraic elements over the ring
  of power sums*, arXiv:2110.09925 (2021) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct

universe u v w

/-- Tensoring `K[X_σ] ⧸ (P)` with `E` over `K` yields the quotient `E[X_σ] ⧸ (P_E)`. -/
private noncomputable def quotientSpanTensorRingEquiv {K : Type u} (E : Type v) {σ : Type w}
    [CommRing K] [CommRing E] [Algebra K E] (P : MvPolynomial σ K) :
    (MvPolynomial σ K ⧸ Ideal.span {P}) ⊗[K] E ≃+*
      MvPolynomial σ E ⧸ Ideal.span {P.map (algebraMap K E)} := by
  let e1 :=
    Algebra.TensorProduct.quotientTensorEquiv (R := K) K E (MvPolynomial σ K) (Ideal.span {P})
  let φ : MvPolynomial σ K ⊗[K] E ≃ₐ[K] MvPolynomial σ E :=
    (Algebra.TensorProduct.comm K (MvPolynomial σ K) E).trans
      ((MvPolynomial.algebraTensorAlgEquiv K E).restrictScalars K)
  have hmap : Ideal.span {P.map (algebraMap K E)} =
      ((Ideal.span {P}).map (algebraMap (MvPolynomial σ K) (MvPolynomial σ K ⊗[K] E))).map
        (φ.toRingEquiv : MvPolynomial σ K ⊗[K] E →+* MvPolynomial σ E) := by
    rw [Ideal.map_map, Ideal.map_span, Set.image_singleton]
    congr 1; ext d; simp [φ, MvPolynomial.algebraTensorAlgEquiv_tmul]
  exact e1.toRingEquiv.trans (Ideal.quotientEquiv _ _ φ.toRingEquiv hmap)

namespace MvPolynomial

/-! ### Absolute irreducibility and geometric cone nonsingularity -/

/-- A multivariate polynomial `f ∈ k[X_σ]` over a field `k` is *absolutely irreducible* if its
scalar extension to the algebraic closure `AlgebraicClosure k` is irreducible in
`(AlgebraicClosure k)[X_σ]`. -/
class IsAbsolutelyIrreducible {k σ : Type*} [Field k] (f : MvPolynomial σ k) : Prop where
  /-- Scalar extension to `AlgebraicClosure k` yields an irreducible polynomial. -/
  irreducible_map_algebraicClosure : Irreducible (f.map (algebraMap k (AlgebraicClosure k)))

/-- Definitional equivalence for `MvPolynomial.IsAbsolutelyIrreducible`. -/
theorem isAbsolutelyIrreducible_def {k σ : Type*} [Field k] (f : MvPolynomial σ k) :
    f.IsAbsolutelyIrreducible ↔ Irreducible (f.map (algebraMap k (AlgebraicClosure k))) :=
  ⟨fun h ↦ h.irreducible_map_algebraicClosure, fun h ↦ ⟨h⟩⟩

/-- Simplification characterization of `MvPolynomial.IsAbsolutelyIrreducible`. -/
@[simp, grind =]
theorem isAbsolutelyIrreducible_iff {k σ : Type*} [Field k] {f : MvPolynomial σ k} :
    f.IsAbsolutelyIrreducible ↔ Irreducible (f.map (algebraMap k (AlgebraicClosure k))) :=
  isAbsolutelyIrreducible_def f

/-- A multivariate polynomial `G ∈ R[X_σ]` over a commutative semiring `R` has a *nonsingular
geometric cone* away from the origin if for every algebraically closed `R`-algebra field `Ω` in the
same universe as `R` and every nonzero vector `v : σ → Ω` with `aeval v G = 0`, at least one partial
derivative `pderiv i G` evaluates to a nonzero element at `v`. -/
class HasNonsingularCone {R : Type u} {σ : Type*} [CommSemiring R]
    (G : MvPolynomial σ R) : Prop where
  /-- Every nonzero geometric zero of `G` has a nonvanishing partial derivative. -/
  exists_aeval_pderiv_ne_zero :
    ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra R Ω] (v : σ → Ω),
      v ≠ 0 → aeval v G = 0 → ∃ i : σ, aeval v (pderiv i G) ≠ 0

/-- Definitional equivalence for `MvPolynomial.HasNonsingularCone`. -/
theorem hasNonsingularCone_def {R : Type u} {σ : Type*} [CommSemiring R]
    (G : MvPolynomial σ R) :
    G.HasNonsingularCone ↔
      ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra R Ω] (v : σ → Ω),
        v ≠ 0 → aeval v G = 0 → ∃ i : σ, aeval v (pderiv i G) ≠ 0 :=
  ⟨fun h ↦ h.exists_aeval_pderiv_ne_zero, fun h ↦ ⟨h⟩⟩

/-- Simplification characterization of `MvPolynomial.HasNonsingularCone`. -/
@[simp, grind =] theorem hasNonsingularCone_iff {R : Type u} {σ : Type*} [CommSemiring R]
    {G : MvPolynomial σ R} :
    G.HasNonsingularCone ↔
      ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra R Ω] (v : σ → Ω),
        v ≠ 0 → aeval v G = 0 → ∃ i : σ, aeval v (pderiv i G) ≠ 0 :=
  hasNonsingularCone_def G

/-! ### Descent, persistence over algebraically closed fields, and universal characterizations -/

/-- Irreducibility of a multivariate polynomial descends along any field extension `L / k`. -/
theorem irreducible_of_irreducible_map {k : Type u} {L : Type v} {σ : Type w} [Field k] [Field L]
    [Algebra k L] {f : MvPolynomial σ k} (hf : Irreducible (f.map (algebraMap k L))) :
    Irreducible f :=
  Irreducible.of_map (f := map (algebraMap k L)) hf

/-- Over an algebraically closed field `K`, any irreducible polynomial `P ∈ K[X_σ]` remains
irreducible over every field extension `E / K` in any universe. -/
theorem irreducible_map_of_isAlgClosed {K : Type u} {E : Type v} {σ : Type w}
    [Field K] [IsAlgClosed K] [Field E] [Algebra K E] {P : MvPolynomial σ K}
    (hP : Irreducible P) : Irreducible (P.map (algebraMap K E)) := by
  have hprime : (Ideal.span {P}).IsPrime :=
    (Ideal.span_singleton_prime hP.ne_zero).mpr hP.prime
  have : IsDomain (MvPolynomial σ K ⧸ Ideal.span {P}) :=
    (Ideal.Quotient.isDomain_iff_prime _).mpr hprime
  have : IsDomain ((MvPolynomial σ K ⧸ Ideal.span {P}) ⊗[K] E) :=
    TauCeti.isDomain_tensorProduct_of_isAlgClosed (MvPolynomial σ K ⧸ Ideal.span {P}) E
  have hdom : IsDomain (MvPolynomial σ E ⧸ Ideal.span {P.map (algebraMap K E)}) :=
    (quotientSpanTensorRingEquiv E P).symm.toMulEquiv.isDomain
      ((MvPolynomial σ K ⧸ Ideal.span {P}) ⊗[K] E)
  have hP0 : P.map (algebraMap K E) ≠ 0 := fun h0 ↦
    hP.ne_zero (map_injective _ (algebraMap K E).injective (by simpa using h0))
  exact ((Ideal.span_singleton_prime hP0).mp ((Ideal.Quotient.isDomain_iff_prime _).mp hdom))
    |>.irreducible

private theorem isAlgClosed_of_ringEquiv_poly {F : Type u} {F' : Type v} [Field F] [Field F']
    [IsAlgClosed F] (e : F ≃+* F') : IsAlgClosed F' := by
  refine IsAlgClosed.of_exists_root F' fun p _ hp ↦ ?_
  have hdeg : (p.map e.symm.toRingHom).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective e.symm.injective]; exact ne_of_gt hp.degree_pos
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (p.map e.symm.toRingHom) hdeg
  refine ⟨e x, e.symm.injective ?_⟩
  rw [map_zero, ← RingEquiv.coe_toRingHom, ← Polynomial.eval_map_apply, RingEquiv.coe_toRingHom,
    RingEquiv.symm_apply_apply]
  exact Polynomial.IsRoot.def.mp hx

/-- Over any algebraically closed extension `Ω / k` in any universe, irreducibility of `f_Ω` is
equivalent to absolute irreducibility of `f`. -/
theorem isAbsolutelyIrreducible_iff_of_isAlgClosed {k : Type u} {σ : Type w} [Field k]
    (Ω : Type v) [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {f : MvPolynomial σ k} :
    f.IsAbsolutelyIrreducible ↔ Irreducible (f.map (algebraMap k Ω)) := by
  rw [isAbsolutelyIrreducible_iff]
  let ι : AlgebraicClosure k →ₐ[k] Ω := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure k) Ω := ι.toRingHom.toAlgebra
  have halg : algebraMap (AlgebraicClosure k) Ω = ι.toRingHom := rfl
  have hmap : f.map (algebraMap k Ω) =
      (f.map (algebraMap k (AlgebraicClosure k))).map (algebraMap (AlgebraicClosure k) Ω) := by
    rw [map_map, halg]; exact congrArg (fun φ ↦ f.map φ) ι.comp_algebraMap.symm
  rw [hmap]
  exact ⟨irreducible_map_of_isAlgClosed, irreducible_of_irreducible_map⟩

/-- A polynomial `f ∈ k[X_σ]` is absolutely irreducible if and only if there exists an
algebraically closed extension `Ω / k` over which `f` is irreducible. -/
theorem isAbsolutelyIrreducible_iff_exists_isAlgClosed {k : Type u} {σ : Type w} [Field k]
    {f : MvPolynomial σ k} :
    f.IsAbsolutelyIrreducible ↔
      ∃ (Ω : Type u) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra k Ω),
        Irreducible (f.map (algebraMap k Ω)) :=
  ⟨fun hf ↦ ⟨AlgebraicClosure k, inferInstance, inferInstance, inferInstance,
    hf.irreducible_map_algebraicClosure⟩,
   fun ⟨Ω, _, _, _, hΩ⟩ ↦ (isAbsolutelyIrreducible_iff_of_isAlgClosed Ω).mpr hΩ⟩

/-- If `f ∈ k[X_σ]` is absolutely irreducible, then `f` remains irreducible over every field
extension `L / k` in any universe. -/
theorem IsAbsolutelyIrreducible.irreducible_map {k : Type u} {σ : Type w} [Field k]
    {f : MvPolynomial σ k} (hf : f.IsAbsolutelyIrreducible) (L : Type v) [Field L] [Algebra k L] :
    Irreducible (f.map (algebraMap k L)) := by
  have hbar : Irreducible (f.map (algebraMap k (AlgebraicClosure L))) :=
    (isAbsolutelyIrreducible_iff_of_isAlgClosed (AlgebraicClosure L)).mp hf
  rw [IsScalarTower.algebraMap_eq k L (AlgebraicClosure L), ← map_map] at hbar
  exact irreducible_of_irreducible_map hbar

/-- Universal field-extension characterization of absolute irreducibility across any target
universe `max u v`. -/
theorem isAbsolutelyIrreducible_iff_forall_field_ulift {k : Type u} {σ : Type w} [Field k]
    {f : MvPolynomial σ k} :
    f.IsAbsolutelyIrreducible ↔
      ∀ (L : Type (max u v)) [Field L] [Algebra k L], Irreducible (f.map (algebraMap k L)) := by
  refine ⟨fun hf L _ _ ↦ hf.irreducible_map L, fun H ↦ ?_⟩
  have : IsAlgClosed (ULift.{v} (AlgebraicClosure k)) :=
    isAlgClosed_of_ringEquiv_poly
      (ULift.ringEquiv : ULift.{v} (AlgebraicClosure k) ≃+* AlgebraicClosure k).symm
  exact (isAbsolutelyIrreducible_iff_of_isAlgClosed (ULift.{v} (AlgebraicClosure k))).mpr
    (H (ULift.{v} (AlgebraicClosure k)))

/-- Universal field-extension characterization of absolute irreducibility in the base universe:
`f` is absolutely irreducible over `k` if and only if `f_L` is irreducible for every field
extension `L / k`. -/
theorem isAbsolutelyIrreducible_iff_forall_field {k : Type u} {σ : Type w} [Field k]
    {f : MvPolynomial σ k} :
    f.IsAbsolutelyIrreducible ↔
      ∀ (L : Type u) [Field L] [Algebra k L], Irreducible (f.map (algebraMap k L)) :=
  ⟨fun hf L _ _ ↦ hf.irreducible_map L, fun H ↦ ⟨H (AlgebraicClosure k)⟩⟩

/-- Every absolutely irreducible polynomial over `k` is irreducible in `k[X_σ]`. -/
theorem IsAbsolutelyIrreducible.irreducible {k σ : Type*} [Field k] {f : MvPolynomial σ k}
    (hf : f.IsAbsolutelyIrreducible) : Irreducible f :=
  irreducible_of_irreducible_map hf.irreducible_map_algebraicClosure

/-- Every absolutely irreducible polynomial is nonzero. -/
theorem IsAbsolutelyIrreducible.ne_zero {k σ : Type*} [Field k] {f : MvPolynomial σ k}
    (hf : f.IsAbsolutelyIrreducible) : f ≠ 0 :=
  hf.irreducible.ne_zero

/-- Every absolutely irreducible polynomial has positive total degree (`0 < f.totalDegree`). -/
theorem IsAbsolutelyIrreducible.totalDegree_pos {k σ : Type*} [Field k] {f : MvPolynomial σ k}
    (hf : f.IsAbsolutelyIrreducible) : 0 < f.totalDegree :=
  Nat.pos_of_ne_zero fun h0 ↦
    hf.irreducible.not_isUnit ((isUnit_iff_totalDegree_eq_zero hf.ne_zero).mpr h0)

/-- Scalar extension along any field extension `L / k` preserves and reflects absolute
irreducibility. -/
theorem isAbsolutelyIrreducible_map_iff {k : Type u} {L : Type v} {σ : Type w}
    [Field k] [Field L] [Algebra k L] {f : MvPolynomial σ k} :
    (f.map (algebraMap k L)).IsAbsolutelyIrreducible ↔ f.IsAbsolutelyIrreducible := by
  rw [isAbsolutelyIrreducible_iff, map_map, ← IsScalarTower.algebraMap_eq k L (AlgebraicClosure L),
    ← isAbsolutelyIrreducible_iff_of_isAlgClosed (AlgebraicClosure L)]

/-- Scalar extension along any field extension `L / k` preserves absolute irreducibility. -/
theorem IsAbsolutelyIrreducible.map {k : Type u} {L : Type v} {σ : Type w}
    [Field k] [Field L] [Algebra k L] {f : MvPolynomial σ k}
    (hf : f.IsAbsolutelyIrreducible) : (f.map (algebraMap k L)).IsAbsolutelyIrreducible :=
  isAbsolutelyIrreducible_map_iff.mpr hf

/-- The zero polynomial is never absolutely irreducible over any field. -/
theorem not_isAbsolutelyIrreducible_zero {k σ : Type*} [Field k] :
    ¬ (0 : MvPolynomial σ k).IsAbsolutelyIrreducible :=
  fun h ↦ h.ne_zero rfl

/-! ### Symmetry and dehomogenization invariance -/

/-- Multiplication by a nonzero scalar `c ∈ k` preserves and reflects absolute irreducibility. -/
theorem isAbsolutelyIrreducible_C_mul_iff {k σ : Type*} [Field k] {c : k} (hc : c ≠ 0)
    {f : MvPolynomial σ k} :
    (C c * f).IsAbsolutelyIrreducible ↔ f.IsAbsolutelyIrreducible := by
  rw [isAbsolutelyIrreducible_iff, isAbsolutelyIrreducible_iff, map_mul, map_C]
  exact irreducible_isUnit_mul (((IsUnit.mk0 c hc).map (algebraMap k (AlgebraicClosure k))).map C)

/-- Multiplication by a unit scalar `c : k` preserves and reflects absolute irreducibility. -/
theorem _root_.IsUnit.isAbsolutelyIrreducible_C_mul_iff {k σ : Type*} [Field k] {c : k}
    (hc : IsUnit c) {f : MvPolynomial σ k} :
    (C c * f).IsAbsolutelyIrreducible ↔ f.IsAbsolutelyIrreducible :=
  MvPolynomial.isAbsolutelyIrreducible_C_mul_iff hc.ne_zero

/-- Renaming variables along a bijection `e : σ ≃ τ` preserves and reflects absolute
irreducibility. -/
theorem isAbsolutelyIrreducible_rename_iff {k σ τ : Type*} [Field k] {e : σ ≃ τ}
    {f : MvPolynomial σ k} :
    (rename e f).IsAbsolutelyIrreducible ↔ f.IsAbsolutelyIrreducible := by
  rw [isAbsolutelyIrreducible_iff, isAbsolutelyIrreducible_iff,
    map_rename (algebraMap k (AlgebraicClosure k)) e f]
  exact MulEquiv.irreducible_iff (renameEquiv (AlgebraicClosure k) e).toMulEquiv

/-- Renaming variables via `renameEquiv k e` preserves and reflects absolute irreducibility. -/
theorem isAbsolutelyIrreducible_renameEquiv_iff {k σ τ : Type*} [Field k] (e : σ ≃ τ)
    {f : MvPolynomial σ k} :
    (renameEquiv k e f).IsAbsolutelyIrreducible ↔ f.IsAbsolutelyIrreducible :=
  isAbsolutelyIrreducible_rename_iff

/-- Affine translation `X α ↦ X α + C (a α)` (`taylor a`) preserves and reflects absolute
irreducibility. -/
theorem isAbsolutelyIrreducible_taylor_iff {k σ : Type*} [Field k] (a : σ → k)
    {f : MvPolynomial σ k} :
    (taylor a f).IsAbsolutelyIrreducible ↔ f.IsAbsolutelyIrreducible := by
  let a' : σ → AlgebraicClosure k := fun i ↦ algebraMap k (AlgebraicClosure k) (a i)
  let eqv : MvPolynomial σ (AlgebraicClosure k) ≃ₐ[AlgebraicClosure k]
      MvPolynomial σ (AlgebraicClosure k) :=
    AlgEquiv.ofAlgHom (taylor a') (taylor (-a'))
      (algHom_ext fun i ↦ by simp) (algHom_ext fun i ↦ by simp)
  rw [isAbsolutelyIrreducible_iff, isAbsolutelyIrreducible_iff, map_taylor]
  exact MulEquiv.irreducible_iff eqv.toMulEquiv

/-- Explicit affine coordinate translation `aeval (fun α ↦ X α + C (a α)) f` preserves and reflects
absolute irreducibility. -/
theorem isAbsolutelyIrreducible_aeval_X_add_C_iff {k σ : Type*} [Field k] (a : σ → k)
    {f : MvPolynomial σ k} :
    (aeval (fun α ↦ X α + C (a α)) f).IsAbsolutelyIrreducible ↔ f.IsAbsolutelyIrreducible := by
  rw [← taylor_apply, isAbsolutelyIrreducible_taylor_iff]

/-- Invertible linear changes of variables `linearSubst M` (`IsUnit M.det`) preserve and reflect
absolute irreducibility. -/
theorem isAbsolutelyIrreducible_linearSubst_iff {k σ : Type*} [Field k] [Fintype σ] [DecidableEq σ]
    {M : Matrix σ σ k} (hM : IsUnit M.det) {f : MvPolynomial σ k} :
    (linearSubst M f).IsAbsolutelyIrreducible ↔ f.IsAbsolutelyIrreducible := by
  let M' : Matrix σ σ (AlgebraicClosure k) := M.map (algebraMap k (AlgebraicClosure k))
  have hM' : IsUnit M'.det := by
    simpa only [M', ← RingHom.mapMatrix_apply, ← RingHom.map_det] using hM.map _
  let eqv : MvPolynomial σ (AlgebraicClosure k) ≃ₐ[AlgebraicClosure k]
      MvPolynomial σ (AlgebraicClosure k) :=
    AlgEquiv.ofAlgHom (linearSubst M') (linearSubst M'⁻¹)
      (algHom_ext fun i ↦ by
        rw [AlgHom.comp_apply, ← linearSubst_mul_apply, Matrix.nonsing_inv_mul _ hM']; simp)
      (algHom_ext fun i ↦ by
        rw [AlgHom.comp_apply, ← linearSubst_mul_apply, Matrix.mul_nonsing_inv _ hM']; simp)
  rw [isAbsolutelyIrreducible_iff, isAbsolutelyIrreducible_iff, map_linearSubst]
  exact MulEquiv.irreducible_iff eqv.toMulEquiv

private theorem totalDegree_dehomogenize_eq {n d : ℕ} {k : Type*} [Field k] {i : Fin (n + 1)}
    {G : MvPolynomial (Fin (n + 1)) k} (hG : G.IsHomogeneous d)
    (hi : ¬ X i ∣ G) : (TauCeti.dehomogenize i G).totalDegree = d := by
  refine le_antisymm ((TauCeti.totalDegree_dehomogenize_le i G).trans hG.totalDegree_le) ?_
  by_contra! hlt
  apply hi
  rw [X_dvd_iff_modMonomial_eq_zero]
  ext m
  simp only [AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply]
  by_cases hm : Finsupp.single i 1 ≤ m
  · exact coeff_modMonomial_of_le _ hm
  · rw [coeff_modMonomial_of_not_le _ hm]
    have hmi : m i = 0 := by rw [Finsupp.single_le_iff] at hm; omega
    by_cases hdeg : m.degree = d
    · rw [← TauCeti.coeff_dehomogenize_of_isHomogeneous hG i hdeg]
      apply coeff_eq_zero_of_totalDegree_lt
      set u := Finsupp.equivFunOnFinite.symm (m ∘ i.succAbove)
      have hsum : u.sum (fun _ k ↦ k) = d := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
        rw [Finsupp.degree_eq_sum, Fin.sum_univ_succAbove _ i, hmi, zero_add] at hdeg
        simpa [u] using hdeg
      change _ < u.sum (fun _ k ↦ k); omega
    · exact hG.coeff_eq_zero hdeg

/-- Over any field `k`, a homogeneous polynomial `G ∈ k[X_0, …, X_n]` of degree `d` not divisible by
`X_i` is irreducible if and only if its `i`-th dehomogenization `TauCeti.dehomogenize i G` is
irreducible. -/
theorem irreducible_dehomogenize_iff {n d : ℕ} {k : Type*} [Field k] {i : Fin (n + 1)}
    {G : MvPolynomial (Fin (n + 1)) k} (hG : G.IsHomogeneous d) (hi : ¬ X i ∣ G) :
    Irreducible (TauCeti.dehomogenize i G) ↔ Irreducible G := by
  have hG0 : G ≠ 0 := fun h0 ↦ hi (h0 ▸ dvd_zero _)
  have hdG : (TauCeti.dehomogenize i G).totalDegree = d := totalDegree_dehomogenize_eq hG hi
  have hg0 : TauCeti.dehomogenize i G ≠ 0 := fun h0 ↦
    hG0 (TauCeti.dehomogenize_injOn i d hG (isHomogeneous_zero _ _ _) (by simpa using h0))
  refine ⟨fun hg ↦ ?_, fun hGirr ↦ ?_⟩
  · have hd0 : d ≠ 0 := fun h0 ↦
      hg.not_isUnit ((isUnit_iff_totalDegree_eq_zero hg0).mpr (h0 ▸ hdG))
    refine ⟨fun hu ↦ hd0 (hG.totalDegree hG0 ▸ (isUnit_iff_totalDegree_eq_zero hG0).mp hu),
      fun A B hAB ↦ ?_⟩
    have hAB0 : A * B ≠ 0 := hAB ▸ hG0
    have hA0 : A ≠ 0 := left_ne_zero_of_mul hAB0
    have hB0 : B ≠ 0 := right_ne_zero_of_mul hAB0
    have hdA := totalDegree_dehomogenize_eq ((hAB ▸ hG).of_mul_left hB0)
      (fun h ↦ hi (hAB ▸ dvd_mul_of_dvd_left h B))
    have hdB := totalDegree_dehomogenize_eq ((hAB ▸ hG).of_mul_right hA0)
      (fun h ↦ hi (hAB ▸ dvd_mul_of_dvd_right h A))
    have hmul : TauCeti.dehomogenize i G =
        TauCeti.dehomogenize i A * TauCeti.dehomogenize i B := by rw [hAB, map_mul]
    rcases hg.isUnit_or_isUnit hmul with huA | huB
    · have hda0 : TauCeti.dehomogenize i A ≠ 0 := left_ne_zero_of_mul (hmul ▸ hg0)
      exact .inl ((isUnit_iff_totalDegree_eq_zero hA0).mpr
        (hdA ▸ (isUnit_iff_totalDegree_eq_zero hda0).mp huA))
    · have hdb0 : TauCeti.dehomogenize i B ≠ 0 := right_ne_zero_of_mul (hmul ▸ hg0)
      exact .inr ((isUnit_iff_totalDegree_eq_zero hB0).mpr
        (hdB ▸ (isUnit_iff_totalDegree_eq_zero hdb0).mp huB))
  · have hd0 : d ≠ 0 := fun h0 ↦
      hGirr.not_isUnit ((isUnit_iff_totalDegree_eq_zero hG0).mpr (h0 ▸ hG.totalDegree hG0))
    refine ⟨fun hu ↦ hd0 (hdG ▸ (isUnit_iff_totalDegree_eq_zero hg0).mp hu),
      fun u v huv ↦ ?_⟩
    by_contra! huv'
    obtain ⟨hu, hv⟩ := huv'
    have huv0 : u * v ≠ 0 := huv ▸ hg0
    have hu0 : u ≠ 0 := left_ne_zero_of_mul huv0
    have hv0 : v ≠ 0 := right_ne_zero_of_mul huv0
    obtain ⟨U, hU, hUeq⟩ := TauCeti.exists_isHomogeneous_dehomogenize_eq i le_rfl (p := u)
    obtain ⟨V, hV, hVeq⟩ := TauCeti.exists_isHomogeneous_dehomogenize_eq i le_rfl (p := v)
    have hdeg_uv : u.totalDegree + v.totalDegree = d := by
      rw [← totalDegree_mul_of_isDomain hu0 hv0, ← huv, hdG]
    have hUV : (U * V).IsHomogeneous d := by simpa [hdeg_uv] using hU.mul hV
    have hG_eq : G = U * V :=
      TauCeti.dehomogenize_injOn i d hG hUV (by rw [map_mul, hUeq, hVeq, huv])
    have hU0 : U ≠ 0 := fun h0 ↦ hu0 (by simpa [h0] using hUeq.symm)
    have hV0 : V ≠ 0 := fun h0 ↦ hv0 (by simpa [h0] using hVeq.symm)
    rcases hGirr.isUnit_or_isUnit hG_eq with huU | hvV
    · exact hu ((isUnit_iff_totalDegree_eq_zero hu0).mpr
        (hU.totalDegree hU0 ▸ (isUnit_iff_totalDegree_eq_zero hU0).mp huU))
    · exact hv ((isUnit_iff_totalDegree_eq_zero hv0).mpr
        (hV.totalDegree hV0 ▸ (isUnit_iff_totalDegree_eq_zero hV0).mp hvV))

private theorem X_dvd_map_iff {k L σ : Type*} [Field k] [Field L] (φ : k →+* L) (i : σ)
    (G : MvPolynomial σ k) : X i ∣ G.map φ ↔ X i ∣ G := by
  refine ⟨fun h ↦ ?_, fun ⟨Q, hQ⟩ ↦ ⟨Q.map φ, by rw [hQ, map_mul, map_X]⟩⟩
  rw [X_dvd_iff_modMonomial_eq_zero] at h ⊢; ext m; apply φ.injective
  simp only [AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply, map_zero]
  have hm := congrArg (fun p : MvPolynomial σ L ↦ p.coeff m) h
  simp only [AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply] at hm
  by_cases hle : Finsupp.single i 1 ≤ m
  · rw [coeff_modMonomial_of_le _ hle, map_zero]
  · rw [coeff_modMonomial_of_not_le _ hle, ← coeff_map,
      ← coeff_modMonomial_of_not_le (G.map φ) hle, hm]

/-- A homogeneous polynomial `G ∈ k[X_0, …, X_n]` of degree `d` not divisible by `X_i` is absolutely
irreducible if and only if its `i`-th dehomogenization `TauCeti.dehomogenize i G` is absolutely
irreducible. -/
theorem isAbsolutelyIrreducible_dehomogenize_iff {n d : ℕ} {k : Type*} [Field k] {i : Fin (n + 1)}
    {G : MvPolynomial (Fin (n + 1)) k} (hG : G.IsHomogeneous d) (hi : ¬ X i ∣ G) :
    (TauCeti.dehomogenize i G).IsAbsolutelyIrreducible ↔ G.IsAbsolutelyIrreducible := by
  rw [isAbsolutelyIrreducible_iff, isAbsolutelyIrreducible_iff, TauCeti.map_dehomogenize]
  exact irreducible_dehomogenize_iff (hG.map _)
    (mt (X_dvd_map_iff (algebraMap k (AlgebraicClosure k)) i G).mp hi)

/-! ### Nonsingular projective cones and diagonal hypersurfaces -/

/-- A homogeneous polynomial `G ∈ k[X_0, …, X_n]` of positive degree `d > 0` in at least three
variables (`n ≥ 2`) with a nonsingular geometric cone away from the origin is absolutely
irreducible over `k`. -/
theorem HasNonsingularCone.isAbsolutelyIrreducible {k : Type u} {n d : ℕ} [Field k]
    (hn : 2 ≤ n) (hd : 0 < d) {G : MvPolynomial (Fin (n + 1)) k} (hG : G.IsHomogeneous d)
    [hcone : G.HasNonsingularCone] : G.IsAbsolutelyIrreducible := by
  rw [isAbsolutelyIrreducible_iff]
  refine TauCeti.irreducible_of_isHomogeneous (K := AlgebraicClosure k) hn
    (hG.map (algebraMap k (AlgebraicClosure k))) hd.ne' fun b hb hb0 ↦ ?_
  have hbG : aeval b G = 0 := by rwa [aeval_def, ← eval_map, ← aeval_eq_eval]
  obtain ⟨i, hi⟩ := hcone.exists_aeval_pderiv_ne_zero (AlgebraicClosure k) b hb hbG
  exact ⟨i, by rwa [pderiv_map, aeval_eq_eval, eval_map, ← aeval_def]⟩

/-- Every homogeneous polynomial `G ∈ k[X_0, …, X_n]` of positive degree in `n + 1 ≥ 3` variables
with a nonsingular geometric cone is nonzero. -/
theorem HasNonsingularCone.ne_zero {k : Type u} {n d : ℕ} [Field k]
    (hn : 2 ≤ n) (hd : 0 < d) {G : MvPolynomial (Fin (n + 1)) k} (hG : G.IsHomogeneous d)
    [G.HasNonsingularCone] : G ≠ 0 :=
  (HasNonsingularCone.isAbsolutelyIrreducible hn hd hG).ne_zero

/-- The homogeneous diagonal multivariate polynomial `∑ i, C (c i) * X i ^ d` of uniform degree `d`
with coefficient vector `c : σ → R`. -/
@[expose] noncomputable def diagonalForm {σ R : Type*} [Fintype σ] [CommSemiring R]
    (c : σ → R) (d : ℕ) : MvPolynomial σ R :=
  ∑ i : σ, C (c i) * X i ^ d

/-- Unfolding formula for `MvPolynomial.diagonalForm`. -/
theorem diagonalForm_def {σ R : Type*} [Fintype σ] [CommSemiring R] (c : σ → R) (d : ℕ) :
    diagonalForm c d = ∑ i : σ, C (c i) * X i ^ d := rfl

/-- Pointwise evaluation of `MvPolynomial.diagonalForm`. -/
@[simp, grind =] theorem eval_diagonalForm {σ R : Type*} [Fintype σ] [CommSemiring R] (c : σ → R)
    (d : ℕ) (v : σ → R) : eval v (diagonalForm c d) = ∑ i : σ, c i * v i ^ d := by
  simp [diagonalForm_def]

/-- Algebra evaluation of `MvPolynomial.diagonalForm`. -/
@[simp, grind =] theorem aeval_diagonalForm {σ R S : Type*} [Fintype σ] [CommSemiring R]
    [CommSemiring S] [Algebra R S] (c : σ → R) (d : ℕ) (v : σ → S) :
    aeval v (diagonalForm c d) = ∑ i : σ, algebraMap R S (c i) * v i ^ d := by
  simp [diagonalForm_def]

/-- Coefficient ring homomorphism action on `MvPolynomial.diagonalForm`. -/
@[simp, grind =] theorem map_diagonalForm {σ R S : Type*} [Fintype σ] [CommSemiring R]
    [CommSemiring S] (φ : R →+* S) (c : σ → R) (d : ℕ) :
    (diagonalForm c d).map φ = diagonalForm (φ ∘ c) d := by
  simp [diagonalForm_def, Function.comp_def]

/-- Partial derivative of `MvPolynomial.diagonalForm` with respect to coordinate `i`. -/
@[simp, grind =]
theorem pderiv_diagonalForm {σ R : Type*} [Fintype σ] [CommSemiring R] (c : σ → R) (d : ℕ)
    (i : σ) : pderiv i (diagonalForm c d) = C (c i * (d : R)) * X i ^ (d - 1) := by
  classical
  rw [diagonalForm_def, map_sum, Finset.sum_eq_single i]
  · rw [pderiv_C_mul, pderiv_pow, pderiv_X_self, mul_one, C_mul, map_natCast]; ring
  · intro j _ hji; rw [pderiv_C_mul, pderiv_pow, pderiv_X_of_ne hji, mul_zero, mul_zero]
  · simp

/-- The diagonal form `diagonalForm c d` is homogeneous of degree `d`. -/
theorem isHomogeneous_diagonalForm {σ R : Type*} [Fintype σ] [CommSemiring R] (c : σ → R)
    (d : ℕ) : (diagonalForm c d).IsHomogeneous d := by
  rw [diagonalForm_def]
  refine IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
  simpa using (isHomogeneous_C σ (c i)).mul (isHomogeneous_X_pow i d)

/-- Total degree of `diagonalForm c d` whenever at least one coefficient `c i` is nonzero. -/
@[simp, grind =]
theorem totalDegree_diagonalForm {σ R : Type*} [Fintype σ] [CommSemiring R] {c : σ → R}
    (hc : ∃ i, c i ≠ 0) (d : ℕ) : (diagonalForm c d).totalDegree = d := by
  classical
  obtain ⟨i₀, hi₀⟩ := hc
  rcases eq_or_ne d 0 with rfl | hd0
  · exact (isHomogeneous_diagonalForm c 0).totalDegree_le.antisymm (Nat.zero_le _)
  have hne : diagonalForm c d ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun p : MvPolynomial σ R ↦ p.coeff (Finsupp.single i₀ d)) h0
    rw [diagonalForm_def, coeff_sum, AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply,
      Finset.sum_eq_single i₀] at hcoeff
    · simp only [X_pow_eq_monomial, C_mul_monomial, mul_one, coeff_monomial, ↓reduceIte] at hcoeff
      exact hi₀ hcoeff
    · intro j _ hji
      simp only [X_pow_eq_monomial, C_mul_monomial, mul_one, coeff_monomial]
      exact ite_eq_right_iff.mpr fun h ↦ (hji ((Finsupp.single_left_inj hd0).mp h.symm)).elim
    · simp
  exact (isHomogeneous_diagonalForm c d).totalDegree hne

/-- Over any field `k`, if `(d : k) ≠ 0` and every coefficient `c i` is nonzero, then the diagonal
form `diagonalForm c d` has a nonsingular geometric cone away from the origin. -/
theorem hasNonsingularCone_diagonalForm {k : Type u} {σ : Type*} [Field k] [Fintype σ]
    {c : σ → k} {d : ℕ} (hd : (d : k) ≠ 0) (hc : ∀ i, c i ≠ 0) :
    (diagonalForm c d).HasNonsingularCone where
  exists_aeval_pderiv_ne_zero Ω _ _ _ v hv _ := by
    obtain ⟨i, hvi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
    refine ⟨i, ?_⟩
    rw [pderiv_diagonalForm, map_mul, aeval_C, map_pow, aeval_X, map_mul, map_natCast]
    have hdΩ : (d : Ω) ≠ 0 := by simpa using (map_ne_zero (algebraMap k Ω)).mpr hd
    exact mul_ne_zero (mul_ne_zero ((map_ne_zero _).mpr (hc i)) hdΩ) (pow_ne_zero _ hvi)

/-- Over any field `k`, if `n ≥ 2`, `0 < d`, `(d : k) ≠ 0`, and every coefficient
`c i` (`i : Fin (n + 1)`) is nonzero, then the diagonal form `diagonalForm c d` is absolutely
irreducible over `k`. -/
theorem isAbsolutelyIrreducible_diagonalForm {k : Type u} {n d : ℕ} [Field k]
    (hn : 2 ≤ n) (hd_pos : 0 < d) (hd : (d : k) ≠ 0) {c : Fin (n + 1) → k}
    (hc : ∀ i, c i ≠ 0) : (diagonalForm c d).IsAbsolutelyIrreducible :=
  have := hasNonsingularCone_diagonalForm hd hc
  HasNonsingularCone.isAbsolutelyIrreducible hn hd_pos (isHomogeneous_diagonalForm c d)

/-! ### Dimension-zero Lang-Weil collapse and conjugate-factor obstructions -/

private theorem natDegree_uniqueAlgEquiv {R σ : Type*} [CommSemiring R] [Unique σ]
    (f : MvPolynomial σ R) : (uniqueAlgEquiv R σ f).natDegree = f.totalDegree := by
  refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_)
    (Finset.sup_le_iff.mpr fun s hs ↦ ?_)
  · rw [coeff_uniqueAlgEquiv]; apply coeff_eq_zero_of_totalDegree_lt
    rcases eq_or_ne m 0 with rfl | hm0; · omega
    simp [Finsupp.support_single, hm0, hm]
  · rw [Finsupp.unique_single s, Finsupp.sum_single_index rfl]
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [coeff_uniqueAlgEquiv, ← Finsupp.unique_single s]; exact mem_support_iff.mp hs

/-- **Dimension-zero Lang-Weil collapse**: over any field `k` and singleton index set `σ`
(`[Unique σ]`), a multivariate polynomial `f ∈ k[X_σ]` is absolutely irreducible if and only if
`f.totalDegree = 1`. -/
theorem isAbsolutelyIrreducible_iff_totalDegree_eq_one {k σ : Type*} [Field k] [Unique σ]
    {f : MvPolynomial σ k} :
    f.IsAbsolutelyIrreducible ↔ f.totalDegree = 1 := by
  rw [isAbsolutelyIrreducible_iff]
  let P : Polynomial (AlgebraicClosure k) :=
    uniqueAlgEquiv (AlgebraicClosure k) σ (f.map (algebraMap k (AlgebraicClosure k)))
  have hmap : P = (uniqueAlgEquiv k σ f).map (algebraMap k (AlgebraicClosure k)) := by
    ext n; rw [coeff_uniqueAlgEquiv, Polynomial.coeff_map, coeff_uniqueAlgEquiv, coeff_map]
  have hdeg : P.natDegree = f.totalDegree := by
    rw [hmap, Polynomial.natDegree_map_eq_of_injective (algebraMap k _).injective,
      natDegree_uniqueAlgEquiv]
  have hirr : Irreducible (f.map (algebraMap k (AlgebraicClosure k))) ↔ Irreducible P :=
    (MulEquiv.irreducible_iff (uniqueAlgEquiv (AlgebraicClosure k) σ).toMulEquiv).symm
  rw [hirr, ← hdeg]
  refine ⟨fun hP ↦ Polynomial.natDegree_eq_of_degree_eq_some
      (IsAlgClosed.degree_eq_one_of_irreducible (AlgebraicClosure k) hP), fun hP1 ↦ ?_⟩
  have hP0 : P ≠ 0 := fun h0 ↦ by simp [h0] at hP1
  exact Polynomial.irreducible_of_degree_eq_one
    ((Polynomial.degree_eq_iff_natDegree_eq hP0).mpr hP1)

/-- If `f ∈ k[X_σ]` (`[Unique σ]`) is absolutely irreducible over `k`, then for every field
extension `L / k`, the affine zero locus `{x : σ → L | aeval x f = 0}` consists of a unique
`L`-rational point. -/
theorem IsAbsolutelyIrreducible.existsUnique_aeval_eq_zero {k σ : Type*} [Field k] [Unique σ]
    {f : MvPolynomial σ k} (hf : f.IsAbsolutelyIrreducible) (L : Type*) [Field L] [Algebra k L] :
    ∃! x : σ → L, aeval x f = 0 := by
  let q : Polynomial L := (uniqueAlgEquiv k σ f).map (algebraMap k L)
  have hdeg : q.natDegree = 1 := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap k L).injective,
      natDegree_uniqueAlgEquiv]
    exact isAbsolutelyIrreducible_iff_totalDegree_eq_one.mp hf
  have hq0 : q ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
  have hdeg' : q.degree = 1 := (Polynomial.degree_eq_iff_natDegree_eq hq0).mpr hdeg
  let a : L := q.leadingCoeff
  let b : L := q.coeff 0
  have ha : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
  have hq_eq : q = Polynomial.C a * Polynomial.X + Polynomial.C b :=
    Polynomial.eq_X_add_C_of_degree_eq_one hdeg'
  have heval (x : σ → L) : aeval x f = a * x default + b := by
    have h1 : q.eval (x default) = aeval x f := by
      simp only [q, Polynomial.eval_map, eval₂_uniqueAlgEquiv, aeval_def]
    rw [← h1, hq_eq]; simp
  refine ⟨fun _ ↦ -a⁻¹ * b, ?_, fun x (hx : aeval x f = 0) ↦ ?_⟩
  · dsimp only; rw [heval]; simp [mul_neg, mul_inv_cancel_left₀ ha]
  · rw [heval] at hx
    ext i; rw [Unique.eq_default i]
    refine mul_left_cancel₀ ha ((eq_neg_of_add_eq_zero_left hx).trans ?_)
    simp [mul_neg, mul_inv_cancel_left₀ ha]

/-- **Dimension-zero Lang-Weil point count**: over any field `k` and `[Unique σ]`, the `L`-rational
affine zero set of an absolutely irreducible polynomial `f ∈ k[X_σ]` has cardinality `1` for every
field extension `L / k`. -/
theorem IsAbsolutelyIrreducible.ncard_aeval_eq_zero {k σ : Type*} [Field k] [Unique σ]
    {f : MvPolynomial σ k} (hf : f.IsAbsolutelyIrreducible) (L : Type*) [Field L] [Algebra k L] :
    Nat.card {x : σ → L // aeval x f = 0} = 1 := by
  obtain ⟨x₀, hx₀, huniq⟩ := hf.existsUnique_aeval_eq_zero L
  have : Unique {x : σ → L // aeval x f = 0} :=
    ⟨⟨⟨x₀, hx₀⟩⟩, fun y ↦ Subtype.ext (huniq y.val y.property)⟩
  exact Nat.card_unique

/-- **Univariate conjugate-factor obstruction over finite fields**: over every finite field `Fq`,
there exists an irreducible polynomial `f ∈ Fq[X_0]` of total degree `2` that is not absolutely
irreducible and has empty `Fq`-rational zero locus. -/
theorem exists_irreducible_fin_one_not_isAbsolutelyIrreducible (Fq : Type*) [Field Fq]
    [Finite Fq] :
    ∃ f : MvPolynomial (Fin 1) Fq,
      Irreducible f ∧ f.totalDegree = 2 ∧ ¬ f.IsAbsolutelyIrreducible ∧
        IsEmpty {x : Fin 1 → Fq // eval x f = 0} := by
  obtain ⟨m, _, hirr, hdeg⟩ := TauCeti.exists_monic_irreducible_natDegree_eq Fq 2 (by omega)
  let f : MvPolynomial (Fin 1) Fq := (uniqueAlgEquiv Fq (Fin 1)).symm m
  have hdeg_f : f.totalDegree = 2 := by
    rw [← natDegree_uniqueAlgEquiv f, AlgEquiv.apply_symm_apply, hdeg]
  refine ⟨f, (MulEquiv.irreducible_iff (uniqueAlgEquiv Fq (Fin 1)).symm.toMulEquiv).mpr hirr,
    hdeg_f, ?_, ⟨fun ⟨x, hx⟩ ↦ ?_⟩⟩
  · rw [isAbsolutelyIrreducible_iff_totalDegree_eq_one, hdeg_f]; omega
  · have hroot : m.IsRoot (x 0) := by
      rw [Polynomial.IsRoot.def, ← Polynomial.eval₂_id]
      have hev := eval₂_uniqueAlgEquiv_symm (R := Fq) (σ := Fin 1) (f := m) (φ := RingHom.id Fq)
        (a := x)
      simpa only [f, Fin.default_eq_zero, eval, coe_eval₂Hom] using hev.symm.trans hx
    have h1 : m.natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some
      (Polynomial.degree_eq_one_of_irreducible_of_root hirr hroot)
    omega

private theorem totalDegree_aeval_le_of_le_one {R σ τ : Type*} [CommSemiring R]
    {g : σ → MvPolynomial τ R} (hg : ∀ i, (g i).totalDegree ≤ 1) (P : MvPolynomial σ R) :
    (aeval g P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  rw [aeval_monomial, algebraMap_eq]
  refine (totalDegree_mul _ _).trans ((by rw [totalDegree_C, zero_add] : _ ≤ _).trans ?_)
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun j _ ↦
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hg j))).trans ?_)
  simpa [Finsupp.sum] using le_totalDegree hs

private theorem irreducible_rename_of_retraction {k σ τ : Type*} [Field k] {ι : σ → τ}
    {g : τ → MvPolynomial σ k} (hcomp : ∀ a, g (ι a) = X a)
    (hg : ∀ j, (g j).totalDegree ≤ 1) {P : MvPolynomial σ k} {d : ℕ}
    (hP_hom : P.IsHomogeneous d) (hP_irr : Irreducible P) :
    Irreducible (rename ι P) := by
  let ρ : MvPolynomial τ k →ₐ[k] MvPolynomial σ k := aeval g
  have hρ : ρ.comp (rename ι) = AlgHom.id k (MvPolynomial σ k) :=
    algHom_ext fun a ↦ by simp [ρ, hcomp]
  have hρP : ρ (rename ι P) = P := DFunLike.congr_fun hρ P
  have hP0 : P ≠ 0 := hP_irr.ne_zero
  have hren0 : rename ι P ≠ 0 := fun h0 ↦ hP0 (by rw [← hρP, h0, map_zero])
  have hren_hom : (rename ι P).IsHomogeneous d := hP_hom.rename_isHomogeneous
  refine ⟨fun hu ↦ hP_irr.not_isUnit (hρP ▸ hu.map ρ.toRingHom), fun A B hAB ↦ ?_⟩
  have hAB0 : A * B ≠ 0 := hAB ▸ hren0
  have hA0 : A ≠ 0 := left_ne_zero_of_mul hAB0
  have hB0 : B ≠ 0 := right_ne_zero_of_mul hAB0
  have hdegAB : A.totalDegree + B.totalDegree = d := by
    rw [← totalDegree_mul_of_isDomain hA0 hB0, ← hAB, hren_hom.totalDegree hren0]
  have hρAB : P = ρ A * ρ B := by rw [← hρP, hAB, map_mul]
  have hρA0 : ρ A ≠ 0 := left_ne_zero_of_mul (hρAB ▸ hP0)
  have hρB0 : ρ B ≠ 0 := right_ne_zero_of_mul (hρAB ▸ hP0)
  have hdeg_ρA : (ρ A).totalDegree ≤ A.totalDegree := totalDegree_aeval_le_of_le_one hg A
  have hdeg_ρB : (ρ B).totalDegree ≤ B.totalDegree := totalDegree_aeval_le_of_le_one hg B
  have hsum_ρ : (ρ A).totalDegree + (ρ B).totalDegree = d := by
    rw [← totalDegree_mul_of_isDomain hρA0 hρB0, ← hρAB, hP_hom.totalDegree hP0]
  rcases hP_irr.isUnit_or_isUnit hρAB with huA | huB
  · have h0 := (isUnit_iff_totalDegree_eq_zero hρA0).mp huA
    exact .inl ((isUnit_iff_totalDegree_eq_zero hA0).mpr (by omega))
  · have h0 := (isUnit_iff_totalDegree_eq_zero hρB0).mp huB
    exact .inr ((isUnit_iff_totalDegree_eq_zero hB0).mpr (by omega))

private lemma coordZeroTwoSubspace_props (Fq : Type*) [Field Fq] [Fintype Fq] {n : ℕ} (hn : 2 ≤ n)
    {N : MvPolynomial (Fin n) Fq}
    (hzero : ∀ x : Fin n → Fq, eval x N = 0 ↔ x ⟨0, by omega⟩ = 0 ∧ x ⟨1, by omega⟩ = 0) :
    (∃ W : Submodule Fq (Fin n → Fq),
      {x : Fin n → Fq | eval x N = 0} = (W : Set (Fin n → Fq)) ∧
        Module.finrank Fq W = n - 2 ∧
        Module.finrank Fq ((Fin n → Fq) ⧸ W) = 2) ∧
    Nat.card {x : Fin n → Fq // eval x N = 0} = Fintype.card Fq ^ (n - 2) ∧
    |(Nat.card {x : Fin n → Fq // eval x N = 0} : ℤ) - (Fintype.card Fq : ℤ) ^ (n - 1)| =
      (Fintype.card Fq : ℤ) ^ (n - 2) * ((Fintype.card Fq : ℤ) - 1) ∧
    (1 / 2 : ℚ) * (Fintype.card Fq : ℚ) ^ (n - 1) ≤
      |(Nat.card {x : Fin n → Fq // eval x N = 0} : ℚ) - (Fintype.card Fq : ℚ) ^ (n - 1)| := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let W : Submodule Fq (Fin n → Fq) :=
    { carrier := {x : Fin n → Fq | x i0 = 0 ∧ x i1 = 0}
      zero_mem' := ⟨rfl, rfl⟩
      add_mem' := fun ha hb ↦ ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
      smul_mem' := fun c _ hx ↦ ⟨by simp [hx.1], by simp [hx.2]⟩ }
  have hW_set : {x : Fin n → Fq | eval x N = 0} = (W : Set (Fin n → Fq)) :=
    Set.ext fun x ↦ hzero x
  let eqvW : W ≃ₗ[Fq] (Fin (n - 2) → Fq) :=
    { toFun := fun ⟨x, _⟩ j ↦ x ⟨j.val + 2, by omega⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun y ↦ ⟨fun k ↦ if hk : 2 ≤ k.val then y ⟨k.val - 2, by omega⟩ else 0,
        by simp [W, i0, i1]⟩
      left_inv := fun ⟨x, hx0, hx1⟩ ↦ by
        ext ⟨_ | _ | k, hk⟩
        · exact hx0.symm
        · exact hx1.symm
        · simp
      right_inv := fun y ↦ by ext ⟨j, hj⟩; simp }
  have hfinW : Module.finrank Fq W = n - 2 :=
    (LinearEquiv.finrank_eq eqvW).trans (Module.finrank_fin_fun Fq)
  have hcodimW : Module.finrank Fq ((Fin n → Fq) ⧸ W) = 2 := by
    have hsum := Submodule.finrank_quotient_add_finrank W
    rw [hfinW, Module.finrank_fin_fun Fq] at hsum
    omega
  have hcard : Nat.card {x : Fin n → Fq // eval x N = 0} = Fintype.card Fq ^ (n - 2) := by
    let eqvZero : {x : Fin n → Fq // eval x N = 0} ≃ W :=
      Equiv.subtypeEquivRight fun x ↦ hzero x
    rw [Nat.card_congr (eqvZero.trans eqvW.toEquiv), Nat.card_eq_fintype_card,
      Fintype.card_fun, Fintype.card_fin]
  have hdev :
      |(Nat.card {x : Fin n → Fq // eval x N = 0} : ℤ) - (Fintype.card Fq : ℤ) ^ (n - 1)| =
        (Fintype.card Fq : ℤ) ^ (n - 2) * ((Fintype.card Fq : ℤ) - 1) := by
    rw [hcard]; push_cast
    set q : ℤ := (Fintype.card Fq : ℤ)
    have hcard_gt : 1 < Fintype.card Fq := Fintype.one_lt_card
    have hle : q ^ (n - 2) ≤ q ^ (n - 2) * q :=
      le_mul_of_one_le_right (pow_nonneg (by omega) _) (by omega)
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hle)]
    ring
  have hhalf : (1 / 2 : ℚ) * (Fintype.card Fq : ℚ) ^ (n - 1) ≤
      |(Nat.card {x : Fin n → Fq // eval x N = 0} : ℚ) - (Fintype.card Fq : ℚ) ^ (n - 1)| := by
    have hdev_rat :
        |(Nat.card {x : Fin n → Fq // eval x N = 0} : ℚ) - (Fintype.card Fq : ℚ) ^ (n - 1)| =
          (Fintype.card Fq : ℚ) ^ (n - 2) * ((Fintype.card Fq : ℚ) - 1) := by
      simpa only [Int.cast_abs, Int.cast_sub, Int.cast_natCast, Int.cast_pow, Int.cast_mul,
        Int.cast_one] using congrArg (Int.cast (R := ℚ)) hdev
    rw [hdev_rat, show n - 1 = (n - 2) + 1 by omega, pow_succ]
    have hq2 : (2 : ℚ) ≤ Fintype.card Fq := by
      exact_mod_cast (Nat.succ_le_of_lt (Fintype.one_lt_card (α := Fq)))
    have hpow_nn : (0 : ℚ) ≤ (Fintype.card Fq : ℚ) ^ (n - 2) := pow_nonneg (Nat.cast_nonneg _) _
    nlinarith
  exact ⟨⟨W, hW_set, hfinW, hcodimW⟩, hcard, hdev, hhalf⟩

/-- **Multivariate conjugate-factor norm obstruction over finite fields**: for every finite field
`Fq` of cardinality `q` and every `n ≥ 2`, there exists a homogeneous quadratic polynomial
`N ∈ Fq[X_0, …, X_{n-1}]` that is irreducible over `Fq`, is *not* absolutely irreducible over `Fq`,
and whose affine zero locus in `Fq^n` is a linear subspace of codimension `2` (`finrank` of the
quotient equal to `2`, subspace `finrank = n - 2`) of exact cardinality `q^(n - 2)`, deviating from
the Lang-Weil main term `q^(n - 1)` by `q^(n - 2) * (q - 1) ≥ (1 / 2) * q^(n - 1)`. -/
theorem exists_irreducible_isHomogeneous_two_not_isAbsolutelyIrreducible
    (Fq : Type*) [Field Fq] [Fintype Fq] {n : ℕ} (hn : 2 ≤ n) :
    ∃ N : MvPolynomial (Fin n) Fq,
      N.IsHomogeneous 2 ∧ Irreducible N ∧ ¬ N.IsAbsolutelyIrreducible ∧
        (∃ W : Submodule Fq (Fin n → Fq),
          {x : Fin n → Fq | eval x N = 0} = (W : Set (Fin n → Fq)) ∧
            Module.finrank Fq W = n - 2 ∧
            Module.finrank Fq ((Fin n → Fq) ⧸ W) = 2) ∧
        Nat.card {x : Fin n → Fq // eval x N = 0} = Fintype.card Fq ^ (n - 2) ∧
        |(Nat.card {x : Fin n → Fq // eval x N = 0} : ℤ) - (Fintype.card Fq : ℤ) ^ (n - 1)| =
          (Fintype.card Fq : ℤ) ^ (n - 2) * ((Fintype.card Fq : ℤ) - 1) ∧
        (1 / 2 : ℚ) * (Fintype.card Fq : ℚ) ^ (n - 1) ≤
          |(Nat.card {x : Fin n → Fq // eval x N = 0} : ℚ) - (Fintype.card Fq : ℚ) ^ (n - 1)| := by
  classical
  obtain ⟨m, hmonic, hirr, hdeg⟩ := TauCeti.exists_monic_irreducible_natDegree_eq Fq 2 (by omega)
  have hm_noroot (t : Fq) (ht : m.eval t = 0) : False := by
    have h1 : m.natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some
      (Polynomial.degree_eq_one_of_irreducible_of_root hirr ht); omega
  have hm_eq : m = Polynomial.X ^ 2 + Polynomial.C (m.coeff 1) * Polynomial.X +
      Polynomial.C (m.coeff 0) := by
    ext (_ | _ | _ | k)
    · simp
    · simp
    · simp [show m.coeff 2 = 1 by rw [← hdeg]; exact hmonic.leadingCoeff]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  let u : Fq := m.coeff 1
  let w : Fq := m.coeff 0
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1]
  let N0 : MvPolynomial (Fin 2) Fq := X 0 ^ 2 + C u * X 0 * X 1 + C w * X 1 ^ 2
  let ι : Fin 2 → Fin n := ![i0, i1]
  let N : MvPolynomial (Fin n) Fq := rename ι N0
  have hN0_hom : N0.IsHomogeneous 2 := by
    refine ((isHomogeneous_X_pow (R := Fq) (0 : Fin 2) 2).add ?_).add ?_
    · simpa [mul_assoc] using (isHomogeneous_C_mul_X u (0 : Fin 2)).mul (isHomogeneous_X Fq 1)
    · simpa using (isHomogeneous_C (Fin 2) w).mul (isHomogeneous_X_pow (1 : Fin 2) 2)
  have hN_hom : N.IsHomogeneous 2 := hN0_hom.rename_isHomogeneous
  have hdehom_N0 : TauCeti.dehomogenize (1 : Fin 2) N0 = (uniqueAlgEquiv Fq (Fin 1)).symm m := by
    have hX0 : TauCeti.dehomogenize (R := Fq) (1 : Fin 2) (X 0) = X 0 := by
      rw [TauCeti.dehomogenize_X]; rfl
    have hX1 : TauCeti.dehomogenize (R := Fq) (1 : Fin 2) (X 1) = 1 := by
      rw [TauCeti.dehomogenize_X, Fin.insertNth_apply_same]
    dsimp [N0]; rw [map_add, map_add, map_mul, map_mul, map_mul, map_pow, map_pow, hX0, hX1]
    conv_rhs => rw [hm_eq]
    simp [u, w]
  have hX1_ndvd_N0 : ¬ X (1 : Fin 2) ∣ N0 := by
    rintro ⟨Q, hQ⟩
    have hev : eval ![1, 0] N0 = 0 := by rw [hQ, map_mul, eval_X]; simp
    have hev1 : eval ![1, 0] N0 = 1 := by simp [N0]
    exact one_ne_zero (hev1.symm.trans hev)
  have hirr_N0 : Irreducible N0 := by
    rw [← irreducible_dehomogenize_iff hN0_hom hX1_ndvd_N0, hdehom_N0]
    exact (MulEquiv.irreducible_iff (uniqueAlgEquiv Fq (Fin 1)).symm.toMulEquiv).mpr hirr
  let gFq : Fin n → MvPolynomial (Fin 2) Fq :=
    fun j ↦ if j = i0 then X 0 else if j = i1 then X 1 else 0
  have hgFq_comp (a : Fin 2) : gFq (ι a) = X a := by fin_cases a <;> simp [gFq, ι, hi01.symm]
  have hgFq_deg (j : Fin n) : (gFq j).totalDegree ≤ 1 := by dsimp [gFq]; split_ifs <;> simp
  have hirr_N : Irreducible N :=
    irreducible_rename_of_retraction hgFq_comp hgFq_deg hN0_hom hirr_N0
  have hnot_abs_N0 : ¬ N0.IsAbsolutelyIrreducible := by
    rw [← isAbsolutelyIrreducible_dehomogenize_iff hN0_hom hX1_ndvd_N0, hdehom_N0,
      isAbsolutelyIrreducible_iff_totalDegree_eq_one, ← natDegree_uniqueAlgEquiv,
      AlgEquiv.apply_symm_apply, hdeg]; omega
  have hnot_abs_N : ¬ N.IsAbsolutelyIrreducible := fun hNabs ↦ hnot_abs_N0 <| by
    rw [isAbsolutelyIrreducible_iff] at hNabs ⊢
    let ρbar : MvPolynomial (Fin n) (AlgebraicClosure Fq) →ₐ[AlgebraicClosure Fq]
        MvPolynomial (Fin 2) (AlgebraicClosure Fq) :=
      aeval fun j : Fin n ↦ if j = i0 then X 0 else if j = i1 then X 1 else 0
    have hcomp (Q : MvPolynomial (Fin 2) (AlgebraicClosure Fq)) : ρbar (rename ι Q) = Q := by
      have hid : ρbar.comp (rename ι) = AlgHom.id _ _ :=
        algHom_ext fun r ↦ by fin_cases r <;> simp [ρbar, ι, hi01.symm]
      exact DFunLike.congr_fun hid Q
    have hmapN0 : N.map (algebraMap Fq (AlgebraicClosure Fq)) =
        rename ι (N0.map (algebraMap Fq (AlgebraicClosure Fq))) := map_rename _ _ _
    refine ⟨fun hu ↦ hNabs.not_isUnit (hmapN0 ▸ hu.map (rename ι).toRingHom), fun a b hab ↦ ?_⟩
    have hfac : N.map (algebraMap Fq (AlgebraicClosure Fq)) = rename ι a * rename ι b := by
      rw [hmapN0, hab, map_mul]
    exact (hNabs.isUnit_or_isUnit hfac).imp
      (fun h ↦ hcomp a ▸ h.map ρbar.toRingHom) (fun h ↦ hcomp b ▸ h.map ρbar.toRingHom)
  have hzero_iff (x : Fin n → Fq) : eval x N = 0 ↔ x i0 = 0 ∧ x i1 = 0 := by
    have hev : eval x N = x i0 ^ 2 + u * x i0 * x i1 + w * x i1 ^ 2 := by simp [N, N0, ι]
    rw [hev]
    refine ⟨fun hx ↦ ?_, fun ⟨hx0, hx1⟩ ↦ by simp [hx0, hx1]⟩
    by_cases hx1 : x i1 = 0
    · simp only [hx1, mul_zero, zero_pow (by omega : 2 ≠ 0), add_zero, sq_eq_zero_iff] at hx
      exact ⟨hx, hx1⟩
    · refine (hm_noroot (x i0 / x i1) ?_).elim
      rw [hm_eq]
      simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C]
      have hcalc : (x i0 / x i1) ^ 2 + u * (x i0 / x i1) + w =
          (x i0 ^ 2 + u * x i0 * x i1 + w * x i1 ^ 2) / x i1 ^ 2 := by field_simp [hx1]
      change (x i0 / x i1) ^ 2 + u * (x i0 / x i1) + w = 0
      rw [hcalc, hx, zero_div]
  obtain ⟨hW, hcard, hdev, hhalf⟩ := coordZeroTwoSubspace_props Fq hn hzero_iff
  exact ⟨N, hN_hom, hirr_N, hnot_abs_N, hW, hcard, hdev, hhalf⟩

/-- Finite-type cardinality formulation of
`exists_irreducible_isHomogeneous_two_not_isAbsolutelyIrreducible` when `[DecidableEq Fq]`. -/
theorem exists_irreducible_isHomogeneous_two_fintypeCard
    (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq Fq] {n : ℕ} (hn : 2 ≤ n) :
    ∃ N : MvPolynomial (Fin n) Fq,
      N.IsHomogeneous 2 ∧ Irreducible N ∧ ¬ N.IsAbsolutelyIrreducible ∧
        (∃ W : Submodule Fq (Fin n → Fq),
          {x : Fin n → Fq | eval x N = 0} = (W : Set (Fin n → Fq)) ∧
            Module.finrank Fq W = n - 2 ∧
            Module.finrank Fq ((Fin n → Fq) ⧸ W) = 2) ∧
        Fintype.card {x : Fin n → Fq // eval x N = 0} = Fintype.card Fq ^ (n - 2) ∧
        |(Fintype.card {x : Fin n → Fq // eval x N = 0} : ℤ) - (Fintype.card Fq : ℤ) ^ (n - 1)| =
          (Fintype.card Fq : ℤ) ^ (n - 2) * ((Fintype.card Fq : ℤ) - 1) ∧
        (1 / 2 : ℚ) * (Fintype.card Fq : ℚ) ^ (n - 1) ≤
          |(Fintype.card {x : Fin n → Fq // eval x N = 0} : ℚ) -
            (Fintype.card Fq : ℚ) ^ (n - 1)| := by
  obtain ⟨N, hhom, hirr, hnotabs, hW, hcard, hdev, hhalf⟩ :=
    exists_irreducible_isHomogeneous_two_not_isAbsolutelyIrreducible Fq hn
  rw [Nat.card_eq_fintype_card] at hcard hdev hhalf
  exact ⟨N, hhom, hirr, hnotabs, hW, hcard, hdev, hhalf⟩

/-! ### Domain-authentic non-vacuity and non-tautology witnesses -/

/-- Non-vacuity and non-tautology witnesses for `IsAbsolutelyIrreducible` and `HasNonsingularCone`
on homogeneous polynomials in three variables over `ℚ` and `ZMod 3`. -/
theorem nontrivial_witnesses_isAbsolutelyIrreducible_and_hasNonsingularCone :
    (∃ G : MvPolynomial (Fin 3) ℚ, G.HasNonsingularCone ∧ G.IsAbsolutelyIrreducible) ∧
    (∃ G : MvPolynomial (Fin 3) ℚ, G ≠ 0 ∧ ¬ G.HasNonsingularCone ∧ ¬ G.IsAbsolutelyIrreducible) ∧
    (∃ G : MvPolynomial (Fin 3) (ZMod 3), G.HasNonsingularCone ∧ G.IsAbsolutelyIrreducible) := by
  refine ⟨⟨diagonalForm (fun _ : Fin 3 ↦ (1 : ℚ)) 2, ?_, ?_⟩,
    ⟨X 0 ^ 2, pow_ne_zero 2 (X_ne_zero 0), ?_, ?_⟩,
    ⟨diagonalForm (fun _ : Fin 3 ↦ (1 : ZMod 3)) 2, ?_, ?_⟩⟩
  · exact hasNonsingularCone_diagonalForm (by norm_num) (fun _ ↦ one_ne_zero)
  · exact isAbsolutelyIrreducible_diagonalForm (by omega) (by omega) (by norm_num) fun _ ↦
      one_ne_zero
  · rw [hasNonsingularCone_iff]
    push Not
    refine ⟨AlgebraicClosure ℚ, inferInstance, inferInstance, inferInstance, ![0, 1, 0],
      fun h0 ↦ ?_, by simp, fun i ↦ by fin_cases i <;> simp⟩
    have := congrFun h0 1
    simp at this
  · rw [isAbsolutelyIrreducible_iff, map_pow, map_X]; intro hirr
    have hnu : ¬ IsUnit (X 0 : MvPolynomial (Fin 3) (AlgebraicClosure ℚ)) := by
      rw [isUnit_iff_totalDegree_eq_zero (X_ne_zero 0), totalDegree_X]; omega
    rcases hirr.isUnit_or_isUnit (sq (X 0)) with h | h <;> exact hnu h
  · exact hasNonsingularCone_diagonalForm (by decide) (fun _ ↦ one_ne_zero)
  · exact isAbsolutelyIrreducible_diagonalForm (by omega) (by omega) (by decide)
      (fun _ ↦ one_ne_zero)

end MvPolynomial

namespace AlgebraicGeometry

/-! ### Affine scheme geometric integrality -/

private theorem isIntegral_pullback_spec_quotient_iff {k σ : Type u} [Field k]
    (f : MvPolynomial σ k) (L : Type u) [Field L] [Algebra k L] :
    IsIntegral (pullback
        (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial σ k ⧸ Ideal.span {f}))))
        (Spec.map (CommRingCat.ofHom (algebraMap k L)))) ↔
      IsDomain (MvPolynomial σ L ⧸ Ideal.span {f.map (algebraMap k L)}) := by
  let eqv := quotientSpanTensorRingEquiv L f
  have hiso : IsIntegral (pullback
      (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial σ k ⧸ Ideal.span {f}))))
      (Spec.map (CommRingCat.ofHom (algebraMap k L)))) ↔
      IsIntegral (Spec (.of ((MvPolynomial σ k ⧸ Ideal.span {f}) ⊗[k] L))) :=
    ⟨fun _ ↦ IsIntegral.of_isIso (pullbackSpecIso k (MvPolynomial σ k ⧸ Ideal.span {f}) L).hom,
     fun _ ↦ IsIntegral.of_isIso (pullbackSpecIso k (MvPolynomial σ k ⧸ Ideal.span {f}) L).inv⟩
  rw [hiso, affine_isIntegral_iff]
  exact ⟨fun _ ↦ eqv.symm.toMulEquiv.isDomain ((MvPolynomial σ k ⧸ Ideal.span {f}) ⊗[k] L),
    fun _ ↦ eqv.toMulEquiv.isDomain (MvPolynomial σ L ⧸ Ideal.span {f.map (algebraMap k L)})⟩

/-- For a nonzero multivariate polynomial `f ∈ k[X_σ]` over a field `k`, the affine hypersurface
morphism `Spec (k[X_σ] ⧸ (f)) ⟶ Spec k` is geometrically integral if and only if `f` is absolutely
irreducible over `k`. -/
theorem geometricallyIntegral_spec_quotient_span_iff {k σ : Type u} [Field k]
    {f : MvPolynomial σ k} (hf : f ≠ 0) :
    GeometricallyIntegral
        (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial σ k ⧸ Ideal.span {f})))) ↔
      f.IsAbsolutelyIrreducible := by
  have hclosed : ObjectProperty.IsClosedUnderIsomorphisms (C := Scheme.{u}) IsIntegral :=
    ⟨fun {X Y} e _ ↦ @IsIntegral.of_isIso X Y ‹_› e.hom inferInstance⟩
  rw [geometricallyIntegral_iff, geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms,
    MvPolynomial.isAbsolutelyIrreducible_iff_forall_field]
  refine forall_congr' fun L ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  have hfL : f.map (algebraMap k L) ≠ 0 := fun h0 ↦
    hf (MvPolynomial.map_injective _ (algebraMap k L).injective (by simpa using h0))
  rw [isIntegral_pullback_spec_quotient_iff f L, Ideal.Quotient.isDomain_iff_prime,
    Ideal.span_singleton_prime hfL, UniqueFactorizationMonoid.irreducible_iff_prime]

/-- Sharpness of `f ≠ 0` in `geometricallyIntegral_spec_quotient_span_iff`: for `f = 0`, the affine
morphism `Spec (k[X_σ] ⧸ (0)) ⟶ Spec k` is geometrically integral while `0` is not absolutely
irreducible. -/
theorem geometricallyIntegral_spec_quotient_span_zero_and_not_isAbsolutelyIrreducible
    {k σ : Type u} [Field k] :
    GeometricallyIntegral
      (Spec.map (CommRingCat.ofHom
        (algebraMap k (MvPolynomial σ k ⧸ Ideal.span {(0 : MvPolynomial σ k)})))) ∧
      ¬ (0 : MvPolynomial σ k).IsAbsolutelyIrreducible := by
  refine ⟨?_, MvPolynomial.not_isAbsolutelyIrreducible_zero⟩
  have hclosed : ObjectProperty.IsClosedUnderIsomorphisms (C := Scheme.{u}) IsIntegral :=
    ⟨fun {X Y} e _ ↦ @IsIntegral.of_isIso X Y ‹_› e.hom inferInstance⟩
  rw [geometricallyIntegral_iff, geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro L _ _
  rw [isIntegral_pullback_spec_quotient_iff _ L, map_zero, Ideal.span_singleton_zero]
  exact (Ideal.Quotient.isDomain_iff_prime _).mpr Ideal.isPrime_bot

end AlgebraicGeometry
