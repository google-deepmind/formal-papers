module

public import PaperLib.RepresentationTheory.AlgebraicGroup.FrobeniusDuality
public import PaperLib.AlgebraicGeometry.AbelianVariety.RationalPoints
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

import Mathlib.RingTheory.AdjoinRoot

/-!
# The Frobenius Kernel Scheme $\alpha_p$, the $a$-Number, and the Geometric $p$-Rank

Over a commutative ring `R` of prime characteristic `p`, the coordinate Hopf algebra
`PaperLib.AlphaP.CoordinateRing p` ($R[t] / (t^p)$ with primitive generator $t$) represents the
commutative finite locally free Frobenius kernel group scheme $\alpha_{p, R}$ over $\mathrm{Spec} R$
(`PaperLib.AlphaP.commGrpScheme`). In contrast to constant or étale group schemes, $\alpha_{p, R}$
carries an intrinsic `R`-ring of endomorphisms acting on the coordinate generator by $t \mapsto c t$
(`PaperLib.AlphaP.scaleBialgHom`, `PaperLib.AlphaP.scaleCommGrpHom`). Precomposing with this action
equips the commutative group of group-scheme homomorphisms
$\mathrm{Hom}_{R\text{-gp}}(\alpha_{p, R}, G)$ (`PaperLib.AlphaP.CommGrpHom`) into any commutative
group object `G : CommGrp (Over (Spec R))` with a canonical `R`-module structure functorial in `G`.

Specializing to an abelian variety `A` over a field `K` of characteristic `p` yields Oort's
scheme-theoretic **$a$-number** `AbelianVariety.aNumber p A`
($a(A) = \dim_K \mathrm{Hom}_{K\text{-gp}}(\alpha_{p, K}, A)$), together with its `K`-linear
functoriality, isomorphism invariance, vanishing on `trivial K`, and product additivity. In
parallel, over an arbitrary field `K` and prime `p`, we construct the **geometric $p$-torsion
subgroup** `AbelianVariety.geometricPTorsion p A` ($A(\overline{K})[p]$) as an $\mathbb{F}_p$-vector
space (`Module (ZMod p)`) and define the **geometric $p$-rank** `AbelianVariety.pRank p A`
($f(A) = \dim_{\mathbb{F}_p} A(\overline{K})[p]$), establishing its $\mathbb{F}_p$-linear
functoriality, isomorphism invariance, vanishing on `trivial K`, and product additivity.

Finally, we establish two foundational sharpness and non-vacuity theorems under standard Lean
axioms:
1. Over any field `K` of characteristic `p`, classifying primitive elements of $K[t]/(t^p)$ via
   divided-power comultiplication yields the `K`-linear isomorphism
   `PaperLib.AlphaP.commGrpEndLinearEquiv :`
   `K ≃ₗ[K] AlphaP.CommGrpHom p (AlphaP.commGrpScheme K p)`,
   so $\dim_K \mathrm{End}_{K\text{-gp}}(\alpha_{p, K}) = 1$ whereas the rational points
   $\alpha_{p, K}(K)$ form a `Subsingleton` — demonstrating why `AlphaPHom` must be taken in
   `CommGrp (Over (Spec K))` rather than on `K`-rational points.
2. Over $\mathbb{F}_2$, explicit Weierstrass models witness both supersingular (`pRank = 0` on
   $Y^2 + Y = X^3$) and ordinary (`pRank = 1` on $Y^2 + X Y = X^3 + 1$, `pRank = 2` on its square)
   positive-dimensional abelian varieties.

## Main declarations

* In `namespace PaperLib.AlphaP`:
  * `algHom_ext`, `bialgHom_ext`, `bialgHom_eq_iff`, `liftPrimBialgHom`, `liftPrimBialgHom_gen`:
    extensionality and primitive-element universal property of `AlphaP.CoordinateRing p`.
  * `scaleBialgHom`, `scaleBialgHom_gen`, `scaleBialgHom_one`, `scaleBialgHom_zero`,
    `scaleBialgHom_mul`, `toConv_scaleBialgHom_zero`, `toConv_scaleBialgHom_add`,
    `scaleBialgHom_injective`: scalar action $t \mapsto c t$ on `AlphaP.CoordinateRing p` and its
    multiplicative and convolution-additive laws.
  * `commGrpScheme`, `commGrpScheme_def`, `commGrpScheme_toGrp`, `scaleCommGrpHom`,
    `scaleCommGrpHom_def`, `scaleCommGrpHom_one`, `scaleCommGrpHom_zero`, `scaleCommGrpHom_mul`,
    `scaleCommGrpHom_add`, `scaleCommGrpHom_injective`: the commutative group scheme $\alpha_{p, R}$
    in `CommGrp (Over (Spec R))` and its scalar endomorphism ring homomorphism.
  * `CommGrpHom`, `CommGrpHom.zero_hom`, `CommGrpHom.add_hom`, `CommGrpHom.neg_hom`,
    `CommGrpHom.sub_hom`, `CommGrpHom.nsmul_hom`, `CommGrpHom.zsmul_hom`, `CommGrpHom.smul_hom`,
    `CommGrpHom.map`, `CommGrpHom.map_hom`, `CommGrpHom.map_id`, `CommGrpHom.map_comp`,
    `CommGrpHom.map_zero`, `CommGrpHom.map_add`, `CommGrpHom.linearEquivOfIso`,
    `CommGrpHom.linearEquivOfIso_apply`, `CommGrpHom.linearEquivOfIso_symm_apply`:
    the `R`-module $\mathrm{Hom}_{R\text{-gp}}(\alpha_{p, R}, G)$ and its `R`-linear functoriality.
  * `eq_smul_gen_of_counit_eq_zero_of_comul_eq_prim`, `exists_scaleBialgHom_eq`,
    `commGrpEndLinearEquiv`, `commGrpEndLinearEquiv_apply`, `finrank_commGrpHom_self`,
    `instNontrivialCommGrpHomSelf`, `instSubsingletonUnitHomCommGrpScheme`,
    `subsingleton_rationalPoints_and_finrank_commGrpHom_self`: endomorphism classification and
    scheme-theoretic vs rational-point sharpness for $\alpha_{p, K}$.
* In `namespace PaperLib.AlgebraicGeometry.AbelianVariety`:
  * `AlphaPHom`, `alphaPHom_def`, `aNumber`, `aNumber_def`, `AlphaPHom.map`, `AlphaPHom.map_def`,
    `AlphaPHom.map_hom`, `AlphaPHom.map_id`, `AlphaPHom.map_comp`, `AlphaPHom.map_one`,
    `AlphaPHom.map_mul`, `AlphaPHom.linearEquivOfIso`, `AlphaPHom.linearEquivOfIso_apply`,
    `AlphaPHom.linearEquivOfIso_symm_apply`, `aNumber_of_iso`,
    `instSubsingletonAlphaPHomTrivial`, `aNumber_trivial`, `alphaPHomProdLinearEquiv`,
    `alphaPHomProdLinearEquiv_apply`, `aNumber_prod`: the `K`-vector space
    $\mathrm{Hom}_{K\text{-gp}}(\alpha_{p, K}, A)$ and Oort's $a$-number $a(A)$.
  * `geometricPTorsion`, `geometricPTorsion_def`, `mem_geometricPTorsion_iff`,
    `instModuleZModGeometricPTorsion`, `coe_smul_geometricPTorsion`, `pRank`, `pRank_def`,
    `geometricPTorsionMap`, `coe_geometricPTorsionMap_apply`, `geometricPTorsionMap_id`,
    `geometricPTorsionMap_comp`, `geometricPTorsionMap_one`, `geometricPTorsionMap_mul`,
    `geometricPTorsionLinearEquivOfIso`, `geometricPTorsionLinearEquivOfIso_apply`,
    `geometricPTorsionLinearEquivOfIso_symm_apply`, `pRank_of_iso`,
    `instSubsingletonGeometricPTorsionTrivial`, `pRank_trivial`,
    `geometricPTorsionProdLinearEquiv`, `geometricPTorsionProdLinearEquiv_apply`, `pRank_prod`,
    `exists_f2_supersingular_and_ordinary_elliptic_pRank`: the $\mathbb{F}_p$-vector space
    $A(\overline{K})[p]$, the geometric $p$-rank $f(A)$, and concrete supersingular/ordinary
    elliptic witnesses over $\mathbb{F}_2$.

## References

* Gilberto B. Almeida Filho, Saeed Tafazolian, Stéfani C. Vieira, *$a$-Numbers, higher Cartier
  ranks and maximality of van der Geer-van der Vlugt curves*, arXiv:2610.17476 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open Opposite WithConv
open scoped CategoryTheory.MonObj

universe u v

/-! ### Part 1: Scalar action and `R`-module of $\alpha_{p, R}$-homomorphisms -/

namespace PaperLib.AlphaP

open TauCeti.AlphaP

section ScaleAction

variable {R : Type u} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]

/-- Two `R`-algebra homomorphisms out of `AlphaP.CoordinateRing p` are equal as soon as they agree
on the generator `AlphaP.gen p`. -/
theorem algHom_ext {A : Type v} [Semiring A] [Algebra R A]
    {φ ψ : CoordinateRing (R := R) p →ₐ[R] A}
    (h : φ (gen (R := R) p) = ψ (gen (R := R) p)) : φ = ψ := by
  apply AlgHom.toLinearMap_injective
  refine (basis (R := R) p).ext fun j ↦ ?_
  rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, basis_apply, map_pow, map_pow, h]

/-- Two `R`-bialgebra homomorphisms out of `AlphaP.CoordinateRing p` are equal as soon as they
agree on the primitive generator `AlphaP.gen p`. -/
@[scoped ext]
theorem bialgHom_ext {H : Type v} [Semiring H] [Bialgebra R H]
    {φ ψ : CoordinateRing (R := R) p →ₐc[R] H}
    (h : φ (gen (R := R) p) = ψ (gen (R := R) p)) : φ = ψ :=
  BialgHom.coe_toAlgHom_injective (algHom_ext p h)

/-- Characterization of equality of `R`-bialgebra homomorphisms out of `AlphaP.CoordinateRing p`
by evaluation on `AlphaP.gen p`. -/
theorem bialgHom_eq_iff {H : Type v} [Semiring H] [Bialgebra R H]
    {φ ψ : CoordinateRing (R := R) p →ₐc[R] H} :
    φ = ψ ↔ φ (gen (R := R) p) = ψ (gen (R := R) p) :=
  ⟨fun h ↦ congrArg (· (gen (R := R) p)) h, bialgHom_ext p⟩

/-- Universal property of `AlphaP.CoordinateRing p`: any primitive `p`-nilpotent element `y` of a
commutative `R`-bialgebra `H` induces a unique `R`-bialgebra homomorphism sending `gen p` to `y`. -/
noncomputable def liftPrimBialgHom {H : Type v} [CommRing H] [Bialgebra R H] (y : H)
    (hy_pow : y ^ p = 0) (hy_counit : Coalgebra.counit (R := R) y = 0)
    (hy_comul : Coalgebra.comul (R := R) y = y ⊗ₜ[R] 1 + 1 ⊗ₜ[R] y) :
    CoordinateRing (R := R) p →ₐc[R] H := by
  let fAlg : CoordinateRing (R := R) p →ₐ[R] H :=
    (AdjoinRoot.liftAlgHom (Polynomial.X ^ p : Polynomial R) (Algebra.ofId R H) y
      (by simp [hy_pow])).comp (adjoinRootEquiv (R := R) p).toAlgHom
  have hf_gen : fAlg (gen (R := R) p) = y := by
    simp [fAlg, adjoinRootEquiv_gen]
  refine BialgHom.ofAlgHom fAlg (algHom_ext p ?_) (algHom_ext p ?_)
  · simp [hf_gen, hy_counit, counit_gen_alphaP]
  · simp [hf_gen, hy_comul, comul_gen_alphaP]

/-- `liftPrimBialgHom` sends the primitive generator `gen p` to `y`. -/
@[simp, grind =]
theorem liftPrimBialgHom_gen {H : Type v} [CommRing H] [Bialgebra R H] (y : H)
    (hy_pow : y ^ p = 0) (hy_counit : Coalgebra.counit (R := R) y = 0)
    (hy_comul : Coalgebra.comul (R := R) y = y ⊗ₜ[R] 1 + 1 ⊗ₜ[R] y) :
    liftPrimBialgHom p y hy_pow hy_counit hy_comul (gen (R := R) p) = y := by
  rw [liftPrimBialgHom, BialgHom.ofAlgHom_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    adjoinRootEquiv_gen, AdjoinRoot.liftAlgHom_root]

/-- Scalar-multiplication `R`-bialgebra endomorphism `[c]* : 𝒪(α_{p, R}) →ₐc[R] 𝒪(α_{p, R})`
sending the primitive coordinate generator `gen p` to `c • gen p`. -/
noncomputable def scaleBialgHom (c : R) :
    CoordinateRing (R := R) p →ₐc[R] CoordinateRing (R := R) p :=
  liftPrimBialgHom p (c • gen (R := R) p)
    (by rw [smul_pow, gen_pow_eq_zero, smul_zero])
    (by rw [LinearMap.map_smul, counit_gen_alphaP, smul_zero])
    (by rw [LinearMap.map_smul, comul_gen_alphaP, smul_add, TensorProduct.smul_tmul',
      TensorProduct.tmul_smul])

/-- `scaleBialgHom p c` scales the coordinate generator `gen p` by `c`. -/
@[simp, grind =]
theorem scaleBialgHom_gen (c : R) :
    scaleBialgHom p c (gen (R := R) p) = c • gen (R := R) p := by
  rw [scaleBialgHom, liftPrimBialgHom_gen]

/-- Scaling by `1 : R` is the identity bialgebra endomorphism of `AlphaP.CoordinateRing p`. -/
@[simp]
theorem scaleBialgHom_one :
    scaleBialgHom (R := R) p 1 = BialgHom.id R (CoordinateRing (R := R) p) := by
  ext
  rw [scaleBialgHom_gen, one_smul, BialgHom.id_apply]

/-- Scaling by `0 : R` is the trivial bialgebra endomorphism `η ∘ ε` of
`AlphaP.CoordinateRing p`. -/
@[simp]
theorem scaleBialgHom_zero :
    scaleBialgHom (R := R) p 0 =
      (Bialgebra.unitBialgHom R (CoordinateRing (R := R) p)).comp
        (Bialgebra.counitBialgHom R (CoordinateRing (R := R) p)) := by
  ext
  rw [scaleBialgHom_gen, zero_smul, BialgHom.comp_apply, Bialgebra.counitBialgHom_apply,
    counit_gen_alphaP, map_zero]

/-- Composition of scalar bialgebra endomorphisms corresponds to multiplication in `R`. -/
@[simp]
theorem scaleBialgHom_mul (c₁ c₂ : R) :
    (scaleBialgHom p c₁).comp (scaleBialgHom p c₂) = scaleBialgHom p (c₁ * c₂) := by
  ext
  rw [BialgHom.comp_apply, scaleBialgHom_gen, map_smul, scaleBialgHom_gen, scaleBialgHom_gen,
    smul_smul, mul_comm]

/-- In the convolution monoid of bialgebra endomorphisms of `AlphaP.CoordinateRing p`, scaling by
`0` is the multiplicative identity `1`. -/
theorem toConv_scaleBialgHom_zero :
    toConv (scaleBialgHom (R := R) p 0) = 1 := by
  rw [scaleBialgHom_zero, BialgHom.convOne_def]

/-- **Convolution additivity of `scaleBialgHom`.** Because `gen p` is primitive, scaling by
`c₁ + c₂` equals the convolution product of scaling by `c₁` and scaling by `c₂`. -/
@[simp]
theorem toConv_scaleBialgHom_add (c₁ c₂ : R) :
    toConv (scaleBialgHom p (c₁ + c₂)) =
      toConv (scaleBialgHom p c₁) * toConv (scaleBialgHom p c₂) := by
  apply ofConv_injective
  ext
  have hmul :
      ((toConv (scaleBialgHom p c₁) * toConv (scaleBialgHom p c₂)).ofConv :
        CoordinateRing (R := R) p →ₐ[R] CoordinateRing (R := R) p) =
      (toConv (scaleBialgHom p c₁).toAlgHom * toConv (scaleBialgHom p c₂).toAlgHom).ofConv :=
    toConv_injective (BialgHom.toAlgHom_convMul _ _)
  change scaleBialgHom p (c₁ + c₂) (gen (R := R) p) =
    ((toConv (scaleBialgHom p c₁) * toConv (scaleBialgHom p c₂)).ofConv :
      CoordinateRing (R := R) p →ₐ[R] CoordinateRing (R := R) p) (gen (R := R) p)
  rw [hmul, show ((toConv (scaleBialgHom p c₁).toAlgHom *
      toConv (scaleBialgHom p c₂).toAlgHom).ofConv) (gen (R := R) p) =
      (toConv (scaleBialgHom p c₁).toAlgHom * toConv (scaleBialgHom p c₂).toAlgHom)
        (gen (R := R) p) from rfl,
    AlgHom.convMul_apply, comul_gen_alphaP, map_add, Algebra.TensorProduct.lift_tmul,
    Algebra.TensorProduct.lift_tmul]
  simp [scaleBialgHom_gen, add_smul]

/-- Over any commutative ring `R` of prime characteristic `p`, `c ↦ scaleBialgHom p c` is
injective because `gen p` is the index-`1` element of the free `R`-basis `AlphaP.basis p`. -/
theorem scaleBialgHom_injective : Function.Injective (scaleBialgHom (R := R) p) := by
  intro c₁ c₂ h
  have hgen : c₁ • gen (R := R) p = c₂ • gen (R := R) p := by
    simpa only [scaleBialgHom_gen] using congrArg (· (gen (R := R) p)) h
  let j₁ : Fin p := ⟨1, (Fact.out : p.Prime).one_lt⟩
  have hb : c₁ • basis (R := R) p j₁ = c₂ • basis (R := R) p j₁ := by
    simpa [j₁, basis_apply] using hgen
  have hc := congrArg ((basis (R := R) p).coord j₁) hb
  simpa only [LinearMap.map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same, smul_eq_mul, mul_one] using hc

end ScaleAction

section CommGrpScheme

variable (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]

/-- The commutative finite locally free group scheme $\alpha_{p, R}$ packaged directly as an object
of `CommGrp (Over (Spec R))`. -/
noncomputable abbrev commGrpScheme : CommGrp (Over (Spec (.of R))) :=
  CommGrp.mk
    (((AlgebraicGeometry.hopfSpec (.of R)).obj
      (op (_root_.CommHopfAlgCat.of R (CoordinateRing (R := R) p)))).X)

/-- Unfolded formula for `AlphaP.commGrpScheme`. -/
theorem commGrpScheme_def :
    commGrpScheme R p =
      CommGrp.mk
        (((AlgebraicGeometry.hopfSpec (.of R)).obj
          (op (_root_.CommHopfAlgCat.of R (CoordinateRing (R := R) p)))).X) := rfl

/-- The underlying `Grp (Over (Spec R))` object of `AlphaP.commGrpScheme R p` is `hopfSpec` of
`AlphaP.CoordinateRing p`. -/
theorem commGrpScheme_toGrp :
    (commGrpScheme R p).toGrp =
      (AlgebraicGeometry.hopfSpec (.of R)).obj
        (op (_root_.CommHopfAlgCat.of R (CoordinateRing (R := R) p))) := rfl

/-- Scalar endomorphism `[c] : α_{p, R} ⟶ α_{p, R}` in `CommGrp (Over (Spec R))` induced via
`hopfSpec` by `AlphaP.scaleBialgHom p c`. -/
noncomputable def scaleCommGrpHom (c : R) : commGrpScheme R p ⟶ commGrpScheme R p :=
  ⟨(AlgebraicGeometry.hopfSpec (.of R)).map
    (_root_.CommHopfAlgCat.ofHom (scaleBialgHom (R := R) p c)).op⟩

/-- Unfolded formula for `AlphaP.scaleCommGrpHom`. -/
theorem scaleCommGrpHom_def (c : R) :
    scaleCommGrpHom R p c =
      ⟨(AlgebraicGeometry.hopfSpec (.of R)).map
        (_root_.CommHopfAlgCat.ofHom (scaleBialgHom (R := R) p c)).op⟩ := by
  rw [scaleCommGrpHom]

private theorem scaleCommGrpHom_hom (c : R) :
    (scaleCommGrpHom R p c).hom =
      (AlgebraicGeometry.hopfSpec (.of R)).map
        (_root_.CommHopfAlgCat.ofHom (scaleBialgHom (R := R) p c)).op := by
  rw [scaleCommGrpHom_def]

private theorem scaleCommGrpHom_over_eq_mapMulEquiv (c : R) :
    (scaleCommGrpHom R p c).hom.hom.hom =
      AlgebraicGeometry.Spec.mapMulEquiv (toConv (scaleBialgHom (R := R) p c).toAlgHom) := by
  rw [scaleCommGrpHom_hom]
  apply Over.OverMorphism.ext
  rw [TauCeti.CommHopfAlgCat.mapMulEquiv_left, ofConv_toConv]
  exact TauCeti.algSpec_map_left_ofAlgHom R (scaleBialgHom (R := R) p c).toAlgHom

/-- Scaling by `1 : R` on `AlphaP.commGrpScheme R p` is the identity morphism. -/
@[simp]
theorem scaleCommGrpHom_one : scaleCommGrpHom R p 1 = 𝟙 (commGrpScheme R p) := by
  apply InducedCategory.hom_ext
  rw [scaleCommGrpHom_hom, scaleBialgHom_one, _root_.CommHopfAlgCat.ofHom_id, op_id,
    CategoryTheory.Functor.map_id, CommGrp.id_hom]

/-- Scaling by `0 : R` on `AlphaP.commGrpScheme R p` is the zero morphism of `CommGrp`. -/
@[simp]
theorem scaleCommGrpHom_zero : scaleCommGrpHom R p 0 = 0 := by
  apply CommGrp.hom_ext
  rw [scaleCommGrpHom_over_eq_mapMulEquiv, CommGrp.zero_hom_hom_hom]
  have h0 : toConv (scaleBialgHom (R := R) p 0).toAlgHom = 1 := by
    apply ofConv_injective
    refine algHom_ext p ?_
    change scaleBialgHom (R := R) p 0 (gen (R := R) p) =
      (1 : WithConv (CoordinateRing (R := R) p →ₐ[R] CoordinateRing (R := R) p)) (gen (R := R) p)
    rw [scaleBialgHom_gen, zero_smul, AlgHom.convOne_apply, counit_gen_alphaP, map_zero]
  rw [h0, map_one]
  rfl

/-- Composition of scalar endomorphisms of `AlphaP.commGrpScheme R p` corresponds to multiplication
in `R`. -/
@[simp, reassoc]
theorem scaleCommGrpHom_mul (c₁ c₂ : R) :
    scaleCommGrpHom R p c₁ ≫ scaleCommGrpHom R p c₂ = scaleCommGrpHom R p (c₁ * c₂) := by
  apply InducedCategory.hom_ext
  rw [CommGrp.comp_hom, scaleCommGrpHom_hom, scaleCommGrpHom_hom, scaleCommGrpHom_hom,
    ← CategoryTheory.Functor.map_comp, ← op_comp, ← _root_.CommHopfAlgCat.ofHom_comp,
    scaleBialgHom_mul, mul_comm]

/-- Addition in `R` corresponds to pointwise group addition of endomorphisms of
`AlphaP.commGrpScheme R p` in the preadditive category `CommGrp (Over (Spec R))`. -/
@[simp]
theorem scaleCommGrpHom_add (c₁ c₂ : R) :
    scaleCommGrpHom R p (c₁ + c₂) = scaleCommGrpHom R p c₁ + scaleCommGrpHom R p c₂ := by
  apply CommGrp.hom_ext
  rw [CommGrp.add_hom_hom_hom, scaleCommGrpHom_over_eq_mapMulEquiv,
    scaleCommGrpHom_over_eq_mapMulEquiv, scaleCommGrpHom_over_eq_mapMulEquiv]
  have hadd : toConv (scaleBialgHom (R := R) p (c₁ + c₂)).toAlgHom =
      toConv (scaleBialgHom (R := R) p c₁).toAlgHom *
        toConv (scaleBialgHom (R := R) p c₂).toAlgHom := by
    rw [← BialgHom.toAlgHom_convMul]
    exact congrArg (fun q ↦ toConv q.ofConv.toAlgHom) (toConv_scaleBialgHom_add p c₁ c₂)
  rw [hadd, map_mul]
  rfl

/-- Scalar action `c ↦ scaleCommGrpHom R p c` is faithful over every commutative ring `R` of prime
characteristic `p`. -/
theorem scaleCommGrpHom_injective : Function.Injective (scaleCommGrpHom R p) := by
  intro c₁ c₂ h
  have hgrp : (AlgebraicGeometry.hopfSpec (.of R)).map
      (_root_.CommHopfAlgCat.ofHom (scaleBialgHom (R := R) p c₁)).op =
    (AlgebraicGeometry.hopfSpec (.of R)).map
      (_root_.CommHopfAlgCat.ofHom (scaleBialgHom (R := R) p c₂)).op := by
    rw [← scaleCommGrpHom_hom, ← scaleCommGrpHom_hom, h]
  have hop := (AlgebraicGeometry.hopfSpec.fullyFaithful (R := CommRingCat.of R)).map_injective hgrp
  have hcat : _root_.CommHopfAlgCat.ofHom (scaleBialgHom (R := R) p c₁) =
      _root_.CommHopfAlgCat.ofHom (scaleBialgHom (R := R) p c₂) :=
    Quiver.Hom.op_inj hop
  exact scaleBialgHom_injective p (congrArg _root_.CommHopfAlgCat.Hom.hom hcat)

end CommGrpScheme

section CommGrpHomModule

variable {R : Type u} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]

/-- The type $\mathrm{Hom}_{R\text{-gp}}(\alpha_{p, R}, G)$ of homomorphisms of commutative group
schemes over `Spec R` from $\alpha_{p, R}$ into `G : CommGrp (Over (Spec R))`, equipped with its
canonical `R`-module structure via precomposition with `AlphaP.scaleCommGrpHom`. -/
@[ext]
structure CommGrpHom (G : CommGrp (Over (Spec (.of R)))) : Type u where
  /-- The underlying morphism `α_{p, R} ⟶ G` in `CommGrp (Over (Spec R))`. -/
  hom : commGrpScheme R p ⟶ G

namespace CommGrpHom

section AlgebraInstances

variable {G : CommGrp (Over (Spec (.of R)))}

/-- Pointwise additive commutative group structure on `AlphaP.CommGrpHom p G`. -/
noncomputable instance instAddCommGroup (G : CommGrp (Over (Spec (.of R)))) :
    AddCommGroup (CommGrpHom p G) where
  zero := ⟨0⟩
  add φ ψ := ⟨φ.hom + ψ.hom⟩
  neg φ := ⟨-φ.hom⟩
  sub φ ψ := ⟨φ.hom - ψ.hom⟩
  nsmul n φ := ⟨n • φ.hom⟩
  zsmul n φ := ⟨n • φ.hom⟩
  add_assoc a b c := CommGrpHom.ext (add_assoc a.hom b.hom c.hom)
  zero_add a := CommGrpHom.ext (zero_add a.hom)
  add_zero a := CommGrpHom.ext (add_zero a.hom)
  nsmul_zero a := CommGrpHom.ext (zero_nsmul a.hom)
  nsmul_succ n a := CommGrpHom.ext (succ_nsmul a.hom n)
  sub_eq_add_neg a b := CommGrpHom.ext (sub_eq_add_neg a.hom b.hom)
  zsmul_zero' a := CommGrpHom.ext (zero_zsmul a.hom)
  zsmul_succ' n a := CommGrpHom.ext (SubNegMonoid.zsmul_succ' n a.hom)
  zsmul_neg' n a := CommGrpHom.ext (SubNegMonoid.zsmul_neg' n a.hom)
  neg_add_cancel a := CommGrpHom.ext (neg_add_cancel a.hom)
  add_comm a b := CommGrpHom.ext (add_comm a.hom b.hom)

@[simp, grind =]
theorem zero_hom : (0 : CommGrpHom p G).hom = 0 := by
  change (⟨0⟩ : CommGrpHom p G).hom = 0; rfl

@[simp, grind =]
theorem add_hom (φ ψ : CommGrpHom p G) : (φ + ψ).hom = φ.hom + ψ.hom := by
  change (⟨φ.hom + ψ.hom⟩ : CommGrpHom p G).hom = φ.hom + ψ.hom; rfl

@[simp, grind =]
theorem neg_hom (φ : CommGrpHom p G) : (-φ).hom = -φ.hom := by
  change (⟨-φ.hom⟩ : CommGrpHom p G).hom = -φ.hom; rfl

@[simp, grind =]
theorem sub_hom (φ ψ : CommGrpHom p G) : (φ - ψ).hom = φ.hom - ψ.hom := by
  change (⟨φ.hom - ψ.hom⟩ : CommGrpHom p G).hom = φ.hom - ψ.hom; rfl

@[simp, grind =]
theorem nsmul_hom (n : ℕ) (φ : CommGrpHom p G) : (n • φ).hom = n • φ.hom := by
  change (⟨n • φ.hom⟩ : CommGrpHom p G).hom = n • φ.hom; rfl

@[simp, grind =]
theorem zsmul_hom (n : ℤ) (φ : CommGrpHom p G) : (n • φ).hom = n • φ.hom := by
  change (⟨n • φ.hom⟩ : CommGrpHom p G).hom = n • φ.hom; rfl

/-- Canonical `R`-module structure on `AlphaP.CommGrpHom p G` given by precomposing with
`AlphaP.scaleCommGrpHom R p c`. -/
noncomputable instance instModule (G : CommGrp (Over (Spec (.of R)))) :
    Module R (CommGrpHom p G) where
  smul c φ := ⟨scaleCommGrpHom R p c ≫ φ.hom⟩
  one_smul φ := CommGrpHom.ext (by
    dsimp only [HSMul.hSMul]
    rw [scaleCommGrpHom_one, Category.id_comp])
  mul_smul c₁ c₂ φ := CommGrpHom.ext (by
    dsimp only [HSMul.hSMul]
    rw [← scaleCommGrpHom_mul, Category.assoc])
  smul_zero c := CommGrpHom.ext (by
    dsimp only [HSMul.hSMul]
    rw [zero_hom, comp_zero])
  smul_add c φ ψ := CommGrpHom.ext (by
    dsimp only [HSMul.hSMul]
    rw [add_hom, Preadditive.comp_add, add_hom])
  add_smul c₁ c₂ φ := CommGrpHom.ext (by
    dsimp only [HSMul.hSMul]
    rw [scaleCommGrpHom_add, Preadditive.add_comp, add_hom])
  zero_smul φ := CommGrpHom.ext (by
    dsimp only [HSMul.hSMul]
    rw [scaleCommGrpHom_zero, zero_comp, zero_hom])

@[simp, grind =]
theorem smul_hom (c : R) (φ : CommGrpHom p G) :
    (c • φ).hom = scaleCommGrpHom R p c ≫ φ.hom := by
  change (⟨scaleCommGrpHom R p c ≫ φ.hom⟩ : CommGrpHom p G).hom = _
  rfl

end AlgebraInstances

/-- Covariant `R`-linear pushforward on `AlphaP.CommGrpHom p` along a morphism `f : G ⟶ H` in
`CommGrp (Over (Spec R))`. -/
noncomputable def map {G H : CommGrp (Over (Spec (.of R)))} (f : G ⟶ H) :
    CommGrpHom p G →ₗ[R] CommGrpHom p H where
  toFun φ := ⟨φ.hom ≫ f⟩
  map_add' φ ψ := CommGrpHom.ext (Preadditive.add_comp _ _ _ φ.hom ψ.hom f)
  map_smul' c φ := CommGrpHom.ext (Category.assoc (scaleCommGrpHom R p c) φ.hom f)

@[simp, grind =]
theorem map_hom {G H : CommGrp (Over (Spec (.of R)))} (f : G ⟶ H) (φ : CommGrpHom p G) :
    (map p f φ).hom = φ.hom ≫ f := by
  rw [map]; rfl

@[simp]
theorem map_id (G : CommGrp (Over (Spec (.of R)))) :
    map p (𝟙 G) = LinearMap.id := by
  refine LinearMap.ext fun φ ↦ CommGrpHom.ext ?_
  rw [map_hom, LinearMap.id_apply, Category.comp_id]

@[simp]
theorem map_comp {G H L : CommGrp (Over (Spec (.of R)))} (f : G ⟶ H) (g : H ⟶ L) :
    map p (f ≫ g) = (map p g).comp (map p f) := by
  refine LinearMap.ext fun φ ↦ CommGrpHom.ext ?_
  rw [map_hom, LinearMap.comp_apply, map_hom, map_hom, Category.assoc]

@[simp]
theorem map_zero (G H : CommGrp (Over (Spec (.of R)))) :
    map p (0 : G ⟶ H) = 0 := by
  refine LinearMap.ext fun φ ↦ CommGrpHom.ext ?_
  rw [map_hom, comp_zero, LinearMap.zero_apply, zero_hom]

@[simp]
theorem map_add {G H : CommGrp (Over (Spec (.of R)))} (f g : G ⟶ H) :
    map p (f + g) = map p f + map p g := by
  refine LinearMap.ext fun φ ↦ CommGrpHom.ext ?_
  rw [map_hom, Preadditive.comp_add, LinearMap.add_apply, add_hom, map_hom, map_hom]

/-- `R`-linear isomorphism `AlphaP.CommGrpHom p G ≃ₗ[R] AlphaP.CommGrpHom p H` induced by an
isomorphism `e : G ≅ H` in `CommGrp (Over (Spec R))`. -/
noncomputable def linearEquivOfIso {G H : CommGrp (Over (Spec (.of R)))} (e : G ≅ H) :
    CommGrpHom p G ≃ₗ[R] CommGrpHom p H :=
  LinearEquiv.ofLinearMap (map p e.hom) (map p e.inv)
    (by rw [← map_comp, e.inv_hom_id, map_id])
    (by rw [← map_comp, e.hom_inv_id, map_id])

@[simp, grind =]
theorem linearEquivOfIso_apply {G H : CommGrp (Over (Spec (.of R)))} (e : G ≅ H)
    (φ : CommGrpHom p G) :
    linearEquivOfIso p e φ = map p e.hom φ := by
  rw [linearEquivOfIso]; rfl

@[simp, grind =]
theorem linearEquivOfIso_symm_apply {G H : CommGrp (Over (Spec (.of R)))} (e : G ≅ H)
    (ψ : CommGrpHom p H) :
    (linearEquivOfIso p e).symm ψ = map p e.inv ψ := by
  rw [linearEquivOfIso]; rfl

end CommGrpHom

export CommGrpHom (instAddCommGroup instModule)

end CommGrpHomModule

/-! ### Part 2: Classification of endomorphisms of $\alpha_{p, K}$ and point sharpness -/

section EndomorphismClassification

private theorem comul_gen_pow_alphaP {R : Type u} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (m : ℕ) :
    Coalgebra.comul (R := R) ((gen (R := R) p) ^ m) = ∑ i ∈ Finset.range (m + 1),
      (m.choose i : R) • (((gen (R := R) p) ^ i) ⊗ₜ[R] ((gen (R := R) p) ^ (m - i))) := by
  have hcomm : Commute (gen (R := R) p ⊗ₜ[R] (1 : CoordinateRing (R := R) p))
      ((1 : CoordinateRing (R := R) p) ⊗ₜ[R] gen (R := R) p) := by
    rw [commute_iff_eq, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul]
  rw [Bialgebra.comul_pow, comul_gen_alphaP, hcomm.add_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow, one_pow,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, ← Nat.cast_comm,
    Nat.cast_smul_eq_nsmul R, nsmul_eq_mul]

private theorem basis_repr_pow_gen {R : Type u} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (i : Fin p) {r : ℕ} (hr : r < p) :
    (basis (R := R) p).repr ((gen (R := R) p) ^ r) i = if i.val = r then 1 else 0 := by
  rw [← basis_apply (R := R) p ⟨r, hr⟩, Module.Basis.repr_self, Finsupp.single_apply]
  simp [Fin.ext_iff]

/-- **Primitive elements of `AlphaP.CoordinateRing p` over a field.** Over a field `K` of prime
characteristic `p`, every element `z ∈ 𝒪(α_{p, K}) ≅ K[t]/(t^p)` satisfying `ε(z) = 0` and
`Δ(z) = z ⊗ 1 + 1 ⊗ z` is a `K`-scalar multiple of `gen p`. -/
theorem eq_smul_gen_of_counit_eq_zero_of_comul_eq_prim {K : Type u} [Field K] (p : ℕ)
    [Fact p.Prime] [CharP K p] {z : CoordinateRing (R := K) p}
    (hε : Coalgebra.counit (R := K) z = 0)
    (hΔ : Coalgebra.comul (R := K) z = z ⊗ₜ[K] 1 + 1 ⊗ₜ[K] z) :
    z = (basis (R := K) p).repr z ⟨1, (Fact.out : p.Prime).one_lt⟩ • gen (R := K) p := by
  have hp : p.Prime := Fact.out
  set b := basis (R := K) p
  set c : Fin p → K := fun j ↦ b.repr z j
  have hz : ∑ j : Fin p, c j • (gen (R := K) p) ^ j.val = z := by
    simpa only [b, c, basis_apply] using b.sum_repr z
  have hc0 : c ⟨0, hp.pos⟩ = 0 := by
    have hsum := congrArg (Coalgebra.counit (R := K)) hz
    rw [hε, map_sum] at hsum
    rw [Finset.sum_eq_single ⟨0, hp.pos⟩] at hsum
    · simpa [Bialgebra.counit_one] using hsum
    · intro j _ hj0
      have hjv : j.val ≠ 0 := fun hv ↦ hj0 (Fin.ext hv)
      rw [LinearMap.map_smul, Bialgebra.counit_pow, counit_gen_alphaP, zero_pow hjv, smul_zero]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hcm : ∀ m : Fin p, 2 ≤ m.val → c m = 0 := by
    intro m hm2
    let i₁ : Fin p := ⟨1, hp.one_lt⟩
    let k : Fin p := ⟨m.val - 1, by omega⟩
    let pair : _root_.TensorProduct K (CoordinateRing (R := K) p)
        (CoordinateRing (R := K) p) →ₗ[K] K :=
      (LinearMap.mul' K K).comp (TensorProduct.map (b.coord i₁) (b.coord k))
    have hpair_tmul : ∀ x y : CoordinateRing (R := K) p,
        pair (x ⊗ₜ[K] y) = b.repr x i₁ * b.repr y k := fun x y ↦ rfl
    have hRHS : pair (z ⊗ₜ[K] 1 + 1 ⊗ₜ[K] z) = 0 := by
      have hk1 : b.repr 1 k = 0 := by
        simpa [k, pow_zero, show m.val - 1 ≠ 0 by omega] using basis_repr_pow_gen p k hp.pos
      have hi1 : b.repr 1 i₁ = 0 := by
        simpa [i₁, pow_zero] using basis_repr_pow_gen p i₁ hp.pos
      rw [map_add, hpair_tmul, hpair_tmul, hk1, hi1, mul_zero, zero_mul, add_zero]
    have hLHS := congrArg pair hΔ
    rw [hRHS, ← hz, map_sum, map_sum] at hLHS
    have hterm : ∀ j : Fin p, pair (Coalgebra.comul (R := K) (c j • (gen (R := K) p) ^ j.val)) =
        if j = m then c m * (m.val : K) else 0 := by
      intro j
      rw [LinearMap.map_smul, LinearMap.map_smul, comul_gen_pow_alphaP, map_sum]
      by_cases hjm : j = m
      · subst hjm
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single 1]
        · have hlt1 : 1 < p := hp.one_lt
          have hlt2 : j.val - 1 < p := by omega
          rw [LinearMap.map_smul, hpair_tmul, basis_repr_pow_gen p i₁ hlt1,
            basis_repr_pow_gen p k hlt2]
          simp [i₁, k, Nat.choose_one_right]
        · intro r hr hr1
          have hr_lt : r < p := lt_of_le_of_lt (Finset.mem_range_succ_iff.mp hr) j.isLt
          rw [LinearMap.map_smul, hpair_tmul, basis_repr_pow_gen p i₁ hr_lt]
          simp [i₁, Ne.symm hr1]
        · intro habs
          exact absurd (Finset.mem_range.mpr (by omega)) habs
      · simp only [hjm, ↓reduceIte, smul_eq_mul, mul_eq_zero]
        right
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hr_le : r ≤ j.val := Finset.mem_range_succ_iff.mp hr
        have hr_lt : r < p := lt_of_le_of_lt hr_le j.isLt
        have hsub_lt : j.val - r < p := Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt
        by_cases hr1 : r = 1
        · subst hr1
          have hne_sub : k.val ≠ j.val - 1 := by
            intro hsub
            apply hjm
            ext
            dsimp only [k] at hsub
            omega
          rw [LinearMap.map_smul, hpair_tmul, basis_repr_pow_gen p k hsub_lt]
          simp [hne_sub]
        · rw [LinearMap.map_smul, hpair_tmul, basis_repr_pow_gen p i₁ hr_lt]
          simp [i₁, Ne.symm hr1]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hLHS
    have hm_ne_zero : (m.val : K) ≠ 0 := by
      rw [ne_eq, CharP.cast_eq_zero_iff K p m.val]
      exact Nat.not_dvd_of_pos_of_lt (by omega) m.isLt
    exact (mul_eq_zero.mp hLHS).resolve_right hm_ne_zero
  conv_lhs => rw [← hz]
  rw [Finset.sum_eq_single ⟨1, hp.one_lt⟩]
  · rw [pow_one]
  · intro j _ hj1
    rcases eq_or_ne j.val 0 with hj0 | hj0
    · have hj_eq : j = ⟨0, hp.pos⟩ := Fin.ext hj0
      rw [hj_eq, hc0, zero_smul]
    · have hj2 : 2 ≤ j.val := by
        have hjv1 : j.val ≠ 1 := fun hv ↦ hj1 (Fin.ext hv)
        omega
      rw [hcm j hj2, zero_smul]
  · intro habs; exact absurd (Finset.mem_univ _) habs

/-- Over a field `K` of prime characteristic `p`, every `K`-bialgebra endomorphism of
`AlphaP.CoordinateRing p` is of the form `AlphaP.scaleBialgHom p c` for a unique `c : K`. -/
theorem exists_scaleBialgHom_eq {K : Type u} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (φ : CoordinateRing (R := K) p →ₐc[K] CoordinateRing (R := K) p) :
    ∃ c : K, scaleBialgHom p c = φ := by
  have hε : Coalgebra.counit (R := K) (φ (gen (R := K) p)) = 0 := by
    rw [CoalgHomClass.counit_comp_apply, counit_gen_alphaP]
  have hΔ : Coalgebra.comul (R := K) (φ (gen (R := K) p)) =
      φ (gen (R := K) p) ⊗ₜ[K] 1 + 1 ⊗ₜ[K] φ (gen (R := K) p) := by
    have hm := CoalgHomClass.map_comp_comul_apply φ (gen (R := K) p)
    rw [comul_gen_alphaP, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul] at hm
    simpa only [BialgHom.coe_toCoalgHom, BialgHom.coe_toLinearMap, map_one] using hm.symm
  refine ⟨(basis (R := K) p).repr (φ (gen (R := K) p)) ⟨1, (Fact.out : p.Prime).one_lt⟩, ?_⟩
  ext
  rw [scaleBialgHom_gen, ← eq_smul_gen_of_counit_eq_zero_of_comul_eq_prim p hε hΔ]

/-- **Classification of `K`-group-scheme endomorphisms of $\alpha_{p, K}$.** Over any field `K` of
prime characteristic `p`, `c ↦ ⟨scaleCommGrpHom K p c⟩` is a `K`-linear isomorphism
`K ≃ₗ[K] AlphaP.CommGrpHom p (AlphaP.commGrpScheme K p)`. -/
noncomputable def commGrpEndLinearEquiv (K : Type u) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    K ≃ₗ[K] CommGrpHom p (commGrpScheme K p) :=
  LinearEquiv.ofBijective
    { toFun := fun c ↦ ⟨scaleCommGrpHom K p c⟩
      map_add' := fun c₁ c₂ ↦ CommGrpHom.ext (scaleCommGrpHom_add K p c₁ c₂)
      map_smul' := fun r c ↦ CommGrpHom.ext (by
        rw [RingHom.id_apply, CommGrpHom.smul_hom, scaleCommGrpHom_mul, smul_eq_mul]) }
    ⟨fun c₁ c₂ h ↦ scaleCommGrpHom_injective K p (congrArg CommGrpHom.hom h), fun ψ ↦ by
      let fOp := (AlgebraicGeometry.hopfSpec.fullyFaithful (R := CommRingCat.of K)).preimage
        ψ.hom.hom
      obtain ⟨c, hc⟩ := exists_scaleBialgHom_eq p fOp.unop.hom
      refine ⟨c, CommGrpHom.ext (InducedCategory.hom_ext ?_)⟩
      change (scaleCommGrpHom K p c).hom = ψ.hom.hom
      rw [scaleCommGrpHom_hom]
      have hfOp : (_root_.CommHopfAlgCat.ofHom (scaleBialgHom (R := K) p c)).op = fOp :=
        Quiver.Hom.unop_inj (_root_.CommHopfAlgCat.hom_ext hc)
      rw [hfOp]
      exact (AlgebraicGeometry.hopfSpec.fullyFaithful (R := CommRingCat.of K)).map_preimage
        ψ.hom.hom⟩

@[simp, grind =]
theorem commGrpEndLinearEquiv_apply (K : Type u) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (c : K) :
    commGrpEndLinearEquiv K p c = ⟨scaleCommGrpHom K p c⟩ := by
  rw [commGrpEndLinearEquiv]; rfl

/-- Over a field `K` of characteristic `p`, `AlphaP.CommGrpHom p (AlphaP.commGrpScheme K p)` is a
finite-dimensional `K`-vector space. -/
instance instModuleFiniteCommGrpHomSelf (K : Type u) [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] :
    Module.Finite K (CommGrpHom p (commGrpScheme K p)) :=
  Module.Finite.equiv (commGrpEndLinearEquiv K p)

/-- Over a field `K` of prime characteristic `p`, the `K`-vector space of group-scheme endomorphisms
$\mathrm{End}_{K\text{-gp}}(\alpha_{p, K})$ has dimension `1`. -/
@[simp]
theorem finrank_commGrpHom_self (K : Type u) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    Module.finrank K (CommGrpHom p (commGrpScheme K p)) = 1 :=
  (commGrpEndLinearEquiv K p).symm.finrank_eq.trans (Module.finrank_self K)

/-- Over a field `K` of prime characteristic `p`, `AlphaP.CommGrpHom p (AlphaP.commGrpScheme K p)`
is nontrivial. -/
instance instNontrivialCommGrpHomSelf (K : Type u) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    Nontrivial (CommGrpHom p (commGrpScheme K p)) :=
  (commGrpEndLinearEquiv K p).symm.toEquiv.nontrivial

/-- **Triviality of rational points of $\alpha_{p, R}$ over a reduced base.** Over any reduced
commutative ring `R` of prime characteristic `p` (in particular any field `K`), the `R`-points
`𝟙_ (Over (Spec R)) ⟶ (AlphaP.commGrpScheme R p).X` form a `Subsingleton`. -/
scoped instance instSubsingletonUnitHomCommGrpScheme (R : Type u) [CommRing R] [IsReduced R] (p : ℕ)
    [Fact p.Prime] [CharP R p] :
    Subsingleton (𝟙_ (Over (Spec (.of R))) ⟶ (commGrpScheme R p).X) := by
  refine ⟨fun f g ↦ ?_⟩
  let S : Over (Spec (.of R)) := (Spec (.of R)).asOver (Spec (.of R))
  let v : S ⟶ 𝟙_ (Over (Spec (.of R))) := toUnit S
  let u : 𝟙_ (Over (Spec (.of R))) ⟶ S :=
    Over.homMk (𝟙 (Spec (.of R))) (by
      change 𝟙 (Spec (.of R)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R R)) = 𝟙 (Spec (.of R))
      rw [Category.id_comp,
        show CommRingCat.ofHom (algebraMap R R) = 𝟙 (CommRingCat.of R) from rfl,
        Spec.map_id])
  have huv : u ≫ v = 𝟙 _ := isTerminalTensorUnit.hom_ext _ _
  have hfg : v ≫ f = v ≫ g := by
    apply (AlgebraicGeometry.Spec.mapMulEquiv
      (R := R) (S := CoordinateRing (R := R) p) (T := R)).symm.injective
    exact Subsingleton.elim _ _
  simpa [← Category.assoc, huv] using congrArg (u ≫ ·) hfg

/-- **Scheme-theoretic vs rational-point sharpness witness for $\alpha_{p, K}$.** Over any field `K`
of prime characteristic `p`, the rational point set `α_{p, K}(K)` is a `Subsingleton` whereas
$\dim_K \mathrm{Hom}_{K\text{-gp}}(\alpha_{p, K}, \alpha_{p, K}) = 1$, proving that
$\alpha_p$-homomorphisms cannot be detected on rational points. -/
theorem subsingleton_rationalPoints_and_finrank_commGrpHom_self (K : Type u) [Field K] (p : ℕ)
    [Fact p.Prime] [CharP K p] :
    Subsingleton (𝟙_ (Over (Spec (.of K))) ⟶ (commGrpScheme K p).X) ∧
      Module.finrank K (CommGrpHom p (commGrpScheme K p)) = 1 :=
  ⟨inferInstance, finrank_commGrpHom_self K p⟩

end EndomorphismClassification

end PaperLib.AlphaP

/-! ### Part 3: Oort's $a$-number and the geometric $p$-rank of abelian varieties -/

namespace PaperLib.AlgebraicGeometry.AbelianVariety

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety
open scoped Hom

noncomputable section

/-! #### Section 3.1: $\alpha_{p, K}$-homomorphisms and the $a$-number -/

section ANumber

variable {K : Type u} [Field K]

/-- The `K`-vector space $\mathrm{Hom}_{K\text{-gp}}(\alpha_{p, K}, A)$ of homomorphisms of
commutative `K`-group schemes from the Frobenius kernel $\alpha_{p, K}$ into an abelian variety `A`
over a field `K` of prime characteristic `p`. -/
abbrev AlphaPHom (p : ℕ) [Fact p.Prime] [CharP K p] (A : AbelianVariety K) : Type u :=
  AlphaP.CommGrpHom p (CommGrp.mk A.toOver)

/-- Unfolded formula for `AbelianVariety.AlphaPHom`. -/
theorem alphaPHom_def (p : ℕ) [Fact p.Prime] [CharP K p] (A : AbelianVariety K) :
    AlphaPHom p A = AlphaP.CommGrpHom p (CommGrp.mk A.toOver) := rfl

/-- **Oort's $a$-number** $a(A) = \dim_K \mathrm{Hom}_{K\text{-gp}}(\alpha_{p, K}, A)$ of an abelian
variety `A` over a field `K` of prime characteristic `p`. -/
def aNumber (p : ℕ) [Fact p.Prime] [CharP K p] (A : AbelianVariety K) : ℕ :=
  Module.finrank K (AlphaPHom p A)

/-- Unfolded formula for `AbelianVariety.aNumber`. -/
theorem aNumber_def (p : ℕ) [Fact p.Prime] [CharP K p] (A : AbelianVariety K) :
    aNumber p A = Module.finrank K (AlphaPHom p A) := by
  rw [aNumber]

/-- Covariant `K`-linear map on `AlphaPHom p` induced by a homomorphism `f : A ⟶ B` of abelian
varieties over `K`. -/
def AlphaPHom.map (p : ℕ) [Fact p.Prime] [CharP K p] {A B : AbelianVariety K} (f : A ⟶ B) :
    AlphaPHom p A →ₗ[K] AlphaPHom p B :=
  AlphaP.CommGrpHom.map p (Hom.toCommGrpHom f)

/-- Unfolded formula for `AlphaPHom.map`. -/
theorem AlphaPHom.map_def (p : ℕ) [Fact p.Prime] [CharP K p] {A B : AbelianVariety K}
    (f : A ⟶ B) :
    AlphaPHom.map p f = AlphaP.CommGrpHom.map p (Hom.toCommGrpHom f) := by
  rw [AlphaPHom.map]

@[simp, grind =]
theorem AlphaPHom.map_hom (p : ℕ) [Fact p.Prime] [CharP K p] {A B : AbelianVariety K}
    (f : A ⟶ B) (φ : AlphaPHom p A) :
    (AlphaPHom.map p f φ).hom = φ.hom ≫ Hom.toCommGrpHom f := by
  rw [AlphaPHom.map_def, AlphaP.CommGrpHom.map_hom]

@[simp]
theorem AlphaPHom.map_id (p : ℕ) [Fact p.Prime] [CharP K p] (A : AbelianVariety K) :
    AlphaPHom.map p (𝟙 A) = LinearMap.id := by
  rw [AlphaPHom.map_def, Hom.toCommGrpHom_id, AlphaP.CommGrpHom.map_id]

@[simp]
theorem AlphaPHom.map_comp (p : ℕ) [Fact p.Prime] [CharP K p] {A B C : AbelianVariety K}
    (f : A ⟶ B) (g : B ⟶ C) :
    AlphaPHom.map p (f ≫ g) = (AlphaPHom.map p g).comp (AlphaPHom.map p f) := by
  rw [AlphaPHom.map_def, AlphaPHom.map_def, AlphaPHom.map_def, Hom.toCommGrpHom_comp,
    AlphaP.CommGrpHom.map_comp]

@[simp]
theorem AlphaPHom.map_one (p : ℕ) [Fact p.Prime] [CharP K p] (A B : AbelianVariety K) :
    AlphaPHom.map p (1 : A ⟶ B) = 0 := by
  rw [AlphaPHom.map_def, Hom.toCommGrpHom_one, AlphaP.CommGrpHom.map_zero]

@[simp]
theorem AlphaPHom.map_mul (p : ℕ) [Fact p.Prime] [CharP K p] {A B : AbelianVariety K}
    (f g : A ⟶ B) :
    AlphaPHom.map p (f * g) = AlphaPHom.map p f + AlphaPHom.map p g := by
  rw [AlphaPHom.map_def, AlphaPHom.map_def, AlphaPHom.map_def, Hom.toCommGrpHom_mul,
    AlphaP.CommGrpHom.map_add]

/-- `K`-linear isomorphism `AlphaPHom p A ≃ₗ[K] AlphaPHom p B` induced by an isomorphism `e : A ≅ B`
of abelian varieties over `K`. -/
def AlphaPHom.linearEquivOfIso (p : ℕ) [Fact p.Prime] [CharP K p] {A B : AbelianVariety K}
    (e : A ≅ B) :
    AlphaPHom p A ≃ₗ[K] AlphaPHom p B :=
  LinearEquiv.ofLinearMap (AlphaPHom.map p e.hom) (AlphaPHom.map p e.inv)
    (by rw [← AlphaPHom.map_comp, e.inv_hom_id, AlphaPHom.map_id])
    (by rw [← AlphaPHom.map_comp, e.hom_inv_id, AlphaPHom.map_id])

@[simp, grind =]
theorem AlphaPHom.linearEquivOfIso_apply (p : ℕ) [Fact p.Prime] [CharP K p]
    {A B : AbelianVariety K} (e : A ≅ B) (φ : AlphaPHom p A) :
    AlphaPHom.linearEquivOfIso p e φ = AlphaPHom.map p e.hom φ := by
  rw [AlphaPHom.linearEquivOfIso]; rfl

@[simp, grind =]
theorem AlphaPHom.linearEquivOfIso_symm_apply (p : ℕ) [Fact p.Prime] [CharP K p]
    {A B : AbelianVariety K} (e : A ≅ B) (ψ : AlphaPHom p B) :
    (AlphaPHom.linearEquivOfIso p e).symm ψ = AlphaPHom.map p e.inv ψ := by
  rw [AlphaPHom.linearEquivOfIso]; rfl

/-- Isomorphic abelian varieties over `K` have equal $a$-numbers. -/
theorem aNumber_of_iso (p : ℕ) [Fact p.Prime] [CharP K p] {A B : AbelianVariety K} (e : A ≅ B) :
    aNumber p A = aNumber p B := by
  rw [aNumber_def, aNumber_def]
  exact (AlphaPHom.linearEquivOfIso p e).finrank_eq

variable (K) in
/-- Every $\alpha_{p, K}$-homomorphism into the trivial zero-dimensional abelian variety `trivial K`
is zero, making `AlphaPHom p (trivial K)` a `Subsingleton`. -/
instance instSubsingletonAlphaPHomTrivial (p : ℕ) [Fact p.Prime] [CharP K p] :
    Subsingleton (AlphaPHom p (trivial K)) :=
  ⟨fun _ _ ↦ AlphaP.CommGrpHom.ext <| CommGrp.hom_ext _ _ <|
    (isTerminalTrivialToOver K).hom_ext _ _⟩

variable (K) in
/-- The $a$-number of the trivial abelian variety `trivial K` vanishes. -/
@[simp]
theorem aNumber_trivial (p : ℕ) [Fact p.Prime] [CharP K p] :
    aNumber p (trivial K) = 0 := by
  rw [aNumber_def]
  exact Module.finrank_zero_of_subsingleton

private theorem isMonHom_eqToHom_prod_toOver_symm (A B : AbelianVariety K) :
    IsMonHom (eqToHom (prod_toOver A B).symm) where
  one_hom := by
    rw [← cancel_mono (eqToHom (prod_toOver A B)), Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id, prod_one]
  mul_hom := by
    simp only [← cancel_mono (eqToHom (prod_toOver A B)), Category.assoc, eqToHom_trans,
      eqToHom_refl, Category.comp_id, prod_mul, tensorHom_comp_tensorHom_assoc, id_tensorHom_id,
      Category.id_comp]

/-- Canonical `K`-linear product decomposition
`AlphaPHom p (A.prod B) ≃ₗ[K] AlphaPHom p A × AlphaPHom p B` projecting onto the two factors. -/
def alphaPHomProdLinearEquiv (p : ℕ) [Fact p.Prime] [CharP K p] (A B : AbelianVariety K) :
    AlphaPHom p (A.prod B) ≃ₗ[K] AlphaPHom p A × AlphaPHom p B :=
  let : IsMonHom (eqToHom (prod_toOver A B).symm) := isMonHom_eqToHom_prod_toOver_symm A B
  LinearEquiv.ofBijective
    ((AlphaPHom.map p (prod.fst A B)).prod (AlphaPHom.map p (prod.snd A B)))
    ⟨fun ξ₁ ξ₂ h ↦ by
      have h1 : ξ₁.hom.hom.hom.hom ≫ (Hom.toCommGrpHom (prod.fst A B)).hom.hom.hom =
          ξ₂.hom.hom.hom.hom ≫ (Hom.toCommGrpHom (prod.fst A B)).hom.hom.hom :=
        congrArg (fun q ↦ q.1.hom.hom.hom.hom) h
      have h2 : ξ₁.hom.hom.hom.hom ≫ (Hom.toCommGrpHom (prod.snd A B)).hom.hom.hom =
          ξ₂.hom.hom.hom.hom ≫ (Hom.toCommGrpHom (prod.snd A B)).hom.hom.hom :=
        congrArg (fun q ↦ q.2.hom.hom.hom.hom) h
      apply AlphaP.CommGrpHom.ext
      apply CommGrp.hom_ext
      rw [← cancel_mono (eqToHom (prod_toOver A B))]
      apply CartesianMonoidalCategory.hom_ext
      · simpa only [Hom.toCommGrpHom_hom_hom_hom, prod.toOverHom_fst, ← Category.assoc] using h1
      · simpa only [Hom.toCommGrpHom_hom_hom_hom, prod.toOverHom_snd, ← Category.assoc] using h2,
    fun q ↦ by
      refine ⟨⟨CommGrp.homMk
        (CartesianMonoidalCategory.lift q.1.hom.hom.hom.hom q.2.hom.hom.hom.hom ≫
          eqToHom (prod_toOver A B).symm)⟩, ?_⟩
      apply Prod.ext <;> apply AlphaP.CommGrpHom.ext <;> apply CommGrp.hom_ext
      · rw [LinearMap.prod_apply]
        dsimp only [Function.prod]
        rw [AlphaPHom.map_hom]
        change (CommGrp.homMk _).hom.hom.hom ≫ (Hom.toCommGrpHom (prod.fst A B)).hom.hom.hom =
          q.1.hom.hom.hom.hom
        rw [CommGrp.homMk_hom_hom_hom, Hom.toCommGrpHom_hom_hom_hom, prod.toOverHom_fst,
          Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, lift_fst]
      · rw [LinearMap.prod_apply]
        dsimp only [Function.prod]
        rw [AlphaPHom.map_hom]
        change (CommGrp.homMk _).hom.hom.hom ≫ (Hom.toCommGrpHom (prod.snd A B)).hom.hom.hom =
          q.2.hom.hom.hom.hom
        rw [CommGrp.homMk_hom_hom_hom, Hom.toCommGrpHom_hom_hom_hom, prod.toOverHom_snd,
          Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, lift_snd]⟩

@[simp, grind =]
theorem alphaPHomProdLinearEquiv_apply (p : ℕ) [Fact p.Prime] [CharP K p]
    (A B : AbelianVariety K) (ξ : AlphaPHom p (A.prod B)) :
    alphaPHomProdLinearEquiv p A B ξ =
      (AlphaPHom.map p (prod.fst A B) ξ, AlphaPHom.map p (prod.snd A B) ξ) := by
  rw [alphaPHomProdLinearEquiv]; rfl

/-- Additivity of the $a$-number across binary products of abelian varieties when the factor
$\alpha_p$-homomorphism spaces are finite-dimensional over `K`. -/
theorem aNumber_prod (p : ℕ) [Fact p.Prime] [CharP K p] (A B : AbelianVariety K)
    [Module.Finite K (AlphaPHom p A)] [Module.Finite K (AlphaPHom p B)] :
    aNumber p (A.prod B) = aNumber p A + aNumber p B := by
  rw [aNumber_def, aNumber_def, aNumber_def, (alphaPHomProdLinearEquiv p A B).finrank_eq,
    Module.finrank_prod]

end ANumber

/-! #### Section 3.2: Geometric $p$-torsion $A(\overline{K})[p]$ and the $p$-rank -/

section PRank

variable {K : Type u} [Field K]

/-- The **geometric $p$-torsion subgroup** $A(\overline{K})[p]$ of an abelian variety `A` over `K`:
the kernel of `p • ·` on the additive group `RationalPoints (A.baseChange (AlgebraicClosure K))`. -/
def geometricPTorsion (p : ℕ) (A : AbelianVariety K) :
    AddSubgroup
      (PointGroup (A.baseChange (AlgebraicClosure K))
        (𝟙_ (Over (Spec (.of (AlgebraicClosure K)))))) :=
  AddMonoidHom.ker (nsmulAddMonoidHom p)

/-- Unfolded formula for `AbelianVariety.geometricPTorsion`. -/
theorem geometricPTorsion_def (p : ℕ) (A : AbelianVariety K) :
    geometricPTorsion p A =
      AddMonoidHom.ker
        (nsmulAddMonoidHom (α := RationalPoints (A.baseChange (AlgebraicClosure K))) p) := by
  rw [geometricPTorsion]

/-- A geometric point `x ∈ A(K̄)` belongs to `geometricPTorsion p A` if and only if `p • x = 0`. -/
@[simp, grind =]
theorem mem_geometricPTorsion_iff {p : ℕ} {A : AbelianVariety K}
    {x : RationalPoints (A.baseChange (AlgebraicClosure K))} :
    x ∈ geometricPTorsion p A ↔ p • x = 0 := by
  rw [geometricPTorsion_def, AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply]

/-- Canonical `ZMod p`-module structure on `↥(geometricPTorsion p A)`, viewing the `p`-torsion
subgroup $A(\overline{K})[p]$ as a module over $\mathbb{Z}/p\mathbb{Z}$ (an $\mathbb{F}_p$-vector
space when `p` is prime). -/
instance instModuleZModGeometricPTorsion (p : ℕ) (A : AbelianVariety K) :
    Module (ZMod p) ↥(geometricPTorsion p A) :=
  AddCommGroup.zmodModule fun x ↦ Subtype.ext (by
    rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero]
    exact mem_geometricPTorsion_iff.mp x.property)

@[simp, grind =]
theorem coe_smul_geometricPTorsion {p : ℕ} [NeZero p] {A : AbelianVariety K} (c : ZMod p)
    (x : geometricPTorsion p A) :
    ((c • x : geometricPTorsion p A) : RationalPoints (A.baseChange (AlgebraicClosure K))) =
      c.val • (x : RationalPoints (A.baseChange (AlgebraicClosure K))) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
  exact AddSubgroup.coe_nsmul _ _ _

/-- The **geometric $p$-rank** $f(A) = \dim_{\mathbb{F}_p} A(\overline{K})[p]$ of an abelian variety
`A` over `K` at a prime `p`. -/
def pRank (p : ℕ) [Fact p.Prime] (A : AbelianVariety K) : ℕ :=
  Module.finrank (ZMod p) ↥(geometricPTorsion p A)

/-- Unfolded formula for `AbelianVariety.pRank`. -/
theorem pRank_def (p : ℕ) [Fact p.Prime] (A : AbelianVariety K) :
    pRank p A = Module.finrank (ZMod p) ↥(geometricPTorsion p A) := by
  rw [pRank]

/-- Functorial $\mathbb{F}_p$-linear map $A(\overline{K})[p] \to B(\overline{K})[p]$ induced by a
homomorphism `f : A ⟶ B` of abelian varieties over `K`. -/
def geometricPTorsionMap (p : ℕ) [Fact p.Prime] {A B : AbelianVariety K} (f : A ⟶ B) :
    ↥(geometricPTorsion p A) →ₗ[ZMod p] ↥(geometricPTorsion p B) :=
  (AddMonoidHom.mk'
    (fun x ↦ ⟨RationalPoints.map (Hom.baseChange f (AlgebraicClosure K)) x.val, by
      rw [mem_geometricPTorsion_iff, ← map_nsmul, mem_geometricPTorsion_iff.mp x.property,
          map_zero]⟩)
    (fun x y ↦ Subtype.ext (map_add _ x.val y.val))).toZModLinearMap p

@[simp, grind =]
theorem coe_geometricPTorsionMap_apply (p : ℕ) [Fact p.Prime] {A B : AbelianVariety K}
    (f : A ⟶ B) (x : geometricPTorsion p A) :
    (geometricPTorsionMap p f x : RationalPoints (B.baseChange (AlgebraicClosure K))) =
      RationalPoints.map (Hom.baseChange f (AlgebraicClosure K)) x := by
  rw [geometricPTorsionMap]; rfl

@[simp]
theorem geometricPTorsionMap_id (p : ℕ) [Fact p.Prime] (A : AbelianVariety K) :
    geometricPTorsionMap p (𝟙 A) = LinearMap.id := by
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  simp

@[simp]
theorem geometricPTorsionMap_comp (p : ℕ) [Fact p.Prime] {A B C : AbelianVariety K}
    (f : A ⟶ B) (g : B ⟶ C) :
    geometricPTorsionMap p (f ≫ g) =
      (geometricPTorsionMap p g).comp (geometricPTorsionMap p f) := by
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  simp

@[simp]
theorem geometricPTorsionMap_one (p : ℕ) [Fact p.Prime] (A B : AbelianVariety K) :
    geometricPTorsionMap p (1 : A ⟶ B) = 0 := by
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  simp [PointGroup.map_one, RationalPoints.map_def]

@[simp]
theorem geometricPTorsionMap_mul (p : ℕ) [Fact p.Prime] {A B : AbelianVariety K}
    (f g : A ⟶ B) :
    geometricPTorsionMap p (f * g) =
      geometricPTorsionMap p f + geometricPTorsionMap p g := by
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  simp [PointGroup.map_mul, RationalPoints.map_def]

/-- $\mathbb{F}_p$-linear isomorphism $A(\overline{K})[p] \simeq_{\mathbb{F}_p} B(\overline{K})[p]$
induced by an isomorphism `e : A ≅ B` of abelian varieties over `K`. -/
def geometricPTorsionLinearEquivOfIso (p : ℕ) [Fact p.Prime] {A B : AbelianVariety K}
    (e : A ≅ B) :
    ↥(geometricPTorsion p A) ≃ₗ[ZMod p] ↥(geometricPTorsion p B) :=
  LinearEquiv.ofLinearMap (geometricPTorsionMap p e.hom) (geometricPTorsionMap p e.inv)
    (by rw [← geometricPTorsionMap_comp, e.inv_hom_id, geometricPTorsionMap_id])
    (by rw [← geometricPTorsionMap_comp, e.hom_inv_id, geometricPTorsionMap_id])

@[simp, grind =]
theorem geometricPTorsionLinearEquivOfIso_apply (p : ℕ) [Fact p.Prime] {A B : AbelianVariety K}
    (e : A ≅ B) (x : geometricPTorsion p A) :
    geometricPTorsionLinearEquivOfIso p e x = geometricPTorsionMap p e.hom x := by
  rw [geometricPTorsionLinearEquivOfIso]; rfl

@[simp, grind =]
theorem geometricPTorsionLinearEquivOfIso_symm_apply (p : ℕ) [Fact p.Prime]
    {A B : AbelianVariety K} (e : A ≅ B) (y : geometricPTorsion p B) :
    (geometricPTorsionLinearEquivOfIso p e).symm y = geometricPTorsionMap p e.inv y := by
  rw [geometricPTorsionLinearEquivOfIso]; rfl

/-- Isomorphic abelian varieties over `K` have equal geometric $p$-ranks. -/
theorem pRank_of_iso (p : ℕ) [Fact p.Prime] {A B : AbelianVariety K} (e : A ≅ B) :
    pRank p A = pRank p B := by
  rw [pRank_def, pRank_def]
  exact (geometricPTorsionLinearEquivOfIso p e).finrank_eq

variable (K) in
/-- Geometric `p`-torsion of the trivial abelian variety `trivial K` is a `Subsingleton`. -/
instance instSubsingletonGeometricPTorsionTrivial (p : ℕ) :
    Subsingleton ↥(geometricPTorsion p (trivial K)) := by
  have : Subsingleton (RationalPoints (trivial (AlgebraicClosure K))) :=
    ⟨fun _ _ ↦ PointGroup.ext ((isTerminalTrivialToOver (AlgebraicClosure K)).hom_ext _ _)⟩
  have : Subsingleton (RationalPoints ((trivial K).baseChange (AlgebraicClosure K))) :=
    (RationalPoints.ofIso (baseChangeTrivialIso K (AlgebraicClosure K))).toEquiv.subsingleton
  infer_instance

variable (K) in
/-- The geometric $p$-rank of the trivial abelian variety `trivial K` vanishes. -/
@[simp]
theorem pRank_trivial (p : ℕ) [Fact p.Prime] :
    pRank p (trivial K) = 0 := by
  rw [pRank_def]
  exact Module.finrank_zero_of_subsingleton

private def rationalPointsBaseChangeProdAddEquiv (A B : AbelianVariety K) (L : Type u)
    [Field L] [Algebra K L] :
    RationalPoints ((A.prod B).baseChange L) ≃+
      RationalPoints (A.baseChange L) × RationalPoints (B.baseChange L) where
  toFun x :=
    (RationalPoints.map (Hom.baseChange (prod.fst A B) L) x,
      RationalPoints.map (Hom.baseChange (prod.snd A B) L) x)
  invFun q :=
    let T := 𝟙_ (Over (Spec (.of L)))
    PointGroup.ofPoint <| (baseChangePointMulEquiv (A.prod B) L T).symm <|
      CartesianMonoidalCategory.lift
        (baseChangePointMulEquiv A L T (PointGroup.toPoint q.1))
        (baseChangePointMulEquiv B L T (PointGroup.toPoint q.2)) ≫
      eqToHom (prod_toOver A B).symm
  left_inv x := by
    let T := 𝟙_ (Over (Spec (.of L)))
    apply PointGroup.ext
    apply (baseChangePointMulEquiv (A.prod B) L T).injective
    rw [PointGroup.toPoint_ofPoint, MulEquiv.apply_symm_apply, RationalPoints.toPoint_map,
      RationalPoints.toPoint_map, baseChangePointMulEquiv_postcomp,
      baseChangePointMulEquiv_postcomp, prod.toOverHom_fst, prod.toOverHom_snd,
      ← Category.assoc, ← Category.assoc, ← comp_lift, lift_fst_snd, Category.comp_id,
      Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  right_inv q := by
    let T := 𝟙_ (Over (Spec (.of L)))
    apply Prod.ext <;> apply PointGroup.ext
    · apply (baseChangePointMulEquiv A L T).injective
      rw [RationalPoints.toPoint_map, baseChangePointMulEquiv_postcomp, PointGroup.toPoint_ofPoint,
        MulEquiv.apply_symm_apply, prod.toOverHom_fst, Category.assoc, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp, lift_fst]
    · apply (baseChangePointMulEquiv B L T).injective
      rw [RationalPoints.toPoint_map, baseChangePointMulEquiv_postcomp, PointGroup.toPoint_ofPoint,
        MulEquiv.apply_symm_apply, prod.toOverHom_snd, Category.assoc, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp, lift_snd]
  map_add' x y := Prod.ext (map_add _ x y) (map_add _ x y)

/-- Canonical $\mathbb{F}_p$-linear product decomposition
`↥(geometricPTorsion p (A.prod B)) ≃ₗ[ZMod p] ↥(geometricPTorsion p A) × ↥(geometricPTorsion p B)`.
-/
def geometricPTorsionProdLinearEquiv (p : ℕ) [Fact p.Prime] (A B : AbelianVariety K) :
    ↥(geometricPTorsion p (A.prod B)) ≃ₗ[ZMod p]
      ↥(geometricPTorsion p A) × ↥(geometricPTorsion p B) :=
  LinearEquiv.ofBijective
    ((geometricPTorsionMap p (prod.fst A B)).prod (geometricPTorsionMap p (prod.snd A B)))
    ⟨fun x y h ↦ Subtype.ext <|
      (rationalPointsBaseChangeProdAddEquiv A B (AlgebraicClosure K)).injective <|
        Prod.ext
          (by simpa [rationalPointsBaseChangeProdAddEquiv] using congrArg (fun q ↦ q.1.val) h)
          (by simpa [rationalPointsBaseChangeProdAddEquiv] using congrArg (fun q ↦ q.2.val) h),
    fun q ↦ by
      refine ⟨⟨(rationalPointsBaseChangeProdAddEquiv A B (AlgebraicClosure K)).symm
          (q.1.val, q.2.val),
        by
          rw [mem_geometricPTorsion_iff, ← map_nsmul, Prod.smul_mk,
            mem_geometricPTorsion_iff.mp q.1.property, mem_geometricPTorsion_iff.mp q.2.property,
            Prod.mk_zero_zero, map_zero]⟩, ?_⟩
      have hr := (rationalPointsBaseChangeProdAddEquiv A B (AlgebraicClosure K)).apply_symm_apply
        (q.1.val, q.2.val)
      exact Prod.ext (Subtype.ext (congrArg Prod.fst hr)) (Subtype.ext (congrArg Prod.snd hr))⟩

@[simp, grind =]
theorem geometricPTorsionProdLinearEquiv_apply (p : ℕ) [Fact p.Prime] (A B : AbelianVariety K)
    (x : geometricPTorsion p (A.prod B)) :
    geometricPTorsionProdLinearEquiv p A B x =
      (geometricPTorsionMap p (prod.fst A B) x, geometricPTorsionMap p (prod.snd A B) x) := by
  rw [geometricPTorsionProdLinearEquiv]; rfl

/-- Additivity of the geometric $p$-rank across binary products of abelian varieties when the factor
geometric `p`-torsion subgroups are finite. -/
theorem pRank_prod (p : ℕ) [Fact p.Prime] (A B : AbelianVariety K)
    [Finite ↥(geometricPTorsion p A)] [Finite ↥(geometricPTorsion p B)] :
    pRank p (A.prod B) = pRank p A + pRank p B := by
  have : Module.Finite (ZMod p) ↥(geometricPTorsion p A) := Module.Finite.of_finite
  have : Module.Finite (ZMod p) ↥(geometricPTorsion p B) := Module.Finite.of_finite
  rw [pRank_def, pRank_def, pRank_def, (geometricPTorsionProdLinearEquiv p A B).finrank_eq,
    Module.finrank_prod]

end PRank

/-! #### Section 3.3: Concrete supersingular and ordinary elliptic witnesses over $\mathbb{F}_2$ -/

section Witnesses

private theorem two_eq_zero_algClosure_f2 : (2 : AlgebraicClosure (ZMod 2)) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))) 2,
    show (2 : ZMod 2) = 0 from rfl, map_zero]

/-- Concrete domain-authentic benchmark over $\mathbb{F}_2$ (`p = 2`):
1. The supersingular elliptic curve $E_{\mathrm{ss}} : Y^2 + Y = X^3$ over $\mathbb{F}_2$ is a
   `1`-dimensional abelian variety with `pRank 2 E_ss = 0`.
2. The ordinary elliptic curve $E_{\mathrm{ord}} : Y^2 + X Y = X^3 + 1$ over $\mathbb{F}_2$ is a
   `1`-dimensional abelian variety with `pRank 2 E_ord = 1`, and its square
   `E_ord.prod E_ord` has dimension `2` and `pRank 2 (E_ord.prod E_ord) = 2`. -/
theorem exists_f2_supersingular_and_ordinary_elliptic_pRank :
    ∃ (E_ss E_ord : AbelianVariety (ZMod 2)),
      E_ss.dim = 1 ∧ pRank 2 E_ss = 0 ∧
      E_ord.dim = 1 ∧ pRank 2 E_ord = 1 ∧
      (E_ord.prod E_ord).dim = 2 ∧ pRank 2 (E_ord.prod E_ord) = 2 := by
  classical
  let L := AlgebraicClosure (ZMod 2)
  have h2L : (2 : L) = 0 := two_eq_zero_algClosure_f2
  let W_ss : WeierstrassCurve (ZMod 2) := ⟨0, 0, 1, 0, 0⟩
  have hΔ_ss : W_ss.Δ ≠ 0 := by decide
  have hW_ss : W_ss.IsElliptic := ⟨Ne.isUnit hΔ_ss⟩
  let E_ss : AbelianVariety (ZMod 2) := @WeierstrassCurve.toAbelianVariety (ZMod 2) _ W_ss hW_ss
  have hdim_ss : E_ss.dim = 1 := @WeierstrassCurve.dim_toAbelianVariety (ZMod 2) _ W_ss hW_ss
  let W_ssL : WeierstrassCurve L := W_ss.map (algebraMap (ZMod 2) L)
  have hW_ssL : W_ssL.IsElliptic := by
    let _ := hW_ss
    infer_instance
  let e_ss : RationalPoints (E_ss.baseChange L) ≃+ W_ssL.toAffine.Point :=
    (RationalPoints.ofIso (@WeierstrassCurve.toAbelianVarietyBaseChangeIso (ZMod 2) _ W_ss hW_ss L
      _ _)).symm.trans (@toAbelianVarietyRationalPointsAddEquiv L _ _ W_ssL hW_ssL)
  have : Subsingleton ↥(geometricPTorsion 2 E_ss) := by
    refine ⟨fun u v ↦ Subtype.ext <| e_ss.injective ?_⟩
    have hzero : ∀ Q : W_ssL.toAffine.Point, 2 • Q = 0 → Q = 0 := by
      rintro (_ | ⟨x, y, hns⟩) hQ
      · rfl
      · rw [two_nsmul, add_eq_zero_iff_eq_neg, WeierstrassCurve.Affine.Point.neg_some] at hQ
        injection hQ with _ hy
        have h10 : (1 : L) = 0 := by
          have hy' : y = -y - 0 * x - 1 := by
            simpa [W_ssL, W_ss, WeierstrassCurve.Affine.negY] using hy
          calc (1 : L) = (y - (-y - 0 * x - 1)) - (2 : L) * y := by ring
            _ = 0 := by rw [← hy', sub_self, h2L, zero_mul, sub_zero]
        exact False.elim (one_ne_zero h10)
    have hu := hzero (e_ss u.val)
        (by rw [← map_nsmul, mem_geometricPTorsion_iff.mp u.property, map_zero])
    have hv := hzero (e_ss v.val)
        (by rw [← map_nsmul, mem_geometricPTorsion_iff.mp v.property, map_zero])
    exact hu.trans hv.symm
  have hpRank_ss : pRank 2 E_ss = 0 := by
    rw [pRank_def]
    exact Module.finrank_zero_of_subsingleton
  let W_ord : WeierstrassCurve (ZMod 2) := ⟨1, 0, 0, 0, 1⟩
  have hΔ_ord : W_ord.Δ ≠ 0 := by decide
  have hW_ord : W_ord.IsElliptic := ⟨Ne.isUnit hΔ_ord⟩
  let E_ord : AbelianVariety (ZMod 2) := @WeierstrassCurve.toAbelianVariety (ZMod 2) _ W_ord hW_ord
  have hdim_ord : E_ord.dim = 1 := @WeierstrassCurve.dim_toAbelianVariety (ZMod 2) _ W_ord hW_ord
  let W_ordL : WeierstrassCurve L := W_ord.map (algebraMap (ZMod 2) L)
  have hW_ordL : W_ordL.IsElliptic := by
    let _ := hW_ord
    infer_instance
  let e_ord : RationalPoints (E_ord.baseChange L) ≃+ W_ordL.toAffine.Point :=
    (RationalPoints.ofIso (@WeierstrassCurve.toAbelianVarietyBaseChangeIso (ZMod 2) _ W_ord hW_ord
      L _ _)).symm.trans (@toAbelianVarietyRationalPointsAddEquiv L _ _ W_ordL hW_ordL)
  have hns01 : W_ordL.toAffine.Nonsingular 0 1 := by
    rw [WeierstrassCurve.Affine.nonsingular_iff]
    refine ⟨?_, Or.inl ?_⟩
    · rw [WeierstrassCurve.Affine.equation_iff]
      simp [W_ordL, W_ord]
    · simp [W_ordL, W_ord]
  let P₀ : W_ordL.toAffine.Point := .some 0 1 hns01
  have hP₀_two : 2 • P₀ = 0 := by
    rw [two_nsmul, add_eq_zero_iff_eq_neg, WeierstrassCurve.Affine.Point.neg_some,
      WeierstrassCurve.Affine.Point.some.injEq]
    refine ⟨rfl, ?_⟩
    simp only [W_ordL, W_ord, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃, map_one, map_zero,
      WeierstrassCurve.Affine.negY, mul_zero, sub_zero]
    calc (1 : L) = -1 + (2 : L) := by ring
      _ = -1 := by rw [h2L, add_zero]
  have hclass_ord : ∀ Q : W_ordL.toAffine.Point, 2 • Q = 0 → Q = 0 ∨ Q = P₀ := by
    rintro (_ | ⟨x, y, hns⟩) hQ
    · exact Or.inl rfl
    · right
      rw [two_nsmul, add_eq_zero_iff_eq_neg, WeierstrassCurve.Affine.Point.neg_some] at hQ
      injection hQ with _ hy
      have hx0 : x = 0 := by
        have hy' : y = -y - 1 * x - 0 := by
          simpa [W_ordL, W_ord, WeierstrassCurve.Affine.negY] using hy
        calc x = (y - (-y - 1 * x - 0)) - (2 : L) * y := by ring
          _ = 0 := by rw [← hy', sub_self, h2L, zero_mul, sub_zero]
      subst hx0
      have heq := (W_ordL.toAffine.equation_iff 0 y).mp hns.1
      have hy_sq : (y - 1) ^ 2 = 0 := by
        have heq' : y ^ 2 = 1 := by simpa [W_ordL, W_ord] using heq
        calc (y - 1) ^ 2 = (y ^ 2 - 1) - (2 : L) * y + (2 : L) := by ring
          _ = 0 := by rw [heq', h2L]; ring
      have hy1 : y = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hy_sq)
      subst hy1
      rfl
  let v₀ : geometricPTorsion 2 E_ord :=
    ⟨e_ord.symm P₀, by rw [mem_geometricPTorsion_iff, ← map_nsmul, hP₀_two, map_zero]⟩
  have hv₀_ne : v₀ ≠ 0 := by
    intro hv0
    have hP0 : P₀ = 0 := by
      simpa [v₀] using congrArg e_ord (congrArg Subtype.val hv0)
    nomatch hP0
  have hspan_ord : ∀ w : geometricPTorsion 2 E_ord, ∃ c : ZMod 2, c • v₀ = w := by
    intro w
    rcases hclass_ord (e_ord w.val)
      (by rw [← map_nsmul, mem_geometricPTorsion_iff.mp w.property, map_zero]) with hw0 | hwP
    · refine ⟨0, Subtype.ext ?_⟩
      rw [zero_smul, AddSubgroup.coe_zero]
      exact e_ord.injective (by simpa using hw0.symm)
    · refine ⟨1, Subtype.ext ?_⟩
      rw [one_smul]
      exact e_ord.injective (by simpa [v₀] using hwP.symm)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let eSpan : ZMod 2 ≃ₗ[ZMod 2] ↥(geometricPTorsion 2 E_ord) :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton (ZMod 2) _ v₀)
      ⟨fun c₁ c₂ hc ↦ by
        have hsub : (c₁ - c₂) • v₀ = 0 := by
          rw [sub_smul, sub_eq_zero]
          simpa using hc
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv₀_ne), hspan_ord⟩
  have : Finite ↥(geometricPTorsion 2 E_ord) := Finite.of_equiv (ZMod 2) eSpan.toEquiv
  have hpRank_ord : pRank 2 E_ord = 1 := by
    rw [pRank_def]
    exact eSpan.symm.finrank_eq.trans (Module.finrank_self (ZMod 2))
  have hdim_prod : (E_ord.prod E_ord).dim = 2 := by
    rw [dim_prod, hdim_ord]
    norm_num
  have hpRank_prod : pRank 2 (E_ord.prod E_ord) = 2 := by
    rw [pRank_prod, hpRank_ord]
  exact ⟨E_ss, E_ord, hdim_ss, hpRank_ss, hdim_ord, hpRank_ord, hdim_prod, hpRank_prod⟩

end Witnesses

end

end PaperLib.AlgebraicGeometry.AbelianVariety
