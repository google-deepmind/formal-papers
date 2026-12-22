module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.ParabolicCoord
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Basic
public import TauCeti.CategoryTheory.Monoidal.Mod.Basic
import Mathlib.RingTheory.FiniteStability
import TauCeti.RingTheory.FiniteType.PointSeparation
import TauCeti.RingTheory.TensorProduct.IsDomain

/-!
# Affine Spectrum Topology and Conjugated Action on `G × G`

Connects the matrix-tuple Zariski topology `D.pointsTupleTopology K 2` on `G_D(K) × G_D(K)` with
the spectrum of `O(G_D/K) ⊗ O(G_D/K)`, proves irreducibility of `G_D(K) × G_D(K)`, establishes a
rational-invariant obstruction to an open diagonal Borel orbit on `(G_D / P_J)²`, and builds the
conjugated `(B × P_J × P_J)`-coaction on `O(G_D × G_D)` centered at `(h₀, h₁)` whose orbit map at
the identity is `Spec.map (D.orbitAlgHom K J h₀ h₁)`.

## Main declarations

Under `TauCeti.DynkinType.ChevalleyDatum`:
- `doubleSpaceRing`, `instFiniteTypeDoubleSpaceRing`, `doubleActionRing`,
  `instFiniteTypeDoubleActionRing`: finite-type coordinate Hopf algebras of `G × G` and
  `B × P_J × P_J`.
- `doubleCoordHom`, `doubleCoordHom_tmul`, `doubleCoordPoint`, `doubleCoordPoint_asIdeal`,
  `doubleCoordPoint_injective`, `range_doubleCoordPoint_eq_closedPoints`,
  `pointsTupleTopology_two_eq_induced`, `isOpen_of_isLocallyClosed_iff_preimage`: closed-point
  embedding and Zariski topology match.
- `irreducibleSpace_pointsTupleTwo`, `not_hasOpenBorelDoubleFlagOrbit_of_rationalInvariant`:
  irreducibility of `G × G` and rational-invariant obstruction over an algebraically closed field
  of characteristic `0`.
- `bialgBorelFactor`, `bialgParabolicLeft`, `bialgParabolicRight`, `doubleCoact`,
  `doubleSchemeModObj`, `orbitAlgHom`, `mapValue_orbitAlgHom_includeLeft`,
  `mapValue_orbitAlgHom_includeRight`, `counit_comp_orbitAlgHom`, `orbitMap_left_eq_specMap`,
  `preimage_orbit_eq_rightTranslate`: conjugated action, orbit comorphism, and closed-point orbit.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  Opposite WithConv
open PaperLib.AlgebraicGeometry.SphericalFlagVariety.ChevalleyParabolic
open scoped TensorProduct

namespace TauCeti.DynkinType.ChevalleyDatum

private theorem ker_algHom_field_isMaximal {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (f : A →ₐ[K] K) : (RingHom.ker (f : A →+* K)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (f : A →+* K) fun c ↦ ⟨algebraMap K A c, by simp⟩

/-- For a bialgebra morphism `f : H →ₐc[K] A`, applying `Δ_A` to `f` equals the convolution
product `(includeLeft ∘ f) * (includeRight ∘ f)` in `WithConv (H →ₐ[K] A ⊗ A)`. -/
private theorem mapValue_comul_bialgHom {K H A : Type*} [Field K] [CommRing H] [HopfAlgebra K H]
    [CommRing A] [HopfAlgebra K A] (f : H →ₐc[K] A) :
    AlgHom.mapValue (Bialgebra.comulAlgHom K A) (toConv f.toAlgHom) =
      toConv (Algebra.TensorProduct.includeLeft.comp f.toAlgHom) *
        toConv ((Algebra.TensorProduct.includeRight (R := K) (A := A) (B := A)).comp
          f.toAlgHom) := by
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
  simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
    Bialgebra.comulAlgHom_apply, AlgHom.convMul_apply]
  have hc := congrArg (fun g : H →ₗ[K] A ⊗[K] A ↦ g x)
    (CoalgHom.map_comp_comul f.toCoalgHom)
  simp only [LinearMap.comp_apply] at hc
  change Coalgebra.comul (f.toLinearMap x) = _
  rw [← hc]
  have hlin : (Algebra.TensorProduct.lift
      (Algebra.TensorProduct.includeLeft.comp f.toAlgHom)
      ((Algebra.TensorProduct.includeRight (R := K) (A := A) (B := A)).comp f.toAlgHom)
      (fun _ _ ↦ Commute.all _ _)).toLinearMap =
      TensorProduct.map f.toLinearMap f.toLinearMap := by
    apply TensorProduct.ext'; intro a b
    simp only [AlgHom.toLinearMap_apply, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, TensorProduct.map_tmul]
    rfl
  exact (LinearMap.congr_fun hlin (Coalgebra.comul x)).symm

/-- Applying `ε_A` to a bialgebra morphism `f : H →ₐc[K] A` gives the convolution unit. -/
private theorem mapValue_counit_bialgHom {K H A : Type*} [Field K] [CommRing H] [HopfAlgebra K H]
    [CommRing A] [HopfAlgebra K A] (f : H →ₐc[K] A) :
    AlgHom.mapValue (Bialgebra.counitAlgHom K A) (toConv f.toAlgHom) = 1 := by
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
  simp [AlgHom.mapValue_apply, AlgHom.convOne_apply]

section AbstractConjCoact

variable {K G A : Type*} [Field K] [CommRing G] [HopfAlgebra K G]
  [CommRing A] [HopfAlgebra K A]

private noncomputable def conjCoactSide (fB pF : G →ₐc[K] A) (q : WithConv (G →ₐ[K] K))
    (incX : G →ₐ[K] G ⊗[K] G) : WithConv (G →ₐ[K] A ⊗[K] (G ⊗[K] G)) :=
  let incL : A →ₐ[K] A ⊗[K] (G ⊗[K] G) := Algebra.TensorProduct.includeLeft
  let incR : G ⊗[K] G →ₐ[K] A ⊗[K] (G ⊗[K] G) := Algebra.TensorProduct.includeRight
  toConv (incL.comp fB.toAlgHom) * toConv (incR.comp incX) *
    (AlgHom.mapValue (Algebra.ofId K _) q * (toConv (incL.comp pF.toAlgHom))⁻¹ *
      (AlgHom.mapValue (Algebra.ofId K _) q)⁻¹)

private noncomputable def conjDoubleCoact (fB fP₀ fP₁ : G →ₐc[K] A)
    (q₀ q₁ : WithConv (G →ₐ[K] K)) : G ⊗[K] G →ₐ[K] A ⊗[K] (G ⊗[K] G) :=
  Algebra.TensorProduct.lift
    (conjCoactSide fB fP₀ q₀ Algebra.TensorProduct.includeLeft).ofConv
    (conjCoactSide fB fP₁ q₁
      (Algebra.TensorProduct.includeRight (R := K) (A := G) (B := G))).ofConv
    (fun _ _ ↦ Commute.all _ _)

private theorem conjDoubleCoact_comp_includeLeft (fB fP₀ fP₁ : G →ₐc[K] A)
    (q₀ q₁ : WithConv (G →ₐ[K] K)) :
    (conjDoubleCoact fB fP₀ fP₁ q₀ q₁).comp Algebra.TensorProduct.includeLeft =
      (conjCoactSide fB fP₀ q₀ Algebra.TensorProduct.includeLeft).ofConv := by
  apply AlgHom.ext; intro x; simp [conjDoubleCoact]

private theorem conjDoubleCoact_comp_includeRight (fB fP₀ fP₁ : G →ₐc[K] A)
    (q₀ q₁ : WithConv (G →ₐ[K] K)) :
    (conjDoubleCoact fB fP₀ fP₁ q₀ q₁).comp
        (Algebra.TensorProduct.includeRight (R := K) (A := G) (B := G)) =
      (conjCoactSide fB fP₁ q₁
        (Algebra.TensorProduct.includeRight (R := K) (A := G) (B := G))).ofConv := by
  apply AlgHom.ext; intro x; simp [conjDoubleCoact]

private theorem conjDoubleCoact_counit (fB fP₀ fP₁ : G →ₐc[K] A)
    (q₀ q₁ : WithConv (G →ₐ[K] K)) :
    ((Algebra.TensorProduct.lid K (G ⊗[K] G)).toAlgHom.comp
      (Algebra.TensorProduct.map (Bialgebra.counitAlgHom K A) (AlgHom.id K (G ⊗[K] G)))).comp
        (conjDoubleCoact fB fP₀ fP₁ q₀ q₁) = AlgHom.id K (G ⊗[K] G) := by
  let incL : A →ₐ[K] A ⊗[K] (G ⊗[K] G) := Algebra.TensorProduct.includeLeft
  let incR : G ⊗[K] G →ₐ[K] A ⊗[K] (G ⊗[K] G) := Algebra.TensorProduct.includeRight
  let F : A ⊗[K] (G ⊗[K] G) →ₐ[K] G ⊗[K] G :=
    (Algebra.TensorProduct.lid K (G ⊗[K] G)).toAlgHom.comp
      (Algebra.TensorProduct.map (Bialgebra.counitAlgHom K A) (AlgHom.id K (G ⊗[K] G)))
  have hF_left : ∀ f : G →ₐc[K] A, AlgHom.mapValue F (toConv (incL.comp f.toAlgHom)) = 1 := by
    intro f
    have hcomp : F.comp (incL.comp f.toAlgHom) =
        (Algebra.ofId K (G ⊗[K] G)).comp ((Bialgebra.counitAlgHom K A).comp f.toAlgHom) := by
      apply AlgHom.ext; intro x
      simp [F, incL, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]
    have hmv : AlgHom.mapValue F (toConv (incL.comp f.toAlgHom)) =
        AlgHom.mapValue (Algebra.ofId K (G ⊗[K] G))
          (AlgHom.mapValue (Bialgebra.counitAlgHom K A) (toConv f.toAlgHom)) := by
      apply WithConv.ofConv_injective; simpa [AlgHom.mapValue_apply] using hcomp
    rw [hmv, mapValue_counit_bialgHom, map_one]
  have hF_side : ∀ (pF : G →ₐc[K] A) (q : WithConv (G →ₐ[K] K)) (incX : G →ₐ[K] G ⊗[K] G),
      AlgHom.mapValue F (conjCoactSide fB pF q incX) = toConv incX := by
    intro pF q incX
    rw [conjCoactSide, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv,
      hF_left, hF_left, one_mul, inv_one, mul_one, mul_inv_cancel, mul_one]
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro x; simp [F]
  have h0 : AlgHom.mapValue F (toConv ((conjDoubleCoact fB fP₀ fP₁ q₀ q₁).comp
      Algebra.TensorProduct.includeLeft)) = toConv Algebra.TensorProduct.includeLeft := by
    rw [conjDoubleCoact_comp_includeLeft, toConv_ofConv]; exact hF_side fP₀ q₀ _
  have h1 : AlgHom.mapValue F (toConv ((conjDoubleCoact fB fP₀ fP₁ q₀ q₁).comp
      (Algebra.TensorProduct.includeRight (R := K) (A := G) (B := G)))) =
      toConv (Algebra.TensorProduct.includeRight (R := K) (A := G) (B := G)) := by
    rw [conjDoubleCoact_comp_includeRight, toConv_ofConv]; exact hF_side fP₁ q₁ _
  apply Algebra.TensorProduct.ext'; intro a b
  rw [AlgHom.comp_apply, AlgHom.id_apply]
  have ha := DFunLike.congr_fun (congrArg WithConv.ofConv h0) a
  have hb := DFunLike.congr_fun (congrArg WithConv.ofConv h1) b
  simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply] at ha hb
  have hab : a ⊗ₜ[K] b = (a ⊗ₜ[K] (1 : G)) * ((1 : G) ⊗ₜ[K] b) := by simp
  rw [hab, map_mul, map_mul, ha, hb]

private theorem mapValue_comp_ofId {B C : Type*} [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] (F : B →ₐ[K] C) (q : WithConv (G →ₐ[K] K)) :
    AlgHom.mapValue F (AlgHom.mapValue (Algebra.ofId K B) q) =
      AlgHom.mapValue (Algebra.ofId K C) q := by
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
  simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, Algebra.ofId_apply,
    AlgHom.commutes]

private theorem mapValue_conjCoactSide {B : Type*} [CommRing B] [Algebra K B]
    (F : A ⊗[K] (G ⊗[K] G) →ₐ[K] B) (fB pF : G →ₐc[K] A)
    (q : WithConv (G →ₐ[K] K)) (incX : G →ₐ[K] G ⊗[K] G) :
    AlgHom.mapValue F (conjCoactSide fB pF q incX) =
      AlgHom.mapValue F (toConv (Algebra.TensorProduct.includeLeft.comp fB.toAlgHom)) *
      AlgHom.mapValue F (toConv (Algebra.TensorProduct.includeRight.comp incX)) *
      (AlgHom.mapValue (Algebra.ofId K B) q *
        (AlgHom.mapValue F (toConv (Algebra.TensorProduct.includeLeft.comp pF.toAlgHom)))⁻¹ *
        (AlgHom.mapValue (Algebra.ofId K B) q)⁻¹) := by
  rw [conjCoactSide, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, mapValue_comp_ofId]

private theorem conj_assoc_id {M : Type*} [Group M] (a b x c p₁ p₂ : M) :
    a * b * x * (c * (p₁ * p₂)⁻¹ * c⁻¹) =
      a * (b * x * (c * p₂⁻¹ * c⁻¹)) * (c * p₁⁻¹ * c⁻¹) := by group

private theorem conjDoubleCoact_coassoc (fB fP₀ fP₁ : G →ₐc[K] A)
    (q₀ q₁ : WithConv (G →ₐ[K] K)) :
    (Algebra.TensorProduct.assoc K K K A A (G ⊗[K] G)).toAlgHom.comp
      ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom K A) (AlgHom.id K (G ⊗[K] G))).comp
        (conjDoubleCoact fB fP₀ fP₁ q₀ q₁)) =
    (Algebra.TensorProduct.map (AlgHom.id K A) (conjDoubleCoact fB fP₀ fP₁ q₀ q₁)).comp
      (conjDoubleCoact fB fP₀ fP₁ q₀ q₁) := by
  let incL : A →ₐ[K] A ⊗[K] (G ⊗[K] G) := Algebra.TensorProduct.includeLeft
  let incR : G ⊗[K] G →ₐ[K] A ⊗[K] (G ⊗[K] G) := Algebra.TensorProduct.includeRight
  let L : A ⊗[K] (G ⊗[K] G) →ₐ[K] A ⊗[K] (A ⊗[K] (G ⊗[K] G)) :=
    (Algebra.TensorProduct.assoc K K K A A (G ⊗[K] G)).toAlgHom.comp
      (Algebra.TensorProduct.map (Bialgebra.comulAlgHom K A) (AlgHom.id K (G ⊗[K] G)))
  let R : A ⊗[K] (G ⊗[K] G) →ₐ[K] A ⊗[K] (A ⊗[K] (G ⊗[K] G)) :=
    Algebra.TensorProduct.map (AlgHom.id K A) (conjDoubleCoact fB fP₀ fP₁ q₀ q₁)
  let inlA : A →ₐ[K] A ⊗[K] (A ⊗[K] (G ⊗[K] G)) := Algebra.TensorProduct.includeLeft
  let inrAX : A ⊗[K] (G ⊗[K] G) →ₐ[K] A ⊗[K] (A ⊗[K] (G ⊗[K] G)) :=
    Algebra.TensorProduct.includeRight
  let inrA : A →ₐ[K] A ⊗[K] (A ⊗[K] (G ⊗[K] G)) := inrAX.comp incL
  let inrX : G ⊗[K] G →ₐ[K] A ⊗[K] (A ⊗[K] (G ⊗[K] G)) := inrAX.comp incR
  have hL_left : ∀ f : G →ₐc[K] A,
      AlgHom.mapValue L (toConv (incL.comp f.toAlgHom)) =
        toConv (inlA.comp f.toAlgHom) * toConv (inrA.comp f.toAlgHom) := by
    intro f
    let M : A ⊗[K] A →ₐ[K] A ⊗[K] (A ⊗[K] (G ⊗[K] G)) :=
      (Algebra.TensorProduct.assoc K K K A A (G ⊗[K] G)).toAlgHom.comp
        Algebra.TensorProduct.includeLeft
    have hcomp : L.comp (incL.comp f.toAlgHom) =
        M.comp ((Bialgebra.comulAlgHom K A).comp f.toAlgHom) := by
      apply AlgHom.ext; intro x; simp [L, M, incL]
    have hmv : AlgHom.mapValue L (toConv (incL.comp f.toAlgHom)) =
        AlgHom.mapValue M (AlgHom.mapValue (Bialgebra.comulAlgHom K A) (toConv f.toAlgHom)) := by
      apply WithConv.ofConv_injective; simpa [AlgHom.mapValue_apply] using hcomp
    rw [hmv, mapValue_comul_bialgHom, map_mul]
    congr 1 <;> (apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
                 simp [M, inlA, inrA, inrAX, incL, ← Algebra.TensorProduct.one_def])
  have hR_left : ∀ f : G →ₐc[K] A,
      AlgHom.mapValue R (toConv (incL.comp f.toAlgHom)) = toConv (inlA.comp f.toAlgHom) := by
    intro f; apply WithConv.ofConv_injective; apply AlgHom.ext; intro x; simp [R, inlA, incL]
  have hinc_left : ∀ f : G →ₐc[K] A,
      AlgHom.mapValue inrAX (toConv (incL.comp f.toAlgHom)) = toConv (inrA.comp f.toAlgHom) := by
    intro f; apply WithConv.ofConv_injective; apply AlgHom.ext; intro x; simp [inrA, inrAX, incL]
  have hside : ∀ (incX : G →ₐ[K] G ⊗[K] G) (pF : G →ₐc[K] A) (q : WithConv (G →ₐ[K] K)),
      (conjDoubleCoact fB fP₀ fP₁ q₀ q₁).comp incX = (conjCoactSide fB pF q incX).ofConv →
      (L.comp (conjDoubleCoact fB fP₀ fP₁ q₀ q₁)).comp incX =
        (R.comp (conjDoubleCoact fB fP₀ fP₁ q₀ q₁)).comp incX := by
    intro incX pF q hact
    have hL_eq : (L.comp (conjDoubleCoact fB fP₀ fP₁ q₀ q₁)).comp incX =
        (AlgHom.mapValue L (toConv ((conjDoubleCoact fB fP₀ fP₁ q₀ q₁).comp incX))).ofConv := by
      apply AlgHom.ext; intro x; simp [AlgHom.mapValue_apply]
    have hR_eq : (R.comp (conjDoubleCoact fB fP₀ fP₁ q₀ q₁)).comp incX =
        (AlgHom.mapValue R (toConv ((conjDoubleCoact fB fP₀ fP₁ q₀ q₁).comp incX))).ofConv := by
      apply AlgHom.ext; intro x; simp [AlgHom.mapValue_apply]
    have hL_xi : AlgHom.mapValue L (toConv (incR.comp incX)) = toConv (inrX.comp incX) := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
      simp [L, inrX, inrAX, incR, Algebra.TensorProduct.one_def]
    have hR_xi : AlgHom.mapValue R (toConv (incR.comp incX)) =
        AlgHom.mapValue inrAX (toConv ((conjDoubleCoact fB fP₀ fP₁ q₀ q₁).comp incX)) := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro x; simp [R, inrAX, incR]
    have hinc_xi : AlgHom.mapValue inrAX (toConv (incR.comp incX)) = toConv (inrX.comp incX) := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro x; simp [inrX, inrAX, incR]
    rw [hL_eq, hR_eq]
    apply congrArg WithConv.ofConv
    rw [hact, toConv_ofConv, mapValue_conjCoactSide L, mapValue_conjCoactSide R,
      hL_left, hL_left, hR_left, hR_left, hL_xi, hR_xi, hact, toConv_ofConv,
      mapValue_conjCoactSide inrAX, hinc_left, hinc_left, hinc_xi]
    exact conj_assoc_id _ _ _ _ _ _
  have h0 := hside Algebra.TensorProduct.includeLeft fP₀ q₀
    (conjDoubleCoact_comp_includeLeft fB fP₀ fP₁ q₀ q₁)
  have h1 := hside (Algebra.TensorProduct.includeRight (R := K) (A := G) (B := G)) fP₁ q₁
    (conjDoubleCoact_comp_includeRight fB fP₀ fP₁ q₀ q₁)
  apply Algebra.TensorProduct.ext'; intro a b
  have ha := DFunLike.congr_fun h0 a
  have hb := DFunLike.congr_fun h1 b
  simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply] at ha hb
  change L (conjDoubleCoact fB fP₀ fP₁ q₀ q₁ (a ⊗ₜ[K] b)) =
    R (conjDoubleCoact fB fP₀ fP₁ q₀ q₁ (a ⊗ₜ[K] b))
  have hab : a ⊗ₜ[K] b = (a ⊗ₜ[K] (1 : G)) * ((1 : G) ⊗ₜ[K] b) := by simp
  rw [hab, map_mul, map_mul, map_mul, ha, hb]

private noncomputable def conjOrbitAlgHom (fB fP₀ fP₁ : G →ₐc[K] A)
    (q₀ q₁ : WithConv (G →ₐ[K] K)) : G ⊗[K] G →ₐ[K] A :=
  ((Algebra.TensorProduct.rid K K A).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id K A) (Bialgebra.counitAlgHom K (G ⊗[K] G)))).comp
      (conjDoubleCoact fB fP₀ fP₁ q₀ q₁)

private theorem conjOrbitAlgHom_comp_includeLeft (fB fP₀ fP₁ : G →ₐc[K] A)
    (q₀ q₁ : WithConv (G →ₐ[K] K)) :
    (conjOrbitAlgHom fB fP₀ fP₁ q₀ q₁).comp Algebra.TensorProduct.includeLeft =
      (toConv fB.toAlgHom *
        (AlgHom.mapValue (Algebra.ofId K A) q₀ * (toConv fP₀.toAlgHom)⁻¹ *
          (AlgHom.mapValue (Algebra.ofId K A) q₀)⁻¹)).ofConv := by
  let incL : A →ₐ[K] A ⊗[K] (G ⊗[K] G) := Algebra.TensorProduct.includeLeft
  let incR : G ⊗[K] G →ₐ[K] A ⊗[K] (G ⊗[K] G) := Algebra.TensorProduct.includeRight
  let E : A ⊗[K] (G ⊗[K] G) →ₐ[K] A :=
    (Algebra.TensorProduct.rid K K A).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id K A) (Bialgebra.counitAlgHom K (G ⊗[K] G)))
  have hcomp_eq : (conjOrbitAlgHom fB fP₀ fP₁ q₀ q₁).comp Algebra.TensorProduct.includeLeft =
      (AlgHom.mapValue E (toConv ((conjDoubleCoact fB fP₀ fP₁ q₀ q₁).comp
        Algebra.TensorProduct.includeLeft))).ofConv := by
    apply AlgHom.ext; intro x; simp [conjOrbitAlgHom, E, AlgHom.mapValue_apply]
  rw [hcomp_eq]
  apply congrArg WithConv.ofConv
  rw [conjDoubleCoact_comp_includeLeft, toConv_ofConv, conjCoactSide,
    map_mul, map_mul, map_mul, map_mul, map_inv, map_inv]
  have hE_left : ∀ f : G →ₐ[K] A, AlgHom.mapValue E (toConv (incL.comp f)) = toConv f := by
    intro f; apply WithConv.ofConv_injective; apply AlgHom.ext; intro x; simp [E, incL]
  have hE_xi : AlgHom.mapValue E (toConv (incR.comp Algebra.TensorProduct.includeLeft)) = 1 := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
    simp [E, incR, AlgHom.convOne_apply, Algebra.algebraMap_eq_smul_one]
  rw [hE_left, hE_left, hE_xi, mapValue_comp_ofId, mul_one]

private theorem conjOrbitAlgHom_comp_includeRight (fB fP₀ fP₁ : G →ₐc[K] A)
    (q₀ q₁ : WithConv (G →ₐ[K] K)) :
    (conjOrbitAlgHom fB fP₀ fP₁ q₀ q₁).comp
        (Algebra.TensorProduct.includeRight (R := K) (A := G) (B := G)) =
      (toConv fB.toAlgHom *
        (AlgHom.mapValue (Algebra.ofId K A) q₁ * (toConv fP₁.toAlgHom)⁻¹ *
          (AlgHom.mapValue (Algebra.ofId K A) q₁)⁻¹)).ofConv := by
  let incL : A →ₐ[K] A ⊗[K] (G ⊗[K] G) := Algebra.TensorProduct.includeLeft
  let incR : G ⊗[K] G →ₐ[K] A ⊗[K] (G ⊗[K] G) := Algebra.TensorProduct.includeRight
  let E : A ⊗[K] (G ⊗[K] G) →ₐ[K] A :=
    (Algebra.TensorProduct.rid K K A).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id K A) (Bialgebra.counitAlgHom K (G ⊗[K] G)))
  have hcomp_eq : (conjOrbitAlgHom fB fP₀ fP₁ q₀ q₁).comp
      (Algebra.TensorProduct.includeRight (R := K) (A := G) (B := G)) =
      (AlgHom.mapValue E (toConv ((conjDoubleCoact fB fP₀ fP₁ q₀ q₁).comp
        (Algebra.TensorProduct.includeRight (R := K) (A := G) (B := G))))).ofConv := by
    apply AlgHom.ext; intro x; simp [conjOrbitAlgHom, E, AlgHom.mapValue_apply]
  rw [hcomp_eq]
  apply congrArg WithConv.ofConv
  rw [conjDoubleCoact_comp_includeRight, toConv_ofConv, conjCoactSide,
    map_mul, map_mul, map_mul, map_mul, map_inv, map_inv]
  have hE_left : ∀ f : G →ₐ[K] A, AlgHom.mapValue E (toConv (incL.comp f)) = toConv f := by
    intro f; apply WithConv.ofConv_injective; apply AlgHom.ext; intro x; simp [E, incL]
  have hE_xi : AlgHom.mapValue E
      (toConv (incR.comp (Algebra.TensorProduct.includeRight (R := K) (A := G) (B := G)))) = 1 := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
    simp [E, incR, AlgHom.convOne_apply, Algebra.algebraMap_eq_smul_one]
  rw [hE_left, hE_left, hE_xi, mapValue_comp_ofId, mul_one]

private theorem mapValue_conjOrbitAlgHom_includeLeft (fB fP₀ fP₁ : G →ₐc[K] A)
    (q₀ q₁ : WithConv (G →ₐ[K] K)) {B : Type*} [CommRing B] [Algebra K B] (ψ : A →ₐ[K] B) :
    AlgHom.mapValue ψ (toConv ((conjOrbitAlgHom fB fP₀ fP₁ q₀ q₁).comp
        Algebra.TensorProduct.includeLeft)) =
      AlgHom.mapValue ψ (toConv fB.toAlgHom) *
        (AlgHom.mapValue (Algebra.ofId K B) q₀ *
          (AlgHom.mapValue ψ (toConv fP₀.toAlgHom))⁻¹ *
          (AlgHom.mapValue (Algebra.ofId K B) q₀)⁻¹) := by
  rw [conjOrbitAlgHom_comp_includeLeft, toConv_ofConv, map_mul, map_mul, map_mul,
    map_inv, map_inv, mapValue_comp_ofId]

private theorem mapValue_conjOrbitAlgHom_includeRight (fB fP₀ fP₁ : G →ₐc[K] A)
    (q₀ q₁ : WithConv (G →ₐ[K] K)) {B : Type*} [CommRing B] [Algebra K B] (ψ : A →ₐ[K] B) :
    AlgHom.mapValue ψ (toConv ((conjOrbitAlgHom fB fP₀ fP₁ q₀ q₁).comp
        (Algebra.TensorProduct.includeRight (R := K) (A := G) (B := G)))) =
      AlgHom.mapValue ψ (toConv fB.toAlgHom) *
        (AlgHom.mapValue (Algebra.ofId K B) q₁ *
          (AlgHom.mapValue ψ (toConv fP₁.toAlgHom))⁻¹ *
          (AlgHom.mapValue (Algebra.ofId K B) q₁)⁻¹) := by
  rw [conjOrbitAlgHom_comp_includeRight, toConv_ofConv, map_mul, map_mul, map_mul,
    map_inv, map_inv, mapValue_comp_ofId]

private theorem counit_comp_conjOrbitAlgHom (fB fP₀ fP₁ : G →ₐc[K] A)
    (q₀ q₁ : WithConv (G →ₐ[K] K)) :
    (Bialgebra.counitAlgHom K A).comp (conjOrbitAlgHom fB fP₀ fP₁ q₀ q₁) =
      Bialgebra.counitAlgHom K (G ⊗[K] G) := by
  have h0 : AlgHom.mapValue (Bialgebra.counitAlgHom K A)
      (toConv ((conjOrbitAlgHom fB fP₀ fP₁ q₀ q₁).comp Algebra.TensorProduct.includeLeft)) = 1 := by
    rw [mapValue_conjOrbitAlgHom_includeLeft, mapValue_counit_bialgHom, mapValue_counit_bialgHom,
      one_mul, inv_one, mul_one, mul_inv_cancel]
  have h1 : AlgHom.mapValue (Bialgebra.counitAlgHom K A)
      (toConv ((conjOrbitAlgHom fB fP₀ fP₁ q₀ q₁).comp
        (Algebra.TensorProduct.includeRight (R := K) (A := G) (B := G)))) = 1 := by
    rw [mapValue_conjOrbitAlgHom_includeRight, mapValue_counit_bialgHom, mapValue_counit_bialgHom,
      one_mul, inv_one, mul_one, mul_inv_cancel]
  apply Algebra.TensorProduct.ext'; intro a b
  have ha := DFunLike.congr_fun (congrArg WithConv.ofConv h0) a
  have hb := DFunLike.congr_fun (congrArg WithConv.ofConv h1) b
  simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    AlgHom.convOne_apply, Algebra.algebraMap_self, RingHom.id_apply] at ha hb
  have hab : a ⊗ₜ[K] b = (a ⊗ₜ[K] (1 : G)) * ((1 : G) ⊗ₜ[K] b) := by simp
  rw [AlgHom.comp_apply, hab, map_mul, map_mul, ha, hb]
  simp [mul_comm]

end AbstractConjCoact

/-! ### Finite-Type Instances and Spectrum Topology on `G × G` -/

section DoubleTopology

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
variable (K : Type u) [Field K]

/-- The coordinate Hopf algebra `O(G_D × G_D / K) = O(G_D/K) ⊗ O(G_D/K)`. -/
noncomputable abbrev doubleSpaceRing : Type u := D.coordRing K ⊗[K] D.coordRing K

/-- `O(G_D × G_D / K)` is of finite type over `K`. -/
instance instFiniteTypeDoubleSpaceRing : Algebra.FiniteType K (D.doubleSpaceRing K) :=
  Algebra.FiniteType.trans (R := K) (S := D.coordRing K) (A := D.doubleSpaceRing K)
    inferInstance inferInstance

/-- The `K`-algebra hom `O(G_D/K) ⊗ O(G_D/K) →ₐ[K] K` evaluating at a pair of points. -/
noncomputable def doubleCoordHom (g : Fin 2 → D.points K) :
    D.doubleSpaceRing K →ₐ[K] K :=
  Algebra.TensorProduct.lift
    ((D.coordPointsEquiv K).symm (g 0)).ofConv
    ((D.coordPointsEquiv K).symm (g 1)).ofConv
    (fun _ _ ↦ Commute.all _ _)

/-- Evaluation of `doubleCoordHom` on a pure tensor `a ⊗ₜ[K] b`. -/
@[simp] theorem doubleCoordHom_tmul (g : Fin 2 → D.points K) (a b : D.coordRing K) :
    D.doubleCoordHom K g (a ⊗ₜ[K] b) =
      ((D.coordPointsEquiv K).symm (g 0)).ofConv a *
        ((D.coordPointsEquiv K).symm (g 1)).ofConv b :=
  Algebra.TensorProduct.lift_tmul _ _ _ a b

/-- The closed point of `Spec (O(G_D/K) ⊗ O(G_D/K))` corresponding to a pair of `K`-points. -/
noncomputable def doubleCoordPoint (g : Fin 2 → D.points K) :
    PrimeSpectrum (D.doubleSpaceRing K) :=
  AlgHom.kernelPoint (D.doubleCoordHom K g)

/-- The prime ideal of `doubleCoordPoint K g` is the kernel of `doubleCoordHom K g`. -/
@[simp] theorem doubleCoordPoint_asIdeal (g : Fin 2 → D.points K) :
    (D.doubleCoordPoint K g).asIdeal =
      RingHom.ker (D.doubleCoordHom K g : D.doubleSpaceRing K →+* K) :=
  AlgHom.kernelPoint_asIdeal (D.doubleCoordHom K g)

/-- The closed-point embedding `doubleCoordPoint K` is injective over any field `K`. -/
theorem doubleCoordPoint_injective : Function.Injective (D.doubleCoordPoint K) := by
  intro g₁ g₂ h
  have hker : RingHom.ker (D.doubleCoordHom K g₁ : D.doubleSpaceRing K →+* K) =
      RingHom.ker (D.doubleCoordHom K g₂ : D.doubleSpaceRing K →+* K) := by
    simpa only [doubleCoordPoint, AlgHom.kernelPoint_asIdeal] using
      congrArg PrimeSpectrum.asIdeal h
  have hhom : D.doubleCoordHom K g₁ = D.doubleCoordHom K g₂ := by
    apply AlgHom.ext; intro x
    have hx : x - algebraMap K (D.doubleSpaceRing K) (D.doubleCoordHom K g₁ x) ∈
        RingHom.ker (D.doubleCoordHom K g₁ : D.doubleSpaceRing K →+* K) := by
      rw [RingHom.mem_ker, map_sub]
      change D.doubleCoordHom K g₁ x -
        D.doubleCoordHom K g₁ (algebraMap K (D.doubleSpaceRing K) (D.doubleCoordHom K g₁ x)) = 0
      rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    rw [hker, RingHom.mem_ker, map_sub] at hx
    change D.doubleCoordHom K g₂ x -
      D.doubleCoordHom K g₂ (algebraMap K (D.doubleSpaceRing K) (D.doubleCoordHom K g₁ x)) = 0
      at hx
    rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at hx
    exact hx.symm
  funext k; fin_cases k
  · have h0 : ((D.coordPointsEquiv K).symm (g₁ 0)).ofConv =
        ((D.coordPointsEquiv K).symm (g₂ 0)).ofConv := by
      apply AlgHom.ext; intro a
      have ha := DFunLike.congr_fun hhom (a ⊗ₜ[K] (1 : D.coordRing K))
      simpa [doubleCoordHom, Algebra.TensorProduct.lift_tmul] using ha
    exact (D.coordPointsEquiv K).symm.injective (WithConv.ofConv_injective h0)
  · have h1 : ((D.coordPointsEquiv K).symm (g₁ 1)).ofConv =
        ((D.coordPointsEquiv K).symm (g₂ 1)).ofConv := by
      apply AlgHom.ext; intro a
      have ha := DFunLike.congr_fun hhom ((1 : D.coordRing K) ⊗ₜ[K] a)
      simpa [doubleCoordHom, Algebra.TensorProduct.lift_tmul] using ha
    exact (D.coordPointsEquiv K).symm.injective (WithConv.ofConv_injective h1)

/-- Over an algebraically closed field `K`, `doubleCoordPoint K` surjects onto closed points. -/
theorem range_doubleCoordPoint_eq_closedPoints [IsAlgClosed K] :
    Set.range (D.doubleCoordPoint K) = closedPoints (PrimeSpectrum (D.doubleSpaceRing K)) := by
  ext p
  constructor
  · rintro ⟨g, rfl⟩
    rw [mem_closedPoints_iff, PrimeSpectrum.isClosed_singleton_iff_isMaximal,
      doubleCoordPoint, AlgHom.kernelPoint_asIdeal]
    exact ker_algHom_field_isMaximal (D.doubleCoordHom K g)
  · intro hp
    rw [mem_closedPoints_iff, PrimeSpectrum.isClosed_singleton_iff_isMaximal] at hp
    let _ := hp
    obtain ⟨ψ, hle, -⟩ := exists_algHom_apply_ne_zero_of_notMem_radical
      (k := K) (K := K) p.asIdeal (x := (1 : D.doubleSpaceRing K))
      (by simpa [hp.isPrime.radical] using p.asIdeal.one_notMem)
    have hker : RingHom.ker (ψ : D.doubleSpaceRing K →+* K) = p.asIdeal :=
      (hp.eq_of_le (RingHom.ker_ne_top ψ.toRingHom) hle).symm
    let p₀ : WithConv (D.coordRing K →ₐ[K] K) :=
      toConv (ψ.comp Algebra.TensorProduct.includeLeft)
    let p₁ : WithConv (D.coordRing K →ₐ[K] K) :=
      toConv (ψ.comp (Algebra.TensorProduct.includeRight (R := K) (A := D.coordRing K)
        (B := D.coordRing K)))
    let g : Fin 2 → D.points K := ![D.coordPointsEquiv K p₀, D.coordPointsEquiv K p₁]
    refine ⟨g, PrimeSpectrum.ext ?_⟩
    rw [doubleCoordPoint, AlgHom.kernelPoint_asIdeal, ← hker]
    have heq : D.doubleCoordHom K g = ψ := by
      apply Algebra.TensorProduct.ext'; intro a b
      simp only [doubleCoordHom, Algebra.TensorProduct.lift_tmul, g, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, MulEquiv.symm_apply_apply, p₀, p₁,
        ofConv_toConv, AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.includeRight_apply]
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [heq]

/-- The matrix entry coordinate element `x_{i, j} ∈ O(G_D/K)`. -/
private noncomputable def coordEntry (i j : Fin D.dim) : D.coordRing K :=
  (CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra K D.dim) (D.coordIdeal K)).hom
    (GeneralLinear.coordinateHopfAlgebraAlgEquiv K D.dim
      (GeneralLinear.coordinateRingMap K D.dim (MvPolynomial.X (i, j))))

/-- The `K`-algebra homomorphism sending matrix-pair polynomials to `O(G_D/K) ⊗ O(G_D/K)`. -/
private noncomputable def matrixPolyToDouble :
    MvPolynomial (Fin 2 × Fin D.dim × Fin D.dim) K →ₐ[K] D.doubleSpaceRing K :=
  MvPolynomial.aeval fun p ↦
    match p.1 with
    | ⟨0, _⟩ => D.coordEntry K p.2.1 p.2.2 ⊗ₜ[K] 1
    | ⟨1, _⟩ => (1 : D.coordRing K) ⊗ₜ[K] D.coordEntry K p.2.1 p.2.2

private theorem coordPointsEquiv_symm_coordEntry (h : D.points K) (i j : Fin D.dim) :
    ((D.coordPointsEquiv K).symm h).ofConv (D.coordEntry K i j) =
      ((h : Matrix.GeneralLinearGroup (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) i j := by
  let q := (D.coordPointsEquiv K).symm h
  have h1 : (h : Matrix.GeneralLinearGroup (Fin D.dim) K) =
      GeneralLinear.pointsMulEquiv D.dim
        (CommHopfAlgCat.quotientPointsHom (GeneralLinear.coordinateHopfAlgebra K D.dim)
          (D.coordIdeal K) (CommAlgCat.of K K) q) := by
    have hq := D.coe_coordPointsEquiv_apply K q
    simpa [q] using hq
  rw [h1, GeneralLinear.pointsMulEquiv_apply, GeneralLinear.pointToGeneralLinear_apply]
  change q.ofConv (D.coordEntry K i j) = _
  rw [coordEntry]
  exact (CommHopfAlgCat.quotientPointsHom_apply_apply
    (GeneralLinear.coordinateHopfAlgebra K D.dim) (D.coordIdeal K) (CommAlgCat.of K K) q _).symm

private theorem doubleCoordHom_matrixPolyToDouble (g : Fin 2 → D.points K)
    (p : MvPolynomial (Fin 2 × Fin D.dim × Fin D.dim) K) :
    D.doubleCoordHom K g (D.matrixPolyToDouble K p) =
      MvPolynomial.eval
        (fun q : Fin 2 × Fin D.dim × Fin D.dim ↦
          ((g q.1 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) q.2.1 q.2.2) p := by
  have h : (D.doubleCoordHom K g).comp (D.matrixPolyToDouble K) =
      MvPolynomial.aeval
        (fun q : Fin 2 × Fin D.dim × Fin D.dim ↦
          ((g q.1 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) q.2.1 q.2.2) := by
    apply MvPolynomial.algHom_ext; rintro ⟨k, i, j⟩; fin_cases k
    · simp only [AlgHom.comp_apply, matrixPolyToDouble, MvPolynomial.aeval_X]
      rw [doubleCoordHom, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
      exact D.coordPointsEquiv_symm_coordEntry K (g 0) i j
    · simp only [AlgHom.comp_apply, matrixPolyToDouble, MvPolynomial.aeval_X]
      rw [doubleCoordHom, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      exact D.coordPointsEquiv_symm_coordEntry K (g 1) i j
  exact DFunLike.congr_fun h p

private theorem exists_pow_det_mul_eq_matrixPolyToDouble (f : D.doubleSpaceRing K) :
    ∃ (n : ℕ) (p : MvPolynomial (Fin 2 × Fin D.dim × Fin D.dim) K),
      (D.matrixPolyToDouble K (Matrix.det (Matrix.of fun i j ↦
          MvPolynomial.X ((0 : Fin 2), i, j)) *
        Matrix.det (Matrix.of fun i j ↦
          MvPolynomial.X ((1 : Fin 2), i, j)))) ^ n * f =
        D.matrixPolyToDouble K p := by
  let polyG : MvPolynomial (Fin D.dim × Fin D.dim) K →ₐ[K] D.coordRing K :=
    MvPolynomial.aeval fun p ↦ D.coordEntry K p.1 p.2
  let detPoly : MvPolynomial (Fin D.dim × Fin D.dim) K :=
    Matrix.det (Matrix.mvPolynomialX (Fin D.dim) (Fin D.dim) K)
  let det₀ : MvPolynomial (Fin 2 × Fin D.dim × Fin D.dim) K :=
    Matrix.det (Matrix.of fun i j ↦ MvPolynomial.X ((0 : Fin 2), i, j))
  let det₁ : MvPolynomial (Fin 2 × Fin D.dim × Fin D.dim) K :=
    Matrix.det (Matrix.of fun i j ↦ MvPolynomial.X ((1 : Fin 2), i, j))
  let emb₀ : MvPolynomial (Fin D.dim × Fin D.dim) K →ₐ[K]
      MvPolynomial (Fin 2 × Fin D.dim × Fin D.dim) K :=
    MvPolynomial.rename fun p ↦ ((0 : Fin 2), p)
  let emb₁ : MvPolynomial (Fin D.dim × Fin D.dim) K →ₐ[K]
      MvPolynomial (Fin 2 × Fin D.dim × Fin D.dim) K :=
    MvPolynomial.rename fun p ↦ ((1 : Fin 2), p)
  have hemb₀ : ∀ q,
      D.matrixPolyToDouble K (emb₀ q) = polyG q ⊗ₜ[K] (1 : D.coordRing K) := by
    intro q
    have h : (D.matrixPolyToDouble K).comp emb₀ =
        Algebra.TensorProduct.includeLeft.comp polyG := by
      apply MvPolynomial.algHom_ext; rintro ⟨i, j⟩; simp [matrixPolyToDouble, emb₀, polyG]
    exact DFunLike.congr_fun h q
  have hemb₁ : ∀ q,
      D.matrixPolyToDouble K (emb₁ q) = (1 : D.coordRing K) ⊗ₜ[K] polyG q := by
    intro q
    have h : (D.matrixPolyToDouble K).comp emb₁ =
        (Algebra.TensorProduct.includeRight (R := K) (A := D.coordRing K)
          (B := D.coordRing K)).comp polyG := by
      apply MvPolynomial.algHom_ext; rintro ⟨i, j⟩; simp [matrixPolyToDouble, emb₁, polyG]
    exact DFunLike.congr_fun h q
  have hdet₀ : emb₀ detPoly = det₀ := by
    simp only [detPoly, det₀, emb₀, AlgHom.map_det]
    congr 1; ext i j; simp [Matrix.mvPolynomialX]
  have hdet₁ : emb₁ detPoly = det₁ := by
    simp only [detPoly, det₁, emb₁, AlgHom.map_det]
    congr 1; ext i j; simp [Matrix.mvPolynomialX]
  have hdet_prod : D.matrixPolyToDouble K (det₀ * det₁) =
      polyG detPoly ⊗ₜ[K] polyG detPoly := by
    rw [← hdet₀, ← hdet₁, map_mul, hemb₀, hemb₁, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul]
  let mkG : GeneralLinear.coordinateHopfAlgebra K D.dim →ₐ[K] D.coordRing K :=
    (CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra K D.dim)
      (D.coordIdeal K)).hom.toAlgHom
  have hfactor : ∀ a : D.coordRing K,
      ∃ (n : ℕ) (q : MvPolynomial (Fin D.dim × Fin D.dim) K),
        polyG detPoly ^ n * a = polyG q := by
    intro a
    obtain ⟨x, rfl⟩ : ∃ x : GeneralLinear.coordinateHopfAlgebra K D.dim, mkG x = a :=
      Ideal.Quotient.mk_surjective a
    let y : GeneralLinear.CoordinateRing K D.dim :=
      (GeneralLinear.coordinateHopfAlgebraAlgEquiv K D.dim).symm x
    obtain ⟨n, q, hy⟩ := IsLocalization.Away.surj detPoly y
    refine ⟨n, q, ?_⟩
    have hmk : ∀ r : MvPolynomial (Fin D.dim × Fin D.dim) K,
        mkG (GeneralLinear.coordinateHopfAlgebraAlgEquiv K D.dim
          (algebraMap (MvPolynomial (Fin D.dim × Fin D.dim) K)
            (GeneralLinear.CoordinateRing K D.dim) r)) = polyG r := by
      intro r
      have h : (mkG.comp (GeneralLinear.coordinateHopfAlgebraAlgEquiv K D.dim).toAlgHom).comp
          (GeneralLinear.coordinateRingMap K D.dim) = polyG := by
        apply MvPolynomial.algHom_ext; rintro ⟨i, j⟩
        rw [AlgHom.comp_apply, AlgHom.comp_apply]; dsimp only [polyG]; rw [MvPolynomial.aeval_X]
        rfl
      rw [← GeneralLinear.coordinateRingMap_apply]
      exact DFunLike.congr_fun h r
    have h1 := congrArg
      (fun z ↦ mkG (GeneralLinear.coordinateHopfAlgebraAlgEquiv K D.dim z)) hy
    simp only [map_mul, map_pow, y, AlgEquiv.apply_symm_apply] at h1
    rw [hmk detPoly, hmk q] at h1
    rw [mul_comm, h1]
  have hgoal : ∀ z : D.doubleSpaceRing K,
      ∃ (n : ℕ) (p : MvPolynomial (Fin 2 × Fin D.dim × Fin D.dim) K),
        D.matrixPolyToDouble K (det₀ * det₁) ^ n * z = D.matrixPolyToDouble K p := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      obtain ⟨n₁, q₁, h₁⟩ := hfactor a
      obtain ⟨n₂, q₂, h₂⟩ := hfactor b
      refine ⟨n₁ + n₂, emb₀ (detPoly ^ n₂ * q₁) * emb₁ (detPoly ^ n₁ * q₂), ?_⟩
      rw [hdet_prod, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul,
        map_mul, hemb₀, hemb₁, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
        map_mul, map_mul, map_pow, map_pow, ← h₁, ← h₂]
      congr 1 <;> ring
    | add x y hx hy =>
      obtain ⟨n₁, p₁, h₁⟩ := hx
      obtain ⟨n₂, p₂, h₂⟩ := hy
      refine ⟨n₁ + n₂,
        (det₀ * det₁) ^ n₂ * p₁ + (det₀ * det₁) ^ n₁ * p₂, ?_⟩
      let d := D.matrixPolyToDouble K (det₀ * det₁)
      change d ^ (n₁ + n₂) * (x + y) = D.matrixPolyToDouble K _
      rw [map_add, map_mul, map_mul, map_pow, map_pow]
      change d ^ (n₁ + n₂) * (x + y) =
        d ^ n₂ * D.matrixPolyToDouble K p₁ + d ^ n₁ * D.matrixPolyToDouble K p₂
      rw [← h₁, ← h₂]
      ring
  exact hgoal f

/-- The affine Zariski topology `D.pointsTupleTopology K 2` agrees with the topology induced
from `PrimeSpectrum (O(G_D/K) ⊗ O(G_D/K))` along `doubleCoordPoint`. -/
theorem pointsTupleTopology_two_eq_induced :
    D.pointsTupleTopology K 2 = TopologicalSpace.induced (D.doubleCoordPoint K) inferInstance := by
  apply TopologicalSpace.ext_isClosed
  intro s
  let _ := MatrixTupleZariski.topology D.dim 2 K
  let coeMat : (Fin 2 → D.points K) → (Fin 2 → Matrix (Fin D.dim) (Fin D.dim) K) :=
    fun g k ↦ ((g k : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K)
  have hcomp : ∀ g, MatrixTupleZariski.evalPoint D.dim 2 K (coeMat g) =
      PrimeSpectrum.comap (D.matrixPolyToDouble K).toRingHom (D.doubleCoordPoint K g) := by
    intro g; apply PrimeSpectrum.ext; ext p
    rw [MatrixTupleZariski.mem_evalPoint_asIdeal, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap,
      doubleCoordPoint, AlgHom.kernelPoint_asIdeal, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, RingHom.coe_coe, D.doubleCoordHom_matrixPolyToDouble K g p]
  constructor
  · intro hs
    rw [D.pointsTupleTopology_def K 2, isClosed_induced_iff] at hs
    obtain ⟨T, hT, rfl⟩ := hs
    rw [MatrixTupleZariski.topology_def, isClosed_induced_iff] at hT
    obtain ⟨U, hU, rfl⟩ := hT
    rw [isClosed_induced_iff]
    refine ⟨PrimeSpectrum.comap (D.matrixPolyToDouble K).toRingHom ⁻¹' U,
      hU.preimage (PrimeSpectrum.continuous_comap _), ?_⟩
    ext g
    change PrimeSpectrum.comap (D.matrixPolyToDouble K).toRingHom (D.doubleCoordPoint K g) ∈ U ↔
      MatrixTupleZariski.evalPoint D.dim 2 K (coeMat g) ∈ U
    rw [hcomp g]
  · intro hs
    rw [isClosed_induced_iff] at hs
    obtain ⟨U, hU, rfl⟩ := hs
    obtain ⟨S, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus U).mp hU
    rw [D.pointsTupleTopology_def K 2, isClosed_induced_iff]
    let dPoly : MvPolynomial (Fin 2 × Fin D.dim × Fin D.dim) K :=
      Matrix.det (Matrix.of fun i j ↦ MvPolynomial.X ((0 : Fin 2), i, j)) *
        Matrix.det (Matrix.of fun i j ↦ MvPolynomial.X ((1 : Fin 2), i, j))
    have hd_ne : ∀ g : Fin 2 → D.points K,
        D.doubleCoordHom K g (D.matrixPolyToDouble K dPoly) ≠ 0 := by
      intro g
      rw [D.doubleCoordHom_matrixPolyToDouble K g dPoly]
      simp only [dPoly, map_mul, RingHom.map_det]
      have h0 : (MvPolynomial.eval
          (fun q : Fin 2 × Fin D.dim × Fin D.dim ↦
            ((g q.1 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) q.2.1 q.2.2)).mapMatrix
          (Matrix.of fun i j ↦ MvPolynomial.X ((0 : Fin 2), i, j)) =
          ((g 0 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) := by
        ext i j; simp
      have h1 : (MvPolynomial.eval
          (fun q : Fin 2 × Fin D.dim × Fin D.dim ↦
            ((g q.1 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) q.2.1 q.2.2)).mapMatrix
          (Matrix.of fun i j ↦ MvPolynomial.X ((1 : Fin 2), i, j)) =
          ((g 1 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) := by
        ext i j; simp
      rw [h0, h1]
      exact mul_ne_zero (g 0 : GL (Fin D.dim) K).det_ne_zero (g 1 : GL (Fin D.dim) K).det_ne_zero
    let T : Set (MvPolynomial (Fin 2 × Fin D.dim × Fin D.dim) K) :=
      {p | ∃ f ∈ S, ∃ n : ℕ, D.matrixPolyToDouble K dPoly ^ n * f = D.matrixPolyToDouble K p}
    refine ⟨{M | ∀ p ∈ T, MvPolynomial.eval (fun q ↦ M q.1 q.2.1 q.2.2) p = 0},
      MatrixTupleZariski.isClosed_iff_exists_zeroLocus.mpr ⟨T, rfl⟩, ?_⟩
    ext g
    rw [Set.mem_preimage, Set.mem_preimage, PrimeSpectrum.mem_zeroLocus, doubleCoordPoint,
      AlgHom.kernelPoint_asIdeal]
    simp only [Set.mem_ofPred_eq, Set.subset_def, SetLike.mem_coe, RingHom.mem_ker,
      RingHom.coe_coe, T]
    constructor
    · intro h f hf
      obtain ⟨n, p, hnp⟩ := D.exists_pow_det_mul_eq_matrixPolyToDouble K f
      have hp0 := h p ⟨f, hf, n, hnp⟩
      have hprod : D.doubleCoordHom K g (D.matrixPolyToDouble K dPoly) ^ n *
          D.doubleCoordHom K g f = 0 := by
        rwa [← map_pow, ← map_mul, hnp, D.doubleCoordHom_matrixPolyToDouble K g p]
      exact (mul_eq_zero.mp hprod).resolve_left (pow_ne_zero n (hd_ne g))
    · rintro h p ⟨f, hf, n, hnp⟩
      rw [← D.doubleCoordHom_matrixPolyToDouble K g p, ← hnp, map_mul, h f hf, mul_zero]

/-- Over an algebraically closed field `K`, a locally closed set in `Spec (O(G × G))` is open iff
its preimage under `doubleCoordPoint K` is open in `D.pointsTupleTopology K 2`. -/
theorem isOpen_of_isLocallyClosed_iff_preimage [IsAlgClosed K]
    {O : Set (PrimeSpectrum (D.doubleSpaceRing K))} (hO : IsLocallyClosed O) :
    IsOpen O ↔ @IsOpen _ (D.pointsTupleTopology K 2) (D.doubleCoordPoint K ⁻¹' O) := by
  let _ := D.pointsTupleTopology K 2
  rw [D.pointsTupleTopology_two_eq_induced K]
  constructor
  · intro hopen; exact isOpen_induced_iff.mpr ⟨O, hopen, rfl⟩
  · intro hpre
    rw [isOpen_induced_iff] at hpre
    obtain ⟨U, hU, hUeq⟩ := hpre
    have : IsJacobsonRing (D.doubleSpaceRing K) := isJacobsonRing_of_finiteType (A := K)
    have hclosed_eq : O ∩ closedPoints (PrimeSpectrum (D.doubleSpaceRing K)) =
        U ∩ closedPoints (PrimeSpectrum (D.doubleSpaceRing K)) := by
      rw [← D.range_doubleCoordPoint_eq_closedPoints K]
      ext p
      simp only [Set.mem_inter_iff, Set.mem_range]
      constructor
      · rintro ⟨hpO, g, rfl⟩; exact ⟨(Set.ext_iff.mp hUeq g).mpr hpO, g, rfl⟩
      · rintro ⟨hpU, g, rfl⟩; exact ⟨(Set.ext_iff.mp hUeq g).mp hpU, g, rfl⟩
    obtain ⟨W, Z, hW, hZ, hOZ⟩ := hO
    have hO_lc : IsLocallyClosed O := ⟨W, Z, hW, hZ, hOZ⟩
    have hOU : O = U := by
      ext p
      constructor
      · intro hpO
        by_contra hpU
        have hlc : IsLocallyClosed (O \ U) := hO_lc.inter hU.isClosed_compl.isLocallyClosed
        have hne : (O \ U).Nonempty := ⟨p, hpO, hpU⟩
        obtain ⟨q, ⟨hqO, hqU⟩, hqc⟩ := nonempty_inter_closedPoints hne hlc
        have hq' : q ∈ U ∩ closedPoints (PrimeSpectrum (D.doubleSpaceRing K)) :=
          hclosed_eq ▸ ⟨hqO, hqc⟩
        exact hqU hq'.1
      · intro hpU
        by_contra hpO
        by_cases hpZ : p ∈ Z
        · have hpW : p ∉ W := fun h ↦ hpO (hOZ ▸ ⟨h, hpZ⟩)
          have hlc : IsLocallyClosed (U ∩ (Z ∩ Wᶜ)) :=
            ⟨U, Z ∩ Wᶜ, hU, hZ.inter hW.isClosed_compl, rfl⟩
          have hne : (U ∩ (Z ∩ Wᶜ)).Nonempty := ⟨p, hpU, hpZ, hpW⟩
          obtain ⟨q, ⟨hqU, _, hqW⟩, hqc⟩ := nonempty_inter_closedPoints hne hlc
          have hq' : q ∈ O ∩ closedPoints (PrimeSpectrum (D.doubleSpaceRing K)) :=
            hclosed_eq.symm ▸ ⟨hqU, hqc⟩
          exact hqW (hOZ ▸ hq'.1).1
        · have hlc : IsLocallyClosed (U ∩ Zᶜ) := (hU.inter hZ.isOpen_compl).isLocallyClosed
          have hne : (U ∩ Zᶜ).Nonempty := ⟨p, hpU, hpZ⟩
          obtain ⟨q, ⟨hqU, hqZ⟩, hqc⟩ := nonempty_inter_closedPoints hne hlc
          have hq' : q ∈ O ∩ closedPoints (PrimeSpectrum (D.doubleSpaceRing K)) :=
            hclosed_eq.symm ▸ ⟨hqU, hqc⟩
          exact hqZ (hOZ ▸ hq'.1).2
    rwa [hOU]

/-- Over an algebraically closed field of characteristic zero, the space `Fin 2 → D.points K`
equipped with `D.pointsTupleTopology K 2` is irreducible. -/
theorem irreducibleSpace_pointsTupleTwo [CharZero K] [IsAlgClosed K] :
    @IrreducibleSpace (Fin 2 → D.points K) (D.pointsTupleTopology K 2) := by
  let _ := D.pointsTupleTopology K 2
  have : IsDomain (D.doubleSpaceRing K) := inferInstance
  have : IrreducibleSpace (PrimeSpectrum (D.doubleSpaceRing K)) := inferInstance
  have : IsJacobsonRing (D.doubleSpaceRing K) := isJacobsonRing_of_finiteType (A := K)
  have _ : PreirreducibleSpace (Fin 2 → D.points K) := by
    refine PreirreducibleSpace.of_forall_nonempty_inter fun U V hU hV ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_
    change @IsOpen _ (D.pointsTupleTopology K 2) U at hU
    change @IsOpen _ (D.pointsTupleTopology K 2) V at hV
    rw [D.pointsTupleTopology_two_eq_induced K, isOpen_induced_iff] at hU hV
    obtain ⟨U', hU', rfl⟩ := hU
    obtain ⟨V', hV', rfl⟩ := hV
    have hUVne : (U' ∩ V').Nonempty :=
      nonempty_preirreducible_inter hU' hV'
        ⟨D.doubleCoordPoint K x, hx⟩ ⟨D.doubleCoordPoint K y, hy⟩
    obtain ⟨q, hqUV, hqc⟩ := nonempty_inter_closedPoints hUVne (hU'.inter hV').isLocallyClosed
    rw [← D.range_doubleCoordPoint_eq_closedPoints K] at hqc
    obtain ⟨z, rfl⟩ := hqc
    exact ⟨z, hqUV.1, hqUV.2⟩
  exact ⟨⟨fun _ ↦ 1⟩⟩

/-- **Rational invariant obstruction**: over an algebraically closed field `K` of characteristic
`0`, if polynomials `P, Q` on pairs of `D.dim × D.dim` matrices give a `(B × P_J × P_J)`-invariant
ratio `P / Q` with `Q(x) ≠ 0` and `P(x) Q(y) ≠ P(y) Q(x)`, then `D` has no open diagonal
`B`-orbit on `(G_D(K) / P_J(K))²`. -/
theorem not_hasOpenBorelDoubleFlagOrbit_of_rationalInvariant [CharZero K] [IsAlgClosed K]
    (J : Set (Fin t.rank))
    (P Q : MvPolynomial (Fin 2 × Fin D.dim × Fin D.dim) K)
    (hinv : ∀ (g : Fin 2 → D.points K) (b : D.borelSubgroup K)
      (p₀ p₁ : D.standardParabolic K J),
      let evalM (h : Fin 2 → D.points K) (f : MvPolynomial (Fin 2 × Fin D.dim × Fin D.dim) K) :=
        MvPolynomial.eval
          (fun q : Fin 2 × Fin D.dim × Fin D.dim ↦
            ((h q.1 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) q.2.1 q.2.2) f
      let g' : Fin 2 → D.points K := ![(b : D.points K) * g 0 * p₀, (b : D.points K) * g 1 * p₁]
      evalM g Q ≠ 0 → evalM g' Q ≠ 0 → evalM g' P * evalM g Q = evalM g P * evalM g' Q)
    (x y : Fin 2 → D.points K)
    (hxQ : MvPolynomial.eval
        (fun q : Fin 2 × Fin D.dim × Fin D.dim ↦
          ((x q.1 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) q.2.1 q.2.2) Q ≠ 0)
    (hne : MvPolynomial.eval
        (fun q : Fin 2 × Fin D.dim × Fin D.dim ↦
          ((x q.1 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) q.2.1 q.2.2) P *
        MvPolynomial.eval
          (fun q : Fin 2 × Fin D.dim × Fin D.dim ↦
            ((y q.1 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) q.2.1 q.2.2) Q ≠
      MvPolynomial.eval
        (fun q : Fin 2 × Fin D.dim × Fin D.dim ↦
          ((y q.1 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) q.2.1 q.2.2) P *
        MvPolynomial.eval
          (fun q : Fin 2 × Fin D.dim × Fin D.dim ↦
            ((x q.1 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) q.2.1 q.2.2) Q) :
    ¬ HasOpenBorelDoubleFlagOrbit D K J J := by
  let _ := D.pointsTupleTopology K 2
  let _ := MatrixTupleZariski.topology D.dim 2 K
  have _ : IrreducibleSpace (Fin 2 → D.points K) := D.irreducibleSpace_pointsTupleTwo K
  let evalM (h : Fin 2 → D.points K) (f : MvPolynomial (Fin 2 × Fin D.dim × Fin D.dim) K) : K :=
    MvPolynomial.eval
      (fun q : Fin 2 × Fin D.dim × Fin D.dim ↦
        ((h q.1 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) q.2.1 q.2.2) f
  have hclosed_zero : ∀ f : MvPolynomial (Fin 2 × Fin D.dim × Fin D.dim) K,
      IsClosed {h : Fin 2 → D.points K | evalM h f = 0} := by
    intro f
    change @IsClosed _ (D.pointsTupleTopology K 2) {h : Fin 2 → D.points K | evalM h f = 0}
    rw [D.pointsTupleTopology_def K 2, isClosed_induced_iff]
    refine ⟨{M | MvPolynomial.eval (fun q ↦ M q.1 q.2.1 q.2.2) f = 0},
      MatrixTupleZariski.isClosed_iff_exists_zeroLocus.mpr ⟨{f}, by ext; simp⟩, rfl⟩
  rintro ⟨⟨w₀, w₁⟩, hopen, _⟩
  obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective w₀
  obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective w₁
  let π : (Fin 2 → D.points K) →
      (D.points K ⧸ D.standardParabolic K J) × (D.points K ⧸ D.standardParabolic K J) :=
    fun g ↦ ((g 0 : D.points K ⧸ D.standardParabolic K J),
      (g 1 : D.points K ⧸ D.standardParabolic K J))
  have hO_open : IsOpen (π ⁻¹' MulAction.orbit (D.borelSubgroup K)
      ((g₀ : D.points K ⧸ D.standardParabolic K J),
        (g₁ : D.points K ⧸ D.standardParabolic K J))) :=
    (D.isOpen_doubleFlagTopology_iff K).mp hopen
  have hO_ne : (π ⁻¹' MulAction.orbit (D.borelSubgroup K)
      ((g₀ : D.points K ⧸ D.standardParabolic K J),
        (g₁ : D.points K ⧸ D.standardParabolic K J))).Nonempty :=
    ⟨![g₀, g₁], MulAction.mem_orbit_self _⟩
  let UQ : Set (Fin 2 → D.points K) := {h | evalM h Q ≠ 0}
  have hUQ_open : IsOpen UQ := by
    have : UQ = {h : Fin 2 → D.points K | evalM h Q = 0}ᶜ := by ext h; simp [UQ]
    rw [this]; exact (hclosed_zero Q).isOpen_compl
  obtain ⟨z, hzO, hzQ⟩ := nonempty_preirreducible_inter hO_open hUQ_open hO_ne ⟨x, hxQ⟩
  let Z : Set (Fin 2 → D.points K) :=
    {h | evalM h (MvPolynomial.C (evalM z Q) * P - MvPolynomial.C (evalM z P) * Q) = 0}
  have hZ_closed : IsClosed Z := hclosed_zero _
  have hsub : (π ⁻¹' MulAction.orbit (D.borelSubgroup K)
      ((g₀ : D.points K ⧸ D.standardParabolic K J),
        (g₁ : D.points K ⧸ D.standardParabolic K J))) ∩ UQ ⊆ Z := by
    rintro w ⟨hwO, hwQ⟩
    obtain ⟨b₁, hb₁⟩ := MulAction.mem_orbit_iff.mp hzO
    obtain ⟨b₂, hb₂⟩ := MulAction.mem_orbit_iff.mp hwO
    have hb_eq : (b₂ * b₁⁻¹) • π z = π w := by rw [mul_smul, ← hb₁, inv_smul_smul, hb₂]
    have h0 : (((b₂ * b₁⁻¹ : D.borelSubgroup K) : D.points K) * z 0)⁻¹ * w 0 ∈
        D.standardParabolic K J := by
      have hc0 := congrArg Prod.fst hb_eq
      change (((b₂ * b₁⁻¹ : D.borelSubgroup K) : D.points K) * z 0 :
          D.points K ⧸ D.standardParabolic K J) = (w 0 : D.points K ⧸ D.standardParabolic K J)
        at hc0
      exact QuotientGroup.eq.mp hc0
    have h1 : (((b₂ * b₁⁻¹ : D.borelSubgroup K) : D.points K) * z 1)⁻¹ * w 1 ∈
        D.standardParabolic K J := by
      have hc1 := congrArg Prod.snd hb_eq
      change (((b₂ * b₁⁻¹ : D.borelSubgroup K) : D.points K) * z 1 :
          D.points K ⧸ D.standardParabolic K J) = (w 1 : D.points K ⧸ D.standardParabolic K J)
        at hc1
      exact QuotientGroup.eq.mp hc1
    let p₀ : D.standardParabolic K J := ⟨_, h0⟩
    let p₁ : D.standardParabolic K J := ⟨_, h1⟩
    have hw_eq : ![((b₂ * b₁⁻¹ : D.borelSubgroup K) : D.points K) * z 0 * p₀,
        ((b₂ * b₁⁻¹ : D.borelSubgroup K) : D.points K) * z 1 * p₁] = w := by
      funext k; fin_cases k
      · change ((b₂ * b₁⁻¹ : D.borelSubgroup K) : D.points K) * z 0 *
          ((((b₂ * b₁⁻¹ : D.borelSubgroup K) : D.points K) * z 0)⁻¹ * w 0) = w 0
        group
      · change ((b₂ * b₁⁻¹ : D.borelSubgroup K) : D.points K) * z 1 *
          ((((b₂ * b₁⁻¹ : D.borelSubgroup K) : D.points K) * z 1)⁻¹ * w 1) = w 1
        group
    have hwQ' : evalM ![((b₂ * b₁⁻¹ : D.borelSubgroup K) : D.points K) * z 0 * p₀,
        ((b₂ * b₁⁻¹ : D.borelSubgroup K) : D.points K) * z 1 * p₁] Q ≠ 0 := by rwa [hw_eq]
    have hrel := hinv z (b₂ * b₁⁻¹) p₀ p₁ hzQ hwQ'
    rw [hw_eq] at hrel
    change evalM w (MvPolynomial.C (evalM z Q) * P - MvPolynomial.C (evalM z P) * Q) = 0
    simp only [evalM, map_sub, map_mul, MvPolynomial.eval_C]
    rw [mul_comm (evalM z Q), hrel, mul_comm (evalM z P), sub_self]
  have hZ_univ : Z = Set.univ := by
    by_contra hneZ
    have hcompl_ne : Zᶜ.Nonempty := Set.nonempty_compl.mpr hneZ
    obtain ⟨w, hwO, hwZc⟩ := nonempty_preirreducible_inter
      (hO_open.inter hUQ_open) hZ_closed.isOpen_compl ⟨z, hzO, hzQ⟩ hcompl_ne
    exact hwZc (hsub hwO)
  have hxZ : x ∈ Z := hZ_univ ▸ Set.mem_univ x
  have hyZ : y ∈ Z := hZ_univ ▸ Set.mem_univ y
  have hx_eq : evalM x P * evalM z Q = evalM z P * evalM x Q := by
    simp only [Z, Set.mem_ofPred_eq, evalM, map_sub, map_mul, MvPolynomial.eval_C, sub_eq_zero]
      at hxZ
    rwa [mul_comm] at hxZ
  have hy_eq : evalM y P * evalM z Q = evalM z P * evalM y Q := by
    simp only [Z, Set.mem_ofPred_eq, evalM, map_sub, map_mul, MvPolynomial.eval_C, sub_eq_zero]
      at hyZ
    rwa [mul_comm] at hyZ
  apply hne
  apply mul_right_cancel₀ hzQ
  calc
    evalM x P * evalM y Q * evalM z Q = (evalM x P * evalM z Q) * evalM y Q := by ring
    _ = (evalM z P * evalM x Q) * evalM y Q := by rw [hx_eq]
    _ = (evalM z P * evalM y Q) * evalM x Q := by ring
    _ = (evalM y P * evalM z Q) * evalM x Q := by rw [← hy_eq]
    _ = evalM y P * evalM x Q * evalM z Q := by ring

end DoubleTopology

/-! ### Conjugated Affine Action on `G × G` -/

section ConjugatedAction

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
variable (K : Type u) [Field K] (J : Set (Fin t.rank))

/-- The coordinate Hopf algebra `O(B × P_J × P_J / K)` over a field `K`. -/
noncomputable abbrev doubleActionRing : Type u :=
  D.borelRing K ⊗[K] (D.parabolicRing K J ⊗[K] D.parabolicRing K J)

/-- `O(B × P_J × P_J / K)` is of finite type over `K`. -/
instance instFiniteTypeDoubleActionRing : Algebra.FiniteType K (D.doubleActionRing K J) :=
  let _ : Algebra.FiniteType K (D.parabolicRing K J ⊗[K] D.parabolicRing K J) :=
    Algebra.FiniteType.trans (R := K) (S := D.parabolicRing K J)
      (A := D.parabolicRing K J ⊗[K] D.parabolicRing K J) inferInstance inferInstance
  Algebra.FiniteType.trans (R := K) (S := D.borelRing K) (A := D.doubleActionRing K J)
    inferInstance inferInstance

/-- Bialgebra hom `O(G/K) → O(B × P_J × P_J)` pulling back the `B`-factor. -/
@[expose] noncomputable def bialgBorelFactor :
    D.coordRing K →ₐc[K] D.doubleActionRing K J :=
  (TauCeti.Bialgebra.TensorProduct.includeLeft (R := K) (H₁ := D.borelRing K)
    (H₂ := D.parabolicRing K J ⊗[K] D.parabolicRing K J)).comp
    (D.parabolicQuotientMap K ∅).hom

/-- Bialgebra hom `O(G/K) → O(B × P_J × P_J)` for the first `P_J`-factor. -/
@[expose] noncomputable def bialgParabolicLeft :
    D.coordRing K →ₐc[K] D.doubleActionRing K J :=
  (TauCeti.Bialgebra.TensorProduct.includeRight (R := K) (H₁ := D.borelRing K)
    (H₂ := D.parabolicRing K J ⊗[K] D.parabolicRing K J)).comp
    ((TauCeti.Bialgebra.TensorProduct.includeLeft (R := K) (H₁ := D.parabolicRing K J)
      (H₂ := D.parabolicRing K J)).comp (D.parabolicQuotientMap K J).hom)

/-- Bialgebra hom `O(G/K) → O(B × P_J × P_J)` for the second `P_J`-factor. -/
@[expose] noncomputable def bialgParabolicRight :
    D.coordRing K →ₐc[K] D.doubleActionRing K J :=
  (TauCeti.Bialgebra.TensorProduct.includeRight (R := K) (H₁ := D.borelRing K)
    (H₂ := D.parabolicRing K J ⊗[K] D.parabolicRing K J)).comp
    ((TauCeti.Bialgebra.TensorProduct.includeRight (R := K) (H₁ := D.parabolicRing K J)
      (H₂ := D.parabolicRing K J)).comp (D.parabolicQuotientMap K J).hom)

/-- Conjugated coaction `O(G × G) → O(B × P_J × P_J) ⊗ O(G × G)` at `(h₀, h₁)`,
sending `(b, p₀, p₁) • (x₀, x₁) = (b x₀ (h₀ p₀⁻¹ h₀⁻¹), b x₁ (h₁ p₁⁻¹ h₁⁻¹))`. -/
noncomputable def doubleCoact (h₀ h₁ : D.points K) :
    D.doubleSpaceRing K →ₐ[K] D.doubleActionRing K J ⊗[K] D.doubleSpaceRing K :=
  conjDoubleCoact (D.bialgBorelFactor K J) (D.bialgParabolicLeft K J)
    (D.bialgParabolicRight K J) ((D.coordPointsEquiv K).symm h₀) ((D.coordPointsEquiv K).symm h₁)

private theorem doubleCoact_counit (h₀ h₁ : D.points K) :
    ((Algebra.TensorProduct.lid K (D.doubleSpaceRing K)).toAlgHom.comp
      (Algebra.TensorProduct.map (Bialgebra.counitAlgHom K (D.doubleActionRing K J))
        (AlgHom.id K (D.doubleSpaceRing K)))).comp (D.doubleCoact K J h₀ h₁) =
      AlgHom.id K (D.doubleSpaceRing K) :=
  conjDoubleCoact_counit (D.bialgBorelFactor K J) (D.bialgParabolicLeft K J)
    (D.bialgParabolicRight K J) ((D.coordPointsEquiv K).symm h₀) ((D.coordPointsEquiv K).symm h₁)

private theorem doubleCoact_coassoc (h₀ h₁ : D.points K) :
    (Algebra.TensorProduct.assoc K K K (D.doubleActionRing K J) (D.doubleActionRing K J)
        (D.doubleSpaceRing K)).toAlgHom.comp
      ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom K (D.doubleActionRing K J))
        (AlgHom.id K (D.doubleSpaceRing K))).comp (D.doubleCoact K J h₀ h₁)) =
    (Algebra.TensorProduct.map (AlgHom.id K (D.doubleActionRing K J))
      (D.doubleCoact K J h₀ h₁)).comp (D.doubleCoact K J h₀ h₁) :=
  conjDoubleCoact_coassoc (D.bialgBorelFactor K J) (D.bialgParabolicLeft K J)
    (D.bialgParabolicRight K J) ((D.coordPointsEquiv K).symm h₀) ((D.coordPointsEquiv K).symm h₁)

/-- The internal coaction `ModObj` in `(CommAlgCat K)ᵒᵖ`. -/
@[instance_reducible] private noncomputable def doubleCoactModObj (h₀ h₁ : D.points K) :
    ModObj (op (CommAlgCat.of K (D.doubleActionRing K J)))
      (op (CommAlgCat.of K (D.doubleSpaceRing K))) where
  smul := (CommAlgCat.ofHom (D.doubleCoact K J h₀ h₁)).op
  one_smul := by
    simp only [selfLeftAction_actionUnitIso]
    rw [← cancel_epi (λ_ (op (CommAlgCat.of K (D.doubleSpaceRing K)))).inv, Iso.inv_hom_id]
    apply Quiver.Hom.unop_inj; apply CommAlgCat.hom_ext
    exact D.doubleCoact_counit K J h₀ h₁
  mul_smul := by
    simp only [selfLeftAction_actionAssocIso]
    rw [← cancel_epi (α_
      (op (CommAlgCat.of K (D.doubleActionRing K J)))
      (op (CommAlgCat.of K (D.doubleActionRing K J)))
      (op (CommAlgCat.of K (D.doubleSpaceRing K)))).inv, Iso.inv_hom_id_assoc]
    apply Quiver.Hom.unop_inj; apply CommAlgCat.hom_ext
    exact D.doubleCoact_coassoc K J h₀ h₁

/-- Scheme-theoretic action of `Spec (O(B × P_J × P_J))` on `Spec (O(G × G))` over `K`,
transported from `doubleCoactModObj` along `algSpec`. -/
@[instance_reducible] noncomputable def doubleSchemeModObj (h₀ h₁ : D.points K) :
    ModObj ((Spec (.of (D.doubleActionRing K J))).asOver (Spec (.of K)))
      ((Spec (.of (D.doubleSpaceRing K))).asOver (Spec (.of K))) :=
  let _ : (algSpec (CommRingCat.of K)).LaxMonoidal :=
    (braidedAlgSpec (R := CommRingCat.of K)).toMonoidal.toLaxMonoidal
  let _ := D.doubleCoactModObj K J h₀ h₁
  (algSpec (CommRingCat.of K)).modObjObj
    (op (CommAlgCat.of K (D.doubleActionRing K J)))
    (op (CommAlgCat.of K (D.doubleSpaceRing K)))

/-- The orbit algebra hom `φ : O(G × G) →ₐ[K] O(B × P_J × P_J)` of the identity point under the
action centered at `(h₀, h₁)`. -/
noncomputable def orbitAlgHom (h₀ h₁ : D.points K) :
    D.doubleSpaceRing K →ₐ[K] D.doubleActionRing K J :=
  conjOrbitAlgHom (D.bialgBorelFactor K J) (D.bialgParabolicLeft K J)
    (D.bialgParabolicRight K J) ((D.coordPointsEquiv K).symm h₀) ((D.coordPointsEquiv K).symm h₁)

/-- Convolution formula for the left factor of `ψ ∘ orbitAlgHom K J h₀ h₁`. -/
theorem mapValue_orbitAlgHom_includeLeft (h₀ h₁ : D.points K)
    {B : Type*} [CommRing B] [Algebra K B] (ψ : D.doubleActionRing K J →ₐ[K] B) :
    AlgHom.mapValue ψ (toConv ((D.orbitAlgHom K J h₀ h₁).comp
        Algebra.TensorProduct.includeLeft)) =
      AlgHom.mapValue ψ (toConv (D.bialgBorelFactor K J).toAlgHom) *
        (AlgHom.mapValue (Algebra.ofId K B) ((D.coordPointsEquiv K).symm h₀) *
          (AlgHom.mapValue ψ (toConv (D.bialgParabolicLeft K J).toAlgHom))⁻¹ *
          (AlgHom.mapValue (Algebra.ofId K B) ((D.coordPointsEquiv K).symm h₀))⁻¹) :=
  mapValue_conjOrbitAlgHom_includeLeft (D.bialgBorelFactor K J) (D.bialgParabolicLeft K J)
    (D.bialgParabolicRight K J) ((D.coordPointsEquiv K).symm h₀) ((D.coordPointsEquiv K).symm h₁) ψ

/-- Convolution formula for the right factor of `ψ ∘ orbitAlgHom K J h₀ h₁`. -/
theorem mapValue_orbitAlgHom_includeRight (h₀ h₁ : D.points K)
    {B : Type*} [CommRing B] [Algebra K B] (ψ : D.doubleActionRing K J →ₐ[K] B) :
    AlgHom.mapValue ψ (toConv ((D.orbitAlgHom K J h₀ h₁).comp
        (Algebra.TensorProduct.includeRight (R := K) (A := D.coordRing K)
          (B := D.coordRing K)))) =
      AlgHom.mapValue ψ (toConv (D.bialgBorelFactor K J).toAlgHom) *
        (AlgHom.mapValue (Algebra.ofId K B) ((D.coordPointsEquiv K).symm h₁) *
          (AlgHom.mapValue ψ (toConv (D.bialgParabolicRight K J).toAlgHom))⁻¹ *
          (AlgHom.mapValue (Algebra.ofId K B) ((D.coordPointsEquiv K).symm h₁))⁻¹) :=
  mapValue_conjOrbitAlgHom_includeRight (D.bialgBorelFactor K J) (D.bialgParabolicLeft K J)
    (D.bialgParabolicRight K J) ((D.coordPointsEquiv K).symm h₀) ((D.coordPointsEquiv K).symm h₁) ψ

/-- The orbit comorphism `orbitAlgHom K J h₀ h₁` intertwines counits. -/
@[simp] theorem counit_comp_orbitAlgHom (h₀ h₁ : D.points K) :
    (Bialgebra.counitAlgHom K (D.doubleActionRing K J)).comp (D.orbitAlgHom K J h₀ h₁) =
      Bialgebra.counitAlgHom K (D.doubleSpaceRing K) :=
  counit_comp_conjOrbitAlgHom (D.bialgBorelFactor K J) (D.bialgParabolicLeft K J)
    (D.bialgParabolicRight K J) ((D.coordPointsEquiv K).symm h₀) ((D.coordPointsEquiv K).symm h₁)

private theorem orbitMap_left_eq_specMap_abstract
    {F H_A H_X : Type u} [Field F]
    [CommRing H_A] [HopfAlgebra F H_A] [CommRing H_X] [HopfAlgebra F H_X]
    (ρ : H_X →ₐ[F] H_A ⊗[F] H_X)
    (hModAlg : ModObj (op (CommAlgCat.of F H_A)) (op (CommAlgCat.of F H_X)))
    (hsmul_alg : hModAlg.smul = (CommAlgCat.ofHom ρ).op) :
    let _ : (algSpec (CommRingCat.of F)).LaxMonoidal :=
      (braidedAlgSpec (R := CommRingCat.of F)).toMonoidal.toLaxMonoidal
    let _ := hModAlg
    let _ : ModObj ((Spec (.of H_A)).asOver (Spec (.of F)))
        ((Spec (.of H_X)).asOver (Spec (.of F))) :=
      (algSpec (CommRingCat.of F)).modObjObj
        (op (CommAlgCat.of F H_A)) (op (CommAlgCat.of F H_X))
    (TauCeti.orbitMap ((Spec (.of H_A)).asOver (Spec (.of F)))
      (MonObj.one (X := (Spec (.of H_X)).asOver (Spec (.of F))))).left =
      Spec.map (CommRingCat.ofHom
        (((Algebra.TensorProduct.rid F F H_A).toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id F H_A)
            (Bialgebra.counitAlgHom F H_X))).comp ρ).toRingHom) := by
  intro _ _ _
  let A : Over (Spec (.of F)) := (Spec (.of H_A)).asOver (Spec (.of F))
  let X : Over (Spec (.of F)) := (Spec (.of H_X)).asOver (Spec (.of F))
  have horb : TauCeti.orbitMap A (MonObj.one (X := X)) =
      (𝟙 A) • (toUnit A ≫ MonObj.one (X := X)) := by
    simpa using TauCeti.comp_orbitMap A (𝟙 A) (MonObj.one (X := X))
  have horb_left : (TauCeti.orbitMap A (MonObj.one (X := X))).left =
      (lift (𝟙 A) (toUnit A ≫ MonObj.one (X := X))).left ≫
        (ModObj.smul (M := A) (X := X)).left := by
    rw [horb, Hom.smul_def, Over.comp_left]
  rw [horb_left]
  have hsmul : (ModObj.smul (M := A) (X := X)).left =
      (pullbackSpecIso F H_A H_X).hom ≫ Spec.map (CommRingCat.ofHom ρ.toRingHom) := by
    have h := (algSpec (.of F)).modObjObj_smul
      (op (CommAlgCat.of F H_A)) (op (CommAlgCat.of F H_X))
    rw [hsmul_alg] at h
    have hl := congrArg (fun m ↦ m.left) h
    simp only [Over.comp_left, algSpec_map_left] at hl
    exact hl
  let l : Spec (.of H_A) ⟶
      pullback (Spec.map (CommRingCat.ofHom (algebraMap F H_A)))
        (Spec.map (CommRingCat.ofHom (algebraMap F H_X))) :=
    (lift (𝟙 A) (toUnit A ≫ MonObj.one (X := X))).left
  have hlift : l ≫ (pullbackSpecIso F H_A H_X).hom =
      Spec.map (CommRingCat.ofHom
        ((Algebra.TensorProduct.rid F F H_A).toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id F H_A)
            (Bialgebra.counitAlgHom F H_X))).toRingHom) := by
    rw [← Iso.eq_comp_inv]
    apply pullback.hom_ext
    · rw [Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have hl : l ≫ pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap F H_A)))
            (Spec.map (CommRingCat.ofHom (algebraMap F H_X))) = 𝟙 (Spec (.of H_A)) := by
        have h1 := congrArg Over.Hom.left (lift_fst (𝟙 A) (toUnit A ≫ MonObj.one (X := X)))
        rw [Over.comp_left, Over.fst_left, Over.id_left] at h1
        exact h1
      rw [hl]; symm; rw [← Spec.map_id]; congr 1; ext x; simp
    · rw [Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have hr : l ≫ pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap F H_A)))
            (Spec.map (CommRingCat.ofHom (algebraMap F H_X))) =
          Spec.map (CommRingCat.ofHom (algebraMap F H_A)) ≫
            Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom F H_X).toRingHom) := by
        have h1 := congrArg Over.Hom.left (lift_snd (𝟙 A) (toUnit A ≫ MonObj.one (X := X)))
        rw [Over.comp_left, Over.snd_left, Over.comp_left, Over.toUnit_left] at h1
        have hone : (MonObj.one (X := X)).left =
            Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom F H_X).toRingHom) :=
          one_spec_asOver_spec_left (R := CommRingCat.of F) (A := CommRingCat.of H_X)
        rwa [hone] at h1
      rw [hr, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 1; ext x; simp [Algebra.algebraMap_eq_smul_one]
  have hstep : (lift (𝟙 A) (toUnit A ≫ MonObj.one (X := X))).left ≫
      (ModObj.smul (M := A) (X := X)).left =
      (l ≫ (pullbackSpecIso F H_A H_X).hom) ≫ Spec.map (CommRingCat.ofHom ρ.toRingHom) := by
    rw [hsmul]
    exact (Category.assoc l (pullbackSpecIso F H_A H_X).hom
      (Spec.map (CommRingCat.ofHom ρ.toRingHom))).symm
  rw [hstep, hlift, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

/-- Over a field `K`, the orbit map of `η[X]` equals `Spec.map φ`. -/
theorem orbitMap_left_eq_specMap (h₀ h₁ : D.points K) :
    let _ := D.doubleSchemeModObj K J h₀ h₁
    (TauCeti.orbitMap
      ((Spec (.of (D.doubleActionRing K J))).asOver (Spec (.of K)))
      (MonObj.one (X := (Spec (.of (D.doubleSpaceRing K))).asOver (Spec (.of K))))).left =
      Spec.map (CommRingCat.ofHom (D.orbitAlgHom K J h₀ h₁).toRingHom) :=
  orbitMap_left_eq_specMap_abstract (D.doubleCoact K J h₀ h₁) (D.doubleCoactModObj K J h₀ h₁) rfl

private theorem group_conj_cancel₁ {M : Type*} [Group M] (b h p : M) :
    (b * h)⁻¹ * (b * (h * p⁻¹ * h⁻¹) * h) = p⁻¹ := by group

private theorem group_conj_cancel₂ {M : Type*} [Group M] (b h g : M) :
    b * (h * (((b * h)⁻¹ * (g * h))⁻¹)⁻¹ * h⁻¹) = g := by group

private theorem mem_orbit_iff_exists_algHom [IsAlgClosed K] (h₀ h₁ : D.points K)
    (g : Fin 2 → D.points K) :
    let _ := D.doubleSchemeModObj K J h₀ h₁
    D.doubleCoordPoint K g ∈ TauCeti.SchemeAction.orbit
        ((Spec (.of (D.doubleActionRing K J))).asOver (Spec (.of K)))
        (MonObj.one (X := (Spec (.of (D.doubleSpaceRing K))).asOver (Spec (.of K)))) ↔
      ∃ ψ : D.doubleActionRing K J →ₐ[K] K,
        ψ.comp (D.orbitAlgHom K J h₀ h₁) = D.doubleCoordHom K g := by
  intro _
  let A : Over (Spec (.of K)) := (Spec (.of (D.doubleActionRing K J))).asOver (Spec (.of K))
  let X : Over (Spec (.of K)) := (Spec (.of (D.doubleSpaceRing K))).asOver (Spec (.of K))
  have hmap : (TauCeti.orbitMap A (MonObj.one (X := X))).left =
      Spec.map (CommRingCat.ofHom (D.orbitAlgHom K J h₀ h₁).toRingHom) :=
    D.orbitMap_left_eq_specMap K J h₀ h₁
  rw [TauCeti.SchemeAction.orbit_def, hmap]
  constructor
  · rintro ⟨q, hq⟩
    have hq_le : Ideal.map (D.orbitAlgHom K J h₀ h₁).toRingHom
        (RingHom.ker (D.doubleCoordHom K g : D.doubleSpaceRing K →+* K)) ≤ q.asIdeal := by
      rw [Ideal.map_le_iff_le_comap]
      have h1 := congrArg PrimeSpectrum.asIdeal hq
      rw [doubleCoordPoint_asIdeal] at h1
      exact le_of_eq h1.symm
    obtain ⟨ψ, hqψ, -⟩ := exists_algHom_apply_ne_zero_of_notMem_radical
      (k := K) (K := K) (A := D.doubleActionRing K J) q.asIdeal
      (x := (1 : D.doubleActionRing K J))
      (by simpa [q.isPrime.radical] using q.isPrime.one_notMem)
    refine ⟨ψ, ?_⟩
    have hker_le : RingHom.ker (D.doubleCoordHom K g : D.doubleSpaceRing K →+* K) ≤
        RingHom.ker ((ψ.comp (D.orbitAlgHom K J h₀ h₁)) : D.doubleSpaceRing K →+* K) := by
      intro x hx
      rw [RingHom.mem_ker]
      exact RingHom.mem_ker.mp (hqψ (hq_le (Ideal.mem_map_of_mem _ hx)))
    have hker_eq := (ker_algHom_field_isMaximal (D.doubleCoordHom K g)).eq_of_le
      (RingHom.ker_ne_top _) hker_le
    apply AlgHom.ext; intro x
    have hx : x - algebraMap K (D.doubleSpaceRing K) (D.doubleCoordHom K g x) ∈
        RingHom.ker (D.doubleCoordHom K g : D.doubleSpaceRing K →+* K) := by
      rw [RingHom.mem_ker, map_sub]
      change D.doubleCoordHom K g x -
        D.doubleCoordHom K g
          (algebraMap K (D.doubleSpaceRing K) (D.doubleCoordHom K g x)) = 0
      rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    rw [hker_eq, RingHom.mem_ker, map_sub] at hx
    change (ψ.comp (D.orbitAlgHom K J h₀ h₁)) x -
      (ψ.comp (D.orbitAlgHom K J h₀ h₁))
        (algebraMap K (D.doubleSpaceRing K) (D.doubleCoordHom K g x)) = 0 at hx
    rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at hx
    exact hx
  · rintro ⟨ψ, hψ⟩
    refine ⟨AlgHom.kernelPoint ψ, PrimeSpectrum.ext ?_⟩
    rw [doubleCoordPoint_asIdeal]
    change Ideal.comap (D.orbitAlgHom K J h₀ h₁).toRingHom (AlgHom.kernelPoint ψ).asIdeal = _
    ext x
    simp only [Ideal.mem_comap, AlgHom.kernelPoint_asIdeal, RingHom.mem_ker,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← AlgHom.comp_apply, hψ]

private theorem mapValue_ofId_self (q : WithConv (D.coordRing K →ₐ[K] K)) :
    AlgHom.mapValue (Algebra.ofId K K) q = q := by
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
  simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, Algebra.ofId_apply,
    Algebra.algebraMap_self, RingHom.id_apply]

private theorem mem_doubleCoset_of_exists_algHom [IsAlgClosed K] (h₀ h₁ : D.points K)
    (g : Fin 2 → D.points K)
    (h : ∃ ψ : D.doubleActionRing K J →ₐ[K] K,
      ψ.comp (D.orbitAlgHom K J h₀ h₁) = D.doubleCoordHom K g) :
    ((g 0 * h₀ : D.points K ⧸ D.standardParabolic K J),
      (g 1 * h₁ : D.points K ⧸ D.standardParabolic K J)) ∈
      MulAction.orbit (D.borelSubgroup K)
        ((h₀ : D.points K ⧸ D.standardParabolic K J),
          (h₁ : D.points K ⧸ D.standardParabolic K J)) := by
  rcases h with ⟨ψ, hψ⟩
  let qB : WithConv (D.borelRing K →ₐ[K] K) :=
    toConv (ψ.comp Algebra.TensorProduct.includeLeft)
  let qP₀ : WithConv (D.parabolicRing K J →ₐ[K] K) :=
    toConv (ψ.comp ((Algebra.TensorProduct.includeRight (R := K) (A := D.borelRing K)
      (B := D.parabolicRing K J ⊗[K] D.parabolicRing K J)).comp
      Algebra.TensorProduct.includeLeft))
  let qP₁ : WithConv (D.parabolicRing K J →ₐ[K] K) :=
    toConv (ψ.comp ((Algebra.TensorProduct.includeRight (R := K) (A := D.borelRing K)
      (B := D.parabolicRing K J ⊗[K] D.parabolicRing K J)).comp
      (Algebra.TensorProduct.includeRight (R := K) (A := D.parabolicRing K J)
        (B := D.parabolicRing K J))))
  let b : D.borelSubgroup K :=
    ⟨(D.parabolicPointsEquiv K ∅ qB : D.points K),
      (D.standardParabolic_empty K) ▸ (D.parabolicPointsEquiv K ∅ qB).property⟩
  let p₀ : D.standardParabolic K J := D.parabolicPointsEquiv K J qP₀
  let p₁ : D.standardParabolic K J := D.parabolicPointsEquiv K J qP₁
  have hB : AlgHom.mapValue ψ (toConv (D.bialgBorelFactor K J).toAlgHom) =
      (D.coordPointsEquiv K).symm (b : D.points K) := by
    apply (D.coordPointsEquiv K).injective; rw [MulEquiv.apply_symm_apply]
    have hB_eq : AlgHom.mapValue ψ (toConv (D.bialgBorelFactor K J).toAlgHom) =
        toConv (qB.ofConv.comp (D.parabolicQuotientMap K ∅).hom.toAlgHom) := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
      simp [AlgHom.mapValue_apply, bialgBorelFactor, qB]
    rw [hB_eq]; exact D.coordPointsEquiv_comp_parabolicQuotientMap K ∅ qB
  have hP0 : AlgHom.mapValue ψ (toConv (D.bialgParabolicLeft K J).toAlgHom) =
      (D.coordPointsEquiv K).symm (p₀ : D.points K) := by
    apply (D.coordPointsEquiv K).injective; rw [MulEquiv.apply_symm_apply]
    have hP0_eq : AlgHom.mapValue ψ (toConv (D.bialgParabolicLeft K J).toAlgHom) =
        toConv (qP₀.ofConv.comp (D.parabolicQuotientMap K J).hom.toAlgHom) := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
      simp [AlgHom.mapValue_apply, bialgParabolicLeft, qP₀]
    rw [hP0_eq]; exact D.coordPointsEquiv_comp_parabolicQuotientMap K J qP₀
  have hP1 : AlgHom.mapValue ψ (toConv (D.bialgParabolicRight K J).toAlgHom) =
      (D.coordPointsEquiv K).symm (p₁ : D.points K) := by
    apply (D.coordPointsEquiv K).injective; rw [MulEquiv.apply_symm_apply]
    have hP1_eq : AlgHom.mapValue ψ (toConv (D.bialgParabolicRight K J).toAlgHom) =
        toConv (qP₁.ofConv.comp (D.parabolicQuotientMap K J).hom.toAlgHom) := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
      simp [AlgHom.mapValue_apply, bialgParabolicRight, qP₁]
    rw [hP1_eq]; exact D.coordPointsEquiv_comp_parabolicQuotientMap K J qP₁
  have hg₀ : g 0 = (b : D.points K) * (h₀ * (p₀ : D.points K)⁻¹ * h₀⁻¹) := by
    have hcomp : AlgHom.mapValue ψ (toConv ((D.orbitAlgHom K J h₀ h₁).comp
        Algebra.TensorProduct.includeLeft)) = (D.coordPointsEquiv K).symm (g 0) := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
      simpa [doubleCoordHom_tmul] using DFunLike.congr_fun hψ (x ⊗ₜ[K] (1 : D.coordRing K))
    rw [D.mapValue_orbitAlgHom_includeLeft K J h₀ h₁ ψ, D.mapValue_ofId_self K, hB, hP0] at hcomp
    simpa [map_mul, map_inv] using congrArg (D.coordPointsEquiv K) hcomp.symm
  have hg₁ : g 1 = (b : D.points K) * (h₁ * (p₁ : D.points K)⁻¹ * h₁⁻¹) := by
    have hcomp : AlgHom.mapValue ψ (toConv ((D.orbitAlgHom K J h₀ h₁).comp
        (Algebra.TensorProduct.includeRight (R := K) (A := D.coordRing K)
          (B := D.coordRing K)))) = (D.coordPointsEquiv K).symm (g 1) := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
      simpa [doubleCoordHom_tmul] using DFunLike.congr_fun hψ ((1 : D.coordRing K) ⊗ₜ[K] x)
    rw [D.mapValue_orbitAlgHom_includeRight K J h₀ h₁ ψ, D.mapValue_ofId_self K, hB, hP1] at hcomp
    simpa [map_mul, map_inv] using congrArg (D.coordPointsEquiv K) hcomp.symm
  refine MulAction.mem_orbit_iff.mpr ⟨b, Prod.ext ?_ ?_⟩
  · change ((b : D.points K) * h₀ : D.points K ⧸ D.standardParabolic K J) =
      (g 0 * h₀ : D.points K ⧸ D.standardParabolic K J)
    rw [hg₀, QuotientGroup.eq, group_conj_cancel₁ (b : D.points K) h₀ (p₀ : D.points K)]
    exact (D.standardParabolic K J).inv_mem p₀.property
  · change ((b : D.points K) * h₁ : D.points K ⧸ D.standardParabolic K J) =
      (g 1 * h₁ : D.points K ⧸ D.standardParabolic K J)
    rw [hg₁, QuotientGroup.eq, group_conj_cancel₁ (b : D.points K) h₁ (p₁ : D.points K)]
    exact (D.standardParabolic K J).inv_mem p₁.property

private theorem exists_algHom_of_mem_doubleCoset [IsAlgClosed K] (h₀ h₁ : D.points K)
    (g : Fin 2 → D.points K)
    (horb : ((g 0 * h₀ : D.points K ⧸ D.standardParabolic K J),
        (g 1 * h₁ : D.points K ⧸ D.standardParabolic K J)) ∈
      MulAction.orbit (D.borelSubgroup K)
        ((h₀ : D.points K ⧸ D.standardParabolic K J),
          (h₁ : D.points K ⧸ D.standardParabolic K J))) :
    ∃ ψ : D.doubleActionRing K J →ₐ[K] K,
      ψ.comp (D.orbitAlgHom K J h₀ h₁) = D.doubleCoordHom K g := by
  obtain ⟨b, hb⟩ := MulAction.mem_orbit_iff.mp horb
  let b0 : D.standardParabolic K ∅ :=
    ⟨(b : D.points K), (D.standardParabolic_empty K).symm ▸ b.property⟩
  have h0 : ((b : D.points K) * h₀)⁻¹ * (g 0 * h₀) ∈ D.standardParabolic K J := by
    have hc0 := congrArg Prod.fst hb
    change ((b : D.points K) * h₀ : D.points K ⧸ D.standardParabolic K J) =
      (g 0 * h₀ : D.points K ⧸ D.standardParabolic K J) at hc0
    exact QuotientGroup.eq.mp hc0
  have h1 : ((b : D.points K) * h₁)⁻¹ * (g 1 * h₁) ∈ D.standardParabolic K J := by
    have hc1 := congrArg Prod.snd hb
    change ((b : D.points K) * h₁ : D.points K ⧸ D.standardParabolic K J) =
      (g 1 * h₁ : D.points K ⧸ D.standardParabolic K J) at hc1
    exact QuotientGroup.eq.mp hc1
  let p₀ : D.standardParabolic K J := ⟨_, (D.standardParabolic K J).inv_mem h0⟩
  let p₁ : D.standardParabolic K J := ⟨_, (D.standardParabolic K J).inv_mem h1⟩
  let ψ : D.doubleActionRing K J →ₐ[K] K :=
    Algebra.TensorProduct.lift
      ((D.parabolicPointsEquiv K ∅).symm b0).ofConv
      (Algebra.TensorProduct.lift
        ((D.parabolicPointsEquiv K J).symm p₀).ofConv
        ((D.parabolicPointsEquiv K J).symm p₁).ofConv
        (fun _ _ ↦ Commute.all _ _))
      (fun _ _ ↦ Commute.all _ _)
  refine ⟨ψ, ?_⟩
  have hB : AlgHom.mapValue ψ (toConv (D.bialgBorelFactor K J).toAlgHom) =
      (D.coordPointsEquiv K).symm (b : D.points K) := by
    apply (D.coordPointsEquiv K).injective; rw [MulEquiv.apply_symm_apply]
    have hB_eq : AlgHom.mapValue ψ (toConv (D.bialgBorelFactor K J).toAlgHom) =
        toConv (((D.parabolicPointsEquiv K ∅).symm b0).ofConv.comp
          (D.parabolicQuotientMap K ∅).hom.toAlgHom) := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
      simp [AlgHom.mapValue_apply, bialgBorelFactor, ψ]
    rw [hB_eq]
    simpa [b0] using D.coordPointsEquiv_comp_parabolicQuotientMap K ∅
      ((D.parabolicPointsEquiv K ∅).symm b0)
  have hP0 : AlgHom.mapValue ψ (toConv (D.bialgParabolicLeft K J).toAlgHom) =
      (D.coordPointsEquiv K).symm (p₀ : D.points K) := by
    apply (D.coordPointsEquiv K).injective; rw [MulEquiv.apply_symm_apply]
    have hP0_eq : AlgHom.mapValue ψ (toConv (D.bialgParabolicLeft K J).toAlgHom) =
        toConv (((D.parabolicPointsEquiv K J).symm p₀).ofConv.comp
          (D.parabolicQuotientMap K J).hom.toAlgHom) := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
      simp [AlgHom.mapValue_apply, bialgParabolicLeft, ψ]
    rw [hP0_eq]
    simpa using D.coordPointsEquiv_comp_parabolicQuotientMap K J
      ((D.parabolicPointsEquiv K J).symm p₀)
  have hP1 : AlgHom.mapValue ψ (toConv (D.bialgParabolicRight K J).toAlgHom) =
      (D.coordPointsEquiv K).symm (p₁ : D.points K) := by
    apply (D.coordPointsEquiv K).injective; rw [MulEquiv.apply_symm_apply]
    have hP1_eq : AlgHom.mapValue ψ (toConv (D.bialgParabolicRight K J).toAlgHom) =
        toConv (((D.parabolicPointsEquiv K J).symm p₁).ofConv.comp
          (D.parabolicQuotientMap K J).hom.toAlgHom) := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
      simp [AlgHom.mapValue_apply, bialgParabolicRight, ψ]
    rw [hP1_eq]
    simpa using D.coordPointsEquiv_comp_parabolicQuotientMap K J
      ((D.parabolicPointsEquiv K J).symm p₁)
  have hg₀ : (b : D.points K) * (h₀ * (p₀ : D.points K)⁻¹ * h₀⁻¹) = g 0 :=
    group_conj_cancel₂ (b : D.points K) h₀ (g 0)
  have hg₁ : (b : D.points K) * (h₁ * (p₁ : D.points K)⁻¹ * h₁⁻¹) = g 1 :=
    group_conj_cancel₂ (b : D.points K) h₁ (g 1)
  have hleft : AlgHom.mapValue ψ (toConv ((D.orbitAlgHom K J h₀ h₁).comp
      Algebra.TensorProduct.includeLeft)) = (D.coordPointsEquiv K).symm (g 0) := by
    apply (D.coordPointsEquiv K).injective
    rw [D.mapValue_orbitAlgHom_includeLeft K J h₀ h₁ ψ, D.mapValue_ofId_self K, hB, hP0]
    simp only [map_mul, map_inv, MulEquiv.apply_symm_apply]
    exact hg₀
  have hright : AlgHom.mapValue ψ (toConv ((D.orbitAlgHom K J h₀ h₁).comp
      (Algebra.TensorProduct.includeRight (R := K) (A := D.coordRing K)
        (B := D.coordRing K)))) = (D.coordPointsEquiv K).symm (g 1) := by
    apply (D.coordPointsEquiv K).injective
    rw [D.mapValue_orbitAlgHom_includeRight K J h₀ h₁ ψ, D.mapValue_ofId_self K, hB, hP1]
    simp only [map_mul, map_inv, MulEquiv.apply_symm_apply]
    exact hg₁
  apply Algebra.TensorProduct.ext'; intro a b'
  have ha := DFunLike.congr_fun (congrArg WithConv.ofConv hleft) a
  have hb' := DFunLike.congr_fun (congrArg WithConv.ofConv hright) b'
  simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply]
    at ha hb'
  have hab' : a ⊗ₜ[K] b' = (a ⊗ₜ[K] (1 : D.coordRing K)) * ((1 : D.coordRing K) ⊗ₜ[K] b') := by simp
  rw [AlgHom.comp_apply, hab', map_mul, map_mul, ha, hb']
  simp [doubleCoordHom_tmul]

/-- Over an algebraically closed field `K`, the preimage under `doubleCoordPoint` of the
scheme-theoretic orbit of `η[X]` is the right translate by `(h₀⁻¹, h₁⁻¹)` of the
`(B × P_J × P_J)`-orbit of `(h₀, h₁)`. -/
theorem preimage_orbit_eq_rightTranslate [IsAlgClosed K] (h₀ h₁ : D.points K) :
    let _ := D.doubleSchemeModObj K J h₀ h₁
    D.doubleCoordPoint K ⁻¹' TauCeti.SchemeAction.orbit
        ((Spec (.of (D.doubleActionRing K J))).asOver (Spec (.of K)))
        (MonObj.one (X := (Spec (.of (D.doubleSpaceRing K))).asOver (Spec (.of K)))) =
      (fun g : Fin 2 → D.points K ↦ ![g 0 * h₀, g 1 * h₁]) ⁻¹'
        ((fun g : Fin 2 → D.points K ↦
            ((g 0 : D.points K ⧸ D.standardParabolic K J),
              (g 1 : D.points K ⧸ D.standardParabolic K J))) ⁻¹'
          MulAction.orbit (D.borelSubgroup K)
            ((h₀ : D.points K ⧸ D.standardParabolic K J),
              (h₁ : D.points K ⧸ D.standardParabolic K J))) := by
  intro _
  ext g
  change D.doubleCoordPoint K g ∈ TauCeti.SchemeAction.orbit
      ((Spec (.of (D.doubleActionRing K J))).asOver (Spec (.of K)))
      (MonObj.one (X := (Spec (.of (D.doubleSpaceRing K))).asOver (Spec (.of K)))) ↔
    ((g 0 * h₀ : D.points K ⧸ D.standardParabolic K J),
      (g 1 * h₁ : D.points K ⧸ D.standardParabolic K J)) ∈
      MulAction.orbit (D.borelSubgroup K)
        ((h₀ : D.points K ⧸ D.standardParabolic K J),
          (h₁ : D.points K ⧸ D.standardParabolic K J))
  exact (D.mem_orbit_iff_exists_algHom K J h₀ h₁ g).trans
    ⟨D.mem_doubleCoset_of_exists_algHom K J h₀ h₁ g,
      D.exists_algHom_of_mem_doubleCoset K J h₀ h₁ g⟩

end ConjugatedAction

end TauCeti.DynkinType.ChevalleyDatum
