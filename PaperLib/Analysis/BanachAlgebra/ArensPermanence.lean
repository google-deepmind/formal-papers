module

public import PaperLib.Analysis.BanachAlgebra.ArensRegularity
public import PaperLib.Analysis.BanachAlgebra.ContinuousMorphism
public import PaperLib.Analysis.BanachAlgebra.DiscreteConvolution
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Data.Nat.Log
import TauCeti.Analysis.Normed.Algebra.Unitization.Basic
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

/-!
# Permanence Properties and Benchmarks for Arens Regularity

This module develops structural permanence properties and infinite-dimensional benchmarks on top of
`BanachAlgebra.IsArensRegular` (`PaperLib.Analysis.BanachAlgebra.ArensRegularity`).

Specifically, we prove:
- Continuous multiplicative functionals on `A` extend to multiplicative functionals on `A**` for
  both Arens products, commutative algebras satisfy `arensMulRev F G = arensMul G F`, and reflexive
  normed algebras (`Function.Surjective (inclusionInDoubleDual 𝕜 A)`) are Arens regular.
- Permanence under topological non-unital algebra isomorphisms (`A ≃ₙA[𝕜] B`), equivalence for
  binary direct products (`IsArensRegular 𝕜 (A × B) ↔ IsArensRegular 𝕜 A ∧ IsArensRegular 𝕜 B`),
  equivalence for the external $\ell^1$-unitization
  (`IsArensRegular 𝕜 (WithLp 1 (Unitization 𝕜 A)) ↔ IsArensRegular 𝕜 A`), and heredity to arbitrary
  non-unital subalgebras over `[RCLike 𝕜]` via Hahn–Banach norm-preserving extension.
- Positive non-unital, non-reflexive benchmark: for any discrete index type `ι` and `[RCLike 𝕜]`,
  `C₀(ι, 𝕜)` is Arens regular (`ZeroAtInftyContinuousMap.isArensRegular_of_discrete`).
- Negative benchmark: for `[RCLike 𝕜]`, the discrete additive semigroup convolution Banach algebra
  `DiscreteConvolution.MonoidLpOneAlgebra 𝕜 (Multiplicative ℕ)` (`ℓ¹(ℕ, +)`) is **not** Arens
  regular (`DiscreteConvolution.MonoidLpOneAlgebra.not_isArensRegular_multiplicative_nat`), proved
  via a Hahn–Banach Banach limit and dyadic parity of `Nat.log 2` along `2 ^ (2 * k)` and
  `2 ^ (2 * j + 1)`.

## Main declarations

- `BanachAlgebra.IsArensRegular.arensMul_eq_arensMulRev`: pointwise equality of `arensMul` and
  `arensMulRev` from `IsArensRegular`.
- `BanachAlgebra.arensMul_apply_of_map_mul`, `BanachAlgebra.arensMulRev_apply_of_map_mul`:
  both Arens products evaluate to `F χ * G χ` on any continuous multiplicative functional `χ`.
- `BanachAlgebra.arensMulRev_eq_arensMul_swap`: reversal symmetry `F ◇ G = G □ F` for commutative
  algebras.
- `BanachAlgebra.isArensRegular_of_surjective_inclusionInDoubleDual`: reflexive criterion.
- `BanachAlgebra.IsArensRegular.of_continuousNonUnitalAlgEquiv`,
  `BanachAlgebra.isArensRegular_iff_of_continuousNonUnitalAlgEquiv`: isomorphism invariance.
- `BanachAlgebra.isArensRegular_prod_iff`, `BanachAlgebra.IsArensRegular.prod`: binary products.
- `BanachAlgebra.isArensRegular_unitization_iff`, `BanachAlgebra.IsArensRegular.unitization`:
  external $\ell^1$-unitization.
- `BanachAlgebra.IsArensRegular.nonUnitalSubalgebra`: heredity to non-unital subalgebras over
  `[RCLike 𝕜]`.
- `ZeroAtInftyContinuousMap.isArensRegular_of_discrete`: `C₀(ι, 𝕜)` is Arens regular for every
  discrete index set `ι`.
- `DiscreteConvolution.MonoidLpOneAlgebra.not_isArensRegular_multiplicative_nat`: `ℓ¹(ℕ, +)` is not
  Arens regular.

## References

* Yemon Choi, *Triviality of the generalized Lau product associated to a Banach algebra
  homomorphism*, arXiv:1511.07868 (2015) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open ContinuousLinearMap Filter NormedSpace Set Topology
open scoped PaperLib.ContinuousNonUnitalAlg ENNReal ZeroAtInfty

namespace BanachAlgebra

section General

attribute [local instance] ContinuousLinearMap.strongDualSeminormedAddCommGroup
  ContinuousLinearMap.strongDualNormedSpace
  ContinuousLinearMap.strongBidualSeminormedAddCommGroup
  ContinuousLinearMap.strongBidualNormedSpace

variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [NonUnitalSeminormedRing A]
  [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]

/-- Pointwise form of Arens regularity on two bidual elements `F` and `G`. -/
theorem IsArensRegular.arensMul_eq_arensMulRev (h : IsArensRegular 𝕜 A)
    (F G : StrongDual 𝕜 (StrongDual 𝕜 A)) :
    TauCeti.arensMul 𝕜 A F G = TauCeti.arensMulRev 𝕜 A F G :=
  h F G

/-- Every continuous multiplicative linear functional `χ` on `A` extends to a multiplicative
functional `F ↦ F χ` for the first Arens product on `A**`. -/
theorem arensMul_apply_of_map_mul (F G : StrongDual 𝕜 (StrongDual 𝕜 A))
    (χ : StrongDual 𝕜 A) (hχ : ∀ a b : A, χ (a * b) = χ a * χ b) :
    TauCeti.arensMul 𝕜 A F G χ = F χ * G χ := by
  rw [TauCeti.arensMul_apply]
  have h1 : ∀ a : A, (mul 𝕜 A).bilinearTranspose χ a = χ a • χ := by
    intro a
    ext b
    simp [hχ a b, smul_eq_mul]
  have h2 : (mul 𝕜 A).bilinearTranspose.bilinearTranspose G χ = G χ • χ := by
    ext a
    simp [h1 a, map_smul, smul_eq_mul, mul_comm]
  rw [h2, map_smul, smul_eq_mul, mul_comm]

/-- Every continuous multiplicative linear functional `χ` on `A` extends to a multiplicative
functional `F ↦ F χ` for the second Arens product on `A**`. -/
theorem arensMulRev_apply_of_map_mul (F G : StrongDual 𝕜 (StrongDual 𝕜 A))
    (χ : StrongDual 𝕜 A) (hχ : ∀ a b : A, χ (a * b) = χ a * χ b) :
    TauCeti.arensMulRev 𝕜 A F G χ = F χ * G χ := by
  rw [TauCeti.arensMulRev_apply]
  have h1 : ∀ b : A, (mul 𝕜 A).flip.bilinearTranspose χ b = χ b • χ := by
    intro b
    ext a
    simp [hχ a b, smul_eq_mul, mul_comm]
  have h2 : (mul 𝕜 A).flip.bilinearTranspose.bilinearTranspose F χ = F χ • χ := by
    ext b
    simp [h1 b, map_smul, smul_eq_mul, mul_comm]
  rw [h2, map_smul, smul_eq_mul]

/-- If the canonical evaluation `inclusionInDoubleDual 𝕜 A : A →L[𝕜] A**` is surjective (i.e. `A`
is reflexive), then `A` is Arens regular. -/
theorem isArensRegular_of_surjective_inclusionInDoubleDual
    (hsurj : Function.Surjective (inclusionInDoubleDual 𝕜 A)) :
    IsArensRegular 𝕜 A :=
  (isArensRegular_and_isStronglyArensIrregular_iff_surjective.mpr hsurj).1

end General

section Commutative

attribute [local instance] ContinuousLinearMap.strongDualSeminormedAddCommGroup
  ContinuousLinearMap.strongDualNormedSpace
  ContinuousLinearMap.strongBidualSeminormedAddCommGroup
  ContinuousLinearMap.strongBidualNormedSpace

variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [NonUnitalSeminormedCommRing A]
  [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]

/-- On a commutative non-unital seminormed algebra, the second Arens product is the opposite of the
first Arens product: `arensMulRev 𝕜 A F G = arensMul 𝕜 A G F`. -/
theorem arensMulRev_eq_arensMul_swap (F G : StrongDual 𝕜 (StrongDual 𝕜 A)) :
    TauCeti.arensMulRev 𝕜 A F G = TauCeti.arensMul 𝕜 A G F := by
  ext f
  simp only [TauCeti.arensMulRev_apply, TauCeti.arensMul_apply]
  congr 1
  ext b
  simp only [bilinearTranspose_apply]
  congr 1
  ext a
  simp only [bilinearTranspose_apply, flip_apply, mul_apply', mul_comm]

end Commutative

section Permanence

attribute [local instance] ContinuousLinearMap.strongDualSeminormedAddCommGroup
  ContinuousLinearMap.strongDualNormedSpace
  ContinuousLinearMap.strongBidualSeminormedAddCommGroup
  ContinuousLinearMap.strongBidualNormedSpace

/-- Topological non-unital `𝕜`-algebra isomorphisms preserve Arens regularity in both directions. -/
theorem isArensRegular_iff_of_continuousNonUnitalAlgEquiv {𝕜 A B : Type*}
    [NontriviallyNormedField 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NonUnitalSeminormedRing B] [NormedSpace 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
    (e : A ≃ₙA[𝕜] B) : IsArensRegular 𝕜 A ↔ IsArensRegular 𝕜 B :=
  isArensRegular_iff_of_equiv e.toContinuousLinearEquiv (map_mul e)

/-- Arens regularity transfers across any topological non-unital `𝕜`-algebra isomorphism. -/
theorem IsArensRegular.of_continuousNonUnitalAlgEquiv {𝕜 A B : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NonUnitalSeminormedRing B] [NormedSpace 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
    (e : A ≃ₙA[𝕜] B) (hA : IsArensRegular 𝕜 A) : IsArensRegular 𝕜 B :=
  (isArensRegular_iff_of_continuousNonUnitalAlgEquiv e).mp hA

/-- A binary direct product `A × B` of non-unital seminormed `𝕜`-algebras is Arens regular if and
only if both `A` and `B` are Arens regular. -/
theorem isArensRegular_prod_iff {𝕜 A B : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NonUnitalSeminormedRing B] [NormedSpace 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] :
    IsArensRegular 𝕜 (A × B) ↔ IsArensRegular 𝕜 A ∧ IsArensRegular 𝕜 B := by
  let p₁ : A × B →L[𝕜] A := ContinuousLinearMap.fst 𝕜 A B
  let p₂ : A × B →L[𝕜] B := ContinuousLinearMap.snd 𝕜 A B
  let i₁ : A →L[𝕜] A × B := ContinuousLinearMap.inl 𝕜 A B
  let i₂ : B →L[𝕜] A × B := ContinuousLinearMap.inr 𝕜 A B
  have hp₁_mul : ∀ x y : A × B, p₁ (x * y) = p₁ x * p₁ y := fun _ _ ↦ rfl
  have hp₂_mul : ∀ x y : A × B, p₂ (x * y) = p₂ x * p₂ y := fun _ _ ↦ rfl
  have hi₁_mul : ∀ a₁ a₂ : A, i₁ (a₁ * a₂) = i₁ a₁ * i₁ a₂ :=
    fun _ _ ↦ Prod.ext rfl (mul_zero 0).symm
  have hi₂_mul : ∀ b₁ b₂ : B, i₂ (b₁ * b₂) = i₂ b₁ * i₂ b₂ :=
    fun _ _ ↦ Prod.ext (mul_zero 0).symm rfl
  refine ⟨fun hAB ↦ ⟨isArensRegular_iff.mpr fun F G ↦ ?_, isArensRegular_iff.mpr fun F G ↦ ?_⟩,
    fun ⟨hA, hB⟩ ↦ isArensRegular_iff.mpr fun F G ↦ ?_⟩
  · have h_id : ∀ H : StrongDual 𝕜 (StrongDual 𝕜 A),
        precomp 𝕜 (precomp 𝕜 p₁) (precomp 𝕜 (precomp 𝕜 i₁) H) = H := by
      intro H; ext f; rfl
    calc TauCeti.arensMul 𝕜 A F G
        = precomp 𝕜 (precomp 𝕜 p₁) (precomp 𝕜 (precomp 𝕜 i₁) (TauCeti.arensMul 𝕜 A F G)) :=
          (h_id _).symm
      _ = precomp 𝕜 (precomp 𝕜 p₁)
            (TauCeti.arensMul 𝕜 (A × B) (precomp 𝕜 (precomp 𝕜 i₁) F)
              (precomp 𝕜 (precomp 𝕜 i₁) G)) := by
          rw [precomp_precomp_arensMul i₁ hi₁_mul]
      _ = precomp 𝕜 (precomp 𝕜 p₁)
            (TauCeti.arensMulRev 𝕜 (A × B) (precomp 𝕜 (precomp 𝕜 i₁) F)
              (precomp 𝕜 (precomp 𝕜 i₁) G)) := by
          rw [hAB.arensMul_eq_arensMulRev]
      _ = precomp 𝕜 (precomp 𝕜 p₁) (precomp 𝕜 (precomp 𝕜 i₁) (TauCeti.arensMulRev 𝕜 A F G)) := by
          rw [← precomp_precomp_arensMulRev i₁ hi₁_mul]
      _ = TauCeti.arensMulRev 𝕜 A F G := h_id _
  · have h_id : ∀ H : StrongDual 𝕜 (StrongDual 𝕜 B),
        precomp 𝕜 (precomp 𝕜 p₂) (precomp 𝕜 (precomp 𝕜 i₂) H) = H := by
      intro H; ext f; rfl
    calc TauCeti.arensMul 𝕜 B F G
        = precomp 𝕜 (precomp 𝕜 p₂) (precomp 𝕜 (precomp 𝕜 i₂) (TauCeti.arensMul 𝕜 B F G)) :=
          (h_id _).symm
      _ = precomp 𝕜 (precomp 𝕜 p₂)
            (TauCeti.arensMul 𝕜 (A × B) (precomp 𝕜 (precomp 𝕜 i₂) F)
              (precomp 𝕜 (precomp 𝕜 i₂) G)) := by
          rw [precomp_precomp_arensMul i₂ hi₂_mul]
      _ = precomp 𝕜 (precomp 𝕜 p₂)
            (TauCeti.arensMulRev 𝕜 (A × B) (precomp 𝕜 (precomp 𝕜 i₂) F)
              (precomp 𝕜 (precomp 𝕜 i₂) G)) := by
          rw [hAB.arensMul_eq_arensMulRev]
      _ = precomp 𝕜 (precomp 𝕜 p₂) (precomp 𝕜 (precomp 𝕜 i₂) (TauCeti.arensMulRev 𝕜 B F G)) := by
          rw [← precomp_precomp_arensMulRev i₂ hi₂_mul]
      _ = TauCeti.arensMulRev 𝕜 B F G := h_id _
  · have h_decomp : ∀ (H : StrongDual 𝕜 (StrongDual 𝕜 (A × B))) (f : StrongDual 𝕜 (A × B)),
        H f = precomp 𝕜 (precomp 𝕜 p₁) H (f.comp i₁) + precomp 𝕜 (precomp 𝕜 p₂) H (f.comp i₂) := by
      intro H f
      have hf : f = (f.comp i₁).comp p₁ + (f.comp i₂).comp p₂ := by
        apply ContinuousLinearMap.ext
        rintro ⟨a, b⟩
        have hpair : f (a, b) = f (a, 0) + f (0, b) := by
          rw [← map_add]
          exact congrArg f (Prod.ext (add_zero a).symm (zero_add b).symm)
        simpa [i₁, i₂, p₁, p₂] using hpair
      conv_lhs => rw [hf]
      rw [map_add]
      rfl
    ext f
    rw [h_decomp (TauCeti.arensMul 𝕜 (A × B) F G) f,
      h_decomp (TauCeti.arensMulRev 𝕜 (A × B) F G) f,
      precomp_precomp_arensMul p₁ hp₁_mul, precomp_precomp_arensMul p₂ hp₂_mul,
      precomp_precomp_arensMulRev p₁ hp₁_mul, precomp_precomp_arensMulRev p₂ hp₂_mul,
      hA.arensMul_eq_arensMulRev, hB.arensMul_eq_arensMulRev]

/-- Binary direct product of two Arens regular normed algebras is Arens regular. -/
theorem IsArensRegular.prod {𝕜 A B : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NonUnitalSeminormedRing B] [NormedSpace 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
    (hA : IsArensRegular 𝕜 A) (hB : IsArensRegular 𝕜 B) :
    IsArensRegular 𝕜 (A × B) :=
  isArensRegular_prod_iff.mpr ⟨hA, hB⟩

/-- The external $\ell^1$-unitization `WithLp 1 (Unitization 𝕜 A)` of a non-unital normed
`𝕜`-algebra `A` is Arens regular if and only if `A` is Arens regular. -/
theorem isArensRegular_unitization_iff {𝕜 A : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] :
    IsArensRegular 𝕜 (WithLp 1 (Unitization 𝕜 A)) ↔ IsArensRegular 𝕜 A := by
  let inrL : A →L[𝕜] WithLp 1 (Unitization 𝕜 A) := WithLp.unitizationInrL 𝕜 A
  let sndL : WithLp 1 (Unitization 𝕜 A) →L[𝕜] A := WithLp.unitizationSndL 𝕜 A
  let fstL : WithLp 1 (Unitization 𝕜 A) →L[𝕜] 𝕜 :=
    (WithLp.unitizationFstA 𝕜 A).toContinuousLinearMap
  have hinr_mul : ∀ a b : A, inrL (a * b) = inrL a * inrL b := WithLp.unitizationInrL_mul 𝕜 A
  have hsnd_inr : ∀ H : StrongDual 𝕜 (StrongDual 𝕜 A),
      precomp 𝕜 (precomp 𝕜 sndL) (precomp 𝕜 (precomp 𝕜 inrL) H) = H := by
    intro H
    ext g
    change H ((g.comp sndL).comp inrL) = H g
    congr 1
    ext a
    simp [inrL, sndL]
  refine ⟨fun hU ↦ isArensRegular_iff.mpr fun F G ↦ ?_,
    fun hA ↦ isArensRegular_iff.mpr fun F G ↦ ?_⟩
  · calc TauCeti.arensMul 𝕜 A F G
        = precomp 𝕜 (precomp 𝕜 sndL) (precomp 𝕜 (precomp 𝕜 inrL) (TauCeti.arensMul 𝕜 A F G)) :=
          (hsnd_inr _).symm
      _ = precomp 𝕜 (precomp 𝕜 sndL)
            (TauCeti.arensMul 𝕜 (WithLp 1 (Unitization 𝕜 A))
              (precomp 𝕜 (precomp 𝕜 inrL) F) (precomp 𝕜 (precomp 𝕜 inrL) G)) := by
          rw [precomp_precomp_arensMul inrL hinr_mul]
      _ = precomp 𝕜 (precomp 𝕜 sndL)
            (TauCeti.arensMulRev 𝕜 (WithLp 1 (Unitization 𝕜 A))
              (precomp 𝕜 (precomp 𝕜 inrL) F) (precomp 𝕜 (precomp 𝕜 inrL) G)) := by
          rw [hU.arensMul_eq_arensMulRev]
      _ = precomp 𝕜 (precomp 𝕜 sndL)
            (precomp 𝕜 (precomp 𝕜 inrL) (TauCeti.arensMulRev 𝕜 A F G)) := by
          rw [← precomp_precomp_arensMulRev inrL hinr_mul]
      _ = TauCeti.arensMulRev 𝕜 A F G := hsnd_inr _
  · have h_split : ∀ H : StrongDual 𝕜 (StrongDual 𝕜 (WithLp 1 (Unitization 𝕜 A))),
        H = inclusionInDoubleDual 𝕜 (WithLp 1 (Unitization 𝕜 A)) (H fstL • 1) +
          precomp 𝕜 (precomp 𝕜 inrL) (precomp 𝕜 (precomp 𝕜 sndL) H) := by
      intro H
      ext f
      have hf : f = f 1 • fstL + (f.comp inrL).comp sndL := by
        ext u
        conv_lhs => rw [WithLp.unitization_eq_fst_smul_one_add_inr u]
        simp only [map_add, map_smul, add_apply, smul_apply, comp_apply,
          fstL, inrL, sndL, ContinuousAlgHom.coe_toContinuousLinearMap,
          WithLp.unitizationFstA_apply, WithLp.unitizationInrL_apply,
          WithLp.unitizationSndL_apply, smul_eq_mul]
        rw [mul_comm]
      conv_lhs => rw [hf]
      simp [map_add, map_smul, smul_eq_mul, mul_comm]
    let uF := F fstL • (1 : WithLp 1 (Unitization 𝕜 A))
    let uG := G fstL • (1 : WithLp 1 (Unitization 𝕜 A))
    let FA := precomp 𝕜 (precomp 𝕜 sndL) F
    let GA := precomp 𝕜 (precomp 𝕜 sndL) G
    rw [h_split F, h_split G]
    simp only [map_add, add_apply]
    have h11 :
        TauCeti.arensMul 𝕜 (WithLp 1 (Unitization 𝕜 A))
            (inclusionInDoubleDual 𝕜 _ uF) (inclusionInDoubleDual 𝕜 _ uG) =
          TauCeti.arensMulRev 𝕜 (WithLp 1 (Unitization 𝕜 A))
            (inclusionInDoubleDual 𝕜 _ uF) (inclusionInDoubleDual 𝕜 _ uG) :=
      TauCeti.arensMul_inclusionInDoubleDual_left_eq_arensMulRev uF _
    have h21 :
        TauCeti.arensMul 𝕜 (WithLp 1 (Unitization 𝕜 A))
            (precomp 𝕜 (precomp 𝕜 inrL) FA) (inclusionInDoubleDual 𝕜 _ uG) =
          TauCeti.arensMulRev 𝕜 (WithLp 1 (Unitization 𝕜 A))
            (precomp 𝕜 (precomp 𝕜 inrL) FA) (inclusionInDoubleDual 𝕜 _ uG) :=
      TauCeti.arensMul_inclusionInDoubleDual_right_eq_arensMulRev _ uG
    have h12 :
        TauCeti.arensMul 𝕜 (WithLp 1 (Unitization 𝕜 A))
            (inclusionInDoubleDual 𝕜 _ uF) (precomp 𝕜 (precomp 𝕜 inrL) GA) =
          TauCeti.arensMulRev 𝕜 (WithLp 1 (Unitization 𝕜 A))
            (inclusionInDoubleDual 𝕜 _ uF) (precomp 𝕜 (precomp 𝕜 inrL) GA) :=
      TauCeti.arensMul_inclusionInDoubleDual_left_eq_arensMulRev uF _
    have h22 :
        TauCeti.arensMul 𝕜 (WithLp 1 (Unitization 𝕜 A))
            (precomp 𝕜 (precomp 𝕜 inrL) FA) (precomp 𝕜 (precomp 𝕜 inrL) GA) =
          TauCeti.arensMulRev 𝕜 (WithLp 1 (Unitization 𝕜 A))
            (precomp 𝕜 (precomp 𝕜 inrL) FA) (precomp 𝕜 (precomp 𝕜 inrL) GA) := by
      rw [← precomp_precomp_arensMul inrL hinr_mul,
        ← precomp_precomp_arensMulRev inrL hinr_mul,
        hA.arensMul_eq_arensMulRev]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) h11 h21) (congrArg₂ (· + ·) h12 h22)

/-- If `A` is Arens regular, then so is its external $\ell^1$-unitization
`WithLp 1 (Unitization 𝕜 A)`. -/
theorem IsArensRegular.unitization {𝕜 A : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    (hA : IsArensRegular 𝕜 A) : IsArensRegular 𝕜 (WithLp 1 (Unitization 𝕜 A)) :=
  isArensRegular_unitization_iff.mpr hA

/-- Over `𝕜` satisfying `[RCLike 𝕜]`, every non-unital subalgebra `S` of an Arens regular
seminormed `𝕜`-algebra `A` is Arens regular (without requiring `S` to be closed or finite
codimension). -/
theorem IsArensRegular.nonUnitalSubalgebra {𝕜 A : Type*} [RCLike 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    (hA : IsArensRegular 𝕜 A) (S : NonUnitalSubalgebra 𝕜 A) :
    IsArensRegular 𝕜 S := by
  rw [isArensRegular_iff]
  intro F G
  let j : S →L[𝕜] A := S.toSubmodule.subtypeL
  have hj_mul : ∀ x y : S, j (x * y) = j x * j y := fun _ _ ↦ rfl
  have h_eq : precomp 𝕜 (precomp 𝕜 j) (TauCeti.arensMul 𝕜 S F G) =
      precomp 𝕜 (precomp 𝕜 j) (TauCeti.arensMulRev 𝕜 S F G) := by
    rw [precomp_precomp_arensMul j hj_mul, precomp_precomp_arensMulRev j hj_mul,
      hA.arensMul_eq_arensMulRev]
  ext g
  obtain ⟨f, hf, -⟩ := exists_extension_norm_eq S.toSubmodule g
  have hfg : precomp 𝕜 j f = g := by
    ext x
    exact hf x
  have h_eval := DFunLike.congr_fun h_eq f
  change TauCeti.arensMul 𝕜 S F G (precomp 𝕜 j f) =
    TauCeti.arensMulRev 𝕜 S F G (precomp 𝕜 j f) at h_eval
  rwa [hfg] at h_eval

end Permanence

end BanachAlgebra

/-! ### Positive witness: `C₀(ι, 𝕜)` on an arbitrary discrete index set -/

namespace ZeroAtInftyContinuousMap

section DiscreteArensRegular

attribute [local instance] ContinuousLinearMap.strongDualSeminormedAddCommGroup
  ContinuousLinearMap.strongDualNormedSpace
  ContinuousLinearMap.strongBidualSeminormedAddCommGroup
  ContinuousLinearMap.strongBidualNormedSpace

/-- For any discrete index type `ι` and `[RCLike 𝕜]`, the non-unital Banach algebra `C₀(ι, 𝕜)` of
scalar functions vanishing at infinity with pointwise multiplication and supremum norm is Arens
regular. -/
theorem isArensRegular_of_discrete {𝕜 ι : Type*} [RCLike 𝕜]
    [TopologicalSpace ι] [DiscreteTopology ι] :
    BanachAlgebra.IsArensRegular 𝕜 C₀(ι, 𝕜) := by
  classical
  rw [BanachAlgebra.isArensRegular_iff]
  intro F G
  have heval_mul : ∀ (i : ι) (x y : C₀(ι, 𝕜)),
      evalCLM 𝕜 i (x * y) = evalCLM 𝕜 i x * evalCLM 𝕜 i y := fun i x y ↦ by simp
  have h_on_eval : ∀ i : ι,
      TauCeti.arensMul 𝕜 C₀(ι, 𝕜) F G (evalCLM 𝕜 i) =
        TauCeti.arensMulRev 𝕜 C₀(ι, 𝕜) F G (evalCLM 𝕜 i) := fun i ↦ by
    rw [BanachAlgebra.arensMul_apply_of_map_mul F G (evalCLM 𝕜 i) (heval_mul i),
      BanachAlgebra.arensMulRev_apply_of_map_mul F G (evalCLM 𝕜 i) (heval_mul i)]
  ext f
  let a : lp (fun _ : ι ↦ 𝕜) 1 := (dualEquiv 𝕜 ι).symm f
  let D : lp (fun _ : ι ↦ 𝕜) 1 →L[𝕜] StrongDual 𝕜 C₀(ι, 𝕜) :=
    (dualEquiv 𝕜 ι).toContinuousLinearEquiv.toContinuousLinearMap
  have h_sum_lp : HasSum (fun i : ι ↦ lp.single 1 i (a i)) a :=
    lp.hasSum_single ENNReal.one_ne_top a
  have h_sum_dual : HasSum (fun i : ι ↦ a i • evalCLM 𝕜 i) f := by
    have hD := h_sum_lp.mapL D
    have hDa : D a = f := (dualEquiv 𝕜 ι).apply_symm_apply f
    have hDi : ∀ i : ι, D (lp.single 1 i (a i)) = a i • evalCLM 𝕜 i := by
      intro i
      have hlin : lp.single 1 i (a i) = a i • (lp.single 1 i 1 : lp (fun _ : ι ↦ 𝕜) 1) := by
        ext j
        simp [lp.single_apply, Pi.single_apply]
      rw [hlin, map_smul]
      congr 1
      change dualEquiv 𝕜 ι (lp.single 1 i 1) = evalCLM 𝕜 i
      rw [← dualEquiv_symm_evalCLM (𝕜 := 𝕜) i, (dualEquiv 𝕜 ι).apply_symm_apply]
    simpa only [hDa, hDi] using hD
  have h₁ := h_sum_dual.mapL (TauCeti.arensMul 𝕜 C₀(ι, 𝕜) F G)
  have h₂ := h_sum_dual.mapL (TauCeti.arensMulRev 𝕜 C₀(ι, 𝕜) F G)
  have h_eq_terms :
      (fun i : ι ↦ TauCeti.arensMul 𝕜 C₀(ι, 𝕜) F G (a i • evalCLM 𝕜 i)) =
        (fun i : ι ↦ TauCeti.arensMulRev 𝕜 C₀(ι, 𝕜) F G (a i • evalCLM 𝕜 i)) := by
    ext i
    simp only [map_smul, h_on_eval i]
  rw [h_eq_terms] at h₁
  exact h₁.unique h₂

end DiscreteArensRegular

end ZeroAtInftyContinuousMap

/-! ### Negative witness: `ℓ¹(ℕ, +)` is not Arens regular -/

namespace DiscreteConvolution.MonoidLpOneAlgebra

section NotArensRegular

attribute [local instance] ContinuousLinearMap.strongDualSeminormedAddCommGroup
  ContinuousLinearMap.strongDualNormedSpace
  ContinuousLinearMap.strongBidualSeminormedAddCommGroup
  ContinuousLinearMap.strongBidualNormedSpace

private def dyadicLogParity (𝕜 : Type*) [Zero 𝕜] [One 𝕜] (s : ℕ) : 𝕜 :=
  if Odd (Nat.log 2 s) then 1 else 0

private lemma dyadicLogParity_even_le_odd {𝕜 : Type*} [Zero 𝕜] [One 𝕜] {k j : ℕ} (hkj : k ≤ j) :
    dyadicLogParity 𝕜 (2 ^ (2 * k) + 2 ^ (2 * j + 1)) = 1 := by
  have hlt : 2 * k < 2 * j + 1 := by omega
  have hpow : 2 ^ (2 * k) < 2 ^ (2 * j + 1) := Nat.pow_lt_pow_right (by decide) hlt
  have hlog : Nat.log 2 (2 ^ (2 * k) + 2 ^ (2 * j + 1)) = 2 * j + 1 := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · exact Nat.le_add_left _ _
    · rw [Nat.pow_succ]
      omega
  have hodd : Odd (2 * j + 1) := ⟨j, rfl⟩
  simp [dyadicLogParity, hlog, hodd]

private lemma dyadicLogParity_odd_lt_even {𝕜 : Type*} [Zero 𝕜] [One 𝕜] {k j : ℕ} (hjk : j < k) :
    dyadicLogParity 𝕜 (2 ^ (2 * k) + 2 ^ (2 * j + 1)) = 0 := by
  have hlt : 2 * j + 1 < 2 * k := by omega
  have hpow : 2 ^ (2 * j + 1) < 2 ^ (2 * k) := Nat.pow_lt_pow_right (by decide) hlt
  have hlog : Nat.log 2 (2 ^ (2 * k) + 2 ^ (2 * j + 1)) = 2 * k := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · exact Nat.le_add_right _ _
    · rw [Nat.pow_succ]
      omega
  have hnotodd : ¬ Odd (2 * k) := by
    rw [Nat.not_odd_iff_even]
    exact ⟨k, by omega⟩
  simp [dyadicLogParity, hlog, hnotodd]

private lemma norm_dyadicLogParity_le {𝕜 : Type*} [NormedRing 𝕜] [NormOneClass 𝕜] (s : ℕ) :
    ‖dyadicLogParity 𝕜 s‖ ≤ 1 := by
  simp only [dyadicLogParity]
  split_ifs <;> simp

/-- A Hahn–Banach limit functional on `ℓ∞(ℕ, 𝕜)` agreeing with `lim_{n → ∞}` on all convergent
sequences. -/
private noncomputable def exists_banachLimit (𝕜 : Type*) [RCLike 𝕜] :
    { Λ : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) //
      ∀ (w : lp (fun _ : ℕ ↦ 𝕜) ∞) (c : 𝕜),
        (∀ᶠ n in atTop, w n = c) → Λ w = c } := by
  let convSub : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) :=
    { carrier := { w | ∃ L : 𝕜, Tendsto (fun n ↦ w n) atTop (𝓝 L) }
      zero_mem' := ⟨0, tendsto_const_nhds⟩
      add_mem' := fun ⟨L₁, h₁⟩ ⟨L₂, h₂⟩ ↦ ⟨L₁ + L₂, h₁.add h₂⟩
      smul_mem' := fun c _ ⟨L, h⟩ ↦ ⟨c • L, h.const_smul c⟩ }
  let limMap : convSub →ₗ[𝕜] 𝕜 :=
    { toFun w := limUnder atTop (fun n ↦ (w : lp (fun _ : ℕ ↦ 𝕜) ∞) n)
      map_add' := fun ⟨w₁, L₁, h₁⟩ ⟨w₂, L₂, h₂⟩ ↦ by
        change limUnder atTop (fun n ↦ w₁ n + w₂ n) =
          limUnder atTop (fun n ↦ w₁ n) + limUnder atTop (fun n ↦ w₂ n)
        rw [(h₁.add h₂).limUnder_eq, h₁.limUnder_eq, h₂.limUnder_eq]
      map_smul' := fun c ⟨w, L, h⟩ ↦ by
        change limUnder atTop (fun n ↦ c • w n) = c • limUnder atTop (fun n ↦ w n)
        rw [(h.const_smul c).limUnder_eq, h.limUnder_eq] }
  let limCLM : StrongDual 𝕜 convSub :=
    limMap.mkContinuous 1 fun ⟨w, L, h⟩ ↦ by
      have hL : limMap ⟨w, L, h⟩ = L := h.limUnder_eq
      rw [hL, one_mul]
      exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp h)
        (Eventually.of_forall fun n ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero w n)
  choose Λ hΛ _ using exists_extension_norm_eq convSub limCLM
  refine ⟨Λ, fun w c hc ↦ ?_⟩
  have h_tendsto : Tendsto (fun n ↦ w n) atTop (𝓝 c) :=
    tendsto_const_nhds.congr' (hc.mono fun _ hn ↦ hn.symm)
  have hw_mem : w ∈ convSub := ⟨c, h_tendsto⟩
  rw [hΛ ⟨w, hw_mem⟩]
  exact h_tendsto.limUnder_eq

/-- For `[RCLike 𝕜]`, the discrete additive semigroup convolution Banach algebra
`MonoidLpOneAlgebra 𝕜 (Multiplicative ℕ)` (`ℓ¹(ℕ, +)`) is **not** Arens regular. -/
theorem not_isArensRegular_multiplicative_nat (𝕜 : Type*) [RCLike 𝕜] :
    ¬ BanachAlgebra.IsArensRegular 𝕜 (MonoidLpOneAlgebra 𝕜 (Multiplicative ℕ)) := by
  intro hReg
  obtain ⟨Λ, hΛ⟩ := exists_banachLimit 𝕜
  let e : ℕ → MonoidLpOneAlgebra 𝕜 (Multiplicative ℕ) :=
    fun n ↦ single (Multiplicative.ofAdd n) 1
  have he_norm : ∀ n : ℕ, ‖e n‖ ≤ 1 := fun n ↦ by
    dsimp [e]
    rw [norm_single, norm_one]
  have he_mul : ∀ n m : ℕ, e n * e m = e (n + m) := fun n m ↦ by
    dsimp [e]
    rw [single_mul_single, ← ofAdd_add, one_mul]
  let evalEven : StrongDual 𝕜 (MonoidLpOneAlgebra 𝕜 (Multiplicative ℕ)) →L[𝕜]
      lp (fun _ : ℕ ↦ 𝕜) ∞ :=
    LinearMap.mkContinuous
      { toFun g := ⟨fun k ↦ g (e (2 ^ (2 * k))), memℓp_infty ⟨‖g‖, by
          rintro _ ⟨k, rfl⟩
          exact (g.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg g) (he_norm _))⟩⟩
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
      1 fun g ↦ by
        rw [one_mul]
        exact lp.norm_le_of_forall_le (norm_nonneg g) fun k ↦
          (g.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg g) (he_norm _))
  have hevalEven (g : StrongDual 𝕜 (MonoidLpOneAlgebra 𝕜 (Multiplicative ℕ))) (k : ℕ) :
      evalEven g k = g (e (2 ^ (2 * k))) := rfl
  let evalOdd : StrongDual 𝕜 (MonoidLpOneAlgebra 𝕜 (Multiplicative ℕ)) →L[𝕜]
      lp (fun _ : ℕ ↦ 𝕜) ∞ :=
    LinearMap.mkContinuous
      { toFun g := ⟨fun j ↦ g (e (2 ^ (2 * j + 1))), memℓp_infty ⟨‖g‖, by
          rintro _ ⟨j, rfl⟩
          exact (g.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg g) (he_norm _))⟩⟩
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
      1 fun g ↦ by
        rw [one_mul]
        exact lp.norm_le_of_forall_le (norm_nonneg g) fun j ↦
          (g.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg g) (he_norm _))
  have hevalOdd (g : StrongDual 𝕜 (MonoidLpOneAlgebra 𝕜 (Multiplicative ℕ))) (j : ℕ) :
      evalOdd g j = g (e (2 ^ (2 * j + 1))) := rfl
  let F : StrongDual 𝕜 (StrongDual 𝕜 (MonoidLpOneAlgebra 𝕜 (Multiplicative ℕ))) :=
    Λ.comp evalEven
  let G : StrongDual 𝕜 (StrongDual 𝕜 (MonoidLpOneAlgebra 𝕜 (Multiplicative ℕ))) :=
    Λ.comp evalOdd
  have h_summable : ∀ x : MonoidLpOneAlgebra 𝕜 (Multiplicative ℕ),
      Summable (fun m : Multiplicative ℕ ↦
        dyadicLogParity 𝕜 (Multiplicative.toAdd m) * x.ofConv m) :=
    fun x ↦ .of_norm_bounded (summable_norm_ofConv x) fun m ↦ by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_dyadicLogParity_le _)
  let f : StrongDual 𝕜 (MonoidLpOneAlgebra 𝕜 (Multiplicative ℕ)) :=
    LinearMap.mkContinuous
      { toFun x := ∑' m : Multiplicative ℕ,
          dyadicLogParity 𝕜 (Multiplicative.toAdd m) * x.ofConv m
        map_add' x y := by
          simp only [ofConv_add_apply, mul_add]
          exact (h_summable x).tsum_add (h_summable y)
        map_smul' c x := by
          simp only [ofConv_smul_apply, RingHom.id_apply]
          have h_eq : (fun m : Multiplicative ℕ ↦
              dyadicLogParity 𝕜 (Multiplicative.toAdd m) * (c * x.ofConv m)) =
              fun m ↦ c • (dyadicLogParity 𝕜 (Multiplicative.toAdd m) * x.ofConv m) := by
            ext m; simp [smul_eq_mul, mul_left_comm]
          rw [h_eq, (h_summable x).tsum_const_smul c, smul_eq_mul] }
      1 fun x ↦ by
        change ‖∑' m : Multiplicative ℕ,
          dyadicLogParity 𝕜 (Multiplicative.toAdd m) * x.ofConv m‖ ≤ 1 * ‖x‖
        rw [one_mul, ← tsum_norm_ofConv x]
        calc ‖∑' m : Multiplicative ℕ,
              dyadicLogParity 𝕜 (Multiplicative.toAdd m) * x.ofConv m‖
            ≤ ∑' m : Multiplicative ℕ,
                ‖dyadicLogParity 𝕜 (Multiplicative.toAdd m) * x.ofConv m‖ :=
              norm_tsum_le_tsum_norm (h_summable x).norm
          _ ≤ ∑' m : Multiplicative ℕ, ‖x.ofConv m‖ :=
              Summable.tsum_le_tsum
                (fun m ↦ by
                  rw [norm_mul]
                  exact mul_le_of_le_one_left (norm_nonneg _) (norm_dyadicLogParity_le _))
                (h_summable x).norm (summable_norm_ofConv x)
  have hf_e : ∀ n : ℕ, f (e n) = dyadicLogParity 𝕜 n := by
    intro n
    change ∑' m : Multiplicative ℕ,
      dyadicLogParity 𝕜 (Multiplicative.toAdd m) *
        (single (Multiplicative.ofAdd n) (1 : 𝕜)).ofConv m = dyadicLogParity 𝕜 n
    rw [tsum_eq_single (Multiplicative.ofAdd n)]
    · simp
    · intro m hm
      rw [ofConv_single_of_ne 1 hm, mul_zero]
  have h_box : TauCeti.arensMul 𝕜 (MonoidLpOneAlgebra 𝕜 (Multiplicative ℕ)) F G f = 1 := by
    rw [TauCeti.arensMul_apply]
    change Λ (evalEven ((mul 𝕜 _).bilinearTranspose.bilinearTranspose G f)) = 1
    apply hΛ _ 1
    filter_upwards [Filter.eventually_ge_atTop 0] with k _
    rw [hevalEven, bilinearTranspose_apply]
    change Λ (evalOdd ((mul 𝕜 _).bilinearTranspose f (e (2 ^ (2 * k))))) = 1
    apply hΛ _ 1
    filter_upwards [Filter.eventually_ge_atTop k] with j hkj
    rw [hevalOdd, bilinearTranspose_apply, mul_apply', he_mul, hf_e,
      dyadicLogParity_even_le_odd hkj]
  have h_rev : TauCeti.arensMulRev 𝕜 (MonoidLpOneAlgebra 𝕜 (Multiplicative ℕ)) F G f = 0 := by
    rw [TauCeti.arensMulRev_apply]
    change Λ (evalOdd ((mul 𝕜 _).flip.bilinearTranspose.bilinearTranspose F f)) = 0
    apply hΛ _ 0
    filter_upwards [Filter.eventually_ge_atTop 0] with j _
    rw [hevalOdd, bilinearTranspose_apply]
    change Λ (evalEven ((mul 𝕜 _).flip.bilinearTranspose f (e (2 ^ (2 * j + 1))))) = 0
    apply hΛ _ 0
    filter_upwards [Filter.eventually_gt_atTop j] with k hjk
    rw [hevalEven, bilinearTranspose_apply, flip_apply, mul_apply', he_mul, hf_e,
      dyadicLogParity_odd_lt_even hjk]
  have h_eq := DFunLike.congr_fun (hReg.arensMul_eq_arensMulRev F G) f
  rw [h_box, h_rev] at h_eq
  exact one_ne_zero h_eq

end NotArensRegular

end DiscreteConvolution.MonoidLpOneAlgebra
