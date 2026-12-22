module

public import PaperLib.RingTheory.Flat.Lazard
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.RingHom.FaithfullyFlat

import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic

/-!
# Mittag–Leffler Modules and the Bass–Raynaud–Gruson Projectivity Criterion

Let `R` be a commutative semiring (or commutative ring). Following Raynaud and Gruson
(*Invent. Math.* **13** (1971), 1–89) and Stacks Project Tags 0599, 059B, 059E, and 059K, an
`R`-module `M` is *Mittag–Leffler* (`PaperLib.Module.IsMittagLeffler`) if for every index type `ι`
and every family `Q : ι → Type*` of `R`-modules, the canonical product-tensor linear map
`TensorProduct.piRightHom R R M Q : M ⊗[R] (∀ i, Q i) →ₗ[R] (∀ i, M ⊗[R] Q i)` sending
`m ⊗ q ↦ fun i ↦ m ⊗ q i` is injective.

This module establishes under standard Lean axioms permanence, base-change, and faithfully flat
descent properties of `PaperLib.Module.IsMittagLeffler`, proves filtered dual-image stabilization
and kernel annihilation in `Module.FiniteFreePresentation R M` without Noetherian hypotheses
(Stacks Project Tag 059E), deduces the Bass–Raynaud–Gruson projectivity criterion for countably
generated modules over arbitrary commutative rings (Stacks Project Tag 059K), and provides the
concrete separation witness `ℚ` over `ℤ`.

## Main declarations

* `PaperLib.Module.IsMittagLeffler`, `PaperLib.Module.isMittagLeffler_iff`: typeclass for
  Mittag–Leffler modules via injectivity of `TensorProduct.piRightHom`.
* `PaperLib.Module.IsMittagLeffler.of_retract`, `PaperLib.Module.IsMittagLeffler.of_linearEquiv`,
  `PaperLib.Module.isMittagLeffler_congr`, `PaperLib.Module.instIsMittagLefflerDirectSum`,
  `PaperLib.Module.isMittagLeffler_directSum_iff`, `PaperLib.Module.instIsMittagLefflerProd`,
  `PaperLib.Module.instIsMittagLefflerOfFree`, `PaperLib.Module.instIsMittagLefflerOfProjective`,
  `PaperLib.Module.instIsMittagLefflerBaseChange`: permanence and base-change properties.
* `PaperLib.Module.IsMittagLeffler.of_faithfullyFlat_tensorProduct`,
  `PaperLib.Module.isMittagLeffler_of_faithfullyFlat_of_projective_tensorProduct`,
  `PaperLib.Module.flat_and_isMittagLeffler_iff_of_faithfullyFlat`: faithfully flat descent of the
  Mittag–Leffler property.
* `PaperLib.Module.FiniteFreePresentation.exists_retract_of_isMittagLeffler`: universal dual-image
  stabilization and kernel annihilation in `Module.FiniteFreePresentation R M` for flat
  Mittag–Leffler modules over arbitrary commutative rings.
* `PaperLib.Module.projective_of_countable_span_of_flat_of_isMittagLeffler`,
  `PaperLib.Module.projective_iff_flat_and_isMittagLeffler_of_countable_span`: the
  Bass–Raynaud–Gruson projectivity criterion for countably generated modules over arbitrary
  commutative rings.
* `PaperLib.Rat.not_projective_int`, `PaperLib.Rat.not_isMittagLeffler_int`: concrete separation
  witness showing `ℚ` is countably generated and flat over `ℤ`, yet neither projective nor
  Mittag–Leffler over `ℤ`.

## References

* Nathaniel Gallup, *Well-Ordered Flag Spaces as Functors of Points*, arXiv:2112.00327 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory TensorProduct LinearMap Submodule DirectSum

namespace PaperLib

/-! ### 1. Definition and permanence properties of Mittag–Leffler modules -/

section Permanence

namespace Module

/-- An `R`-module `M` over a commutative semiring `R` is *Mittag–Leffler* (at index universe `u_i`
and factor universe `u_q`) if for every index type `ι : Type u_i` and every family
`Q : ι → Type u_q` of `R`-modules, the canonical product-tensor linear map
`TensorProduct.piRightHom R R M Q : M ⊗[R] (∀ i, Q i) →ₗ[R] (∀ i, M ⊗[R] Q i)` is injective. -/
class IsMittagLeffler.{u_i, u_q, u, v} (R : Type u) [CommSemiring R]
    (M : Type v) [AddCommMonoid M] [Module R M] : Prop where
  /-- Injectivity of `TensorProduct.piRightHom R R M Q` for every `ι : Type u_i` and family
  `Q : ι → Type u_q` of `R`-modules. -/
  piRightHom_injective :
    ∀ {ι : Type u_i} (Q : ι → Type u_q) [∀ i, AddCommMonoid (Q i)] [∀ i, Module R (Q i)],
      Function.Injective (TensorProduct.piRightHom R R M Q)

section SemiringAPI

universe u_i u_q u v w u_k

variable {R : Type u} [CommSemiring R]

/-- Characterization of `PaperLib.Module.IsMittagLeffler R M` via injectivity of
`TensorProduct.piRightHom R R M Q` for all `R`-module families `Q : ι → Type u_q`. -/
@[grind =]
lemma isMittagLeffler_iff {M : Type v} [AddCommMonoid M] [Module R M] :
    IsMittagLeffler.{u_i, u_q} R M ↔
      ∀ {ι : Type u_i} (Q : ι → Type u_q) [∀ i, AddCommMonoid (Q i)] [∀ i, Module R (Q i)],
        Function.Injective (TensorProduct.piRightHom R R M Q) :=
  ⟨fun h _ Q _ _ ↦ h.piRightHom_injective Q, fun h ↦ ⟨h⟩⟩

/-- Any `R`-linear retract of a Mittag–Leffler `R`-module is Mittag–Leffler. -/
theorem IsMittagLeffler.of_retract
    {M : Type v} [AddCommMonoid M] [Module R M]
    {N : Type w} [AddCommMonoid N] [Module R N]
    [hM : IsMittagLeffler.{u_i, u_q} R M]
    (i : N →ₗ[R] M) (r : M →ₗ[R] N) (hri : r.comp i = LinearMap.id) :
    IsMittagLeffler.{u_i, u_q} R N where
  piRightHom_injective Q _ _ z₁ z₂ hz := by
    have hinj : i.rTensor (∀ j, Q j) z₁ = i.rTensor (∀ j, Q j) z₂ := by
      apply hM.piRightHom_injective Q
      have h1 := LinearMap.congr_fun (TensorProduct.piRightHom_comp_rTensor (M := Q) i) z₁
      have h2 := LinearMap.congr_fun (TensorProduct.piRightHom_comp_rTensor (M := Q) i) z₂
      simp only [LinearMap.comp_apply] at h1 h2
      rw [h1, h2, hz]
    have hret := congrArg (r.rTensor (∀ j, Q j)) hinj
    simpa only [← LinearMap.rTensor_comp_apply, hri, LinearMap.rTensor_id,
      LinearMap.id_apply] using hret

/-- Any `R`-module `R`-linearly equivalent to a Mittag–Leffler `R`-module is Mittag–Leffler. -/
theorem IsMittagLeffler.of_linearEquiv
    {M : Type v} [AddCommMonoid M] [Module R M]
    {N : Type w} [AddCommMonoid N] [Module R N]
    [IsMittagLeffler.{u_i, u_q} R M] (e : N ≃ₗ[R] M) :
    IsMittagLeffler.{u_i, u_q} R N :=
  IsMittagLeffler.of_retract e.toLinearMap e.symm.toLinearMap (LinearMap.ext e.symm_apply_apply)

/-- `R`-linearly equivalent modules simultaneously satisfy or fail `Module.IsMittagLeffler`. -/
theorem isMittagLeffler_congr
    {M : Type v} [AddCommMonoid M] [Module R M]
    {N : Type w} [AddCommMonoid N] [Module R N]
    (e : M ≃ₗ[R] N) :
    IsMittagLeffler.{u_i, u_q} R M ↔ IsMittagLeffler.{u_i, u_q} R N :=
  ⟨fun _ ↦ IsMittagLeffler.of_linearEquiv e.symm, fun _ ↦ IsMittagLeffler.of_linearEquiv e⟩

/-- Every projective `R`-module is Mittag–Leffler over `R`. -/
instance (priority := 100) instIsMittagLefflerOfProjective
    {P : Type v} [AddCommMonoid P] [Module R P] [Module.Projective R P] :
    IsMittagLeffler.{u_i, u_q} R P where
  piRightHom_injective _ _ _ := TensorProduct.piRightHom_injective R

/-- Every free `R`-module is Mittag–Leffler over `R`. -/
instance instIsMittagLefflerOfFree
    {F : Type v} [AddCommMonoid F] [Module R F] [Module.Free R F] :
    IsMittagLeffler.{u_i, u_q} R F :=
  inferInstance

/-- Universe lifting preserves `Module.IsMittagLeffler`. -/
instance instIsMittagLefflerULift
    {M : Type v} [AddCommMonoid M] [Module R M] [IsMittagLeffler.{u_i, u_q} R M] :
    IsMittagLeffler.{u_i, u_q} R (ULift.{w} M) :=
  IsMittagLeffler.of_linearEquiv ULift.moduleEquiv

/-- `ULift.{w} M` is Mittag–Leffler over `R` if and only if `M` is Mittag–Leffler over `R`. -/
theorem isMittagLeffler_ulift_iff {M : Type v} [AddCommMonoid M] [Module R M] :
    IsMittagLeffler.{u_i, u_q} R (ULift.{w} M) ↔ IsMittagLeffler.{u_i, u_q} R M :=
  isMittagLeffler_congr ULift.moduleEquiv

/-- An arbitrary direct sum `⨁ k, M k` is Mittag–Leffler over `R` if and only if each summand
`M k` is Mittag–Leffler over `R`. -/
theorem isMittagLeffler_directSum_iff
    {κ : Type u_k} {M : κ → Type v} [∀ k, AddCommMonoid (M k)] [∀ k, Module R (M k)] :
    IsMittagLeffler.{u_i, u_q} R (⨁ k, M k) ↔ ∀ k, IsMittagLeffler.{u_i, u_q} R (M k) := by
  classical
  refine ⟨fun _ k ↦ IsMittagLeffler.of_retract
      (DirectSum.lof R κ M k) (DirectSum.component R κ M k)
      (LinearMap.ext fun x ↦ DirectSum.component.lof_self R k x),
    fun hM ↦ ⟨fun {ι} Q _ _ z₁ z₂ hz ↦ ?_⟩⟩
  let eL : ((⨁ k, M k) ⊗[R] (∀ i, Q i)) ≃ₗ[R] (⨁ k, (M k ⊗[R] (∀ i, Q i))) :=
    TensorProduct.directSumLeft R R M (∀ i, Q i)
  let eR (i : ι) : ((⨁ k, M k) ⊗[R] Q i) ≃ₗ[R] (⨁ k, (M k ⊗[R] Q i)) :=
    TensorProduct.directSumLeft R R M (Q i)
  have hcomp : ∀ (z : (⨁ k, M k) ⊗[R] (∀ i, Q i)) (i : ι) (k : κ),
      eR i (TensorProduct.piRightHom R R (⨁ k', M k') Q z i) k =
        TensorProduct.piRightHom R R (M k) Q (eL z k) i := by
    intro z i k
    induction z using TensorProduct.inductionOn with
    | tmul x q =>
      induction x using DirectSum.induction_on with
      | zero => simp [zero_tmul, map_zero]
      | of k₀ m =>
        dsimp only [eL, eR]
        simp only [TensorProduct.piRightHom_tmul, ← DirectSum.lof_eq_of R,
          TensorProduct.directSumLeft_tmul_lof]
        by_cases hk : k₀ = k
        · subst hk; simp
        · have hne : k ≠ k₀ := Ne.symm hk
          rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of,
            DirectSum.of_eq_of_ne k₀ k _ hne, DirectSum.of_eq_of_ne k₀ k _ hne,
            map_zero, Pi.zero_apply]
      | add a b ha hb =>
        simp only [add_tmul, map_add, DirectSum.add_apply, Pi.add_apply] at ha hb ⊢
        rw [ha, hb]
    | add x y hx hy =>
      simp only [map_add, DirectSum.add_apply, Pi.add_apply] at hx hy ⊢
      rw [hx, hy]
  apply eL.injective
  ext k : 1
  apply (hM k).piRightHom_injective Q
  ext i
  rw [← hcomp z₁ i k, ← hcomp z₂ i k, hz]

/-- Arbitrary direct sums of Mittag–Leffler `R`-modules are Mittag–Leffler. -/
instance instIsMittagLefflerDirectSum
    {κ : Type u_k} {M : κ → Type v} [∀ k, AddCommMonoid (M k)] [∀ k, Module R (M k)]
    [∀ k, IsMittagLeffler.{u_i, u_q} R (M k)] :
    IsMittagLeffler.{u_i, u_q} R (⨁ k, M k) :=
  isMittagLeffler_directSum_iff.mpr inferInstance

/-- `Π₀ k, M k` is Mittag–Leffler over `R` if and only if every `M k` is Mittag–Leffler over `R`. -/
theorem isMittagLeffler_dfinsupp_iff
    {κ : Type u_k} {M : κ → Type v} [∀ k, AddCommMonoid (M k)] [∀ k, Module R (M k)] :
    IsMittagLeffler.{u_i, u_q} R (Π₀ k, M k) ↔ ∀ k, IsMittagLeffler.{u_i, u_q} R (M k) :=
  isMittagLeffler_directSum_iff

/-- Finitely supported dependent functions of Mittag–Leffler `R`-modules are Mittag–Leffler. -/
instance instIsMittagLefflerDFinsupp
    {κ : Type u_k} {M : κ → Type v} [∀ k, AddCommMonoid (M k)] [∀ k, Module R (M k)]
    [∀ k, IsMittagLeffler.{u_i, u_q} R (M k)] :
    IsMittagLeffler.{u_i, u_q} R (Π₀ k, M k) :=
  isMittagLeffler_dfinsupp_iff.mpr inferInstance

/-- A binary product `M × N` is Mittag–Leffler over `R` if and only if both `M` and `N` are
Mittag–Leffler over `R`. -/
theorem isMittagLeffler_prod_iff
    {M : Type v} [AddCommMonoid M] [Module R M]
    {N : Type w} [AddCommMonoid N] [Module R N] :
    IsMittagLeffler.{u_i, u_q} R (M × N) ↔
      IsMittagLeffler.{u_i, u_q} R M ∧ IsMittagLeffler.{u_i, u_q} R N := by
  refine ⟨fun _ ↦
      ⟨IsMittagLeffler.of_retract (LinearMap.inl R M N) (LinearMap.fst R M N)
          (LinearMap.ext fun _ ↦ rfl),
        IsMittagLeffler.of_retract (LinearMap.inr R M N) (LinearMap.snd R M N)
          (LinearMap.ext fun _ ↦ rfl)⟩,
    fun ⟨hM, hN⟩ ↦ ⟨fun {ι} Q _ _ z₁ z₂ hz ↦ ?_⟩⟩
  have hfst : (LinearMap.fst R M N).rTensor (∀ i, Q i) z₁ =
      (LinearMap.fst R M N).rTensor (∀ i, Q i) z₂ := by
    apply hM.piRightHom_injective Q
    have h1 := LinearMap.congr_fun
      (TensorProduct.piRightHom_comp_rTensor (M := Q) (LinearMap.fst R M N)) z₁
    have h2 := LinearMap.congr_fun
      (TensorProduct.piRightHom_comp_rTensor (M := Q) (LinearMap.fst R M N)) z₂
    simp only [LinearMap.comp_apply] at h1 h2
    rw [h1, h2, hz]
  have hsnd : (LinearMap.snd R M N).rTensor (∀ i, Q i) z₁ =
      (LinearMap.snd R M N).rTensor (∀ i, Q i) z₂ := by
    apply hN.piRightHom_injective Q
    have h1 := LinearMap.congr_fun
      (TensorProduct.piRightHom_comp_rTensor (M := Q) (LinearMap.snd R M N)) z₁
    have h2 := LinearMap.congr_fun
      (TensorProduct.piRightHom_comp_rTensor (M := Q) (LinearMap.snd R M N)) z₂
    simp only [LinearMap.comp_apply] at h1 h2
    rw [h1, h2, hz]
  have hsum_id : (LinearMap.inl R M N).comp (LinearMap.fst R M N) +
      (LinearMap.inr R M N).comp (LinearMap.snd R M N) = LinearMap.id :=
    LinearMap.ext fun ⟨_, _⟩ ↦ by simp
  have hid : ∀ z : (M × N) ⊗[R] (∀ i, Q i),
      (LinearMap.inl R M N).rTensor (∀ i, Q i) ((LinearMap.fst R M N).rTensor (∀ i, Q i) z) +
        (LinearMap.inr R M N).rTensor (∀ i, Q i) ((LinearMap.snd R M N).rTensor (∀ i, Q i) z) =
        z := fun z ↦ by
    rw [← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply,
      ← LinearMap.add_apply, ← LinearMap.rTensor_add, hsum_id,
      LinearMap.rTensor_id, LinearMap.id_apply]
  rw [← hid z₁, ← hid z₂, hfst, hsnd]

/-- Binary products of Mittag–Leffler `R`-modules are Mittag–Leffler. -/
instance instIsMittagLefflerProd
    {M : Type v} [AddCommMonoid M] [Module R M]
    {N : Type w} [AddCommMonoid N] [Module R N]
    [IsMittagLeffler.{u_i, u_q} R M] [IsMittagLeffler.{u_i, u_q} R N] :
    IsMittagLeffler.{u_i, u_q} R (M × N) :=
  isMittagLeffler_prod_iff.mpr ⟨inferInstance, inferInstance⟩

/-- Canonical `R`-linear equivalence `((S ⊗[R] M) ⊗[S] N) ≃ₗ[R] (M ⊗[R] N)` for a commutative
`R`-algebra `S`, an `R`-module `M`, and an `S`-module `N` forming a scalar tower `(R, S, N)`. -/
private noncomputable def baseChangeCancelRightEquiv
    (S : Type w) [CommSemiring S] [Algebra R S]
    (M : Type v) [AddCommMonoid M] [Module R M]
    (N : Type u_k) [AddCommMonoid N] [Module R N] [Module S N] [IsScalarTower R S N] :
    ((S ⊗[R] M) ⊗[S] N) ≃ₗ[R] (M ⊗[R] N) :=
  ((TensorProduct.comm S (S ⊗[R] M) N).trans
      (AlgebraTensorModule.cancelBaseChange R S S N M) |>.restrictScalars R).trans
    (TensorProduct.comm R N M)

private lemma baseChangeCancelRightEquiv_tmul
    (S : Type w) [CommSemiring S] [Algebra R S]
    (M : Type v) [AddCommMonoid M] [Module R M]
    (N : Type u_k) [AddCommMonoid N] [Module R N] [Module S N] [IsScalarTower R S N]
    (s : S) (m : M) (n : N) :
    baseChangeCancelRightEquiv (R := R) S M N ((s ⊗ₜ[R] m) ⊗ₜ[S] n) = m ⊗ₜ[R] (s • n) :=
  rfl

private lemma baseChangeCancelRightEquiv_symm_tmul
    (S : Type w) [CommSemiring S] [Algebra R S]
    (M : Type v) [AddCommMonoid M] [Module R M]
    (N : Type u_k) [AddCommMonoid N] [Module R N] [Module S N] [IsScalarTower R S N]
    (m : M) (n : N) :
    (baseChangeCancelRightEquiv (R := R) S M N).symm (m ⊗ₜ[R] n) = ((1 : S) ⊗ₜ[R] m) ⊗ₜ[S] n :=
  rfl

/-- Arbitrary commutative base change preserves `Module.IsMittagLeffler` (Stacks Project
Tag 059B). -/
instance instIsMittagLefflerBaseChange
    {S : Type w} [CommSemiring S] [Algebra R S]
    {M : Type v} [AddCommMonoid M] [Module R M] [hM : IsMittagLeffler.{u_i, u_q} R M] :
    IsMittagLeffler.{u_i, u_q} S (S ⊗[R] M) where
  piRightHom_injective {ι} Q _ _ z₁ z₂ hz := by
    let _ (i : ι) : Module R (Q i) := Module.compHom (Q i) (algebraMap R S)
    have _ (i : ι) : IsScalarTower R S (Q i) :=
      IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    let eL := baseChangeCancelRightEquiv (R := R) S M (∀ i, Q i)
    let eR (i : ι) := baseChangeCancelRightEquiv (R := R) S M (Q i)
    have hcomm : ∀ (z : (S ⊗[R] M) ⊗[S] (∀ i, Q i)) (i : ι),
        eR i (TensorProduct.piRightHom S S (S ⊗[R] M) Q z i) =
          TensorProduct.piRightHom R R M Q (eL z) i := by
      intro z i
      induction z using TensorProduct.inductionOn with
      | tmul sm q =>
        induction sm using TensorProduct.inductionOn with
        | tmul s m =>
          simp only [TensorProduct.piRightHom_tmul]
          rfl
        | add a b ha hb =>
          simp only [add_tmul, map_add, TensorProduct.piRightHom_tmul, Pi.add_apply] at ha hb ⊢
          rw [ha, hb]
      | add x y hx hy =>
        simp only [map_add, Pi.add_apply] at hx hy ⊢
        rw [hx, hy]
    apply eL.injective
    apply hM.piRightHom_injective Q
    ext i
    rw [← hcomm z₁ i, ← hcomm z₂ i, hz]

end SemiringAPI

end Module

end Permanence

/-! ### 2. Faithfully flat descent of Mittag–Lefferness -/

section FaithfullyFlatDescent

universe u_i u_q u u_s v

namespace Module

/-- **Faithfully flat descent of Mittag–Lefferness**: if `S` is a faithfully flat commutative
`R`-algebra and `S ⊗[R] M` is flat and Mittag–Leffler over `S`, then `M` is Mittag–Leffler over
`R`. -/
theorem IsMittagLeffler.of_faithfullyFlat_tensorProduct
    {R : Type u} [CommRing R] (S : Type u_s) [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S]
    {M : Type v} [AddCommGroup M] [Module R M]
    [Module.Flat S (S ⊗[R] M)] [hML : IsMittagLeffler.{u_i, max u_s u_q} S (S ⊗[R] M)] :
    IsMittagLeffler.{u_i, u_q} R M where
  piRightHom_injective {ι} Q _ _ := by
    have _ : Module.Flat R M := Module.Flat.of_flat_tensorProduct R M S
    let Q_S (i : ι) : Type (max u_s u_q) := S ⊗[R] Q i
    let η (i : ι) : Q i →ₗ[R] Q_S i := TensorProduct.mk R S (Q i) 1
    have hη_inj (i : ι) : Function.Injective (η i) := by
      let grp : AddCommGroup (Q i) := Module.addCommMonoidToAddCommGroup R
      exact @Module.FaithfullyFlat.tensorProduct_mk_injective R S _ _ _ _ (Q i) grp _
    let ηPi : (∀ i, Q i) →ₗ[R] (∀ i, Q_S i) := LinearMap.pi fun i ↦ (η i).comp (LinearMap.proj i)
    have hηPi_inj : Function.Injective ηPi := fun q₁ q₂ hq ↦ by
      ext i
      exact hη_inj i (congrFun hq i)
    have hlTensor_inj : Function.Injective (ηPi.lTensor M) :=
      Module.Flat.lTensor_preserves_injective_linearMap ηPi hηPi_inj
    let eL : (M ⊗[R] (∀ i, Q_S i)) ≃ₗ[R] ((S ⊗[R] M) ⊗[S] (∀ i, Q_S i)) :=
      (baseChangeCancelRightEquiv (R := R) S M (∀ i, Q_S i)).symm
    let eR (i : ι) : ((S ⊗[R] M) ⊗[S] Q_S i) ≃ₗ[R] (S ⊗[R] (M ⊗[R] Q i)) :=
      (baseChangeCancelRightEquiv (R := R) S M (Q_S i)).trans
        (TensorProduct.leftComm R M S (Q i))
    let Ψ : (M ⊗[R] (∀ i, Q i)) → (∀ i, S ⊗[R] (M ⊗[R] Q i)) := fun z i ↦
      eR i (TensorProduct.piRightHom S S (S ⊗[R] M) Q_S (eL (ηPi.lTensor M z)) i)
    have hΨ_inj : Function.Injective Ψ := fun z₁ z₂ hz ↦ by
      apply hlTensor_inj
      apply eL.injective
      apply hML.piRightHom_injective Q_S
      ext i
      exact (eR i).injective (congrFun hz i)
    have hΨ_eq : ∀ z : M ⊗[R] (∀ i, Q i),
        Ψ z = fun i ↦ (1 : S) ⊗ₜ[R] (TensorProduct.piRightHom R R M Q z i) := by
      intro z
      ext i
      induction z using TensorProduct.inductionOn with
      | tmul m q =>
        dsimp only [Ψ, eL, eR, ηPi, η]
        simp only [LinearMap.lTensor_tmul, LinearMap.pi_apply, LinearMap.comp_apply,
          LinearMap.proj_apply, baseChangeCancelRightEquiv_symm_tmul,
          TensorProduct.piRightHom_tmul, LinearEquiv.trans_apply, baseChangeCancelRightEquiv_tmul,
          one_smul]
        rfl
      | add x y hx hy =>
        dsimp only [Ψ] at hx hy ⊢
        simp only [map_add, Pi.add_apply, tmul_add]
        rw [hx, hy]
    intro z₁ z₂ hz
    apply hΨ_inj
    rw [hΨ_eq, hΨ_eq, hz]

/-- If `S` is a faithfully flat commutative `R`-algebra and `S ⊗[R] M` is projective over `S`,
then `M` is Mittag–Leffler over `R` at all universe levels. -/
theorem isMittagLeffler_of_faithfullyFlat_of_projective_tensorProduct
    {R : Type u} [CommRing R] (S : Type u_s) [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S]
    {M : Type v} [AddCommGroup M] [Module R M]
    [Module.Projective S (S ⊗[R] M)] :
    IsMittagLeffler.{u_i, u_q} R M :=
  IsMittagLeffler.of_faithfullyFlat_tensorProduct S

/-- Along a faithfully flat commutative `R`-algebra `S`, the base change `S ⊗[R] M` is flat and
Mittag–Leffler over `S` (at factor universe `max u_s u_q`) if and only if `M` is flat and
Mittag–Leffler over `R`. -/
theorem flat_and_isMittagLeffler_iff_of_faithfullyFlat
    {R : Type u} [CommRing R] (S : Type u_s) [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S]
    {M : Type v} [AddCommGroup M] [Module R M] :
    (Module.Flat S (S ⊗[R] M) ∧ IsMittagLeffler.{u_i, max u_s u_q} S (S ⊗[R] M)) ↔
      (Module.Flat R M ∧ IsMittagLeffler.{u_i, max u_s u_q} R M) := by
  refine ⟨fun ⟨_, _⟩ ↦ ⟨Module.Flat.of_flat_tensorProduct R M S, ?_⟩,
    fun ⟨_, _⟩ ↦ ⟨inferInstance, inferInstance⟩⟩
  have _ : IsMittagLeffler.{u_i, max u_s (max u_s u_q)} S (S ⊗[R] M) := ‹_›
  exact IsMittagLeffler.of_faithfullyFlat_tensorProduct S

end Module

namespace RingHom.FaithfullyFlat

/-- Ring-homomorphism form of faithfully flat descent of Mittag–Lefferness. -/
theorem isMittagLeffler_of_tensorProduct
    {R : Type u} [CommRing R] {S : Type u_s} [CommRing S] {f : R →+* S}
    (hf : f.FaithfullyFlat) {M : Type v} [AddCommGroup M] [Module R M]
    (hflat : let _ : Algebra R S := f.toAlgebra; Module.Flat S (S ⊗[R] M))
    (hML : let _ : Algebra R S := f.toAlgebra;
      Module.IsMittagLeffler.{u_i, max u_s u_q} S (S ⊗[R] M)) :
    Module.IsMittagLeffler.{u_i, u_q} R M := by
  algebraize [f]
  exact Module.IsMittagLeffler.of_faithfullyFlat_tensorProduct S

/-- If `f : R →+* S` is a faithfully flat homomorphism of commutative rings and `S ⊗[R] M` is
projective over `S`, then `M` is Mittag–Leffler over `R`. -/
theorem isMittagLeffler_of_projective_tensorProduct
    {R : Type u} [CommRing R] {S : Type u_s} [CommRing S] {f : R →+* S}
    (hf : f.FaithfullyFlat) {M : Type v} [AddCommGroup M] [Module R M]
    (hproj : let _ : Algebra R S := f.toAlgebra; Module.Projective S (S ⊗[R] M)) :
    Module.IsMittagLeffler.{u_i, u_q} R M := by
  algebraize [f]
  exact Module.isMittagLeffler_of_faithfullyFlat_of_projective_tensorProduct S

end RingHom.FaithfullyFlat

end FaithfullyFlatDescent

/-! ### 3. Filtered dual-image stabilization (Stacks Project Tag 059E) -/

section FilteredStabilization

universe u v

namespace Module.FiniteFreePresentation

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-- Coordinate transpose identity on finite free `R`-modules: for any `R`-linear map
`g : (Fin m →₀ R) →ₗ[R] (Fin n →₀ R)` and `j : Fin n`, the linear combination of dual basis
functionals `FunLike.evalLinearMap R (Fin m →₀ R) i` weighted by `g (Finsupp.single i 1) j` equals
`LinearMap.dualMap g (FunLike.evalLinearMap R (Fin n →₀ R) j)`. -/
private lemma sum_smul_lapply_eq_dualMap {m n : ℕ}
    (g : (Fin m →₀ R) →ₗ[R] (Fin n →₀ R)) (j : Fin n) :
    (∑ i : Fin m, (g (Finsupp.single i 1) j) •
      (FunLike.evalLinearMap R (Fin m →₀ R) i : Module.Dual R (Fin m →₀ R))) =
      LinearMap.dualMap g (FunLike.evalLinearMap R (Fin n →₀ R) j) := by
  apply Finsupp.lhom_ext'; intro i₀; apply LinearMap.ext_ring
  simp [Finset.sum_apply, LinearMap.dualMap_apply, Finsupp.single_apply]

/-- **Filtered dual-image stabilization (Stacks Project Tag 059E)**: over any commutative ring `R`,
if `M` is a flat Mittag–Leffler `R`-module, then every finite free presentation
`P : Module.FiniteFreePresentation R M` admits a morphism `u₀ : P ⟶ P'` in
`Module.FiniteFreePresentation R M` such that:
1. for every presentation `W` and morphism `v : P' ⟶ W` over `M`, there exists an `R`-linear map
   `ρ : (Fin W.rank →₀ R) →ₗ[R] (Fin P'.rank →₀ R)` with `ρ.comp (u₀ ≫ v).linearMap = u₀.linearMap`;
2. `ker P.hom ≤ ker u₀.linearMap` (without any Noetherian hypothesis on `R`). -/
theorem exists_retract_of_isMittagLeffler
    [Module.Flat R M] [hML : Module.IsMittagLeffler.{max u v, u} R M]
    (P : Module.FiniteFreePresentation R M) :
    ∃ (P' : Module.FiniteFreePresentation R M) (u₀ : P ⟶ P'),
      (∀ (W : Module.FiniteFreePresentation R M) (v : P' ⟶ W),
        ∃ ρ : (Fin W.rank →₀ R) →ₗ[R] (Fin P'.rank →₀ R),
          ρ.comp (u₀ ≫ v).linearMap = u₀.linearMap) ∧
      (∀ y : Fin P.rank →₀ R, P.hom y = 0 → u₀.linearMap y = 0) := by
  classical
  let ι : Type (max u v) := Σ W : Module.FiniteFreePresentation R M, (P ⟶ W)
  let RSub (p : ι) : Submodule R (Module.Dual R (Fin P.rank →₀ R)) :=
    LinearMap.range (LinearMap.dualMap p.2.linearMap)
  let Q (p : ι) : Type u := Module.Dual R (Fin P.rank →₀ R) ⧸ RSub p
  let q (i : Fin P.rank) : ∀ p : ι, Q p := fun p ↦
    (RSub p).mkQ (FunLike.evalLinearMap R (Fin P.rank →₀ R) i)
  have hsum_zero_stage (p : ι) :
      (∑ i : Fin P.rank, (p.2.linearMap (Finsupp.single i 1)) ⊗ₜ[R] q i p) =
        (0 : (Fin p.1.rank →₀ R) ⊗[R] Q p) := by
    let g := p.2.linearMap
    have hexp (i : Fin P.rank) : g (Finsupp.single i 1) =
        ∑ j : Fin p.1.rank, (g (Finsupp.single i 1) j) • Finsupp.single j (1 : R) := by
      ext j; change g (Finsupp.single i 1) j = FunLike.evalLinearMap R (Fin p.1.rank →₀ R) j _
      rw [map_sum]; simp [Finsupp.single_apply]
    calc
      ∑ i : Fin P.rank, (g (Finsupp.single i 1)) ⊗ₜ[R] q i p
          = ∑ i : Fin P.rank, ∑ j : Fin p.1.rank,
              (Finsupp.single j (1 : R)) ⊗ₜ[R] ((g (Finsupp.single i 1) j) • q i p) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            conv_lhs => rw [hexp i]
            rw [TensorProduct.sum_tmul]
            exact Finset.sum_congr rfl fun j _ ↦ TensorProduct.smul_tmul _ _ _
      _ = ∑ j : Fin p.1.rank, (Finsupp.single j (1 : R)) ⊗ₜ[R]
            (∑ i : Fin P.rank, (g (Finsupp.single i 1) j) • q i p) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ (TensorProduct.tmul_sum _ _ _).symm
      _ = 0 := Finset.sum_eq_zero fun j _ ↦ by
            have hq0 : (∑ i : Fin P.rank, (g (Finsupp.single i 1) j) • q i p) = 0 := by
              dsimp only [q]; simp only [← map_smul, ← map_sum]
              rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
                sum_smul_lapply_eq_dualMap g j]
              exact LinearMap.mem_range_self _ _
            rw [hq0, TensorProduct.tmul_zero]
  let z : M ⊗[R] (∀ p : ι, Q p) := ∑ i : Fin P.rank, (P.hom (Finsupp.single i 1)) ⊗ₜ[R] q i
  have hz_pi : TensorProduct.piRightHom R R M Q z = 0 := by
    ext p; rw [Pi.zero_apply]
    have hz_app : TensorProduct.piRightHom R R M Q z p =
        ∑ i : Fin P.rank, (P.hom (Finsupp.single i 1)) ⊗ₜ[R] q i p := by
      simp [z, map_sum, Finset.sum_apply]
    rw [hz_app]
    calc
      ∑ i : Fin P.rank, (P.hom (Finsupp.single i 1)) ⊗ₜ[R] q i p
          = p.1.hom.rTensor (Q p)
              (∑ i : Fin P.rank, (p.2.linearMap (Finsupp.single i 1)) ⊗ₜ[R] q i p) := by
            rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [LinearMap.rTensor_tmul, Module.FiniteFreePresentation.hom_comp_linearMap_apply]
      _ = 0 := by rw [hsum_zero_stage p, map_zero]
  have hz0 : z = 0 := hML.piRightHom_injective Q (hz_pi.trans (map_zero _).symm)
  have hz_swap : ∑ i : Fin P.rank, q i ⊗ₜ[R] (P.hom (Finsupp.single i 1)) =
      (0 : (∀ p : ι, Q p) ⊗[R] M) := by
    simpa [z, map_sum] using congrArg (TensorProduct.comm R M (∀ p : ι, Q p)) hz0
  obtain ⟨k, a, y, hay, haq⟩ :=
    TensorProduct.vanishesTrivially_of_sum_tmul_eq_zero_of_rTensor_injective R
      (Module.Flat.rTensor_preserves_injective_linearMap _
        (Submodule.injective_subtype (Submodule.span R (Set.range q)))) hz_swap
  let P' : Module.FiniteFreePresentation R M := ⟨k, Finsupp.linearCombination R y⟩
  let u₀Map : (Fin P.rank →₀ R) →ₗ[R] (Fin k →₀ R) :=
    Finsupp.linearCombination R fun i ↦ Finsupp.equivFunOnFinite.symm (a i)
  have hu₀_single (i : Fin P.rank) (j : Fin k) : u₀Map (Finsupp.single i 1) j = a i j := by
    simp [u₀Map]
  let u₀ : P ⟶ P' :=
    { linearMap := u₀Map
      comm := by
        apply Finsupp.lhom_ext'; intro i; apply LinearMap.ext_ring
        simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, u₀Map,
          Finsupp.linearCombination_single, one_smul]
        simpa [P', Finsupp.linearCombination_apply, Finsupp.sum_fintype] using (hay i).symm }
  have hretract : ∀ (W : Module.FiniteFreePresentation R M) (v : P' ⟶ W),
      ∃ ρ : (Fin W.rank →₀ R) →ₗ[R] (Fin P'.rank →₀ R),
        ρ.comp (u₀ ≫ v).linearMap = u₀.linearMap := fun W v ↦ by
    let p : ι := ⟨W, u₀ ≫ v⟩
    have hmem_range : ∀ j : Fin P'.rank,
        LinearMap.dualMap u₀.linearMap (FunLike.evalLinearMap R (Fin P'.rank →₀ R) j) ∈
          LinearMap.range (LinearMap.dualMap (u₀ ≫ v).linearMap) := fun j ↦ by
      have hj0 : (∑ i : Fin P.rank, a i j • q i p) = 0 := by
        simpa [Finset.sum_apply] using congrFun (haq j) p
      have hj1 : (∑ i : Fin P.rank, (u₀.linearMap (Finsupp.single i 1) j) • q i p) = 0 := by
        simpa [u₀, hu₀_single] using hj0
      dsimp only [q] at hj1; simp only [← map_smul, ← map_sum] at hj1
      rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        sum_smul_lapply_eq_dualMap u₀.linearMap j] at hj1
    choose φ hφ using hmem_range
    let ρ : (Fin W.rank →₀ R) →ₗ[R] (Fin P'.rank →₀ R) :=
      ∑ j : Fin P'.rank, (Finsupp.lsingle j).comp (φ j)
    refine ⟨ρ, LinearMap.ext fun x ↦ ?_⟩
    ext j
    change FunLike.evalLinearMap R (Fin P'.rank →₀ R) j (ρ ((u₀ ≫ v).linearMap x)) =
      u₀.linearMap x j
    simp only [ρ, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, map_sum,
      FunLike.evalLinearMap_apply, Finsupp.lsingle_apply, Finsupp.single_apply]
    simpa [LinearMap.dualMap_apply] using LinearMap.congr_fun (hφ j) x
  refine ⟨P', u₀, hretract, fun x hx ↦ ?_⟩
  let Z := Module.FiniteFreePresentation.zero R M 1
  let s₁ : Z ⟶ P' :=
    { linearMap := 0
      comm := LinearMap.ext fun _ ↦ by
        rw [LinearMap.comp_apply, LinearMap.zero_apply, map_zero,
          Module.FiniteFreePresentation.zero_hom, LinearMap.zero_apply] }
  let s₂ : Z ⟶ P' :=
    { linearMap := Finsupp.linearCombination R fun _ : Fin Z.rank ↦ u₀.linearMap x
      comm := Finsupp.lhom_ext fun _ r ↦ by
        rw [LinearMap.comp_apply, Finsupp.linearCombination_single, map_smul,
          Module.FiniteFreePresentation.hom_comp_linearMap_apply u₀ x, hx, smul_zero,
          Module.FiniteFreePresentation.zero_hom, LinearMap.zero_apply] }
  obtain ⟨W, v, hv⟩ := Module.FiniteFreePresentation.exists_coeq_of_flat s₁ s₂
  have hvx : (u₀ ≫ v).linearMap x = 0 := by
    let j₀ : Fin Z.rank := ⟨0, by simp [Z]⟩
    have happ :=
      DFunLike.congr_fun (congrArg Module.FiniteFreePresentation.Hom.linearMap hv)
        (Finsupp.single j₀ 1)
    change v.linearMap ((0 : (Fin Z.rank →₀ R) →ₗ[R] (Fin P'.rank →₀ R)) (Finsupp.single j₀ 1)) =
      v.linearMap ((Finsupp.linearCombination R fun _ : Fin Z.rank ↦ u₀.linearMap x)
        (Finsupp.single j₀ 1)) at happ
    rw [LinearMap.zero_apply, map_zero, Finsupp.linearCombination_single, one_smul] at happ
    exact happ.symm
  obtain ⟨ρ, hρ⟩ := hretract W v
  rw [← hρ, LinearMap.comp_apply, hvx, map_zero]

end Module.FiniteFreePresentation

end FilteredStabilization

/-! ### 4. The Bass–Raynaud–Gruson projectivity criterion (Stacks Project Tag 059K) -/

section BassRaynaudGruson

universe u v

variable {R : Type u} [CommRing R]

/-- Iterated composition of sequential `R`-linear maps `f n : L n →ₗ[R] L (n + 1)` for `n ≤ m`. -/
private noncomputable def seqTransition {L : ℕ → Type u}
    [∀ n, AddCommGroup (L n)] [∀ n, Module R (L n)]
    (f : ∀ n, L n →ₗ[R] L (n + 1)) : ∀ (n m : ℕ), n ≤ m → L n →ₗ[R] L m :=
  fun n m h ↦ match m with
    | 0 => (Nat.eq_zero_of_le_zero h) ▸ LinearMap.id
    | k + 1 =>
      if heq : n = k + 1 then heq ▸ LinearMap.id
      else (f k).comp (seqTransition f n k (Nat.le_of_lt_succ (lt_of_le_of_ne h heq)))

private lemma seqTransition_self {L : ℕ → Type u}
    [∀ n, AddCommGroup (L n)] [∀ n, Module R (L n)]
    (f : ∀ n, L n →ₗ[R] L (n + 1)) (n : ℕ) :
    seqTransition f n n le_rfl = LinearMap.id := by
  cases n with | zero => rfl | succ _ => simp [seqTransition]

private lemma seqTransition_succ {L : ℕ → Type u}
    [∀ n, AddCommGroup (L n)] [∀ n, Module R (L n)]
    (f : ∀ n, L n →ₗ[R] L (n + 1)) {n m : ℕ} (h : n ≤ m) :
    seqTransition f n (m + 1) (h.trans m.le_succ) = (f m).comp (seqTransition f n m h) := by
  have hne : n ≠ m + 1 := by omega
  simp [seqTransition, hne]

private lemma seqTransition_comp {L : ℕ → Type u}
    [∀ n, AddCommGroup (L n)] [∀ n, Module R (L n)]
    (f : ∀ n, L n →ₗ[R] L (n + 1)) {n m k : ℕ} (h₁ : n ≤ m) (h₂ : m ≤ k) :
    (seqTransition f m k h₂).comp (seqTransition f n m h₁) =
      seqTransition f n k (h₁.trans h₂) := by
  induction k with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero h₂
    obtain rfl := Nat.eq_zero_of_le_zero h₁
    simp [seqTransition_self]
  | succ k ih =>
    rcases eq_or_lt_of_le h₂ with rfl | hlt
    · simp [seqTransition_self]
    · have hmk : m ≤ k := Nat.le_of_lt_succ hlt
      rw [seqTransition_succ f hmk, seqTransition_succ f (h₁.trans hmk),
        LinearMap.comp_assoc, ih hmk]

private theorem instDirectedSystemSeqTransition {L : ℕ → Type u}
    [∀ n, AddCommGroup (L n)] [∀ n, Module R (L n)]
    (f : ∀ n, L n →ₗ[R] L (n + 1)) :
    DirectedSystem L (seqTransition f · · ·) where
  map_self n x := by rw [seqTransition_self]; rfl
  map_map n m k h₁ h₂ x := by rw [← LinearMap.comp_apply, seqTransition_comp]

private lemma seqTransition_cocone_comp {L : ℕ → Type u}
    [∀ n, AddCommGroup (L n)] [∀ n, Module R (L n)]
    {M : Type*} [AddCommGroup M] [Module R M]
    (f : ∀ n, L n →ₗ[R] L (n + 1)) (h : ∀ n, L n →ₗ[R] M)
    (hstep : ∀ n, (h (n + 1)).comp (f n) = h n) {n m : ℕ} (hnm : n ≤ m) :
    (h m).comp (seqTransition f n m hnm) = h n := by
  induction m with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hnm
    simp [seqTransition_self]
  | succ m ih =>
    rcases eq_or_lt_of_le hnm with rfl | hlt
    · simp [seqTransition_self]
    · have hle : n ≤ m := Nat.le_of_lt_succ hlt
      rw [seqTransition_succ f hle, ← LinearMap.comp_assoc, hstep m, ih hle]

/-- Telescope splitting for a sequential colimit of finite free modules `Fin (r k) →₀ R` enjoying
one-step kernel annihilation and two-step retraction. -/
private theorem projective_of_seq_fin_finsupp_two_step_retract
    {M : Type v} [AddCommGroup M] [Module R M]
    (r : ℕ → ℕ) (f : ∀ k : ℕ, (Fin (r k) →₀ R) →ₗ[R] (Fin (r (k + 1)) →₀ R))
    (hM : ∀ k : ℕ, (Fin (r k) →₀ R) →ₗ[R] M)
    (hf_comm : ∀ k, (hM (k + 1)).comp (f k) = hM k)
    (hsurj : ∀ x : M, ∃ k y, hM k y = x)
    (hker : ∀ k y, hM k y = 0 → f k y = 0)
    (h2step : ∀ k : ℕ, ∃ ρ : (Fin (r (k + 2)) →₀ R) →ₗ[R] (Fin (r (k + 1)) →₀ R),
      ρ.comp ((f (k + 1)).comp (f k)) = f k) :
    Module.Projective R M := by
  classical
  let L (k : ℕ) : Type u := Fin (r k) →₀ R
  let F : Type u := (Σ k : ℕ, Fin (r k)) →₀ R
  let ι (k : ℕ) : L k →ₗ[R] F :=
    Finsupp.lmapDomain R R fun i : Fin (r k) ↦ (⟨k, i⟩ : Σ m : ℕ, Fin (r m))
  let ψ : F →ₗ[R] M := Finsupp.linearCombination R fun p ↦ hM p.1 (Finsupp.single p.2 1)
  let δ : F →ₗ[R] F := Finsupp.linearCombination R fun p ↦
    (ι p.1 - (ι (p.1 + 1)).comp (f p.1)) (Finsupp.single p.2 1)
  have hψ_ι (k : ℕ) : ψ.comp (ι k) = hM k := by
    apply Finsupp.lhom_ext'; intro i; apply LinearMap.ext_ring
    rw [LinearMap.comp_apply, Finsupp.lsingle_apply]
    change ψ (Finsupp.lmapDomain R R (fun j ↦ (⟨k, j⟩ : Σ m, Fin (r m))) (Finsupp.single i 1)) = _
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    dsimp only [ψ]; rw [Finsupp.linearCombination_single, one_smul]; rfl
  have hδ_ι (k : ℕ) : δ.comp (ι k) = ι k - (ι (k + 1)).comp (f k) := by
    apply Finsupp.lhom_ext'; intro i; apply LinearMap.ext_ring
    rw [LinearMap.comp_apply, Finsupp.lsingle_apply]
    change δ (Finsupp.lmapDomain R R (fun j ↦ (⟨k, j⟩ : Σ m, Fin (r m))) (Finsupp.single i 1)) = _
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    dsimp only [δ]; rw [Finsupp.linearCombination_single, one_smul]; simp
  have hψ_δ : ψ.comp δ = 0 := by
    apply Finsupp.lhom_ext'; rintro ⟨k, i⟩; apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, δ, Finsupp.linearCombination_single,
      one_smul, LinearMap.sub_apply, map_sub, LinearMap.zero_apply]
    rw [show ψ (ι k (Finsupp.single i 1)) = hM k (Finsupp.single i 1) from
        LinearMap.congr_fun (hψ_ι k) (Finsupp.single i 1),
      show ψ (ι (k + 1) (f k (Finsupp.single i 1))) = hM (k + 1) (f k (Finsupp.single i 1)) from
        LinearMap.congr_fun (hψ_ι (k + 1)) (f k (Finsupp.single i 1)),
      ← LinearMap.comp_apply, hf_comm k, sub_self]
  let t (k : ℕ) (φ : L (k + 1) →ₗ[R] F) : L k →ₗ[R] F := φ.comp (f k)
  let B (k : ℕ) : Set (L k →ₗ[R] F) := Set.range (t k)
  have ht_surj : ∀ (k : ℕ) (b : L k →ₗ[R] F), b ∈ B k → ∃ b' ∈ B (k + 1), t k b' = b := by
    rintro k _ ⟨φ, rfl⟩
    obtain ⟨ρ, hρ⟩ := h2step k
    exact ⟨t (k + 1) (φ.comp ρ), ⟨φ.comp ρ, rfl⟩, by
      change ((φ.comp ρ).comp (f (k + 1))).comp (f k) = φ.comp (f k)
      rw [LinearMap.comp_assoc, LinearMap.comp_assoc, hρ]⟩
  let zRec (n : ℕ) : ∀ m : ℕ, { b : L m →ₗ[R] F // n ≤ m → b ∈ B m } :=
    Nat.rec
      (if hn0 : n = 0 then ⟨t 0 (ι 1), fun _ ↦ ⟨ι 1, rfl⟩⟩
       else ⟨0, fun h ↦ absurd (Nat.eq_zero_of_le_zero h) hn0⟩)
      fun m prev ↦
        if heq : n = m + 1 then ⟨t (m + 1) (ι (m + 2)), fun _ ↦ ⟨ι (m + 2), rfl⟩⟩
        else if hnm : n ≤ m then
          ⟨(ht_surj m prev.val (prev.property hnm)).choose,
            fun _ ↦ (ht_surj m prev.val (prev.property hnm)).choose_spec.1⟩
        else ⟨0, fun h ↦ absurd (Nat.le_of_lt_succ (lt_of_le_of_ne h heq)) hnm⟩
  let z (n m : ℕ) : L m →ₗ[R] F := (zRec n m).val
  have hz_diag (m : ℕ) : z m m = t m (ι (m + 1)) := by
    cases m <;> (dsimp only [z, zRec]; simp)
  have hz_step (n m : ℕ) (hnm : n ≤ m) : t m (z n (m + 1)) = z n m := by
    dsimp only [z, zRec]
    have hne : n ≠ m + 1 := by omega
    simp only [hne, hnm, ↓reduceDIte]
    exact (ht_surj m (zRec n m).val ((zRec n m).property hnm)).choose_spec.2
  let u (m : ℕ) : L m →ₗ[R] F := -ι m + ∑ n ∈ Finset.range m, z n m
  have hu_eq (m : ℕ) : t m (u (m + 1)) - u m = ι m := by
    have ht_add : t m (u (m + 1)) =
        -t m (ι (m + 1)) + ∑ n ∈ Finset.range (m + 1), t m (z n (m + 1)) :=
      LinearMap.ext fun x ↦ by simp [t, u, LinearMap.coe_sum, Finset.sum_apply]
    rw [ht_add, Finset.sum_range_succ, hz_step m m le_rfl, hz_diag m,
      Finset.sum_congr rfl fun n hn ↦ hz_step n m (Nat.le_of_lt (Finset.mem_range.mp hn))]
    dsimp only [u]
    abel
  let s (m : ℕ) : L m →ₗ[R] F := ι m + δ.comp (u m)
  have hs_comm (m : ℕ) : (s (m + 1)).comp (f m) = s m := by
    have htu : t m (u (m + 1)) = u m + ι m := LinearMap.ext fun x ↦
      eq_add_of_sub_eq' (LinearMap.congr_fun (hu_eq m) x)
    calc
      (s (m + 1)).comp (f m) = (ι (m + 1)).comp (f m) + δ.comp (t m (u (m + 1))) :=
        LinearMap.ext fun x ↦ by simp [s, t]
      _ = (ι (m + 1)).comp (f m) + δ.comp (u m) + (ι m - (ι (m + 1)).comp (f m)) := by
        rw [htu, LinearMap.comp_add, hδ_ι m, add_assoc]
      _ = ι m + δ.comp (u m) := by abel
  have hψ_s (m : ℕ) : ψ.comp (s m) = hM m := by
    rw [show s m = ι m + δ.comp (u m) from rfl, LinearMap.comp_add, hψ_ι m,
      ← LinearMap.comp_assoc, hψ_δ, LinearMap.zero_comp, add_zero]
  have _ : DirectedSystem L (seqTransition f · · ·) := instDirectedSystemSeqTransition f
  let liftM : Module.DirectLimit L (seqTransition f) →ₗ[R] M :=
    Module.DirectLimit.lift R ℕ L (seqTransition f) hM fun i j hij x ↦ by
      rw [← LinearMap.comp_apply, seqTransition_cocone_comp f hM hf_comm hij]
  have hbij : Function.Bijective liftM := by
    refine ⟨?_, fun x ↦ ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro w hw
      obtain ⟨k, y, rfl⟩ := Module.DirectLimit.exists_of w
      have hf0 : f k y = 0 := hker k y (by simpa [liftM] using hw)
      rw [← Module.DirectLimit.of_f (hij := k.le_succ)]
      have hstep : seqTransition f k (k + 1) k.le_succ y = 0 := by
        rw [seqTransition_succ f le_rfl, seqTransition_self]
        simpa using hf0
      rw [hstep, map_zero]
    · obtain ⟨k, y, rfl⟩ := hsurj x
      exact ⟨Module.DirectLimit.of R ℕ L (seqTransition f) k y, by simp [liftM]⟩
  let eM : Module.DirectLimit L (seqTransition f) ≃ₗ[R] M := LinearEquiv.ofBijective liftM hbij
  let sLim : Module.DirectLimit L (seqTransition f) →ₗ[R] F :=
    Module.DirectLimit.lift R ℕ L (seqTransition f) s fun i j hij x ↦ by
      rw [← LinearMap.comp_apply, seqTransition_cocone_comp f s hs_comm hij]
  have _ : Module.Projective R F := inferInstance
  refine Module.Projective.of_split (sLim.comp eM.symm.toLinearMap) ψ (LinearMap.ext fun x ↦ ?_)
  obtain ⟨w, rfl⟩ := eM.surjective x
  obtain ⟨k, y, rfl⟩ := Module.DirectLimit.exists_of w
  change ψ (sLim (eM.symm (eM (Module.DirectLimit.of R ℕ L (seqTransition f) k y)))) =
    eM (Module.DirectLimit.of R ℕ L (seqTransition f) k y)
  rw [eM.symm_apply_apply]
  dsimp only [sLim, eM, liftM]
  rw [LinearEquiv.ofBijective_apply, Module.DirectLimit.lift_of, Module.DirectLimit.lift_of]
  exact LinearMap.congr_fun (hψ_s k) y

namespace Module

open _root_.Module

/-- **Bass–Raynaud–Gruson Projectivity Criterion** (Stacks Project Tag 059K, sufficiency): over an
arbitrary commutative ring `R`, every countably generated flat Mittag–Leffler `R`-module `M` is
projective over `R`. -/
theorem projective_of_countable_span_of_flat_of_isMittagLeffler
    {M : Type v} [AddCommGroup M] [Module R M]
    [Module.Flat R M] [Module.IsMittagLeffler.{max u v, u} R M]
    (hcount : ∃ s : Set M, s.Countable ∧ Submodule.span R s = ⊤) :
    Module.Projective R M := by
  classical
  obtain ⟨s, hs_count, hs_span⟩ := hcount
  obtain ⟨gen, hgen⟩ : ∃ gen : ℕ → M, s ⊆ Set.range gen := by
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ ↦ 0, Set.empty_subset _⟩
    · exact ⟨(hs_count.exists_eq_range hne).choose, (hs_count.exists_eq_range hne).choose_spec.le⟩
  have hspan_gen : Submodule.span R (Set.range gen) = ⊤ :=
    top_unique (hs_span ▸ Submodule.span_mono hgen)
  let adjoinPres (n : ℕ) (P : FiniteFreePresentation R M) : FiniteFreePresentation R M :=
    P.coprod (FiniteFreePresentation.single R (gen n))
  let nextData (n : ℕ) (P : FiniteFreePresentation R M) :=
    FiniteFreePresentation.exists_retract_of_isMittagLeffler (adjoinPres n P)
  let seqP : ℕ → FiniteFreePresentation R M :=
    Nat.rec (FiniteFreePresentation.zero R M 0) fun n P ↦ (nextData n P).choose
  let uStep (n : ℕ) : adjoinPres n (seqP n) ⟶ seqP (n + 1) :=
    (nextData n (seqP n)).choose_spec.choose
  have huStep_ret (n : ℕ) :
      ∀ (W : FiniteFreePresentation R M) (v : seqP (n + 1) ⟶ W),
        ∃ ρ : (Fin W.rank →₀ R) →ₗ[R] (Fin (seqP (n + 1)).rank →₀ R),
          ρ.comp (uStep n ≫ v).linearMap = (uStep n).linearMap :=
    (nextData n (seqP n)).choose_spec.choose_spec.1
  have huStep_ker (n : ℕ) :
      ∀ y : Fin (adjoinPres n (seqP n)).rank →₀ R,
        (adjoinPres n (seqP n)).hom y = 0 → (uStep n).linearMap y = 0 :=
    (nextData n (seqP n)).choose_spec.choose_spec.2
  let stepHom (n : ℕ) : seqP n ⟶ seqP (n + 1) :=
    ((seqP n).inl (FiniteFreePresentation.single R (gen n))) ≫ uStep n
  let f (n : ℕ) : (Fin (seqP n).rank →₀ R) →ₗ[R] (Fin (seqP (n + 1)).rank →₀ R) :=
    (stepHom n).linearMap
  let hM (n : ℕ) : (Fin (seqP n).rank →₀ R) →ₗ[R] M := (seqP n).hom
  have hf_comm (n : ℕ) : (hM (n + 1)).comp (f n) = hM n := (stepHom n).comm
  have hker (n : ℕ) (y : Fin (seqP n).rank →₀ R) (hy : hM n y = 0) : f n y = 0 := by
    change (uStep n).linearMap (((seqP n).inl _).linearMap y) = 0
    apply huStep_ker n
    rw [FiniteFreePresentation.hom_comp_linearMap_apply]
    exact hy
  have h2step (n : ℕ) :
      ∃ ρ : (Fin (seqP (n + 2)).rank →₀ R) →ₗ[R] (Fin (seqP (n + 1)).rank →₀ R),
        ρ.comp ((f (n + 1)).comp (f n)) = f n := by
    obtain ⟨ρ, hρ⟩ := huStep_ret n (seqP (n + 2)) (stepHom (n + 1))
    refine ⟨ρ, ?_⟩
    calc
      ρ.comp ((f (n + 1)).comp (f n))
          = (ρ.comp (uStep n ≫ stepHom (n + 1)).linearMap).comp
              ((seqP n).inl (FiniteFreePresentation.single R (gen n))).linearMap := by
            ext x
            rfl
      _ = (uStep n).linearMap.comp
            ((seqP n).inl (FiniteFreePresentation.single R (gen n))).linearMap := by
            rw [hρ]
      _ = f n := rfl
  have hsurj (x : M) : ∃ n y, hM n y = x := by
    refine Submodule.span_induction ?_ ⟨0, 0, map_zero _⟩ ?_
      (fun r _ _ ⟨n, y, hy⟩ ↦ ⟨n, r • y, by rw [map_smul, hy]⟩)
      (hspan_gen ▸ Submodule.mem_top : x ∈ Submodule.span R (Set.range gen))
    · rintro _ ⟨n, rfl⟩
      refine ⟨n + 1, (uStep n).linearMap
        (((seqP n).inr (FiniteFreePresentation.single R (gen n))).linearMap
          (FiniteFreePresentation.singleGen R (gen n))), ?_⟩
      dsimp only [hM]
      rw [FiniteFreePresentation.hom_comp_linearMap_apply,
        FiniteFreePresentation.hom_comp_linearMap_apply,
        FiniteFreePresentation.single_hom_singleGen]
    · rintro _ _ _ _ ⟨n₁, y₁, rfl⟩ ⟨n₂, y₂, rfl⟩
      refine ⟨max n₁ n₂,
        seqTransition f n₁ _ (le_max_left _ _) y₁ +
          seqTransition f n₂ _ (le_max_right _ _) y₂, ?_⟩
      rw [map_add, ← LinearMap.comp_apply, seqTransition_cocone_comp f hM hf_comm,
        ← LinearMap.comp_apply, seqTransition_cocone_comp f hM hf_comm]
  exact projective_of_seq_fin_finsupp_two_step_retract
    (fun n ↦ (seqP n).rank) f hM hf_comm hsurj hker h2step

/-- **Bass–Raynaud–Gruson Projectivity Criterion** (Stacks Project Tag 059K, equivalence): over an
arbitrary commutative ring `R`, a countably generated `R`-module `M` is projective over `R` if and
only if `M` is flat over `R` and Mittag–Leffler over `R`. -/
theorem projective_iff_flat_and_isMittagLeffler_of_countable_span
    {M : Type v} [AddCommGroup M] [Module R M]
    (hcount : ∃ s : Set M, s.Countable ∧ Submodule.span R s = ⊤) :
    Module.Projective R M ↔
      Module.Flat R M ∧ Module.IsMittagLeffler.{max u v, u} R M :=
  ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩,
    fun ⟨_, _⟩ ↦ projective_of_countable_span_of_flat_of_isMittagLeffler hcount⟩

/-- Every countable flat Mittag–Leffler `R`-module over a commutative ring `R` is projective over
`R`. -/
theorem projective_of_countable_of_flat_of_isMittagLeffler
    {M : Type v} [AddCommGroup M] [Module R M] [Countable M]
    [Module.Flat R M] [Module.IsMittagLeffler.{max u v, u} R M] :
    Module.Projective R M :=
  projective_of_countable_span_of_flat_of_isMittagLeffler
    ⟨Set.univ, Set.countable_univ, Submodule.span_univ⟩

end Module

end BassRaynaudGruson

/-! ### 5. Concrete separation witness: `ℚ` over `ℤ` -/

section RatWitness

/-- The rational numbers `ℚ` are not a projective `ℤ`-module. -/
theorem Rat.not_projective_int : ¬ Module.Projective ℤ ℚ := by
  intro hproj
  obtain ⟨s, hs⟩ := Module.projective_def.mp hproj
  have hs1_ne : s 1 ≠ 0 := fun h0 ↦ by
    have h10 : (1 : ℚ) = 0 := by simpa [h0] using (hs 1).symm
    exact one_ne_zero h10
  obtain ⟨q₀, hq₀⟩ := Finsupp.support_nonempty_iff.mpr hs1_ne
  have hc : s 1 q₀ ≠ 0 := Finsupp.mem_support_iff.mp hq₀
  let c : ℤ := s 1 q₀
  let m : ℤ := 2 * c
  have hm_rat : (m : ℚ) ≠ 0 := by
    exact_mod_cast mul_ne_zero (by decide : (2 : ℤ) ≠ 0) hc
  have h1_eq : m • ((m : ℚ)⁻¹) = (1 : ℚ) := by
    rw [zsmul_eq_mul, mul_inv_cancel₀ hm_rat]
  have hcoord : c = m * (s ((m : ℚ)⁻¹) q₀) := by
    calc
      c = s (m • ((m : ℚ)⁻¹)) q₀ := by rw [h1_eq]
      _ = m * (s ((m : ℚ)⁻¹) q₀) := by rw [map_zsmul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have h1_dvd : (1 : ℤ) = 2 * (s ((m : ℚ)⁻¹) q₀) := by
    apply mul_left_cancel₀ hc
    calc
      c * 1 = c := mul_one c
      _ = (2 * c) * (s ((m : ℚ)⁻¹) q₀) := hcoord
      _ = c * (2 * (s ((m : ℚ)⁻¹) q₀)) := by ring
  omega

private lemma countable_rat : Countable ℚ :=
  Function.Injective.countable (f := fun q : ℚ ↦ (q.num, q.den)) fun _ _ h ↦
    Rat.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2

/-- The rational numbers `ℚ` are not a Mittag–Leffler `ℤ`-module. -/
theorem Rat.not_isMittagLeffler_int : ¬ Module.IsMittagLeffler.{0, 0} ℤ ℚ := by
  intro hML
  have _ : Countable ℚ := countable_rat
  have _ : Module.Flat ℤ ℚ := Module.flat_int_rat
  exact Rat.not_projective_int Module.projective_of_countable_of_flat_of_isMittagLeffler

/-- Complete separation witness for the Bass–Raynaud–Gruson projectivity criterion over `ℤ`: `ℚ` is
countably generated and flat over `ℤ`, yet neither projective nor Mittag–Leffler over `ℤ`. -/
theorem Rat.countable_flat_not_projective_not_isMittagLeffler_int :
    (∃ s : Set ℚ, s.Countable ∧ Submodule.span ℤ s = ⊤) ∧
      Module.Flat ℤ ℚ ∧ ¬ Module.Projective ℤ ℚ ∧ ¬ Module.IsMittagLeffler.{0, 0} ℤ ℚ := by
  have _ : Countable ℚ := countable_rat
  exact ⟨⟨Set.univ, Set.countable_univ, Submodule.span_univ⟩,
    Module.flat_int_rat, Rat.not_projective_int, Rat.not_isMittagLeffler_int⟩

end RatWitness

end PaperLib

end
