/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.Topology.Algebra.Algebra.Equiv
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import TauCeti.FieldTheory.FunctionField.Place.Approximation
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Fundamental
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Tower
public import TauCeti.FieldTheory.FunctionField.Place.Map
public import TauCeti.NumberTheory.LocalField.Norm.Basic
public import TauCeti.RingTheory.NormTrace.BaseChange
public import TauCeti.RingTheory.NormTrace.Pi
public import TauCeti.Topology.Algebra.Algebra.Norm
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
public import TauCeti.Topology.Algebra.RestrictedProduct.ContinuousRng
public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldLocal
import TauCeti.Algebra.GroupWithZero.Range

/-!
# Semilocal Decomposition, Adele Extensions, and Galois Descent for Function Fields

This module establishes the foundational global-to-local infrastructure for extensions of
algebraic function fields over finite constant fields:

1. Canonical `F`-algebra structure `instAlgebraFieldCompletion` on `P.Completion`, weak
   approximation `ffWeakApprox_denseRange`, the semilocal isomorphism
   `ffSemilocalEquiv : P.Completion ⊗[F] L ≃ₐ[P.Completion] ∏_{Q ∣ P} Q.Completion`, local norm
   factorization `ffAlgebraMap_norm_eq_prod_norm`, and integrality of local norms.
2. Adele and idele extension maps (`ffAdeleExtension`, `ffIdeleExtension`), transport along field
   isomorphisms (`ffAdeleEquiv`, `ffIdeleEquiv`), Galois actions (`ffAdeleGaloisAction`,
   `ffIdeleGaloisAction`), and Galois descent (`mem_range_ffIdeleExtension_iff`).
-/

open Filter Module
open scoped BigOperators Pointwise RestrictedProduct TensorProduct ValuativeRel WithZero

namespace TauCeti.FunctionField

public section

/-! ### Semilocal decomposition and local norm factorization -/

section Semilocal

variable {k F L : Type*} [Field k] [Field F] [Algebra k F]

/-- Canonical `R`-algebra structure on the completion `P.Completion` for any subring/base `R`
acting on `F`, using `UniformSpace.Completion.algebra` so its scalar action agrees definitionally
with `UniformSpace.Completion.instSMul`. -/
@[instance_reducible]
noncomputable def completionBaseAlgebra (R : Type*) [CommSemiring R] [Algebra R F]
    (P : Place k F) : Algebra R P.Completion :=
  let _ : UniformContinuousConstSMul R (WithVal P.valuation) :=
    ⟨fun r ↦ uniformContinuous_of_continuousAt_zero
      (DistribSMul.toAddMonoidHom (WithVal P.valuation) r)
      ((continuous_const_mul (WithVal.toVal P.valuation (algebraMap R F r))).congr
        fun x ↦ (Algebra.smul_def r x).symm).continuousAt⟩
  UniformSpace.Completion.algebra (WithVal P.valuation) R

/-- Canonical `F`-algebra structure on the completion `P.Completion`, compatible with
`UniformSpace.Completion.instSMul`. -/
noncomputable instance instAlgebraFieldCompletion (P : Place k F) : Algebra F P.Completion :=
  completionBaseAlgebra F P

@[simp]
theorem algebraMap_fieldCompletion_eq (P : Place k F) :
    algebraMap F P.Completion = P.completionEmbedding.toRingHom := by
  ext x
  exact (P.completionEmbedding_apply x).symm

/-- A rank-one nontrivially normed field structure on `P.Completion` compatible with its
valuative uniform space. -/
@[instance_reducible]
private noncomputable def nontriviallyNormedFieldCompletion (P : Place k F) :
    NontriviallyNormedField P.Completion :=
  let _ : Nontrivial (Valued.v : Valuation P.Completion ℤᵐ⁰).valueGroup :=
    MonoidWithZeroHom.nontrivial_valueGroup_of_surjective _ (valuation_surjective_completion P)
  let _ : (Valued.v : Valuation P.Completion ℤᵐ⁰).IsRankOneDiscrete :=
    Valuation.IsRankOneDiscrete.mk' _
  let _ : (Valued.v : Valuation P.Completion ℤᵐ⁰).RankOne :=
    Valuation.IsRankOneDiscrete.rankOne _ (by norm_num : (1 : NNReal) < 2)
  Valued.toNontriviallyNormedField P.Completion ℤᵐ⁰

variable [Field L] [Algebra k L] [Algebra F L] [IsScalarTower k F L]

/-- Continuity of scalar multiplication `P.Completion → Q.Completion` for `Q ∣ P`. -/
theorem continuousSMul_completionExtension [Algebra.IsIntegral F L]
    (P : Place k F) (Q : Place k L) (hQ : Q.restrict k F = P) :
    let _ := P.completionExtensionAlgebra Q hQ
    ContinuousSMul P.Completion Q.Completion := by
  let _ := P.completionExtensionAlgebra Q hQ
  apply continuousSMul_of_algebraMap
  rw [P.algebraMap_completionExtensionAlgebra Q hQ]
  exact P.continuous_completionExtension Q hQ

/-- Continuity of the local field norm `Q.Completion → P.Completion` for `Q ∣ P`. -/
theorem continuous_norm_completionExtension [FiniteDimensional F L]
    (P : Place k F) (Q : Place k L) (hQ : Q.restrict k F = P) :
    let _ := P.completionExtensionAlgebra Q hQ
    Continuous (Algebra.norm P.Completion : Q.Completion → P.Completion) := by
  let _ := P.completionExtensionAlgebra Q hQ
  let _ : NontriviallyNormedField P.Completion := nontriviallyNormedFieldCompletion P
  have _ : ContinuousSMul P.Completion Q.Completion := continuousSMul_completionExtension P Q hQ
  have _ : FiniteDimensional P.Completion Q.Completion := P.finiteDimensional_completion Q hQ
  exact TauCeti.continuous_algebraNorm_of_finiteDimensional P.Completion Q.Completion

/-- Continuity of `completionDecompositionHom` and its identification with `completionCongr`. -/
theorem completionCongr_eq_completionDecompositionHom [FiniteDimensional F L]
    (P : Place k F) (Q : Place k L) (hQ : Q.restrict k F = P)
    (g : Q.integers.decompositionSubgroup F)
    (hg : ∀ x : L, Q.valuation ((g : L ≃ₐ[F] L).restrictScalars k x) = Q.valuation x)
    (x : Q.Completion) :
    let _ := P.completionExtensionAlgebra Q hQ
    Place.completionCongr Q Q ((g : L ≃ₐ[F] L).restrictScalars k) hg x =
      completionDecompositionHom P Q hQ g x := by
  let _ := P.completionExtensionAlgebra Q hQ
  let _ : NontriviallyNormedField P.Completion := nontriviallyNormedFieldCompletion P
  have _ : ContinuousSMul P.Completion Q.Completion := continuousSMul_completionExtension P Q hQ
  have _ : FiniteDimensional P.Completion Q.Completion := P.finiteDimensional_completion Q hQ
  have hcont : Continuous (completionDecompositionHom P Q hQ g) :=
    (completionDecompositionHom P Q hQ g).toLinearMap.continuous_of_finiteDimensional
  have heq : (completionDecompositionHom P Q hQ g : Q.Completion →+* Q.Completion) =
      (Place.completionCongr Q Q ((g : L ≃ₐ[F] L).restrictScalars k) hg).toRingHom :=
    Place.eq_completionCongr_of_continuous hg hcont fun y ↦
      completionDecompositionHom_completionEmbedding P Q hQ g y
  exact (RingHom.congr_fun heq x).symm

/-- Scalar tower `F → P.Completion → Q.Completion` for `Q ∣ P`. -/
theorem isScalarTower_field_completionExtension [Algebra.IsIntegral F L]
    (P : Place k F) (Q : Place k L) (hQ : Q.restrict k F = P) :
    let _ := P.completionExtensionAlgebra Q hQ
    let _ := completionBaseAlgebra F Q
    IsScalarTower F P.Completion Q.Completion := by
  let _ := P.completionExtensionAlgebra Q hQ
  let _ := completionBaseAlgebra F Q
  refine IsScalarTower.of_algebraMap_eq (R := F) (S := P.Completion) (A := Q.Completion) fun x ↦ ?_
  have h1 : algebraMap F Q.Completion x = Q.completionEmbedding (algebraMap F L x) :=
    (Q.completionEmbedding_apply (algebraMap F L x)).symm
  rw [h1, algebraMap_fieldCompletion_eq, P.algebraMap_completionExtensionAlgebra Q hQ]
  exact (P.completionExtension_completionEmbedding Q hQ x).symm

/-- Weak approximation above `P`: the diagonal image of `L` is dense in the product of completions
at places `Q` of `L` lying over `P`. -/
theorem ffWeakApprox_denseRange [FiniteDimensional F L] (P : Place k F) :
    DenseRange fun (x : L) (Q : {Q : Place k L // Q.restrict k F = P}) ↦
      Q.val.completionEmbedding x := by
  classical
  let _ : Fintype {Q : Place k L // Q.restrict k F = P} := Fintype.ofFinite _
  rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
  intro y
  rw [mem_closure_iff_nhds]
  intro U hU
  rw [nhds_pi, Filter.mem_pi'] at hU
  rcases hU with ⟨I, t, ht, htU⟩
  have hbasis : ∀ Q : {Q : Place k L // Q.restrict k F = P},
      ∃ b : ℤ, ∀ z : Q.val.Completion,
        z - y Q ∈ Q.val.completionPlace.filtration b → z ∈ t Q := by
    intro Q
    obtain ⟨γ, hγ⟩ := Valued.mem_nhds.mp (ht Q)
    obtain ⟨n, hn⟩ := WithZero.exists_exp_neg_natCast_lt
      (MonoidWithZeroHom.ValueGroup₀.embedding_unit_ne_zero γ)
    refine ⟨n, fun z hz ↦ hγ ?_⟩
    rw [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding]
    have hval := Q.val.completionPlace.mem_filtration_iff.mp hz
    rw [Place.completionPlace_valuation] at hval
    exact hval.trans_lt hn
  choose b hb using hbasis
  have happrox : ∀ Q : {Q : Place k L // Q.restrict k F = P},
      ∃ f : L, y Q - Q.val.completionEmbedding f ∈ Q.val.completionPlace.filtration (b Q) :=
    fun Q ↦ Q.val.exists_sub_completionEmbedding_mem_filtration (y Q) (b Q)
  choose f hf using happrox
  obtain ⟨g, hg⟩ := Place.exists_forall_ord_sub_eq
    (P := fun Q : {Q : Place k L // Q.restrict k F = P} ↦ Q.val)
    Subtype.val_injective f b
  refine ⟨fun Q ↦ Q.val.completionEmbedding g, htU ?_, ⟨g, rfl⟩⟩
  intro Q _
  refine hb Q _ ?_
  have h1 : Q.val.completionEmbedding g - Q.val.completionEmbedding (f Q) ∈
      Q.val.completionPlace.filtration (b Q) := by
    rw [← map_sub, Place.completionEmbedding_mem_filtration_iff]
    by_cases hgf : g - f Q = 0
    · rw [hgf]
      exact (Q.val.filtration (b Q)).zero_mem
    · exact (Q.val.mem_filtration_iff_le_ord hgf).mpr (le_of_eq (hg Q).symm)
  have h2 : Q.val.completionEmbedding (f Q) - y Q ∈ Q.val.completionPlace.filtration (b Q) := by
    simpa [neg_sub] using (Q.val.completionPlace.filtration (b Q)).neg_mem (hf Q)
  have hsum := (Q.val.completionPlace.filtration (b Q)).add_mem h1 h2
  simpa [sub_add_sub_cancel] using hsum

/-- The semilocal `P.Completion`-algebra map `P.Completion ⊗[F] L → ∏_{Q ∣ P} Q.Completion`. -/
noncomputable def ffSemilocalHom [Algebra.IsIntegral F L] (P : Place k F) :
    let _ : ∀ Q : {Q : Place k L // Q.restrict k F = P}, Algebra P.Completion Q.val.Completion :=
      fun Q ↦ P.completionExtensionAlgebra Q.val Q.property
    P.Completion ⊗[F] L →ₐ[P.Completion]
      ((Q : {Q : Place k L // Q.restrict k F = P}) → Q.val.Completion) := by
  let _ : ∀ Q : {Q : Place k L // Q.restrict k F = P}, Algebra P.Completion Q.val.Completion :=
    fun Q ↦ P.completionExtensionAlgebra Q.val Q.property
  let _ : ∀ Q : {Q : Place k L // Q.restrict k F = P}, Algebra F Q.val.Completion :=
    fun Q ↦ completionBaseAlgebra F Q.val
  have _ : ∀ Q : {Q : Place k L // Q.restrict k F = P},
      IsScalarTower F P.Completion Q.val.Completion :=
    fun Q ↦ isScalarTower_field_completionExtension P Q.val Q.property
  have _ : IsScalarTower F P.Completion
      ((Q : {Q : Place k L // Q.restrict k F = P}) → Q.val.Completion) :=
    IsScalarTower.of_algebraMap_eq (R := F) (S := P.Completion)
      (A := (Q : {Q : Place k L // Q.restrict k F = P}) → Q.val.Completion) fun x ↦
      funext fun Q ↦ IsScalarTower.algebraMap_apply F P.Completion Q.val.Completion x
  exact Algebra.TensorProduct.lift (Algebra.ofId _ _)
    (AlgHom.pi fun Q ↦
      { toRingHom := Q.val.completionEmbedding.toRingHom
        commutes' := fun x ↦ Q.val.completionEmbedding_apply (algebraMap F L x) })
    fun _ _ ↦ .all _ _

@[simp]
theorem ffSemilocalHom_tmul [Algebra.IsIntegral F L] (P : Place k F)
    (a : P.Completion) (x : L) (Q : {Q : Place k L // Q.restrict k F = P}) :
    let _ : ∀ Q' : {Q' : Place k L // Q'.restrict k F =
        P}, Algebra P.Completion Q'.val.Completion :=
      fun Q' ↦ P.completionExtensionAlgebra Q'.val Q'.property
    ffSemilocalHom P (a ⊗ₜ[F] x) Q =
      P.completionExtension Q.val Q.property a * Q.val.completionEmbedding x := by
  let _ : ∀ Q' : {Q' : Place k L // Q'.restrict k F = P}, Algebra P.Completion Q'.val.Completion :=
    fun Q' ↦ P.completionExtensionAlgebra Q'.val Q'.property
  simp [ffSemilocalHom, P.algebraMap_completionExtensionAlgebra Q.val Q.property]

/-- The local degrees above `P` sum to `[L : F]` for any finite extension of function fields. -/
theorem sum_finrank_completion_eq_finrank [FiniteDimensional F L] (hF : IsFunctionField k F)
    (P : Place k F) :
    let _ : Fintype {Q : Place k L // Q.restrict k F = P} := Fintype.ofFinite _
    ∑ Q : {Q : Place k L // Q.restrict k F = P},
      (let _ := P.completionExtensionAlgebra Q.val Q.property
       Module.finrank P.Completion Q.val.Completion) = Module.finrank F L := by
  classical
  let _ : Fintype {Q : Place k L // Q.restrict k F = P} := Fintype.ofFinite _
  let hfin := Place.finite_setOf_restrict_eq (k' := k) (F' := L) k F P
  have hsum := Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isFunctionField
    (k' := k) (F' := L) k F hF P (s := hfin.toFinset) fun Q ↦ hfin.mem_toFinset
  rw [← hsum]
  let e : {Q : Place k L // Q.restrict k F = P} ≃ hfin.toFinset :=
    Equiv.subtypeEquivRight fun Q ↦ hfin.mem_toFinset.symm
  let g : Place k L → ℕ := fun Q ↦ Place.ramificationIdx F Q * Place.relativeDegree k F Q
  refine (Fintype.sum_equiv e _ (fun Q ↦ g Q.val) fun Q ↦ ?_).trans
    (Finset.sum_coe_sort hfin.toFinset g)
  exact P.finrank_completion Q.val Q.property

/-- The semilocal map is surjective: its image is a finite-dimensional (hence closed)
`P.Completion`-subspace containing the dense diagonal image of `L`. -/
theorem ffSemilocalHom_surjective [FiniteDimensional F L] (P : Place k F) :
    let _ : ∀ Q : {Q : Place k L // Q.restrict k F = P}, Algebra P.Completion Q.val.Completion :=
      fun Q ↦ P.completionExtensionAlgebra Q.val Q.property
    Function.Surjective (ffSemilocalHom (L := L) P) := by
  let _ : ∀ Q : {Q : Place k L // Q.restrict k F = P}, Algebra P.Completion Q.val.Completion :=
    fun Q ↦ P.completionExtensionAlgebra Q.val Q.property
  dsimp only
  let _ : NontriviallyNormedField P.Completion := nontriviallyNormedFieldCompletion P
  have _ : ∀ Q : {Q : Place k L // Q.restrict k F = P},
      ContinuousSMul P.Completion Q.val.Completion :=
    fun Q ↦ continuousSMul_completionExtension P Q.val Q.property
  let s := LinearMap.range (ffSemilocalHom (L := L) P).toLinearMap
  have hs : Set.range (fun (x : L) (Q : {Q : Place k L // Q.restrict k F = P}) ↦
      Q.val.completionEmbedding x) ⊆ (s : Set _) := by
    rintro _ ⟨x, rfl⟩
    refine ⟨1 ⊗ₜ[F] x, funext fun Q ↦ ?_⟩
    simp [ffSemilocalHom_tmul]
  intro y
  exact s.isClosed_of_finiteDimensional.closure_subset_iff.mpr hs
    (ffWeakApprox_denseRange P y)

/-- The semilocal map is injective by comparison of `P.Completion`-dimensions. -/
theorem ffSemilocalHom_injective [FiniteDimensional F L] (hF : IsFunctionField k F)
    (P : Place k F) :
    let _ : ∀ Q : {Q : Place k L // Q.restrict k F = P}, Algebra P.Completion Q.val.Completion :=
      fun Q ↦ P.completionExtensionAlgebra Q.val Q.property
    Function.Injective (ffSemilocalHom (L := L) P) := by
  let _ : Fintype {Q : Place k L // Q.restrict k F = P} := Fintype.ofFinite _
  let _ : ∀ Q : {Q : Place k L // Q.restrict k F = P}, Algebra P.Completion Q.val.Completion :=
    fun Q ↦ P.completionExtensionAlgebra Q.val Q.property
  have _ : ∀ Q : {Q : Place k L // Q.restrict k F = P},
      FiniteDimensional P.Completion Q.val.Completion :=
    fun Q ↦ P.finiteDimensional_completion Q.val Q.property
  have hdim : Module.finrank P.Completion (P.Completion ⊗[F] L) =
      Module.finrank P.Completion
        ((Q : {Q : Place k L // Q.restrict k F = P}) → Q.val.Completion) := by
    rw [Module.finrank_pi_fintype, Module.finrank_baseChange,
      sum_finrank_completion_eq_finrank hF P]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f := (ffSemilocalHom (L := L) P).toLinearMap)).mpr (ffSemilocalHom_surjective P)

/-- **The semilocal decomposition** `P.Completion ⊗[F] L ≃ₐ[P.Completion] ∏_{Q ∣ P} Q.Completion`
for any finite extension of function fields. -/
noncomputable def ffSemilocalEquiv [FiniteDimensional F L] (hF : IsFunctionField k F)
    (P : Place k F) :
    let _ : ∀ Q : {Q : Place k L // Q.restrict k F = P}, Algebra P.Completion Q.val.Completion :=
      fun Q ↦ P.completionExtensionAlgebra Q.val Q.property
    P.Completion ⊗[F] L ≃ₐ[P.Completion]
      ((Q : {Q : Place k L // Q.restrict k F = P}) → Q.val.Completion) := by
  let _ : ∀ Q : {Q : Place k L // Q.restrict k F = P}, Algebra P.Completion Q.val.Completion :=
    fun Q ↦ P.completionExtensionAlgebra Q.val Q.property
  exact AlgEquiv.ofBijective (ffSemilocalHom (L := L) P)
    (show Function.Bijective (ffSemilocalHom (L := L) P) from
      ⟨ffSemilocalHom_injective hF P, ffSemilocalHom_surjective P⟩)

@[simp]
theorem ffSemilocalEquiv_tmul [FiniteDimensional F L] (hF : IsFunctionField k F)
    (P : Place k F) (a : P.Completion) (x : L)
    (Q : {Q : Place k L // Q.restrict k F = P}) :
    let _ : ∀ Q' : {Q' : Place k L // Q'.restrict k F =
        P}, Algebra P.Completion Q'.val.Completion :=
      fun Q' ↦ P.completionExtensionAlgebra Q'.val Q'.property
    ffSemilocalEquiv (L := L) hF P (a ⊗ₜ[F] x) Q =
      P.completionExtension Q.val Q.property a * Q.val.completionEmbedding x := by
  let _ : ∀ Q' : {Q' : Place k L // Q'.restrict k F = P}, Algebra P.Completion Q'.val.Completion :=
    fun Q' ↦ P.completionExtensionAlgebra Q'.val Q'.property
  rw [ffSemilocalEquiv, AlgEquiv.ofBijective_apply]
  exact ffSemilocalHom_tmul P a x Q

@[simp]
theorem ffSemilocalEquiv_symm_completionEmbedding [FiniteDimensional F L]
    (hF : IsFunctionField k F) (P : Place k F) (x : L) :
    let _ : ∀ Q' : {Q' : Place k L // Q'.restrict k F =
        P}, Algebra P.Completion Q'.val.Completion :=
      fun Q' ↦ P.completionExtensionAlgebra Q'.val Q'.property
    (ffSemilocalEquiv (L := L) hF P).symm (fun Q ↦ Q.val.completionEmbedding x) = 1 ⊗ₜ[F] x := by
  let _ : ∀ Q' : {Q' : Place k L // Q'.restrict k F = P}, Algebra P.Completion Q'.val.Completion :=
    fun Q' ↦ P.completionExtensionAlgebra Q'.val Q'.property
  apply (ffSemilocalEquiv (L := L) hF P).symm_apply_eq.mpr
  funext Q
  rw [ffSemilocalEquiv_tmul, map_one, one_mul]

/-- The norm of a function-field element factors as the product of its local norms at all places
lying over `P`. -/
theorem ffAlgebraMap_norm_eq_prod_norm [FiniteDimensional F L] (hF : IsFunctionField k F)
    (P : Place k F) (x : L) :
    let _ : Fintype {Q : Place k L // Q.restrict k F = P} := Fintype.ofFinite _
    P.completionEmbedding (Algebra.norm F x) =
      ∏ Q : {Q : Place k L // Q.restrict k F = P},
        (let _ := P.completionExtensionAlgebra Q.val Q.property
         Algebra.norm P.Completion (Q.val.completionEmbedding x)) := by
  let _ : Fintype {Q : Place k L // Q.restrict k F = P} := Fintype.ofFinite _
  let _ : ∀ Q : {Q : Place k L // Q.restrict k F = P}, Algebra P.Completion Q.val.Completion :=
    fun Q ↦ P.completionExtensionAlgebra Q.val Q.property
  have _ : ∀ Q : {Q : Place k L // Q.restrict k F = P},
      FiniteDimensional P.Completion Q.val.Completion :=
    fun Q ↦ P.finiteDimensional_completion Q.val Q.property
  calc P.completionEmbedding (Algebra.norm F x)
      = Algebra.norm P.Completion ((1 : P.Completion) ⊗ₜ[F] x) := by
        rw [Algebra.norm_baseChange_tmul (A := P.Completion) (B := L) x,
          algebraMap_fieldCompletion_eq]
        rfl
    _ = Algebra.norm P.Completion (ffSemilocalEquiv (L := L) hF P ((1 : P.Completion) ⊗ₜ[F] x)) :=
        (Algebra.norm_eq_of_algEquiv (ffSemilocalEquiv (L := L) hF P) _).symm
    _ = ∏ Q : {Q : Place k L // Q.restrict k F = P},
          Algebra.norm P.Completion
            (ffSemilocalEquiv (L := L) hF P ((1 : P.Completion) ⊗ₜ[F] x) Q) :=
        Algebra.norm_pi _
    _ = ∏ Q : {Q : Place k L // Q.restrict k F = P},
          Algebra.norm P.Completion (Q.val.completionEmbedding x) := by
        refine Finset.prod_congr rfl fun Q _ ↦ ?_
        rw [ffSemilocalEquiv_tmul, map_one, one_mul]

/-- The local norm carries the completed valuation ring of `Q` into that of `P`. -/
theorem ffNorm_mem_completionIntegers [Finite k] [FiniteDimensional F L]
    (hF : IsFunctionField k F) (P : Place k F) (Q : Place k L) (hQ : Q.restrict k F = P)
    {y : Q.Completion} (hy : y ∈ Q.completionPlace.integers) :
    let _ := P.completionExtensionAlgebra Q hQ
    Algebra.norm P.Completion y ∈ P.completionPlace.integers := by
  let _ := P.completionExtensionAlgebra Q hQ
  have _ : IsNonarchimedeanLocalField P.Completion := isNonarchimedeanLocalField_completion hF P
  have _ : IsNonarchimedeanLocalField Q.Completion :=
    isNonarchimedeanLocalField_completion (hF.finite_extension (E := L)) Q
  have _ : ValuativeExtension P.Completion Q.Completion := completionValuativeExtension P Q hQ
  have hy' : y ∈ 𝒪[Q.Completion] := by
    rw [integer_eq_completionIntegers Q]
    exact (ValuationSubring.mem_toSubring _ _).mpr hy
  have hnorm : Algebra.norm P.Completion y ∈ 𝒪[P.Completion] := TauCeti.norm_mem_integer hy'
  rw [integer_eq_completionIntegers P] at hnorm
  exact (ValuationSubring.mem_toSubring _ _).mp hnorm

end Semilocal

/-! ### Dependent transport helpers -/

private theorem completionExtension_congr_left {k F L : Type*} [Field k] [Field F] [Field L]
    [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L] [Algebra.IsIntegral F L]
    {P₁ P₂ : Place k F} (hP : P₁ = P₂) (Q : Place k L)
    (h₁ : Q.restrict k F = P₁) (h₂ : Q.restrict k F = P₂)
    (f : ∀ P : Place k F, P.Completion) :
    P₁.completionExtension Q h₁ (f P₁) = P₂.completionExtension Q h₂ (f P₂) := by
  subst hP
  rfl

private theorem completionCongr_congr_left {k E E' : Type*} [Field k] [Field E] [Field E']
    [Algebra k E] [Algebra k E'] {P₁ P₂ : Place k E} (hP : P₁ = P₂) (Q : Place k E')
    (e : E ≃ₐ[k] E') (h₁ : ∀ x, Q.valuation (e x) = P₁.valuation x)
    (h₂ : ∀ x, Q.valuation (e x) = P₂.valuation x)
    (f : ∀ P : Place k E, P.Completion) :
    Place.completionCongr P₁ Q e h₁ (f P₁) = Place.completionCongr P₂ Q e h₂ (f P₂) := by
  subst hP
  rfl

/-- Transport of `IsFunctionField k E` along a `k`-algebra isomorphism `E ≃ₐ[k] E'`. -/
theorem isFunctionField_of_algEquiv {k E E' : Type*} [Field k] [Field E] [Field E']
    [Algebra k E] [Algebra k E'] (hE : IsFunctionField k E) (e : E ≃ₐ[k] E') :
    IsFunctionField k E' := by
  let _ : Algebra E E' := e.toAlgHom.toRingHom.toAlgebra
  have _ : IsScalarTower k E E' := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap k E' c = e (algebraMap k E c)
    exact (e.commutes c).symm
  have _ : FiniteDimensional E E' :=
    Module.Finite.equiv (LinearEquiv.ofBijective (Algebra.linearMap E E') e.bijective)
  exact hE.finite_extension (E := E')

/-! ### Adele/idele extension, transport along isomorphisms, Galois action, and descent -/

section ExtensionAndAction

variable (k F L : Type*) [Field k] [Field F] [Field L] [Algebra k F] [Algebra k L]
  [Algebra F L] [IsScalarTower k F L]

/-- Extension of function-field adeles `𝔸_F →+* 𝔸_L` along a finite extension `L / F`. -/
noncomputable def ffAdeleExtension [FiniteDimensional F L] :
    FunctionFieldAdeleRing k F →+* FunctionFieldAdeleRing k L where
  toFun a := ⟨fun Q ↦ (Q.restrict k F).completionExtension Q rfl (a (Q.restrict k F)), by
    rw [Filter.eventually_cofinite]
    have hS : {P : Place k F | a P ∉ P.completionPlace.integers}.Finite :=
      Filter.eventually_cofinite.mp a.property
    refine (hS.biUnion fun P _ ↦ Place.finite_setOf_restrict_eq (k' := k) (F' := L) k F P).subset
      fun Q hQ ↦ ?_
    rw [Set.mem_iUnion₂]
    refine ⟨Q.restrict k F, ?_, rfl⟩
    intro hmem
    exact hQ (Place.completionExtension_mem_integers _ Q rfl hmem)⟩
  map_one' := Subtype.ext <| funext fun Q ↦ map_one _
  map_mul' a b := Subtype.ext <| funext fun Q ↦ map_mul _ _ _
  map_zero' := Subtype.ext <| funext fun Q ↦ map_zero _
  map_add' a b := Subtype.ext <| funext fun Q ↦ map_add _ _ _

variable {k F L} in
@[simp]
theorem ffAdeleExtension_apply [FiniteDimensional F L] (a : FunctionFieldAdeleRing k F)
    (Q : Place k L) :
    ffAdeleExtension k F L a Q =
      (Q.restrict k F).completionExtension Q rfl (a (Q.restrict k F)) := by
  rfl

@[simp]
theorem ffAdeleExtension_self :
    ffAdeleExtension k F F = RingHom.id (FunctionFieldAdeleRing k F) := by
  ext a P
  simp only [ffAdeleExtension_apply, RingHom.id_apply]
  rw [completionExtension_congr_left P.restrict_self P rfl P.restrict_self a,
    P.completionExtension_self, RingHom.id_apply]

@[simp]
theorem ffAdeleExtension_comp [FiniteDimensional F L] (M : Type*) [Field M] [Algebra k M]
    [Algebra F M] [Algebra L M] [IsScalarTower k F M] [IsScalarTower k L M]
    [IsScalarTower F L M] [FiniteDimensional L M] :
    let _ : FiniteDimensional F M := Module.Finite.trans L M
    (ffAdeleExtension k L M).comp (ffAdeleExtension k F L) = ffAdeleExtension k F M := by
  let _ : FiniteDimensional F M := Module.Finite.trans L M
  ext a R
  simp only [RingHom.comp_apply, ffAdeleExtension_apply]
  have hcomp := Place.completionExtension_comp (k := k) (k' := k) (k'' := k)
    (F := F) (F' := L) (F'' := M)
    ((R.restrict k L).restrict k F) (R.restrict k L) rfl R rfl
  have h1 := RingHom.congr_fun hcomp (a ((R.restrict k L).restrict k F))
  rw [RingHom.comp_apply] at h1
  refine h1.trans ?_
  exact completionExtension_congr_left (R.restrict_restrict (k₁ := k) (F₁ := L)) R
    (R.restrict_restrict (k₁ := k) (F₁ := L)).symm rfl a

@[simp]
theorem ffAdeleExtension_functionFieldAdeleRingHom [FiniteDimensional F L]
    (hF : IsFunctionField k F) (x : F) :
    ffAdeleExtension k F L (functionFieldAdeleRingHom hF x) =
      functionFieldAdeleRingHom (hF.finite_extension (E := L)) (algebraMap F L x) := by
  ext Q
  simp only [ffAdeleExtension_apply, functionFieldAdeleRingHom_apply]
  exact (Q.restrict k F).completionExtension_completionEmbedding Q rfl x

@[continuity, fun_prop]
theorem continuous_ffAdeleExtension [FiniteDimensional F L] :
    Continuous (ffAdeleExtension k F L) := by
  refine RestrictedProduct.continuous_dom.mpr fun S hS ↦ ?_
  let T : Set (Place k L) := {Q | Q.restrict k F ∈ S}
  have hT : Filter.cofinite ≤ Filter.principal T := by
    rw [Filter.le_principal_iff, Filter.mem_cofinite] at hS ⊢
    refine (hS.biUnion fun P _ ↦ Place.finite_setOf_restrict_eq (k' := k) (F' := L) k F P).subset
      fun Q hQ ↦ ?_
    rw [Set.mem_iUnion₂]
    exact ⟨Q.restrict k F, hQ, rfl⟩
  refine (TauCeti.continuous_restrictedProduct_iff_of_forall_mem hT ?_).mpr ?_
  · intro x Q hQ
    exact Place.completionExtension_mem_integers _ Q rfl
      (Filter.eventually_principal.mp x.property (Q.restrict k F) hQ)
  · refine continuous_pi fun Q ↦ ?_
    exact ((Q.restrict k F).continuous_completionExtension Q rfl).comp
      (RestrictedProduct.continuous_eval (Q.restrict k F))

theorem ffAdeleExtension_injective [FiniteDimensional F L] (hF : IsFunctionField k F) :
    Function.Injective (ffAdeleExtension k F L) := by
  intro a b hab
  ext P
  obtain ⟨Q, hQ⟩ := Place.restrict_surjective_of_finiteDimensional (k' := k)
    hF (hF.finite_extension (E := L)) P
  have hQ' : Q.restrict k F = P := hQ
  have h := congrArg (fun x : FunctionFieldAdeleRing k L ↦ x Q) hab
  simp only [ffAdeleExtension_apply] at h
  have hinj := ((Q.restrict k F).completionExtension Q rfl).injective h
  rwa [hQ'] at hinj

/-- Continuous extension homomorphism of function-field idele groups `𝕀_F →ₜ* 𝕀_L`. -/
noncomputable def ffIdeleExtension [FiniteDimensional F L] :
    FunctionFieldIdeleGroup k F →ₜ* FunctionFieldIdeleGroup k L where
  toMonoidHom := Units.map (ffAdeleExtension k F L).toMonoidHom
  continuous_toFun := (continuous_ffAdeleExtension k F L).units_map _

variable {k F L} in
@[simp]
theorem coe_ffIdeleExtension [FiniteDimensional F L] (x : FunctionFieldIdeleGroup k F) :
    (ffIdeleExtension k F L x : FunctionFieldAdeleRing k L) = ffAdeleExtension k F L x := by
  rfl

@[simp]
theorem ffIdeleExtension_self :
    ffIdeleExtension k F F = ContinuousMonoidHom.id (FunctionFieldIdeleGroup k F) := by
  refine ContinuousMonoidHom.ext fun x ↦ Units.ext ?_
  exact congrFun (congrArg DFunLike.coe (ffAdeleExtension_self k F))
    (x : FunctionFieldAdeleRing k F)

@[simp]
theorem ffIdeleExtension_comp [FiniteDimensional F L] (M : Type*) [Field M] [Algebra k M]
    [Algebra F M] [Algebra L M] [IsScalarTower k F M] [IsScalarTower k L M]
    [IsScalarTower F L M] [FiniteDimensional L M] :
    let _ : FiniteDimensional F M := Module.Finite.trans L M
    (ffIdeleExtension k L M).comp (ffIdeleExtension k F L) = ffIdeleExtension k F M := by
  let _ : FiniteDimensional F M := Module.Finite.trans L M
  refine ContinuousMonoidHom.ext fun x ↦ Units.ext ?_
  exact congrFun (congrArg DFunLike.coe (ffAdeleExtension_comp k F L M))
    (x : FunctionFieldAdeleRing k F)

@[simp]
theorem ffIdeleExtension_principal [FiniteDimensional F L] (hF : IsFunctionField k F) (x : Fˣ) :
    ffIdeleExtension k F L (functionFieldPrincipalIdeleHom hF x) =
      functionFieldPrincipalIdeleHom (hF.finite_extension (E := L))
        (Units.map (algebraMap F L : F →* L) x) := by
  apply Units.ext
  exact ffAdeleExtension_functionFieldAdeleRingHom k F L hF x

theorem ffIdeleExtension_injective [FiniteDimensional F L] (hF : IsFunctionField k F) :
    Function.Injective (ffIdeleExtension k F L) := fun _ _ h ↦
  Units.ext (ffAdeleExtension_injective k F L hF (congrArg Units.val h))

section AdeleEquiv

variable {E E' E'' : Type*} [Field E] [Field E'] [Field E'']
  [Algebra k E] [Algebra k E'] [Algebra k E'']

/-- Coordinatewise ring homomorphism of function-field adeles induced by `e : E ≃ₐ[k] E'`. -/
noncomputable def ffAdeleEquivHom (e : E ≃ₐ[k] E') :
    FunctionFieldAdeleRing k E →+* FunctionFieldAdeleRing k E' where
  toFun a :=
    ⟨fun Q ↦ Place.completionCongr (Q.map e.symm) Q e (fun x ↦ by simp) (a (Q.map e.symm)), by
      rw [Filter.eventually_cofinite]
      have hS : {P : Place k E | a P ∉ P.completionPlace.integers}.Finite :=
        Filter.eventually_cofinite.mp a.property
      refine (hS.image (Place.map e)).subset fun Q hQ ↦ ?_
      refine ⟨Q.map e.symm, ?_, Place.map_map_symm e Q⟩
      intro hmem
      exact hQ ((Place.completionCongr_mem_integers_iff (P := Q.map e.symm) (Q := Q)
        (σ := e) (fun x ↦ by simp)).mpr hmem)⟩
  map_one' := Subtype.ext <| funext fun _ ↦ map_one _
  map_mul' _ _ := Subtype.ext <| funext fun _ ↦ map_mul _ _ _
  map_zero' := Subtype.ext <| funext fun _ ↦ map_zero _
  map_add' _ _ := Subtype.ext <| funext fun _ ↦ map_add _ _ _

/-- Ring isomorphism of function-field adeles induced by a `k`-algebra isomorphism `E ≃ₐ[k] E'`. -/
noncomputable def ffAdeleEquiv (e : E ≃ₐ[k] E') :
    FunctionFieldAdeleRing k E ≃+* FunctionFieldAdeleRing k E' where
  toFun := ffAdeleEquivHom k e
  invFun := ffAdeleEquivHom k e.symm
  left_inv a := by
    ext P
    change Place.completionCongr (P.map e) P e.symm (fun x ↦ by simp)
        (Place.completionCongr ((P.map e).map e.symm) (P.map e) e (fun x ↦ by simp)
          (a ((P.map e).map e.symm))) = a P
    rw [completionCongr_congr_left (Place.map_symm_map e P) (P.map e) e
      (fun x ↦ by simp) (fun x ↦ by simp) a]
    rw [← AlgEquiv.trans_apply, Place.completionCongr_trans]
    have hrefl : Place.completionCongr P P (e.trans e.symm) (fun x ↦ by simp) = AlgEquiv.refl := by
      have h1 : e.trans e.symm = AlgEquiv.refl := AlgEquiv.self_trans_symm e
      have h2 := Place.completionCongr_refl (k := k) (F := E) P
      convert h2 using 2
    rw [hrefl]
    rfl
  right_inv a := by
    ext Q
    change Place.completionCongr (Q.map e.symm) Q e (fun x ↦ by simp)
        (Place.completionCongr ((Q.map e.symm).map e) (Q.map e.symm) e.symm (fun x ↦ by simp)
          (a ((Q.map e.symm).map e))) = a Q
    rw [completionCongr_congr_left (Place.map_map_symm e Q) (Q.map e.symm) e.symm
      (fun x ↦ by simp) (fun x ↦ by simp) a]
    rw [← AlgEquiv.trans_apply, Place.completionCongr_trans]
    have hrefl : Place.completionCongr Q Q (e.symm.trans e) (fun x ↦ by simp) = AlgEquiv.refl := by
      have h1 : e.symm.trans e = AlgEquiv.refl := AlgEquiv.symm_trans_self e
      have h2 := Place.completionCongr_refl (k := k) (F := E') Q
      convert h2 using 2
    rw [hrefl]
    rfl
  map_mul' := (ffAdeleEquivHom k e).map_mul
  map_add' := (ffAdeleEquivHom k e).map_add

variable {k} in
@[simp]
theorem ffAdeleEquiv_apply (e : E ≃ₐ[k] E') (a : FunctionFieldAdeleRing k E) (Q : Place k E') :
    ffAdeleEquiv k e a Q =
      Place.completionCongr (Q.map e.symm) Q e (fun x ↦ by simp) (a (Q.map e.symm)) := by
  rfl

theorem ffAdeleEquiv_refl :
    ffAdeleEquiv k (AlgEquiv.refl : E ≃ₐ[k] E) = RingEquiv.refl _ := by
  ext a P
  simp only [ffAdeleEquiv_apply, RingEquiv.refl_apply]
  have heq : P.map (AlgEquiv.refl : E ≃ₐ[k] E).symm = P := Place.map_refl P
  rw [completionCongr_congr_left heq P AlgEquiv.refl
    (fun x ↦ by simp) (fun _ ↦ by simp) a, Place.completionCongr_refl]
  rfl

theorem ffAdeleEquiv_trans (e₁ : E ≃ₐ[k] E') (e₂ : E' ≃ₐ[k] E'') :
    (ffAdeleEquiv k e₁).trans (ffAdeleEquiv k e₂) = ffAdeleEquiv k (e₁.trans e₂) := by
  ext a R
  simp only [RingEquiv.trans_apply, ffAdeleEquiv_apply]
  rw [← AlgEquiv.trans_apply, Place.completionCongr_trans]
  exact completionCongr_congr_left (Place.map_map e₂.symm R e₁.symm) R (e₁.trans e₂)
    (fun x ↦ by simp) (fun x ↦ by simp) a

theorem ffAdeleEquiv_symm (e : E ≃ₐ[k] E') :
    (ffAdeleEquiv k e).symm = ffAdeleEquiv k e.symm := by
  ext a P
  rfl

@[simp]
theorem ffAdeleEquiv_functionFieldAdeleRingHom (hE : IsFunctionField k E) (e : E ≃ₐ[k] E')
    (x : E) :
    let hE' : IsFunctionField k E' := isFunctionField_of_algEquiv hE e
    ffAdeleEquiv k e (functionFieldAdeleRingHom hE x) =
      functionFieldAdeleRingHom hE' (e x) := by
  ext Q
  simp only [ffAdeleEquiv_apply, functionFieldAdeleRingHom_apply,
    Place.completionCongr_completionEmbedding]

@[continuity, fun_prop]
theorem continuous_ffAdeleEquiv (e : E ≃ₐ[k] E') : Continuous (ffAdeleEquiv k e) := by
  refine RestrictedProduct.continuous_dom.mpr fun S hS ↦ ?_
  let T : Set (Place k E') := {Q | Q.map e.symm ∈ S}
  have hT : Filter.cofinite ≤ Filter.principal T := by
    rw [Filter.le_principal_iff, Filter.mem_cofinite] at hS ⊢
    refine (hS.image (Place.map e)).subset fun Q hQ ↦ ?_
    exact ⟨Q.map e.symm, hQ, Place.map_map_symm e Q⟩
  refine (TauCeti.continuous_restrictedProduct_iff_of_forall_mem hT ?_).mpr ?_
  · intro x Q hQ
    exact (Place.completionCongr_mem_integers_iff (P := Q.map e.symm) (Q := Q)
      (σ := e) (fun x ↦ by simp)).mpr (Filter.eventually_principal.mp x.property (Q.map e.symm) hQ)
  · refine continuous_pi fun Q ↦ ?_
    exact (Place.continuous_completionCongr (P := Q.map e.symm) (Q := Q)
      (σ := e) (fun x ↦ by simp)).comp (RestrictedProduct.continuous_eval (Q.map e.symm))

/-- Continuous isomorphism of function-field idele groups induced by `e : E ≃ₐ[k] E'`. -/
noncomputable def ffIdeleEquiv (e : E ≃ₐ[k] E') :
    FunctionFieldIdeleGroup k E ≃* FunctionFieldIdeleGroup k E' :=
  Units.mapEquiv (ffAdeleEquiv k e).toMulEquiv

variable {k} in
@[simp]
theorem coe_ffIdeleEquiv (e : E ≃ₐ[k] E') (x : FunctionFieldIdeleGroup k E) :
    (ffIdeleEquiv k e x : FunctionFieldAdeleRing k E') = ffAdeleEquiv k e x := by
  rfl

@[continuity, fun_prop]
theorem continuous_ffIdeleEquiv (e : E ≃ₐ[k] E') : Continuous (ffIdeleEquiv k e) :=
  (continuous_ffAdeleEquiv k e).units_map _

/-- Transport of adeles commutes with `ffAdeleExtension` for an `F`-isomorphism `E ≃ₐ[F] E'`. -/
theorem ffAdeleEquiv_ffAdeleExtension [Algebra F E] [Algebra F E'] [IsScalarTower k F E]
    [IsScalarTower k F E'] [FiniteDimensional F E] [FiniteDimensional F E']
    (e : E ≃ₐ[F] E') (a : FunctionFieldAdeleRing k F) :
    ffAdeleEquiv k (e.restrictScalars k) (ffAdeleExtension k F E a) =
      ffAdeleExtension k F E' a := by
  ext Q
  simp only [ffAdeleEquiv_apply, ffAdeleExtension_apply]
  have hres : (Q.map (e.restrictScalars k).symm).restrict k F = Q.restrict k F :=
    Place.restrict_map_restrictScalars Q e.symm
  have hval : ∀ x : E, Q.valuation ((e.restrictScalars k) x) =
      (Q.map (e.restrictScalars k).symm).valuation x := fun x ↦ by simp
  have hcomp : ((Place.completionCongr (Q.map (e.restrictScalars k).symm) Q
      (e.restrictScalars k) hval).toRingHom).comp
      ((Q.restrict k F).completionExtension (Q.map (e.restrictScalars k).symm) hres) =
      (Q.restrict k F).completionExtension Q rfl := by
    refine (Q.restrict k F).eq_completionExtension_of_continuous Q rfl
      ((Place.continuous_completionCongr hval).comp
        ((Q.restrict k F).continuous_completionExtension _ hres))
      fun x ↦ ?_
    rw [RingHom.comp_apply, (Q.restrict k F).completionExtension_completionEmbedding]
    exact (Place.completionCongr_completionEmbedding hval (algebraMap F E x)).trans
      (congrArg Q.completionEmbedding (e.commutes x))
  rw [completionExtension_congr_left hres (Q.map (e.restrictScalars k).symm) rfl hres a]
  exact RingHom.congr_fun hcomp (a (Q.restrict k F))

end AdeleEquiv

/-- The Galois action of `L ≃ₐ[F] L` on the adele ring `FunctionFieldAdeleRing k L`. -/
noncomputable def ffAdeleGaloisAction :
    (L ≃ₐ[F] L) →* (FunctionFieldAdeleRing k L ≃+* FunctionFieldAdeleRing k L) where
  toFun σ := ffAdeleEquiv k (σ.restrictScalars k)
  map_one' := by
    have h : (1 : L ≃ₐ[F] L).restrictScalars k = AlgEquiv.refl := AlgEquiv.ext fun _ ↦ rfl
    rw [h]
    exact ffAdeleEquiv_refl k
  map_mul' σ τ := by
    have h : (σ * τ).restrictScalars k = (τ.restrictScalars k).trans (σ.restrictScalars k) :=
      AlgEquiv.ext fun _ ↦ rfl
    rw [h, ← ffAdeleEquiv_trans]
    rfl

/-- The Galois action of `L ≃ₐ[F] L` on the idele group `FunctionFieldIdeleGroup k L`. -/
noncomputable def ffIdeleGaloisAction :
    (L ≃ₐ[F] L) →* MulAut (FunctionFieldIdeleGroup k L) where
  toFun σ := ffIdeleEquiv k (σ.restrictScalars k)
  map_one' := MulEquiv.ext fun x ↦ Units.ext <|
    congrArg (fun f : FunctionFieldAdeleRing k L ≃+* FunctionFieldAdeleRing k L ↦ f x.val)
      (ffAdeleGaloisAction k F L).map_one
  map_mul' σ τ := MulEquiv.ext fun x ↦ Units.ext <|
    congrArg (fun f : FunctionFieldAdeleRing k L ≃+* FunctionFieldAdeleRing k L ↦ f x.val)
      ((ffAdeleGaloisAction k F L).map_mul σ τ)

variable {k F L} in
theorem ffAdeleGaloisAction_apply (σ : L ≃ₐ[F] L) (a : FunctionFieldAdeleRing k L) :
    ffAdeleGaloisAction k F L σ a = ffAdeleEquiv k (σ.restrictScalars k) a := by
  rfl

variable {k F L} in
theorem ffIdeleGaloisAction_apply (σ : L ≃ₐ[F] L) (x : FunctionFieldIdeleGroup k L) :
    ffIdeleGaloisAction k F L σ x = ffIdeleEquiv k (σ.restrictScalars k) x := by
  rfl

variable {k F L} in
@[simp]
theorem coe_ffIdeleGaloisAction (σ : L ≃ₐ[F] L) (x : FunctionFieldIdeleGroup k L) :
    (ffIdeleGaloisAction k F L σ x : FunctionFieldAdeleRing k L) =
      ffAdeleGaloisAction k F L σ x := by
  rfl

variable {k F L} in
@[simp]
theorem ffIdeleGaloisAction_ffIdeleExtension [FiniteDimensional F L] (σ : L ≃ₐ[F] L)
    (a : FunctionFieldIdeleGroup k F) :
    ffIdeleGaloisAction k F L σ (ffIdeleExtension k F L a) = ffIdeleExtension k F L a :=
  Units.ext (ffAdeleEquiv_ffAdeleExtension k F σ a)

variable {k F L} in
@[simp]
theorem ffIdeleGaloisAction_principal (hL : IsFunctionField k L) (σ : L ≃ₐ[F] L) (x : Lˣ) :
    ffIdeleGaloisAction k F L σ (functionFieldPrincipalIdeleHom hL x) =
      functionFieldPrincipalIdeleHom hL (Units.map (σ : L →* L) x) :=
  Units.ext (ffAdeleEquiv_functionFieldAdeleRingHom k hL (σ.restrictScalars k) x)

/-- **Galois descent for function-field ideles**: for a finite Galois extension `L / F`, an idele
of `L` is extended from `F` iff it is invariant under `Gal(L / F)`. -/
theorem mem_range_ffIdeleExtension_iff [FiniteDimensional F L] [IsGalois F L]
    (hF : IsFunctionField k F) (a : FunctionFieldIdeleGroup k L) :
    a ∈ (ffIdeleExtension k F L).toMonoidHom.range ↔
      ∀ σ : L ≃ₐ[F] L, ffIdeleGaloisAction k F L σ a = a := by
  constructor
  · rintro ⟨b, rfl⟩ σ
    exact ffIdeleGaloisAction_ffIdeleExtension σ b
  · intro hinv
    have hL : IsFunctionField k L := hF.finite_extension (E := L)
    choose Q hQ using Place.restrict_surjective_of_finiteDimensional (k' := k) hF hL
    have hex_coord : ∀ (x : FunctionFieldAdeleRing k L),
        (∀ σ : L ≃ₐ[F] L, ffAdeleGaloisAction k F L σ x = x) →
        ∀ P : Place k F, ∃ y : P.Completion,
          P.completionExtension (Q P) (hQ P) y = x (Q P) := by
      intro x hx P
      let _ := P.completionExtensionAlgebra (Q P) (hQ P)
      have _ : FiniteDimensional P.Completion (Q P).Completion :=
        P.finiteDimensional_completion (Q P) (hQ P)
      have _ : IsGalois P.Completion (Q P).Completion := isGalois_completion P (Q P) (hQ P)
      have hfix : ∀ τ : (Q P).Completion ≃ₐ[P.Completion] (Q P).Completion,
          τ (x (Q P)) = x (Q P) := by
        intro τ
        obtain ⟨g, rfl⟩ := completionDecompositionHom_surjective P (Q P) (hQ P) τ
        have hstab : (g : L ≃ₐ[F] L) • Q P = Q P := by
          rw [← MulAction.mem_stabilizer_iff, Place.stabilizer_eq_decompositionSubgroup]
          exact g.property
        have hsymm : (Q P).map ((g : L ≃ₐ[F] L).restrictScalars k).symm = Q P := by
          have h1 : ((g : L ≃ₐ[F] L) • Q P).map ((g : L ≃ₐ[F] L).restrictScalars k).symm = Q P :=
            Place.map_symm_map ((g : L ≃ₐ[F] L).restrictScalars k) (Q P)
          rwa [hstab] at h1
        have heval := congrArg (fun z : FunctionFieldAdeleRing k L ↦ z (Q P)) (hx (g : L ≃ₐ[F] L))
        simp only [ffAdeleGaloisAction, MonoidHom.coe_mk, OneHom.coe_mk,
          ffAdeleEquiv_apply] at heval
        have hval_g : ∀ z : L,
            (Q P).valuation (((g : L ≃ₐ[F] L).restrictScalars k) z) = (Q P).valuation z := by
          intro z
          have hval := Place.valuation_smul_apply (g : L ≃ₐ[F] L) (Q P) z
          rwa [hstab] at hval
        have htr :
            Place.completionCongr ((Q P).map ((g : L ≃ₐ[F] L).restrictScalars k).symm) (Q P)
            ((g : L ≃ₐ[F] L).restrictScalars k) (fun z ↦ by simp)
            (x ((Q P).map ((g : L ≃ₐ[F] L).restrictScalars k).symm)) =
            completionDecompositionHom P (Q P) (hQ P) g (x (Q P)) :=
          (completionCongr_congr_left hsymm (Q P) ((g : L ≃ₐ[F] L).restrictScalars k)
            (fun z ↦ by simp) hval_g x).trans
            (completionCongr_eq_completionDecompositionHom P (Q P) (hQ P) g hval_g (x (Q P)))
        rwa [htr] at heval
      have hmem : x (Q P) ∈ IntermediateField.fixedField
          (⊤ : Subgroup ((Q P).Completion ≃ₐ[P.Completion] (Q P).Completion)) :=
        fun ⟨τ, _⟩ ↦ hfix τ
      rw [IsGalois.fixedField_top, IntermediateField.mem_bot] at hmem
      rcases hmem with ⟨y, hy⟩
      exact ⟨y, by rwa [P.algebraMap_completionExtensionAlgebra (Q P) (hQ P)] at hy⟩
    have hinv_a : ∀ σ : L ≃ₐ[F] L, ffAdeleGaloisAction k F L σ a.val = a.val :=
      fun σ ↦ congrArg Units.val (hinv σ)
    have hinv_ainv : ∀ σ : L ≃ₐ[F] L, ffAdeleGaloisAction k F L σ (a⁻¹).val = (a⁻¹).val := by
      intro σ
      have h1 : ffIdeleGaloisAction k F L σ a⁻¹ = a⁻¹ := by
        rw [map_inv, hinv σ]
      exact congrArg Units.val h1
    choose b hb using hex_coord a.val hinv_a
    choose c hc using hex_coord (a⁻¹).val hinv_ainv
    have hQ_inj : Function.Injective Q := fun P₁ P₂ h ↦ by rw [← hQ P₁, h, hQ P₂]
    have hb_mem : ∀ᶠ P in Filter.cofinite, b P ∈ P.completionPlace.integers := by
      rw [Filter.eventually_cofinite]
      have hfin : {R : Place k L | a.val R ∉ R.completionPlace.integers}.Finite :=
        Filter.eventually_cofinite.mp a.val.property
      refine (hfin.preimage hQ_inj.injOn).subset fun P hP ↦ ?_
      intro hmem
      apply hP
      rw [Place.mem_integers_iff, Place.completionPlace_valuation]
      have hv : Valued.v (a.val (Q P)) ≤ 1 := by
        simpa [Place.mem_integers_iff, Place.completionPlace_valuation] using hmem
      rw [← hb P, Place.valuation_completionExtension] at hv
      exact (pow_le_one_iff (Place.ramificationIdx_pos F (Q P)).ne').mp hv
    have hc_mem : ∀ᶠ P in Filter.cofinite, c P ∈ P.completionPlace.integers := by
      rw [Filter.eventually_cofinite]
      have hfin : {R : Place k L | (a⁻¹).val R ∉ R.completionPlace.integers}.Finite :=
        Filter.eventually_cofinite.mp (a⁻¹).val.property
      refine (hfin.preimage hQ_inj.injOn).subset fun P hP ↦ ?_
      intro hmem
      apply hP
      rw [Place.mem_integers_iff, Place.completionPlace_valuation]
      have hv : Valued.v ((a⁻¹).val (Q P)) ≤ 1 := by
        simpa [Place.mem_integers_iff, Place.completionPlace_valuation] using hmem
      rw [← hc P, Place.valuation_completionExtension] at hv
      exact (pow_le_one_iff (Place.ramificationIdx_pos F (Q P)).ne').mp hv
    let bAd : FunctionFieldAdeleRing k F := ⟨b, hb_mem⟩
    let cAd : FunctionFieldAdeleRing k F := ⟨c, hc_mem⟩
    have hbc : bAd * cAd = 1 := by
      ext P
      apply (P.completionExtension (Q P) (hQ P)).injective
      rw [RestrictedProduct.mul_apply, RestrictedProduct.one_apply, map_mul, map_one]
      change P.completionExtension (Q P) (hQ P) (b P) *
          P.completionExtension (Q P) (hQ P) (c P) = 1
      rw [hb P, hc P]
      exact congrArg (fun z : FunctionFieldAdeleRing k L ↦ z (Q P)) a.val_inv
    let u : FunctionFieldIdeleGroup k F := ⟨bAd, cAd, hbc, mul_comm bAd cAd ▸ hbc⟩
    refine ⟨u, Units.ext ?_⟩
    ext R
    change (ffAdeleExtension k F L bAd) R = a.val R
    rw [ffAdeleExtension_apply]
    set P := R.restrict k F
    obtain ⟨σ, hσ⟩ := Place.exists_smul_eq_of_restrict_eq (F := F) (P := Q P) (Q := R) (hQ P)
    have hRmap : R.map (σ.restrictScalars k).symm = Q P := by
      rw [← hσ, Place.smul_eq_map, Place.map_symm_map]
    have hvalR : ∀ x : L, R.valuation ((σ.restrictScalars k) x) = (Q P).valuation x := fun x ↦ by
      rw [← hσ]
      exact Place.valuation_smul_apply σ (Q P) x
    have hcomp : ((Place.completionCongr (Q P) R (σ.restrictScalars k) hvalR).toRingHom).comp
        (P.completionExtension (Q P) (hQ P)) = P.completionExtension R rfl := by
      refine P.eq_completionExtension_of_continuous R rfl
        ((Place.continuous_completionCongr hvalR).comp
          (P.continuous_completionExtension (Q P) (hQ P)))
        fun x ↦ ?_
      rw [RingHom.comp_apply, P.completionExtension_completionEmbedding]
      exact (Place.completionCongr_completionEmbedding hvalR (algebraMap F L x)).trans
        (congrArg R.completionEmbedding (σ.commutes x))
    have heval := congrArg (fun z : FunctionFieldAdeleRing k L ↦ z R) (hinv_a σ)
    simp only [ffAdeleGaloisAction, MonoidHom.coe_mk, OneHom.coe_mk, ffAdeleEquiv_apply] at heval
    have htr : Place.completionCongr (R.map (σ.restrictScalars k).symm) R (σ.restrictScalars k)
        (fun x ↦ by simp) (a.val (R.map (σ.restrictScalars k).symm)) =
        Place.completionCongr (Q P) R (σ.restrictScalars k) hvalR (a.val (Q P)) :=
      completionCongr_congr_left hRmap R (σ.restrictScalars k)
        (fun x ↦ by simp) hvalR a.val
    rw [htr, ← hb P] at heval
    exact (RingHom.congr_fun hcomp (b P)).symm.trans heval

end ExtensionAndAction

end

end TauCeti.FunctionField
