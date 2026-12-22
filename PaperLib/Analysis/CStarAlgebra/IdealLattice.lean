module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix
public import TauCeti.Analysis.CStarAlgebra.Quotient

import Mathlib.Analysis.CStarAlgebra.SpecialFunctions.PosPart

/-!
# Closed Two-Sided Ideal Lattice, Isomorphisms, Transitivity, and Lifting

This module establishes the algebraic, lattice, isomorphism, transitivity, and norm-preserving
quotient-lifting theory of closed two-sided ideals in possibly non-unital complex $C^*$-algebras:
product-span closure $I \cap J = \overline{\mathrm{span}}(I J)$, approximate-unit convergence, and
square-root factorization on $I \cap J$; automatic norm-closedness of $I + J$; the second and third
isometric $*$-isomorphism theorems; transitivity of closed two-sided ideals (`K.toAmbient`); and
norm-preserving self-adjoint and positive quotient lifting.

## Main declarations

- `TwoSidedIdeal.coe_inf_eq_closure_span_mul`,
  `TwoSidedIdeal.tendsto_approximateUnit_mul_of_mem_inf`,
  `TwoSidedIdeal.sqrt_mem_inf_and_mul_self`: product-span closure, approximate-unit convergence, and
  square-root factorization on $I \cap J$.
- `TwoSidedIdeal.coe_sup_eq`, `TwoSidedIdeal.quotComapEquivQuotSup`,
  `TwoSidedIdeal.isometry_quotComapEquivQuotSup`, `TwoSidedIdeal.coe_ker_factorStarAlgHom`,
  `TwoSidedIdeal.isClosed_ker_factorStarAlgHom`, `TwoSidedIdeal.quotQuotEquivQuot`,
  `TwoSidedIdeal.isometry_quotQuotEquivQuot`: algebraic sum characterization and the second and
  third isometric $*$-isomorphisms (using `TwoSidedIdeal.isClosed_sup` from `TauCeti`).
- `TwoSidedIdeal.IsClosedTwoSidedIdeal`, `TwoSidedIdeal.toAmbient`,
  `TwoSidedIdeal.isClosed_toAmbient`, `TwoSidedIdeal.toAmbient_eq_bot_iff`: transitivity of closed
  two-sided ideals $K \triangleleft I \triangleleft A$.
- `TwoSidedIdeal.Quotient.exists_isSelfAdjoint_lift_norm_eq`,
  `TwoSidedIdeal.Quotient.exists_nonneg_lift_norm_eq`: norm-preserving self-adjoint and positive
  quotient lifting.
-/

public section

open Filter Topology
open scoped CStarAlgebra ComplexOrder ComplexStarModule

namespace CStarAlgebra

/-- Diagonal $*$-subalgebra $\{M \in M_2(\mathbb{C}) : M_{0,1} = M_{1,0} = 0\}$ inside the
nontrivial $C^*$-algebra $M_2(\mathbb{C})$. -/
@[expose] def matrixDiagSubalgebra : NonUnitalStarSubalgebra ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ) where
  carrier := {M | M 0 1 = 0 ∧ M 1 0 = 0}
  mul_mem' {M N} hM hN := by
    change (M * N) 0 1 = 0 ∧ (M * N) 1 0 = 0
    have hmul (i j : Fin 2) : (M * N) i j = M i 0 * N 0 j + M i 1 * N 1 j := by
      change (CStarMatrix.ofMatrix.symm (M * N)) i j = _
      rw [CStarMatrix.ofMatrix_symm_mul, Matrix.mul_apply, Fin.sum_univ_two]; rfl
    rw [hmul 0 1, hmul 1 0, hM.1, hN.1, hM.2, hN.2]; simp
  add_mem' {_ _} hM hN := ⟨by simp [hM.1, hN.1], by simp [hM.2, hN.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' _ {_} hM := ⟨by simp [hM.1], by simp [hM.2]⟩
  star_mem' {M} hM := by
    change star (M 1 0) = 0 ∧ star (M 0 1) = 0
    rw [hM.2, hM.1, star_zero]; exact ⟨rfl, rfl⟩

/-- `matrixDiagSubalgebra` is norm-closed in $M_2(\mathbb{C})$. -/
theorem isClosed_matrixDiagSubalgebra :
    IsClosed (matrixDiagSubalgebra : Set (CStarMatrix (Fin 2) (Fin 2) ℂ)) :=
  (isClosed_eq ((continuous_apply 1).comp (continuous_apply 0)) continuous_const).inter
    (isClosed_eq ((continuous_apply 0).comp (continuous_apply 1)) continuous_const)

/-- Membership characterization of `CStarAlgebra.matrixDiagSubalgebra`: a $2 \times 2$ matrix
belongs to `matrixDiagSubalgebra` if and only if its off-diagonal entries vanish. -/
@[simp]
theorem mem_matrixDiagSubalgebra_iff {M : CStarMatrix (Fin 2) (Fin 2) ℂ} :
    M ∈ matrixDiagSubalgebra ↔ M 0 1 = 0 ∧ M 1 0 = 0 := Iff.rfl

/-- The identity matrix $1 \in M_2(\mathbb{C})$ belongs to `matrixDiagSubalgebra`. -/
theorem one_mem_matrixDiagSubalgebra :
    (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) ∈ matrixDiagSubalgebra := by
  refine ⟨?_, ?_⟩ <;> change (1 : Matrix (Fin 2) (Fin 2) ℂ) _ _ = 0 <;> simp

end CStarAlgebra

/-! ### Closed Two-Sided Ideal Lattice, Isomorphisms, Transitivity, and Lifting -/

namespace TwoSidedIdeal
section LatticeAndIsomorphisms

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- The supremum $I \sqcup J$ of two two-sided ideals has underlying set equal to the algebraic sum
$I + J = \{x + y : x \in I,\, y \in J\}$. -/
theorem coe_sup_eq (I J : TwoSidedIdeal A) :
    ((I ⊔ J : TwoSidedIdeal A) : Set A) = {z : A | ∃ x ∈ I, ∃ y ∈ J, x + y = z} :=
  Set.ext fun _ ↦ mem_sup

/-- Canonical isometric $*$-homomorphism $I_1 \to I_2$ associated to an inclusion $I_1 \le I_2$ of
closed two-sided ideals. -/
@[expose] def inclusionStarAlgHom {I₁ I₂ : TwoSidedIdeal A} [h₁ : IsClosed (I₁ : Set A)]
    [h₂ : IsClosed (I₂ : Set A)] (hIK : I₁ ≤ I₂) : I₁ →⋆ₙₐ[ℂ] I₂ where
  toFun x := ⟨x.val, hIK x.property⟩
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

/-- Definitional formula for `TwoSidedIdeal.inclusionStarAlgHom`. -/
theorem inclusionStarAlgHom_def {I₁ I₂ : TwoSidedIdeal A} [h₁ : IsClosed (I₁ : Set A)]
    [h₂ : IsClosed (I₂ : Set A)] (hIK : I₁ ≤ I₂) (x : I₁) :
    inclusionStarAlgHom hIK x = ⟨x.val, hIK x.property⟩ := rfl

/-- Coercing the image of `x : I₁` under `TwoSidedIdeal.inclusionStarAlgHom` back to $A$ equals
`(x : A)`. -/
@[simp, grind =]
theorem coe_inclusionStarAlgHom_apply {I₁ I₂ : TwoSidedIdeal A} [h₁ : IsClosed (I₁ : Set A)]
    [h₂ : IsClosed (I₂ : Set A)] (hIK : I₁ ≤ I₂) (x : I₁) :
    ((inclusionStarAlgHom hIK x : I₂) : A) = (x : A) := rfl

/-- Every element $z \in I \cap J$ is the norm limit $z = \lim_\lambda e_\lambda z$ of products
with the canonical increasing approximate unit of $I$. -/
theorem tendsto_approximateUnit_mul_of_mem_inf (I J : TwoSidedIdeal A) [IsClosed (I : Set A)]
    [PartialOrder A] [StarOrderedRing A] {z : A} (hz : z ∈ I ⊓ J) :
    Tendsto (fun e : I.toNonUnitalStarSubalgebra ↦ (e : A) * z)
      (CStarAlgebra.approximateUnit I.toNonUnitalStarSubalgebra) (𝓝 z) := by
  let S := I.toNonUnitalStarSubalgebra
  have hl : (CStarAlgebra.approximateUnit S).IsIncreasingApproximateUnit :=
    CStarAlgebra.increasingApproximateUnit S
  let z' : S := ⟨z, I.mem_toNonUnitalStarSubalgebra.mpr hz.1⟩
  exact isometry_subtypeVal.continuous.tendsto z' |>.comp (hl.tendsto_mul_right z')

section ClosedPair

variable (I J : TwoSidedIdeal A) [hI : IsClosed (I : Set A)] [hJ : IsClosed (J : Set A)]

/-- For closed two-sided ideals $I, J \triangleleft A$ of a $C^*$-algebra, their intersection
equals the closed linear span of their elementwise products:
$I \cap J = \overline{\mathrm{span}_{\mathbb{C}}\{x y : x \in I,\, y \in J\}}$. -/
theorem coe_inf_eq_closure_span_mul :
    ((I ⊓ J : TwoSidedIdeal A) : Set A) =
      closure (Submodule.span ℂ {z : A | ∃ x ∈ I, ∃ y ∈ J, x * y = z} : Set A) := by
  refine Set.Subset.antisymm (fun z hz ↦ ?_) ?_
  · let _ : PartialOrder A := CStarAlgebra.spectralOrder A
    have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
    have hl :
        (CStarAlgebra.approximateUnit I.toNonUnitalStarSubalgebra).IsIncreasingApproximateUnit :=
      CStarAlgebra.increasingApproximateUnit I.toNonUnitalStarSubalgebra
    have := hl.neBot
    refine mem_closure_of_tendsto (tendsto_approximateUnit_mul_of_mem_inf I J hz)
      (Eventually.of_forall fun e ↦ ?_)
    exact Submodule.subset_span ⟨(e : A), I.mem_toNonUnitalStarSubalgebra.mp e.property, z, hz.2,
      rfl⟩
  · have hsub : (Submodule.span ℂ {z : A | ∃ x ∈ I, ∃ y ∈ J, x * y = z} : Set A) ⊆
        ((I ⊓ J : TwoSidedIdeal A) : Set A) := by
      change Submodule.span ℂ {z : A | ∃ x ∈ I, ∃ y ∈ J, x * y = z} ≤ (I ⊓ J).toSubmodule
      rw [Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact ⟨I.mul_mem_right x y hx, J.mul_mem_left x y hy⟩
    exact closure_minimal hsub (hI.inter hJ)

/-- Every positive element $a \in (I \cap J)_+$ factors as $a = a^{1/2} a^{1/2}$ with
$a^{1/2} \in I \cap J$. -/
theorem sqrt_mem_inf_and_mul_self [PartialOrder A] [StarOrderedRing A]
    {a : A} (ha : 0 ≤ a) (ha_mem : a ∈ I ⊓ J) :
    CFC.sqrt a ∈ I ⊓ J ∧ CFC.sqrt a * CFC.sqrt a = a :=
  ⟨(I ⊓ J).mem_toNonUnitalStarSubalgebra.mp
      (cfcₙ_nnreal_mem NNReal.sqrt ((I ⊓ J).mem_toNonUnitalStarSubalgebra.mpr ha_mem)),
   CFC.sqrt_mul_sqrt_self a ha⟩

/-- Pulling back a closed ideal $J \triangleleft A$ along `I.starAlgHom` yields a closed two-sided
ideal $I \cap J \triangleleft I$. -/
instance isClosed_comap_starAlgHom :
    IsClosed ((J.comap I.starAlgHom : TwoSidedIdeal I) : Set I) := by
  have hset : ((J.comap I.starAlgHom : TwoSidedIdeal I) : Set I) = ((↑) : I → A) ⁻¹' (J : Set A) :=
    Set.ext fun x ↦ (mem_comap I.starAlgHom).trans (by rw [starAlgHom_apply]; rfl)
  exact hset ▸ hJ.preimage continuous_subtypeVal

private noncomputable def supQuotHom :
    I →⋆ₙₐ[ℂ] (I ⊔ J : TwoSidedIdeal A) ⧸ J.comap (I ⊔ J).starAlgHom :=
  (Quotient.mkStarAlgHom (J.comap (I ⊔ J).starAlgHom)).comp
    (inclusionStarAlgHom (le_sup_left : I ≤ I ⊔ J))

private lemma supQuotHom_zero_of_mem {x : I} (hx : x ∈ J.comap I.starAlgHom) :
    supQuotHom I J x = 0 := by
  rw [supQuotHom, NonUnitalStarAlgHom.comp_apply, Quotient.mkStarAlgHom_apply,
    Quotient.eq_zero_iff_mem, mem_comap, starAlgHom_apply, coe_inclusionStarAlgHom_apply]
  have hx' := (mem_comap I.starAlgHom).mp hx
  rwa [starAlgHom_apply] at hx'

private lemma ker_supQuotHom_le : ker (supQuotHom I J) ≤ J.comap I.starAlgHom := fun x hx ↦ by
  rw [mem_ker, supQuotHom, NonUnitalStarAlgHom.comp_apply, Quotient.mkStarAlgHom_apply,
    Quotient.eq_zero_iff_mem, mem_comap, starAlgHom_apply, coe_inclusionStarAlgHom_apply] at hx
  rw [mem_comap, starAlgHom_apply]
  exact hx

private lemma supQuotHom_surjective : Function.Surjective (supQuotHom I J) := fun w ↦ by
  obtain ⟨⟨z, hz⟩, rfl⟩ := Quotient.mk_surjective (J.comap (I ⊔ J).starAlgHom) w
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_sup.mp hz
  refine ⟨⟨x, hx⟩, ?_⟩
  rw [supQuotHom, NonUnitalStarAlgHom.comp_apply, Quotient.mkStarAlgHom_apply,
    Quotient.eq, mem_comap]
  have hsub : (((inclusionStarAlgHom (le_sup_left : I ≤ I ⊔ J) ⟨x, hx⟩ -
      ⟨x + y, hz⟩ : (I ⊔ J : TwoSidedIdeal A)) : A)) = -y := by
    change x - (x + y) = -y; abel
  rw [starAlgHom_apply, hsub]
  exact J.neg_mem hy

/-- Second isometric $*$-isomorphism theorem for closed two-sided ideals in a $C^*$-algebra:
$I / (I \cap J) \simeq_{\star} (I + J) / J$. -/
noncomputable def quotComapEquivQuotSup :
    I ⧸ J.comap I.starAlgHom ≃⋆ₐ[ℂ]
      (I ⊔ J : TwoSidedIdeal A) ⧸ J.comap (I ⊔ J).starAlgHom :=
  StarAlgEquiv.ofBijective
    (Quotient.liftStarAlgHom (J.comap I.starAlgHom) (supQuotHom I J)
      (fun _ hx ↦ supQuotHom_zero_of_mem I J hx))
    ⟨Quotient.liftStarAlgHom_injective_of_ker_le _ (ker_supQuotHom_le I J),
     Quotient.liftStarAlgHom_surjective_of_surjective _ (supQuotHom_surjective I J)⟩

/-- Action of the second $*$-isomorphism `TwoSidedIdeal.quotComapEquivQuotSup` on a quotient class
in $I / (I \cap J)$. -/
@[simp]
theorem quotComapEquivQuotSup_mk (x : I) :
    quotComapEquivQuotSup I J (Quotient.mk (J.comap I.starAlgHom) x) =
      Quotient.mk (J.comap (I ⊔ J).starAlgHom) ⟨x.val, mem_sup_left x.property⟩ := by
  have h1 : quotComapEquivQuotSup I J (Quotient.mk (J.comap I.starAlgHom) x) = supQuotHom I J x :=
    Quotient.liftStarAlgHom_mk (J.comap I.starAlgHom) (supQuotHom I J)
      (fun _ hx ↦ supQuotHom_zero_of_mem I J hx) x
  rw [h1, supQuotHom, NonUnitalStarAlgHom.comp_apply, Quotient.mkStarAlgHom_apply,
    inclusionStarAlgHom_def]

/-- `quotComapEquivQuotSup` is an isometry. -/
theorem isometry_quotComapEquivQuotSup : Isometry (quotComapEquivQuotSup I J) :=
  StarAlgEquiv.isometry (quotComapEquivQuotSup I J)

end ClosedPair
end LatticeAndIsomorphisms
section ThirdIsomorphism

variable {A : Type*} [NonUnitalCStarAlgebra A]
variable {I J : TwoSidedIdeal A} [hI : IsClosed (I : Set A)] [hJ : IsClosed (J : Set A)]

/-- For closed ideals $I \le J$, the kernel of the canonical factor homomorphism
$A / I \to A / J$ coincides as a set with the quotient image $J / I = \pi_I(J)$. -/
theorem coe_ker_factorStarAlgHom (hIJ : I ≤ J) :
    ((ker (Quotient.factorStarAlgHom hIJ) : TwoSidedIdeal (A ⧸ I)) : Set (A ⧸ I)) =
      Quotient.mk I '' (J : Set A) := by
  ext q
  simp only [SetLike.mem_coe, mem_ker, Set.mem_image]
  refine ⟨fun hq ↦ ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := Quotient.mk_surjective I q
    rw [Quotient.factorStarAlgHom_mk, Quotient.eq_zero_iff_mem] at hq
    exact ⟨a, hq, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    rw [Quotient.factorStarAlgHom_mk, Quotient.eq_zero_iff_mem]
    exact ha

/-- For closed ideals $I \le J$, the quotient ideal $J / I = \ker(A / I \to A / J)$ is norm-closed
in $A / I$. -/
instance isClosed_ker_factorStarAlgHom (hIJ : I ≤ J) :
    IsClosed ((ker (Quotient.factorStarAlgHom hIJ) : TwoSidedIdeal (A ⧸ I)) : Set (A ⧸ I)) :=
  NonUnitalStarAlgHom.isClosed_ker (Quotient.factorStarAlgHom hIJ)

/-- Third isometric $*$-isomorphism theorem for closed two-sided ideals in a $C^*$-algebra:
for $I \le J$, $(A / I) / (J / I) \simeq_{\star} A / J$. -/
noncomputable def quotQuotEquivQuot (hIJ : I ≤ J) :
    (A ⧸ I) ⧸ ker (Quotient.factorStarAlgHom hIJ) ≃⋆ₐ[ℂ] A ⧸ J :=
  NonUnitalStarAlgHom.quotientKerEquivOfSurjective (Quotient.factorStarAlgHom_surjective hIJ)

/-- Action of the third $*$-isomorphism `TwoSidedIdeal.quotQuotEquivQuot` on a quotient class in
$(A / I) / (J / I)$. -/
@[simp]
theorem quotQuotEquivQuot_mk (hIJ : I ≤ J) (q : A ⧸ I) :
    quotQuotEquivQuot hIJ (Quotient.mk (ker (Quotient.factorStarAlgHom hIJ)) q) =
      Quotient.factorStarAlgHom hIJ q :=
  NonUnitalStarAlgHom.quotientKerEquivOfSurjective_mk
    (Quotient.factorStarAlgHom_surjective hIJ) q

/-- `quotQuotEquivQuot` is an isometry. -/
theorem isometry_quotQuotEquivQuot (hIJ : I ≤ J) : Isometry (quotQuotEquivQuot hIJ) :=
  StarAlgEquiv.isometry (quotQuotEquivQuot hIJ)

end ThirdIsomorphism
section Transitivity

/-- Mixin characterizing a norm-closed two-sided ideal $I \subseteq A$, enabling direct dot notation
`K.toAmbient` on nested closed ideals `K : TwoSidedIdeal I` without colliding with `I` when `I` has
type `TwoSidedIdeal A`. -/
class IsClosedTwoSidedIdeal {A : Type*} [NonUnitalCStarAlgebra A]
    {S : Type*} [SetLike S A] [NonUnitalSubringClass S A] (I : S) : Prop where
  isClosed : IsClosed (I : Set A)
  mul_mem_left : ∀ (a : A) ⦃x : A⦄, x ∈ I → a * x ∈ I
  mul_mem_right : ∀ ⦃x : A⦄ (b : A), x ∈ I → x * b ∈ I

/-- Definitional characterization of `TwoSidedIdeal.IsClosedTwoSidedIdeal`. -/
@[simp, grind =]
theorem isClosedTwoSidedIdeal_iff {A : Type*} [NonUnitalCStarAlgebra A]
    {S : Type*} [SetLike S A] [NonUnitalSubringClass S A] {I : S} :
    IsClosedTwoSidedIdeal I ↔ IsClosed (I : Set A) ∧
      (∀ (a : A) ⦃x : A⦄, x ∈ I → a * x ∈ I) ∧ (∀ ⦃x : A⦄ (b : A), x ∈ I → x * b ∈ I) :=
  ⟨fun h ↦ ⟨h.isClosed, h.mul_mem_left, h.mul_mem_right⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- Every closed `TwoSidedIdeal A` satisfies `IsClosedTwoSidedIdeal`. -/
instance instIsClosedTwoSidedIdeal {A : Type*} [NonUnitalCStarAlgebra A]
    (I : TwoSidedIdeal A) [hI : IsClosed (I : Set A)] : IsClosedTwoSidedIdeal I where
  isClosed := hI
  mul_mem_left a _ hx := I.mul_mem_left a _ hx
  mul_mem_right _ b hx := I.mul_mem_right _ b hx

/-- Positive and negative witnesses for `IsClosedTwoSidedIdeal` on the nontrivial $C^*$-algebra
$M_2(\mathbb{C})$: $\top$ is a closed two-sided ideal, whereas the closed diagonal $*$-subalgebra
is not. -/
theorem exists_isClosedTwoSidedIdeal_and_not_isClosedTwoSidedIdeal :
    (∃ B : NonUnitalStarSubalgebra ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ),
      IsClosedTwoSidedIdeal B) ∧
    (∃ B : NonUnitalStarSubalgebra ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ),
      IsClosed (B : Set (CStarMatrix (Fin 2) (Fin 2) ℂ)) ∧ ¬ IsClosedTwoSidedIdeal B) := by
  refine ⟨⟨⊤, ⟨isClosed_univ, fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩⟩,
    ⟨CStarAlgebra.matrixDiagSubalgebra, CStarAlgebra.isClosed_matrixDiagSubalgebra, fun h ↦ ?_⟩⟩
  let E01 : CStarMatrix (Fin 2) (Fin 2) ℂ :=
    CStarMatrix.ofMatrix (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ))
  have hE := h.mul_mem_left E01 CStarAlgebra.one_mem_matrixDiagSubalgebra
  rw [mul_one] at hE
  have h01 : E01 0 1 = 1 := by simp [E01]
  exact one_ne_zero (hE.1 ▸ h01).symm

section ToAmbient

variable {A S : Type*} [NonUnitalCStarAlgebra A] [SetLike S A] [NonUnitalSubringClass S A]
  {I : S} [hI : IsClosedTwoSidedIdeal I]

private def asTwoSidedIdeal : TwoSidedIdeal A :=
  mk' (I : Set A) (ZeroMemClass.zero_mem I) (fun hx hy ↦ AddMemClass.add_mem hx hy)
    (fun hx ↦ NegMemClass.neg_mem hx)
    (fun {a _} hy ↦ hI.mul_mem_left a hy) (fun {_ b} hx ↦ hI.mul_mem_right b hx)

private lemma coe_asTwoSidedIdeal :
    (asTwoSidedIdeal (I := I) : Set A) = (I : Set A) :=
  coe_mk' _ _ _ _ _ _

private lemma isClosed_asTwoSidedIdeal :
    IsClosed (asTwoSidedIdeal (I := I) : Set A) :=
  coe_asTwoSidedIdeal (I := I) ▸ hI.isClosed

private def equivAsTwoSidedIdeal :
    I ≃+* asTwoSidedIdeal (I := I) where
  toFun x := ⟨x.val, by rw [← SetLike.mem_coe, coe_asTwoSidedIdeal]; exact x.property⟩
  invFun x := ⟨x.val, by
    have hx := x.property
    rw [← SetLike.mem_coe, coe_asTwoSidedIdeal] at hx
    exact hx⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private lemma isClosed_image_coe_of_isClosed (K : TwoSidedIdeal I) [hK : IsClosed (K : Set I)] :
    IsClosed (((↑) : I → A) '' (K : Set I)) :=
  hI.isClosed.isClosedEmbedding_subtypeVal.isClosedMap (K : Set I) hK

private lemma toAmbient_left_right (K : TwoSidedIdeal I) [hK : IsClosed (K : Set I)] :
    (∀ (a : A) {y : A}, y ∈ ((↑) : I → A) '' (K : Set I) →
      a * y ∈ ((↑) : I → A) '' (K : Set I)) ∧
    (∀ {y : A} (b : A), y ∈ ((↑) : I → A) '' (K : Set I) →
      y * b ∈ ((↑) : I → A) '' (K : Set I)) := by
  let J : TwoSidedIdeal A := asTwoSidedIdeal (I := I)
  have : IsClosed (J : Set A) := isClosed_asTwoSidedIdeal (I := I)
  let e : I ≃+* J := equivAsTwoSidedIdeal (I := I)
  let K' : TwoSidedIdeal J := K.comap e.symm.toNonUnitalRingHom
  have hK'_set : (K' : Set J) = e.symm ⁻¹' (K : Set I) :=
    Set.ext fun _ ↦ K.mem_comap e.symm.toNonUnitalRingHom
  have he_symm_cont : Continuous e.symm :=
    Topology.IsInducing.subtypeVal.continuous_iff.mpr continuous_subtypeVal
  have : IsClosed (K' : Set J) := hK'_set ▸ hK.preimage he_symm_cont
  have himg_eq : ((↑) : I → A) '' (K : Set I) = ((↑) : J → A) '' (K' : Set J) := by
    ext y
    simp only [Set.mem_image, hK'_set, Set.mem_preimage]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e x, by simpa only [RingEquiv.symm_apply_apply] using hx, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨e.symm z, hz, rfl⟩
  have hK_closed_A : IsClosed (((↑) : J → A) '' (K' : Set J)) :=
    himg_eq ▸ isClosed_image_coe_of_isClosed K
  rw [himg_eq]
  let _ : PartialOrder J := CStarAlgebra.spectralOrder J
  have _ : StarOrderedRing J := CStarAlgebra.spectralOrderedRing J
  let B := K'.toNonUnitalStarSubalgebra
  let l : Filter B := CStarAlgebra.approximateUnit B
  have hl : l.IsIncreasingApproximateUnit := CStarAlgebra.increasingApproximateUnit B
  have := hl.neBot
  refine ⟨fun a {y} hy ↦ ?_, fun {y} b hy ↦ ?_⟩
  · rcases hy with ⟨k, hk, rfl⟩
    let k' : B := ⟨k, K'.mem_toNonUnitalStarSubalgebra.mpr hk⟩
    let ak : J := ⟨a * (k : A), J.mul_mem_left a (k : A) k.property⟩
    have hcoe : Tendsto (fun u : B ↦ (((k' * u : B) : J) : A)) l (𝓝 (k : A)) :=
      (continuous_subtypeVal.comp continuous_subtypeVal).tendsto k' |>.comp
        (hl.tendsto_mul_left k')
    refine hK_closed_A.mem_of_tendsto ((continuous_const_mul a).tendsto (k : A) |>.comp hcoe)
      (Eventually.of_forall fun u ↦ ?_)
    exact ⟨ak * (u : J),
      K'.mul_mem_left ak (u : J) (K'.mem_toNonUnitalStarSubalgebra.mp u.property),
      mul_assoc a (k : A) ((u : J) : A)⟩
  · rcases hy with ⟨k, hk, rfl⟩
    let k' : B := ⟨k, K'.mem_toNonUnitalStarSubalgebra.mpr hk⟩
    let kb : J := ⟨(k : A) * b, J.mul_mem_right (k : A) b k.property⟩
    have hcoe : Tendsto (fun u : B ↦ (((u * k' : B) : J) : A)) l (𝓝 (k : A)) :=
      (continuous_subtypeVal.comp continuous_subtypeVal).tendsto k' |>.comp
        (hl.tendsto_mul_right k')
    refine hK_closed_A.mem_of_tendsto ((continuous_mul_const b).tendsto (k : A) |>.comp hcoe)
      (Eventually.of_forall fun u ↦ ?_)
    exact ⟨(u : J) * kb,
      K'.mul_mem_right (u : J) kb (K'.mem_toNonUnitalStarSubalgebra.mp u.property),
      (mul_assoc ((u : J) : A) (k : A) b).symm⟩

/-- Transitivity of closed two-sided ideals in $C^*$-algebras: if $I \triangleleft A$ is a closed
two-sided ideal and $K \triangleleft I$ is a closed two-sided ideal of the non-unital $C^*$-algebra
$I$, then `K.toAmbient` is the closed two-sided ideal of $A$ with carrier `(↑) '' K`. -/
def toAmbient (K : TwoSidedIdeal I) [IsClosed (K : Set I)] : TwoSidedIdeal A :=
  mk' (((↑) : I → A) '' (K : Set I))
    (Set.mem_image_of_mem Subtype.val K.zero_mem)
    (by rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨x + y, K.add_mem hx hy, rfl⟩)
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨-x, K.neg_mem hx, rfl⟩)
    (fun {a _} hy ↦ (toAmbient_left_right K).1 a hy)
    (fun {_ b} hx ↦ (toAmbient_left_right K).2 b hx)

/-- Underlying set of `K.toAmbient` in the ambient $C^*$-algebra $A$. -/
@[simp]
theorem coe_toAmbient (K : TwoSidedIdeal I) [IsClosed (K : Set I)] :
    (K.toAmbient : Set A) = ((↑) : I → A) '' (K : Set I) := by rw [toAmbient, coe_mk']

/-- Membership characterization of `K.toAmbient`: $a \in K.\mathrm{toAmbient}$ if and only if
$a$ is the coercion of some element $x \in K$. -/
@[simp, grind =]
theorem mem_toAmbient_iff {K : TwoSidedIdeal I} [IsClosed (K : Set I)] {a : A} :
    a ∈ K.toAmbient ↔ ∃ x : I, x ∈ K ∧ (x : A) = a := by
  rw [← SetLike.mem_coe, K.coe_toAmbient, Set.mem_image]; rfl

/-- An element `x : I` coerces into `K.toAmbient` if and only if `x ∈ K`. -/
@[grind =]
theorem coe_mem_toAmbient_iff {K : TwoSidedIdeal I} [IsClosed (K : Set I)] {x : I} :
    (x : A) ∈ K.toAmbient ↔ x ∈ K := by
  rw [K.mem_toAmbient_iff]
  exact ⟨fun ⟨y, hy, hxy⟩ ↦ Subtype.coe_injective hxy ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- `K.toAmbient` is norm-closed in the ambient $C^*$-algebra $A$. -/
instance isClosed_toAmbient (K : TwoSidedIdeal I) [IsClosed (K : Set I)] :
    IsClosed (K.toAmbient : Set A) :=
  K.coe_toAmbient ▸ isClosed_image_coe_of_isClosed K

/-- Every element of `K.toAmbient` belongs to the intermediate ideal $I$. -/
theorem mem_of_mem_toAmbient {K : TwoSidedIdeal I} [IsClosed (K : Set I)] {a : A}
    (ha : a ∈ K.toAmbient) : a ∈ I := by
  obtain ⟨x, -, rfl⟩ := K.mem_toAmbient_iff.mp ha
  exact x.property

/-- `K.toAmbient` is the zero ideal of $A$ if and only if $K$ is the zero ideal of $I$. -/
@[simp]
theorem toAmbient_eq_bot_iff {K : TwoSidedIdeal I} [IsClosed (K : Set I)] :
    K.toAmbient = ⊥ ↔ K = ⊥ := by
  simp only [SetLike.ext_iff, mem_bot]
  refine ⟨fun h x ↦ ?_, fun h a ↦ ?_⟩
  · rw [← K.coe_mem_toAmbient_iff, h]
    exact ZeroMemClass.coe_eq_zero
  · rw [K.mem_toAmbient_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩
      rw [(h x).mp hx]; rfl
    · rintro rfl
      exact ⟨0, K.zero_mem, rfl⟩

end ToAmbient
end Transitivity

namespace Quotient
section Lifting

variable {A : Type*} [NonUnitalCStarAlgebra A]
variable (I : TwoSidedIdeal A) [IsClosed (I : Set A)]

/-- Real-complex scalar-tower compatibility on $A / I$, inherited from `A ⧸ I.toSubmodule`. -/
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (A ⧸ I) :=
  inferInstanceAs <| IsScalarTower ℝ ℂ (A ⧸ I.toSubmodule)

/-- Norm-preserving self-adjoint quotient lifting: every self-adjoint element
$q \in (A / I)_{\mathrm{sa}}$ lifts to a self-adjoint element $b \in A_{\mathrm{sa}}$ with
$\pi(b) = q$ and $\|b\| = \|q\|$. -/
theorem exists_isSelfAdjoint_lift_norm_eq {q : A ⧸ I} (hq : IsSelfAdjoint q) :
    ∃ b : A, IsSelfAdjoint b ∧ mkStarAlgHom I b = q ∧ ‖b‖ = ‖q‖ := by
  let π := mkStarAlgHom I
  have hπ_cont : Continuous π := coe_mkStarAlgHom I ▸ continuous_mk I
  obtain ⟨y, hy⟩ := mkStarAlgHom_surjective I q
  let y₀ : A := ℜ y
  have hy₀_sa : IsSelfAdjoint y₀ := (ℜ y).property
  have hπy₀ : π y₀ = q := by
    rw [map_realPart, hy, hq.coe_realPart]
  set r : ℝ := ‖q‖
  have hr : 0 ≤ r := norm_nonneg q
  let f : ℝ → ℝ := fun t ↦ max (-r) (min r t)
  have hf_cont : Continuous f := continuous_const.max (continuous_const.min continuous_id)
  have hf0 : f 0 = 0 := by dsimp only [f]; rw [min_eq_right hr, max_eq_right (neg_nonpos.mpr hr)]
  have hπf : π (cfcₙ f y₀) = q := by
    rw [π.map_cfcₙ f y₀ hf_cont.continuousOn hf0 hπ_cont hy₀_sa (hπy₀.symm ▸ hq), hπy₀]
    conv_rhs => rw [← cfcₙ_id' ℝ q hq]
    refine cfcₙ_congr fun t ht ↦ ?_
    obtain ⟨ht1, ht2⟩ := abs_le.mp (by
      simpa only [Real.norm_eq_abs] using quasispectrum.norm_le_norm_of_mem ht)
    dsimp only [f]; rw [min_eq_right ht2, max_eq_right ht1]
  refine ⟨cfcₙ f y₀, cfcₙ_predicate f y₀, hπf, le_antisymm (norm_cfcₙ_le fun t _ ↦ ?_) ?_⟩
  · rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (neg_le_self hr) (min_le_left r t)⟩
  · calc r = ‖π (cfcₙ f y₀)‖ := by rw [hπf]
      _ ≤ ‖cfcₙ f y₀‖ := by rw [mkStarAlgHom_apply]; exact norm_mk_le I _

/-- Norm-preserving positive quotient lifting: equipped with spectral orders on $A$ and $A / I$,
every positive element $q \in (A / I)_+$ lifts to a positive element $x \in A_+$ with $\pi(x) = q$
and $\|x\| = \|q\|$. -/
theorem exists_nonneg_lift_norm_eq [PartialOrder A] [StarOrderedRing A]
    [PartialOrder (A ⧸ I)] [StarOrderedRing (A ⧸ I)] {q : A ⧸ I} (hq : 0 ≤ q) :
    ∃ x : A, 0 ≤ x ∧ mkStarAlgHom I x = q ∧ ‖x‖ = ‖q‖ := by
  let π := mkStarAlgHom I
  have hπ_cont : Continuous π := coe_mkStarAlgHom I ▸ continuous_mk I
  have hq_sa : IsSelfAdjoint q := hq.isSelfAdjoint
  obtain ⟨y₀, hy₀_sa, hπy₀, -⟩ := exists_isSelfAdjoint_lift_norm_eq I hq_sa
  set r : ℝ := ‖q‖
  have hr : 0 ≤ r := norm_nonneg q
  let f : ℝ → ℝ := fun t ↦ max 0 (min r t)
  have hf_cont : Continuous f := continuous_const.max (continuous_const.min continuous_id)
  have hf0 : f 0 = 0 := by dsimp only [f]; rw [min_eq_right hr, max_self]
  have hπf : π (cfcₙ f y₀) = q := by
    rw [π.map_cfcₙ f y₀ hf_cont.continuousOn hf0 hπ_cont hy₀_sa (hπy₀.symm ▸ hq_sa), hπy₀]
    conv_rhs => rw [← cfcₙ_id' ℝ q hq_sa]
    refine cfcₙ_congr fun t ht ↦ ?_
    have ht0 : 0 ≤ t := quasispectrum_nonneg_of_nonneg q hq t ht
    have htr : t ≤ r := (le_abs_self t).trans (by
      simpa only [Real.norm_eq_abs] using quasispectrum.norm_le_norm_of_mem ht)
    dsimp only [f]; rw [min_eq_right htr, max_eq_right ht0]
  refine ⟨cfcₙ f y₀, cfcₙ_nonneg fun _ _ ↦ le_max_left 0 _, hπf,
    le_antisymm (norm_cfcₙ_le fun t _ ↦ ?_) ?_⟩
  · rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
    exact max_le hr (min_le_left r t)
  · calc r = ‖π (cfcₙ f y₀)‖ := by rw [hπf]
      _ ≤ ‖cfcₙ f y₀‖ := by rw [mkStarAlgHom_apply]; exact norm_mk_le I _

end Lifting
end Quotient
end TwoSidedIdeal
