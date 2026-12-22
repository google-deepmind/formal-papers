module

public import PaperLib.Algebra.NonAssoc.SymplecticLeftSymmetric
public import PaperLib.Geometry.Lie.BiInvariant
public import PaperLib.Geometry.Lie.ComplexProduct
public import Mathlib.Algebra.Lie.Killing

import TauCeti.Algebra.Lie.Killing.Basic
import TauCeti.Algebra.Lie.LeviDecomposition.Solvable
import TauCeti.Algebra.Lie.Whitehead
import TauCeti.LinearAlgebra.Trace.Nilpotent

/-!
# Structure Theory of Symplectic Lie Algebras and Left-Symmetric Algebras

Coordinate-free structure theory for symplectic Lie algebras `(L, ω)` and their associated
left-symmetric (Chu) algebras over commutative rings and fields of characteristic zero:
Chevalley--Eilenberg $2$-coboundaries and Frobenius Lie forms; left-symmetric subalgebras, ideals,
quotients, and morphisms; Helmstetter trace identities, nilpotency, solvability, and
non-perfection; Chu product traces, Whitehead non-semisimplicity, existence of abelian ideals, and
the Lichnerowicz--Medina unimodularity/solvability theorem; orthogonal ideal reduction; and
nontrivial positive and negative witnesses.

## Main declarations

- **Coboundaries & Frobenius forms**: `LinearMap.BilinForm.lieTwoCoboundary`,
  `IsLieTwoCoboundary`, `IsFrobeniusLieForm`, `IsFrobeniusLieForm.isSymplecticLieAlgebra`,
  `not_isFrobeniusLieForm_of_isLieAbelian`.
- **LSA subalgebras, ideals, quotients & morphisms**: `LinearMap.IsLSASubalgebra`, `IsLSAIdeal`,
  `isLSAIdeal_top_iff_isTwoSidedIdeal`, `IsTrivialLSAOn`, `IsLSAMorphism`, `subalgebraLSAProduct`,
  `quotientLSAProduct`, `subquotientLSAProduct`.
- **Helmstetter trace, completeness, solvability & non-perfection**: `LinearMap.iterNegRightMul`,
  `IsLeftSymmetric.trace_leftMul_commBracket_eq_zero`, `trace_leftMul_eq_zero_of_mem_derivedIdeal`,
  `trace_rightMul_mul_eq_trace_comp`, `trace_rightMul_pow_succ_eq`, `IsTraceCompleteLSA`,
  `IsRightTranslationCompleteLSA`, `isTraceCompleteLSA_iff_forall_isNilpotent_rightMul`,
  `isSolvable_of_forall_isNilpotent_rightMul`, `derivedIdeal_ne_top_of_isLeftSymmetric`.
- **Chu traces, Whitehead & Lichnerowicz--Medina**: `IsChuProduct.trace_leftMul_eq_neg_traceAd`,
  `trace_rightMul_eq_neg_two_mul_traceAd`, `trace_leftMul_comp_eq_killingForm`,
  `isLieTwoCoboundary_of_isKilling`, `not_isSymplecticLieAlgebra_of_isKilling`,
  `exists_nontrivial_abelian_lieIdeal_of_isSymplecticLieAlgebra`,
  `isUnimodular_iff_forall_isNilpotent_rightMul_chuProduct`,
  `isSolvable_of_isUnimodular_of_isSymplecticLieAlgebra`.
- **Orthogonal ideal reduction & witnesses**: `orthoLieSubalgebra`, `orthoKernelIdeal`,
  `instIsLieAbelianOrthoKernelIdeal`, `isTrivialLSAOn_inf_orthogonal`, `isLSAIdeal_inf_orthogonal`,
  `OrthoReducedLieAlgebra`, `orthoReducedForm`, `isSymplecticLieAlgebra_orthoReducedForm`,
  `finrank_orthoReducedLieAlgebra_lt`, `affineLineSymplecticForm`, `affineLineChuMul`,
  `symplecticLieAlgebra_witness_affineLine`, `symplecticLieAlgebra_witness_abelian_prod`.
-/

@[expose] public section

/-! ### 1. Chevalley--Eilenberg $2$-Coboundaries and Frobenius Lie Algebras -/

namespace LinearMap.BilinForm
section CoboundaryAndFrobenius
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The Chevalley--Eilenberg $2$-coboundary `(x, y) ↦ -α ⁅x, y⁆` of `α : Module.Dual R L`. -/
def lieTwoCoboundary (α : Module.Dual R L) : LinearMap.BilinForm R L :=
  (LieAlgebra.lieBracket R L).compr₂ (-α)

theorem lieTwoCoboundary_def (α : Module.Dual R L) :
    lieTwoCoboundary α = (LieAlgebra.lieBracket R L).compr₂ (-α) := rfl

@[simp, grind =] theorem lieTwoCoboundary_apply (α : Module.Dual R L) (x y : L) :
    lieTwoCoboundary α x y = -α ⁅x, y⁆ := rfl

@[simp, grind =] theorem lieTwoCoboundary_zero : lieTwoCoboundary (0 : Module.Dual R L) = 0 := by
  ext x y; simp

@[simp, grind =] theorem lieTwoCoboundary_add (α β : Module.Dual R L) :
    lieTwoCoboundary (α + β) = lieTwoCoboundary α + lieTwoCoboundary β := by
  ext x y; simp only [lieTwoCoboundary_apply, LinearMap.add_apply]; abel

@[simp, grind =] theorem lieTwoCoboundary_neg (α : Module.Dual R L) :
    lieTwoCoboundary (-α) = -lieTwoCoboundary α := by ext x y; simp

@[simp, grind =] theorem lieTwoCoboundary_smul (r : R) (α : Module.Dual R L) :
    lieTwoCoboundary (r • α) = r • lieTwoCoboundary α := by ext x y; simp

/-- Every Chevalley--Eilenberg $2$-coboundary is alternating. -/
theorem isAlt_lieTwoCoboundary (α : Module.Dual R L) : (lieTwoCoboundary α).IsAlt := fun _ ↦ by
  simp

/-- Every Chevalley--Eilenberg $2$-coboundary satisfies the scalar Lie $2$-cocycle identity. -/
theorem isLieTwoCocycle_lieTwoCoboundary (α : Module.Dual R L) :
    (lieTwoCoboundary α).IsLieTwoCocycle := by
  rw [isLieTwoCocycle_iff]; intro x y z; simp only [lieTwoCoboundary_apply]
  have hjac : ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0 := by
    rw [← lie_skew ⁅x, y⁆ z, ← lie_skew ⁅y, z⁆ x, ← lie_skew ⁅z, x⁆ y,
      ← neg_add, ← neg_add, neg_eq_zero]
    exact LieAlgebra.lieBracket_jacobi R L z x y
  rw [show -α ⁅⁅x, y⁆, z⁆ + -α ⁅⁅y, z⁆, x⁆ + -α ⁅⁅z, x⁆, y⁆ =
    -α (⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆) by simp only [map_add]; abel,
    hjac, map_zero, neg_zero]

/-- A bilinear form `ω` on `L` is a *Lie $2$-coboundary* if `ω = lieTwoCoboundary α`. -/
def IsLieTwoCoboundary (ω : LinearMap.BilinForm R L) : Prop :=
  ∃ α : Module.Dual R L, ω = lieTwoCoboundary α

theorem isLieTwoCoboundary_def (ω : LinearMap.BilinForm R L) :
    ω.IsLieTwoCoboundary = ∃ α : Module.Dual R L, ω = lieTwoCoboundary α := rfl

@[simp, grind =] theorem isLieTwoCoboundary_iff {ω : LinearMap.BilinForm R L} :
    ω.IsLieTwoCoboundary ↔ ∃ α : Module.Dual R L, ω = lieTwoCoboundary α := Iff.rfl

/-- Every Lie $2$-coboundary is alternating. -/
theorem IsLieTwoCoboundary.isAlt {ω : LinearMap.BilinForm R L} (h : ω.IsLieTwoCoboundary) :
    ω.IsAlt := by obtain ⟨α, rfl⟩ := h; exact isAlt_lieTwoCoboundary α

/-- Every Lie $2$-coboundary is a Lie $2$-cocycle. -/
theorem IsLieTwoCoboundary.isLieTwoCocycle {ω : LinearMap.BilinForm R L}
    (h : ω.IsLieTwoCoboundary) : ω.IsLieTwoCocycle := by
  obtain ⟨α, rfl⟩ := h; exact isLieTwoCocycle_lieTwoCoboundary α

/-- Every `lieTwoCoboundary α` satisfies `IsLieTwoCoboundary`. -/
theorem isLieTwoCoboundary_lieTwoCoboundary (α : Module.Dual R L) :
    (lieTwoCoboundary α).IsLieTwoCoboundary := ⟨α, rfl⟩

/-- A *Frobenius Lie form* on `L` is a nondegenerate Lie $2$-coboundary. -/
def IsFrobeniusLieForm (ω : LinearMap.BilinForm R L) : Prop :=
  ω.Nondegenerate ∧ ω.IsLieTwoCoboundary

theorem isFrobeniusLieForm_def (ω : LinearMap.BilinForm R L) :
    ω.IsFrobeniusLieForm = (ω.Nondegenerate ∧ ω.IsLieTwoCoboundary) := rfl

@[simp, grind =] theorem isFrobeniusLieForm_iff {ω : LinearMap.BilinForm R L} :
    ω.IsFrobeniusLieForm ↔ ω.Nondegenerate ∧ ω.IsLieTwoCoboundary := Iff.rfl

/-- Every Frobenius Lie form equips `L` with a symplectic Lie algebra structure. -/
theorem IsFrobeniusLieForm.isSymplecticLieAlgebra {ω : LinearMap.BilinForm R L}
    (h : ω.IsFrobeniusLieForm) : LinearMap.IsSymplecticLieAlgebra (LieAlgebra.lieBracket R L) ω :=
  (LinearMap.isSymplecticLieAlgebra_lieBracket_iff ω).mpr ⟨h.2.isAlt, h.1, h.2.isLieTwoCocycle⟩

/-- On an abelian Lie algebra, every $2$-coboundary vanishes identically. -/
theorem lieTwoCoboundary_eq_zero_of_isLieAbelian [IsLieAbelian L] (α : Module.Dual R L) :
    lieTwoCoboundary α = 0 := by ext x y; simp [LieModule.IsTrivial.trivial]

/-- No nontrivial abelian Lie algebra admits a Frobenius Lie form. -/
theorem not_isFrobeniusLieForm_of_isLieAbelian [IsLieAbelian L] [Nontrivial L]
    (ω : LinearMap.BilinForm R L) : ¬ ω.IsFrobeniusLieForm := by
  rintro ⟨hnd, α, rfl⟩
  rw [lieTwoCoboundary_eq_zero_of_isLieAbelian] at hnd
  exact LinearMap.BilinForm.not_nondegenerate_zero R L hnd
end CoboundaryAndFrobenius
end LinearMap.BilinForm

/-! ### 2. Left-Symmetric Subalgebras, Ideals, Quotients, and Morphisms -/

namespace LinearMap
section LSAStructures
variable {R U : Type*} [CommRing R] [AddCommGroup U] [Module R U]
variable (mul : U →ₗ[R] U →ₗ[R] U)

/-- A submodule `S ≤ U` is a *left-symmetric subalgebra* for `mul` if closed under `mul`. -/
def IsLSASubalgebra (S : Submodule R U) : Prop := ∀ x ∈ S, ∀ y ∈ S, mul x y ∈ S

theorem isLSASubalgebra_def (S : Submodule R U) :
    IsLSASubalgebra mul S = ∀ x ∈ S, ∀ y ∈ S, mul x y ∈ S := rfl

@[simp, grind =] theorem isLSASubalgebra_iff {mul : U →ₗ[R] U →ₗ[R] U} {S : Submodule R U} :
    IsLSASubalgebra mul S ↔ ∀ x ∈ S, ∀ y ∈ S, mul x y ∈ S := Iff.rfl

/-- A submodule `K ≤ U` is a *two-sided LSA ideal* inside `S` for `mul` if `K ≤ S` and
`mul s k, mul k s ∈ K` for all `s ∈ S`, `k ∈ K`. -/
def IsLSAIdeal (S K : Submodule R U) : Prop :=
  K ≤ S ∧ ∀ s ∈ S, ∀ k ∈ K, mul s k ∈ K ∧ mul k s ∈ K

theorem isLSAIdeal_def (S K : Submodule R U) :
    IsLSAIdeal mul S K = (K ≤ S ∧ ∀ s ∈ S, ∀ k ∈ K, mul s k ∈ K ∧ mul k s ∈ K) := rfl

@[simp, grind =] theorem isLSAIdeal_iff {mul : U →ₗ[R] U →ₗ[R] U} {S K : Submodule R U} :
    IsLSAIdeal mul S K ↔ K ≤ S ∧ ∀ s ∈ S, ∀ k ∈ K, mul s k ∈ K ∧ mul k s ∈ K := Iff.rfl

/-- An LSA ideal inside `⊤` is equivalent to `LinearMap.IsTwoSidedIdeal`. -/
theorem isLSAIdeal_top_iff_isTwoSidedIdeal (K : Submodule R U) :
    IsLSAIdeal mul ⊤ K ↔ IsTwoSidedIdeal mul K := by
  simp only [isLSAIdeal_iff, isTwoSidedIdeal_iff, le_top, true_and, Submodule.mem_top, forall_const]

/-- Every LSA ideal `K` inside `S` is a multiplicative subalgebra. -/
theorem IsLSAIdeal.isLSASubalgebra {mul : U →ₗ[R] U →ₗ[R] U} {S K : Submodule R U}
    (h : IsLSAIdeal mul S K) : IsLSASubalgebra mul K := fun x hx y hy ↦ (h.2 x (h.1 hx) y hy).1

/-- A bilinear multiplication `mul` is *trivial* on `K ≤ U` if `mul a b = 0` for all `a, b ∈ K`. -/
def IsTrivialLSAOn (K : Submodule R U) : Prop := ∀ a ∈ K, ∀ b ∈ K, mul a b = 0

theorem isTrivialLSAOn_def (K : Submodule R U) :
    IsTrivialLSAOn mul K = ∀ a ∈ K, ∀ b ∈ K, mul a b = 0 := rfl

@[simp, grind =] theorem isTrivialLSAOn_iff {mul : U →ₗ[R] U →ₗ[R] U} {K : Submodule R U} :
    IsTrivialLSAOn mul K ↔ ∀ a ∈ K, ∀ b ∈ K, mul a b = 0 := Iff.rfl

section Morphisms
variable {U₁ U₂ U₃ : Type*} [AddCommGroup U₁] [Module R U₁] [AddCommGroup U₂] [Module R U₂]
  [AddCommGroup U₃] [Module R U₃]

/-- A linear map `f : U₁ →ₗ[R] U₂` is an *LSA morphism* if `f (mul₁ x y) = mul₂ (f x) (f y)`. -/
def IsLSAMorphism (mul₁ : U₁ →ₗ[R] U₁ →ₗ[R] U₁) (mul₂ : U₂ →ₗ[R] U₂ →ₗ[R] U₂) (f : U₁ →ₗ[R] U₂) :
    Prop := ∀ x y : U₁, f (mul₁ x y) = mul₂ (f x) (f y)

theorem isLSAMorphism_def (mul₁ : U₁ →ₗ[R] U₁ →ₗ[R] U₁) (mul₂ : U₂ →ₗ[R] U₂ →ₗ[R] U₂)
    (f : U₁ →ₗ[R] U₂) : IsLSAMorphism mul₁ mul₂ f = ∀ x y : U₁, f (mul₁ x y) = mul₂ (f x) (f y) :=
  rfl

@[simp, grind =] theorem isLSAMorphism_iff {mul₁ : U₁ →ₗ[R] U₁ →ₗ[R] U₁}
    {mul₂ : U₂ →ₗ[R] U₂ →ₗ[R] U₂} {f : U₁ →ₗ[R] U₂} :
    IsLSAMorphism mul₁ mul₂ f ↔ ∀ x y : U₁, f (mul₁ x y) = mul₂ (f x) (f y) := Iff.rfl

/-- The identity linear map is an LSA morphism. -/
theorem isLSAMorphism_id : IsLSAMorphism mul mul LinearMap.id := fun _ _ ↦ rfl

/-- Composition of LSA morphisms is an LSA morphism. -/
theorem IsLSAMorphism.comp {mul₁ : U₁ →ₗ[R] U₁ →ₗ[R] U₁} {mul₂ : U₂ →ₗ[R] U₂ →ₗ[R] U₂}
    {mul₃ : U₃ →ₗ[R] U₃ →ₗ[R] U₃} {f : U₁ →ₗ[R] U₂} {g : U₂ →ₗ[R] U₃}
    (hg : IsLSAMorphism mul₂ mul₃ g) (hf : IsLSAMorphism mul₁ mul₂ f) :
    IsLSAMorphism mul₁ mul₃ (g ∘ₗ f) := fun x y ↦ by
  simp only [LinearMap.comp_apply, isLSAMorphism_iff.mp hf, isLSAMorphism_iff.mp hg]
end Morphisms

variable {mul}

/-- Restriction of a bilinear multiplication `mul` to a multiplicative subalgebra `S`. -/
def subalgebraLSAProduct {S : Submodule R U} (hS : IsLSASubalgebra mul S) : S →ₗ[R] S →ₗ[R] S where
  toFun x :=
    { toFun := fun y ↦ ⟨mul x.val y.val, hS x.val x.property y.val y.property⟩
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  map_add' _ _ := LinearMap.ext fun _ ↦ by ext; simp
  map_smul' _ _ := LinearMap.ext fun _ ↦ by ext; simp

@[simp, grind =] theorem subalgebraLSAProduct_coe_apply {S : Submodule R U}
    (hS : IsLSASubalgebra mul S) (x y : S) : (subalgebraLSAProduct hS x y : U) =
        mul x.val y.val := rfl

/-- Restricting a left-symmetric product to a subalgebra yields a left-symmetric product. -/
theorem isLeftSymmetric_subalgebraLSAProduct {S : Submodule R U} (hS : IsLSASubalgebra mul S)
    (hls : IsLeftSymmetric mul) : IsLeftSymmetric (subalgebraLSAProduct hS) := fun x y z ↦ by
  ext; simpa only [mulAssociator_apply, Submodule.coe_sub, subalgebraLSAProduct_coe_apply] using
    hls x.val y.val z.val

/-- Induced bilinear multiplication on `U ⧸ K` modulo a two-sided LSA ideal `K`. -/
def quotientLSAProduct {K : Submodule R U} (hK : IsLSAIdeal mul ⊤ K) :
    (U ⧸ K) →ₗ[R] (U ⧸ K) →ₗ[R] (U ⧸ K) :=
  let step : U →ₗ[R] ((U ⧸ K) →ₗ[R] (U ⧸ K)) :=
    { toFun := fun x ↦ K.liftQ (K.mkQ ∘ₗ mul x) fun k hk ↦ by
        simpa [LinearMap.mem_ker, Submodule.Quotient.mk_eq_zero] using
          (hK.2 x Submodule.mem_top k hk).1
      map_add' := fun _ _ ↦ K.linearMap_qext <| LinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ K.linearMap_qext <| LinearMap.ext fun _ ↦ by simp }
  K.liftQ step fun k hk ↦ by
    rw [LinearMap.mem_ker]; refine K.linearMap_qext <| LinearMap.ext fun y ↦ ?_
    simpa [step, Submodule.Quotient.mk_eq_zero] using (hK.2 y Submodule.mem_top k hk).2

@[grind =] theorem quotientLSAProduct_mk_mk {K : Submodule R U} (hK : IsLSAIdeal mul ⊤ K)
    (x y : U) : quotientLSAProduct hK (K.mkQ x) (K.mkQ y) = K.mkQ (mul x y) := rfl

/-- The quotient map `K.mkQ` is an LSA morphism for `quotientLSAProduct`. -/
theorem isLSAMorphism_mkQ_quotientLSAProduct {K : Submodule R U} (hK : IsLSAIdeal mul ⊤ K) :
    IsLSAMorphism mul (quotientLSAProduct hK) K.mkQ := fun _ _ ↦ rfl

/-- The quotient of a left-symmetric algebra by a two-sided ideal is left-symmetric. -/
theorem isLeftSymmetric_quotientLSAProduct {K : Submodule R U} (hK : IsLSAIdeal mul ⊤ K)
    (hls : IsLeftSymmetric mul) : IsLeftSymmetric (quotientLSAProduct hK) := fun q₁ q₂ q₃ ↦ by
  obtain ⟨x, rfl⟩ := K.mkQ_surjective q₁; obtain ⟨y, rfl⟩ := K.mkQ_surjective q₂
  obtain ⟨z, rfl⟩ := K.mkQ_surjective q₃
  simp only [mulAssociator_apply, quotientLSAProduct_mk_mk, ← map_sub]
  exact congrArg K.mkQ (hls x y z)

/-- Pulling back an LSA ideal `K` inside `S` along `S.subtype` gives a two-sided ideal of `S`. -/
theorem isLSAIdeal_comap_subtype {S K : Submodule R U} (hS : IsLSASubalgebra mul S)
    (hK : IsLSAIdeal mul S K) : IsLSAIdeal (subalgebraLSAProduct hS) ⊤ (K.comap S.subtype) :=
  ⟨le_top, fun s _ k hk ↦ hK.2 s.val s.property k.val (Submodule.mem_comap.mp hk)⟩

/-- Induced bilinear multiplication on the subquotient `S ⧸ K.comap S.subtype`. -/
def subquotientLSAProduct {S K : Submodule R U} (hS : IsLSASubalgebra mul S)
    (hK : IsLSAIdeal mul S K) :
    (S ⧸ K.comap S.subtype) →ₗ[R] (S ⧸ K.comap S.subtype) →ₗ[R] (S ⧸ K.comap S.subtype) :=
  quotientLSAProduct (isLSAIdeal_comap_subtype hS hK)

@[grind =] theorem subquotientLSAProduct_mk_mk {S K : Submodule R U}
    (hS : IsLSASubalgebra mul S) (hK : IsLSAIdeal mul S K) (x y : S) :
    subquotientLSAProduct hS hK ((K.comap S.subtype).mkQ x) ((K.comap S.subtype).mkQ y) =
      (K.comap S.subtype).mkQ (subalgebraLSAProduct hS x y) := rfl

/-- The subquotient projection `(K.comap S.subtype).mkQ` is an LSA morphism. -/
theorem isLSAMorphism_mkQ_subquotientLSAProduct {S K : Submodule R U} (hS : IsLSASubalgebra mul S)
    (hK : IsLSAIdeal mul S K) :
    IsLSAMorphism (subalgebraLSAProduct hS) (subquotientLSAProduct hS hK)
      (K.comap S.subtype).mkQ := fun _ _ ↦ rfl

/-- Any subquotient `S ⧸ K` of a left-symmetric algebra is left-symmetric. -/
theorem isLeftSymmetric_subquotientLSAProduct {S K : Submodule R U} (hS : IsLSASubalgebra mul S)
    (hK : IsLSAIdeal mul S K) (hls : IsLeftSymmetric mul) :
    IsLeftSymmetric (subquotientLSAProduct hS hK) :=
  isLeftSymmetric_quotientLSAProduct (isLSAIdeal_comap_subtype hS hK)
    (isLeftSymmetric_subalgebraLSAProduct hS hls)
end LSAStructures

/-! ### 3. Helmstetter Trace Identities, Completeness, Solvability, and Non-Perfection -/

section HelmstetterTrace
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R U : Type*} [CommRing R] [AddCommGroup U] [Module R U]

/-- In a left-symmetric algebra, `trace (leftMul mul (commBracket mul x y)) = 0`. -/
theorem IsLeftSymmetric.trace_leftMul_commBracket_eq_zero {mul : U →ₗ[R] U →ₗ[R] U}
    (hls : IsLeftSymmetric mul) (x y : U) :
    LinearMap.trace R U (leftMul mul (commBracket mul x y)) = 0 := by
  rw [hls.leftMul_commBracket, LinearMap.trace_lie]

/-- For a left-symmetric product compatible with a Lie bracket, `trace (leftMul mul x)` vanishes on
the derived ideal `derivedSeries R L 1`. -/
theorem IsLeftSymmetric.trace_leftMul_eq_zero_of_mem_derivedIdeal {L : Type*} [LieRing L]
    [LieAlgebra R L] {mul : L →ₗ[R] L →ₗ[R] L} (hls : IsLeftSymmetric mul)
    (hcomm : commBracket mul = LieAlgebra.lieBracket R L) {x : L}
    (hx : x ∈ LieAlgebra.derivedSeries R L 1) : LinearMap.trace R L (leftMul mul x) = 0 := by
  replace hx : x ∈ Submodule.span R {⁅u, v⁆ | (u : L) (v : L)} := by
    rwa [← LieAlgebra.coe_derivedSeries_one_eq]
  induction hx using Submodule.span_induction with
  | mem _ hu =>
    obtain ⟨a, b, rfl⟩ := hu
    rw [show ⁅a, b⁆ = commBracket mul a b by rw [hcomm, LieAlgebra.lieBracket_apply]]
    exact hls.trace_leftMul_commBracket_eq_zero a b
  | zero => simp
  | add _ _ _ _ hu hv => rw [leftMul_add, map_add, hu, hv, add_zero]
  | smul _ _ _ hu => rw [leftMul_smul, map_smul, hu, smul_zero]

/-- In a left-symmetric algebra, `trace (R_{u · v}) = trace (R_v ∘ₗ R_u)`. -/
theorem IsLeftSymmetric.trace_rightMul_mul_eq_trace_comp {mul : U →ₗ[R] U →ₗ[R] U}
    (hls : IsLeftSymmetric mul) (u v : U) :
    LinearMap.trace R U (rightMul mul (mul u v)) =
      LinearMap.trace R U (rightMul mul v ∘ₗ rightMul mul u) := by
  have h0 : LinearMap.trace R U (rightMul mul (mul u v) - rightMul mul v ∘ₗ rightMul mul u) = 0 :=
    by rw [← hls.lie_leftMul_rightMul, LinearMap.trace_lie]
  exact sub_eq_zero.mp (by simpa only [map_sub] using h0)

/-- Iterated negative right multiplication `(-R_x)^n x` in Helmstetter's power-trace identity. -/
def iterNegRightMul (mul : U →ₗ[R] U →ₗ[R] U) (x : U) (n : ℕ) : U := ((-rightMul mul x) ^ n) x

theorem iterNegRightMul_def (mul : U →ₗ[R] U →ₗ[R] U) (x : U) (n : ℕ) :
    iterNegRightMul mul x n = ((-rightMul mul x) ^ n) x := rfl

@[simp, grind =] theorem iterNegRightMul_zero (mul : U →ₗ[R] U →ₗ[R] U) (x : U) :
    iterNegRightMul mul x 0 = x := rfl

@[simp, grind =] theorem iterNegRightMul_succ (mul : U →ₗ[R] U →ₗ[R] U) (x : U) (n : ℕ) :
    iterNegRightMul mul x (n + 1) = -mul (iterNegRightMul mul x n) x := by
  simp only [iterNegRightMul_def, pow_succ', mul_apply_eq_comp, LinearMap.neg_apply, rightMul_apply]

private lemma trace_pow_mul_rightMul_mul {mul : U →ₗ[R] U →ₗ[R] U} (hls : IsLeftSymmetric mul)
    (x y : U) (k : ℕ) :
    LinearMap.trace R U (rightMul mul x ^ k * rightMul mul (mul y x)) =
      LinearMap.trace R U (rightMul mul x ^ (k + 1) * rightMul mul y) := by
  set f := rightMul mul x
  have hrel : rightMul mul (mul y x) = f * rightMul mul y + ⁅leftMul mul y, f⁆ := by
    rw [Module.End.mul_eq_comp]; exact eq_add_of_sub_eq' (hls.lie_leftMul_rightMul y x).symm
  have hcomm_tr : LinearMap.trace R U (f ^ k * ⁅leftMul mul y, f⁆) = 0 := by
    rw [Ring.lie_def, mul_sub, map_sub, ← mul_assoc, LinearMap.trace_mul_cycle,
      ← pow_succ', ← mul_assoc, ← pow_succ, sub_self]
  rw [hrel, mul_add, map_add, hcomm_tr, add_zero, ← mul_assoc, ← pow_succ]

private lemma trace_pow_mul_rightMul_iterNegRightMul {mul : U →ₗ[R] U →ₗ[R] U}
    (hls : IsLeftSymmetric mul) (x : U) (m : ℕ) :
    ∀ k : ℕ, LinearMap.trace R U (rightMul mul x ^ k * rightMul mul (iterNegRightMul mul x m)) =
      (-1 : R) ^ m * LinearMap.trace R U (rightMul mul x ^ (k + m + 1)) := by
  induction m with
  | zero => intro k; simp [pow_succ]
  | succ m ih =>
    intro k
    have hneg : rightMul mul (iterNegRightMul mul x (m + 1)) =
        -rightMul mul (mul (iterNegRightMul mul x m) x) := by
      ext v; simp only [iterNegRightMul_succ, rightMul_apply, map_neg, LinearMap.neg_apply]
    rw [hneg, mul_neg, map_neg, trace_pow_mul_rightMul_mul hls x (iterNegRightMul mul x m) k,
      ih (k + 1), show k + 1 + m + 1 = k + (m + 1) + 1 by omega, pow_succ']; ring

/-- **Helmstetter's power-trace identity**: in any left-symmetric algebra over a commutative ring,
`trace (R_x^(m + 1)) = (-1)^m * trace (R_{(-R_x)^m x})`. -/
theorem IsLeftSymmetric.trace_rightMul_pow_succ_eq {mul : U →ₗ[R] U →ₗ[R] U}
    (hls : IsLeftSymmetric mul) (x : U) (m : ℕ) :
    LinearMap.trace R U (rightMul mul x ^ (m + 1)) =
      (-1 : R) ^ m * LinearMap.trace R U (rightMul mul (iterNegRightMul mul x m)) := by
  have h := trace_pow_mul_rightMul_iterNegRightMul hls x m 0
  simp only [pow_zero, one_mul, zero_add] at h
  rw [h, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]

/-- A bilinear multiplication `mul` is *trace-complete* if `trace (rightMul mul x) = 0` for all
`x`. -/
def IsTraceCompleteLSA (mul : U →ₗ[R] U →ₗ[R] U) : Prop :=
  ∀ x : U, LinearMap.trace R U (rightMul mul x) = 0

theorem isTraceCompleteLSA_def (mul : U →ₗ[R] U →ₗ[R] U) :
    IsTraceCompleteLSA mul = ∀ x : U, LinearMap.trace R U (rightMul mul x) = 0 := rfl

@[simp, grind =] theorem isTraceCompleteLSA_iff {mul : U →ₗ[R] U →ₗ[R] U} :
    IsTraceCompleteLSA mul ↔ ∀ x : U, LinearMap.trace R U (rightMul mul x) = 0 := Iff.rfl

/-- A bilinear multiplication `mul` is *right-translation complete* if `id + rightMul mul x` is
bijective for every `x`. -/
def IsRightTranslationCompleteLSA (mul : U →ₗ[R] U →ₗ[R] U) : Prop :=
  ∀ x : U, Function.Bijective ((LinearMap.id : Module.End R U) + rightMul mul x)

theorem isRightTranslationCompleteLSA_def (mul : U →ₗ[R] U →ₗ[R] U) :
    IsRightTranslationCompleteLSA mul =
      ∀ x : U, Function.Bijective ((LinearMap.id : Module.End R U) + rightMul mul x) := rfl

@[simp, grind =] theorem isRightTranslationCompleteLSA_iff {mul : U →ₗ[R] U →ₗ[R] U} :
    IsRightTranslationCompleteLSA mul ↔
      ∀ x : U, Function.Bijective ((LinearMap.id : Module.End R U) + rightMul mul x) := Iff.rfl

/-- If every `rightMul mul x` is nilpotent, then every `id + rightMul mul x` is bijective. -/
theorem isRightTranslationCompleteLSA_of_forall_isNilpotent_rightMul {mul : U →ₗ[R] U →ₗ[R] U}
    (hnilp : ∀ x : U, IsNilpotent (rightMul mul x)) : IsRightTranslationCompleteLSA mul := by
  rw [isRightTranslationCompleteLSA_iff]; intro x; obtain ⟨n, hn⟩ := hnilp x
  set f : Module.End R U := rightMul mul x; set g : Module.End R U := ∑ i ∈ Finset.range n, (-f) ^ i
  have hneg : (-f) ^ n = 0 := by rw [neg_pow, hn, mul_zero]
  have h1 : (1 : Module.End R U) + f = -(-f - 1) := by abel
  have hL : g * ((1 : Module.End R U) + f) = 1 := by
    rw [h1, mul_neg, geom_sum_mul (-f) n, hneg, zero_sub, neg_neg]
  have hR : ((1 : Module.End R U) + f) * g = 1 := by
    rw [h1, neg_mul, mul_geom_sum (-f) n, hneg, zero_sub, neg_neg]
  exact Function.bijective_iff_has_inverse.mpr ⟨g,
    fun v ↦ by simpa [mul_apply_eq_comp] using LinearMap.congr_fun hL v,
    fun v ↦ by simpa [mul_apply_eq_comp] using LinearMap.congr_fun hR v⟩
end HelmstetterTrace

section HelmstetterCharZero
variable {K U : Type*} [Field K] [CharZero K] [AddCommGroup U] [Module K U]
  [FiniteDimensional K U]

/-- **Helmstetter's nilpotency theorem**: over a finite-dimensional vector space in characteristic
zero, a left-symmetric algebra is trace-complete iff every `rightMul mul x` is nilpotent. -/
theorem IsLeftSymmetric.isTraceCompleteLSA_iff_forall_isNilpotent_rightMul
    {mul : U →ₗ[K] U →ₗ[K] U} (hls : IsLeftSymmetric mul) :
    IsTraceCompleteLSA mul ↔ ∀ x : U, IsNilpotent (rightMul mul x) := by
  refine ⟨fun htr x ↦ LinearMap.isNilpotent_iff_forall_trace_pow_eq_zero.mpr fun k hk ↦ ?_,
    fun hnilp x ↦ (LinearMap.isNilpotent_trace_of_isNilpotent (hnilp x)).eq_zero⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [hls.trace_rightMul_pow_succ_eq x m, htr (iterNegRightMul mul x m), mul_zero]
end HelmstetterCharZero

private lemma rightMul_eq_leftMul_sub_ad {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {mul : L →ₗ[R] L →ₗ[R] L} (hcomm : commBracket mul = LieAlgebra.lieBracket R L) (x : L) :
    rightMul mul x = leftMul mul x - LieAlgebra.ad R L x := by
  ext y
  have hbr : mul x y - mul y x = ⁅x, y⁆ := by
    simpa [commBracket_apply, LieAlgebra.lieBracket_apply] using
      LinearMap.congr_fun (LinearMap.congr_fun hcomm x) y
  simp only [rightMul_apply, LinearMap.sub_apply, leftMul_apply, LieAlgebra.ad_apply, ← hbr]; abel

section HelmstetterSolvability
private def LSALeftAction {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (_ : L →ₗ[K] L →ₗ[K] L) (_ : LieSubalgebra K L) := L

namespace LSALeftAction
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  {mul : L →ₗ[K] L →ₗ[K] L} {S : LieSubalgebra K L}

private instance : AddCommGroup (LSALeftAction mul S) := inferInstanceAs (AddCommGroup L)

private instance : Module K (LSALeftAction mul S) := inferInstanceAs (Module K L)

private instance [FiniteDimensional K L] : FiniteDimensional K (LSALeftAction mul S) :=
  inferInstanceAs (FiniteDimensional K L)

private instance : Bracket S (LSALeftAction mul S) := ⟨fun s v ↦ mul s.val v⟩

@[instance_reducible]
private def lieRingModule (hls : IsLeftSymmetric mul)
    (hcomm : commBracket mul = LieAlgebra.lieBracket K L) :
    LieRingModule S (LSALeftAction mul S) where
  add_lie s₁ s₂ v := map_add (mul.flip (v : L)) s₁.val s₂.val
  lie_add s v₁ v₂ := map_add (mul s.val) (v₁ : L) (v₂ : L)
  leibniz_lie s₁ s₂ v := by
    let v' : L := v
    have hbr : ⁅s₁.val, s₂.val⁆ = commBracket mul s₁.val s₂.val := by
      rw [hcomm, LieAlgebra.lieBracket_apply]
    have hcurv : mul (commBracket mul s₁.val s₂.val) v' =
        mul s₁.val (mul s₂.val v') - mul s₂.val (mul s₁.val v') := by
      simpa [leftMul_apply, LieRing.of_associative_ring_bracket, mul_apply_eq_comp] using
        LinearMap.congr_fun (hls.leftMul_commBracket s₁.val s₂.val) v'
    exact (by rw [hbr, hcurv, sub_add_cancel] :
      mul s₁.val (mul s₂.val v') = mul ⁅s₁.val, s₂.val⁆ v' + mul s₂.val (mul s₁.val v'))

private lemma lieModule (hls : IsLeftSymmetric mul)
    (hcomm : commBracket mul = LieAlgebra.lieBracket K L) :
    @LieModule K S (LSALeftAction mul S) _ _ _ _ _ (lieRingModule hls hcomm) :=
  @LieModule.mk K S (LSALeftAction mul S) _ _ _ _ _ (lieRingModule hls hcomm)
    (fun r s v ↦ map_smul (mul.flip (v : L)) r s.val) (fun r s v ↦ map_smul (mul s.val) r (v : L))
end LSALeftAction

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L]

/-- **Helmstetter--Segal--Kim solvability theorem**: if a finite-dimensional Lie algebra over a
field of characteristic zero admits a left-symmetric product whose right multiplications are all
nilpotent, then the Lie algebra is solvable. -/
theorem IsLeftSymmetric.isSolvable_of_forall_isNilpotent_rightMul {mul : L →ₗ[K] L →ₗ[K] L}
    (hls : IsLeftSymmetric mul) (hcomm : commBracket mul = LieAlgebra.lieBracket K L)
    (hnilp : ∀ x : L, IsNilpotent (rightMul mul x)) : LieAlgebra.IsSolvable L := by
  obtain ⟨S, hS⟩ := TauCeti.exists_leviComplement K L
  have : LieAlgebra.IsKilling K S :=
    LieAlgebra.isKilling_of_equiv ((LieAlgebra.radical K L).quotientEquivOfIsCompl S hS)
  let _ : LieRingModule S (LSALeftAction mul S) := LSALeftAction.lieRingModule hls hcomm
  have _ : LieModule K S (LSALeftAction mul S) := LSALeftAction.lieModule hls hcomm
  let f : LieModule.Cohomology.oneCochain K S (LSALeftAction mul S) := S.toSubmodule.subtype
  have hf : LieModule.Cohomology.d₁₂ K S (LSALeftAction mul S) f = 0 := by
    ext s₁ s₂
    change mul s₁.val s₂.val - mul s₂.val s₁.val - ⁅s₁.val, s₂.val⁆ = 0
    have hbr : mul s₁.val s₂.val - mul s₂.val s₁.val = ⁅s₁.val, s₂.val⁆ := by
      simpa [commBracket_apply, LieAlgebra.lieBracket_apply] using
        LinearMap.congr_fun (LinearMap.congr_fun hcomm s₁.val) s₂.val
    rw [hbr, sub_self]
  obtain ⟨v, hv⟩ := LieModule.Cohomology.exists_eq_lie_of_d₁₂_eq_zero hf
  have hS_bot : S.toSubmodule = ⊥ := by
    rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]
    have hpow : ∀ n : ℕ, (rightMul mul (v : L) ^ n) x = x := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih]; exact (hv ⟨x, hx⟩).symm
    obtain ⟨n, hn⟩ := hnilp (v : L); rw [← hpow n, hn, LinearMap.zero_apply]
  have hrad_top : LieAlgebra.radical K L = ⊤ := (LieSubmodule.toSubmodule_inj _ _).mp <| by
    have hcod := hS.codisjoint.eq_top; rwa [hS_bot, sup_bot_eq] at hcod
  have htop_solv : LieAlgebra.IsSolvable (⊤ : LieIdeal K L) := hrad_top ▸ inferInstance
  exact (LieAlgebra.solvable_iff_equiv_solvable LieIdeal.topEquiv).mp htop_solv

/-- **Helmstetter's non-perfection theorem**: a nontrivial finite-dimensional Lie algebra over a
field of characteristic zero admitting a compatible left-symmetric product satisfies
`⁅⊤, ⊤⁆ ≠ ⊤`. -/
theorem IsLeftSymmetric.derivedIdeal_ne_top_of_isLeftSymmetric [Nontrivial L]
    {mul : L →ₗ[K] L →ₗ[K] L} (hls : IsLeftSymmetric mul)
    (hcomm : commBracket mul = LieAlgebra.lieBracket K L) :
    ⁅(⊤ : LieIdeal K L), (⊤ : LieIdeal K L)⁆ ≠ ⊤ := by
  intro hperf
  have hder1 : LieAlgebra.derivedSeries K L 1 = ⊤ := by simpa [LieAlgebra.derivedSeries_def]
  have htr : IsTraceCompleteLSA mul := fun x ↦ by
    have hx : x ∈ LieAlgebra.derivedSeries K L 1 := hder1 ▸ LieSubmodule.mem_top x
    rw [rightMul_eq_leftMul_sub_ad hcomm x, map_sub,
      hls.trace_leftMul_eq_zero_of_mem_derivedIdeal hcomm hx, ← LieAlgebra.traceAd_apply,
      LieAlgebra.traceAd_eq_zero_of_mem_derivedSeries_one hx, sub_self]
  have hsolv := hls.isSolvable_of_forall_isNilpotent_rightMul hcomm
    (hls.isTraceCompleteLSA_iff_forall_isNilpotent_rightMul.mp htr)
  obtain ⟨n, hn⟩ := hsolv.solvable (R := K) (L := L)
  rw [LieIdeal.derivedSeries_eq_top n hder1] at hn
  obtain ⟨x, hx⟩ := exists_ne (0 : L)
  exact hx ((LieSubmodule.mem_bot x).mp (hn ▸ LieSubmodule.mem_top x))
end HelmstetterSolvability

/-! ### 4. Chu Product Traces, Whitehead Non-Semisimplicity, and Lichnerowicz--Medina -/

section ChuTrace
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

private lemma conj_ad_eq_dualLieRepr {ω : LinearMap.BilinForm R L} (hωa : ω.IsAlt)
    {mul : L →ₗ[R] L →ₗ[R] L} (hchu : IsChuProduct (LieAlgebra.lieBracket R L) ω mul)
    (flat : L ≃ₗ[R] Module.Dual R L) (hflat : ∀ x y : L, flat x y = ω x y) (x : L) :
    flat.conj (LieAlgebra.ad R L x) = dualLieRepr mul x := by
  ext α y; obtain ⟨v, rfl⟩ := flat.surjective α
  rw [LinearEquiv.conj_apply_apply, flat.symm_apply_apply, hflat, dualLieRepr_apply_apply, hflat]
  exact hchu.apply_bracket_eq_neg_apply_mul hωa x v y

variable [Module.Free R L] [Module.Finite R L]

/-- For a Chu product `mul` of `(L, ω)` represented by `flat`, `trace (leftMul mul x) = -traceAd x`.
-/
theorem IsChuProduct.trace_leftMul_eq_neg_traceAd {ω : LinearMap.BilinForm R L} (hωa : ω.IsAlt)
    {mul : L →ₗ[R] L →ₗ[R] L} (hchu : IsChuProduct (LieAlgebra.lieBracket R L) ω mul)
    (flat : L ≃ₗ[R] Module.Dual R L) (hflat : ∀ x y : L, flat x y = ω x y) (x : L) :
    LinearMap.trace R L (leftMul mul x) = -LieAlgebra.traceAd R L x := by
  have htr := congrArg (LinearMap.trace R (Module.Dual R L))
    (conj_ad_eq_dualLieRepr hωa hchu flat hflat x)
  rw [LinearMap.trace_conj', dualLieRepr_def, map_neg] at htr
  change LinearMap.trace R L (LieAlgebra.ad R L x) =
    -LinearMap.trace R (Module.Dual R L) (Module.Dual.transpose (R := R) (leftMul mul x)) at htr
  rw [LinearMap.trace_transpose'] at htr; rw [LieAlgebra.traceAd_apply, htr, neg_neg]

/-- For a Chu product `mul` of a Lie algebra with alternating $2$-cocycle `ω` represented by
`flat`, `trace (rightMul mul x) = -2 * traceAd x`. -/
theorem IsChuProduct.trace_rightMul_eq_neg_two_mul_traceAd {ω : LinearMap.BilinForm R L}
    (hωa : ω.IsAlt) (hωc : ω.IsLieTwoCocycle) {mul : L →ₗ[R] L →ₗ[R] L}
    (hchu : IsChuProduct (LieAlgebra.lieBracket R L) ω mul)
    (flat : L ≃ₗ[R] Module.Dual R L) (hflat : ∀ x y : L, flat x y = ω x y) (x : L) :
    LinearMap.trace R L (rightMul mul x) = -(2 : R) * LieAlgebra.traceAd R L x := by
  have hsep : ω.SeparatingLeft := fun u hu ↦ flat.injective (by
    ext v; rw [hflat, hu v, map_zero, LinearMap.zero_apply])
  have hcomm := hchu.commBracket_eq (LieAlgebra.lieBracket_self R L) hωa hsep
    ((isSymplecticCocycle_lieBracket_iff ω).mpr hωc)
  rw [rightMul_eq_leftMul_sub_ad hcomm x, map_sub,
    hchu.trace_leftMul_eq_neg_traceAd hωa flat hflat x, ← LieAlgebra.traceAd_apply]; ring

/-- For a Chu product `mul` of `(L, ω)` represented by `flat`,
`trace (leftMul mul x ∘ₗ leftMul mul y) = killingForm x y`. -/
theorem IsChuProduct.trace_leftMul_comp_eq_killingForm {ω : LinearMap.BilinForm R L} (hωa : ω.IsAlt)
    {mul : L →ₗ[R] L →ₗ[R] L} (hchu : IsChuProduct (LieAlgebra.lieBracket R L) ω mul)
    (flat : L ≃ₗ[R] Module.Dual R L) (hflat : ∀ x y : L, flat x y = ω x y) (x y : L) :
    LinearMap.trace R L (leftMul mul x ∘ₗ leftMul mul y) = killingForm R L x y := by
  have hcomp : flat.conj (LieAlgebra.ad R L x ∘ₗ LieAlgebra.ad R L y) =
      Module.Dual.transpose (R := R) (leftMul mul y ∘ₗ leftMul mul x) := by
    rw [LinearEquiv.conj_comp, conj_ad_eq_dualLieRepr hωa hchu flat hflat x,
      conj_ad_eq_dualLieRepr hωa hchu flat hflat y]
    ext α z; simp [dualLieRepr_apply_apply, Module.Dual.transpose_apply]
  rw [LinearMap.trace_comp_comm', ← LinearMap.trace_transpose', ← hcomp, LinearMap.trace_conj']
  rfl
end ChuTrace

section WhiteheadAndLichnerowiczMedina
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]

/-- By Whitehead's second lemma, every alternating Lie $2$-cocycle on a Killing Lie algebra over
a field of characteristic zero is a Lie $2$-coboundary. -/
theorem isLieTwoCoboundary_of_isKilling [LieAlgebra.IsKilling K L] {ω : LinearMap.BilinForm K L}
    (hωa : ω.IsAlt) (hωc : ω.IsLieTwoCocycle) : ω.IsLieTwoCoboundary := by
  let e := TrivialLieModule.equiv K L K
  have : FiniteDimensional K (TrivialLieModule K L K) := Module.Finite.equiv e.symm
  let c : LieModule.Cohomology.twoCocycle K L (TrivialLieModule K L K) :=
    ⟨⟨ω.compr₂ e.symm.toLinearMap, fun x ↦ by simp [hωa.self_eq_zero x]⟩, by
      rw [LieModule.Cohomology.mem_twoCocycle_iff_of_trivial]; intro x y z; apply e.injective
      change ω x ⁅y, z⁆ = ω ⁅x, y⁆ z + ω y ⁅x, z⁆
      have hc := (LinearMap.BilinForm.isLieTwoCocycle_iff.mp hωc) x y z
      have h1 : ω ⁅y, z⁆ x = -ω x ⁅y, z⁆ := (hωa.neg_eq x ⁅y, z⁆).symm
      have h2 : ω ⁅z, x⁆ y = ω y ⁅x, z⁆ := by
        rw [← lie_skew z x, map_neg, LinearMap.neg_apply, hωa.neg_eq]
      rw [h1, h2] at hc; exact eq_of_sub_eq_zero (by rw [← neg_zero, ← hc]; abel)⟩
  obtain ⟨f, hf⟩ := LieModule.Cohomology.exists_d₁₂_eq c
  refine ⟨e.toLinearMap ∘ₗ f, LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_⟩
  have hxy := congrArg (fun a : LieModule.Cohomology.twoCochain K L (TrivialLieModule K L K) ↦
    e (a x y)) hf
  rw [LieModule.Cohomology.d₁₂_apply_apply_ofTrivial] at hxy
  change -e (f ⁅x, y⁆) = e (e.symm (ω x y)) at hxy
  rw [e.apply_symm_apply] at hxy; exact hxy.symm

/-- **Whitehead non-semisimplicity**: no nontrivial Killing Lie algebra over a field of
characteristic zero admits a symplectic structure. -/
theorem not_isSymplecticLieAlgebra_of_isKilling [LieAlgebra.IsKilling K L] [Nontrivial L]
    (ω : LinearMap.BilinForm K L) : ¬ IsSymplecticLieAlgebra (LieAlgebra.lieBracket K L) ω := by
  have : FiniteDimensional K L := TauCeti.finite_of_isKilling (R := K) (L := L)
  intro hω; rw [isSymplecticLieAlgebra_lieBracket_iff] at hω
  obtain ⟨α, rfl⟩ := isLieTwoCoboundary_of_isKilling hω.1 hω.2.2
  have hknd := LieAlgebra.IsKilling.killingForm_nondegenerate K L
  obtain ⟨z, hz⟩ := ((killingForm K L).toDual hknd).surjective α
  have hz_zero : z = 0 := hω.2.1.1 z fun y ↦ by
    rw [LinearMap.BilinForm.lieTwoCoboundary_apply, ← hz]
    change -LieModule.traceForm K L L z ⁅z, y⁆ = 0
    rw [← LieModule.traceForm_apply_lie_apply, lie_self, LinearMap.map_zero₂, neg_zero]
  have hnd := hω.2.1
  rw [show α = 0 from by rw [← hz, hz_zero, map_zero], LinearMap.BilinForm.lieTwoCoboundary_zero]
    at hnd
  exact LinearMap.BilinForm.not_nondegenerate_zero K L hnd

/-- Every nontrivial finite-dimensional symplectic Lie algebra over a field of characteristic zero
contains a nontrivial abelian Lie ideal. -/
theorem exists_nontrivial_abelian_lieIdeal_of_isSymplecticLieAlgebra [FiniteDimensional K L]
    [Nontrivial L] {ω : LinearMap.BilinForm K L}
    (hω : IsSymplecticLieAlgebra (LieAlgebra.lieBracket K L) ω) :
    ∃ A : LieIdeal K L, A ≠ ⊥ ∧ IsLieAbelian A := by
  have hrad_ne : LieAlgebra.radical K L ≠ ⊥ := fun hbot ↦ by
    have : LieAlgebra.HasTrivialRadical K L := ⟨hbot⟩
    exact not_isSymplecticLieAlgebra_of_isKilling ω hω
  refine ⟨LieAlgebra.derivedAbelianOfIdeal (LieAlgebra.radical K L), ?_,
    LieAlgebra.abelian_derivedAbelianOfIdeal (LieAlgebra.radical K L)⟩
  rwa [ne_eq, LieAlgebra.abelian_of_solvable_ideal_eq_bot_iff]

/-- **Lichnerowicz--Medina unimodularity criterion**: for a finite-dimensional symplectic Lie
algebra `(L, ω)` in characteristic zero with Chu product `mul`, unimodularity is equivalent to
nilpotency of every `rightMul mul x`. -/
theorem isUnimodular_iff_forall_isNilpotent_rightMul_chuProduct [FiniteDimensional K L]
    {ω : LinearMap.BilinForm K L} (hω : IsSymplecticLieAlgebra (LieAlgebra.lieBracket K L) ω)
    {mul : L →ₗ[K] L →ₗ[K] L} (hchu : IsChuProduct (LieAlgebra.lieBracket K L) ω mul) :
    LieAlgebra.IsUnimodular K L ↔ ∀ x : L, IsNilpotent (rightMul mul x) := by
  have hω' := (isSymplecticLieAlgebra_lieBracket_iff ω).mp hω
  have hls := hchu.isLeftSymmetric hω.1 hω'.1 hω'.2.1.1 hω.2.2.2
  rw [← hls.isTraceCompleteLSA_iff_forall_isNilpotent_rightMul, isTraceCompleteLSA_iff,
    LieAlgebra.isUnimodular_iff]
  refine forall_congr' fun x ↦ ?_
  rw [hchu.trace_rightMul_eq_neg_two_mul_traceAd hω'.1 hω'.2.2 (ω.toDual hω'.2.1) (fun _ _ ↦ rfl) x,
    LieAlgebra.traceAd_apply, mul_eq_zero, neg_eq_zero]
  exact (or_iff_right (two_ne_zero (α := K))).symm

/-- **Lichnerowicz--Medina solvability theorem**: every finite-dimensional unimodular symplectic
Lie algebra over a field of characteristic zero is solvable. -/
theorem isSolvable_of_isUnimodular_of_isSymplecticLieAlgebra [FiniteDimensional K L]
    [LieAlgebra.IsUnimodular K L] {ω : LinearMap.BilinForm K L}
    (hω : IsSymplecticLieAlgebra (LieAlgebra.lieBracket K L) ω) : LieAlgebra.IsSolvable L := by
  have hω' := (isSymplecticLieAlgebra_lieBracket_iff ω).mp hω
  have hchu := isChuProduct_chuProduct (LieAlgebra.lieBracket K L) ω (ω.toDual hω'.2.1)
    (fun _ _ ↦ rfl)
  have hls := hchu.isLeftSymmetric hω.1 hω'.1 hω'.2.1.1 hω.2.2.2
  exact hls.isSolvable_of_forall_isNilpotent_rightMul
    (hchu.commBracket_eq (LieAlgebra.lieBracket_self K L) hω'.1 hω'.2.1.1 hω.2.2.2)
    ((isUnimodular_iff_forall_isNilpotent_rightMul_chuProduct hω hchu).mp inferInstance)
end WhiteheadAndLichnerowiczMedina

/-! ### 5. Orthogonal Ideal Reduction for Symplectic Lie Algebras -/

section OrthogonalReduction
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- For a Chu product `mul` of an alternating form `ω` and any Lie ideal `I`, `I⊥` is a left ideal
for `mul`. -/
theorem IsChuProduct.mul_mem_orthogonal_of_ideal {ω : LinearMap.BilinForm R L} (hωa : ω.IsAlt)
    {mul : L →ₗ[R] L →ₗ[R] L} (hchu : IsChuProduct (LieAlgebra.lieBracket R L) ω mul)
    (I : LieIdeal R L) (x : L) {y : L} (hy : y ∈ ω.orthogonal I.toSubmodule) :
    mul x y ∈ ω.orthogonal I.toSubmodule := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff] at hy ⊢; intro z hz
  rw [← hωa.neg_eq (mul x y) z, hchu x y z, LieAlgebra.lieBracket_apply, neg_neg,
    ← hωa.neg_eq ⁅x, z⁆ y, hy ⁅x, z⁆ (I.lie_mem hz), neg_zero]

/-- For a Chu product `mul` of an alternating form `ω` and any Lie ideal `I`, `I⊥` is a
multiplicative subalgebra for `mul`. -/
theorem IsChuProduct.isLSASubalgebra_orthogonal_of_ideal {ω : LinearMap.BilinForm R L}
    (hωa : ω.IsAlt) {mul : L →ₗ[R] L →ₗ[R] L}
    (hchu : IsChuProduct (LieAlgebra.lieBracket R L) ω mul) (I : LieIdeal R L) :
    IsLSASubalgebra mul (ω.orthogonal I.toSubmodule) :=
  fun x _ _ hy ↦ hchu.mul_mem_orthogonal_of_ideal hωa I x hy

/-- For any alternating Lie $2$-cocycle `ω` and any Lie ideal `I`, `I⊥` is closed under the Lie
bracket. -/
theorem lie_mem_orthogonal_of_ideal {ω : LinearMap.BilinForm R L} (hωa : ω.IsAlt)
    (hωc : ω.IsLieTwoCocycle) (I : LieIdeal R L) {x y : L}
    (hx : x ∈ ω.orthogonal I.toSubmodule) (hy : y ∈ ω.orthogonal I.toSubmodule) :
    ⁅x, y⁆ ∈ ω.orthogonal I.toSubmodule := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff] at hx hy ⊢; intro z hz
  have hcoc := (LinearMap.BilinForm.isLieTwoCocycle_iff.mp hωc) x y z
  have hyz : ω ⁅y, z⁆ x = 0 := hx ⁅y, z⁆ (I.lie_mem hz)
  have hzx : ω ⁅z, x⁆ y = 0 := by
    rw [← lie_skew z x, map_neg, LinearMap.neg_apply, hy ⁅x, z⁆ (I.lie_mem hz), neg_zero]
  rw [hyz, hzx, add_zero, add_zero] at hcoc; rw [← hωa.neg_eq ⁅x, y⁆ z, hcoc, neg_zero]

/-- For a Chu product `mul` of a left-separating alternating form `ω` and a Lie ideal `I`,
`mul a b = 0` for all `a ∈ I` and `b ∈ I⊥`. -/
theorem IsChuProduct.mul_eq_zero_of_mem_ideal_of_mem_orthogonal {ω : LinearMap.BilinForm R L}
    (hωa : ω.IsAlt) (hωsep : ω.SeparatingLeft) {mul : L →ₗ[R] L →ₗ[R] L}
    (hchu : IsChuProduct (LieAlgebra.lieBracket R L) ω mul) (I : LieIdeal R L) {a b : L}
    (ha : a ∈ I) (hb : b ∈ ω.orthogonal I.toSubmodule) : mul a b = 0 := by
  refine hωsep (mul a b) fun z ↦ ?_
  rw [hchu a b z, LieAlgebra.lieBracket_apply, ← hωa.neg_eq ⁅a, z⁆ b, neg_neg]
  exact LinearMap.BilinForm.mem_orthogonal_iff.mp hb ⁅a, z⁆
    (by rw [← lie_skew a z]; exact I.neg_mem (I.lie_mem ha))

/-- The Chu product vanishes identically on `I ⊓ I⊥`. -/
theorem IsChuProduct.isTrivialLSAOn_inf_orthogonal {ω : LinearMap.BilinForm R L} (hωa : ω.IsAlt)
    (hωsep : ω.SeparatingLeft) {mul : L →ₗ[R] L →ₗ[R] L}
    (hchu : IsChuProduct (LieAlgebra.lieBracket R L) ω mul) (I : LieIdeal R L) :
    IsTrivialLSAOn mul (I.toSubmodule ⊓ ω.orthogonal I.toSubmodule) :=
  fun _ ha _ hb ↦ hchu.mul_eq_zero_of_mem_ideal_of_mem_orthogonal hωa hωsep I ha.1 hb.2

/-- In any symplectic Lie algebra `(L, ω)` with Chu product `mul` and Lie ideal `I`, `I ⊓ I⊥` is
a two-sided LSA ideal inside `I⊥`. -/
theorem IsChuProduct.isLSAIdeal_inf_orthogonal {ω : LinearMap.BilinForm R L}
    (hω : IsSymplecticLieAlgebra (LieAlgebra.lieBracket R L) ω) {mul : L →ₗ[R] L →ₗ[R] L}
    (hchu : IsChuProduct (LieAlgebra.lieBracket R L) ω mul) (I : LieIdeal R L) :
    IsLSAIdeal mul (ω.orthogonal I.toSubmodule) (I.toSubmodule ⊓ ω.orthogonal I.toSubmodule) := by
  have hω' := (isSymplecticLieAlgebra_lieBracket_iff ω).mp hω
  refine ⟨inf_le_right, fun s hs k hk ↦ ?_⟩
  have hks := hchu.mul_eq_zero_of_mem_ideal_of_mem_orthogonal hω'.1 hω'.2.1.1 I hk.1 hs
  have hcomm := hchu.commBracket_eq (LieAlgebra.lieBracket_self R L) hω'.1 hω'.2.1.1 hω.2.2.2
  have hsk : mul s k = ⁅s, k⁆ := by
    have hbr : mul s k - mul k s = ⁅s, k⁆ := by
      simpa [commBracket_apply, LieAlgebra.lieBracket_apply] using
        LinearMap.congr_fun (LinearMap.congr_fun hcomm s) k
    rwa [hks, sub_zero] at hbr
  exact ⟨hsk ▸ ⟨I.lie_mem hk.1, lie_mem_orthogonal_of_ideal hω'.1 hω'.2.2 I hs hk.2⟩,
    hks ▸ Submodule.zero_mem _⟩

variable (ω : LinearMap.BilinForm R L) (hω : IsSymplecticLieAlgebra (LieAlgebra.lieBracket R L) ω)
  (I : LieIdeal R L)

/-- The orthogonal complement `I⊥` of a Lie ideal `I`, bundled as a `LieSubalgebra R L`. -/
def orthoLieSubalgebra : LieSubalgebra R L :=
  { ω.orthogonal I.toSubmodule with
    lie_mem' := fun hx hy ↦
      have hω' := (isSymplecticLieAlgebra_lieBracket_iff ω).mp hω
      lie_mem_orthogonal_of_ideal hω'.1 hω'.2.2 I hx hy }

theorem orthoLieSubalgebra_toSubmodule :
    (orthoLieSubalgebra ω hω I).toSubmodule = ω.orthogonal I.toSubmodule := rfl

@[simp, grind =] theorem mem_orthoLieSubalgebra_iff (x : L) :
    x ∈ orthoLieSubalgebra ω hω I ↔ x ∈ ω.orthogonal I.toSubmodule := Iff.rfl

/-- The kernel ideal `I ⊓ I⊥` viewed as a `LieIdeal` of `orthoLieSubalgebra ω hω I`. -/
def orthoKernelIdeal : LieIdeal R (orthoLieSubalgebra ω hω I) :=
  { I.toSubmodule.comap (orthoLieSubalgebra ω hω I).toSubmodule.subtype with
    lie_mem := fun hy ↦ I.lie_mem hy }

@[simp, grind =] theorem mem_orthoKernelIdeal_iff (x : orthoLieSubalgebra ω hω I) :
    x ∈ orthoKernelIdeal ω hω I ↔ (x : L) ∈ I := Iff.rfl

/-- The kernel ideal `orthoKernelIdeal ω hω I` is always abelian. -/
instance instIsLieAbelianOrthoKernelIdeal : IsLieAbelian (orthoKernelIdeal ω hω I) := by
  have hω' := (isSymplecticLieAlgebra_lieBracket_iff ω).mp hω
  refine ⟨fun a b ↦ Subtype.ext (Subtype.ext ?_)⟩
  change ⁅(a.val : L), (b.val : L)⁆ = 0
  refine hω'.2.1.1 ⁅(a.val : L), (b.val : L)⁆ fun z ↦ ?_
  have hcoc := (LinearMap.BilinForm.isLieTwoCocycle_iff.mp hω'.2.2) a.val.val b.val.val z
  have h1 : ω ⁅(b.val : L), z⁆ a.val.val = 0 :=
      LinearMap.BilinForm.mem_orthogonal_iff.mp a.val.property _
    (by rw [← lie_skew b.val.val z]; exact I.neg_mem (I.lie_mem b.property))
  have h2 : ω ⁅z, (a.val : L)⁆ b.val.val = 0 :=
    LinearMap.BilinForm.mem_orthogonal_iff.mp b.val.property _ (I.lie_mem a.property)
  rwa [h1, h2, add_zero, add_zero] at hcoc

/-- The orthogonal reduction `I⊥ ⧸ (I ⊓ I⊥)` of `(L, ω)` along a Lie ideal `I`. -/
abbrev OrthoReducedLieAlgebra := orthoLieSubalgebra ω hω I ⧸ orthoKernelIdeal ω hω I

/-- The reduced bilinear form induced by `ω` on `OrthoReducedLieAlgebra ω hω I`. -/
def orthoReducedForm : LinearMap.BilinForm R (OrthoReducedLieAlgebra ω hω I) :=
  let S := orthoLieSubalgebra ω hω I
  let K := (orthoKernelIdeal ω hω I).toSubmodule
  let hωa : ω.IsAlt := ((isSymplecticLieAlgebra_lieBracket_iff ω).mp hω).1
  let step : S →ₗ[R] Module.Dual R (S ⧸ K) :=
    { toFun := fun x ↦ K.liftQ (ω x.val ∘ₗ S.toSubmodule.subtype) fun k hk ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype, ← hωa.neg_eq k.val
            x.val,
          LinearMap.BilinForm.mem_orthogonal_iff.mp x.property k.val hk, neg_zero]
      map_add' := fun _ _ ↦ K.linearMap_qext <| LinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ K.linearMap_qext <| LinearMap.ext fun _ ↦ by simp }
  K.liftQ step fun k hk ↦ by
    rw [LinearMap.mem_ker]; refine K.linearMap_qext <| LinearMap.ext fun y ↦ ?_
    change ω k.val y.val = 0; exact LinearMap.BilinForm.mem_orthogonal_iff.mp y.property k.val hk

@[simp, grind =] theorem orthoReducedForm_mk_mk (x y : orthoLieSubalgebra ω hω I) :
    orthoReducedForm ω hω I ((orthoKernelIdeal ω hω I).mkQ x)
      ((orthoKernelIdeal ω hω I).mkQ y) = ω x.val y.val := rfl

/-- The reduced bilinear form `orthoReducedForm ω hω I` is alternating. -/
theorem isAlt_orthoReducedForm : (orthoReducedForm ω hω I).IsAlt := fun q ↦ by
  obtain ⟨x, rfl⟩ := (orthoKernelIdeal ω hω I).surjective_mkQ q
  exact ((isSymplecticLieAlgebra_lieBracket_iff ω).mp hω).1.self_eq_zero x.val

/-- The reduced bilinear form `orthoReducedForm ω hω I` is a Lie $2$-cocycle. -/
theorem isLieTwoCocycle_orthoReducedForm : (orthoReducedForm ω hω I).IsLieTwoCocycle := by
  rw [LinearMap.BilinForm.isLieTwoCocycle_iff]; intro q₁ q₂ q₃
  obtain ⟨x, rfl⟩ := (orthoKernelIdeal ω hω I).surjective_mkQ q₁
  obtain ⟨y, rfl⟩ := (orthoKernelIdeal ω hω I).surjective_mkQ q₂
  obtain ⟨z, rfl⟩ := (orthoKernelIdeal ω hω I).surjective_mkQ q₃
  simp only [← LieHom.map_lie, orthoReducedForm_mk_mk, LieSubalgebra.coe_bracket]
  exact (LinearMap.BilinForm.isLieTwoCocycle_iff.mp
    ((isSymplecticLieAlgebra_lieBracket_iff ω).mp hω).2.2) x.val y.val z.val

/-- General orthogonal ideal reduction over any commutative ring under double orthogonality. -/
theorem isSymplecticLieAlgebra_orthoReducedForm_of_orthogonal_orthogonal_le
    (hdouble : ω.orthogonal (ω.orthogonal I.toSubmodule) ≤ I.toSubmodule) :
    IsSymplecticLieAlgebra (LieAlgebra.lieBracket R (OrthoReducedLieAlgebra ω hω I))
      (orthoReducedForm ω hω I) := by
  rw [isSymplecticLieAlgebra_lieBracket_iff]
  have halt := isAlt_orthoReducedForm ω hω I
  refine ⟨halt, halt.isRefl.nondegenerate_iff_separatingLeft.mpr fun q hq ↦ ?_,
    isLieTwoCocycle_orthoReducedForm ω hω I⟩
  obtain ⟨x, rfl⟩ := (orthoKernelIdeal ω hω I).surjective_mkQ q
  rw [← LieHom.mem_ker, LieIdeal.mkQ_ker, mem_orthoKernelIdeal_iff]
  refine hdouble (LinearMap.BilinForm.mem_orthogonal_iff.mpr fun y hy ↦ ?_)
  have hxy := hq ((orthoKernelIdeal ω hω I).mkQ ⟨y, hy⟩)
  rw [orthoReducedForm_mk_mk] at hxy
  rw [← ((isSymplecticLieAlgebra_lieBracket_iff ω).mp hω).1.neg_eq x.val y, hxy, neg_zero]
end OrthogonalReduction

section OrthogonalReductionFiniteDim
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]

/-- Unconditional orthogonal ideal reduction over a finite-dimensional Lie algebra:
`orthoReducedForm ω hω I` defines a symplectic Lie algebra structure on `I⊥ ⧸ (I ⊓ I⊥)`. -/
theorem isSymplecticLieAlgebra_orthoReducedForm (ω : LinearMap.BilinForm K L)
    (hω : IsSymplecticLieAlgebra (LieAlgebra.lieBracket K L) ω) (I : LieIdeal K L) :
    IsSymplecticLieAlgebra (LieAlgebra.lieBracket K (OrthoReducedLieAlgebra ω hω I))
      (orthoReducedForm ω hω I) :=
  let hω' := (isSymplecticLieAlgebra_lieBracket_iff ω).mp hω
  isSymplecticLieAlgebra_orthoReducedForm_of_orthogonal_orthogonal_le ω hω I
    (LinearMap.BilinForm.orthogonal_orthogonal hω'.2.1 hω'.1.isRefl I.toSubmodule).le

/-- Whenever `I ≠ ⊥`, the orthogonal reduction `OrthoReducedLieAlgebra ω hω I` has strictly
smaller dimension than `L`. -/
theorem finrank_orthoReducedLieAlgebra_lt (ω : LinearMap.BilinForm K L)
    (hω : IsSymplecticLieAlgebra (LieAlgebra.lieBracket K L) ω) {I : LieIdeal K L}
    (hI : I ≠ ⊥) : Module.finrank K (OrthoReducedLieAlgebra ω hω I) < Module.finrank K L := by
  have hω' := (isSymplecticLieAlgebra_lieBracket_iff ω).mp hω
  have hq := Submodule.finrank_quotient_add_finrank (orthoKernelIdeal ω hω I).toSubmodule
  have hpos : 0 < Module.finrank K I.toSubmodule := Nat.pos_of_ne_zero fun h0 ↦
    hI ((LieSubmodule.toSubmodule_eq_bot I).mp (Submodule.finrank_eq_zero.mp h0))
  have hle : Module.finrank K (OrthoReducedLieAlgebra ω hω I) ≤
      Module.finrank K (ω.orthogonal I.toSubmodule) := Nat.le_of_add_right_le hq.le
  have hnd := LinearMap.BilinForm.finrank_orthogonal hω'.2.1 I.toSubmodule
  have hleI : Module.finrank K I.toSubmodule ≤ Module.finrank K L := Submodule.finrank_le _
  omega
end OrthogonalReductionFiniteDim

/-! ### 6. Nontrivial Positive and Negative Witnesses -/

section Witnesses
open TauCeti.LieAlgebra
variable (R : Type*) [CommRing R]

/-- The canonical Frobenius symplectic $2$-form `ω(u, v) = u₁ v₂ - u₂ v₁` on
`TauCeti.LieAlgebra.AffineLine R`, realized as the coboundary of `-snd`. -/
def affineLineSymplecticForm : LinearMap.BilinForm R (AffineLine R) :=
  BilinForm.lieTwoCoboundary (-LinearMap.snd R R R)

theorem affineLineSymplecticForm_def :
    affineLineSymplecticForm R = BilinForm.lieTwoCoboundary (-LinearMap.snd R R R) := rfl

@[simp, grind =] theorem affineLineSymplecticForm_apply (u v : AffineLine R) :
    affineLineSymplecticForm R u v = u.1 * v.2 - u.2 * v.1 := by simp [affineLineSymplecticForm_def]

/-- `affineLineSymplecticForm R` is a Frobenius Lie form on `TauCeti.LieAlgebra.AffineLine R`. -/
theorem isFrobeniusLieForm_affineLineSymplecticForm :
    (affineLineSymplecticForm R).IsFrobeniusLieForm := by
  have heq : affineLineSymplecticForm R = stdSymplecticForm R :=
    LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp
  exact ⟨heq ▸ nondegenerate_stdSymplecticForm R, BilinForm.isLieTwoCoboundary_lieTwoCoboundary _⟩

/-- The explicit Chu product `(u₁, u₂) · (v₁, v₂) = (-u₁ v₁, -u₂ v₁)` on `AffineLine R`. -/
def affineLineChuMul : AffineLine R →ₗ[R] AffineLine R →ₗ[R] AffineLine R where
  toFun u :=
    { toFun := fun v ↦ (-u.1 * v.1, -u.2 * v.1)
      map_add' := fun _ _ ↦ by ext <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext <;> simp <;> ring }
  map_add' _ _ := LinearMap.ext fun _ ↦ by ext <;> simp <;> ring
  map_smul' _ _ := LinearMap.ext fun _ ↦ by ext <;> simp <;> ring

@[simp, grind =] theorem affineLineChuMul_apply (u v : AffineLine R) :
    affineLineChuMul R u v = (-u.1 * v.1, -u.2 * v.1) := rfl

/-- `affineLineChuMul R` is the Chu product of `(AffineLine R, affineLineSymplecticForm R)`. -/
theorem isChuProduct_affineLineChuMul :
    IsChuProduct (LieAlgebra.lieBracket R (AffineLine R)) (affineLineSymplecticForm R)
      (affineLineChuMul R) := fun u v w ↦ by
  simp only [affineLineSymplecticForm_apply, affineLineChuMul_apply, LieAlgebra.lieBracket_apply,
    AffineLine.fst_lie, AffineLine.snd_lie]; ring

/-- `affineLineChuMul R` is left-symmetric over every commutative ring `R`. -/
theorem isLeftSymmetric_affineLineChuMul : IsLeftSymmetric (affineLineChuMul R) :=
  fun _ _ _ ↦ by ext <;> simp [mulAssociator_apply] <;> ring

/-- Positive and negative witnesses on `TauCeti.LieAlgebra.AffineLine R`: Frobenius and symplectic
Lie algebra structure, non-unimodularity, and failure of right-translation and trace
completeness. -/
theorem symplecticLieAlgebra_witness_affineLine [Nontrivial R] (h2 : (2 : R) ≠ 0) :
    (affineLineSymplecticForm R).IsFrobeniusLieForm ∧
      IsSymplecticLieAlgebra (LieAlgebra.lieBracket R (AffineLine R))
        (affineLineSymplecticForm R) ∧
      ¬ LieAlgebra.IsUnimodular R (AffineLine R) ∧
      ¬ IsRightTranslationCompleteLSA (affineLineChuMul R) ∧
      ¬ IsTraceCompleteLSA (affineLineChuMul R) := by
  refine ⟨isFrobeniusLieForm_affineLineSymplecticForm R,
    (isFrobeniusLieForm_affineLineSymplecticForm R).isSymplecticLieAlgebra,
    AffineLine.not_isUnimodular R, fun hcomp ↦ ?_, fun htr ↦ ?_⟩
  · have hinj := (isRightTranslationCompleteLSA_iff.mp hcomp (AffineLine.dilation R)).1
    have hzero : ((LinearMap.id : Module.End R (AffineLine R)) +
        rightMul (affineLineChuMul R) (AffineLine.dilation R)) (AffineLine.dilation R) =
      ((LinearMap.id : Module.End R (AffineLine R)) +
        rightMul (affineLineChuMul R) (AffineLine.dilation R)) 0 := by ext <;> simp
    exact (one_ne_zero : (1 : R) ≠ 0) (by
      simpa [AffineLine.fst_dilation] using congrArg Prod.fst (hinj hzero))
  · have hR : rightMul (affineLineChuMul R) (AffineLine.dilation R) = -LinearMap.id := by
      ext <;> simp
    have h0 := htr (AffineLine.dilation R)
    rw [hR, map_neg, LinearMap.trace_id] at h0
    have hrank : Module.finrank R (AffineLine R) = 2 := by
      change Module.finrank R (R × R) = 2; rw [Module.finrank_prod, Module.finrank_self]
    rw [hrank, Nat.cast_ofNat, neg_eq_zero] at h0; exact h2 h0

/-- Positive and negative witnesses on `(translationIdeal R) × (translationIdeal R)` and `R × R`:
a symplectic abelian Lie algebra that is not Frobenius, together with positive completeness and
LSA subalgebra/ideal/morphism witnesses for `stdAbelianSympLSAMul R`. -/
theorem symplecticLieAlgebra_witness_abelian_prod [Nontrivial R] :
    (∃ ω : LinearMap.BilinForm R (AffineLine.translationIdeal R × AffineLine.translationIdeal R),
        IsLieAbelian (AffineLine.translationIdeal R × AffineLine.translationIdeal R) ∧
          IsSymplecticLieAlgebra
            (LieAlgebra.lieBracket R
              (AffineLine.translationIdeal R × AffineLine.translationIdeal R)) ω ∧
          ¬ ω.IsLieTwoCoboundary ∧ ¬ ω.IsFrobeniusLieForm) ∧
      IsTraceCompleteLSA (stdAbelianSympLSAMul R) ∧
      IsRightTranslationCompleteLSA (stdAbelianSympLSAMul R) ∧
      IsLSASubalgebra (stdAbelianSympLSAMul R) (mulSpan (stdAbelianSympLSAMul R)) ∧
      IsLSAIdeal (stdAbelianSympLSAMul R) ⊤ (mulSpan (stdAbelianSympLSAMul R)) ∧
      IsTrivialLSAOn (stdAbelianSympLSAMul R) (mulSpan (stdAbelianSympLSAMul R)) ∧
      ¬ IsTrivialLSAOn (stdAbelianSympLSAMul R) ⊤ ∧
      IsLSAMorphism (stdAbelianSympLSAMul R) (stdAbelianSympLSAMul R) LinearMap.id ∧
      ¬ IsLSAMorphism (stdAbelianSympLSAMul R) (0 : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R))
          LinearMap.id := by
  have hnilp : ∀ x : R × R, IsNilpotent (rightMul (stdAbelianSympLSAMul R) x) := fun x ↦
    ⟨2, by ext <;> simp [pow_two]⟩
  have htr : IsTraceCompleteLSA (stdAbelianSympLSAMul R) := fun x ↦ by
    have hsmul : rightMul (stdAbelianSympLSAMul R) x =
        (x.2 • LinearMap.snd R R R).smulRight ((1 : R), (0 : R)) := by ext <;> simp [mul_comm]
    rw [hsmul, LinearMap.trace_smulRight]; simp
  have hspan_ideal : IsLSAIdeal (stdAbelianSympLSAMul R) ⊤ (mulSpan (stdAbelianSympLSAMul R)) :=
    (isLSAIdeal_top_iff_isTwoSidedIdeal _ _).mpr (isTwoSidedIdeal_mulSpan _)
  have hspan_triv : IsTrivialLSAOn (stdAbelianSympLSAMul R) (mulSpan (stdAbelianSympLSAMul R)) := by
    intro a ha b _
    have hle : mulSpan (stdAbelianSympLSAMul R) ≤ LinearMap.ker (LinearMap.snd R R R) :=
      (mulSpan_le_iff _).mpr fun _ _ ↦ by simp
    have ha2 : a.2 = 0 := LinearMap.mem_ker.mp (hle ha)
    ext <;> simp [ha2]
  refine ⟨?_, htr, isRightTranslationCompleteLSA_of_forall_isNilpotent_rightMul hnilp,
    hspan_ideal.isLSASubalgebra, hspan_ideal, hspan_triv, ?_, isLSAMorphism_id _, ?_⟩
  · let T := AffineLine.translationIdeal R
    let eT : T ≃ₗ[R] R :=
      { toFun := fun t ↦ t.val.2
        invFun := fun r ↦ ⟨(0, r), AffineLine.mem_translationIdeal.mpr rfl⟩
        left_inv := fun t ↦ Subtype.ext (Prod.ext
            (AffineLine.mem_translationIdeal.mp t.property).symm rfl)
        right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let e : (T × T) ≃ₗ[R] (R × R) := eT.prodCongr eT
    let ω : LinearMap.BilinForm R (T × T) :=
      (stdSymplecticForm R).compl₁₂ e.toLinearMap e.toLinearMap
    have hab : IsLieAbelian (T × T) := ⟨fun x y ↦ Prod.ext
      (Subtype.ext (Prod.ext rfl (by
        simp [AffineLine.mem_translationIdeal.mp x.1.property,
          AffineLine.mem_translationIdeal.mp y.1.property])))
      (Subtype.ext (Prod.ext rfl (by
        simp [AffineLine.mem_translationIdeal.mp x.2.property,
          AffineLine.mem_translationIdeal.mp y.2.property])))⟩
    have : Nontrivial (T × T) := e.symm.injective.nontrivial
    have hnd : ω.Nondegenerate :=
      ⟨fun x hx ↦ e.injective ((nondegenerate_stdSymplecticForm R).1 (e x) fun w ↦ by
          simpa [ω] using hx (e.symm w)),
       fun y hy ↦ e.injective ((nondegenerate_stdSymplecticForm R).2 (e y) fun w ↦ by
          simpa [ω] using hy (e.symm w))⟩
    refine ⟨ω, hab, (isSymplecticLieAlgebra_lieBracket_iff ω).mpr
      ⟨fun x ↦ isAlt_stdSymplecticForm R (e x), hnd,
        BilinForm.isLieTwoCocycle_iff.mpr fun _ _ _ ↦ by simp [LieModule.IsTrivial.trivial]⟩,
      fun ⟨α, hα⟩ ↦ ?_, BilinForm.not_isFrobeniusLieForm_of_isLieAbelian ω⟩
    rw [BilinForm.lieTwoCoboundary_eq_zero_of_isLieAbelian] at hα
    have h1 : ω (e.symm (1, 0)) (e.symm (0, 1)) = 0 := by rw [hα]; rfl
    simp [ω] at h1
  · exact fun htop ↦ (one_ne_zero : (1 : R) ≠ 0) (by
      simpa using congrArg Prod.fst (htop (0, 1) Submodule.mem_top (0, 1) Submodule.mem_top))
  · exact fun hm ↦ (one_ne_zero : (1 : R) ≠ 0) (by simpa using congrArg Prod.fst (hm (0, 1) (0, 1)))
end Witnesses
end LinearMap
