module

public import PaperLib.Algebra.Lie.NambuPoisson.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# Constructions, Jacobian Brackets, and Witnesses for Nambu--Poisson Algebras

Concrete algebraic constructions and structural witnesses for Filippov $3$-Lie and Nambu--Poisson
(Poisson $(2\text{-}3)$) algebras over general commutative semirings, commutative rings, and fields:

1. **Direct products**: componentwise `PaperLib.Prod.instIsNambuPoissonAlgebra` on `P₁ × P₂`,
   coordinate projections `PaperLib.NambuPoissonHom.fst` and `PaperLib.NambuPoissonHom.snd`,
   universal product pairing `PaperLib.NambuPoissonHom.prod`, coordinate inclusions
   `PaperLib.NambuPoissonHom.inl` and `PaperLib.NambuPoissonHom.inr`, and decompositions of centers
   and derived ideals.
2. **Commuting-derivation Jacobian brackets**: the $3 \times 3$ Jacobian determinant bracket
   `PaperLib.Derivation.nambuBracket` associated with pairwise commuting derivations
   (`PaperLib.Derivation.IsPairwiseCommuting3`), characteristic-free Filippov fundamental identity
   and ternary Leibniz rule on `PaperLib.NambuJacobian`, and the polynomial specialization
   `PaperLib.MvPolyNambu3 R` on `MvPolynomial (Fin 3) R` with `⁅X₀, X₁, X₂⁆ = 1`.
3. **Square-zero determinant algebra and infinite-dimensional central-codimension-$3$ witness**:
   the unital square-zero determinant algebra `PaperLib.SqZeroDetNambu R` on
   `TrivSqZeroExt R (Fin 4 → R)` with `⁅e₀, e₁, e₂⁆ = e₃`, abelian Nambu--Poisson wrapper
   `PaperLib.AbelianNambu P`, and the characteristic-free infinite-dimensional non-abelian witness
   `PaperLib.InfCodimThreeNambu F` over any field `F` whose center has exact codimension `3`.

## Main definitions

* `PaperLib.Prod.instIsNambuPoissonAlgebra`, `PaperLib.NambuPoissonHom.fst`,
  `PaperLib.NambuPoissonHom.snd`, `PaperLib.NambuPoissonHom.prod`, `PaperLib.NambuPoissonHom.inl`,
  `PaperLib.NambuPoissonHom.inr`: direct products of Nambu--Poisson algebras and their canonical
  structural morphisms.
* `PaperLib.Derivation.nambuBracket`, `PaperLib.Derivation.IsPairwiseCommuting3`,
  `PaperLib.NambuJacobian`, `PaperLib.MvPolyNambu3`: commuting-derivation $3 \times 3$ Jacobian
  Nambu--Poisson brackets and the polynomial algebra `R[X₀, X₁, X₂]`.
* `PaperLib.SqZeroDetNambu`, `PaperLib.SqZeroDetNambu.det3`, `PaperLib.SqZeroDetNambu.basisVec`,
  `PaperLib.SqZeroDetNambu.quotientCenterLinearEquiv`: the unital square-zero determinant algebra
  `R ⊕ R⁴`.
* `PaperLib.AbelianNambu`, `PaperLib.InfCodimThreeNambu`,
  `PaperLib.InfCodimThreeNambu.quotientCenterLinearEquiv`: the abelian wrapper and the
  infinite-dimensional witness `(F ⊕ F⁴) × F[X]` of central codimension `3`.

## Main results

* `PaperLib.NambuPoissonAlgebra.mem_center_prod_iff`,
  `PaperLib.NambuPoissonAlgebra.coe_center_prod`,
  `PaperLib.Lie3Algebra.derivedIdeal_prod_toSubmodule`: center and derived-ideal product
  decompositions.
* `PaperLib.Derivation.nambuBracket_eq_det`, `PaperLib.Derivation.filippov_nambuBracket`,
  `PaperLib.NambuJacobian.instIsNambuPoissonAlgebra`,
  `PaperLib.MvPolynomial.instIsPairwiseCommuting3Pderiv`, `PaperLib.MvPolyNambu3.lie3_X0_X1_X2`,
  `PaperLib.MvPolyNambu3.not_isLie3Abelian`: characteristic-free Jacobian Nambu--Poisson algebra
  structure and non-abelianity of `R[X₀, X₁, X₂]`.
* `PaperLib.SqZeroDetNambu.instIsNambuPoissonAlgebra`,
  `PaperLib.SqZeroDetNambu.lie3_basisVec_0_1_2`, `PaperLib.SqZeroDetNambu.not_isLie3Abelian`,
  `PaperLib.SqZeroDetNambu.mem_center_iff`, `PaperLib.SqZeroDetNambu.derivedIdeal_toSubmodule`:
  structure, center, and derived ideal of `SqZeroDetNambu R`.
* `PaperLib.InfCodimThreeNambu.not_module_finite`, `PaperLib.InfCodimThreeNambu.not_isLie3Abelian`,
  `PaperLib.InfCodimThreeNambu.derivedIdeal_ne_bot`,
  `PaperLib.InfCodimThreeNambu.finite_quotient_center`,
  `PaperLib.InfCodimThreeNambu.finrank_quotient_center`: infinite-dimensionality, non-abelianity,
  and exact central codimension `3` of `InfCodimThreeNambu F`.

## References

* L. Takhtajan, *On foundation of the generalized Nambu mechanics*, Comm. Math. Phys. **160**
  (1994), no. 2, 295--315, doi:10.1007/bf02103278.
* D. V. Alekseevsky and P. Guha, *On decomposability of Nambu-Poisson tensor*, 1996.
* J. DeBellis, C. Sämann, and R. J. Szabo, *Quantized Nambu--Poisson manifolds and $n$-Lie
  algebras*, J. Math. Phys. (2010), doi:10.1063/1.3503773.
* C. Laurent-Gengoux, A. Pichereau, and P. Vanhaecke, *Poisson Structures*, Springer, Berlin
  Heidelberg, 2013, ISBN 9783642310898, doi:10.1007/978-3-642-31090-4.
* P. Ye. Minaiev, O. O. Pypka, I. V. Shyshenko, *On some relationships between the center and
  the derived subalgebra in Poisson (2-3)-algebras*, arXiv:2404.17741 (2024) (source licensed
  under CC BY 4.0).
-/

public section

namespace PaperLib

open scoped TernaryBracket IsNambuPoissonAlgebra

/-! ### 1. Direct Products of Nambu--Poisson Algebras -/

/-- Direct product of two Nambu--Poisson algebras over a commutative semiring `R`, equipped with
componentwise multiplication and componentwise ternary bracket. -/
instance Prod.instIsNambuPoissonAlgebra {R P₁ P₂ : Type*} [CommSemiring R]
    [NonUnitalCommRing P₁] [Module R P₁] [TernaryBracket P₁] [IsNambuPoissonAlgebra R P₁]
    [NonUnitalCommRing P₂] [Module R P₂] [TernaryBracket P₂] [IsNambuPoissonAlgebra R P₂] :
    IsNambuPoissonAlgebra R (P₁ × P₂) where
  isScalarTower := ⟨fun r x y ↦ Prod.ext (smul_assoc r x.1 y.1) (smul_assoc r x.2 y.2)⟩
  smulCommClass := ⟨fun r x y ↦ Prod.ext (smul_comm r x.1 y.1) (smul_comm r x.2 y.2)⟩
  leibniz_lie3 a₁ a₂ b c :=
    Prod.ext (leibniz_lie3 (R := R) a₁.1 a₂.1 b.1 c.1) (leibniz_lie3 (R := R) a₁.2 a₂.2 b.2 c.2)

namespace NambuPoissonHom
section ProdProjections
variable (R P₁ P₂ : Type*) [CommSemiring R]
  [NonUnitalCommRing P₁] [Module R P₁] [TernaryBracket P₁]
  [NonUnitalCommRing P₂] [Module R P₂] [TernaryBracket P₂]

/-- First coordinate projection `P₁ × P₂ → P₁` bundled as a `NambuPoissonHom`. -/
@[expose] def fst : NambuPoissonHom R (P₁ × P₂) P₁ :=
  ⟨NonUnitalAlgHom.fst R P₁ P₂, fun a b c ↦ Prod.fst_lie3 a b c⟩

/-- Definitional unfolding of `NambuPoissonHom.fst`. -/
theorem fst_def (x : P₁ × P₂) : fst R P₁ P₂ x = x.1 := rfl

/-- Second coordinate projection `P₁ × P₂ → P₂` bundled as a `NambuPoissonHom`. -/
@[expose] def snd : NambuPoissonHom R (P₁ × P₂) P₂ :=
  ⟨NonUnitalAlgHom.snd R P₁ P₂, fun a b c ↦ Prod.snd_lie3 a b c⟩

/-- Definitional unfolding of `NambuPoissonHom.snd`. -/
theorem snd_def (x : P₁ × P₂) : snd R P₁ P₂ x = x.2 := rfl
end ProdProjections

section ProdAPI
variable {R P P₁ P₂ : Type*} [CommSemiring R]
  [NonUnitalCommRing P] [Module R P] [TernaryBracket P]
  [NonUnitalCommRing P₁] [Module R P₁] [TernaryBracket P₁]
  [NonUnitalCommRing P₂] [Module R P₂] [TernaryBracket P₂]

@[simp, grind =] theorem fst_apply (x : P₁ × P₂) : fst R P₁ P₂ x = x.1 := rfl

@[simp, grind =] theorem snd_apply (x : P₁ × P₂) : snd R P₁ P₂ x = x.2 := rfl

/-- The first projection `NambuPoissonHom.fst` is surjective. -/
theorem fst_surjective : Function.Surjective (fst R P₁ P₂) := fun x ↦ ⟨(x, 0), rfl⟩

/-- The second projection `NambuPoissonHom.snd` is surjective. -/
theorem snd_surjective : Function.Surjective (snd R P₁ P₂) := fun y ↦ ⟨(0, y), rfl⟩

/-- Universal product pairing `P → P₁ × P₂` of two `NambuPoissonHom`s with common domain. -/
@[expose] def prod (f : NambuPoissonHom R P P₁) (g : NambuPoissonHom R P P₂) :
    NambuPoissonHom R P (P₁ × P₂) where
  toNonUnitalAlgHom := f.toNonUnitalAlgHom.prod g.toNonUnitalAlgHom
  map_lie3' a b c := Prod.ext (f.map_lie3 a b c) (g.map_lie3 a b c)

/-- Definitional unfolding of `NambuPoissonHom.prod`. -/
theorem prod_def (f : NambuPoissonHom R P P₁) (g : NambuPoissonHom R P P₂) (x : P) :
    f.prod g x = (f x, g x) := rfl

@[simp, grind =] theorem prod_apply (f : NambuPoissonHom R P P₁) (g : NambuPoissonHom R P P₂)
    (x : P) : f.prod g x = (f x, g x) := rfl

@[simp] theorem fst_comp_prod (f : NambuPoissonHom R P P₁) (g : NambuPoissonHom R P P₂) :
    (fst R P₁ P₂).comp (f.prod g) = f :=
  ext fun x ↦ by simp only [comp_apply, fst_apply, prod_apply]

@[simp] theorem snd_comp_prod (f : NambuPoissonHom R P P₁) (g : NambuPoissonHom R P P₂) :
    (snd R P₁ P₂).comp (f.prod g) = g :=
  ext fun x ↦ by simp only [comp_apply, snd_apply, prod_apply]

/-- Uniqueness in the categorical product universal property of `P₁ × P₂`. -/
theorem prod_unique {f : NambuPoissonHom R P P₁} {g : NambuPoissonHom R P P₂}
    {h : NambuPoissonHom R P (P₁ × P₂)} (hf : (fst R P₁ P₂).comp h = f)
    (hg : (snd R P₁ P₂).comp h = g) : h = f.prod g :=
  ext fun x ↦ Prod.ext (DFunLike.congr_fun hf x) (DFunLike.congr_fun hg x)
end ProdAPI

section ProdInclusions
variable (R P₁ P₂ : Type*) [CommSemiring R]
  [NonUnitalCommRing P₁] [Module R P₁] [TernaryBracket P₁]
  [NonUnitalCommRing P₂] [Module R P₂] [TernaryBracket P₂]

/-- Left coordinate inclusion `x₁ ↦ (x₁, 0)` into `P₁ × P₂` as a `NambuPoissonHom`. -/
@[expose] def inl [IsLie3Ring P₂] : NambuPoissonHom R P₁ (P₁ × P₂) :=
  (id : NambuPoissonHom R P₁ P₁).prod 0

/-- Definitional unfolding of `NambuPoissonHom.inl`. -/
theorem inl_def [IsLie3Ring P₂] (x : P₁) : inl R P₁ P₂ x = (x, 0) := by
  simp only [inl, prod_apply, id_apply, zero_apply]

/-- Right coordinate inclusion `x₂ ↦ (0, x₂)` into `P₁ × P₂` as a `NambuPoissonHom`. -/
@[expose] def inr [IsLie3Ring P₁] : NambuPoissonHom R P₂ (P₁ × P₂) :=
  (0 : NambuPoissonHom R P₂ P₁).prod id

/-- Definitional unfolding of `NambuPoissonHom.inr`. -/
theorem inr_def [IsLie3Ring P₁] (y : P₂) : inr R P₁ P₂ y = (0, y) := by
  simp only [inr, prod_apply, id_apply, zero_apply]
end ProdInclusions

section ProdInclusionLemmas
variable {R P₁ P₂ : Type*} [CommSemiring R]
  [NonUnitalCommRing P₁] [Module R P₁] [TernaryBracket P₁]
  [NonUnitalCommRing P₂] [Module R P₂] [TernaryBracket P₂]

@[simp, grind =] theorem inl_apply [IsLie3Ring P₂] (x : P₁) : inl R P₁ P₂ x = (x, 0) :=
  inl_def R P₁ P₂ x

@[simp, grind =] theorem inr_apply [IsLie3Ring P₁] (y : P₂) : inr R P₁ P₂ y = (0, y) :=
  inr_def R P₁ P₂ y

/-- The left coordinate inclusion `NambuPoissonHom.inl` is injective. -/
theorem inl_injective [IsLie3Ring P₂] : Function.Injective (inl R P₁ P₂) :=
  fun _ _ h ↦ (Prod.mk.inj h).1

/-- The right coordinate inclusion `NambuPoissonHom.inr` is injective. -/
theorem inr_injective [IsLie3Ring P₁] : Function.Injective (inr R P₁ P₂) :=
  fun _ _ h ↦ (Prod.mk.inj h).2

/-- The range of `NambuPoissonHom.inl` equals the kernel ideal of `NambuPoissonHom.snd`. -/
theorem range_inl_eq_ker_snd [IsLie3Ring P₂] :
    (inl R P₁ P₂).range = (snd R P₁ P₂).ker.toNambuPoissonSubalgebra := by
  ext x; simp only [mem_range, inl_apply, NambuPoissonIdeal.mem_toNambuPoissonSubalgebra, mem_ker,
    snd_apply]
  exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ rfl, fun hx ↦ ⟨x.1, Prod.ext rfl hx.symm⟩⟩

/-- The range of `NambuPoissonHom.inr` equals the kernel ideal of `NambuPoissonHom.fst`. -/
theorem range_inr_eq_ker_fst [IsLie3Ring P₁] :
    (inr R P₁ P₂).range = (fst R P₁ P₂).ker.toNambuPoissonSubalgebra := by
  ext x; simp only [mem_range, inr_apply, NambuPoissonIdeal.mem_toNambuPoissonSubalgebra, mem_ker,
    fst_apply]
  exact ⟨fun ⟨b, hb⟩ ↦ hb ▸ rfl, fun hx ↦ ⟨x.2, Prod.ext hx.symm rfl⟩⟩
end ProdInclusionLemmas
end NambuPoissonHom

namespace Lie3Algebra
section ProdCenter
variable {R L₁ L₂ : Type*} [CommSemiring R]
  [AddCommGroup L₁] [Module R L₁] [TernaryBracket L₁] [IsLie3Algebra R L₁]
  [AddCommGroup L₂] [Module R L₂] [TernaryBracket L₂] [IsLie3Algebra R L₂]

/-- An element of `L₁ × L₂` lies in `Lie3Algebra.center R (L₁ × L₂)` if and only if both
coordinates lie in the respective centers. -/
@[simp high, grind =] theorem mem_center_prod_iff {x : L₁ × L₂} :
    x ∈ center R (L₁ × L₂) ↔ x.1 ∈ center R L₁ ∧ x.2 ∈ center R L₂ := by
  simp only [mem_center_iff, Prod.ext_iff, Prod.fst_lie3, Prod.snd_lie3, Prod.fst_zero,
    Prod.snd_zero]
  exact ⟨fun h ↦ ⟨fun b₁ c₁ ↦ (h (b₁, 0) (c₁, 0)).1, fun b₂ c₂ ↦ (h (0, b₂) (0, c₂)).2⟩,
    fun ⟨h₁, h₂⟩ b c ↦ ⟨h₁ b.1 c.1, h₂ b.2 c.2⟩⟩

/-- Set-level decomposition `center R (L₁ × L₂) = center R L₁ ×ˢ center R L₂`. -/
theorem coe_center_prod :
    (center R (L₁ × L₂) : Set (L₁ × L₂)) = (center R L₁ : Set L₁) ×ˢ (center R L₂ : Set L₂) := by
  ext x; exact mem_center_prod_iff

/-- Submodule-level decomposition of `Lie3Algebra.center` on `L₁ × L₂`. -/
theorem center_prod_toSubmodule :
    (center R (L₁ × L₂)).toSubmodule = (center R L₁).toSubmodule.prod (center R L₂).toSubmodule :=
  Submodule.ext fun _ ↦ mem_center_prod_iff
end ProdCenter

/-- Submodule-level product decomposition `[L₁ × L₂, L₁ × L₂, L₁ × L₂] = [L₁, L₁, L₁] ×
[L₂, L₂, L₂]` of the derived ideal of a direct product of $3$-Lie rings. -/
theorem derivedIdeal_prod_toSubmodule {R L₁ L₂ : Type*} [CommRing R]
    [AddCommGroup L₁] [Module R L₁] [TernaryBracket L₁] [IsLie3Ring L₁]
    [AddCommGroup L₂] [Module R L₂] [TernaryBracket L₂] [IsLie3Ring L₂] :
    (derivedIdeal R (L₁ × L₂)).toSubmodule =
      (derivedIdeal R L₁).toSubmodule.prod (derivedIdeal R L₂).toSubmodule := by
  apply le_antisymm
  · rw [derivedIdeal_toSubmodule, bracketSubmodule_le]
    intro a _ b _ c _; exact ⟨lie3_mem_derivedIdeal a.1 b.1 c.1, lie3_mem_derivedIdeal a.2 b.2 c.2⟩
  · rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
    have hleft : (derivedIdeal R L₁).toSubmodule ≤
        (derivedIdeal R (L₁ × L₂)).toSubmodule.comap (LinearMap.inl R L₁ L₂) := by
      rw [derivedIdeal_toSubmodule, bracketSubmodule_le]; intro a₁ _ b₁ _ c₁ _
      change (⁅a₁, b₁, c₁⁆, (0 : L₂)) ∈ (derivedIdeal R (L₁ × L₂)).toSubmodule
      rw [← zero_lie3 (0 : L₂) 0, ← Prod.mk_lie3]
      exact lie3_mem_derivedIdeal (a₁, 0) (b₁, 0) (c₁, 0)
    have hright : (derivedIdeal R L₂).toSubmodule ≤
        (derivedIdeal R (L₁ × L₂)).toSubmodule.comap (LinearMap.inr R L₁ L₂) := by
      rw [derivedIdeal_toSubmodule, bracketSubmodule_le]; intro a₂ _ b₂ _ c₂ _
      change ((0 : L₁), ⁅a₂, b₂, c₂⁆) ∈ (derivedIdeal R (L₁ × L₂)).toSubmodule
      rw [← zero_lie3 (0 : L₁) 0, ← Prod.mk_lie3]
      exact lie3_mem_derivedIdeal (0, a₂) (0, b₂) (0, c₂)
    have hx₁' : (x₁, (0 : L₂)) ∈ (derivedIdeal R (L₁ × L₂)).toSubmodule := hleft hx₁
    have hx₂' : ((0 : L₁), x₂) ∈ (derivedIdeal R (L₁ × L₂)).toSubmodule := hright hx₂
    simpa only [Prod.mk_add_mk, add_zero, zero_add] using add_mem hx₁' hx₂'
end Lie3Algebra

namespace NambuPoissonAlgebra
section ProdCenter
variable {R P₁ P₂ : Type*} [CommSemiring R]
  [NonUnitalCommRing P₁] [Module R P₁] [TernaryBracket P₁] [IsNambuPoissonAlgebra R P₁]
  [NonUnitalCommRing P₂] [Module R P₂] [TernaryBracket P₂] [IsNambuPoissonAlgebra R P₂]

/-- An element of `P₁ × P₂` belongs to `NambuPoissonAlgebra.center R (P₁ × P₂)` if and only if
its first and second coordinates belong to `center R P₁` and `center R P₂`. -/
@[simp high, grind =] theorem mem_center_prod_iff {x : P₁ × P₂} :
    x ∈ center R (P₁ × P₂) ↔ x.1 ∈ center R P₁ ∧ x.2 ∈ center R P₂ := by
  have h1 : x ∈ center R (P₁ × P₂) ↔ x ∈ Lie3Algebra.center R (P₁ × P₂) :=
    mem_center_iff.trans Lie3Algebra.mem_center_iff.symm
  have h2 : x.1 ∈ center R P₁ ↔ x.1 ∈ Lie3Algebra.center R P₁ :=
    mem_center_iff.trans Lie3Algebra.mem_center_iff.symm
  have h3 : x.2 ∈ center R P₂ ↔ x.2 ∈ Lie3Algebra.center R P₂ :=
    mem_center_iff.trans Lie3Algebra.mem_center_iff.symm
  exact h1.trans (Lie3Algebra.mem_center_prod_iff.trans (and_congr h2.symm h3.symm))

/-- Set-level product decomposition `center R (P₁ × P₂) = center R P₁ ×ˢ center R P₂`. -/
theorem coe_center_prod :
    (center R (P₁ × P₂) : Set (P₁ × P₂)) = (center R P₁ : Set P₁) ×ˢ (center R P₂ : Set P₂) := by
  ext x; exact mem_center_prod_iff

/-- Submodule-level product decomposition of `NambuPoissonAlgebra.center` on `P₁ × P₂`. -/
theorem center_prod_toSubmodule :
    (center R (P₁ × P₂)).toSubmodule =
      (center R P₁).toSubmodule.prod (center R P₂).toSubmodule := by
  simp only [center_toSubmodule]
  exact Lie3Algebra.center_prod_toSubmodule
end ProdCenter
end NambuPoissonAlgebra

/-! ### 2. Commuting-Derivation Jacobian Nambu--Poisson Brackets -/

namespace Derivation
/-- The $3 \times 3$ Jacobian determinant Nambu--Poisson bracket on a commutative `R`-algebra `P`
associated with three derivations `D₁, D₂, D₃ : _root_.Derivation R P P`. -/
@[expose] def nambuBracket {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]
    (D₁ D₂ D₃ : _root_.Derivation R P P) (f g h : P) : P :=
  D₁ f * (D₂ g * D₃ h - D₃ g * D₂ h) - D₂ f * (D₁ g * D₃ h - D₃ g * D₁ h) +
    D₃ f * (D₁ g * D₂ h - D₂ g * D₁ h)

/-- Definitional unfolding of `Derivation.nambuBracket`. -/
theorem nambuBracket_def {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]
    (D₁ D₂ D₃ : _root_.Derivation R P P) (f g h : P) :
    nambuBracket D₁ D₂ D₃ f g h =
      D₁ f * (D₂ g * D₃ h - D₃ g * D₂ h) - D₂ f * (D₁ g * D₃ h - D₃ g * D₁ h) +
        D₃ f * (D₁ g * D₂ h - D₂ g * D₁ h) := rfl

/-- Identification of `Derivation.nambuBracket (D 0) (D 1) (D 2) (f 0) (f 1) (f 2)` with the
$3 \times 3$ Jacobian determinant `Matrix.det (Matrix.of fun i j ↦ D i (f j))`. -/
theorem nambuBracket_eq_det {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]
    (D : Fin 3 → _root_.Derivation R P P) (f : Fin 3 → P) :
    nambuBracket (D 0) (D 1) (D 2) (f 0) (f 1) (f 2) =
      Matrix.det (Matrix.of fun i j : Fin 3 ↦ D i (f j)) := by
  rw [Matrix.det_fin_three, nambuBracket_def]; simp only [Matrix.of_apply]; ring

/-- Predicate asserting that three `R`-derivations `D₁, D₂, D₃ : _root_.Derivation R P P` commute
pairwise under composition. -/
class IsPairwiseCommuting3 {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]
    (D₁ D₂ D₃ : _root_.Derivation R P P) : Prop where
  /-- Commutation of `D₁` and `D₂`. -/
  comm₁₂ : ∀ x : P, D₁ (D₂ x) = D₂ (D₁ x)
  /-- Commutation of `D₁` and `D₃`. -/
  comm₁₃ : ∀ x : P, D₁ (D₃ x) = D₃ (D₁ x)
  /-- Commutation of `D₂` and `D₃`. -/
  comm₂₃ : ∀ x : P, D₂ (D₃ x) = D₃ (D₂ x)

/-- Propositional unfolding equality for `Derivation.IsPairwiseCommuting3`. -/
theorem isPairwiseCommuting3_def {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]
    (D₁ D₂ D₃ : _root_.Derivation R P P) :
    IsPairwiseCommuting3 D₁ D₂ D₃ =
      ((∀ x : P, D₁ (D₂ x) = D₂ (D₁ x)) ∧ (∀ x : P, D₁ (D₃ x) = D₃ (D₁ x)) ∧
       (∀ x : P, D₂ (D₃ x) = D₃ (D₂ x))) :=
  propext ⟨fun h ↦ ⟨h.comm₁₂, h.comm₁₃, h.comm₂₃⟩, fun ⟨h₁₂, h₁₃, h₂₃⟩ ↦ ⟨h₁₂, h₁₃, h₂₃⟩⟩

@[grind =] theorem isPairwiseCommuting3_iff {R P : Type*} [CommRing R] [CommRing P]
    [Algebra R P] {D₁ D₂ D₃ : _root_.Derivation R P P} :
    IsPairwiseCommuting3 D₁ D₂ D₃ ↔
      (∀ x : P, D₁ (D₂ x) = D₂ (D₁ x)) ∧ (∀ x : P, D₁ (D₃ x) = D₃ (D₁ x)) ∧
      (∀ x : P, D₂ (D₃ x) = D₃ (D₂ x)) :=
  ⟨fun h ↦ ⟨h.comm₁₂, h.comm₁₃, h.comm₂₃⟩, fun ⟨h₁₂, h₁₃, h₂₃⟩ ↦ ⟨h₁₂, h₁₃, h₂₃⟩⟩

/-- Characteristic-free Filippov fundamental identity for `Derivation.nambuBracket` of three
pairwise commuting derivations. -/
theorem filippov_nambuBracket {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]
    (D₁ D₂ D₃ : _root_.Derivation R P P) [hcomm : IsPairwiseCommuting3 D₁ D₂ D₃]
    (a₁ a₂ a₃ b c : P) :
    nambuBracket D₁ D₂ D₃ (nambuBracket D₁ D₂ D₃ a₁ a₂ a₃) b c =
      nambuBracket D₁ D₂ D₃ (nambuBracket D₁ D₂ D₃ a₁ b c) a₂ a₃ +
        nambuBracket D₁ D₂ D₃ a₁ (nambuBracket D₁ D₂ D₃ a₂ b c) a₃ +
        nambuBracket D₁ D₂ D₃ a₁ a₂ (nambuBracket D₁ D₂ D₃ a₃ b c) := by
  have h12 : ∀ x : P, D₂ (D₁ x) = D₁ (D₂ x) := fun x ↦ (hcomm.comm₁₂ x).symm
  have h13 : ∀ x : P, D₃ (D₁ x) = D₁ (D₃ x) := fun x ↦ (hcomm.comm₁₃ x).symm
  have h23 : ∀ x : P, D₃ (D₂ x) = D₂ (D₃ x) := fun x ↦ (hcomm.comm₂₃ x).symm
  simp only [nambuBracket_def, map_add, map_sub, _root_.Derivation.leibniz, smul_eq_mul,
    h12, h13, h23]
  ring
end Derivation

/-- Nominal carrier equipping a commutative `R`-algebra `P` with the $3 \times 3$ Jacobian ternary
bracket `Derivation.nambuBracket D₁ D₂ D₃` induced by `D₁, D₂, D₃ : _root_.Derivation R P P`. -/
@[expose] def NambuJacobian {R P : Type*} [CommRing R] [CommRing P] [Algebra R P] :
    _root_.Derivation R P P → _root_.Derivation R P P → _root_.Derivation R P P → Type _ :=
  fun _ _ _ ↦ P

namespace NambuJacobian
section RingInstances
variable {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]
  {D₁ D₂ D₃ : _root_.Derivation R P P}

/-- Commutative ring structure on `NambuJacobian D₁ D₂ D₃` inherited from `P`. -/
instance instCommRing : CommRing (NambuJacobian D₁ D₂ D₃) :=
  inferInstanceAs (CommRing P)

/-- `NambuJacobian D₁ D₂ D₃` is inhabited by `0`. -/
instance instInhabited : Inhabited (NambuJacobian D₁ D₂ D₃) := ⟨0⟩

/-- `Nontrivial` transfer to `NambuJacobian D₁ D₂ D₃`. -/
instance instNontrivial [Nontrivial P] : Nontrivial (NambuJacobian D₁ D₂ D₃) :=
  inferInstanceAs (Nontrivial P)

/-- `R`-algebra structure on `NambuJacobian D₁ D₂ D₃` inherited from `P`. -/
instance instAlgebra : Algebra R (NambuJacobian D₁ D₂ D₃) :=
  inferInstanceAs (Algebra R P)
end RingInstances

/-- Canonical `R`-algebra equivalence between `P` and `NambuJacobian D₁ D₂ D₃`. -/
@[expose] def algEquiv {R P : Type*} [CommRing R] [CommRing P] [Algebra R P] :
    ∀ D₁ D₂ D₃ : _root_.Derivation R P P, P ≃ₐ[R] NambuJacobian D₁ D₂ D₃ :=
  fun _ _ _ ↦ AlgEquiv.refl

section ValAPI
variable {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]
  {D₁ D₂ D₃ : _root_.Derivation R P P}

/-- Embeds an element of `P` into `NambuJacobian D₁ D₂ D₃`. -/
@[expose] def ofVal (x : P) : NambuJacobian D₁ D₂ D₃ := x

/-- Extracts the underlying element of `P` from `NambuJacobian D₁ D₂ D₃`. -/
@[expose] def toVal (x : NambuJacobian D₁ D₂ D₃) : P := x

@[simp, grind =] theorem toVal_ofVal (x : P) :
    toVal (ofVal x : NambuJacobian D₁ D₂ D₃) = x := rfl

@[simp, grind =] theorem ofVal_toVal (x : NambuJacobian D₁ D₂ D₃) : ofVal (toVal x) = x := rfl

@[simp] theorem algEquiv_apply (x : P) : algEquiv D₁ D₂ D₃ x = ofVal x := rfl

@[simp] theorem algEquiv_symm_apply (x : NambuJacobian D₁ D₂ D₃) :
    (algEquiv D₁ D₂ D₃).symm x = toVal x := rfl

@[ext] theorem ext {x y : NambuJacobian D₁ D₂ D₃} (h : toVal x = toVal y) : x = y := h

@[simp] theorem ofVal_zero : (ofVal (0 : P) : NambuJacobian D₁ D₂ D₃) = 0 := rfl

@[simp] theorem ofVal_one : (ofVal (1 : P) : NambuJacobian D₁ D₂ D₃) = 1 := rfl

@[simp] theorem ofVal_add (x y : P) :
    (ofVal (x + y) : NambuJacobian D₁ D₂ D₃) = ofVal x + ofVal y := rfl

@[simp] theorem ofVal_mul (x y : P) :
    (ofVal (x * y) : NambuJacobian D₁ D₂ D₃) = ofVal x * ofVal y := rfl

@[simp] theorem ofVal_smul (r : R) (x : P) :
    (ofVal (r • x) : NambuJacobian D₁ D₂ D₃) = r • ofVal x := rfl

@[simp] theorem toVal_zero : toVal (0 : NambuJacobian D₁ D₂ D₃) = 0 := rfl

@[simp] theorem toVal_one : toVal (1 : NambuJacobian D₁ D₂ D₃) = 1 := rfl

@[simp] theorem toVal_add (x y : NambuJacobian D₁ D₂ D₃) : toVal (x + y) = toVal x + toVal y := rfl

@[simp] theorem toVal_mul (x y : NambuJacobian D₁ D₂ D₃) : toVal (x * y) = toVal x * toVal y := rfl

@[simp] theorem toVal_smul (r : R) (x : NambuJacobian D₁ D₂ D₃) : toVal (r • x) = r • toVal x := rfl

/-- Jacobian ternary bracket `⁅f, g, h⁆ = Derivation.nambuBracket D₁ D₂ D₃ f g h` on
`NambuJacobian D₁ D₂ D₃`. -/
instance instTernaryBracket : TernaryBracket (NambuJacobian D₁ D₂ D₃) where
  lie3 f g h := ofVal (Derivation.nambuBracket D₁ D₂ D₃ (toVal f) (toVal g) (toVal h))

/-- Definitional unfolding of the ternary bracket on `NambuJacobian D₁ D₂ D₃`. -/
theorem lie3_def (f g h : NambuJacobian D₁ D₂ D₃) :
    ⁅f, g, h⁆ = ofVal (Derivation.nambuBracket D₁ D₂ D₃ (toVal f) (toVal g) (toVal h)) := rfl

@[simp, grind =] theorem toVal_lie3 (f g h : NambuJacobian D₁ D₂ D₃) :
    toVal ⁅f, g, h⁆ = Derivation.nambuBracket D₁ D₂ D₃ (toVal f) (toVal g) (toVal h) := rfl

@[simp, grind =] theorem lie3_ofVal (f g h : P) :
    ⁅(ofVal f : NambuJacobian D₁ D₂ D₃), ofVal g, ofVal h⁆ =
      ofVal (Derivation.nambuBracket D₁ D₂ D₃ f g h) := rfl

/-- Filippov $3$-Lie ring structure on `NambuJacobian D₁ D₂ D₃` for pairwise commuting
derivations `D₁, D₂, D₃`. -/
instance instIsLie3Ring [Derivation.IsPairwiseCommuting3 D₁ D₂ D₃] :
    IsLie3Ring (NambuJacobian D₁ D₂ D₃) where
  add_lie3 _ _ _ _ := ext <| by
    simp only [toVal_lie3, toVal_add, Derivation.nambuBracket_def, map_add]; ring
  lie3_add_mid _ _ _ _ := ext <| by
    simp only [toVal_lie3, toVal_add, Derivation.nambuBracket_def, map_add]; ring
  lie3_add _ _ _ _ := ext <| by
    simp only [toVal_lie3, toVal_add, Derivation.nambuBracket_def, map_add]; ring
  lie3_self_left_mid _ _ := ext <| by
    simp only [toVal_lie3, toVal_zero, Derivation.nambuBracket_def]; ring
  lie3_self_left_right _ _ := ext <| by
    simp only [toVal_lie3, toVal_zero, Derivation.nambuBracket_def]; ring
  lie3_self_mid_right _ _ := ext <| by
    simp only [toVal_lie3, toVal_zero, Derivation.nambuBracket_def]; ring
  filippov_lie3 a₁ a₂ a₃ b c :=
    ext (Derivation.filippov_nambuBracket D₁ D₂ D₃ (toVal a₁) (toVal a₂) (toVal a₃)
      (toVal b) (toVal c))

/-- Filippov $3$-Lie `R`-algebra structure on `NambuJacobian D₁ D₂ D₃` for pairwise commuting
derivations `D₁, D₂, D₃`. -/
instance instIsLie3Algebra [Derivation.IsPairwiseCommuting3 D₁ D₂ D₃] :
    IsLie3Algebra R (NambuJacobian D₁ D₂ D₃) :=
  IsLie3Algebra.of_smul_left fun r a b c ↦ ext <| by
    rw [toVal_lie3, toVal_smul, toVal_smul, toVal_lie3]
    simp only [Derivation.nambuBracket_def, _root_.Derivation.map_smul]
    simp only [Algebra.smul_def]; ring

/-- Unital Nambu--Poisson `R`-algebra structure on `NambuJacobian D₁ D₂ D₃` for pairwise commuting
derivations `D₁, D₂, D₃`. -/
instance instIsNambuPoissonAlgebra [Derivation.IsPairwiseCommuting3 D₁ D₂ D₃] :
    IsNambuPoissonAlgebra R (NambuJacobian D₁ D₂ D₃) where
  leibniz_lie3 _ _ _ _ := ext <| by
    simp only [toVal_lie3, toVal_mul, toVal_add, Derivation.nambuBracket_def,
      _root_.Derivation.leibniz, smul_eq_mul]; ring
end ValAPI
end NambuJacobian

/-- Any three formal partial derivatives `MvPolynomial.pderiv i`, `MvPolynomial.pderiv j`,
`MvPolynomial.pderiv k` on `MvPolynomial σ R` commute pairwise. -/
instance MvPolynomial.instIsPairwiseCommuting3Pderiv {R σ : Type*} [CommRing R] (i j k : σ) :
    Derivation.IsPairwiseCommuting3
      (MvPolynomial.pderiv (R := R) i) (MvPolynomial.pderiv (R := R) j)
      (MvPolynomial.pderiv (R := R) k) where
  comm₁₂ := MvPolynomial.pderiv_comm i j
  comm₁₃ := MvPolynomial.pderiv_comm i k
  comm₂₃ := MvPolynomial.pderiv_comm j k

/-- The unital Nambu--Poisson algebra `R[X₀, X₁, X₂]` equipped with the classical $3 \times 3$
Jacobian bracket `det(∂ᵢ fⱼ)` with respect to `pderiv 0`, `pderiv 1`, `pderiv 2`. -/
noncomputable abbrev MvPolyNambu3 (R : Type*) [CommRing R] : Type _ :=
  NambuJacobian (MvPolynomial.pderiv (R := R) (0 : Fin 3))
    (MvPolynomial.pderiv (R := R) (1 : Fin 3)) (MvPolynomial.pderiv (R := R) (2 : Fin 3))

namespace MvPolyNambu3
open NambuJacobian

/-- The Jacobian Nambu--Poisson bracket of the three coordinate indeterminates `X 0`, `X 1`, `X 2`
in `MvPolyNambu3 R` equals `1`. -/
@[grind =] theorem lie3_X0_X1_X2 {R : Type*} [CommRing R] :
    ⁅(ofVal (MvPolynomial.X 0) : MvPolyNambu3 R),
     ofVal (MvPolynomial.X 1), ofVal (MvPolynomial.X 2)⁆ = 1 := by
  apply NambuJacobian.ext
  rw [toVal_lie3, toVal_one, toVal_ofVal, toVal_ofVal, toVal_ofVal, Derivation.nambuBracket_def]
  simp only [MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0),
    MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0),
    MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1),
    MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1),
    MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2),
    MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2)]; ring

/-- Over any nontrivial commutative ring `R`, the polynomial Jacobian Nambu--Poisson algebra
`MvPolyNambu3 R` is non-abelian. -/
theorem not_isLie3Abelian (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsLie3Abelian (MvPolyNambu3 R) := fun _ ↦
  one_ne_zero ((lie3_X0_X1_X2 (R := R)).symm.trans (lie3_eq_zero_of_abelian _ _ _))
end MvPolyNambu3

/-! ### 3. Square-Zero Determinant Algebra and Central-Codimension-$3$ Witness -/

/-- The unital square-zero determinant Nambu--Poisson algebra `R ⊕ R⁴`, realized on the trivial
square-zero extension `TrivSqZeroExt R (Fin 4 → R)` with ternary bracket concentrated along the
fourth standard basis vector via the $3 \times 3$ determinant of the first three coordinates. -/
@[expose] def SqZeroDetNambu (R : Type*) : Type _ := TrivSqZeroExt R (Fin 4 → R)

namespace SqZeroDetNambu
/-- The $3 \times 3$ determinant of the first three coordinates of `u, v, w : Fin 4 → R`. -/
@[expose] def det3 {R : Type*} [CommRing R] (u v w : Fin 4 → R) : R :=
  u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) + u 2 * (v 0 * w 1 - v 1 * w 0)

/-- Definitional unfolding of `SqZeroDetNambu.det3`. -/
theorem det3_def {R : Type*} [CommRing R] (u v w : Fin 4 → R) :
    det3 u v w = u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) +
      u 2 * (v 0 * w 1 - v 1 * w 0) := rfl

/-- Identification of `SqZeroDetNambu.det3 u v w` with the $3 \times 3$ matrix determinant on the
first three coordinates. -/
theorem det3_eq_det {R : Type*} [CommRing R] (u v w : Fin 4 → R) :
    det3 u v w =
      Matrix.det (Matrix.of fun i : Fin 3 ↦ ![u i.castSucc, v i.castSucc, w i.castSucc]) := by
  rw [Matrix.det_fin_three, det3_def]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Fin.castSucc_zero, Fin.castSucc_one]
  change _ = u 0 * v 1 * w 2 - u 0 * w 1 * v 2 - v 0 * u 1 * w 2 + v 0 * w 1 * u 2 +
    w 0 * u 1 * v 2 - w 0 * v 1 * u 2; ring

section Carrier
variable {R : Type*}

/-- Wraps an element of `TrivSqZeroExt R (Fin 4 → R)` as an element of `SqZeroDetNambu R`. -/
@[expose] def ofTrivial (x : TrivSqZeroExt R (Fin 4 → R)) : SqZeroDetNambu R := x

/-- Unwraps an element of `SqZeroDetNambu R` to `TrivSqZeroExt R (Fin 4 → R)`. -/
@[expose] def toTrivial (x : SqZeroDetNambu R) : TrivSqZeroExt R (Fin 4 → R) := x

/-- Scalar component `x.fst : R` of `x : SqZeroDetNambu R`. -/
@[expose] def fst (x : SqZeroDetNambu R) : R := (toTrivial x).fst

/-- Square-zero vector component `x.snd : Fin 4 → R` of `x : SqZeroDetNambu R`. -/
@[expose] def snd (x : SqZeroDetNambu R) : Fin 4 → R := (toTrivial x).snd

@[ext] theorem ext {x y : SqZeroDetNambu R} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y :=
  TrivSqZeroExt.ext h1 h2

@[simp, grind =] theorem toTrivial_ofTrivial (x : TrivSqZeroExt R (Fin 4 → R)) :
    toTrivial (ofTrivial x) = x := rfl

@[simp, grind =] theorem ofTrivial_toTrivial (x : SqZeroDetNambu R) :
    ofTrivial (toTrivial x) = x := rfl
end Carrier

section RingAndBracket
variable {R : Type*} [CommRing R]

/-- Commutative ring structure on `SqZeroDetNambu R` inherited from `TrivSqZeroExt R (Fin 4 → R)`.
-/
instance instCommRing : CommRing (SqZeroDetNambu R) :=
  inferInstanceAs (CommRing (TrivSqZeroExt R (Fin 4 → R)))

/-- `SqZeroDetNambu R` is inhabited by `0`. -/
instance instInhabited : Inhabited (SqZeroDetNambu R) := ⟨0⟩

/-- `Nontrivial` transfer to `SqZeroDetNambu R`. -/
instance instNontrivial [Nontrivial R] : Nontrivial (SqZeroDetNambu R) :=
  TrivSqZeroExt.instNontrivial_of_left

/-- `R`-algebra structure on `SqZeroDetNambu R` inherited from `TrivSqZeroExt R (Fin 4 → R)`. -/
instance instAlgebra : Algebra R (SqZeroDetNambu R) :=
  inferInstanceAs (Algebra R (TrivSqZeroExt R (Fin 4 → R)))

/-- The `i`-th standard square-zero basis element `eᵢ = (0, Pi.single i 1)` of `SqZeroDetNambu R`.
-/
@[expose] def basisVec (i : Fin 4) : SqZeroDetNambu R :=
  ofTrivial (TrivSqZeroExt.inr (Pi.single i 1))

/-- Definitional unfolding of `SqZeroDetNambu.basisVec`. -/
theorem basisVec_def (i : Fin 4) :
    (basisVec i : SqZeroDetNambu R) = ofTrivial (TrivSqZeroExt.inr (Pi.single i 1)) := rfl

@[simp, grind =] theorem fst_zero : (0 : SqZeroDetNambu R).fst = 0 := rfl

@[simp, grind =] theorem snd_zero : (0 : SqZeroDetNambu R).snd = 0 := rfl

@[simp, grind =] theorem fst_one : (1 : SqZeroDetNambu R).fst = 1 := rfl

@[simp, grind =] theorem snd_one : (1 : SqZeroDetNambu R).snd = 0 := rfl

@[simp, grind =] theorem fst_add (x y : SqZeroDetNambu R) : (x + y).fst = x.fst + y.fst := rfl

@[simp, grind =] theorem snd_add (x y : SqZeroDetNambu R) : (x + y).snd = x.snd + y.snd := rfl

@[simp, grind =] theorem fst_sub (x y : SqZeroDetNambu R) : (x - y).fst = x.fst - y.fst := rfl

@[simp, grind =] theorem snd_sub (x y : SqZeroDetNambu R) : (x - y).snd = x.snd - y.snd := rfl

@[simp, grind =] theorem fst_smul (r : R) (x : SqZeroDetNambu R) : (r • x).fst = r • x.fst := rfl

@[simp, grind =] theorem snd_smul (r : R) (x : SqZeroDetNambu R) : (r • x).snd = r • x.snd := rfl

@[simp, grind =] theorem fst_mul (x y : SqZeroDetNambu R) : (x * y).fst = x.fst * y.fst := rfl

@[simp, grind =] theorem snd_mul (x y : SqZeroDetNambu R) :
    (x * y).snd = x.fst • y.snd + y.fst • x.snd := by
  change (toTrivial x * toTrivial y).snd = _; rw [TrivSqZeroExt.snd_mul, op_smul_eq_smul]; rfl

@[simp, grind =] theorem fst_basisVec (i : Fin 4) : (basisVec i : SqZeroDetNambu R).fst = 0 := rfl

@[simp, grind =] theorem snd_basisVec (i : Fin 4) :
    (basisVec i : SqZeroDetNambu R).snd = Pi.single i 1 := rfl

/-- Any two square-zero basis vectors `basisVec i` and `basisVec j` multiply to `0`. -/
@[simp, grind =] theorem basisVec_mul_basisVec (i j : Fin 4) :
    (basisVec i : SqZeroDetNambu R) * basisVec j = 0 := by ext <;> simp

/-- Ternary bracket `⁅x, y, z⁆ = (0, det3 x.snd y.snd z.snd • e₃)` on `SqZeroDetNambu R`. -/
instance instTernaryBracket : TernaryBracket (SqZeroDetNambu R) where
  lie3 x y z := ofTrivial (TrivSqZeroExt.inr (Pi.single (3 : Fin 4) (det3 x.snd y.snd z.snd)))

/-- Definitional unfolding of the ternary bracket on `SqZeroDetNambu R`. -/
theorem lie3_def (x y z : SqZeroDetNambu R) :
    ⁅x, y, z⁆ =
      ofTrivial (TrivSqZeroExt.inr (Pi.single (3 : Fin 4) (det3 x.snd y.snd z.snd))) := rfl

@[simp, grind =] theorem fst_lie3 (x y z : SqZeroDetNambu R) : ⁅x, y, z⁆.fst = 0 := rfl

@[simp, grind =] theorem snd_lie3 (x y z : SqZeroDetNambu R) :
    ⁅x, y, z⁆.snd = Pi.single (3 : Fin 4) (det3 x.snd y.snd z.snd) := rfl

/-- Every ternary bracket in `SqZeroDetNambu R` equals `det3 x.snd y.snd z.snd • basisVec 3`. -/
theorem lie3_eq_smul_basisVec3 (x y z : SqZeroDetNambu R) :
    ⁅x, y, z⁆ = det3 x.snd y.snd z.snd • basisVec 3 := by ext k <;> simp [Pi.single_apply]

private lemma lie3_lie3_left (a b c d e : SqZeroDetNambu R) : ⁅⁅a, b, c⁆, d, e⁆ = 0 := by
  refine ext (by simp) ?_; rw [snd_lie3, det3_def, snd_zero]
  simp only [snd_lie3, Pi.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 3),
    Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 3),
    Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 3), zero_mul, sub_zero, add_zero, Pi.single_zero]

private lemma lie3_lie3_mid (a b c d e : SqZeroDetNambu R) : ⁅a, ⁅b, c, d⁆, e⁆ = 0 := by
  refine ext (by simp) ?_; rw [snd_lie3, det3_def, snd_zero]
  simp only [snd_lie3, Pi.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 3),
    Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 3),
    Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 3), zero_mul, mul_zero, sub_zero, add_zero,
    Pi.single_zero]

private lemma lie3_lie3_right (a b c d e : SqZeroDetNambu R) : ⁅a, b, ⁅c, d, e⁆⁆ = 0 := by
  refine ext (by simp) ?_; rw [snd_lie3, det3_def, snd_zero]
  simp only [snd_lie3, Pi.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 3),
    Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 3),
    Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 3), mul_zero, sub_zero, add_zero, Pi.single_zero]

/-- Filippov $3$-Lie ring structure on `SqZeroDetNambu R`. -/
instance instIsLie3Ring : IsLie3Ring (SqZeroDetNambu R) where
  add_lie3 _ _ _ _ := by
    ext k; · simp
    · simp only [snd_lie3, snd_add, Pi.add_apply, Pi.single_apply, det3_def]; split_ifs <;> ring
  lie3_add_mid _ _ _ _ := by
    ext k; · simp
    · simp only [snd_lie3, snd_add, Pi.add_apply, Pi.single_apply, det3_def]; split_ifs <;> ring
  lie3_add _ _ _ _ := by
    ext k; · simp
    · simp only [snd_lie3, snd_add, Pi.add_apply, Pi.single_apply, det3_def]; split_ifs <;> ring
  lie3_self_left_mid _ _ := by
    ext k; · simp
    · simp only [snd_lie3, snd_zero, Pi.zero_apply, Pi.single_apply, det3_def]; split_ifs <;> ring
  lie3_self_left_right _ _ := by
    ext k; · simp
    · simp only [snd_lie3, snd_zero, Pi.zero_apply, Pi.single_apply, det3_def]; split_ifs <;> ring
  lie3_self_mid_right _ _ := by
    ext k; · simp
    · simp only [snd_lie3, snd_zero, Pi.zero_apply, Pi.single_apply, det3_def]; split_ifs <;> ring
  filippov_lie3 _ _ _ _ _ := by
    rw [lie3_lie3_left, lie3_lie3_left, lie3_lie3_mid, lie3_lie3_right, add_zero, add_zero]

/-- Filippov $3$-Lie `R`-algebra structure on `SqZeroDetNambu R`. -/
instance instIsLie3Algebra : IsLie3Algebra R (SqZeroDetNambu R) :=
  IsLie3Algebra.of_smul_left fun _ _ _ _ ↦ by
    ext k; · simp
    · simp only [snd_lie3, snd_smul, Pi.smul_apply, smul_eq_mul, Pi.single_apply, det3_def]
      split_ifs <;> ring

/-- Unital Nambu--Poisson `R`-algebra structure on `SqZeroDetNambu R`. -/
instance instIsNambuPoissonAlgebra : IsNambuPoissonAlgebra R (SqZeroDetNambu R) where
  leibniz_lie3 _ _ _ _ := by
    ext k; · simp
    · simp only [snd_lie3, snd_mul, snd_add, fst_lie3, zero_smul, add_zero, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Pi.single_apply, det3_def]
      split_ifs <;> ring

/-- In `SqZeroDetNambu R`, the bracket of the first three basis vectors equals `basisVec 3`. -/
@[simp, grind =] theorem lie3_basisVec_0_1_2 :
    ⁅(basisVec 0 : SqZeroDetNambu R), basisVec 1, basisVec 2⁆ = basisVec 3 := by
  ext k; · simp
  · simp only [snd_lie3, snd_basisVec, det3_def, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0),
      Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0),
      Pi.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 1),
      Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 1),
      Pi.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 2),
      Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 2), mul_one, mul_zero, sub_zero, add_zero]

/-- Every standard square-zero basis vector `basisVec i` is nonzero over a nontrivial ring `R`. -/
theorem basisVec_ne_zero [Nontrivial R] (i : Fin 4) : (basisVec i : SqZeroDetNambu R) ≠ 0 := by
  intro h; have h1 : (basisVec i : SqZeroDetNambu R).snd i = 0 := by rw [h]; rfl
  simp only [snd_basisVec, Pi.single_eq_same] at h1; exact one_ne_zero h1

/-- Over any nontrivial commutative ring `R`, `SqZeroDetNambu R` is non-abelian. -/
theorem not_isLie3Abelian [Nontrivial R] : ¬ IsLie3Abelian (SqZeroDetNambu R) := fun _ ↦
  basisVec_ne_zero (R := R) 3
    ((lie3_basisVec_0_1_2 (R := R)).symm.trans (lie3_eq_zero_of_abelian _ _ _))

/-- The derived ideal of `SqZeroDetNambu R` is spanned over `R` by `basisVec 3`. -/
theorem derivedIdeal_toSubmodule :
    (Lie3Algebra.derivedIdeal R (SqZeroDetNambu R)).toSubmodule =
      Submodule.span R {(basisVec 3 : SqZeroDetNambu R)} := by
  refine le_antisymm ?_ ?_
  · rw [Lie3Algebra.derivedIdeal_toSubmodule, Lie3Algebra.bracketSubmodule_le]
    intro a _ b _ c _; rw [lie3_eq_smul_basisVec3]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_singleton_le_iff_mem, ← lie3_basisVec_0_1_2]
    exact Lie3Algebra.lie3_mem_derivedIdeal _ _ _

/-- Over any commutative ring `R`, an element `x : SqZeroDetNambu R` belongs to
`NambuPoissonAlgebra.center R (SqZeroDetNambu R)` if and only if its first three square-zero
coordinates vanish (`x.snd 0 = 0 ∧ x.snd 1 = 0 ∧ x.snd 2 = 0`). -/
@[grind =] theorem mem_center_iff {x : SqZeroDetNambu R} :
    x ∈ NambuPoissonAlgebra.center R (SqZeroDetNambu R) ↔
      x.snd 0 = 0 ∧ x.snd 1 = 0 ∧ x.snd 2 = 0 := by
  rw [NambuPoissonAlgebra.mem_center_iff]; constructor
  · intro hx
    have h0 : ⁅x, basisVec 1, basisVec 2⁆.snd 3 = 0 := by rw [hx]; rfl
    have h1 : ⁅x, basisVec 2, basisVec 0⁆.snd 3 = 0 := by rw [hx]; rfl
    have h2 : ⁅x, basisVec 0, basisVec 1⁆.snd 3 = 0 := by rw [hx]; rfl
    simp only [snd_lie3, snd_basisVec, det3_def, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 1),
      Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 1),
      Pi.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 2),
      Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 2),
      Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0),
      Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0)] at h0 h1 h2
    exact ⟨by simpa using h0, by simpa using h1, by simpa using h2⟩
  · rintro ⟨h0, h1, h2⟩ b c; refine ext (by simp) ?_
    rw [snd_lie3, det3_def, h0, h1, h2]; simp

/-- `R`-linear projection `SqZeroDetNambu R →ₗ[R] (Fin 3 → R)` extracting the first three
square-zero coordinates `x.snd 0, x.snd 1, x.snd 2`. -/
@[expose] def projFirstThree : SqZeroDetNambu R →ₗ[R] (Fin 3 → R) where
  toFun x i := x.snd i.castSucc; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp, grind =] theorem projFirstThree_apply (x : SqZeroDetNambu R) (i : Fin 3) :
    projFirstThree x i = x.snd i.castSucc := rfl

/-- `R`-linear section `(Fin 3 → R) →ₗ[R] SqZeroDetNambu R` embedding `u` as
`u 0 • basisVec 0 + u 1 • basisVec 1 + u 2 • basisVec 2`. -/
@[expose] def sectFirstThree : (Fin 3 → R) →ₗ[R] SqZeroDetNambu R where
  toFun u := u 0 • basisVec 0 + u 1 • basisVec 1 + u 2 • basisVec 2
  map_add' _ _ := by simp only [Pi.add_apply, add_smul]; abel
  map_smul' _ _ := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add]

/-- Definitional evaluation of `SqZeroDetNambu.sectFirstThree`. -/
theorem sectFirstThree_apply (u : Fin 3 → R) :
    sectFirstThree u = u 0 • basisVec 0 + u 1 • basisVec 1 + u 2 • basisVec 2 := rfl

@[simp] theorem projFirstThree_sectFirstThree (u : Fin 3 → R) :
    projFirstThree (sectFirstThree u) = u := by
  funext i; fin_cases i <;> simp [sectFirstThree_apply]

/-- Canonical `R`-linear isomorphism identifying the central quotient
`SqZeroDetNambu R ⧸ (NambuPoissonAlgebra.center R (SqZeroDetNambu R)).toSubmodule` with `Fin 3 → R`.
-/
@[expose] def quotientCenterLinearEquiv :
    (SqZeroDetNambu R ⧸ (NambuPoissonAlgebra.center R (SqZeroDetNambu R)).toSubmodule) ≃ₗ[R]
      (Fin 3 → R) :=
  let C := (NambuPoissonAlgebra.center R (SqZeroDetNambu R)).toSubmodule
  let fwd : (SqZeroDetNambu R ⧸ C) →ₗ[R] (Fin 3 → R) :=
    C.liftQ projFirstThree fun _ hx ↦ by
      rcases mem_center_iff.mp ((NambuPoissonSubalgebra.mem_toSubmodule _).mp hx) with ⟨h0, h1, h2⟩
      funext i; fin_cases i <;> assumption
  { fwd with
    invFun := C.mkQ.comp sectFirstThree
    left_inv := Quotient.ind fun x ↦ (Submodule.Quotient.eq C).mpr <|
      (NambuPoissonSubalgebra.mem_toSubmodule _).mpr <| by
      rw [mem_center_iff]
      have h := congrFun (projFirstThree_sectFirstThree (projFirstThree x))
      exact ⟨sub_eq_zero.mpr (h 0), sub_eq_zero.mpr (h 1), sub_eq_zero.mpr (h 2)⟩
    right_inv := projFirstThree_sectFirstThree }

/-- Pointwise evaluation of `SqZeroDetNambu.quotientCenterLinearEquiv` on quotient classes. -/
theorem quotientCenterLinearEquiv_mk (x : SqZeroDetNambu R) (i : Fin 3) :
    quotientCenterLinearEquiv (Submodule.Quotient.mk x) i = x.snd i.castSucc := rfl

/-- Inverse evaluation of `SqZeroDetNambu.quotientCenterLinearEquiv`. -/
theorem quotientCenterLinearEquiv_symm_apply (u : Fin 3 → R) :
    quotientCenterLinearEquiv.symm u =
      Submodule.Quotient.mk (u 0 • basisVec 0 + u 1 • basisVec 1 + u 2 • basisVec 2) := rfl
end RingAndBracket

/-- Canonical `R`-algebra equivalence between `TrivSqZeroExt R (Fin 4 → R)` and `SqZeroDetNambu R`.
-/
@[expose] def algEquiv (R : Type*) [CommRing R] :
    TrivSqZeroExt R (Fin 4 → R) ≃ₐ[R] SqZeroDetNambu R :=
  AlgEquiv.refl
end SqZeroDetNambu

/-- Nominal type wrapper equipping any commutative `R`-algebra `P` with the identically zero
ternary bracket, turning it into an abelian Nambu--Poisson `R`-algebra. -/
@[expose] def AbelianNambu (P : Type*) : Type _ := P

namespace AbelianNambu
/-- Wraps an element of `P` into `AbelianNambu P`. -/
@[expose] def ofVal {P : Type*} (x : P) : AbelianNambu P := x

/-- Unwraps an element of `AbelianNambu P` back to `P`. -/
@[expose] def toVal {P : Type*} (x : AbelianNambu P) : P := x

@[simp, grind =] theorem toVal_ofVal {P : Type*} (x : P) : toVal (ofVal x) = x := rfl

@[simp, grind =] theorem ofVal_toVal {P : Type*} (x : AbelianNambu P) : ofVal (toVal x) = x := rfl

/-- `Inhabited` instance on `AbelianNambu P` when `P` has `0`. -/
instance instInhabited {P : Type*} [Zero P] : Inhabited (AbelianNambu P) := ⟨(0 : P)⟩

/-- `Subsingleton` transfer to `AbelianNambu P`. -/
instance instSubsingleton {P : Type*} [Subsingleton P] : Subsingleton (AbelianNambu P) :=
  inferInstanceAs (Subsingleton P)

/-- `Nontrivial` transfer to `AbelianNambu P`. -/
instance instNontrivial {P : Type*} [Nontrivial P] : Nontrivial (AbelianNambu P) :=
  inferInstanceAs (Nontrivial P)

/-- Non-unital commutative ring structure on `AbelianNambu P` inherited from `P`. -/
instance instNonUnitalCommRing {P : Type*} [NonUnitalCommRing P] :
    NonUnitalCommRing (AbelianNambu P) := inferInstanceAs (NonUnitalCommRing P)

/-- Unital commutative ring structure on `AbelianNambu P` inherited from `P`. -/
instance instCommRing {P : Type*} [CommRing P] : CommRing (AbelianNambu P) :=
  inferInstanceAs (CommRing P)

/-- `R`-module structure on `AbelianNambu P` inherited from `P`. -/
instance instModule {R P : Type*} [CommSemiring R] [NonUnitalCommRing P] [Module R P] :
    Module R (AbelianNambu P) := inferInstanceAs (Module R P)

/-- `IsScalarTower` transfer to `AbelianNambu P`. -/
instance instIsScalarTower {R P : Type*} [CommSemiring R] [NonUnitalCommRing P] [Module R P]
    [IsScalarTower R P P] : IsScalarTower R (AbelianNambu P) (AbelianNambu P) :=
  inferInstanceAs (IsScalarTower R P P)

/-- `SMulCommClass` transfer to `AbelianNambu P`. -/
instance instSMulCommClass {R P : Type*} [CommSemiring R] [NonUnitalCommRing P] [Module R P]
    [SMulCommClass R P P] : SMulCommClass R (AbelianNambu P) (AbelianNambu P) :=
  inferInstanceAs (SMulCommClass R P P)

/-- Unital `R`-algebra structure on `AbelianNambu P` inherited from `P`. -/
instance instAlgebra {R P : Type*} [CommSemiring R] [CommRing P] [Algebra R P] :
    Algebra R (AbelianNambu P) := inferInstanceAs (Algebra R P)

/-- Canonical `R`-linear equivalence between `P` and `AbelianNambu P`. -/
@[expose] def linearEquiv (R P : Type*) [CommSemiring R] [NonUnitalCommRing P] [Module R P] :
    P ≃ₗ[R] AbelianNambu P := LinearEquiv.refl R P

/-- Canonical `R`-algebra equivalence between `P` and `AbelianNambu P`. -/
@[expose] def algEquiv (R P : Type*) [CommSemiring R] [CommRing P] [Algebra R P] :
    P ≃ₐ[R] AbelianNambu P := AlgEquiv.refl

/-- Identically zero ternary bracket on `AbelianNambu P`. -/
instance instTernaryBracket {P : Type*} [NonUnitalCommRing P] :
    TernaryBracket (AbelianNambu P) := ⟨fun _ _ _ ↦ 0⟩

/-- Definitional unfolding of the zero ternary bracket on `AbelianNambu P`. -/
theorem lie3_def {P : Type*} [NonUnitalCommRing P] (a b c : AbelianNambu P) : ⁅a, b, c⁆ = 0 := rfl

/-- `AbelianNambu P` is $3$-Lie abelian. -/
instance instIsLie3Abelian {P : Type*} [NonUnitalCommRing P] : IsLie3Abelian (AbelianNambu P) :=
  ⟨fun _ _ _ ↦ rfl⟩

/-- Filippov $3$-Lie ring structure on `AbelianNambu P`. -/
instance instIsLie3Ring {P : Type*} [NonUnitalCommRing P] : IsLie3Ring (AbelianNambu P) where
  add_lie3 _ _ _ _ := (add_zero 0).symm
  lie3_add_mid _ _ _ _ := (add_zero 0).symm
  lie3_add _ _ _ _ := (add_zero 0).symm
  lie3_self_left_mid _ _ := rfl; lie3_self_left_right _ _ := rfl; lie3_self_mid_right _ _ := rfl
  filippov_lie3 _ _ _ _ _ := by simp only [lie3_def, add_zero]

/-- Filippov $3$-Lie `R`-algebra structure on `AbelianNambu P`. -/
instance instIsLie3Algebra {R P : Type*} [CommSemiring R] [NonUnitalCommRing P] [Module R P] :
    IsLie3Algebra R (AbelianNambu P) :=
  IsLie3Algebra.of_smul_left fun r _ _ _ ↦ (smul_zero r).symm

/-- Abelian Nambu--Poisson `R`-algebra structure on `AbelianNambu P`. -/
instance instIsNambuPoissonAlgebra {R P : Type*} [CommSemiring R] [NonUnitalCommRing P]
    [Module R P] [IsScalarTower R P P] [SMulCommClass R P P] :
    IsNambuPoissonAlgebra R (AbelianNambu P) := IsNambuPoissonAlgebra.of_isLie3Abelian

/-- Every element of `AbelianNambu P` lies in `NambuPoissonAlgebra.center R (AbelianNambu P)`. -/
theorem mem_center {R P : Type*} [CommSemiring R] [NonUnitalCommRing P]
    [Module R P] [IsScalarTower R P P] [SMulCommClass R P P] (x : AbelianNambu P) :
    x ∈ NambuPoissonAlgebra.center R (AbelianNambu P) :=
  NambuPoissonAlgebra.mem_center_iff.mpr fun _ _ ↦ rfl

@[simp] theorem center_eq_top {R P : Type*} [CommSemiring R] [NonUnitalCommRing P] [Module R P]
    [IsScalarTower R P P] [SMulCommClass R P P] :
    NambuPoissonAlgebra.center R (AbelianNambu P) = ⊤ :=
  NambuPoissonSubalgebra.ext fun x ↦
    ⟨fun _ ↦ NambuPoissonSubalgebra.mem_top x, fun _ ↦ mem_center x⟩

@[simp] theorem derivedIdeal_eq_bot {R P : Type*} [CommRing R] [NonUnitalCommRing P] [Module R P] :
    Lie3Algebra.derivedIdeal R (AbelianNambu P) = ⊥ :=
  (Lie3Algebra.isLie3Abelian_iff_derivedIdeal_eq_bot (R := R)).mp inferInstance
end AbelianNambu

/-- Characteristic-free infinite-dimensional non-abelian unital Nambu--Poisson `F`-algebra
`(F ⊕ F⁴) × F[X]` whose center has exact finite codimension `3`. -/
noncomputable abbrev InfCodimThreeNambu (F : Type*) [Field F] : Type _ :=
  SqZeroDetNambu F × AbelianNambu (Polynomial F)

namespace InfCodimThreeNambu
section OverField
variable {F : Type*} [Field F]

private lemma not_module_finite_polynomial : ¬ Module.Finite F (Polynomial F) := by
  intro hfin; obtain ⟨s, hs⟩ := hfin.fg_top
  let d : ℕ := s.sup Polynomial.natDegree + 1
  have hker : (s : Set (Polynomial F)) ⊆ LinearMap.ker (Polynomial.lcoeff F d) := fun p hp ↦
    Polynomial.coeff_eq_zero_of_natDegree_lt
      (Nat.lt_succ_of_le (Finset.le_sup (f := Polynomial.natDegree) hp))
  have htop : (⊤ : Submodule F (Polynomial F)) ≤ LinearMap.ker (Polynomial.lcoeff F d) :=
    hs ▸ Submodule.span_le.mpr hker
  have hXd : (Polynomial.X ^ d : Polynomial F).coeff d = 0 := htop trivial
  rw [Polynomial.coeff_X_pow_self] at hXd; exact one_ne_zero hXd

/-- `InfCodimThreeNambu F` is not finitely generated as an `F`-module (infinite-dimensional over
`F`) in every characteristic. -/
theorem not_module_finite : ¬ Module.Finite F (InfCodimThreeNambu F) := by
  intro hfin
  let π₂ : InfCodimThreeNambu F →ₗ[F] Polynomial F :=
    (AbelianNambu.linearEquiv F (Polynomial F)).symm.toLinearMap.comp
      (LinearMap.snd F (SqZeroDetNambu F) (AbelianNambu (Polynomial F)))
  exact not_module_finite_polynomial
    (Module.Finite.of_surjective π₂ fun p ↦ ⟨(0, AbelianNambu.ofVal p), rfl⟩)

/-- `InfCodimThreeNambu F` is not $3$-Lie abelian in any characteristic. -/
theorem not_isLie3Abelian : ¬ IsLie3Abelian (InfCodimThreeNambu F) := by
  intro hab
  have h012 :
      ⁅((SqZeroDetNambu.basisVec 0 : SqZeroDetNambu F), (0 : AbelianNambu (Polynomial F))),
       (SqZeroDetNambu.basisVec 1, 0), (SqZeroDetNambu.basisVec 2, 0)⁆ = 0 :=
    lie3_eq_zero_of_abelian _ _ _
  rw [Prod.mk_lie3, SqZeroDetNambu.lie3_basisVec_0_1_2] at h012
  exact SqZeroDetNambu.basisVec_ne_zero (R := F) 3 (Prod.mk.inj h012).1

/-- The derived ideal of `InfCodimThreeNambu F` is nonzero in every characteristic. -/
theorem derivedIdeal_ne_bot : Lie3Algebra.derivedIdeal F (InfCodimThreeNambu F) ≠ ⊥ :=
  mt (Lie3Algebra.isLie3Abelian_iff_derivedIdeal_eq_bot (R := F)).mpr not_isLie3Abelian

/-- An element `x : InfCodimThreeNambu F` lies in the center if and only if the first three
square-zero coordinates of `x.1` vanish. -/
@[grind =] theorem mem_center_iff {x : InfCodimThreeNambu F} :
    x ∈ NambuPoissonAlgebra.center F (InfCodimThreeNambu F) ↔
      x.1.snd 0 = 0 ∧ x.1.snd 1 = 0 ∧ x.1.snd 2 = 0 := by
  rw [NambuPoissonAlgebra.mem_center_prod_iff, SqZeroDetNambu.mem_center_iff]
  exact and_iff_left (AbelianNambu.mem_center x.2)

/-- Canonical `F`-linear isomorphism identifying the central quotient
`InfCodimThreeNambu F ⧸ (NambuPoissonAlgebra.center F (InfCodimThreeNambu F)).toSubmodule` with
`Fin 3 → F` in all characteristics. -/
@[expose] noncomputable def quotientCenterLinearEquiv :
    (InfCodimThreeNambu F ⧸
        (NambuPoissonAlgebra.center F (InfCodimThreeNambu F)).toSubmodule) ≃ₗ[F] (Fin 3 → F) :=
  let C := (NambuPoissonAlgebra.center F (InfCodimThreeNambu F)).toSubmodule
  let proj : InfCodimThreeNambu F →ₗ[F] (Fin 3 → F) :=
    SqZeroDetNambu.projFirstThree.comp
      (LinearMap.fst F (SqZeroDetNambu F) (AbelianNambu (Polynomial F)))
  let sect : (Fin 3 → F) →ₗ[F] InfCodimThreeNambu F :=
    (LinearMap.inl F (SqZeroDetNambu F) (AbelianNambu (Polynomial F))).comp
      SqZeroDetNambu.sectFirstThree
  let fwd : (InfCodimThreeNambu F ⧸ C) →ₗ[F] (Fin 3 → F) :=
    C.liftQ proj fun _ hx ↦ by
      rcases mem_center_iff.mp ((NambuPoissonSubalgebra.mem_toSubmodule _).mp hx) with ⟨h0, h1, h2⟩
      funext i; fin_cases i <;> assumption
  { fwd with
    invFun := C.mkQ.comp sect
    left_inv := Quotient.ind fun x ↦ (Submodule.Quotient.eq C).mpr <|
      (NambuPoissonSubalgebra.mem_toSubmodule _).mpr <| by
      rw [mem_center_iff]
      have h := congrFun (SqZeroDetNambu.projFirstThree_sectFirstThree (proj x))
      exact ⟨sub_eq_zero.mpr (h 0), sub_eq_zero.mpr (h 1), sub_eq_zero.mpr (h 2)⟩
    right_inv := SqZeroDetNambu.projFirstThree_sectFirstThree }

/-- Pointwise evaluation of `InfCodimThreeNambu.quotientCenterLinearEquiv` on quotient classes. -/
theorem quotientCenterLinearEquiv_mk (x : InfCodimThreeNambu F) (i : Fin 3) :
    quotientCenterLinearEquiv (Submodule.Quotient.mk x) i = x.1.snd i.castSucc := rfl

/-- Inverse evaluation of `InfCodimThreeNambu.quotientCenterLinearEquiv`. -/
theorem quotientCenterLinearEquiv_symm_apply (u : Fin 3 → F) :
    quotientCenterLinearEquiv.symm u =
      Submodule.Quotient.mk
        (u 0 • SqZeroDetNambu.basisVec 0 + u 1 • SqZeroDetNambu.basisVec 1 +
          u 2 • SqZeroDetNambu.basisVec 2, 0) := rfl

/-- The central quotient `InfCodimThreeNambu F ⧸ (center F (InfCodimThreeNambu F)).toSubmodule` is
finite-dimensional over `F`. -/
theorem finite_quotient_center :
    Module.Finite F
      (InfCodimThreeNambu F ⧸
        (NambuPoissonAlgebra.center F (InfCodimThreeNambu F)).toSubmodule) :=
  Module.Finite.equiv quotientCenterLinearEquiv.symm

/-- The center of `InfCodimThreeNambu F` has exact codimension `3` over `F` in every
characteristic. -/
theorem finrank_quotient_center :
    Module.finrank F
      (InfCodimThreeNambu F ⧸
        (NambuPoissonAlgebra.center F (InfCodimThreeNambu F)).toSubmodule) = 3 :=
  quotientCenterLinearEquiv.finrank_eq.trans (Module.finrank_fin_fun F)
end OverField
end InfCodimThreeNambu

end PaperLib
