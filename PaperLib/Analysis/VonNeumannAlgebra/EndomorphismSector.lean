module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.CStarAlgebra.ConditionalExpectation.Basic
public import TauCeti.Analysis.Normed.Lp.Reindex

import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Endomorphism Sectors, Conjugate Equations, and Frobenius $Q$-Systems

This module develops R. Longo's sector formalism, finite Cuntz direct sums, the Longo–Rehren
conjugate equations with Frobenius reciprocity and the $C^*$-algebraic statistical dimension bound
$1 \le d_1 d_2$, and Frobenius $Q$-systems with crossed-module reconstruction $M_{\mathcal{Q}}$.

## Main declarations

- `StarAlgHom.IsIntertwiner`, `StarAlgHom.intertwinerSubmodule`, `StarAlgHom.EndomorphismSector`,
  `StarAlgHom.IsSubsector`, `StarAlgHom.IsCuntzFamily`, `StarAlgHom.cuntzDirectSum`.
- `lp.evenShift`, `lp.oddShift`, `StarAlgHom.IsConjugateSolution`,
  `StarAlgHom.frobeniusReciprocityEquiv`, `StarAlgHom.standardLeftInverseExpectation`.
- `StarAlgHom.IsFrobeniusQSystem`, `StarAlgHom.QSystemAlgebra`, `StarAlgHom.qSystemInclusion`,
  `StarAlgHom.qSystemGen`, `StarAlgHom.qSystemExpectation`.
-/
@[expose] public section

open scoped ENNReal InnerProductSpace lp ComplexOrder CStarAlgebra

namespace StarAlgHom

/-! ### Intertwiners, Endomorphism Sectors, Subsectors, and Cuntz Direct Sums -/

section Intertwiners
variable {R N : Type*} [CommSemiring R] [Semiring N] [Algebra R N] [Star N]
/-- `t ∈ N` intertwines `ρ` and `σ` (`t ∈ Hom(ρ, σ)`) if `t * ρ a = σ a * t` for all `a : N`. -/
def IsIntertwiner (ρ σ : N →⋆ₐ[R] N) (t : N) : Prop := ∀ a : N, t * ρ a = σ a * t

/-- Definitional unfolding of `StarAlgHom.IsIntertwiner`. -/
theorem isIntertwiner_def (ρ σ : N →⋆ₐ[R] N) (t : N) :
    IsIntertwiner ρ σ t = ∀ a : N, t * ρ a = σ a * t := rfl

/-- Equivalence characterizing `StarAlgHom.IsIntertwiner`. -/
@[simp, grind =] theorem isIntertwiner_iff {ρ σ : N →⋆ₐ[R] N} {t : N} :
    IsIntertwiner ρ σ t ↔ ∀ a : N, t * ρ a = σ a * t := Iff.rfl

/-- `1 ∈ Hom(ρ, ρ)` for every unital `⋆`-endomorphism `ρ`. -/
theorem IsIntertwiner.one (ρ : N →⋆ₐ[R] N) : IsIntertwiner ρ ρ 1 := fun a ↦ by rw [one_mul, mul_one]

/-- `0 ∈ Hom(ρ, σ)` for all unital `⋆`-endomorphisms `ρ` and `σ`. -/
theorem IsIntertwiner.zero (ρ σ : N →⋆ₐ[R] N) : IsIntertwiner ρ σ 0 :=
  fun _ ↦ by rw [zero_mul, mul_zero]

/-- Intertwiners compose: `s ∈ Hom(ρ, τ)` and `t ∈ Hom(σ, ρ)` give `s * t ∈ Hom(σ, τ)`. -/
theorem IsIntertwiner.mul {ρ σ τ : N →⋆ₐ[R] N} {s t : N} (hs : IsIntertwiner ρ τ s)
    (ht : IsIntertwiner σ ρ t) : IsIntertwiner σ τ (s * t) :=
  fun a ↦ by rw [mul_assoc, ht a, ← mul_assoc, hs a, mul_assoc]

/-- Intertwining identity `t * a = ρ a * t` for `t ∈ Hom(id, ρ)`. -/
theorem IsIntertwiner.id_left {ρ : N →⋆ₐ[R] N} {t : N}
    (ht : IsIntertwiner (StarAlgHom.id R N) ρ t) (a : N) : t * a = ρ a * t := ht a

/-- Intertwining identity `t * ρ a = σ (τ a) * t` for `t ∈ Hom(ρ, σ ∘ τ)`. -/
theorem IsIntertwiner.comp_right {ρ σ τ : N →⋆ₐ[R] N} {t : N}
    (ht : IsIntertwiner ρ (σ.comp τ) t) (a : N) : t * ρ a = σ (τ a) * t := ht a

/-- The `R`-submodule `Hom(ρ, σ) = {t : N | ∀ a, t * ρ a = σ a * t}` of intertwiners. -/
def intertwinerSubmodule (ρ σ : N →⋆ₐ[R] N) : Submodule R N where
  carrier := {t : N | IsIntertwiner ρ σ t}
  zero_mem' := IsIntertwiner.zero ρ σ
  add_mem' {s t} hs ht a := by rw [add_mul, mul_add, hs a, ht a]
  smul_mem' c {t} ht a := by rw [Algebra.smul_mul_assoc, ht a, Algebra.mul_smul_comm]

/-- Definitional unfolding of the carrier of `StarAlgHom.intertwinerSubmodule`. -/
theorem intertwinerSubmodule_def (ρ σ : N →⋆ₐ[R] N) :
    (intertwinerSubmodule ρ σ : Set N) = {t : N | IsIntertwiner ρ σ t} := rfl

/-- Membership characterization for `StarAlgHom.intertwinerSubmodule`. -/
@[simp, grind =] theorem mem_intertwinerSubmodule_iff {ρ σ : N →⋆ₐ[R] N} {t : N} :
    t ∈ intertwinerSubmodule ρ σ ↔ ∀ a : N, t * ρ a = σ a * t := Iff.rfl

/-- `σ` is a **subsector** of `ρ` if some isometry `v ∈ N` (`v* v = 1`) lies in `Hom(σ, ρ)`. -/
def IsSubsector (σ ρ : N →⋆ₐ[R] N) : Prop := ∃ v : N, star v * v = 1 ∧ IsIntertwiner σ ρ v

/-- Definitional unfolding of `StarAlgHom.IsSubsector`. -/
theorem isSubsector_def (σ ρ : N →⋆ₐ[R] N) :
    IsSubsector σ ρ = ∃ v : N, star v * v = 1 ∧ IsIntertwiner σ ρ v := rfl

/-- Equivalence characterizing `StarAlgHom.IsSubsector`. -/
@[simp, grind =] theorem isSubsector_iff {σ ρ : N →⋆ₐ[R] N} :
    IsSubsector σ ρ ↔ ∃ v : N, star v * v = 1 ∧ ∀ a : N, v * σ a = ρ a * v := Iff.rfl
end Intertwiners
section Sectors
variable {R N : Type*} [CommSemiring R] [Semiring N] [Algebra R N] [StarMul N]
/-- Taking adjoints reverses intertwiners: `t ∈ Hom(ρ, σ)` gives `star t ∈ Hom(σ, ρ)`. -/
theorem IsIntertwiner.star_mem {ρ σ : N →⋆ₐ[R] N} {t : N} (ht : IsIntertwiner ρ σ t) :
    IsIntertwiner σ ρ (star t) := fun a ↦ by
  simpa only [star_mul, ← map_star, star_star] using (congrArg star (ht (star a))).symm

/-- Adjoint intertwining identity `star t * ρ a = a * star t` for `t ∈ Hom(id, ρ)`. -/
theorem IsIntertwiner.star_id_left {ρ : N →⋆ₐ[R] N} {t : N}
    (ht : IsIntertwiner (StarAlgHom.id R N) ρ t) (a : N) : star t * ρ a = a * star t :=
  ht.star_mem a

/-- Adjoint intertwining identity `star t * σ (τ a) = ρ a * star t` for `t ∈ Hom(ρ, σ ∘ τ)`. -/
theorem IsIntertwiner.star_comp_right {ρ σ τ : N →⋆ₐ[R] N} {t : N}
    (ht : IsIntertwiner ρ (σ.comp τ) t) (a : N) : star t * σ (τ a) = ρ a * star t :=
  ht.star_mem a

/-- `ρ` and `σ` are **unitarily equivalent** (`ρ ≅ σ`) if some `u ∈ unitary N` intertwines them. -/
def UnitarilyEquiv (ρ σ : N →⋆ₐ[R] N) : Prop := ∃ u : unitary N, IsIntertwiner ρ σ (u : N)

/-- Definitional unfolding of `StarAlgHom.UnitarilyEquiv`. -/
theorem unitarilyEquiv_def (ρ σ : N →⋆ₐ[R] N) :
    UnitarilyEquiv ρ σ = ∃ u : unitary N, IsIntertwiner ρ σ (u : N) := rfl

/-- Equivalence characterizing `StarAlgHom.UnitarilyEquiv`. -/
@[simp, grind =] theorem unitarilyEquiv_iff {ρ σ : N →⋆ₐ[R] N} :
    UnitarilyEquiv ρ σ ↔ ∃ u : unitary N, ∀ a : N, (u : N) * ρ a = σ a * (u : N) := Iff.rfl

/-- Unitary equivalence `ρ ≅ σ` iff `∃ u : N`, `u* u = u u* = 1` and `∀ a, σ a = u * ρ a * u*`. -/
theorem unitarilyEquiv_iff_exists_conj (ρ σ : N →⋆ₐ[R] N) :
    UnitarilyEquiv ρ σ ↔
      ∃ u : N, star u * u = 1 ∧ u * star u = 1 ∧ ∀ a : N, σ a = u * ρ a * star u := by
  rw [unitarilyEquiv_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨u, (Unitary.mem_iff.mp u.property).1, (Unitary.mem_iff.mp u.property).2,
    fun a ↦ ?_⟩,
    fun ⟨u, hu₁, hu₂, hconj⟩ ↦ ⟨⟨u, Unitary.mem_iff.mpr ⟨hu₁, hu₂⟩⟩, fun a ↦ ?_⟩⟩
  · calc σ a = σ a * ((u : N) * star (u : N)) := by rw [(Unitary.mem_iff.mp u.property).2, mul_one]
      _ = (u : N) * ρ a * star (u : N) := by rw [← mul_assoc, ← hu a]
  · simp only [hconj a, mul_assoc, hu₁, mul_one]

/-- Unitary equivalence of unital `⋆`-endomorphisms is reflexive. -/
theorem UnitarilyEquiv.refl (ρ : N →⋆ₐ[R] N) : UnitarilyEquiv ρ ρ := ⟨1, IsIntertwiner.one ρ⟩

/-- Unitary equivalence of unital `⋆`-endomorphisms is symmetric. -/
theorem UnitarilyEquiv.symm {ρ σ : N →⋆ₐ[R] N} : UnitarilyEquiv ρ σ → UnitarilyEquiv σ ρ :=
  fun ⟨u, hu⟩ ↦ ⟨star u, hu.star_mem⟩

/-- Unitary equivalence of unital `⋆`-endomorphisms is transitive. -/
theorem UnitarilyEquiv.trans {ρ σ τ : N →⋆ₐ[R] N} :
    UnitarilyEquiv ρ σ → UnitarilyEquiv σ τ → UnitarilyEquiv ρ τ :=
  fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ⟨v * u, hv.mul hu⟩

/-- Unitary equivalence is a congruence with respect to composition `StarAlgHom.comp`. -/
theorem UnitarilyEquiv.comp {ρ₁ ρ₂ σ₁ σ₂ : N →⋆ₐ[R] N}
    (hρ : UnitarilyEquiv ρ₁ ρ₂) (hσ : UnitarilyEquiv σ₁ σ₂) :
    UnitarilyEquiv (ρ₁.comp σ₁) (ρ₂.comp σ₂) := by
  obtain ⟨u, hu⟩ := hρ; obtain ⟨v, hv⟩ := hσ; obtain ⟨hv₁, hv₂⟩ := Unitary.mem_iff.mp v.property
  have hv' : ρ₁ (v : N) ∈ unitary N := Unitary.mem_iff.mpr
    ⟨by rw [← map_star, ← map_mul, hv₁, map_one], by rw [← map_star, ← map_mul, hv₂, map_one]⟩
  refine ⟨u * ⟨ρ₁ (v : N), hv'⟩, fun a ↦ ?_⟩
  change ((u : N) * ρ₁ (v : N)) * ρ₁ (σ₁ a) = ρ₂ (σ₂ a) * ((u : N) * ρ₁ (v : N))
  calc ((u : N) * ρ₁ (v : N)) * ρ₁ (σ₁ a)
    _ = (u : N) * ρ₁ ((v : N) * σ₁ a) := by rw [mul_assoc, ← map_mul]
    _ = ((u : N) * ρ₁ (σ₂ a)) * ρ₁ (v : N) := by rw [hv a, map_mul, mul_assoc]
    _ = ρ₂ (σ₂ a) * ((u : N) * ρ₁ (v : N)) := by rw [hu (σ₂ a), mul_assoc]

/-- Every unitary equivalence implies subsector containment. -/
theorem UnitarilyEquiv.isSubsector {σ ρ : N →⋆ₐ[R] N} : UnitarilyEquiv σ ρ → IsSubsector σ ρ :=
  fun ⟨u, hu⟩ ↦ ⟨u, (Unitary.mem_iff.mp u.property).1, hu⟩

/-- Subsector containment is reflexive. -/
theorem IsSubsector.refl (ρ : N →⋆ₐ[R] N) : IsSubsector ρ ρ := (UnitarilyEquiv.refl ρ).isSubsector

/-- Subsector containment is transitive. -/
theorem IsSubsector.trans {τ σ ρ : N →⋆ₐ[R] N} :
    IsSubsector τ σ → IsSubsector σ ρ → IsSubsector τ ρ :=
  fun ⟨u, hu₁, hu₂⟩ ⟨v, hv₁, hv₂⟩ ↦ ⟨v * u, by
    rw [star_mul, mul_assoc, ← mul_assoc (star v), hv₁, one_mul, hu₁], hv₂.mul hu₂⟩

variable (R N) in
/-- The unitary-equivalence `Setoid` on unital `⋆`-endomorphisms `N →⋆ₐ[R] N`. -/
def endomorphismSetoid : Setoid (N →⋆ₐ[R] N) :=
  ⟨UnitarilyEquiv, ⟨UnitarilyEquiv.refl, UnitarilyEquiv.symm, UnitarilyEquiv.trans⟩⟩

variable (R N) in
/-- An **endomorphism sector** of `N` over `R` is a unitary equivalence class `[ρ]`. -/
def EndomorphismSector : Type _ := Quotient (endomorphismSetoid R N)
namespace EndomorphismSector
/-- The sector `[ρ]` represented by a unital `⋆`-endomorphism `ρ : N →⋆ₐ[R] N`. -/
def mk (ρ : N →⋆ₐ[R] N) : EndomorphismSector R N := Quotient.mk (endomorphismSetoid R N) ρ

/-- Equality of sectors `mk ρ = mk σ` is equivalent to `UnitarilyEquiv ρ σ`. -/
@[simp, grind =] theorem mk_eq_mk_iff {ρ σ : N →⋆ₐ[R] N} : mk ρ = mk σ ↔ UnitarilyEquiv ρ σ :=
  Quotient.eq

/-- Endomorphism sectors form a monoid under `[ρ] * [σ] = [ρ ∘ σ]` with identity `[id_N]`. -/
instance instMonoid : Monoid (EndomorphismSector R N) where
  mul := Quotient.map₂ StarAlgHom.comp fun _ _ h₁ _ _ h₂ ↦ h₁.comp h₂
  one := mk (StarAlgHom.id R N)
  mul_assoc := by rintro ⟨ρ⟩ ⟨σ⟩ ⟨τ⟩; exact congrArg mk (StarAlgHom.comp_assoc ρ σ τ)
  one_mul := by rintro ⟨ρ⟩; exact congrArg mk (StarAlgHom.id_comp ρ)
  mul_one := by rintro ⟨ρ⟩; exact congrArg mk (StarAlgHom.comp_id ρ)

/-- Definitional unfolding of the identity sector `1`. -/
theorem one_def : (1 : EndomorphismSector R N) = mk (StarAlgHom.id R N) := rfl

/-- Multiplication of sectors `mk ρ * mk σ` equals `mk (ρ.comp σ)`. -/
@[simp, grind =] theorem mk_mul_mk (ρ σ : N →⋆ₐ[R] N) : mk ρ * mk σ = mk (ρ.comp σ) := rfl
end EndomorphismSector
end Sectors
/-- `w : Fin k → N` is a **Cuntz family** (`1 ≤ k`, `w i* * w j = δ_{i,j}`, and
`∑ i, w i * w i* = 1`). -/
def IsCuntzFamily {N : Type*} [Semiring N] [Star N] {k : ℕ} (w : Fin k → N) : Prop :=
  1 ≤ k ∧ (∀ i j : Fin k, star (w i) * w j = if i = j then 1 else 0) ∧
    ∑ i : Fin k, w i * star (w i) = 1

/-- Definitional unfolding of `StarAlgHom.IsCuntzFamily`. -/
theorem isCuntzFamily_def {N : Type*} [Semiring N] [Star N] {k : ℕ} (w : Fin k → N) :
    IsCuntzFamily w = (1 ≤ k ∧ (∀ i j : Fin k, star (w i) * w j = if i = j then 1 else 0) ∧
      ∑ i : Fin k, w i * star (w i) = 1) := rfl

/-- Equivalence characterizing `StarAlgHom.IsCuntzFamily`. -/
@[simp, grind =] theorem isCuntzFamily_iff {N : Type*} [Semiring N] [Star N] {k : ℕ}
    {w : Fin k → N} : IsCuntzFamily w ↔ 1 ≤ k ∧
      (∀ i j : Fin k, star (w i) * w j = if i = j then 1 else 0) ∧
      ∑ i : Fin k, w i * star (w i) = 1 := Iff.rfl

/-- A Cuntz family has length at least `1`. -/
theorem IsCuntzFamily.one_le {N : Type*} [Semiring N] [Star N] {k : ℕ} {w : Fin k → N}
    (hw : IsCuntzFamily w) : 1 ≤ k := hw.1

/-- Orthogonality and isometry relation `w i* * w j = δ_{i,j}` of a Cuntz family. -/
theorem IsCuntzFamily.star_mul_eq {N : Type*} [Semiring N] [Star N] {k : ℕ} {w : Fin k → N}
    (hw : IsCuntzFamily w) (i j : Fin k) :
    star (w i) * w j = if i = j then 1 else 0 := hw.2.1 i j

/-- Each generator `w i` of a Cuntz family is an isometry (`w i* * w i = 1`). -/
theorem IsCuntzFamily.star_mul_self {N : Type*} [Semiring N] [Star N] {k : ℕ} {w : Fin k → N}
    (hw : IsCuntzFamily w) (i : Fin k) : star (w i) * w i = 1 := by simpa using hw.star_mul_eq i i

/-- Distinct generators of a Cuntz family satisfy `w i* * w j = 0`. -/
theorem IsCuntzFamily.star_mul_of_ne {N : Type*} [Semiring N] [Star N] {k : ℕ} {w : Fin k → N}
    (hw : IsCuntzFamily w) {i j : Fin k} (hij : i ≠ j) : star (w i) * w j = 0 := by
  simpa [hij] using hw.star_mul_eq i j

/-- Completeness relation `∑ i, w i * w i* = 1` of a Cuntz family. -/
theorem IsCuntzFamily.sum_mul_star {N : Type*} [Semiring N] [Star N] {k : ℕ} {w : Fin k → N}
    (hw : IsCuntzFamily w) : ∑ i : Fin k, w i * star (w i) = 1 := hw.2.2
section DirectSum
variable {R N : Type*} [CommSemiring R] [Semiring N] [StarRing N] [Algebra R N]
/-- The **Cuntz direct sum** `a ↦ ∑ i, w i * ρ i a * star (w i)` of `ρ : Fin k → N →⋆ₐ[R] N`. -/
def cuntzDirectSum {k : ℕ} {w : Fin k → N} (hw : IsCuntzFamily w)
    (ρ : Fin k → N →⋆ₐ[R] N) : N →⋆ₐ[R] N where
  toFun a := ∑ i : Fin k, w i * ρ i a * star (w i)
  map_one' := by simp only [map_one, mul_one, hw.sum_mul_star]
  map_mul' a b := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · calc w i * ρ i (a * b) * star (w i)
        _ = w i * ρ i a * (star (w i) * w i) * ρ i b * star (w i) := by
          rw [hw.star_mul_self i, mul_one, map_mul]; simp only [mul_assoc]
        _ = (w i * ρ i a * star (w i)) * (w i * ρ i b * star (w i)) := by simp only [mul_assoc]
    · intro j _ hji
      calc (w i * ρ i a * star (w i)) * (w j * ρ j b * star (w j))
        _ = w i * ρ i a * (star (w i) * w j) * ρ j b * star (w j) := by simp only [mul_assoc]
        _ = 0 := by rw [hw.star_mul_of_ne hji.symm, mul_zero, zero_mul, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  map_zero' := by simp
  map_add' _ _ := by simp only [map_add, mul_add, add_mul, Finset.sum_add_distrib]
  commutes' r := by
    calc ∑ i : Fin k, w i * ρ i (algebraMap R N r) * star (w i)
      _ = ∑ i : Fin k, r • (w i * star (w i)) := Finset.sum_congr rfl fun i _ ↦ by
        rw [AlgHomClass.commutes (ρ i) r, Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm,
          Algebra.smul_mul_assoc, mul_one]
      _ = algebraMap R N r := by
        rw [← Finset.smul_sum, hw.sum_mul_star, ← Algebra.algebraMap_eq_smul_one]
  map_star' a := by
    rw [star_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [star_mul, star_star, map_star, mul_assoc]

/-- Evaluation of `cuntzDirectSum hw ρ` on an element `a : N`. -/
@[simp, grind =] theorem cuntzDirectSum_apply {k : ℕ} {w : Fin k → N} (hw : IsCuntzFamily w)
    (ρ : Fin k → N →⋆ₐ[R] N) (a : N) :
    cuntzDirectSum hw ρ a = ∑ i : Fin k, w i * ρ i a * star (w i) := rfl

/-- Each Cuntz generator `w j` intertwines `ρ j` with `cuntzDirectSum hw ρ`. -/
theorem IsCuntzFamily.isIntertwiner_cuntzDirectSum {k : ℕ} {w : Fin k → N}
    (hw : IsCuntzFamily w) (ρ : Fin k → N →⋆ₐ[R] N) (j : Fin k) :
    IsIntertwiner (ρ j) (cuntzDirectSum hw ρ) (w j) := fun a ↦ by
  rw [cuntzDirectSum_apply, Finset.sum_mul, Finset.sum_eq_single j]
  · rw [mul_assoc, hw.star_mul_self j, mul_one]
  · intro i _ hij; rw [mul_assoc, hw.star_mul_of_ne hij, mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Each summand `ρ j` is a subsector of `cuntzDirectSum hw ρ`. -/
theorem IsCuntzFamily.isSubsector_cuntzDirectSum {k : ℕ} {w : Fin k → N}
    (hw : IsCuntzFamily w) (ρ : Fin k → N →⋆ₐ[R] N) (j : Fin k) :
    IsSubsector (ρ j) (cuntzDirectSum hw ρ) :=
  ⟨w j, hw.star_mul_self j, hw.isIntertwiner_cuntzDirectSum ρ j⟩
end DirectSum
/-- Coordinate-duplicating `⋆`-endomorphism `(z, w) ↦ (z, z)` on `ℂ × ℂ`. -/
def prodFstStarAlgHom : ℂ × ℂ →⋆ₐ[ℂ] ℂ × ℂ where
  toFun p := (p.1, p.1); map_one' := rfl; map_mul' _ _ := rfl
  map_zero' := rfl; map_add' _ _ := rfl; commutes' _ := rfl; map_star' _ := rfl

/-- Coordinate-duplicating `⋆`-endomorphism `(z, w) ↦ (w, w)` on `ℂ × ℂ`. -/
def prodSndStarAlgHom : ℂ × ℂ →⋆ₐ[ℂ] ℂ × ℂ where
  toFun p := (p.2, p.2); map_one' := rfl; map_mul' _ _ := rfl
  map_zero' := rfl; map_add' _ _ := rfl; commutes' _ := rfl; map_star' _ := rfl

/-- On `ℂ × ℂ`, `prodFstStarAlgHom` and `prodSndStarAlgHom` are not subsectors or equivalent. -/
theorem not_isSubsector_and_not_unitarilyEquiv_prodFst_prodSnd :
    ¬ IsSubsector prodFstStarAlgHom prodSndStarAlgHom ∧
      ¬ UnitarilyEquiv prodFstStarAlgHom prodSndStarAlgHom := by
  have hsub : ¬ IsSubsector prodFstStarAlgHom prodSndStarAlgHom := fun ⟨v, hv₁, hv⟩ ↦ by
    have h : v * 1 = 0 * v := hv (1, 0)
    rw [mul_one, zero_mul] at h; rw [h, star_zero, zero_mul] at hv₁; exact zero_ne_one hv₁
  exact ⟨hsub, fun heq ↦ hsub heq.isSubsector⟩
end StarAlgHom

/-! ### Concrete Even/Odd Shift Cuntz Family on $\ell^2(\mathbb{N}, \mathbb{C})$ -/

namespace lp
/-- Remainder-`r` dyadic shift on $\ell^2(\mathbb{N}, \mathbb{C})$ on indices $n \bmod 2 = r$. -/
noncomputable def modTwoShift (r : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  have hinj : {n : ℕ | n % 2 = r}.InjOn (fun n ↦ n / 2) := fun a ha b hb h ↦ by
    change a % 2 = r at ha; change b % 2 = r at hb; change a / 2 = b / 2 at h; omega
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ ⟨{n : ℕ | n % 2 = r}.indicator (ξ ∘ fun n ↦ n / 2),
        Memℓp.indicator_comp (lp.memℓp ξ) hinj⟩
      map_add' := fun ξ η ↦ by
        ext n; change {k : ℕ | k % 2 = r}.indicator (⇑(ξ + η) ∘ fun k ↦ k / 2) n =
          {k : ℕ | k % 2 = r}.indicator (⇑ξ ∘ fun k ↦ k / 2) n +
            {k : ℕ | k % 2 = r}.indicator (⇑η ∘ fun k ↦ k / 2) n
        by_cases hn : n % 2 = r
        · have hmem : n ∈ {k : ℕ | k % 2 = r} := hn
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]; rfl
        · have hnmem : n ∉ {k : ℕ | k % 2 = r} := hn
          rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hnmem,
            Set.indicator_of_notMem hnmem, add_zero]
      map_smul' := fun c ξ ↦ by
        ext n; change {k : ℕ | k % 2 = r}.indicator (⇑(c • ξ) ∘ fun k ↦ k / 2) n =
          c • {k : ℕ | k % 2 = r}.indicator (⇑ξ ∘ fun k ↦ k / 2) n
        by_cases hn : n % 2 = r
        · have hmem : n ∈ {k : ℕ | k % 2 = r} := hn
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]; rfl
        · have hnmem : n ∉ {k : ℕ | k % 2 = r} := hn
          rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hnmem, smul_zero] }
    1 fun ξ ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_eq_indicator_comp hinj fun _ ↦ rfl

/-- Entrywise evaluation of `modTwoShift r` on `ξ`. -/
@[simp, grind =] theorem modTwoShift_apply (r : ℕ) (ξ : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    modTwoShift r ξ n = if n % 2 = r then ξ (n / 2) else 0 := by
  change ({k : ℕ | k % 2 = r}.indicator (⇑ξ ∘ fun k ↦ k / 2)) n = _
  by_cases hn : n % 2 = r <;> simp [hn]

/-- Even shift $S_0$ on $\ell^2(\mathbb{N}, \mathbb{C})$ placing $\xi_m$ at index $2m$. -/
noncomputable def evenShift : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := modTwoShift 0

/-- Definitional unfolding of `lp.evenShift`. -/
theorem evenShift_def : evenShift = modTwoShift 0 := rfl

/-- Odd shift $S_1$ on $\ell^2(\mathbb{N}, \mathbb{C})$ placing $\xi_m$ at index $2m + 1$. -/
noncomputable def oddShift : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := modTwoShift 1

/-- Definitional unfolding of `lp.oddShift`. -/
theorem oddShift_def : oddShift = modTwoShift 1 := rfl

/-- Entrywise evaluation of `evenShift` on `ξ`. -/
theorem evenShift_apply (ξ : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    evenShift ξ n = if n % 2 = 0 then ξ (n / 2) else 0 := modTwoShift_apply 0 ξ n

/-- Entrywise evaluation of `oddShift` on `ξ`. -/
theorem oddShift_apply (ξ : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    oddShift ξ n = if n % 2 = 1 then ξ (n / 2) else 0 := modTwoShift_apply 1 ξ n

/-- Evaluation of `evenShift` at an even index `2 * m`. -/
@[simp, grind =] theorem evenShift_apply_two_mul (ξ : lp (fun _ : ℕ ↦ ℂ) 2) (m : ℕ) :
    evenShift ξ (2 * m) = ξ m := by
  simp [evenShift_apply, Nat.mul_mod_right, Nat.mul_div_right _ zero_lt_two]

/-- Evaluation of `evenShift` at an odd index `2 * m + 1`. -/
@[simp, grind =] theorem evenShift_apply_two_mul_add_one (ξ : lp (fun _ : ℕ ↦ ℂ) 2) (m : ℕ) :
    evenShift ξ (2 * m + 1) = 0 := by simp [evenShift_apply]

/-- Evaluation of `oddShift` at an even index `2 * m`. -/
@[simp, grind =] theorem oddShift_apply_two_mul (ξ : lp (fun _ : ℕ ↦ ℂ) 2) (m : ℕ) :
    oddShift ξ (2 * m) = 0 := by simp [oddShift_apply]

/-- Evaluation of `oddShift` at an odd index `2 * m + 1`. -/
@[simp, grind =] theorem oddShift_apply_two_mul_add_one (ξ : lp (fun _ : ℕ ↦ ℂ) 2) (m : ℕ) :
    oddShift ξ (2 * m + 1) = ξ m := by
  have hm : (2 * m + 1) % 2 = 1 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp [oddShift_apply, hm, hdiv]

private noncomputable def compShiftAdj (g : ℕ → ℕ) (hg : (Set.univ : Set ℕ).InjOn g) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun η ↦ ⟨(Set.univ : Set ℕ).indicator (η ∘ g),
        Memℓp.indicator_comp (lp.memℓp η) hg⟩
      map_add' := fun ξ η ↦ by
        ext m; change (Set.univ : Set ℕ).indicator (⇑(ξ + η) ∘ g) m =
          (Set.univ : Set ℕ).indicator (⇑ξ ∘ g) m + (Set.univ : Set ℕ).indicator (⇑η ∘ g) m
        simp only [Set.indicator_of_mem (Set.mem_univ m)]; rfl
      map_smul' := fun c ξ ↦ by
        ext m; change (Set.univ : Set ℕ).indicator (⇑(c • ξ) ∘ g) m =
          c • (Set.univ : Set ℕ).indicator (⇑ξ ∘ g) m
        simp only [Set.indicator_of_mem (Set.mem_univ m)]; rfl }
    1 fun η ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_eq_indicator_comp hg fun _ ↦ rfl

private lemma compShiftAdj_apply (g : ℕ → ℕ) (hg : (Set.univ : Set ℕ).InjOn g)
    (η : lp (fun _ : ℕ ↦ ℂ) 2) (m : ℕ) : (compShiftAdj g hg η : ℕ → ℂ) m = η (g m) :=
  Set.indicator_of_mem (Set.mem_univ m) (⇑η ∘ g)

private noncomputable def evenShiftAdj : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  compShiftAdj (fun m ↦ 2 * m) fun a _ b _ h ↦ by change 2 * a = 2 * b at h; omega

private noncomputable def oddShiftAdj : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  compShiftAdj (fun m ↦ 2 * m + 1) fun a _ b _ h ↦ by change 2 * a + 1 = 2 * b + 1 at h; omega

private lemma evenShiftAdj_apply (η : lp (fun _ : ℕ ↦ ℂ) 2) (m : ℕ) :
    (evenShiftAdj η : ℕ → ℂ) m = η (2 * m) := compShiftAdj_apply _ _ η m

private lemma oddShiftAdj_apply (η : lp (fun _ : ℕ ↦ ℂ) 2) (m : ℕ) :
    (oddShiftAdj η : ℕ → ℂ) m = η (2 * m + 1) := compShiftAdj_apply _ _ η m

private lemma star_evenShift_eq : star evenShift = evenShiftAdj := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]; intro η ξ
  have he : HasSum (fun m ↦ ⟪η (2 * m), evenShift ξ (2 * m)⟫_ℂ) ⟪evenShiftAdj η, ξ⟫_ℂ := by
    convert lp.hasSum_inner (evenShiftAdj η) ξ using 1
    exact funext fun m ↦ congrArg₂ (inner ℂ) (evenShiftAdj_apply η m).symm
      (evenShift_apply_two_mul ξ m)
  have ho : HasSum (fun m ↦ ⟪η (2 * m + 1), evenShift ξ (2 * m + 1)⟫_ℂ) 0 := by
    convert (hasSum_zero : HasSum (fun _ : ℕ ↦ (0 : ℂ)) 0) using 1
    exact funext fun m ↦ by rw [evenShift_apply_two_mul_add_one, inner_zero_right]
  rw [lp.inner_eq_tsum]; exact ((he.even_add_odd ho).tsum_eq.trans (add_zero _)).symm

private lemma star_oddShift_eq : star oddShift = oddShiftAdj := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]; intro η ξ
  have he : HasSum (fun m ↦ ⟪η (2 * m), oddShift ξ (2 * m)⟫_ℂ) 0 := by
    convert (hasSum_zero : HasSum (fun _ : ℕ ↦ (0 : ℂ)) 0) using 1
    exact funext fun m ↦ by rw [oddShift_apply_two_mul, inner_zero_right]
  have ho : HasSum (fun m ↦ ⟪η (2 * m + 1), oddShift ξ (2 * m + 1)⟫_ℂ) ⟪oddShiftAdj η, ξ⟫_ℂ := by
    convert lp.hasSum_inner (oddShiftAdj η) ξ using 1
    exact funext fun m ↦ congrArg₂ (inner ℂ) (oddShiftAdj_apply η m).symm
      (oddShift_apply_two_mul_add_one ξ m)
  rw [lp.inner_eq_tsum]; exact ((he.even_add_odd ho).tsum_eq.trans (zero_add _)).symm

/-- Entrywise evaluation of the adjoint `star evenShift` on `η`. -/
@[simp, grind =] theorem star_evenShift_apply (η : lp (fun _ : ℕ ↦ ℂ) 2) (m : ℕ) :
    (star evenShift) η m = η (2 * m) := by rw [star_evenShift_eq]; exact evenShiftAdj_apply η m

/-- Entrywise evaluation of the adjoint `star oddShift` on `η`. -/
@[simp, grind =] theorem star_oddShift_apply (η : lp (fun _ : ℕ ↦ ℂ) 2) (m : ℕ) :
    (star oddShift) η m = η (2 * m + 1) := by rw [star_oddShift_eq]; exact oddShiftAdj_apply η m

/-- On $\ell^2(\mathbb{N}, \mathbb{C})$, `![evenShift, oddShift]` is a Cuntz family of size `2`. -/
theorem isCuntzFamily_evenShift_oddShift :
    StarAlgHom.IsCuntzFamily ![evenShift, oddShift] := by
  refine ⟨by omega, fun i j ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> (ext ξ m; simp [mul_apply_eq_comp])
  · rw [Fin.sum_univ_two]; ext ξ n
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      add_apply, mul_apply_eq_comp, one_apply_eq_self]
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · have h2 : n = 2 * (n / 2) := by omega
      nth_rw 1 [h2]; nth_rw 2 [h2]; nth_rw 3 [h2]; simp
    · have h2 : n = 2 * (n / 2) + 1 := by omega
      nth_rw 1 [h2]; nth_rw 2 [h2]; nth_rw 3 [h2]; simp

/-- Repeating `evenShift` twice on $\ell^2(\mathbb{N}, \mathbb{C})$ does not form a Cuntz family. -/
theorem not_isCuntzFamily_evenShift_evenShift :
    ¬ StarAlgHom.IsCuntzFamily ![evenShift, evenShift] := by
  intro hw; have h01 := hw.star_mul_eq 0 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    (by decide : (0 : Fin 2) ≠ 1), ↓reduceIte] at h01
  have happ := congrArg (fun u : lp (fun _ : ℕ ↦ ℂ) 2 ↦ u 0)
    (DFunLike.congr_fun h01 (lp.single 2 0 (1 : ℂ)))
  simp only [mul_apply_eq_comp, zero_apply, star_evenShift_apply, evenShift_apply_two_mul,
    lp.single_apply_self] at happ
  exact one_ne_zero happ
end lp

/-! ### Conjugate Equations, Frobenius Reciprocity, and Statistical Dimension Bound -/

namespace StarAlgHom
section ConjugateEquations
variable {K N : Type*} [CommSemiring K] [Semiring N] [StarRing N] [Algebra K N]
/-- `(R, Rbar)` solves the **Longo–Rehren conjugate equations** for `(ρ, ρbar)`. -/
def IsConjugateSolution (ρ ρbar : N →⋆ₐ[K] N) (R Rbar : N) : Prop :=
  IsIntertwiner (StarAlgHom.id K N) (ρbar.comp ρ) R ∧
    IsIntertwiner (StarAlgHom.id K N) (ρ.comp ρbar) Rbar ∧
    star Rbar * ρ R = 1 ∧ star R * ρbar Rbar = 1

/-- Definitional unfolding of `StarAlgHom.IsConjugateSolution`. -/
theorem isConjugateSolution_def (ρ ρbar : N →⋆ₐ[K] N) (R Rbar : N) :
    IsConjugateSolution ρ ρbar R Rbar = (IsIntertwiner (StarAlgHom.id K N) (ρbar.comp ρ) R ∧
      IsIntertwiner (StarAlgHom.id K N) (ρ.comp ρbar) Rbar ∧
      star Rbar * ρ R = 1 ∧ star R * ρbar Rbar = 1) := rfl

/-- Defining equivalence for `StarAlgHom.IsConjugateSolution`. -/
@[simp, grind =] theorem isConjugateSolution_iff {ρ ρbar : N →⋆ₐ[K] N} {R Rbar : N} :
    IsConjugateSolution ρ ρbar R Rbar ↔ IsIntertwiner (StarAlgHom.id K N) (ρbar.comp ρ) R ∧
      IsIntertwiner (StarAlgHom.id K N) (ρ.comp ρbar) Rbar ∧
      star Rbar * ρ R = 1 ∧ star R * ρbar Rbar = 1 := Iff.rfl

/-- A conjugate solution satisfies $R \in \mathrm{Hom}(\mathrm{id}_N, \bar{\rho} \circ \rho)$. -/
theorem IsConjugateSolution.intertwiner_right {ρ ρbar : N →⋆ₐ[K] N} {R Rbar : N}
    (h : IsConjugateSolution ρ ρbar R Rbar) :
    IsIntertwiner (StarAlgHom.id K N) (ρbar.comp ρ) R := h.1

/-- A conjugate solution satisfies
$\bar{R} \in \mathrm{Hom}(\mathrm{id}_N, \rho \circ \bar{\rho})$. -/
theorem IsConjugateSolution.intertwiner_left {ρ ρbar : N →⋆ₐ[K] N} {R Rbar : N}
    (h : IsConjugateSolution ρ ρbar R Rbar) :
    IsIntertwiner (StarAlgHom.id K N) (ρ.comp ρbar) Rbar := h.2.1

/-- Left conjugate identity `star Rbar * ρ R = 1`. -/
theorem IsConjugateSolution.star_left_mul_apply {ρ ρbar : N →⋆ₐ[K] N} {R Rbar : N}
    (h : IsConjugateSolution ρ ρbar R Rbar) : star Rbar * ρ R = 1 := h.2.2.1

/-- Right conjugate identity `star R * ρbar Rbar = 1`. -/
theorem IsConjugateSolution.star_right_mul_apply {ρ ρbar : N →⋆ₐ[K] N} {R Rbar : N}
    (h : IsConjugateSolution ρ ρbar R Rbar) : star R * ρbar Rbar = 1 := h.2.2.2

/-- Symmetry of conjugate solutions swapping `(ρ, R)` and `(ρbar, Rbar)`. -/
theorem IsConjugateSolution.symm {ρ ρbar : N →⋆ₐ[K] N} {R Rbar : N}
    (h : IsConjugateSolution ρ ρbar R Rbar) : IsConjugateSolution ρbar ρ Rbar R :=
  ⟨h.intertwiner_left, h.intertwiner_right, h.star_right_mul_apply, h.star_left_mul_apply⟩

/-- Adjoint conjugate identity `ρbar (star Rbar) * R = 1`. -/
theorem IsConjugateSolution.apply_star_left_mul {ρ ρbar : N →⋆ₐ[K] N} {R Rbar : N}
    (h : IsConjugateSolution ρ ρbar R Rbar) : ρbar (star Rbar) * R = 1 := by
  simpa only [star_mul, ← map_star, star_star, star_one] using congrArg star h.star_right_mul_apply

/-- Adjoint conjugate identity `ρ (star R) * Rbar = 1`. -/
theorem IsConjugateSolution.apply_star_right_mul {ρ ρbar : N →⋆ₐ[K] N} {R Rbar : N}
    (h : IsConjugateSolution ρ ρbar R Rbar) : ρ (star R) * Rbar = 1 := h.symm.apply_star_left_mul

/-- **Frobenius reciprocity** `Hom(ρ ∘ α, β) ≃ₗ[K] Hom(α, ρbar ∘ β)` (`T ↦ ρbar T * R`). -/
def frobeniusReciprocityEquiv {ρ ρbar : N →⋆ₐ[K] N} {R Rbar : N}
    (h : IsConjugateSolution ρ ρbar R Rbar) (α β : N →⋆ₐ[K] N) :
    intertwinerSubmodule (ρ.comp α) β ≃ₗ[K] intertwinerSubmodule α (ρbar.comp β) where
  toFun T := ⟨ρbar T.val * R, fun a ↦ by
    have hT : T.val * ρ (α a) = β a * T.val := T.property a
    calc (ρbar T.val * R) * α a = ρbar T.val * (R * α a) := mul_assoc _ _ _
      _ = ρbar T.val * (ρbar (ρ (α a)) * R) := by rw [h.intertwiner_right.id_left (α a)]; rfl
      _ = ρbar (T.val * ρ (α a)) * R := by rw [← mul_assoc, ← map_mul]
      _ = ρbar (β a) * (ρbar T.val * R) := by rw [hT, map_mul, mul_assoc]⟩
  invFun S := ⟨star Rbar * ρ S.val, fun a ↦ by
    have hS : S.val * α a = ρbar (β a) * S.val := S.property a
    have hRb : star Rbar * ρ (ρbar (β a)) = β a * star Rbar := h.intertwiner_left.star_id_left (β a)
    calc (star Rbar * ρ S.val) * ρ (α a) = star Rbar * ρ (S.val * α a) := by
          rw [mul_assoc, ← map_mul]
      _ = (star Rbar * ρ (ρbar (β a))) * ρ S.val := by rw [hS, map_mul, ← mul_assoc]
      _ = β a * (star Rbar * ρ S.val) := by rw [hRb, mul_assoc]⟩
  left_inv T := Subtype.ext <| by
    have hRb : star Rbar * ρ (ρbar T.val) = T.val * star Rbar :=
      h.intertwiner_left.star_id_left T.val
    calc star Rbar * ρ (ρbar T.val * R)
      _ = (star Rbar * ρ (ρbar T.val)) * ρ R := by rw [map_mul, ← mul_assoc]
      _ = T.val := by rw [hRb, mul_assoc, h.star_left_mul_apply, mul_one]
  right_inv S := Subtype.ext <| by
    have hR_int : ρbar (ρ S.val) * R = R * S.val := (h.intertwiner_right.id_left S.val).symm
    calc ρbar (star Rbar * ρ S.val) * R
      _ = ρbar (star Rbar) * (ρbar (ρ S.val) * R) := by rw [map_mul, mul_assoc]
      _ = S.val := by rw [hR_int, ← mul_assoc, h.apply_star_left_mul, one_mul]
  map_add' _ _ := Subtype.ext <| by simp only [Submodule.coe_add, map_add, add_mul]
  map_smul' _ _ := Subtype.ext <| by
    simp only [SetLike.val_smul, map_smul, Algebra.smul_mul_assoc, RingHom.id_apply]

/-- Underlying element of `frobeniusReciprocityEquiv h α β T`. -/
@[simp, grind =] theorem coe_frobeniusReciprocityEquiv_apply {ρ ρbar : N →⋆ₐ[K] N} {R Rbar : N}
    (h : IsConjugateSolution ρ ρbar R Rbar) (α β : N →⋆ₐ[K] N)
    (T : intertwinerSubmodule (ρ.comp α) β) :
    (frobeniusReciprocityEquiv h α β T : N) = ρbar T * R := rfl

/-- Underlying element of `(frobeniusReciprocityEquiv h α β).symm S`. -/
@[simp, grind =] theorem coe_frobeniusReciprocityEquiv_symm_apply {ρ ρbar : N →⋆ₐ[K] N} {R Rbar : N}
    (h : IsConjugateSolution ρ ρbar R Rbar) (α β : N →⋆ₐ[K] N)
    (S : intertwinerSubmodule α (ρbar.comp β)) :
    ((frobeniusReciprocityEquiv h α β).symm S : N) = star Rbar * ρ S := rfl
end ConjugateEquations
section StandardLeftInverse
variable {N : Type*} [CStarAlgebra N]
private lemma norm_eq_sqrt_of_star_mul_self_eq_smul_one [Nontrivial N] {v : N} {d : ℝ}
    (hd : 0 ≤ d) (hv : star v * v = (d : ℂ) • 1) : ‖v‖ = Real.sqrt d := by
  have hsq : ‖v‖ ^ 2 = d := by
    rw [sq, ← CStarRing.norm_star_mul_self, hv, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hd, norm_one, mul_one]
  rw [← hsq, Real.sqrt_sq (norm_nonneg v)]

/-- If `R* R = d₁ • 1` and `Rbar* Rbar = d₂ • 1` (`d₁, d₂ > 0`), `‖R‖ * ‖Rbar‖ = √(d₁ * d₂)`. -/
theorem IsConjugateSolution.norm_mul_norm_eq_sqrt [Nontrivial N] {R Rbar : N}
    {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hR : star R * R = (d₁ : ℂ) • 1) (hRbar : star Rbar * Rbar = (d₂ : ℂ) • 1) :
    ‖R‖ * ‖Rbar‖ = Real.sqrt (d₁ * d₂) := by
  rw [norm_eq_sqrt_of_star_mul_self_eq_smul_one hd₁.le hR,
    norm_eq_sqrt_of_star_mul_self_eq_smul_one hd₂.le hRbar, ← Real.sqrt_mul hd₁.le]
section Ordered
variable [PartialOrder N] [StarOrderedRing N]
/-- The **standard left inverse** `ϕ_ρ(x) = d₁⁻¹ R* ρbar(x) R` as a positive `ℂ`-linear map. -/
noncomputable def standardLeftInverse (ρbar : N →⋆ₐ[ℂ] N) (R : N) {d₁ : ℝ} (hd₁ : 0 < d₁) :
    N →ₚ[ℂ] N :=
  PositiveLinearMap.mk₀
    { toFun := fun x ↦ (d₁ : ℂ)⁻¹ • (star R * ρbar x * R)
      map_add' := fun _ _ ↦ by rw [map_add, mul_add, add_mul, smul_add]
      map_smul' := fun _ _ ↦ by
        simp only [map_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, RingHom.id_apply]
        exact smul_comm _ _ _ }
    fun x hx ↦ by
      change 0 ≤ (d₁ : ℂ)⁻¹ • (star R * ρbar x * R)
      have hρx : 0 ≤ ρbar x := by simpa only [map_zero] using OrderHomClass.mono ρbar hx
      rw [← Complex.ofReal_inv, Complex.coe_smul]
      exact smul_nonneg (inv_nonneg.mpr hd₁.le) (star_left_conjugate_nonneg hρx R)

/-- Evaluation of `standardLeftInverse ρbar R hd₁` on `x`. -/
@[simp, grind =] theorem standardLeftInverse_apply (ρbar : N →⋆ₐ[ℂ] N) (R : N) {d₁ : ℝ}
    (hd₁ : 0 < d₁) (x : N) :
    standardLeftInverse ρbar R hd₁ x = (d₁ : ℂ)⁻¹ • (star R * ρbar x * R) := rfl

/-- When `R* R = d₁ • 1` (`d₁ > 0`), `standardLeftInverse` is unital (`ϕ_ρ(1) = 1`). -/
theorem standardLeftInverse_one (ρbar : N →⋆ₐ[ℂ] N) {R : N} {d₁ : ℝ} (hd₁ : 0 < d₁)
    (hR : star R * R = (d₁ : ℂ) • 1) : standardLeftInverse ρbar R hd₁ 1 = 1 := by
  have hd : (d₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd₁.ne'
  rw [standardLeftInverse_apply, map_one, mul_one, hR, smul_smul, inv_mul_cancel₀ hd, one_smul]

/-- For `R ∈ Hom(id_N, ρbar ∘ ρ)`, `ϕ_ρ(ρ(a) * x * ρ(b)) = a * ϕ_ρ(x) * b`. -/
theorem standardLeftInverse_mul_left_right {ρ ρbar : N →⋆ₐ[ℂ] N} {R : N}
    (hR_int : IsIntertwiner (StarAlgHom.id ℂ N) (ρbar.comp ρ) R) {d₁ : ℝ} (hd₁ : 0 < d₁)
    (a x b : N) :
    standardLeftInverse ρbar R hd₁ (ρ a * x * ρ b) =
      a * standardLeftInverse ρbar R hd₁ x * b := by
  rw [standardLeftInverse_apply, standardLeftInverse_apply]
  have hl : star R * ρbar (ρ a) = a * star R := hR_int.star_id_left a
  have hr : ρbar (ρ b) * R = R * b := (hR_int.id_left b).symm
  calc (d₁ : ℂ)⁻¹ • (star R * ρbar (ρ a * x * ρ b) * R)
    _ = (d₁ : ℂ)⁻¹ • ((star R * ρbar (ρ a)) * ρbar x * (ρbar (ρ b) * R)) := by
      simp only [map_mul, mul_assoc]
    _ = a * ((d₁ : ℂ)⁻¹ • (star R * ρbar x * R)) * b := by
      rw [hl, hr]; simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_assoc]

/-- The standard left inverse `ϕ_ρ` bundled as a `TauCeti.CStarConditionalExpectation ρ`. -/
noncomputable def standardLeftInverseExpectation {ρ ρbar : N →⋆ₐ[ℂ] N} {R : N}
    (hR_int : IsIntertwiner (StarAlgHom.id ℂ N) (ρbar.comp ρ) R) {d₁ : ℝ} (hd₁ : 0 < d₁)
    (hR : star R * R = (d₁ : ℂ) • 1) : TauCeti.CStarConditionalExpectation ρ where
  toPositiveLinearMap := standardLeftInverse ρbar R hd₁
  map_one' := standardLeftInverse_one ρbar hd₁ hR
  map_mul_left' a x := by
    simpa only [map_one, mul_one] using standardLeftInverse_mul_left_right hR_int hd₁ a x 1
  map_mul_right' x b := by
    simpa only [map_one, one_mul] using standardLeftInverse_mul_left_right hR_int hd₁ 1 x b

/-- Evaluation of `standardLeftInverseExpectation` on `x`. -/
@[simp, grind =] theorem standardLeftInverseExpectation_apply {ρ ρbar : N →⋆ₐ[ℂ] N} {R : N}
    (hR_int : IsIntertwiner (StarAlgHom.id ℂ N) (ρbar.comp ρ) R) {d₁ : ℝ} (hd₁ : 0 < d₁)
    (hR : star R * R = (d₁ : ℂ) • 1) (x : N) :
    standardLeftInverseExpectation hR_int hd₁ hR x = (d₁ : ℂ)⁻¹ • (star R * ρbar x * R) := rfl

/-- The standard left inverse retracts `ρ`: `ϕ_ρ(ρ a) = a`. -/
theorem standardLeftInverse_apply_self {ρ ρbar : N →⋆ₐ[ℂ] N} {R : N}
    (hR_int : IsIntertwiner (StarAlgHom.id ℂ N) (ρbar.comp ρ) R) {d₁ : ℝ} (hd₁ : 0 < d₁)
    (hR : star R * R = (d₁ : ℂ) • 1) (a : N) :
    standardLeftInverse ρbar R hd₁ (ρ a) = a :=
  (standardLeftInverseExpectation hR_int hd₁ hR).map_inclusion a

/-- Any `ρ` admitting `R ∈ Hom(id_N, ρbar ∘ ρ)` with `R* R = d₁ • 1` (`d₁ > 0`) is injective. -/
theorem IsConjugateSolution.injective_left {ρ ρbar : N →⋆ₐ[ℂ] N} {R Rbar : N}
    (h : IsConjugateSolution ρ ρbar R Rbar) {d₁ : ℝ} (hd₁ : 0 < d₁)
    (hR : star R * R = (d₁ : ℂ) • 1) : Function.Injective ρ :=
  (standardLeftInverseExpectation h.intertwiner_right hd₁ hR).inclusion_injective

/-- Any normalized conjugate solution on a nontrivial unital `C*`-algebra has `1 ≤ ‖R‖ * ‖Rbar‖`. -/
theorem IsConjugateSolution.one_le_norm_mul_norm [Nontrivial N] {ρ ρbar : N →⋆ₐ[ℂ] N} {R Rbar : N}
    (h : IsConjugateSolution ρ ρbar R Rbar) {d₁ : ℝ} (hd₁ : 0 < d₁)
    (hR : star R * R = (d₁ : ℂ) • 1) : 1 ≤ ‖R‖ * ‖Rbar‖ := by
  have hinj : Function.Injective ρ := h.injective_left hd₁ hR
  calc (1 : ℝ) = ‖(1 : N)‖ := norm_one.symm
    _ = ‖star Rbar * ρ R‖ := by rw [h.star_left_mul_apply]
    _ ≤ ‖star Rbar‖ * ‖ρ R‖ := norm_mul_le _ _
    _ = ‖R‖ * ‖Rbar‖ := by rw [norm_star, NonUnitalStarAlgHom.norm_map ρ hinj R, mul_comm]

/-- **Statistical dimension lower bound**: `1 ≤ d₁ * d₂` for normalized conjugate solutions. -/
theorem IsConjugateSolution.one_le_mul_degree [Nontrivial N] {ρ ρbar : N →⋆ₐ[ℂ] N} {R Rbar : N}
    (h : IsConjugateSolution ρ ρbar R Rbar) {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hR : star R * R = (d₁ : ℂ) • 1) (hRbar : star Rbar * Rbar = (d₂ : ℂ) • 1) :
    1 ≤ d₁ * d₂ := by
  have h1 : 1 ≤ Real.sqrt (d₁ * d₂) := by
    rw [← IsConjugateSolution.norm_mul_norm_eq_sqrt hd₁ hd₂ hR hRbar]
    exact h.one_le_norm_mul_norm hd₁ hR
  linarith [(Real.le_sqrt zero_le_one (mul_pos hd₁ hd₂).le).mp h1]
end Ordered
end StandardLeftInverse

/-! ### Frobenius $Q$-Systems and Crossed-Module Reconstruction $M_{\mathcal{Q}}$ -/

section FrobeniusQSystem
variable {N : Type*} [Ring N] [StarRing N] [Algebra ℂ N]
/-- `(θ, w, x)` on `N` is a **Frobenius `Q`-system** of positive parameters `(d₁, d₂)`. -/
def IsFrobeniusQSystem (θ : N →⋆ₐ[ℂ] N) (w x : N) (d₁ d₂ : ℝ) : Prop :=
  0 < d₁ ∧ 0 < d₂ ∧ IsIntertwiner (StarAlgHom.id ℂ N) θ w ∧ IsIntertwiner θ (θ.comp θ) x ∧
    θ x * x = x * x ∧ star w * x = 1 ∧ θ (star w) * x = 1 ∧ θ (star x) * x = x * star x ∧
    x * star x = star x * θ x ∧ star w * w = (d₁ : ℂ) • 1 ∧ star x * x = (d₂ : ℂ) • 1

/-- Definitional unfolding of `StarAlgHom.IsFrobeniusQSystem`. -/
theorem isFrobeniusQSystem_def (θ : N →⋆ₐ[ℂ] N) (w x : N) (d₁ d₂ : ℝ) :
    IsFrobeniusQSystem θ w x d₁ d₂ =
      (0 < d₁ ∧ 0 < d₂ ∧ IsIntertwiner (StarAlgHom.id ℂ N) θ w ∧ IsIntertwiner θ (θ.comp θ) x ∧
        θ x * x = x * x ∧ star w * x = 1 ∧ θ (star w) * x = 1 ∧ θ (star x) * x = x * star x ∧
        x * star x = star x * θ x ∧ star w * w = (d₁ : ℂ) • 1 ∧ star x * x = (d₂ : ℂ) • 1) := rfl

/-- Defining equivalence for `StarAlgHom.IsFrobeniusQSystem`. -/
@[simp, grind =] theorem isFrobeniusQSystem_iff {θ : N →⋆ₐ[ℂ] N} {w x : N} {d₁ d₂ : ℝ} :
    IsFrobeniusQSystem θ w x d₁ d₂ ↔
      0 < d₁ ∧ 0 < d₂ ∧ IsIntertwiner (StarAlgHom.id ℂ N) θ w ∧ IsIntertwiner θ (θ.comp θ) x ∧
        θ x * x = x * x ∧ star w * x = 1 ∧ θ (star w) * x = 1 ∧ θ (star x) * x = x * star x ∧
        x * star x = star x * θ x ∧ star w * w = (d₁ : ℂ) • 1 ∧ star x * x = (d₂ : ℂ) • 1 :=
  Iff.rfl
namespace IsFrobeniusQSystem
variable {θ : N →⋆ₐ[ℂ] N} {w x : N} {d₁ d₂ : ℝ}
/-- Positivity of the first parameter `d₁` of a Frobenius `Q`-system. -/
theorem d₁_pos (hq : IsFrobeniusQSystem θ w x d₁ d₂) : 0 < d₁ := hq.1

/-- Positivity of the second parameter `d₂` of a Frobenius `Q`-system. -/
theorem d₂_pos (hq : IsFrobeniusQSystem θ w x d₁ d₂) : 0 < d₂ := hq.2.1

/-- The unit isometry `w` intertwines `id_N` and `θ`. -/
theorem intertwiner_w (hq : IsFrobeniusQSystem θ w x d₁ d₂) :
    IsIntertwiner (StarAlgHom.id ℂ N) θ w := hq.2.2.1

/-- The comultiplication `x` intertwines `θ` and `θ ∘ θ`. -/
theorem intertwiner_x (hq : IsFrobeniusQSystem θ w x d₁ d₂) :
    IsIntertwiner θ (θ.comp θ) x := hq.2.2.2.1

/-- Coassociativity `θ x * x = x * x` of a Frobenius `Q`-system. -/
theorem coassoc (hq : IsFrobeniusQSystem θ w x d₁ d₂) : θ x * x = x * x := hq.2.2.2.2.1

/-- Left counitality `star w * x = 1` of a Frobenius `Q`-system. -/
theorem star_w_mul_x (hq : IsFrobeniusQSystem θ w x d₁ d₂) : star w * x = 1 := hq.2.2.2.2.2.1

/-- Right counitality `θ (star w) * x = 1` of a Frobenius `Q`-system. -/
theorem map_star_w_mul_x (hq : IsFrobeniusQSystem θ w x d₁ d₂) :
    θ (star w) * x = 1 := hq.2.2.2.2.2.2.1

/-- Left Frobenius identity `θ (star x) * x = x * star x` of a Frobenius `Q`-system. -/
theorem frobenius_left (hq : IsFrobeniusQSystem θ w x d₁ d₂) :
    θ (star x) * x = x * star x := hq.2.2.2.2.2.2.2.1

/-- Right Frobenius identity `x * star x = star x * θ x` of a Frobenius `Q`-system. -/
theorem frobenius_right (hq : IsFrobeniusQSystem θ w x d₁ d₂) :
    x * star x = star x * θ x := hq.2.2.2.2.2.2.2.2.1

/-- Normalization `star w * w = (d₁ : ℂ) • 1` of a Frobenius `Q`-system. -/
theorem star_w_mul_w (hq : IsFrobeniusQSystem θ w x d₁ d₂) :
    star w * w = (d₁ : ℂ) • 1 := hq.2.2.2.2.2.2.2.2.2.1

/-- Normalization `star x * x = (d₂ : ℂ) • 1` of a Frobenius `Q`-system. -/
theorem star_x_mul_x (hq : IsFrobeniusQSystem θ w x d₁ d₂) :
    star x * x = (d₂ : ℂ) • 1 := hq.2.2.2.2.2.2.2.2.2.2

/-- Adjoint left counitality `star x * w = 1` of a Frobenius `Q`-system. -/
theorem star_x_mul_w (hq : IsFrobeniusQSystem θ w x d₁ d₂) : star x * w = 1 := by
  simpa only [star_mul, star_star, star_one] using congrArg star hq.star_w_mul_x

/-- Adjoint right counitality `star x * θ w = 1` of a Frobenius `Q`-system. -/
theorem star_x_mul_map_w (hq : IsFrobeniusQSystem θ w x d₁ d₂) : star x * θ w = 1 := by
  simpa only [star_mul, ← map_star, star_star, star_one] using congrArg star hq.map_star_w_mul_x

/-- Adjoint coassociativity `star x * θ (star x) = star x * star x` of a Frobenius `Q`-system. -/
theorem star_coassoc (hq : IsFrobeniusQSystem θ w x d₁ d₂) :
    star x * θ (star x) = star x * star x := by
  simpa only [star_mul, ← map_star] using congrArg star hq.coassoc

/-- Fundamental cancellation identity `w* x* θ(θ(a) x w) = a` of a Frobenius `Q`-system. -/
theorem cancel_theta_mul_x_mul_w (hq : IsFrobeniusQSystem θ w x d₁ d₂) (a : N) :
    star w * star x * θ (θ a * x * w) = a := by
  calc star w * star x * θ (θ a * x * w)
    _ = star w * (star x * θ (θ a)) * θ x * θ w := by simp only [map_mul, mul_assoc]
    _ = (star w * θ a) * (star x * θ x) * θ w := by
      rw [hq.intertwiner_x.star_comp_right a]; simp only [mul_assoc]
    _ = a * (star w * x) * (star x * θ w) := by
      rw [hq.intertwiner_w.star_id_left a, ← hq.frobenius_right]; simp only [mul_assoc]
    _ = a := by rw [hq.star_w_mul_x, hq.star_x_mul_map_w, mul_one, mul_one]
end IsFrobeniusQSystem
/-- Every normalized conjugate solution gives a Frobenius `Q`-system `(ρbar ∘ ρ, R, ρbar Rbar)`. -/
theorem IsConjugateSolution.isFrobeniusQSystem {ρ ρbar : N →⋆ₐ[ℂ] N} {R Rbar : N}
    (h : IsConjugateSolution ρ ρbar R Rbar) {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hR : star R * R = (d₁ : ℂ) • 1) (hRbar : star Rbar * Rbar = (d₂ : ℂ) • 1) :
    IsFrobeniusQSystem (ρbar.comp ρ) R (ρbar Rbar) d₁ d₂ := by
  have hfrob : (ρbar.comp ρ) (star (ρbar Rbar)) * ρbar Rbar = ρbar Rbar * star (ρbar Rbar) := by
    simpa only [map_mul, map_star, comp_apply] using
      (congrArg ρbar (h.intertwiner_left.id_left (star Rbar))).symm
  refine ⟨hd₁, hd₂, h.intertwiner_right, fun a ↦ ?_, ?_, h.star_right_mul_apply, ?_, hfrob, ?_,
    hR, ?_⟩
  · simpa only [map_mul, comp_apply] using congrArg ρbar (h.intertwiner_left.id_left (ρ a))
  · simpa only [map_mul, comp_apply] using congrArg ρbar (h.intertwiner_left.id_left Rbar).symm
  · change ρbar (ρ (star R)) * ρbar Rbar = 1; rw [← map_mul, h.apply_star_right_mul, map_one]
  · change ρbar Rbar * star (ρbar Rbar) = star (ρbar Rbar) * ρbar (ρ (ρbar Rbar))
    simpa only [comp_apply, star_mul, ← map_star, star_star] using (congrArg star hfrob).symm
  · rw [← map_star, ← map_mul, hRbar, map_smul, map_one]

/-- Every Cuntz family `w` gives a symmetric conjugate solution `R = ∑ i, w i ^ 2` of degree `k`. -/
theorem IsCuntzFamily.isConjugateSolution {k : ℕ} {w : Fin k → N} (hw : IsCuntzFamily w) :
    let ρ := cuntzDirectSum hw (fun _ ↦ StarAlgHom.id ℂ N)
    let R := ∑ i : Fin k, w i ^ 2
    IsConjugateSolution ρ ρ R R ∧ star R * R = ((k : ℝ) : ℂ) • 1 := by
  intro ρ R; have hρ (a : N) : ρ a = ∑ i : Fin k, w i * a * star (w i) := rfl
  have hwiR (i : Fin k) : star (w i) * R = w i := by
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rw [sq, ← mul_assoc, hw.star_mul_self i, one_mul]
    · intro l _ hli; rw [sq, ← mul_assoc, hw.star_mul_of_ne hli.symm, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hRwj (j : Fin k) : star R * w j = star (w j) := by
    calc star R * w j = star (star (w j) * R) := by rw [star_mul, star_star]
      _ = star (w j) := by rw [hwiR j]
  have hint : IsIntertwiner (StarAlgHom.id ℂ N) (ρ.comp ρ) R := fun a ↦ by
    change R * a = ρ (ρ a) * R; symm
    calc ρ (ρ a) * R
      _ = ∑ i : Fin k, w i * ((∑ j : Fin k, w j * a * star (w j)) * (star (w i) * R)) := by
        rw [hρ, hρ, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by simp only [mul_assoc]
      _ = ∑ i : Fin k, w i * (w i * a) := Finset.sum_congr rfl fun i _ ↦ by
        rw [hwiR i, Finset.sum_mul, Finset.sum_eq_single i]
        · rw [mul_assoc, hw.star_mul_self i, mul_one]
        · intro j _ hji; rw [mul_assoc, hw.star_mul_of_ne hji, mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      _ = R * a := by simp only [R, sq, Finset.sum_mul, mul_assoc]
  have hconj : star R * ρ R = 1 := by
    calc star R * ρ R
      _ = ∑ j : Fin k, ((star R * w j) * R) * star (w j) := by
        rw [hρ, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp only [mul_assoc]
      _ = ∑ j : Fin k, w j * star (w j) := Finset.sum_congr rfl fun j _ ↦ by rw [hRwj j, hwiR j]
      _ = 1 := hw.sum_mul_star
  have hnorm : star R * R = ((k : ℝ) : ℂ) • 1 := by
    have hRstar : star R = ∑ i : Fin k, star (w i) * star (w i) := by
      rw [star_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [sq, star_mul]
    calc star R * R
      _ = ∑ i : Fin k, star (w i) * (star (w i) * R) := by
        rw [hRstar, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by simp only [mul_assoc]
      _ = ∑ _i : Fin k, (1 : N) := Finset.sum_congr rfl fun i _ ↦ by
        rw [hwiR i, hw.star_mul_self i]
      _ = ((k : ℝ) : ℂ) • 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
          Complex.ofReal_natCast]
  exact ⟨⟨hint, hint, hconj, hconj⟩, hnorm⟩

/-- Every Cuntz family `w : Fin k → N` induces a Frobenius `Q`-system of parameters `(k, k)`. -/
theorem IsCuntzFamily.isFrobeniusQSystem {k : ℕ} {w : Fin k → N} (hw : IsCuntzFamily w) :
    let ρ := cuntzDirectSum hw (fun _ ↦ StarAlgHom.id ℂ N)
    let R := ∑ i : Fin k, w i ^ 2
    IsFrobeniusQSystem (ρ.comp ρ) R (ρ R) k k := by
  obtain ⟨hconj, hnorm⟩ := hw.isConjugateSolution
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hw.one_le)
  exact hconj.isFrobeniusQSystem hk hk hnorm hnorm

/-- The identity tuple `(id_N, 1, 1)` is a Frobenius `Q`-system of parameters `(1, 1)`. -/
theorem isFrobeniusQSystem_id : IsFrobeniusQSystem (StarAlgHom.id ℂ N) 1 1 1 1 :=
  ⟨zero_lt_one, zero_lt_one, IsIntertwiner.one _, fun _ ↦ by simp, by simp, by simp, by simp,
    by simp, by simp, by simp, by simp⟩

/-- In a nontrivial unital `⋆`-algebra over `ℂ`, `(id_N, 0, 1)` is not a Frobenius `Q`-system. -/
theorem not_isFrobeniusQSystem_zero_w [Nontrivial N] :
    ¬ IsFrobeniusQSystem (StarAlgHom.id ℂ N) 0 1 1 1 := fun hq ↦ by
  have h := hq.star_w_mul_x; rw [star_zero, zero_mul] at h; exact zero_ne_one h

/-- **Reconstructed crossed-module `⋆`-algebra** $M_{\mathcal{Q}}$ (`ofVal a = a \rtimes 1`). -/
@[ext]
structure QSystemAlgebra {θ : N →⋆ₐ[ℂ] N} {w x : N} {d₁ d₂ : ℝ}
    (hq : IsFrobeniusQSystem θ w x d₁ d₂) where
  /-- Construct the element $a \rtimes 1 \in M_{\mathcal{Q}}$ from $a \in N$. -/
  ofVal ::
  /-- Underlying coefficient $a \in N$ of $a \rtimes 1 \in M_{\mathcal{Q}}$. -/
  val : N
namespace QSystemAlgebra
variable {θ : N →⋆ₐ[ℂ] N} {w x : N} {d₁ d₂ : ℝ} {hq : IsFrobeniusQSystem θ w x d₁ d₂}
/-- Underlying bijection between `QSystemAlgebra hq` and `N`. -/
def equiv : QSystemAlgebra hq ≃ N := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Nontriviality of $M_{\mathcal{Q}}$ inherited from `N`. -/
instance instNontrivial [Nontrivial N] : Nontrivial (QSystemAlgebra hq) := equiv.nontrivial

/-- Additive group structure on $M_{\mathcal{Q}}$ inherited from $N$. -/
instance instAddCommGroup : AddCommGroup (QSystemAlgebra hq) := equiv.addCommGroup

/-- Scalar action on $M_{\mathcal{Q}}$ inherited from $N$. -/
instance instSMul {S : Type*} [SMul S N] : SMul S (QSystemAlgebra hq) := equiv.smul S

/-- Multiplicative identity $w^* \rtimes 1$ on $M_{\mathcal{Q}}$. -/
instance instOne : One (QSystemAlgebra hq) := ⟨⟨star w⟩⟩

/-- Crossed-module multiplication $(a \rtimes 1)(b \rtimes 1) = (a \theta(b) x) \rtimes 1$. -/
instance instMul : Mul (QSystemAlgebra hq) := ⟨fun a b ↦ ⟨a.val * θ b.val * x⟩⟩

/-- Involution $(a \rtimes 1)^* = (w^* x^* \theta(a^*)) \rtimes 1$ on $M_{\mathcal{Q}}$. -/
instance instStar : Star (QSystemAlgebra hq) := ⟨fun a ↦ ⟨star w * star x * θ (star a.val)⟩⟩

/-- Underlying coefficient of `0 : QSystemAlgebra hq`. -/
@[simp, grind =] theorem val_zero : (0 : QSystemAlgebra hq).val = 0 := rfl

/-- Underlying coefficient of a sum in `QSystemAlgebra hq`. -/
@[simp, grind =] theorem val_add (a b : QSystemAlgebra hq) : (a + b).val = a.val + b.val := rfl

/-- Underlying coefficient of a negation in `QSystemAlgebra hq`. -/
@[simp, grind =] theorem val_neg (a : QSystemAlgebra hq) : (-a).val = -a.val := rfl

/-- Underlying coefficient of a difference in `QSystemAlgebra hq`. -/
@[simp, grind =] theorem val_sub (a b : QSystemAlgebra hq) : (a - b).val = a.val - b.val := rfl

/-- Underlying coefficient of a scalar multiple in `QSystemAlgebra hq`. -/
@[simp, grind =] theorem val_smul {S : Type*} [SMul S N] (c : S) (a : QSystemAlgebra hq) :
    (c • a).val = c • a.val := rfl

/-- Underlying coefficient of `1 : QSystemAlgebra hq`. -/
@[simp, grind =] theorem val_one : (1 : QSystemAlgebra hq).val = star w := rfl

/-- Underlying coefficient of a product in `QSystemAlgebra hq`. -/
@[simp, grind =] theorem val_mul (a b : QSystemAlgebra hq) :
    (a * b).val = a.val * θ b.val * x := rfl

/-- Underlying coefficient of `star a` in `QSystemAlgebra hq`. -/
@[simp, grind =] theorem val_star (a : QSystemAlgebra hq) :
    (star a).val = star w * star x * θ (star a.val) := rfl

/-- Associative unital ring structure on $M_{\mathcal{Q}}$. -/
instance instRing : Ring (QSystemAlgebra hq) where
  __ := instAddCommGroup
  left_distrib _ _ _ := QSystemAlgebra.ext <| by
    simp only [val_mul, val_add, map_add, mul_add, add_mul]
  right_distrib _ _ _ := QSystemAlgebra.ext <| by simp only [val_mul, val_add, add_mul]
  zero_mul _ := QSystemAlgebra.ext <| by simp
  mul_zero _ := QSystemAlgebra.ext <| by simp
  mul_assoc a b c := QSystemAlgebra.ext <| by
    simp only [val_mul, map_mul]
    calc a.val * θ b.val * x * θ c.val * x
      _ = a.val * θ b.val * (x * θ c.val) * x := by simp only [mul_assoc]
      _ = a.val * θ b.val * θ (θ c.val) * (x * x) := by
        rw [hq.intertwiner_x.comp_right c.val]; simp only [mul_assoc]
      _ = a.val * (θ b.val * θ (θ c.val) * θ x) * x := by rw [← hq.coassoc]; simp only [mul_assoc]
  one_mul a := QSystemAlgebra.ext <| by
    simp only [val_mul, val_one]
    rw [hq.intertwiner_w.star_id_left a.val, mul_assoc, hq.star_w_mul_x, mul_one]
  mul_one a := QSystemAlgebra.ext <| by
    simp only [val_mul, val_one, mul_assoc, hq.map_star_w_mul_x, mul_one]
  natCast n := ⟨n • star w⟩
  natCast_zero := QSystemAlgebra.ext <| zero_smul ℕ _
  natCast_succ n := QSystemAlgebra.ext <| by
    change (n + 1) • star w = n • star w + star w; rw [add_nsmul, one_nsmul]
  intCast n := ⟨n • star w⟩
  intCast_ofNat n := QSystemAlgebra.ext <| natCast_zsmul (star w) n
  intCast_negSucc n := QSystemAlgebra.ext <| negSucc_zsmul (star w) n

/-- Complex algebra structure on $M_{\mathcal{Q}}$. -/
instance instAlgebra : Algebra ℂ (QSystemAlgebra hq) where
  smul := (· • ·)
  algebraMap :=
    { toFun := fun c ↦ ⟨c • star w⟩
      map_one' := QSystemAlgebra.ext <| one_smul ℂ _
      map_mul' := fun c d ↦ QSystemAlgebra.ext <| by
        simp only [val_mul, map_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
          mul_assoc, hq.map_star_w_mul_x, mul_one, mul_comm d c]
      map_zero' := QSystemAlgebra.ext <| zero_smul ℂ _
      map_add' := fun c d ↦ QSystemAlgebra.ext <| add_smul c d _ }
  commutes' c a := QSystemAlgebra.ext <| by
    change (c • star w) * θ a.val * x = a.val * θ (c • star w) * x
    calc (c • star w) * θ a.val * x
      _ = c • ((star w * θ a.val) * x) := by simp only [Algebra.smul_mul_assoc]
      _ = c • a.val := by
        rw [hq.intertwiner_w.star_id_left a.val, mul_assoc, hq.star_w_mul_x, mul_one]
      _ = c • (a.val * (θ (star w) * x)) := by rw [hq.map_star_w_mul_x, mul_one]
      _ = a.val * θ (c • star w) * x := by
        simp only [map_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_assoc]
  smul_def' c a := QSystemAlgebra.ext <| by
    change c • a.val = (c • star w) * θ a.val * x
    calc c • a.val = c • (a.val * (star w * x)) := by rw [hq.star_w_mul_x, mul_one]
      _ = c • ((star w * θ a.val) * x) := by
        rw [← mul_assoc, hq.intertwiner_w.star_id_left a.val]
      _ = (c • star w) * θ a.val * x := by simp only [Algebra.smul_mul_assoc]

/-- Involutive `⋆`-ring structure on $M_{\mathcal{Q}}$. -/
instance instStarRing : StarRing (QSystemAlgebra hq) where
  star_involutive a := QSystemAlgebra.ext <| by
    have hrew : star w * star x * θ (star a.val) = star (θ a.val * x * w) := by
      simp only [star_mul, ← map_star, mul_assoc]
    rw [val_star, val_star, hrew, star_star, hq.cancel_theta_mul_x_mul_w a.val]
  star_mul a b := QSystemAlgebra.ext <| by
    simp only [val_star, val_mul, star_mul, map_mul, ← map_star]
    have hw_comm : θ (star b.val) * θ (star w) = θ (star w) * θ (θ (star b.val)) := by
      rw [← map_mul, ← map_mul, hq.intertwiner_w.star_id_left (star b.val)]
    have hx1 : x * θ (star b.val) = θ (θ (star b.val)) * x :=
      hq.intertwiner_x.comp_right (star b.val)
    calc star w * star x * (θ (star x) * (θ (θ (star b.val)) * θ (star a.val)))
      _ = star w * (star x * θ (star x)) * θ (θ (star b.val)) * θ (star a.val) := by
        simp only [mul_assoc]
      _ = star w * star x * (star x * θ (θ (star b.val))) * θ (star a.val) := by
        rw [hq.star_coassoc]; simp only [mul_assoc]
      _ = star w * star x * (θ (star w) * x) * θ (star b.val) * star x * θ (star a.val) := by
        rw [hq.intertwiner_x.star_comp_right (star b.val), hq.map_star_w_mul_x, mul_one]
        simp only [mul_assoc]
      _ = star w * star x * θ (star w) * (x * θ (star b.val)) * star x * θ (star a.val) := by
        simp only [mul_assoc]
      _ = star w * star x * θ (star w) * θ (θ (star b.val)) * (x * star x) * θ (star a.val) := by
        rw [hx1]; simp only [mul_assoc]
      _ = star w * star x * (θ (star w) * θ (θ (star b.val))) * (θ (star x) * x) *
          θ (star a.val) := by rw [← hq.frobenius_left]; simp only [mul_assoc]
      _ = star w * star x * θ (star b.val) * θ (star w) * θ (star x) *
          (x * θ (star a.val)) := by rw [← hw_comm]; simp only [mul_assoc]
      _ = star w * star x * θ (star b.val) *
          (θ (star w) * θ (star x) * θ (θ (star a.val))) * x := by
        rw [hq.intertwiner_x.comp_right (star a.val)]; simp only [mul_assoc]
  star_add _ _ := QSystemAlgebra.ext <| by
    simp only [val_star, val_add, star_add, map_add, mul_add]

/-- Conjugate-linear scalar compatibility of the involution on $M_{\mathcal{Q}}$. -/
instance instStarModule [StarModule ℂ N] : StarModule ℂ (QSystemAlgebra hq) where
  star_smul _ _ := QSystemAlgebra.ext <| by
    simp only [val_star, val_smul, star_smul, map_smul, Algebra.mul_smul_comm]
end QSystemAlgebra
section ExtensionMaps
variable {θ : N →⋆ₐ[ℂ] N} {w x : N} {d₁ d₂ : ℝ}
/-- Canonical unital `⋆`-algebra inclusion $\iota_{\mathcal{Q}}(b) = (b w^*) \rtimes 1$. -/
def qSystemInclusion (hq : IsFrobeniusQSystem θ w x d₁ d₂) : N →⋆ₐ[ℂ] QSystemAlgebra hq where
  toFun b := ⟨b * star w⟩
  map_one' := QSystemAlgebra.ext <| one_mul _
  map_mul' b₁ b₂ := QSystemAlgebra.ext <| by
    change (b₁ * b₂) * star w = (b₁ * star w) * θ (b₂ * star w) * x
    calc (b₁ * b₂) * star w = b₁ * (b₂ * star w) * (θ (star w) * x) := by
          rw [hq.map_star_w_mul_x, mul_one, mul_assoc]
      _ = (b₁ * star w) * (θ b₂ * θ (star w)) * x := by
          rw [← hq.intertwiner_w.star_id_left b₂]; simp only [mul_assoc]
      _ = (b₁ * star w) * θ (b₂ * star w) * x := by rw [map_mul]
  map_zero' := QSystemAlgebra.ext <| zero_mul _
  map_add' _ _ := QSystemAlgebra.ext <| add_mul _ _ _
  commutes' c := QSystemAlgebra.ext <| by
    change algebraMap ℂ N c * star w = c • star w
    rw [Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc, one_mul]
  map_star' b := QSystemAlgebra.ext <| by
    change star b * star w = star w * star x * θ (star (b * star w))
    rw [star_mul, star_star, map_mul]
    have hw_b : θ w * θ (star b) = θ (θ (star b)) * θ w := by
      rw [← map_mul, ← map_mul, hq.intertwiner_w.id_left (star b)]
    have hx_b : θ (star b) * star x = star x * θ (θ (star b)) :=
      (hq.intertwiner_x.star_comp_right (star b)).symm
    calc star b * star w = (star b * star w) * (star x * θ w) := by
          rw [hq.star_x_mul_map_w, mul_one]
      _ = star w * (θ (star b) * star x) * θ w := by
          rw [← hq.intertwiner_w.star_id_left (star b)]; simp only [mul_assoc]
      _ = star w * star x * (θ w * θ (star b)) := by
          rw [hx_b]; simp only [mul_assoc, ← hw_b]

/-- Underlying coefficient of `qSystemInclusion hq b`. -/
@[simp, grind =] theorem val_qSystemInclusion (hq : IsFrobeniusQSystem θ w x d₁ d₂) (b : N) :
    (qSystemInclusion hq b).val = b * star w := rfl

/-- Left action formula $\iota_{\mathcal{Q}}(b)(a \rtimes 1) = (b a) \rtimes 1$. -/
theorem val_qSystemInclusion_mul (hq : IsFrobeniusQSystem θ w x d₁ d₂) (b : N)
    (z : QSystemAlgebra hq) : (qSystemInclusion hq b * z).val = b * z.val := by
  simp only [QSystemAlgebra.val_mul, val_qSystemInclusion]
  calc b * star w * θ z.val * x = b * (star w * θ z.val) * x := by simp only [mul_assoc]
    _ = b * z.val := by
      rw [hq.intertwiner_w.star_id_left z.val]; simp only [mul_assoc, hq.star_w_mul_x, mul_one]

/-- Right twisted action formula $(a \rtimes 1)\iota_{\mathcal{Q}}(c) = (a \theta(c)) \rtimes 1$. -/
theorem val_mul_qSystemInclusion (hq : IsFrobeniusQSystem θ w x d₁ d₂)
    (z : QSystemAlgebra hq) (c : N) : (z * qSystemInclusion hq c).val = z.val * θ c := by
  simp only [QSystemAlgebra.val_mul, val_qSystemInclusion, map_mul, mul_assoc,
    hq.map_star_w_mul_x, mul_one]

/-- The canonical inclusion $\iota_{\mathcal{Q}} : N \to M_{\mathcal{Q}}$ is injective. -/
theorem qSystemInclusion_injective (hq : IsFrobeniusQSystem θ w x d₁ d₂) :
    Function.Injective (qSystemInclusion hq) := by
  intro b₁ b₂ h
  have hval := congrArg (fun z : QSystemAlgebra hq ↦ z.val * w) h
  dsimp only [val_qSystemInclusion] at hval
  rw [mul_assoc, mul_assoc, hq.star_w_mul_w, Algebra.mul_smul_comm, Algebra.mul_smul_comm,
    mul_one, mul_one] at hval
  have hd : (d₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.d₁_pos.ne'
  simpa only [smul_smul, inv_mul_cancel₀ hd, one_smul] using congrArg ((d₁ : ℂ)⁻¹ • ·) hval

/-- The canonical crossed-module generator $v = 1_N \rtimes 1 \in M_{\mathcal{Q}}$. -/
def qSystemGen (hq : IsFrobeniusQSystem θ w x d₁ d₂) : QSystemAlgebra hq := ⟨1⟩

/-- Underlying coefficient of the crossed-module generator `qSystemGen hq`. -/
@[simp, grind =] theorem val_qSystemGen (hq : IsFrobeniusQSystem θ w x d₁ d₂) :
    (qSystemGen hq).val = 1 := rfl

/-- Every element $a \rtimes 1 \in M_{\mathcal{Q}}$ factors as $\iota_{\mathcal{Q}}(a) v$. -/
theorem ofVal_eq_qSystemInclusion_mul_gen (hq : IsFrobeniusQSystem θ w x d₁ d₂) (a : N) :
    QSystemAlgebra.ofVal a = qSystemInclusion hq a * qSystemGen hq :=
  QSystemAlgebra.ext <| by rw [val_qSystemInclusion_mul, val_qSystemGen, mul_one]

/-- Crossed-module intertwining $v\,\iota_{\mathcal{Q}}(b) = \iota_{\mathcal{Q}}(\theta(b))\,v$. -/
theorem qSystemGen_mul_qSystemInclusion (hq : IsFrobeniusQSystem θ w x d₁ d₂) (b : N) :
    qSystemGen hq * qSystemInclusion hq b = qSystemInclusion hq (θ b) * qSystemGen hq :=
  QSystemAlgebra.ext <| by
    rw [val_mul_qSystemInclusion, val_qSystemInclusion_mul, val_qSystemGen, one_mul, mul_one]

/-- Canonical conditional expectation $E_{\mathcal{Q}}(a \rtimes 1) = d_1^{-1} a w$. -/
noncomputable def qSystemExpectation (hq : IsFrobeniusQSystem θ w x d₁ d₂) :
    QSystemAlgebra hq →ₗ[ℂ] N where
  toFun z := (d₁ : ℂ)⁻¹ • (z.val * w)
  map_add' _ _ := by simp only [QSystemAlgebra.val_add, add_mul, smul_add]
  map_smul' _ _ := by
    simp only [QSystemAlgebra.val_smul, Algebra.smul_mul_assoc, RingHom.id_apply]
    exact smul_comm _ _ _

/-- Evaluation of `qSystemExpectation hq` on `z`. -/
@[simp, grind =] theorem qSystemExpectation_apply (hq : IsFrobeniusQSystem θ w x d₁ d₂)
    (z : QSystemAlgebra hq) : qSystemExpectation hq z = (d₁ : ℂ)⁻¹ • (z.val * w) := rfl

/-- Unitality $E_{\mathcal{Q}}(1_{M_{\mathcal{Q}}}) = 1_N$ of `qSystemExpectation`. -/
theorem qSystemExpectation_one (hq : IsFrobeniusQSystem θ w x d₁ d₂) :
    qSystemExpectation hq 1 = 1 := by
  have hd : (d₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.d₁_pos.ne'
  rw [qSystemExpectation_apply, QSystemAlgebra.val_one, hq.star_w_mul_w, smul_smul,
    inv_mul_cancel₀ hd, one_smul]

/-- Two-sided $N$-bimodule law for `qSystemExpectation` along `qSystemInclusion`. -/
theorem qSystemExpectation_bimodule (hq : IsFrobeniusQSystem θ w x d₁ d₂) (b c : N)
    (z : QSystemAlgebra hq) :
    qSystemExpectation hq (qSystemInclusion hq b * z * qSystemInclusion hq c) =
      b * qSystemExpectation hq z * c := by
  rw [qSystemExpectation_apply, qSystemExpectation_apply, val_mul_qSystemInclusion,
    val_qSystemInclusion_mul]
  rw [mul_assoc (b * z.val), ← hq.intertwiner_w.id_left c]
  simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_assoc]

/-- Adjoint preservation $E_{\mathcal{Q}}(z^*) = E_{\mathcal{Q}}(z)^*$ under `[StarModule ℂ N]`. -/
theorem qSystemExpectation_star [StarModule ℂ N] (hq : IsFrobeniusQSystem θ w x d₁ d₂)
    (z : QSystemAlgebra hq) :
    qSystemExpectation hq (star z) = star (qSystemExpectation hq z) := by
  rw [qSystemExpectation_apply, qSystemExpectation_apply, QSystemAlgebra.val_star]
  have hw_star : (star w * star x * θ (star z.val)) * w = star (z.val * w) := by
    calc (star w * star x * θ (star z.val)) * w
      _ = star w * star x * (θ (star z.val) * w) := by simp only [mul_assoc]
      _ = star w * (star x * w) * star z.val := by
        rw [← hq.intertwiner_w.id_left (star z.val)]; simp only [mul_assoc]
      _ = star (z.val * w) := by rw [hq.star_x_mul_w, mul_one, star_mul]
  have hd_sa : star ((d₁ : ℂ)⁻¹) = (d₁ : ℂ)⁻¹ := by
    rw [star_inv₀, RCLike.star_def, Complex.conj_ofReal]
  rw [hw_star, star_smul, hd_sa]

/-- Positive-square formula for `qSystemExpectation hq (star z * z)`. -/
theorem qSystemExpectation_star_mul_self (hq : IsFrobeniusQSystem θ w x d₁ d₂)
    (z : QSystemAlgebra hq) :
    qSystemExpectation hq (star z * z) =
      (d₁ : ℂ)⁻¹ • (star (θ z.val * x * w) * (θ z.val * x * w)) := by
  rw [qSystemExpectation_apply, QSystemAlgebra.val_mul, QSystemAlgebra.val_star]
  congr 1; simp only [star_mul, ← map_star, mul_assoc]

/-- In any ordered `⋆`-algebra `N` over `ℂ`, `qSystemExpectation hq (star z * z)` is nonnegative. -/
theorem qSystemExpectation_star_mul_self_nonneg [StarModule ℂ N] [PartialOrder N]
    [StarOrderedRing N] (hq : IsFrobeniusQSystem θ w x d₁ d₂) (z : QSystemAlgebra hq) :
    0 ≤ qSystemExpectation hq (star z * z) := by
  let u : N := (Real.sqrt d₁⁻¹ : ℂ) • (θ z.val * x * w)
  have hu : qSystemExpectation hq (star z * z) = star u * u := by
    rw [qSystemExpectation_star_mul_self]
    simp only [u, star_smul, RCLike.star_def, Complex.conj_ofReal, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, smul_smul, ← sq, ← Complex.ofReal_pow,
      Real.sq_sqrt (inv_nonneg.mpr hq.d₁_pos.le), Complex.ofReal_inv]
  rw [hu]; exact star_mul_self_nonneg u
end ExtensionMaps
end FrobeniusQSystem
section CStarFaithfulness
variable {N : Type*} [CStarAlgebra N] {θ : N →⋆ₐ[ℂ] N} {w x : N} {d₁ d₂ : ℝ}
/-- **Strict faithfulness on $C^*$-algebras**: `qSystemExpectation hq (star z * z) = 0 → z = 0`. -/
theorem eq_zero_of_qSystemExpectation_star_mul_self_eq_zero
    (hq : IsFrobeniusQSystem θ w x d₁ d₂) {z : QSystemAlgebra hq}
    (hz : qSystemExpectation hq (star z * z) = 0) : z = 0 := by
  rw [qSystemExpectation_star_mul_self] at hz
  have hd : (d₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.d₁_pos.ne'
  have hsq : star (θ z.val * x * w) * (θ z.val * x * w) = 0 := by
    simpa only [smul_smul, mul_inv_cancel₀ hd, one_smul, smul_zero] using
      congrArg ((d₁ : ℂ) • ·) hz
  have h0 : θ z.val * x * w = 0 := star_mul_self_eq_zero.mp hsq
  refine QSystemAlgebra.ext ?_
  rw [← hq.cancel_theta_mul_x_mul_w z.val, h0, map_zero, mul_zero]; rfl
end CStarFaithfulness
end StarAlgHom
