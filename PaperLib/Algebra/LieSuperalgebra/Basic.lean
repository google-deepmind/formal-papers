module

public import PaperLib.Algebra.Superalgebra.Basic
public import PaperLib.Algebra.Superalgebra.Supercommutator
public import Mathlib.Algebra.Lie.Derivation.Basic

/-!
# Lie Superalgebras, Substructures, Lie Superderivations, and Lie Biderivations

Foundational theory of Lie superalgebras over commutative rings: graded submodules and homogeneous
bilinear maps on `ZMod 2`-graded modules (superspaces), canonical Lie superalgebra constructions,
graded substructures, graded Lie superderivations, and ordinary Lie biderivations connecting to
Mathlib's `LieDerivation`.

## Main declarations

- `Superalgebra.IsGradedSubmodule`, `Superalgebra.subGrading`,
  `Superalgebra.decompositionSubGrading`, `Superalgebra.coe_proj_subGrading`.
- `Superalgebra.IsHomogeneousBilinearMap`, `Superalgebra.bilinearHomogeneousPart`,
  `Superalgebra.bilinearHomogeneousPart_zero_add_one`, `Superalgebra.bilinearMap_ext_of_mem`.
- `LieSuperalgebra`, `LieSuperalgebra.ofLieAlgebra`, `LieSuperalgebra.ofGradedAlgebra`,
  `LieSuperalgebra.subalgebra`.
- `LieSuperalgebra.derivedSubmodule`, `LieSuperalgebra.centralizerSubmodule`,
  `LieSuperalgebra.centerSubmodule`, `LieSuperalgebra.IsAbelianSubalgebra`.
- `LieSuperalgebra.IsLieSuperderivation`, `LieSuperalgebra.lieSuperderivationSubmodule`,
  `LieSuperalgebra.totalLieSuperderivationSubmodule`,
  `LieSuperalgebra.isLieSuperderivation_bracket`,
  `LieSuperalgebra.IsLieSuperderivation.supercommutator`.
- `LieAlgebra.IsBiderivation`, `LieAlgebra.IsBiderivation.toLieDerivationLeft`,
  `LieAlgebra.IsSkewSymmetricBiderivation`, `LieAlgebra.innerBiderivation`.
- Non-vacuity and non-tautology witnesses over any nontrivial commutative ring `R` using the
  `2`-dimensional affine Lie algebra on `R × R` and `End_R(R × R)`.

## References

* Ameer Jaber, Rania Shaqbou'a, *Complex Intuitionistic fuzzy bracket product*, arXiv:2208.04652
  (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace Superalgebra

private lemma zmod2_ne_add_one (i : ZMod 2) : i ≠ i + 1 := by
  rcases eq_zero_or_eq_one i with rfl | rfl <;> decide

/-! ### Graded submodules and induced superspace decompositions -/

section GradedSubmodule
variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ]

/-- A submodule `S` of `(M, ℳ)` is graded if it is preserved by every `proj ℳ i`. -/
def IsGradedSubmodule (S : Submodule R M) : Prop := ∀ (i : ZMod 2), ∀ x ∈ S, proj ℳ i x ∈ S

theorem isGradedSubmodule_def (S : Submodule R M) :
    IsGradedSubmodule ℳ S = (∀ (i : ZMod 2), ∀ x ∈ S, proj ℳ i x ∈ S) := rfl

@[simp, grind =] theorem isGradedSubmodule_iff {S : Submodule R M} :
    IsGradedSubmodule ℳ S ↔ ∀ (i : ZMod 2), ∀ x ∈ S, proj ℳ i x ∈ S := Iff.rfl

/-- An element belonging to both `ℳ i` and `ℳ (i + 1)` vanishes. -/
theorem eq_zero_of_mem_of_mem_add_one {i : ZMod 2} {x : M}
    (h₁ : x ∈ ℳ i) (h₂ : x ∈ ℳ (i + 1)) : x = 0 := by
  have hsame : proj ℳ i x = x := proj_of_mem_same ℳ h₁
  have hzero : proj ℳ i x = 0 := proj_of_mem_ne ℳ h₂ (zmod2_ne_add_one i).symm
  exact hsame.symm.trans hzero

end GradedSubmodule

section SubGrading
variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- The induced `ZMod 2`-grading `i ↦ (ℳ i).comap S.subtype` on a submodule `S ≤ M`. -/
def subGrading (ℳ : ZMod 2 → Submodule R M) (S : Submodule R M) (i : ZMod 2) : Submodule R ↥S :=
  (ℳ i).comap S.subtype

theorem subGrading_def (ℳ : ZMod 2 → Submodule R M) (S : Submodule R M) (i : ZMod 2) :
    subGrading ℳ S i = (ℳ i).comap S.subtype := rfl

@[simp, grind =] theorem mem_subGrading_iff {ℳ : ZMod 2 → Submodule R M} {S : Submodule R M}
    {i : ZMod 2} {x : ↥S} : x ∈ subGrading ℳ S i ↔ (x : M) ∈ ℳ i := Iff.rfl

/-- Every graded submodule `S` of `(M, ℳ)` inherits a computable internal `ZMod 2`-decomposition
along `subGrading ℳ S`. -/
@[instance_reducible] def decompositionSubGrading (ℳ : ZMod 2 → Submodule R M)
    [DirectSum.Decomposition ℳ] {S : Submodule R M} (hS : IsGradedSubmodule ℳ S) :
    DirectSum.Decomposition (subGrading ℳ S) :=
  let p (i : ZMod 2) : ↥S →ₗ[R] ↥(subGrading ℳ S i) :=
    (((proj ℳ i).comp S.subtype).codRestrict S fun x ↦ hS i x x.property).codRestrict
      (subGrading ℳ S i) fun x ↦ proj_mem ℳ i (x : M)
  DirectSum.Decomposition.ofLinearMap (subGrading ℳ S)
    ((DirectSum.lof R (ZMod 2) (fun i ↦ ↥(subGrading ℳ S i)) 0).comp (p 0) +
      (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(subGrading ℳ S i)) 1).comp (p 1))
    (LinearMap.ext fun x ↦ Subtype.ext <| by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, DirectSum.coeLinearMap_lof,
        LinearMap.id_apply, Submodule.coe_add]
      exact proj_zero_add_proj_one ℳ (x : M))
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases eq_zero_or_eq_one i with rfl | rfl
      · have hy : ((y : ↥S) : M) ∈ ℳ 0 := mem_subGrading_iff.mp y.property
        rw [show p 0 y = y from Subtype.ext (Subtype.ext (proj_of_mem_same ℳ hy)),
          show p 1 y = 0 from Subtype.ext (Subtype.ext (proj_of_mem_ne ℳ hy (by decide))),
          map_zero, add_zero]
      · have hy : ((y : ↥S) : M) ∈ ℳ 1 := mem_subGrading_iff.mp y.property
        rw [show p 0 y = 0 from Subtype.ext (Subtype.ext (proj_of_mem_ne ℳ hy (by decide))),
          show p 1 y = y from Subtype.ext (Subtype.ext (proj_of_mem_same ℳ hy)),
          map_zero, zero_add])

/-- The coercion of a homogeneous projection on `subGrading ℳ S` equals `proj ℳ i`. -/
@[simp, grind =] theorem coe_proj_subGrading (ℳ : ZMod 2 → Submodule R M)
    [DirectSum.Decomposition ℳ] {S : Submodule R M} [DirectSum.Decomposition (subGrading ℳ S)]
    (i : ZMod 2) (x : ↥S) : (proj (subGrading ℳ S) i x : M) = proj ℳ i (x : M) := by
  have hx : (proj (subGrading ℳ S) 0 x : M) + (proj (subGrading ℳ S) 1 x : M) = (x : M) := by
    rw [← Submodule.coe_add, proj_zero_add_proj_one]
  have h0 : (proj (subGrading ℳ S) 0 x : M) ∈ ℳ 0 := mem_subGrading_iff.mp (proj_mem _ 0 x)
  have h1 : (proj (subGrading ℳ S) 1 x : M) ∈ ℳ 1 := mem_subGrading_iff.mp (proj_mem _ 1 x)
  conv_rhs => rw [← hx]
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [map_add, proj_of_mem_same ℳ h0, proj_of_mem_ne ℳ h1 (by decide), add_zero]
  · rw [map_add, proj_of_mem_ne ℳ h0 (by decide), proj_of_mem_same ℳ h1, zero_add]

end SubGrading

/-! ### Homogeneous bilinear maps and canonical parity decomposition -/

section HomogeneousBilinearMap
variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- An `R`-bilinear map `φ : M →ₗ[R] M →ₗ[R] M` has parity `γ : ZMod 2` with respect to `ℳ` if
`φ (ℳ i) (ℳ j) ⊆ ℳ (i + j + γ)` for all `i, j : ZMod 2`. -/
def IsHomogeneousBilinearMap (ℳ : ZMod 2 → Submodule R M) (γ : ZMod 2)
    (φ : M →ₗ[R] M →ₗ[R] M) : Prop :=
  ∀ ⦃i j : ZMod 2⦄ ⦃x y : M⦄, x ∈ ℳ i → y ∈ ℳ j → φ x y ∈ ℳ (i + j + γ)

theorem isHomogeneousBilinearMap_def (ℳ : ZMod 2 → Submodule R M) (γ : ZMod 2)
    (φ : M →ₗ[R] M →ₗ[R] M) :
    IsHomogeneousBilinearMap ℳ γ φ =
      (∀ ⦃i j : ZMod 2⦄ ⦃x y : M⦄, x ∈ ℳ i → y ∈ ℳ j → φ x y ∈ ℳ (i + j + γ)) := rfl

@[simp, grind =] theorem isHomogeneousBilinearMap_iff {ℳ : ZMod 2 → Submodule R M} {γ : ZMod 2}
    {φ : M →ₗ[R] M →ₗ[R] M} :
    IsHomogeneousBilinearMap ℳ γ φ ↔
      ∀ (i j : ZMod 2) (x y : M), x ∈ ℳ i → y ∈ ℳ j → φ x y ∈ ℳ (i + j + γ) :=
  ⟨fun h _ _ _ _ hx hy ↦ h hx hy, fun h _ _ _ _ hx hy ↦ h _ _ _ _ hx hy⟩

/-- The zero bilinear map is homogeneous of every parity `γ : ZMod 2`. -/
theorem IsHomogeneousBilinearMap.zero (ℳ : ZMod 2 → Submodule R M) (γ : ZMod 2) :
    IsHomogeneousBilinearMap ℳ γ (0 : M →ₗ[R] M →ₗ[R] M) := fun _ _ _ _ _ _ ↦ by simp

section Dot
variable {ℳ : ZMod 2 → Submodule R M} {γ : ZMod 2} {φ ψ : M →ₗ[R] M →ₗ[R] M}
/-- Apply a homogeneous bilinear map of parity `γ` to homogeneous inputs. -/
theorem IsHomogeneousBilinearMap.apply_mem (hφ : IsHomogeneousBilinearMap ℳ γ φ)
    {i j : ZMod 2} {x y : M} (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) : φ x y ∈ ℳ (i + j + γ) := hφ hx hy

/-- Sum of two homogeneous bilinear maps of parity `γ`. -/
theorem IsHomogeneousBilinearMap.add (hφ : IsHomogeneousBilinearMap ℳ γ φ)
    (hψ : IsHomogeneousBilinearMap ℳ γ ψ) : IsHomogeneousBilinearMap ℳ γ (φ + ψ) :=
  fun _ _ _ _ hx hy ↦ by simpa only [LinearMap.add_apply] using add_mem (hφ hx hy) (hψ hx hy)

/-- Scalar multiple of a homogeneous bilinear map of parity `γ`. -/
theorem IsHomogeneousBilinearMap.smul (hφ : IsHomogeneousBilinearMap ℳ γ φ) (r : R) :
    IsHomogeneousBilinearMap ℳ γ (r • φ) := fun _ _ _ _ hx hy ↦ by
  simpa only [LinearMap.smul_apply] using Submodule.smul_mem _ r (hφ hx hy)
end Dot
end HomogeneousBilinearMap

section HomogeneousBilinearMapNeg
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable {ℳ : ZMod 2 → Submodule R M} {γ : ZMod 2} {φ ψ : M →ₗ[R] M →ₗ[R] M}
/-- Negation of a homogeneous bilinear map of parity `γ`. -/
theorem IsHomogeneousBilinearMap.neg (hφ : IsHomogeneousBilinearMap ℳ γ φ) :
    IsHomogeneousBilinearMap ℳ γ (-φ) := fun _ _ _ _ hx hy ↦ by
  simpa only [LinearMap.neg_apply] using neg_mem (hφ hx hy)

/-- Difference of two homogeneous bilinear maps of parity `γ`. -/
theorem IsHomogeneousBilinearMap.sub (hφ : IsHomogeneousBilinearMap ℳ γ φ)
    (hψ : IsHomogeneousBilinearMap ℳ γ ψ) : IsHomogeneousBilinearMap ℳ γ (φ - ψ) := by
  simpa only [sub_eq_add_neg] using hφ.add hψ.neg
end HomogeneousBilinearMapNeg

section BilinearHomogeneousPart
variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ]

/-- Two `R`-bilinear maps on an `R`-superspace coincide if they agree on homogeneous pairs. -/
theorem bilinearMap_ext_of_mem {φ ψ : M →ₗ[R] M →ₗ[R] M}
    (h : ∀ (i j : ZMod 2), ∀ x ∈ ℳ i, ∀ y ∈ ℳ j, φ x y = ψ x y) : φ = ψ :=
  linearMap_ext_of_mem ℳ fun i x hx ↦ linearMap_ext_of_mem ℳ fun j y hy ↦ h i j x hx y hy

/-- The parity-`γ` homogeneous component of `φ : M →ₗ[R] M →ₗ[R] M`, summing the four projected
cells `proj ℳ (i + j + γ) (φ (proj ℳ i x) (proj ℳ j y))`. -/
def bilinearHomogeneousPart (γ : ZMod 2) (φ : M →ₗ[R] M →ₗ[R] M) : M →ₗ[R] M →ₗ[R] M :=
  LinearMap.mk₂ R (fun x y ↦
      proj ℳ (0 + 0 + γ) (φ (proj ℳ 0 x) (proj ℳ 0 y)) +
      proj ℳ (0 + 1 + γ) (φ (proj ℳ 0 x) (proj ℳ 1 y)) +
      proj ℳ (1 + 0 + γ) (φ (proj ℳ 1 x) (proj ℳ 0 y)) +
      proj ℳ (1 + 1 + γ) (φ (proj ℳ 1 x) (proj ℳ 1 y)))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; ac_rfl)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_add])
    (fun _ _ _ ↦ by simp only [map_add]; ac_rfl)
    (fun _ _ _ ↦ by simp only [map_smul, smul_add])

theorem bilinearHomogeneousPart_apply (γ : ZMod 2) (φ : M →ₗ[R] M →ₗ[R] M) (x y : M) :
    bilinearHomogeneousPart ℳ γ φ x y =
      proj ℳ (0 + 0 + γ) (φ (proj ℳ 0 x) (proj ℳ 0 y)) +
      proj ℳ (0 + 1 + γ) (φ (proj ℳ 0 x) (proj ℳ 1 y)) +
      proj ℳ (1 + 0 + γ) (φ (proj ℳ 1 x) (proj ℳ 0 y)) +
      proj ℳ (1 + 1 + γ) (φ (proj ℳ 1 x) (proj ℳ 1 y)) := rfl

/-- On homogeneous inputs `x ∈ ℳ i` and `y ∈ ℳ j`, `bilinearHomogeneousPart ℳ γ φ x y` equals
`proj ℳ (i + j + γ) (φ x y)`. -/
theorem bilinearHomogeneousPart_apply_of_mem (γ : ZMod 2) (φ : M →ₗ[R] M →ₗ[R] M)
    {i j : ZMod 2} {x y : M} (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) :
    bilinearHomogeneousPart ℳ γ φ x y = proj ℳ (i + j + γ) (φ x y) := by
  have hx' : proj ℳ (i + 1) x = 0 := proj_of_mem_ne ℳ hx (zmod2_ne_add_one i)
  have hy' : proj ℳ (j + 1) y = 0 := proj_of_mem_ne ℳ hy (zmod2_ne_add_one j)
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [bilinearHomogeneousPart_apply]
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
    simp_all [proj_of_mem_same ℳ hx, proj_of_mem_same ℳ hy]

/-- For every `φ : M →ₗ[R] M →ₗ[R] M`, `bilinearHomogeneousPart ℳ γ φ` has parity `γ`. -/
theorem isHomogeneousBilinearMap_bilinearHomogeneousPart (γ : ZMod 2) (φ : M →ₗ[R] M →ₗ[R] M) :
    IsHomogeneousBilinearMap ℳ γ (bilinearHomogeneousPart ℳ γ φ) := fun i j x y hx hy ↦ by
  rw [bilinearHomogeneousPart_apply_of_mem ℳ γ φ hx hy]; exact proj_mem ℳ (i + j + γ) (φ x y)

/-- Every `R`-bilinear map on an `R`-superspace is the sum of its even and odd homogeneous parts. -/
@[simp, grind =] theorem bilinearHomogeneousPart_zero_add_one (φ : M →ₗ[R] M →ₗ[R] M) :
    bilinearHomogeneousPart ℳ 0 φ + bilinearHomogeneousPart ℳ 1 φ = φ :=
  bilinearMap_ext_of_mem ℳ fun i j x hx y hy ↦ by
    rw [LinearMap.add_apply, LinearMap.add_apply,
      bilinearHomogeneousPart_apply_of_mem ℳ 0 φ hx hy,
      bilinearHomogeneousPart_apply_of_mem ℳ 1 φ hx hy]
    rcases eq_zero_or_eq_one (i + j) with hij | hij
    · rw [hij, zero_add, zero_add]; exact proj_zero_add_proj_one ℳ (φ x y)
    · rw [hij, add_zero, show (1 : ZMod 2) + 1 = 0 by decide, add_comm]
      exact proj_zero_add_proj_one ℳ (φ x y)

/-- Taking the parity-`γ` bilinear homogeneous part is additive in `φ`. -/
theorem bilinearHomogeneousPart_add (γ : ZMod 2) (φ ψ : M →ₗ[R] M →ₗ[R] M) :
    bilinearHomogeneousPart ℳ γ (φ + ψ) =
      bilinearHomogeneousPart ℳ γ φ + bilinearHomogeneousPart ℳ γ ψ :=
  bilinearMap_ext_of_mem ℳ fun _ _ x hx y hy ↦ by
    simp only [LinearMap.add_apply, bilinearHomogeneousPart_apply_of_mem ℳ γ _ hx hy, map_add]

/-- A homogeneous bilinear map of parity `γ` equals its own parity-`γ` homogeneous part. -/
@[grind =] theorem IsHomogeneousBilinearMap.bilinearHomogeneousPart_eq_self {γ : ZMod 2}
    {φ : M →ₗ[R] M →ₗ[R] M} (hφ : IsHomogeneousBilinearMap ℳ γ φ) :
    bilinearHomogeneousPart ℳ γ φ = φ :=
  bilinearMap_ext_of_mem ℳ fun _ _ x hx y hy ↦ by
    rw [bilinearHomogeneousPart_apply_of_mem ℳ γ φ hx hy, proj_of_mem_same ℳ (hφ hx hy)]

/-- A homogeneous bilinear map of parity `γ` has vanishing parity-`(γ + 1)` homogeneous part. -/
@[grind =]
theorem IsHomogeneousBilinearMap.bilinearHomogeneousPart_add_one_eq_zero {γ : ZMod 2}
    {φ : M →ₗ[R] M →ₗ[R] M} (hφ : IsHomogeneousBilinearMap ℳ γ φ) :
    bilinearHomogeneousPart ℳ (γ + 1) φ = 0 :=
  bilinearMap_ext_of_mem ℳ fun i j x hx y hy ↦ by
    rw [bilinearHomogeneousPart_apply_of_mem ℳ (γ + 1) φ hx hy, LinearMap.zero_apply,
      LinearMap.zero_apply]
    exact proj_of_mem_ne ℳ (hφ hx hy) (by simpa only [add_assoc] using zmod2_ne_add_one (i + j + γ))

end BilinearHomogeneousPart

end Superalgebra

/-! ### Lie superalgebras, canonical constructions, substructures, and superderivations -/

/-- A Lie superalgebra structure over a commutative ring `R` on an internally `ZMod 2`-graded
`R`-module `(L, ℒ)` consists of an `R`-bilinear superbracket preserving the `ZMod 2`-grading and
satisfying graded skew-symmetry and the graded Jacobi identity. -/
class LieSuperalgebra (R : Type*) {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] where
  /-- The `R`-bilinear superbracket `[·, ·] : L →ₗ[R] L →ₗ[R] L`. -/
  bracket : L →ₗ[R] L →ₗ[R] L
  /-- The superbracket maps `ℒ i × ℒ j` into `ℒ (i + j)`. -/
  bracket_mem_grading : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄, x ∈ ℒ i → y ∈ ℒ j → bracket x y ∈ ℒ (i + j)
  /-- Graded skew-symmetry: `[x, y] = -((-1) ^ (i * j) • [y, x])` for `x ∈ ℒ i`, `y ∈ ℒ j`. -/
  bracket_skew :
    ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄, x ∈ ℒ i → y ∈ ℒ j →
      bracket x y = -(Superalgebra.koszulSign i j • bracket y x)
  /-- Graded Jacobi identity:
  `[x, [y, z]] = [[x, y], z] + (-1) ^ (i * j) • [y, [x, z]]` for `x ∈ ℒ i`, `y ∈ ℒ j`. -/
  bracket_jacobi :
    ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄ (z : L), x ∈ ℒ i → y ∈ ℒ j →
      bracket x (bracket y z) =
        bracket (bracket x y) z + Superalgebra.koszulSign i j • bracket y (bracket x z)

namespace LieSuperalgebra

open Superalgebra

private lemma map_units_smul {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (u : ℤˣ) (x : M) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_linearMap_apply {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [AddCommGroup N] [Module R N] (u : ℤˣ) (f : M →ₗ[R] N) (x : M) :
    (u • f) x = u • f x := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma coe_units_smul {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    {S : Submodule R L} (u : ℤˣ) (z : ↥S) : ((u • z : ↥S) : L) = u • (z : L) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma supercommutator_units_smul_right {A : Type*} [Ring A] (i j : ZMod 2) (u : ℤˣ)
    (a b : A) : supercommutator i j a (u • b) = u • supercommutator i j a b := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [supercommutator_neg_right]

private lemma supercommutator_jacobi_left {A : Type*} [Ring A] (i j k : ZMod 2) (x y z : A) :
    supercommutator i (j + k) x (supercommutator j k y z) =
      supercommutator (i + j) k (supercommutator i j x y) z +
        koszulSign i j • supercommutator j (i + k) y (supercommutator i k x z) := by
  have hcyc := congrArg (fun a ↦ koszulSign i k • a) (supercommutator_jacobi i j k x y z)
  simp only [smul_add, smul_zero, smul_smul, koszulSign_mul_self, one_smul] at hcyc
  have h2 : (koszulSign i k * koszulSign j i) •
      supercommutator j (k + i) y (supercommutator k i z x) =
      -(koszulSign i j • supercommutator j (i + k) y (supercommutator i k x z)) := by
    rw [supercommutator_skew k i z x, add_comm k i, supercommutator_neg_right,
      supercommutator_units_smul_right, smul_neg, smul_smul, koszulSign_comm k i,
      koszulSign_comm j i, mul_right_comm, koszulSign_mul_self, one_mul]
  have h3 : (koszulSign i k * koszulSign k j) •
      supercommutator k (i + j) z (supercommutator i j x y) =
      -supercommutator (i + j) k (supercommutator i j x y) z := by
    rw [supercommutator_skew k (i + j) z (supercommutator i j x y), smul_neg, smul_smul,
      koszulSign_add_right, koszulSign_comm k i, ← mul_assoc, mul_right_comm (koszulSign i k),
      koszulSign_mul_self, one_mul, koszulSign_mul_self, one_smul]
  rw [h2, h3] at hcyc
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hcyc)

/-! ### Core superbracket identities -/

section CoreIdentities
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- Swapping arguments in the superbracket and scaling by `koszulSign i j` negates the bracket. -/
theorem bracket_swap {i j : ZMod 2} {x y : L} (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) :
    koszulSign i j • bracket ℒ y x = -bracket ℒ x y := by rw [bracket_skew hx hy, neg_neg]

/-- An even element `x ∈ ℒ 0` skew-commutes with every element `y : L`. -/
theorem bracket_skew_of_mem_zero_left {x : L} (hx : x ∈ ℒ 0) (y : L) :
    bracket ℒ x y = -bracket ℒ y x := by
  have hhom : ∀ {j : ZMod 2} {z : L}, z ∈ ℒ j → bracket ℒ x z = -bracket ℒ z x := fun hz ↦ by
    rw [bracket_skew hx hz, koszulSign_zero_left, one_smul]
  rw [← proj_zero_add_proj_one ℒ y, map_add, map_add, LinearMap.add_apply,
    hhom (proj_mem ℒ 0 y), hhom (proj_mem ℒ 1 y), neg_add]

/-- Every element `x : L` skew-commutes with an even element `y ∈ ℒ 0`. -/
theorem bracket_skew_of_mem_zero_right (x : L) {y : L} (hy : y ∈ ℒ 0) :
    bracket ℒ x y = -bracket ℒ y x := by rw [bracket_skew_of_mem_zero_left ℒ hy x, neg_neg]

/-- When `2` is invertible in `R`, every even element `x ∈ ℒ 0` satisfies `[x, x] = 0`. -/
theorem bracket_self_eq_zero_of_mem_zero [Invertible (2 : R)] {x : L} (hx : x ∈ ℒ 0) :
    bracket ℒ x x = 0 := by
  have h2 : (2 : R) • bracket ℒ x x = 0 := by
    rw [two_smul]
    conv_rhs => rw [← add_neg_cancel (bracket ℒ x x)]
    conv_lhs => rhs; rw [bracket_skew_of_mem_zero_left ℒ hx x]
  rw [← one_smul R (bracket ℒ x x), ← invOf_mul_self (2 : R), mul_smul, h2, smul_zero]

/-- Left-nested form of the graded Jacobi identity. -/
theorem bracket_bracket_left {i j : ZMod 2} {x y : L} (z : L) (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) :
    bracket ℒ (bracket ℒ x y) z =
      bracket ℒ x (bracket ℒ y z) - koszulSign i j • bracket ℒ y (bracket ℒ x z) :=
  eq_sub_of_add_eq (bracket_jacobi z hx hy).symm

/-- Cyclic form of the graded Jacobi identity on homogeneous elements. -/
theorem bracket_jacobi_cyclic {i j k : ZMod 2} {x y z : L}
    (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) (hz : z ∈ ℒ k) :
    koszulSign i k • bracket ℒ x (bracket ℒ y z) + koszulSign j i • bracket ℒ y (bracket ℒ z x) +
      koszulSign k j • bracket ℒ z (bracket ℒ x y) = 0 := by
  have h1 : koszulSign i k • bracket ℒ x (bracket ℒ y z) =
      koszulSign i k • bracket ℒ (bracket ℒ x y) z +
        (koszulSign i k * koszulSign i j) • bracket ℒ y (bracket ℒ x z) := by
    rw [bracket_jacobi z hx hy, smul_add, smul_smul]
  have h2 : koszulSign i k • bracket ℒ (bracket ℒ x y) z =
      -(koszulSign k j • bracket ℒ z (bracket ℒ x y)) := by
    rw [bracket_skew (bracket_mem_grading hx hy) hz, smul_neg, smul_smul, koszulSign_add_left,
      ← mul_assoc, koszulSign_mul_self, one_mul, koszulSign_comm j k]
  have h3 : (koszulSign i k * koszulSign i j) • bracket ℒ y (bracket ℒ x z) =
      -(koszulSign j i • bracket ℒ y (bracket ℒ z x)) := by
    rw [bracket_skew hx hz, map_neg, map_units_smul, smul_neg, smul_smul, mul_right_comm,
      koszulSign_mul_self, one_mul, koszulSign_comm i j]
  rw [h1, h2, h3]; abel

/-- On homogeneous elements, vanishing of the superbracket is symmetric in its two arguments. -/
theorem bracket_eq_zero_comm_of_mem {i j : ZMod 2} {x y : L} (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) :
    bracket ℒ x y = 0 ↔ bracket ℒ y x = 0 :=
  ⟨fun h ↦ by rw [bracket_skew hy hx, h, smul_zero, neg_zero],
   fun h ↦ by rw [bracket_skew hx hy, h, smul_zero, neg_zero]⟩

/-- The superbracket of a Lie superalgebra is a homogeneous bilinear map of even parity `0`. -/
theorem isHomogeneousBilinearMap_zero_bracket : IsHomogeneousBilinearMap ℒ 0 (bracket ℒ) :=
  fun _ _ _ _ hx hy ↦ by rw [add_zero]; exact bracket_mem_grading hx hy

end CoreIdentities

/-! ### Canonical Lie superalgebra constructions -/

section Constructions

/-- Every ordinary Lie algebra `G` over a commutative ring `R` carries a purely even Lie
superalgebra structure on `purelyEvenGrading R G`. -/
@[instance_reducible] def ofLieAlgebra (R G : Type*) [CommRing R] [LieRing G] [LieAlgebra R G] :
    LieSuperalgebra R (purelyEvenGrading R G) where
  bracket := LinearMap.mk₂ R (fun x y ↦ ⁅x, y⁆) add_lie smul_lie lie_add lie_smul
  bracket_mem_grading := fun {i j _ _} hx hy ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp_all
  bracket_skew := fun {i j x y} hx hy ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · simp only [LinearMap.mk₂_apply, koszulSign_zero_left, one_smul]; exact (lie_skew x y).symm
    all_goals simp_all
  bracket_jacobi := fun {i j x y} z hx hy ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · simp only [LinearMap.mk₂_apply, koszulSign_zero_left, one_smul]; exact leibniz_lie x y z
    all_goals simp_all

@[simp, grind =] theorem ofLieAlgebra_bracket_apply (R G : Type*) [CommRing R] [LieRing G]
    [LieAlgebra R G] (x y : G) : (ofLieAlgebra R G).bracket x y = ⁅x, y⁆ := rfl

private lemma gradedSupercommutator_apply_of_mem {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜] {i j : ZMod 2} {x y : A}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) :
    supercommutator 0 0 (proj 𝒜 0 x) (proj 𝒜 0 y) + supercommutator 0 1 (proj 𝒜 0 x) (proj 𝒜 1 y) +
      supercommutator 1 0 (proj 𝒜 1 x) (proj 𝒜 0 y) +
      supercommutator 1 1 (proj 𝒜 1 x) (proj 𝒜 1 y) = supercommutator i j x y := by
  have hx' : proj 𝒜 (i + 1) x = 0 := proj_of_mem_ne 𝒜 hx (zmod2_ne_add_one i)
  have hy' : proj 𝒜 (j + 1) y = 0 := proj_of_mem_ne 𝒜 hy (zmod2_ne_add_one j)
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
    simp_all [proj_of_mem_same 𝒜 hx, proj_of_mem_same 𝒜 hy]

/-- Every associative `ZMod 2`-graded `R`-algebra `(A, 𝒜)` carries a Lie superalgebra structure
extending `supercommutator` bilinearly via homogeneous projections. -/
@[instance_reducible] def ofGradedAlgebra {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜] : LieSuperalgebra R 𝒜 :=
  let br : A →ₗ[R] A →ₗ[R] A :=
    LinearMap.mk₂ R (fun x y ↦
        supercommutator 0 0 (proj 𝒜 0 x) (proj 𝒜 0 y) +
        supercommutator 0 1 (proj 𝒜 0 x) (proj 𝒜 1 y) +
        supercommutator 1 0 (proj 𝒜 1 x) (proj 𝒜 0 y) +
        supercommutator 1 1 (proj 𝒜 1 x) (proj 𝒜 1 y))
      (fun _ _ _ ↦ by simp only [map_add, supercommutator_add_left]; abel)
      (fun _ _ _ ↦ by simp only [map_smul, supercommutator_smul_left, smul_add])
      (fun _ _ _ ↦ by simp only [map_add, supercommutator_add_right]; abel)
      (fun _ _ _ ↦ by simp only [map_smul, supercommutator_smul_right, smul_add])
  { bracket := br
    bracket_mem_grading := fun {i j x y} hx hy ↦ by
      rw [show br x y = supercommutator i j x y from gradedSupercommutator_apply_of_mem 𝒜 hx hy]
      exact supercommutator_mem hx hy
    bracket_skew := fun {i j x y} hx hy ↦ by
      rw [show br x y = supercommutator i j x y from gradedSupercommutator_apply_of_mem 𝒜 hx hy,
        show br y x = supercommutator j i y x from gradedSupercommutator_apply_of_mem 𝒜 hy hx]
      exact supercommutator_skew i j x y
    bracket_jacobi := fun {i j x y} z hx hy ↦ by
      have hbr : ∀ {p q : ZMod 2} {a b : A}, a ∈ 𝒜 p → b ∈ 𝒜 q →
          br a b = supercommutator p q a b := fun ha hb ↦ gradedSupercommutator_apply_of_mem 𝒜 ha hb
      have hhom : ∀ {k : ZMod 2} {w : A}, w ∈ 𝒜 k →
          br x (br y w) = br (br x y) w + koszulSign i j • br y (br x w) := fun {k w} hw ↦ by
        rw [hbr hx (hbr hy hw ▸ supercommutator_mem hy hw), hbr hy hw,
          hbr (hbr hx hy ▸ supercommutator_mem hx hy) hw, hbr hx hy,
          hbr hy (hbr hx hw ▸ supercommutator_mem hx hw), hbr hx hw]
        exact supercommutator_jacobi_left i j k x y w
      rw [← proj_zero_add_proj_one 𝒜 z]; simp only [map_add, smul_add]
      rw [hhom (proj_mem 𝒜 0 z), hhom (proj_mem 𝒜 1 z)]; abel }

/-- On homogeneous elements `x ∈ 𝒜 i` and `y ∈ 𝒜 j`, `(ofGradedAlgebra 𝒜).bracket x y` equals
`supercommutator i j x y`. -/
theorem ofGradedAlgebra_bracket_apply_of_mem {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜] {i j : ZMod 2} {x y : A}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) : (ofGradedAlgebra 𝒜).bracket x y = supercommutator i j x y :=
  gradedSupercommutator_apply_of_mem 𝒜 hx hy

/-- A graded submodule `S` of `(L, ℒ)` closed under the superbracket inherits a Lie superalgebra
structure on `subGrading ℒ S`. -/
@[instance_reducible] def subalgebra {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {S : Submodule R L} (hS : IsGradedSubmodule ℒ S)
    (hbr : ∀ x ∈ S, ∀ y ∈ S, bracket ℒ x y ∈ S) :
    let _ := decompositionSubGrading ℒ hS; LieSuperalgebra R (subGrading ℒ S) :=
  let _ := decompositionSubGrading ℒ hS
  { bracket := LinearMap.mk₂ R (fun x y ↦ ⟨bracket ℒ x y, hbr x x.property y y.property⟩)
      (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))
      (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))
    bracket_mem_grading := fun {_ _ _ _} hx hy ↦ bracket_mem_grading (ℒ := ℒ) hx hy
    bracket_skew := fun {i j x y} hx hy ↦ Subtype.ext <| by
      change bracket ℒ (x : L) (y : L) =
        -((koszulSign i j • (⟨bracket ℒ (y : L)
            (x : L), hbr _ y.property _ x.property⟩ : ↥S) : ↥S) : L)
      rw [coe_units_smul]; exact bracket_skew hx hy
    bracket_jacobi := fun {i j x y} z hx hy ↦ Subtype.ext <| by
      change bracket ℒ (x : L) (bracket ℒ (y : L) (z : L)) =
        bracket ℒ (bracket ℒ (x : L) (y : L)) (z : L) +
          ((koszulSign i j • (⟨bracket ℒ (y : L) (bracket ℒ (x : L) (z : L)),
              hbr _ y.property _ (hbr _ x.property _ z.property)⟩ : ↥S) : ↥S) : L)
      rw [coe_units_smul]; exact bracket_jacobi (z : L) hx hy }

@[simp, grind =] theorem coe_subalgebra_bracket {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {S : Submodule R L} (hS : IsGradedSubmodule ℒ S)
    (hbr : ∀ x ∈ S, ∀ y ∈ S, bracket ℒ x y ∈ S) (x y : ↥S) :
    ((subalgebra ℒ hS hbr).bracket x y : L) = bracket ℒ (x : L) (y : L) := rfl

end Constructions

/-! ### Substructures: derived submodule, centralizer, center, and abelian subalgebras -/

section Substructures
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- The derived submodule `[L, L]` spanned by all superbrackets `bracket ℒ x y`. -/
def derivedSubmodule : Submodule R L := Submodule.span R {z | ∃ x y : L, bracket ℒ x y = z}

theorem derivedSubmodule_def :
    derivedSubmodule ℒ = Submodule.span R {z | ∃ x y : L, bracket ℒ x y = z} := rfl

@[simp, grind =] theorem derivedSubmodule_le_iff {T : Submodule R L} :
    derivedSubmodule ℒ ≤ T ↔ ∀ x y : L, bracket ℒ x y ∈ T := by
  rw [derivedSubmodule_def, Submodule.span_le]
  exact ⟨fun h x y ↦ h ⟨x, y, rfl⟩, fun h _ ⟨x, y, hz⟩ ↦ hz ▸ h x y⟩

/-- Every superbracket `bracket ℒ x y` lies in `derivedSubmodule ℒ`. -/
theorem bracket_mem_derivedSubmodule (x y : L) : bracket ℒ x y ∈ derivedSubmodule ℒ :=
  Submodule.subset_span ⟨x, y, rfl⟩

/-- The derived submodule of a Lie superalgebra is a graded submodule. -/
theorem isGradedSubmodule_derivedSubmodule : IsGradedSubmodule ℒ (derivedSubmodule ℒ) := by
  intro i
  change derivedSubmodule ℒ ≤ (derivedSubmodule ℒ).comap (proj ℒ i)
  rw [derivedSubmodule_le_iff]
  intro x y
  have hhom : ∀ {p q : ZMod 2} {a b : L}, a ∈ ℒ p → b ∈ ℒ q →
      proj ℒ i (bracket ℒ a b) ∈ derivedSubmodule ℒ := fun {p q a b} ha hb ↦ by
    by_cases h : p + q = i
    · rw [proj_of_mem_same ℒ (h ▸ bracket_mem_grading ha hb)]
      exact bracket_mem_derivedSubmodule ℒ a b
    · rw [proj_of_mem_ne ℒ (bracket_mem_grading ha hb) h]; exact zero_mem _
  change proj ℒ i (bracket ℒ x y) ∈ derivedSubmodule ℒ
  rw [← proj_zero_add_proj_one ℒ x, ← proj_zero_add_proj_one ℒ y]
  simp only [map_add, LinearMap.add_apply]
  refine add_mem (add_mem ?_ ?_) (add_mem ?_ ?_) <;>
    exact hhom (proj_mem ℒ _ _) (proj_mem ℒ _ _)

/-- The centralizer submodule of a subset `S ⊆ L`. -/
def centralizerSubmodule (S : Set L) : Submodule R L where
  carrier := {x : L | ∀ y ∈ S, bracket ℒ x y = 0}
  zero_mem' _ _ := by simp
  add_mem' hx₁ hx₂ y hy := by rw [map_add, LinearMap.add_apply, hx₁ y hy, hx₂ y hy, add_zero]
  smul_mem' r _ hx y hy := by rw [map_smul, LinearMap.smul_apply, hx y hy, smul_zero]

@[simp, grind =] theorem mem_centralizerSubmodule_iff {S : Set L} {x : L} :
    x ∈ centralizerSubmodule ℒ S ↔ ∀ y ∈ S, bracket ℒ x y = 0 := Iff.rfl

/-- `centralizerSubmodule ℒ` is antitone in the subset `S`. -/
theorem centralizerSubmodule_anti {S T : Set L} (h : S ⊆ T) :
    centralizerSubmodule ℒ T ≤ centralizerSubmodule ℒ S := fun _ hx y hy ↦ hx y (h hy)

@[simp, grind =] theorem centralizerSubmodule_span (S : Set L) :
    centralizerSubmodule ℒ (Submodule.span R S : Set L) = centralizerSubmodule ℒ S :=
  le_antisymm (centralizerSubmodule_anti ℒ Submodule.subset_span) fun x hx _ hy ↦
    (Submodule.span_le.mpr (fun z hz ↦ hx z hz) :
      Submodule.span R S ≤ LinearMap.ker (bracket ℒ x)) hy

/-- The centralizer of any graded submodule `S` is a graded submodule. -/
theorem isGradedSubmodule_centralizerSubmodule {S : Submodule R L} (hS : IsGradedSubmodule ℒ S) :
    IsGradedSubmodule ℒ (centralizerSubmodule ℒ (S : Set L)) := by
  intro i x hx y hy
  have hhom : ∀ {j : ZMod 2} {w : L}, w ∈ S → w ∈ ℒ j →
      bracket ℒ (proj ℒ i x) w = 0 := fun {j w} hwS hwj ↦ by
    have hsum : bracket ℒ (proj ℒ 0 x) w + bracket ℒ (proj ℒ 1 x) w = 0 := by
      rw [← LinearMap.add_apply, ← map_add, proj_zero_add_proj_one, hx w hwS]
    have h0 := bracket_mem_grading (ℒ := ℒ) (proj_mem ℒ 0 x) hwj
    have h1 := bracket_mem_grading (ℒ := ℒ) (proj_mem ℒ 1 x) hwj
    have hproj := congrArg (proj ℒ (i + j)) hsum
    rw [map_add, map_zero] at hproj
    rcases eq_zero_or_eq_one i with rfl | rfl
    · have hne : (1 : ZMod 2) + j ≠ 0 + j := by rcases eq_zero_or_eq_one j with rfl | rfl <;> decide
      rwa [proj_of_mem_same ℒ h0, proj_of_mem_ne ℒ h1 hne, add_zero] at hproj
    · have hne : (0 : ZMod 2) + j ≠ 1 + j := by rcases eq_zero_or_eq_one j with rfl | rfl <;> decide
      rwa [proj_of_mem_ne ℒ h0 hne, proj_of_mem_same ℒ h1, zero_add] at hproj
  rw [← proj_zero_add_proj_one ℒ y, map_add,
    hhom (hS 0 y hy) (proj_mem ℒ 0 y), hhom (hS 1 y hy) (proj_mem ℒ 1 y), add_zero]

/-- The center submodule `centralizerSubmodule ℒ Set.univ` of a Lie superalgebra. -/
def centerSubmodule : Submodule R L := centralizerSubmodule ℒ Set.univ

theorem centerSubmodule_def : centerSubmodule ℒ = centralizerSubmodule ℒ Set.univ := rfl

@[simp, grind =] theorem mem_centerSubmodule_iff {x : L} :
    x ∈ centerSubmodule ℒ ↔ ∀ y : L, bracket ℒ x y = 0 :=
  ⟨fun hx y ↦ hx y trivial, fun hx y _ ↦ hx y⟩

/-- The center submodule of a Lie superalgebra is a graded submodule. -/
theorem isGradedSubmodule_centerSubmodule : IsGradedSubmodule ℒ (centerSubmodule ℒ) := by
  have htop : IsGradedSubmodule ℒ (⊤ : Submodule R L) := fun _ _ _ ↦ trivial
  simpa only [Submodule.top_coe, ← centerSubmodule_def] using
    isGradedSubmodule_centralizerSubmodule ℒ htop

/-- For a perfect Lie superalgebra (`derivedSubmodule ℒ = ⊤`), the centralizer of the derived
submodule coincides with the center. -/
theorem centralizerSubmodule_derivedSubmodule_eq_centerSubmodule (h : derivedSubmodule ℒ = ⊤) :
    centralizerSubmodule ℒ (derivedSubmodule ℒ : Set L) = centerSubmodule ℒ := by
  rw [h, Submodule.top_coe, centerSubmodule_def]

/-- A submodule `T ≤ L` is an abelian subalgebra if the superbracket vanishes on `T × T`. -/
def IsAbelianSubalgebra (T : Submodule R L) : Prop := ∀ x ∈ T, ∀ y ∈ T, bracket ℒ x y = 0

theorem isAbelianSubalgebra_def (T : Submodule R L) :
    IsAbelianSubalgebra ℒ T = (∀ x ∈ T, ∀ y ∈ T, bracket ℒ x y = 0) := rfl

@[simp, grind =] theorem isAbelianSubalgebra_iff {T : Submodule R L} :
    IsAbelianSubalgebra ℒ T ↔ ∀ x ∈ T, ∀ y ∈ T, bracket ℒ x y = 0 := Iff.rfl

/-- A submodule `T` is an abelian subalgebra iff it is contained in its own centralizer. -/
theorem isAbelianSubalgebra_iff_le_centralizerSubmodule {T : Submodule R L} :
    IsAbelianSubalgebra ℒ T ↔ T ≤ centralizerSubmodule ℒ (T : Set L) := Iff.rfl

/-- The trivial submodule `⊥` is an abelian subalgebra. -/
theorem isAbelianSubalgebra_bot : IsAbelianSubalgebra ℒ ⊥ := fun _ hx _ hy ↦ by
  simp only [Submodule.mem_bot] at hx hy; simp [hx, hy]

/-- The center submodule `centerSubmodule ℒ` is an abelian subalgebra. -/
theorem isAbelianSubalgebra_centerSubmodule : IsAbelianSubalgebra ℒ (centerSubmodule ℒ) :=
  fun _ hx y _ ↦ (mem_centerSubmodule_iff ℒ).mp hx y

end Substructures

/-! ### Graded Lie superderivations -/

section LieSuperderivation
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- An `R`-linear endomorphism `D : L →ₗ[R] L` is a Lie superderivation of parity `d : ZMod 2` if
`D` is homogeneous of degree `d` and satisfies `D [x, y] = [D x, y] + (-1)^(d*i) • [x, D y]` for
all `x ∈ ℒ i` and `y : L`. -/
def IsLieSuperderivation (d : ZMod 2) (D : L →ₗ[R] L) : Prop :=
  LinearMap.IsHomogeneous D ℒ ℒ d ∧
    ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄, x ∈ ℒ i → ∀ y : L,
      D (bracket ℒ x y) = bracket ℒ (D x) y + koszulSign d i • bracket ℒ x (D y)

theorem isLieSuperderivation_def (d : ZMod 2) (D : L →ₗ[R] L) :
    IsLieSuperderivation ℒ d D =
      (LinearMap.IsHomogeneous D ℒ ℒ d ∧
        ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄, x ∈ ℒ i → ∀ y : L,
          D (bracket ℒ x y) = bracket ℒ (D x) y + koszulSign d i • bracket ℒ x (D y)) := rfl

@[simp, grind =] theorem isLieSuperderivation_iff {d : ZMod 2} {D : L →ₗ[R] L} :
    IsLieSuperderivation ℒ d D ↔
      LinearMap.IsHomogeneous D ℒ ℒ d ∧
        ∀ (i : ZMod 2) (x : L), x ∈ ℒ i → ∀ y : L,
          D (bracket ℒ x y) = bracket ℒ (D x) y + koszulSign d i • bracket ℒ x (D y) :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun _ _ hx y ↦ h₂ hx y⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun _ _ hx y ↦ h₂ _ _ hx y⟩⟩

/-- The zero endomorphism is a Lie superderivation of every parity `d : ZMod 2`. -/
theorem isLieSuperderivation_zero (d : ZMod 2) : IsLieSuperderivation ℒ d (0 : L →ₗ[R] L) :=
  (isLieSuperderivation_iff ℒ).mpr
    ⟨LinearMap.isHomogeneous_zero ℒ ℒ d, fun _ _ _ _ ↦ by simp⟩
end LieSuperderivation

section LieSuperderivationDot
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
variable {d d₁ d₂ : ZMod 2} {D D₁ D₂ : L →ₗ[R] L}
/-- Homogeneity of a Lie superderivation of parity `d`. -/
theorem IsLieSuperderivation.isHomogeneous (hD : IsLieSuperderivation ℒ d D) :
    LinearMap.IsHomogeneous D ℒ ℒ d := hD.1

/-- A Lie superderivation of parity `d` maps `ℒ i` into `ℒ (i + d)`. -/
theorem IsLieSuperderivation.map_mem (hD : IsLieSuperderivation ℒ d D) {i : ZMod 2} {x : L}
    (hx : x ∈ ℒ i) : D x ∈ ℒ (i + d) := hD.1.map_mem hx

/-- Graded Leibniz rule for a Lie superderivation on a homogeneous left argument. -/
theorem IsLieSuperderivation.leibniz (hD : IsLieSuperderivation ℒ d D) {i : ZMod 2} {x : L}
    (hx : x ∈ ℒ i) (y : L) :
    D (bracket ℒ x y) = bracket ℒ (D x) y + koszulSign d i • bracket ℒ x (D y) := hD.2 hx y

/-- Sum of two Lie superderivations of parity `d`. -/
theorem IsLieSuperderivation.add (hD₁ : IsLieSuperderivation ℒ d D₁)
    (hD₂ : IsLieSuperderivation ℒ d D₂) : IsLieSuperderivation ℒ d (D₁ + D₂) := by
  rw [isLieSuperderivation_iff]
  refine ⟨hD₁.isHomogeneous.add hD₂.isHomogeneous, fun i x hx y ↦ ?_⟩
  simp only [LinearMap.add_apply, hD₁.leibniz hx y, hD₂.leibniz hx y, map_add, smul_add]; abel

/-- Negation of a Lie superderivation of parity `d`. -/
theorem IsLieSuperderivation.neg (hD : IsLieSuperderivation ℒ d D) :
    IsLieSuperderivation ℒ d (-D) := by
  rw [isLieSuperderivation_iff]
  refine ⟨hD.isHomogeneous.neg, fun i x hx y ↦ ?_⟩
  simp only [LinearMap.neg_apply, hD.leibniz hx y, map_neg, smul_neg]; abel

/-- Difference of two Lie superderivations of parity `d`. -/
theorem IsLieSuperderivation.sub (hD₁ : IsLieSuperderivation ℒ d D₁)
    (hD₂ : IsLieSuperderivation ℒ d D₂) : IsLieSuperderivation ℒ d (D₁ - D₂) := by
  simpa only [sub_eq_add_neg] using hD₁.add hD₂.neg

/-- Scalar multiple of a Lie superderivation of parity `d`. -/
theorem IsLieSuperderivation.smul (hD : IsLieSuperderivation ℒ d D) (r : R) :
    IsLieSuperderivation ℒ d (r • D) := by
  rw [isLieSuperderivation_iff]
  refine ⟨hD.isHomogeneous.smul r, fun i x hx y ↦ ?_⟩
  simp only [LinearMap.smul_apply, hD.leibniz hx y, map_smul, smul_add]
  rcases Int.units_eq_one_or (koszulSign d i) with h | h <;> simp [h]

/-- The endomorphism supercommutator of Lie superderivations of parities `d₁` and `d₂` is a Lie
superderivation of parity `d₁ + d₂`. -/
theorem IsLieSuperderivation.supercommutator (hD₁ : IsLieSuperderivation ℒ d₁ D₁)
    (hD₂ : IsLieSuperderivation ℒ d₂ D₂) :
    IsLieSuperderivation ℒ (d₁ + d₂) (Superalgebra.supercommutator d₁ d₂ D₁ D₂) := by
  rw [isLieSuperderivation_iff]
  refine ⟨isHomogeneous_supercommutator hD₁.isHomogeneous hD₂.isHomogeneous, fun i x hx y ↦ ?_⟩
  have h12 : D₁ (D₂ (bracket ℒ x y)) =
      bracket ℒ (D₁ (D₂ x)) y + koszulSign d₁ (i + d₂) • bracket ℒ (D₂ x) (D₁ y) +
        koszulSign d₂ i • bracket ℒ (D₁ x) (D₂ y) +
        koszulSign (d₁ + d₂) i • bracket ℒ x (D₁ (D₂ y)) := by
    rw [hD₂.leibniz hx y, map_add, map_units_smul, hD₁.leibniz (hD₂.map_mem hx) y,
      hD₁.leibniz hx (D₂ y), smul_add, smul_smul, ← koszulSign_add_left, add_comm d₂ d₁]; abel
  have h21 : koszulSign d₁ d₂ • D₂ (D₁ (bracket ℒ x y)) =
      koszulSign d₁ d₂ • bracket ℒ (D₂ (D₁ x)) y + koszulSign d₂ i • bracket ℒ (D₁ x) (D₂ y) +
        koszulSign d₁ (i + d₂) • bracket ℒ (D₂ x) (D₁ y) +
        koszulSign (d₁ + d₂) i • bracket ℒ x (koszulSign d₁ d₂ • D₂ (D₁ y)) := by
    rw [hD₁.leibniz hx y, map_add, map_units_smul, hD₂.leibniz (hD₁.map_mem hx) y,
      hD₂.leibniz hx (D₁ y)]
    simp only [smul_add, smul_smul]
    rw [show koszulSign d₁ d₂ * koszulSign d₂ (i + d₁) = koszulSign d₂ i by
        rw [koszulSign_add_right, koszulSign_comm d₂ d₁, mul_left_comm, koszulSign_mul_self,
          mul_one],
      show koszulSign d₁ d₂ * koszulSign d₁ i = koszulSign d₁ (i + d₂) by
        rw [← koszulSign_add_right, add_comm],
      show (koszulSign d₁ d₂ * (koszulSign d₁ i * koszulSign d₂ i)) • bracket ℒ x (D₂ (D₁ y)) =
          koszulSign (d₁ + d₂) i • bracket ℒ x (koszulSign d₁ d₂ • D₂ (D₁ y)) by
        rw [← koszulSign_add_left, mul_comm (koszulSign d₁ d₂), ← smul_smul, map_units_smul]]
    abel
  rw [supercommutator_linearMap_apply, supercommutator_linearMap_apply,
    supercommutator_linearMap_apply, h12, h21, map_sub, LinearMap.sub_apply,
    map_units_smul (bracket ℒ), units_smul_linearMap_apply, map_sub, smul_sub]
  abel

end LieSuperderivationDot

section LieSuperderivationSubmodule
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- The `R`-submodule of parity-`d` Lie superderivations of `(L, ℒ)`. -/
def lieSuperderivationSubmodule (d : ZMod 2) : Submodule R (L →ₗ[R] L) where
  carrier := {D | IsLieSuperderivation ℒ d D}
  zero_mem' := isLieSuperderivation_zero ℒ d
  add_mem' hD₁ hD₂ := hD₁.add hD₂
  smul_mem' r _ hD := hD.smul r

@[simp, grind =] theorem mem_lieSuperderivationSubmodule_iff {d : ZMod 2} {D : L →ₗ[R] L} :
    D ∈ lieSuperderivationSubmodule ℒ d ↔ IsLieSuperderivation ℒ d D := Iff.rfl

/-- The total `R`-submodule `Der₀(L) ⊔ Der₁(L)` of Lie superderivations of `(L, ℒ)`. -/
def totalLieSuperderivationSubmodule : Submodule R (L →ₗ[R] L) :=
  lieSuperderivationSubmodule ℒ 0 ⊔ lieSuperderivationSubmodule ℒ 1

theorem totalLieSuperderivationSubmodule_def :
    totalLieSuperderivationSubmodule ℒ =
      lieSuperderivationSubmodule ℒ 0 ⊔ lieSuperderivationSubmodule ℒ 1 := rfl

/-- The even and odd Lie superderivation submodules intersect trivially. -/
theorem disjoint_lieSuperderivationSubmodule_zero_one :
    Disjoint (lieSuperderivationSubmodule ℒ 0) (lieSuperderivationSubmodule ℒ 1) := by
  rw [Submodule.disjoint_def]; intro D h0 h1
  refine linearMap_ext_of_mem ℒ fun i x hx ↦ eq_zero_of_mem_of_mem_add_one ℒ ?_ (h1.map_mem hx)
  simpa only [add_zero] using h0.map_mem hx

/-- For every homogeneous element `x ∈ ℒ d`, `bracket ℒ x` is a parity-`d` Lie superderivation. -/
theorem isLieSuperderivation_bracket {d : ZMod 2} {x : L} (hx : x ∈ ℒ d) :
    IsLieSuperderivation ℒ d (bracket ℒ x) :=
  ⟨LinearMap.isHomogeneous_def.mpr fun i _ hy ↦ by
      rw [add_comm i d]; exact bracket_mem_grading hx hy,
    fun _ _ hy z ↦ bracket_jacobi z hx hy⟩

end LieSuperderivationSubmodule
end LieSuperalgebra

/-! ### Ordinary Lie biderivations -/

namespace LieAlgebra

section InnerBiderivation
variable (R G : Type*) [CommRing R] [LieRing G] [LieAlgebra R G]

/-- The inner Lie biderivation `(x, y) ↦ c • ⁅x, y⁆` associated to a scalar `c : R`. -/
def innerBiderivation (c : R) : G →ₗ[R] G →ₗ[R] G :=
  c • LinearMap.mk₂ R (fun x y ↦ ⁅x, y⁆) add_lie smul_lie lie_add lie_smul

theorem innerBiderivation_def (c : R) : innerBiderivation R G c =
    c • LinearMap.mk₂ R (fun x y ↦ ⁅x, y⁆) add_lie smul_lie lie_add lie_smul := rfl

end InnerBiderivation

section Biderivation
variable {R G : Type*} [CommRing R] [LieRing G] [LieAlgebra R G]

/-- An `R`-bilinear map `φ : G →ₗ[R] G →ₗ[R] G` is a Lie biderivation if it is a Lie derivation in
both its right and left arguments. -/
def IsBiderivation (φ : G →ₗ[R] G →ₗ[R] G) : Prop :=
  (∀ x y z : G, φ x ⁅y, z⁆ = ⁅φ x y, z⁆ + ⁅y, φ x z⁆) ∧
    (∀ x y z : G, φ ⁅x, y⁆ z = ⁅φ x z, y⁆ + ⁅x, φ y z⁆)

theorem isBiderivation_def (φ : G →ₗ[R] G →ₗ[R] G) : IsBiderivation φ =
    ((∀ x y z : G, φ x ⁅y, z⁆ = ⁅φ x y, z⁆ + ⁅y, φ x z⁆) ∧
      (∀ x y z : G, φ ⁅x, y⁆ z = ⁅φ x z, y⁆ + ⁅x, φ y z⁆)) := rfl

@[simp, grind =] theorem isBiderivation_iff {φ : G →ₗ[R] G →ₗ[R] G} : IsBiderivation φ ↔
    (∀ x y z : G, φ x ⁅y, z⁆ = ⁅φ x y, z⁆ + ⁅y, φ x z⁆) ∧
      (∀ x y z : G, φ ⁅x, y⁆ z = ⁅φ x z, y⁆ + ⁅x, φ y z⁆) := Iff.rfl

/-- Fixing the left argument `x` of a Lie biderivation `φ` yields a `LieDerivation R G G`. -/
def IsBiderivation.toLieDerivationLeft {φ : G →ₗ[R] G →ₗ[R] G}
    (hφ : IsBiderivation φ) (x : G) : LieDerivation R G G where
  toLinearMap := φ x
  leibniz' a b := by rw [hφ.1 x a b, add_comm, sub_eq_add_neg, lie_skew]

@[simp, grind =] theorem IsBiderivation.toLieDerivationLeft_apply {φ : G →ₗ[R] G →ₗ[R] G}
    (hφ : IsBiderivation φ) (x y : G) : hφ.toLieDerivationLeft x y = φ x y := rfl

/-- A Lie biderivation `φ` is skew-symmetric if `φ x y = -φ y x` for all `x, y : G`. -/
def IsSkewSymmetricBiderivation (φ : G →ₗ[R] G →ₗ[R] G) : Prop :=
  IsBiderivation φ ∧ ∀ x y : G, φ x y = -φ y x

theorem isSkewSymmetricBiderivation_def (φ : G →ₗ[R] G →ₗ[R] G) :
    IsSkewSymmetricBiderivation φ = (IsBiderivation φ ∧ ∀ x y : G, φ x y = -φ y x) := rfl

@[simp, grind =] theorem isSkewSymmetricBiderivation_iff {φ : G →ₗ[R] G →ₗ[R] G} :
    IsSkewSymmetricBiderivation φ ↔ IsBiderivation φ ∧ ∀ x y : G, φ x y = -φ y x := Iff.rfl

/-- A skew-symmetric `R`-bilinear map that is a right Lie derivation is a skew-symmetric
biderivation. -/
theorem isSkewSymmetricBiderivation_of_right_derivation_of_skew {φ : G →ₗ[R] G →ₗ[R] G}
    (hright : ∀ x y z : G, φ x ⁅y, z⁆ = ⁅φ x y, z⁆ + ⁅y, φ x z⁆)
    (hskew : ∀ x y : G, φ x y = -φ y x) : IsSkewSymmetricBiderivation φ :=
  ⟨⟨hright, fun x y z ↦ by
      rw [hskew ⁅x, y⁆ z, hright z x y, neg_add, ← neg_lie, ← lie_neg, ← hskew x z, ← hskew y z]⟩,
    hskew⟩

@[simp, grind =] theorem innerBiderivation_apply (c : R) (x y : G) :
    innerBiderivation R G c x y = c • ⁅x, y⁆ := rfl

/-- Every inner Lie biderivation `c • ⁅·, ·⁆` is a skew-symmetric Lie biderivation. -/
theorem isSkewSymmetricBiderivation_innerBiderivation (c : R) :
    IsSkewSymmetricBiderivation (innerBiderivation R G c) :=
  isSkewSymmetricBiderivation_of_right_derivation_of_skew
    (fun x y z ↦ by
      rw [innerBiderivation_apply, innerBiderivation_apply, innerBiderivation_apply,
        leibniz_lie, smul_add, smul_lie, lie_smul])
    (fun x y ↦ by rw [innerBiderivation_apply, innerBiderivation_apply, ← smul_neg, ← lie_skew])

end Biderivation
end LieAlgebra

/-! ### Non-vacuity and non-tautology witnesses over nontrivial commutative rings -/

namespace LieSuperalgebra

open Superalgebra LinearMap

section Witnesses
variable (R : Type*) [CommRing R]

/-- The `2`-dimensional affine Lie ring on `R × R` (`[(a₁, b₁), (a₂, b₂)] = (0, a₁b₂ - b₁a₂)`). -/
@[instance_reducible] def affineLieRing : LieRing (R × R) where
  bracket x y := (0, x.1 * y.2 - x.2 * y.1)
  add_lie _ _ _ := Prod.ext (by simp) (by dsimp; ring)
  lie_add _ _ _ := Prod.ext (by simp) (by dsimp; ring)
  lie_self _ := Prod.ext rfl (by dsimp; ring)
  leibniz_lie _ _ _ := Prod.ext (by simp) (by dsimp; ring)

/-- The `2`-dimensional affine Lie `R`-algebra structure on `R × R`. -/
@[instance_reducible] def affineLieAlgebra : let _ := affineLieRing R; LieAlgebra R (R × R) :=
  let _ := affineLieRing R
  { lie_smul := fun r x y ↦ Prod.ext (by change (0 : R) = r * 0; simp)
      (by change x.1 * (r * y.2) - x.2 * (r * y.1) = r * (x.1 * y.2 - x.2 * y.1); ring) }

/-- `prodGrading R R R 0` is a graded submodule of `(R × R, prodGrading R R R)`. -/
theorem isGradedSubmodule_prodGrading_zero :
    IsGradedSubmodule (prodGrading R R R) (prodGrading R R R 0) := fun i _ hx ↦ by
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [proj_of_mem_same _ hx]; exact hx
  · rw [proj_of_mem_ne _ hx (by decide)]; exact zero_mem _

/-- Over a nontrivial `R`, the diagonal `R • (1, 1)` is not a graded submodule of `R × R`. -/
theorem not_isGradedSubmodule_diagonal [Nontrivial R] :
    ¬ IsGradedSubmodule (prodGrading R R R) (Submodule.span R {((1 : R), (1 : R))}) := fun h ↦ by
  have h10 : ((1 : R), (0 : R)) ∈ Submodule.span R {((1 : R), (1 : R))} := by
    simpa only [proj_prodGrading_zero] using h 0 _ (Submodule.subset_span rfl)
  rcases Submodule.mem_span_singleton.mp h10 with ⟨r, hr⟩
  exact one_ne_zero ((by simpa using congrArg Prod.fst hr : r = 1).symm.trans
    (by simpa using congrArg Prod.snd hr : r = 0))

/-- The non-homogeneous bilinear map `((a₁, b₁), (a₂, b₂)) ↦ (a₁ * a₂, a₁ * a₂)` on `R × R`. -/
def diagonalProdBilinearMap : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) :=
  LinearMap.mk₂ R (fun x y ↦ (x.1 * y.1, x.1 * y.1))
    (fun _ _ _ ↦ Prod.ext (add_mul _ _ _) (add_mul _ _ _))
    (fun _ _ _ ↦ Prod.ext (smul_mul_assoc _ _ _) (smul_mul_assoc _ _ _))
    (fun _ _ _ ↦ Prod.ext (mul_add _ _ _) (mul_add _ _ _))
    (fun _ _ _ ↦ Prod.ext (mul_smul_comm _ _ _) (mul_smul_comm _ _ _))

@[simp, grind =] theorem diagonalProdBilinearMap_apply (x y : R × R) :
    diagonalProdBilinearMap R x y = (x.1 * y.1, x.1 * y.1) := rfl

/-- On `End_R(R × R)`, the supercommutator bracket is a nonzero parity-`0` bilinear map. -/
theorem isHomogeneousBilinearMap_zero_endProdBracket [Nontrivial R] :
    let 𝒜 := homogeneousSubmodule (R := R) (S := R) (prodGrading R R R) (prodGrading R R R)
    IsHomogeneousBilinearMap 𝒜 0 (ofGradedAlgebra 𝒜).bracket ∧ (ofGradedAlgebra 𝒜).bracket ≠ 0 := by
  let 𝒜 := homogeneousSubmodule (R := R) (S := R) (prodGrading R R R) (prodGrading R R R)
  let _ := ofGradedAlgebra 𝒜
  refine ⟨isHomogeneousBilinearMap_zero_bracket 𝒜, fun h ↦ ?_⟩
  have hval := LinearMap.congr_fun (LinearMap.congr_fun h (oddNilpotentProdMap R))
    (LinearEquiv.prodComm R R R).toLinearMap
  rw [ofGradedAlgebra_bracket_apply_of_mem 𝒜
      (mem_homogeneousSubmodule.mpr (isHomogeneous_one_oddNilpotentProdMap R))
      (mem_homogeneousSubmodule.mpr (isHomogeneous_one_prodComm R)),
    LinearMap.zero_apply, LinearMap.zero_apply] at hval
  exact supercommutator_oddNilpotentProdMap_prodComm_ne_zero R hval

/-- Over a nontrivial `R`, `diagonalProdBilinearMap R` is not homogeneous of any parity `γ`. -/
theorem not_isHomogeneousBilinearMap_diagonalProdBilinearMap [Nontrivial R] (γ : ZMod 2) :
    ¬ IsHomogeneousBilinearMap (prodGrading R R R) γ (diagonalProdBilinearMap R) := fun h ↦ by
  have hmem := h (fst_one_mem_prodGrading_zero R) (fst_one_mem_prodGrading_zero R)
  simp only [diagonalProdBilinearMap_apply, mul_one, zero_add] at hmem
  exact one_one_notMem_prodGrading R γ hmem

/-- On the affine Lie algebra `R × R`, `prodGrading R R R 1` is an abelian subalgebra. -/
theorem isAbelianSubalgebra_affine_snd :
    let _ := affineLieRing R; let _ := affineLieAlgebra R; let _ := ofLieAlgebra R (R × R)
    IsAbelianSubalgebra (purelyEvenGrading R (R × R)) (prodGrading R R R 1) := by
  let _ := affineLieRing R; let _ := affineLieAlgebra R; let _ := ofLieAlgebra R (R × R)
  dsimp only; intro x hx y hy; refine Prod.ext rfl ?_
  change x.1 * y.2 - x.2 * y.1 = 0
  rw [(mem_prodGrading_one_iff R R R).mp hx, (mem_prodGrading_one_iff R R R).mp hy]; ring

/-- Over a nontrivial `R`, the full affine Lie algebra `R × R` is not abelian. -/
theorem not_isAbelianSubalgebra_affine_top [Nontrivial R] :
    let _ := affineLieRing R; let _ := affineLieAlgebra R; let _ := ofLieAlgebra R (R × R)
    ¬ IsAbelianSubalgebra (purelyEvenGrading R (R × R)) ⊤ := by
  let _ := affineLieRing R; let _ := affineLieAlgebra R; let _ := ofLieAlgebra R (R × R)
  dsimp only; intro h
  have h2 : (1 : R) * 1 - 0 * 0 = 0 := congrArg Prod.snd (h (1, 0) trivial (0, 1) trivial)
  simp at h2

/-- Over a nontrivial `R`, `ad (oddNilpotentProdMap R)` on `End_R(R × R)` is a nonzero odd
Lie superderivation. -/
theorem isLieSuperderivation_one_ad_oddNilpotentProdMap [Nontrivial R] :
    let 𝒜 := homogeneousSubmodule (R := R) (S := R) (prodGrading R R R) (prodGrading R R R)
    let _ := ofGradedAlgebra 𝒜
    IsLieSuperderivation 𝒜 1 ((ofGradedAlgebra 𝒜).bracket (oddNilpotentProdMap R)) ∧
      (ofGradedAlgebra 𝒜).bracket (oddNilpotentProdMap R) ≠ 0 := by
  let 𝒜 := homogeneousSubmodule (R := R) (S := R) (prodGrading R R R) (prodGrading R R R)
  let _ := ofGradedAlgebra 𝒜; dsimp only
  have h1 : oddNilpotentProdMap R ∈ 𝒜 1 :=
    mem_homogeneousSubmodule.mpr (isHomogeneous_one_oddNilpotentProdMap R)
  refine ⟨isLieSuperderivation_bracket 𝒜 h1, fun h ↦ ?_⟩
  have hval := LinearMap.congr_fun h (LinearEquiv.prodComm R R R).toLinearMap
  rw [ofGradedAlgebra_bracket_apply_of_mem 𝒜 h1
      (mem_homogeneousSubmodule.mpr (isHomogeneous_one_prodComm R)), LinearMap.zero_apply] at hval
  exact supercommutator_oddNilpotentProdMap_prodComm_ne_zero R hval

/-- Over a nontrivial `R`, `LinearMap.id` on `R × R` is not a Lie superderivation of any parity. -/
theorem not_isLieSuperderivation_id_affine [Nontrivial R] (d : ZMod 2) :
    let _ := affineLieRing R; let _ := affineLieAlgebra R; let _ := ofLieAlgebra R (R × R)
    ¬ IsLieSuperderivation (purelyEvenGrading R (R × R)) d LinearMap.id := by
  let _ := affineLieRing R; let _ := affineLieAlgebra R; let _ := ofLieAlgebra R (R × R)
  dsimp only; intro h
  have hleib := h.leibniz (mem_purelyEvenGrading_zero R (R × R) (1, 0)) (0, 1)
  simp only [LinearMap.id_apply, koszulSign_zero_right, one_smul] at hleib
  have h2 := congrArg Prod.snd hleib
  change (1 : R) * 1 - 0 * 0 = ((1 : R) * 1 - 0 * 0) + ((1 : R) * 1 - 0 * 0) at h2
  simp only [mul_one, mul_zero, sub_zero] at h2
  exact one_ne_zero (left_eq_add.mp h2)

/-- The non-skew-symmetric Lie biderivation `((a₁, b₁), (a₂, b₂)) ↦ (0, a₁ * b₂)` on `R × R`. -/
def affineNonSkewBiderivation : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) :=
  LinearMap.mk₂ R (fun x y ↦ (0, x.1 * y.2))
    (fun _ _ _ ↦ Prod.ext (by simp) (add_mul _ _ _))
    (fun _ _ _ ↦ Prod.ext (by simp) (smul_mul_assoc _ _ _))
    (fun _ _ _ ↦ Prod.ext (by simp) (mul_add _ _ _))
    (fun _ _ _ ↦ Prod.ext (by simp) (mul_smul_comm _ _ _))

@[simp, grind =] theorem affineNonSkewBiderivation_apply (x y : R × R) :
    affineNonSkewBiderivation R x y = (0, x.1 * y.2) := rfl

/-- Over a nontrivial `R`, `innerBiderivation R (R × R) 1` is a nonzero skew-symmetric
biderivation on the affine Lie algebra `R × R`. -/
theorem isSkewSymmetricBiderivation_affine_inner_one [Nontrivial R] :
    let _ := affineLieRing R; let _ := affineLieAlgebra R
    LieAlgebra.IsSkewSymmetricBiderivation (LieAlgebra.innerBiderivation R (R × R) 1) ∧
      LieAlgebra.innerBiderivation R (R × R) 1 ≠ 0 := by
  let _ := affineLieRing R; let _ := affineLieAlgebra R; dsimp only
  refine ⟨LieAlgebra.isSkewSymmetricBiderivation_innerBiderivation (1 : R), fun h ↦ ?_⟩
  have hval := congrArg Prod.snd (LinearMap.congr_fun (LinearMap.congr_fun h (1, 0)) (0, 1))
  change (1 : R) • ((1 : R) * 1 - 0 * 0) = 0 at hval; simp at hval

/-- Over a nontrivial `R`, `affineNonSkewBiderivation R` is a non-skew-symmetric biderivation. -/
theorem isBiderivation_and_not_skew_affineNonSkewBiderivation [Nontrivial R] :
    let _ := affineLieRing R; let _ := affineLieAlgebra R
    LieAlgebra.IsBiderivation (affineNonSkewBiderivation R) ∧
      ¬ LieAlgebra.IsSkewSymmetricBiderivation (affineNonSkewBiderivation R) := by
  let _ := affineLieRing R; let _ := affineLieAlgebra R; dsimp only
  refine ⟨⟨fun x y z ↦ Prod.ext (by change (0 : R) = 0 + 0; simp) (by
      change x.1 * (y.1 * z.2 - y.2 * z.1) =
        (0 * z.2 - x.1 * y.2 * z.1) + (y.1 * (x.1 * z.2) - y.2 * 0); ring),
    fun x y z ↦ Prod.ext (by change (0 : R) = 0 + 0; simp) (by
      change 0 * z.2 = (0 * y.2 - x.1 * z.2 * y.1) + (x.1 * (y.1 * z.2) - x.2 * 0); ring)⟩,
    fun h ↦ ?_⟩
  have hskew := congrArg Prod.snd (h.2 (1, 0) (0, 1))
  simp only [affineNonSkewBiderivation_apply, mul_one, mul_zero, Prod.snd_neg, neg_zero] at hskew
  exact one_ne_zero hskew

/-- Over a nontrivial `R`, `diagonalProdBilinearMap R` is not a Lie biderivation on `R × R`. -/
theorem not_isBiderivation_affine_diagonalProdBilinearMap [Nontrivial R] :
    let _ := affineLieRing R; let _ := affineLieAlgebra R
    ¬ LieAlgebra.IsBiderivation (diagonalProdBilinearMap R) := by
  let _ := affineLieRing R; let _ := affineLieAlgebra R; dsimp only; intro h
  have hright := congrArg Prod.snd (h.1 (1, 0) (1, 0) (0, 1))
  change (1 : R) * 0 = ((1 : R) * 1 * 1 - (1 : R) * 1 * 0) + ((1 : R) * (1 * 0) - 0 * (1 * 0))
    at hright
  simp only [mul_zero, mul_one, sub_zero, add_zero] at hright
  exact one_ne_zero hright.symm

end Witnesses

end LieSuperalgebra
