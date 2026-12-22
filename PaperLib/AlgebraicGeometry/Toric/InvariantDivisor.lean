module

public import PaperLib.Geometry.Toric.WeilDivisor
public import TauCeti.Geometry.Toric.Algebraic.Examples.ProjectiveLine.Basic

import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Geometry.Toric.Algebraic.Cone.Sublattice

/-!
# Torus-Invariant Weil Divisors and the Toric Class Group Exact Sequence

For a finite fan `Φ` of toric cones in an integral lattice `i : N →+ V`, the one-dimensional cones
`Φ.Ray` index the torus-invariant prime Weil divisors on the associated normal toric variety, and
each ray `ρ : Φ.Ray` carries a unique primitive lattice generator `Φ.rayGenerator ρ : N`. Every
character `m : N →+ ℤ` defines a principal torus-invariant divisor `Φ.principalDivisorHom m` taking
value `m (Φ.rayGenerator ρ)` at `ρ`, with cokernel the toric divisor class group
`Φ.ToricClassGroup`.

We establish the kernel characterization of `Φ.principalDivisorHom` via `Φ.raySublattice`, the
`ℝ`-spanning criterion (`Φ.HasSpanningRays`) for injectivity of `Φ.principalDivisorHom`, the
rational rank identity `Module.finrank ℚ (ℚ ⊗[ℤ] Φ.ToricClassGroup) + Module.finrank ℤ N =
Nat.card Φ.Ray`, the Smith-normal-form equivalence between `Φ.raySublattice = ⊤` and injectivity
plus torsion-freeness of `Φ.ToricClassGroup` (yielding freeness and the integral `finrank ℤ`
formula), and concrete class-group isomorphisms and separation witnesses on `ℙ¹`, a non-spanning ray
in `ℝ²`, and the singular cone `σ₂ = cone{(2, -1), (0, 1)}`.

## Main declarations

- `TauCeti.Toric.Fan.rayGenerator`, `TauCeti.Toric.Fan.primeDivisor`,
  `TauCeti.Toric.Fan.IsEffectiveDivisor`, `TauCeti.Toric.Fan.principalDivisorHom`,
  `TauCeti.Toric.Fan.ToricClassGroup`, `TauCeti.Toric.Fan.toToricClassGroup`,
  `TauCeti.Toric.Fan.liftToricClassGroup`: primitive ray generators, torus-invariant Weil divisors,
  principal character divisors, and the toric divisor class group.
- `TauCeti.Toric.Fan.raySublattice`, `TauCeti.Toric.Fan.HasSpanningRays`,
  `TauCeti.Toric.Fan.IsComplete.hasSpanningRays`,
  `TauCeti.Toric.Fan.principalDivisorHom_eq_zero_iff`,
  `TauCeti.Toric.Fan.principalDivisorHom_injective_iff`,
  `TauCeti.Toric.Fan.finrank_rat_toricClassGroup_add_finrank_eq`,
  `TauCeti.Toric.Fan.injective_and_hasUniqueDiv_toricClassGroup_iff`,
  `TauCeti.Toric.Fan.free_toricClassGroup_of_raySublattice_eq_top`,
  `TauCeti.Toric.Fan.finrank_toricClassGroup_add_finrank_eq_of_raySublattice_eq_top`: exactness,
  real-spanning injectivity criterion, rational rank identity, and full-sublattice freeness.
- `TauCeti.Toric.projectiveLinePosRay`, `TauCeti.Toric.projectiveLineNegRay`,
  `TauCeti.Toric.projectiveLineDegreeHom`, `TauCeti.Toric.projectiveLineToricClassGroupEquivInt`,
  `TauCeti.Toric.isEffectiveDivisor_primeDivisor_projectiveLinePosRay`,
  `TauCeti.Toric.not_isEffectiveDivisor_neg_primeDivisor`, `TauCeti.Toric.divisorSingularCone`,
  `TauCeti.Toric.divisorSingularFan`, `TauCeti.Toric.divisorSingularClassGroupEquivZMod2`: concrete
  witnesses on `ℙ¹`, non-spanning rays in `ℝ²`, and the singular cone `σ₂` with
  `Cl(Φ_{σ₂}) ≃+ ZMod 2`.

## References

* Bilal Balo, *Toric reduction of singularities for Newton nondegenerate $p$-forms*,
  arXiv:2507.05430 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped TensorProduct

namespace TauCeti.Toric.Fan

section Divisors

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- If `ρ.toCone ≤ σ`, then `i (Φ.rayGenerator ρ)` belongs to `σ`. -/
theorem rayGenerator_mem_of_le (Φ : Fan i) {ρ : Φ.Ray} {σ : Φ.cones} (h : ρ.toCone ≤ σ) :
    i (Φ.rayGenerator ρ) ∈ σ.val := h (Φ.rayGenerator_mem ρ)

/-- The image of every primitive ray generator lies in the support `Φ.support`. -/
theorem rayGenerator_mem_support (Φ : Fan i) (ρ : Φ.Ray) : i (Φ.rayGenerator ρ) ∈ Φ.support :=
  Φ.subset_support ρ.toCone.property (Φ.rayGenerator_mem ρ)

/-- Compatibility of `Fan.rayGenerator` with `Fan.Ray.ofToricRay`. -/
@[simp, grind =]
theorem rayGenerator_ofToricRay (Φ : Fan i) (σ : Φ.cones) (r : ToricRay σ.val) :
    Φ.rayGenerator (Ray.ofToricRay Φ σ r) =
        primitiveGenerator Φ.lattice (Φ.isToricCone σ.property) r := by
  rw [← Φ.primitiveGenerator_toToricRay σ (Ray.ofToricRay Φ σ r)
    (Ray.toCone_ofToricRay_le Φ σ r)]
  congr 1; apply ToricRay.toPointedCone_injective
  rw [Ray.toPointedCone_toToricRay, Ray.toCone_ofToricRay]

/-- A character belongs to `dualSemigroup Φ.lattice σ` iff it is nonnegative on the primitive
generators of all fan rays contained in `σ`. -/
theorem mem_dualSemigroup_iff_rayGenerator (Φ : Fan i) (σ : Φ.cones) (m : N →+ ℤ) :
    m ∈ dualSemigroup Φ.lattice σ.val ↔ ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → 0 ≤ m (Φ.rayGenerator ρ) := by
  rw [mem_dualSemigroup_iff_primitiveGenerator Φ.lattice (Φ.isToricCone σ.property)]
  exact ⟨fun hm ρ hρ ↦ Φ.primitiveGenerator_toToricRay σ ρ hρ ▸ hm _,
    fun hm r ↦ by
      simpa only [Φ.rayGenerator_ofToricRay σ r] using
        hm (Ray.ofToricRay Φ σ r) (Ray.toCone_ofToricRay_le Φ σ r)⟩

/-- The prime torus-invariant Weil divisor `D_ρ` corresponding to a ray `ρ` of `Φ`. -/
noncomputable def primeDivisor (Φ : Fan i) (ρ : Φ.Ray) : Φ.Ray →₀ ℤ :=
  Finsupp.single ρ 1

/-- Definitional unfolding of `Φ.primeDivisor ρ`. -/
theorem primeDivisor_def (Φ : Fan i) (ρ : Φ.Ray) : Φ.primeDivisor ρ = Finsupp.single ρ 1 := (rfl)

/-- `Φ.primeDivisor ρ` takes value `1` at `ρ`. -/
@[simp, grind =]
theorem primeDivisor_apply_self (Φ : Fan i) (ρ : Φ.Ray) : Φ.primeDivisor ρ ρ = 1 := by
  simp [primeDivisor_def]

/-- `Φ.primeDivisor ρ` vanishes on every ray distinct from `ρ`. -/
theorem primeDivisor_apply_of_ne (Φ : Fan i) {ρ ν : Φ.Ray} (h : ν ≠ ρ) :
    Φ.primeDivisor ρ ν = 0 := by simp [primeDivisor_def, h.symm]

/-- Every torus-invariant Weil divisor is the `ℤ`-linear combination of prime ray divisors. -/
theorem sum_primeDivisor (Φ : Fan i) (D : Φ.Ray →₀ ℤ) :
    D.sum (fun ρ a ↦ a • Φ.primeDivisor ρ) = D := by simp [primeDivisor_def]

/-- A torus-invariant Weil divisor `D : Φ.Ray →₀ ℤ` is *effective* when all ray coefficients are
nonnegative. -/
def IsEffectiveDivisor {Φ : Fan i} (D : Φ.Ray →₀ ℤ) : Prop :=
  ∀ ρ : Φ.Ray, 0 ≤ D ρ

/-- Equivalence characterizing `IsEffectiveDivisor D` by pointwise nonnegativity on all rays. -/
@[grind =]
theorem isEffectiveDivisor_iff {Φ : Fan i} {D : Φ.Ray →₀ ℤ} :
    IsEffectiveDivisor D ↔ ∀ ρ : Φ.Ray, 0 ≤ D ρ := Iff.rfl

/-- The zero divisor is effective. -/
@[simp]
theorem isEffectiveDivisor_zero (Φ : Fan i) : IsEffectiveDivisor (0 : Φ.Ray →₀ ℤ) := fun _ ↦ le_rfl

/-- Every prime ray divisor is effective. -/
@[simp]
theorem isEffectiveDivisor_primeDivisor (Φ : Fan i) (ρ : Φ.Ray) :
    IsEffectiveDivisor (Φ.primeDivisor ρ) := fun ν ↦ by
  classical
  rcases eq_or_ne ν ρ with rfl | hne <;> simp [Φ.primeDivisor_apply_of_ne, *]

/-- Sums of effective torus-invariant Weil divisors are effective. -/
theorem IsEffectiveDivisor.add {Φ : Fan i} {D₁ D₂ : Φ.Ray →₀ ℤ}
    (h₁ : IsEffectiveDivisor D₁) (h₂ : IsEffectiveDivisor D₂) :
    IsEffectiveDivisor (D₁ + D₂) :=
  fun ρ ↦ add_nonneg (h₁ ρ) (h₂ ρ)

/-- Nonnegative natural multiples of effective torus-invariant Weil divisors are effective. -/
theorem IsEffectiveDivisor.nsmul {Φ : Fan i} {D : Φ.Ray →₀ ℤ}
    (h : IsEffectiveDivisor D) (k : ℕ) : IsEffectiveDivisor (k • D) :=
  fun ρ ↦ nsmul_nonneg (h ρ) k

/-- The principal character divisor homomorphism `div_Φ : (N →+ ℤ) →+ (Φ.Ray →₀ ℤ)` sending `m` to
`∑_ρ m(u_ρ) D_ρ`. -/
noncomputable def principalDivisorHom (Φ : Fan i) : (N →+ ℤ) →+ (Φ.Ray →₀ ℤ) where
  toFun m := Finsupp.equivFunOnFinite.symm (fun ρ ↦ m (Φ.rayGenerator ρ))
  map_zero' := by ext ρ; simp
  map_add' _ _ := by ext ρ; simp

/-- Definitional unfolding of `Φ.principalDivisorHom m`. -/
theorem principalDivisorHom_def (Φ : Fan i) (m : N →+ ℤ) :
    Φ.principalDivisorHom m = Finsupp.equivFunOnFinite.symm (fun ρ ↦ m (Φ.rayGenerator ρ)) := (rfl)

/-- Coefficient of `Φ.principalDivisorHom m` at a ray `ρ`. -/
@[simp, grind =]
theorem principalDivisorHom_apply (Φ : Fan i) (m : N →+ ℤ) (ρ : Φ.Ray) :
    Φ.principalDivisorHom m ρ = m (Φ.rayGenerator ρ) := by simp [principalDivisorHom_def]

/-- The toric divisor class group `Cl(Φ)` of torus-invariant Weil divisors modulo principal
character divisors. -/
abbrev ToricClassGroup (Φ : Fan i) : Type _ := (Φ.Ray →₀ ℤ) ⧸ Φ.principalDivisorHom.range

/-- The quotient projection from torus-invariant Weil divisors to `Φ.ToricClassGroup`. -/
noncomputable def toToricClassGroup (Φ : Fan i) : (Φ.Ray →₀ ℤ) →+ Φ.ToricClassGroup :=
  QuotientAddGroup.mk' Φ.principalDivisorHom.range

/-- Definitional unfolding of `Φ.toToricClassGroup`. -/
theorem toToricClassGroup_def (Φ : Fan i) :
    Φ.toToricClassGroup = QuotientAddGroup.mk' Φ.principalDivisorHom.range := (rfl)

/-- The quotient projection `Φ.toToricClassGroup` is surjective. -/
theorem toToricClassGroup_surjective (Φ : Fan i) : Function.Surjective Φ.toToricClassGroup :=
  QuotientAddGroup.mk'_surjective Φ.principalDivisorHom.range

/-- `ToricClassGroup Φ` is finitely generated over `ℤ` because `Φ.Ray` is finite. -/
instance instModuleFiniteIntToricClassGroup (Φ : Fan i) : Module.Finite ℤ Φ.ToricClassGroup := by
  have : Module.Finite ℤ (Φ.Ray →₀ ℤ) := Module.Finite.of_basis Finsupp.basisSingleOne
  exact Module.Finite.of_surjective Φ.toToricClassGroup.toIntLinearMap
    Φ.toToricClassGroup_surjective

/-- The rationalized class group `ℚ ⊗[ℤ] Φ.ToricClassGroup` is finite-dimensional over `ℚ`. -/
scoped instance instModuleFiniteRatToricClassGroup (Φ : Fan i) :
    Module.Finite ℚ (ℚ ⊗[ℤ] Φ.ToricClassGroup) := inferInstance

/-- The kernel of `Φ.toToricClassGroup` is the subgroup of principal character divisors. -/
@[simp]
theorem ker_toToricClassGroup (Φ : Fan i) :
    Φ.toToricClassGroup.ker = Φ.principalDivisorHom.range :=
  QuotientAddGroup.ker_mk' Φ.principalDivisorHom.range

/-- A Weil divisor vanishes in `Φ.ToricClassGroup` iff it is a principal character divisor. -/
@[simp, grind =]
theorem toToricClassGroup_eq_zero_iff (Φ : Fan i) {D : Φ.Ray →₀ ℤ} :
    Φ.toToricClassGroup D = 0 ↔ D ∈ Φ.principalDivisorHom.range := by
  rw [← AddMonoidHom.mem_ker, ker_toToricClassGroup]

/-- Every principal character divisor represents `0` in `Φ.ToricClassGroup`. -/
@[simp, grind =]
theorem toToricClassGroup_principalDivisorHom (Φ : Fan i) (m : N →+ ℤ) :
    Φ.toToricClassGroup (Φ.principalDivisorHom m) = 0 :=
  (Φ.toToricClassGroup_eq_zero_iff).2 ⟨m, rfl⟩

/-- Two Weil divisors represent the same class iff their difference is principal. -/
theorem toToricClassGroup_eq_iff (Φ : Fan i) {D₁ D₂ : Φ.Ray →₀ ℤ} :
    Φ.toToricClassGroup D₁ = Φ.toToricClassGroup D₂ ↔
      D₁ - D₂ ∈ Φ.principalDivisorHom.range := by
  rw [← sub_eq_zero, ← map_sub, toToricClassGroup_eq_zero_iff]

/-- Exactness of `(N →+ ℤ) → (Φ.Ray →₀ ℤ) → Φ.ToricClassGroup` at `Φ.Ray →₀ ℤ`. -/
theorem exact_principalDivisorHom_toToricClassGroup (Φ : Fan i) :
    Function.Exact Φ.principalDivisorHom Φ.toToricClassGroup := fun D ↦ by
  rw [Set.mem_range, ← AddMonoidHom.mem_range, ← Φ.toToricClassGroup_eq_zero_iff]

/-- Universal property of `Φ.ToricClassGroup` descending homomorphisms vanishing on principal
character divisors. -/
noncomputable def liftToricClassGroup {G : Type*} [AddCommGroup G] (Φ : Fan i)
    (f : (Φ.Ray →₀ ℤ) →+ G) (hf : ∀ m : N →+ ℤ, f (Φ.principalDivisorHom m) = 0) :
    Φ.ToricClassGroup →+ G :=
  QuotientAddGroup.lift Φ.principalDivisorHom.range f (by rintro _ ⟨m, rfl⟩; exact hf m)

/-- Evaluation of `Φ.liftToricClassGroup f hf` on a divisor class `Φ.toToricClassGroup D`. -/
@[simp, grind =]
theorem liftToricClassGroup_toToricClassGroup {G : Type*} [AddCommGroup G] (Φ : Fan i)
    (f : (Φ.Ray →₀ ℤ) →+ G) (hf : ∀ m : N →+ ℤ, f (Φ.principalDivisorHom m) = 0) (D : Φ.Ray →₀ ℤ) :
    Φ.liftToricClassGroup f hf (Φ.toToricClassGroup D) = f D := (rfl)

end Divisors

section ExactSequence

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The sublattice `N_Φ = span_ℤ { u_ρ : ρ ∈ Φ.Ray } ⊆ N` generated by the primitive ray
generators of `Φ`. -/
noncomputable def raySublattice (Φ : Fan i) : AddSubgroup N :=
  AddSubgroup.closure (Set.range Φ.rayGenerator)

/-- Definitional unfolding of `Φ.raySublattice`. -/
theorem raySublattice_def (Φ : Fan i) :
    Φ.raySublattice = AddSubgroup.closure (Set.range Φ.rayGenerator) := (rfl)

/-- Every primitive ray generator of `Φ` belongs to `Φ.raySublattice`. -/
theorem rayGenerator_mem_raySublattice (Φ : Fan i) (ρ : Φ.Ray) :
    Φ.rayGenerator ρ ∈ Φ.raySublattice :=
  AddSubgroup.subset_closure ⟨ρ, rfl⟩

/-- `Φ.raySublattice ≤ H` iff `H` contains every primitive ray generator of `Φ`. -/
@[grind =]
theorem raySublattice_le_iff (Φ : Fan i) {H : AddSubgroup N} :
    Φ.raySublattice ≤ H ↔ ∀ ρ : Φ.Ray, Φ.rayGenerator ρ ∈ H := by
  rw [raySublattice_def, AddSubgroup.closure_le, Set.range_subset_iff]; rfl

/-- A finite fan `Φ` *has spanning rays* when the real images `i (Φ.rayGenerator ρ)` span `V`
over `ℝ`. -/
def HasSpanningRays (Φ : Fan i) : Prop := Submodule.span ℝ (Set.range (i ∘ Φ.rayGenerator)) = ⊤

/-- Definitional unfolding of `Φ.HasSpanningRays`. -/
theorem hasSpanningRays_def (Φ : Fan i) :
    Φ.HasSpanningRays ↔ Submodule.span ℝ (Set.range (i ∘ Φ.rayGenerator)) = ⊤ := Iff.rfl

/-- Elementwise characterization of `Φ.HasSpanningRays`. -/
@[grind =]
theorem hasSpanningRays_iff (Φ : Fan i) :
    Φ.HasSpanningRays ↔ ∀ v : V, v ∈ Submodule.span ℝ (Set.range (i ∘ Φ.rayGenerator)) := by
  rw [hasSpanningRays_def, Submodule.eq_top_iff']

/-- The `ℝ`-linear span of `Φ.support` coincides with the `ℝ`-linear span of the ray generators. -/
theorem span_support_eq_span_rayGenerator (Φ : Fan i) :
    Submodule.span ℝ Φ.support = Submodule.span ℝ (Set.range (i ∘ Φ.rayGenerator)) := by
  refine le_antisymm (Submodule.span_le.2 fun x hx ↦ ?_) (Submodule.span_mono ?_)
  · obtain ⟨σ, hσ, hxσ⟩ := Φ.mem_support.1 hx
    have hxσ' : x ∈ PointedCone.hull ℝ
        ((i ∘ Φ.rayGenerator) '' {ρ : Φ.Ray | ρ.toCone ≤ ⟨σ, hσ⟩}) := by
      rwa [Φ.hull_rayGenerator_eq_cone ⟨σ, hσ⟩]
    exact Submodule.span_mono (Set.image_subset_range _ _) (PointedCone.hull_le_span ℝ _ hxσ')
  · rintro _ ⟨ρ, rfl⟩
    exact Φ.rayGenerator_mem_support ρ

/-- `Φ` has spanning rays iff the real linear span of `Φ.support` is `⊤`. -/
theorem hasSpanningRays_iff_span_support_eq_top (Φ : Fan i) :
    Φ.HasSpanningRays ↔ Submodule.span ℝ Φ.support = ⊤ := by
  rw [hasSpanningRays_def, span_support_eq_span_rayGenerator]

/-- Any fan containing a full-dimensional cone has spanning rays. -/
theorem hasSpanningRays_of_exists_span_cone_eq_top {Φ : Fan i} {σ : PointedCone ℝ V}
    (hσ : σ ∈ Φ.cones) (hspan : Submodule.span ℝ (σ : Set V) = ⊤) : Φ.HasSpanningRays := by
  rw [hasSpanningRays_iff_span_support_eq_top, eq_top_iff, ← hspan]
  exact Submodule.span_mono (Φ.subset_support hσ)

/-- Every complete fan has spanning rays. -/
theorem IsComplete.hasSpanningRays {Φ : Fan i} (hΦ : Φ.IsComplete) : Φ.HasSpanningRays := by
  rw [hasSpanningRays_iff_span_support_eq_top, eq_top_iff]; intro v _
  obtain ⟨σ, hσ, hv⟩ := Φ.isComplete_iff.1 hΦ v
  exact Submodule.subset_span (Φ.subset_support hσ hv)

/-- `Φ.principalDivisorHom m = 0` iff `m` vanishes on `Φ.raySublattice`. -/
theorem principalDivisorHom_eq_zero_iff (Φ : Fan i) (m : N →+ ℤ) :
    Φ.principalDivisorHom m = 0 ↔ Φ.raySublattice ≤ m.ker := by
  rw [DFunLike.ext_iff, raySublattice_le_iff]; simp [AddMonoidHom.mem_ker]

/-- `Φ.principalDivisorHom m = 0` iff `m_ℝ` vanishes on every cone of `Φ`. -/
theorem principalDivisorHom_eq_zero_iff_forall_realCharacter_eq_zero (Φ : Fan i) (m : N →+ ℤ) :
    Φ.principalDivisorHom m = 0 ↔
      ∀ σ ∈ Φ.cones, ∀ x ∈ σ, Φ.lattice.realCharacter m x = 0 := by
  rw [DFunLike.ext_iff]
  refine ⟨fun hm σ hσ x hx ↦ ?_, fun hm ρ ↦ ?_⟩
  · have hker : Submodule.span ℝ Φ.support ≤ LinearMap.ker (Φ.lattice.realCharacter m) := by
      rw [span_support_eq_span_rayGenerator, Submodule.span_le, Set.range_subset_iff]
      intro ρ
      simpa [principalDivisorHom_apply] using congrArg (Int.cast (R := ℝ)) (hm ρ)
    exact hker (Submodule.subset_span (Φ.subset_support hσ hx))
  · have h0 := hm ρ.toCone.val ρ.toCone.property (i (Φ.rayGenerator ρ)) (Φ.rayGenerator_mem ρ)
    rw [Φ.lattice.realCharacter_apply, Int.cast_eq_zero] at h0
    simpa using h0

/-- `Φ.principalDivisorHom` is injective if and only if the ray generators of `Φ` span `V` over
`ℝ`. -/
theorem principalDivisorHom_injective_iff (Φ : Fan i) :
    Function.Injective Φ.principalDivisorHom ↔ Φ.HasSpanningRays := by
  constructor
  · intro hinj
    let C : PointedCone ℝ V := PointedCone.hull ℝ (Set.range (i ∘ Φ.rayGenerator))
    let W : Submodule ℝ V := Submodule.span ℝ (Set.range (i ∘ Φ.rayGenerator))
    let K : AddSubgroup N := coneSublattice i C
    have hKspan : Submodule.span ℝ (C : Set V) = W :=
      le_antisymm (Submodule.span_le.2 (PointedCone.hull_le_span ℝ _))
        (Submodule.span_mono PointedCone.subset_hull)
    have _ := Φ.lattice.finite
    by_cases hsub : Subsingleton (N ⧸ K)
    · rw [hasSpanningRays_def, eq_top_iff, ← Φ.lattice.span_range_eq_top, Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      have hnK : n ∈ K := (QuotientAddGroup.eq_zero_iff n).1 (Subsingleton.elim _ _)
      rwa [mem_coneSublattice, hKspan] at hnK
    · have : Nontrivial (N ⧸ K) := not_subsingleton_iff_nontrivial.1 hsub
      let b := Module.Free.chooseBasis ℤ (N ⧸ K)
      obtain ⟨j⟩ := b.index_nonempty
      let π : N →+ N ⧸ K := QuotientAddGroup.mk' K
      let m : N →+ ℤ := (b.coord j).toAddMonoidHom.comp π
      have hm0 : Φ.principalDivisorHom m = 0 := by
        ext ρ
        have hρK : Φ.rayGenerator ρ ∈ K := by
          rw [mem_coneSublattice, hKspan]
          exact Submodule.subset_span ⟨ρ, rfl⟩
        have hπ0 : π (Φ.rayGenerator ρ) = 0 := (QuotientAddGroup.eq_zero_iff _).2 hρK
        simp [m, hπ0]
      obtain ⟨n₀, hn₀⟩ := QuotientAddGroup.mk'_surjective K (b j)
      have hm_ne : m ≠ 0 := fun h0 ↦ by
        have h1 : m n₀ = 0 := by simp [h0]
        have h2 : m n₀ = 1 := by
          change (b.coord j) (π n₀) = 1
          rw [show π n₀ = b j from hn₀]
          simp [Module.Basis.coord_apply]
        omega
      exact (hm_ne (hinj (hm0.trans (map_zero _).symm))).elim
  · intro hspan
    rw [injective_iff_map_eq_zero]
    intro m hm
    have hker : Submodule.span ℝ (Set.range (i ∘ Φ.rayGenerator)) ≤
        LinearMap.ker (Φ.lattice.realCharacter m) := by
      rw [Submodule.span_le, Set.range_subset_iff]
      intro ρ
      have h0 : m (Φ.rayGenerator ρ) = 0 := by simpa using DFunLike.congr_fun hm ρ
      simp [h0]
    rw [(Φ.hasSpanningRays_def).1 hspan, top_le_iff] at hker
    apply Φ.lattice.realCharacter_injective; rw [map_zero]; ext v
    exact LinearMap.mem_ker.1 (hker ▸ Submodule.mem_top)

/-- Rational rank formula `dim_ℚ (ℚ ⊗ Cl(Φ)) + rk_ℤ N = |Φ(1)|` when `Φ.HasSpanningRays`. -/
theorem finrank_rat_toricClassGroup_add_finrank_eq {Φ : Fan i} (hΦ : Φ.HasSpanningRays) :
    Module.finrank ℚ (ℚ ⊗[ℤ] Φ.ToricClassGroup) + Module.finrank ℤ N = Nat.card Φ.Ray := by
  let _ := Φ.lattice.free
  let _ := Φ.lattice.finite
  let f := Φ.principalDivisorHom.toIntLinearMap
  let g := Φ.toToricClassGroup.toIntLinearMap
  have hinj : Function.Injective f := (Φ.principalDivisorHom_injective_iff).2 hΦ
  have hsurj : Function.Surjective g := Φ.toToricClassGroup_surjective
  let fQ : (ℚ ⊗[ℤ] (N →+ ℤ)) →ₗ[ℚ] (ℚ ⊗[ℤ] (Φ.Ray →₀ ℤ)) := f.baseChange ℚ
  let gQ : (ℚ ⊗[ℤ] (Φ.Ray →₀ ℤ)) →ₗ[ℚ] (ℚ ⊗[ℤ] Φ.ToricClassGroup) := g.baseChange ℚ
  have hinjQ : Function.Injective fQ := Module.Flat.lTensor_preserves_injective_linearMap f hinj
  have hsurjQ : Function.Surjective gQ := LinearMap.lTensor_surjective ℚ hsurj
  have hkerQ : LinearMap.ker gQ = LinearMap.range fQ :=
    LinearMap.exact_iff.1 (lTensor_exact ℚ Φ.exact_principalDivisorHom_toToricClassGroup hsurj)
  have : Module.Free ℤ (Φ.Ray →₀ ℤ) := Module.Free.of_basis Finsupp.basisSingleOne
  have : Module.Finite ℤ (Φ.Ray →₀ ℤ) := Module.Finite.of_basis Finsupp.basisSingleOne
  have : Module.Finite ℚ (ℚ ⊗[ℤ] (Φ.Ray →₀ ℤ)) := inferInstance
  have hrn := LinearMap.finrank_range_add_finrank_ker gQ
  rw [LinearMap.range_eq_top.2 hsurjQ, finrank_top, hkerQ, LinearMap.finrank_range_of_inj hinjQ]
    at hrn
  let bN := Module.Free.chooseBasis ℤ N
  let bM : Module.Basis _ ℤ (N →+ ℤ) := bN.dualBasis.map (addMonoidHomLequivInt ℤ).symm
  have : Module.Free ℤ (N →+ ℤ) := Module.Free.of_basis bM
  have hfinM : Module.finrank ℚ (ℚ ⊗[ℤ] (N →+ ℤ)) = Module.finrank ℤ N := by
    rw [Module.finrank_baseChange (R := ℚ) (S := ℤ) (M' := N →+ ℤ),
      Module.finrank_eq_card_basis bM, Module.finrank_eq_card_basis bN]
  have hfinDiv : Module.finrank ℚ (ℚ ⊗[ℤ] (Φ.Ray →₀ ℤ)) = Nat.card Φ.Ray := by
    rw [Module.finrank_baseChange (R := ℚ) (S := ℤ) (M' := Φ.Ray →₀ ℤ),
      Module.finrank_eq_nat_card_basis (Finsupp.basisSingleOne (R := ℤ) (ι := Φ.Ray))]
  rw [hfinM, hfinDiv] at hrn
  exact hrn

/-- If the primitive ray generators generate `N` over `ℤ`, then they span `V` over `ℝ`. -/
theorem hasSpanningRays_of_raySublattice_eq_top {Φ : Fan i} (h : Φ.raySublattice = ⊤) :
    Φ.HasSpanningRays := by
  rw [hasSpanningRays_def, eq_top_iff, ← Φ.lattice.span_range_eq_top, Submodule.span_le]
  rintro _ ⟨n, rfl⟩
  have hle : Φ.raySublattice ≤
      (Submodule.span ℝ (Set.range (i ∘ Φ.rayGenerator))).toAddSubgroup.comap i :=
    (Φ.raySublattice_le_iff).2 fun ρ ↦ Submodule.subset_span ⟨ρ, rfl⟩
  exact hle (h ▸ AddSubgroup.mem_top n)

/-- If `Φ.raySublattice = ⊤`, then `Φ.principalDivisorHom` is injective. -/
theorem principalDivisorHom_injective_of_raySublattice_eq_top {Φ : Fan i}
    (h : Φ.raySublattice = ⊤) : Function.Injective Φ.principalDivisorHom :=
  (Φ.principalDivisorHom_injective_iff).2 (hasSpanningRays_of_raySublattice_eq_top h)

/-- If `Φ.raySublattice = ⊤`, then `Φ.ToricClassGroup` is torsion-free (`HasUniqueDiv`). -/
theorem hasUniqueDiv_toricClassGroup_of_raySublattice_eq_top {Φ : Fan i}
    (h : Φ.raySublattice = ⊤) : HasUniqueDiv Φ.ToricClassGroup := by
  rw [← Module.isTorsionFree_int_iff_hasUniqueDiv, Module.isTorsionFree_iff_smul_eq_zero]
  intro k x hkx
  rcases eq_or_ne k 0 with rfl | hk
  · exact Or.inl rfl
  refine Or.inr ?_
  obtain ⟨D, rfl⟩ := Φ.toToricClassGroup_surjective x
  rw [← map_zsmul, toToricClassGroup_eq_zero_iff] at hkx
  obtain ⟨m, hm⟩ := hkx
  have hdvd : ∀ n : N, k ∣ m n := by
    let H : AddSubgroup N :=
      { carrier := {n | k ∣ m n}
        zero_mem' := by simp
        add_mem' := fun {a b} ha hb ↦ by change k ∣ m (a + b); rw [map_add]; exact dvd_add ha hb
        neg_mem' := fun {a} ha ↦ by change k ∣ m (-a); rw [map_neg]; exact ha.neg_right }
    have hle : Φ.raySublattice ≤ H := (Φ.raySublattice_le_iff).2 fun ρ ↦
      ⟨D ρ, by simpa [zsmul_eq_mul] using DFunLike.congr_fun hm ρ⟩
    exact fun n ↦ hle (h ▸ AddSubgroup.mem_top n)
  let m' : N →+ ℤ :=
    { toFun := fun n ↦ m n / k
      map_zero' := by simp
      map_add' := fun a b ↦ mul_left_cancel₀ hk (by
        rw [mul_add, Int.mul_ediv_cancel' (hdvd (a + b)), map_add,
          Int.mul_ediv_cancel' (hdvd a), Int.mul_ediv_cancel' (hdvd b)]) }
  have hD : D = Φ.principalDivisorHom m' := by
    ext ρ
    apply mul_left_cancel₀ hk
    have hρ : m (Φ.rayGenerator ρ) = k * D ρ := by
      simpa [zsmul_eq_mul] using DFunLike.congr_fun hm ρ
    calc
      k * D ρ = m (Φ.rayGenerator ρ) := hρ.symm
      _ = k * (m (Φ.rayGenerator ρ) / k) := (Int.mul_ediv_cancel' (hdvd _)).symm
      _ = k * Φ.principalDivisorHom m' ρ := rfl
  rw [hD, toToricClassGroup_principalDivisorHom]

/-- `Φ.principalDivisorHom` is injective and `Φ.ToricClassGroup` is torsion-free iff
`Φ.raySublattice = ⊤`. -/
theorem injective_and_hasUniqueDiv_toricClassGroup_iff (Φ : Fan i) :
    (Function.Injective Φ.principalDivisorHom ∧ HasUniqueDiv Φ.ToricClassGroup) ↔
      Φ.raySublattice = ⊤ := by
  refine ⟨fun ⟨hinj, htf⟩ ↦ ?_, fun h ↦
    ⟨principalDivisorHom_injective_of_raySublattice_eq_top h,
      hasUniqueDiv_toricClassGroup_of_raySublattice_eq_top h⟩⟩
  let _ := Φ.lattice.free
  let _ := Φ.lattice.finite
  let L : Submodule ℤ N := Φ.raySublattice.toIntSubmodule
  let ⟨r, bN, bL, f, a, snf⟩ := L.smithNormalForm (Module.Free.chooseBasis ℤ N)
  have hf_surj : Function.Surjective f := fun j₀ ↦ by
    by_contra hj₀
    let m : N →+ ℤ := (bN.coord j₀).toAddMonoidHom
    have hm0 : Φ.principalDivisorHom m = 0 := by
      ext ρ
      have hρL : Φ.rayGenerator ρ ∈ L := Φ.rayGenerator_mem_raySublattice ρ
      have hrepr : Φ.rayGenerator ρ =
          ∑ t : Fin r, bL.repr ⟨Φ.rayGenerator ρ, hρL⟩ t • (bL t : N) := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
          congrArg Subtype.val (bL.sum_repr ⟨Φ.rayGenerator ρ, hρL⟩).symm
      simp only [principalDivisorHom_apply, FunLike.coe_zero, Pi.zero_apply]
      rw [hrepr, map_sum]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have hfs : f t ≠ j₀ := fun heq ↦ hj₀ ⟨t, heq⟩
      change m (bL.repr ⟨Φ.rayGenerator ρ, hρL⟩ t • (bL t : N)) = 0
      rw [map_zsmul, snf t, map_zsmul]
      have hcoord : m (bN (f t)) = 0 := by
        change (bN.coord j₀) (bN (f t)) = 0
        rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hfs.symm]
      simp [hcoord]
    have hm1 : m (bN j₀) = 1 := by
      change (bN.coord j₀) (bN j₀) = 1; simp [Module.Basis.coord_apply]
    rw [hinj (hm0.trans (map_zero _).symm), AddMonoidHom.zero_apply] at hm1
    omega
  have ha_unit : ∀ s : Fin r, IsUnit (a s) := fun s ↦ by
    have has0 : a s ≠ 0 := fun h0 ↦
      Module.Basis.ne_zero bL s (Subtype.coe_injective (by simp [snf s, h0]))
    let m : N →+ ℤ := (bN.coord (f s)).toAddMonoidHom
    have hdvdL : ∀ x ∈ L, a s ∣ m x := fun x hx ↦ by
      have hrepr : x = ∑ t : Fin r, bL.repr ⟨x, hx⟩ t • (bL t : N) := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
          congrArg Subtype.val (bL.sum_repr ⟨x, hx⟩).symm
      rw [hrepr, map_sum]
      refine Finset.dvd_sum fun t _ ↦ ?_
      rw [map_zsmul, snf t, map_zsmul, zsmul_eq_mul, zsmul_eq_mul]
      by_cases hts : t = s
      · subst hts
        have h1 : m (bN (f t)) = 1 := by
          change (bN.coord (f t)) (bN (f t)) = 1; simp [Module.Basis.coord_apply]
        rw [h1, mul_one]; exact dvd_mul_left (a t) _
      · have h0 : m (bN (f t)) = 0 := by
          change (bN.coord (f s)) (bN (f t)) = 0
          rw [Module.Basis.coord_apply, Module.Basis.repr_self,
            Finsupp.single_eq_of_ne (f.injective.ne (Ne.symm hts))]
        rw [h0, mul_zero, mul_zero]; exact dvd_zero _
    let D : Φ.Ray →₀ ℤ := Finsupp.equivFunOnFinite.symm (fun ρ ↦ m (Φ.rayGenerator ρ) / a s)
    have hD : a s • D = Φ.principalDivisorHom m := by
      ext ρ
      have hDa : D ρ = m (Φ.rayGenerator ρ) / a s := by simp [D]
      rw [FunLike.coe_smul, Pi.smul_apply, zsmul_eq_mul, hDa, principalDivisorHom_apply]
      exact Int.mul_ediv_cancel' (hdvdL _ (Φ.rayGenerator_mem_raySublattice ρ))
    have htor : a s • Φ.toToricClassGroup D = 0 := by
      rw [← map_zsmul, hD, toToricClassGroup_principalDivisorHom]
    have _ : Module.IsTorsionFree ℤ Φ.ToricClassGroup :=
      (Module.isTorsionFree_int_iff_hasUniqueDiv).2 htf
    obtain ⟨m', hm'⟩ := (Φ.toToricClassGroup_eq_zero_iff).1
      ((smul_eq_zero_iff_right has0).1 htor)
    have hmm' : a s • m' = m := hinj (by rw [map_zsmul, hm', hD])
    have heval : a s * m' (bN (f s)) = 1 := by
      have h1 := DFunLike.congr_fun hmm' (bN (f s))
      have hm1 : m (bN (f s)) = 1 := by
        change (bN.coord (f s)) (bN (f s)) = 1; simp [Module.Basis.coord_apply]
      simpa [zsmul_eq_mul, hm1] using h1
    exact isUnit_iff_exists_inv.2 ⟨m' (bN (f s)), heval⟩
  have hLtop : L = ⊤ := by
    rw [eq_top_iff, ← bN.span_eq, Submodule.span_le, Set.range_subset_iff]
    intro j
    obtain ⟨s, rfl⟩ := hf_surj j
    obtain ⟨u, hu⟩ := ha_unit s
    have hmem : ((u⁻¹ : ℤˣ) : ℤ) • (bL s : N) ∈ L := L.smul_mem _ (bL s).property
    rwa [snf s, smul_smul, ← hu, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at hmem
  ext n
  exact ⟨fun _ ↦ AddSubgroup.mem_top n, fun _ ↦ hLtop.ge Submodule.mem_top⟩

/-- When `Φ.raySublattice = ⊤`, `Φ.ToricClassGroup` is a free `ℤ`-module. -/
theorem free_toricClassGroup_of_raySublattice_eq_top {Φ : Fan i} (h : Φ.raySublattice = ⊤) :
    Module.Free ℤ Φ.ToricClassGroup := by
  have _ : HasUniqueDiv Φ.ToricClassGroup := hasUniqueDiv_toricClassGroup_of_raySublattice_eq_top h
  have _ : Module.IsTorsionFree ℤ Φ.ToricClassGroup :=
    (Module.isTorsionFree_int_iff_hasUniqueDiv).2 inferInstance
  exact Module.free_of_finite_type_torsion_free'

/-- When `Φ.raySublattice = ⊤`, `finrank ℤ Φ.ToricClassGroup + finrank ℤ N = Nat.card Φ.Ray`. -/
theorem finrank_toricClassGroup_add_finrank_eq_of_raySublattice_eq_top {Φ : Fan i}
    (h : Φ.raySublattice = ⊤) :
    Module.finrank ℤ Φ.ToricClassGroup + Module.finrank ℤ N = Nat.card Φ.Ray := by
  let _ : Module.Free ℤ Φ.ToricClassGroup := free_toricClassGroup_of_raySublattice_eq_top h
  rw [← Module.finrank_baseChange (R := ℚ) (S := ℤ) (M' := Φ.ToricClassGroup)]
  exact finrank_rat_toricClassGroup_add_finrank_eq (hasSpanningRays_of_raySublattice_eq_top h)

end ExactSequence

end TauCeti.Toric.Fan

namespace TauCeti.Toric

section ProjectiveLineClassGroup

/-- The positive standard ray of `projectiveLineFan` (`ℙ¹`). -/
noncomputable def projectiveLinePosRay : projectiveLineFan.Ray :=
  ⟨⟨affineRayCone, affineRayCone_mem_projectiveLineFan⟩, by
    change Module.finrank ℝ (Submodule.span ℝ (affineRayCone : Set (Fin 1 → ℝ))) = 1
    rw [affineRayCone_def]
    exact PointedCone.finrank_span_coe_hull_singleton (one_ne_zero (α := Fin 1 → ℝ))⟩

/-- The negative standard ray of `projectiveLineFan` (`ℙ¹`). -/
noncomputable def projectiveLineNegRay : projectiveLineFan.Ray :=
  ⟨⟨negativeRayCone, negativeRayCone_mem_projectiveLineFan⟩, by
    change Module.finrank ℝ (Submodule.span ℝ (negativeRayCone : Set (Fin 1 → ℝ))) = 1
    rw [negativeRayCone_def]
    exact PointedCone.finrank_span_coe_hull_singleton
      (neg_ne_zero.2 (one_ne_zero (α := Fin 1 → ℝ)))⟩

/-- The positive and negative rays of `projectiveLineFan` are distinct. -/
theorem projectiveLinePosRay_ne_negRay : projectiveLinePosRay ≠ projectiveLineNegRay := fun h ↦ by
  have hcone : affineRayCone = negativeRayCone :=
    congrArg (fun ρ : projectiveLineFan.Ray ↦ ρ.toCone.val) h
  have hmem : (1 : Fin 1 → ℝ) ∈ negativeRayCone := by
    rw [← hcone, mem_affineRayCone_iff]; norm_num
  rw [mem_negativeRayCone_iff] at hmem; norm_num at hmem

/-- Every ray of `projectiveLineFan` is either `projectiveLinePosRay` or `projectiveLineNegRay`. -/
theorem eq_projectiveLinePosRay_or_negRay (ρ : projectiveLineFan.Ray) :
    ρ = projectiveLinePosRay ∨ ρ = projectiveLineNegRay := by
  rcases (mem_projectiveLineFan_cones ρ.toCone.val).1 ρ.toCone.property with hbot | hpos | hneg
  · exact (Fan.Ray.toCone_ne_bot projectiveLineFan ρ hbot).elim
  · exact Or.inl (Subtype.ext (Subtype.ext hpos))
  · exact Or.inr (Subtype.ext (Subtype.ext hneg))

/-- The primitive generator of `projectiveLinePosRay` is `1 : Fin 1 → ℤ`. -/
@[simp]
theorem rayGenerator_projectiveLinePosRay :
    projectiveLineFan.rayGenerator projectiveLinePosRay = 1 := by
  rw [Fan.rayGenerator_def]; symm
  apply (isPrimitiveGenerator_iff.2 ⟨?_, ?_⟩).eq_primitiveGenerator
  · change ((Int.castAddHom ℝ).compLeft (Fin 1)) (1 : Fin 1 → ℤ) ∈
      (projectiveLinePosRay.toToricRay projectiveLineFan projectiveLinePosRay.toCone le_rfl
        ).toPointedCone
    rw [Fan.Ray.toPointedCone_toToricRay]
    change ((Int.castAddHom ℝ).compLeft (Fin 1)) (1 : Fin 1 → ℤ) ∈ affineRayCone
    rw [intCast_finOne_one, mem_affineRayCone_iff]; norm_num
  · simpa only [basisFun_finOne_eq_one] using (Pi.basisFun ℤ (Fin 1)).isPrimitive 0

/-- The primitive generator of `projectiveLineNegRay` is `-1 : Fin 1 → ℤ`. -/
@[simp]
theorem rayGenerator_projectiveLineNegRay :
    projectiveLineFan.rayGenerator projectiveLineNegRay = -1 := by
  rw [Fan.rayGenerator_def]; symm
  apply (isPrimitiveGenerator_iff.2 ⟨?_, ?_⟩).eq_primitiveGenerator
  · change ((Int.castAddHom ℝ).compLeft (Fin 1)) (-(1 : Fin 1 → ℤ)) ∈
      (projectiveLineNegRay.toToricRay projectiveLineFan projectiveLineNegRay.toCone le_rfl
        ).toPointedCone
    rw [Fan.Ray.toPointedCone_toToricRay]
    change ((Int.castAddHom ℝ).compLeft (Fin 1)) (-(1 : Fin 1 → ℤ)) ∈ negativeRayCone
    rw [map_neg, intCast_finOne_one, mem_negativeRayCone_iff]; norm_num
  · simpa only [basisFun_finOne_eq_one] using ((Pi.basisFun ℤ (Fin 1)).isPrimitive 0).neg

/-- Total degree homomorphism `D ↦ D(ρ_+) + D(ρ_-)` on invariant Weil divisors of `ℙ¹`. -/
noncomputable def projectiveLineDegreeHom : (projectiveLineFan.Ray →₀ ℤ) →+ ℤ where
  toFun D := D projectiveLinePosRay + D projectiveLineNegRay
  map_zero' := by simp
  map_add' _ _ := by simp; ring

/-- Evaluation of `projectiveLineDegreeHom` on an invariant Weil divisor of `ℙ¹`. -/
@[simp, grind =]
theorem projectiveLineDegreeHom_apply (D : projectiveLineFan.Ray →₀ ℤ) :
    projectiveLineDegreeHom D = D projectiveLinePosRay + D projectiveLineNegRay := (rfl)

/-- Every principal character divisor on `ℙ¹` has total degree zero. -/
theorem projectiveLineDegreeHom_principalDivisorHom (m : (Fin 1 → ℤ) →+ ℤ) :
    projectiveLineDegreeHom (projectiveLineFan.principalDivisorHom m) = 0 := by simp

/-- Isomorphism `Cl(ℙ¹) ≃+ ℤ` induced by the total degree map `D ↦ D(ρ_+) + D(ρ_-)`. -/
noncomputable def projectiveLineToricClassGroupEquivInt :
    projectiveLineFan.ToricClassGroup ≃+ ℤ :=
  AddEquiv.ofBijective
    (projectiveLineFan.liftToricClassGroup projectiveLineDegreeHom
      projectiveLineDegreeHom_principalDivisorHom)
    ⟨by
      rw [injective_iff_map_eq_zero]; intro c hc
      obtain ⟨D, rfl⟩ := projectiveLineFan.toToricClassGroup_surjective c
      rw [Fan.liftToricClassGroup_toToricClassGroup, projectiveLineDegreeHom_apply] at hc
      rw [Fan.toToricClassGroup_eq_zero_iff]
      let m : (Fin 1 → ℤ) →+ ℤ :=
        D projectiveLinePosRay • ((Pi.basisFun ℤ (Fin 1)).coord 0).toAddMonoidHom
      refine ⟨m, ?_⟩
      ext ρ; rcases eq_projectiveLinePosRay_or_negRay ρ with rfl | rfl
      · rw [Fan.principalDivisorHom_apply, rayGenerator_projectiveLinePosRay]
        simp [m, Module.Basis.coord_apply]
      · rw [Fan.principalDivisorHom_apply, rayGenerator_projectiveLineNegRay, map_neg]
        have h1 : m 1 = D projectiveLinePosRay := by simp [m, Module.Basis.coord_apply]
        rw [h1]; omega,
    fun k ↦ ⟨projectiveLineFan.toToricClassGroup
      (k • projectiveLineFan.primeDivisor projectiveLinePosRay), by
      simp [projectiveLineFan.primeDivisor_apply_of_ne projectiveLinePosRay_ne_negRay.symm]⟩⟩

/-- Evaluation of `projectiveLineToricClassGroupEquivInt` on a divisor class. -/
@[simp, grind =]
theorem projectiveLineToricClassGroupEquivInt_toToricClassGroup
    (D : projectiveLineFan.Ray →₀ ℤ) :
    projectiveLineToricClassGroupEquivInt (projectiveLineFan.toToricClassGroup D) =
      D projectiveLinePosRay + D projectiveLineNegRay := (rfl)

/-- The toric divisor class group of `ℙ¹` is nontrivial (`Cl(ℙ¹) ≃+ ℤ`). -/
theorem nontrivial_projectiveLineToricClassGroup :
    Nontrivial projectiveLineFan.ToricClassGroup :=
  projectiveLineToricClassGroupEquivInt.symm.injective.nontrivial

/-- Positive effectiveness witness on `ℙ¹`: the prime ray divisor `D_{ρ_+}` is effective. -/
theorem isEffectiveDivisor_primeDivisor_projectiveLinePosRay :
    Fan.IsEffectiveDivisor (projectiveLineFan.primeDivisor projectiveLinePosRay) :=
  projectiveLineFan.isEffectiveDivisor_primeDivisor projectiveLinePosRay

/-- Negative effectiveness witness on `ℙ¹`: the negated prime ray divisor `-D_{ρ_+}` is not
effective. -/
theorem not_isEffectiveDivisor_neg_primeDivisor :
    ¬ Fan.IsEffectiveDivisor (-projectiveLineFan.primeDivisor projectiveLinePosRay) := by
  rw [Fan.isEffectiveDivisor_iff]
  intro h
  have hpos := h projectiveLinePosRay
  simp at hpos

end ProjectiveLineClassGroup

section SingularConeClassGroup

/-- A single-ray fan in `ℝ²` whose ray generators do not span `ℝ²`, witnessing non-injectivity of
`principalDivisorHom`. -/
theorem exists_fan_not_hasSpanningRays :
    ∃ Φ : Fan ((Int.castAddHom ℝ).compLeft (Fin 2)), Nonempty Φ.Ray ∧ ¬ Φ.HasSpanningRays ∧
      ¬ Function.Injective Φ.principalDivisorHom := by
  let i₂ := (Int.castAddHom ℝ).compLeft (Fin 2)
  let v₀ : Fin 2 → ℤ := fun j ↦ if j = 0 then 1 else 0
  let C₀ : PointedCone ℝ (Fin 2 → ℝ) := PointedCone.hull ℝ {i₂ v₀}
  let Φ : Fan i₂ := Fan.ofCone (isIntegralLattice_intCast 2) (isToricCone_hull_singleton i₂ v₀)
  have hv0 : i₂ v₀ ≠ 0 := fun h ↦ by simpa [i₂, v₀] using congrFun h 0
  have hmemC₀ : C₀ ∈ Φ.cones :=
    (Fan.mem_ofCone_cones (isIntegralLattice_intCast 2) (isToricCone_hull_singleton i₂ v₀)).2
      (PointedCone.IsFaceOf.refl C₀)
  let σ₀ : Φ.cones := ⟨C₀, hmemC₀⟩
  let ρ₀ : Φ.Ray := Fan.Ray.ofToricRay Φ σ₀ (ToricRay.hullSingleton hv0)
  have hnot_span : ¬ Φ.HasSpanningRays := by
    rw [Fan.hasSpanningRays_iff_span_support_eq_top, Fan.support_ofCone]
    intro htop
    let p₁ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 1
    have hker : Submodule.span ℝ (C₀ : Set (Fin 2 → ℝ)) ≤ LinearMap.ker p₁ :=
      Submodule.span_le.2 fun x hx ↦
        Submodule.span_le.2 (by rintro _ rfl; simp [p₁, i₂, v₀]) (PointedCone.hull_le_span ℝ _ hx)
    rw [htop] at hker
    have h1 : p₁ (fun j ↦ if j = 0 then 0 else 1) = 0 := hker Submodule.mem_top
    simp [p₁] at h1
  exact ⟨Φ, ⟨ρ₀⟩, hnot_span, (Φ.principalDivisorHom_injective_iff).not.2 hnot_span⟩

/-- The two primitive ray generator vectors `(2, -1)` and `(0, 1)` of `divisorSingularCone`. -/
def divisorSingularVec : Fin 2 → (Fin 2 → ℤ)
  | 0 => fun j ↦ if j = 0 then 2 else -1
  | 1 => fun j ↦ if j = 0 then 0 else 1

/-- Coordinates of the first ray generator `divisorSingularVec 0 = (2, -1)`. -/
@[simp, grind =]
theorem divisorSingularVec_zero (j : Fin 2) :
    divisorSingularVec 0 j = if j = 0 then 2 else -1 := (rfl)

/-- Coordinates of the second ray generator `divisorSingularVec 1 = (0, 1)`. -/
@[simp, grind =]
theorem divisorSingularVec_one (j : Fin 2) :
    divisorSingularVec 1 j = if j = 0 then 0 else 1 := (rfl)

private lemma linearIndependent_divisorSingularVec :
    LinearIndependent ℝ (((Int.castAddHom ℝ).compLeft (Fin 2)) ∘ divisorSingularVec) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have h0 : (∑ j : Fin 2, c j • (((Int.castAddHom ℝ).compLeft (Fin 2)) ∘ divisorSingularVec) j) 0
      = 0 := by rw [hc]; rfl
  have h1 : (∑ j : Fin 2, c j • (((Int.castAddHom ℝ).compLeft (Fin 2)) ∘ divisorSingularVec) j) 1
      = 0 := by rw [hc]; rfl
  simp only [Fin.sum_univ_two, Function.comp_apply, divisorSingularVec, Fin.isValue, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul] at h0 h1
  have hc0 : c 0 = 0 := by norm_num at h0; linarith
  have hc1 : c 1 = 0 := by norm_num [hc0] at h1; linarith
  intro j; fin_cases j <;> assumption

/-- The singular two-dimensional simplicial cone `σ₂ = cone{(2, -1), (0, 1)}` in `ℝ²`. -/
noncomputable def divisorSingularCone : PointedCone ℝ (Fin 2 → ℝ) :=
  PointedCone.hull ℝ (Set.range (((Int.castAddHom ℝ).compLeft (Fin 2)) ∘ divisorSingularVec))

/-- Definitional unfolding of `divisorSingularCone`. -/
theorem divisorSingularCone_def :
    divisorSingularCone =
      PointedCone.hull ℝ (Set.range ((Int.castAddHom ℝ).compLeft (Fin 2) ∘ divisorSingularVec)) :=
  (rfl)

/-- `divisorSingularCone` is a toric cone for the standard rank-two integer lattice. -/
theorem isToricCone_divisorSingularCone :
    IsToricCone ((Int.castAddHom ℝ).compLeft (Fin 2)) divisorSingularCone := by
  rw [divisorSingularCone_def]
  refine ⟨isLatticeRational_iff.2 ⟨{divisorSingularVec 0, divisorSingularVec 1}, ?_⟩,
    PointedCone.salient_hull_range linearIndependent_divisorSingularVec⟩
  congr 1; ext x; simp [Fin.exists_fin_two, eq_comm]

/-- `divisorSingularCone` is a simplicial cone. -/
theorem isSimplicial_divisorSingularCone : divisorSingularCone.IsSimplicial :=
  ⟨Set.range (((Int.castAddHom ℝ).compLeft (Fin 2)) ∘ divisorSingularVec), Set.finite_range _,
    (linearIndepOn_id_range_iff linearIndependent_divisorSingularVec.injective).2
      linearIndependent_divisorSingularVec, divisorSingularCone_def.symm⟩

/-- The fan of faces of the singular cone `σ₂ = cone{(2, -1), (0, 1)}`. -/
noncomputable abbrev divisorSingularFan : Fan ((Int.castAddHom ℝ).compLeft (Fin 2)) :=
  Fan.ofCone (isIntegralLattice_intCast 2) isToricCone_divisorSingularCone

/-- Maximal cone `σ₂` inside `divisorSingularFan.cones`. -/
noncomputable abbrev divisorSingularTopCone : divisorSingularFan.cones :=
  ⟨divisorSingularCone,
    (Fan.mem_ofCone_cones (isIntegralLattice_intCast 2) isToricCone_divisorSingularCone).2
      (PointedCone.IsFaceOf.refl divisorSingularCone)⟩

private noncomputable def divisorSingularToricRayEquiv :
    ToricRay divisorSingularTopCone.val ≃ Fin 2 :=
  toricRayEquivOfLinearIndependent (((Int.castAddHom ℝ).compLeft (Fin 2)) ∘ divisorSingularVec)
    linearIndependent_divisorSingularVec divisorSingularCone_def

/-- The first ray `ℝ≥0 (2, -1)` of `divisorSingularFan`. -/
noncomputable def divisorSingularFstRay : divisorSingularFan.Ray :=
  Fan.Ray.ofToricRay divisorSingularFan divisorSingularTopCone
    (divisorSingularToricRayEquiv.symm 0)

/-- The second ray `ℝ≥0 (0, 1)` of `divisorSingularFan`. -/
noncomputable def divisorSingularSndRay : divisorSingularFan.Ray :=
  Fan.Ray.ofToricRay divisorSingularFan divisorSingularTopCone
    (divisorSingularToricRayEquiv.symm 1)

/-- The first ray of `divisorSingularFan` is contained in `divisorSingularTopCone`. -/
theorem divisorSingularFstRay_le_topCone :
    divisorSingularFstRay.toCone ≤ divisorSingularTopCone :=
  Fan.Ray.toCone_ofToricRay_le divisorSingularFan divisorSingularTopCone
    (divisorSingularToricRayEquiv.symm 0)

/-- The second ray of `divisorSingularFan` is contained in `divisorSingularTopCone`. -/
theorem divisorSingularSndRay_le_topCone :
    divisorSingularSndRay.toCone ≤ divisorSingularTopCone :=
  Fan.Ray.toCone_ofToricRay_le divisorSingularFan divisorSingularTopCone
    (divisorSingularToricRayEquiv.symm 1)

/-- The two rays of `divisorSingularFan` are distinct. -/
theorem divisorSingularFstRay_ne_sndRay : divisorSingularFstRay ≠ divisorSingularSndRay := by
  intro h
  have hc : (divisorSingularToricRayEquiv.symm 0).toPointedCone =
      (divisorSingularToricRayEquiv.symm 1).toPointedCone := by
    have hcone := congrArg (fun ρ : divisorSingularFan.Ray ↦ ρ.toCone.val) h
    simpa only [divisorSingularFstRay, divisorSingularSndRay, Fan.Ray.toCone_ofToricRay] using hcone
  exact Fin.zero_ne_one
    (divisorSingularToricRayEquiv.symm.injective (ToricRay.toPointedCone_injective hc))

/-- Every ray of `divisorSingularFan` equals `divisorSingularFstRay` or `divisorSingularSndRay`. -/
theorem eq_divisorSingularFstRay_or_sndRay (ρ : divisorSingularFan.Ray) :
    ρ = divisorSingularFstRay ∨ ρ = divisorSingularSndRay := by
  have hle : ρ.toCone ≤ divisorSingularTopCone :=
    ((Fan.mem_ofCone_cones _ _).1 ρ.toCone.property).le
  let r := ρ.toToricRay divisorSingularFan divisorSingularTopCone hle
  have hρ : ρ = Fan.Ray.ofToricRay divisorSingularFan divisorSingularTopCone r := by
    have h1 := congrArg Subtype.val
      ((divisorSingularFan.rayEquiv divisorSingularTopCone).symm_apply_apply ⟨ρ, hle⟩)
    rw [Fan.rayEquiv_apply, Fan.rayEquiv_symm_apply] at h1; exact h1.symm
  rcases Fin.exists_fin_two.1 ⟨divisorSingularToricRayEquiv r, rfl⟩ with hr | hr
  · exact Or.inl (hρ.trans (congrArg _ (divisorSingularToricRayEquiv.injective (by simp [hr]))))
  · exact Or.inr (hρ.trans (congrArg _ (divisorSingularToricRayEquiv.injective (by simp [hr]))))

/-- The primitive generator of `divisorSingularFstRay` is `divisorSingularVec 0`. -/
@[simp]
theorem rayGenerator_divisorSingularFstRay :
    divisorSingularFan.rayGenerator divisorSingularFstRay = divisorSingularVec 0 := by
  rw [divisorSingularFstRay, Fan.rayGenerator_ofToricRay]
  symm; apply (isPrimitiveGenerator_iff.2 ⟨?_, ?_⟩).eq_primitiveGenerator
  · exact (apply_mem_iff_toricRayEquivOfLinearIndependent
      (((Int.castAddHom ℝ).compLeft (Fin 2)) ∘ divisorSingularVec)
      linearIndependent_divisorSingularVec divisorSingularCone_def
      (divisorSingularToricRayEquiv.symm 0) 0).2
      (divisorSingularToricRayEquiv.apply_symm_apply 0).symm
  · refine isPrimitive_def.2 ⟨LinearMap.proj (R := ℤ) (φ := fun _ : Fin 2 ↦ ℤ) 0 +
      LinearMap.proj (R := ℤ) (φ := fun _ : Fin 2 ↦ ℤ) 1, ?_⟩
    simp [divisorSingularVec]

/-- The primitive generator of `divisorSingularSndRay` is `divisorSingularVec 1`. -/
@[simp]
theorem rayGenerator_divisorSingularSndRay :
    divisorSingularFan.rayGenerator divisorSingularSndRay = divisorSingularVec 1 := by
  rw [divisorSingularSndRay, Fan.rayGenerator_ofToricRay]
  symm; apply (isPrimitiveGenerator_iff.2 ⟨?_, ?_⟩).eq_primitiveGenerator
  · exact (apply_mem_iff_toricRayEquivOfLinearIndependent
      (((Int.castAddHom ℝ).compLeft (Fin 2)) ∘ divisorSingularVec)
      linearIndependent_divisorSingularVec divisorSingularCone_def
      (divisorSingularToricRayEquiv.symm 1) 1).2
      (divisorSingularToricRayEquiv.apply_symm_apply 1).symm
  · refine isPrimitive_def.2 ⟨LinearMap.proj (R := ℤ) (φ := fun _ : Fin 2 ↦ ℤ) 1, ?_⟩
    simp [divisorSingularVec]

/-- The prime ray divisor `D_{v₁}` along `ℝ≥0 (2, -1)` on `divisorSingularFan`. -/
noncomputable def divisorSingularPrimeDivisor : divisorSingularFan.Ray →₀ ℤ :=
  divisorSingularFan.primeDivisor divisorSingularFstRay

/-- Definitional unfolding of `divisorSingularPrimeDivisor`. -/
theorem divisorSingularPrimeDivisor_def :
    divisorSingularPrimeDivisor = divisorSingularFan.primeDivisor divisorSingularFstRay := (rfl)

/-- Parity homomorphism `D ↦ (D(ρ₁) + D(ρ₂) : ZMod 2)` identifying `Cl(Φ_{σ₂}) ≃+ ZMod 2`. -/
noncomputable def divisorSingularClassGroupEquivZMod2 :
    divisorSingularFan.ToricClassGroup ≃+ ZMod 2 :=
  let parityHom : (divisorSingularFan.Ray →₀ ℤ) →+ ZMod 2 :=
    { toFun := fun D ↦ ((D divisorSingularFstRay + D divisorSingularSndRay : ℤ) : ZMod 2)
      map_zero' := by simp
      map_add' := fun D₁ D₂ ↦ by simp only [FunLike.coe_add, Pi.add_apply]; push_cast; ring }
  have hprin : ∀ m : (Fin 2 → ℤ) →+ ℤ,
      parityHom (divisorSingularFan.principalDivisorHom m) = 0 := fun m ↦ by
    let e₀ : Fin 2 → ℤ := fun j ↦ if j = 0 then 1 else 0
    have hsum : divisorSingularVec 0 + divisorSingularVec 1 = 2 • e₀ := by
      ext j; fin_cases j <;> decide
    change ((m (divisorSingularFan.rayGenerator divisorSingularFstRay) +
        m (divisorSingularFan.rayGenerator divisorSingularSndRay) : ℤ) : ZMod 2) = 0
    rw [rayGenerator_divisorSingularFstRay, rayGenerator_divisorSingularSndRay, ← map_add, hsum,
      map_nsmul, nsmul_eq_mul, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2)]
    exact dvd_mul_right 2 _
  AddEquiv.ofBijective (divisorSingularFan.liftToricClassGroup parityHom hprin)
    ⟨by
      rw [injective_iff_map_eq_zero]; intro c hc
      obtain ⟨D, rfl⟩ := divisorSingularFan.toToricClassGroup_surjective c
      rw [Fan.liftToricClassGroup_toToricClassGroup] at hc
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 hc
      rw [Fan.toToricClassGroup_eq_zero_iff]
      let mLin : (Fin 2 → ℤ) →ₗ[ℤ] ℤ :=
        k • LinearMap.proj (R := ℤ) (0 : Fin 2) +
          D divisorSingularSndRay • LinearMap.proj (R := ℤ) (1 : Fin 2)
      refine ⟨mLin.toAddMonoidHom, ?_⟩
      ext ρ; rcases eq_divisorSingularFstRay_or_sndRay ρ with rfl | rfl
      · rw [Fan.principalDivisorHom_apply, rayGenerator_divisorSingularFstRay]
        have hm1 : mLin (divisorSingularVec 0) = k * 2 + D divisorSingularSndRay * (-1) := by
          simp [mLin, divisorSingularVec]
        change mLin (divisorSingularVec 0) = D divisorSingularFstRay; omega
      · rw [Fan.principalDivisorHom_apply, rayGenerator_divisorSingularSndRay]
        simp [mLin, divisorSingularVec],
    fun z ↦ ⟨divisorSingularFan.toToricClassGroup (z.val • divisorSingularPrimeDivisor), by
      rw [Fan.liftToricClassGroup_toToricClassGroup]
      change (((z.val • divisorSingularPrimeDivisor) divisorSingularFstRay +
          (z.val • divisorSingularPrimeDivisor) divisorSingularSndRay : ℤ) : ZMod 2) = z
      simp [divisorSingularPrimeDivisor,
        divisorSingularFan.primeDivisor_apply_of_ne divisorSingularFstRay_ne_sndRay.symm]⟩⟩

/-- The toric divisor class group of `σ₂` is nontrivial (`Cl(Φ_{σ₂}) ≃+ ZMod 2`). -/
theorem nontrivial_divisorSingularToricClassGroup :
    Nontrivial divisorSingularFan.ToricClassGroup :=
  divisorSingularClassGroupEquivZMod2.symm.injective.nontrivial

/-- `divisorSingularFan` has spanning rays over `ℝ`, yet its ray sublattice is proper in `ℤ²` and
`Cl(Φ_{σ₂}) ≃+ ZMod 2` has nontrivial `2`-torsion. -/
theorem divisorSingularFan_hasSpanningRays_and_raySublattice_ne_top :
    divisorSingularFan.HasSpanningRays ∧ divisorSingularFan.raySublattice ≠ ⊤ ∧
      ¬ HasUniqueDiv divisorSingularFan.ToricClassGroup := by
  have hspan : divisorSingularFan.HasSpanningRays := by
    apply Fan.hasSpanningRays_of_exists_span_cone_eq_top divisorSingularTopCone.property
    rw [eq_top_iff]; intro v _
    let i₂ := (Int.castAddHom ℝ).compLeft (Fin 2)
    have hv : v = (v 0 / 2) • i₂ (divisorSingularVec 0) +
        (v 1 + v 0 / 2) • i₂ (divisorSingularVec 1) := by
      ext j; fin_cases j <;> simp [i₂, divisorSingularVec]
    have hmem0 : i₂ (divisorSingularVec 0) ∈ divisorSingularCone := by
      rw [divisorSingularCone_def]; exact PointedCone.subset_hull ⟨0, rfl⟩
    have hmem1 : i₂ (divisorSingularVec 1) ∈ divisorSingularCone := by
      rw [divisorSingularCone_def]; exact PointedCone.subset_hull ⟨1, rfl⟩
    rw [hv]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span hmem0))
      (Submodule.smul_mem _ _ (Submodule.subset_span hmem1))
  have hnot_tf : ¬ HasUniqueDiv divisorSingularFan.ToricClassGroup := fun htf ↦ by
    have _ : Module.IsTorsionFree ℤ divisorSingularFan.ToricClassGroup :=
      (Module.isTorsionFree_int_iff_hasUniqueDiv).2 htf
    let x := divisorSingularClassGroupEquivZMod2.symm 1
    have hx2 : (2 : ℤ) • x = 0 := divisorSingularClassGroupEquivZMod2.injective (by
      rw [map_zsmul, map_zero, divisorSingularClassGroupEquivZMod2.apply_symm_apply, zsmul_eq_mul]
      decide)
    have hx0 : x = 0 := (smul_eq_zero_iff_right (by omega : (2 : ℤ) ≠ 0)).1 hx2
    have h10 : (1 : ZMod 2) = 0 := by
      simpa [x] using congrArg divisorSingularClassGroupEquivZMod2 hx0
    exact one_ne_zero h10
  exact ⟨hspan, fun htop ↦ hnot_tf (Fan.hasUniqueDiv_toricClassGroup_of_raySublattice_eq_top htop),
    hnot_tf⟩

end SingularConeClassGroup

end TauCeti.Toric
