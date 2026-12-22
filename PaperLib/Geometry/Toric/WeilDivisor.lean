module

public import TauCeti.Geometry.Toric.Algebraic.Examples.AffineRay
public import TauCeti.Geometry.Toric.Algebraic.Fan.Ray

import PaperLib.Geometry.Toric.SimplicialCone

/-!
# Torus-Invariant Weil and Cartier Divisors, Class Group, and Picard Group

For a finite fan `Φ` in an integral lattice `i : N →+ V` (`TauCeti.Toric.Fan i`), the rays
`ρ : Φ.Ray` index torus-invariant prime Weil divisors, characters `m : N →+ ℤ` give principal
divisors via primitive ray generators, and local principalizability on each cone `σ ∈ Φ.cones`
defines torus-invariant Cartier divisors:

- **Global ray primitive generators**: `TauCeti.Toric.Fan.rayGenerator`, compatible with
  `TauCeti.Toric.primitiveGenerator` (`primitiveGenerator_toToricRay`,
  `primitiveGenerator_rayEquiv`) and generating every cone `σ : Φ.cones`
  (`hull_rayGenerator_eq_cone`).
- **Weil divisors, principal divisors, and class group**: `TauCeti.Toric.Fan.ToricWeilDivisor`,
  `TauCeti.Toric.Fan.primeWeilDivisor` (`eq_sum_primeWeilDivisor`), effectivity
  `TauCeti.Toric.Fan.IsEffectiveWeilDivisor` (`effectiveWeilSubmonoid`),
  `TauCeti.Toric.Fan.characterDivisorHom`, and `TauCeti.Toric.Fan.WeilClassGroup` (`mkClassGroup`).
- **Exact sequence and injectivity**: `exact_characterDivisorHom_mkClassGroup`,
  `span_range_rayGenerator_eq_span_support`, and `characterDivisorHom_injective_tfae`.
- **Cartier divisors and Picard group**: `TauCeti.Toric.Fan.IsCartierDivisor` (`cartierSubgroup`),
  `TauCeti.Toric.Fan.principalCartierHom`,
  `TauCeti.Toric.Fan.CartierPicardGroup` (`mkPicardGroup`),
  and `TauCeti.Toric.Fan.picardToClassHom` (`picardToClassHom_injective`).

## Main declarations

- `TauCeti.Toric.Fan.rayGenerator`, `TauCeti.Toric.Fan.rayGenerator_injective`,
  `TauCeti.Toric.Fan.primitiveGenerator_toToricRay`, `TauCeti.Toric.Fan.hull_rayGenerator_eq_cone`.
- `TauCeti.Toric.Fan.ToricWeilDivisor`, `TauCeti.Toric.Fan.primeWeilDivisor`,
  `TauCeti.Toric.Fan.eq_sum_primeWeilDivisor`, `TauCeti.Toric.Fan.IsEffectiveWeilDivisor`,
  `TauCeti.Toric.Fan.effectiveWeilSubmonoid`, `TauCeti.Toric.Fan.characterDivisorHom`,
  `TauCeti.Toric.Fan.WeilClassGroup`, `TauCeti.Toric.Fan.mkClassGroup`.
- `TauCeti.Toric.Fan.exact_characterDivisorHom_mkClassGroup`,
  `TauCeti.Toric.Fan.span_range_rayGenerator_eq_span_support`,
  `TauCeti.Toric.Fan.characterDivisorHom_injective_tfae`.
- `TauCeti.Toric.Fan.IsCartierDivisor`, `TauCeti.Toric.Fan.cartierSubgroup`,
  `TauCeti.Toric.Fan.principalCartierHom`, `TauCeti.Toric.Fan.CartierPicardGroup`,
  `TauCeti.Toric.Fan.mkPicardGroup`, `TauCeti.Toric.Fan.picardToClassHom`,
  `TauCeti.Toric.Fan.picardToClassHom_injective`.
-/

public section

namespace TauCeti.Toric.Fan

section Divisors

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-! ### 1. Global primitive ray generators of a fan -/

/-- The canonical primitive lattice generator `u_ρ ∈ N` of a ray `ρ` of a finite fan `Φ`. -/
noncomputable def rayGenerator (Φ : Fan i) (ρ : Φ.Ray) : N :=
  primitiveGenerator Φ.lattice (Φ.isToricCone ρ.toCone.property) (ρ.toToricRay Φ ρ.toCone le_rfl)

/-- Unfolding identity for `Φ.rayGenerator ρ` as the primitive generator of `ρ` in itself. -/
theorem rayGenerator_def (Φ : Fan i) (ρ : Φ.Ray) :
    Φ.rayGenerator ρ =
      primitiveGenerator Φ.lattice (Φ.isToricCone ρ.toCone.property)
          (ρ.toToricRay Φ ρ.toCone le_rfl) :=
  (rfl)

/-- The lattice image `i (Φ.rayGenerator ρ)` belongs to the ray cone `ρ.toCone`. -/
@[simp, grind ←]
theorem rayGenerator_mem (Φ : Fan i) (ρ : Φ.Ray) :
    i (Φ.rayGenerator ρ) ∈ ρ.toCone.val := by
  have h : i (Φ.rayGenerator ρ) ∈ (ρ.toToricRay Φ ρ.toCone le_rfl).toPointedCone :=
    primitiveGenerator_mem Φ.lattice (Φ.isToricCone ρ.toCone.property)
        (ρ.toToricRay Φ ρ.toCone le_rfl)
  rwa [Ray.toPointedCone_toToricRay] at h

/-- Every fan ray generator is primitive in the ambient lattice. -/
theorem isPrimitive_rayGenerator (Φ : Fan i) (ρ : Φ.Ray) :
    IsPrimitive (Φ.rayGenerator ρ) :=
  primitiveGenerator_isPrimitive Φ.lattice (Φ.isToricCone ρ.toCone.property)
    (ρ.toToricRay Φ ρ.toCone le_rfl)

/-- The primitive lattice generator `Φ.rayGenerator ρ` of any fan ray is nonzero. -/
@[simp]
theorem rayGenerator_ne_zero (Φ : Fan i) (ρ : Φ.Ray) :
    Φ.rayGenerator ρ ≠ 0 :=
  primitiveGenerator_ne_zero Φ.lattice (Φ.isToricCone ρ.toCone.property)
    (ρ.toToricRay Φ ρ.toCone le_rfl)

/-- The ambient real image `i (Φ.rayGenerator ρ)` of any fan ray generator is nonzero. -/
@[simp]
theorem map_rayGenerator_ne_zero (Φ : Fan i) (ρ : Φ.Ray) :
    i (Φ.rayGenerator ρ) ≠ 0 :=
  fun h ↦ Φ.rayGenerator_ne_zero ρ (Φ.lattice.injective (by simpa using h))

/-- Every ray of a fan is the pointed cone hull over `ℝ` of the image of its primitive generator. -/
theorem toCone_eq_hull_rayGenerator (Φ : Fan i) (ρ : Φ.Ray) :
    ρ.toCone.val = PointedCone.hull ℝ {i (Φ.rayGenerator ρ)} := by
  have hsal : ((ρ.toToricRay Φ ρ.toCone le_rfl).toPointedCone : ConvexCone ℝ V).Salient := by
    rw [Ray.toPointedCone_toToricRay]; exact (Φ.isToricCone ρ.toCone.property).salient
  have hmem := primitiveGenerator_mem Φ.lattice (Φ.isToricCone ρ.toCone.property)
    (ρ.toToricRay Φ ρ.toCone le_rfl)
  have heq := (ρ.toToricRay Φ ρ.toCone le_rfl).eq_hull_singleton hsal hmem
    (Φ.map_rayGenerator_ne_zero ρ)
  rwa [Ray.toPointedCone_toToricRay] at heq

/-- Distinct rays of a fan have distinct primitive lattice generators. -/
theorem rayGenerator_injective (Φ : Fan i) : Function.Injective Φ.rayGenerator := fun ρ ν h ↦
  Subtype.ext <| Subtype.ext <| by
    rw [Φ.toCone_eq_hull_rayGenerator ρ, Φ.toCone_eq_hull_rayGenerator ν, h]

/-- Viewing a fan ray `ρ ≤ σ` as a ray of `σ` preserves its canonical primitive generator. -/
@[simp]
theorem primitiveGenerator_toToricRay (Φ : Fan i) (σ : Φ.cones) (ρ : Φ.Ray) (h : ρ.toCone ≤ σ) :
    primitiveGenerator Φ.lattice (Φ.isToricCone σ.property) (ρ.toToricRay Φ σ h) =
        Φ.rayGenerator ρ := by
  have heq : ρ.toToricRay Φ σ h = ToricRay.faceEmbedding
      (Φ.isFaceOf_of_le σ.property ρ.toCone.property h) (ρ.toToricRay Φ ρ.toCone le_rfl) :=
    ToricRay.toPointedCone_injective
      (by simp only [Ray.toPointedCone_toToricRay, ToricRay.toPointedCone_faceEmbedding])
  rw [heq, primitiveGenerator_faceEmbedding, rayGenerator_def]

/-- Compatibility of `primitiveGenerator` with `Fan.rayEquiv`. -/
theorem primitiveGenerator_rayEquiv (Φ : Fan i) (σ : Φ.cones) (ρ : {ρ : Φ.Ray // ρ.toCone ≤ σ}) :
    primitiveGenerator Φ.lattice (Φ.isToricCone σ.property) (Φ.rayEquiv σ ρ) =
        Φ.rayGenerator ρ.val := by
  rw [rayEquiv_apply, Φ.primitiveGenerator_toToricRay σ ρ.val ρ.property]

/-- Every cone `σ` of a fan `Φ` is the pointed cone hull of `{i (Φ.rayGenerator ρ) | ρ ≤ σ}`. -/
theorem hull_rayGenerator_eq_cone (Φ : Fan i) (σ : Φ.cones) :
    PointedCone.hull ℝ ((i ∘ Φ.rayGenerator) '' {ρ : Φ.Ray | ρ.toCone ≤ σ}) = σ.val := by
  conv_rhs => rw [← (Φ.isToricCone σ.property).hull_primitiveGenerator Φ.lattice]
  congr 1; ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply, Set.mem_range]
  refine ⟨fun ⟨ρ, hρ, hx⟩ ↦ ⟨Φ.rayGenerator ρ,
    ⟨ρ.toToricRay Φ σ hρ, Φ.primitiveGenerator_toToricRay σ ρ hρ⟩, hx⟩, ?_⟩
  rintro ⟨_, ⟨ν, rfl⟩, rfl⟩
  let ρ := (Φ.rayEquiv σ).symm ν
  exact ⟨ρ.val, ρ.property, by rw [← Φ.primitiveGenerator_rayEquiv σ ρ, Equiv.apply_symm_apply]⟩

/-! ### 2. Torus-invariant Weil divisors, principal divisors, and class group -/

/-- The group `Div_T(Φ) = ℤ^{Φ(1)}` of torus-invariant Weil divisors on a finite fan `Φ`. -/
abbrev ToricWeilDivisor (Φ : Fan i) : Type _ := Φ.Ray → ℤ

/-- The standard prime torus-invariant Weil divisor `D_ρ` at `ρ : Φ.Ray`. -/
noncomputable def primeWeilDivisor (Φ : Fan i) (ρ : Φ.Ray) : Φ.ToricWeilDivisor := by
  classical exact Pi.single ρ 1

/-- Evaluation formula identifying `Φ.primeWeilDivisor ρ` with `Pi.single ρ 1`. -/
theorem primeWeilDivisor_def (Φ : Fan i) [DecidableEq Φ.Ray] (ρ : Φ.Ray) :
    Φ.primeWeilDivisor ρ = Pi.single ρ 1 := by
  dsimp only [primeWeilDivisor]
  congr!

/-- The prime Weil divisor `Φ.primeWeilDivisor ρ` has coefficient `1` at `ρ`. -/
@[simp, grind =]
theorem primeWeilDivisor_self (Φ : Fan i) (ρ : Φ.Ray) :
    Φ.primeWeilDivisor ρ ρ = 1 := by
  classical rw [Φ.primeWeilDivisor_def, Pi.single_eq_same]

/-- At any ray `ν ≠ ρ`, the prime Weil divisor `Φ.primeWeilDivisor ρ` has coefficient `0`. -/
theorem primeWeilDivisor_of_ne (Φ : Fan i) {ρ ν : Φ.Ray} (h : ν ≠ ρ) :
    Φ.primeWeilDivisor ρ ν = 0 := by
  classical rw [Φ.primeWeilDivisor_def, Pi.single_eq_of_ne h]

/-- Basis expansion `D = ∑ ρ, D ρ • Φ.primeWeilDivisor ρ` of a torus-invariant Weil divisor. -/
theorem eq_sum_primeWeilDivisor (Φ : Fan i) (D : Φ.ToricWeilDivisor) :
    let _ := Fintype.ofFinite Φ.Ray
    D = ∑ ρ : Φ.Ray, D ρ • Φ.primeWeilDivisor ρ := by
  let _ := Fintype.ofFinite Φ.Ray
  ext ν; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single ν]
  · rw [Φ.primeWeilDivisor_self, mul_one]
  · exact fun ρ _ hρν ↦ by rw [Φ.primeWeilDivisor_of_ne hρν.symm, mul_zero]
  · exact fun hν ↦ absurd (Finset.mem_univ ν) hν

/-- A torus-invariant Weil divisor `D` on `Φ` is *effective* when `0 ≤ D ρ` for every ray `ρ`. -/
def IsEffectiveWeilDivisor (Φ : Fan i) (D : Φ.ToricWeilDivisor) : Prop :=
  ∀ ρ : Φ.Ray, 0 ≤ D ρ

/-- Definition of `Φ.IsEffectiveWeilDivisor D` as nonnegativity on every ray `ρ : Φ.Ray`. -/
theorem isEffectiveWeilDivisor_def (Φ : Fan i) (D : Φ.ToricWeilDivisor) :
    Φ.IsEffectiveWeilDivisor D ↔ ∀ ρ : Φ.Ray, 0 ≤ D ρ := (Iff.rfl)

/-- A torus-invariant Weil divisor is effective iff it is nonnegative in the pointwise order. -/
@[simp, grind =]
theorem isEffectiveWeilDivisor_iff_nonneg {Φ : Fan i} {D : Φ.ToricWeilDivisor} :
    Φ.IsEffectiveWeilDivisor D ↔ 0 ≤ D := Pi.le_def.symm

/-- The pointed additive submonoid of effective torus-invariant Weil divisors on `Φ`. -/
def effectiveWeilSubmonoid (Φ : Fan i) : AddSubmonoid Φ.ToricWeilDivisor where
  carrier := {D | Φ.IsEffectiveWeilDivisor D}
  zero_mem' _ := le_rfl
  add_mem' ha hb ρ := add_nonneg (ha ρ) (hb ρ)

/-- Membership in `Φ.effectiveWeilSubmonoid` is equivalent to `Φ.IsEffectiveWeilDivisor`. -/
@[simp, grind =]
theorem mem_effectiveWeilSubmonoid {Φ : Fan i} {D : Φ.ToricWeilDivisor} :
    D ∈ Φ.effectiveWeilSubmonoid ↔ Φ.IsEffectiveWeilDivisor D := (Iff.rfl)

/-- The principal divisor homomorphism `div : (N →+ ℤ) →+ Φ.ToricWeilDivisor`. -/
noncomputable def characterDivisorHom (Φ : Fan i) : (N →+ ℤ) →+ Φ.ToricWeilDivisor where
  toFun m ρ := m (Φ.rayGenerator ρ)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The coefficient of `Φ.characterDivisorHom m` at a ray `ρ` is `m (Φ.rayGenerator ρ)`. -/
@[simp, grind =]
theorem characterDivisorHom_apply (Φ : Fan i) (m : N →+ ℤ) (ρ : Φ.Ray) :
    Φ.characterDivisorHom m ρ = m (Φ.rayGenerator ρ) := (rfl)

/-- The divisor class group `Cl(Φ) = Div_T(Φ) ⧸ im(div)` of a finite fan `Φ`. -/
abbrev WeilClassGroup (Φ : Fan i) : Type _ :=
  Φ.ToricWeilDivisor ⧸ Φ.characterDivisorHom.range

/-- The canonical quotient homomorphism `π_Cl : Div_T(Φ) →+ Cl(Φ)`. -/
noncomputable def mkClassGroup (Φ : Fan i) : Φ.ToricWeilDivisor →+ Φ.WeilClassGroup :=
  QuotientAddGroup.mk' Φ.characterDivisorHom.range

/-- Defining identity of `Φ.mkClassGroup` as the quotient map modulo principal divisors. -/
theorem mkClassGroup_def (Φ : Fan i) :
    Φ.mkClassGroup = QuotientAddGroup.mk' Φ.characterDivisorHom.range := (rfl)

/-- The class-group projection `mkClassGroup` is surjective. -/
theorem mkClassGroup_surjective (Φ : Fan i) : Function.Surjective Φ.mkClassGroup :=
  QuotientAddGroup.mk'_surjective Φ.characterDivisorHom.range

/-- Every principal divisor `Φ.characterDivisorHom m` maps to `0` in `Φ.WeilClassGroup`. -/
@[simp]
theorem mkClassGroup_characterDivisorHom (Φ : Fan i) (m : N →+ ℤ) :
    Φ.mkClassGroup (Φ.characterDivisorHom m) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 ⟨m, rfl⟩

/-- A Weil divisor maps to `0` in `Cl(Φ)` if and only if it lies in `im(characterDivisorHom)`. -/
theorem mkClassGroup_eq_zero_iff (Φ : Fan i) {D : Φ.ToricWeilDivisor} :
    Φ.mkClassGroup D = 0 ↔ D ∈ Φ.characterDivisorHom.range :=
  QuotientAddGroup.eq_zero_iff D

/-! ### 3. Fundamental exact sequence of the toric class group -/

/-- Exactness of `(N →+ ℤ) →[characterDivisorHom] ToricWeilDivisor →[mkClassGroup] WeilClassGroup`
at `ToricWeilDivisor`. -/
theorem exact_characterDivisorHom_mkClassGroup (Φ : Fan i) :
    Function.Exact Φ.characterDivisorHom Φ.mkClassGroup :=
  AddMonoidHom.exact_iff.2 (QuotientAddGroup.ker_mk' Φ.characterDivisorHom.range)

/-- The real span of `{i (Φ.rayGenerator ρ) | ρ : Φ.Ray}` equals the real span of `Φ.support`. -/
theorem span_range_rayGenerator_eq_span_support (Φ : Fan i) :
    Submodule.span ℝ (Set.range (i ∘ Φ.rayGenerator)) = Submodule.span ℝ Φ.support := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 fun x hx ↦ ?_)
  · rintro _ ⟨ρ, rfl⟩
    exact Submodule.subset_span (Φ.subset_support ρ.toCone.property (Φ.rayGenerator_mem ρ))
  · obtain ⟨σ, hσ, hxσ⟩ := Φ.mem_support.1 hx
    have hx' : x ∈ (⟨σ, hσ⟩ : Φ.cones).val := hxσ
    rw [← Φ.hull_rayGenerator_eq_cone ⟨σ, hσ⟩] at hx'
    exact Submodule.span_mono (Set.image_subset_range _ _) (PointedCone.hull_le_span ℝ _ hx')

/-- `Φ.characterDivisorHom` is injective iff `{i (Φ.rayGenerator ρ)}` spans `V` over `ℝ`. -/
theorem characterDivisorHom_injective_iff_span_rayGenerator_eq_top (Φ : Fan i) :
    Function.Injective Φ.characterDivisorHom ↔
      Submodule.span ℝ (Set.range (i ∘ Φ.rayGenerator)) = ⊤ := by
  constructor
  · intro hinj; by_contra hne
    let W : Submodule ℝ V := Submodule.span ℝ (Set.range (i ∘ Φ.rayGenerator))
    let NW : AddSubgroup N := coneSublattice i (PointedCone.ofSubmodule W)
    have hspanW : Submodule.span ℝ ((PointedCone.ofSubmodule W : PointedCone ℝ V) : Set V) = W :=
      Submodule.span_eq W
    have := Φ.lattice.finite
    have _ : HasUniqueDiv (N ⧸ NW) := hasUniqueDiv_quotient_coneSublattice
    have _ : Module.Free ℤ (N ⧸ NW) := free_quotient_coneSublattice
    have hNW_ne_top : NW ≠ ⊤ := fun htop ↦ hne <| eq_top_iff.2 <| by
      rw [← Φ.lattice.span_range_eq_top, Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      have hn : n ∈ NW := htop ▸ trivial
      rwa [mem_coneSublattice, hspanW] at hn
    obtain ⟨n₀, hn₀⟩ : ∃ n₀ : N, n₀ ∉ NW := by
      by_contra! hall; exact hNW_ne_top (eq_top_iff.2 fun n _ ↦ hall n)
    let x₀ : N ⧸ NW := QuotientAddGroup.mk n₀
    have hq0 : x₀ ≠ 0 := fun h0 ↦ hn₀ ((QuotientAddGroup.eq_zero_iff n₀).1 h0)
    let b := Module.Free.chooseBasis ℤ (N ⧸ NW)
    obtain ⟨j, hj⟩ : ∃ j, b.repr x₀ j ≠ 0 := by
      by_contra! hall; exact hq0 (b.repr.injective <| Finsupp.ext fun j ↦ by simpa using hall j)
    let m : N →+ ℤ := (b.coord j).toAddMonoidHom.comp (QuotientAddGroup.mk' NW)
    have hm_ne : m ≠ 0 := fun hm0 ↦ hj (by simpa [m, x₀] using DFunLike.congr_fun hm0 n₀)
    have hdiv0 : Φ.characterDivisorHom m = 0 := by
      ext ρ
      have hmk : QuotientAddGroup.mk' NW (Φ.rayGenerator ρ) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).2 <| by
          rw [mem_coneSublattice, hspanW]
          exact Submodule.subset_span ⟨ρ, rfl⟩
      rw [characterDivisorHom_apply, AddMonoidHom.comp_apply, hmk, map_zero, Pi.zero_apply]
    exact hm_ne (hinj (hdiv0.trans Φ.characterDivisorHom.map_zero.symm))
  · intro hspan; rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]; intro m hm
    have hker : Set.range (i ∘ Φ.rayGenerator) ⊆ LinearMap.ker (Φ.lattice.realCharacter m) := by
      rintro _ ⟨ρ, rfl⟩
      have hmρ : m (Φ.rayGenerator ρ) = 0 := by simpa using congrFun hm ρ
      simp [LinearMap.mem_ker, hmρ]
    have htop : (⊤ : Submodule ℝ V) ≤ LinearMap.ker (Φ.lattice.realCharacter m) :=
      hspan ▸ Submodule.span_le.2 hker
    ext n; have hn : Φ.lattice.realCharacter m (i n) = 0 := htop trivial
    rwa [Φ.lattice.realCharacter_apply, Int.cast_eq_zero] at hn

/-- `Φ.characterDivisorHom` is injective if and only if `Φ.support` spans `V` over `ℝ`. -/
theorem characterDivisorHom_injective_iff_span_support_eq_top (Φ : Fan i) :
    Function.Injective Φ.characterDivisorHom ↔ Submodule.span ℝ Φ.support = ⊤ := by
  rw [Φ.characterDivisorHom_injective_iff_span_rayGenerator_eq_top,
    Φ.span_range_rayGenerator_eq_span_support]

/-- Three-way equivalence characterizing short exactness of `0 → M → Div_T(Φ) → Cl(Φ) → 0`:
injectivity of `characterDivisorHom`, full real span of ray generators, and full real span of
`Φ.support`. -/
theorem characterDivisorHom_injective_tfae (Φ : Fan i) :
    [Function.Injective Φ.characterDivisorHom,
      Submodule.span ℝ (Set.range (i ∘ Φ.rayGenerator)) = ⊤,
      Submodule.span ℝ Φ.support = ⊤].TFAE := by
  tfae_have 1 ↔ 2 := Φ.characterDivisorHom_injective_iff_span_rayGenerator_eq_top
  tfae_have 2 ↔ 3 := by rw [Φ.span_range_rayGenerator_eq_span_support]
  tfae_finish

/-- Every point of `V` belongs to `Φ.support` when `Φ` is complete. -/
theorem IsComplete.mem_support {Φ : Fan i} (hΦ : Φ.IsComplete) (v : V) : v ∈ Φ.support :=
  Φ.mem_support.2 (Φ.isComplete_iff.1 hΦ v)

/-- On a complete fan, the principal divisor homomorphism `characterDivisorHom` is injective. -/
theorem IsComplete.characterDivisorHom_injective {Φ : Fan i} (hΦ : Φ.IsComplete) :
    Function.Injective Φ.characterDivisorHom := by
  rw [Φ.characterDivisorHom_injective_iff_span_support_eq_top]
  have hsupp : Φ.support = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ Φ.mem_support.2 (Φ.isComplete_iff.1 hΦ x)
  rw [hsupp, Submodule.span_univ]

/-- Whenever `Φ` contains a full-dimensional cone (`Submodule.span ℝ σ = ⊤`), `characterDivisorHom`
is injective. -/
theorem characterDivisorHom_injective_of_exists_span_eq_top (Φ : Fan i)
    (h : ∃ σ ∈ Φ.cones, Submodule.span ℝ (σ : Set V) = ⊤) :
    Function.Injective Φ.characterDivisorHom := by
  obtain ⟨σ, hσ, hspan⟩ := h
  rw [Φ.characterDivisorHom_injective_iff_span_support_eq_top, eq_top_iff, ← hspan]
  exact Submodule.span_mono (Φ.subset_support hσ)

/-! ### 4. Torus-invariant Cartier divisors and the toric Picard group -/

/-- A torus-invariant Weil divisor `D` on `Φ` is *Cartier* when on every cone `σ ∈ Φ.cones` some
character `m : N →+ ℤ` satisfies `m (Φ.rayGenerator ρ) = -D ρ` for all `ρ : Φ.Ray` with `ρ ≤ σ`. -/
def IsCartierDivisor (Φ : Fan i) (D : Φ.ToricWeilDivisor) : Prop :=
  ∀ σ ∈ Φ.cones, ∃ m : N →+ ℤ, ∀ ρ : Φ.Ray, ρ.toCone.val ≤ σ → m (Φ.rayGenerator ρ) = -D ρ

/-- Characterization of `Φ.IsCartierDivisor D` via local characters on every cone of `Φ`. -/
@[grind =]
theorem isCartierDivisor_iff {Φ : Fan i} {D : Φ.ToricWeilDivisor} :
    Φ.IsCartierDivisor D ↔
      ∀ σ ∈ Φ.cones, ∃ m : N →+ ℤ, ∀ ρ : Φ.Ray, ρ.toCone.val ≤ σ → m (Φ.rayGenerator ρ) = -D ρ :=
  (Iff.rfl)

/-- Unpacks Cartier data for `D` on a bundled fan cone `σ : Φ.cones`. -/
theorem IsCartierDivisor.exists_character {Φ : Fan i} {D : Φ.ToricWeilDivisor}
    (hD : Φ.IsCartierDivisor D) (σ : Φ.cones) :
    ∃ m : N →+ ℤ, ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m (Φ.rayGenerator ρ) = -D ρ :=
  hD σ.val σ.property

/-- The zero torus-invariant Weil divisor is Cartier. -/
@[simp]
theorem isCartierDivisor_zero (Φ : Fan i) : Φ.IsCartierDivisor 0 :=
  fun _ _ ↦ ⟨0, fun _ _ ↦ by simp⟩

/-- Sum closure of torus-invariant Cartier divisors. -/
theorem IsCartierDivisor.add {Φ : Fan i} {D₁ D₂ : Φ.ToricWeilDivisor}
    (h₁ : Φ.IsCartierDivisor D₁) (h₂ : Φ.IsCartierDivisor D₂) :
    Φ.IsCartierDivisor (D₁ + D₂) := fun σ hσ ↦ by
  obtain ⟨m₁, hm₁⟩ := h₁ σ hσ; obtain ⟨m₂, hm₂⟩ := h₂ σ hσ
  exact ⟨m₁ + m₂, fun ρ hρ ↦ by
    rw [AddMonoidHom.add_apply, hm₁ ρ hρ, hm₂ ρ hρ, Pi.add_apply, neg_add]⟩

/-- Negation closure of torus-invariant Cartier divisors. -/
theorem IsCartierDivisor.neg {Φ : Fan i} {D : Φ.ToricWeilDivisor}
    (hD : Φ.IsCartierDivisor D) : Φ.IsCartierDivisor (-D) := fun σ hσ ↦ by
  obtain ⟨m, hm⟩ := hD σ hσ
  exact ⟨-m, fun ρ hρ ↦ by rw [AddMonoidHom.neg_apply, hm ρ hρ, Pi.neg_apply, neg_neg]⟩

/-- Subtraction closure of torus-invariant Cartier divisors. -/
theorem IsCartierDivisor.sub {Φ : Fan i} {D₁ D₂ : Φ.ToricWeilDivisor}
    (h₁ : Φ.IsCartierDivisor D₁) (h₂ : Φ.IsCartierDivisor D₂) :
    Φ.IsCartierDivisor (D₁ - D₂) :=
  sub_eq_add_neg D₁ D₂ ▸ h₁.add h₂.neg

/-- Integer-multiple closure of torus-invariant Cartier divisors. -/
theorem IsCartierDivisor.zsmul {Φ : Fan i} {D : Φ.ToricWeilDivisor}
    (hD : Φ.IsCartierDivisor D) (k : ℤ) : Φ.IsCartierDivisor (k • D) := fun σ hσ ↦ by
  obtain ⟨m, hm⟩ := hD σ hσ
  exact ⟨k • m, fun ρ hρ ↦ by rw [AddMonoidHom.zsmul_apply, hm ρ hρ, Pi.smul_apply, smul_neg]⟩

/-- The additive subgroup `CDiv_T(Φ) ≤ Div_T(Φ)` of torus-invariant Cartier divisors on `Φ`. -/
def cartierSubgroup (Φ : Fan i) : AddSubgroup Φ.ToricWeilDivisor where
  carrier := {D | Φ.IsCartierDivisor D}
  zero_mem' := Φ.isCartierDivisor_zero
  add_mem' h₁ h₂ := h₁.add h₂
  neg_mem' h := h.neg

/-- Membership in `Φ.cartierSubgroup` is equivalent to `Φ.IsCartierDivisor`. -/
@[simp, grind =]
theorem mem_cartierSubgroup {Φ : Fan i} {D : Φ.ToricWeilDivisor} :
    D ∈ Φ.cartierSubgroup ↔ Φ.IsCartierDivisor D := (Iff.rfl)

/-- Every torus-invariant principal divisor `div(χ^m)` is Cartier, witnessed globally by `-m`. -/
theorem isCartierDivisor_characterDivisorHom (Φ : Fan i) (m : N →+ ℤ) :
    Φ.IsCartierDivisor (Φ.characterDivisorHom m) :=
  fun _ _ ↦ ⟨-m, fun _ _ ↦ by simp⟩

/-- The principal divisor homomorphism `(N →+ ℤ) →+ Φ.cartierSubgroup` into Cartier divisors. -/
noncomputable def principalCartierHom (Φ : Fan i) : (N →+ ℤ) →+ Φ.cartierSubgroup :=
  Φ.characterDivisorHom.codRestrict Φ.cartierSubgroup Φ.isCartierDivisor_characterDivisorHom

/-- Coercing `Φ.principalCartierHom m` to a Weil divisor yields `Φ.characterDivisorHom m`. -/
@[simp, grind =]
theorem coe_principalCartierHom (Φ : Fan i) (m : N →+ ℤ) :
    (Φ.principalCartierHom m : Φ.ToricWeilDivisor) = Φ.characterDivisorHom m := (rfl)

/-- The Picard group `Pic(Φ) = CDiv_T(Φ) ⧸ im(div)` of a finite fan `Φ`. -/
abbrev CartierPicardGroup (Φ : Fan i) : Type _ :=
  Φ.cartierSubgroup ⧸ Φ.principalCartierHom.range

/-- The canonical quotient homomorphism `CDiv_T(Φ) →+ Pic(Φ)`. -/
noncomputable def mkPicardGroup (Φ : Fan i) : Φ.cartierSubgroup →+ Φ.CartierPicardGroup :=
  QuotientAddGroup.mk' Φ.principalCartierHom.range

/-- Defining identity of `Φ.mkPicardGroup` as the quotient map modulo principal divisors. -/
theorem mkPicardGroup_def (Φ : Fan i) :
    Φ.mkPicardGroup = QuotientAddGroup.mk' Φ.principalCartierHom.range := (rfl)

/-- The Picard-group quotient projection `mkPicardGroup` is surjective. -/
theorem mkPicardGroup_surjective (Φ : Fan i) : Function.Surjective Φ.mkPicardGroup :=
  QuotientAddGroup.mk'_surjective Φ.principalCartierHom.range

/-- Every principal Cartier divisor maps to `0` in `Φ.CartierPicardGroup`. -/
@[simp]
theorem mkPicardGroup_principalCartierHom (Φ : Fan i) (m : N →+ ℤ) :
    Φ.mkPicardGroup (Φ.principalCartierHom m) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 ⟨m, rfl⟩

/-- Exactness of
`(N →+ ℤ) →[principalCartierHom] cartierSubgroup →[mkPicardGroup] CartierPicardGroup`
at `cartierSubgroup`. -/
theorem exact_principalCartierHom_mkPicardGroup (Φ : Fan i) :
    Function.Exact Φ.principalCartierHom Φ.mkPicardGroup :=
  AddMonoidHom.exact_iff.2 (QuotientAddGroup.ker_mk' Φ.principalCartierHom.range)

/-- A Cartier divisor maps to `0` in `Pic(Φ)` iff it lies in `im(principalCartierHom)`. -/
theorem mkPicardGroup_eq_zero_iff (Φ : Fan i) {D : Φ.cartierSubgroup} :
    Φ.mkPicardGroup D = 0 ↔ D ∈ Φ.principalCartierHom.range :=
  QuotientAddGroup.eq_zero_iff D

/-- The canonical group homomorphism `Pic(Φ) →+ Cl(Φ)` descending `CDiv_T(Φ) ↪ Div_T(Φ)`. -/
noncomputable def picardToClassHom (Φ : Fan i) : Φ.CartierPicardGroup →+ Φ.WeilClassGroup :=
  QuotientAddGroup.lift Φ.principalCartierHom.range
    (Φ.mkClassGroup.comp Φ.cartierSubgroup.subtype) (by rintro _ ⟨m, rfl⟩; simp)

/-- Evaluating `Φ.picardToClassHom` on `Φ.mkPicardGroup D` yields `Φ.mkClassGroup D.1`. -/
@[simp, grind =]
theorem picardToClassHom_mkPicardGroup (Φ : Fan i) (D : Φ.cartierSubgroup) :
    Φ.picardToClassHom (Φ.mkPicardGroup D) = Φ.mkClassGroup D.val := (rfl)

/-- The canonical homomorphism `picardToClassHom : Pic(Φ) →+ Cl(Φ)` is injective. -/
theorem picardToClassHom_injective (Φ : Fan i) : Function.Injective Φ.picardToClassHom := by
  rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]; intro x hx
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    change Φ.picardToClassHom (Φ.mkPicardGroup D) = 0 at hx
    rw [picardToClassHom_mkPicardGroup, mkClassGroup_eq_zero_iff] at hx
    obtain ⟨m, hm⟩ := hx
    have hD : D = Φ.principalCartierHom m := Subtype.ext hm.symm
    change Φ.mkPicardGroup D = 0
    rw [hD, mkPicardGroup_principalCartierHom]

end Divisors

/-! ### 5. Domain-authentic positive and negative witnesses -/

section Witnesses

private theorem nonempty_ray_affineRayFan : Nonempty affineRayFan.Ray := by
  have hne : affineRayFanMaxCone.val ≠ ⊥ := fun hbot ↦ by
    have hmem : (1 : Fin 1 → ℝ) ∈ affineRayCone := by simp
    rw [← coe_affineRayFanMaxCone, hbot, Submodule.mem_bot] at hmem
    have h0 := congrFun hmem 0; norm_num at h0
  exact ⟨(affineRayFan.exists_ray_le_of_ne_bot affineRayFanMaxCone hne).choose⟩

private theorem rayGenerator_affineRayFan_eq_one (ρ : affineRayFan.Ray) :
    affineRayFan.rayGenerator ρ = 1 := by
  have h1mem : ((Int.castAddHom ℝ).compLeft (Fin 1)) (1 : Fin 1 → ℤ) ∈ ρ.toCone.val := by
    set x := ((Int.castAddHom ℝ).compLeft (Fin 1)) (affineRayFan.rayGenerator ρ)
    have hx : x ∈ ρ.toCone.val := affineRayFan.rayGenerator_mem ρ
    have hx0 : 0 < x 0 := lt_of_le_of_ne
      ((mem_affineRayCone_iff x).1 ((mem_affineRayFan_cones.1 ρ.toCone.property).le hx))
      fun h0 ↦ affineRayFan.map_rayGenerator_ne_zero ρ
        (by ext j; rw [Subsingleton.elim j 0]; exact h0.symm)
    have h1eq : (x 0)⁻¹ • x = 1 := by
      ext j; simp [Subsingleton.elim j 0, inv_mul_cancel₀ hx0.ne']
    rw [intCast_finOne_one, ← h1eq]
    exact ρ.toCone.val.smul_mem (inv_nonneg.2 hx0.le) hx
  rw [affineRayFan.rayGenerator_def]
  exact (IsPrimitiveGenerator.eq_primitiveGenerator (v := 1)
    (ρ := ρ.toToricRay affineRayFan ρ.toCone le_rfl)
    (isPrimitiveGenerator_iff.2 ⟨by
      change _ ∈ (ρ.toToricRay affineRayFan ρ.toCone le_rfl).toPointedCone
      rwa [Ray.toPointedCone_toToricRay],
      by simpa only [basisFun_finOne_eq_one] using (Pi.basisFun ℤ (Fin 1)).isPrimitive 0⟩)
    affineRayFan.lattice (affineRayFan.isToricCone ρ.toCone.property)).symm

/-- Positive witness: `affineRayFan` carries a nonzero effective (and Cartier) Weil divisor. -/
theorem exists_isEffectiveWeilDivisor_affineRayFan :
    ∃ D : affineRayFan.ToricWeilDivisor,
      D ≠ 0 ∧ affineRayFan.IsEffectiveWeilDivisor D ∧ affineRayFan.IsCartierDivisor D := by
  obtain ⟨ρ⟩ := nonempty_ray_affineRayFan
  let m : (Fin 1 → ℤ) →+ ℤ := (LinearMap.proj (R := ℤ) (0 : Fin 1)).toAddMonoidHom
  refine ⟨affineRayFan.primeWeilDivisor ρ, fun h0 ↦ ?_, fun ν ↦ ?_, fun _ _ ↦ ⟨-m, fun ν _ ↦ ?_⟩⟩
  · have h1 := congrFun h0 ρ
    rw [affineRayFan.primeWeilDivisor_self, Pi.zero_apply] at h1; omega
  · by_cases hν : ν = ρ
    · subst hν; simp
    · rw [affineRayFan.primeWeilDivisor_of_ne hν]
  · have hνρ : ν = ρ := affineRayFan.rayGenerator_injective
      ((rayGenerator_affineRayFan_eq_one ν).trans (rayGenerator_affineRayFan_eq_one ρ).symm)
    rw [hνρ, rayGenerator_affineRayFan_eq_one ρ, affineRayFan.primeWeilDivisor_self]; simp [m]

/-- Negative witness: `affineRayFan` carries a non-effective torus-invariant Weil divisor. -/
theorem exists_not_isEffectiveWeilDivisor_affineRayFan :
    ∃ D : affineRayFan.ToricWeilDivisor, ¬ affineRayFan.IsEffectiveWeilDivisor D := by
  obtain ⟨ρ⟩ := nonempty_ray_affineRayFan
  refine ⟨-affineRayFan.primeWeilDivisor ρ, fun heff ↦ ?_⟩
  have hle := heff ρ; simp only [Pi.neg_apply, primeWeilDivisor_self] at hle; omega

/-- Negative witness for `IsCartierDivisor`: on the planar quadric cone fan generated by `(1, 0)`
and `(1, 2)` in `ℤ² ⊆ ℝ²`, a single prime ray divisor is not Cartier. -/
theorem exists_not_isCartierDivisor :
    ∃ (Φ : Fan ((Int.castAddHom ℝ).compLeft (Fin 2))) (D : Φ.ToricWeilDivisor),
      ¬ Φ.IsCartierDivisor D := by
  let hi := isIntegralLattice_intCast 2
  let hσ := isSimplicialCone_quadricCone.toIsToricCone
  let Φ := Fan.ofCone hi hσ
  let σMax : Φ.cones := ⟨quadricCone, (mem_ofCone_cones hi hσ).2 (PointedCone.IsFaceOf.refl _)⟩
  let r (k : Fin 2) : Φ.Ray := Ray.ofToricRay Φ σMax (quadricToricRayEquiv.symm k)
  have hgen (k : Fin 2) : Φ.rayGenerator (r k) = quadricGensZ k := by
    have hEq : ((Φ.rayEquiv σMax).symm (quadricToricRayEquiv.symm k)).val = r k :=
      congrArg Subtype.val (Φ.rayEquiv_symm_apply σMax _)
    rw [← hEq, ← Φ.primitiveGenerator_rayEquiv σMax, Equiv.apply_symm_apply,
      primitiveGenerator_quadricCone, Equiv.apply_symm_apply]
  have hne : r 1 ≠ r 0 := fun heq ↦ by
    have h1 := congrFun ((hgen 1).symm.trans (congrArg Φ.rayGenerator heq |>.trans (hgen 0))) 1
    rw [quadricGensZ_zero, quadricGensZ_one] at h1
    norm_num at h1
  refine ⟨Φ, Φ.primeWeilDivisor (r 0), fun hCart ↦ ?_⟩
  obtain ⟨m, hm⟩ := hCart σMax.val σMax.property
  have hm0 := hm (r 0) (Ray.toCone_ofToricRay_le Φ σMax _)
  have hm1 := hm (r 1) (Ray.toCone_ofToricRay_le Φ σMax _)
  rw [hgen 0, quadricGensZ_zero, Φ.primeWeilDivisor_self] at hm0
  rw [hgen 1, quadricGensZ_one, Φ.primeWeilDivisor_of_ne hne, neg_zero] at hm1
  have hdecomp : (![1, 2] : Fin 2 → ℤ) = ![1, 0] + 2 • (![0, 1] : Fin 2 → ℤ) := by
    ext j; fin_cases j <;> rfl
  rw [hdecomp, map_add, map_nsmul, hm0, nsmul_eq_mul] at hm1; omega

/-- Positive witness: `affineRayFan.characterDivisorHom` is injective. -/
theorem characterDivisorHom_affineRayFan_injective :
    Function.Injective affineRayFan.characterDivisorHom := by
  refine affineRayFan.characterDivisorHom_injective_of_exists_span_eq_top
    ⟨affineRayCone, affineRayFanMaxCone.property, eq_top_iff.2 fun x _ ↦ ?_⟩
  have h1 : (1 : Fin 1 → ℝ) ∈ Submodule.span ℝ (affineRayCone : Set (Fin 1 → ℝ)) :=
    Submodule.subset_span (by simp)
  have hx : x = x 0 • (1 : Fin 1 → ℝ) := by ext j; simp [Subsingleton.elim j 0]
  exact hx ▸ Submodule.smul_mem _ _ h1

/-- Negative witness: on the zero-cone fan in `ℤ¹ ⊆ ℝ¹`, `characterDivisorHom` is not injective. -/
theorem not_characterDivisorHom_ofCone_bot_injective :
    ¬ Function.Injective
      (Fan.ofCone (isIntegralLattice_intCast 1) (isToricCone_bot _)).characterDivisorHom := by
  let Φ := Fan.ofCone (isIntegralLattice_intCast 1)
    (isToricCone_bot ((Int.castAddHom ℝ).compLeft (Fin 1)))
  intro hinj
  let m : (Fin 1 → ℤ) →+ ℤ := (LinearMap.proj (R := ℤ) (0 : Fin 1)).toAddMonoidHom
  have hdiv : Φ.characterDivisorHom m = Φ.characterDivisorHom 0 := by
    ext ρ
    have hle : ρ.toCone.val ≤ ⊥ := (mem_ofCone_cones (isIntegralLattice_intCast 1)
      (isToricCone_bot ((Int.castAddHom ℝ).compLeft (Fin 1)))).1 ρ.toCone.property |>.le
    exact absurd (le_bot_iff.1 hle) ρ.toCone_ne_bot
  have hm0 := DFunLike.congr_fun (hinj hdiv) 1
  norm_num [m] at hm0

end Witnesses

end TauCeti.Toric.Fan
