module

public import PaperLib.AlgebraicGeometry.Toric.SupportFunction.Basic
public import TauCeti.Geometry.Toric.Algebraic.Examples.AffinePlane.Basic
public import TauCeti.Geometry.Toric.Algebraic.Fan.StarSubdivision

/-!
# Pullback and Canonical Discrepancy Under Toric Star Subdivision

For a regular finite fan `Φ` in an integral lattice `i : N →+ V` and a nonzero cone `σ ∈ Φ.cones`,
the regular star subdivision `Φ.starSubdivisionAlong hΦ hσ` introduces the distinguished ray
`Φ.starSubdivisionAlongRay hΦ hσ hσ0` through the primitive barycenter vector
`Φ.barycenterVector hσ` (the sum of the primitive lattice generators of the rays of `σ`). Every
other ray comes from a unique ray of `Φ` not containing `σ`: either `|σ(1)| = 1` and
`Φ.starSubdivisionAlong hΦ hσ = Φ`, or `2 ≤ |σ(1)|` and `Option Φ.Ray ≃ (Φ.starSubdivisionAlong hΦ
hσ).Ray`. We prove exact ray-coefficient formulas for pulling back support functions and invariant
Weil divisors, compatibility with principal divisors and `ToricClassGroup`, the canonical
discrepancy formula `K_{Φ*(σ)} - π_σ^*(K_Φ) = (|σ(1)| - 1) • D_{ρ_σ}`, the crepancy criterion, and
concrete non-crepant (`Bl_0(𝔸²)`) and crepant (boundary ray of `𝔸²`) witnesses.

## Main declarations

- `TauCeti.Toric.Fan.barycenterVector`, `TauCeti.Toric.Fan.isPrimitive_barycenterVector`,
  `TauCeti.Toric.Fan.rayGenerator_starSubdivisionAlongRay`: primitive barycenter vector of a cone
  and primitive ray generator of the distinguished star-subdivision ray.
- `TauCeti.Toric.Fan.existsUnique_ray_of_ne_starSubdivisionAlongRay`,
  `TauCeti.Toric.Fan.starSubdivisionAlong_eq_self_of_card_rays_eq_one`,
  `TauCeti.Toric.Fan.oldRayEmbedding`, `TauCeti.Toric.Fan.starSubdivisionRayEquiv`: classification
  of rays of `Φ.starSubdivisionAlong hΦ hσ` in the single-ray and multi-ray regimes.
- `TauCeti.Toric.Fan.starSubdivisionPullbackSupport`,
  `TauCeti.Toric.Fan.starSubdivisionPullbackDivisor`,
  `TauCeti.Toric.Fan.starSubdivisionPullbackClassGroup`,
  `TauCeti.Toric.Fan.starSubdivisionPullbackPicard`: contravariant pullback of support functions,
  invariant Weil divisors, divisor classes, and Picard classes across a star subdivision.
- `TauCeti.Toric.Fan.canonicalDivisor`, `TauCeti.Toric.Fan.canonicalSupportFunction`,
  `TauCeti.Toric.Fan.canonicalDivisor_starSubdivisionAlong_sub_pullback`,
  `TauCeti.Toric.Fan.canonicalDivisor_starSubdivisionAlong_eq_pullback_iff`: canonical invariant
  Weil divisor, canonical support function on regular fans, discrepancy formula, and crepancy
  criterion.
- `TauCeti.Toric.starSubdivisionAlong_affinePlaneMaxCone_eq`,
  `TauCeti.Toric.canonicalDiscrepancy_affinePlaneMaxCone`,
  `TauCeti.Toric.canonicalDiscrepancy_affinePlaneFstRayCone`: concrete non-crepant (`discrepancy =
  1` on `Bl_0(𝔸²)`) and crepant (`discrepancy = 0` along a boundary ray of `𝔸²`) witnesses.
-/

public section

namespace TauCeti.Toric.Fan

section RayStructure

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- Every finite fan has finitely many rays. -/
noncomputable scoped instance instFintypeRay (Φ : Fan i) : Fintype Φ.Ray := Fintype.ofFinite Φ.Ray

/-- Every cone of a finite fan contains finitely many fan rays. -/
noncomputable scoped instance instFintypeRayLe (Φ : Fan i) (σ : Φ.cones) :
    Fintype {r : Φ.Ray // r.toCone ≤ σ} := Fintype.ofFinite {r : Φ.Ray // r.toCone ≤ σ}

/-- Two rays of possibly different fans over `i` with equal cones share the same generator. -/
theorem rayGenerator_eq_of_toCone_eq {Φ Ψ : Fan i} {ρ : Φ.Ray} {ν : Ψ.Ray}
    (h : ρ.toCone.val = ν.toCone.val) : Φ.rayGenerator ρ = Ψ.rayGenerator ν := by
  rw [Ψ.rayGenerator_def ν]
  refine IsPrimitiveGenerator.eq_primitiveGenerator (i := i) (σ := ν.toCone.val)
    (ρ := ν.toToricRay Ψ ν.toCone le_rfl) (isPrimitiveGenerator_iff.2 ⟨?_,
      Φ.isPrimitive_rayGenerator ρ⟩) Ψ.lattice (Ψ.isToricCone ν.toCone.property)
  change i (Φ.rayGenerator ρ) ∈ (ν.toToricRay Ψ ν.toCone le_rfl).toPointedCone
  rw [Ray.toPointedCone_toToricRay, ← h]; exact Φ.rayGenerator_mem ρ

/-- The primitive barycenter vector `u_σ = ∑_{ρ ∈ σ(1)} u_ρ ∈ N` of a cone `σ` of `Φ`. -/
noncomputable def barycenterVector (Φ : Fan i) {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) : N :=
  ∑ ρ ∈ ToricRay.faceFinset (PointedCone.IsFaceOf.refl σ) (Φ.isToricCone hσ).fg,
    primitiveGenerator Φ.lattice (Φ.isToricCone hσ) ρ

/-- Definitional unfolding of `Φ.barycenterVector hσ`. -/
theorem barycenterVector_def (Φ : Fan i) {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) :
    Φ.barycenterVector hσ =
      ∑ ρ ∈ ToricRay.faceFinset (PointedCone.IsFaceOf.refl σ) (Φ.isToricCone hσ).fg,
        primitiveGenerator Φ.lattice (Φ.isToricCone hσ) ρ := (rfl)

/-- `Φ.barycenterVector hσ` equals the sum of `Φ.rayGenerator ρ.1` over all fan rays contained in
`σ`. -/
theorem barycenterVector_eq_sum_rayGenerator (Φ : Fan i) {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) :
    Φ.barycenterVector hσ = ∑ ρ : {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩}, Φ.rayGenerator ρ.val := by
  classical
  have _ := ToricRay.finite_of_fg (Φ.isToricCone hσ).fg
  let _ := Fintype.ofFinite (ToricRay σ)
  have htoric : Φ.barycenterVector hσ =
      ∑ ρ : ToricRay σ, primitiveGenerator Φ.lattice (Φ.isToricCone hσ) ρ :=
    Finset.sum_subset (Finset.subset_univ _) fun ρ _ hρ ↦
      (hρ ((ToricRay.mem_faceFinset _ _).2 ρ.val.isFaceOf.le)).elim
  rw [htoric, ← (Φ.rayEquiv ⟨σ, hσ⟩).sum_comp
    (fun r ↦ primitiveGenerator Φ.lattice (Φ.isToricCone hσ) r)]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [rayEquiv_apply]
  exact Φ.primitiveGenerator_toToricRay ⟨σ, hσ⟩ ρ.val ρ.property

/-- The real image of `Φ.barycenterVector hσ` belongs to `σ`. -/
@[simp] theorem barycenterVector_mem (Φ : Fan i) {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) :
    i (Φ.barycenterVector hσ) ∈ σ := by
  rw [Φ.barycenterVector_eq_sum_rayGenerator hσ, map_sum]
  exact Submodule.sum_mem _ fun ρ _ ↦ Φ.rayGenerator_mem_of_le ρ.property

/-- The real image of `Φ.barycenterVector hσ` belongs to `Φ.support`. -/
theorem barycenterVector_mem_support (Φ : Fan i) {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) :
    i (Φ.barycenterVector hσ) ∈ Φ.support := Φ.subset_support hσ (Φ.barycenterVector_mem hσ)

/-- Every nonzero cone `σ ∈ Φ.cones` contains at least one ray of `Φ`. -/
theorem one_le_card_rays_le (Φ : Fan i) {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) (hσ0 : σ ≠ ⊥) :
    1 ≤ Nat.card {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩} := by
  obtain ⟨ρ, hρ⟩ := Φ.exists_ray_le_of_ne_bot ⟨σ, hσ⟩ hσ0
  have _ : Nonempty {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩} := ⟨⟨ρ, hρ⟩⟩
  exact Nat.one_le_iff_ne_zero.2 Nat.card_pos.ne'

/-- On a regular fan, the barycenter vector `Φ.barycenterVector hσ` of any nonzero cone `σ` is
primitive in `N`. -/
theorem isPrimitive_barycenterVector (Φ : Fan i) (hΦ : Φ.IsRegular) {σ : PointedCone ℝ V}
    (hσ : σ ∈ Φ.cones) (hσ0 : σ ≠ ⊥) : IsPrimitive (Φ.barycenterVector hσ) := by
  classical
  have _ := ToricRay.finite_of_fg (Φ.isToricCone hσ).fg
  let _ := Fintype.ofFinite (ToricRay σ)
  obtain ⟨r₀⟩ := ToricRay.nonempty_of_ne_bot (Φ.isToricCone hσ).fg (Φ.isToricCone hσ).salient hσ0
  obtain ⟨l, b, hb⟩ := (Φ.isRegular_iff.1 hΦ σ hσ).exists_basis_sum
  refine isPrimitive_def.2 ⟨b.coord (Sum.inl r₀), ?_⟩
  have htoric : Φ.barycenterVector hσ =
      ∑ ρ : ToricRay σ, primitiveGenerator Φ.lattice (Φ.isToricCone hσ) ρ :=
    Finset.sum_subset (Finset.subset_univ _) fun ρ _ hρ ↦
      (hρ ((ToricRay.mem_faceFinset _ _).2 ρ.val.isFaceOf.le)).elim
  rw [htoric, map_sum]
  have hterm : ∀ r : ToricRay σ,
      b.coord (Sum.inl r₀) (primitiveGenerator Φ.lattice (Φ.isToricCone hσ) r) =
        if r = r₀ then 1 else 0 := fun r ↦ by
    rw [← (hb r).eq_primitiveGenerator Φ.lattice (Φ.isToricCone hσ), Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply]
    simp [eq_comm]
  simp [hterm]

/-- The primitive generator of `Φ.starSubdivisionAlongRay hΦ hσ hσ0` is `Φ.barycenterVector hσ`. -/
@[simp, grind =] theorem rayGenerator_starSubdivisionAlongRay (Φ : Fan i) (hΦ : Φ.IsRegular)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) (hσ0 : σ ≠ ⊥) :
    (Φ.starSubdivisionAlong hΦ hσ).rayGenerator (Φ.starSubdivisionAlongRay hΦ hσ hσ0) =
      Φ.barycenterVector hσ := by
  let Ψ := Φ.starSubdivisionAlong hΦ hσ; let ρσ := Φ.starSubdivisionAlongRay hΦ hσ hσ0
  rw [Ψ.rayGenerator_def ρσ]; symm
  refine IsPrimitiveGenerator.eq_primitiveGenerator (i := i) (σ := ρσ.toCone.val)
    (ρ := ρσ.toToricRay Ψ ρσ.toCone le_rfl) (isPrimitiveGenerator_iff.2 ⟨?_,
      Φ.isPrimitive_barycenterVector hΦ hσ hσ0⟩) Ψ.lattice (Ψ.isToricCone ρσ.toCone.property)
  change i (Φ.barycenterVector hσ) ∈ (ρσ.toToricRay Ψ ρσ.toCone le_rfl).toPointedCone
  rw [Ray.toPointedCone_toToricRay, coe_toCone_starSubdivisionAlongRay]
  exact PointedCone.subset_hull (R := ℝ) (Set.mem_singleton _)

/-- Every ray of `Φ.starSubdivisionAlong hΦ hσ` distinct from `Φ.starSubdivisionAlongRay hΦ hσ hσ0`
is an original cone of `Φ` not containing `σ`. -/
theorem toCone_mem_cones_and_not_le_of_ne_starSubdivisionAlongRay (Φ : Fan i) (hΦ : Φ.IsRegular)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) (hσ0 : σ ≠ ⊥)
    {ρ' : (Φ.starSubdivisionAlong hΦ hσ).Ray} (hρ' : ρ' ≠ Φ.starSubdivisionAlongRay hΦ hσ hσ0) :
    ρ'.toCone.val ∈ Φ.cones ∧ ¬ σ ≤ ρ'.toCone.val := by
  let Ψ := Φ.starSubdivisionAlong hΦ hσ
  let ρσ := Φ.starSubdivisionAlongRay hΦ hσ hσ0
  have hnot_le : ¬ ρσ.toCone ≤ ρ'.toCone := fun hle ↦ by
    have heq := ToricRay.eq_of_toPointedCone_le (Ψ.isToricCone ρ'.toCone.property).salient
      (ν := ρσ.toToricRay Ψ ρ'.toCone hle) (ρ := ρ'.toToricRay Ψ ρ'.toCone le_rfl)
      (by rw [Ray.toPointedCone_toToricRay, Ray.toPointedCone_toToricRay]; exact hle)
    have hcone : ρσ.toCone.val = ρ'.toCone.val := by
      simpa only [Ray.toPointedCone_toToricRay] using congrArg ToricRay.toPointedCone heq
    exact hρ' (Subtype.ext (Subtype.ext hcone.symm))
  exact (Φ.not_le_leastCone_starSubdivisionAlong_iff hΦ hσ hσ0 ρ'.toCone.property).1
    ((Φ.starSubdivisionAlongRay_le_iff_le_leastCone hΦ hσ hσ0 ρ'.toCone).not.1 hnot_le)

/-- The original ray of `Φ` underlying a ray `ρ' ≠ Φ.starSubdivisionAlongRay hΦ hσ hσ0`. -/
noncomputable def toOldRayOfNe (Φ : Fan i) (hΦ : Φ.IsRegular) {σ : PointedCone ℝ V}
    (hσ : σ ∈ Φ.cones) (hσ0 : σ ≠ ⊥) {ρ' : (Φ.starSubdivisionAlong hΦ hσ).Ray}
    (hρ' : ρ' ≠ Φ.starSubdivisionAlongRay hΦ hσ hσ0) : Φ.Ray :=
  ⟨⟨ρ'.toCone.val,
    (Φ.toCone_mem_cones_and_not_le_of_ne_starSubdivisionAlongRay hΦ hσ hσ0 hρ').1⟩, ρ'.property⟩

/-- Underlying cone of `Φ.toOldRayOfNe hΦ hσ hσ0 hρ'` coincides with `ρ'.toCone.1`. -/
@[simp, grind =] theorem toCone_toOldRayOfNe (Φ : Fan i) (hΦ : Φ.IsRegular) {σ : PointedCone ℝ V}
    (hσ : σ ∈ Φ.cones) (hσ0 : σ ≠ ⊥) {ρ' : (Φ.starSubdivisionAlong hΦ hσ).Ray}
    (hρ' : ρ' ≠ Φ.starSubdivisionAlongRay hΦ hσ hσ0) :
    (Φ.toOldRayOfNe hΦ hσ hσ0 hρ').toCone.val = ρ'.toCone.val := (rfl)

/-- Primitive ray generator of `Φ.toOldRayOfNe hΦ hσ hσ0 hρ'` coincides with that of `ρ'`. -/
@[simp, grind =] theorem rayGenerator_toOldRayOfNe (Φ : Fan i) (hΦ : Φ.IsRegular)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) (hσ0 : σ ≠ ⊥) {ρ' : (Φ.starSubdivisionAlong hΦ hσ).Ray}
    (hρ' : ρ' ≠ Φ.starSubdivisionAlongRay hΦ hσ hσ0) :
    Φ.rayGenerator (Φ.toOldRayOfNe hΦ hσ hσ0 hρ') =
      (Φ.starSubdivisionAlong hΦ hσ).rayGenerator ρ' :=
  rayGenerator_eq_of_toCone_eq (Φ.toCone_toOldRayOfNe hΦ hσ hσ0 hρ')

/-- Every ray of `Φ.starSubdivisionAlong hΦ hσ` distinct from `Φ.starSubdivisionAlongRay hΦ hσ hσ0`
comes from a unique ray of `Φ` with the same underlying cone and primitive generator. -/
theorem existsUnique_ray_of_ne_starSubdivisionAlongRay (Φ : Fan i) (hΦ : Φ.IsRegular)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) (hσ0 : σ ≠ ⊥)
    {ρ' : (Φ.starSubdivisionAlong hΦ hσ).Ray} (hρ' : ρ' ≠ Φ.starSubdivisionAlongRay hΦ hσ hσ0) :
    ∃! ρ : Φ.Ray, ρ.toCone.val = ρ'.toCone.val ∧ ¬ σ ≤ ρ.toCone.val ∧
      (Φ.starSubdivisionAlong hΦ hσ).rayGenerator ρ' = Φ.rayGenerator ρ :=
  ⟨Φ.toOldRayOfNe hΦ hσ hσ0 hρ',
    ⟨rfl, (Φ.toCone_mem_cones_and_not_le_of_ne_starSubdivisionAlongRay hΦ hσ hσ0 hρ').2,
      (Φ.rayGenerator_toOldRayOfNe hΦ hσ hσ0 hρ').symm⟩,
    fun _ hρ ↦ Subtype.ext (Subtype.ext hρ.1)⟩

/-- When `σ` contains exactly one ray of `Φ` (so `σ` is itself a ray), the star subdivision of `Φ`
along `σ` leaves `Φ` unchanged. -/
theorem starSubdivisionAlong_eq_self_of_card_rays_eq_one (Φ : Fan i) (hΦ : Φ.IsRegular)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones)
    (hcard : Nat.card {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩} = 1) :
    Φ.starSubdivisionAlong hΦ hσ = Φ := by
  have hcard_toric : Nat.card (ToricRay σ) = 1 :=
    (Nat.card_congr (Φ.rayEquiv ⟨σ, hσ⟩)).symm.trans hcard
  obtain ⟨r₀, hr₀⟩ := Nat.card_eq_one_iff_exists.1 hcard_toric
  have hface_singleton : ∀ {D : PointedCone ℝ V} (hD : σ.IsFaceOf D),
      ToricRay.faceFinset hD (Φ.isToricCone hσ).fg = {ToricRay.faceEmbedding hD r₀} :=
    fun hD ↦ by
      ext ρ
      rw [ToricRay.faceFinset_eq_map hD (PointedCone.IsFaceOf.refl σ), Finset.mem_map,
        Finset.mem_singleton]
      exact ⟨fun ⟨ν, _, hν⟩ ↦ by rw [← hν, hr₀ ν], fun hρ ↦
        ⟨r₀, (ToricRay.mem_faceFinset _ _).2 r₀.val.isFaceOf.le, hρ.symm⟩⟩
  ext C
  rw [mem_starSubdivisionAlong_cones]
  refine ⟨?_, fun hC ↦ ?_⟩
  · rintro (⟨hC, -⟩ | ⟨τ, hτ, hστ, hCstar⟩)
    · exact hC
    · obtain ⟨S, ⟨ρ₀, hρ₀A, _⟩, rfl⟩ := (mem_starSubdivision_cones _ _ _).1 hCstar
      have hA := hface_singleton (Φ.isFaceOf_of_le hτ hσ hστ)
      have hρ₀_eq : ρ₀ = ToricRay.faceEmbedding (Φ.isFaceOf_of_le hτ hσ hστ) r₀ :=
        Finset.mem_singleton.1 (hA ▸ hρ₀A)
      by_cases hnone : none ∈ S
      · have hS_eq : starSubdivisionCone Φ.lattice
            (ToricRay.faceFinset (Φ.isFaceOf_of_le hτ hσ hστ) (Φ.isToricCone hσ).fg)
            (Φ.isToricCone hτ) S =
            starSubdivisionCone Φ.lattice
              (ToricRay.faceFinset (Φ.isFaceOf_of_le hτ hσ hστ) (Φ.isToricCone hσ).fg)
              (Φ.isToricCone hτ) (insert (some ρ₀) (S \ {none})) := by
          rw [starSubdivisionCone_def, starSubdivisionCone_def]; congr 2; ext x
          simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
          refine ⟨?_, ?_⟩
          · rintro ⟨k, hk, rfl⟩
            cases k with
            | none => exact ⟨some ρ₀, Or.inl rfl, by simp [hA, hρ₀_eq]⟩
            | some ν => exact ⟨some ν, Or.inr ⟨hk, by simp⟩, rfl⟩
          · rintro ⟨k, rfl | ⟨hk, _⟩, rfl⟩
            · exact ⟨none, hnone, by simp [hA, hρ₀_eq]⟩
            · exact ⟨k, hk, rfl⟩
        rw [hS_eq]
        exact Φ.mem_of_isFaceOf hτ (isFaceOf_starSubdivisionCone Φ.lattice _
          (isRegular_iff.1 hΦ _ hτ) (by simp))
      · exact Φ.mem_of_isFaceOf hτ
          (isFaceOf_starSubdivisionCone Φ.lattice _ (isRegular_iff.1 hΦ _ hτ) hnone)
  · by_cases hσC : σ ≤ C
    · refine Or.inr ⟨C, hC, hσC, ?_⟩
      let ρ₁ := ToricRay.faceEmbedding (Φ.isFaceOf_of_le hC hσ hσC) r₀
      have hA : ToricRay.faceFinset (Φ.isFaceOf_of_le hC hσ hσC) (Φ.isToricCone hσ).fg = {ρ₁} :=
        hface_singleton (Φ.isFaceOf_of_le hC hσ hσC)
      refine (mem_starSubdivision_cones _ _ _).2 ⟨{some ρ₁}ᶜ, ⟨ρ₁, by simp [hA], by simp⟩, ?_⟩
      refine Eq.trans ?_ ((Φ.isToricCone hC).hull_primitiveGenerator Φ.lattice)
      rw [starSubdivisionCone_def]; congr 2; ext x
      simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_range]
      refine ⟨?_, ?_⟩
      · rintro ⟨k, _, rfl⟩
        cases k with
        | none => exact ⟨ρ₁, by simp [hA]⟩
        | some ν => exact ⟨ν, by simp⟩
      · rintro ⟨ν, rfl⟩
        by_cases hν : ν = ρ₁
        · subst hν; exact ⟨none, by simp, by simp [hA]⟩
        · exact ⟨some ν, by simpa using hν, by simp⟩
    · exact Or.inl ⟨hC, hσC⟩

/-- When `σ` contains at least two rays of `Φ`, no ray of `Φ` contains `σ`. -/
theorem not_le_ray_of_two_le_card_rays (Φ : Fan i) {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones)
    (hcard : 2 ≤ Nat.card {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩}) (ρ : Φ.Ray) :
    ¬ σ ≤ ρ.toCone.val := by
  intro hle
  have hsub : ∀ r : {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩}, r.val = ρ := fun r ↦ by
    have hrle : r.val.toCone ≤ ρ.toCone := r.property.trans hle
    have heq := ToricRay.eq_of_toPointedCone_le (Φ.isToricCone ρ.toCone.property).salient
      (ν := r.val.toToricRay Φ ρ.toCone hrle) (ρ := ρ.toToricRay Φ ρ.toCone le_rfl)
      (by rw [Ray.toPointedCone_toToricRay, Ray.toPointedCone_toToricRay]; exact hrle)
    have hcone : r.val.toCone.val = ρ.toCone.val := by
      simpa only [Ray.toPointedCone_toToricRay] using congrArg ToricRay.toPointedCone heq
    exact Subtype.ext (Subtype.ext hcone)
  have _ : Subsingleton {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩} :=
    ⟨fun r₁ r₂ ↦ Subtype.ext ((hsub r₁).trans (hsub r₂).symm)⟩
  have hle1 : Nat.card {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩} ≤ 1 := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_le_one_iff_subsingleton.2 inferInstance
  omega

/-- Any cone `σ` containing at least two rays of `Φ` is nonzero. -/
theorem ne_bot_of_two_le_card_rays (Φ : Fan i) {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones)
    (hcard : 2 ≤ Nat.card {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩}) : σ ≠ ⊥ := by
  intro hbot
  have _ : IsEmpty {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩} :=
    ⟨fun ⟨r, hr⟩ ↦ r.toCone_ne_bot Φ (le_bot_iff.1 ((Subtype.coe_le_coe.2 hr).trans hbot.le))⟩
  have h0 : Nat.card {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩} = 0 := Nat.card_eq_zero.2 (Or.inl ‹_›)
  omega

/-- Embedding of the original rays `Φ.Ray` into `(Φ.starSubdivisionAlong hΦ hσ).Ray` when `σ`
contains at least two rays. -/
noncomputable def oldRayEmbedding (Φ : Fan i) (hΦ : Φ.IsRegular) {σ : PointedCone ℝ V}
    (hσ : σ ∈ Φ.cones) (hcard : 2 ≤ Nat.card {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩}) :
    Φ.Ray ↪ (Φ.starSubdivisionAlong hΦ hσ).Ray where
  toFun ρ := ⟨⟨ρ.toCone.val, Φ.mem_starSubdivisionAlong_cones_of_not_le hΦ hσ ρ.toCone.property
    (Φ.not_le_ray_of_two_le_card_rays hσ hcard ρ)⟩, ρ.property⟩
  inj' _ _ h := Subtype.ext (Subtype.ext (congrArg (fun r ↦ r.toCone.val) h))

/-- Underlying cone of `Φ.oldRayEmbedding hΦ hσ hcard ρ` is `ρ.toCone.1`. -/
@[simp, grind =] theorem toCone_oldRayEmbedding (Φ : Fan i) (hΦ : Φ.IsRegular) {σ : PointedCone ℝ V}
    (hσ : σ ∈ Φ.cones) (hcard : 2 ≤ Nat.card {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩}) (ρ : Φ.Ray) :
    (Φ.oldRayEmbedding hΦ hσ hcard ρ).toCone.val = ρ.toCone.val := (rfl)

/-- Primitive ray generator of `Φ.oldRayEmbedding hΦ hσ hcard ρ` coincides with
`Φ.rayGenerator ρ`. -/
@[simp, grind =] theorem rayGenerator_oldRayEmbedding (Φ : Fan i) (hΦ : Φ.IsRegular)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones)
    (hcard : 2 ≤ Nat.card {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩}) (ρ : Φ.Ray) :
    (Φ.starSubdivisionAlong hΦ hσ).rayGenerator (Φ.oldRayEmbedding hΦ hσ hcard ρ) =
      Φ.rayGenerator ρ :=
  (rayGenerator_eq_of_toCone_eq (Φ.toCone_oldRayEmbedding hΦ hσ hcard ρ).symm).symm

/-- When `2 ≤ Nat.card {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩}`, no embedded original ray equals the
distinguished new ray `Φ.starSubdivisionAlongRay`. -/
theorem oldRayEmbedding_ne_starSubdivisionAlongRay (Φ : Fan i) (hΦ : Φ.IsRegular)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones)
    (hcard : 2 ≤ Nat.card {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩}) (ρ : Φ.Ray) :
    Φ.oldRayEmbedding hΦ hσ hcard ρ ≠
      Φ.starSubdivisionAlongRay hΦ hσ (Φ.ne_bot_of_two_le_card_rays hσ hcard) := by
  intro heq
  have hσ0 := Φ.ne_bot_of_two_le_card_rays hσ hcard
  have hle : (Φ.starSubdivisionAlongRay hΦ hσ hσ0).toCone ≤
      (Φ.oldRayEmbedding hΦ hσ hcard ρ).toCone := by rw [heq]
  have hσL := (Φ.starSubdivisionAlongRay_le_iff_le_leastCone hΦ hσ hσ0 _).1 hle
  exact (Φ.not_le_leastCone_starSubdivisionAlong_iff hΦ hσ hσ0
    (Φ.oldRayEmbedding hΦ hσ hcard ρ).toCone.property).2
    ⟨ρ.toCone.property, Φ.not_le_ray_of_two_le_card_rays hσ hcard ρ⟩ hσL

/-- The image of `Φ.oldRayEmbedding hΦ hσ hcard` is the complement of
`Φ.starSubdivisionAlongRay`. -/
@[simp] theorem range_oldRayEmbedding (Φ : Fan i) (hΦ : Φ.IsRegular) {σ : PointedCone ℝ V}
    (hσ : σ ∈ Φ.cones) (hcard : 2 ≤ Nat.card {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩}) :
    Set.range (Φ.oldRayEmbedding hΦ hσ hcard) =
      {ρ' | ρ' ≠ Φ.starSubdivisionAlongRay hΦ hσ (Φ.ne_bot_of_two_le_card_rays hσ hcard)} := by
  ext ρ'
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  exact ⟨fun ⟨ρ, hρ⟩ ↦ hρ ▸ Φ.oldRayEmbedding_ne_starSubdivisionAlongRay hΦ hσ hcard ρ,
    fun hne ↦ ⟨Φ.toOldRayOfNe hΦ hσ (Φ.ne_bot_of_two_le_card_rays hσ hcard) hne,
      Subtype.ext (Subtype.ext rfl)⟩⟩

/-- Explicit equivalence `Option Φ.Ray ≃ (Φ.starSubdivisionAlong hΦ hσ).Ray` sending `none` to
`Φ.starSubdivisionAlongRay` and `some ρ` to `Φ.oldRayEmbedding hΦ hσ hcard ρ` when `σ` contains at
least two rays. -/
noncomputable def starSubdivisionRayEquiv (Φ : Fan i) (hΦ : Φ.IsRegular) {σ : PointedCone ℝ V}
    (hσ : σ ∈ Φ.cones) (hcard : 2 ≤ Nat.card {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩}) :
    Option Φ.Ray ≃ (Φ.starSubdivisionAlong hΦ hσ).Ray :=
  Equiv.ofBijective
    (fun k ↦ k.elim (Φ.starSubdivisionAlongRay hΦ hσ (Φ.ne_bot_of_two_le_card_rays hσ hcard))
      (Φ.oldRayEmbedding hΦ hσ hcard))
    ⟨by
      rintro (_ | ρ₁) (_ | ρ₂) h
      · rfl
      · exact (Φ.oldRayEmbedding_ne_starSubdivisionAlongRay hΦ hσ hcard ρ₂ h.symm).elim
      · exact (Φ.oldRayEmbedding_ne_starSubdivisionAlongRay hΦ hσ hcard ρ₁ h).elim
      · exact congrArg some ((Φ.oldRayEmbedding hΦ hσ hcard).injective h),
     fun ρ' ↦ by
      classical
      rcases eq_or_ne ρ'
        (Φ.starSubdivisionAlongRay hΦ hσ (Φ.ne_bot_of_two_le_card_rays hσ hcard)) with rfl | hne
      · exact ⟨none, rfl⟩
      · exact ⟨some (Φ.toOldRayOfNe hΦ hσ (Φ.ne_bot_of_two_le_card_rays hσ hcard) hne),
          Subtype.ext (Subtype.ext rfl)⟩⟩

/-- `Φ.starSubdivisionRayEquiv` sends `none` to the distinguished barycenter ray. -/
@[simp, grind =] theorem starSubdivisionRayEquiv_none (Φ : Fan i) (hΦ : Φ.IsRegular)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones)
    (hcard : 2 ≤ Nat.card {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩}) :
    Φ.starSubdivisionRayEquiv hΦ hσ hcard none =
      Φ.starSubdivisionAlongRay hΦ hσ (Φ.ne_bot_of_two_le_card_rays hσ hcard) := (rfl)

/-- `Φ.starSubdivisionRayEquiv` sends `some ρ` to `Φ.oldRayEmbedding hΦ hσ hcard ρ`. -/
@[simp, grind =] theorem starSubdivisionRayEquiv_some (Φ : Fan i) (hΦ : Φ.IsRegular)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones)
    (hcard : 2 ≤ Nat.card {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩}) (ρ : Φ.Ray) :
    Φ.starSubdivisionRayEquiv hΦ hσ hcard (some ρ) = Φ.oldRayEmbedding hΦ hσ hcard ρ := (rfl)

/-- Inverse of `Φ.starSubdivisionRayEquiv` maps the distinguished barycenter ray to `none`. -/
@[simp, grind =] theorem starSubdivisionRayEquiv_symm_starSubdivisionAlongRay (Φ : Fan i)
    (hΦ : Φ.IsRegular) {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones)
    (hcard : 2 ≤ Nat.card {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩}) :
    (Φ.starSubdivisionRayEquiv hΦ hσ hcard).symm
        (Φ.starSubdivisionAlongRay hΦ hσ (Φ.ne_bot_of_two_le_card_rays hσ hcard)) = none := by
  rw [← Φ.starSubdivisionRayEquiv_none hΦ hσ hcard, Equiv.symm_apply_apply]

/-- Inverse of `Φ.starSubdivisionRayEquiv` maps an embedded original ray to `some ρ`. -/
@[simp, grind =] theorem starSubdivisionRayEquiv_symm_oldRayEmbedding (Φ : Fan i) (hΦ : Φ.IsRegular)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones)
    (hcard : 2 ≤ Nat.card {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩}) (ρ : Φ.Ray) :
    (Φ.starSubdivisionRayEquiv hΦ hσ hcard).symm (Φ.oldRayEmbedding hΦ hσ hcard ρ) = some ρ := by
  rw [← Φ.starSubdivisionRayEquiv_some hΦ hσ hcard ρ, Equiv.symm_apply_apply]

/-- When `2 ≤ Nat.card {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩}`, star subdivision adds exactly one ray:
`Nat.card (Φ.starSubdivisionAlong hΦ hσ).Ray = Nat.card Φ.Ray + 1`. -/
theorem card_ray_starSubdivisionAlong_of_two_le (Φ : Fan i) (hΦ : Φ.IsRegular)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones)
    (hcard : 2 ≤ Nat.card {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩}) :
    Nat.card (Φ.starSubdivisionAlong hΦ hσ).Ray = Nat.card Φ.Ray + 1 := by
  rw [← Nat.card_congr (Φ.starSubdivisionRayEquiv hΦ hσ hcard), Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_option]

end RayStructure

section Pullback

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- Pullback homomorphism on integral support functions induced by the identity subdivision
morphism `Φ.starSubdivisionAlong hΦ hσ → Φ` for a nonzero cone `σ`. -/
noncomputable def starSubdivisionPullbackSupport (Φ : Fan i) (hΦ : Φ.IsRegular)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) (hσ0 : σ ≠ ⊥) :
    SupportFunction Φ →+ SupportFunction (Φ.starSubdivisionAlong hΦ hσ) :=
  SupportFunction.comap (Φ.starSubdivisionAlong_isSubdivision hΦ hσ hσ0).toFanHom

/-- Definitional unfolding of `Φ.starSubdivisionPullbackSupport hΦ hσ hσ0`. -/
theorem starSubdivisionPullbackSupport_def (Φ : Fan i) (hΦ : Φ.IsRegular) {σ : PointedCone ℝ V}
    (hσ : σ ∈ Φ.cones) (hσ0 : σ ≠ ⊥) :
    Φ.starSubdivisionPullbackSupport hΦ hσ hσ0 =
      SupportFunction.comap (Φ.starSubdivisionAlong_isSubdivision hΦ hσ hσ0).toFanHom := (rfl)

/-- Pointwise evaluation of a support function pulled back along a star subdivision. -/
@[simp, grind =]
theorem starSubdivisionPullbackSupport_apply (Φ : Fan i) (hΦ : Φ.IsRegular) {σ : PointedCone ℝ V}
    (hσ : σ ∈ Φ.cones) (hσ0 : σ ≠ ⊥) (ψ : SupportFunction Φ)
    (x : (Φ.starSubdivisionAlong hΦ hσ).support) :
    Φ.starSubdivisionPullbackSupport hΦ hσ hσ0 ψ x =
      ψ ⟨x.val, (Φ.support_starSubdivisionAlong hΦ hσ hσ0) ▸ x.property⟩ := by
  rw [starSubdivisionPullbackSupport_def, SupportFunction.comap_apply]
  exact congrArg ψ (Subtype.ext (by simp))

/-- Pulling back a global character support function along a star subdivision preserves the
character. -/
@[simp, grind =] theorem starSubdivisionPullbackSupport_ofCharacter (Φ : Fan i) (hΦ : Φ.IsRegular)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) (hσ0 : σ ≠ ⊥) (m : N →+ ℤ) :
    Φ.starSubdivisionPullbackSupport hΦ hσ hσ0 (Φ.ofCharacter m) =
      (Φ.starSubdivisionAlong hΦ hσ).ofCharacter m := by
  rw [starSubdivisionPullbackSupport_def, SupportFunction.comap_ofCharacter,
    IsSubdivision.toFanHom_latticeMap, AddMonoidHom.comp_id]

/-- Pullback homomorphism on torus-invariant Weil divisors across the star subdivision of a regular
fan `Φ` along a nonzero cone `σ`. -/
noncomputable def starSubdivisionPullbackDivisor (Φ : Fan i) (hΦ : Φ.IsRegular)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) (hσ0 : σ ≠ ⊥) :
    (Φ.Ray →₀ ℤ) →+ ((Φ.starSubdivisionAlong hΦ hσ).Ray →₀ ℤ) :=
  (Φ.starSubdivisionAlong hΦ hσ).divisorOfSupportFunction.comp
    ((Φ.starSubdivisionPullbackSupport hΦ hσ hσ0).comp
      (Φ.supportFunctionEquivDivisor hΦ).symm.toAddMonoidHom)

/-- Definitional unfolding of `Φ.starSubdivisionPullbackDivisor hΦ hσ hσ0 D`. -/
theorem starSubdivisionPullbackDivisor_def (Φ : Fan i) (hΦ : Φ.IsRegular) {σ : PointedCone ℝ V}
    (hσ : σ ∈ Φ.cones) (hσ0 : σ ≠ ⊥) (D : Φ.Ray →₀ ℤ) :
    Φ.starSubdivisionPullbackDivisor hΦ hσ hσ0 D =
      (Φ.starSubdivisionAlong hΦ hσ).divisorOfSupportFunction
        (Φ.starSubdivisionPullbackSupport hΦ hσ hσ0
          ((Φ.supportFunctionEquivDivisor hΦ).symm D)) := (rfl)

/-- Compatibility of `starSubdivisionPullbackDivisor` with `divisorOfSupportFunction`. -/
@[simp, grind =]
theorem starSubdivisionPullbackDivisor_divisorOfSupportFunction (Φ : Fan i) (hΦ : Φ.IsRegular)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) (hσ0 : σ ≠ ⊥) (ψ : SupportFunction Φ) :
    Φ.starSubdivisionPullbackDivisor hΦ hσ hσ0 (Φ.divisorOfSupportFunction ψ) =
      (Φ.starSubdivisionAlong hΦ hσ).divisorOfSupportFunction
        (Φ.starSubdivisionPullbackSupport hΦ hσ hσ0 ψ) := by
  rw [starSubdivisionPullbackDivisor_def, ← Φ.supportFunctionEquivDivisor_apply hΦ ψ,
    AddEquiv.symm_apply_apply]

/-- Coefficient of the Cartier divisor of a pulled-back support function at the distinguished ray
`Φ.starSubdivisionAlongRay hΦ hσ hσ0`. -/
@[simp, grind =] theorem divisorOfSupportFunction_pullbackSupport_starSubdivisionAlongRay
    (Φ : Fan i) (hΦ : Φ.IsRegular) {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) (hσ0 : σ ≠ ⊥)
    (ψ : SupportFunction Φ) :
    (Φ.starSubdivisionAlong hΦ hσ).divisorOfSupportFunction
        (Φ.starSubdivisionPullbackSupport hΦ hσ hσ0 ψ) (Φ.starSubdivisionAlongRay hΦ hσ hσ0) =
      ∑ ρ : {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩}, Φ.divisorOfSupportFunction ψ ρ.val := by
  let Ψ := Φ.starSubdivisionAlong hΦ hσ
  let ρσ := Φ.starSubdivisionAlongRay hΦ hσ hσ0
  obtain ⟨m, hm⟩ := ψ.exists_character σ hσ
  apply Int.cast_injective (α := ℝ)
  rw [Ψ.cast_divisorOfSupportFunction_apply, starSubdivisionPullbackSupport_apply]
  have hpt : (⟨(⟨i (Ψ.rayGenerator ρσ), Ψ.rayGenerator_mem_support ρσ⟩ : Ψ.support).val,
      (Φ.support_starSubdivisionAlong hΦ hσ hσ0) ▸ (Ψ.rayGenerator_mem_support ρσ)⟩ : Φ.support) =
      ⟨i (Φ.barycenterVector hσ), Φ.barycenterVector_mem_support hσ⟩ :=
    Subtype.ext (congrArg i (Φ.rayGenerator_starSubdivisionAlongRay hΦ hσ hσ0))
  have hval : ψ ⟨i (Φ.barycenterVector hσ), Φ.barycenterVector_mem_support hσ⟩ =
      (m (Φ.barycenterVector hσ) : ℝ) :=
    (hm _ (Φ.barycenterVector_mem hσ)).trans (Φ.lattice.realCharacter_apply m _)
  have hsum : -m (Φ.barycenterVector hσ) =
      ∑ ρ : {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩}, -m (Φ.rayGenerator ρ.val) := by
    rw [Φ.barycenterVector_eq_sum_rayGenerator hσ, _root_.map_sum m, Finset.sum_neg_distrib]
  rw [hpt, hval, ← Int.cast_neg, Int.cast_inj, hsum]
  exact Finset.sum_congr rfl fun ρ _ ↦
    (Φ.divisorOfSupportFunction_apply_of_eq_realCharacter (σ := ⟨σ, hσ⟩) hm ρ.property).symm

/-- Coefficient of the Cartier divisor of a pulled-back support function at any ray `ρ'` sharing
its underlying cone with an original ray `ρ : Φ.Ray`. -/
theorem divisorOfSupportFunction_pullbackSupport_of_toCone_eq
    (Φ : Fan i) (hΦ : Φ.IsRegular) {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) (hσ0 : σ ≠ ⊥)
    (ψ : SupportFunction Φ) {ρ' : (Φ.starSubdivisionAlong hΦ hσ).Ray} {ρ : Φ.Ray}
    (hcone : ρ'.toCone.val = ρ.toCone.val) :
    (Φ.starSubdivisionAlong hΦ hσ).divisorOfSupportFunction
        (Φ.starSubdivisionPullbackSupport hΦ hσ hσ0 ψ) ρ' =
      Φ.divisorOfSupportFunction ψ ρ := by
  let Ψ := Φ.starSubdivisionAlong hΦ hσ
  have hgen : Ψ.rayGenerator ρ' = Φ.rayGenerator ρ := rayGenerator_eq_of_toCone_eq hcone
  apply Int.cast_injective (α := ℝ)
  rw [Ψ.cast_divisorOfSupportFunction_apply, Φ.cast_divisorOfSupportFunction_apply, neg_inj,
    starSubdivisionPullbackSupport_apply]
  exact congrArg ψ (Subtype.ext (congrArg i hgen))

/-- At the distinguished ray `Φ.starSubdivisionAlongRay hΦ hσ hσ0`, the pulled-back Weil divisor has
coefficient equal to the sum of the coefficients on the rays of `σ`. -/
@[simp, grind =]
theorem starSubdivisionPullbackDivisor_starSubdivisionAlongRay (Φ : Fan i) (hΦ : Φ.IsRegular)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) (hσ0 : σ ≠ ⊥) (D : Φ.Ray →₀ ℤ) :
    Φ.starSubdivisionPullbackDivisor hΦ hσ hσ0 D (Φ.starSubdivisionAlongRay hΦ hσ hσ0) =
      ∑ ρ : {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩}, D ρ.val := by
  rw [starSubdivisionPullbackDivisor_def,
    divisorOfSupportFunction_pullbackSupport_starSubdivisionAlongRay]; simp

/-- At any ray `ρ'` of `Φ.starSubdivisionAlong hΦ hσ` sharing its underlying cone with `ρ : Φ.Ray`,
the pulled-back Weil divisor retains the coefficient `D ρ`. -/
theorem starSubdivisionPullbackDivisor_of_toCone_eq (Φ : Fan i) (hΦ : Φ.IsRegular)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) (hσ0 : σ ≠ ⊥) (D : Φ.Ray →₀ ℤ)
    {ρ' : (Φ.starSubdivisionAlong hΦ hσ).Ray} {ρ : Φ.Ray} (hcone : ρ'.toCone.val = ρ.toCone.val) :
    Φ.starSubdivisionPullbackDivisor hΦ hσ hσ0 D ρ' = D ρ := by
  rw [starSubdivisionPullbackDivisor_def,
    divisorOfSupportFunction_pullbackSupport_of_toCone_eq Φ hΦ hσ hσ0 _ hcone,
    divisorOfSupportFunction_supportFunctionEquivDivisor_symm]

/-- At any ray `ρ'` distinct from `Φ.starSubdivisionAlongRay`, the pulled-back divisor coefficient
equals the coefficient on the underlying original ray. -/
@[simp, grind =] theorem starSubdivisionPullbackDivisor_apply_of_ne (Φ : Fan i) (hΦ : Φ.IsRegular)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) (hσ0 : σ ≠ ⊥) (D : Φ.Ray →₀ ℤ)
    {ρ' : (Φ.starSubdivisionAlong hΦ hσ).Ray} (hρ' : ρ' ≠ Φ.starSubdivisionAlongRay hΦ hσ hσ0) :
    Φ.starSubdivisionPullbackDivisor hΦ hσ hσ0 D ρ' = D (Φ.toOldRayOfNe hΦ hσ hσ0 hρ') :=
  Φ.starSubdivisionPullbackDivisor_of_toCone_eq hΦ hσ hσ0 D rfl

/-- At an embedded original ray `Φ.oldRayEmbedding hΦ hσ hcard ρ`, the pulled-back divisor
coefficient is `D ρ`. -/
@[simp, grind =]
theorem starSubdivisionPullbackDivisor_oldRayEmbedding (Φ : Fan i) (hΦ : Φ.IsRegular)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones)
    (hcard : 2 ≤ Nat.card {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩}) (D : Φ.Ray →₀ ℤ) (ρ : Φ.Ray) :
    Φ.starSubdivisionPullbackDivisor hΦ hσ (Φ.ne_bot_of_two_le_card_rays hσ hcard) D
        (Φ.oldRayEmbedding hΦ hσ hcard ρ) = D ρ :=
  Φ.starSubdivisionPullbackDivisor_of_toCone_eq hΦ hσ (Φ.ne_bot_of_two_le_card_rays hσ hcard) D rfl

/-- Divisor pullback across a star subdivision commutes with principal character divisors. -/
@[simp, grind =]
theorem starSubdivisionPullbackDivisor_principalDivisorHom (Φ : Fan i) (hΦ : Φ.IsRegular)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) (hσ0 : σ ≠ ⊥) (m : N →+ ℤ) :
    Φ.starSubdivisionPullbackDivisor hΦ hσ hσ0 (Φ.principalDivisorHom m) =
      (Φ.starSubdivisionAlong hΦ hσ).principalDivisorHom m := by
  rw [← Φ.divisorOfSupportFunction_ofCharacter,
    starSubdivisionPullbackDivisor_divisorOfSupportFunction,
    starSubdivisionPullbackSupport_ofCharacter, divisorOfSupportFunction_ofCharacter]

/-- Induced pullback homomorphism `Cl(Φ) →+ Cl(Φ.starSubdivisionAlong hΦ hσ)` on toric divisor class
groups. -/
noncomputable def starSubdivisionPullbackClassGroup (Φ : Fan i) (hΦ : Φ.IsRegular)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) (hσ0 : σ ≠ ⊥) :
    Φ.ToricClassGroup →+ (Φ.starSubdivisionAlong hΦ hσ).ToricClassGroup :=
  Φ.liftToricClassGroup
    ((Φ.starSubdivisionAlong hΦ hσ).toToricClassGroup.comp
      (Φ.starSubdivisionPullbackDivisor hΦ hσ hσ0))
    (fun m ↦ by simp)

/-- Evaluation of `Φ.starSubdivisionPullbackClassGroup` on a divisor class `Φ.toToricClassGroup D`.
-/
@[simp, grind =] theorem starSubdivisionPullbackClassGroup_toToricClassGroup (Φ : Fan i)
    (hΦ : Φ.IsRegular) {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) (hσ0 : σ ≠ ⊥) (D : Φ.Ray →₀ ℤ) :
    Φ.starSubdivisionPullbackClassGroup hΦ hσ hσ0 (Φ.toToricClassGroup D) =
      (Φ.starSubdivisionAlong hΦ hσ).toToricClassGroup
        (Φ.starSubdivisionPullbackDivisor hΦ hσ hσ0 D) := by
  simp [starSubdivisionPullbackClassGroup]

/-- Induced pullback homomorphism `Pic(Φ) →+ Pic(Φ.starSubdivisionAlong hΦ hσ)` on toric Picard
groups. -/
noncomputable def starSubdivisionPullbackPicard (Φ : Fan i) (hΦ : Φ.IsRegular)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) (hσ0 : σ ≠ ⊥) :
    Φ.ToricPicardGroup →+ (Φ.starSubdivisionAlong hΦ hσ).ToricPicardGroup :=
  QuotientAddGroup.lift Φ.ofCharacterHom.range
    ((Φ.starSubdivisionAlong hΦ hσ).toToricPicardGroup.comp
      (Φ.starSubdivisionPullbackSupport hΦ hσ hσ0)) (by rintro _ ⟨m, rfl⟩; simp)

/-- Evaluation of `Φ.starSubdivisionPullbackPicard` on a Picard class `Φ.toToricPicardGroup ψ`. -/
@[simp, grind =] theorem starSubdivisionPullbackPicard_toToricPicardGroup (Φ : Fan i)
    (hΦ : Φ.IsRegular) {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) (hσ0 : σ ≠ ⊥)
    (ψ : SupportFunction Φ) :
    Φ.starSubdivisionPullbackPicard hΦ hσ hσ0 (Φ.toToricPicardGroup ψ) =
      (Φ.starSubdivisionAlong hΦ hσ).toToricPicardGroup
        (Φ.starSubdivisionPullbackSupport hΦ hσ hσ0 ψ) := by
  rw [starSubdivisionPullbackPicard, Φ.toToricPicardGroup_def]; simp

/-- Pullback on `ToricPicardGroup` commutes with `picardToClassGroupHom`. -/
theorem picardToClassGroupHom_starSubdivisionPullbackPicard (Φ : Fan i) (hΦ : Φ.IsRegular)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) (hσ0 : σ ≠ ⊥) (p : Φ.ToricPicardGroup) :
    (Φ.starSubdivisionAlong hΦ hσ).picardToClassGroupHom
        (Φ.starSubdivisionPullbackPicard hΦ hσ hσ0 p) =
      Φ.starSubdivisionPullbackClassGroup hΦ hσ hσ0 (Φ.picardToClassGroupHom p) := by
  obtain ⟨ψ, rfl⟩ := Φ.toToricPicardGroup_surjective p; simp

end Pullback

section CanonicalAndDiscrepancy

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The canonical torus-invariant Weil divisor `K_Φ = -∑_{ρ ∈ Φ(1)} D_ρ` of a finite fan `Φ`. -/
noncomputable def canonicalDivisor (Φ : Fan i) : Φ.Ray →₀ ℤ := -∑ ρ : Φ.Ray, Φ.primeDivisor ρ

/-- Definitional unfolding of `Φ.canonicalDivisor`. -/
theorem canonicalDivisor_def (Φ : Fan i) :
    Φ.canonicalDivisor = -∑ ρ : Φ.Ray, Φ.primeDivisor ρ := (rfl)

/-- Every ray coefficient of `Φ.canonicalDivisor` equals `-1`. -/
@[simp, grind =] theorem canonicalDivisor_apply (Φ : Fan i) (ρ : Φ.Ray) :
    Φ.canonicalDivisor ρ = -1 := by
  classical
  have happ : (∑ ν : Φ.Ray, Φ.primeDivisor ν) ρ = ∑ ν : Φ.Ray, Φ.primeDivisor ν ρ :=
    _root_.map_sum (AddMonoidHom.mk' (fun D : Φ.Ray →₀ ℤ ↦ D ρ) fun _ _ ↦ rfl) Φ.primeDivisor
      Finset.univ
  rw [canonicalDivisor_def, FunLike.coe_neg, Pi.neg_apply, happ, neg_inj,
    Finset.sum_eq_single ρ (fun ν _ hν ↦ Φ.primeDivisor_apply_of_ne hν.symm)
      (fun h ↦ (h (Finset.mem_univ ρ)).elim), Φ.primeDivisor_apply_self]

/-- On a regular fan `Φ`, the unique integral support function `ψ_{K_Φ}` whose Cartier divisor is
`Φ.canonicalDivisor`. -/
noncomputable def canonicalSupportFunction (Φ : Fan i) (hΦ : Φ.IsRegular) : SupportFunction Φ :=
  (Φ.supportFunctionEquivDivisor hΦ).symm Φ.canonicalDivisor

/-- Definitional unfolding of `Φ.canonicalSupportFunction hΦ`. -/
theorem canonicalSupportFunction_def (Φ : Fan i) (hΦ : Φ.IsRegular) :
    Φ.canonicalSupportFunction hΦ =
      (Φ.supportFunctionEquivDivisor hΦ).symm Φ.canonicalDivisor := (rfl)

/-- The Cartier divisor of `Φ.canonicalSupportFunction hΦ` is `Φ.canonicalDivisor`. -/
@[simp, grind =]
theorem divisorOfSupportFunction_canonicalSupportFunction (Φ : Fan i) (hΦ : Φ.IsRegular) :
    Φ.divisorOfSupportFunction (Φ.canonicalSupportFunction hΦ) = Φ.canonicalDivisor :=
  Φ.divisorOfSupportFunction_supportFunctionEquivDivisor_symm hΦ Φ.canonicalDivisor

/-- On a regular fan `Φ`, `Φ.canonicalSupportFunction hΦ` takes value `1` on the real image of
every primitive ray generator. -/
@[simp, grind =] theorem canonicalSupportFunction_apply_rayGenerator (Φ : Fan i) (hΦ : Φ.IsRegular)
    (ρ : Φ.Ray) :
    Φ.canonicalSupportFunction hΦ ⟨i (Φ.rayGenerator ρ), Φ.rayGenerator_mem_support ρ⟩ = 1 := by
  rw [canonicalSupportFunction_def, supportFunctionEquivDivisor_symm_apply_rayGenerator,
    canonicalDivisor_apply]; norm_num

/-- **Canonical discrepancy formula** for the star subdivision of a regular fan `Φ` along a nonzero
cone `σ`: `K_{Φ*(σ)} - π_σ^*(K_Φ) = (|σ(1)| - 1) • D_{ρ_σ}`. -/
theorem canonicalDivisor_starSubdivisionAlong_sub_pullback (Φ : Fan i) (hΦ : Φ.IsRegular)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) (hσ0 : σ ≠ ⊥) :
    (Φ.starSubdivisionAlong hΦ hσ).canonicalDivisor -
        Φ.starSubdivisionPullbackDivisor hΦ hσ hσ0 Φ.canonicalDivisor =
      ((Nat.card {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩} : ℤ) - 1) •
        (Φ.starSubdivisionAlong hΦ hσ).primeDivisor (Φ.starSubdivisionAlongRay hΦ hσ hσ0) := by
  classical
  let Ψ := Φ.starSubdivisionAlong hΦ hσ
  let ρσ := Φ.starSubdivisionAlongRay hΦ hσ hσ0
  ext ρ'
  rcases eq_or_ne ρ' ρσ with rfl | hne
  · simp [ρσ, Nat.card_eq_fintype_card]; ring
  · rw [FunLike.coe_sub, Pi.sub_apply, canonicalDivisor_apply,
      Φ.starSubdivisionPullbackDivisor_apply_of_ne hΦ hσ hσ0 Φ.canonicalDivisor hne,
      canonicalDivisor_apply, sub_self, FunLike.coe_smul, Pi.smul_apply,
      Ψ.primeDivisor_apply_of_ne hne, smul_zero]

/-- Natural-number form of the canonical discrepancy formula, guarded by `1 ≤ |σ(1)|` for
`hσ0 : σ ≠ ⊥`. -/
theorem canonicalDivisor_starSubdivisionAlong_sub_pullback_nsmul (Φ : Fan i) (hΦ : Φ.IsRegular)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) (hσ0 : σ ≠ ⊥) :
    (Φ.starSubdivisionAlong hΦ hσ).canonicalDivisor -
        Φ.starSubdivisionPullbackDivisor hΦ hσ hσ0 Φ.canonicalDivisor =
      (Nat.card {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩} - 1) •
        (Φ.starSubdivisionAlong hΦ hσ).primeDivisor (Φ.starSubdivisionAlongRay hΦ hσ hσ0) := by
  have h1 := Φ.one_le_card_rays_le hσ hσ0
  rw [Φ.canonicalDivisor_starSubdivisionAlong_sub_pullback hΦ hσ hσ0, ← natCast_zsmul,
    Nat.cast_sub h1, Nat.cast_one]

/-- The canonical discrepancy divisor of any star subdivision along a nonzero cone is effective. -/
theorem isEffectiveDivisor_canonicalDiscrepancy (Φ : Fan i) (hΦ : Φ.IsRegular)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) (hσ0 : σ ≠ ⊥) :
    IsEffectiveDivisor ((Φ.starSubdivisionAlong hΦ hσ).canonicalDivisor -
      Φ.starSubdivisionPullbackDivisor hΦ hσ hσ0 Φ.canonicalDivisor) := by
  rw [Φ.canonicalDivisor_starSubdivisionAlong_sub_pullback_nsmul hΦ hσ hσ0]
  exact ((Φ.starSubdivisionAlong hΦ hσ).isEffectiveDivisor_primeDivisor _).nsmul _

/-- **Crepancy characterization**: the star subdivision of `Φ` along a nonzero cone `σ` is crepant
(`K_{Φ*(σ)} = π_σ^*(K_Φ)`) if and only if `σ` contains exactly one ray of `Φ`. -/
theorem canonicalDivisor_starSubdivisionAlong_eq_pullback_iff (Φ : Fan i) (hΦ : Φ.IsRegular)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) (hσ0 : σ ≠ ⊥) :
    (Φ.starSubdivisionAlong hΦ hσ).canonicalDivisor =
        Φ.starSubdivisionPullbackDivisor hΦ hσ hσ0 Φ.canonicalDivisor ↔
      Nat.card {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩} = 1 := by
  have h1 := Φ.one_le_card_rays_le hσ hσ0
  rw [← sub_eq_zero, Φ.canonicalDivisor_starSubdivisionAlong_sub_pullback hΦ hσ hσ0]
  refine ⟨fun h0 ↦ ?_, fun hcard ↦ by rw [hcard]; simp⟩
  have heval := DFunLike.congr_fun h0 (Φ.starSubdivisionAlongRay hΦ hσ hσ0)
  simp only [FunLike.coe_smul, Pi.smul_apply, primeDivisor_apply_self, zsmul_eq_mul, mul_one,
    FunLike.coe_zero, Pi.zero_apply] at heval
  have h1Z : (Nat.card {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩} : ℤ) = 1 := sub_eq_zero.1 heval
  exact_mod_cast h1Z

/-- The canonical discrepancy coefficient `|σ(1)| - 1` at `Φ.starSubdivisionAlongRay` is strictly
positive if and only if `2 ≤ |σ(1)|`. -/
theorem pos_discrepancy_iff_two_le_card_rays (Φ : Fan i) (hΦ : Φ.IsRegular)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) (hσ0 : σ ≠ ⊥) :
    0 < ((Φ.starSubdivisionAlong hΦ hσ).canonicalDivisor -
        Φ.starSubdivisionPullbackDivisor hΦ hσ hσ0 Φ.canonicalDivisor)
          (Φ.starSubdivisionAlongRay hΦ hσ hσ0) ↔
      2 ≤ Nat.card {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩} := by
  rw [Φ.canonicalDivisor_starSubdivisionAlong_sub_pullback_nsmul hΦ hσ hσ0, FunLike.coe_smul,
    Pi.smul_apply, primeDivisor_apply_self, nsmul_eq_mul, mul_one, Int.natCast_pos]
  omega

end CanonicalAndDiscrepancy

end TauCeti.Toric.Fan

namespace TauCeti.Toric

section AffinePlaneWitnesses

/-- The maximal positive-quadrant cone `ℝ≥0²` of `affinePlaneFan`. -/
def affinePlaneMaxCone : affinePlaneFan.cones :=
  ⟨affineRayCone.prod affineRayCone, mem_affinePlaneFan_cones.2 ⟨_, _, .refl _, .refl _, rfl⟩⟩

/-- Underlying pointed cone of `affinePlaneMaxCone`. -/
@[simp] theorem coe_affinePlaneMaxCone :
    affinePlaneMaxCone.val = affineRayCone.prod affineRayCone := (rfl)

/-- The maximal cone of `affinePlaneFan` is nonzero. -/
theorem affinePlaneMaxCone_ne_bot : affinePlaneMaxCone.val ≠ ⊥ := fun h ↦ by
  have hmem : ((1, 1) : (Fin 1 → ℝ) × (Fin 1 → ℝ)) ∈ affinePlaneMaxCone.val := by
    change _ ∈ affineRayCone.prod affineRayCone; simp [Submodule.mem_prod]
  rw [h, Submodule.mem_bot] at hmem; exact one_ne_zero (congrArg Prod.fst hmem)

private lemma toricRay_affineRayCone_unique (r : ToricRay affineRayCone) :
    r.toPointedCone = affineRayCone := by
  refine le_antisymm r.val.isFaceOf.le ?_
  have h1 : (1 : Fin 1 → ℝ) ∈ r.toPointedCone := by
    by_contra h1not
    have hf := r.val.isFaceOf.eq_hull_inter_of_eq_hull affineRayCone_def
    rw [Set.singleton_inter_eq_empty.2 (by simpa using h1not)] at hf
    exact r.toPointedCone_ne_bot (by simpa using hf)
  exact affineRayCone_def.le.trans (Submodule.span_le.2 (Set.singleton_subset_iff.2 h1))

private lemma natCard_toricRay_affineRayCone : Nat.card (ToricRay affineRayCone) = 1 := by
  have _ := ToricRay.finite_of_fg isRegularCone_affineRayCone.toIsToricCone.fg
  let r₀ : ToricRay affineRayCone := ⟨⟨affineRayCone, .refl _⟩, by
    rw [affineRayCone_def]; exact PointedCone.finrank_span_coe_hull_singleton one_ne_zero⟩
  exact Nat.card_eq_one_iff_exists.2 ⟨r₀, fun r ↦
    ToricRay.toPointedCone_injective (toricRay_affineRayCone_unique r)⟩

/-- The positive quadrant `affinePlaneMaxCone` contains `2` rays of `affinePlaneFan`. -/
theorem card_rays_affinePlaneMaxCone :
    Nat.card {r : affinePlaneFan.Ray // r.toCone ≤ affinePlaneMaxCone} = 2 := by
  have _ := ToricRay.finite_of_fg isRegularCone_affineRayCone.toIsToricCone.fg
  have hsal := isRegularCone_affineRayCone.toIsToricCone.salient
  rw [Nat.card_congr (affinePlaneFan.rayEquiv affinePlaneMaxCone)]
  change Nat.card (ToricRay (affineRayCone.prod affineRayCone)) = 2
  rw [Nat.card_congr (ToricRay.prodSplit hsal hsal), Nat.card_sum, natCard_toricRay_affineRayCone]

/-- Star subdivision of `affinePlaneFan` along its maximal positive-quadrant cone produces
`affinePlaneBlowUpFan`. -/
theorem starSubdivisionAlong_affinePlaneMaxCone_eq :
    affinePlaneFan.starSubdivisionAlong isRegular_affinePlaneFan affinePlaneMaxCone.property =
      affinePlaneBlowUpFan := by
  classical
  have hQ : affineRayCone.prod affineRayCone ∈ affinePlaneFan.cones := affinePlaneMaxCone.property
  have hsal := isRegularCone_affineRayCone.toIsToricCone.salient
  let r₀ : ToricRay affineRayCone := ⟨⟨affineRayCone, .refl _⟩, by
    rw [affineRayCone_def]; exact PointedCone.finrank_span_coe_hull_singleton one_ne_zero⟩
  have hr₀_uniq : ∀ r : ToricRay affineRayCone, r = r₀ := fun r ↦
    ToricRay.toPointedCone_injective (toricRay_affineRayCone_unique r)
  let r₁ : ToricRay (affineRayCone.prod affineRayCone) := ToricRay.prodInl hsal r₀
  let r₂ : ToricRay (affineRayCone.prod affineRayCone) := ToricRay.prodInr hsal r₀
  have hgen₀ : primitiveGenerator (isIntegralLattice_intCast 1)
      isRegularCone_affineRayCone.toIsToricCone r₀ = 1 := by
    symm; apply (isPrimitiveGenerator_iff.2 ⟨?_, ?_⟩).eq_primitiveGenerator
    · change ((Int.castAddHom ℝ).compLeft (Fin 1)) (1 : Fin 1 → ℤ) ∈ affineRayCone
      rw [intCast_finOne_one, mem_affineRayCone_iff]; norm_num
    · simpa only [basisFun_finOne_eq_one] using (Pi.basisFun ℤ (Fin 1)).isPrimitive 0
  have hgen₁ : primitiveGenerator affinePlaneFan.lattice (affinePlaneFan.isToricCone hQ) r₁ =
      (1, 0) := ((IsPrimitiveGenerator.prodInl
    (hgen₀ ▸ isPrimitiveGenerator_primitiveGenerator _ _ r₀) hsal).eq_primitiveGenerator _ _).symm
  have hgen₂ : primitiveGenerator affinePlaneFan.lattice (affinePlaneFan.isToricCone hQ) r₂ =
      (0, 1) := ((IsPrimitiveGenerator.prodInr
    (hgen₀ ▸ isPrimitiveGenerator_primitiveGenerator _ _ r₀) hsal).eq_primitiveGenerator _ _).symm
  have hr₁₂ : r₁ ≠ r₂ := fun h ↦ one_ne_zero (congrArg (fun p : (Fin 1 → ℤ) × (Fin 1 → ℤ) ↦ p.1 0)
    (hgen₁.symm.trans ((congrArg (primitiveGenerator affinePlaneFan.lattice
      (affinePlaneFan.isToricCone hQ)) h).trans hgen₂)))
  have hray_all : ∀ r : ToricRay (affineRayCone.prod affineRayCone), r = r₁ ∨ r = r₂ := fun r ↦ by
    rcases hp : ToricRay.prodSplit hsal hsal r with a | b
    · left; rw [hr₀_uniq a] at hp; have hs := congrArg (ToricRay.prodSplit hsal hsal).symm hp
      rwa [(ToricRay.prodSplit hsal hsal).symm_apply_apply, ToricRay.prodSplit_symm_inl] at hs
    · right; rw [hr₀_uniq b] at hp; have hs := congrArg (ToricRay.prodSplit hsal hsal).symm hp
      rwa [(ToricRay.prodSplit hsal hsal).symm_apply_apply, ToricRay.prodSplit_symm_inr] at hs
  let A := ToricRay.faceFinset (PointedCone.IsFaceOf.refl (affineRayCone.prod affineRayCone))
    (affinePlaneFan.isToricCone hQ).fg
  have hA : A = {r₁, r₂} := by
    ext r; simp only [A, ToricRay.mem_faceFinset, r.val.isFaceOf.le, true_iff, Finset.mem_insert,
      Finset.mem_singleton]; exact hray_all r
  let g := starSubdivisionGenerator affinePlaneFan.lattice A (affinePlaneFan.isToricCone hQ)
  let i₂ := (((Int.castAddHom ℝ).compLeft (Fin 1)).prodMap ((Int.castAddHom ℝ).compLeft (Fin 1)))
  have hi_none : i₂ (g none) = (1, 1) := by
    change i₂ (starSubdivisionGenerator affinePlaneFan.lattice A _ none) = (1, 1)
    rw [starSubdivisionGenerator_none, hA, Finset.sum_pair hr₁₂, hgen₁, hgen₂]
    ext j <;> simp [i₂, intCast_finOne_one]
  have hi_r₁ : i₂ (g (some r₁)) = (1, 0) := by
    change i₂ (starSubdivisionGenerator affinePlaneFan.lattice A _ (some r₁)) = (1, 0)
    rw [starSubdivisionGenerator_some, hgen₁]; ext j <;> simp [i₂, intCast_finOne_one]
  have hi_r₂ : i₂ (g (some r₂)) = (0, 1) := by
    change i₂ (starSubdivisionGenerator affinePlaneFan.lattice A _ (some r₂)) = (0, 1)
    rw [starSubdivisionGenerator_some, hgen₂]; ext j <;> simp [i₂, intCast_finOne_one]
  have hcone_pair : ∀ {r : ToricRay (affineRayCone.prod affineRayCone)} {v : (Fin 1 → ℝ) × _},
      i₂ (g (some r)) = v →
      starSubdivisionCone affinePlaneFan.lattice A (affinePlaneFan.isToricCone hQ) {some r, none} =
        PointedCone.hull ℝ {v, (1, 1)} := fun {r v} hr ↦ by
    rw [starSubdivisionCone_def, Set.image_image]; congr 1; ext x
    change (∃ k ∈ ({some r, none} : Set _), i₂ (g k) = x) ↔ x ∈ ({v, (1, 1)} : Set _)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨k, rfl | rfl, rfl⟩; exacts [Or.inl hr, Or.inr hi_none],
      by rintro (rfl | rfl); exacts [⟨some r, Or.inl rfl, hr⟩, ⟨none, Or.inr rfl, hi_none⟩]⟩
  have hlower : starSubdivisionCone affinePlaneFan.lattice A (affinePlaneFan.isToricCone hQ)
      {some r₁, none} = affinePlaneBlowUpLowerCone :=
    (hcone_pair hi_r₁).trans affinePlaneBlowUpLowerCone_def.symm
  have hupper : starSubdivisionCone affinePlaneFan.lattice A (affinePlaneFan.isToricCone hQ)
      {some r₂, none} = affinePlaneBlowUpUpperCone :=
    (hcone_pair hi_r₂).trans affinePlaneBlowUpUpperCone_def.symm
  let Ψ := affinePlaneFan.starSubdivisionAlong isRegular_affinePlaneFan hQ
  have hlower_mem : affinePlaneBlowUpLowerCone ∈ Ψ.cones := by
    rw [← hlower, Fan.mem_starSubdivisionAlong_cones]
    exact Or.inr ⟨_, hQ, le_rfl, (Fan.mem_starSubdivision_cones _ _ _).2
      ⟨{some r₁, none}, ⟨r₂, (ToricRay.mem_faceFinset _ _).2 r₂.val.isFaceOf.le,
        by simp [hr₁₂.symm]⟩, rfl⟩⟩
  have hupper_mem : affinePlaneBlowUpUpperCone ∈ Ψ.cones := by
    rw [← hupper, Fan.mem_starSubdivisionAlong_cones]
    exact Or.inr ⟨_, hQ, le_rfl, (Fan.mem_starSubdivision_cones _ _ _).2
      ⟨{some r₂, none}, ⟨r₁, (ToricRay.mem_faceFinset _ _).2 r₁.val.isFaceOf.le,
        by simp [hr₁₂]⟩, rfl⟩⟩
  have hstar : ∀ C ∈ Ψ.cones, C ∈ (Fan.starSubdivision affinePlaneFan.lattice A
      (Fan.isRegular_iff.1 isRegular_affinePlaneFan _ hQ)).cones := fun C hC ↦ by
    rcases (Fan.mem_starSubdivisionAlong_cones _ _ _).1 hC with ⟨hCΦ, hnot_le⟩ | ⟨τ, hτ, hQτ, hCτ⟩
    · obtain ⟨σ₁, σ₂, h₁, h₂, rfl⟩ := mem_affinePlaneFan_cones.1 hCΦ
      exact Fan.mem_starSubdivision_cones_of_isFaceOf affinePlaneFan.lattice A
        (Fan.isRegular_iff.1 isRegular_affinePlaneFan _ hQ) (h₁.prod h₂)
        (ToricRay.exists_mem_faceFinset_not_le_of_not_le _ _
          (affinePlaneFan.isToricCone hQ).salient hnot_le)
    · have hτQ : τ = affineRayCone.prod affineRayCone := by
        obtain ⟨σ₁, σ₂, h₁, h₂, rfl⟩ := mem_affinePlaneFan_cones.1 hτ
        exact le_antisymm (fun x hx ↦ ⟨h₁.le hx.1, h₂.le hx.2⟩) hQτ
      subst hτQ; exact hCτ
  ext C; refine ⟨fun hC ↦ ?_, fun hC ↦ ?_⟩
  · obtain ⟨S, ⟨ρ₀, _, hρ₀S⟩, rfl⟩ := (Fan.mem_starSubdivision_cones _ _ _).1 (hstar C hC)
    rcases hray_all ρ₀ with rfl | rfl
    · have hsub : S ⊆ {some r₂, none} := fun k hk ↦ by
        cases k with
        | none => simp
        | some r => rcases hray_all r with rfl | rfl; exacts [(hρ₀S hk).elim, by simp]
      exact mem_affinePlaneBlowUpFan_cones.2 (Or.inr (Ψ.isFaceOf_of_le hupper_mem hC
        (hupper ▸ starSubdivisionCone_mono affinePlaneFan.lattice A _ hsub)))
    · have hsub : S ⊆ {some r₁, none} := fun k hk ↦ by
        cases k with
        | none => simp
        | some r => rcases hray_all r with rfl | rfl; exacts [by simp, (hρ₀S hk).elim]
      exact mem_affinePlaneBlowUpFan_cones.2 (Or.inl (Ψ.isFaceOf_of_le hlower_mem hC
        (hlower ▸ starSubdivisionCone_mono affinePlaneFan.lattice A _ hsub)))
  · rcases mem_affinePlaneBlowUpFan_cones.1 hC with hlow | hup
    · exact Ψ.mem_of_isFaceOf hlower_mem hlow
    · exact Ψ.mem_of_isFaceOf hupper_mem hup

/-- The distinguished ray of `affinePlaneFan` subdivided along `affinePlaneMaxCone` has underlying
cone `affinePlaneBlowUpDiagonalCone` (`ℝ≥0 · (1, 1)`). -/
theorem toCone_starSubdivisionAlongRay_affinePlaneMaxCone :
    ((affinePlaneFan.starSubdivisionAlongRay isRegular_affinePlaneFan affinePlaneMaxCone.property
      affinePlaneMaxCone_ne_bot).toCone : PointedCone ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ))) =
      affinePlaneBlowUpDiagonalCone := by
  let ρσ := affinePlaneFan.starSubdivisionAlongRay isRegular_affinePlaneFan
      affinePlaneMaxCone.property
    affinePlaneMaxCone_ne_bot
  have hmem : ρσ.toCone.val ∈ affinePlaneBlowUpFan.cones := by
    rw [← starSubdivisionAlong_affinePlaneMaxCone_eq]; exact ρσ.toCone.property
  have hsub := affinePlaneFan.starSubdivisionAlong_isSubdivision isRegular_affinePlaneFan
    affinePlaneMaxCone.property affinePlaneMaxCone_ne_bot
  have hL : affinePlaneBlowUpFan_isSubdivision.toFanHom.leastCone hmem =
      affineRayCone.prod affineRayCone := by
    refine le_antisymm (affinePlaneBlowUpFan_isSubdivision.toFanHom.leastCone_le hmem
      affinePlaneMaxCone.property ?_) ?_
    · rw [Fan.IsSubdivision.toFanHom_realMap, PointedCone.map_id]
      obtain ⟨τ, hτ, hle⟩ := affinePlaneBlowUpFan_isSubdivision.exists_cone_le hmem
      obtain ⟨σ₁, σ₂, h₁, h₂, rfl⟩ := mem_affinePlaneFan_cones.1 hτ
      exact hle.trans fun x hx ↦ ⟨h₁.le hx.1, h₂.le hx.2⟩
    · have hσL := (affinePlaneFan.starSubdivisionAlongRay_le_iff_le_leastCone
        isRegular_affinePlaneFan affinePlaneMaxCone.property affinePlaneMaxCone_ne_bot
            ρσ.toCone).1 le_rfl
      exact hσL.trans (hsub.toFanHom.leastCone_le ρσ.toCone.property
        (affinePlaneBlowUpFan_isSubdivision.toFanHom.leastCone_mem hmem) (by
          rw [Fan.IsSubdivision.toFanHom_realMap]
          simpa using affinePlaneBlowUpFan_isSubdivision.le_leastCone hmem))
  have hdiag_le := (leastCone_affinePlaneBlowUpFan_eq_iff hmem).1 hL
  let ρ' : affinePlaneBlowUpFan.Ray := ⟨⟨ρσ.toCone.val, hmem⟩, ρσ.property⟩
  have hcone_le : affinePlaneBlowUpDiagonalRay.toCone ≤ ρ'.toCone :=
    Subtype.coe_le_coe.1 (by simpa using hdiag_le)
  have heq := ToricRay.eq_of_toPointedCone_le (affinePlaneBlowUpFan.isToricCone hmem).salient
    (ν := Fan.Ray.toToricRay affinePlaneBlowUpFan affinePlaneBlowUpDiagonalRay ρ'.toCone hcone_le)
    (ρ := Fan.Ray.toToricRay affinePlaneBlowUpFan ρ' ρ'.toCone le_rfl)
    (by rw [Fan.Ray.toPointedCone_toToricRay, Fan.Ray.toPointedCone_toToricRay]; exact hcone_le)
  simpa only [Fan.Ray.toPointedCone_toToricRay, coe_toCone_affinePlaneBlowUpDiagonalRay] using
    (congrArg ToricRay.toPointedCone heq).symm

/-- Non-crepant witness: blowing up `affinePlaneFan` (`𝔸²`) at the origin along its maximal 2D
quadrant cone yields canonical discrepancy `1 • D_{ρ_σ}` (multiplicity `1` at the diagonal ray). -/
theorem canonicalDiscrepancy_affinePlaneMaxCone :
    ((affinePlaneFan.starSubdivisionAlong isRegular_affinePlaneFan
        affinePlaneMaxCone.property).canonicalDivisor -
      affinePlaneFan.starSubdivisionPullbackDivisor isRegular_affinePlaneFan
          affinePlaneMaxCone.property
        affinePlaneMaxCone_ne_bot affinePlaneFan.canonicalDivisor) =
      (affinePlaneFan.starSubdivisionAlong isRegular_affinePlaneFan
        affinePlaneMaxCone.property).primeDivisor
        (affinePlaneFan.starSubdivisionAlongRay isRegular_affinePlaneFan affinePlaneMaxCone.property
          affinePlaneMaxCone_ne_bot) ∧
    ((affinePlaneFan.starSubdivisionAlong isRegular_affinePlaneFan
        affinePlaneMaxCone.property).canonicalDivisor -
      affinePlaneFan.starSubdivisionPullbackDivisor isRegular_affinePlaneFan
          affinePlaneMaxCone.property
        affinePlaneMaxCone_ne_bot affinePlaneFan.canonicalDivisor)
        (affinePlaneFan.starSubdivisionAlongRay isRegular_affinePlaneFan affinePlaneMaxCone.property
          affinePlaneMaxCone_ne_bot) = 1 ∧
    (affinePlaneFan.starSubdivisionAlong isRegular_affinePlaneFan
        affinePlaneMaxCone.property).canonicalDivisor ≠
      affinePlaneFan.starSubdivisionPullbackDivisor isRegular_affinePlaneFan
          affinePlaneMaxCone.property
        affinePlaneMaxCone_ne_bot affinePlaneFan.canonicalDivisor := by
  have hdisc := affinePlaneFan.canonicalDivisor_starSubdivisionAlong_sub_pullback
    isRegular_affinePlaneFan affinePlaneMaxCone.property affinePlaneMaxCone_ne_bot
  rw [card_rays_affinePlaneMaxCone] at hdisc; norm_num at hdisc
  refine ⟨hdisc, by rw [hdisc, Fan.primeDivisor_apply_self], ?_⟩
  rw [ne_eq, affinePlaneFan.canonicalDivisor_starSubdivisionAlong_eq_pullback_iff
    isRegular_affinePlaneFan affinePlaneMaxCone.property affinePlaneMaxCone_ne_bot,
    card_rays_affinePlaneMaxCone]
  omega

/-- The first coordinate boundary ray cone `ℝ≥0 × {0}` of `affinePlaneFan`. -/
def affinePlaneFstRayCone : affinePlaneFan.cones :=
  ⟨affineRayCone.prod (⊥ : PointedCone ℝ (Fin 1 → ℝ)),
    mem_affinePlaneFan_cones.2 ⟨_, _, .refl _,
      isRegularCone_affineRayCone.toIsToricCone.salient.bot_isFaceOf, rfl⟩⟩

/-- Underlying pointed cone of `affinePlaneFstRayCone`. -/
@[simp] theorem coe_affinePlaneFstRayCone :
    affinePlaneFstRayCone.val = affineRayCone.prod (⊥ : PointedCone ℝ (Fin 1 → ℝ)) := (rfl)

/-- The first coordinate boundary ray cone of `affinePlaneFan` is nonzero. -/
theorem affinePlaneFstRayCone_ne_bot : affinePlaneFstRayCone.val ≠ ⊥ := fun h ↦ by
  have hmem : ((1, 0) : (Fin 1 → ℝ) × (Fin 1 → ℝ)) ∈ affinePlaneFstRayCone.val := by
    change _ ∈ affineRayCone.prod (⊥ : PointedCone ℝ (Fin 1 → ℝ)); simp [Submodule.mem_prod]
  rw [h, Submodule.mem_bot] at hmem; exact one_ne_zero (congrArg Prod.fst hmem)

/-- The boundary ray cone `affinePlaneFstRayCone` contains exactly `1` ray of `affinePlaneFan`. -/
theorem card_rays_affinePlaneFstRayCone :
    Nat.card {r : affinePlaneFan.Ray // r.toCone ≤ affinePlaneFstRayCone} = 1 := by
  have _ := ToricRay.finite_of_fg isRegularCone_affineRayCone.toIsToricCone.fg
  have hsal := isRegularCone_affineRayCone.toIsToricCone.salient
  have hsal_bot := (isToricCone_bot ((Int.castAddHom ℝ).compLeft (Fin 1))).salient
  rw [Nat.card_congr (affinePlaneFan.rayEquiv affinePlaneFstRayCone)]
  change Nat.card (ToricRay (affineRayCone.prod (⊥ : PointedCone ℝ (Fin 1 → ℝ)))) = 1
  rw [Nat.card_congr (ToricRay.prodSplit hsal hsal_bot), Nat.card_sum,
    natCard_toricRay_affineRayCone, Nat.card_eq_zero.2 (Or.inl inferInstance)]

/-- Crepant witness: subdividing `affinePlaneFan` along its 1D boundary ray `affinePlaneFstRayCone`
leaves the fan unchanged and has canonical discrepancy `0`. -/
theorem canonicalDiscrepancy_affinePlaneFstRayCone :
    affinePlaneFan.starSubdivisionAlong isRegular_affinePlaneFan affinePlaneFstRayCone.property =
      affinePlaneFan ∧
    (affinePlaneFan.starSubdivisionAlong isRegular_affinePlaneFan
        affinePlaneFstRayCone.property).canonicalDivisor -
      affinePlaneFan.starSubdivisionPullbackDivisor isRegular_affinePlaneFan
          affinePlaneFstRayCone.property
        affinePlaneFstRayCone_ne_bot affinePlaneFan.canonicalDivisor = 0 :=
  ⟨affinePlaneFan.starSubdivisionAlong_eq_self_of_card_rays_eq_one isRegular_affinePlaneFan
    affinePlaneFstRayCone.property card_rays_affinePlaneFstRayCone,
   sub_eq_zero.2 ((affinePlaneFan.canonicalDivisor_starSubdivisionAlong_eq_pullback_iff
    isRegular_affinePlaneFan affinePlaneFstRayCone.property affinePlaneFstRayCone_ne_bot).2
    card_rays_affinePlaneFstRayCone)⟩

end AffinePlaneWitnesses

end TauCeti.Toric
