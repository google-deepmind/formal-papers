module

public import PaperLib.Algebra.Lie.OuterDerivation.Complete

/-!
# Local Derivations and Local Automorphisms of Lie Algebras

This module develops foundational infrastructure for local derivations and local automorphisms of
Lie algebras over a commutative ring `R`, together with constructions of rank-one central
derivations, shear automorphisms, nilpotent derivation automorphisms `Id + D`, centralizer
composition of derivations, and explicit `[Nontrivial]` witnesses on the three-dimensional
Heisenberg Lie algebra `TauCeti.heisenberg`.

## Main declarations

* `LieDerivation.IsLocalDerivation`, `LieDerivation.IsProperLocalDerivation`: local and proper
  local Lie derivations, closure under `R`-linear operations and translation by global derivations,
  preservation of characteristic ideals, transport along `L ≃ₗ⁅R⁆ L'`, and abelian rigidity.
* `LieEquiv.IsLocalAutomorphism`, `LieEquiv.IsProperLocalAutomorphism`: local and proper local Lie
  automorphisms, closure under left/right composition with `LieEquiv`, injectivity, bijectivity in
  finite dimensions over a field, preservation of the center and lower central series, transport
  along `L ≃ₗ⁅R⁆ L'`, and abelian rigidity.
* `LieDerivation.exists_derivation_eq_of_range_le_center_iff`, `LieDerivation.rankOne`,
  `LieEquiv.rankOneShear`: characterization of central-valued derivations, rank-one central
  derivations, and rank-one central shear automorphisms.
* `LieDerivation.oneAddAut`, `LieDerivation.oneAddAut_apply`,
  `LieDerivation.oneAddAut_symm_apply`: nilpotent derivation automorphism `x ↦ x + D x` with
  explicit Neumann-series inverse for any derivation `D` with abelian image and `D ^ q = 0`.
* `LieModule.lie_mem_lowerCentralSeries_succ`, `LieDerivation.adCompOfRangeLeCentralizer`,
  `LieDerivation.adCompOfRangeLeCentralizer_mem_centralizer`: step inclusion in the lower central
  series and composition of `ad c` with a derivation landing in the centralizer of the derived
  ideal.
* `TauCeti.heisenbergZProj`, `TauCeti.isProperLocalDerivation_heisenbergZProj`,
  `TauCeti.heisenbergZToX`, `TauCeti.not_isLocalDerivation_heisenbergZToX`,
  `TauCeti.heisenbergReflectZ`, `TauCeti.isProperLocalAutomorphism_heisenbergReflectZ`,
  `TauCeti.not_isLocalAutomorphism_zero_heisenberg`: positive and negative witnesses on
  `TauCeti.heisenberg`.

## References

* Ivan Kaygorodov, Karimbergen Kudaybergenov, Inomjon Yuldashev, *Local derivations of
  semisimple Leibniz algebras*, arXiv:2202.00305 (2022) (source licensed under CC0 1.0).
-/

public section

/-! ### 1. Local Lie derivations and local Lie automorphisms -/

namespace LieDerivation
section LocalDerivation
variable {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [LieRing L'] [LieAlgebra R L']

/-- A linear endomorphism `Δ : L →ₗ[R] L` is a *local Lie derivation* if at every `x : L` it
agrees with some global Lie derivation `D : LieDerivation R L L`. -/
def IsLocalDerivation (Δ : L →ₗ[R] L) : Prop :=
  ∀ x : L, ∃ D : LieDerivation R L L, Δ x = D x

/-- A linear endomorphism `Δ : L →ₗ[R] L` is a *proper local Lie derivation* if it is a local Lie
derivation that is not equal to the underlying linear map of any global Lie derivation. -/
def IsProperLocalDerivation (Δ : L →ₗ[R] L) : Prop :=
  IsLocalDerivation Δ ∧ ¬ ∃ D : LieDerivation R L L, (D : L →ₗ[R] L) = Δ

@[simp, grind =] theorem isLocalDerivation_iff {Δ : L →ₗ[R] L} :
    IsLocalDerivation Δ ↔ ∀ x : L, ∃ D : LieDerivation R L L, Δ x = D x :=
  Iff.rfl

@[simp, grind =] theorem isProperLocalDerivation_iff {Δ : L →ₗ[R] L} :
    IsProperLocalDerivation Δ ↔
      IsLocalDerivation Δ ∧ ¬ ∃ D : LieDerivation R L L, (D : L →ₗ[R] L) = Δ :=
  Iff.rfl

/-- Every global Lie derivation is a local Lie derivation. -/
theorem isLocalDerivation_toLinearMap (D : LieDerivation R L L) :
    IsLocalDerivation (D : L →ₗ[R] L) :=
  fun _ ↦ ⟨D, rfl⟩

/-- No global Lie derivation is a proper local Lie derivation. -/
theorem not_isProperLocalDerivation_toLinearMap (D : LieDerivation R L L) :
    ¬ IsProperLocalDerivation (D : L →ₗ[R] L) :=
  fun h ↦ h.2 ⟨D, rfl⟩

/-- The zero linear endomorphism is a local Lie derivation. -/
theorem isLocalDerivation_zero : IsLocalDerivation (0 : L →ₗ[R] L) :=
  fun _ ↦ ⟨0, rfl⟩

/-- The sum of two local Lie derivations is a local Lie derivation. -/
theorem IsLocalDerivation.add {Δ₁ Δ₂ : L →ₗ[R] L}
    (h₁ : IsLocalDerivation Δ₁) (h₂ : IsLocalDerivation Δ₂) :
    IsLocalDerivation (Δ₁ + Δ₂) := fun x ↦ by
  obtain ⟨D₁, hD₁⟩ := h₁ x
  obtain ⟨D₂, hD₂⟩ := h₂ x
  exact ⟨D₁ + D₂, by simp [hD₁, hD₂]⟩

/-- The negation of a local Lie derivation is a local Lie derivation. -/
theorem IsLocalDerivation.neg {Δ : L →ₗ[R] L} (h : IsLocalDerivation Δ) :
    IsLocalDerivation (-Δ) := fun x ↦ by
  obtain ⟨D, hD⟩ := h x
  exact ⟨-D, by simp [hD]⟩

/-- The difference of two local Lie derivations is a local Lie derivation. -/
theorem IsLocalDerivation.sub {Δ₁ Δ₂ : L →ₗ[R] L}
    (h₁ : IsLocalDerivation Δ₁) (h₂ : IsLocalDerivation Δ₂) :
    IsLocalDerivation (Δ₁ - Δ₂) := by
  rw [sub_eq_add_neg]; exact h₁.add h₂.neg

/-- Any `R`-scalar multiple of a local Lie derivation is a local Lie derivation. -/
theorem IsLocalDerivation.smul (r : R) {Δ : L →ₗ[R] L} (h : IsLocalDerivation Δ) :
    IsLocalDerivation (r • Δ) := fun x ↦ by
  obtain ⟨D, hD⟩ := h x
  exact ⟨r • D, by simp [hD]⟩

/-- Subtracting a global Lie derivation from a local Lie derivation yields a local Lie
derivation. -/
theorem IsLocalDerivation.sub_derivation {Δ : L →ₗ[R] L} (h : IsLocalDerivation Δ)
    (D : LieDerivation R L L) : IsLocalDerivation (Δ - (D : L →ₗ[R] L)) :=
  h.sub (isLocalDerivation_toLinearMap D)

/-- Subtracting a global Lie derivation from a proper local Lie derivation preserves properness. -/
theorem IsProperLocalDerivation.sub_derivation {Δ : L →ₗ[R] L} (h : IsProperLocalDerivation Δ)
    (D : LieDerivation R L L) : IsProperLocalDerivation (Δ - (D : L →ₗ[R] L)) := by
  refine ⟨h.1.sub_derivation D, fun ⟨D', hD'⟩ ↦ h.2 ⟨D' + D, ?_⟩⟩
  ext x
  have hx := LinearMap.congr_fun hD' x
  simp only [coe_add_linearMap, LinearMap.add_apply, LinearMap.sub_apply, coeFn_coe] at hx ⊢
  rw [hx, sub_add_cancel]

/-- Every local Lie derivation preserves every characteristic Lie ideal of `L`. -/
theorem IsLocalDerivation.map_mem_of_isCharacteristic {Δ : L →ₗ[R] L} (hΔ : IsLocalDerivation Δ)
    (I : LieIdeal R L) [I.IsCharacteristic] {x : L} (hx : x ∈ I) : Δ x ∈ I := by
  obtain ⟨D, hD⟩ := hΔ x
  rw [hD]; exact I.apply_mem_of_isCharacteristic D hx

private lemma isLocalDerivation_conj_of_isLocalDerivation (e : L ≃ₗ⁅R⁆ L') {Δ : L →ₗ[R] L}
    (hΔ : IsLocalDerivation Δ) : IsLocalDerivation (e.toLinearEquiv.conj Δ) := fun y ↦ by
  obtain ⟨D, hD⟩ := hΔ (e.symm y)
  refine ⟨e.derivationCongr D, ?_⟩
  rw [LieEquiv.derivationCongr_apply]
  change e (Δ (e.symm y)) = e (D (e.symm y))
  rw [hD]

/-- Transport of `LieDerivation.IsLocalDerivation` along an `R`-Lie algebra isomorphism
`e : L ≃ₗ⁅R⁆ L'`. -/
theorem isLocalDerivation_conj_iff (e : L ≃ₗ⁅R⁆ L') (Δ : L →ₗ[R] L) :
    IsLocalDerivation (e.toLinearEquiv.conj Δ) ↔ IsLocalDerivation Δ := by
  refine ⟨fun h ↦ ?_, isLocalDerivation_conj_of_isLocalDerivation e⟩
  have h' := isLocalDerivation_conj_of_isLocalDerivation e.symm h
  have hEq : e.symm.toLinearEquiv.conj (e.toLinearEquiv.conj Δ) = Δ := by
    ext x
    change e.symm (e (Δ (e.symm (e x)))) = Δ x
    rw [e.symm_apply_apply, e.symm_apply_apply]
  rwa [hEq] at h'

/-- Transport of `LieDerivation.IsProperLocalDerivation` along an `R`-Lie algebra isomorphism
`e : L ≃ₗ⁅R⁆ L'`. -/
theorem isProperLocalDerivation_conj_iff (e : L ≃ₗ⁅R⁆ L') (Δ : L →ₗ[R] L) :
    IsProperLocalDerivation (e.toLinearEquiv.conj Δ) ↔ IsProperLocalDerivation Δ := by
  rw [isProperLocalDerivation_iff, isProperLocalDerivation_iff, isLocalDerivation_conj_iff]
  refine and_congr_right fun _ ↦ not_congr ⟨?_, ?_⟩
  · rintro ⟨D', hD'⟩
    refine ⟨e.symm.derivationCongr D', ?_⟩
    ext x
    have hx : D' (e x) = e (Δ (e.symm (e x))) := LinearMap.congr_fun hD' (e x)
    rw [coeFn_coe, LieEquiv.derivationCongr_apply]
    change e.symm (D' (e x)) = Δ x
    rw [hx, e.symm_apply_apply, e.symm_apply_apply]
  · rintro ⟨D, hD⟩
    refine ⟨e.derivationCongr D, ?_⟩
    ext y
    have hy : D (e.symm y) = Δ (e.symm y) := LinearMap.congr_fun hD (e.symm y)
    rw [coeFn_coe, LieEquiv.derivationCongr_apply]
    change e (D (e.symm y)) = e (Δ (e.symm y))
    rw [hy]

/-- On an abelian Lie algebra `L`, every `R`-linear endomorphism is a global Lie derivation. -/
theorem exists_derivation_eq_of_isLieAbelian [IsLieAbelian L] (T : L →ₗ[R] L) :
    ∃ D : LieDerivation R L L, (D : L →ₗ[R] L) = T :=
  ⟨⟨T, fun a b ↦ by simp [trivial_lie_zero]⟩, rfl⟩

/-- On an abelian Lie algebra `L`, every `R`-linear endomorphism is a local Lie derivation. -/
theorem isLocalDerivation_of_isLieAbelian [IsLieAbelian L] (T : L →ₗ[R] L) :
    IsLocalDerivation T := by
  obtain ⟨D, rfl⟩ := exists_derivation_eq_of_isLieAbelian T
  exact isLocalDerivation_toLinearMap D

/-- An abelian Lie algebra admits no proper local Lie derivations. -/
theorem not_isProperLocalDerivation_of_isLieAbelian [IsLieAbelian L] (Δ : L →ₗ[R] L) :
    ¬ IsProperLocalDerivation Δ :=
  fun h ↦ h.2 (exists_derivation_eq_of_isLieAbelian Δ)

end LocalDerivation
end LieDerivation

namespace LieEquiv
section LocalAutomorphism
variable {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [LieRing L'] [LieAlgebra R L']

/-- A linear endomorphism `Φ : L →ₗ[R] L` is a *local Lie automorphism* if at every `x : L` it
agrees with some global Lie algebra automorphism `φ : L ≃ₗ⁅R⁆ L`. -/
def IsLocalAutomorphism (Φ : L →ₗ[R] L) : Prop :=
  ∀ x : L, ∃ φ : L ≃ₗ⁅R⁆ L, Φ x = φ x

/-- A linear endomorphism `Φ : L →ₗ[R] L` is a *proper local Lie automorphism* if it is a local Lie
automorphism that is not the underlying linear map of any global Lie algebra automorphism. -/
def IsProperLocalAutomorphism (Φ : L →ₗ[R] L) : Prop :=
  IsLocalAutomorphism Φ ∧ ¬ ∃ φ : L ≃ₗ⁅R⁆ L, φ.toLinearEquiv.toLinearMap = Φ

@[simp, grind =] theorem isLocalAutomorphism_iff {Φ : L →ₗ[R] L} :
    IsLocalAutomorphism Φ ↔ ∀ x : L, ∃ φ : L ≃ₗ⁅R⁆ L, Φ x = φ x :=
  Iff.rfl

@[simp, grind =] theorem isProperLocalAutomorphism_iff {Φ : L →ₗ[R] L} :
    IsProperLocalAutomorphism Φ ↔
      IsLocalAutomorphism Φ ∧ ¬ ∃ φ : L ≃ₗ⁅R⁆ L, φ.toLinearEquiv.toLinearMap = Φ :=
  Iff.rfl

/-- Every global Lie algebra automorphism is a local Lie automorphism. -/
theorem isLocalAutomorphism_toLinearMap (φ : L ≃ₗ⁅R⁆ L) :
    IsLocalAutomorphism φ.toLinearEquiv.toLinearMap :=
  fun _ ↦ ⟨φ, rfl⟩

/-- No global Lie algebra automorphism is a proper local Lie automorphism. -/
theorem not_isProperLocalAutomorphism_toLinearMap (φ : L ≃ₗ⁅R⁆ L) :
    ¬ IsProperLocalAutomorphism φ.toLinearEquiv.toLinearMap :=
  fun h ↦ h.2 ⟨φ, rfl⟩

/-- The identity linear map is a local Lie automorphism. -/
theorem isLocalAutomorphism_id : IsLocalAutomorphism (LinearMap.id : L →ₗ[R] L) :=
  fun _ ↦ ⟨LieEquiv.refl, rfl⟩

/-- Right composition of a local Lie automorphism with a global Lie automorphism is a local Lie
automorphism. -/
theorem IsLocalAutomorphism.comp_lieEquiv {Φ : L →ₗ[R] L} (hΦ : IsLocalAutomorphism Φ)
    (ψ : L ≃ₗ⁅R⁆ L) : IsLocalAutomorphism (Φ.comp ψ.toLinearEquiv.toLinearMap) := fun x ↦ by
  obtain ⟨φ, hφ⟩ := hΦ (ψ x)
  exact ⟨ψ.trans φ, by simpa using hφ⟩

/-- Left composition of a local Lie automorphism with a global Lie automorphism is a local Lie
automorphism. -/
theorem IsLocalAutomorphism.lieEquiv_comp {Φ : L →ₗ[R] L} (hΦ : IsLocalAutomorphism Φ)
    (ψ : L ≃ₗ⁅R⁆ L) : IsLocalAutomorphism (ψ.toLinearEquiv.toLinearMap.comp Φ) := fun x ↦ by
  obtain ⟨φ, hφ⟩ := hΦ x
  exact ⟨φ.trans ψ, by simpa using congrArg ψ hφ⟩

/-- Right composition of a proper local Lie automorphism with a global Lie automorphism remains
proper. -/
theorem IsProperLocalAutomorphism.comp_lieEquiv {Φ : L →ₗ[R] L} (hΦ : IsProperLocalAutomorphism Φ)
    (ψ : L ≃ₗ⁅R⁆ L) : IsProperLocalAutomorphism (Φ.comp ψ.toLinearEquiv.toLinearMap) := by
  refine ⟨hΦ.1.comp_lieEquiv ψ, fun ⟨φ, hφ⟩ ↦ hΦ.2 ⟨ψ.symm.trans φ, ?_⟩⟩
  ext x
  simpa using LinearMap.congr_fun hφ (ψ.symm x)

/-- Left composition of a proper local Lie automorphism with a global Lie automorphism remains
proper. -/
theorem IsProperLocalAutomorphism.lieEquiv_comp {Φ : L →ₗ[R] L} (hΦ : IsProperLocalAutomorphism Φ)
    (ψ : L ≃ₗ⁅R⁆ L) : IsProperLocalAutomorphism (ψ.toLinearEquiv.toLinearMap.comp Φ) := by
  refine ⟨hΦ.1.lieEquiv_comp ψ, fun ⟨φ, hφ⟩ ↦ hΦ.2 ⟨φ.trans ψ.symm, ?_⟩⟩
  ext x
  simpa using congrArg ψ.symm (LinearMap.congr_fun hφ x)

/-- Every local Lie automorphism is injective. -/
theorem IsLocalAutomorphism.injective {Φ : L →ₗ[R] L} (hΦ : IsLocalAutomorphism Φ) :
    Function.Injective Φ := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨φ, hφ⟩ := hΦ x
  exact φ.injective (show φ x = φ 0 by rw [← hφ, hx, map_zero])

/-- Every local Lie automorphism preserves the center of `L`. -/
theorem IsLocalAutomorphism.map_mem_center {Φ : L →ₗ[R] L} (hΦ : IsLocalAutomorphism Φ)
    {z : L} (hz : z ∈ LieAlgebra.center R L) : Φ z ∈ LieAlgebra.center R L := by
  obtain ⟨φ, hφ⟩ := hΦ z
  rw [hφ, LieModule.mem_maxTrivSubmodule]
  intro y
  rw [← φ.apply_symm_apply y, ← φ.map_lie, hz (φ.symm y), map_zero]

/-- Every local Lie automorphism preserves every term of the lower central series of `L`. -/
theorem IsLocalAutomorphism.map_mem_lowerCentralSeries {Φ : L →ₗ[R] L} (hΦ : IsLocalAutomorphism Φ)
    {k : ℕ} {x : L} (hx : x ∈ LieModule.lowerCentralSeries R L L k) :
    Φ x ∈ LieModule.lowerCentralSeries R L L k := by
  obtain ⟨φ, hφ⟩ := hΦ x
  rw [hφ]
  have hle := lieModule_lcs_map_le (f := φ.toLieHom) (g := φ.toLinearEquiv.toLinearMap)
    (fun a b ↦ (φ.map_lie a b).symm) k
  exact hle (Submodule.mem_map_of_mem hx)

private lemma isLocalAutomorphism_conj_of_isLocalAutomorphism (e : L ≃ₗ⁅R⁆ L') {Φ : L →ₗ[R] L}
    (hΦ : IsLocalAutomorphism Φ) : IsLocalAutomorphism (e.toLinearEquiv.conj Φ) := fun y ↦ by
  obtain ⟨φ, hφ⟩ := hΦ (e.symm y)
  refine ⟨e.symm.trans (φ.trans e), ?_⟩
  change e (Φ (e.symm y)) = e (φ (e.symm y))
  rw [hφ]

/-- Transport of `LieEquiv.IsLocalAutomorphism` along an `R`-Lie algebra isomorphism
`e : L ≃ₗ⁅R⁆ L'`. -/
theorem isLocalAutomorphism_conj_iff (e : L ≃ₗ⁅R⁆ L') (Φ : L →ₗ[R] L) :
    IsLocalAutomorphism (e.toLinearEquiv.conj Φ) ↔ IsLocalAutomorphism Φ := by
  refine ⟨fun h ↦ ?_, isLocalAutomorphism_conj_of_isLocalAutomorphism e⟩
  have h' := isLocalAutomorphism_conj_of_isLocalAutomorphism e.symm h
  have hEq : e.symm.toLinearEquiv.conj (e.toLinearEquiv.conj Φ) = Φ := by
    ext x
    change e.symm (e (Φ (e.symm (e x)))) = Φ x
    rw [e.symm_apply_apply, e.symm_apply_apply]
  rwa [hEq] at h'

/-- Transport of `LieEquiv.IsProperLocalAutomorphism` along an `R`-Lie algebra isomorphism
`e : L ≃ₗ⁅R⁆ L'`. -/
theorem isProperLocalAutomorphism_conj_iff (e : L ≃ₗ⁅R⁆ L') (Φ : L →ₗ[R] L) :
    IsProperLocalAutomorphism (e.toLinearEquiv.conj Φ) ↔ IsProperLocalAutomorphism Φ := by
  rw [isProperLocalAutomorphism_iff, isProperLocalAutomorphism_iff, isLocalAutomorphism_conj_iff]
  refine and_congr_right fun _ ↦ not_congr ⟨?_, ?_⟩
  · rintro ⟨ψ, hψ⟩
    refine ⟨e.trans (ψ.trans e.symm), ?_⟩
    ext x
    have hx : ψ (e x) = e (Φ (e.symm (e x))) := LinearMap.congr_fun hψ (e x)
    change e.symm (ψ (e x)) = Φ x
    rw [hx, e.symm_apply_apply, e.symm_apply_apply]
  · rintro ⟨φ, hφ⟩
    refine ⟨e.symm.trans (φ.trans e), ?_⟩
    ext y
    have hy : φ (e.symm y) = Φ (e.symm y) := LinearMap.congr_fun hφ (e.symm y)
    change e (φ (e.symm y)) = e (Φ (e.symm y))
    rw [hy]

/-- On an abelian Lie algebra `L`, any `R`-linear automorphism promotes to an `R`-Lie algebra
automorphism. -/
def ofLinearEquivOfIsLieAbelian [IsLieAbelian L] (e : L ≃ₗ[R] L) : L ≃ₗ⁅R⁆ L where
  __ := e
  map_lie' := by simp [trivial_lie_zero]

@[simp, grind =] theorem ofLinearEquivOfIsLieAbelian_apply [IsLieAbelian L]
    (e : L ≃ₗ[R] L) (x : L) : ofLinearEquivOfIsLieAbelian e x = e x :=
  (rfl)

@[simp, grind =] theorem ofLinearEquivOfIsLieAbelian_symm_apply [IsLieAbelian L]
    (e : L ≃ₗ[R] L) (x : L) : (ofLinearEquivOfIsLieAbelian e).symm x = e.symm x :=
  (rfl)

end LocalAutomorphism

section FiniteDimensionalLocalAutomorphism
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]

/-- Every local Lie automorphism of a finite-dimensional Lie algebra over a field is bijective. -/
theorem IsLocalAutomorphism.bijective {Φ : L →ₗ[K] L} (hΦ : IsLocalAutomorphism Φ) :
    Function.Bijective Φ :=
  ⟨hΦ.injective, LinearMap.injective_iff_surjective.mp hΦ.injective⟩

/-- Every local Lie automorphism of a finite-dimensional Lie algebra over a field is surjective. -/
theorem IsLocalAutomorphism.surjective {Φ : L →ₗ[K] L} (hΦ : IsLocalAutomorphism Φ) :
    Function.Surjective Φ :=
  hΦ.bijective.2

/-- Every local Lie automorphism of a finite-dimensional abelian Lie algebra over a field is a
global Lie algebra automorphism. -/
theorem IsLocalAutomorphism.exists_lieEquiv_of_isLieAbelian [IsLieAbelian L]
    {Φ : L →ₗ[K] L} (hΦ : IsLocalAutomorphism Φ) :
    ∃ φ : L ≃ₗ⁅K⁆ L, φ.toLinearEquiv.toLinearMap = Φ :=
  ⟨ofLinearEquivOfIsLieAbelian (LinearEquiv.ofBijective Φ hΦ.bijective), by ext x; rfl⟩

/-- A finite-dimensional abelian Lie algebra over a field admits no proper local Lie
automorphisms. -/
theorem not_isProperLocalAutomorphism_of_isLieAbelian [IsLieAbelian L] (Φ : L →ₗ[K] L) :
    ¬ IsProperLocalAutomorphism Φ :=
  fun h ↦ h.2 h.1.exists_lieEquiv_of_isLieAbelian

end FiniteDimensionalLocalAutomorphism
end LieEquiv

/-! ### 2. Central-image maps, rank-one derivations, and shear automorphisms -/

namespace LieModule
section LowerCentralStep
variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M]

/-- Bracketing any element `m` of `lowerCentralSeries R L M k` with `c : L` lands in
`lowerCentralSeries R L M (k + 1)`. -/
theorem lie_mem_lowerCentralSeries_succ {k : ℕ} (c : L) {m : M}
    (hm : m ∈ lowerCentralSeries R L M k) :
    ⁅c, m⁆ ∈ lowerCentralSeries R L M (k + 1) := by
  rw [lowerCentralSeries_succ]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top c) hm

end LowerCentralStep
end LieModule

namespace LieDerivation
section CentralMaps
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- **Characterization of central-valued derivations**: an `R`-linear map `T : L →ₗ[R] L` whose
image lies in `LieAlgebra.center R L` is a Lie derivation if and only if it vanishes on the derived
ideal `LieModule.lowerCentralSeries R L L 1`. -/
theorem exists_derivation_eq_of_range_le_center_iff {T : L →ₗ[R] L}
    (hT : ∀ x : L, T x ∈ LieAlgebra.center R L) :
    (∃ D : LieDerivation R L L, (D : L →ₗ[R] L) = T) ↔
      ∀ x ∈ LieModule.lowerCentralSeries R L L 1, T x = 0 := by
  constructor
  · rintro ⟨D, rfl⟩ x hx
    have hle : (LieModule.lowerCentralSeries R L L 1).toSubmodule ≤ LinearMap.ker (D : L →ₗ[R] L) :=
      by
      rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span',
        Submodule.span_le]
      rintro _ ⟨a, -, b, -, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, coeFn_coe, apply_lie_eq_sub, ← coeFn_coe D,
        hT b a, hT a b, sub_self]
    exact LinearMap.mem_ker.mp (hle hx)
  · intro hvan
    refine ⟨⟨T, fun a b ↦ ?_⟩, rfl⟩
    have hab : ⁅a, b⁆ ∈ LieModule.lowerCentralSeries R L L 1 :=
      LieModule.lie_mem_lowerCentralSeries_succ a (LieSubmodule.mem_top b)
    rw [hvan ⁅a, b⁆ hab, hT b a, hT a b, sub_self]

/-- The rank-one central Lie derivation `x ↦ f x • z` associated to a linear functional
`f : Module.Dual R L` vanishing on the derived ideal `LieModule.lowerCentralSeries R L L 1` and a
central element `z ∈ LieAlgebra.center R L`. -/
def rankOne (f : Module.Dual R L) (z : L)
    (hf : ∀ x ∈ LieModule.lowerCentralSeries R L L 1, f x = 0)
    (hz : z ∈ LieAlgebra.center R L) : LieDerivation R L L where
  toLinearMap := f.smulRight z
  leibniz' a b := by
    have hab : ⁅a, b⁆ ∈ LieModule.lowerCentralSeries R L L 1 :=
      LieModule.lie_mem_lowerCentralSeries_succ a (LieSubmodule.mem_top b)
    change f ⁅a, b⁆ • z = ⁅a, f b • z⁆ - ⁅b, f a • z⁆
    rw [hf ⁅a, b⁆ hab, zero_smul, lie_smul, lie_smul, hz a, hz b, smul_zero, smul_zero, sub_self]

/-- Unfolded underlying linear map of `LieDerivation.rankOne`. -/
theorem rankOne_def (f : Module.Dual R L) (z : L)
    (hf : ∀ x ∈ LieModule.lowerCentralSeries R L L 1, f x = 0)
    (hz : z ∈ LieAlgebra.center R L) :
    (rankOne f z hf hz : L →ₗ[R] L) = f.smulRight z :=
  (rfl)

@[simp, grind =] theorem rankOne_apply (f : Module.Dual R L) (z : L)
    (hf : ∀ x ∈ LieModule.lowerCentralSeries R L L 1, f x = 0)
    (hz : z ∈ LieAlgebra.center R L) (x : L) :
    rankOne f z hf hz x = f x • z :=
  (rfl)

end CentralMaps
end LieDerivation

namespace LieEquiv
section RankOneShear
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The rank-one central shear automorphism `x ↦ x + f x • z` (with inverse `x ↦ x - f x • z`)
associated to `f : Module.Dual R L` vanishing on `LieModule.lowerCentralSeries R L L 1` and on a
central element `z ∈ LieAlgebra.center R L`. -/
def rankOneShear (f : Module.Dual R L) (z : L)
    (hf : ∀ x ∈ LieModule.lowerCentralSeries R L L 1, f x = 0)
    (hz : z ∈ LieAlgebra.center R L) (hfz : f z = 0) : L ≃ₗ⁅R⁆ L where
  toFun x := x + f x • z
  invFun x := x - f x • z
  map_add' x y := by rw [map_add, add_smul]; abel
  map_smul' r x := by rw [map_smul, smul_eq_mul, mul_smul, smul_add]; rfl
  map_lie' {x y} := by
    have hxy : ⁅x, y⁆ ∈ LieModule.lowerCentralSeries R L L 1 :=
      LieModule.lie_mem_lowerCentralSeries_succ x (LieSubmodule.mem_top y)
    have hzy : ⁅z, y⁆ = 0 := by rw [← lie_skew z y, hz y, neg_zero]
    rw [hf ⁅x, y⁆ hxy, zero_smul, add_zero, add_lie, lie_add, lie_add, lie_smul, lie_smul,
      smul_lie, smul_lie, hz x, hzy, hz z, smul_zero, smul_zero, smul_zero,
      add_zero, add_zero, add_zero]
  left_inv x := by
    simp only [map_add, map_smul, smul_eq_mul, hfz, mul_zero, add_zero, add_sub_cancel_right]
  right_inv x := by
    simp only [map_sub, map_smul, smul_eq_mul, hfz, mul_zero, sub_zero, sub_add_cancel]

@[simp, grind =] theorem rankOneShear_apply (f : Module.Dual R L) (z : L)
    (hf : ∀ x ∈ LieModule.lowerCentralSeries R L L 1, f x = 0)
    (hz : z ∈ LieAlgebra.center R L) (hfz : f z = 0) (x : L) :
    rankOneShear f z hf hz hfz x = x + f x • z :=
  (rfl)

@[simp, grind =] theorem rankOneShear_symm_apply (f : Module.Dual R L) (z : L)
    (hf : ∀ x ∈ LieModule.lowerCentralSeries R L L 1, f x = 0)
    (hz : z ∈ LieAlgebra.center R L) (hfz : f z = 0) (x : L) :
    (rankOneShear f z hf hz hfz).symm x = x - f x • z :=
  (rfl)

end RankOneShear
end LieEquiv

/-! ### 3. Nilpotent derivation automorphism `Id + D` -/

namespace LieDerivation
section NilpotentAut
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- **Nilpotent derivation automorphism**: if `D : LieDerivation R L L` has abelian image
(`∀ a b, ⁅D a, D b⁆ = 0`) and satisfies `(D : Module.End R L) ^ q = 0` for some `q : ℕ`, then
`x ↦ x + D x` is an `R`-Lie algebra automorphism of `L` with Neumann-series inverse
`x ↦ (∑ i ∈ Finset.range q, (-(D : Module.End R L)) ^ i) x`. -/
def oneAddAut (D : LieDerivation R L L) (q : ℕ)
    (hcomm : ∀ a b : L, ⁅D a, D b⁆ = 0)
    (hnilp : (D : Module.End R L) ^ q = 0) : L ≃ₗ⁅R⁆ L where
  toLinearMap := (1 : Module.End R L) + (D : Module.End R L)
  invFun x := (∑ i ∈ Finset.range q, (-(D : Module.End R L)) ^ i) x
  map_lie' {a b} := by
    change ⁅a, b⁆ + D ⁅a, b⁆ = ⁅a + D a, b + D b⁆
    rw [apply_lie_eq_add, add_lie, lie_add, lie_add, hcomm a b, add_zero, add_assoc]
  left_inv x := by
    have hpow : (-(D : Module.End R L)) ^ q = 0 := by rw [neg_pow, hnilp, mul_zero]
    have hmul : (∑ i ∈ Finset.range q, (-(D : Module.End R L)) ^ i) *
        ((1 : Module.End R L) + (D : Module.End R L)) = 1 := by
      simpa [sub_neg_eq_add, hpow] using geom_sum_mul_neg (-(D : Module.End R L)) q
    change ((∑ i ∈ Finset.range q, (-(D : Module.End R L)) ^ i) *
      ((1 : Module.End R L) + (D : Module.End R L))) x = x
    rw [hmul]; rfl
  right_inv x := by
    have hpow : (-(D : Module.End R L)) ^ q = 0 := by rw [neg_pow, hnilp, mul_zero]
    have hmul : ((1 : Module.End R L) + (D : Module.End R L)) *
        (∑ i ∈ Finset.range q, (-(D : Module.End R L)) ^ i) = 1 := by
      simpa [sub_neg_eq_add, hpow] using mul_neg_geom_sum (-(D : Module.End R L)) q
    change (((1 : Module.End R L) + (D : Module.End R L)) *
      (∑ i ∈ Finset.range q, (-(D : Module.End R L)) ^ i)) x = x
    rw [hmul]; rfl

@[simp, grind =] theorem oneAddAut_apply (D : LieDerivation R L L) (q : ℕ)
    (hcomm : ∀ a b : L, ⁅D a, D b⁆ = 0) (hnilp : (D : Module.End R L) ^ q = 0) (x : L) :
    oneAddAut D q hcomm hnilp x = x + D x :=
  (rfl)

@[simp, grind =] theorem oneAddAut_symm_apply (D : LieDerivation R L L) (q : ℕ)
    (hcomm : ∀ a b : L, ⁅D a, D b⁆ = 0) (hnilp : (D : Module.End R L) ^ q = 0) (x : L) :
    (oneAddAut D q hcomm hnilp).symm x =
      (∑ i ∈ Finset.range q, (-(D : Module.End R L)) ^ i) x :=
  (rfl)

/-- A rank-one shear automorphism `LieEquiv.rankOneShear` coincides with `oneAddAut` at exponent `2`
applied to `LieDerivation.rankOne`. -/
theorem oneAddAut_rankOne_eq_rankOneShear (f : Module.Dual R L) (z : L)
    (hf : ∀ x ∈ LieModule.lowerCentralSeries R L L 1, f x = 0)
    (hz : z ∈ LieAlgebra.center R L) (hfz : f z = 0) :
    oneAddAut (rankOne f z hf hz) 2
      (fun a b ↦ by rw [rankOne_apply, rankOne_apply, lie_smul, hz, smul_zero])
      (by ext x; simp [pow_two, hfz]) =
      LieEquiv.rankOneShear f z hf hz hfz := by
  ext x; rfl

end NilpotentAut
end LieDerivation

/-! ### 4. Centralizer composition property -/

namespace LieDerivation
section CentralizerComp
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- **Centralizer composition**: if a derivation `D : LieDerivation R L L` takes values in the
centralizer of the derived ideal `LieIdeal.centralizer (LieModule.lowerCentralSeries R L L 1)`,
then for any `c : L` the composite `x ↦ ⁅c, D x⁆` is again a Lie derivation of `L`. -/
def adCompOfRangeLeCentralizer (D : LieDerivation R L L)
    (hD : ∀ x : L, D x ∈ LieIdeal.centralizer (LieModule.lowerCentralSeries R L L 1)) (c : L) :
    LieDerivation R L L where
  toLinearMap := (LieAlgebra.ad R L c).comp D.toLinearMap
  leibniz' a b := by
    change ⁅c, D ⁅a, b⁆⁆ = ⁅a, ⁅c, D b⁆⁆ - ⁅b, ⁅c, D a⁆⁆
    have hca : ⁅c, a⁆ ∈ LieModule.lowerCentralSeries R L L 1 :=
      LieModule.lie_mem_lowerCentralSeries_succ c (LieSubmodule.mem_top a)
    have hcb : ⁅c, b⁆ ∈ LieModule.lowerCentralSeries R L L 1 :=
      LieModule.lie_mem_lowerCentralSeries_succ c (LieSubmodule.mem_top b)
    have h1 : ⁅⁅c, a⁆, D b⁆ = 0 := LieIdeal.lie_eq_zero_of_mem_of_mem_centralizer hca (hD b)
    have h2 : ⁅⁅c, b⁆, D a⁆ = 0 := LieIdeal.lie_eq_zero_of_mem_of_mem_centralizer hcb (hD a)
    rw [D.apply_lie_eq_sub, lie_sub, leibniz_lie c a (D b), leibniz_lie c b (D a), h1, h2,
      zero_add, zero_add]

/-- Unfolded underlying linear map of `LieDerivation.adCompOfRangeLeCentralizer`. -/
theorem adCompOfRangeLeCentralizer_def (D : LieDerivation R L L)
    (hD : ∀ x : L, D x ∈ LieIdeal.centralizer (LieModule.lowerCentralSeries R L L 1)) (c : L) :
    (adCompOfRangeLeCentralizer D hD c : L →ₗ[R] L) = (LieAlgebra.ad R L c).comp D.toLinearMap :=
  (rfl)

@[simp, grind =] theorem adCompOfRangeLeCentralizer_apply (D : LieDerivation R L L)
    (hD : ∀ x : L, D x ∈ LieIdeal.centralizer (LieModule.lowerCentralSeries R L L 1)) (c x : L) :
    adCompOfRangeLeCentralizer D hD c x = ⁅c, D x⁆ :=
  (rfl)

/-- The composite derivation `adCompOfRangeLeCentralizer D hD c` again takes values in
`LieIdeal.centralizer (LieModule.lowerCentralSeries R L L 1)`. -/
theorem adCompOfRangeLeCentralizer_mem_centralizer (D : LieDerivation R L L)
    (hD : ∀ x : L, D x ∈ LieIdeal.centralizer (LieModule.lowerCentralSeries R L L 1)) (c x : L) :
    adCompOfRangeLeCentralizer D hD c x ∈
      LieIdeal.centralizer (LieModule.lowerCentralSeries R L L 1) :=
  (LieIdeal.centralizer (LieModule.lowerCentralSeries R L L 1)).lie_mem (hD x)

/-- If `D` takes values in `lowerCentralSeries R L L k`, then `adCompOfRangeLeCentralizer D hD c`
takes values in `lowerCentralSeries R L L (k + 1)`. -/
theorem adCompOfRangeLeCentralizer_mem_lowerCentralSeries_succ (D : LieDerivation R L L)
    (hD : ∀ x : L, D x ∈ LieIdeal.centralizer (LieModule.lowerCentralSeries R L L 1)) {k : ℕ}
    (hDk : ∀ x : L, D x ∈ LieModule.lowerCentralSeries R L L k) (c x : L) :
    adCompOfRangeLeCentralizer D hD c x ∈ LieModule.lowerCentralSeries R L L (k + 1) :=
  LieModule.lie_mem_lowerCentralSeries_succ c (hDk x)

end CentralizerComp
end LieDerivation

/-! ### 5. Domain-authentic `[Nontrivial]` witnesses on `TauCeti.heisenberg` -/

namespace TauCeti
section HeisenbergLocalWitnesses
variable (R : Type*) [CommRing R]

private def heisenbergCoord (i j : Fin 3) : Module.Dual R (heisenberg R) where
  toFun A := (A : Matrix (Fin 3) (Fin 3) R) i j
  map_add' A B := Matrix.add_apply (A : Matrix (Fin 3) (Fin 3) R) (B : Matrix (Fin 3) (Fin 3) R) i j
  map_smul' r A := Matrix.smul_apply r (A : Matrix (Fin 3) (Fin 3) R) i j

private lemma heisenbergCoord_apply (i j : Fin 3) (A : heisenberg R) :
    heisenbergCoord R i j A = (A : Matrix (Fin 3) (Fin 3) R) i j :=
  rfl

private lemma heisenbergZ_mem_center :
    heisenbergZ R ∈ _root_.LieAlgebra.center R (heisenberg R) := by
  rw [← lie_heisenbergX_heisenbergY]
  exact lie_mem_center_heisenberg _ _

private lemma heisenbergCoord_vanish_lcs1 (i j : Fin 3) (hij : (i, j) ≠ (0, 2))
    {A : heisenberg R}
    (hA : A ∈ LieModule.lowerCentralSeries R (heisenberg R) (heisenberg R) 1) :
    heisenbergCoord R i j A = 0 := by
  rw [← LieSubmodule.mem_toSubmodule,
    lowerCentralSeries_heisenberg_one_toSubmodule_eq_span_heisenbergZ,
    Submodule.mem_span_singleton] at hA
  obtain ⟨c, rfl⟩ := hA
  rw [heisenbergCoord_apply, SetLike.val_smul, coe_heisenbergZ, Matrix.smul_apply,
    Matrix.single_apply]
  split_ifs with h
  · exact absurd (Prod.ext h.1.symm h.2.symm) hij
  · exact smul_zero c

private def heisenbergXScalingDerivation : LieDerivation R (heisenberg R) (heisenberg R) where
  toLinearMap := (heisenbergCoord R 0 1).smulRight (heisenbergX R) +
    (heisenbergCoord R 0 2).smulRight (heisenbergZ R)
  leibniz' A B := by
    have happ (C : heisenberg R) :
        ((heisenbergCoord R 0 1).smulRight (heisenbergX R) +
          (heisenbergCoord R 0 2).smulRight (heisenbergZ R)) C =
          (C : Matrix (Fin 3) (Fin 3) R) 0 1 • heisenbergX R +
            (C : Matrix (Fin 3) (Fin 3) R) 0 2 • heisenbergZ R := rfl
    rw [happ ⁅A, B⁆, happ B, happ A, lie_eq_smul_heisenbergZ A B]
    simp only [SetLike.val_smul, coe_heisenbergZ, Matrix.smul_apply, Matrix.single_apply,
      lie_add, lie_smul, lie_heisenbergZ, smul_zero, add_zero]
    rw [lie_eq_smul_heisenbergZ A (heisenbergX R), lie_eq_smul_heisenbergZ B (heisenbergX R)]
    simp only [coe_heisenbergX, Matrix.single_apply, smul_smul, ← sub_smul]
    norm_num; congr 1; ring

private def heisenbergFlipYMap : heisenberg R →ₗ[R] heisenberg R :=
  (heisenbergCoord R 0 1).smulRight (heisenbergX R) -
    (heisenbergCoord R 1 2).smulRight (heisenbergY R) -
    (heisenbergCoord R 0 2).smulRight (heisenbergZ R)

private lemma heisenbergFlipYMap_apply (A : heisenberg R) :
    heisenbergFlipYMap R A =
      (A : Matrix (Fin 3) (Fin 3) R) 0 1 • heisenbergX R -
        (A : Matrix (Fin 3) (Fin 3) R) 1 2 • heisenbergY R -
        (A : Matrix (Fin 3) (Fin 3) R) 0 2 • heisenbergZ R :=
  rfl

private lemma heisenbergFlipYMap_invol (A : heisenberg R) :
    heisenbergFlipYMap R (heisenbergFlipYMap R A) = A := by
  rw [heisenbergFlipYMap_apply, heisenbergFlipYMap_apply]
  conv_rhs => rw [eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ A]
  simp [sub_eq_add_neg]

private def heisenbergFlipYAut : heisenberg R ≃ₗ⁅R⁆ heisenberg R where
  toLinearMap := heisenbergFlipYMap R
  invFun := heisenbergFlipYMap R
  map_lie' {A B} := by
    change heisenbergFlipYMap R ⁅A, B⁆ = ⁅heisenbergFlipYMap R A, heisenbergFlipYMap R B⁆
    rw [heisenbergFlipYMap_apply, heisenbergFlipYMap_apply, heisenbergFlipYMap_apply,
      lie_eq_smul_heisenbergZ A B]
    simp only [SetLike.val_smul, coe_heisenbergZ, Matrix.smul_apply, Matrix.single_apply,
      sub_lie, lie_sub, smul_lie, lie_smul, heisenbergZ_lie, lie_heisenbergZ, lie_self,
      lie_heisenbergX_heisenbergY, lie_heisenbergY_heisenbergX, smul_zero, sub_zero, zero_sub,
      smul_neg, smul_smul]
    norm_num; rw [← neg_smul, ← sub_smul]; congr 1; ring
  left_inv := heisenbergFlipYMap_invol R
  right_inv := heisenbergFlipYMap_invol R

/-- Linear projection of `TauCeti.heisenberg R` onto its center `R ∙ Z`, sending
`a X + b Y + c Z ↦ c Z`. -/
def heisenbergZProj : heisenberg R →ₗ[R] heisenberg R :=
  (heisenbergCoord R 0 2).smulRight (heisenbergZ R)

@[simp, grind =] theorem heisenbergZProj_apply (A : heisenberg R) :
    heisenbergZProj R A = (A : Matrix (Fin 3) (Fin 3) R) 0 2 • heisenbergZ R :=
  (rfl)

/-- Over any nontrivial commutative ring `R`, `TauCeti.heisenbergZProj R` is not a global Lie
derivation. -/
theorem not_exists_derivation_eq_heisenbergZProj [Nontrivial R] :
    ¬ ∃ D : LieDerivation R (heisenberg R) (heisenberg R),
        (D : heisenberg R →ₗ[R] heisenberg R) = heisenbergZProj R := by
  rintro ⟨D, hD⟩
  have hlie := D.apply_lie_eq_sub (heisenbergX R) (heisenbergY R)
  have hX : D (heisenbergX R) = 0 := by simpa using LinearMap.congr_fun hD (heisenbergX R)
  have hY : D (heisenbergY R) = 0 := by simpa using LinearMap.congr_fun hD (heisenbergY R)
  have hZ : D (heisenbergZ R) = heisenbergZ R := by
    simpa using LinearMap.congr_fun hD (heisenbergZ R)
  rw [lie_heisenbergX_heisenbergY, hZ, hX, hY, lie_zero, lie_zero, sub_self] at hlie
  exact heisenbergZ_ne_zero hlie

/-- Linear endomorphism of `TauCeti.heisenberg R` sending `a X + b Y + c Z ↦ c X`. -/
def heisenbergZToX : heisenberg R →ₗ[R] heisenberg R :=
  (heisenbergCoord R 0 2).smulRight (heisenbergX R)

@[simp, grind =] theorem heisenbergZToX_apply (A : heisenberg R) :
    heisenbergZToX R A = (A : Matrix (Fin 3) (Fin 3) R) 0 2 • heisenbergX R :=
  (rfl)

/-- **Negative local derivation witness**: over any nontrivial commutative ring `R`,
`TauCeti.heisenbergZToX R` is not a local Lie derivation (it maps the central element `Z` outside
the center). -/
theorem not_isLocalDerivation_heisenbergZToX [Nontrivial R] :
    ¬ LieDerivation.IsLocalDerivation (heisenbergZToX R) := by
  intro hloc
  have hmem := hloc.map_mem_of_isCharacteristic (_root_.LieAlgebra.center R (heisenberg R))
    (heisenbergZ_mem_center R)
  have hX : heisenbergZToX R (heisenbergZ R) = heisenbergX R := by simp
  rw [hX, LieModule.mem_maxTrivSubmodule] at hmem
  have h0 := hmem (heisenbergY R)
  rw [lie_heisenbergY_heisenbergX, neg_eq_zero] at h0
  exact heisenbergZ_ne_zero h0

/-- Linear endomorphism of `TauCeti.heisenberg R` fixing `X` and `Y` while negating `Z`, sending
`a X + b Y + c Z ↦ a X + b Y - c Z`. -/
def heisenbergReflectZ : heisenberg R →ₗ[R] heisenberg R :=
  LinearMap.id - (2 : R) • heisenbergZProj R

@[simp, grind =] theorem heisenbergReflectZ_apply (A : heisenberg R) :
    heisenbergReflectZ R A = A - ((2 : R) * (A : Matrix (Fin 3) (Fin 3) R) 0 2) • heisenbergZ R :=
  by
  change A - (2 : R) • ((A : Matrix (Fin 3) (Fin 3) R) 0 2 • heisenbergZ R) = _
  rw [smul_smul]

/-- Whenever `(2 : R) ≠ 0`, `TauCeti.heisenbergReflectZ R` is not a global Lie algebra
automorphism. -/
theorem not_exists_lieEquiv_eq_heisenbergReflectZ (h2 : (2 : R) ≠ 0) :
    ¬ ∃ φ : heisenberg R ≃ₗ⁅R⁆ heisenberg R,
        φ.toLinearEquiv.toLinearMap = heisenbergReflectZ R := by
  rintro ⟨φ, hφ⟩
  have hX : φ (heisenbergX R) = heisenbergX R := by
    simpa using LinearMap.congr_fun hφ (heisenbergX R)
  have hY : φ (heisenbergY R) = heisenbergY R := by
    simpa using LinearMap.congr_fun hφ (heisenbergY R)
  have hZ : φ (heisenbergZ R) = heisenbergZ R - (2 : R) • heisenbergZ R := by
    simpa using LinearMap.congr_fun hφ (heisenbergZ R)
  have hlie := φ.map_lie (heisenbergX R) (heisenbergY R)
  rw [lie_heisenbergX_heisenbergY, hX, hY, hZ, lie_heisenbergX_heisenbergY] at hlie
  exact h2 (smul_heisenbergZ_eq_zero_iff.mp (sub_eq_self.mp hlie))

/-- **Negative local automorphism witness**: over any nontrivial commutative ring `R`, the zero
endomorphism on `TauCeti.heisenberg R` is not a local Lie automorphism. -/
theorem not_isLocalAutomorphism_zero_heisenberg [Nontrivial R] :
    ¬ LieEquiv.IsLocalAutomorphism (0 : heisenberg R →ₗ[R] heisenberg R) := fun hloc ↦
  heisenbergZ_ne_zero (hloc.injective (by simp))

section FieldWitnesses
variable (K : Type*) [Field K]

private lemma exists_rankOne_eq_heisenbergZProj {i j : Fin 3} (hij : (i, j) ≠ (0, 2))
    {A : heisenberg K} (hA : (A : Matrix (Fin 3) (Fin 3) K) i j ≠ 0) :
    ∃ D : LieDerivation K (heisenberg K) (heisenberg K), heisenbergZProj K A = D A := by
  refine ⟨LieDerivation.rankOne
    ((((A : Matrix (Fin 3) (Fin 3) K) i j)⁻¹ * (A : Matrix (Fin 3) (Fin 3) K) 0 2) •
      heisenbergCoord K i j) (heisenbergZ K)
    (fun x hx ↦ by simp [heisenbergCoord_vanish_lcs1 K i j hij hx])
    (heisenbergZ_mem_center K), ?_⟩
  simp only [heisenbergZProj_apply, LieDerivation.rankOne_apply, LinearMap.smul_apply,
    smul_eq_mul, heisenbergCoord_apply]
  congr 1; field_simp [hA]

private lemma exists_rankOneShear_eq_heisenbergReflectZ {i j : Fin 3} (hij : (i, j) ≠ (0, 2))
    {A : heisenberg K} (hA : (A : Matrix (Fin 3) (Fin 3) K) i j ≠ 0) :
    ∃ φ : heisenberg K ≃ₗ⁅K⁆ heisenberg K, heisenbergReflectZ K A = φ A := by
  have hz0 : heisenbergCoord K i j (heisenbergZ K) = 0 := by
    rw [heisenbergCoord_apply, coe_heisenbergZ, Matrix.single_apply]
    split_ifs with h
    · exact absurd (Prod.ext h.1.symm h.2.symm) hij
    · rfl
  refine ⟨LieEquiv.rankOneShear
    ((-((2 : K) * (A : Matrix (Fin 3) (Fin 3) K) 0 2) *
        ((A : Matrix (Fin 3) (Fin 3) K) i j)⁻¹) • heisenbergCoord K i j)
    (heisenbergZ K)
    (fun x hx ↦ by simp [heisenbergCoord_vanish_lcs1 K i j hij hx])
    (heisenbergZ_mem_center K) (by simp [hz0]), ?_⟩
  simp only [heisenbergReflectZ_apply, LieEquiv.rankOneShear_apply, LinearMap.smul_apply,
    smul_eq_mul, heisenbergCoord_apply]
  rw [sub_eq_add_neg, ← neg_smul]; congr 2; field_simp [hA]

/-- Over any field `K`, `TauCeti.heisenbergZProj K` is a local Lie derivation. -/
theorem isLocalDerivation_heisenbergZProj :
    LieDerivation.IsLocalDerivation (heisenbergZProj K) := fun A ↦ by
  by_cases ha : (A : Matrix (Fin 3) (Fin 3) K) 0 1 ≠ 0
  · exact exists_rankOne_eq_heisenbergZProj K (by decide) ha
  · push Not at ha
    by_cases hb : (A : Matrix (Fin 3) (Fin 3) K) 1 2 ≠ 0
    · exact exists_rankOne_eq_heisenbergZProj K (by decide) hb
    · refine ⟨heisenbergXScalingDerivation K, ?_⟩
      change (A : Matrix (Fin 3) (Fin 3) K) 0 2 • heisenbergZ K =
        (A : Matrix (Fin 3) (Fin 3) K) 0 1 • heisenbergX K +
          (A : Matrix (Fin 3) (Fin 3) K) 0 2 • heisenbergZ K
      rw [ha, zero_smul, zero_add]

/-- **Proper local derivation witness**: over any field `K`, `TauCeti.heisenbergZProj K` is a
proper local Lie derivation of `TauCeti.heisenberg K`. -/
theorem isProperLocalDerivation_heisenbergZProj :
    LieDerivation.IsProperLocalDerivation (heisenbergZProj K) :=
  ⟨isLocalDerivation_heisenbergZProj K, not_exists_derivation_eq_heisenbergZProj K⟩

/-- Over any field `K`, `TauCeti.heisenbergReflectZ K` is a local Lie automorphism. -/
theorem isLocalAutomorphism_heisenbergReflectZ :
    LieEquiv.IsLocalAutomorphism (heisenbergReflectZ K) := fun A ↦ by
  by_cases ha : (A : Matrix (Fin 3) (Fin 3) K) 0 1 ≠ 0
  · exact exists_rankOneShear_eq_heisenbergReflectZ K (by decide) ha
  · push Not at ha
    by_cases hb : (A : Matrix (Fin 3) (Fin 3) K) 1 2 ≠ 0
    · exact exists_rankOneShear_eq_heisenbergReflectZ K (by decide) hb
    · push Not at hb
      refine ⟨heisenbergFlipYAut K, ?_⟩
      set z : K := (A : Matrix (Fin 3) (Fin 3) K) 0 2
      have hA : A = z • heisenbergZ K := by
        conv_lhs => rw [eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ A]
        rw [ha, hb, zero_smul, zero_smul, zero_add, zero_add]
      rw [heisenbergReflectZ_apply]
      change A - ((2 : K) * z) • heisenbergZ K = heisenbergFlipYMap K A
      rw [heisenbergFlipYMap_apply, ha, hb, zero_smul, zero_smul, sub_zero, zero_sub]
      conv_lhs => rw [hA]
      rw [← sub_smul, ← neg_smul]
      congr 1; ring

/-- **Proper local automorphism witness**: over any field `K` with `(2 : K) ≠ 0`,
`TauCeti.heisenbergReflectZ K` is a proper local Lie automorphism of `TauCeti.heisenberg K`. -/
theorem isProperLocalAutomorphism_heisenbergReflectZ (h2 : (2 : K) ≠ 0) :
    LieEquiv.IsProperLocalAutomorphism (heisenbergReflectZ K) :=
  ⟨isLocalAutomorphism_heisenbergReflectZ K, not_exists_lieEquiv_eq_heisenbergReflectZ K h2⟩

end FieldWitnesses
end HeisenbergLocalWitnesses
end TauCeti

end
