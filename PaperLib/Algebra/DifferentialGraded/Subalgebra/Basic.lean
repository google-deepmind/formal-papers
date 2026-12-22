module

public import TauCeti.Algebra.Homology.DG.Algebra.Cohomology
public import TauCeti.Algebra.Homology.DG.Algebra.Hom.Basic

/-!
# Differential Graded Subalgebras and Closure Properties

This module develops the foundational theory of differential graded subalgebras of internally
`ℤ`-graded differential graded `R`-algebras (`TauCeti.IsDGAlgebra`):

- **Differential graded subalgebras (`TauCeti.IsDGSubalgebra`)**: `Prop`-valued mixin class
  asserting that an `R`-subalgebra `S : Subalgebra R A` is homogeneous with respect to the ambient
  grading `𝒜` and closed under the differential `d`.
- **Induced DG algebra structure and canonical inclusion**: the restricted differential
  `TauCeti.IsDGSubalgebra.restrictDifferential`, the induced `TauCeti.IsDGSubalgebra.isDGAlgebra`
  structure on `S.grading 𝒜`, and the canonical injective inclusion morphism
  `TauCeti.IsDGSubalgebra.subtypeDGAlgHom`.
- **Lattice and functorial closure**: closure under `⊤`, `⊥`, `hA.cycles` (with vanishing
  restricted differential), binary and arbitrary intersections (`⊓`, `sInf`, `⨅`), preimages,
  direct images, ranges, and surjective range corestriction `TauCeti.DGAlgHom.rangeRestrict`.

## Main declarations

- `TauCeti.IsDGSubalgebra`, `TauCeti.isDGSubalgebra_iff`: `Prop`-valued class of homogeneous
  differential-stable subalgebras and its unfolding equivalence.
- `TauCeti.IsDGSubalgebra.restrictDifferential`, `TauCeti.IsDGSubalgebra.isDGAlgebra`,
  `TauCeti.IsDGSubalgebra.subtypeDGAlgHom`, `TauCeti.IsDGSubalgebra.subtypeDGAlgHom_injective`:
  induced differential, DG algebra structure, and injective inclusion morphism of a differential
  graded subalgebra.
- `TauCeti.IsDGSubalgebra.top`, `TauCeti.IsDGSubalgebra.bot`, `TauCeti.IsDGSubalgebra.inf`,
  `TauCeti.IsDGSubalgebra.sInf`, `TauCeti.IsDGSubalgebra.iInf`,
  `TauCeti.IsDGAlgebra.isDGSubalgebra_cycles`, `TauCeti.IsDGAlgebra.restrictDifferential_cycles`:
  lattice closure and cycle subalgebra structure.
- `TauCeti.DGAlgHom.isDGSubalgebra_comap`, `TauCeti.DGAlgHom.isDGSubalgebra_map`,
  `TauCeti.DGAlgHom.isDGSubalgebra_range`, `TauCeti.DGAlgHom.rangeRestrict`,
  `TauCeti.DGAlgHom.rangeRestrict_surjective`: functorial closure and corestriction of a DG
  algebra morphism onto its range.
-/

@[expose] public section

open scoped DirectSum

namespace TauCeti

universe uR uA uB

/-! ### Differential graded subalgebras and closure properties -/

section IsDGSubalgebraDef

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]

/-- An `R`-subalgebra `S` of a `ℤ`-graded `R`-algebra `(A, 𝒜)` with `R`-linear endomorphism `d` is
a **differential graded subalgebra** if `S` is homogeneous with respect to `𝒜` (every homogeneous
projection of an element of `S` belongs to `S`) and closed under `d` (`d x ∈ S` whenever `x ∈ S`).
-/
class IsDGSubalgebra (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜]
    (d : A →ₗ[R] A) (S : Subalgebra R A) : Prop where
  /-- Every homogeneous component of an element of `S` lies in `S`. -/
  isHomogeneous : DirectSum.SetLike.IsHomogeneous 𝒜 S
  /-- The differential maps `S` into `S`. -/
  map_mem : ∀ ⦃x : A⦄, x ∈ S → d x ∈ S

/-- A subalgebra `S` is a differential graded subalgebra if and only if it is homogeneous and
differential-stable. -/
@[simp, grind =]
theorem isDGSubalgebra_iff {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]
    {d : A →ₗ[R] A} {S : Subalgebra R A} :
    IsDGSubalgebra 𝒜 d S ↔
      DirectSum.SetLike.IsHomogeneous 𝒜 S ∧ ∀ ⦃x : A⦄, x ∈ S → d x ∈ S :=
  ⟨fun h ↦ ⟨h.isHomogeneous, h.map_mem⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

end IsDGSubalgebraDef

section DGSubalgebra

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}

namespace IsDGSubalgebra

/-- The restricted `R`-linear differential `d|_S : S →ₗ[R] S` on a differential graded subalgebra
`S`. -/
def restrictDifferential (S : Subalgebra R A) [hS : IsDGSubalgebra 𝒜 d S] : S →ₗ[R] S :=
  d.restrict (p := S.toSubmodule) (q := S.toSubmodule) fun _ hx ↦ hS.map_mem hx

/-- Definitional equality for `IsDGSubalgebra.restrictDifferential`. -/
theorem restrictDifferential_def (S : Subalgebra R A) [hS : IsDGSubalgebra 𝒜 d S] :
    restrictDifferential (𝒜 := 𝒜) (d := d) S =
      d.restrict (p := S.toSubmodule) (q := S.toSubmodule) (fun _ hx ↦ hS.map_mem hx) := rfl

/-- Coercing the restricted differential `d|_S x` to `A` yields `d x`. -/
@[simp, grind =]
theorem coe_restrictDifferential_apply (S : Subalgebra R A) [IsDGSubalgebra 𝒜 d S] (x : S) :
    (restrictDifferential (𝒜 := 𝒜) (d := d) S x : A) = d x := rfl

/-- A differential graded subalgebra `(S, S.grading 𝒜, d|_S)` of a differential graded `R`-algebra
`(A, 𝒜, d)` inherits the structure of a differential graded `R`-algebra. -/
theorem isDGAlgebra (hA : IsDGAlgebra 𝒜 d) (S : Subalgebra R A) [hS : IsDGSubalgebra 𝒜 d S] :
    let _ := Subalgebra.gradedAlgebra hS.isHomogeneous
    IsDGAlgebra (S.grading 𝒜) (restrictDifferential (𝒜 := 𝒜) (d := d) S) :=
  let _ := Subalgebra.gradedAlgebra hS.isHomogeneous
  { map_mem := fun {_ _} hx ↦
      (S.mem_grading_iff 𝒜).mpr (hA.map_mem ((S.mem_grading_iff 𝒜).mp hx))
    sq_zero := fun x ↦ Subtype.ext (hA.sq_zero x.val)
    leibniz := fun {_ _} ha b ↦
      Subtype.ext (hA.leibniz ((S.mem_grading_iff 𝒜).mp ha) b.val) }

/-- The canonical inclusion `ι_S : (S, d|_S) ↪ (A, d)` of a differential graded subalgebra as a
morphism of differential graded `R`-algebras. -/
noncomputable def subtypeDGAlgHom (hA : IsDGAlgebra 𝒜 d) (S : Subalgebra R A)
    [hS : IsDGSubalgebra 𝒜 d S] :
    let _ := Subalgebra.gradedAlgebra hS.isHomogeneous
    DGAlgHom (isDGAlgebra hA S) hA :=
  let _ := Subalgebra.gradedAlgebra hS.isHomogeneous
  { toGradedAlgHom := S.gradedVal 𝒜
    map_d' := fun x ↦ by simp [S.coe_gradedVal 𝒜] }

/-- Definitional equality for `IsDGSubalgebra.subtypeDGAlgHom`. -/
theorem subtypeDGAlgHom_def (hA : IsDGAlgebra 𝒜 d) (S : Subalgebra R A)
    [hS : IsDGSubalgebra 𝒜 d S] :
    let _ := Subalgebra.gradedAlgebra hS.isHomogeneous
    subtypeDGAlgHom hA S =
      { toGradedAlgHom := S.gradedVal 𝒜
        map_d' := fun x ↦ by simp [S.coe_gradedVal 𝒜] } := by
  dsimp only
  rfl

/-- The underlying graded algebra homomorphism of `subtypeDGAlgHom` is `S.gradedVal 𝒜`. -/
@[simp]
theorem subtypeDGAlgHom_toGradedAlgHom (hA : IsDGAlgebra 𝒜 d) (S : Subalgebra R A)
    [hS : IsDGSubalgebra 𝒜 d S] :
    let _ := Subalgebra.gradedAlgebra hS.isHomogeneous
    (subtypeDGAlgHom hA S).toGradedAlgHom = S.gradedVal 𝒜 := by
  dsimp only [subtypeDGAlgHom]

/-- Applying `subtypeDGAlgHom` to an element `x : S` returns its coercion `(x : A)`. -/
@[simp]
theorem coe_subtypeDGAlgHom_apply (hA : IsDGAlgebra 𝒜 d) (S : Subalgebra R A)
    [hS : IsDGSubalgebra 𝒜 d S] (x : S) :
    let _ := Subalgebra.gradedAlgebra hS.isHomogeneous
    subtypeDGAlgHom hA S x = (x : A) := by
  let _ := Subalgebra.gradedAlgebra hS.isHomogeneous
  rw [← DGAlgHom.coe_toGradedAlgHom, subtypeDGAlgHom_toGradedAlgHom, S.coe_gradedVal 𝒜]

/-- The canonical inclusion morphism of a differential graded subalgebra is injective. -/
theorem subtypeDGAlgHom_injective (hA : IsDGAlgebra 𝒜 d) (S : Subalgebra R A)
    [hS : IsDGSubalgebra 𝒜 d S] :
    let _ := Subalgebra.gradedAlgebra hS.isHomogeneous
    Function.Injective (subtypeDGAlgHom hA S) := by
  dsimp only
  let _ := Subalgebra.gradedAlgebra hS.isHomogeneous
  intro x y h
  apply Subtype.ext
  simpa only [coe_subtypeDGAlgHom_apply] using h

/-- The improper subalgebra `⊤` is a differential graded subalgebra. -/
instance top : IsDGSubalgebra 𝒜 d ⊤ where
  isHomogeneous _ _ _ := Algebra.mem_top
  map_mem _ _ := Algebra.mem_top

/-- In a differential graded `R`-algebra, the bottom subalgebra `⊥` (image of `R`) is a
differential graded subalgebra concentrated in degree `0`. -/
theorem bot (hA : IsDGAlgebra 𝒜 d) : IsDGSubalgebra 𝒜 d ⊥ where
  isHomogeneous p x hx := by
    obtain ⟨r, rfl⟩ := Algebra.mem_bot.mp hx
    have hr0 : algebraMap R A r ∈ 𝒜 0 := SetLike.algebraMap_mem_graded 𝒜 r
    rcases eq_or_ne p 0 with rfl | hp0
    · rw [DirectSum.decompose_of_mem_same 𝒜 hr0]
      exact Algebra.mem_bot.mpr ⟨r, rfl⟩
    · rw [DirectSum.decompose_of_mem_ne 𝒜 hr0 hp0.symm]
      exact zero_mem ⊥
  map_mem x hx := by
    obtain ⟨r, rfl⟩ := Algebra.mem_bot.mp hx
    rw [hA.map_algebraMap r]
    exact zero_mem ⊥

/-- The intersection `S₁ ⊓ S₂` of two differential graded subalgebras is a differential graded
subalgebra. -/
instance inf (S₁ S₂ : Subalgebra R A) [h₁ : IsDGSubalgebra 𝒜 d S₁]
    [h₂ : IsDGSubalgebra 𝒜 d S₂] : IsDGSubalgebra 𝒜 d (S₁ ⊓ S₂) where
  isHomogeneous p _ hx := ⟨h₁.isHomogeneous p hx.1, h₂.isHomogeneous p hx.2⟩
  map_mem _ hx := ⟨h₁.map_mem hx.1, h₂.map_mem hx.2⟩

/-- The infimum `sInf 𝒮` of any set `𝒮` of differential graded subalgebras is a differential graded
subalgebra. -/
theorem sInf {𝒮 : Set (Subalgebra R A)} (h𝒮 : ∀ S ∈ 𝒮, IsDGSubalgebra 𝒜 d S) :
    IsDGSubalgebra 𝒜 d (sInf 𝒮) where
  isHomogeneous p _ hx :=
    Algebra.mem_sInf.mpr fun S hS ↦
      (h𝒮 S hS).isHomogeneous p (Algebra.mem_sInf.mp hx S hS)
  map_mem _ hx :=
    Algebra.mem_sInf.mpr fun S hS ↦
      (h𝒮 S hS).map_mem (Algebra.mem_sInf.mp hx S hS)

/-- The indexed intersection `⨅ i, S i` of any family of differential graded subalgebras is a
differential graded subalgebra. -/
instance iInf {ι : Sort*} (S : ι → Subalgebra R A) [h : ∀ i, IsDGSubalgebra 𝒜 d (S i)] :
    IsDGSubalgebra 𝒜 d (⨅ i, S i) where
  isHomogeneous p _ hx :=
    Algebra.mem_iInf.mpr fun i ↦ (h i).isHomogeneous p (Algebra.mem_iInf.mp hx i)
  map_mem _ hx :=
    Algebra.mem_iInf.mpr fun i ↦ (h i).map_mem (Algebra.mem_iInf.mp hx i)

end IsDGSubalgebra

/-- The cycle subalgebra `ker(d)` of a differential graded `R`-algebra `(A, 𝒜, d)` is a
differential graded subalgebra. -/
theorem IsDGAlgebra.isDGSubalgebra_cycles (hA : IsDGAlgebra 𝒜 d) :
    IsDGSubalgebra 𝒜 d hA.cycles where
  isHomogeneous p x hx := hA.isHomogeneous_cycles p hx
  map_mem x hx := by
    rw [hA.mem_cycles] at hx ⊢
    rw [hx, map_zero]

/-- The restricted differential on the cycle subalgebra `ker(d)` vanishes identically. -/
@[simp]
theorem IsDGAlgebra.restrictDifferential_cycles (hA : IsDGAlgebra 𝒜 d) :
    let _ := hA.isDGSubalgebra_cycles
    IsDGSubalgebra.restrictDifferential (𝒜 := 𝒜) (d := d) hA.cycles = 0 := by
  let _ := hA.isDGSubalgebra_cycles
  ext z
  exact hA.mem_cycles.mp z.property

namespace DGAlgHom

variable {B : Type uB} [Ring B] [Algebra R B] {ℬ : ℤ → Submodule R B} [GradedAlgebra ℬ]
  {dB : B →ₗ[R] B} {hA : IsDGAlgebra 𝒜 d} {hB : IsDGAlgebra ℬ dB}

private theorem map_decompose_aux (f : DGAlgHom hA hB) (p : ℤ) (x : A) :
    f (DirectSum.decompose 𝒜 x p : A) = (DirectSum.decompose ℬ (f x) p : B) :=
  DirectSum.map_decompose_shift 𝒜 ℬ f.toGradedAlgHom.toAlgHom.toAddMonoidHom _root_.id
    Function.injective_id (fun _ _ ha ↦ GradedFunLike.map_mem f ha) p x

/-- The preimage `T.comap f` of a differential graded subalgebra `T ⊆ B` along a morphism
`f : (A, d) → (B, d_B)` of differential graded `R`-algebras is a differential graded subalgebra of
`(A, d)`. -/
theorem isDGSubalgebra_comap (f : DGAlgHom hA hB) (T : Subalgebra R B)
    [hT : IsDGSubalgebra ℬ dB T] :
    IsDGSubalgebra 𝒜 d (T.comap f.toGradedAlgHom.toAlgHom) where
  isHomogeneous p x hx := by
    rw [Subalgebra.mem_comap] at hx ⊢
    change f (DirectSum.decompose 𝒜 x p : A) ∈ T
    rw [f.map_decompose_aux p x]
    exact hT.isHomogeneous p hx
  map_mem x hx := by
    rw [Subalgebra.mem_comap] at hx ⊢
    change f (d x) ∈ T
    rw [← f.map_d x]
    exact hT.map_mem hx

/-- The image `S.map f` of a differential graded subalgebra `S ⊆ A` under a morphism
`f : (A, d) → (B, d_B)` of differential graded `R`-algebras is a differential graded subalgebra of
`(B, d_B)`. -/
theorem isDGSubalgebra_map (f : DGAlgHom hA hB) (S : Subalgebra R A)
    [hS : IsDGSubalgebra 𝒜 d S] :
    IsDGSubalgebra ℬ dB (S.map f.toGradedAlgHom.toAlgHom) where
  isHomogeneous := by
    rintro p _ ⟨x, hx, rfl⟩
    exact ⟨(DirectSum.decompose 𝒜 x p : A), hS.isHomogeneous p hx, f.map_decompose_aux p x⟩
  map_mem := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨d x, hS.map_mem hx, (f.map_d x).symm⟩

/-- The range `f.range` of any morphism `f : (A, d) → (B, d_B)` of differential graded
`R`-algebras is a differential graded subalgebra of `(B, d_B)`. -/
theorem isDGSubalgebra_range (f : DGAlgHom hA hB) :
    IsDGSubalgebra ℬ dB f.toGradedAlgHom.toAlgHom.range := by
  rw [← Algebra.map_top]
  exact f.isDGSubalgebra_map ⊤

/-- Corestriction `f|^{im(f)} : (A, d) → (im(f), d_B|_{im(f)})` of a morphism of differential
graded `R`-algebras onto its range differential graded subalgebra. -/
noncomputable def rangeRestrict (f : DGAlgHom hA hB) :
    let _ := f.isDGSubalgebra_range
    let _ := Subalgebra.gradedAlgebra f.isDGSubalgebra_range.isHomogeneous
    DGAlgHom hA (IsDGSubalgebra.isDGAlgebra hB f.toGradedAlgHom.toAlgHom.range) :=
  let _ := f.isDGSubalgebra_range
  let _ := Subalgebra.gradedAlgebra f.isDGSubalgebra_range.isHomogeneous
  { toGradedAlgHom :=
      { toAlgHom := f.toGradedAlgHom.toAlgHom.rangeRestrict
        map_mem := fun hx ↦
          (Subalgebra.mem_grading_iff _ ℬ).mpr (GradedFunLike.map_mem f hx) }
    map_d' := fun a ↦ Subtype.ext (f.map_d a) }

/-- Definitional equality for `DGAlgHom.rangeRestrict`. -/
theorem rangeRestrict_def (f : DGAlgHom hA hB) :
    let _ := f.isDGSubalgebra_range
    let _ := Subalgebra.gradedAlgebra f.isDGSubalgebra_range.isHomogeneous
    f.rangeRestrict =
      { toGradedAlgHom :=
          { toAlgHom := f.toGradedAlgHom.toAlgHom.rangeRestrict
            map_mem := fun hx ↦
              (Subalgebra.mem_grading_iff _ ℬ).mpr (GradedFunLike.map_mem f hx) }
        map_d' := fun a ↦ Subtype.ext (f.map_d a) } := by
  dsimp only
  rfl

/-- Coercing `f.rangeRestrict a` to `B` yields `f a`. -/
@[simp]
theorem coe_rangeRestrict_apply (f : DGAlgHom hA hB) (a : A) :
    let _ := f.isDGSubalgebra_range
    let _ := Subalgebra.gradedAlgebra f.isDGSubalgebra_range.isHomogeneous
    (f.rangeRestrict a : B) = f a := by
  let _ := f.isDGSubalgebra_range
  let _ := Subalgebra.gradedAlgebra f.isDGSubalgebra_range.isHomogeneous
  rw [rangeRestrict_def, DGAlgHom.coe_mk, GradedAlgHom.coe_mk]
  rfl

/-- The range corestriction of any morphism of differential graded `R`-algebras is surjective. -/
theorem rangeRestrict_surjective (f : DGAlgHom hA hB) :
    let _ := f.isDGSubalgebra_range
    let _ := Subalgebra.gradedAlgebra f.isDGSubalgebra_range.isHomogeneous
    Function.Surjective f.rangeRestrict := by
  dsimp only
  let _ := f.isDGSubalgebra_range
  let _ := Subalgebra.gradedAlgebra f.isDGSubalgebra_range.isHomogeneous
  intro y
  obtain ⟨a, ha⟩ := f.toGradedAlgHom.toAlgHom.rangeRestrict_surjective y
  refine ⟨a, Subtype.ext ?_⟩
  rw [coe_rangeRestrict_apply]
  simpa using congrArg Subtype.val ha

/-- Factoring `f` as the range inclusion composed with `f.rangeRestrict` recovers `f`. -/
@[simp]
theorem subtypeDGAlgHom_comp_rangeRestrict (f : DGAlgHom hA hB) :
    let _ := f.isDGSubalgebra_range
    let _ := Subalgebra.gradedAlgebra f.isDGSubalgebra_range.isHomogeneous
    (IsDGSubalgebra.subtypeDGAlgHom hB f.toGradedAlgHom.toAlgHom.range).comp f.rangeRestrict =
      f := by
  let _ := f.isDGSubalgebra_range
  let _ := Subalgebra.gradedAlgebra f.isDGSubalgebra_range.isHomogeneous
  ext a
  simp

end DGAlgHom

end DGSubalgebra

end TauCeti
