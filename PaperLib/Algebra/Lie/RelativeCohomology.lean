module

public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.Algebra.Lie.Cohomology.ChevalleyEilenberg

/-!
# Relative and Group-Invariant Chevalley--Eilenberg Lie Algebra Cohomology

This module develops covariant functoriality of Chevalley--Eilenberg Lie algebra cohomology
(`TauCeti.LieModule.Cohomology`), the relative Chevalley--Eilenberg cochain complex
`C^•(L, K; M)` for a Lie subalgebra `K ≤ L` over any commutative ring `R`, and the
group-invariant relative complex `C^•(L, (K, G); M)` for a group `G` acting compatibly
on `L` and `M`.

An `n`-cochain `ω : L [⋀^Fin n]→ₗ[R] M` is `K`-basic (`IsBasic`) when it is `K`-invariant
(`⁅x, ω⁆ = 0` for all `x ∈ K`) and, in positive degrees, horizontal (`ω.curryLeft x = 0`
for all `x ∈ K`). Cartan's magic formula `ι_x d ω = ⁅x, ω⁆ - d ι_x ω` and `L`-equivariance
of `d` show that `K`-basic cochains form a subcomplex of the Chevalley--Eilenberg complex.
When a group `G` acts linearly via representations `ρL` and `ρM` preserving the Lie bracket
and `L`-module action, the contragredient action on cochains commutes with `d`, cutting out
the `G`-invariant relative subcomplex and its cohomology `H^n(L, (K, G); M)`.

## Main declarations

* `LieModule.RelativeCohomology.absCochainMap`, `absCochainMap_d`, `absCochainComplexMap`,
  `absCohomologyMap`, `absCohomologyMap_id`, `absCohomologyMap_comp`,
  `absCohomologyIsoOfEquiv`: functoriality and isomorphism invariance of absolute
  Chevalley--Eilenberg cohomology.
* `LieModule.RelativeCohomology.IsBasic`, `cochain`, `d_mem_cochain`, `d`, `d_d`, `d_comp_d`,
  `cochainComplex`, `cohomology`, `toAbsoluteComplex`, `toAbsoluteCohomology`,
  `cohomologyBotIso`, `cohomologyZeroEquiv`: the relative cochain complex `C^•(L, K; M)`,
  cohomology `H^n(L, K; M)`, forgetful map, `K = ⊥` isomorphism, and degree-zero invariants.
* `LieModule.RelativeCohomology.mapCochain`, `mapCochainComplex`, `mapCohomology`,
  `mapCohomology_id`, `mapCohomology_comp`, `isoOfEquiv`, `linearEquivOfEquiv`:
  functoriality and isomorphism invariance of relative cohomology in every degree.
* `LieModule.RelativeCohomology.cochainAction`, `cochainAction_d`, `groupCochain`, `groupD`,
  `groupCochainComplex`, `groupCohomology`, `groupToRelativeComplex`,
  `groupToRelativeCohomology`, `mapGroupCohomology`, `mapGroupCohomology_id`,
  `mapGroupCohomology_comp`, `groupIsoOfEquiv`, `groupLinearEquivOfEquiv`,
  `groupCohomologyZeroEquiv`: group-invariant relative cohomology `H^n(L, (K, G); M)`.
* `LieModule.RelativeCohomology.fstSubalgebra`, `sndOneCochain`, `cohomologyOneProdEquiv`,
  `exists_ne_zero_cohomology_one_prod`, `nontrivial_cohomology_one_prod`,
  `not_isBasic_fst_prod`: concrete `[Nontrivial R]` witnesses on `R × R`.
-/

public section

open CategoryTheory

namespace LieModule.RelativeCohomology

/-! ### Degree-zero homology helper -/

section HomologyZeroHelper
universe u v

private noncomputable def ofHomologyZeroEquivKer {R : Type u} [CommRing R]
    (X : ℕ → ModuleCat.{v} R) (d : ∀ n, X n ⟶ X (n + 1))
    (hd : ∀ n, d n ≫ d (n + 1) = 0) :
    (CochainComplex.of X d hd).homology 0 ≃ₗ[R] LinearMap.ker (d 0).hom := by
  let C := CochainComplex.of X d hd
  have hd0 : (C.sc' 0 0 1).g.hom = (d 0).hom := by
    change (C.d 0 1).hom = (d 0).hom
    exact congrArg ModuleCat.Hom.hom (CochainComplex.of_d X d 0)
  let eIso : C.homology 0 ≅ (C.sc' 0 0 1).moduleCatLeftHomologyData.K :=
    C.isoHomologyπ₀.symm ≪≫ C.cyclesIsoSc' 0 0 1 (by simp) (by simp) ≪≫
      (C.sc' 0 0 1).moduleCatCyclesIso
  exact eIso.toLinearEquiv.trans (LinearEquiv.ofEq _ _ (congrArg LinearMap.ker hd0))

end HomologyZeroHelper

/-! ### Functoriality of absolute Chevalley--Eilenberg cohomology -/

section AbsoluteFunctoriality
universe u v w
variable {R : Type u} [CommRing R] {L : Type v} [LieRing L] [LieAlgebra R L]
variable {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M]
variable {N : Type w} [AddCommGroup N] [Module R N] [LieRingModule L N]
variable {P : Type w} [AddCommGroup P] [Module R P] [LieRingModule L P]

/-- Pushforward of Chevalley--Eilenberg `n`-cochains along an `L`-module homomorphism `f`. -/
def absCochainMap (f : M →ₗ⁅R,L⁆ N) (n : ℕ) :
    (L [⋀^Fin n]→ₗ[R] M) →ₗ[R] (L [⋀^Fin n]→ₗ[R] N) :=
  LinearMap.compAlternatingMapₗ R f.toLinearMap

theorem absCochainMap_def (f : M →ₗ⁅R,L⁆ N) (n : ℕ) (ω : L [⋀^Fin n]→ₗ[R] M) :
    absCochainMap f n ω = f.toLinearMap.compAlternatingMap ω := by rfl

@[simp] theorem absCochainMap_apply (f : M →ₗ⁅R,L⁆ N) (n : ℕ) (ω : L [⋀^Fin n]→ₗ[R] M)
    (v : Fin n → L) : absCochainMap f n ω v = f (ω v) := by rfl

@[simp] theorem absCochainMap_id (n : ℕ) :
    absCochainMap (LieModuleHom.id : M →ₗ⁅R,L⁆ M) n = LinearMap.id := by ext ω v; rfl

@[simp] theorem absCochainMap_comp (g : N →ₗ⁅R,L⁆ P) (f : M →ₗ⁅R,L⁆ N) (n : ℕ) :
    absCochainMap (g.comp f) n = (absCochainMap g n).comp (absCochainMap f n) := by
  ext ω v; rfl

/-- `absCochainMap` commutes with left interior product `curryLeft`. -/
theorem absCochainMap_curryLeft (f : M →ₗ⁅R,L⁆ N) {n : ℕ} (ω : L [⋀^Fin (n + 1)]→ₗ[R] M)
    (x : L) : (absCochainMap f (n + 1) ω).curryLeft x = absCochainMap f n (ω.curryLeft x) := by
  ext v; rfl

variable [LieModule R L M] [LieModule R L N] [LieModule R L P]

/-- `absCochainMap` is `L`-equivariant on cochains. -/
theorem absCochainMap_lie (f : M →ₗ⁅R,L⁆ N) (n : ℕ) (x : L) (ω : L [⋀^Fin n]→ₗ[R] M) :
    ⁅x, absCochainMap f n ω⁆ = absCochainMap f n ⁅x, ω⁆ := by
  ext v
  simp only [AlternatingMap.lie_apply, absCochainMap_apply, map_sub, map_sum,
    LieModuleHom.map_lie]

/-- Pushforward along `f : M →ₗ⁅R,L⁆ N` commutes with the Chevalley--Eilenberg differential. -/
theorem absCochainMap_d (f : M →ₗ⁅R,L⁆ N) (n : ℕ) (ω : L [⋀^Fin n]→ₗ[R] M) :
    absCochainMap f (n + 1) (TauCeti.LieModule.Cohomology.d R L M n ω) =
      TauCeti.LieModule.Cohomology.d R L N n (absCochainMap f n ω) := by
  induction n with
  | zero =>
    refine AlternatingMap.curryLeft_injective (LinearMap.ext fun x ↦ ?_)
    rw [absCochainMap_curryLeft, TauCeti.LieModule.Cohomology.curryLeft_d_zero,
      TauCeti.LieModule.Cohomology.curryLeft_d_zero, absCochainMap_lie]
  | succ _ ih =>
    refine AlternatingMap.curryLeft_injective (LinearMap.ext fun x ↦ ?_)
    rw [absCochainMap_curryLeft, TauCeti.LieModule.Cohomology.curryLeft_d_succ, map_sub,
      TauCeti.LieModule.Cohomology.curryLeft_d_succ, absCochainMap_lie, ih,
      absCochainMap_curryLeft]

/-- Morphism of Chevalley--Eilenberg cochain complexes induced by `f : M →ₗ⁅R,L⁆ N`. -/
noncomputable def absCochainComplexMap (f : M →ₗ⁅R,L⁆ N) :
    TauCeti.LieModule.Cohomology.cochainComplex R L M ⟶
      TauCeti.LieModule.Cohomology.cochainComplex R L N :=
  CochainComplex.ofHom (fun n ↦ ModuleCat.ofHom (absCochainMap f n)) fun n ↦ by
    rw [TauCeti.LieModule.Cohomology.cochainComplex_d_succ,
      TauCeti.LieModule.Cohomology.cochainComplex_d_succ]
    exact ModuleCat.hom_ext <| LinearMap.ext fun ω ↦ absCochainMap_d f n ω

@[simp] theorem absCochainComplexMap_f (f : M →ₗ⁅R,L⁆ N) (n : ℕ) :
    (absCochainComplexMap f).f n = ModuleCat.ofHom (absCochainMap f n) := by rfl

@[simp] theorem absCochainComplexMap_id :
    absCochainComplexMap (LieModuleHom.id : M →ₗ⁅R,L⁆ M) =
      𝟙 (TauCeti.LieModule.Cohomology.cochainComplex R L M) :=
  HomologicalComplex.hom_ext _ _ fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun _ ↦
    AlternatingMap.ext fun _ ↦ rfl

@[simp] theorem absCochainComplexMap_comp (g : N →ₗ⁅R,L⁆ P) (f : M →ₗ⁅R,L⁆ N) :
    absCochainComplexMap (g.comp f) = absCochainComplexMap f ≫ absCochainComplexMap g :=
  HomologicalComplex.hom_ext _ _ fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun _ ↦
    AlternatingMap.ext fun _ ↦ rfl

/-- Morphism on absolute Chevalley--Eilenberg cohomology induced by `f : M →ₗ⁅R,L⁆ N`. -/
noncomputable def absCohomologyMap (f : M →ₗ⁅R,L⁆ N) (n : ℕ) :
    TauCeti.LieModule.Cohomology.cohomology R L M n ⟶
      TauCeti.LieModule.Cohomology.cohomology R L N n :=
  HomologicalComplex.homologyMap (absCochainComplexMap f) n

theorem absCohomologyMap_def (f : M →ₗ⁅R,L⁆ N) (n : ℕ) :
    absCohomologyMap f n = HomologicalComplex.homologyMap (absCochainComplexMap f) n := by rfl

@[simp] theorem absCohomologyMap_id (n : ℕ) :
    absCohomologyMap (LieModuleHom.id : M →ₗ⁅R,L⁆ M) n =
      𝟙 (TauCeti.LieModule.Cohomology.cohomology R L M n) := by
  rw [absCohomologyMap_def, absCochainComplexMap_id, HomologicalComplex.homologyMap_id]

@[simp] theorem absCohomologyMap_comp (g : N →ₗ⁅R,L⁆ P) (f : M →ₗ⁅R,L⁆ N) (n : ℕ) :
    absCohomologyMap (g.comp f) n = absCohomologyMap f n ≫ absCohomologyMap g n := by
  rw [absCohomologyMap_def, absCochainComplexMap_comp, HomologicalComplex.homologyMap_comp]; rfl

/-- Isomorphism on absolute Chevalley--Eilenberg cohomology induced by `e : M ≃ₗ⁅R,L⁆ N`. -/
noncomputable def absCohomologyIsoOfEquiv (e : M ≃ₗ⁅R,L⁆ N) (n : ℕ) :
    TauCeti.LieModule.Cohomology.cohomology R L M n ≅
      TauCeti.LieModule.Cohomology.cohomology R L N n where
  hom := absCohomologyMap e.toLieModuleHom n
  inv := absCohomologyMap e.symm.toLieModuleHom n
  hom_inv_id := by
    rw [← absCohomologyMap_comp]
    have h : e.symm.toLieModuleHom.comp e.toLieModuleHom = LieModuleHom.id := by
      ext m; exact e.symm_apply_apply m
    rw [h, absCohomologyMap_id]
  inv_hom_id := by
    rw [← absCohomologyMap_comp]
    have h : e.toLieModuleHom.comp e.symm.toLieModuleHom = LieModuleHom.id := by
      ext y; exact e.apply_symm_apply y
    rw [h, absCohomologyMap_id]

@[simp] theorem absCohomologyIsoOfEquiv_hom (e : M ≃ₗ⁅R,L⁆ N) (n : ℕ) :
    (absCohomologyIsoOfEquiv e n).hom = absCohomologyMap e.toLieModuleHom n := by rfl

@[simp] theorem absCohomologyIsoOfEquiv_inv (e : M ≃ₗ⁅R,L⁆ N) (n : ℕ) :
    (absCohomologyIsoOfEquiv e n).inv = absCohomologyMap e.symm.toLieModuleHom n := by rfl

end AbsoluteFunctoriality

/-! ### Relative Lie algebra cochain complex `C^•(L, K; M)` -/

section RelativeComplex
universe u v w
variable (R : Type u) [CommRing R] (L : Type v) [LieRing L] [LieAlgebra R L]
variable (K : LieSubalgebra R L)
variable (M : Type w) [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- An `n`-cochain `ω : L [⋀^Fin n]→ₗ[R] M` is `K`-basic if it is `K`-invariant
(`⁅x, ω⁆ = 0` for all `x ∈ K`) and, in positive degrees, horizontal
(`ω.curryLeft x = 0` for all `x ∈ K`). -/
def IsBasic : (n : ℕ) → (L [⋀^Fin n]→ₗ[R] M) → Prop
  | 0, ω => ∀ x ∈ K, ⁅x, ω⁆ = 0
  | _ + 1, ω => (∀ x ∈ K, ω.curryLeft x = 0) ∧ (∀ x ∈ K, ⁅x, ω⁆ = 0)

@[simp] theorem isBasic_zero_iff (ω : L [⋀^Fin 0]→ₗ[R] M) :
    IsBasic R L K M 0 ω ↔ ∀ x ∈ K, ⁅x, ω⁆ = 0 := by rfl

@[simp] theorem isBasic_succ_iff {n : ℕ} (ω : L [⋀^Fin (n + 1)]→ₗ[R] M) :
    IsBasic R L K M (n + 1) ω ↔
      (∀ x ∈ K, ω.curryLeft x = 0) ∧ (∀ x ∈ K, ⁅x, ω⁆ = 0) := by rfl

/-- Pointwise characterization of `IsBasic` in degree `0`. -/
theorem isBasic_zero_iff_apply (ω : L [⋀^Fin 0]→ₗ[R] M) :
    IsBasic R L K M 0 ω ↔ ∀ x ∈ K, ⁅x, ω ![]⁆ = 0 := by
  rw [isBasic_zero_iff]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · simpa [AlternatingMap.lie_apply] using
      congrArg (fun η : L [⋀^Fin 0]→ₗ[R] M ↦ η ![]) (h x hx)
  · ext v; simpa [AlternatingMap.lie_apply, Subsingleton.elim v ![]] using h x hx

/-- The `R`-submodule of `K`-basic `n`-cochains of `L` with coefficients in `M`. -/
def cochain (n : ℕ) : Submodule R (L [⋀^Fin n]→ₗ[R] M) where
  carrier := {ω | IsBasic R L K M n ω}
  zero_mem' := by
    cases n with
    | zero => intro x _; exact lie_zero x
    | succ _ => exact ⟨fun _ _ ↦ by ext v; rfl, fun x _ ↦ lie_zero x⟩
  add_mem' {ω₁ ω₂} h₁ h₂ := by
    cases n with
    | zero => intro x hx; rw [lie_add, h₁ x hx, h₂ x hx, add_zero]
    | succ _ =>
      refine ⟨fun x hx ↦ ?_, fun x hx ↦ by rw [lie_add, h₁.2 x hx, h₂.2 x hx, add_zero]⟩
      ext v; change ω₁.curryLeft x v + ω₂.curryLeft x v = 0
      rw [h₁.1 x hx, h₂.1 x hx, zero_apply, add_zero]
  smul_mem' c {ω} hω := by
    cases n with
    | zero => intro x hx; rw [lie_smul, hω x hx, smul_zero]
    | succ _ =>
      refine ⟨fun x hx ↦ ?_, fun x hx ↦ by rw [lie_smul, hω.2 x hx, smul_zero]⟩
      ext v; change c • ω.curryLeft x v = 0
      rw [hω.1 x hx, zero_apply, smul_zero]

theorem mem_cochain_iff {n : ℕ} (ω : L [⋀^Fin n]→ₗ[R] M) :
    ω ∈ cochain R L K M n ↔ IsBasic R L K M n ω := by rfl

@[simp] theorem mem_cochain_zero_iff (ω : L [⋀^Fin 0]→ₗ[R] M) :
    ω ∈ cochain R L K M 0 ↔ ∀ x ∈ K, ⁅x, ω⁆ = 0 := by rfl

@[simp] theorem mem_cochain_succ_iff {n : ℕ} (ω : L [⋀^Fin (n + 1)]→ₗ[R] M) :
    ω ∈ cochain R L K M (n + 1) ↔
      (∀ x ∈ K, ω.curryLeft x = 0) ∧ (∀ x ∈ K, ⁅x, ω⁆ = 0) := by rfl

section Differential
variable {R L K M}

/-- The Chevalley--Eilenberg differential preserves `K`-basic cochains. -/
theorem d_mem_cochain {n : ℕ} {ω : L [⋀^Fin n]→ₗ[R] M} (hω : ω ∈ cochain R L K M n) :
    TauCeti.LieModule.Cohomology.d R L M n ω ∈ cochain R L K M (n + 1) := by
  cases n with
  | zero =>
    rw [mem_cochain_zero_iff] at hω; rw [mem_cochain_succ_iff]
    exact ⟨fun x hx ↦ by rw [TauCeti.LieModule.Cohomology.curryLeft_d_zero, hω x hx],
      fun x hx ↦ by rw [TauCeti.LieModule.Cohomology.lie_d, hω x hx, map_zero]⟩
  | succ _ =>
    rw [mem_cochain_succ_iff] at hω ⊢
    exact ⟨fun x hx ↦ by
        rw [TauCeti.LieModule.Cohomology.curryLeft_d_succ, hω.2 x hx, hω.1 x hx, map_zero,
          sub_zero],
      fun x hx ↦ by rw [TauCeti.LieModule.Cohomology.lie_d, hω.2 x hx, map_zero]⟩

end Differential

/-- The relative Chevalley--Eilenberg differential `C^n(L, K; M) → C^{n+1}(L, K; M)`. -/
def d (n : ℕ) : cochain R L K M n →ₗ[R] cochain R L K M (n + 1) :=
  ((TauCeti.LieModule.Cohomology.d R L M n).comp (cochain R L K M n).subtype).codRestrict
    (cochain R L K M (n + 1)) fun ω ↦ d_mem_cochain ω.property

theorem d_def (n : ℕ) (ω : cochain R L K M n) :
    d R L K M n ω = ⟨TauCeti.LieModule.Cohomology.d R L M n ω.val, d_mem_cochain ω.property⟩ := by
      rfl

@[simp] theorem coe_d (n : ℕ) (ω : cochain R L K M n) :
    (d R L K M n ω : L [⋀^Fin (n + 1)]→ₗ[R] M) =
      TauCeti.LieModule.Cohomology.d R L M n ω.val := by rfl

@[simp] theorem d_d (n : ℕ) (ω : cochain R L K M n) : d R L K M (n + 1) (d R L K M n ω) = 0 :=
  Subtype.ext (TauCeti.LieModule.Cohomology.d_d n ω.val)

theorem d_comp_d (n : ℕ) : (d R L K M (n + 1)).comp (d R L K M n) = 0 :=
  LinearMap.ext (d_d R L K M n)

/-- The relative Chevalley--Eilenberg cochain complex `C^•(L, K; M)`. -/
@[expose] noncomputable def cochainComplex : CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of R (cochain R L K M n))
    (fun n ↦ ModuleCat.ofHom (d R L K M n)) fun n ↦ by
      rw [← ModuleCat.ofHom_comp, d_comp_d, ModuleCat.ofHom_zero]

@[simp] theorem cochainComplex_X (n : ℕ) :
    (cochainComplex R L K M).X n = ModuleCat.of R (cochain R L K M n) := by rfl

@[simp] theorem cochainComplex_d_succ (n : ℕ) :
    (cochainComplex R L K M).d n (n + 1) = ModuleCat.ofHom (d R L K M n) := by
  simp [cochainComplex]

/-- The `n`-th relative Lie algebra cohomology `H^n(L, K; M)`. -/
@[expose] noncomputable def cohomology (n : ℕ) : ModuleCat R :=
  (cochainComplex R L K M).homology n

theorem cohomology_def (n : ℕ) :
    cohomology R L K M n = (cochainComplex R L K M).homology n := by rfl

/-- Forgetful inclusion `C^•(L, K; M) ⟶ C^•(L; M)`. -/
noncomputable def toAbsoluteComplex :
    cochainComplex R L K M ⟶ TauCeti.LieModule.Cohomology.cochainComplex R L M :=
  CochainComplex.ofHom (fun n ↦ ModuleCat.ofHom (cochain R L K M n).subtype) fun n ↦ by
    rw [cochainComplex_d_succ, TauCeti.LieModule.Cohomology.cochainComplex_d_succ]
    exact ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl

@[simp] theorem toAbsoluteComplex_f (n : ℕ) :
    (toAbsoluteComplex R L K M).f n = ModuleCat.ofHom (cochain R L K M n).subtype := by rfl

/-- Forgetful map `H^n(L, K; M) ⟶ H^n(L; M)` from relative to absolute cohomology. -/
noncomputable def toAbsoluteCohomology (n : ℕ) :
    cohomology R L K M n ⟶ TauCeti.LieModule.Cohomology.cohomology R L M n :=
  HomologicalComplex.homologyMap (toAbsoluteComplex R L K M) n

theorem toAbsoluteCohomology_def (n : ℕ) :
    toAbsoluteCohomology R L K M n =
      HomologicalComplex.homologyMap (toAbsoluteComplex R L K M) n := by rfl

/-- The kernel of the degree-`0` relative differential is canonically `R`-linearly
equivalent to `LieModule.maxTrivSubmodule R L M`. -/
def kerDZeroEquiv : LinearMap.ker (d R L K M 0) ≃ₗ[R] LieModule.maxTrivSubmodule R L M where
  toFun ω := ⟨ω.val.val ![], (LieModule.mem_maxTrivSubmodule R L M _).mpr fun x ↦ by
    have h0 : TauCeti.LieModule.Cohomology.d R L M 0 ω.val.val = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.mp ω.property)
    simpa [TauCeti.LieModule.Cohomology.d_zero_apply] using
      congrArg (fun η : L [⋀^Fin 1]→ₗ[R] M ↦ η ![x]) h0⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun m :=
    ⟨⟨AlternatingMap.constOfIsEmpty R L (Fin 0) m.val,
      (isBasic_zero_iff_apply R L K M _).mpr fun x _ ↦
        (LieModule.mem_maxTrivSubmodule R L M m.val).mp m.property x⟩,
      LinearMap.mem_ker.mpr <| Subtype.ext <| AlternatingMap.ext fun v ↦ by
        rw [coe_d, TauCeti.LieModule.Cohomology.d_zero_apply]
        exact (LieModule.mem_maxTrivSubmodule R L M m.val).mp m.property (v 0)⟩
  left_inv ω := Subtype.ext <| Subtype.ext <| AlternatingMap.ext fun v ↦
    congrArg ω.val.val (Subsingleton.elim ![] v)
  right_inv _ := rfl

@[simp] theorem kerDZeroEquiv_apply (ω : LinearMap.ker (d R L K M 0)) :
    (kerDZeroEquiv R L K M ω : M) = ω.val.val ![] := by rfl

@[simp] theorem kerDZeroEquiv_symm_apply (m : LieModule.maxTrivSubmodule R L M)
    (v : Fin 0 → L) : ((kerDZeroEquiv R L K M).symm m : cochain R L K M 0).val v = m.val := by rfl

/-- Degree-`0` relative cohomology `H^0(L, K; M)` is canonically `R`-linearly equivalent to
the `L`-invariants `LieModule.maxTrivSubmodule R L M = {m : M | ∀ x : L, ⁅x, m⁆ = 0}`. -/
noncomputable def cohomologyZeroEquiv :
    cohomology R L K M 0 ≃ₗ[R] LieModule.maxTrivSubmodule R L M :=
  (ofHomologyZeroEquivKer (fun n ↦ ModuleCat.of R (cochain R L K M n))
    (fun n ↦ ModuleCat.ofHom (d R L K M n))
    (fun n ↦ by rw [← ModuleCat.ofHom_comp, d_comp_d, ModuleCat.ofHom_zero])).trans
      (kerDZeroEquiv R L K M)

/-- For the trivial subalgebra `K = ⊥`, every cochain is `⊥`-basic. -/
@[simp] theorem cochain_bot (n : ℕ) : cochain R L ⊥ M n = ⊤ := by
  ext ω; simp only [Submodule.mem_top, iff_true]
  cases n with
  | zero =>
    rw [mem_cochain_zero_iff]
    exact fun x hx ↦ by rw [(LieSubalgebra.mem_bot x).mp hx, zero_lie]
  | succ _ =>
    rw [mem_cochain_succ_iff]
    exact ⟨fun x hx ↦ by rw [(LieSubalgebra.mem_bot x).mp hx, map_zero],
      fun x hx ↦ by rw [(LieSubalgebra.mem_bot x).mp hx, zero_lie]⟩

/-- For `K = ⊥`, the relative cochain complex is canonically isomorphic to the absolute
Chevalley--Eilenberg cochain complex. -/
noncomputable def cochainComplexBotIso :
    cochainComplex R L ⊥ M ≅ TauCeti.LieModule.Cohomology.cochainComplex R L M :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (LinearEquiv.ofTop (cochain R L ⊥ M n) (cochain_bot R L M n)).toModuleIso)
    fun i j hij ↦ by obtain rfl : i + 1 = j := hij; exact (toAbsoluteComplex R L ⊥ M).comm i _

@[simp] theorem cochainComplexBotIso_hom :
    (cochainComplexBotIso R L M).hom = toAbsoluteComplex R L ⊥ M := by ext n ω; rfl

/-- For the trivial subalgebra `K = ⊥`, relative cohomology coincides canonically with
absolute Chevalley--Eilenberg cohomology in every degree `n`. -/
noncomputable def cohomologyBotIso (n : ℕ) :
    cohomology R L ⊥ M n ≅ TauCeti.LieModule.Cohomology.cohomology R L M n :=
  HomologicalComplex.homologyMapIso (cochainComplexBotIso R L M) n

@[simp] theorem cohomologyBotIso_hom (n : ℕ) :
    (cohomologyBotIso R L M n).hom = toAbsoluteCohomology R L ⊥ M n := by
  change HomologicalComplex.homologyMap (cochainComplexBotIso R L M).hom n =
    HomologicalComplex.homologyMap (toAbsoluteComplex R L ⊥ M) n
  rw [cochainComplexBotIso_hom]

end RelativeComplex

/-! ### Functoriality and isomorphism invariance of relative cohomology -/

section RelativeFunctoriality
universe u v w
variable {R : Type u} [CommRing R] {L : Type v} [LieRing L] [LieAlgebra R L]
variable (K : LieSubalgebra R L)
variable {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
variable {N : Type w} [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
variable {P : Type w} [AddCommGroup P] [Module R P] [LieRingModule L P] [LieModule R L P]

/-- Pushforward along `f : M →ₗ⁅R,L⁆ N` preserves `K`-basic cochains. -/
theorem absCochainMap_mem_cochain (f : M →ₗ⁅R,L⁆ N) {n : ℕ} {ω : L [⋀^Fin n]→ₗ[R] M}
    (hω : ω ∈ cochain R L K M n) : absCochainMap f n ω ∈ cochain R L K N n := by
  cases n with
  | zero =>
    rw [mem_cochain_zero_iff] at hω ⊢
    exact fun x hx ↦ by rw [absCochainMap_lie, hω x hx, map_zero]
  | succ _ =>
    rw [mem_cochain_succ_iff] at hω ⊢
    exact ⟨fun x hx ↦ by rw [absCochainMap_curryLeft, hω.1 x hx, map_zero],
      fun x hx ↦ by rw [absCochainMap_lie, hω.2 x hx, map_zero]⟩

/-- Induced `R`-linear map on relative `n`-cochains from `f : M →ₗ⁅R,L⁆ N`. -/
def mapCochain (f : M →ₗ⁅R,L⁆ N) (n : ℕ) : cochain R L K M n →ₗ[R] cochain R L K N n :=
  ((absCochainMap f n).comp (cochain R L K M n).subtype).codRestrict
    (cochain R L K N n) fun ω ↦ absCochainMap_mem_cochain K f ω.property

theorem mapCochain_def (f : M →ₗ⁅R,L⁆ N) (n : ℕ) (ω : cochain R L K M n) :
    mapCochain K f n ω = ⟨absCochainMap f n ω.val, absCochainMap_mem_cochain K f ω.property⟩ := by
      rfl

@[simp] theorem coe_mapCochain (f : M →ₗ⁅R,L⁆ N) (n : ℕ) (ω : cochain R L K M n) :
    (mapCochain K f n ω : L [⋀^Fin n]→ₗ[R] N) = absCochainMap f n ω.val := by rfl

@[simp] theorem mapCochain_id (n : ℕ) :
    mapCochain K (LieModuleHom.id : M →ₗ⁅R,L⁆ M) n = LinearMap.id := by ext ω v; rfl

@[simp] theorem mapCochain_comp (g : N →ₗ⁅R,L⁆ P) (f : M →ₗ⁅R,L⁆ N) (n : ℕ) :
    mapCochain K (g.comp f) n = (mapCochain K g n).comp (mapCochain K f n) := by ext ω v; rfl

/-- `mapCochain` commutes with the relative differential `d`. -/
theorem mapCochain_d (f : M →ₗ⁅R,L⁆ N) (n : ℕ) (ω : cochain R L K M n) :
    mapCochain K f (n + 1) (d R L K M n ω) = d R L K N n (mapCochain K f n ω) :=
  Subtype.ext (absCochainMap_d f n ω.val)

/-- Morphism of relative cochain complexes induced by `f : M →ₗ⁅R,L⁆ N`. -/
noncomputable def mapCochainComplex (f : M →ₗ⁅R,L⁆ N) :
    cochainComplex R L K M ⟶ cochainComplex R L K N :=
  CochainComplex.ofHom (fun n ↦ ModuleCat.ofHom (mapCochain K f n)) fun n ↦ by
    rw [cochainComplex_d_succ, cochainComplex_d_succ]
    exact ModuleCat.hom_ext <| LinearMap.ext fun ω ↦ mapCochain_d K f n ω

@[simp] theorem mapCochainComplex_f (f : M →ₗ⁅R,L⁆ N) (n : ℕ) :
    (mapCochainComplex K f).f n = ModuleCat.ofHom (mapCochain K f n) := by rfl

@[simp] theorem mapCochainComplex_id :
    mapCochainComplex K (LieModuleHom.id : M →ₗ⁅R,L⁆ M) = 𝟙 (cochainComplex R L K M) :=
  HomologicalComplex.hom_ext _ _ fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun _ ↦
    Subtype.ext <| AlternatingMap.ext fun _ ↦ rfl

@[simp] theorem mapCochainComplex_comp (g : N →ₗ⁅R,L⁆ P) (f : M →ₗ⁅R,L⁆ N) :
    mapCochainComplex K (g.comp f) = mapCochainComplex K f ≫ mapCochainComplex K g :=
  HomologicalComplex.hom_ext _ _ fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun _ ↦
    Subtype.ext <| AlternatingMap.ext fun _ ↦ rfl

/-- Induced morphism on relative cohomology `H^n(L, K; M) ⟶ H^n(L, K; N)`. -/
noncomputable def mapCohomology (f : M →ₗ⁅R,L⁆ N) (n : ℕ) :
    cohomology R L K M n ⟶ cohomology R L K N n :=
  HomologicalComplex.homologyMap (mapCochainComplex K f) n

theorem mapCohomology_def (f : M →ₗ⁅R,L⁆ N) (n : ℕ) :
    mapCohomology K f n = HomologicalComplex.homologyMap (mapCochainComplex K f) n := by rfl

@[simp] theorem mapCohomology_id (n : ℕ) :
    mapCohomology K (LieModuleHom.id : M →ₗ⁅R,L⁆ M) n = 𝟙 (cohomology R L K M n) := by
  rw [mapCohomology_def, mapCochainComplex_id, HomologicalComplex.homologyMap_id]; rfl

@[simp] theorem mapCohomology_comp (g : N →ₗ⁅R,L⁆ P) (f : M →ₗ⁅R,L⁆ N) (n : ℕ) :
    mapCohomology K (g.comp f) n = mapCohomology K f n ≫ mapCohomology K g n := by
  rw [mapCohomology_def, mapCochainComplex_comp, HomologicalComplex.homologyMap_comp]; rfl

/-- Isomorphism on relative cohomology `H^n(L, K; M) ≅ H^n(L, K; N)` induced by
`e : M ≃ₗ⁅R,L⁆ N`. -/
noncomputable def isoOfEquiv (e : M ≃ₗ⁅R,L⁆ N) (n : ℕ) :
    cohomology R L K M n ≅ cohomology R L K N n where
  hom := mapCohomology K e.toLieModuleHom n
  inv := mapCohomology K e.symm.toLieModuleHom n
  hom_inv_id := by
    rw [← mapCohomology_comp]
    have h : e.symm.toLieModuleHom.comp e.toLieModuleHom = LieModuleHom.id := by
      ext m; exact e.symm_apply_apply m
    rw [h, mapCohomology_id]
  inv_hom_id := by
    rw [← mapCohomology_comp]
    have h : e.toLieModuleHom.comp e.symm.toLieModuleHom = LieModuleHom.id := by
      ext y; exact e.apply_symm_apply y
    rw [h, mapCohomology_id]

@[simp] theorem isoOfEquiv_hom (e : M ≃ₗ⁅R,L⁆ N) (n : ℕ) :
    (isoOfEquiv K e n).hom = mapCohomology K e.toLieModuleHom n := by rfl

@[simp] theorem isoOfEquiv_inv (e : M ≃ₗ⁅R,L⁆ N) (n : ℕ) :
    (isoOfEquiv K e n).inv = mapCohomology K e.symm.toLieModuleHom n := by rfl

/-- `R`-linear equivalence on relative cohomology induced by `e : M ≃ₗ⁅R,L⁆ N`. -/
noncomputable def linearEquivOfEquiv (e : M ≃ₗ⁅R,L⁆ N) (n : ℕ) :
    cohomology R L K M n ≃ₗ[R] cohomology R L K N n :=
  (isoOfEquiv K e n).toLinearEquiv

theorem linearEquivOfEquiv_def (e : M ≃ₗ⁅R,L⁆ N) (n : ℕ) :
    linearEquivOfEquiv K e n = (isoOfEquiv K e n).toLinearEquiv := by rfl

@[simp] theorem linearEquivOfEquiv_apply (e : M ≃ₗ⁅R,L⁆ N) (n : ℕ) (c : cohomology R L K M n) :
    linearEquivOfEquiv K e n c = mapCohomology K e.toLieModuleHom n c := by rfl

@[simp] theorem linearEquivOfEquiv_symm_apply (e : M ≃ₗ⁅R,L⁆ N) (n : ℕ)
    (c : cohomology R L K N n) :
    (linearEquivOfEquiv K e n).symm c = mapCohomology K e.symm.toLieModuleHom n c := by rfl

end RelativeFunctoriality

/-! ### Group-invariant relative cohomology `H^•(L, (K, G); M)` -/

section CochainAction
universe u v w z
variable {R : Type u} [CommRing R] {G : Type z} [Group G]
variable {L : Type v} [AddCommGroup L] [Module R L]
variable {M : Type w} [AddCommGroup M] [Module R M]

/-- Contragredient `G`-representation on alternating `n`-cochains induced by `ρL` and `ρM`:
`(g · ω)(v) = ρM g (ω (fun i ↦ ρL g⁻¹ (v i)))`. -/
def cochainAction {n : ℕ} (ρL : Representation R G L) (ρM : Representation R G M) :
    Representation R G (L [⋀^Fin n]→ₗ[R] M) where
  toFun g :=
    { toFun ω := (ρM g).compAlternatingMap (ω.compLinearMap (ρL g⁻¹))
      map_add' _ _ := by ext v; simp
      map_smul' _ _ := by ext v; simp }
  map_one' := by ext ω v; simp
  map_mul' g₁ g₂ := by
    ext ω v
    change ρM (g₁ * g₂) (ω (fun i ↦ ρL (g₁ * g₂)⁻¹ (v i))) =
      ρM g₁ (ρM g₂ (ω (fun i ↦ ρL g₂⁻¹ (ρL g₁⁻¹ (v i)))))
    rw [mul_inv_rev, map_mul, map_mul]; rfl

theorem cochainAction_def {n : ℕ} (ρL : Representation R G L) (ρM : Representation R G M)
    (g : G) (ω : L [⋀^Fin n]→ₗ[R] M) :
    cochainAction ρL ρM g ω = (ρM g).compAlternatingMap (ω.compLinearMap (ρL g⁻¹)) := by rfl

@[simp] theorem cochainAction_apply {n : ℕ} (ρL : Representation R G L)
    (ρM : Representation R G M) (g : G) (ω : L [⋀^Fin n]→ₗ[R] M) (v : Fin n → L) :
    cochainAction ρL ρM g ω v = ρM g (ω (fun i ↦ ρL g⁻¹ (v i))) := by rfl

/-- Equivariance of left interior product `curryLeft` under `cochainAction`. -/
theorem cochainAction_curryLeft {n : ℕ} (ρL : Representation R G L)
    (ρM : Representation R G M) (g : G) (ω : L [⋀^Fin (n + 1)]→ₗ[R] M) (x : L) :
    (cochainAction ρL ρM g ω).curryLeft x =
      cochainAction ρL ρM g (ω.curryLeft (ρL g⁻¹ x)) := by
  ext w; simp only [AlternatingMap.curryLeft_apply_apply, cochainAction_apply]
  congr 1; congr 1; ext i; cases i using Fin.cases with | zero => rfl | succ _ => rfl

end CochainAction

section GroupInvariant
universe u v w z
variable {R : Type u} [CommRing R] {G : Type z} [Group G]
variable {L : Type v} [LieRing L] [LieAlgebra R L]
variable {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
variable (ρL : Representation R G L) (ρM : Representation R G M)

/-- Equivariance of the Lie derivative `⁅x, ω⁆` under `cochainAction`. -/
theorem cochainAction_lie {n : ℕ}
    (hL : ∀ g x y, ρL g ⁅x, y⁆ = ⁅ρL g x, ρL g y⁆)
    (hM : ∀ g x m, ρM g ⁅x, m⁆ = ⁅ρL g x, ρM g m⁆)
    (g : G) (x : L) (ω : L [⋀^Fin n]→ₗ[R] M) :
    cochainAction ρL ρM g ⁅x, ω⁆ = ⁅ρL g x, cochainAction ρL ρM g ω⁆ := by
  ext v; simp only [cochainAction_apply, AlternatingMap.lie_apply, map_sub, map_sum, hM]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1; congr 1; ext j
  by_cases hj : j = i
  · subst hj; simp [hL]
  · simp [Function.update, hj]

/-- The Chevalley--Eilenberg differential commutes with `cochainAction`. -/
theorem cochainAction_d
    (hL : ∀ g x y, ρL g ⁅x, y⁆ = ⁅ρL g x, ρL g y⁆)
    (hM : ∀ g x m, ρM g ⁅x, m⁆ = ⁅ρL g x, ρM g m⁆)
    (g : G) (n : ℕ) (ω : L [⋀^Fin n]→ₗ[R] M) :
    cochainAction ρL ρM g (TauCeti.LieModule.Cohomology.d R L M n ω) =
      TauCeti.LieModule.Cohomology.d R L M n (cochainAction ρL ρM g ω) := by
  induction n with
  | zero =>
    refine AlternatingMap.curryLeft_injective (LinearMap.ext fun x ↦ ?_)
    rw [cochainAction_curryLeft, TauCeti.LieModule.Cohomology.curryLeft_d_zero,
      TauCeti.LieModule.Cohomology.curryLeft_d_zero, cochainAction_lie ρL ρM hL hM,
      ρL.self_inv_apply]
  | succ _ ih =>
    refine AlternatingMap.curryLeft_injective (LinearMap.ext fun x ↦ ?_)
    rw [cochainAction_curryLeft, TauCeti.LieModule.Cohomology.curryLeft_d_succ,
      TauCeti.LieModule.Cohomology.curryLeft_d_succ, map_sub,
      cochainAction_lie ρL ρM hL hM, ρL.self_inv_apply, ih, cochainAction_curryLeft]

/-- If `ρL` stabilizes `K` and `(ρL, ρM)` preserve the Lie bracket and module action, then
`cochainAction` preserves `K`-basic cochains. -/
theorem cochainAction_mem_cochain (K : LieSubalgebra R L)
    (hL : ∀ g x y, ρL g ⁅x, y⁆ = ⁅ρL g x, ρL g y⁆)
    (hM : ∀ g x m, ρM g ⁅x, m⁆ = ⁅ρL g x, ρM g m⁆)
    (hK : ∀ g, ∀ x ∈ K, ρL g x ∈ K)
    (g : G) {n : ℕ} {ω : L [⋀^Fin n]→ₗ[R] M} (hω : ω ∈ cochain R L K M n) :
    cochainAction ρL ρM g ω ∈ cochain R L K M n := by
  cases n with
  | zero =>
    rw [mem_cochain_zero_iff] at hω ⊢
    exact fun x hx ↦ by
      rw [← ρL.self_inv_apply g x, ← cochainAction_lie ρL ρM hL hM, hω _ (hK g⁻¹ x hx),
        map_zero]
  | succ _ =>
    rw [mem_cochain_succ_iff] at hω ⊢
    exact ⟨fun x hx ↦ by rw [cochainAction_curryLeft, hω.1 _ (hK g⁻¹ x hx), map_zero],
      fun x hx ↦ by
        rw [← ρL.self_inv_apply g x, ← cochainAction_lie ρL ρM hL hM, hω.2 _ (hK g⁻¹ x hx),
          map_zero]⟩

variable (R L M)

/-- The `R`-submodule of `G`-invariant `K`-basic `n`-cochains `C^n(L, (K, G); M)`. -/
def groupCochain (K : LieSubalgebra R L) (n : ℕ) : Submodule R (L [⋀^Fin n]→ₗ[R] M) where
  carrier := {ω | ω ∈ cochain R L K M n ∧ ∀ g : G, cochainAction ρL ρM g ω = ω}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ ↦ map_zero _⟩
  add_mem' {ω₁ ω₂} h₁ h₂ :=
    ⟨Submodule.add_mem _ h₁.1 h₂.1, fun g ↦ by rw [map_add, h₁.2 g, h₂.2 g]⟩
  smul_mem' c {ω} hω :=
    ⟨Submodule.smul_mem _ c hω.1, fun g ↦ by rw [map_smul, hω.2 g]⟩

@[simp] theorem mem_groupCochain_iff (K : LieSubalgebra R L) {n : ℕ}
    (ω : L [⋀^Fin n]→ₗ[R] M) :
    ω ∈ groupCochain R L M ρL ρM K n ↔
      ω ∈ cochain R L K M n ∧ ∀ g : G, cochainAction ρL ρM g ω = ω := by rfl

theorem groupCochain_eq_inf (K : LieSubalgebra R L) (n : ℕ) :
    groupCochain R L M ρL ρM K n =
      cochain R L K M n ⊓ (cochainAction (n := n) ρL ρM).invariants := by ext ω; rfl

variable {R L M}

/-- The Chevalley--Eilenberg differential preserves `G`-invariant `K`-basic cochains. -/
theorem d_mem_groupCochain (K : LieSubalgebra R L)
    (hL : ∀ g x y, ρL g ⁅x, y⁆ = ⁅ρL g x, ρL g y⁆)
    (hM : ∀ g x m, ρM g ⁅x, m⁆ = ⁅ρL g x, ρM g m⁆)
    {n : ℕ} {ω : L [⋀^Fin n]→ₗ[R] M} (hω : ω ∈ groupCochain R L M ρL ρM K n) :
    TauCeti.LieModule.Cohomology.d R L M n ω ∈ groupCochain R L M ρL ρM K (n + 1) := by
  rw [mem_groupCochain_iff] at hω ⊢
  exact ⟨d_mem_cochain hω.1, fun g ↦ by rw [cochainAction_d ρL ρM hL hM, hω.2 g]⟩

section GroupComplex
variable (R L M) (K : LieSubalgebra R L)
variable (hL : ∀ g x y, ρL g ⁅x, y⁆ = ⁅ρL g x, ρL g y⁆)
variable (hM : ∀ g x m, ρM g ⁅x, m⁆ = ⁅ρL g x, ρM g m⁆)

/-- The differential on `G`-invariant relative cochains `C^n(L, (K, G); M)`. -/
def groupD (n : ℕ) :
    groupCochain R L M ρL ρM K n →ₗ[R] groupCochain R L M ρL ρM K (n + 1) :=
  ((TauCeti.LieModule.Cohomology.d R L M n).comp
      (groupCochain R L M ρL ρM K n).subtype).codRestrict
    (groupCochain R L M ρL ρM K (n + 1)) fun ω ↦ d_mem_groupCochain ρL ρM K hL hM ω.property

theorem groupD_def (n : ℕ) (ω : groupCochain R L M ρL ρM K n) :
    groupD R L M ρL ρM K hL hM n ω =
      ⟨TauCeti.LieModule.Cohomology.d R L M n ω.val,
        d_mem_groupCochain ρL ρM K hL hM ω.property⟩ := by rfl

@[simp] theorem coe_groupD (n : ℕ) (ω : groupCochain R L M ρL ρM K n) :
    (groupD R L M ρL ρM K hL hM n ω : L [⋀^Fin (n + 1)]→ₗ[R] M) =
      TauCeti.LieModule.Cohomology.d R L M n ω.val := by rfl

@[simp] theorem groupD_groupD (n : ℕ) (ω : groupCochain R L M ρL ρM K n) :
    groupD R L M ρL ρM K hL hM (n + 1) (groupD R L M ρL ρM K hL hM n ω) = 0 :=
  Subtype.ext (TauCeti.LieModule.Cohomology.d_d n ω.val)

theorem groupD_comp_groupD (n : ℕ) :
    (groupD R L M ρL ρM K hL hM (n + 1)).comp (groupD R L M ρL ρM K hL hM n) = 0 :=
  LinearMap.ext (groupD_groupD R L M ρL ρM K hL hM n)

/-- The `G`-invariant relative cochain complex `C^•(L, (K, G); M)`. -/
@[expose] noncomputable def groupCochainComplex : CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of R (groupCochain R L M ρL ρM K n))
    (fun n ↦ ModuleCat.ofHom (groupD R L M ρL ρM K hL hM n)) fun n ↦ by
      rw [← ModuleCat.ofHom_comp, groupD_comp_groupD, ModuleCat.ofHom_zero]

@[simp] theorem groupCochainComplex_X (n : ℕ) :
    (groupCochainComplex R L M ρL ρM K hL hM).X n =
      ModuleCat.of R (groupCochain R L M ρL ρM K n) := by rfl

@[simp] theorem groupCochainComplex_d_succ (n : ℕ) :
    (groupCochainComplex R L M ρL ρM K hL hM).d n (n + 1) =
      ModuleCat.ofHom (groupD R L M ρL ρM K hL hM n) := by simp [groupCochainComplex]

/-- The `n`-th `G`-invariant relative cohomology `H^n(L, (K, G); M)`. -/
@[expose] noncomputable def groupCohomology (n : ℕ) : ModuleCat R :=
  (groupCochainComplex R L M ρL ρM K hL hM).homology n

theorem groupCohomology_def (n : ℕ) :
    groupCohomology R L M ρL ρM K hL hM n =
      (groupCochainComplex R L M ρL ρM K hL hM).homology n := by rfl

/-- Forgetful inclusion `C^•(L, (K, G); M) ⟶ C^•(L, K; M)`. -/
noncomputable def groupToRelativeComplex :
    groupCochainComplex R L M ρL ρM K hL hM ⟶ cochainComplex R L K M :=
  CochainComplex.ofHom
    (fun n ↦ ModuleCat.ofHom (Submodule.inclusion
      (fun ω hω ↦ ((mem_groupCochain_iff R L M ρL ρM K ω).mp hω).1))) fun n ↦ by
    rw [groupCochainComplex_d_succ, cochainComplex_d_succ]
    exact ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl

@[simp] theorem groupToRelativeComplex_f (n : ℕ) :
    (groupToRelativeComplex R L M ρL ρM K hL hM).f n =
      ModuleCat.ofHom (Submodule.inclusion
        (fun ω hω ↦ ((mem_groupCochain_iff R L M ρL ρM K ω).mp hω).1)) := by rfl

/-- Forgetful map `H^n(L, (K, G); M) ⟶ H^n(L, K; M)`. -/
noncomputable def groupToRelativeCohomology (n : ℕ) :
    groupCohomology R L M ρL ρM K hL hM n ⟶ cohomology R L K M n :=
  HomologicalComplex.homologyMap (groupToRelativeComplex R L M ρL ρM K hL hM) n

theorem groupToRelativeCohomology_def (n : ℕ) :
    groupToRelativeCohomology R L M ρL ρM K hL hM n =
      HomologicalComplex.homologyMap (groupToRelativeComplex R L M ρL ρM K hL hM) n := by rfl

/-- The kernel of `groupD` in degree `0` is canonically `R`-linearly equivalent to the
submodule of `(L, G)`-invariants `(LieModule.maxTrivSubmodule R L M) ⊓ ρM.invariants`. -/
noncomputable def kerGroupDZeroEquiv :
    LinearMap.ker (groupD R L M ρL ρM K hL hM 0) ≃ₗ[R]
      ↥((LieModule.maxTrivSubmodule R L M : Submodule R M) ⊓ ρM.invariants) where
  toFun ω :=
    ⟨ω.val.val ![],
      ⟨(LieModule.mem_maxTrivSubmodule R L M _).mpr fun x ↦ by
        have h0 : TauCeti.LieModule.Cohomology.d R L M 0 ω.val.val = 0 :=
          congrArg Subtype.val (LinearMap.mem_ker.mp ω.property)
        simpa [TauCeti.LieModule.Cohomology.d_zero_apply] using
          congrArg (fun η : L [⋀^Fin 1]→ₗ[R] M ↦ η ![x]) h0,
      fun g ↦ by
        have hg := congrArg (fun η : L [⋀^Fin 0]→ₗ[R] M ↦ η ![]) (ω.val.property.2 g)
        simpa [cochainAction_apply, Subsingleton.elim (fun i : Fin 0 ↦ ρL g⁻¹ (![] i)) ![]]
          using hg⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun m :=
    ⟨⟨AlternatingMap.constOfIsEmpty R L (Fin 0) m.val,
      ⟨(isBasic_zero_iff_apply R L K M _).mpr fun x _ ↦
          (LieModule.mem_maxTrivSubmodule R L M m.val).mp m.property.1 x,
        fun g ↦ AlternatingMap.ext fun _ ↦ m.property.2 g⟩⟩,
      LinearMap.mem_ker.mpr <| Subtype.ext <| AlternatingMap.ext fun v ↦ by
        rw [coe_groupD, TauCeti.LieModule.Cohomology.d_zero_apply]
        exact (LieModule.mem_maxTrivSubmodule R L M m.val).mp m.property.1 (v 0)⟩
  left_inv ω := Subtype.ext <| Subtype.ext <| AlternatingMap.ext fun v ↦
    congrArg ω.val.val (Subsingleton.elim ![] v)
  right_inv _ := rfl

@[simp] theorem kerGroupDZeroEquiv_apply (ω : LinearMap.ker (groupD R L M ρL ρM K hL hM 0)) :
    (kerGroupDZeroEquiv R L M ρL ρM K hL hM ω : M) = ω.val.val ![] := by rfl

@[simp] theorem kerGroupDZeroEquiv_symm_apply
    (m : ↥((LieModule.maxTrivSubmodule R L M : Submodule R M) ⊓ ρM.invariants))
    (v : Fin 0 → L) :
    ((kerGroupDZeroEquiv R L M ρL ρM K hL hM).symm m : groupCochain R L M ρL ρM K 0).val v =
      m.val := by rfl

/-- Degree-`0` `G`-invariant relative cohomology `H^0(L, (K, G); M)` is canonically
`R`-linearly equivalent to the submodule of `(L, G)`-invariants in `M`. -/
noncomputable def groupCohomologyZeroEquiv :
    groupCohomology R L M ρL ρM K hL hM 0 ≃ₗ[R]
      ↥((LieModule.maxTrivSubmodule R L M : Submodule R M) ⊓ ρM.invariants) :=
  (ofHomologyZeroEquivKer (fun n ↦ ModuleCat.of R (groupCochain R L M ρL ρM K n))
    (fun n ↦ ModuleCat.ofHom (groupD R L M ρL ρM K hL hM n))
    (fun n ↦ by rw [← ModuleCat.ofHom_comp, groupD_comp_groupD, ModuleCat.ofHom_zero])).trans
      (kerGroupDZeroEquiv R L M ρL ρM K hL hM)

end GroupComplex
end GroupInvariant

section GroupFunctoriality
universe u v w z
variable {R : Type u} [CommRing R] {G : Type z} [Group G]
variable {L : Type v} [LieRing L] [LieAlgebra R L]
variable {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M]
variable {N : Type w} [AddCommGroup N] [Module R N] [LieRingModule L N]

/-- An `(L, G)`-equivariant morphism intertwines `cochainAction`. -/
theorem absCochainMap_cochainAction (ρL : Representation R G L)
    (ρM : Representation R G M) (ρN : Representation R G N)
    (f : M →ₗ⁅R,L⁆ N) (hf : ∀ g m, f (ρM g m) = ρN g (f m))
    (g : G) (n : ℕ) (ω : L [⋀^Fin n]→ₗ[R] M) :
    absCochainMap f n (cochainAction ρL ρM g ω) =
      cochainAction ρL ρN g (absCochainMap f n ω) := by
  ext v; exact hf g (ω (fun i ↦ ρL g⁻¹ (v i)))

variable [LieModule R L M] [LieModule R L N]
variable {P : Type w} [AddCommGroup P] [Module R P] [LieRingModule L P] [LieModule R L P]
variable (K : LieSubalgebra R L) (ρL : Representation R G L)
variable (ρM : Representation R G M) (ρN : Representation R G N) (ρP : Representation R G P)

/-- Pushforward along an `(L, G)`-equivariant morphism preserves `groupCochain`. -/
theorem absCochainMap_mem_groupCochain (f : M →ₗ⁅R,L⁆ N)
    (hf : ∀ g m, f (ρM g m) = ρN g (f m)) {n : ℕ} {ω : L [⋀^Fin n]→ₗ[R] M}
    (hω : ω ∈ groupCochain R L M ρL ρM K n) :
    absCochainMap f n ω ∈ groupCochain R L N ρL ρN K n := by
  rw [mem_groupCochain_iff] at hω ⊢
  exact ⟨absCochainMap_mem_cochain K f hω.1, fun g ↦ by
    rw [← absCochainMap_cochainAction ρL ρM ρN f hf, hω.2 g]⟩

/-- Induced `R`-linear map on `G`-invariant relative `n`-cochains from `f : M →ₗ⁅R,L⁆ N`. -/
def mapGroupCochain (f : M →ₗ⁅R,L⁆ N) (hf : ∀ g m, f (ρM g m) = ρN g (f m)) (n : ℕ) :
    groupCochain R L M ρL ρM K n →ₗ[R] groupCochain R L N ρL ρN K n :=
  ((absCochainMap f n).comp (groupCochain R L M ρL ρM K n).subtype).codRestrict
    (groupCochain R L N ρL ρN K n) fun ω ↦
      absCochainMap_mem_groupCochain K ρL ρM ρN f hf ω.property

theorem mapGroupCochain_def (f : M →ₗ⁅R,L⁆ N) (hf : ∀ g m, f (ρM g m) = ρN g (f m)) (n : ℕ)
    (ω : groupCochain R L M ρL ρM K n) :
    mapGroupCochain K ρL ρM ρN f hf n ω =
      ⟨absCochainMap f n ω.val, absCochainMap_mem_groupCochain K ρL ρM ρN f hf ω.property⟩ := by rfl

@[simp] theorem coe_mapGroupCochain (f : M →ₗ⁅R,L⁆ N) (hf : ∀ g m, f (ρM g m) = ρN g (f m))
    (n : ℕ) (ω : groupCochain R L M ρL ρM K n) :
    (mapGroupCochain K ρL ρM ρN f hf n ω : L [⋀^Fin n]→ₗ[R] N) =
      absCochainMap f n ω.val := by rfl

variable (hL : ∀ g x y, ρL g ⁅x, y⁆ = ⁅ρL g x, ρL g y⁆)
variable (hM : ∀ g x m, ρM g ⁅x, m⁆ = ⁅ρL g x, ρM g m⁆)
variable (hN : ∀ g x y, ρN g ⁅x, y⁆ = ⁅ρL g x, ρN g y⁆)
variable (hP : ∀ g x p, ρP g ⁅x, p⁆ = ⁅ρL g x, ρP g p⁆)

/-- `mapGroupCochain` commutes with `groupD`. -/
theorem mapGroupCochain_groupD (f : M →ₗ⁅R,L⁆ N) (hf : ∀ g m, f (ρM g m) = ρN g (f m))
    (n : ℕ) (ω : groupCochain R L M ρL ρM K n) :
    mapGroupCochain K ρL ρM ρN f hf (n + 1) (groupD R L M ρL ρM K hL hM n ω) =
      groupD R L N ρL ρN K hL hN n (mapGroupCochain K ρL ρM ρN f hf n ω) :=
  Subtype.ext (absCochainMap_d f n ω.val)

/-- Morphism of `G`-invariant relative cochain complexes induced by `f : M →ₗ⁅R,L⁆ N`. -/
noncomputable def mapGroupCochainComplex (f : M →ₗ⁅R,L⁆ N)
    (hf : ∀ g m, f (ρM g m) = ρN g (f m)) :
    groupCochainComplex R L M ρL ρM K hL hM ⟶
      groupCochainComplex R L N ρL ρN K hL hN :=
  CochainComplex.ofHom (fun n ↦ ModuleCat.ofHom (mapGroupCochain K ρL ρM ρN f hf n))
    fun n ↦ by
      rw [groupCochainComplex_d_succ, groupCochainComplex_d_succ]
      exact ModuleCat.hom_ext <| LinearMap.ext fun ω ↦
        mapGroupCochain_groupD K ρL ρM ρN hL hM hN f hf n ω

@[simp] theorem mapGroupCochainComplex_f (f : M →ₗ⁅R,L⁆ N)
    (hf : ∀ g m, f (ρM g m) = ρN g (f m)) (n : ℕ) :
    (mapGroupCochainComplex K ρL ρM ρN hL hM hN f hf).f n =
      ModuleCat.ofHom (mapGroupCochain K ρL ρM ρN f hf n) := by rfl

@[simp] theorem mapGroupCochainComplex_id :
    mapGroupCochainComplex K ρL ρM ρM hL hM hM (LieModuleHom.id : M →ₗ⁅R,L⁆ M)
      (by intro _ _; rfl) = 𝟙 (groupCochainComplex R L M ρL ρM K hL hM) :=
  HomologicalComplex.hom_ext _ _ fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun _ ↦
    Subtype.ext <| AlternatingMap.ext fun _ ↦ rfl

theorem mapGroupCochainComplex_comp
    (g : N →ₗ⁅R,L⁆ P) (hg : ∀ γ y, g (ρN γ y) = ρP γ (g y))
    (f : M →ₗ⁅R,L⁆ N) (hf : ∀ γ m, f (ρM γ m) = ρN γ (f m)) :
    mapGroupCochainComplex K ρL ρM ρP hL hM hP (g.comp f)
        (fun γ m ↦ by change g (f (ρM γ m)) = ρP γ (g (f m)); rw [hf, hg]) =
      mapGroupCochainComplex K ρL ρM ρN hL hM hN f hf ≫
        mapGroupCochainComplex K ρL ρN ρP hL hN hP g hg :=
  HomologicalComplex.hom_ext _ _ fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun _ ↦
    Subtype.ext <| AlternatingMap.ext fun _ ↦ rfl

/-- Induced morphism `H^n(L, (K, G); M) ⟶ H^n(L, (K, G); N)`. -/
noncomputable def mapGroupCohomology (f : M →ₗ⁅R,L⁆ N)
    (hf : ∀ g m, f (ρM g m) = ρN g (f m)) (n : ℕ) :
    groupCohomology R L M ρL ρM K hL hM n ⟶
      groupCohomology R L N ρL ρN K hL hN n :=
  HomologicalComplex.homologyMap
    (mapGroupCochainComplex K ρL ρM ρN hL hM hN f hf) n

theorem mapGroupCohomology_def (f : M →ₗ⁅R,L⁆ N) (hf : ∀ g m, f (ρM g m) = ρN g (f m))
    (n : ℕ) :
    mapGroupCohomology K ρL ρM ρN hL hM hN f hf n =
      HomologicalComplex.homologyMap
        (mapGroupCochainComplex K ρL ρM ρN hL hM hN f hf) n := by rfl

@[simp] theorem mapGroupCohomology_id (n : ℕ) :
    mapGroupCohomology K ρL ρM ρM hL hM hM (LieModuleHom.id : M →ₗ⁅R,L⁆ M)
      (by intro _ _; rfl) n = 𝟙 (groupCohomology R L M ρL ρM K hL hM n) := by
  change HomologicalComplex.homologyMap
    (mapGroupCochainComplex K ρL ρM ρM hL hM hM LieModuleHom.id (by intro _ _; rfl)) n = _
  rw [mapGroupCochainComplex_id, HomologicalComplex.homologyMap_id]; rfl

theorem mapGroupCohomology_comp
    (g : N →ₗ⁅R,L⁆ P) (hg : ∀ γ y, g (ρN γ y) = ρP γ (g y))
    (f : M →ₗ⁅R,L⁆ N) (hf : ∀ γ m, f (ρM γ m) = ρN γ (f m)) (n : ℕ) :
    mapGroupCohomology K ρL ρM ρP hL hM hP (g.comp f)
        (fun γ m ↦ by change g (f (ρM γ m)) = ρP γ (g (f m)); rw [hf, hg]) n =
      mapGroupCohomology K ρL ρM ρN hL hM hN f hf n ≫
        mapGroupCohomology K ρL ρN ρP hL hN hP g hg n := by
  rw [mapGroupCohomology_def, mapGroupCochainComplex_comp,
    HomologicalComplex.homologyMap_comp]; rfl

/-- Every `(L, G)`-equivariant equivalence `e : M ≃ₗ⁅R,L⁆ N` induces a canonical
isomorphism `H^n(L, (K, G); M) ≅ H^n(L, (K, G); N)` in every degree `n`. -/
noncomputable def groupIsoOfEquiv (e : M ≃ₗ⁅R,L⁆ N) (he : ∀ g m, e (ρM g m) = ρN g (e m))
    (n : ℕ) :
    groupCohomology R L M ρL ρM K hL hM n ≅
      groupCohomology R L N ρL ρN K hL hN n :=
  have he_symm : ∀ g y, e.symm (ρN g y) = ρM g (e.symm y) := fun g y ↦
    e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply])
  { hom := mapGroupCohomology K ρL ρM ρN hL hM hN e.toLieModuleHom he n
    inv := mapGroupCohomology K ρL ρN ρM hL hN hM e.symm.toLieModuleHom he_symm n
    hom_inv_id := by
      rw [← mapGroupCohomology_comp]
      have hcomp : e.symm.toLieModuleHom.comp e.toLieModuleHom = LieModuleHom.id := by
        ext m; exact e.symm_apply_apply m
      refine Eq.trans ?_ (mapGroupCohomology_id K ρL ρM hL hM n); congr 1
    inv_hom_id := by
      rw [← mapGroupCohomology_comp]
      have hcomp : e.toLieModuleHom.comp e.symm.toLieModuleHom = LieModuleHom.id := by
        ext y; exact e.apply_symm_apply y
      refine Eq.trans ?_ (mapGroupCohomology_id K ρL ρN hL hN n); congr 1 }

@[simp] theorem groupIsoOfEquiv_hom (e : M ≃ₗ⁅R,L⁆ N)
    (he : ∀ g m, e (ρM g m) = ρN g (e m)) (n : ℕ) :
    (groupIsoOfEquiv K ρL ρM ρN hL hM hN e he n).hom =
      mapGroupCohomology K ρL ρM ρN hL hM hN e.toLieModuleHom he n := by rfl

@[simp] theorem groupIsoOfEquiv_inv (e : M ≃ₗ⁅R,L⁆ N)
    (he : ∀ g m, e (ρM g m) = ρN g (e m)) (n : ℕ) :
    (groupIsoOfEquiv K ρL ρM ρN hL hM hN e he n).inv =
      mapGroupCohomology K ρL ρN ρM hL hN hM e.symm.toLieModuleHom
        (fun g y ↦ e.injective (by
          change e (e.symm (ρN g y)) = e (ρM g (e.symm y))
          rw [e.apply_symm_apply, he, e.apply_symm_apply])) n := by rfl

/-- `R`-linear equivalence on `G`-invariant relative cohomology induced by an
`(L, G)`-equivariant equivalence `e : M ≃ₗ⁅R,L⁆ N`. -/
noncomputable def groupLinearEquivOfEquiv (e : M ≃ₗ⁅R,L⁆ N)
    (he : ∀ g m, e (ρM g m) = ρN g (e m)) (n : ℕ) :
    groupCohomology R L M ρL ρM K hL hM n ≃ₗ[R]
      groupCohomology R L N ρL ρN K hL hN n :=
  (groupIsoOfEquiv K ρL ρM ρN hL hM hN e he n).toLinearEquiv

theorem groupLinearEquivOfEquiv_def (e : M ≃ₗ⁅R,L⁆ N)
    (he : ∀ g m, e (ρM g m) = ρN g (e m)) (n : ℕ) :
    groupLinearEquivOfEquiv K ρL ρM ρN hL hM hN e he n =
      (groupIsoOfEquiv K ρL ρM ρN hL hM hN e he n).toLinearEquiv := by rfl

@[simp] theorem groupLinearEquivOfEquiv_apply (e : M ≃ₗ⁅R,L⁆ N)
    (he : ∀ g m, e (ρM g m) = ρN g (e m)) (n : ℕ)
    (c : groupCohomology R L M ρL ρM K hL hM n) :
    groupLinearEquivOfEquiv K ρL ρM ρN hL hM hN e he n c =
      mapGroupCohomology K ρL ρM ρN hL hM hN e.toLieModuleHom he n c := by rfl

end GroupFunctoriality

/-! ### Concrete `[Nontrivial R]` witness on `R × R` -/

section Witness

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R : Type*) [CommRing R]

/-- The first-axis Lie subalgebra `R × {0}` inside the abelian Lie algebra `R × R`. -/
def fstSubalgebra : LieSubalgebra R (R × R) where
  carrier := {p | p.2 = 0}
  add_mem' {a b} ha hb := by change a.2 + b.2 = 0; rw [ha, hb, add_zero]
  zero_mem' := rfl
  smul_mem' c {a} ha := by change c * a.2 = 0; rw [ha, mul_zero]
  lie_mem' {a b} _ _ := by change a.2 * b.2 - b.2 * a.2 = 0; ring

@[simp] theorem mem_fstSubalgebra_iff (p : R × R) : p ∈ fstSubalgebra R ↔ p.2 = 0 := by rfl

/-- The `1`-cochain `(x, y) ↦ y` on `R × R` valued in the trivial module `R`. -/
def sndOneCochain : (R × R) [⋀^Fin 1]→ₗ[R] TrivialLieModule R (R × R) R :=
  (TauCeti.LieModule.Cohomology.oneCochainEquiv R (R × R)
    (TrivialLieModule R (R × R) R)).symm
    ((TrivialLieModule.equiv R (R × R) R).symm.toLinearMap.comp (LinearMap.snd R R R))

@[simp] theorem sndOneCochain_apply (v : Fin 1 → R × R) :
    sndOneCochain R v = (TrivialLieModule.equiv R (R × R) R).symm (v 0).2 := by
  simp [sndOneCochain]

/-- The `1`-cochain `(x, y) ↦ y` is basic with respect to `K = R × {0}`. -/
theorem sndOneCochain_mem_cochain :
    sndOneCochain R ∈ cochain R (R × R) (fstSubalgebra R)
      (TrivialLieModule R (R × R) R) 1 := by
  rw [mem_cochain_succ_iff]
  refine ⟨fun p hp ↦ ?_, fun p _ ↦ ?_⟩
  · ext u; rw [AlternatingMap.curryLeft_apply_apply, sndOneCochain_apply]
    change (TrivialLieModule.equiv R (R × R) R).symm p.2 = 0
    rw [(mem_fstSubalgebra_iff R p).mp hp, map_zero]
  · ext v
    have hbr : ⁅p, v 0⁆ = (0 : R × R) := by ext <;> simp [Ring.lie_def, mul_comm]
    simp [AlternatingMap.lie_apply, hbr, trivial_lie_zero]

/-- The `1`-cochain `(x, y) ↦ x` is not basic with respect to `K = R × {0}` over a
nontrivial commutative ring `R`. -/
theorem not_isBasic_fst_prod [Nontrivial R] :
    ¬ IsBasic R (R × R) (fstSubalgebra R) (TrivialLieModule R (R × R) R) 1
      ((TauCeti.LieModule.Cohomology.oneCochainEquiv R (R × R)
        (TrivialLieModule R (R × R) R)).symm
        ((TrivialLieModule.equiv R (R × R) R).symm.toLinearMap.comp
          (LinearMap.fst R R R))) := by
  intro h
  have h1 := congrArg (fun η : (R × R) [⋀^Fin 0]→ₗ[R] TrivialLieModule R (R × R) R ↦
    TrivialLieModule.equiv R (R × R) R (η ![])) (h.1 (1, 0) rfl)
  simp at h1

private def cochainOneProdEquiv :
    cochain R (R × R) (fstSubalgebra R) (TrivialLieModule R (R × R) R) 1 ≃ₗ[R] R where
  toFun ω := TrivialLieModule.equiv R (R × R) R (ω.val ![(0, 1)])
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := map_smul _ _ _
  invFun r := ⟨r • sndOneCochain R, Submodule.smul_mem _ r (sndOneCochain_mem_cochain R)⟩
  left_inv ω := Subtype.ext <| AlternatingMap.ext fun v ↦ by
    have hv : v = ![((v 0).1, 0) + (v 0).2 • ((0 : R), (1 : R))] := by
      funext i; fin_cases i; exact Prod.ext (by simp) (by simp)
    have hfst : ω.val ![((v 0).1, 0)] = 0 := by
      simpa [AlternatingMap.curryLeft_apply_apply] using
        congrArg (fun η : (R × R) [⋀^Fin 0]→ₗ[R] TrivialLieModule R (R × R) R ↦ η ![])
          (ω.property.1 ((v 0).1, 0) rfl)
    have hval : ω.val v = (v 0).2 • ω.val ![(0, 1)] := by
      conv_lhs => rw [hv]
      have hlin := (TauCeti.LieModule.Cohomology.oneCochainEquiv R (R × R)
        (TrivialLieModule R (R × R) R) ω.val).map_add ((v 0).1, 0)
        ((v 0).2 • ((0 : R), (1 : R)))
      have hsmul := (TauCeti.LieModule.Cohomology.oneCochainEquiv R (R × R)
        (TrivialLieModule R (R × R) R) ω.val).map_smul (v 0).2 ((0 : R), (1 : R))
      simp only [TauCeti.LieModule.Cohomology.oneCochainEquiv_apply] at hlin hsmul
      rw [hlin, hfst, zero_add, hsmul]
    rw [hval]; apply (TrivialLieModule.equiv R (R × R) R).injective
    simp [sndOneCochain_apply, mul_comm]
  right_inv r := by simp [sndOneCochain_apply]

private theorem d_prod_eq_zero (n : ℕ) :
    d R (R × R) (fstSubalgebra R) (TrivialLieModule R (R × R) R) n = 0 := by
  ext ω v; rw [coe_d, LinearMap.zero_apply]
  change TauCeti.LieModule.Cohomology.d R (R × R) (TrivialLieModule R (R × R) R) n ω.val v = 0
  cases n with
  | zero => rw [TauCeti.LieModule.Cohomology.d_zero_apply]; rfl
  | succ m =>
    rw [TauCeti.LieModule.Cohomology.d_succ_apply]
    have h1 : ∀ i : Fin (m + 2),
        ⁅v i, ω.val (i.removeNth v)⁆ = (0 : TrivialLieModule R (R × R) R) := fun _ ↦ rfl
    have h2 : ∀ (i : Fin (m + 1)) (j : Fin (m + 1)),
        ω.val (Matrix.vecCons ⁅v i.castSucc, v j.succ⁆
          (j.removeNth (i.castSucc.removeNth v))) = 0 := fun i j ↦ by
      have hbr : ⁅v i.castSucc, v j.succ⁆ = (0 : R × R) := by
        ext <;> simp [Ring.lie_def, mul_comm]
      rw [hbr]; exact ω.val.map_coord_zero (i := 0) rfl
    simp [h1, h2]

private noncomputable def cohomologyOneProdEquivCochain :
    cohomology R (R × R) (fstSubalgebra R) (TrivialLieModule R (R × R) R) 1 ≃ₗ[R]
      cochain R (R × R) (fstSubalgebra R) (TrivialLieModule R (R × R) R) 1 := by
  let C := cochainComplex R (R × R) (fstSubalgebra R) (TrivialLieModule R (R × R) R)
  have hf : (C.sc' 0 1 2).f = 0 := by
    change C.d 0 1 = 0; rw [cochainComplex_d_succ, d_prod_eq_zero, ModuleCat.ofHom_zero]; rfl
  have hg : (C.sc' 0 1 2).g = 0 := by
    change C.d 1 2 = 0; rw [cochainComplex_d_succ, d_prod_eq_zero, ModuleCat.ofHom_zero]; rfl
  have hker : LinearMap.ker (C.sc' 0 1 2).g.hom = ⊤ := by rw [hg]; exact LinearMap.ker_zero
  have hrng : LinearMap.range (C.sc' 0 1 2).moduleCatToCycles = ⊥ := by
    rw [LinearMap.range_eq_bot]; ext ω
    change ((C.sc' 0 1 2).f ω : C.X 1) = 0; rw [hf]; rfl
  let eIso := C.homologyIsoSc' 0 1 2 (by simp) (by simp) ≪≫
    (C.sc' 0 1 2).moduleCatHomologyIso
  exact eIso.toLinearEquiv.trans <|
    (Submodule.quotEquivOfEqBot _ hrng).trans (LinearEquiv.ofTop _ hker)

/-- In degree `1`, the relative cohomology of the abelian Lie algebra `R × R` relative to
`K = R × {0}` with trivial coefficients `R` is canonically `R`-linearly equivalent to `R`. -/
noncomputable def cohomologyOneProdEquiv :
    cohomology R (R × R) (fstSubalgebra R) (TrivialLieModule R (R × R) R) 1 ≃ₗ[R] R :=
  (cohomologyOneProdEquivCochain R).trans (cochainOneProdEquiv R)

/-- Over any nontrivial commutative ring `R`, the `1`-cochain `(x, y) ↦ y` (`sndOneCochain`)
defines a nonzero cohomology class in `H^1(R × R, R × {0}; R)`. -/
theorem exists_ne_zero_cohomology_one_prod [Nontrivial R] :
    ∃ c : cohomology R (R × R) (fstSubalgebra R) (TrivialLieModule R (R × R) R) 1,
      c ≠ 0 ∧ cohomologyOneProdEquiv R c = 1 := by
  let ω : cochain R (R × R) (fstSubalgebra R) (TrivialLieModule R (R × R) R) 1 :=
    ⟨sndOneCochain R, sndOneCochain_mem_cochain R⟩
  refine ⟨(cohomologyOneProdEquivCochain R).symm ω, ?_, ?_⟩
  · intro h0
    have hω0 : ω = 0 :=
      (cohomologyOneProdEquivCochain R).symm.injective (h0.trans (map_zero _).symm)
    have h1 := congrArg (fun η : cochain R (R × R) (fstSubalgebra R)
        (TrivialLieModule R (R × R) R) 1 ↦
        TrivialLieModule.equiv R (R × R) R (η.val ![(0, 1)])) hω0
    simp [ω, sndOneCochain_apply] at h1
  · change cochainOneProdEquiv R
      ((cohomologyOneProdEquivCochain R) ((cohomologyOneProdEquivCochain R).symm ω)) = 1
    rw [(cohomologyOneProdEquivCochain R).apply_symm_apply]
    change TrivialLieModule.equiv R (R × R) R (sndOneCochain R ![(0, 1)]) = 1
    simp [sndOneCochain_apply]

/-- Over any nontrivial commutative ring `R`, `H^1(R × R, R × {0}; R)` is nontrivial. -/
theorem nontrivial_cohomology_one_prod [Nontrivial R] :
    Nontrivial (cohomology R (R × R) (fstSubalgebra R)
      (TrivialLieModule R (R × R) R) 1) :=
  (cohomologyOneProdEquiv R).symm.injective.nontrivial

end Witness

end LieModule.RelativeCohomology
