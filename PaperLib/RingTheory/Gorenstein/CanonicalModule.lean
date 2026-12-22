module

public import PaperLib.RingTheory.Artinian.GorensteinSocle
public import PaperLib.RingTheory.Gorenstein.DualizingBimodule

/-!
# Canonical Modules and Zero-Dimensional Matlis Duality

Let `(R, 𝔪)` be a commutative local ring. Building on `Module.IsCanonicalModule` and `Ideal.socle`
from `PaperLib.RingTheory.Artinian.GorensteinSocle`, `TauCeti.MatlisDual.ringEquivSelf` from
`PaperLib.RingTheory.Gorenstein.DualizingBimodule`, `Ideal.quotientLinearMapEquivTorsionBySet`,
and `TauCeti.IsEssential`, this module develops chosen simple-module local equivalences, Baer
exactness and ideal-restriction duality on `TauCeti.MatlisDual`, zero-dimensional Matlis biduality
(`evalEquiv`), homothety endomorphism isomorphisms (`lsmulEquiv`, `endRingEquiv`),
double-annihilator identities, uniqueness of canonical modules
(`Module.IsCanonicalModule.linearEquiv`), universe lowering (`SameUnivCarrier`), and surjective
local change of rings (`matlisDual_of_surjective`, `torsionBySet_of_quotient`).

## Main declarations

- `IsLocalRing.linearEquivQuotientMaximalIdealOfIsSimpleModule`,
  `IsLocalRing.linearEquivOfIsSimpleModule`, `Ideal.socle_eq_torsionBySet`.
- `TauCeti.MatlisDual.prodLinearEquiv`, `TauCeti.MatlisDual.map_exact_of_exact`,
  `TauCeti.MatlisDual.length_eq_add_of_exact`,
  `TauCeti.MatlisDual.quotientLinearEquivTorsionBySet`,
  `TauCeti.MatlisDual.quotientTorsionBySetEquivIdeal`.
- `Module.isCanonicalModule_iff_torsionBySet`, `Module.IsCanonicalModule.evalEquiv`,
  `Module.IsCanonicalModule.lsmulEquiv`, `Module.IsCanonicalModule.endRingEquiv`,
  `Module.IsCanonicalModule.annihilator_torsionBySet_eq`,
  `Module.IsCanonicalModule.torsionBySet_annihilator_eq`.
- `Module.IsCanonicalModule.linearEquiv`, `Module.IsCanonicalModule.SameUnivCarrier`,
  `Module.Baer.matlisDual`, `Module.IsCanonicalModule.matlisDual_of_surjective`,
  `Module.IsCanonicalModule.torsionBySet_of_quotient`.
-/

@[expose] public section

open MulOpposite
open scoped Pointwise

section SimpleModuleLocal

/-- For any ideal `I` of a commutative semiring `R` and `R`-module `M`, `I.socle M` coincides with
`Submodule.torsionBySet R M I`. -/
theorem Ideal.socle_eq_torsionBySet {R : Type*} [CommSemiring R] (I : Ideal R)
    (M : Type*) [AddCommMonoid M] [Module R M] :
    I.socle M = Submodule.torsionBySet R M I := by
  ext x
  rw [Ideal.mem_socle_iff, Submodule.mem_torsionBySet_iff]
  exact ⟨fun h ⟨a, ha⟩ ↦ h a ha, fun h a ha ↦ h ⟨a, ha⟩⟩

namespace IsLocalRing

variable (R M N : Type*) [CommRing R] [IsLocalRing R]
  [AddCommGroup M] [Module R M] [IsSimpleModule R M]
  [AddCommGroup N] [Module R N] [IsSimpleModule R N]

/-- Chosen `R`-linear equivalence `M ≃ₗ[R] R ⧸ 𝔪` for a simple module `M` over `(R, 𝔪)`. -/
noncomputable def linearEquivQuotientMaximalIdealOfIsSimpleModule :
    M ≃ₗ[R] (R ⧸ maximalIdeal R) :=
  Classical.choice (nonempty_linearEquiv_quotient_maximalIdeal_of_isSimpleModule R M)

/-- Definitional characterization of `linearEquivQuotientMaximalIdealOfIsSimpleModule`. -/
theorem linearEquivQuotientMaximalIdealOfIsSimpleModule_def :
    linearEquivQuotientMaximalIdealOfIsSimpleModule R M =
      Classical.choice (nonempty_linearEquiv_quotient_maximalIdeal_of_isSimpleModule R M) := rfl

/-- Chosen `R`-linear equivalence `M ≃ₗ[R] N` between two simple modules over a local ring `R`. -/
noncomputable def linearEquivOfIsSimpleModule : M ≃ₗ[R] N :=
  (linearEquivQuotientMaximalIdealOfIsSimpleModule R M).trans
    (linearEquivQuotientMaximalIdealOfIsSimpleModule R N).symm

/-- Definitional characterization of `linearEquivOfIsSimpleModule R M N`. -/
theorem linearEquivOfIsSimpleModule_def :
    linearEquivOfIsSimpleModule R M N =
      (linearEquivQuotientMaximalIdealOfIsSimpleModule R M).trans
        (linearEquivQuotientMaximalIdealOfIsSimpleModule R N).symm := rfl

/-- Evaluation of `linearEquivOfIsSimpleModule R M N` on `m : M`. -/
@[simp, grind =] theorem linearEquivOfIsSimpleModule_apply (m : M) :
    linearEquivOfIsSimpleModule R M N m =
      (linearEquivQuotientMaximalIdealOfIsSimpleModule R N).symm
        (linearEquivQuotientMaximalIdealOfIsSimpleModule R M m) := rfl

/-- The inverse of `linearEquivOfIsSimpleModule R M N` is `linearEquivOfIsSimpleModule R N M`. -/
@[simp, grind =] theorem linearEquivOfIsSimpleModule_symm :
    (linearEquivOfIsSimpleModule R M N).symm = linearEquivOfIsSimpleModule R N M := rfl


end IsLocalRing

/-- Every simple `R`-submodule `S` of an `R`-module `P` over `(R, 𝔪)` lies in `P[𝔪]`. -/
theorem IsLocalRing.le_torsionBySet_maximalIdeal_of_isSimpleModule {R P : Type*}
    [CommRing R] [IsLocalRing R] [AddCommGroup P] [Module R P]
    (S : Submodule R P) [IsSimpleModule R S] :
    S ≤ Submodule.torsionBySet R P (IsLocalRing.maximalIdeal R) := by
  rw [← Ideal.socle_eq_torsionBySet]
  exact Submodule.le_socle_maximalIdeal_of_isAtom (isSimpleModule_iff_isAtom.mp inferInstance)

end SimpleModuleLocal

section MatlisDualBaer

namespace TauCeti.MatlisDual

variable {R ω M N P : Type*} [CommRing R] [AddCommGroup ω] [Module R ω]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

variable (R ω M N) in
/-- Binary product decomposition `D_ω(M × N) ≃ₗ[R] D_ω(M) × D_ω(N)` for `TauCeti.MatlisDual`. -/
noncomputable def prodLinearEquiv :
    MatlisDual R ω (M × N) ≃ₗ[R] MatlisDual R ω M × MatlisDual R ω N :=
  (equivLinearMap R ω (M × N)).trans ((LinearMap.coprodEquiv R).symm.trans
    ((equivLinearMap R ω M).symm.prodCongr (equivLinearMap R ω N).symm))

/-- Definitional characterization of `prodLinearEquiv R ω M N`. -/
theorem prodLinearEquiv_def :
    prodLinearEquiv R ω M N = (equivLinearMap R ω (M × N)).trans
      ((LinearMap.coprodEquiv R).symm.trans
        ((equivLinearMap R ω M).symm.prodCongr (equivLinearMap R ω N).symm)) := rfl

/-- First component of `prodLinearEquiv R ω M N φ` evaluated at `m : M`. -/
@[simp, grind =] theorem prodLinearEquiv_apply_fst (φ : MatlisDual R ω (M × N)) (m : M) :
    equivLinearMap R ω M (prodLinearEquiv R ω M N φ).1 m =
      equivLinearMap R ω (M × N) φ (m, 0) := by simp [prodLinearEquiv]

/-- Second component of `prodLinearEquiv R ω M N φ` evaluated at `n : N`. -/
@[simp, grind =] theorem prodLinearEquiv_apply_snd (φ : MatlisDual R ω (M × N)) (n : N) :
    equivLinearMap R ω N (prodLinearEquiv R ω M N φ).2 n =
      equivLinearMap R ω (M × N) φ (0, n) := by simp [prodLinearEquiv]

/-- Evaluation of `(prodLinearEquiv R ω M N).symm ψ` on `x : M × N`. -/
@[simp, grind =] theorem prodLinearEquiv_symm_apply
    (ψ : MatlisDual R ω M × MatlisDual R ω N) (x : M × N) :
    equivLinearMap R ω (M × N) ((prodLinearEquiv R ω M N).symm ψ) x =
      equivLinearMap R ω M ψ.1 x.1 + equivLinearMap R ω N ψ.2 x.2 := by simp [prodLinearEquiv]

/-- Precomposition `TauCeti.MatlisDual.map` along a surjective linear map is injective. -/
theorem map_injective_of_surjective {f : M →ₗ[R] N} (hf : Function.Surjective f) :
    Function.Injective (map (R := R) (E := ω) f) := fun _ _ h ↦
  MatlisDual.ext fun n ↦ by obtain ⟨m, rfl⟩ := hf n; simpa using congr(equivLinearMap R ω M $h m)

/-- If `Module.Baer R ω` holds and `f : M →ₗ[R] N` is injective, then `TauCeti.MatlisDual.map f`
is surjective. -/
theorem map_surjective_of_injective (hω : Module.Baer R ω) {f : M →ₗ[R] N}
    (hf : Function.Injective f) : Function.Surjective (map (R := R) (E := ω) f) := fun φ ↦ by
  obtain ⟨ψ, hψ⟩ := hω.extension_property f hf (equivLinearMap R ω M φ)
  exact ⟨(equivLinearMap R ω N).symm ψ, MatlisDual.ext fun m ↦ by
    simpa using DFunLike.congr_fun hψ m⟩

/-- If `Module.Baer R ω` holds and `M →[f] N →[g] P` is exact, then the dual sequence under
`TauCeti.MatlisDual.map` is exact. -/
theorem map_exact_of_exact (hω : Module.Baer R ω) {f : M →ₗ[R] N} {g : N →ₗ[R] P}
    (hfg : Function.Exact f g) :
    Function.Exact (map (R := R) (E := ω) g) (map (R := R) (E := ω) f) := fun φ ↦ by
  refine ⟨fun hφ ↦ ?_,
    fun ⟨ψ, hψ⟩ ↦ hψ ▸ MatlisDual.ext fun m ↦ by simp [hfg.apply_apply_eq_zero]⟩
  have hle : LinearMap.ker g ≤ LinearMap.ker (equivLinearMap R ω N φ) := by
    rw [LinearMap.exact_iff.mp hfg, LinearMap.range_le_ker_iff]
    ext m; simpa using congr(equivLinearMap R ω M $hφ m)
  let φR : LinearMap.range g →ₗ[R] ω :=
    (LinearMap.ker g).liftQ (equivLinearMap R ω N φ) hle ∘ₗ g.quotKerEquivRange.symm.toLinearMap
  obtain ⟨ψ, hψ⟩ := hω.extension_property (LinearMap.range g).subtype
    (Submodule.subtype_injective _) φR
  refine ⟨(equivLinearMap R ω P).symm ψ, MatlisDual.ext fun n ↦ ?_⟩
  have hn := DFunLike.congr_fun hψ ⟨g n, LinearMap.mem_range_self g n⟩
  have hsymm : g.quotKerEquivRange.symm ⟨g n, LinearMap.mem_range_self g n⟩ =
      (LinearMap.ker g).mkQ n := g.quotKerEquivRange.injective (by simp)
  simpa [φR, hsymm] using hn

/-- Jordan–Hölder length additivity of `TauCeti.MatlisDual` on short exact sequences. -/
theorem length_eq_add_of_exact (hω : Module.Baer R ω) {f : N →ₗ[R] M} {g : M →ₗ[R] P}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g) :
    Module.length R (MatlisDual R ω M) =
      Module.length R (MatlisDual R ω P) + Module.length R (MatlisDual R ω N) :=
  Module.length_eq_add_of_exact
    ((map (R := R) (E := ω) g).restrictScalars R) ((map (R := R) (E := ω) f).restrictScalars R)
    (map_injective_of_surjective hg) (map_surjective_of_injective hω hf)
    (map_exact_of_exact hω hfg)

/-- Naturality of `TauCeti.MatlisDual.evalₗ` along an `R`-linear map `f : M →ₗ[R] N`. -/
theorem evalₗ_naturality (f : M →ₗ[R] N) :
    ((map (R := R) (E := ω) ((map (R := R) (E := ω) f).restrictScalars R)).restrictScalars R) ∘ₗ
        evalₗ R ω M = evalₗ R ω N ∘ₗ f := by ext m ψ; simp

/-- Pointwise naturality of `TauCeti.MatlisDual.evalₗ` along an `R`-linear map `f : M →ₗ[R] N`. -/
@[simp, grind =] theorem evalₗ_naturality_apply (f : M →ₗ[R] N) (m : M) :
    map (R := R) (E := ω) ((map (R := R) (E := ω) f).restrictScalars R) (evalₗ R ω M m) =
      evalₗ R ω N (f m) := by ext ψ; simp

variable (ω) in
/-- `(R ⧸ I)`-linear equivalence `D_ω(R ⧸ I) ≃ₗ[R ⧸ I] ω[I]` given by evaluation at `1`. -/
noncomputable def quotientLinearEquivTorsionBySet (I : Ideal R) :
    MatlisDual R ω (R ⧸ I) ≃ₗ[R ⧸ I] Submodule.torsionBySet R ω I :=
  let e := (equivLinearMap R ω (R ⧸ I)).trans (I.quotientLinearMapEquivTorsionBySet ω)
  { toFun := e
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_add' := e.map_add
    map_smul' := fun q φ ↦ by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      apply Subtype.ext
      rw [RingHom.id_apply, ← Ideal.Quotient.algebraMap_eq, IsScalarTower.algebraMap_smul,
        IsScalarTower.algebraMap_smul, map_smul, SetLike.val_smul] }

/-- Coercion to `ω` of `quotientLinearEquivTorsionBySet ω I φ` equals `φ 1`. -/
@[simp, grind =] theorem coe_quotientLinearEquivTorsionBySet_apply
    (I : Ideal R) (φ : MatlisDual R ω (R ⧸ I)) :
    (quotientLinearEquivTorsionBySet ω I φ : ω) = equivLinearMap R ω (R ⧸ I) φ 1 := by
  simp [quotientLinearEquivTorsionBySet]

/-- Evaluation of `(quotientLinearEquivTorsionBySet ω I).symm u` on `Ideal.Quotient.mk I r`. -/
@[simp, grind =] theorem quotientLinearEquivTorsionBySet_symm_apply_mk (I : Ideal R)
    (u : Submodule.torsionBySet R ω I) (r : R) :
    equivLinearMap R ω (R ⧸ I)
        ((quotientLinearEquivTorsionBySet ω I).symm u) (Ideal.Quotient.mk I r) =
      r • (u : ω) := by
  simp [quotientLinearEquivTorsionBySet]

variable (ω) in
/-- Canonical `R`-linear restriction map `ω →ₗ[R] D_ω(I)` sending `u ∈ ω` to `a ↦ a • u`. -/
noncomputable def idealRestriction (I : Ideal R) : ω →ₗ[R] MatlisDual R ω I :=
  ((map (R := R) (E := ω) I.subtype).restrictScalars R) ∘ₗ (ringEquivSelf R ω).symm.toLinearMap

/-- Definitional characterization of `idealRestriction ω I`. -/
theorem idealRestriction_def (I : Ideal R) :
    idealRestriction ω I = ((map (R := R) (E := ω) I.subtype).restrictScalars R) ∘ₗ
      (ringEquivSelf R ω).symm.toLinearMap := rfl

/-- Evaluation of `idealRestriction ω I u` at `a : I` equals `(a : R) • u`. -/
@[simp, grind =] theorem idealRestriction_apply (I : Ideal R) (u : ω) (a : I) :
    equivLinearMap R ω I (idealRestriction ω I u) a = (a : R) • u := by simp [idealRestriction]

/-- The kernel of `TauCeti.MatlisDual.idealRestriction` is `Submodule.torsionBySet R ω I`. -/
@[simp, grind =] theorem ker_idealRestriction (I : Ideal R) :
    LinearMap.ker (idealRestriction ω I) = Submodule.torsionBySet R ω I := by
  ext u; rw [LinearMap.mem_ker, Submodule.mem_torsionBySet_iff, MatlisDual.ext_iff]; simp

/-- When `Module.Baer R ω` holds, `TauCeti.MatlisDual.idealRestriction ω I` is surjective. -/
theorem idealRestriction_surjective (I : Ideal R) (hω : Module.Baer R ω) :
    Function.Surjective (idealRestriction ω I) :=
  (map_surjective_of_injective hω (Submodule.subtype_injective I)).comp
    (ringEquivSelf R ω).symm.surjective

/-- Canonical `R`-linear isomorphism `(ω ⧸ ω[I]) ≃ₗ[R] D_ω(I)` for a Baer `R`-module `ω`. -/
noncomputable def quotientTorsionBySetEquivIdeal (I : Ideal R) (hω : Module.Baer R ω) :
    (ω ⧸ Submodule.torsionBySet R ω I) ≃ₗ[R] MatlisDual R ω I :=
  (Submodule.quotEquivOfEq (Submodule.torsionBySet R ω I)
    (LinearMap.ker (idealRestriction ω I)) (ker_idealRestriction I).symm).trans
    ((idealRestriction ω I).quotKerEquivOfSurjective (idealRestriction_surjective I hω))

/-- Definitional characterization of `quotientTorsionBySetEquivIdeal I hω`. -/
theorem quotientTorsionBySetEquivIdeal_def (I : Ideal R) (hω : Module.Baer R ω) :
    quotientTorsionBySetEquivIdeal I hω =
      (Submodule.quotEquivOfEq (Submodule.torsionBySet R ω I)
        (LinearMap.ker (idealRestriction ω I)) (ker_idealRestriction I).symm).trans
        ((idealRestriction ω I).quotKerEquivOfSurjective (idealRestriction_surjective I hω)) := rfl

/-- Evaluation of `quotientTorsionBySetEquivIdeal I hω` on a coset `Submodule.Quotient.mk u` at
`a : I`. -/
@[simp, grind =] theorem quotientTorsionBySetEquivIdeal_apply_mk
    (I : Ideal R) (hω : Module.Baer R ω) (u : ω) (a : I) :
    equivLinearMap R ω I (quotientTorsionBySetEquivIdeal I hω (Submodule.Quotient.mk u)) a =
      (a : R) • u := by simp [quotientTorsionBySetEquivIdeal]

/-- Action of `(quotientTorsionBySetEquivIdeal I hω).symm` on `idealRestriction ω I u`. -/
@[simp, grind =] theorem quotientTorsionBySetEquivIdeal_symm_apply_idealRestriction
    (I : Ideal R) (hω : Module.Baer R ω) (u : ω) :
    (quotientTorsionBySetEquivIdeal I hω).symm (idealRestriction ω I u) =
      Submodule.Quotient.mk u := by
  apply (quotientTorsionBySetEquivIdeal I hω).injective; ext a; simp

end TauCeti.MatlisDual

end MatlisDualBaer

section CanonicalModuleLocal

/-- Characterization of `Module.IsCanonicalModule R ω` via `Submodule.torsionBySet` over an
Artinian local ring. -/
theorem Module.isCanonicalModule_iff_torsionBySet {R ω : Type*} [CommRing R] [IsLocalRing R]
    [IsArtinianRing R] [AddCommGroup ω] [Module R ω] :
    Module.IsCanonicalModule R ω ↔
      Module.Finite R ω ∧ Module.Baer R ω ∧
        Module.length R (Submodule.torsionBySet R ω (IsLocalRing.maximalIdeal R)) = 1 := by
  rw [Module.isCanonicalModule_iff, Ideal.socle_eq_torsionBySet]

namespace Module.IsCanonicalModule

variable {R ω : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup ω] [Module R ω]

/-- Maximal-ideal torsion layer of a canonical module has length `1`. -/
theorem length_torsionBySet_eq_one (hω : Module.IsCanonicalModule R ω) :
    Module.length R (Submodule.torsionBySet R ω (IsLocalRing.maximalIdeal R)) = 1 := by
  rw [← Ideal.socle_eq_torsionBySet]; exact hω.length_socle_eq_one

/-- Maximal-ideal torsion layer of a canonical module is a simple `R`-module. -/
theorem isSimpleModule_torsionBySet (hω : Module.IsCanonicalModule R ω) :
    IsSimpleModule R (Submodule.torsionBySet R ω (IsLocalRing.maximalIdeal R)) :=
  Module.length_eq_one_iff.mp hω.length_torsionBySet_eq_one

/-- For any simple `R`-module `P` over a local ring `R` with canonical module `ω`, `D_ω(P)` has
length `1`. -/
theorem length_matlisDual_of_isSimpleModule (hω : Module.IsCanonicalModule R ω)
    {P : Type*} [AddCommGroup P] [Module R P] [IsSimpleModule R P] :
    Module.length R (TauCeti.MatlisDual R ω P) = 1 := by
  obtain ⟨e⟩ := IsLocalRing.nonempty_linearEquiv_quotient_maximalIdeal_of_isSimpleModule R P
  have h1 : Module.length R (TauCeti.MatlisDual R ω (R ⧸ IsLocalRing.maximalIdeal R)) = 1 := by
    rw [((TauCeti.MatlisDual.quotientLinearEquivTorsionBySet ω
      (IsLocalRing.maximalIdeal R)).restrictScalars R).length_eq]
    exact hω.length_torsionBySet_eq_one
  rw [← h1, (TauCeti.MatlisDual.equivLinearMap R ω P).length_eq,
    (TauCeti.MatlisDual.equivLinearMap R ω (R ⧸ IsLocalRing.maximalIdeal R)).length_eq]
  exact (e.arrowCongr (LinearEquiv.refl R ω)).length_eq

/-- The Matlis dual `D_ω(P)` of a simple `R`-module `P` with respect to a canonical module `ω` is
simple. -/
theorem isSimpleModule_matlisDual (hω : Module.IsCanonicalModule R ω)
    {P : Type*} [AddCommGroup P] [Module R P] [IsSimpleModule R P] :
    IsSimpleModule R (TauCeti.MatlisDual R ω P) :=
  Module.length_eq_one_iff.mp hω.length_matlisDual_of_isSimpleModule

/-- Matlis duality with respect to a canonical module `ω` preserves `Module.length` on every
finite-length `R`-module. -/
theorem length_matlisDual_eq_of_isFiniteLength (hω : Module.IsCanonicalModule R ω)
    {M : Type*} [AddCommGroup M] [Module R M] (hM : IsFiniteLength R M) :
    Module.length R (TauCeti.MatlisDual R ω M) = Module.length R M := by
  induction hM with
  | @of_subsingleton N _ _ _ =>
    have : Subsingleton (TauCeti.MatlisDual R ω N) :=
      (TauCeti.MatlisDual.equivLinearMap R ω N).toEquiv.subsingleton
    simp [Module.length_eq_zero]
  | @of_simple_quotient M _ _ N _ _ ih =>
    rw [TauCeti.MatlisDual.length_eq_add_of_exact hω.baer (Submodule.subtype_injective N)
        (Submodule.mkQ_surjective N) (LinearMap.exact_subtype_mkQ N),
      Module.length_eq_add_of_exact N.subtype N.mkQ (Submodule.subtype_injective N)
        (Submodule.mkQ_surjective N) (LinearMap.exact_subtype_mkQ N),
      ih, hω.length_matlisDual_of_isSimpleModule, Module.length_eq_one R (M ⧸ N), add_comm]

/-- For any simple `R`-module `P` over a local ring `R` with canonical module `ω`,
`TauCeti.MatlisDual.evalₗ R ω P` is injective. -/
theorem eval_injective_of_isSimpleModule (hω : Module.IsCanonicalModule R ω)
    {P : Type*} [AddCommGroup P] [Module R P] [IsSimpleModule R P] :
    Function.Injective (TauCeti.MatlisDual.evalₗ R ω P) := by
  rw [← LinearMap.ker_eq_bot]
  rcases eq_bot_or_eq_top (LinearMap.ker (TauCeti.MatlisDual.evalₗ R ω P)) with hbot | htop
  · exact hbot
  · exfalso
    have : Nontrivial (TauCeti.MatlisDual R ω P) :=
      Module.length_pos_iff.mp (by rw [hω.length_matlisDual_of_isSimpleModule]; exact zero_lt_one)
    obtain ⟨φ, hφ⟩ := exists_ne (0 : TauCeti.MatlisDual R ω P)
    refine hφ (TauCeti.MatlisDual.ext fun p ↦ ?_)
    have hp : p ∈ LinearMap.ker (TauCeti.MatlisDual.evalₗ R ω P) := htop ▸ Submodule.mem_top
    simpa using congr(TauCeti.MatlisDual.equivLinearMap R ω _ $(LinearMap.mem_ker.mp hp) φ)

/-- For any finite-length `R`-module `M` over a local ring `R` with canonical module `ω`,
`TauCeti.MatlisDual.evalₗ R ω M` is injective. -/
theorem eval_injective_of_isFiniteLength (hω : Module.IsCanonicalModule R ω)
    {M : Type*} [AddCommGroup M] [Module R M] (hM : IsFiniteLength R M) :
    Function.Injective (TauCeti.MatlisDual.evalₗ R ω M) := by
  induction hM with
  | of_subsingleton => exact Function.injective_of_subsingleton _
  | @of_simple_quotient M _ _ N _ _ ih =>
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro m hm
    rw [LinearMap.mem_ker] at hm
    have hq : TauCeti.MatlisDual.evalₗ R ω (M ⧸ N) (N.mkQ m) = 0 := by
      rw [← TauCeti.MatlisDual.evalₗ_naturality_apply N.mkQ m, hm, map_zero]
    have hmN : m ∈ N := by
      rw [← Submodule.ker_mkQ N, LinearMap.mem_ker]
      exact (injective_iff_map_eq_zero _).mp hω.eval_injective_of_isSimpleModule _ hq
    have hsub_inj : Function.Injective
        (TauCeti.MatlisDual.map (R := R) (E := ω)
          ((TauCeti.MatlisDual.map (R := R) (E := ω) N.subtype).restrictScalars R)) :=
      TauCeti.MatlisDual.map_injective_of_surjective
        (TauCeti.MatlisDual.map_surjective_of_injective hω.baer (Submodule.subtype_injective N))
    have hn : TauCeti.MatlisDual.evalₗ R ω N ⟨m, hmN⟩ = 0 := hsub_inj <| by
      rw [TauCeti.MatlisDual.evalₗ_naturality_apply N.subtype ⟨m, hmN⟩, map_zero]; exact hm
    exact congrArg Subtype.val ((injective_iff_map_eq_zero _).mp ih ⟨m, hmN⟩ hn)

end Module.IsCanonicalModule

end CanonicalModuleLocal

section CanonicalModuleArtinian

namespace Module.IsCanonicalModule

variable {R ω M : Type*} [CommRing R] [IsLocalRing R] [IsArtinianRing R]
  [AddCommGroup ω] [Module R ω] [AddCommGroup M] [Module R M]
  (hω : Module.IsCanonicalModule R ω)

include hω

/-- Every canonical module over an Artinian local ring `R` satisfies `Module.length R ω < ⊤`. -/
theorem length_lt_top : Module.length R ω < ⊤ :=
  lt_top_iff_ne_top.mpr (Module.length_ne_top_iff.mpr hω.isFiniteLength)

/-- Over an Artinian local ring `R` with canonical module `ω`, `TauCeti.MatlisDual` preserves
composition length on finitely generated `R`-modules. -/
theorem length_matlisDual_eq [Module.Finite R M] :
    Module.length R (TauCeti.MatlisDual R ω M) = Module.length R M :=
  hω.length_matlisDual_eq_of_isFiniteLength
    (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩)

/-- For a finitely generated module `M` over an Artinian local ring `R` with canonical module `ω`,
`TauCeti.MatlisDual R ω M` is finitely generated over `R`. -/
theorem finite_matlisDual [Module.Finite R M] :
    Module.Finite R (TauCeti.MatlisDual R ω M) := by
  have hne : Module.length R (TauCeti.MatlisDual R ω M) ≠ ⊤ := by
    rw [hω.length_matlisDual_eq]; exact Module.length_ne_top
  have : IsNoetherian R (TauCeti.MatlisDual R ω M) :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (Module.length_ne_top_iff.mp hne)).1
  exact ⟨IsNoetherian.noetherian ⊤⟩

/-- Any canonical module `ω` over an Artinian local ring `R` has the same length as `R`. -/
theorem length_eq_length_self : Module.length R ω = Module.length R R := by
  rw [← (TauCeti.MatlisDual.ringEquivSelf R ω).length_eq, hω.length_matlisDual_eq]

/-- For every ideal `I` of an Artinian local ring `R` with canonical module `ω`,
`Module.length R (Submodule.torsionBySet R ω I) = Module.length R (R ⧸ I)`. -/
theorem length_torsionBySet_eq_length_quotient (I : Ideal R) :
    Module.length R (Submodule.torsionBySet R ω I) = Module.length R (R ⧸ I) := by
  rw [← ((TauCeti.MatlisDual.quotientLinearEquivTorsionBySet ω I).restrictScalars R).length_eq,
    hω.length_matlisDual_eq]

/-- For every ideal `I` of an Artinian local ring `R` with canonical module `ω`,
`Module.length R (ω ⧸ Submodule.torsionBySet R ω I) = Module.length R I`. -/
theorem length_quotient_torsionBySet_eq_length_ideal (I : Ideal R) :
    Module.length R (ω ⧸ Submodule.torsionBySet R ω I) = Module.length R I := by
  rw [(TauCeti.MatlisDual.quotientTorsionBySetEquivIdeal I hω.baer).length_eq,
    hω.length_matlisDual_eq]

/-- For a finitely generated module `M` over an Artinian local ring `R` with canonical module `ω`,
`TauCeti.MatlisDual.evalₗ R ω M` is injective. -/
theorem eval_injective [Module.Finite R M] :
    Function.Injective (TauCeti.MatlisDual.evalₗ R ω M) :=
  hω.eval_injective_of_isFiniteLength
    (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩)

/-- **Zero-dimensional Matlis biduality.** For a finitely generated module `M` over an Artinian
local ring `R` with canonical module `ω`, `TauCeti.MatlisDual.evalₗ R ω M` is bijective. -/
theorem eval_bijective [Module.Finite R M] :
    Function.Bijective (TauCeti.MatlisDual.evalₗ R ω M) := by
  have := hω.finite_matlisDual (M := M)
  refine ⟨hω.eval_injective,
    TauCeti.surjective_of_injective_of_length_eq hω.eval_injective Module.length_ne_top ?_⟩
  rw [hω.length_matlisDual_eq, hω.length_matlisDual_eq]

variable (M) in
/-- Canonical Matlis biduality `R`-linear equivalence `M ≃ₗ[R] D_ω(D_ω(M))` for a finitely
generated module `M` over an Artinian local ring `R` with canonical module `ω`. -/
noncomputable def evalEquiv [Module.Finite R M] :
    M ≃ₗ[R] TauCeti.MatlisDual R ω (TauCeti.MatlisDual R ω M) :=
  LinearEquiv.ofBijective (TauCeti.MatlisDual.evalₗ R ω M) hω.eval_bijective

/-- The underlying `R`-linear map of `hω.evalEquiv M` is `TauCeti.MatlisDual.evalₗ R ω M`. -/
@[simp, grind =] theorem evalEquiv_toLinearMap [Module.Finite R M] :
    (hω.evalEquiv M).toLinearMap = TauCeti.MatlisDual.evalₗ R ω M := rfl

/-- Evaluation of `hω.evalEquiv M m` at `φ : D_ω(M)` equals `φ m`. -/
@[simp, grind =] theorem evalEquiv_apply [Module.Finite R M]
    (m : M) (φ : TauCeti.MatlisDual R ω M) :
    TauCeti.MatlisDual.equivLinearMap R ω _ (hω.evalEquiv M m) φ =
      TauCeti.MatlisDual.equivLinearMap R ω M φ m := by simp [evalEquiv]

/-- Left inverse identity for `(hω.evalEquiv M).symm` on `evalₗ R ω M m`. -/
@[simp, grind =] theorem evalEquiv_symm_apply_evalₗ [Module.Finite R M] (m : M) :
    (hω.evalEquiv M).symm (TauCeti.MatlisDual.evalₗ R ω M m) = m :=
  (hω.evalEquiv M).symm_apply_apply m

/-- Every canonical module `ω` over an Artinian local ring `R` has trivial annihilator. -/
theorem annihilator_eq_bot : Module.annihilator R ω = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro r hr
  rw [Module.mem_annihilator] at hr
  refine (injective_iff_map_eq_zero _).mp (hω.eval_injective (M := R)) r ?_
  ext φ
  simp only [TauCeti.MatlisDual.evalₗ_apply, map_zero, LinearMap.zero_apply]
  rw [← mul_one r, ← smul_eq_mul, map_smul, hr]

/-- Every canonical module `ω` over an Artinian local ring `R` has faithful `R`-scalar action. -/
theorem faithfulSMul : FaithfulSMul R ω := Module.annihilator_eq_bot.mp hω.annihilator_eq_bot

/-- Homothety `LinearMap.lsmul R ω : R →ₗ[R] (ω →ₗ[R] ω)` is bijective for any canonical module `ω`
over an Artinian local ring `R`. -/
theorem lsmul_bijective : Function.Bijective (LinearMap.lsmul R ω : R →ₗ[R] (ω →ₗ[R] ω)) := by
  have := hω.finite
  have hinj : Function.Injective (LinearMap.lsmul R ω : R →ₗ[R] (ω →ₗ[R] ω)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro r hr
    have hr_ann : r ∈ Module.annihilator R ω :=
      Module.mem_annihilator.mpr fun u ↦ DFunLike.congr_fun (LinearMap.mem_ker.mp hr) u
    rwa [hω.annihilator_eq_bot, Submodule.mem_bot] at hr_ann
  refine ⟨hinj, TauCeti.surjective_of_injective_of_length_eq hinj Module.length_ne_top ?_⟩
  rw [← (TauCeti.MatlisDual.equivLinearMap R ω ω).length_eq, hω.length_matlisDual_eq,
    hω.length_eq_length_self]

/-- Homothety `R`-linear isomorphism `R ≃ₗ[R] (ω →ₗ[R] ω)` for a canonical module `ω` over `R`. -/
noncomputable def lsmulEquiv : R ≃ₗ[R] (ω →ₗ[R] ω) :=
  LinearEquiv.ofBijective (LinearMap.lsmul R ω) hω.lsmul_bijective

/-- The underlying `R`-linear map of `hω.lsmulEquiv` is `LinearMap.lsmul R ω`. -/
@[simp, grind =] theorem lsmulEquiv_toLinearMap :
    hω.lsmulEquiv.toLinearMap = LinearMap.lsmul R ω := rfl

/-- Evaluation of `hω.lsmulEquiv r` on `u : ω` equals `r • u`. -/
@[simp, grind =] theorem lsmulEquiv_apply (r : R) (u : ω) : hω.lsmulEquiv r u = r • u := rfl

/-- Left inverse identity for `hω.lsmulEquiv.symm` on `LinearMap.lsmul R ω r`. -/
@[simp, grind =] theorem lsmulEquiv_symm_apply_lsmul (r : R) :
    hω.lsmulEquiv.symm (LinearMap.lsmul R ω r) = r := hω.lsmulEquiv.symm_apply_apply r

/-- Canonical ring isomorphism `R ≃+* Module.End R ω` given by homothety on `ω`. -/
noncomputable def endRingEquiv : R ≃+* Module.End R ω :=
  RingEquiv.ofBijective (algebraMap R (Module.End R ω)) hω.lsmul_bijective

/-- Definitional characterization of `hω.endRingEquiv`. -/
theorem endRingEquiv_def :
    hω.endRingEquiv = RingEquiv.ofBijective (algebraMap R (Module.End R ω)) hω.lsmul_bijective :=
  rfl

/-- Evaluation of `hω.endRingEquiv r` on `u : ω` equals `r • u`. -/
@[simp, grind =] theorem endRingEquiv_apply (r : R) (u : ω) : hω.endRingEquiv r u = r • u := rfl

/-- Left inverse identity for `hω.endRingEquiv.symm` on `algebraMap R (Module.End R ω) r`. -/
@[simp, grind =] theorem endRingEquiv_symm_apply_algebraMap (r : R) :
    hω.endRingEquiv.symm (algebraMap R (Module.End R ω) r) = r :=
  hω.endRingEquiv.symm_apply_apply r

/-- **Double annihilator for ideals.** `(Submodule.torsionBySet R ω I).annihilator = I`. -/
theorem annihilator_torsionBySet_eq (I : Ideal R) :
    (Submodule.torsionBySet R ω I).annihilator = I := by
  refine le_antisymm (fun r hr ↦ ?_) fun r hr ↦
    Submodule.mem_annihilator.mpr fun x hx ↦
      (Submodule.mem_torsionBySet_iff _ _).mp hx ⟨r, hr⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  refine (injective_iff_map_eq_zero _).mp (hω.eval_injective (M := R ⧸ I)) _ ?_
  ext φ
  rw [TauCeti.MatlisDual.evalₗ_apply, map_zero, LinearMap.zero_apply,
    LinearMap.apply_quotient_mk_eq_smul_apply_one,
    ← Ideal.coe_quotientLinearMapEquivTorsionBySet_apply]
  exact Submodule.mem_annihilator.mp hr _
    (I.quotientLinearMapEquivTorsionBySet ω (TauCeti.MatlisDual.equivLinearMap R ω (R ⧸ I) φ)).prop

/-- **Double annihilator for submodules.** `Submodule.torsionBySet R ω N.annihilator = N`. -/
theorem torsionBySet_annihilator_eq (N : Submodule R ω) :
    Submodule.torsionBySet R ω N.annihilator = N := by
  have := hω.finite
  refine le_antisymm (fun u hu ↦ ?_) fun u hu ↦
    (Submodule.mem_torsionBySet_iff _ _).mpr fun ⟨r, hr⟩ ↦ Submodule.mem_annihilator.mp hr u hu
  rw [← Submodule.ker_mkQ N, LinearMap.mem_ker]
  refine (injective_iff_map_eq_zero _).mp (hω.eval_injective (M := ω ⧸ N)) _ ?_
  ext ψ
  rw [TauCeti.MatlisDual.evalₗ_apply, map_zero, LinearMap.zero_apply]
  obtain ⟨r, hr⟩ := hω.lsmul_bijective.2 (TauCeti.MatlisDual.equivLinearMap R ω (ω ⧸ N) ψ ∘ₗ N.mkQ)
  have hr_apply (w : ω) :
      r • w = TauCeti.MatlisDual.equivLinearMap R ω (ω ⧸ N) ψ (N.mkQ w) := by
    simpa using DFunLike.congr_fun hr w
  have hr_ann : r ∈ N.annihilator := Submodule.mem_annihilator.mpr fun v hv ↦ by
    have hv0 : N.mkQ v = 0 := by rwa [← LinearMap.mem_ker, Submodule.ker_mkQ]
    rw [hr_apply v, hv0, map_zero]
  rw [← hr_apply u]
  exact (Submodule.mem_torsionBySet_iff _ _).mp hu ⟨r, hr_ann⟩

/-- For any ideal `I` of an Artinian local ring `R` with canonical module `ω`,
`(I • (⊤ : Submodule R ω)).annihilator = (⊥ : Ideal R).colon I`. -/
theorem annihilator_ideal_smul_top_eq (I : Ideal R) :
    (I • (⊤ : Submodule R ω)).annihilator = (⊥ : Ideal R).colon I := by
  ext r
  rw [Submodule.mem_annihilator, Submodule.mem_colon]
  refine ⟨fun hr a ha ↦ ?_, fun hr x hx ↦ ?_⟩
  · have h_ann : r * a ∈ Module.annihilator R ω := Module.mem_annihilator.mpr fun u ↦ by
      rw [mul_smul]; exact hr (a • u) (Submodule.smul_mem_smul ha Submodule.mem_top)
    rw [hω.annihilator_eq_bot, Submodule.mem_bot] at h_ann
    simpa [smul_eq_mul] using h_ann
  · refine Submodule.smul_induction_on hx (fun a ha w _ ↦ ?_) (fun y z hy hz ↦ ?_)
    · have hra : r * a = 0 := by simpa [smul_eq_mul] using hr a ha
      rw [← mul_smul, hra, zero_smul]
    · rw [smul_add, hy, hz, add_zero]

/-- For any ideal `I` of an Artinian local ring `R` with canonical module `ω`,
`Submodule.torsionBySet R ω ((⊥ : Ideal R).colon I) = I • (⊤ : Submodule R ω)`. -/
theorem torsionBySet_bot_colon_eq (I : Ideal R) :
    Submodule.torsionBySet R ω ((⊥ : Ideal R).colon I) = I • (⊤ : Submodule R ω) := by
  rw [← hω.annihilator_ideal_smul_top_eq I, hω.torsionBySet_annihilator_eq]

end Module.IsCanonicalModule

end CanonicalModuleArtinian

section SocleEssentiality

variable {R M N : Type*} [CommRing R] [IsLocalRing R]
  [AddCommGroup M] [Module R M] [IsArtinian R M] [AddCommGroup N] [Module R N]

/-- An `R`-linear map `f : M →ₗ[R] N` out of an Artinian module `M` over `(R, 𝔪)` is injective if
and only if its restriction to `M[𝔪]` is injective. -/
theorem LinearMap.injective_iff_torsionBySet_maximalIdeal_injective (f : M →ₗ[R] N) :
    Function.Injective f ↔
      Function.Injective
        (f ∘ₗ (Submodule.torsionBySet R M (IsLocalRing.maximalIdeal R)).subtype) := by
  rw [LinearMap.injective_iff_socleMap_injective_of_isArtinian f, ← Ideal.socle_eq_torsionBySet]
  exact ((Submodule.subtype_injective _).of_comp_iff _).symm

end SocleEssentiality

section SameUniverseCanonicalModule

universe u v

namespace Module.IsCanonicalModule

variable {R : Type u} [CommRing R] [IsLocalRing R] {ω : Type v} [AddCommGroup ω] [Module R ω]
  (hω : Module.IsCanonicalModule R ω)

include hω

/-- Chosen finite generation rank of a canonical module `ω` over `R`. -/
noncomputable def sameUnivRank : ℕ :=
  have := hω.finite; (Module.Finite.exists_fin (R := R) (M := ω)).choose

/-- Chosen finite generating family of `ω` over `R` indexed by `Fin hω.sameUnivRank`. -/
noncomputable def sameUnivGen : Fin hω.sameUnivRank → ω :=
  have := hω.finite; (Module.Finite.exists_fin (R := R) (M := ω)).choose_spec.choose

/-- Surjective `R`-linear presentation `(Fin hω.sameUnivRank → R) →ₗ[R] ω`. -/
noncomputable def sameUnivPresentation : (Fin hω.sameUnivRank → R) →ₗ[R] ω :=
  Fintype.linearCombination R hω.sameUnivGen

/-- Definitional characterization of `hω.sameUnivPresentation`. -/
theorem sameUnivPresentation_def :
    hω.sameUnivPresentation = Fintype.linearCombination R hω.sameUnivGen := rfl

/-- Evaluation of `hω.sameUnivPresentation` on a coefficient tuple `c`. -/
@[simp, grind =] theorem sameUnivPresentation_apply (c : Fin hω.sameUnivRank → R) :
    hω.sameUnivPresentation c = ∑ i, c i • hω.sameUnivGen i :=
  Fintype.linearCombination_apply R hω.sameUnivGen c

/-- Canonical module carrier `(Fin hω.sameUnivRank → R) ⧸ ker hω.sameUnivPresentation` in
`Type u`. -/
abbrev SameUnivCarrier : Type u :=
  (Fin hω.sameUnivRank → R) ⧸ LinearMap.ker hω.sameUnivPresentation

/-- Canonical `R`-linear equivalence `hω.SameUnivCarrier ≃ₗ[R] ω` lowering `ω` to `Type u`. -/
noncomputable def sameUnivLinearEquiv : hω.SameUnivCarrier ≃ₗ[R] ω :=
  hω.sameUnivPresentation.quotKerEquivOfSurjective <| by
    have := hω.finite
    rw [← LinearMap.range_eq_top, sameUnivPresentation, Fintype.range_linearCombination]
    exact (Module.Finite.exists_fin (R := R) (M := ω)).choose_spec.choose_spec

/-- Action of `hω.sameUnivLinearEquiv` on a coset `Submodule.Quotient.mk c`. -/
@[simp, grind =] theorem sameUnivLinearEquiv_apply_mk (c : Fin hω.sameUnivRank → R) :
    hω.sameUnivLinearEquiv (Submodule.Quotient.mk c) = hω.sameUnivPresentation c := rfl

/-- Action of `hω.sameUnivLinearEquiv.symm` on `hω.sameUnivPresentation c`. -/
@[grind =] theorem sameUnivLinearEquiv_symm_apply (c : Fin hω.sameUnivRank → R) :
    hω.sameUnivLinearEquiv.symm (hω.sameUnivPresentation c) = Submodule.Quotient.mk c :=
  hω.sameUnivLinearEquiv.symm_apply_eq.mpr rfl

/-- The universe-lowered carrier `hω.SameUnivCarrier` is a canonical module of `R`. -/
theorem isCanonicalModule_sameUnivCarrier : Module.IsCanonicalModule R hω.SameUnivCarrier :=
  hω.of_linearEquiv hω.sameUnivLinearEquiv.symm

/-- Every canonical module `ω` over `R : Type u` admits an isomorphic canonical module in
`Type u`. -/
theorem exists_canonicalModule_same_univ :
    ∃ (ω₀ : Type u) (_ : AddCommGroup ω₀) (_ : Module R ω₀),
      Nonempty (ω₀ ≃ₗ[R] ω) ∧ Module.IsCanonicalModule R ω₀ :=
  ⟨hω.SameUnivCarrier, inferInstance, inferInstance, ⟨hω.sameUnivLinearEquiv⟩,
    hω.isCanonicalModule_sameUnivCarrier⟩

end Module.IsCanonicalModule

end SameUniverseCanonicalModule

section UniquenessAndChangeOfRings

/-- If `Module.Baer R ω` holds over `R`, then for every commutative `R`-algebra `S` the Matlis dual
`TauCeti.MatlisDual R ω S` satisfies `Module.Baer S`. -/
theorem Module.Baer.matlisDual {R S ω : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup ω] [Module R ω] (hω : Module.Baer R ω) :
    Module.Baer S (TauCeti.MatlisDual R ω S) := by
  intro J g
  let g₀ : ↥J →ₗ[R] ω :=
    { toFun := fun x ↦ TauCeti.MatlisDual.equivLinearMap R ω S (g x) 1
      map_add' := fun x y ↦ by simp
      map_smul' := fun r x ↦ by
        rw [← IsScalarTower.algebraMap_smul S r x, map_smul,
          IsScalarTower.algebraMap_smul S r (g x), map_smul, LinearMap.smul_apply,
          RingHom.id_apply] }
  obtain ⟨ψ, hψ⟩ := hω.extension_property (J.subtype.restrictScalars R)
    (Submodule.subtype_injective _) g₀
  refine ⟨LinearMap.toSpanSingleton S (TauCeti.MatlisDual R ω S)
    ((TauCeti.MatlisDual.equivLinearMap R ω S).symm ψ), fun x hx ↦ ?_⟩
  ext y
  have hyx : y • (⟨x, hx⟩ : J) = ⟨y * x, J.mul_mem_left y hx⟩ := Subtype.ext rfl
  have h1 : TauCeti.MatlisDual.equivLinearMap R ω S (g ⟨x, hx⟩) y =
      TauCeti.MatlisDual.equivLinearMap R ω S (g (y • ⟨x, hx⟩)) 1 := by
    have hy1 : y = op y • (1 : S) := by simp
    nth_rw 1 [hy1]
    rw [← TauCeti.MatlisDual.smul_apply, ← map_smul]
  rw [LinearMap.toSpanSingleton_apply, TauCeti.MatlisDual.smul_apply,
    LinearEquiv.apply_symm_apply, op_smul_eq_mul, h1, hyx]
  exact DFunLike.congr_fun hψ ⟨y * x, J.mul_mem_left y hx⟩

private theorem comap_maximalIdeal_eq_of_surjective {R S : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] [Algebra R S] (hπ : Function.Surjective (algebraMap R S)) :
    (IsLocalRing.maximalIdeal S).comap (algebraMap R S) = IsLocalRing.maximalIdeal R :=
  IsLocalRing.eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective (algebraMap R S) hπ)

private noncomputable def socleEvalMap {R S ω : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] [Algebra R S] [AddCommGroup ω] [Module R ω]
    (hπ : Function.Surjective (algebraMap R S)) :
    Submodule.torsionBySet S (TauCeti.MatlisDual R ω S) (IsLocalRing.maximalIdeal S) →ₗ[R]
      Submodule.torsionBySet R ω (IsLocalRing.maximalIdeal R) where
  toFun φ := ⟨TauCeti.MatlisDual.equivLinearMap R ω S φ.val 1, by
    rw [Submodule.mem_torsionBySet_iff]
    rintro ⟨r, hr⟩
    have hrS : algebraMap R S r ∈ IsLocalRing.maximalIdeal S := by
      rw [← Ideal.mem_comap, comap_maximalIdeal_eq_of_surjective hπ]; exact hr
    have h0 := (Submodule.mem_torsionBySet_iff _ _).mp φ.property ⟨algebraMap R S r, hrS⟩
    have hsmul : TauCeti.MatlisDual.equivLinearMap R ω S (algebraMap R S r • φ.val) 1 =
        r • TauCeti.MatlisDual.equivLinearMap R ω S φ.val 1 := by
      rw [IsScalarTower.algebraMap_smul, map_smul, LinearMap.smul_apply]
    rw [← hsmul, h0, map_zero, LinearMap.zero_apply]⟩
  map_add' _ _ := Subtype.ext (by simp)
  map_smul' _ _ := Subtype.ext (by simp)

private theorem coe_socleEvalMap {R S ω : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] [Algebra R S] [AddCommGroup ω] [Module R ω]
    (hπ : Function.Surjective (algebraMap R S))
    (φ : Submodule.torsionBySet S (TauCeti.MatlisDual R ω S) (IsLocalRing.maximalIdeal S)) :
    (socleEvalMap hπ φ : ω) = TauCeti.MatlisDual.equivLinearMap R ω S φ.val 1 := by
  simp [socleEvalMap]

private noncomputable def socleEvalEquivOfSurjective {R S ω : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] [Algebra R S] [AddCommGroup ω] [Module R ω]
    (hπ : Function.Surjective (algebraMap R S)) :
    Submodule.torsionBySet S (TauCeti.MatlisDual R ω S) (IsLocalRing.maximalIdeal S) ≃ₗ[R]
      Submodule.torsionBySet R ω (IsLocalRing.maximalIdeal R) :=
  LinearEquiv.ofBijective (socleEvalMap hπ)
    ⟨fun φ ψ h ↦ Subtype.ext <| TauCeti.MatlisDual.ext fun s ↦ by
      obtain ⟨r, rfl⟩ := hπ s
      have hr1 : algebraMap R S r = r • (1 : S) := by rw [Algebra.smul_def, mul_one]
      have h1 : TauCeti.MatlisDual.equivLinearMap R ω S φ.val 1 =
          TauCeti.MatlisDual.equivLinearMap R ω S ψ.val 1 := by
        simpa only [coe_socleEvalMap] using congrArg Subtype.val h
      rw [hr1, map_smul, map_smul, h1],
     fun u ↦ by
      have hker : LinearMap.ker (Algebra.linearMap R S) ≤
          LinearMap.ker (LinearMap.toSpanSingleton R ω u.val) := fun r hr ↦ by
        rw [LinearMap.mem_ker] at hr ⊢
        have hrM : r ∈ IsLocalRing.maximalIdeal R := by
          rw [← comap_maximalIdeal_eq_of_surjective hπ, Ideal.mem_comap]
          exact hr.symm ▸ (IsLocalRing.maximalIdeal S).zero_mem
        exact (Submodule.mem_torsionBySet_iff _ _).mp u.property ⟨r, hrM⟩
      let φQ := (LinearMap.ker (Algebra.linearMap R S)).liftQ
        (LinearMap.toSpanSingleton R ω u.val) hker
      let eS := (Algebra.linearMap R S).quotKerEquivOfSurjective hπ
      let φ : TauCeti.MatlisDual R ω S :=
        (TauCeti.MatlisDual.equivLinearMap R ω S).symm (φQ ∘ₗ eS.symm.toLinearMap)
      have hφ_apply (r : R) :
          TauCeti.MatlisDual.equivLinearMap R ω S φ (algebraMap R S r) = r • u.val := by
        simp only [φ, LinearEquiv.apply_symm_apply, LinearMap.comp_apply]
        exact congrArg φQ (eS.symm_apply_eq.mpr rfl :
          eS.symm (algebraMap R S r) = Submodule.Quotient.mk r)
      have hφ_soc : φ ∈ Submodule.torsionBySet S (TauCeti.MatlisDual R ω S)
          (IsLocalRing.maximalIdeal S) := by
        rw [Submodule.mem_torsionBySet_iff]
        rintro ⟨m, hm⟩
        ext s
        obtain ⟨r, rfl⟩ := hπ m
        obtain ⟨r', rfl⟩ := hπ s
        have hr : r ∈ IsLocalRing.maximalIdeal R := by
          rwa [← comap_maximalIdeal_eq_of_surjective hπ, Ideal.mem_comap]
        have hu0 : r • u.val = 0 := (Submodule.mem_torsionBySet_iff _ _).mp u.property ⟨r, hr⟩
        rw [TauCeti.MatlisDual.smul_apply, op_smul_eq_mul, ← map_mul, hφ_apply (r' * r),
          mul_smul, hu0, smul_zero, map_zero, LinearMap.zero_apply]
      refine ⟨⟨φ, hφ_soc⟩, Subtype.ext ?_⟩
      rw [coe_socleEvalMap, ← map_one (algebraMap R S), hφ_apply 1, one_smul]⟩

namespace Module.IsCanonicalModule

variable {R ω ω' : Type*} [CommRing R] [IsLocalRing R] [IsArtinianRing R]
  [AddCommGroup ω] [Module R ω] [AddCommGroup ω'] [Module R ω']

/-- **Uniqueness of canonical modules.** Any two canonical modules `ω` and `ω'` over a commutative
Artinian local ring `R` are `R`-linearly isomorphic. -/
theorem nonempty_linearEquiv (hω : Module.IsCanonicalModule R ω)
    (hω' : Module.IsCanonicalModule R ω') : Nonempty (ω ≃ₗ[R] ω') := by
  have := hω.isSimpleModule_torsionBySet
  have := hω'.isSimpleModule_torsionBySet
  have := hω.isArtinian
  obtain ⟨e₀⟩ := IsLocalRing.nonempty_linearEquiv_of_isSimpleModule R
    (Submodule.torsionBySet R ω (IsLocalRing.maximalIdeal R))
    (Submodule.torsionBySet R ω' (IsLocalRing.maximalIdeal R))
  obtain ⟨f, hf⟩ := hω'.baer.extension_property
    (Submodule.torsionBySet R ω (IsLocalRing.maximalIdeal R)).subtype
    (Submodule.subtype_injective _)
    ((Submodule.torsionBySet R ω' (IsLocalRing.maximalIdeal R)).subtype ∘ₗ e₀.toLinearMap)
  have hfinj : Function.Injective f := by
    rw [LinearMap.injective_iff_torsionBySet_maximalIdeal_injective, hf]
    exact (Submodule.subtype_injective _).comp e₀.injective
  have hflen : Module.length R ω = Module.length R ω' :=
    hω.length_eq_length_self.trans hω'.length_eq_length_self.symm
  exact ⟨LinearEquiv.ofBijective f
    ⟨hfinj, TauCeti.surjective_of_injective_of_length_eq hfinj hω.length_lt_top.ne hflen⟩⟩

/-- Chosen `R`-linear equivalence `ω ≃ₗ[R] ω'` between canonical modules over `R`. -/
noncomputable def linearEquiv (hω : Module.IsCanonicalModule R ω)
    (hω' : Module.IsCanonicalModule R ω') : ω ≃ₗ[R] ω' :=
  Classical.choice (hω.nonempty_linearEquiv hω')

/-- Definitional characterization of `hω.linearEquiv hω'`. -/
theorem linearEquiv_def (hω : Module.IsCanonicalModule R ω)
    (hω' : Module.IsCanonicalModule R ω') :
    hω.linearEquiv hω' = Classical.choice (hω.nonempty_linearEquiv hω') := rfl

/-- **Change of rings along a surjective local homomorphism.** If `R → S` is a surjective algebra
homomorphism from an Artinian local ring `R` with canonical module `ω` to a local ring `S`, then
`TauCeti.MatlisDual R ω S` is a canonical module of `S`. -/
theorem matlisDual_of_surjective {S : Type*} [CommRing S] [IsLocalRing S] [Algebra R S]
    (hω : Module.IsCanonicalModule R ω) (hπ : Function.Surjective (algebraMap R S)) :
    Module.IsCanonicalModule S (TauCeti.MatlisDual R ω S) := by
  have : Module.Finite R S := Module.Finite.of_surjective (Algebra.linearMap R S) hπ
  have : IsArtinianRing S := IsArtinianRing.of_finite R S
  have := hω.finite_matlisDual (M := S)
  have : RingHomSurjective (algebraMap R S) := ⟨hπ⟩
  let idSemilin : Submodule.torsionBySet S (TauCeti.MatlisDual R ω S) (IsLocalRing.maximalIdeal S)
      →ₛₗ[algebraMap R S]
      Submodule.torsionBySet S (TauCeti.MatlisDual R ω S) (IsLocalRing.maximalIdeal S) :=
    { toFun := id, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun r x ↦ (IsScalarTower.algebraMap_smul S r x).symm }
  refine ⟨inferInstance, Module.Finite.of_restrictScalars_finite R S (TauCeti.MatlisDual R ω S),
    hω.baer.matlisDual, ?_⟩
  rw [Ideal.socle_eq_torsionBySet,
    ← LinearMap.length_eq_of_bijective idSemilin Function.bijective_id]
  exact (socleEvalEquivOfSurjective (ω := ω) hπ).length_eq.trans hω.length_torsionBySet_eq_one

/-- **Change of rings to a local quotient.** If `R` is an Artinian local ring with canonical module
`ω` and `R ⧸ I` is a local ring, then `Submodule.torsionBySet R ω I` is a canonical module of
`R ⧸ I`. -/
theorem torsionBySet_of_quotient (hω : Module.IsCanonicalModule R ω) (I : Ideal R)
    [IsLocalRing (R ⧸ I)] :
    Module.IsCanonicalModule (R ⧸ I) (Submodule.torsionBySet R ω I) :=
  (hω.matlisDual_of_surjective (S := R ⧸ I) Ideal.Quotient.mk_surjective).of_linearEquiv
    (TauCeti.MatlisDual.quotientLinearEquivTorsionBySet ω I)

end Module.IsCanonicalModule

end UniquenessAndChangeOfRings

