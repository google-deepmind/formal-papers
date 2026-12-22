module

public import TauCeti.Algebra.Lie.Cochain
public import TauCeti.Algebra.Lie.Extension.Basic

import PaperLib.Algebra.Lie.Abelianization

/-!
# Second Lie Algebra Cohomology and Central, Stem, and Universal Central Extensions

This module develops discrete second Chevalley--Eilenberg cohomology `H²(L, M)` (with section-change
classification and trivial-coefficient functoriality) together with central, stem, and universal
central extensions of Lie algebras over an arbitrary commutative ring `R`.

## Main declarations

* `LieModule.Cohomology.d₁₂Cocycle`, `LieModule.Cohomology.twoCoboundary`,
  `LieModule.Cohomology.secondCohomology`, `LieModule.Cohomology.secondCohomologyMk`,
  `LieModule.Cohomology.secondCohomologyLift`,
  `LieModule.Cohomology.secondCohomologyMk_eq_iff_exists_sectionChange`,
  `LieModule.Cohomology.twoCocycleMap`, `LieModule.Cohomology.secondCohomologyMap`,
  `LieModule.Cohomology.secondCohomologyEquiv`: discrete second cohomology, section-change
  classification, and trivial-coefficient functoriality.
* `LieHom.IsCentralExtension`, `LieHom.IsCentralExtension.isExtension`,
  `LieHom.IsCentralExtension.toExtension`, `LieAlgebra.IsExtension.isCentralExtension_iff`,
  `LieAlgebra.Extension.isCentralExtension_proj_iff`, `LieHom.IsStemExtension`,
  `LieHom.IsUniversalCentralExtension`, `LieHom.lie_eq_of_ker_le_center`,
  `LieHom.IsCentralExtension.derivedSeries_derivedSeries_one_eq_top`,
  `LieHom.IsCentralExtension.isStemExtension_comp_derivedSeries_incl`,
  `LieHom.IsStemExtension.derivedSeries_one_eq_top`: central, stem, and universal central
  extensions, short-exact-sequence bridges, and commutator lifting.
* `LieHom.IsUniversalCentralExtension.derivedSeries_domain_eq_top`,
  `LieHom.IsUniversalCentralExtension.derivedSeries_target_eq_top`,
  `LieHom.IsUniversalCentralExtension.lieEquiv`,
  `LieHom.IsUniversalCentralExtension.existsUnique_lieEquiv_comp_eq`,
  `LieHom.IsUniversalCentralExtension.lift_surjective_of_isStemExtension`: perfectness, uniqueness,
  and stem-cover surjectivity for universal central extensions.

## References

* T. Chtioui, A. Hajjaji, S. Mabrouk, A. Makhlouf, *O-operators on Lie triple systems*,
  arXiv:2204.01853 (2022) (source licensed under CC BY 4.0).
-/

public section

universe w u v u₁ u₂ uR uL uM

namespace LieModule.Cohomology

section SecondCohomology

variable (R : Type uR) [CommRing R] (L : Type uL) [LieRing L] [LieAlgebra R L]
  (M : Type uM) [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- The Chevalley--Eilenberg differential `d₁₂` with codomain restricted to `twoCocycle R L M`. -/
def d₁₂Cocycle : oneCochain R L M →ₗ[R] twoCocycle R L M :=
  (d₁₂ R L M).codRestrict (twoCocycle R L M) fun f ↦ range_d₁₂_le_twoCocycle ⟨f, rfl⟩

/-- Explicit `LinearMap.codRestrict` formula for `LieModule.Cohomology.d₁₂Cocycle`. -/
theorem d₁₂Cocycle_def :
    d₁₂Cocycle R L M =
      (d₁₂ R L M).codRestrict (twoCocycle R L M) fun f ↦ range_d₁₂_le_twoCocycle ⟨f, rfl⟩ := by rfl

@[simp, grind =]
theorem coe_d₁₂Cocycle (f : oneCochain R L M) :
    (d₁₂Cocycle R L M f : twoCochain R L M) = d₁₂ R L M f := by rfl

/-- The `R`-submodule of `2`-coboundaries inside `twoCocycle R L M`. -/
def twoCoboundary : Submodule R (twoCocycle R L M) := LinearMap.range (d₁₂Cocycle R L M)

/-- Explicit range formula for `LieModule.Cohomology.twoCoboundary`. -/
theorem twoCoboundary_def : twoCoboundary R L M = LinearMap.range (d₁₂Cocycle R L M) := by rfl

variable {R L M} in
/-- A `2`-cocycle lies in `twoCoboundary R L M` iff it lies in the image of `d₁₂Cocycle`. -/
@[simp, grind =]
theorem mem_twoCoboundary_iff {c : twoCocycle R L M} :
    c ∈ twoCoboundary R L M ↔ ∃ f : oneCochain R L M, d₁₂Cocycle R L M f = c :=
  LinearMap.mem_range

/-- Discrete second Lie algebra cohomology `twoCocycle R L M ⧸ twoCoboundary R L M`. -/
abbrev secondCohomology := twoCocycle R L M ⧸ twoCoboundary R L M

/-- Canonical surjective `R`-linear projection onto `secondCohomology R L M`. -/
def secondCohomologyMk : twoCocycle R L M →ₗ[R] secondCohomology R L M :=
  (twoCoboundary R L M).mkQ

/-- Explicit quotient-projection formula for `LieModule.Cohomology.secondCohomologyMk`. -/
theorem secondCohomologyMk_def : secondCohomologyMk R L M = (twoCoboundary R L M).mkQ := by rfl

/-- Every class in `secondCohomology R L M` is represented by a `2`-cocycle. -/
theorem secondCohomologyMk_surjective : Function.Surjective (secondCohomologyMk R L M) :=
  (twoCoboundary R L M).mkQ_surjective

variable {R L M} in
/-- A `2`-cocycle vanishes in `secondCohomology R L M` iff it is a `2`-coboundary. -/
@[simp, grind =]
theorem secondCohomologyMk_eq_zero_iff {c : twoCocycle R L M} :
    secondCohomologyMk R L M c = 0 ↔ ∃ f : oneCochain R L M, d₁₂Cocycle R L M f = c := by
  rw [secondCohomologyMk_def, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    mem_twoCoboundary_iff]

/-- Every `2`-coboundary vanishes in `secondCohomology R L M`. -/
@[simp, grind =]
theorem secondCohomologyMk_d₁₂Cocycle (f : oneCochain R L M) :
    secondCohomologyMk R L M (d₁₂Cocycle R L M f) = 0 :=
  secondCohomologyMk_eq_zero_iff.mpr ⟨f, rfl⟩

variable {R L M} in
/-- Two `2`-cocycles have equal classes in `secondCohomology R L M` iff their difference is a
`2`-coboundary. -/
theorem secondCohomologyMk_eq_iff {c c' : twoCocycle R L M} :
    secondCohomologyMk R L M c = secondCohomologyMk R L M c' ↔
      ∃ f : oneCochain R L M, c - c' = d₁₂Cocycle R L M f := by
  rw [← sub_eq_zero, ← map_sub, secondCohomologyMk_eq_zero_iff]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨f, hf.symm⟩, fun ⟨f, hf⟩ ↦ ⟨f, hf.symm⟩⟩

variable {R L M} in
/-- Extensionality for `R`-linear maps out of `secondCohomology R L M`. -/
theorem secondCohomology_hom_ext {N : Type*} [AddCommGroup N] [Module R N]
    {g₁ g₂ : secondCohomology R L M →ₗ[R] N}
    (h : ∀ c : twoCocycle R L M,
      g₁ (secondCohomologyMk R L M c) = g₂ (secondCohomologyMk R L M c)) : g₁ = g₂ := by
  refine LinearMap.ext fun q ↦ ?_
  obtain ⟨c, rfl⟩ := secondCohomologyMk_surjective R L M q
  exact h c

/-- Universal descent of an `R`-linear map on `twoCocycle R L M` vanishing on `d₁₂Cocycle`. -/
def secondCohomologyLift {N : Type*} [AddCommGroup N] [Module R N]
    (φ : twoCocycle R L M →ₗ[R] N) (hφ : ∀ f : oneCochain R L M, φ (d₁₂Cocycle R L M f) = 0) :
    secondCohomology R L M →ₗ[R] N :=
  (twoCoboundary R L M).liftQ φ <| by rintro _ ⟨f, rfl⟩; exact LinearMap.mem_ker.mpr (hφ f)

/-- `secondCohomologyLift` evaluates on `secondCohomologyMk R L M c` as `φ c`. -/
@[simp, grind =]
theorem secondCohomologyLift_mk {N : Type*} [AddCommGroup N] [Module R N]
    (φ : twoCocycle R L M →ₗ[R] N) (hφ : ∀ f : oneCochain R L M, φ (d₁₂Cocycle R L M f) = 0)
    (c : twoCocycle R L M) :
    secondCohomologyLift R L M φ hφ (secondCohomologyMk R L M c) = φ c := by rfl

/-- Uniqueness of universal descent from `secondCohomology R L M`. -/
theorem secondCohomologyLift_unique {N : Type*} [AddCommGroup N] [Module R N]
    (φ : twoCocycle R L M →ₗ[R] N) (hφ : ∀ f : oneCochain R L M, φ (d₁₂Cocycle R L M f) = 0)
    {g : secondCohomology R L M →ₗ[R] N} (hg : g.comp (secondCohomologyMk R L M) = φ) :
    g = secondCohomologyLift R L M φ hφ :=
  secondCohomology_hom_ext fun c ↦ by rw [← LinearMap.comp_apply, hg, secondCohomologyLift_mk]

/-- `secondCohomology R L M` is subsingleton iff every `2`-cocycle is a `2`-coboundary. -/
theorem subsingleton_secondCohomology_iff :
    Subsingleton (secondCohomology R L M) ↔
      ∀ c : twoCocycle R L M, ∃ f : oneCochain R L M, d₁₂Cocycle R L M f = c := by
  refine ⟨fun h c ↦ (secondCohomologyMk_eq_zero_iff (R := R) (L := L) (M := M)).mp (h.elim _ _),
    fun h ↦ ⟨fun q₁ q₂ ↦ ?_⟩⟩
  obtain ⟨c₁, rfl⟩ := secondCohomologyMk_surjective R L M q₁
  obtain ⟨c₂, rfl⟩ := secondCohomologyMk_surjective R L M q₂
  rw [secondCohomologyMk_eq_zero_iff.mpr (h c₁), secondCohomologyMk_eq_zero_iff.mpr (h c₂)]

variable {R L M} in
/-- Two `2`-cocycles `c, c'` define the same class in `secondCohomology R L M` iff the sheared
extensions `LieAlgebra.ofTwoCocycle c'` and `LieAlgebra.ofTwoCocycle c` are equivalent via a
section change `(x, m) ↦ (x, m + f x)`. -/
theorem secondCohomologyMk_eq_iff_exists_sectionChange (c c' : twoCocycle R L M) :
    secondCohomologyMk R L M c = secondCohomologyMk R L M c' ↔
      ∃ (f : oneCochain R L M) (Φ : LieAlgebra.ofTwoCocycle c' ≃ₗ⁅R⁆ LieAlgebra.ofTwoCocycle c),
        ∀ (x : L) (m : M),
          Φ (LieAlgebra.ofProd c' (x, m)) = LieAlgebra.ofProd c (x, m + f x) := by
  rw [secondCohomologyMk_eq_iff]
  constructor
  · rintro ⟨g, hg⟩
    have hc : (c : twoCochain R L M) = (c' : twoCochain R L M) + d₁₂ R L M g := by
      ext x y
      have hxy := congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe
        (congrArg Subtype.val hg)) x)) y
      dsimp [d₁₂Cocycle] at hxy
      exact eq_add_of_sub_eq' hxy
    refine ⟨-g, LieAlgebra.LieEquiv.ofCoboundary c' c g hc, fun x m ↦ ?_⟩
    change LieAlgebra.ofProd c ((x, m).1, (x, m).2 - g (x, m).1) =
      LieAlgebra.ofProd c (x, m + (-g) x)
    simp [sub_eq_add_neg]
  · rintro ⟨f, Φ, hΦ⟩
    refine ⟨-f, Subtype.ext <| Subtype.ext <| LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_⟩
    have hlie := Φ.map_lie (LieAlgebra.ofProd c' (x, 0)) (LieAlgebra.ofProd c' (y, 0))
    rw [LieAlgebra.bracket_ofTwoCocycle, hΦ, hΦ, LieAlgebra.bracket_ofTwoCocycle] at hlie
    simp only [Equiv.symm_apply_apply, lie_zero, sub_zero, add_zero, zero_add] at hlie
    rw [hΦ] at hlie
    have hsnd := congrArg Prod.snd ((LieAlgebra.ofProd c).injective hlie)
    simp only [Equiv.symm_apply_apply, zero_add] at hsnd
    change (c : twoCochain R L M) x y - (c' : twoCochain R L M) x y =
      ⁅x, -f y⁆ - ⁅y, -f x⁆ - (-f ⁅x, y⁆)
    simp only [lie_neg, sub_neg_eq_add]
    have hcalc : (c : twoCochain R L M) x y + ⁅x, f y⁆ - ⁅y, f x⁆ =
        (c' : twoCochain R L M) x y + f ⁅x, y⁆ := hsnd.symm
    calc (c : twoCochain R L M) x y - (c' : twoCochain R L M) x y
        = ((c : twoCochain R L M) x y + ⁅x, f y⁆ - ⁅y, f x⁆) - (c' : twoCochain R L M) x y -
            ⁅x, f y⁆ + ⁅y, f x⁆ := by abel
      _ = ((c' : twoCochain R L M) x y + f ⁅x, y⁆) - (c' : twoCochain R L M) x y -
            ⁅x, f y⁆ + ⁅y, f x⁆ := by rw [hcalc]
      _ = -⁅x, f y⁆ + ⁅y, f x⁆ + f ⁅x, y⁆ := by abel

end SecondCohomology

section TrivialFunctoriality

variable {R L L' L'' M M' M'' : Type*} [CommRing R]
  [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L'] [LieRing L''] [LieAlgebra R L'']
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M] [LieModule.IsTrivial L M]
  [AddCommGroup M'] [Module R M'] [LieRingModule L' M'] [LieModule R L' M']
  [LieModule.IsTrivial L' M']
  [AddCommGroup M''] [Module R M''] [LieRingModule L'' M''] [LieModule R L'' M'']
  [LieModule.IsTrivial L'' M'']

/-- With trivial Lie module actions, pulling `2`-cochains back along `φ : L' →ₗ⁅R⁆ L` and pushing
coefficients forward along `e : M →ₗ[R] M'` restricts to `twoCocycle`. -/
def twoCocycleMap (e : M →ₗ[R] M') (φ : L' →ₗ⁅R⁆ L) :
    twoCocycle R L M →ₗ[R] twoCocycle R L' M' :=
  ((twoCochainMap e φ).comp (twoCocycle R L M).subtype).codRestrict (twoCocycle R L' M') fun c ↦
    twoCochainMap_mem_twoCocycle e φ c.property

@[simp, grind =]
theorem coe_twoCocycleMap (e : M →ₗ[R] M') (φ : L' →ₗ⁅R⁆ L) (c : twoCocycle R L M) :
    (twoCocycleMap e φ c : twoCochain R L' M') = twoCochainMap e φ c.val := by rfl

@[simp]
theorem twoCocycleMap_d₁₂Cocycle (e : M →ₗ[R] M') (φ : L' →ₗ⁅R⁆ L) (f : oneCochain R L M) :
    twoCocycleMap e φ (d₁₂Cocycle R L M f) = d₁₂Cocycle R L' M' (e ∘ₗ f ∘ₗ φ.toLinearMap) :=
  Subtype.ext (twoCochainMap_d₁₂ e φ f)

/-- Functorial `R`-linear map on `secondCohomology` for trivial coefficient modules. -/
def secondCohomologyMap (e : M →ₗ[R] M') (φ : L' →ₗ⁅R⁆ L) :
    secondCohomology R L M →ₗ[R] secondCohomology R L' M' :=
  secondCohomologyLift R L M ((secondCohomologyMk R L' M').comp (twoCocycleMap e φ)) fun f ↦ by
    rw [LinearMap.comp_apply, twoCocycleMap_d₁₂Cocycle, secondCohomologyMk_d₁₂Cocycle]

/-- `secondCohomologyMap e φ` maps `[c]` to `[twoCocycleMap e φ c]`. -/
@[simp, grind =]
theorem secondCohomologyMap_mk (e : M →ₗ[R] M') (φ : L' →ₗ⁅R⁆ L) (c : twoCocycle R L M) :
    secondCohomologyMap e φ (secondCohomologyMk R L M c) =
      secondCohomologyMk R L' M' (twoCocycleMap e φ c) := by rfl

/-- Identity functoriality law for `secondCohomologyMap`. -/
@[simp, grind =]
theorem secondCohomologyMap_id :
    secondCohomologyMap (LinearMap.id : M →ₗ[R] M) (LieHom.id : L →ₗ⁅R⁆ L) = LinearMap.id :=
  secondCohomology_hom_ext fun c ↦ by
    rw [secondCohomologyMap_mk, LinearMap.id_apply]
    exact congrArg (secondCohomologyMk R L M) <| Subtype.ext <| by
      rw [coe_twoCocycleMap, twoCochainMap_id, LinearMap.id_apply]

/-- Composition functoriality law for `secondCohomologyMap`. -/
@[simp, grind =]
theorem secondCohomologyMap_comp (e : M →ₗ[R] M') (e' : M' →ₗ[R] M'')
    (φ : L' →ₗ⁅R⁆ L) (ψ : L'' →ₗ⁅R⁆ L') :
    (secondCohomologyMap e' ψ).comp (secondCohomologyMap e φ) =
      secondCohomologyMap (e'.comp e) (φ.comp ψ) :=
  secondCohomology_hom_ext fun c ↦ by
    rw [LinearMap.comp_apply, secondCohomologyMap_mk, secondCohomologyMap_mk,
      secondCohomologyMap_mk]
    exact congrArg (secondCohomologyMk R L'' M'') <| Subtype.ext <| by
      rw [coe_twoCocycleMap, coe_twoCocycleMap, coe_twoCocycleMap, ← LinearMap.comp_apply,
        twoCochainMap_comp]

/-- Functorial `R`-linear equivalence on `secondCohomology` for trivial coefficient modules. -/
def secondCohomologyEquiv (e : M ≃ₗ[R] M') (φ : L' ≃ₗ⁅R⁆ L) :
    secondCohomology R L M ≃ₗ[R] secondCohomology R L' M' :=
  LinearEquiv.ofLinearMap (secondCohomologyMap e.toLinearMap φ.toLieHom)
    (secondCohomologyMap e.symm.toLinearMap φ.symm.toLieHom)
    (by
      have hφ : φ.symm.toLieHom.comp φ.toLieHom = LieHom.id := by ext; simp
      rw [secondCohomologyMap_comp, e.comp_symm, hφ, secondCohomologyMap_id])
    (by
      have hφ : φ.toLieHom.comp φ.symm.toLieHom = LieHom.id := by ext; simp
      rw [secondCohomologyMap_comp, e.symm_comp, hφ, secondCohomologyMap_id])

@[simp, grind =]
theorem secondCohomologyEquiv_mk (e : M ≃ₗ[R] M') (φ : L' ≃ₗ⁅R⁆ L) (c : twoCocycle R L M) :
    secondCohomologyEquiv e φ (secondCohomologyMk R L M c) =
      secondCohomologyMk R L' M' (twoCocycleMap e.toLinearMap φ.toLieHom c) := by rfl

@[simp, grind =]
theorem secondCohomologyEquiv_symm (e : M ≃ₗ[R] M') (φ : L' ≃ₗ⁅R⁆ L) :
    (secondCohomologyEquiv e φ).symm = secondCohomologyEquiv e.symm φ.symm := by rfl

end TrivialFunctoriality

end LieModule.Cohomology

namespace LieHom

section Extensions

variable {R : Type uR} [CommRing R] {E : Type*} [LieRing E] [LieAlgebra R E]
  {L : Type uL} [LieRing L] [LieAlgebra R L]

/-- A Lie algebra homomorphism `p : E →ₗ⁅R⁆ L` is a central extension if `p` is surjective and its
kernel lies in `LieAlgebra.center R E`. -/
structure IsCentralExtension (p : E →ₗ⁅R⁆ L) : Prop where
  /-- A central extension is surjective. -/
  surjective : Function.Surjective p
  /-- The kernel of a central extension lies in the center of the domain. -/
  ker_le_center : p.ker ≤ LieAlgebra.center R E

/-- Explicit conjunction characterization of `LieHom.IsCentralExtension`. -/
@[simp, grind =]
theorem isCentralExtension_iff {p : E →ₗ⁅R⁆ L} :
    p.IsCentralExtension ↔ Function.Surjective p ∧ p.ker ≤ LieAlgebra.center R E :=
  ⟨fun h ↦ ⟨h.surjective, h.ker_le_center⟩, fun ⟨hs, hk⟩ ↦ ⟨hs, hk⟩⟩

/-- A Lie algebra homomorphism `p : E →ₗ⁅R⁆ L` is a stem central extension if it is a central
extension whose kernel also lies in `LieAlgebra.derivedSeries R E 1`. -/
structure IsStemExtension (p : E →ₗ⁅R⁆ L) : Prop extends p.IsCentralExtension where
  /-- The kernel of a stem central extension lies in the first derived ideal. -/
  ker_le_derived : p.ker ≤ LieAlgebra.derivedSeries R E 1

/-- Explicit conjunction characterization of `LieHom.IsStemExtension`. -/
@[simp, grind =]
theorem isStemExtension_iff {p : E →ₗ⁅R⁆ L} :
    p.IsStemExtension ↔
      Function.Surjective p ∧ p.ker ≤ LieAlgebra.center R E ∧
        p.ker ≤ LieAlgebra.derivedSeries R E 1 :=
  ⟨fun h ↦ ⟨h.surjective, h.ker_le_center, h.ker_le_derived⟩, fun ⟨hs, hc, hd⟩ ↦ ⟨⟨hs, hc⟩, hd⟩⟩

/-- A Lie algebra homomorphism `p : U →ₗ⁅R⁆ L` is a universal central extension (relative to
universe `w`) if it is a central extension and every central extension `q : F →ₗ⁅R⁆ L`
(`F : Type w`) admits a unique Lie homomorphism `φ : U →ₗ⁅R⁆ F` satisfying `q.comp φ = p`. -/
structure IsUniversalCentralExtension {U : Type*} [LieRing U] [LieAlgebra R U]
    (p : U →ₗ⁅R⁆ L) : Prop extends p.IsCentralExtension where
  /-- Existence and uniqueness of lifts over `L` to central extensions in universe `w`. -/
  existsUnique_lift :
    ∀ {F : Type w} [LieRing F] [LieAlgebra R F] {q : F →ₗ⁅R⁆ L},
      q.IsCentralExtension → ∃! φ : U →ₗ⁅R⁆ F, q.comp φ = p

/-- Explicit characterization of `LieHom.IsUniversalCentralExtension`. -/
theorem isUniversalCentralExtension_iff {U : Type*} [LieRing U] [LieAlgebra R U]
    {p : U →ₗ⁅R⁆ L} :
    p.IsUniversalCentralExtension.{w} ↔
      p.IsCentralExtension ∧
        ∀ {F : Type w} [LieRing F] [LieAlgebra R F] {q : F →ₗ⁅R⁆ L},
          q.IsCentralExtension → ∃! φ : U →ₗ⁅R⁆ F, q.comp φ = p :=
  ⟨fun h ↦ ⟨h.toIsCentralExtension, h.existsUnique_lift⟩, fun ⟨hc, hu⟩ ↦ ⟨hc, hu⟩⟩

/-- Commutator lifting along a Lie homomorphism with central kernel. -/
theorem lie_eq_of_ker_le_center {p : E →ₗ⁅R⁆ L} (hker : p.ker ≤ LieAlgebra.center R E)
    {u₁ u₂ v₁ v₂ : E} (h₁ : p u₁ = p v₁) (h₂ : p u₂ = p v₂) : ⁅u₁, u₂⁆ = ⁅v₁, v₂⁆ := by
  have hd₁ : u₁ - v₁ ∈ LieAlgebra.center R E := hker (by simp [LieHom.mem_ker, h₁])
  have hd₂ : u₂ - v₂ ∈ LieAlgebra.center R E := hker (by simp [LieHom.mem_ker, h₂])
  have hc₁ : ⁅u₁ - v₁, u₂⁆ = 0 := by
    rw [← lie_skew, (LieModule.mem_maxTrivSubmodule R E E _).mp hd₁ u₂, neg_zero]
  have hc₂ : ⁅v₁, u₂ - v₂⁆ = 0 := (LieModule.mem_maxTrivSubmodule R E E _).mp hd₂ v₁
  rw [sub_lie, sub_eq_zero] at hc₁
  rw [lie_sub, sub_eq_zero] at hc₂
  exact hc₁.trans hc₂

namespace IsCentralExtension

/-- A central extension `p : E →ₗ⁅R⁆ L` forms a short exact sequence `0 → p.ker → E → L → 0`. -/
theorem isExtension {p : E →ₗ⁅R⁆ L} (hp : p.IsCentralExtension) :
    LieAlgebra.IsExtension p.ker.incl p := LieAlgebra.isExtension_of_surjective p hp.surjective

/-- The bundled `LieAlgebra.Extension R p.ker L` of a central extension `p : E →ₗ⁅R⁆ L`. -/
@[expose] def toExtension {p : E →ₗ⁅R⁆ L} (hp : p.IsCentralExtension) :
    LieAlgebra.Extension R p.ker L := hp.isExtension.extension

@[simp, grind =] theorem toExtension_incl {p : E →ₗ⁅R⁆ L} (hp : p.IsCentralExtension) :
    hp.toExtension.incl = p.ker.incl := by rfl

@[simp, grind =] theorem toExtension_proj {p : E →ₗ⁅R⁆ L} (hp : p.IsCentralExtension) :
    hp.toExtension.proj = p := by rfl

/-- Commutator lifting in a central extension: equal images under `p` give equal brackets. -/
theorem lie_eq_of_apply_eq {p : E →ₗ⁅R⁆ L} (hp : p.IsCentralExtension)
    {u₁ u₂ v₁ v₂ : E} (h₁ : p u₁ = p v₁) (h₂ : p u₂ = p v₂) : ⁅u₁, u₂⁆ = ⁅v₁, v₂⁆ :=
  lie_eq_of_ker_le_center hp.ker_le_center h₁ h₂

/-- A central extension of a perfect Lie algebra `L` maps `derivedSeries R E 1` onto `L`. -/
theorem derivedSeries_map_eq_top {p : E →ₗ⁅R⁆ L} (hp : p.IsCentralExtension)
    (hL : LieAlgebra.derivedSeries R L 1 = ⊤) : (LieAlgebra.derivedSeries R E 1).map p = ⊤ := by
  rw [LieIdeal.derivedSeries_map_eq 1 hp.surjective, hL]

/-- For a central extension `p : E →ₗ⁅R⁆ L` of a perfect Lie algebra `L`, `derivedSeries R E 1` is
itself perfect. -/
theorem derivedSeries_derivedSeries_one_eq_top {p : E →ₗ⁅R⁆ L} (hp : p.IsCentralExtension)
    (hL : LieAlgebra.derivedSeries R L 1 = ⊤) :
    LieAlgebra.derivedSeries R (LieAlgebra.derivedSeries R E 1) 1 = ⊤ := by
  let D := LieAlgebra.derivedSeries R E 1
  have hsurj : Function.Surjective (p.comp D.incl) := fun y ↦
    LieIdeal.mem_map_of_surjective hp.surjective
      (hp.derivedSeries_map_eq_top hL ▸ LieSubmodule.mem_top y)
  have hD : LieAlgebra.derivedSeriesOfIdeal R E 1 D = D := by
    refine le_antisymm (LieAlgebra.derivedSeriesOfIdeal_le_self D 1) ?_
    change D ≤ ⁅D, D⁆
    rw [← LieSubmodule.toSubmodule_le_toSubmodule, ← LieIdeal.toLieSubalgebra_toSubmodule,
      LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_le]
    rintro _ ⟨u, v, rfl⟩
    obtain ⟨u', hu'⟩ := hsurj (p u)
    obtain ⟨v', hv'⟩ := hsurj (p v)
    rw [hp.lie_eq_of_apply_eq hu'.symm hv'.symm]
    exact LieSubmodule.lie_mem_lie u'.property v'.property
  rw [LieIdeal.derivedSeries_eq_derivedSeriesOfIdeal_comap, hD, LieIdeal.comap_incl_self]

/-- Restricting a central extension of a perfect Lie algebra `L` to `derivedSeries R E 1` yields a
stem central extension of `L`. -/
theorem isStemExtension_comp_derivedSeries_incl {p : E →ₗ⁅R⁆ L} (hp : p.IsCentralExtension)
    (hL : LieAlgebra.derivedSeries R L 1 = ⊤) :
    (p.comp (LieAlgebra.derivedSeries R E 1).incl).IsStemExtension := by
  refine ⟨⟨fun y ↦ LieIdeal.mem_map_of_surjective hp.surjective
    (hp.derivedSeries_map_eq_top hL ▸ LieSubmodule.mem_top y), fun x hx ↦ ?_⟩, ?_⟩
  · rw [LieModule.mem_maxTrivSubmodule]
    exact fun y ↦ Subtype.ext ((LieModule.mem_maxTrivSubmodule R E E _).mp (hp.ker_le_center hx) y)
  · rw [hp.derivedSeries_derivedSeries_one_eq_top hL]
    exact le_top

end IsCentralExtension

/-- A short exact sequence `0 → N → E → L → 0` is a central extension iff `i.range ≤ center R E`. -/
theorem _root_.LieAlgebra.IsExtension.isCentralExtension_iff {N : Type*} [LieRing N]
    [LieAlgebra R N] {i : N →ₗ⁅R⁆ E} {p : E →ₗ⁅R⁆ L} [h : LieAlgebra.IsExtension i p] :
    p.IsCentralExtension ↔ i.range ≤ LieAlgebra.center R E := by
  rw [LieHom.isCentralExtension_iff, and_iff_right ((range_eq_top p).mp h.range_eq_top),
    h.exact]; rfl

/-- `ext.proj` is a central extension iff `ext.incl.range ≤ LieAlgebra.center R ext.L`. -/
theorem _root_.LieAlgebra.Extension.isCentralExtension_proj_iff {N : Type*} [LieRing N]
    [LieAlgebra R N] (ext : LieAlgebra.Extension R N L) :
    ext.proj.IsCentralExtension ↔ ext.incl.range ≤ LieAlgebra.center R ext.L :=
  have := ext.IsExtension; LieAlgebra.IsExtension.isCentralExtension_iff

/-- Every stem central extension of a perfect Lie algebra has perfect total space. -/
theorem IsStemExtension.derivedSeries_one_eq_top {p : E →ₗ⁅R⁆ L} (hp : p.IsStemExtension)
    (hL : LieAlgebra.derivedSeries R L 1 = ⊤) : LieAlgebra.derivedSeries R E 1 = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  obtain ⟨d, hpd⟩ := LieIdeal.mem_map_of_surjective hp.surjective
    (hp.toIsCentralExtension.derivedSeries_map_eq_top hL ▸ LieSubmodule.mem_top (p x))
  have hx : x = (d : E) + (x - d) := by abel
  exact hx ▸ add_mem d.property (hp.ker_le_derived (by simp [LieHom.mem_ker, hpd]))

/-- For a `2`-cocycle `c` with trivial module action, `LieAlgebra.ofTwoCocycle.proj c` is a central
extension of `L`. -/
theorem isCentralExtension_ofTwoCocycle_proj {M : Type*} [AddCommGroup M] [Module R M]
    [LieRingModule L M] [LieModule R L M] [LieModule.IsTrivial L M]
    (c : LieModule.Cohomology.twoCocycle R L M) :
    (LieAlgebra.ofTwoCocycle.proj c).IsCentralExtension where
  surjective := LieAlgebra.ofTwoCocycle.proj_surjective c
  ker_le_center v hv := by
    rw [LieModule.mem_maxTrivSubmodule]
    intro w
    have hker : ((LieAlgebra.ofProd c).symm v).1 = 0 :=
      (LieAlgebra.ofTwoCocycle.mem_ker_proj c).mp hv
    rw [LieAlgebra.bracket_ofTwoCocycle, hker, lie_zero, map_zero, zero_add, trivial_lie_zero,
      zero_lie, sub_zero]
    exact LieAlgebra.of_zero c

namespace IsUniversalCentralExtension

/-- The total Lie algebra `U` of a universal central extension `u : U →ₗ⁅R⁆ L` is perfect. -/
theorem derivedSeries_domain_eq_top {U : Type v} [LieRing U] [LieAlgebra R U]
    {u : U →ₗ⁅R⁆ L} (hu : u.IsUniversalCentralExtension.{max uL v}) :
    LieAlgebra.derivedSeries R U 1 = ⊤ := by
  have hq : (LieHom.fst R L (LieAlgebra.Abelianization R U)).IsCentralExtension := by
    refine ⟨LieHom.fst_surjective, fun p hp ↦ ?_⟩
    rw [LieModule.mem_maxTrivSubmodule]
    intro q
    have hp1 : p.1 = 0 := hp
    ext
    · simp [hp1]
    · exact trivial_lie_zero _ _ _ _
  obtain ⟨φ, -, hφ_uniq⟩ := hu.existsUnique_lift hq
  have h₁ : φ = u.prod 0 := (hφ_uniq (u.prod 0) rfl).symm
  have h₂ : φ = u.prod (LieAlgebra.Abelianization.mk R U) :=
    (hφ_uniq (u.prod (LieAlgebra.Abelianization.mk R U)) rfl).symm
  have hmk : LieAlgebra.Abelianization.mk R U = 0 := by
    simpa only [LieHom.snd_prod] using
      congrArg ((LieHom.snd R L (LieAlgebra.Abelianization R U)).comp ·) (h₂.symm.trans h₁)
  rw [← LieAlgebra.Abelianization.ker_mk R U, hmk]
  ext x
  simp

/-- The base Lie algebra `L` of a universal central extension `u : U →ₗ⁅R⁆ L` is perfect. -/
theorem derivedSeries_target_eq_top {U : Type v} [LieRing U] [LieAlgebra R U]
    {u : U →ₗ⁅R⁆ L} (hu : u.IsUniversalCentralExtension.{max uL v}) :
    LieAlgebra.derivedSeries R L 1 = ⊤ := by
  rw [← LieIdeal.derivedSeries_map_eq 1 hu.surjective, hu.derivedSeries_domain_eq_top]
  exact u.idealRange_eq_map.symm.trans (u.idealRange_eq_top_of_surjective hu.surjective)

/-- Every universal central extension is a stem central extension. -/
theorem isStemExtension {U : Type v} [LieRing U] [LieAlgebra R U]
    {u : U →ₗ⁅R⁆ L} (hu : u.IsUniversalCentralExtension.{max uL v}) : u.IsStemExtension :=
  ⟨hu.toIsCentralExtension, hu.derivedSeries_domain_eq_top ▸ le_top⟩

/-- The canonical lift `U →ₗ⁅R⁆ F` from a universal central extension `u : U →ₗ⁅R⁆ L` to `q`. -/
noncomputable def lift {U : Type*} [LieRing U] [LieAlgebra R U] {u : U →ₗ⁅R⁆ L}
    (hu : u.IsUniversalCentralExtension.{w}) {F : Type w} [LieRing F] [LieAlgebra R F]
    {q : F →ₗ⁅R⁆ L} (hq : q.IsCentralExtension) : U →ₗ⁅R⁆ F :=
  (hu.existsUnique_lift hq).choose

@[simp, grind =]
theorem comp_lift {U : Type*} [LieRing U] [LieAlgebra R U] {u : U →ₗ⁅R⁆ L}
    (hu : u.IsUniversalCentralExtension.{w}) {F : Type w} [LieRing F] [LieAlgebra R F]
    {q : F →ₗ⁅R⁆ L} (hq : q.IsCentralExtension) : q.comp (hu.lift hq) = u :=
  (hu.existsUnique_lift hq).choose_spec.1

@[simp, grind =]
theorem apply_lift {U : Type*} [LieRing U] [LieAlgebra R U] {u : U →ₗ⁅R⁆ L}
    (hu : u.IsUniversalCentralExtension.{w}) {F : Type w} [LieRing F] [LieAlgebra R F]
    {q : F →ₗ⁅R⁆ L} (hq : q.IsCentralExtension) (x : U) : q (hu.lift hq x) = u x :=
  DFunLike.congr_fun (hu.comp_lift hq) x

/-- Uniqueness of the universal central extension lift `hu.lift hq`. -/
theorem lift_unique {U : Type*} [LieRing U] [LieAlgebra R U] {u : U →ₗ⁅R⁆ L}
    (hu : u.IsUniversalCentralExtension.{w}) {F : Type w} [LieRing F] [LieAlgebra R F]
    {q : F →ₗ⁅R⁆ L} (hq : q.IsCentralExtension) {φ : U →ₗ⁅R⁆ F} (hφ : q.comp φ = u) :
    φ = hu.lift hq :=
  (hu.existsUnique_lift hq).choose_spec.2 φ hφ

/-- Canonical Lie algebra isomorphism `U₁ ≃ₗ⁅R⁆ U₂` over `L` between universal central covers. -/
noncomputable def lieEquiv {U₁ : Type u₁} {U₂ : Type u₂} [LieRing U₁] [LieAlgebra R U₁]
    [LieRing U₂] [LieAlgebra R U₂] {u₁ : U₁ →ₗ⁅R⁆ L} {u₂ : U₂ →ₗ⁅R⁆ L}
    (hu₁ : u₁.IsUniversalCentralExtension.{u₂}) (hu₂ : u₂.IsUniversalCentralExtension.{u₁})
    (hu₁_self : u₁.IsUniversalCentralExtension.{u₁})
    (hu₂_self : u₂.IsUniversalCentralExtension.{u₂}) : U₁ ≃ₗ⁅R⁆ U₂ :=
  { hu₁.lift hu₂.toIsCentralExtension with
    invFun := hu₂.lift hu₁.toIsCentralExtension
    left_inv := fun x ↦ by
      have hid : (hu₂.lift hu₁.toIsCentralExtension).comp (hu₁.lift hu₂.toIsCentralExtension) =
          LieHom.id :=
        (hu₁_self.lift_unique hu₁.toIsCentralExtension (by ext; simp)).trans
          (hu₁_self.lift_unique hu₁.toIsCentralExtension u₁.comp_id).symm
      exact DFunLike.congr_fun hid x
    right_inv := fun y ↦ by
      have hid : (hu₁.lift hu₂.toIsCentralExtension).comp (hu₂.lift hu₁.toIsCentralExtension) =
          LieHom.id :=
        (hu₂_self.lift_unique hu₂.toIsCentralExtension (by ext; simp)).trans
          (hu₂_self.lift_unique hu₂.toIsCentralExtension u₂.comp_id).symm
      exact DFunLike.congr_fun hid y }

/-- Two universal central extensions of `L` in the same universe are isomorphic over `L` via a
unique `R`-Lie algebra equivalence. -/
theorem existsUnique_lieEquiv_comp_eq {U₁ U₂ : Type u} [LieRing U₁] [LieAlgebra R U₁]
    [LieRing U₂] [LieAlgebra R U₂] {u₁ : U₁ →ₗ⁅R⁆ L} {u₂ : U₂ →ₗ⁅R⁆ L}
    (hu₁ : u₁.IsUniversalCentralExtension.{u}) (hu₂ : u₂.IsUniversalCentralExtension.{u}) :
    ∃! Φ : U₁ ≃ₗ⁅R⁆ U₂, u₂.comp Φ.toLieHom = u₁ := by
  refine ⟨hu₁.lieEquiv hu₂ hu₁ hu₂, hu₁.comp_lift hu₂.toIsCentralExtension, fun Φ hΦ ↦ ?_⟩
  ext x
  exact DFunLike.congr_fun (hu₁.lift_unique hu₂.toIsCentralExtension hΦ) x

/-- For any stem central extension `p : F →ₗ⁅R⁆ L`, the unique lift from a universal central
extension is surjective. -/
theorem lift_surjective_of_isStemExtension {U : Type*} [LieRing U] [LieAlgebra R U]
    {u : U →ₗ⁅R⁆ L} (hu : u.IsUniversalCentralExtension.{w}) {F : Type w} [LieRing F]
    [LieAlgebra R F] {p : F →ₗ⁅R⁆ L} (hp : p.IsStemExtension) :
    Function.Surjective (hu.lift hp.toIsCentralExtension) := by
  let φ := hu.lift hp.toIsCentralExtension
  have hdecomp : ∀ e : F, ∃ x : U, e - φ x ∈ p.ker := fun e ↦ by
    obtain ⟨x, hx⟩ := hu.surjective (p e)
    exact ⟨x, by rw [LieHom.mem_ker, map_sub, hu.apply_lift hp.toIsCentralExtension, hx, sub_self]⟩
  have hder : (LieAlgebra.derivedSeries R F 1).toSubmodule ≤ φ.range.toSubmodule := by
    rw [← LieIdeal.toLieSubalgebra_toSubmodule, LieAlgebra.coe_derivedSeries_one_eq,
      Submodule.span_le]
    rintro _ ⟨e₁, e₂, rfl⟩
    obtain ⟨x₁, hx₁⟩ := hdecomp e₁
    obtain ⟨x₂, hx₂⟩ := hdecomp e₂
    have heq : ⁅e₁, e₂⁆ = ⁅φ x₁, φ x₂⁆ :=
      hp.toIsCentralExtension.lie_eq_of_apply_eq
        (sub_eq_zero.mp (by simpa [LieHom.mem_ker] using hx₁))
        (sub_eq_zero.mp (by simpa [LieHom.mem_ker] using hx₂))
    exact (heq.trans (φ.map_lie x₁ x₂).symm) ▸ ⟨⁅x₁, x₂⁆, rfl⟩
  intro e
  obtain ⟨x, hx⟩ := hdecomp e
  obtain ⟨y, hy⟩ := hder (hp.ker_le_derived hx)
  have hy' : φ y = e - φ x := hy
  refine ⟨x + y, ?_⟩
  change φ (x + y) = e
  rw [map_add, hy']
  abel

end IsUniversalCentralExtension

end Extensions

end LieHom
