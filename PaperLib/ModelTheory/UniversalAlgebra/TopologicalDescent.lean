module

public import PaperLib.CategoryTheory.RegularCategory.EffectiveDescent
public import PaperLib.ModelTheory.UniversalAlgebra.TopologicalModel

import Mathlib.Data.ZMod.Basic

/-!
# Topological Descent in `TopModelCat`: Johnstone–Pedicchio / Gran–Rossi Theorem

Effective equivalence relations, the Johnstone–Pedicchio / Gran–Rossi characterization of
effective descent morphisms in categories of topological models `Variety.TopModelCat.{u, v, w} V`
under syntactic Bourn terms, effective descent of the initial-to-terminal morphism when a closed
constant term exists, and non-Barr-exactness witnesses via non-subspace internal equivalence
relations.

## Main declarations

- `Variety.TopModelCat.pair_injective_of_isInternalEqRel`,
  `Variety.TopModelCat.internalEqRelCongruence`: injectivity of the pair map and congruence on `X`
  induced by an internal equivalence relation `(r₀, r₁ : R ⟶ X)` in `TopModelCat V`.
- `Variety.TopModelCat.isKernelPair_iff_isInducing`,
  `Variety.TopModelCat.isKernelPair_iff_isEmbedding`,
  `Variety.TopModelCat.exists_isKernelPair_iff_isInducing`,
  `Variety.TopModelCat.not_isBarrExact_of_exists_nonInducing_internalEqRel`:
  an internal equivalence relation in `TopModelCat V` is a kernel pair iff its pair map into
  `X × X` is a topological embedding (`IsInducing`), giving a topological criterion for failure of
  Barr-exactness.
- `Variety.TopModelCat.isKernelPair_algebra_pair`,
  `Variety.TopModelCat.isEffectiveDescent_of_isRegularEpi`,
  `Variety.TopModelCat.isEffectiveDescent_iff_isRegularEpi`,
  `Variety.TopModelCat.nonempty_monadicRightAdjoint_overPullback_iff_isRegularEpi`,
  `Variety.TopModelCat.isEffectiveDescent_iff_isOpenQuotientMap`,
  `Variety.TopModelCat.isEffectiveDescent_iff_isOpenMap_and_surjective`,
  `Variety.TopModelCat.isEffectiveDescent_tfae`:
  Johnstone–Pedicchio / Gran–Rossi Effective Descent Theorem for `TopModelCat V` under
  `SatisfiesBournTerms V.toQuasivariety bt`.
- `Variety.TopModelCat.isRegularEpi_initial_to_terminal`,
  `Variety.TopModelCat.isEffectiveDescent_initial_to_terminal`,
  `Variety.TopModelCat.nonempty_monadicRightAdjoint_overPullback_initial_to_terminal`:
  when `Nonempty (L.Term Empty)`, the initial-to-terminal morphism is open surjective, hence a
  regular epimorphism and an effective descent morphism.
- Positive & negative witnesses:
  `subCancelVariety_topModelCat_isEffectiveDescent_initial_to_terminal`,
  `ringVariety_topModelCat_isEffectiveDescent_initial_to_terminal`,
  `not_isBarrExact_ringVariety_topModelCat`.
-/

universe u v w

open CategoryTheory CategoryTheory.Limits FirstOrder Topology

namespace FirstOrder.Language

namespace Variety.TopModelCat

variable {L : Language.{u, v}} {V : L.Variety}

/-! ### Internal Equivalence Relations and the Topological Embedding Criterion -/

section InternalEqRelCriterion

/-- For any internal equivalence relation `(r₀, r₁ : R ⟶ X)` in `TopModelCat.{u, v, w} V`, the
pair map `z ↦ (r₀.hom z, r₁.hom z)` is injective. -/
public theorem pair_injective_of_isInternalEqRel
    {R X : TopModelCat.{u, v, w} V} {r₀ r₁ : R ⟶ X} (hr : IsInternalEqRel r₀ r₁) :
    Function.Injective (fun z : R ↦ (r₀.hom z, r₁.hom z)) := by
  intro z₁ z₂ hz
  have h₁ : r₀.hom z₁ = r₀.hom z₂ := congrArg Prod.fst hz
  have h₂ : r₁.hom z₁ = r₁.hom z₂ := congrArg Prod.snd hz
  let pHom : R →[L] X × X := r₀.hom.prod r₁.hom
  let S : L.Substructure (R × R) := Hom.pullbackSub pHom pHom
  let W : TopModelCat.{u, v, w} V := of V S ((R.models.prod R.models).substructure S)
  let u : W ⟶ R := ofHom ((Language.Hom.fst L R R).comp S.subtype.toHom)
    (continuous_fst.comp continuous_subtypeVal)
  let v : W ⟶ R := ofHom ((Language.Hom.snd L R R).comp S.subtype.toHom)
    (continuous_snd.comp continuous_subtypeVal)
  have huv : u = v := hr.hom_ext
    (hom_ext fun p ↦ congrArg Prod.fst p.property) (hom_ext fun p ↦ congrArg Prod.snd p.property)
  exact congr_hom huv ⟨(z₁, z₂), Prod.ext h₁ h₂⟩

/-- Congruence on `X` induced by an internal equivalence relation `(r₀, r₁ : R ⟶ X)` in
`TopModelCat.{u, v, w} V`. -/
@[expose] public def internalEqRelCongruence {R X : TopModelCat.{u, v, w} V}
    {r₀ r₁ : R ⟶ X} (hr : IsInternalEqRel r₀ r₁) : L.Congruence X where
  toSetoid :=
    { r x₁ x₂ := ∃ z : R, r₀.hom z = x₁ ∧ r₁.hom z = x₂
      iseqv :=
        { refl x := let ⟨δ, hδ₀, hδ₁⟩ := hr.refl; ⟨δ.hom x, congr_hom hδ₀ x, congr_hom hδ₁ x⟩
          symm := fun ⟨z, hz₀, hz₁⟩ ↦ let ⟨σ, hσ₀, hσ₁⟩ := hr.symm
            ⟨σ.hom z, (congr_hom hσ₀ z).trans hz₁, (congr_hom hσ₁ z).trans hz₀⟩
          trans := fun ⟨z, hz₀, hz₁⟩ ⟨u, hu₀, hu₁⟩ ↦ by
            obtain ⟨τ, hτ₀, hτ₁⟩ := hr.trans (explicitPullbackFst r₁ r₀) (explicitPullbackSnd r₁ r₀)
              (hom_ext fun p ↦ p.property)
            let p : explicitPullbackObj r₁ r₀ := ⟨(z, u), hz₁.trans hu₀.symm⟩
            exact ⟨τ.hom p, (congr_hom hτ₀ p).trans hz₀, (congr_hom hτ₁ p).trans hu₁⟩ } }
  fun_equiv' {_} f {_ _} h := by
    choose z hz₀ hz₁ using h
    refine ⟨Structure.funMap f z, ?_, ?_⟩
    · rw [r₀.hom.map_fun]; exact congrArg (Structure.funMap f) (funext hz₀)
    · rw [r₁.hom.map_fun]; exact congrArg (Structure.funMap f) (funext hz₁)

/-- Definitional unfolding of `internalEqRelCongruence`. -/
public theorem internalEqRelCongruence_def {R X : TopModelCat.{u, v, w} V}
    {r₀ r₁ : R ⟶ X} (hr : IsInternalEqRel r₀ r₁) :
    (internalEqRelCongruence hr).r = fun x₁ x₂ ↦ ∃ z : R, r₀.hom z = x₁ ∧ r₁.hom z = x₂ := rfl

/-- Two elements of `X` are related by `internalEqRelCongruence hr` iff a witness in `R` projects
to them. -/
public theorem internalEqRelCongruence_iff {R X : TopModelCat.{u, v, w} V}
    {r₀ r₁ : R ⟶ X} (hr : IsInternalEqRel r₀ r₁) (x₁ x₂ : X) :
    internalEqRelCongruence hr x₁ x₂ ↔ ∃ z : R, r₀.hom z = x₁ ∧ r₁.hom z = x₂ := Iff.rfl

private theorem isInducing_of_isKernelPair {R X Q : TopModelCat.{u, v, w} V}
    {q : X ⟶ Q} {r₀ r₁ : R ⟶ X} (hkp : IsKernelPair q r₀ r₁) :
    IsInducing (fun z : R ↦ (r₀.hom z, r₁.hom z)) := by
  let e : R ≅ explicitPullbackObj q q :=
    IsLimit.conePointUniqueUpToIso hkp.isLimit (explicitPullbackIsLimit q q)
  have he_fst : e.hom ≫ explicitPullbackFst q q = r₀ :=
    IsLimit.conePointUniqueUpToIso_hom_comp hkp.isLimit (explicitPullbackIsLimit q q) .left
  have he_snd : e.hom ≫ explicitPullbackSnd q q = r₁ :=
    IsLimit.conePointUniqueUpToIso_hom_comp hkp.isLimit (explicitPullbackIsLimit q q) .right
  have hcomp : (fun z : R ↦ (r₀.hom z, r₁.hom z)) =
      Subtype.val ∘ ⇑(homeomorphOfIso e) := funext fun z ↦
    Prod.ext (congr_hom he_fst z).symm (congr_hom he_snd z).symm
  rw [hcomp]
  exact IsInducing.subtypeVal.comp (homeomorphOfIso e).isInducing

private theorem isKernelPair_quotientMk_of_isInducing [L.IsAlgebraic]
    {bt : L.BournTerms} (hbt : SatisfiesBournTerms V.toQuasivariety bt)
    {R X : TopModelCat.{u, v, w} V} {r₀ r₁ : R ⟶ X} (hr : IsInternalEqRel r₀ r₁)
    (hind : IsInducing (fun z : R ↦ (r₀.hom z, r₁.hom z))) :
    IsKernelPair (quotientMk hbt X (internalEqRelCongruence hr)) r₀ r₁ := by
  let c := internalEqRelCongruence hr
  let q := quotientMk hbt X c
  have hw : r₀ ≫ q = r₁ ≫ q := hom_ext fun z ↦ Congruence.quotMk_eq_iff.mpr ⟨z, rfl, rfl⟩
  have hinj := pair_injective_of_isInternalEqRel hr
  have hex (s : PullbackCone q q) (a : s.pt) :
      ∃ z : R, r₀.hom z = s.fst.hom a ∧ r₁.hom z = s.snd.hom a :=
    Congruence.quotMk_eq_iff.mp (congr_hom s.condition a)
  let liftFun (s : PullbackCone q q) (a : s.pt) : R := (hex s a).choose
  have hfst (s : PullbackCone q q) (a : s.pt) : r₀.hom (liftFun s a) = s.fst.hom a :=
    (hex s a).choose_spec.1
  have hsnd (s : PullbackCone q q) (a : s.pt) : r₁.hom (liftFun s a) = s.snd.hom a :=
    (hex s a).choose_spec.2
  have hpair (s : PullbackCone q q) :
      ((fun z : R ↦ (r₀.hom z, r₁.hom z)) ∘ liftFun s) =
        fun a : s.pt ↦ (s.fst.hom a, s.snd.hom a) :=
    funext fun a ↦ Prod.ext (hfst s a) (hsnd s a)
  refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw
    (fun s ↦ ofHom
      ⟨liftFun s,
        fun {_} f x ↦ hinj (Prod.ext
          (by dsimp only; rw [hfst, s.fst.hom.map_fun, r₀.hom.map_fun]
              exact congrArg _ (funext fun i ↦ (hfst s _).symm))
          (by dsimp only; rw [hsnd, s.snd.hom.map_fun, r₁.hom.map_fun]
              exact congrArg _ (funext fun i ↦ (hsnd s _).symm))),
        fun {_} r _ _ ↦ isEmptyElim r⟩
      (hind.continuous_iff.mpr (by
        change Continuous ((fun z : R ↦ (r₀.hom z, r₁.hom z)) ∘ liftFun s)
        rw [hpair s]; exact s.fst.continuous_toFun.prodMk s.snd.continuous_toFun)))
    (fun s ↦ hom_ext (hfst s)) (fun s ↦ hom_ext (hsnd s))
    (fun s m hm₀ hm₁ ↦ hom_ext fun a ↦ hinj (Prod.ext
      ((congr_hom hm₀ a).trans (hfst s a).symm) ((congr_hom hm₁ a).trans (hsnd s a).symm)))⟩⟩

/-- In `TopModelCat V` (with `[L.IsAlgebraic]` and Bourn terms `bt`), an internal equivalence
relation `(r₀, r₁ : R ⟶ X)` is the kernel pair of a morphism `q : X ⟶ Q` if and only if the pair
map `z ↦ (r₀.hom z, r₁.hom z)` is `Topology.IsInducing` (equivalently, `R` carries the subspace
topology from `X × X`). -/
public theorem isKernelPair_iff_isInducing [L.IsAlgebraic]
    {bt : L.BournTerms} (hbt : SatisfiesBournTerms V.toQuasivariety bt)
    {R X : TopModelCat.{u, v, w} V} {r₀ r₁ : R ⟶ X} (hr : IsInternalEqRel r₀ r₁) :
    (∃ (Q : TopModelCat.{u, v, w} V) (q : X ⟶ Q), IsKernelPair q r₀ r₁) ↔
      IsInducing (fun z : R ↦ (r₀.hom z, r₁.hom z)) :=
  ⟨fun ⟨_, _, hkp⟩ ↦ isInducing_of_isKernelPair hkp,
    fun hind ↦ ⟨_, quotientMk hbt X (internalEqRelCongruence hr),
      isKernelPair_quotientMk_of_isInducing hbt hr hind⟩⟩

/-- In `TopModelCat V` (with `[L.IsAlgebraic]` and Bourn terms `bt`), an internal equivalence
relation `(r₀, r₁ : R ⟶ X)` is the kernel pair of some morphism iff `z ↦ (r₀.hom z, r₁.hom z)`
is a topological embedding (`Topology.IsEmbedding`). -/
public theorem isKernelPair_iff_isEmbedding [L.IsAlgebraic]
    {bt : L.BournTerms} (hbt : SatisfiesBournTerms V.toQuasivariety bt)
    {R X : TopModelCat.{u, v, w} V} {r₀ r₁ : R ⟶ X} (hr : IsInternalEqRel r₀ r₁) :
    (∃ (Q : TopModelCat.{u, v, w} V) (q : X ⟶ Q), IsKernelPair q r₀ r₁) ↔
      IsEmbedding (fun z : R ↦ (r₀.hom z, r₁.hom z)) :=
  (isKernelPair_iff_isInducing hbt hr).trans
    ⟨fun h ↦ ⟨h, pair_injective_of_isInternalEqRel hr⟩, fun h ↦ h.isInducing⟩

/-- Unconditional form of `isKernelPair_iff_isInducing` for a given quotient morphism
`q = quotientMk hbt X (internalEqRelCongruence hr)`. -/
public theorem exists_isKernelPair_iff_isInducing [L.IsAlgebraic]
    {bt : L.BournTerms} (hbt : SatisfiesBournTerms V.toQuasivariety bt)
    {R X : TopModelCat.{u, v, w} V} {r₀ r₁ : R ⟶ X} (hr : IsInternalEqRel r₀ r₁) :
    IsKernelPair (quotientMk hbt X (internalEqRelCongruence hr)) r₀ r₁ ↔
      IsInducing (fun z : R ↦ (r₀.hom z, r₁.hom z)) :=
  ⟨fun hkp ↦ isInducing_of_isKernelPair hkp,
    fun hind ↦ isKernelPair_quotientMk_of_isInducing hbt hr hind⟩

/-- **Non-Barr-exactness criterion for `TopModelCat V`**: if `TopModelCat V` admits an internal
equivalence relation `(r₀, r₁ : R ⟶ X)` whose pair map `z ↦ (r₀.hom z, r₁.hom z)` is not
`Topology.IsInducing`, then `TopModelCat V` is not Barr-exact. -/
public theorem not_isBarrExact_of_exists_nonInducing_internalEqRel
    (h : ∃ (R X : TopModelCat.{u, v, w} V) (r₀ r₁ : R ⟶ X),
      IsInternalEqRel r₀ r₁ ∧ ¬ IsInducing (fun z : R ↦ (r₀.hom z, r₁.hom z))) :
    ¬ IsBarrExact (TopModelCat.{u, v, w} V) := by
  rintro ⟨_, hEff⟩
  obtain ⟨R, X, r₀, r₁, hr, hnot⟩ := h
  obtain ⟨Q, q, hkp⟩ := hEff r₀ r₁ hr
  exact hnot (isInducing_of_isKernelPair hkp)

end InternalEqRelCriterion

/-! ### Johnstone–Pedicchio / Gran–Rossi Effective Descent Theorem -/

section JohnstonePedicchioGranRossi

variable [L.IsAlgebraic]

/-- For any Eilenberg–Moore algebra `A` of the monad induced by `Over.mapPullbackAdj p`, the
canonical internal equivalence relation on `(Over.map p).obj A.A` in `Over B` is a kernel pair. -/
public theorem isKernelPair_algebra_pair {bt : L.BournTerms}
    (hbt : SatisfiesBournTerms V.toQuasivariety bt)
    {E B : TopModelCat.{u, v, w} V} (p : E ⟶ B)
    (A : (Over.mapPullbackAdj p).toMonad.Algebra) :
    ∃ (Q : Over B) (q : (Over.map p).obj A.A ⟶ Q),
      IsKernelPair q ((Over.map p).map A.a)
        ((Over.mapPullbackAdj p).counit.app ((Over.map p).obj A.A)) := by
  let T := (Over.mapPullbackAdj p).toMonad
  let r₀ : (Over.map p).obj (T.obj A.A) ⟶ (Over.map p).obj A.A := (Over.map p).map A.a
  let r₁ : (Over.map p).obj (T.obj A.A) ⟶ (Over.map p).obj A.A :=
    (Over.mapPullbackAdj p).counit.app ((Over.map p).obj A.A)
  have hr : IsInternalEqRel r₀ r₁ := over_algebra_main_pair_isInternalEqRel p A
  have hr_left : IsInternalEqRel r₀.left r₁.left := hr.left_of_over
  let D : TopModelCat.{u, v, w} V := A.A.left
  let δ : D ⟶ E := A.A.hom
  let h₁ : D ⟶ B := ((Over.map p).obj A.A).hom
  let sq₁ : IsPullback r₁.left (T.obj A.A).hom h₁ p := by
    have hfst : r₁.left = Limits.pullback.fst h₁ p :=
      congrArg Over.Hom.left (Over.mapPullbackAdj_counit_app p ((Over.map p).obj A.A))
    rw [hfst]; exact IsPullback.of_hasPullback h₁ p
  let cExp := explicitPullbackIsLimit h₁ p
  let e : (T.obj A.A).left ≅ explicitPullbackObj h₁ p :=
    IsLimit.conePointUniqueUpToIso sq₁.isLimit cExp
  have he_fst : e.hom ≫ explicitPullbackFst h₁ p = r₁.left :=
    IsLimit.conePointUniqueUpToIso_hom_comp sq₁.isLimit cExp .left
  have he_snd : e.hom ≫ explicitPullbackSnd h₁ p = (T.obj A.A).hom :=
    IsLimit.conePointUniqueUpToIso_hom_comp sq₁.isLimit cExp .right
  let φ : (T.obj A.A).left → D × D := fun z ↦ (r₀.left.hom z, r₁.left.hom z)
  let ψ : D × D → D × E := fun xy ↦ (xy.2, δ.hom xy.1)
  have hcomp : ψ ∘ φ = Subtype.val ∘ ⇑(homeomorphOfIso e) := funext fun z ↦ by
    have ha_snd : r₀.left.hom z = A.a.left.hom z := rfl
    have hδr₀ : δ.hom (r₀.left.hom z) = (T.obj A.A).hom.hom z := congr_hom (Over.w A.a) z
    exact Prod.ext (congr_hom he_fst z).symm (hδr₀.trans (congr_hom he_snd z).symm)
  have hψφ_ind : IsInducing (ψ ∘ φ) := by
    rw [hcomp]; exact IsInducing.subtypeVal.comp (homeomorphOfIso e).isInducing
  have hφ_cont : Continuous φ := r₀.left.continuous_toFun.prodMk r₁.left.continuous_toFun
  have hψ_cont : Continuous ψ :=
    continuous_snd.prodMk (δ.continuous_toFun.comp continuous_fst)
  have hφ_ind : IsInducing φ := IsInducing.of_comp hφ_cont hψ_cont hψφ_ind
  let c := internalEqRelCongruence hr_left
  let π := quotientMk hbt D c
  have hkp_left : IsKernelPair π r₀.left r₁.left :=
    isKernelPair_quotientMk_of_isInducing hbt hr_left hφ_ind
  have hcoeq_h₁ : r₀.left ≫ h₁ = r₁.left ≫ h₁ := (Over.w r₀).trans (Over.w r₁).symm
  let c₀ := Congruence.ker h₁.hom
  have hle : c ≤ c₀ := by
    rintro x₁ x₂ ⟨z, rfl, rfl⟩
    exact congr_hom hcoeq_h₁ z
  let zMap : quotientObj hbt D c ⟶ B :=
    ofHom (c.lift h₁.hom hle) ((c.continuous_lift_iff h₁.hom hle).mpr h₁.continuous_toFun)
  have hz : π ≫ zMap = ((Over.map p).obj A.A).hom := hom_ext fun _ ↦ rfl
  exact ⟨Over.mk zMap, Over.homMk π hz, Over.isKernelPair_homMk hz hkp_left⟩

/-- **Johnstone–Pedicchio / Gran–Rossi Effective Descent Theorem**: in `TopModelCat.{u, v, w} V`
over an algebraic language `L` satisfying syntactic Bourn terms `bt`, every regular epimorphism is
an effective descent morphism. -/
theorem isEffectiveDescent_of_isRegularEpi {bt : L.BournTerms}
    (hbt : SatisfiesBournTerms V.toQuasivariety bt)
    {E B : TopModelCat.{u, v, w} V} (p : E ⟶ B) [IsRegularEpi p] :
    IsEffectiveDescent p := by
  have : Regular (TopModelCat.{u, v, w} V) := regular_of_satisfiesBournTerms hbt
  exact isEffectiveDescent_of_isRegularEpi_of_forall_algebra_isKernelPair p
    (isKernelPair_algebra_pair hbt p)

/-- Under `SatisfiesBournTerms V.toQuasivariety bt`, a morphism in `TopModelCat.{u, v, w} V` is
an effective descent morphism iff it is a regular epimorphism. -/
theorem isEffectiveDescent_iff_isRegularEpi {bt : L.BournTerms}
    (hbt : SatisfiesBournTerms V.toQuasivariety bt)
    {E B : TopModelCat.{u, v, w} V} (p : E ⟶ B) :
    IsEffectiveDescent p ↔ IsRegularEpi p := by
  have : Regular (TopModelCat.{u, v, w} V) := regular_of_satisfiesBournTerms hbt
  exact ⟨fun hp ↦ hp.isRegularEpi, fun _ ↦ isEffectiveDescent_of_isRegularEpi hbt p⟩

/-- Under `SatisfiesBournTerms V.toQuasivariety bt`, `Over.pullback p` is monadic iff `p` is a
regular epimorphism. -/
theorem nonempty_monadicRightAdjoint_overPullback_iff_isRegularEpi {bt : L.BournTerms}
    (hbt : SatisfiesBournTerms V.toQuasivariety bt)
    {E B : TopModelCat.{u, v, w} V} (p : E ⟶ B) :
    Nonempty (MonadicRightAdjoint (Over.pullback p)) ↔ IsRegularEpi p :=
  (isEffectiveDescent_iff p).symm.trans (isEffectiveDescent_iff_isRegularEpi hbt p)

/-- Under `SatisfiesBournTerms V.toQuasivariety bt`, a morphism `p` in `TopModelCat.{u, v, w} V` is
an effective descent morphism iff `p.hom` is an open quotient map. -/
theorem isEffectiveDescent_iff_isOpenQuotientMap {bt : L.BournTerms}
    (hbt : SatisfiesBournTerms V.toQuasivariety bt)
    {E B : TopModelCat.{u, v, w} V} (p : E ⟶ B) :
    IsEffectiveDescent p ↔ IsOpenQuotientMap p.hom :=
  (isEffectiveDescent_iff_isRegularEpi hbt p).trans (isRegularEpi_iff_isOpenQuotientMap hbt p)

/-- Under `SatisfiesBournTerms V.toQuasivariety bt`, a morphism `p` in `TopModelCat.{u, v, w} V` is
an effective descent morphism iff `p.hom` is both open and surjective. -/
theorem isEffectiveDescent_iff_isOpenMap_and_surjective {bt : L.BournTerms}
    (hbt : SatisfiesBournTerms V.toQuasivariety bt)
    {E B : TopModelCat.{u, v, w} V} (p : E ⟶ B) :
    IsEffectiveDescent p ↔ IsOpenMap p.hom ∧ Function.Surjective p.hom :=
  (isEffectiveDescent_iff_isRegularEpi hbt p).trans
    (isRegularEpi_iff_isOpenMap_and_surjective hbt p)

/-- Four-way `TFAE` characterization of effective descent morphisms in `TopModelCat.{u, v, w} V`
under `SatisfiesBournTerms V.toQuasivariety bt`: `IsEffectiveDescent p`, `IsRegularEpi p`,
`IsOpenQuotientMap p.hom`, and `IsOpenMap p.hom ∧ Function.Surjective p.hom`. -/
theorem isEffectiveDescent_tfae {bt : L.BournTerms}
    (hbt : SatisfiesBournTerms V.toQuasivariety bt)
    {E B : TopModelCat.{u, v, w} V} (p : E ⟶ B) :
    List.TFAE
      [IsEffectiveDescent p,
       IsRegularEpi p,
       IsOpenQuotientMap p.hom,
       IsOpenMap p.hom ∧ Function.Surjective p.hom] := by
  tfae_have 1 ↔ 2 := isEffectiveDescent_iff_isRegularEpi hbt p
  tfae_have 2 ↔ 3 := isRegularEpi_iff_isOpenQuotientMap hbt p
  tfae_have 2 ↔ 4 := isRegularEpi_iff_isOpenMap_and_surjective hbt p
  tfae_finish

end JohnstonePedicchioGranRossi

/-! ### Effective Descent of the Initial-to-Terminal Morphism -/

section InitialToTerminalDescent

variable [L.IsAlgebraic]

private theorem isOpenMap_and_surjective_to_punit {M N : Type*}
    [TopologicalSpace M] [TopologicalSpace N] [Subsingleton N] [Nonempty M] (f : M → N) :
    IsOpenMap f ∧ Function.Surjective f := by
  refine ⟨fun U hU ↦ ?_, fun y ↦ ⟨Classical.arbitrary M, Subsingleton.elim _ y⟩⟩
  by_cases hne : U.Nonempty
  · obtain ⟨x, hx⟩ := hne
    have huniv : f '' U = Set.univ :=
      Set.eq_univ_of_forall fun y ↦ ⟨x, hx, Subsingleton.elim _ y⟩
    rw [huniv]; exact isOpen_univ
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty]
    exact isOpen_empty

/-- If `L` has at least one closed constant term (`Nonempty (L.Term Empty)`) and `V` satisfies
syntactic Bourn terms `bt`, then the canonical morphism `terminal.from (⊥_ TopModelCat V)` is a
regular epimorphism. -/
theorem isRegularEpi_initial_to_terminal {bt : L.BournTerms}
    (hbt : SatisfiesBournTerms V.toQuasivariety bt) (hclosed : Nonempty (L.Term Empty)) :
    IsRegularEpi (terminal.from (⊥_ TopModelCat.{u, v, max u w} V)) := by
  obtain ⟨t₀⟩ := hclosed
  let I : TopModelCat.{u, v, max u w} V := ⊥_ TopModelCat.{u, v, max u w} V
  let T : TopModelCat.{u, v, max u w} V := ⊤_ TopModelCat.{u, v, max u w} V
  let eI : freeEmptyObj.{u, v, w} V ≅ I := (isInitialFreeEmpty V).uniqueUpToIso initialIsInitial
  let eT : T ≅ punitObj.{u, v, max u w} V := terminalIsTerminal.uniqueUpToIso (isTerminalPUnitObj V)
  have : Nonempty I := ⟨eI.hom.hom (t₀.realize Empty.elim)⟩
  have : Subsingleton T := (equivOfIso eT).toEquiv.subsingleton (β := PUnit.{max u w + 1})
  exact (isRegularEpi_iff_isOpenMap_and_surjective hbt (terminal.from I)).mpr
    (isOpenMap_and_surjective_to_punit (terminal.from I).hom)

/-- If `L` has at least one closed constant term and `V` satisfies syntactic Bourn terms `bt`, then
the canonical initial-to-terminal morphism `terminal.from (⊥_ TopModelCat V)` is an effective
descent morphism. -/
theorem isEffectiveDescent_initial_to_terminal {bt : L.BournTerms}
    (hbt : SatisfiesBournTerms V.toQuasivariety bt) (hclosed : Nonempty (L.Term Empty)) :
    IsEffectiveDescent (terminal.from (⊥_ TopModelCat.{u, v, max u w} V)) := by
  have : IsRegularEpi (terminal.from (⊥_ TopModelCat.{u, v, max u w} V)) :=
    isRegularEpi_initial_to_terminal hbt hclosed
  exact isEffectiveDescent_of_isRegularEpi hbt (terminal.from (⊥_ TopModelCat.{u, v, max u w} V))

/-- Monadicity form of `isEffectiveDescent_initial_to_terminal`. -/
theorem nonempty_monadicRightAdjoint_overPullback_initial_to_terminal {bt : L.BournTerms}
    (hbt : SatisfiesBournTerms V.toQuasivariety bt) (hclosed : Nonempty (L.Term Empty)) :
    Nonempty (MonadicRightAdjoint
      (Over.pullback (terminal.from (⊥_ TopModelCat.{u, v, max u w} V)))) :=
  (isEffectiveDescent_iff _).mp (isEffectiveDescent_initial_to_terminal hbt hclosed)

end InitialToTerminalDescent

end Variety.TopModelCat

/-! ### Non-Vacuity and Non-Barr-Exactness Witnesses -/

section Witnesses

/-- Positive witness: `terminal.from (⊥_ TopModelCat subCancelVariety)` is an effective descent
morphism in every carrier universe `w`. -/
theorem subCancelVariety_topModelCat_isEffectiveDescent_initial_to_terminal :
    IsEffectiveDescent (terminal.from (⊥_ Variety.TopModelCat.{0, 0, w} subCancelVariety)) :=
  Variety.TopModelCat.isEffectiveDescent_initial_to_terminal
    subCancelVariety_satisfiesBournTerms ⟨subZeroClosedTerm⟩

/-- Positive witness: `terminal.from (⊥_ TopModelCat ringVariety)` is an effective descent
morphism in every carrier universe `w`. -/
theorem ringVariety_topModelCat_isEffectiveDescent_initial_to_terminal :
    IsEffectiveDescent (terminal.from (⊥_ Variety.TopModelCat.{0, 0, w} ringVariety)) :=
  Variety.TopModelCat.isEffectiveDescent_initial_to_terminal
    ringVariety_satisfiesBournTerms ⟨(0 : Language.ring.Term Empty)⟩

section RingNonBarrExactWitness

@[instance_reducible]
private def uliftZMod4RingStruct : Language.ring.Structure (ULift.{w} (ZMod 4)) :=
  ringStructureOfRing (ULift.{w} (ZMod 4))

@[instance_reducible]
private def zmod2RingStruct : Language.ring.Structure (ZMod 2) :=
  ringStructureOfRing (ZMod 2)

@[instance_reducible]
private def dualZMod2RingStruct : Language.ring.Structure (ZMod 2 × ZMod 2) where
  funMap {n} f x :=
    match n, f with
    | 0, .zero => (0, 0)
    | 0, .one => (1, 0)
    | 1, .neg => (-(x 0).1, -(x 0).2)
    | 2, .add => ((x 0).1 + (x 1).1, (x 0).2 + (x 1).2)
    | 2, .mul => ((x 0).1 * (x 1).1, (x 0).1 * (x 1).2 + (x 0).2 * (x 1).1)
  RelMap r _ := Empty.elim r

attribute [local instance] uliftZMod4RingStruct zmod2RingStruct

private def zmod4Mod2Hom : ULift.{w} (ZMod 4) →[Language.ring] ZMod 2 where
  toFun z := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) z.down
  map_fun' {n} f x := by
    cases f with
    | zero => rfl
    | one => rfl
    | neg => simp
    | add => simp
    | mul => simp
  map_rel' r := Empty.elim r

@[instance_reducible]
private def zmod4ParityTop : TopologicalSpace (ULift.{w} (ZMod 4)) :=
  TopologicalSpace.induced zmod4Mod2Hom ⊥

private theorem uliftZMod4_models_ringVariety :
    @Variety.Models Language.ring ringVariety (ULift.{w} (ZMod 4)) uliftZMod4RingStruct :=
  (ringVariety.models_iff_mem_modelsFinEquations (ULift.{w} (ZMod 4))).mpr
    (mem_ringClass_iff.mpr ⟨(inferInstance : Ring (ULift.{w} (ZMod 4))), rfl⟩)

private noncomputable def zmod4ParityObj : Variety.TopModelCat.{0, 0, w} ringVariety :=
  @Variety.TopModelCat.of Language.ring ringVariety (ULift.{w} (ZMod 4)) uliftZMod4RingStruct
    zmod4ParityTop
    (@isTopologicalStructure_induced Language.ring (ZMod 2) (ULift.{w} (ZMod 4))
      zmod2RingStruct uliftZMod4RingStruct ⊥
      (@isTopologicalStructure_bot Language.ring (ZMod 2) zmod2RingStruct)
      zmod4Mod2Hom)
    uliftZMod4_models_ringVariety

private def zmod4ParityRelSub :
    Language.ring.Substructure (ULift.{w} (ZMod 4) × ULift.{w} (ZMod 4)) :=
  Hom.eqLocus
    (zmod4Mod2Hom.comp (Hom.fst Language.ring _ _))
    (zmod4Mod2Hom.comp (Hom.snd Language.ring _ _))

private def zmod4DualMap (a b : ZMod 4) : ZMod 2 × ZMod 2 :=
  (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) a, if b - a = 0 then 0 else 1)

private lemma zmod4DualMap_diag :
    ∀ x : ZMod 4, zmod4DualMap x x = (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) x, 0) := by
  decide

private lemma zmod4DualMap_neg : ∀ a b : ZMod 4,
      ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) a =
        ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) b →
      zmod4DualMap (-a) (-b) = (-(zmod4DualMap a b).1, -(zmod4DualMap a b).2) := by
  decide

private lemma zmod4DualMap_add (a₁ b₁ a₂ b₂ : ZMod 4) :
    ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) a₁ =
      ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) b₁ →
    ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) a₂ =
      ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) b₂ →
    zmod4DualMap (a₁ + a₂) (b₁ + b₂) =
      ((zmod4DualMap a₁ b₁).1 + (zmod4DualMap a₂ b₂).1,
       (zmod4DualMap a₁ b₁).2 + (zmod4DualMap a₂ b₂).2) := by
  revert b₁ a₂ b₂; fin_cases a₁ <;> decide

private lemma zmod4DualMap_mul (a₁ b₁ a₂ b₂ : ZMod 4) :
    ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) a₁ =
      ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) b₁ →
    ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) a₂ =
      ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) b₂ →
    zmod4DualMap (a₁ * a₂) (b₁ * b₂) =
      ((zmod4DualMap a₁ b₁).1 * (zmod4DualMap a₂ b₂).1,
       (zmod4DualMap a₁ b₁).1 * (zmod4DualMap a₂ b₂).2 +
         (zmod4DualMap a₁ b₁).2 * (zmod4DualMap a₂ b₂).1) := by
  revert b₁ a₂ b₂; fin_cases a₁ <;> decide

private lemma zmod4DualMap_symm : ∀ a b : ZMod 4,
      ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) a =
        ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) b →
      zmod4DualMap b a = zmod4DualMap a b := by
  decide

private lemma zmod4DualMap_trans (a b c : ZMod 4) :
    ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) a =
      ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) b →
    ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) b =
      ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) c →
    zmod4DualMap a c = ((zmod4DualMap a b).1, (zmod4DualMap a b).2 + (zmod4DualMap b c).2) := by
  revert a b c; decide

private def zmod4RelDualHom :
    @Language.Hom Language.ring zmod4ParityRelSub.{w} (ZMod 2 × ZMod 2)
      zmod4ParityRelSub.inducedStructure dualZMod2RingStruct :=
  @Language.Hom.mk Language.ring zmod4ParityRelSub.{w} (ZMod 2 × ZMod 2)
    zmod4ParityRelSub.inducedStructure dualZMod2RingStruct
    (fun z ↦ zmod4DualMap z.val.1.down z.val.2.down)
    (fun {n} f x ↦ by
      cases f with
      | zero => exact (by decide : zmod4DualMap 0 0 = (0, 0))
      | one => exact (by decide : zmod4DualMap 1 1 = (1, 0))
      | neg => exact zmod4DualMap_neg (x 0).val.1.down (x 0).val.2.down (x 0).property
      | add =>
        exact zmod4DualMap_add (x 0).val.1.down (x 0).val.2.down (x 1).val.1.down (x 1).val.2.down
          (x 0).property (x 1).property
      | mul =>
        exact zmod4DualMap_mul (x 0).val.1.down (x 0).val.2.down (x 1).val.1.down (x 1).val.2.down
          (x 0).property (x 1).property)
    (fun r ↦ Empty.elim r)

@[instance_reducible]
private def zmod4RelDualTop : TopologicalSpace zmod4ParityRelSub.{w} :=
  TopologicalSpace.induced (fun z : zmod4ParityRelSub.{w} ↦
    zmod4DualMap z.val.1.down z.val.2.down) ⊥

private noncomputable def zmod4RelObj : Variety.TopModelCat.{0, 0, w} ringVariety :=
  @Variety.TopModelCat.of Language.ring ringVariety zmod4ParityRelSub.{w} _ zmod4RelDualTop
    (@isTopologicalStructure_induced Language.ring (ZMod 2 × ZMod 2) zmod4ParityRelSub.{w}
      dualZMod2RingStruct _ ⊥
      (@isTopologicalStructure_bot Language.ring (ZMod 2 × ZMod 2) dualZMod2RingStruct)
      zmod4RelDualHom)
    ((uliftZMod4_models_ringVariety.prod uliftZMod4_models_ringVariety).substructure _)

private lemma continuous_induced_bot_of_comp {X Y A B : Type*}
    {f : X → A} {g : Y → B} {h : X → Y} (k : A → B) (hcomp : g ∘ h = k ∘ f) :
    @Continuous X Y (TopologicalSpace.induced f ⊥) (TopologicalSpace.induced g ⊥) h := by
  rw [@continuous_iff_le_induced X Y h (TopologicalSpace.induced f ⊥)
    (TopologicalSpace.induced g ⊥), induced_compose, hcomp, ← induced_compose]
  let _ : TopologicalSpace A := ⊥
  let _ : TopologicalSpace B := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  exact induced_mono (continuous_iff_le_induced.mp continuous_of_discreteTopology)

private noncomputable def zmod4RelFst : zmod4RelObj.{w} ⟶ zmod4ParityObj.{w} :=
  Variety.TopModelCat.ofHom
    ((Hom.fst Language.ring (ULift.{w} (ZMod 4)) (ULift.{w} (ZMod 4))).comp
      zmod4ParityRelSub.subtype.toHom)
    (continuous_induced_bot_of_comp Prod.fst rfl)

private noncomputable def zmod4RelSnd : zmod4RelObj.{w} ⟶ zmod4ParityObj.{w} :=
  Variety.TopModelCat.ofHom
    ((Hom.snd Language.ring (ULift.{w} (ZMod 4)) (ULift.{w} (ZMod 4))).comp
      zmod4ParityRelSub.subtype.toHom)
    (continuous_induced_bot_of_comp Prod.fst (funext fun z ↦ z.property.symm))

private lemma isInternalEqRel_zmod4Rel : IsInternalEqRel zmod4RelFst.{w} zmod4RelSnd.{w} := by
  rw [isInternalEqRel_iff]
  refine ⟨fun W u v hu₀ hu₁ ↦ Variety.TopModelCat.hom_ext fun w₀ ↦
      Subtype.ext (Prod.ext
        (Variety.TopModelCat.congr_hom hu₀ w₀) (Variety.TopModelCat.congr_hom hu₁ w₀)),
    ?_, ?_, fun W a b hab ↦ ?_⟩
  · have hcont : @Continuous (ULift.{w} (ZMod 4)) zmod4ParityRelSub.{w}
        zmod4ParityTop zmod4RelDualTop (fun x ↦ ⟨(x, x), rfl⟩) :=
      continuous_induced_bot_of_comp (fun u : ZMod 2 ↦ (u, (0 : ZMod 2)))
        (funext fun ⟨x⟩ ↦ zmod4DualMap_diag x)
    exact ⟨Variety.TopModelCat.ofHom
      (((Hom.id _ _).prod (Hom.id _ _)).codRestrict zmod4ParityRelSub.{w} fun _ ↦ rfl) hcont,
      Variety.TopModelCat.hom_ext fun _ ↦ rfl, Variety.TopModelCat.hom_ext fun _ ↦ rfl⟩
  · have hcont : @Continuous zmod4ParityRelSub.{w} zmod4ParityRelSub.{w}
        zmod4RelDualTop zmod4RelDualTop (fun z ↦ ⟨(z.val.2, z.val.1), z.property.symm⟩) := by
      rw [@continuous_iff_le_induced _ _ _ zmod4RelDualTop zmod4RelDualTop,
        zmod4RelDualTop, induced_compose]
      have hcomp : ((fun z : zmod4ParityRelSub.{w} ↦ zmod4DualMap z.val.1.down z.val.2.down) ∘
          fun z : zmod4ParityRelSub.{w} ↦
              (⟨(z.val.2, z.val.1), z.property.symm⟩ : zmod4ParityRelSub.{w})) =
          fun z : zmod4ParityRelSub.{w} ↦ zmod4DualMap z.val.1.down z.val.2.down :=
        funext fun z ↦ zmod4DualMap_symm z.val.1.down z.val.2.down z.property
      rw [hcomp]
    exact ⟨Variety.TopModelCat.ofHom
      ((((Hom.snd _ _ _).comp zmod4ParityRelSub.subtype.toHom).prod
        ((Hom.fst _ _ _).comp zmod4ParityRelSub.subtype.toHom)).codRestrict
          zmod4ParityRelSub.{w} fun z ↦ z.property.symm) hcont,
      Variety.TopModelCat.hom_ext fun _ ↦ rfl, Variety.TopModelCat.hom_ext fun _ ↦ rfl⟩
  · let fa : W → zmod4ParityRelSub.{w} := a.hom
    let fb : W → zmod4ParityRelSub.{w} := b.hom
    have htrans_mem (w₀ : W) :
        ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (fa w₀).val.1.down =
          ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (fb w₀).val.2.down := by
      have hw : (fa w₀).val.2 = (fb w₀).val.1 := Variety.TopModelCat.congr_hom hab w₀
      exact (fa w₀).property.trans
        ((congr_arg (fun z : ULift.{w} (ZMod 4) ↦
          ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) z.down) hw).trans (fb w₀).property)
    have hcont : @Continuous W zmod4ParityRelSub.{w} W.top zmod4RelDualTop
        (fun w₀ ↦ ⟨((fa w₀).val.1, (fb w₀).val.2), htrans_mem w₀⟩) := by
      let φMap (z : zmod4ParityRelSub.{w}) : ZMod 2 × ZMod 2 :=
          zmod4DualMap z.val.1.down z.val.2.down
      have ha_le : W.top ≤ TopologicalSpace.induced (φMap ∘ fa) ⊥ := by
        have h := (@continuous_iff_le_induced W zmod4ParityRelSub.{w} fa
          W.top zmod4RelDualTop).mp a.continuous_toFun
        rwa [zmod4RelDualTop, induced_compose] at h
      have hb_le : W.top ≤ TopologicalSpace.induced (φMap ∘ fb) ⊥ := by
        have h := (@continuous_iff_le_induced W zmod4ParityRelSub.{w} fb
          W.top zmod4RelDualTop).mp b.continuous_toFun
        rwa [zmod4RelDualTop, induced_compose] at h
      rw [@continuous_iff_le_induced W zmod4ParityRelSub.{w} _ W.top zmod4RelDualTop,
        zmod4RelDualTop, induced_compose]
      have hfun : (φMap ∘ fun w₀ : W ↦
          (⟨((fa w₀).val.1, (fb w₀).val.2), htrans_mem w₀⟩ : zmod4ParityRelSub.{w})) =
          (fun pq : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) ↦ (pq.1.1, pq.1.2 + pq.2.2)) ∘
            fun w₀ : W ↦ (φMap (fa w₀), φMap (fb w₀)) := funext fun w₀ ↦ by
        have hw : (fa w₀).val.2 = (fb w₀).val.1 := Variety.TopModelCat.congr_hom hab w₀
        have htr := zmod4DualMap_trans (fa w₀).val.1.down (fa w₀).val.2.down (fb w₀).val.2.down
          (fa w₀).property (by rw [hw]; exact (fb w₀).property)
        simpa only [Function.comp_apply, φMap, hw] using htr
      rw [hfun, ← induced_compose]
      let _ : TopologicalSpace (ZMod 2 × ZMod 2) := ⊥
      have : DiscreteTopology (ZMod 2 × ZMod 2) := ⟨rfl⟩
      refine le_trans ?_ (induced_mono <|
        (@continuous_iff_le_induced ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) (ZMod 2 × ZMod 2)
          (fun pq ↦ (pq.1.1, pq.1.2 + pq.2.2)) _ ⊥).mp continuous_of_discreteTopology)
      exact (@continuous_iff_le_induced W ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2))
        (fun w₀ ↦ (φMap (fa w₀), φMap (fb w₀))) W.top _).mp
        (((@continuous_iff_le_induced W (ZMod 2 × ZMod 2) _ W.top ⊥).mpr ha_le).prodMk
          ((@continuous_iff_le_induced W (ZMod 2 × ZMod 2) _ W.top ⊥).mpr hb_le))
    exact ⟨Variety.TopModelCat.ofHom
      (((zmod4RelFst.hom.comp a.hom).prod (zmod4RelSnd.hom.comp b.hom)).codRestrict
        zmod4ParityRelSub.{w} htrans_mem) hcont,
      Variety.TopModelCat.hom_ext fun _ ↦ rfl, Variety.TopModelCat.hom_ext fun _ ↦ rfl⟩

private lemma not_isInducing_zmod4Rel :
    ¬ @IsInducing zmod4RelObj.{w} (zmod4ParityObj.{w} × zmod4ParityObj.{w})
      zmod4RelDualTop (@instTopologicalSpaceProd _ _ zmod4ParityTop zmod4ParityTop)
      (fun z ↦ (zmod4RelFst.hom z, zmod4RelSnd.hom z)) := by
  intro hind
  let _ : TopologicalSpace zmod4ParityRelSub.{w} := zmod4RelDualTop
  let _ : TopologicalSpace (ULift.{w} (ZMod 4)) := zmod4ParityTop
  let Δ₀ : Set zmod4ParityRelSub.{w} := { z | zmod4DualMap z.val.1.down z.val.2.down = (0, 0) }
  have hOpenΔ : @IsOpen zmod4ParityRelSub.{w} zmod4RelDualTop Δ₀ := ⟨{(0, 0)}, trivial, rfl⟩
  obtain ⟨W, hW, hpreW⟩ := hind.isOpen_iff.mp hOpenΔ
  let z00 : zmod4ParityRelSub.{w} := ⟨(⟨0⟩, ⟨0⟩), rfl⟩
  have h02_rel : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) 0 =
      ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) 2 := by decide
  let z02 : zmod4ParityRelSub.{w} := ⟨(⟨0⟩, ⟨2⟩), h02_rel⟩
  have hz00_mem : z00 ∈ Δ₀ := by
    change zmod4DualMap (0 : ZMod 4) 0 = (0, 0); decide
  rw [← hpreW] at hz00_mem
  obtain ⟨U, V, hU, hV, h0U, h0V, hUV⟩ := isOpen_prod_iff.mp hW ⟨0⟩ ⟨0⟩ hz00_mem
  have h2V : (⟨2⟩ : ULift.{w} (ZMod 4)) ∈ V := by
    obtain ⟨S, _, rfl⟩ := hV
    have h0S : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (0 : ZMod 4) ∈ S := h0V
    change ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (2 : ZMod 4) ∈ S
    rwa [← h02_rel]
  have hz02_mem : z02 ∈ (fun z : zmod4RelObj.{w} ↦ (zmod4RelFst.hom z, zmod4RelSnd.hom z)) ⁻¹' W :=
    hUV ⟨h0U, h2V⟩
  rw [hpreW] at hz02_mem
  exact (by decide : zmod4DualMap (0 : ZMod 4) 2 ≠ (0, 0)) hz02_mem

/-- **Negative non-Barr-exactness witness**: `Variety.TopModelCat.{0, 0, w} ringVariety` is not
Barr-exact in any carrier universe `w` (the parity congruence on `ZMod 4` equipped with the dual
ring topology over `ZMod 2` forms an internal equivalence relation whose topology is strictly finer
than the subspace topology from the product). -/
theorem not_isBarrExact_ringVariety_topModelCat :
    ¬ IsBarrExact (Variety.TopModelCat.{0, 0, w} ringVariety) :=
  Variety.TopModelCat.not_isBarrExact_of_exists_nonInducing_internalEqRel
    ⟨zmod4RelObj.{w}, zmod4ParityObj.{w}, zmod4RelFst.{w}, zmod4RelSnd.{w},
      isInternalEqRel_zmod4Rel, not_isInducing_zmod4Rel⟩

end RingNonBarrExactWitness

end Witnesses

end FirstOrder.Language
