module

public import PaperLib.CategoryTheory.Presentable.Algebraic
public import PaperLib.RingTheory.Coherent.CardinalPresentability
public import PaperLib.RingTheory.Flat.PureInjective
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.ObjectProperty.IsClosedUnderCardinalFilteredColimits
public import Mathlib.CategoryTheory.Presentable.Comma
public import TauCeti.Algebra.Category.ModuleCat.FinitePresentation.Presentable
public import TauCeti.Algebra.Category.ModuleCat.Flat.FilteredFree

import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Presentable.StrongGenerator
import Mathlib.Data.Rat.Encodable

/-!
# Local Presentability of Module Categories, Flat Modules, and Epimorphisms

Over an arbitrary associative unital ring `R : Type u`, this module develops the local
presentability and accessibility theory of module categories, flat modules, module morphisms,
and module epimorphisms (building on `ModuleCat.instIsLocallyFinitelyPresentable` from
`PaperLib.CategoryTheory.Presentable.Algebraic`):

1. **Local `κ`-presentability of `ModuleCat.{u} R`**: using
   `ModuleCat.instIsLocallyFinitelyPresentable`, `ModuleCat.{u} R` is locally `κ`-presentable for
   every regular cardinal `κ : Cardinal.{u}`. An object `M : ModuleCat.{u} R` is `κ`-presentable
   in `ModuleCat.{u} R` if and only if `Module.IsCardinalPresentable R M κ` (and finitely
   presentable iff `Module.FinitePresentation R M`). When `#R < κ`, `IsCardinalPresentable.{u} M κ`
   is equivalent both to `Module.IsCardinalGenerated R M κ` and to `#M < κ`.
2. **`κ`-accessibility of `FlatModuleCat R`**: the full subcategory `FlatModuleCat R` of left
   `R`-modules satisfying `Module.IsFlat R` is closed under `u`-small filtered colimits in
   `ModuleCat.{u} R`. Generalizing `TauCeti.FiniteFreeOver` to `[Ring R]` and `Module.IsFlat R M`
   shows `FlatModuleCat R` is finitely accessible, hence `κ`-accessible for every regular cardinal
   `κ : Cardinal.{u}` via `Cardinal.SharplyLT.aleph0_of_lt`, with `κ`-presentable objects precisely
   those flat modules that are `κ`-presentable in `ModuleCat.{u} R`.
3. **Local `κ`-presentability of `Arrow (ModuleCat.{u} S)` and `ModuleCat.EpiArrow S`**: for an
   arbitrary ring `S : Type u` and regular cardinal `κ : Cardinal.{u}`, `Arrow (ModuleCat.{u} S)`
   and its full subcategory `ModuleCat.EpiArrow S` of epimorphisms are locally `κ`-presentable, and
   in both categories an object is `κ`-presentable if and only if both domain and codomain are
   `κ`-presentable left `S`-modules.
4. **Concrete `[Nontrivial]` witnesses**: positive and negative witnesses on
   `ModuleCat.{0} (ZMod 2)`, `FlatModuleCat ℤ` (showing `ℚ` is `ℵ₁`-presentable but not
   `ℵ₀`-presentable), and `ModuleCat.EpiArrow ℤ`.

## Main declarations

- `Cardinal.SharplyLT.aleph0_of_lt`: every regular cardinal `κ > ℵ₀` satisfies
  `Cardinal.SharplyLT ℵ₀ κ`.
- `CategoryTheory.ObjectProperty.isCardinalPresentable_of_isClosedUnderCardinalFilteredColimits`:
  any object in an accessibly embedded full subcategory whose underlying object is `κ`-presentable
  remains `κ`-presentable.
- `ModuleCat.isCardinalLocallyPresentable`, `ModuleCat.isLocallyPresentable`: local
  `κ`-presentability and local presentability of `ModuleCat.{u} R`.
- `ModuleCat.isCardinalPresentable_finsupp`,
  `ModuleCat.isCardinalPresentable_iff_moduleIsCardinalPresentable`,
  `ModuleCat.isCardinalPresentable_iff_isCardinalGenerated_of_card_lt`,
  `ModuleCat.isCardinalPresentable_iff_card_lt`: exact algebraic and cardinality characterizations
  of `κ`-presentable objects in `ModuleCat.{u} R`.
- `ModuleCat.isFlat`, `FlatModuleCat`: the flat-module full subcategory of `ModuleCat.{u} R`.
- `FlatModuleCat.instIsFinitelyAccessibleCategory`,
  `FlatModuleCat.instIsCardinalAccessibleCategory`,
  `FlatModuleCat.instIsAccessibleCategory`, `FlatModuleCat.isCardinalPresentable_iff`,
  `FlatModuleCat.isCardinalPresentable_iff_moduleIsCardinalPresentable`,
  `FlatModuleCat.isFinitelyPresentable_iff_finite_projective`: accessibility and presentable-object
  characterizations for `FlatModuleCat R`.
- `ModuleCat.Arrow.isCardinalLocallyPresentable`, `ModuleCat.Arrow.isCardinalPresentable_iff`,
  `ModuleCat.epiArrowProperty`, `ModuleCat.EpiArrow`,
  `ModuleCat.EpiArrow.instIsCardinalLocallyPresentable`,
  `ModuleCat.EpiArrow.isCardinalPresentable_iff`: local `κ`-presentability and `κ`-presentable
  characterizations for `Arrow (ModuleCat.{u} S)` and `ModuleCat.EpiArrow S`.
- `ModuleCat.isFinitelyPresentable_zmod_two`,
  `ModuleCat.not_isFinitelyPresentable_finsupp_zmod_two`,
  `ModuleCat.isCardinalPresentable_finsupp_zmod_two_aleph_one`,
  `FlatModuleCat.not_isFinitelyPresentable_rat`,
  `FlatModuleCat.isCardinalPresentable_rat_aleph_one`,
  `ModuleCat.EpiArrow.isFinitelyPresentable_id_int`,
  `ModuleCat.EpiArrow.not_isFinitelyPresentable_id_rat`,
  `ModuleCat.EpiArrow.isCardinalPresentable_id_rat_aleph_one`: concrete `[Nontrivial]` witnesses.

## References

* Leonid Positselski, *The categories of corings and coalgebras over a ring are locally
  countably presentable*, arXiv:2401.02928 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory Limits Opposite
open scoped Cardinal

universe w u v' u'

section CardinalSharplyLT

namespace Cardinal.SharplyLT

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- Every regular cardinal `κ > ℵ₀` satisfies `Cardinal.SharplyLT ℵ₀ κ`. -/
theorem aleph0_of_lt {κ : Cardinal.{u}} (h : Cardinal.aleph0.{u} < κ) [Fact κ.IsRegular] :
    Cardinal.SharplyLT Cardinal.aleph0.{u} κ := by
  refine Cardinal.SharplyLT.of_pow_lt h fun α β hα hβ ↦ ?_
  obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.mp hα
  have hpow (m : ℕ) : β ^ (m : Cardinal.{u}) < κ := by
    induction m with
    | zero => simpa using Cardinal.one_lt_aleph0.trans h
    | succ m ih =>
      rw [Nat.cast_succ, Cardinal.power_add, Cardinal.power_one]
      exact Cardinal.mul_lt_of_lt (Fact.out : κ.IsRegular).aleph0_le ih hβ
  exact hpow n

end Cardinal.SharplyLT

end CardinalSharplyLT

section ObjectPropertyPresentable

namespace CategoryTheory.ObjectProperty

/-- If `P : ObjectProperty C` is closed under `κ`-filtered colimits and `C` admits `κ`-filtered
colimits, then any object `X : P.FullSubcategory` whose underlying object `X.obj` is
`κ`-presentable in `C` is `κ`-presentable in `P.FullSubcategory`. -/
theorem isCardinalPresentable_of_isClosedUnderCardinalFilteredColimits
    {C : Type u'} [Category.{v'} C] {P : ObjectProperty C} (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [HasCardinalFilteredColimits.{w} C κ] [P.IsClosedUnderCardinalFilteredColimits κ]
    (X : P.FullSubcategory) [IsCardinalPresentable.{w} X.obj κ] :
    IsCardinalPresentable.{w} X κ := by
  refine IsCardinalPresentable.mk fun J _ _ D c hc ↦ ?_
  have := P.ι.preservesColimitsOfShape_of_isCardinalAccessible κ J
  have hc' : IsColimit (P.ι.mapCocone c) := isColimitOfPreserves P.ι hc
  have hX : IsCardinalPresentable.{w} (P.ι.obj X) κ := ‹_›
  refine ⟨fun g ↦ ?_, fun j f₁ f₂ hf ↦ ?_⟩
  · obtain ⟨j, f, hf⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hc' (P.ι.map g)
    refine ⟨j, ObjectProperty.homMk f, P.ι.map_injective ?_⟩
    simpa using hf
  · have hf' : (P.ι.map f₁) ≫ (P.ι.mapCocone c).ι.app j =
        (P.ι.map f₂) ≫ (P.ι.mapCocone c).ι.app j := by
      simpa using P.ι.congr_map hf
    obtain ⟨j', a, ha⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ hc' _ _ hf'
    refine ⟨j', a, P.ι.map_injective ?_⟩
    simpa using ha

end CategoryTheory.ObjectProperty

end ObjectPropertyPresentable

namespace ModuleCat

section LocalPresentability

attribute [local instance] Cardinal.fact_isRegular_aleph0

variable (R : Type u) [Ring R]

private def selfHomEquiv (M : ModuleCat.{u} R) : (ModuleCat.of R R ⟶ M) ≃ M :=
  ModuleCat.homEquiv.trans (LinearMap.ringLmapEquivSelf R ℕ M).toEquiv

private lemma selfHomEquiv_symm_apply (M : ModuleCat.{u} R) (m : M) :
    (selfHomEquiv R M).symm m = ModuleCat.ofHom (LinearMap.toSpanSingleton R M m) := by
  ext
  simp [selfHomEquiv, ModuleCat.homEquiv]

private def coyonedaSelfIsoForget :
    coyoneda.obj (op (ModuleCat.of R R)) ≅ forget (ModuleCat.{u} R) :=
  NatIso.ofComponents (fun M ↦ (selfHomEquiv R M).toIso) fun {_ _} _ ↦ by
    ext
    rfl

private lemma isFinitelyPresentable_self_aux :
    IsFinitelyPresentable.{u} (ModuleCat.of R R) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimits]
  exact ⟨fun J _ _ ↦ preservesColimitsOfShape_of_natIso (coyonedaSelfIsoForget R).symm⟩

private lemma isSeparator_self_aux :
    IsSeparator (ModuleCat.of R R) := by
  rw [isSeparator_iff_faithful_coyoneda_obj]
  exact Functor.Faithful.of_iso (coyonedaSelfIsoForget R).symm

/-- For any associative unital ring `R : Type u` and regular cardinal `κ : Cardinal.{u}`,
`ModuleCat.{u} R` is locally `κ`-presentable. -/
theorem isCardinalLocallyPresentable (κ : Cardinal.{u}) [Fact κ.IsRegular] :
    IsCardinalLocallyPresentable.{u} (ModuleCat.{u} R) κ :=
  IsCardinalLocallyPresentable.of_le (ModuleCat.{u} R) (Fact.out : κ.IsRegular).aleph0_le

/-- For any associative unital ring `R : Type u`, `ModuleCat.{u} R` is locally presentable
relative to universe `u`. -/
theorem isLocallyPresentable : IsLocallyPresentable.{u} (ModuleCat.{u} R) :=
  have _ := isCardinalLocallyPresentable R Cardinal.aleph0.{u}
  ⟨Cardinal.aleph0, inferInstance, inferInstance⟩

end LocalPresentability

section PresentableObjects

variable {R : Type u} [Ring R]

/-- For any index type `I : Type u` with `#I < κ`, the free left `R`-module
`ModuleCat.of R (I →₀ R)` is `κ`-presentable in `ModuleCat.{u} R`. -/
theorem isCardinalPresentable_finsupp {I : Type u} (κ : Cardinal.{u}) [Fact κ.IsRegular]
    (hI : #I < κ) :
    IsCardinalPresentable.{u} (ModuleCat.of R (I →₀ R)) κ := by
  let D : Discrete I ⥤ ModuleCat.{u} R := Discrete.functor fun _ ↦ ModuleCat.of R R
  let c : Cocone D :=
    { pt := ModuleCat.of R (I →₀ R)
      ι := Discrete.natTrans fun i ↦ ModuleCat.ofHom (Finsupp.lsingle i.as) }
  have hc : IsColimit c :=
    { desc := fun s ↦
        ModuleCat.ofHom
          (Finsupp.linearCombination R fun i ↦
            (show ModuleCat.of R R ⟶ s.pt from s.ι.app ⟨i⟩) (1 : R))
      fac := fun s ⟨i⟩ ↦ by
        let leg (j : I) : ModuleCat.of R R ⟶ s.pt := s.ι.app ⟨j⟩
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro (r : R)
        change (Finsupp.linearCombination R fun j ↦ leg j (1 : R)) (Finsupp.single i r) = leg i r
        rw [Finsupp.linearCombination_single, ← map_smul, smul_eq_mul, mul_one]
      uniq := fun s m hm ↦ by
        let leg (j : I) : ModuleCat.of R R ⟶ s.pt := s.ι.app ⟨j⟩
        apply ModuleCat.hom_ext
        apply Finsupp.lhom_ext'
        intro i
        apply LinearMap.ext
        intro (r : R)
        have hm_i : (c.ι.app ⟨i⟩ : ModuleCat.of R R ⟶ c.pt) ≫ m = leg i := hm ⟨i⟩
        have hi : m (Finsupp.single i r) = leg i r :=
          congrArg (fun φ : ModuleCat.of R R ⟶ s.pt ↦ φ r) hm_i
        change m (Finsupp.single i r) =
          (Finsupp.linearCombination R fun j ↦ leg j (1 : R)) (Finsupp.single i r)
        rw [Finsupp.linearCombination_single]
        have h1 : leg i (r • (1 : R)) = r • leg i (1 : R) := map_smul _ r 1
        rw [smul_eq_mul, mul_one] at h1
        rw [hi, ← h1] }
  have hD : ∀ k : Discrete I, IsCardinalPresentable.{u} (D.obj k) κ := fun _ ↦ by
    have : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
    have : IsCardinalPresentable.{u} (ModuleCat.of R R) Cardinal.aleph0.{u} :=
      isFinitelyPresentable_self_aux R
    change IsCardinalPresentable.{u} (ModuleCat.of R R) κ
    exact isCardinalPresentable_of_le (ModuleCat.of R R) (Fact.out : κ.IsRegular).aleph0_le
  have hArr : HasCardinalLT (Arrow (Discrete I)) κ := by
    rwa [hasCardinalLT_arrow_discrete_iff, hasCardinalLT_iff_cardinal_mk_lt]
  exact isCardinalPresentable_of_isColimit c hc κ hArr

private theorem isCardinalPresentable_of_moduleIsCardinalPresentable
    {M : ModuleCat.{u} R} {κ : Cardinal.{u}} [Fact κ.IsRegular]
    (hM : Module.IsCardinalPresentable R M κ) :
    IsCardinalPresentable.{u} M κ := by
  rw [Module.isCardinalPresentable_iff] at hM
  obtain ⟨I, J, hI, hJ, f, g, hf, hker⟩ := hM
  have hI_pres : IsCardinalPresentable.{u} (ModuleCat.of R (I →₀ R)) κ :=
    isCardinalPresentable_finsupp κ hI
  have hJ_pres : IsCardinalPresentable.{u} (ModuleCat.of R (J →₀ R)) κ :=
    isCardinalPresentable_finsupp κ hJ
  have hcomp : ModuleCat.ofHom g ≫ ModuleCat.ofHom f = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hx : g x ∈ LinearMap.ker f := hker ▸ LinearMap.mem_range_self g x
    simpa using hx
  let c : Cofork (ModuleCat.ofHom g) 0 := Cofork.ofπ (ModuleCat.ofHom f) (by simpa using hcomp)
  have hc : IsColimit c := by
    let liftS (s : Cofork (ModuleCat.ofHom g) 0) : M ⟶ s.pt :=
      have hle : LinearMap.ker f ≤ LinearMap.ker s.π.hom := by
        intro x hx
        rw [← hker] at hx
        obtain ⟨y, rfl⟩ := hx
        have hcond : (ModuleCat.ofHom g ≫ s.π) y =
            ((0 : ModuleCat.of R (J →₀ R) ⟶ ModuleCat.of R (I →₀ R)) ≫ s.π) y :=
          congrArg (fun φ : ModuleCat.of R (J →₀ R) ⟶ s.pt ↦ φ y) s.condition
        rw [Limits.zero_comp] at hcond
        exact LinearMap.mem_ker.mpr hcond
      ModuleCat.ofHom
        ((LinearMap.ker f).liftQ s.π.hom hle |>.comp
          (f.quotKerEquivOfSurjective hf).symm.toLinearMap)
    refine Cofork.IsColimit.mk c liftS (fun s ↦ ?_) (fun s m hm ↦ ?_)
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      have hsymm : (f.quotKerEquivOfSurjective hf).symm (f x) = Submodule.Quotient.mk x := by
        apply (f.quotKerEquivOfSurjective hf).injective
        simp
      dsimp [liftS, c]
      rw [hsymm, Submodule.liftQ_apply]
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro m₀
      obtain ⟨x, rfl⟩ := hf m₀
      have hmx := congrArg (fun φ : ModuleCat.of R (I →₀ R) ⟶ s.pt ↦ φ x) hm
      have hsymm : (f.quotKerEquivOfSurjective hf).symm (f x) = Submodule.Quotient.mk x := by
        apply (f.quotKerEquivOfSurjective hf).injective
        simp
      dsimp [liftS]
      rw [hsymm, Submodule.liftQ_apply]
      simpa [c] using hmx
  let D : WalkingParallelPair ⥤ ModuleCat.{u} R := parallelPair (ModuleCat.ofHom g) 0
  have hD : ∀ k : WalkingParallelPair, IsCardinalPresentable.{u} (D.obj k) κ
    | .zero => by change IsCardinalPresentable.{u} (ModuleCat.of R (J →₀ R)) κ; exact hJ_pres
    | .one => by change IsCardinalPresentable.{u} (ModuleCat.of R (I →₀ R)) κ; exact hI_pres
  have hArr : HasCardinalLT (Arrow WalkingParallelPair) κ :=
    hasCardinalLT_of_finite _ κ (Fact.out : κ.IsRegular).aleph0_le
  exact isCardinalPresentable_of_isColimit c hc κ hArr

private theorem isCardinalFiltered_submodules_lt
    (N : Type u) [AddCommGroup N] [Module R N] (L : Submodule R N) (κ : Cardinal.{u})
    [Fact κ.IsRegular] :
    IsCardinalFiltered { S : Submodule R N // S ≤ L ∧ S.spanRank < κ } κ := by
  refine isCardinalFiltered_preorder _ κ fun K s hK ↦ ?_
  let S : Submodule R N := ⨆ k : K, (s k).val
  have hSL : S ≤ L := iSup_le fun k ↦ (s k).property.1
  have hcard : ∀ k : K, #((s k).val.generators) < κ := fun k ↦ by
    rw [Submodule.generators_card]
    exact (s k).property.2
  have hU : #(⋃ k : K, (s k).val.generators) < κ :=
    (Cardinal.card_iUnion_lt_iff_forall_of_isRegular Fact.out hK).mpr hcard
  have hspan : Submodule.span R (⋃ k : K, (s k).val.generators) = S := by
    rw [Submodule.span_iUnion]
    refine iSup_congr fun k ↦ Submodule.span_generators _
  have hrank : S.spanRank < κ := by
    rw [← hspan]
    exact (Submodule.spanRank_span_le_card _).trans_lt hU
  exact ⟨⟨S, hSL, hrank⟩, fun k ↦ le_iSup (fun k ↦ (s k).val) k⟩

private theorem isCardinalGenerated_of_isCardinalPresentable
    {M : ModuleCat.{u} R} {κ : Cardinal.{u}} [Fact κ.IsRegular]
    (hM : IsCardinalPresentable.{u} M κ) :
    Module.IsCardinalGenerated R M κ := by
  let P := { S : Submodule R M // S ≤ (⊤ : Submodule R M) ∧ S.spanRank < κ }
  have _ : IsCardinalFiltered P κ := isCardinalFiltered_submodules_lt M ⊤ κ
  have _ : IsFiltered P := isFiltered_of_isCardinalFiltered P κ
  let D : P ⥤ ModuleCat.{u} R :=
    { obj S := ModuleCat.of R S.val
      map h := ModuleCat.ofHom (Submodule.inclusion (leOfHom h)) }
  let c : Cocone D :=
    { pt := M
      ι :=
        { app S := ModuleCat.ofHom S.val.subtype
          naturality _ _ _ := by
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            intro x
            rfl } }
  have hc : IsColimit c := by
    refine isColimitOfReflects (forget (ModuleCat.{u} R)) ?_
    refine Types.FilteredColimit.isColimitOf' _ _ (fun (m : M) ↦ ?_)
      (fun S (x y : S.val) hxy ↦ ?_)
    · have hrank : (Submodule.span R {m}).spanRank < κ := by
        refine (Submodule.spanRank_span_le_card {m}).trans_lt ?_
        simpa using Cardinal.one_lt_aleph0.trans_le (Fact.out : κ.IsRegular).aleph0_le
      exact ⟨⟨Submodule.span R {m}, le_top, hrank⟩, ⟨m, Submodule.subset_span rfl⟩, rfl⟩
    · exact ⟨S, 𝟙 S, Subtype.ext hxy⟩
  obtain ⟨S₀, r, hr⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hc (𝟙 M)
  have htop : S₀.val = ⊤ := by
    rw [eq_top_iff]
    intro m _
    have hm : (r m : M) = m := congrArg (fun φ : M ⟶ M ↦ φ m) hr
    rw [← hm]
    exact (r m).property
  rw [Module.isCardinalGenerated_iff_spanRank_lt, ← htop]
  exact S₀.property.2

private theorem moduleIsCardinalPresentable_of_isCardinalPresentable
    {M : ModuleCat.{u} R} {κ : Cardinal.{u}} [Fact κ.IsRegular]
    (hM : IsCardinalPresentable.{u} M κ) :
    Module.IsCardinalPresentable R M κ := by
  have hgen : Module.IsCardinalGenerated R M κ :=
    isCardinalGenerated_of_isCardinalPresentable hM
  obtain ⟨I, hI, f, hf⟩ := Module.isCardinalGenerated_iff_exists_surjective_finsupp.mp hgen
  rw [Module.isCardinalPresentable_iff_exists_surjective_finsupp_ker]
  refine ⟨I, hI, f, hf, ?_⟩
  let Q := { L : Submodule R (I →₀ R) // L ≤ LinearMap.ker f ∧ L.spanRank < κ }
  have _ : IsCardinalFiltered Q κ := isCardinalFiltered_submodules_lt (I →₀ R) (LinearMap.ker f) κ
  have _ : IsFiltered Q := isFiltered_of_isCardinalFiltered Q κ
  let E : Q ⥤ ModuleCat.{u} R :=
    { obj L := ModuleCat.of R ((I →₀ R) ⧸ L.val)
      map h := ModuleCat.ofHom (Submodule.factor (leOfHom h))
      map_id L := by
        apply ModuleCat.hom_ext
        apply Submodule.quot_hom_ext
        intro x
        rfl
      map_comp f g := by
        apply ModuleCat.hom_ext
        apply Submodule.quot_hom_ext
        intro x
        rfl }
  let cQ : Cocone E :=
    { pt := M
      ι :=
        { app L := ModuleCat.ofHom (L.val.liftQ f L.property.1)
          naturality _ _ _ := by
            apply ModuleCat.hom_ext
            apply Submodule.quot_hom_ext
            intro x
            rfl } }
  have hcQ : IsColimit cQ := by
    refine isColimitOfReflects (forget (ModuleCat.{u} R)) ?_
    refine Types.FilteredColimit.isColimitOf' _ _ (fun (m : M) ↦ ?_)
      (fun L (a b : (I →₀ R) ⧸ L.val) hab ↦ ?_)
    · obtain ⟨x, rfl⟩ := hf m
      have hbot : (⊥ : Submodule R (I →₀ R)).spanRank < κ := by
        rw [Submodule.spanRank_eq_zero_iff_eq_bot.mpr rfl]
        exact (Fact.out : κ.IsRegular).pos
      exact ⟨⟨⊥, bot_le, hbot⟩, Submodule.Quotient.mk x, rfl⟩
    · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      have hker : x - y ∈ LinearMap.ker f := by
        rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
        exact hab
      let L' : Submodule R (I →₀ R) := L.val ⊔ Submodule.span R {x - y}
      have hL'ker : L' ≤ LinearMap.ker f :=
        sup_le L.property.1 (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hker))
      have hL'rank : L'.spanRank < κ := by
        have h1 : (Submodule.span R {x - y}).spanRank < κ := by
          refine (Submodule.spanRank_span_le_card {x - y}).trans_lt ?_
          simpa using Cardinal.one_lt_aleph0.trans_le (Fact.out : κ.IsRegular).aleph0_le
        exact Submodule.spanRank_sup_le_sum_spanRank.trans_lt
          (Cardinal.add_lt_of_lt (Fact.out : κ.IsRegular).aleph0_le L.property.2 h1)
      refine ⟨⟨L', hL'ker, hL'rank⟩, homOfLE (le_sup_left : L.val ≤ L'), ?_⟩
      change (Submodule.Quotient.mk x : (I →₀ R) ⧸ L') = Submodule.Quotient.mk y
      rw [Submodule.Quotient.eq]
      exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  obtain ⟨L₀, s, hs⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hcQ (𝟙 M)
  have _ : IsCardinalPresentable.{u} (ModuleCat.of R (I →₀ R)) κ :=
    isCardinalPresentable_finsupp κ hI
  have heq : ModuleCat.ofHom L₀.val.mkQ ≫ cQ.ι.app L₀ =
      (ModuleCat.ofHom f ≫ s) ≫ cQ.ι.app L₀ := by
    rw [Category.assoc, hs, Category.comp_id]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  obtain ⟨L₁, φ, hφ⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ hcQ
    (ModuleCat.ofHom L₀.val.mkQ) (ModuleCat.ofHom f ≫ s) heq
  have hker_eq : LinearMap.ker f = L₁.val := by
    refine le_antisymm (fun x hx ↦ ?_) L₁.property.1
    have hfx : f x = 0 := hx
    have hx' := congrArg (fun ψ : ModuleCat.of R (I →₀ R) ⟶ E.obj L₁ ↦ ψ x) hφ
    have hx'' : Submodule.factor (leOfHom φ) (L₀.val.mkQ x) = 0 := by
      simpa [E, hfx] using hx'
    change L₁.val.mkQ x = 0 at hx''
    rw [Submodule.mkQ_apply] at hx''
    exact (Submodule.Quotient.mk_eq_zero L₁.val).mp hx''
  rw [Submodule.isCardinalGenerated_iff_spanRank_lt, hker_eq]
  exact L₁.property.2

/-- An object `M : ModuleCat.{u} R` is `κ`-presentable in `ModuleCat.{u} R` (for a regular
cardinal `κ : Cardinal.{u}`) if and only if `Module.IsCardinalPresentable R M κ`. -/
theorem isCardinalPresentable_iff_moduleIsCardinalPresentable
    (M : ModuleCat.{u} R) (κ : Cardinal.{u}) [Fact κ.IsRegular] :
    IsCardinalPresentable.{u} M κ ↔ Module.IsCardinalPresentable R M κ :=
  ⟨moduleIsCardinalPresentable_of_isCardinalPresentable,
    isCardinalPresentable_of_moduleIsCardinalPresentable⟩

/-- When `#R < κ` for a regular cardinal `κ : Cardinal.{u}`, an object `M : ModuleCat.{u} R` is
`κ`-presentable in `ModuleCat.{u} R` if and only if `Module.IsCardinalGenerated R M κ`. -/
theorem isCardinalPresentable_iff_isCardinalGenerated_of_card_lt
    (M : ModuleCat.{u} R) (κ : Cardinal.{u}) [Fact κ.IsRegular] (hR : #R < κ) :
    IsCardinalPresentable.{u} M κ ↔ Module.IsCardinalGenerated R M κ := by
  rw [isCardinalPresentable_iff_moduleIsCardinalPresentable]
  exact ⟨Module.IsCardinalPresentable.isCardinalGenerated,
    Ring.isCardinalCoherent_of_card_lt Fact.out hR M⟩

/-- When `#R < κ` for a regular cardinal `κ : Cardinal.{u}`, an object `M : ModuleCat.{u} R` is
`κ`-presentable in `ModuleCat.{u} R` if and only if its underlying carrier has cardinality `#M < κ`.
-/
theorem isCardinalPresentable_iff_card_lt
    (M : ModuleCat.{u} R) (κ : Cardinal.{u}) [Fact κ.IsRegular] (hR : #R < κ) :
    IsCardinalPresentable.{u} M κ ↔ #M < κ := by
  rw [isCardinalPresentable_iff_isCardinalGenerated_of_card_lt M κ hR]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨Set.univ, by simpa using h, Submodule.span_univ⟩⟩
  obtain ⟨I, hI, f, hf⟩ := Module.isCardinalGenerated_iff_exists_surjective_finsupp.mp h
  exact (Cardinal.mk_le_of_surjective hf).trans_lt
    (Cardinal.mk_finsupp_lt_of_isRegular Fact.out hI hR)

end PresentableObjects

end ModuleCat

section FlatModules

namespace ModuleCat

variable (R : Type u) [Ring R]

/-- The object property on `ModuleCat.{u} R` of being a flat left `R`-module
(`Module.IsFlat R`). -/
def isFlat : ObjectProperty (ModuleCat.{u} R) :=
  fun M ↦ Module.IsFlat R M

/-- Definitional expansion of `ModuleCat.isFlat`. -/
theorem isFlat_def (M : ModuleCat.{u} R) :
    ModuleCat.isFlat R M = Module.IsFlat R M :=
  rfl

/-- Logical equivalence characterization of `ModuleCat.isFlat`. -/
@[simp, grind =]
theorem isFlat_iff (M : ModuleCat.{u} R) :
    ModuleCat.isFlat R M ↔ Module.IsFlat R M :=
  Iff.rfl

variable {R}

instance instIsClosedUnderIsomorphismsIsFlat :
    (ModuleCat.isFlat R).IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := by
    rw [isFlat_iff, Module.isFlat_iff] at hX ⊢
    intro P _ _ _ f
    obtain ⟨k, g, h, hcomp⟩ := hX (e.inv.hom.comp f)
    refine ⟨k, g, e.hom.hom.comp h, ?_⟩
    ext p
    have hp := LinearMap.congr_fun hcomp p
    simpa [LinearMap.comp_apply] using congrArg e.hom.hom hp

instance instIsClosedUnderColimitsOfShapeIsFlat
    (J : Type u) [SmallCategory J] [IsFiltered J] :
    (ModuleCat.isFlat R).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro X ⟨p⟩
    rw [isFlat_iff, Module.isFlat_iff]
    intro P _ _ _ f
    have _ : IsFinitelyPresentable.{u} (ModuleCat.of R P) :=
      (isFinitelyPresentable_iff_finitePresentation _).mpr inferInstance
    obtain ⟨j, f', hf'⟩ := IsFinitelyPresentable.exists_hom_of_isColimit p.isColimit
      (ModuleCat.ofHom f)
    have hflat_j : Module.IsFlat R (p.diag.obj j) := p.prop_diag_obj j
    rw [Module.isFlat_iff] at hflat_j
    obtain ⟨k, g, h, hcomp⟩ := hflat_j f'.hom
    refine ⟨k, g, (p.ι.app j).hom.comp h, ?_⟩
    ext x
    have hx := LinearMap.congr_fun hcomp x
    have hfx : (p.ι.app j).hom (f'.hom x) = f x :=
      congrArg (fun φ : ModuleCat.of R P ⟶ X ↦ φ x) hf'
    simpa [LinearMap.comp_apply, hx] using hfx.symm

instance instIsClosedUnderCardinalFilteredColimitsIsFlat
    (κ : Cardinal.{u}) [Fact κ.IsRegular] :
    (ModuleCat.isFlat R).IsClosedUnderCardinalFilteredColimits κ where
  isCardinalClosedUnderColimitsOfShape' J _ _ := by
    have := isFiltered_of_isCardinalFiltered J κ
    infer_instance

end ModuleCat

/-- The full subcategory `FlatModuleCat R` of `ModuleCat.{u} R` spanned by flat left `R`-modules
(`Module.IsFlat R`). -/
abbrev FlatModuleCat (R : Type u) [Ring R] :=
  (ModuleCat.isFlat R).FullSubcategory

/-- Construct an object of `FlatModuleCat R` from a left `R`-module `M : ModuleCat.{u} R`
satisfying `Module.IsFlat R M`. -/
abbrev FlatModuleCat.mk {R : Type u} [Ring R] (M : ModuleCat.{u} R) (hM : Module.IsFlat R M) :
    FlatModuleCat R :=
  ⟨M, hM⟩

namespace FlatModuleCat

section RingFlat

open TauCeti

variable (R : Type u) [Ring R] (M : Type u) [AddCommGroup M] [Module R M]

/-- For an arbitrary associative ring `R` and any flat left `R`-module `M` (`Module.IsFlat R M`),
the category `TauCeti.FiniteFreeOver R M` of finite free modules mapping to `M` is filtered. -/
private theorem isFiltered_finiteFreeOver_of_isFlat (hflat : Module.IsFlat R M) :
    IsFiltered (FiniteFreeOver R M) where
  cocone_objs i j := by
    rw [Module.isFlat_iff] at hflat
    obtain ⟨k, a, y, h⟩ := hflat (i.hom.hom.coprod j.hom.hom)
    let z := FiniteFreeOver.mk R M k y
    refine ⟨z,
      FiniteFreeOver.homMk (a.comp (LinearMap.inl R _ _)) ?_,
      FiniteFreeOver.homMk (a.comp (LinearMap.inr R _ _)) ?_, trivial⟩
    · apply LinearMap.ext
      intro x
      simpa [z] using (LinearMap.congr_fun h (x, 0)).symm
    · apply LinearMap.ext
      intro x
      simpa [z] using (LinearMap.congr_fun h (0, x)).symm
  cocone_maps {i j} f g := by
    rw [Module.isFlat_iff] at hflat
    let d : (Fin i.left →₀ R) →ₗ[R] (Fin j.left →₀ R) := f.left.hom.hom - g.left.hom.hom
    have hd : j.hom.hom.comp d = 0 := by
      rw [LinearMap.comp_sub]
      exact sub_eq_zero.mpr (congrArg ModuleCat.Hom.hom
        ((CostructuredArrow.w f).trans (CostructuredArrow.w g).symm))
    have hrange_le : LinearMap.range d ≤ LinearMap.ker j.hom.hom := by
      rintro _ ⟨x, rfl⟩
      exact LinearMap.congr_fun hd x
    let Q := (Fin j.left →₀ R) ⧸ LinearMap.range d
    have _ : Module.FinitePresentation R Q :=
      Module.finitePresentation_of_surjective (LinearMap.range d).mkQ
        (Submodule.mkQ_surjective _) (by
          rw [Submodule.ker_mkQ]
          exact Submodule.fg_range d)
    obtain ⟨k, a₀, y, hy⟩ := hflat ((LinearMap.range d).liftQ j.hom.hom hrange_le)
    let a : (Fin j.left →₀ R) →ₗ[R] (Fin k →₀ R) := a₀.comp (LinearMap.range d).mkQ
    have hya : y.comp a = j.hom.hom := by
      apply LinearMap.ext
      intro x
      simpa [a] using (LinearMap.congr_fun hy (Submodule.Quotient.mk x)).symm
    have had : a.comp d = 0 := by
      apply LinearMap.ext
      intro x
      have hx : (LinearMap.range d).mkQ (d x) = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact LinearMap.mem_range_self d x
      change a₀ ((LinearMap.range d).mkQ (d x)) = 0
      rw [hx, map_zero]
    let z := FiniteFreeOver.mk R M k y
    let t : j ⟶ z := FiniteFreeOver.homMk a hya
    refine ⟨z, t, ?_⟩
    apply CostructuredArrow.hom_ext
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    exact sub_eq_zero.mp (by
      simpa [t, z, d, LinearMap.comp_sub] using had)

/-- Every flat left `R`-module (`Module.IsFlat R M`) over an arbitrary associative ring `R` is
the filtered colimit of the finite free modules mapping to it. -/
private noncomputable def flatModuleFilteredFreeOfIsFlat (hflat : Module.IsFlat R M) :
    (finiteFreeModuleInclusion R).DenseAt (ModuleCat.of R M) := by
  have _ : IsFiltered (FiniteFreeOver R M) := isFiltered_finiteFreeOver_of_isFlat R M hflat
  refine (Functor.denseAtEquiv _ _).symm ?_
  apply isColimitOfReflects (forget (ModuleCat R))
  apply Types.FilteredColimit.isColimitOf'
  · intro (x : M)
    refine ⟨FiniteFreeOver.mk R M 1 (Finsupp.linearCombination R fun _ : Fin 1 ↦ x),
      (Finsupp.single (0 : Fin 1) 1 : Fin 1 →₀ R), ?_⟩
    change x = (FiniteFreeOver.mk R M 1
      (Finsupp.linearCombination R fun _ : Fin 1 ↦ x)).hom (Finsupp.single (0 : Fin 1) 1)
    simp
  · intro i (x : Fin i.left →₀ R) (y : Fin i.left →₀ R) h
    change i.hom x = i.hom y at h
    rw [Module.isFlat_iff] at hflat
    have hzero : i.hom.hom (x - y) = 0 := by
      simpa [map_sub] using sub_eq_zero.mpr h
    have hspan_le : Submodule.span R {x - y} ≤ LinearMap.ker i.hom.hom :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hzero)
    let Q := (Fin i.left →₀ R) ⧸ Submodule.span R {x - y}
    have _ : Module.FinitePresentation R Q :=
      Module.finitePresentation_of_surjective (Submodule.span R {x - y}).mkQ
        (Submodule.mkQ_surjective _) (by
          rw [Submodule.ker_mkQ]
          exact Submodule.fg_span_singleton _)
    obtain ⟨k, a₀, z, hz⟩ := hflat ((Submodule.span R {x - y}).liftQ i.hom.hom hspan_le)
    let a : (Fin i.left →₀ R) →ₗ[R] (Fin k →₀ R) := a₀.comp (Submodule.span R {x - y}).mkQ
    have hza : z.comp a = i.hom.hom := by
      apply LinearMap.ext
      intro v
      simpa [a] using (LinearMap.congr_fun hz (Submodule.Quotient.mk v)).symm
    have hxy : a (x - y) = 0 := by
      have hmk : (Submodule.span R {x - y}).mkQ (x - y) = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact Submodule.subset_span (Set.mem_singleton _)
      simp [a, hmk]
    let j := FiniteFreeOver.mk R M k z
    let φ : i ⟶ j := FiniteFreeOver.homMk a hza
    refine ⟨j, φ, ?_⟩
    change φ.left.hom.hom x = φ.left.hom.hom y
    rw [FiniteFreeOver.homMk_left_hom_hom]
    exact sub_eq_zero.mp (by simpa [map_sub] using hxy)

end RingFlat

attribute [local instance] Cardinal.fact_isRegular_aleph0

variable (R : Type u) [Ring R]

private def finiteFreeGen : ObjectProperty (FlatModuleCat R) :=
  ObjectProperty.ofObj fun n : ℕ ↦
    (⟨ModuleCat.of R (Fin n →₀ R), Module.Free.isFlat⟩ : FlatModuleCat R)

private theorem isCardinalFilteredGenerator_finiteFreeGen :
    (finiteFreeGen R).IsCardinalFilteredGenerator Cardinal.aleph0.{u} := by
  refine ⟨fun X hX ↦ ?_, fun F ↦ ?_⟩
  · rcases hX with ⟨n⟩
    have _ : IsCardinalPresentable.{u} (ModuleCat.of R (Fin n →₀ R)) Cardinal.aleph0.{u} :=
      (ModuleCat.isFinitelyPresentable_iff_finitePresentation _).mpr inferInstance
    exact ObjectProperty.isCardinalPresentable_of_isClosedUnderCardinalFilteredColimits
      Cardinal.aleph0.{u} ⟨ModuleCat.of R (Fin n →₀ R), Module.Free.isFlat⟩
  · have _ : IsFiltered (TauCeti.FiniteFreeOver R F.obj) :=
      isFiltered_finiteFreeOver_of_isFlat R F.obj F.property
    have _ : IsCardinalFiltered (TauCeti.FiniteFreeOver R F.obj) Cardinal.aleph0.{u} :=
      (isCardinalFiltered_aleph0_iff (TauCeti.FiniteFreeOver R F.obj)).mpr inferInstance
    let liftIncl : TauCeti.FiniteFreeModuleCat R ⥤ FlatModuleCat R :=
      (ModuleCat.isFlat R).lift (TauCeti.finiteFreeModuleInclusion R)
        fun _ ↦ Module.Free.isFlat
    let diag : TauCeti.FiniteFreeOver R F.obj ⥤ FlatModuleCat R :=
      CostructuredArrow.proj _ _ ⋙ liftIncl
    let cF : Cocone diag :=
      { pt := F
        ι :=
          { app j := ObjectProperty.homMk j.hom
            naturality j₁ j₂ φ := by
              apply ObjectProperty.hom_ext
              exact CostructuredArrow.w φ } }
    have hd := flatModuleFilteredFreeOfIsFlat R F.obj F.property
    have hc_map : IsColimit ((ModuleCat.isFlat R).ι.mapCocone cF) := by
      refine IsColimit.ofIsoColimit hd (Cocone.ext (Iso.refl F.obj) fun j ↦ ?_)
      simp [cF]
    have hcF : IsColimit cF := isColimitOfReflects (ModuleCat.isFlat R).ι hc_map
    exact ⟨TauCeti.FiniteFreeOver R F.obj, inferInstance, inferInstance,
      ⟨⟨⟨diag, cF.ι, hcF⟩, fun j ↦ ⟨j.left⟩⟩⟩⟩

/-- For any associative ring `R : Type u`, the category `FlatModuleCat R` of flat left `R`-modules
is finitely accessible. -/
instance instIsFinitelyAccessibleCategory :
    IsFinitelyAccessibleCategory.{u} (FlatModuleCat R) :=
  have _ : ObjectProperty.Small.{u} (finiteFreeGen R) := by
    dsimp [finiteFreeGen]
    infer_instance
  { exists_generator :=
      ⟨finiteFreeGen R, inferInstance, isCardinalFilteredGenerator_finiteFreeGen R⟩ }

/-- For any associative ring `R : Type u` and any regular cardinal `κ : Cardinal.{u}`, the category
`FlatModuleCat R` of flat left `R`-modules is `κ`-accessible. -/
instance instIsCardinalAccessibleCategory
    (κ : Cardinal.{u}) [Fact κ.IsRegular] :
    IsCardinalAccessibleCategory.{u} (FlatModuleCat R) κ := by
  rcases eq_or_lt_of_le (Fact.out : κ.IsRegular).aleph0_le with rfl | hκ
  · exact instIsFinitelyAccessibleCategory R
  · exact (Cardinal.SharplyLT.aleph0_of_lt hκ).isCardinalAccessibleCategory (FlatModuleCat R)

/-- For any associative ring `R : Type u`, the category `FlatModuleCat R` of flat left `R`-modules
is accessible relative to universe `u`. -/
instance instIsAccessibleCategory :
    IsAccessibleCategory.{u} (FlatModuleCat R) where
  exists_cardinal := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩

variable {R}

private theorem isCardinalPresentable_obj_of_aleph0
    (F : FlatModuleCat R)
    (hF : IsFinitelyPresentable.{u} F) :
    IsFinitelyPresentable.{u} F.obj := by
  have hmem : (isCardinalPresentable (FlatModuleCat R) Cardinal.aleph0.{u}) F := hF
  rw [(isCardinalFilteredGenerator_finiteFreeGen R).isPresentable_eq_retractClosure] at hmem
  obtain ⟨Y, ⟨n⟩, ⟨r⟩⟩ := hmem
  have : IsCardinalPresentable.{u}
      ((ModuleCat.isFlat R).ι.obj ⟨ModuleCat.of R (Fin n →₀ R), Module.Free.isFlat⟩)
      Cardinal.aleph0.{u} :=
    (ModuleCat.isFinitelyPresentable_iff_finitePresentation
      (ModuleCat.of R (Fin n →₀ R))).mpr inferInstance
  exact (r.map (ModuleCat.isFlat R).ι).isCardinalPresentable Cardinal.aleph0.{u}

/-- An object `F : FlatModuleCat R` is `κ`-presentable in `FlatModuleCat R` (for a regular cardinal
`κ : Cardinal.{u}`) if and only if its underlying left `R`-module `F.obj` is `κ`-presentable in
`ModuleCat.{u} R`. -/
@[grind =]
theorem isCardinalPresentable_iff (F : FlatModuleCat R) (κ : Cardinal.{u}) [Fact κ.IsRegular] :
    IsCardinalPresentable.{u} F κ ↔ IsCardinalPresentable.{u} F.obj κ := by
  refine ⟨fun hF ↦ ?_, fun hF ↦ ?_⟩
  · rcases eq_or_lt_of_le (Fact.out : κ.IsRegular).aleph0_le with rfl | hκ
    · exact isCardinalPresentable_obj_of_aleph0 F hF
    · have hsharply : Cardinal.SharplyLT Cardinal.aleph0.{u} κ :=
        Cardinal.SharplyLT.aleph0_of_lt hκ
      obtain ⟨Y, r, J, _, _, hJ, ⟨p⟩⟩ := hsharply.exists_retract_of_isCardinalPresentable F
      have _ : IsFiltered J := isFiltered_of_isCardinalFiltered J Cardinal.aleph0.{u}
      have _ : PreservesColimitsOfShape J (ModuleCat.isFlat R).ι :=
        (ModuleCat.isFlat R).ι.preservesColimitsOfShape_of_isCardinalAccessible
          Cardinal.aleph0.{u} J
      have hdiag : ∀ j : J,
          IsCardinalPresentable.{u} ((p.diag ⋙ (ModuleCat.isFlat R).ι).obj j) κ := fun j ↦ by
        have h0 : IsFinitelyPresentable.{u} (p.diag.obj j) := p.prop_diag_obj j
        have _ : IsCardinalPresentable.{u} (p.diag.obj j).obj Cardinal.aleph0.{u} :=
          isCardinalPresentable_obj_of_aleph0 (p.diag.obj j) h0
        change IsCardinalPresentable.{u} (p.diag.obj j).obj κ
        exact isCardinalPresentable_of_le (p.diag.obj j).obj (Fact.out : κ.IsRegular).aleph0_le
      have hArr : HasCardinalLT (Arrow J) κ :=
        (hasCardinalLT_arrow_iff_of_isThin J κ (Fact.out : κ.IsRegular).aleph0_le).mpr hJ
      have hY : IsCardinalPresentable.{u} ((ModuleCat.isFlat R).ι.obj Y) κ :=
        isCardinalPresentable_of_isColimit _
          (isColimitOfPreserves (ModuleCat.isFlat R).ι p.isColimit) κ hArr
      exact (r.map (ModuleCat.isFlat R).ι).isCardinalPresentable κ
  · exact ObjectProperty.isCardinalPresentable_of_isClosedUnderCardinalFilteredColimits κ F

/-- An object `F : FlatModuleCat R` is `κ`-presentable in `FlatModuleCat R` (for a regular cardinal
`κ : Cardinal.{u}`) if and only if `Module.IsCardinalPresentable R F.obj κ`. -/
theorem isCardinalPresentable_iff_moduleIsCardinalPresentable
    (F : FlatModuleCat R) (κ : Cardinal.{u}) [Fact κ.IsRegular] :
    IsCardinalPresentable.{u} F κ ↔ Module.IsCardinalPresentable R F.obj κ := by
  rw [isCardinalPresentable_iff, ModuleCat.isCardinalPresentable_iff_moduleIsCardinalPresentable]

/-- An object `F : FlatModuleCat R` is finitely presentable in `FlatModuleCat R` if and only if
`Module.FinitePresentation R F.obj`. -/
theorem isFinitelyPresentable_iff_finitePresentation (F : FlatModuleCat R) :
    IsFinitelyPresentable.{u} F ↔ Module.FinitePresentation R F.obj := by
  change IsCardinalPresentable.{u} F Cardinal.aleph0.{u} ↔ Module.FinitePresentation R F.obj
  rw [isCardinalPresentable_iff]
  change IsFinitelyPresentable.{u} F.obj ↔ Module.FinitePresentation R F.obj
  rw [ModuleCat.isFinitelyPresentable_iff_finitePresentation]

/-- An object `F : FlatModuleCat R` is finitely presentable in `FlatModuleCat R` if and only if
`F.obj` is a finitely generated projective left `R`-module. -/
theorem isFinitelyPresentable_iff_finite_projective (F : FlatModuleCat R) :
    IsFinitelyPresentable.{u} F ↔ Module.Finite R F.obj ∧ Module.Projective R F.obj := by
  refine ⟨fun hF ↦ ?_, fun ⟨hfin, hproj⟩ ↦ ?_⟩
  · have hmem : (isCardinalPresentable (FlatModuleCat R) Cardinal.aleph0.{u}) F := hF
    rw [(isCardinalFilteredGenerator_finiteFreeGen R).isPresentable_eq_retractClosure] at hmem
    obtain ⟨_, ⟨n⟩, ⟨r⟩⟩ := hmem
    let hr : Retract F.obj (ModuleCat.of R (Fin n →₀ R)) := r.map (ModuleCat.isFlat R).ι
    have hepi : Epi hr.r := inferInstance
    refine ⟨Module.Finite.of_surjective hr.r.hom ((ModuleCat.epi_iff_surjective hr.r).mp hepi),
      Module.Projective.of_split hr.i.hom hr.r.hom ?_⟩
    exact ModuleCat.hom_ext_iff.mp hr.retract
  · rw [isFinitelyPresentable_iff_finitePresentation]
    exact Module.finitePresentation_of_projective R F.obj

/-- When `#R < κ` for a regular cardinal `κ : Cardinal.{u}`, an object `F : FlatModuleCat R` is
`κ`-presentable in `FlatModuleCat R` if and only if `#F.obj < κ`. -/
theorem isCardinalPresentable_iff_card_lt
    (F : FlatModuleCat R) (κ : Cardinal.{u}) [Fact κ.IsRegular] (hR : #R < κ) :
    IsCardinalPresentable.{u} F κ ↔ #F.obj < κ := by
  rw [isCardinalPresentable_iff, ModuleCat.isCardinalPresentable_iff_card_lt F.obj κ hR]

end FlatModuleCat

end FlatModules

namespace ModuleCat

section ArrowsAndEpimorphisms

variable (S : Type u) [Ring S]

/-- For any associative unital ring `S : Type u` and regular cardinal `κ : Cardinal.{u}`, the
arrow category `Arrow (ModuleCat.{u} S)` is locally `κ`-presentable. -/
theorem Arrow.isCardinalLocallyPresentable (κ : Cardinal.{u}) [Fact κ.IsRegular] :
    IsCardinalLocallyPresentable.{u} (Arrow (ModuleCat.{u} S)) κ :=
  have _ := ModuleCat.isCardinalLocallyPresentable S κ
  {}

/-- For any associative unital ring `S : Type u`, `Arrow (ModuleCat.{u} S)` is locally finitely
presentable. -/
theorem Arrow.isLocallyFinitelyPresentable :
    IsLocallyFinitelyPresentable.{u} (Arrow (ModuleCat.{u} S)) :=
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  have _ := Arrow.isCardinalLocallyPresentable S Cardinal.aleph0.{u}
  inferInstance

/-- For any associative unital ring `S : Type u`, `Arrow (ModuleCat.{u} S)` is locally presentable
relative to universe `u`. -/
theorem Arrow.isLocallyPresentable :
    IsLocallyPresentable.{u} (Arrow (ModuleCat.{u} S)) :=
  have _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  have _ := Arrow.isCardinalLocallyPresentable S Cardinal.aleph0.{u}
  ⟨Cardinal.aleph0, inferInstance, inferInstance⟩

variable {S}

/-- An arrow `f : Arrow (ModuleCat.{u} S)` is `κ`-presentable (for a regular cardinal
`κ : Cardinal.{u}`) if and only if both its domain `f.left` and codomain `f.right` are
`κ`-presentable in `ModuleCat.{u} S`. -/
theorem Arrow.isCardinalPresentable_iff (f : Arrow (ModuleCat.{u} S))
    (κ : Cardinal.{u}) [Fact κ.IsRegular] :
    IsCardinalPresentable.{u} f κ ↔
      IsCardinalPresentable.{u} f.left κ ∧ IsCardinalPresentable.{u} f.right κ := by
  have _ := ModuleCat.isCardinalLocallyPresentable S κ
  exact Comma.isCardinalPresentable_iff κ f

/-- An arrow `f : Arrow (ModuleCat.{u} S)` is `κ`-presentable (for a regular cardinal
`κ : Cardinal.{u}`) if and only if both `f.left` and `f.right` satisfy
`Module.IsCardinalPresentable S _ κ`. -/
theorem Arrow.isCardinalPresentable_iff_moduleIsCardinalPresentable
    (f : Arrow (ModuleCat.{u} S)) (κ : Cardinal.{u}) [Fact κ.IsRegular] :
    IsCardinalPresentable.{u} f κ ↔
      Module.IsCardinalPresentable S f.left κ ∧ Module.IsCardinalPresentable S f.right κ := by
  rw [Arrow.isCardinalPresentable_iff,
    ModuleCat.isCardinalPresentable_iff_moduleIsCardinalPresentable f.left,
    ModuleCat.isCardinalPresentable_iff_moduleIsCardinalPresentable f.right]

/-- An arrow `f : Arrow (ModuleCat.{u} S)` is finitely presentable if and only if both `f.left` and
`f.right` are finitely presented left `S`-modules. -/
theorem Arrow.isFinitelyPresentable_iff_finitePresentation (f : Arrow (ModuleCat.{u} S)) :
    IsFinitelyPresentable.{u} f ↔
      Module.FinitePresentation S f.left ∧ Module.FinitePresentation S f.right := by
  have : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  change IsCardinalPresentable.{u} f Cardinal.aleph0.{u} ↔
    Module.FinitePresentation S f.left ∧ Module.FinitePresentation S f.right
  rw [Arrow.isCardinalPresentable_iff]
  change IsFinitelyPresentable.{u} f.left ∧ IsFinitelyPresentable.{u} f.right ↔
    Module.FinitePresentation S f.left ∧ Module.FinitePresentation S f.right
  rw [ModuleCat.isFinitelyPresentable_iff_finitePresentation f.left,
    ModuleCat.isFinitelyPresentable_iff_finitePresentation f.right]

/-- When `#S < κ` for a regular cardinal `κ : Cardinal.{u}`, an arrow `f : Arrow (ModuleCat.{u} S)`
is `κ`-presentable in `Arrow (ModuleCat.{u} S)` if and only if `#f.left < κ` and `#f.right < κ`.
-/
theorem Arrow.isCardinalPresentable_iff_card_lt (f : Arrow (ModuleCat.{u} S))
    (κ : Cardinal.{u}) [Fact κ.IsRegular] (hS : #S < κ) :
    IsCardinalPresentable.{u} f κ ↔ #f.left < κ ∧ #f.right < κ := by
  rw [Arrow.isCardinalPresentable_iff, ModuleCat.isCardinalPresentable_iff_card_lt f.left κ hS,
    ModuleCat.isCardinalPresentable_iff_card_lt f.right κ hS]

variable (S)

/-- The object property on `Arrow (ModuleCat.{u} S)` selecting epimorphisms in `ModuleCat.{u} S`.
-/
def epiArrowProperty : ObjectProperty (Arrow (ModuleCat.{u} S)) :=
  fun f ↦ Epi f.hom

/-- Definitional expansion of `ModuleCat.epiArrowProperty`. -/
theorem epiArrowProperty_def (f : Arrow (ModuleCat.{u} S)) :
    ModuleCat.epiArrowProperty S f = Epi f.hom :=
  rfl

/-- Logical equivalence characterization of `ModuleCat.epiArrowProperty`. -/
@[simp, grind =]
theorem epiArrowProperty_iff (f : Arrow (ModuleCat.{u} S)) :
    ModuleCat.epiArrowProperty S f ↔ Epi f.hom :=
  Iff.rfl

/-- An arrow in `ModuleCat.{u} S` satisfies `ModuleCat.epiArrowProperty S` if and only if its
underlying linear map is surjective. -/
theorem epiArrowProperty_iff_surjective (f : Arrow (ModuleCat.{u} S)) :
    ModuleCat.epiArrowProperty S f ↔ Function.Surjective f.hom :=
  ModuleCat.epi_iff_surjective f.hom

variable {S}

instance instIsClosedUnderIsomorphismsEpiArrowProperty :
    (ModuleCat.epiArrowProperty S).IsClosedUnderIsomorphisms where
  of_iso {f g} e hf := by
    rw [epiArrowProperty_iff] at hf ⊢
    have hcomp : g.hom = inv e.hom.left ≫ f.hom ≫ e.hom.right := by
      have hw : e.hom.left ≫ g.hom = f.hom ≫ e.hom.right := e.hom.w
      rw [← hw, IsIso.inv_hom_id_assoc]
    rw [hcomp]
    infer_instance

instance instIsClosedUnderColimitsOfShapeEpiArrowProperty
    {J : Type u'} [Category.{v'} J] [HasColimitsOfShape J (ModuleCat.{u} S)] :
    (ModuleCat.epiArrowProperty S).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro f ⟨p⟩
    rw [epiArrowProperty_iff]
    have hcR : IsColimit (Arrow.rightFunc.mapCocone p.cocone) :=
      isColimitOfPreserves Arrow.rightFunc p.isColimit
    refine ⟨fun {Z} g₁ g₂ hg ↦ hcR.hom_ext fun j ↦ ?_⟩
    have hj : Epi (p.diag.obj j).hom := p.prop_diag_obj j
    rw [← cancel_epi (p.diag.obj j).hom]
    have hw : (p.diag.obj j).hom ≫ (p.ι.app j).right = (p.ι.app j).left ≫ f.hom :=
      (p.ι.app j).w.symm
    dsimp [Arrow.rightFunc]
    rw [reassoc_of% hw, hg, reassoc_of% hw]

instance instIsClosedUnderCardinalFilteredColimitsEpiArrowProperty
    (κ : Cardinal.{u}) [Fact κ.IsRegular] :
    (ModuleCat.epiArrowProperty S).IsClosedUnderCardinalFilteredColimits κ where
  isCardinalClosedUnderColimitsOfShape' _ _ _ :=
    have _ := ModuleCat.isCardinalLocallyPresentable S κ
    inferInstance

variable (S)

/-- The full subcategory `ModuleCat.EpiArrow S` of `Arrow (ModuleCat.{u} S)` whose objects are
epimorphisms in `ModuleCat.{u} S`. -/
abbrev EpiArrow :=
  (ModuleCat.epiArrowProperty S).FullSubcategory

variable {S}

/-- Construct an object of `ModuleCat.EpiArrow S` from an epimorphism `f : M ⟶ N` in
`ModuleCat.{u} S`. -/
abbrev EpiArrow.mk {M N : ModuleCat.{u} S} (f : M ⟶ N) [hf : Epi f] : EpiArrow S :=
  ⟨Arrow.mk f, hf⟩

variable (S)

instance EpiArrow.instHasColimitsOfSize : HasColimitsOfSize.{u, u} (EpiArrow S) where
  has_colimits_of_shape _ _ :=
    have _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
    have _ := ModuleCat.isCardinalLocallyPresentable S Cardinal.aleph0.{u}
    have _ := Arrow.isCardinalLocallyPresentable S Cardinal.aleph0.{u}
    inferInstance

private abbrev epiArrowGen1 : EpiArrow S :=
  ⟨Arrow.mk (𝟙 (ModuleCat.of S S)), (inferInstance : Epi (𝟙 (ModuleCat.of S S)))⟩

private abbrev epiArrowGen2 : EpiArrow S :=
  have h0 : Epi (0 : ModuleCat.of S S ⟶ ModuleCat.of S PUnit.{u + 1}) :=
    (ModuleCat.epi_iff_surjective _).mpr fun _ ↦ ⟨0, Subsingleton.elim _ _⟩
  ⟨Arrow.mk (0 : ModuleCat.of S S ⟶ ModuleCat.of S PUnit.{u + 1}), h0⟩

private def epiArrowGenProp : ObjectProperty (EpiArrow S) :=
  ObjectProperty.pair (epiArrowGen1 S) (epiArrowGen2 S)

private instance instSmallEpiArrowGenProp :
    ObjectProperty.Small.{u} (epiArrowGenProp S) := by
  refine small_of_surjective (f := fun b : Bool ↦ cond b
    ⟨epiArrowGen1 S, (ObjectProperty.pair_iff _ _ _).mpr (Or.inl rfl)⟩
    ⟨epiArrowGen2 S, (ObjectProperty.pair_iff _ _ _).mpr (Or.inr rfl)⟩) ?_
  rintro ⟨x, hx⟩
  rw [epiArrowGenProp, ObjectProperty.pair_iff] at hx
  rcases hx with rfl | rfl
  · exact ⟨true, rfl⟩
  · exact ⟨false, rfl⟩

private lemma epi_hom_left_of_mono_epiArrow {f g : EpiArrow S} (i : f ⟶ g) [Mono i] :
    Mono i.hom.left := by
  refine ⟨fun {K} k₁ k₂ hk ↦ ?_⟩
  let w : EpiArrow S := ⟨Arrow.mk (𝟙 K), (inferInstance : Epi (𝟙 K))⟩
  let u₁ : w ⟶ f := ObjectProperty.homMk (Arrow.homMk k₁ (k₁ ≫ f.obj.hom) rfl)
  let u₂ : w ⟶ f := ObjectProperty.homMk (Arrow.homMk k₂ (k₂ ≫ f.obj.hom) rfl)
  have hui : u₁ ≫ i = u₂ ≫ i := by
    apply ObjectProperty.hom_ext
    apply Arrow.hom_ext
    · exact hk
    · change (k₁ ≫ f.obj.hom) ≫ i.hom.right = (k₂ ≫ f.obj.hom) ≫ i.hom.right
      rw [Category.assoc, Category.assoc, ← i.hom.w, reassoc_of% hk]
  have hu : u₁ = u₂ := (cancel_mono i).mp hui
  exact congrArg (fun φ : w ⟶ f ↦ φ.hom.left) hu

private lemma isStrongGenerator_epiArrowGenProp :
    (epiArrowGenProp S).IsStrongGenerator := by
  rw [ObjectProperty.isStrongGenerator_iff]
  refine ⟨fun f g a b h ↦ ?_, fun f g i _ hi ↦ ?_⟩
  · have hleft : a.hom.left = b.hom.left := by
      refine (isSeparator_self_aux S) _ _ fun G hG k ↦ ?_
      obtain rfl := (ObjectProperty.singleton_iff _ _).mp hG
      let k' : (epiArrowGen1 S).obj.left ⟶ f.obj.left := k
      let hk : epiArrowGen1 S ⟶ f :=
        ObjectProperty.homMk (Arrow.homMk k' (k' ≫ f.obj.hom) rfl)
      have heq := h (epiArrowGen1 S) (ObjectProperty.pair_iff _ _ _ |>.mpr (Or.inl rfl)) hk
      exact congrArg (fun φ : epiArrowGen1 S ⟶ g ↦ φ.hom.left) heq
    have hright : a.hom.right = b.hom.right := by
      have hf : Epi f.obj.hom := f.property
      rw [← cancel_epi f.obj.hom, ← a.hom.w, ← b.hom.w, hleft]
    apply ObjectProperty.hom_ext
    exact Arrow.hom_ext a.hom b.hom hleft hright
  · have hmonoL : Mono i.hom.left := epi_hom_left_of_mono_epiArrow S i
    have hepiL : Epi i.hom.left := by
      rw [ModuleCat.epi_iff_surjective]
      intro y
      let φL : (epiArrowGen1 S).obj.left ⟶ g.obj.left := (selfHomEquiv S g.obj.left).symm y
      let φ : epiArrowGen1 S ⟶ g :=
        ObjectProperty.homMk (Arrow.homMk φL (φL ≫ g.obj.hom) rfl)
      obtain ⟨ψ, hψ⟩ := hi (epiArrowGen1 S) (ObjectProperty.pair_iff _ _ _ |>.mpr (Or.inl rfl)) φ
      let ψL : ModuleCat.of S S ⟶ f.obj.left := ψ.hom.left
      refine ⟨ψL (1 : S), ?_⟩
      have hψ' : (ψ.hom.left : ModuleCat.of S S ⟶ f.obj.left) ≫ i.hom.left = φL :=
        congrArg (fun α : epiArrowGen1 S ⟶ g ↦ α.hom.left) hψ
      have h1 := congrArg (fun α : ModuleCat.of S S ⟶ g.obj.left ↦ α (1 : S)) hψ'
      simpa [φL, ψL, selfHomEquiv_symm_apply] using h1
    have _ : IsIso i.hom.left := isIso_of_mono_of_epi i.hom.left
    have hmonoR : Mono i.hom.right := by
      rw [ModuleCat.mono_iff_injective]
      intro y₁ y₂ hy
      suffices ∀ y : f.obj.right, i.hom.right y = 0 → y = 0 by
        have hsub : i.hom.right (y₁ - y₂) = 0 := by
          rw [map_sub, hy, sub_self]
        exact sub_eq_zero.mp (this (y₁ - y₂) hsub)
      intro y hy0
      obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective f.obj.hom).mp f.property y
      have hgx : g.obj.hom (i.hom.left x) = 0 := by
        have hx := congrArg (fun α : f.obj.left ⟶ g.obj.right ↦ α x) i.hom.w
        dsimp at hx
        rw [hx, hy0]
      let φL : (epiArrowGen2 S).obj.left ⟶ g.obj.left :=
        (selfHomEquiv S g.obj.left).symm (i.hom.left x)
      let φR : (epiArrowGen2 S).obj.right ⟶ g.obj.right := 0
      let φ : epiArrowGen2 S ⟶ g :=
        ObjectProperty.homMk
          (Arrow.homMk φL φR (by
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            intro (s : S)
            change g.obj.hom (((selfHomEquiv S g.obj.left).symm (i.hom.left x)) s) = 0
            rw [selfHomEquiv_symm_apply]
            change g.obj.hom (s • i.hom.left x) = 0
            rw [map_smul, hgx, smul_zero]))
      obtain ⟨ψ, hψ⟩ := hi (epiArrowGen2 S) (ObjectProperty.pair_iff _ _ _ |>.mpr (Or.inr rfl)) φ
      let ψL : ModuleCat.of S S ⟶ f.obj.left := ψ.hom.left
      have hψ' : (ψ.hom.left : ModuleCat.of S S ⟶ f.obj.left) ≫ i.hom.left = φL :=
        congrArg (fun α : epiArrowGen2 S ⟶ g ↦ α.hom.left) hψ
      have h1 := congrArg (fun α : ModuleCat.of S S ⟶ g.obj.left ↦ α (1 : S)) hψ'
      have hinjL : Function.Injective i.hom.left :=
        (ModuleCat.mono_iff_injective i.hom.left).mp hmonoL
      have hx1 : ψL (1 : S) = x := by
        apply hinjL
        simpa [φL, ψL, selfHomEquiv_symm_apply] using h1
      have hw : f.obj.hom (ψL (1 : S)) = 0 := by
        have hw0 := congrArg (fun α : ModuleCat.of S S ⟶ f.obj.right ↦ α (1 : S)) ψ.hom.w
        change f.obj.hom (ψL (1 : S)) =
          ((0 : ModuleCat.of S S ⟶ ModuleCat.of S PUnit.{u + 1}) ≫ ψ.hom.right) (1 : S) at hw0
        simpa using hw0
      rwa [hx1] at hw
    have hepiR : Epi i.hom.right := by
      have hf : Epi f.obj.hom := f.property
      have hg : Epi g.obj.hom := g.property
      have hcomp : Epi (f.obj.hom ≫ i.hom.right) := by
        rw [← i.hom.w]
        infer_instance
      exact epi_of_epi f.obj.hom i.hom.right
    have _ : IsIso i.hom.right := isIso_of_mono_of_epi i.hom.right
    have _ : IsIso i.hom := by
      refine ⟨⟨Arrow.homMk (inv i.hom.left) (inv i.hom.right) ?_, ?_, ?_⟩⟩
      · rw [IsIso.inv_comp_eq, ← Category.assoc, i.hom.w, Category.assoc,
          IsIso.hom_inv_id, Category.comp_id]
      · ext <;> simp
      · ext <;> simp
    exact (ObjectProperty.isIso_hom_iff i).mp inferInstance

private lemma epiArrowGenProp_le_isCardinalPresentable
    (κ : Cardinal.{u}) [Fact κ.IsRegular] :
    epiArrowGenProp S ≤ isCardinalPresentable (EpiArrow S) κ := by
  have _ := Arrow.isCardinalLocallyPresentable S κ
  intro g hg
  rw [epiArrowGenProp, ObjectProperty.pair_iff] at hg
  rcases hg with rfl | rfl
  · have h1 : IsCardinalPresentable.{u} (epiArrowGen1 S).obj κ := by
      rw [Arrow.isCardinalPresentable_iff_moduleIsCardinalPresentable]
      dsimp [epiArrowGen1]
      exact ⟨Module.isCardinalPresentable_self ((Fact.out : κ.IsRegular).nat_lt 1),
        Module.isCardinalPresentable_self ((Fact.out : κ.IsRegular).nat_lt 1)⟩
    exact ObjectProperty.isCardinalPresentable_of_isClosedUnderCardinalFilteredColimits κ _
  · have h2 : IsCardinalPresentable.{u} (epiArrowGen2 S).obj κ := by
      rw [Arrow.isCardinalPresentable_iff_moduleIsCardinalPresentable]
      dsimp [epiArrowGen2]
      exact ⟨Module.isCardinalPresentable_self ((Fact.out : κ.IsRegular).nat_lt 1),
        Module.isCardinalPresentable_of_subsingleton (Fact.out : κ.IsRegular).pos⟩
    exact ObjectProperty.isCardinalPresentable_of_isClosedUnderCardinalFilteredColimits κ _

/-- For any associative unital ring `S : Type u` and regular cardinal `κ : Cardinal.{u}`, the full
subcategory `ModuleCat.EpiArrow S` of epimorphisms in `ModuleCat.{u} S` is locally `κ`-presentable.
-/
instance EpiArrow.instIsCardinalLocallyPresentable
    (κ : Cardinal.{u}) [Fact κ.IsRegular] :
    IsCardinalLocallyPresentable.{u} (EpiArrow S) κ := by
  have _ := Arrow.isCardinalLocallyPresentable S κ
  rw [IsCardinalLocallyPresentable.iff_exists_isStrongGenerator]
  exact ⟨epiArrowGenProp S, inferInstance, isStrongGenerator_epiArrowGenProp S,
    epiArrowGenProp_le_isCardinalPresentable S κ⟩

/-- For any associative unital ring `S : Type u`, `ModuleCat.EpiArrow S` is locally finitely
presentable. -/
instance EpiArrow.instIsLocallyFinitelyPresentable :
    IsLocallyFinitelyPresentable.{u} (EpiArrow S) :=
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  inferInstance

/-- For any associative unital ring `S : Type u`, `ModuleCat.EpiArrow S` is locally presentable
relative to universe `u`. -/
instance EpiArrow.instIsLocallyPresentable :
    IsLocallyPresentable.{u} (EpiArrow S) where
  exists_cardinal :=
    let _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
    ⟨Cardinal.aleph0, inferInstance, inferInstance⟩

variable {S}

/-- An epimorphism `f : ModuleCat.EpiArrow S` is `κ`-presentable in `ModuleCat.EpiArrow S`
(for a regular cardinal `κ : Cardinal.{u}`) if and only if its underlying arrow `f.obj` is
`κ`-presentable in `Arrow (ModuleCat.{u} S)`. -/
@[grind =]
theorem EpiArrow.isCardinalPresentable_iff_obj (f : EpiArrow S)
    (κ : Cardinal.{u}) [Fact κ.IsRegular] :
    IsCardinalPresentable.{u} f κ ↔ IsCardinalPresentable.{u} f.obj κ := by
  have _ := Arrow.isCardinalLocallyPresentable S κ
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · have hcolim : isCardinalPresentable (EpiArrow S) κ =
        (epiArrowGenProp S).colimitsCardinalClosure κ :=
      IsStrongGenerator.colimitsCardinalClosure_eq_isCardinalPresentable
        (isStrongGenerator_epiArrowGenProp S) (epiArrowGenProp_le_isCardinalPresentable S κ)
    let Q : ObjectProperty (EpiArrow S) :=
      (isCardinalPresentable (Arrow (ModuleCat.{u} S)) κ).inverseImage
        (ModuleCat.epiArrowProperty S).ι
    have _ : Q.IsClosedUnderIsomorphisms := inferInstance
    have hPQ : epiArrowGenProp S ≤ Q := by
      intro g hg
      rw [epiArrowGenProp, ObjectProperty.pair_iff] at hg
      rcases hg with rfl | rfl
      · dsimp [Q]
        rw [ObjectProperty.prop_inverseImage_iff, ObjectProperty.ι_obj, isCardinalPresentable_iff,
          Arrow.isCardinalPresentable_iff_moduleIsCardinalPresentable]
        dsimp [epiArrowGen1]
        exact ⟨Module.isCardinalPresentable_self ((Fact.out : κ.IsRegular).nat_lt 1),
          Module.isCardinalPresentable_self ((Fact.out : κ.IsRegular).nat_lt 1)⟩
      · dsimp [Q]
        rw [ObjectProperty.prop_inverseImage_iff, ObjectProperty.ι_obj, isCardinalPresentable_iff,
          Arrow.isCardinalPresentable_iff_moduleIsCardinalPresentable]
        dsimp [epiArrowGen2]
        exact ⟨Module.isCardinalPresentable_self ((Fact.out : κ.IsRegular).nat_lt 1),
          Module.isCardinalPresentable_of_subsingleton (Fact.out : κ.IsRegular).pos⟩
    have hcl : ∀ (J : Type u) [SmallCategory J] (_ : HasCardinalLT (Arrow J) κ),
        Q.IsClosedUnderColimitsOfShape J := fun J _ hJ ↦ by
      have _ : (isCardinalPresentable (Arrow (ModuleCat.{u} S)) κ).IsClosedUnderColimitsOfShape J :=
        isClosedUnderColimitsOfShape_isCardinalPresentable (Arrow (ModuleCat.{u} S)) hJ
      have _ : PreservesColimitsOfShape J (ModuleCat.epiArrowProperty S).ι := inferInstance
      exact inferInstance
    have hle : isCardinalPresentable (EpiArrow S) κ ≤ Q := by
      rw [hcolim]
      exact ObjectProperty.colimitsCardinalClosure_le _ _ hcl hPQ
    exact hle f hf
  · exact ObjectProperty.isCardinalPresentable_of_isClosedUnderCardinalFilteredColimits κ f

/-- An epimorphism `f : ModuleCat.EpiArrow S` is `κ`-presentable in `ModuleCat.EpiArrow S`
(for a regular cardinal `κ : Cardinal.{u}`) if and only if both `f.obj.left` and `f.obj.right` are
`κ`-presentable in `ModuleCat.{u} S`. -/
theorem EpiArrow.isCardinalPresentable_iff (f : EpiArrow S)
    (κ : Cardinal.{u}) [Fact κ.IsRegular] :
    IsCardinalPresentable.{u} f κ ↔
      IsCardinalPresentable.{u} f.obj.left κ ∧ IsCardinalPresentable.{u} f.obj.right κ := by
  rw [EpiArrow.isCardinalPresentable_iff_obj, Arrow.isCardinalPresentable_iff]

/-- An epimorphism `f : ModuleCat.EpiArrow S` is `κ`-presentable in `ModuleCat.EpiArrow S`
(for a regular cardinal `κ : Cardinal.{u}`) if and only if both `f.obj.left` and `f.obj.right`
satisfy `Module.IsCardinalPresentable S _ κ`. -/
theorem EpiArrow.isCardinalPresentable_iff_moduleIsCardinalPresentable (f : EpiArrow S)
    (κ : Cardinal.{u}) [Fact κ.IsRegular] :
    IsCardinalPresentable.{u} f κ ↔
      Module.IsCardinalPresentable S f.obj.left κ ∧
        Module.IsCardinalPresentable S f.obj.right κ := by
  rw [EpiArrow.isCardinalPresentable_iff_obj,
    Arrow.isCardinalPresentable_iff_moduleIsCardinalPresentable]

/-- An epimorphism `f : ModuleCat.EpiArrow S` is finitely presentable in `ModuleCat.EpiArrow S`
if and only if both `f.obj.left` and `f.obj.right` are finitely presented left `S`-modules. -/
theorem EpiArrow.isFinitelyPresentable_iff (f : EpiArrow S) :
    IsFinitelyPresentable.{u} f ↔
      Module.FinitePresentation S f.obj.left ∧ Module.FinitePresentation S f.obj.right := by
  have : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  change IsCardinalPresentable.{u} f Cardinal.aleph0.{u} ↔
    Module.FinitePresentation S f.obj.left ∧ Module.FinitePresentation S f.obj.right
  rw [EpiArrow.isCardinalPresentable_iff_obj]
  change IsFinitelyPresentable.{u} f.obj ↔
    Module.FinitePresentation S f.obj.left ∧ Module.FinitePresentation S f.obj.right
  rw [Arrow.isFinitelyPresentable_iff_finitePresentation]

/-- When `#S < κ` for a regular cardinal `κ : Cardinal.{u}`, an epimorphism
`f : ModuleCat.EpiArrow S` is `κ`-presentable in `ModuleCat.EpiArrow S` if and only if
`#f.obj.left < κ` and `#f.obj.right < κ`. -/
theorem EpiArrow.isCardinalPresentable_iff_card_lt (f : EpiArrow S)
    (κ : Cardinal.{u}) [Fact κ.IsRegular] (hS : #S < κ) :
    IsCardinalPresentable.{u} f κ ↔ #f.obj.left < κ ∧ #f.obj.right < κ := by
  rw [EpiArrow.isCardinalPresentable_iff_obj, Arrow.isCardinalPresentable_iff_card_lt f.obj κ hS]

end ArrowsAndEpimorphisms

section Witnesses

private theorem not_finite_finsupp_nat_zmod_two : ¬ Finite (ℕ →₀ ZMod 2) := by
  intro hfin
  have hinj : Function.Injective (fun n : ℕ ↦ Finsupp.single n (1 : ZMod 2)) := by
    intro m n h
    by_contra hne
    have h1 := congrArg (fun f : ℕ →₀ ZMod 2 ↦ f m) h
    simp [hne] at h1
  exact Infinite.not_finite (Finite.of_injective _ hinj)

private theorem not_finite_int_rat : ¬ Module.Finite ℤ ℚ := by
  intro hfin
  obtain ⟨s, hs⟩ := hfin.fg_top
  let d : ℕ := ∏ q ∈ s, q.den
  have hd_pos : 0 < d := Finset.prod_pos fun q _ ↦ q.pos
  have hint : ∀ x ∈ Submodule.span ℤ (s : Set ℚ), ∃ k : ℤ, (d : ℚ) * x = k := by
    intro x hx
    refine Submodule.span_induction (p := fun x _ ↦ ∃ k : ℤ, (d : ℚ) * x = k)
      ?_ ?_ ?_ ?_ hx
    · intro q hq
      let d' : ℕ := ∏ r ∈ s.erase q, r.den
      have hd_eq : d = q.den * d' := by
        simpa [d, d'] using (Finset.mul_prod_erase s (fun r : ℚ ↦ r.den) hq).symm
      refine ⟨q.num * d', ?_⟩
      have hq_den : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
      calc
        (d : ℚ) * q = (q.den : ℚ) * (d' : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) := by
          rw [hd_eq, Nat.cast_mul, Rat.num_div_den]
        _ = (q.num : ℚ) * (d' : ℚ) := by
          field_simp [hq_den]
        _ = ((q.num * (d' : ℤ) : ℤ) : ℚ) := by push_cast; ring
    · exact ⟨0, by simp⟩
    · rintro x y _ _ ⟨kx, hkx⟩ ⟨ky, hky⟩
      exact ⟨kx + ky, by push_cast; rw [mul_add, hkx, hky]⟩
    · rintro c x _ ⟨kx, hkx⟩
      refine ⟨c * kx, ?_⟩
      change (d : ℚ) * ((c : ℚ) * x) = (c * kx : ℤ)
      rw [mul_left_comm, hkx]
      push_cast
      ring
  have hmem : (1 / (2 * (d : ℚ))) ∈ Submodule.span ℤ (s : Set ℚ) := by
    rw [hs]
    exact Submodule.mem_top
  obtain ⟨k, hk⟩ := hint (1 / (2 * (d : ℚ))) hmem
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hhalf : (1 / 2 : ℚ) = k := by
    calc
      (1 / 2 : ℚ) = (d : ℚ) * (1 / (2 * (d : ℚ))) := by field_simp [hd_ne]
      _ = k := hk
  have h2k : (1 : ℚ) = 2 * (k : ℚ) := by linarith
  have h2k_int : (1 : ℤ) = 2 * k := by exact_mod_cast h2k
  omega

/-- Concrete `[Nontrivial]` positive witness over `ZMod 2`: `ModuleCat.of (ZMod 2) (ZMod 2)` is
finitely presentable in `ModuleCat.{0} (ZMod 2)`. -/
theorem isFinitelyPresentable_zmod_two :
    Nontrivial (ModuleCat.{0} (ZMod 2)) ∧
      IsFinitelyPresentable.{0} (ModuleCat.of (ZMod 2) (ZMod 2)) := by
  have : Fact Cardinal.aleph0.{0}.IsRegular := Cardinal.fact_isRegular_aleph0
  refine ⟨⟨ModuleCat.of (ZMod 2) PUnit.{1}, ModuleCat.of (ZMod 2) (ZMod 2), fun h ↦ ?_⟩, ?_⟩
  · have hcard := congrArg (fun M : ModuleCat.{0} (ZMod 2) ↦ Cardinal.mk M) h
    simp at hcard
  · rw [show IsFinitelyPresentable.{0} (ModuleCat.of (ZMod 2) (ZMod 2)) ↔
      IsCardinalPresentable.{0} (ModuleCat.of (ZMod 2) (ZMod 2)) Cardinal.aleph0.{0} from Iff.rfl]
    rw [isCardinalPresentable_iff_card_lt _ Cardinal.aleph0.{0} (Cardinal.mk_lt_aleph0 _)]
    exact Cardinal.mk_lt_aleph0 _

/-- Negative witness over `ZMod 2`: `ModuleCat.of (ZMod 2) (ℕ →₀ ZMod 2)` is not finitely
presentable in `ModuleCat.{0} (ZMod 2)`. -/
theorem not_isFinitelyPresentable_finsupp_zmod_two :
    Nontrivial (ℕ →₀ ZMod 2) ∧
      ¬ IsFinitelyPresentable.{0} (ModuleCat.of (ZMod 2) (ℕ →₀ ZMod 2)) := by
  have : Fact Cardinal.aleph0.{0}.IsRegular := Cardinal.fact_isRegular_aleph0
  refine ⟨⟨Finsupp.single 0 1, 0, fun h ↦ ?_⟩, fun hpres ↦ ?_⟩
  · have h1 : (1 : ZMod 2) = 0 := by simpa using congrArg (fun f : ℕ →₀ ZMod 2 ↦ f 0) h
    exact one_ne_zero h1
  · change IsCardinalPresentable.{0} (ModuleCat.of (ZMod 2) (ℕ →₀ ZMod 2))
      Cardinal.aleph0.{0} at hpres
    rw [isCardinalPresentable_iff_card_lt _ Cardinal.aleph0.{0} (Cardinal.mk_lt_aleph0 _),
      Cardinal.mk_lt_aleph0_iff] at hpres
    exact not_finite_finsupp_nat_zmod_two hpres

/-- Positive `ℵ₁`-presentability witness over `ZMod 2`: `ModuleCat.of (ZMod 2) (ℕ →₀ ZMod 2)`
is `ℵ₁`-presentable in `ModuleCat.{0} (ZMod 2)`. -/
theorem isCardinalPresentable_finsupp_zmod_two_aleph_one :
    let _ : Fact (Order.succ Cardinal.aleph0.{0}).IsRegular :=
      ⟨Cardinal.isRegular_succ (le_refl Cardinal.aleph0.{0})⟩
    IsCardinalPresentable.{0} (ModuleCat.of (ZMod 2) (ℕ →₀ ZMod 2))
      (Order.succ Cardinal.aleph0.{0}) := by
  let κ : Cardinal.{0} := Order.succ Cardinal.aleph0.{0}
  have _ : Fact κ.IsRegular := ⟨Cardinal.isRegular_succ (le_refl Cardinal.aleph0.{0})⟩
  have hlt : Cardinal.aleph0.{0} < κ := Order.lt_succ Cardinal.aleph0.{0}
  have hz : #(ZMod 2) < κ := (Cardinal.mk_lt_aleph0 _).trans hlt
  have hn : #ℕ < κ := by simpa using hlt
  rw [isCardinalPresentable_iff_card_lt _ κ hz]
  exact Cardinal.mk_finsupp_lt_of_isRegular Fact.out hn hz

end Witnesses

end ModuleCat

namespace FlatModuleCat

section Witnesses

/-- `ℚ` as an object of `FlatModuleCat ℤ`. -/
def ratFlat : FlatModuleCat ℤ :=
  ⟨ModuleCat.of ℤ ℚ, Module.isFlat_rat⟩

/-- Negative `[Nontrivial]` witness in `FlatModuleCat ℤ`: `ℚ` is a flat `ℤ`-module that is not
`ℵ₀`-presentable in `FlatModuleCat ℤ`. -/
theorem not_isFinitelyPresentable_rat :
    Nontrivial (FlatModuleCat ℤ) ∧ ¬ IsFinitelyPresentable.{0} ratFlat := by
  refine ⟨⟨⟨ModuleCat.of ℤ PUnit.{1}, Module.Free.isFlat⟩, ratFlat, fun h ↦ ?_⟩, fun hpres ↦ ?_⟩
  · have hsub : Subsingleton (ModuleCat.of ℤ ℚ) := by
      have heq := congrArg (fun F : FlatModuleCat ℤ ↦ (F.obj : Type 0)) h
      exact heq ▸ (inferInstance : Subsingleton PUnit.{1})
    exact zero_ne_one (α := ℚ) (Subsingleton.elim 0 1)
  · rw [isFinitelyPresentable_iff_finitePresentation] at hpres
    have : Module.FinitePresentation ℤ ℚ := hpres
    exact ModuleCat.not_finite_int_rat inferInstance

/-- Positive `ℵ₁`-presentability witness in `FlatModuleCat ℤ`: `ℚ` is `ℵ₁`-presentable in
`FlatModuleCat ℤ`. -/
theorem isCardinalPresentable_rat_aleph_one :
    let _ : Fact (Order.succ Cardinal.aleph0.{0}).IsRegular :=
      ⟨Cardinal.isRegular_succ (le_refl Cardinal.aleph0.{0})⟩
    IsCardinalPresentable.{0} ratFlat (Order.succ Cardinal.aleph0.{0}) := by
  let κ : Cardinal.{0} := Order.succ Cardinal.aleph0.{0}
  have _ : Fact κ.IsRegular := ⟨Cardinal.isRegular_succ (le_refl Cardinal.aleph0.{0})⟩
  have hlt : Cardinal.aleph0.{0} < κ := Order.lt_succ Cardinal.aleph0.{0}
  have hz : #ℤ < κ := Cardinal.mk_le_aleph0.trans_lt hlt
  have hq : #ℚ < κ := Cardinal.mk_le_aleph0.trans_lt hlt
  rw [isCardinalPresentable_iff_card_lt ratFlat κ hz]
  exact hq

end Witnesses

end FlatModuleCat

namespace ModuleCat.EpiArrow

section Witnesses

/-- Positive `[Nontrivial]` witness in `ModuleCat.EpiArrow ℤ`: the identity epimorphism `ℤ ⟶ ℤ`
is finitely presentable in `ModuleCat.EpiArrow ℤ`. -/
theorem isFinitelyPresentable_id_int :
    Nontrivial (ModuleCat.EpiArrow ℤ) ∧
      IsFinitelyPresentable.{0} (ModuleCat.EpiArrow.mk (𝟙 (ModuleCat.of ℤ ℤ))) := by
  refine ⟨⟨ModuleCat.EpiArrow.mk (𝟙 (ModuleCat.of ℤ PUnit.{1})),
      ModuleCat.EpiArrow.mk (𝟙 (ModuleCat.of ℤ ℤ)), fun h ↦ ?_⟩, ?_⟩
  · have heq := congrArg (fun f : ModuleCat.EpiArrow ℤ ↦ (f.obj.left : Type 0)) h
    change PUnit.{1} = ℤ at heq
    have hsub : Subsingleton ℤ := heq ▸ (inferInstance : Subsingleton PUnit.{1})
    exact zero_ne_one (α := ℤ) (Subsingleton.elim 0 1)
  · rw [isFinitelyPresentable_iff]
    change Module.FinitePresentation ℤ ℤ ∧ Module.FinitePresentation ℤ ℤ
    exact ⟨inferInstance, inferInstance⟩

/-- Negative witness in `ModuleCat.EpiArrow ℤ`: the identity epimorphism `ℚ ⟶ ℚ` is not finitely
presentable in `ModuleCat.EpiArrow ℤ`. -/
theorem not_isFinitelyPresentable_id_rat :
    ¬ IsFinitelyPresentable.{0} (ModuleCat.EpiArrow.mk (𝟙 (ModuleCat.of ℤ ℚ))) := by
  rw [isFinitelyPresentable_iff]
  intro ⟨hfin, _⟩
  have : Module.FinitePresentation ℤ ℚ := hfin
  exact ModuleCat.not_finite_int_rat inferInstance

/-- Positive `ℵ₁`-presentability witness in `ModuleCat.EpiArrow ℤ`: the identity epimorphism
`ℚ ⟶ ℚ` is `ℵ₁`-presentable in `ModuleCat.EpiArrow ℤ`. -/
theorem isCardinalPresentable_id_rat_aleph_one :
    let _ : Fact (Order.succ Cardinal.aleph0.{0}).IsRegular :=
      ⟨Cardinal.isRegular_succ (le_refl Cardinal.aleph0.{0})⟩
    IsCardinalPresentable.{0} (ModuleCat.EpiArrow.mk (𝟙 (ModuleCat.of ℤ ℚ)))
      (Order.succ Cardinal.aleph0.{0}) := by
  let κ : Cardinal.{0} := Order.succ Cardinal.aleph0.{0}
  have _ : Fact κ.IsRegular := ⟨Cardinal.isRegular_succ (le_refl Cardinal.aleph0.{0})⟩
  have hlt : Cardinal.aleph0.{0} < κ := Order.lt_succ Cardinal.aleph0.{0}
  have hz : #ℤ < κ := Cardinal.mk_le_aleph0.trans_lt hlt
  have hq : #ℚ < κ := Cardinal.mk_le_aleph0.trans_lt hlt
  rw [isCardinalPresentable_iff]
  have hpres : IsCardinalPresentable.{0} (ModuleCat.of ℤ ℚ) κ :=
    (ModuleCat.isCardinalPresentable_iff_card_lt _ κ hz).mpr hq
  exact ⟨hpres, hpres⟩

end Witnesses

end ModuleCat.EpiArrow
