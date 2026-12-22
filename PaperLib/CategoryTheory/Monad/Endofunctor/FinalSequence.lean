module

public import PaperLib.CategoryTheory.Monad.Endofunctor.BarrLifting
public import PaperLib.CategoryTheory.Monad.Finitary
public import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Final Sequences and Worrell's Terminal Coalgebra Theorem

This module constructs concrete finitary endofunctors and monads on `Type u` (`finsetFunctor`,
`finsetMonad`, `listFunctor`, `listMonad`, `Endofunctor.prodFunctor`), proves closure of finite
support under composition and finitary preservation for these functors, defines the small stage
index `FinalStage` up to `2ω + 1` with its order embedding into `Ordinal.{0}`, builds the
cast-free projective final sequence `FinalSequence` in `Type u`, and proves Worrell's Theorem
(2005): every endofunctor on `Type u` with finite support stabilizes at stage `2ω` and admits an
explicit terminal coalgebra. Sharpness witnesses show that `finsetFunctor` does not stabilize at
`ω` and that `powersetFunctor` admits no terminal coalgebra.

## Main declarations

- `PaperLib.CategoryTheory.finsetFunctor`, `PaperLib.CategoryTheory.finsetMonad`,
  `PaperLib.CategoryTheory.listFunctor`, `PaperLib.CategoryTheory.listMonad`,
  `PaperLib.CategoryTheory.Endofunctor.prodFunctor`: concrete finitary endofunctors and monads on
  `Type u`.
- `PaperLib.CategoryTheory.Functor.HasFiniteSupport.comp`,
  `PaperLib.CategoryTheory.hasFiniteSupport_finsetFunctor`,
  `PaperLib.CategoryTheory.preservesFilteredColimits_finsetFunctor`,
  `PaperLib.CategoryTheory.hasFiniteSupport_listFunctor`,
  `PaperLib.CategoryTheory.preservesFilteredColimits_listFunctor`,
  `PaperLib.CategoryTheory.hasFiniteSupport_prodFunctor`,
  `PaperLib.CategoryTheory.preservesFilteredColimits_prodFunctor`: permanence under composition
  and finitary witnesses.
- `PaperLib.CategoryTheory.FinalStage`, `PaperLib.CategoryTheory.stageToOrdinal`: small index type
  up to `2ω + 1` with term-mode `LinearOrder` and order embedding into `Ordinal.{0}`.
- `PaperLib.CategoryTheory.finObj`, `PaperLib.CategoryTheory.finStep`,
  `PaperLib.CategoryTheory.finTrans`, `PaperLib.CategoryTheory.omegaLimit`,
  `PaperLib.CategoryTheory.omegaProj`, `PaperLib.CategoryTheory.omegaPlusObj`,
  `PaperLib.CategoryTheory.omegaPlusStep`, `PaperLib.CategoryTheory.omegaPlusTrans`,
  `PaperLib.CategoryTheory.twoOmegaLimit`, `PaperLib.CategoryTheory.twoOmegaProj`,
  `PaperLib.CategoryTheory.twoOmegaStep`, `PaperLib.CategoryTheory.FinalSequence.obj`,
  `PaperLib.CategoryTheory.FinalSequence.trans`: projective final sequence through `2ω + 1` in
  `Type u`.
- `PaperLib.CategoryTheory.mem_range_map_inter_of_nonempty`,
  `PaperLib.CategoryTheory.injective_omegaPlusStep_zero`,
  `PaperLib.CategoryTheory.injective_omegaPlusStep`,
  `PaperLib.CategoryTheory.injective_twoOmegaStep`,
  `PaperLib.CategoryTheory.surjective_twoOmegaStep`,
  `PaperLib.CategoryTheory.isIso_twoOmegaStep`,
  `PaperLib.CategoryTheory.twoOmegaCoalgebra`,
  `PaperLib.CategoryTheory.anamorphism`,
  `PaperLib.CategoryTheory.anamorphism_unique`,
  `PaperLib.CategoryTheory.terminalCoalgebraOfHasFiniteSupport`,
  `PaperLib.CategoryTheory.terminalCoalgebraOfHasFiniteSupportIsTerminal`: Trnková's intersection
  lemma, Worrell's stabilization theorem at `2ω`, and terminal coalgebras for finitary
  endofunctors.
- `PaperLib.CategoryTheory.isIso_twoOmegaStep_finsetFunctor`,
  `PaperLib.CategoryTheory.not_surjective_omegaPlusStep_zero_finsetFunctor`,
  `PaperLib.CategoryTheory.isEmpty_terminal_powersetFunctor`: stabilization and sharpness
  witnesses.

## References

* Alexander V. Gheorghiu, David J. Pym, *Semantic Foundations of Reductive Reasoning*,
  arXiv:2412.14758 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory

universe u

private lemma types_map_comp_apply {F : Type u ⥤ Type u} {X Y Z : Type u}
    (f : X ⟶ Y) (g : Y ⟶ Z) (x : F.obj X) : F.map (f ≫ g) x = F.map g (F.map f x) := by
  rw [F.map_comp, types_comp_apply]

section FinitaryConcreteFunctors

/-- The finite powerset endofunctor `Type u ⥤ Type u` sending `X` to `Finset X` and `f : X ⟶ Y`
to the direct image map `Finset.image f`. -/
@[expose]
noncomputable def finsetFunctor : Type u ⥤ Type u where
  obj X := Finset X
  map f := ↾(@Finset.image _ _ (Classical.decEq _) f)
  map_id _ := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun s ↦
    Finset.ext fun x ↦ by
      change x ∈ @Finset.image _ _ (Classical.decEq _) _root_.id s ↔ x ∈ s
      simp
  map_comp f g := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun s ↦
    Finset.ext fun z ↦ by
      change z ∈ @Finset.image _ _ (Classical.decEq _) (g ∘ f) s ↔
        z ∈ @Finset.image _ _ (Classical.decEq _) g (@Finset.image _ _ (Classical.decEq _) f s)
      simp only [@Finset.mem_image, Function.comp_apply]
      exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨f x, ⟨x, hx, rfl⟩, h⟩, fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, h⟩⟩

/-- Object action of `PaperLib.CategoryTheory.finsetFunctor` sending `X` to `Finset X`. -/
@[simp, grind =] lemma finsetFunctor_obj (X : Type u) : finsetFunctor.obj X = Finset X := rfl

/-- Membership in `finsetFunctor.map f s` characterizes images of elements of `s` under `f`. -/
@[grind =]
lemma mem_finsetFunctor_map_iff {X Y : Type u} (f : X ⟶ Y) (s : Finset X) (y : Y) :
    y ∈ (dsimp% finsetFunctor.map f s : Finset Y) ↔ ∃ x ∈ s, f x = y :=
  @Finset.mem_image X Y (Classical.decEq Y) f s y

/-- Morphism action of `PaperLib.CategoryTheory.finsetFunctor` sending `f` to `Finset.image f`. -/
@[simp, grind =]
lemma finsetFunctor_map_apply {X Y : Type u} [DecidableEq Y] (f : X ⟶ Y) (s : Finset X) :
    (dsimp% finsetFunctor.map f s) = Finset.image f s := by
  ext y; simp [mem_finsetFunctor_map_iff]

/-- The finite powerset monad on `Type u`, with underlying functor `finsetFunctor`, singleton unit
`x ↦ {x}`, and finite union multiplication `Finset.biUnion id`. -/
@[expose]
noncomputable def finsetMonad : Monad (Type u) where
  toFunctor := finsetFunctor
  η :=
    { app _ := ↾fun x ↦ ({x} : Finset _)
      naturality _ _ f := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun x ↦
        Finset.ext fun y ↦ by
          change y ∈ ({f x} : Finset _) ↔ y ∈ @Finset.image _ _ (Classical.decEq _) f {x}
          simp }
  μ :=
    { app _ := ↾fun S ↦ @Finset.biUnion _ _ (Classical.decEq _) S id
      naturality X Y f := TypeCat.Hom.ext <| TypeCat.Fun.ext <|
        funext fun (S : Finset (Finset X)) ↦ Finset.ext fun y ↦ by
          classical
          change y ∈ @Finset.biUnion _ _ (Classical.decEq _)
              (@Finset.image _ _ (Classical.decEq _) (@Finset.image _ _ (Classical.decEq _) f) S)
              id ↔
            y ∈ @Finset.image _ _ (Classical.decEq _) f
              (@Finset.biUnion _ _ (Classical.decEq _) S id)
          simp only [Finset.mem_biUnion, Finset.mem_image, id_eq]
          exact ⟨fun ⟨_, ⟨s, hs, rfl⟩, hy⟩ ↦ let ⟨x, hxs, hfx⟩ := Finset.mem_image.mp hy
              ⟨x, ⟨s, hs, hxs⟩, hfx⟩,
            fun ⟨x, ⟨s, hs, hxs⟩, hfx⟩ ↦ ⟨@Finset.image _ _ (Classical.decEq _) f s, ⟨s, hs, rfl⟩,
              Finset.mem_image.mpr ⟨x, hxs, hfx⟩⟩⟩ }
  assoc X := TypeCat.Hom.ext <| TypeCat.Fun.ext <|
    funext fun (𝒮 : Finset (Finset (Finset X))) ↦ Finset.ext fun x ↦ by
      classical
      change x ∈ @Finset.biUnion _ _ (Classical.decEq _)
          (@Finset.image _ _ (Classical.decEq _)
            (fun S ↦ @Finset.biUnion _ _ (Classical.decEq _) S id) 𝒮) id ↔
        x ∈ @Finset.biUnion _ _ (Classical.decEq _)
          (@Finset.biUnion _ _ (Classical.decEq _) 𝒮 id) id
      simp only [Finset.mem_biUnion, Finset.mem_image, id_eq]
      exact ⟨fun ⟨_, ⟨S, hS, rfl⟩, hx⟩ ↦ let ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hx
          ⟨s, ⟨S, hS, hs⟩, hxs⟩,
        fun ⟨s, ⟨S, hS, hs⟩, hx⟩ ↦ ⟨@Finset.biUnion _ _ (Classical.decEq _) S id, ⟨S, hS, rfl⟩,
          Finset.mem_biUnion.mpr ⟨s, hs, hx⟩⟩⟩
  left_unit X := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun (s : Finset X) ↦
    Finset.ext fun x ↦ by
      change x ∈ @Finset.biUnion _ _ (Classical.decEq _) {s} id ↔ x ∈ s
      simp
  right_unit X := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun (s : Finset X) ↦
    Finset.ext fun x ↦ by
      change x ∈ @Finset.biUnion _ _ (Classical.decEq _)
          (@Finset.image _ _ (Classical.decEq _) (fun y : X ↦ ({y} : Finset X)) s) id ↔ x ∈ s
      simp

/-- Underlying functor of `PaperLib.CategoryTheory.finsetMonad` is
`PaperLib.CategoryTheory.finsetFunctor`. -/
@[simp, grind =]
lemma finsetMonad_toFunctor : (finsetMonad.{u} : Type u ⥤ Type u) = finsetFunctor.{u} := rfl

/-- Evaluation of the unit component `finsetMonad.η.app X` at `x : X`. -/
@[simp, grind =]
lemma finsetMonad_η_app_apply (X : Type u) (x : X) :
    (dsimp% finsetMonad.η.app X x) = ({x} : Finset X) := rfl

/-- Membership in `finsetMonad.μ.app X S` characterizes elements of member finsets of `S`. -/
@[grind =]
lemma mem_finsetMonad_μ_app_iff {X : Type u} (S : Finset (Finset X)) (x : X) :
    x ∈ (dsimp% finsetMonad.μ.app X S : Finset X) ↔ ∃ s ∈ S, x ∈ s :=
  @Finset.mem_biUnion (Finset X) X S id (Classical.decEq X) x

/-- Evaluation of the multiplication component `finsetMonad.μ.app X` at `S : Finset (Finset X)`. -/
@[simp, grind =]
lemma finsetMonad_μ_app_apply (X : Type u) [DecidableEq X] (S : Finset (Finset X)) :
    (dsimp% finsetMonad.μ.app X S) = S.biUnion id := by
  ext x; simp [mem_finsetMonad_μ_app_iff]

/-- The finite list endofunctor `Type u ⥤ Type u` sending `X` to `List X` and `f : X ⟶ Y` to
`List.map f`. -/
@[expose]
def listFunctor : Type u ⥤ Type u where
  obj X := List X
  map f := ↾(List.map f)
  map_id _ := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext List.map_id
  map_comp f g := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun l ↦
    (List.map_map (f := f) (g := g) (l := l)).symm

/-- Object action of `PaperLib.CategoryTheory.listFunctor` sending `X` to `List X`. -/
@[simp, grind =] lemma listFunctor_obj (X : Type u) : listFunctor.obj X = List X := rfl

/-- Morphism action of `PaperLib.CategoryTheory.listFunctor` sending `f` to `List.map f`. -/
@[simp, grind =]
lemma listFunctor_map_apply {X Y : Type u} (f : X ⟶ Y) (l : List X) :
    (dsimp% listFunctor.map f l) = List.map f l := rfl

/-- The list monad on `Type u`, with underlying functor `listFunctor`, singleton unit `x ↦ [x]`,
and flattening multiplication `List.flatten`. -/
@[expose]
def listMonad : Monad (Type u) where
  toFunctor := listFunctor
  η := { app _ := ↾fun x ↦ ([x] : List _), naturality _ _ _ := rfl }
  μ :=
    { app _ := ↾(List.flatten : List (List _) → List _)
      naturality _ _ f := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun L ↦
        (List.map_flatten (f := f) (L := L)).symm }
  assoc _ := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ List.flatten_flatten.symm
  left_unit _ := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ List.flatten_singleton
  right_unit _ := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun l ↦ by
    induction l with
    | nil => rfl
    | cons a t ih => exact congrArg (a :: ·) ih

/-- Underlying functor of `PaperLib.CategoryTheory.listMonad` is
`PaperLib.CategoryTheory.listFunctor`. -/
@[simp, grind =]
lemma listMonad_toFunctor : (listMonad.{u} : Type u ⥤ Type u) = listFunctor.{u} := rfl

/-- Evaluation of the unit component `listMonad.η.app X` at `x : X`. -/
@[simp, grind =]
lemma listMonad_η_app_apply (X : Type u) (x : X) :
    (dsimp% listMonad.η.app X x) = ([x] : List X) := rfl

/-- Evaluation of the multiplication component `listMonad.μ.app X` at `L : List (List X)`. -/
@[simp, grind =]
lemma listMonad_μ_app_apply (X : Type u) (L : List (List X)) :
    (dsimp% listMonad.μ.app X L) = L.flatten := rfl

/-- The left-product endofunctor `Type u ⥤ Type u` sending `Y` to `X × Y` and `f : Y ⟶ Z` to
`Prod.map id f`. -/
@[expose]
def Endofunctor.prodFunctor (X : Type u) : Type u ⥤ Type u where
  obj Y := X × Y
  map f := ↾(Prod.map _root_.id f)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Object action of `PaperLib.CategoryTheory.Endofunctor.prodFunctor X` sending `Y` to `X × Y`. -/
@[simp, grind =]
lemma Endofunctor.prodFunctor_obj (X Y : Type u) :
    (Endofunctor.prodFunctor X).obj Y = (X × Y) := rfl

/-- Morphism action of `PaperLib.CategoryTheory.Endofunctor.prodFunctor X` on `f : Y ⟶ Z` evaluated
at `p : X × Y`. -/
@[simp, grind =]
lemma Endofunctor.prodFunctor_map_apply (X : Type u) {Y Z : Type u} (f : Y ⟶ Z) (p : X × Y) :
    (dsimp% (Endofunctor.prodFunctor X).map f p) = (p.1, f p.2) := rfl

/-- Finite support is closed under endofunctor composition `F ⋙ G` on `Type u`. -/
theorem Functor.HasFiniteSupport.comp {F G : Type u ⥤ Type u}
    (hF : F.HasFiniteSupport) (hG : G.HasFiniteSupport) : (F ⋙ G).HasFiniteSupport := by
  classical
  rw [_root_.CategoryTheory.Functor.hasFiniteSupport_def] at hF hG ⊢
  intro X θ
  obtain ⟨t, θ₀, hθ⟩ := hG (F.obj X) θ
  let s : Finset X := t.biUnion fun u ↦ (hF X u).choose
  let φ : ↥(t : Set (F.obj X)) ⟶ F.obj ↥(s : Set X) :=
    ↾fun u ↦ F.map (↾(fun a ↦ ⟨a.val, Finset.mem_biUnion.mpr ⟨u.val, u.property, a.property⟩⟩))
      (hF X u.val).choose_spec.choose
  have hφ : φ ≫ F.map (↾(Subtype.val : ↥(s : Set X) → X)) =
      ↾(Subtype.val : ↥(t : Set (F.obj X)) → F.obj X) := by
    ext u
    let inc : ↥((hF X u.val).choose : Set X) ⟶ ↥(s : Set X) :=
      ↾fun a ↦ ⟨a.val, Finset.mem_biUnion.mpr ⟨u.val, u.property, a.property⟩⟩
    have hcomp := types_map_comp_apply inc (↾(Subtype.val : ↥(s : Set X) → X))
      (hF X u.val).choose_spec.choose
    change F.map (↾(Subtype.val : ↥(s : Set X) → X))
        (F.map inc (hF X u.val).choose_spec.choose) = u.val
    rw [← hcomp]
    exact (hF X u.val).choose_spec.choose_spec
  refine ⟨s, G.map φ θ₀, ?_⟩
  have hcompG := types_map_comp_apply (F := G) φ (F.map (↾(Subtype.val : ↥(s : Set X) → X))) θ₀
  change G.map (F.map (↾(Subtype.val : ↥(s : Set X) → X))) (G.map φ θ₀) = θ
  rw [← hcompG, hφ]
  exact hθ

/-- The finite powerset endofunctor `finsetFunctor` on `Type u` has finite support. -/
theorem hasFiniteSupport_finsetFunctor : finsetFunctor.{u}.HasFiniteSupport := by
  rw [Functor.hasFiniteSupport_def]
  intro X s
  refine ⟨s, s.attach, ?_⟩
  classical
  change Finset.image Subtype.val s.attach = s
  exact Finset.attach_image_val

/-- The finite powerset endofunctor `finsetFunctor` on `Type u` preserves filtered colimits. -/
theorem preservesFilteredColimits_finsetFunctor :
    Limits.PreservesFilteredColimits finsetFunctor.{u} :=
  (Functor.preservesFilteredColimits_iff_hasFiniteSupport _).mpr hasFiniteSupport_finsetFunctor

/-- The list endofunctor `listFunctor` on `Type u` has finite support. -/
theorem hasFiniteSupport_listFunctor : listFunctor.{u}.HasFiniteSupport := by
  classical
  rw [Functor.hasFiniteSupport_def]
  intro X l
  refine ⟨l.toFinset, l.attach.map fun a ↦ ⟨a.val, List.mem_toFinset.mpr a.property⟩, ?_⟩
  change List.map Subtype.val (l.attach.map fun a ↦ ⟨a.val, List.mem_toFinset.mpr a.property⟩) = l
  rw [List.map_map]
  exact (List.attach_map_val (f := _root_.id)).trans (List.map_id l)

/-- The list endofunctor `listFunctor` on `Type u` preserves filtered colimits. -/
theorem preservesFilteredColimits_listFunctor :
    Limits.PreservesFilteredColimits listFunctor.{u} :=
  (Functor.preservesFilteredColimits_iff_hasFiniteSupport _).mpr hasFiniteSupport_listFunctor

/-- For every `X : Type u`, `Endofunctor.prodFunctor X` has finite support. -/
theorem hasFiniteSupport_prodFunctor (X : Type u) :
    (Endofunctor.prodFunctor X).HasFiniteSupport :=
  fun _ ⟨x, y⟩ ↦ ⟨{y}, (x, ⟨y, Finset.mem_singleton_self y⟩), rfl⟩

/-- For every `X : Type u`, `Endofunctor.prodFunctor X` preserves filtered colimits. -/
theorem preservesFilteredColimits_prodFunctor (X : Type u) :
    Limits.PreservesFilteredColimits (Endofunctor.prodFunctor X) :=
  (Functor.preservesFilteredColimits_iff_hasFiniteSupport _).mpr (hasFiniteSupport_prodFunctor X)

end FinitaryConcreteFunctors

section FinalStage

/-- Small index type in `Type 0` enumerating the stages `0, 1, ..., ω, ω + 1, ..., 2ω, 2ω + 1` of
the projective final sequence. -/
inductive FinalStage : Type
  | fin (n : ℕ) | omegaPlus (k : ℕ) | twoOmega | twoOmegaSucc
  deriving DecidableEq

/-- Underlying `≤` relation on `FinalStage`. -/
@[expose, reducible]
def finalStageLe (s t : FinalStage) : Prop :=
  match s, t with
  | .fin m, .fin n => m ≤ n
  | .fin _, _ => True
  | .omegaPlus _, .fin _ => False
  | .omegaPlus j, .omegaPlus k => j ≤ k
  | .omegaPlus _, .twoOmega | .omegaPlus _, .twoOmegaSucc => True
  | .twoOmega, .fin _ | .twoOmega, .omegaPlus _ => False
  | .twoOmega, .twoOmega | .twoOmega, .twoOmegaSucc => True
  | .twoOmegaSucc, .twoOmegaSucc => True
  | .twoOmegaSucc, _ => False

/-- Underlying `<` relation on `FinalStage`. -/
@[expose, reducible]
def finalStageLt (s t : FinalStage) : Prop :=
  match s, t with
  | .fin m, .fin n => m < n
  | .fin _, _ => True
  | .omegaPlus _, .fin _ => False
  | .omegaPlus j, .omegaPlus k => j < k
  | .omegaPlus _, .twoOmega | .omegaPlus _, .twoOmegaSucc => True
  | .twoOmega, .fin _ | .twoOmega, .omegaPlus _ | .twoOmega, .twoOmega => False
  | .twoOmega, .twoOmegaSucc => True
  | .twoOmegaSucc, _ => False

instance : LinearOrder FinalStage where
  le := finalStageLe
  lt := finalStageLt
  le_refl s := by dsimp only [finalStageLe]; cases s <;> first | exact le_rfl | trivial
  le_trans r s t hrs hst := by
    dsimp only [finalStageLe] at hrs hst ⊢
    cases r <;> cases s <;> cases t <;>
      first | exact hrs | exact hst | exact Nat.le_trans hrs hst |
        exact False.elim hrs | exact False.elim hst
  le_antisymm s t hst hts := by
    dsimp only [finalStageLe] at hst hts
    cases s <;> cases t <;>
      first | rfl | exact False.elim hst | exact False.elim hts |
        exact congrArg _ (Nat.le_antisymm hst hts)
  le_total s t := by
    dsimp only [finalStageLe]
    cases s <;> cases t <;>
      first | exact Or.inl trivial | exact Or.inr trivial | exact Nat.le_total _ _
  lt_iff_le_not_ge s t := by
    cases s <;> cases t <;> dsimp only [finalStageLe, finalStageLt] <;> first | omega | tauto
  toDecidableLE s t := match s, t with
    | .fin m, .fin n => inferInstanceAs (Decidable (m ≤ n))
    | .fin _, .omegaPlus _ | .fin _, .twoOmega | .fin _, .twoOmegaSucc => isTrue trivial
    | .omegaPlus _, .fin _ => isFalse id
    | .omegaPlus j, .omegaPlus k => inferInstanceAs (Decidable (j ≤ k))
    | .omegaPlus _, .twoOmega | .omegaPlus _, .twoOmegaSucc => isTrue trivial
    | .twoOmega, .fin _ | .twoOmega, .omegaPlus _ => isFalse id
    | .twoOmega, .twoOmega | .twoOmega, .twoOmegaSucc => isTrue trivial
    | .twoOmegaSucc, .fin _ | .twoOmegaSucc, .omegaPlus _ | .twoOmegaSucc, .twoOmega => isFalse id
    | .twoOmegaSucc, .twoOmegaSucc => isTrue trivial
  toDecidableEq := inferInstance
  toDecidableLT s t := match s, t with
    | .fin m, .fin n => inferInstanceAs (Decidable (m < n))
    | .fin _, .omegaPlus _ | .fin _, .twoOmega | .fin _, .twoOmegaSucc => isTrue trivial
    | .omegaPlus _, .fin _ => isFalse id
    | .omegaPlus j, .omegaPlus k => inferInstanceAs (Decidable (j < k))
    | .omegaPlus _, .twoOmega | .omegaPlus _, .twoOmegaSucc => isTrue trivial
    | .twoOmega, .fin _ | .twoOmega, .omegaPlus _ | .twoOmega, .twoOmega => isFalse id
    | .twoOmega, .twoOmegaSucc => isTrue trivial
    | .twoOmegaSucc, .fin _ | .twoOmegaSucc, .omegaPlus _ | .twoOmegaSucc, .twoOmega |
        .twoOmegaSucc, .twoOmegaSucc => isFalse id

@[simp, grind =] lemma finalStage_fin_le_fin_iff (m n : ℕ) :
    FinalStage.fin m ≤ FinalStage.fin n ↔ m ≤ n := Iff.rfl
@[simp, grind =] lemma finalStage_omegaPlus_le_omegaPlus_iff (j k : ℕ) :
    FinalStage.omegaPlus j ≤ FinalStage.omegaPlus k ↔ j ≤ k := Iff.rfl
@[simp] lemma finalStage_fin_le_omegaPlus (n k : ℕ) :
    FinalStage.fin n ≤ FinalStage.omegaPlus k := trivial
@[simp] lemma finalStage_fin_le_twoOmega (n : ℕ) : FinalStage.fin n ≤ FinalStage.twoOmega := trivial
@[simp] lemma finalStage_fin_le_twoOmegaSucc (n : ℕ) :
    FinalStage.fin n ≤ FinalStage.twoOmegaSucc := trivial
@[simp] lemma finalStage_omegaPlus_le_twoOmega (k : ℕ) :
    FinalStage.omegaPlus k ≤ FinalStage.twoOmega := trivial
@[simp] lemma finalStage_omegaPlus_le_twoOmegaSucc (k : ℕ) :
    FinalStage.omegaPlus k ≤ FinalStage.twoOmegaSucc := trivial
@[simp] lemma finalStage_twoOmega_le_twoOmegaSucc :
    FinalStage.twoOmega ≤ FinalStage.twoOmegaSucc := trivial

/-- Canonical order embedding of `FinalStage` into `Ordinal.{0}` mapping `fin n ↦ n`,
`omegaPlus k ↦ ω + k`, `twoOmega ↦ ω + ω`, and `twoOmegaSucc ↦ ω + ω + 1`. -/
@[expose]
noncomputable def stageToOrdinal : FinalStage ↪o Ordinal.{0} :=
  OrderEmbedding.ofStrictMono
    (fun s ↦ match s with
      | .fin n => (n : Ordinal.{0})
      | .omegaPlus k => Ordinal.omega0 + k
      | .twoOmega => Ordinal.omega0 + Ordinal.omega0
      | .twoOmegaSucc => Ordinal.omega0 + Ordinal.omega0 + 1)
    (fun s t h ↦ by
      dsimp only [LT.lt, finalStageLt] at h
      cases s with
      | fin m => cases t with
        | fin n => exact Nat.cast_lt.mpr h
        | omegaPlus _ | twoOmega => exact (Ordinal.natCast_lt_omega0 m).trans_le le_self_add
        | twoOmegaSucc =>
          exact ((Ordinal.natCast_lt_omega0 m).trans_le le_self_add).trans
            (lt_add_of_pos_right _ zero_lt_one)
      | omegaPlus j => cases t with
        | fin _ => exact False.elim h
        | omegaPlus k => exact (add_lt_add_iff_left Ordinal.omega0).mpr (Nat.cast_lt.mpr h)
        | twoOmega => exact (add_lt_add_iff_left Ordinal.omega0).mpr (Ordinal.natCast_lt_omega0 j)
        | twoOmegaSucc =>
          exact ((add_lt_add_iff_left Ordinal.omega0).mpr (Ordinal.natCast_lt_omega0 j)).trans
            (lt_add_of_pos_right _ zero_lt_one)
      | twoOmega => cases t with
        | fin _ | omegaPlus _ | twoOmega => exact False.elim h
        | twoOmegaSucc => exact lt_add_of_pos_right _ zero_lt_one
      | twoOmegaSucc => exact False.elim h)

@[simp, grind =] lemma stageToOrdinal_fin (n : ℕ) : stageToOrdinal (.fin n) = n := rfl
@[simp, grind =] lemma stageToOrdinal_omegaPlus (k : ℕ) :
    stageToOrdinal (.omegaPlus k) = Ordinal.omega0 + k := rfl
@[simp, grind =] lemma stageToOrdinal_twoOmega :
    stageToOrdinal .twoOmega = Ordinal.omega0 + Ordinal.omega0 := rfl
@[simp, grind =] lemma stageToOrdinal_twoOmegaSucc :
    stageToOrdinal .twoOmegaSucc = Ordinal.omega0 + Ordinal.omega0 + 1 := rfl

end FinalStage

section ProjectiveFinalSequence

variable (F : Type u ⥤ Type u) (base : Type u) (step0 : F.obj base ⟶ base)

/-- Finite-stage objects of the final sequence: `finObj F base 0 = base` and
`finObj F base (n + 1) = F.obj (finObj F base n)`. -/
@[expose]
def finObj : ℕ → Type u
  | 0 => base
  | n + 1 => F.obj (finObj n)

@[simp, grind =] lemma finObj_zero : finObj F base 0 = base := rfl
@[simp, grind =] lemma finObj_succ (n : ℕ) : finObj F base (n + 1) = F.obj (finObj F base n) := rfl

/-- One-step transition morphisms `finObj F base (n + 1) ⟶ finObj F base n`. -/
@[expose]
def finStep : ∀ n : ℕ, finObj F base (n + 1) ⟶ finObj F base n
  | 0 => step0
  | n + 1 => F.map (finStep n)

@[simp, grind =] lemma finStep_zero : finStep F base step0 0 = step0 := rfl
@[simp, grind =] lemma finStep_succ (n : ℕ) :
    finStep F base step0 (n + 1) = F.map (finStep F base step0 n) := rfl

/-- Transition morphisms `finObj F base n ⟶ finObj F base m` for `m ≤ n`, without `eqToHom` or
`cast`. -/
@[expose]
def finTrans : ∀ {m n : ℕ}, m ≤ n → (finObj F base n ⟶ finObj F base m)
  | 0, 0, _ => 𝟙 base
  | _ + 1, 0, h => False.elim (Nat.not_succ_le_zero _ h)
  | 0, n + 1, _ => finStep F base step0 n ≫ finTrans (Nat.zero_le n)
  | _ + 1, _ + 1, h => F.map (finTrans (Nat.le_of_succ_le_succ h))
@[simp]
lemma finTrans_refl (n : ℕ) : finTrans F base step0 (le_refl n) = 𝟙 (finObj F base n) := by
  induction n with
  | zero => rfl
  | succ n ih => change F.map (finTrans F base step0 (le_refl n)) = _; rw [ih, F.map_id]; rfl
lemma finTrans_eq_finStep_comp {m n : ℕ} (hmn : m ≤ n) (h : m ≤ n + 1) :
    finTrans F base step0 h = finStep F base step0 n ≫ finTrans F base step0 hmn := by
  induction n generalizing m with
  | zero => obtain rfl : m = 0 := Nat.le_zero.mp hmn; rfl
  | succ n ih =>
    cases m with
    | zero => rfl
    | succ m =>
      change F.map (finTrans F base step0 (Nat.le_of_succ_le_succ h)) =
        F.map (finStep F base step0 n) ≫ F.map (finTrans F base step0 (Nat.le_of_succ_le_succ hmn))
      rw [← F.map_comp, ih (Nat.le_of_succ_le_succ hmn)]
@[reassoc (attr := simp)]
lemma finTrans_comp {l m n : ℕ} (hlm : l ≤ m) (hmn : m ≤ n) :
    finTrans F base step0 hmn ≫ finTrans F base step0 hlm =
      finTrans F base step0 (hlm.trans hmn) := by
  induction n generalizing l m with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp hmn; obtain rfl : l = 0 := Nat.le_zero.mp hlm
    exact Category.id_comp _
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · rw [finTrans_refl, Category.id_comp]
    · have hmn' : m ≤ n := Nat.le_of_lt_succ hlt
      rw [finTrans_eq_finStep_comp F base step0 hmn' hmn, Category.assoc, ih hlm hmn',
        ← finTrans_eq_finStep_comp F base step0 (hlm.trans hmn')]
@[simp]
lemma finTrans_le_succ (n : ℕ) :
    finTrans F base step0 (Nat.le_succ n) = finStep F base step0 n := by
  rw [finTrans_eq_finStep_comp F base step0 (le_refl n) (Nat.le_succ n), finTrans_refl,
    Category.comp_id]

/-- Compatibility of a sequence with `finStep` implies compatibility with all `finTrans`. -/
lemma finTrans_apply_of_step (v : ∀ n : ℕ, finObj F base n)
    (hv : ∀ n : ℕ, finStep F base step0 n (v (n + 1)) = v n) :
    ∀ {m n : ℕ} (h : m ≤ n), finTrans F base step0 h (v n) = v m := by
  intro m n h
  induction n with
  | zero => obtain rfl : m = 0 := Nat.le_zero.mp h; rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact ConcreteCategory.congr_hom (finTrans_refl F base step0 _) (v _)
    · have hmn : m ≤ n := Nat.le_of_lt_succ hlt
      rw [finTrans_eq_finStep_comp F base step0 hmn h, types_comp_apply, hv n, ih hmn]

/-- Stage `ω` of the final sequence: projective limit in `Type u` of `finObj F base`. -/
@[expose]
def omegaLimit : Type u :=
  { val : ∀ n : ℕ, finObj F base n //
      ∀ m n (h : m ≤ n), finTrans F base step0 h (val n) = val m }

/-- Extensionality for `omegaLimit F base step0`. -/
@[ext]
theorem omegaLimit_ext {x y : omegaLimit F base step0} (h : ∀ n : ℕ, x.val n = y.val n) : x = y :=
  Subtype.ext (funext h)

/-- Canonical projection `omegaLimit F base step0 ⟶ finObj F base n` at stage `n : ℕ`. -/
@[expose]
def omegaProj (n : ℕ) : omegaLimit F base step0 ⟶ finObj F base n := ↾fun x ↦ x.val n
@[simp, grind =] lemma omegaProj_apply (n : ℕ) (x : omegaLimit F base step0) :
    omegaProj F base step0 n x = x.val n := rfl
@[reassoc (attr := simp)]
lemma omegaProj_comp_finTrans {m n : ℕ} (h : m ≤ n) :
    omegaProj F base step0 n ≫ finTrans F base step0 h = omegaProj F base step0 m :=
  TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun x ↦ x.property m n h
@[reassoc (attr := simp)]
lemma omegaProj_comp_finStep (n : ℕ) :
    omegaProj F base step0 (n + 1) ≫ finStep F base step0 n = omegaProj F base step0 n := by
  simpa using omegaProj_comp_finTrans F base step0 (Nat.le_succ n)

/-- Stages `ω + k` of the final sequence: `omegaPlusObj F base step0 0 = omegaLimit F base step0`
and `omegaPlusObj F base step0 (k + 1) = F.obj (omegaPlusObj F base step0 k)`. -/
@[expose]
def omegaPlusObj : ℕ → Type u
  | 0 => omegaLimit F base step0
  | k + 1 => F.obj (omegaPlusObj k)
@[simp, grind =] lemma omegaPlusObj_zero :
    omegaPlusObj F base step0 0 = omegaLimit F base step0 := rfl
@[simp, grind =] lemma omegaPlusObj_succ (k : ℕ) :
    omegaPlusObj F base step0 (k + 1) = F.obj (omegaPlusObj F base step0 k) := rfl

/-- One-step transition morphisms `omegaPlusObj F base step0 (k + 1) ⟶ omegaPlusObj F base step0 k`
starting from the canonical cone morphism `F.obj omegaLimit ⟶ omegaLimit` at `k = 0`. -/
@[expose]
def omegaPlusStep : ∀ k : ℕ, omegaPlusObj F base step0 (k + 1) ⟶ omegaPlusObj F base step0 k
  | 0 => ↾fun z ↦
    let z' : F.obj (omegaLimit F base step0) := z
    let v : ∀ n : ℕ, finObj F base n := fun n ↦ match n with
      | 0 => step0 (F.map (omegaProj F base step0 0) z')
      | n + 1 => F.map (omegaProj F base step0 n) z'
    ⟨v, fun _ _ h ↦ finTrans_apply_of_step F base step0 v (fun k ↦ by
        cases k with
        | zero => rfl
        | succ k =>
          change F.map (finStep F base step0 k) (F.map (omegaProj F base step0 (k + 1)) z') =
            F.map (omegaProj F base step0 k) z'
          rw [← types_map_comp_apply, omegaProj_comp_finStep]) h⟩
  | k + 1 => F.map (omegaPlusStep k)
@[simp, grind =] lemma omegaPlusStep_succ (k : ℕ) :
    omegaPlusStep F base step0 (k + 1) = F.map (omegaPlusStep F base step0 k) := rfl
@[grind =] lemma omegaPlusStep_zero_apply_zero (z : F.obj (omegaLimit F base step0)) :
    (omegaPlusStep F base step0 0 z).val 0 = step0 (F.map (omegaProj F base step0 0) z) := rfl
@[grind =] lemma omegaPlusStep_zero_apply_succ (z : F.obj (omegaLimit F base step0))
    (n : ℕ) : (omegaPlusStep F base step0 0 z).val (n + 1) =
        F.map (omegaProj F base step0 n) z := rfl
@[reassoc (attr := simp)] lemma omegaPlusStep_zero_comp_omegaProj_zero :
    omegaPlusStep F base step0 0 ≫ omegaProj F base step0 0 =
      F.map (omegaProj F base step0 0) ≫ step0 := rfl
@[reassoc (attr := simp)] lemma omegaPlusStep_zero_comp_omegaProj_succ (n : ℕ) :
    omegaPlusStep F base step0 0 ≫ omegaProj F base step0 (n + 1) =
      F.map (omegaProj F base step0 n) := rfl

/-- Transition morphisms `omegaPlusObj F base step0 k ⟶ omegaPlusObj F base step0 j` for `j ≤ k`,
without `eqToHom` or `cast`. -/
@[expose]
def omegaPlusTrans : ∀ {j k : ℕ}, j ≤ k →
    (omegaPlusObj F base step0 k ⟶ omegaPlusObj F base step0 j)
  | 0, 0, _ => 𝟙 (omegaLimit F base step0)
  | _ + 1, 0, h => False.elim (Nat.not_succ_le_zero _ h)
  | 0, k + 1, _ => omegaPlusStep F base step0 k ≫ omegaPlusTrans (Nat.zero_le k)
  | _ + 1, _ + 1, h => F.map (omegaPlusTrans (Nat.le_of_succ_le_succ h))
@[simp]
lemma omegaPlusTrans_refl (k : ℕ) :
    omegaPlusTrans F base step0 (le_refl k) = 𝟙 (omegaPlusObj F base step0 k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change F.map (omegaPlusTrans F base step0 (le_refl k)) = _; rw [ih, F.map_id]; rfl
lemma omegaPlusTrans_eq_step_comp {j k : ℕ} (hjk : j ≤ k) (h : j ≤ k + 1) :
    omegaPlusTrans F base step0 h =
      omegaPlusStep F base step0 k ≫ omegaPlusTrans F base step0 hjk := by
  induction k generalizing j with
  | zero => obtain rfl : j = 0 := Nat.le_zero.mp hjk; rfl
  | succ k ih =>
    cases j with
    | zero => rfl
    | succ j =>
      change F.map (omegaPlusTrans F base step0 (Nat.le_of_succ_le_succ h)) =
        F.map (omegaPlusStep F base step0 k) ≫
          F.map (omegaPlusTrans F base step0 (Nat.le_of_succ_le_succ hjk))
      rw [← F.map_comp, ih (Nat.le_of_succ_le_succ hjk)]
@[reassoc (attr := simp)]
lemma omegaPlusTrans_comp {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    omegaPlusTrans F base step0 hjk ≫ omegaPlusTrans F base step0 hij =
      omegaPlusTrans F base step0 (hij.trans hjk) := by
  induction k generalizing i j with
  | zero =>
    obtain rfl : j = 0 := Nat.le_zero.mp hjk; obtain rfl : i = 0 := Nat.le_zero.mp hij
    exact Category.id_comp _
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · rw [omegaPlusTrans_refl, Category.id_comp]
    · have hjk' : j ≤ k := Nat.le_of_lt_succ hlt
      rw [omegaPlusTrans_eq_step_comp F base step0 hjk' hjk, Category.assoc, ih hij hjk',
        ← omegaPlusTrans_eq_step_comp F base step0 (hij.trans hjk')]
@[simp]
lemma omegaPlusTrans_le_succ (k : ℕ) :
    omegaPlusTrans F base step0 (Nat.le_succ k) = omegaPlusStep F base step0 k := by
  rw [omegaPlusTrans_eq_step_comp F base step0 (le_refl k) (Nat.le_succ k),
    omegaPlusTrans_refl, Category.comp_id]

/-- Compatibility of a sequence with `omegaPlusStep` implies compatibility with all
`omegaPlusTrans`. -/
lemma omegaPlusTrans_apply_of_step (v : ∀ k : ℕ, omegaPlusObj F base step0 k)
    (hv : ∀ k : ℕ, omegaPlusStep F base step0 k (v (k + 1)) = v k) :
    ∀ {j k : ℕ} (h : j ≤ k), omegaPlusTrans F base step0 h (v k) = v j := by
  intro j k h
  induction k with
  | zero => obtain rfl : j = 0 := Nat.le_zero.mp h; rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact ConcreteCategory.congr_hom (omegaPlusTrans_refl F base step0 _) (v _)
    · have hjk : j ≤ k := Nat.le_of_lt_succ hlt
      rw [omegaPlusTrans_eq_step_comp F base step0 hjk h, types_comp_apply, hv k, ih hjk]

/-- Stage `2ω` of the final sequence: projective limit in `Type u` of `omegaPlusObj F base step0`.
-/
@[expose]
def twoOmegaLimit : Type u :=
  { val : ∀ k : ℕ, omegaPlusObj F base step0 k //
      ∀ j k (h : j ≤ k), omegaPlusTrans F base step0 h (val k) = val j }

/-- Extensionality for `twoOmegaLimit F base step0`. -/
@[ext]
theorem twoOmegaLimit_ext {x y : twoOmegaLimit F base step0} (h : ∀ k : ℕ, x.val k = y.val k) :
    x = y :=
  Subtype.ext (funext h)

/-- Canonical projection `twoOmegaLimit F base step0 ⟶ omegaPlusObj F base step0 k`. -/
@[expose]
def twoOmegaProj (k : ℕ) : twoOmegaLimit F base step0 ⟶ omegaPlusObj F base step0 k :=
  ↾fun x ↦ x.val k
@[simp, grind =] lemma twoOmegaProj_apply (k : ℕ) (x : twoOmegaLimit F base step0) :
    twoOmegaProj F base step0 k x = x.val k := rfl
@[reassoc (attr := simp)]
lemma twoOmegaProj_comp_omegaPlusTrans {j k : ℕ} (h : j ≤ k) :
    twoOmegaProj F base step0 k ≫ omegaPlusTrans F base step0 h = twoOmegaProj F base step0 j :=
  TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun x ↦ x.property j k h
@[reassoc (attr := simp)]
lemma twoOmegaProj_comp_omegaPlusStep (k : ℕ) :
    twoOmegaProj F base step0 (k + 1) ≫ omegaPlusStep F base step0 k =
      twoOmegaProj F base step0 k := by
  simpa using twoOmegaProj_comp_omegaPlusTrans F base step0 (Nat.le_succ k)

/-- Transition morphism `F.obj (twoOmegaLimit F base step0) ⟶ twoOmegaLimit F base step0` from
stage `2ω + 1` to stage `2ω`. -/
@[expose]
def twoOmegaStep : F.obj (twoOmegaLimit F base step0) ⟶ twoOmegaLimit F base step0 :=
  ↾fun z ↦
    let v : ∀ k : ℕ, omegaPlusObj F base step0 k := fun k ↦ match k with
      | 0 => omegaPlusStep F base step0 0 (F.map (twoOmegaProj F base step0 0) z)
      | k + 1 => F.map (twoOmegaProj F base step0 k) z
    ⟨v, fun _ _ h ↦ omegaPlusTrans_apply_of_step F base step0 v (fun k ↦ by
        cases k with
        | zero => rfl
        | succ k =>
          change F.map (omegaPlusStep F base step0 k)
              (F.map (twoOmegaProj F base step0 (k + 1)) z) =
            F.map (twoOmegaProj F base step0 k) z
          rw [← types_map_comp_apply, twoOmegaProj_comp_omegaPlusStep]) h⟩
@[simp, grind =] lemma twoOmegaStep_apply_zero (z : F.obj (twoOmegaLimit F base step0)) :
    (twoOmegaStep F base step0 z).val 0 =
      omegaPlusStep F base step0 0 (F.map (twoOmegaProj F base step0 0) z) := rfl
@[simp, grind =] lemma twoOmegaStep_apply_succ (z : F.obj (twoOmegaLimit F base step0))
    (k : ℕ) : (twoOmegaStep F base step0 z).val (k + 1) =
        F.map (twoOmegaProj F base step0 k) z := rfl
@[reassoc (attr := simp)] lemma twoOmegaStep_comp_twoOmegaProj_zero :
    twoOmegaStep F base step0 ≫ twoOmegaProj F base step0 0 =
      F.map (twoOmegaProj F base step0 0) ≫ omegaPlusStep F base step0 0 := rfl
@[reassoc (attr := simp)] lemma twoOmegaStep_comp_twoOmegaProj_succ (k : ℕ) :
    twoOmegaStep F base step0 ≫ twoOmegaProj F base step0 (k + 1) =
      F.map (twoOmegaProj F base step0 k) := rfl

namespace FinalSequence

/-- Object assignment of the projective final sequence indexed by `FinalStage`. -/
@[expose]
def obj : FinalStage → Type u
  | .fin n => finObj F base n
  | .omegaPlus k => omegaPlusObj F base step0 k
  | .twoOmega => twoOmegaLimit F base step0
  | .twoOmegaSucc => F.obj (twoOmegaLimit F base step0)
@[simp, grind =] lemma obj_fin (n : ℕ) : obj F base step0 (.fin n) = finObj F base n := rfl
@[simp, grind =] lemma obj_omegaPlus (k : ℕ) :
    obj F base step0 (.omegaPlus k) = omegaPlusObj F base step0 k := rfl
@[simp, grind =] lemma obj_twoOmega :
    obj F base step0 .twoOmega = twoOmegaLimit F base step0 := rfl
@[simp, grind =] lemma obj_twoOmegaSucc :
    obj F base step0 .twoOmegaSucc = F.obj (twoOmegaLimit F base step0) := rfl

/-- Contravariant transition morphisms `obj t ⟶ obj s` for `s ≤ t` in `FinalStage`. -/
@[expose]
def trans : ∀ {s t : FinalStage}, s ≤ t → (obj F base step0 t ⟶ obj F base step0 s)
  | .fin _, .fin _, h => finTrans F base step0 h
  | .fin n, .omegaPlus k, _ =>
    omegaPlusTrans F base step0 (Nat.zero_le k) ≫ omegaProj F base step0 n
  | .fin n, .twoOmega, _ => twoOmegaProj F base step0 0 ≫ omegaProj F base step0 n
  | .fin n, .twoOmegaSucc, _ =>
    twoOmegaStep F base step0 ≫ twoOmegaProj F base step0 0 ≫ omegaProj F base step0 n
  | .omegaPlus _, .fin _, h => False.elim h
  | .omegaPlus _, .omegaPlus _, h => omegaPlusTrans F base step0 h
  | .omegaPlus k, .twoOmega, _ => twoOmegaProj F base step0 k
  | .omegaPlus k, .twoOmegaSucc, _ => twoOmegaStep F base step0 ≫ twoOmegaProj F base step0 k
  | .twoOmega, .fin _, h | .twoOmega, .omegaPlus _, h => False.elim h
  | .twoOmega, .twoOmega, _ => 𝟙 (twoOmegaLimit F base step0)
  | .twoOmega, .twoOmegaSucc, _ => twoOmegaStep F base step0
  | .twoOmegaSucc, .fin _, h | .twoOmegaSucc, .omegaPlus _, h | .twoOmegaSucc, .twoOmega, h =>
    False.elim h
  | .twoOmegaSucc, .twoOmegaSucc, _ => 𝟙 (F.obj (twoOmegaLimit F base step0))

/-- Transition from any `s : FinalStage` to itself is the identity morphism. -/
@[simp]
theorem trans_refl (s : FinalStage) :
    trans F base step0 (le_refl s) = 𝟙 (obj F base step0 s) := by
  cases s with
  | fin n => exact finTrans_refl F base step0 n
  | omegaPlus k => exact omegaPlusTrans_refl F base step0 k
  | twoOmega | twoOmegaSucc => rfl

/-- Transition morphisms of `FinalSequence` are contravariantly functorial under composition. -/
@[reassoc (attr := simp)]
theorem trans_comp {r s t : FinalStage} (hrs : r ≤ s) (hst : s ≤ t) :
    trans F base step0 hst ≫ trans F base step0 hrs = trans F base step0 (hrs.trans hst) := by
  cases r with
  | fin _ => cases s with
    | fin _ => cases t with
      | fin _ => exact finTrans_comp F base step0 hrs hst
      | omegaPlus _ | twoOmega =>
        ext x; dsimp [trans]
        exact ConcreteCategory.congr_hom (omegaProj_comp_finTrans F base step0 hrs) _
      | twoOmegaSucc =>
        ext x; dsimp [trans]
        exact ConcreteCategory.congr_hom (omegaProj_comp_finTrans F base step0 hrs)
          (twoOmegaProj F base step0 0 (twoOmegaStep F base step0 x))
    | omegaPlus _ => cases t with
      | fin _ => exact False.elim hst
      | omegaPlus _ =>
        ext x; dsimp [trans]
        exact congrArg (omegaProj F base step0 _)
          (ConcreteCategory.congr_hom (omegaPlusTrans_comp F base step0 (Nat.zero_le _) hst) x)
      | twoOmega =>
        ext x; dsimp [trans]
        exact congrArg (omegaProj F base step0 _)
          (ConcreteCategory.congr_hom
            (twoOmegaProj_comp_omegaPlusTrans F base step0 (Nat.zero_le _)) x)
      | twoOmegaSucc =>
        ext x; dsimp [trans]
        exact congrArg (omegaProj F base step0 _)
          (ConcreteCategory.congr_hom
            (twoOmegaProj_comp_omegaPlusTrans F base step0 (Nat.zero_le _))
            (twoOmegaStep F base step0 x))
    | twoOmega => cases t with
      | fin _ | omegaPlus _ => exact False.elim hst
      | twoOmega => exact Category.id_comp _
      | twoOmegaSucc => rfl
    | twoOmegaSucc => cases t with
      | fin _ | omegaPlus _ | twoOmega => exact False.elim hst
      | twoOmegaSucc => exact Category.id_comp _
  | omegaPlus _ => cases s with
    | fin _ => exact False.elim hrs
    | omegaPlus _ => cases t with
      | fin _ => exact False.elim hst
      | omegaPlus _ => exact omegaPlusTrans_comp F base step0 hrs hst
      | twoOmega => exact twoOmegaProj_comp_omegaPlusTrans F base step0 hrs
      | twoOmegaSucc => dsimp [trans]; rw [Category.assoc, twoOmegaProj_comp_omegaPlusTrans]
    | twoOmega => cases t with
      | fin _ | omegaPlus _ => exact False.elim hst
      | twoOmega => exact Category.id_comp _
      | twoOmegaSucc => rfl
    | twoOmegaSucc => cases t with
      | fin _ | omegaPlus _ | twoOmega => exact False.elim hst
      | twoOmegaSucc => exact Category.id_comp _
  | twoOmega => cases s with
    | fin _ | omegaPlus _ => exact False.elim hrs
    | twoOmega => cases t with
      | fin _ | omegaPlus _ => exact False.elim hst
      | twoOmega | twoOmegaSucc => exact Category.comp_id _
    | twoOmegaSucc => cases t with
      | fin _ | omegaPlus _ | twoOmega => exact False.elim hst
      | twoOmegaSucc => exact Category.id_comp _
  | twoOmegaSucc => cases s with
    | fin _ | omegaPlus _ | twoOmega => exact False.elim hrs
    | twoOmegaSucc => cases t with
      | fin _ | omegaPlus _ | twoOmega => exact False.elim hst
      | twoOmegaSucc => exact Category.id_comp _

end FinalSequence

end ProjectiveFinalSequence

section WorrellTheorem

/-- **Trnková's Intersection Lemma**: for any endofunctor `F : Type u ⥤ Type u` and subsets
`A, B : Set X` with `(A ∩ B).Nonempty`, every `θ : F.obj X` factoring through both `A ↪ X` and
`B ↪ X` factors through `(A ∩ B) ↪ X`. -/
theorem mem_range_map_inter_of_nonempty (F : Type u ⥤ Type u) {X : Type u} {A B : Set X}
    (hne : (A ∩ B).Nonempty) {θ : F.obj X}
    (hA : θ ∈ Set.range (F.map (↾(Subtype.val : ↥A → X))))
    (hB : θ ∈ Set.range (F.map (↾(Subtype.val : ↥B → X)))) :
    θ ∈ Set.range (F.map (↾(Subtype.val : ↥(A ∩ B) → X))) := by
  classical
  obtain ⟨x₀, hx₀A, hx₀B⟩ := hne
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  let ιA : ↥A ⟶ X := ↾Subtype.val
  let ιB : ↥B ⟶ X := ↾Subtype.val
  let ιAB : ↥(A ∩ B) ⟶ X := ↾Subtype.val
  let j : ↥(A ∩ B) ⟶ ↥A := ↾fun z ↦ ⟨z.val, z.property.1⟩
  let r : X ⟶ ↥A := ↾fun x ↦ if hx : x ∈ A then ⟨x, hx⟩ else ⟨x₀, hx₀A⟩
  let g : ↥B ⟶ ↥(A ∩ B) :=
    ↾fun y ↦ if hy : y.val ∈ A then ⟨y.val, hy, y.property⟩ else ⟨x₀, hx₀A, hx₀B⟩
  have hrA : ιA ≫ r = 𝟙 ↥A :=
    TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun y ↦ dite_eq_left y.property
  have hrg : ιB ≫ r = g ≫ j := by
    ext y; by_cases hy : y.val ∈ A <;> simp [ιB, r, g, j, hy]
  have ha' : F.map j (F.map g b) = a := by
    rw [← types_map_comp_apply g j b, ← hrg, types_map_comp_apply ιB r b, hb, ← ha,
      ← types_map_comp_apply ιA r a, hrA, F.map_id, types_id_apply]
  refine ⟨F.map g b, ?_⟩
  rw [show (↾(Subtype.val : ↥(A ∩ B) → X)) = j ≫ ιA from rfl, types_map_comp_apply j ιA, ha', ha]

private lemma injective_map_of_injective_of_nonempty (F : Type u ⥤ Type u) {A B : Type u}
    [Nonempty A] {f : A ⟶ B} (hf : Function.Injective f) :
    Function.Injective (F.map f) := by
  classical
  intro x y hxy
  let r : B ⟶ A := ↾Function.invFun f
  have hr : f ≫ r = 𝟙 A := by ext a; exact Function.leftInverse_invFun hf a
  have h1 : F.map (f ≫ r) x = F.map (f ≫ r) y := by
    rw [types_map_comp_apply f r x, hxy, ← types_map_comp_apply f r y]
  rwa [hr, F.map_id, types_id_apply, types_id_apply] at h1

private lemma exists_nat_proj_injOn {obj : ℕ → Type u}
    (trans : ∀ {m n : ℕ}, m ≤ n → (obj n ⟶ obj m))
    {L : Type u} (proj : ∀ n : ℕ, L ⟶ obj n)
    (hproj : ∀ {m n : ℕ} (h : m ≤ n), proj n ≫ trans h = proj m)
    (hext : ∀ x y : L, (∀ n : ℕ, proj n x = proj n y) → x = y)
    (s : Finset L) :
    ∃ N : ℕ, Set.InjOn (proj N) (s : Set L) := by
  classical
  have hsep : ∀ P : Finset (L × L), (∀ p ∈ P, p.1 ≠ p.2) →
      ∃ N : ℕ, ∀ p ∈ P, proj N p.1 ≠ proj N p.2 := by
    intro P; induction P using Finset.induction with
    | empty => intro _; exact ⟨0, fun _ hp ↦ False.elim (Finset.notMem_empty _ hp)⟩
    | @insert p Q _ ih =>
      intro hPQ
      obtain ⟨N₁, hN₁⟩ := ih fun q hq ↦ hPQ q (Finset.mem_insert_of_mem hq)
      have hex : ∃ n : ℕ, proj n p.1 ≠ proj n p.2 := by
        by_contra! hall; exact hPQ p (Finset.mem_insert_self p Q) (hext p.1 p.2 hall)
      obtain ⟨n, hn⟩ := hex
      refine ⟨max N₁ n, fun q hq hEq ↦ ?_⟩
      rcases Finset.mem_insert.mp hq with rfl | hqQ
      · exact hn (by have hle := le_max_right N₁ n; rw [← ConcreteCategory.congr_hom
          (hproj hle) q.1, types_comp_apply, hEq, ← types_comp_apply (proj _) (trans hle),
          ConcreteCategory.congr_hom (hproj hle) q.2])
      · exact hN₁ q hqQ (by have hle := le_max_left N₁ n; rw [← ConcreteCategory.congr_hom
          (hproj hle) q.1, types_comp_apply, hEq, ← types_comp_apply (proj _) (trans hle),
          ConcreteCategory.congr_hom (hproj hle) q.2])
  let P : Finset (L × L) := (s ×ˢ s).filter fun p ↦ p.1 ≠ p.2
  obtain ⟨N, hN⟩ := hsep P fun _ hp ↦ (Finset.mem_filter.mp hp).2
  refine ⟨N, fun a ha b hb hab ↦ ?_⟩; by_contra hne
  exact hN (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hne⟩) hab

private lemma eq_of_mem_range_map_injOn {F : Type u ⥤ Type u} {L B : Type u}
    (f : L ⟶ B) (s : Finset L) (hs : s.Nonempty) (hinj : Set.InjOn f (s : Set L))
    {x y : F.obj L}
    (hx : x ∈ Set.range (F.map (↾(Subtype.val : ↥(s : Set L) → L))))
    (hy : y ∈ Set.range (F.map (↾(Subtype.val : ↥(s : Set L) → L))))
    (hxy : F.map f x = F.map f y) : x = y := by
  classical
  obtain ⟨x₀, hx₀⟩ := hx; obtain ⟨y₀, hy₀⟩ := hy
  let ιs : ↥(s : Set L) ⟶ L := ↾Subtype.val
  have hg_inj : Function.Injective (fun a : ↥(s : Set L) ↦ f a.val) :=
    fun a₁ a₂ h ↦ Subtype.ext (hinj a₁.property a₂.property h)
  obtain ⟨z₀, hz₀⟩ := hs; have hne : Nonempty ↥(s : Set L) := ⟨⟨z₀, hz₀⟩⟩
  have hx₀y₀ : x₀ = y₀ := by
    apply injective_map_of_injective_of_nonempty F (f := ιs ≫ f) hg_inj
    rw [types_map_comp_apply ιs f x₀, hx₀, types_map_comp_apply ιs f y₀, hy₀, hxy]
  rw [← hx₀, ← hy₀, hx₀y₀]

private lemma mem_range_map_of_subset {F : Type u ⥤ Type u} {X : Type u} {s t : Finset X}
    (hst : s ⊆ t) {θ : F.obj X}
    (h : θ ∈ Set.range (F.map (↾(Subtype.val : ↥(s : Set X) → X)))) :
    θ ∈ Set.range (F.map (↾(Subtype.val : ↥(t : Set X) → X))) := by
  obtain ⟨θ₀, hθ₀⟩ := h; let inc : ↥(s : Set X) ⟶ ↥(t : Set X) := ↾fun a ↦ ⟨a.val, hst a.property⟩
  refine ⟨F.map inc θ₀, ?_⟩; rw [← types_map_comp_apply inc _ θ₀]; exact hθ₀

/-- If `F.obj PEmpty` is nonempty, then `omegaLimit F base step0` is nonempty via a compatible
cone from `PEmpty`. -/
theorem nonempty_omegaLimit_of_nonempty_pempty (F : Type u ⥤ Type u) (base : Type u)
    (step0 : F.obj base ⟶ base) (hne : Nonempty (F.obj PEmpty.{u + 1})) :
    Nonempty (omegaLimit F base step0) := by
  obtain ⟨w⟩ := hne
  let v : ∀ n : ℕ, finObj F base n := fun n ↦ match n with
    | 0 => step0 (F.map (↾PEmpty.elim) w) | _ + 1 => F.map (↾PEmpty.elim) w
  refine ⟨⟨v, fun m n h ↦ finTrans_apply_of_step F base step0 v (fun k ↦ ?_) h⟩⟩
  cases k with
  | zero => rfl
  | succ k =>
    change F.map (finStep F base step0 k) (F.map (↾PEmpty.elim) w) = F.map (↾PEmpty.elim) w
    have hcomp : (↾(PEmpty.elim : PEmpty.{u + 1} → finObj F base (k + 1))) ≫
        finStep F base step0 k = ↾PEmpty.elim := by ext ⟨⟩
    rw [← types_map_comp_apply _ (finStep F base step0 k) w, hcomp]

/-- When `F : Type u ⥤ Type u` has finite support, `omegaPlusStep F base step0 0` is injective. -/
theorem injective_omegaPlusStep_zero (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    (base : Type u) (step0 : F.obj base ⟶ base) :
    Function.Injective (omegaPlusStep F base step0 0) := by
  classical
  intro x y hxy; dsimp only [omegaPlusObj] at x y
  by_cases hne : Nonempty (omegaLimit F base step0)
  · obtain ⟨z₀⟩ := hne
    obtain ⟨s₁, hx₁⟩ := (Functor.hasFiniteSupport_def F).mp hF (omegaLimit F base step0) x
    obtain ⟨s₂, hy₂⟩ := (Functor.hasFiniteSupport_def F).mp hF (omegaLimit F base step0) y
    let s : Finset (omegaLimit F base step0) := insert z₀ (s₁ ∪ s₂)
    obtain ⟨N, hN⟩ := exists_nat_proj_injOn (finTrans F base step0) (omegaProj F base step0)
      (fun h ↦ omegaProj_comp_finTrans F base step0 h) (fun _ _ ↦ omegaLimit_ext F base step0) s
    have hproj : F.map (omegaProj F base step0 N) x = F.map (omegaProj F base step0 N) y := by
      have h1 := congrArg (fun z : omegaLimit F base step0 ↦ z.val (N + 1)) hxy
      exact (omegaPlusStep_zero_apply_succ F base step0 x N).symm.trans
        (h1.trans (omegaPlusStep_zero_apply_succ F base step0 y N))
    exact eq_of_mem_range_map_injOn (omegaProj F base step0 N) s ⟨z₀, Finset.mem_insert_self _ _⟩
      hN (mem_range_map_of_subset (Finset.subset_insert _ _ |>.trans' Finset.subset_union_left) hx₁)
      (mem_range_map_of_subset (Finset.subset_insert _ _ |>.trans' Finset.subset_union_right) hy₂)
      hproj
  · exact False.elim (hne ⟨omegaPlusStep F base step0 0 x⟩)

/-- When `F : Type u ⥤ Type u` has finite support, every transition map
`omegaPlusStep F base step0 k` above `ω` is injective. -/
theorem injective_omegaPlusStep (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    (base : Type u) (step0 : F.obj base ⟶ base) (k : ℕ) :
    Function.Injective (omegaPlusStep F base step0 k) := by
  induction k with
  | zero => exact injective_omegaPlusStep_zero F hF base step0
  | succ k ih =>
    intro x y hxy; dsimp only [omegaPlusObj] at x y
    have hne : Nonempty (omegaPlusObj F base step0 (k + 1)) :=
      ⟨omegaPlusStep F base step0 (k + 1) x⟩
    rw [omegaPlusStep_succ] at hxy; exact injective_map_of_injective_of_nonempty F ih hxy

private lemma injective_omegaPlusTrans_zero (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    (base : Type u) (step0 : F.obj base ⟶ base) (k : ℕ) :
    Function.Injective (omegaPlusTrans F base step0 (Nat.zero_le k)) := by
  induction k with
  | zero => exact Function.injective_id
  | succ k ih => intro x y hxy; exact injective_omegaPlusStep F hF base step0 k (ih hxy)

/-- When `F : Type u ⥤ Type u` has finite support, `twoOmegaStep F base step0` is injective. -/
theorem injective_twoOmegaStep (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    (base : Type u) (step0 : F.obj base ⟶ base) :
    Function.Injective (twoOmegaStep F base step0) := by
  classical
  intro x y hxy
  let z₀ : twoOmegaLimit F base step0 := twoOmegaStep F base step0 x
  obtain ⟨s₁, hx₁⟩ := (Functor.hasFiniteSupport_def F).mp hF (twoOmegaLimit F base step0) x
  obtain ⟨s₂, hy₂⟩ := (Functor.hasFiniteSupport_def F).mp hF (twoOmegaLimit F base step0) y
  let s : Finset (twoOmegaLimit F base step0) := insert z₀ (s₁ ∪ s₂)
  obtain ⟨K, hK⟩ := exists_nat_proj_injOn (omegaPlusTrans F base step0)
    (twoOmegaProj F base step0) (fun h ↦ twoOmegaProj_comp_omegaPlusTrans F base step0 h)
    (fun _ _ ↦ twoOmegaLimit_ext F base step0) s
  have hproj : F.map (twoOmegaProj F base step0 K) x = F.map (twoOmegaProj F base step0 K) y := by
    have h1 := congrArg (fun z : twoOmegaLimit F base step0 ↦ z.val (K + 1)) hxy
    simpa [twoOmegaStep_apply_succ] using h1
  exact eq_of_mem_range_map_injOn (twoOmegaProj F base step0 K) s ⟨z₀, Finset.mem_insert_self _ _⟩
    hK (mem_range_map_of_subset (Finset.subset_insert _ _ |>.trans' Finset.subset_union_left) hx₁)
    (mem_range_map_of_subset (Finset.subset_insert _ _ |>.trans' Finset.subset_union_right) hy₂)
    hproj

/-- When `F : Type u ⥤ Type u` has finite support, `twoOmegaStep F base step0` is surjective. -/
theorem surjective_twoOmegaStep (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    (base : Type u) (step0 : F.obj base ⟶ base) :
    Function.Surjective (twoOmegaStep F base step0) := by
  classical
  intro z
  let θ : F.obj (omegaLimit F base step0) := z.val 1
  obtain ⟨s₀, hθs₀⟩ := (Functor.hasFiniteSupport_def F).mp hF (omegaLimit F base step0) θ
  let s : Finset (omegaLimit F base step0) := insert (z.val 0) s₀
  have hθs : θ ∈ Set.range (F.map (↾(Subtype.val : ↥(s : Set _) → omegaLimit F base step0))) :=
    mem_range_map_of_subset (Finset.subset_insert _ _) hθs₀
  let R (k : ℕ) : Set (omegaLimit F base step0) :=
    Set.range (omegaPlusTrans F base step0 (Nat.zero_le k))
  let S (k : ℕ) : Finset (omegaLimit F base step0) := s.filter (· ∈ R k)
  have hS_anti_le : ∀ {j k : ℕ}, j ≤ k → S k ⊆ S j := fun hjk a ha ↦ by
    rw [Finset.mem_filter] at ha ⊢; obtain ⟨y, hy⟩ := ha.2
    exact ⟨ha.1, omegaPlusTrans F base step0 hjk y, by
      rw [← types_comp_apply (omegaPlusTrans F base step0 hjk)
        (omegaPlusTrans F base step0 (Nat.zero_le _)), omegaPlusTrans_comp, hy]⟩
  let cardSet : Set ℕ := { n : ℕ | ∃ k : ℕ, (S k).card = n }
  have hcard_ne : cardSet.Nonempty := ⟨(S 0).card, 0, rfl⟩
  let m : ℕ := Nat.find hcard_ne
  obtain ⟨K, hKcard⟩ : ∃ k : ℕ, (S k).card = m := Nat.find_spec hcard_ne
  have hS_stab : ∀ k : ℕ, S K ⊆ S k := fun k ↦ by
    rcases le_or_gt k K with hkK | hKk
    · exact hS_anti_le hkK
    · rw [Finset.eq_of_subset_of_card_le (hS_anti_le hKk.le)
        (hKcard ▸ Nat.find_min' hcard_ne ⟨k, rfl⟩)]
  have hSK_in_R : ∀ x ∈ S K, ∀ k : ℕ, x ∈ R k :=
    fun x hx k ↦ (Finset.mem_filter.mp (hS_stab k hx)).2
  let liftVal (x : ↥(S K : Set (omegaLimit F base step0))) (k : ℕ) :
      omegaPlusObj F base step0 k := Classical.choose (hSK_in_R x.val x.property k)
  have hliftVal_spec (x : ↥(S K : Set (omegaLimit F base step0))) (k : ℕ) :
      omegaPlusTrans F base step0 (Nat.zero_le k) (liftVal x k) = x.val :=
    Classical.choose_spec (hSK_in_R x.val x.property k)
  have hliftVal_compat (x : ↥(S K : Set (omegaLimit F base step0))) :
      ∀ j k (h : j ≤ k), omegaPlusTrans F base step0 h (liftVal x k) = liftVal x j := by
    intro j k h; apply injective_omegaPlusTrans_zero F hF base step0 j
    rw [← types_comp_apply (omegaPlusTrans F base step0 h)
      (omegaPlusTrans F base step0 (Nat.zero_le j)), omegaPlusTrans_comp,
      hliftVal_spec x k, hliftVal_spec x j]
  let lift : ↥(S K : Set (omegaLimit F base step0)) ⟶ twoOmegaLimit F base step0 :=
    ↾fun x ↦ ⟨liftVal x, hliftVal_compat x⟩
  have hlift_proj : lift ≫ twoOmegaProj F base step0 0 = ↾Subtype.val := by
    ext x; exact hliftVal_spec x 0
  have hθR : θ ∈ Set.range (F.map (↾(Subtype.val : ↥(R K) → omegaLimit F base step0))) := by
    let e : omegaPlusObj F base step0 K ⟶ ↥(R K) :=
      ↾fun y ↦ ⟨omegaPlusTrans F base step0 (Nat.zero_le K) y, y, rfl⟩
    refine ⟨F.map e (z.val (K + 1)), ?_⟩
    rw [← types_map_comp_apply e (↾(Subtype.val : ↥(R K) → _)) (z.val (K + 1))]
    exact z.property 1 (K + 1) (Nat.succ_le_succ (Nat.zero_le K))
  have hz0_inter : z.val 0 ∈ (s : Set (omegaLimit F base step0)) ∩ R K :=
    ⟨Finset.mem_insert_self _ _, z.val K, z.property 0 K (Nat.zero_le K)⟩
  have hθ_inter :
      θ ∈ Set.range (F.map (↾(Subtype.val : ↥((s : Set _) ∩ R K) → omegaLimit F base step0))) :=
    mem_range_map_inter_of_nonempty F ⟨z.val 0, hz0_inter⟩ hθs hθR
  have hSK_set : ((s : Set (omegaLimit F base step0)) ∩ R K) = (S K : Set _) := by
    ext x; simp [S]
  rw [hSK_set] at hθ_inter
  obtain ⟨θ₀, hθ₀⟩ := hθ_inter
  have hstep : ∀ k : ℕ, F.map (twoOmegaProj F base step0 k) (F.map lift θ₀) = z.val (k + 1) := by
    intro k; have hne_k : Nonempty (omegaPlusObj F base step0 k) := ⟨z.val k⟩
    apply injective_map_of_injective_of_nonempty F (injective_omegaPlusTrans_zero F hF base step0 k)
    have hlift_val : F.map (twoOmegaProj F base step0 0) (F.map lift θ₀) = θ := by
      rw [← types_map_comp_apply lift (twoOmegaProj F base step0 0) θ₀]
      exact (congrArg (fun φ ↦ F.map φ θ₀) hlift_proj).trans hθ₀
    rw [← types_map_comp_apply (twoOmegaProj F base step0 k)
        (omegaPlusTrans F base step0 (Nat.zero_le k)) (F.map lift θ₀),
      twoOmegaProj_comp_omegaPlusTrans, hlift_val]
    exact (z.property 1 (k + 1) (Nat.succ_le_succ (Nat.zero_le k))).symm
  refine ⟨F.map lift θ₀, twoOmegaLimit_ext F base step0 fun k ↦ ?_⟩
  cases k with
  | zero => rw [twoOmegaStep_apply_zero, hstep 0]; exact z.property 0 1 (Nat.zero_le 1)
  | succ k => rw [twoOmegaStep_apply_succ]; exact hstep k

/-- **Worrell's Theorem (2005)**: for any endofunctor `F : Type u ⥤ Type u` with finite support,
`twoOmegaStep F base step0` is an isomorphism. -/
theorem isIso_twoOmegaStep (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    (base : Type u) (step0 : F.obj base ⟶ base) :
    IsIso (twoOmegaStep F base step0) := by
  let e : F.obj (twoOmegaLimit F base step0) ≃ twoOmegaLimit F base step0 :=
    Equiv.ofBijective (twoOmegaStep F base step0)
      ⟨injective_twoOmegaStep F hF base step0, surjective_twoOmegaStep F hF base step0⟩
  refine ⟨⟨↾e.symm, ?_, ?_⟩⟩
  · ext z; exact e.symm_apply_apply z
  · apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext z; exact e.apply_symm_apply z

/-- Coalgebra on `twoOmegaLimit F base step0` obtained by inverting `twoOmegaStep F base step0`
when `F` has finite support. -/
@[expose]
noncomputable def twoOmegaCoalgebra (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    (base : Type u) (step0 : F.obj base ⟶ base) : Endofunctor.Coalgebra F where
  V := twoOmegaLimit F base step0
  str :=
    have : IsIso (twoOmegaStep F base step0) := isIso_twoOmegaStep F hF base step0
    inv (twoOmegaStep F base step0)

section Anamorphism

variable {F : Type u ⥤ Type u} {base : Type u} {step0 : F.obj base ⟶ base}
variable (c : Endofunctor.Coalgebra F) (init : c.V ⟶ base)

/-- Finite-stage cone maps `c.V ⟶ finObj F base n` induced by `c` and `init : c.V ⟶ base`. -/
@[expose]
def toFin : ∀ n : ℕ, c.V ⟶ finObj F base n
  | 0 => init
  | n + 1 => c.str ≫ F.map (toFin n)

private lemma toFin_comp_finStep (hinit : c.str ≫ F.map init ≫ step0 = init) (n : ℕ) :
    toFin c init (n + 1) ≫ finStep F base step0 n = toFin c init n := by
  induction n with
  | zero => simpa [toFin] using hinit
  | succ n ih =>
    change (c.str ≫ F.map (toFin c init (n + 1))) ≫ F.map (finStep F base step0 n) =
      c.str ≫ F.map (toFin c init n)
    rw [Category.assoc, ← F.map_comp, ih]

/-- Compatibility of `toFin c init` with `finTrans` under `c.str ≫ F.map init ≫ step0 = init`. -/
lemma toFin_comp_finTrans (hinit : c.str ≫ F.map init ≫ step0 = init)
    {m n : ℕ} (h : m ≤ n) :
    toFin c init n ≫ finTrans F base step0 h = toFin c init m := by
  ext x
  exact finTrans_apply_of_step F base step0 (fun k ↦ toFin c init k x)
    (fun k ↦ ConcreteCategory.congr_hom (toFin_comp_finStep c init hinit k) x) h

/-- Canonical cone map `c.V ⟶ omegaLimit F base step0` induced by `c` and `init`. -/
@[expose]
def toOmega (hinit : c.str ≫ F.map init ≫ step0 = init) :
    c.V ⟶ omegaLimit F base step0 :=
  ↾fun x ↦
    ⟨fun n ↦ toFin c init n x,
      fun _ _ h ↦ ConcreteCategory.congr_hom (toFin_comp_finTrans c init hinit h) x⟩

@[simp]
private lemma toOmega_comp_omegaProj (hinit : c.str ≫ F.map init ≫ step0 = init) (n : ℕ) :
    toOmega c init hinit ≫ omegaProj F base step0 n = toFin c init n := rfl

private lemma str_comp_map_toOmega_comp_step (hinit : c.str ≫ F.map init ≫ step0 = init) :
    c.str ≫ F.map (toOmega c init hinit) ≫ omegaPlusStep F base step0 0 = toOmega c init hinit := by
  ext x
  apply omegaLimit_ext; intro n
  cases n with
  | zero =>
    change step0 (F.map (omegaProj F base step0 0) (F.map (toOmega c init hinit) (c.str x))) =
      init x
    rw [← types_map_comp_apply (toOmega c init hinit) (omegaProj F base step0 0) (c.str x),
      toOmega_comp_omegaProj]
    exact ConcreteCategory.congr_hom hinit x
  | succ n =>
    change F.map (omegaProj F base step0 n) (F.map (toOmega c init hinit) (c.str x)) =
      (c.str ≫ F.map (toFin c init n)) x
    rw [← types_map_comp_apply (toOmega c init hinit) (omegaProj F base step0 n) (c.str x),
      toOmega_comp_omegaProj]
    rfl

/-- Cone maps `c.V ⟶ omegaPlusObj F base step0 k` above `ω` induced by `c` and `init`. -/
@[expose]
def toOmegaPlus (hinit : c.str ≫ F.map init ≫ step0 = init) :
    ∀ k : ℕ, c.V ⟶ omegaPlusObj F base step0 k
  | 0 => toOmega c init hinit
  | k + 1 => c.str ≫ F.map (toOmegaPlus hinit k)

private lemma toOmegaPlus_comp_step (hinit : c.str ≫ F.map init ≫ step0 = init) (k : ℕ) :
    toOmegaPlus c init hinit (k + 1) ≫ omegaPlusStep F base step0 k =
      toOmegaPlus c init hinit k := by
  induction k with
  | zero => ext x; exact ConcreteCategory.congr_hom (str_comp_map_toOmega_comp_step c init hinit) x
  | succ k ih =>
    ext x
    have hcomp : F.map (omegaPlusStep F base step0 k)
          (F.map (toOmegaPlus c init hinit (k + 1)) (c.str x)) =
        F.map (toOmegaPlus c init hinit (k + 1) ≫
          omegaPlusStep F base step0 k) (c.str x) :=
      (types_map_comp_apply (toOmegaPlus c init hinit (k + 1)) (omegaPlusStep F base step0 k)
        (c.str x)).symm
    change F.map (omegaPlusStep F base step0 k)
        (F.map (toOmegaPlus c init hinit (k + 1)) (c.str x)) =
      F.map (toOmegaPlus c init hinit k) (c.str x)
    rw [hcomp, ih]

/-- Compatibility of `toOmegaPlus c init hinit` with `omegaPlusTrans`. -/
lemma toOmegaPlus_comp_trans (hinit : c.str ≫ F.map init ≫ step0 = init)
    {j k : ℕ} (h : j ≤ k) :
    toOmegaPlus c init hinit k ≫ omegaPlusTrans F base step0 h = toOmegaPlus c init hinit j := by
  ext x
  exact omegaPlusTrans_apply_of_step F base step0 (fun l ↦ toOmegaPlus c init hinit l x)
    (fun l ↦ ConcreteCategory.congr_hom (toOmegaPlus_comp_step c init hinit l) x) h

/-- Canonical map `c.V ⟶ twoOmegaLimit F base step0` induced by `c` and `init`. -/
@[expose]
def toTwoOmega (hinit : c.str ≫ F.map init ≫ step0 = init) :
    c.V ⟶ twoOmegaLimit F base step0 :=
  ↾fun x ↦
    ⟨fun k ↦ toOmegaPlus c init hinit k x,
      fun _ _ h ↦ ConcreteCategory.congr_hom (toOmegaPlus_comp_trans c init hinit h) x⟩

@[simp]
private lemma toTwoOmega_comp_twoOmegaProj (hinit : c.str ≫ F.map init ≫ step0 = init)
    (k : ℕ) :
    toTwoOmega c init hinit ≫ twoOmegaProj F base step0 k = toOmegaPlus c init hinit k := rfl

private lemma str_comp_map_toTwoOmega_comp_step (hinit : c.str ≫ F.map init ≫ step0 = init) :
    c.str ≫ F.map (toTwoOmega c init hinit) ≫ twoOmegaStep F base step0 =
      toTwoOmega c init hinit := by
  ext x k
  cases k with
  | zero =>
    change omegaPlusStep F base step0 0
        (F.map (twoOmegaProj F base step0 0) (F.map (toTwoOmega c init hinit) (c.str x))) =
      toOmega c init hinit x
    rw [← types_map_comp_apply (toTwoOmega c init hinit) (twoOmegaProj F base step0 0) (c.str x),
      toTwoOmega_comp_twoOmegaProj]
    exact ConcreteCategory.congr_hom (str_comp_map_toOmega_comp_step c init hinit) x
  | succ k =>
    change F.map (twoOmegaProj F base step0 k) (F.map (toTwoOmega c init hinit) (c.str x)) =
      (c.str ≫ F.map (toOmegaPlus c init hinit k)) x
    rw [← types_map_comp_apply (toTwoOmega c init hinit) (twoOmegaProj F base step0 k) (c.str x),
      toTwoOmega_comp_twoOmegaProj]
    rfl

end Anamorphism

/-- Universal coalgebra morphism (anamorphism) from any coalgebra `c : Endofunctor.Coalgebra F`
equipped with `init : c.V ⟶ base` satisfying `c.str ≫ F.map init ≫ step0 = init` into
`twoOmegaCoalgebra F hF base step0`. -/
@[expose]
noncomputable def anamorphism (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    (base : Type u) (step0 : F.obj base ⟶ base)
    (c : Endofunctor.Coalgebra F) (init : c.V ⟶ base)
    (hinit : c.str ≫ F.map init ≫ step0 = init) :
    c ⟶ twoOmegaCoalgebra F hF base step0 where
  f := toTwoOmega c init hinit
  h := by
    have : IsIso (twoOmegaStep F base step0) := isIso_twoOmegaStep F hF base step0
    change c.str ≫ F.map (toTwoOmega c init hinit) =
      toTwoOmega c init hinit ≫ inv (twoOmegaStep F base step0)
    rw [IsIso.eq_comp_inv]
    simpa [Category.assoc] using str_comp_map_toTwoOmega_comp_step c init hinit

/-- Uniqueness of the anamorphism into `twoOmegaCoalgebra F hF base step0` among coalgebra
morphisms agreeing on `init : c.V ⟶ base`. -/
theorem anamorphism_unique (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    (base : Type u) (step0 : F.obj base ⟶ base)
    (c : Endofunctor.Coalgebra F) (init : c.V ⟶ base)
    (hinit : c.str ≫ F.map init ≫ step0 = init)
    (φ : c ⟶ twoOmegaCoalgebra F hF base step0)
    (hφ0 : φ.f ≫ twoOmegaProj F base step0 0 ≫ omegaProj F base step0 0 = init) :
    φ = anamorphism F hF base step0 c init hinit := by
  have : IsIso (twoOmegaStep F base step0) := isIso_twoOmegaStep F hF base step0
  let g : c.V ⟶ twoOmegaLimit F base step0 := φ.f
  have hg_str : ∀ x : c.V, twoOmegaStep F base step0 (F.map g (c.str x)) = g x := by
    intro x
    have h1 : c.str ≫ F.map g = g ≫ inv (twoOmegaStep F base step0) := φ.h
    have h2 : c.str ≫ F.map g ≫ twoOmegaStep F base step0 = g := by
      rw [← Category.assoc, h1, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [← types_comp_apply (F.map g) (twoOmegaStep F base step0), ← types_comp_apply c.str _, h2]
  have hfin : ∀ n : ℕ, g ≫ twoOmegaProj F base step0 0 ≫ omegaProj F base step0 n =
      toFin c init n := by
    intro n
    induction n with
    | zero => exact hφ0
    | succ n ih =>
      apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext x
      let g₀ : c.V ⟶ omegaLimit F base step0 := g ≫ twoOmegaProj F base step0 0
      have hcoord : ((twoOmegaStep F base step0 (F.map g (c.str x))).val 0).val (n + 1) =
          F.map (omegaProj F base step0 n)
            (F.map (twoOmegaProj F base step0 0) (F.map g (c.str x))) := rfl
      have hcomp1 : F.map (twoOmegaProj F base step0 0) (F.map g (c.str x)) =
          F.map g₀ (c.str x) :=
        (types_map_comp_apply g (twoOmegaProj F base step0 0) (c.str x)).symm
      have hcomp2 : F.map (omegaProj F base step0 n) (F.map g₀ (c.str x)) =
          F.map (g₀ ≫ omegaProj F base step0 n) (c.str x) :=
        (types_map_comp_apply g₀ (omegaProj F base step0 n) (c.str x)).symm
      have hassoc : g₀ ≫ omegaProj F base step0 n =
          g ≫ twoOmegaProj F base step0 0 ≫ omegaProj F base step0 n :=
        Category.assoc g (twoOmegaProj F base step0 0) (omegaProj F base step0 n)
      change ((g x).val 0).val (n + 1) = (c.str ≫ F.map (toFin c init n)) x
      rw [← hg_str x, hcoord, hcomp1, hcomp2, hassoc, ih]; rfl
  have homegaPlus : ∀ k : ℕ, g ≫ twoOmegaProj F base step0 k = toOmegaPlus c init hinit k := by
    intro k; induction k with
    | zero => ext x; apply omegaLimit_ext; intro n; exact ConcreteCategory.congr_hom (hfin n) x
    | succ k ih =>
      ext x; change (g x).val (k + 1) = (c.str ≫ F.map (toOmegaPlus c init hinit k)) x
      rw [← hg_str x, twoOmegaStep_apply_succ,
        ← types_map_comp_apply g (twoOmegaProj F base step0 k) (c.str x), ih]; rfl
  ext x; apply twoOmegaLimit_ext; intro k; exact ConcreteCategory.congr_hom (homegaPlus k) x

/-- Canonical terminal `F`-coalgebra on `Type u` constructed from the final sequence at stage
`2ω` with terminal base `PUnit.{u + 1}` whenever `F` has finite support. -/
@[expose]
noncomputable def terminalCoalgebraOfHasFiniteSupport (F : Type u ⥤ Type u)
    (hF : F.HasFiniteSupport) : Endofunctor.Coalgebra F :=
  twoOmegaCoalgebra F hF PUnit.{u + 1} (↾fun _ ↦ PUnit.unit)

/-- `terminalCoalgebraOfHasFiniteSupport F hF` is terminal in `Endofunctor.Coalgebra F`. -/
@[expose]
noncomputable def terminalCoalgebraOfHasFiniteSupportIsTerminal (F : Type u ⥤ Type u)
    (hF : F.HasFiniteSupport) :
    Limits.IsTerminal (terminalCoalgebraOfHasFiniteSupport F hF) :=
  Limits.IsTerminal.ofUniqueHom
    (fun c ↦ anamorphism F hF PUnit.{u + 1} (↾fun _ ↦ PUnit.unit) c (↾fun _ ↦ PUnit.unit) (by ext))
    (fun c m ↦ anamorphism_unique F hF PUnit.{u + 1} (↾fun _ ↦ PUnit.unit) c (↾fun _ ↦ PUnit.unit)
      (by ext) m (by ext; rfl))

/-- Canonical terminal `F`-coalgebra on `Type u` for any endofunctor `F` preserving filtered
colimits. -/
@[expose]
noncomputable def terminalCoalgebraOfPreservesFilteredColimits (F : Type u ⥤ Type u)
    [Limits.PreservesFilteredColimits F] : Endofunctor.Coalgebra F :=
  terminalCoalgebraOfHasFiniteSupport F
    (_root_.CategoryTheory.Functor.hasFiniteSupport_of_preservesFilteredColimits F)

/-- `terminalCoalgebraOfPreservesFilteredColimits F` is terminal in `Endofunctor.Coalgebra F`. -/
@[expose]
noncomputable def terminalCoalgebraOfPreservesFilteredColimitsIsTerminal (F : Type u ⥤ Type u)
    [Limits.PreservesFilteredColimits F] :
    Limits.IsTerminal (terminalCoalgebraOfPreservesFilteredColimits F) :=
  terminalCoalgebraOfHasFiniteSupportIsTerminal F
    (_root_.CategoryTheory.Functor.hasFiniteSupport_of_preservesFilteredColimits F)

end WorrellTheorem

section Witnesses

/-- Positive stabilization witness: the final sequence of `finsetFunctor` stabilizes at `2ω`. -/
theorem isIso_twoOmegaStep_finsetFunctor (base : Type u)
    (step0 : finsetFunctor.{u}.obj base ⟶ base) :
    IsIso (twoOmegaStep finsetFunctor.{u} base step0) :=
  isIso_twoOmegaStep finsetFunctor.{u} hasFiniteSupport_finsetFunctor base step0

/-- Positive stabilization witness: the final sequence of `listFunctor` stabilizes at `2ω`. -/
theorem isIso_twoOmegaStep_listFunctor (base : Type u)
    (step0 : listFunctor.{u}.obj base ⟶ base) :
    IsIso (twoOmegaStep listFunctor.{u} base step0) :=
  isIso_twoOmegaStep listFunctor.{u} hasFiniteSupport_listFunctor base step0

private def finsetUnaryElem :
    ∀ n : ℕ, ℕ → finObj finsetFunctor.{u} PUnit.{u + 1} n
  | 0, _ => PUnit.unit
  | _ + 1, 0 => (∅ : Finset _)
  | n + 1, d + 1 => ({finsetUnaryElem n d} : Finset _)

private lemma finsetUnaryElem_compat (d n : ℕ) :
    finStep finsetFunctor.{u} PUnit.{u + 1} (↾fun _ ↦ PUnit.unit) n
        (finsetUnaryElem n.succ d) = finsetUnaryElem n d := by
  classical
  induction n generalizing d with
  | zero => rfl
  | succ m ih =>
    cases d with
    | zero =>
      change Finset.image (finStep finsetFunctor.{u} PUnit.{u + 1} (↾fun _ ↦ PUnit.unit) m)
        (∅ : Finset _) = ∅
      exact Finset.image_empty _
    | succ d =>
      change Finset.image (finStep finsetFunctor.{u} PUnit.{u + 1} (↾fun _ ↦ PUnit.unit) m)
        ({finsetUnaryElem (m + 1) d} : Finset _) = {finsetUnaryElem m d}
      rw [Finset.image_singleton, ih d]

private lemma finsetUnaryElem_succ_diag (n : ℕ) :
    finsetUnaryElem.{u} n (n + 1) = finsetUnaryElem.{u} n n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ({finsetUnaryElem n (n + 1)} : Finset _) = {finsetUnaryElem n n}; rw [ih]

private lemma finsetUnaryElem_inj_le :
    ∀ {n d d' : ℕ}, d ≤ n → d' ≤ n →
      finsetUnaryElem.{u} n d = finsetUnaryElem.{u} n d' → d = d'
  | 0, _, _, hd, hd', _ => (Nat.le_zero.mp hd).trans (Nat.le_zero.mp hd').symm
  | _ + 1, 0, 0, _, _, _ => rfl
  | n + 1, 0, d' + 1, _, _, h => by
    change (∅ : Finset _) = ({finsetUnaryElem n d'} : Finset _) at h
    exact False.elim ((Finset.singleton_nonempty _).ne_empty h.symm)
  | n + 1, d + 1, 0, _, _, h => by
    change ({finsetUnaryElem n d} : Finset _) = (∅ : Finset _) at h
    exact False.elim ((Finset.singleton_nonempty _).ne_empty h)
  | n + 1, d + 1, d' + 1, hd, hd', h => by
    change ({finsetUnaryElem n d} : Finset _) = ({finsetUnaryElem n d'} : Finset _) at h
    exact congrArg Nat.succ (finsetUnaryElem_inj_le (Nat.le_of_succ_le_succ hd)
      (Nat.le_of_succ_le_succ hd') (Finset.singleton_inj.mp h))

private noncomputable def finsetAllUnaryPrefixSucc (n : ℕ) :
    Finset (finObj finsetFunctor.{u} PUnit.{u + 1} n) := by
  classical
  exact (Finset.range (n + 1)).image fun d ↦ finsetUnaryElem.{u} n d

private noncomputable def finsetAllUnaryPrefix :
    ∀ n : ℕ, finObj finsetFunctor.{u} PUnit.{u + 1} n
  | 0 => PUnit.unit
  | n + 1 => finsetAllUnaryPrefixSucc n

private lemma finsetAllUnaryPrefix_compat (n : ℕ) :
    finStep finsetFunctor.{u} PUnit.{u + 1} (↾fun _ ↦ PUnit.unit) n
        (finsetAllUnaryPrefix.{u} (n + 1)) = finsetAllUnaryPrefix.{u} n := by
  classical
  cases n with
  | zero => rfl
  | succ m =>
    change Finset.image (finStep finsetFunctor.{u} PUnit.{u + 1} (↾fun _ ↦ PUnit.unit) m)
      ((Finset.range (m + 2)).image fun d ↦ finsetUnaryElem (m + 1) d) =
        (Finset.range (m + 1)).image fun d ↦ finsetUnaryElem m d
    rw [Finset.image_image]; ext a
    simp only [Function.comp_apply, Finset.mem_image, Finset.mem_range, finsetUnaryElem_compat]
    constructor
    · rintro ⟨d, hd, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hd' | rfl
      · exact ⟨d, hd', rfl⟩
      · exact ⟨m, Nat.lt_succ_self m, (finsetUnaryElem_succ_diag m).symm⟩
    · rintro ⟨d, hd, rfl⟩; exact ⟨d, Nat.lt_succ_of_lt hd, rfl⟩

/-- Sharpness witness for Worrell's theorem: on `finsetFunctor` with `base = PUnit.{u + 1}`, stage
`ω` does not stabilize because `omegaPlusStep finsetFunctor PUnit (↾fun _ ↦ PUnit.unit) 0` is
not surjective. -/
theorem not_surjective_omegaPlusStep_zero_finsetFunctor :
    ¬ Function.Surjective
      (omegaPlusStep finsetFunctor.{u} PUnit.{u + 1} (↾fun _ ↦ PUnit.unit) 0) := by
  classical
  intro hsurj
  let step0 : finsetFunctor.{u}.obj PUnit.{u + 1} ⟶ PUnit.{u + 1} := ↾fun _ ↦ PUnit.unit
  let z : omegaLimit finsetFunctor.{u} PUnit.{u + 1} step0 :=
    ⟨finsetAllUnaryPrefix.{u},
      fun _ _ h ↦ finTrans_apply_of_step _ _ _ _ finsetAllUnaryPrefix_compat h⟩
  obtain ⟨S, hS⟩ := hsurj z; dsimp only [omegaPlusObj] at S; let N : ℕ := S.card + 1
  have himg : (finsetAllUnaryPrefix.{u} (N + 1) : Finset _) =
      Finset.image (omegaProj finsetFunctor.{u} PUnit.{u + 1} step0 N) S := by
    have h1 := congrArg (fun x : omegaLimit finsetFunctor.{u} PUnit.{u + 1} step0 ↦ x.val (N +
        1)) hS
    rw [omegaPlusStep_zero_apply_succ] at h1
    exact ((finsetFunctor_map_apply (omegaProj finsetFunctor.{u} PUnit.{u + 1} step0 N)
      S).symm.trans h1).symm
  have hinj :
      Set.InjOn (fun d : ℕ ↦ finsetUnaryElem.{u} N d) (Finset.range (N + 1) : Set ℕ) :=
    fun d hd d' hd' h ↦ finsetUnaryElem_inj_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd))
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd')) h
  have hcard_eq : (finsetAllUnaryPrefix.{u} (N + 1) : Finset _).card = N + 1 := by
    change ((Finset.range (N + 1)).image fun d ↦ finsetUnaryElem.{u} N d).card = N + 1
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hle : N + 1 ≤ S.card := by rw [← hcard_eq, himg]; exact Finset.card_image_le
  exact Nat.not_succ_le_self S.card (by simp [N] at hle)

/-- No `powersetFunctor`-coalgebra is terminal in `Endofunctor.Coalgebra powersetFunctor`. -/
theorem isEmpty_isTerminal_powersetFunctor (A : Endofunctor.Coalgebra powersetFunctor.{u}) :
    IsEmpty (Limits.IsTerminal A) := by
  refine ⟨fun hA ↦ ?_⟩
  have _ : IsIso A.str := Endofunctor.Coalgebra.Terminal.str_isIso hA
  have hsurj : Function.Surjective (A.str : A.V → Set A.V) :=
    fun S ↦ ⟨inv A.str S, ConcreteCategory.congr_hom (IsIso.inv_hom_id A.str) S⟩
  exact Function.cantor_surjective (A.str : A.V → Set A.V) hsurj

/-- Negative sharpness witness: `powersetFunctor` on `Type u` (which fails finite support) has no
terminal coalgebra. -/
theorem isEmpty_terminal_powersetFunctor :
    IsEmpty (Σ A : Endofunctor.Coalgebra powersetFunctor.{u}, Limits.IsTerminal A) :=
  ⟨fun ⟨A, hA⟩ ↦ (isEmpty_isTerminal_powersetFunctor A).false hA⟩

end Witnesses

end PaperLib.CategoryTheory
