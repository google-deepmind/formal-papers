module

public import PaperLib.Dynamics.SymbolicDynamics.SlidingBlock
public import PaperLib.Dynamics.SymbolicDynamics.TopologicalMarkov
public import Mathlib.Basic.Finite.Sum
public import TauCeti.Topology.Instances.CantorSpace

/-!
# Sofic Shifts, Labeled Markov Presentations, and Follower-Set Characterization

This module develops sofic subshifts, `1`-block state-labeled topological Markov presentations,
prefix languages, word follower sets, the Weiss--Krieger characterization of one-sided sofic
shifts, closure properties of sofic shifts, edge-labeled multigraph presentations, and explicit
separation witnesses establishing `{SFTs} ⊂ {Sofic shifts} ⊂ Subshifts` on `ℕ → Bool`.

## Main declarations
* `SymbolicDynamics.FullShift.prefixWord`, `SymbolicDynamics.FullShift.MulSubshift.IsSofic`, and
  `SymbolicDynamics.FullShift.Subshift.IsSofic`: finite prefix words and sofic subshifts as factor
  images of subshifts of finite type over finite discrete alphabets.
* `SymbolicDynamics.FullShift.oneBlockCode`, `SymbolicDynamics.FullShift.labeledMarkovShift`, and
  `SymbolicDynamics.FullShift.labeledEdgeShift`: `1`-block codes and subshifts presented by
  vertex-labeled topological Markov shifts and edge-labeled directed multigraphs.
* `SymbolicDynamics.FullShift.prefixLanguage`, `SymbolicDynamics.FullShift.followerSet`,
  `SymbolicDynamics.FullShift.followerSetFamily`, and
  `SymbolicDynamics.FullShift.wordLeftQuotient`: prefix languages `L(Y)`, word follower sets
  `F_Y(u)`, follower-set families `𝒬_Y`, and single-symbol left quotients `a⁻¹ F`.
* `SymbolicDynamics.FullShift.kriegerState`, `SymbolicDynamics.FullShift.kriegerMatrix`,
  `SymbolicDynamics.FullShift.kriegerLabel`,
  `SymbolicDynamics.FullShift.oneBlockCode_kriegerLabel_image_eq`, and
  `SymbolicDynamics.FullShift.Subshift.isSofic_tfae`: Krieger's canonical follower-set
  presentation and the Weiss--Krieger equivalence.
* `SymbolicDynamics.FullShift.Subshift.IsSofic.sup`,
  `SymbolicDynamics.FullShift.Subshift.IsSofic.inf`,
  `SymbolicDynamics.FullShift.sunnySideUpSubshift_isSofic`,
  `SymbolicDynamics.FullShift.increasingGapSubshift`,
  `SymbolicDynamics.FullShift.not_increasingGapSubshift_isSofic`, and
  `SymbolicDynamics.FullShift.sft_ssubset_sofic_and_sofic_ssubset_univ`: union and intersection
  closure, strict soficity of `sunnySideUpSubshift`, non-soficity of `increasingGapSubshift`, and
  the strict hierarchy on `ℕ → Bool`.

## References

* Vicente Saavedra-Araya, *Distribution of integers with digit restrictions via Markov chains*,
  arXiv:2411.07418 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section
open Function Set
universe u v

namespace SymbolicDynamics.FullShift

/-! ### 1. Finite prefix words and word cylinders -/

section PrefixWord
variable {A : Type*}
/-- The finite prefix word `(x 0, …, x (m - 1))` of length `m` extracted from `x : ℕ → A`. -/
def prefixWord (x : ℕ → A) (m : ℕ) : List A := List.ofFn fun i : Fin m ↦ x i.val

/-- Definitional expansion of `prefixWord`. -/
theorem prefixWord_def (x : ℕ → A) (m : ℕ) :
    prefixWord x m = List.ofFn fun i : Fin m ↦ x i.val := rfl

/-- The prefix word `prefixWord x m` has length `m`. -/
@[simp, grind =] theorem length_prefixWord (x : ℕ → A) (m : ℕ) : (prefixWord x m).length = m := by
  simp [prefixWord]

/-- The `i`-th entry of `prefixWord x m` is `x i`. -/
@[simp, grind =] theorem getElem_prefixWord (x : ℕ → A) (m i : ℕ)
    (h : i < (prefixWord x m).length) : (prefixWord x m)[i] = x i := by simp [prefixWord]

/-- The length-`0` prefix word of any sequence `x : ℕ → A` is empty. -/
@[simp, grind =] theorem prefixWord_zero (x : ℕ → A) : prefixWord x 0 = [] := by simp [prefixWord]

/-- Extending `prefixWord x m` by one step appends `[x m]`. -/
theorem prefixWord_succ (x : ℕ → A) (m : ℕ) : prefixWord x (m + 1) = prefixWord x m ++ [x m] := by
  rw [prefixWord, List.ofFn_succ']; simp [prefixWord]

/-- Splitting `prefixWord x (m + k)` into `prefixWord x m` and `prefixWord (shift m x) k`. -/
theorem prefixWord_add (x : ℕ → A) (m k : ℕ) :
    prefixWord x (m + k) = prefixWord x m ++ prefixWord (shift m x) k := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  rw [getElem_prefixWord]
  rcases lt_or_ge i m with him | him
  · rw [List.getElem_append_left (by simpa using him), getElem_prefixWord]
  · rw [List.getElem_append_right (by simpa using him), getElem_prefixWord]
    simp only [length_prefixWord, shift_apply]; congr 1; omega

/-- `prefixWord x m = u` holds if and only if `u.length = m` and `x` agrees with `u` below `m`. -/
theorem prefixWord_eq_iff {x : ℕ → A} {m : ℕ} {u : List A} :
    prefixWord x m = u ↔ u.length = m ∧ ∀ (i : ℕ) (hi : i < u.length), x i = u[i] := by
  refine ⟨?_, fun ⟨hlen, hget⟩ ↦ List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_⟩
  · rintro rfl; exact ⟨length_prefixWord x m, fun i hi ↦ (getElem_prefixWord x m i hi).symm⟩
  · rw [getElem_prefixWord x m i hi₁, hget i hi₂]

/-- Reading the length-`u.length` prefix after prepending `u` recovers `u`. -/
@[simp, grind =] theorem prefixWord_prependWord (u : List A) (x : ℕ → A) :
    prefixWord (PiNat.prependWord u x) u.length = u :=
  prefixWord_eq_iff.mpr ⟨rfl, fun _ hi ↦ PiNat.prependWord_apply_of_lt hi⟩

/-- Membership in `PiNat.wordCylinder u` holds if and only if `prefixWord x u.length = u`. -/
@[grind =] theorem mem_wordCylinder_iff_prefixWord {u : List A} {x : ℕ → A} :
    x ∈ PiNat.wordCylinder u ↔ prefixWord x u.length = u := by
  rw [PiNat.mem_wordCylinder_iff, prefixWord_eq_iff]; simp
end PrefixWord

/-! ### 2. Sofic subshifts, `1`-block codes, and labeled Markov presentations -/

namespace MulSubshift
section SoficDef
/-- A multiplicative subshift `Y : MulSubshift A G` is **sofic** if it is the factor image of an
SFT `X : MulSubshift B G` over some finite discrete alphabet `B`. -/
@[to_additive /-- An additive subshift `Y : Subshift A G` is **sofic** if it is the factor image
of an SFT `X : Subshift B G` over some finite discrete alphabet `B`. -/]
def IsSofic {A : Type u} {G : Type v} [TopologicalSpace A] [Monoid G] [IsLeftCancelMul G]
    (Y : MulSubshift A G) : Prop :=
  ∃ (B : Type u) (_ : TopologicalSpace B) (_ : DiscreteTopology B) (_ : Finite B)
    (_ : Inhabited B) (X : MulSubshift B G) (Φ : X → Y), X.IsOfFiniteType ∧ X.IsFactorMap Y Φ

/-- Definitional expansion of `MulSubshift.IsSofic`. -/
@[to_additive /-- Definitional expansion of `Subshift.IsSofic`. -/]
theorem isSofic_def {A : Type u} {G : Type v} [TopologicalSpace A] [Monoid G]
    [IsLeftCancelMul G] (Y : MulSubshift A G) :
    Y.IsSofic = ∃ (B : Type u) (_ : TopologicalSpace B) (_ : DiscreteTopology B) (_ : Finite B)
      (_ : Inhabited B) (X : MulSubshift B G) (Φ : X → Y),
      X.IsOfFiniteType ∧ X.IsFactorMap Y Φ := rfl

/-- A multiplicative subshift is sofic if and only if it is the factor image of a multiplicative
SFT over a finite discrete alphabet. -/
@[to_additive (attr := simp, grind =) /-- An additive subshift is sofic if and only if it is the
factor image of an additive SFT over a finite discrete alphabet. -/]
theorem isSofic_iff {A : Type u} {G : Type v} [TopologicalSpace A] [Monoid G] [IsLeftCancelMul G]
    {Y : MulSubshift A G} :
    Y.IsSofic ↔ ∃ (B : Type u) (_ : TopologicalSpace B) (_ : DiscreteTopology B) (_ : Finite B)
      (_ : Inhabited B) (X : MulSubshift B G) (Φ : X → Y),
      X.IsOfFiniteType ∧ X.IsFactorMap Y Φ := Iff.rfl

/-- Every subshift of finite type over a finite discrete alphabet is sofic. -/
@[to_additive /-- Every additive SFT over a finite discrete alphabet is sofic. -/]
theorem IsOfFiniteType.isSofic {A : Type u} {G : Type v} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] [Inhabited A] [Monoid G] [IsLeftCancelMul G]
    {X : MulSubshift A G} (hX : X.IsOfFiniteType) : X.IsSofic :=
  ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, X, id, hX, X.isFactorMap_id⟩

/-- The empty subshift `⊥` is sofic over any topological alphabet `A` (including `Empty`). -/
@[to_additive /-- The empty additive subshift `⊥` is sofic over any topological alphabet `A`. -/]
theorem isSofic_bot {A : Type u} {G : Type v} [TopologicalSpace A] [Monoid G]
    [IsLeftCancelMul G] : (⊥ : MulSubshift A G).IsSofic :=
  ⟨PUnit.{u + 1}, inferInstance, inferInstance, inferInstance, inferInstance,
    (⊥ : MulSubshift PUnit.{u + 1} G), fun x ↦ False.elim x.property, isOfFiniteType_bot,
    ⟨⟨continuous_iff_continuousAt.mpr fun x ↦ False.elim x.property,
      fun _ x ↦ False.elim x.property⟩, fun y ↦ False.elim y.property⟩⟩

/-- The full shift `⊤` over any finite discrete alphabet `A` is sofic (even if `A` is empty). -/
@[to_additive /-- The additive full shift `⊤` over any finite discrete alphabet `A` is sofic. -/]
theorem isSofic_top {A : Type u} {G : Type v} [TopologicalSpace A] [DiscreteTopology A]
    [Finite A] [Monoid G] [IsLeftCancelMul G] : (⊤ : MulSubshift A G).IsSofic := by
  by_cases hA : Nonempty A
  · let _ : Inhabited A := Classical.inhabited_of_nonempty hA; exact isOfFiniteType_top.isSofic
  · have : IsEmpty A := not_nonempty_iff.mp hA
    exact (show (⊤ : MulSubshift A G) = ⊥ by ext x; exact isEmptyElim (x 1)) ▸ isSofic_bot

/-- Sofic subshifts are closed under factor maps across arbitrary alphabet universes. -/
@[to_additive /-- Additive sofic subshifts are closed under factor maps across universes. -/]
theorem IsSofic.of_isFactorMap {A B G : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [Monoid G] [IsLeftCancelMul G] {Y : MulSubshift A G} {Z : MulSubshift B G} {Ψ : Y → Z}
    (hY : Y.IsSofic) (hΨ : Y.IsFactorMap Z Ψ) : Z.IsSofic := by
  rcases hY with ⟨C, tC, dC, fC, iC, X, Φ, ⟨F, rfl⟩, hΦ⟩
  obtain ⟨n, ⟨e₀⟩⟩ := Finite.exists_equiv_fin C
  let C' := ULift (Fin n)
  let e : C ≃ C' := e₀.trans Equiv.ulift.symm
  let _ : TopologicalSpace C' := ⊥
  have _ : DiscreteTopology C' := ⟨rfl⟩
  let _ : Inhabited C' := ⟨e default⟩
  have _ : Finite C' := Finite.of_equiv C e
  classical
  let F' : Finset (Pattern C' G) :=
    F.image fun p ↦ Pattern.fromConfig (fun g ↦ e (p.config g)) p.support
  let X' : MulSubshift C' G := MulSubshift.ofForbidden (↑F' : Set (Pattern C' G))
  have hmem : ∀ x : G → C',
      (e.symm ∘ x) ∈ MulSubshift.ofForbidden (↑F : Set (Pattern C G)) ↔ x ∈ X' := fun x ↦ by
    simp only [X', F', mem_ofForbidden_iff, Finset.coe_image, mem_image, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂, Pattern.mulOccursInAt_iff,
      Pattern.fromConfig_support, comp_apply]
    refine forall₂_congr fun p _ ↦ forall_congr' fun g ↦ not_congr <| forall₂_congr fun h hh ↦ ?_
    rw [Pattern.fromConfig_config_of_mem _ _ hh]
    exact ⟨fun heq ↦ by simpa using congrArg e heq, fun heq ↦ by simpa using congrArg e.symm heq⟩
  let back : X' → MulSubshift.ofForbidden (↑F : Set (Pattern C G)) :=
    fun x ↦ ⟨e.symm ∘ x.val, (hmem x.val).mpr x.property⟩
  have hback_cont : Continuous back :=
    ((continuous_pi fun g ↦ continuous_of_discreteTopology.comp (continuous_apply g)).comp
      continuous_subtypeVal).subtype_mk _
  have hback_surj : Surjective back := fun x ↦
    ⟨⟨e ∘ x.val, (hmem (e ∘ x.val)).mp (by simp [Function.comp_def, x.property])⟩,
      Subtype.ext (funext fun g ↦ e.symm_apply_apply (x.val g))⟩
  exact ⟨C', ⊥, ⟨rfl⟩, ‹Finite C'›, ‹Inhabited C'›, X', Ψ ∘ Φ ∘ back,
    ⟨F', rfl⟩, hΨ.comp (hΦ.comp ⟨⟨hback_cont, fun _ _ ↦ rfl⟩, hback_surj⟩)⟩

/-- Topological conjugacy preserves `MulSubshift.IsSofic` in both directions. -/
@[to_additive /-- Topological conjugacy preserves `Subshift.IsSofic` in both directions. -/]
theorem isSofic_congr {A B G : Type*} [TopologicalSpace A] [TopologicalSpace B] [Monoid G]
    [IsLeftCancelMul G] {X : MulSubshift A G} {Y : MulSubshift B G} (e : MulSubshiftEquiv X Y) :
    X.IsSofic ↔ Y.IsSofic :=
  ⟨fun hX ↦ hX.of_isFactorMap e.isFactorMap, fun hY ↦ hY.of_isFactorMap e.symm.isFactorMap⟩
end SoficDef
end MulSubshift
section OneBlockCode
variable {Q R A G : Type*}
/-- The global `1`-block code `Φ_λ : (G → Q) → (G → A)` applying `lbl : Q → A` coordinatewise. -/
def oneBlockCode (lbl : Q → A) (ω : G → Q) : G → A := fun g ↦ lbl (ω g)

/-- Definitional expansion of `oneBlockCode`. -/
theorem oneBlockCode_def (lbl : Q → A) (ω : G → Q) : oneBlockCode lbl ω = fun g ↦ lbl (ω g) := rfl

/-- Evaluation of `oneBlockCode lbl` at a coordinate `g : G`. -/
@[simp, grind =] theorem oneBlockCode_apply (lbl : Q → A) (ω : G → Q) (g : G) :
    oneBlockCode lbl ω g = lbl (ω g) := rfl

/-- The `1`-block code induced by `id` is the identity map. -/
@[simp] theorem oneBlockCode_id : (oneBlockCode (id : A → A) : (G → A) → (G → A)) = id := rfl

/-- Composition of `1`-block codes corresponds to composition of state-labeling maps. -/
theorem oneBlockCode_comp (lbl₁ : Q → R) (lbl₂ : R → A) :
    (oneBlockCode lbl₂ : (G → R) → (G → A)) ∘ oneBlockCode lbl₁ = oneBlockCode (lbl₂ ∘ lbl₁) := rfl

/-- `oneBlockCode lbl` equals the `{1}`-window sliding-block code over any monoid `G`. -/
@[to_additive oneBlockCode_eq_slidingBlockCode
/-- `oneBlockCode lbl` equals the `{0}`-window sliding-block code over any additive monoid `G`. -/]
theorem oneBlockCode_eq_mulSlidingBlockCode [Monoid G] (lbl : Q → A) :
    (oneBlockCode lbl : (G → Q) → (G → A)) = mulSlidingBlockCode ({1} : Finset G)
      (fun w : ({1} : Finset G) → Q ↦ lbl (w ⟨1, Finset.mem_singleton_self 1⟩)) :=
  funext fun _ ↦ funext fun _ ↦ by simp

/-- Every `1`-block code commutes with `mulShift g` for every `g : G`. -/
@[to_additive oneBlockCode_shift
/-- Every `1`-block code commutes with `shift g` for every `g : G`. -/]
theorem oneBlockCode_mulShift [Monoid G] (lbl : Q → A) (g : G) (ω : G → Q) :
    oneBlockCode lbl (mulShift g ω) = mulShift g (oneBlockCode lbl ω) := rfl

/-- Taking a length-`m` prefix word commutes with applying a `1`-block code `oneBlockCode lbl`. -/
@[simp, grind =] theorem prefixWord_oneBlockCode (lbl : Q → A) (ω : ℕ → Q) (m : ℕ) :
    prefixWord (oneBlockCode lbl ω) m = (prefixWord ω m).map lbl :=
  List.ext_getElem (by simp) fun i _ _ ↦ by simp

/-- Continuity of `oneBlockCode lbl` when `lbl : Q → A` is continuous. -/
@[fun_prop] theorem continuous_oneBlockCode [TopologicalSpace Q] [TopologicalSpace A] {lbl : Q → A}
    (hlbl : Continuous lbl) : Continuous (oneBlockCode lbl : (G → Q) → (G → A)) :=
  continuous_pi fun g ↦ hlbl.comp (continuous_apply g)

/-- Over a discrete state space `Q`, every `1`-block code `oneBlockCode lbl` is continuous. -/
theorem continuous_oneBlockCode_of_discrete [TopologicalSpace Q] [DiscreteTopology Q]
    [TopologicalSpace A] (lbl : Q → A) : Continuous (oneBlockCode lbl : (G → Q) → (G → A)) :=
  continuous_oneBlockCode continuous_of_discreteTopology
end OneBlockCode
section LabeledMarkovShift
variable {Q : Type*} {A : Type u} [TopologicalSpace Q] [DiscreteTopology Q] [Finite Q]
  [TopologicalSpace A] [T2Space A]
/-- The one-sided subshift `Φ_λ(Σ_M⁺) ⊆ ℕ → A` presented by `(Q, M, lbl)`. -/
def labeledMarkovShift (M : Matrix Q Q ℕ) (lbl : Q → A) : Subshift A ℕ :=
  (oneSidedMarkovShift M).imageOfMorphism (fun ω ↦ oneBlockCode lbl ω.val)
    ((continuous_oneBlockCode_of_discrete lbl).comp continuous_subtypeVal)
    (isShiftEquivariant_iff.mpr fun k ω ↦ oneBlockCode_shift lbl k ω.val)

/-- Definitional expansion of `labeledMarkovShift`. -/
theorem labeledMarkovShift_def (M : Matrix Q Q ℕ) (lbl : Q → A) :
    labeledMarkovShift M lbl =
      (oneSidedMarkovShift M).imageOfMorphism (fun ω ↦ oneBlockCode lbl ω.val)
        ((continuous_oneBlockCode_of_discrete lbl).comp continuous_subtypeVal)
        (isShiftEquivariant_iff.mpr fun k ω ↦ oneBlockCode_shift lbl k ω.val) := rfl

/-- The underlying carrier of `labeledMarkovShift M lbl` is the `1`-block image of
`oneSidedMarkovShift M`. -/
@[simp, norm_cast] theorem coe_labeledMarkovShift (M : Matrix Q Q ℕ) (lbl : Q → A) :
    ((labeledMarkovShift M lbl : Subshift A ℕ) : Set (ℕ → A)) =
      oneBlockCode lbl '' (oneSidedMarkovShift M : Set (ℕ → Q)) := by
  rw [labeledMarkovShift_def, Subshift.coe_imageOfMorphism]
  exact Set.ext fun _ ↦ ⟨fun ⟨ω, hω⟩ ↦ ⟨ω.val, ω.property, hω⟩, fun ⟨ω, hω, hy⟩ ↦ ⟨⟨ω, hω⟩, hy⟩⟩

/-- Membership in `labeledMarkovShift M lbl` holds if and only if `y` is the `1`-block image of
some admissible walk in `oneSidedMarkovShift M`. -/
@[simp, grind =] theorem mem_labeledMarkovShift_iff {M : Matrix Q Q ℕ} {lbl : Q → A} {y : ℕ → A} :
    y ∈ labeledMarkovShift M lbl ↔ ∃ ω ∈ oneSidedMarkovShift M, oneBlockCode lbl ω = y := by
  rw [← SetLike.mem_coe, coe_labeledMarkovShift, mem_image]; simp only [SetLike.mem_coe]

/-- `Set.rangeFactorization` restricts `oneBlockCode lbl` to a factor map onto
`labeledMarkovShift M lbl`. -/
theorem isFactorMap_labeledMarkovShift (M : Matrix Q Q ℕ) (lbl : Q → A) :
    (oneSidedMarkovShift M).IsFactorMap (labeledMarkovShift M lbl)
      (Set.rangeFactorization fun ω : oneSidedMarkovShift M ↦ oneBlockCode lbl ω.val) :=
  (oneSidedMarkovShift M).isFactorMap_rangeFactorization _ _ _

/-- Every subshift `labeledMarkovShift M lbl` over a finite discrete state space `Q` is sofic. -/
theorem labeledMarkovShift_isSofic (M : Matrix Q Q ℕ) (lbl : Q → A) :
    (labeledMarkovShift M lbl).IsSofic := by
  by_cases hQ : Nonempty Q
  · let _ : Inhabited Q := Classical.inhabited_of_nonempty hQ
    exact (oneSidedMarkovShift_isOfFiniteType M).isSofic.of_isFactorMap
      (isFactorMap_labeledMarkovShift M lbl)
  · have : IsEmpty Q := not_nonempty_iff.mp hQ
    exact (show labeledMarkovShift M lbl = ⊥ by
      ext y; simp only [mem_labeledMarkovShift_iff, Subshift.notMem_bot, iff_false, not_exists]
      exact fun ω ↦ isEmptyElim (ω 0)) ▸ Subshift.isSofic_bot
end LabeledMarkovShift

/-! ### 3. Prefix languages, word follower sets, and left quotients -/

section LanguageAndFollowerSets
variable {A : Type*}
/-- The prefix language `L(Y)` of `Y ⊆ ℕ → A`, consisting of all `prefixWord y u.length = u`. -/
def prefixLanguage (Y : Set (ℕ → A)) : Set (List A) :=
  {u : List A | ∃ y ∈ Y, prefixWord y u.length = u}

/-- Definitional expansion of `prefixLanguage`. -/
theorem prefixLanguage_def (Y : Set (ℕ → A)) :
    prefixLanguage Y = {u : List A | ∃ y ∈ Y, prefixWord y u.length = u} := rfl

/-- A finite word `u` belongs to `prefixLanguage Y` if and only if it occurs as the prefix of some
sequence in `Y`. -/
@[simp, grind =] theorem mem_prefixLanguage_iff {Y : Set (ℕ → A)} {u : List A} :
    u ∈ prefixLanguage Y ↔ ∃ y ∈ Y, prefixWord y u.length = u := Iff.rfl

/-- The prefix language of the empty configuration set is empty. -/
@[simp] theorem prefixLanguage_empty : prefixLanguage (∅ : Set (ℕ → A)) = ∅ := by ext; simp

/-- The empty word `[]` belongs to `prefixLanguage Y` if and only if `Y` is nonempty. -/
@[grind =] theorem nil_mem_prefixLanguage_iff {Y : Set (ℕ → A)} :
    [] ∈ prefixLanguage Y ↔ Y.Nonempty := by simp [mem_prefixLanguage_iff, Set.Nonempty]

/-- Every prefix `prefixWord y m` of `y ∈ Y` belongs to `prefixLanguage Y`. -/
theorem prefixWord_mem_prefixLanguage {Y : Set (ℕ → A)} {y : ℕ → A} (hy : y ∈ Y) (m : ℕ) :
    prefixWord y m ∈ prefixLanguage Y := ⟨y, hy, by simp⟩

/-- Inclusion of configuration sets induces inclusion of prefix languages. -/
theorem prefixLanguage_mono {Y₁ Y₂ : Set (ℕ → A)} (h : Y₁ ⊆ Y₂) :
    prefixLanguage Y₁ ⊆ prefixLanguage Y₂ := fun _ ⟨y, hy, hu⟩ ↦ ⟨y, h hy, hu⟩

/-- The prefix language of a union is the union of the prefix languages. -/
@[simp] theorem prefixLanguage_union (Y₁ Y₂ : Set (ℕ → A)) :
    prefixLanguage (Y₁ ∪ Y₂) = prefixLanguage Y₁ ∪ prefixLanguage Y₂ :=
  Set.ext fun _ ↦ ⟨fun ⟨y, hy, hu⟩ ↦ hy.elim (fun h ↦ .inl ⟨y, h, hu⟩) (fun h ↦ .inr ⟨y, h, hu⟩),
    fun h ↦ h.elim (fun ⟨y, hy, hu⟩ ↦ ⟨y, .inl hy, hu⟩) (fun ⟨y, hy, hu⟩ ↦ ⟨y, .inr hy, hu⟩)⟩

/-- `prefixLanguage Y` is downward-closed under the prefix relation `<+:` on `List A`. -/
theorem mem_prefixLanguage_of_isPrefix {Y : Set (ℕ → A)} {u v : List A} (huv : u <+: v)
    (hv : v ∈ prefixLanguage Y) : u ∈ prefixLanguage Y := by
  rcases huv with ⟨w, rfl⟩; rcases hv with ⟨y, hy, hvy⟩
  rw [List.length_append, prefixWord_add] at hvy
  exact ⟨y, hy, (List.append_inj hvy (length_prefixWord y u.length)).1⟩

/-- When `Y ⊆ ℕ → A` is invariant under `shift 1`, `prefixLanguage Y` coincides with the set of
all finite factors occurring at arbitrary positions in `Y`. -/
theorem mem_prefixLanguage_iff_exists_shift_of_mapsTo {Y : Set (ℕ → A)}
    (hinv : MapsTo (shift (1 : ℕ)) Y Y) {u : List A} :
    u ∈ prefixLanguage Y ↔ ∃ y ∈ Y, ∃ k : ℕ, prefixWord (shift k y) u.length = u := by
  have hmaps : ∀ k : ℕ, MapsTo (shift k) Y Y := fun k ↦ by
    induction k with
    | zero => intro y hy; simpa using hy
    | succ k ih => intro y hy; rw [shift_add]; exact hinv (ih hy)
  exact ⟨fun ⟨y, hy, hu⟩ ↦ ⟨y, hy, 0, by simpa using hu⟩,
    fun ⟨y, hy, k, hu⟩ ↦ ⟨shift k y, hmaps k hy, hu⟩⟩

/-- If `Y ⊆ ℕ → A` is closed and every `prefixWord y k ∈ prefixLanguage Y`, then `y ∈ Y`. -/
theorem mem_of_isClosed_of_forall_prefixWord_mem [TopologicalSpace A] {Y : Set (ℕ → A)}
    (hY : IsClosed Y) {y : ℕ → A} (hy : ∀ k : ℕ, prefixWord y k ∈ prefixLanguage Y) :
    y ∈ Y := by
  by_contra hyY
  obtain ⟨U, hdisj⟩ := exists_cylinder_disjoint_of_isClosed_of_notMem hY hyY
  let k : ℕ := U.sup id + 1
  obtain ⟨z, hzY, hzy⟩ := hy k
  rw [length_prefixWord] at hzy
  refine hdisj.le_bot ⟨fun i hi ↦ ?_, hzY⟩
  have hik : i < k := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  have hget := congrArg (fun w : List A ↦ w[i]?) hzy
  rw [List.getElem?_eq_getElem (by simpa using hik),
    List.getElem?_eq_getElem (by simpa using hik), getElem_prefixWord, getElem_prefixWord] at hget
  exact Option.some.inj hget

/-- Two one-sided subshifts are equal if and only if they have the same `prefixLanguage`. -/
theorem Subshift.prefixLanguage_eq_iff [TopologicalSpace A] {Y₁ Y₂ : Subshift A ℕ} :
    prefixLanguage (Y₁ : Set (ℕ → A)) = prefixLanguage (Y₂ : Set (ℕ → A)) ↔ Y₁ = Y₂ :=
  ⟨fun h ↦ Subshift.ext fun _ ↦
    ⟨fun hy ↦ mem_of_isClosed_of_forall_prefixWord_mem Y₂.isClosed fun k ↦
      h ▸ prefixWord_mem_prefixLanguage hy k,
     fun hy ↦ mem_of_isClosed_of_forall_prefixWord_mem Y₁.isClosed fun k ↦
      h.symm ▸ prefixWord_mem_prefixLanguage hy k⟩, fun h ↦ h ▸ rfl⟩

/-- The word follower set `F_Y(u) = {v : List A | u ++ v ∈ prefixLanguage Y}` of `u` in `Y`. -/
def followerSet (Y : Set (ℕ → A)) (u : List A) : Set (List A) :=
  {v : List A | u ++ v ∈ prefixLanguage Y}

/-- Definitional expansion of `followerSet`. -/
theorem followerSet_def (Y : Set (ℕ → A)) (u : List A) :
    followerSet Y u = {v : List A | u ++ v ∈ prefixLanguage Y} := rfl

/-- A word `v` belongs to `followerSet Y u` if and only if `u ++ v ∈ prefixLanguage Y`. -/
@[simp, grind =] theorem mem_followerSet_iff {Y : Set (ℕ → A)} {u v : List A} :
    v ∈ followerSet Y u ↔ u ++ v ∈ prefixLanguage Y := Iff.rfl

/-- The follower set of the empty word `[]` is the entire prefix language `prefixLanguage Y`. -/
@[simp] theorem followerSet_nil (Y : Set (ℕ → A)) : followerSet Y [] = prefixLanguage Y := by
  ext; simp

/-- The empty word `[]` belongs to `followerSet Y u` if and only if `u ∈ prefixLanguage Y`. -/
@[grind =] theorem nil_mem_followerSet_iff {Y : Set (ℕ → A)} {u : List A} :
    [] ∈ followerSet Y u ↔ u ∈ prefixLanguage Y := by simp

/-- `followerSet Y u` is nonempty if and only if `u ∈ prefixLanguage Y`. -/
theorem followerSet_nonempty_iff {Y : Set (ℕ → A)} {u : List A} :
    (followerSet Y u).Nonempty ↔ u ∈ prefixLanguage Y :=
  ⟨fun ⟨v, hv⟩ ↦ mem_prefixLanguage_of_isPrefix (List.prefix_append u v) hv,
    fun hu ↦ ⟨[], nil_mem_followerSet_iff.mpr hu⟩⟩

/-- Follower set of a concatenated word `u ++ w`. -/
theorem followerSet_append (Y : Set (ℕ → A)) (u w : List A) :
    followerSet Y (u ++ w) = {v : List A | w ++ v ∈ followerSet Y u} := by
  ext v; simp [List.append_assoc]

/-- The single-symbol left quotient `a⁻¹ F = {v : List A | a :: v ∈ F}` of `F ⊆ List A`. -/
def wordLeftQuotient (a : A) (F : Set (List A)) : Set (List A) := {v : List A | a :: v ∈ F}

/-- Definitional expansion of `wordLeftQuotient`. -/
theorem wordLeftQuotient_def (a : A) (F : Set (List A)) :
    wordLeftQuotient a F = {v : List A | a :: v ∈ F} := rfl

/-- A word `v` belongs to `wordLeftQuotient a F` if and only if `a :: v ∈ F`. -/
@[simp, grind =] theorem mem_wordLeftQuotient_iff {a : A} {F : Set (List A)} {v : List A} :
    v ∈ wordLeftQuotient a F ↔ a :: v ∈ F := Iff.rfl

/-- Appending a single symbol `a` to `u` acts on `followerSet Y` by `wordLeftQuotient a`. -/
@[simp, grind =] theorem followerSet_append_singleton (Y : Set (ℕ → A)) (u : List A) (a : A) :
    followerSet Y (u ++ [a]) = wordLeftQuotient a (followerSet Y u) := by
  ext v; simp [List.append_assoc]

/-- The family `𝒬_Y = {F_Y(u) | u ∈ L(Y)}` of word follower sets of admissible prefixes of `Y`. -/
def followerSetFamily (Y : Set (ℕ → A)) : Set (Set (List A)) := followerSet Y '' prefixLanguage Y

/-- Definitional expansion of `followerSetFamily`. -/
theorem followerSetFamily_def (Y : Set (ℕ → A)) :
    followerSetFamily Y = followerSet Y '' prefixLanguage Y := rfl

/-- A set of words `F` belongs to `followerSetFamily Y` if and only if `F = followerSet Y u` for
some `u ∈ prefixLanguage Y`. -/
@[simp, grind =] theorem mem_followerSetFamily_iff {Y : Set (ℕ → A)} {F : Set (List A)} :
    F ∈ followerSetFamily Y ↔ ∃ u ∈ prefixLanguage Y, followerSet Y u = F := Iff.rfl

/-- The follower-set family of the empty configuration set is empty. -/
@[simp] theorem followerSetFamily_empty : followerSetFamily (∅ : Set (ℕ → A)) = ∅ := by
  simp [followerSetFamily]

/-- Every `u ∈ prefixLanguage Y` contributes `followerSet Y u` to `followerSetFamily Y`. -/
theorem followerSet_mem_followerSetFamily {Y : Set (ℕ → A)} {u : List A}
    (hu : u ∈ prefixLanguage Y) : followerSet Y u ∈ followerSetFamily Y := ⟨u, hu, rfl⟩

/-- Left quotient by `a` preserves membership in `followerSetFamily Y` whenever `[a] ∈ F`. -/
theorem wordLeftQuotient_mem_followerSetFamily {Y : Set (ℕ → A)} {F : Set (List A)}
    (hF : F ∈ followerSetFamily Y) {a : A} (ha : [a] ∈ F) :
    wordLeftQuotient a F ∈ followerSetFamily Y := by
  rcases hF with ⟨u, _, rfl⟩
  exact followerSet_append_singleton Y u a ▸ followerSet_mem_followerSetFamily ha
end LanguageAndFollowerSets

/-! ### 4. Krieger's canonical presentation and the Weiss--Krieger theorem -/

section KriegerPresentation
variable {A : Type u}
/-- Krieger's canonical follower-set edge-state space `{(F, a) ∈ 𝒬_Y × A | [a] ∈ F}`. -/
def kriegerState (Y : Set (ℕ → A)) : Type u := {p : followerSetFamily Y × A // [p.2] ∈ p.1.val}

/-- Definitional expansion of `kriegerState`. -/
theorem kriegerState_def (Y : Set (ℕ → A)) :
    kriegerState Y = {p : followerSetFamily Y × A // [p.2] ∈ p.1.val} := rfl

/-- Discrete topology on `kriegerState Y`. -/
instance instTopologicalSpaceKriegerState (Y : Set (ℕ → A)) :
    TopologicalSpace (kriegerState Y) := ⊥

/-- `kriegerState Y` carries the discrete topology. -/
instance instDiscreteTopologyKriegerState (Y : Set (ℕ → A)) :
    DiscreteTopology (kriegerState Y) := ⟨rfl⟩

/-- When `A` is finite and `followerSetFamily Y` is finite, `kriegerState Y` is finite. -/
theorem finite_kriegerState [Finite A] {Y : Set (ℕ → A)} (hfin : (followerSetFamily Y).Finite) :
    Finite (kriegerState Y) := by
  have : Finite (followerSetFamily Y) := hfin.to_subtype
  rw [kriegerState_def]
  infer_instance

/-- Krieger's `{0, 1}`-transition matrix on `kriegerState Y` (`(F₁, a₁) → (F₂, a₂)` iff
`F₂ = a₁⁻¹ F₁`). -/
def kriegerMatrix (Y : Set (ℕ → A)) : Matrix (kriegerState Y) (kriegerState Y) ℕ := by
  classical
  exact Matrix.of fun q₁ q₂ ↦ if q₂.val.1.val = wordLeftQuotient q₁.val.2 q₁.val.1.val then 1 else 0

/-- Definitional expansion of `kriegerMatrix`. -/
theorem kriegerMatrix_def (Y : Set (ℕ → A)) :
    kriegerMatrix Y = Matrix.of fun q₁ q₂ ↦ by
      classical
      exact if q₂.val.1.val = wordLeftQuotient q₁.val.2 q₁.val.1.val then 1 else 0 := rfl

/-- A transition `q₁ → q₂` is allowed in `kriegerMatrix Y` if and only if the follower set of `q₂`
equals the left quotient of the follower set of `q₁` by the symbol of `q₁`. -/
@[simp, grind =] theorem kriegerMatrix_apply_eq_one_iff {Y : Set (ℕ → A)} {q₁ q₂ : kriegerState Y} :
    kriegerMatrix Y q₁ q₂ = 1 ↔ q₂.val.1.val = wordLeftQuotient q₁.val.2 q₁.val.1.val := by
  classical
  change (if _ then (1 : ℕ) else 0) = 1 ↔ _
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

/-- `kriegerMatrix Y` is a `{0, 1}`-matrix. -/
theorem isZeroOne_kriegerMatrix (Y : Set (ℕ → A)) : (kriegerMatrix Y).IsZeroOne := fun _ _ ↦ by
  classical
  change (if _ then (1 : ℕ) else 0) = 0 ∨ (if _ then (1 : ℕ) else 0) = 1
  split_ifs <;> simp

/-- Krieger's `1`-block state-labeling map `(F, a) ↦ a` on `kriegerState Y`. -/
def kriegerLabel (Y : Set (ℕ → A)) (q : kriegerState Y) : A := q.val.2

/-- Evaluation of `kriegerLabel Y` at a state `q : kriegerState Y`. -/
@[simp, grind =] theorem kriegerLabel_apply (Y : Set (ℕ → A)) (q : kriegerState Y) :
    kriegerLabel Y q = q.val.2 := rfl

/-- **Krieger follower-set presentation of an arbitrary one-sided subshift**: for every topological
alphabet `A` and `Y : Subshift A ℕ`, the `1`-block image of `oneSidedMarkovShift (kriegerMatrix Y)`
under `kriegerLabel Y` equals `(Y : Set (ℕ → A))`. -/
theorem oneBlockCode_kriegerLabel_image_eq [TopologicalSpace A] (Y : Subshift A ℕ) :
    oneBlockCode (kriegerLabel (Y : Set (ℕ → A))) ''
        (oneSidedMarkovShift (kriegerMatrix (Y : Set (ℕ → A))) :
          Set (ℕ → kriegerState (Y : Set (ℕ → A)))) =
      (Y : Set (ℕ → A)) := by
  let S : Set (ℕ → A) := (Y : Set (ℕ → A))
  refine Subset.antisymm ?_ fun y hy ↦ ?_
  · rintro _ ⟨ω, hω, rfl⟩
    let y : ℕ → A := oneBlockCode (kriegerLabel S) ω
    obtain ⟨u, huL, huF⟩ := (ω 0).val.1.property
    have hind : ∀ k : ℕ, u ++ prefixWord y k ∈ prefixLanguage S ∧
        (ω k).val.1.val = followerSet S (u ++ prefixWord y k) := fun k ↦ by
      induction k with
      | zero => simpa using ⟨huL, huF.symm⟩
      | succ k ih =>
        have ha_mem : [y k] ∈ followerSet S (u ++ prefixWord y k) := ih.2 ▸ (ω k).property
        have hstep : u ++ prefixWord y (k + 1) ∈ prefixLanguage S := by
          rw [prefixWord_succ, ← List.append_assoc]; exact mem_followerSet_iff.mp ha_mem
        have htrans := kriegerMatrix_apply_eq_one_iff.mp (mem_oneSidedMarkovShift_iff.mp hω k)
        refine ⟨hstep, ?_⟩
        rw [htrans, ih.2, prefixWord_succ, ← List.append_assoc, followerSet_append_singleton]; rfl
    refine mem_of_isClosed_of_forall_prefixWord_mem Y.isClosed fun k ↦ ?_
    obtain ⟨z, hzY, hpre⟩ := (hind k).1
    rw [List.length_append, length_prefixWord, prefixWord_add] at hpre
    refine ⟨shift u.length z, Y.mapsTo u.length hzY, ?_⟩
    rw [length_prefixWord]; exact (List.append_inj hpre (length_prefixWord z u.length)).2
  · let ω : ℕ → kriegerState S := fun n ↦ ⟨(⟨followerSet S (prefixWord y n),
        followerSet_mem_followerSetFamily (prefixWord_mem_prefixLanguage hy n)⟩, y n),
      mem_followerSet_iff.mpr (prefixWord_succ y n ▸ prefixWord_mem_prefixLanguage hy (n + 1))⟩
    refine ⟨ω, mem_oneSidedMarkovShift_iff.mpr fun n ↦ kriegerMatrix_apply_eq_one_iff.mpr ?_, rfl⟩
    exact (congrArg (followerSet S) (prefixWord_succ y n)).trans
      (followerSet_append_singleton S (prefixWord y n) (y n))
end KriegerPresentation
section FollowerSetFiniteness
/-- Implication `(ii) → (iii)` of the Weiss--Krieger theorem: the `1`-block image of any one-sided
Markov shift over a finite state space has a finite family of word follower sets. -/
theorem finite_followerSetFamily_oneBlockCode_markovShift {Q A : Type*} [TopologicalSpace Q]
    [DiscreteTopology Q] [Finite Q] (M : Matrix Q Q ℕ) (lbl : Q → A) :
    (followerSetFamily (oneBlockCode lbl '' (oneSidedMarkovShift M : Set (ℕ → Q)))).Finite := by
  let Y : Set (ℕ → A) := oneBlockCode lbl '' (oneSidedMarkovShift M : Set (ℕ → Q))
  let termStates : List A → Set Q := fun u ↦ {q : Q | ∃ ω ∈ oneSidedMarkovShift M,
    prefixWord (oneBlockCode lbl ω) u.length = u ∧ ω (u.length - 1) = q}
  let rebuild : Set Q → Set (List A) := fun S ↦ {[]} ∪ {v : List A | v ≠ [] ∧ ∃ q ∈ S,
    ∃ ω' ∈ oneSidedMarkovShift M, M q (ω' 0) = 1 ∧ prefixWord (oneBlockCode lbl ω') v.length = v}
  have hdet : ∀ u ∈ prefixLanguage Y, u ≠ [] → followerSet Y u = rebuild (termStates u) := by
    intro u huL hune
    have hm : 0 < u.length := List.length_pos_iff.mpr hune
    ext v
    by_cases hv : v = []
    · subst hv; simp [rebuild, huL]
    · simp only [mem_followerSet_iff, rebuild, mem_union, mem_singleton_iff, hv, false_or,
        Set.mem_ofPred_eq]
      refine ⟨fun huv ↦ ⟨hv, ?_⟩, fun ⟨_, q, ⟨ω₀, hω₀, hpre₀, hq₀⟩, ω', hω', hMq, hpre'⟩ ↦ ?_⟩
      · rcases huv with ⟨_, ⟨ω, hω, rfl⟩, hpre⟩
        rw [List.length_append, prefixWord_add] at hpre
        obtain ⟨hpre_u, hpre_v⟩ :=
          List.append_inj hpre (length_prefixWord (oneBlockCode lbl ω) u.length)
        refine ⟨ω (u.length - 1), ⟨ω, hω, hpre_u, rfl⟩, shift u.length ω,
          (oneSidedMarkovShift M).mapsTo u.length hω, ?_, hpre_v⟩
        simpa [Nat.sub_add_cancel hm] using mem_oneSidedMarkovShift_iff.mp hω (u.length - 1)
      · let ω : ℕ → Q := fun n ↦ if n < u.length then ω₀ n else ω' (n - u.length)
        have hω : ω ∈ oneSidedMarkovShift M := mem_oneSidedMarkovShift_iff.mpr fun n ↦ by
          by_cases hn1 : n + 1 < u.length
          · simpa [ω, show n < u.length by omega, hn1] using mem_oneSidedMarkovShift_iff.mp hω₀ n
          · by_cases hn : n < u.length
            · have hleft_n : ω n = q := (ite_eq_left hn).trans ((by omega : n = u.length - 1) ▸ hq₀)
              have hright_n : ω (n + 1) = ω' 0 :=
                (ite_eq_right hn1).trans (by rw [show n + 1 - u.length = 0 by omega])
              rw [hleft_n, hright_n]; exact hMq
            · simpa [ω, hn, hn1, show n + 1 - u.length = (n - u.length) + 1 by omega] using
                mem_oneSidedMarkovShift_iff.mp hω' (n - u.length)
        refine ⟨oneBlockCode lbl ω, ⟨ω, hω, rfl⟩, ?_⟩
        have hleft : prefixWord (oneBlockCode lbl ω) u.length = u :=
          (List.ext_getElem (by simp) fun i hi₁ _ ↦ by
            simp [ω, show i < u.length by simpa using hi₁]).trans hpre₀
        have hshift : shift u.length (oneBlockCode lbl ω) = oneBlockCode lbl ω' :=
          funext fun _ ↦ by simp [ω]
        rw [List.length_append, prefixWord_add, hleft, hshift, hpre']
  refine ((Set.finite_univ.image rebuild).insert (followerSet Y [])).subset ?_
  rintro _ ⟨u, huL, rfl⟩
  by_cases hu : u = []
  · subst hu; exact mem_insert _ _
  · rw [hdet u huL hu]; exact mem_insert_of_mem _ ⟨termStates u, mem_univ _, rfl⟩
end FollowerSetFiniteness
section WeissRecoding
variable {A : Type u} [TopologicalSpace A] [DiscreteTopology A]
/-- Forward recoding `(i) → (ii)` of the Weiss--Krieger theorem: every one-sided sofic shift over a
discrete alphabet admits a finite `{0, 1}` labeled Markov presentation. -/
theorem Subshift.IsSofic.exists_oneBlockCode_markovShift {Y : Subshift A ℕ} (hY : Y.IsSofic) :
    ∃ (Q : Type u) (_ : TopologicalSpace Q) (_ : DiscreteTopology Q) (_ : Finite Q)
      (M : Matrix Q Q ℕ) (lbl : Q → A),
      M.IsZeroOne ∧
        (Y : Set (ℕ → A)) = oneBlockCode lbl '' (oneSidedMarkovShift M : Set (ℕ → Q)) := by
  by_cases hY_ne : (Y : Set (ℕ → A)).Nonempty
  · rcases hY with ⟨B, tB, dB, fB, iB, X, Φ, hX_sft, hΦ_fac⟩
    obtain ⟨y₀, _⟩ := hY_ne
    have _ : Nonempty A := ⟨y₀ 0⟩
    obtain ⟨U, f, hf⟩ := (X.isMorphism_iff_exists_slidingBlockCode Y Φ).mp hΦ_fac.1
    obtain ⟨W, F, hFW, rfl⟩ := hX_sft.exists_hasWindow
    let N : ℕ := max (U.sup id) (W.sup id) + 1
    have hN : 0 < N := Nat.succ_pos _
    have hu_lt : ∀ u : U, u.val < N := fun u ↦ by
      have hle : u.val ≤ U.sup id := Finset.le_sup (f := id) u.property; omega
    have hF_range : ∀ p ∈ F, p.support ⊆ Finset.range (N + 1) := fun p hp h hh ↦ by
      have hle : h ≤ W.sup id := Finset.le_sup (f := id) (hFW p hp hh)
      exact Finset.mem_range.mpr (by omega)
    let lbl : (Fin N → B) → A := fun q ↦ f fun u ↦ q ⟨u.val, hu_lt u⟩
    have hrec : ∀ x : Subshift.ofForbidden F,
        oneBlockCode lbl (higherBlockMap N x.val) = (Φ x : ℕ → A) := fun x ↦ by
      rw [hf x]; ext n; simp [lbl]
    have hmarkov :=
      congrArg SetLike.coe (higherBlock_ofForbidden_eq_oneSidedMarkovShift hN hF_range)
    rw [Subshift.higherBlock_def] at hmarkov
    refine ⟨Fin N → B, inferInstance, inferInstance, inferInstance, sftMarkovMatrix hN F, lbl,
      isZeroOne_sftMarkovMatrix hN F, ?_⟩
    rw [← hmarkov, ← image_comp]; ext y
    refine ⟨fun hy ↦ ?_, fun ⟨x, hx, hy⟩ ↦ ?_⟩
    · obtain ⟨x, hx⟩ := hΦ_fac.2 ⟨y, hy⟩
      exact ⟨x.val, x.property, (hrec x).trans (congrArg Subtype.val hx)⟩
    · rw [← hy, Function.comp_apply, hrec ⟨x, hx⟩]; exact (Φ ⟨x, hx⟩).property
  · rw [not_nonempty_iff_eq_empty] at hY_ne
    refine ⟨PEmpty.{u + 1}, inferInstance, inferInstance, inferInstance, 0, PEmpty.elim,
      Matrix.IsZeroOne.zero, ?_⟩
    rw [hY_ne]; ext y
    simp only [mem_empty_iff_false, mem_image, false_iff, not_exists, not_and]
    exact fun ω ↦ PEmpty.elim (ω 0)

/-- Equivalence `(i) ↔ (ii)` of the Weiss--Krieger theorem (carrier-image form). -/
theorem Subshift.isSofic_iff_exists_oneBlockCode_markovShift {Y : Subshift A ℕ} :
    Y.IsSofic ↔ ∃ (Q : Type u) (_ : TopologicalSpace Q) (_ : DiscreteTopology Q) (_ : Finite Q)
      (M : Matrix Q Q ℕ) (lbl : Q → A), M.IsZeroOne ∧
        (Y : Set (ℕ → A)) = oneBlockCode lbl '' (oneSidedMarkovShift M : Set (ℕ → Q)) :=
  ⟨fun h ↦ h.exists_oneBlockCode_markovShift, fun ⟨_, _, _, _, M, lbl, _, hY⟩ ↦
    SetLike.coe_injective (hY.trans (coe_labeledMarkovShift M lbl).symm) ▸
      labeledMarkovShift_isSofic M lbl⟩

/-- Equivalence `(i) ↔ (ii)` of the Weiss--Krieger theorem (`labeledMarkovShift` form). -/
theorem Subshift.isSofic_iff_exists_labeledMarkovShift {Y : Subshift A ℕ} :
    Y.IsSofic ↔ ∃ (Q : Type u) (_ : TopologicalSpace Q) (_ : DiscreteTopology Q) (_ : Finite Q)
      (M : Matrix Q Q ℕ) (lbl : Q → A), M.IsZeroOne ∧ Y = labeledMarkovShift M lbl := by
  rw [Subshift.isSofic_iff_exists_oneBlockCode_markovShift]
  refine exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
    exists_congr fun M ↦ exists_congr fun lbl ↦ and_congr_right fun _ ↦
      ⟨fun h ↦ SetLike.coe_injective (h.trans (coe_labeledMarkovShift M lbl).symm),
        fun h ↦ (congrArg SetLike.coe h).trans (coe_labeledMarkovShift M lbl)⟩
end WeissRecoding
section WeissKrieger
variable {A : Type u} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
/-- **Krieger's Follower-Set Theorem** (`(i) ↔ (iii)`): `Y : Subshift A ℕ` is sofic if and only if
`followerSetFamily (Y : Set (ℕ → A))` is finite. -/
theorem Subshift.isSofic_iff_finite_followerSetFamily {Y : Subshift A ℕ} :
    Y.IsSofic ↔ (followerSetFamily (Y : Set (ℕ → A))).Finite := by
  rw [Subshift.isSofic_iff_exists_oneBlockCode_markovShift]
  exact ⟨fun ⟨_, _, _, _, M, lbl, _, hY⟩ ↦ hY ▸
      finite_followerSetFamily_oneBlockCode_markovShift M lbl,
    fun hfin ↦ ⟨kriegerState (Y : Set (ℕ → A)), inferInstance, inferInstance,
      finite_kriegerState hfin, kriegerMatrix (Y : Set (ℕ → A)), kriegerLabel (Y : Set (ℕ → A)),
      isZeroOne_kriegerMatrix _, (oneBlockCode_kriegerLabel_image_eq Y).symm⟩⟩

/-- **Weiss--Krieger Characterization of Sofic Shifts** (`List.TFAE` form): soficity, existence of
a finite `{0, 1}` labeled Markov presentation, and finiteness of `followerSetFamily` are mutually
equivalent for `Y : Subshift A ℕ`. -/
theorem Subshift.isSofic_tfae (Y : Subshift A ℕ) :
    List.TFAE [Y.IsSofic,
      ∃ (Q : Type u) (_ : TopologicalSpace Q) (_ : DiscreteTopology Q) (_ : Finite Q)
        (M : Matrix Q Q ℕ) (lbl : Q → A), M.IsZeroOne ∧
          (Y : Set (ℕ → A)) = oneBlockCode lbl '' (oneSidedMarkovShift M : Set (ℕ → Q)),
      (followerSetFamily (Y : Set (ℕ → A))).Finite] := by
  tfae_have 1 ↔ 2 := Subshift.isSofic_iff_exists_oneBlockCode_markovShift
  tfae_have 1 ↔ 3 := Subshift.isSofic_iff_finite_followerSetFamily
  tfae_finish
end WeissKrieger

/-! ### 5. Closure properties and strict hierarchy `SFT ⊊ Sofic ⊊ Subshift` -/

section UnionAndIntersectionPresentations
variable {Q₁ Q₂ A : Type*}
/-- Block-diagonal transition matrix on `Q₁ ⊕ Q₂` combining `M₁` on `Q₁` and `M₂` on `Q₂`. -/
def sumMarkovMatrix (M₁ : Matrix Q₁ Q₁ ℕ) (M₂ : Matrix Q₂ Q₂ ℕ) : Matrix (Q₁ ⊕ Q₂) (Q₁ ⊕ Q₂) ℕ :=
  Matrix.of fun x y ↦ match x, y with
    | .inl q₁, .inl q₁' => M₁ q₁ q₁' | .inr q₂, .inr q₂' => M₂ q₂ q₂' | _, _ => 0

/-- Definitional expansion of `sumMarkovMatrix`. -/
theorem sumMarkovMatrix_def (M₁ : Matrix Q₁ Q₁ ℕ) (M₂ : Matrix Q₂ Q₂ ℕ) :
    sumMarkovMatrix M₁ M₂ = Matrix.of fun x y ↦ match x, y with
      | .inl q₁, .inl q₁' => M₁ q₁ q₁' | .inr q₂, .inr q₂' => M₂ q₂ q₂' | _, _ => 0 := rfl

/-- The upper-left block of `sumMarkovMatrix M₁ M₂` is `M₁`. -/
@[simp, grind =] theorem sumMarkovMatrix_inl_inl (M₁ : Matrix Q₁ Q₁ ℕ) (M₂ : Matrix Q₂ Q₂ ℕ)
    (q₁ q₁' : Q₁) : sumMarkovMatrix M₁ M₂ (.inl q₁) (.inl q₁') = M₁ q₁ q₁' := rfl

/-- The lower-right block of `sumMarkovMatrix M₁ M₂` is `M₂`. -/
@[simp, grind =] theorem sumMarkovMatrix_inr_inr (M₁ : Matrix Q₁ Q₁ ℕ) (M₂ : Matrix Q₂ Q₂ ℕ)
    (q₂ q₂' : Q₂) : sumMarkovMatrix M₁ M₂ (.inr q₂) (.inr q₂') = M₂ q₂ q₂' := rfl

/-- Cross-block entries from `Q₁` to `Q₂` in `sumMarkovMatrix M₁ M₂` vanish. -/
@[simp, grind =] theorem sumMarkovMatrix_inl_inr (M₁ : Matrix Q₁ Q₁ ℕ) (M₂ : Matrix Q₂ Q₂ ℕ)
    (q₁ : Q₁) (q₂ : Q₂) : sumMarkovMatrix M₁ M₂ (.inl q₁) (.inr q₂) = 0 := rfl

/-- Cross-block entries from `Q₂` to `Q₁` in `sumMarkovMatrix M₁ M₂` vanish. -/
@[simp, grind =] theorem sumMarkovMatrix_inr_inl (M₁ : Matrix Q₁ Q₁ ℕ) (M₂ : Matrix Q₂ Q₂ ℕ)
    (q₂ : Q₂) (q₁ : Q₁) : sumMarkovMatrix M₁ M₂ (.inr q₂) (.inl q₁) = 0 := rfl

/-- `sumMarkovMatrix` preserves `Matrix.IsZeroOne`. -/
theorem isZeroOne_sumMarkovMatrix {M₁ : Matrix Q₁ Q₁ ℕ} {M₂ : Matrix Q₂ Q₂ ℕ}
    (h₁ : M₁.IsZeroOne) (h₂ : M₂.IsZeroOne) : (sumMarkovMatrix M₁ M₂).IsZeroOne := by
  rintro (q₁ | q₂) (q₁' | q₂'); exacts [h₁ q₁ q₁', .inl rfl, .inl rfl, h₂ q₂ q₂']

/-- Fiber-product state space `{(q₁, q₂) ∈ Q₁ × Q₂ | lbl₁ q₁ = lbl₂ q₂}`. -/
abbrev fiberProductState (lbl₁ : Q₁ → A) (lbl₂ : Q₂ → A) : Type _ :=
  {p : Q₁ × Q₂ // lbl₁ p.1 = lbl₂ p.2}

/-- Tensor-product transition matrix on `fiberProductState lbl₁ lbl₂`. -/
def fiberMarkovMatrix (lbl₁ : Q₁ → A) (lbl₂ : Q₂ → A)
    (M₁ : Matrix Q₁ Q₁ ℕ) (M₂ : Matrix Q₂ Q₂ ℕ) :
    Matrix (fiberProductState lbl₁ lbl₂) (fiberProductState lbl₁ lbl₂) ℕ :=
  Matrix.of fun p p' ↦ M₁ p.val.1 p'.val.1 * M₂ p.val.2 p'.val.2

/-- Definitional expansion of `fiberMarkovMatrix`. -/
theorem fiberMarkovMatrix_def (lbl₁ : Q₁ → A) (lbl₂ : Q₂ → A)
    (M₁ : Matrix Q₁ Q₁ ℕ) (M₂ : Matrix Q₂ Q₂ ℕ) :
    fiberMarkovMatrix lbl₁ lbl₂ M₁ M₂ =
      Matrix.of fun p p' ↦ M₁ p.val.1 p'.val.1 * M₂ p.val.2 p'.val.2 := rfl

/-- Entrywise evaluation of `fiberMarkovMatrix`. -/
@[simp, grind =] theorem fiberMarkovMatrix_apply (lbl₁ : Q₁ → A) (lbl₂ : Q₂ → A)
    (M₁ : Matrix Q₁ Q₁ ℕ) (M₂ : Matrix Q₂ Q₂ ℕ) (p p' : fiberProductState lbl₁ lbl₂) :
    fiberMarkovMatrix lbl₁ lbl₂ M₁ M₂ p p' = M₁ p.val.1 p'.val.1 * M₂ p.val.2 p'.val.2 := rfl

/-- `fiberMarkovMatrix` preserves `Matrix.IsZeroOne`. -/
theorem isZeroOne_fiberMarkovMatrix (lbl₁ : Q₁ → A) (lbl₂ : Q₂ → A)
    {M₁ : Matrix Q₁ Q₁ ℕ} {M₂ : Matrix Q₂ Q₂ ℕ} (h₁ : M₁.IsZeroOne) (h₂ : M₂.IsZeroOne) :
    (fiberMarkovMatrix lbl₁ lbl₂ M₁ M₂).IsZeroOne := fun p p' ↦ by
  rcases h₁ p.val.1 p'.val.1 with hm₁ | hm₁ <;> rcases h₂ p.val.2 p'.val.2 with hm₂ | hm₂ <;>
    simp [hm₁, hm₂]

/-- Common `1`-block label map `(q₁, q₂) ↦ lbl₁ q₁` on `fiberProductState lbl₁ lbl₂`. -/
def fiberLabel (lbl₁ : Q₁ → A) (lbl₂ : Q₂ → A) (p : fiberProductState lbl₁ lbl₂) : A := lbl₁ p.val.1

/-- Evaluation of `fiberLabel` at a fiber-product state `p`. -/
@[simp, grind =] theorem fiberLabel_apply (lbl₁ : Q₁ → A) (lbl₂ : Q₂ → A)
    (p : fiberProductState lbl₁ lbl₂) : fiberLabel lbl₁ lbl₂ p = lbl₁ p.val.1 := rfl
variable [TopologicalSpace Q₁] [DiscreteTopology Q₁] [Finite Q₁]
  [TopologicalSpace Q₂] [DiscreteTopology Q₂] [Finite Q₂]
  [TopologicalSpace A] [T2Space A]
/-- Disjoint-sum presentation of `labeledMarkovShift M₁ lbl₁ ⊔ labeledMarkovShift M₂ lbl₂`. -/
theorem labeledMarkovShift_sumMarkovMatrix (M₁ : Matrix Q₁ Q₁ ℕ) (lbl₁ : Q₁ → A)
    (M₂ : Matrix Q₂ Q₂ ℕ) (lbl₂ : Q₂ → A) :
    labeledMarkovShift (sumMarkovMatrix M₁ M₂) (Sum.elim lbl₁ lbl₂) =
      labeledMarkovShift M₁ lbl₁ ⊔ labeledMarkovShift M₂ lbl₂ := by
  ext y
  rw [mem_labeledMarkovShift_iff, Subshift.mem_sup, mem_labeledMarkovShift_iff,
    mem_labeledMarkovShift_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨ω, hω, rfl⟩
    rcases h0 : ω 0 with q₀ | q₀
    · have hall : ∀ n : ℕ, ∃ q : Q₁, ω n = .inl q := fun n ↦ by
        induction n with
        | zero => exact ⟨q₀, h0⟩
        | succ n ih =>
          rcases ih with ⟨q, hq⟩; rcases hnext : ω (n + 1) with q' | q'
          · exact ⟨q', rfl⟩
          · have hm := mem_oneSidedMarkovShift_iff.mp hω n
            rw [hq, hnext, sumMarkovMatrix_inl_inr] at hm; exact absurd hm (by decide)
      choose ω₁ hω₁ using hall
      refine .inl ⟨ω₁, mem_oneSidedMarkovShift_iff.mpr fun n ↦ ?_, funext fun n ↦ by simp [hω₁ n]⟩
      have hm := mem_oneSidedMarkovShift_iff.mp hω n; rwa [hω₁ n, hω₁ (n + 1)] at hm
    · have hall : ∀ n : ℕ, ∃ q : Q₂, ω n = .inr q := fun n ↦ by
        induction n with
        | zero => exact ⟨q₀, h0⟩
        | succ n ih =>
          rcases ih with ⟨q, hq⟩; rcases hnext : ω (n + 1) with q' | q'
          · have hm := mem_oneSidedMarkovShift_iff.mp hω n
            rw [hq, hnext, sumMarkovMatrix_inr_inl] at hm; exact absurd hm (by decide)
          · exact ⟨q', rfl⟩
      choose ω₂ hω₂ using hall
      refine .inr ⟨ω₂, mem_oneSidedMarkovShift_iff.mpr fun n ↦ ?_, funext fun n ↦ by simp [hω₂ n]⟩
      have hm := mem_oneSidedMarkovShift_iff.mp hω n; rwa [hω₂ n, hω₂ (n + 1)] at hm
  · rintro (⟨ω₁, hω₁, rfl⟩ | ⟨ω₂, hω₂, rfl⟩)
    · exact ⟨fun n ↦ .inl (ω₁ n),
        mem_oneSidedMarkovShift_iff.mpr fun n ↦ mem_oneSidedMarkovShift_iff.mp hω₁ n, rfl⟩
    · exact ⟨fun n ↦ .inr (ω₂ n),
        mem_oneSidedMarkovShift_iff.mpr fun n ↦ mem_oneSidedMarkovShift_iff.mp hω₂ n, rfl⟩

/-- Fiber-product presentation of `labeledMarkovShift M₁ lbl₁ ⊓ labeledMarkovShift M₂ lbl₂`. -/
theorem labeledMarkovShift_fiberMarkovMatrix (M₁ : Matrix Q₁ Q₁ ℕ) (lbl₁ : Q₁ → A)
    (M₂ : Matrix Q₂ Q₂ ℕ) (lbl₂ : Q₂ → A) :
    labeledMarkovShift (fiberMarkovMatrix lbl₁ lbl₂ M₁ M₂) (fiberLabel lbl₁ lbl₂) =
      labeledMarkovShift M₁ lbl₁ ⊓ labeledMarkovShift M₂ lbl₂ := by
  have hmul : ∀ {a b : ℕ}, a * b = 1 → a = 1 ∧ b = 1 := fun {a b} h ↦ by
    have ha0 : 0 < a := Nat.pos_of_ne_zero fun ha ↦ by simp [ha] at h
    have hb0 : 0 < b := Nat.pos_of_ne_zero fun hb ↦ by simp [hb] at h
    have ha1 : a ≤ 1 := h ▸ Nat.le_mul_of_pos_right a hb0
    have hb1 : b ≤ 1 := h ▸ Nat.le_mul_of_pos_left b ha0
    exact ⟨by omega, by omega⟩
  ext y
  rw [mem_labeledMarkovShift_iff, Subshift.mem_inf, mem_labeledMarkovShift_iff,
    mem_labeledMarkovShift_iff]
  refine ⟨fun ⟨ω, hω, hy⟩ ↦ ⟨⟨fun n ↦ (ω n).val.1, mem_oneSidedMarkovShift_iff.mpr fun n ↦
      (hmul (mem_oneSidedMarkovShift_iff.mp hω n)).1, hy⟩,
    ⟨fun n ↦ (ω n).val.2, mem_oneSidedMarkovShift_iff.mpr fun n ↦
      (hmul (mem_oneSidedMarkovShift_iff.mp hω n)).2,
      (funext fun n ↦ ((ω n).property).symm).trans hy⟩⟩, ?_⟩
  rintro ⟨⟨ω₁, hω₁, rfl⟩, ⟨ω₂, hω₂, heq⟩⟩
  refine ⟨fun n ↦ ⟨(ω₁ n, ω₂ n), (congrFun heq n).symm⟩, mem_oneSidedMarkovShift_iff.mpr fun n ↦ by
    rw [fiberMarkovMatrix_apply, mem_oneSidedMarkovShift_iff.mp hω₁ n,
      mem_oneSidedMarkovShift_iff.mp hω₂ n, mul_one], rfl⟩
end UnionAndIntersectionPresentations
section UnionAndIntersectionClosure
variable {A : Type u} [TopologicalSpace A] [DiscreteTopology A]
/-- Binary union closure of one-sided sofic shifts over a discrete alphabet. -/
theorem Subshift.IsSofic.sup {Y₁ Y₂ : Subshift A ℕ} (h₁ : Y₁.IsSofic) (h₂ : Y₂.IsSofic) :
    (Y₁ ⊔ Y₂).IsSofic := by
  obtain ⟨_, _, _, _, M₁, lbl₁, _, rfl⟩ := Subshift.isSofic_iff_exists_labeledMarkovShift.mp h₁
  obtain ⟨_, _, _, _, M₂, lbl₂, _, rfl⟩ := Subshift.isSofic_iff_exists_labeledMarkovShift.mp h₂
  exact labeledMarkovShift_sumMarkovMatrix M₁ lbl₁ M₂ lbl₂ ▸
    labeledMarkovShift_isSofic (sumMarkovMatrix M₁ M₂) (Sum.elim lbl₁ lbl₂)

/-- Binary intersection closure of one-sided sofic shifts over a discrete alphabet. -/
theorem Subshift.IsSofic.inf {Y₁ Y₂ : Subshift A ℕ} (h₁ : Y₁.IsSofic) (h₂ : Y₂.IsSofic) :
    (Y₁ ⊓ Y₂).IsSofic := by
  obtain ⟨_, _, _, _, M₁, lbl₁, _, rfl⟩ := Subshift.isSofic_iff_exists_labeledMarkovShift.mp h₁
  obtain ⟨_, _, _, _, M₂, lbl₂, _, rfl⟩ := Subshift.isSofic_iff_exists_labeledMarkovShift.mp h₂
  exact labeledMarkovShift_fiberMarkovMatrix M₁ lbl₁ M₂ lbl₂ ▸
    labeledMarkovShift_isSofic (fiberMarkovMatrix lbl₁ lbl₂ M₁ M₂) (fiberLabel lbl₁ lbl₂)
end UnionAndIntersectionClosure
section SunnySideUpAndHierarchy
/-- Transition matrix of the `3`-state Markov presentation of `sunnySideUpSubshift`
(`0 → 0`, `0 → 1`, `1 → 2`, `2 → 2`). -/
def sunnySideUpMatrix : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ (j = 0 ∨ j = 1)) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 2) then 1 else 0

/-- Definitional expansion of `sunnySideUpMatrix`. -/
theorem sunnySideUpMatrix_def :
    sunnySideUpMatrix = Matrix.of fun i j ↦
      if (i = 0 ∧ (j = 0 ∨ j = 1)) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 2) then 1 else 0 := rfl

/-- Allowed transitions of `sunnySideUpMatrix`: `0 → 0`, `0 → 1`, `1 → 2`, and `2 → 2`. -/
@[simp, grind =] theorem sunnySideUpMatrix_eq_one_iff {i j : Fin 3} :
    sunnySideUpMatrix i j = 1 ↔
      (i = 0 ∧ (j = 0 ∨ j = 1)) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 2) := by
  change (if _ then (1 : ℕ) else 0) = 1 ↔ _
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

/-- `sunnySideUpMatrix` is a `{0, 1}`-matrix. -/
theorem isZeroOne_sunnySideUpMatrix : sunnySideUpMatrix.IsZeroOne := fun _ _ ↦ by
  change (if _ then (1 : ℕ) else 0) = 0 ∨ (if _ then (1 : ℕ) else 0) = 1
  split_ifs <;> simp

/-- State labeling `0 ↦ false, 1 ↦ true, 2 ↦ false` on `Fin 3` presenting `sunnySideUpSubshift`. -/
def sunnySideUpLabel (i : Fin 3) : Bool := decide (i = 1)

/-- Evaluation of `sunnySideUpLabel` at a state `i : Fin 3`. -/
@[simp, grind =] theorem sunnySideUpLabel_apply (i : Fin 3) :
    sunnySideUpLabel i = decide (i = 1) := rfl

private theorem sunnySideUp_walk_eq_two {ω : ℕ → Fin 3}
    (hω : ω ∈ oneSidedMarkovShift sunnySideUpMatrix) {k : ℕ} (hk : ω k ≠ 0) :
    ∀ d : ℕ, ω (k + (d + 1)) = 2 := fun d ↦ by
  induction d with
  | zero =>
    rcases sunnySideUpMatrix_eq_one_iff.mp (mem_oneSidedMarkovShift_iff.mp hω k) with
      ⟨h0, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
    · exact absurd h0 hk
    · exact h2
    · exact h2
  | succ d ih =>
    have hm := sunnySideUpMatrix_eq_one_iff.mp (mem_oneSidedMarkovShift_iff.mp hω (k + (d + 1)))
    rw [ih] at hm
    rcases hm with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
    · exact absurd h0 (by decide)
    · exact absurd h1 (by decide)
    · simpa only [Nat.add_assoc] using h2

/-- Explicit `3`-state labeled Markov presentation of `sunnySideUpSubshift`. -/
theorem sunnySideUpSubshift_eq_labeledMarkovShift :
    sunnySideUpSubshift = labeledMarkovShift sunnySideUpMatrix sunnySideUpLabel := by
  ext x
  rw [mem_sunnySideUpSubshift_iff, mem_labeledMarkovShift_iff]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · by_cases hex : ∃ k : ℕ, x k = true
    · rcases hex with ⟨k, hxk⟩
      let ω : ℕ → Fin 3 := fun n ↦ if n < k then 0 else if n = k then 1 else 2
      refine ⟨ω, mem_oneSidedMarkovShift_iff.mpr fun n ↦ sunnySideUpMatrix_eq_one_iff.mpr ?_,
        funext fun n ↦ ?_⟩
      · dsimp only [ω]
        rcases lt_trichotomy (n + 1) k with hlt | heq | hgt
        · simp [show n < k by omega, hlt]
        · simp [show n < k by omega, heq]
        · rcases lt_trichotomy n k with hnk | rfl | hkn
          · omega
          · simp [show ¬ n + 1 < n by omega]
          · simp [show ¬ n < k by omega, show n ≠ k by omega,
              show ¬ n + 1 < k by omega, show n + 1 ≠ k by omega]
      · simp only [oneBlockCode_apply, sunnySideUpLabel_apply, ω]
        by_cases hnk : n = k
        · subst hnk; simp [hxk]
        · have hfalse : x n = false := by
            cases hxn : x n
            · rfl
            · exact False.elim (hx n k hnk ⟨hxn, hxk⟩)
          rcases lt_or_gt_of_ne hnk with hlt | hgt
          · simp [hlt, hfalse]
          · simp [show ¬ n < k by omega, hnk, hfalse]
    · push Not at hex
      exact ⟨fun _ ↦ 2, mem_oneSidedMarkovShift_iff.mpr fun _ ↦ by simp,
        funext fun n ↦ by simp [Bool.eq_false_iff.mpr (hex n)]⟩
  · rintro ⟨ω, hω, rfl⟩ i j hij ⟨hi, hj⟩
    have hi1 : ω i = 1 := of_decide_eq_true hi
    have hj1 : ω j = 1 := of_decide_eq_true hj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have h2 := sunnySideUp_walk_eq_two hω (by rw [hi1]; decide) (j - i - 1)
      rw [show i + (j - i - 1 + 1) = j by omega, hj1] at h2; exact absurd h2 (by decide)
    · have h2 := sunnySideUp_walk_eq_two hω (by rw [hj1]; decide) (i - j - 1)
      rw [show j + (i - j - 1 + 1) = i by omega, hi1] at h2; exact absurd h2 (by decide)

/-- The sunny-side-up subshift on `ℕ → Bool` is sofic. -/
theorem sunnySideUpSubshift_isSofic : sunnySideUpSubshift.IsSofic :=
  sunnySideUpSubshift_eq_labeledMarkovShift ▸
    labeledMarkovShift_isSofic sunnySideUpMatrix sunnySideUpLabel

/-- Separation of sofic shifts from subshifts of finite type on `ℕ → Bool`. -/
theorem exists_isSofic_and_not_isOfFiniteType :
    ∃ Y : Subshift Bool ℕ, Y.IsSofic ∧ ¬ Y.IsOfFiniteType :=
  ⟨sunnySideUpSubshift, sunnySideUpSubshift_isSofic, not_sunnySideUpSubshift_isOfFiniteType⟩

/-- The **increasing-gap subshift** `Y_gap` on `ℕ → Bool`, consisting of all sequences `x` in
which every triple `i < j < k` of `true` positions satisfies `j - i ≤ k - j`. -/
def increasingGapSubshift : Subshift Bool ℕ where
  carrier := {x : ℕ → Bool | ∀ i j k : ℕ, i < j → j < k →
    x i = true → x j = true → x k = true → j - i ≤ k - j}
  isClosed := by
    have heq : {x : ℕ → Bool | ∀ i j k : ℕ, i < j → j < k →
        x i = true → x j = true → x k = true → j - i ≤ k - j} =
      ⋂ (i : ℕ) (j : ℕ) (k : ℕ) (_ : i < j) (_ : j < k) (_ : ¬ j - i ≤ k - j),
        (fun x : ℕ → Bool ↦ (x i, x j, x k)) ⁻¹' {(true, true, true)}ᶜ := by
      ext x; simp only [Set.mem_ofPred_eq, mem_iInter, mem_preimage, mem_compl_iff,
        mem_singleton_iff, Prod.mk.injEq]
      exact ⟨fun h i j k hij hjk hnot ⟨hi, hj, hk⟩ ↦ hnot (h i j k hij hjk hi hj hk),
        fun h i j k hij hjk hi hj hk ↦ by_contra fun hnot ↦ h i j k hij hjk hnot ⟨hi, hj, hk⟩⟩
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun k ↦
      isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
        (isClosed_discrete _).preimage
          ((continuous_apply i).prodMk ((continuous_apply j).prodMk (continuous_apply k)))
  mapsTo r x hx i j k hij hjk hxi hxj hxk := by
    have hle := hx (r + i) (r + j) (r + k) (by omega) (by omega) hxi hxj hxk; omega

/-- Definitional expansion of the carrier of `increasingGapSubshift`. -/
theorem increasingGapSubshift_def :
    (increasingGapSubshift : Set (ℕ → Bool)) =
      {x : ℕ → Bool | ∀ i j k : ℕ, i < j → j < k →
        x i = true → x j = true → x k = true → j - i ≤ k - j} := rfl

/-- A sequence `x : ℕ → Bool` belongs to `increasingGapSubshift` if and only if successive gaps
between `true` positions are nondecreasing. -/
@[simp, grind =] theorem mem_increasingGapSubshift_iff {x : ℕ → Bool} :
    x ∈ increasingGapSubshift ↔ ∀ i j k : ℕ, i < j → j < k →
      x i = true → x j = true → x k = true → j - i ≤ k - j := Iff.rfl

/-- The all-`false` sequence belongs to `increasingGapSubshift`. -/
theorem const_false_mem_increasingGapSubshift :
    (fun _ : ℕ ↦ false) ∈ increasingGapSubshift := by simp

/-- `increasingGapSubshift` is nonempty (`⊥ < increasingGapSubshift`). -/
theorem bot_lt_increasingGapSubshift : ⊥ < increasingGapSubshift :=
  bot_lt_iff_ne_bot.mpr <| Subshift.coe_nonempty.mp ⟨_, const_false_mem_increasingGapSubshift⟩

/-- `increasingGapSubshift` is strictly contained in the full shift `⊤`. -/
theorem increasingGapSubshift_lt_top : increasingGapSubshift < ⊤ := by
  refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
  let x : ℕ → Bool := fun n ↦ decide (n = 0 ∨ n = 2 ∨ n = 3)
  have hx : x ∈ increasingGapSubshift := htop ▸ Subshift.mem_top x
  have hle := mem_increasingGapSubshift_iff.mp hx 0 2 3 (by omega) (by omega)
    (by simp [x]) (by simp [x]) (by simp [x])
  omega

private abbrev gapPrefixWord (m : ℕ) : List Bool :=
  List.ofFn fun i : Fin (m + 1) ↦ decide (i.val = 0 ∨ i.val = m)

private abbrev gapFollowerWord (n : ℕ) : List Bool :=
  List.ofFn fun i : Fin n ↦ decide (i.val + 1 = n)

private theorem gapPrefixWord_mem_prefixLanguage (m : ℕ) :
    gapPrefixWord m ∈ prefixLanguage (increasingGapSubshift : Set (ℕ → Bool)) := by
  refine ⟨fun t ↦ decide (t = 0 ∨ t = m), mem_increasingGapSubshift_iff.mpr fun i j k _ _ hi hj hk ↦
    ?_, prefixWord_eq_iff.mpr ⟨rfl, fun t ht ↦ (List.getElem_ofFn ht).symm⟩⟩
  have hi' := of_decide_eq_true hi; have hj' := of_decide_eq_true hj
  have hk' := of_decide_eq_true hk; omega

private theorem gapFollowerWord_mem_followerSet_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    gapFollowerWord n ∈
      followerSet (increasingGapSubshift : Set (ℕ → Bool)) (gapPrefixWord m) ↔ m ≤ n := by
  refine ⟨fun ⟨z, hz, hpre⟩ ↦ ?_, fun hle ↦ ?_⟩
  · have hlen : (gapPrefixWord m ++ gapFollowerWord n).length = m + 1 + n := by
      rw [List.length_append, List.length_ofFn, List.length_ofFn]
    have hget := (prefixWord_eq_iff.mp hpre).2
    have hz0 : z 0 = true := by
      have h0 : 0 < (gapPrefixWord m).length := by simp
      rw [hget 0 (by omega), List.getElem_append_left h0, List.getElem_ofFn h0]; simp
    have hzm : z m = true := by
      have hm' : m < (gapPrefixWord m).length := by simp
      rw [hget m (by omega), List.getElem_append_left hm', List.getElem_ofFn hm']; simp
    have hzmn : z (m + n) = true := by
      have hge : (gapPrefixWord m).length ≤ m + n := by simp; omega
      have hlt : m + n - (gapPrefixWord m).length < (gapFollowerWord n).length := by simp; omega
      rw [hget (m + n) (by omega), List.getElem_append_right hge, List.getElem_ofFn hlt]
      simp [show m + n - (m + 1) + 1 = n by omega]
    have hgap := mem_increasingGapSubshift_iff.mp hz 0 m (m + n) (by omega) (by omega)
      hz0 hzm hzmn
    omega
  · let z : ℕ → Bool := fun t ↦ decide (t = 0 ∨ t = m ∨ t = m + n)
    have hz : z ∈ increasingGapSubshift :=
      mem_increasingGapSubshift_iff.mpr fun i j k _ _ hi hj hk ↦ by
        have hi' := of_decide_eq_true hi; have hj' := of_decide_eq_true hj
        have hk' := of_decide_eq_true hk; omega
    refine ⟨z, hz, prefixWord_eq_iff.mpr ⟨rfl, fun t ht ↦ ?_⟩⟩
    rcases lt_or_ge t (m + 1) with htm | htm
    · have htm' : t < (gapPrefixWord m).length := by simpa using htm
      rw [List.getElem_append_left htm', List.getElem_ofFn htm']
      simp only [z, decide_eq_decide]; omega
    · have hge : (gapPrefixWord m).length ≤ t := by simpa using htm
      have hlt : t - (gapPrefixWord m).length < (gapFollowerWord n).length := by
        simp only [List.length_append] at ht; omega
      rw [List.getElem_append_right hge, List.getElem_ofFn hlt]
      simp only [z, List.length_ofFn, decide_eq_decide]; omega

/-- The follower-set family of `increasingGapSubshift` is infinite: the follower sets of
`1 0^{m-1} 1` (`m ≥ 1`) are pairwise distinct. -/
theorem followerSetFamily_increasingGapSubshift_infinite :
    (followerSetFamily (increasingGapSubshift : Set (ℕ → Bool))).Infinite := by
  let S : Set (ℕ → Bool) := (increasingGapSubshift : Set (ℕ → Bool))
  let F : ℕ → Set (List Bool) := fun k ↦ followerSet S (gapPrefixWord (k + 1))
  have hinj : Injective F := fun k₁ k₂ heq ↦ by
    have h₁ : gapFollowerWord (k₁ + 1) ∈ F k₁ ↔ gapFollowerWord (k₁ + 1) ∈ F k₂ := by rw [heq]
    have h₂ : gapFollowerWord (k₂ + 1) ∈ F k₁ ↔ gapFollowerWord (k₂ + 1) ∈ F k₂ := by rw [heq]
    simp only [F, S, gapFollowerWord_mem_followerSet_iff (Nat.succ_pos _) (Nat.succ_pos _)] at h₁ h₂
    omega
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨k, rfl⟩
  exact followerSet_mem_followerSetFamily (gapPrefixWord_mem_prefixLanguage (k + 1))

/-- `increasingGapSubshift` is **not** a sofic shift. -/
theorem not_increasingGapSubshift_isSofic : ¬ increasingGapSubshift.IsSofic :=
  Subshift.isSofic_iff_finite_followerSetFamily.not.mpr
    followerSetFamily_increasingGapSubshift_infinite

/-- Negative `[Nontrivial]` witness: there exists a nonempty proper subshift on `ℕ → Bool` that is
not sofic. -/
theorem exists_subshift_not_isSofic :
    ∃ Y : Subshift Bool ℕ, ⊥ < Y ∧ Y < ⊤ ∧ ¬ Y.IsSofic :=
  ⟨increasingGapSubshift, bot_lt_increasingGapSubshift, increasingGapSubshift_lt_top,
    not_increasingGapSubshift_isSofic⟩

/-- **Strict Hierarchy of One-Sided Subshifts** on `ℕ → Bool`:
`{X | X.IsOfFiniteType} ⊂ {X | X.IsSofic} ⊂ Set.univ`. -/
theorem sft_ssubset_sofic_and_sofic_ssubset_univ :
    {X : Subshift Bool ℕ | X.IsOfFiniteType} ⊂ {X : Subshift Bool ℕ | X.IsSofic} ∧
      {X : Subshift Bool ℕ | X.IsSofic} ⊂ (univ : Set (Subshift Bool ℕ)) :=
  ⟨ssubset_iff_subset_ne.mpr ⟨fun _ hX ↦ hX.isSofic, fun heq ↦
      not_sunnySideUpSubshift_isOfFiniteType
        ((Set.ext_iff.mp heq sunnySideUpSubshift).mpr sunnySideUpSubshift_isSofic)⟩,
    ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun heq ↦
      not_increasingGapSubshift_isSofic
        ((Set.ext_iff.mp heq increasingGapSubshift).mpr (mem_univ _))⟩⟩
end SunnySideUpAndHierarchy

/-! ### 6. Edge-labeled directed multigraph presentations -/

section EdgeLabeledPresentations
variable {E V : Type*} {A : Type u} [TopologicalSpace E] [DiscreteTopology E] [Finite E]
  [TopologicalSpace A] [T2Space A]
/-- The one-sided subshift presented by `(E, src, tgt, ell)`. -/
def labeledEdgeShift (src tgt : E → V) (ell : E → A) : Subshift A ℕ :=
  labeledMarkovShift (edgeTransitionMatrix src tgt) ell

/-- Definitional expansion of `labeledEdgeShift`. -/
theorem labeledEdgeShift_def (src tgt : E → V) (ell : E → A) :
    labeledEdgeShift src tgt ell = labeledMarkovShift (edgeTransitionMatrix src tgt) ell := rfl

/-- The underlying carrier of `labeledEdgeShift src tgt ell` is the `1`-block image of
`oneSidedEdgeShift src tgt`. -/
@[simp, norm_cast] theorem coe_labeledEdgeShift (src tgt : E → V) (ell : E → A) :
    ((labeledEdgeShift src tgt ell : Subshift A ℕ) : Set (ℕ → A)) =
      oneBlockCode ell '' (oneSidedEdgeShift src tgt : Set (ℕ → E)) := by
  rw [labeledEdgeShift_def, coe_labeledMarkovShift, oneSidedEdgeShift_def]

/-- Membership in `labeledEdgeShift src tgt ell` holds if and only if `y` is the `1`-block image
of some admissible edge sequence in `oneSidedEdgeShift src tgt`. -/
@[simp, grind =] theorem mem_labeledEdgeShift_iff {src tgt : E → V} {ell : E → A} {y : ℕ → A} :
    y ∈ labeledEdgeShift src tgt ell ↔
      ∃ ξ ∈ oneSidedEdgeShift src tgt, oneBlockCode ell ξ = y := by
  rw [← SetLike.mem_coe, coe_labeledEdgeShift, mem_image]; simp only [SetLike.mem_coe]

/-- Every subshift `labeledEdgeShift src tgt ell` over a finite discrete edge set is sofic. -/
theorem labeledEdgeShift_isSofic (src tgt : E → V) (ell : E → A) :
    (labeledEdgeShift src tgt ell).IsSofic :=
  labeledMarkovShift_isSofic (edgeTransitionMatrix src tgt) ell
end EdgeLabeledPresentations
section VertexEdgeEquivalence
/-- Conversely, every vertex-labeled Markov presentation `(Q, M, lbl)` coincides with the
edge-labeled multigraph presentation on `{e : Q × Q // M e.1 e.2 = 1}` with `src = Prod.fst`,
`tgt = Prod.snd`, and `ell e = lbl e.1.1`. -/
theorem labeledMarkovShift_eq_labeledEdgeShift {Q A : Type*} [TopologicalSpace Q]
    [DiscreteTopology Q] [Finite Q] [TopologicalSpace A] [T2Space A]
    (M : Matrix Q Q ℕ) (lbl : Q → A) :
    labeledMarkovShift M lbl = labeledEdgeShift (E := {e : Q × Q // M e.1 e.2 = 1})
      (fun e ↦ e.val.1) (fun e ↦ e.val.2) (fun e ↦ lbl e.val.1) := by
  ext y
  rw [mem_labeledMarkovShift_iff, mem_labeledEdgeShift_iff]
  refine ⟨fun ⟨ω, hω, hy⟩ ↦ ⟨fun n ↦ ⟨(ω n, ω (n + 1)), mem_oneSidedMarkovShift_iff.mp hω n⟩,
      mem_oneSidedEdgeShift_iff.mpr fun _ ↦ rfl, hy⟩, fun ⟨ξ, hξ, hy⟩ ↦ ?_⟩
  refine ⟨fun n ↦ (ξ n).val.1, mem_oneSidedMarkovShift_iff.mpr fun n ↦ ?_, hy⟩
  rw [← mem_oneSidedEdgeShift_iff.mp hξ n]; exact (ξ n).property
end VertexEdgeEquivalence
end SymbolicDynamics.FullShift
