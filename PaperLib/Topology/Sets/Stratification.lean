module

public import PaperLib.Topology.Sets.Constructible

import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Instances.Irrational

/-!
# Locally Finite Stratifications and Constructible Unions of Strata

This module develops indexed locally finite stratifications satisfying the relative frontier
condition (`Topology.IsStratification`, `Topology.Stratification`), stability operations on
stratifications, and constructible unions of strata (`Topology.IsConstructibleUnion`) on arbitrary
topological spaces, building on `PaperLib.Topology.Sets.Constructible`:

1. **Stratum combinators and locally finite stratifications**: `Topology.strataUnion`, elementary
   stratum combinators (`singletonStrata`, `emptyStrata`, `restrictStrata`, `extendComplStrata`,
   `piInterStrata`, `pullbackStrata`, `commonRefinementStrata`), `Topology.IsStratification`,
   `Topology.Stratification`, closed-target frontier unions, and frontier inclusion dichotomy.
2. **Stability operations**: restriction to unions of strata, open-complement extension of closed
   stratified subsets, finite indexed product intersections (with preconnected local-closure and
   closure-commuting criteria), continuous open-map pullbacks, and pairwise common refinements.
3. **Constructible unions and local openness dichotomy**: `Topology.IsConstructibleUnion`, compact
   and `NoetherianSpace` bridges to `Topology.IsTopConstructible` and `Topology.IsConstructible`,
   Boolean and adapted-pushforward operations, local openness dichotomy inside every nonempty open
   set, and Euclidean witnesses $\{0\}$ versus $\mathbb{Q}$ in $\mathbb{R}$.

## Main declarations

- `Topology.strataUnion`, `Topology.IsStratification`, `Topology.Stratification`,
  `Topology.IsStratification.subset_closure_of_inter_nonempty`.
- `Topology.Stratification.restrictUnion`, `Topology.Stratification.extendCompl`,
  `Topology.Stratification.piInter`,
  `Topology.Stratification.piInterOfIsPreconnectedOfLocalClosure`,
  `Topology.Stratification.piInterOfClosureInter`, `Topology.Stratification.pullbackOfIsOpenMap`,
  `Topology.Stratification.commonRefinement`,
  `Topology.Stratification.commonRefinementOfClosureInter`.
- `Topology.IsConstructibleUnion`, `Topology.IsConstructibleUnion.isTopConstructible_of_compact`,
  `Topology.IsConstructibleUnion.isConstructible_of_compact`,
  `Topology.IsConstructibleUnion.isConstructible_of_noetherian`,
  `Topology.IsConstructibleUnion.compl`, `Topology.IsConstructibleUnion.image_of_adapted`,
  `Topology.IsConstructibleUnion.exists_nonempty_isOpen_subset_or_compl_of_isOpen`,
  `Topology.not_isConstructibleUnion_rat_range_real`.
-/

public section

open Set Filter Function TopologicalSpace

namespace Topology

/-! ### Stratum family combinators -/

section StrataCombinators
variable {X : Type*} {A : Type*}
/-- The indexed union $\bigcup_{\alpha \in B} S(\alpha)$ of a family $S : A \to \mathcal{P}(X)$
over an index subset $B \subseteq A$. -/
def strataUnion (S : A → Set X) (B : Set A) : Set X := ⋃ α ∈ B, S α

/-- Definitional unfolding of `Topology.strataUnion`. -/
theorem strataUnion_def (S : A → Set X) (B : Set A) : strataUnion S B = ⋃ α ∈ B, S α := by rfl

/-- Membership characterization of `Topology.strataUnion`. -/
@[grind =] theorem mem_strataUnion {S : A → Set X} {B : Set A} {x : X} :
    x ∈ strataUnion S B ↔ ∃ α ∈ B, x ∈ S α := by simp [strataUnion_def]

/-- `Topology.strataUnion` over the empty index set is `∅`. -/
@[simp, grind =] theorem strataUnion_empty (S : A → Set X) : strataUnion S ∅ = ∅ := by
  simp [strataUnion_def]

/-- `Topology.strataUnion` over `Set.univ` equals `⋃ α, S α`. -/
@[simp, grind =] theorem strataUnion_univ (S : A → Set X) : strataUnion S univ = ⋃ α, S α := by
  simp [strataUnion_def]

/-- `Topology.strataUnion` over a singleton `{α}` equals `S α`. -/
@[simp, grind =] theorem strataUnion_singleton (S : A → Set X) (α : A) :
    strataUnion S {α} = S α := by simp [strataUnion_def]

/-- `Topology.strataUnion` distributes over binary unions of index subsets. -/
theorem strataUnion_union (S : A → Set X) (B₁ B₂ : Set A) :
    strataUnion S (B₁ ∪ B₂) = strataUnion S B₁ ∪ strataUnion S B₂ := biUnion_union B₁ B₂ S

/-- `Topology.strataUnion` is monotone in the index subset. -/
theorem strataUnion_mono {S : A → Set X} {B₁ B₂ : Set A} (h : B₁ ⊆ B₂) :
    strataUnion S B₁ ⊆ strataUnion S B₂ := biUnion_mono h fun _ _ ↦ Subset.rfl

/-- One-stratum family indexing a subset $Y \subseteq X$ over `Unit`. -/
def singletonStrata (Y : Set X) : Unit → Set X := fun _ ↦ Y

/-- Definitional unfolding of `Topology.singletonStrata`. -/
theorem singletonStrata_def (Y : Set X) : singletonStrata Y = fun _ ↦ Y := by rfl

/-- Evaluating `Topology.singletonStrata Y` at any `u : Unit` returns `Y`. -/
@[simp, grind =] theorem singletonStrata_apply (Y : Set X) (u : Unit) :
    singletonStrata Y u = Y := by rfl

variable (X) in
/-- Empty stratum family on $X$ indexed by `Empty`. -/
def emptyStrata : Empty → Set X := fun e ↦ e.elim

variable (X) in
/-- Definitional unfolding of `Topology.emptyStrata`. -/
theorem emptyStrata_def : emptyStrata X = fun e ↦ e.elim := by rfl

/-- Evaluating `Topology.emptyStrata X` on `e : Empty` reduces by `Empty.elim`. -/
@[simp, grind =] theorem emptyStrata_apply (e : Empty) : emptyStrata X e = e.elim := by rfl

/-- Restriction of a stratum family $S : A \to \mathcal{P}(X)$ to an index subset $B_0 \subseteq
A$. -/
def restrictStrata (S : A → Set X) (B₀ : Set A) : B₀ → Set X := fun β ↦ S β.val

/-- Definitional unfolding of `Topology.restrictStrata`. -/
theorem restrictStrata_def (S : A → Set X) (B₀ : Set A) :
    restrictStrata S B₀ = fun β ↦ S β.val := by rfl

/-- Evaluating `Topology.restrictStrata S B₀` at `β : B₀` returns `S β.1`. -/
@[simp, grind =] theorem restrictStrata_apply (S : A → Set X) (B₀ : Set A) (β : B₀) :
    restrictStrata S B₀ β = S β.val := by rfl

/-- Extension of a stratum family $S : A \to \mathcal{P}(X)$ on $Y \subseteq X$ by adjoining $X
\setminus Y$ at `none : Option A`. -/
def extendComplStrata (Y : Set X) (S : A → Set X) : Option A → Set X := fun o ↦ o.elim Yᶜ S

/-- Definitional unfolding of `Topology.extendComplStrata`. -/
theorem extendComplStrata_def (Y : Set X) (S : A → Set X) :
    extendComplStrata Y S = fun o ↦ o.elim Yᶜ S := by rfl

/-- Evaluating `Topology.extendComplStrata Y S` at `none` gives the complement `Yᶜ`. -/
@[simp, grind =] theorem extendComplStrata_none (Y : Set X) (S : A → Set X) :
    extendComplStrata Y S none = Yᶜ := by rfl

/-- Evaluating `Topology.extendComplStrata Y S` at `some α` gives `S α`. -/
@[simp, grind =] theorem extendComplStrata_some (Y : Set X) (S : A → Set X) (α : A) :
    extendComplStrata Y S (some α) = S α := by rfl

/-- Product intersection stratum family $\bigcap_{i \in I} S_i(f(i))$ indexed by tuples with
nonempty intersection. -/
def piInterStrata {I : Type*} {Aᵢ : I → Type*} (S : ∀ i, Aᵢ i → Set X) :
    {f : ∀ i, Aᵢ i // (⋂ i, S i (f i)).Nonempty} → Set X := fun f ↦ ⋂ i, S i (f.val i)

/-- Definitional unfolding of `Topology.piInterStrata`. -/
theorem piInterStrata_def {I : Type*} {Aᵢ : I → Type*} (S : ∀ i, Aᵢ i → Set X) :
    piInterStrata S = fun f ↦ ⋂ i, S i (f.val i) := by rfl

/-- Evaluating `Topology.piInterStrata S` at `f` returns `⋂ i, S i (f.1 i)`. -/
@[simp, grind =] theorem piInterStrata_apply {I : Type*} {Aᵢ : I → Type*} (S : ∀ i, Aᵢ i → Set X)
    (f : {f : ∀ i, Aᵢ i // (⋂ i, S i (f i)).Nonempty}) :
    piInterStrata S f = ⋂ i, S i (f.val i) := by rfl

/-- Pullback of a stratum family $S : A \to \mathcal{P}(X)$ along $g : X' \to X$, restricted to
indices with nonempty preimage. -/
def pullbackStrata {X' : Type*} (g : X' → X) (S : A → Set X) :
    {α : A // (g ⁻¹' S α).Nonempty} → Set X' := fun α ↦ g ⁻¹' S α.val

/-- Definitional unfolding of `Topology.pullbackStrata`. -/
theorem pullbackStrata_def {X' : Type*} (g : X' → X) (S : A → Set X) :
    pullbackStrata g S = fun α ↦ g ⁻¹' S α.val := by rfl

/-- Evaluating `Topology.pullbackStrata g S` at `α` returns `g ⁻¹' S α.1`. -/
@[simp, grind =] theorem pullbackStrata_apply {X' : Type*} (g : X' → X) (S : A → Set X)
    (α : {α : A // (g ⁻¹' S α).Nonempty}) : pullbackStrata g S α = g ⁻¹' S α.val := by rfl

/-- Pairwise common refinement of two stratum families $S_1 : A_1 \to \mathcal{P}(X)$ and $S_2 :
A_2 \to \mathcal{P}(X)$, indexed by pairs with nonempty intersection. -/
def commonRefinementStrata {A₁ A₂ : Type*} (S₁ : A₁ → Set X) (S₂ : A₂ → Set X) :
    {p : A₁ × A₂ // (S₁ p.1 ∩ S₂ p.2).Nonempty} → Set X := fun p ↦ S₁ p.val.1 ∩ S₂ p.val.2

/-- Definitional unfolding of `Topology.commonRefinementStrata`. -/
theorem commonRefinementStrata_def {A₁ A₂ : Type*} (S₁ : A₁ → Set X) (S₂ : A₂ → Set X) :
    commonRefinementStrata S₁ S₂ = fun p ↦ S₁ p.val.1 ∩ S₂ p.val.2 := by rfl

/-- Evaluating `Topology.commonRefinementStrata S₁ S₂` at `p` returns `S₁ p.1.1 ∩ S₂ p.1.2`. -/
@[simp, grind =] theorem commonRefinementStrata_apply {A₁ A₂ : Type*} (S₁ : A₁ → Set X)
    (S₂ : A₂ → Set X) (p : {p : A₁ × A₂ // (S₁ p.1 ∩ S₂ p.2).Nonempty}) :
    commonRefinementStrata S₁ S₂ p = S₁ p.val.1 ∩ S₂ p.val.2 := by rfl
end StrataCombinators

/-! ### Locally finite stratifications and frontier inclusion dichotomy -/

section IsStratificationBasic
variable {X : Type*} [TopologicalSpace X] {A : Type*}
/-- Typeclass asserting that $S : A \to \mathcal{P}(X)$ is a **locally finite stratification**
of a target subset $Y \subseteq X$: $S$ is locally finite in $X$, consists of nonempty pairwise
disjoint locally closed subsets whose union equals $Y$, and satisfies the relative frontier
condition $\overline{S(\alpha)} \cap Y = \bigcup_{\beta \in B} S(\beta)$ for every $\alpha \in
A$. -/
class IsStratification (Y : Set X) (S : A → Set X) : Prop where
  /-- Local finiteness of the stratum family in $X$. -/
  locallyFinite : LocallyFinite S
  /-- Every stratum $S(\alpha)$ is nonempty. -/
  nonempty_stratum : ∀ α : A, (S α).Nonempty
  /-- Every stratum $S(\alpha)$ is locally closed in $X$. -/
  isLocallyClosed_stratum : ∀ α : A, IsLocallyClosed (S α)
  /-- Distinct indices yield disjoint strata. -/
  pairwiseDisjoint : Pairwise (Disjoint on S)
  /-- The union of all strata equals $Y$. -/
  iUnion_eq : (⋃ α, S α) = Y
  /-- Relative frontier condition: $\overline{S(\alpha)} \cap Y$ is a union of strata. -/
  frontier_cond : ∀ α : A, ∃ B : Set A, closure (S α) ∩ Y = strataUnion S B

/-- Unfolding iff characterization of `Topology.IsStratification`. -/
@[grind =]
theorem isStratification_iff {Y : Set X} {S : A → Set X} :
    IsStratification Y S ↔
      LocallyFinite S ∧ (∀ α : A, (S α).Nonempty) ∧ (∀ α : A, IsLocallyClosed (S α)) ∧
        Pairwise (Disjoint on S) ∧ (⋃ α, S α) = Y ∧
        (∀ α : A, ∃ B : Set A, closure (S α) ∩ Y = strataUnion S B) :=
  ⟨fun h ↦ ⟨h.locallyFinite, h.nonempty_stratum, h.isLocallyClosed_stratum, h.pairwiseDisjoint,
    h.iUnion_eq, h.frontier_cond⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩

variable (X) in
/-- Bundled locally finite stratification of a subset $Y \subseteq X$ indexed by $A$. -/
@[ext]
structure Stratification (Y : Set X) (A : Type*) where
  /-- Stratum map $\alpha \mapsto Y_\alpha \subseteq X$. -/
  stratum : A → Set X
  /-- Proof that `stratum` forms a locally finite stratification of $Y$. -/
  isStratification : IsStratification Y stratum := by infer_instance

attribute [instance] Stratification.isStratification

/-- Accessing the `stratum` field of `Topology.Stratification.mk` returns `S`. -/
@[simp] theorem Stratification.mk_stratum {Y : Set X} (S : A → Set X) (hS : IsStratification Y S) :
    (Stratification.mk S hS).stratum = S := by rfl

/-- Union of strata of a bundled `Topology.Stratification` over an index subset $B \subseteq A$. -/
def Stratification.strataUnion {Y : Set X} (D : Stratification X Y A) (B : Set A) : Set X :=
  Topology.strataUnion D.stratum B

/-- Definitional unfolding of `Topology.Stratification.strataUnion`. -/
theorem Stratification.strataUnion_def {Y : Set X} (D : Stratification X Y A) (B : Set A) :
    D.strataUnion B = Topology.strataUnion D.stratum B := by rfl

/-- Membership characterization of `Topology.Stratification.strataUnion`. -/
@[grind =] theorem Stratification.mem_strataUnion {Y : Set X} {D : Stratification X Y A}
    {B : Set A} {x : X} : x ∈ D.strataUnion B ↔ ∃ α ∈ B, x ∈ D.stratum α := Topology.mem_strataUnion

/-- `Topology.Stratification.strataUnion` over `∅` is `∅`. -/
@[simp, grind =] theorem Stratification.strataUnion_empty {Y : Set X} (D : Stratification X Y A) :
    D.strataUnion ∅ = ∅ := Topology.strataUnion_empty D.stratum

/-- `Topology.Stratification.strataUnion` over `Set.univ` equals the stratified target `Y`. -/
@[simp, grind =] theorem Stratification.strataUnion_univ {Y : Set X} (D : Stratification X Y A) :
    D.strataUnion univ = Y := by
  rw [Stratification.strataUnion_def, Topology.strataUnion_univ, D.isStratification.iUnion_eq]

/-- `Topology.Stratification.strataUnion` over a singleton `{α}` equals `D.stratum α`. -/
@[simp, grind =] theorem Stratification.strataUnion_singleton {Y : Set X}
    (D : Stratification X Y A) (α : A) : D.strataUnion {α} = D.stratum α :=
  Topology.strataUnion_singleton D.stratum α

/-- `Topology.Stratification.strataUnion` distributes over binary unions of index subsets. -/
theorem Stratification.strataUnion_union {Y : Set X} (D : Stratification X Y A) (B₁ B₂ : Set A) :
    D.strataUnion (B₁ ∪ B₂) = D.strataUnion B₁ ∪ D.strataUnion B₂ :=
  Topology.strataUnion_union D.stratum B₁ B₂

/-- Every stratum of a stratification of $Y$ is contained in $Y$. -/
theorem IsStratification.stratum_subset {Y : Set X} {S : A → Set X} (hS : IsStratification Y S)
    (α : A) : S α ⊆ Y := hS.iUnion_eq ▸ subset_iUnion S α

/-- Every stratum of a stratification is a difference of closed sets. -/
theorem IsStratification.isClosedDiff_stratum {Y : Set X} {S : A → Set X}
    (hS : IsStratification Y S) (α : A) : IsClosedDiff (S α) :=
  isClosedDiff_iff_isLocallyClosed.mpr (hS.isLocallyClosed_stratum α)

/-- When $Y$ is closed in $X$, the closure $\overline{S(\alpha)}$ of any stratum is a union of
strata of $S$. -/
theorem IsStratification.closure_eq_strataUnion_of_isClosed {Y : Set X} {S : A → Set X}
    (hS : IsStratification Y S) (hY : IsClosed Y) (α : A) :
    ∃ B : Set A, closure (S α) = strataUnion S B := by
  obtain ⟨B, hB⟩ := hS.frontier_cond α
  exact ⟨B, by rwa [inter_eq_left.mpr (closure_minimal (hS.stratum_subset α) hY)] at hB⟩

/-- **Frontier inclusion dichotomy**: if $\overline{S(\alpha)} \cap S(\gamma) \ne \emptyset$,
then $S(\gamma) \subseteq \overline{S(\alpha)}$. -/
theorem IsStratification.subset_closure_of_inter_nonempty {Y : Set X} {S : A → Set X}
    (hS : IsStratification Y S) {α γ : A} (hinter : (closure (S α) ∩ S γ).Nonempty) :
    S γ ⊆ closure (S α) := by
  obtain ⟨B, hB⟩ := hS.frontier_cond α
  rcases hinter with ⟨x, hx_cl, hx_γ⟩
  have hx_union : x ∈ strataUnion S B := hB ▸ ⟨hx_cl, hS.stratum_subset γ hx_γ⟩
  rcases mem_strataUnion.mp hx_union with ⟨β, hβB, hx_β⟩
  have hβγ : β = γ := by
    by_contra hne
    exact disjoint_left.mp (hS.pairwiseDisjoint hne) hx_β hx_γ
  subst hβγ
  exact fun y hy ↦ (hB.symm ▸ mem_strataUnion.mpr ⟨β, hβB, hy⟩).1

/-- Under pairwise disjointness of strata, `strataUnion` commutes with binary intersection of
index subsets. -/
theorem IsStratification.strataUnion_inter {Y : Set X} {S : A → Set X}
    (hS : IsStratification Y S) (B₁ B₂ : Set A) :
    strataUnion S (B₁ ∩ B₂) = strataUnion S B₁ ∩ strataUnion S B₂ := by
  ext x
  simp only [mem_strataUnion, mem_inter_iff]
  refine ⟨fun ⟨α, ⟨h₁, h₂⟩, hx⟩ ↦ ⟨⟨α, h₁, hx⟩, ⟨α, h₂, hx⟩⟩, ?_⟩
  rintro ⟨⟨α₁, h₁, hx₁⟩, ⟨α₂, h₂, hx₂⟩⟩
  have heq : α₁ = α₂ := by
    by_contra hne
    exact disjoint_left.mp (hS.pairwiseDisjoint hne) hx₁ hx₂
  subst heq
  exact ⟨α₁, ⟨h₁, h₂⟩, hx₁⟩

/-- For a stratification $S$ of $Y$, $Y \setminus \mathrm{strataUnion}\,S\,B =
\mathrm{strataUnion}\,S\,B^c$. -/
theorem IsStratification.sdiff_strataUnion {Y : Set X} {S : A → Set X}
    (hS : IsStratification Y S) (B : Set A) :
    Y \ strataUnion S B = strataUnion S Bᶜ := by
  ext x
  simp only [Set.mem_sdiff, mem_strataUnion, mem_compl_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨hxY, hnot⟩
    rw [← hS.iUnion_eq, mem_iUnion] at hxY
    rcases hxY with ⟨α, hxα⟩
    exact ⟨α, fun hαB ↦ hnot ⟨α, hαB, hxα⟩, hxα⟩
  · rintro ⟨α, hαnotB, hxα⟩
    refine ⟨hS.stratum_subset α hxα, fun ⟨β, hβB, hxβ⟩ ↦ ?_⟩
    have heq : α = β := by
      by_contra hne
      exact disjoint_left.mp (hS.pairwiseDisjoint hne) hxα hxβ
    exact hαnotB (heq ▸ hβB)

/-- Any nonempty locally closed subset $Y \subseteq X$ forms a one-stratum stratification via
`singletonStrata Y`. -/
theorem isStratification_singleton {Y : Set X} (hY_ne : Y.Nonempty) (hY_lc : IsLocallyClosed Y) :
    IsStratification Y (singletonStrata Y) := by
  refine ⟨locallyFinite_of_finite _, fun _ ↦ hY_ne, fun _ ↦ hY_lc,
    fun _ _ hne ↦ (hne rfl).elim, iUnion_const Y, fun _ ↦ ⟨univ, ?_⟩⟩
  rw [singletonStrata_apply, inter_eq_right.mpr subset_closure, strataUnion_univ]
  simp only [singletonStrata_apply, iUnion_const]

/-- Bundled one-stratum `Stratification` of a nonempty locally closed subset $Y \subseteq X$. -/
def Stratification.singleton {Y : Set X} (hY_ne : Y.Nonempty) (hY_lc : IsLocallyClosed Y) :
    Stratification X Y Unit where
  stratum := singletonStrata Y
  isStratification := isStratification_singleton hY_ne hY_lc

/-- The stratum family of `Stratification.singleton hY_ne hY_lc` is `singletonStrata Y`. -/
@[simp, grind =] theorem Stratification.singleton_stratum {Y : Set X} (hY_ne : Y.Nonempty)
    (hY_lc : IsLocallyClosed Y) :
    (Stratification.singleton hY_ne hY_lc).stratum = singletonStrata Y := by rfl

/-- The empty family `emptyStrata X` stratifies $\emptyset \subseteq X$. -/
instance instIsStratificationEmpty : IsStratification (∅ : Set X) (emptyStrata X) where
  locallyFinite := locallyFinite_of_finite _
  nonempty_stratum e := e.elim
  isLocallyClosed_stratum e := e.elim
  pairwiseDisjoint e := e.elim
  iUnion_eq := by simp
  frontier_cond e := e.elim

variable (X) in
/-- Bundled empty `Stratification` of $\emptyset \subseteq X$. -/
def Stratification.empty : Stratification X ∅ Empty := { stratum := emptyStrata X }

/-- The stratum family of `Stratification.empty X` is `emptyStrata X`. -/
@[simp, grind =] theorem Stratification.empty_stratum :
    (Stratification.empty X).stratum = emptyStrata X := by rfl
end IsStratificationBasic

/-! ### Stability operations on stratifications -/

section StabilityOperations
variable {X : Type*} [TopologicalSpace X] {A : Type*}
/-- Restricting a stratification $S$ of $Y$ to any union of strata
$\mathrm{strataUnion}\,S\,B_0$ yields a stratification. -/
theorem IsStratification.restrictUnion {Y : Set X} {S : A → Set X} (hS : IsStratification Y S)
    (B₀ : Set A) : IsStratification (strataUnion S B₀) (restrictStrata S B₀) := by
  refine ⟨hS.locallyFinite.comp_injective Subtype.val_injective,
    fun β ↦ hS.nonempty_stratum β.val, fun β ↦ hS.isLocallyClosed_stratum β.val,
    fun β₁ β₂ hne ↦ hS.pairwiseDisjoint (Subtype.coe_ne_coe.mpr hne),
    by simp [strataUnion_def], fun β ↦ ?_⟩
  obtain ⟨B, hB⟩ := hS.frontier_cond β.val
  have hsub : strataUnion S B₀ ⊆ Y := fun x hx ↦
    let ⟨α, _, hxα⟩ := mem_strataUnion.mp hx; hS.stratum_subset α hxα
  refine ⟨Subtype.val ⁻¹' B, ?_⟩
  calc
    closure (restrictStrata S B₀ β) ∩ strataUnion S B₀
        = (closure (S β.val) ∩ Y) ∩ strataUnion S B₀ := by
          rw [restrictStrata_apply, inter_assoc, inter_eq_right.mpr hsub]
    _ = strataUnion S (B ∩ B₀) := by rw [hB, hS.strataUnion_inter]
    _ = strataUnion (restrictStrata S B₀) (Subtype.val ⁻¹' B) := by
          ext x
          simp only [mem_strataUnion, mem_inter_iff, mem_preimage, restrictStrata_apply]
          exact ⟨fun ⟨α, ⟨hαB, hαB₀⟩, hxα⟩ ↦ ⟨⟨α, hαB₀⟩, hαB, hxα⟩,
            fun ⟨⟨α, hαB₀⟩, hαB, hxα⟩ ↦ ⟨α, ⟨hαB, hαB₀⟩, hxα⟩⟩

/-- Bundled restriction of a `Stratification` to a union of strata indexed by $B_0 \subseteq A$. -/
def Stratification.restrictUnion {Y : Set X} (D : Stratification X Y A) (B₀ : Set A) :
    Stratification X (D.strataUnion B₀) B₀ where
  stratum := restrictStrata D.stratum B₀
  isStratification := D.isStratification.restrictUnion B₀

/-- The stratum family of `D.restrictUnion B₀` is `restrictStrata D.stratum B₀`. -/
@[simp, grind =] theorem Stratification.restrictUnion_stratum {Y : Set X}
    (D : Stratification X Y A) (B₀ : Set A) :
    (D.restrictUnion B₀).stratum = restrictStrata D.stratum B₀ := by rfl

/-- If $S$ is a stratification of a closed proper subset $Y \subsetneq X$ whose boundary
$\overline{X \setminus Y} \cap Y$ is a union of strata of $S$, adjoining $X \setminus Y$ yields
a stratification of `Set.univ`. -/
theorem IsStratification.extendCompl {Y : Set X} {S : A → Set X} (hS : IsStratification Y S)
    (hclosed : IsClosed Y) (hne : Yᶜ.Nonempty)
    (hbdy : ∃ B₀ : Set A, closure Yᶜ ∩ Y = strataUnion S B₀) :
    IsStratification (univ : Set X) (extendComplStrata Y S) := by
  have hlf : LocallyFinite (extendComplStrata Y S) :=
    (hS.locallyFinite.option_elim' Yᶜ).subset fun o ↦ by cases o <;> simp
  refine ⟨hlf, fun o ↦ Option.casesOn o hne hS.nonempty_stratum,
    fun o ↦ Option.casesOn o hclosed.isOpen_compl.isLocallyClosed hS.isLocallyClosed_stratum,
    ?_, ?_, ?_⟩
  · rintro (_ | α₁) (_ | α₂) hne_idx
    · exact (hne_idx rfl).elim
    · exact disjoint_compl_left.mono_right (hS.stratum_subset α₂)
    · exact disjoint_compl_right.mono_left (hS.stratum_subset α₁)
    · exact hS.pairwiseDisjoint fun hEq ↦ hne_idx (congrArg some hEq)
  · ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    by_cases hx : x ∈ Y
    · rw [← hS.iUnion_eq, mem_iUnion] at hx
      exact let ⟨α, hxα⟩ := hx; ⟨some α, hxα⟩
    · exact ⟨none, hx⟩
  · obtain ⟨B₀, hB₀⟩ := hbdy
    rintro (_ | α)
    · refine ⟨insert none (some '' B₀), ?_⟩
      rw [extendComplStrata_none, inter_univ]
      ext x
      rw [mem_strataUnion]
      refine ⟨fun hx_cl ↦ ?_, ?_⟩
      · by_cases hx_Y : x ∈ Y
        · have hx_u : x ∈ strataUnion S B₀ := hB₀ ▸ ⟨hx_cl, hx_Y⟩
          rcases mem_strataUnion.mp hx_u with ⟨β, hβB₀, hxβ⟩
          exact ⟨some β, mem_insert_of_mem _ ⟨β, hβB₀, rfl⟩, hxβ⟩
        · exact ⟨none, mem_insert _ _, hx_Y⟩
      · rintro ⟨o', ho', hx⟩
        rcases mem_insert_iff.mp ho' with rfl | ⟨β, hβB₀, rfl⟩
        · exact subset_closure hx
        · exact (hB₀.symm ▸ mem_strataUnion.mpr ⟨β, hβB₀, hx⟩).1
    · obtain ⟨B, hB⟩ := hS.closure_eq_strataUnion_of_isClosed hclosed α
      refine ⟨some '' B, ?_⟩
      rw [extendComplStrata_some, inter_univ, hB]
      ext x
      simp only [mem_strataUnion, mem_image]
      exact ⟨fun ⟨β, hβB, hxβ⟩ ↦ ⟨some β, ⟨β, hβB, rfl⟩, hxβ⟩,
        fun ⟨_, ⟨β, hβB, rfl⟩, hxβ⟩ ↦ ⟨β, hβB, hxβ⟩⟩

/-- Bundled ambient complement extension of a `Stratification` of a closed subset $Y \subsetneq
X$. -/
def Stratification.extendCompl {Y : Set X} (D : Stratification X Y A) (hclosed : IsClosed Y)
    (hne : Yᶜ.Nonempty) (hbdy : ∃ B₀ : Set A, closure Yᶜ ∩ Y = D.strataUnion B₀) :
    Stratification X univ (Option A) where
  stratum := extendComplStrata Y D.stratum
  isStratification := D.isStratification.extendCompl hclosed hne hbdy

/-- The stratum family of `D.extendCompl hclosed hne hbdy` is `extendComplStrata Y D.stratum`. -/
@[simp, grind =] theorem Stratification.extendCompl_stratum {Y : Set X} (D : Stratification X Y A)
    (hclosed : IsClosed Y) (hne : Yᶜ.Nonempty)
    (hbdy : ∃ B₀ : Set A, closure Yᶜ ∩ Y = D.strataUnion B₀) :
    (D.extendCompl hclosed hne hbdy).stratum = extendComplStrata Y D.stratum := by rfl

/-- Specialization of `IsStratification.extendCompl` when $X \setminus Y$ is dense in $X$. -/
theorem IsStratification.extendCompl_of_dense {Y : Set X} {S : A → Set X}
    (hS : IsStratification Y S) (hclosed : IsClosed Y) [Nonempty X] (hdense : Dense Yᶜ) :
    IsStratification (univ : Set X) (extendComplStrata Y S) :=
  hS.extendCompl hclosed hdense.nonempty
    ⟨univ, by rw [hdense.closure_eq, univ_inter, strataUnion_univ, hS.iUnion_eq]⟩

section PiInter
variable {I : Type*} [Finite I] {Y : I → Set X} {Aᵢ : I → Type*}
/-- Local finiteness of `piInterStrata` over a finite index type $I$. -/
theorem IsStratification.locallyFinite_piInter {S : ∀ i, Aᵢ i → Set X}
    (hS : ∀ i, IsStratification (Y i) (S i)) : LocallyFinite (piInterStrata S) := by
  intro x
  choose U hU hfin using fun i ↦ (hS i).locallyFinite x
  refine ⟨⋂ i, U i, iInter_mem.mpr hU, ?_⟩
  have hT_fin : {f : ∀ i, Aᵢ i | ∀ i, f i ∈ {α | (S i α ∩ U i).Nonempty}}.Finite :=
    Set.Finite.pi' hfin
  refine (hT_fin.subset ?_).of_finite_image Subtype.val_injective.injOn
  rintro _ ⟨f, ⟨y, hy_str, hy_U⟩, rfl⟩ i
  exact ⟨y, mem_iInter.mp hy_str i, mem_iInter.mp hy_U i⟩

/-- Finite indexed product intersection of stratifications is a stratification whenever nonempty
intersected strata satisfy the relative frontier condition inside $\bigcap_i Y_i$. -/
theorem IsStratification.piInter {S : ∀ i, Aᵢ i → Set X} (hS : ∀ i, IsStratification (Y i) (S i))
    (hfront : ∀ f : {f : ∀ i, Aᵢ i // (⋂ i, S i (f i)).Nonempty},
      ∃ B, closure (piInterStrata S f) ∩ (⋂ i, Y i) = strataUnion (piInterStrata S) B) :
    IsStratification (⋂ i, Y i) (piInterStrata S) := by
  refine ⟨IsStratification.locallyFinite_piInter hS, fun f ↦ f.property, fun f ↦
      isClosedDiff_iff_isLocallyClosed.mp
        (isClosedDiff_iInter fun i ↦ (hS i).isClosedDiff_stratum (f.val i)),
    ?_, ?_, hfront⟩
  · intro f₁ f₂ hne
    have hex : ∃ i, f₁.val i ≠ f₂.val i := by
      by_contra hall
      exact hne (Subtype.ext (funext fun i ↦ not_ne_iff.mp fun hi ↦ hall ⟨i, hi⟩))
    rcases hex with ⟨i₀, hi₀⟩
    exact ((hS i₀).pairwiseDisjoint hi₀).mono
      (iInter_subset (fun i ↦ S i (f₁.val i)) i₀) (iInter_subset (fun i ↦ S i (f₂.val i)) i₀)
  · ext x
    simp only [mem_iUnion, piInterStrata_apply, mem_iInter]
    refine ⟨fun ⟨f, hf⟩ i ↦ (hS i).stratum_subset (f.val i) (hf i), fun hx ↦ ?_⟩
    choose f hf using fun i ↦ mem_iUnion.mp ((hS i).iUnion_eq ▸ hx i)
    exact ⟨⟨f, ⟨x, mem_iInter.mpr hf⟩⟩, hf⟩

section BundledPiInter
variable (D : ∀ i, Stratification X (Y i) (Aᵢ i))
  (hfront : ∀ f : {f : ∀ i, Aᵢ i // (⋂ i, (D i).stratum (f i)).Nonempty},
    ∃ B, closure (piInterStrata (fun i ↦ (D i).stratum) f) ∩ (⋂ i, Y i) =
      Topology.strataUnion (piInterStrata (fun i ↦ (D i).stratum)) B)

/-- Bundled finite indexed product intersection of a family of `Stratification`s. -/
def Stratification.piInter :
    Stratification X (⋂ i, Y i) {f : ∀ i, Aᵢ i // (⋂ i, (D i).stratum (f i)).Nonempty} where
  stratum := piInterStrata fun i ↦ (D i).stratum
  isStratification := IsStratification.piInter (fun i ↦ (D i).isStratification) hfront

/-- The stratum family of `Stratification.piInter D hfront` is `piInterStrata`. -/
@[simp, grind =] theorem Stratification.piInter_stratum :
    (Stratification.piInter D hfront).stratum = piInterStrata fun i ↦ (D i).stratum := by rfl
end BundledPiInter

/-- Preconnected local-closure criterion for `IsStratification.piInter`: if every nonempty
intersected stratum $P_g$ is preconnected and locally contained in $\overline{P_f}$ around
points of $P_g \cap \overline{P_f}$ whenever $S_i(g_i) \subseteq \overline{S_i(f_i)}$ for all
$i$, then `piInterStrata S` is a stratification. -/
theorem IsStratification.piInter_of_isPreconnected_of_local_closure {S : ∀ i, Aᵢ i → Set X}
    (hS : ∀ i, IsStratification (Y i) (S i))
    (hconn : ∀ g : {f : ∀ i, Aᵢ i // (⋂ i, S i (f i)).Nonempty},
      IsPreconnected (piInterStrata S g))
    (hloc : ∀ f g : {f : ∀ i, Aᵢ i // (⋂ i, S i (f i)).Nonempty},
      (∀ i, S i (g.val i) ⊆ closure (S i (f.val i))) →
      ∀ x ∈ piInterStrata S g ∩ closure (piInterStrata S f),
        ∃ U ∈ 𝓝 x, piInterStrata S g ∩ U ⊆ closure (piInterStrata S f)) :
    IsStratification (⋂ i, Y i) (piInterStrata S) := by
  let P := piInterStrata S
  refine IsStratification.piInter hS fun f ↦ ⟨{g | (closure (P f) ∩ P g).Nonempty}, ?_⟩
  ext x
  simp only [mem_inter_iff, mem_strataUnion, mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨hx_cl, hx_t⟩
    choose g₀ hg₀ using fun i ↦ mem_iUnion.mp ((hS i).iUnion_eq ▸ mem_iInter.mp hx_t i)
    exact ⟨⟨g₀, ⟨x, mem_iInter.mpr hg₀⟩⟩, ⟨x, hx_cl, mem_iInter.mpr hg₀⟩, mem_iInter.mpr hg₀⟩
  · rintro ⟨g, ⟨x₀, hx₀_cl, hx₀_g⟩, hx_g⟩
    refine ⟨?_, mem_iInter.mpr fun i ↦ (hS i).stratum_subset (g.val i) (mem_iInter.mp hx_g i)⟩
    have hsub_i : ∀ i, S i (g.val i) ⊆ closure (S i (f.val i)) := fun i ↦
      (hS i).subset_closure_of_inter_nonempty
        ⟨x₀, closure_mono (iInter_subset (fun j ↦ S j (f.val j)) i) hx₀_cl, mem_iInter.mp hx₀_g i⟩
    have h_open : IsOpen ((Subtype.val : P g → X) ⁻¹' closure (P f)) := by
      rw [isOpen_iff_mem_nhds]
      rintro ⟨z, hzg⟩ hz_cl
      obtain ⟨V, hV_nhds, hV_sub⟩ := hloc f g hsub_i z ⟨hzg, hz_cl⟩
      rw [nhds_induced, Filter.mem_comap]
      exact ⟨V, hV_nhds, fun ⟨y, hyg⟩ hyV ↦ hV_sub ⟨hyg, hyV⟩⟩
    have h_closed : IsClosed ((Subtype.val : P g → X) ⁻¹' closure (P f)) :=
      isClosed_closure.preimage continuous_subtypeVal
    have : PreconnectedSpace (P g) := isPreconnected_iff_preconnectedSpace.mp (hconn g)
    rcases isClopen_iff.mp ⟨h_closed, h_open⟩ with hemp | huniv
    · have hx₀_in : (⟨x₀, hx₀_g⟩ : P g) ∈ (Subtype.val : P g → X) ⁻¹' closure (P f) := hx₀_cl
      rw [hemp] at hx₀_in
      exact False.elim hx₀_in
    · have hx_in : (⟨x, hx_g⟩ : P g) ∈ (Subtype.val : P g → X) ⁻¹' closure (P f) := by
        rw [huniv]; trivial
      exact hx_in

section BundledPiInterPreconn
variable (D : ∀ i, Stratification X (Y i) (Aᵢ i))
  (hconn : ∀ g : {f : ∀ i, Aᵢ i // (⋂ i, (D i).stratum (f i)).Nonempty},
    IsPreconnected (piInterStrata (fun i ↦ (D i).stratum) g))
  (hloc : ∀ f g : {f : ∀ i, Aᵢ i // (⋂ i, (D i).stratum (f i)).Nonempty},
    (∀ i, (D i).stratum (g.val i) ⊆ closure ((D i).stratum (f.val i))) →
    ∀ x ∈ piInterStrata (fun i ↦ (D i).stratum) g ∩
      closure (piInterStrata (fun i ↦ (D i).stratum) f),
      ∃ U ∈ 𝓝 x, piInterStrata (fun i ↦ (D i).stratum) g ∩ U ⊆
        closure (piInterStrata (fun i ↦ (D i).stratum) f))

/-- Bundled `Stratification.piInter` under the preconnected local-closure criterion. -/
def Stratification.piInterOfIsPreconnectedOfLocalClosure :
    Stratification X (⋂ i, Y i) {f : ∀ i, Aᵢ i // (⋂ i, (D i).stratum (f i)).Nonempty} where
  stratum := piInterStrata fun i ↦ (D i).stratum
  isStratification :=
    IsStratification.piInter_of_isPreconnected_of_local_closure
      (fun i ↦ (D i).isStratification) hconn hloc

/-- The stratum family of `Stratification.piInterOfIsPreconnectedOfLocalClosure` is
`piInterStrata`. -/
@[simp, grind =] theorem Stratification.piInterOfIsPreconnectedOfLocalClosure_stratum :
    (Stratification.piInterOfIsPreconnectedOfLocalClosure D hconn hloc).stratum =
      piInterStrata fun i ↦ (D i).stratum := by rfl
end BundledPiInterPreconn

/-- Closure-distribution criterion for `IsStratification.piInter`: if closures of nonempty
intersected strata commute with intersection inside $\bigcap_i Y_i$, then `piInterStrata S` is a
stratification. -/
theorem IsStratification.piInter_of_closure_inter {S : ∀ i, Aᵢ i → Set X}
    (hS : ∀ i, IsStratification (Y i) (S i))
    (hcl : ∀ f : {f : ∀ i, Aᵢ i // (⋂ i, S i (f i)).Nonempty},
      closure (⋂ i, S i (f.val i)) ∩ (⋂ i, Y i) = (⋂ i, closure (S i (f.val i))) ∩ (⋂ i, Y i)) :
    IsStratification (⋂ i, Y i) (piInterStrata S) := by
  refine IsStratification.piInter hS fun f ↦ ?_
  choose B hB using fun i ↦ (hS i).frontier_cond (f.val i)
  refine ⟨{g | ∀ i, g.val i ∈ B i}, ?_⟩
  rw [piInterStrata_apply, hcl f, ← iInter_inter_distrib]
  ext x
  simp only [mem_iInter, mem_strataUnion, mem_ofPred_eq, piInterStrata_apply]
  refine ⟨fun hx ↦ ?_, fun ⟨g, hgB, hgx⟩ i ↦ hB i ▸ mem_strataUnion.mpr ⟨g.val i, hgB i, hgx i⟩⟩
  choose g hgB hgx using fun i ↦ mem_strataUnion.mp (hB i ▸ hx i)
  exact ⟨⟨g, ⟨x, mem_iInter.mpr hgx⟩⟩, hgB, hgx⟩

section BundledPiInterClosure
variable (D : ∀ i, Stratification X (Y i) (Aᵢ i))
  (hcl : ∀ f : {f : ∀ i, Aᵢ i // (⋂ i, (D i).stratum (f i)).Nonempty},
    closure (⋂ i, (D i).stratum (f.val i)) ∩ (⋂ i, Y i) =
      (⋂ i, closure ((D i).stratum (f.val i))) ∩ (⋂ i, Y i))

/-- Bundled `Stratification.piInter` under the closure-distribution criterion. -/
def Stratification.piInterOfClosureInter :
    Stratification X (⋂ i, Y i) {f : ∀ i, Aᵢ i // (⋂ i, (D i).stratum (f i)).Nonempty} where
  stratum := piInterStrata fun i ↦ (D i).stratum
  isStratification := IsStratification.piInter_of_closure_inter (fun i ↦ (D i).isStratification) hcl

/-- The stratum family of `Stratification.piInterOfClosureInter D hcl` is `piInterStrata`. -/
@[simp, grind =] theorem Stratification.piInterOfClosureInter_stratum :
    (Stratification.piInterOfClosureInter D hcl).stratum =
      piInterStrata fun i ↦ (D i).stratum := by rfl
end BundledPiInterClosure
end PiInter

private lemma IsStratification.of_equiv {A' : Type*} {Y Y' : Set X} {S : A → Set X}
    {S' : A' → Set X} (e : A' ≃ A) (ht : Y' = Y) (hs : ∀ α', S' α' = S (e α'))
    (hS : IsStratification Y S) : IsStratification Y' S' := by
  have hfn : S' = S ∘ e := funext hs
  refine ⟨hfn ▸ hS.locallyFinite.comp_injective e.injective,
    fun α' ↦ hs α' ▸ hS.nonempty_stratum (e α'),
    fun α' ↦ hs α' ▸ hS.isLocallyClosed_stratum (e α'),
    fun α₁ α₂ hne ↦ ?_, by simp_rw [hs, ht, e.surjective.iUnion_comp, hS.iUnion_eq], fun α' ↦ ?_⟩
  · change Disjoint (S' α₁) (S' α₂)
    rw [hs, hs]
    exact hS.pairwiseDisjoint (e.injective.ne hne)
  · obtain ⟨B, hB⟩ := hS.frontier_cond (e α')
    refine ⟨e ⁻¹' B, ?_⟩
    rw [hs, ht, hB]
    ext x
    simp only [mem_strataUnion, mem_preimage, hs]
    exact ⟨fun ⟨α, hα, hx⟩ ↦ ⟨e.symm α, by simpa using hα, by simpa using hx⟩,
      fun ⟨β, hβ, hx⟩ ↦ ⟨e β, hβ, hx⟩⟩

/-- Pullback of a stratification along a continuous open map is a stratification of $g^{-1}(Y)$. -/
theorem IsStratification.pullback_of_isOpenMap {X' : Type*} [TopologicalSpace X'] {g : X' → X}
    (hg_cont : Continuous g) (hg_open : IsOpenMap g) {Y : Set X} {S : A → Set X}
    (hS : IsStratification Y S) : IsStratification (g ⁻¹' Y) (pullbackStrata g S) := by
  refine ⟨(hS.locallyFinite.preimage_continuous hg_cont).comp_injective Subtype.val_injective,
    fun α ↦ α.property, fun α ↦ (hS.isLocallyClosed_stratum α.val).preimage hg_cont,
    fun α₁ α₂ hne ↦ (hS.pairwiseDisjoint (Subtype.coe_ne_coe.mpr hne)).preimage g, ?_, ?_⟩
  · ext y
    simp only [mem_iUnion, pullbackStrata_apply, mem_preimage]
    refine ⟨fun ⟨α, hy⟩ ↦ hS.stratum_subset α.val hy, fun hy ↦ ?_⟩
    rw [← hS.iUnion_eq, mem_iUnion] at hy
    exact let ⟨α, hyα⟩ := hy; ⟨⟨α, ⟨y, hyα⟩⟩, hyα⟩
  · intro α
    obtain ⟨B, hB⟩ := hS.frontier_cond α.val
    refine ⟨{β | β.val ∈ B}, ?_⟩
    rw [pullbackStrata_apply, ← hg_open.preimage_closure_eq_closure_preimage hg_cont (S α.val),
      ← preimage_inter, hB]
    ext y
    simp only [mem_preimage, mem_strataUnion, mem_ofPred_eq, pullbackStrata_apply]
    exact ⟨fun ⟨β, hβB, hyβ⟩ ↦ ⟨⟨β, ⟨y, hyβ⟩⟩, hβB, hyβ⟩, fun ⟨β, hβB, hyβ⟩ ↦ ⟨β.val, hβB, hyβ⟩⟩

/-- Bundled pullback of a `Stratification` along a continuous open map $g : X' \to X$. -/
def Stratification.pullbackOfIsOpenMap {X' : Type*} [TopologicalSpace X'] {g : X' → X}
    (hg_cont : Continuous g) (hg_open : IsOpenMap g) {Y : Set X} (D : Stratification X Y A) :
    Stratification X' (g ⁻¹' Y) {α : A // (g ⁻¹' D.stratum α).Nonempty} where
  stratum := pullbackStrata g D.stratum
  isStratification := D.isStratification.pullback_of_isOpenMap hg_cont hg_open

/-- The stratum family of `D.pullbackOfIsOpenMap hg_cont hg_open` is `pullbackStrata g D.stratum`.
-/
@[simp, grind =] theorem Stratification.pullbackOfIsOpenMap_stratum {X' : Type*}
    [TopologicalSpace X'] {g : X' → X} (hg_cont : Continuous g) (hg_open : IsOpenMap g) {Y : Set X}
    (D : Stratification X Y A) :
    (D.pullbackOfIsOpenMap hg_cont hg_open).stratum = pullbackStrata g D.stratum := by rfl

/-- Pairwise common refinement `commonRefinementStrata S₁ S₂` is a stratification of $Y_1 \cap
Y_2$ whenever nonempty pairwise intersections satisfy the relative frontier condition inside
$Y_1 \cap Y_2$. -/
theorem IsStratification.commonRefinement.{u₁, u₂} {A₁ : Type u₁} {A₂ : Type u₂} {Y₁ Y₂ : Set X}
    {S₁ : A₁ → Set X} {S₂ : A₂ → Set X} (hS₁ : IsStratification Y₁ S₁)
    (hS₂ : IsStratification Y₂ S₂)
    (hfront : ∀ p : {p : A₁ × A₂ // (S₁ p.1 ∩ S₂ p.2).Nonempty},
      ∃ B, closure (commonRefinementStrata S₁ S₂ p) ∩ (Y₁ ∩ Y₂) =
        strataUnion (commonRefinementStrata S₁ S₂) B) :
    IsStratification (Y₁ ∩ Y₂) (commonRefinementStrata S₁ S₂) := by
  let A_b : Bool → Type (max u₁ u₂) := fun b ↦ cond b (ULift.{u₂} A₁) (ULift.{u₁} A₂)
  let Y_b : Bool → Set X := fun b ↦ Bool.recOn b Y₂ Y₁
  let S_b : ∀ b : Bool, A_b b → Set X := fun b ↦
    Bool.recOn b (fun a ↦ S₂ a.down) (fun a ↦ S₁ a.down)
  have hS_b : ∀ b : Bool, IsStratification (Y_b b) (S_b b) := fun b ↦
    Bool.recOn b (hS₂.of_equiv Equiv.ulift rfl fun _ ↦ rfl)
      (hS₁.of_equiv Equiv.ulift rfl fun _ ↦ rfl)
  let eqv : {p : A₁ × A₂ // (S₁ p.1 ∩ S₂ p.2).Nonempty} ≃
      {f : ∀ b : Bool, A_b b // (⋂ b, S_b b (f b)).Nonempty} :=
    { toFun := fun p ↦ ⟨fun b ↦ Bool.recOn b (.up p.val.2) (.up p.val.1),
        let ⟨x, hx₁, hx₂⟩ := p.property; ⟨x, mem_iInter.mpr fun b ↦ Bool.recOn b hx₂ hx₁⟩⟩
      invFun := fun f ↦ ⟨((f.val true).down, (f.val false).down),
        let ⟨x, hx⟩ := f.property; ⟨x, mem_iInter.mp hx true, mem_iInter.mp hx false⟩⟩
      left_inv := fun _ ↦ Subtype.ext (Prod.ext rfl rfl)
      right_inv := fun _ ↦ Subtype.ext (funext fun b ↦ by cases b <;> rfl) }
  have ht_eq : Y₁ ∩ Y₂ = ⋂ b, Y_b b := by ext x; simp [Y_b, Bool.forall_bool, and_comm]
  have hs_eq : ∀ p, commonRefinementStrata S₁ S₂ p = piInterStrata S_b (eqv p) := by
    intro p; ext x; simp [eqv, S_b, Bool.forall_bool, and_comm]
  refine (IsStratification.piInter hS_b fun f ↦ ?_).of_equiv eqv ht_eq hs_eq
  obtain ⟨B, hB⟩ := hfront (eqv.symm f)
  refine ⟨eqv '' B, ?_⟩
  rw [← eqv.apply_symm_apply f, ← hs_eq (eqv.symm f), ← ht_eq, hB]
  ext x
  simp only [mem_strataUnion, mem_image]
  exact ⟨fun ⟨q, hq, hx⟩ ↦ ⟨eqv q, ⟨q, hq, rfl⟩, hs_eq q ▸ hx⟩,
    fun ⟨_, ⟨q, hq, rfl⟩, hx⟩ ↦ ⟨q, hq, (hs_eq q).symm ▸ hx⟩⟩

section BundledCommonRefinement
universe u₁ u₂
variable {A₁ : Type u₁} {A₂ : Type u₂} {Y₁ Y₂ : Set X}
  (D₁ : Stratification X Y₁ A₁) (D₂ : Stratification X Y₂ A₂)
  (hfront : ∀ p : {p : A₁ × A₂ // (D₁.stratum p.1 ∩ D₂.stratum p.2).Nonempty},
    ∃ B, closure (commonRefinementStrata D₁.stratum D₂.stratum p) ∩ (Y₁ ∩ Y₂) =
      Topology.strataUnion (commonRefinementStrata D₁.stratum D₂.stratum) B)

/-- Bundled pairwise common refinement of two `Stratification`s. -/
def Stratification.commonRefinement :
    Stratification X (Y₁ ∩ Y₂) {p : A₁ × A₂ // (D₁.stratum p.1 ∩ D₂.stratum p.2).Nonempty} where
  stratum := commonRefinementStrata D₁.stratum D₂.stratum
  isStratification := D₁.isStratification.commonRefinement D₂.isStratification hfront

/-- The stratum family of `D₁.commonRefinement D₂ hfront` is `commonRefinementStrata`. -/
@[simp, grind =] theorem Stratification.commonRefinement_stratum :
    (D₁.commonRefinement D₂ hfront).stratum = commonRefinementStrata D₁.stratum D₂.stratum := by rfl
end BundledCommonRefinement

/-- Closure-distribution specialization of `IsStratification.commonRefinement`. -/
theorem IsStratification.commonRefinement_of_closure_inter {A₁ A₂ : Type*} {Y₁ Y₂ : Set X}
    {S₁ : A₁ → Set X} {S₂ : A₂ → Set X} (hS₁ : IsStratification Y₁ S₁)
    (hS₂ : IsStratification Y₂ S₂)
    (hcl : ∀ p : {p : A₁ × A₂ // (S₁ p.1 ∩ S₂ p.2).Nonempty},
      closure (S₁ p.val.1 ∩ S₂ p.val.2) ∩ (Y₁ ∩ Y₂) =
        (closure (S₁ p.val.1) ∩ closure (S₂ p.val.2)) ∩ (Y₁ ∩ Y₂)) :
    IsStratification (Y₁ ∩ Y₂) (commonRefinementStrata S₁ S₂) := by
  refine hS₁.commonRefinement hS₂ fun p ↦ ?_
  obtain ⟨B₁, hB₁⟩ := hS₁.frontier_cond p.val.1
  obtain ⟨B₂, hB₂⟩ := hS₂.frontier_cond p.val.2
  refine ⟨{q | q.val.1 ∈ B₁ ∧ q.val.2 ∈ B₂}, ?_⟩
  rw [commonRefinementStrata_apply, hcl p, inter_inter_inter_comm, hB₁, hB₂]
  ext x
  simp only [mem_inter_iff, mem_strataUnion, mem_ofPred_eq, commonRefinementStrata_apply]
  exact ⟨fun ⟨⟨β₁, hβ₁, hx₁⟩, ⟨β₂, hβ₂, hx₂⟩⟩ ↦
      ⟨⟨(β₁, β₂), ⟨x, hx₁, hx₂⟩⟩, ⟨hβ₁, hβ₂⟩, hx₁, hx₂⟩,
    fun ⟨q, ⟨hβ₁, hβ₂⟩, hx₁, hx₂⟩ ↦ ⟨⟨q.val.1, hβ₁, hx₁⟩, ⟨q.val.2, hβ₂, hx₂⟩⟩⟩

section BundledCommonRefinementClosure
variable {A₁ A₂ : Type*} {Y₁ Y₂ : Set X} (D₁ : Stratification X Y₁ A₁)
  (D₂ : Stratification X Y₂ A₂)
  (hcl : ∀ p : {p : A₁ × A₂ // (D₁.stratum p.1 ∩ D₂.stratum p.2).Nonempty},
    closure (D₁.stratum p.val.1 ∩ D₂.stratum p.val.2) ∩ (Y₁ ∩ Y₂) =
      (closure (D₁.stratum p.val.1) ∩ closure (D₂.stratum p.val.2)) ∩ (Y₁ ∩ Y₂))

/-- Bundled pairwise common refinement of two `Stratification`s under closure distribution. -/
def Stratification.commonRefinementOfClosureInter :
    Stratification X (Y₁ ∩ Y₂) {p : A₁ × A₂ // (D₁.stratum p.1 ∩ D₂.stratum p.2).Nonempty} where
  stratum := commonRefinementStrata D₁.stratum D₂.stratum
  isStratification :=
    D₁.isStratification.commonRefinement_of_closure_inter D₂.isStratification hcl

/-- The stratum family of `D₁.commonRefinementOfClosureInter D₂ hcl` is `commonRefinementStrata`.
-/
@[simp, grind =] theorem Stratification.commonRefinementOfClosureInter_stratum :
    (D₁.commonRefinementOfClosureInter D₂ hcl).stratum =
      commonRefinementStrata D₁.stratum D₂.stratum := by rfl
end BundledCommonRefinementClosure
end StabilityOperations

/-! ### Constructible unions of strata and local openness dichotomy -/

section ConstructibleUnions
universe u
variable {X : Type u} [TopologicalSpace X]
/-- A subset $Z \subseteq X$ is a **constructible union of strata** inside $X$ if there exist an
index type $A$ in the same universe as $X$, a locally finite stratification $D$ of $X$
(`Set.univ`), and an index subset $B \subseteq A$ such that $Z = D.\mathrm{strataUnion}\,B$. -/
def IsConstructibleUnion (Z : Set X) : Prop :=
  ∃ (A : Type u) (D : Stratification X univ A) (B : Set A), Z = D.strataUnion B

/-- Unfolding iff characterization of `Topology.IsConstructibleUnion`. -/
@[grind =] theorem isConstructibleUnion_iff {Z : Set X} :
    IsConstructibleUnion Z ↔
      ∃ (A : Type u) (D : Stratification X univ A) (B : Set A), Z = D.strataUnion B := by rfl

/-- Every constructible union of strata in $X$ admits a `Stratification` on itself by
restricting the ambient stratification. -/
theorem IsConstructibleUnion.exists_stratification {Z : Set X} (hZ : IsConstructibleUnion Z) :
    ∃ A₀ : Type u, Nonempty (Stratification X Z A₀) :=
  let ⟨_, D, B, heq⟩ := hZ; heq ▸ ⟨B, ⟨D.restrictUnion B⟩⟩

/-- On a compact space, every `IsConstructibleUnion` subset is a finite indexed union of locally
closed subsets. -/
theorem IsConstructibleUnion.exists_finite_locallyClosed_union [CompactSpace X] {Z : Set X}
    (hZ : IsConstructibleUnion Z) :
    ∃ (I : Type u) (_ : Finite I) (F : I → Set X),
      (∀ i, IsLocallyClosed (F i)) ∧ Z = ⋃ i, F i := by
  rcases hZ with ⟨A, D, B, rfl⟩
  have hfin : (univ : Set A).Finite :=
    D.isStratification.locallyFinite.finite_nonempty_of_compact.subset fun α _ ↦
      D.isStratification.nonempty_stratum α
  have : Finite A := finite_univ_iff.mp hfin
  have : Finite B := Subtype.finite
  refine ⟨B, inferInstance, fun b ↦ D.stratum b.val,
    fun b ↦ D.isStratification.isLocallyClosed_stratum b.val, ?_⟩
  simp [Stratification.strataUnion_def, strataUnion_def]

/-- On a compact space, every constructible union of strata is topologically constructible
(`Topology.IsTopConstructible`). -/
theorem IsConstructibleUnion.isTopConstructible_of_compact [CompactSpace X] {Z : Set X}
    (hZ : IsConstructibleUnion Z) : IsTopConstructible Z :=
  let ⟨_, _, _, hF, hZeq⟩ := hZ.exists_finite_locallyClosed_union
  hZeq ▸ IsTopConstructible.iUnion fun i ↦ (hF i).isTopConstructible

/-- On a compact space in which every open subset is retrocompact, every constructible union of
strata satisfies `Topology.IsConstructible`. -/
theorem IsConstructibleUnion.isConstructible_of_compact [CompactSpace X]
    (hretro : ∀ U : Set X, IsOpen U → IsRetrocompact U) {Z : Set X}
    (hZ : IsConstructibleUnion Z) : IsConstructible Z :=
  (isTopConstructible_iff_isConstructible_of_forall_isOpen_isRetrocompact hretro).mp
    hZ.isTopConstructible_of_compact

/-- On any Noetherian topological space, every constructible union of strata satisfies
`Topology.IsConstructible`. -/
theorem IsConstructibleUnion.isConstructible_of_noetherian [NoetherianSpace X] {Z : Set X}
    (hZ : IsConstructibleUnion Z) : IsConstructible Z :=
  isTopConstructible_iff_isConstructible.mp hZ.isTopConstructible_of_compact

/-- The ambient space `Set.univ` is a constructible union of strata. -/
theorem isConstructibleUnion_univ : IsConstructibleUnion (univ : Set X) := by
  by_cases hX : (univ : Set X).Nonempty
  · let D₀ : Stratification X univ (ULift.{u} Unit) :=
      { stratum := fun _ ↦ univ
        isStratification :=
          (isStratification_singleton hX isOpen_univ.isLocallyClosed).of_equiv
            Equiv.ulift rfl fun _ ↦ rfl }
    exact ⟨ULift.{u} Unit, D₀, univ, D₀.strataUnion_univ.symm⟩
  · have hemp : (univ : Set X) = ∅ := not_nonempty_iff_eq_empty.mp hX
    let D₀ : Stratification X univ PEmpty.{u + 1} :=
      { stratum := fun e ↦ e.elim
        isStratification :=
          instIsStratificationEmpty.of_equiv (Equiv.equivEmpty PEmpty) hemp fun e ↦ e.elim }
    exact ⟨PEmpty.{u + 1}, D₀, ∅, hemp.trans D₀.strataUnion_empty.symm⟩

/-- The empty subset is a constructible union of strata. -/
theorem isConstructibleUnion_empty : IsConstructibleUnion (∅ : Set X) :=
  let ⟨A, D, _, _⟩ := isConstructibleUnion_univ (X := X); ⟨A, D, ∅, D.strataUnion_empty.symm⟩

/-- Constructible unions of strata are closed under complementation. -/
theorem IsConstructibleUnion.compl {Z : Set X} (hZ : IsConstructibleUnion Z) :
    IsConstructibleUnion Zᶜ := by
  rcases hZ with ⟨A, D, B, rfl⟩
  exact ⟨A, D, Bᶜ, (compl_eq_univ_sdiff _).trans (D.isStratification.sdiff_strataUnion B)⟩

/-- On a nonempty topological space, every closed subset with dense complement is a
constructible union of strata. -/
theorem _root_.IsClosed.isConstructibleUnion_of_dense_compl [Nonempty X] {Z : Set X}
    (hZ : IsClosed Z) (hdense : Dense Zᶜ) : IsConstructibleUnion Z := by
  by_cases hZ_ne : Z.Nonempty
  · have hS₀ : IsStratification Z (fun _ : ULift.{u} Unit ↦ Z) :=
      (isStratification_singleton hZ_ne hZ.isLocallyClosed).of_equiv Equiv.ulift rfl fun _ ↦ rfl
    let D_ext : Stratification X univ (Option (ULift.{u} Unit)) :=
      { stratum := extendComplStrata Z (fun _ : ULift.{u} Unit ↦ Z)
        isStratification := hS₀.extendCompl_of_dense hZ hdense }
    refine ⟨Option (ULift.{u} Unit), D_ext, {some ⟨()⟩}, ?_⟩
    ext x; simp [D_ext, Stratification.strataUnion_def]
  · exact not_nonempty_iff_eq_empty.mp hZ_ne ▸ isConstructibleUnion_empty

/-- Constructible unions of strata pull back under continuous open maps. -/
theorem IsConstructibleUnion.preimage_of_isOpenMap {Y : Type u} [TopologicalSpace Y] {g : Y → X}
    (hg_cont : Continuous g) (hg_open : IsOpenMap g) {Z : Set X} (hZ : IsConstructibleUnion Z) :
    IsConstructibleUnion (g ⁻¹' Z) := by
  rcases hZ with ⟨A, D, B, rfl⟩
  let D' : Stratification Y univ {α : A // (g ⁻¹' D.stratum α).Nonempty} :=
    { stratum := pullbackStrata g D.stratum
      isStratification :=
        (preimage_univ : g ⁻¹' (univ : Set X) = univ) ▸
          D.isStratification.pullback_of_isOpenMap hg_cont hg_open }
  refine ⟨{α : A // (g ⁻¹' D.stratum α).Nonempty}, D', {α | α.val ∈ B}, ?_⟩
  ext y
  simp only [mem_preimage, Stratification.mem_strataUnion, mem_ofPred_eq, D', pullbackStrata_apply]
  exact ⟨fun ⟨α, hαB, hyα⟩ ↦ ⟨⟨α, ⟨y, hyα⟩⟩, hαB, hyα⟩, fun ⟨α, hαB, hyα⟩ ↦ ⟨α.val, hαB, hyα⟩⟩

/-- Binary intersection of constructible unions of strata is a constructible union of strata
whenever the witnessing ambient stratifications admit a common refinement. -/
theorem IsConstructibleUnion.inter_of_commonRefinement {A₁ A₂ : Type u}
    (D₁ : Stratification X univ A₁) (D₂ : Stratification X univ A₂)
    (hfront : ∀ p : {p : A₁ × A₂ // (D₁.stratum p.1 ∩ D₂.stratum p.2).Nonempty},
      ∃ B, closure (commonRefinementStrata D₁.stratum D₂.stratum p) ∩ univ =
        strataUnion (commonRefinementStrata D₁.stratum D₂.stratum) B)
    (B₁ : Set A₁) (B₂ : Set A₂) :
    IsConstructibleUnion (D₁.strataUnion B₁ ∩ D₂.strataUnion B₂) := by
  have hS : IsStratification (univ : Set X) (commonRefinementStrata D₁.stratum D₂.stratum) := by
    simpa only [univ_inter] using D₁.isStratification.commonRefinement D₂.isStratification fun p ↦
      by simpa only [univ_inter] using hfront p
  let D₁₂ : Stratification X univ {p : A₁ × A₂ // (D₁.stratum p.1 ∩ D₂.stratum p.2).Nonempty} :=
    { stratum := commonRefinementStrata D₁.stratum D₂.stratum, isStratification := hS }
  refine ⟨_, D₁₂, {p | p.val.1 ∈ B₁ ∧ p.val.2 ∈ B₂}, ?_⟩
  ext x
  simp only [mem_inter_iff, Stratification.mem_strataUnion, mem_ofPred_eq, D₁₂,
    commonRefinementStrata_apply]
  exact ⟨fun ⟨⟨α₁, hα₁B, hx₁⟩, ⟨α₂, hα₂B, hx₂⟩⟩ ↦
      ⟨⟨(α₁, α₂), ⟨x, hx₁, hx₂⟩⟩, ⟨hα₁B, hα₂B⟩, hx₁, hx₂⟩,
    fun ⟨p, ⟨hB₁, hB₂⟩, hx₁, hx₂⟩ ↦ ⟨⟨p.val.1, hB₁, hx₁⟩, ⟨p.val.2, hB₂, hx₂⟩⟩⟩

/-- Pushforward stability along stratification-adapted maps: if $g : X_0 \to Y$ maps every
selected source stratum $S_X(\alpha)$ ($\alpha \in B$) onto a union of strata of an ambient
stratification $E$ of $Y$, then $g(\mathrm{strataUnion}\,S_X\,B)$ is a constructible union of
strata in $Y$. -/
theorem IsConstructibleUnion.image_of_adapted.{v} {Y : Type u} [TopologicalSpace Y] {X₀ : Type v}
    {g : X₀ → Y} {A_X : Type*} {A_Y : Type u} (S_X : A_X → Set X₀) (E : Stratification Y univ A_Y)
    (B : Set A_X) (hadapt : ∀ α ∈ B, ∃ C : Set A_Y, g '' S_X α = E.strataUnion C) :
    IsConstructibleUnion (g '' strataUnion S_X B) := by
  have hex : ∀ α : A_X, ∃ C : Set A_Y, α ∈ B → g '' S_X α = E.strataUnion C := fun α ↦ by
    by_cases hα : α ∈ B
    · exact let ⟨C, hC⟩ := hadapt α hα; ⟨C, fun _ ↦ hC⟩
    · exact ⟨∅, fun h ↦ (hα h).elim⟩
  choose C hC using hex
  refine ⟨A_Y, E, ⋃ α ∈ B, C α, ?_⟩
  ext y
  simp only [mem_image, mem_strataUnion, Stratification.mem_strataUnion, mem_iUnion]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨α, hαB, hxα⟩, rfl⟩
    have hy : g x ∈ E.strataUnion (C α) := hC α hαB ▸ ⟨x, hxα, rfl⟩
    rcases Stratification.mem_strataUnion.mp hy with ⟨β, hβC, hyβ⟩
    exact ⟨β, ⟨α, hαB, hβC⟩, hyβ⟩
  · rintro ⟨β, ⟨α, hαB, hβC⟩, hyβ⟩
    have hy : y ∈ g '' S_X α := (hC α hαB).symm ▸ Stratification.mem_strataUnion.mpr ⟨β, hβC, hyβ⟩
    rcases hy with ⟨x, hxα, rfl⟩
    exact ⟨x, ⟨α, hαB, hxα⟩, rfl⟩

/-- **Local openness dichotomy for constructible unions** on an arbitrary topological space:
inside every nonempty open subset $U \subseteq X$, there exists a nonempty open subset $W
\subseteq U$ contained either in $Z$ or in $X \setminus Z$. -/
theorem IsConstructibleUnion.exists_nonempty_isOpen_subset_or_compl_of_isOpen {Z U : Set X}
    (hZ : IsConstructibleUnion Z) (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    ∃ W : Set X, W.Nonempty ∧ IsOpen W ∧ W ⊆ U ∧ (W ⊆ Z ∨ W ⊆ Zᶜ) := by
  rcases hZ with ⟨A, D, B, rfl⟩
  have hD := D.isStratification
  obtain ⟨x₀, hx₀⟩ := hU_ne
  obtain ⟨U_lf, hU_lf_nhds, hU_lf_fin⟩ := hD.locallyFinite x₀
  obtain ⟨V₀, hV₀_sub, hV₀_open, hx₀_V₀⟩ := mem_nhds_iff.mp hU_lf_nhds
  let V : Set X := U ∩ V₀
  have hV_open : IsOpen V := hU_open.inter hV₀_open
  let S_fin : Set A := {α | (D.stratum α ∩ V).Nonempty}
  have hS_fin : S_fin.Finite :=
    hU_lf_fin.subset fun α ⟨y, hyα, _, hyV₀⟩ ↦ ⟨y, hyα, hV₀_sub hyV₀⟩
  have hS_ne : S_fin.Nonempty :=
    let ⟨α, hx₀_α⟩ := mem_iUnion.mp (by rw [hD.iUnion_eq]; exact mem_univ x₀)
    ⟨α, x₀, hx₀_α, hx₀, hx₀_V₀⟩
  classical
  let F : Finset A := hS_fin.toFinset
  have hF_ne : F.Nonempty := let ⟨α, hα⟩ := hS_ne; ⟨α, hS_fin.mem_toFinset.mpr hα⟩
  obtain ⟨α₀, hα₀F, hmin⟩ := F.exists_minimalFor
    (fun α ↦ (F.filter fun γ ↦ D.stratum α ⊆ closure (D.stratum γ)).card) hF_ne
  obtain ⟨y₀, hy₀_α₀, hy₀_V⟩ := hS_fin.mem_toFinset.mp hα₀F
  obtain ⟨O, C, hO_open, hC_closed, hstr_eq⟩ := hD.isLocallyClosed_stratum α₀
  have hcl_sub : closure (D.stratum α₀) ⊆ C :=
    closure_minimal (fun z hz ↦ (hstr_eq ▸ hz).2) hC_closed
  let F_bad : Finset A := F.filter fun γ ↦ ¬ D.stratum α₀ ⊆ closure (D.stratum γ)
  let K : Set X := ⋃ γ ∈ F_bad, closure (D.stratum γ)
  have hK_closed : IsClosed K := F_bad.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closure
  have hy₀_notK : y₀ ∉ K := by
    simp only [K, F_bad, mem_iUnion, Finset.mem_filter, not_exists]
    exact fun γ ⟨_, hnot⟩ hy₀_cl ↦ hnot (hD.subset_closure_of_inter_nonempty ⟨y₀, hy₀_cl, hy₀_α₀⟩)
  let W : Set X := V ∩ O ∩ Kᶜ
  have hW_str : W ⊆ D.stratum α₀ := by
    intro z ⟨⟨hz_V, hz_O⟩, hz_notK⟩
    rcases mem_iUnion.mp (by rw [hD.iUnion_eq]; exact mem_univ z) with ⟨β, hz_β⟩
    have hβF : β ∈ F := hS_fin.mem_toFinset.mpr ⟨z, hz_β, hz_V⟩
    have hα₀_clβ : D.stratum α₀ ⊆ closure (D.stratum β) := by
      by_contra hnot
      exact hz_notK (mem_biUnion (Finset.mem_filter.mpr ⟨hβF, hnot⟩) (subset_closure hz_β))
    have hsub_fin : F.filter (fun γ ↦ D.stratum β ⊆ closure (D.stratum γ)) ⊆
        F.filter (fun γ ↦ D.stratum α₀ ⊆ closure (D.stratum γ)) := fun γ hγ ↦ by
      rw [Finset.mem_filter] at hγ ⊢
      exact ⟨hγ.1, hα₀_clβ.trans (closure_minimal hγ.2 isClosed_closure)⟩
    have hcard_le := Finset.card_le_card hsub_fin
    have hfin_eq := Finset.eq_of_subset_of_card_le hsub_fin (hmin hβF hcard_le)
    have hα₀_in : α₀ ∈ F.filter (fun γ ↦ D.stratum β ⊆ closure (D.stratum γ)) :=
      hfin_eq ▸ Finset.mem_filter.mpr ⟨hα₀F, subset_closure⟩
    exact hstr_eq ▸ ⟨hz_O, hcl_sub ((Finset.mem_filter.mp hα₀_in).2 hz_β)⟩
  refine ⟨W, ⟨y₀, ⟨hy₀_V, (hstr_eq ▸ hy₀_α₀).1⟩, hy₀_notK⟩,
    (hV_open.inter hO_open).inter hK_closed.isOpen_compl, fun z hz ↦ hz.1.1.1, ?_⟩
  by_cases hB : α₀ ∈ B
  · exact Or.inl fun z hz ↦ Stratification.mem_strataUnion.mpr ⟨α₀, hB, hW_str hz⟩
  · refine Or.inr fun z hz hz_u ↦ ?_
    rcases Stratification.mem_strataUnion.mp hz_u with ⟨β, hβB, hz_β⟩
    have heq : α₀ = β := by
      by_contra hne
      exact disjoint_left.mp (hD.pairwiseDisjoint hne) (hW_str hz) hz_β
    exact hB (heq ▸ hβB)

/-- Global openness dichotomy on any nonempty topological space: for every constructible union
$Z \subseteq X$, there exists a nonempty open subset $W \subseteq X$ contained either in $Z$ or
in $X \setminus Z$. -/
theorem IsConstructibleUnion.exists_nonempty_isOpen_subset_or_compl [Nonempty X] {Z : Set X}
    (hZ : IsConstructibleUnion Z) :
    ∃ W : Set X, W.Nonempty ∧ IsOpen W ∧ (W ⊆ Z ∨ W ⊆ Zᶜ) :=
  let ⟨W, hW_ne, hW_open, _, hsub⟩ :=
    hZ.exists_nonempty_isOpen_subset_or_compl_of_isOpen isOpen_univ univ_nonempty
  ⟨W, hW_ne, hW_open, hsub⟩
end ConstructibleUnions

/-! ### Euclidean witnesses and non-vacuity -/

section RealWitnesses
/-- Non-tautology witness for `Topology.IsStratification` on $\mathbb{R}$: the overlapping two-
piece family $(-\infty, 0], [0, \infty)$ fails pairwise disjointness at $0$. -/
theorem exists_not_isStratification_real :
    ∃ S : Bool → Set ℝ, ¬ IsStratification (univ : Set ℝ) S :=
  ⟨fun b ↦ if b then Ici 0 else Iic 0, fun h ↦
    disjoint_left.mp (h.pairwiseDisjoint (by decide : true ≠ false))
      (mem_Ici.mpr le_rfl) (mem_Iic.mpr le_rfl)⟩

/-- Positive non-vacuity witness for `Topology.IsStratification` on a nontrivial topological
space. -/
theorem exists_nontrivial_isStratification :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X) (A : Type) (S : A → Set X),
      IsStratification (univ : Set X) S :=
  ⟨ℝ, inferInstance, inferInstance, Unit, singletonStrata univ,
    isStratification_singleton univ_nonempty isOpen_univ.isLocallyClosed⟩

/-- On $\mathbb{R}$ with the Euclidean topology, $\{0\}$ is a constructible union of strata. -/
theorem isConstructibleUnion_singleton_zero_real : IsConstructibleUnion ({(0 : ℝ)} : Set ℝ) :=
  isClosed_singleton.isConstructibleUnion_of_dense_compl (dense_compl_singleton (0 : ℝ))

/-- On $\mathbb{R}$ with the Euclidean topology, $\mathbb{Q} \subset \mathbb{R}$ is not a
constructible union of strata. -/
theorem not_isConstructibleUnion_rat_range_real :
    ¬ IsConstructibleUnion (range ((↑) : ℚ → ℝ)) := by
  intro hQ
  obtain ⟨W, ⟨x, hxW⟩, hW_open, hsub | hsub⟩ := hQ.exists_nonempty_isOpen_subset_or_compl
  · rcases dense_irrational.inter_open_nonempty W hW_open ⟨x, hxW⟩ with ⟨y, hyW, hy_notQ⟩
    exact hy_notQ (hsub hyW)
  · rcases Rat.denseRange_cast.inter_open_nonempty W hW_open ⟨x, hxW⟩ with ⟨y, hyW, hyQ⟩
    exact hsub hyW hyQ

/-- Positive non-vacuity witness for `Topology.IsConstructibleUnion` on a nontrivial topological
space. -/
theorem exists_nontrivial_isConstructibleUnion :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X) (Z : Set X),
      Z.Nonempty ∧ Z ≠ univ ∧ IsConstructibleUnion Z :=
  ⟨ℝ, inferInstance, inferInstance, {0}, singleton_nonempty 0,
    fun h ↦ by have h1 : (1 : ℝ) ∈ ({0} : Set ℝ) := h ▸ mem_univ 1; norm_num at h1,
    isConstructibleUnion_singleton_zero_real⟩

/-- Non-tautology witness for `Topology.IsConstructibleUnion` on a nontrivial topological space. -/
theorem exists_nontrivial_not_isConstructibleUnion :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X) (Z : Set X),
      ¬ IsConstructibleUnion Z :=
  ⟨ℝ, inferInstance, inferInstance, range ((↑) : ℚ → ℝ), not_isConstructibleUnion_rat_range_real⟩
end RealWitnesses
end Topology
