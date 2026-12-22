module

public import Mathlib.Algebra.Group.Action.Prod
public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Topology.Algebra.ConstMulAction

import Mathlib.Topology.Algebra.Semigroup

/-!
# Left Ideals and the Ellis Enveloping Semigroup

This module develops semigroup left ideals and minimal left ideals together with Ellis's enveloping
semigroup $E(M, X) \subseteq X^X$ as a compact Hausdorff right-topological monoid:
1. Multiplicative and additive left ideals (`Semigroup.IsLeftIdeal`, `AddSemigroup.IsLeftIdeal`) and
   minimal left ideals (`Semigroup.IsMinimalLeftIdeal`, `AddSemigroup.IsMinimalLeftIdeal`), with
   pairwise equality-or-disjointness.
2. The Ellis enveloping semigroup `MulAction.EllisSemigroup` (and its additive abbreviation
   `AddAction.EllisSemigroup`), its pointwise-convergence subspace topology, compactness and
   Hausdorff separation via Tychonoff's theorem, dense embedding `toEllisSemigroup`, orbit-closure
   and diagonal orbit-closure evaluation formulas, composition monoid structure, right-translation
   continuity, and Ellis–Numakura existence of idempotents and minimal left ideals.

## Main declarations

- `Semigroup.IsLeftIdeal`, `AddSemigroup.IsLeftIdeal`, `Semigroup.IsMinimalLeftIdeal`,
  `AddSemigroup.IsMinimalLeftIdeal`, `Semigroup.IsMinimalLeftIdeal.eq_or_disjoint`: semigroup left
  ideals and minimal left ideals.
- `MulAction.ellisSemigroupSet`, `MulAction.EllisSemigroup`, `AddAction.ellisSemigroupSet`,
  `AddAction.EllisSemigroup`, `MulAction.EllisSemigroup.toEllisSemigroup`,
  `MulAction.EllisSemigroup.toEllisSemigroupMonoidHom`,
  `MulAction.EllisSemigroup.continuous_mul_right`,
  `MulAction.EllisSemigroup.continuous_toEllisSemigroup_mul`,
  `MulAction.EllisSemigroup.closure_orbit_eq_range`,
  `MulAction.EllisSemigroup.closure_orbit_prod_eq_range`: Ellis enveloping semigroup and orbit
  evaluation.
- `MulAction.EllisSemigroup.exists_isIdempotentElem_of_isCompact_subsemigroup`,
  `MulAction.EllisSemigroup.exists_isMinimalLeftIdeal_subset_of_isClosed`,
  `MulAction.EllisSemigroup.exists_isMinimalLeftIdeal`,
  `MulAction.EllisSemigroup.principal_eq_of_isMinimalLeftIdeal`,
  `MulAction.EllisSemigroup.exists_isIdempotentElem_and_right_id`: Ellis–Numakura idempotents and
  minimal left ideals of $E(M, X)$.
-/

@[expose] public section

open Filter Function Set Topology
open scoped Pointwise Topology

/-! ### Section 1: Semigroup Left Ideals and Minimal Left Ideals -/

namespace Semigroup

section LeftIdeals

variable {S : Type*} [Mul S]

variable (S) in
/-- A subset $L \subseteq S$ of a multiplicative carrier $S$ is a *left ideal* if $L$ is nonempty
and $s \cdot p \in L$ for all $s \in S$ and $p \in L$. -/
@[to_additive
  /-- A subset $L \subseteq S$ of an additive carrier $S$ is a *left ideal* if $L$ is nonempty and
  $s + p \in L$ for all $s \in S$ and $p \in L$. -/]
def IsLeftIdeal (L : Set S) : Prop :=
  L.Nonempty ∧ ∀ s : S, ∀ p ∈ L, s * p ∈ L

variable (S) in
/-- Definitional unfolding of `Semigroup.IsLeftIdeal`. -/
@[to_additive /-- Definitional unfolding of `AddSemigroup.IsLeftIdeal`. -/]
theorem isLeftIdeal_def (L : Set S) :
    IsLeftIdeal S L = (L.Nonempty ∧ ∀ s : S, ∀ p ∈ L, s * p ∈ L) := rfl

/-- Characterization of `Semigroup.IsLeftIdeal` by nonemptiness and left-multiplication closure. -/
@[to_additive (attr := simp, grind =)
  /-- Characterization of `AddSemigroup.IsLeftIdeal` by nonemptiness and left-addition closure. -/]
theorem isLeftIdeal_iff {L : Set S} :
    IsLeftIdeal S L ↔ L.Nonempty ∧ ∀ s : S, ∀ p ∈ L, s * p ∈ L := Iff.rfl

/-- Every left ideal of $S$ is nonempty. -/
@[to_additive /-- Every additive left ideal of $S$ is nonempty. -/]
theorem IsLeftIdeal.nonempty {L : Set S} (hL : IsLeftIdeal S L) : L.Nonempty := hL.1

/-- Left multiplication by any element $s \in S$ preserves membership in a left ideal $L$. -/
@[to_additive
  /-- Left addition by any element $s \in S$ preserves membership in an additive left ideal
  $L$. -/]
theorem IsLeftIdeal.mul_mem {L : Set S} (hL : IsLeftIdeal S L) (s : S) {p : S} (hp : p ∈ L) :
    s * p ∈ L := hL.2 s p hp

/-- The ambient carrier `Set.univ` is a left ideal whenever $S$ is nonempty. -/
@[to_additive
  /-- The ambient carrier `Set.univ` is an additive left ideal whenever $S$ is nonempty. -/]
theorem isLeftIdeal_univ [Nonempty S] : IsLeftIdeal S Set.univ :=
  ⟨Set.univ_nonempty, fun _ _ _ ↦ Set.mem_univ _⟩

variable (S) in
/-- A subset $L \subseteq S$ is a *minimal left ideal* of $S$ if $L$ is a left ideal of $S$ and
every left ideal $J \subseteq L$ of $S$ equals $L$. -/
@[to_additive
  /-- A subset $L \subseteq S$ is a *minimal left ideal* of an additive carrier $S$ if $L$ is an
  additive left ideal of $S$ and every additive left ideal $J \subseteq L$ of $S$ equals $L$. -/]
def IsMinimalLeftIdeal (L : Set S) : Prop :=
  IsLeftIdeal S L ∧ ∀ ⦃J : Set S⦄, J ⊆ L → IsLeftIdeal S J → J = L

variable (S) in
/-- Definitional unfolding of `Semigroup.IsMinimalLeftIdeal`. -/
@[to_additive /-- Definitional unfolding of `AddSemigroup.IsMinimalLeftIdeal`. -/]
theorem isMinimalLeftIdeal_def (L : Set S) :
    IsMinimalLeftIdeal S L = (IsLeftIdeal S L ∧ ∀ ⦃J : Set S⦄, J ⊆ L → IsLeftIdeal S J → J = L) :=
  rfl

/-- Characterization of `Semigroup.IsMinimalLeftIdeal` by being a left ideal with no proper left
ideal subsets. -/
@[to_additive (attr := simp, grind =)
  /-- Characterization of `AddSemigroup.IsMinimalLeftIdeal` by being an additive left ideal with no
  proper additive left ideal subsets. -/]
theorem isMinimalLeftIdeal_iff {L : Set S} :
    IsMinimalLeftIdeal S L ↔ IsLeftIdeal S L ∧ ∀ ⦃J : Set S⦄, J ⊆ L → IsLeftIdeal S J → J = L :=
  Iff.rfl

/-- Every minimal left ideal is a left ideal. -/
@[to_additive /-- Every minimal additive left ideal is an additive left ideal. -/]
theorem IsMinimalLeftIdeal.isLeftIdeal {L : Set S} (hL : IsMinimalLeftIdeal S L) :
    IsLeftIdeal S L := hL.1

/-- Every minimal left ideal is nonempty. -/
@[to_additive /-- Every minimal additive left ideal is nonempty. -/]
theorem IsMinimalLeftIdeal.nonempty {L : Set S} (hL : IsMinimalLeftIdeal S L) : L.Nonempty :=
  hL.1.nonempty

/-- Left multiplication by any element $s \in S$ maps a minimal left ideal into itself. -/
@[to_additive
  /-- Left addition by any element $s \in S$ maps a minimal additive left ideal into itself. -/]
theorem IsMinimalLeftIdeal.mul_mem {L : Set S} (hL : IsMinimalLeftIdeal S L) (s : S) {p : S}
    (hp : p ∈ L) : s * p ∈ L := hL.1.mul_mem s hp

/-- Any left ideal $J \subseteq L$ contained in a minimal left ideal $L$ equals $L$. -/
@[to_additive
  /-- Any additive left ideal $J \subseteq L$ contained in a minimal additive left ideal $L$ equals
  $L$. -/]
theorem IsMinimalLeftIdeal.eq_of_subset {L J : Set S} (hL : IsMinimalLeftIdeal S L) (hJL : J ⊆ L)
    (hJ : IsLeftIdeal S J) : J = L := hL.2 hJL hJ

/-- Two minimal left ideals $L_1, L_2 \subseteq S$ are either equal or disjoint. -/
@[to_additive
  /-- Two minimal additive left ideals $L_1, L_2 \subseteq S$ are either equal or disjoint. -/]
theorem IsMinimalLeftIdeal.eq_or_disjoint {L₁ L₂ : Set S} (hL₁ : IsMinimalLeftIdeal S L₁)
    (hL₂ : IsMinimalLeftIdeal S L₂) : L₁ = L₂ ∨ Disjoint L₁ L₂ := by
  by_cases hdisj : Disjoint L₁ L₂
  · exact Or.inr hdisj
  · rw [Set.not_disjoint_iff_nonempty_inter] at hdisj
    have hinter : IsLeftIdeal S (L₁ ∩ L₂) :=
      ⟨hdisj, fun s _ hp ↦ ⟨hL₁.mul_mem s hp.1, hL₂.mul_mem s hp.2⟩⟩
    exact Or.inl <|
      (hL₁.eq_of_subset Set.inter_subset_left hinter).symm.trans
        (hL₂.eq_of_subset Set.inter_subset_right hinter)

/-- Positive `[Nontrivial]` non-vacuity witness for `Semigroup.IsLeftIdeal`: `{0}` is a proper
left ideal of `(ℕ, *)`. -/
theorem exists_nontrivial_isLeftIdeal :
    ∃ (S : Type) (_ : Monoid S) (_ : Nontrivial S) (L : Set S),
      L ≠ Set.univ ∧ Semigroup.IsLeftIdeal S L := by
  refine ⟨ℕ, inferInstance, inferInstance, {0}, fun heq ↦ ?_,
    ⟨Set.singleton_nonempty 0, fun s p hp ↦ ?_⟩⟩
  · have h1 : (1 : ℕ) ∈ ({0} : Set ℕ) := heq.symm ▸ Set.mem_univ 1
    exact Nat.one_ne_zero (Set.mem_singleton_iff.mp h1)
  · rw [Set.mem_singleton_iff.mp hp, mul_zero]; exact Set.mem_singleton 0

/-- Negative `[Nontrivial]` separation witness for `Semigroup.IsLeftIdeal`: `{1}` is a nonempty
subset of `(ℕ, *)` that is not a left ideal. -/
theorem exists_nontrivial_not_isLeftIdeal :
    ∃ (S : Type) (_ : Monoid S) (_ : Nontrivial S) (L : Set S),
      L.Nonempty ∧ ¬ Semigroup.IsLeftIdeal S L := by
  refine ⟨ℕ, inferInstance, inferInstance, {1}, Set.singleton_nonempty 1, fun hL ↦ ?_⟩
  have h0 : (0 : ℕ) * 1 ∈ ({1} : Set ℕ) := hL.mul_mem 0 (Set.mem_singleton 1)
  rw [zero_mul, Set.mem_singleton_iff] at h0
  exact Nat.zero_ne_one h0

end LeftIdeals

end Semigroup

namespace AddSemigroup

/-- Positive `[Nontrivial]` non-vacuity witness for `AddSemigroup.IsLeftIdeal`: `{n : ℕ | 1 ≤ n}`
is a proper additive left ideal of `(ℕ, +)`. -/
theorem exists_nontrivial_isLeftIdeal :
    ∃ (S : Type) (_ : AddMonoid S) (_ : Nontrivial S) (L : Set S),
      L ≠ Set.univ ∧ AddSemigroup.IsLeftIdeal S L := by
  refine ⟨ℕ, inferInstance, inferInstance, Set.Ici (1 : ℕ), fun heq ↦ ?_,
    ⟨⟨1, Set.mem_Ici.mpr le_rfl⟩, fun s p hp ↦
      Set.mem_Ici.mpr (le_trans (Set.mem_Ici.mp hp) (Nat.le_add_left p s))⟩⟩
  have h0 : (0 : ℕ) ∈ Set.Ici (1 : ℕ) := heq.symm ▸ Set.mem_univ 0
  exact Nat.not_succ_le_zero 0 (Set.mem_Ici.mp h0)

/-- Negative `[Nontrivial]` separation witness for `AddSemigroup.IsLeftIdeal`: `{0}` is a nonempty
subset of `(ℕ, +)` that is not an additive left ideal. -/
theorem exists_nontrivial_not_isLeftIdeal :
    ∃ (S : Type) (_ : AddMonoid S) (_ : Nontrivial S) (L : Set S),
      L.Nonempty ∧ ¬ AddSemigroup.IsLeftIdeal S L := by
  refine ⟨ℕ, inferInstance, inferInstance, {0}, Set.singleton_nonempty 0, fun hL ↦ ?_⟩
  have h1 : (1 : ℕ) + 0 ∈ ({0} : Set ℕ) := hL.add_mem 1 (Set.mem_singleton 0)
  rw [add_zero, Set.mem_singleton_iff] at h1
  exact Nat.one_ne_zero h1

end AddSemigroup

/-! ### Section 2: Ellis Enveloping Semigroup and Compact Right-Topological Monoid Structure -/

namespace MulAction

/-- The underlying set $E(M, X) = \overline{\{x \mapsto m \cdot x \mid m \in M\}} \subseteq X^X$ of
the Ellis enveloping semigroup inside the product space $X \to X$. -/
def ellisSemigroupSet (M X : Type*) [TopologicalSpace X] [SMul M X] : Set (X → X) :=
  closure (Set.range fun m : M ↦ (m • · : X → X))

/-- Definitional unfolding of `MulAction.ellisSemigroupSet`. -/
theorem ellisSemigroupSet_def (M X : Type*) [TopologicalSpace X] [SMul M X] :
    ellisSemigroupSet M X = closure (Set.range fun m : M ↦ (m • · : X → X)) := rfl

/-- Every acting transformation $x \mapsto m \cdot x$ belongs to `MulAction.ellisSemigroupSet`. -/
theorem smul_mem_ellisSemigroupSet {M X : Type*} [TopologicalSpace X] [SMul M X] (m : M) :
    (m • · : X → X) ∈ ellisSemigroupSet M X := subset_closure ⟨m, rfl⟩

/-- `MulAction.ellisSemigroupSet` is closed in the product topology on $X \to X$. -/
theorem isClosed_ellisSemigroupSet (M X : Type*) [TopologicalSpace X] [SMul M X] :
    IsClosed (ellisSemigroupSet M X) := isClosed_closure

/-- When $X$ is compact, `MulAction.ellisSemigroupSet` is compact in $X \to X$. -/
theorem isCompact_ellisSemigroupSet (M X : Type*) [TopologicalSpace X] [CompactSpace X]
    [SMul M X] : IsCompact (ellisSemigroupSet M X) := (isClosed_ellisSemigroupSet M X).isCompact

/-- The **Ellis enveloping semigroup** $E(M, X)$ of an action of $M$ on a topological space $X$:
elements are self-maps $p : X \to X$ belonging to the pointwise closure
$\overline{\{\tau_m \mid m \in M\}} \subseteq X^X$, composed via $(p \cdot q)(x) = p(q(x))$. -/
structure EllisSemigroup (M X : Type*) [TopologicalSpace X] [SMul M X] where
  /-- Underlying transformation $X \to X$ in the pointwise closure of the action. -/
  toFun : X → X
  /-- Proof that `toFun` lies in the pointwise closure `MulAction.ellisSemigroupSet M X`. -/
  mem_ellisSemigroupSet' : toFun ∈ ellisSemigroupSet M X

end MulAction

namespace AddAction

/-- The underlying set $E(M, X) = \overline{\{x \mapsto m +_v x \mid m \in M\}} \subseteq X^X$ of
the Ellis enveloping semigroup of an additive action of $M$ on $X$. -/
def ellisSemigroupSet (M X : Type*) [TopologicalSpace X] [VAdd M X] : Set (X → X) :=
  closure (Set.range fun m : M ↦ (m +ᵥ · : X → X))

/-- Definitional unfolding of `AddAction.ellisSemigroupSet`. -/
theorem ellisSemigroupSet_def (M X : Type*) [TopologicalSpace X] [VAdd M X] :
    ellisSemigroupSet M X = closure (Set.range fun m : M ↦ (m +ᵥ · : X → X)) := rfl

/-- Bridge identifying `AddAction.ellisSemigroupSet M X` with
`MulAction.ellisSemigroupSet (Multiplicative M) X`. -/
@[simp]
theorem ellisSemigroupSet_eq_multiplicative (M X : Type*) [TopologicalSpace X] [VAdd M X] :
    ellisSemigroupSet M X = MulAction.ellisSemigroupSet (Multiplicative M) X := by
  rw [ellisSemigroupSet_def, MulAction.ellisSemigroupSet_def]
  have hrng : (Set.range fun m : M ↦ (m +ᵥ · : X → X)) =
      Set.range fun m : Multiplicative M ↦ (m • · : X → X) := by
    ext f; exact ⟨fun ⟨m, hm⟩ ↦ ⟨Multiplicative.ofAdd m, hm⟩,
      fun ⟨m, hm⟩ ↦ ⟨Multiplicative.toAdd m, hm⟩⟩
  rw [hrng]

/-- The Ellis enveloping semigroup $E(M, X)$ of an additive action of $M$ on $X$, defined as an
abbreviation for `MulAction.EllisSemigroup (Multiplicative M) X` so that composition of self-maps
on $X$ carries its canonical multiplicative `Monoid` structure. -/
abbrev EllisSemigroup (M X : Type*) [TopologicalSpace X] [VAdd M X] : Type _ :=
  MulAction.EllisSemigroup (Multiplicative M) X

/-- Pointwise continuity of an additive action `ContinuousConstVAdd M X` transfers to
`ContinuousConstSMul (Multiplicative M) X`. -/
instance instContinuousConstSMulMultiplicative {M X : Type*} [TopologicalSpace X] [VAdd M X]
    [ContinuousConstVAdd M X] : ContinuousConstSMul (Multiplicative M) X where
  continuous_const_smul m := continuous_const_vadd (Multiplicative.toAdd m)

end AddAction

namespace MulAction

namespace EllisSemigroup

section Basic

variable {M X : Type*} [TopologicalSpace X] [SMul M X]

/-- Function-like coercion from `EllisSemigroup M X` to $X \to X$. -/
instance instFunLike : FunLike (EllisSemigroup M X) X X where
  coe := toFun
  coe_injective p q h := by cases p; cases q; congr

/-- The underlying function field `toFun` equals the function coercion. -/
@[simp, grind =]
theorem toFun_eq_coe (p : EllisSemigroup M X) : p.toFun = ⇑p := rfl

/-- Coercion of a constructed element `⟨f, hf⟩ : EllisSemigroup M X` back to $X \to X$. -/
@[simp, grind =]
theorem coe_mk (f : X → X) (hf : f ∈ ellisSemigroupSet M X) :
    ⇑(⟨f, hf⟩ : EllisSemigroup M X) = f := rfl

/-- Pointwise evaluation of a constructed element of `EllisSemigroup M X`. -/
theorem mk_apply (f : X → X) (hf : f ∈ ellisSemigroupSet M X) (x : X) :
    (⟨f, hf⟩ : EllisSemigroup M X) x = f x := rfl

/-- Extensionality for `EllisSemigroup M X`: two elements coincide iff they agree pointwise on
$X$. -/
@[ext]
theorem ext {p q : EllisSemigroup M X} (h : ∀ x : X, p x = q x) : p = q := DFunLike.ext p q h

/-- Every $p \in E(M, X)$ belongs as a map $X \to X$ to `MulAction.ellisSemigroupSet M X`. -/
theorem coe_mem_ellisSemigroupSet (p : EllisSemigroup M X) :
    (p : X → X) ∈ ellisSemigroupSet M X := p.mem_ellisSemigroupSet'

/-- Subspace (pointwise convergence) topology on `EllisSemigroup M X` induced from $X \to X$. -/
instance instTopologicalSpace : TopologicalSpace (EllisSemigroup M X) :=
  TopologicalSpace.induced (fun p : EllisSemigroup M X ↦ (p : X → X)) inferInstance

/-- The coercion `EllisSemigroup M X → (X → X)` is a topological inducing map. -/
theorem isInducing_coe : IsInducing (fun p : EllisSemigroup M X ↦ (p : X → X)) := ⟨rfl⟩

/-- The coercion `EllisSemigroup M X → (X → X)` is a closed embedding with range
`ellisSemigroupSet M X`. -/
theorem isClosedEmbedding_coe :
    IsClosedEmbedding (fun p : EllisSemigroup M X ↦ (p : X → X)) where
  eq_induced := rfl
  injective := DFunLike.coe_injective
  isClosed_range := by
    have hrng : Set.range (fun p : EllisSemigroup M X ↦ (p : X → X)) = ellisSemigroupSet M X := by
      ext f; exact ⟨fun ⟨p, hp⟩ ↦ hp ▸ p.mem_ellisSemigroupSet', fun hf ↦ ⟨⟨f, hf⟩, rfl⟩⟩
    rw [hrng]; exact isClosed_ellisSemigroupSet M X

/-- When $X$ is Hausdorff, `EllisSemigroup M X` is Hausdorff. -/
instance instT2Space [T2Space X] : T2Space (EllisSemigroup M X) := isClosedEmbedding_coe.t2Space

/-- When $X$ is compact, `EllisSemigroup M X` is compact by Tychonoff's theorem. -/
instance instCompactSpace [CompactSpace X] : CompactSpace (EllisSemigroup M X) :=
  isClosedEmbedding_coe.compactSpace

/-- Canonical map $\tau : M \to E(M, X)$ sending $m \in M$ to $x \mapsto m \cdot x$. -/
def toEllisSemigroup (m : M) : EllisSemigroup M X := ⟨(m • ·), smul_mem_ellisSemigroupSet m⟩

/-- Definitional unfolding of `MulAction.EllisSemigroup.toEllisSemigroup`. -/
theorem toEllisSemigroup_def (m : M) :
    toEllisSemigroup (X := X) m = ⟨(m • ·), smul_mem_ellisSemigroupSet m⟩ := rfl

/-- Pointwise evaluation of `MulAction.EllisSemigroup.toEllisSemigroup`. -/
@[simp, grind =]
theorem toEllisSemigroup_apply (m : M) (x : X) : toEllisSemigroup (X := X) m x = m • x := rfl

/-- When $M$ is nonempty, `EllisSemigroup M X` is nonempty. -/
instance instNonempty [Nonempty M] : Nonempty (EllisSemigroup M X) :=
  let ⟨m⟩ := ‹Nonempty M›; ⟨toEllisSemigroup m⟩

/-- Continuity of the coercion `EllisSemigroup M X → (X → X)`. -/
@[continuity, fun_prop]
theorem continuous_coe : Continuous (fun p : EllisSemigroup M X ↦ (p : X → X)) :=
  isInducing_coe.continuous

/-- Pointwise evaluation $\mathrm{ev}_x : E(M, X) \to X$, $p \mapsto p(x)$, is continuous for every
$x \in X$. -/
@[continuity, fun_prop]
theorem continuous_eval (x : X) : Continuous (fun p : EllisSemigroup M X ↦ p x) :=
  (continuous_apply x).comp continuous_coe

/-- The acting transformations $\{\tau_m \mid m \in M\}$ have dense range in `EllisSemigroup M X`.
-/
theorem denseRange_toEllisSemigroup :
    DenseRange (toEllisSemigroup : M → EllisSemigroup M X) := by
  intro p; rw [mem_closure_iff]; intro U hUo hpU
  rw [isOpen_induced_iff] at hUo; rcases hUo with ⟨V, hVo, rfl⟩
  rcases mem_closure_iff.mp p.mem_ellisSemigroupSet' V hVo hpU with ⟨_, hfV, m, rfl⟩
  exact ⟨toEllisSemigroup m, hfV, m, rfl⟩

/-- Canonical evaluation action of `EllisSemigroup M X` on $X$ via $p \cdot x = p(x)$. -/
instance instSMul : SMul (EllisSemigroup M X) X where smul p x := p x

/-- Scalar multiplication by `EllisSemigroup M X` evaluates the underlying self-map. -/
@[simp, grind =]
theorem smul_apply (p : EllisSemigroup M X) (x : X) : p • x = p x := rfl

/-- **Orbit-closure evaluation**: on a compact Hausdorff space $X$, for every $x \in X$ one has
$\overline{\mathcal{O}_M(x)} = \{p(x) \mid p \in E(M, X)\}$. -/
theorem closure_orbit_eq_range [CompactSpace X] [T2Space X] (x : X) :
    closure (MulAction.orbit M x) = Set.range (fun p : EllisSemigroup M X ↦ p x) := by
  have hcpt : IsCompact (Set.range (fun p : EllisSemigroup M X ↦ p x)) :=
    isCompact_range (continuous_eval x)
  have horb_sub : MulAction.orbit M x ⊆ Set.range (fun p : EllisSemigroup M X ↦ p x) := by
    rintro _ ⟨m, rfl⟩; exact ⟨toEllisSemigroup m, rfl⟩
  refine Subset.antisymm (closure_minimal horb_sub hcpt.isClosed) ?_
  rintro _ ⟨p, rfl⟩
  have himg := image_closure_subset_closure_image (continuous_eval x)
    (Set.mem_image_of_mem (fun q : EllisSemigroup M X ↦ q x) (denseRange_toEllisSemigroup p))
  have heq : (fun q : EllisSemigroup M X ↦ q x) ''
      Set.range (toEllisSemigroup : M → EllisSemigroup M X) = MulAction.orbit M x := by
    ext y; simp only [mem_image, mem_range, exists_exists_eq_and, toEllisSemigroup_apply,
      MulAction.mem_orbit_iff]
  rwa [heq] at himg

/-- **Diagonal orbit-closure evaluation**: on a compact Hausdorff space $X$, for every pair
$(x, y) \in X \times X$ one has
$\overline{\mathcal{O}_M(x, y)} = \{(p(x), p(y)) \mid p \in E(M, X)\}$. -/
theorem closure_orbit_prod_eq_range [CompactSpace X] [T2Space X] (x y : X) :
    closure (MulAction.orbit M (x, y)) =
      Set.range (fun p : EllisSemigroup M X ↦ (p x, p y)) := by
  have hcont : Continuous (fun p : EllisSemigroup M X ↦ (p x, p y)) :=
    (continuous_eval x).prodMk (continuous_eval y)
  have hcpt : IsCompact (Set.range (fun p : EllisSemigroup M X ↦ (p x, p y))) :=
    isCompact_range hcont
  have horb_sub : MulAction.orbit M (x, y) ⊆
      Set.range (fun p : EllisSemigroup M X ↦ (p x, p y)) := by
    rintro _ ⟨m, rfl⟩; exact ⟨toEllisSemigroup m, rfl⟩
  refine Subset.antisymm (closure_minimal horb_sub hcpt.isClosed) ?_
  rintro _ ⟨p, rfl⟩
  have himg := image_closure_subset_closure_image hcont
    (Set.mem_image_of_mem (fun q : EllisSemigroup M X ↦ (q x, q y))
      (denseRange_toEllisSemigroup p))
  have heq : (fun q : EllisSemigroup M X ↦ (q x, q y)) ''
      Set.range (toEllisSemigroup : M → EllisSemigroup M X) = MulAction.orbit M (x, y) := by
    ext z; simp only [mem_image, mem_range, exists_exists_eq_and, toEllisSemigroup_apply,
      MulAction.mem_orbit_iff, Prod.smul_mk]
  rwa [heq] at himg

/-- Evaluating any subset $L \subseteq E(M, X)$ at $x \in X$ lands inside the orbit closure
$\overline{\mathcal{O}_M(x)}$. -/
theorem eval_image_subset_closure_orbit [CompactSpace X] [T2Space X]
    (L : Set (EllisSemigroup M X)) (x : X) :
    (fun p : EllisSemigroup M X ↦ p x) '' L ⊆ closure (MulAction.orbit M x) := by
  rw [closure_orbit_eq_range]; exact Set.image_subset_range _ L

end Basic

section MonoidOne

variable {M X : Type*} [Monoid M] [TopologicalSpace X] [MulAction M X]

/-- In a monoid action, the identity map $\mathrm{id}_X = \tau_1$ belongs to
`ellisSemigroupSet M X`. -/
theorem id_mem_ellisSemigroupSet : (id : X → X) ∈ ellisSemigroupSet M X := by
  have hid : (id : X → X) = ((1 : M) • ·) := funext fun x ↦ (one_smul M x).symm
  rw [hid]; exact smul_mem_ellisSemigroupSet (1 : M)

/-- Identity element $1 = \mathrm{id}_X$ of `EllisSemigroup M X`. -/
instance instOne : One (EllisSemigroup M X) where one := ⟨id, id_mem_ellisSemigroupSet⟩

/-- The identity element $1 \in E(M, X)$ coerces to the identity map $\mathrm{id}_X$. -/
@[simp]
theorem coe_one : ⇑(1 : EllisSemigroup M X) = id := rfl

/-- Evaluating $1 \in E(M, X)$ at $x \in X$ returns $x$. -/
theorem one_apply (x : X) : (1 : EllisSemigroup M X) x = x := rfl

/-- `toEllisSemigroup` maps $1 \in M$ to the identity element $1 \in E(M, X)$. -/
@[simp]
theorem toEllisSemigroup_one : toEllisSemigroup (1 : M) = (1 : EllisSemigroup M X) := by
  ext x; simp only [toEllisSemigroup_apply, one_smul, coe_one, id_eq]

end MonoidOne

section MonoidMul

variable {M X : Type*} [Monoid M] [TopologicalSpace X] [MulAction M X] [ContinuousConstSMul M X]

/-- Under a pointwise continuous monoid action, `ellisSemigroupSet M X` is closed under function
composition. -/
theorem comp_mem_ellisSemigroupSet {p q : X → X} (hp : p ∈ ellisSemigroupSet M X)
    (hq : q ∈ ellisSemigroupSet M X) : p ∘ q ∈ ellisSemigroupSet M X := by
  have hleft : ∀ m : M, ∀ r ∈ ellisSemigroupSet M X, (m • ·) ∘ r ∈ ellisSemigroupSet M X := by
    intro m r hr
    have hcont : Continuous (fun f : X → X ↦ (m • ·) ∘ f) :=
      continuous_pi fun x ↦ (continuous_const_smul m).comp (continuous_apply x)
    have hpre : Set.range (fun s : M ↦ (s • · : X → X)) ⊆
        (fun f : X → X ↦ (m • ·) ∘ f) ⁻¹' ellisSemigroupSet M X := by
      rintro _ ⟨s, rfl⟩
      have hcomp : ((m • ·) ∘ (s • ·) : X → X) = ((m * s) • ·) :=
        funext fun x ↦ (mul_smul m s x).symm
      change (m • ·) ∘ (s • ·) ∈ ellisSemigroupSet M X
      rw [hcomp]; exact smul_mem_ellisSemigroupSet (m * s)
    exact closure_minimal hpre (isClosed_closure.preimage hcont) hr
  have hcont_right : Continuous (fun f : X → X ↦ f ∘ q) :=
    continuous_pi fun x ↦ continuous_apply (q x)
  exact closure_minimal (by rintro _ ⟨m, rfl⟩; exact hleft m q hq)
    (isClosed_closure.preimage hcont_right) hp

/-- Composition monoid structure on `EllisSemigroup M X` given by $(p \cdot q)(x) = p(q(x))$ and
$1(x) = x$. -/
instance instMonoid : Monoid (EllisSemigroup M X) where
  mul p q := ⟨p ∘ q, comp_mem_ellisSemigroupSet p.mem_ellisSemigroupSet' q.mem_ellisSemigroupSet'⟩
  one := 1
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

/-- Pointwise evaluation of multiplication in `EllisSemigroup M X` is function composition. -/
@[simp, grind =]
theorem mul_apply (p q : EllisSemigroup M X) (x : X) : (p * q) x = p (q x) := rfl

/-- Multiplication in `EllisSemigroup M X` coerces to function composition `⇑p ∘ ⇑q`. -/
theorem coe_mul (p q : EllisSemigroup M X) : ⇑(p * q : EllisSemigroup M X) = ⇑p ∘ ⇑q := rfl

/-- `toEllisSemigroup` preserves multiplication: $\tau_{m_1 m_2} = \tau_{m_1} \cdot \tau_{m_2}$. -/
@[simp]
theorem toEllisSemigroup_mul (m₁ m₂ : M) :
    toEllisSemigroup (X := X) (m₁ * m₂) = toEllisSemigroup m₁ * toEllisSemigroup m₂ := by
  ext x; simp only [toEllisSemigroup_apply, mul_smul, mul_apply]

/-- Canonical monoid homomorphism $\iota : M \to^* E(M, X)$ sending $m \mapsto \tau_m$. -/
def toEllisSemigroupMonoidHom : M →* EllisSemigroup M X where
  toFun := toEllisSemigroup
  map_one' := toEllisSemigroup_one
  map_mul' := toEllisSemigroup_mul

/-- Evaluation of `MulAction.EllisSemigroup.toEllisSemigroupMonoidHom` at $m \in M$. -/
@[simp, grind =]
theorem toEllisSemigroupMonoidHom_apply (m : M) :
    toEllisSemigroupMonoidHom (X := X) m = toEllisSemigroup m := rfl

/-- Evaluation makes `X` a left `MulAction` of `EllisSemigroup M X`. -/
instance instMulAction : MulAction (EllisSemigroup M X) X where
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- **Right-translation continuity**: for every $q \in E(M, X)$, the right-multiplication map
$p \mapsto p \cdot q$ is continuous on `EllisSemigroup M X`. -/
@[continuity, fun_prop]
theorem continuous_mul_right (q : EllisSemigroup M X) :
    Continuous (fun p : EllisSemigroup M X ↦ p * q) :=
  isInducing_coe.continuous_iff.mpr (continuous_pi fun x ↦ continuous_eval (q x))

/-- **Orbit left-translation continuity**: for every $m \in M$, left multiplication by $\tau_m$,
$q \mapsto \tau_m \cdot q$, is continuous on `EllisSemigroup M X`. -/
@[continuity, fun_prop]
theorem continuous_toEllisSemigroup_mul (m : M) :
    Continuous (fun q : EllisSemigroup M X ↦ toEllisSemigroup m * q) :=
  isInducing_coe.continuous_iff.mpr
    (continuous_pi fun x ↦ (continuous_const_smul m).comp (continuous_eval x))

/-- Every principal left ideal $E(M, X) \cdot p$ is a left ideal of `EllisSemigroup M X`. -/
theorem principal_isLeftIdeal (p : EllisSemigroup M X) :
    Semigroup.IsLeftIdeal (EllisSemigroup M X) ((· * p) '' Set.univ) := by
  refine ⟨⟨1 * p, ⟨1, mem_univ 1, rfl⟩⟩, fun s _ h ↦ ?_⟩
  rcases h with ⟨q, -, rfl⟩; exact ⟨s * q, mem_univ _, mul_assoc s q p⟩

/-- Every minimal left ideal $L \subseteq E(M, X)$ satisfies $E(M, X) \cdot p = L$ for every
$p \in L$. -/
theorem principal_eq_of_isMinimalLeftIdeal {L : Set (EllisSemigroup M X)}
    (hL : Semigroup.IsMinimalLeftIdeal (EllisSemigroup M X) L) {p : EllisSemigroup M X}
    (hp : p ∈ L) : (· * p) '' Set.univ = L :=
  hL.eq_of_subset (by rintro _ ⟨s, -, rfl⟩; exact hL.mul_mem s hp) (principal_isLeftIdeal p)

/-- When $X$ is compact, every principal left ideal $E(M, X) \cdot p$ is compact. -/
theorem principal_isCompact [CompactSpace X] (p : EllisSemigroup M X) :
    IsCompact ((· * p) '' Set.univ) :=
  isCompact_univ.image (continuous_mul_right p)

/-- Every minimal left ideal $L \subseteq E(M, X)$ is compact. -/
theorem isCompact_of_isMinimalLeftIdeal [CompactSpace X] {L : Set (EllisSemigroup M X)}
    (hL : Semigroup.IsMinimalLeftIdeal (EllisSemigroup M X) L) : IsCompact L := by
  obtain ⟨p, hp⟩ := hL.nonempty
  rw [← principal_eq_of_isMinimalLeftIdeal hL hp]; exact principal_isCompact p

/-- **Ellis–Numakura Theorem** for subsemigroups of `EllisSemigroup M X`: in a Hausdorff space $X$,
every nonempty compact subsemigroup $S \subseteq E(M, X)$ contains an idempotent $u = u \cdot u$. -/
theorem exists_isIdempotentElem_of_isCompact_subsemigroup [T2Space X]
    {S : Set (EllisSemigroup M X)} (hSne : S.Nonempty) (hScpt : IsCompact S)
    (hSmul : ∀ p ∈ S, ∀ q ∈ S, p * q ∈ S) :
    ∃ u ∈ S, IsIdempotentElem u :=
  exists_idempotent_in_compact_subsemigroup continuous_mul_right S hSne hScpt hSmul

end MonoidMul

section MinimalLeftIdeals

variable {M X : Type*} [Monoid M] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MulAction M X] [ContinuousConstSMul M X]

/-- Every principal left ideal $E(M, X) \cdot p$ is closed in `EllisSemigroup M X`. -/
theorem principal_isClosed (p : EllisSemigroup M X) :
    IsClosed ((· * p) '' Set.univ) := (principal_isCompact p).isClosed

/-- Every closed left ideal $I \subseteq E(M, X)$ contains a minimal left ideal $L \subseteq I$ of
`EllisSemigroup M X`. -/
theorem exists_isMinimalLeftIdeal_subset_of_isClosed {I : Set (EllisSemigroup M X)}
    (hI : Semigroup.IsLeftIdeal (EllisSemigroup M X) I) (hIcl : IsClosed I) :
    ∃ L ⊆ I, Semigroup.IsMinimalLeftIdeal (EllisSemigroup M X) L := by
  let F : Set (Set (EllisSemigroup M X)) :=
    {K | K ⊆ I ∧ Semigroup.IsLeftIdeal (EllisSemigroup M X) K ∧ IsClosed K}
  have hzorn : ∀ c ⊆ F, IsChain (· ⊆ ·) c → c.Nonempty → ∃ lb ∈ F, ∀ s ∈ c, lb ⊆ s := by
    intro c hcF hchain hcne
    have : Nonempty c := hcne.to_subtype
    have hdir : Directed (· ⊇ ·) (fun s : c ↦ (s : Set (EllisSemigroup M X))) := by
      rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
      rcases hchain.total hs₁ hs₂ with h12 | h21
      · exact ⟨⟨s₁, hs₁⟩, Subset.rfl, h12⟩
      · exact ⟨⟨s₂, hs₂⟩, h21, Subset.rfl⟩
    have hne_inter : (⋂ s : c, (s : Set (EllisSemigroup M X))).Nonempty :=
      IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        (fun s : c ↦ (s : Set (EllisSemigroup M X))) hdir (fun s ↦ (hcF s.property).2.1.nonempty)
        (fun s ↦ (hcF s.property).2.2.isCompact) (fun s ↦ (hcF s.property).2.2)
    rcases hcne with ⟨s₀, hs₀⟩
    refine ⟨⋂ s ∈ c, s, ⟨(Set.biInter_subset_of_mem hs₀).trans (hcF hs₀).1,
      ⟨by rwa [Set.biInter_eq_iInter], fun r p hp ↦ ?_⟩,
      isClosed_biInter fun s hs ↦ (hcF hs).2.2⟩, fun s hs ↦ Set.biInter_subset_of_mem hs⟩
    rw [Set.mem_iInter₂] at hp ⊢; exact fun s hs ↦ (hcF hs).2.1.mul_mem r (hp s hs)
  obtain ⟨L, hLI, hLmin⟩ := zorn_superset_nonempty F hzorn I ⟨Subset.rfl, hI, hIcl⟩
  obtain ⟨_, hLideal, _⟩ := hLmin.prop
  have hprin : ∀ p ∈ L, (· * p) '' Set.univ = L := fun p hp ↦ by
    have hsub : (· * p) '' Set.univ ⊆ L := by rintro _ ⟨s, -, rfl⟩; exact hLideal.mul_mem s hp
    exact Subset.antisymm hsub
      (hLmin.le_of_le ⟨hsub.trans hLI, principal_isLeftIdeal p, principal_isClosed p⟩ hsub)
  refine ⟨L, hLI, hLideal, fun J hJL hJ ↦ Subset.antisymm hJL ?_⟩
  obtain ⟨p, hpJ⟩ := hJ.nonempty
  rw [← hprin p (hJL hpJ)]; rintro _ ⟨s, -, rfl⟩; exact hJ.mul_mem s hpJ

/-- The Ellis enveloping semigroup $E(M, X)$ of any pointwise continuous monoid action on a compact
Hausdorff space contains at least one minimal left ideal. -/
theorem exists_isMinimalLeftIdeal :
    ∃ L : Set (EllisSemigroup M X), Semigroup.IsMinimalLeftIdeal (EllisSemigroup M X) L := by
  obtain ⟨L, -, hL⟩ := exists_isMinimalLeftIdeal_subset_of_isClosed
    (Semigroup.isLeftIdeal_univ (S := EllisSemigroup M X)) isClosed_univ
  exact ⟨L, hL⟩

/-- Every minimal left ideal $L \subseteq E(M, X)$ is closed in `EllisSemigroup M X`. -/
theorem isClosed_of_isMinimalLeftIdeal {L : Set (EllisSemigroup M X)}
    (hL : Semigroup.IsMinimalLeftIdeal (EllisSemigroup M X) L) : IsClosed L :=
  (isCompact_of_isMinimalLeftIdeal hL).isClosed

/-- Every minimal left ideal $L \subseteq E(M, X)$ contains an idempotent $u \in L$ that acts as a
right identity on $L$ ($p \cdot u = p$ for all $p \in L$). -/
theorem exists_isIdempotentElem_and_right_id {L : Set (EllisSemigroup M X)}
    (hL : Semigroup.IsMinimalLeftIdeal (EllisSemigroup M X) L) :
    ∃ u ∈ L, IsIdempotentElem u ∧ ∀ p ∈ L, p * u = p := by
  obtain ⟨u, huL, huidem⟩ :=
    exists_isIdempotentElem_of_isCompact_subsemigroup hL.nonempty
      (isCompact_of_isMinimalLeftIdeal hL) (fun p _ _ hq ↦ hL.mul_mem p hq)
  refine ⟨u, huL, huidem, fun p hp ↦ ?_⟩
  rw [← principal_eq_of_isMinimalLeftIdeal hL huL] at hp
  rcases hp with ⟨q, -, rfl⟩; rw [mul_assoc, huidem.eq]

end MinimalLeftIdeals

end EllisSemigroup

/-- Top-level form of `MulAction.EllisSemigroup.closure_orbit_eq_range`. -/
theorem closure_orbit_eq_range_ellisSemigroup {M X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [SMul M X] (x : X) :
    closure (MulAction.orbit M x) = Set.range (fun p : EllisSemigroup M X ↦ p x) :=
  EllisSemigroup.closure_orbit_eq_range x

/-- Top-level form of `MulAction.EllisSemigroup.closure_orbit_prod_eq_range`. -/
theorem closure_orbit_prod_eq_range_ellisSemigroup {M X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [SMul M X] (x y : X) :
    closure (MulAction.orbit M (x, y)) =
      Set.range (fun p : EllisSemigroup M X ↦ (p x, p y)) :=
  EllisSemigroup.closure_orbit_prod_eq_range x y

end MulAction

end
