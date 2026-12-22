module

public import PaperLib.GroupTheory.GeometricGroupTheory.CayleyGraph
public import PaperLib.GroupTheory.SmallCancellation.FreeProduct
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ZMod.Defs

import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group

/-!
# Cayley Trees of Free Products of Involutions and Parity Subgroups

This module develops the group-theoretic and combinatorial structure of the free product of
order-$2$ cyclic groups $G_\alpha = *_{i \in \alpha} (\mathbb{Z}/2\mathbb{Z})$ together with
its standard involutive generating set and Cayley graph $\Gamma_\alpha$:

1. **Free product of involutions (`Group.InvolutionFreeProduct`, `Group.involutionGen`,
   `Group.involutionGenSet`)**: canonical representation on
   `Monoid.CoprodI (fun _ : α ↦ Multiplicative (ZMod 2))`, order-$2$ and self-inverse laws,
   injectivity of generators, full generation `Subgroup.closure (involutionGenSet α) = ⊤`, and
   exact single-generator left/right reduced-word step and cancellation rules.
2. **Cayley tree and metric geometry (`SimpleGraph.involutionCayleyTree`,
   `SimpleGraph.isTree_involutionCayleyTree`)**: proof that `involutionCayleyTree α` is a
   connected acyclic simple graph (a combinatorial tree) for any generator type `α`, transitive
   left-multiplication graph automorphisms `SimpleGraph.involutionCayleyMulLeftIso`, exact
   geodesic distance `dist u v = Monoid.CoprodI.wordLen (u⁻¹ * v)`, local finiteness for
   `[Finite α]`, and exact regularity `(involutionCayleyTree α).IsRegularOfDegree (Fintype.card α)`
   for `[Fintype α]`.
3. **Subset parity homomorphisms (`Group.subsetParityHom`, `Group.subsetParitySubgroup`,
   `Group.evenParitySubgroup`)**: normal subgroups defined by parity of generator occurrences over
   any subset $A \subseteq \alpha$, having index $2$ when $A$ is nonempty and index $1$ when
   $A = \emptyset$, with `evenParitySubgroup α` coinciding with words of even length and inducing
   the tree's canonical bipartition across edges.
4. **Concrete witnesses**: regularity of degree $3$, tree structure, adjacency, non-adjacency,
   index-$2$ parity subgroups, and bipartition witness on `Fin 3`, plus degree-$0$ and index-$1$
   degenerate boundary witnesses.

## Main declarations

* `Group.InvolutionFreeProduct`, `Group.involutionGen`, `Group.involutionGenSet`,
  `Group.involutionGen_sq`, `Group.involutionGen_inv`, `Group.involutionGen_ne_one`,
  `Group.involutionGen_injective`, `Group.closure_involutionGenSet`,
  `Group.wordLen_involutionGen`, `Group.toWord_involutionGen_mul`,
  `Group.wordLen_mul_involutionGen_le_iff`.
* `SimpleGraph.involutionCayleyTree`, `SimpleGraph.involutionCayleyTree_adj`,
  `SimpleGraph.involutionCayleyMulLeftIso`, `SimpleGraph.dist_involutionCayleyTree_mul_left`,
  `SimpleGraph.connected_involutionCayleyTree`, `SimpleGraph.isAcyclic_involutionCayleyTree`,
  `SimpleGraph.isTree_involutionCayleyTree`, `SimpleGraph.dist_involutionCayleyTree_eq_wordLen`,
  `SimpleGraph.instLocallyFiniteInvolutionCayleyTree`,
  `SimpleGraph.degree_involutionCayleyTree`,
  `SimpleGraph.isRegularOfDegree_involutionCayleyTree`.
* `Group.subsetParityHom`, `Group.subsetParitySubgroup`, `Group.evenParitySubgroup`,
  `Group.instNormalSubsetParitySubgroup`, `Group.subsetParityHom_eq_ofAdd_countP`,
  `Group.index_subsetParitySubgroup_of_nonempty`, `Group.index_subsetParitySubgroup_empty`,
  `Group.mem_evenParitySubgroup_iff_even_wordLen`,
  `Group.not_mem_evenParitySubgroup_mul_involutionGen_iff`,
  `Group.mul_involutionGen_mem_subsetParitySubgroup_iff`,
  `SimpleGraph.adj_involutionCayleyTree_wordLen_cases`,
  `SimpleGraph.existsUnique_adj_wordLen_lt_of_ne_one`.

## References

* M. M. Rahmatullaev, M. A. Rasulova, J. N Asqarov, *Ground states and Gibbs measures of Ising
  model with competing interactions and an external field on a Cayley tree*, arXiv:2303.03045
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

namespace Group

section FreeProductInvolutions

variable {α : Type*}

/-- Free product $*_{i \in \alpha} (\mathbb{Z}/2\mathbb{Z})$ of order-$2$ cyclic groups indexed by
$\alpha$, realized as `Monoid.CoprodI (fun _ : α ↦ Multiplicative (ZMod 2))`. -/
abbrev InvolutionFreeProduct (α : Type*) : Type _ :=
  Monoid.CoprodI (fun _ : α ↦ Multiplicative (ZMod 2))

private lemma zmod2_mul_eq_ofAdd_one_of_ne_one {g : Multiplicative (ZMod 2)} (hg : g ≠ 1) :
    g = Multiplicative.ofAdd (1 : ZMod 2) := by
  have hx : Multiplicative.toAdd g ≠ 0 := fun h0 ↦ hg (Multiplicative.toAdd.injective h0)
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (Multiplicative.toAdd g) with h0 | h1
  · exact absurd h0 hx
  · exact Multiplicative.toAdd.injective h1

private lemma ofAdd_one_zmod2_ne_one : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by
  intro h
  have : (1 : ZMod 2) = 0 := Multiplicative.ofAdd.injective h
  revert this
  decide

/-- Canonical involutive generator $a_i \in G_\alpha$ corresponding to index $i \in \alpha$. -/
def involutionGen (i : α) : InvolutionFreeProduct α :=
  Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd (1 : ZMod 2))

/-- Definitional unfolding of `Group.involutionGen`. -/
theorem involutionGen_def (i : α) :
    involutionGen i = Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd (1 : ZMod 2)) := rfl

/-- Standard symmetric generating set $\{a_i : i \in \alpha\} \subseteq G_\alpha$. -/
def involutionGenSet (α : Type*) : Set (InvolutionFreeProduct α) :=
  Set.range (involutionGen (α := α))

/-- Definitional unfolding of `Group.involutionGenSet`. -/
theorem involutionGenSet_def (α : Type*) :
    involutionGenSet α = Set.range (involutionGen (α := α)) := rfl

/-- Each generator $a_i$ has order dividing $2$: $a_i^2 = 1$. -/
@[simp, grind =] theorem involutionGen_sq (i : α) :
    involutionGen i * involutionGen i = 1 := by
  rw [involutionGen_def, ← MonoidHom.map_mul]
  have h : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
    rw [← ofAdd_add]
    decide
  rw [h, map_one]

/-- Each generator $a_i$ is self-inverse: $a_i^{-1} = a_i$. -/
@[simp, grind =] theorem involutionGen_inv (i : α) :
    (involutionGen i)⁻¹ = involutionGen i :=
  inv_eq_of_mul_eq_one_left (involutionGen_sq i)

/-- Every generator $a_i$ is non-identity. -/
@[simp] theorem involutionGen_ne_one (i : α) : involutionGen i ≠ 1 := by
  intro h
  rw [involutionGen_def, ← MonoidHom.map_one (Monoid.CoprodI.of (i := i))] at h
  exact ofAdd_one_zmod2_ne_one (Monoid.CoprodI.of_injective i h)

/-- Membership criterion for the standard generating set `Group.involutionGenSet`. -/
@[simp, grind =] theorem mem_involutionGenSet_iff {w : InvolutionFreeProduct α} :
    w ∈ involutionGenSet α ↔ ∃ i : α, involutionGen i = w := by
  rw [involutionGenSet_def, Set.mem_range]

/-- Every generator $a_i$ lies in `Group.involutionGenSet α`. -/
theorem involutionGen_mem_involutionGenSet (i : α) :
    involutionGen i ∈ involutionGenSet α :=
  mem_involutionGenSet_iff.mpr ⟨i, rfl⟩

/-- The generating set `Group.involutionGenSet α` is symmetric under group inversion. -/
@[simp, grind =] theorem involutionGenSet_inv :
    (involutionGenSet α)⁻¹ = involutionGenSet α := by
  ext w
  simp only [Set.mem_inv, mem_involutionGenSet_iff]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [← involutionGen_inv, hi, inv_inv]
  · rintro ⟨i, rfl⟩
    exact ⟨i, involutionGen_inv i⟩

/-- Canonical generator word length is $1$. -/
@[simp, grind =] theorem wordLen_involutionGen (i : α) :
    Monoid.CoprodI.wordLen (involutionGen i) = 1 := by
  rw [involutionGen_def]
  exact Monoid.CoprodI.wordLen_of_ne_one ofAdd_one_zmod2_ne_one

/-- Reduced word list of a single generator $a_i$. -/
@[simp] theorem toWord_involutionGen_toList (i : α) :
    (Monoid.CoprodI.toWord (involutionGen i)).toList =
      [⟨i, Multiplicative.ofAdd (1 : ZMod 2)⟩] :=
  Monoid.CoprodI.toWord_of_ne_one ofAdd_one_zmod2_ne_one

/-- Distinct generator indices give distinct group elements: `Group.involutionGen` is injective. -/
theorem involutionGen_injective : Function.Injective (involutionGen (α := α)) := by
  intro i j h
  have hw := congrArg (fun x : InvolutionFreeProduct α ↦ (Monoid.CoprodI.toWord x).toList) h
  simp only [toWord_involutionGen_toList, List.cons.injEq, and_true] at hw
  exact congrArg Sigma.fst hw

/-- Equality of canonical generators holds iff their indices are equal. -/
@[simp] theorem involutionGen_inj {i j : α} :
    involutionGen i = involutionGen j ↔ i = j :=
  involutionGen_injective.eq_iff

/-- Every non-identity element of a summand equals `Multiplicative.ofAdd 1`, so `involutionGenSet`
generates the entire free product. -/
theorem closure_involutionGenSet : Subgroup.closure (involutionGenSet α) = ⊤ := by
  rw [eq_top_iff]
  intro w _
  induction w using Monoid.CoprodI.induction_on with
  | one => exact Subgroup.one_mem _
  | of i m =>
    by_cases hm : m = 1
    · subst hm; simp
    · rw [zmod2_mul_eq_ofAdd_one_of_ne_one hm]
      exact Subgroup.subset_closure (involutionGen_mem_involutionGenSet i)
  | mul x y hx hy => exact Subgroup.mul_mem _ (hx trivial) (hy trivial)

private lemma toWord_involutionGen_mul_aux (i : α) (w : InvolutionFreeProduct α) :
    (∃ tail, (Monoid.CoprodI.toWord w).toList = ⟨i, Multiplicative.ofAdd 1⟩ :: tail ∧
      (Monoid.CoprodI.toWord (involutionGen i * w)).toList = tail) ∨
    ((Monoid.CoprodI.toWord w).fstIdx ≠ some i ∧
      (Monoid.CoprodI.toWord (involutionGen i * w)).toList =
        ⟨i, Multiplicative.ofAdd 1⟩ :: (Monoid.CoprodI.toWord w).toList) := by
  let wd := Monoid.CoprodI.toWord w
  have hwd : wd.prod = w := Monoid.CoprodI.prod_toWord w
  have haux :
      ∀ (wd : Monoid.CoprodI.Word (fun _ : α ↦ Multiplicative (ZMod 2)))
        (w : InvolutionFreeProduct α), wd.prod = w →
        (∃ tail, wd.toList = ⟨i, Multiplicative.ofAdd 1⟩ :: tail ∧
          (Monoid.CoprodI.toWord (involutionGen i * w)).toList = tail) ∨
        (wd.fstIdx ≠ some i ∧
          (Monoid.CoprodI.toWord (involutionGen i * w)).toList =
            ⟨i, Multiplicative.ofAdd 1⟩ :: wd.toList) := by
    intro wd
    induction wd using Monoid.CoprodI.Word.consRecOn with
    | empty =>
      intro w hwd
      right
      have hw : w = 1 := hwd.symm.trans Monoid.CoprodI.Word.prod_empty
      subst hw
      refine ⟨by simp [Monoid.CoprodI.Word.fstIdx], ?_⟩
      rw [mul_one, toWord_involutionGen_toList, Monoid.CoprodI.Word.empty_toList]
    | cons j m tail h1 h2 _ =>
      intro w hwd
      have hm : m = Multiplicative.ofAdd (1 : ZMod 2) := zmod2_mul_eq_ofAdd_one_of_ne_one h2
      have hw_eq : w = involutionGen j * tail.prod := by
        rw [← hwd, Monoid.CoprodI.Word.prod_cons, hm, involutionGen_def]
      by_cases hij : i = j
      · subst hij
        left
        refine ⟨tail.toList, ?_, ?_⟩
        · simp [Monoid.CoprodI.Word.cons_toList, hm]
        · have hprod : involutionGen i * w = tail.prod := by
            rw [hw_eq, ← mul_assoc, involutionGen_sq, one_mul]
          rw [hprod, Monoid.CoprodI.toWord_prod]
      · right
        let cur : Monoid.CoprodI.Word (fun _ : α ↦ Multiplicative (ZMod 2)) :=
          Monoid.CoprodI.Word.cons m tail h1 h2
        have hfst : cur.fstIdx ≠ some i := by
          simpa [cur, Monoid.CoprodI.Word.fstIdx_cons] using Ne.symm hij
        let ext : Monoid.CoprodI.Word (fun _ : α ↦ Multiplicative (ZMod 2)) :=
          Monoid.CoprodI.Word.cons (Multiplicative.ofAdd (1 : ZMod 2)) cur hfst
            ofAdd_one_zmod2_ne_one
        have hext_prod : ext.prod = involutionGen i * w := by
          rw [← hwd]
          simp [ext, cur, involutionGen_def]
        refine ⟨hfst, ?_⟩
        rw [← hext_prod, Monoid.CoprodI.toWord_prod]
        rfl
  exact haux wd w hwd

/-- Multiplying on the left by `involutionGen i` cancels the leading letter iff `toWord w` starts
with index `i`; otherwise it prepends `⟨i, ofAdd 1⟩` and increases word length by `1`. -/
theorem toWord_involutionGen_mul (i : α) (w : InvolutionFreeProduct α) :
    ((Monoid.CoprodI.toWord w).fstIdx = some i ∧
      (Monoid.CoprodI.toWord (involutionGen i * w)).toList = (Monoid.CoprodI.toWord w).toList.tail ∧
      Monoid.CoprodI.wordLen (involutionGen i * w) + 1 = Monoid.CoprodI.wordLen w) ∨
    ((Monoid.CoprodI.toWord w).fstIdx ≠ some i ∧
      (Monoid.CoprodI.toWord (involutionGen i * w)).toList =
        ⟨i, Multiplicative.ofAdd 1⟩ :: (Monoid.CoprodI.toWord w).toList ∧
      Monoid.CoprodI.wordLen (involutionGen i * w) = Monoid.CoprodI.wordLen w + 1) := by
  rcases toWord_involutionGen_mul_aux i w with ⟨tail, hhead, hres⟩ | ⟨hfst, hres⟩
  · left
    have hfst : (Monoid.CoprodI.toWord w).fstIdx = some i := by
      simp [Monoid.CoprodI.Word.fstIdx, hhead]
    refine ⟨hfst, by simp [hres, hhead], ?_⟩
    simp [Monoid.CoprodI.wordLen_def, hres, hhead]
  · right
    refine ⟨hfst, hres, ?_⟩
    simp [Monoid.CoprodI.wordLen_def, hres]

/-- Characterization of when right multiplication by generator $a_i$ does not increase
word length. -/
theorem wordLen_mul_involutionGen_le_iff (u : InvolutionFreeProduct α) (i : α) :
    Monoid.CoprodI.wordLen (u * involutionGen i) ≤ Monoid.CoprodI.wordLen u ↔
      (Monoid.CoprodI.toWord u⁻¹).fstIdx = some i := by
  have hinv_u : Monoid.CoprodI.wordLen u⁻¹ = Monoid.CoprodI.wordLen u :=
    Monoid.CoprodI.wordLen_inv u
  have hinv_step :
      Monoid.CoprodI.wordLen (u * involutionGen i) =
        Monoid.CoprodI.wordLen (involutionGen i * u⁻¹) := by
    rw [← Monoid.CoprodI.wordLen_inv (u * involutionGen i), mul_inv_rev, involutionGen_inv]
  rw [hinv_step, ← hinv_u]
  rcases toWord_involutionGen_mul i u⁻¹ with ⟨hfst, _, hlen⟩ | ⟨hfst, _, hlen⟩
  · simp only [hfst, iff_true]
    omega
  · simp only [hfst, iff_false, not_le]
    omega

/-- When right multiplication by `involutionGen i` does not increase word length, `(u * a_i)⁻¹` has
reduced word list equal to the tail of `(toWord u⁻¹).toList`. -/
theorem toWord_inv_mul_involutionGen_of_le {u : InvolutionFreeProduct α} {i : α}
    (hle : Monoid.CoprodI.wordLen (u * involutionGen i) ≤ Monoid.CoprodI.wordLen u) :
    (Monoid.CoprodI.toWord (u * involutionGen i)⁻¹).toList =
      (Monoid.CoprodI.toWord u⁻¹).toList.tail := by
  have hfst := (wordLen_mul_involutionGen_le_iff u i).mp hle
  rw [mul_inv_rev, involutionGen_inv]
  rcases toWord_involutionGen_mul i u⁻¹ with ⟨_, htail, _⟩ | ⟨hne, _⟩
  · exact htail
  · exact absurd hfst hne

end FreeProductInvolutions

section ParitySubgroups

variable {α : Type*}

/-- Parity homomorphism $G_\alpha \to \mathbb{Z}/2\mathbb{Z}$ summing mod-$2$ occurrences of
generators indexed by a subset $A \subseteq \alpha$. -/
noncomputable def subsetParityHom (A : Set α) :
    InvolutionFreeProduct α →* Multiplicative (ZMod 2) := by
  classical
  exact Monoid.CoprodI.lift fun i : α ↦
    if i ∈ A then MonoidHom.id (Multiplicative (ZMod 2)) else 1

/-- Definitional unfolding of `Group.subsetParityHom`. -/
theorem subsetParityHom_def (A : Set α) :
    subsetParityHom A =
      @Monoid.CoprodI.lift α (fun _ ↦ Multiplicative (ZMod 2)) _ _ _
        (fun i ↦ @ite _ (i ∈ A) (Classical.propDecidable (i ∈ A))
          (MonoidHom.id (Multiplicative (ZMod 2))) 1) := rfl

/-- Evaluation of `Group.subsetParityHom A` on a canonical generator `involutionGen i`. -/
@[simp, grind =] theorem subsetParityHom_involutionGen (A : Set α) (i : α) :
    subsetParityHom A (involutionGen i) =
      by classical exact if i ∈ A then Multiplicative.ofAdd (1 : ZMod 2) else 1 := by
  classical
  rw [subsetParityHom_def, involutionGen_def, Monoid.CoprodI.lift_of]
  split_ifs <;> rfl

/-- Exact formula for `subsetParityHom A w` in terms of the number of letters in `toWord w`
indexed by $A$. -/
theorem subsetParityHom_eq_ofAdd_countP (A : Set α) [DecidablePred (· ∈ A)]
    (w : InvolutionFreeProduct α) :
    subsetParityHom A w =
      Multiplicative.ofAdd
        (((Monoid.CoprodI.toWord w).toList.countP (fun l ↦ decide (l.1 ∈ A)) : ℕ) : ZMod 2) := by
  have haux :
      ∀ (L : List (Σ _ : α, Multiplicative (ZMod 2))),
        (∀ l ∈ L, l.2 ≠ 1) →
        subsetParityHom A
            (L.map fun l ↦ (Monoid.CoprodI.of (i := l.1) l.2 : InvolutionFreeProduct α)).prod =
          Multiplicative.ofAdd ((L.countP (fun l ↦ decide (l.1 ∈ A)) : ℕ) : ZMod 2) := by
    intro L hL
    induction L with
    | nil => simp
    | cons a t ih =>
      have ha1 : a.2 = Multiplicative.ofAdd (1 : ZMod 2) :=
        zmod2_mul_eq_ofAdd_one_of_ne_one (hL a List.mem_cons_self)
      have ha_eq :
          (Monoid.CoprodI.of (i := a.1) a.2 : InvolutionFreeProduct α) = involutionGen a.1 := by
        rw [ha1, involutionGen_def]
      simp only [List.map_cons, List.prod_cons, map_mul, ha_eq, subsetParityHom_involutionGen,
        ih fun l hl ↦ hL l (List.mem_cons_of_mem a hl), List.countP_cons]
      by_cases ha : a.1 ∈ A
      · simp only [ha, ↓reduceIte, decide_true, Nat.cast_add, Nat.cast_one, ← ofAdd_add]
        congr 1; ring
      · simp only [ha, ↓reduceIte, decide_false, Bool.false_eq_true, Nat.add_zero, one_mul]
  have hw := haux (Monoid.CoprodI.toWord w).toList (Monoid.CoprodI.toWord w).ne_one
  change subsetParityHom A (Monoid.CoprodI.toWord w).prod = _ at hw
  rwa [Monoid.CoprodI.prod_toWord] at hw

/-- Kernel subgroup $H_A = \{x \in G_\alpha : \sum_{i \in A} w_i(x) \equiv 0 \pmod 2\}$. -/
noncomputable def subsetParitySubgroup (A : Set α) : Subgroup (InvolutionFreeProduct α) :=
  (subsetParityHom A).ker

/-- Definitional unfolding of `Group.subsetParitySubgroup`. -/
theorem subsetParitySubgroup_def (A : Set α) :
    subsetParitySubgroup A = (subsetParityHom A).ker := rfl

/-- Membership characterization for `Group.subsetParitySubgroup`. -/
@[simp, grind =] theorem mem_subsetParitySubgroup_iff {A : Set α} {w : InvolutionFreeProduct α} :
    w ∈ subsetParitySubgroup A ↔ subsetParityHom A w = 1 :=
  Iff.rfl

/-- Every parity subgroup `Group.subsetParitySubgroup A` is normal in $G_\alpha$. -/
instance instNormalSubsetParitySubgroup (A : Set α) : (subsetParitySubgroup A).Normal :=
  MonoidHom.normal_ker (subsetParityHom A)

/-- For $A = \emptyset$, the parity subgroup equals the whole group `⊤`. -/
@[simp] theorem subsetParitySubgroup_empty :
    subsetParitySubgroup (∅ : Set α) = ⊤ := by
  rw [subsetParitySubgroup_def, eq_top_iff]
  intro w _
  change subsetParityHom (∅ : Set α) w = 1
  classical
  rw [subsetParityHom_eq_ofAdd_countP (∅ : Set α) w]
  have hzero :
      (Monoid.CoprodI.toWord w).toList.countP (fun l ↦ decide (l.1 ∈ (∅ : Set α))) = 0 := by
    simp
  rw [hzero]
  simp

/-- For $A = \emptyset$, `Group.subsetParitySubgroup ∅` has index $1$. -/
theorem index_subsetParitySubgroup_empty :
    (subsetParitySubgroup (∅ : Set α)).index = 1 := by
  rw [subsetParitySubgroup_empty, Subgroup.index_top]

/-- Whenever $A \subseteq \alpha$ is nonempty, `Group.subsetParityHom A` is surjective. -/
theorem subsetParityHom_surjective_of_nonempty {A : Set α} (hA : A.Nonempty) :
    Function.Surjective (subsetParityHom A) := by
  obtain ⟨a, ha⟩ := hA
  intro y
  have h1 : subsetParityHom A (involutionGen a) = Multiplicative.ofAdd (1 : ZMod 2) := by
    classical simp [ha]
  by_cases hy : y = 1
  · subst hy; exact ⟨1, map_one _⟩
  · exact ⟨involutionGen a, h1.trans (zmod2_mul_eq_ofAdd_one_of_ne_one hy).symm⟩

/-- Whenever $A \subseteq \alpha$ is nonempty, `Group.subsetParitySubgroup A` is a normal subgroup
of index $2$. -/
theorem index_subsetParitySubgroup_of_nonempty {A : Set α} (hA : A.Nonempty) :
    (subsetParitySubgroup A).index = 2 := by
  rw [subsetParitySubgroup_def, Subgroup.index_eq_card]
  have e := QuotientGroup.quotientKerEquivOfSurjective (subsetParityHom A)
    (subsetParityHom_surjective_of_nonempty hA)
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_congr Multiplicative.toAdd, ZMod.card]

/-- Even-length parity subgroup $G_\alpha^{(2)} = \{x \in G_\alpha : |x| \text{ is even}\}$,
defined as `Group.subsetParitySubgroup Set.univ`. -/
noncomputable abbrev evenParitySubgroup (α : Type*) : Subgroup (InvolutionFreeProduct α) :=
  subsetParitySubgroup Set.univ

private lemma zmod2_natCast_eq_zero_iff (n : ℕ) : (n : ZMod 2) = 0 ↔ Even n := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · constructor
    · intro _; exact ⟨k, rfl⟩
    · intro _
      have h2 : (2 : ZMod 2) = 0 := by decide
      push_cast; rw [← two_mul, h2, zero_mul]
  · constructor
    · intro h
      have h2 : (2 : ZMod 2) = 0 := by decide
      push_cast at h
      rw [h2, zero_mul, zero_add] at h
      exact absurd h (by decide)
    · intro h
      exact absurd h (by simp)

/-- An element $w \in G_\alpha$ lies in `Group.evenParitySubgroup α` iff `wordLen w` is even. -/
theorem mem_evenParitySubgroup_iff_even_wordLen {w : InvolutionFreeProduct α} :
    w ∈ evenParitySubgroup α ↔ Even (Monoid.CoprodI.wordLen w) := by
  classical
  rw [mem_subsetParitySubgroup_iff, subsetParityHom_eq_ofAdd_countP Set.univ w]
  have hcnt :
      (Monoid.CoprodI.toWord w).toList.countP (fun l ↦ decide (l.1 ∈ (Set.univ : Set α))) =
        Monoid.CoprodI.wordLen w := by
    rw [Monoid.CoprodI.wordLen_def]
    exact List.countP_eq_length.mpr fun _ _ ↦ by simp
  rw [hcnt, ← ofAdd_zero]
  constructor
  · intro h
    exact (zmod2_natCast_eq_zero_iff _).mp (Multiplicative.ofAdd.injective h)
  · intro h
    rw [(zmod2_natCast_eq_zero_iff _).mpr h]

/-- Right multiplication by any canonical generator $a_i$ flips membership in
`Group.evenParitySubgroup α`. -/
theorem not_mem_evenParitySubgroup_mul_involutionGen_iff (u : InvolutionFreeProduct α) (i : α) :
    u * involutionGen i ∈ evenParitySubgroup α ↔ u ∉ evenParitySubgroup α := by
  simp only [mem_subsetParitySubgroup_iff, map_mul, subsetParityHom_involutionGen,
    Set.mem_univ, ↓reduceIte]
  constructor
  · intro h h1
    rw [h1, one_mul] at h
    exact ofAdd_one_zmod2_ne_one h
  · intro h
    rw [zmod2_mul_eq_ofAdd_one_of_ne_one h, ← ofAdd_add]
    have h2 : (1 + 1 : ZMod 2) = 0 := by decide
    rw [h2, ofAdd_zero]

/-- Right multiplication by $a_i$ switches membership in `Group.subsetParitySubgroup A` iff
$i \in A$. -/
theorem mul_involutionGen_mem_subsetParitySubgroup_iff (A : Set α)
    (u : InvolutionFreeProduct α) (i : α) :
    u * involutionGen i ∈ subsetParitySubgroup A ↔
      (i ∈ A ↔ u ∉ subsetParitySubgroup A) := by
  classical
  simp only [mem_subsetParitySubgroup_iff, map_mul, subsetParityHom_involutionGen]
  by_cases hi : i ∈ A
  · simp only [hi, ↓reduceIte, true_iff]
    constructor
    · intro h h1
      rw [h1, one_mul] at h
      exact ofAdd_one_zmod2_ne_one h
    · intro h
      rw [zmod2_mul_eq_ofAdd_one_of_ne_one h, ← ofAdd_add]
      have h2 : (1 + 1 : ZMod 2) = 0 := by decide
      rw [h2, ofAdd_zero]
  · simp only [hi, ↓reduceIte, mul_one, false_iff, not_not]

end ParitySubgroups

end Group

namespace SimpleGraph

section CayleyTree

variable {α : Type*}

/-- The Cayley graph `SimpleGraph.mulCayley (Group.involutionGenSet α)` of the free product of
order-$2$ cyclic groups indexed by $\alpha$. -/
def involutionCayleyTree (α : Type*) : SimpleGraph (Group.InvolutionFreeProduct α) :=
  mulCayley (Group.involutionGenSet α)

/-- Definitional unfolding of `SimpleGraph.involutionCayleyTree`. -/
theorem involutionCayleyTree_def (α : Type*) :
    involutionCayleyTree α = mulCayley (Group.involutionGenSet α) := rfl

/-- Adjacency characterization in `SimpleGraph.involutionCayleyTree α`: $u \sim v$ iff
$v = u a_i$ for some generator $a_i$. -/
@[simp, grind =] theorem involutionCayleyTree_adj {u v : Group.InvolutionFreeProduct α} :
    (involutionCayleyTree α).Adj u v ↔ ∃ i : α, v = u * Group.involutionGen i := by
  rw [involutionCayleyTree_def, mulCayley_adj]
  constructor
  · rintro ⟨_, ⟨i, hi⟩ | ⟨i, hi⟩⟩
    · exact ⟨i, by rw [hi, mul_inv_cancel_left]⟩
    · refine ⟨i, ?_⟩
      have hvu : u = v * Group.involutionGen i := by rw [hi, mul_inv_cancel_left]
      rw [hvu, mul_assoc, Group.involutionGen_sq, mul_one]
  · rintro ⟨i, rfl⟩
    refine ⟨?_, Or.inl ⟨i, by simp⟩⟩
    intro h
    exact Group.involutionGen_ne_one i (mul_eq_left.mp h.symm)

/-- Every right generator step $u \mapsto u a_i$ is an edge of `involutionCayleyTree α`. -/
theorem involutionCayleyTree_adj_mul_involutionGen (u : Group.InvolutionFreeProduct α) (i : α) :
    (involutionCayleyTree α).Adj u (u * Group.involutionGen i) :=
  involutionCayleyTree_adj.mpr ⟨i, rfl⟩

/-- Left multiplication $x \mapsto \gamma x$ as a graph automorphism of `involutionCayleyTree α`. -/
def involutionCayleyMulLeftIso (γ : Group.InvolutionFreeProduct α) :
    involutionCayleyTree α ≃g involutionCayleyTree α where
  toEquiv := Equiv.mulLeft γ
  map_rel_iff' {u v} := by
    change (involutionCayleyTree α).Adj (γ * u) (γ * v) ↔ (involutionCayleyTree α).Adj u v
    simp only [involutionCayleyTree_adj, mul_assoc]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, mul_left_cancel hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, by rw [hi]⟩

/-- Forward evaluation of `SimpleGraph.involutionCayleyMulLeftIso`. -/
@[simp, grind =] lemma involutionCayleyMulLeftIso_apply (γ x : Group.InvolutionFreeProduct α) :
    involutionCayleyMulLeftIso γ x = γ * x := rfl

/-- Inverse evaluation of `SimpleGraph.involutionCayleyMulLeftIso`. -/
@[simp, grind =] lemma involutionCayleyMulLeftIso_symm_apply (γ x : Group.InvolutionFreeProduct α) :
    (involutionCayleyMulLeftIso γ).symm x = γ⁻¹ * x := rfl

/-- Left multiplication preserves shortest-path distances in
`SimpleGraph.involutionCayleyTree α`. -/
@[simp, grind =] theorem dist_involutionCayleyTree_mul_left
    (γ u v : Group.InvolutionFreeProduct α) :
    (involutionCayleyTree α).dist (γ * u) (γ * v) = (involutionCayleyTree α).dist u v :=
  (involutionCayleyMulLeftIso γ).dist_eq u v

private lemma exists_walk_involutionCayleyTree_of_list
    (L : List (Σ _ : α, Multiplicative (ZMod 2))) (u : Group.InvolutionFreeProduct α) :
    (∀ l ∈ L, l.2 ≠ 1) →
      ∃ p : (involutionCayleyTree α).Walk u
          (u * (L.map fun l ↦
            (Monoid.CoprodI.of (i := l.1) l.2 : Group.InvolutionFreeProduct α)).prod),
        p.length = L.length := by
  intro hL
  induction L generalizing u with
  | nil =>
    have hnil :
        u * (([] : List (Σ _ : α, Multiplicative (ZMod 2))).map fun l ↦
          (Monoid.CoprodI.of (i := l.1) l.2 : Group.InvolutionFreeProduct α)).prod = u := by
      simp
    rw [hnil]
    exact ⟨Walk.nil, rfl⟩
  | cons a t ih =>
    have ha_ne := hL a List.mem_cons_self
    have ha_add : Multiplicative.toAdd a.2 ≠ 0 :=
      fun h0 ↦ ha_ne (Multiplicative.toAdd.injective h0)
    have ha : a.2 = Multiplicative.ofAdd (1 : ZMod 2) := by
      rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (Multiplicative.toAdd a.2) with h0 | h1
      · exact absurd h0 ha_add
      · exact Multiplicative.toAdd.injective h1
    have hadj : (involutionCayleyTree α).Adj u (u * Group.involutionGen a.1) :=
      involutionCayleyTree_adj_mul_involutionGen u a.1
    obtain ⟨q, hqlen⟩ := ih (u * Group.involutionGen a.1) fun l hl ↦
      hL l (List.mem_cons_of_mem a hl)
    have hprod :
        u * ((a :: t).map fun l ↦
            (Monoid.CoprodI.of (i := l.1) l.2 : Group.InvolutionFreeProduct α)).prod =
          u * Group.involutionGen a.1 * (t.map fun l ↦
            (Monoid.CoprodI.of (i := l.1) l.2 : Group.InvolutionFreeProduct α)).prod := by
      simp only [List.map_cons, List.prod_cons, ← mul_assoc, ha, Group.involutionGen_def]
    rw [hprod]
    exact ⟨Walk.cons hadj q, by simp [Walk.length_cons, hqlen]⟩

/-- Any vertex `w` in `involutionCayleyTree α` is joined to `1` by a walk of length
`wordLen w`. -/
theorem exists_walk_involutionCayleyTree_one_len (w : Group.InvolutionFreeProduct α) :
    ∃ p : (involutionCayleyTree α).Walk 1 w, p.length = Monoid.CoprodI.wordLen w := by
  obtain ⟨p, hp⟩ := exists_walk_involutionCayleyTree_of_list (Monoid.CoprodI.toWord w).toList 1
    (Monoid.CoprodI.toWord w).ne_one
  have heq :
      1 * ((Monoid.CoprodI.toWord w).toList.map fun l ↦
        (Monoid.CoprodI.of (i := l.1) l.2 : Group.InvolutionFreeProduct α)).prod = w := by
    change 1 * (Monoid.CoprodI.toWord w).prod = w
    simp
  exact ⟨p.copy rfl heq, by simpa [Monoid.CoprodI.wordLen_def] using hp⟩

/-- The Cayley graph `SimpleGraph.involutionCayleyTree α` is connected for any generator type
`α`. -/
theorem connected_involutionCayleyTree (α : Type*) : (involutionCayleyTree α).Connected := by
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨pu, _⟩ := exists_walk_involutionCayleyTree_one_len u
  obtain ⟨pv, _⟩ := exists_walk_involutionCayleyTree_one_len v
  exact ⟨pu.reverse.append pv⟩

private lemma exists_two_distinct_neighbors_in_cycle {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) :
    ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ G.Adj u v₁ ∧ G.Adj u v₂ ∧ v₁ ∈ c.support ∧ v₂ ∈ c.support := by
  cases c with
  | nil => exact absurd Walk.Nil.nil hc.not_nil
  | @cons _ v₁ _ hadj₁ p =>
    have hp_ne : ¬ p.Nil := by
      have hlen : 3 ≤ (Walk.cons hadj₁ p).length := hc.three_le_length
      intro hnil
      have h0 : p.length = 0 := Walk.length_eq_zero_iff.mpr hnil
      rw [Walk.length_cons, h0] at hlen
      omega
    have hprev_ne : ¬ p.reverse.Nil := by simpa using hp_ne
    cases hrev : p.reverse with
    | nil => exact absurd (hrev ▸ Walk.Nil.nil) hprev_ne
    | @cons _ v₂ _ hadj₂ q =>
      have hv₁_mem : v₁ ∈ (Walk.cons hadj₁ p).support :=
        List.mem_cons_of_mem u p.start_mem_support
      have hv₂_mem : v₂ ∈ (Walk.cons hadj₁ p).support := by
        have hmem_rev : v₂ ∈ p.reverse.support := by
          rw [hrev]
          exact List.mem_cons_of_mem u q.start_mem_support
        rw [Walk.support_reverse, List.mem_reverse] at hmem_rev
        exact List.mem_cons_of_mem u hmem_rev
      have hne : v₁ ≠ v₂ := by
        rintro rfl
        have hnodup : (Walk.cons hadj₁ p).edges.Nodup := hc.edges_nodup
        rw [Walk.edges_cons, List.nodup_cons] at hnodup
        have hedge_rev : s(u, v₁) ∈ p.reverse.edges := by
          rw [hrev, Walk.edges_cons]
          exact List.mem_cons_self
        rw [Walk.edges_reverse, List.mem_reverse] at hedge_rev
        exact hnodup.1 hedge_rev
      exact ⟨v₁, v₂, hne, hadj₁, hadj₂, hv₁_mem, hv₂_mem⟩

private lemma eq_of_adj_of_wordLen_le {u v₁ v₂ : Group.InvolutionFreeProduct α}
    (h₁ : (involutionCayleyTree α).Adj u v₁) (h₂ : (involutionCayleyTree α).Adj u v₂)
    (hlen₁ : Monoid.CoprodI.wordLen v₁ ≤ Monoid.CoprodI.wordLen u)
    (hlen₂ : Monoid.CoprodI.wordLen v₂ ≤ Monoid.CoprodI.wordLen u) :
    v₁ = v₂ := by
  obtain ⟨i₁, rfl⟩ := involutionCayleyTree_adj.mp h₁
  obtain ⟨i₂, rfl⟩ := involutionCayleyTree_adj.mp h₂
  have hw₁ := Group.toWord_inv_mul_involutionGen_of_le hlen₁
  have hw₂ := Group.toWord_inv_mul_involutionGen_of_le hlen₂
  have hword :
      Monoid.CoprodI.toWord (u * Group.involutionGen i₁)⁻¹ =
        Monoid.CoprodI.toWord (u * Group.involutionGen i₂)⁻¹ :=
    Monoid.CoprodI.Word.ext (hw₁.trans hw₂.symm)
  exact inv_injective (Monoid.CoprodI.toWord_injective hword)

/-- The Cayley graph `SimpleGraph.involutionCayleyTree α` is acyclic for any generator type `α`.
-/
theorem isAcyclic_involutionCayleyTree (α : Type*) : (involutionCayleyTree α).IsAcyclic := by
  classical
  intro v c hc
  have hne : c.support.toFinset.Nonempty :=
    ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
  obtain ⟨u, hu_fin, hmax⟩ :=
    Finset.exists_max_image c.support.toFinset Monoid.CoprodI.wordLen hne
  have hu : u ∈ c.support := List.mem_toFinset.mp hu_fin
  obtain ⟨v₁, v₂, hne12, hadj₁, hadj₂, hv₁_mem, hv₂_mem⟩ :=
    exists_two_distinct_neighbors_in_cycle (hc.rotate hu)
  rw [Walk.mem_support_rotate_iff] at hv₁_mem hv₂_mem
  have hlen₁ : Monoid.CoprodI.wordLen v₁ ≤ Monoid.CoprodI.wordLen u :=
    hmax v₁ (List.mem_toFinset.mpr hv₁_mem)
  have hlen₂ : Monoid.CoprodI.wordLen v₂ ≤ Monoid.CoprodI.wordLen u :=
    hmax v₂ (List.mem_toFinset.mpr hv₂_mem)
  exact hne12 (eq_of_adj_of_wordLen_le hadj₁ hadj₂ hlen₁ hlen₂)

/-- The Cayley graph `SimpleGraph.involutionCayleyTree α` is a combinatorial tree for any
generator type `α`. -/
theorem isTree_involutionCayleyTree (α : Type*) : (involutionCayleyTree α).IsTree where
  connected := connected_involutionCayleyTree α
  isAcyclic := isAcyclic_involutionCayleyTree α

private lemma wordLen_le_walk_length {u v : Group.InvolutionFreeProduct α}
    (p : (involutionCayleyTree α).Walk u v) :
    Monoid.CoprodI.wordLen (u⁻¹ * v) ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c hadj q ih =>
    obtain ⟨i, rfl⟩ := involutionCayleyTree_adj.mp hadj
    have hmul :
        a⁻¹ * c = Group.involutionGen i * ((a * Group.involutionGen i)⁻¹ * c) := by
      group
    rw [hmul, Walk.length_cons]
    have hle := Monoid.CoprodI.wordLen_mul_le (Group.involutionGen i)
      ((a * Group.involutionGen i)⁻¹ * c)
    rw [Group.wordLen_involutionGen] at hle
    omega

/-- Exact shortest-path distance in `SimpleGraph.involutionCayleyTree α` equals word length
`wordLen (u⁻¹ * v)`. -/
theorem dist_involutionCayleyTree_eq_wordLen (u v : Group.InvolutionFreeProduct α) :
    (involutionCayleyTree α).dist u v = Monoid.CoprodI.wordLen (u⁻¹ * v) := by
  apply le_antisymm
  · rw [← dist_involutionCayleyTree_mul_left u⁻¹ u v, inv_mul_cancel]
    obtain ⟨p, hp⟩ := exists_walk_involutionCayleyTree_one_len (u⁻¹ * v)
    exact (dist_le p).trans_eq hp
  · obtain ⟨p, hp⟩ := (connected_involutionCayleyTree α).exists_walk_length_eq_dist u v
    rw [← hp]
    exact wordLen_le_walk_length p

/-- The neighbor set of a vertex $u$ in `SimpleGraph.involutionCayleyTree α` is the image of
$i \mapsto u a_i$. -/
theorem neighborSet_involutionCayleyTree (u : Group.InvolutionFreeProduct α) :
    (involutionCayleyTree α).neighborSet u = Set.range fun i : α ↦ u * Group.involutionGen i := by
  ext v
  simp only [mem_neighborSet, involutionCayleyTree_adj, Set.mem_range]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩⟩

/-- When the generator index type `α` is finite, `SimpleGraph.involutionCayleyTree α` is locally
finite. -/
noncomputable instance instLocallyFiniteInvolutionCayleyTree [Finite α] :
    (involutionCayleyTree α).LocallyFinite := by
  classical
  intro u
  rw [neighborSet_involutionCayleyTree]
  exact (Set.finite_range _).fintype

/-- When `α` is finite, every vertex $u$ in `SimpleGraph.involutionCayleyTree α` has degree equal
to `Fintype.card α`. -/
theorem degree_involutionCayleyTree [Fintype α] (u : Group.InvolutionFreeProduct α) :
    (involutionCayleyTree α).degree u = Fintype.card α := by
  classical
  rw [← card_neighborFinset_eq_degree]
  have hfin :
      (involutionCayleyTree α).neighborFinset u =
        Finset.univ.image (fun i : α ↦ u * Group.involutionGen i) := by
    ext v
    simp [mem_neighborFinset, involutionCayleyTree_adj, eq_comm]
  have hinj : Function.Injective fun i : α ↦ u * Group.involutionGen i :=
    (mul_right_injective u).comp Group.involutionGen_injective
  rw [hfin, Finset.card_image_of_injective _ hinj, Finset.card_univ]

/-- When `α` is finite, `SimpleGraph.involutionCayleyTree α` is regular of degree
`Fintype.card α`. -/
theorem isRegularOfDegree_involutionCayleyTree [Fintype α] :
    (involutionCayleyTree α).IsRegularOfDegree (Fintype.card α) :=
  degree_involutionCayleyTree

/-- Along any edge $u \sim v$ of `SimpleGraph.involutionCayleyTree α`, either word length
increases by $1$ or $u \ne 1$ and word length decreases by $1$. -/
theorem adj_involutionCayleyTree_wordLen_cases {u v : Group.InvolutionFreeProduct α}
    (hadj : (involutionCayleyTree α).Adj u v) :
    Monoid.CoprodI.wordLen v = Monoid.CoprodI.wordLen u + 1 ∨
      Monoid.CoprodI.wordLen v + 1 = Monoid.CoprodI.wordLen u := by
  obtain ⟨i, rfl⟩ := involutionCayleyTree_adj.mp hadj
  have hinv_step :
      Monoid.CoprodI.wordLen (u * Group.involutionGen i) =
        Monoid.CoprodI.wordLen (Group.involutionGen i * u⁻¹) := by
    rw [← Monoid.CoprodI.wordLen_inv (u * Group.involutionGen i), mul_inv_rev,
      Group.involutionGen_inv]
  rw [hinv_step, ← Monoid.CoprodI.wordLen_inv u]
  rcases Group.toWord_involutionGen_mul i u⁻¹ with ⟨_, _, hlen⟩ | ⟨_, _, hlen⟩
  · exact Or.inr hlen
  · exact Or.inl hlen

/-- Every non-identity vertex $u \ne 1$ in `SimpleGraph.involutionCayleyTree α` has a unique
neighbor $v$ closer to the root $1$, and this predecessor satisfies $|v| + 1 = |u|$. -/
theorem existsUnique_adj_wordLen_lt_of_ne_one {u : Group.InvolutionFreeProduct α} (hu : u ≠ 1) :
    ∃! v : Group.InvolutionFreeProduct α,
      (involutionCayleyTree α).Adj u v ∧
        Monoid.CoprodI.wordLen v < Monoid.CoprodI.wordLen u := by
  have hinv_ne : u⁻¹ ≠ 1 := inv_ne_one.mpr hu
  have hnonempty : (Monoid.CoprodI.toWord u⁻¹).toList ≠ [] := by
    intro hempty
    have hword : Monoid.CoprodI.toWord u⁻¹ = Monoid.CoprodI.Word.empty :=
      Monoid.CoprodI.Word.ext (hempty.trans Monoid.CoprodI.Word.empty_toList.symm)
    have hprod := congrArg Monoid.CoprodI.Word.prod hword
    rw [Monoid.CoprodI.prod_toWord, Monoid.CoprodI.Word.prod_empty] at hprod
    exact hinv_ne hprod
  cases hlist : (Monoid.CoprodI.toWord u⁻¹).toList with
  | nil => exact absurd hlist hnonempty
  | cons a tail =>
    have hfst : (Monoid.CoprodI.toWord u⁻¹).fstIdx = some a.1 := by
      rw [Monoid.CoprodI.Word.fstIdx, hlist]
      rfl
    have hinv_step :
        Monoid.CoprodI.wordLen (u * Group.involutionGen a.1) =
          Monoid.CoprodI.wordLen (Group.involutionGen a.1 * u⁻¹) := by
      rw [← Monoid.CoprodI.wordLen_inv (u * Group.involutionGen a.1), mul_inv_rev,
        Group.involutionGen_inv]
    have hlt : Monoid.CoprodI.wordLen (u * Group.involutionGen a.1) <
        Monoid.CoprodI.wordLen u := by
      rw [hinv_step, ← Monoid.CoprodI.wordLen_inv u]
      rcases Group.toWord_involutionGen_mul a.1 u⁻¹ with ⟨_, _, hlen⟩ | ⟨hne, _⟩
      · omega
      · exact absurd hfst hne
    refine ⟨u * Group.involutionGen a.1,
      ⟨involutionCayleyTree_adj_mul_involutionGen u a.1, hlt⟩, ?_⟩
    intro v ⟨hadj, hvlt⟩
    obtain ⟨j, rfl⟩ := involutionCayleyTree_adj.mp hadj
    have hle : Monoid.CoprodI.wordLen (u * Group.involutionGen j) ≤ Monoid.CoprodI.wordLen u :=
      hvlt.le
    have hfst_j := (Group.wordLen_mul_involutionGen_le_iff u j).mp hle
    have hij : j = a.1 := Option.some.inj (hfst_j.symm.trans hfst)
    rw [hij]

end CayleyTree

section Witnesses

/-- Positive witness: the order-$2$ Cayley tree `involutionCayleyTree (Fin 3)` is a tree,
regular of degree $3$, and `Group.involutionGen 0` is adjacent to $1$. -/
theorem exists_involutionCayleyTree_fin3_witness :
    (involutionCayleyTree (Fin 3)).IsTree ∧
      (involutionCayleyTree (Fin 3)).IsRegularOfDegree 3 ∧
      (involutionCayleyTree (Fin 3)).Adj 1 (Group.involutionGen (0 : Fin 3)) ∧
      (Group.subsetParitySubgroup ({(0 : Fin 3)} : Set (Fin 3))).index = 2 := by
  refine ⟨isTree_involutionCayleyTree (Fin 3), ?_, ?_, ?_⟩
  · simpa using isRegularOfDegree_involutionCayleyTree (α := Fin 3)
  · simp [involutionCayleyTree_adj]
  · exact Group.index_subsetParitySubgroup_of_nonempty ⟨0, rfl⟩

/-- Boundary and negative witnesses: for `α = Empty`, the tree is $0$-regular; on `Fin 3`,
`1` and `a_0 a_1` are non-adjacent, `a_0` lies outside `Group.evenParitySubgroup (Fin 3)`, and
`Group.subsetParitySubgroup ∅` has index $1 \ne 2$. -/
theorem exists_involutionCayleyTree_negative_and_boundary_witness :
    (involutionCayleyTree Empty).IsRegularOfDegree 0 ∧
      ¬ (involutionCayleyTree (Fin 3)).Adj 1
        (Group.involutionGen (0 : Fin 3) * Group.involutionGen (1 : Fin 3)) ∧
      Group.involutionGen (0 : Fin 3) ∉ Group.evenParitySubgroup (Fin 3) ∧
      (Group.subsetParitySubgroup (∅ : Set (Fin 3))).index = 1 := by
  refine ⟨isRegularOfDegree_involutionCayleyTree (α := Empty), ?_, ?_,
    Group.index_subsetParitySubgroup_empty⟩
  · rw [involutionCayleyTree_adj]
    rintro ⟨i, hi⟩
    have hlen := congrArg Monoid.CoprodI.wordLen hi
    rw [one_mul, Group.wordLen_involutionGen] at hlen
    rcases Group.toWord_involutionGen_mul (0 : Fin 3) (Group.involutionGen (1 : Fin 3)) with
      ⟨hfst, _⟩ | ⟨_, _, h2⟩
    · simp only [Group.toWord_involutionGen_toList, Monoid.CoprodI.Word.fstIdx,
        List.head?_cons, Option.map_some, Option.some.injEq] at hfst
      exact absurd hfst (by decide)
    · rw [Group.wordLen_involutionGen] at h2
      omega
  · intro h0
    have hnot1 : (1 : Group.InvolutionFreeProduct (Fin 3)) ∉ Group.evenParitySubgroup (Fin 3) :=
      (Group.not_mem_evenParitySubgroup_mul_involutionGen_iff 1 (0 : Fin 3)).mp (by rwa [one_mul])
    exact hnot1 (Subgroup.one_mem _)

end Witnesses

end SimpleGraph
