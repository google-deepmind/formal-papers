module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Finite-Dimensional Geometry and Hilbert-Cone Projection for Isotonic Regression

General finite-dimensional order-cone geometry and weighted $L^2$ Hilbert-space projection
foundations for antitonic and isotonic least-squares regression over an arbitrary index map
$x : \iota \to X$.

## Main declarations

- `ProbabilityTheory.antitoneCone`, `ProbabilityTheory.isotoneCone`: closed convex cones of
  order-reversing and order-preserving functions $\iota \to \mathbb{R}$ induced by
  $x : \iota \to X$, with order-duality, algebraic and lattice closure, and reflexive-transitive
  invariance.
- `ProbabilityTheory.IsInducedUpperSet`, `ProbabilityTheory.IsInducedLowerSet`,
  `ProbabilityTheory.inducedUpperSets`, `ProbabilityTheory.inducedLowerSets`: finite upper and
  lower subsets of $\iota$ induced by $x$, closed under lattice operations and complementation.
- `ProbabilityTheory.levelFinset`, `ProbabilityTheory.leFinset`, `ProbabilityTheory.ltFinset`,
  `ProbabilityTheory.geFinset`, `ProbabilityTheory.gtFinset`: level and sublevel/superlevel
  finite sets of $f : \iota \to \mathbb{R}$, fiberwise sum decomposition, and upper/lower set
  characterizations of `antitoneCone`.
- `ProbabilityTheory.setWeight`, `ProbabilityTheory.weightedMean`,
  `ProbabilityTheory.weightedSqLoss`: subset weights, weighted sample means, and weighted squared
  error loss with disjoint-union and quadratic expansion identities.
- `ProbabilityTheory.antitoneLSE`, `ProbabilityTheory.isotoneLSE`: weighted antitonic and isotonic
  least-squares estimators constructed via Hilbert-space projection in $L^2(w)$, together with
  uniqueness, variational inequalities, weighted-sum preservation, affine/scale equivariance,
  extremal bounds, firm $L^2(w)$ non-expansiveness, duality, and explicit `Fin 2` witnesses.

## References

* Alexander Henzi, Alexandre Moesching, Lutz Duembgen, *Accelerating the pool-adjacent-violators
  algorithm for isotonic distributional regression*, arXiv:2006.05527 (2020) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

/-! ### Antitonic and isotonic cones -/

section Cones
variable {ι X : Type*} [LE X]

/-- The antitonic (order-reversing) cone `{f : ι → ℝ | ∀ i j, x i ≤ x j → f j ≤ f i}`. -/
def antitoneCone (x : ι → X) : Set (ι → ℝ) := {f | ∀ ⦃i j : ι⦄, x i ≤ x j → f j ≤ f i}

theorem antitoneCone_def (x : ι → X) :
    antitoneCone x = {f | ∀ ⦃i j : ι⦄, x i ≤ x j → f j ≤ f i} := rfl

@[simp, grind =] theorem mem_antitoneCone_iff {x : ι → X} {f : ι → ℝ} :
    f ∈ antitoneCone x ↔ ∀ ⦃i j : ι⦄, x i ≤ x j → f j ≤ f i := Iff.rfl

/-- The isotonic (order-preserving) cone `{f : ι → ℝ | ∀ i j, x i ≤ x j → f i ≤ f j}`. -/
def isotoneCone (x : ι → X) : Set (ι → ℝ) := {f | ∀ ⦃i j : ι⦄, x i ≤ x j → f i ≤ f j}

theorem isotoneCone_def (x : ι → X) :
    isotoneCone x = {f | ∀ ⦃i j : ι⦄, x i ≤ x j → f i ≤ f j} := rfl

@[simp, grind =] theorem mem_isotoneCone_iff {x : ι → X} {f : ι → ℝ} :
    f ∈ isotoneCone x ↔ ∀ ⦃i j : ι⦄, x i ≤ x j → f i ≤ f j := Iff.rfl

/-- Order-duality identity `isotoneCone x = antitoneCone (OrderDual.toDual ∘ x)`. -/
theorem isotoneCone_eq_antitoneCone_toDual (x : ι → X) :
    isotoneCone x = antitoneCone (OrderDual.toDual ∘ x) := by
  ext f; simp only [mem_isotoneCone_iff, mem_antitoneCone_iff, Function.comp_apply,
    OrderDual.toDual_le_toDual]
  exact ⟨fun h _ _ hij ↦ h hij, fun h _ _ hij ↦ h hij⟩

/-- Order-duality identity `antitoneCone x = isotoneCone (OrderDual.toDual ∘ x)`. -/
theorem antitoneCone_eq_isotoneCone_toDual (x : ι → X) :
    antitoneCone x = isotoneCone (OrderDual.toDual ∘ x) := by
  ext f; simp only [mem_antitoneCone_iff, mem_isotoneCone_iff, Function.comp_apply,
    OrderDual.toDual_le_toDual]
  exact ⟨fun h _ _ hij ↦ h hij, fun h _ _ hij ↦ h hij⟩

/-- Sign-reversal duality: `-f ∈ isotoneCone x ↔ f ∈ antitoneCone x`. -/
@[grind =] theorem neg_mem_isotoneCone_iff {x : ι → X} {f : ι → ℝ} :
    -f ∈ isotoneCone x ↔ f ∈ antitoneCone x := by
  simp only [mem_isotoneCone_iff, mem_antitoneCone_iff, Pi.neg_apply, neg_le_neg_iff]

/-- Sign-reversal duality: `-f ∈ antitoneCone x ↔ f ∈ isotoneCone x`. -/
@[grind =] theorem neg_mem_antitoneCone_iff {x : ι → X} {f : ι → ℝ} :
    -f ∈ antitoneCone x ↔ f ∈ isotoneCone x := by
  simp only [mem_antitoneCone_iff, mem_isotoneCone_iff, Pi.neg_apply, neg_le_neg_iff]

/-- Every constant function belongs to `antitoneCone x`. -/
theorem const_mem_antitoneCone (x : ι → X) (c : ℝ) : (fun _ ↦ c) ∈ antitoneCone x :=
  fun _ _ _ ↦ le_rfl

/-- The zero function belongs to `antitoneCone x`. -/
theorem zero_mem_antitoneCone (x : ι → X) : (0 : ι → ℝ) ∈ antitoneCone x :=
  const_mem_antitoneCone x 0

/-- The antitonic cone `antitoneCone x` is nonempty. -/
theorem antitoneCone_nonempty (x : ι → X) : (antitoneCone x).Nonempty :=
  ⟨0, zero_mem_antitoneCone x⟩

/-- Pointwise addition preserves membership in `antitoneCone x`. -/
theorem add_mem_antitoneCone {x : ι → X} {f g : ι → ℝ}
    (hf : f ∈ antitoneCone x) (hg : g ∈ antitoneCone x) : f + g ∈ antitoneCone x :=
  fun _ _ hij ↦ add_le_add (hf hij) (hg hij)

/-- Nonnegative scalar multiplication preserves membership in `antitoneCone x`. -/
theorem smul_mem_antitoneCone {x : ι → X} {c : ℝ} (hc : 0 ≤ c) {f : ι → ℝ}
    (hf : f ∈ antitoneCone x) : c • f ∈ antitoneCone x :=
  fun _ _ hij ↦ mul_le_mul_of_nonneg_left (hf hij) hc

/-- Adding a constant shift preserves membership in `antitoneCone x`. -/
theorem add_const_mem_antitoneCone {x : ι → X} {f : ι → ℝ}
    (hf : f ∈ antitoneCone x) (c : ℝ) : (fun i ↦ f i + c) ∈ antitoneCone x :=
  fun _ _ hij ↦ add_le_add_left (hf hij) c

/-- Pointwise supremum preserves membership in `antitoneCone x`. -/
theorem sup_mem_antitoneCone {x : ι → X} {f g : ι → ℝ}
    (hf : f ∈ antitoneCone x) (hg : g ∈ antitoneCone x) : f ⊔ g ∈ antitoneCone x :=
  fun _ _ hij ↦ max_le_max (hf hij) (hg hij)

/-- Pointwise infimum preserves membership in `antitoneCone x`. -/
theorem inf_mem_antitoneCone {x : ι → X} {f g : ι → ℝ}
    (hf : f ∈ antitoneCone x) (hg : g ∈ antitoneCone x) : f ⊓ g ∈ antitoneCone x :=
  fun _ _ hij ↦ min_le_min (hf hij) (hg hij)

/-- The antitonic cone `antitoneCone x` is convex over `ℝ`. -/
theorem convex_antitoneCone (x : ι → X) : Convex ℝ (antitoneCone x) :=
  fun _ hf _ hg _ _ ha hb _ ↦ add_mem_antitoneCone
    (smul_mem_antitoneCone ha hf) (smul_mem_antitoneCone hb hg)

/-- The antitonic cone `antitoneCone x` is closed in the product topology on `ι → ℝ`. -/
theorem isClosed_antitoneCone (x : ι → X) : IsClosed (antitoneCone x) := by
  have h_eq : antitoneCone x = ⋂ (i : ι) (j : ι) (_ : x i ≤ x j), {f : ι → ℝ | f j ≤ f i} := by
    ext f; simp only [mem_antitoneCone_iff, Set.mem_iInter, Set.mem_ofPred]
  rw [h_eq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_le (continuous_apply j) (continuous_apply i)

/-- Every constant function belongs to `isotoneCone x`. -/
theorem const_mem_isotoneCone (x : ι → X) (c : ℝ) : (fun _ ↦ c) ∈ isotoneCone x :=
  fun _ _ _ ↦ le_rfl

/-- The zero function belongs to `isotoneCone x`. -/
theorem zero_mem_isotoneCone (x : ι → X) : (0 : ι → ℝ) ∈ isotoneCone x := const_mem_isotoneCone x 0

/-- The isotonic cone `isotoneCone x` is nonempty. -/
theorem isotoneCone_nonempty (x : ι → X) : (isotoneCone x).Nonempty := ⟨0, zero_mem_isotoneCone x⟩

/-- The isotonic cone `isotoneCone x` is convex over `ℝ`. -/
theorem convex_isotoneCone (x : ι → X) : Convex ℝ (isotoneCone x) := by
  rw [isotoneCone_eq_antitoneCone_toDual]; exact convex_antitoneCone _

/-- The isotonic cone `isotoneCone x` is closed in the product topology on `ι → ℝ`. -/
theorem isClosed_isotoneCone (x : ι → X) : IsClosed (isotoneCone x) := by
  rw [isotoneCone_eq_antitoneCone_toDual]; exact isClosed_antitoneCone _

/-- Membership in `antitoneCone x` is invariant under `Relation.ReflTransGen` of `x · ≤ x ·`. -/
theorem mem_antitoneCone_iff_reflTransGen {x : ι → X} {f : ι → ℝ} :
    f ∈ antitoneCone x ↔
      ∀ ⦃i j : ι⦄, Relation.ReflTransGen (fun a b ↦ x a ≤ x b) i j → f j ≤ f i := by
  refine ⟨fun hf i j hij ↦ ?_, fun hf i j hij ↦ hf (Relation.ReflTransGen.single hij)⟩
  induction hij with
  | refl => exact le_rfl
  | tail _ hstep ih => exact le_trans (hf hstep) ih
end Cones

/-- On a preordered index type `ι`, membership in `antitoneCone id` coincides with `Antitone`. -/
theorem mem_antitoneCone_iff_antitone {ι : Type*} [Preorder ι] {f : ι → ℝ} :
    f ∈ antitoneCone (id : ι → ι) ↔ Antitone f := Iff.rfl

/-- On a preordered index type `ι`, membership in `isotoneCone id` coincides with `Monotone`. -/
theorem mem_isotoneCone_iff_monotone {ι : Type*} [Preorder ι] {f : ι → ℝ} :
    f ∈ isotoneCone (id : ι → ι) ↔ Monotone f := Iff.rfl

/-- Replacing `(· ≤ ·)` on `ι` by `Relation.ReflTransGen (· ≤ ·)` preserves `antitoneCone id`. -/
theorem antitoneCone_id_reflTransGen_eq {ι : Type*} [LE ι] :
    @antitoneCone ι ι ⟨Relation.ReflTransGen (· ≤ ·)⟩ id = antitoneCone (id : ι → ι) := by
  ext f; exact mem_antitoneCone_iff_reflTransGen.symm

/-- Replacing `(· ≤ ·)` on `ι` by `Relation.ReflTransGen (· ≤ ·)` preserves `isotoneCone id`. -/
theorem isotoneCone_id_reflTransGen_eq {ι : Type*} [LE ι] :
    @isotoneCone ι ι ⟨Relation.ReflTransGen (· ≤ ·)⟩ id = isotoneCone (id : ι → ι) := by
  ext f; rw [@isotoneCone_def, isotoneCone_def, Set.mem_ofPred, Set.mem_ofPred]
  refine ⟨fun hf _ _ hij ↦ hf (Relation.ReflTransGen.single hij), fun hf i j hij ↦ ?_⟩
  dsimp only [id_eq] at hij
  induction hij with
  | refl => exact le_rfl
  | tail _ hstep ih => exact le_trans ih (hf hstep)

/-! ### Induced upper/lower finite sets and level/threshold sets -/

section InducedSets
variable {ι X : Type*} [LE X]

/-- `U : Finset ι` is an induced upper set for `x : ι → X` (`i ∈ U → x i ≤ x j → j ∈ U`). -/
def IsInducedUpperSet (x : ι → X) (U : Finset ι) : Prop := ∀ ⦃i j : ι⦄, i ∈ U → x i ≤ x j → j ∈ U

theorem isInducedUpperSet_def (x : ι → X) (U : Finset ι) :
    IsInducedUpperSet x U ↔ ∀ ⦃i j : ι⦄, i ∈ U → x i ≤ x j → j ∈ U := Iff.rfl

@[simp, grind =] theorem isInducedUpperSet_iff {x : ι → X} {U : Finset ι} :
    IsInducedUpperSet x U ↔ ∀ ⦃i j : ι⦄, i ∈ U → x i ≤ x j → j ∈ U := Iff.rfl

/-- `L : Finset ι` is an induced lower set for `x : ι → X` (`j ∈ L → x i ≤ x j → i ∈ L`). -/
def IsInducedLowerSet (x : ι → X) (L : Finset ι) : Prop := ∀ ⦃i j : ι⦄, j ∈ L → x i ≤ x j → i ∈ L

theorem isInducedLowerSet_def (x : ι → X) (L : Finset ι) :
    IsInducedLowerSet x L ↔ ∀ ⦃i j : ι⦄, j ∈ L → x i ≤ x j → i ∈ L := Iff.rfl

@[simp, grind =] theorem isInducedLowerSet_iff {x : ι → X} {L : Finset ι} :
    IsInducedLowerSet x L ↔ ∀ ⦃i j : ι⦄, j ∈ L → x i ≤ x j → i ∈ L := Iff.rfl

/-- Order-duality equivalence between `IsInducedLowerSet` and `IsInducedUpperSet`. -/
theorem isInducedLowerSet_iff_isInducedUpperSet_toDual {x : ι → X} {L : Finset ι} :
    IsInducedLowerSet x L ↔ IsInducedUpperSet (OrderDual.toDual ∘ x) L := by
  simp only [isInducedLowerSet_iff, isInducedUpperSet_iff, Function.comp_apply,
    OrderDual.toDual_le_toDual]
  exact ⟨fun h _ _ hj hij ↦ h hj hij, fun h _ _ hj hij ↦ h hj hij⟩

/-- The empty finset is an induced upper set. -/
theorem isInducedUpperSet_empty (x : ι → X) : IsInducedUpperSet x ∅ :=
  fun _ _ hi _ ↦ absurd hi (Finset.notMem_empty _)

/-- The empty finset is an induced lower set. -/
theorem isInducedLowerSet_empty (x : ι → X) : IsInducedLowerSet x ∅ :=
  fun _ _ hj _ ↦ absurd hj (Finset.notMem_empty _)

/-- Invariance of `IsInducedUpperSet` under `Relation.ReflTransGen` of the induced relation. -/
theorem isInducedUpperSet_iff_reflTransGen {x : ι → X} {U : Finset ι} :
    IsInducedUpperSet x U ↔
      ∀ ⦃i j : ι⦄, i ∈ U → Relation.ReflTransGen (fun a b ↦ x a ≤ x b) i j → j ∈ U := by
  refine ⟨fun hU i j hi hij ↦ ?_, fun hU i j hi hij ↦ hU hi (Relation.ReflTransGen.single hij)⟩
  induction hij with
  | refl => exact hi
  | tail _ hstep ih => exact hU ih hstep

/-- Invariance of `IsInducedLowerSet` under `Relation.ReflTransGen` of the induced relation. -/
theorem isInducedLowerSet_iff_reflTransGen {x : ι → X} {L : Finset ι} :
    IsInducedLowerSet x L ↔
      ∀ ⦃i j : ι⦄, j ∈ L → Relation.ReflTransGen (fun a b ↦ x a ≤ x b) i j → i ∈ L := by
  refine ⟨fun hL i j hj hij ↦ ?_, fun hL i j hj hij ↦ hL hj (Relation.ReflTransGen.single hij)⟩
  induction hij with
  | refl => exact hj
  | tail _ hstep ih => exact ih (hL hj hstep)
end InducedSets

section InducedSetsFintype
variable {ι X : Type*} [LE X] [Fintype ι]

/-- The finite collection of all induced upper subsets of `ι` with respect to `x : ι → X`. -/
noncomputable def inducedUpperSets (x : ι → X) : Finset (Finset ι) :=
  @Finset.filter _ (IsInducedUpperSet x) (Classical.decPred _) Finset.univ

theorem inducedUpperSets_def (x : ι → X) :
    inducedUpperSets x =
      @Finset.filter _ (IsInducedUpperSet x) (Classical.decPred _) Finset.univ := rfl

@[simp, grind =] theorem mem_inducedUpperSets_iff {x : ι → X} {U : Finset ι} :
    U ∈ inducedUpperSets x ↔ IsInducedUpperSet x U := by
  simp only [inducedUpperSets_def, Finset.mem_filter, Finset.mem_univ, true_and,
    isInducedUpperSet_iff]

/-- The finite collection of all induced lower subsets of `ι` with respect to `x : ι → X`. -/
noncomputable def inducedLowerSets (x : ι → X) : Finset (Finset ι) :=
  @Finset.filter _ (IsInducedLowerSet x) (Classical.decPred _) Finset.univ

theorem inducedLowerSets_def (x : ι → X) :
    inducedLowerSets x =
      @Finset.filter _ (IsInducedLowerSet x) (Classical.decPred _) Finset.univ := rfl

@[simp, grind =] theorem mem_inducedLowerSets_iff {x : ι → X} {L : Finset ι} :
    L ∈ inducedLowerSets x ↔ IsInducedLowerSet x L := by
  simp only [inducedLowerSets_def, Finset.mem_filter, Finset.mem_univ, true_and,
    isInducedLowerSet_iff]

/-- Order-duality identity `inducedLowerSets x = inducedUpperSets (OrderDual.toDual ∘ x)`. -/
theorem inducedLowerSets_eq_inducedUpperSets_toDual (x : ι → X) :
    inducedLowerSets x = inducedUpperSets (OrderDual.toDual ∘ x) := by
  ext L; rw [mem_inducedLowerSets_iff, mem_inducedUpperSets_iff,
    isInducedLowerSet_iff_isInducedUpperSet_toDual]

/-- The full finset `Finset.univ` is an induced upper set. -/
theorem isInducedUpperSet_univ (x : ι → X) : IsInducedUpperSet x Finset.univ :=
  fun _ _ _ _ ↦ Finset.mem_univ _

/-- The full finset `Finset.univ` is an induced lower set. -/
theorem isInducedLowerSet_univ (x : ι → X) : IsInducedLowerSet x Finset.univ :=
  fun _ _ _ _ ↦ Finset.mem_univ _

/-- The empty finset belongs to `inducedUpperSets x`. -/
theorem empty_mem_inducedUpperSets (x : ι → X) : ∅ ∈ inducedUpperSets x :=
  mem_inducedUpperSets_iff.mpr (isInducedUpperSet_empty x)

/-- The universal finset belongs to `inducedUpperSets x`. -/
theorem univ_mem_inducedUpperSets (x : ι → X) : Finset.univ ∈ inducedUpperSets x :=
  mem_inducedUpperSets_iff.mpr (isInducedUpperSet_univ x)

/-- The empty finset belongs to `inducedLowerSets x`. -/
theorem empty_mem_inducedLowerSets (x : ι → X) : ∅ ∈ inducedLowerSets x :=
  mem_inducedLowerSets_iff.mpr (isInducedLowerSet_empty x)

/-- The universal finset belongs to `inducedLowerSets x`. -/
theorem univ_mem_inducedLowerSets (x : ι → X) : Finset.univ ∈ inducedLowerSets x :=
  mem_inducedLowerSets_iff.mpr (isInducedLowerSet_univ x)
end InducedSetsFintype

section InducedSetsDecidable
variable {ι X : Type*} [LE X] [Fintype ι] [DecidableEq ι]

/-- Finite unions preserve membership in `inducedUpperSets x`. -/
theorem union_mem_inducedUpperSets {x : ι → X} {U V : Finset ι}
    (hU : U ∈ inducedUpperSets x) (hV : V ∈ inducedUpperSets x) : U ∪ V ∈ inducedUpperSets x := by
  rw [mem_inducedUpperSets_iff] at hU hV ⊢; intro i j hij hle
  exact (Finset.mem_union.mp hij).elim
    (fun hiU ↦ Finset.mem_union_left V (hU hiU hle))
    (fun hiV ↦ Finset.mem_union_right U (hV hiV hle))

/-- Finite intersections preserve membership in `inducedUpperSets x`. -/
theorem inter_mem_inducedUpperSets {x : ι → X} {U V : Finset ι}
    (hU : U ∈ inducedUpperSets x) (hV : V ∈ inducedUpperSets x) : U ∩ V ∈ inducedUpperSets x := by
  rw [mem_inducedUpperSets_iff] at hU hV ⊢; intro i j hij hle
  exact Finset.mem_inter.mpr
    ⟨hU (Finset.mem_inter.mp hij).1 hle, hV (Finset.mem_inter.mp hij).2 hle⟩

/-- Finite unions preserve membership in `inducedLowerSets x`. -/
theorem union_mem_inducedLowerSets {x : ι → X} {L M : Finset ι}
    (hL : L ∈ inducedLowerSets x) (hM : M ∈ inducedLowerSets x) : L ∪ M ∈ inducedLowerSets x := by
  rw [inducedLowerSets_eq_inducedUpperSets_toDual] at hL hM ⊢
  exact union_mem_inducedUpperSets hL hM

/-- Finite intersections preserve membership in `inducedLowerSets x`. -/
theorem inter_mem_inducedLowerSets {x : ι → X} {L M : Finset ι}
    (hL : L ∈ inducedLowerSets x) (hM : M ∈ inducedLowerSets x) : L ∩ M ∈ inducedLowerSets x := by
  rw [inducedLowerSets_eq_inducedUpperSets_toDual] at hL hM ⊢
  exact inter_mem_inducedUpperSets hL hM

/-- Complementation duality: `U ∈ inducedUpperSets x ↔ Uᶜ ∈ inducedLowerSets x`. -/
theorem mem_inducedUpperSets_iff_compl_mem_inducedLowerSets {x : ι → X} {U : Finset ι} :
    U ∈ inducedUpperSets x ↔ Uᶜ ∈ inducedLowerSets x := by
  simp only [mem_inducedUpperSets_iff, mem_inducedLowerSets_iff, isInducedUpperSet_iff,
    isInducedLowerSet_iff, Finset.mem_compl]
  refine ⟨fun h _ _ hjU hle hiU ↦ hjU (h hiU hle), fun h _ _ hiU hle ↦ ?_⟩
  by_contra hjU; exact h hjU hle hiU

/-- Complementation duality: `L ∈ inducedLowerSets x ↔ Lᶜ ∈ inducedUpperSets x`. -/
theorem mem_inducedLowerSets_iff_compl_mem_inducedUpperSets {x : ι → X} {L : Finset ι} :
    L ∈ inducedLowerSets x ↔ Lᶜ ∈ inducedUpperSets x := by
  rw [mem_inducedUpperSets_iff_compl_mem_inducedLowerSets, compl_compl]
end InducedSetsDecidable

section InducedSetsIdReflTransGen
variable {ι : Type*} [LE ι] [Fintype ι]

/-- Replacing `(· ≤ ·)` on `ι` by `Relation.ReflTransGen (· ≤ ·)` preserves `inducedUpperSets id`.
-/
theorem inducedUpperSets_id_reflTransGen_eq :
    @inducedUpperSets ι ι ⟨Relation.ReflTransGen (· ≤ ·)⟩ _ id =
      inducedUpperSets (id : ι → ι) := by
  ext U; rw [@mem_inducedUpperSets_iff ι ι ⟨Relation.ReflTransGen (· ≤ ·)⟩ _ id U,
    mem_inducedUpperSets_iff]
  exact isInducedUpperSet_iff_reflTransGen.symm

/-- Replacing `(· ≤ ·)` on `ι` by `Relation.ReflTransGen (· ≤ ·)` preserves `inducedLowerSets id`.
-/
theorem inducedLowerSets_id_reflTransGen_eq :
    @inducedLowerSets ι ι ⟨Relation.ReflTransGen (· ≤ ·)⟩ _ id =
      inducedLowerSets (id : ι → ι) := by
  ext L; rw [@mem_inducedLowerSets_iff ι ι ⟨Relation.ReflTransGen (· ≤ ·)⟩ _ id L,
    mem_inducedLowerSets_iff]
  exact isInducedLowerSet_iff_reflTransGen.symm
end InducedSetsIdReflTransGen

section LevelFinsets
variable {ι : Type*} [Fintype ι]

/-- The level finset `{j ∈ univ | f j = ξ}` of `f : ι → ℝ` at level `ξ : ℝ`. -/
noncomputable def levelFinset (f : ι → ℝ) (ξ : ℝ) : Finset ι :=
  @Finset.filter _ (fun j ↦ f j = ξ) (Classical.decPred _) Finset.univ

theorem levelFinset_def (f : ι → ℝ) (ξ : ℝ) :
    levelFinset f ξ = @Finset.filter _ (fun j ↦ f j = ξ) (Classical.decPred _) Finset.univ := rfl

@[simp, grind =] theorem mem_levelFinset_iff {f : ι → ℝ} {ξ : ℝ} {j : ι} :
    j ∈ levelFinset f ξ ↔ f j = ξ := by
  simp only [levelFinset_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The closed sublevel finset `{j ∈ univ | f j ≤ ξ}` of `f : ι → ℝ` at threshold `ξ : ℝ`. -/
noncomputable def leFinset (f : ι → ℝ) (ξ : ℝ) : Finset ι :=
  @Finset.filter _ (fun j ↦ f j ≤ ξ) (Classical.decPred _) Finset.univ

theorem leFinset_def (f : ι → ℝ) (ξ : ℝ) :
    leFinset f ξ = @Finset.filter _ (fun j ↦ f j ≤ ξ) (Classical.decPred _) Finset.univ := rfl

@[simp, grind =] theorem mem_leFinset_iff {f : ι → ℝ} {ξ : ℝ} {j : ι} :
    j ∈ leFinset f ξ ↔ f j ≤ ξ := by
  simp only [leFinset_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The strict sublevel finset `{j ∈ univ | f j < ξ}` of `f : ι → ℝ` at threshold `ξ : ℝ`. -/
noncomputable def ltFinset (f : ι → ℝ) (ξ : ℝ) : Finset ι :=
  @Finset.filter _ (fun j ↦ f j < ξ) (Classical.decPred _) Finset.univ

theorem ltFinset_def (f : ι → ℝ) (ξ : ℝ) :
    ltFinset f ξ = @Finset.filter _ (fun j ↦ f j < ξ) (Classical.decPred _) Finset.univ := rfl

@[simp, grind =] theorem mem_ltFinset_iff {f : ι → ℝ} {ξ : ℝ} {j : ι} :
    j ∈ ltFinset f ξ ↔ f j < ξ := by
  simp only [ltFinset_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The closed superlevel finset `{j ∈ univ | ξ ≤ f j}` of `f : ι → ℝ` at threshold `ξ : ℝ`. -/
noncomputable def geFinset (f : ι → ℝ) (ξ : ℝ) : Finset ι :=
  @Finset.filter _ (fun j ↦ ξ ≤ f j) (Classical.decPred _) Finset.univ

theorem geFinset_def (f : ι → ℝ) (ξ : ℝ) :
    geFinset f ξ = @Finset.filter _ (fun j ↦ ξ ≤ f j) (Classical.decPred _) Finset.univ := rfl

@[simp, grind =] theorem mem_geFinset_iff {f : ι → ℝ} {ξ : ℝ} {j : ι} :
    j ∈ geFinset f ξ ↔ ξ ≤ f j := by
  simp only [geFinset_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The strict superlevel finset `{j ∈ univ | ξ < f j}` of `f : ι → ℝ` at threshold `ξ : ℝ`. -/
noncomputable def gtFinset (f : ι → ℝ) (ξ : ℝ) : Finset ι :=
  @Finset.filter _ (fun j ↦ ξ < f j) (Classical.decPred _) Finset.univ

theorem gtFinset_def (f : ι → ℝ) (ξ : ℝ) :
    gtFinset f ξ = @Finset.filter _ (fun j ↦ ξ < f j) (Classical.decPred _) Finset.univ := rfl

@[simp, grind =] theorem mem_gtFinset_iff {f : ι → ℝ} {ξ : ℝ} {j : ι} :
    j ∈ gtFinset f ξ ↔ ξ < f j := by
  simp only [gtFinset_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Distinct levels `ξ₁ ≠ ξ₂` yield disjoint level finsets of `f`. -/
theorem disjoint_levelFinset (f : ι → ℝ) {ξ₁ ξ₂ : ℝ} (h : ξ₁ ≠ ξ₂) :
    Disjoint (levelFinset f ξ₁) (levelFinset f ξ₂) :=
  Finset.disjoint_left.mpr fun _ hj₁ hj₂ ↦
    h ((mem_levelFinset_iff.mp hj₁).symm.trans (mem_levelFinset_iff.mp hj₂))

/-- Fiberwise decomposition of the total sum `∑ j, g j` over `ξ ∈ Finset.univ.image f`. -/
theorem sum_univ_eq_sum_image_levelFinset (f : ι → ℝ) (g : ι → ℝ) :
    ∑ j, g j = ∑ ξ ∈ Finset.univ.image f, ∑ j ∈ levelFinset f ξ, g j := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (fun j hj ↦ Finset.mem_image_of_mem f hj) g]
  refine Finset.sum_congr rfl fun ξ _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_levelFinset_iff]

/-- Fiberwise decomposition of `∑ j ∈ S, g j` over `ξ ∈ Finset.univ.image f` via
`S ∩ levelFinset f ξ`. -/
theorem sum_eq_sum_image_inter_levelFinset [DecidableEq ι] (f : ι → ℝ) (S : Finset ι)
    (g : ι → ℝ) :
    ∑ j ∈ S, g j = ∑ ξ ∈ Finset.univ.image f, ∑ j ∈ S ∩ levelFinset f ξ, g j := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (fun j _ ↦ Finset.mem_image_of_mem f (Finset.mem_univ j)) g]
  refine Finset.sum_congr rfl fun ξ _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j; simp only [Finset.mem_filter, Finset.mem_inter, mem_levelFinset_iff]
end LevelFinsets

section ConeLevelSets
variable {ι X : Type*} [LE X] [Fintype ι]

/-- Every closed sublevel set `leFinset f ξ` of `f ∈ antitoneCone x` is an induced upper set. -/
theorem leFinset_mem_inducedUpperSets {x : ι → X} {f : ι → ℝ}
    (hf : f ∈ antitoneCone x) (ξ : ℝ) : leFinset f ξ ∈ inducedUpperSets x :=
  mem_inducedUpperSets_iff.mpr fun _ _ hi hij ↦
    mem_leFinset_iff.mpr (le_trans (hf hij) (mem_leFinset_iff.mp hi))

/-- Every strict sublevel set `ltFinset f ξ` of `f ∈ antitoneCone x` is an induced upper set. -/
theorem ltFinset_mem_inducedUpperSets {x : ι → X} {f : ι → ℝ}
    (hf : f ∈ antitoneCone x) (ξ : ℝ) : ltFinset f ξ ∈ inducedUpperSets x :=
  mem_inducedUpperSets_iff.mpr fun _ _ hi hij ↦
    mem_ltFinset_iff.mpr (lt_of_le_of_lt (hf hij) (mem_ltFinset_iff.mp hi))

/-- Every closed superlevel set `geFinset f ξ` of `f ∈ antitoneCone x` is an induced lower set. -/
theorem geFinset_mem_inducedLowerSets {x : ι → X} {f : ι → ℝ}
    (hf : f ∈ antitoneCone x) (ξ : ℝ) : geFinset f ξ ∈ inducedLowerSets x :=
  mem_inducedLowerSets_iff.mpr fun _ _ hj hij ↦
    mem_geFinset_iff.mpr (le_trans (mem_geFinset_iff.mp hj) (hf hij))

/-- Every strict superlevel set `gtFinset f ξ` of `f ∈ antitoneCone x` is an induced lower set. -/
theorem gtFinset_mem_inducedLowerSets {x : ι → X} {f : ι → ℝ}
    (hf : f ∈ antitoneCone x) (ξ : ℝ) : gtFinset f ξ ∈ inducedLowerSets x :=
  mem_inducedLowerSets_iff.mpr fun _ _ hj hij ↦
    mem_gtFinset_iff.mpr (lt_of_lt_of_le (mem_gtFinset_iff.mp hj) (hf hij))

/-- Characterization of `antitoneCone x` via induced upper sublevel sets `leFinset f ξ`. -/
theorem mem_antitoneCone_iff_forall_leFinset_mem_inducedUpperSets {x : ι → X} {f : ι → ℝ} :
    f ∈ antitoneCone x ↔ ∀ ξ : ℝ, leFinset f ξ ∈ inducedUpperSets x :=
  ⟨leFinset_mem_inducedUpperSets, fun h i _ hij ↦ mem_leFinset_iff.mp <|
    (mem_inducedUpperSets_iff.mp (h (f i))) (mem_leFinset_iff.mpr le_rfl) hij⟩

/-- Characterization of `antitoneCone x` via induced lower superlevel sets `geFinset f ξ`. -/
theorem mem_antitoneCone_iff_forall_geFinset_mem_inducedLowerSets {x : ι → X} {f : ι → ℝ} :
    f ∈ antitoneCone x ↔ ∀ ξ : ℝ, geFinset f ξ ∈ inducedLowerSets x :=
  ⟨geFinset_mem_inducedLowerSets, fun h _ j hij ↦ mem_geFinset_iff.mp <|
    (mem_inducedLowerSets_iff.mp (h (f j))) (mem_geFinset_iff.mpr le_rfl) hij⟩
end ConeLevelSets

/-! ### Subset weights, weighted sample means, and weighted squared loss -/

section WeightsAndMeans
variable {ι : Type*}

/-- Total weight `∑ j ∈ S, w j` of a finite subset `S : Finset ι` under weights `w : ι → ℝ`. -/
def setWeight (w : ι → ℝ) (S : Finset ι) : ℝ := ∑ j ∈ S, w j

theorem setWeight_def (w : ι → ℝ) (S : Finset ι) : setWeight w S = ∑ j ∈ S, w j := rfl

@[simp, grind =] theorem setWeight_empty (w : ι → ℝ) : setWeight w ∅ = 0 := Finset.sum_empty

@[simp, grind =] theorem setWeight_singleton (w : ι → ℝ) (j : ι) :
    setWeight w {j} = w j := Finset.sum_singleton w j

/-- Additivity of `setWeight` across disjoint finite subsets. -/
theorem setWeight_union_disjoint [DecidableEq ι] (w : ι → ℝ) {S T : Finset ι}
    (h : Disjoint S T) : setWeight w (S ∪ T) = setWeight w S + setWeight w T := Finset.sum_union h

/-- Nonnegativity of `setWeight w S` when `w` is nonnegative on `S`. -/
theorem setWeight_nonneg {w : ι → ℝ} {S : Finset ι} (hw : ∀ j ∈ S, 0 ≤ w j) :
    0 ≤ setWeight w S := Finset.sum_nonneg hw

/-- Strict positivity of `setWeight w S` for strictly positive weights `w` and nonempty `S`. -/
theorem setWeight_pos {w : ι → ℝ} (hw : ∀ j, 0 < w j) {S : Finset ι} (hS : S.Nonempty) :
    0 < setWeight w S := Finset.sum_pos (fun j _ ↦ hw j) hS

/-- Weighted sample mean `(∑ j ∈ S, w j * z j) / setWeight w S` of `z` on `S : Finset ι`. -/
noncomputable def weightedMean (w z : ι → ℝ) (S : Finset ι) : ℝ :=
  (∑ j ∈ S, w j * z j) / setWeight w S

theorem weightedMean_def (w z : ι → ℝ) (S : Finset ι) :
    weightedMean w z S = (∑ j ∈ S, w j * z j) / setWeight w S := rfl

@[simp, grind =] theorem weightedMean_empty (w z : ι → ℝ) : weightedMean w z ∅ = 0 := by
  simp only [weightedMean_def, Finset.sum_empty, setWeight_empty, zero_div]

@[simp, grind =] theorem weightedMean_singleton {w : ι → ℝ} (z : ι → ℝ) {j : ι} (hw : 0 < w j) :
    weightedMean w z {j} = z j := by
  rw [weightedMean_def, Finset.sum_singleton, setWeight_singleton,
    mul_div_cancel_left₀ (z j) hw.ne']

/-- Clearing-denominator identity `setWeight w S * weightedMean w z S = ∑ j ∈ S, w j * z j`. -/
theorem setWeight_mul_weightedMean {w : ι → ℝ} (hw : ∀ j, 0 < w j) (z : ι → ℝ) (S : Finset ι) :
    setWeight w S * weightedMean w z S = ∑ j ∈ S, w j * z j := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp only [setWeight_empty, weightedMean_empty, mul_zero, Finset.sum_empty]
  · rw [weightedMean_def, mul_div_cancel₀ _ (setWeight_pos hw hS).ne']

/-- Disjoint-union convex combination formula for `weightedMean` under strictly positive weights. -/
theorem weightedMean_union_disjoint [DecidableEq ι] {w : ι → ℝ} (hw : ∀ j, 0 < w j)
    (z : ι → ℝ) {S T : Finset ι} (h : Disjoint S T) :
    weightedMean w z (S ∪ T) =
      (setWeight w S * weightedMean w z S + setWeight w T * weightedMean w z T) /
        (setWeight w S + setWeight w T) := by
  rw [weightedMean_def, Finset.sum_union h, setWeight_union_disjoint w h,
    setWeight_mul_weightedMean hw z S, setWeight_mul_weightedMean hw z T]

/-- Weighted mean of a constant function `c` over a nonempty subset `S` under positive weights. -/
theorem weightedMean_const {w : ι → ℝ} (hw : ∀ j, 0 < w j) {S : Finset ι}
    (hS : S.Nonempty) (c : ℝ) : weightedMean w (fun _ ↦ c) S = c := by
  rw [weightedMean_def, ← Finset.sum_mul, ← setWeight_def,
    mul_div_cancel_left₀ c (setWeight_pos hw hS).ne']

/-- Pointwise monotonicity of `weightedMean` on `S` under nonnegative weights on `S`. -/
theorem weightedMean_mono {w z₁ z₂ : ι → ℝ} {S : Finset ι}
    (hw : ∀ j ∈ S, 0 ≤ w j) (hz : ∀ j ∈ S, z₁ j ≤ z₂ j) :
    weightedMean w z₁ S ≤ weightedMean w z₂ S :=
  div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hz j hj) (hw j hj))
    (setWeight_nonneg hw)

/-- Pointwise congruence of `weightedMean` for functions agreeing on `S`. -/
theorem weightedMean_congr {w z₁ z₂ : ι → ℝ} {S : Finset ι} (hz : ∀ j ∈ S, z₁ j = z₂ j) :
    weightedMean w z₁ S = weightedMean w z₂ S := by
  rw [weightedMean_def, weightedMean_def,
    Finset.sum_congr rfl fun j hj ↦ congrArg (w j * ·) (hz j hj)]

/-- Upper bound on `weightedMean w z S` from a uniform upper bound on `z` over nonempty `S`. -/
theorem weightedMean_le_of_forall_le {w z : ι → ℝ} {S : Finset ι} {b : ℝ}
    (hw : ∀ j, 0 < w j) (hS : S.Nonempty) (hb : ∀ j ∈ S, z j ≤ b) : weightedMean w z S ≤ b :=
  (weightedMean_mono (fun j _ ↦ (hw j).le) hb).trans_eq (weightedMean_const hw hS b)

/-- Lower bound on `weightedMean w z S` from a uniform lower bound on `z` over nonempty `S`. -/
theorem le_weightedMean_of_forall_le {w z : ι → ℝ} {S : Finset ι} {a : ℝ}
    (hw : ∀ j, 0 < w j) (hS : S.Nonempty) (ha : ∀ j ∈ S, a ≤ z j) : a ≤ weightedMean w z S :=
  (weightedMean_const hw hS a).symm.trans_le (weightedMean_mono (fun j _ ↦ (hw j).le) ha)
end WeightsAndMeans

section WeightedSqLoss
variable {ι : Type*} [Fintype ι]

/-- Weighted least-squares loss `∑ j, w j * (z j - f j) ^ 2` between response `z` and fit `f`. -/
def weightedSqLoss (w z f : ι → ℝ) : ℝ := ∑ j, w j * (z j - f j) ^ 2

theorem weightedSqLoss_def (w z f : ι → ℝ) :
    weightedSqLoss w z f = ∑ j, w j * (z j - f j) ^ 2 := rfl

/-- Nonnegativity of `weightedSqLoss` under nonnegative weights. -/
theorem weightedSqLoss_nonneg {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j) (z f : ι → ℝ) :
    0 ≤ weightedSqLoss w z f := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j) (sq_nonneg _)

@[simp, grind =] theorem weightedSqLoss_self (w z : ι → ℝ) : weightedSqLoss w z z = 0 := by
  simp only [weightedSqLoss_def, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, Finset.sum_const_zero]

@[simp, grind =] theorem weightedSqLoss_neg (w z f : ι → ℝ) :
    weightedSqLoss w (-z) (-f) = weightedSqLoss w z f := by
  simp only [weightedSqLoss_def, Pi.neg_apply]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; ring

/-- Under strictly positive weights, `weightedSqLoss w z f = 0` if and only if `f = z`. -/
theorem weightedSqLoss_eq_zero_iff {w z f : ι → ℝ} (hw : ∀ j, 0 < w j) :
    weightedSqLoss w z f = 0 ↔ f = z := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ weightedSqLoss_self w f⟩
  rw [weightedSqLoss_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_nonneg (hw j).le (sq_nonneg _))] at h0
  ext j; rcases mul_eq_zero.mp (h0 j (Finset.mem_univ j)) with hwj | hsq
  · exact absurd hwj (hw j).ne'
  · linarith [sq_eq_zero_iff.mp hsq]

/-- Exact quadratic expansion of `weightedSqLoss w z g - weightedSqLoss w z f` around `f`. -/
theorem weightedSqLoss_sub_weightedSqLoss (w z f g : ι → ℝ) :
    weightedSqLoss w z g - weightedSqLoss w z f =
      (∑ j, w j * (g j - f j) ^ 2) - 2 * ∑ j, w j * (z j - f j) * (g j - f j) := by
  rw [weightedSqLoss_def, weightedSqLoss_def, ← Finset.sum_sub_distrib, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; ring
end WeightedSqLoss

/-! ### Hilbert-cone projection: `antitoneLSE` and `isotoneLSE` -/

section WeightedL2Equiv
variable {ι : Type*}

private noncomputable def weightedL2Equiv {w : ι → ℝ} (hw : ∀ j, 0 < w j) :
    (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ ι :=
  ContinuousLinearEquiv.trans
    { toFun := fun f j ↦ √(w j) * f j
      map_add' := fun f g ↦ by ext j; simp only [Pi.add_apply]; ring
      map_smul' := fun c f ↦ by
        ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
      invFun := fun u j ↦ u j / √(w j)
      left_inv := fun f ↦ by
        ext j; exact mul_div_cancel_left₀ (f j) (Real.sqrt_pos.mpr (hw j)).ne'
      right_inv := fun u ↦ by
        ext j; exact mul_div_cancel₀ (u j) (Real.sqrt_pos.mpr (hw j)).ne'
      continuous_toFun := continuous_pi fun j ↦ continuous_const.mul (continuous_apply j)
      continuous_invFun := continuous_pi fun j ↦ (continuous_apply j).div_const _ }
    (EuclideanSpace.equiv ι ℝ).symm

private lemma weightedL2Equiv_apply {w : ι → ℝ} (hw : ∀ j, 0 < w j) (f : ι → ℝ) (j : ι) :
    weightedL2Equiv hw f j = √(w j) * f j := rfl
end WeightedL2Equiv

section ProjectionAndLSE
variable {ι X : Type*} [LE X] [Fintype ι]

private lemma norm_sq_weightedL2Equiv_sub {w : ι → ℝ} (hw : ∀ j, 0 < w j) (z f : ι → ℝ) :
    ‖weightedL2Equiv hw z - weightedL2Equiv hw f‖ ^ 2 = weightedSqLoss w z f := by
  rw [EuclideanSpace.real_norm_sq_eq, weightedSqLoss_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [PiLp.sub_apply, weightedL2Equiv_apply]
  calc (√(w j) * z j - √(w j) * f j) ^ 2 = (√(w j)) ^ 2 * (z j - f j) ^ 2 := by ring
    _ = w j * (z j - f j) ^ 2 := by rw [Real.sq_sqrt (hw j).le]

private lemma inner_weightedL2Equiv_sub {w : ι → ℝ} (hw : ∀ j, 0 < w j) (z f g : ι → ℝ) :
    inner ℝ (weightedL2Equiv hw z - weightedL2Equiv hw f)
      (weightedL2Equiv hw g - weightedL2Equiv hw f) =
      ∑ j, w j * (z j - f j) * (g j - f j) := by
  rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [PiLp.sub_apply, weightedL2Equiv_apply, RCLike.inner_apply, conj_trivial]
  calc (√(w j) * g j - √(w j) * f j) * (√(w j) * z j - √(w j) * f j) =
      (√(w j) * √(w j)) * (z j - f j) * (g j - f j) := by ring
    _ = w j * (z j - f j) * (g j - f j) := by rw [Real.mul_self_sqrt (hw j).le]

/-- Variational equivalence for minimizers of `weightedSqLoss w z` on `antitoneCone x`. -/
theorem isMinOn_weightedSqLoss_iff_variational {x : ι → X} {w z f : ι → ℝ}
    (hw : ∀ j, 0 < w j) (hf : f ∈ antitoneCone x) :
    IsMinOn (weightedSqLoss w z) (antitoneCone x) f ↔
      ∀ g ∈ antitoneCone x, ∑ j, w j * (z j - f j) * (g j - f j) ≤ 0 := by
  let T := weightedL2Equiv hw
  let K : Set (EuclideanSpace ℝ ι) := T '' antitoneCone x
  have hK_conv : Convex ℝ K := (convex_antitoneCone x).linear_image T.toLinearMap
  have hTf : T f ∈ K := ⟨f, hf, rfl⟩
  have h_iInf : (‖T z - T f‖ = ⨅ y : K, ‖T z - y‖) ↔
      IsMinOn (weightedSqLoss w z) (antitoneCone x) f := by
    let _ : Nonempty K := ⟨⟨T f, hTf⟩⟩
    have hbdd : BddBelow (Set.range fun y : K ↦ ‖T z - y‖) :=
      ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
    refine ⟨fun heq g hg ↦ ?_, fun hmin ↦ ?_⟩
    · have hle : ‖T z - T f‖ ≤ ‖T z - T g‖ := heq.trans_le (ciInf_le hbdd ⟨T g, ⟨g, hg, rfl⟩⟩)
      change weightedSqLoss w z f ≤ weightedSqLoss w z g
      rw [← norm_sq_weightedL2Equiv_sub hw z f, ← norm_sq_weightedL2Equiv_sub hw z g]
      exact sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)])
    · refine le_antisymm (le_ciInf fun y ↦ ?_) (ciInf_le hbdd ⟨T f, hTf⟩)
      obtain ⟨g, hg, hy⟩ := y.property; rw [← hy]
      have hsq : ‖T z - T f‖ ^ 2 ≤ ‖T z - T g‖ ^ 2 := by
        rw [norm_sq_weightedL2Equiv_sub hw z f, norm_sq_weightedL2Equiv_sub hw z g]; exact hmin hg
      exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [sq] using hsq)
  rw [← h_iInf, norm_eq_iInf_iff_real_inner_le_zero hK_conv hTf]
  refine ⟨fun h g hg ↦ ?_, ?_⟩
  · rw [← inner_weightedL2Equiv_sub hw z f g]; exact h (T g) ⟨g, hg, rfl⟩
  · rintro h _ ⟨g, hg, rfl⟩; rw [inner_weightedL2Equiv_sub hw z f g]; exact h g hg

/-- Existence of a minimizer of `weightedSqLoss w z` on `antitoneCone x` under positive weights. -/
theorem exists_isMinOn_weightedSqLoss (x : ι → X) {w : ι → ℝ} (hw : ∀ j, 0 < w j) (z : ι → ℝ) :
    ∃ f ∈ antitoneCone x, IsMinOn (weightedSqLoss w z) (antitoneCone x) f := by
  let T := weightedL2Equiv hw
  let K : Set (EuclideanSpace ℝ ι) := T '' antitoneCone x
  have hK_ne : K.Nonempty := (antitoneCone_nonempty x).image T
  have hK_closed : IsClosed K := T.toHomeomorph.isClosed_image.mpr (isClosed_antitoneCone x)
  have hK_conv : Convex ℝ K := (convex_antitoneCone x).linear_image T.toLinearMap
  obtain ⟨_, ⟨f, hf, rfl⟩, hv⟩ :=
    exists_norm_eq_iInf_of_complete_convex hK_ne hK_closed.isComplete hK_conv (T z)
  refine ⟨f, hf, (isMinOn_weightedSqLoss_iff_variational hw hf).mpr fun g hg ↦ ?_⟩
  rw [← inner_weightedL2Equiv_sub hw z f g]
  exact (norm_eq_iInf_iff_real_inner_le_zero hK_conv ⟨f, hf, rfl⟩).mp hv (T g) ⟨g, hg, rfl⟩

/-- The weighted antitonic least-squares estimator (`antitoneLSE x w z`), defined for
`∀ j, 0 < w j` as the unique projection of `z` onto `antitoneCone x` in $L^2(w)$, and `0` else. -/
noncomputable def antitoneLSE (x : ι → X) (w z : ι → ℝ) : ι → ℝ :=
  @dite _ (∀ j, 0 < w j) (Classical.propDecidable _)
    (fun hw ↦ (exists_isMinOn_weightedSqLoss x hw z).choose) (fun _ ↦ 0)

theorem antitoneLSE_def (x : ι → X) (w z : ι → ℝ) :
    antitoneLSE x w z =
      @dite _ (∀ j, 0 < w j) (Classical.propDecidable _)
        (fun hw ↦ (exists_isMinOn_weightedSqLoss x hw z).choose) (fun _ ↦ 0) := rfl

/-- Fallback value `antitoneLSE x w z = 0` when weights are not everywhere strictly positive. -/
theorem antitoneLSE_of_not_forall_pos {x : ι → X} {w : ι → ℝ} (hw : ¬ ∀ j, 0 < w j)
    (z : ι → ℝ) : antitoneLSE x w z = 0 := dite_eq_right hw

/-- The antitonic least-squares estimator `antitoneLSE x w z` always belongs to `antitoneCone x`. -/
theorem antitoneLSE_mem_antitoneCone (x : ι → X) (w z : ι → ℝ) :
    antitoneLSE x w z ∈ antitoneCone x := by
  by_cases hw : ∀ j, 0 < w j
  · rw [antitoneLSE_def, dite_eq_left hw]
    exact (exists_isMinOn_weightedSqLoss x hw z).choose_spec.1
  · rw [antitoneLSE_of_not_forall_pos hw]; exact zero_mem_antitoneCone x

/-- Under positive weights, `antitoneLSE x w z` minimizes `weightedSqLoss w z` on `antitoneCone x`.
-/
theorem isMinOn_weightedSqLoss_antitoneLSE {x : ι → X} {w : ι → ℝ} (hw : ∀ j, 0 < w j)
    (z : ι → ℝ) : IsMinOn (weightedSqLoss w z) (antitoneCone x) (antitoneLSE x w z) := by
  rw [antitoneLSE_def, dite_eq_left hw]; exact (exists_isMinOn_weightedSqLoss x hw z).choose_spec.2

/-- Optimality inequality `weightedSqLoss w z (antitoneLSE x w z) ≤ weightedSqLoss w z g`. -/
theorem weightedSqLoss_antitoneLSE_le {x : ι → X} {w z g : ι → ℝ} (hw : ∀ j, 0 < w j)
    (hg : g ∈ antitoneCone x) :
    weightedSqLoss w z (antitoneLSE x w z) ≤ weightedSqLoss w z g :=
  isMinOn_weightedSqLoss_antitoneLSE hw z hg

/-- Variational inequality for `antitoneLSE x w z` on `antitoneCone x`. -/
theorem variational_antitoneLSE {x : ι → X} {w z g : ι → ℝ} (hw : ∀ j, 0 < w j)
    (hg : g ∈ antitoneCone x) :
    ∑ j, w j * (z j - antitoneLSE x w z j) * (g j - antitoneLSE x w z j) ≤ 0 :=
  (isMinOn_weightedSqLoss_iff_variational hw (antitoneLSE_mem_antitoneCone x w z)).mp
    (isMinOn_weightedSqLoss_antitoneLSE hw z) g hg

/-- Uniqueness and optimality characterization of `antitoneLSE x w z` on `antitoneCone x`. -/
theorem eq_antitoneLSE_iff_isMinOn {x : ι → X} {w z f : ι → ℝ} (hw : ∀ j, 0 < w j) :
    f = antitoneLSE x w z ↔
      f ∈ antitoneCone x ∧ IsMinOn (weightedSqLoss w z) (antitoneCone x) f := by
  refine ⟨fun h ↦ h ▸ ⟨antitoneLSE_mem_antitoneCone x w z,
    isMinOn_weightedSqLoss_antitoneLSE hw z⟩, fun ⟨hf, hmin⟩ ↦ ?_⟩
  have hle : weightedSqLoss w z f ≤ weightedSqLoss w z (antitoneLSE x w z) :=
    hmin (antitoneLSE_mem_antitoneCone x w z)
  have hvar := variational_antitoneLSE (z := z) hw hf
  have hexp := weightedSqLoss_sub_weightedSqLoss w z (antitoneLSE x w z) f
  have hsq_le : ∑ j, w j * (f j - antitoneLSE x w z j) ^ 2 ≤ 0 := by linarith
  have h_eq : weightedSqLoss w (antitoneLSE x w z) f =
      ∑ j, w j * (f j - antitoneLSE x w z j) ^ 2 := by
    rw [weightedSqLoss_def]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; ring
  exact (weightedSqLoss_eq_zero_iff hw).mp <|
    le_antisymm (h_eq.trans_le hsq_le) (weightedSqLoss_nonneg (fun j ↦ (hw j).le) _ _)

/-- Variational uniqueness characterization of `antitoneLSE x w z` on `antitoneCone x`. -/
theorem eq_antitoneLSE_iff_variational {x : ι → X} {w z f : ι → ℝ} (hw : ∀ j, 0 < w j) :
    f = antitoneLSE x w z ↔
      f ∈ antitoneCone x ∧
        ∀ g ∈ antitoneCone x, ∑ j, w j * (z j - f j) * (g j - f j) ≤ 0 := by
  rw [eq_antitoneLSE_iff_isMinOn hw]
  exact and_congr_right fun hf ↦ isMinOn_weightedSqLoss_iff_variational hw hf

/-- Cone complementarity: `∑ j, w j * (z j - antitoneLSE x w z j) * antitoneLSE x w z j = 0`. -/
theorem sum_mul_sub_antitoneLSE_mul_self {x : ι → X} {w : ι → ℝ} (hw : ∀ j, 0 < w j)
    (z : ι → ℝ) : ∑ j, w j * (z j - antitoneLSE x w z j) * antitoneLSE x w z j = 0 := by
  have hf := antitoneLSE_mem_antitoneCone x w z
  have h0 := variational_antitoneLSE (z := z) hw (zero_mem_antitoneCone x)
  have h2 := variational_antitoneLSE (z := z) hw
    (smul_mem_antitoneCone (by positivity : (0 : ℝ) ≤ 2) hf)
  have h0' : -∑ j, w j * (z j - antitoneLSE x w z j) * antitoneLSE x w z j ≤ 0 := by
    convert h0 using 1; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; simp only [Pi.zero_apply]; ring
  have h2' : ∑ j, w j * (z j - antitoneLSE x w z j) * antitoneLSE x w z j ≤ 0 := by
    convert h2 using 1
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; simp only [Pi.smul_apply, smul_eq_mul]; ring
  linarith

/-- Polar-cone inequality `∑ j, w j * (z j - antitoneLSE x w z j) * g j ≤ 0`. -/
theorem sum_mul_sub_antitoneLSE_mul_le_zero {x : ι → X} {w z g : ι → ℝ}
    (hw : ∀ j, 0 < w j) (hg : g ∈ antitoneCone x) :
    ∑ j, w j * (z j - antitoneLSE x w z j) * g j ≤ 0 := by
  have h := variational_antitoneLSE (z := z) hw
    (add_mem_antitoneCone hg (antitoneLSE_mem_antitoneCone x w z))
  convert h using 1
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; simp only [Pi.add_apply, add_sub_cancel_right]

/-- Preservation of total weighted sum: `∑ j, w j * antitoneLSE x w z j = ∑ j, w j * z j`. -/
theorem sum_mul_antitoneLSE_eq {x : ι → X} {w : ι → ℝ} (hw : ∀ j, 0 < w j) (z : ι → ℝ) :
    ∑ j, w j * antitoneLSE x w z j = ∑ j, w j * z j := by
  have hf := antitoneLSE_mem_antitoneCone x w z
  have hpos := variational_antitoneLSE (z := z) hw (add_const_mem_antitoneCone hf 1)
  have hneg := variational_antitoneLSE (z := z) hw (add_const_mem_antitoneCone hf (-1))
  have h1 : ∑ j, (w j * z j - w j * antitoneLSE x w z j) ≤ 0 := by
    convert hpos using 1; refine Finset.sum_congr rfl fun _ _ ↦ ?_; ring
  have h2 : -∑ j, (w j * z j - w j * antitoneLSE x w z j) ≤ 0 := by
    convert hneg using 1; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; ring
  rw [Finset.sum_sub_distrib] at h1 h2; linarith

/-- Fixed-point property of `antitoneLSE` on `antitoneCone x` under strictly positive weights. -/
theorem antitoneLSE_eq_self_of_mem {x : ι → X} {w z : ι → ℝ} (hw : ∀ j, 0 < w j)
    (hz : z ∈ antitoneCone x) : antitoneLSE x w z = z := by
  symm; rw [eq_antitoneLSE_iff_variational hw]
  exact ⟨hz, fun _ _ ↦ by simp only [sub_self, mul_zero, zero_mul, Finset.sum_const_zero, le_rfl]⟩

/-- Idempotence of `antitoneLSE`. -/
theorem antitoneLSE_antitoneLSE (x : ι → X) (w z : ι → ℝ) :
    antitoneLSE x w (antitoneLSE x w z) = antitoneLSE x w z := by
  by_cases hw : ∀ j, 0 < w j
  · exact antitoneLSE_eq_self_of_mem hw (antitoneLSE_mem_antitoneCone x w z)
  · simp only [antitoneLSE_of_not_forall_pos hw]

@[simp, grind =] theorem antitoneLSE_zero (x : ι → X) (w : ι → ℝ) : antitoneLSE x w 0 = 0 := by
  by_cases hw : ∀ j, 0 < w j
  · exact antitoneLSE_eq_self_of_mem hw (zero_mem_antitoneCone x)
  · exact antitoneLSE_of_not_forall_pos hw 0

/-- Constant-function preservation under `antitoneLSE` for strictly positive weights. -/
theorem antitoneLSE_const {x : ι → X} {w : ι → ℝ} (hw : ∀ j, 0 < w j) (c : ℝ) :
    antitoneLSE x w (fun _ ↦ c) = fun _ ↦ c :=
  antitoneLSE_eq_self_of_mem hw (const_mem_antitoneCone x c)

/-- Translation equivariance of `antitoneLSE` under adding a constant `c` to the response `z`. -/
theorem antitoneLSE_add_const {x : ι → X} {w : ι → ℝ} (hw : ∀ j, 0 < w j) (z : ι → ℝ) (c : ℝ) :
    antitoneLSE x w (fun j ↦ z j + c) = fun j ↦ antitoneLSE x w z j + c := by
  symm; rw [eq_antitoneLSE_iff_variational hw]
  refine ⟨add_const_mem_antitoneCone (antitoneLSE_mem_antitoneCone x w z) c, fun g hg ↦ ?_⟩
  have h := variational_antitoneLSE (z := z) hw (add_const_mem_antitoneCone hg (-c))
  convert h using 1; refine Finset.sum_congr rfl fun _ _ ↦ ?_; ring

/-- Positive-homogeneity of `antitoneLSE` with respect to nonnegative scalar multiples `c • z`. -/
theorem antitoneLSE_smul_nonneg {c : ℝ} (hc : 0 ≤ c) (x : ι → X) (w z : ι → ℝ) :
    antitoneLSE x w (c • z) = c • antitoneLSE x w z := by
  by_cases hw : ∀ j, 0 < w j
  · rcases eq_or_lt_of_le hc with rfl | hc_pos
    · simp only [zero_smul, antitoneLSE_zero]
    · symm; rw [eq_antitoneLSE_iff_variational hw]
      refine ⟨smul_mem_antitoneCone hc (antitoneLSE_mem_antitoneCone x w z), fun g hg ↦ ?_⟩
      have hg' : c⁻¹ • g ∈ antitoneCone x := smul_mem_antitoneCone (inv_nonneg.mpr hc) hg
      have h := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c)
        (variational_antitoneLSE (z := z) hw hg')
      convert h using 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      have hinv : c * (c⁻¹ * g j) = g j := mul_inv_cancel_left₀ hc_pos.ne' (g j)
      calc w j * (c * z j - c * antitoneLSE x w z j) * (g j - c * antitoneLSE x w z j) =
          w j * (c * z j - c * antitoneLSE x w z j) *
            (c * (c⁻¹ * g j) - c * antitoneLSE x w z j) := by rw [hinv]
        _ = c ^ 2 * (w j * (z j - antitoneLSE x w z j) *
            (c⁻¹ * g j - antitoneLSE x w z j)) := by ring
  · simp only [antitoneLSE_of_not_forall_pos hw, smul_zero]

/-- Weight-scaling invariance `antitoneLSE x (c • w) z = antitoneLSE x w z` for `0 < c`. -/
theorem antitoneLSE_scale_weights {c : ℝ} (hc : 0 < c) (x : ι → X) (w z : ι → ℝ) :
    antitoneLSE x (c • w) z = antitoneLSE x w z := by
  have hiff : (∀ j, 0 < (c • w) j) ↔ ∀ j, 0 < w j :=
    forall_congr' fun _ ↦ mul_pos_iff_of_pos_left hc
  by_cases hw : ∀ j, 0 < w j
  · symm; rw [eq_antitoneLSE_iff_variational (hiff.mpr hw)]
    refine ⟨antitoneLSE_mem_antitoneCone x w z, fun g hg ↦ ?_⟩
    have h := mul_nonpos_of_nonneg_of_nonpos hc.le (variational_antitoneLSE (z := z) hw hg)
    convert h using 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  · rw [antitoneLSE_of_not_forall_pos (mt hiff.mp hw), antitoneLSE_of_not_forall_pos hw]

/-- Uniform lower bound preservation: if `∀ k, a ≤ z k`, then `∀ j, a ≤ antitoneLSE x w z j`. -/
theorem le_antitoneLSE_of_forall_le {x : ι → X} {w z : ι → ℝ} {a : ℝ}
    (hw : ∀ j, 0 < w j) (ha : ∀ k, a ≤ z k) (j : ι) : a ≤ antitoneLSE x w z j := by
  set f := antitoneLSE x w z
  have hg : (fun _ ↦ a) ⊔ f ∈ antitoneCone x :=
    sup_mem_antitoneCone (const_mem_antitoneCone x a) (antitoneLSE_mem_antitoneCone x w z)
  have hvar : ∑ k, w k * (z k - f k) * (((fun _ ↦ a) ⊔ f) k - f k) ≤ 0 :=
    variational_antitoneLSE (z := z) hw hg
  have hnonneg : ∀ k, 0 ≤ w k * (z k - f k) * (((fun _ ↦ a) ⊔ f) k - f k) := fun k ↦ by
    simp only [Pi.sup_apply]; rcases le_or_gt a (f k) with hle | hlt
    · rw [max_eq_right hle, sub_self, mul_zero]
    · rw [max_eq_left hlt.le]
      exact mul_nonneg (mul_nonneg (hw k).le (by linarith [ha k])) (sub_nonneg.mpr hlt.le)
  by_contra hlt; push Not at hlt
  have hpos : 0 < w j * (z j - f j) * (((fun _ ↦ a) ⊔ f) j - f j) := by
    simp only [Pi.sup_apply]; rw [max_eq_left hlt.le]
    exact mul_pos (mul_pos (hw j) (by linarith [ha j])) (sub_pos.mpr hlt)
  linarith [Finset.sum_pos' (fun k _ ↦ hnonneg k) ⟨j, Finset.mem_univ j, hpos⟩]

/-- Uniform upper bound preservation: if `∀ k, z k ≤ b`, then `∀ j, antitoneLSE x w z j ≤ b`. -/
theorem antitoneLSE_le_of_forall_le {x : ι → X} {w z : ι → ℝ} {b : ℝ}
    (hw : ∀ j, 0 < w j) (hb : ∀ k, z k ≤ b) (j : ι) : antitoneLSE x w z j ≤ b := by
  set f := antitoneLSE x w z
  have hg : (fun _ ↦ b) ⊓ f ∈ antitoneCone x :=
    inf_mem_antitoneCone (const_mem_antitoneCone x b) (antitoneLSE_mem_antitoneCone x w z)
  have hvar : ∑ k, w k * (z k - f k) * (((fun _ ↦ b) ⊓ f) k - f k) ≤ 0 :=
    variational_antitoneLSE (z := z) hw hg
  have hnonneg : ∀ k, 0 ≤ w k * (z k - f k) * (((fun _ ↦ b) ⊓ f) k - f k) := fun k ↦ by
    simp only [Pi.inf_apply]; rcases le_or_gt (f k) b with hle | hgt
    · rw [min_eq_right hle, sub_self, mul_zero]
    · rw [min_eq_left hgt.le, mul_assoc]
      exact mul_nonneg (hw k).le
        (mul_nonneg_of_nonpos_of_nonpos (by linarith [hb k]) (sub_nonpos.mpr hgt.le))
  by_contra hgt; push Not at hgt
  have hpos : 0 < w j * (z j - f j) * (((fun _ ↦ b) ⊓ f) j - f j) := by
    simp only [Pi.inf_apply]; rw [min_eq_left hgt.le, mul_assoc]
    exact mul_pos (hw j) (mul_pos_of_neg_of_neg (by linarith [hb j]) (sub_neg.mpr hgt))
  linarith [Finset.sum_pos' (fun k _ ↦ hnonneg k) ⟨j, Finset.mem_univ j, hpos⟩]

/-- Firm $L^2(w)$ non-expansiveness of `antitoneLSE`. -/
theorem sum_mul_sub_antitoneLSE_sq_le_sum_mul_sub_mul {x : ι → X} {w : ι → ℝ}
    (hw : ∀ j, 0 < w j) (z₁ z₂ : ι → ℝ) :
    ∑ j, w j * (antitoneLSE x w z₁ j - antitoneLSE x w z₂ j) ^ 2 ≤
      ∑ j, w j * (z₁ j - z₂ j) * (antitoneLSE x w z₁ j - antitoneLSE x w z₂ j) := by
  have h₁ := variational_antitoneLSE (z := z₁) hw (antitoneLSE_mem_antitoneCone x w z₂)
  have h₂ := variational_antitoneLSE (z := z₂) hw (antitoneLSE_mem_antitoneCone x w z₁)
  have hdiff :
      (∑ j, w j * (antitoneLSE x w z₁ j - antitoneLSE x w z₂ j) ^ 2) -
        ∑ j, w j * (z₁ j - z₂ j) * (antitoneLSE x w z₁ j - antitoneLSE x w z₂ j) =
      (∑ j, w j * (z₁ j - antitoneLSE x w z₁ j) *
          (antitoneLSE x w z₂ j - antitoneLSE x w z₁ j)) +
        ∑ j, w j * (z₂ j - antitoneLSE x w z₂ j) *
          (antitoneLSE x w z₁ j - antitoneLSE x w z₂ j) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; ring
  linarith

/-- Weighted $L^2(w)$ contraction (non-expansiveness) of `antitoneLSE`. -/
theorem sum_mul_sub_antitoneLSE_sq_le {x : ι → X} {w : ι → ℝ}
    (hw : ∀ j, 0 < w j) (z₁ z₂ : ι → ℝ) :
    ∑ j, w j * (antitoneLSE x w z₁ j - antitoneLSE x w z₂ j) ^ 2 ≤
      ∑ j, w j * (z₁ j - z₂ j) ^ 2 := by
  have hfirm := sum_mul_sub_antitoneLSE_sq_le_sum_mul_sub_mul (x := x) hw z₁ z₂
  have hsq : 0 ≤ ∑ j, w j *
      ((z₁ j - z₂ j) - (antitoneLSE x w z₁ j - antitoneLSE x w z₂ j)) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j).le (sq_nonneg _)
  have hexp :
      ∑ j, w j * ((z₁ j - z₂ j) - (antitoneLSE x w z₁ j - antitoneLSE x w z₂ j)) ^ 2 =
        (∑ j, w j * (z₁ j - z₂ j) ^ 2) -
          2 * (∑ j, w j * (z₁ j - z₂ j) * (antitoneLSE x w z₁ j - antitoneLSE x w z₂ j)) +
          ∑ j, w j * (antitoneLSE x w z₁ j - antitoneLSE x w z₂ j) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; ring
  linarith

/-! ### Dual isotonic least-squares estimator `isotoneLSE` -/

/-- The weighted isotonic least-squares estimator `isotoneLSE x w z := -antitoneLSE x w (-z)`. -/
noncomputable def isotoneLSE (x : ι → X) (w z : ι → ℝ) : ι → ℝ := -antitoneLSE x w (-z)

theorem isotoneLSE_def (x : ι → X) (w z : ι → ℝ) :
    isotoneLSE x w z = -antitoneLSE x w (-z) := rfl

theorem isotoneLSE_apply (x : ι → X) (w z : ι → ℝ) (j : ι) :
    isotoneLSE x w z j = -antitoneLSE x w (-z) j := rfl

/-- The isotonic least-squares estimator `isotoneLSE x w z` always belongs to `isotoneCone x`. -/
theorem isotoneLSE_mem_isotoneCone (x : ι → X) (w z : ι → ℝ) :
    isotoneLSE x w z ∈ isotoneCone x := by
  rw [isotoneLSE_def, neg_mem_isotoneCone_iff]; exact antitoneLSE_mem_antitoneCone x w (-z)

/-- Under strictly positive weights, `isotoneLSE x w z` minimizes `weightedSqLoss w z` on
`isotoneCone x`. -/
theorem isMinOn_weightedSqLoss_isotoneLSE {x : ι → X} {w : ι → ℝ} (hw : ∀ j, 0 < w j)
    (z : ι → ℝ) : IsMinOn (weightedSqLoss w z) (isotoneCone x) (isotoneLSE x w z) := by
  intro g hg; change weightedSqLoss w z (isotoneLSE x w z) ≤ weightedSqLoss w z g
  rw [isotoneLSE_def, ← weightedSqLoss_neg w z (-antitoneLSE x w (-z)), neg_neg,
    ← weightedSqLoss_neg w z g]
  exact weightedSqLoss_antitoneLSE_le hw (neg_mem_antitoneCone_iff.mpr hg)

/-- Order-duality identity `isotoneLSE x w z = antitoneLSE (OrderDual.toDual ∘ x) w z`. -/
theorem isotoneLSE_eq_antitoneLSE_toDual (x : ι → X) (w z : ι → ℝ) :
    isotoneLSE x w z = antitoneLSE (OrderDual.toDual ∘ x) w z := by
  by_cases hw : ∀ j, 0 < w j
  · rw [eq_antitoneLSE_iff_isMinOn hw, ← isotoneCone_eq_antitoneCone_toDual]
    exact ⟨isotoneLSE_mem_isotoneCone x w z, isMinOn_weightedSqLoss_isotoneLSE hw z⟩
  · rw [isotoneLSE_def, antitoneLSE_of_not_forall_pos hw, neg_zero,
      antitoneLSE_of_not_forall_pos hw]

/-- Uniqueness and optimality characterization of `isotoneLSE x w z` on `isotoneCone x`. -/
theorem eq_isotoneLSE_iff_isMinOn {x : ι → X} {w z f : ι → ℝ} (hw : ∀ j, 0 < w j) :
    f = isotoneLSE x w z ↔
      f ∈ isotoneCone x ∧ IsMinOn (weightedSqLoss w z) (isotoneCone x) f := by
  rw [isotoneLSE_eq_antitoneLSE_toDual, eq_antitoneLSE_iff_isMinOn hw,
    ← isotoneCone_eq_antitoneCone_toDual]

/-- Variational uniqueness characterization of `isotoneLSE x w z` on `isotoneCone x`. -/
theorem eq_isotoneLSE_iff_variational {x : ι → X} {w z f : ι → ℝ} (hw : ∀ j, 0 < w j) :
    f = isotoneLSE x w z ↔
      f ∈ isotoneCone x ∧
        ∀ g ∈ isotoneCone x, ∑ j, w j * (z j - f j) * (g j - f j) ≤ 0 := by
  rw [isotoneLSE_eq_antitoneLSE_toDual, eq_antitoneLSE_iff_variational hw,
    ← isotoneCone_eq_antitoneCone_toDual]

@[simp, grind =] theorem isotoneLSE_zero (x : ι → X) (w : ι → ℝ) : isotoneLSE x w 0 = 0 := by
  rw [isotoneLSE_def, neg_zero, antitoneLSE_zero, neg_zero]
end ProjectionAndLSE

/-! ### Explicit two-point (`Fin 2`) pooling and separation witnesses -/

section FinTwoWitnesses
/-- On `Fin 2` with `x 0 ≤ x 1` and strictly positive weights `w`, when `z 0 ≤ z 1`,
`antitoneLSE x w z` pools both coordinates to `(w 0 * z 0 + w 1 * z 1) / (w 0 + w 1)`. -/
theorem antitoneLSE_fin_two_of_le {X : Type*} [LE X] {x : Fin 2 → X} (hx : x 0 ≤ x 1)
    {w z : Fin 2 → ℝ} (hw : ∀ j, 0 < w j) (hz : z 0 ≤ z 1) :
    antitoneLSE x w z = fun _ ↦ (w 0 * z 0 + w 1 * z 1) / (w 0 + w 1) := by
  symm; rw [eq_antitoneLSE_iff_variational hw]
  let m := (w 0 * z 0 + w 1 * z 1) / (w 0 + w 1)
  have hw01 : 0 < w 0 + w 1 := add_pos (hw 0) (hw 1)
  refine ⟨const_mem_antitoneCone x m, fun g hg ↦ ?_⟩
  rw [Fin.sum_univ_two]
  have hg10 : g 1 ≤ g 0 := hg hx
  have hm_eq : (w 0 + w 1) * m = w 0 * z 0 + w 1 * z 1 := mul_div_cancel₀ _ hw01.ne'
  have hbal : w 1 * (z 1 - m) = -(w 0 * (z 0 - m)) := by linarith
  have hz0m : (w 0 + w 1) * (z 0 - m) = w 1 * (z 0 - z 1) := by linarith
  have hz0m_nonpos : z 0 - m ≤ 0 := nonpos_of_mul_nonpos_right
    (hz0m.trans_le (mul_nonpos_of_nonneg_of_nonpos (hw 1).le (sub_nonpos.mpr hz))) hw01
  calc w 0 * (z 0 - m) * (g 0 - m) + w 1 * (z 1 - m) * (g 1 - m) =
      w 0 * (z 0 - m) * (g 0 - g 1) := by rw [hbal]; ring
    _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (hw 0).le hz0m_nonpos) (sub_nonneg.mpr hg10)

/-- On `Fin 2` with `¬ x 1 ≤ x 0` and strictly positive weights `w`, when `z 1 ≤ z 0`,
`antitoneLSE x w z = z` leaves both coordinates unpooled. -/
theorem antitoneLSE_fin_two_of_ge {X : Type*} [LE X] {x : Fin 2 → X} (hx : ¬ x 1 ≤ x 0)
    {w z : Fin 2 → ℝ} (hw : ∀ j, 0 < w j) (hz : z 1 ≤ z 0) :
    antitoneLSE x w z = z := by
  refine antitoneLSE_eq_self_of_mem hw fun i j hij ↦ ?_
  fin_cases i <;> fin_cases j
  · exact le_rfl
  · exact hz
  · exact absurd hij hx
  · exact le_rfl

/-- Strict-preorder specialization on `Fin 2`: when `x 0 < x 1` and `z 0 ≤ z 1`, `antitoneLSE`
pools to `(w 0 * z 0 + w 1 * z 1) / (w 0 + w 1)`. -/
theorem antitoneLSE_fin_two_of_lt_of_le {X : Type*} [Preorder X] {x : Fin 2 → X}
    (hx : x 0 < x 1) {w z : Fin 2 → ℝ} (hw : ∀ j, 0 < w j) (hz : z 0 ≤ z 1) :
    antitoneLSE x w z = fun _ ↦ (w 0 * z 0 + w 1 * z 1) / (w 0 + w 1) :=
  antitoneLSE_fin_two_of_le hx.le hw hz

/-- Strict-preorder specialization on `Fin 2`: when `x 0 < x 1` and `z 1 ≤ z 0`, `antitoneLSE`
acts as the identity `z`. -/
theorem antitoneLSE_fin_two_of_lt_of_ge {X : Type*} [Preorder X] {x : Fin 2 → X}
    (hx : x 0 < x 1) {w z : Fin 2 → ℝ} (hw : ∀ j, 0 < w j) (hz : z 1 ≤ z 0) :
    antitoneLSE x w z = z := antitoneLSE_fin_two_of_ge (not_le_of_gt hx) hw hz
end FinTwoWitnesses

end ProbabilityTheory
