module

public import PaperLib.Combinatorics.SimpleGraph.Covering
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.Data.ZMod.Basic

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Skew-Symmetric 1-Chains and Homological Covers of Simple Graphs

This module develops skew-symmetric cellular `1`-chains on the darts of a simple graph,
elementary dart and walk `1`-chains, the cellular boundary homomorphism, exact rank and
cycle-space cardinality formulas over `ZMod m`, and the homological `ZMod m`-cover
`SimpleGraph.homologicalCover` following Malnič, Marušič, and Potočnik (2004, Section 6).

## Main declarations

* **Skew-symmetric `1`-chains and walk chains**:
  `SimpleGraph.SkewChain`, `SimpleGraph.mem_skewChain_iff`, `SimpleGraph.skewChain_apply_symm`,
  `SimpleGraph.skewChainScale`, `SimpleGraph.dartSkewChain`, `SimpleGraph.dartSkewChain_symm`,
  `SimpleGraph.walkSkewChain`, `SimpleGraph.walkSkewChain_nil`, `SimpleGraph.walkSkewChain_cons`,
  `SimpleGraph.walkSkewChain_append`, `SimpleGraph.walkSkewChain_reverse`.
* **Cellular boundary and exact cardinality over `ZMod m`**:
  `SimpleGraph.skewBoundary`, `SimpleGraph.skewBoundary_dartSkewChain`,
  `SimpleGraph.skewBoundary_walkSkewChain`, `SimpleGraph.sum_skewBoundary`,
  `SimpleGraph.skewChainEquivEdgeFun`, `SimpleGraph.natCard_skewChain_zmod`,
  `SimpleGraph.card_skewChain_zmod`, `SimpleGraph.range_skewBoundary_eq_of_connected`,
  `SimpleGraph.zeroSumSubgroup`, `SimpleGraph.zeroSumFunEquiv`,
  `SimpleGraph.natCard_ker_skewBoundary_zmod`, `SimpleGraph.card_ker_skewBoundary_zmod`.
* **Homological `ZMod m`-cover**:
  `SimpleGraph.HomologicalCoverVert`, `SimpleGraph.homologicalCoverBasepoint`,
  `SimpleGraph.homologicalCoverProj`, `SimpleGraph.homologicalCover`,
  `SimpleGraph.homologicalCover_adj`, `SimpleGraph.isStrongCovering_homologicalCoverProj`,
  `SimpleGraph.homologicalCoverNeighborEquiv`, `SimpleGraph.IsRegularOfDegree.homologicalCover`,
  `SimpleGraph.homologicalCoverFibreEquiv`, `SimpleGraph.card_homologicalCoverVert`,
  `SimpleGraph.natCard_homologicalCoverVert`, `SimpleGraph.card_edgeFinset_homologicalCover`,
  `SimpleGraph.homologicalCoverWalkEnd`, `SimpleGraph.reachable_homologicalCoverWalkEnd`,
  `SimpleGraph.exists_closed_walk_walkSkewChain_eq_of_mem_ker`,
  `SimpleGraph.Connected.homologicalCover`, `SimpleGraph.IsBipartiteWith.homologicalCover`,
  `SimpleGraph.IsBipartite.homologicalCover`,
  `SimpleGraph.existsUnique_mem_preimage_and_homologicalCover_adj`.

## References

* Đorđe Mitrović, Gabriel Verret, *On transitive permutation groups with exponential graph
  growth*, arXiv:2508.12588 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Skew-Symmetric 1-Chains, Elementary Dart Chains, and Walk Chains -/

section SkewChains

variable {V : Type*} (Γ : SimpleGraph V) (R : Type*) [AddCommGroup R]

/-- The additive subgroup of skew-symmetric `R`-valued `1`-chains on the darts of `Γ`:
functions `c : Γ.Dart → R` satisfying `c d.symm = -c d` for every dart `d`. -/
def SkewChain : AddSubgroup (Γ.Dart → R) where
  carrier := { c | ∀ d : Γ.Dart, c d.symm = -c d }
  add_mem' {a b} ha hb d := by simp only [Pi.add_apply, ha d, hb d, neg_add_rev, add_comm]
  zero_mem' d := by simp
  neg_mem' {a} ha d := by simp [ha d]

/-- Definitional expansion of `SimpleGraph.SkewChain` membership. -/
lemma mem_skewChain_def {c : Γ.Dart → R} :
    (c ∈ SkewChain Γ R) = (∀ d : Γ.Dart, c d.symm = -c d) := rfl

variable {Γ R}

/-- A function on darts belongs to `SkewChain Γ R` iff reversing any dart negates its value. -/
@[simp, grind =]
theorem mem_skewChain_iff {c : Γ.Dart → R} :
    c ∈ SkewChain Γ R ↔ ∀ d : Γ.Dart, c d.symm = -c d := Iff.rfl

/-- Coercion of a skew-symmetric `1`-chain to a function on darts. -/
instance instCoeFunSkewChain : CoeFun (SkewChain Γ R) (fun _ ↦ Γ.Dart → R) :=
  ⟨Subtype.val⟩

/-- Two skew-symmetric `1`-chains are equal iff they agree on every dart. -/
@[ext] theorem SkewChain.ext {c₁ c₂ : SkewChain Γ R}
    (h : ∀ d : Γ.Dart, (c₁ : Γ.Dart → R) d = (c₂ : Γ.Dart → R) d) : c₁ = c₂ :=
  Subtype.ext (funext h)

/-- Evaluating a skew-symmetric `1`-chain on the reversed dart negates its value. -/
@[simp, grind =] theorem skewChain_apply_symm (c : SkewChain Γ R) (d : Γ.Dart) :
    (c : Γ.Dart → R) d.symm = -(c : Γ.Dart → R) d := c.property d

@[simp] lemma skewChain_zero_apply (d : Γ.Dart) : ((0 : SkewChain Γ R) : Γ.Dart → R) d = 0 := rfl

@[simp] lemma skewChain_add_apply (c₁ c₂ : SkewChain Γ R) (d : Γ.Dart) :
    ((c₁ + c₂ : SkewChain Γ R) : Γ.Dart → R) d = (c₁ : Γ.Dart → R) d + (c₂ : Γ.Dart → R) d := rfl

@[simp] lemma skewChain_neg_apply (c : SkewChain Γ R) (d : Γ.Dart) :
    ((-c : SkewChain Γ R) : Γ.Dart → R) d = -(c : Γ.Dart → R) d := rfl

@[simp] lemma skewChain_sub_apply (c₁ c₂ : SkewChain Γ R) (d : Γ.Dart) :
    ((c₁ - c₂ : SkewChain Γ R) : Γ.Dart → R) d = (c₁ : Γ.Dart → R) d - (c₂ : Γ.Dart → R) d := rfl

@[simp] lemma skewChain_nsmul_apply (n : ℕ) (c : SkewChain Γ R) (d : Γ.Dart) :
    ((n • c : SkewChain Γ R) : Γ.Dart → R) d = n • (c : Γ.Dart → R) d := rfl

@[simp] lemma skewChain_zsmul_apply (z : ℤ) (c : SkewChain Γ R) (d : Γ.Dart) :
    ((z • c : SkewChain Γ R) : Γ.Dart → R) d = z • (c : Γ.Dart → R) d := rfl

lemma skewChain_sum_apply {ι : Type*} (s : Finset ι) (f : ι → SkewChain Γ R) (d : Γ.Dart) :
    ((∑ i ∈ s, f i : SkewChain Γ R) : Γ.Dart → R) d = ∑ i ∈ s, (f i : Γ.Dart → R) d := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, skewChain_add_apply, ih]

/-- Finiteness of `SkewChain Γ R` when `V` and `R` are finite. -/
instance instFiniteSkewChain [Finite V] [Finite R] : Finite (SkewChain Γ R) := by
  have : Finite Γ.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  infer_instance

/-- Decidable membership in `SkewChain Γ R` on a finite decidable graph. -/
instance instDecidablePredMemSkewChain [Fintype V] [DecidableRel Γ.Adj] [DecidableEq R] :
    DecidablePred (· ∈ SkewChain Γ R) :=
  fun c ↦ decidable_of_iff (∀ d : Γ.Dart, c d.symm = -c d) mem_skewChain_iff.symm

/-- Decidable equality on `SkewChain Γ R` on a finite decidable graph. -/
instance instDecidableEqSkewChain [Fintype V] [DecidableRel Γ.Adj]
    [DecidableEq R] : DecidableEq (SkewChain Γ R) :=
  fun c₁ c₂ ↦ decidable_of_iff (∀ d : Γ.Dart, (c₁ : Γ.Dart → R) d = (c₂ : Γ.Dart → R) d)
    SkewChain.ext_iff.symm

/-- Finite enumeration of `SkewChain Γ R` when `V` and `R` are `Fintype`s with decidable
equality. -/
instance instFintypeSkewChain [Fintype V] [DecidableEq V] [DecidableRel Γ.Adj]
    [Fintype R] [DecidableEq R] : Fintype (SkewChain Γ R) :=
  Subtype.fintype (fun c : Γ.Dart → R ↦ ∀ d : Γ.Dart, c d.symm = -c d)

end SkewChains

section SkewChainScale

variable {V : Type*} {Γ : SimpleGraph V} {R : Type*} [CommRing R]

/-- Pointwise multiplication of a skew-symmetric `1`-chain by a scalar `r : R`. -/
def skewChainScale (r : R) : SkewChain Γ R →+ SkewChain Γ R where
  toFun c := ⟨fun d ↦ r * (c : Γ.Dart → R) d, fun d ↦ by simp [skewChain_apply_symm]⟩
  map_zero' := by ext d; simp
  map_add' c₁ c₂ := by ext d; simp [mul_add]

/-- Definitional expansion of `SimpleGraph.skewChainScale`. -/
lemma skewChainScale_def (r : R) (c : SkewChain Γ R) (d : Γ.Dart) :
    (skewChainScale r c : Γ.Dart → R) d = r * (c : Γ.Dart → R) d := rfl

@[simp, grind =] lemma skewChainScale_apply (r : R) (c : SkewChain Γ R) (d : Γ.Dart) :
    (skewChainScale r c : Γ.Dart → R) d = r * (c : Γ.Dart → R) d := rfl

@[simp] lemma skewChainScale_zero (c : SkewChain Γ R) : skewChainScale (0 : R) c = 0 := by
  ext d; simp

@[simp] lemma skewChainScale_one (c : SkewChain Γ R) : skewChainScale (1 : R) c = c := by
  ext d; simp

lemma skewChainScale_add (r s : R) (c : SkewChain Γ R) :
    skewChainScale (r + s) c = skewChainScale r c + skewChainScale s c := by ext d; simp [add_mul]

lemma skewChainScale_neg (r : R) (c : SkewChain Γ R) :
    skewChainScale (-r) c = -skewChainScale r c := by ext d; simp

lemma skewChainScale_sub (r s : R) (c : SkewChain Γ R) :
    skewChainScale (r - s) c = skewChainScale r c - skewChainScale s c := by ext d; simp [sub_mul]

lemma skewChainScale_mul (r s : R) (c : SkewChain Γ R) :
    skewChainScale (r * s) c = skewChainScale r (skewChainScale s c) := by ext d; simp [mul_assoc]

lemma sum_skewChainScale {ι : Type*} (s : Finset ι) (f : ι → R) (c : SkewChain Γ R) :
    ∑ i ∈ s, skewChainScale (f i) c = skewChainScale (∑ i ∈ s, f i) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, skewChainScale_add, ih]

/-- Over `ZMod m`, `skewChainScale r c` coincides with integer scalar multiplication by
`ZMod.cast r : ℤ`, hence preserves membership in every additive subgroup of
`SkewChain Γ (ZMod m)`. -/
theorem skewChainScale_zmod_eq_zsmul {m : ℕ} (r : ZMod m) (c : SkewChain Γ (ZMod m)) :
    skewChainScale r c = (ZMod.cast r : ℤ) • c := by
  ext d
  simp [zsmul_eq_mul]

end SkewChainScale

section DartAndWalkChains

variable {V : Type*} [DecidableEq V]

/-- The elementary skew-symmetric `1`-chain supported on `{d, d.symm}`, taking value `1` on `d`,
`-1` on `d.symm`, and `0` elsewhere. -/
def dartSkewChain (Γ : SimpleGraph V) (R : Type*) [AddCommGroupWithOne R] (d : Γ.Dart) :
    SkewChain Γ R :=
  ⟨fun d' ↦ (if d' = d then 1 else 0) - (if d' = d.symm then 1 else 0), fun d' ↦ by
    have h1 : (d'.symm = d) ↔ (d' = d.symm) :=
      ⟨fun h ↦ by rw [← h, Dart.symm_symm], fun h ↦ by rw [h, Dart.symm_symm]⟩
    have h2 : (d'.symm = d.symm) ↔ (d' = d) :=
      ⟨fun h ↦ by simpa using congrArg Dart.symm h, congrArg Dart.symm⟩
    simp only [h1, h2, neg_sub]⟩

/-- Definitional expansion of `SimpleGraph.dartSkewChain`. -/
lemma dartSkewChain_def (Γ : SimpleGraph V) (R : Type*) [AddCommGroupWithOne R]
    (d d' : Γ.Dart) :
    (dartSkewChain Γ R d : Γ.Dart → R) d' =
      (if d' = d then 1 else 0) - (if d' = d.symm then 1 else 0) := rfl

@[simp, grind =]
lemma dartSkewChain_apply (Γ : SimpleGraph V) (R : Type*) [AddCommGroupWithOne R]
    (d d' : Γ.Dart) :
    (dartSkewChain Γ R d : Γ.Dart → R) d' =
      (if d' = d then 1 else 0) - (if d' = d.symm then 1 else 0) := rfl

/-- Evaluating `dartSkewChain Γ R d` at `d` itself yields `1`. -/
theorem dartSkewChain_apply_self (Γ : SimpleGraph V) (R : Type*) [AddCommGroupWithOne R]
    (d : Γ.Dart) :
    (dartSkewChain Γ R d : Γ.Dart → R) d = 1 := by
  simp [d.symm_ne.symm]

/-- Reversing the dart negates the elementary dart skew-chain. -/
@[simp, grind =] theorem dartSkewChain_symm {Γ : SimpleGraph V} {R : Type*} [AddCommGroupWithOne R]
    (d : Γ.Dart) : dartSkewChain Γ R d.symm = -dartSkewChain Γ R d := by ext d'; simp [neg_sub]

/-- The skew-symmetric `1`-chain associated to a walk `p : Γ.Walk u v`, obtained by summing the
elementary dart chains along `p`. -/
def walkSkewChain {Γ : SimpleGraph V} (R : Type*) [AddCommGroupWithOne R] :
    ∀ {u v : V}, Γ.Walk u v → SkewChain Γ R
  | _, _, .nil => 0
  | u, _, .cons (v := w) h q => dartSkewChain Γ R ⟨(u, w), h⟩ + walkSkewChain R q

/-- The empty walk induces the zero skew-symmetric `1`-chain. -/
@[simp, grind =] theorem walkSkewChain_nil {Γ : SimpleGraph V} (R : Type*) [AddCommGroupWithOne R]
    (u : V) : walkSkewChain R (.nil : Γ.Walk u u) = 0 := rfl

/-- Prepending an edge `h : Γ.Adj u w` adds `dartSkewChain Γ R ⟨(u, w), h⟩`. -/
@[simp, grind =] theorem walkSkewChain_cons {Γ : SimpleGraph V} (R : Type*) [AddCommGroupWithOne R]
    {u w v : V} (h : Γ.Adj u w) (q : Γ.Walk w v) :
    walkSkewChain R (.cons h q) = dartSkewChain Γ R ⟨(u, w), h⟩ + walkSkewChain R q := rfl

@[simp] lemma walkSkewChain_copy {Γ : SimpleGraph V} (R : Type*) [AddCommGroupWithOne R]
    {u v u' v' : V} (p : Γ.Walk u v) (hu : u = u') (hv : v = v') :
    walkSkewChain R (p.copy hu hv) = walkSkewChain R p := by subst hu; subst hv; rfl

/-- Concatenating two walks adds their skew-symmetric `1`-chains. -/
@[simp, grind =] theorem walkSkewChain_append {Γ : SimpleGraph V} (R : Type*)
    [AddCommGroupWithOne R] {u w v : V} (p : Γ.Walk u w) (q : Γ.Walk w v) :
    walkSkewChain R (p.append q) = walkSkewChain R p + walkSkewChain R q := by
  induction p with | nil => simp | cons _ _ ih => simp [ih, add_assoc]

/-- Reversing a walk negates its skew-symmetric `1`-chain. -/
@[simp, grind =] theorem walkSkewChain_reverse {Γ : SimpleGraph V} (R : Type*)
    [AddCommGroupWithOne R] {u v : V} (p : Γ.Walk u v) :
    walkSkewChain R p.reverse = -walkSkewChain R p := by
  induction p with
  | nil => simp
  | @cons a b c h q ih =>
    rw [Walk.reverse_cons, walkSkewChain_append, ih, walkSkewChain_cons, walkSkewChain_nil,
      add_zero]
    have hsymm : (⟨(b, a), h.symm⟩ : Γ.Dart) = (⟨(a, b), h⟩ : Γ.Dart).symm := rfl
    rw [hsymm, dartSkewChain_symm, walkSkewChain_cons]; abel

end DartAndWalkChains

/-! ### 2. Cellular Boundary Homomorphism and Exact Rank over `ZMod m` -/

private lemma dart_snd_symm {V : Type*} {Γ : SimpleGraph V} (d : Γ.Dart) : d.symm.snd = d.fst :=
  rfl

section SkewBoundary

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The cellular `1`-boundary homomorphism `SkewChain Γ R →+ (V → R)` sending `c` to the vertex
function `x ↦ ∑ d : Γ.Dart with d.snd = x, c d`. -/
def skewBoundary (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (R : Type*) [AddCommGroup R] :
    SkewChain Γ R →+ (V → R) where
  toFun c x := ∑ d : Γ.Dart with d.snd = x, (c : Γ.Dart → R) d
  map_zero' := by ext x; simp
  map_add' c₁ c₂ := by ext x; simp [Finset.sum_add_distrib]

/-- Definitional expansion of `SimpleGraph.skewBoundary`. -/
lemma skewBoundary_def (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (R : Type*) [AddCommGroup R]
    (c : SkewChain Γ R) (x : V) :
    skewBoundary Γ R c x = ∑ d : Γ.Dart with d.snd = x, (c : Γ.Dart → R) d := rfl

@[grind =]
lemma skewBoundary_apply (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (R : Type*) [AddCommGroup R]
    (c : SkewChain Γ R) (x : V) :
    skewBoundary Γ R c x = ∑ d : Γ.Dart with d.snd = x, (c : Γ.Dart → R) d := rfl

@[simp]
lemma skewBoundary_skewChainScale {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {R : Type*}
    [CommRing R] (r : R) (c : SkewChain Γ R) (x : V) :
    skewBoundary Γ R (skewChainScale r c) x = r * skewBoundary Γ R c x := by
  simp [skewBoundary_apply, Finset.mul_sum]

/-- The boundary of an elementary dart chain `dartSkewChain Γ R d` is
`Pi.single d.snd 1 - Pi.single d.fst 1`. -/
@[simp, grind =]
theorem skewBoundary_dartSkewChain (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (R : Type*)
    [AddCommGroupWithOne R] (d : Γ.Dart) :
    skewBoundary Γ R (dartSkewChain Γ R d) = Pi.single d.snd 1 - Pi.single d.fst 1 := by
  ext x
  simp only [skewBoundary_apply, dartSkewChain_apply, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and, dart_snd_symm,
    Pi.sub_apply, Pi.single_apply, @eq_comm _ _ x]

/-- The boundary of a walk chain `walkSkewChain R p` for `p : Γ.Walk u v` is
`Pi.single v 1 - Pi.single u 1`. -/
@[simp, grind =] theorem skewBoundary_walkSkewChain {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
    (R : Type*) [AddCommGroupWithOne R] {u v : V} (p : Γ.Walk u v) :
    skewBoundary Γ R (walkSkewChain R p) = Pi.single v 1 - Pi.single u 1 := by
  induction p with
  | nil => simp
  | cons _ _ ih =>
    rw [walkSkewChain_cons, map_add, skewBoundary_dartSkewChain, ih]; dsimp only; abel

/-- Every skew-symmetric `1`-chain has total boundary sum `0` over `V` (in every characteristic). -/
theorem sum_skewBoundary {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {R : Type*} [AddCommGroup R]
    (c : SkewChain Γ R) :
    ∑ x : V, skewBoundary Γ R c x = 0 := by
  simp_rw [skewBoundary_apply]
  rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _]
  let ord := Fintype.equivFin V
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun d : Γ.Dart ↦ ord d.fst < ord d.snd)]
  have hbij : (∑ d ∈ Finset.univ.filter (fun d : Γ.Dart ↦ ¬ord d.fst < ord d.snd),
      (c : Γ.Dart → R) d) =
      ∑ d ∈ Finset.univ.filter (fun d : Γ.Dart ↦ ord d.fst < ord d.snd),
        -(c : Γ.Dart → R) d := by
    refine Finset.sum_bij (fun d _ ↦ d.symm) ?_
      (fun _ _ _ _ h ↦ Dart.symm_involutive.injective h) ?_
      (fun d _ ↦ by rw [← neg_neg ((c : Γ.Dart → R) d), ← skewChain_apply_symm c d])
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hd ⊢
      exact lt_of_le_of_ne hd (ord.injective.ne d.snd_ne_fst)
    · intro d hd
      refine ⟨d.symm, ?_, d.symm_symm⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hd ⊢
      exact le_of_lt hd
  rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]

end SkewBoundary

section SkewChainCardinality

variable {V : Type*} [Fintype V] (Γ : SimpleGraph V) [DecidableRel Γ.Adj]

/-- Every undirected edge `e ∈ Γ.edgeFinset` admits a unique dart oriented positively with
respect to `Fintype.equivFin V`. -/
theorem existsUnique_posDart (e : Γ.edgeFinset) :
    ∃! d : Γ.Dart, d.edge = e.val ∧ Fintype.equivFin V d.fst < Fintype.equivFin V d.snd := by
  let ord := Fintype.equivFin V
  have he : e.val ∈ Γ.edgeSet := Γ.mem_edgeFinset.mp e.property
  obtain ⟨d₀, hd₀_edge, hd₀_lt⟩ : ∃ d : Γ.Dart, d.edge = e.val ∧ ord d.fst < ord d.snd := by
    revert he
    refine Sym2.ind (fun u v huv ↦ ?_) e.val
    rw [mem_edgeSet] at huv
    rcases lt_or_gt_of_ne (ord.injective.ne huv.ne) with hlt | hgt
    · exact ⟨⟨(u, v), huv⟩, rfl, hlt⟩
    · exact ⟨⟨(v, u), huv.symm⟩, Sym2.eq_swap, hgt⟩
  refine ⟨d₀, ⟨hd₀_edge, hd₀_lt⟩, fun d ⟨hd_edge, hd_lt⟩ ↦ ?_⟩
  rcases (dart_edge_eq_iff d d₀).mp (hd_edge.trans hd₀_edge.symm) with rfl | rfl
  · rfl
  · exact absurd (lt_trans hd₀_lt hd_lt) (lt_irrefl _)

/-- Canonical positively oriented dart associated to `e ∈ Γ.edgeFinset` with respect to
`Fintype.equivFin V`. -/
noncomputable def edgePosDart (e : Γ.edgeFinset) : Γ.Dart :=
  (existsUnique_posDart Γ e).choose

private lemma edgePosDart_edge (e : Γ.edgeFinset) : (edgePosDart Γ e).edge = e.val :=
  ((existsUnique_posDart Γ e).choose_spec.1).1

private lemma edgePosDart_lt (e : Γ.edgeFinset) :
    Fintype.equivFin V (edgePosDart Γ e).fst < Fintype.equivFin V (edgePosDart Γ e).snd :=
  ((existsUnique_posDart Γ e).choose_spec.1).2

private lemma eq_edgePosDart_of_lt (d : Γ.Dart)
    (hlt : Fintype.equivFin V d.fst < Fintype.equivFin V d.snd) :
    d = edgePosDart Γ ⟨d.edge, Γ.mem_edgeFinset.mpr d.edge_mem⟩ :=
  (existsUnique_posDart Γ ⟨d.edge, Γ.mem_edgeFinset.mpr d.edge_mem⟩).choose_spec.2 d ⟨rfl, hlt⟩

/-- Canonical additive equivalence between `SkewChain Γ R` and functions `Γ.edgeFinset → R`,
orienting each undirected edge positively along `Fintype.equivFin V`. -/
noncomputable def skewChainEquivEdgeFun (R : Type*) [AddCommGroup R] :
    SkewChain Γ R ≃+ (Γ.edgeFinset → R) where
  toFun c e := (c : Γ.Dart → R) (edgePosDart Γ e)
  invFun f :=
    ⟨fun d ↦ if Fintype.equivFin V d.fst < Fintype.equivFin V d.snd
        then f ⟨d.edge, Γ.mem_edgeFinset.mpr d.edge_mem⟩
        else -f ⟨d.edge, Γ.mem_edgeFinset.mpr d.edge_mem⟩, fun d ↦ by
      dsimp only
      have hne : Fintype.equivFin V d.fst ≠ Fintype.equivFin V d.snd :=
        (Fintype.equivFin V).injective.ne d.fst_ne_snd
      have hed : (⟨d.symm.edge, Γ.mem_edgeFinset.mpr d.symm.edge_mem⟩ : Γ.edgeFinset) =
          ⟨d.edge, Γ.mem_edgeFinset.mpr d.edge_mem⟩ := Subtype.ext d.edge_symm
      rw [d.fst_symm, dart_snd_symm, hed]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hnlt : ¬Fintype.equivFin V d.snd < Fintype.equivFin V d.fst :=
          not_lt.mpr (le_of_lt hlt)
        simp [hlt, hnlt]
      · have hnlt : ¬Fintype.equivFin V d.fst < Fintype.equivFin V d.snd :=
          not_lt.mpr (le_of_lt hgt)
        simp [hgt, hnlt]⟩
  left_inv c := by
    ext d
    dsimp only [instCoeFunSkewChain]
    have hne : Fintype.equivFin V d.fst ≠ Fintype.equivFin V d.snd :=
      (Fintype.equivFin V).injective.ne d.fst_ne_snd
    split_ifs with hlt
    · exact congrArg (c : Γ.Dart → R) (eq_edgePosDart_of_lt Γ d hlt).symm
    · have hlt' : Fintype.equivFin V d.symm.fst < Fintype.equivFin V d.symm.snd :=
        lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      have hsymm := eq_edgePosDart_of_lt Γ d.symm hlt'
      have hed : (⟨d.symm.edge, Γ.mem_edgeFinset.mpr d.symm.edge_mem⟩ : Γ.edgeFinset) =
          ⟨d.edge, Γ.mem_edgeFinset.mpr d.edge_mem⟩ := Subtype.ext d.edge_symm
      rw [hed] at hsymm
      rw [← hsymm, skewChain_apply_symm, neg_neg]
  right_inv f := by
    ext e
    have hlt := edgePosDart_lt Γ e
    have hed : (⟨(edgePosDart Γ e).edge, Γ.mem_edgeFinset.mpr (edgePosDart Γ e).edge_mem⟩ :
        Γ.edgeFinset) = e := Subtype.ext (edgePosDart_edge Γ e)
    dsimp only
    simp [hlt, hed]
  map_add' _ _ := rfl

/-- Exact `Nat.card` of `SkewChain Γ (ZMod m)` on a finite graph: `m ^ |E(Γ)|`. -/
theorem natCard_skewChain_zmod (m : ℕ) [NeZero m] :
    Nat.card (SkewChain Γ (ZMod m)) = m ^ Γ.edgeFinset.card := by
  rw [Nat.card_congr (skewChainEquivEdgeFun Γ (ZMod m)).toEquiv, Nat.card_fun,
    Nat.card_eq_fintype_card, ZMod.card, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Exact `Fintype.card` of `SkewChain Γ (ZMod m)` on a finite graph: `m ^ |E(Γ)|`. -/
theorem card_skewChain_zmod [DecidableEq V] (m : ℕ) [NeZero m] :
    Fintype.card (SkewChain Γ (ZMod m)) = m ^ Γ.edgeFinset.card := by
  rw [← Nat.card_eq_fintype_card, natCard_skewChain_zmod]

variable {Γ}

variable (V) in
/-- The additive subgroup `{ f : V → R | ∑ x, f x = 0 }` of zero-sum functions on `V`. -/
def zeroSumSubgroup (R : Type*) [AddCommGroup R] : AddSubgroup (V → R) where
  carrier := { f | ∑ x : V, f x = 0 }
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change (∑ x : V, (a x + b x)) = 0; rw [Finset.sum_add_distrib, ha, hb, add_zero]
  neg_mem' {a} ha := by
    change (∑ x : V, -a x) = 0; rw [Finset.sum_neg_distrib, ha, neg_zero]

@[simp] lemma mem_zeroSumSubgroup_iff {R : Type*} [AddCommGroup R] {f : V → R} :
    f ∈ zeroSumSubgroup V R ↔ ∑ x : V, f x = 0 := Iff.rfl

/-- On a connected finite graph over any commutative ring `R`, the range of `skewBoundary Γ R`
is precisely the hyperplane `zeroSumSubgroup V R` of zero-sum vertex functions. -/
theorem range_skewBoundary_eq_of_connected [DecidableEq V] {R : Type*} [CommRing R]
    (hconn : Γ.Connected) :
    (skewBoundary Γ R).range = zeroSumSubgroup V R := by
  ext f
  rw [AddMonoidHom.mem_range, mem_zeroSumSubgroup_iff]
  refine ⟨fun ⟨c, hc⟩ ↦ hc ▸ sum_skewBoundary c, fun hf ↦ ?_⟩
  obtain ⟨v₀⟩ := hconn.nonempty
  let q : ∀ x : V, Γ.Walk v₀ x := fun x ↦ (hconn v₀ x).some
  refine ⟨∑ x : V, skewChainScale (f x) (walkSkewChain R (q x)), ?_⟩
  ext y
  rw [map_sum, Finset.sum_apply]
  simp only [skewBoundary_skewChainScale, skewBoundary_walkSkewChain, Pi.sub_apply,
    Pi.single_apply, mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hf, zero_mul, sub_zero]
  simp

/-- Additive equivalence between `zeroSumSubgroup V R` and unconstrained functions
`{ x : V // x ≠ v₀ } → R`. -/
def zeroSumFunEquiv [DecidableEq V] (R : Type*) [AddCommGroup R] (v₀ : V) :
    zeroSumSubgroup V R ≃+ ({ x : V // x ≠ v₀ } → R) where
  toFun f x := f.val x.val
  invFun g :=
    ⟨fun x ↦ if h : x = v₀ then -∑ y : { y : V // y ≠ v₀ }, g y else g ⟨x, h⟩, by
      rw [mem_zeroSumSubgroup_iff, ← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)]
      simp only [↓reduceDIte]
      have herase : (∑ x ∈ Finset.univ.erase v₀,
          if h : x = v₀ then -∑ y : { y : V // y ≠ v₀ }, g y else g ⟨x, h⟩) =
          ∑ y : { y : V // y ≠ v₀ }, g y :=
        Finset.sum_bij (fun x hx ↦ ⟨x, (Finset.mem_erase.mp hx).1⟩) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun ⟨y, hy⟩ _ ↦ ⟨y, Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩, rfl⟩)
          (fun x hx ↦ by simp [(Finset.mem_erase.mp hx).1])
      rw [herase, neg_add_cancel]⟩
  left_inv f := by
    ext x
    by_cases hx : x = v₀
    · subst hx; simp only [↓reduceDIte]
      have htot : ∑ y : V, f.val y = 0 := f.property
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)] at htot
      have herase : (∑ y ∈ Finset.univ.erase x, f.val y) = ∑ y : { y : V // y ≠ x }, f.val y.val :=
        Finset.sum_bij (fun y hy ↦ ⟨y, (Finset.mem_erase.mp hy).1⟩) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun ⟨y, hy⟩ _ ↦ ⟨y, Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩, rfl⟩) (fun _ _ ↦ rfl)
      rw [herase] at htot
      exact (eq_neg_of_add_eq_zero_left htot).symm
    · simp [hx]
  right_inv g := by ext ⟨x, hx⟩; simp [hx]
  map_add' _ _ := rfl

/-- Exact `Nat.card` of the cycle group `(skewBoundary Γ (ZMod m)).ker` on a connected finite
graph: `m ^ (|E(Γ)| + 1 - |V|)`. -/
theorem natCard_ker_skewBoundary_zmod [DecidableEq V] (hconn : Γ.Connected) (m : ℕ) [NeZero m] :
    Nat.card (skewBoundary Γ (ZMod m)).ker =
      m ^ (Γ.edgeFinset.card + 1 - Fintype.card V) := by
  obtain ⟨v₀⟩ := hconn.nonempty
  have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
    (skewBoundary Γ (ZMod m)).ker
  have hquot : Nat.card (SkewChain Γ (ZMod m) ⧸ (skewBoundary Γ (ZMod m)).ker) =
      Nat.card (skewBoundary Γ (ZMod m)).range :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (skewBoundary Γ (ZMod m))).toEquiv
  have hsub_card : Fintype.card { x : V // x ≠ v₀ } = Fintype.card V - 1 := by
    have he : { x : V // x ≠ v₀ } ≃ (Finset.univ.erase v₀ : Finset V) :=
      { toFun := fun x ↦ ⟨x.val, Finset.mem_erase.mpr ⟨x.property, Finset.mem_univ x.val⟩⟩
        invFun := fun x ↦ ⟨x.val, (Finset.mem_erase.mp x.property).1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr he, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ v₀),
      Finset.card_univ]
  have hrange_card : Nat.card (skewBoundary Γ (ZMod m)).range = m ^ (Fintype.card V - 1) := by
    rw [range_skewBoundary_eq_of_connected hconn,
      Nat.card_congr (zeroSumFunEquiv (ZMod m) v₀).toEquiv, Nat.card_fun,
      Nat.card_eq_fintype_card, ZMod.card, Nat.card_eq_fintype_card, hsub_card]
  rw [natCard_skewChain_zmod, hquot, hrange_card] at hlag
  have hv_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
  have hve : Fintype.card V ≤ Γ.edgeFinset.card + 1 := by
    have h := hconn.card_vert_le_card_edgeSet_add_one
    rwa [Nat.card_eq_fintype_card, ← Γ.coe_edgeFinset, Nat.card_coe_set_eq,
      Set.ncard_coe_finset] at h
  have hexp : Γ.edgeFinset.card =
      (Fintype.card V - 1) + (Γ.edgeFinset.card + 1 - Fintype.card V) := by omega
  rw [hexp, pow_add] at hlag
  exact Nat.mul_left_cancel (pow_pos (Nat.pos_of_ne_zero (NeZero.ne m)) _) hlag.symm

/-- Exact `Fintype.card` of `(skewBoundary Γ (ZMod m)).ker` on a connected finite graph. -/
theorem card_ker_skewBoundary_zmod [DecidableEq V] (hconn : Γ.Connected) (m : ℕ) [NeZero m] :
    Fintype.card (skewBoundary Γ (ZMod m)).ker =
      m ^ (Γ.edgeFinset.card + 1 - Fintype.card V) := by
  rw [← Nat.card_eq_fintype_card, natCard_ker_skewBoundary_zmod hconn m]

end SkewChainCardinality

/-! ### 3. The Homological `ZMod m`-Cover: Strong Covering, Cardinality, and Connectedness -/

section HomologicalCover

variable {V : Type*} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V) [DecidableRel Γ.Adj]

/-- Vertex type of the homological `ZMod m`-cover of `Γ` rooted at `v₀`: pairs `(u, a)` with
`u : V` and `a : SkewChain Γ (ZMod m)` satisfying
`skewBoundary a = Pi.single u 1 - Pi.single v₀ 1`. -/
abbrev HomologicalCoverVert (m : ℕ) (v₀ : V) : Type _ :=
  { p : V × SkewChain Γ (ZMod m) //
    skewBoundary Γ (ZMod m) p.2 = Pi.single p.1 1 - Pi.single v₀ 1 }

/-- Canonical basepoint lift `(v₀, 0)` in `Γ.HomologicalCoverVert m v₀`. -/
def homologicalCoverBasepoint (m : ℕ) (v₀ : V) : Γ.HomologicalCoverVert m v₀ :=
  ⟨(v₀, 0), by simp⟩

/-- Canonical base-vertex projection `π : Γ.HomologicalCoverVert m v₀ → V`. -/
def homologicalCoverProj (m : ℕ) (v₀ : V) (p : Γ.HomologicalCoverVert m v₀) : V :=
  p.val.1

/-- Definitional expansion of `SimpleGraph.homologicalCoverProj`. -/
lemma homologicalCoverProj_def (m : ℕ) (v₀ : V) (p : Γ.HomologicalCoverVert m v₀) :
    Γ.homologicalCoverProj m v₀ p = p.val.1 := rfl

@[simp, grind =] lemma homologicalCoverProj_mk {m : ℕ} {v₀ u : V} {a : SkewChain Γ (ZMod m)}
    (ha : skewBoundary Γ (ZMod m) a = Pi.single u 1 - Pi.single v₀ 1) :
    Γ.homologicalCoverProj m v₀ ⟨(u, a), ha⟩ = u := rfl

@[simp, grind =] lemma homologicalCoverProj_basepoint (m : ℕ) (v₀ : V) :
    Γ.homologicalCoverProj m v₀ (Γ.homologicalCoverBasepoint m v₀) = v₀ := rfl

@[simp] lemma homologicalCoverBasepoint_fst (m : ℕ) (v₀ : V) :
    (Γ.homologicalCoverBasepoint m v₀).val.1 = v₀ := rfl

@[simp] lemma homologicalCoverBasepoint_snd (m : ℕ) (v₀ : V) :
    (Γ.homologicalCoverBasepoint m v₀).val.2 = 0 := rfl

variable {Γ} in
/-- Boundary identity satisfied by the chain coordinate of any vertex of the homological cover. -/
theorem HomologicalCoverVert.skewBoundary_snd {m : ℕ} {v₀ : V}
    (p : Γ.HomologicalCoverVert m v₀) :
    skewBoundary Γ (ZMod m) p.val.2 = Pi.single p.val.1 1 - Pi.single v₀ 1 := p.property

variable {Γ} in
/-- Two vertices of `Γ.HomologicalCoverVert m v₀` are equal iff their base vertices and chain
coordinates agree. -/
theorem HomologicalCoverVert.ext {m : ℕ} {v₀ : V}
    {p q : Γ.HomologicalCoverVert m v₀} (h₁ : p.val.1 = q.val.1) (h₂ : p.val.2 = q.val.2) :
    p = q := Subtype.ext (Prod.ext h₁ h₂)

/-- Finite enumeration of `Γ.HomologicalCoverVert m v₀` for `m ≠ 0`. -/
instance instFintypeHomologicalCoverVert (m : ℕ) [NeZero m] (v₀ : V) :
    Fintype (Γ.HomologicalCoverVert m v₀) :=
  let _ : DecidableEq (V → ZMod m) :=
    fun f g ↦ decidable_of_iff (∀ x : V, f x = g x) funext_iff.symm
  Subtype.fintype (fun p : V × SkewChain Γ (ZMod m) ↦
    skewBoundary Γ (ZMod m) p.2 = Pi.single p.1 1 - Pi.single v₀ 1)

/-- The homological `ZMod m`-cover of `Γ` rooted at `v₀`: two vertices `(u, a)` and `(w, b)` are
adjacent iff `h : Γ.Adj u w` and `b = a + dartSkewChain Γ (ZMod m) ⟨(u, w), h⟩`. -/
def homologicalCover (m : ℕ) (v₀ : V) : SimpleGraph (Γ.HomologicalCoverVert m v₀) where
  Adj p q := ∃ h : Γ.Adj p.val.1 q.val.1,
    q.val.2 = p.val.2 + dartSkewChain Γ (ZMod m) ⟨(p.val.1, q.val.1), h⟩
  symm := ⟨fun p q ⟨h, hq⟩ ↦ by
    refine ⟨h.symm, ?_⟩
    have hsymm :
        (⟨(q.val.1, p.val.1), h.symm⟩ : Γ.Dart) = (⟨(p.val.1, q.val.1), h⟩ : Γ.Dart).symm := rfl
    rw [hsymm, dartSkewChain_symm, hq]
    abel⟩
  loopless := ⟨fun p ⟨h, _⟩ ↦ Γ.loopless.irrefl p.val.1 h⟩

/-- Definitional expansion of adjacency in `SimpleGraph.homologicalCover`. -/
lemma homologicalCover_def (m : ℕ) (v₀ : V) (p q : Γ.HomologicalCoverVert m v₀) :
    (Γ.homologicalCover m v₀).Adj p q =
      (∃ h : Γ.Adj p.val.1 q.val.1,
        q.val.2 = p.val.2 + dartSkewChain Γ (ZMod m) ⟨(p.val.1, q.val.1), h⟩) := rfl

/-- Adjacency characterization in `Γ.homologicalCover m v₀`. -/
@[simp, grind =]
theorem homologicalCover_adj {m : ℕ} {v₀ : V} {p q : Γ.HomologicalCoverVert m v₀} :
    (Γ.homologicalCover m v₀).Adj p q ↔
      ∃ h : Γ.Adj p.val.1 q.val.1,
        q.val.2 = p.val.2 + dartSkewChain Γ (ZMod m) ⟨(p.val.1, q.val.1), h⟩ := Iff.rfl

/-- Decidable adjacency on `Γ.homologicalCover m v₀`. -/
instance instDecidableRelHomologicalCoverAdj (m : ℕ) (v₀ : V) :
    DecidableRel (Γ.homologicalCover m v₀).Adj :=
  fun p q ↦ decidable_of_iff
    (if h : Γ.Adj p.val.1 q.val.1
      then q.val.2 = p.val.2 + dartSkewChain Γ (ZMod m) ⟨(p.val.1, q.val.1), h⟩ else False)
    (by by_cases h : Γ.Adj p.val.1 q.val.1 <;> simp [h])

/-- Step lift of a base edge `h : Γ.Adj p.1.1 u` starting at `p : Γ.HomologicalCoverVert m v₀`. -/
def homologicalCoverStep {m : ℕ} {v₀ : V} (p : Γ.HomologicalCoverVert m v₀) {u : V}
    (h : Γ.Adj p.val.1 u) : Γ.HomologicalCoverVert m v₀ :=
  ⟨(u, p.val.2 + dartSkewChain Γ (ZMod m) ⟨(p.val.1, u), h⟩), by
    rw [map_add, p.skewBoundary_snd, skewBoundary_dartSkewChain]; dsimp only; abel⟩

@[simp] lemma homologicalCoverStep_fst {m : ℕ} {v₀ : V} (p : Γ.HomologicalCoverVert m v₀) {u : V}
    (h : Γ.Adj p.val.1 u) : (Γ.homologicalCoverStep p h).val.1 = u := rfl

@[simp] lemma homologicalCoverStep_snd {m : ℕ} {v₀ : V} (p : Γ.HomologicalCoverVert m v₀) {u : V}
    (h : Γ.Adj p.val.1 u) :
    (Γ.homologicalCoverStep p h).val.2 = p.val.2 + dartSkewChain Γ (ZMod m) ⟨(p.val.1, u), h⟩ := rfl

@[simp] lemma homologicalCoverProj_step {m : ℕ} {v₀ : V} (p : Γ.HomologicalCoverVert m v₀) {u : V}
    (h : Γ.Adj p.val.1 u) : Γ.homologicalCoverProj m v₀ (Γ.homologicalCoverStep p h) = u := rfl

lemma homologicalCover_adj_step {m : ℕ} {v₀ : V} (p : Γ.HomologicalCoverVert m v₀) {u : V}
    (h : Γ.Adj p.val.1 u) : (Γ.homologicalCover m v₀).Adj p (Γ.homologicalCoverStep p h) := ⟨h, rfl⟩

/-- The canonical projection `homologicalCoverProj` is a strong covering map from
`Γ.homologicalCover m v₀` onto `Γ`. -/
theorem isStrongCovering_homologicalCoverProj (m : ℕ) (v₀ : V) :
    PaperLib.SimpleGraph.IsStrongCovering (Γ.homologicalCover m v₀) Γ
      (Γ.homologicalCoverProj m v₀) := by
  refine ⟨fun p q ⟨hadj, _⟩ ↦ hadj, fun p u hadj ↦
    ⟨Γ.homologicalCoverStep p hadj, ⟨Γ.homologicalCover_adj_step p hadj, rfl⟩, ?_⟩⟩
  rintro q ⟨⟨_, hq⟩, hproj⟩
  change q.val.1 = u at hproj
  refine HomologicalCoverVert.ext hproj ?_
  subst hproj; exact hq

/-- Canonical bijection between the neighbor set of `p` in `Γ.homologicalCover m v₀` and the
neighbor set of `p.1.1` in `Γ`. -/
def homologicalCoverNeighborEquiv (m : ℕ) (v₀ : V) (p : Γ.HomologicalCoverVert m v₀) :
    (Γ.homologicalCover m v₀).neighborSet p ≃ Γ.neighborSet p.val.1 where
  toFun w := ⟨w.val.val.1, w.property.choose⟩
  invFun u := ⟨Γ.homologicalCoverStep p u.property, Γ.homologicalCover_adj_step p u.property⟩
  left_inv := fun ⟨_, _, hq⟩ ↦ Subtype.ext (HomologicalCoverVert.ext rfl hq.symm)
  right_inv _ := rfl

@[simp, grind =] lemma homologicalCoverNeighborEquiv_apply_coe (m : ℕ) (v₀ : V)
    (p : Γ.HomologicalCoverVert m v₀) (w : (Γ.homologicalCover m v₀).neighborSet p) :
    (Γ.homologicalCoverNeighborEquiv m v₀ p w : V) = w.val.val.1 := rfl

@[simp, grind =] lemma homologicalCoverNeighborEquiv_symm_apply_coe (m : ℕ) (v₀ : V)
    (p : Γ.HomologicalCoverVert m v₀) (u : Γ.neighborSet p.val.1) :
    ((Γ.homologicalCoverNeighborEquiv m v₀ p).symm u : Γ.HomologicalCoverVert m v₀) =
      Γ.homologicalCoverStep p u.property := rfl

variable {Γ}

/-- Regularity of degree `n` lifts from `Γ` to `Γ.homologicalCover m v₀`. -/
theorem IsRegularOfDegree.homologicalCover {m n : ℕ} [NeZero m] {v₀ : V}
    (hreg : Γ.IsRegularOfDegree n) :
    (Γ.homologicalCover m v₀).IsRegularOfDegree n := fun p ↦ by
  rw [← card_neighborSet_eq_degree, Fintype.card_congr (Γ.homologicalCoverNeighborEquiv m v₀ p),
    card_neighborSet_eq_degree, hreg p.val.1]

/-- Equivalence between the fibre over `u : V` in `Γ.HomologicalCoverVert m v₀` and the cycle
group `(skewBoundary Γ (ZMod m)).ker` when `Γ` is connected. -/
noncomputable def homologicalCoverFibreEquiv (hconn : Γ.Connected) (m : ℕ) (v₀ u : V) :
    { p : Γ.HomologicalCoverVert m v₀ // Γ.homologicalCoverProj m v₀ p = u } ≃
      (skewBoundary Γ (ZMod m)).ker :=
  let q : Γ.Walk v₀ u := (hconn v₀ u).some
  { toFun := fun p ↦ ⟨p.val.val.2 - walkSkewChain (ZMod m) q, by
      rw [AddMonoidHom.mem_ker, map_sub, p.val.skewBoundary_snd, skewBoundary_walkSkewChain]
      have hp : p.val.val.1 = u := p.property
      rw [hp, sub_self]⟩
    invFun := fun k ↦ ⟨⟨(u, k.val + walkSkewChain (ZMod m) q), by
      rw [map_add, AddMonoidHom.mem_ker.mp k.property, zero_add, skewBoundary_walkSkewChain]⟩, rfl⟩
    left_inv := fun p ↦ Subtype.ext (HomologicalCoverVert.ext p.property.symm (sub_add_cancel _ _))
    right_inv := fun k ↦ Subtype.ext (add_sub_cancel_right _ _) }

/-- Exact `Nat.card` of `Γ.HomologicalCoverVert m v₀` on a connected finite graph:
`Nat.card V * m ^ (|E(Γ)| + 1 - |V|)`. -/
theorem natCard_homologicalCoverVert (hconn : Γ.Connected) (m : ℕ) [NeZero m] (v₀ : V) :
    Nat.card (Γ.HomologicalCoverVert m v₀) =
      Nat.card V * m ^ (Γ.edgeFinset.card + 1 - Fintype.card V) := by
  have heq : Γ.HomologicalCoverVert m v₀ ≃
      (Σ u : V, { p : Γ.HomologicalCoverVert m v₀ // Γ.homologicalCoverProj m v₀ p = u }) :=
    (Equiv.sigmaFiberEquiv (Γ.homologicalCoverProj m v₀)).symm
  have hprod : (Σ u : V, { p : Γ.HomologicalCoverVert m v₀ // Γ.homologicalCoverProj m v₀ p = u }) ≃
      V × (skewBoundary Γ (ZMod m)).ker :=
    (Equiv.sigmaCongrRight fun u ↦ homologicalCoverFibreEquiv hconn m v₀ u).trans
      (Equiv.sigmaEquivProd V (skewBoundary Γ (ZMod m)).ker)
  rw [Nat.card_congr (heq.trans hprod), Nat.card_prod, natCard_ker_skewBoundary_zmod hconn m]

/-- Exact `Fintype.card` of `Γ.HomologicalCoverVert m v₀` on a connected finite graph:
`Fintype.card V * m ^ (|E(Γ)| + 1 - |V|)`. -/
theorem card_homologicalCoverVert (hconn : Γ.Connected) (m : ℕ) [NeZero m] (v₀ : V) :
    Fintype.card (Γ.HomologicalCoverVert m v₀) =
      Fintype.card V * m ^ (Γ.edgeFinset.card + 1 - Fintype.card V) := by
  rw [← Nat.card_eq_fintype_card, natCard_homologicalCoverVert hconn m v₀,
    Nat.card_eq_fintype_card]

/-- Exact edge count of `Γ.homologicalCover m v₀` on a connected finite graph:
`|E(Γ)| * m ^ (|E(Γ)| + 1 - |V|)`. -/
theorem card_edgeFinset_homologicalCover (hconn : Γ.Connected) (m : ℕ) [NeZero m] (v₀ : V) :
    (Γ.homologicalCover m v₀).edgeFinset.card =
      Γ.edgeFinset.card * m ^ (Γ.edgeFinset.card + 1 - Fintype.card V) := by
  have hdeg : ∀ p : Γ.HomologicalCoverVert m v₀,
      (Γ.homologicalCover m v₀).degree p = Γ.degree p.val.1 := fun p ↦ by
    rw [← card_neighborSet_eq_degree, Fintype.card_congr (Γ.homologicalCoverNeighborEquiv m v₀ p),
      card_neighborSet_eq_degree]
  have hsum : (∑ p : Γ.HomologicalCoverVert m v₀, (Γ.homologicalCover m v₀).degree p) =
      (m ^ (Γ.edgeFinset.card + 1 - Fintype.card V)) * ∑ u : V, Γ.degree u := by
    simp_rw [hdeg]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Γ.homologicalCoverProj m v₀)
      (fun _ _ ↦ Finset.mem_univ _)]
    have hfib_card : ∀ u : V,
        (Finset.univ.filter (fun p : Γ.HomologicalCoverVert m v₀ ↦
          Γ.homologicalCoverProj m v₀ p = u)).card =
          m ^ (Γ.edgeFinset.card + 1 - Fintype.card V) := fun u ↦ by
      rw [← Fintype.card_coe]
      have he : { p : Γ.HomologicalCoverVert m v₀ //
          p ∈ Finset.univ.filter (fun p ↦ Γ.homologicalCoverProj m v₀ p = u) } ≃
          (skewBoundary Γ (ZMod m)).ker :=
        (Equiv.subtypeEquivRight (by simp)).trans (homologicalCoverFibreEquiv hconn m v₀ u)
      rw [Fintype.card_congr he, card_ker_skewBoundary_zmod hconn m]
    have hterm : ∀ u : V, (∑ p ∈ Finset.univ.filter (fun p : Γ.HomologicalCoverVert m v₀ ↦
        Γ.homologicalCoverProj m v₀ p = u), Γ.degree p.val.1) =
        (m ^ (Γ.edgeFinset.card + 1 - Fintype.card V)) * Γ.degree u := fun u ↦ by
      have hc : ∀ p ∈ Finset.univ.filter (fun p : Γ.HomologicalCoverVert m v₀ ↦
          Γ.homologicalCoverProj m v₀ p = u), Γ.degree p.val.1 = Γ.degree u := fun p hp ↦ by
        have hp' : p.val.1 = u := (Finset.mem_filter.mp hp).2; rw [hp']
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, hfib_card u]
    simp_rw [hterm, ← Finset.mul_sum]
  have htwo : 2 * (Γ.homologicalCover m v₀).edgeFinset.card =
      2 * (Γ.edgeFinset.card * m ^ (Γ.edgeFinset.card + 1 - Fintype.card V)) := by
    rw [← (Γ.homologicalCover m v₀).sum_degrees_eq_twice_card_edges, hsum,
      Γ.sum_degrees_eq_twice_card_edges]; ring
  exact Nat.mul_left_cancel Nat.zero_lt_two htwo

/-- Endpoint in `Γ.HomologicalCoverVert m v₀` obtained by lifting a base walk `q : Γ.Walk p.1.1 v`
starting from `p`. -/
def homologicalCoverWalkEnd {m : ℕ} {v₀ v : V} (p : Γ.HomologicalCoverVert m v₀)
    (q : Γ.Walk p.val.1 v) : Γ.HomologicalCoverVert m v₀ :=
  ⟨(v, p.val.2 + walkSkewChain (ZMod m) q), by
    rw [map_add, p.skewBoundary_snd, skewBoundary_walkSkewChain]
    abel⟩

@[simp] lemma homologicalCoverWalkEnd_fst {m : ℕ} {v₀ v : V} (p : Γ.HomologicalCoverVert m v₀)
    (q : Γ.Walk p.val.1 v) : (homologicalCoverWalkEnd p q).val.1 = v := rfl

@[simp] lemma homologicalCoverWalkEnd_snd {m : ℕ} {v₀ v : V} (p : Γ.HomologicalCoverVert m v₀)
    (q : Γ.Walk p.val.1 v) :
    (homologicalCoverWalkEnd p q).val.2 = p.val.2 + walkSkewChain (ZMod m) q := rfl

/-- Every vertex `p` in `Γ.homologicalCover m v₀` reaches `homologicalCoverWalkEnd p q` along the
lift of any base walk `q : Γ.Walk p.1.1 v`. -/
theorem reachable_homologicalCoverWalkEnd {m : ℕ} {v₀ : V} :
    ∀ {u v : V} (q : Γ.Walk u v) (p : Γ.HomologicalCoverVert m v₀) (hp : p.val.1 = u),
      (Γ.homologicalCover m v₀).Reachable p (homologicalCoverWalkEnd p (q.copy hp.symm rfl))
  | _, _, .nil, p, hp => by
    subst hp
    have heq : homologicalCoverWalkEnd p (.nil : Γ.Walk p.val.1 p.val.1) = p := by
      refine HomologicalCoverVert.ext rfl ?_
      change p.val.2 + walkSkewChain (ZMod m) (.nil : Γ.Walk p.val.1 p.val.1) = p.val.2
      simp
    simp [heq]
  | u, v, .cons (v := w) h q', p, hp => by
    subst hp
    let p₁ := Γ.homologicalCoverStep p h
    have hstep : (Γ.homologicalCover m v₀).Reachable p p₁ :=
      (Γ.homologicalCover_adj_step p h).reachable
    have ih : (Γ.homologicalCover m v₀).Reachable p₁ (homologicalCoverWalkEnd p₁ q') :=
      reachable_homologicalCoverWalkEnd q' p₁ rfl
    have heq : homologicalCoverWalkEnd p₁ q' = homologicalCoverWalkEnd p (.cons h q') := by
      refine HomologicalCoverVert.ext rfl ?_
      change (p.val.2 + dartSkewChain Γ (ZMod m) ⟨(p.val.1, w), h⟩) + walkSkewChain (ZMod m) q' =
        p.val.2 + walkSkewChain (ZMod m) (.cons h q')
      rw [walkSkewChain_cons, add_assoc]
    exact hstep.trans (heq ▸ ih)

private lemma skewChain_eq_sum_posDarts {m : ℕ} (c : SkewChain Γ (ZMod m)) :
    c = ∑ d ∈ Finset.univ.filter
        (fun d : Γ.Dart ↦ Fintype.equivFin V d.fst < Fintype.equivFin V d.snd),
      skewChainScale ((c : Γ.Dart → ZMod m) d) (dartSkewChain Γ (ZMod m) d) := by
  let ord := Fintype.equivFin V
  ext d₀
  rw [skewChain_sum_apply]
  have hne : ord d₀.fst ≠ ord d₀.snd := ord.injective.ne d₀.fst_ne_snd
  by_cases hlt : ord d₀.fst < ord d₀.snd
  · rw [Finset.sum_eq_single d₀]
    · simp [d₀.symm_ne.symm]
    · intro d hd hdne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      have hdsymm : d₀ ≠ d.symm := fun heq ↦ by
        rw [heq] at hlt
        exact absurd (lt_trans hd hlt) (lt_irrefl _)
      simp [hdne.symm, hdsymm]
    · intro hd₀
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ d₀, hlt⟩) hd₀
  · have hlt' : ord d₀.symm.fst < ord d₀.symm.snd :=
      lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    rw [Finset.sum_eq_single d₀.symm]
    · have hne_self : d₀ ≠ d₀.symm := d₀.symm_ne.symm
      simp [hne_self, skewChain_apply_symm]
    · intro d hd hdne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      have hd₀_ne : d₀ ≠ d := fun heq ↦ hlt (heq ▸ hd)
      have hdsymm : d₀ ≠ d.symm := fun heq ↦ hdne (by simpa using congrArg Dart.symm heq.symm)
      simp [hd₀_ne, hdsymm]
    · intro hd₀
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ d₀.symm, hlt'⟩) hd₀

/-- On a connected finite graph, every cycle `c ∈ (skewBoundary Γ (ZMod m)).ker` is realized as
`walkSkewChain (ZMod m) w` for some closed walk `w : Γ.Walk v₀ v₀` (for every `m : ℕ`). -/
theorem exists_closed_walk_walkSkewChain_eq_of_mem_ker (hconn : Γ.Connected) (m : ℕ) (v₀ : V)
    {c : SkewChain Γ (ZMod m)} (hc : c ∈ (skewBoundary Γ (ZMod m)).ker) :
    ∃ w : Γ.Walk v₀ v₀, walkSkewChain (ZMod m) w = c := by
  let H : AddSubgroup (SkewChain Γ (ZMod m)) :=
    { carrier := { a | ∃ w : Γ.Walk v₀ v₀, walkSkewChain (ZMod m) w = a }
      zero_mem' := ⟨.nil, walkSkewChain_nil (ZMod m) v₀⟩
      add_mem' := fun ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ↦
        ⟨w₁.append w₂, by rw [walkSkewChain_append, hw₁, hw₂]⟩
      neg_mem' := fun ⟨w, hw⟩ ↦ ⟨w.reverse, by rw [walkSkewChain_reverse, hw]⟩ }
  change c ∈ H
  let p : ∀ x : V, Γ.Walk v₀ x := fun x ↦ (hconn v₀ x).some
  let loop : Γ.Dart → Γ.Walk v₀ v₀ := fun d ↦
    ((p d.fst).append (.cons d.adj .nil)).append (p d.snd).reverse
  have hloop_mem : ∀ d : Γ.Dart, walkSkewChain (ZMod m) (loop d) ∈ H := fun d ↦ ⟨loop d, rfl⟩
  have hdart_eq : ∀ d : Γ.Dart, dartSkewChain Γ (ZMod m) d =
      walkSkewChain (ZMod m) (loop d) +
        (walkSkewChain (ZMod m) (p d.snd) - walkSkewChain (ZMod m) (p d.fst)) := fun d ↦ by
    simp only [loop, walkSkewChain_append, walkSkewChain_cons, walkSkewChain_nil,
      walkSkewChain_reverse]
    abel
  let ord := Fintype.equivFin V
  let posDarts := Finset.univ.filter (fun d : Γ.Dart ↦ ord d.fst < ord d.snd)
  have hc_decomp : c = (∑ d ∈ posDarts,
        skewChainScale ((c : Γ.Dart → ZMod m) d) (walkSkewChain (ZMod m) (loop d))) +
      ∑ d ∈ posDarts,
        (skewChainScale ((c : Γ.Dart → ZMod m) d) (walkSkewChain (ZMod m) (p d.snd)) -
          skewChainScale ((c : Γ.Dart → ZMod m) d) (walkSkewChain (ZMod m) (p d.fst))) := by
    conv_lhs => rw [skewChain_eq_sum_posDarts c]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [hdart_eq d, map_add, map_sub]
  have htele : (∑ d ∈ posDarts,
        (skewChainScale ((c : Γ.Dart → ZMod m) d) (walkSkewChain (ZMod m) (p d.snd)) -
          skewChainScale ((c : Γ.Dart → ZMod m) d) (walkSkewChain (ZMod m) (p d.fst)))) =
      ∑ x : V, skewChainScale (skewBoundary Γ (ZMod m) c x) (walkSkewChain (ZMod m) (p x)) := by
    have hrew : ∀ d : Γ.Dart,
        skewChainScale ((c : Γ.Dart → ZMod m) d) (walkSkewChain (ZMod m) (p d.snd)) -
          skewChainScale ((c : Γ.Dart → ZMod m) d) (walkSkewChain (ZMod m) (p d.fst)) =
        skewChainScale ((c : Γ.Dart → ZMod m) d) (walkSkewChain (ZMod m) (p d.snd)) +
          skewChainScale ((c : Γ.Dart → ZMod m) d.symm)
            (walkSkewChain (ZMod m) (p d.symm.snd)) := fun d ↦ by
      rw [skewChain_apply_symm, skewChainScale_neg, dart_snd_symm, sub_eq_add_neg]
    simp_rw [hrew, Finset.sum_add_distrib]
    have hbij : (∑ d ∈ posDarts,
        skewChainScale ((c : Γ.Dart → ZMod m) d.symm)
          (walkSkewChain (ZMod m) (p d.symm.snd))) =
        ∑ d ∈ Finset.univ.filter (fun d : Γ.Dart ↦ ¬ord d.fst < ord d.snd),
          skewChainScale ((c : Γ.Dart → ZMod m) d) (walkSkewChain (ZMod m) (p d.snd)) := by
      refine Finset.sum_bij (fun d _ ↦ d.symm) ?_
        (fun _ _ _ _ h ↦ Dart.symm_involutive.injective h) ?_ (fun _ _ ↦ rfl)
      · intro d hd
        simp only [posDarts, Finset.mem_filter, Finset.mem_univ, true_and] at hd
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mpr (le_of_lt hd)⟩
      · intro d hd
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hd
        exact ⟨d.symm, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, lt_of_le_of_ne hd (ord.injective.ne d.snd_ne_fst)⟩, d.symm_symm⟩
    rw [hbij, Finset.sum_filter_add_sum_filter_not,
      ← Finset.sum_fiberwise_of_maps_to (g := fun d : Γ.Dart ↦ d.snd)
        (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hconst : ∀ d ∈ Finset.univ.filter (fun d : Γ.Dart ↦ d.snd = x),
        skewChainScale ((c : Γ.Dart → ZMod m) d) (walkSkewChain (ZMod m) (p d.snd)) =
          skewChainScale ((c : Γ.Dart → ZMod m) d) (walkSkewChain (ZMod m) (p x)) :=
      fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]
    rw [Finset.sum_congr rfl hconst, sum_skewChainScale, skewBoundary_apply]
  have hzero : (∑ x : V,
      skewChainScale (skewBoundary Γ (ZMod m) c x) (walkSkewChain (ZMod m) (p x))) = 0 := by
    rw [AddMonoidHom.mem_ker.mp hc]; simp
  rw [htele, hzero, add_zero] at hc_decomp
  rw [hc_decomp]
  refine H.sum_mem fun d _ ↦ ?_
  rw [skewChainScale_zmod_eq_zsmul]
  exact H.zsmul_mem (hloop_mem d) _

/-- When `Γ` is connected, its homological `ZMod m`-cover `Γ.homologicalCover m v₀` is connected
for every `m : ℕ` and basepoint `v₀ : V`. -/
theorem Connected.homologicalCover (hconn : Γ.Connected) (m : ℕ) (v₀ : V) :
    (Γ.homologicalCover m v₀).Connected := by
  have hreach : ∀ y : Γ.HomologicalCoverVert m v₀,
      (Γ.homologicalCover m v₀).Reachable (Γ.homologicalCoverBasepoint m v₀) y := fun y ↦ by
    let q : Γ.Walk v₀ y.val.1 := (hconn v₀ y.val.1).some
    have hk : y.val.2 - walkSkewChain (ZMod m) q ∈ (skewBoundary Γ (ZMod m)).ker := by
      rw [AddMonoidHom.mem_ker, map_sub, y.skewBoundary_snd, skewBoundary_walkSkewChain, sub_self]
    obtain ⟨w, hw⟩ := exists_closed_walk_walkSkewChain_eq_of_mem_ker hconn m v₀ hk
    let z := homologicalCoverWalkEnd (Γ.homologicalCoverBasepoint m v₀) w
    have hr₁ : (Γ.homologicalCover m v₀).Reachable (Γ.homologicalCoverBasepoint m v₀) z :=
      reachable_homologicalCoverWalkEnd w (Γ.homologicalCoverBasepoint m v₀) rfl
    have hr₂ : (Γ.homologicalCover m v₀).Reachable z (homologicalCoverWalkEnd z q) :=
      reachable_homologicalCoverWalkEnd q z rfl
    have hy : homologicalCoverWalkEnd z q = y := by
      refine HomologicalCoverVert.ext rfl ?_
      change (0 + walkSkewChain (ZMod m) w) + walkSkewChain (ZMod m) q = y.val.2
      rw [zero_add, hw, sub_add_cancel]
    exact hr₁.trans (hy ▸ hr₂)
  exact (connected_iff _).mpr
    ⟨fun x y ↦ (hreach x).symm.trans (hreach y), ⟨Γ.homologicalCoverBasepoint m v₀⟩⟩

/-! ### 4. Bipartiteness and Partition Lifting -/

/-- Bipartiteness with parts `(X, Y)` lifts along `homologicalCoverProj` to `Γ.homologicalCover`. -/
theorem IsBipartiteWith.homologicalCover {X Y : Set V} (hbip : Γ.IsBipartiteWith X Y)
    (m : ℕ) (v₀ : V) :
    (Γ.homologicalCover m v₀).IsBipartiteWith
      (Γ.homologicalCoverProj m v₀ ⁻¹' X) (Γ.homologicalCoverProj m v₀ ⁻¹' Y) where
  disjoint := hbip.disjoint.preimage (Γ.homologicalCoverProj m v₀)
  mem_of_adj := fun _ _ ⟨hadj, _⟩ ↦ hbip.mem_of_adj hadj

/-- Every homological cover of a bipartite graph is bipartite. -/
theorem IsBipartite.homologicalCover (hbip : Γ.IsBipartite) (m : ℕ) (v₀ : V) :
    (Γ.homologicalCover m v₀).IsBipartite := by
  obtain ⟨X, Y, hXY⟩ := isBipartite_iff_exists_isBipartiteWith.mp hbip
  exact isBipartite_iff_exists_isBipartiteWith.mpr ⟨_, _, hXY.homologicalCover m v₀⟩

/-- Unique-neighbor lifting into a lifted vertex subset: if `π p` has a unique neighbor in `S ⊆ V`,
then `p` has a unique neighbor in `π ⁻¹' S` in `Γ.homologicalCover m v₀`. -/
theorem existsUnique_mem_preimage_and_homologicalCover_adj {m : ℕ} {v₀ : V} {S : Set V}
    {p : Γ.HomologicalCoverVert m v₀}
    (h : ∃! y : V, y ∈ S ∧ Γ.Adj (Γ.homologicalCoverProj m v₀ p) y) :
    ∃! q : Γ.HomologicalCoverVert m v₀,
      q ∈ Γ.homologicalCoverProj m v₀ ⁻¹' S ∧ (Γ.homologicalCover m v₀).Adj p q := by
  obtain ⟨y, ⟨hyS, hadj⟩, hy_uniq⟩ := h
  obtain ⟨q, ⟨hpq, hπq⟩, hq_uniq⟩ :=
    (Γ.isStrongCovering_homologicalCoverProj m v₀).2 p y hadj
  refine ⟨q, ⟨by simpa [hπq] using hyS, hpq⟩, fun q' ⟨hq'S, hpq'⟩ ↦ ?_⟩
  have hπq' : Γ.homologicalCoverProj m v₀ q' = y :=
    hy_uniq (Γ.homologicalCoverProj m v₀ q') ⟨hq'S, hpq'.choose⟩
  exact hq_uniq q' ⟨hpq', hπq'⟩

end HomologicalCover

end SimpleGraph
