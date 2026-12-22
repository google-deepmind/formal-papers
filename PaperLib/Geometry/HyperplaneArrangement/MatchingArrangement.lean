/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperplaneArrangement.FiniteField
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Paths

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matching Arrangements of Simple Graphs and Proper Edge Weight Functions

Foundational theory of the matching hyperplane arrangement $\mathrm{MA}(G)$ of a finite simple graph
$G$ (Bolotnikov 2024), alternating edge sums along simple paths and even simple cycles, proper and
improper edge weight functions into an additive commutative group, and the finite-field reduction
bridge via Athanasiadis's method.

## Main declarations

- **Alternating sums & matching sequences**: `SimpleGraph.altEdgeSum`, `SimpleGraph.Walk.edgeSeq`,
  `SimpleGraph.IsMatchingSequence`, `SimpleGraph.IsImproperWeightFn`,
  `SimpleGraph.IsProperWeightFn`.
- **Normal vectors**: `SimpleGraph.matchingVec`, `SimpleGraph.matchingVecIdx`,
  `SimpleGraph.matchingVecIdx_ne_zero`, `SimpleGraph.intEqGcd_matchingVecIdx_eq_one`,
  `SimpleGraph.sum_intCast_mul_matchingVecIdx_eq_altEdgeSum`.
- **Matching arrangement & finite-field bridge**: `HyperplaneArrangement.matchingHyperplane`,
  `HyperplaneArrangement.matchingArrangement`,
  `HyperplaneArrangement.isRationalArrangement_matchingArrangement`,
  `HyperplaneArrangement.mem_modHyperplane_matchingHyperplane_iff`,
  `HyperplaneArrangement.mem_modComplement_matchingArrangement_iff_isProperWeightFn`,
  `HyperplaneArrangement.charPolySet_matchingArrangement_congr`,
  `HyperplaneArrangement.charPolySet_matchingArrangement_iso`,
  `HyperplaneArrangement.eval_one_charPolySet_of_mem_inter`.
- **Small-graph witnesses**: `HyperplaneArrangement.charPolySet_matchingArrangement_bot`,
  `HyperplaneArrangement.k2EdgeIdx`, `HyperplaneArrangement.charPolySet_matchingArrangement_k2`,
  `HyperplaneArrangement.p3EdgeIdx`,
  `HyperplaneArrangement.charPolySet_matchingArrangement_pathGraph_three`.

## References

* Aleksey Bolotnikov, Anwar Irmatov, *On the matching arrangement of a graph, improper weight
  function problem and its application*, arXiv:2411.19351 (2024) (source licensed under CC BY
  4.0).
-/

public section

/-! ### 1. Alternating Edge Sums, Matching Sequences, and Proper Weight Functions -/

namespace SimpleGraph

section AlternatingSum

variable {V A : Type*} [AddCommGroup A] {G : SimpleGraph V}

/-- Alternating sum `W e₁ - W e₂ + W e₃ - ...` of edge weights along an edge sequence `es`. -/
def altEdgeSum (W : G.edgeSet → A) : List G.edgeSet → A
  | [] => 0
  | e :: es => W e - altEdgeSum W es

/-- Definitional unfolding of `SimpleGraph.altEdgeSum`. -/
lemma altEdgeSum_def (W : G.edgeSet → A) (es : List G.edgeSet) :
    altEdgeSum W es = match es with
      | [] => 0
      | e :: es' => W e - altEdgeSum W es' := by
  cases es <;> rfl

@[simp, grind =] theorem altEdgeSum_nil (W : G.edgeSet → A) : altEdgeSum W [] = 0 := by rfl

@[simp, grind =] theorem altEdgeSum_cons (W : G.edgeSet → A) (e : G.edgeSet)
    (es : List G.edgeSet) : altEdgeSum W (e :: es) = W e - altEdgeSum W es := by rfl

theorem altEdgeSum_singleton (W : G.edgeSet → A) (e : G.edgeSet) :
    altEdgeSum W [e] = W e := by
  simp

/-- Alternating edge sum of a concatenation `es₁ ++ es₂`. -/
theorem altEdgeSum_append (W : G.edgeSet → A) (es₁ es₂ : List G.edgeSet) :
    altEdgeSum W (es₁ ++ es₂) =
      altEdgeSum W es₁ + ((-1 : ℤ) ^ es₁.length) • altEdgeSum W es₂ := by
  induction es₁ with
  | nil => simp
  | cons e es ih =>
    simp only [List.cons_append, altEdgeSum_cons, ih, List.length_cons, pow_succ']
    rw [mul_smul, neg_one_smul]
    abel

/-- Reversing an edge sequence multiplies `altEdgeSum` by `(-1) ^ (es.length + 1)`. -/
theorem altEdgeSum_reverse (W : G.edgeSet → A) (es : List G.edgeSet) :
    altEdgeSum W es.reverse = ((-1 : ℤ) ^ (es.length + 1)) • altEdgeSum W es := by
  induction es with
  | nil => simp
  | cons e es ih =>
    rw [List.reverse_cons, altEdgeSum_append, ih, altEdgeSum_singleton, List.length_cons,
      List.length_reverse]
    have hpow : (-1 : ℤ) ^ (es.length + 1 + 1) = (-1 : ℤ) ^ es.length := by
      rw [pow_succ, pow_succ]; ring
    have hsign : ∀ (n : ℕ) (x : A), ((-1 : ℤ) ^ (n + 1)) • x = - (((-1 : ℤ) ^ n) • x) := by
      intro n x; rw [pow_succ, mul_smul, neg_one_smul, smul_neg]
    rw [altEdgeSum_cons, hpow, smul_sub, hsign es.length (altEdgeSum W es)]
    abel

/-- Additive group homomorphisms commute with `altEdgeSum`. -/
theorem map_altEdgeSum {B : Type*} [AddCommGroup B] (φ : A →+ B) (W : G.edgeSet → A)
    (es : List G.edgeSet) : φ (altEdgeSum W es) = altEdgeSum (φ ∘ W) es := by
  induction es with
  | nil => simp
  | cons e es ih => simp [ih]

end AlternatingSum

section MatchingSequences

variable {V : Type*} {G : SimpleGraph V}

/-- Canonical edge sequence `List G.edgeSet` extracted from a graph walk `w : G.Walk u v`. -/
def Walk.edgeSeq : ∀ {u v : V}, G.Walk u v → List G.edgeSet
  | _, _, .nil => []
  | _, _, .cons (u := u) (v := v) h w => ⟨s(u, v), h⟩ :: Walk.edgeSeq w

/-- Definitional unfolding of `SimpleGraph.Walk.edgeSeq` on `nil`. -/
@[simp, grind =] theorem Walk.edgeSeq_nil (u : V) : (Walk.nil : G.Walk u u).edgeSeq = [] := by
  rfl

/-- Definitional unfolding of `SimpleGraph.Walk.edgeSeq` on `cons`. -/
@[simp, grind =] theorem Walk.edgeSeq_cons {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    (Walk.cons h p).edgeSeq = ⟨s(u, v), h⟩ :: p.edgeSeq := by
  rfl

/-- Projecting `w.edgeSeq` along `Subtype.val` recovers `w.edges`. -/
theorem Walk.map_val_edgeSeq {u v : V} (w : G.Walk u v) :
    w.edgeSeq.map Subtype.val = w.edges := by
  induction w with
  | nil => rfl
  | cons h p ih => simp [ih]

/-- Length of `w.edgeSeq` equals `w.length`. -/
@[simp, grind =] theorem Walk.length_edgeSeq {u v : V} (w : G.Walk u v) :
    w.edgeSeq.length = w.length := by
  simpa using (congrArg List.length w.map_val_edgeSeq).trans (Walk.length_edges w)

/-- Concatenation of walks corresponds to list append on `edgeSeq`. -/
@[simp] theorem Walk.edgeSeq_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    (p.append q).edgeSeq = p.edgeSeq ++ q.edgeSeq := by
  induction p with
  | nil => rfl
  | cons h p ih => simp [ih]

/-- Copying endpoints of a walk preserves `edgeSeq`. -/
@[simp] theorem Walk.edgeSeq_copy {u v u' v' : V} (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    (p.copy hu hv).edgeSeq = p.edgeSeq := by
  subst hu hv; rfl

/-- Mapping a walk along a graph isomorphism `f : G ≃g G'` maps `edgeSeq` via `f.mapEdgeSet`. -/
@[simp] theorem Walk.edgeSeq_map_iso {V' : Type*} {G' : SimpleGraph V'} (f : G ≃g G')
    {u v : V} (p : G.Walk u v) :
    (p.map f.toHom).edgeSeq = p.edgeSeq.map f.mapEdgeSet := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    simp only [Walk.map_cons, Walk.edgeSeq_cons, List.map_cons, ih]
    rfl

/-- `w.edgeSeq` is empty if and only if `w.Nil`. -/
theorem Walk.edgeSeq_eq_nil_iff {u v : V} (w : G.Walk u v) : w.edgeSeq = [] ↔ w.Nil := by
  cases w <;> simp

/-- A non-nil walk has nonempty `edgeSeq`. -/
theorem Walk.edgeSeq_ne_nil_of_not_nil {u v : V} {w : G.Walk u v} (hn : ¬ w.Nil) :
    w.edgeSeq ≠ [] :=
  (w.edgeSeq_eq_nil_iff).not.mpr hn

/-- A trail walk has duplicate-free `edgeSeq`. -/
theorem Walk.IsTrail.edgeSeq_nodup {u v : V} {w : G.Walk u v} (ht : w.IsTrail) :
    w.edgeSeq.Nodup :=
  List.Nodup.of_map Subtype.val (w.map_val_edgeSeq.symm ▸ ht.edges_nodup)

/-- Predicate that an edge sequence `es : List G.edgeSet` forms a nonempty simple path or an even
simple cycle in `G`. -/
def IsMatchingSequence (G : SimpleGraph V) (es : List G.edgeSet) : Prop :=
  (∃ (u v : V) (w : G.Walk u v), w.IsPath ∧ ¬ w.Nil ∧ es.map Subtype.val = w.edges) ∨
  (∃ (u : V) (w : G.Walk u u), w.IsCycle ∧ Even w.length ∧ es.map Subtype.val = w.edges)

lemma isMatchingSequence_def (G : SimpleGraph V) (es : List G.edgeSet) :
    G.IsMatchingSequence es ↔
      (∃ (u v : V) (w : G.Walk u v), w.IsPath ∧ ¬ w.Nil ∧ es.map Subtype.val = w.edges) ∨
      (∃ (u : V) (w : G.Walk u u), w.IsCycle ∧ Even w.length ∧ es.map Subtype.val = w.edges) :=
  Iff.rfl

@[simp, grind =] theorem isMatchingSequence_iff (G : SimpleGraph V) (es : List G.edgeSet) :
    G.IsMatchingSequence es ↔
      (∃ (u v : V) (w : G.Walk u v), w.IsPath ∧ ¬ w.Nil ∧ es.map Subtype.val = w.edges) ∨
      (∃ (u : V) (w : G.Walk u u), w.IsCycle ∧ Even w.length ∧ es.map Subtype.val = w.edges) :=
  Iff.rfl

private lemma edgeSeq_eq_of_map_val {u v : V} {w : G.Walk u v} {es : List G.edgeSet}
    (h : es.map Subtype.val = w.edges) : es = w.edgeSeq :=
  List.map_injective_iff.mpr Subtype.val_injective (h.trans w.map_val_edgeSeq.symm)

private lemma walk_map_not_nil {V' : Type*} {G' : SimpleGraph V'} (f : G →g G')
    {u v : V} {w : G.Walk u v} (hn : ¬ w.Nil) : ¬ (w.map f).Nil := by
  cases w with
  | nil => exact (hn Walk.Nil.nil).elim
  | cons _ _ => simp

/-- Every matching sequence in `G` is nonempty. -/
theorem IsMatchingSequence.ne_nil {es : List G.edgeSet} (h : G.IsMatchingSequence es) :
    es ≠ [] := by
  rcases h with ⟨u, v, w, _, hnil, heq⟩ | ⟨u, w, hcyc, _, heq⟩
  · rw [edgeSeq_eq_of_map_val heq]
    exact w.edgeSeq_ne_nil_of_not_nil hnil
  · rw [edgeSeq_eq_of_map_val heq]
    exact w.edgeSeq_ne_nil_of_not_nil fun hn ↦ by cases hn; exact hcyc.ne_nil rfl

/-- Every matching sequence in `G` has no repeated edges. -/
theorem IsMatchingSequence.nodup {es : List G.edgeSet} (h : G.IsMatchingSequence es) :
    es.Nodup := by
  rcases h with ⟨u, v, w, hp, _, heq⟩ | ⟨u, w, hcyc, _, heq⟩
  · rw [edgeSeq_eq_of_map_val heq]
    exact hp.isTrail.edgeSeq_nodup
  · rw [edgeSeq_eq_of_map_val heq]
    exact hcyc.isTrail.edgeSeq_nodup

/-- The edge sequence of any nonempty simple path is a matching sequence. -/
theorem IsMatchingSequence.of_isPath {u v : V} {w : G.Walk u v} (hp : w.IsPath) (hn : ¬ w.Nil) :
    G.IsMatchingSequence w.edgeSeq :=
  Or.inl ⟨u, v, w, hp, hn, w.map_val_edgeSeq⟩

/-- The edge sequence of any even simple cycle is a matching sequence. -/
theorem IsMatchingSequence.of_isCycle {u : V} {w : G.Walk u u} (hc : w.IsCycle)
    (heven : Even w.length) : G.IsMatchingSequence w.edgeSeq :=
  Or.inr ⟨u, w, hc, heven, w.map_val_edgeSeq⟩

/-- Reversing a matching sequence yields a matching sequence. -/
theorem IsMatchingSequence.reverse {es : List G.edgeSet} (h : G.IsMatchingSequence es) :
    G.IsMatchingSequence es.reverse := by
  rcases h with ⟨u, v, w, hp, hnil, heq⟩ | ⟨u, w, hcyc, heven, heq⟩
  · refine Or.inl ⟨v, u, w.reverse, hp.reverse, ?_, ?_⟩
    · simpa [Walk.nil_reverse] using hnil
    · simp [List.map_reverse, heq]
  · refine Or.inr ⟨u, w.reverse, hcyc.reverse, ?_, ?_⟩
    · simpa using heven
    · simp [List.map_reverse, heq]

/-- Graph isomorphisms preserve matching sequences via `Iso.mapEdgeSet`. -/
theorem isMatchingSequence_map_mapEdgeSet_iff {V' : Type*} {G' : SimpleGraph V'} (f : G ≃g G')
    (es : List G.edgeSet) :
    G'.IsMatchingSequence (es.map f.mapEdgeSet) ↔ G.IsMatchingSequence es := by
  have hcomp_symm : ∀ (e' : G'.edgeSet), f.mapEdgeSet (f.symm.mapEdgeSet e') = e' := fun e' ↦
    Subtype.ext (by simp [Iso.mapEdgeSet, Sym2.map_map])
  constructor
  · rintro (⟨u', v', w', hp', hnil', heq'⟩ | ⟨u', w', hcyc', heven', heq'⟩)
    · refine Or.inl ⟨f.symm u', f.symm v', w'.map f.symm.toHom,
        hp'.map f.symm.injective, walk_map_not_nil f.symm.toHom hnil', ?_⟩
      have hseq := edgeSeq_eq_of_map_val heq'
      have h1 : es = w'.edgeSeq.map f.symm.mapEdgeSet := by
        have h2 := congrArg (List.map f.symm.mapEdgeSet) hseq
        have h3 : (es.map f.mapEdgeSet).map f.symm.mapEdgeSet = es := by
          rw [List.map_map]
          conv_rhs => rw [← List.map_id es]
          exact List.map_congr_left fun e _ ↦ Subtype.ext (by simp [Iso.mapEdgeSet, Sym2.map_map])
        exact h3.symm.trans h2
      rw [h1, ← Walk.edgeSeq_map_iso f.symm w', Walk.map_val_edgeSeq]
    · refine Or.inr ⟨f.symm u', w'.map f.symm.toHom,
        hcyc'.map f.symm.injective, by simpa using heven', ?_⟩
      have hseq := edgeSeq_eq_of_map_val heq'
      have h1 : es = w'.edgeSeq.map f.symm.mapEdgeSet := by
        have h2 := congrArg (List.map f.symm.mapEdgeSet) hseq
        have h3 : (es.map f.mapEdgeSet).map f.symm.mapEdgeSet = es := by
          rw [List.map_map]
          conv_rhs => rw [← List.map_id es]
          exact List.map_congr_left fun e _ ↦ Subtype.ext (by simp [Iso.mapEdgeSet, Sym2.map_map])
        exact h3.symm.trans h2
      rw [h1, ← Walk.edgeSeq_map_iso f.symm w', Walk.map_val_edgeSeq]
  · rintro (⟨u, v, w, hp, hnil, heq⟩ | ⟨u, w, hcyc, heven, heq⟩)
    · refine Or.inl ⟨f u, f v, w.map f.toHom,
        hp.map f.injective, walk_map_not_nil f.toHom hnil, ?_⟩
      rw [edgeSeq_eq_of_map_val heq, ← Walk.edgeSeq_map_iso f w, Walk.map_val_edgeSeq]
    · refine Or.inr ⟨f u, w.map f.toHom, hcyc.map f.injective, by simpa using heven, ?_⟩
      rw [edgeSeq_eq_of_map_val heq, ← Walk.edgeSeq_map_iso f w, Walk.map_val_edgeSeq]

end MatchingSequences

section WeightFunctions

variable {V A : Type*} [AddCommGroup A]

/-- Predicate that a weight function `W : G.edgeSet → A` is *improper*: some matching sequence
`es` in `G` has alternating weight sum `altEdgeSum W es = 0`. -/
def IsImproperWeightFn (G : SimpleGraph V) (W : G.edgeSet → A) : Prop :=
  ∃ es : List G.edgeSet, G.IsMatchingSequence es ∧ altEdgeSum W es = 0

lemma isImproperWeightFn_def (G : SimpleGraph V) (W : G.edgeSet → A) :
    G.IsImproperWeightFn W ↔ ∃ es : List G.edgeSet, G.IsMatchingSequence es ∧ altEdgeSum W es = 0 :=
  Iff.rfl

@[simp, grind =] theorem isImproperWeightFn_iff (G : SimpleGraph V) (W : G.edgeSet → A) :
    G.IsImproperWeightFn W ↔ ∃ es : List G.edgeSet, G.IsMatchingSequence es ∧ altEdgeSum W es = 0 :=
  Iff.rfl

/-- Predicate that a weight function `W : G.edgeSet → A` is *proper*: every matching sequence
`es` in `G` has nonzero alternating weight sum `altEdgeSum W es ≠ 0`. -/
def IsProperWeightFn (G : SimpleGraph V) (W : G.edgeSet → A) : Prop :=
  ∀ es : List G.edgeSet, G.IsMatchingSequence es → altEdgeSum W es ≠ 0

lemma isProperWeightFn_def (G : SimpleGraph V) (W : G.edgeSet → A) :
    G.IsProperWeightFn W ↔ ∀ es : List G.edgeSet, G.IsMatchingSequence es → altEdgeSum W es ≠ 0 :=
  Iff.rfl

@[simp, grind =] theorem isProperWeightFn_iff (G : SimpleGraph V) (W : G.edgeSet → A) :
    G.IsProperWeightFn W ↔ ∀ es : List G.edgeSet, G.IsMatchingSequence es → altEdgeSum W es ≠ 0 :=
  Iff.rfl

/-- `W` is improper if and only if `W` is not proper. -/
theorem isImproperWeightFn_iff_not_isProperWeightFn {G : SimpleGraph V} {W : G.edgeSet → A} :
    G.IsImproperWeightFn W ↔ ¬ G.IsProperWeightFn W := by
  simp [IsImproperWeightFn, IsProperWeightFn]

/-- `W` is proper if and only if `W` is not improper. -/
theorem isProperWeightFn_iff_not_isImproperWeightFn {G : SimpleGraph V} {W : G.edgeSet → A} :
    G.IsProperWeightFn W ↔ ¬ G.IsImproperWeightFn W := by
  simp [IsImproperWeightFn, IsProperWeightFn]

/-- Additive group isomorphisms preserve properness of weight functions. -/
theorem IsProperWeightFn.comp_addEquiv {B : Type*} [AddCommGroup B] {G : SimpleGraph V}
    {W : G.edgeSet → A} (e : A ≃+ B) :
    G.IsProperWeightFn (e ∘ W) ↔ G.IsProperWeightFn W := by
  simp only [isProperWeightFn_iff]
  refine forall₂_congr fun es _ ↦ ?_
  have hmap : altEdgeSum (e ∘ W) es = e (altEdgeSum W es) :=
    (map_altEdgeSum e.toAddMonoidHom W es).symm
  rw [hmap, ne_eq, ne_eq, AddEquiv.map_eq_zero_iff]

/-- Graph isomorphisms preserve properness of weight functions via `Iso.mapEdgeSet`. -/
theorem IsProperWeightFn.comp_iso {V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (f : G ≃g G') (W : G'.edgeSet → A) :
    G.IsProperWeightFn (W ∘ f.mapEdgeSet) ↔ G'.IsProperWeightFn W := by
  simp only [isProperWeightFn_iff]
  have hcomp : ∀ es : List G.edgeSet,
      altEdgeSum (W ∘ f.mapEdgeSet) es = altEdgeSum W (es.map f.mapEdgeSet) := fun es ↦ by
    induction es with
    | nil => rfl
    | cons e es ih => simp [ih]
  constructor
  · intro h es' hes'
    let es : List G.edgeSet := es'.map f.symm.mapEdgeSet
    have hmap : es.map f.mapEdgeSet = es' := by
      simp only [es, List.map_map, Function.comp_def, Iso.mapEdgeSet]
      conv_rhs => rw [← List.map_id es']
      refine List.map_congr_left fun e' _ ↦ Subtype.ext ?_
      simp [Sym2.map_map]
    rw [← hmap, ← hcomp es]
    exact h es ((isMatchingSequence_map_mapEdgeSet_iff f es).mp (hmap ▸ hes'))
  · intro h es hes
    rw [hcomp es]
    exact h (es.map f.mapEdgeSet) ((isMatchingSequence_map_mapEdgeSet_iff f es).mpr hes)

/-- Every weight function on an edgeless graph is vacuously proper. -/
theorem isProperWeightFn_of_isEmpty {G : SimpleGraph V} [IsEmpty G.edgeSet]
    (W : G.edgeSet → A) : G.IsProperWeightFn W := fun es hes ↦ by
  rcases List.exists_mem_of_ne_nil es hes.ne_nil with ⟨e, _⟩
  exact False.elim (IsEmpty.false e)

end WeightFunctions

section MatchingVectors

variable {V : Type*} (G : SimpleGraph V)

/-- Signed incidence vector `e ↦ ∑_{r, es[r] = e} (-1)^r` on `G.edgeSet` associated to `es`. -/
noncomputable def matchingVec : List G.edgeSet → (G.edgeSet → ℤ)
  | [] => 0
  | e' :: es => fun e ↦ @ite ℤ (e = e') (Classical.propDecidable _) 1 0 - matchingVec es e

/-- Definitional unfolding of `SimpleGraph.matchingVec` at `[]`. -/
@[simp, grind =] theorem matchingVec_nil : matchingVec G [] = 0 := by rfl

/-- Pointwise evaluation of `SimpleGraph.matchingVec` on `e' :: es`. -/
@[simp, grind =] theorem matchingVec_cons [DecidableEq G.edgeSet] (e' : G.edgeSet)
    (es : List G.edgeSet) (e : G.edgeSet) :
    matchingVec G (e' :: es) e = (if e = e' then 1 else 0) - matchingVec G es e := by
  have hdef : matchingVec G (e' :: es) e =
      (@ite ℤ (e = e') (Classical.propDecidable _) 1 0) - matchingVec G es e := rfl
  rw [hdef]
  by_cases h : e = e' <;> simp [h]

/-- An edge absent from `es` has zero coefficient in `matchingVec G es`. -/
theorem matchingVec_eq_zero_of_notMem {es : List G.edgeSet} {e : G.edgeSet} (h : e ∉ es) :
    matchingVec G es e = 0 := by
  classical
  induction es with
  | nil => rw [matchingVec_nil, Pi.zero_apply]
  | cons e' es ih =>
    simp only [List.mem_cons, not_or] at h
    rw [matchingVec_cons, ih h.2, sub_zero]
    split_ifs with he
    · exact (h.1 he).elim
    · rfl

/-- For any nonempty duplicate-free edge list `e' :: es`, `matchingVec G (e' :: es) e' = 1`. -/
theorem matchingVec_head_eq_one {e' : G.edgeSet} {es : List G.edgeSet}
    (hn : (e' :: es).Nodup) : matchingVec G (e' :: es) e' = 1 := by
  classical
  rw [matchingVec_cons, matchingVec_eq_zero_of_notMem G (List.nodup_cons.mp hn).1, sub_zero]
  simp

/-- Every entry of `matchingVec G es` for a duplicate-free list `es` has absolute value `≤ 1`. -/
theorem matchingVec_natAbs_le_one {es : List G.edgeSet} (hn : es.Nodup) (e : G.edgeSet) :
    (matchingVec G es e).natAbs ≤ 1 := by
  classical
  induction es with
  | nil => simp
  | cons e' es ih =>
    obtain ⟨hne', hn'⟩ := List.nodup_cons.mp hn
    rw [matchingVec_cons]
    split_ifs with he
    · subst he
      rw [matchingVec_eq_zero_of_notMem G hne', sub_zero]
      decide
    · rw [zero_sub, Int.natAbs_neg]
      exact ih hn'

/-- Pairing `matchingVec G es` with any edge weight `W : G.edgeSet → A` computes `altEdgeSum`. -/
theorem sum_smul_matchingVec_eq_altEdgeSum [Fintype G.edgeSet] {A : Type*} [AddCommGroup A]
    (W : G.edgeSet → A) (es : List G.edgeSet) :
    ∑ e : G.edgeSet, matchingVec G es e • W e = altEdgeSum W es := by
  classical
  induction es with
  | nil => simp
  | cons e' es ih =>
    simp only [matchingVec_cons, sub_smul, Finset.sum_sub_distrib, ih, altEdgeSum_cons]
    congr 1
    rw [Finset.sum_eq_single e']
    · simp
    · intro e _ he; simp [he]
    · intro h; exact (h (Finset.mem_univ e')).elim

/-- Coordinate-indexed integer normal vector `(Fin n → ℤ)` induced by
`edgeIdx : G.edgeSet ≃ Fin n`. -/
noncomputable def matchingVecIdx {n : ℕ} (edgeIdx : G.edgeSet ≃ Fin n)
    (es : List G.edgeSet) : Fin n → ℤ :=
  fun i ↦ matchingVec G es (edgeIdx.symm i)

lemma matchingVecIdx_def {n : ℕ} (edgeIdx : G.edgeSet ≃ Fin n) (es : List G.edgeSet) :
    matchingVecIdx G edgeIdx es = fun i ↦ matchingVec G es (edgeIdx.symm i) := by rfl

@[simp, grind =] theorem matchingVecIdx_apply {n : ℕ} (edgeIdx : G.edgeSet ≃ Fin n)
    (es : List G.edgeSet) (i : Fin n) :
    matchingVecIdx G edgeIdx es i = matchingVec G es (edgeIdx.symm i) := by rfl

/-- For any nonempty duplicate-free edge sequence `es`, `matchingVecIdx G edgeIdx es ≠ 0`. -/
theorem matchingVecIdx_ne_zero {n : ℕ} (edgeIdx : G.edgeSet ≃ Fin n)
    {es : List G.edgeSet} (hne : es ≠ []) (hnodup : es.Nodup) :
    matchingVecIdx G edgeIdx es ≠ 0 := by
  cases es with
  | nil => exact (hne rfl).elim
  | cons e' es' =>
    intro h0
    have h1 := congrFun h0 (edgeIdx e')
    simp only [matchingVecIdx_apply, Equiv.symm_apply_apply, Pi.zero_apply] at h1
    rw [matchingVec_head_eq_one G hnodup] at h1
    exact one_ne_zero h1

/-- For any nonempty duplicate-free edge sequence `es`, `(matchingVecIdx G edgeIdx es, 0)` has
coefficient gcd `1`. -/
theorem intEqGcd_matchingVecIdx_eq_one {n : ℕ} (edgeIdx : G.edgeSet ≃ Fin n)
    {es : List G.edgeSet} (hne : es ≠ []) (hnodup : es.Nodup) :
    HyperplaneArrangement.intEqGcd (matchingVecIdx G edgeIdx es) 0 = 1 := by
  cases es with
  | nil => exact (hne rfl).elim
  | cons e' es' =>
    rw [HyperplaneArrangement.intEqGcd_def, Int.natAbs_zero, Nat.gcd_zero_left]
    have h1 : (matchingVecIdx G edgeIdx (e' :: es') (edgeIdx e')).natAbs = 1 := by
      simp [matchingVecIdx_apply, matchingVec_head_eq_one G hnodup]
    have hdvd := Finset.gcd_dvd
      (f := fun i : Fin n ↦ (matchingVecIdx G edgeIdx (e' :: es') i).natAbs)
      (Finset.mem_univ (edgeIdx e'))
    rw [h1] at hdvd
    exact Nat.dvd_one.mp hdvd

/-- Evaluating the linear form of `matchingVecIdx G edgeIdx es` over any commutative ring `R`
recovers `altEdgeSum (x ∘ edgeIdx) es`. -/
theorem sum_intCast_mul_matchingVecIdx_eq_altEdgeSum {n : ℕ} (edgeIdx : G.edgeSet ≃ Fin n)
    {R : Type*} [CommRing R] (es : List G.edgeSet) (x : Fin n → R) :
    ∑ i : Fin n, (matchingVecIdx G edgeIdx es i : R) * x i =
      altEdgeSum (fun e ↦ x (edgeIdx e)) es := by
  let _ : Fintype G.edgeSet := Fintype.ofEquiv (Fin n) edgeIdx.symm
  rw [← Equiv.sum_comp edgeIdx (fun i ↦ (matchingVecIdx G edgeIdx es i : R) * x i)]
  have hterm : ∀ e : G.edgeSet,
      (matchingVecIdx G edgeIdx es (edgeIdx e) : R) * x (edgeIdx e) =
        matchingVec G es e • x (edgeIdx e) := fun e ↦ by
    simp [matchingVecIdx_apply, zsmul_eq_mul]
  simp_rw [hterm]
  exact sum_smul_matchingVec_eq_altEdgeSum G (fun e ↦ x (edgeIdx e)) es

end MatchingVectors

end SimpleGraph

/-! ### 2. Matching Hyperplane Arrangement and Finite-Field Bridge -/

namespace HyperplaneArrangement

open scoped Affine
open SimpleGraph

section MatchingArrangementDefs

variable {V : Type*} {G : SimpleGraph V} {n : ℕ}

/-- Affine hyperplane in `EuclideanSpace ℝ (Fin n)` orthogonal to the signed incidence vector of
a nonempty duplicate-free edge sequence `es` under `edgeIdx : G.edgeSet ≃ Fin n`. -/
noncomputable def matchingHyperplane (edgeIdx : G.edgeSet ≃ Fin n)
    (es : List G.edgeSet) (hne : es ≠ []) (hnodup : es.Nodup) :
    AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)) :=
  mkOfIntEq (matchingVecIdx_ne_zero G edgeIdx hne hnodup) 0

lemma matchingHyperplane_def (edgeIdx : G.edgeSet ≃ Fin n)
    (es : List G.edgeSet) (hne : es ≠ []) (hnodup : es.Nodup) :
    matchingHyperplane edgeIdx es hne hnodup =
      mkOfIntEq (matchingVecIdx_ne_zero G edgeIdx hne hnodup) 0 := by rfl

@[simp, grind =] theorem mem_matchingHyperplane_iff (edgeIdx : G.edgeSet ≃ Fin n)
    {es : List G.edgeSet} (hne : es ≠ []) (hnodup : es.Nodup)
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ matchingHyperplane edgeIdx es hne hnodup ↔
      ∑ i : Fin n, (matchingVecIdx G edgeIdx es i : ℝ) * x i = 0 := by
  simp [matchingHyperplane_def]

/-- Pointwise alternating-sum membership criterion for `matchingHyperplane`. -/
theorem mem_matchingHyperplane_iff_altEdgeSum (edgeIdx : G.edgeSet ≃ Fin n)
    {es : List G.edgeSet} (hne : es ≠ []) (hnodup : es.Nodup)
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ matchingHyperplane edgeIdx es hne hnodup ↔
      altEdgeSum (fun e ↦ x (edgeIdx e)) es = 0 := by
  rw [mem_matchingHyperplane_iff, sum_intCast_mul_matchingVecIdx_eq_altEdgeSum]

/-- `(matchingVecIdx G edgeIdx es, 0)` is a primitive integer defining equation for
`matchingHyperplane`. -/
theorem isPrimitiveIntEq_matchingHyperplane (edgeIdx : G.edgeSet ≃ Fin n)
    {es : List G.edgeSet} (hne : es ≠ []) (hnodup : es.Nodup) :
    IsPrimitiveIntEq (matchingHyperplane edgeIdx es hne hnodup)
      (matchingVecIdx G edgeIdx es) 0 := by
  rw [isPrimitiveIntEq_iff]
  exact ⟨isIntDefiningEq_mkOfIntEq _ 0, intEqGcd_matchingVecIdx_eq_one G edgeIdx hne hnodup⟩

/-- Every `matchingHyperplane` is rational. -/
theorem isRationalHyperplane_matchingHyperplane (edgeIdx : G.edgeSet ≃ Fin n)
    {es : List G.edgeSet} (hne : es ≠ []) (hnodup : es.Nodup) :
    IsRationalHyperplane (matchingHyperplane edgeIdx es hne hnodup) :=
  isRationalHyperplane_mkOfIntEq _ 0

/-- Every `matchingHyperplane` passes through the origin `0`. -/
theorem zero_mem_matchingHyperplane (edgeIdx : G.edgeSet ≃ Fin n)
    {es : List G.edgeSet} (hne : es ≠ []) (hnodup : es.Nodup) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ matchingHyperplane edgeIdx es hne hnodup := by
  simp

private noncomputable def boundedEdgeSeqs (G : SimpleGraph V) (edgeIdx : G.edgeSet ≃ Fin n) :
    Finset (List G.edgeSet) := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofEquiv (Fin n) edgeIdx.symm
  exact (Finset.univ : Finset (Fin (n + 1))).biUnion fun k ↦
    (Finset.univ : Finset (Fin k.val → G.edgeSet)).image List.ofFn

private lemma mem_boundedEdgeSeqs_of_nodup (G : SimpleGraph V) (edgeIdx : G.edgeSet ≃ Fin n)
    {es : List G.edgeSet} (hnodup : es.Nodup) :
    es ∈ boundedEdgeSeqs G edgeIdx := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofEquiv (Fin n) edgeIdx.symm
  have hlen : es.length ≤ n := by
    have hcard : es.toFinset.card = es.length := List.toFinset_card_of_nodup hnodup
    have huniv : es.toFinset.card ≤ Fintype.card G.edgeSet := Finset.card_le_univ _
    have hfin : Fintype.card G.edgeSet = n := by simpa using Fintype.card_congr edgeIdx
    omega
  rw [boundedEdgeSeqs, Finset.mem_biUnion]
  refine ⟨⟨es.length, Nat.lt_succ_of_le hlen⟩, Finset.mem_univ _, Finset.mem_image.mpr ?_⟩
  refine ⟨fun i ↦ es[i], Finset.mem_univ _, List.ext_getElem (by simp) fun i hi _ ↦ by simp⟩

/-- The matching hyperplane arrangement `MA(G)` in `EuclideanSpace ℝ (Fin n)` relative to an
edge indexing `edgeIdx : G.edgeSet ≃ Fin n`. -/
noncomputable def matchingArrangement (G : SimpleGraph V) (edgeIdx : G.edgeSet ≃ Fin n) :
    Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))) := by
  classical
  exact ((boundedEdgeSeqs G edgeIdx).filter (fun es ↦ G.IsMatchingSequence es)).attach.image
    fun x ↦ matchingHyperplane edgeIdx x.val (Finset.mem_filter.mp x.property).2.ne_nil
      (Finset.mem_filter.mp x.property).2.nodup

/-- Membership characterization for `HyperplaneArrangement.matchingArrangement`. -/
@[simp, grind =] theorem mem_matchingArrangement_iff (G : SimpleGraph V)
    (edgeIdx : G.edgeSet ≃ Fin n) {H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))} :
    H ∈ matchingArrangement G edgeIdx ↔
      ∃ (es : List G.edgeSet) (h : G.IsMatchingSequence es),
        matchingHyperplane edgeIdx es h.ne_nil h.nodup = H := by
  classical
  simp only [matchingArrangement, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_filter]
  exact ⟨fun ⟨es, ⟨_, hes⟩, hEq⟩ ↦ ⟨es, hes, hEq⟩,
    fun ⟨es, hes, hEq⟩ ↦ ⟨es, ⟨mem_boundedEdgeSeqs_of_nodup G edgeIdx hes.nodup, hes⟩, hEq⟩⟩

/-- Every matching arrangement is a rational affine hyperplane arrangement. -/
theorem isRationalArrangement_matchingArrangement (G : SimpleGraph V)
    (edgeIdx : G.edgeSet ≃ Fin n) :
    IsRationalArrangement (matchingArrangement G edgeIdx) := by
  rw [isRationalArrangement_iff]
  intro H hH
  obtain ⟨es, h, rfl⟩ := (mem_matchingArrangement_iff G edgeIdx).mp hH
  exact isRationalHyperplane_matchingHyperplane edgeIdx h.ne_nil h.nodup

/-- Every hyperplane in `matchingArrangement G edgeIdx` passes through the origin `0`. -/
theorem zero_mem_of_mem_matchingArrangement {G : SimpleGraph V} {edgeIdx : G.edgeSet ≃ Fin n}
    {H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))}
    (hH : H ∈ matchingArrangement G edgeIdx) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ H := by
  obtain ⟨es, h, rfl⟩ := (mem_matchingArrangement_iff G edgeIdx).mp hH
  exact zero_mem_matchingHyperplane edgeIdx h.ne_nil h.nodup

/-- Mod-`F` reduction of `matchingHyperplane` for any commutative ring `F`. -/
theorem mem_modHyperplane_matchingHyperplane_iff (F : Type*) [CommRing F]
    (edgeIdx : G.edgeSet ≃ Fin n) {es : List G.edgeSet} (hne : es ≠ []) (hnodup : es.Nodup)
    {y : Fin n → F} :
    y ∈ modHyperplane F (matchingHyperplane edgeIdx es hne hnodup) ↔
      altEdgeSum (fun e ↦ y (edgeIdx e)) es = 0 := by
  rw [mem_modHyperplane_of_isPrimitiveIntEq F
    (isPrimitiveIntEq_matchingHyperplane edgeIdx hne hnodup),
    sum_intCast_mul_matchingVecIdx_eq_altEdgeSum, Int.cast_zero]

/-- Mod-`F` arrangement complement of `MA(G)` equals the set of proper `F`-valued weight
functions on `G.edgeSet` (over any commutative ring `F`). -/
theorem mem_modComplement_matchingArrangement_iff_isProperWeightFn (F : Type*) [CommRing F]
    (G : SimpleGraph V) (edgeIdx : G.edgeSet ≃ Fin n) {y : Fin n → F} :
    y ∈ modComplement F (matchingArrangement G edgeIdx) ↔
      G.IsProperWeightFn (fun e ↦ y (edgeIdx e)) := by
  simp only [mem_modComplement_iff, mem_matchingArrangement_iff, isProperWeightFn_iff]
  constructor
  · intro hy es hes h0
    exact hy _ ⟨es, hes, rfl⟩ ((mem_modHyperplane_matchingHyperplane_iff F edgeIdx
      hes.ne_nil hes.nodup).mpr h0)
  · rintro hy H ⟨es, hes, rfl⟩ hmem
    exact hy es hes ((mem_modHyperplane_matchingHyperplane_iff F edgeIdx
      hes.ne_nil hes.nodup).mp hmem)

end MatchingArrangementDefs

section TransportAndCentralEval

open scoped Affine

private noncomputable def permEuclidAffineEquiv {n : ℕ} (σ : Fin n ≃ Fin n) :
    EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (show EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) from
    { toFun := fun x ↦ WithLp.toLp 2 (fun j ↦ x (σ.symm j))
      invFun := fun y ↦ WithLp.toLp 2 (fun i ↦ y (σ i))
      left_inv := fun x ↦ PiLp.ext fun i ↦ by simp
      right_inv := fun y ↦ PiLp.ext fun j ↦ by simp
      map_add' := fun _ _ ↦ PiLp.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ PiLp.ext fun _ ↦ rfl }).toAffineEquiv

private lemma permEuclidAffineEquiv_symm_apply {n : ℕ} (σ : Fin n ≃ Fin n)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ((permEuclidAffineEquiv σ).symm y) i = y (σ i) := rfl

private lemma matchingHyperplane_map_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {n : ℕ} (f : G₁ ≃g G₂) (idx₁ : G₁.edgeSet ≃ Fin n)
    (idx₂ : G₂.edgeSet ≃ Fin n) (es : List G₁.edgeSet) (hne : es ≠ []) (hnodup : es.Nodup) :
    (matchingHyperplane idx₁ es hne hnodup).map
        (permEuclidAffineEquiv (idx₁.symm.trans (f.mapEdgeSet.trans idx₂))) =
      matchingHyperplane idx₂ (es.map f.mapEdgeSet)
        (by simp [hne]) (hnodup.map f.mapEdgeSet.injective) := by
  let σ : Fin n ≃ Fin n := idx₁.symm.trans (f.mapEdgeSet.trans idx₂)
  have hcomp : ∀ (y : EuclideanSpace ℝ (Fin n)) (l : List G₁.edgeSet),
      altEdgeSum (fun e ↦ y (σ (idx₁ e))) l =
        altEdgeSum (fun e' ↦ y (idx₂ e')) (l.map f.mapEdgeSet) := fun y l ↦ by
    induction l with
    | nil => rfl
    | cons e ls ih =>
      simp only [altEdgeSum_cons, List.map_cons, ih]
      have hσ : σ (idx₁ e) = idx₂ (f.mapEdgeSet e) := by simp [σ]
      rw [hσ]
  ext y
  rw [AffineHyperplane.mem_map_iff, mem_matchingHyperplane_iff_altEdgeSum,
    mem_matchingHyperplane_iff_altEdgeSum]
  change altEdgeSum (fun e ↦ ((permEuclidAffineEquiv σ).symm y) (idx₁ e)) es = 0 ↔ _
  simp only [permEuclidAffineEquiv_symm_apply]
  rw [hcomp]

/-- Graph isomorphisms induce identical characteristic polynomials of matching arrangements under
arbitrary edge indexings. -/
theorem charPolySet_matchingArrangement_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {n : ℕ} (f : G₁ ≃g G₂)
    (idx₁ : G₁.edgeSet ≃ Fin n) (idx₂ : G₂.edgeSet ≃ Fin n) :
    charPolySet (matchingArrangement G₁ idx₁) = charPolySet (matchingArrangement G₂ idx₂) := by
  let T := permEuclidAffineEquiv (idx₁.symm.trans (f.mapEdgeSet.trans idx₂))
  have hmap : mapAffine T (matchingArrangement G₁ idx₁) = matchingArrangement G₂ idx₂ := by
    ext H'
    rw [mem_mapAffine_iff_exists, mem_matchingArrangement_iff]
    constructor
    · rintro ⟨H, hH, rfl⟩
      obtain ⟨es, hes, rfl⟩ := (mem_matchingArrangement_iff G₁ idx₁).mp hH
      exact ⟨es.map f.mapEdgeSet, (isMatchingSequence_map_mapEdgeSet_iff f es).mpr hes,
        (matchingHyperplane_map_iso f idx₁ idx₂ es hes.ne_nil hes.nodup).symm⟩
    · rintro ⟨es', hes', rfl⟩
      let es : List G₁.edgeSet := es'.map f.symm.mapEdgeSet
      have heseq : es.map f.mapEdgeSet = es' := by
        simp only [es, List.map_map, Function.comp_def, Iso.mapEdgeSet]
        conv_rhs => rw [← List.map_id es']
        exact List.map_congr_left fun e' _ ↦ Subtype.ext (by simp [Sym2.map_map])
      have hes : G₁.IsMatchingSequence es :=
        (isMatchingSequence_map_mapEdgeSet_iff f es).mp (heseq ▸ hes')
      refine ⟨matchingHyperplane idx₁ es hes.ne_nil hes.nodup,
        (mem_matchingArrangement_iff G₁ idx₁).mpr ⟨es, hes, rfl⟩, ?_⟩
      rw [matchingHyperplane_map_iso f idx₁ idx₂ es hes.ne_nil hes.nodup]
      ext x
      simp only [mem_matchingHyperplane_iff_altEdgeSum, heseq]
  rw [← hmap, charPolySet_mapAffine]

/-- Reindexing the edges of `G` preserves the characteristic polynomial `charPolySet` of `MA(G)`. -/
theorem charPolySet_matchingArrangement_congr {V : Type*} (G : SimpleGraph V) {n : ℕ}
    (idx₁ idx₂ : G.edgeSet ≃ Fin n) :
    charPolySet (matchingArrangement G idx₁) = charPolySet (matchingArrangement G idx₂) :=
  charPolySet_matchingArrangement_iso (Iso.refl : G ≃g G) idx₁ idx₂

/-- For every nonempty finite affine arrangement `A` whose hyperplanes share a common point `p₀`,
`(charPolySet A).eval 1 = 0`. -/
theorem eval_one_charPolySet_of_mem_inter {K : Type*} [Field K] :
    ∀ (m : ℕ) {V P : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]
      [AffineSpace V P] (A : Finset (AffineHyperplane K P)),
      A.card = m → A.Nonempty → (∃ p₀ : P, ∀ H ∈ A, p₀ ∈ H) →
      (charPolySet A).eval 1 = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro V P _ _ _ _ A hcard hne ⟨p₀, hp₀⟩
    classical
    obtain ⟨H₀, hH₀⟩ := hne
    by_cases he : A.erase H₀ = ∅
    · have hA_eq : A = {H₀} := by
        ext H
        simp only [Finset.mem_singleton]
        refine ⟨fun hH ↦ by_contra fun hne' ↦ ?_, fun hH ↦ hH ▸ hH₀⟩
        have hmem : H ∈ A.erase H₀ := Finset.mem_erase.mpr ⟨hne', hH⟩
        rw [he] at hmem
        exact Finset.notMem_empty H hmem
      rw [hA_eq, charPolySet_singleton, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_pow, Polynomial.eval_X, one_pow, one_pow, sub_self]
    · obtain ⟨H₁, hH₁⟩ := Finset.ne_empty_iff_nonempty.mp he
      have hH₁_ne : H₁ ≠ H₀ := (Finset.mem_erase.mp hH₁).1
      have hH₁_mem : H₁ ∈ A := (Finset.mem_erase.mp hH₁).2
      have hinter₁ : ((H₀ : Set P) ∩ (H₁ : Set P)).Nonempty :=
        ⟨p₀, hp₀ H₀ hH₀, hp₀ H₁ hH₁_mem⟩
      have hcard_erase : (A.erase H₀).card < m := by
        rw [← hcard]; exact Finset.card_erase_lt_of_mem hH₀
      have heval_erase : (charPolySet (A.erase H₀)).eval 1 = 0 :=
        ih _ hcard_erase (A.erase H₀) rfl ⟨H₁, hH₁⟩
          ⟨p₀, fun H hH ↦ hp₀ H (Finset.erase_subset H₀ A hH)⟩
      have hrest_ne : (restrictAffine A H₀).Nonempty :=
        ⟨restrictHyperplane hH₁_ne hinter₁,
          mem_restrictAffine_iff.mpr ⟨H₁, hH₁_mem, hH₁_ne, hinter₁, rfl⟩⟩
      have hrest_card_lt : (restrictAffine A H₀).card < m := by
        have hle2 : (restrictAffine A H₀).card ≤ (A.erase H₀).card := by
          refine Finset.card_le_card_of_injOn
            (fun K' ↦ if h : K' ∈ restrictAffine A H₀ then
              (mem_restrictAffine_iff.mp h).choose else H₀)
            (fun K' hK' ↦ by
              dsimp only
              simp only [Finset.mem_coe] at hK'
              split_ifs
              have hspec := (mem_restrictAffine_iff.mp hK').choose_spec
              exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hspec.2.choose, hspec.1⟩))
            (fun K₁ hK₁ K₂ hK₂ heq ↦ by
              dsimp only at heq
              simp only [Finset.mem_coe] at hK₁ hK₂
              split_ifs at heq
              obtain ⟨_, hne₁, hint₁, hK1⟩ := (mem_restrictAffine_iff.mp hK₁).choose_spec
              obtain ⟨_, hne₂, hint₂, hK2⟩ := (mem_restrictAffine_iff.mp hK₂).choose_spec
              rw [← hK1, ← hK2]
              ext x
              simp only [mem_restrictHyperplane_iff, heq])
        exact lt_of_le_of_lt hle2 hcard_erase
      have hrest_mem : ∀ K' ∈ restrictAffine A H₀, (⟨p₀, hp₀ H₀ hH₀⟩ : ↥H₀) ∈ K' := by
        intro K' hK'
        obtain ⟨H, hHA, hne', hinter', rfl⟩ := mem_restrictAffine_iff.mp hK'
        exact (mem_restrictHyperplane_iff hne' hinter').mpr (hp₀ H hHA)
      have heval_rest : (charPolySet (restrictAffine A H₀)).eval 1 = 0 :=
        ih _ hrest_card_lt (restrictAffine A H₀) rfl hrest_ne ⟨⟨p₀, hp₀ H₀ hH₀⟩, hrest_mem⟩
      rw [charPolySet_eq_sub hH₀, Polynomial.eval_sub, heval_erase, heval_rest, sub_zero]

end TransportAndCentralEval

/-! ### 3. Small-Graph Witnesses (`⊥`, `K₂`, `P₃`) -/

section SmallGraphWitnesses

/-- The edgeless graph `⊥` has empty matching arrangement and characteristic polynomial `1`. -/
theorem charPolySet_matchingArrangement_bot {V : Type*}
    (edgeIdx : (⊥ : SimpleGraph V).edgeSet ≃ Fin 0) :
    charPolySet (matchingArrangement (⊥ : SimpleGraph V) edgeIdx) = 1 := by
  have hempty : matchingArrangement (⊥ : SimpleGraph V) edgeIdx = ∅ := by
    ext H
    simp only [mem_matchingArrangement_iff, Finset.notMem_empty, iff_false, not_exists]
    intro es hes _
    obtain ⟨e, _⟩ := List.exists_mem_of_ne_nil es hes.ne_nil
    exact IsEmpty.false (edgeIdx e)
  rw [hempty, charPolySet_empty, finrank_euclideanSpace_fin, pow_zero]

/-- Canonical edge indexing `(⊤ : SimpleGraph (Fin 2)).edgeSet ≃ Fin 1`. -/
noncomputable def k2EdgeIdx : (⊤ : SimpleGraph (Fin 2)).edgeSet ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ⟨s(0, 1), by decide⟩
  left_inv e := by
    rcases e with ⟨e, he⟩
    refine Subtype.ext ?_
    refine Sym2.ind (fun a b ↦ ?_) e he
    intro hab
    fin_cases a <;> fin_cases b
    · exact (hab rfl).elim
    · rfl
    · exact Sym2.eq_swap
    · exact (hab rfl).elim
  right_inv i := by fin_cases i; rfl

/-- The matching arrangement of `K₂` in `ℝ¹` has characteristic polynomial `X - 1`. -/
theorem charPolySet_matchingArrangement_k2 :
    charPolySet (matchingArrangement (⊤ : SimpleGraph (Fin 2)) k2EdgeIdx) =
      Polynomial.X - 1 := by
  let e₀ : (⊤ : SimpleGraph (Fin 2)).edgeSet := k2EdgeIdx.symm 0
  let w₀ : (⊤ : SimpleGraph (Fin 2)).Walk (0 : Fin 2) (1 : Fin 2) :=
    Walk.cons (by decide) Walk.nil
  have hw₀_path : w₀.IsPath := by
    simp [w₀, Walk.isPath_def, Walk.support_cons, Walk.support_nil]
  have hw₀_nil : ¬ w₀.Nil := by simp [w₀]
  have hes₀ : (⊤ : SimpleGraph (Fin 2)).IsMatchingSequence [e₀] :=
    Or.inl ⟨0, 1, w₀, hw₀_path, hw₀_nil, by simp [w₀, e₀, k2EdgeIdx]⟩
  have hsing : matchingArrangement (⊤ : SimpleGraph (Fin 2)) k2EdgeIdx =
      {matchingHyperplane k2EdgeIdx [e₀] hes₀.ne_nil hes₀.nodup} := by
    ext H
    simp only [mem_matchingArrangement_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨es, hes, rfl⟩
      have hlen1 : es.length = 1 := by
        have hle := List.toFinset_card_of_nodup hes.nodup
        have huniv : es.toFinset.card ≤ Fintype.card (Fin 1) := by
          let _ : Fintype (⊤ : SimpleGraph (Fin 2)).edgeSet :=
            Fintype.ofEquiv (Fin 1) k2EdgeIdx.symm
          have hc : Fintype.card (⊤ : SimpleGraph (Fin 2)).edgeSet = Fintype.card (Fin 1) :=
            Fintype.card_congr k2EdgeIdx
          rw [← hc]
          exact Finset.card_le_univ _
        have hpos : 0 < es.length := List.length_pos_of_ne_nil hes.ne_nil
        simp only [Fintype.card_fin] at huniv
        omega
      obtain ⟨e, rfl⟩ := List.length_eq_one_iff.mp hlen1
      have heeq : e = e₀ := k2EdgeIdx.injective (Subsingleton.elim _ _)
      subst heeq
      rfl
    · rintro rfl
      exact ⟨[e₀], hes₀, rfl⟩
  rw [hsing, charPolySet_singleton, finrank_euclideanSpace_fin, pow_one, pow_zero]

/-- Canonical edge indexing `(pathGraph 3).edgeSet ≃ Fin 2` mapping `0–1 ↦ 0` and `1–2 ↦ 1`. -/
noncomputable def p3EdgeIdx : (pathGraph 3).edgeSet ≃ Fin 2 where
  toFun e := by
    classical exact if e.val = s(0, 1) then 0 else 1
  invFun i := match i with
    | 0 => ⟨s(0, 1), by rw [mem_edgeSet, pathGraph_adj]; left; rfl⟩
    | 1 => ⟨s(1, 2), by rw [mem_edgeSet, pathGraph_adj]; left; rfl⟩
  left_inv e := by
    classical
    rcases e with ⟨e, he⟩
    refine Subtype.ext ?_
    refine Sym2.ind (fun a b ↦ ?_) e he
    intro hab
    rw [mem_edgeSet, pathGraph_adj] at hab
    fin_cases a <;> fin_cases b <;> simp at hab ⊢
  right_inv i := by
    classical
    fin_cases i
    · simp
    · simp [show (s((1 : Fin 3), (2 : Fin 3)) : Sym2 (Fin 3)) ≠ s(0, 1) by decide]

/-- The matching arrangement of `P₃ = pathGraph 3` in `ℝ²` has characteristic polynomial
`(X - 1) * (X - 2)`. -/
theorem charPolySet_matchingArrangement_pathGraph_three :
    charPolySet (matchingArrangement (pathGraph 3) p3EdgeIdx) =
      (Polynomial.X - 1) * (Polynomial.X - 2) := by
  let A := matchingArrangement (pathGraph 3) p3EdgeIdx
  refine charPolySet_eq_of_forall_prime_ge
    (isRationalArrangement_matchingArrangement (pathGraph 3) _)
    (P := (Polynomial.X - 1) * (Polynomial.X - 2)) (N₀ := 2) fun p hp_prime hp2 ↦ ?_
  let e0 : (pathGraph 3).edgeSet := p3EdgeIdx.symm 0
  let e1 : (pathGraph 3).edgeSet := p3EdgeIdx.symm 1
  have hw01 : (pathGraph 3).Adj 0 1 := by rw [pathGraph_adj]; left; rfl
  have hw12 : (pathGraph 3).Adj 1 2 := by rw [pathGraph_adj]; left; rfl
  have he0_eq : e0 = ⟨s(0, 1), hw01⟩ := rfl
  have he1_eq : e1 = ⟨s(1, 2), hw12⟩ := rfl
  have hseq0 : (pathGraph 3).IsMatchingSequence [e0] := by
    let w : (pathGraph 3).Walk 0 1 := Walk.cons hw01 Walk.nil
    exact Or.inl ⟨0, 1, w, by simp [w, Walk.isPath_def], by simp [w], by simp [w, e0, he0_eq]⟩
  have hseq1 : (pathGraph 3).IsMatchingSequence [e1] := by
    let w : (pathGraph 3).Walk 1 2 := Walk.cons hw12 Walk.nil
    exact Or.inl ⟨1, 2, w, by simp [w, Walk.isPath_def], by simp [w], by simp [w, e1, he1_eq]⟩
  have hseq01 : (pathGraph 3).IsMatchingSequence [e0, e1] := by
    let w : (pathGraph 3).Walk 0 2 := Walk.cons hw01 (Walk.cons hw12 Walk.nil)
    exact Or.inl ⟨0, 2, w, by simp [w, Walk.isPath_def], by simp [w],
      by simp [w, e0, e1, he0_eq, he1_eq]⟩
  have hseq_sub : ∀ {es : List (pathGraph 3).edgeSet}, (pathGraph 3).IsMatchingSequence es →
      es = [e0] ∨ es = [e1] ∨ es = [e0, e1] ∨ es = [e1, e0] := by
    intro es hes
    have hcases : ∀ e : (pathGraph 3).edgeSet, e = e0 ∨ e = e1 := fun e ↦ by
      rcases h : p3EdgeIdx e with ⟨k, hk⟩
      match k, hk with
      | 0, _ => exact Or.inl (p3EdgeIdx.injective (h.trans (by simp [e0])))
      | 1, _ => exact Or.inr (p3EdgeIdx.injective (h.trans (by simp [e1])))
    have hlen : es.length = 1 ∨ es.length = 2 := by
      have _ : Fintype (pathGraph 3).edgeSet := Fintype.ofEquiv (Fin 2) p3EdgeIdx.symm
      have hcard : Fintype.card (pathGraph 3).edgeSet = 2 := by
        simpa using Fintype.card_congr p3EdgeIdx
      have hcard_es : es.toFinset.card = es.length := List.toFinset_card_of_nodup hes.nodup
      have huniv : es.toFinset.card ≤ Fintype.card (pathGraph 3).edgeSet := Finset.card_le_univ _
      have hpos : 0 < es.length := List.length_pos_of_ne_nil hes.ne_nil
      omega
    rcases hlen with hlen1 | hlen2
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen1
      rcases hcases a with rfl | rfl <;> tauto
    · rcases es with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hlen2
      have hnod := hes.nodup
      simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true] at hnod
      rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl
      · exact (hnod.1 rfl).elim
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact (hnod.1 rfl).elim
  have hiff : ∀ y : Fin 2 → ZMod p,
      y ∈ modComplement (ZMod p) A ↔ y 0 ≠ 0 ∧ y 1 ≠ 0 ∧ y 0 ≠ y 1 := by
    intro y
    rw [mem_modComplement_matchingArrangement_iff_isProperWeightFn]
    constructor
    · intro hp
      have h1 := hp [e0] hseq0
      have h2 := hp [e1] hseq1
      have h3 := hp [e0, e1] hseq01
      simp only [altEdgeSum_cons, altEdgeSum_nil, sub_zero, ne_eq, sub_eq_zero] at h1 h2 h3
      exact ⟨by simpa [e0] using h1, by simpa [e1] using h2, by simpa [e0, e1] using h3⟩
    · rintro ⟨hy0, hy1, hy01⟩ es hes
      rcases hseq_sub hes with rfl | rfl | rfl | rfl
      · simpa [e0] using hy0
      · simpa [e1] using hy1
      · simpa [e0, e1, sub_eq_zero] using hy01
      · simpa [e0, e1, sub_eq_zero] using hy01.symm
  let _ : DecidablePred (· ∈ modComplement (ZMod p) A) := fun _ ↦ Classical.propDecidable _
  let S : Finset (Fin 2 → ZMod p) := Finset.univ.filter fun y ↦ y 0 ≠ 0 ∧ y 1 ≠ 0 ∧ y 0 ≠ y 1
  have hS_eq : (Finset.univ.filter (· ∈ modComplement (ZMod p) A)) = S := by
    ext y; simp [S, hiff y]
  have hcard : Nat.card ↥(modComplement (ZMod p) A) = S.card := by
    rw [natCard_modComplement_eq_card_filter, hS_eq]
  have hS_bij : S.card = (Finset.univ.filter (fun a : ZMod p ↦ a ≠ 0)).sum
      fun a ↦ ((Finset.univ.filter (fun b : ZMod p ↦ b ≠ 0 ∧ a ≠ b)).card) := by
    let T := (Finset.univ.filter (fun a : ZMod p ↦ a ≠ 0)).sigma
      fun a ↦ Finset.univ.filter (fun b : ZMod p ↦ b ≠ 0 ∧ a ≠ b)
    have hcardT : S.card = T.card := by
      refine Finset.card_bij (fun y _ ↦ ⟨y 0, y 1⟩)
        (fun y hy ↦ by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          simp [T, hy])
        (fun y₁ _ y₂ _ h ↦ by
          funext i; fin_cases i
          · exact congrArg Sigma.fst h
          · exact congrArg Sigma.snd h)
        (fun z hz ↦ by
          simp only [T, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hz
          refine ⟨![z.1, z.2], by simp [S, hz], rfl⟩)
    rw [hcardT, Finset.card_sigma]
  have hfilt0 : (Finset.univ.filter (fun a : ZMod p ↦ a ≠ 0)).card = p - 1 := by
    have hcomp : Finset.univ.filter (fun a : ZMod p ↦ a ≠ 0) = Finset.univ.erase (0 : ZMod p) := by
      ext a; simp [Finset.mem_erase]
    rw [hcomp, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
  have hfilt1 : ∀ a ∈ Finset.univ.filter (fun a : ZMod p ↦ a ≠ 0),
      (Finset.univ.filter (fun b : ZMod p ↦ b ≠ 0 ∧ a ≠ b)).card = p - 2 := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_filter.mp ha).2
    have hcomp : Finset.univ.filter (fun b : ZMod p ↦ b ≠ 0 ∧ a ≠ b) =
        Finset.univ \ ({0, a} : Finset (ZMod p)) := by
      ext b; simp [Finset.mem_sdiff, and_comm, eq_comm]
    have hpair : ({0, a} : Finset (ZMod p)).card = 2 := Finset.card_pair ha0.symm
    rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card,
      hpair]
  have hScard : S.card = (p - 1) * (p - 2) := by
    rw [hS_bij, Finset.sum_congr rfl hfilt1, Finset.sum_const, hfilt0, smul_eq_mul]
  have hpge2 : 2 ≤ p := hp_prime.out.two_le
  rw [hcard, hScard, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
  rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub hp2]
  simp

end SmallGraphWitnesses

end HyperplaneArrangement
