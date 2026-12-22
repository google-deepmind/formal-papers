module

public import PaperLib.Computability.Complexity.PolynomialTime.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Graph Isomorphism: Canonical Encoding and Decision Language

This module provides canonical finite-graph complexity infrastructure for the Graph Isomorphism
problem (`PaperLib.Computability.graphIsoLanguage`) on pairs of finite simple graphs
`Σ n : ℕ, SimpleGraph (Fin n)`, an injective unary-delimited adjacency-matrix encoding
(`PaperLib.Computability.encodeFinSimpleGraph`, `PaperLib.Computability.encodeGraphPair`) whose
bit-lengths satisfy `2 ≤ (encodeGraphPair I).length`, and structural equivalence and non-vacuity
witnesses proved under standard Lean axioms.

## Main definitions

- `PaperLib.Computability.encodeFinSimpleGraph`: unary-delimited row-major adjacency-matrix
  encoding of a finite simple graph `Σ n : ℕ, SimpleGraph (Fin n)`.
- `PaperLib.Computability.encodeGraphPair`: disjoint-sum pair encoding combining two finite simple
  graph encodings via `_root_.Computability.encodeProdList`.
- `PaperLib.Computability.graphIsoLanguage`: the Graph Isomorphism decision language of pairs of
  finite simple graphs admitting a graph isomorphism `G.2 ≃g H.2`.

## Main results

- `PaperLib.Computability.length_encodeFinSimpleGraph`,
  `PaperLib.Computability.encodeFinSimpleGraph_injective`: exact encoding length and injectivity
  of `PaperLib.Computability.encodeFinSimpleGraph`.
- `PaperLib.Computability.encodeGraphPair_apply`, `PaperLib.Computability.length_encodeGraphPair`,
  `PaperLib.Computability.two_le_length_encodeGraphPair`,
  `PaperLib.Computability.one_le_logb_two_length_encodeGraphPair`,
  `PaperLib.Computability.encodeGraphPair_injective`: pair evaluation, encoding length bounds
  (`2 ≤ L` and `1 ≤ log₂ L`), and injectivity of `PaperLib.Computability.encodeGraphPair`.
- `PaperLib.Computability.mem_graphIsoLanguage_iff`,
  `PaperLib.Computability.graphIsoLanguage_refl`,
  `PaperLib.Computability.graphIsoLanguage_symm`,
  `PaperLib.Computability.graphIsoLanguage_trans`,
  `PaperLib.Computability.not_mem_graphIsoLanguage_of_card_ne`,
  `PaperLib.Computability.exists_mem_and_not_mem_graphIsoLanguage`: membership characterization,
  equivalence properties, vertex-cardinality obstruction, and non-vacuity witnesses under
  standard Lean axioms.

## References

* L. Babai, *Graph Isomorphism in Quasipolynomial Time* (2016), Proceedings of the 48th Annual ACM
  SIGACT Symposium on Theory of Computing (STOC 2016), 684--697, Section 2,
  doi:10.1145/2897518.2897542.
* Keita Ishizuka, *The Closure of LCD-to-GI Reductions via Generalized Inner Products*,
  arXiv:2605.23120 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Computability

/-- Canonical bit-string encoding of a finite simple graph `G : Σ n : ℕ, SimpleGraph (Fin n)`,
consisting of a unary vertex-count prefix `List.replicate G.1 true ++ [false]` followed by the
`G.1 * G.1` row-major adjacency-matrix bits `decide (G.2.Adj i j)`. -/
noncomputable def encodeFinSimpleGraph (G : Σ n : ℕ, SimpleGraph (Fin n)) : List Bool :=
  let _ := Classical.decRel G.2.Adj
  List.replicate G.1 true ++ [false] ++
    (List.finRange G.1).flatMap fun i ↦
      (List.finRange G.1).map fun j ↦ decide (G.2.Adj i j)

/-- Bit-length of `PaperLib.Computability.encodeFinSimpleGraph G`: `G.1 + 1` prefix bits plus
`G.1 * G.1` adjacency-matrix bits. -/
@[simp, grind =]
theorem length_encodeFinSimpleGraph (G : Σ n : ℕ, SimpleGraph (Fin n)) :
    (encodeFinSimpleGraph G).length = G.1 + 1 + G.1 * G.1 := by
  dsimp [encodeFinSimpleGraph]
  simp [List.length_flatMap, List.map_const']
  omega

private lemma eq_of_replicate_true_cons_false {n m : ℕ} {A B : List Bool}
    (h : List.replicate n true ++ false :: A = List.replicate m true ++ false :: B) :
    n = m := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => rfl
    | succ m =>
      rw [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at h
      cases h
  | succ n ih =>
    cases m with
    | zero =>
      rw [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at h
      cases h
    | succ m =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      exact congrArg Nat.succ (ih h)

private lemma flatMap_eq_imp_forall {α β : Type*} {L : List α} {f g : α → List β}
    (hlen : ∀ x ∈ L, (f x).length = (g x).length)
    (heq : L.flatMap f = L.flatMap g) :
    ∀ x ∈ L, f x = g x := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons] at heq
    have ha_len : (f a).length = (g a).length := hlen a (by simp)
    have ⟨hfa, htail⟩ := List.append_inj heq ha_len
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx_t
    · exact hfa
    · exact ih (fun y hy ↦ hlen y (by simp [hy])) htail x hx_t

/-- `PaperLib.Computability.encodeFinSimpleGraph` is injective on
`Σ n : ℕ, SimpleGraph (Fin n)`. -/
theorem encodeFinSimpleGraph_injective : Function.Injective encodeFinSimpleGraph := by
  rintro ⟨n, G⟩ ⟨m, H⟩ h
  let _ := Classical.decRel G.Adj
  let _ := Classical.decRel H.Adj
  simp only [encodeFinSimpleGraph, List.append_assoc, List.singleton_append] at h
  obtain rfl : n = m := eq_of_replicate_true_cons_false h
  have hbits :
      (List.finRange n).flatMap
          (fun i ↦ (List.finRange n).map fun j ↦ decide (G.Adj i j)) =
        (List.finRange n).flatMap
          (fun i ↦ (List.finRange n).map fun j ↦ decide (H.Adj i j)) :=
    (List.cons.inj (List.append_cancel_left h)).2
  have hrow := flatMap_eq_imp_forall
    (f := fun i ↦ (List.finRange n).map fun j ↦ decide (G.Adj i j))
    (g := fun i ↦ (List.finRange n).map fun j ↦ decide (H.Adj i j))
    (fun _ _ ↦ by simp) hbits
  suffices hG : G = H by subst hG; rfl
  ext i j
  have hi := List.map_inj_left.mp (hrow i (List.mem_finRange i)) j (List.mem_finRange j)
  simpa only [decide_eq_decide] using hi

/-- Canonical disjoint-sum bit-string encoding of pairs `(G, H)` of finite simple graphs
`Σ n : ℕ, SimpleGraph (Fin n)`, combining the encodings of `G` and `H` via
`_root_.Computability.encodeProdList`. -/
noncomputable def encodeGraphPair :
    (Σ n : ℕ, SimpleGraph (Fin n)) × (Σ n : ℕ, SimpleGraph (Fin n)) → List (Bool ⊕ Bool) :=
  _root_.Computability.encodeProdList encodeFinSimpleGraph encodeFinSimpleGraph

/-- Pair evaluation of `PaperLib.Computability.encodeGraphPair`. -/
lemma encodeGraphPair_apply (G H : Σ n : ℕ, SimpleGraph (Fin n)) :
    encodeGraphPair (G, H) =
      (encodeFinSimpleGraph G).map Sum.inl ++ (encodeFinSimpleGraph H).map Sum.inr := by
  exact _root_.Computability.encodeProdList_apply encodeFinSimpleGraph encodeFinSimpleGraph G H

/-- Bit-length of `PaperLib.Computability.encodeGraphPair I`. -/
@[simp, grind =]
theorem length_encodeGraphPair
    (I : (Σ n : ℕ, SimpleGraph (Fin n)) × (Σ n : ℕ, SimpleGraph (Fin n))) :
    (encodeGraphPair I).length =
      (I.1.1 + 1 + I.1.1 * I.1.1) + (I.2.1 + 1 + I.2.1 * I.2.1) := by
  simp only [encodeGraphPair, _root_.Computability.length_encodeProdList,
    length_encodeFinSimpleGraph]

/-- Every encoded graph pair has bit-length at least `2`, preventing `L < 2` boundary
degeneracies in base-2 logarithmic bounds. -/
theorem two_le_length_encodeGraphPair
    (I : (Σ n : ℕ, SimpleGraph (Fin n)) × (Σ n : ℕ, SimpleGraph (Fin n))) :
    2 ≤ (encodeGraphPair I).length := by
  rw [length_encodeGraphPair]
  omega

/-- Every encoded graph pair has base-2 logarithmic length at least `1`. -/
theorem one_le_logb_two_length_encodeGraphPair
    (I : (Σ n : ℕ, SimpleGraph (Fin n)) × (Σ n : ℕ, SimpleGraph (Fin n))) :
    1 ≤ Real.logb 2 (encodeGraphPair I).length := by
  have h2 : (2 : ℝ) ≤ (encodeGraphPair I).length := by
    exact_mod_cast two_le_length_encodeGraphPair I
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
  simpa using h2

/-- `PaperLib.Computability.encodeGraphPair` is injective on pairs of finite simple graphs
`Σ n : ℕ, SimpleGraph (Fin n)`. -/
theorem encodeGraphPair_injective : Function.Injective encodeGraphPair := by
  rintro ⟨G₁, H₁⟩ ⟨G₂, H₂⟩ h
  have hG : encodeFinSimpleGraph G₁ = encodeFinSimpleGraph G₂ := by
    have hflt := congrArg (List.filterMap Sum.getLeft?) h
    simpa [encodeGraphPair_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  have hH : encodeFinSimpleGraph H₁ = encodeFinSimpleGraph H₂ := by
    have hflt := congrArg (List.filterMap Sum.getRight?) h
    simpa [encodeGraphPair_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  exact Prod.ext (encodeFinSimpleGraph_injective hG) (encodeFinSimpleGraph_injective hH)

/-- The canonical Graph Isomorphism decision language: pairs `(G, H)` of finite simple graphs
`Σ n : ℕ, SimpleGraph (Fin n)` for which `G.2 ≃g H.2` is nonempty. -/
def graphIsoLanguage :
    Set ((Σ n : ℕ, SimpleGraph (Fin n)) × (Σ n : ℕ, SimpleGraph (Fin n))) :=
  {I | Nonempty (I.1.2 ≃g I.2.2)}

/-- Membership characterization for `PaperLib.Computability.graphIsoLanguage`. -/
lemma mem_graphIsoLanguage_iff
    {I : (Σ n : ℕ, SimpleGraph (Fin n)) × (Σ n : ℕ, SimpleGraph (Fin n))} :
    I ∈ graphIsoLanguage ↔ Nonempty (I.1.2 ≃g I.2.2) := by rfl

/-- Reflexivity of `PaperLib.Computability.graphIsoLanguage`: `(G, G) ∈ graphIsoLanguage`. -/
theorem graphIsoLanguage_refl (G : Σ n : ℕ, SimpleGraph (Fin n)) :
    (G, G) ∈ graphIsoLanguage :=
  ⟨SimpleGraph.Iso.refl⟩

/-- Symmetry of `PaperLib.Computability.graphIsoLanguage`: `(G, H) ∈ graphIsoLanguage` implies
`(H, G) ∈ graphIsoLanguage`. -/
theorem graphIsoLanguage_symm {G H : Σ n : ℕ, SimpleGraph (Fin n)}
    (h : (G, H) ∈ graphIsoLanguage) : (H, G) ∈ graphIsoLanguage :=
  let ⟨e⟩ := mem_graphIsoLanguage_iff.mp h
  ⟨e.symm⟩

/-- Transitivity of `PaperLib.Computability.graphIsoLanguage`: `(G, H) ∈ graphIsoLanguage` and
`(H, K) ∈ graphIsoLanguage` imply `(G, K) ∈ graphIsoLanguage`. -/
theorem graphIsoLanguage_trans {G H K : Σ n : ℕ, SimpleGraph (Fin n)}
    (hGH : (G, H) ∈ graphIsoLanguage) (hHK : (H, K) ∈ graphIsoLanguage) :
    (G, K) ∈ graphIsoLanguage :=
  let ⟨e₁⟩ := mem_graphIsoLanguage_iff.mp hGH
  let ⟨e₂⟩ := mem_graphIsoLanguage_iff.mp hHK
  ⟨e₁.trans e₂⟩

/-- Graphs with unequal vertex counts cannot be isomorphic: `G.1 ≠ H.1` implies
`(G, H) ∉ graphIsoLanguage`. -/
theorem not_mem_graphIsoLanguage_of_card_ne {G H : Σ n : ℕ, SimpleGraph (Fin n)}
    (h : G.1 ≠ H.1) : (G, H) ∉ graphIsoLanguage := by
  rw [mem_graphIsoLanguage_iff]
  rintro ⟨e⟩
  have hcard := Fintype.card_congr e.toEquiv
  simp only [Fintype.card_fin] at hcard
  exact h hcard

private def yesWitnessGraphIso :
    (Σ n : ℕ, SimpleGraph (Fin n)) × (Σ n : ℕ, SimpleGraph (Fin n)) :=
  (⟨2, ⊤⟩, ⟨2, ⊤⟩)

private def noWitnessGraphIso :
    (Σ n : ℕ, SimpleGraph (Fin n)) × (Σ n : ℕ, SimpleGraph (Fin n)) :=
  (⟨2, ⊥⟩, ⟨2, ⊤⟩)

private theorem yesWitnessGraphIso_mem : yesWitnessGraphIso ∈ graphIsoLanguage :=
  ⟨SimpleGraph.Iso.refl⟩

private theorem noWitnessGraphIso_not_mem : noWitnessGraphIso ∉ graphIsoLanguage := by
  rw [mem_graphIsoLanguage_iff]
  rintro ⟨e⟩
  have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
  exact e.symm.map_rel_iff.mpr hadj

/-- Non-vacuity: `PaperLib.Computability.graphIsoLanguage` contains both yes- and
no-instances. -/
theorem exists_mem_and_not_mem_graphIsoLanguage :
    ∃ I₁ I₂ : (Σ n : ℕ, SimpleGraph (Fin n)) × (Σ n : ℕ, SimpleGraph (Fin n)),
      I₁ ∈ graphIsoLanguage ∧ I₂ ∉ graphIsoLanguage :=
  ⟨yesWitnessGraphIso, noWitnessGraphIso, yesWitnessGraphIso_mem, noWitnessGraphIso_not_mem⟩

end PaperLib.Computability
