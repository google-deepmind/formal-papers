module

public import PaperLib.Combinatorics.GraphConvexity.MonophonicStructure
public import PaperLib.Computability.Complexity.Bipartite

import PaperLib.Combinatorics.GraphConvexity.ChordalPaths
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
import Mathlib.Tactic.FinCases

/-!
# Complexity of Monophonic Hull Computation and Half-Space Separation

This module develops deterministic polynomial-time hull algorithms and $\mathrm{NP}$ half-space
separation theory for monophonic graph convexity and encoded finite convexity spaces under standard
Lean axioms:

1. **Generic $\mathrm{NP}$ half-space separation (`Computability.inNP_of_polyTimeHullConvexity`)**:
   for any finite-alphabet encoded convexity family whose convex hull membership is decidable in
   polynomial time, half-space separability of two encoded subsets belongs to `Computability.InNP`.
2. **Polynomial-time monophonic hull and graph separation (`SimpleGraph`)**:
   - Canonical carriers `SimpleGraph.FinGraphSubset` and `SimpleGraph.FinGraphSepInstance` with
     injective encodings `SimpleGraph.encodeFinGraphSubset` and `SimpleGraph.encodeFinGraphSep`.
   - Deterministic polynomial-time monophonic hull `SimpleGraph.monophonicHullList` and
     `SimpleGraph.monophonicHullFinGraph` built purely from `ArrayMachine` primitives via
     minimal-length external BFS paths (`SimpleGraph.reachList`, `SimpleGraph.hitsV`,
     `SimpleGraph.firstHit`, `SimpleGraph.hullStep`), proved exact via
     `SimpleGraph.Walk.isInducedPath_of_length_eq_dist` and the Dourado–Protti–Szwarcfiter
     clique-frontier theorem
     (`SimpleGraph.isMonophonicConvex_iff_forall_component_isClique_innerFrontier`).
   - Membership of monophonic convexity recognition in `InP`
     (`SimpleGraph.inP_isMonophonicConvexFinGraphLanguage`) and monophonic half-space separability
     in `InNP` (`SimpleGraph.inNP_monophonicHalfSpaceSeparableLanguage`), with positive
     (`pathGraph 3`) and negative ($K_2 + \overline{K_3}$) witnesses.

## Main declarations

- `Computability.inNP_of_polyTimeHullConvexity`
- `SimpleGraph.FinGraphSubset`, `SimpleGraph.encodeFinGraphSubset`,
  `SimpleGraph.FinGraphSepInstance`, `SimpleGraph.encodeFinGraphSep`
- `SimpleGraph.reachList`, `SimpleGraph.hitsV`, `SimpleGraph.firstHit`, `SimpleGraph.hullStep`,
  `SimpleGraph.monophonicHullList`, `SimpleGraph.monophonicHullFinGraph`,
  `SimpleGraph.computableInPolyTime_monophonicHullList`,
  `SimpleGraph.computableInPolyTime_monophonicHullFinGraph`
- `SimpleGraph.isMonophonicConvexFinGraphLanguage`,
  `SimpleGraph.inP_isMonophonicConvexFinGraphLanguage`,
  `SimpleGraph.monophonicHalfSpaceSeparableLanguage`,
  `SimpleGraph.inNP_monophonicHalfSpaceSeparableLanguage`,
  `SimpleGraph.pathGraphThreeSepWitness`, `SimpleGraph.k2JoinIndepThreeGraph`,
  `SimpleGraph.k2JoinIndepThreeSepWitness`
-/

@[expose] public section

namespace Computability

open PaperLib.Computability PaperLib.Computability.PolyCombinators

/-! ### Section 1: Shared Poly-Time Combinators and Generic NP Half-Space Separation -/

private lemma map_finRange_inj {n : ℕ} {f g : Fin n → Bool}
    (h : (List.finRange n).map f = (List.finRange n).map g) : f = g := funext fun i ↦ by
  have hg := congrArg (fun l : List Bool ↦ l.getD i.val false) h
  simpa [getD_map_finRange _ false i.isLt] using hg

private lemma fin_hull_iter_stabilizes {n : ℕ} (step : List Bool → List Bool) (init : List Bool)
    (H : Set (Fin n)) (hinit_len : init.length = n) (hstep_len : ∀ L, (step L).length = n)
    (hinit_sub : {v : Fin n | init.getD v.val false = true} ⊆ H)
    (hstep_mono : ∀ L,
      {v : Fin n | L.getD v.val false = true} ⊆ {v : Fin n | (step L).getD v.val false = true})
    (hstep_sub : ∀ L, {v : Fin n | L.getD v.val false = true} ⊆ H →
      {v : Fin n | (step L).getD v.val false = true} ⊆ H)
    (hfix : ∀ L, L.length = n →
      {v : Fin n | init.getD v.val false = true} ⊆ {v : Fin n | L.getD v.val false = true} →
      {v : Fin n | L.getD v.val false = true} ⊆ H →
      step L = L → {v : Fin n | L.getD v.val false = true} = H) :
    {v : Fin n | ((step^[n]) init).getD v.val false = true} = H := by
  classical
  let seq (k : ℕ) : List Bool := (step^[k]) init
  let Sset (k : ℕ) : Set (Fin n) := {v : Fin n | (seq k).getD v.val false = true}
  have hlen : ∀ k, (seq k).length = n := fun k ↦ by
    cases k with
    | zero => exact hinit_len
    | succ k => dsimp only [seq]; rw [Function.iterate_succ_apply']; exact hstep_len _
  have hmono : ∀ k, Sset k ⊆ Sset (k + 1) := fun k ↦ by
    dsimp only [Sset, seq]; rw [Function.iterate_succ_apply']; exact hstep_mono _
  have hinit_le : ∀ k, Sset 0 ⊆ Sset k := fun k ↦ by
    induction k with | zero => rfl | succ k ih => exact ih.trans (hmono k)
  have hsubH : ∀ k, Sset k ⊆ H := fun k ↦ by
    induction k with
    | zero => exact hinit_sub
    | succ k ih => dsimp only [Sset, seq]; rw [Function.iterate_succ_apply']; exact hstep_sub _ ih
  have hcard : ∀ k, Sset k = H ∨
      k ≤ (Finset.univ.filter fun v : Fin n ↦ (seq k).getD v.val false = true).card := fun k ↦ by
    induction k with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ k ih =>
      rcases ih with hkH | hkc
      · exact Or.inl (Set.Subset.antisymm (hsubH (k + 1)) (hkH ▸ hmono k))
      · by_cases heq : Sset (k + 1) = Sset k
        · have hstep_eq : step (seq k) = seq k := List.ext_getElem (by rw [hstep_len, hlen k])
            fun i hi₁ hi₂ ↦ by
              have hi : i < n := by rw [hlen k] at hi₂; exact hi₂
              have hm : (⟨i, hi⟩ : Fin n) ∈ Sset (k + 1) ↔ (⟨i, hi⟩ : Fin n) ∈ Sset k := by
                rw [heq]
              simpa [Sset, seq, Function.iterate_succ_apply', List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂] using hm
          exact Or.inl (Set.Subset.antisymm (hsubH (k + 1))
            ((hfix (seq k) (hlen k) (hinit_le k) (hsubH k) hstep_eq) ▸ hmono k))
        · have hss : Sset k ⊂ Sset (k + 1) := ssubset_of_subset_of_ne (hmono k) (Ne.symm heq)
          obtain ⟨v, hv1, hv0⟩ := Set.exists_of_ssubset hss
          have hsubF : (Finset.univ.filter fun w : Fin n ↦ (seq k).getD w.val false = true) ⊆
              (Finset.univ.filter fun w : Fin n ↦ (seq (k + 1)).getD w.val false = true) :=
            fun w hw ↦
              Finset.mem_filter.mpr ⟨Finset.mem_univ w, hmono k (Finset.mem_filter.mp hw).2⟩
          have hlt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsubF).mpr
            ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv1⟩,
              fun h ↦ hv0 (Finset.mem_filter.mp h).2⟩)
          exact Or.inr (by omega)
  rcases hcard n with hHn | hcn
  · exact hHn
  · have hle := Finset.card_filter_le (Finset.univ : Finset (Fin n))
      (fun v ↦ (seq n).getD v.val false = true)
    rw [Finset.card_fin] at hle
    have huniv :
        (Finset.univ.filter fun v : Fin n ↦ (seq n).getD v.val false = true) = Finset.univ :=
      Finset.eq_univ_of_card _
        (Nat.le_antisymm (hle.trans_eq (by simp)) (by simpa [Finset.card_fin] using hcn))
    exact Set.Subset.antisymm (hsubH n) (fun v _ ↦ by
      have hv : v ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ v
      rw [← huniv, Finset.mem_filter] at hv; exact hv.2)

private theorem inNP_of_polyTimeHull_sInter {α αΓ : Type} [Finite αΓ]
    (ea : α → List αΓ) (numVerts : α → ℕ) (leftBits rightBits : α → List Bool)
    (family : ∀ x : α, Set (Set (Fin (numVerts x))))
    (hsInter : ∀ x : α, ∀ ⦃D : Set (Set (Fin (numVerts x)))⦄, D ⊆ family x → ⋂₀ D ∈ family x)
    (hullTest : (α × List Bool) × ℕ → Bool)
    (hnumVerts : ComputableInPolyTime ea unaryUnit numVerts)
    (hleft : ComputableInPolyTime ea (id : List Bool → List Bool) leftBits)
    (hright : ComputableInPolyTime ea (id : List Bool → List Bool) rightBits)
    (hhull : ComputableInPolyTime
      (encodeProdList (encodeProdList ea (id : List Bool → List Bool)) unaryUnit)
      encodeBool hullTest)
    (hhull_spec : ∀ (x : α) (X : List Bool), X.length = numVerts x → ∀ v : Fin (numVerts x),
      hullTest ((x, X), v.val) = true ↔
        v ∈ Set.convexityHull (family x) {u : Fin (numVerts x) | X.getD u.val false = true}) :
    InNP ea {x : α |
      Set.AreHalfSpaceSeparable (family x)
        {u : Fin (numVerts x) | (leftBits x).getD u.val false = true}
        {u : Fin (numVerts x) | (rightBits x).getD u.val false = true}} := by
  let enc := encodeProdList ea (id : List Bool → List Bool)
  let encV := encodeProdList enc unaryUnit
  have hcompl : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : α × List Bool ↦ (List.range (numVerts p.1)).map fun i ↦ !(p.2.getD i false)) :=
    (pfst.comp hnumVerts).build_bool_list (pget_d (pfst.comp psnd) psnd).not
  have hchkLen := peq (psnd.comp (computableInPolyTime_length (id : List Bool → List Bool)))
    (pfst.comp hnumVerts)
  have hxV : ComputableInPolyTime encV ea (fun q : (α × List Bool) × ℕ ↦ q.1.1) := pfst.comp pfst
  have hwV : ComputableInPolyTime encV (id : List Bool → List Bool)
      (fun q : (α × List Bool) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hcV : ComputableInPolyTime encV (id : List Bool → List Bool)
      (fun q : (α × List Bool) × ℕ ↦
        (List.range (numVerts q.1.1)).map fun i ↦ !(q.1.2.getD i false)) := pfst.comp hcompl
  have hW := pget_d hwV psnd
  have hchkAll := (pfst.comp hnumVerts).forall_lt
    ((((pget_d (hxV.comp hleft) psnd).not.or hW).and
      ((pget_d (hxV.comp hright) psnd).not.or hW.not)).and
      (((((hxV.prodMk hwV).prodMk psnd).comp hhull).not.or hW).and
        ((((hxV.prodMk hcV).prodMk psnd).comp hhull).not.or hW.not)))
  let V : α × List Bool → Bool := fun p ↦ decide (p.2.length = numVerts p.1) &&
    (List.range (numVerts p.1)).all fun v ↦
      ((!((leftBits p.1).getD v false) || p.2.getD v false) &&
        (!((rightBits p.1).getD v false) || !(p.2.getD v false))) &&
      ((!(hullTest ((p.1, p.2), v)) || p.2.getD v false) &&
        (!(hullTest ((p.1, (List.range (numVerts p.1)).map fun i ↦ !(p.2.getD i false)), v)) ||
          !(p.2.getD v false)))
  obtain ⟨q, hq⟩ := hnumVerts.exists_output_length_poly
  refine inNP_iff.mpr ⟨q, V, hchkLen.and hchkAll, fun x ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, Set.areHalfSpaceSeparable_iff, Set.isHalfSpace_iff, V,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true']
  have hcompl_eq : ∀ (w : List Bool) (u : Fin (numVerts x)),
      ((List.range (numVerts x)).map fun i ↦ !(w.getD i false)).getD u.val false =
        !(w.getD u.val false) := fun w u ↦ getD_map_range_lt _ false u.isLt
  constructor
  · rintro ⟨H, ⟨hH, hHc⟩, hAH, hBH⟩; classical
    let w : List Bool := (List.finRange (numVerts x)).map fun u ↦ decide (u ∈ H)
    have hw_len : w.length = numVerts x := by simp [w]
    have hw_get : ∀ v : Fin (numVerts x), w.getD v.val false = true ↔ v ∈ H := fun v ↦ by
      rw [getD_map_finRange _ false v.isLt]; simp
    have hH_eq : {u : Fin (numVerts x) | w.getD u.val false = true} = H := by ext u; exact hw_get u
    let wc : List Bool := (List.range (numVerts x)).map fun i ↦ !(w.getD i false)
    have hwc_len : wc.length = numVerts x := by simp [wc]
    have hHc_eq : {u : Fin (numVerts x) | wc.getD u.val false = true} = Hᶜ := by
      ext u; rw [Set.mem_ofPred_eq, Set.mem_compl_iff, hcompl_eq, Bool.not_eq_true',
        Bool.eq_false_iff]; exact not_congr (hw_get u)
    refine ⟨w, by simpa [hw_len, length_unaryUnit] using hq x, hw_len, fun v hv ↦ ?_⟩
    let vf : Fin (numVerts x) := ⟨v, hv⟩
    have hwv : w.getD v false = true ↔ vf ∈ H := hw_get vf
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · by_cases h : (leftBits x).getD v false = true
      · exact Or.inr (hwv.mpr (hAH h))
      · exact Or.inl (Bool.eq_false_iff.mpr h)
    · by_cases h : (rightBits x).getD v false = true
      · exact Or.inr (Bool.eq_false_iff.mpr fun hm ↦ hBH h (hwv.mp hm))
      · exact Or.inl (Bool.eq_false_iff.mpr h)
    · by_cases h : hullTest ((x, w), v) = true
      · have hm := (hhull_spec x w hw_len vf).mp h
        rw [hH_eq, Set.convexityHull_eq_self hH] at hm; exact Or.inr (hwv.mpr hm)
      · exact Or.inl (Bool.eq_false_iff.mpr h)
    · by_cases h : hullTest ((x, wc), v) = true
      · have hm := (hhull_spec x wc hwc_len vf).mp h
        rw [hHc_eq, Set.convexityHull_eq_self hHc] at hm
        exact Or.inr (Bool.eq_false_iff.mpr fun hvH ↦ hm (hwv.mp hvH))
      · exact Or.inl (Bool.eq_false_iff.mpr h)
  · rintro ⟨w, -, hw_len, hloop⟩
    let H : Set (Fin (numVerts x)) := {u : Fin (numVerts x) | w.getD u.val false = true}
    let wc : List Bool := (List.range (numVerts x)).map fun i ↦ !(w.getD i false)
    have hwc_len : wc.length = numVerts x := by simp [wc]
    have hHc_eq : {u : Fin (numVerts x) | wc.getD u.val false = true} = Hᶜ := by
      ext u; rw [Set.mem_ofPred_eq, Set.mem_compl_iff, hcompl_eq, Bool.not_eq_true',
        Bool.eq_false_iff]; rfl
    have hHullH : Set.convexityHull (family x) H ⊆ H := fun v hv ↦ by
      have hht := (hhull_spec x w hw_len v).mpr hv
      rcases (hloop v.val v.isLt).2.1 with h | h
      · exact False.elim (Bool.noConfusion (h.symm.trans hht))
      · exact h
    have hHullHc : Set.convexityHull (family x) Hᶜ ⊆ Hᶜ := fun v hv ↦ by
      rw [← hHc_eq] at hv; have hht := (hhull_spec x wc hwc_len v).mpr hv
      rcases (hloop v.val v.isLt).2.2 with h | h
      · exact False.elim (Bool.noConfusion (h.symm.trans hht))
      · exact Bool.noConfusion ∘ fun heq ↦ h.symm.trans heq
    refine ⟨H,
      ⟨(Set.Subset.antisymm hHullH (Set.subset_convexityHull _ H)) ▸
          Set.convexityHull_mem_of_sInter (hsInter x) H,
        (Set.Subset.antisymm hHullHc (Set.subset_convexityHull _ Hᶜ)) ▸
          Set.convexityHull_mem_of_sInter (hsInter x) Hᶜ⟩,
      fun {u} hu ↦ ?_, fun {u} hu ↦ ?_⟩
    · rcases (hloop u.val u.isLt).1.1 with h | h
      · exact False.elim (Bool.noConfusion (h.symm.trans hu))
      · exact h
    · rcases (hloop u.val u.isLt).1.2 with h | h
      · exact False.elim (Bool.noConfusion (h.symm.trans hu))
      · exact fun heq ↦ Bool.noConfusion (h.symm.trans heq)

/-- **Generic $\mathrm{NP}$ Membership for Polynomial-Time-Hull Convexity Spaces**:
for any finite-alphabet encoding `ea`, vertex count `numVerts`, subset encoders `leftBits` and
`rightBits`, convexity space family `family`, and polynomial-time convex-hull membership decider
`hullTest` agreeing with `Set.convexityHull (family x)` on length-`numVerts x` bit lists, half-space
separability lies in `InNP ea`. -/
theorem inNP_of_polyTimeHullConvexity {α αΓ : Type} [Finite αΓ]
    (ea : α → List αΓ) (numVerts : α → ℕ) (leftBits rightBits : α → List Bool)
    (family : ∀ x : α, Set (Set (Fin (numVerts x))))
    (hfam : ∀ x : α, Set.IsConvexityFamily (family x))
    (hullTest : (α × List Bool) × ℕ → Bool)
    (hnumVerts : ComputableInPolyTime ea unaryUnit numVerts)
    (hleft : ComputableInPolyTime ea (id : List Bool → List Bool) leftBits)
    (hright : ComputableInPolyTime ea (id : List Bool → List Bool) rightBits)
    (hhull : ComputableInPolyTime
      (encodeProdList (encodeProdList ea (id : List Bool → List Bool)) unaryUnit)
      encodeBool hullTest)
    (hhull_spec : ∀ (x : α) (X : List Bool), X.length = numVerts x → ∀ v : Fin (numVerts x),
      hullTest ((x, X), v.val) = true ↔
        v ∈ Set.convexityHull (family x) {u : Fin (numVerts x) | X.getD u.val false = true}) :
    InNP ea {x : α |
      Set.AreHalfSpaceSeparable (family x)
        {u : Fin (numVerts x) | (leftBits x).getD u.val false = true}
        {u : Fin (numVerts x) | (rightBits x).getD u.val false = true}} :=
  inNP_of_polyTimeHull_sInter ea numVerts leftBits rightBits family
    (fun x ↦ (hfam x).sInter_mem) hullTest hnumVerts hleft hright hhull hhull_spec

end Computability

namespace SimpleGraph

/-! ### Section 2: Finite Graph Convexity Carriers, Poly-Time Monophonic Hull, and NP Separation -/

open Computability PaperLib.Computability

section Carriers

/-- Canonical carrier for a finite simple graph together with a Boolean-valued vertex subset. -/
structure FinGraphSubset where
  /-- The underlying finite simple graph. -/
  graph : SimpleGraph.FinGraph
  /-- Characteristic predicate of the vertex subset on `Fin graph.1`. -/
  subset : Fin graph.1 → Bool

/-- Extensionality for `SimpleGraph.FinGraphSubset`. -/
@[ext] theorem FinGraphSubset.ext {x y : FinGraphSubset}
    (hg : x.graph = y.graph) (hs : HEq x.subset y.subset) : x = y := by
  cases x; cases y; simp only at hg hs; subst hg; cases hs; rfl

/-- Canonical bit-string encoding of `x : FinGraphSubset`, pairing `SimpleGraph.encodeFinGraph`
with the vertex-subset bit-vector `(List.finRange x.graph.1).map x.subset`. -/
noncomputable def encodeFinGraphSubset (x : FinGraphSubset) : List (Bool ⊕ Bool) :=
  encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
    (x.graph, (List.finRange x.graph.1).map x.subset)

lemma encodeFinGraphSubset_def (x : FinGraphSubset) :
    encodeFinGraphSubset x =
      encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
        (x.graph, (List.finRange x.graph.1).map x.subset) := rfl

@[simp, grind =]
lemma length_encodeFinGraphSubset (x : FinGraphSubset) :
    (encodeFinGraphSubset x).length = x.graph.1 * x.graph.1 + x.graph.1 := by
  simp [encodeFinGraphSubset]

/-- Injectivity of `SimpleGraph.encodeFinGraphSubset`. -/
theorem encodeFinGraphSubset_injective : Function.Injective encodeFinGraphSubset := by
  rintro ⟨g₁, s₁⟩ ⟨g₂, s₂⟩ h
  have hp := encodeProdList_injective SimpleGraph.encodeFinGraph_injective Function.injective_id h
  obtain ⟨rfl, hs⟩ := Prod.ext_iff.mp hp
  exact FinGraphSubset.ext rfl (heq_of_eq (map_finRange_inj hs))

/-- Canonical carrier for the monophonic half-space separability decision problem: a finite simple
graph together with two Boolean vertex subsets `leftSet` and `rightSet`. -/
structure FinGraphSepInstance where
  /-- The underlying finite simple graph. -/
  graph : SimpleGraph.FinGraph
  /-- Characteristic predicate of the left vertex subset. -/
  leftSet : Fin graph.1 → Bool
  /-- Characteristic predicate of the right vertex subset. -/
  rightSet : Fin graph.1 → Bool

/-- Extensionality for `SimpleGraph.FinGraphSepInstance`. -/
@[ext] theorem FinGraphSepInstance.ext {x y : FinGraphSepInstance}
    (hg : x.graph = y.graph) (hl : HEq x.leftSet y.leftSet)
    (hr : HEq x.rightSet y.rightSet) : x = y := by
  cases x; cases y; simp only at hg hl hr; subst hg; cases hl; cases hr; rfl

/-- Canonical bit-string encoding of `I : FinGraphSepInstance`, pairing `encodeFinGraph I.graph`
with the pair of subset bit-vectors via `encodeProdList`. -/
noncomputable def encodeFinGraphSep (I : FinGraphSepInstance) : List (Bool ⊕ (Bool ⊕ Bool)) :=
  encodeProdList SimpleGraph.encodeFinGraph
    (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
    (I.graph, ((List.finRange I.graph.1).map I.leftSet, (List.finRange I.graph.1).map I.rightSet))

lemma encodeFinGraphSep_def (I : FinGraphSepInstance) :
    encodeFinGraphSep I =
      encodeProdList SimpleGraph.encodeFinGraph
        (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
        (I.graph,
          ((List.finRange I.graph.1).map I.leftSet, (List.finRange I.graph.1).map I.rightSet)) :=
  rfl

@[simp, grind =]
lemma length_encodeFinGraphSep (I : FinGraphSepInstance) :
    (encodeFinGraphSep I).length = I.graph.1 * I.graph.1 + 2 * I.graph.1 := by
  simp [encodeFinGraphSep]; omega

/-- Injectivity of `SimpleGraph.encodeFinGraphSep`. -/
theorem encodeFinGraphSep_injective : Function.Injective encodeFinGraphSep := by
  rintro ⟨g₁, l₁, r₁⟩ ⟨g₂, l₂, r₂⟩ h
  have hp := encodeProdList_injective SimpleGraph.encodeFinGraph_injective
    (encodeProdList_injective Function.injective_id Function.injective_id) h
  obtain ⟨rfl, hpair⟩ := Prod.ext_iff.mp hp
  obtain ⟨hl, hr⟩ := Prod.ext_iff.mp hpair
  exact FinGraphSepInstance.ext rfl
    (heq_of_eq (map_finRange_inj hl)) (heq_of_eq (map_finRange_inj hr))

end Carriers

section MonophonicHullAlgorithm

/-- Row-major adjacency bit `(u, v)` of a `SimpleGraph.FinGraph` (`false` if out of bounds). -/
noncomputable def finGraphAdjBit (I : SimpleGraph.FinGraph) (u v : ℕ) : Bool :=
  (SimpleGraph.encodeFinGraph I).getD (u * I.1 + v) false

private lemma encodeFinGraph_getD_entry (I : SimpleGraph.FinGraph) (i j : Fin I.1) :
    (SimpleGraph.encodeFinGraph I).getD (i.val * I.1 + j.val) false =
      let _ := Classical.decRel I.2.Adj; decide (I.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def,
    getElem?_flatMap_const (m := I.1) (fun _ ↦ by simp) _ i.val j.val j.isLt]
  simp [i.isLt, j.isLt]

private lemma finGraphAdjBit_eq_decide {I : SimpleGraph.FinGraph} {u v : ℕ}
    (hu : u < I.1) (hv : v < I.1) :
    finGraphAdjBit I u v =
      let _ := Classical.decRel I.2.Adj; decide (I.2.Adj ⟨u, hu⟩ ⟨v, hv⟩) :=
  encodeFinGraph_getD_entry I ⟨u, hu⟩ ⟨v, hv⟩

/-- Initial reachability bit-vector `N_I(u) \ C` for `SimpleGraph.reachList`. -/
noncomputable def reachInit (p : (SimpleGraph.FinGraph × List Bool) × ℕ) : List Bool :=
  (List.range p.1.1.1).map fun z ↦ finGraphAdjBit p.1.1 p.2 z && !(p.1.2.getD z false)

/-- One breadth-first reachability step inside `G - C` for `SimpleGraph.reachList`. -/
noncomputable def reachStep (q : (((SimpleGraph.FinGraph × List Bool) × ℕ) × ℕ) × List Bool) :
    List Bool :=
  (List.range q.1.1.1.1.1).map fun z ↦
    q.2.getD z false ||
      (!(q.1.1.1.2.getD z false) &&
        (List.range q.1.1.1.1.1).any fun y ↦ q.2.getD y false && finGraphAdjBit q.1.1.1.1 y z)

/-- Breadth-first reachability bit-vector of length `I.1` from `N_I(u) \ C` inside `G - C` in at
most `t` edges, built via `Computability.iterUnary`. -/
noncomputable def reachList (I : SimpleGraph.FinGraph) (C : List Bool) (u t : ℕ) : List Bool :=
  iterUnary reachStep reachInit ((I, C), u) t

lemma reachList_def (I : SimpleGraph.FinGraph) (C : List Bool) (u t : ℕ) :
    reachList I C u t = iterUnary reachStep reachInit ((I, C), u) t := rfl

@[simp]
lemma length_reachList (I : SimpleGraph.FinGraph) (C : List Bool) (u t : ℕ) :
    (reachList I C u t).length = I.1 := by
  cases t with
  | zero => simp [reachList, iterUnary_zero, reachInit]
  | succ t => simp [reachList, iterUnary_succ, reachStep]

/-- Predicate testing whether some vertex reachable from `N_I(u) \ C` in `G - C` within `≤ t`
steps is adjacent to `v`. -/
noncomputable def hitsV (I : SimpleGraph.FinGraph) (C : List Bool) (u v t : ℕ) : Bool :=
  (List.range I.1).any fun y ↦ (reachList I C u t).getD y false && finGraphAdjBit I y v

lemma hitsV_def (I : SimpleGraph.FinGraph) (C : List Bool) (u v t : ℕ) :
    hitsV I C u v t =
      (List.range I.1).any fun y ↦ (reachList I C u t).getD y false && finGraphAdjBit I y v := rfl

/-- Predicate testing whether `w` is adjacent to `v` and lies on a shortest walk from `u` to `v`
with all internal vertices outside `C`. -/
noncomputable def firstHit (I : SimpleGraph.FinGraph) (C : List Bool) (u v w : ℕ) : Bool :=
  (List.range I.1).any fun t ↦
    hitsV I C u v t && !((List.range t).any fun t' ↦ hitsV I C u v t') &&
      (reachList I C u t).getD w false && finGraphAdjBit I w v

lemma firstHit_def (I : SimpleGraph.FinGraph) (C : List Bool) (u v w : ℕ) :
    firstHit I C u v w =
      (List.range I.1).any fun t ↦
        hitsV I C u v t && !((List.range t).any fun t' ↦ hitsV I C u v t') &&
          (reachList I C u t).getD w false && finGraphAdjBit I w v := rfl

/-- One monophonic hull expansion step: retains `C` and adds every `w` lying on a minimal
external path via `firstHit` between two distinct non-adjacent vertices `u, v ∈ C`. -/
noncomputable def hullStep (I : SimpleGraph.FinGraph) (C : List Bool) : List Bool :=
  (List.range I.1).map fun w ↦
    C.getD w false ||
      (List.range I.1).any fun u ↦
        C.getD u false &&
          (List.range I.1).any fun v ↦
            C.getD v false && decide (u ≠ v) && !(finGraphAdjBit I u v) && firstHit I C u v w

lemma hullStep_def (I : SimpleGraph.FinGraph) (C : List Bool) :
    hullStep I C =
      (List.range I.1).map fun w ↦
        C.getD w false ||
          (List.range I.1).any fun u ↦
            C.getD u false &&
              (List.range I.1).any fun v ↦
                C.getD v false && decide (u ≠ v) && !(finGraphAdjBit I u v) &&
                  firstHit I C u v w := rfl

@[simp]
lemma length_hullStep (I : SimpleGraph.FinGraph) (C : List Bool) :
    (hullStep I C).length = I.1 := by
  simp [hullStep]

/-- Deterministic polynomial-time monophonic hull `SimpleGraph.monophonicHullList I S` computing
the bit-vector of `I.2.monophonicHull {u | S.getD u.1 false = true}` in `I.1` iterations of
`hullStep`. -/
noncomputable def monophonicHullList (I : SimpleGraph.FinGraph) (S : List Bool) : List Bool :=
  iterUnary (fun q ↦ hullStep q.1.1.1 q.2)
    (fun p ↦ (List.range p.1.1).map fun i ↦ p.2.getD i false) (I, S) I.1

lemma monophonicHullList_def (I : SimpleGraph.FinGraph) (S : List Bool) :
    monophonicHullList I S =
      iterUnary (fun q ↦ hullStep q.1.1.1 q.2)
        (fun p ↦ (List.range p.1.1).map fun i ↦ p.2.getD i false) (I, S) I.1 := rfl

@[simp]
lemma length_monophonicHullList (I : SimpleGraph.FinGraph) (S : List Bool) :
    (monophonicHullList I S).length = I.1 := by
  cases h : I.1 with
  | zero => simp [monophonicHullList, h, iterUnary_zero]
  | succ k => simp [monophonicHullList, h, iterUnary_succ]

/-- Monophonic convex hull on `SimpleGraph.FinGraph` subsets `S : Fin I.1 → Bool`. -/
noncomputable def monophonicHullFinGraph (I : SimpleGraph.FinGraph) (S : Fin I.1 → Bool) :
    Fin I.1 → Bool :=
  fun v ↦ (monophonicHullList I ((List.finRange I.1).map S)).getD v.val false

lemma monophonicHullFinGraph_def (I : SimpleGraph.FinGraph) (S : Fin I.1 → Bool) :
    monophonicHullFinGraph I S =
      fun v ↦ (monophonicHullList I ((List.finRange I.1).map S)).getD v.val false := rfl

private def ReachC (I : SimpleGraph.FinGraph) (C : List Bool) (u : Fin I.1) : ℕ → Fin I.1 → Prop
  | 0, z => I.2.Adj u z ∧ C.getD z.val false = false
  | t + 1, z =>
    ReachC I C u t z ∨ (C.getD z.val false = false ∧ ∃ y : Fin I.1, ReachC I C u t y ∧ I.2.Adj y z)

private lemma reachList_getD_eq_true_iff (I : SimpleGraph.FinGraph) (C : List Bool)
    (u z : Fin I.1) (t : ℕ) :
    (reachList I C u.val t).getD z.val false = true ↔ ReachC I C u t z := by
  induction t generalizing z with
  | zero =>
    rw [reachList, iterUnary_zero, reachInit, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range z.isLt, Option.map_some, Option.getD_some, Bool.and_eq_true,
      Bool.not_eq_true', finGraphAdjBit_eq_decide u.isLt z.isLt]
    let _ := Classical.decRel I.2.Adj; simp [ReachC]
  | succ t ih =>
    rw [reachList, iterUnary_succ, reachStep, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range z.isLt, Option.map_some, Option.getD_some, Bool.or_eq_true,
      Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true]
    simp only [List.mem_range, Bool.and_eq_true]
    change (reachList I C u.val t).getD z.val false = true ∨
      (C.getD z.val false = false ∧ ∃ y < I.1, (reachList I C u.val t).getD y false = true ∧
        finGraphAdjBit I y z.val = true) ↔ ReachC I C u (t + 1) z
    rw [ReachC, ih z]
    refine or_congr_right (and_congr_right fun _ ↦ ⟨?_, ?_⟩)
    · rintro ⟨y, hy, hry, hadj⟩
      rw [finGraphAdjBit_eq_decide hy z.isLt] at hadj
      let _ := Classical.decRel I.2.Adj
      exact ⟨⟨y, hy⟩, (ih ⟨y, hy⟩).mp hry, of_decide_eq_true hadj⟩
    · rintro ⟨y, hry, hadj⟩
      refine ⟨y.val, y.isLt, (ih y).mpr hry, ?_⟩
      rw [finGraphAdjBit_eq_decide y.isLt z.isLt]
      let _ := Classical.decRel I.2.Adj; exact decide_eq_true hadj

private lemma walk_of_reachC {I : SimpleGraph.FinGraph} {C : List Bool} {u z : Fin I.1} {t : ℕ}
    (h : ReachC I C u t z) :
    ∃ p : I.2.Walk u z, 1 ≤ p.length ∧ p.length ≤ t + 1 ∧
      ∀ i, 1 ≤ i → i ≤ p.length → C.getD (p.getVert i).val false = false := by
  induction t generalizing z with
  | zero =>
    obtain ⟨hadj, hz⟩ := h
    refine ⟨hadj.toWalk, rfl.le, by simp, fun i hi1 hi2 ↦ ?_⟩
    have hi : i = 1 := by simp at hi2; omega
    subst hi; simpa using hz
  | succ t ih =>
    rcases h with ht | ⟨hz, y, hy, hyz⟩
    · obtain ⟨p, hp1, hpt, hpC⟩ := ih ht; exact ⟨p, hp1, hpt.trans (Nat.le_succ _), hpC⟩
    · obtain ⟨p, hp1, hpt, hpC⟩ := ih hy
      refine ⟨p.concat hyz, by simp, by simp; omega, fun i hi1 hi2 ↦ ?_⟩
      rw [Walk.length_concat] at hi2
      rcases Nat.eq_or_lt_of_le hi2 with rfl | hilt
      · rw [← Walk.length_concat p hyz, Walk.getVert_length]; exact hz
      · have hil : i ≤ p.length := Nat.lt_succ_iff.mp hilt
        have hic : i ≤ (p.concat hyz).length := by rw [Walk.length_concat]; exact hi2
        have heq : (p.concat hyz).getVert i = p.getVert i := by
          rw [Walk.getVert_eq_support_getElem _ hic, Walk.getVert_eq_support_getElem _ hil]
          simp [Walk.support_concat, List.getElem_append_left (show i < p.support.length by
            rw [Walk.length_support]; omega)]
        rw [heq]; exact hpC i hi1 hil

private lemma reachC_of_walk_aux {I : SimpleGraph.FinGraph} {C : List Bool} {u : Fin I.1} :
    ∀ (m : ℕ) (z : Fin I.1) (p : I.2.Walk u z), p.length = m + 1 →
      (∀ i, 1 ≤ i → i ≤ p.length → C.getD (p.getVert i).val false = false) → ReachC I C u m z
  | 0, z, p, hlen, hpC => by
    have hz1 : p.getVert 1 = z := by simpa [hlen] using p.getVert_length
    exact ⟨p.adj_of_length_eq_one hlen, hz1 ▸ hpC 1 le_rfl (hlen ▸ le_rfl)⟩
  | m + 1, z, p, hlen, hpC => by
    let y := p.getVert (m + 1); let p' : I.2.Walk u y := p.take (m + 1)
    have hp'_len : p'.length = m + 1 := by simp [p', Walk.take_length, hlen]
    have hreach_y : ReachC I C u m y := reachC_of_walk_aux m y p' hp'_len fun i hi1 hi2 ↦ by
      have hi_take : i ≤ p.length := by rw [hp'_len] at hi2; omega
      have hget : p'.getVert i = p.getVert i := by
        rw [Walk.getVert_eq_support_getElem _ hi2, Walk.getVert_eq_support_getElem _ hi_take]
        have hsup : p'.support = p.support.take (m + 2) := by simp [p', Walk.support_take]
        simp [hsup, List.getElem_take]
      rw [hget]; exact hpC i hi1 hi_take
    have hadj_yz : I.2.Adj y z := by
      have h := p.adj_getVert_succ (i := m + 1) (by omega)
      simpa [y, show m + 1 + 1 = p.length from hlen.symm] using h
    have hzm : p.getVert (m + 2) = z := by simpa [hlen] using p.getVert_length
    exact Or.inr ⟨hzm ▸ hpC (m + 2) (by omega) (hlen ▸ le_rfl), y, hreach_y, hadj_yz⟩

private lemma reachC_of_walk {I : SimpleGraph.FinGraph} {C : List Bool} {u z : Fin I.1}
    (p : I.2.Walk u z) (hp1 : 1 ≤ p.length)
    (hpC : ∀ i, 1 ≤ i → i ≤ p.length → C.getD (p.getVert i).val false = false) :
    ReachC I C u (p.length - 1) z := by
  obtain ⟨m, hm⟩ : ∃ m, p.length = m + 1 := ⟨p.length - 1, by omega⟩
  rw [hm, Nat.add_sub_cancel]; exact reachC_of_walk_aux m z p hm hpC

private lemma hitsV_eq_true_iff {I : SimpleGraph.FinGraph} {C : List Bool} {u v : Fin I.1}
    {t : ℕ} :
    hitsV I C u.val v.val t = true ↔ ∃ y : Fin I.1, ReachC I C u t y ∧ I.2.Adj y v := by
  rw [hitsV_def, List.any_eq_true]; constructor
  · rintro ⟨y, hy, hand⟩; rw [List.mem_range] at hy; simp only [Bool.and_eq_true] at hand
    rw [finGraphAdjBit_eq_decide hy v.isLt] at hand; let _ := Classical.decRel I.2.Adj
    exact ⟨⟨y, hy⟩, (reachList_getD_eq_true_iff I C u ⟨y, hy⟩ t).mp hand.1,
      of_decide_eq_true hand.2⟩
  · rintro ⟨y, hry, hadj⟩
    refine ⟨y.val, List.mem_range.mpr y.isLt, by
      rw [Bool.and_eq_true, (reachList_getD_eq_true_iff I C u y t).mpr hry,
        finGraphAdjBit_eq_decide y.isLt v.isLt]
      let _ := Classical.decRel I.2.Adj; exact ⟨rfl, decide_eq_true hadj⟩⟩

/-- Every vertex added by `SimpleGraph.hullStep I C` lies in `I.2.monophonicStep` of the vertex
subset represented by `C`. -/
theorem hullStep_mem_monophonicStep (I : SimpleGraph.FinGraph) (C : List Bool) {w : Fin I.1}
    (hw : (hullStep I C).getD w.val false = true) :
    w ∈ I.2.monophonicStep {x : Fin I.1 | C.getD x.val false = true} := by
  let C_set : Set (Fin I.1) := {x : Fin I.1 | C.getD x.val false = true}
  rw [hullStep_def, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range w.isLt,
    Option.map_some, Option.getD_some, Bool.or_eq_true] at hw
  rcases hw with hwC | hnew
  · exact I.2.subset_monophonicStep C_set hwC
  · rw [List.any_eq_true] at hnew; obtain ⟨u, hu, huB⟩ := hnew; rw [List.mem_range] at hu
    simp only [Bool.and_eq_true, List.any_eq_true, List.mem_range] at huB
    obtain ⟨huC, v, hv, hvB⟩ := huB
    simp only [decide_eq_true_eq, Bool.not_eq_true'] at hvB
    obtain ⟨⟨⟨hvC, huv_ne⟩, hnadj⟩, hfh⟩ := hvB
    let uf : Fin I.1 := ⟨u, hu⟩; let vf : Fin I.1 := ⟨v, hv⟩
    have huf_ne : uf ≠ vf := fun h ↦ huv_ne (congrArg Fin.val h)
    have hnadj_f : ¬ I.2.Adj uf vf := fun hadj ↦ by
      rw [finGraphAdjBit_eq_decide hu hv] at hnadj
      let _ := Classical.decRel I.2.Adj
      exact Bool.noConfusion (hnadj.symm.trans (decide_eq_true hadj))
    rw [firstHit_def, List.any_eq_true] at hfh; obtain ⟨t, ht, htb⟩ := hfh
    rw [List.mem_range] at ht; simp only [Bool.and_eq_true, Bool.not_eq_true'] at htb
    obtain ⟨⟨⟨-, hmin⟩, hreach_w⟩, hadj_wv⟩ := htb
    have hmin' : ∀ t' < t, hitsV I C uf.val vf.val t' = false := fun t' ht' ↦ by
      by_contra hne
      have hany : ((List.range t).any fun s ↦ hitsV I C uf.val vf.val s) = true :=
        List.any_eq_true.mpr ⟨t', List.mem_range.mpr ht', Bool.eq_true_of_not_eq_false hne⟩
      exact Bool.noConfusion (hmin.symm.trans hany)
    have hreachC : ReachC I C uf t w := (reachList_getD_eq_true_iff I C uf w t).mp hreach_w
    have hwv : I.2.Adj w vf := by
      rw [finGraphAdjBit_eq_decide w.isLt hv] at hadj_wv
      let _ := Classical.decRel I.2.Adj; exact of_decide_eq_true hadj_wv
    obtain ⟨q, hq1, _, hqC⟩ := walk_of_reachC hreachC
    have hq_eq : q.length = t + 1 := by
      by_contra hne
      have hq_lt : q.length - 1 < t := by obtain ⟨_, _, hq_le, _⟩ := walk_of_reachC hreachC; omega
      exact Bool.noConfusion ((hmin' _ hq_lt).symm.trans
        (hitsV_eq_true_iff.mpr ⟨w, reachC_of_walk q hq1 hqC, hwv⟩))
    let p : I.2.Walk uf vf := q.concat hwv
    have hp_len : p.length = t + 2 := by simp [p, hq_eq]
    have hw_supp : w ∈ p.support := by simp [p, Walk.support_concat]
    let D : Set (Fin I.1) := C_setᶜ ∪ {uf, vf}
    have hpD : ∀ z ∈ p.support, z ∈ D := fun z hz ↦ by
      obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hz; rw [hp_len] at hi
      rcases eq_or_lt_of_le hi with rfl | hilt
      · rw [← hp_len, Walk.getVert_length]; exact Or.inr (Or.inr rfl)
      · cases i with
        | zero => rw [Walk.getVert_zero]; exact Or.inr (Or.inl rfl)
        | succ k =>
          have hkq : k + 1 ≤ q.length := by omega
          have heq : p.getVert (k + 1) = q.getVert (k + 1) := by
            rw [Walk.getVert_eq_support_getElem _ (by omega), Walk.getVert_eq_support_getElem _ hkq]
            simp [p, Walk.support_concat, List.getElem_append_left (show k + 1 < q.support.length
              by rw [Walk.length_support]; omega)]
          rw [heq]
          exact Or.inl (fun hm ↦ Bool.noConfusion ((hqC (k + 1) (by omega) hkq).symm.trans hm))
    let H := I.2.induce D; let uD : D := ⟨uf, Or.inr (Or.inl rfl)⟩
    let vD : D := ⟨vf, Or.inr (Or.inr rfl)⟩; let pD : H.Walk uD vD := p.induce D hpD
    obtain ⟨rD, hrD_dist⟩ := pD.reachable.exists_walk_length_eq_dist
    let r : I.2.Walk uf vf := rD.map (Embedding.induce D).toHom
    have hr_path : r.IsPath := (Walk.isPath_map_iff_of_injective
      (Embedding.induce (G := I.2) D).injective).mpr (rD.isPath_of_length_eq_dist hrD_dist)
    have hr_len : r.length = H.dist uD vD :=
      (Walk.length_map (Embedding.induce (G := I.2) D).toHom rD).trans hrD_dist
    have hr2 : 2 ≤ r.length := by
      by_contra! hlt; rcases (show r.length = 0 ∨ r.length = 1 by omega) with h0 | h1
      · exact huf_ne (Walk.eq_of_length_eq_zero h0)
      · exact hnadj_f (r.adj_of_length_eq_one h1)
    let r' : I.2.Walk uf (r.getVert (r.length - 1)) := r.take (r.length - 1)
    have hr'_len : r'.length = r.length - 1 := by simp [r', Walk.take_length]
    have hr'_C : ∀ i, 1 ≤ i → i ≤ r'.length → C.getD (r'.getVert i).val false = false :=
      fun i hi1 hi2 ↦ by
        have hi_r : i ≤ r.length := by rw [hr'_len] at hi2; omega
        have hget : r'.getVert i = r.getVert i := by
          rw [Walk.getVert_eq_support_getElem _ hi2, Walk.getVert_eq_support_getElem _ hi_r]
          simp [r', Walk.support_take, List.getElem_take]
        rw [hget]
        have hmemD : r.getVert i ∈ D := by
          have hg : (Walk.map (Embedding.induce (G := I.2) D).toHom rD).getVert i =
              (rD.getVert i).val := Walk.getVert_map _ _ _
          have hr_eq : r.getVert i = (rD.getVert i).val := hg
          rw [hr_eq]; exact (rD.getVert i).property
        have hne_u : r.getVert i ≠ uf := fun heq ↦ by
          have h0 := hr_path.getVert_injOn (Set.mem_ofPred_eq.mpr hi_r)
            (Set.mem_ofPred_eq.mpr (Nat.zero_le _)) (heq.trans r.getVert_zero.symm)
          omega
        have hne_v : r.getVert i ≠ vf := fun heq ↦ by
          have h0 := hr_path.getVert_injOn (Set.mem_ofPred_eq.mpr hi_r)
            (Set.mem_ofPred_eq.mpr le_rfl) (heq.trans r.getVert_length.symm)
          rw [hr'_len] at hi2; omega
        rcases hmemD with hCc | h | h
        · exact Bool.eq_false_iff.mpr hCc
        · exact (hne_u h).elim
        · exact (hne_v h).elim
    have hadj_rv : I.2.Adj (r.getVert (r.length - 1)) vf := by
      have h := r.adj_getVert_succ (i := r.length - 1) (by omega)
      simpa [show r.length - 1 + 1 = r.length by omega] using h
    have hhit_r : hitsV I C uf.val vf.val (r.length - 2) = true := by
      refine hitsV_eq_true_iff.mpr ⟨r.getVert (r.length - 1), ?_, hadj_rv⟩
      have hrc := reachC_of_walk r' (by omega) hr'_C
      rwa [hr'_len, show r.length - 1 - 1 = r.length - 2 by omega] at hrc
    have ht_le_r : t ≤ r.length - 2 := by
      by_contra! hlt; exact Bool.noConfusion ((hmin' (r.length - 2) hlt).symm.trans hhit_r)
    have hpD_dist : pD.length = H.dist uD vD := by
      have hle1 : H.dist uD vD ≤ pD.length := H.dist_le pD
      have hml := Walk.length_map (Embedding.induce (G := I.2) D).toHom pD
      have hmi : (Walk.map (Embedding.induce (G := I.2) D).toHom pD) = p := Walk.map_induce p hpD
      have hpD_len : pD.length = t + 2 := by rw [← hml, hmi]; exact hp_len
      omega
    exact mem_monophonicStep_iff.mpr ⟨uf, huC, vf, hvC, mem_monophonicInterval_iff.mpr
      ⟨p, (Walk.isInducedPath_induce_iff hpD).mp (pD.isInducedPath_of_length_eq_dist hpD_dist),
        hw_supp⟩⟩

/-- Fixed-point completeness via Dourado–Protti–Szwarcfiter: if `C.length = I.1` and
`hullStep I C = C`, then the vertex subset represented by `C` is monophonically convex in `I.2`. -/
theorem isMonophonicConvex_of_hullStep_eq (I : SimpleGraph.FinGraph) (C : List Bool)
    (_hlen : C.length = I.1) (hfix : hullStep I C = C) :
    I.2.IsMonophonicConvex {x : Fin I.1 | C.getD x.val false = true} := by
  let C_set : Set (Fin I.1) := {x : Fin I.1 | C.getD x.val false = true}
  rw [isMonophonicConvex_iff_forall_component_isClique_innerFrontier]
  intro c u hu v hv huv
  let S : Set (Fin I.1) :=
    {z | ∃ hz : z ∉ C_set, (I.2.induce C_setᶜ).connectedComponentMk ⟨z, hz⟩ = c}
  have hdisj : Disjoint C_set S := Set.disjoint_left.mpr fun _ hx ⟨hx', _⟩ ↦ hx' hx
  rw [innerFrontier_eq_inter_externalNeighborSet hdisj] at hu hv
  obtain ⟨huC, -, s₁, ⟨hs₁C, hs₁c⟩, hs₁u⟩ := hu
  obtain ⟨hvC, -, s₂, ⟨hs₂C, hs₂c⟩, hs₂v⟩ := hv
  by_contra hnadj
  obtain ⟨qD, hqD_dist⟩ :=
    (ConnectedComponent.exact (hs₁c.trans hs₂c.symm)).exists_walk_length_eq_dist
  let q : I.2.Walk s₁ s₂ := qD.map (Embedding.induce C_setᶜ).toHom
  have hq_path : q.IsPath := (Walk.isPath_map_iff_of_injective
    (Embedding.induce (G := I.2) C_setᶜ).injective).mpr (qD.isPath_of_length_eq_dist hqD_dist)
  have hq_supp_C : ∀ z ∈ q.support, C.getD z.val false = false := fun z hz ↦ by
    have hsupp := Walk.support_map (Embedding.induce (G := I.2) C_setᶜ).toHom qD
    have hz' : z ∈ (Walk.map (Embedding.induce (G := I.2) C_setᶜ).toHom qD).support := hz
    rw [hsupp, List.mem_map] at hz'; obtain ⟨z', -, rfl⟩ := hz'
    exact Bool.eq_false_iff.mpr z'.property
  have hq_len_lt : q.length < I.1 := by
    have hcard := List.Nodup.length_le_card hq_path.support_nodup
    rw [Walk.length_support] at hcard
    have : Fintype.card (Fin I.1) = I.1 := Fintype.card_fin I.1; omega
  let r : I.2.Walk u s₂ := Walk.cons hs₁u.symm q
  have hr_C : ∀ i, 1 ≤ i → i ≤ r.length → C.getD (r.getVert i).val false = false :=
    fun i hi1 hi2 ↦ by
    apply hq_supp_C; cases i with
    | zero => omega
    | succ k => exact q.getVert_mem_support k
  have hEx : ∃ t : ℕ, t < I.1 ∧ hitsV I C u.val v.val t = true :=
    ⟨r.length - 1, by simpa [r] using hq_len_lt,
      hitsV_eq_true_iff.mpr ⟨s₂, reachC_of_walk r (by simp [r]) hr_C, hs₂v⟩⟩
  classical
  let t₀ := Nat.find hEx
  have ht₀_spec : t₀ < I.1 ∧ hitsV I C u.val v.val t₀ = true := Nat.find_spec hEx
  have ht₀_min : ∀ t' < t₀, hitsV I C u.val v.val t' = false := fun t' ht' ↦
    Bool.eq_false_iff.mpr fun hhit ↦ Nat.find_min hEx ht' ⟨ht'.trans ht₀_spec.1, hhit⟩
  obtain ⟨w, hrw, hwv⟩ := hitsV_eq_true_iff.mp ht₀_spec.2
  have hw_notC : C.getD w.val false = false := by
    obtain ⟨p, hp1, _, hpC⟩ := walk_of_reachC hrw; exact p.getVert_length ▸ hpC p.length hp1 le_rfl
  have hfh : firstHit I C u.val v.val w.val = true := by
    rw [firstHit_def, List.any_eq_true]; refine ⟨t₀, List.mem_range.mpr ht₀_spec.1, ?_⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨⟨⟨ht₀_spec.2, ?_⟩, (reachList_getD_eq_true_iff I C u w t₀).mpr hrw⟩, ?_⟩
    · by_contra hne
      obtain ⟨t', ht', hhit⟩ := List.any_eq_true.mp (Bool.eq_true_of_not_eq_false hne)
      rw [List.mem_range] at ht'; exact Bool.noConfusion ((ht₀_min t' ht').symm.trans hhit)
    · rw [finGraphAdjBit_eq_decide w.isLt v.isLt]; let _ := Classical.decRel I.2.Adj
      exact decide_eq_true hwv
  have hw_step : (hullStep I C).getD w.val false = true := by
    rw [hullStep_def, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range w.isLt,
      Option.map_some, Option.getD_some, Bool.or_eq_true]
    right; rw [List.any_eq_true]
    refine ⟨u.val, List.mem_range.mpr u.isLt, by
      rw [Bool.and_eq_true, List.any_eq_true]; refine ⟨huC, v.val, List.mem_range.mpr v.isLt, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
      refine ⟨⟨⟨hvC, Fin.val_ne_of_ne huv⟩, ?_⟩, hfh⟩
      rw [finGraphAdjBit_eq_decide u.isLt v.isLt]; let _ := Classical.decRel I.2.Adj
      exact decide_eq_false hnadj⟩
  rw [hfix] at hw_step; exact Bool.noConfusion (hw_notC.symm.trans hw_step)

/-- Exactness of `SimpleGraph.monophonicHullList`: for any vertex `v : Fin I.1` and bit list `S`,
`v` lies in `I.2.monophonicHull {u | S.getD u.1 false = true}` iff bit `v.1` of
`monophonicHullList I S` is `true`. -/
theorem mem_monophonicHull_iff_monophonicHullList_getD (I : SimpleGraph.FinGraph) (S : List Bool)
    (v : Fin I.1) :
    v ∈ I.2.monophonicHull {u : Fin I.1 | S.getD u.val false = true} ↔
      (monophonicHullList I S).getD v.val false = true := by
  let S_set : Set (Fin I.1) := {u : Fin I.1 | S.getD u.val false = true}
  let init : List Bool := (List.range I.1).map fun i ↦ S.getD i false
  let step : List Bool → List Bool := hullStep I
  have hiter : ∀ k, iterUnary (fun q ↦ hullStep q.1.1.1 q.2)
      (fun p ↦ (List.range p.1.1).map fun i ↦ p.2.getD i false) (I, S) k =
        (step^[k]) init := fun k ↦ by
    induction k with
    | zero => simp [iterUnary_zero, init]
    | succ k ih => rw [iterUnary_succ, Function.iterate_succ_apply', ih]
  have hinit_eq : {u : Fin I.1 | init.getD u.val false = true} = S_set := by
    ext u; simp [init, S_set, List.getD_eq_getElem?_getD]
  have hset := fin_hull_iter_stabilizes step init (I.2.monophonicHull S_set)
    (by simp [init]) (fun L ↦ length_hullStep I L) (hinit_eq ▸ I.2.subset_monophonicHull S_set)
    (fun L x hx ↦ by
      dsimp only [step]
      rw [Set.mem_ofPred_eq, hullStep_def, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range x.isLt, Option.map_some, Option.getD_some, Bool.or_eq_true]
      exact Or.inl hx)
    (fun L hLH x hx ↦ by
      simpa using I.2.monophonicStep_subset_monophonicHull _
        (I.2.monophonicStep_mono hLH (hullStep_mem_monophonicStep I L hx)))
    (fun L hlen hinit_sub hLH hfix ↦
      Set.Subset.antisymm hLH (I.2.monophonicHull_min (hinit_eq ▸ hinit_sub)
        (isMonophonicConvex_of_hullStep_eq I L hlen hfix)))
  rw [monophonicHullList_def, hiter I.1]
  have hv_mem : v ∈ I.2.monophonicHull S_set ↔
      v ∈ {v : Fin I.1 | ((step^[I.1]) init).getD v.val false = true} := by rw [hset]
  exact hv_mem

/-- Exact correctness of `SimpleGraph.monophonicHullFinGraph` against `SimpleGraph.monophonicHull`.
-/
@[simp]
theorem monophonicHullFinGraph_eq_true_iff (I : SimpleGraph.FinGraph) (S : Fin I.1 → Bool)
    (v : Fin I.1) :
    monophonicHullFinGraph I S v = true ↔ v ∈ I.2.monophonicHull {u : Fin I.1 | S u = true} := by
  have hS : {u : Fin I.fst | ((List.finRange I.fst).map S).getD u.val false = true} =
      {u : Fin I.fst | S u = true} := by
    ext u
    simp only [Set.mem_ofPred_eq, getD_map_finRange _ false u.isLt]
  rw [monophonicHullFinGraph_def, ← hS, mem_monophonicHull_iff_monophonicHullList_getD]

end MonophonicHullAlgorithm

section MonophonicComplexity

open PaperLib.Computability.PolyCombinators

private lemma computableInPolyTime_numVertices_finGraph :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit
      (fun I : SimpleGraph.FinGraph ↦ I.fst) :=
  ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
    computableInPolyTime_isqrt_unary).of_eq fun I ↦ by
      simp [SimpleGraph.length_encodeFinGraph]

private lemma computableInPolyTime_finGraphAdjBit {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → SimpleGraph.FinGraph} {fu fv : α → ℕ}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fI)
    (hu : ComputableInPolyTime ea unaryUnit fu)
    (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea encodeBool (fun a ↦ finGraphAdjBit (fI a) (fu a) (fv a)) := by
  have hbits : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun a ↦ SimpleGraph.encodeFinGraph (fI a)) :=
    computableInPolyTime_of_encode_eq hI fun _ ↦ rfl
  exact pget_d hbits (padd (pmul hu (hI.comp computableInPolyTime_numVertices_finGraph)) hv)

private lemma computableInPolyTime_reachInit :
    ComputableInPolyTime
      (encodeProdList (encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool))
        unaryUnit)
      (id : List Bool → List Bool) reachInit := by
  let enc0 := encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
  let encIn := encodeProdList enc0 unaryUnit
  have h0 : ComputableInPolyTime encIn enc0 Prod.fst := pfst
  have hI : ComputableInPolyTime encIn SimpleGraph.encodeFinGraph fun p ↦ p.1.1 := h0.comp pfst
  have hC : ComputableInPolyTime encIn (id : List Bool → List Bool) fun p ↦ p.1.2 := h0.comp psnd
  have hu : ComputableInPolyTime encIn unaryUnit fun p ↦ p.2 := psnd
  exact (hI.comp computableInPolyTime_numVertices_finGraph).build_bool_list
    ((computableInPolyTime_finGraphAdjBit (pfst.comp hI) (pfst.comp hu) psnd).and
      (pget_d (pfst.comp hC) psnd).not)

private lemma computableInPolyTime_reachStep :
    ComputableInPolyTime
      (encodeProdList
        (encodeProdList
          (encodeProdList (encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool))
            unaryUnit)
          unaryUnit)
        (id : List Bool → List Bool))
      (id : List Bool → List Bool) reachStep := by
  let enc0 := encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
  let enc1 := encodeProdList enc0 unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  let encQ := encodeProdList enc2 (id : List Bool → List Bool)
  have h2 : ComputableInPolyTime encQ enc2 Prod.fst := pfst
  have h1 : ComputableInPolyTime encQ enc1 fun q ↦ q.1.1 := h2.comp pfst
  have h0 : ComputableInPolyTime encQ enc0 fun q ↦ q.1.1.1 := h1.comp pfst
  have hI : ComputableInPolyTime encQ SimpleGraph.encodeFinGraph fun q ↦ q.1.1.1.1 := h0.comp pfst
  have hC : ComputableInPolyTime encQ (id : List Bool → List Bool) fun q ↦ q.1.1.1.2 := h0.comp psnd
  have hR : ComputableInPolyTime encQ (id : List Bool → List Bool) fun q ↦ q.2 := psnd
  have hI1 := (pfst (eb := unaryUnit)).comp hI
  have hC1 := (pfst (eb := unaryUnit)).comp hC
  have hR1 := (pfst (eb := unaryUnit)).comp hR
  have hex : ComputableInPolyTime (encodeProdList encQ unaryUnit) encodeBool fun qz ↦
      (List.range qz.1.1.1.1.1.1).any fun y ↦
        qz.1.2.getD y false && finGraphAdjBit qz.1.1.1.1.1 y qz.2 :=
    (hI1.comp computableInPolyTime_numVertices_finGraph).exists_lt
      ((pget_d (pfst.comp hR1) psnd).and
        (computableInPolyTime_finGraphAdjBit (pfst.comp hI1) psnd (pfst.comp psnd)))
  exact (hI.comp computableInPolyTime_numVertices_finGraph).build_bool_list
    ((pget_d hR1 psnd).or ((pget_d hC1 psnd).not.and hex))

/-- `SimpleGraph.reachList` is computable in polynomial time. -/
theorem computableInPolyTime_reachList :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeProdList SimpleGraph.encodeFinGraph
        (id : List Bool → List Bool)) unaryUnit) unaryUnit)
      (id : List Bool → List Bool) (fun p ↦ reachList p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  let encP := encodeProdList (encodeProdList SimpleGraph.encodeFinGraph
    (id : List Bool → List Bool)) unaryUnit
  let encIn := encodeProdList encP unaryUnit
  let step' : ((((SimpleGraph.FinGraph × List Bool) × ℕ) × ℕ) × ℕ) × List Bool → List Bool :=
    fun q ↦ reachStep ((q.1.1.1, q.1.2), q.2)
  have hiter_eq : ∀ p k, iterUnary step' (reachInit ∘ Prod.fst) p k =
      reachList p.1.1.1 p.1.1.2 p.1.2 k := fun p k ↦ by
    induction k with
    | zero => simp [reachList_def, iterUnary_zero]
    | succ k ih => rw [iterUnary_succ, reachList_def, iterUnary_succ, ← reachList_def, ih]
  have hstep' : ComputableInPolyTime
      (encodeProdList (encodeProdList encIn unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step' := by
    let encS := encodeProdList (encodeProdList encIn unaryUnit) (id : List Bool → List Bool)
    have h1 : ComputableInPolyTime encS (encodeProdList encIn unaryUnit) Prod.fst := pfst
    have h11 : ComputableInPolyTime encS encIn fun q ↦ q.1.1 := h1.comp pfst
    have h111 : ComputableInPolyTime encS encP fun q ↦ q.1.1.1 := h11.comp pfst
    have h12 : ComputableInPolyTime encS unaryUnit fun q ↦ q.1.2 := h1.comp psnd
    have h2 : ComputableInPolyTime encS (id : List Bool → List Bool) Prod.snd := psnd
    exact ((h111.prodMk h12).prodMk h2).comp computableInPolyTime_reachStep
  have hiter := (psnd (ea := encP) (eb := unaryUnit)).iterate_unary
    ((pfst (ea := encP) (eb := unaryUnit)).comp computableInPolyTime_reachInit) hstep' Polynomial.X
    fun p j _ ↦ by
      rw [hiter_eq, length_reachList]
      simp only [Polynomial.eval_X, encP, length_encodeProdList,
        SimpleGraph.length_encodeFinGraph]
      have := Nat.le_mul_self p.1.1.1.1
      omega
  exact hiter.of_eq fun p ↦ hiter_eq p p.2

private lemma computableInPolyTime_reachList_comp {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fI : α → SimpleGraph.FinGraph} {fC : α → List Bool} {fu ft : α → ℕ}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fI)
    (hC : ComputableInPolyTime ea (id : List Bool → List Bool) fC)
    (hu : ComputableInPolyTime ea unaryUnit fu)
    (ht : ComputableInPolyTime ea unaryUnit ft) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun a ↦ reachList (fI a) (fC a) (fu a) (ft a)) :=
  (((hI.prodMk hC).prodMk hu).prodMk ht).comp computableInPolyTime_reachList

private lemma computableInPolyTime_hitsV_comp {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fI : α → SimpleGraph.FinGraph} {fC : α → List Bool} {fu fv ft : α → ℕ}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fI)
    (hC : ComputableInPolyTime ea (id : List Bool → List Bool) fC)
    (hu : ComputableInPolyTime ea unaryUnit fu)
    (hv : ComputableInPolyTime ea unaryUnit fv)
    (ht : ComputableInPolyTime ea unaryUnit ft) :
    ComputableInPolyTime ea encodeBool (fun a ↦ hitsV (fI a) (fC a) (fu a) (fv a) (ft a)) :=
  (hI.comp computableInPolyTime_numVertices_finGraph).exists_lt
    ((pget_d (computableInPolyTime_reachList_comp (pfst.comp hI) (pfst.comp hC) (pfst.comp hu)
        (pfst.comp ht)) psnd).and
      (computableInPolyTime_finGraphAdjBit (pfst.comp hI) psnd (pfst.comp hv)))

private lemma computableInPolyTime_firstHit_comp {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fI : α → SimpleGraph.FinGraph} {fC : α → List Bool} {fu fv fw : α → ℕ}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fI)
    (hC : ComputableInPolyTime ea (id : List Bool → List Bool) fC)
    (hu : ComputableInPolyTime ea unaryUnit fu)
    (hv : ComputableInPolyTime ea unaryUnit fv)
    (hw : ComputableInPolyTime ea unaryUnit fw) :
    ComputableInPolyTime ea encodeBool (fun a ↦ firstHit (fI a) (fC a) (fu a) (fv a) (fw a)) := by
  have hI1 := (pfst (eb := unaryUnit)).comp hI
  have hC1 := (pfst (eb := unaryUnit)).comp hC
  have hu1 := (pfst (eb := unaryUnit)).comp hu
  have hv1 := (pfst (eb := unaryUnit)).comp hv
  have hw1 := (pfst (eb := unaryUnit)).comp hw
  have hprev : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool fun at' ↦
      (List.range at'.2).any fun t' ↦ hitsV (fI at'.1) (fC at'.1) (fu at'.1) (fv at'.1) t' :=
    psnd.exists_lt (computableInPolyTime_hitsV_comp (pfst.comp hI1) (pfst.comp hC1)
      (pfst.comp hu1) (pfst.comp hv1) psnd)
  exact (hI.comp computableInPolyTime_numVertices_finGraph).exists_lt
    ((((computableInPolyTime_hitsV_comp hI1 hC1 hu1 hv1 psnd).and hprev.not).and
      (pget_d (computableInPolyTime_reachList_comp hI1 hC1 hu1 psnd) hw1)).and
      (computableInPolyTime_finGraphAdjBit hI1 hw1 hv1))

/-- `SimpleGraph.hullStep` is computable in polynomial time. -/
theorem computableInPolyTime_hullStep :
    ComputableInPolyTime (encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ hullStep p.1 p.2) := by
  let enc0 := encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
  have hI0 : ComputableInPolyTime enc0 SimpleGraph.encodeFinGraph Prod.fst := pfst
  have hC0 : ComputableInPolyTime enc0 (id : List Bool → List Bool) Prod.snd := psnd
  have hI1 := (pfst (eb := unaryUnit)).comp hI0
  have hC1 := (pfst (eb := unaryUnit)).comp hC0
  have hI2 := (pfst (eb := unaryUnit)).comp hI1
  have hC2 := (pfst (eb := unaryUnit)).comp hC1
  have hw2 : ComputableInPolyTime (encodeProdList (encodeProdList enc0 unaryUnit) unaryUnit)
      unaryUnit (fun p ↦ p.1.2) := pfst.comp psnd
  have hI3 := (pfst (eb := unaryUnit)).comp hI2
  have hC3 := (pfst (eb := unaryUnit)).comp hC2
  have hw3 := (pfst (eb := unaryUnit)).comp hw2
  have hu3 : ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeProdList enc0 unaryUnit) unaryUnit) unaryUnit)
      unaryUnit (fun p ↦ p.1.2) := pfst.comp psnd
  have hinnerV := (hI2.comp computableInPolyTime_numVertices_finGraph).exists_lt
    ((((pget_d hC3 psnd).and (peq hu3 psnd).not).and
      (computableInPolyTime_finGraphAdjBit hI3 hu3 psnd).not).and
      (computableInPolyTime_firstHit_comp hI3 hC3 hu3 psnd hw3))
  have hinnerU := (hI1.comp computableInPolyTime_numVertices_finGraph).exists_lt
    ((pget_d hC2 psnd).and hinnerV)
  exact (hI0.comp computableInPolyTime_numVertices_finGraph).build_bool_list
    ((pget_d hC1 psnd).or hinnerU)

/-- `SimpleGraph.monophonicHullList` is computable in polynomial time. -/
theorem computableInPolyTime_monophonicHullList :
    ComputableInPolyTime (encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ monophonicHullList p.1 p.2) := by
  let encIn := encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
  have hI : ComputableInPolyTime encIn SimpleGraph.encodeFinGraph Prod.fst := pfst
  have hS : ComputableInPolyTime encIn (id : List Bool → List Bool) Prod.snd := psnd
  have hcnt : ComputableInPolyTime encIn unaryUnit (fun p ↦ p.1.1) :=
    hI.comp computableInPolyTime_numVertices_finGraph
  have hinit : ComputableInPolyTime encIn (id : List Bool → List Bool)
      (fun p ↦ (List.range p.1.1).map fun i ↦ p.2.getD i false) :=
    hcnt.build_bool_list (pget_d (pfst.comp hS) psnd)
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList encIn unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun q ↦ hullStep q.1.1.1 q.2) :=
    ((pfst.comp (pfst.comp hI)).prodMk psnd).comp computableInPolyTime_hullStep
  exact hcnt.iterate_unary hinit hstep Polynomial.X fun p j _ ↦ by
    cases j with
    | zero =>
      simp only [iterUnary_zero, List.length_map, List.length_range, Polynomial.eval_X, encIn,
        length_encodeProdList, SimpleGraph.length_encodeFinGraph]
      have := Nat.le_mul_self p.1.1
      omega
    | succ j =>
      simp only [iterUnary_succ, length_hullStep, Polynomial.eval_X, encIn,
        length_encodeProdList, SimpleGraph.length_encodeFinGraph]
      have := Nat.le_mul_self p.1.1
      omega

private lemma computableInPolyTime_finGraphSubset_pair :
    ComputableInPolyTime encodeFinGraphSubset
      (encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool))
      (fun x : FinGraphSubset ↦ (x.graph, (List.finRange x.graph.1).map x.subset)) :=
  (computableInPolyTime_id _).reencode fun _ ↦ rfl

/-- Computing the monophonic hull bit-vector of `x : FinGraphSubset` is in `ComputableInPolyTime`.
-/
theorem computableInPolyTime_monophonicHullFinGraph_bits :
    ComputableInPolyTime encodeFinGraphSubset (id : List Bool → List Bool)
      (fun x : FinGraphSubset ↦
        (List.finRange x.graph.1).map (monophonicHullFinGraph x.graph x.subset)) := by
  refine (computableInPolyTime_finGraphSubset_pair.comp
    computableInPolyTime_monophonicHullList).of_eq fun x ↦ ?_
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  have hi : i < x.graph.1 := by simpa using hi₂
  simp only [Function.comp_apply, List.getElem_map, List.getElem_finRange]
  rw [monophonicHullFinGraph, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp [hi]), Option.getD_some]
  simp only [Fin.val_cast]

/-- `SimpleGraph.monophonicHullFinGraph` (as an endomorphism on `FinGraphSubset`) is computable in
polynomial time under `encodeFinGraphSubset`. -/
theorem computableInPolyTime_monophonicHullFinGraph :
    ComputableInPolyTime encodeFinGraphSubset encodeFinGraphSubset
      (fun x : FinGraphSubset ↦ ⟨x.graph, monophonicHullFinGraph x.graph x.subset⟩) :=
  computableInPolyTime_of_encode_eq ((computableInPolyTime_finGraphSubset_pair.comp pfst).prodMk
    computableInPolyTime_monophonicHullFinGraph_bits) fun _ ↦ rfl

/-- Decision language of monophonically convex subsets of finite simple graphs. -/
def isMonophonicConvexFinGraphLanguage : Set FinGraphSubset :=
  {x : FinGraphSubset | x.graph.2.IsMonophonicConvex {v : Fin x.graph.1 | x.subset v = true}}

lemma isMonophonicConvexFinGraphLanguage_def :
    isMonophonicConvexFinGraphLanguage =
      {x : FinGraphSubset | x.graph.2.IsMonophonicConvex {v : Fin x.graph.1 | x.subset v = true}} :=
  rfl

@[simp, grind =]
lemma mem_isMonophonicConvexFinGraphLanguage_iff {x : FinGraphSubset} :
    x ∈ isMonophonicConvexFinGraphLanguage ↔
      x.graph.2.IsMonophonicConvex {v : Fin x.graph.1 | x.subset v = true} := Iff.rfl

/-- Recognizing monophonically convex vertex subsets in finite simple graphs belongs to `InP`. -/
theorem inP_isMonophonicConvexFinGraphLanguage :
    InP encodeFinGraphSubset isMonophonicConvexFinGraphLanguage := by
  have hn := (computableInPolyTime_finGraphSubset_pair.comp pfst).comp
    computableInPolyTime_numVertices_finGraph
  have hP := (pget_d (pfst.comp computableInPolyTime_monophonicHullFinGraph_bits) psnd).beq_bool
    (pget_d (pfst.comp (computableInPolyTime_finGraphSubset_pair.comp psnd)) psnd)
  refine inP_iff.mpr ⟨_, fun x ↦ ?_, hn.forall_lt hP⟩
  simp only [mem_isMonophonicConvexFinGraphLanguage_iff, List.all_eq_true, List.mem_range,
    beq_iff_eq, Function.comp_apply]
  rw [← monophonicHull_eq_self_iff]
  constructor
  · intro heq v hv
    rw [getD_map_finRange _ false hv, getD_map_finRange _ false hv]
    exact Bool.eq_iff_iff.mpr (by rw [monophonicHullFinGraph_eq_true_iff, heq]; rfl)
  · intro hall; refine Set.Subset.antisymm (fun v hv ↦ ?_) (subset_monophonicHull x.graph.snd _)
    have heq := hall v.val v.isLt
    rw [getD_map_finRange _ false v.isLt, getD_map_finRange _ false v.isLt] at heq
    exact (Bool.eq_iff_iff.mp heq).mp
      ((monophonicHullFinGraph_eq_true_iff x.graph x.subset v).mpr hv)

/-- Decision language of monophonic half-space separability on finite simple graphs. -/
def monophonicHalfSpaceSeparableLanguage : Set FinGraphSepInstance :=
  {I : FinGraphSepInstance | I.graph.2.AreMonophonicHalfSpaceSeparable
    {v : Fin I.graph.1 | I.leftSet v = true} {v : Fin I.graph.1 | I.rightSet v = true}}

lemma monophonicHalfSpaceSeparableLanguage_def :
    monophonicHalfSpaceSeparableLanguage =
      {I : FinGraphSepInstance | I.graph.2.AreMonophonicHalfSpaceSeparable
        {v : Fin I.graph.1 | I.leftSet v = true} {v : Fin I.graph.1 | I.rightSet v = true}} := rfl

@[simp, grind =]
lemma mem_monophonicHalfSpaceSeparableLanguage_iff {I : FinGraphSepInstance} :
    I ∈ monophonicHalfSpaceSeparableLanguage ↔ I.graph.2.AreMonophonicHalfSpaceSeparable
      {v : Fin I.graph.1 | I.leftSet v = true} {v : Fin I.graph.1 | I.rightSet v = true} :=
  Iff.rfl

private lemma computableInPolyTime_finGraphSep_pair :
    ComputableInPolyTime encodeFinGraphSep
      (encodeProdList SimpleGraph.encodeFinGraph
        (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)))
      (fun I : FinGraphSepInstance ↦
        (I.graph, ((List.finRange I.graph.1).map I.leftSet,
          (List.finRange I.graph.1).map I.rightSet))) :=
  (computableInPolyTime_id _).reencode fun _ ↦ rfl

/-- Deciding monophonic half-space separability on finite simple graphs lies in `Computability.InNP`
with respect to `SimpleGraph.encodeFinGraphSep`. -/
theorem inNP_monophonicHalfSpaceSeparableLanguage :
    InNP encodeFinGraphSep monophonicHalfSpaceSeparableLanguage := by
  let leftBits : FinGraphSepInstance → List Bool :=
    fun I ↦ (List.finRange I.graph.1).map I.leftSet
  let rightBits : FinGraphSepInstance → List Bool :=
    fun I ↦ (List.finRange I.graph.1).map I.rightSet
  have hG : ComputableInPolyTime encodeFinGraphSep SimpleGraph.encodeFinGraph (fun I ↦ I.graph) :=
    computableInPolyTime_finGraphSep_pair.comp pfst
  have hPair : ComputableInPolyTime encodeFinGraphSep
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      (fun I ↦ (leftBits I, rightBits I)) := computableInPolyTime_finGraphSep_pair.comp psnd
  have hmain := inNP_of_polyTimeHullConvexity encodeFinGraphSep (fun I ↦ I.graph.1) leftBits
    rightBits (fun I ↦ I.graph.2.monophonicConvexity)
    (fun I ↦ isConvexityFamily_monophonicConvexity I.graph.2)
    (fun q ↦ (monophonicHullList q.1.1.graph q.1.2).getD q.2 false)
    (hG.comp computableInPolyTime_numVertices_finGraph) (hPair.comp pfst) (hPair.comp psnd)
    (pget_d (((pfst.comp (pfst.comp hG)).prodMk (pfst.comp psnd)).comp
      computableInPolyTime_monophonicHullList) psnd)
    (fun I X _ v ↦ (mem_monophonicHull_iff_monophonicHullList_getD I.graph X v).symm)
  have hset : {I : FinGraphSepInstance | Set.AreHalfSpaceSeparable I.graph.2.monophonicConvexity
      {u : Fin I.graph.1 | (leftBits I).getD u.val false = true}
      {u : Fin I.graph.1 | (rightBits I).getD u.val false = true}} =
      monophonicHalfSpaceSeparableLanguage := by
    ext I
    have hL : {u : Fin I.graph.1 | (leftBits I).getD u.val false = true} =
        {u | I.leftSet u = true} := by ext u; simp [leftBits]
    have hR : {u : Fin I.graph.1 | (rightBits I).getD u.val false = true} =
        {u | I.rightSet u = true} := by ext u; simp [rightBits]
    rw [Set.mem_ofPred_eq, mem_monophonicHalfSpaceSeparableLanguage_iff, hL, hR,
      Set.areHalfSpaceSeparable_iff, areMonophonicHalfSpaceSeparable_iff]
    simp only [Set.isHalfSpace_iff, mem_monophonicConvexity_iff, and_assoc]
  rwa [← hset]

/-- Positive benchmark instance on `pathGraph 3`: `{0}` and `{2}` are separated by half-space
`{0}`. -/
def pathGraphThreeSepWitness : FinGraphSepInstance where
  graph := ⟨3, pathGraph 3⟩
  leftSet i := decide (i = 0)
  rightSet i := decide (i = 2)

/-- `pathGraphThreeSepWitness` belongs to `monophonicHalfSpaceSeparableLanguage`. -/
theorem pathGraphThreeSepWitness_mem :
    pathGraphThreeSepWitness ∈ monophonicHalfSpaceSeparableLanguage := by
  rw [mem_monophonicHalfSpaceSeparableLanguage_iff]
  dsimp only [pathGraphThreeSepWitness]
  rw [areMonophonicHalfSpaceSeparable_iff]
  refine ⟨{0}, (pathGraph 3).isMonophonicConvex_singleton 0, ?_, ?_, ?_⟩
  · refine IsClique.isMonophonicConvex fun a ha b hb _ ↦ ?_
    fin_cases a <;> fin_cases b <;> simp_all [pathGraph_adj]
  · intro u hu; exact Set.mem_singleton_iff.mpr (decide_eq_true_eq.mp hu)
  · intro u hu
    rw [Set.mem_compl_iff, Set.mem_singleton_iff, decide_eq_true_eq.mp hu]
    decide

/-- The 5-vertex join $K_2 + \overline{K_3}$ on `Fin 5` (`0 ~ 1`, `{0, 1} × {2, 3, 4}`). -/
def k2JoinIndepThreeGraph : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun i j : Fin 5 ↦ i.val < 2 ∨ j.val < 2

/-- Adjacency characterization for `SimpleGraph.k2JoinIndepThreeGraph`. -/
theorem k2JoinIndepThreeGraph_adj_iff (i j : Fin 5) :
    k2JoinIndepThreeGraph.Adj i j ↔ i ≠ j ∧ (i.val < 2 ∨ j.val < 2) := by
  simp only [k2JoinIndepThreeGraph, fromRel_adj]; omega

/-- Negative benchmark instance on $K_2 + \overline{K_3}$ separating `{0}` from `{1}`:
impossible in monophonic convexity since every pair in `{2, 3, 4}` spans both `0` and `1`. -/
def k2JoinIndepThreeSepWitness : FinGraphSepInstance where
  graph := ⟨5, k2JoinIndepThreeGraph⟩
  leftSet i := decide (i = 0)
  rightSet i := decide (i = 1)

/-- `k2JoinIndepThreeSepWitness` does not belong to `monophonicHalfSpaceSeparableLanguage`. -/
theorem k2JoinIndepThreeSepWitness_not_mem :
    k2JoinIndepThreeSepWitness ∉ monophonicHalfSpaceSeparableLanguage := by
  rw [mem_monophonicHalfSpaceSeparableLanguage_iff]
  dsimp only [k2JoinIndepThreeSepWitness]
  rw [areMonophonicHalfSpaceSeparable_iff]
  rintro ⟨H, hH, hHc, hA, hB⟩
  have h0H : (0 : Fin 5) ∈ H := hA (by simp)
  have h1Hc : (1 : Fin 5) ∈ Hᶜ := hB (by simp)
  have hind : ∀ {a b m : Fin 5}, 2 ≤ a.val → 2 ≤ b.val → a ≠ b → m.val < 2 →
      m ∈ k2JoinIndepThreeGraph.monophonicInterval a b := fun {a b m} ha hb hab hm ↦ by
    have ham : k2JoinIndepThreeGraph.Adj a m :=
      (k2JoinIndepThreeGraph_adj_iff a m).mpr ⟨by omega, Or.inr hm⟩
    have hmb : k2JoinIndepThreeGraph.Adj m b :=
      (k2JoinIndepThreeGraph_adj_iff m b).mpr ⟨by omega, Or.inl hm⟩
    have hnab : ¬ k2JoinIndepThreeGraph.Adj a b := fun h ↦ by
      have := ((k2JoinIndepThreeGraph_adj_iff a b).mp h).2; omega
    have hp : (Walk.cons ham (Walk.cons hmb Walk.nil)).IsInducedPath :=
      (Walk.isInducedPath_cons_cons_nil_iff ham hmb).mpr ⟨hab, hnab⟩
    exact mem_monophonicInterval_iff.mpr ⟨_, hp, by simp⟩
  have hnotH : ∀ {a b : Fin 5}, 2 ≤ a.val → 2 ≤ b.val → a ≠ b → ¬ (a ∈ H ∧ b ∈ H) :=
    fun ha hb hab ⟨haH, hbH⟩ ↦ h1Hc (hH haH hbH (hind ha hb hab (by decide)))
  have hnotHc : ∀ {a b : Fin 5}, 2 ≤ a.val → 2 ≤ b.val → a ≠ b → ¬ (a ∈ Hᶜ ∧ b ∈ Hᶜ) :=
    fun ha hb hab ⟨haH, hbH⟩ ↦ (hHc haH hbH (hind ha hb hab (by decide))) h0H
  by_cases h2 : (2 : Fin 5) ∈ H <;> by_cases h3 : (3 : Fin 5) ∈ H <;>
    by_cases h4 : (4 : Fin 5) ∈ H
  · exact hnotH (by decide) (by decide) (by decide) ⟨h2, h3⟩
  · exact hnotH (by decide) (by decide) (by decide) ⟨h2, h3⟩
  · exact hnotH (by decide) (by decide) (by decide) ⟨h2, h4⟩
  · exact hnotHc (by decide) (by decide) (by decide) ⟨h3, h4⟩
  · exact hnotH (by decide) (by decide) (by decide) ⟨h3, h4⟩
  · exact hnotHc (by decide) (by decide) (by decide) ⟨h2, h4⟩
  · exact hnotHc (by decide) (by decide) (by decide) ⟨h2, h3⟩
  · exact hnotHc (by decide) (by decide) (by decide) ⟨h2, h3⟩

end MonophonicComplexity

end SimpleGraph
