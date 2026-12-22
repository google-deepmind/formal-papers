module

public import PaperLib.Combinatorics.GraphMinor.ObstructionSet

import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.SimpleGraphMinor
import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Counting
import TauCeti.Combinatorics.SimpleGraph.PathGraph.LapSpectrum

/-!
# The Robertson–Seymour Graph Minor Well-Quasi-Ordering Theorem

This module formalizes the **Robertson–Seymour Graph Minor Theorem** on the canonical skeleton
space `Σ n : ℕ, SimpleGraph (Fin n)` together with base cases, sharpness witnesses, and its
principal consequences, all under standard Lean axioms. The theorem is proved in
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.SimpleGraphMinor` from the formalization of the
Graph Minors series in the directory `PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/`.

1. **Base cases, concrete obstruction finiteness, and sharpness (under standard Lean axioms)**:
   `PaperLib.SimpleGraph.partiallyWellOrderedOn_pathGraph` (well-quasi-ordering of finite path
   graphs under `SimpleGraph.finMinorRel`),
   `PaperLib.SimpleGraph.finite_minorObstructionSet_isAcyclic`, and
   `PaperLib.SimpleGraph.not_exists_forbidden_minors_of_not_isMinorClosedPred` (demonstrating that
   minor-closedness is indispensable for forbidden-minor characterizations).
2. **Robertson–Seymour Graph Minor Theorem and corollaries**:
   `PaperLib.SimpleGraph.wellQuasiOrdered_finMinorRel` together with its consequences:
   `PaperLib.SimpleGraph.wellQuasiOrderedLE_finGraphIso` (a `theorem`, not a global `instance`),
   universe-polymorphic sequence WQO
   (`PaperLib.SimpleGraph.exists_isMinor_of_seq`), infinite monotone subsequences
   (`PaperLib.SimpleGraph.exists_monotone_subseq_finMinorRel`), antichain finiteness
   (`PaperLib.SimpleGraph.finite_of_isAntichain_finMinorRel`,
   `PaperLib.SimpleGraph.finite_minimalObstructions_finGraphIso`), finite forbidden-minor bases
   (`PaperLib.SimpleGraph.finite_minorObstructionSet`,
   `PaperLib.SimpleGraph.exists_finset_minorObstructionSet`,
   `PaperLib.SimpleGraph.exists_finset_minimal_forbidden_minors`,
   `PaperLib.SimpleGraph.exists_finset_forbidden_minors_of_isMinorClosed`,
   `PaperLib.SimpleGraph.exists_finset_minimal_forbidden_minors_hasTreewidthLe`,
   `PaperLib.SimpleGraph.exists_finset_minimal_forbidden_minors_hasPathwidthLe`), descending chain
   stabilization (`PaperLib.SimpleGraph.exists_eq_of_antitone_isLowerSet_finGraphIso`,
   `PaperLib.SimpleGraph.exists_eq_of_antitone_isMinorClosed`,
   `PaperLib.SimpleGraph.exists_forall_ge_iff_of_antitone_isMinorClosedPred`), and countability
   of minor-closed classes (`PaperLib.SimpleGraph.countable_isMinorClosed`).

## Main results

* `PaperLib.SimpleGraph.partiallyWellOrderedOn_pathGraph`
* `PaperLib.SimpleGraph.finite_minorObstructionSet_isAcyclic`
* `PaperLib.SimpleGraph.not_exists_forbidden_minors_of_not_isMinorClosedPred`
* `PaperLib.SimpleGraph.wellQuasiOrdered_finMinorRel`
* `PaperLib.SimpleGraph.wellQuasiOrderedLE_finGraphIso`
* `PaperLib.SimpleGraph.exists_isMinor_of_seq`
* `PaperLib.SimpleGraph.exists_monotone_subseq_finMinorRel`
* `PaperLib.SimpleGraph.finite_of_isAntichain_finMinorRel`
* `PaperLib.SimpleGraph.finite_minimalObstructions_finGraphIso`
* `PaperLib.SimpleGraph.finite_minorObstructionSet`
* `PaperLib.SimpleGraph.exists_finset_minorObstructionSet`
* `PaperLib.SimpleGraph.exists_finset_minimal_forbidden_minors`
* `PaperLib.SimpleGraph.exists_finset_forbidden_minors_of_isMinorClosed`
* `PaperLib.SimpleGraph.exists_finset_minimal_forbidden_minors_hasTreewidthLe`
* `PaperLib.SimpleGraph.exists_finset_minimal_forbidden_minors_hasPathwidthLe`
* `PaperLib.SimpleGraph.exists_eq_of_antitone_isLowerSet_finGraphIso`
* `PaperLib.SimpleGraph.exists_eq_of_antitone_isMinorClosed`
* `PaperLib.SimpleGraph.exists_forall_ge_iff_of_antitone_isMinorClosedPred`
* `PaperLib.SimpleGraph.countable_isMinorClosed`

## References

* Neil Robertson and Paul D. Seymour, *Graph Minors. XX. Wagner's conjecture*,
  *J. Combin. Theory Ser. B* **92** (2004), no. 2, 325–357, doi:10.1016/j.jctb.2004.08.001.
* Reinhard Diestel, *Graph Theory*, Graduate Texts in Mathematics **173**, Springer, 2025,
  doi:10.1007/978-3-662-70107-2.
* László Lovász, *Graph minor theory*, *Bull. Amer. Math. Soc. (N.S.)* **43** (2006), no. 1,
  75–86, doi:10.1090/S0273-0979-05-01088-8.
* C. St. J. A. Nash-Williams, *On well-quasi-ordering finite trees*,
  *Math. Proc. Cambridge Philos. Soc.* **59** (1963), no. 4, 833–835,
  doi:10.1017/S0305004100003844.
* Béla Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics **184**, Springer, 1998,
  doi:10.1007/978-1-4612-0619-4.
* Christophe Paul, Evangelos Protopapas, Dimitrios M. Thilikos, *Graph Parameters, Universal
  Obstructions, and WQO*, arXiv:2304.03688 (2023) (source licensed under CC BY 4.0).

## Tags

graph minor, Robertson-Seymour theorem, well-quasi-order, forbidden minor, descending chain
-/

public section

open SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### Section 1: Standard-Lean-Axioms Base Cases, Obstruction Finiteness & Sharpness -/

section StandardAxiomsBaseAndSharpness

universe u

/-- Unconditional WQO base case under standard Lean axioms: the family of finite path graphs
`{⟨m, pathGraph m⟩ | m : ℕ}` is partially well-ordered under `SimpleGraph.finMinorRel`. -/
theorem partiallyWellOrderedOn_pathGraph :
    {G : Σ n : ℕ, SimpleGraph (Fin n) | ∃ m : ℕ, G = ⟨m, pathGraph m⟩}.PartiallyWellOrderedOn
      finMinorRel := by
  rw [Set.partiallyWellOrderedOn_iff_exists_lt]
  intro f hf
  obtain ⟨i, j, hij, hle⟩ := wellQuasiOrdered_le (α := ℕ) fun k ↦ (f k).1
  rcases hf i with ⟨m₁, hm₁⟩
  rcases hf j with ⟨m₂, hm₂⟩
  rw [hm₁, hm₂] at hle
  dsimp only at hle
  refine ⟨i, j, hij, ?_⟩
  rw [hm₁, hm₂, finMinorRel_iff]
  let c : Copy (pathGraph m₁) (pathGraph m₂) :=
    ⟨{ toFun := fun x ↦ ⟨x.val, by omega⟩
       map_rel' := fun {u v} huv ↦ by
         rw [pathGraph_adj] at huv ⊢
         exact huv },
     fun x y hxy ↦ Fin.ext (Fin.mk.inj hxy)⟩
  exact c.isMinor

/-- Unconditional obstruction finiteness under standard Lean axioms: the skeletal minor
obstruction set of finite acyclic graphs (forests) is finite. -/
theorem finite_minorObstructionSet_isAcyclic :
    (minorObstructionSet (fun {X : Type u} (G : SimpleGraph X) ↦ G.IsAcyclic)).Finite := by
  rw [minorObstructionSet_isAcyclic]
  exact Set.finite_singleton _

/-- Hypothesis-sharpness counterexample under standard Lean axioms: without `IsMinorClosedPred P`,
a graph predicate need not admit a forbidden-minor characterization, as witnessed by
`P G ↔ G = ⊥ ∨ Nonempty (G ≃g completeGraph (Fin 3))`. -/
theorem not_exists_forbidden_minors_of_not_isMinorClosedPred :
    let P : ∀ {X : Type}, SimpleGraph X → Prop :=
      fun {_} G ↦ G = ⊥ ∨ Nonempty (G ≃g completeGraph (Fin 3))
    ¬ IsMinorClosedPred P ∧
      ¬ ∃ 𝒪 : Set (Σ n : ℕ, SimpleGraph (Fin n)),
        ∀ {V : Type} [Finite V] (G : SimpleGraph V), P G ↔ ∀ H ∈ 𝒪, ¬ IsMinor H.2 G := by
  intro P
  have hP3 : P (completeGraph (Fin 3)) := Or.inr ⟨Iso.refl⟩
  have hmin23 : IsMinor (completeGraph (Fin 2)) (completeGraph (Fin 3)) :=
    IsMinor.of_injective_of_adj (Fin.castLE_injective (by omega : 2 ≤ 3))
      fun _ _ hne ↦ (Fin.castLE_injective (by omega : 2 ≤ 3)).ne hne
  have hnP2 : ¬ P (completeGraph (Fin 2)) := by
    rintro (hbot | hne)
    · have hadj : (completeGraph (Fin 2)).Adj 0 1 := by decide
      rw [hbot] at hadj
      exact hadj
    · obtain ⟨e⟩ := hne
      have hcard := Nat.card_congr e.toEquiv
      simp only [Nat.card_fin] at hcard
      omega
  refine ⟨fun hclosed ↦ hnP2 (hclosed hP3 hmin23), fun ⟨𝒪, h𝒪⟩ ↦ hnP2 ?_⟩
  exact (h𝒪 (completeGraph (Fin 2))).mpr fun H hH hminH ↦
    ((h𝒪 (completeGraph (Fin 3))).mp hP3 H hH) (hminH.trans hmin23)

end StandardAxiomsBaseAndSharpness

/-! ### Section 2: Robertson–Seymour Graph Minor Theorem & Corollaries -/

section RobertsonSeymourAndCorollaries

universe u

/-- **Robertson–Seymour Graph Minor Well-Quasi-Ordering Theorem**: the graph minor relation
`SimpleGraph.finMinorRel` on `Σ n : ℕ, SimpleGraph (Fin n)` is a well-quasi-order.

Neil Robertson and Paul D. Seymour, *Graph Minors. XX. Wagner's conjecture*,
*J. Combin. Theory Ser. B* **92** (2004), no. 2, 325–357, Theorem 1.2,
doi:10.1016/j.jctb.2004.08.001.

The proof is `PaperLib.GraphMinor.exists_isMinor_of_seq_fin`, which follows the Graph Minors
series. -/
theorem wellQuasiOrdered_finMinorRel : WellQuasiOrdered finMinorRel :=
  PaperLib.GraphMinor.exists_isMinor_of_seq_fin

/-- **Robertson–Seymour WQO on `SimpleGraph.FinGraphIso`**: the poset of isomorphism classes of
finite simple graphs is well-quasi-ordered under `≤`. Stated as a `theorem`, not a global
`instance`. -/
theorem wellQuasiOrderedLE_finGraphIso : WellQuasiOrderedLE FinGraphIso :=
  wellQuasiOrdered_finMinorRel_iff_wellQuasiOrderedLE_finGraphIso.mp
    wellQuasiOrdered_finMinorRel

/-- Every infinite sequence of finite simple graphs on arbitrary finite vertex types in
universe `u` contains indices `i < j` with `IsMinor (G i) (G j)`. -/
theorem exists_isMinor_of_seq {V : ℕ → Type u} [∀ i, Finite (V i)]
    (G : ∀ i, SimpleGraph (V i)) :
    ∃ i j : ℕ, i < j ∧ IsMinor (G i) (G j) :=
  wellQuasiOrdered_finMinorRel_iff_forall_seq.mp wellQuasiOrdered_finMinorRel V G

/-- Every infinite sequence of finite simple graphs on `Σ n : ℕ, SimpleGraph (Fin n)` contains an
infinite monotone minor subsequence. -/
theorem exists_monotone_subseq_finMinorRel (f : ℕ → Σ n : ℕ, SimpleGraph (Fin n)) :
    ∃ g : ℕ ↪o ℕ, ∀ m n : ℕ, m ≤ n → IsMinor (f (g m)).2 (f (g n)).2 :=
  wellQuasiOrdered_finMinorRel.exists_monotone_subseq f

/-- Every antichain of finite simple graphs under `SimpleGraph.finMinorRel` is finite. -/
theorem finite_of_isAntichain_finMinorRel {s : Set (Σ n : ℕ, SimpleGraph (Fin n))}
    (hs : IsAntichain finMinorRel s) : s.Finite :=
  hs.finite_of_wellQuasiOrdered wellQuasiOrdered_finMinorRel

/-- For every subset `C : Set FinGraphIso`, `Order.minimalObstructions C` is finite. -/
theorem finite_minimalObstructions_finGraphIso (C : Set FinGraphIso) :
    (Order.minimalObstructions C).Finite := by
  have : WellQuasiOrderedLE FinGraphIso := wellQuasiOrderedLE_finGraphIso
  exact Order.finite_minimalObstructions C

/-- For every minor-closed predicate `P`, the canonical skeletal obstruction set
`SimpleGraph.minorObstructionSet P` is finite. -/
theorem finite_minorObstructionSet (P : ∀ {X : Type u}, SimpleGraph X → Prop)
    (hP : IsMinorClosedPred P) : (minorObstructionSet P).Finite := by
  rw [← image_out_minimalObstructions_eq_minorObstructionSet hP]
  exact (finite_minimalObstructions_finGraphIso (finGraphIsoClass P)).image _

/-- Every minor-closed predicate `P` admits a `Finset` realization of its canonical skeletal
obstruction set `minorObstructionSet P`, forming an antichain characterizing `P` on finite simple
graphs by excluded minors. -/
theorem exists_finset_minorObstructionSet (P : ∀ {X : Type u}, SimpleGraph X → Prop)
    (hP : IsMinorClosedPred P) :
    ∃ 𝒪 : Finset (Σ n : ℕ, SimpleGraph (Fin n)),
      (𝒪 : Set (Σ n : ℕ, SimpleGraph (Fin n))) = minorObstructionSet P ∧
      IsAntichain finMinorRel (𝒪 : Set (Σ n : ℕ, SimpleGraph (Fin n))) ∧
      ∀ {V : Type u} [Finite V] (G : SimpleGraph V), P G ↔ ∀ H ∈ 𝒪, ¬ IsMinor H.2 G := by
  classical
  have hfin := finite_minorObstructionSet P hP
  refine ⟨hfin.toFinset, hfin.coe_toFinset, ?_, fun G ↦ ?_⟩
  · rw [hfin.coe_toFinset]
    exact pairwise_not_isMinor_minorObstructionSet P
  · simpa only [Finset.mem_coe, hfin.mem_toFinset] using
      (mem_iff_forall_minorObstructionSet_not_isMinor hP (G := G))

/-- **Finite minimal forbidden-minor basis for minor-closed predicates**: every minor-closed
predicate `P` is characterized on finite simple graphs by excluding a finite antichain `𝒪` of
minor-minimal obstructions to `P`. -/
theorem exists_finset_minimal_forbidden_minors {P : ∀ {X : Type u}, SimpleGraph X → Prop}
    (hP : IsMinorClosedPred P) :
    ∃ 𝒪 : Finset (Σ n : ℕ, SimpleGraph (Fin n)),
      (∀ H ∈ 𝒪, IsMinorMinimalObstruction P (liftFinGraph.{u} H.2)) ∧
      IsAntichain finMinorRel (𝒪 : Set (Σ n : ℕ, SimpleGraph (Fin n))) ∧
      ∀ {V : Type u} [Finite V] (G : SimpleGraph V), P G ↔ ∀ H ∈ 𝒪, ¬ IsMinor H.2 G := by
  obtain ⟨𝒪, hEq, hanti, hmem⟩ := exists_finset_minorObstructionSet P hP
  refine ⟨𝒪, fun H hH ↦ ?_, hanti, hmem⟩
  have hH_mem : H ∈ minorObstructionSet P := hEq ▸ hH
  exact (mem_minorObstructionSet_iff.mp hH_mem).2

/-- **Finite minimal forbidden-minor basis for minor-closed classes**: every minor-closed set
`ℱ : Set (Σ n : ℕ, SimpleGraph (Fin n))` is characterized by a finite antichain `𝒪` of
strict-minor-minimal forbidden graphs outside `ℱ`. -/
theorem exists_finset_forbidden_minors_of_isMinorClosed
    {ℱ : Set (Σ n : ℕ, SimpleGraph (Fin n))} (hℱ : IsMinorClosed ℱ) :
    ∃ 𝒪 : Finset (Σ n : ℕ, SimpleGraph (Fin n)),
      (∀ H ∈ 𝒪, H ∉ ℱ) ∧
      (∀ H ∈ 𝒪, ∀ K, strictFinMinorRel K H → K ∈ ℱ) ∧
      IsAntichain finMinorRel (𝒪 : Set (Σ n : ℕ, SimpleGraph (Fin n))) ∧
      ∀ G : Σ n : ℕ, SimpleGraph (Fin n), G ∈ ℱ ↔ ∀ H ∈ 𝒪, ¬ IsMinor H.2 G.2 := by
  classical
  let M : Set (Σ n : ℕ, SimpleGraph (Fin n)) :=
    {H | H ∉ ℱ ∧ ∀ K, strictFinMinorRel K H → K ∈ ℱ}
  let Q := {q : FinGraphIso // ∃ H ∈ M, FinGraphIso.mk H = q}
  let rep : Q → Σ n : ℕ, SimpleGraph (Fin n) := fun q ↦ q.property.choose
  have hrep_M : ∀ q : Q, rep q ∈ M := fun q ↦ q.property.choose_spec.1
  have hrep_mk : ∀ q : Q, FinGraphIso.mk (rep q) = q.val := fun q ↦ q.property.choose_spec.2
  let S : Set (Σ n : ℕ, SimpleGraph (Fin n)) := Set.range rep
  have hS_anti : IsAntichain finMinorRel S := by
    rintro _ ⟨q₁, rfl⟩ _ ⟨q₂, rfl⟩ hne hle
    by_cases hrev : finMinorRel (rep q₂) (rep q₁)
    · have hq : q₁ = q₂ := Subtype.ext (by
        rw [← hrep_mk q₁, ← hrep_mk q₂, mk_eq_mk_finGraphIso_iff]
        exact (finMinorRel_iff.mp hle).nonempty_iso_of_isMinor (finMinorRel_iff.mp hrev))
      exact hne (congrArg rep hq)
    · exact (hrep_M q₁).1 ((hrep_M q₂).2 (rep q₁) ⟨hle, hrev⟩)
  have hS_fin : S.Finite := finite_of_isAntichain_finMinorRel hS_anti
  let 𝒪 : Finset (Σ n : ℕ, SimpleGraph (Fin n)) := hS_fin.toFinset
  refine ⟨𝒪, ?_, ?_, ?_, ?_⟩
  · intro H hH
    rcases (hS_fin.mem_toFinset.mp hH : H ∈ S) with ⟨q, rfl⟩
    exact (hrep_M q).1
  · intro H hH K hKH
    rcases (hS_fin.mem_toFinset.mp hH : H ∈ S) with ⟨q, rfl⟩
    exact (hrep_M q).2 K hKH
  · rw [hS_fin.coe_toFinset]
    exact hS_anti
  · intro G
    refine ⟨fun hG H hH hHG ↦ ?_, fun hforb ↦ ?_⟩
    · rcases (hS_fin.mem_toFinset.mp hH : H ∈ S) with ⟨q, rfl⟩
      exact (hrep_M q).1 (hℱ hG hHG)
    · by_contra hG
      obtain ⟨H₀, ⟨hH₀_not, hH₀_G⟩, hH₀_min⟩ :=
        wellFounded_strictFinMinorRel.has_min
          {K | K ∉ ℱ ∧ finMinorRel K G} ⟨G, hG, IsMinor.refl G.2⟩
      have hH₀_M : H₀ ∈ M := ⟨hH₀_not, fun K hKH₀ ↦ by
        by_contra hK_not
        exact hH₀_min K ⟨hK_not, (finMinorRel_iff.mp hKH₀.1).trans hH₀_G⟩ hKH₀⟩
      let q₀ : Q := ⟨FinGraphIso.mk H₀, ⟨H₀, hH₀_M, rfl⟩⟩
      have hmem : rep q₀ ∈ 𝒪 := hS_fin.mem_toFinset.mpr ⟨q₀, rfl⟩
      obtain ⟨e⟩ := mk_eq_mk_finGraphIso_iff.mp (hrep_mk q₀)
      exact hforb (rep q₀) hmem (e.toCopy.isMinor.trans hH₀_G)

/-- Concrete finite forbidden-minor basis for bounded treewidth (`HasTreewidthLe k`). -/
theorem exists_finset_minimal_forbidden_minors_hasTreewidthLe (k : ℕ) :
    ∃ 𝒪 : Finset (Σ n : ℕ, SimpleGraph (Fin n)),
      (∀ H ∈ 𝒪, ¬ H.2.HasTreewidthLe k) ∧
      IsAntichain finMinorRel (𝒪 : Set (Σ n : ℕ, SimpleGraph (Fin n))) ∧
      ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
        G.HasTreewidthLe k ↔ ∀ H ∈ 𝒪, ¬ IsMinor H.2 G := by
  obtain ⟨𝒪, hmin, hanti, hmem⟩ :=
    exists_finset_minimal_forbidden_minors (isMinorClosedPred_hasTreewidthLe.{u} k)
  refine ⟨𝒪, fun H hH htw ↦ (hmin H hH).1 ?_, hanti, hmem⟩
  exact (liftFinGraphIso.{u} H.2).hasTreewidthLe_iff.mpr htw

/-- Concrete finite forbidden-minor basis for bounded pathwidth (`HasPathwidthLe k`). -/
theorem exists_finset_minimal_forbidden_minors_hasPathwidthLe (k : ℕ) :
    ∃ 𝒪 : Finset (Σ n : ℕ, SimpleGraph (Fin n)),
      (∀ H ∈ 𝒪, ¬ H.2.HasPathwidthLe k) ∧
      IsAntichain finMinorRel (𝒪 : Set (Σ n : ℕ, SimpleGraph (Fin n))) ∧
      ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
        G.HasPathwidthLe k ↔ ∀ H ∈ 𝒪, ¬ IsMinor H.2 G := by
  obtain ⟨𝒪, hmin, hanti, hmem⟩ :=
    exists_finset_minimal_forbidden_minors (isMinorClosedPred_hasPathwidthLe.{u} k)
  refine ⟨𝒪, fun H hH hpw ↦ (hmin H hH).1 ?_, hanti, hmem⟩
  exact (liftFinGraphIso.{u} H.2).hasPathwidthLe_iff.mpr hpw

/-- **Descending Chain Condition on `SimpleGraph.FinGraphIso`**: every antitone sequence
`C 0 ⊇ C 1 ⊇ ⋯` of lower sets in `FinGraphIso` stabilizes. -/
theorem exists_eq_of_antitone_isLowerSet_finGraphIso {C : ℕ → Set FinGraphIso}
    (hlow : ∀ n, IsLowerSet (C n)) (hanti : Antitone C) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → C n = C N := by
  classical
  let Cinf : Set FinGraphIso := ⋂ n : ℕ, C n
  have hbasis := Order.isForbiddenBasis_minimalObstructions (isLowerSet_iInter hlow)
  have hfin := finite_minimalObstructions_finGraphIso Cinf
  have hex : ∀ c : hfin.toFinset, ∃ m : ℕ, c.val ∉ C m := fun c ↦ by
    have hc : c.val ∉ Cinf := (hfin.mem_toFinset.mp c.property).notMem
    simpa only [Cinf, Set.mem_iInter, not_forall] using hc
  let N : ℕ := hfin.toFinset.attach.sup fun c ↦ (hex c).choose
  refine ⟨N, fun n hn ↦ Set.ext fun x ↦ ⟨fun hxn ↦ hanti hn hxn, fun hxN ↦ ?_⟩⟩
  have hxinf : x ∈ Cinf := hbasis.mem_iff.mpr fun c hc hcx ↦ by
    let cSub : hfin.toFinset := ⟨c, hfin.mem_toFinset.mpr hc⟩
    exact (hex cSub).choose_spec (hanti
      (Finset.le_sup (f := fun d ↦ (hex d).choose) (Finset.mem_attach _ cSub))
      (hlow N hcx hxN))
  exact Set.mem_iInter.mp hxinf n

/-- **Descending Chain Condition for `SimpleGraph.IsMinorClosed`**: every antitone sequence
`ℱ 0 ⊇ ℱ 1 ⊇ ⋯` of minor-closed subsets of `Σ n : ℕ, SimpleGraph (Fin n)` stabilizes. -/
theorem exists_eq_of_antitone_isMinorClosed
    {ℱ : ℕ → Set (Σ n : ℕ, SimpleGraph (Fin n))}
    (hclosed : ∀ n, IsMinorClosed (ℱ n)) (hanti : Antitone ℱ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ℱ n = ℱ N := by
  let C : ℕ → Set FinGraphIso := fun n ↦ {c : FinGraphIso | c.out ∈ ℱ n}
  have hC_mem : ∀ (n : ℕ) (G : Σ n : ℕ, SimpleGraph (Fin n)),
      FinGraphIso.mk G ∈ C n ↔ G ∈ ℱ n := fun n G ↦ by
    obtain ⟨e⟩ := mk_eq_mk_finGraphIso_iff.mp (Quotient.out_eq (FinGraphIso.mk G))
    exact ⟨fun h ↦ hclosed n h e.symm.toCopy.isMinor, fun h ↦ hclosed n h e.toCopy.isMinor⟩
  have hC_lower : ∀ n, IsLowerSet (C n) := fun n c₂ c₁ hle hc₂ ↦ by
    have h₁ : FinGraphIso.mk c₁.out = c₁ := Quotient.out_eq c₁
    have h₂ : FinGraphIso.mk c₂.out = c₂ := Quotient.out_eq c₂
    rw [← h₁, ← h₂, mk_le_mk_finGraphIso_iff] at hle
    exact hclosed n hc₂ hle
  have hC_anti : Antitone C := fun _ _ hmn _ hc ↦ hanti hmn hc
  obtain ⟨N, hN⟩ := exists_eq_of_antitone_isLowerSet_finGraphIso hC_lower hC_anti
  refine ⟨N, fun n hn ↦ Set.ext fun G ↦ ?_⟩
  rw [← hC_mem n G, ← hC_mem N G, hN n hn]

/-- **Descending Chain Condition for `SimpleGraph.IsMinorClosedPred`**: every pointwise-antitone
sequence `P 0, P 1, …` of minor-closed graph predicates stabilizes on all finite simple graphs in
universe `u`. -/
theorem exists_forall_ge_iff_of_antitone_isMinorClosedPred
    {P : ℕ → ∀ {X : Type u}, SimpleGraph X → Prop}
    (hclosed : ∀ n, IsMinorClosedPred (P n))
    (hanti : ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ {X : Type u} (G : SimpleGraph X), P n G → P m G) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ {V : Type u} [Finite V] (G : SimpleGraph V), P n G ↔ P N G := by
  let C : ℕ → Set FinGraphIso := fun n ↦ finGraphIsoClass (P n)
  have hC_lower : ∀ n, IsLowerSet (C n) := fun n ↦ isLowerSet_finGraphIsoClass (hclosed n)
  have hC_anti : Antitone C := fun _ _ hmn c hc ↦ hanti hmn (liftFinGraph.{u} c.out.2) hc
  obtain ⟨N, hN⟩ := exists_eq_of_antitone_isLowerSet_finGraphIso hC_lower hC_anti
  refine ⟨N, fun n hn V _ G ↦ ?_⟩
  rw [← toFinGraphIso_mem_finGraphIsoClass_iff (hclosed n),
    ← toFinGraphIso_mem_finGraphIsoClass_iff (hclosed N)]
  change toFinGraphIso G ∈ C n ↔ toFinGraphIso G ∈ C N
  rw [hN n hn]

/-- There are only countably many minor-closed classes of finite simple graphs on
`Σ n : ℕ, SimpleGraph (Fin n)`. -/
theorem countable_isMinorClosed :
    {ℱ : Set (Σ n : ℕ, SimpleGraph (Fin n)) | IsMinorClosed ℱ}.Countable := by
  let Φ : Finset (Σ n : ℕ, SimpleGraph (Fin n)) → Set (Σ n : ℕ, SimpleGraph (Fin n)) :=
    fun 𝒪 ↦ {G | ∀ H ∈ 𝒪, ¬ IsMinor H.2 G.2}
  have hsub : {ℱ : Set (Σ n : ℕ, SimpleGraph (Fin n)) | IsMinorClosed ℱ} ⊆ Set.range Φ := by
    intro ℱ hℱ
    obtain ⟨𝒪, _, _, _, h𝒪⟩ := exists_finset_forbidden_minors_of_isMinorClosed hℱ
    exact ⟨𝒪, Set.ext fun G ↦ (h𝒪 G).symm⟩
  exact (Set.countable_range Φ).mono hsub

end RobertsonSeymourAndCorollaries

end PaperLib.SimpleGraph
