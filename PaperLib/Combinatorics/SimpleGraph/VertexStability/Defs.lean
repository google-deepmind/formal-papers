module

public import PaperLib.Combinatorics.SimpleGraph.VertexCritical
public import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Chromatic and Clique Vertex Stability Numbers

Foundational theory under standard Lean axioms for vertex-deletion stability of chromatic number
and clique number on canonical `SimpleGraph` carriers:
1. The four `ℕ∞`-valued invariants `SimpleGraph.chromaticVertexStability` ($\mathrm{vs}_\chi(G)$),
   `SimpleGraph.indepChromaticVertexStability` ($\mathrm{ivs}_\chi(G)$),
   `SimpleGraph.cliqueVertexStability` ($\mathrm{vs}_\omega(G)$), and
   `SimpleGraph.indepCliqueVertexStability` ($\mathrm{ivs}_\omega(G)$), taking value `⊤` when no
   deletion set (or independent deletion set) strictly lowers the parameter.
2. Complete `Set` and `Finset` infimum, upper-bound, lower-bound, attainment, `ℕ`-cast, `⊤`, and
   clique-hitting characterizations (`SimpleGraph.cliqueNum_induce_compl_lt_iff`,
   `SimpleGraph.card_le_cliqueVertexStability_of_pairwise_disjoint_isNClique`), so downstream
   modules never need to unfold the four definitions.
3. Graph isomorphism invariance, monotonicity, positive lower bounds, `[IsEmpty V]` evaluations,
   finiteness on nonempty finite graphs, optimal color-class characterization, singleton and
   `IsVertexCritical` bridges, comparison under `(G.cliqueNum : ℕ∞) = G.chromaticNumber`, and
   disjoint-union (`G ⊕g H`) reductions (`SimpleGraph.maxDegree_sum`,
   `SimpleGraph.chromaticNumber_sum_eq_left_of_lt`,
   `SimpleGraph.chromaticVertexStability_sum_eq_left_of_lt`,
   `SimpleGraph.indepChromaticVertexStability_sum_eq_left_of_lt`).
4. Exact benchmark evaluations on edgeless graphs `⊥`, complete graphs `⊤`, `cycleGraph 5`
   ($\mathrm{vs}_\omega(C_5) = 3 < \infty = \mathrm{ivs}_\omega(C_5)$), and `pathGraph 4`.

## Main declarations

- **Core invariants**: `SimpleGraph.chromaticVertexStability`,
  `SimpleGraph.indepChromaticVertexStability`, `SimpleGraph.cliqueVertexStability`,
  `SimpleGraph.indepCliqueVertexStability`, `SimpleGraph.chromaticVertexStability_def`,
  `SimpleGraph.indepChromaticVertexStability_def`, `SimpleGraph.cliqueVertexStability_def`,
  `SimpleGraph.indepCliqueVertexStability_def`.
- **`Finset` and clique-hitting API**: `SimpleGraph.chromaticVertexStability_eq_iInf_finset`,
  `SimpleGraph.indepChromaticVertexStability_eq_iInf_finset`,
  `SimpleGraph.cliqueVertexStability_eq_iInf_finset`,
  `SimpleGraph.indepCliqueVertexStability_eq_iInf_finset`,
  `SimpleGraph.chromaticVertexStability_le_card_of_lt`,
  `SimpleGraph.indepChromaticVertexStability_le_card_of_lt`,
  `SimpleGraph.cliqueVertexStability_le_card_of_lt`,
  `SimpleGraph.indepCliqueVertexStability_le_card_of_lt`,
  `SimpleGraph.le_chromaticVertexStability_iff`,
  `SimpleGraph.le_indepChromaticVertexStability_iff`, `SimpleGraph.le_cliqueVertexStability_iff`,
  `SimpleGraph.le_indepCliqueVertexStability_iff`,
  `SimpleGraph.exists_finset_chromaticVertexStability_eq`,
  `SimpleGraph.exists_finset_indepChromaticVertexStability_eq`,
  `SimpleGraph.exists_finset_cliqueVertexStability_eq`,
  `SimpleGraph.exists_finset_indepCliqueVertexStability_eq`,
  `SimpleGraph.chromaticVertexStability_eq_natCast_iff`,
  `SimpleGraph.indepChromaticVertexStability_eq_natCast_iff`,
  `SimpleGraph.cliqueVertexStability_eq_natCast_iff`,
  `SimpleGraph.indepCliqueVertexStability_eq_natCast_iff`,
  `SimpleGraph.indepCliqueVertexStability_eq_top_iff`, `SimpleGraph.cliqueNum_induce_compl_lt_iff`,
  `SimpleGraph.cliqueVertexStability_le_card_of_forall_isNClique_inter_nonempty`,
  `SimpleGraph.indepCliqueVertexStability_le_card_of_forall_isNClique_inter_nonempty`,
  `SimpleGraph.card_le_cliqueVertexStability_of_pairwise_disjoint_isNClique`.
- **Isomorphism, monotonicity, finiteness, and color classes**:
  `SimpleGraph.Iso.chromaticVertexStability_eq`,
  `SimpleGraph.Iso.indepChromaticVertexStability_eq`, `SimpleGraph.Iso.cliqueVertexStability_eq`,
  `SimpleGraph.Iso.indepCliqueVertexStability_eq`,
  `SimpleGraph.chromaticVertexStability_le_indepChromaticVertexStability`,
  `SimpleGraph.cliqueVertexStability_le_indepCliqueVertexStability`,
  `SimpleGraph.one_le_chromaticVertexStability`, `SimpleGraph.one_le_cliqueVertexStability`,
  `SimpleGraph.chromaticVertexStability_ne_top`,
  `SimpleGraph.indepChromaticVertexStability_ne_top`, `SimpleGraph.cliqueVertexStability_ne_top`,
  `SimpleGraph.chromaticNumber_induce_compl_lt_iff_colorable`,
  `SimpleGraph.isIndepSet_and_colorable_induce_compl_iff_exists_coloring`,
  `SimpleGraph.indepChromaticVertexStability_eq_iInf_colorClass`,
  `SimpleGraph.indepChromaticVertexStability_le_card_div`,
  `SimpleGraph.chromaticVertexStability_eq_one_iff_indepChromaticVertexStability_eq_one`,
  `SimpleGraph.cliqueVertexStability_eq_one_iff_indepCliqueVertexStability_eq_one`,
  `SimpleGraph.IsVertexCritical.chromaticVertexStability_eq_one`,
  `SimpleGraph.IsVertexCritical.indepChromaticVertexStability_eq_one`,
  `SimpleGraph.cliqueVertexStability_le_chromaticVertexStability_of_cliqueNum_eq`,
  `SimpleGraph.indepCliqueVertexStability_le_indepChromaticVertexStability_of_cliqueNum_eq`,
  `SimpleGraph.indepCliqueVertexStability_ne_top_of_cliqueNum_eq`.
- **Disjoint union and benchmarks**: `SimpleGraph.maxDegree_sum`,
  `SimpleGraph.chromaticNumber_sum_eq_left_of_lt`, `SimpleGraph.chromaticNumber_sum_eq_right_of_lt`,
  `SimpleGraph.chromaticVertexStability_sum_eq_left_of_lt`,
  `SimpleGraph.chromaticVertexStability_sum_eq_right_of_lt`,
  `SimpleGraph.indepChromaticVertexStability_sum_eq_left_of_lt`,
  `SimpleGraph.indepChromaticVertexStability_sum_eq_right_of_lt`,
  `SimpleGraph.chromaticVertexStability_bot`, `SimpleGraph.indepChromaticVertexStability_bot`,
  `SimpleGraph.cliqueVertexStability_bot`, `SimpleGraph.indepCliqueVertexStability_bot`,
  `SimpleGraph.chromaticVertexStability_top`, `SimpleGraph.indepChromaticVertexStability_top`,
  `SimpleGraph.cliqueVertexStability_top`, `SimpleGraph.indepCliqueVertexStability_top`,
  `SimpleGraph.chromaticVertexStability_cycleGraph_five`,
  `SimpleGraph.indepChromaticVertexStability_cycleGraph_five`,
  `SimpleGraph.cliqueVertexStability_cycleGraph_five`,
  `SimpleGraph.indepCliqueVertexStability_cycleGraph_five`,
  `SimpleGraph.chromaticVertexStability_pathGraph_four`,
  `SimpleGraph.indepChromaticVertexStability_pathGraph_four`,
  `SimpleGraph.cliqueVertexStability_pathGraph_four`,
  `SimpleGraph.indepCliqueVertexStability_pathGraph_four`.

## References

* Stijn Cambie, John Haslegrave, Ross J. Kang, *When removing an independent set is optimal for
  reducing the chromatic number*, arXiv:2203.13833 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Core Definitions and Definitional Lemmas -/

section Defs

private noncomputable def enatCliqueNum {V : Type*} (G : SimpleGraph V) : ℕ∞ :=
  ⨆ (n : ℕ) (_ : ∃ s, G.IsNClique n s), (n : ℕ∞)

private lemma enatCliqueNum_eq_cliqueNum {V : Type*} [Finite V] (G : SimpleGraph V) :
    enatCliqueNum G = (G.cliqueNum : ℕ∞) :=
  le_antisymm
    (iSup₂_le fun _ ⟨_, hs⟩ ↦ Nat.cast_le.mpr (hs.card_eq ▸ hs.isClique.card_le_cliqueNum))
    (le_iSup₂_of_le G.cliqueNum G.exists_isNClique_cliqueNum le_rfl)

private lemma enatCliqueNum_le_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) : enatCliqueNum G ≤ enatCliqueNum H := by
  classical
  refine iSup₂_le fun n ⟨s, hs⟩ ↦ le_iSup₂_of_le n ⟨s.map f.toEquiv.toEmbedding,
    ⟨fun _ ha _ hb hab ↦ ?_, by simpa using hs.card_eq⟩⟩ le_rfl
  obtain ⟨a, ha', rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨b, hb', rfl⟩ := Finset.mem_map.mp hb
  exact f.map_rel_iff.mpr (hs.isClique ha' hb' (fun h ↦ hab (congrArg f h)))

private lemma enatCliqueNum_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : enatCliqueNum G = enatCliqueNum H :=
  le_antisymm (enatCliqueNum_le_of_iso e) (enatCliqueNum_le_of_iso e.symm)

private lemma enatCliqueNum_of_isEmpty {V : Type*} [IsEmpty V] (G : SimpleGraph V) :
    enatCliqueNum G = 0 :=
  nonpos_iff_eq_zero.mp <| iSup₂_le fun n ⟨s, hs⟩ ↦ by
    rw [s.eq_empty_of_isEmpty] at hs; simp [← hs.card_eq]

/-- The **chromatic vertex stability number** $\mathrm{vs}_\chi(G) \in \mathbb{N}_\infty$: the
minimum cardinality of a vertex subset $S \subseteq V$ whose deletion strictly lowers the
chromatic number of $G$, or `⊤` if no such subset exists. -/
noncomputable def chromaticVertexStability {V : Type*} (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (S : Set V) (_ : (G.induce Sᶜ).chromaticNumber < G.chromaticNumber), S.encard

/-- The **independent chromatic vertex stability number**
$\mathrm{ivs}_\chi(G) \in \mathbb{N}_\infty$: the minimum cardinality of an independent vertex
subset $S \subseteq V$ whose deletion strictly lowers the chromatic number of $G$, or `⊤` if no
such independent subset exists. -/
noncomputable def indepChromaticVertexStability {V : Type*} (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (S : Set V) (_ : G.IsIndepSet S) (_ : (G.induce Sᶜ).chromaticNumber < G.chromaticNumber),
    S.encard

/-- The **clique vertex stability number** $\mathrm{vs}_\omega(G) \in \mathbb{N}_\infty$: the
minimum cardinality of a vertex subset $S \subseteq V$ whose deletion strictly lowers the
`ℕ∞`-valued clique number $\sup \{n \in \mathbb{N} : \exists K,\; G.\mathrm{IsNClique}\ n\ K\}$,
or `⊤` if no such subset exists. -/
noncomputable def cliqueVertexStability {V : Type*} (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (S : Set V) (_ : (⨆ (n : ℕ) (_ : ∃ s, (G.induce Sᶜ).IsNClique n s), (n : ℕ∞)) <
    ⨆ (n : ℕ) (_ : ∃ s, G.IsNClique n s), (n : ℕ∞)), S.encard

/-- The **independent clique vertex stability number**
$\mathrm{ivs}_\omega(G) \in \mathbb{N}_\infty$: the minimum cardinality of an independent vertex
subset $S \subseteq V$ whose deletion strictly lowers the `ℕ∞`-valued clique number of $G$, or
`⊤` if no such independent subset exists. -/
noncomputable def indepCliqueVertexStability {V : Type*} (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (S : Set V) (_ : G.IsIndepSet S)
    (_ : (⨆ (n : ℕ) (_ : ∃ s, (G.induce Sᶜ).IsNClique n s), (n : ℕ∞)) <
      ⨆ (n : ℕ) (_ : ∃ s, G.IsNClique n s), (n : ℕ∞)), S.encard

/-- Definitional expansion of `SimpleGraph.chromaticVertexStability`. -/
lemma chromaticVertexStability_def {V : Type*} (G : SimpleGraph V) :
    G.chromaticVertexStability =
      ⨅ (S : Set V) (_ : (G.induce Sᶜ).chromaticNumber < G.chromaticNumber), S.encard := rfl

/-- Definitional expansion of `SimpleGraph.indepChromaticVertexStability`. -/
lemma indepChromaticVertexStability_def {V : Type*} (G : SimpleGraph V) :
    G.indepChromaticVertexStability =
      ⨅ (S : Set V) (_ : G.IsIndepSet S) (_ : (G.induce Sᶜ).chromaticNumber < G.chromaticNumber),
        S.encard := rfl

/-- Definitional expansion of `SimpleGraph.cliqueVertexStability`. -/
lemma cliqueVertexStability_def {V : Type*} (G : SimpleGraph V) :
    G.cliqueVertexStability =
      ⨅ (S : Set V) (_ : (⨆ (n : ℕ) (_ : ∃ s, (G.induce Sᶜ).IsNClique n s), (n : ℕ∞)) <
        ⨆ (n : ℕ) (_ : ∃ s, G.IsNClique n s), (n : ℕ∞)), S.encard := rfl

/-- Definitional expansion of `SimpleGraph.indepCliqueVertexStability`. -/
lemma indepCliqueVertexStability_def {V : Type*} (G : SimpleGraph V) :
    G.indepCliqueVertexStability =
      ⨅ (S : Set V) (_ : G.IsIndepSet S)
        (_ : (⨆ (n : ℕ) (_ : ∃ s, (G.induce Sᶜ).IsNClique n s), (n : ℕ∞)) <
          ⨆ (n : ℕ) (_ : ∃ s, G.IsNClique n s), (n : ℕ∞)), S.encard := rfl

private lemma enatCliqueNum_induce_lt_iff {V : Type*} [Finite V] {G : SimpleGraph V} {S : Set V} :
    (⨆ (n : ℕ) (_ : ∃ s, (G.induce Sᶜ).IsNClique n s), (n : ℕ∞)) <
      (⨆ (n : ℕ) (_ : ∃ s, G.IsNClique n s), (n : ℕ∞)) ↔
      (G.induce Sᶜ).cliqueNum < G.cliqueNum := by
  change enatCliqueNum (G.induce Sᶜ) < enatCliqueNum G ↔ _
  rw [enatCliqueNum_eq_cliqueNum, enatCliqueNum_eq_cliqueNum, Nat.cast_lt]

private lemma cliqueVertexStability_eq_iInf_cliqueNum {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.cliqueVertexStability =
      ⨅ (S : Set V) (_ : (G.induce Sᶜ).cliqueNum < G.cliqueNum), S.encard :=
  le_antisymm
    (le_iInf₂ fun S h ↦ iInf₂_le S (enatCliqueNum_induce_lt_iff.mpr h))
    (le_iInf₂ fun S h ↦ iInf₂_le S (enatCliqueNum_induce_lt_iff.mp h))

private lemma indepCliqueVertexStability_eq_iInf_cliqueNum {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    G.indepCliqueVertexStability =
      ⨅ (S : Set V) (_ : G.IsIndepSet S) (_ : (G.induce Sᶜ).cliqueNum < G.cliqueNum), S.encard :=
  le_antisymm
    (le_iInf₂ fun S hI ↦ le_iInf fun h ↦
      iInf₂_le_of_le S hI (iInf_le _ (enatCliqueNum_induce_lt_iff.mpr h)))
    (le_iInf₂ fun S hI ↦ le_iInf fun h ↦
      iInf₂_le_of_le S hI (iInf_le _ (enatCliqueNum_induce_lt_iff.mp h)))

/-- Any subset `S : Set V` strictly lowering `G.chromaticNumber` gives
`G.chromaticVertexStability ≤ S.encard`. -/
theorem chromaticVertexStability_le_encard_of_lt {V : Type*} {G : SimpleGraph V} {S : Set V}
    (h : (G.induce Sᶜ).chromaticNumber < G.chromaticNumber) :
    G.chromaticVertexStability ≤ S.encard := iInf₂_le S h

/-- Any independent `S : Set V` strictly lowering `G.chromaticNumber` gives
`G.indepChromaticVertexStability ≤ S.encard`. -/
theorem indepChromaticVertexStability_le_encard_of_lt {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hI : G.IsIndepSet S) (h : (G.induce Sᶜ).chromaticNumber < G.chromaticNumber) :
    G.indepChromaticVertexStability ≤ S.encard := iInf₂_le_of_le S hI (iInf_le _ h)

/-- Any subset `S : Set V` strictly lowering `G.cliqueNum` gives
`G.cliqueVertexStability ≤ S.encard`. -/
theorem cliqueVertexStability_le_encard_of_lt {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Set V} (h : (G.induce Sᶜ).cliqueNum < G.cliqueNum) :
    G.cliqueVertexStability ≤ S.encard := by
  rw [cliqueVertexStability_eq_iInf_cliqueNum]; exact iInf₂_le S h

/-- Any independent `S : Set V` strictly lowering `G.cliqueNum` gives
`G.indepCliqueVertexStability ≤ S.encard`. -/
theorem indepCliqueVertexStability_le_encard_of_lt {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Set V} (hI : G.IsIndepSet S) (h : (G.induce Sᶜ).cliqueNum < G.cliqueNum) :
    G.indepCliqueVertexStability ≤ S.encard := by
  rw [indepCliqueVertexStability_eq_iInf_cliqueNum]; exact iInf₂_le_of_le S hI (iInf_le _ h)

/-- Any `Finset` `S` strictly lowering `G.chromaticNumber` gives
`G.chromaticVertexStability ≤ #S`. -/
theorem chromaticVertexStability_le_card_of_lt {V : Type*} {G : SimpleGraph V} {S : Finset V}
    (h : (G.induce (S : Set V)ᶜ).chromaticNumber < G.chromaticNumber) :
    G.chromaticVertexStability ≤ #S :=
  (G.chromaticVertexStability_le_encard_of_lt h).trans_eq (Set.encard_coe_eq_coe_finsetCard S)

/-- Any independent `Finset` `S` strictly lowering `G.chromaticNumber` gives
`G.indepChromaticVertexStability ≤ #S`. -/
theorem indepChromaticVertexStability_le_card_of_lt {V : Type*} {G : SimpleGraph V} {S : Finset V}
    (hI : G.IsIndepSet (S : Set V))
    (h : (G.induce (S : Set V)ᶜ).chromaticNumber < G.chromaticNumber) :
    G.indepChromaticVertexStability ≤ #S :=
  (G.indepChromaticVertexStability_le_encard_of_lt hI h).trans_eq
    (Set.encard_coe_eq_coe_finsetCard S)

/-- Any `Finset` `S` strictly lowering `G.cliqueNum` gives `G.cliqueVertexStability ≤ #S`. -/
theorem cliqueVertexStability_le_card_of_lt {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Finset V} (h : (G.induce (S : Set V)ᶜ).cliqueNum < G.cliqueNum) :
    G.cliqueVertexStability ≤ #S :=
  (G.cliqueVertexStability_le_encard_of_lt h).trans_eq (Set.encard_coe_eq_coe_finsetCard S)

/-- Any independent `Finset` `S` strictly lowering `G.cliqueNum` gives
`G.indepCliqueVertexStability ≤ #S`. -/
theorem indepCliqueVertexStability_le_card_of_lt {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Finset V} (hI : G.IsIndepSet (S : Set V))
    (h : (G.induce (S : Set V)ᶜ).cliqueNum < G.cliqueNum) :
    G.indepCliqueVertexStability ≤ #S :=
  (G.indepCliqueVertexStability_le_encard_of_lt hI h).trans_eq
    (Set.encard_coe_eq_coe_finsetCard S)

end Defs

/-! ### 2. `Finset` Characterizations and Clique-Hitting Reformulation -/

section FinsetHelpers

private lemma iInf_and_encard_eq {V : Type*} (P Q : Set V → Prop) :
    (⨅ (S : Set V) (_ : P S) (_ : Q S), S.encard) = ⨅ (S : Set V) (_ : P S ∧ Q S), S.encard :=
  le_antisymm (le_iInf₂ fun S h ↦ iInf₂_le_of_le S h.1 (iInf_le _ h.2))
    (le_iInf₂ fun S hP ↦ le_iInf fun hQ ↦ iInf₂_le S ⟨hP, hQ⟩)

private lemma iInf_and_finset_card_eq {V : Type*} (P Q : Finset V → Prop) :
    (⨅ (S : Finset V) (_ : P S) (_ : Q S), (#S : ℕ∞)) =
      ⨅ (S : Finset V) (_ : P S ∧ Q S), (#S : ℕ∞) :=
  le_antisymm (le_iInf₂ fun S h ↦ iInf₂_le_of_le S h.1 (iInf_le _ h.2))
    (le_iInf₂ fun S hP ↦ le_iInf fun hQ ↦ iInf₂_le S ⟨hP, hQ⟩)

end FinsetHelpers

section FinsetAPI

variable {V : Type*} [Finite V] {G : SimpleGraph V}

private lemma iInf_encard_eq_iInf_finset (P : Set V → Prop) :
    (⨅ (S : Set V) (_ : P S), S.encard) = ⨅ (S : Finset V) (_ : P (S : Set V)), (#S : ℕ∞) := by
  classical
  have := Fintype.ofFinite V
  refine le_antisymm (le_iInf₂ fun S hS ↦ (iInf₂_le (S : Set V) hS).trans_eq
    (Set.encard_coe_eq_coe_finsetCard S)) (le_iInf₂ fun S hS ↦ ?_)
  exact (iInf₂_le S.toFinset (by simpa using hS)).trans_eq
    (by simp [← Set.encard_coe_eq_coe_finsetCard])

private lemma le_iInf_encard_iff_finset {P : Set V → Prop} {r : ℕ∞} :
    r ≤ (⨅ (S : Set V) (_ : P S), S.encard) ↔ ∀ S : Finset V, P (S : Set V) → r ≤ #S := by
  rw [iInf_encard_eq_iInf_finset, le_iInf₂_iff]

private lemma exists_finset_iInf_encard_eq {P : Set V → Prop}
    (h : (⨅ (S : Set V) (_ : P S), S.encard) ≠ ⊤) :
    ∃ S : Finset V, P (S : Set V) ∧ (#S : ℕ∞) = ⨅ (T : Set V) (_ : P T), T.encard := by
  set v := ⨅ (T : Set V) (_ : P T), T.encard
  have hv : ((v.toNat : ℕ) : ℕ∞) = v := ENat.natCast_toNat h
  by_contra! hno
  have hlt : ((v.toNat + 1 : ℕ) : ℕ∞) ≤ v := le_iInf_encard_iff_finset.mpr fun S hS ↦ by
    have hle0 : v ≤ #S := le_iInf_encard_iff_finset.mp le_rfl S hS
    rw [← hv] at hle0
    have hle' : v.toNat ≤ #S := Nat.cast_le.mp hle0
    have hne' : #S ≠ v.toNat := fun heq ↦ hno S hS (by rw [heq, hv])
    exact Nat.cast_le.mpr (by omega)
  rw [← hv] at hlt
  have : v.toNat + 1 ≤ v.toNat := Nat.cast_le.mp hlt
  omega

private lemma iInf_encard_eq_natCast_iff {P : Set V → Prop} {k : ℕ} :
    (⨅ (S : Set V) (_ : P S), S.encard) = k ↔
      (∃ S : Finset V, P (S : Set V) ∧ #S = k) ∧ ∀ S : Finset V, P (S : Set V) → k ≤ #S := by
  refine ⟨fun h ↦ ?_, fun ⟨⟨S, hPS, hSk⟩, hle⟩ ↦ ?_⟩
  · obtain ⟨S, hPS, hSc⟩ := exists_finset_iInf_encard_eq (P := P) (h ▸ ENat.natCast_ne_top k)
    exact ⟨⟨S, hPS, Nat.cast_injective (hSc.trans h)⟩,
      fun T hPT ↦ Nat.cast_le.mp (le_iInf_encard_iff_finset.mp h.ge T hPT)⟩
  · subst hSk
    exact le_antisymm (iInf_encard_eq_iInf_finset P ▸ iInf₂_le S hPS)
      (le_iInf_encard_iff_finset.mpr fun T hPT ↦ Nat.cast_le.mpr (hle T hPT))

private lemma iInf_encard_eq_top_iff {P : Set V → Prop} :
    (⨅ (S : Set V) (_ : P S), S.encard) = ⊤ ↔ ∀ S : Finset V, ¬ P (S : Set V) := by
  rw [iInf_encard_eq_iInf_finset, iInf_eq_top]
  exact forall_congr' fun S ↦ iInf_eq_top.trans
    ⟨fun h hPS ↦ ENat.natCast_ne_top #S (h hPS), fun h hPS ↦ (h hPS).elim⟩

/-- `Finset` infimum characterization of `SimpleGraph.chromaticVertexStability`. -/
theorem chromaticVertexStability_eq_iInf_finset (G : SimpleGraph V) :
    G.chromaticVertexStability =
      ⨅ (S : Finset V) (_ : (G.induce (S : Set V)ᶜ).chromaticNumber < G.chromaticNumber),
        (#S : ℕ∞) := iInf_encard_eq_iInf_finset _

/-- `Finset` infimum characterization of `SimpleGraph.indepChromaticVertexStability`. -/
theorem indepChromaticVertexStability_eq_iInf_finset (G : SimpleGraph V) :
    G.indepChromaticVertexStability =
      ⨅ (S : Finset V) (_ : G.IsIndepSet (S : Set V))
        (_ : (G.induce (S : Set V)ᶜ).chromaticNumber < G.chromaticNumber), (#S : ℕ∞) := by
  rw [indepChromaticVertexStability_def, iInf_and_encard_eq, iInf_encard_eq_iInf_finset,
    iInf_and_finset_card_eq]

/-- `Finset` infimum characterization of `SimpleGraph.cliqueVertexStability`. -/
theorem cliqueVertexStability_eq_iInf_finset (G : SimpleGraph V) :
    G.cliqueVertexStability =
      ⨅ (S : Finset V) (_ : (G.induce (S : Set V)ᶜ).cliqueNum < G.cliqueNum), (#S : ℕ∞) := by
  rw [cliqueVertexStability_eq_iInf_cliqueNum, iInf_encard_eq_iInf_finset]

/-- `Finset` infimum characterization of `SimpleGraph.indepCliqueVertexStability`. -/
theorem indepCliqueVertexStability_eq_iInf_finset (G : SimpleGraph V) :
    G.indepCliqueVertexStability =
      ⨅ (S : Finset V) (_ : G.IsIndepSet (S : Set V))
        (_ : (G.induce (S : Set V)ᶜ).cliqueNum < G.cliqueNum), (#S : ℕ∞) := by
  rw [indepCliqueVertexStability_eq_iInf_cliqueNum, iInf_and_encard_eq, iInf_encard_eq_iInf_finset,
    iInf_and_finset_card_eq]

theorem le_chromaticVertexStability_iff {r : ℕ∞} :
    r ≤ G.chromaticVertexStability ↔
      ∀ S : Finset V, (G.induce (S : Set V)ᶜ).chromaticNumber < G.chromaticNumber → r ≤ #S :=
  le_iInf_encard_iff_finset

theorem le_indepChromaticVertexStability_iff {r : ℕ∞} :
    r ≤ G.indepChromaticVertexStability ↔
      ∀ S : Finset V, G.IsIndepSet (S : Set V) →
        (G.induce (S : Set V)ᶜ).chromaticNumber < G.chromaticNumber → r ≤ #S := by
  rw [indepChromaticVertexStability_def, iInf_and_encard_eq, le_iInf_encard_iff_finset]
  exact forall_congr' fun _ ↦ and_imp

theorem le_cliqueVertexStability_iff {r : ℕ∞} :
    r ≤ G.cliqueVertexStability ↔
      ∀ S : Finset V, (G.induce (S : Set V)ᶜ).cliqueNum < G.cliqueNum → r ≤ #S := by
  rw [cliqueVertexStability_eq_iInf_cliqueNum, le_iInf_encard_iff_finset]

theorem le_indepCliqueVertexStability_iff {r : ℕ∞} :
    r ≤ G.indepCliqueVertexStability ↔
      ∀ S : Finset V, G.IsIndepSet (S : Set V) →
        (G.induce (S : Set V)ᶜ).cliqueNum < G.cliqueNum → r ≤ #S := by
  rw [indepCliqueVertexStability_eq_iInf_cliqueNum, iInf_and_encard_eq, le_iInf_encard_iff_finset]
  exact forall_congr' fun _ ↦ and_imp

theorem natCast_le_chromaticVertexStability_iff {k : ℕ} :
    (k : ℕ∞) ≤ G.chromaticVertexStability ↔
      ∀ S : Finset V, (G.induce (S : Set V)ᶜ).chromaticNumber < G.chromaticNumber → k ≤ #S := by
  simp_rw [le_chromaticVertexStability_iff, Nat.cast_le]

theorem natCast_le_indepChromaticVertexStability_iff {k : ℕ} :
    (k : ℕ∞) ≤ G.indepChromaticVertexStability ↔
      ∀ S : Finset V, G.IsIndepSet (S : Set V) →
        (G.induce (S : Set V)ᶜ).chromaticNumber < G.chromaticNumber → k ≤ #S := by
  simp_rw [le_indepChromaticVertexStability_iff, Nat.cast_le]

theorem natCast_le_cliqueVertexStability_iff {k : ℕ} :
    (k : ℕ∞) ≤ G.cliqueVertexStability ↔
      ∀ S : Finset V, (G.induce (S : Set V)ᶜ).cliqueNum < G.cliqueNum → k ≤ #S := by
  simp_rw [le_cliqueVertexStability_iff, Nat.cast_le]

theorem natCast_le_indepCliqueVertexStability_iff {k : ℕ} :
    (k : ℕ∞) ≤ G.indepCliqueVertexStability ↔
      ∀ S : Finset V, G.IsIndepSet (S : Set V) →
        (G.induce (S : Set V)ᶜ).cliqueNum < G.cliqueNum → k ≤ #S := by
  simp_rw [le_indepCliqueVertexStability_iff, Nat.cast_le]

/-- When `G.chromaticVertexStability ≠ ⊤`, the infimum is attained by a `Finset V`. -/
theorem exists_finset_chromaticVertexStability_eq (h : G.chromaticVertexStability ≠ ⊤) :
    ∃ S : Finset V, (G.induce (S : Set V)ᶜ).chromaticNumber < G.chromaticNumber ∧
      (#S : ℕ∞) = G.chromaticVertexStability := exists_finset_iInf_encard_eq h

/-- When `G.indepChromaticVertexStability ≠ ⊤`, the infimum is attained by an independent
`Finset V`. -/
theorem exists_finset_indepChromaticVertexStability_eq (h : G.indepChromaticVertexStability ≠ ⊤) :
    ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧
      (G.induce (S : Set V)ᶜ).chromaticNumber < G.chromaticNumber ∧
      (#S : ℕ∞) = G.indepChromaticVertexStability := by
  rw [indepChromaticVertexStability_def, iInf_and_encard_eq] at h ⊢
  obtain ⟨S, ⟨hI, hlt⟩, hcard⟩ := exists_finset_iInf_encard_eq h
  exact ⟨S, hI, hlt, hcard⟩

/-- When `G.cliqueVertexStability ≠ ⊤`, the infimum is attained by a `Finset V`. -/
theorem exists_finset_cliqueVertexStability_eq (h : G.cliqueVertexStability ≠ ⊤) :
    ∃ S : Finset V, (G.induce (S : Set V)ᶜ).cliqueNum < G.cliqueNum ∧
      (#S : ℕ∞) = G.cliqueVertexStability := by
  rw [cliqueVertexStability_eq_iInf_cliqueNum] at h ⊢
  exact exists_finset_iInf_encard_eq h

/-- When `G.indepCliqueVertexStability ≠ ⊤`, the infimum is attained by an independent
`Finset V`. -/
theorem exists_finset_indepCliqueVertexStability_eq (h : G.indepCliqueVertexStability ≠ ⊤) :
    ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧
      (G.induce (S : Set V)ᶜ).cliqueNum < G.cliqueNum ∧
      (#S : ℕ∞) = G.indepCliqueVertexStability := by
  rw [indepCliqueVertexStability_eq_iInf_cliqueNum, iInf_and_encard_eq] at h ⊢
  obtain ⟨S, ⟨hI, hlt⟩, hcard⟩ := exists_finset_iInf_encard_eq h
  exact ⟨S, hI, hlt, hcard⟩

theorem chromaticVertexStability_eq_natCast_iff {k : ℕ} :
    G.chromaticVertexStability = k ↔
      (∃ S : Finset V, (G.induce (S : Set V)ᶜ).chromaticNumber < G.chromaticNumber ∧ #S = k) ∧
        ∀ S : Finset V, (G.induce (S : Set V)ᶜ).chromaticNumber < G.chromaticNumber → k ≤ #S :=
  iInf_encard_eq_natCast_iff

theorem indepChromaticVertexStability_eq_natCast_iff {k : ℕ} :
    G.indepChromaticVertexStability = k ↔
      (∃ S : Finset V, G.IsIndepSet (S : Set V) ∧
        (G.induce (S : Set V)ᶜ).chromaticNumber < G.chromaticNumber ∧ #S = k) ∧
        ∀ S : Finset V, G.IsIndepSet (S : Set V) →
          (G.induce (S : Set V)ᶜ).chromaticNumber < G.chromaticNumber → k ≤ #S := by
  rw [indepChromaticVertexStability_def, iInf_and_encard_eq, iInf_encard_eq_natCast_iff]
  exact and_congr (exists_congr fun _ ↦ and_assoc) (forall_congr' fun _ ↦ and_imp)

theorem cliqueVertexStability_eq_natCast_iff {k : ℕ} :
    G.cliqueVertexStability = k ↔
      (∃ S : Finset V, (G.induce (S : Set V)ᶜ).cliqueNum < G.cliqueNum ∧ #S = k) ∧
        ∀ S : Finset V, (G.induce (S : Set V)ᶜ).cliqueNum < G.cliqueNum → k ≤ #S := by
  rw [cliqueVertexStability_eq_iInf_cliqueNum, iInf_encard_eq_natCast_iff]

theorem indepCliqueVertexStability_eq_natCast_iff {k : ℕ} :
    G.indepCliqueVertexStability = k ↔
      (∃ S : Finset V, G.IsIndepSet (S : Set V) ∧
        (G.induce (S : Set V)ᶜ).cliqueNum < G.cliqueNum ∧ #S = k) ∧
        ∀ S : Finset V, G.IsIndepSet (S : Set V) →
          (G.induce (S : Set V)ᶜ).cliqueNum < G.cliqueNum → k ≤ #S := by
  rw [indepCliqueVertexStability_eq_iInf_cliqueNum, iInf_and_encard_eq, iInf_encard_eq_natCast_iff]
  exact and_congr (exists_congr fun _ ↦ and_assoc) (forall_congr' fun _ ↦ and_imp)

theorem chromaticVertexStability_eq_top_iff :
    G.chromaticVertexStability = ⊤ ↔
      ∀ S : Finset V, G.chromaticNumber ≤ (G.induce (S : Set V)ᶜ).chromaticNumber := by
  simp_rw [chromaticVertexStability_def, iInf_encard_eq_top_iff, not_lt]

theorem indepChromaticVertexStability_eq_top_iff :
    G.indepChromaticVertexStability = ⊤ ↔
      ∀ S : Finset V, G.IsIndepSet (S : Set V) →
        G.chromaticNumber ≤ (G.induce (S : Set V)ᶜ).chromaticNumber := by
  simp_rw [indepChromaticVertexStability_def, iInf_and_encard_eq, iInf_encard_eq_top_iff, not_and,
    not_lt]

theorem cliqueVertexStability_eq_top_iff :
    G.cliqueVertexStability = ⊤ ↔
      ∀ S : Finset V, G.cliqueNum ≤ (G.induce (S : Set V)ᶜ).cliqueNum := by
  simp_rw [cliqueVertexStability_eq_iInf_cliqueNum, iInf_encard_eq_top_iff, not_lt]

/-- Characterization of `G.indepCliqueVertexStability = ⊤` on a finite vertex type: no independent
`Finset` deletion strictly lowers `G.cliqueNum`. -/
theorem indepCliqueVertexStability_eq_top_iff :
    G.indepCliqueVertexStability = ⊤ ↔
      ∀ S : Finset V, G.IsIndepSet (S : Set V) →
        G.cliqueNum ≤ (G.induce (S : Set V)ᶜ).cliqueNum := by
  simp_rw [indepCliqueVertexStability_eq_iInf_cliqueNum, iInf_and_encard_eq, iInf_encard_eq_top_iff,
    not_and, not_lt]

end FinsetAPI

section CliqueHitting

/-- Clique-hitting reformulation: on a finite vertex type, deleting `S : Finset V` strictly lowers
`G.cliqueNum` if and only if `S` intersects every maximum (`G.cliqueNum`) clique of `G`. -/
theorem cliqueNum_induce_compl_lt_iff {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} :
    (G.induce (S : Set V)ᶜ).cliqueNum < G.cliqueNum ↔
      ∀ K : Finset V, G.IsNClique G.cliqueNum K → (S ∩ K).Nonempty := by
  refine ⟨fun hlt K hK ↦ ?_, fun hhit ↦ ?_⟩
  · by_contra hdisj
    rw [Finset.not_nonempty_iff_eq_empty] at hdisj
    have hsub : ∀ x ∈ K, x ∈ (S : Set V)ᶜ := fun x hx hxS ↦
      Finset.notMem_empty x (hdisj ▸ Finset.mem_inter.mpr ⟨Finset.mem_coe.mp hxS, hx⟩)
    let K' : Finset ((S : Set V)ᶜ : Set V) := K.subtype (· ∈ (S : Set V)ᶜ)
    have hmap : K'.map (.subtype _) = K := Finset.ext fun x ↦ by
      simp only [K', Finset.subtype_map, Finset.mem_filter]
      exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, hsub x hx⟩⟩
    have hK' : (G.induce (S : Set V)ᶜ).IsNClique G.cliqueNum K' :=
      (G.isNClique_induce_iff (S : Set V)ᶜ K' G.cliqueNum).mpr (hmap ▸ hK)
    exact hlt.not_ge (hK'.card_eq ▸ hK'.isClique.card_le_cliqueNum)
  · refine lt_of_le_of_ne (G.cliqueNum_induce_le (S : Set V)ᶜ) fun heq ↦ ?_
    obtain ⟨K', hK'⟩ := (G.induce (S : Set V)ᶜ).exists_isNClique_cliqueNum
    rw [heq, G.isNClique_induce_iff] at hK'
    obtain ⟨x, hx⟩ := hhit _ hK'
    obtain ⟨hxS, hxK⟩ := Finset.mem_inter.mp hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hxK
    exact y.property (Finset.mem_coe.mpr hxS)

/-- If a `Finset` `S` intersects every `G.cliqueNum`-clique of a finite graph `G`, then
`G.cliqueVertexStability ≤ #S`. -/
theorem cliqueVertexStability_le_card_of_forall_isNClique_inter_nonempty {V : Type*} [Finite V]
    [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    (hhit : ∀ K : Finset V, G.IsNClique G.cliqueNum K → (S ∩ K).Nonempty) :
    G.cliqueVertexStability ≤ #S :=
  G.cliqueVertexStability_le_card_of_lt (cliqueNum_induce_compl_lt_iff.mpr hhit)

/-- If an independent `Finset` `S` intersects every `G.cliqueNum`-clique of a finite graph `G`,
then `G.indepCliqueVertexStability ≤ #S`. -/
theorem indepCliqueVertexStability_le_card_of_forall_isNClique_inter_nonempty {V : Type*}
    [Finite V] [DecidableEq V] {G : SimpleGraph V} {S : Finset V} (hI : G.IsIndepSet (S : Set V))
    (hhit : ∀ K : Finset V, G.IsNClique G.cliqueNum K → (S ∩ K).Nonempty) :
    G.indepCliqueVertexStability ≤ #S :=
  G.indepCliqueVertexStability_le_card_of_lt hI (cliqueNum_induce_compl_lt_iff.mpr hhit)

/-- Any family of pairwise disjoint `G.cliqueNum`-cliques indexed by a `Fintype` `ι` lower-bounds
`G.cliqueVertexStability` by `Fintype.card ι`. -/
theorem card_le_cliqueVertexStability_of_pairwise_disjoint_isNClique {V ι : Type*} [Finite V]
    [Fintype ι] {G : SimpleGraph V} {K : ι → Finset V}
    (hcl : ∀ i, G.IsNClique G.cliqueNum (K i)) (hdisj : Pairwise fun i j ↦ Disjoint (K i) (K j)) :
    (Fintype.card ι : ℕ∞) ≤ G.cliqueVertexStability := by
  classical
  refine natCast_le_cliqueVertexStability_iff.mpr fun S hlt ↦ ?_
  have hhit := cliqueNum_induce_compl_lt_iff.mp hlt
  calc Fintype.card ι
      = ∑ _i : ι, 1 := by simp
    _ ≤ ∑ i : ι, #(S ∩ K i) := Finset.sum_le_sum fun i _ ↦ Finset.card_pos.mpr (hhit (K i) (hcl i))
    _ = #(Finset.univ.biUnion fun i ↦ S ∩ K i) := (Finset.card_biUnion fun _ _ _ _ hij ↦
          (hdisj hij).mono Finset.inter_subset_right Finset.inter_subset_right).symm
    _ ≤ #S := Finset.card_le_card fun x hx ↦ by
        obtain ⟨_, _, hx'⟩ := Finset.mem_biUnion.mp hx; exact (Finset.mem_inter.mp hx').1

end CliqueHitting

/-! ### 3. Isomorphism Transfer -/

section IsoTransfer

private def isoInduceCompl {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Set V) : G.induce Sᶜ ≃g H.induce (e '' S)ᶜ where
  toFun x := ⟨e x.val, by rintro ⟨y, hy, hyx⟩; exact x.property (e.injective hyx ▸ hy)⟩
  invFun y := ⟨e.symm y.val, fun hx ↦ y.property ⟨e.symm y.val, hx, e.apply_symm_apply y.val⟩⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_rel_iff' := fun {_ _} ↦ e.map_rel_iff'

private lemma isIndepSet_image_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {S : Set V} : H.IsIndepSet (e '' S) ↔ G.IsIndepSet S := by
  refine ⟨fun h x hx y hy hxy hadj ↦
    h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ (e.injective.ne hxy) (e.map_rel_iff.mpr hadj), ?_⟩
  rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy hadj
  exact h hx hy (fun heq ↦ hxy (congrArg e heq)) (e.map_rel_iff.mp hadj)

private lemma chromaticVertexStability_le_of_iso {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : H.chromaticVertexStability ≤ G.chromaticVertexStability :=
  le_iInf₂ fun S hlt ↦
    have hch : (H.induce (e '' S)ᶜ).chromaticNumber < H.chromaticNumber := by
      rwa [← chromaticNumber_congr (isoInduceCompl e S), ← chromaticNumber_congr e]
    (H.chromaticVertexStability_le_encard_of_lt hch).trans_eq (e.injective.encard_image S)

private lemma indepChromaticVertexStability_le_of_iso {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    H.indepChromaticVertexStability ≤ G.indepChromaticVertexStability :=
  le_iInf₂ fun S hI ↦ le_iInf fun hlt ↦
    have hch : (H.induce (e '' S)ᶜ).chromaticNumber < H.chromaticNumber := by
      rwa [← chromaticNumber_congr (isoInduceCompl e S), ← chromaticNumber_congr e]
    (H.indepChromaticVertexStability_le_encard_of_lt ((isIndepSet_image_iso e).mpr hI)
      hch).trans_eq (e.injective.encard_image S)

private lemma cliqueVertexStability_le_of_iso {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    H.cliqueVertexStability ≤ G.cliqueVertexStability :=
  le_iInf₂ fun S hlt ↦
    have hcl : enatCliqueNum (H.induce (e '' S)ᶜ) < enatCliqueNum H := by
      rw [← enatCliqueNum_congr (isoInduceCompl e S), ← enatCliqueNum_congr e]; exact hlt
    (iInf₂_le (e '' S) hcl).trans_eq (e.injective.encard_image S)

private lemma indepCliqueVertexStability_le_of_iso {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    H.indepCliqueVertexStability ≤ G.indepCliqueVertexStability :=
  le_iInf₂ fun S hI ↦ le_iInf fun hlt ↦
    have hcl : enatCliqueNum (H.induce (e '' S)ᶜ) < enatCliqueNum H := by
      rw [← enatCliqueNum_congr (isoInduceCompl e S), ← enatCliqueNum_congr e]; exact hlt
    (iInf₂_le_of_le (e '' S) ((isIndepSet_image_iso e).mpr hI) (iInf_le _ hcl)).trans_eq
      (e.injective.encard_image S)

/-- Graph isomorphisms preserve `SimpleGraph.chromaticVertexStability`. -/
theorem Iso.chromaticVertexStability_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.chromaticVertexStability = H.chromaticVertexStability :=
  le_antisymm (chromaticVertexStability_le_of_iso e.symm) (chromaticVertexStability_le_of_iso e)

/-- Graph isomorphisms preserve `SimpleGraph.indepChromaticVertexStability`. -/
theorem Iso.indepChromaticVertexStability_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.indepChromaticVertexStability = H.indepChromaticVertexStability :=
  le_antisymm (indepChromaticVertexStability_le_of_iso e.symm)
    (indepChromaticVertexStability_le_of_iso e)

/-- Graph isomorphisms preserve `SimpleGraph.cliqueVertexStability`. -/
theorem Iso.cliqueVertexStability_eq {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : G.cliqueVertexStability = H.cliqueVertexStability :=
  le_antisymm (cliqueVertexStability_le_of_iso e.symm) (cliqueVertexStability_le_of_iso e)

/-- Graph isomorphisms preserve `SimpleGraph.indepCliqueVertexStability`. -/
theorem Iso.indepCliqueVertexStability_eq {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.indepCliqueVertexStability = H.indepCliqueVertexStability :=
  le_antisymm (indepCliqueVertexStability_le_of_iso e.symm)
    (indepCliqueVertexStability_le_of_iso e)

end IsoTransfer

/-! ### 4. Monotonicity, Finiteness, Color Classes, Vertex-Criticality, and $\omega = \chi$ -/

section BasicInequalities

/-- Chromatic vertex stability never exceeds independent chromatic vertex stability:
$\mathrm{vs}_\chi(G) \le \mathrm{ivs}_\chi(G)$. -/
theorem chromaticVertexStability_le_indepChromaticVertexStability {V : Type*} (G : SimpleGraph V) :
    G.chromaticVertexStability ≤ G.indepChromaticVertexStability :=
  le_iInf₂ fun _ _ ↦ le_iInf fun hlt ↦ G.chromaticVertexStability_le_encard_of_lt hlt

/-- Clique vertex stability never exceeds independent clique vertex stability:
$\mathrm{vs}_\omega(G) \le \mathrm{ivs}_\omega(G)$. -/
theorem cliqueVertexStability_le_indepCliqueVertexStability {V : Type*}
    (G : SimpleGraph V) : G.cliqueVertexStability ≤ G.indepCliqueVertexStability :=
  le_iInf₂ fun S _ ↦ le_iInf fun hlt ↦ iInf₂_le S hlt

/-- Every simple graph satisfies `1 ≤ G.chromaticVertexStability` (deleting `∅` never lowers
`G.chromaticNumber`). -/
theorem one_le_chromaticVertexStability {V : Type*} (G : SimpleGraph V) :
    1 ≤ G.chromaticVertexStability := le_iInf₂ fun S hlt ↦ by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [Set.compl_empty, chromaticNumber_congr (induceUnivIso G)] at hlt
    exact (lt_irrefl _ hlt).elim
  · exact Set.one_le_encard_iff_nonempty.mpr hne

/-- Every simple graph satisfies `1 ≤ G.indepChromaticVertexStability`. -/
theorem one_le_indepChromaticVertexStability {V : Type*} (G : SimpleGraph V) :
    1 ≤ G.indepChromaticVertexStability :=
  G.one_le_chromaticVertexStability.trans
    G.chromaticVertexStability_le_indepChromaticVertexStability

/-- Every simple graph satisfies `1 ≤ G.cliqueVertexStability` (deleting `∅` never lowers the
extended clique number). -/
theorem one_le_cliqueVertexStability {V : Type*} (G : SimpleGraph V) :
    1 ≤ G.cliqueVertexStability := le_iInf₂ fun S hlt ↦ by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · have hlt' : enatCliqueNum (G.induce (∅ : Set V)ᶜ) < enatCliqueNum G := hlt
    rw [Set.compl_empty, enatCliqueNum_congr (induceUnivIso G)] at hlt'
    exact (lt_irrefl _ hlt').elim
  · exact Set.one_le_encard_iff_nonempty.mpr hne

/-- Every simple graph satisfies `1 ≤ G.indepCliqueVertexStability`. -/
theorem one_le_indepCliqueVertexStability {V : Type*} (G : SimpleGraph V) :
    1 ≤ G.indepCliqueVertexStability :=
  G.one_le_cliqueVertexStability.trans G.cliqueVertexStability_le_indepCliqueVertexStability

/-- On an empty vertex type, `G.chromaticVertexStability = ⊤`. -/
@[simp] theorem chromaticVertexStability_of_isEmpty {V : Type*} [IsEmpty V] (G : SimpleGraph V) :
    G.chromaticVertexStability = ⊤ := by
  rw [chromaticVertexStability_def, iInf_eq_top]
  exact fun _ ↦ iInf_eq_top.mpr fun hlt ↦ by simp at hlt

/-- On an empty vertex type, `G.indepChromaticVertexStability = ⊤`. -/
@[simp] theorem indepChromaticVertexStability_of_isEmpty {V : Type*} [IsEmpty V]
    (G : SimpleGraph V) : G.indepChromaticVertexStability = ⊤ :=
  top_unique <| G.chromaticVertexStability_of_isEmpty ▸
    G.chromaticVertexStability_le_indepChromaticVertexStability

/-- On an empty vertex type, `G.cliqueVertexStability = ⊤`. -/
@[simp] theorem cliqueVertexStability_of_isEmpty {V : Type*} [IsEmpty V] (G : SimpleGraph V) :
    G.cliqueVertexStability = ⊤ := by
  rw [cliqueVertexStability_def, iInf_eq_top]
  refine fun S ↦ iInf_eq_top.mpr fun hlt ↦ ?_
  have hlt' : enatCliqueNum (G.induce Sᶜ) < enatCliqueNum G := hlt
  rw [enatCliqueNum_of_isEmpty, enatCliqueNum_of_isEmpty] at hlt'
  exact (lt_irrefl _ hlt').elim

/-- On an empty vertex type, `G.indepCliqueVertexStability = ⊤`. -/
@[simp] theorem indepCliqueVertexStability_of_isEmpty {V : Type*} [IsEmpty V]
    (G : SimpleGraph V) : G.indepCliqueVertexStability = ⊤ :=
  top_unique <| G.cliqueVertexStability_of_isEmpty ▸
    G.cliqueVertexStability_le_indepCliqueVertexStability

end BasicInequalities

section ColorClasses

variable {V : Type*} {G : SimpleGraph V}

/-- When `G.chromaticNumber = k` with `1 ≤ k`, deleting `S : Set V` strictly lowers
`G.chromaticNumber` if and only if `G.induce Sᶜ` is `(k - 1)`-colorable. -/
theorem chromaticNumber_induce_compl_lt_iff_colorable {k : ℕ} (hchi : G.chromaticNumber = k)
    (hk : 1 ≤ k) {S : Set V} :
    (G.induce Sᶜ).chromaticNumber < G.chromaticNumber ↔ (G.induce Sᶜ).Colorable (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [hchi, Nat.cast_add_one, ENat.lt_natCast_add_one_iff, chromaticNumber_le_iff_colorable,
    Nat.add_sub_cancel]

/-- For any integer `1 ≤ k`, a vertex subset `S : Set V` is independent in `G` with `G.induce Sᶜ`
`(k - 1)`-colorable if and only if `S` is a color class of some proper `k`-coloring of `G`. -/
theorem isIndepSet_and_colorable_induce_compl_iff_exists_coloring {k : ℕ} (hk : 1 ≤ k)
    {S : Set V} :
    G.IsIndepSet S ∧ (G.induce Sᶜ).Colorable (k - 1) ↔
      ∃ (C : G.Coloring (Fin k)) (i : Fin k), S = C.colorClass i := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  refine ⟨fun ⟨hI, ⟨C₀⟩⟩ ↦ ?_, fun ⟨C, i, hS⟩ ↦ ?_⟩
  · let C : G.Coloring (Fin (m + 1)) :=
      Coloring.mk (fun v ↦ if hv : v ∈ S then Fin.last m else (C₀ ⟨v, hv⟩).castSucc)
        (fun {x y} hxy ↦ by
          split_ifs with hx hy hy
          · exact (hI hx hy (G.ne_of_adj hxy) hxy).elim
          · exact (Fin.castSucc_lt_last _).ne'
          · exact (Fin.castSucc_lt_last _).ne
          · exact (Fin.castSucc_injective m).ne (C₀.valid hxy))
    refine ⟨C, Fin.last m, Set.ext fun v ↦ ?_⟩
    change v ∈ S ↔ (if hv : v ∈ S then Fin.last m else (C₀ ⟨v, hv⟩).castSucc) = Fin.last m
    split_ifs with hv <;> simp [hv, (Fin.castSucc_lt_last _).ne]
  · subst hS
    refine ⟨C.isIndepSet_colorClass i, ?_⟩
    let D : (G.induce (C.colorClass i)ᶜ).Coloring {j : Fin (m + 1) // j ≠ i} :=
      Coloring.mk (fun v ↦ ⟨C v.val, v.property⟩)
        (fun {x y} hxy hEq ↦ C.valid hxy (congrArg Subtype.val hEq))
    exact D.colorable.mono (by simp)

/-- Optimal color-class characterization: when `G.chromaticNumber = k` with `1 ≤ k`,
`G.indepChromaticVertexStability` equals the infimum of `(C.colorClass i).encard` over all proper
`k`-colorings `C : G.Coloring (Fin k)` and colors `i : Fin k`. -/
theorem indepChromaticVertexStability_eq_iInf_colorClass {k : ℕ} (hchi : G.chromaticNumber = k)
    (hk : 1 ≤ k) :
    G.indepChromaticVertexStability =
      ⨅ (C : G.Coloring (Fin k)) (i : Fin k), (C.colorClass i).encard := by
  refine le_antisymm (le_iInf fun C ↦ le_iInf fun i ↦ ?_)
    (le_iInf₂ fun S hI ↦ le_iInf fun hlt ↦ ?_)
  · obtain ⟨hI, hc⟩ := (isIndepSet_and_colorable_induce_compl_iff_exists_coloring hk
      (G := G) (S := C.colorClass i)).mpr ⟨C, i, rfl⟩
    exact G.indepChromaticVertexStability_le_encard_of_lt hI
      ((chromaticNumber_induce_compl_lt_iff_colorable hchi hk).mpr hc)
  · have hc := (chromaticNumber_induce_compl_lt_iff_colorable hchi hk).mp hlt
    obtain ⟨C, i, rfl⟩ := (isIndepSet_and_colorable_induce_compl_iff_exists_coloring hk).mp ⟨hI, hc⟩
    exact iInf_le_of_le C (iInf_le _ i)

/-- Pigeonhole upper bound on a `Fintype`: if `G.chromaticNumber = k` with `1 ≤ k`, then
`G.indepChromaticVertexStability ≤ Fintype.card V / k`. -/
theorem indepChromaticVertexStability_le_card_div [Fintype V] {k : ℕ}
    (hchi : G.chromaticNumber = k) (hk : 1 ≤ k) :
    G.indepChromaticVertexStability ≤ (Fintype.card V / k : ℕ) := by
  classical
  obtain ⟨C⟩ := chromaticNumber_le_iff_colorable.mp hchi.le
  have hpart : Fintype.card V = ∑ i : Fin k, #(Finset.univ.filter fun v ↦ C v = i) := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := C) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
  obtain ⟨i, _, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun j ↦ #(Finset.univ.filter fun v ↦ C v = j)) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
  have hmul : k * #(Finset.univ.filter fun v ↦ C v = i) ≤ Fintype.card V :=
    calc k * #(Finset.univ.filter fun v ↦ C v = i)
        = ∑ _j : Fin k, #(Finset.univ.filter fun v ↦ C v = i) := by simp
      _ ≤ ∑ j : Fin k, #(Finset.univ.filter fun v ↦ C v = j) :=
          Finset.sum_le_sum fun j hj ↦ hmin j hj
      _ = Fintype.card V := hpart.symm
  have hdiv : #(Finset.univ.filter fun v ↦ C v = i) ≤ Fintype.card V / k :=
    (Nat.le_div_iff_mul_le hk).mpr (by rwa [Nat.mul_comm])
  rw [indepChromaticVertexStability_eq_iInf_colorClass hchi hk]
  refine (iInf_le_of_le C (iInf_le _ i)).trans ?_
  have heq : C.colorClass i = ((Finset.univ.filter fun v ↦ C v = i) : Set V) := by
    ext v; simp [Coloring.colorClass]
  rw [heq, Set.encard_coe_eq_coe_finsetCard]
  exact Nat.cast_le.mpr hdiv

end ColorClasses

section NonemptyCardBounds

variable {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)

/-- On a nonempty `Fintype`, `G.indepChromaticVertexStability ≤ Fintype.card V`. -/
theorem indepChromaticVertexStability_le_card :
    G.indepChromaticVertexStability ≤ Fintype.card V := by
  have hpos : 0 < G.chromaticNumber := G.colorable_of_fintype.chromaticNumber_pos
  have hne_top : G.chromaticNumber ≠ ⊤ :=
    (G.chromaticNumber_le_card.trans_lt (ENat.natCast_lt_top _)).ne
  have hk_eq : G.chromaticNumber = G.chromaticNumber.toNat := (ENat.natCast_toNat hne_top).symm
  exact (indepChromaticVertexStability_le_card_div hk_eq (Nat.cast_pos.mp (hk_eq ▸ hpos))).trans
    (Nat.cast_le.mpr (Nat.div_le_self _ _))

/-- On a nonempty `Fintype`, `G.chromaticVertexStability ≤ Fintype.card V`. -/
theorem chromaticVertexStability_le_card : G.chromaticVertexStability ≤ Fintype.card V :=
  G.chromaticVertexStability_le_indepChromaticVertexStability.trans
    G.indepChromaticVertexStability_le_card

/-- On a nonempty `Fintype`, `G.cliqueVertexStability ≤ Fintype.card V`. -/
theorem cliqueVertexStability_le_card : G.cliqueVertexStability ≤ Fintype.card V := by
  have hlt : (G.induce ((Finset.univ : Finset V) : Set V)ᶜ).cliqueNum < G.cliqueNum := by
    rw [Finset.coe_univ, Set.compl_univ]
    have : IsEmpty (∅ : Set V) := Set.isEmpty_coe_sort.mpr rfl
    rw [cliqueNum_of_isEmpty]
    exact Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite
  simpa using G.cliqueVertexStability_le_card_of_lt hlt

end NonemptyCardBounds

section NonemptyFinite

variable {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V)

/-- On a nonempty finite graph, `G.indepChromaticVertexStability ≠ ⊤`. -/
theorem indepChromaticVertexStability_ne_top : G.indepChromaticVertexStability ≠ ⊤ := by
  have := Fintype.ofFinite V
  exact (G.indepChromaticVertexStability_le_card.trans_lt (ENat.natCast_lt_top _)).ne

/-- On a nonempty finite graph, `G.chromaticVertexStability ≠ ⊤`. -/
theorem chromaticVertexStability_ne_top : G.chromaticVertexStability ≠ ⊤ := by
  have := Fintype.ofFinite V
  exact (G.chromaticVertexStability_le_card.trans_lt (ENat.natCast_lt_top _)).ne

/-- On a nonempty finite graph, `G.cliqueVertexStability ≠ ⊤`. -/
theorem cliqueVertexStability_ne_top : G.cliqueVertexStability ≠ ⊤ := by
  have := Fintype.ofFinite V
  exact (G.cliqueVertexStability_le_card.trans_lt (ENat.natCast_lt_top _)).ne

end NonemptyFinite

section SingletonAndCritical

theorem chromaticVertexStability_eq_one_iff {V : Type*} {G : SimpleGraph V} :
    G.chromaticVertexStability = 1 ↔
      ∃ v : V, (G.induce ({v}ᶜ : Set V)).chromaticNumber < G.chromaticNumber := by
  refine ⟨fun h ↦ ?_, fun ⟨v, hv⟩ ↦ le_antisymm
    ((G.chromaticVertexStability_le_encard_of_lt hv).trans_eq (Set.encard_singleton v))
    G.one_le_chromaticVertexStability⟩
  by_contra! hno
  have h2 : (2 : ℕ∞) ≤ G.chromaticVertexStability := le_iInf₂ fun S hlt ↦ by
    by_contra! hlt2
    rcases Set.encard_le_one_iff_eq.mp (Order.le_of_lt_add_one hlt2) with rfl | ⟨v, rfl⟩
    · rw [Set.compl_empty, chromaticNumber_congr (induceUnivIso G)] at hlt; exact lt_irrefl _ hlt
    · exact lt_irrefl _ (hlt.trans_le (hno v))
  exact absurd (h ▸ h2 : (2 : ℕ∞) ≤ 1) (by decide)

theorem indepChromaticVertexStability_eq_one_iff {V : Type*} {G : SimpleGraph V} :
    G.indepChromaticVertexStability = 1 ↔
      ∃ v : V, (G.induce ({v}ᶜ : Set V)).chromaticNumber < G.chromaticNumber := by
  refine ⟨fun h ↦ chromaticVertexStability_eq_one_iff.mp (le_antisymm
    (h ▸ G.chromaticVertexStability_le_indepChromaticVertexStability)
    G.one_le_chromaticVertexStability), fun ⟨v, hv⟩ ↦ ?_⟩
  have hI : G.IsIndepSet ({v} : Set V) := Set.Subsingleton.pairwise Set.subsingleton_singleton _
  exact le_antisymm
    ((G.indepChromaticVertexStability_le_encard_of_lt hI hv).trans_eq (Set.encard_singleton v))
    G.one_le_indepChromaticVertexStability

/-- Because singletons are independent sets, `G.chromaticVertexStability = 1` is equivalent to
`G.indepChromaticVertexStability = 1`. -/
theorem chromaticVertexStability_eq_one_iff_indepChromaticVertexStability_eq_one {V : Type*}
    {G : SimpleGraph V} : G.chromaticVertexStability = 1 ↔ G.indepChromaticVertexStability = 1 :=
  chromaticVertexStability_eq_one_iff.trans indepChromaticVertexStability_eq_one_iff.symm

theorem cliqueVertexStability_eq_one_iff {V : Type*} [Finite V] {G : SimpleGraph V} :
    G.cliqueVertexStability = 1 ↔
      ∃ v : V, (G.induce ({v}ᶜ : Set V)).cliqueNum < G.cliqueNum := by
  refine ⟨fun h ↦ ?_, fun ⟨v, hv⟩ ↦ le_antisymm
    ((G.cliqueVertexStability_le_encard_of_lt hv).trans_eq (Set.encard_singleton v))
    G.one_le_cliqueVertexStability⟩
  by_contra! hno
  have h2 : (2 : ℕ∞) ≤ G.cliqueVertexStability := by
    rw [cliqueVertexStability_eq_iInf_cliqueNum]
    refine le_iInf₂ fun S hlt ↦ ?_
    by_contra! hlt2
    rcases Set.encard_le_one_iff_eq.mp (Order.le_of_lt_add_one hlt2) with rfl | ⟨v, rfl⟩
    · rw [Set.compl_empty, cliqueNum_congr (induceUnivIso G)] at hlt; exact lt_irrefl _ hlt
    · exact lt_irrefl _ (hlt.trans_le (hno v))
  exact absurd (h ▸ h2 : (2 : ℕ∞) ≤ 1) (by decide)

theorem indepCliqueVertexStability_eq_one_iff {V : Type*} [Finite V] {G : SimpleGraph V} :
    G.indepCliqueVertexStability = 1 ↔
      ∃ v : V, (G.induce ({v}ᶜ : Set V)).cliqueNum < G.cliqueNum := by
  refine ⟨fun h ↦ cliqueVertexStability_eq_one_iff.mp (le_antisymm
    (h ▸ G.cliqueVertexStability_le_indepCliqueVertexStability) G.one_le_cliqueVertexStability),
    fun ⟨v, hv⟩ ↦ ?_⟩
  have hI : G.IsIndepSet ({v} : Set V) := Set.Subsingleton.pairwise Set.subsingleton_singleton _
  exact le_antisymm
    ((G.indepCliqueVertexStability_le_encard_of_lt hI hv).trans_eq (Set.encard_singleton v))
    G.one_le_indepCliqueVertexStability

/-- Because singletons are independent sets, `G.cliqueVertexStability = 1` is equivalent to
`G.indepCliqueVertexStability = 1`. -/
theorem cliqueVertexStability_eq_one_iff_indepCliqueVertexStability_eq_one {V : Type*} [Finite V]
    {G : SimpleGraph V} : G.cliqueVertexStability = 1 ↔ G.indepCliqueVertexStability = 1 :=
  cliqueVertexStability_eq_one_iff.trans indepCliqueVertexStability_eq_one_iff.symm

/-- Every `k`-vertex-critical graph with `1 ≤ k` satisfies `G.chromaticVertexStability = 1`. -/
theorem IsVertexCritical.chromaticVertexStability_eq_one {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hk : 1 ≤ k) (hG : G.IsVertexCritical k) : G.chromaticVertexStability = 1 := by
  have hne : Nonempty V := not_isEmpty_iff.mp fun _ ↦ by
    have : k = 0 :=
      Nat.cast_eq_zero.mp (hG.chromaticNumber_eq.symm.trans chromaticNumber_eq_zero_of_isEmpty)
    omega
  obtain ⟨v⟩ := hne
  exact chromaticVertexStability_eq_one_iff.mpr
    ⟨v, hG.chromaticNumber_eq.symm ▸ hG.chromaticNumber_induce_compl_singleton_lt v⟩

/-- Every `k`-vertex-critical graph with `1 ≤ k` satisfies `G.indepChromaticVertexStability = 1`. -/
theorem IsVertexCritical.indepChromaticVertexStability_eq_one {V : Type*} {G : SimpleGraph V}
    {k : ℕ} (hk : 1 ≤ k) (hG : G.IsVertexCritical k) : G.indepChromaticVertexStability = 1 :=
  chromaticVertexStability_eq_one_iff_indepChromaticVertexStability_eq_one.mp
    (hG.chromaticVertexStability_eq_one hk)

end SingletonAndCritical

section CliqueEqChromatic

/-- When `(G.cliqueNum : ℕ∞) = G.chromaticNumber`, clique vertex stability is at most chromatic
vertex stability: $\mathrm{vs}_\omega(G) \le \mathrm{vs}_\chi(G)$. -/
theorem cliqueVertexStability_le_chromaticVertexStability_of_cliqueNum_eq {V : Type*} [Finite V]
    {G : SimpleGraph V} (h : (G.cliqueNum : ℕ∞) = G.chromaticNumber) :
    G.cliqueVertexStability ≤ G.chromaticVertexStability :=
  le_iInf₂ fun S hlt ↦ G.cliqueVertexStability_le_encard_of_lt <|
    Nat.cast_lt.mp ((G.induce Sᶜ).cliqueNum_le_chromaticNumber.trans_lt (h ▸ hlt))

/-- When `(G.cliqueNum : ℕ∞) = G.chromaticNumber`, independent clique vertex stability is at most
independent chromatic vertex stability: $\mathrm{ivs}_\omega(G) \le \mathrm{ivs}_\chi(G)$. -/
theorem indepCliqueVertexStability_le_indepChromaticVertexStability_of_cliqueNum_eq {V : Type*}
    [Finite V] {G : SimpleGraph V} (h : (G.cliqueNum : ℕ∞) = G.chromaticNumber) :
    G.indepCliqueVertexStability ≤ G.indepChromaticVertexStability :=
  le_iInf₂ fun S hI ↦ le_iInf fun hlt ↦ G.indepCliqueVertexStability_le_encard_of_lt hI <|
    Nat.cast_lt.mp ((G.induce Sᶜ).cliqueNum_le_chromaticNumber.trans_lt (h ▸ hlt))

/-- On a nonempty finite graph satisfying `(G.cliqueNum : ℕ∞) = G.chromaticNumber`, independent
clique vertex stability is finite (`≠ ⊤`). -/
theorem indepCliqueVertexStability_ne_top_of_cliqueNum_eq {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (h : (G.cliqueNum : ℕ∞) = G.chromaticNumber) :
    G.indepCliqueVertexStability ≠ ⊤ := by
  have := Fintype.ofFinite V
  exact ((indepCliqueVertexStability_le_indepChromaticVertexStability_of_cliqueNum_eq h).trans
    G.indepChromaticVertexStability_le_card |>.trans_lt (ENat.natCast_lt_top _)).ne

end CliqueEqChromatic

/-! ### 5. Disjoint Union (`G ⊕g H`) -/

section DisjointUnion

private def isoInduceSum {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (S : Set (V ⊕ W)) :
    (G ⊕g H).induce Sᶜ ≃g (G.induce (Sum.inl ⁻¹' S)ᶜ) ⊕g (H.induce (Sum.inr ⁻¹' S)ᶜ) where
  toFun | ⟨.inl v, hv⟩ => .inl ⟨v, hv⟩ | ⟨.inr w, hw⟩ => .inr ⟨w, hw⟩
  invFun | .inl ⟨v, hv⟩ => ⟨.inl v, hv⟩ | .inr ⟨w, hw⟩ => ⟨.inr w, hw⟩
  left_inv := by rintro ⟨v | w, _⟩ <;> rfl
  right_inv := by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> rfl
  map_rel_iff' {a b} := by rcases a with ⟨_ | _, _⟩ <;> rcases b with ⟨_ | _, _⟩ <;> simp

/-- If `H.chromaticNumber < G.chromaticNumber`, then `(G ⊕g H).chromaticNumber` equals
`G.chromaticNumber`. -/
theorem chromaticNumber_sum_eq_left_of_lt {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : H.chromaticNumber < G.chromaticNumber) : (G ⊕g H).chromaticNumber = G.chromaticNumber := by
  rw [chromaticNumber_sum, max_eq_left h.le]

/-- If `G.chromaticNumber < H.chromaticNumber`, then `(G ⊕g H).chromaticNumber` equals
`H.chromaticNumber`. -/
theorem chromaticNumber_sum_eq_right_of_lt {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : G.chromaticNumber < H.chromaticNumber) : (G ⊕g H).chromaticNumber = H.chromaticNumber := by
  rw [chromaticNumber_sum, max_eq_right h.le]

/-- If `H.chromaticNumber < G.chromaticNumber`, the disjoint union `G ⊕g H` has the same chromatic
vertex stability number as `G`. -/
theorem chromaticVertexStability_sum_eq_left_of_lt {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (h : H.chromaticNumber < G.chromaticNumber) :
    (G ⊕g H).chromaticVertexStability = G.chromaticVertexStability := by
  refine le_antisymm (le_iInf₂ fun S₀ hlt₀ ↦ ?_) (le_iInf₂ fun S hlt ↦ ?_)
  · set S : Set (V ⊕ W) := Sum.inl '' S₀
    have hpreL : Sum.inl ⁻¹' S = S₀ := Set.preimage_image_eq S₀ Sum.inl_injective
    have hpreR : Sum.inr ⁻¹' S = ∅ := by ext w; simp [S]
    have hlt' : ((G ⊕g H).induce Sᶜ).chromaticNumber < (G ⊕g H).chromaticNumber := by
      rw [chromaticNumber_congr (isoInduceSum G H S), chromaticNumber_sum, hpreL, hpreR,
        Set.compl_empty, chromaticNumber_congr (induceUnivIso H),
        chromaticNumber_sum_eq_left_of_lt h]
      exact max_lt hlt₀ h
    exact ((G ⊕g H).chromaticVertexStability_le_encard_of_lt hlt').trans_eq
      (Sum.inl_injective.encard_image S₀)
  · rw [chromaticNumber_congr (isoInduceSum G H S), chromaticNumber_sum,
      chromaticNumber_sum_eq_left_of_lt h, max_lt_iff] at hlt
    exact (G.chromaticVertexStability_le_encard_of_lt hlt.1).trans
      (Sum.inl_injective.encard_image (Sum.inl ⁻¹' S) ▸
        Set.encard_le_encard (Set.image_preimage_subset Sum.inl S))

/-- If `G.chromaticNumber < H.chromaticNumber`, the disjoint union `G ⊕g H` has the same chromatic
vertex stability number as `H`. -/
theorem chromaticVertexStability_sum_eq_right_of_lt {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (h : G.chromaticNumber < H.chromaticNumber) :
    (G ⊕g H).chromaticVertexStability = H.chromaticVertexStability :=
  Iso.sumComm.chromaticVertexStability_eq.trans (chromaticVertexStability_sum_eq_left_of_lt h)

/-- If `H.chromaticNumber < G.chromaticNumber`, the disjoint union `G ⊕g H` has the same
independent chromatic vertex stability number as `G`. -/
theorem indepChromaticVertexStability_sum_eq_left_of_lt {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (h : H.chromaticNumber < G.chromaticNumber) :
    (G ⊕g H).indepChromaticVertexStability = G.indepChromaticVertexStability := by
  refine le_antisymm (le_iInf₂ fun S₀ hI₀ ↦ le_iInf fun hlt₀ ↦ ?_)
    (le_iInf₂ fun S hI ↦ le_iInf fun hlt ↦ ?_)
  · set S : Set (V ⊕ W) := Sum.inl '' S₀
    have hpreL : Sum.inl ⁻¹' S = S₀ := Set.preimage_image_eq S₀ Sum.inl_injective
    have hpreR : Sum.inr ⁻¹' S = ∅ := by ext w; simp [S]
    have hIS : (G ⊕g H).IsIndepSet S := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab hadj
      exact hI₀ ha hb (fun heq ↦ hab (congrArg Sum.inl heq)) (sum_adj_inl.mp hadj)
    have hlt' : ((G ⊕g H).induce Sᶜ).chromaticNumber < (G ⊕g H).chromaticNumber := by
      rw [chromaticNumber_congr (isoInduceSum G H S), chromaticNumber_sum, hpreL, hpreR,
        Set.compl_empty, chromaticNumber_congr (induceUnivIso H),
        chromaticNumber_sum_eq_left_of_lt h]
      exact max_lt hlt₀ h
    exact ((G ⊕g H).indepChromaticVertexStability_le_encard_of_lt hIS hlt').trans_eq
      (Sum.inl_injective.encard_image S₀)
  · rw [chromaticNumber_congr (isoInduceSum G H S), chromaticNumber_sum,
      chromaticNumber_sum_eq_left_of_lt h, max_lt_iff] at hlt
    have hIL : G.IsIndepSet (Sum.inl ⁻¹' S) := fun a ha b hb hab hadj ↦
      hI ha hb (Sum.inl_injective.ne hab) (sum_adj_inl.mpr hadj)
    exact (G.indepChromaticVertexStability_le_encard_of_lt hIL hlt.1).trans
      (Sum.inl_injective.encard_image (Sum.inl ⁻¹' S) ▸
        Set.encard_le_encard (Set.image_preimage_subset Sum.inl S))

/-- If `G.chromaticNumber < H.chromaticNumber`, the disjoint union `G ⊕g H` has the same
independent chromatic vertex stability number as `H`. -/
theorem indepChromaticVertexStability_sum_eq_right_of_lt {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (h : G.chromaticNumber < H.chromaticNumber) :
    (G ⊕g H).indepChromaticVertexStability = H.indepChromaticVertexStability :=
  Iso.sumComm.indepChromaticVertexStability_eq.trans
    (indepChromaticVertexStability_sum_eq_left_of_lt h)

/-- The maximum degree of a disjoint union `G ⊕g H` of finite simple graphs is
`max G.maxDegree H.maxDegree`. -/
theorem maxDegree_sum {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (G ⊕g H).maxDegree = max G.maxDegree H.maxDegree := by
  refine le_antisymm ((G ⊕g H).maxDegree_le_of_forall_degree_le _ ?_) (max_le ?_ ?_)
  · rintro (v | w)
    · rw [degree_sum_inl]; exact (G.degree_le_maxDegree v).trans (le_max_left _ _)
    · rw [degree_sum_inr]; exact (H.degree_le_maxDegree w).trans (le_max_right _ _)
  · cases isEmpty_or_nonempty V
    · simp
    · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
      exact hv ▸ degree_sum_inl (G := G) (H := H) v ▸ (G ⊕g H).degree_le_maxDegree (.inl v)
  · cases isEmpty_or_nonempty W
    · simp
    · obtain ⟨w, hw⟩ := H.exists_maximal_degree_vertex
      exact hw ▸ degree_sum_inr (G := G) (H := H) w ▸ (G ⊕g H).degree_le_maxDegree (.inr w)

end DisjointUnion

/-! ### 6. Concrete Benchmark Witnesses (`⊥`, `⊤`, `cycleGraph 5`, `pathGraph 4`) -/

section Benchmarks

section Bot

variable {V : Type*} [Fintype V] [Nonempty V]

/-- On a nonempty finite edgeless graph `⊥`, `chromaticVertexStability` equals `Fintype.card V`. -/
@[simp] theorem chromaticVertexStability_bot :
    (⊥ : SimpleGraph V).chromaticVertexStability = Fintype.card V := by
  refine le_antisymm (chromaticVertexStability_le_card _)
    (natCast_le_chromaticVertexStability_iff.mpr fun S hlt ↦ ?_)
  by_contra! hcard
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show #S < #(Finset.univ : Finset V) by simpa using hcard)
  have : Nonempty ((S : Set V)ᶜ : Set V) := ⟨⟨v, hv⟩⟩
  rw [induce_bot, chromaticNumber_bot, chromaticNumber_bot] at hlt
  exact lt_irrefl _ hlt

/-- On a nonempty finite edgeless graph `⊥`, `indepChromaticVertexStability` equals
`Fintype.card V`. -/
@[simp] theorem indepChromaticVertexStability_bot :
    (⊥ : SimpleGraph V).indepChromaticVertexStability = Fintype.card V :=
  le_antisymm (indepChromaticVertexStability_le_card _)
    (chromaticVertexStability_bot (V := V) ▸
      chromaticVertexStability_le_indepChromaticVertexStability _)

/-- On a nonempty finite edgeless graph `⊥`, `cliqueVertexStability` equals `Fintype.card V`. -/
@[simp] theorem cliqueVertexStability_bot :
    (⊥ : SimpleGraph V).cliqueVertexStability = Fintype.card V := by
  refine le_antisymm (cliqueVertexStability_le_card _)
    (natCast_le_cliqueVertexStability_iff.mpr fun S hlt ↦ ?_)
  by_contra! hcard
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show #S < #(Finset.univ : Finset V) by simpa using hcard)
  have : Nonempty ((S : Set V)ᶜ : Set V) := ⟨⟨v, hv⟩⟩
  rw [induce_bot, cliqueNum_bot, cliqueNum_bot] at hlt
  exact lt_irrefl _ hlt

/-- On a nonempty finite edgeless graph `⊥`, `indepCliqueVertexStability` equals
`Fintype.card V`. -/
@[simp] theorem indepCliqueVertexStability_bot :
    (⊥ : SimpleGraph V).indepCliqueVertexStability = Fintype.card V := by
  have hbridge : ((⊥ : SimpleGraph V).cliqueNum : ℕ∞) = (⊥ : SimpleGraph V).chromaticNumber := by
    rw [cliqueNum_bot, chromaticNumber_bot, Nat.cast_one]
  exact le_antisymm
    ((indepCliqueVertexStability_le_indepChromaticVertexStability_of_cliqueNum_eq hbridge).trans_eq
      indepChromaticVertexStability_bot)
    (cliqueVertexStability_bot (V := V) ▸ cliqueVertexStability_le_indepCliqueVertexStability _)

end Bot

section Top

variable {V : Type*} [Finite V] [Nonempty V]

/-- On a nonempty finite complete graph `⊤`, `chromaticVertexStability` equals `1`. -/
@[simp] theorem chromaticVertexStability_top :
    (⊤ : SimpleGraph V).chromaticVertexStability = 1 := by
  have := Fintype.ofFinite V
  exact isVertexCritical_top.chromaticVertexStability_eq_one Fintype.card_pos

/-- On a nonempty finite complete graph `⊤`, `indepChromaticVertexStability` equals `1`. -/
@[simp] theorem indepChromaticVertexStability_top :
    (⊤ : SimpleGraph V).indepChromaticVertexStability = 1 := by
  have := Fintype.ofFinite V
  exact isVertexCritical_top.indepChromaticVertexStability_eq_one Fintype.card_pos

/-- On a nonempty finite complete graph `⊤`, `indepCliqueVertexStability` equals `1`. -/
@[simp] theorem indepCliqueVertexStability_top :
    (⊤ : SimpleGraph V).indepCliqueVertexStability = 1 := by
  have := Fintype.ofFinite V
  have hbridge : ((⊤ : SimpleGraph V).cliqueNum : ℕ∞) = (⊤ : SimpleGraph V).chromaticNumber := by
    rw [cliqueNum_top, Nat.card_eq_fintype_card, chromaticNumber_top]
  exact le_antisymm
    ((indepCliqueVertexStability_le_indepChromaticVertexStability_of_cliqueNum_eq hbridge).trans_eq
      indepChromaticVertexStability_top) (one_le_indepCliqueVertexStability _)

/-- On a nonempty finite complete graph `⊤`, `cliqueVertexStability` equals `1`. -/
@[simp] theorem cliqueVertexStability_top : (⊤ : SimpleGraph V).cliqueVertexStability = 1 :=
  le_antisymm ((cliqueVertexStability_le_indepCliqueVertexStability _).trans_eq
    indepCliqueVertexStability_top) (one_le_cliqueVertexStability _)

end Top

section CycleAndPath

/-- The `5`-cycle `C₅` has chromatic vertex stability `1`. -/
theorem chromaticVertexStability_cycleGraph_five :
    (cycleGraph 5).chromaticVertexStability = 1 :=
  isVertexCritical_cycleGraph_five.chromaticVertexStability_eq_one (by decide)

/-- The `5`-cycle `C₅` has independent chromatic vertex stability `1`. -/
theorem indepChromaticVertexStability_cycleGraph_five :
    (cycleGraph 5).indepChromaticVertexStability = 1 :=
  isVertexCritical_cycleGraph_five.indepChromaticVertexStability_eq_one (by decide)

/-- The `5`-cycle `C₅` has clique vertex stability `3` (deleting `{0, 2, 4}` leaves two
non-adjacent vertices `{1, 3}`, whereas every `3`-element remaining set contains an edge). -/
theorem cliqueVertexStability_cycleGraph_five : (cycleGraph 5).cliqueVertexStability = 3 := by
  rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl, cliqueVertexStability_eq_natCast_iff]
  have hhit3 : ∀ K : Finset (Fin 5), (cycleGraph 5).IsNClique 2 K →
      (({0, 2, 4} : Finset (Fin 5)) ∩ K).Nonempty := by decide
  have hno2 : ∀ S : Finset (Fin 5), #S < 3 →
      ∃ K : Finset (Fin 5), (cycleGraph 5).IsNClique 2 K ∧ ¬ (S ∩ K).Nonempty := by decide
  refine ⟨⟨{0, 2, 4}, ?_, by decide⟩, fun S hlt ↦ ?_⟩
  · rw [cliqueNum_induce_compl_lt_iff, cliqueNum_cycleGraph_five]; exact hhit3
  · by_contra! hcard
    rw [cliqueNum_induce_compl_lt_iff, cliqueNum_cycleGraph_five] at hlt
    obtain ⟨K, hK, hdisj⟩ := hno2 S hcard
    exact hdisj (hlt K hK)

/-- The `5`-cycle `C₅` has infinite independent clique vertex stability (`⊤`): no independent set
intersects all five edges of `C₅`. -/
theorem indepCliqueVertexStability_cycleGraph_five :
    (cycleGraph 5).indepCliqueVertexStability = ⊤ := by
  rw [indepCliqueVertexStability_eq_top_iff]
  have hmiss : ∀ S : Finset (Fin 5), (cycleGraph 5).IsIndepSet (S : Set (Fin 5)) →
      ∃ K : Finset (Fin 5), (cycleGraph 5).IsNClique 2 K ∧ ¬ (S ∩ K).Nonempty := by decide
  intro S hI
  by_contra! hlt
  rw [cliqueNum_induce_compl_lt_iff, cliqueNum_cycleGraph_five] at hlt
  obtain ⟨K, hK, hdisj⟩ := hmiss S hI
  exact hdisj (hlt K hK)

private lemma cliqueNum_pathGraph_four : (pathGraph 4).cliqueNum = 2 := by
  have hch : (pathGraph 4).chromaticNumber = 2 := chromaticNumber_pathGraph 4 (by decide)
  have hle : (pathGraph 4).cliqueNum ≤ 2 := by
    exact_mod_cast (hch ▸ (pathGraph 4).cliqueNum_le_chromaticNumber :
      ((pathGraph 4).cliqueNum : ℕ∞) ≤ 2)
  have h2 : (pathGraph 4).IsClique (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) := by decide
  have hge : 2 ≤ (pathGraph 4).cliqueNum := by simpa using h2.card_le_cliqueNum
  omega

/-- The `4`-vertex path `P₄` has independent chromatic vertex stability `2` (attained by
`{0, 2}`). -/
theorem indepChromaticVertexStability_pathGraph_four :
    (pathGraph 4).indepChromaticVertexStability = 2 := by
  have hch : (pathGraph 4).chromaticNumber = 2 := chromaticNumber_pathGraph 4 (by decide)
  have hle : (pathGraph 4).indepChromaticVertexStability ≤ (2 : ℕ) := by
    simpa using indepChromaticVertexStability_le_card_div hch (by decide)
  have hnot1 : (pathGraph 4).indepChromaticVertexStability ≠ 1 := by
    rw [ne_eq, indepChromaticVertexStability_eq_one_iff]
    rintro ⟨v, hv⟩
    rw [chromaticNumber_induce_compl_lt_iff_colorable hch (by decide), colorable_one_iff] at hv
    have hedge : ∀ u : Fin 4, ∃ a b : ({u}ᶜ : Set (Fin 4)),
        ((pathGraph 4).induce ({u}ᶜ : Set (Fin 4))).Adj a b := by decide
    obtain ⟨a, b, hab⟩ := hedge v
    rw [hv] at hab; exact hab
  have hge1 := one_le_indepChromaticVertexStability (pathGraph 4)
  have hm := ENat.natCast_toNat (indepChromaticVertexStability_ne_top (pathGraph 4))
  set m := (pathGraph 4).indepChromaticVertexStability.toNat
  rw [← hm] at hle hge1 hnot1 ⊢
  have hm_le : m ≤ 2 := Nat.cast_le.mp hle
  have hm_ge : 1 ≤ m := by exact_mod_cast hge1
  have hm_ne : m ≠ 1 := fun h1 ↦ hnot1 (by simp [h1])
  simp [show m = 2 by omega]

/-- The `4`-vertex path `P₄` has clique vertex stability `2`. -/
theorem cliqueVertexStability_pathGraph_four : (pathGraph 4).cliqueVertexStability = 2 := by
  have hbridge : ((pathGraph 4).cliqueNum : ℕ∞) = (pathGraph 4).chromaticNumber := by
    rw [cliqueNum_pathGraph_four, chromaticNumber_pathGraph 4 (by decide)]; rfl
  refine le_antisymm (((cliqueVertexStability_le_indepCliqueVertexStability _).trans
    (indepCliqueVertexStability_le_indepChromaticVertexStability_of_cliqueNum_eq
      hbridge)).trans_eq indepChromaticVertexStability_pathGraph_four) ?_
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, natCast_le_cliqueVertexStability_iff]
  have hno1 : ∀ S : Finset (Fin 4), #S < 2 →
      ∃ K : Finset (Fin 4), (pathGraph 4).IsNClique 2 K ∧ ¬ (S ∩ K).Nonempty := by decide
  intro S hlt
  by_contra! hcard
  rw [cliqueNum_induce_compl_lt_iff, cliqueNum_pathGraph_four] at hlt
  obtain ⟨K, hK, hdisj⟩ := hno1 S hcard
  exact hdisj (hlt K hK)

/-- The `4`-vertex path `P₄` has chromatic vertex stability `2`. -/
theorem chromaticVertexStability_pathGraph_four :
    (pathGraph 4).chromaticVertexStability = 2 := by
  have hbridge : ((pathGraph 4).cliqueNum : ℕ∞) = (pathGraph 4).chromaticNumber := by
    rw [cliqueNum_pathGraph_four, chromaticNumber_pathGraph 4 (by decide)]; rfl
  exact le_antisymm ((chromaticVertexStability_le_indepChromaticVertexStability _).trans_eq
    indepChromaticVertexStability_pathGraph_four)
    (cliqueVertexStability_pathGraph_four ▸
      cliqueVertexStability_le_chromaticVertexStability_of_cliqueNum_eq hbridge)

/-- The `4`-vertex path `P₄` has independent clique vertex stability `2`. -/
theorem indepCliqueVertexStability_pathGraph_four :
    (pathGraph 4).indepCliqueVertexStability = 2 := by
  have hbridge : ((pathGraph 4).cliqueNum : ℕ∞) = (pathGraph 4).chromaticNumber := by
    rw [cliqueNum_pathGraph_four, chromaticNumber_pathGraph 4 (by decide)]; rfl
  exact le_antisymm
    ((indepCliqueVertexStability_le_indepChromaticVertexStability_of_cliqueNum_eq hbridge).trans_eq
      indepChromaticVertexStability_pathGraph_four)
    (cliqueVertexStability_pathGraph_four ▸ cliqueVertexStability_le_indepCliqueVertexStability _)

end CycleAndPath

end Benchmarks

end SimpleGraph
