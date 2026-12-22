module

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Finset.Sort

/-!
# Set-Family Kneser Graphs, Cyclic Stability, and Schrijver Graphs

This module defines set-family Kneser graphs (`SimpleGraph.kneserFamilyGraph`), linear and cyclic
stability on `Fin n` (`Finset.IsLinearlyStable`, `Finset.IsCyclicallyStable`), Schrijver graphs
(`SimpleGraph.schrijverGraph`), and subset-relative cyclic stability
(`Finset.cyclicallyStableSubsets`) over an arbitrary linear order, together with functorial
embeddings, boundary identifications, and concrete non-vacuity and separation witnesses.

## Main declarations

- **Set-family Kneser graphs**: `SimpleGraph.kneserFamilyGraph`,
  `SimpleGraph.kneserFamilyGraph_def`, `SimpleGraph.kneserFamilyGraph_adj`,
  `SimpleGraph.kneserFamilyGraph_adj_iff_disjoint`, `SimpleGraph.kneserFamilyGraphMono`,
  `SimpleGraph.kneserFamilyGraphIsoOfEquiv`, `SimpleGraph.kneserFamilyGraphSizedIsoKneserGraph`,
  `SimpleGraph.kneserFamilyGraphPowersetCardIsoKneserGraph`.
- **Linear and cyclic stability**: `Finset.IsLinearlyStable`, `Finset.isLinearlyStable_def`,
  `Finset.isLinearlyStable_iff`, `Finset.linearlyStableFinsets`, `Finset.mem_linearlyStableFinsets`,
  `Finset.IsCyclicallyStable`, `Finset.isCyclicallyStable_def`,
  `Finset.IsCyclicallyStable.isLinearlyStable`,
  `Finset.isCyclicallyStable_iff_isLinearlyStable_and_not_endpoints`,
  `Finset.cyclicallyStableFinsets`, `Finset.mem_cyclicallyStableFinsets`,
  `Finset.cyclicallyStableFinsets_subset_linearlyStableFinsets`,
  `Finset.cyclicallyStableFinsets_zero`, `Finset.cyclicallyStableFinsets_eq_empty_of_lt_two_mul`.
- **Schrijver graphs**: `SimpleGraph.schrijverGraph`, `SimpleGraph.schrijverGraph_def`,
  `SimpleGraph.schrijverGraph_adj`, `SimpleGraph.schrijverGraph_adj_iff_disjoint`,
  `SimpleGraph.schrijverGraphEmbeddingKneser`, `SimpleGraph.schrijverGraph_zero`,
  `SimpleGraph.schrijverGraphOneIsoTop`, `SimpleGraph.schrijverGraph_eq_bot_of_lt_two_mul`,
  `SimpleGraph.schrijverGraphTwoMulIsoTop`, `SimpleGraph.schrijverGraphFiveTwoIsoCycleFive`.
- **Subset-relative cyclic stability**: `Finset.cyclicallyStableSubsets`,
  `Finset.cyclicallyStableSubsets_def`, `Finset.card_cyclicallyStableSubsets`,
  `Finset.cyclicallyStableSubsetsEquiv`, `Finset.subset_of_mem_cyclicallyStableSubsets`,
  `Finset.card_eq_of_mem_cyclicallyStableSubsets`, `Finset.cyclicallyStableSubsets_univ`,
  `Finset.mem_cyclicallyStableSubsets_iff`, `Finset.cyclicallyStableSubsets_mono`,
  `SimpleGraph.subsetSchrijverGraph`, `SimpleGraph.subsetSchrijverGraphIso`,
  `SimpleGraph.subsetSchrijverGraphMono`.

## References

* Ishay Haviv, *A Fixed-Parameter Algorithm for the Kneser Problem*, arXiv:2204.06761 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Set-Family Kneser Graphs -/

section KneserFamilyGraph

variable {V W : Type*}

/-- The **set-family Kneser graph** `K(ℱ)` on a family `ℱ : Set (Finset V)`: two members
`A, B : ℱ` are adjacent iff `A ≠ B` and `Disjoint A.1 B.1` (requiring `A ≠ B` ensures looplessness
when `∅ ∈ ℱ`). Requires no `[DecidableEq V]`. -/
def kneserFamilyGraph {V : Type*} (ℱ : Set (Finset V)) : SimpleGraph ℱ where
  Adj A B := A ≠ B ∧ Disjoint A.val B.val
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `SimpleGraph.kneserFamilyGraph` adjacency. -/
theorem kneserFamilyGraph_def (ℱ : Set (Finset V)) :
    (kneserFamilyGraph ℱ).Adj = fun A B ↦ A ≠ B ∧ Disjoint A.val B.val := rfl

@[simp, grind =]
theorem kneserFamilyGraph_adj (ℱ : Set (Finset V)) (A B : ℱ) :
    (kneserFamilyGraph ℱ).Adj A B ↔ A ≠ B ∧ Disjoint A.val B.val := Iff.rfl

/-- When `A` is nonempty, adjacency in `kneserFamilyGraph ℱ` reduces to disjointness. -/
theorem kneserFamilyGraph_adj_iff_disjoint {ℱ : Set (Finset V)} {A B : ℱ} (hA : A.val.Nonempty) :
    (kneserFamilyGraph ℱ).Adj A B ↔ Disjoint A.val B.val := by
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ ?_, h⟩⟩
  subst heq
  rw [Disjoint.eq_bot_of_self h] at hA
  exact Finset.not_nonempty_empty hA

/-- Decidable adjacency for `SimpleGraph.kneserFamilyGraph` when `[DecidableEq V]`. -/
instance instDecidableRelKneserFamilyGraphAdj [DecidableEq V] (ℱ : Set (Finset V)) :
    DecidableRel (kneserFamilyGraph ℱ).Adj :=
  fun A B ↦ inferInstanceAs (Decidable (A ≠ B ∧ Disjoint A.val B.val))

/-- Inclusion `ℱ ⊆ 𝒢` induces a subgraph embedding `kneserFamilyGraph ℱ ↪g kneserFamilyGraph 𝒢`. -/
def kneserFamilyGraphMono {ℱ 𝒢 : Set (Finset V)} (h : ℱ ⊆ 𝒢) :
    kneserFamilyGraph ℱ ↪g kneserFamilyGraph 𝒢 where
  toFun A := ⟨A.val, h A.property⟩
  inj' _ _ heq := Subtype.ext (Subtype.mk.inj heq)
  map_rel_iff' {A B} := by
    change (⟨A.val, h A.property⟩ : 𝒢) ≠ ⟨B.val, h B.property⟩ ∧ Disjoint A.val B.val ↔
        A ≠ B ∧ Disjoint A.val B.val
    simp [Subtype.ext_iff]

@[simp, grind =]
theorem kneserFamilyGraphMono_apply_val {ℱ 𝒢 : Set (Finset V)} (h : ℱ ⊆ 𝒢) (A : ℱ) :
    (kneserFamilyGraphMono h A).val = A.val := rfl

/-- `kneserFamilyGraphMono` on the identity inclusion `ℱ ⊆ ℱ` is the identity embedding. -/
theorem kneserFamilyGraphMono_id (ℱ : Set (Finset V)) :
    kneserFamilyGraphMono (Set.Subset.refl ℱ) = Embedding.refl :=
  RelEmbedding.ext fun _ ↦ rfl

/-- `kneserFamilyGraphMono` respects composition of family inclusions. -/
theorem kneserFamilyGraphMono_comp {ℱ 𝒢 ℋ : Set (Finset V)} (h₁ : ℱ ⊆ 𝒢) (h₂ : 𝒢 ⊆ ℋ) :
    kneserFamilyGraphMono (h₁.trans h₂) =
      (kneserFamilyGraphMono h₂).comp (kneserFamilyGraphMono h₁) :=
  RelEmbedding.ext fun _ ↦ rfl

/-- A bijection `e : V ≃ W` identifying `ℱ` with `𝒢` via `Finset.map` induces a graph
isomorphism `kneserFamilyGraph ℱ ≃g kneserFamilyGraph 𝒢`. -/
def kneserFamilyGraphIsoOfEquiv {ℱ : Set (Finset V)} {𝒢 : Set (Finset W)} (e : V ≃ W)
    (he : ∀ s : Finset V, s ∈ ℱ ↔ s.map e.toEmbedding ∈ 𝒢) :
    kneserFamilyGraph ℱ ≃g kneserFamilyGraph 𝒢 where
  toFun A := ⟨A.val.map e.toEmbedding, (he A.val).mp A.property⟩
  invFun B := ⟨B.val.map e.symm.toEmbedding, (he _).mpr <| by simp [Finset.map_map]⟩
  left_inv A := Subtype.ext <| by ext x; simp
  right_inv B := Subtype.ext <| by ext y; simp
  map_rel_iff' {A B} := by
    change (⟨A.val.map e.toEmbedding, _⟩ : 𝒢) ≠ ⟨B.val.map e.toEmbedding, _⟩ ∧
        Disjoint (A.val.map e.toEmbedding) (B.val.map e.toEmbedding) ↔ A ≠ B ∧ Disjoint A.val B.val
    simp [Subtype.ext_iff, Finset.map_inj]

@[simp, grind =]
theorem kneserFamilyGraphIsoOfEquiv_apply_val {ℱ : Set (Finset V)} {𝒢 : Set (Finset W)}
    (e : V ≃ W) (he : ∀ s : Finset V, s ∈ ℱ ↔ s.map e.toEmbedding ∈ 𝒢) (A : ℱ) :
    (kneserFamilyGraphIsoOfEquiv e he A).val = A.val.map e.toEmbedding := rfl

@[simp, grind =]
theorem kneserFamilyGraphIsoOfEquiv_symm_apply_val {ℱ : Set (Finset V)} {𝒢 : Set (Finset W)}
    (e : V ≃ W) (he : ∀ s : Finset V, s ∈ ℱ ↔ s.map e.toEmbedding ∈ 𝒢) (B : 𝒢) :
    ((kneserFamilyGraphIsoOfEquiv e he).symm B).val = B.val.map e.symm.toEmbedding := rfl

/-- Canonical isomorphism between `kneserFamilyGraph {A : Finset V | A.card = k}` and
`kneserGraph V k`. -/
def kneserFamilyGraphSizedIsoKneserGraph (V : Type*) (k : ℕ) :
    kneserFamilyGraph {A : Finset V | A.card = k} ≃g kneserGraph V k where
  toFun A := ⟨A.val, A.property⟩
  invFun A := ⟨A.val, A.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {A B} := by
    change (⟨A.val, A.property⟩ : {A : Finset V // A.card = k}) ≠ ⟨B.val, B.property⟩ ∧
        Disjoint A.val B.val ↔
      A ≠ B ∧ Disjoint A.val B.val
    simp [Subtype.ext_iff]

@[simp, grind =]
theorem kneserFamilyGraphSizedIsoKneserGraph_apply_val (V : Type*) (k : ℕ)
    (A : {A : Finset V | A.card = k}) :
    (kneserFamilyGraphSizedIsoKneserGraph V k A).val = A.val := rfl

@[simp, grind =]
theorem kneserFamilyGraphSizedIsoKneserGraph_symm_apply_val (V : Type*) (k : ℕ)
    (A : {A : Finset V // A.card = k}) :
    ((kneserFamilyGraphSizedIsoKneserGraph V k).symm A).val = A.val := rfl

/-- The **set-family Kneser graph** on a finite family `ℱ : Finset (Finset V)`. -/
def kneserFinsetFamilyGraph {V : Type*} (ℱ : Finset (Finset V)) : SimpleGraph ℱ :=
  kneserFamilyGraph {A : Finset V | A ∈ ℱ}

/-- Definitional unfolding of `SimpleGraph.kneserFinsetFamilyGraph`. -/
theorem kneserFinsetFamilyGraph_def {V : Type*} (ℱ : Finset (Finset V)) :
    kneserFinsetFamilyGraph ℱ = kneserFamilyGraph {A : Finset V | A ∈ ℱ} := rfl

@[simp, grind =]
theorem kneserFinsetFamilyGraph_adj {V : Type*} (ℱ : Finset (Finset V)) (A B : ℱ) :
    (kneserFinsetFamilyGraph ℱ).Adj A B ↔ A ≠ B ∧ Disjoint A.val B.val := Iff.rfl

/-- Decidable adjacency for `SimpleGraph.kneserFinsetFamilyGraph` when `[DecidableEq V]`. -/
instance instDecidableRelKneserFinsetFamilyGraphAdj [DecidableEq V] (ℱ : Finset (Finset V)) :
    DecidableRel (kneserFinsetFamilyGraph ℱ).Adj :=
  inferInstanceAs (DecidableRel (kneserFamilyGraph {A : Finset V | A ∈ ℱ}).Adj)

/-- Inclusion `ℱ ⊆ 𝒢` induces a subgraph embedding
`kneserFinsetFamilyGraph ℱ ↪g kneserFinsetFamilyGraph 𝒢`. -/
def kneserFinsetFamilyGraphMono {ℱ 𝒢 : Finset (Finset V)} (h : ℱ ⊆ 𝒢) :
    kneserFinsetFamilyGraph ℱ ↪g kneserFinsetFamilyGraph 𝒢 :=
  kneserFamilyGraphMono fun _ hA ↦ Set.mem_ofPred.mpr (h hA)

@[simp, grind =]
theorem kneserFinsetFamilyGraphMono_apply_val {ℱ 𝒢 : Finset (Finset V)}
    (h : ℱ ⊆ 𝒢) (A : ℱ) :
    (kneserFinsetFamilyGraphMono h A).val = A.val := rfl

/-- Canonical isomorphism between `kneserFinsetFamilyGraph (Finset.univ.powersetCard k)` and
`kneserGraph V k` for finite `V`. -/
def kneserFamilyGraphPowersetCardIsoKneserGraph (V : Type*) [Fintype V] (k : ℕ) :
    kneserFinsetFamilyGraph ((Finset.univ : Finset V).powersetCard k) ≃g kneserGraph V k where
  toFun A := ⟨A.val, (Finset.mem_powersetCard.mp A.property).2⟩
  invFun A := ⟨A.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, A.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {A B} := by
    change (⟨A.val, _⟩ : {s : Finset V // s.card = k}) ≠ ⟨B.val, _⟩ ∧ Disjoint A.val B.val ↔
      A ≠ B ∧ Disjoint A.val B.val
    refine ⟨fun ⟨hne, hdisj⟩ ↦ ⟨fun h ↦ hne ?_, hdisj⟩,
      fun ⟨hne, hdisj⟩ ↦ ⟨fun h ↦ hne ?_, hdisj⟩⟩
    · exact Subtype.ext (Subtype.mk.inj h)
    · exact Subtype.ext (Subtype.mk.inj h)

@[simp, grind =]
theorem kneserFamilyGraphPowersetCardIsoKneserGraph_apply_val (V : Type*) [Fintype V] (k : ℕ)
    (A : (Finset.univ : Finset V).powersetCard k) :
    (kneserFamilyGraphPowersetCardIsoKneserGraph V k A).val = A.val := rfl

@[simp, grind =]
theorem kneserFamilyGraphPowersetCardIsoKneserGraph_symm_apply_val (V : Type*) [Fintype V] (k : ℕ)
    (A : {A : Finset V // A.card = k}) :
    ((kneserFamilyGraphPowersetCardIsoKneserGraph V k).symm A).val = A.val := rfl

end KneserFamilyGraph

end SimpleGraph

/-! ### 2. Linear and Cyclic Stability on `Fin n` -/

namespace Finset

section Stability

/-- A subset `A : Finset (Fin n)` is **linearly stable** if it is an independent set of
`SimpleGraph.pathGraph n`, i.e., it contains no consecutive pair `{i, i + 1}`. -/
def IsLinearlyStable {n : ℕ} (A : Finset (Fin n)) : Prop :=
  (SimpleGraph.pathGraph n).IsIndepSet (A : Set (Fin n))

/-- Definitional unfolding of `Finset.IsLinearlyStable`. -/
theorem isLinearlyStable_def {n : ℕ} (A : Finset (Fin n)) :
    A.IsLinearlyStable = (SimpleGraph.pathGraph n).IsIndepSet (A : Set (Fin n)) := rfl

/-- Characterization of linear stability: `A` contains no consecutive pair `⟨i, _⟩, ⟨i + 1, _⟩`. -/
@[grind =]
theorem isLinearlyStable_iff {n : ℕ} {A : Finset (Fin n)} :
    A.IsLinearlyStable ↔
      ∀ i : ℕ, (hi : i + 1 < n) → ¬ (⟨i, by omega⟩ ∈ A ∧ ⟨i + 1, hi⟩ ∈ A) := by
  refine ⟨fun hA i hi ⟨hi0, hi1⟩ ↦ ?_, fun h u hu v hv huv hadj ↦ ?_⟩
  · exact hA hi0 hi1 (by simp [Fin.ext_iff]) (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl))
  · rw [SimpleGraph.pathGraph_adj] at hadj
    rcases hadj with hlt | hgt
    · exact h u.val (hlt ▸ v.isLt) ⟨by simpa using hu, by simpa [Fin.ext_iff, hlt] using hv⟩
    · exact h v.val (hgt ▸ u.isLt) ⟨by simpa using hv, by simpa [Fin.ext_iff, hgt] using hu⟩

/-- Decidability of `Finset.IsLinearlyStable`. -/
instance instDecidablePredIsLinearlyStable {n : ℕ} : DecidablePred (IsLinearlyStable (n := n)) :=
  fun A ↦ inferInstanceAs (Decidable ((SimpleGraph.pathGraph n).IsIndepSet (A : Set (Fin n))))

@[simp]
theorem isLinearlyStable_empty (n : ℕ) : (∅ : Finset (Fin n)).IsLinearlyStable := by
  simp [IsLinearlyStable]

@[simp]
theorem isLinearlyStable_singleton {n : ℕ} (a : Fin n) :
    ({a} : Finset (Fin n)).IsLinearlyStable := by
  simp [IsLinearlyStable]

/-- Linear stability is downward closed under subset inclusion. -/
theorem IsLinearlyStable.subset {n : ℕ} {A B : Finset (Fin n)} (hAB : A ⊆ B)
    (hB : B.IsLinearlyStable) : A.IsLinearlyStable :=
  fun _ hu _ hv huv hadj ↦ hB (hAB hu) (hAB hv) huv hadj

/-- The finset of all linearly stable `k`-subsets of `Fin n`. -/
def linearlyStableFinsets (n k : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ.powersetCard k).filter IsLinearlyStable

/-- Definitional unfolding of `Finset.linearlyStableFinsets`. -/
theorem linearlyStableFinsets_def (n k : ℕ) :
    linearlyStableFinsets n k = (Finset.univ.powersetCard k).filter IsLinearlyStable := rfl

@[simp, grind =]
theorem mem_linearlyStableFinsets {n k : ℕ} {A : Finset (Fin n)} :
    A ∈ linearlyStableFinsets n k ↔ A.card = k ∧ A.IsLinearlyStable := by
  simp [linearlyStableFinsets]

/-- A subset `A : Finset (Fin n)` is **cyclically stable** if it is an independent set of
`SimpleGraph.cycleGraph n`. -/
def IsCyclicallyStable {n : ℕ} (A : Finset (Fin n)) : Prop :=
  (SimpleGraph.cycleGraph n).IsIndepSet (A : Set (Fin n))

/-- Definitional unfolding of `Finset.IsCyclicallyStable`. -/
theorem isCyclicallyStable_def {n : ℕ} (A : Finset (Fin n)) :
    A.IsCyclicallyStable = (SimpleGraph.cycleGraph n).IsIndepSet (A : Set (Fin n)) := rfl

/-- Decidability of `Finset.IsCyclicallyStable`. -/
instance instDecidablePredIsCyclicallyStable {n : ℕ} :
    DecidablePred (IsCyclicallyStable (n := n)) :=
  fun A ↦ inferInstanceAs (Decidable ((SimpleGraph.cycleGraph n).IsIndepSet (A : Set (Fin n))))

@[simp]
theorem isCyclicallyStable_empty (n : ℕ) : (∅ : Finset (Fin n)).IsCyclicallyStable := by
  simp [IsCyclicallyStable]

@[simp]
theorem isCyclicallyStable_singleton {n : ℕ} (a : Fin n) :
    ({a} : Finset (Fin n)).IsCyclicallyStable := by
  simp [IsCyclicallyStable]

/-- For `n ≤ 1`, every subset of `Fin n` is cyclically stable. -/
theorem isCyclicallyStable_of_le_one {n : ℕ} (hn : n ≤ 1) (A : Finset (Fin n)) :
    A.IsCyclicallyStable := by
  intro u _ v _ huv _
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · exact u.elim0
  · exact huv (Subsingleton.elim u v)

/-- Cyclic stability is downward closed under subset inclusion. -/
theorem IsCyclicallyStable.subset {n : ℕ} {A B : Finset (Fin n)} (hAB : A ⊆ B)
    (hB : B.IsCyclicallyStable) : A.IsCyclicallyStable :=
  fun _ hu _ hv huv hadj ↦ hB (hAB hu) (hAB hv) huv hadj

/-- Every cyclically stable subset of `Fin n` is linearly stable (for all `n`). -/
theorem IsCyclicallyStable.isLinearlyStable {n : ℕ} {A : Finset (Fin n)}
    (hA : A.IsCyclicallyStable) : A.IsLinearlyStable :=
  fun _ hu _ hv huv hadj ↦ hA hu hv huv (SimpleGraph.pathGraph_le_cycleGraph hadj)

private lemma cycleGraph_adj_iff_path_or_endpoints {n : ℕ} (hn : 2 ≤ n) (u v : Fin n) :
    (SimpleGraph.cycleGraph n).Adj u v ↔
      (SimpleGraph.pathGraph n).Adj u v ∨
        (u.val = 0 ∧ v.val = n - 1) ∨ (v.val = 0 ∧ u.val = n - 1) := by
  rw [SimpleGraph.cycleGraph_adj', SimpleGraph.pathGraph_adj]
  have hsub (a b : Fin n) : (a - b).val = 1 ↔ a.val = b.val + 1 ∨ (a.val = 0 ∧ b.val = n - 1) := by
    by_cases hba : b ≤ a
    · rw [Fin.coe_sub_iff_le.mpr hba]; omega
    · have hab : a < b := lt_of_not_ge hba
      rw [Fin.coe_sub_iff_lt.mpr hab]; omega
  rw [hsub u v, hsub v u]
  tauto

/-- For `2 ≤ n`, a subset of `Fin n` is cyclically stable iff it is linearly stable and does not
contain both endpoints `0` and `n - 1`. -/
theorem isCyclicallyStable_iff_isLinearlyStable_and_not_endpoints {n : ℕ} (hn : 2 ≤ n)
    (A : Finset (Fin n)) :
    A.IsCyclicallyStable ↔
      A.IsLinearlyStable ∧ ¬ (⟨0, by omega⟩ ∈ A ∧ ⟨n - 1, by omega⟩ ∈ A) := by
  refine ⟨fun hA ↦ ⟨hA.isLinearlyStable, fun ⟨h0, hlast⟩ ↦ ?_⟩,
    fun ⟨hlin, hend⟩ u hu v hv huv hadj ↦ ?_⟩
  · have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    have hadj : (SimpleGraph.cycleGraph n).Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩ :=
      (cycleGraph_adj_iff_path_or_endpoints hn _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    exact hA h0 hlast hne hadj
  · rcases (cycleGraph_adj_iff_path_or_endpoints hn u v).mp hadj with
        hp | ⟨hu0, hvlast⟩ | ⟨hv0, hulast⟩
    · exact hlin hu hv huv hp
    · exact hend ⟨(Fin.ext hu0 : u = ⟨0, by omega⟩) ▸ hu,
        (Fin.ext hvlast : v = ⟨n - 1, by omega⟩) ▸ hv⟩
    · exact hend ⟨(Fin.ext hv0 : v = ⟨0, by omega⟩) ▸ hv,
        (Fin.ext hulast : u = ⟨n - 1, by omega⟩) ▸ hu⟩

/-- The finset of all cyclically stable `k`-subsets of `Fin n`. -/
def cyclicallyStableFinsets (n k : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ.powersetCard k).filter IsCyclicallyStable

/-- Definitional unfolding of `Finset.cyclicallyStableFinsets`. -/
theorem cyclicallyStableFinsets_def (n k : ℕ) :
    cyclicallyStableFinsets n k = (Finset.univ.powersetCard k).filter IsCyclicallyStable := rfl

@[simp, grind =]
theorem mem_cyclicallyStableFinsets {n k : ℕ} {A : Finset (Fin n)} :
    A ∈ cyclicallyStableFinsets n k ↔ A.card = k ∧ A.IsCyclicallyStable := by
  simp [cyclicallyStableFinsets]

/-- Every cyclically stable `k`-subset is linearly stable. -/
theorem cyclicallyStableFinsets_subset_linearlyStableFinsets (n k : ℕ) :
    cyclicallyStableFinsets n k ⊆ linearlyStableFinsets n k := by
  intro A hA
  rw [mem_cyclicallyStableFinsets] at hA
  exact mem_linearlyStableFinsets.mpr ⟨hA.1, hA.2.isLinearlyStable⟩

@[simp]
theorem cyclicallyStableFinsets_zero (n : ℕ) : cyclicallyStableFinsets n 0 = {∅} := by
  ext A
  simp only [mem_cyclicallyStableFinsets, card_eq_zero, mem_singleton]
  exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, h ▸ isCyclicallyStable_empty n⟩⟩

/-- For `2 ≤ n` and `n < 2 * k`, there are no cyclically stable `k`-subsets of `Fin n`. -/
theorem cyclicallyStableFinsets_eq_empty_of_lt_two_mul {n k : ℕ} (hn : 2 ≤ n) (h : n < 2 * k) :
    cyclicallyStableFinsets n k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro A hA
  rw [mem_cyclicallyStableFinsets] at hA
  have : NeZero n := ⟨by omega⟩
  let f : Fin n → Fin n := fun x ↦ x + 1
  have hf : Function.Injective f := fun a b hab ↦ add_right_cancel hab
  have hdisj : Disjoint A (A.image f) := by
    rw [Finset.disjoint_left]
    intro y hyA hyim
    obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hyim
    have hadj : (SimpleGraph.cycleGraph n).Adj x (x + 1) := by
      rw [SimpleGraph.cycleGraph_adj']
      right
      rw [add_sub_cancel_left]
      simp only [Fin.coe_ofNat_eq_mod]
      exact Nat.mod_eq_of_lt (by omega)
    exact hA.2 hxA hyA ((SimpleGraph.cycleGraph n).ne_of_adj hadj) hadj
  have hcard : (A ∪ A.image f).card = 2 * k := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective A hf, hA.1, two_mul]
  have hle : (A ∪ A.image f).card ≤ n := by
    simpa [Finset.card_univ, Fintype.card_fin] using (A ∪ A.image f).card_le_univ
  omega

end Stability

end Finset

/-! ### 3. Schrijver Graphs and Concrete Realizations -/

namespace SimpleGraph

section SchrijverGraph

/-- The **Schrijver graph** `S(n, k)` on `Finset.cyclicallyStableFinsets n k`: distinct
cyclically stable `k`-subsets of `Fin n` are adjacent iff they are disjoint. -/
def schrijverGraph (n k : ℕ) : SimpleGraph (Finset.cyclicallyStableFinsets n k) :=
  kneserFamilyGraph {A : Finset (Fin n) | A ∈ Finset.cyclicallyStableFinsets n k}

/-- Definitional unfolding of `SimpleGraph.schrijverGraph`. -/
theorem schrijverGraph_def (n k : ℕ) :
    schrijverGraph n k =
      kneserFamilyGraph {A : Finset (Fin n) | A ∈ Finset.cyclicallyStableFinsets n k} := rfl

@[simp, grind =]
theorem schrijverGraph_adj (n k : ℕ) (A B : Finset.cyclicallyStableFinsets n k) :
    (schrijverGraph n k).Adj A B ↔ A ≠ B ∧ Disjoint A.val B.val := Iff.rfl

/-- For `1 ≤ k`, adjacency in `schrijverGraph n k` is simply disjointness. -/
theorem schrijverGraph_adj_iff_disjoint {n k : ℕ} (hk : 1 ≤ k)
    (A B : Finset.cyclicallyStableFinsets n k) :
    (schrijverGraph n k).Adj A B ↔ Disjoint A.val B.val := by
  have hcard : A.val.card = k := (Finset.mem_cyclicallyStableFinsets.mp A.property).1
  exact kneserFamilyGraph_adj_iff_disjoint (Finset.card_pos.mp (by omega))

/-- Decidable adjacency for `SimpleGraph.schrijverGraph`. -/
instance instDecidableRelSchrijverGraphAdj (n k : ℕ) :
    DecidableRel (schrijverGraph n k).Adj :=
  inferInstanceAs (DecidableRel
    (kneserFamilyGraph {A : Finset (Fin n) | A ∈ Finset.cyclicallyStableFinsets n k}).Adj)

/-- Canonical induced-subgraph embedding `schrijverGraph n k ↪g kneserGraph (Fin n) k`. -/
def schrijverGraphEmbeddingKneser (n k : ℕ) :
    schrijverGraph n k ↪g kneserGraph (Fin n) k :=
  (kneserFamilyGraphPowersetCardIsoKneserGraph (Fin n) k).toEmbedding.comp
    (kneserFinsetFamilyGraphMono (Finset.filter_subset _ _))

@[simp, grind =]
theorem schrijverGraphEmbeddingKneser_apply_val (n k : ℕ)
    (A : Finset.cyclicallyStableFinsets n k) :
    (schrijverGraphEmbeddingKneser n k A).val = A.val := rfl

/-- The Schrijver graph `S(n, 0)` is edgeless (`{∅}` is a subsingleton). -/
@[simp, grind =]
theorem schrijverGraph_zero (n : ℕ) : schrijverGraph n 0 = ⊥ := by
  ext A B
  simp only [schrijverGraph_adj, bot_adj, iff_false, not_and]
  intro hne _
  have hA := (Finset.mem_cyclicallyStableFinsets.mp A.property).1
  have hB := (Finset.mem_cyclicallyStableFinsets.mp B.property).1
  exact hne (Subtype.ext ((Finset.card_eq_zero.mp hA).trans (Finset.card_eq_zero.mp hB).symm))

/-- Canonical graph isomorphism `schrijverGraph n 1 ≃g (⊤ : SimpleGraph (Fin n))`. -/
noncomputable def schrijverGraphOneIsoTop (n : ℕ) :
    schrijverGraph n 1 ≃g (⊤ : SimpleGraph (Fin n)) where
  toFun A := (Finset.card_eq_one.mp (Finset.mem_cyclicallyStableFinsets.mp A.property).1).choose
  invFun i := ⟨{i}, Finset.mem_cyclicallyStableFinsets.mpr
    ⟨Finset.card_singleton i, Finset.isCyclicallyStable_singleton i⟩⟩
  left_inv A := Subtype.ext
    (Finset.card_eq_one.mp (Finset.mem_cyclicallyStableFinsets.mp A.property).1).choose_spec.symm
  right_inv i := Finset.singleton_injective
    (Finset.card_eq_one.mp (Finset.card_singleton i)).choose_spec.symm
  map_rel_iff' {A B} := by
    let cA := (Finset.card_eq_one.mp (Finset.mem_cyclicallyStableFinsets.mp A.property).1).choose
    let cB := (Finset.card_eq_one.mp (Finset.mem_cyclicallyStableFinsets.mp B.property).1).choose
    have hA : A.val = {cA} :=
      (Finset.card_eq_one.mp (Finset.mem_cyclicallyStableFinsets.mp A.property).1).choose_spec
    have hB : B.val = {cB} :=
      (Finset.card_eq_one.mp (Finset.mem_cyclicallyStableFinsets.mp B.property).1).choose_spec
    change cA ≠ cB ↔ A ≠ B ∧ Disjoint A.val B.val
    refine ⟨fun hne ↦ ⟨fun heq ↦ hne (by subst heq; rfl),
      by rw [hA, hB]; exact Finset.disjoint_singleton.mpr hne⟩, fun ⟨_, hdisj⟩ heq ↦ ?_⟩
    rw [hA, hB, heq] at hdisj
    exact Finset.disjoint_singleton.mp hdisj rfl

@[simp]
theorem schrijverGraphOneIsoTop_symm_apply_val (n : ℕ) (i : Fin n) :
    ((schrijverGraphOneIsoTop n).symm i).val = {i} := rfl

@[simp]
theorem schrijverGraphOneIsoTop_apply_singleton (n : ℕ) (i : Fin n) :
    schrijverGraphOneIsoTop n ⟨{i}, Finset.mem_cyclicallyStableFinsets.mpr
      ⟨Finset.card_singleton i, Finset.isCyclicallyStable_singleton i⟩⟩ = i :=
  (schrijverGraphOneIsoTop n).apply_symm_apply i

/-- Whenever `n < 2 * k`, `schrijverGraph n k = ⊥` (valid for all `n`, including `n ≤ 1`). -/
theorem schrijverGraph_eq_bot_of_lt_two_mul {n k : ℕ} (h : n < 2 * k) :
    schrijverGraph n k = ⊥ := by
  ext A B
  simp only [schrijverGraph_adj, bot_adj, iff_false, not_and]
  intro _ hdisj
  have hA := (Finset.mem_cyclicallyStableFinsets.mp A.property).1
  have hB := (Finset.mem_cyclicallyStableFinsets.mp B.property).1
  have hcard : (A.val ∪ B.val).card = 2 * k := by
    rw [Finset.card_union_of_disjoint hdisj, hA, hB, two_mul]
  have hle : (A.val ∪ B.val).card ≤ n := by
    simpa [Finset.card_univ, Fintype.card_fin] using (A.val ∪ B.val).card_le_univ
  omega

private lemma card_filter_mod_two_eq {k r : ℕ} (hr : r ≤ 1) :
    (Finset.univ.filter (fun x : Fin (2 * k) ↦ x.val % 2 = r)).card = k := by
  let emb : Fin k ↪ Fin (2 * k) :=
    ⟨fun j ↦ ⟨2 * j.val + r, by omega⟩, fun a b heq ↦ Fin.ext (by simp at heq; omega)⟩
  have heq : Finset.univ.filter (fun x : Fin (2 * k) ↦ x.val % 2 = r) = Finset.univ.map emb := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.ext_iff]
    refine ⟨fun hmod ↦ ⟨⟨x.val / 2, by omega⟩, ?_⟩, fun ⟨j, hj⟩ ↦ ?_⟩
    · change 2 * (x.val / 2) + r = x.val; omega
    · change 2 * j.val + r = x.val at hj; omega
  rw [heq, Finset.card_map, Finset.card_fin]

private lemma isCyclicallyStable_filter_mod_two {k r : ℕ} (hk : 1 ≤ k) (_hr : r ≤ 1) :
    (Finset.univ.filter (fun x : Fin (2 * k) ↦ x.val % 2 = r)).IsCyclicallyStable := by
  rw [Finset.isCyclicallyStable_iff_isLinearlyStable_and_not_endpoints (by omega)]
  refine ⟨Finset.isLinearlyStable_iff.mpr fun i hi ⟨h0, h1⟩ ↦ ?_, fun ⟨h0, hlast⟩ ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h0 hlast
    omega

/-- For `1 ≤ k`, the cyclically stable `k`-subsets of `Fin (2 * k)` are precisely the two
alternating parity classes `{0, 2, ..., 2k - 2}` and `{1, 3, ..., 2k - 1}`. -/
theorem mem_cyclicallyStableFinsets_two_mul_iff {k : ℕ} (hk : 1 ≤ k)
    {A : Finset (Fin (2 * k))} :
    A ∈ Finset.cyclicallyStableFinsets (2 * k) k ↔
      A = Finset.univ.filter (fun x : Fin (2 * k) ↦ x.val % 2 = 0) ∨
        A = Finset.univ.filter (fun x : Fin (2 * k) ↦ x.val % 2 = 1) := by
  constructor
  · intro hA
    rw [Finset.mem_cyclicallyStableFinsets] at hA
    have : NeZero (2 * k) := ⟨by omega⟩
    let f : Fin (2 * k) → Fin (2 * k) := fun x ↦ x + 1
    have hf : Function.Injective f := fun a b hab ↦ add_right_cancel hab
    have hadj (x : Fin (2 * k)) : (cycleGraph (2 * k)).Adj x (x + 1) := by
      rw [cycleGraph_adj']
      right
      rw [add_sub_cancel_left]
      simp only [Fin.coe_ofNat_eq_mod]
      exact Nat.mod_eq_of_lt (by omega)
    have hne (x : Fin (2 * k)) : x ≠ x + 1 := (cycleGraph (2 * k)).ne_of_adj (hadj x)
    have hdisj : Disjoint A (A.image f) := by
      rw [Finset.disjoint_left]
      intro y hyA hyim
      obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hyim
      exact hA.2 hxA hyA (hne x) (hadj x)
    have huniv : A ∪ A.image f = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective A hf, hA.1]
      simp [two_mul]
    have hstep : ∀ x : Fin (2 * k), x + 1 ∈ A ↔ x ∉ A := by
      intro x
      refine ⟨fun hx1 hx ↦ hA.2 hx hx1 (hne x) (hadj x), fun hx ↦ ?_⟩
      have hx1u : x + 1 ∈ A ∪ A.image f := huniv ▸ Finset.mem_univ (x + 1)
      rcases Finset.mem_union.mp hx1u with hx1 | hx1im
      · exact hx1
      · obtain ⟨y, hyA, hy⟩ := Finset.mem_image.mp hx1im
        exact absurd ((add_right_cancel hy.symm) ▸ hyA) hx
    have hmod : ∀ m : ℕ, (hm : m < 2 * k) →
        (⟨m, hm⟩ ∈ A ↔ if m % 2 = 0 then (0 : Fin (2 * k)) ∈ A else (0 : Fin (2 * k)) ∉ A) := by
      intro m
      induction m with
      | zero => intro hm; simp
      | succ m ih =>
        intro hm
        have hm' : m < 2 * k := by omega
        have hsucc : (⟨m + 1, hm⟩ : Fin (2 * k)) = ⟨m, hm'⟩ + 1 := by
          ext; simp [Fin.val_add, Nat.mod_eq_of_lt hm]
        rw [hsucc, hstep ⟨m, hm'⟩, ih hm']
        rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
        · have : (m + 1) % 2 = 1 := by omega
          simp [hm0, this]
        · have : (m + 1) % 2 = 0 := by omega
          simp [hm1, this]
    by_cases h0 : (0 : Fin (2 * k)) ∈ A
    · left
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← Fin.eta x x.isLt, hmod x.val x.isLt]
      rcases Nat.mod_two_eq_zero_or_one x.val with hx0 | hx1
      · simp [hx0, h0]
      · simp [hx1, h0]
    · right
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← Fin.eta x x.isLt, hmod x.val x.isLt]
      rcases Nat.mod_two_eq_zero_or_one x.val with hx0 | hx1
      · simp [hx0, h0]
      · simp [hx1, h0]
  · rintro (rfl | rfl) <;> exact Finset.mem_cyclicallyStableFinsets.mpr
      ⟨card_filter_mod_two_eq (by omega), isCyclicallyStable_filter_mod_two hk (by omega)⟩

/-- For `1 ≤ k`, `schrijverGraph (2 * k) k ≃g (⊤ : SimpleGraph (Fin 2))` via the two alternating
parity subsets `{0, 2, ..., 2k - 2}` and `{1, 3, ..., 2k - 1}`. -/
def schrijverGraphTwoMulIsoTop {k : ℕ} (hk : 1 ≤ k) :
    schrijverGraph (2 * k) k ≃g (⊤ : SimpleGraph (Fin 2)) where
  toFun A := if (⟨0, by omega⟩ : Fin (2 * k)) ∈ A.val then 0 else 1
  invFun
    | 0 => ⟨Finset.univ.filter (fun x : Fin (2 * k) ↦ x.val % 2 = 0),
        (mem_cyclicallyStableFinsets_two_mul_iff hk).mpr (Or.inl rfl)⟩
    | 1 => ⟨Finset.univ.filter (fun x : Fin (2 * k) ↦ x.val % 2 = 1),
        (mem_cyclicallyStableFinsets_two_mul_iff hk).mpr (Or.inr rfl)⟩
  left_inv A := by
    rcases (mem_cyclicallyStableFinsets_two_mul_iff hk).mp A.property with hA | hA
    · simp [Subtype.ext_iff, hA]
    · simp [Subtype.ext_iff, hA]
  right_inv i := by
    fin_cases i <;> simp
  map_rel_iff' {A B} := by
    let E := Finset.univ.filter (fun x : Fin (2 * k) ↦ x.val % 2 = 0)
    let O := Finset.univ.filter (fun x : Fin (2 * k) ↦ x.val % 2 = 1)
    have hdisj : Disjoint E O := by
      rw [Finset.disjoint_left]
      intro x h0 h1
      simp only [E, O, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
      omega
    have hne : E ≠ O := by
      intro heq
      have hmem : (⟨0, by omega⟩ : Fin (2 * k)) ∈ O := by
        rw [← heq]; simp [E]
      simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      omega
    rcases (mem_cyclicallyStableFinsets_two_mul_iff hk).mp A.property with hA | hA <;>
      rcases (mem_cyclicallyStableFinsets_two_mul_iff hk).mp B.property with hB | hB
    · change (if (⟨0, by omega⟩ : Fin (2 * k)) ∈ A.val then (0 : Fin 2) else 1) ≠
        (if (⟨0, by omega⟩ : Fin (2 * k)) ∈ B.val then 0 else 1) ↔ A ≠ B ∧ Disjoint A.val B.val
      simp [hA, hB, Subtype.ext_iff]
    · have h0A : (⟨0, by omega⟩ : Fin (2 * k)) ∈ A.val := by simp [hA]
      have h0B : (⟨0, by omega⟩ : Fin (2 * k)) ∉ B.val := by simp [hB]
      simpa [hA, hB, Subtype.ext_iff, h0A, h0B] using ⟨hne, hdisj⟩
    · have h0A : (⟨0, by omega⟩ : Fin (2 * k)) ∉ A.val := by simp [hA]
      have h0B : (⟨0, by omega⟩ : Fin (2 * k)) ∈ B.val := by simp [hB]
      simpa [hA, hB, Subtype.ext_iff, h0A, h0B] using ⟨hne.symm, hdisj.symm⟩
    · change (if (⟨0, by omega⟩ : Fin (2 * k)) ∈ A.val then (0 : Fin 2) else 1) ≠
        (if (⟨0, by omega⟩ : Fin (2 * k)) ∈ B.val then 0 else 1) ↔ A ≠ B ∧ Disjoint A.val B.val
      simp [hA, hB, Subtype.ext_iff]

/-- The cyclically stable `2`-subsets of `Fin 5` are precisely the pairs `{i, i + 2}`. -/
theorem mem_cyclicallyStableFinsets_five_two_iff {A : Finset (Fin 5)} :
    A ∈ Finset.cyclicallyStableFinsets 5 2 ↔ ∃ i : Fin 5, A = {i, i + 2} := by
  revert A; decide

/-- Canonical graph isomorphism `schrijverGraph 5 2 ≃g cycleGraph 5`. -/
def schrijverGraphFiveTwoIsoCycleFive : schrijverGraph 5 2 ≃g cycleGraph 5 where
  toFun A :=
    if (0 : Fin 5) ∈ A.val ∧ (2 : Fin 5) ∈ A.val then 0
    else if (1 : Fin 5) ∈ A.val ∧ (3 : Fin 5) ∈ A.val then 1
    else if (2 : Fin 5) ∈ A.val ∧ (4 : Fin 5) ∈ A.val then 2
    else if (3 : Fin 5) ∈ A.val ∧ (0 : Fin 5) ∈ A.val then 3
    else 4
  invFun i := ⟨{i, i + 2}, mem_cyclicallyStableFinsets_five_two_iff.mpr ⟨i, rfl⟩⟩
  left_inv A := by
    obtain ⟨i, hi⟩ := mem_cyclicallyStableFinsets_five_two_iff.mp A.property
    have hA : A = ⟨{i, i + 2}, mem_cyclicallyStableFinsets_five_two_iff.mpr ⟨i, rfl⟩⟩ :=
      Subtype.ext hi
    subst hA
    fin_cases i <;> decide
  right_inv i := by
    fin_cases i <;> decide
  map_rel_iff' {A B} := by
    obtain ⟨i, hi⟩ := mem_cyclicallyStableFinsets_five_two_iff.mp A.property
    obtain ⟨j, hj⟩ := mem_cyclicallyStableFinsets_five_two_iff.mp B.property
    have hA : A = ⟨{i, i + 2}, mem_cyclicallyStableFinsets_five_two_iff.mpr ⟨i, rfl⟩⟩ :=
      Subtype.ext hi
    have hB : B = ⟨{j, j + 2}, mem_cyclicallyStableFinsets_five_two_iff.mpr ⟨j, rfl⟩⟩ :=
      Subtype.ext hj
    subst hA hB
    rw [schrijverGraph_adj_iff_disjoint (by omega)]
    fin_cases i <;> fin_cases j <;> decide

@[simp]
theorem schrijverGraphFiveTwoIsoCycleFive_symm_apply_val (i : Fin 5) :
    ((schrijverGraphFiveTwoIsoCycleFive).symm i).val = {i, i + 2} := rfl

end SchrijverGraph

/-! ### 4. Concrete Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Non-vacuity and separation witnesses on `Fin 4`: `{0, 2}` is cyclically (and linearly)
stable, `{0, 3}` is linearly stable but not cyclically stable, and `{0, 1}` is not linearly
stable. -/
theorem exists_linearly_and_cyclically_stable_witnesses :
    (∃ A : Finset (Fin 4), A.IsCyclicallyStable ∧ A.card = 2) ∧
      (∃ B : Finset (Fin 4), B.IsLinearlyStable ∧ ¬ B.IsCyclicallyStable) ∧
      (∃ C : Finset (Fin 4), ¬ C.IsLinearlyStable) :=
  ⟨⟨{0, 2}, by decide, by decide⟩,
   ⟨{0, 3}, by decide, by decide⟩,
   ⟨{0, 1}, by decide⟩⟩

end Witnesses

end SimpleGraph

/-! ### 5. Subset-Relative Cyclic Stability and Induced Subset Schrijver Graphs -/

namespace Finset

section SubsetRelative

variable {α : Type*} [LinearOrder α]

/-- The finset of `k`-subsets of `X` that are cyclically stable relative to the linear order
enumeration `X.orderEmbOfFin rfl : Fin X.card ↪o α`. -/
def cyclicallyStableSubsets (X : Finset α) (k : ℕ) : Finset (Finset α) :=
  (cyclicallyStableFinsets X.card k).map
    ⟨fun B ↦ B.map (X.orderEmbOfFin rfl).toEmbedding,
      fun _ _ h ↦ Finset.map_injective _ h⟩

/-- Definitional unfolding of `Finset.cyclicallyStableSubsets`. -/
theorem cyclicallyStableSubsets_def (X : Finset α) (k : ℕ) :
    cyclicallyStableSubsets X k =
      (cyclicallyStableFinsets X.card k).map
        ⟨fun B ↦ B.map (X.orderEmbOfFin rfl).toEmbedding,
          fun _ _ h ↦ Finset.map_injective _ h⟩ := rfl

@[simp]
theorem card_cyclicallyStableSubsets (X : Finset α) (k : ℕ) :
    (cyclicallyStableSubsets X k).card = (cyclicallyStableFinsets X.card k).card := by
  simp [cyclicallyStableSubsets]

/-- Canonical bijection between `cyclicallyStableSubsets X k` and
`cyclicallyStableFinsets X.card k`. -/
noncomputable def cyclicallyStableSubsetsEquiv (X : Finset α) (k : ℕ) :
    cyclicallyStableSubsets X k ≃ cyclicallyStableFinsets X.card k where
  toFun A :=
    ⟨A.val.preimage (X.orderEmbOfFin rfl).toEmbedding (X.orderEmbOfFin rfl).injective.injOn, by
      obtain ⟨B, hB, hAB⟩ := Finset.mem_map.mp A.property
      change B.map (X.orderEmbOfFin rfl).toEmbedding = A.val at hAB
      rwa [← hAB, Finset.preimage_map]⟩
  invFun B :=
    ⟨B.val.map (X.orderEmbOfFin rfl).toEmbedding, Finset.mem_map.mpr ⟨B.val, B.property, rfl⟩⟩
  left_inv A := by
    obtain ⟨B, _, hAB⟩ := Finset.mem_map.mp A.property
    change B.map (X.orderEmbOfFin rfl).toEmbedding = A.val at hAB
    exact Subtype.ext (by ext x; simp [← hAB])
  right_inv B := Subtype.ext (by ext i; simp)

@[simp]
theorem cyclicallyStableSubsetsEquiv_symm_apply_val (X : Finset α) (k : ℕ)
    (B : cyclicallyStableFinsets X.card k) :
    ((cyclicallyStableSubsetsEquiv X k).symm B).val =
      B.val.map (X.orderEmbOfFin rfl).toEmbedding := rfl

@[simp]
theorem cyclicallyStableSubsetsEquiv_apply_val (X : Finset α) (k : ℕ)
    (A : cyclicallyStableSubsets X k) :
    (cyclicallyStableSubsetsEquiv X k A).val =
      A.val.preimage (X.orderEmbOfFin rfl).toEmbedding (X.orderEmbOfFin rfl).injective.injOn := rfl

/-- Every member of `cyclicallyStableSubsets X k` is a subset of `X`. -/
theorem subset_of_mem_cyclicallyStableSubsets {X A : Finset α} {k : ℕ}
    (hA : A ∈ cyclicallyStableSubsets X k) : A ⊆ X := by
  obtain ⟨B, _, hAB⟩ := Finset.mem_map.mp hA
  change B.map (X.orderEmbOfFin rfl).toEmbedding = A at hAB
  rw [← hAB]
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
  exact Finset.orderEmbOfFin_mem X rfl i

/-- Every member of `cyclicallyStableSubsets X k` has cardinality `k`. -/
theorem card_eq_of_mem_cyclicallyStableSubsets {X A : Finset α} {k : ℕ}
    (hA : A ∈ cyclicallyStableSubsets X k) : A.card = k := by
  obtain ⟨B, hB, hAB⟩ := Finset.mem_map.mp hA
  change B.map (X.orderEmbOfFin rfl).toEmbedding = A at hAB
  rw [Finset.mem_cyclicallyStableFinsets] at hB
  rw [← hAB, Finset.card_map, hB.1]

/-- Order-separation characterization of `Finset.cyclicallyStableSubsets`: `A` lies in
`cyclicallyStableSubsets X k` iff `A ⊆ X`, `A.card = k`, and every pair `x < y` in `A` is
separated by an element of `X` strictly between `x` and `y` and an element of `X` outside
`[x, y]`. -/
theorem mem_cyclicallyStableSubsets_iff {X A : Finset α} {k : ℕ} :
    A ∈ cyclicallyStableSubsets X k ↔
      A ⊆ X ∧ A.card = k ∧
        ∀ x ∈ A, ∀ y ∈ A, x < y →
          (∃ z ∈ X, x < z ∧ z < y) ∧ (∃ z ∈ X, z < x ∨ y < z) := by
  let e : Fin X.card ↪o α := X.orderEmbOfFin rfl
  constructor
  · intro hA
    refine ⟨subset_of_mem_cyclicallyStableSubsets hA, card_eq_of_mem_cyclicallyStableSubsets hA, ?_⟩
    obtain ⟨B, hB, hAB⟩ := Finset.mem_map.mp hA
    change B.map e.toEmbedding = A at hAB
    rw [mem_cyclicallyStableFinsets] at hB
    intro x hx y hy hxy
    rw [← hAB] at hx hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
    have hij : i < j := e.lt_iff_lt.mp hxy
    have hn2 : 2 ≤ X.card := by omega
    obtain ⟨hlin, hend⟩ :=
      (isCyclicallyStable_iff_isLinearlyStable_and_not_endpoints hn2 B).mp hB.2
    have hnot : i.val + 1 ≠ j.val := fun heq ↦
      isLinearlyStable_iff.mp hlin i.val (by omega)
        ⟨hi, (Fin.ext heq : (⟨i.val + 1, by omega⟩ : Fin X.card) = j) ▸ hj⟩
    refine ⟨⟨e ⟨i.val + 1, by omega⟩, Finset.orderEmbOfFin_mem X rfl _,
      e.lt_iff_lt.mpr (by simp [Fin.lt_def]), e.lt_iff_lt.mpr (by simp [Fin.lt_def]; omega)⟩, ?_⟩
    by_cases hi0 : i.val = 0
    · have hjlast : j.val < X.card - 1 := by
        by_contra hge
        have hjeq : j.val = X.card - 1 := by omega
        exact hend ⟨(Fin.ext hi0 : i = ⟨0, by omega⟩) ▸ hi,
          (Fin.ext hjeq : j = ⟨X.card - 1, by omega⟩) ▸ hj⟩
      exact ⟨e ⟨X.card - 1, by omega⟩, Finset.orderEmbOfFin_mem X rfl _,
        Or.inr (e.lt_iff_lt.mpr (by simp [Fin.lt_def, hjlast]))⟩
    · exact ⟨e ⟨0, by omega⟩, Finset.orderEmbOfFin_mem X rfl _,
        Or.inl (e.lt_iff_lt.mpr (by simp [Fin.lt_def]; omega))⟩
  · rintro ⟨hAX, hcard, hsep⟩
    let B : Finset (Fin X.card) := A.preimage e.toEmbedding e.injective.injOn
    have hrange : ∀ x ∈ A, x ∈ Set.range e := fun x hx ↦ by
      have hxX : x ∈ X := hAX hx
      simpa [e, Finset.range_orderEmbOfFin] using hxX
    have hAB : B.map e.toEmbedding = A := by
      ext x
      simp only [B, Finset.mem_map, Finset.mem_preimage, RelEmbedding.coe_toEmbedding]
      refine ⟨fun ⟨i, hi, hix⟩ ↦ hix ▸ hi, fun hx ↦ ?_⟩
      obtain ⟨i, hi⟩ := hrange x hx
      exact ⟨i, hi.symm ▸ hx, hi⟩
    have hBcard : B.card = k := by
      rw [← hcard, ← hAB, Finset.card_map]
    have hBstab : B.IsCyclicallyStable := by
      by_cases hn2 : 2 ≤ X.card
      · rw [isCyclicallyStable_iff_isLinearlyStable_and_not_endpoints hn2]
        refine ⟨isLinearlyStable_iff.mpr fun i hi ⟨hi0, hi1⟩ ↦ ?_, fun ⟨h0, hlast⟩ ↦ ?_⟩
        · have hxA : e ⟨i, by omega⟩ ∈ A := by
            rw [← hAB]; exact Finset.mem_map.mpr ⟨_, hi0, rfl⟩
          have hyA : e ⟨i + 1, hi⟩ ∈ A := by
            rw [← hAB]; exact Finset.mem_map.mpr ⟨_, hi1, rfl⟩
          have hxy : e ⟨i, by omega⟩ < e ⟨i + 1, hi⟩ := e.lt_iff_lt.mpr (by simp [Fin.lt_def])
          obtain ⟨⟨z, hzX, hxz, hzy⟩, _⟩ := hsep _ hxA _ hyA hxy
          have hzrange : z ∈ Set.range e := by simpa [e, Finset.range_orderEmbOfFin] using hzX
          obtain ⟨r, rfl⟩ := hzrange
          have h1 : i < r.val := e.lt_iff_lt.mp hxz
          have h2 : r.val < i + 1 := e.lt_iff_lt.mp hzy
          omega
        · have hxA : e ⟨0, by omega⟩ ∈ A := by
            rw [← hAB]; exact Finset.mem_map.mpr ⟨_, h0, rfl⟩
          have hyA : e ⟨X.card - 1, by omega⟩ ∈ A := by
            rw [← hAB]; exact Finset.mem_map.mpr ⟨_, hlast, rfl⟩
          have hxy : e ⟨0, by omega⟩ < e ⟨X.card - 1, by omega⟩ :=
            e.lt_iff_lt.mpr (by simp [Fin.lt_def]; omega)
          obtain ⟨_, ⟨z, hzX, hzout⟩⟩ := hsep _ hxA _ hyA hxy
          have hzrange : z ∈ Set.range e := by simpa [e, Finset.range_orderEmbOfFin] using hzX
          obtain ⟨r, rfl⟩ := hzrange
          rcases hzout with hzx | hyz
          · have hlt := e.lt_iff_lt.mp hzx
            simp only [Fin.lt_def] at hlt
            omega
          · have hlt := e.lt_iff_lt.mp hyz
            simp only [Fin.lt_def] at hlt
            omega
      · exact isCyclicallyStable_of_le_one (by omega) B
    exact Finset.mem_map.mpr ⟨B, mem_cyclicallyStableFinsets.mpr ⟨hBcard, hBstab⟩, hAB⟩

/-- Subset-relative cyclic stability is monotone in the ambient finite set `X`. -/
theorem cyclicallyStableSubsets_mono {X Y : Finset α} (hXY : X ⊆ Y) (k : ℕ) :
    cyclicallyStableSubsets X k ⊆ cyclicallyStableSubsets Y k := by
  intro A hA
  rw [mem_cyclicallyStableSubsets_iff] at hA ⊢
  refine ⟨hA.1.trans hXY, hA.2.1, fun x hx y hy hxy ↦ ?_⟩
  obtain ⟨⟨z₁, hz₁, hxz, hzy⟩, ⟨z₂, hz₂, hzout⟩⟩ := hA.2.2 x hx y hy hxy
  exact ⟨⟨z₁, hXY hz₁, hxz, hzy⟩, ⟨z₂, hXY hz₂, hzout⟩⟩

@[simp]
theorem cyclicallyStableSubsets_univ (n k : ℕ) :
    cyclicallyStableSubsets (Finset.univ : Finset (Fin n)) k = cyclicallyStableFinsets n k := by
  ext A
  rw [mem_cyclicallyStableSubsets_iff, mem_cyclicallyStableFinsets]
  simp only [Finset.subset_univ, true_and]
  refine and_congr_right fun _ ↦ ?_
  by_cases hn2 : 2 ≤ n
  · rw [isCyclicallyStable_iff_isLinearlyStable_and_not_endpoints hn2]
    constructor
    · intro hsep
      refine ⟨isLinearlyStable_iff.mpr fun i hi ⟨h0, h1⟩ ↦ ?_, fun ⟨h0, hlast⟩ ↦ ?_⟩
      · obtain ⟨⟨z, _, hz1, hz2⟩, _⟩ :=
          hsep _ h0 _ h1 (by simp [Fin.lt_def])
        have h1' : i < z.val := hz1
        have h2' : z.val < i + 1 := hz2
        omega
      · obtain ⟨_, ⟨z, _, hz⟩⟩ :=
          hsep _ h0 _ hlast (by simp [Fin.lt_def]; omega)
        rcases hz with hlt | hgt
        · have hlt' : z.val < 0 := hlt
          omega
        · have hgt' : n - 1 < z.val := hgt
          omega
    · rintro ⟨hlin, hend⟩ x hx y hy hxy
      have hxlt : x.val < y.val := hxy
      have hnot : x.val + 1 ≠ y.val := fun heq ↦
        isLinearlyStable_iff.mp hlin x.val (by omega)
          ⟨by simpa using hx, by simpa [Fin.ext_iff, heq] using hy⟩
      refine ⟨⟨⟨x.val + 1, by omega⟩, Finset.mem_univ _, by simp [Fin.lt_def],
        by simp [Fin.lt_def]; omega⟩, ?_⟩
      by_cases hx0 : x.val = 0
      · have hylast : y.val < n - 1 := by
          by_contra hge
          have hyeq : y.val = n - 1 := by omega
          exact hend ⟨(Fin.ext hx0 : x = ⟨0, by omega⟩) ▸ hx,
            (Fin.ext hyeq : y = ⟨n - 1, by omega⟩) ▸ hy⟩
        exact ⟨⟨n - 1, by omega⟩, Finset.mem_univ _, Or.inr (by simp [Fin.lt_def, hylast])⟩
      · exact ⟨⟨0, by omega⟩, Finset.mem_univ _, Or.inl (by simp [Fin.lt_def]; omega)⟩
  · have hn1 : n ≤ 1 := by omega
    refine ⟨fun _ ↦ isCyclicallyStable_of_le_one hn1 A, fun _ x _ y _ hxy ↦ ?_⟩
    have hxlt : x.val < y.val := hxy
    omega

end SubsetRelative

end Finset

namespace SimpleGraph

section SubsetSchrijver

variable {α : Type*} [LinearOrder α]

/-- The **induced subset Schrijver graph** `K((X choose k)_stab)` on
`Finset.cyclicallyStableSubsets X k`. -/
def subsetSchrijverGraph (X : Finset α) (k : ℕ) :
    SimpleGraph (Finset.cyclicallyStableSubsets X k) :=
  kneserFamilyGraph {A : Finset α | A ∈ Finset.cyclicallyStableSubsets X k}

/-- Definitional unfolding of `SimpleGraph.subsetSchrijverGraph`. -/
theorem subsetSchrijverGraph_def (X : Finset α) (k : ℕ) :
    subsetSchrijverGraph X k =
      kneserFamilyGraph {A : Finset α | A ∈ Finset.cyclicallyStableSubsets X k} := rfl

@[simp, grind =]
theorem subsetSchrijverGraph_adj (X : Finset α) (k : ℕ)
    (A B : Finset.cyclicallyStableSubsets X k) :
    (subsetSchrijverGraph X k).Adj A B ↔ A ≠ B ∧ Disjoint A.val B.val := Iff.rfl

/-- Decidable adjacency for `SimpleGraph.subsetSchrijverGraph`. -/
instance instDecidableRelSubsetSchrijverGraphAdj (X : Finset α) (k : ℕ) :
    DecidableRel (subsetSchrijverGraph X k).Adj :=
  inferInstanceAs (DecidableRel
    (kneserFamilyGraph {A : Finset α | A ∈ Finset.cyclicallyStableSubsets X k}).Adj)

/-- Canonical graph isomorphism between `subsetSchrijverGraph X k` and
`schrijverGraph X.card k`. -/
noncomputable def subsetSchrijverGraphIso (X : Finset α) (k : ℕ) :
    subsetSchrijverGraph X k ≃g schrijverGraph X.card k where
  toEquiv := Finset.cyclicallyStableSubsetsEquiv X k
  map_rel_iff' {A B} := by
    have hmap : ∀ C : Finset.cyclicallyStableSubsets X k,
        ((Finset.cyclicallyStableSubsetsEquiv X k C).val).map
          (X.orderEmbOfFin rfl).toEmbedding = C.val := by
      intro C
      obtain ⟨D, _, hDC⟩ := Finset.mem_map.mp C.property
      change D.map (X.orderEmbOfFin rfl).toEmbedding = C.val at hDC
      ext x; simp [← hDC]
    simp only [schrijverGraph_adj, subsetSchrijverGraph_adj]
    constructor
    · rintro ⟨hne, hdisj⟩
      refine ⟨fun heq ↦ hne (congrArg (Finset.cyclicallyStableSubsetsEquiv X k) heq), ?_⟩
      rw [← hmap A, ← hmap B, Finset.disjoint_map]
      exact hdisj
    · rintro ⟨hne, hdisj⟩
      refine ⟨fun heq ↦ hne ((Finset.cyclicallyStableSubsetsEquiv X k).injective heq), ?_⟩
      rwa [← hmap A, ← hmap B, Finset.disjoint_map] at hdisj

@[simp, grind =]
theorem subsetSchrijverGraphIso_symm_apply_val (X : Finset α) (k : ℕ)
    (B : Finset.cyclicallyStableFinsets X.card k) :
    ((subsetSchrijverGraphIso X k).symm B).val =
      B.val.map (X.orderEmbOfFin rfl).toEmbedding := rfl

@[simp, grind =]
theorem subsetSchrijverGraphIso_apply_val (X : Finset α) (k : ℕ)
    (A : Finset.cyclicallyStableSubsets X k) :
    (subsetSchrijverGraphIso X k A).val =
      A.val.preimage (X.orderEmbOfFin rfl).toEmbedding (X.orderEmbOfFin rfl).injective.injOn := rfl

/-- Inclusion `X ⊆ Y` induces a subgraph embedding between subset Schrijver graphs. -/
def subsetSchrijverGraphMono {X Y : Finset α} (hXY : X ⊆ Y) (k : ℕ) :
    subsetSchrijverGraph X k ↪g subsetSchrijverGraph Y k :=
  kneserFamilyGraphMono fun _ hA ↦
    Set.mem_ofPred.mpr (Finset.cyclicallyStableSubsets_mono hXY k hA)

@[simp, grind =]
theorem subsetSchrijverGraphMono_apply_val {X Y : Finset α} (hXY : X ⊆ Y) (k : ℕ)
    (A : Finset.cyclicallyStableSubsets X k) :
    (subsetSchrijverGraphMono hXY k A).val = A.val := rfl

end SubsetSchrijver

end SimpleGraph
