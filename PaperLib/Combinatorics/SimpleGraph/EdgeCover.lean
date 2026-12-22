module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi

/-!
# Edge Covering Numbers of Simple Graphs by Graph Classes

This module develops the general theory of spanning-subgraph edge coverings of simple graphs by
predicates `P : SimpleGraph V → Prop`, the associated `ℕ∞`-valued edge covering number, the
Harary–Hsu–Miller bounded-chromatic covering formula, and nontrivial witnesses:

1. **Edge coverings and edge covering number** (`SimpleGraph.IsEdgeCovering`,
   `SimpleGraph.edgeCoveringNumber`): existence of a family `H : Fin k → SimpleGraph V`
   satisfying `P` with `⨆ i, H i = G`, basic evaluations at `0`, `1`, and `⊥`, upward monotonicity
   in `k`,
   predicate monotonicity up to `⊥`, subgraph induction, embedding pullback, isomorphism
   invariance, supremum subadditivity, and the edge-counting lower bound.
2. **Harary–Hsu–Miller bounded-chromatic covering formula**
   (`SimpleGraph.isEdgeCovering_colorable_iff_colorable_pow`,
   `SimpleGraph.edgeCoveringNumber_colorable_eq_clog`,
   `SimpleGraph.edgeCoveringNumber_colorable`, `SimpleGraph.edgeCoveringNumber_chromaticNumber_le`,
   `SimpleGraph.edgeCoveringNumber_isBipartite_eq_clog`,
   `SimpleGraph.edgeCoveringNumber_isBipartite`, `SimpleGraph.edgeCoveringNumber_isBipartite_top`):
   a graph is edge-covered by `t` `k`-colorable subgraphs if and only if it is `(k ^ t)`-colorable,
   yielding `cov_{Colorable k}(G) = Nat.clog k χ(G)` on finite graphs, `⌈log χ(G) / log k⌉` for
   `k ≥ 2` on nonempty finite graphs, and `cov_{IsBipartite}(K_n) = ⌈log₂ n⌉` for `n ≥ 1`.
3. **Nontrivial witnesses** (`SimpleGraph.edgeCoveringNumber_isBipartite_top_fin3`,
   `SimpleGraph.exists_pred_forall_edgeCoveringNumber_le_not_imp`): evaluation of the bipartite
   covering number of `K₃` and separation of pointwise edge-covering-number inequality from
   predicate inclusion at `⊥`.

## Main declarations

- `SimpleGraph.IsEdgeCovering`, `SimpleGraph.isEdgeCovering_def`,
  `SimpleGraph.isEdgeCovering_iff`, `SimpleGraph.isEdgeCovering_zero_iff`,
  `SimpleGraph.isEdgeCovering_one_iff`, `SimpleGraph.IsEdgeCovering.mono_right`,
  `SimpleGraph.IsEdgeCovering.mono_pred`, `SimpleGraph.IsEdgeCovering.induce`,
  `SimpleGraph.IsEdgeCovering.comap_embedding`, `SimpleGraph.IsEdgeCovering.sup`.
- `SimpleGraph.edgeCoveringNumber`, `SimpleGraph.edgeCoveringNumber_def`,
  `SimpleGraph.edgeCoveringNumber_bot`, `SimpleGraph.edgeCoveringNumber_eq_zero_iff`,
  `SimpleGraph.edgeCoveringNumber_le_coe_iff`, `SimpleGraph.edgeCoveringNumber_eq_one_of_ne_bot`,
  `SimpleGraph.edgeCoveringNumber_mono_pred`, `SimpleGraph.forall_edgeCoveringNumber_le_iff`,
  `SimpleGraph.edgeCoveringNumber_induce_le`, `SimpleGraph.edgeCoveringNumber_le_of_embedding`,
  `SimpleGraph.Iso.edgeCoveringNumber_eq`, `SimpleGraph.edgeCoveringNumber_le_add_of_sup`.
- `SimpleGraph.card_edgeFinset_le_of_isEdgeCovering`,
  `SimpleGraph.card_edgeFinset_le_mul_edgeCoveringNumber`.
- `SimpleGraph.isEdgeCovering_colorable_iff_colorable_pow`,
  `SimpleGraph.edgeCoveringNumber_colorable_eq_clog`,
  `SimpleGraph.edgeCoveringNumber_colorable`, `SimpleGraph.edgeCoveringNumber_chromaticNumber_le`,
  `SimpleGraph.edgeCoveringNumber_isBipartite_eq_clog`,
  `SimpleGraph.edgeCoveringNumber_isBipartite`, `SimpleGraph.edgeCoveringNumber_isBipartite_top`,
  `SimpleGraph.edgeCoveringNumber_isBipartite_top_eq_ceil`.
- `SimpleGraph.edgeCoveringNumber_isBipartite_top_fin3`,
  `SimpleGraph.exists_pred_forall_edgeCoveringNumber_le_not_imp`.

## References

* Márton Marits, *Cover numbers by certain graph families*, arXiv:2412.08980 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

/-! ### 1. Edge Coverings and Edge Covering Numbers -/

section EdgeCover

variable {V W : Type*}

/-- A graph `G` admits a `k`-**edge covering** by a graph class `P` if there exist `k` spanning
subgraphs `H : Fin k → SimpleGraph V`, each satisfying `P`, whose supremum equals `G`. -/
def IsEdgeCovering (P : SimpleGraph V → Prop) (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ H : Fin k → SimpleGraph V, (∀ i, P (H i)) ∧ (⨆ i, H i) = G

/-- Definitional expansion of `SimpleGraph.IsEdgeCovering`. -/
lemma isEdgeCovering_def (P : SimpleGraph V → Prop) (G : SimpleGraph V) (k : ℕ) :
    G.IsEdgeCovering P k =
      (∃ H : Fin k → SimpleGraph V, (∀ i, P (H i)) ∧ (⨆ i, H i) = G) := by
  rfl

/-- Logical characterization of `SimpleGraph.IsEdgeCovering`. -/
theorem isEdgeCovering_iff (P : SimpleGraph V → Prop) (G : SimpleGraph V) (k : ℕ) :
    G.IsEdgeCovering P k ↔ ∃ H : Fin k → SimpleGraph V, (∀ i, P (H i)) ∧ (⨆ i, H i) = G :=
  Iff.rfl

/-- A graph has a `0`-edge covering by `P` if and only if it is the edgeless graph `⊥`. -/
@[simp]
theorem isEdgeCovering_zero_iff (P : SimpleGraph V → Prop) (G : SimpleGraph V) :
    G.IsEdgeCovering P 0 ↔ G = ⊥ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨H, -, rfl⟩
    exact iSup_of_empty H
  · rintro rfl
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, iSup_of_empty _⟩

/-- A graph has a `1`-edge covering by `P` if and only if it satisfies `P`. -/
@[simp]
theorem isEdgeCovering_one_iff (P : SimpleGraph V → Prop) (G : SimpleGraph V) :
    G.IsEdgeCovering P 1 ↔ P G := by
  refine ⟨?_, fun hP ↦ ⟨fun _ ↦ G, fun _ ↦ hP, by simp⟩⟩
  rintro ⟨H, hP, rfl⟩
  rw [iSup_unique]
  exact hP 0

/-- Upward monotonicity of `IsEdgeCovering` in the cover size when `1 ≤ k`. -/
theorem IsEdgeCovering.mono_right {P : SimpleGraph V → Prop} {G : SimpleGraph V} {k l : ℕ}
    (hk : 1 ≤ k) (hkl : k ≤ l) (hG : G.IsEdgeCovering P k) : G.IsEdgeCovering P l := by
  obtain ⟨H, hP, rfl⟩ := hG
  let H' : Fin l → SimpleGraph V := fun j ↦ if h : j.val < k then H ⟨j.val, h⟩ else H ⟨0, hk⟩
  refine ⟨H', fun j ↦ ?_, ?_⟩
  · dsimp [H']
    split_ifs
    · exact hP _
    · exact hP _
  · refine le_antisymm (iSup_le fun j ↦ ?_) (iSup_le fun i ↦ ?_)
    · dsimp [H']
      split_ifs
      · exact le_iSup H _
      · exact le_iSup H _
    · have hi : (⟨i.val, i.isLt.trans_le hkl⟩ : Fin l).val < k := i.isLt
      calc
        H i = H' ⟨i.val, i.isLt.trans_le hkl⟩ := by simp [H', hi]
        _ ≤ ⨆ j, H' j := le_iSup H' _

/-- Predicate monotonicity for `IsEdgeCovering` assuming implication on nonempty graphs. -/
theorem IsEdgeCovering.mono_pred {P Q : SimpleGraph V → Prop} {G : SimpleGraph V} {k : ℕ}
    (hPQ : ∀ H, H ≠ ⊥ → P H → Q H) (hG : G.IsEdgeCovering P k) :
    G = ⊥ ∨ G.IsEdgeCovering Q k := by
  classical
  by_cases hbot : G = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨H, hP, rfl⟩ := hG
    have hex : ∃ i₀, H i₀ ≠ ⊥ := by
      by_contra hnone
      push Not at hnone
      exact hbot (iSup_eq_bot.mpr hnone)
    obtain ⟨i₀, hi₀⟩ := hex
    let H' : Fin k → SimpleGraph V := fun i ↦ if H i = ⊥ then H i₀ else H i
    refine ⟨H', fun i ↦ ?_, ?_⟩
    · dsimp [H']
      split_ifs with h
      · exact hPQ (H i₀) hi₀ (hP i₀)
      · exact hPQ (H i) h (hP i)
    · refine le_antisymm (iSup_le fun i ↦ ?_) (iSup_le fun i ↦ ?_)
      · dsimp [H']
        split_ifs
        · exact le_iSup H i₀
        · exact le_iSup H i
      · by_cases hi : H i = ⊥
        · simp [hi]
        · calc
            H i = H' i := by simp [H', hi]
            _ ≤ ⨆ j, H' j := le_iSup H' i

/-- Predicate monotonicity for `IsEdgeCovering` when `Q ⊥` holds. -/
theorem IsEdgeCovering.mono_pred_of_bot {P Q : SimpleGraph V → Prop} {G : SimpleGraph V} {k : ℕ}
    (hPQ : ∀ H, H ≠ ⊥ → P H → Q H) (hbot : Q ⊥) (hG : G.IsEdgeCovering P k) :
    G.IsEdgeCovering Q k := by
  rcases hG.mono_pred hPQ with rfl | hQ
  · cases k with
    | zero => exact (isEdgeCovering_zero_iff Q ⊥).mpr rfl
    | succ k => exact ⟨fun _ ↦ ⊥, fun _ ↦ hbot, by simp⟩
  · exact hQ

/-- Predicate monotonicity for `IsEdgeCovering` on graphs with at least one edge. -/
theorem IsEdgeCovering.mono_pred_of_ne_bot {P Q : SimpleGraph V → Prop} {G : SimpleGraph V} {k : ℕ}
    (hG0 : G ≠ ⊥) (hPQ : ∀ H, H ≠ ⊥ → P H → Q H) (hG : G.IsEdgeCovering P k) :
    G.IsEdgeCovering Q k :=
  (hG.mono_pred hPQ).resolve_left hG0

/-- Predicate monotonicity for `IsEdgeCovering` under a full predicate implication `P ⊆ Q`. -/
theorem IsEdgeCovering.mono_pred_of_imp {P Q : SimpleGraph V → Prop} {G : SimpleGraph V} {k : ℕ}
    (hPQ : ∀ H, P H → Q H) (hG : G.IsEdgeCovering P k) : G.IsEdgeCovering Q k := by
  obtain ⟨H, hP, rfl⟩ := hG
  exact ⟨H, fun i ↦ hPQ (H i) (hP i), rfl⟩

/-- Pulling back an edge covering along a graph embedding. -/
theorem IsEdgeCovering.comap_embedding {G : SimpleGraph V} {G' : SimpleGraph W} (f : G ↪g G')
    {P : SimpleGraph W → Prop} {Q : SimpleGraph V → Prop}
    (hPQ : ∀ H, P H → Q (H.comap f)) {k : ℕ} (hG' : G'.IsEdgeCovering P k) :
    G.IsEdgeCovering Q k := by
  obtain ⟨H, hP, rfl⟩ := hG'
  refine ⟨fun i ↦ (H i).comap f, fun i ↦ hPQ (H i) (hP i), ?_⟩
  ext u v
  simp [← f.map_adj_iff]

/-- Restricting an edge covering to an induced subgraph. -/
theorem IsEdgeCovering.induce (s : Set V) {G : SimpleGraph V}
    {P : SimpleGraph V → Prop} {Q : SimpleGraph s → Prop}
    (hPQ : ∀ H, P H → Q (H.induce s)) {k : ℕ} (hG : G.IsEdgeCovering P k) :
    (G.induce s).IsEdgeCovering Q k :=
  hG.comap_embedding (Embedding.induce s) hPQ

/-- Combining edge coverings of two graphs into an edge covering of their supremum. -/
theorem IsEdgeCovering.sup {P : SimpleGraph V → Prop} {G₁ G₂ : SimpleGraph V} {k₁ k₂ : ℕ}
    (h₁ : G₁.IsEdgeCovering P k₁) (h₂ : G₂.IsEdgeCovering P k₂) :
    (G₁ ⊔ G₂).IsEdgeCovering P (k₁ + k₂) := by
  obtain ⟨H₁, hP₁, rfl⟩ := h₁
  obtain ⟨H₂, hP₂, rfl⟩ := h₂
  refine ⟨Fin.addCases H₁ H₂, fun i ↦ ?_, ?_⟩
  · refine Fin.addCases (motive := fun i ↦ P (Fin.addCases H₁ H₂ i)) (fun i₁ ↦ ?_)
      (fun i₂ ↦ ?_) i
    · simpa using hP₁ i₁
    · simpa using hP₂ i₂
  · ext u v
    simp only [iSup_adj, sup_adj]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hi⟩
      rcases lt_or_ge i.val k₁ with hlt | hge
      · refine Or.inl ⟨i.castLT hlt, ?_⟩
        simpa [Fin.addCases, hlt] using hi
      · refine Or.inr ⟨Fin.subNat k₁ (i.cast (Nat.add_comm k₁ k₂)) hge, ?_⟩
        have hnot : ¬ i.val < k₁ := not_lt.mpr hge
        simpa [Fin.addCases, hnot] using hi
    · rintro (⟨i₁, hi₁⟩ | ⟨i₂, hi₂⟩)
      · exact ⟨Fin.castAdd k₂ i₁, by simpa using hi₁⟩
      · exact ⟨Fin.natAdd k₁ i₂, by simpa using hi₂⟩

/-- The **edge covering number** of `G` by a graph class `P`, taking values in `ℕ∞`: the
infimum of all `k : ℕ` for which `G` admits a `k`-edge covering by `P`, or `⊤` if no finite
covering exists. -/
noncomputable def edgeCoveringNumber (P : SimpleGraph V → Prop) (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : G.IsEdgeCovering P k), (k : ℕ∞)

/-- Definitional expansion of `SimpleGraph.edgeCoveringNumber`. -/
lemma edgeCoveringNumber_def (P : SimpleGraph V → Prop) (G : SimpleGraph V) :
    G.edgeCoveringNumber P = ⨅ (k : ℕ) (_ : G.IsEdgeCovering P k), (k : ℕ∞) := by
  rfl

/-- The edgeless graph `⊥` has edge covering number `0` for every class `P`. -/
@[simp]
theorem edgeCoveringNumber_bot (P : SimpleGraph V → Prop) :
    (⊥ : SimpleGraph V).edgeCoveringNumber P = 0 := by
  rw [edgeCoveringNumber_def, ← nonpos_iff_eq_zero]
  exact iInf₂_le 0 ((isEdgeCovering_zero_iff P ⊥).mpr rfl)

/-- A `k`-edge covering of `G` by `P` bounds `G.edgeCoveringNumber P` above by `k`. -/
theorem IsEdgeCovering.edgeCoveringNumber_le {P : SimpleGraph V → Prop} {G : SimpleGraph V} {k : ℕ}
    (h : G.IsEdgeCovering P k) : G.edgeCoveringNumber P ≤ k :=
  iInf₂_le k h

/-- Characterization of `G.edgeCoveringNumber P ≤ k` for `k : ℕ`. -/
theorem edgeCoveringNumber_le_coe_iff {P : SimpleGraph V → Prop} {G : SimpleGraph V} {k : ℕ} :
    G.edgeCoveringNumber P ≤ k ↔ G = ⊥ ∨ G.IsEdgeCovering P k := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hex : ∃ m : ℕ, G.IsEdgeCovering P m ∧ m ≤ k := by
      by_contra hnone
      push Not at hnone
      have hle : ((k + 1 : ℕ) : ℕ∞) ≤ G.edgeCoveringNumber P := by
        refine le_iInf₂ fun m hm ↦ Nat.cast_le.mpr ?_
        exact hnone m hm
      have hlt : (k : ℕ∞) < (k + 1 : ℕ∞) := by exact_mod_cast Nat.lt_succ_self k
      exact (hlt.trans_le (hle.trans h)).false
    obtain ⟨m, hm, hmk⟩ := hex
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · exact Or.inl ((isEdgeCovering_zero_iff P G).mp hm)
    · exact Or.inr (hm.mono_right hmpos hmk)
  · rintro (rfl | hk)
    · simp
    · exact hk.edgeCoveringNumber_le

/-- For nonempty graphs `G ≠ ⊥`, `G.edgeCoveringNumber P ≤ k` holds if and only if
`G.IsEdgeCovering P k`. -/
theorem edgeCoveringNumber_le_coe_iff_of_ne_bot {P : SimpleGraph V → Prop} {G : SimpleGraph V}
    (hG : G ≠ ⊥) {k : ℕ} : G.edgeCoveringNumber P ≤ k ↔ G.IsEdgeCovering P k := by
  simp [edgeCoveringNumber_le_coe_iff, hG]

/-- When `P ⊥` holds, `G.edgeCoveringNumber P ≤ k` holds if and only if `G.IsEdgeCovering P k`. -/
theorem edgeCoveringNumber_le_coe_iff_of_bot {P : SimpleGraph V → Prop} (hbot : P ⊥)
    {G : SimpleGraph V} {k : ℕ} : G.edgeCoveringNumber P ≤ k ↔ G.IsEdgeCovering P k := by
  rw [edgeCoveringNumber_le_coe_iff]
  refine ⟨?_, Or.inr⟩
  rintro (rfl | hk)
  · cases k with
    | zero => exact (isEdgeCovering_zero_iff P ⊥).mpr rfl
    | succ k => exact ⟨fun _ ↦ ⊥, fun _ ↦ hbot, by simp⟩
  · exact hk

/-- A graph has edge covering number `0` if and only if it is `⊥`. -/
@[simp]
theorem edgeCoveringNumber_eq_zero_iff (P : SimpleGraph V → Prop) (G : SimpleGraph V) :
    G.edgeCoveringNumber P = 0 ↔ G = ⊥ := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, edgeCoveringNumber_le_coe_iff,
    isEdgeCovering_zero_iff, or_self]

/-- Any graph `G ≠ ⊥` satisfying `P` has edge covering number `1`. -/
theorem edgeCoveringNumber_eq_one_of_ne_bot {P : SimpleGraph V → Prop} {G : SimpleGraph V}
    (hG : G ≠ ⊥) (hP : P G) : G.edgeCoveringNumber P = 1 := by
  refine le_antisymm ?_ ?_
  · exact ((isEdgeCovering_one_iff P G).mpr hP).edgeCoveringNumber_le
  · rw [Order.one_le_iff_ne_zero, ne_eq, edgeCoveringNumber_eq_zero_iff]
    exact hG

/-- Monotonicity of `edgeCoveringNumber` under predicate implication on graphs with edges. -/
theorem edgeCoveringNumber_mono_pred {P Q : SimpleGraph V → Prop}
    (hPQ : ∀ H, H ≠ ⊥ → P H → Q H) (G : SimpleGraph V) :
    G.edgeCoveringNumber Q ≤ G.edgeCoveringNumber P := by
  refine le_iInf₂ fun k hk ↦ ?_
  rcases hk.mono_pred hPQ with rfl | hQ
  · simp
  · exact hQ.edgeCoveringNumber_le

/-- Pointwise dominance `∀ G, G.edgeCoveringNumber Q ≤ G.edgeCoveringNumber P` is equivalent to
`P H → Q H` for all nonempty graphs `H ≠ ⊥`. -/
theorem forall_edgeCoveringNumber_le_iff {V : Type*} (P Q : SimpleGraph V → Prop) :
    (∀ H, H ≠ ⊥ → P H → Q H) ↔
      ∀ G : SimpleGraph V, G.edgeCoveringNumber Q ≤ G.edgeCoveringNumber P := by
  refine ⟨fun h G ↦ edgeCoveringNumber_mono_pred h G, fun h H hH hP ↦ ?_⟩
  have hle : H.edgeCoveringNumber Q ≤ (1 : ℕ) := by
    calc
      H.edgeCoveringNumber Q ≤ H.edgeCoveringNumber P := h H
      _ = 1 := edgeCoveringNumber_eq_one_of_ne_bot hH hP
  exact (isEdgeCovering_one_iff Q H).mp ((edgeCoveringNumber_le_coe_iff_of_ne_bot hH).mp hle)

/-- Pullback monotonicity of `edgeCoveringNumber` along a graph embedding. -/
theorem edgeCoveringNumber_le_of_embedding {G : SimpleGraph V} {G' : SimpleGraph W} (f : G ↪g G')
    {P : SimpleGraph W → Prop} {Q : SimpleGraph V → Prop}
    (hPQ : ∀ H, H ≠ ⊥ → P H → Q (H.comap f)) :
    G.edgeCoveringNumber Q ≤ G'.edgeCoveringNumber P := by
  refine le_iInf₂ fun k hk ↦ ?_
  by_cases hbot : G = ⊥
  · simp [hbot]
  · have hbot' : G' ≠ ⊥ := by
      rintro rfl
      exact hbot (by simpa using f.comap_eq.symm)
    have hk' : G'.IsEdgeCovering (fun H ↦ H ≠ ⊥ ∧ P H) k :=
      hk.mono_pred_of_ne_bot hbot' fun H hH hP ↦ ⟨hH, hP⟩
    have hcov : G.IsEdgeCovering Q k :=
      hk'.comap_embedding f fun H ⟨hH, hP⟩ ↦ hPQ H hH hP
    exact hcov.edgeCoveringNumber_le

/-- Restriction monotonicity of `edgeCoveringNumber` to an induced subgraph. -/
theorem edgeCoveringNumber_induce_le (G : SimpleGraph V) (s : Set V)
    {P : SimpleGraph V → Prop} {Q : SimpleGraph s → Prop}
    (hPQ : ∀ H, H ≠ ⊥ → P H → Q (H.induce s)) :
    (G.induce s).edgeCoveringNumber Q ≤ G.edgeCoveringNumber P :=
  edgeCoveringNumber_le_of_embedding (Embedding.induce s) hPQ

/-- Isomorphism invariance of `edgeCoveringNumber`. -/
theorem Iso.edgeCoveringNumber_eq {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    {P : SimpleGraph V → Prop} {Q : SimpleGraph W → Prop}
    (hPQ : ∀ H, H ≠ ⊥ → P H → Q (H.comap e.symm))
    (hQP : ∀ H, H ≠ ⊥ → Q H → P (H.comap e)) :
    G.edgeCoveringNumber P = G'.edgeCoveringNumber Q :=
  le_antisymm (edgeCoveringNumber_le_of_embedding e.toEmbedding hQP)
    (edgeCoveringNumber_le_of_embedding e.symm.toEmbedding hPQ)

/-- Subadditivity of `edgeCoveringNumber` under graph supremum. -/
theorem edgeCoveringNumber_le_add_of_sup (P : SimpleGraph V → Prop) (G₁ G₂ : SimpleGraph V) :
    (G₁ ⊔ G₂).edgeCoveringNumber P ≤ G₁.edgeCoveringNumber P + G₂.edgeCoveringNumber P := by
  by_cases h₁ : G₁ = ⊥
  · simp [h₁]
  by_cases h₂ : G₂ = ⊥
  · simp [h₂]
  by_cases htop₁ : G₁.edgeCoveringNumber P = ⊤
  · simp [htop₁]
  by_cases htop₂ : G₂.edgeCoveringNumber P = ⊤
  · simp [htop₂]
  have hc₁ : G₁.IsEdgeCovering P (G₁.edgeCoveringNumber P).toNat :=
    (edgeCoveringNumber_le_coe_iff_of_ne_bot h₁).mp (by rw [ENat.natCast_toNat htop₁])
  have hc₂ : G₂.IsEdgeCovering P (G₂.edgeCoveringNumber P).toNat :=
    (edgeCoveringNumber_le_coe_iff_of_ne_bot h₂).mp (by rw [ENat.natCast_toNat htop₂])
  have hle := (hc₁.sup hc₂).edgeCoveringNumber_le
  rwa [Nat.cast_add, ENat.natCast_toNat htop₁, ENat.natCast_toNat htop₂] at hle

/-- Edge-counting lower bound for a finite `k`-edge covering when every `P`-subgraph of `G` has
at most `M` edges. -/
theorem card_edgeFinset_le_of_isEdgeCovering {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {P : SimpleGraph V → Prop} {k M : ℕ} (hcov : G.IsEdgeCovering P k)
    (hM : ∀ H ≤ G, P H → ∀ [DecidableRel H.Adj], #H.edgeFinset ≤ M) :
    #G.edgeFinset ≤ k * M := by
  classical
  obtain ⟨H, hP, rfl⟩ := hcov
  have hsub : (⨆ i, H i).edgeFinset = Finset.univ.biUnion fun i ↦ (H i).edgeFinset := by
    ext e
    simp [edgeSet_iSup]
  rw [hsub]
  calc
    #(Finset.univ.biUnion fun i ↦ (H i).edgeFinset) ≤ ∑ i : Fin k, #(H i).edgeFinset :=
      Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin k, M := Finset.sum_le_sum fun i _ ↦ hM (H i) (le_iSup H i) (hP i)
    _ = k * M := by simp

/-- Edge-counting lower bound in terms of `edgeCoveringNumber`, guarded against the totalized
`0 * ⊤ = 0` identity in `ℕ∞`. -/
theorem card_edgeFinset_le_mul_edgeCoveringNumber {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] {P : SimpleGraph V → Prop} {M : ℕ}
    (hM : ∀ H ≤ G, P H → ∀ [DecidableRel H.Adj], #H.edgeFinset ≤ M)
    (hguard : 0 < M ∨ G.edgeCoveringNumber P ≠ ⊤) :
    (#G.edgeFinset : ℕ∞) ≤ (M : ℕ∞) * G.edgeCoveringNumber P := by
  by_cases htop : G.edgeCoveringNumber P = ⊤
  · have hMpos : 0 < M := hguard.resolve_right (not_not.mpr htop)
    have hMne : (M : ℕ∞) ≠ 0 := by exact_mod_cast hMpos.ne'
    simp [htop, hMne]
  · by_cases hbot : G = ⊥
    · simp [hbot]
    · have hcov : G.IsEdgeCovering P (G.edgeCoveringNumber P).toNat :=
        (edgeCoveringNumber_le_coe_iff_of_ne_bot hbot).mp (by rw [ENat.natCast_toNat htop])
      have hcard : #G.edgeFinset ≤ (G.edgeCoveringNumber P).toNat * M :=
        card_edgeFinset_le_of_isEdgeCovering hcov hM
      calc
        (#G.edgeFinset : ℕ∞) ≤ ↑((G.edgeCoveringNumber P).toNat * M) := Nat.cast_le.mpr hcard
        _ = (M : ℕ∞) * (G.edgeCoveringNumber P).toNat := by rw [Nat.cast_mul, mul_comm]
        _ = (M : ℕ∞) * G.edgeCoveringNumber P := by rw [ENat.natCast_toNat htop]

end EdgeCover

/-! ### 2. Harary–Hsu–Miller Bounded-Chromatic Covering Formula -/

section HararyHsuMiller

/-- A simple graph admits an edge covering by `t` `k`-colorable subgraphs if and only if it is
`(k ^ t)`-colorable (Harary–Hsu–Miller). -/
theorem isEdgeCovering_colorable_iff_colorable_pow {V : Type*} (G : SimpleGraph V) (k t : ℕ) :
    G.IsEdgeCovering (fun H ↦ H.Colorable k) t ↔ G.Colorable (k ^ t) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [isEdgeCovering_zero_iff, pow_zero, colorable_one_iff]
  · refine ⟨?_, ?_⟩
    · rintro ⟨H, hcol, rfl⟩
      let C : ∀ i : Fin t, (H i).Coloring (Fin k) := fun i ↦ (hcol i).some
      let col : (⨆ i, H i).Coloring (Fin t → Fin k) :=
        Coloring.mk (fun v i ↦ C i v) fun {u v} huv ↦ by
          rw [iSup_adj] at huv
          obtain ⟨i, hi⟩ := huv
          intro hfun
          exact (C i).valid hi (congrFun hfun i)
      simpa [Fintype.card_fun, Fintype.card_fin] using col.colorable
    · intro hG
      have hcard : Fintype.card (Fin t → Fin k) = k ^ t := by
        simp [Fintype.card_fin]
      let col : G.Coloring (Fin t → Fin k) := hG.toColoring hcard.ge
      let H : Fin t → SimpleGraph V := fun i ↦
        { Adj := fun u v ↦ G.Adj u v ∧ col u i ≠ col v i
          symm := ⟨fun u v h ↦ ⟨h.1.symm, h.2.symm⟩⟩
          loopless := ⟨fun u h ↦ G.loopless.irrefl u h.1⟩ }
      refine ⟨H, fun i ↦ Nonempty.intro (Coloring.mk (fun v ↦ col v i) (fun huv ↦ huv.2)), ?_⟩
      ext u v
      simp only [iSup_adj, H]
      refine ⟨fun ⟨i, hadj, _⟩ ↦ hadj, fun hadj ↦ ?_⟩
      obtain ⟨i, hi⟩ := Function.ne_iff.mp (col.valid hadj)
      exact ⟨i, hadj, hi⟩

/-- Harary–Hsu–Miller discrete ceiling-logarithm formula: for `k ≥ 2` and any finite graph `G`,
the `k`-colorable edge covering number of `G` equals `Nat.clog k G.chromaticNumber.toNat`. -/
theorem edgeCoveringNumber_colorable_eq_clog {V : Type*} [Finite V] (G : SimpleGraph V)
    {k : ℕ} (hk : 2 ≤ k) :
    G.edgeCoveringNumber (fun H ↦ H.Colorable k) = (Nat.clog k G.chromaticNumber.toNat : ℕ∞) := by
  by_cases hbot : G = ⊥
  · subst hbot
    by_cases hV : IsEmpty V
    · simp [chromaticNumber_eq_zero_of_isEmpty]
    · have hne : Nonempty V := not_isEmpty_iff.mp hV
      simp [chromaticNumber_bot]
  · have hfin : Fintype V := Fintype.ofFinite V
    have hneTop : G.chromaticNumber ≠ ⊤ :=
      (G.colorable_of_fintype.chromaticNumber_le.trans_lt (ENat.natCast_lt_top _)).ne
    have hiff : ∀ t : ℕ, G.edgeCoveringNumber (fun H ↦ H.Colorable k) ≤ t ↔
        Nat.clog k G.chromaticNumber.toNat ≤ t := by
      intro t
      rw [edgeCoveringNumber_le_coe_iff_of_ne_bot hbot, isEdgeCovering_colorable_iff_colorable_pow,
        ← chromaticNumber_le_iff_colorable]
      nth_rw 1 [← ENat.natCast_toNat hneTop]
      rw [Nat.cast_le, Nat.clog_le_iff_le_pow hk]
    have hle : G.edgeCoveringNumber (fun H ↦ H.Colorable k) ≤
        (Nat.clog k G.chromaticNumber.toNat : ℕ∞) :=
      (hiff _).mpr le_rfl
    have hcovNeTop : G.edgeCoveringNumber (fun H ↦ H.Colorable k) ≠ ⊤ :=
      (hle.trans_lt (ENat.natCast_lt_top _)).ne
    refine le_antisymm hle ?_
    rw [← ENat.natCast_toNat hcovNeTop, Nat.cast_le]
    exact (hiff _).mp (by rw [ENat.natCast_toNat hcovNeTop])

private lemma ceil_log_div_log_eq_clog_of_one_le {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) :
    Nat.ceil (Real.log a / Real.log b) = Nat.clog b a := by
  rw [Real.log_div_log]
  rcases eq_or_lt_of_le ha with rfl | ha_gt
  · simp [Nat.clog_one_right]
  · have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
    have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
    have hm_pos : 0 < Nat.clog b a := Nat.clog_pos (by omega) ha_gt
    have hlt_pow : b ^ (Nat.clog b a - 1) < a := by
      by_contra! hle
      have hclog := (Nat.clog_le_iff_le_pow (by omega)).mpr hle
      omega
    have hle_pow : a ≤ b ^ Nat.clog b a := (Nat.clog_le_iff_le_pow (by omega)).mp le_rfl
    have hlt_logb : ((Nat.clog b a - 1 : ℕ) : ℝ) < Real.logb b a := by
      rw [Real.lt_logb_iff_rpow_lt hb1 ha0, Real.rpow_natCast]
      exact_mod_cast hlt_pow
    have hle_logb : Real.logb b a ≤ (Nat.clog b a : ℝ) := by
      rw [Real.logb_le_iff_le_rpow hb1 ha0, Real.rpow_natCast]
      exact_mod_cast hle_pow
    refine (Nat.ceil_eq_iff hm_pos.ne').mpr ⟨?_, hle_logb⟩
    simpa [Nat.cast_sub hm_pos] using hlt_logb

/-- Harary–Hsu–Miller formula: for `k ≥ 2` and any finite graph `G` on a nonempty vertex type,
the `k`-colorable edge covering number of `G` equals `⌈log χ(G) / log k⌉`. -/
theorem edgeCoveringNumber_colorable {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V) {k : ℕ}
    (hk : 2 ≤ k) :
    G.edgeCoveringNumber (fun H ↦ H.Colorable k) =
      (Nat.ceil (Real.log G.chromaticNumber.toNat / Real.log k) : ℕ∞) := by
  have hfin : Fintype V := Fintype.ofFinite V
  have hchr_pos : 0 < G.chromaticNumber := G.colorable_of_fintype.chromaticNumber_pos
  have hchr_ne_top : G.chromaticNumber ≠ ⊤ :=
    (G.colorable_of_fintype.chromaticNumber_le.trans_lt (ENat.natCast_lt_top _)).ne
  have htoNat_pos : 1 ≤ G.chromaticNumber.toNat := by
    rw [← ENat.natCast_toNat hchr_ne_top, Nat.cast_pos] at hchr_pos
    exact hchr_pos
  rw [edgeCoveringNumber_colorable_eq_clog G hk, ceil_log_div_log_eq_clog_of_one_le htoNat_pos hk]

/-- Harary–Hsu–Miller formula phrased via bounded chromatic number `H.chromaticNumber ≤ k` on a
nonempty finite vertex type. -/
theorem edgeCoveringNumber_chromaticNumber_le {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k) :
    G.edgeCoveringNumber (fun H ↦ H.chromaticNumber ≤ k) =
      (Nat.ceil (Real.log G.chromaticNumber.toNat / Real.log k) : ℕ∞) := by
  have hpred : (fun H : SimpleGraph V ↦ H.chromaticNumber ≤ k) = fun H ↦ H.Colorable k := by
    ext H
    exact chromaticNumber_le_iff_colorable
  rw [hpred]
  exact edgeCoveringNumber_colorable G hk

/-- On any finite vertex type, the bipartite edge covering number of `G` equals
`Nat.clog 2 G.chromaticNumber.toNat`. -/
theorem edgeCoveringNumber_isBipartite_eq_clog {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.edgeCoveringNumber SimpleGraph.IsBipartite = (Nat.clog 2 G.chromaticNumber.toNat : ℕ∞) :=
  edgeCoveringNumber_colorable_eq_clog G (by decide : 2 ≤ 2)

/-- The bipartite edge covering number of a finite simple graph `G` on a nonempty vertex type
equals `⌈log χ(G) / log 2⌉`. -/
theorem edgeCoveringNumber_isBipartite {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    G.edgeCoveringNumber SimpleGraph.IsBipartite =
      (Nat.ceil (Real.log G.chromaticNumber.toNat / Real.log 2) : ℕ∞) :=
  edgeCoveringNumber_colorable G (by decide : 2 ≤ 2)

/-- For `n ≥ 1`, the bipartite edge covering number of the complete graph `K_n` equals
`Nat.clog 2 n`. -/
theorem edgeCoveringNumber_isBipartite_top {n : ℕ} (hn : 1 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).edgeCoveringNumber SimpleGraph.IsBipartite = (Nat.clog 2 n : ℕ∞) := by
  rcases eq_or_lt_of_le hn with rfl | _
  · rw [Subsingleton.elim (⊤ : SimpleGraph (Fin 1)) ⊥, edgeCoveringNumber_bot, Nat.clog_one_right,
      Nat.cast_zero]
  · rw [edgeCoveringNumber_colorable_eq_clog (⊤ : SimpleGraph (Fin n)) (by decide : 2 ≤ 2)]
    simp [chromaticNumber_top]

/-- For `n ≥ 1`, the bipartite edge covering number of the complete graph `K_n` equals
`⌈log n / log 2⌉`. -/
theorem edgeCoveringNumber_isBipartite_top_eq_ceil {n : ℕ} (hn : 1 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).edgeCoveringNumber SimpleGraph.IsBipartite =
      (Nat.ceil (Real.log n / Real.log 2) : ℕ∞) := by
  rw [edgeCoveringNumber_isBipartite_top hn, ← Nat.cast_two (R := ℝ),
    ceil_log_div_log_eq_clog_of_one_le hn (by decide)]

end HararyHsuMiller

/-! ### 3. Nontrivial Witnesses -/

section Witnesses

/-- The triangle `K₃` admits an explicit covering by two bipartite subgraphs. -/
theorem isEdgeCovering_isBipartite_top_fin3 :
    (⊤ : SimpleGraph (Fin 3)).IsEdgeCovering SimpleGraph.IsBipartite 2 := by
  let H₀ : SimpleGraph (Fin 3) := (⊤ : SimpleGraph (Fin 3)).between {0} {1, 2}
  let H₁ : SimpleGraph (Fin 3) := (⊤ : SimpleGraph (Fin 3)).between {1} {2}
  refine ⟨![H₀, H₁], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact between_isBipartite (by simp)
    · exact between_isBipartite (by simp)
  · ext u v
    simp only [iSup_adj, top_adj]
    fin_cases u <;> fin_cases v <;> simp [H₀, H₁, between_adj]

/-- The bipartite edge covering number of `K₃` equals `2`. -/
theorem edgeCoveringNumber_isBipartite_top_fin3 :
    (⊤ : SimpleGraph (Fin 3)).edgeCoveringNumber SimpleGraph.IsBipartite = 2 := by
  rw [edgeCoveringNumber_isBipartite_top (by decide : 1 ≤ 3)]
  decide

/-- Pointwise dominance `∀ G, G.edgeCoveringNumber Q ≤ G.edgeCoveringNumber P` does not imply
`P ⊆ Q`: on `Fin 2`, `P` allowing `⊥` and single-edge graphs dominates `Q` allowing only single-edge
graphs, even though `P ⊥` and `¬ Q ⊥`. -/
theorem exists_pred_forall_edgeCoveringNumber_le_not_imp :
    ∃ P Q : SimpleGraph (Fin 2) → Prop,
      (∀ G : SimpleGraph (Fin 2), G.edgeCoveringNumber Q ≤ G.edgeCoveringNumber P) ∧
        ∃ H, P H ∧ ¬ Q H := by
  let Q : SimpleGraph (Fin 2) → Prop :=
    fun G ↦ ∃ u v : Fin 2, u ≠ v ∧ G = SimpleGraph.fromEdgeSet {s(u, v)}
  let P : SimpleGraph (Fin 2) → Prop := fun G ↦ G = ⊥ ∨ Q G
  refine ⟨P, Q, fun G ↦ edgeCoveringNumber_mono_pred ?_ G, ⊥, Or.inl rfl, ?_⟩
  · rintro H hH (rfl | hQ)
    · exact absurd rfl hH
    · exact hQ
  · rintro ⟨u, v, huv, heq⟩
    have hadj := congr_arg (fun K : SimpleGraph (Fin 2) ↦ K.Adj u v) heq
    simp [huv] at hadj

end Witnesses

end SimpleGraph
