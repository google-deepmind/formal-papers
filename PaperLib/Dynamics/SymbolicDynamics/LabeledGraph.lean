module

public import PaperLib.Dynamics.SymbolicDynamics.MarkovTrace
public import PaperLib.Dynamics.SymbolicDynamics.Sofic

/-!
# Labeled Directed Multigraphs and Two-Sided Sofic Shift Presentations

This module develops labeled directed multigraphs `(V, E, src, tgt, label)`, their two-sided and
one-sided edge shifts, essential trimming, hereditary subgraphs, the Weiss--Lind--Marcus
presentation theorem for two-sided sofic shifts, two-sided languages and irreducibility,
right-resolving presentations, and infinite-ray follower and predecessor sets under standard Lean
axioms, following Lind and Marcus, *An Introduction to Symbolic Dynamics and Coding*, Cambridge
University Press, 1995, §§1.4, 2.2–2.3, 3.1–3.3.

## Main declarations

* `SymbolicDynamics.FullShift.LabeledGraph`, `LabeledGraph.Walk`, `LabeledGraph.AnchoredWalk`,
  `SymbolicDynamics.FullShift.LabeledGraphHom`, `SymbolicDynamics.FullShift.LabeledGraphEquiv`.
* `LabeledGraph.HasNoSinks`, `LabeledGraph.HasNoSources`, `LabeledGraph.IsEssential`,
  `LabeledGraph.IsRightResolving`, `LabeledGraph.glueRightRay`, `LabeledGraph.edgeShift`,
  `LabeledGraph.oneSidedShift`, `LabeledGraph.presentedShift`, `LabeledGraph.labelMap`,
  `LabeledGraph.hereditarySubgraph`, `LabeledGraph.trim`.
* `SymbolicDynamics.FullShift.exists_labeledGraph_presentation_of_sft_factor`,
  `SymbolicDynamics.FullShift.Subshift.isSofic_iff_exists_essential_labeledGraph`.
* `SymbolicDynamics.FullShift.biLanguage`, `SymbolicDynamics.FullShift.Subshift.IsIrreducible`,
  `SymbolicDynamics.FullShift.seqLeftQuotient`, `SymbolicDynamics.FullShift.wordSeqLeftQuotient`,
  `LabeledGraph.vertexFollowerSet`, `LabeledGraph.vertexPredecessorSet`,
  `LabeledGraph.IsFollowerSeparated`, `LabeledGraph.IsPredecessorSeparated`,
  `SymbolicDynamics.FullShift.twoSidedWordFollowerSet`, `SymbolicDynamics.FullShift.evenShiftGraph`.

## References

* Klaus Thomsen, *On the future cover of a sofic shift*, arXiv:2512.01368 (2025) (source
  licensed under CC BY 4.0).
-/

public section
noncomputable section
open Function Set
universe u v w u₁ v₁ u₂ v₂ u₃ v₃

namespace SymbolicDynamics.FullShift

/-! ### 1. Labeled directed multigraphs, finite walks, homomorphisms, and isomorphisms -/

/-- A **labeled directed multigraph** `(V, E, src, tgt, label)` over an alphabet `A`. -/
@[ext] structure LabeledGraph (V : Type u) (E : Type v) (A : Type w) where
  /-- Source vertex of each directed edge. -/
  src : E → V
  /-- Target vertex of each directed edge. -/
  tgt : E → V
  /-- Alphabet symbol labeling each directed edge. -/
  label : E → A
namespace LabeledGraph
section BasicPredicates
variable {V : Type u} {E : Type v} {A : Type w}
/-- A labeled graph **has no sinks** if every vertex is the source of at least one edge. -/
def HasNoSinks (G : LabeledGraph V E A) : Prop := ∀ v : V, ∃ e : E, G.src e = v
theorem hasNoSinks_def (G : LabeledGraph V E A) : G.HasNoSinks = ∀ v, ∃ e, G.src e = v := by rfl
@[grind =] theorem hasNoSinks_iff {G : LabeledGraph V E A} :
    G.HasNoSinks ↔ ∀ v : V, ∃ e : E, G.src e = v := by rfl
/-- A labeled graph **has no sources** if every vertex is the target of at least one edge. -/
def HasNoSources (G : LabeledGraph V E A) : Prop := ∀ v : V, ∃ e : E, G.tgt e = v
theorem hasNoSources_def (G : LabeledGraph V E A) : G.HasNoSources = ∀ v, ∃ e, G.tgt e = v := by
  rfl
@[grind =] theorem hasNoSources_iff {G : LabeledGraph V E A} :
    G.HasNoSources ↔ ∀ v : V, ∃ e : E, G.tgt e = v := by rfl
/-- A labeled graph is **essential** (stranded-free) if it has neither sinks nor sources. -/
def IsEssential (G : LabeledGraph V E A) : Prop := G.HasNoSinks ∧ G.HasNoSources
theorem isEssential_def (G : LabeledGraph V E A) :
    G.IsEssential = (G.HasNoSinks ∧ G.HasNoSources) := by rfl
@[simp, grind =] theorem isEssential_iff {G : LabeledGraph V E A} :
    G.IsEssential ↔ G.HasNoSinks ∧ G.HasNoSources := by rfl
/-- Every essential graph has no sinks. -/
theorem IsEssential.hasNoSinks {G : LabeledGraph V E A} (hG : G.IsEssential) : G.HasNoSinks := hG.1
/-- Every essential graph has no sources. -/
theorem IsEssential.hasNoSources {G : LabeledGraph V E A} (hG : G.IsEssential) :
    G.HasNoSources := hG.2
/-- A labeled graph is **right-resolving** if outgoing edges from a vertex have distinct labels. -/
def IsRightResolving (G : LabeledGraph V E A) : Prop :=
  ∀ e₁ e₂ : E, G.src e₁ = G.src e₂ → G.label e₁ = G.label e₂ → e₁ = e₂
theorem isRightResolving_def (G : LabeledGraph V E A) : G.IsRightResolving =
    ∀ e₁ e₂ : E, G.src e₁ = G.src e₂ → G.label e₁ = G.label e₂ → e₁ = e₂ := by rfl
@[grind =] theorem isRightResolving_iff {G : LabeledGraph V E A} : G.IsRightResolving ↔
    ∀ e₁ e₂ : E, G.src e₁ = G.src e₂ → G.label e₁ = G.label e₂ → e₁ = e₂ := by rfl
end BasicPredicates
section Walks
variable {V : Type u} {E : Type v} {A : Type w}
/-- A finite directed edge walk of length `n` in `G`. -/
@[ext] structure Walk (G : LabeledGraph V E A) (n : ℕ) where
  /-- Sequence of `n` consecutive directed edges. -/
  edges : Fin n → E
  /-- Consecutive edges satisfy target-to-source compatibility. -/
  adj : ∀ (i : ℕ) (hi : i + 1 < n),
    G.tgt (edges ⟨i, Nat.lt_of_succ_lt hi⟩) = G.src (edges ⟨i + 1, hi⟩)
namespace Walk
variable {G : LabeledGraph V E A}
/-- The word of length `n` read along a finite walk `w : G.Walk n`. -/
def label {n : ℕ} (w : G.Walk n) : List A := List.ofFn fun i : Fin n ↦ G.label (w.edges i)
theorem label_def {n : ℕ} (w : G.Walk n) : w.label = List.ofFn fun i ↦ G.label (w.edges i) := by
  rfl
@[simp, grind =] theorem length_label {n : ℕ} (w : G.Walk n) : w.label.length = n := by
  simp [label_def]
@[simp, grind =] theorem getElem_label {n : ℕ} (w : G.Walk n) (i : ℕ) (hi : i < w.label.length) :
    w.label[i] = G.label (w.edges ⟨i, by simpa using hi⟩) := by simp [label_def]
/-- Initial vertex of a positive-length walk `w : G.Walk n`. -/
def src {n : ℕ} (w : G.Walk n) (hn : 0 < n) : V := G.src (w.edges ⟨0, hn⟩)
theorem src_def {n : ℕ} (w : G.Walk n) : w.src = fun hn ↦ G.src (w.edges ⟨0, hn⟩) := by rfl
@[simp, grind =] theorem src_apply {n : ℕ} (w : G.Walk n) (hn : 0 < n) :
    w.src hn = G.src (w.edges ⟨0, hn⟩) := by rfl
/-- Terminal vertex of a positive-length walk `w : G.Walk n`. -/
def tgt {n : ℕ} (w : G.Walk n) (hn : 0 < n) : V :=
  G.tgt (w.edges ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
theorem tgt_def {n : ℕ} (w : G.Walk n) :
    w.tgt = fun hn ↦ G.tgt (w.edges ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) := by rfl
@[simp, grind =] theorem tgt_apply {n : ℕ} (w : G.Walk n) (hn : 0 < n) :
    w.tgt hn = G.tgt (w.edges ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) := by rfl
/-- The empty walk of length `0`. -/
def nil (G : LabeledGraph V E A) : G.Walk 0 := ⟨fun i ↦ Fin.elim0 i, fun _ hi ↦ by omega⟩
theorem nil_def (G : LabeledGraph V E A) : Walk.nil G = ⟨Fin.elim0, fun _ hi ↦ by omega⟩ := by rfl
@[simp] theorem label_nil (G : LabeledGraph V E A) : (Walk.nil G).label = [] := by simp [label_def]
/-- Length-`1` walk consisting of a single edge `e`. -/
def single (G : LabeledGraph V E A) (e : E) : G.Walk 1 := ⟨fun _ ↦ e, fun _ hi ↦ by omega⟩
theorem single_def (G : LabeledGraph V E A) (e : E) :
    Walk.single G e = ⟨fun _ ↦ e, fun _ hi ↦ by omega⟩ := by rfl
@[simp, grind =] theorem edges_single (G : LabeledGraph V E A) (e : E) (i : Fin 1) :
    (Walk.single G e).edges i = e := by rfl
@[simp, grind =] theorem label_single (G : LabeledGraph V E A) (e : E) :
    (Walk.single G e).label = [G.label e] := by simp [label_def]
/-- Concatenation of compatible walks of lengths `m` and `n`. -/
def append {m n : ℕ} (w₁ : G.Walk m) (w₂ : G.Walk n)
    (h : ∀ (hm : 0 < m) (hn : 0 < n), w₁.tgt hm = w₂.src hn) : G.Walk (m + n) where
  edges i := if hi : i.val < m then w₁.edges ⟨i.val, hi⟩ else w₂.edges ⟨i.val - m, by omega⟩
  adj i hi := by
    by_cases h1 : i + 1 < m
    · simp only [show i < m by omega, h1, ↓reduceDIte]; exact w₁.adj i h1
    · by_cases h0 : i < m
      · obtain rfl : m = i + 1 := by omega
        have ht := h (Nat.succ_pos i) (by omega); rw [w₁.tgt_apply, w₂.src_apply] at ht
        simpa [h0] using ht
      · simp only [h0, h1, ↓reduceDIte]
        simpa [show i + 1 - m = i - m + 1 by omega] using w₂.adj (i - m) (by omega)
theorem append_def {m n : ℕ} (w₁ : G.Walk m) (w₂ : G.Walk n)
    (h : ∀ (hm : 0 < m) (hn : 0 < n), w₁.tgt hm = w₂.src hn) : (w₁.append w₂ h).edges =
      fun i ↦ if hi : i.val < m then w₁.edges ⟨i.val, hi⟩ else w₂.edges ⟨i.val - m, by omega⟩ :=
          by rfl
@[simp, grind =] theorem label_append {m n : ℕ} (w₁ : G.Walk m) (w₂ : G.Walk n)
    (h : ∀ (hm : 0 < m) (hn : 0 < n), w₁.tgt hm = w₂.src hn) :
    (w₁.append w₂ h).label = w₁.label ++ w₂.label := by
  refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  rw [getElem_label]; rcases lt_or_ge i m with him | him
  · rw [List.getElem_append_left (by simpa using him), getElem_label]; simp [append_def, him]
  · rw [List.getElem_append_right (by simpa using him), getElem_label]
    simp [append_def, not_lt.mpr him]
/-- Prefix subwalk of length `k ≤ n`. -/
def take {n : ℕ} (k : ℕ) (hk : k ≤ n) (w : G.Walk n) : G.Walk k :=
  ⟨fun i ↦ w.edges ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩, fun i hi ↦ w.adj i
      (Nat.lt_of_lt_of_le hi hk)⟩
theorem take_def {n : ℕ} (k : ℕ) (hk : k ≤ n) (w : G.Walk n) :
    (w.take k hk).edges = fun i ↦ w.edges ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ := by rfl
@[simp, grind =] theorem label_take {n : ℕ} (k : ℕ) (hk : k ≤ n) (w : G.Walk n) :
    (w.take k hk).label = w.label.take k :=
  List.ext_getElem (by simp [hk]) fun _ _ _ ↦ by simp [take_def]
/-- Suffix subwalk obtained by dropping the first `k ≤ n` edges. -/
def drop {n : ℕ} (k : ℕ) (hk : k ≤ n) (w : G.Walk n) : G.Walk (n - k) :=
  ⟨fun i ↦ w.edges ⟨k + i.val, by omega⟩,
    fun i _ ↦ by simpa [Nat.add_assoc] using w.adj (k + i) (by omega)⟩
theorem drop_def {n : ℕ} (k : ℕ) (hk : k ≤ n) (w : G.Walk n) :
    (w.drop k hk).edges = fun i ↦ w.edges ⟨k + i.val, by omega⟩ := by rfl
@[simp, grind =] theorem label_drop {n : ℕ} (k : ℕ) (hk : k ≤ n) (w : G.Walk n) :
    (w.drop k hk).label = w.label.drop k :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp [drop_def]
end Walk
/-- In a right-resolving graph, a walk is uniquely determined by its initial vertex and label. -/
theorem IsRightResolving.walk_eq_of_src_eq_of_label_eq {G : LabeledGraph V E A}
    (hG : G.IsRightResolving) {n : ℕ} {w₁ w₂ : G.Walk n}
    (hsrc : ∀ hn : 0 < n, w₁.src hn = w₂.src hn) (hlbl : w₁.label = w₂.label) : w₁ = w₂ := by
  ext ⟨i, hi⟩; induction i with
  | zero =>
    have h0 : w₁.label[0]'(by simp [hi]) = w₂.label[0]'(by simp [hi]) := by simp [hlbl]
    exact hG _ _ (hsrc hi) (by simpa using h0)
  | succ j ih =>
    have hs : G.src (w₁.edges ⟨j + 1, hi⟩) = G.src (w₂.edges ⟨j + 1, hi⟩) := by
      rw [← w₁.adj j hi, ← w₂.adj j hi, ih (Nat.lt_of_succ_lt hi)]
    have hj1 : w₁.label[j + 1]'(by simp [hi]) = w₂.label[j + 1]'(by simp [hi]) := by simp [hlbl]
    exact hG _ _ hs (by simpa using hj1)
/-- A vertex-anchored walk of length `n ≥ 0` from `u` to `v` in `G`. -/
@[ext] structure AnchoredWalk (G : LabeledGraph V E A) (u v : V) (n : ℕ) extends G.Walk n where
  /-- When `0 < n`, the walk starts at `u`. -/
  src_eq : ∀ hn : 0 < n, toWalk.src hn = u
  /-- When `0 < n`, the walk ends at `v`. -/
  tgt_eq : ∀ hn : 0 < n, toWalk.tgt hn = v
  /-- When `n = 0`, the start and end vertices coincide. -/
  eq_of_zero : n = 0 → u = v
namespace AnchoredWalk
/-- Empty anchored walk of length `0` at vertex `u`. -/
def nil (G : LabeledGraph V E A) (u : V) : G.AnchoredWalk u u 0 :=
  ⟨Walk.nil G, fun hn ↦ by omega, fun hn ↦ by omega, fun _ ↦ rfl⟩
theorem nil_def (G : LabeledGraph V E A) (u : V) : (nil G u).toWalk = Walk.nil G := by rfl
/-- Single-edge anchored walk from `G.src e` to `G.tgt e`. -/
def single (G : LabeledGraph V E A) (e : E) : G.AnchoredWalk (G.src e) (G.tgt e) 1 :=
  ⟨Walk.single G e, fun _ ↦ by simp, fun _ ↦ by simp, fun h ↦ by omega⟩
theorem single_def (G : LabeledGraph V E A) (e : E) : (single G e).toWalk = Walk.single G e := by
  rfl
/-- Unconditional concatenation of anchored walks `u → v` and `v → z`. -/
def append {G : LabeledGraph V E A} {u v z : V} {m n : ℕ}
    (p : G.AnchoredWalk u v m) (q : G.AnchoredWalk v z n) : G.AnchoredWalk u z (m + n) where
  toWalk := p.toWalk.append q.toWalk fun hm hn ↦ (p.tgt_eq hm).trans (q.src_eq hn).symm
  src_eq hmn := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain rfl := p.eq_of_zero rfl
      have hq := q.src_eq (by omega); rw [Walk.src_apply] at hq
      simpa [Walk.src_apply, Walk.append_def] using hq
    · have hp := p.src_eq hm; rw [Walk.src_apply] at hp
      simpa [Walk.src_apply, Walk.append_def, hm] using hp
  tgt_eq hmn := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain rfl := q.eq_of_zero rfl
      have hp := p.tgt_eq (by omega); rw [Walk.tgt_apply] at hp
      simpa [Walk.tgt_apply, Walk.append_def, Nat.sub_lt (by omega : 0 < m) Nat.one_pos] using hp
    · simp only [Walk.tgt_apply, Walk.append_def, show ¬ m + n - 1 < m by omega, ↓reduceDIte]
      have hfin : (⟨m + n - 1 - m, by omega⟩ : Fin n) = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hfin, ← Walk.tgt_apply]; exact q.tgt_eq hn
  eq_of_zero _ := (p.eq_of_zero (by omega)).trans (q.eq_of_zero (by omega))
theorem append_def {G : LabeledGraph V E A} {u v z : V} {m n : ℕ} (p : G.AnchoredWalk u v m)
    (q : G.AnchoredWalk v z n) : (p.append q).toWalk =
      p.toWalk.append q.toWalk fun hm hn ↦ (p.tgt_eq hm).trans (q.src_eq hn).symm := by rfl
@[simp, grind =] theorem label_append {G : LabeledGraph V E A} {u v z : V} {m n : ℕ}
    (p : G.AnchoredWalk u v m) (q : G.AnchoredWalk v z n) :
    (p.append q).toWalk.label = p.toWalk.label ++ q.toWalk.label := by simp [append_def]
end AnchoredWalk
/-- In a right-resolving graph, anchored walks from `u` with equal labels share their target. -/
theorem IsRightResolving.anchoredWalk_tgt_eq {G : LabeledGraph V E A} (hG : G.IsRightResolving)
    {u v₁ v₂ : V} {n : ℕ} (p₁ : G.AnchoredWalk u v₁ n) (p₂ : G.AnchoredWalk u v₂ n)
    (hlbl : p₁.toWalk.label = p₂.toWalk.label) : v₁ = v₂ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (p₁.eq_of_zero rfl).symm.trans (p₂.eq_of_zero rfl)
  · rw [← p₁.tgt_eq hn, ← p₂.tgt_eq hn,
      hG.walk_eq_of_src_eq_of_label_eq (fun h ↦ (p₁.src_eq h).trans (p₂.src_eq h).symm) hlbl]
end Walks
end LabeledGraph
section HomAndEquiv
variable {V₁ : Type u₁} {E₁ : Type v₁} {V₂ : Type u₂} {E₂ : Type v₂}
  {V₃ : Type u₃} {E₃ : Type v₃} {A : Type w}
/-- A label-preserving **homomorphism** between labeled directed multigraphs over `A`. -/
@[ext] structure LabeledGraphHom (G : LabeledGraph V₁ E₁ A) (H : LabeledGraph V₂ E₂ A) where
  /-- Map on vertices. -/
  vertMap : V₁ → V₂
  /-- Map on directed edges. -/
  edgeMap : E₁ → E₂
  /-- Compatibility with `src`. -/
  map_src : ∀ e : E₁, H.src (edgeMap e) = vertMap (G.src e)
  /-- Compatibility with `tgt`. -/
  map_tgt : ∀ e : E₁, H.tgt (edgeMap e) = vertMap (G.tgt e)
  /-- Compatibility with `label`. -/
  map_label : ∀ e : E₁, H.label (edgeMap e) = G.label e
attribute [simp, grind =] LabeledGraphHom.map_src LabeledGraphHom.map_tgt LabeledGraphHom.map_label
namespace LabeledGraphHom
variable {G : LabeledGraph V₁ E₁ A} {H : LabeledGraph V₂ E₂ A} {K : LabeledGraph V₃ E₃ A}
/-- Identity homomorphism of a labeled graph. -/
def id (G : LabeledGraph V₁ E₁ A) : LabeledGraphHom G G :=
  ⟨_root_.id, _root_.id, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
theorem id_def (G : LabeledGraph V₁ E₁ A) :
    id G = ⟨_root_.id, _root_.id, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩ := by rfl
@[simp] theorem id_vertMap (G : LabeledGraph V₁ E₁ A) (v : V₁) : (id G).vertMap v = v := by rfl
@[simp] theorem id_edgeMap (G : LabeledGraph V₁ E₁ A) (e : E₁) : (id G).edgeMap e = e := by rfl
/-- Composition of labeled-graph homomorphisms. -/
def comp (ψ : LabeledGraphHom H K) (φ : LabeledGraphHom G H) : LabeledGraphHom G K :=
  ⟨ψ.vertMap ∘ φ.vertMap, ψ.edgeMap ∘ φ.edgeMap, fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp⟩
theorem comp_def (ψ : LabeledGraphHom H K) (φ : LabeledGraphHom G H) :
    (ψ.comp φ).vertMap = ψ.vertMap ∘ φ.vertMap ∧ (ψ.comp φ).edgeMap = ψ.edgeMap ∘ φ.edgeMap := by
  exact ⟨rfl, rfl⟩
@[simp] theorem comp_vertMap (ψ : LabeledGraphHom H K) (φ : LabeledGraphHom G H) (v : V₁) :
    (ψ.comp φ).vertMap v = ψ.vertMap (φ.vertMap v) := by rfl
@[simp] theorem comp_edgeMap (ψ : LabeledGraphHom H K) (φ : LabeledGraphHom G H) (e : E₁) :
    (ψ.comp φ).edgeMap e = ψ.edgeMap (φ.edgeMap e) := by rfl
/-- Pushforward of a finite walk along a labeled-graph homomorphism. -/
def mapWalk (φ : LabeledGraphHom G H) {n : ℕ} (w : G.Walk n) : H.Walk n :=
  ⟨fun i ↦ φ.edgeMap (w.edges i), fun i hi ↦ by simp [w.adj i hi]⟩
theorem mapWalk_def (φ : LabeledGraphHom G H) {n : ℕ} (w : G.Walk n) :
    (φ.mapWalk w).edges = fun i ↦ φ.edgeMap (w.edges i) := by rfl
@[simp, grind =] theorem label_mapWalk (φ : LabeledGraphHom G H) {n : ℕ} (w : G.Walk n) :
    (φ.mapWalk w).label = w.label := by simp [LabeledGraph.Walk.label_def, mapWalk_def]
/-- If `G` is right-resolving and `φ.vertMap` is injective, then `φ.edgeMap` is injective. -/
theorem edgeMap_injective_of_isRightResolving (φ : LabeledGraphHom G H) (hG : G.IsRightResolving)
    (hv : Injective φ.vertMap) : Injective φ.edgeMap := fun e₁ e₂ he ↦
  hG e₁ e₂ (hv (by rw [← φ.map_src, ← φ.map_src, he])) (by rw [← φ.map_label, ← φ.map_label, he])
/-- Between right-resolving graphs, bijective `vertMap` plus outgoing-label surjectivity gives
bijective `edgeMap`. -/
theorem edgeMap_bijective_of_isRightResolving (φ : LabeledGraphHom G H) (hG : G.IsRightResolving)
    (hH : H.IsRightResolving) (hv : Bijective φ.vertMap)
    (hout : ∀ (v : V₁) (e' : E₂), H.src e' = φ.vertMap v →
      ∃ e : E₁, G.src e = v ∧ G.label e = H.label e') : Bijective φ.edgeMap := by
  refine ⟨φ.edgeMap_injective_of_isRightResolving hG hv.1, fun e' ↦ ?_⟩
  obtain ⟨v, hv_eq⟩ := hv.2 (H.src e'); obtain ⟨e, hsrc, hlbl⟩ := hout v e' hv_eq.symm
  exact ⟨e, hH _ _ (by rw [φ.map_src, hsrc, hv_eq]) (by rw [φ.map_label, hlbl])⟩
end LabeledGraphHom
/-- A label-preserving **isomorphism** between labeled directed multigraphs over `A`. -/
@[ext] structure LabeledGraphEquiv (G : LabeledGraph V₁ E₁ A) (H : LabeledGraph V₂ E₂ A) where
  /-- Equivalence on vertices. -/
  vertEquiv : V₁ ≃ V₂
  /-- Equivalence on directed edges. -/
  edgeEquiv : E₁ ≃ E₂
  /-- Compatibility with `src`. -/
  map_src : ∀ e : E₁, H.src (edgeEquiv e) = vertEquiv (G.src e)
  /-- Compatibility with `tgt`. -/
  map_tgt : ∀ e : E₁, H.tgt (edgeEquiv e) = vertEquiv (G.tgt e)
  /-- Compatibility with `label`. -/
  map_label : ∀ e : E₁, H.label (edgeEquiv e) = G.label e
attribute [simp, grind =] LabeledGraphEquiv.map_src LabeledGraphEquiv.map_tgt
  LabeledGraphEquiv.map_label
namespace LabeledGraphEquiv
variable {G : LabeledGraph V₁ E₁ A} {H : LabeledGraph V₂ E₂ A} {K : LabeledGraph V₃ E₃ A}
/-- Underlying homomorphism of a labeled-graph isomorphism. -/
def toHom (e : LabeledGraphEquiv G H) : LabeledGraphHom G H :=
  ⟨e.vertEquiv, e.edgeEquiv, e.map_src, e.map_tgt, e.map_label⟩
theorem toHom_def (e : LabeledGraphEquiv G H) :
    e.toHom = ⟨e.vertEquiv, e.edgeEquiv, e.map_src, e.map_tgt, e.map_label⟩ := by rfl
@[simp] theorem toHom_vertMap (e : LabeledGraphEquiv G H) : e.toHom.vertMap = e.vertEquiv := by rfl
@[simp] theorem toHom_edgeMap (e : LabeledGraphEquiv G H) : e.toHom.edgeMap = e.edgeEquiv := by rfl
/-- Identity isomorphism of a labeled graph. -/
def refl (G : LabeledGraph V₁ E₁ A) : LabeledGraphEquiv G G :=
  ⟨Equiv.refl V₁, Equiv.refl E₁, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
theorem refl_def (G : LabeledGraph V₁ E₁ A) :
    refl G = ⟨Equiv.refl V₁, Equiv.refl E₁, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩ := by rfl
/-- Inverse of a labeled-graph isomorphism. -/
def symm (e : LabeledGraphEquiv G H) : LabeledGraphEquiv H G where
  vertEquiv := e.vertEquiv.symm
  edgeEquiv := e.edgeEquiv.symm
  map_src e' := e.vertEquiv.injective <| by
    rw [← e.map_src, e.edgeEquiv.apply_symm_apply, e.vertEquiv.apply_symm_apply]
  map_tgt e' := e.vertEquiv.injective <| by
    rw [← e.map_tgt, e.edgeEquiv.apply_symm_apply, e.vertEquiv.apply_symm_apply]
  map_label e' := by simpa using (e.map_label (e.edgeEquiv.symm e')).symm
theorem symm_def (e : LabeledGraphEquiv G H) :
    e.symm.vertEquiv = e.vertEquiv.symm ∧ e.symm.edgeEquiv = e.edgeEquiv.symm := by exact ⟨rfl, rfl⟩
@[simp] theorem symm_vertEquiv (e : LabeledGraphEquiv G H) :
    e.symm.vertEquiv = e.vertEquiv.symm := by rfl
@[simp] theorem symm_edgeEquiv (e : LabeledGraphEquiv G H) :
    e.symm.edgeEquiv = e.edgeEquiv.symm := by rfl
/-- Transitivity composition of labeled-graph isomorphisms. -/
def trans (e₁ : LabeledGraphEquiv G H) (e₂ : LabeledGraphEquiv H K) : LabeledGraphEquiv G K :=
  ⟨e₁.vertEquiv.trans e₂.vertEquiv, e₁.edgeEquiv.trans e₂.edgeEquiv,
    fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp⟩
theorem trans_def (e₁ : LabeledGraphEquiv G H) (e₂ : LabeledGraphEquiv H K) :
    (e₁.trans e₂).vertEquiv = e₁.vertEquiv.trans e₂.vertEquiv ∧
      (e₁.trans e₂).edgeEquiv = e₁.edgeEquiv.trans e₂.edgeEquiv := by exact ⟨rfl, rfl⟩
/-- Construct a `LabeledGraphEquiv` from a homomorphism with bijective vertex and edge maps. -/
def ofBijectiveHom (φ : LabeledGraphHom G H) (hv : Bijective φ.vertMap) (he : Bijective φ.edgeMap) :
    LabeledGraphEquiv G H :=
  ⟨Equiv.ofBijective φ.vertMap hv, Equiv.ofBijective φ.edgeMap he,
    φ.map_src, φ.map_tgt, φ.map_label⟩
theorem ofBijectiveHom_def (φ : LabeledGraphHom G H) (hv : Bijective φ.vertMap)
    (he : Bijective φ.edgeMap) : (ofBijectiveHom φ hv he).vertEquiv = Equiv.ofBijective φ.vertMap hv
      ∧ (ofBijectiveHom φ hv he).edgeEquiv = Equiv.ofBijective φ.edgeMap he := by exact ⟨rfl, rfl⟩
@[simp] theorem ofBijectiveHom_vertEquiv_apply (φ : LabeledGraphHom G H) (hv : Bijective φ.vertMap)
    (he : Bijective φ.edgeMap) (v : V₁) : (ofBijectiveHom φ hv he).vertEquiv v = φ.vertMap v := by
  rfl
@[simp] theorem ofBijectiveHom_edgeEquiv_apply (φ : LabeledGraphHom G H) (hv : Bijective φ.vertMap)
    (he : Bijective φ.edgeMap) (e : E₁) : (ofBijectiveHom φ hv he).edgeEquiv e = φ.edgeMap e := by
  rfl
/-- Construct a `LabeledGraphEquiv` between right-resolving graphs from bijective `vertMap` and
outgoing-label surjectivity. -/
def ofRightResolvingBijective (φ : LabeledGraphHom G H) (hG : G.IsRightResolving)
    (hH : H.IsRightResolving) (hv : Bijective φ.vertMap)
    (hout : ∀ (v : V₁) (e' : E₂), H.src e' = φ.vertMap v →
      ∃ e : E₁, G.src e = v ∧ G.label e = H.label e') : LabeledGraphEquiv G H :=
  ofBijectiveHom φ hv (φ.edgeMap_bijective_of_isRightResolving hG hH hv hout)
theorem ofRightResolvingBijective_def (φ : LabeledGraphHom G H) (hG : G.IsRightResolving)
    (hH : H.IsRightResolving) (hv : Bijective φ.vertMap)
    (hout : ∀ (v : V₁) (e' : E₂), H.src e' = φ.vertMap v →
      ∃ e : E₁, G.src e = v ∧ G.label e = H.label e') : ofRightResolvingBijective φ hG hH hv hout =
      ofBijectiveHom φ hv (φ.edgeMap_bijective_of_isRightResolving hG hH hv hout) := by rfl
private theorem hasNoSinks_imp (e : LabeledGraphEquiv G H) (h : G.HasNoSinks) : H.HasNoSinks :=
  fun v₂ ↦ let ⟨e₁, he₁⟩ := h (e.vertEquiv.symm v₂); ⟨e.edgeEquiv e₁, by simp [he₁]⟩
private theorem hasNoSources_imp (e : LabeledGraphEquiv G H) (h : G.HasNoSources) :
    H.HasNoSources :=
  fun v₂ ↦ let ⟨e₁, he₁⟩ := h (e.vertEquiv.symm v₂); ⟨e.edgeEquiv e₁, by simp [he₁]⟩
/-- Graph isomorphism preserves `HasNoSinks`. -/
theorem hasNoSinks_iff (e : LabeledGraphEquiv G H) : G.HasNoSinks ↔ H.HasNoSinks :=
  ⟨e.hasNoSinks_imp, e.symm.hasNoSinks_imp⟩
/-- Graph isomorphism preserves `HasNoSources`. -/
theorem hasNoSources_iff (e : LabeledGraphEquiv G H) : G.HasNoSources ↔ H.HasNoSources :=
  ⟨e.hasNoSources_imp, e.symm.hasNoSources_imp⟩
/-- Graph isomorphism preserves `IsEssential`. -/
theorem isEssential_iff (e : LabeledGraphEquiv G H) : G.IsEssential ↔ H.IsEssential := by
  rw [LabeledGraph.isEssential_iff, LabeledGraph.isEssential_iff,
    e.hasNoSinks_iff, e.hasNoSources_iff]
/-- Graph isomorphism preserves `IsRightResolving`. -/
theorem isRightResolving_iff (e : LabeledGraphEquiv G H) :
    G.IsRightResolving ↔ H.IsRightResolving :=
  ⟨fun hG e₁ e₂ hs hl ↦ by
    obtain ⟨a, rfl⟩ := e.edgeEquiv.surjective e₁; obtain ⟨b, rfl⟩ := e.edgeEquiv.surjective e₂
    exact congrArg e.edgeEquiv <|
      hG a b (e.vertEquiv.injective (by simpa using hs)) (by simpa using hl),
    fun hH _ _ hs hl ↦ e.edgeEquiv.injective <| hH _ _ (by simp [hs]) (by simp [hl])⟩
end LabeledGraphEquiv
end HomAndEquiv

/-! ### 2. Two-sided & one-sided edge shifts, presented sofic shifts, and ray gluing -/

namespace LabeledGraph
section CombinatorialRays
variable {V : Type u} {E : Type v} {A : Type w}
/-- On a source-free graph, every vertex terminates an admissible left-infinite edge ray. -/
theorem HasNoSources.exists_leftRay_tgt_eq {G : LabeledGraph V E A} (hG : G.HasNoSources) (v : V) :
    ∃ ξ : ℕ → E, G.tgt (ξ 0) = v ∧ ∀ n : ℕ, G.tgt (ξ (n + 1)) = G.src (ξ n) := by
  choose inEdge hin using hG
  let ξ : ℕ → E := fun n ↦ Nat.recOn n (inEdge v) fun _ e ↦ inEdge (G.src e)
  exact ⟨ξ, hin v, fun n ↦ hin (G.src (ξ n))⟩
/-- Glue `z : ℤ → E` on `(-∞, k]` with `γ : ℕ → E` on `[k + 1, ∞)`. -/
def glueRightRay (z : ℤ → E) (k : ℤ) (γ : ℕ → E) (i : ℤ) : E :=
  if i ≤ k then z i else γ (i - (k + 1)).toNat
theorem glueRightRay_def (z : ℤ → E) (k : ℤ) (γ : ℕ → E) (i : ℤ) :
    glueRightRay z k γ i = if i ≤ k then z i else γ (i - (k + 1)).toNat := by rfl
@[simp, grind =] theorem glueRightRay_of_le (z : ℤ → E) {k i : ℤ} (γ : ℕ → E) (hi : i ≤ k) :
    glueRightRay z k γ i = z i := by simp [glueRightRay_def, hi]
@[simp, grind =] theorem glueRightRay_add_one_add_nat (z : ℤ → E) (k : ℤ) (γ : ℕ → E) (n : ℕ) :
    glueRightRay z k γ (k + 1 + (n : ℤ)) = γ n := by
  simp [glueRightRay_def, show ¬ k + 1 + (n : ℤ) ≤ k by omega,
    show k + 1 + (n : ℤ) - (k + 1) = (n : ℤ) by omega]
@[simp] theorem glueRightRay_neg_one_nat (z : ℤ → E) (γ : ℕ → E) (n : ℕ) :
    glueRightRay z (-1) γ (n : ℤ) = γ n := by simpa using glueRightRay_add_one_add_nat z (-1) γ n
end CombinatorialRays
section Shifts
variable {V : Type u} {E : Type v} {A : Type w} [TopologicalSpace E] [DiscreteTopology E]
/-- The **two-sided edge shift** `X_G ⊆ ℤ → E` of admissible bi-infinite edge walks on `G`. -/
def edgeShift (G : LabeledGraph V E A) : Subshift E ℤ := twoSidedEdgeShift G.src G.tgt
theorem edgeShift_def (G : LabeledGraph V E A) : G.edgeShift = twoSidedEdgeShift G.src G.tgt := by
  rfl
@[simp, grind =] theorem mem_edgeShift_iff {G : LabeledGraph V E A} {x : ℤ → E} :
    x ∈ G.edgeShift ↔ ∀ n : ℤ, G.tgt (x n) = G.src (x (n + 1)) := by
  rw [edgeShift_def, mem_twoSidedEdgeShift_iff]
/-- Over a finite inhabited edge set, `G.edgeShift` is a subshift of finite type. -/
theorem edgeShift_isOfFiniteType (G : LabeledGraph V E A) [Finite E] [Inhabited E] :
    G.edgeShift.IsOfFiniteType := by
  rw [edgeShift_def, twoSidedEdgeShift_def]
  exact twoSidedMarkovShift_isOfFiniteType (edgeTransitionMatrix G.src G.tgt)
/-- The **one-sided edge shift** `X_G⁺ ⊆ ℕ → E` of admissible right-infinite edge walks on `G`. -/
def oneSidedShift (G : LabeledGraph V E A) : Subshift E ℕ := oneSidedEdgeShift G.src G.tgt
theorem oneSidedShift_def (G : LabeledGraph V E A) :
    G.oneSidedShift = oneSidedEdgeShift G.src G.tgt := by rfl
@[simp, grind =] theorem mem_oneSidedShift_iff {G : LabeledGraph V E A} {x : ℕ → E} :
    x ∈ G.oneSidedShift ↔ ∀ n : ℕ, G.tgt (x n) = G.src (x (n + 1)) := by
  rw [oneSidedShift_def, mem_oneSidedEdgeShift_iff]
/-- Over a finite inhabited edge set, `G.oneSidedShift` is a subshift of finite type. -/
theorem oneSidedShift_isOfFiniteType (G : LabeledGraph V E A) [Finite E] [Inhabited E] :
    G.oneSidedShift.IsOfFiniteType := by
  rw [oneSidedShift_def, oneSidedEdgeShift_def]
  exact oneSidedMarkovShift_isOfFiniteType (edgeTransitionMatrix G.src G.tgt)
/-- Finite walk extracted from `z ∈ G.edgeShift` starting at coordinate `a : ℤ`. -/
def Walk.ofEdgeShift {G : LabeledGraph V E A} {z : ℤ → E} (hz : z ∈ G.edgeShift)
    (a : ℤ) (n : ℕ) : G.Walk n :=
  ⟨fun i ↦ z (a + (i.val : ℤ)),
    fun i _ ↦ by simpa [Int.add_assoc] using mem_edgeShift_iff.mp hz (a + (i : ℤ))⟩
theorem Walk.ofEdgeShift_def {G : LabeledGraph V E A} {z : ℤ → E} (hz : z ∈ G.edgeShift)
    (a : ℤ) (n : ℕ) : (Walk.ofEdgeShift hz a n).edges = fun i ↦ z (a + (i.val : ℤ)) := by rfl
@[simp, grind =] theorem Walk.edges_ofEdgeShift {G : LabeledGraph V E A} {z : ℤ → E}
    (hz : z ∈ G.edgeShift) (a : ℤ) (n : ℕ) (i : Fin n) :
    (Walk.ofEdgeShift hz a n).edges i = z (a + (i.val : ℤ)) := by rfl
/-- Finite prefix walk extracted from `γ ∈ G.oneSidedShift`. -/
def Walk.ofOneSidedShift {G : LabeledGraph V E A} {γ : ℕ → E} (hγ : γ ∈ G.oneSidedShift)
    (n : ℕ) : G.Walk n := ⟨fun i ↦ γ i.val, fun i _ ↦ mem_oneSidedShift_iff.mp hγ i⟩
theorem Walk.ofOneSidedShift_def {G : LabeledGraph V E A} {γ : ℕ → E} (hγ : γ ∈ G.oneSidedShift)
    (n : ℕ) : (Walk.ofOneSidedShift hγ n).edges = fun i ↦ γ i.val := by rfl
@[simp, grind =] theorem Walk.edges_ofOneSidedShift {G : LabeledGraph V E A} {γ : ℕ → E}
    (hγ : γ ∈ G.oneSidedShift) (n : ℕ) (i : Fin n) :
    (Walk.ofOneSidedShift hγ n).edges i = γ i.val := by rfl
section PresentedShift
variable [Finite E] [TopologicalSpace A] [T2Space A]
/-- The **two-sided subshift presented by `G`** via the `1`-block label code on `G.edgeShift`. -/
def presentedShift (G : LabeledGraph V E A) : Subshift A ℤ :=
  G.edgeShift.imageOfMorphism (fun x ↦ oneBlockCode G.label x.val)
    ((continuous_oneBlockCode_of_discrete G.label).comp continuous_subtypeVal)
    (isShiftEquivariant_iff.mpr fun k x ↦ oneBlockCode_shift G.label k x.val)
theorem presentedShift_def (G : LabeledGraph V E A) : G.presentedShift =
    G.edgeShift.imageOfMorphism (fun x ↦ oneBlockCode G.label x.val)
      ((continuous_oneBlockCode_of_discrete G.label).comp continuous_subtypeVal)
      (isShiftEquivariant_iff.mpr fun k x ↦ oneBlockCode_shift G.label k x.val) := by rfl
@[simp, norm_cast] theorem coe_presentedShift (G : LabeledGraph V E A) :
    ((G.presentedShift : Subshift A ℤ) : Set (ℤ → A)) =
      oneBlockCode G.label '' (G.edgeShift : Set (ℤ → E)) := by
  rw [presentedShift_def, Subshift.coe_imageOfMorphism]
  exact Set.ext fun _ ↦ ⟨fun ⟨x, hx⟩ ↦ ⟨x.val, x.property, hx⟩, fun ⟨x, hx, hy⟩ ↦ ⟨⟨x, hx⟩, hy⟩⟩
@[simp, grind =] theorem mem_presentedShift_iff {G : LabeledGraph V E A} {y : ℤ → A} :
    y ∈ G.presentedShift ↔ ∃ x ∈ G.edgeShift, oneBlockCode G.label x = y := by
  rw [← SetLike.mem_coe, coe_presentedShift, mem_image]; simp only [SetLike.mem_coe]
/-- The `1`-block **label factor map** `G.edgeShift → G.presentedShift`. -/
def labelMap (G : LabeledGraph V E A) (x : G.edgeShift) : G.presentedShift :=
  ⟨oneBlockCode G.label x.val, mem_presentedShift_iff.mpr ⟨x.val, x.property, rfl⟩⟩
theorem labelMap_def (G : LabeledGraph V E A) (x : G.edgeShift) :
    (G.labelMap x : ℤ → A) = oneBlockCode G.label x.val := by rfl
@[simp, grind =] theorem coe_labelMap (G : LabeledGraph V E A) (x : G.edgeShift) :
    ((G.labelMap x : G.presentedShift) : ℤ → A) = oneBlockCode G.label x.val := by rfl
@[simp] theorem coe_labelMap_apply (G : LabeledGraph V E A) (x : G.edgeShift) (n : ℤ) :
    ((G.labelMap x : G.presentedShift) : ℤ → A) n = G.label (x.val n) := by rfl
/-- `G.labelMap` is a factor map from `G.edgeShift` onto `G.presentedShift`. -/
theorem isFactorMap_labelMap (G : LabeledGraph V E A) :
    G.edgeShift.IsFactorMap G.presentedShift G.labelMap :=
  ⟨⟨((continuous_oneBlockCode_of_discrete G.label).comp continuous_subtypeVal).subtype_mk _,
      fun k x ↦ Subtype.ext (oneBlockCode_shift G.label k x.val)⟩,
    fun y ↦ let ⟨x, hx, hy⟩ := mem_presentedShift_iff.mp y.property; ⟨⟨x, hx⟩, Subtype.ext hy⟩⟩
/-- Every two-sided subshift presented by a finite labeled graph is sofic (even when `E = ∅`). -/
theorem presentedShift_isSofic (G : LabeledGraph V E A) : G.presentedShift.IsSofic := by
  by_cases hE : Nonempty E
  · let _ : Inhabited E := Classical.inhabited_of_nonempty hE
    exact G.edgeShift_isOfFiniteType.isSofic.of_isFactorMap G.isFactorMap_labelMap
  · have : IsEmpty E := not_nonempty_iff.mp hE
    have hbot : G.presentedShift = ⊥ := by
      ext y; simp only [mem_presentedShift_iff, Subshift.notMem_bot, iff_false, not_exists]
      exact fun x ↦ isEmptyElim (x 0)
    exact hbot ▸ Subshift.isSofic_bot
end PresentedShift
/-- On a sink-free graph, every vertex initiates an admissible right-infinite edge ray. -/
theorem HasNoSinks.exists_mem_oneSidedShift_src_eq {G : LabeledGraph V E A} (hG : G.HasNoSinks)
    (v : V) : ∃ γ ∈ G.oneSidedShift, G.src (γ 0) = v := by
  choose outEdge hout using hG
  let γ : ℕ → E := fun n ↦ Nat.recOn n (outEdge v) fun _ e ↦ outEdge (G.tgt e)
  exact ⟨γ, mem_oneSidedShift_iff.mpr fun n ↦ (hout (G.tgt (γ n))).symm, hout v⟩
private def glueLeftRightRays (ξ γ : ℕ → E) (n : ℤ) : E :=
  if 0 ≤ n then γ n.toNat else ξ (-1 - n).toNat
private theorem glueLeftRightRays_mem_edgeShift {G : LabeledGraph V E A} {ξ γ : ℕ → E}
    (hξ : ∀ n : ℕ, G.tgt (ξ (n + 1)) = G.src (ξ n)) (hγ : γ ∈ G.oneSidedShift)
    (hjoin : G.tgt (ξ 0) = G.src (γ 0)) : glueLeftRightRays ξ γ ∈ G.edgeShift := by
  rw [mem_edgeShift_iff]; intro n; dsimp only [glueLeftRightRays]
  by_cases hn0 : 0 ≤ n
  · simp only [hn0, show 0 ≤ n + 1 by omega, ↓reduceIte]
    simpa [show (n + 1).toNat = n.toNat + 1 by omega] using mem_oneSidedShift_iff.mp hγ n.toNat
  · by_cases hn1 : n = -1
    · subst hn1; simpa using hjoin
    · simp only [hn0, show ¬ 0 ≤ n + 1 by omega, ↓reduceIte]
      simpa [show (-1 - n).toNat = (-1 - (n + 1)).toNat + 1 by omega] using hξ (-1 - (n + 1)).toNat
/-- On a source-free graph, every `γ ∈ G.oneSidedShift` extends to `z ∈ G.edgeShift` on `[0, ∞)`. -/
theorem HasNoSources.exists_mem_edgeShift_of_mem_oneSidedShift {G : LabeledGraph V E A}
    (hG : G.HasNoSources) {γ : ℕ → E} (hγ : γ ∈ G.oneSidedShift) :
    ∃ z ∈ G.edgeShift, ∀ n : ℕ, z (n : ℤ) = γ n := by
  obtain ⟨ξ, hξ0, hξ⟩ := hG.exists_leftRay_tgt_eq (G.src (γ 0))
  exact ⟨glueLeftRightRays ξ γ, glueLeftRightRays_mem_edgeShift hξ hγ hξ0,
    fun n ↦ by simp [glueLeftRightRays]⟩
/-- On a sink-free graph, every left-infinite walk `ξ` extends to `z ∈ G.edgeShift`. -/
theorem HasNoSinks.exists_mem_edgeShift_extending_left {G : LabeledGraph V E A} (hG : G.HasNoSinks)
    {ξ : ℕ → E} (hξ : ∀ n : ℕ, G.tgt (ξ (n + 1)) = G.src (ξ n)) :
    ∃ z ∈ G.edgeShift, ∀ n : ℕ, z (-1 - (n : ℤ)) = ξ n := by
  obtain ⟨γ, hγ, hγ0⟩ := hG.exists_mem_oneSidedShift_src_eq (G.tgt (ξ 0))
  refine ⟨glueLeftRightRays ξ γ, glueLeftRightRays_mem_edgeShift hξ hγ hγ0.symm, fun n ↦ ?_⟩
  dsimp only [glueLeftRightRays]; split_ifs with h <;> [omega; exact congrArg ξ (by omega)]
/-- Gluing `z ∈ G.edgeShift` up to `k` with `γ ∈ G.oneSidedShift` after `k` stays in `G.edgeShift`
whenever `G.tgt (z k) = G.src (γ 0)`. -/
theorem glueRightRay_mem_edgeShift {G : LabeledGraph V E A} {z : ℤ → E} (hz : z ∈ G.edgeShift)
    {k : ℤ} {γ : ℕ → E} (hγ : γ ∈ G.oneSidedShift) (hcompat : G.tgt (z k) = G.src (γ 0)) :
    glueRightRay z k γ ∈ G.edgeShift := by
  rw [mem_edgeShift_iff]; intro i
  by_cases hi1 : i + 1 ≤ k
  · rw [glueRightRay_of_le _ _ (by omega), glueRightRay_of_le _ _ hi1]
    exact mem_edgeShift_iff.mp hz i
  · by_cases hi0 : i ≤ k
    · obtain rfl : k = i := by omega
      rw [glueRightRay_of_le _ _ le_rfl]; simpa [glueRightRay_def] using hcompat
    · have hsub1 : i + 1 = k + 1 + (((i - (k + 1)).toNat + 1 : ℕ) : ℤ) := by omega
      have hsub0 : i = k + 1 + ((i - (k + 1)).toNat : ℤ) := by omega
      conv_lhs => rw [hsub0, glueRightRay_add_one_add_nat]
      conv_rhs => rw [hsub1, glueRightRay_add_one_add_nat]
      exact mem_oneSidedShift_iff.mp hγ (i - (k + 1)).toNat
/-- On an essential graph, every positive-length walk extends to `G.edgeShift`. -/
theorem IsEssential.exists_mem_edgeShift_extending_walk {G : LabeledGraph V E A}
    (hG : G.IsEssential) {n : ℕ} (w : G.Walk n) (hn : 0 < n) :
    ∃ z ∈ G.edgeShift, ∀ i : Fin n, z (i.val : ℤ) = w.edges i := by
  obtain ⟨γ, hγ, hγ0⟩ := hG.hasNoSinks.exists_mem_oneSidedShift_src_eq (w.tgt hn)
  let γ' : ℕ → E := fun k ↦ if hk : k < n then w.edges ⟨k, hk⟩ else γ (k - n)
  have hγ' : γ' ∈ G.oneSidedShift := mem_oneSidedShift_iff.mpr fun k ↦ by
    dsimp only [γ']; by_cases hk1 : k + 1 < n
    · simp only [show k < n by omega, hk1, ↓reduceDIte]; exact w.adj k hk1
    · by_cases hk0 : k < n
      · obtain rfl : n = k + 1 := by omega
        simpa [hk0, Walk.tgt_apply] using hγ0.symm
      · simp only [hk0, hk1, ↓reduceDIte]
        simpa [show k + 1 - n = k - n + 1 by omega] using mem_oneSidedShift_iff.mp hγ (k - n)
  obtain ⟨z, hz, hzγ'⟩ := hG.hasNoSources.exists_mem_edgeShift_of_mem_oneSidedShift hγ'
  exact ⟨z, hz, fun i ↦ (hzγ' i.val).trans (by simp [γ', i.isLt])⟩
end Shifts
end LabeledGraph
section InducedShiftMaps
variable {V₁ : Type u₁} {E₁ : Type v₁} {V₂ : Type u₂} {E₂ : Type v₂} {A : Type w}
  [TopologicalSpace E₁] [DiscreteTopology E₁] [TopologicalSpace E₂] [DiscreteTopology E₂]
  {G : LabeledGraph V₁ E₁ A} {H : LabeledGraph V₂ E₂ A}
/-- Induced morphism `G.edgeShift → H.edgeShift` associated to a homomorphism `φ`. -/
def LabeledGraphHom.edgeShiftMap (φ : LabeledGraphHom G H) (x : G.edgeShift) : H.edgeShift :=
  ⟨oneBlockCode φ.edgeMap x.val,
    LabeledGraph.mem_edgeShift_iff.mpr fun n ↦ by simp [LabeledGraph.mem_edgeShift_iff.mp
        x.property n]⟩
theorem LabeledGraphHom.edgeShiftMap_def (φ : LabeledGraphHom G H) (x : G.edgeShift) :
    (φ.edgeShiftMap x).val = oneBlockCode φ.edgeMap x.val := by rfl
@[simp, grind =] theorem LabeledGraphHom.coe_edgeShiftMap (φ : LabeledGraphHom G H)
    (x : G.edgeShift) : ((φ.edgeShiftMap x : H.edgeShift) : ℤ → E₂) =
      oneBlockCode φ.edgeMap x.val := by rfl
@[simp] theorem LabeledGraphHom.coe_edgeShiftMap_apply (φ : LabeledGraphHom G H)
    (x : G.edgeShift) (n : ℤ) : ((φ.edgeShiftMap x : H.edgeShift) : ℤ → E₂) n =
      φ.edgeMap (x.val n) := by rfl
/-- `φ.edgeShiftMap` is a morphism of subshifts. -/
theorem LabeledGraphHom.isMorphism_edgeShiftMap (φ : LabeledGraphHom G H) :
    G.edgeShift.IsMorphism H.edgeShift φ.edgeShiftMap :=
  ⟨((continuous_oneBlockCode_of_discrete φ.edgeMap).comp continuous_subtypeVal).subtype_mk _,
    fun k x ↦ Subtype.ext (oneBlockCode_shift φ.edgeMap k x.val)⟩
/-- `φ.edgeShiftMap` intertwines `1`-block edge labelings. -/
theorem LabeledGraphHom.oneBlockCode_label_edgeShiftMap (φ : LabeledGraphHom G H)
    (x : G.edgeShift) : oneBlockCode H.label (φ.edgeShiftMap x).val =
        oneBlockCode G.label x.val := by
  ext n; simp
/-- Every homomorphism `G → H` induces `G.presentedShift ≤ H.presentedShift`. -/
theorem LabeledGraphHom.presentedShift_le (φ : LabeledGraphHom G H) [Finite E₁] [Finite E₂]
    [TopologicalSpace A] [T2Space A] : G.presentedShift ≤ H.presentedShift := fun _ hy ↦ by
  obtain ⟨x, hx, rfl⟩ := LabeledGraph.mem_presentedShift_iff.mp hy
  exact LabeledGraph.mem_presentedShift_iff.mpr
    ⟨(φ.edgeShiftMap ⟨x, hx⟩).val,
        (φ.edgeShiftMap ⟨x, hx⟩).property, φ.oneBlockCode_label_edgeShiftMap _⟩
/-- Topological conjugacy `G.edgeShift ≃ H.edgeShift` induced by a graph isomorphism `e`. -/
def LabeledGraphEquiv.edgeShiftEquiv (e : LabeledGraphEquiv G H) :
    SubshiftEquiv G.edgeShift H.edgeShift :=
  SubshiftEquiv.ofEquiv
    ⟨e.toHom.edgeShiftMap, e.symm.toHom.edgeShiftMap,
      fun x ↦ Subtype.ext <| funext fun n ↦ e.edgeEquiv.symm_apply_apply (x.val n),
      fun y ↦ Subtype.ext <| funext fun n ↦ e.edgeEquiv.apply_symm_apply (y.val n)⟩
    e.toHom.isMorphism_edgeShiftMap.1 e.symm.toHom.isMorphism_edgeShiftMap.1
    e.toHom.isMorphism_edgeShiftMap.2
theorem LabeledGraphEquiv.edgeShiftEquiv_def (e : LabeledGraphEquiv G H) (x : G.edgeShift) :
    e.edgeShiftEquiv x = e.toHom.edgeShiftMap x := by rfl
@[simp, grind =] theorem LabeledGraphEquiv.coe_edgeShiftEquiv (e : LabeledGraphEquiv G H)
    (x : G.edgeShift) : ((e.edgeShiftEquiv x : H.edgeShift) : ℤ → E₂) =
      oneBlockCode e.edgeEquiv x.val := by rfl
/-- `e.edgeShiftEquiv` intertwines `1`-block edge labelings. -/
theorem LabeledGraphEquiv.oneBlockCode_label_edgeShiftEquiv (e : LabeledGraphEquiv G H)
    (x : G.edgeShift) : oneBlockCode H.label (e.edgeShiftEquiv x).val =
        oneBlockCode G.label x.val :=
  e.toHom.oneBlockCode_label_edgeShiftMap x
/-- Isomorphic finite labeled graphs present the exact same two-sided sofic shift. -/
theorem LabeledGraphEquiv.presentedShift_eq (e : LabeledGraphEquiv G H) [Finite E₁] [Finite E₂]
    [TopologicalSpace A] [T2Space A] : G.presentedShift = H.presentedShift :=
  le_antisymm e.toHom.presentedShift_le e.symm.toHom.presentedShift_le
end InducedShiftMaps

/-! ### 3. Hereditary subgraphs and essential trimming -/

namespace LabeledGraph
section HereditaryAndTrim
variable {V : Type u} {E : Type v} {A : Type w}
/-- A subset `U : Set V` is **hereditary** if every edge from `U` lands in `U`. -/
def IsHereditarySet (G : LabeledGraph V E A) (U : Set V) : Prop :=
  ∀ e : E, G.src e ∈ U → G.tgt e ∈ U
theorem isHereditarySet_def (G : LabeledGraph V E A) (U : Set V) :
    G.IsHereditarySet U = ∀ e : E, G.src e ∈ U → G.tgt e ∈ U := by rfl
@[grind =] theorem isHereditarySet_iff {G : LabeledGraph V E A} {U : Set V} :
    G.IsHereditarySet U ↔ ∀ e : E, G.src e ∈ U → G.tgt e ∈ U := by rfl
/-- Induced subgraph of `G` on `U : Set V`, retaining edges with both endpoints in `U`. -/
def hereditarySubgraph (G : LabeledGraph V E A) (U : Set V) :
    LabeledGraph U {e : E // G.src e ∈ U ∧ G.tgt e ∈ U} A :=
  ⟨fun e ↦ ⟨G.src e.val, e.property.1⟩, fun e ↦ ⟨G.tgt e.val, e.property.2⟩, fun e ↦ G.label e.val⟩
theorem hereditarySubgraph_def (G : LabeledGraph V E A) (U : Set V) : G.hereditarySubgraph U =
    ⟨fun e ↦ ⟨G.src e.val, e.property.1⟩, fun e ↦ ⟨G.tgt e.val, e.property.2⟩, fun e ↦ G.label
        e.val⟩ := by rfl
@[simp, grind =] theorem coe_hereditarySubgraph_src (G : LabeledGraph V E A) (U : Set V)
    (e : {e : E // G.src e ∈ U ∧
        G.tgt e ∈ U}) : ((G.hereditarySubgraph U).src e).val = G.src e.val :=
  by rfl
@[simp, grind =] theorem coe_hereditarySubgraph_tgt (G : LabeledGraph V E A) (U : Set V)
    (e : {e : E // G.src e ∈ U ∧
        G.tgt e ∈ U}) : ((G.hereditarySubgraph U).tgt e).val = G.tgt e.val :=
  by rfl
@[simp, grind =] theorem hereditarySubgraph_label (G : LabeledGraph V E A) (U : Set V)
    (e : {e : E // G.src e ∈ U ∧ G.tgt e ∈ U}) : (G.hereditarySubgraph U).label e = G.label e.val :=
  by rfl
/-- Canonical inclusion homomorphism from `G.hereditarySubgraph U` into `G`. -/
def hereditarySubgraphInclusion (G : LabeledGraph V E A) (U : Set V) :
    LabeledGraphHom (G.hereditarySubgraph U) G :=
  ⟨Subtype.val, Subtype.val, fun _ ↦ by rfl, fun _ ↦ by rfl, fun _ ↦ by rfl⟩
theorem hereditarySubgraphInclusion_def (G : LabeledGraph V E A) (U : Set V) :
    (G.hereditarySubgraphInclusion U).vertMap = Subtype.val ∧
      (G.hereditarySubgraphInclusion U).edgeMap = Subtype.val := by exact ⟨rfl, rfl⟩
/-- Any induced subgraph of a right-resolving graph is right-resolving. -/
theorem IsRightResolving.hereditarySubgraph {G : LabeledGraph V E A} (hG : G.IsRightResolving)
    (U : Set V) : (G.hereditarySubgraph U).IsRightResolving :=
  fun e₁ e₂ hs hl ↦ Subtype.ext <| hG e₁.val e₂.val (congrArg Subtype.val hs) hl
/-- A hereditary induced subgraph of a sink-free graph has no sinks. -/
theorem IsHereditarySet.hereditarySubgraph_hasNoSinks {G : LabeledGraph V E A} {U : Set V}
    (hU : G.IsHereditarySet U) (hG : G.HasNoSinks) : (G.hereditarySubgraph U).HasNoSinks :=
  fun ⟨u, hu⟩ ↦ let ⟨e, he⟩ := hG u; ⟨⟨e, he.symm ▸ hu, hU e (he.symm ▸ hu)⟩, Subtype.ext he⟩
section Trim
variable [TopologicalSpace E] [DiscreteTopology E]
/-- The **essential trim** of `G`, retaining vertices and edges on bi-infinite walks in `X_G`. -/
def trim (G : LabeledGraph V E A) :
    LabeledGraph {v : V // ∃ x ∈ G.edgeShift, G.src (x 0) = v}
      {e : E // ∃ x ∈ G.edgeShift, x 0 = e} A where
  src e := ⟨G.src e.val, let ⟨x, hx, hx0⟩ := e.property; ⟨x, hx, hx0 ▸ rfl⟩⟩
  tgt e := ⟨G.tgt e.val, let ⟨x, hx, hx0⟩ := e.property;
    ⟨shift 1 x, G.edgeShift.mapsTo 1 hx,
      by simpa [shift_apply] using (hx0 ▸ mem_edgeShift_iff.mp hx 0).symm⟩⟩
  label e := G.label e.val
theorem trim_def (G : LabeledGraph V E A) : G.trim.label = (fun e ↦ G.label e.val) ∧
    (∀ e, (G.trim.src e).val = G.src e.val) ∧ (∀ e, (G.trim.tgt e).val = G.tgt e.val) := by
  exact ⟨rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp, grind =] theorem coe_trim_src (G : LabeledGraph V E A)
    (e : {e : E // ∃ x ∈ G.edgeShift, x 0 = e}) : (G.trim.src e).val = G.src e.val := by rfl
@[simp, grind =] theorem coe_trim_tgt (G : LabeledGraph V E A)
    (e : {e : E // ∃ x ∈ G.edgeShift, x 0 = e}) : (G.trim.tgt e).val = G.tgt e.val := by rfl
@[simp, grind =] theorem trim_label (G : LabeledGraph V E A)
    (e : {e : E // ∃ x ∈ G.edgeShift, x 0 = e}) : G.trim.label e = G.label e.val := by rfl
/-- Canonical inclusion homomorphism from `G.trim` into `G`. -/
def trimInclusion (G : LabeledGraph V E A) : LabeledGraphHom G.trim G :=
  ⟨Subtype.val, Subtype.val, fun _ ↦ by rfl, fun _ ↦ by rfl, fun _ ↦ by rfl⟩
theorem trimInclusion_def (G : LabeledGraph V E A) :
    G.trimInclusion.vertMap = Subtype.val ∧ G.trimInclusion.edgeMap = Subtype.val := by
  exact ⟨rfl, rfl⟩
/-- `G.trim` is always essential, for every labeled graph `G`. -/
theorem trim_isEssential (G : LabeledGraph V E A) : G.trim.IsEssential := by
  refine ⟨fun ⟨v, x, hx, hxv⟩ ↦ ⟨⟨x 0, x, hx, rfl⟩, Subtype.ext hxv⟩,
    fun ⟨v, x, hx, hxv⟩ ↦ ⟨⟨x (-1), shift (-1) x, G.edgeShift.mapsTo (-1) hx, by simp⟩,
      Subtype.ext ?_⟩⟩
  have hstep := mem_edgeShift_iff.mp hx (-1)
  rw [show (-1 : ℤ) + 1 = 0 by omega] at hstep; exact hstep.trans hxv
/-- Trimming preserves `IsRightResolving`. -/
theorem IsRightResolving.trim {G : LabeledGraph V E A} (hG : G.IsRightResolving) :
    G.trim.IsRightResolving :=
  fun e₁ e₂ hs hl ↦ Subtype.ext <| hG e₁.val e₂.val (congrArg Subtype.val hs) hl
/-- Topological conjugacy `G.trim.edgeShift ≃ G.edgeShift` induced by edge inclusion. -/
def trimEdgeEquiv (G : LabeledGraph V E A) : SubshiftEquiv G.trim.edgeShift G.edgeShift :=
  SubshiftEquiv.ofEquiv
    ⟨G.trimInclusion.edgeShiftMap,
      fun y ↦ ⟨fun n ↦ ⟨y.val n, shift n y.val, G.edgeShift.mapsTo n y.property, by simp⟩,
        mem_edgeShift_iff.mpr fun n ↦ Subtype.ext (mem_edgeShift_iff.mp y.property n)⟩,
      fun _ ↦ Subtype.ext <| funext fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
    G.trimInclusion.isMorphism_edgeShiftMap.1
    ((continuous_pi fun n ↦
      ((continuous_apply n).comp continuous_subtypeVal).subtype_mk _).subtype_mk _)
    G.trimInclusion.isMorphism_edgeShiftMap.2
theorem trimEdgeEquiv_def (G : LabeledGraph V E A) (x : G.trim.edgeShift) :
    G.trimEdgeEquiv x = G.trimInclusion.edgeShiftMap x := by rfl
@[simp, grind =] theorem coe_trimEdgeEquiv_apply (G : LabeledGraph V E A) (x : G.trim.edgeShift)
    (n : ℤ) : ((G.trimEdgeEquiv x : G.edgeShift) : ℤ → E) n = (x.val n).val := by rfl
@[simp, grind =] theorem coe_trimEdgeEquiv_symm_apply (G : LabeledGraph V E A) (y : G.edgeShift)
    (n : ℤ) : ((G.trimEdgeEquiv.symm y).val n).val = y.val n := by rfl
/-- `G.trimEdgeEquiv` intertwines `1`-block edge labelings. -/
theorem oneBlockCode_label_trimEdgeEquiv (G : LabeledGraph V E A) (x : G.trim.edgeShift) :
    oneBlockCode G.label (G.trimEdgeEquiv x).val = oneBlockCode G.trim.label x.val :=
  G.trimInclusion.oneBlockCode_label_edgeShiftMap x
/-- Trimming preserves the presented two-sided sofic shift. -/
@[simp] theorem trim_presentedShift (G : LabeledGraph V E A) [Finite E] [TopologicalSpace A]
    [T2Space A] : G.trim.presentedShift = G.presentedShift := by
  ext y; rw [mem_presentedShift_iff, mem_presentedShift_iff]
  refine ⟨fun ⟨x, hx, hy⟩ ↦ ⟨(G.trimEdgeEquiv ⟨x, hx⟩).val, (G.trimEdgeEquiv ⟨x, hx⟩).property,
      (G.oneBlockCode_label_trimEdgeEquiv ⟨x, hx⟩).trans hy⟩,
    fun ⟨z, hz, hy⟩ ↦ ⟨(G.trimEdgeEquiv.symm ⟨z, hz⟩).val, (G.trimEdgeEquiv.symm ⟨z, hz⟩).property,
      funext fun n ↦ by
        rw [oneBlockCode_apply, trim_label, coe_trimEdgeEquiv_symm_apply]; exact congrFun hy n⟩⟩
end Trim
end HereditaryAndTrim
end LabeledGraph

/-! ### 4. Vertex-pair Markov graphs and the Weiss--Lind--Marcus presentation theorem -/

section WeissPresentation
/-- Edge-labeled graph associated to `M : Matrix Q Q ℕ` and state labeling `lbl : Q → A`. -/
def markovGraph {Q : Type u} {A : Type w} (M : Matrix Q Q ℕ) (lbl : Q → A) :
    LabeledGraph Q {p : Q × Q // M p.1 p.2 = 1} A :=
  ⟨fun p ↦ p.val.1, fun p ↦ p.val.2, fun p ↦ lbl p.val.1⟩
theorem markovGraph_def {Q : Type u} {A : Type w} (M : Matrix Q Q ℕ) (lbl : Q → A) :
    markovGraph M lbl = ⟨fun p ↦ p.val.1, fun p ↦ p.val.2, fun p ↦ lbl p.val.1⟩ := by rfl
@[simp] theorem markovGraph_src {Q : Type u} {A : Type w} (M : Matrix Q Q ℕ) (lbl : Q → A)
    (p : {p : Q × Q // M p.1 p.2 = 1}) : (markovGraph M lbl).src p = p.val.1 := by rfl
@[simp] theorem markovGraph_tgt {Q : Type u} {A : Type w} (M : Matrix Q Q ℕ) (lbl : Q → A)
    (p : {p : Q × Q // M p.1 p.2 = 1}) : (markovGraph M lbl).tgt p = p.val.2 := by rfl
@[simp] theorem markovGraph_label {Q : Type u} {A : Type w} (M : Matrix Q Q ℕ) (lbl : Q → A)
    (p : {p : Q × Q // M p.1 p.2 = 1}) : (markovGraph M lbl).label p = lbl p.val.1 := by rfl
/-- Topological conjugacy between `twoSidedMarkovShift M` and `(markovGraph M lbl).edgeShift`. -/
def markovGraphEdgeEquiv {Q : Type u} {A : Type w} [TopologicalSpace Q] [DiscreteTopology Q]
    (M : Matrix Q Q ℕ) (lbl : Q → A) :
    SubshiftEquiv (twoSidedMarkovShift M) (markovGraph M lbl).edgeShift :=
  SubshiftEquiv.ofEquiv
    ⟨fun ω ↦ ⟨fun n ↦ ⟨(ω.val n, ω.val (n + 1)), mem_twoSidedMarkovShift_iff.mp ω.property n⟩,
        LabeledGraph.mem_edgeShift_iff.mpr fun _ ↦ rfl⟩,
      fun ξ ↦ ⟨fun n ↦ (ξ.val n).val.1, mem_twoSidedMarkovShift_iff.mpr fun n ↦ by
        have hstep : (ξ.val n).val.2 = (ξ.val (n + 1)).val.1 :=
            LabeledGraph.mem_edgeShift_iff.mp ξ.property n
        rw [← hstep]; exact (ξ.val n).property⟩,
      fun _ ↦ Subtype.ext rfl,
      fun ξ ↦ Subtype.ext <| funext fun n ↦ Subtype.ext <|
        Prod.ext rfl (LabeledGraph.mem_edgeShift_iff.mp ξ.property n).symm⟩
    ((continuous_pi fun n ↦ (((continuous_apply n).comp continuous_subtypeVal).prodMk
      ((continuous_apply (n + 1)).comp continuous_subtypeVal)).subtype_mk _).subtype_mk _)
    ((continuous_pi fun n ↦ continuous_fst.comp (continuous_subtypeVal.comp
      ((continuous_apply n).comp continuous_subtypeVal))).subtype_mk _)
    (fun k ω ↦ Subtype.ext <| funext fun n ↦ Subtype.ext <|
      Prod.ext rfl (congrArg ω.val (Int.add_assoc k n 1).symm))
theorem markovGraphEdgeEquiv_def {Q : Type u} {A : Type w} [TopologicalSpace Q]
    [DiscreteTopology Q] (M : Matrix Q Q ℕ) (lbl : Q → A) (ω : twoSidedMarkovShift M) (n : ℤ) :
    ((markovGraphEdgeEquiv M lbl ω).val n).val = (ω.val n, ω.val (n + 1)) := by rfl
@[simp, grind =] theorem oneBlockCode_label_markovGraphEdgeEquiv {Q : Type u} {A : Type w}
    [TopologicalSpace Q] [DiscreteTopology Q] (M : Matrix Q Q ℕ) (lbl : Q → A)
    (ω : twoSidedMarkovShift M) :
    oneBlockCode (markovGraph M lbl).label (markovGraphEdgeEquiv M lbl ω).val =
      oneBlockCode lbl ω.val := by rfl
/-- **Two-Sided Weiss--Lind--Marcus Presentation Theorem**: every factor map `π : X → Y` out of a
two-sided SFT `X` over a finite discrete alphabet `B` into a subshift `Y` over a discrete alphabet
`A` factors through `ψ : SubshiftEquiv X G.edgeShift` for an essential finite labeled graph `G`. -/
theorem exists_labeledGraph_presentation_of_sft_factor {B : Type u} {A : Type w}
    [TopologicalSpace B] [DiscreteTopology B] [Finite B] [Inhabited B]
    [TopologicalSpace A] [DiscreteTopology A] {X : Subshift B ℤ} (hX : X.IsOfFiniteType)
    {Y : Subshift A ℤ} {π : X → Y} (hπ : X.IsFactorMap Y π) :
    ∃ (V E : Type u) (_ : Finite V) (_ : Finite E) (_ : TopologicalSpace E) (_ : DiscreteTopology E)
      (G : LabeledGraph V E A) (ψ : SubshiftEquiv X G.edgeShift),
      G.IsEssential ∧ G.presentedShift = Y ∧
        ∀ x : X, oneBlockCode G.label (ψ x).val = (π x).val := by
  by_cases hXne : (X : Set (ℤ → B)).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hXne; have _ : Nonempty A := ⟨(π ⟨x₀, hx₀⟩).val 0⟩
    obtain ⟨U, f, hf⟩ := (X.isMorphism_iff_exists_slidingBlockCode Y π).mp hπ.1
    obtain ⟨W, F, hFW, hXF⟩ := hX.exists_hasWindow
    let K : ℕ := max (U.sup Int.natAbs) (W.sup Int.natAbs) + 1
    let N : ℕ := 2 * K; have hN : 0 < N := by omega
    have hU_lt : ∀ u : U, 0 ≤ (K : ℤ) + u.val ∧ ((K : ℤ) + u.val).toNat < N := fun u ↦ by
      have := (Finset.le_sup (f :=
          Int.natAbs) u.property).trans (le_max_left _ (W.sup Int.natAbs)); omega
    have hW_sub : ∀ p ∈ F, ∀ h ∈ p.support, -(K : ℤ) ≤ h ∧ h ≤ (K : ℤ) := fun p hp h hh ↦ by
      have := (Finset.le_sup (f := Int.natAbs) (hFW p hp hh)).trans
        (le_max_right (U.sup Int.natAbs) _); omega
    let shiftPat : Pattern B ℤ → Pattern B ℤ := fun p ↦
      ⟨fun z ↦ p.config (z - (K : ℤ)),
       p.support.map ⟨fun z ↦ z + (K : ℤ), add_left_injective (K : ℤ)⟩,
       fun z hz ↦ p.condition (z - (K : ℤ)) fun hm ↦
         hz (Finset.mem_map.mpr ⟨z - (K : ℤ), hm, by dsimp; omega⟩)⟩
    let F' : Set (Pattern B ℤ) := shiftPat '' F
    have hF'_supp : ∀ q ∈ F', q.support ⊆ Finset.Icc 0 (N : ℤ) := by
      rintro _ ⟨p, hp, rfl⟩ z hz; rcases Finset.mem_map.mp hz with ⟨h, hh, rfl⟩
      obtain ⟨_, _⟩ := hW_sub p hp h hh; exact Finset.mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩
    have hforb_eq : X = Subshift.ofForbidden F' := by
      rw [hXF]; ext x; simp only [Subshift.mem_ofForbidden_iff, F', mem_image, forall_exists_index,
        and_imp, forall_apply_eq_imp_iff₂]
      refine ⟨fun hx p hp n hoc ↦ hx p hp (n + (K : ℤ)) (Pattern.occursInAt_iff.mpr fun h hh ↦ ?_),
        fun hx p hp n hoc ↦ hx p hp (n - (K : ℤ)) (Pattern.occursInAt_iff.mpr fun z hz ↦ ?_)⟩
      · have hv := Pattern.occursInAt_iff.mp hoc (h + (K : ℤ)) (Finset.mem_map.mpr ⟨h, hh, rfl⟩)
        dsimp only [shiftPat, Function.Embedding.coeFn_mk] at hv
        rwa [show n + (h + (K : ℤ)) = n + (K : ℤ) + h by omega,
          show h + (K : ℤ) - (K : ℤ) = h by omega] at hv
      · rcases Finset.mem_map.mp hz with ⟨h, hh, rfl⟩
        simpa [shiftPat, show n - (K : ℤ) + (h + (K : ℤ)) = n + h by omega] using
          Pattern.occursInAt_iff.mp hoc h hh
    let M : Matrix (Fin N → B) (Fin N → B) ℕ := twoSidedSftMarkovMatrix hN F'
    have hhb_eq : X.twoSidedHigherBlock hN = twoSidedMarkovShift M :=
      hforb_eq ▸ twoSidedHigherBlock_ofForbidden_eq_twoSidedMarkovShift hN hF'_supp
    let shiftNegK : SubshiftEquiv X X := SubshiftEquiv.ofEquiv
      ⟨X.restrictShift (-(K : ℤ)), X.restrictShift (K : ℤ),
        fun x ↦ by rw [← X.restrictShift_add]; simp, fun x ↦ by rw [← X.restrictShift_add]; simp⟩
      (X.continuous_restrictShift _) (X.continuous_restrictShift _)
      (fun k x ↦ by
        change X.restrictShift (-(K : ℤ)) (X.restrictShift k x) =
          X.restrictShift k (X.restrictShift (-(K : ℤ)) x)
        rw [← X.restrictShift_add, ← X.restrictShift_add, Int.add_comm])
    let hbEquiv : SubshiftEquiv X (twoSidedMarkovShift M) := shiftNegK.trans
      ⟨(X.twoSidedHigherBlockHomeomorph hN).trans
          (Homeomorph.setCongr (congrArg SetLike.coe hhb_eq)),
        fun k x ↦ Subtype.ext <| funext fun n ↦ funext fun i ↦
          congrArg (fun z : X.twoSidedHigherBlock hN ↦ z.val n i)
            (X.twoSidedHigherBlockHomeomorph_restrictShift hN k x)⟩
    let lbl : (Fin N → B) → A := fun q ↦ f fun u : U ↦ q ⟨((K : ℤ) + u.val).toNat, (hU_lt u).2⟩
    let G₀ := markovGraph M lbl; let G := G₀.trim
    let ψ : SubshiftEquiv X G.edgeShift :=
      hbEquiv.trans ((markovGraphEdgeEquiv M lbl).trans G₀.trimEdgeEquiv.symm)
    have hcode : ∀ x : X, oneBlockCode G.label (ψ x).val = (π x).val := fun x ↦ by
      have h1 : oneBlockCode G.label (ψ x).val =
          oneBlockCode G₀.label (markovGraphEdgeEquiv M lbl (hbEquiv x)).val := by
        have htr := G₀.oneBlockCode_label_trimEdgeEquiv
          (G₀.trimEdgeEquiv.symm (markovGraphEdgeEquiv M lbl (hbEquiv x)))
        rw [G₀.trimEdgeEquiv.apply_symm_apply] at htr; exact htr.symm
      rw [h1, oneBlockCode_label_markovGraphEdgeEquiv, hf x]
      ext n; simp only [oneBlockCode_apply, slidingBlockCode_apply, lbl]; congr 1; ext u
      have hval : (hbEquiv x).val n ⟨((K : ℤ) + u.val).toNat, (hU_lt u).2⟩ =
          x.val (-(K : ℤ) + (n + (((K : ℤ) + u.val).toNat : ℤ))) := by
        change ((X.twoSidedHigherBlockHomeomorph hN (X.restrictShift (-(K : ℤ)) x)).val n _) = _
        rw [Subshift.coe_twoSidedHigherBlockHomeomorph_apply, twoSidedHigherBlockMap_apply,
          Subshift.coe_restrictShift, shift_apply]
      rw [hval, Int.toNat_of_nonneg (hU_lt u).1]; exact congrArg x.val (by omega)
    refine ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance, G, ψ,
      G₀.trim_isEssential, ?_, hcode⟩
    ext y; rw [LabeledGraph.mem_presentedShift_iff]
    refine ⟨fun ⟨ξ, hξ, hy⟩ ↦ ?_, fun hy ↦ let ⟨x, hx⟩ := hπ.2 ⟨y, hy⟩;
      ⟨(ψ x).val, (ψ x).property, (hcode x).trans (congrArg Subtype.val hx)⟩⟩
    let x := ψ.symm ⟨ξ, hξ⟩
    have hψx : (ψ x).val = ξ := congrArg Subtype.val (ψ.apply_symm_apply ⟨ξ, hξ⟩)
    rw [← hy, ← hψx, hcode x]; exact (π x).property
  · rw [not_nonempty_iff_eq_empty] at hXne
    have _ : IsEmpty X := ⟨fun x ↦ by rw [← mem_empty_iff_false, ← hXne]; exact x.property⟩
    let G : LabeledGraph PEmpty.{u + 1} PEmpty.{u + 1} A := ⟨PEmpty.elim, PEmpty.elim, PEmpty.elim⟩
    have _ : IsEmpty G.edgeShift := ⟨fun ξ ↦ PEmpty.elim (ξ.val 0)⟩
    refine ⟨PEmpty.{u + 1}, PEmpty.{u + 1}, inferInstance, inferInstance, inferInstance,
      inferInstance, G, SubshiftEquiv.ofEquiv (Equiv.equivOfIsEmpty X G.edgeShift)
        (continuous_iff_continuousAt.mpr isEmptyElim) (continuous_iff_continuousAt.mpr isEmptyElim)
        (fun _ ↦ isEmptyElim), ⟨fun v ↦ v.elim, fun v ↦ v.elim⟩, ?_, isEmptyElim⟩
    ext y; refine ⟨fun hy ↦ let ⟨ξ, _, _⟩ := LabeledGraph.mem_presentedShift_iff.mp hy;
      PEmpty.elim (ξ 0), fun hy ↦ let ⟨x, _⟩ := hπ.2 ⟨y, hy⟩; isEmptyElim x⟩
/-- A two-sided subshift over a discrete alphabet is sofic iff it is presented by an essential
finite labeled directed multigraph. -/
theorem Subshift.isSofic_iff_exists_essential_labeledGraph {A : Type u}
    [TopologicalSpace A] [DiscreteTopology A] {Y : Subshift A ℤ} :
    Y.IsSofic ↔ ∃ (V E : Type u) (_ : Finite V) (_ : Finite E) (_ : TopologicalSpace E)
      (_ : DiscreteTopology E) (G : LabeledGraph V E A), G.IsEssential ∧ G.presentedShift = Y := by
  refine ⟨fun ⟨B, _, _, _, _, X, π, hX, hπ⟩ ↦ ?_,
    fun ⟨_, _, _, _, _, _, G, _, hGY⟩ ↦ hGY ▸ G.presentedShift_isSofic⟩
  obtain ⟨V, E, fV, fE, tE, dE, G, _, hess, hGY, _⟩ :=
    exists_labeledGraph_presentation_of_sft_factor hX hπ
  exact ⟨V, E, fV, fE, tE, dE, G, hess, hGY⟩
end WeissPresentation

/-! ### 5. Two-sided languages, irreducibility, left quotients, and follower/predecessor sets -/

section LanguageAndIrreducibility
section BiLanguage
variable {A : Type*}
private theorem eq_getElem_of_ofFn_eq {y : ℤ → A} {w : List A}
    (h : List.ofFn (fun i : Fin w.length ↦ y (i.val : ℤ)) = w) (k : ℕ) (hk : k < w.length) :
    y (k : ℤ) = w[k] := by simpa [hk] using congrArg (fun l : List A ↦ l[k]?) h
/-- The **two-sided language** of finite words occurring at `[0, |w|)` in `Y : Set (ℤ → A)`. -/
def biLanguage (Y : Set (ℤ → A)) : Set (List A) :=
  {w : List A | ∃ y ∈ Y, List.ofFn (fun i : Fin w.length ↦ y (i.val : ℤ)) = w}
theorem biLanguage_def (Y : Set (ℤ → A)) :
    biLanguage Y = {w : List A | ∃ y ∈ Y, List.ofFn (fun i : Fin w.length ↦ y (i.val : ℤ)) =
        w} := by
  rfl
@[simp, grind =] theorem mem_biLanguage_iff {Y : Set (ℤ → A)} {w : List A} :
    w ∈ biLanguage Y ↔ ∃ y ∈ Y, List.ofFn (fun i : Fin w.length ↦ y (i.val : ℤ)) = w := by rfl
@[simp] theorem biLanguage_empty : biLanguage (∅ : Set (ℤ → A)) = ∅ := by ext w; simp
/-- The empty word lies in `biLanguage Y` iff `Y` is nonempty. -/
theorem nil_mem_biLanguage_iff {Y : Set (ℤ → A)} : [] ∈ biLanguage Y ↔ Y.Nonempty := by
  simp [Set.Nonempty]
/-- Monotonicity of `biLanguage`. -/
theorem biLanguage_mono {Y₁ Y₂ : Set (ℤ → A)} (h : Y₁ ⊆ Y₂) : biLanguage Y₁ ⊆ biLanguage Y₂ :=
  fun _ ⟨y, hy, hw⟩ ↦ ⟨y, h hy, hw⟩
/-- For shift-invariant `Y`, `w ∈ biLanguage Y` iff `w` occurs at some offset `k : ℤ`. -/
theorem mem_biLanguage_iff_exists_int_shift {Y : Set (ℤ → A)}
    (hinv : ∀ k : ℤ, MapsTo (shift k) Y Y) {w : List A} :
    w ∈ biLanguage Y ↔
      ∃ y ∈ Y, ∃ k : ℤ, List.ofFn (fun i : Fin w.length ↦ y (k + (i.val : ℤ))) = w :=
  ⟨fun ⟨y, hy, hw⟩ ↦ ⟨y, hy, 0, by simpa using hw⟩,
    fun ⟨y, hy, k, hw⟩ ↦ ⟨shift k y, hinv k hy, hw⟩⟩
/-- On an essential finite labeled graph, nonempty words in `biLanguage G.presentedShift` are
precisely labels of finite walks in `G`. -/
theorem LabeledGraph.IsEssential.mem_biLanguage_presentedShift_iff_of_ne_nil
    {V : Type u} {E : Type v} [TopologicalSpace E] [DiscreteTopology E] [Finite E]
    [TopologicalSpace A] [T2Space A] {G : LabeledGraph V E A} (hG : G.IsEssential)
    {u : List A} (hu : u ≠ []) :
    u ∈ biLanguage (G.presentedShift : Set (ℤ → A)) ↔ ∃ w : G.Walk u.length, w.label = u := by
  refine ⟨fun ⟨y, hy, hyu⟩ ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
  · obtain ⟨z, hz, rfl⟩ := LabeledGraph.mem_presentedShift_iff.mp hy
    exact ⟨LabeledGraph.Walk.ofEdgeShift hz 0 u.length,
      by simpa [LabeledGraph.Walk.label_def] using hyu⟩
  · obtain ⟨z, hz, hzw⟩ := hG.exists_mem_edgeShift_extending_walk w (List.length_pos_iff.mpr hu)
    exact ⟨oneBlockCode G.label z, LabeledGraph.mem_presentedShift_iff.mpr ⟨z, hz, rfl⟩,
      by simpa [LabeledGraph.Walk.label_def, hzw] using hw⟩
end BiLanguage
section SubshiftLanguageAndIrreducibility
variable {A : Type*} [TopologicalSpace A]
/-- Inclusion of two-sided subshifts is equivalent to inclusion of their languages. -/
theorem Subshift.le_iff_biLanguage_subset {Y₁ Y₂ : Subshift A ℤ} :
    Y₁ ≤ Y₂ ↔ biLanguage (Y₁ : Set (ℤ → A)) ⊆ biLanguage (Y₂ : Set (ℤ → A)) := by
  refine ⟨fun h ↦ biLanguage_mono h, fun h y hy ↦ ?_⟩
  have hcl : IsClosed (Y₂ : Set (ℤ → A)) := Y₂.isClosed
  rw [← SetLike.mem_coe, ← hcl.closure_eq, mem_closure_iff]
  intro W hW hyW; obtain ⟨I, u, hu, hpi⟩ := isOpen_pi_iff.mp hW y hyW
  let L : ℕ := I.sup Int.natAbs
  let w : List A := List.ofFn fun j : Fin (2 * L + 1) ↦ y (-(L : ℤ) + (j.val : ℤ))
  obtain ⟨z₀, hz₀, hzw⟩ := h (show w ∈ biLanguage (Y₁ : Set (ℤ → A)) from
    ⟨shift (-(L : ℤ)) y, Y₁.mapsTo _ hy, by simp [w]⟩)
  refine ⟨shift (L : ℤ) z₀, hpi fun i hi ↦ ?_, Y₂.mapsTo (L : ℤ) hz₀⟩
  have habs : i.natAbs ≤ L := Finset.le_sup (f := Int.natAbs) hi
  have hidx := eq_getElem_of_ofFn_eq hzw ((L : ℤ) + i).toNat (by simp [w]; omega)
  simp only [w, List.getElem_ofFn, Int.toNat_of_nonneg (by omega : 0 ≤ (L : ℤ) + i)] at hidx
  rw [shift_apply, hidx, show -(L : ℤ) + ((L : ℤ) + i) = i by omega]; exact (hu i hi).2
/-- Two two-sided subshifts are equal if and only if they have the same finite-word language. -/
@[simp] theorem Subshift.biLanguage_eq_iff {Y₁ Y₂ : Subshift A ℤ} :
    biLanguage (Y₁ : Set (ℤ → A)) = biLanguage (Y₂ : Set (ℤ → A)) ↔ Y₁ = Y₂ :=
  ⟨fun h ↦ le_antisymm (Subshift.le_iff_biLanguage_subset.mpr h.le)
      (Subshift.le_iff_biLanguage_subset.mpr h.ge), fun h ↦ h ▸ rfl⟩
/-- A two-sided subshift `Y` is **irreducible** if it is nonempty and any two admissible words
`u, v` can be bridged by `w` with `u ++ w ++ v ∈ biLanguage Y`. -/
def Subshift.IsIrreducible (Y : Subshift A ℤ) : Prop :=
  (Y : Set (ℤ → A)).Nonempty ∧ ∀ u ∈ biLanguage (Y : Set (ℤ → A)),
    ∀ v ∈ biLanguage (Y : Set (ℤ → A)), ∃ w : List A, u ++ w ++ v ∈ biLanguage (Y : Set (ℤ → A))
theorem Subshift.isIrreducible_def (Y : Subshift A ℤ) : Y.IsIrreducible =
    ((Y : Set (ℤ → A)).Nonempty ∧ ∀ u ∈ biLanguage (Y : Set (ℤ → A)),
      ∀ v ∈ biLanguage (Y : Set (ℤ → A)), ∃ w, u ++ w ++ v ∈ biLanguage (Y : Set (ℤ → A))) := by
  rfl
@[grind =] theorem Subshift.isIrreducible_iff {Y : Subshift A ℤ} : Y.IsIrreducible ↔
    (Y : Set (ℤ → A)).Nonempty ∧ ∀ u ∈ biLanguage (Y : Set (ℤ → A)),
      ∀ v ∈ biLanguage (Y : Set (ℤ → A)), ∃ w, u ++ w ++ v ∈ biLanguage (Y : Set (ℤ → A)) := by
  rfl
private theorem coe_iterate_restrictShift_int (Y : Subshift A ℤ) (k : ℕ) (x : Y) (m : ℤ) :
    (((Y.restrictShift 1)^[k] x : Y) : ℤ → A) m = x.val ((k : ℤ) + m) := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Subshift.coe_restrictShift, shift_apply, ih]
    exact congrArg x.val (by omega)
/-- Over a discrete alphabet `A`, `Y : Subshift A ℤ` is irreducible iff `Y` is nonempty and
`Y.restrictShift 1` is topologically transitive. -/
theorem Subshift.isIrreducible_iff_isTopologicallyTransitive [DiscreteTopology A]
    {Y : Subshift A ℤ} :
    Y.IsIrreducible ↔ Nonempty Y ∧ Dynamics.IsTopologicallyTransitive (Y.restrictShift 1) := by
  rw [Subshift.isIrreducible_iff,
    Dynamics.isTopologicallyTransitive_iff_pos_preimage (Y.continuous_restrictShift 1)]
  refine ⟨fun ⟨hne, hbridge⟩ ↦ ⟨hne.to_subtype, fun U V hU ⟨x, hxU⟩ hV ⟨y, hyV⟩ ↦ ?_⟩,
    fun ⟨hne, htr⟩ ↦ ⟨Set.nonempty_coe_sort.mp hne, fun u hu v hv ↦ ?_⟩⟩
  · obtain ⟨W₁, hW₁, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨I₁, s₁, hs₁, hpi₁⟩ := isOpen_pi_iff.mp hW₁ x.val hxU
    obtain ⟨W₂, hW₂, rfl⟩ := isOpen_induced_iff.mp hV
    obtain ⟨I₂, s₂, hs₂, hpi₂⟩ := isOpen_pi_iff.mp hW₂ y.val hyV
    let L : ℕ := max (I₁.sup Int.natAbs) (I₂.sup Int.natAbs)
    let u : List A := List.ofFn fun j : Fin (2 * L + 1) ↦ x.val (-(L : ℤ) + (j.val : ℤ))
    let v : List A := List.ofFn fun j : Fin (2 * L + 1) ↦ y.val (-(L : ℤ) + (j.val : ℤ))
    obtain ⟨w, z₀, hz₀, hzw⟩ :=
        hbridge u ⟨shift (-(L : ℤ)) x.val, Y.mapsTo _ x.property, by simp [u]⟩
      v ⟨shift (-(L : ℤ)) y.val, Y.mapsTo _ y.property, by simp [v]⟩
    let k : ℕ := 2 * L + 1 + w.length
    refine ⟨k, by omega, ⟨shift (L : ℤ) z₀, Y.mapsTo (L : ℤ) hz₀⟩,
      hpi₁ fun m hm ↦ ?_, hpi₂ fun m hm ↦ ?_⟩
    · have habs : m.natAbs ≤ L := (Finset.le_sup (f := Int.natAbs) hm).trans (le_max_left _ _)
      let j : ℕ := ((L : ℤ) + m).toNat
      have h1 := eq_getElem_of_ofFn_eq hzw j (by simp [u, v, j]; omega)
      rw [List.getElem_append_left (by simp [u, j]; omega),
        List.getElem_append_left (by simp [u, j]; omega)] at h1
      dsimp only [u] at h1; rw [List.getElem_ofFn] at h1
      have hjz : (j : ℤ) = (L : ℤ) + m := Int.toNat_of_nonneg (by omega)
      change z₀ ((L : ℤ) + m) ∈ s₁ m
      rw [← hjz, h1, hjz, show -(L : ℤ) + ((L : ℤ) + m) = m by omega]; exact (hs₁ m hm).2
    · have habs : m.natAbs ≤ L := (Finset.le_sup (f := Int.natAbs) hm).trans (le_max_right _ _)
      let j : ℕ := ((L : ℤ) + m).toNat; let idx : ℕ := (u ++ w).length + j
      have h1 := eq_getElem_of_ofFn_eq hzw idx (by simp [idx, v, j]; omega)
      rw [List.getElem_append_right (Nat.le_add_right _ _)] at h1
      simp only [idx, Nat.add_sub_cancel_left] at h1; dsimp only [v] at h1
      rw [List.getElem_ofFn] at h1
      have hjz : (j : ℤ) = (L : ℤ) + m := Int.toNat_of_nonneg (by omega)
      have hidxz : (idx : ℤ) = (L : ℤ) + ((k : ℤ) + m) := by
        simp only [idx, u, k, List.length_append, List.length_ofFn, Nat.cast_add, hjz]; omega
      change (((Y.restrictShift 1)^[k] ⟨shift (L : ℤ) z₀, Y.mapsTo (L : ℤ) hz₀⟩ : Y) : ℤ → A) m ∈
        s₂ m
      rw [coe_iterate_restrictShift_int]; change z₀ ((L : ℤ) + ((k : ℤ) + m)) ∈ s₂ m
      rw [← hidxz, h1, hjz, show -(L : ℤ) + ((L : ℤ) + m) = m by omega]; exact (hs₂ m hm).2
  · obtain ⟨x₀, hx₀, hxu⟩ := hu; obtain ⟨y₀, hy₀, hyv⟩ := hv
    let U : Set Y := ⋂ i : Fin u.length, (fun x : Y ↦ x.val (i.val : ℤ)) ⁻¹' {u[i.val]}
    let V : Set Y :=
      ⋂ j : Fin v.length, (fun y : Y ↦ y.val ((u.length : ℤ) + (j.val : ℤ))) ⁻¹' {v[j.val]}
    obtain ⟨k, _, z, hzU, hzV⟩ := htr U V
      (isOpen_iInter_of_finite fun _ ↦
        (isOpen_discrete _).preimage ((continuous_apply _).comp continuous_subtypeVal))
      ⟨⟨x₀, hx₀⟩, mem_iInter.mpr fun i ↦ eq_getElem_of_ofFn_eq hxu i.val i.isLt⟩
      (isOpen_iInter_of_finite fun _ ↦
        (isOpen_discrete _).preimage ((continuous_apply _).comp continuous_subtypeVal))
      ⟨⟨shift (-(u.length : ℤ)) y₀, Y.mapsTo _ hy₀⟩, mem_iInter.mpr fun j ↦ by
        simpa [shift_apply, show -(u.length : ℤ) + ((u.length : ℤ) + (j.val : ℤ)) = (j.val : ℤ)
          by omega] using eq_getElem_of_ofFn_eq hyv j.val j.isLt⟩
    let w : List A := List.ofFn fun m : Fin k ↦ z.val ((u.length : ℤ) + (m.val : ℤ))
    refine ⟨w, z.val, z.property, List.ext_getElem (by simp) fun idx _ h₂ ↦ ?_⟩
    simp only [List.getElem_ofFn]; by_cases hiu : idx < u.length
    · rw [List.getElem_append_left (by simp [w]; omega), List.getElem_append_left hiu]
      exact mem_iInter.mp hzU ⟨idx, hiu⟩
    · by_cases hiw : idx < u.length + k
      · rw [List.getElem_append_left (by simp [w, hiw]), List.getElem_append_right (not_lt.mp hiu)]
        simp only [w, List.getElem_ofFn]; exact congrArg z.val (by omega)
      · rw [List.getElem_append_right (by simp [w]; omega)]
        have hj : (((Y.restrictShift 1)^[k] z : Y) : ℤ → A)
            ((u.length : ℤ) + ((idx - (u.length + k) : ℕ) : ℤ)) =
            v[idx - (u.length + k)]'(by simp [w] at h₂; omega) :=
          mem_iInter.mp hzV ⟨idx - (u.length + k), by simp [w] at h₂; omega⟩
        rw [coe_iterate_restrictShift_int] at hj
        simpa [w, show (k : ℤ) + ((u.length : ℤ) + ((idx - (u.length + k) : ℕ) : ℤ)) = (idx : ℤ)
          by omega] using hj
end SubshiftLanguageAndIrreducibility
end LanguageAndIrreducibility
section FollowerAndPredecessorSets
section SeqQuotients
variable {A : Type*}
private theorem prependSingleton_zero (a : A) (x : ℕ → A) : PiNat.prependWord [a] x 0 = a :=
  PiNat.prependWord_apply_of_lt (w := [a]) (n := 0) (by simp)
private theorem prependSingleton_succ (a : A) (x : ℕ → A) (n : ℕ) :
    PiNat.prependWord [a] x (n + 1) = x n := by
  simpa [Nat.add_comm] using PiNat.prependWord_apply_length_add [a] x n
/-- Single-symbol left quotient `a⁻¹ D = {x : ℕ → A | a x ∈ D}` on right-infinite sequences. -/
def seqLeftQuotient (a : A) (D : Set (ℕ → A)) : Set (ℕ → A) :=
  {x : ℕ → A | PiNat.prependWord [a] x ∈ D}
theorem seqLeftQuotient_def (a : A) (D : Set (ℕ → A)) :
    seqLeftQuotient a D = {x : ℕ → A | PiNat.prependWord [a] x ∈ D} := by rfl
@[simp, grind =] theorem mem_seqLeftQuotient_iff {a : A} {D : Set (ℕ → A)} {x : ℕ → A} :
    x ∈ seqLeftQuotient a D ↔ PiNat.prependWord [a] x ∈ D := by rfl
/-- `x ∈ seqLeftQuotient a D` iff `x = shift 1 z` for some `z ∈ D` with `z 0 = a`. -/
theorem mem_seqLeftQuotient_iff_exists_shift {a : A} {D : Set (ℕ → A)} {x : ℕ → A} :
    x ∈ seqLeftQuotient a D ↔ ∃ z ∈ D, z 0 = a ∧ shift 1 z = x := by
  refine ⟨fun hx ↦ ⟨PiNat.prependWord [a] x, hx, prependSingleton_zero a x,
      funext fun n ↦ by simpa [Nat.add_comm] using prependSingleton_succ a x n⟩,
    fun ⟨z, hz, hz0, hzs⟩ ↦ ?_⟩
  have heq : PiNat.prependWord [a] (shift 1 z) = z :=
    PiNat.prependWord_eq_self (w := [a]) fun i hi ↦ by
      obtain rfl : i = 0 := by simpa using hi
      simpa using hz0
  rwa [mem_seqLeftQuotient_iff, ← hzs, heq]
/-- Word left quotient `w⁻¹ D = {x : ℕ → A | w x ∈ D}` on right-infinite sequences. -/
def wordSeqLeftQuotient (w : List A) (D : Set (ℕ → A)) : Set (ℕ → A) :=
  {x : ℕ → A | PiNat.prependWord w x ∈ D}
theorem wordSeqLeftQuotient_def (w : List A) (D : Set (ℕ → A)) :
    wordSeqLeftQuotient w D = {x : ℕ → A | PiNat.prependWord w x ∈ D} := by rfl
@[simp, grind =] theorem mem_wordSeqLeftQuotient_iff {w : List A} {D : Set (ℕ → A)} {x : ℕ → A} :
    x ∈ wordSeqLeftQuotient w D ↔ PiNat.prependWord w x ∈ D := by rfl
@[simp] theorem wordSeqLeftQuotient_nil (D : Set (ℕ → A)) : wordSeqLeftQuotient [] D = D := by
  ext x; simp [PiNat.prependWord_nil]
@[simp] theorem wordSeqLeftQuotient_singleton (a : A) (D : Set (ℕ → A)) :
    wordSeqLeftQuotient [a] D = seqLeftQuotient a D := by rfl
/-- Word left quotients compose contravariantly under word concatenation. -/
theorem wordSeqLeftQuotient_append (u v : List A) (D : Set (ℕ → A)) :
    wordSeqLeftQuotient (u ++ v) D = wordSeqLeftQuotient v (wordSeqLeftQuotient u D) := by
  ext x; simp [PiNat.prependWord_append]
end SeqQuotients
namespace LabeledGraph
section VertexFollowerAndPredecessor
variable {V : Type u} {E : Type v} {A : Type w} [TopologicalSpace E] [DiscreteTopology E]
/-- Right-infinite **vertex follower set** `f_G(v) ⊆ ℕ → A` of rays starting at `v`. -/
def vertexFollowerSet (G : LabeledGraph V E A) (v : V) : Set (ℕ → A) :=
  {y : ℕ → A | ∃ γ ∈ G.oneSidedShift, G.src (γ 0) = v ∧ oneBlockCode G.label γ = y}
theorem vertexFollowerSet_def (G : LabeledGraph V E A) (v : V) : G.vertexFollowerSet v =
    {y : ℕ → A | ∃ γ ∈ G.oneSidedShift, G.src (γ 0) = v ∧ oneBlockCode G.label γ = y} := by rfl
@[simp, grind =] theorem mem_vertexFollowerSet_iff {G : LabeledGraph V E A} {v : V} {y : ℕ → A} :
    y ∈ G.vertexFollowerSet v ↔
      ∃ γ ∈ G.oneSidedShift, G.src (γ 0) = v ∧ oneBlockCode G.label γ = y := by rfl
/-- On a sink-free graph, every vertex has a nonempty follower set. -/
theorem HasNoSinks.vertexFollowerSet_nonempty {G : LabeledGraph V E A} (hG : G.HasNoSinks)
    (v : V) : (G.vertexFollowerSet v).Nonempty :=
  let ⟨γ, hγ, hs⟩ := hG.exists_mem_oneSidedShift_src_eq v; ⟨oneBlockCode G.label γ, γ, hγ, hs, rfl⟩
/-- On a source-free graph, `G.vertexFollowerSet v` agrees with `[0, ∞)`-restrictions of `X_G`. -/
theorem HasNoSources.mem_vertexFollowerSet_iff_edgeShift {G : LabeledGraph V E A}
    (hG : G.HasNoSources) {v : V} {y : ℕ → A} : y ∈ G.vertexFollowerSet v ↔
      ∃ z ∈ G.edgeShift, G.src (z 0) = v ∧ (fun n : ℕ ↦ G.label (z (n : ℤ))) = y := by
  refine ⟨fun ⟨γ, hγ, hsrc, hy⟩ ↦ ?_, fun ⟨z, hz, hsrc, hy⟩ ↦ ?_⟩
  · obtain ⟨z, hz, hzγ⟩ := hG.exists_mem_edgeShift_of_mem_oneSidedShift hγ
    exact ⟨z, hz, (congrArg G.src (hzγ 0)).trans hsrc,
      (funext fun n ↦ congrArg G.label (hzγ n)).trans hy⟩
  · exact ⟨fun n ↦ z (n : ℤ), mem_oneSidedShift_iff.mpr fun n ↦ by
      simpa [Nat.cast_add, Nat.cast_one] using mem_edgeShift_iff.mp hz (n : ℤ), hsrc, hy⟩
/-- Prepending `G.label e` to `y ∈ f_G(G.tgt e)` lands in `f_G(G.src e)`. -/
theorem prependWord_mem_vertexFollowerSet_src {G : LabeledGraph V E A} (e : E) {y : ℕ → A}
    (hy : y ∈ G.vertexFollowerSet (G.tgt e)) :
    PiNat.prependWord [G.label e] y ∈ G.vertexFollowerSet (G.src e) := by
  obtain ⟨γ, hγ, hsrc, rfl⟩ := hy
  refine ⟨PiNat.prependWord [e] γ, mem_oneSidedShift_iff.mpr fun n ↦ ?_,
    by rw [prependSingleton_zero], funext fun n ↦ ?_⟩
  · cases n with
    | zero => rw [prependSingleton_zero, prependSingleton_succ]; exact hsrc.symm
    | succ k =>
      rw [prependSingleton_succ, prependSingleton_succ]; exact mem_oneSidedShift_iff.mp hγ k
  · cases n <;> simp [prependSingleton_zero, prependSingleton_succ]
/-- Decomposition of `seqLeftQuotient a (G.vertexFollowerSet u)` over `a`-labeled outgoing edges. -/
theorem seqLeftQuotient_vertexFollowerSet_eq_iUnion (G : LabeledGraph V E A) (u : V) (a : A) :
    seqLeftQuotient a (G.vertexFollowerSet u) =
      ⋃ e : {e : E // G.src e = u ∧ G.label e = a}, G.vertexFollowerSet (G.tgt e.val) := by
  ext x; simp only [mem_seqLeftQuotient_iff, mem_iUnion]
  refine ⟨fun ⟨γ, hγ, hsrc, hlbl⟩ ↦ ?_, fun ⟨⟨e, hsrc, hlbl⟩, hx⟩ ↦
    hsrc ▸ hlbl ▸ G.prependWord_mem_vertexFollowerSet_src e hx⟩
  have hl0 : G.label (γ 0) = a := by
    have h0 := congrFun hlbl 0; rwa [oneBlockCode_apply, prependSingleton_zero] at h0
  refine ⟨⟨γ 0, hsrc, hl0⟩, shift 1 γ, G.oneSidedShift.mapsTo 1 hγ,
    (mem_oneSidedShift_iff.mp hγ 0).symm, funext fun n ↦ ?_⟩
  have hn := congrFun hlbl (n + 1); rw [oneBlockCode_apply, prependSingleton_succ] at hn
  simpa [shift_apply, Nat.add_comm] using hn
/-- **Right-resolving quotient law**:
`seqLeftQuotient (G.label e) (f_G(G.src e)) = f_G(G.tgt e)`. -/
theorem IsRightResolving.seqLeftQuotient_vertexFollowerSet {G : LabeledGraph V E A}
    (hG : G.IsRightResolving) (e : E) :
    seqLeftQuotient (G.label e) (G.vertexFollowerSet (G.src e)) =
      G.vertexFollowerSet (G.tgt e) := by
  rw [G.seqLeftQuotient_vertexFollowerSet_eq_iUnion]; ext x; simp only [mem_iUnion]
  exact ⟨fun ⟨⟨e', hs, hl⟩, hx⟩ ↦ hG e' e hs hl ▸ hx, fun hx ↦ ⟨⟨e, rfl, rfl⟩, hx⟩⟩
/-- Multi-step right-resolving quotient law along any anchored walk `p : G.AnchoredWalk u v n`. -/
theorem IsRightResolving.wordSeqLeftQuotient_vertexFollowerSet {G : LabeledGraph V E A}
    (hG : G.IsRightResolving) {u v : V} {n : ℕ} (p : G.AnchoredWalk u v n) :
    wordSeqLeftQuotient p.toWalk.label (G.vertexFollowerSet u) = G.vertexFollowerSet v := by
  induction n generalizing u with
  | zero =>
    obtain rfl := p.eq_of_zero rfl
    simp [List.eq_nil_of_length_eq_zero (by simp : p.toWalk.label.length = 0)]
  | succ k ih =>
    let e₀ : E := p.toWalk.edges 0
    have hsrc0 : G.src e₀ = u := by simpa [e₀] using p.src_eq (Nat.succ_pos k)
    let htail : G.AnchoredWalk (G.tgt e₀) v k :=
      ⟨p.toWalk.drop 1 (by omega),
       fun _ ↦ by simpa [Walk.src_apply, Walk.drop_def, e₀] using (p.toWalk.adj 0 (by omega)).symm,
       fun hk ↦ by
         have hp := p.tgt_eq (Nat.succ_pos k); rw [Walk.tgt_apply] at hp
         simpa [Walk.tgt_apply, Walk.drop_def, show 1 + (k - 1) = k by omega] using hp,
       fun hk0 ↦ by subst hk0; simpa [Walk.tgt_apply, e₀] using p.tgt_eq Nat.one_pos⟩
    have hcons : p.toWalk.label = [G.label e₀] ++ htail.toWalk.label := by
      simp only [htail, Walk.label_def, Walk.drop_def, List.ofFn_succ, List.singleton_append, e₀,
        List.cons.injEq, true_and]
      congr 1; ext i; exact congrArg (G.label ∘ p.toWalk.edges) (Fin.ext (Nat.add_comm _ _))
    rw [hcons, wordSeqLeftQuotient_append, wordSeqLeftQuotient_singleton,
      ← hsrc0, hG.seqLeftQuotient_vertexFollowerSet e₀]; exact ih htail
/-- Left-infinite **vertex predecessor set** `p_G(v) ⊆ ℕ → A` of backward rays entering `v`. -/
def vertexPredecessorSet (G : LabeledGraph V E A) (v : V) : Set (ℕ → A) :=
  {y : ℕ → A | ∃ z ∈ G.edgeShift, G.tgt (z (-1)) = v ∧
    (fun n : ℕ ↦ G.label (z (-1 - (n : ℤ)))) = y}
theorem vertexPredecessorSet_def (G : LabeledGraph V E A) (v : V) : G.vertexPredecessorSet v =
    {y : ℕ → A | ∃ z ∈ G.edgeShift, G.tgt (z (-1)) = v ∧
      (fun n : ℕ ↦ G.label (z (-1 - (n : ℤ)))) = y} := by rfl
@[simp, grind =] theorem mem_vertexPredecessorSet_iff {G : LabeledGraph V E A} {v : V}
    {y : ℕ → A} : y ∈ G.vertexPredecessorSet v ↔ ∃ z ∈ G.edgeShift, G.tgt (z (-1)) = v ∧
      (fun n : ℕ ↦ G.label (z (-1 - (n : ℤ)))) = y := by rfl
/-- On an essential graph, every vertex has a nonempty predecessor set. -/
theorem IsEssential.vertexPredecessorSet_nonempty {G : LabeledGraph V E A} (hG : G.IsEssential)
    (v : V) : (G.vertexPredecessorSet v).Nonempty := by
  obtain ⟨ξ, hξ0, hξ⟩ := hG.hasNoSources.exists_leftRay_tgt_eq v
  obtain ⟨z, hz, hzξ⟩ := hG.hasNoSinks.exists_mem_edgeShift_extending_left hξ
  exact ⟨fun n ↦ G.label (z (-1 - (n : ℤ))), z, hz, (congrArg G.tgt (hzξ 0)).trans hξ0, rfl⟩
/-- A labeled graph is **follower-separated** if `G.vertexFollowerSet` is injective. -/
def IsFollowerSeparated (G : LabeledGraph V E A) : Prop := Injective G.vertexFollowerSet
theorem isFollowerSeparated_def (G : LabeledGraph V E A) :
    G.IsFollowerSeparated = Injective G.vertexFollowerSet := by rfl
@[grind =] theorem isFollowerSeparated_iff {G : LabeledGraph V E A} :
    G.IsFollowerSeparated ↔ Injective G.vertexFollowerSet := by rfl
/-- A labeled graph is **predecessor-separated** if `G.vertexPredecessorSet` is injective. -/
def IsPredecessorSeparated (G : LabeledGraph V E A) : Prop := Injective G.vertexPredecessorSet
theorem isPredecessorSeparated_def (G : LabeledGraph V E A) :
    G.IsPredecessorSeparated = Injective G.vertexPredecessorSet := by rfl
@[grind =] theorem isPredecessorSeparated_iff {G : LabeledGraph V E A} :
    G.IsPredecessorSeparated ↔ Injective G.vertexPredecessorSet := by rfl
/-- On a hereditary subset `U`, vertex follower sets in `G.hereditarySubgraph U` coincide with
those in `G`. -/
@[simp, grind =] theorem IsHereditarySet.vertexFollowerSet_hereditarySubgraph
    {G : LabeledGraph V E A} {U : Set V} (hU : G.IsHereditarySet U) (u : U) :
    (G.hereditarySubgraph U).vertexFollowerSet u = G.vertexFollowerSet u.val := by
  ext y; rw [mem_vertexFollowerSet_iff, mem_vertexFollowerSet_iff]
  refine ⟨fun ⟨γ, hγ, hsrc, hy⟩ ↦ ⟨fun n ↦ (γ n).val,
      mem_oneSidedShift_iff.mpr fun n ↦ congrArg Subtype.val (mem_oneSidedShift_iff.mp hγ n),
      congrArg Subtype.val hsrc, hy⟩, fun ⟨γ, hγ, hsrc, hy⟩ ↦ ?_⟩
  have hmem : ∀ n : ℕ, G.src (γ n) ∈ U ∧ G.tgt (γ n) ∈ U := fun n ↦ by
    induction n with
    | zero => exact ⟨hsrc.symm ▸ u.property, hU (γ 0) (hsrc.symm ▸ u.property)⟩
    | succ k ih =>
      have hs : G.src (γ (k + 1)) ∈ U := (mem_oneSidedShift_iff.mp hγ k) ▸ ih.2
      exact ⟨hs, hU (γ (k + 1)) hs⟩
  exact ⟨fun n ↦ ⟨γ n, hmem n⟩,
    mem_oneSidedShift_iff.mpr fun n ↦ Subtype.ext (mem_oneSidedShift_iff.mp hγ n),
    Subtype.ext hsrc, hy⟩
/-- Every hereditary subgraph of a follower-separated graph is follower-separated. -/
theorem IsHereditarySet.hereditarySubgraph_isFollowerSeparated {G : LabeledGraph V E A}
    {U : Set V} (hU : G.IsHereditarySet U) (hsep : G.IsFollowerSeparated) :
    (G.hereditarySubgraph U).IsFollowerSeparated := fun u₁ u₂ heq ↦ by
  rw [hU.vertexFollowerSet_hereditarySubgraph, hU.vertexFollowerSet_hereditarySubgraph] at heq
  exact Subtype.ext (hsep heq)
end VertexFollowerAndPredecessor
end LabeledGraph
section HomFollowerPreservation
variable {V₁ : Type u₁} {E₁ : Type v₁} {V₂ : Type u₂} {E₂ : Type v₂} {A : Type w}
  [TopologicalSpace E₁] [DiscreteTopology E₁] [TopologicalSpace E₂] [DiscreteTopology E₂]
  {G : LabeledGraph V₁ E₁ A} {H : LabeledGraph V₂ E₂ A}
/-- Homomorphisms push vertex follower sets forward (`f_G(v) ⊆ f_H(φ.vertMap v)`). -/
theorem LabeledGraphHom.vertexFollowerSet_subset (φ : LabeledGraphHom G H) (v : V₁) :
    G.vertexFollowerSet v ⊆ H.vertexFollowerSet (φ.vertMap v) :=
  fun _ ⟨γ, hγ, hs, hy⟩ ↦ ⟨φ.edgeMap ∘ γ,
    LabeledGraph.mem_oneSidedShift_iff.mpr fun n ↦ by
      simp [LabeledGraph.mem_oneSidedShift_iff.mp hγ n],
    by simp [hs], (funext fun _ ↦ by simp).trans hy⟩
/-- Homomorphisms push vertex predecessor sets forward (`p_G(v) ⊆ p_H(φ.vertMap v)`). -/
theorem LabeledGraphHom.vertexPredecessorSet_subset (φ : LabeledGraphHom G H) (v : V₁) :
    G.vertexPredecessorSet v ⊆ H.vertexPredecessorSet (φ.vertMap v) :=
  fun _ ⟨z, hz, ht, hy⟩ ↦ ⟨(φ.edgeShiftMap ⟨z, hz⟩).val, (φ.edgeShiftMap ⟨z, hz⟩).property,
    by simp [ht], (funext fun _ ↦ by simp).trans hy⟩
@[simp] theorem LabeledGraphEquiv.vertexFollowerSet_vertEquiv (e : LabeledGraphEquiv G H)
    (v : V₁) : H.vertexFollowerSet (e.vertEquiv v) = G.vertexFollowerSet v :=
  Subset.antisymm (by simpa using e.symm.toHom.vertexFollowerSet_subset (e.vertEquiv v))
    (e.toHom.vertexFollowerSet_subset v)
/-- Graph isomorphism preserves `IsFollowerSeparated`. -/
theorem LabeledGraphEquiv.isFollowerSeparated_iff (e : LabeledGraphEquiv G H) :
    G.IsFollowerSeparated ↔ H.IsFollowerSeparated :=
  ⟨fun hG u₁ u₂ heq ↦ by
    obtain ⟨v₁, rfl⟩ := e.vertEquiv.surjective u₁; obtain ⟨v₂, rfl⟩ := e.vertEquiv.surjective u₂
    rw [e.vertexFollowerSet_vertEquiv, e.vertexFollowerSet_vertEquiv] at heq
    exact congrArg _ (hG heq),
   fun hH v₁ v₂ heq ↦ e.vertEquiv.injective <| hH (by simpa using heq)⟩
@[simp] theorem LabeledGraphEquiv.vertexPredecessorSet_vertEquiv (e : LabeledGraphEquiv G H)
    (v : V₁) : H.vertexPredecessorSet (e.vertEquiv v) = G.vertexPredecessorSet v :=
  Subset.antisymm (by simpa using e.symm.toHom.vertexPredecessorSet_subset (e.vertEquiv v))
    (e.toHom.vertexPredecessorSet_subset v)
/-- Graph isomorphism preserves `IsPredecessorSeparated`. -/
theorem LabeledGraphEquiv.isPredecessorSeparated_iff (e : LabeledGraphEquiv G H) :
    G.IsPredecessorSeparated ↔ H.IsPredecessorSeparated :=
  ⟨fun hG u₁ u₂ heq ↦ by
    obtain ⟨v₁, rfl⟩ := e.vertEquiv.surjective u₁; obtain ⟨v₂, rfl⟩ := e.vertEquiv.surjective u₂
    rw [e.vertexPredecessorSet_vertEquiv, e.vertexPredecessorSet_vertEquiv] at heq
    exact congrArg _ (hG heq),
   fun hH v₁ v₂ heq ↦ e.vertEquiv.injective <| hH (by simpa using heq)⟩
end HomFollowerPreservation
section TwoSidedWordFollowerSet
variable {A : Type*}
/-- Right-infinite **two-sided word follower set** `F_Y(w) ⊆ ℕ → A` of sequences occurring
immediately after `w` in some `y ∈ Y`. -/
def twoSidedWordFollowerSet (Y : Set (ℤ → A)) (w : List A) : Set (ℕ → A) :=
  {z : ℕ → A | ∃ y ∈ Y, (∀ i : Fin w.length, y (i.val : ℤ) = w[i.val]) ∧
    ∀ n : ℕ, y ((w.length : ℤ) + (n : ℤ)) = z n}
theorem twoSidedWordFollowerSet_def (Y : Set (ℤ → A)) (w : List A) :
    twoSidedWordFollowerSet Y w = {z : ℕ → A | ∃ y ∈ Y,
      (∀ i : Fin w.length, y (i.val : ℤ) = w[i.val]) ∧
        ∀ n : ℕ, y ((w.length : ℤ) + (n : ℤ)) = z n} := by rfl
@[simp, grind =] theorem mem_twoSidedWordFollowerSet_iff {Y : Set (ℤ → A)} {w : List A}
    {z : ℕ → A} : z ∈ twoSidedWordFollowerSet Y w ↔ ∃ y ∈ Y,
      (∀ i : Fin w.length, y (i.val : ℤ) = w[i.val]) ∧
        ∀ n : ℕ, y ((w.length : ℤ) + (n : ℤ)) = z n := by rfl
/-- For shift-invariant `Y`, `twoSidedWordFollowerSet Y w` places `w` on `[-|w|, -1]` and `z` on
`[0, ∞)`. -/
theorem mem_twoSidedWordFollowerSet_iff_neg_shift {Y : Set (ℤ → A)}
    (hinv : ∀ k : ℤ, MapsTo (shift k) Y Y) {w : List A} {z : ℕ → A} :
    z ∈ twoSidedWordFollowerSet Y w ↔
      ∃ y ∈ Y, (∀ i : Fin w.length, y (-(w.length : ℤ) + (i.val : ℤ)) = w[i.val]) ∧
        ∀ n : ℕ, y (n : ℤ) = z n :=
  ⟨fun ⟨y, hy, hw, hz⟩ ↦ ⟨shift (w.length : ℤ) y, hinv _ hy,
      fun i ↦ by simpa [shift_apply] using hw i, fun n ↦ by simpa [shift_apply] using hz n⟩,
    fun ⟨y, hy, hw, hz⟩ ↦ ⟨shift (-(w.length : ℤ)) y, hinv _ hy,
      fun i ↦ by simpa [shift_apply] using hw i, fun n ↦ by simpa [shift_apply] using hz n⟩⟩
/-- `twoSidedWordFollowerSet Y w` is nonempty iff `w ∈ biLanguage Y`. -/
theorem twoSidedWordFollowerSet_nonempty_iff {Y : Set (ℤ → A)} {w : List A} :
    (twoSidedWordFollowerSet Y w).Nonempty ↔ w ∈ biLanguage Y :=
  ⟨fun ⟨_, y, hy, hw, _⟩ ↦ ⟨y, hy, List.ext_getElem (by simp) fun i _ hi ↦ by
      simpa using hw ⟨i, hi⟩⟩,
    fun ⟨y, hy, hw⟩ ↦ ⟨fun n ↦ y ((w.length : ℤ) + (n : ℤ)), y, hy,
      fun i ↦ eq_getElem_of_ofFn_eq hw i.val i.isLt, fun _ ↦ rfl⟩⟩
/-- Appending `a` to `w` applies `seqLeftQuotient a` to `twoSidedWordFollowerSet Y w`. -/
@[simp, grind =] theorem twoSidedWordFollowerSet_append_singleton (Y : Set (ℤ → A))
    (w : List A) (a : A) :
    twoSidedWordFollowerSet Y (w ++ [a]) = seqLeftQuotient a (twoSidedWordFollowerSet Y w) := by
  ext z; simp only [mem_twoSidedWordFollowerSet_iff, mem_seqLeftQuotient_iff]
  refine ⟨fun ⟨y, hy, hw, hz⟩ ↦ ⟨y, hy, fun i ↦ ?_, fun m ↦ ?_⟩,
    fun ⟨y, hy, hw, hz⟩ ↦ ⟨y, hy, fun i ↦ ?_, fun n ↦ ?_⟩⟩
  · have hi := hw ⟨i.val, by simp⟩; rwa [List.getElem_append_left i.isLt] at hi
  · cases m with
    | zero =>
      rw [prependSingleton_zero, Nat.cast_zero, add_zero]; simpa using hw ⟨w.length, by simp⟩
    | succ n =>
      rw [prependSingleton_succ]; have hzn := hz n
      rw [List.length_append, List.length_singleton] at hzn
      exact (congrArg y (by omega)).trans hzn
  · rcases lt_or_eq_of_le (Nat.le_of_lt_succ (by simpa using i.isLt)) with hlt | heq
    · rw [List.getElem_append_left hlt]; exact hw ⟨i.val, hlt⟩
    · simp only [heq, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
      have h0 := hz 0; rwa [Nat.cast_zero, add_zero, prependSingleton_zero] at h0
  · have hn := hz (n + 1); rw [prependSingleton_succ] at hn
    rw [List.length_append, List.length_singleton]; exact (congrArg y (by omega)).trans hn
/-- Appending `v` to `u` applies `wordSeqLeftQuotient v` to `twoSidedWordFollowerSet Y u`. -/
theorem twoSidedWordFollowerSet_append (Y : Set (ℤ → A)) (u v : List A) :
    twoSidedWordFollowerSet Y (u ++ v) = wordSeqLeftQuotient v (twoSidedWordFollowerSet Y u) := by
  induction v generalizing u with
  | nil => simp
  | cons a t ih =>
    rw [show u ++ a :: t = (u ++ [a]) ++ t by simp, ih, twoSidedWordFollowerSet_append_singleton,
      show a :: t = [a] ++ t from rfl, wordSeqLeftQuotient_append, wordSeqLeftQuotient_singleton]
end TwoSidedWordFollowerSet
end FollowerAndPredecessorSets

/-! ### 6. Concrete non-degenerate witness: Fischer presentation of Weiss's even shift -/

section EvenShiftWitness
/-- Right-resolving `2`-vertex, `3`-edge Fischer graph over `Bool` presenting Weiss's even shift. -/
def evenShiftGraph : LabeledGraph Bool (Fin 3) Bool where
  src := fun | 0 => false | 1 => false | 2 => true
  tgt := fun | 0 => false | 1 => true | 2 => false
  label := fun | 0 => false | 1 => true | 2 => true
theorem evenShiftGraph_def : evenShiftGraph = ⟨fun | 0 => false | 1 => false | 2 => true,
    fun | 0 => false | 1 => true | 2 => false, fun | 0 => false | 1 => true | 2 => true⟩ := by rfl
@[simp] theorem evenShiftGraph_src (e : Fin 3) :
    evenShiftGraph.src e = match e with | 0 => false | 1 => false | 2 => true := by rfl
@[simp] theorem evenShiftGraph_tgt (e : Fin 3) :
    evenShiftGraph.tgt e = match e with | 0 => false | 1 => true | 2 => false := by rfl
@[simp] theorem evenShiftGraph_label (e : Fin 3) :
    evenShiftGraph.label e = match e with | 0 => false | 1 => true | 2 => true := by rfl
/-- `evenShiftGraph` is essential (neither sinks nor sources). -/
theorem evenShiftGraph_isEssential : evenShiftGraph.IsEssential :=
  ⟨fun | false => ⟨0, by simp⟩ | true => ⟨2, by simp⟩,
   fun | false => ⟨0, by simp⟩ | true => ⟨1, by simp⟩⟩
/-- `evenShiftGraph` is right-resolving. -/
theorem evenShiftGraph_isRightResolving : evenShiftGraph.IsRightResolving := by
  intro e₁ e₂ hs hl; fin_cases e₁ <;> fin_cases e₂ <;> simp at hs hl ⊢
/-- `evenShiftGraph` is follower-separated (`f(false) ≠ f(true)`). -/
theorem evenShiftGraph_isFollowerSeparated : evenShiftGraph.IsFollowerSeparated := by
  intro b₁ b₂ heq
  have hfalse : (fun _ : ℕ ↦ false) ∈ evenShiftGraph.vertexFollowerSet false :=
    ⟨fun _ ↦ 0, LabeledGraph.mem_oneSidedShift_iff.mpr fun _ ↦ by simp, by simp, rfl⟩
  have hnot : (fun _ : ℕ ↦ false) ∉ evenShiftGraph.vertexFollowerSet true := by
    rintro ⟨γ, _, hsrc, hlbl⟩; have h0 : evenShiftGraph.label (γ 0) = false := congrFun hlbl 0
    revert hsrc h0; generalize γ 0 = e; intro hsrc h0; fin_cases e <;> simp at hsrc h0
  cases b₁ <;> cases b₂ <;> first | rfl | exact False.elim (hnot (heq ▸ hfalse))
/-- `evenShiftGraph` is also predecessor-separated (`p(false) ≠ p(true)`). -/
theorem evenShiftGraph_isPredecessorSeparated : evenShiftGraph.IsPredecessorSeparated := by
  intro b₁ b₂ heq
  have hfalse : (fun _ : ℕ ↦ false) ∈ evenShiftGraph.vertexPredecessorSet false :=
    ⟨fun _ ↦ 0, LabeledGraph.mem_edgeShift_iff.mpr fun _ ↦ by simp, by simp, rfl⟩
  have hnot : (fun _ : ℕ ↦ false) ∉ evenShiftGraph.vertexPredecessorSet true := by
    rintro ⟨z, _, htgt, hlbl⟩
    have h0 : evenShiftGraph.label (z (-1)) = false := by simpa using congrFun hlbl 0
    revert htgt h0; generalize z (-1) = e; intro htgt h0; fin_cases e <;> simp at htgt h0
  cases b₁ <;> cases b₂ <;> first | rfl | exact False.elim (hnot (heq ▸ hfalse))
/-- `evenShiftGraph.presentedShift` is a nonempty proper two-sided sofic shift on `ℤ → Bool`. -/
theorem bot_lt_and_lt_top_presentedShift_evenShiftGraph :
    ⊥ < evenShiftGraph.presentedShift ∧ evenShiftGraph.presentedShift < ⊤ := by
  refine ⟨bot_lt_iff_ne_bot.mpr (Subshift.coe_nonempty.mp ⟨fun _ ↦ false,
      LabeledGraph.mem_presentedShift_iff.mpr
        ⟨fun _ ↦ 0, LabeledGraph.mem_edgeShift_iff.mpr fun _ ↦ by simp, rfl⟩⟩),
    lt_top_iff_ne_top.mpr fun htop ↦ ?_⟩
  let y : ℤ → Bool := fun n ↦ decide (n = 0)
  obtain ⟨z, hz, hzy⟩ := LabeledGraph.mem_presentedShift_iff.mp (htop ▸ Subshift.mem_top y)
  have hz_neg1 : z (-1) = 0 := by
    have hl : evenShiftGraph.label (z (-1)) = false := by simpa [y] using congrFun hzy (-1)
    revert hl; generalize z (-1) = e; intro hl; fin_cases e <;> simp at hl ⊢
  have hz0 : z 0 = 1 := by
    have hs : evenShiftGraph.src (z 0) = false := by
      have h := (LabeledGraph.mem_edgeShift_iff.mp hz (-1)).symm; rw [hz_neg1] at h; simpa using h
    have hl : evenShiftGraph.label (z 0) = true := by simpa [y] using congrFun hzy 0
    revert hs hl; generalize z 0 = e; intro hs hl; fin_cases e <;> simp at hs hl ⊢
  have hz1 : z 1 = 2 := by
    have hs : evenShiftGraph.src (z 1) = true := by
      have h := (LabeledGraph.mem_edgeShift_iff.mp hz 0).symm; rw [hz0] at h; simpa using h
    revert hs; generalize z 1 = e; intro hs; fin_cases e <;> simp at hs ⊢
  have hl1 : evenShiftGraph.label (z 1) = false := by simpa [y] using congrFun hzy 1
  simp [hz1] at hl1
end EvenShiftWitness

end SymbolicDynamics.FullShift
