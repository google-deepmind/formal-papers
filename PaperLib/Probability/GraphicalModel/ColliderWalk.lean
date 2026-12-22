module

public import PaperLib.Probability.GraphicalModel.BayesianNetwork

import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

/-!
# Collider Distance, Minimal-Score Trails, and Descending Collider Walks

Directed descending walks in acyclic digraphs (`Digraph.IsDirWalk`), shortest directed paths to a
conditioning set (`Digraph.colliderDist`, `Digraph.IsAcyclic.exists_shortest_dirWalk_to_C`),
collider index sets (`Digraph.colliderIndices`), lexicographic trail scores
(`Digraph.trailScore`, `Digraph.exists_min_trailScore`), and the disjointness and start-intersection
theorems for shortest descending collider walks along a minimum-score active trail
(`Digraph.IsAcyclic.minTrail_dirWalk_inter_eq_start`,
`Digraph.IsAcyclic.minTrail_dirWalk_disjoint_of_lt`).

## Main declarations

- `Digraph.isActiveWalk_append_of_interior`
- `Digraph.IsDirWalk`, `Digraph.isDirWalk_def`, `Digraph.isDirWalk_apply`,
  `Digraph.IsDirWalk.take`, `Digraph.IsDirWalk.drop`, `Digraph.IsDirWalk.reflTransGen`,
  `Digraph.IsDirWalk.isPath`, `Digraph.IsAcyclic.exists_isDirWalk_of_reflTransGen`
- `Digraph.colliderDist`, `Digraph.colliderDist_def`, `Digraph.colliderDist_le_of_dirWalk`,
  `Digraph.IsAcyclic.exists_shortest_dirWalk_to_C`
- `Digraph.colliderIndices`, `Digraph.colliderIndices_def`, `Digraph.mem_colliderIndices_iff`
- `Digraph.sumColliderDist`, `Digraph.sumColliderDist_def`, `Digraph.trailScore`,
  `Digraph.trailScore_def`, `Digraph.exists_min_trailScore`
- `Digraph.IsAcyclic.minTrail_dirWalk_inter_eq_start`,
  `Digraph.IsAcyclic.minTrail_dirWalk_disjoint_of_lt`

## References

* Batya Kenig, *Approximate Implication for Probabilistic Graphical Models*, arXiv:2310.13942
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Function Relation
open scoped BigOperators

namespace Digraph

section ColliderWalk

variable {V : Type*}

private lemma toSimpleGraphInclusive_adj_iff' {D : Digraph V} {u v : V} :
    D.toSimpleGraphInclusive.Adj u v ↔ u ≠ v ∧ (D.Adj u v ∨ D.Adj v u) := by
  simp [toSimpleGraphInclusive, SimpleGraph.fromRel_adj]

private lemma adj_toSimpleGraphInclusive_of_isAcyclic {D : Digraph V} (hD : D.IsAcyclic) {u v : V}
    (huv : D.Adj u v) : D.toSimpleGraphInclusive.Adj u v :=
  toSimpleGraphInclusive_adj_iff'.mpr ⟨hD.isLoopless.ne_of_adj huv, .inl huv⟩

private lemma getVert_append_of_le {G : SimpleGraph V} {a x b : V} (p : G.Walk a x)
    (q : G.Walk x b) {i : ℕ} (hi : i ≤ p.length) : (p.append q).getVert i = p.getVert i := by
  simp only [SimpleGraph.Walk.getVert_append', hi, ↓reduceIte]

private lemma getVert_append_of_ge {G : SimpleGraph V} {a x b : V} (p : G.Walk a x)
    (q : G.Walk x b) {i : ℕ} (hi : p.length ≤ i) :
    (p.append q).getVert i = q.getVert (i - p.length) := by
  simp only [SimpleGraph.Walk.getVert_append, not_lt_of_ge hi, ↓reduceIte]

private lemma length_cons_nil {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    (SimpleGraph.Walk.cons h .nil).length = 1 := rfl

/-- Gluing two walk segments along an interior vertex `γ` yields an active walk whenever
each segment satisfies the interior collider/non-collider conditions and `γ` satisfies the
junction collider/non-collider condition. -/
theorem isActiveWalk_append_of_interior {D : Digraph V} {C : Set V} {a γ b : V}
    {p : D.toSimpleGraphInclusive.Walk a γ} {q : D.toSimpleGraphInclusive.Walk γ b}
    (hp : ∀ k, k + 1 < p.length →
      (D.Adj (p.getVert k) (p.getVert (k + 1)) ∧ D.Adj (p.getVert (k + 2)) (p.getVert (k + 1)) →
          p.getVert (k + 1) ∈ D.ancestralClosure C) ∧
        (¬ (D.Adj (p.getVert k) (p.getVert (k + 1)) ∧
            D.Adj (p.getVert (k + 2)) (p.getVert (k + 1))) → p.getVert (k + 1) ∉ C))
    (hq : ∀ k, k + 1 < q.length →
      (D.Adj (q.getVert k) (q.getVert (k + 1)) ∧ D.Adj (q.getVert (k + 2)) (q.getVert (k + 1)) →
          q.getVert (k + 1) ∈ D.ancestralClosure C) ∧
        (¬ (D.Adj (q.getVert k) (q.getVert (k + 1)) ∧
            D.Adj (q.getVert (k + 2)) (q.getVert (k + 1))) → q.getVert (k + 1) ∉ C))
    (ha : a ∉ C) (hb : b ∉ C)
    (hmid : 0 < p.length → 0 < q.length →
      (D.Adj (p.getVert (p.length - 1)) γ ∧ D.Adj (q.getVert 1) γ → γ ∈ D.ancestralClosure C) ∧
        (¬ (D.Adj (p.getVert (p.length - 1)) γ ∧ D.Adj (q.getVert 1) γ) → γ ∉ C)) :
    D.IsActiveWalk C (p.append q) := by
  rw [isActiveWalk_iff]; refine ⟨ha, hb, fun k hk ↦ ?_⟩
  rw [SimpleGraph.Walk.length_append] at hk
  rcases lt_trichotomy (k + 1) p.length with hlt | heq | hgt
  · rw [getVert_append_of_le p q (by omega), getVert_append_of_le p q (by omega),
      getVert_append_of_le p q (by omega)]; exact hp k hlt
  · rw [show k = p.length - 1 by omega, getVert_append_of_le p q (by omega),
      show p.length - 1 + 1 = p.length by omega, getVert_append_of_le p q le_rfl,
      SimpleGraph.Walk.getVert_length, show p.length - 1 + 2 = p.length + 1 by omega,
      getVert_append_of_ge p q (by omega), Nat.add_sub_cancel_left]
    exact hmid (by omega) (by omega)
  · rw [getVert_append_of_ge p q (by omega), getVert_append_of_ge p q (by omega),
      getVert_append_of_ge p q (by omega), show k + 1 - p.length = (k - p.length) + 1 by omega,
      show k + 2 - p.length = (k - p.length) + 2 by omega]
    exact hq (k - p.length) (by omega)

/-- A walk `q` in `D.toSimpleGraphInclusive` is a *directed walk* if every step follows a
directed edge `D.Adj (q.getVert k) (q.getVert (k + 1))`. -/
def IsDirWalk {D : Digraph V} {u v : V} (q : D.toSimpleGraphInclusive.Walk u v) : Prop :=
  ∀ k < q.length, D.Adj (q.getVert k) (q.getVert (k + 1))

/-- Definitional unfolding of `Digraph.IsDirWalk`. -/
lemma isDirWalk_def {D : Digraph V} {u v : V} (q : D.toSimpleGraphInclusive.Walk u v) :
    IsDirWalk q ↔ ∀ k < q.length, D.Adj (q.getVert k) (q.getVert (k + 1)) := Iff.rfl

@[simp] lemma isDirWalk_apply {D : Digraph V} {u v : V}
    (q : D.toSimpleGraphInclusive.Walk u v) :
    IsDirWalk q ↔ ∀ k < q.length, D.Adj (q.getVert k) (q.getVert (k + 1)) := Iff.rfl

/-- Taking a prefix of a directed walk yields a directed walk. -/
lemma IsDirWalk.take {D : Digraph V} {u v : V} {q : D.toSimpleGraphInclusive.Walk u v}
    (hq : IsDirWalk q) (n : ℕ) : IsDirWalk (q.take n) := by
  intro k hk
  rw [SimpleGraph.Walk.take_length, lt_min_iff] at hk
  rw [SimpleGraph.Walk.take_getVert, SimpleGraph.Walk.take_getVert,
    min_eq_right (by omega), min_eq_right (by omega)]
  exact hq k hk.2

/-- Dropping a prefix of a directed walk yields a directed walk. -/
lemma IsDirWalk.drop {D : Digraph V} {u v : V} {q : D.toSimpleGraphInclusive.Walk u v}
    (hq : IsDirWalk q) (n : ℕ) : IsDirWalk (q.drop n) := by
  intro k hk
  rw [SimpleGraph.Walk.drop_length] at hk
  rw [SimpleGraph.Walk.drop_getVert, SimpleGraph.Walk.drop_getVert,
    show n + (k + 1) = n + k + 1 by omega]
  exact hq (n + k) (by omega)

/-- Endpoints of a directed walk are related by `ReflTransGen D.Adj`. -/
lemma IsDirWalk.reflTransGen {D : Digraph V} {u v : V}
    {q : D.toSimpleGraphInclusive.Walk u v} (hq : IsDirWalk q) : ReflTransGen D.Adj u v := by
  have h : ∀ m ≤ q.length, ReflTransGen D.Adj u (q.getVert m) := fun m hm ↦ by
    induction m with
    | zero => rw [SimpleGraph.Walk.getVert_zero]
    | succ m ih => exact (ih (by omega)).tail (hq m (by omega))
  simpa using h q.length le_rfl

/-- In an acyclic digraph with topological ordering `σ`, every directed walk is a simple path. -/
lemma IsDirWalk.isPath [Fintype V] {D : Digraph V} (hD : D.IsAcyclic)
    {σ : Fin (Fintype.card V) ≃ V} (hσ : D.IsTopologicalOrdering σ) {u v : V}
    {q : D.toSimpleGraphInclusive.Walk u v} (hq : IsDirWalk q) : q.IsPath := by
  have hlt : ∀ a b, a < b → b ≤ q.length → σ.symm (q.getVert a) < σ.symm (q.getVert b) := by
    intro a b hab hb; induction b with
    | zero => omega
    | succ b ih =>
      have hadj := hq b (by omega)
      have hs := lt_of_le_of_ne (hσ.symm_le_of_adj hadj)
        (fun h ↦ hD.isLoopless.ne_of_adj hadj (σ.symm.injective h))
      by_cases h : a = b
      · subst h; exact hs
      · exact lt_trans (ih (by omega) (by omega)) hs
  rw [← SimpleGraph.Walk.IsPath.getVert_injOn_iff]; intro i hi j hj heq
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact ((hlt i j hij hj).ne (congrArg σ.symm heq)).elim
  · rfl
  · exact ((hlt j i hji hi).ne (congrArg σ.symm heq).symm).elim


/-- Every directed reachability path `ReflTransGen D.Adj u v` in an acyclic digraph `D` is
realized by a directed walk `q : D.toSimpleGraphInclusive.Walk u v`. -/
theorem IsAcyclic.exists_isDirWalk_of_reflTransGen {D : Digraph V} (hD : D.IsAcyclic) {u v : V}
    (h : ReflTransGen D.Adj u v) :
    ∃ q : D.toSimpleGraphInclusive.Walk u v, IsDirWalk q := by
  induction h with
  | refl => exact ⟨.nil, fun _ hk ↦ (Nat.not_lt_zero _ hk).elim⟩
  | @tail x y _ hxy ih =>
    obtain ⟨δ, hδ⟩ := ih
    let step : D.toSimpleGraphInclusive.Walk x y :=
      .cons (adj_toSimpleGraphInclusive_of_isAcyclic hD hxy) .nil
    refine ⟨δ.append step, fun k hk ↦ ?_⟩
    rw [SimpleGraph.Walk.length_append] at hk; dsimp only [step] at hk
    rw [length_cons_nil] at hk
    by_cases hlt : k < δ.length
    · rw [getVert_append_of_le δ step (by omega),
        getVert_append_of_le δ step (by omega)]; exact hδ k hlt
    · have hk_eq : k = δ.length := by omega
      subst hk_eq
      rw [getVert_append_of_le δ step le_rfl, SimpleGraph.Walk.getVert_length,
        getVert_append_of_ge δ step (by omega), Nat.add_sub_cancel_left]; exact hxy

/-- Minimum length of a directed walk in `D` from `v` to a vertex in `C` (or `0` when
`v ∉ D.ancestralClosure C`). -/
def colliderDist (D : Digraph V) (C : Finset V) (v : V) : ℕ := by
  classical
  exact if h : ∃ d, ∃ (c : V) (_ : c ∈ C) (q : D.toSimpleGraphInclusive.Walk v c),
    IsDirWalk q ∧ q.length = d then Nat.find h else 0

/-- Definitional unfolding of `Digraph.colliderDist`. -/
lemma colliderDist_def (D : Digraph V) (C : Finset V) (v : V) :
    colliderDist D C v = by
      classical
      exact if h : ∃ d, ∃ (c : V) (_ : c ∈ C) (q : D.toSimpleGraphInclusive.Walk v c),
        IsDirWalk q ∧ q.length = d then Nat.find h else 0 := rfl

/-- Any directed walk from `v` to `c ∈ C` bounds `colliderDist D C v` from above. -/
lemma colliderDist_le_of_dirWalk (D : Digraph V) {C : Finset V} {v c : V} (hc : c ∈ C)
    {q : D.toSimpleGraphInclusive.Walk v c} (hq : IsDirWalk q) :
    colliderDist D C v ≤ q.length := by
  classical
  have hex : ∃ d, ∃ (c : V) (_ : c ∈ C) (q : D.toSimpleGraphInclusive.Walk v c),
      IsDirWalk q ∧ q.length = d := ⟨q.length, c, hc, q, hq, rfl⟩
  simp only [colliderDist]; split_ifs
  exact Nat.find_min' hex ⟨c, hc, q, hq, rfl⟩

/-- Every vertex `v ∈ D.ancestralClosure C` in an acyclic digraph `D` admits a directed walk
to `C` of minimum length `colliderDist D C v` whose non-terminal vertices lie outside `C`. -/
theorem IsAcyclic.exists_shortest_dirWalk_to_C {D : Digraph V} (hD : D.IsAcyclic) (C : Finset V)
    {v : V} (hv : v ∈ D.ancestralClosure (C : Set V)) :
    ∃ (c : V) (_ : c ∈ C) (q : D.toSimpleGraphInclusive.Walk v c),
      IsDirWalk q ∧ q.length = colliderDist D C v ∧ ∀ s < q.length, q.getVert s ∉ C := by
  classical
  obtain ⟨c₀, hc₀, hreach⟩ := hv
  obtain ⟨q₀, hq₀⟩ := hD.exists_isDirWalk_of_reflTransGen hreach
  have hex : ∃ d, ∃ (c : V) (_ : c ∈ C) (q : D.toSimpleGraphInclusive.Walk v c),
      IsDirWalk q ∧ q.length = d := ⟨q₀.length, c₀, hc₀, q₀, hq₀, rfl⟩
  obtain ⟨c, hc, q, hq, hlen⟩ := Nat.find_spec hex
  have hdist : colliderDist D C v = Nat.find hex := by simp only [colliderDist]; split_ifs; rfl
  refine ⟨c, hc, q, hq, hlen.trans hdist.symm, fun s hs hsC ↦ Nat.find_min hex
    (by rw [SimpleGraph.Walk.take_length, Nat.min_eq_left (le_of_lt hs), ← hlen]; exact hs)
    ⟨q.getVert s, hsC, q.take s, hq.take s, rfl⟩⟩

/-- The `Finset ℕ` of interior indices `0 < k < P.length` at which `P` has a collider
`P.getVert (k - 1) → P.getVert k ← P.getVert (k + 1)`. -/
def colliderIndices (D : Digraph V) {a b : V}
    (P : D.toSimpleGraphInclusive.Walk a b) : Finset ℕ := by
  classical
  exact (Finset.Ioo 0 P.length).filter (fun k ↦
    D.Adj (P.getVert (k - 1)) (P.getVert k) ∧ D.Adj (P.getVert (k + 1)) (P.getVert k))

/-- Definitional unfolding of `Digraph.colliderIndices`. -/
lemma colliderIndices_def (D : Digraph V) {a b : V}
    (P : D.toSimpleGraphInclusive.Walk a b) :
    colliderIndices D P = by
      classical
      exact (Finset.Ioo 0 P.length).filter (fun k ↦
        D.Adj (P.getVert (k - 1)) (P.getVert k) ∧ D.Adj (P.getVert (k + 1)) (P.getVert k)) :=
  rfl

@[simp] lemma mem_colliderIndices_iff {D : Digraph V} {a b : V}
    {P : D.toSimpleGraphInclusive.Walk a b} {k : ℕ} :
    k ∈ colliderIndices D P ↔
      0 < k ∧ k < P.length ∧ D.Adj (P.getVert (k - 1)) (P.getVert k) ∧
        D.Adj (P.getVert (k + 1)) (P.getVert k) := by
  classical simp [colliderIndices, Finset.mem_Ioo, and_assoc]

private lemma colliderIndices_reverse (D : Digraph V) {a b : V}
    (P : D.toSimpleGraphInclusive.Walk a b) :
    colliderIndices D P.reverse = (colliderIndices D P).image (fun k ↦ P.length - k) := by
  ext k
  simp only [mem_colliderIndices_iff, SimpleGraph.Walk.length_reverse,
    SimpleGraph.Walk.getVert_reverse, Finset.mem_image]
  refine ⟨fun ⟨hk0, hkl, h1, h2⟩ ↦ ⟨P.length - k, ⟨by omega, by omega, h2, ?_⟩, by omega⟩, ?_⟩
  · convert h1 using 2; omega
  · rintro ⟨j, ⟨hj0, hjl, h1, h2⟩, rfl⟩
    refine ⟨by omega, by omega, ?_, ?_⟩
    · convert h2 using 2 <;> omega
    · convert h1 using 2 <;> omega

private lemma colliderIndices_dirWalk {D : Digraph V} (hD : D.IsAcyclic) {u v : V}
    {q : D.toSimpleGraphInclusive.Walk u v} (hq : IsDirWalk q) : colliderIndices D q = ∅ := by
  ext k; simp only [mem_colliderIndices_iff, Finset.notMem_empty, iff_false, not_and]
  exact fun _ hkl _ h2 ↦ hD.isOriented.not_adj_symm (hq k hkl) h2

private lemma colliderIndices_rev_dirWalk {D : Digraph V} (hD : D.IsAcyclic) {u v : V}
    {q : D.toSimpleGraphInclusive.Walk u v} (hq : IsDirWalk q) :
    colliderIndices D q.reverse = ∅ := by
  rw [colliderIndices_reverse, colliderIndices_dirWalk hD hq, Finset.image_empty]

/-- Sum of shortest directed distances from all collider vertices of `P` to `C`. -/
def sumColliderDist (D : Digraph V) (C : Finset V) {a b : V}
    (P : D.toSimpleGraphInclusive.Walk a b) : ℕ :=
  ∑ k ∈ colliderIndices D P, colliderDist D C (P.getVert k)

/-- Definitional unfolding of `Digraph.sumColliderDist`. -/
lemma sumColliderDist_def (D : Digraph V) (C : Finset V) {a b : V}
    (P : D.toSimpleGraphInclusive.Walk a b) :
    sumColliderDist D C P = ∑ k ∈ colliderIndices D P, colliderDist D C (P.getVert k) := rfl

/-- Lexicographic potential on walks `P` combining the number of colliders, the sum of
shortest directed distances from each collider to `C`, and the walk length `P.length`. -/
def trailScore [Fintype V] (D : Digraph V) (C : Finset V) {a b : V}
    (P : D.toSimpleGraphInclusive.Walk a b) : ℕ :=
  ((colliderIndices D P).card * (Fintype.card V * Fintype.card V + 1) + sumColliderDist D C P) *
    (Fintype.card V + 1) + P.length

/-- Definitional unfolding of `Digraph.trailScore`. -/
lemma trailScore_def [Fintype V] (D : Digraph V) (C : Finset V) {a b : V}
    (P : D.toSimpleGraphInclusive.Walk a b) :
    trailScore D C P =
      ((colliderIndices D P).card * (Fintype.card V * Fintype.card V + 1) +
        sumColliderDist D C P) * (Fintype.card V + 1) + P.length := rfl

private lemma sumColliderDist_le [Fintype V] {D : Digraph V} {σ : Fin (Fintype.card V) ≃ V}
    (hσ : D.IsTopologicalOrdering σ) (hD : D.IsAcyclic) {C : Finset V} {a b : V}
    {P : D.toSimpleGraphInclusive.Walk a b} (hP : D.IsActiveTrail (C : Set V) P) :
    sumColliderDist D C P ≤ Fintype.card V * Fintype.card V := by
  have hcard : (colliderIndices D P).card ≤ Fintype.card V :=
    (Finset.card_le_card fun k hk ↦ Finset.mem_range.mpr (mem_colliderIndices_iff.mp hk).2.1).trans
      ((Finset.card_range P.length).le.trans (le_of_lt hP.2.length_lt))
  have hterm : ∀ k ∈ colliderIndices D P, colliderDist D C (P.getVert k) ≤ Fintype.card V := by
    intro k hk; rw [mem_colliderIndices_iff] at hk
    have h := (hP.1.2.2 (k - 1) (by omega)).1
    rw [show k - 1 + 1 = k by omega, show k - 1 + 2 = k + 1 by omega] at h
    obtain ⟨_, _, q, hq, hlen, _⟩ := hD.exists_shortest_dirWalk_to_C C (h hk.2.2)
    rw [← hlen]; exact le_of_lt (hq.isPath hD hσ).length_lt
  exact (Finset.sum_le_card_nsmul _ _ _ hterm).trans
    (by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ hcard)

private lemma trailScore_reverse [Fintype V] (D : Digraph V) (C : Finset V) {a b : V}
    (P : D.toSimpleGraphInclusive.Walk a b) : trailScore D C P.reverse = trailScore D C P := by
  have hinj : Set.InjOn (fun k ↦ P.length - k) (colliderIndices D P : Set ℕ) := by
    intro x hx y hy hxy
    have hx' := mem_colliderIndices_iff.mp (Finset.mem_coe.mp hx)
    have hy' := mem_colliderIndices_iff.mp (Finset.mem_coe.mp hy)
    dsimp only at hxy; omega
  have hcard : (colliderIndices D P.reverse).card = (colliderIndices D P).card := by
    rw [colliderIndices_reverse, Finset.card_image_of_injOn hinj]
  have hsum : sumColliderDist D C P.reverse = sumColliderDist D C P := by
    simp only [sumColliderDist, colliderIndices_reverse]; rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := mem_colliderIndices_iff.mp hk; rw [SimpleGraph.Walk.getVert_reverse]; congr 2; omega
  simp [trailScore, hcard, hsum]

private lemma trailScore_lt_of_injOn [Fintype V] {D : Digraph V}
    {σ : Fin (Fintype.card V) ≃ V} (hσ : D.IsTopologicalOrdering σ) (hD : D.IsAcyclic)
    {C : Finset V} {a b a' b' : V} {P : D.toSimpleGraphInclusive.Walk a b}
    {P' : D.toSimpleGraphInclusive.Walk a' b'} (hP' : D.IsActiveTrail (C : Set V) P')
    (φ : ℕ → ℕ)
    (hmaps : ∀ k ∈ colliderIndices D P',
      φ k ∈ colliderIndices D P ∧
        colliderDist D C (P'.getVert k) ≤ colliderDist D C (P.getVert (φ k)))
    (hinj : Set.InjOn φ (colliderIndices D P' : Set ℕ))
    (hstrict : (∃ i ∈ colliderIndices D P, ∀ k ∈ colliderIndices D P', φ k ≠ i) ∨
      (∃ k₀ ∈ colliderIndices D P',
        colliderDist D C (P'.getVert k₀) < colliderDist D C (P.getVert (φ k₀))) ∨
      (sumColliderDist D C P' ≤ sumColliderDist D C P ∧ P'.length < P.length)) :
    trailScore D C P' < trailScore D C P := by
  have hs := sumColliderDist_le hσ hD hP'
  have hl := hP'.2.length_lt
  rcases lt_or_eq_of_le (Finset.card_le_card_of_injOn φ (fun k hk ↦ (hmaps k hk).1) hinj) with
    hcard_lt | hcard_eq
  · have hle : (colliderIndices D P').card + 1 ≤ (colliderIndices D P).card := hcard_lt
    have hmul := Nat.mul_le_mul_right (Fintype.card V * Fintype.card V + 1) hle
    have h1 : trailScore D C P' < ((colliderIndices D P').card + 1) *
        (Fintype.card V * Fintype.card V + 1) * (Fintype.card V + 1) := by
      simp only [trailScore]; nlinarith
    exact lt_of_lt_of_le h1 (((Nat.mul_le_mul_right _ hmul).trans
      (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))).trans (Nat.le_add_right _ _))
  · have himg : (colliderIndices D P').image φ = colliderIndices D P :=
      Finset.eq_of_subset_of_card_le
        (Finset.image_subset_iff.mpr fun k hk ↦ (hmaps k hk).1)
        (by rw [Finset.card_image_of_injOn hinj, hcard_eq])
    rcases hstrict with ⟨i, hi, hne⟩ | ⟨k₀, hk₀, hlt₀⟩ | ⟨hsum_le, hlen_lt⟩
    · obtain ⟨k, hk, hfk⟩ := Finset.mem_image.mp (himg ▸ hi); exact (hne k hk hfk).elim
    · have hsum_lt : sumColliderDist D C P' < sumColliderDist D C P := by
        simp only [sumColliderDist]; rw [← himg, Finset.sum_image hinj]
        exact Finset.sum_lt_sum (fun k hk ↦ (hmaps k hk).2) ⟨k₀, hk₀, hlt₀⟩
      have hle : sumColliderDist D C P' + 1 ≤ sumColliderDist D C P := hsum_lt
      simp only [trailScore, hcard_eq]; nlinarith
    · simp only [trailScore, hcard_eq]; nlinarith

private lemma isPath_append_of_disjoint {G : SimpleGraph V} {a γ b : V}
    {p : G.Walk a γ} {q : G.Walk γ b} (hp : p.IsPath) (hq : q.IsPath)
    (hdisj : ∀ u ∈ p.support, u ∈ q.support → u = γ) : (p.append q).IsPath := by
  have hmid : ∀ {i j}, i ≤ p.length → p.length < j → j ≤ p.length + q.length →
      p.getVert i = q.getVert (j - p.length) → i = j := by
    intro i j hip hjp hjlen heq
    have hγ := hdisj _ (p.getVert_mem_support i) (heq ▸ q.getVert_mem_support (j - p.length))
    have hi : i = p.length := hp.getVert_injOn (by rw [Set.mem_Iic]; exact hip)
      (Set.mem_Iic.mpr le_rfl) (hγ.trans p.getVert_length.symm)
    have hj : j - p.length = 0 := hq.getVert_injOn (by rw [Set.mem_Iic]; omega)
      (by rw [Set.mem_Iic]; exact Nat.zero_le _)
      ((heq.symm.trans hγ).trans q.getVert_zero.symm)
    omega
  rw [← SimpleGraph.Walk.IsPath.getVert_injOn_iff]; intro i hi j hj heq
  rw [Set.mem_Iic, SimpleGraph.Walk.length_append] at hi hj
  rcases le_or_gt i p.length with hip | hip <;> rcases le_or_gt j p.length with hjp | hjp
  · rw [Digraph.getVert_append_of_le p q hip, Digraph.getVert_append_of_le p q hjp] at heq
    exact hp.getVert_injOn (by rw [Set.mem_Iic]; exact hip)
      (by rw [Set.mem_Iic]; exact hjp) heq
  · rw [Digraph.getVert_append_of_le p q hip, Digraph.getVert_append_of_ge p q (by omega)] at heq
    exact hmid hip hjp hj heq
  · rw [Digraph.getVert_append_of_ge p q (by omega), Digraph.getVert_append_of_le p q hjp] at heq
    exact (hmid hjp hip hi heq.symm).symm
  · rw [Digraph.getVert_append_of_ge p q (by omega),
      Digraph.getVert_append_of_ge p q (by omega)] at heq
    have hij := hq.getVert_injOn (by rw [Set.mem_Iic]; omega)
      (by rw [Set.mem_Iic]; omega) heq
    omega

private lemma isActiveTrail_reverse {D : Digraph V} {C : Set V} {a b : V}
    {P : D.toSimpleGraphInclusive.Walk a b} (hP : D.IsActiveTrail C P) :
    D.IsActiveTrail C P.reverse := by
  refine ⟨?_, hP.2.reverse⟩; rw [Digraph.isActiveWalk_iff]
  refine ⟨hP.1.2.1, hP.1.1, fun k hk ↦ ?_⟩
  rw [SimpleGraph.Walk.length_reverse] at hk
  rw [SimpleGraph.Walk.getVert_reverse, SimpleGraph.Walk.getVert_reverse,
    SimpleGraph.Walk.getVert_reverse]
  obtain ⟨hcol, hnon⟩ := hP.1.2.2 (P.length - (k + 2)) (by omega)
  rw [show P.length - (k + 2) + 1 = P.length - (k + 1) by omega,
    show P.length - (k + 2) + 2 = P.length - k by omega] at hcol hnon
  exact ⟨fun hc ↦ hcol ⟨hc.2, hc.1⟩, fun hnc ↦ hnon fun hc ↦ hnc ⟨hc.2, hc.1⟩⟩

/-- Whenever `A` and `B` are not d-separated given `C`, there exists an active trail
between `A` and `B` minimizing `trailScore D C`. -/
theorem exists_min_trailScore [Fintype V] {D : Digraph V} {A B C : Finset V}
    (hnot : ¬ D.DSeparated (A : Set V) (B : Set V) (C : Set V)) :
    ∃ (a : V) (_ : a ∈ A) (b : V) (_ : b ∈ B) (P : D.toSimpleGraphInclusive.Walk a b),
      D.IsActiveTrail (C : Set V) P ∧
        ∀ (a' : V) (_ : a' ∈ A) (b' : V) (_ : b' ∈ B)
          (P' : D.toSimpleGraphInclusive.Walk a' b'),
          D.IsActiveTrail (C : Set V) P' → trailScore D C P ≤ trailScore D C P' := by
  classical
  rw [Digraph.dSeparated_iff] at hnot; push Not at hnot
  obtain ⟨a₀, ha₀, b₀, hb₀, P₀, hP₀⟩ := hnot
  let Pred : ℕ → Prop := fun s ↦ ∃ (a : V) (_ : a ∈ A) (b : V) (_ : b ∈ B)
    (P : D.toSimpleGraphInclusive.Walk a b), D.IsActiveTrail (C : Set V) P ∧ trailScore D C P = s
  have hex : ∃ s, Pred s := ⟨trailScore D C P₀, a₀, ha₀, b₀, hb₀, P₀, hP₀, rfl⟩
  obtain ⟨a, ha, b, hb, P, hP, hscore⟩ := Nat.find_spec hex
  exact ⟨a, ha, b, hb, P, hP, fun a' ha' b' hb' P' hP' ↦
    hscore ▸ Nat.find_min' hex ⟨a', ha', b', hb', P', hP', rfl⟩⟩

private lemma minTrail_no_interior_mem_A [Fintype V] {D : Digraph V}
    {σ : Fin (Fintype.card V) ≃ V} (hσ : D.IsTopologicalOrdering σ) (hD : D.IsAcyclic)
    {A B C : Finset V} (hAC : Disjoint A C) {a b : V} (hb : b ∈ B)
    {P : D.toSimpleGraphInclusive.Walk a b} (hP : D.IsActiveTrail (C : Set V) P)
    (hmin : ∀ a' ∈ A, ∀ b' ∈ B, ∀ P' : D.toSimpleGraphInclusive.Walk a' b',
      D.IsActiveTrail (C : Set V) P' → trailScore D C P ≤ trailScore D C P')
    {k : ℕ} (hk0 : 0 < k) (hkl : k ≤ P.length) : P.getVert k ∉ A := by
  intro hkA
  have hP' : D.IsActiveTrail (C : Set V) (P.drop k) := by
    refine ⟨?_, hP.2.drop k⟩; rw [Digraph.isActiveWalk_iff]
    refine ⟨fun hC ↦ Finset.disjoint_left.mp hAC hkA hC, hP.1.2.1, fun m hm ↦ ?_⟩
    rw [SimpleGraph.Walk.drop_length] at hm; simp only [SimpleGraph.Walk.drop_getVert]
    convert hP.1.2.2 (k + m) (by omega) using 3
  have hmaps : ∀ m ∈ colliderIndices D (P.drop k),
      k + m ∈ colliderIndices D P ∧
        colliderDist D C ((P.drop k).getVert m) ≤ colliderDist D C (P.getVert (k + m)) := by
    intro m hm
    rw [mem_colliderIndices_iff, SimpleGraph.Walk.drop_length, SimpleGraph.Walk.drop_getVert,
      SimpleGraph.Walk.drop_getVert, SimpleGraph.Walk.drop_getVert] at hm
    rw [SimpleGraph.Walk.drop_getVert]
    refine ⟨mem_colliderIndices_iff.mpr ⟨by omega, by omega, ?_, hm.2.2.2⟩, le_rfl⟩
    convert hm.2.2.1 using 2; omega
  have hinj : Set.InjOn (k + ·) (colliderIndices D (P.drop k) : Set ℕ) :=
    fun _ _ _ _ h ↦ by dsimp only at h; omega
  have hsum_le : sumColliderDist D C (P.drop k) ≤ sumColliderDist D C P := by
    simp only [sumColliderDist]
    calc
      ∑ m ∈ colliderIndices D (P.drop k), colliderDist D C ((P.drop k).getVert m)
        = ∑ m ∈ colliderIndices D (P.drop k), colliderDist D C (P.getVert (k + m)) :=
          Finset.sum_congr rfl fun m _ ↦ by rw [SimpleGraph.Walk.drop_getVert]
      _ = ∑ j ∈ (colliderIndices D (P.drop k)).image (k + ·), colliderDist D C (P.getVert j) :=
          (Finset.sum_image (f := fun j ↦ colliderDist D C (P.getVert j)) hinj).symm
      _ ≤ ∑ j ∈ colliderIndices D P, colliderDist D C (P.getVert j) :=
          Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun m hm ↦ (hmaps m hm).1)
  exact not_lt_of_ge (hmin _ hkA _ hb (P.drop k) hP')
    (trailScore_lt_of_injOn hσ hD hP' (k + ·) hmaps hinj
      (.inr (.inr ⟨hsum_le, by rw [SimpleGraph.Walk.drop_length]; omega⟩)))

private lemma minTrail_no_interior_mem_B [Fintype V] {D : Digraph V}
    {σ : Fin (Fintype.card V) ≃ V} (hσ : D.IsTopologicalOrdering σ) (hD : D.IsAcyclic)
    {A B C : Finset V} (hBC : Disjoint B C) {a b : V} (ha : a ∈ A)
    {P : D.toSimpleGraphInclusive.Walk a b} (hP : D.IsActiveTrail (C : Set V) P)
    (hmin : ∀ a' ∈ A, ∀ b' ∈ B, ∀ P' : D.toSimpleGraphInclusive.Walk a' b',
      D.IsActiveTrail (C : Set V) P' → trailScore D C P ≤ trailScore D C P')
    {k : ℕ} (hkl : k < P.length) : P.getVert k ∉ B := by
  have hmin_rev : ∀ b' ∈ B, ∀ a' ∈ A, ∀ P' : D.toSimpleGraphInclusive.Walk b' a',
      D.IsActiveTrail (C : Set V) P' → trailScore D C P.reverse ≤ trailScore D C P' := by
    intro b' hb' a' ha' P' hP'
    rw [trailScore_reverse, ← trailScore_reverse D C P']
    exact hmin a' ha' b' hb' P'.reverse (isActiveTrail_reverse hP')
  have hnot := minTrail_no_interior_mem_A hσ hD hBC ha (isActiveTrail_reverse hP) hmin_rev
    (k := P.length - k) (by omega) (by simp)
  rw [SimpleGraph.Walk.getVert_reverse, Nat.sub_sub_self (le_of_lt hkl)] at hnot; exact hnot

private lemma dirWalk_vee_contradiction [Fintype V] {D : Digraph V}
    {σ : Fin (Fintype.card V) ≃ V} (hσ : D.IsTopologicalOrdering σ) (hD : D.IsAcyclic)
    {A B C : Finset V} {a b : V} (ha : a ∈ A) (hb : b ∈ B)
    {P : D.toSimpleGraphInclusive.Walk a b} (hP : D.IsActiveTrail (C : Set V) P)
    (hmin : ∀ a' ∈ A, ∀ b' ∈ B, ∀ P' : D.toSimpleGraphInclusive.Walk a' b',
      D.IsActiveTrail (C : Set V) P' → trailScore D C P ≤ trailScore D C P')
    {u_idx v_idx : ℕ} (huv : u_idx < v_idx) (hv_le : v_idx ≤ P.length) {z : V}
    (F : D.toSimpleGraphInclusive.Walk (P.getVert u_idx) z)
    (R : D.toSimpleGraphInclusive.Walk (P.getVert v_idx) z)
    (hW_pos : 0 < F.length + R.length) (hF : IsDirWalk F) (hR : IsDirWalk R)
    (hF_notC : ∀ s < F.length, F.getVert s ∉ C) (hR_notC : ∀ s < R.length, R.getVert s ∉ C)
    (hF_disj : ∀ s, 0 < s → s < F.length → F.getVert s ∉ P.support)
    (hR_disj : ∀ s, 0 < s → s < R.length → R.getVert s ∉ P.support)
    (hz_notP : 0 < F.length → 0 < R.length → z ∉ P.support)
    (hFR_disj : ∀ s₁ ≤ F.length, ∀ s₂ ≤ R.length,
      F.getVert s₁ = R.getVert s₂ → s₁ = F.length ∧ s₂ = R.length)
    (hz_anc : z ∈ D.ancestralClosure (C : Set V))
    (h_end : (F.length = 0 ∧ 0 < R.length ∧ v_idx ∈ colliderIndices D P ∧
        colliderDist D C z < colliderDist D C (P.getVert v_idx)) ∨
      (0 < F.length ∧ R.length = 0 ∧ u_idx ∈ colliderIndices D P ∧
        colliderDist D C z < colliderDist D C (P.getVert u_idx)) ∨
      (0 < F.length ∧ 0 < R.length ∧ u_idx ∈ colliderIndices D P ∧ v_idx ∈ colliderIndices D P ∧
        colliderDist D C z < colliderDist D C (P.getVert u_idx))) : False := by
  let W : D.toSimpleGraphInclusive.Walk (P.getVert u_idx) (P.getVert v_idx) := F.append R.reverse
  let P' := (P.take u_idx).append (W.append (P.drop v_idx))
  have hu_le : u_idx ≤ P.length := le_of_lt (lt_of_lt_of_le huv hv_le)
  have hW_len : W.length = F.length + R.length := by simp [W]
  have hW_le : ∀ s ≤ F.length, W.getVert s = F.getVert s := fun s hs ↦
    Digraph.getVert_append_of_le F R.reverse hs
  have hW_ge : ∀ s, F.length ≤ s → s ≤ F.length + R.length →
      W.getVert s = R.getVert (F.length + R.length - s) := fun s hs1 hs2 ↦ by
    rw [Digraph.getVert_append_of_ge F R.reverse hs1, SimpleGraph.Walk.getVert_reverse]
    congr 1; omega
  have hW_path : W.IsPath := by
    refine isPath_append_of_disjoint (hF.isPath hD hσ) (hR.isPath hD hσ).reverse fun u hu1 hu2 ↦ ?_
    obtain ⟨s₁, hs₁_eq, hs₁_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hu1
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hu2
    obtain ⟨s₂, hs₂_eq, hs₂_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hu2
    have hs₁_eq' := (hFR_disj s₁ hs₁_le s₂ hs₂_le (hs₁_eq.trans hs₂_eq.symm)).1
    rw [← hs₁_eq, hs₁_eq', F.getVert_length]
  have hW_disj : ∀ s, 0 < s → s < W.length → W.getVert s ∉ P.support := by
    intro s hs0 hslt; rw [hW_len] at hslt
    rcases lt_trichotomy s F.length with h1 | h2 | h3
    · rw [hW_le s (le_of_lt h1)]; exact hF_disj s hs0 h1
    · rw [hW_le s (le_of_eq h2), h2, F.getVert_length]; exact hz_notP (by omega) (by omega)
    · rw [hW_ge s (le_of_lt h3) (le_of_lt hslt)]; exact hR_disj _ (by omega) (by omega)
  have hlen : P'.length = u_idx + (W.length + (P.length - v_idx)) := by
    simp [P', Nat.min_eq_left hu_le]
  have hle : ∀ k ≤ u_idx, P'.getVert k = P.getVert k := fun k hk ↦ by
    simp only [P']
    rw [Digraph.getVert_append_of_le (P.take u_idx) _ (by simp [Nat.min_eq_left hu_le]; omega),
      SimpleGraph.Walk.take_getVert, Nat.min_eq_right hk]
  have hmid : ∀ k, u_idx ≤ k → k ≤ u_idx + W.length → P'.getVert k = W.getVert (k - u_idx) := by
    intro k hk1 hk2; simp only [P']
    rw [Digraph.getVert_append_of_ge (P.take u_idx) _ (by simp [Nat.min_eq_left hu_le]; omega),
      Digraph.getVert_append_of_le W (P.drop v_idx) (by simp [Nat.min_eq_left hu_le]; omega)]
    congr 1; simp [Nat.min_eq_left hu_le]
  have hge : ∀ k, u_idx + W.length ≤ k → k ≤ u_idx + (W.length + (P.length - v_idx)) →
      P'.getVert k = P.getVert (k - (u_idx + W.length) + v_idx) := by
    intro k hk1 _; simp only [P']
    rw [Digraph.getVert_append_of_ge (P.take u_idx) _ (by simp [Nat.min_eq_left hu_le]; omega),
      Digraph.getVert_append_of_ge W (P.drop v_idx) (by simp [Nat.min_eq_left hu_le]; omega)]
    simp only [SimpleGraph.Walk.drop_getVert, SimpleGraph.Walk.take_length,
      Nat.min_eq_left hu_le]; congr 1; omega
  have hWD_path : (W.append (P.drop v_idx)).IsPath := by
    refine isPath_append_of_disjoint hW_path (hP.2.drop v_idx) fun u hu1 hu2 ↦ ?_
    obtain ⟨s, hs_eq, hs_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hu1
    obtain ⟨m, hm_eq, hm_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hu2
    rw [SimpleGraph.Walk.drop_length] at hm_le; rw [SimpleGraph.Walk.drop_getVert] at hm_eq
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · have := hP.2.getVert_injOn (by rw [Set.mem_Iic]; exact hu_le)
        (by rw [Set.mem_Iic]; omega) ((W.getVert_zero.symm.trans hs_eq).trans hm_eq.symm)
      omega
    · rcases lt_or_eq_of_le hs_le with hslt | rfl
      · exact (hW_disj s hs0 hslt (hs_eq ▸ hm_eq ▸ P.getVert_mem_support (v_idx + m))).elim
      · exact hs_eq.symm.trans W.getVert_length
  have hP'_path : P'.IsPath := by
    refine isPath_append_of_disjoint (hP.2.take u_idx) hWD_path fun u hu1 hu2 ↦ ?_
    obtain ⟨m, hm_eq, hm_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hu1
    rw [SimpleGraph.Walk.take_length, Nat.min_eq_left hu_le] at hm_le
    rw [SimpleGraph.Walk.take_getVert, Nat.min_eq_right hm_le] at hm_eq
    simp only [SimpleGraph.Walk.support_append] at hu2
    rcases List.mem_append.mp hu2 with huW | huD
    · obtain ⟨s, hs_eq, hs_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp huW
      rcases Nat.eq_zero_or_pos s with rfl | hs0
      · exact hs_eq.symm.trans W.getVert_zero
      · rcases lt_or_eq_of_le hs_le with hslt | rfl
        · exact (hW_disj s hs0 hslt (hs_eq ▸ hm_eq ▸ P.getVert_mem_support m)).elim
        · have := hP.2.getVert_injOn (by rw [Set.mem_Iic]; omega)
            (by rw [Set.mem_Iic]; exact hv_le)
            ((hm_eq.trans hs_eq.symm).trans W.getVert_length)
          omega
    · obtain ⟨r, hr_eq, hr_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp
        (List.mem_of_mem_tail huD)
      rw [SimpleGraph.Walk.drop_length] at hr_le; rw [SimpleGraph.Walk.drop_getVert] at hr_eq
      have := hP.2.getVert_injOn (by rw [Set.mem_Iic]; omega)
        (by rw [Set.mem_Iic]; omega) (hm_eq.trans hr_eq.symm)
      omega
  have hW_int : ∀ s, s + 1 < W.length →
      (D.Adj (W.getVert s) (W.getVert (s + 1)) ∧ D.Adj (W.getVert (s + 2)) (W.getVert (s + 1)) →
          W.getVert (s + 1) ∈ D.ancestralClosure (C : Set V)) ∧
        (¬ (D.Adj (W.getVert s) (W.getVert (s + 1)) ∧
            D.Adj (W.getVert (s + 2)) (W.getVert (s + 1))) → W.getVert (s + 1) ∉ (C : Set V)) := by
    intro s hs; rw [hW_len] at hs
    rcases lt_trichotomy (s + 1) F.length with h1 | heq | h2
    · rw [hW_le s (by omega), hW_le (s + 1) (by omega), hW_le (s + 2) (by omega)]
      exact ⟨fun ⟨_, hrev⟩ ↦ (hD.isOriented.not_adj_symm (hF (s + 1) h1) hrev).elim,
        fun _ ↦ hF_notC (s + 1) h1⟩
    · rw [hW_le s (by omega), hW_le (s + 1) (by omega), hW_ge (s + 2) (by omega) (by omega),
        heq, F.getVert_length]
      have hadj1 : D.Adj (F.getVert s) z := by
        simpa [heq] using hF s (by omega)
      have hadj2 : D.Adj (R.getVert (F.length + R.length - (s + 2))) z := by
        have h := hR (F.length + R.length - (s + 2)) (by omega)
        rw [show F.length + R.length - (s + 2) + 1 = R.length by omega, R.getVert_length] at h
        exact h
      exact ⟨fun _ ↦ hz_anc, fun hnc ↦ (hnc ⟨hadj1, hadj2⟩).elim⟩
    · rw [hW_ge s (by omega) (by omega), hW_ge (s + 1) (by omega) (by omega),
        hW_ge (s + 2) (by omega) (by omega)]
      have hadjR : D.Adj (R.getVert (F.length + R.length - (s + 1)))
          (R.getVert (F.length + R.length - s)) := by
        convert hR (F.length + R.length - (s + 1)) (by omega) using 2; omega
      exact ⟨fun ⟨hrev, _⟩ ↦ (hD.isOriented.not_adj_symm hadjR hrev).elim,
        fun _ ↦ hR_notC _ (by omega)⟩
  have hP'_act : D.IsActiveTrail (C : Set V) P' := by
    refine ⟨?_, hP'_path⟩; rw [Digraph.isActiveWalk_iff]
    refine ⟨hP.1.1, hP.1.2.1, fun k hk ↦ ?_⟩; rw [hlen] at hk
    rcases lt_trichotomy (k + 1) u_idx with hlt1 | heq1 | hgt1
    · rw [hle k (by omega), hle (k + 1) (by omega), hle (k + 2) (by omega)]
      exact hP.1.2.2 k (by omega)
    · rw [hle k (by omega), hle (k + 1) (by omega), hmid (k + 2) (by omega) (by omega)]
      rw [show k = u_idx - 1 by omega, show u_idx - 1 + 1 = u_idx by omega,
        show u_idx - 1 + 2 - u_idx = 1 by omega]
      rcases Nat.eq_zero_or_pos F.length with hF0 | hFpos
      · rw [hW_ge 1 (by omega) (by omega), hF0, Nat.zero_add]
        have hz_eq : P.getVert u_idx = z := by simpa [hF0] using F.getVert_length
        have hadjRz : D.Adj (R.getVert (R.length - 1)) z := by
          have h := hR (R.length - 1) (by omega)
          rw [Nat.sub_add_cancel (by omega), R.getVert_length] at h; exact h
        have hadjR : D.Adj (R.getVert (R.length - 1)) (P.getVert u_idx) := hz_eq.symm ▸ hadjRz
        refine ⟨fun _ ↦ hz_eq ▸ hz_anc, fun hnc hmem ↦ ?_⟩
        by_cases hcolP : D.Adj (P.getVert (u_idx - 1)) (P.getVert u_idx)
        · exact hnc ⟨hcolP, hadjR⟩
        · exact (hP.1.2.2 (u_idx - 1) (by omega)).2
            (fun hcP ↦ hcolP (by convert hcP.1 using 2; omega)) (by convert hmem using 2; omega)
      · rw [hW_le 1 hFpos]
        have hadjF : D.Adj (P.getVert u_idx) (F.getVert 1) := by simpa using hF 0 hFpos
        exact ⟨fun ⟨_, hrev⟩ ↦ (hD.isOriented.not_adj_symm hadjF hrev).elim,
          fun _ ↦ by simpa using hF_notC 0 hFpos⟩
    · rcases lt_trichotomy (k + 1) (u_idx + W.length) with hlt2 | heq2 | hgt2
      · rw [hmid k (by omega) (by omega), hmid (k + 1) (by omega) (by omega),
          hmid (k + 2) (by omega) (by omega), show k + 1 - u_idx = (k - u_idx) + 1 by omega,
          show k + 2 - u_idx = (k - u_idx) + 2 by omega]
        exact hW_int (k - u_idx) (by omega)
      · rw [hmid k (by omega) (by omega), hge (k + 1) (by omega) (by omega),
          hge (k + 2) (by omega) (by omega), show k - u_idx = W.length - 1 by omega,
          show k + 1 - (u_idx + W.length) + v_idx = v_idx by omega,
          show k + 2 - (u_idx + W.length) + v_idx = v_idx + 1 by omega]
        rcases Nat.eq_zero_or_pos R.length with hR0 | hRpos
        · rw [hW_len, hR0, Nat.add_zero, hW_le (F.length - 1) (by omega)]
          have hz_eq : P.getVert v_idx = z := by simpa [hR0] using R.getVert_length
          have hadjFz : D.Adj (F.getVert (F.length - 1)) z := by
            have h := hF (F.length - 1) (by omega)
            rw [Nat.sub_add_cancel (by omega), F.getVert_length] at h; exact h
          have hadjF : D.Adj (F.getVert (F.length - 1)) (P.getVert v_idx) := hz_eq.symm ▸ hadjFz
          refine ⟨fun _ ↦ hz_eq ▸ hz_anc, fun hnc hmem ↦ ?_⟩
          by_cases hcolP : D.Adj (P.getVert (v_idx + 1)) (P.getVert v_idx)
          · exact hnc ⟨hadjF, hcolP⟩
          · exact (hP.1.2.2 (v_idx - 1) (by omega)).2
              (fun hcP ↦ hcolP (by
                have h := hcP.2
                rw [show v_idx - 1 + 2 = v_idx + 1 by omega,
                  show v_idx - 1 + 1 = v_idx by omega] at h
                exact h))
              (by rw [show v_idx - 1 + 1 = v_idx by omega]; exact hmem)
        · rw [hW_len, hW_ge (F.length + R.length - 1) (by omega) (by omega),
            show F.length + R.length - (F.length + R.length - 1) = 1 by omega]
          have hadjR : D.Adj (P.getVert v_idx) (R.getVert 1) := by simpa using hR 0 hRpos
          exact ⟨fun ⟨hrev, _⟩ ↦ (hD.isOriented.not_adj_symm hadjR hrev).elim,
            fun _ ↦ by simpa using hR_notC 0 hRpos⟩
      · rw [hge k (by omega) (by omega), hge (k + 1) (by omega) (by omega),
          hge (k + 2) (by omega) (by omega),
          show k + 1 - (u_idx + W.length) + v_idx = (k - (u_idx + W.length) + v_idx) + 1 by omega,
          show k + 2 - (u_idx + W.length) + v_idx = (k - (u_idx + W.length) + v_idx) + 2 by omega]
        exact hP.1.2.2 (k - (u_idx + W.length) + v_idx) (by omega)
  let bridge_pt := u_idx + F.length
  have hbridge_val : P'.getVert bridge_pt = z := by
    rw [hmid bridge_pt (by omega) (by omega), Nat.add_sub_cancel_left, hW_le F.length le_rfl,
      F.getVert_length]
  have hk_cases : ∀ k ∈ colliderIndices D P',
      k < u_idx ∨ k = bridge_pt ∨ u_idx + W.length < k := by
    intro k hk; rw [mem_colliderIndices_iff] at hk; rw [hlen] at hk
    rcases lt_trichotomy k u_idx with h1 | rfl | h1
    · exact .inl h1
    · rcases Nat.eq_zero_or_pos F.length with hF0 | hFpos
      · exact .inr (.inl (by dsimp only [bridge_pt]; omega))
      · rw [hle (k - 1) (by omega), hle k le_rfl, hmid (k + 1) (by omega) (by omega),
          Nat.add_sub_cancel_left, hW_le 1 hFpos] at hk
        exact (hD.isOriented.not_adj_symm (by simpa using hF 0 hFpos) hk.2.2.2).elim
    · rcases lt_trichotomy k (u_idx + W.length) with h2 | rfl | h2
      · rw [hmid (k - 1) (by omega) (by omega), hmid k (by omega) (by omega),
          hmid (k + 1) (by omega) (by omega)] at hk
        rcases lt_trichotomy (k - u_idx) F.length with h3 | heq3 | h3
        · rw [hW_le (k - 1 - u_idx) (by omega), hW_le (k - u_idx) (by omega),
            hW_le (k + 1 - u_idx) (by omega)] at hk
          have hadjF : D.Adj (F.getVert (k - u_idx)) (F.getVert (k + 1 - u_idx)) := by
            convert hF (k - u_idx) (by omega) using 2; omega
          exact (hD.isOriented.not_adj_symm hadjF hk.2.2.2).elim
        · exact .inr (.inl (by dsimp only [bridge_pt]; omega))
        · rw [hW_ge (k - 1 - u_idx) (by omega) (by omega),
            hW_ge (k - u_idx) (by omega) (by omega),
            hW_ge (k + 1 - u_idx) (by omega) (by omega)] at hk
          have hadjR : D.Adj (R.getVert (F.length + R.length - (k - u_idx)))
              (R.getVert (F.length + R.length - (k - 1 - u_idx))) := by
            convert hR (F.length + R.length - (k - u_idx)) (by omega) using 2; omega
          exact (hD.isOriented.not_adj_symm hadjR hk.2.2.1).elim
      · rcases Nat.eq_zero_or_pos R.length with hR0 | hRpos
        · exact .inr (.inl (by dsimp only [bridge_pt]; omega))
        · rw [hmid (u_idx + W.length - 1) (by omega) (by omega),
            hge (u_idx + W.length) le_rfl (by omega),
            show u_idx + W.length - 1 - u_idx = W.length - 1 by omega,
            show u_idx + W.length - (u_idx + W.length) + v_idx = v_idx by omega,
            hW_len, hW_ge (F.length + R.length - 1) (by omega) (by omega),
            show F.length + R.length - (F.length + R.length - 1) = 1 by omega] at hk
          exact (hD.isOriented.not_adj_symm (by simpa using hR 0 hRpos) hk.2.2.1).elim
      · exact .inr (.inr h2)
  let target := if F.length = 0 then v_idx else u_idx
  let φ : ℕ → ℕ := fun k ↦ if k < u_idx then k else if k = bridge_pt then target else
    k - (u_idx + W.length) + v_idx
  have htarget_col : target ∈ colliderIndices D P := by
    dsimp only [target]; split_ifs with hF0
    · rcases h_end with ⟨_, _, hv, _⟩ | ⟨hpos, _⟩ | ⟨hpos, _⟩
      · exact hv
      · omega
      · omega
    · rcases h_end with ⟨h0, _⟩ | ⟨_, _, hu, _⟩ | ⟨_, _, hu, _⟩
      · exact (hF0 h0).elim
      · exact hu
      · exact hu
  have htarget_lt : colliderDist D C (P'.getVert bridge_pt) <
      colliderDist D C (P.getVert target) := by
    rw [hbridge_val]; dsimp only [target]; split_ifs with hF0
    · rcases h_end with ⟨_, _, _, hlt⟩ | ⟨hpos, _⟩ | ⟨hpos, _⟩
      · exact hlt
      · omega
      · omega
    · rcases h_end with ⟨h0, _⟩ | ⟨_, _, _, hlt⟩ | ⟨_, _, _, _, hlt⟩
      · exact (hF0 h0).elim
      · exact hlt
      · exact hlt
  have hmaps : ∀ k ∈ colliderIndices D P',
      φ k ∈ colliderIndices D P ∧
        colliderDist D C (P'.getVert k) ≤ colliderDist D C (P.getVert (φ k)) := by
    intro k hk; have hkc := hk_cases k hk
    rw [mem_colliderIndices_iff] at hk; rw [hlen] at hk
    rcases hkc with h1 | rfl | h2
    · have hφ : φ k = k := by dsimp only [φ]; split_ifs; rfl
      rw [hφ, hle k (by omega)]
      rw [hle (k - 1) (by omega), hle k (by omega), hle (k + 1) (by omega)] at hk
      exact ⟨mem_colliderIndices_iff.mpr ⟨hk.1, by omega, hk.2.2⟩, le_rfl⟩
    · simp only [φ, show ¬ (bridge_pt < u_idx) by dsimp [bridge_pt]; omega, ↓reduceIte]
      exact ⟨htarget_col, le_of_lt htarget_lt⟩
    · simp only [φ, show ¬ (k < u_idx) by omega,
        show k ≠ bridge_pt by dsimp [bridge_pt]; omega, ↓reduceIte]
      rw [hge k (by omega) (by omega)]
      rw [hge (k - 1) (by omega) (by omega), hge k (by omega) (by omega),
        hge (k + 1) (by omega) (by omega)] at hk
      refine ⟨mem_colliderIndices_iff.mpr ⟨by omega, by omega, ?_, ?_⟩, le_rfl⟩
      · convert hk.2.2.1 using 2; omega
      · convert hk.2.2.2 using 2; omega
  have hinj : Set.InjOn φ (colliderIndices D P' : Set ℕ) := by
    intro x hx y hy hxy
    have hxc := hk_cases x (Finset.mem_coe.mp hx)
    have hyc := hk_cases y (Finset.mem_coe.mp hy)
    have ht_ge : u_idx ≤ target := by dsimp only [target]; split_ifs <;> omega
    have ht_le : target ≤ v_idx := by dsimp only [target]; split_ifs <;> omega
    dsimp only [φ] at hxy; split_ifs at hxy <;> omega
  have hstrict : (∃ m ∈ colliderIndices D P, ∀ k ∈ colliderIndices D P', φ k ≠ m) ∨
      (∃ k₀ ∈ colliderIndices D P',
        colliderDist D C (P'.getVert k₀) < colliderDist D C (P.getVert (φ k₀))) ∨
      (sumColliderDist D C P' ≤ sumColliderDist D C P ∧ P'.length < P.length) := by
    by_cases hmid_col : bridge_pt ∈ colliderIndices D P'
    · refine .inr (.inl ⟨bridge_pt, hmid_col, ?_⟩)
      simp only [φ, show ¬ (bridge_pt < u_idx) by dsimp [bridge_pt]; omega, ↓reduceIte]
      exact htarget_lt
    · refine .inl ⟨target, htarget_col, fun k hk hfk ↦ ?_⟩
      have hkc := hk_cases k hk
      have ht_ge : u_idx ≤ target := by dsimp only [target]; split_ifs <;> omega
      have ht_le : target ≤ v_idx := by dsimp only [target]; split_ifs <;> omega
      dsimp only [φ] at hfk; split_ifs at hfk with h1 h2
      · omega
      · subst h2; exact hmid_col hk
      · omega
  exact not_lt_of_ge (hmin a ha b hb P' hP'_act)
    (trailScore_lt_of_injOn hσ hD hP'_act φ hmaps hinj hstrict)

/-- Along a minimum-score active trail `P`, a shortest directed walk `Q` from a collider
`P.getVert i` to `C` intersects `P` only at its starting vertex `(0, i)`. -/
theorem IsAcyclic.minTrail_dirWalk_inter_eq_start [Fintype V] {D : Digraph V}
    {σ : Fin (Fintype.card V) ≃ V} (hσ : D.IsTopologicalOrdering σ) (hD : D.IsAcyclic)
    {A B C : Finset V} {a b : V} (ha : a ∈ A) (hb : b ∈ B)
    {P : D.toSimpleGraphInclusive.Walk a b} (hP : D.IsActiveTrail (C : Set V) P)
    (hmin : ∀ a' ∈ A, ∀ b' ∈ B, ∀ P' : D.toSimpleGraphInclusive.Walk a' b',
      D.IsActiveTrail (C : Set V) P' → trailScore D C P ≤ trailScore D C P')
    {i : ℕ} (hi : i ∈ colliderIndices D P) {c : V} (hc : c ∈ C)
    {Q : D.toSimpleGraphInclusive.Walk (P.getVert i) c} (hQ : IsDirWalk Q)
    (hlenQ : Q.length = colliderDist D C (P.getVert i))
    (hQ_notC : ∀ s < Q.length, Q.getVert s ∉ C)
    {t j : ℕ} (ht_le : t ≤ Q.length) (hj_le : j ≤ P.length)
    (hQP : Q.getVert t = P.getVert j) : t = 0 ∧ j = i := by
  classical
  suffices ht0 : t = 0 by
    subst ht0
    exact ⟨rfl, hP.2.getVert_injOn (by rw [Set.mem_Iic]; exact hj_le)
      (by rw [Set.mem_Iic]; exact le_of_lt (mem_colliderIndices_iff.mp hi).2.1)
      (hQP.symm.trans Q.getVert_zero)⟩
  by_contra ht_ne
  have hex : ∃ s, 0 < s ∧ s ≤ Q.length ∧ Q.getVert s ∈ P.support :=
    ⟨t, Nat.pos_of_ne_zero ht_ne, ht_le, hQP ▸ P.getVert_mem_support j⟩
  let t₀ := Nat.find hex
  obtain ⟨ht₀_pos, ht₀_le, ht₀_mem⟩ := Nat.find_spec hex
  have ht₀_le' : t₀ ≤ Q.length := ht₀_le
  have hfirst : ∀ s, 0 < s → s < t₀ → Q.getVert s ∉ P.support := fun s hs0 hslt hmem ↦
    Nat.find_min hex hslt ⟨hs0, le_of_lt (lt_of_lt_of_le hslt ht₀_le'), hmem⟩
  obtain ⟨j₀, hPj₀, hj₀_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp ht₀_mem
  have hj₀_ne : j₀ ≠ i := fun heq ↦ by
    have := (hQ.isPath hD hσ).getVert_injOn (by rw [Set.mem_Iic]; exact ht₀_le')
      (by rw [Set.mem_Iic]; exact Nat.zero_le _)
      (hPj₀.symm.trans ((congrArg P.getVert heq).trans Q.getVert_zero.symm))
    omega
  have hi_mem := mem_colliderIndices_iff.mp hi
  have hz_anc : P.getVert j₀ ∈ D.ancestralClosure (C : Set V) :=
    hPj₀ ▸ ⟨c, hc, (hQ.drop t₀).reflTransGen⟩
  have hdist_lt : colliderDist D C (P.getVert j₀) < colliderDist D C (P.getVert i) := by
    rw [hPj₀, ← hlenQ]
    exact lt_of_le_of_lt (by simpa using colliderDist_le_of_dirWalk D hc (hQ.drop t₀)) (by omega)
  let Qt : D.toSimpleGraphInclusive.Walk (P.getVert i) (P.getVert j₀) :=
    (Q.take t₀).copy rfl hPj₀.symm
  have hQt_len : Qt.length = t₀ := by simp [Qt, Nat.min_eq_left ht₀_le']
  have hQt_get : ∀ s ≤ t₀, Qt.getVert s = Q.getVert s := fun s hs ↦ by
    simp only [Qt, SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.take_getVert,
      Nat.min_eq_right hs]
  have hQt_dir : IsDirWalk Qt := fun k hk ↦ by
    rw [hQt_len] at hk; rw [hQt_get k (by omega), hQt_get (k + 1) (by omega)]; exact hQ k (by omega)
  have hQt_notC : ∀ s < Qt.length, Qt.getVert s ∉ C := fun s hs ↦ by
    rw [hQt_len] at hs; rw [hQt_get s (le_of_lt hs)]; exact hQ_notC s (by omega)
  have hQt_disj : ∀ s, 0 < s → s < Qt.length → Qt.getVert s ∉ P.support := fun s hs0 hs ↦ by
    rw [hQt_len] at hs; rw [hQt_get s (le_of_lt hs)]; exact hfirst s hs0 hs
  rcases lt_or_gt_of_ne hj₀_ne with hj₀_lt | hj₀_gt
  · exact dirWalk_vee_contradiction hσ hD ha hb hP hmin hj₀_lt (le_of_lt hi_mem.2.1)
      .nil Qt (by simp [hQt_len]; omega) (fun _ h ↦ (Nat.not_lt_zero _ h).elim) hQt_dir
      (fun _ h ↦ (Nat.not_lt_zero _ h).elim) hQt_notC (fun _ _ h ↦ (Nat.not_lt_zero _ h).elim)
      hQt_disj (fun h _ ↦ (Nat.not_lt_zero _ h).elim)
      (fun s₁ hs₁ s₂ hs₂ heq ↦ by
        have hs₁0 : s₁ = 0 := by simpa using hs₁
        subst hs₁0; simp only [SimpleGraph.Walk.getVert_nil] at heq
        rw [hQt_len] at hs₂ ⊢; rw [hQt_get s₂ hs₂] at heq
        refine ⟨rfl, ?_⟩
        by_contra hne
        rcases Nat.eq_zero_or_pos s₂ with rfl | hs₂0
        · exact hj₀_ne (hP.2.getVert_injOn (by rw [Set.mem_Iic]; exact hj₀_le)
            (by rw [Set.mem_Iic]; exact le_of_lt hi_mem.2.1) (heq.trans Q.getVert_zero))
        · exact hfirst s₂ hs₂0 (by omega) (heq.symm ▸ P.getVert_mem_support j₀))
      hz_anc (.inl ⟨rfl, by rw [hQt_len]; exact ht₀_pos, hi, hdist_lt⟩)
  · exact dirWalk_vee_contradiction hσ hD ha hb hP hmin hj₀_gt hj₀_le
      Qt .nil (by simp [hQt_len]; omega) hQt_dir (fun _ h ↦ (Nat.not_lt_zero _ h).elim)
      hQt_notC (fun _ h ↦ (Nat.not_lt_zero _ h).elim) hQt_disj
      (fun _ _ h ↦ (Nat.not_lt_zero _ h).elim) (fun _ h _ ↦ (Nat.not_lt_zero _ h).elim)
      (fun s₁ hs₁ s₂ hs₂ heq ↦ by
        have hs₂0 : s₂ = 0 := by simpa using hs₂
        subst hs₂0; simp only [SimpleGraph.Walk.getVert_nil] at heq
        rw [hQt_len] at hs₁ ⊢; rw [hQt_get s₁ hs₁] at heq
        refine ⟨?_, rfl⟩
        by_contra hne
        rcases Nat.eq_zero_or_pos s₁ with rfl | hs₁0
        · exact hj₀_ne (hP.2.getVert_injOn (by rw [Set.mem_Iic]; exact hj₀_le)
            (by rw [Set.mem_Iic]; exact le_of_lt hi_mem.2.1) (heq.symm.trans Q.getVert_zero))
        · exact hfirst s₁ hs₁0 (by omega) (heq ▸ P.getVert_mem_support j₀))
      hz_anc (.inr (.inl ⟨by rw [hQt_len]; exact ht₀_pos, rfl, hi, hdist_lt⟩))

/-- Along a minimum-score active trail `P`, shortest directed walks `Q₁` and `Q₂` from
distinct colliders `i₁ < i₂` to `C` are vertex-disjoint. -/
theorem IsAcyclic.minTrail_dirWalk_disjoint_of_lt [Fintype V] {D : Digraph V}
    {σ : Fin (Fintype.card V) ≃ V} (hσ : D.IsTopologicalOrdering σ) (hD : D.IsAcyclic)
    {A B C : Finset V} {a b : V} (ha : a ∈ A) (hb : b ∈ B)
    {P : D.toSimpleGraphInclusive.Walk a b} (hP : D.IsActiveTrail (C : Set V) P)
    (hmin : ∀ a' ∈ A, ∀ b' ∈ B, ∀ P' : D.toSimpleGraphInclusive.Walk a' b',
      D.IsActiveTrail (C : Set V) P' → trailScore D C P ≤ trailScore D C P')
    {i₁ i₂ : ℕ} (hi₁ : i₁ ∈ colliderIndices D P) (hi₂ : i₂ ∈ colliderIndices D P)
    (hi₁₂ : i₁ < i₂) {c₁ c₂ : V} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    {Q₁ : D.toSimpleGraphInclusive.Walk (P.getVert i₁) c₁} (hQ₁ : IsDirWalk Q₁)
    (hlenQ₁ : Q₁.length = colliderDist D C (P.getVert i₁))
    (hQ₁_notC : ∀ s < Q₁.length, Q₁.getVert s ∉ C)
    {Q₂ : D.toSimpleGraphInclusive.Walk (P.getVert i₂) c₂} (hQ₂ : IsDirWalk Q₂)
    (hlenQ₂ : Q₂.length = colliderDist D C (P.getVert i₂))
    (hQ₂_notC : ∀ s < Q₂.length, Q₂.getVert s ∉ C)
    {t₁ t₂ : ℕ} (ht₁_le : t₁ ≤ Q₁.length)
    (hQ₁₂ : Q₁.getVert t₁ = Q₂.getVert t₂) : False := by
  classical
  have hi₂_mem := mem_colliderIndices_iff.mp hi₂
  have hex : ∃ s, s ≤ Q₁.length ∧ Q₁.getVert s ∈ Q₂.support :=
    ⟨t₁, ht₁_le, hQ₁₂ ▸ Q₂.getVert_mem_support t₂⟩
  let t₁' := Nat.find hex
  obtain ⟨ht₁'_le, ht₁'_mem⟩ := Nat.find_spec hex
  have ht₁'_le' : t₁' ≤ Q₁.length := ht₁'_le
  have hfirst : ∀ s < t₁', Q₁.getVert s ∉ Q₂.support := fun s hslt hmem ↦
    Nat.find_min hex hslt ⟨le_of_lt (lt_of_lt_of_le hslt ht₁'_le'), hmem⟩
  obtain ⟨t₂', hQ₂₁', ht₂'_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp ht₁'_mem
  have ht₁'_pos : 0 < t₁' := Nat.pos_of_ne_zero fun h0 ↦ by
    have := (minTrail_dirWalk_inter_eq_start hσ hD ha hb hP hmin hi₂ hc₂ hQ₂ hlenQ₂ hQ₂_notC
      ht₂'_le (le_of_lt (mem_colliderIndices_iff.mp hi₁).2.1)
      (hQ₂₁'.trans ((congrArg Q₁.getVert h0).trans Q₁.getVert_zero))).2
    omega
  have ht₂'_pos : 0 < t₂' := Nat.pos_of_ne_zero fun h0 ↦ by
    have := (minTrail_dirWalk_inter_eq_start hσ hD ha hb hP hmin hi₁ hc₁ hQ₁ hlenQ₁ hQ₁_notC
      ht₁'_le' (le_of_lt hi₂_mem.2.1)
      (hQ₂₁'.symm.trans ((congrArg Q₂.getVert h0).trans Q₂.getVert_zero))).2
    omega
  let R : D.toSimpleGraphInclusive.Walk (P.getVert i₂) (Q₁.getVert t₁') :=
    (Q₂.take t₂').copy rfl hQ₂₁'
  have hR_len : R.length = t₂' := by simp [R, Nat.min_eq_left ht₂'_le]
  have hR_get : ∀ s ≤ t₂', R.getVert s = Q₂.getVert s := fun s hs ↦ by
    simp only [R, SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.take_getVert,
      Nat.min_eq_right hs]
  have hdist_lt : colliderDist D C (Q₁.getVert t₁') < colliderDist D C (P.getVert i₁) := by
    rw [← hlenQ₁]
    exact lt_of_le_of_lt (by simpa using colliderDist_le_of_dirWalk D hc₁ (hQ₁.drop t₁')) (by omega)
  exact dirWalk_vee_contradiction hσ hD ha hb hP hmin hi₁₂ (le_of_lt hi₂_mem.2.1)
    (Q₁.take t₁') R (by simp [hR_len, Nat.min_eq_left ht₁'_le']; omega) (hQ₁.take t₁')
    (fun k hk ↦ by
      rw [hR_len] at hk
      rw [hR_get k (by omega), hR_get (k + 1) (by omega)]; exact hQ₂ k (by omega))
    (fun s hs ↦ by
      rw [SimpleGraph.Walk.take_length, Nat.min_eq_left ht₁'_le'] at hs
      rw [SimpleGraph.Walk.take_getVert, Nat.min_eq_right (le_of_lt hs)]
      exact hQ₁_notC s (by omega))
    (fun s hs ↦ by rw [hR_len] at hs; rw [hR_get s (le_of_lt hs)]; exact hQ₂_notC s (by omega))
    (fun s hs0 hs hmem ↦ by
      rw [SimpleGraph.Walk.take_length, Nat.min_eq_left ht₁'_le'] at hs
      rw [SimpleGraph.Walk.take_getVert, Nat.min_eq_right (le_of_lt hs)] at hmem
      obtain ⟨j, hPj, hj_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hmem
      have := (minTrail_dirWalk_inter_eq_start hσ hD ha hb hP hmin hi₁ hc₁ hQ₁ hlenQ₁ hQ₁_notC
        (by omega) hj_le hPj.symm).1; omega)
    (fun s hs0 hs hmem ↦ by
      rw [hR_len] at hs; rw [hR_get s (le_of_lt hs)] at hmem
      obtain ⟨j, hPj, hj_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hmem
      have := (minTrail_dirWalk_inter_eq_start hσ hD ha hb hP hmin hi₂ hc₂ hQ₂ hlenQ₂ hQ₂_notC
        (by omega) hj_le hPj.symm).1; omega)
    (fun _ _ hmem ↦ by
      obtain ⟨j, hPj, hj_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hmem
      have := (minTrail_dirWalk_inter_eq_start hσ hD ha hb hP hmin hi₁ hc₁ hQ₁ hlenQ₁ hQ₁_notC
        ht₁'_le' hj_le hPj.symm).1; omega)
    (fun s₁ hs₁ s₂ hs₂ heq ↦ by
      rw [SimpleGraph.Walk.take_length, Nat.min_eq_left ht₁'_le'] at hs₁ ⊢
      rw [SimpleGraph.Walk.take_getVert, Nat.min_eq_right hs₁] at heq
      rw [hR_len] at hs₂ ⊢; rw [hR_get s₂ hs₂] at heq
      have hs₁_eq : s₁ = t₁' := by
        by_contra hne
        exact hfirst s₁ (by omega) (heq ▸ Q₂.getVert_mem_support s₂)
      refine ⟨hs₁_eq, (hQ₂.isPath hD hσ).getVert_injOn (by rw [Set.mem_Iic]; omega)
        (by rw [Set.mem_Iic]; exact ht₂'_le) (heq.symm.trans (hs₁_eq ▸ hQ₂₁'.symm))⟩)
    ⟨c₁, hc₁, (hQ₁.drop t₁').reflTransGen⟩
    (.inr (.inr ⟨by simp [Nat.min_eq_left ht₁'_le']; omega, by rw [hR_len]; exact ht₂'_pos,
      hi₁, hi₂, hdist_lt⟩))


end ColliderWalk

end Digraph
