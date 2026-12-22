/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.DistanceSpectrum.SignlessLaplacian
public import PaperLib.Combinatorics.DistanceSpectrum.Starlike
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Pendant-Path Grafting and the Liu–Lu Distance Signless Laplacian Inequality

This module introduces the canonical graph construction `SimpleGraph.attachPendantPaths` (`G_{p,q}`)
attaching two internally disjoint pendant paths of lengths `p` and `q` at a distinguished vertex `u`
of a base graph `G`, establishes its structural, connectivity, acyclicity/tree, and exact
all-pairs shortest-path distance properties, and proves the Liu–Lu strict spectral radius grafting
inequality: for any connected finite simple graph `G` on a nontrivial vertex type `V`, any
attachment vertex `u : V`, and any `1 ≤ p ≤ q`,
`ρ_Q(G_{p,q}) < ρ_Q(G_{p - 1, q + 1})`.

We also establish iterated path-balancing corollaries (in particular collapsing two nontrivial
pendant paths of lengths `p, q ≥ 1` into a single pendant path of length `p + q`), tree
pendant-path extraction (`SimpleGraph.exists_iso_attachPendantPaths_of_two_path_components`),
isomorphism transfer bridges for downstream tree extremal theorems, a concrete `[Nontrivial]`
witness on `K₂`, and a `[Unique V]` isomorphism proving sharpness of the `[Nontrivial V]`
hypothesis.

## Main declarations

- **Construction & adjacency API (`SimpleGraph`)**: `attachPendantPaths`, `attachPendantPaths_def`,
  `attachPendantPaths_adj_inl_inl`, `attachPendantPaths_adj_inl_inr_inl`,
  `attachPendantPaths_adj_inr_inl_inl`, `attachPendantPaths_adj_inl_inr_inr`,
  `attachPendantPaths_adj_inr_inr_inl`, `attachPendantPaths_adj_inr_inl_inr_inl`,
  `attachPendantPaths_adj_inr_inr_inr_inr`, `attachPendantPaths_adj_inr_inl_inr_inr`,
  `attachPendantPaths_adj_inr_inr_inr_inl`, `instDecidableRelAttachPendantPathsAdj`.
- **Isomorphisms, connectivity & trees (`SimpleGraph`)**: `attachPendantPathsSwapIso`,
  `attachPendantPathsSwapIso_inl`, `attachPendantPathsSwapIso_inr_inl`,
  `attachPendantPathsSwapIso_inr_inr`, `attachPendantPathsSwapIso_symm`,
  `distSignlessLapSpectralRadius_attachPendantPaths_comm`, `attachPendantPathsZeroZeroIso`,
  `attachPendantPathsZeroZeroIso_inl`, `attachPendantPathsZeroZeroIso_symm_apply`,
  `distSignlessLapSpectralRadius_attachPendantPaths_zero_zero`, `attachPendantPathsCongrIso`,
  `Connected.attachPendantPaths`, `IsAcyclic.attachPendantPaths`, `IsTree.attachPendantPaths`,
  `exists_iso_attachPendantPaths_of_two_path_components`.
- **Exact shortest-path distances (`SimpleGraph`)**:
  `Connected.dist_attachPendantPaths_inl_inl`, `Connected.dist_attachPendantPaths_inl_inr_inl`,
  `Connected.dist_attachPendantPaths_inr_inl_inl`, `Connected.dist_attachPendantPaths_inl_inr_inr`,
  `Connected.dist_attachPendantPaths_inr_inr_inl`,
  `Connected.dist_attachPendantPaths_inr_inl_inr_inl`,
  `Connected.dist_attachPendantPaths_inr_inr_inr_inr`,
  `Connected.dist_attachPendantPaths_inr_inl_inr_inr`,
  `Connected.dist_attachPendantPaths_inr_inr_inr_inl`.
- **Liu–Lu grafting inequality & corollaries (`SimpleGraph`)**:
  `Connected.distSignlessLapSpectralRadius_attachPendantPaths_lt`,
  `Connected.distSignlessLapSpectralRadius_attachPendantPaths_lt_of_sum_eq`,
  `Connected.distSignlessLapSpectralRadius_attachPendantPaths_lt_zero`,
  `Connected.distSignlessLapSpectralRadius_lt_of_iso_attachPendantPaths`,
  `Connected.distSignlessLapSpectralRadius_lt_of_iso_attachPendantPaths_zero`.
- **Sharpness & witnesses (`SimpleGraph`)**: `attachPendantPathsUniqueIso`,
  `distSignlessLapSpectralRadius_attachPendantPaths_eq_of_unique`,
  `not_distSignlessLapSpectralRadius_attachPendantPaths_lt_fin_one`,
  `distSignlessLapSpectralRadius_attachPendantPaths_top_fin_two_one_one`,
  `isTree_attachPendantPaths_top_fin_two`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Construction and Adjacency API -/

section Construction

variable {V : Type*}

/-- The graph `G_{p,q}` obtained from a base simple graph `G` on `V` by attaching two internally
disjoint pendant paths of lengths `p` and `q` at a distinguished vertex `u : V`.

Vertices are represented by `V ⊕ Fin p ⊕ Fin q`:
- `Sum.inl v` denotes the base vertex `v : V` (with `Sum.inl u` the attachment vertex);
- `Sum.inr (Sum.inl i)` denotes the `(i.val + 1)`-th vertex on the first pendant path of length `p`;
- `Sum.inr (Sum.inr j)` denotes the `(j.val + 1)`-th vertex on the second pendant path of length
  `q`. -/
def attachPendantPaths (G : SimpleGraph V) (u : V) (p q : ℕ) :
    SimpleGraph (V ⊕ Fin p ⊕ Fin q) where
  Adj
  | .inl v₁, .inl v₂ => G.Adj v₁ v₂
  | .inl v, .inr (.inl i) => v = u ∧ i.val = 0
  | .inr (.inl i), .inl v => v = u ∧ i.val = 0
  | .inl v, .inr (.inr j) => v = u ∧ j.val = 0
  | .inr (.inr j), .inl v => v = u ∧ j.val = 0
  | .inr (.inl i₁), .inr (.inl i₂) => i₁.val + 1 = i₂.val ∨ i₂.val + 1 = i₁.val
  | .inr (.inr j₁), .inr (.inr j₂) => j₁.val + 1 = j₂.val ∨ j₂.val + 1 = j₁.val
  | .inr (.inl _), .inr (.inr _) => False
  | .inr (.inr _), .inr (.inl _) => False
  symm := ⟨by
    rintro (v₁ | i₁ | j₁) (v₂ | i₂ | j₂) h <;> simp_all [G.adj_comm, or_comm]⟩
  loopless := ⟨by rintro (v | i | j) h <;> simp_all⟩

theorem attachPendantPaths_def (G : SimpleGraph V) (u : V) (p q : ℕ) :
    (G.attachPendantPaths u p q).Adj = fun
      | .inl v₁, .inl v₂ => G.Adj v₁ v₂
      | .inl v, .inr (.inl i) | .inr (.inl i), .inl v => v = u ∧ i.val = 0
      | .inl v, .inr (.inr j) | .inr (.inr j), .inl v => v = u ∧ j.val = 0
      | .inr (.inl i₁), .inr (.inl i₂) => i₁.val + 1 = i₂.val ∨ i₂.val + 1 = i₁.val
      | .inr (.inr j₁), .inr (.inr j₂) => j₁.val + 1 = j₂.val ∨ j₂.val + 1 = j₁.val
      | .inr (.inl _), .inr (.inr _) | .inr (.inr _), .inr (.inl _) => False := rfl

@[simp, grind =] theorem attachPendantPaths_adj_inl_inl (G : SimpleGraph V) (u : V) (p q : ℕ)
    (v₁ v₂ : V) :
    (G.attachPendantPaths u p q).Adj (.inl v₁) (.inl v₂) ↔ G.Adj v₁ v₂ := Iff.rfl

@[simp, grind =] theorem attachPendantPaths_adj_inl_inr_inl (G : SimpleGraph V) (u : V) (p q : ℕ)
    (v : V) (i : Fin p) :
    (G.attachPendantPaths u p q).Adj (.inl v) (.inr (.inl i)) ↔ v = u ∧ i.val = 0 := Iff.rfl

@[simp, grind =] theorem attachPendantPaths_adj_inr_inl_inl (G : SimpleGraph V) (u : V) (p q : ℕ)
    (i : Fin p) (v : V) :
    (G.attachPendantPaths u p q).Adj (.inr (.inl i)) (.inl v) ↔ v = u ∧ i.val = 0 := Iff.rfl

@[simp, grind =] theorem attachPendantPaths_adj_inl_inr_inr (G : SimpleGraph V) (u : V) (p q : ℕ)
    (v : V) (j : Fin q) :
    (G.attachPendantPaths u p q).Adj (.inl v) (.inr (.inr j)) ↔ v = u ∧ j.val = 0 := Iff.rfl

@[simp, grind =] theorem attachPendantPaths_adj_inr_inr_inl (G : SimpleGraph V) (u : V) (p q : ℕ)
    (j : Fin q) (v : V) :
    (G.attachPendantPaths u p q).Adj (.inr (.inr j)) (.inl v) ↔ v = u ∧ j.val = 0 := Iff.rfl

@[simp, grind =] theorem attachPendantPaths_adj_inr_inl_inr_inl (G : SimpleGraph V) (u : V)
    (p q : ℕ) (i₁ i₂ : Fin p) :
    (G.attachPendantPaths u p q).Adj (.inr (.inl i₁)) (.inr (.inl i₂)) ↔
      i₁.val + 1 = i₂.val ∨ i₂.val + 1 = i₁.val := Iff.rfl

@[simp, grind =] theorem attachPendantPaths_adj_inr_inr_inr_inr (G : SimpleGraph V) (u : V)
    (p q : ℕ) (j₁ j₂ : Fin q) :
    (G.attachPendantPaths u p q).Adj (.inr (.inr j₁)) (.inr (.inr j₂)) ↔
      j₁.val + 1 = j₂.val ∨ j₂.val + 1 = j₁.val := Iff.rfl

@[simp] theorem attachPendantPaths_adj_inr_inl_inr_inr (G : SimpleGraph V) (u : V)
    (p q : ℕ) (i : Fin p) (j : Fin q) :
    ¬ (G.attachPendantPaths u p q).Adj (.inr (.inl i)) (.inr (.inr j)) := id

@[simp] theorem attachPendantPaths_adj_inr_inr_inr_inl (G : SimpleGraph V) (u : V)
    (p q : ℕ) (j : Fin q) (i : Fin p) :
    ¬ (G.attachPendantPaths u p q).Adj (.inr (.inr j)) (.inr (.inl i)) := id

/-- Adjacency in `G.attachPendantPaths u p q` is decidable whenever adjacency and equality on `V`
are decidable. -/
instance instDecidableRelAttachPendantPathsAdj (G : SimpleGraph V) (u : V) (p q : ℕ)
    [DecidableRel G.Adj] [DecidableEq V] : DecidableRel (G.attachPendantPaths u p q).Adj
  | .inl v₁, .inl v₂ => inferInstanceAs (Decidable (G.Adj v₁ v₂))
  | .inl v, .inr (.inl i) => inferInstanceAs (Decidable (v = u ∧ i.val = 0))
  | .inr (.inl i), .inl v => inferInstanceAs (Decidable (v = u ∧ i.val = 0))
  | .inl v, .inr (.inr j) => inferInstanceAs (Decidable (v = u ∧ j.val = 0))
  | .inr (.inr j), .inl v => inferInstanceAs (Decidable (v = u ∧ j.val = 0))
  | .inr (.inl i₁), .inr (.inl i₂) =>
      inferInstanceAs (Decidable (i₁.val + 1 = i₂.val ∨ i₂.val + 1 = i₁.val))
  | .inr (.inr j₁), .inr (.inr j₂) =>
      inferInstanceAs (Decidable (j₁.val + 1 = j₂.val ∨ j₂.val + 1 = j₁.val))
  | .inr (.inl _), .inr (.inr _) => isFalse id
  | .inr (.inr _), .inr (.inl _) => isFalse id

end Construction

/-! ### 2. Structural Isomorphisms, Connectivity, and Trees -/

section Structure

variable {V : Type*}

/-- Canonical graph isomorphism `G_{p,q} ≃g G_{q,p}` swapping the two attached pendant paths. -/
def attachPendantPathsSwapIso (G : SimpleGraph V) (u : V) (p q : ℕ) :
    G.attachPendantPaths u p q ≃g G.attachPendantPaths u q p where
  toEquiv := Equiv.sumCongr (Equiv.refl V) (Equiv.sumComm (Fin p) (Fin q))
  map_rel_iff' := by rintro (v₁ | i₁ | j₁) (v₂ | i₂ | j₂) <;> simp

@[simp] theorem attachPendantPathsSwapIso_inl (G : SimpleGraph V) (u : V) (p q : ℕ) (v : V) :
    G.attachPendantPathsSwapIso u p q (.inl v) = .inl v := rfl

@[simp] theorem attachPendantPathsSwapIso_inr_inl (G : SimpleGraph V) (u : V) (p q : ℕ)
    (i : Fin p) : G.attachPendantPathsSwapIso u p q (.inr (.inl i)) = .inr (.inr i) := rfl

@[simp] theorem attachPendantPathsSwapIso_inr_inr (G : SimpleGraph V) (u : V) (p q : ℕ)
    (j : Fin q) : G.attachPendantPathsSwapIso u p q (.inr (.inr j)) = .inr (.inl j) := rfl

@[simp] theorem attachPendantPathsSwapIso_symm (G : SimpleGraph V) (u : V) (p q : ℕ) :
    (G.attachPendantPathsSwapIso u p q).symm = G.attachPendantPathsSwapIso u q p := by
  ext (v | i | j) <;> rfl

/-- Swapping the two attached pendant path lengths preserves the distance signless Laplacian
spectral radius. -/
theorem distSignlessLapSpectralRadius_attachPendantPaths_comm [Fintype V] (G : SimpleGraph V)
    (u : V) (p q : ℕ) :
    (G.attachPendantPaths u p q).distSignlessLapSpectralRadius =
      (G.attachPendantPaths u q p).distSignlessLapSpectralRadius :=
  (G.attachPendantPathsSwapIso u p q).distSignlessLapSpectralRadius_eq

/-- Attaching two pendant paths of length `0` yields a graph canonically isomorphic to `G`. -/
def attachPendantPathsZeroZeroIso (G : SimpleGraph V) (u : V) :
    G.attachPendantPaths u 0 0 ≃g G where
  toEquiv := Equiv.sumEmpty V (Fin 0 ⊕ Fin 0)
  map_rel_iff' := by
    rintro (v₁ | i₁ | j₁) (v₂ | i₂ | j₂)
    · rfl
    all_goals first
      | exact Fin.elim0 i₁ | exact Fin.elim0 j₁ | exact Fin.elim0 i₂ | exact Fin.elim0 j₂

@[simp] theorem attachPendantPathsZeroZeroIso_inl (G : SimpleGraph V) (u : V) (v : V) :
    G.attachPendantPathsZeroZeroIso u (.inl v) = v := rfl

@[simp] theorem attachPendantPathsZeroZeroIso_symm_apply (G : SimpleGraph V) (u : V) (v : V) :
    (G.attachPendantPathsZeroZeroIso u).symm v = .inl v := rfl

/-- Attaching two pendant paths of length `0` preserves the distance signless Laplacian spectral
radius. -/
theorem distSignlessLapSpectralRadius_attachPendantPaths_zero_zero [Fintype V] (G : SimpleGraph V)
    (u : V) :
    (G.attachPendantPaths u 0 0).distSignlessLapSpectralRadius =
      G.distSignlessLapSpectralRadius :=
  (G.attachPendantPathsZeroZeroIso u).distSignlessLapSpectralRadius_eq

/-- A base-graph isomorphism `e : G ≃g H` induces an isomorphism
`G.attachPendantPaths u p q ≃g H.attachPendantPaths (e u) p q`. -/
def attachPendantPathsCongrIso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u : V) (p q : ℕ) :
    G.attachPendantPaths u p q ≃g H.attachPendantPaths (e u) p q where
  toEquiv := Equiv.sumCongr e.toEquiv (Equiv.refl (Fin p ⊕ Fin q))
  map_rel_iff' := by rintro (v₁ | i₁ | j₁) (v₂ | i₂ | j₂) <;> simp [e.map_adj_iff]

private def baseEmbedding (G : SimpleGraph V) (u : V) (p q : ℕ) :
    G →g G.attachPendantPaths u p q := ⟨Sum.inl, id⟩

private def leftArmWalk (G : SimpleGraph V) (u : V) (p q : ℕ) :
    ∀ (k : ℕ) (hk : k < p), (G.attachPendantPaths u p q).Walk (.inl u) (.inr (.inl ⟨k, hk⟩))
  | 0, _ => Walk.cons (by simp) Walk.nil
  | k + 1, hk => (leftArmWalk G u p q k (Nat.lt_of_succ_lt hk)).concat (by simp)

private lemma leftArmWalk_length (G : SimpleGraph V) (u : V) (p q : ℕ) :
    ∀ (k : ℕ) (hk : k < p), (leftArmWalk G u p q k hk).length = k + 1
  | 0, _ => rfl
  | k + 1, hk => by simp [leftArmWalk, leftArmWalk_length G u p q k (Nat.lt_of_succ_lt hk)]

private def rightArmWalk (G : SimpleGraph V) (u : V) (p q : ℕ) :
    ∀ (k : ℕ) (hk : k < q), (G.attachPendantPaths u p q).Walk (.inl u) (.inr (.inr ⟨k, hk⟩))
  | 0, _ => Walk.cons (by simp) Walk.nil
  | k + 1, hk => (rightArmWalk G u p q k (Nat.lt_of_succ_lt hk)).concat (by simp)

private lemma rightArmWalk_length (G : SimpleGraph V) (u : V) (p q : ℕ) :
    ∀ (k : ℕ) (hk : k < q), (rightArmWalk G u p q k hk).length = k + 1
  | 0, _ => rfl
  | k + 1, hk => by simp [rightArmWalk, rightArmWalk_length G u p q k (Nat.lt_of_succ_lt hk)]

/-- Attaching two pendant paths to a connected graph preserves connectedness. -/
theorem Connected.attachPendantPaths {G : SimpleGraph V} (hG : G.Connected) (u : V) (p q : ℕ) :
    (G.attachPendantPaths u p q).Connected := by
  have : Nonempty (V ⊕ Fin p ⊕ Fin q) := ⟨.inl u⟩
  refine Connected.mk fun x y ↦ ?_
  have hreach : ∀ z, (G.attachPendantPaths u p q).Reachable (.inl u) z := by
    rintro (v | ⟨i, hi⟩ | ⟨j, hj⟩)
    · exact ((hG u v).map (baseEmbedding G u p q))
    · exact ⟨leftArmWalk G u p q i hi⟩
    · exact ⟨rightArmWalk G u p q j hj⟩
  exact (hreach x).symm.trans (hreach y)

private lemma not_mem_support_left_of_isCycle {G : SimpleGraph V} {u : V} {p q : ℕ}
    {v : V ⊕ Fin p ⊕ Fin q} {c : (G.attachPendantPaths u p q).Walk v v} (hc : c.IsCycle)
    (i : Fin p) : .inr (.inl i) ∉ c.support := by
  intro hi_mem
  classical
  let s : Finset (Fin p) := Finset.univ.filter fun k : Fin p ↦ .inr (.inl k) ∈ c.support
  have hs : s.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_mem⟩⟩
  obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image s Fin.val hs
  have hm_supp : (Sum.inr (Sum.inl m) : V ⊕ Fin p ⊕ Fin q) ∈ c.support :=
    (Finset.mem_filter.mp hm_mem).2
  let c' := c.rotate (.inr (.inl m)) hm_supp
  have hc' : c'.IsCycle := hc.rotate hm_supp
  have hne : c'.snd ≠ c'.penultimate := hc'.snd_ne_penultimate
  have hadj_snd : (G.attachPendantPaths u p q).Adj (.inr (.inl m)) c'.snd :=
    c'.adj_snd hc'.not_nil
  have hadj_pen : (G.attachPendantPaths u p q).Adj c'.penultimate (.inr (.inl m)) :=
    c'.adj_penultimate hc'.not_nil
  have hsupp_snd : c'.snd ∈ c.support :=
    (c.mem_support_rotate_iff (.inr (.inl m)) hm_supp).mp (c'.getVert_mem_support 1)
  have hsupp_pen : c'.penultimate ∈ c.support :=
    (c.mem_support_rotate_iff (.inr (.inl m)) hm_supp).mp (c'.getVert_mem_support (c'.length - 1))
  have huniq : ∀ w : V ⊕ Fin p ⊕ Fin q,
      (G.attachPendantPaths u p q).Adj (.inr (.inl m)) w → w ∈ c.support →
        w = (if h0 : m.val = 0 then .inl u else .inr (.inl ⟨m.val - 1, by omega⟩)) := by
    intro w hadj hw
    rcases w with v' | k | j
    · simp only [attachPendantPaths_adj_inr_inl_inl] at hadj
      simp [hadj.1, hadj.2]
    · simp only [attachPendantPaths_adj_inr_inl_inr_inl] at hadj
      have hk_le : k.val ≤ m.val :=
        hm_max k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hw⟩)
      have hm0 : m.val ≠ 0 := by omega
      simp only [hm0, ↓reduceDIte, Sum.inr.injEq, Sum.inl.injEq]
      ext; dsimp; omega
    · exact (attachPendantPaths_adj_inr_inl_inr_inr G u p q m j hadj).elim
  exact hne ((huniq c'.snd hadj_snd hsupp_snd).trans
    (huniq c'.penultimate hadj_pen.symm hsupp_pen).symm)

private lemma exists_walk_base_of_support_inl {G : SimpleGraph V} {u : V} {p q : ℕ}
    {x y : V ⊕ Fin p ⊕ Fin q} (w : (G.attachPendantPaths u p q).Walk x y) :
    ∀ {a b : V} (hx : x = .inl a) (hy : y = .inl b),
      (∀ z ∈ w.support, ∃ v : V, z = .inl v) →
        ∃ w₀ : G.Walk a b, w.copy hx hy = w₀.map (baseEmbedding G u p q) := by
  induction w with
  | nil =>
      intro a b hx hy _
      have hab : a = b := Sum.inl.inj (hx.symm.trans hy)
      subst hx; subst hab
      exact ⟨.nil, rfl⟩
  | @cons x z y hadj rest ih =>
      intro a b hx hy hw
      subst hx
      obtain ⟨c, rfl⟩ := hw z (by simp)
      obtain ⟨w₀, hw₀⟩ := ih rfl hy fun v hv ↦ hw v (by simp [hv])
      have hadj' : G.Adj a c := (attachPendantPaths_adj_inl_inl G u p q a c).mp hadj
      refine ⟨Walk.cons hadj' w₀, ?_⟩
      subst hy
      rw [Walk.copy_rfl_rfl] at hw₀ ⊢
      rw [Walk.map_cons, ← hw₀]
      rfl

/-- Attaching two pendant paths to an acyclic graph preserves acyclicity. -/
theorem IsAcyclic.attachPendantPaths {G : SimpleGraph V} (hG : G.IsAcyclic) (u : V) (p q : ℕ) :
    (G.attachPendantPaths u p q).IsAcyclic := by
  intro v c hc
  have hnoL : ∀ i : Fin p, .inr (.inl i) ∉ c.support := not_mem_support_left_of_isCycle hc
  have hnoR : ∀ j : Fin q, .inr (.inr j) ∉ c.support := fun j hj ↦ by
    let e := G.attachPendantPathsSwapIso u p q
    have hc' : (c.map e.toHom).IsCycle := hc.map e.injective
    have hj' : .inr (.inl j) ∈ (c.map e.toHom).support := by
      rw [Walk.support_map]
      exact List.mem_map_of_mem hj
    exact not_mem_support_left_of_isCycle hc' j hj'
  have hbase : ∀ w ∈ c.support, ∃ x : V, w = .inl x := by
    rintro (x | i | j) hw
    · exact ⟨x, rfl⟩
    · exact (hnoL i hw).elim
    · exact (hnoR j hw).elim
  obtain ⟨v₀, rfl⟩ := hbase v c.start_mem_support
  obtain ⟨c₀, hc₀⟩ := exists_walk_base_of_support_inl c rfl rfl hbase
  rw [Walk.copy_rfl_rfl] at hc₀
  rw [hc₀] at hc
  exact hG c₀ hc.of_map

/-- Attaching two pendant paths to a tree yields a tree. -/
theorem IsTree.attachPendantPaths {G : SimpleGraph V} (hT : G.IsTree) (u : V) (p q : ℕ) :
    (G.attachPendantPaths u p q).IsTree :=
  ⟨hT.connected.attachPendantPaths u p q, hT.isAcyclic.attachPendantPaths u p q⟩

end Structure

/-! ### 3. Exact Shortest-Path Distance Formulas -/

section Distances

variable {V : Type*}

private lemma natAbs_sub_le_walk_length {W : Type*} {H : SimpleGraph W} (f : W → ℤ)
    (hf : ∀ a b, H.Adj a b → (f a - f b).natAbs ≤ 1) :
    ∀ {x y : W} (w : H.Walk x y), (f x - f y).natAbs ≤ w.length
  | _, _, .nil => by simp
  | x, z, @Walk.cons _ _ _ y _ hxy rest => by
      have h1 := hf x y hxy
      have h2 := natAbs_sub_le_walk_length f hf rest
      have htri : (f x - f z).natAbs ≤ (f x - f y).natAbs + (f y - f z).natAbs := by
        have hsum : f x - f z = (f x - f y) + (f y - f z) := by ring
        rw [hsum]
        exact Int.natAbs_add_le _ _
      simp only [Walk.length_cons]
      omega

private lemma natAbs_sub_le_dist {W : Type*} {H : SimpleGraph W} (hH : H.Connected) (f : W → ℤ)
    (hf : ∀ a b, H.Adj a b → (f a - f b).natAbs ≤ 1) (x y : W) :
    (f x - f y).natAbs ≤ H.dist x y := by
  obtain ⟨w, hw⟩ := hH.exists_walk_length_eq_dist x y
  rw [← hw]
  exact natAbs_sub_le_walk_length f hf w

private lemma dist_potential_lip {G : SimpleGraph V} (hG : G.Connected) (u v₀ : V) (p q : ℕ) :
    let f : V ⊕ Fin p ⊕ Fin q → ℤ
      | .inl v => (G.dist v₀ v : ℤ)
      | .inr (.inl i) => (G.dist v₀ u : ℤ) + (i.val + 1)
      | .inr (.inr j) => (G.dist v₀ u : ℤ) + (j.val + 1)
    ∀ a b, (G.attachPendantPaths u p q).Adj a b → (f a - f b).natAbs ≤ 1 := by
  intro f a b hab
  rcases a with v₁ | i₁ | j₁ <;> rcases b with v₂ | i₂ | j₂
  · have h1 := hG.dist_triangle (u := v₀) (v := v₂) (w := v₁)
    have h2 := hG.dist_triangle (u := v₀) (v := v₁) (w := v₂)
    have h12 : G.dist v₁ v₂ = 1 := G.dist_eq_one_iff_adj.mpr hab
    have h21 : G.dist v₂ v₁ = 1 := G.dist_eq_one_iff_adj.mpr hab.symm
    dsimp only [f]; omega
  all_goals simp only [attachPendantPaths_adj_inl_inr_inl, attachPendantPaths_adj_inr_inl_inl,
    attachPendantPaths_adj_inl_inr_inr, attachPendantPaths_adj_inr_inr_inl,
    attachPendantPaths_adj_inr_inl_inr_inl, attachPendantPaths_adj_inr_inr_inr_inr,
    attachPendantPaths_adj_inr_inl_inr_inr, attachPendantPaths_adj_inr_inr_inr_inl] at hab
  all_goals try (obtain ⟨rfl, _⟩ := hab)
  all_goals dsimp only [f]; omega

private lemma spine_potential_lip (G : SimpleGraph V) (u : V) (p q : ℕ) :
    let g : V ⊕ Fin p ⊕ Fin q → ℤ
      | .inl _ => 0
      | .inr (.inl i) => -((i.val : ℤ) + 1)
      | .inr (.inr j) => (j.val : ℤ) + 1
    ∀ a b, (G.attachPendantPaths u p q).Adj a b → (g a - g b).natAbs ≤ 1 := by
  intro g a b hab
  rcases a with v₁ | i₁ | j₁ <;> rcases b with v₂ | i₂ | j₂
  · dsimp only [g]; simp
  all_goals simp only [attachPendantPaths_adj_inl_inr_inl, attachPendantPaths_adj_inr_inl_inl,
    attachPendantPaths_adj_inl_inr_inr, attachPendantPaths_adj_inr_inr_inl,
    attachPendantPaths_adj_inr_inl_inr_inl, attachPendantPaths_adj_inr_inr_inr_inr,
    attachPendantPaths_adj_inr_inl_inr_inr, attachPendantPaths_adj_inr_inr_inr_inl] at hab
  all_goals dsimp only [g]; omega

private def leftArmSegWalk (G : SimpleGraph V) (u : V) (p q : ℕ) (a : ℕ) :
    ∀ (d : ℕ) (ha : a < p) (had : a + d < p),
      (G.attachPendantPaths u p q).Walk (.inr (.inl ⟨a, ha⟩)) (.inr (.inl ⟨a + d, had⟩))
  | 0, _, _ => Walk.nil
  | d + 1, ha, had =>
      (leftArmSegWalk G u p q a d ha (Nat.lt_of_succ_lt had)).concat
        ((attachPendantPaths_adj_inr_inl_inr_inl G u p q _ _).mpr (Or.inl (by dsimp; omega)))

private lemma leftArmSegWalk_length (G : SimpleGraph V) (u : V) (p q : ℕ) (a : ℕ) :
    ∀ (d : ℕ) (ha : a < p) (had : a + d < p),
      (leftArmSegWalk G u p q a d ha had).length = d
  | 0, _, _ => rfl
  | d + 1, ha, had => by
      simp [leftArmSegWalk, leftArmSegWalk_length G u p q a d ha (Nat.lt_of_succ_lt had)]

private lemma dist_leftArm_le_of_le (G : SimpleGraph V) (u : V) (p q : ℕ) {i₁ i₂ : Fin p}
    (hle : i₁.val ≤ i₂.val) :
    (G.attachPendantPaths u p q).dist (.inr (.inl i₁)) (.inr (.inl i₂)) ≤
      i₂.val - i₁.val := by
  have had : i₁.val + (i₂.val - i₁.val) < p := by omega
  have h2 :
      (Sum.inr (Sum.inl ⟨i₁.val + (i₂.val - i₁.val), had⟩) : V ⊕ Fin p ⊕ Fin q) =
        .inr (.inl i₂) := by congr 2; ext; dsimp; omega
  simpa [leftArmSegWalk_length] using (G.attachPendantPaths u p q).dist_le
    ((leftArmSegWalk G u p q i₁.val (i₂.val - i₁.val) i₁.isLt had).copy rfl h2)

/-- Distance between two base vertices in `G.attachPendantPaths u p q` equals their distance in
`G`. -/
@[simp] theorem Connected.dist_attachPendantPaths_inl_inl {G : SimpleGraph V} (hG : G.Connected)
    (u : V) (p q : ℕ) (v₁ v₂ : V) :
    (G.attachPendantPaths u p q).dist (.inl v₁) (.inl v₂) = G.dist v₁ v₂ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨w, hw⟩ := hG.exists_walk_length_eq_dist v₁ v₂
    have hle := (G.attachPendantPaths u p q).dist_le (w.map (baseEmbedding G u p q))
    rw [Walk.length_map, hw] at hle; exact hle
  · have hlb := natAbs_sub_le_dist (hG.attachPendantPaths u p q) _
      (dist_potential_lip hG u v₁ p q) (.inl v₁) (.inl v₂)
    dsimp only at hlb; rw [G.dist_self] at hlb; omega

/-- Distance between a base vertex `v` and the `i`-th vertex on the first pendant path in
`G.attachPendantPaths u p q` is `G.dist v u + (i.val + 1)`. -/
@[simp] theorem Connected.dist_attachPendantPaths_inl_inr_inl {G : SimpleGraph V}
    (hG : G.Connected) (u : V) (p q : ℕ) (v : V) (i : Fin p) :
    (G.attachPendantPaths u p q).dist (.inl v) (.inr (.inl i)) = G.dist v u + (i.val + 1) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨w, hw⟩ := hG.exists_walk_length_eq_dist v u
    let p₁ : (G.attachPendantPaths u p q).Walk (.inl v) (.inl u) := w.map (baseEmbedding G u p q)
    have hle :=
      (G.attachPendantPaths u p q).dist_le (p₁.append (leftArmWalk G u p q i.val i.isLt))
    rw [Walk.length_append, leftArmWalk_length] at hle
    have hp₁ : p₁.length = G.dist v u := by rw [← hw]; exact Walk.length_map _ _
    rw [hp₁] at hle; exact hle
  · have hlb := natAbs_sub_le_dist (hG.attachPendantPaths u p q) _
      (dist_potential_lip hG u v p q) (.inl v) (.inr (.inl i))
    dsimp only at hlb; rw [G.dist_self] at hlb; omega

/-- Distance between the `i`-th vertex on the first pendant path and a base vertex `v` in
`G.attachPendantPaths u p q` is `G.dist v u + (i.val + 1)`. -/
@[simp] theorem Connected.dist_attachPendantPaths_inr_inl_inl {G : SimpleGraph V}
    (hG : G.Connected) (u : V) (p q : ℕ) (i : Fin p) (v : V) :
    (G.attachPendantPaths u p q).dist (.inr (.inl i)) (.inl v) = G.dist v u + (i.val + 1) := by
  rw [SimpleGraph.dist_comm, hG.dist_attachPendantPaths_inl_inr_inl]

/-- Distance between a base vertex `v` and the `j`-th vertex on the second pendant path in
`G.attachPendantPaths u p q` is `G.dist v u + (j.val + 1)`. -/
@[simp] theorem Connected.dist_attachPendantPaths_inl_inr_inr {G : SimpleGraph V}
    (hG : G.Connected) (u : V) (p q : ℕ) (v : V) (j : Fin q) :
    (G.attachPendantPaths u p q).dist (.inl v) (.inr (.inr j)) = G.dist v u + (j.val + 1) := by
  have heq := (G.attachPendantPathsSwapIso u p q).dist_eq (.inl v) (.inr (.inr j))
  simpa using heq.symm.trans (hG.dist_attachPendantPaths_inl_inr_inl u q p v j)

/-- Distance between the `j`-th vertex on the second pendant path and a base vertex `v` in
`G.attachPendantPaths u p q` is `G.dist v u + (j.val + 1)`. -/
@[simp] theorem Connected.dist_attachPendantPaths_inr_inr_inl {G : SimpleGraph V}
    (hG : G.Connected) (u : V) (p q : ℕ) (j : Fin q) (v : V) :
    (G.attachPendantPaths u p q).dist (.inr (.inr j)) (.inl v) = G.dist v u + (j.val + 1) := by
  rw [SimpleGraph.dist_comm, hG.dist_attachPendantPaths_inl_inr_inr]

/-- Distance between two vertices on the first pendant path in `G.attachPendantPaths u p q` is
`((i₁.val : ℤ) - i₂.val).natAbs`. -/
@[simp] theorem Connected.dist_attachPendantPaths_inr_inl_inr_inl {G : SimpleGraph V}
    (hG : G.Connected) (u : V) (p q : ℕ) (i₁ i₂ : Fin p) :
    (G.attachPendantPaths u p q).dist (.inr (.inl i₁)) (.inr (.inl i₂)) =
      ((i₁.val : ℤ) - i₂.val).natAbs := by
  refine le_antisymm ?_ ?_
  · rcases le_total i₁.val i₂.val with hle | hle
    · have h := dist_leftArm_le_of_le G u p q hle; omega
    · rw [SimpleGraph.dist_comm]; have h := dist_leftArm_le_of_le G u p q hle; omega
  · have hlb := natAbs_sub_le_dist (hG.attachPendantPaths u p q) _
      (spine_potential_lip G u p q) (.inr (.inl i₁)) (.inr (.inl i₂))
    dsimp only at hlb; omega

/-- Distance between two vertices on the second pendant path in `G.attachPendantPaths u p q` is
`((j₁.val : ℤ) - j₂.val).natAbs`. -/
@[simp] theorem Connected.dist_attachPendantPaths_inr_inr_inr_inr {G : SimpleGraph V}
    (hG : G.Connected) (u : V) (p q : ℕ) (j₁ j₂ : Fin q) :
    (G.attachPendantPaths u p q).dist (.inr (.inr j₁)) (.inr (.inr j₂)) =
      ((j₁.val : ℤ) - j₂.val).natAbs := by
  have heq := (G.attachPendantPathsSwapIso u p q).dist_eq (.inr (.inr j₁)) (.inr (.inr j₂))
  simpa using heq.symm.trans (hG.dist_attachPendantPaths_inr_inl_inr_inl u q p j₁ j₂)

/-- Distance between the `i`-th vertex on the first pendant path and the `j`-th vertex on the
second pendant path in `G.attachPendantPaths u p q` is `(i.val + 1) + (j.val + 1)`. -/
@[simp] theorem Connected.dist_attachPendantPaths_inr_inl_inr_inr {G : SimpleGraph V}
    (hG : G.Connected) (u : V) (p q : ℕ) (i : Fin p) (j : Fin q) :
    (G.attachPendantPaths u p q).dist (.inr (.inl i)) (.inr (.inr j)) =
      (i.val + 1) + (j.val + 1) := by
  refine le_antisymm ?_ ?_
  · have hle := (G.attachPendantPaths u p q).dist_le
      ((leftArmWalk G u p q i.val i.isLt).reverse.append (rightArmWalk G u p q j.val j.isLt))
    simpa [leftArmWalk_length, rightArmWalk_length] using hle
  · have hlb := natAbs_sub_le_dist (hG.attachPendantPaths u p q) _
      (spine_potential_lip G u p q) (.inr (.inl i)) (.inr (.inr j))
    dsimp only at hlb; omega

/-- Distance between the `j`-th vertex on the second pendant path and the `i`-th vertex on the
first pendant path in `G.attachPendantPaths u p q` is `(i.val + 1) + (j.val + 1)`. -/
@[simp] theorem Connected.dist_attachPendantPaths_inr_inr_inr_inl {G : SimpleGraph V}
    (hG : G.Connected) (u : V) (p q : ℕ) (j : Fin q) (i : Fin p) :
    (G.attachPendantPaths u p q).dist (.inr (.inr j)) (.inr (.inl i)) =
      (i.val + 1) + (j.val + 1) := by
  rw [SimpleGraph.dist_comm, hG.dist_attachPendantPaths_inr_inl_inr_inr]

end Distances

/-! ### 4. The Liu–Lu Pendant-Path Grafting Inequality -/

section GraftingInequality

variable {V : Type*}

private def splitSpineEquiv [DecidableEq V] (u : V) (p q : ℕ) :
    (V ⊕ Fin p ⊕ Fin q) ≃ ({v : V // v ≠ u} ⊕ Fin (p + q + 1)) where
  toFun
  | .inl v => if h : v = u then .inr ⟨p, by omega⟩ else .inl ⟨v, h⟩
  | .inr (.inl i) => .inr ⟨p - 1 - i.val, by omega⟩
  | .inr (.inr j) => .inr ⟨p + 1 + j.val, by omega⟩
  invFun
  | .inl ⟨v, _⟩ => .inl v
  | .inr k =>
      if h₁ : k.val < p then .inr (.inl ⟨p - 1 - k.val, by omega⟩)
      else if _ : k.val = p then .inl u
      else .inr (.inr ⟨k.val - p - 1, by omega⟩)
  left_inv := by
    rintro (v | ⟨i, hi⟩ | ⟨j, hj⟩)
    · dsimp only; split_ifs <;> simp_all
    · dsimp only; split_ifs <;> simp_all [Fin.ext_iff] <;> omega
    · dsimp only; split_ifs <;> simp_all [Fin.ext_iff] <;> omega
  right_inv := by
    rintro (⟨v, hv⟩ | ⟨k, hk⟩)
    · simp [hv]
    · dsimp only; split_ifs <;> simp_all [Fin.ext_iff] <;> omega

private lemma dist_splitSpineEquiv_symm_inl_inl [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (u : V) (p q : ℕ) (a b : {v : V // v ≠ u}) :
    (G.attachPendantPaths u p q).dist
      ((splitSpineEquiv u p q).symm (.inl a)) ((splitSpineEquiv u p q).symm (.inl b)) =
      G.dist a.val b.val := by
  simp [splitSpineEquiv, hG.dist_attachPendantPaths_inl_inl]

private lemma dist_splitSpineEquiv_symm_inl_inr [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (u : V) (p q : ℕ) (a : {v : V // v ≠ u}) (k : Fin (p + q + 1)) :
    (G.attachPendantPaths u p q).dist
      ((splitSpineEquiv u p q).symm (.inl a)) ((splitSpineEquiv u p q).symm (.inr k)) =
      G.dist a.val u + ((k.val : ℤ) - p).natAbs := by
  dsimp only [splitSpineEquiv, Equiv.coe_fn_symm_mk]
  split_ifs <;> simp only [hG.dist_attachPendantPaths_inl_inl,
    hG.dist_attachPendantPaths_inl_inr_inl, hG.dist_attachPendantPaths_inl_inr_inr] <;> omega

private lemma dist_splitSpineEquiv_symm_inr_inl [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (u : V) (p q : ℕ) (k : Fin (p + q + 1)) (a : {v : V // v ≠ u}) :
    (G.attachPendantPaths u p q).dist
      ((splitSpineEquiv u p q).symm (.inr k)) ((splitSpineEquiv u p q).symm (.inl a)) =
      G.dist a.val u + ((k.val : ℤ) - p).natAbs := by
  rw [SimpleGraph.dist_comm, dist_splitSpineEquiv_symm_inl_inr hG]

private lemma dist_splitSpineEquiv_symm_inr_inr [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (u : V) (p q : ℕ) (k₁ k₂ : Fin (p + q + 1)) :
    (G.attachPendantPaths u p q).dist
      ((splitSpineEquiv u p q).symm (.inr k₁)) ((splitSpineEquiv u p q).symm (.inr k₂)) =
      ((k₁.val : ℤ) - k₂.val).natAbs := by
  dsimp only [splitSpineEquiv, Equiv.coe_fn_symm_mk]
  split_ifs <;> simp only [hG.dist_attachPendantPaths_inl_inl,
    hG.dist_attachPendantPaths_inl_inr_inl, hG.dist_attachPendantPaths_inr_inl_inl,
    hG.dist_attachPendantPaths_inl_inr_inr, hG.dist_attachPendantPaths_inr_inr_inl,
    hG.dist_attachPendantPaths_inr_inl_inr_inl, hG.dist_attachPendantPaths_inr_inr_inr_inr,
    hG.dist_attachPendantPaths_inr_inl_inr_inr, hG.dist_attachPendantPaths_inr_inr_inr_inl,
    G.dist_self] <;> omega

private def spineTransportEquiv [DecidableEq V] (u : V) (p q : ℕ)
    (σ : Fin (p + q + 1) ≃ Fin ((p - 1) + (q + 1) + 1)) :
    (V ⊕ Fin p ⊕ Fin q) ≃ (V ⊕ Fin (p - 1) ⊕ Fin (q + 1)) :=
  (splitSpineEquiv u p q).trans
    ((Equiv.sumCongr (Equiv.refl {v : V // v ≠ u}) σ).trans
      (splitSpineEquiv u (p - 1) (q + 1)).symm)

private lemma distSignlessLapSpectralRadius_lt_of_equiv_sum_pos
    {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {H : SimpleGraph W₁} {H' : SimpleGraph W₂} (hH : H.Connected) (e : W₁ ≃ W₂)
    (hpos : 0 < ∑ a : W₁, ∑ b : W₁,
      ((H'.dist (e a) (e b) : ℝ) - (H.dist a b : ℝ)) *
        (hH.distSignlessLapPerronVec a + hH.distSignlessLapPerronVec b) ^ 2) :
    H.distSignlessLapSpectralRadius < H'.distSignlessLapSpectralRadius := by
  classical
  let K : SimpleGraph W₁ := H'.comap e
  let iso : K ≃g H' := { toEquiv := e, map_rel_iff' := Iff.rfl }
  rw [← iso.distSignlessLapSpectralRadius_eq]
  refine distSignlessLapSpectralRadius_lt_of_dotProduct_sub_pos
    hH.distSignlessLapPerronVec_dotProduct_self hH.distSignlessLapMatrix_mulVec_perronVec ?_
  rw [dotProduct_sub_distSignlessLapMatrix_mulVec]
  have heq :
      (∑ a : W₁, ∑ b : W₁, ((K.dist a b : ℝ) - (H.dist a b : ℝ)) *
          (hH.distSignlessLapPerronVec a + hH.distSignlessLapPerronVec b) ^ 2) =
        ∑ a : W₁, ∑ b : W₁, ((H'.dist (e a) (e b) : ℝ) - (H.dist a b : ℝ)) *
          (hH.distSignlessLapPerronVec a + hH.distSignlessLapPerronVec b) ^ 2 :=
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      rw [← iso.dist_eq a b]; rfl
  rw [heq]; linarith

private lemma quad_diff_of_spine_isometry [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (u : V) {p q : ℕ}
    (σ : Fin (p + q + 1) ≃ Fin ((p - 1) + (q + 1) + 1))
    (hσ : ∀ k₁ k₂ : Fin (p + q + 1),
      (((σ k₁).val : ℤ) - (σ k₂).val).natAbs = ((k₁.val : ℤ) - k₂.val).natAbs)
    (x : V ⊕ Fin p ⊕ Fin q → ℝ) :
    (∑ a, ∑ b,
        (((G.attachPendantPaths u (p - 1) (q + 1)).dist
            (spineTransportEquiv u p q σ a) (spineTransportEquiv u p q σ b) : ℝ) -
          ((G.attachPendantPaths u p q).dist a b : ℝ)) * (x a + x b) ^ 2) =
      2 * ∑ a : {v : V // v ≠ u}, ∑ k : Fin (p + q + 1),
        (((((σ k).val : ℤ) - (p - 1 : ℕ)).natAbs : ℝ) - (((k.val : ℤ) - p).natAbs : ℝ)) *
          (x ((splitSpineEquiv u p q).symm (.inl a)) +
            x ((splitSpineEquiv u p q).symm (.inr k))) ^ 2 := by
  let s := splitSpineEquiv u p q
  let s' := splitSpineEquiv u (p - 1) (q + 1)
  have hreidx :
      (∑ a, ∑ b, (((G.attachPendantPaths u (p - 1) (q + 1)).dist
          (spineTransportEquiv u p q σ a) (spineTransportEquiv u p q σ b) : ℝ) -
          ((G.attachPendantPaths u p q).dist a b : ℝ)) * (x a + x b) ^ 2) =
        ∑ z₁, ∑ z₂,
          (((G.attachPendantPaths u (p - 1) (q + 1)).dist
              (s'.symm (Equiv.sumCongr (Equiv.refl _) σ z₁))
              (s'.symm (Equiv.sumCongr (Equiv.refl _) σ z₂)) : ℝ) -
            ((G.attachPendantPaths u p q).dist (s.symm z₁) (s.symm z₂) : ℝ)) *
            (x (s.symm z₁) + x (s.symm z₂)) ^ 2 := by
    refine Fintype.sum_equiv s _ _ fun a ↦ Fintype.sum_equiv s _ _ fun b ↦ ?_
    simp only [spineTransportEquiv, Equiv.trans_apply, s, s', Equiv.symm_apply_apply]
  rw [hreidx]
  simp only [Fintype.sum_sum_type, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    Equiv.refl_apply, Finset.sum_add_distrib, s, s', dist_splitSpineEquiv_symm_inl_inl hG,
    dist_splitSpineEquiv_symm_inr_inr hG, dist_splitSpineEquiv_symm_inl_inr hG,
    dist_splitSpineEquiv_symm_inr_inl hG, hσ, sub_self, zero_mul, Finset.sum_const_zero,
    zero_add, add_zero]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by push_cast; ring

private lemma filter_le_eq_insert_not_ge {p q : ℕ} :
    Finset.univ.filter (fun k : Fin (p + q + 1) ↦ k.val ≤ p) =
      insert ⟨p, by omega⟩ (Finset.univ.filter fun k : Fin (p + q + 1) ↦ ¬ p ≤ k.val) := by
  ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.ext_iff]; omega

private lemma filter_ge_eq_insert_not_le {p q : ℕ} :
    Finset.univ.filter (fun k : Fin (p + q + 1) ↦ p ≤ k.val) =
      insert ⟨p, by omega⟩ (Finset.univ.filter fun k : Fin (p + q + 1) ↦ ¬ k.val ≤ p) := by
  ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.ext_iff]; omega

private lemma directShift_inner_eq {p q : ℕ} (hp : 1 ≤ p) (f : Fin (p + q + 1) → ℝ) :
    (∑ k : Fin (p + q + 1),
      ((((k.val : ℤ) - (p - 1 : ℕ)).natAbs : ℝ) - (((k.val : ℤ) - p).natAbs : ℝ)) * f k) =
      (∑ k ∈ Finset.univ.filter (fun k : Fin (p + q + 1) ↦ p ≤ k.val), f k) -
      (∑ k ∈ Finset.univ.filter (fun k : Fin (p + q + 1) ↦ k.val ≤ p), f k) +
      f ⟨p, by omega⟩ := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ p ≤ k.val)]
  have hge :
      (∑ k ∈ Finset.univ.filter (fun k : Fin (p + q + 1) ↦ p ≤ k.val),
        ((((k.val : ℤ) - (p - 1 : ℕ)).natAbs : ℝ) -
          (((k.val : ℤ) - p).natAbs : ℝ)) * f k) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (p + q + 1) ↦ p ≤ k.val), f k :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hkp : p ≤ k.val := (Finset.mem_filter.mp hk).2
      rw [show ((k.val : ℤ) - (p - 1 : ℕ)).natAbs = k.val - p + 1 by omega,
          show ((k.val : ℤ) - p).natAbs = k.val - p by omega]; push_cast; ring
  have hlt :
      (∑ k ∈ Finset.univ.filter (fun k : Fin (p + q + 1) ↦ ¬ p ≤ k.val),
        ((((k.val : ℤ) - (p - 1 : ℕ)).natAbs : ℝ) -
          (((k.val : ℤ) - p).natAbs : ℝ)) * f k) =
        -(∑ k ∈ Finset.univ.filter (fun k : Fin (p + q + 1) ↦ ¬ p ≤ k.val), f k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkp : k.val < p := Nat.lt_of_not_le (Finset.mem_filter.mp hk).2
    rw [show ((k.val : ℤ) - (p - 1 : ℕ)).natAbs = (p - 1) - k.val by omega,
        show ((k.val : ℤ) - p).natAbs = ((p - 1) - k.val) + 1 by omega]; push_cast; ring
  rw [hge, hlt, filter_le_eq_insert_not_ge, Finset.sum_insert (by simp)]; ring

private lemma reversedShift_inner_le {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (f : Fin (p + q + 1) → ℝ) (hf : ∀ k, 0 ≤ f k) :
    ((q - p + 1 : ℕ) : ℝ) *
      ((∑ k ∈ Finset.univ.filter (fun k : Fin (p + q + 1) ↦ k.val ≤ p), f k) -
       (∑ k ∈ Finset.univ.filter (fun k : Fin (p + q + 1) ↦ p ≤ k.val), f k) +
       f ⟨p, by omega⟩) ≤
      ∑ k : Fin (p + q + 1),
        (((((p + q - k.val : ℕ) : ℤ) - (p - 1 : ℕ)).natAbs : ℝ) -
          (((k.val : ℤ) - p).natAbs : ℝ)) * f k := by
  let d : ℝ := ((q - p + 1 : ℕ) : ℝ)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ k.val ≤ p)]
  have hle :
      (∑ k ∈ Finset.univ.filter (fun k : Fin (p + q + 1) ↦ k.val ≤ p),
        (((((p + q - k.val : ℕ) : ℤ) - (p - 1 : ℕ)).natAbs : ℝ) -
          (((k.val : ℤ) - p).natAbs : ℝ)) * f k) =
        d * ∑ k ∈ Finset.univ.filter (fun k : Fin (p + q + 1) ↦ k.val ≤ p), f k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkp : k.val ≤ p := (Finset.mem_filter.mp hk).2
    rw [show (((p + q - k.val : ℕ) : ℤ) - (p - 1 : ℕ)).natAbs =
          (p - k.val) + (q - p + 1) by omega,
        show ((k.val : ℤ) - p).natAbs = p - k.val by omega]; dsimp only [d]; push_cast; ring
  have hgt :
      -(d * ∑ k ∈ Finset.univ.filter (fun k : Fin (p + q + 1) ↦ ¬ k.val ≤ p), f k) ≤
        ∑ k ∈ Finset.univ.filter (fun k : Fin (p + q + 1) ↦ ¬ k.val ≤ p),
          (((((p + q - k.val : ℕ) : ℤ) - (p - 1 : ℕ)).natAbs : ℝ) -
            (((k.val : ℤ) - p).natAbs : ℝ)) * f k := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkp : p < k.val := Nat.lt_of_not_le (Finset.mem_filter.mp hk).2
    have hcoef : -d ≤
        ((((p + q - k.val : ℕ) : ℤ) - (p - 1 : ℕ)).natAbs : ℝ) -
          (((k.val : ℤ) - p).natAbs : ℝ) := by
      have hnat : (k.val - p : ℕ) ≤
          (((p + q - k.val : ℕ) : ℤ) - (p - 1 : ℕ)).natAbs + (q - p + 1) := by omega
      have hreal : ((k.val - p : ℕ) : ℝ) ≤
          (((((p + q - k.val : ℕ) : ℤ) - (p - 1 : ℕ)).natAbs : ℕ) : ℝ) +
            ((q - p + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [show ((k.val : ℤ) - p).natAbs = k.val - p by omega]; dsimp only [d]; linarith
    linarith [mul_le_mul_of_nonneg_right hcoef (hf k)]
  rw [hle, filter_ge_eq_insert_not_le, Finset.sum_insert (by simp)]; linarith

/-- **Liu–Lu pendant-path grafting inequality**: for any connected finite simple graph `G` on a
nontrivial vertex type `V`, any attachment vertex `u : V`, and integers `1 ≤ p ≤ q`,
`ρ_Q(G_{p,q}) < ρ_Q(G_{p - 1, q + 1})`. -/
theorem Connected.distSignlessLapSpectralRadius_attachPendantPaths_lt
    [Fintype V] [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) (u : V)
    {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) :
    (G.attachPendantPaths u p q).distSignlessLapSpectralRadius <
      (G.attachPendantPaths u (p - 1) (q + 1)).distSignlessLapSpectralRadius := by
  classical
  have hH : (G.attachPendantPaths u p q).Connected := hG.attachPendantPaths u p q
  let x := hH.distSignlessLapPerronVec
  let f : {v : V // v ≠ u} → Fin (p + q + 1) → ℝ := fun a k ↦
    (x ((splitSpineEquiv u p q).symm (.inl a)) + x ((splitSpineEquiv u p q).symm (.inr k))) ^ 2
  have hf_pos : ∀ a k, 0 < f a k := fun a k ↦ by
    have h1 := hH.distSignlessLapPerronVec_pos ((splitSpineEquiv u p q).symm (.inl a))
    have h2 := hH.distSignlessLapPerronVec_pos ((splitSpineEquiv u p q).symm (.inr k))
    dsimp only [f]; positivity
  let k₀ : Fin (p + q + 1) := ⟨p, by omega⟩
  let S_P : ℝ := ∑ a : {v : V // v ≠ u},
    ∑ k ∈ Finset.univ.filter (fun k : Fin (p + q + 1) ↦ k.val ≤ p), f a k
  let S_Q : ℝ := ∑ a : {v : V // v ≠ u},
    ∑ k ∈ Finset.univ.filter (fun k : Fin (p + q + 1) ↦ p ≤ k.val), f a k
  let S_u : ℝ := ∑ a : {v : V // v ≠ u}, f a k₀
  have hSu_pos : 0 < S_u := by
    obtain ⟨v₀, hv₀⟩ := exists_ne u
    exact lt_of_lt_of_le (hf_pos ⟨v₀, hv₀⟩ k₀) <|
      Finset.single_le_sum (f := fun a : {v : V // v ≠ u} ↦ f a k₀)
        (fun a _ ↦ (hf_pos a k₀).le) (Finset.mem_univ (⟨v₀, hv₀⟩ : {v : V // v ≠ u}))
  let finCast : Fin (p + q + 1) ≃ Fin ((p - 1) + (q + 1) + 1) := finCongr (by omega)
  rcases le_total S_P S_Q with hPQ | hQP
  · refine distSignlessLapSpectralRadius_lt_of_equiv_sum_pos hH
      (spineTransportEquiv u p q finCast) ?_
    rw [quad_diff_of_spine_isometry hG u finCast (fun _ _ ↦ rfl) x]
    have htotal :
        (∑ a : {v : V // v ≠ u}, ∑ k : Fin (p + q + 1),
          (((((finCast k).val : ℤ) - (p - 1 : ℕ)).natAbs : ℝ) -
            (((k.val : ℤ) - p).natAbs : ℝ)) * f a k) = S_Q - S_P + S_u := by
      have hsub : ∀ a : {v : V // v ≠ u},
          (∑ k : Fin (p + q + 1),
            (((((finCast k).val : ℤ) - (p - 1 : ℕ)).natAbs : ℝ) -
              (((k.val : ℤ) - p).natAbs : ℝ)) * f a k) =
            (∑ k ∈ Finset.univ.filter (fun k : Fin (p + q + 1) ↦ p ≤ k.val), f a k) -
            (∑ k ∈ Finset.univ.filter (fun k : Fin (p + q + 1) ↦ k.val ≤ p), f a k) +
            f a k₀ := fun a ↦ by simpa [finCast] using directShift_inner_eq hp (f a)
      simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib]; rfl
    change 0 < 2 * ∑ a : {v : V // v ≠ u}, ∑ k : Fin (p + q + 1),
      (((((finCast k).val : ℤ) - (p - 1 : ℕ)).natAbs : ℝ) -
        (((k.val : ℤ) - p).natAbs : ℝ)) * f a k
    rw [htotal]; linarith
  · let σ₂ : Fin (p + q + 1) ≃ Fin ((p - 1) + (q + 1) + 1) := Fin.revPerm.trans finCast
    have hσ₂_val : ∀ k : Fin (p + q + 1), (σ₂ k).val = p + q - k.val := fun k ↦ by
      simp only [σ₂, finCast, Equiv.trans_apply, finCongr_apply, Fin.val_cast, Fin.revPerm_apply,
        Fin.val_rev]; omega
    have hσ₂ : ∀ k₁ k₂ : Fin (p + q + 1),
        (((σ₂ k₁).val : ℤ) - (σ₂ k₂).val).natAbs =
          ((k₁.val : ℤ) - k₂.val).natAbs := by
      intro k₁ k₂; rw [hσ₂_val, hσ₂_val]; omega
    refine distSignlessLapSpectralRadius_lt_of_equiv_sum_pos hH
      (spineTransportEquiv u p q σ₂) ?_
    rw [quad_diff_of_spine_isometry hG u σ₂ hσ₂ x]
    have htotal :
        ((q - p + 1 : ℕ) : ℝ) * (S_P - S_Q + S_u) ≤
          ∑ a : {v : V // v ≠ u}, ∑ k : Fin (p + q + 1),
            (((((σ₂ k).val : ℤ) - (p - 1 : ℕ)).natAbs : ℝ) -
              (((k.val : ℤ) - p).natAbs : ℝ)) * f a k := by
      have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun a _ ↦
        reversedShift_inner_le hp hpq (f a) fun k ↦ (hf_pos a k).le
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum_le
      simpa only [hσ₂_val] using hsum_le
    change 0 < 2 * ∑ a : {v : V // v ≠ u}, ∑ k : Fin (p + q + 1),
      (((((σ₂ k).val : ℤ) - (p - 1 : ℕ)).natAbs : ℝ) -
        (((k.val : ℤ) - p).natAbs : ℝ)) * f a k
    have hd_pos : (0 : ℝ) < ((q - p + 1 : ℕ) : ℝ) := by positivity
    linarith [mul_pos hd_pos (by linarith : 0 < S_P - S_Q + S_u)]

/-- Iterated Liu–Lu pendant-path grafting inequality: shifting any positive amount of length from
the shorter pendant path to the longer pendant path strictly increases the distance signless
Laplacian spectral radius. -/
theorem Connected.distSignlessLapSpectralRadius_attachPendantPaths_lt_of_sum_eq
    [Fintype V] [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) (u : V)
    {p₁ q₁ p₂ q₂ : ℕ} (hpq₁ : p₁ ≤ q₁) (hsum : p₁ + q₁ = p₂ + q₂)
    (hp : p₂ < p₁) :
    (G.attachPendantPaths u p₁ q₁).distSignlessLapSpectralRadius <
      (G.attachPendantPaths u p₂ q₂).distSignlessLapSpectralRadius := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, p₁ = p₂ + d + 1 := ⟨p₁ - p₂ - 1, by omega⟩
  induction d generalizing p₁ q₁ with
  | zero =>
      rw [show p₂ = p₁ - 1 by omega, show q₂ = q₁ + 1 by omega]
      exact hG.distSignlessLapSpectralRadius_attachPendantPaths_lt u (by omega) hpq₁
  | succ d ih =>
      exact (hG.distSignlessLapSpectralRadius_attachPendantPaths_lt u (p := p₁) (q := q₁)
        (by omega) hpq₁).trans
        (ih (p₁ := p₁ - 1) (q₁ := q₁ + 1) (by omega) (by omega) (by omega) (by omega))

/-- Collapsing two nontrivial pendant paths of lengths `p, q ≥ 1` at `u` into a single pendant
path of length `p + q` strictly increases the distance signless Laplacian spectral radius. -/
theorem Connected.distSignlessLapSpectralRadius_attachPendantPaths_lt_zero
    [Fintype V] [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) (u : V)
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (G.attachPendantPaths u p q).distSignlessLapSpectralRadius <
      (G.attachPendantPaths u 0 (p + q)).distSignlessLapSpectralRadius := by
  rcases le_total p q with hpq | hqp
  · exact hG.distSignlessLapSpectralRadius_attachPendantPaths_lt_of_sum_eq u hpq (by omega)
      (by omega)
  · rw [G.distSignlessLapSpectralRadius_attachPendantPaths_comm u p q]
    exact hG.distSignlessLapSpectralRadius_attachPendantPaths_lt_of_sum_eq u hqp (by omega)
      (by omega)

/-- Isomorphism-transfer version of the Liu–Lu pendant-path grafting inequality for graphs
presented up to isomorphism as `G.attachPendantPaths u p q` and
`G.attachPendantPaths u (p - 1) (q + 1)`. -/
theorem Connected.distSignlessLapSpectralRadius_lt_of_iso_attachPendantPaths
    {W₁ W₂ : Type*} [Nontrivial V] [Fintype W₁] [Fintype W₂]
    {G : SimpleGraph V} (hG : G.Connected) (u : V)
    {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q)
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e₁ : H₁ ≃g G.attachPendantPaths u p q)
    (e₂ : H₂ ≃g G.attachPendantPaths u (p - 1) (q + 1)) :
    H₁.distSignlessLapSpectralRadius < H₂.distSignlessLapSpectralRadius := by
  have : Finite V := Finite.of_injective
    (fun v : V ↦ e₁.symm (.inl v)) (e₁.symm.injective.comp Sum.inl_injective)
  let _ : Fintype V := Fintype.ofFinite V
  rw [e₁.distSignlessLapSpectralRadius_eq, e₂.distSignlessLapSpectralRadius_eq]
  exact hG.distSignlessLapSpectralRadius_attachPendantPaths_lt u hp hpq

/-- Isomorphism-transfer version of the pendant-path collapse inequality for graphs presented up to
isomorphism as `G.attachPendantPaths u p q` and `G.attachPendantPaths u 0 (p + q)`. -/
theorem Connected.distSignlessLapSpectralRadius_lt_of_iso_attachPendantPaths_zero
    {W₁ W₂ : Type*} [Nontrivial V] [Fintype W₁] [Fintype W₂]
    {G : SimpleGraph V} (hG : G.Connected) (u : V)
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e₁ : H₁ ≃g G.attachPendantPaths u p q)
    (e₂ : H₂ ≃g G.attachPendantPaths u 0 (p + q)) :
    H₁.distSignlessLapSpectralRadius < H₂.distSignlessLapSpectralRadius := by
  have : Finite V := Finite.of_injective
    (fun v : V ↦ e₁.symm (.inl v)) (e₁.symm.injective.comp Sum.inl_injective)
  let _ : Fintype V := Fintype.ofFinite V
  rw [e₁.distSignlessLapSpectralRadius_eq, e₂.distSignlessLapSpectralRadius_eq]
  exact hG.distSignlessLapSpectralRadius_attachPendantPaths_lt_zero u hp hq

end GraftingInequality

/-! ### 5. Sharpness and Concrete Witnesses -/

section SharpnessAndWitnesses

variable {V : Type*}

/-- When the base vertex type `V` is a singleton (`[Unique V]`), `G.attachPendantPaths u p q` is a
path on `p + q + 1` vertices and is canonically isomorphic to
`G.attachPendantPaths u (p - 1) (q + 1)` for every `p ≥ 1`. -/
def attachPendantPathsUniqueIso [Unique V] (G : SimpleGraph V) (u : V)
    {p : ℕ} (hp : 1 ≤ p) (q : ℕ) :
    G.attachPendantPaths u p q ≃g G.attachPendantPaths u (p - 1) (q + 1) where
  toEquiv :=
    { toFun
      | .inl _ => .inr (.inr ⟨0, by omega⟩)
      | .inr (.inl i) =>
          if h0 : i.val = 0 then .inl u else .inr (.inl ⟨i.val - 1, by omega⟩)
      | .inr (.inr j) => .inr (.inr ⟨j.val + 1, by omega⟩)
      invFun
      | .inl _ => .inr (.inl ⟨0, by omega⟩)
      | .inr (.inl i) => .inr (.inl ⟨i.val + 1, by omega⟩)
      | .inr (.inr j) =>
          if h0 : j.val = 0 then .inl u else .inr (.inr ⟨j.val - 1, by omega⟩)
      left_inv := by
        rintro (v | ⟨i, hi⟩ | ⟨j, hj⟩)
        · simp [Subsingleton.elim u v]
        · dsimp only; split_ifs <;> simp_all [Fin.ext_iff]; omega
        · simp
      right_inv := by
        rintro (v | ⟨i, hi⟩ | ⟨j, hj⟩)
        · simp [Subsingleton.elim u v]
        · simp
        · dsimp only; split_ifs <;> simp_all [Fin.ext_iff]; omega }
  map_rel_iff' := by
    rintro (v₁ | ⟨i₁, _⟩ | ⟨j₁, _⟩) (v₂ | ⟨i₂, _⟩ | ⟨j₂, _⟩)
    · rw [Subsingleton.elim v₁ v₂]; simp
    · rw [Subsingleton.elim v₁ u]; dsimp only [Equiv.coe_fn_mk]; split_ifs <;> simp_all
    · rw [Subsingleton.elim v₁ u]; simp
    · rw [Subsingleton.elim v₂ u]; dsimp only [Equiv.coe_fn_mk]; split_ifs <;> simp_all
    · dsimp only [Equiv.coe_fn_mk]; split_ifs <;> simp_all <;> omega
    · dsimp only [Equiv.coe_fn_mk]; split_ifs <;> simp_all
    · rw [Subsingleton.elim v₂ u]; simp
    · dsimp only [Equiv.coe_fn_mk]; split_ifs <;> simp_all
    · simp

/-- Sharpness of `[Nontrivial V]` in the Liu–Lu grafting inequality: on any singleton base vertex
type (`[Unique V]`), `G.attachPendantPaths u p q` and `G.attachPendantPaths u (p - 1) (q + 1)` have
equal distance signless Laplacian spectral radii for all `p ≥ 1`. -/
theorem distSignlessLapSpectralRadius_attachPendantPaths_eq_of_unique [Unique V]
    (G : SimpleGraph V) (u : V) {p : ℕ} (hp : 1 ≤ p) (q : ℕ) :
    (G.attachPendantPaths u p q).distSignlessLapSpectralRadius =
      (G.attachPendantPaths u (p - 1) (q + 1)).distSignlessLapSpectralRadius :=
  (G.attachPendantPathsUniqueIso u hp q).distSignlessLapSpectralRadius_eq

/-- Concrete sharpness counterexample on `Fin 1`: dropping `[Nontrivial V]` makes the strict
Liu–Lu grafting inequality fail for `p = 1, q = 1`. -/
theorem not_distSignlessLapSpectralRadius_attachPendantPaths_lt_fin_one :
    ¬ (((⊥ : SimpleGraph (Fin 1)).attachPendantPaths 0 1 1).distSignlessLapSpectralRadius <
      ((⊥ : SimpleGraph (Fin 1)).attachPendantPaths 0 0 2).distSignlessLapSpectralRadius) :=
  not_lt_of_ge (le_of_eq (distSignlessLapSpectralRadius_attachPendantPaths_eq_of_unique
    (⊥ : SimpleGraph (Fin 1)) 0 le_rfl 1).symm)

/-- Concrete `[Nontrivial]` positive witness for the Liu–Lu grafting inequality on `K₂`
(`Fin 2`) with `p = 1, q = 1`. -/
theorem distSignlessLapSpectralRadius_attachPendantPaths_top_fin_two_one_one :
    ((⊤ : SimpleGraph (Fin 2)).attachPendantPaths 0 1 1).distSignlessLapSpectralRadius <
      ((⊤ : SimpleGraph (Fin 2)).attachPendantPaths 0 0 2).distSignlessLapSpectralRadius :=
  (connected_top (V := Fin 2)).distSignlessLapSpectralRadius_attachPendantPaths_lt 0 le_rfl le_rfl

/-- Concrete `[Nontrivial]` tree-preservation witness on `K₂` (`Fin 2`). -/
theorem isTree_attachPendantPaths_top_fin_two (p q : ℕ) :
    ((⊤ : SimpleGraph (Fin 2)).attachPendantPaths 0 p q).IsTree :=
  (IsTree.mk connected_top (IsAcyclic.of_card_le_two (by simp))).attachPendantPaths 0 p q

end SharpnessAndWitnesses

/-! ### 6. Tree Pendant-Path Component Extraction -/

section TreePendantExtraction

variable {V : Type*}

private lemma comp_supp_not_adj_outside {T : SimpleGraph V} (c : V)
    (C : (T.induce ({c}ᶜ : Set V)).ConnectedComponent) {x y : V}
    (hx : ∃ hx' : x ≠ c,
      (⟨x, Set.mem_compl_singleton_iff.mpr hx'⟩ : ↥({c}ᶜ : Set V)) ∈ C.supp)
    (hyc : y ≠ c)
    (hy : (⟨y, Set.mem_compl_singleton_iff.mpr hyc⟩ : ↥({c}ᶜ : Set V)) ∉ C.supp) :
    ¬ T.Adj x y := fun hxy ↦ by
  obtain ⟨hx', hxC⟩ := hx
  exact hy ((ConnectedComponent.sound (Adj.reachable (show (T.induce ({c}ᶜ : Set V)).Adj
    ⟨x, Set.mem_compl_singleton_iff.mpr hx'⟩
    ⟨y, Set.mem_compl_singleton_iff.mpr hyc⟩ from hxy))).symm.trans hxC)

private lemma path_component_iso_start_zero [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (w : V) (u : ↥(T.neighborSet w))
    (hnb : ∀ z : ↥(ConnectedComponent.supp
      (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT w u)),
      ¬ T.IsBranchVertex z.val.val) :
    ∃ φ : (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT w u).toSimpleGraph ≃g
      pathGraph (Nat.card ↥(ConnectedComponent.supp
        (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT w u))),
      (φ ⟨⟨u.val, Set.mem_compl_singleton_iff.mpr (T.ne_of_adj u.property).symm⟩,
        (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply hT w u).symm⟩).val = 0 := by
  classical
  let H := T.induce ({w}ᶜ : Set V)
  let Cu := TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT w u
  let u' : ↥({w}ᶜ : Set V) := ⟨u.val, Set.mem_compl_singleton_iff.mpr (T.ne_of_adj u.property).symm⟩
  have hu' : u' ∈ Cu.supp :=
    (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply hT w u).symm
  have : Fintype ↥(Cu.supp) := Fintype.ofFinite _
  have : Fintype V := Fintype.ofFinite V
  have hdegC : ∀ z : ↥(Cu.supp), Cu.toSimpleGraph.degree z ≤ 2 := fun z ↦ by
    have hG2 : T.degree z.val.val ≤ 2 := by
      have := hnb z; rw [isBranchVertex_iff_three_le_degree] at this; omega
    exact ((Cu.toSimpleGraph_hom.toCopy Subtype.val_injective).degree_le z).trans
      (((Embedding.induce ({w}ᶜ : Set V)).toCopy).degree_le z.val |>.trans hG2)
  have hdeg_u_le1 : Cu.toSimpleGraph.degree ⟨u', hu'⟩ ≤ 1 := by
    have hnbu : ¬ T.IsBranchVertex u.val := hnb ⟨u', hu'⟩
    rw [isBranchVertex_iff_three_le_degree] at hnbu
    have hle_H : Cu.toSimpleGraph.degree ⟨u', hu'⟩ ≤ H.degree u' :=
      (Cu.toSimpleGraph_hom.toCopy Subtype.val_injective).degree_le ⟨u', hu'⟩
    have hH_lt : H.degree u' + 1 ≤ T.degree u.val := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      have himg : (H.neighborFinset u').image Subtype.val ⊆ (T.neighborFinset u.val).erase w := by
        intro x hx; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_erase.mpr ⟨Set.mem_compl_singleton_iff.mp y.property,
          (T.mem_neighborFinset _ _).mpr ((H.mem_neighborFinset _ _).mp hy)⟩
      have hw_mem : w ∈ T.neighborFinset u.val := (T.mem_neighborFinset _ _).mpr u.property.symm
      have hcard1 := Finset.card_le_card himg
      rw [Finset.card_image_of_injective _ Subtype.val_injective,
        Finset.card_erase_of_mem hw_mem] at hcard1
      have hpos_deg : 1 ≤ (T.neighborFinset u.val).card := Finset.card_pos.mpr ⟨w, hw_mem⟩
      omega
    omega
  rw [Nat.card_eq_fintype_card]
  exact (hT.isTree_connectedComponent_induce_compl_singleton w Cu).exists_iso_pathGraph_start_zero
    hdegC hdeg_u_le1

private lemma adj_root_component_iff_val_zero {T : SimpleGraph V} (hT : T.IsTree) (w : V)
    (u : ↥(T.neighborSet w))
    (φ : (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT w u).toSimpleGraph ≃g
      pathGraph (Nat.card ↥(ConnectedComponent.supp
        (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT w u))))
    (hφ0 : (φ ⟨⟨u.val, Set.mem_compl_singleton_iff.mpr (T.ne_of_adj u.property).symm⟩,
      (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply hT w u).symm⟩).val = 0)
    (z : ↥(ConnectedComponent.supp
      (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT w u))) :
    T.Adj w z.val.val ↔ (φ z).val = 0 := by
  let u' : ↥({w}ᶜ : Set V) := ⟨u.val, Set.mem_compl_singleton_iff.mpr (T.ne_of_adj u.property).symm⟩
  have hu' : u' ∈ (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT w u).supp :=
    (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply hT w u).symm
  refine ⟨fun hwz ↦ ?_, fun h0 ↦ ?_⟩
  · have huz : (⟨z.val.val, hwz⟩ : ↥(T.neighborSet w)) = u :=
      (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT w).injective
        ((TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply hT w ⟨z.val.val, hwz⟩).trans
          z.property)
    have hzeq : z = ⟨u', hu'⟩ := by
      refine Subtype.ext (Subtype.ext ?_)
      dsimp only [u']
      exact congrArg (fun a : ↥(T.neighborSet w) ↦ a.val) huz
    rw [hzeq]; exact hφ0
  · have hzeq : z = ⟨u', hu'⟩ := φ.injective (Fin.ext (h0.trans hφ0.symm))
    rw [hzeq]; exact u.property

private lemma isTree_induce_compl_two_components {T : SimpleGraph V} (hT : T.IsTree) (w : V)
    (C₁ C₂ : (T.induce ({w}ᶜ : Set V)).ConnectedComponent) :
    (T.induce {v : V | ∀ hv : v ≠ w,
      (⟨v, Set.mem_compl_singleton_iff.mpr hv⟩ : ↥({w}ᶜ : Set V)) ∉ C₁.supp ∧
      (⟨v, Set.mem_compl_singleton_iff.mpr hv⟩ : ↥({w}ᶜ : Set V)) ∉ C₂.supp}).IsTree := by
  let B : Set V := {v : V | ∀ hv : v ≠ w,
    (⟨v, Set.mem_compl_singleton_iff.mpr hv⟩ : ↥({w}ᶜ : Set V)) ∉ C₁.supp ∧
    (⟨v, Set.mem_compl_singleton_iff.mpr hv⟩ : ↥({w}ᶜ : Set V)) ∉ C₂.supp}
  let wB : ↥B := ⟨w, fun h ↦ absurd rfl h⟩
  have : Nonempty ↥B := ⟨wB⟩
  refine ⟨⟨fun a b ↦ ?_⟩, hT.isAcyclic.induce B⟩
  have hreach_w : ∀ x : ↥B, (T.induce B).Reachable x wB := fun ⟨x, hx⟩ ↦ by
    by_cases hxw : x = w
    · subst hxw; exact .refl _
    · let x' : ↥({w}ᶜ : Set V) := ⟨x, Set.mem_compl_singleton_iff.mpr hxw⟩
      let Cx := (T.induce ({w}ᶜ : Set V)).connectedComponentMk x'
      obtain ⟨ux, hux⟩ :=
        (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT w).surjective Cx
      have hux_mem : (⟨ux.val, Set.mem_compl_singleton_iff.mpr (T.ne_of_adj ux.property).symm⟩ :
          ↥({w}ᶜ : Set V)) ∈ Cx.supp := by
        rw [← hux]
        exact (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply hT w ux).symm
      have hCx_sub : ∀ y : ↥({w}ᶜ : Set V), y ∈ Cx.supp → y.val ∈ B := fun y hy hyw ↦ by
        have hy' : (⟨y.val, Set.mem_compl_singleton_iff.mpr hyw⟩ : ↥({w}ᶜ : Set V)) = y :=
          Subtype.ext rfl
        rw [hy']
        exact ⟨fun h1 ↦ (hx hxw).1 (hy.symm.trans h1), fun h2 ↦ (hx hxw).2 (hy.symm.trans h2)⟩
      obtain ⟨q⟩ := (hT.isTree_connectedComponent_induce_compl_singleton w Cx).connected
        ⟨x', rfl⟩ ⟨_, hux_mem⟩
      let f : Cx.toSimpleGraph →g T.induce B :=
        ⟨fun z ↦ ⟨z.val.val, hCx_sub z.val z.property⟩, fun h ↦ h⟩
      exact (q.map f).reachable.trans (Adj.reachable (show
          (T.induce B).Adj _ wB from ux.property.symm))
  exact (hreach_w a).trans (hreach_w b).symm

private lemma adj_base_path_component_iff {T : SimpleGraph V} (hT : T.IsTree) (w : V)
    (u : ↥(T.neighborSet w))
    (φ : (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT w u).toSimpleGraph ≃g
      pathGraph (Nat.card ↥(ConnectedComponent.supp
        (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT w u))))
    (hφ0 : (φ ⟨⟨u.val, Set.mem_compl_singleton_iff.mpr (T.ne_of_adj u.property).symm⟩,
      (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply hT w u).symm⟩).val = 0)
    {b : V} (hbn : ∀ hbw : b ≠ w,
      (⟨b, Set.mem_compl_singleton_iff.mpr hbw⟩ : ↥({w}ᶜ : Set V)) ∉
        (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT w u).supp)
    (k : Fin (Nat.card ↥(ConnectedComponent.supp
      (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT w u)))) :
    T.Adj b (φ.symm k).val.val ↔ b = w ∧ k.val = 0 := by
  by_cases hbw : b = w
  · rw [hbw, adj_root_component_iff_val_zero hT w u φ hφ0 (φ.symm k), φ.apply_symm_apply]
    simp
  · have hnot : ¬ T.Adj b (φ.symm k).val.val := fun h ↦
      comp_supp_not_adj_outside w _ ⟨Set.mem_compl_singleton_iff.mp (φ.symm k).val.property,
        (φ.symm k).property⟩ hbw (hbn hbw) h.symm
    simp [hnot, hbw]

/-- Extract two pendant-path components of `T - w` (neither containing a branch vertex of `T`)
into an explicit isomorphism `T ≃g (T.induce B).attachPendantPaths wB p q`. -/
theorem exists_iso_attachPendantPaths_of_two_path_components [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (w : V)
    {u₁ u₂ : ↥(T.neighborSet w)} (hu_ne : u₁ ≠ u₂)
    (hnb₁ : ∀ z : ↥(ConnectedComponent.supp
      (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT w u₁)),
      ¬ T.IsBranchVertex z.val.val)
    (hnb₂ : ∀ z : ↥(ConnectedComponent.supp
      (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT w u₂)),
      ¬ T.IsBranchVertex z.val.val) :
    let C₁ := TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT w u₁
    let C₂ := TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT w u₂
    let p := Nat.card ↥(ConnectedComponent.supp C₁)
    let q := Nat.card ↥(ConnectedComponent.supp C₂)
    let B : Set V := {v : V | ∀ hv : v ≠ w,
      (⟨v, Set.mem_compl_singleton_iff.mpr hv⟩ : ↥({w}ᶜ : Set V)) ∉ C₁.supp ∧
      (⟨v, Set.mem_compl_singleton_iff.mpr hv⟩ : ↥({w}ᶜ : Set V)) ∉ C₂.supp}
    1 ≤ p ∧ 1 ≤ q ∧ (T.induce B).IsTree ∧
      ∃ e : T ≃g (T.induce B).attachPendantPaths ⟨w, fun h ↦ absurd rfl h⟩ p q,
        ∀ b : ↥B, e.symm (.inl b) = b.val := by
  classical
  intro C₁ C₂ p q B
  have hu₁_mem : (⟨u₁.val, Set.mem_compl_singleton_iff.mpr (T.ne_of_adj u₁.property).symm⟩ :
      ↥({w}ᶜ : Set V)) ∈ C₁.supp :=
    (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply hT w u₁).symm
  have hu₂_mem : (⟨u₂.val, Set.mem_compl_singleton_iff.mpr (T.ne_of_adj u₂.property).symm⟩ :
      ↥({w}ᶜ : Set V)) ∈ C₂.supp :=
    (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply hT w u₂).symm
  have hC_ne : C₁ ≠ C₂ :=
    (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT w).injective.ne hu_ne
  have hdisj : ∀ z : ↥({w}ᶜ : Set V), ¬ (z ∈ C₁.supp ∧ z ∈ C₂.supp) :=
    fun z ⟨h1, h2⟩ ↦ hC_ne (h1.symm.trans h2)
  have hp_pos : 1 ≤ p := Nat.card_pos_iff.mpr ⟨⟨⟨_, hu₁_mem⟩⟩, inferInstance⟩
  have hq_pos : 1 ≤ q := Nat.card_pos_iff.mpr ⟨⟨⟨_, hu₂_mem⟩⟩, inferInstance⟩
  obtain ⟨φ₁, hφ₁0⟩ := path_component_iso_start_zero hT w u₁ hnb₁
  obtain ⟨φ₂, hφ₂0⟩ := path_component_iso_start_zero hT w u₂ hnb₂
  let wB : ↥B := ⟨w, fun h ↦ absurd rfl h⟩
  let toF : V → ↥B ⊕ Fin p ⊕ Fin q := fun v ↦
    if hv : v = w then .inl wB
    else
      let v' : ↥({w}ᶜ : Set V) := ⟨v, Set.mem_compl_singleton_iff.mpr hv⟩
      if h1 : v' ∈ C₁.supp then .inr (.inl (φ₁ ⟨v', h1⟩))
      else if h2 : v' ∈ C₂.supp then .inr (.inr (φ₂ ⟨v', h2⟩))
      else .inl ⟨v, fun hv' ↦ by
        have hv_eq : (⟨v, Set.mem_compl_singleton_iff.mpr hv'⟩ : ↥({w}ᶜ : Set V)) = v' :=
          Subtype.ext rfl
        rw [hv_eq]; exact ⟨h1, h2⟩⟩
  let invF : ↥B ⊕ Fin p ⊕ Fin q → V
    | .inl b => b.val | .inr (.inl i) => (φ₁.symm i).val.val | .inr (.inr j) => (φ₂.symm j).val.val
  have hcomp_adj : ∀ (u : ↥(T.neighborSet w))
      (φ : (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT w u).toSimpleGraph ≃g
        pathGraph (Nat.card ↥(ConnectedComponent.supp
          (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT w u))))
      (k₁ k₂ : Fin (Nat.card ↥(ConnectedComponent.supp
        (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT w u)))),
      T.Adj (φ.symm k₁).val.val (φ.symm k₂).val.val ↔ k₁.val + 1 = k₂.val ∨ k₂.val + 1 = k₁.val :=
    fun u φ k₁ k₂ ↦ by
      have h1 : (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT w u).toSimpleGraph.Adj
          (φ.symm k₁) (φ.symm k₂) ↔ T.Adj (φ.symm k₁).val.val (φ.symm k₂).val.val := Iff.rfl
      rw [← h1, φ.symm.map_rel_iff, pathGraph_adj]
  refine ⟨hp_pos, hq_pos, isTree_induce_compl_two_components hT w C₁ C₂, RelIso.symm
    { toFun := invF
      invFun := toF
      left_inv := by
        rintro (⟨b, hb⟩ | i | j)
        · dsimp only [invF, toF]; by_cases hbw : b = w
          · subst hbw; simp [wB]
          · simp [hbw, (hb hbw).1, (hb hbw).2]
        · dsimp only [invF, toF]
          have hne : (φ₁.symm i).val.val ≠ w :=
              Set.mem_compl_singleton_iff.mp (φ₁.symm i).val.property
          have hmem : (⟨(φ₁.symm i).val.val, Set.mem_compl_singleton_iff.mpr hne⟩ :
              ↥({w}ᶜ : Set V)) ∈ C₁.supp := (φ₁.symm i).property
          simp only [hne, ↓reduceDIte, hmem]; congr 2; exact φ₁.apply_symm_apply i
        · dsimp only [invF, toF]
          have hne : (φ₂.symm j).val.val ≠ w :=
              Set.mem_compl_singleton_iff.mp (φ₂.symm j).val.property
          have hmem₂ : (⟨(φ₂.symm j).val.val, Set.mem_compl_singleton_iff.mpr hne⟩ :
              ↥({w}ᶜ : Set V)) ∈ C₂.supp := (φ₂.symm j).property
          have hnot₁ : (⟨(φ₂.symm j).val.val, Set.mem_compl_singleton_iff.mpr hne⟩ :
              ↥({w}ᶜ : Set V)) ∉ C₁.supp := fun h1 ↦ hdisj _ ⟨h1, hmem₂⟩
          simp only [hne, ↓reduceDIte, hnot₁, hmem₂]; congr 2; exact φ₂.apply_symm_apply j
      right_inv := fun v ↦ by
        dsimp only [toF]; split_ifs with hv h1 h2
        · subst hv; rfl
        · simp [invF]
        · simp [invF]
        · rfl
      map_rel_iff' := by
        rintro (⟨b₁, hb₁⟩ | i₁ | j₁) (⟨b₂, hb₂⟩ | i₂ | j₂)
        · rfl
        · change T.Adj b₁ (φ₁.symm i₂).val.val ↔ (⟨b₁, hb₁⟩ : ↥B) = wB ∧ i₂.val = 0
          rw [show ((⟨b₁, hb₁⟩ : ↥B) = wB) ↔ b₁ = w from Subtype.ext_iff]
          exact adj_base_path_component_iff hT w u₁ φ₁ hφ₁0 (fun h ↦ (hb₁ h).1) i₂
        · change T.Adj b₁ (φ₂.symm j₂).val.val ↔ (⟨b₁, hb₁⟩ : ↥B) = wB ∧ j₂.val = 0
          rw [show ((⟨b₁, hb₁⟩ : ↥B) = wB) ↔ b₁ = w from Subtype.ext_iff]
          exact adj_base_path_component_iff hT w u₂ φ₂ hφ₂0 (fun h ↦ (hb₁ h).2) j₂
        · change T.Adj (φ₁.symm i₁).val.val b₂ ↔ (⟨b₂, hb₂⟩ : ↥B) = wB ∧ i₁.val = 0
          rw [adj_comm, show ((⟨b₂, hb₂⟩ : ↥B) = wB) ↔ b₂ = w from Subtype.ext_iff]
          exact adj_base_path_component_iff hT w u₁ φ₁ hφ₁0 (fun h ↦ (hb₂ h).1) i₁
        · exact hcomp_adj u₁ φ₁ i₁ i₂
        · simp only [invF, attachPendantPaths_adj_inr_inl_inr_inr, iff_false]
          exact comp_supp_not_adj_outside w C₁
            ⟨Set.mem_compl_singleton_iff.mp (φ₁.symm i₁).val.property, (φ₁.symm i₁).property⟩
            (Set.mem_compl_singleton_iff.mp (φ₂.symm j₂).val.property)
            (fun h1 ↦ hdisj _ ⟨h1, (φ₂.symm j₂).property⟩)
        · change T.Adj (φ₂.symm j₁).val.val b₂ ↔ (⟨b₂, hb₂⟩ : ↥B) = wB ∧ j₁.val = 0
          rw [adj_comm, show ((⟨b₂, hb₂⟩ : ↥B) = wB) ↔ b₂ = w from Subtype.ext_iff]
          exact adj_base_path_component_iff hT w u₂ φ₂ hφ₂0 (fun h ↦ (hb₂ h).2) j₁
        · simp only [invF, attachPendantPaths_adj_inr_inr_inr_inl, iff_false]
          exact comp_supp_not_adj_outside w C₂
            ⟨Set.mem_compl_singleton_iff.mp (φ₂.symm j₁).val.property, (φ₂.symm j₁).property⟩
            (Set.mem_compl_singleton_iff.mp (φ₁.symm i₂).val.property)
            (fun h2 ↦ hdisj _ ⟨(φ₁.symm i₂).property, h2⟩)
        · exact hcomp_adj u₂ φ₂ j₁ j₂ }, fun _ ↦ rfl⟩

end TreePendantExtraction

end SimpleGraph
