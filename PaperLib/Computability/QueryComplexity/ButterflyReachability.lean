/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.QueryComplexity.BatchSimulation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Butterfly Directed Graphs, Switch-Permutation Path Decompositions, and Cell-Probe Lower Bounds

This module formalizes degree-$B$, depth-$d$ Butterfly directed graphs, canonical source-to-sink
paths and static reachability oracles, switch-permutation decompositions into $B^d$ vertex-disjoint
canonical paths, and Pătrașcu's static cell-probe lower bound $T = \Omega(d)$ for Butterfly
reachability strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.CellProbe.ButterflyEdge`, `PaperLib.CellProbe.ButterflySwitch`,
  `PaperLib.CellProbe.butterflySwitchLabel`, `PaperLib.CellProbe.butterflySwitchWireEquiv`:
  directed Butterfly edges, switch indices, and canonical switch-wire bijection.
* `PaperLib.CellProbe.butterflyPathVertex`, `PaperLib.CellProbe.butterflyPathEdge`,
  `PaperLib.CellProbe.butterflyCanonicalPath`, `PaperLib.CellProbe.IsButterflyWalk`,
  `PaperLib.CellProbe.butterflyReachability`: canonical source-to-sink Butterfly paths, directed
  walks, and static reachability oracle.
* `PaperLib.CellProbe.butterflyPermStep`, `PaperLib.CellProbe.butterflyPermWalk`,
  `PaperLib.CellProbe.butterflyPermSink`, `PaperLib.CellProbe.butterflyPermEdges`:
  switch-permutation routing bijections and edge subgraphs.

## Main results

* `PaperLib.CellProbe.card_butterflySwitch`, `PaperLib.CellProbe.card_butterflyEdge`,
  `PaperLib.CellProbe.card_butterflyCanonicalPath`,
  `PaperLib.CellProbe.mem_butterflyCanonicalPath_iff`: switch, edge, and path cardinalities and
  coordinate characterization.
* `PaperLib.CellProbe.IsButterflyWalk.eq_butterflyPathVertex`,
  `PaperLib.CellProbe.existsUnique_isButterflyWalk_univ`,
  `PaperLib.CellProbe.butterflyReachability_eq_true_iff_subset`: uniqueness of directed Butterfly
  walks and subset characterization of reachability.
* `PaperLib.CellProbe.ne_butterflyPathVertex_permSink_of_ne`,
  `PaperLib.CellProbe.pairwiseDisjoint_butterflyCanonicalPath_permSink`,
  `PaperLib.CellProbe.biUnion_butterflyCanonicalPath_permSink`,
  `PaperLib.CellProbe.butterflyPermEdges_subset_iff`: decomposition of $E(\pi)$ into $B^d$
  vertex-disjoint canonical paths.
* `PaperLib.CellProbe.butterfly_reachability_lower_bound_explicit`,
  `PaperLib.CellProbe.butterfly_reachability_lower_bound`: Pătrașcu's cell-probe lower bound
  $T = \Omega(d)$ for Butterfly reachability.

## References

* M. Pătrașcu, *Unifying the landscape of cell-probe lower bounds* (2011), SIAM Journal on
  Computing 40(3), 827–847, Section 5, doi:10.1137/09075336X.

## Tags

Butterfly graph, reachability oracle, cell-probe lower bound, switch permutation
-/

public section

namespace PaperLib.CellProbe

open PaperLib.CommunicationComplexity PaperLib.Communication

/-! ### 1. Butterfly Directed Edges, Switches, and Switch-Wire Equivalence -/

section ButterflyGraph

/-- Directed edge `e = (layer, src, dst)` from vertex `(layer, src)` in layer `layer` to vertex
`(layer + 1, dst)` in layer `layer + 1` of the degree-`B`, depth-`d` Butterfly graph. -/
@[ext]
structure ButterflyEdge (B d : ℕ) where
  /-- Layer index `k ∈ Fin d` of the edge. -/
  layer : Fin d
  /-- Base-`B`, `d`-digit label of the tail vertex in layer `k`. -/
  src : Fin d → Fin B
  /-- Base-`B`, `d`-digit label of the head vertex in layer `k + 1`. -/
  dst : Fin d → Fin B
  /-- Source and destination labels agree at every coordinate `h ≠ layer`. -/
  agree_of_ne : ∀ h : Fin d, h ≠ layer → src h = dst h

instance instDecidableEqButterflyEdge (B d : ℕ) : DecidableEq (ButterflyEdge B d) :=
  fun e₁ e₂ ↦ decidable_of_iff (e₁.layer = e₂.layer ∧ e₁.src = e₂.src ∧ e₁.dst = e₂.dst)
    ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ButterflyEdge.ext h₁ h₂ h₃, fun h ↦ h ▸ ⟨rfl, rfl, rfl⟩⟩

/-- Index type of complete `B × B` directed bipartite switches in the degree-`B`, depth-`d`
Butterfly graph. -/
abbrev ButterflySwitch (B d : ℕ) : Type :=
  Σ k : Fin d, ({h : Fin d // h ≠ k} → Fin B)

/-- Extend a switch index `m = ⟨k, u⟩` and digit `c : Fin B` to the base-`B`, `d`-digit label
`u[k ↦ c]`. -/
def butterflySwitchLabel {B d : ℕ} (m : ButterflySwitch B d) (c : Fin B) : Fin d → Fin B :=
  fun h ↦ if hh : h = m.1 then c else m.2 ⟨h, hh⟩

@[simp, grind =]
theorem butterflySwitchLabel_self {B d : ℕ} (m : ButterflySwitch B d) (c : Fin B) :
    butterflySwitchLabel m c m.1 = c := by
  simp [butterflySwitchLabel]

@[simp, grind =]
theorem butterflySwitchLabel_of_ne {B d : ℕ} (m : ButterflySwitch B d) (c : Fin B) {h : Fin d}
    (hh : h ≠ m.1) :
    butterflySwitchLabel m c h = m.2 ⟨h, hh⟩ := by
  simp [butterflySwitchLabel, hh]

/-- Canonical switch-wire bijection identifying switch-wire pairs `(((k, u), a), b)` with Butterfly
edges `(k, u[k ↦ a], u[k ↦ b])`. -/
def butterflySwitchWireEquiv (B d : ℕ) :
    ((ButterflySwitch B d × Fin B) × Fin B) ≃ ButterflyEdge B d where
  toFun p :=
    { layer := p.1.1.1
      src := butterflySwitchLabel p.1.1 p.1.2
      dst := butterflySwitchLabel p.1.1 p.2
      agree_of_ne := fun h hh ↦ by simp [hh] }
  invFun e := ((⟨e.layer, fun h ↦ e.src h.val⟩, e.src e.layer), e.dst e.layer)
  left_inv := by
    rintro ⟨⟨⟨k, u⟩, a⟩, b⟩
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · refine Sigma.ext rfl (heq_of_eq (funext fun ⟨h, hh⟩ ↦ ?_))
      exact butterflySwitchLabel_of_ne ⟨k, u⟩ a hh
    · exact butterflySwitchLabel_self ⟨k, u⟩ a
    · exact butterflySwitchLabel_self ⟨k, u⟩ b
  right_inv e := by
    refine ButterflyEdge.ext rfl (funext fun h ↦ ?_) (funext fun h ↦ ?_)
    · by_cases hh : h = e.layer
      · subst hh; exact butterflySwitchLabel_self ⟨e.layer, fun h' ↦ e.src h'.val⟩ (e.src e.layer)
      · exact butterflySwitchLabel_of_ne _ _ hh
    · by_cases hh : h = e.layer
      · subst hh; exact butterflySwitchLabel_self ⟨e.layer, fun h' ↦ e.src h'.val⟩ (e.dst e.layer)
      · exact (butterflySwitchLabel_of_ne _ _ hh).trans (e.agree_of_ne h hh)

@[simp, grind =]
theorem butterflySwitchWireEquiv_layer (B d : ℕ)
    (p : (ButterflySwitch B d × Fin B) × Fin B) :
    (butterflySwitchWireEquiv B d p).layer = p.1.1.1 := by rfl

@[simp, grind =]
theorem butterflySwitchWireEquiv_src (B d : ℕ)
    (p : (ButterflySwitch B d × Fin B) × Fin B) :
    (butterflySwitchWireEquiv B d p).src = butterflySwitchLabel p.1.1 p.1.2 := by rfl

@[simp, grind =]
theorem butterflySwitchWireEquiv_dst (B d : ℕ)
    (p : (ButterflySwitch B d × Fin B) × Fin B) :
    (butterflySwitchWireEquiv B d p).dst = butterflySwitchLabel p.1.1 p.2 := by rfl

@[simp, grind =]
theorem butterflySwitchWireEquiv_symm_apply (B d : ℕ) (e : ButterflyEdge B d) :
    (butterflySwitchWireEquiv B d).symm e =
      ((⟨e.layer, fun h ↦ e.src h.val⟩, e.src e.layer), e.dst e.layer) := by rfl

instance instFintypeButterflyEdge (B d : ℕ) : Fintype (ButterflyEdge B d) :=
  Fintype.ofEquiv ((ButterflySwitch B d × Fin B) × Fin B) (butterflySwitchWireEquiv B d)

/-- Exact switch count: `Fintype.card (ButterflySwitch B d) = d * B ^ (d - 1)`. -/
theorem card_butterflySwitch (B d : ℕ) :
    Fintype.card (ButterflySwitch B d) = d * B ^ (d - 1) := by
  have hne : ∀ k : Fin d, Fintype.card {h : Fin d // h ≠ k} = d - 1 := fun k ↦ by
    let eqv : {h : Fin d // h ≠ k} ≃ ↥((Finset.univ : Finset (Fin d)).erase k) :=
      { toFun := fun x ↦ ⟨x.val, Finset.mem_erase.mpr ⟨x.property, Finset.mem_univ x.val⟩⟩
        invFun := fun x ↦ ⟨x.val, (Finset.mem_erase.mp x.property).1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr eqv, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ k),
      Finset.card_univ, Fintype.card_fin]
  rw [Fintype.card_sigma]
  have hterm : ∀ k : Fin d, Fintype.card ({h : Fin d // h ≠ k} → Fin B) = B ^ (d - 1) :=
    fun k ↦ by rw [Fintype.card_fun, Fintype.card_fin, hne k]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Exact directed-edge count: `Fintype.card (ButterflyEdge B d) = d * B ^ (d + 1)`. -/
@[simp, grind =]
theorem card_butterflyEdge (B d : ℕ) :
    Fintype.card (ButterflyEdge B d) = d * B ^ (d + 1) := by
  rw [Fintype.card_congr (butterflySwitchWireEquiv B d).symm, Fintype.card_prod,
    Fintype.card_prod, card_butterflySwitch, Fintype.card_fin]
  cases d with
  | zero => simp
  | succ d' =>
    change ((d' + 1) * B ^ d') * B * B = (d' + 1) * B ^ (d' + 2)
    ring

end ButterflyGraph

/-! ### 2. Canonical Source-to-Sink Paths, Directed Walks, and Reachability Oracle -/

section CanonicalPathsAndReachability

/-- The `k`-th hybrid vertex label along the canonical Butterfly path from `(0, s)` to `(d, t)`,
equal to `t h` for `h < k` and `s h` for `h ≥ k`. -/
def butterflyPathVertex {B d : ℕ} (s t : Fin d → Fin B) (k : Fin (d + 1)) : Fin d → Fin B :=
  fun h ↦ if h.val < k.val then t h else s h

theorem butterflyPathVertex_apply {B d : ℕ} (s t : Fin d → Fin B) (k : Fin (d + 1)) (h : Fin d) :
    butterflyPathVertex s t k h = if h.val < k.val then t h else s h := by rfl

@[simp, grind =]
theorem butterflyPathVertex_zero {B d : ℕ} (s t : Fin d → Fin B) :
    butterflyPathVertex s t 0 = s := by
  funext h; simp [butterflyPathVertex]

@[simp, grind =]
theorem butterflyPathVertex_last {B d : ℕ} (s t : Fin d → Fin B) :
    butterflyPathVertex s t (Fin.last d) = t := by
  funext h; simp [butterflyPathVertex, h.isLt]

/-- The `k`-th canonical Butterfly path edge `(k, v_k, v_{k+1})`. -/
def butterflyPathEdge {B d : ℕ} (s t : Fin d → Fin B) (k : Fin d) : ButterflyEdge B d where
  layer := k
  src := butterflyPathVertex s t k.castSucc
  dst := butterflyPathVertex s t k.succ
  agree_of_ne h hh := by
    have hne : h.val ≠ k.val := Fin.val_ne_of_ne hh
    simp only [butterflyPathVertex, Fin.val_castSucc, Fin.val_succ]
    by_cases hlt : h.val < k.val
    · have hlt' : h.val < k.val + 1 := by omega
      simp [hlt, hlt']
    · have hlt' : ¬ h.val < k.val + 1 := by omega
      simp [hlt, hlt']

@[simp, grind =]
theorem butterflyPathEdge_layer {B d : ℕ} (s t : Fin d → Fin B) (k : Fin d) :
    (butterflyPathEdge s t k).layer = k := by rfl

@[simp, grind =]
theorem butterflyPathEdge_src {B d : ℕ} (s t : Fin d → Fin B) (k : Fin d) :
    (butterflyPathEdge s t k).src = butterflyPathVertex s t k.castSucc := by rfl

@[simp, grind =]
theorem butterflyPathEdge_dst {B d : ℕ} (s t : Fin d → Fin B) (k : Fin d) :
    (butterflyPathEdge s t k).dst = butterflyPathVertex s t k.succ := by rfl

/-- Canonical Butterfly path edge set `P(s, t) ⊆ ButterflyEdge B d` from `(0, s)` to `(d, t)`. -/
def butterflyCanonicalPath {B d : ℕ} (s t : Fin d → Fin B) : Finset (ButterflyEdge B d) :=
  Finset.univ.image (butterflyPathEdge s t)

@[simp]
theorem butterflyPathEdge_mem_butterflyCanonicalPath {B d : ℕ} (s t : Fin d → Fin B) (k : Fin d) :
    butterflyPathEdge s t k ∈ butterflyCanonicalPath s t :=
  Finset.mem_image_of_mem (butterflyPathEdge s t) (Finset.mem_univ k)

/-- Every canonical Butterfly path `P(s, t)` consists of `d` distinct edges. -/
@[simp, grind =]
theorem card_butterflyCanonicalPath {B d : ℕ} (s t : Fin d → Fin B) :
    (butterflyCanonicalPath s t).card = d := by
  rw [butterflyCanonicalPath, Finset.card_image_of_injective _
    (fun k₁ k₂ h ↦ congrArg ButterflyEdge.layer h), Finset.card_univ, Fintype.card_fin]

/-- **Coordinate Characterization of Canonical Butterfly Paths**: an edge `e` belongs to `P(s, t)`
iff `e.src h = s h` for all `h ≥ e.layer` and `e.dst h = t h` for all `h ≤ e.layer`. -/
theorem mem_butterflyCanonicalPath_iff {B d : ℕ} {s t : Fin d → Fin B} {e : ButterflyEdge B d} :
    e ∈ butterflyCanonicalPath s t ↔
      (∀ h : Fin d, e.layer ≤ h → e.src h = s h) ∧
        (∀ h : Fin d, h ≤ e.layer → e.dst h = t h) := by
  rw [butterflyCanonicalPath, Finset.mem_image]
  constructor
  · rintro ⟨k, _, rfl⟩
    refine ⟨fun h hkh ↦ ?_, fun h hhk ↦ ?_⟩
    · have hnlt : ¬ h.val < k.val := not_lt.mpr hkh
      simp [butterflyPathVertex, hnlt]
    · have hlt : h.val < k.val + 1 := Nat.lt_succ_of_le hhk
      simp [butterflyPathVertex, hlt]
  · rintro ⟨hsrc, hdst⟩
    refine ⟨e.layer, Finset.mem_univ _, ?_⟩
    refine ButterflyEdge.ext rfl (funext fun h ↦ ?_) (funext fun h ↦ ?_)
    · simp only [butterflyPathEdge_src, butterflyPathVertex, Fin.val_castSucc]
      split_ifs with hlt
      · have hne : h ≠ e.layer := Fin.ne_of_lt hlt
        exact (hdst h (le_of_lt hlt)).symm.trans (e.agree_of_ne h hne).symm
      · exact (hsrc h (not_lt.mp hlt)).symm
    · simp only [butterflyPathEdge_dst, butterflyPathVertex, Fin.val_succ]
      split_ifs with hlt
      · exact (hdst h (Nat.le_of_lt_succ hlt)).symm
      · have hgt : e.layer < h := lt_of_not_ge (fun hle ↦ hlt (Nat.lt_succ_of_le hle))
        exact (hsrc h (le_of_lt hgt)).symm.trans (e.agree_of_ne h (Fin.ne_of_gt hgt))

/-- Predicate asserting that `u : Fin (d + 1) → (Fin d → Fin B)` is a directed source-to-sink walk
from `(0, s)` to `(d, t)` using only Butterfly edges in `E`. -/
def IsButterflyWalk {B d : ℕ} (E : Finset (ButterflyEdge B d)) (s t : Fin d → Fin B)
    (u : Fin (d + 1) → (Fin d → Fin B)) : Prop :=
  u 0 = s ∧ u (Fin.last d) = t ∧
    ∀ k : Fin d, ∃ e ∈ E, e.layer = k ∧ e.src = u k.castSucc ∧ e.dst = u k.succ

theorem isButterflyWalk_iff {B d : ℕ} {E : Finset (ButterflyEdge B d)} {s t : Fin d → Fin B}
    {u : Fin (d + 1) → (Fin d → Fin B)} :
    IsButterflyWalk E s t u ↔
      u 0 = s ∧ u (Fin.last d) = t ∧
        ∀ k : Fin d, ∃ e ∈ E, e.layer = k ∧ e.src = u k.castSucc ∧ e.dst = u k.succ := by rfl

instance instDecidableIsButterflyWalk {B d : ℕ} (E : Finset (ButterflyEdge B d))
    (s t : Fin d → Fin B) (u : Fin (d + 1) → (Fin d → Fin B)) :
    Decidable (IsButterflyWalk E s t u) :=
  decidable_of_iff _ isButterflyWalk_iff.symm

/-- **Uniqueness of Directed Butterfly Walks**: every directed source-to-sink walk from `(0, s)` to
`(d, t)` in `E` coincides with `butterflyPathVertex s t`. -/
theorem IsButterflyWalk.eq_butterflyPathVertex {B d : ℕ} {E : Finset (ButterflyEdge B d)}
    {s t : Fin d → Fin B} {u : Fin (d + 1) → (Fin d → Fin B)} (hu : IsButterflyWalk E s t u) :
    u = butterflyPathVertex s t := by
  rcases hu with ⟨hu0, hud, hstep⟩
  have hge : ∀ (m : ℕ) (hm : m ≤ d) (h : Fin d),
      m ≤ h.val → u ⟨m, Nat.lt_succ_of_le hm⟩ h = s h := by
    intro m
    induction m with
    | zero => intro _ h _; exact congrFun hu0 h
    | succ m ih =>
      intro hm h hmh
      let r : Fin d := ⟨m, hm⟩
      obtain ⟨e, _, hlay, hsrc, hdst⟩ := hstep r
      have hne : h ≠ e.layer := by rw [hlay]; exact Fin.ne_of_gt (show r < h from hmh)
      have h1 : u ⟨m + 1, Nat.lt_succ_of_le hm⟩ h = e.dst h := (congrFun hdst h).symm
      have h2 : e.src h = u ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ h := congrFun hsrc h
      rw [h1, ← e.agree_of_ne h hne, h2]
      exact ih (Nat.le_of_succ_le hm) h (Nat.le_of_succ_le hmh)
  have hlt : ∀ (m : ℕ) (hm : m ≤ d) (h : Fin d),
      h.val < d - m → u ⟨d - m, by omega⟩ h = t h := by
    intro m
    induction m with
    | zero => intro _ h _; simpa [Fin.last] using congrFun hud h
    | succ m ih =>
      intro hm h hlt_sub
      let r : Fin d := ⟨d - (m + 1), by omega⟩
      obtain ⟨e, _, hlay, hsrc, hdst⟩ := hstep r
      have hne : h ≠ e.layer := by rw [hlay]; exact Fin.ne_of_lt (show h < r from hlt_sub)
      have h1 : u ⟨d - (m + 1), by omega⟩ h = e.src h := (congrFun hsrc h).symm
      have h2 : e.dst h = u ⟨d - m, by omega⟩ h := by
        have hsucc : r.succ = ⟨d - m, by omega⟩ := Fin.ext (by dsimp [r]; omega)
        rw [hdst, hsucc]
      rw [h1, e.agree_of_ne h hne, h2]
      exact ih (Nat.le_of_succ_le hm) h (by omega)
  funext k h
  rw [butterflyPathVertex_apply]
  split_ifs with hkh
  · have hsub : d - (d - k.val) = k.val := by omega
    have hk_eq : k = ⟨d - (d - k.val), by omega⟩ := Fin.ext hsub.symm
    rw [hk_eq]
    exact hlt (d - k.val) (by omega) h (by omega)
  · exact hge k.val (Nat.le_of_lt_succ k.isLt) h (not_lt.mp hkh)

/-- Characterization of `IsButterflyWalk` via `butterflyPathVertex` and `butterflyCanonicalPath`. -/
theorem isButterflyWalk_iff_eq_and_subset {B d : ℕ} {E : Finset (ButterflyEdge B d)}
    {s t : Fin d → Fin B} {u : Fin (d + 1) → (Fin d → Fin B)} :
    IsButterflyWalk E s t u ↔ u = butterflyPathVertex s t ∧ butterflyCanonicalPath s t ⊆ E := by
  constructor
  · intro hu
    have heq := hu.eq_butterflyPathVertex
    refine ⟨heq, ?_⟩
    rw [butterflyCanonicalPath, Finset.image_subset_iff]
    intro k _
    obtain ⟨e, heE, hlay, hsrc, hdst⟩ := hu.2.2 k
    have he_eq : e = butterflyPathEdge s t k := by
      ext h
      · rw [hlay]; rfl
      · rw [hsrc, heq]; rfl
      · rw [hdst, heq]; rfl
    rwa [← he_eq]
  · rintro ⟨rfl, hsub⟩
    refine ⟨butterflyPathVertex_zero s t, butterflyPathVertex_last s t, fun k ↦ ?_⟩
    exact ⟨butterflyPathEdge s t k, hsub (butterflyPathEdge_mem_butterflyCanonicalPath s t k),
      rfl, rfl, rfl⟩

/-- In the full Butterfly graph, `butterflyPathVertex s t` is the unique source-to-sink walk from
`(0, s)` to `(d, t)`. -/
theorem existsUnique_isButterflyWalk_univ {B d : ℕ} (s t : Fin d → Fin B) :
    ∃! u : Fin (d + 1) → (Fin d → Fin B), IsButterflyWalk Finset.univ s t u :=
  ⟨butterflyPathVertex s t,
    isButterflyWalk_iff_eq_and_subset.mpr ⟨rfl, Finset.subset_univ _⟩,
    fun _ hu ↦ hu.eq_butterflyPathVertex⟩

/-- **Butterfly Reachability Oracle**, deciding whether there exists a directed source-to-sink walk
from `(0, q.1)` to `(d, q.2)` using edges in `E`. -/
def butterflyReachability (B d : ℕ) (E : Finset (ButterflyEdge B d))
    (q : (Fin d → Fin B) × (Fin d → Fin B)) : Bool :=
  decide (∃ u : Fin (d + 1) → (Fin d → Fin B), IsButterflyWalk E q.1 q.2 u)

/-- **Canonical Path Subset Characterization of Butterfly Reachability**: sink `(d, t)` is
reachable from source `(0, s)` in `E` iff `butterflyCanonicalPath s t ⊆ E`. -/
theorem butterflyReachability_eq_true_iff_subset {B d : ℕ} {E : Finset (ButterflyEdge B d)}
    {s t : Fin d → Fin B} :
    butterflyReachability B d E (s, t) = true ↔ butterflyCanonicalPath s t ⊆ E := by
  rw [butterflyReachability, decide_eq_true_eq]
  simp_rw [isButterflyWalk_iff_eq_and_subset]
  exact ⟨fun ⟨_, _, hsub⟩ ↦ hsub, fun hsub ↦ ⟨butterflyPathVertex s t, rfl, hsub⟩⟩

/-- Negated reachability characterization: `butterflyReachability B d E (s, t) = false` iff
`¬ butterflyCanonicalPath s t ⊆ E`. -/
theorem butterflyReachability_eq_false_iff {B d : ℕ} {E : Finset (ButterflyEdge B d)}
    {s t : Fin d → Fin B} :
    butterflyReachability B d E (s, t) = false ↔ ¬ butterflyCanonicalPath s t ⊆ E := by
  rw [Bool.eq_false_iff, ne_eq, butterflyReachability_eq_true_iff_subset]

end CanonicalPathsAndReachability

/-! ### 3. Switch-Permutation Decomposition into $B^d$ Vertex-Disjoint Canonical Paths -/

section SwitchPermutationDecomposition

/-- Layer-`k` permutation map induced by a switch-permutation assignment `π`. -/
def butterflyPermStep (B d : ℕ) (π : SwitchPermAlice (ButterflySwitch B d) B)
    (k : Fin d) (i : Fin d → Fin B) : Fin d → Fin B :=
  fun h ↦ if h = k then π ⟨k, fun h' ↦ i h'.val⟩ (i k) else i h

@[simp, grind =]
theorem butterflyPermStep_self (B d : ℕ) (π : SwitchPermAlice (ButterflySwitch B d) B)
    (k : Fin d) (i : Fin d → Fin B) :
    butterflyPermStep B d π k i k = π ⟨k, fun h' ↦ i h'.val⟩ (i k) := by
  simp [butterflyPermStep]

@[simp, grind =]
theorem butterflyPermStep_of_ne (B d : ℕ) (π : SwitchPermAlice (ButterflySwitch B d) B)
    (k : Fin d) (i : Fin d → Fin B) {h : Fin d} (hh : h ≠ k) :
    butterflyPermStep B d π k i h = i h := by
  simp [butterflyPermStep, hh]

/-- Permutation equivalence on `Fin d → Fin B` induced by `butterflyPermStep` at layer `k`. -/
def butterflyPermStepEquiv (B d : ℕ) (π : SwitchPermAlice (ButterflySwitch B d) B)
    (k : Fin d) : Equiv.Perm (Fin d → Fin B) where
  toFun := butterflyPermStep B d π k
  invFun := butterflyPermStep B d (fun m ↦ (π m).symm) k
  left_inv i := by
    have hsw : (⟨k, fun h' ↦ butterflyPermStep B d π k i h'.val⟩ : ButterflySwitch B d) =
        ⟨k, fun h' ↦ i h'.val⟩ := by
      congr 1; funext h'; exact butterflyPermStep_of_ne B d π k i h'.property
    funext h
    by_cases hh : h = k
    · subst hh
      rw [butterflyPermStep_self, hsw, butterflyPermStep_self, Equiv.symm_apply_apply]
    · rw [butterflyPermStep_of_ne _ _ _ _ _ hh, butterflyPermStep_of_ne _ _ _ _ _ hh]
  right_inv i := by
    have hsw : (⟨k, fun h' ↦ butterflyPermStep B d (fun m ↦ (π m).symm) k i h'.val⟩ :
        ButterflySwitch B d) = ⟨k, fun h' ↦ i h'.val⟩ := by
      congr 1; funext h'; exact butterflyPermStep_of_ne B d _ k i h'.property
    funext h
    by_cases hh : h = k
    · subst hh
      rw [butterflyPermStep_self, hsw, butterflyPermStep_self, Equiv.apply_symm_apply]
    · rw [butterflyPermStep_of_ne _ _ _ _ _ hh, butterflyPermStep_of_ne _ _ _ _ _ hh]

/-- Every single-layer switch-permutation step `butterflyPermStep B d π k` is bijective. -/
theorem bijective_butterflyPermStep (B d : ℕ)
    (π : SwitchPermAlice (ButterflySwitch B d) B) (k : Fin d) :
    Function.Bijective (butterflyPermStep B d π k) :=
  (butterflyPermStepEquiv B d π k).bijective

private def butterflyPermWalkAux (B d : ℕ)
    (π : SwitchPermAlice (ButterflySwitch B d) B) :
    ∀ (m : ℕ), m ≤ d → (Fin d → Fin B) → (Fin d → Fin B)
  | 0, _, s => s
  | m + 1, hm, s =>
      butterflyPermStep B d π ⟨m, hm⟩ (butterflyPermWalkAux B d π m (Nat.le_of_succ_le hm) s)

private lemma bijective_butterflyPermWalkAux (B d : ℕ)
    (π : SwitchPermAlice (ButterflySwitch B d) B) :
    ∀ (m : ℕ) (hm : m ≤ d), Function.Bijective (butterflyPermWalkAux B d π m hm)
  | 0, _ => Function.bijective_id
  | m + 1, hm =>
      (bijective_butterflyPermStep B d π ⟨m, hm⟩).comp
        (bijective_butterflyPermWalkAux B d π m (Nat.le_of_succ_le hm))

/-- Layer-`k` vertex label reached from source `s` by routing through switch permutations `π`. -/
def butterflyPermWalk (B d : ℕ) (π : SwitchPermAlice (ButterflySwitch B d) B)
    (s : Fin d → Fin B) (k : Fin (d + 1)) : Fin d → Fin B :=
  butterflyPermWalkAux B d π k.val (Nat.le_of_lt_succ k.isLt) s

@[simp, grind =]
theorem butterflyPermWalk_zero (B d : ℕ)
    (π : SwitchPermAlice (ButterflySwitch B d) B) (s : Fin d → Fin B) :
    butterflyPermWalk B d π s 0 = s := by rfl

@[simp, grind =]
theorem butterflyPermWalk_succ (B d : ℕ)
    (π : SwitchPermAlice (ButterflySwitch B d) B) (s : Fin d → Fin B) (k : Fin d) :
    butterflyPermWalk B d π s k.succ =
      butterflyPermStep B d π k (butterflyPermWalk B d π s k.castSucc) := by rfl

/-- At every layer `k`, the source-to-layer-`k` routing map `s ↦ butterflyPermWalk B d π s k` is
bijective. -/
theorem bijective_butterflyPermWalk (B d : ℕ)
    (π : SwitchPermAlice (ButterflySwitch B d) B) (k : Fin (d + 1)) :
    Function.Bijective (fun s ↦ butterflyPermWalk B d π s k) :=
  bijective_butterflyPermWalkAux B d π k.val (Nat.le_of_lt_succ k.isLt)

/-- Source-to-sink permutation sending each source `s` to its terminal sink label under `π`. -/
def butterflyPermSink (B d : ℕ) (π : SwitchPermAlice (ButterflySwitch B d) B)
    (s : Fin d → Fin B) : Fin d → Fin B :=
  butterflyPermWalk B d π s (Fin.last d)

/-- `butterflyPermSink B d π` is bijective on `Fin d → Fin B`. -/
theorem bijective_butterflyPermSink (B d : ℕ)
    (π : SwitchPermAlice (ButterflySwitch B d) B) :
    Function.Bijective (butterflyPermSink B d π) :=
  bijective_butterflyPermWalk B d π (Fin.last d)

/-- Single Butterfly edge `(k, i, butterflyPermStep B d π k i)` selected by `π`. -/
def butterflyPermEdge (B d : ℕ) (π : SwitchPermAlice (ButterflySwitch B d) B)
    (k : Fin d) (i : Fin d → Fin B) : ButterflyEdge B d where
  layer := k
  src := i
  dst := butterflyPermStep B d π k i
  agree_of_ne _ hh := (butterflyPermStep_of_ne B d π k i hh).symm

@[simp, grind =]
theorem butterflyPermEdge_layer (B d : ℕ) (π : SwitchPermAlice (ButterflySwitch B d) B)
    (k : Fin d) (i : Fin d → Fin B) :
    (butterflyPermEdge B d π k i).layer = k := by rfl

@[simp, grind =]
theorem butterflyPermEdge_src (B d : ℕ) (π : SwitchPermAlice (ButterflySwitch B d) B)
    (k : Fin d) (i : Fin d → Fin B) :
    (butterflyPermEdge B d π k i).src = i := by rfl

@[simp, grind =]
theorem butterflyPermEdge_dst (B d : ℕ) (π : SwitchPermAlice (ButterflySwitch B d) B)
    (k : Fin d) (i : Fin d → Fin B) :
    (butterflyPermEdge B d π k i).dst = butterflyPermStep B d π k i := by rfl

/-- Switch-permutation subgraph edge set `E(π) ⊆ ButterflyEdge B d`. -/
def butterflyPermEdges (B d : ℕ) (π : SwitchPermAlice (ButterflySwitch B d) B) :
    Finset (ButterflyEdge B d) :=
  (Finset.univ : Finset (Fin d × (Fin d → Fin B))).image fun p ↦ butterflyPermEdge B d π p.1 p.2

@[simp]
theorem butterflyPermEdge_mem_butterflyPermEdges (B d : ℕ)
    (π : SwitchPermAlice (ButterflySwitch B d) B) (k : Fin d) (i : Fin d → Fin B) :
    butterflyPermEdge B d π k i ∈ butterflyPermEdges B d π :=
  Finset.mem_image_of_mem (fun p : Fin d × (Fin d → Fin B) ↦ butterflyPermEdge B d π p.1 p.2)
    (Finset.mem_univ (k, i))

/-- Exact cardinality of a switch-permutation subgraph:
`(butterflyPermEdges B d π).card = d * B ^ d`. -/
@[simp, grind =]
theorem card_butterflyPermEdges (B d : ℕ)
    (π : SwitchPermAlice (ButterflySwitch B d) B) :
    (butterflyPermEdges B d π).card = d * B ^ d := by
  have hinj : Function.Injective
      (fun p : Fin d × (Fin d → Fin B) ↦ butterflyPermEdge B d π p.1 p.2) :=
    fun _ _ h ↦ Prod.ext (congrArg ButterflyEdge.layer h) (congrArg ButterflyEdge.src h)
  rw [butterflyPermEdges, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Under `butterflySwitchWireEquiv`, the wire graph of `π` maps onto `butterflyPermEdges B d π`. -/
theorem butterflyPermEdges_eq_image_switchWire (B d : ℕ)
    (π : SwitchPermAlice (ButterflySwitch B d) B) :
    butterflyPermEdges B d π =
      (Finset.univ.image fun w : ButterflySwitch B d × Fin B ↦ (w, π w.1 w.2)).image
        (butterflySwitchWireEquiv B d) := by
  ext e
  constructor
  · intro he
    rw [butterflyPermEdges, Finset.mem_image] at he
    rcases he with ⟨⟨k, i⟩, _, rfl⟩
    let m : ButterflySwitch B d := ⟨k, fun h ↦ i h.val⟩
    let w : ButterflySwitch B d × Fin B := (m, i k)
    refine Finset.mem_image.mpr ⟨(w, π w.1 w.2),
      Finset.mem_image_of_mem _ (Finset.mem_univ w), ?_⟩
    refine ButterflyEdge.ext rfl (funext fun h ↦ ?_) (funext fun h ↦ ?_)
    · by_cases hh : h = k
      · subst hh; exact butterflySwitchLabel_self m (i h)
      · exact butterflySwitchLabel_of_ne m (i k) hh
    · by_cases hh : h = k
      · subst hh
        rw [butterflySwitchWireEquiv_dst, butterflySwitchLabel_self, butterflyPermEdge_dst,
          butterflyPermStep_self]
      · rw [butterflySwitchWireEquiv_dst, butterflySwitchLabel_of_ne m _ hh,
          butterflyPermEdge_dst, butterflyPermStep_of_ne _ _ _ _ _ hh]
  · intro he
    rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hp with ⟨⟨⟨k, u⟩, a⟩, _, rfl⟩
    let i : Fin d → Fin B := butterflySwitchLabel ⟨k, u⟩ a
    rw [butterflyPermEdges]
    refine Finset.mem_image.mpr ⟨(k, i), Finset.mem_univ _, ?_⟩
    refine ButterflyEdge.ext rfl rfl (funext fun h ↦ ?_)
    by_cases hh : h = k
    · subst hh
      rw [butterflyPermEdge_dst, butterflyPermStep_self, butterflySwitchWireEquiv_dst,
        butterflySwitchLabel_self]
      have hsw : (⟨h, fun h' ↦ i h'.val⟩ : ButterflySwitch B d) = ⟨h, u⟩ := by
        refine Sigma.ext rfl (heq_of_eq (funext fun ⟨h', hh'⟩ ↦ ?_))
        exact butterflySwitchLabel_of_ne ⟨h, u⟩ a hh'
      rw [hsw]
      exact congrArg (π ⟨h, u⟩) (butterflySwitchLabel_self ⟨h, u⟩ a)
    · rw [butterflyPermEdge_dst, butterflyPermStep_of_ne _ _ _ _ _ hh,
        butterflySwitchWireEquiv_dst, butterflySwitchLabel_of_ne ⟨k, u⟩ _ hh]
      exact butterflySwitchLabel_of_ne ⟨k, u⟩ a hh

/-- `butterflyPermWalk B d π s` equals `butterflyPathVertex s (butterflyPermSink B d π s)`. -/
theorem butterflyPermWalk_eq_butterflyPathVertex (B d : ℕ)
    (π : SwitchPermAlice (ButterflySwitch B d) B) (s : Fin d → Fin B) :
    butterflyPermWalk B d π s = butterflyPathVertex s (butterflyPermSink B d π s) := by
  refine IsButterflyWalk.eq_butterflyPathVertex (E := butterflyPermEdges B d π) ?_
  refine ⟨rfl, rfl, fun k ↦ ⟨butterflyPermEdge B d π k (butterflyPermWalk B d π s k.castSucc),
    butterflyPermEdge_mem_butterflyPermEdges B d π k _, rfl, rfl, ?_⟩⟩
  rw [butterflyPermWalk_succ, butterflyPermEdge_dst]

/-- **Layerwise Vertex-Disjointness**: for `s₁ ≠ s₂`, the canonical paths `P(s₁, Π_π(s₁))` and
`P(s₂, Π_π(s₂))` visit distinct vertices at every layer `k`. -/
theorem ne_butterflyPathVertex_permSink_of_ne (B d : ℕ)
    (π : SwitchPermAlice (ButterflySwitch B d) B)
    {s₁ s₂ : Fin d → Fin B} (hs : s₁ ≠ s₂) (k : Fin (d + 1)) :
    butterflyPathVertex s₁ (butterflyPermSink B d π s₁) k ≠
      butterflyPathVertex s₂ (butterflyPermSink B d π s₂) k := by
  rw [← butterflyPermWalk_eq_butterflyPathVertex, ← butterflyPermWalk_eq_butterflyPathVertex]
  exact fun heq ↦ hs ((bijective_butterflyPermWalk B d π k).injective heq)

/-- **Edge-Disjointness of Switch-Permutation Canonical Paths**: the canonical paths
`{P(s, Π_π(s)) | s}` are pairwise edge-disjoint. -/
theorem pairwiseDisjoint_butterflyCanonicalPath_permSink (B d : ℕ)
    (π : SwitchPermAlice (ButterflySwitch B d) B) :
    (Set.univ : Set (Fin d → Fin B)).PairwiseDisjoint
      (fun s ↦ butterflyCanonicalPath s (butterflyPermSink B d π s)) := by
  intro s₁ _ s₂ _ hs
  refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
  dsimp only at he₁ he₂
  rw [butterflyCanonicalPath, Finset.mem_image] at he₁ he₂
  rcases he₁ with ⟨k₁, _, rfl⟩
  rcases he₂ with ⟨k₂, _, heq⟩
  have hk : k₂ = k₁ := congrArg ButterflyEdge.layer heq
  subst hk
  exact ne_butterflyPathVertex_permSink_of_ne B d π hs k₂.castSucc
    (congrArg ButterflyEdge.src heq).symm

/-- **Switch-Permutation Canonical Path Partition**: `butterflyPermEdges B d π` is the union of the
`B ^ d` canonical paths `P(s, Π_π(s))`. -/
theorem biUnion_butterflyCanonicalPath_permSink (B d : ℕ)
    (π : SwitchPermAlice (ButterflySwitch B d) B) :
    Finset.univ.biUnion (fun s : Fin d → Fin B ↦
      butterflyCanonicalPath s (butterflyPermSink B d π s)) = butterflyPermEdges B d π := by
  have hedge_eq : ∀ (s : Fin d → Fin B) (k : Fin d),
      butterflyPathEdge s (butterflyPermSink B d π s) k =
        butterflyPermEdge B d π k (butterflyPermWalk B d π s k.castSucc) := fun s k ↦ by
    ext h
    · rfl
    · rw [butterflyPathEdge_src, ← butterflyPermWalk_eq_butterflyPathVertex, butterflyPermEdge_src]
    · rw [butterflyPathEdge_dst, ← butterflyPermWalk_eq_butterflyPathVertex,
        butterflyPermWalk_succ, butterflyPermEdge_dst]
  ext e
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, butterflyCanonicalPath,
    butterflyPermEdges, Finset.mem_image, Prod.exists]
  constructor
  · rintro ⟨s, k, rfl⟩
    exact ⟨k, butterflyPermWalk B d π s k.castSucc, (hedge_eq s k).symm⟩
  · rintro ⟨k, i, rfl⟩
    obtain ⟨s, rfl⟩ := (bijective_butterflyPermWalk B d π k.castSucc).surjective i
    exact ⟨s, k, hedge_eq s k⟩

/-- **Switch-Permutation Subgraph Reachability Criterion**: `butterflyPermEdges B d π ⊆ E` iff
`butterflyReachability B d E (s, butterflyPermSink B d π s) = true` for all `s`. -/
theorem butterflyPermEdges_subset_iff (B d : ℕ)
    (π : SwitchPermAlice (ButterflySwitch B d) B)
    (E : Finset (ButterflyEdge B d)) :
    butterflyPermEdges B d π ⊆ E ↔
      ∀ s : Fin d → Fin B,
        butterflyReachability B d E (s, butterflyPermSink B d π s) = true := by
  rw [← biUnion_butterflyCanonicalPath_permSink B d π, Finset.biUnion_subset]
  simp_rw [Finset.mem_univ, true_implies, butterflyReachability_eq_true_iff_subset]

end SwitchPermutationDecomposition

/-! ### 4. Pătrașcu's Butterfly Cell-Probe Lower Bounds and Private Witnesses -/

section LowerBoundAndBenchmarks

/-- **Pătrașcu's Butterfly Reachability Cell-Probe Lower Bound (Explicit Thresholds)**: for all
`d ≥ 1`, `B ≥ 4096`, `16 * w ^ 2 ≤ B`, and `α > 0` satisfying
`log₂ (2 + S * d / (d * B ^ d)) ≤ α * log₂ B`, every adaptive deterministic `(S, w)`-cell-probe
scheme solving `butterflyReachability B d` within `T` probes satisfies
`min 1 (1 / (8 * (1 + α))) * d ≤ T`. -/
theorem butterfly_reachability_lower_bound_explicit
    {B d S w T : ℕ} {α : ℝ}
    (hd : 1 ≤ d) (hB : 4096 ≤ B) (hw : 16 * (w : ℝ) ^ 2 ≤ (B : ℝ))
    (hα : 0 < α)
    (hSpace : Real.logb 2 (2 + (S * d : ℝ) / (d * B ^ d : ℝ)) ≤ α * Real.logb 2 B)
    {D : StaticScheme (Finset (ButterflyEdge B d))
        ((Fin d → Fin B) × (Fin d → Fin B)) Bool S w}
    (hSolves : D.Solves (butterflyReachability B d))
    (hProbes : D.WithinProbes T) :
    min 1 (1 / (8 * (1 + α))) * (d : ℝ) ≤ (T : ℝ) := by
  let M := ButterflySwitch B d
  let J := Fin d → Fin B
  let Q : ℕ := B ^ d
  have hB1 : 1 ≤ B := by omega
  have hQ_card : Fintype.card J = Q := by
    dsimp [J, Q]; rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hQ_ge : 4096 ≤ Q := by
    dsimp [Q]
    calc 4096 ≤ B ^ 1 := by simpa using hB
      _ ≤ B ^ d := Nat.pow_le_pow_right hB1 hd
  have hQ1 : 1 ≤ Q := by omega
  have hM_card : Fintype.card M = d * B ^ (d - 1) := card_butterflySwitch B d
  have hM1 : 1 ≤ Fintype.card M := by
    rw [hM_card]; exact Nat.mul_le_mul hd (Nat.one_le_pow _ _ hB1)
  have hN_eq : Fintype.card M * B = d * Q := by
    rw [hM_card]; dsimp [Q]
    have hd_sub : d - 1 + 1 = d := by omega
    calc d * B ^ (d - 1) * B = d * (B ^ (d - 1) * B) := by ring
      _ = d * B ^ d := by rw [← Nat.pow_succ, Nat.succ_eq_add_one, hd_sub]
  -- Step 1: Simulate all `Q = B ^ d` routing queries in parallel to solve `switchPermDisjoint`.
  let fX : SwitchPermAlice M B → J → ((Fin d → Fin B) × (Fin d → Fin B)) :=
    fun π s ↦ (s, butterflyPermSink B d π s)
  let fY : Finset ((M × Fin B) × Fin B) → Finset (ButterflyEdge B d) :=
    fun Y ↦ Finset.univ \ Y.image (butterflySwitchWireEquiv B d)
  let ψ : SwitchPermAlice M B → (J → Bool) → Bool :=
    fun _ ansVec ↦ decide (∀ s : J, ansVec s = true)
  obtain ⟨P, hComp_raw, haP, hbP⟩ :=
    exists_protocol_of_solves_withinProbes hSolves hProbes fX fY ψ
  rw [hQ_card] at haP hbP
  have hP_splsd : P.run = switchPermDisjoint M B := by
    funext π Y
    apply Bool.eq_iff_iff.mpr
    rw [congrFun₂ hComp_raw π Y, switchPermDisjoint_eq_true_iff]
    dsimp only [ψ, fX, fY]
    rw [decide_eq_true_eq]
    rw [← butterflyPermEdges_subset_iff B d π, butterflyPermEdges_eq_image_switchWire B d π]
    let A := Finset.univ.image fun w : M × Fin B ↦ (w, π w.1 w.2)
    have hdisj_equiv : Disjoint (A.image (butterflySwitchWireEquiv B d))
        (Y.image (butterflySwitchWireEquiv B d)) ↔ Disjoint A Y := by
      rw [Finset.disjoint_left, Finset.disjoint_left]
      constructor
      · intro hdisj x hxA hxY
        exact hdisj (Finset.mem_image_of_mem _ hxA) (Finset.mem_image_of_mem _ hxY)
      · intro hdisj e heA heY
        rcases Finset.mem_image.mp heA with ⟨x₁, hx₁, rfl⟩
        rcases Finset.mem_image.mp heY with ⟨x₂, hx₂, heq⟩
        rcases (butterflySwitchWireEquiv B d).injective heq
        exact hdisj hx₁ hx₂
    rw [← hdisj_equiv, Finset.subset_sdiff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.subset_univ _, h⟩⟩
  -- Step 2: Apply the Switch-Permutation LSD lower bound and compare Alice/Bob bit budgets.
  have hlogB_ge12 : (12 : ℝ) ≤ Real.logb 2 B := by
    have h4096 : (2 : ℝ) ^ (12 : ℕ) ≤ (B : ℝ) := by
      have : 4096 ≤ (B : ℝ) := by exact_mod_cast hB
      norm_num at this ⊢; exact this
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h4096
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  have hsqrtB_ge64 : (64 : ℝ) ≤ Real.sqrt B := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 64)]
    exact Real.sqrt_le_sqrt (by norm_num; exact_mod_cast hB)
  have hd_pos : (0 : ℝ) < d := by positivity
  have hQ_pos : (0 : ℝ) < Q := by positivity
  have hN_real : ((Fintype.card M * B : ℕ) : ℝ) = (d : ℝ) * (Q : ℝ) := by exact_mod_cast hN_eq
  have hN_ge4096 : (4096 : ℝ) ≤ (d : ℝ) * (Q : ℝ) := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hQ4096 : (4096 : ℝ) ≤ Q := by exact_mod_cast hQ_ge
    nlinarith
  rcases switch_perm_lsd_sqrt_lower_bound hB hM1 hP_splsd with hAlice | hBob
  · rw [hN_real] at hAlice
    have haP_R : (aliceCost P : ℝ) + 1 ≤
        (T : ℝ) * (batchAliceBitBudget S Q : ℝ) + 2 := by
      have : (aliceCost P : ℝ) ≤ (T : ℝ) * (batchAliceBitBudget S Q : ℝ) + 1 := by
        exact_mod_cast haP
      linarith
    have h2_le : (2 : ℝ) ≤ (d : ℝ) * (Q : ℝ) * Real.logb 2 B / 8 := by nlinarith
    have hA_step : (d : ℝ) * (Q : ℝ) * Real.logb 2 B / 8 ≤
        (T : ℝ) * (batchAliceBitBudget S Q : ℝ) := by linarith
    have hSQ_eq : 1 + (S : ℝ) / (Q : ℝ) ≤ 2 + (S * d : ℝ) / (d * B ^ d : ℝ) := by
      have hdiv_eq : (S * d : ℝ) / (d * B ^ d : ℝ) = (S : ℝ) / (Q : ℝ) := by
        have hQ_cast : (Q : ℝ) = (B : ℝ) ^ d := by dsimp [Q]; push_cast; rfl
        rw [hQ_cast]; field_simp [ne_of_gt hd_pos]
      linarith
    have hlog_SQ : Real.logb 2 (1 + (S : ℝ) / (Q : ℝ)) ≤ α * Real.logb 2 B := by
      refine (Real.logb_le_logb_of_le (by norm_num) ?_ hSQ_eq).trans hSpace
      have : 0 ≤ (S : ℝ) / (Q : ℝ) := by positivity
      linarith
    have hbudget_le : (batchAliceBitBudget S Q : ℝ) ≤
        (1 + α) * (Q : ℝ) * Real.logb 2 B := by
      have hb := batchAliceBitBudget_le S hQ1
      have hQ1R : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1
      nlinarith
    have hprod_le : (d : ℝ) * (Q : ℝ) * Real.logb 2 B / 8 ≤
        (T : ℝ) * ((1 + α) * (Q : ℝ) * Real.logb 2 B) :=
      hA_step.trans (mul_le_mul_of_nonneg_left hbudget_le (Nat.cast_nonneg T))
    have hQlog_pos : 0 < (Q : ℝ) * Real.logb 2 B := mul_pos hQ_pos (by linarith)
    have hd_le : (d : ℝ) / 8 ≤ (T : ℝ) * (1 + α) := by
      refine le_of_mul_le_mul_right ?_ hQlog_pos; linarith
    have hdiv_le : 1 / (8 * (1 + α)) * (d : ℝ) ≤ (T : ℝ) := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity : 0 < 8 * (1 + α))]
      linarith
    exact (mul_le_mul_of_nonneg_right (min_le_right 1 _) (Nat.cast_nonneg d)).trans hdiv_le
  · rw [hN_real] at hBob
    have hbP_R : (bobCost P : ℝ) + 1 ≤ (T : ℝ) * (Q : ℝ) * (w : ℝ) + 1 := by
      have : (bobCost P : ℝ) ≤ (T : ℝ) * (Q : ℝ) * (w : ℝ) := by exact_mod_cast hbP
      linarith
    have h1_le : (1 : ℝ) ≤ (d : ℝ) * (Q : ℝ) * Real.sqrt B / 4 := by nlinarith
    have hB_step : (d : ℝ) * (Q : ℝ) * Real.sqrt B / 4 ≤ (T : ℝ) * (Q : ℝ) * (w : ℝ) := by
      linarith
    have hw_le : (w : ℝ) ≤ Real.sqrt B / 4 := by
      have hsq : (4 * (w : ℝ)) ^ 2 ≤ (Real.sqrt B) ^ 2 := by
        rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ B)]; linarith
      have h4w : 4 * (w : ℝ) ≤ Real.sqrt B := by
        by_contra hgt; push Not at hgt
        have hlt : (Real.sqrt B) ^ 2 < (4 * (w : ℝ)) ^ 2 :=
          pow_lt_pow_left₀ hgt (Real.sqrt_nonneg B) (by omega)
        linarith
      linarith
    have hprod_le : (d : ℝ) * ((Q : ℝ) * Real.sqrt B / 4) ≤
        (T : ℝ) * ((Q : ℝ) * Real.sqrt B / 4) := by
      calc
        (d : ℝ) * ((Q : ℝ) * Real.sqrt B / 4)
          = (d : ℝ) * (Q : ℝ) * Real.sqrt B / 4 := by ring
        _ ≤ (T : ℝ) * (Q : ℝ) * (w : ℝ) := hB_step
        _ ≤ (T : ℝ) * (Q : ℝ) * (Real.sqrt B / 4) :=
            mul_le_mul_of_nonneg_left hw_le (by positivity)
        _ = (T : ℝ) * ((Q : ℝ) * Real.sqrt B / 4) := by ring
    have hd_le_T : 1 * (d : ℝ) ≤ (T : ℝ) := by
      rw [one_mul]
      exact le_of_mul_le_mul_right hprod_le (by positivity : 0 < (Q : ℝ) * Real.sqrt B / 4)
    exact (mul_le_mul_of_nonneg_right (min_le_left 1 _) (Nat.cast_nonneg d)).trans hd_le_T

/-- **Pătrașcu's Butterfly Reachability Cell-Probe Lower Bound**: for every `α > 0`, there exist
constants `B₀ ≥ 2`, `C_w > 0`, and `c > 0` such that whenever `d ≥ 1`, `B ≥ B₀`, `B ≥ C_w * w ^ 2`,
and `log₂ (2 + S * d / (d * B ^ d)) ≤ α * log₂ B`, every adaptive deterministic `(S, w)`-scheme
solving `butterflyReachability B d` within `T` probes satisfies `c * d ≤ T`. -/
theorem butterfly_reachability_lower_bound {α : ℝ} (hα : 0 < α) :
    ∃ B₀ : ℕ, 2 ≤ B₀ ∧ ∃ C_w : ℝ, 0 < C_w ∧ ∃ c : ℝ, 0 < c ∧
      ∀ {B d S w T : ℕ},
        1 ≤ d → B₀ ≤ B → C_w * (w : ℝ) ^ 2 ≤ (B : ℝ) →
        Real.logb 2 (2 + (S * d : ℝ) / (d * B ^ d : ℝ)) ≤ α * Real.logb 2 B →
        ∀ {D : StaticScheme (Finset (ButterflyEdge B d))
            ((Fin d → Fin B) × (Fin d → Fin B)) Bool S w},
          D.Solves (butterflyReachability B d) →
          D.WithinProbes T →
          c * (d : ℝ) ≤ (T : ℝ) := by
  refine ⟨4096, by omega, 16, by norm_num, min 1 (1 / (8 * (1 + α))), by positivity, ?_⟩
  intro B d S w T hd hB hw hSpace D hSolves hProbes
  exact butterfly_reachability_lower_bound_explicit hd hB hw hα hSpace hSolves hProbes

/-! #### Private Benchmark Witnesses -/

private noncomputable def butterflyReachabilityNonAdaptive (B d : ℕ) :
    NonAdaptiveScheme (Finset (ButterflyEdge B d))
      ((Fin d → Fin B) × (Fin d → Fin B)) Bool (d * B ^ (d + 1)) 1 d :=
  let eqv : ButterflyEdge B d ≃ Fin (d * B ^ (d + 1)) :=
    (Fintype.equivFin (ButterflyEdge B d)).trans (finCongr (card_butterflyEdge B d))
  { preprocess := fun E i _ ↦ decide (eqv.symm i ∈ E)
    probeCells := fun q ↦ (butterflyCanonicalPath q.1 q.2).map eqv.toEmbedding
    card_probeCells_le := fun q ↦ by rw [Finset.card_map, card_butterflyCanonicalPath]
    decode := fun _ ρ ↦ decide (∀ c, ρ c 0 = true) }

private theorem solves_butterflyReachabilityNonAdaptive (B d : ℕ) :
    (butterflyReachabilityNonAdaptive B d).Solves (butterflyReachability B d) := by
  rw [NonAdaptiveScheme.solves_iff]
  intro E ⟨s, t⟩
  dsimp only [butterflyReachabilityNonAdaptive]
  rw [NonAdaptiveScheme.ans_mk]
  let eqv : ButterflyEdge B d ≃ Fin (d * B ^ (d + 1)) :=
    (Fintype.equivFin (ButterflyEdge B d)).trans (finCongr (card_butterflyEdge B d))
  suffices hiff :
      (∀ c : ↥((butterflyCanonicalPath s t).map eqv.toEmbedding : Set (Fin (d * B ^ (d + 1)))),
        decide (eqv.symm c.val ∈ E) = true) ↔ butterflyCanonicalPath s t ⊆ E by
    cases h : butterflyReachability B d E (s, t)
    · rw [butterflyReachability_eq_false_iff] at h
      exact decide_eq_false (h ∘ hiff.mp)
    · rw [butterflyReachability_eq_true_iff_subset] at h
      exact decide_eq_true (hiff.mpr h)
  constructor
  · intro hall e he
    have hc : eqv e ∈ (butterflyCanonicalPath s t).map eqv.toEmbedding :=
      Finset.mem_map.mpr ⟨e, he, rfl⟩
    have hdec := hall ⟨eqv e, hc⟩
    rwa [Equiv.symm_apply_apply, decide_eq_true_eq] at hdec
  · rintro hsub ⟨i, hi⟩
    rcases Finset.mem_map.mp hi with ⟨e, he, rfl⟩
    simpa using hsub he

end LowerBoundAndBenchmarks

end PaperLib.CellProbe
