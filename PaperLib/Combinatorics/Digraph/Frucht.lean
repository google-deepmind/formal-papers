module

public import PaperLib.AlgebraicTopology.SimplicialComplex.LocallyInjective
public import PaperLib.Combinatorics.Digraph.Connectivity

import Mathlib.Data.ZMod.Defs

/-!
# Frucht's Theorem for Finite Connected Simple Graphs and Strongly Connected Digraphs

This module proves Frucht's theorem (1939) realizing every finite group `G` as the automorphism
group of an arbitrarily large finite connected simple graph on `Fin m`, and derives the
corresponding realization by arbitrarily large finite strongly connected loopless digraphs:

1. **SimpleGraph–Digraph bridge**: `SimpleGraph.toDigraphAutEquiv` identifies
   `Γ.toDigraph.Iso Γ.toDigraph` multiplicatively with `Γ.Aut`, and
   `SimpleGraph.Connected.isStronglyConnected_toDigraph` lifts connectivity to strong connectivity
   (reusing `SimpleGraph.isLoopless_toDigraph` from `PaperLib.Combinatorics.Digraph.Basic`).
2. **Asymmetric connected simple graphs (`|G| = 1`)**: `SimpleGraph.asymPathGraph k` on
   `Fin (k + 7)` (path `0 - 1 - ⋯ - (k + 5)` with leaf `k + 6` at `2`) is connected and has
   trivial automorphism group (`SimpleGraph.subsingleton_aut_asymPathGraph`).
3. **Uniform Frucht gadget construction (`|G| ≥ 2` and unified theorems)**:
   `SimpleGraph.fruchtGadget G N` replaces each ordered pair `(g, h)` of distinct group
   elements by a length-`3` bridge `orig g — mid false (g, h) — mid true (g, h) — orig h` with
   even- and odd-length pendant tails of lengths `2 * (color (g⁻¹ * h) + N) + 2` and `+ 3`, plus a
   pendant `leaf g` at each `orig g`. Every automorphism acts by left multiplication
   (`SimpleGraph.fruchtGadgetAutEquiv`).

## Main declarations

- `SimpleGraph.toDigraphAutEquiv`, `SimpleGraph.Connected.isStronglyConnected_toDigraph`
- `SimpleGraph.asymPathGraph`, `SimpleGraph.connected_asymPathGraph`,
  `SimpleGraph.subsingleton_aut_asymPathGraph`
- `SimpleGraph.FruchtGadgetVert`, `SimpleGraph.fruchtGadget`,
  `SimpleGraph.connected_fruchtGadget`, `SimpleGraph.card_fruchtGadgetVert_ge`,
  `SimpleGraph.fruchtGadgetAutEquiv`
- `SimpleGraph.exists_connected_autEquiv_card_ge`, `SimpleGraph.exists_connected_autEquiv`
- `Digraph.exists_isStronglyConnected_isLoopless_autEquiv_card_ge`,
  `Digraph.exists_isStronglyConnected_isLoopless_autEquiv`
- Witnesses: `SimpleGraph.exists_connected_autEquiv_zmod_two`,
  `SimpleGraph.exists_connected_autEquiv_perm_fin_three`,
  `Digraph.exists_isStronglyConnected_isLoopless_autEquiv_perm_fin_three`
-/

@[expose] public section

open Function Relation

namespace SimpleGraph

private lemma aut_symm_adj {V : Type*} {Γ : SimpleGraph V} (φ : Γ.Aut) {u v : V}
    (h : Γ.Adj (φ u) v) : Γ.Adj u (φ.symm v) := by
  have := φ.symm.map_rel_iff.mpr h; rwa [RelIso.symm_apply_apply] at this

/-! ### 1. SimpleGraph–Digraph Automorphism and Connectivity Bridge -/

section ToDigraphBridge
variable {V : Type*}

/-- Canonical multiplicative isomorphism between the digraph automorphism group
`Γ.toDigraph.Iso Γ.toDigraph` and the simple-graph automorphism group `Γ.Aut`. -/
def toDigraphAutEquiv (Γ : SimpleGraph V) : (Γ.toDigraph.Iso Γ.toDigraph) ≃* Γ.Aut where
  toFun φ := ⟨φ.toEquiv, φ.map_rel_iff'⟩
  invFun ψ := ⟨ψ.toEquiv, ψ.map_rel_iff'⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

lemma toDigraphAutEquiv_def (Γ : SimpleGraph V) (φ : Γ.toDigraph.Iso Γ.toDigraph) :
    Γ.toDigraphAutEquiv φ = ⟨φ.toEquiv, φ.map_rel_iff'⟩ := rfl

@[simp, grind =]
theorem toDigraphAutEquiv_apply (Γ : SimpleGraph V) (φ : Γ.toDigraph.Iso Γ.toDigraph) (v : V) :
    Γ.toDigraphAutEquiv φ v = φ v := rfl

@[simp, grind =]
theorem toDigraphAutEquiv_symm_apply (Γ : SimpleGraph V) (ψ : Γ.Aut) (v : V) :
    (Γ.toDigraphAutEquiv.symm ψ) v = ψ v := rfl

/-- Connectivity of a simple graph `Γ` implies strong connectivity of its bidirected digraph
`Γ.toDigraph`. -/
theorem Connected.isStronglyConnected_toDigraph {Γ : SimpleGraph V} (h : Γ.Connected) :
    Γ.toDigraph.IsStronglyConnected := fun u v ↦ by
  obtain ⟨p⟩ := h.preconnected u v
  induction p with
  | nil => exact .refl
  | cons hadj _ ih => exact .head hadj ih

end ToDigraphBridge

/-! ### 2. Asymmetric Connected Simple Graphs of Arbitrarily Large Order -/

section AsymmetricPath

/-- Adjacency relation for `SimpleGraph.asymPathGraph k` on `Fin (k + 7)`: a path
`0 - 1 - ⋯ - (k + 5)` with a single pendant leaf `k + 6` attached to vertex `2`. -/
def asymPathAdj (k : ℕ) (u v : Fin (k + 7)) : Prop :=
  (u.val < k + 5 ∧ v.val = u.val + 1) ∨ (v.val < k + 5 ∧ u.val = v.val + 1) ∨
  (u.val = 2 ∧ v.val = k + 6) ∨ (u.val = k + 6 ∧ v.val = 2)

/-- Explicit asymmetric connected simple graph on `Fin (k + 7)`: a path `0 - 1 - ⋯ - (k + 5)` with
one pendant leaf `k + 6` attached to vertex `2`. -/
def asymPathGraph (k : ℕ) : SimpleGraph (Fin (k + 7)) where
  Adj := asymPathAdj k
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr (.inr ⟨h2, h1⟩))
    · exact .inr (.inr (.inl ⟨h2, h1⟩))⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

lemma asymPathGraph_def (k : ℕ) : (asymPathGraph k).Adj = asymPathAdj k := rfl

@[simp, grind =]
theorem asymPathGraph_adj (k : ℕ) (u v : Fin (k + 7)) :
    (asymPathGraph k).Adj u v ↔
      (u.val < k + 5 ∧ v.val = u.val + 1) ∨ (v.val < k + 5 ∧ u.val = v.val + 1) ∨
      (u.val = 2 ∧ v.val = k + 6) ∨ (u.val = k + 6 ∧ v.val = 2) := .rfl

private lemma asymPathGraph_adj_succ (k m : ℕ) (hm : m < k + 5) :
    (asymPathGraph k).Adj ⟨m, by omega⟩ ⟨m + 1, by omega⟩ := .inl ⟨hm, rfl⟩

private lemma asymPathGraph_reachable_zero (k : ℕ) :
    ∀ n (hn : n < k + 6), (asymPathGraph k).Reachable ⟨0, by omega⟩ ⟨n, by omega⟩
  | 0, _ => .refl _
  | n + 1, hn =>
    (asymPathGraph_reachable_zero k n (by omega)).trans
      (asymPathGraph_adj_succ k n (by omega)).reachable

/-- `asymPathGraph k` is connected for every `k : ℕ`. -/
theorem connected_asymPathGraph (k : ℕ) : (asymPathGraph k).Connected := by
  have hreach : ∀ w : Fin (k + 7), (asymPathGraph k).Reachable ⟨0, by omega⟩ w := fun w ↦ by
    by_cases hw : w.val < k + 6
    · simpa using asymPathGraph_reachable_zero k w.val hw
    · rw [show w = ⟨k + 6, by omega⟩ from Fin.ext (by dsimp; omega)]
      exact (asymPathGraph_reachable_zero k 2 (by omega)).trans
        (Adj.reachable (.inr (.inr (.inl ⟨rfl, rfl⟩))))
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

private lemma asymPathGraph_adj_ne_two {k : ℕ} {u v : Fin (k + 7)}
    (hu2 : u.val ≠ 2) (huL : u.val ≠ k + 6) (h : (asymPathGraph k).Adj u v) :
    v.val = u.val + 1 ∨ v.val + 1 = u.val := by
  rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

private lemma asymPathGraph_adj_two {k : ℕ} {v : Fin (k + 7)}
    (h : (asymPathGraph k).Adj ⟨2, by omega⟩ v) :
    v.val = 1 ∨ v.val = 3 ∨ v.val = k + 6 := by
  rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> (try dsimp at h) <;> omega

private lemma asymPathGraph_adj_leaf {k : ℕ} {v : Fin (k + 7)}
    (h : (asymPathGraph k).Adj ⟨k + 6, by omega⟩ v) : v.val = 2 := by
  rcases h with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> (try dsimp at h) <;> omega

/-- `asymPathGraph k` has trivial automorphism group (`Subsingleton (asymPathGraph k).Aut`). -/
theorem subsingleton_aut_asymPathGraph (k : ℕ) : Subsingleton (asymPathGraph k).Aut := by
  refine ⟨fun φ ψ ↦ ?_⟩
  suffices h1 : ∀ σ : (asymPathGraph k).Aut, σ = 1 by rw [h1 φ, h1 ψ]
  intro σ
  have h2L : (asymPathGraph k).Adj ⟨2, by omega⟩ ⟨k + 6, by omega⟩ := .inr (.inr (.inl ⟨rfl, rfl⟩))
  have hne : ∀ {a b : ℕ} (ha : a < k + 7) (hb : b < k + 7), a ≠ b →
      (⟨a, ha⟩ : Fin (k + 7)) ≠ ⟨b, hb⟩ := fun _ _ hab h ↦ hab (congrArg Fin.val h)
  have h2 : σ ⟨2, by omega⟩ = ⟨2, by omega⟩ := Fin.ext <| by
    let v1 : Fin (k + 7) := ⟨1, by omega⟩; let v2 : Fin (k + 7) := ⟨2, by omega⟩
    let v3 : Fin (k + 7) := ⟨3, by omega⟩; let vL : Fin (k + 7) := ⟨k + 6, by omega⟩
    by_contra hu2; dsimp at hu2
    have hx := σ.map_rel_iff.mpr (show (asymPathGraph k).Adj v2 v1 from
      (asymPathGraph_adj_succ k 1 (by omega)).symm)
    have hy := σ.map_rel_iff.mpr (show (asymPathGraph k).Adj v2 v3 from
      asymPathGraph_adj_succ k 2 (by omega))
    have hz := σ.map_rel_iff.mpr (show (asymPathGraph k).Adj v2 vL from h2L)
    have hxy : σ v1 ≠ σ v3 := σ.injective.ne (hne _ _ (by omega))
    have hxz : σ v1 ≠ σ vL := σ.injective.ne (hne _ _ (by omega))
    have hyz : σ v3 ≠ σ vL := σ.injective.ne (hne _ _ (by omega))
    by_cases huL : (σ v2).val = k + 6
    · have hu : σ v2 = vL := Fin.ext huL
      rw [hu] at hx hy
      exact hxy (Fin.ext ((asymPathGraph_adj_leaf hx).trans (asymPathGraph_adj_leaf hy).symm))
    · have hxy' : (σ v1).val ≠ (σ v3).val := fun h ↦ hxy (Fin.ext h)
      have hxz' : (σ v1).val ≠ (σ vL).val := fun h ↦ hxz (Fin.ext h)
      have hyz' : (σ v3).val ≠ (σ vL).val := fun h ↦ hyz (Fin.ext h)
      rcases asymPathGraph_adj_ne_two hu2 huL hx with hx | hx <;>
        rcases asymPathGraph_adj_ne_two hu2 huL hy with hy | hy <;>
        rcases asymPathGraph_adj_ne_two hu2 huL hz with hz | hz <;> omega
  have hL : σ ⟨k + 6, by omega⟩ = ⟨k + 6, by omega⟩ := by
    have hadj : (asymPathGraph k).Adj ⟨2, by omega⟩ (σ ⟨k + 6, by omega⟩) := by
      rw [← h2]; exact σ.map_rel_iff.mpr h2L
    have huniq : ∀ w, (asymPathGraph k).Adj (σ ⟨k + 6, by omega⟩) w → w = ⟨2, by omega⟩ :=
      fun w hw ↦ (σ.apply_symm_apply w).symm.trans
        ((congrArg σ (Fin.ext (asymPathGraph_adj_leaf (aut_symm_adj σ hw)))).trans h2)
    rcases asymPathGraph_adj_two hadj with hv | hv | hv
    · have h1L : σ ⟨k + 6, by omega⟩ = ⟨1, by omega⟩ := Fin.ext hv
      exact (hne _ _ (by omega)
        (huniq ⟨0, by omega⟩ (h1L.symm ▸ (asymPathGraph_adj_succ k 0 (by omega)).symm))).elim
    · have h3L : σ ⟨k + 6, by omega⟩ = ⟨3, by omega⟩ := Fin.ext hv
      exact (hne _ _ (by omega)
        (huniq ⟨4, by omega⟩ (h3L.symm ▸ asymPathGraph_adj_succ k 3 (by omega)))).elim
    · exact Fin.ext hv
  have h1 : σ ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
    have hadj : (asymPathGraph k).Adj ⟨2, by omega⟩ (σ ⟨1, by omega⟩) := by
      rw [← h2]; exact σ.map_rel_iff.mpr (asymPathGraph_adj_succ k 1 (by omega)).symm
    rcases asymPathGraph_adj_two hadj with hv | hv | hv
    · exact Fin.ext hv
    · exfalso
      have h3 : σ ⟨1, by omega⟩ = ⟨3, by omega⟩ := Fin.ext hv
      have h0adj : (asymPathGraph k).Adj ⟨3, by omega⟩ (σ ⟨0, by omega⟩) := by
        rw [← h3]; exact σ.map_rel_iff.mpr (asymPathGraph_adj_succ k 0 (by omega)).symm
      have h0ne2 : (σ ⟨0, by omega⟩).val ≠ 2 := fun h ↦
        hne _ _ (by omega) (σ.injective ((Fin.ext h).trans h2.symm))
      have h0eq4 : σ ⟨0, by omega⟩ = ⟨4, by omega⟩ := Fin.ext <| by
        rcases asymPathGraph_adj_ne_two (by dsimp; omega) (by dsimp; omega) h0adj with h | h <;>
          simp only at h ⊢ <;> omega
      have hpre := aut_symm_adj σ (h0eq4 ▸ asymPathGraph_adj_succ k 4 (by omega))
      have hpre1 : σ.symm ⟨5, by omega⟩ = ⟨1, by omega⟩ := Fin.ext <| by
        rcases asymPathGraph_adj_ne_two (by dsimp; omega) (by dsimp; omega) hpre with h | h <;>
          simp only at h ⊢ <;> omega
      exact hne _ _ (by omega) ((σ.apply_symm_apply _).symm.trans ((congrArg σ hpre1).trans h3))
    · exact (hne _ _ (by omega) (σ.injective ((Fin.ext hv).trans hL.symm))).elim
  have h0 : σ ⟨0, by omega⟩ = ⟨0, by omega⟩ := Fin.ext <| by
    have hadj : (asymPathGraph k).Adj ⟨1, by omega⟩ (σ ⟨0, by omega⟩) := by
      rw [← h1]; exact σ.map_rel_iff.mpr (asymPathGraph_adj_succ k 0 (by omega)).symm
    have hne2 : (σ ⟨0, by omega⟩).val ≠ 2 := fun h ↦
      hne _ _ (by omega) (σ.injective ((Fin.ext h).trans h2.symm))
    rcases hadj with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp only at h ⊢ <;> omega
  have h3 : σ ⟨3, by omega⟩ = ⟨3, by omega⟩ := Fin.ext <| by
    have hadj : (asymPathGraph k).Adj ⟨2, by omega⟩ (σ ⟨3, by omega⟩) := by
      rw [← h2]; exact σ.map_rel_iff.mpr (asymPathGraph_adj_succ k 2 (by omega))
    rcases asymPathGraph_adj_two hadj with hv | hv | hv
    · exact (hne _ _ (by omega) (σ.injective ((Fin.ext hv).trans h1.symm))).elim
    · exact hv
    · exact (hne _ _ (by omega) (σ.injective ((Fin.ext hv).trans hL.symm))).elim
  have hfixPath : ∀ n (hn : n < k + 6), σ ⟨n, by omega⟩ = ⟨n, by omega⟩ := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn; match n with
      | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
      | m + 4 =>
        have hadj : (asymPathGraph k).Adj ⟨m + 3, by omega⟩ (σ ⟨m + 4, by omega⟩) := by
          rw [← ih (m + 3) (by omega) (by omega)]
          exact σ.map_rel_iff.mpr (asymPathGraph_adj_succ k (m + 3) (by omega))
        have hne' : (σ ⟨m + 4, by omega⟩).val ≠ m + 2 := fun h ↦
          hne _ _ (by omega)
            (σ.injective ((Fin.ext h).trans (ih (m + 2) (by omega) (by omega)).symm))
        rcases asymPathGraph_adj_ne_two (by dsimp; omega) (by dsimp; omega) hadj with h | h
        · exact Fin.ext h
        · simp only at h; omega
  ext v; change (σ v).val = v.val
  by_cases hv : v.val < k + 6
  · exact congrArg Fin.val (hfixPath v.val hv)
  · rw [show v = ⟨k + 6, by omega⟩ from Fin.ext (by dsimp; omega), hL]

end AsymmetricPath

/-! ### 3. Uniform Frucht Gadget Graph for Finite Nontrivial Groups -/

section FruchtGadget
variable (G : Type*) [Group G] [Finite G]

/-- Positive left-invariant color `≥ 1` assigned to every ordered pair of distinct elements of a
finite group `G`, computed from a fixed bijection `{x : G // x ≠ 1} ≃ Fin (Nat.card {x // x ≠ 1})`
evaluated at `g⁻¹ * h`. -/
noncomputable def fruchtColor (e : {p : G × G // p.1 ≠ p.2}) : ℕ :=
  (Finite.equivFin {x : G // x ≠ 1} ⟨e.val.1⁻¹ * e.val.2, fun h ↦ e.property
      (inv_mul_eq_one.mp h)⟩).val + 1

private lemma fruchtColor_eq_iff (e₁ e₂ : {p : G × G // p.1 ≠ p.2}) :
    fruchtColor G e₁ = fruchtColor G e₂ ↔ e₁.val.1⁻¹ * e₁.val.2 = e₂.val.1⁻¹ * e₂.val.2 := by
  unfold fruchtColor; constructor
  · intro h
    exact congrArg Subtype.val ((Finite.equivFin {x : G // x ≠ 1}).injective
      (Fin.ext (Nat.succ.inj h)))
  · intro h
    exact congrArg (fun x ↦ (Finite.equivFin {x : G // x ≠ 1} x).val + 1) (Subtype.ext h)

/-- Tail length `2 * (fruchtColor G e + N) + 2` (even, `b = false`) or
`2 * (fruchtColor G e + N) + 3` (odd, `b = true`) attached to bridge vertex `mid b e`. -/
noncomputable abbrev fruchtLen (N : ℕ) (b : Bool) (e : {p : G × G // p.1 ≠ p.2}) : ℕ :=
  2 * (fruchtColor G e + N) + match b with | false => 2 | true => 3

private lemma four_le_fruchtLen (N : ℕ) (b : Bool) (e : {p : G × G // p.1 ≠ p.2}) :
    4 ≤ fruchtLen G N b e := by
  have : 1 ≤ fruchtColor G e := Nat.succ_le_succ (Nat.zero_le _)
  cases b <;> dsimp [fruchtLen] <;> omega

/-- Vertex type of the Frucht gadget graph `fruchtGadget G N` for a finite group `G` and shift
`N : ℕ`: `orig g`, pendant `leaf g`, bridge vertices `mid false e` / `mid true e`, and
even- or odd-length pendant tail vertices `tail b e j`. -/
inductive FruchtGadgetVert (N : ℕ) : Type _
  | orig (g : G)
  | leaf (g : G)
  | mid (b : Bool) (e : {p : G × G // p.1 ≠ p.2})
  | tail (b : Bool) (e : {p : G × G // p.1 ≠ p.2}) (j : Fin (fruchtLen G N b e))

/-- Equivalence between `FruchtGadgetVert G N` and an explicit finite sum-sigma type. -/
noncomputable def fruchtGadgetVertEquivSum (N : ℕ) :
    FruchtGadgetVert G N ≃
      ((G ⊕ G) ⊕ (Bool × {p : G × G // p.1 ≠ p.2})) ⊕
        (Σ p : Bool × {p : G × G // p.1 ≠ p.2}, Fin (fruchtLen G N p.1 p.2)) where
  toFun
    | .orig g => .inl (.inl (.inl g))
    | .leaf g => .inl (.inl (.inr g))
    | .mid b e => .inl (.inr (b, e))
    | .tail b e j => .inr ⟨(b, e), j⟩
  invFun
    | .inl (.inl (.inl g)) => .orig g
    | .inl (.inl (.inr g)) => .leaf g
    | .inl (.inr (b, e)) => .mid b e
    | .inr ⟨(b, e), j⟩ => .tail b e j
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with ((_ | _) | ⟨_, _⟩) | ⟨⟨_, _⟩, _⟩ <;> rfl

/-- Canonical `Finite` instance on `FruchtGadgetVert G N`. -/
instance instFiniteFruchtGadgetVert (N : ℕ) : Finite (FruchtGadgetVert G N) :=
  Finite.of_equiv _ (fruchtGadgetVertEquivSum G N).symm

/-- Canonical `Fintype` instance on `FruchtGadgetVert G N`. -/
noncomputable instance instFintypeFruchtGadgetVert (N : ℕ) : Fintype (FruchtGadgetVert G N) :=
  Fintype.ofFinite (FruchtGadgetVert G N)

/-- Directed-edge relation whose symmetrization defines `fruchtGadget G N`. -/
def fruchtHalfAdj (N : ℕ) : FruchtGadgetVert G N → FruchtGadgetVert G N → Prop
  | .orig g, .leaf g' => g = g'
  | .orig g, .mid false e => g = e.val.1
  | .mid false e, .mid true e' => e = e'
  | .mid true e, .orig g => g = e.val.2
  | .mid b e, .tail b' e' j => b = b' ∧ e = e' ∧ j.val = 0
  | .tail b e j, .tail b' e' j' => b = b' ∧ e = e' ∧ j'.val = j.val + 1
  | _, _ => False

private lemma fruchtHalfAdj_mid_tail {N : ℕ} (b : Bool) (e : {p : G × G // p.1 ≠ p.2})
    (j : Fin (fruchtLen G N b e)) (hj : j.val = 0) :
    fruchtHalfAdj G N (.mid b e) (.tail b e j) := by cases b <;> exact ⟨rfl, rfl, hj⟩

/-- The Frucht gadget simple graph `fruchtGadget G N` associated to a finite group `G` and shift
`N : ℕ`. -/
def fruchtGadget (N : ℕ) : SimpleGraph (FruchtGadgetVert G N) where
  Adj u v := fruchtHalfAdj G N u v ∨ fruchtHalfAdj G N v u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with h | h <;> cases u with
    | mid b _ => cases b <;> simp [fruchtHalfAdj] at h
    | _ => simp [fruchtHalfAdj] at h⟩

lemma fruchtGadget_def (N : ℕ) :
    (fruchtGadget G N).Adj = fun u v ↦ fruchtHalfAdj G N u v ∨ fruchtHalfAdj G N v u := rfl

@[simp, grind =]
theorem fruchtGadget_adj (N : ℕ) (u v : FruchtGadgetVert G N) :
    (fruchtGadget G N).Adj u v ↔ fruchtHalfAdj G N u v ∨ fruchtHalfAdj G N v u := .rfl

private lemma tail_ext {N : ℕ} {b₁ b₂ : Bool} {e₁ e₂ : {p : G × G // p.1 ≠ p.2}}
    {j₁ : Fin (fruchtLen G N b₁ e₁)} {j₂ : Fin (fruchtLen G N b₂ e₂)}
    (hb : b₁ = b₂) (he : e₁ = e₂) (hj : j₁.val = j₂.val) :
    (FruchtGadgetVert.tail b₁ e₁ j₁ : FruchtGadgetVert G N) = .tail b₂ e₂ j₂ := by
  subst hb; subst he; exact congrArg (FruchtGadgetVert.tail b₁ e₁) (Fin.ext hj)

private lemma tail_val_eq_of_eq {N : ℕ} {b : Bool} {e : {p : G × G // p.1 ≠ p.2}}
    {j₁ j₂ : Fin (fruchtLen G N b e)}
    (h : (FruchtGadgetVert.tail b e j₁ : FruchtGadgetVert G N) = .tail b e j₂) : j₁.val = j₂.val :=
  congrArg Fin.val (eq_of_heq (FruchtGadgetVert.tail.inj h).2.2)

/-- For any finite group `G`, the Frucht gadget graph `fruchtGadget G N` is connected. -/
theorem connected_fruchtGadget (N : ℕ) : (fruchtGadget G N).Connected := by
  have horig : ∀ g h : G, (fruchtGadget G N).Reachable (.orig g) (.orig h) := fun g h ↦ by
    by_cases hgh : g = h
    · subst hgh; exact .refl _
    · let e : {p : G × G // p.1 ≠ p.2} := ⟨(g, h), hgh⟩
      have h1 : (fruchtGadget G N).Adj (.orig g) (.mid false e) := .inl rfl
      have h2 : (fruchtGadget G N).Adj (.mid false e) (.mid true e) := .inl rfl
      have h3 : (fruchtGadget G N).Adj (.mid true e) (.orig h) := .inl rfl
      exact ⟨.cons h1 (.cons h2 (.cons h3 .nil))⟩
  have htail : ∀ (b : Bool) (e : {p : G × G // p.1 ≠ p.2}) (n : ℕ) (hn : n < fruchtLen G N b e),
      (fruchtGadget G N).Reachable (.mid b e) (.tail b e ⟨n, hn⟩) := by
    intro b e n; induction n with
    | zero => intro hn; exact Adj.reachable (.inl (fruchtHalfAdj_mid_tail G b e ⟨0, hn⟩ rfl))
    | succ m ih => intro hm; exact (ih (by omega)).trans (Adj.reachable (.inl ⟨rfl, rfl, rfl⟩))
  have hmidReach : ∀ (b : Bool) (e : {p : G × G // p.1 ≠ p.2}),
      (fruchtGadget G N).Reachable (.orig (1 : G)) (.mid b e) := fun b e ↦ by
    cases b
    · exact (horig 1 e.val.1).trans (Adj.reachable (.inl rfl))
    · exact (horig 1 e.val.2).trans (Adj.reachable (.inr rfl))
  have hreach1 : ∀ v : FruchtGadgetVert G N, (fruchtGadget G N).Reachable (.orig (1 : G)) v :=
    fun v ↦ by
      cases v with
      | orig g => exact horig 1 g
      | leaf g => exact (horig 1 g).trans (Adj.reachable (.inl rfl))
      | mid b e => exact hmidReach b e
      | tail b e j => exact (hmidReach b e).trans (htail b e j.val j.isLt)
  have : Nonempty (FruchtGadgetVert G N) := ⟨.orig 1⟩
  exact ⟨fun u v ↦ (hreach1 u).symm.trans (hreach1 v)⟩

/-- For a nontrivial finite group `G`, `FruchtGadgetVert G N` has at least `N` vertices. -/
theorem card_fruchtGadgetVert_ge [Nontrivial G] (N : ℕ) :
    N ≤ Fintype.card (FruchtGadgetVert G N) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne G
  let e : {p : G × G // p.1 ≠ p.2} := ⟨(a, b), hab⟩
  have hlen : N ≤ fruchtLen G N false e := by dsimp [fruchtLen]; omega
  let f : Fin N → FruchtGadgetVert G N := fun j ↦ .tail false e ⟨j.val, lt_of_lt_of_le j.isLt hlen⟩
  simpa using Fintype.card_le_of_injective f fun _ _ h ↦ Fin.ext (tail_val_eq_of_eq G h)

/-- Left-multiplication action of `a : G` on ordered pairs of distinct elements of `G`. -/
def fruchtPairMul (a : G) (e : {p : G × G // p.1 ≠ p.2}) : {p : G × G // p.1 ≠ p.2} :=
  ⟨(a * e.val.1, a * e.val.2), fun h ↦ e.property (mul_left_cancel h)⟩

lemma fruchtLen_pairMul (N : ℕ) (b : Bool) (a : G) (e : {p : G × G // p.1 ≠ p.2}) :
    fruchtLen G N b (fruchtPairMul G a e) = fruchtLen G N b e := by
  have hc : fruchtColor G (fruchtPairMul G a e) = fruchtColor G e :=
    (fruchtColor_eq_iff G _ _).mpr (by dsimp [fruchtPairMul]; group)
  simp only [fruchtLen, hc]

/-- Left multiplication by `a : G` on `FruchtGadgetVert G N`. -/
noncomputable def fruchtLeftMul (N : ℕ) (a : G) : FruchtGadgetVert G N → FruchtGadgetVert G N
  | .orig g => .orig (a * g)
  | .leaf g => .leaf (a * g)
  | .mid b e => .mid b (fruchtPairMul G a e)
  | .tail b e j => .tail b (fruchtPairMul G a e) (Fin.cast (fruchtLen_pairMul G N b a e).symm j)

lemma fruchtLeftMul_one (N : ℕ) (v : FruchtGadgetVert G N) : fruchtLeftMul G N 1 v = v := by
  have hp : ∀ e, fruchtPairMul G 1 e = e := fun e ↦ by ext <;> simp [fruchtPairMul]
  cases v with
  | orig _ | leaf _ => simp [fruchtLeftMul]
  | mid _ e => simp [fruchtLeftMul, hp]
  | tail _ e _ => exact tail_ext G rfl (hp e) rfl

lemma fruchtLeftMul_mul (N : ℕ) (a b : G) (v : FruchtGadgetVert G N) :
    fruchtLeftMul G N (a * b) v = fruchtLeftMul G N a (fruchtLeftMul G N b v) := by
  have hp : ∀ e, fruchtPairMul G (a * b) e = fruchtPairMul G a (fruchtPairMul G b e) := fun e ↦ by
    ext <;> simp [fruchtPairMul, mul_assoc]
  cases v with
  | orig _ | leaf _ => simp [fruchtLeftMul, mul_assoc]
  | mid _ e => simp [fruchtLeftMul, hp]
  | tail _ e _ => exact tail_ext G rfl (hp e) rfl

lemma fruchtHalfAdj_leftMul (N : ℕ) (a : G) {u v : FruchtGadgetVert G N}
    (h : fruchtHalfAdj G N u v) :
    fruchtHalfAdj G N (fruchtLeftMul G N a u) (fruchtLeftMul G N a v) := by
  cases u <;> cases v <;> try (simp [fruchtHalfAdj] at h; done)
  · simp only [fruchtHalfAdj, fruchtLeftMul] at h ⊢; rw [h]
  · rename_i b _; cases b <;> simp only [fruchtHalfAdj, fruchtLeftMul, fruchtPairMul] at h ⊢; rw [h]
  · rename_i b _ _
    cases b <;> simp only [fruchtHalfAdj, fruchtLeftMul, fruchtPairMul] at h ⊢; rw [h]
  · rename_i b _ b' _
    cases b <;> cases b' <;> simp only [fruchtHalfAdj, fruchtLeftMul, fruchtPairMul] at h ⊢
    subst h; rfl
  all_goals simp only [fruchtHalfAdj, fruchtLeftMul] at h ⊢
  all_goals rcases h with ⟨rfl, rfl, hj⟩; exact ⟨rfl, rfl, hj⟩

/-- Group homomorphism `G →* (fruchtGadget G N).Aut` induced by left multiplication on group
coordinates. -/
noncomputable def fruchtLeftMulHom (N : ℕ) : G →* (fruchtGadget G N).Aut where
  toFun a :=
    { toFun := fruchtLeftMul G N a
      invFun := fruchtLeftMul G N a⁻¹
      left_inv := fun v ↦ by rw [← fruchtLeftMul_mul, inv_mul_cancel, fruchtLeftMul_one]
      right_inv := fun v ↦ by rw [← fruchtLeftMul_mul, mul_inv_cancel, fruchtLeftMul_one]
      map_rel_iff' := fun {u v} ↦
        ⟨fun h ↦ by
          have h' := h.imp (fruchtHalfAdj_leftMul G N a⁻¹) (fruchtHalfAdj_leftMul G N a⁻¹)
          change (fruchtGadget G N).Adj (fruchtLeftMul G N a⁻¹ (fruchtLeftMul G N a u))
            (fruchtLeftMul G N a⁻¹ (fruchtLeftMul G N a v)) at h'
          rwa [← fruchtLeftMul_mul, inv_mul_cancel, fruchtLeftMul_one,
            ← fruchtLeftMul_mul, inv_mul_cancel, fruchtLeftMul_one] at h',
          fun h ↦ h.imp (fruchtHalfAdj_leftMul G N a) (fruchtHalfAdj_leftMul G N a)⟩ }
  map_one' := RelIso.ext (fruchtLeftMul_one G N)
  map_mul' a b := RelIso.ext (fruchtLeftMul_mul G N a b)

@[simp, grind =]
theorem fruchtLeftMulHom_apply (N : ℕ) (a : G) (v : FruchtGadgetVert G N) :
    fruchtLeftMulHom G N a v = fruchtLeftMul G N a v := rfl

private def IsAtMostOneNeighbor {V : Type*} (Γ : SimpleGraph V) (v : V) : Prop :=
  ∀ x y : V, Γ.Adj v x → Γ.Adj v y → x = y

private def HasThreeNeighbors {V : Type*} (Γ : SimpleGraph V) (v : V) : Prop :=
  ∃ x y z : V, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ Γ.Adj v x ∧ Γ.Adj v y ∧ Γ.Adj v z

private lemma isAtMostOneNeighbor_map_iff {V : Type*} {Γ : SimpleGraph V} (φ : Γ.Aut) (v : V) :
    IsAtMostOneNeighbor Γ (φ v) ↔ IsAtMostOneNeighbor Γ v :=
  ⟨fun h x y hx hy ↦ φ.injective (h (φ x) (φ y) (φ.map_rel_iff.mpr hx) (φ.map_rel_iff.mpr hy)),
    fun h _ _ hx hy ↦ φ.symm.injective (h _ _ (aut_symm_adj φ hx) (aut_symm_adj φ hy))⟩

private lemma hasThreeNeighbors_map_iff {V : Type*} {Γ : SimpleGraph V} (φ : Γ.Aut) (v : V) :
    HasThreeNeighbors Γ (φ v) ↔ HasThreeNeighbors Γ v :=
  ⟨fun ⟨x, y, z, hxy, hxz, hyz, hx, hy, hz⟩ ↦
      ⟨φ.symm x, φ.symm y, φ.symm z, φ.symm.injective.ne hxy, φ.symm.injective.ne hxz,
        φ.symm.injective.ne hyz, aut_symm_adj φ hx, aut_symm_adj φ hy, aut_symm_adj φ hz⟩,
    fun ⟨x, y, z, hxy, hxz, hyz, hx, hy, hz⟩ ↦
      ⟨φ x, φ y, φ z, φ.injective.ne hxy, φ.injective.ne hxz, φ.injective.ne hyz,
        φ.map_rel_iff.mpr hx, φ.map_rel_iff.mpr hy, φ.map_rel_iff.mpr hz⟩⟩

private lemma isAtMostOneNeighbor_leaf (N : ℕ) (g : G) :
    IsAtMostOneNeighbor (fruchtGadget G N) (.leaf g) := fun x y hx hy ↦ by
  have h1 : ∀ w, (fruchtGadget G N).Adj (.leaf g) w → w = .orig g := fun w hw ↦ by
    cases w <;> simp only [fruchtGadget_adj, fruchtHalfAdj, false_or, or_false] at hw; rw [hw]
  rw [h1 x hx, h1 y hy]

private lemma not_isAtMostOneNeighbor_tail_of_lt_sub_one (N : ℕ) (b : Bool)
    (e : {p : G × G // p.1 ≠ p.2}) (j : Fin (fruchtLen G N b e))
    (hj : j.val + 1 < fruchtLen G N b e) :
    ¬ IsAtMostOneNeighbor (fruchtGadget G N) (.tail b e j) := fun h ↦ by
  have h2 : (fruchtGadget G N).Adj (.tail b e j) (.tail b e ⟨j.val + 1, hj⟩) := .inl ⟨rfl, rfl, rfl⟩
  by_cases hj0 : j.val = 0
  · cases h _ _ (.inr (fruchtHalfAdj_mid_tail G b e j hj0)) h2
  · have h1 : (fruchtGadget G N).Adj (.tail b e j) (.tail b e ⟨j.val - 1, by omega⟩) :=
      .inr ⟨rfl, rfl, by dsimp; omega⟩
    have hval := tail_val_eq_of_eq G (h _ _ h1 h2); dsimp at hval; omega

private lemma frucht_adj_tail_cases {N : ℕ} {b : Bool} {e : {p : G × G // p.1 ≠ p.2}}
    {j : Fin (fruchtLen G N b e)} {w : FruchtGadgetVert G N}
    (hw : (fruchtGadget G N).Adj (.tail b e j) w) :
    (w = .mid b e ∧ j.val = 0) ∨
      (∃ j' : Fin (fruchtLen G N b e), w = .tail b e j' ∧ j.val = j'.val + 1) ∨
      (∃ j' : Fin (fruchtLen G N b e), w = .tail b e j' ∧ j'.val = j.val + 1) := by
  cases w with
  | mid _ _ =>
    simp only [fruchtGadget_adj, fruchtHalfAdj, false_or] at hw
    rcases hw with ⟨rfl, rfl, hj⟩; exact .inl ⟨rfl, hj⟩
  | tail _ _ j' =>
    simp only [fruchtGadget_adj, fruchtHalfAdj] at hw
    rcases hw with ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h2⟩
    · exact .inr (.inr ⟨j', rfl, h1⟩)
    · exact .inr (.inl ⟨j', rfl, h2⟩)
  | _ => simp [fruchtGadget_adj, fruchtHalfAdj] at hw

private lemma isAtMostOneNeighbor_tail_last (N : ℕ) (b : Bool) (e : {p : G × G // p.1 ≠ p.2}) :
    IsAtMostOneNeighbor (fruchtGadget G N)
      (.tail b e ⟨fruchtLen G N b e - 1, by have := four_le_fruchtLen G N b e; omega⟩) := by
  have h4 := four_le_fruchtLen G N b e
  have h1 : ∀ w, (fruchtGadget G N).Adj (.tail b e ⟨fruchtLen G N b e - 1, by omega⟩) w →
      w = .tail b e ⟨fruchtLen G N b e - 2, by omega⟩ := fun w hw ↦ by
    rcases frucht_adj_tail_cases G hw with ⟨_, h0⟩ | ⟨j', rfl, hj'⟩ | ⟨j', _, hj'⟩
    · dsimp at h0; omega
    · exact tail_ext G rfl rfl (by dsimp at hj' ⊢; omega)
    · have := j'.isLt; dsimp at hj'; omega
  exact fun x y hx hy ↦ (h1 x hx).trans (h1 y hy).symm

private lemma not_hasThreeNeighbors_tail (N : ℕ) (b : Bool) (e : {p : G × G // p.1 ≠ p.2})
    (j : Fin (fruchtLen G N b e)) :
    ¬ HasThreeNeighbors (fruchtGadget G N) (.tail b e j) := by
  rintro ⟨x, y, z, hxy, hxz, hyz, hx, hy, hz⟩
  have h1 : ∀ {w}, (fruchtGadget G N).Adj (.tail b e j) w →
      w = (if h0 : j.val = 0 then .mid b e else .tail b e ⟨j.val - 1, by omega⟩) ∨
      ∃ hj : j.val + 1 < fruchtLen G N b e, w = .tail b e ⟨j.val + 1, hj⟩ := fun hw ↦ by
    rcases frucht_adj_tail_cases G hw with ⟨rfl, h0⟩ | ⟨j', rfl, hj'⟩ | ⟨j', rfl, hj'⟩
    · exact .inl (by simp [h0])
    · exact .inl (by rw [dite_eq_right (by omega)]; exact tail_ext G rfl rfl (by dsimp; omega))
    · exact .inr ⟨by omega, tail_ext G rfl rfl (by dsimp; omega)⟩
  rcases h1 hx with rfl | ⟨hx', rfl⟩ <;> rcases h1 hy with hy | ⟨hy', rfl⟩ <;>
    rcases h1 hz with hz | ⟨hz', rfl⟩
  all_goals first | exact hxy hy.symm | exact hxz hz.symm | exact hyz (hy.trans hz.symm)
                  | exact hxy rfl | exact hxz rfl | exact hyz rfl

private lemma isOrig_iff_hasThreeNeighbors_and_adj_leaf [Nontrivial G] (N : ℕ)
    (v : FruchtGadgetVert G N) :
    (∃ g : G, v = .orig g) ↔
      HasThreeNeighbors (fruchtGadget G N) v ∧
        ∃ w, (fruchtGadget G N).Adj v w ∧ IsAtMostOneNeighbor (fruchtGadget G N) w := by
  constructor
  · rintro ⟨g, rfl⟩; obtain ⟨h, hne⟩ := exists_ne g
    exact ⟨⟨.leaf g, .mid false ⟨(g, h), hne.symm⟩, .mid true ⟨(h, g), hne⟩,
        by simp, by simp, by simp, .inl rfl, .inl rfl, .inr rfl⟩,
      .leaf g, .inl rfl, isAtMostOneNeighbor_leaf G N g⟩
  · rintro ⟨h3, w, hvw, hw1⟩
    cases v with
    | orig g => exact ⟨g, rfl⟩
    | leaf g =>
      rcases h3 with ⟨x, y, _, hxy, _, _, hx, hy, _⟩
      exact (hxy (isAtMostOneNeighbor_leaf G N g x y hx hy)).elim
    | tail b e j => exact (not_hasThreeNeighbors_tail G N b e j h3).elim
    | mid b e =>
      exfalso; cases w with
      | orig g =>
        obtain ⟨h', hne⟩ := exists_ne g
        cases hw1 (.leaf g) (.mid false ⟨(g, h'), hne.symm⟩) (.inl rfl) (.inl rfl)
      | mid b' e' =>
        cases b'
        · cases hw1 (.orig e'.val.1) (.mid true e') (.inr rfl) (.inl rfl)
        · cases hw1 (.mid false e') (.orig e'.val.2) (.inr rfl) (.inl rfl)
      | tail b' e' j =>
        simp only [fruchtGadget_adj, fruchtHalfAdj, or_false] at hvw
        have h4 := four_le_fruchtLen G N b' e'
        exact not_isAtMostOneNeighbor_tail_of_lt_sub_one G N b' e' j (by omega) hw1
      | leaf _ => cases b <;> simp [fruchtGadget_adj, fruchtHalfAdj] at hvw

private lemma frucht_tail_step_map {N : ℕ} (φ : (fruchtGadget G N).Aut)
    (b b' : Bool) (e e' : {p : G × G // p.1 ≠ p.2})
    (hmid : φ (.mid b e) = .mid b' e')
    (ht0 : φ (.tail b e ⟨0, by have := four_le_fruchtLen G N b e; omega⟩) =
      .tail b' e' ⟨0, by have := four_le_fruchtLen G N b' e'; omega⟩) :
    ∀ n (hn : n < fruchtLen G N b e),
      ∃ hn' : n < fruchtLen G N b' e', φ (.tail b e ⟨n, hn⟩) = .tail b' e' ⟨n, hn'⟩ := by
  have h4 := four_le_fruchtLen G N b e; have h4' := four_le_fruchtLen G N b' e'
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn; match n with
    | 0 => exact ⟨by omega, ht0⟩
    | 1 =>
      have hadj : (fruchtGadget G N).Adj (.tail b' e' ⟨0, by omega⟩) (φ (.tail b e ⟨1, hn⟩)) := by
        rw [← ht0]; exact φ.map_rel_iff.mpr (.inl ⟨rfl, rfl, rfl⟩)
      rcases frucht_adj_tail_cases G hadj with ⟨hw, _⟩ | ⟨j', _, hj'⟩ | ⟨j', hw, hj'⟩
      · exact (φ.injective.ne (by simp) (hw.trans hmid.symm)).elim
      · dsimp at hj'; omega
      · exact ⟨by dsimp at hj'; omega,
          hw.trans (congrArg (FruchtGadgetVert.tail b' e') (Fin.ext hj'))⟩
    | m + 2 =>
      obtain ⟨hm1', hm1⟩ := ih (m + 1) (by omega) (by omega)
      obtain ⟨hm0', hm0⟩ := ih m (by omega) (by omega)
      have hadj : (fruchtGadget G N).Adj (.tail b' e' ⟨m + 1, hm1'⟩)
          (φ (.tail b e ⟨m + 2, hn⟩)) := by
        rw [← hm1]; exact φ.map_rel_iff.mpr (.inl ⟨rfl, rfl, rfl⟩)
      rcases frucht_adj_tail_cases G hadj with ⟨_, h0⟩ | ⟨j', hw, hj'⟩ | ⟨j', hw, hj'⟩
      · dsimp at h0; omega
      · exfalso
        have hval := tail_val_eq_of_eq G (φ.injective (hw.trans
          ((tail_ext G rfl rfl (by dsimp at hj' ⊢; omega)).trans hm0.symm)))
        dsimp at hval; omega
      · exact ⟨by dsimp at hj'; omega,
          hw.trans (congrArg (FruchtGadgetVert.tail b' e') (Fin.ext hj'))⟩

private lemma frucht_tail_len_eq {N : ℕ} (φ : (fruchtGadget G N).Aut)
    (b b' : Bool) (e e' : {p : G × G // p.1 ≠ p.2})
    (hmid : φ (.mid b e) = .mid b' e')
    (ht0 : φ (.tail b e ⟨0, by have := four_le_fruchtLen G N b e; omega⟩) =
      .tail b' e' ⟨0, by have := four_le_fruchtLen G N b' e'; omega⟩) :
    fruchtLen G N b' e' = fruchtLen G N b e := by
  have h4 := four_le_fruchtLen G N b e
  obtain ⟨hlast_lt, hlast_eq⟩ :=
    frucht_tail_step_map G φ b b' e e' hmid ht0 (fruchtLen G N b e - 1) (by omega)
  have hlast_one : IsAtMostOneNeighbor (fruchtGadget G N)
      (.tail b' e' ⟨fruchtLen G N b e - 1, hlast_lt⟩) := by
    rw [← hlast_eq]
    exact (isAtMostOneNeighbor_map_iff φ _).mpr (isAtMostOneNeighbor_tail_last G N b e)
  by_contra hne
  exact not_isAtMostOneNeighbor_tail_of_lt_sub_one G N b' e'
    ⟨fruchtLen G N b e - 1, hlast_lt⟩ (by dsimp; omega) hlast_one

private lemma frucht_tail_zero_map {N : ℕ} (φ : (fruchtGadget G N).Aut)
    (b b' : Bool) (e e' : {p : G × G // p.1 ≠ p.2})
    (hmid : φ (.mid b e) = .mid b' e')
    (horig : φ (.orig (if b then e.val.2 else e.val.1)) = .orig (if b' then e'.val.2 else e'.val.1))
    (hpart : φ (.mid (!b) e) = .mid (!b') e') :
    φ (.tail b e ⟨0, by have := four_le_fruchtLen G N b e; omega⟩) =
      .tail b' e' ⟨0, by have := four_le_fruchtLen G N b' e'; omega⟩ := by
  have h4 := four_le_fruchtLen G N b e; have h4' := four_le_fruchtLen G N b' e'
  have hadj0 : (fruchtGadget G N).Adj (.mid b' e') (φ (.tail b e ⟨0, by omega⟩)) := by
    rw [← hmid]; exact φ.map_rel_iff.mpr (.inl (fruchtHalfAdj_mid_tail G b e ⟨0, by omega⟩ rfl))
  cases hw : φ (.tail b e ⟨0, by omega⟩) with
  | orig _ =>
    rw [hw] at hadj0
    cases b' <;> simp only [fruchtGadget_adj, fruchtHalfAdj, false_or, or_false] at hadj0 <;>
      exact (φ.injective.ne (by simp)
        (hw.trans ((congrArg FruchtGadgetVert.orig hadj0).trans horig.symm))).elim
  | mid b'' _ =>
    rw [hw] at hadj0
    cases b' <;> cases b'' <;>
      simp only [fruchtGadget_adj, fruchtHalfAdj, false_or, or_false] at hadj0
    · exact (φ.injective.ne (by simp)
        (hw.trans ((congrArg (FruchtGadgetVert.mid true) hadj0.symm).trans hpart.symm))).elim
    · exact (φ.injective.ne (by simp)
        (hw.trans ((congrArg (FruchtGadgetVert.mid false) hadj0).trans hpart.symm))).elim
  | tail _ _ _ =>
    rw [hw] at hadj0; simp only [fruchtGadget_adj, fruchtHalfAdj, or_false] at hadj0
    rcases hadj0 with ⟨rfl, rfl, hj0⟩; exact congrArg (FruchtGadgetVert.tail b' e') (Fin.ext hj0)
  | leaf _ => rw [hw] at hadj0; cases b' <;> simp [fruchtGadget_adj, fruchtHalfAdj] at hadj0

/-- Every automorphism of `fruchtGadget G N` is induced by left multiplication by a unique
`a : G`. -/
theorem fruchtLeftMulHom_bijective [Nontrivial G] (N : ℕ) :
    Bijective (fruchtLeftMulHom G N) := by
  constructor
  · intro a b hab
    have h1 := DFunLike.congr_fun hab (.orig 1)
    simp only [fruchtLeftMulHom_apply, fruchtLeftMul, mul_one] at h1
    exact FruchtGadgetVert.orig.inj h1
  · intro φ
    have horig_ex : ∀ g : G, ∃ g' : G, φ (.orig g) = .orig g' := fun g ↦ by
      have hchar := (isOrig_iff_hasThreeNeighbors_and_adj_leaf G N (.orig g)).mp ⟨g, rfl⟩
      rcases hchar.2 with ⟨w, hadj, h1⟩
      exact (isOrig_iff_hasThreeNeighbors_and_adj_leaf G N (φ (.orig g))).mpr
        ⟨(hasThreeNeighbors_map_iff φ _).mpr hchar.1,
          φ w, φ.map_rel_iff.mpr hadj, (isAtMostOneNeighbor_map_iff φ w).mpr h1⟩
    choose τ hτ using horig_ex
    have hτ_inj : Injective τ := fun g₁ g₂ h ↦
      FruchtGadgetVert.orig.inj (φ.injective (by rw [hτ g₁, hτ g₂, h]))
    have hleaf : ∀ g : G, φ (.leaf g) = .leaf (τ g) := fun g ↦ by
      have hadj : (fruchtGadget G N).Adj (.orig (τ g)) (φ (.leaf g)) := by
        rw [← hτ g]; exact φ.map_rel_iff.mpr (.inl rfl)
      have h1 := (isAtMostOneNeighbor_map_iff φ (.leaf g)).mpr (isAtMostOneNeighbor_leaf G N g)
      cases hw : φ (.leaf g) with
      | leaf _ =>
        rw [hw] at hadj; simp only [fruchtGadget_adj, fruchtHalfAdj, or_false] at hadj; rw [hadj]
      | mid b' e' =>
        rw [hw] at h1; cases b'
        · cases h1 (.orig e'.val.1) (.mid true e') (.inr rfl) (.inl rfl)
        · cases h1 (.mid false e') (.orig e'.val.2) (.inr rfl) (.inl rfl)
      | _ => rw [hw] at hadj; simp [fruchtGadget_adj, fruchtHalfAdj] at hadj
    have hmid : ∀ e : {p : G × G // p.1 ≠ p.2},
        let e' : {p : G × G // p.1 ≠ p.2} := ⟨(τ e.val.1, τ e.val.2), hτ_inj.ne e.property⟩
        φ (.mid false e) = .mid false e' ∧ φ (.mid true e) = .mid true e' ∧
          fruchtColor G e' = fruchtColor G e := by
      intro e
      let e' : {p : G × G // p.1 ≠ p.2} := ⟨(τ e.val.1, τ e.val.2), hτ_inj.ne e.property⟩
      have hadjU : (fruchtGadget G N).Adj (.orig (τ e.val.1)) (φ (.mid false e)) := by
        rw [← hτ e.val.1]; exact φ.map_rel_iff.mpr (.inl rfl)
      have hadjV : (fruchtGadget G N).Adj (.orig (τ e.val.2)) (φ (.mid true e)) := by
        rw [← hτ e.val.2]; exact φ.map_rel_iff.mpr (.inr rfl)
      have hadjUV : (fruchtGadget G N).Adj (φ (.mid false e)) (φ (.mid true e)) :=
        φ.map_rel_iff.mpr (.inl rfl)
      cases hU : φ (.mid false e) with
      | leaf _ =>
        rw [hU] at hadjU; simp only [fruchtGadget_adj, fruchtHalfAdj, or_false] at hadjU
        exact (φ.injective.ne (by simp)
          (hU.trans ((congrArg _ hadjU.symm).trans (hleaf e.val.1).symm))).elim
      | mid b₁ e₁ =>
        rw [hU] at hadjU hadjUV
        cases hV : φ (.mid true e) with
        | orig g' =>
          have hchar := (isOrig_iff_hasThreeNeighbors_and_adj_leaf G N (.orig g')).mp ⟨g', rfl⟩
          rw [← hV] at hchar; rcases hchar.2 with ⟨w, hw, hw1⟩
          rcases (isOrig_iff_hasThreeNeighbors_and_adj_leaf G N (.mid true e)).mpr
            ⟨(hasThreeNeighbors_map_iff φ _).mp hchar.1, φ.symm w, aut_symm_adj φ hw,
              (isAtMostOneNeighbor_map_iff φ _).mp (by simpa using hw1)⟩ with ⟨_, hc⟩
          cases hc
        | tail b₂ e₂ j₂ =>
          exfalso; have h4 := four_le_fruchtLen G N true e
          refine not_hasThreeNeighbors_tail G N b₂ e₂ j₂ (hV ▸
            (hasThreeNeighbors_map_iff φ (.mid true e)).mpr
              ⟨.orig e.val.2, .mid false e, .tail true e ⟨0, by omega⟩,
                by simp, by simp, by simp, .inl rfl, .inr rfl, .inl ⟨rfl, rfl, rfl⟩⟩)
        | mid b₂ e₂ =>
          rw [hV] at hadjV hadjUV
          cases b₁ <;> cases b₂
          · simp [fruchtGadget_adj, fruchtHalfAdj] at hadjUV
          · simp only [fruchtGadget_adj, fruchtHalfAdj, false_or, or_false] at hadjU hadjV hadjUV
            subst hadjUV
            have he₁eq : e₁ = e' := Subtype.ext (Prod.ext hadjU.symm hadjV.symm)
            have hU' := hU.trans (congrArg (FruchtGadgetVert.mid false) he₁eq)
            have hV' := hV.trans (congrArg (FruchtGadgetVert.mid true) he₁eq)
            have hlen := frucht_tail_len_eq G φ false false e e' hU'
              (frucht_tail_zero_map G φ false false e e' hU' (hτ e.val.1) hV')
            have hcol : fruchtColor G e' = fruchtColor G e := by
              simp only [fruchtLen] at hlen; omega
            exact ⟨congrArg (FruchtGadgetVert.mid false) he₁eq,
              congrArg (FruchtGadgetVert.mid true) he₁eq, hcol⟩
          · exfalso
            simp only [fruchtGadget_adj, fruchtHalfAdj, false_or, or_false] at hadjU hadjV hadjUV
            subst hadjUV
            have hlen := frucht_tail_len_eq G φ false true e e₂ hU
              (frucht_tail_zero_map G φ false true e e₂ hU
                ((hτ e.val.1).trans (congrArg FruchtGadgetVert.orig hadjU)) hV)
            dsimp only [fruchtLen] at hlen; omega
          · simp [fruchtGadget_adj, fruchtHalfAdj] at hadjUV
        | leaf _ => rw [hV] at hadjUV; cases b₁ <;> simp [fruchtGadget_adj, fruchtHalfAdj] at hadjUV
      | _ => rw [hU] at hadjU; simp [fruchtGadget_adj, fruchtHalfAdj] at hadjU
    let a : G := τ 1
    have hτ_eq : ∀ g : G, τ g = a * g := fun g ↦ by
      by_cases hg : g = 1
      · subst hg; simp [a]
      · let e : {p : G × G // p.1 ≠ p.2} := ⟨(1, g), fun h ↦ hg h.symm⟩
        have hmul := (fruchtColor_eq_iff G _ e).mp (hmid e).2.2
        dsimp [e] at hmul; rw [inv_one, one_mul] at hmul
        calc τ g = a * (a⁻¹ * τ g) := by group
          _ = a * g := by rw [hmul]
    have hmid_a : ∀ b e, φ (.mid b e) = .mid b (fruchtPairMul G a e) := fun b e ↦ by
      have heq : (⟨(τ e.val.1, τ e.val.2), hτ_inj.ne e.property⟩ : {p : G × G // p.1 ≠ p.2}) =
          fruchtPairMul G a e := Subtype.ext (Prod.ext (hτ_eq e.val.1) (hτ_eq e.val.2))
      cases b
      · exact (hmid e).1.trans (congrArg _ heq)
      · exact (hmid e).2.1.trans (congrArg _ heq)
    refine ⟨a, RelIso.ext fun v ↦ ?_⟩
    rw [fruchtLeftMulHom_apply]
    cases v with
    | orig g => rw [fruchtLeftMul, hτ g, hτ_eq g]
    | leaf g => rw [fruchtLeftMul, hleaf g, hτ_eq g]
    | mid b e => rw [hmid_a b e, fruchtLeftMul]
    | tail b e j =>
      have horig_b : φ (.orig (if b then e.val.2 else e.val.1)) =
          .orig (if b then (fruchtPairMul G a e).val.2 else (fruchtPairMul G a e).val.1) := by
        cases b <;> simp [hτ, hτ_eq, fruchtPairMul]
      have ht0 := frucht_tail_zero_map G φ b b e (fruchtPairMul G a e)
        (hmid_a b e) horig_b (hmid_a (!b) e)
      obtain ⟨_, hjeq⟩ :=
        frucht_tail_step_map G φ b b e (fruchtPairMul G a e) (hmid_a b e) ht0 j.val j.isLt
      rw [hjeq, fruchtLeftMul]; exact tail_ext G rfl rfl rfl

/-- For every nontrivial finite group `G` and shift `N : ℕ`, the automorphism group of
`fruchtGadget G N` is multiplicatively isomorphic to `G`. -/
noncomputable def fruchtGadgetAutEquiv [Nontrivial G] (N : ℕ) :
    (fruchtGadget G N).Aut ≃* G :=
  (MulEquiv.ofBijective (fruchtLeftMulHom G N) (fruchtLeftMulHom_bijective G N)).symm

end FruchtGadget

/-! ### 4. Frucht's Theorem for Finite Connected Simple Graphs and Digraphs -/

/-- Conjugating graph automorphisms along a graph isomorphism `e : Γ₁ ≃g Γ₂` defines a
multiplicative group isomorphism `Γ₁.Aut ≃* Γ₂.Aut`. -/
def Iso.autMulEquiv {V W : Type*} {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W}
    (e : Γ₁ ≃g Γ₂) : Γ₁.Aut ≃* Γ₂.Aut where
  toFun φ := (e.symm.trans φ).trans e
  invFun ψ := (e.trans ψ).trans e.symm
  left_inv _ := RelIso.ext fun _ ↦ by simp
  right_inv _ := RelIso.ext fun _ ↦ by simp
  map_mul' _ _ := RelIso.ext fun _ ↦ by simp [RelIso.mul_apply]

@[simp, grind =]
theorem Iso.autMulEquiv_apply {V W : Type*} {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W}
    (e : Γ₁ ≃g Γ₂) (φ : Γ₁.Aut) (w : W) :
    e.autMulEquiv φ w = e (φ (e.symm w)) := rfl

@[simp, grind =]
theorem Iso.autMulEquiv_symm_apply {V W : Type*} {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W}
    (e : Γ₁ ≃g Γ₂) (ψ : Γ₂.Aut) (v : V) :
    e.autMulEquiv.symm ψ v = e.symm (ψ (e v)) := rfl

/-- **Frucht's theorem (1939) with arbitrarily large vertex count**: every finite group `G` is
isomorphic to the automorphism group of a finite connected simple graph on `Fin m` with
`N ≤ m` and `m ≠ 0`. -/
theorem exists_connected_autEquiv_card_ge (G : Type*) [Group G] [Finite G] (N : ℕ) :
    ∃ (m : ℕ) (_ : N ≤ m) (_ : NeZero m) (Γ : SimpleGraph (Fin m)),
      Γ.Connected ∧ Nonempty (Γ.Aut ≃* G) := by
  by_cases hG : Nontrivial G
  · let m := Fintype.card (FruchtGadgetVert G N)
    let e : FruchtGadgetVert G N ≃ Fin m := Fintype.equivFin (FruchtGadgetVert G N)
    let iso : fruchtGadget G N ≃g (fruchtGadget G N).map e.toEmbedding :=
      Iso.map e (fruchtGadget G N)
    refine ⟨m, card_fruchtGadgetVert_ge G N, ⟨Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨.orig 1⟩)⟩,
      _, iso.connected_iff.mp (connected_fruchtGadget G N),
      ⟨iso.autMulEquiv.symm.trans (fruchtGadgetAutEquiv G N)⟩⟩
  · have : Subsingleton G := not_nontrivial_iff_subsingleton.mp hG
    have : Subsingleton (asymPathGraph N).Aut := subsingleton_aut_asymPathGraph N
    refine ⟨N + 7, by omega, ⟨by omega⟩, asymPathGraph N, connected_asymPathGraph N,
      ⟨⟨⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩,
        fun _ _ ↦ Subsingleton.elim _ _⟩⟩⟩

/-- **Frucht's theorem (1939)**: every finite group `G` is isomorphic to the automorphism group of a
finite connected simple graph on `Fin m` (`m ≠ 0`). -/
theorem exists_connected_autEquiv (G : Type*) [Group G] [Finite G] :
    ∃ (m : ℕ) (_ : NeZero m) (Γ : SimpleGraph (Fin m)),
      Γ.Connected ∧ Nonempty (Γ.Aut ≃* G) := by
  obtain ⟨m, _, hm, Γ, hconn, hAut⟩ := exists_connected_autEquiv_card_ge G 0
  exact ⟨m, hm, Γ, hconn, hAut⟩

/-- Concrete witness of Frucht's theorem for `Multiplicative (ZMod 2)`. -/
theorem exists_connected_autEquiv_zmod_two (N : ℕ) :
    ∃ (m : ℕ) (_ : N ≤ m) (_ : NeZero m) (Γ : SimpleGraph (Fin m)),
      Γ.Connected ∧ Nonempty (Γ.Aut ≃* Multiplicative (ZMod 2)) :=
  exists_connected_autEquiv_card_ge (Multiplicative (ZMod 2)) N

/-- Concrete witness of Frucht's theorem for `S₃ = Equiv.Perm (Fin 3)`. -/
theorem exists_connected_autEquiv_perm_fin_three (N : ℕ) :
    ∃ (m : ℕ) (_ : N ≤ m) (_ : NeZero m) (Γ : SimpleGraph (Fin m)),
      Γ.Connected ∧ Nonempty (Γ.Aut ≃* Equiv.Perm (Fin 3)) :=
  exists_connected_autEquiv_card_ge (Equiv.Perm (Fin 3)) N

end SimpleGraph

namespace Digraph

/-- **Frucht's theorem for strongly connected loopless digraphs with arbitrarily large vertex
count**: every finite group `G` is isomorphic to the digraph automorphism group of a finite
loopless strongly connected digraph on `Fin m` with `N ≤ m` and `m ≠ 0`. -/
theorem exists_isStronglyConnected_isLoopless_autEquiv_card_ge (G : Type*) [Group G] [Finite G]
    (N : ℕ) :
    ∃ (m : ℕ) (_ : N ≤ m) (_ : NeZero m) (D : Digraph (Fin m)),
      D.IsLoopless ∧ D.IsStronglyConnected ∧ Nonempty ((D.Iso D) ≃* G) := by
  obtain ⟨m, hNm, hm, Γ, hconn, ⟨e⟩⟩ := SimpleGraph.exists_connected_autEquiv_card_ge G N
  exact ⟨m, hNm, hm, Γ.toDigraph, Γ.isLoopless_toDigraph, hconn.isStronglyConnected_toDigraph,
    ⟨Γ.toDigraphAutEquiv.trans e⟩⟩

/-- **Frucht's theorem for strongly connected loopless digraphs**: every finite group `G` is
isomorphic to the digraph automorphism group of a finite loopless strongly connected digraph on
`Fin m` (`m ≠ 0`). -/
theorem exists_isStronglyConnected_isLoopless_autEquiv (G : Type*) [Group G] [Finite G] :
    ∃ (m : ℕ) (_ : NeZero m) (D : Digraph (Fin m)),
      D.IsLoopless ∧ D.IsStronglyConnected ∧ Nonempty ((D.Iso D) ≃* G) := by
  obtain ⟨m, _, hm, D, hloop, hsc, hAut⟩ :=
    exists_isStronglyConnected_isLoopless_autEquiv_card_ge G 0
  exact ⟨m, hm, D, hloop, hsc, hAut⟩

/-- Concrete witness of Frucht's theorem for strongly connected loopless digraphs realizing
`S₃ = Equiv.Perm (Fin 3)`. -/
theorem exists_isStronglyConnected_isLoopless_autEquiv_perm_fin_three (N : ℕ) :
    ∃ (m : ℕ) (_ : N ≤ m) (_ : NeZero m) (D : Digraph (Fin m)),
      D.IsLoopless ∧ D.IsStronglyConnected ∧ Nonempty ((D.Iso D) ≃* Equiv.Perm (Fin 3)) :=
  exists_isStronglyConnected_isLoopless_autEquiv_card_ge (Equiv.Perm (Fin 3)) N

end Digraph
