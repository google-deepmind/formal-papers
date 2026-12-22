module

public import PaperLib.Combinatorics.ExtremalGraphTheory.ConnectedSetExtremal.VertexGluing
public import PaperLib.Combinatorics.SimpleGraph.ConnectedVertexSet.Basic
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.Combinatorics.ExtremalGraphTheory.ConnectedSetExtremal.TwoConnected
import PaperLib.Combinatorics.SimpleGraph.ConnectedVertexSet.Rooted
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Unicyclic Graph Connected Set Minimization

Exact connected vertex set enumeration of tadpole graphs `tadpoleGraph m`, classification of
pendant-free unicyclic graphs as cycles, the linear rooted lower bound `N(G, v) ≥ |V| + 1` for
finite unicyclic graphs, and Dossou-Olory's global unicyclic minimization theorem: every finite
unicyclic simple graph `G` on `n` vertices satisfies `(n - 1) * (n + 4) / 2 ≤ G.connectedSetCount`,
with equality if and only if `G` is isomorphic to `tadpoleGraph n`.

## Main declarations

- **Tadpole graphs (`tadpoleGraph m`)**:
  `PaperLib.SimpleGraph.TadpoleVertex`, `PaperLib.SimpleGraph.tadpoleGraph`,
  `PaperLib.SimpleGraph.tadpoleGraph_def`, `PaperLib.SimpleGraph.tadpoleGraphRoot`,
  `PaperLib.SimpleGraph.tadpoleGraphRoot_def`, `PaperLib.SimpleGraph.tadpoleGraphThreeIso`,
  `PaperLib.SimpleGraph.tadpoleGraphThreeIso_root`, `PaperLib.SimpleGraph.glueAtAssocIso`,
  `PaperLib.SimpleGraph.pathGraphSuccIsoGlueAt`, `PaperLib.SimpleGraph.pathGraphIsoOfEq`,
  `PaperLib.SimpleGraph.tadpoleGraphSuccIso`, `PaperLib.SimpleGraph.tadpoleGraphSuccIso_root`,
  `PaperLib.SimpleGraph.card_vertex_tadpoleGraph`,
  `PaperLib.SimpleGraph.isUnicyclic_tadpoleGraph`,
  `PaperLib.SimpleGraph.rootedConnectedSetCount_tadpoleGraph_root`,
  `PaperLib.SimpleGraph.connectedSetCount_tadpoleGraph`.
- **Pendant-free classification and rooted lower bound**:
  `PaperLib.SimpleGraph.IsUnicyclic.three_le_card`,
  `PaperLib.SimpleGraph.IsUnicyclic.nonempty_cycleGraph_iso_of_forall_not_isPendant`,
  `PaperLib.SimpleGraph.IsUnicyclic.card_add_one_le_rootedConnectedSetCount`.
- **Global unicyclic minimization**:
  `PaperLib.SimpleGraph.IsUnicyclic.connectedSetCount_ge_tadpoleGraph`,
  `PaperLib.SimpleGraph.IsUnicyclic.connectedSetCount_eq_tadpoleGraph_iff`.
- **Concrete `4`-vertex witness**:
  `PaperLib.SimpleGraph.connectedSetCount_tadpoleGraph_four`,
  `PaperLib.SimpleGraph.rootedConnectedSetCount_tadpoleGraph_four_root`,
  `PaperLib.SimpleGraph.isUnicyclic_tadpoleGraph_four`,
  `PaperLib.SimpleGraph.connectedSetCount_tadpoleGraph_four_lt_cycleGraph_four`.

## References

- B. Bollobás, *Modern Graph Theory*, GTM 184, Springer (1998), doi:10.1007/978-1-4612-0619-4.
- R. Diestel, *Graph Theory*, GTM 173, Springer (2025), doi:10.1007/978-3-662-70107-2.
- L. A. Székely, H. Wang, *Adv. Appl. Math.* (2004), doi:10.1016/j.aam.2004.07.002.
- W. Yan, Y.-N. Yeh, *Theor. Comput. Sci.* (2006), doi:10.1016/j.tcs.2006.09.002.
* Audace A. V. Dossou-Olory, *Bicyclic graphs with the smallest and largest numbers of connected
  sets*, arXiv:2603.26812 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Tadpole Graphs and Exact Connected Set Counts -/

section TadpoleGraphs

/-- Vertex type of the `(3, m - 3)`-tadpole graph `tadpoleGraph m`, obtained by gluing
`cycleGraph 3` at `0` with `pathGraph ((m - 3) + 1)` at its initial vertex `0`. -/
abbrev TadpoleVertex (m : ℕ) : Type :=
  GluingVertex (pointGluingIso (cycleGraph 3) (pathGraph ((m - 3) + 1)) 0 0)

/-- The `(3, m - 3)`-tadpole graph on `m` vertices (`m ≥ 3`), obtained by gluing `cycleGraph 3` at
`0` with `pathGraph (m - 2)` at its initial endpoint `0`. -/
@[expose] def tadpoleGraph (m : ℕ) : SimpleGraph (TadpoleVertex m) :=
  glueAt (cycleGraph 3) (pathGraph ((m - 3) + 1)) 0 0

/-- Definitional characterization of `PaperLib.SimpleGraph.tadpoleGraph`. -/
theorem tadpoleGraph_def (m : ℕ) :
    tadpoleGraph m = glueAt (cycleGraph 3) (pathGraph ((m - 3) + 1)) 0 0 := rfl

/-- Decidable adjacency instance for `tadpoleGraph m`. -/
instance instDecidableRelTadpoleGraph (m : ℕ) : DecidableRel (tadpoleGraph m).Adj :=
  instDecidableRelGlueAt (cycleGraph 3) (pathGraph ((m - 3) + 1)) 0 0

/-- The distinguished root vertex of `tadpoleGraph m` at the far endpoint `m - 3` of the attached
path (which coincides with the glued vertex `0` of `cycleGraph 3` when `m = 3`). -/
@[expose] def tadpoleGraphRoot (m : ℕ) : TadpoleVertex m :=
  gluingInr (pointGluingIso (cycleGraph 3) (pathGraph ((m - 3) + 1)) 0 0) (Fin.last (m - 3))

/-- Definitional characterization of `PaperLib.SimpleGraph.tadpoleGraphRoot`. -/
theorem tadpoleGraphRoot_def (m : ℕ) :
    tadpoleGraphRoot m =
      gluingInr (pointGluingIso (cycleGraph 3) (pathGraph ((m - 3) + 1)) 0 0)
        (Fin.last (m - 3)) := rfl

/-- Canonical graph isomorphism `tadpoleGraph 3 ≃g cycleGraph 3`. -/
@[expose] def tadpoleGraphThreeIso : tadpoleGraph 3 ≃g cycleGraph 3 where
  toFun := Quotient.lift (Sum.elim id (fun _ ↦ 0)) (glueAt_lift_sound rfl)
  invFun := gluingInl _
  left_inv x := by
    let φ := pointGluingIso (cycleGraph 3) (pathGraph 1) 0 0
    rcases gluingVertex_eq_inl_or_inr φ (show GluingVertex φ from x) with ⟨a, ha⟩ | ⟨b, hb⟩
    · rw [← ha]; rfl
    · fin_cases b
      rw [← hb]
      change gluingInl _ 0 = gluingInr _ 0
      rw [← glueAtRoot_eq_inl, glueAtRoot_eq_inr]
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    let φ := pointGluingIso (cycleGraph 3) (pathGraph 1) 0 0
    rcases gluingVertex_eq_inl_or_inr φ (show GluingVertex φ from x) with ⟨a, ha⟩ | ⟨b, hb⟩ <;>
      rcases gluingVertex_eq_inl_or_inr φ (show GluingVertex φ from y) with ⟨c, hc⟩ | ⟨d, hd⟩
    · rw [← ha, ← hc]
      exact (glueAt_adj_inl_inl (cycleGraph 3) (pathGraph 1) 0 0 a c).symm
    · fin_cases d
      rw [← ha, ← hd]
      change (cycleGraph 3).Adj a 0 ↔
        (glueAt (cycleGraph 3) (pathGraph 1) 0 0).Adj (gluingInl φ a) (gluingInr φ 0)
      rw [← glueAtRoot_eq_inr, glueAtRoot_eq_inl, glueAt_adj_inl_inl]
    · fin_cases b
      rw [← hb, ← hc]
      change (cycleGraph 3).Adj 0 c ↔
        (glueAt (cycleGraph 3) (pathGraph 1) 0 0).Adj (gluingInr φ 0) (gluingInl φ c)
      rw [← glueAtRoot_eq_inr, glueAtRoot_eq_inl, glueAt_adj_inl_inl]
    · fin_cases b; fin_cases d
      rw [← hb, ← hd]
      change (cycleGraph 3).Adj 0 0 ↔
        (glueAt (cycleGraph 3) (pathGraph 1) 0 0).Adj (gluingInr φ 0) (gluingInr φ 0)
      rw [glueAt_adj_inr_inr]
      simp

/-- `tadpoleGraphThreeIso` sends `tadpoleGraphRoot 3` to `0` in `cycleGraph 3`. -/
@[simp, grind =]
theorem tadpoleGraphThreeIso_root : tadpoleGraphThreeIso (tadpoleGraphRoot 3) = 0 := rfl

private lemma gluingInl_eq_gluingInr_pt_iff {V₁ V₂ : Type*} (A : SimpleGraph V₁)
    (B : SimpleGraph V₂) (u₁ : V₁) (u₂ : V₂) (a : V₁) (b : V₂) :
    gluingInl (pointGluingIso A B u₁ u₂) a = gluingInr (pointGluingIso A B u₁ u₂) b ↔
      a = u₁ ∧ b = u₂ := by
  rw [gluingInl_eq_gluingInr_iff]
  exact ⟨fun ⟨ha, hb, _⟩ ↦ ⟨ha, hb⟩, fun ⟨ha, hb⟩ ↦ by subst ha; subst hb; exact ⟨rfl, rfl, rfl⟩⟩

/-- Associativity isomorphism for iterated single-vertex gluing. -/
@[expose] def glueAtAssocIso {V₁ V₂ V₃ : Type*} (A : SimpleGraph V₁) (B : SimpleGraph V₂)
    (C : SimpleGraph V₃) (u₁ : V₁) (u₂ v₂ : V₂) (u₃ : V₃) :
    glueAt A (glueAt B C v₂ u₃) u₁ (gluingInl (pointGluingIso B C v₂ u₃) u₂) ≃g
      glueAt (glueAt A B u₁ u₂) C (gluingInr (pointGluingIso A B u₁ u₂) v₂) u₃ :=
  let φBC := pointGluingIso B C v₂ u₃
  let φAB := pointGluingIso A B u₁ u₂
  let φL := pointGluingIso A (glueAt B C v₂ u₃) u₁ (gluingInl φBC u₂)
  let φR := pointGluingIso (glueAt A B u₁ u₂) C (gluingInr φAB v₂) u₃
  let toR : GluingVertex φBC → GluingVertex φR :=
    Quotient.lift
      (Sum.elim (fun b ↦ gluingInl φR (gluingInr φAB b)) (fun c ↦ gluingInr φR c))
      (glueAt_lift_sound (by
        change gluingInl φR (gluingInr φAB v₂) = gluingInr φR u₃
        rw [← glueAtRoot_eq_inl, glueAtRoot_eq_inr]))
  let toF : GluingVertex φL → GluingVertex φR :=
    Quotient.lift (Sum.elim (fun a ↦ gluingInl φR (gluingInl φAB a)) toR)
      (glueAt_lift_sound (by
        change gluingInl φR (gluingInl φAB u₁) = gluingInl φR (gluingInr φAB u₂)
        rw [← glueAtRoot_eq_inl, glueAtRoot_eq_inr]))
  let invL : GluingVertex φAB → GluingVertex φL :=
    Quotient.lift
      (Sum.elim (fun a ↦ gluingInl φL a) (fun b ↦ gluingInr φL (gluingInl φBC b)))
      (glueAt_lift_sound (by
        change gluingInl φL u₁ = gluingInr φL (gluingInl φBC u₂)
        rw [← glueAtRoot_eq_inl, glueAtRoot_eq_inr]))
  let invF : GluingVertex φR → GluingVertex φL :=
    Quotient.lift (Sum.elim invL (fun c ↦ gluingInr φL (gluingInr φBC c)))
      (glueAt_lift_sound (by
        change gluingInr φL (gluingInl φBC v₂) = gluingInr φL (gluingInr φBC u₃)
        congr 1
        rw [← glueAtRoot_eq_inl, glueAtRoot_eq_inr]))
  { toFun := toF
    invFun := invF
    left_inv := fun x ↦ by
      rcases gluingVertex_eq_inl_or_inr φL x with ⟨a, rfl⟩ | ⟨y, rfl⟩
      · rfl
      · rcases gluingVertex_eq_inl_or_inr φBC y with ⟨b, rfl⟩ | ⟨c, rfl⟩ <;> rfl
    right_inv := fun z ↦ by
      rcases gluingVertex_eq_inl_or_inr φR z with ⟨w, rfl⟩ | ⟨c, rfl⟩
      · rcases gluingVertex_eq_inl_or_inr φAB w with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;> rfl
      · rfl
    map_rel_iff' := fun {x y} ↦ by
      change (glueAt (glueAt A B u₁ u₂) C (gluingInr φAB v₂) u₃).Adj (toF x) (toF y) ↔
        (glueAt A (glueAt B C v₂ u₃) u₁ (gluingInl φBC u₂)).Adj x y
      have htoF_inl : ∀ a, toF (gluingInl φL a) = gluingInl φR (gluingInl φAB a) := fun _ ↦ rfl
      have htoF_inr_inl : ∀ b, toF (gluingInr φL (gluingInl φBC b)) =
          gluingInl φR (gluingInr φAB b) := fun _ ↦ rfl
      have htoF_inr_inr : ∀ c, toF (gluingInr φL (gluingInr φBC c)) = gluingInr φR c := fun _ ↦ rfl
      have hadj_a_y : ∀ (a : V₁) (y : GluingVertex φBC),
          (glueAt (glueAt A B u₁ u₂) C (gluingInr φAB v₂) u₃).Adj
            (toF (gluingInl φL a)) (toF (gluingInr φL y)) ↔
          (glueAt A (glueAt B C v₂ u₃) u₁ (gluingInl φBC u₂)).Adj
            (gluingInl φL a) (gluingInr φL y) := by
        intro a y
        rcases gluingVertex_eq_inl_or_inr φBC y with ⟨b, rfl⟩ | ⟨c, rfl⟩
        · rw [htoF_inl, htoF_inr_inl, glueAt_adj_inl_inl, glueAt_adj_inl_inr,
            glueAt_adj_inl_inr, glueAt_adj_inl_inl, gluingInl_inj]
        · rw [htoF_inl, htoF_inr_inr, glueAt_adj_inl_inr, glueAt_adj_inl_inr,
            glueAt_adj_inl_inr, glueAt_adj_inl_inr, gluingInl_eq_gluingInr_pt_iff,
            eq_comm (a := gluingInr φBC c), gluingInl_eq_gluingInr_pt_iff]
          simp only [eq_comm (a := v₂)]
          tauto
      rcases gluingVertex_eq_inl_or_inr φL x with ⟨a, rfl⟩ | ⟨y₁, rfl⟩
      · rcases gluingVertex_eq_inl_or_inr φL y with ⟨a', rfl⟩ | ⟨y₂, rfl⟩
        · rw [htoF_inl, htoF_inl, glueAt_adj_inl_inl, glueAt_adj_inl_inl, glueAt_adj_inl_inl]
        · exact hadj_a_y a y₂
      · rcases gluingVertex_eq_inl_or_inr φL y with ⟨a', rfl⟩ | ⟨y₂, rfl⟩
        · rw [adj_comm, hadj_a_y a' y₁, adj_comm]
        · rcases gluingVertex_eq_inl_or_inr φBC y₁ with ⟨b₁, rfl⟩ | ⟨c₁, rfl⟩ <;>
            rcases gluingVertex_eq_inl_or_inr φBC y₂ with ⟨b₂, rfl⟩ | ⟨c₂, rfl⟩
          · rw [htoF_inr_inl, htoF_inr_inl, glueAt_adj_inr_inr, glueAt_adj_inl_inl,
              glueAt_adj_inr_inr, glueAt_adj_inl_inl]
          · rw [htoF_inr_inl, htoF_inr_inr, glueAt_adj_inl_inr, glueAt_adj_inr_inr,
              glueAt_adj_inr_inr, gluingInr_inj, glueAt_adj_inl_inr]
          · rw [htoF_inr_inr, htoF_inr_inl, glueAt_adj_inr_inl, glueAt_adj_inr_inr,
              glueAt_adj_inr_inr, gluingInr_inj, glueAt_adj_inr_inl]
          · rw [htoF_inr_inr, htoF_inr_inr, glueAt_adj_inr_inr, glueAt_adj_inr_inr,
              glueAt_adj_inr_inr] }

/-- Extending `pathGraph (k + 1)` by one vertex is isomorphic to gluing `K_2` at `Fin.last k`. -/
@[expose] def pathGraphSuccIsoGlueAt (k : ℕ) :
    pathGraph ((k + 1) + 1) ≃g
      glueAt (pathGraph (k + 1)) (⊤ : SimpleGraph (Fin 2)) (Fin.last k) 0 :=
  let ψ := pointGluingIso (pathGraph (k + 1)) (⊤ : SimpleGraph (Fin 2)) (Fin.last k) 0
  let toF : Fin ((k + 1) + 1) → GluingVertex ψ := fun b ↦
    if hb : b.val < k + 1 then gluingInl ψ ⟨b.val, hb⟩ else gluingInr ψ 1
  let invF : GluingVertex ψ → Fin ((k + 1) + 1) :=
    Quotient.lift
      (Sum.elim (fun a : Fin (k + 1) ↦ ⟨a.val, by omega⟩)
        (fun j : Fin 2 ↦ if j = 0 then ⟨k, by omega⟩ else Fin.last (k + 1)))
      (glueAt_lift_sound rfl)
  { toFun := toF
    invFun := invF
    left_inv := fun b ↦ by
      dsimp only [toF]
      split_ifs with hb
      · rfl
      · have h1 : invF (gluingInr ψ 1) = Fin.last (k + 1) := rfl
        rw [h1]; ext; dsimp [Fin.last]; omega
    right_inv := fun y ↦ by
      change toF (invF y) = y
      have hinv_inl : ∀ a : Fin (k + 1), invF (gluingInl ψ a) = ⟨a.val, by omega⟩ := fun _ ↦ rfl
      have hinv_inr : ∀ j : Fin 2,
          invF (gluingInr ψ j) = if j = 0 then ⟨k, by omega⟩ else Fin.last (k + 1) := fun _ ↦ rfl
      rcases gluingVertex_eq_inl_or_inr ψ y with ⟨a, rfl⟩ | ⟨j, rfl⟩
      · rw [hinv_inl]
        dsimp only [toF]
        split_ifs with hb
        · rfl
        · exact absurd a.isLt hb
      · rw [hinv_inr]
        split_ifs with hj
        · subst hj
          dsimp only [toF]
          split_ifs with hb
          · change gluingInl ψ (Fin.last k) = gluingInr ψ 0
            rw [← glueAtRoot_eq_inl, glueAtRoot_eq_inr]
          · exact absurd (Nat.lt_succ_self k) hb
        · have hj1 : j = 1 := by fin_cases j <;> simp_all
          subst hj1
          dsimp only [toF]
          split_ifs with hb
          · dsimp [Fin.last] at hb; omega
          · rfl
    map_rel_iff' := fun {a b} ↦ by
      change (glueAt (pathGraph (k + 1)) ⊤ (Fin.last k) 0).Adj (toF a) (toF b) ↔
        (pathGraph (k + 1 + 1)).Adj a b
      dsimp only [toF]
      split_ifs with ha hb hb
      · rw [glueAt_adj_inl_inl]
        simp [pathGraph_adj]
      · rw [glueAt_adj_inl_inr]
        have hbval : b.val = k + 1 := by omega
        simp [pathGraph_adj, Fin.ext_iff, Fin.last, hbval]; omega
      · rw [glueAt_adj_inr_inl]
        have haval : a.val = k + 1 := by omega
        simp [pathGraph_adj, Fin.ext_iff, Fin.last, haval]; omega
      · rw [glueAt_adj_inr_inr]
        have haval : a.val = k + 1 := by omega
        have hbval : b.val = k + 1 := by omega
        simp [pathGraph_adj, haval, hbval] }

/-- Transport `pathGraph` along an equality of vertex counts. -/
@[expose] def pathGraphIsoOfEq {a b : ℕ} (h : a = b) : pathGraph a ≃g pathGraph b := by
  subst h; exact RelIso.refl _

private lemma pathGraphIsoOfEq_zero {a b : ℕ} [NeZero a] [NeZero b] (h : a = b) :
    pathGraphIsoOfEq h 0 = 0 := by
  subst h; rfl

private lemma pathGraphIsoOfEq_last {a b : ℕ} (h : a + 1 = b + 1) :
    pathGraphIsoOfEq h (Fin.last a) = Fin.last b := by
  have hab : a = b := Nat.succ.inj h
  subst hab; rfl

/-- For `3 ≤ m`, `tadpoleGraph (m + 1)` is isomorphic to attaching a pendant leaf `1` of `K_2`
at the distinguished root `tadpoleGraphRoot m` of `tadpoleGraph m`. -/
@[expose] def tadpoleGraphSuccIso {m : ℕ} (hm : 3 ≤ m) :
    tadpoleGraph (m + 1) ≃g
      glueAt (tadpoleGraph m) (⊤ : SimpleGraph (Fin 2)) (tadpoleGraphRoot m) 0 :=
  let ePath : pathGraph ((m + 1 - 3) + 1) ≃g
      glueAt (pathGraph ((m - 3) + 1)) (⊤ : SimpleGraph (Fin 2)) (Fin.last (m - 3)) 0 :=
    (pathGraphIsoOfEq (by omega)).trans (pathGraphSuccIsoGlueAt (m - 3))
  have he0 : ePath 0 = gluingInl _ 0 := by
    change pathGraphSuccIsoGlueAt (m - 3) (pathGraphIsoOfEq (by omega) 0) = gluingInl _ 0
    rw [pathGraphIsoOfEq_zero]
    dsimp only [pathGraphSuccIsoGlueAt, RelIso.coe_fn_mk, Equiv.coe_fn_mk]
    split_ifs with h0
    · rfl
    · exact absurd (Nat.zero_lt_succ _) h0
  (glueAtCongr (RelIso.refl (cycleGraph 3).Adj) ePath rfl he0).trans
    (glueAtAssocIso (cycleGraph 3) (pathGraph ((m - 3) + 1)) (⊤ : SimpleGraph (Fin 2))
      0 0 (Fin.last (m - 3)) 0)

/-- `tadpoleGraphSuccIso hm` maps `tadpoleGraphRoot (m + 1)` to the non-root leaf `1` of `K_2`. -/
@[simp, grind =]
theorem tadpoleGraphSuccIso_root {m : ℕ} (hm : 3 ≤ m) :
    tadpoleGraphSuccIso hm (tadpoleGraphRoot (m + 1)) =
      gluingInr (pointGluingIso (tadpoleGraph m) (⊤ : SimpleGraph (Fin 2))
        (tadpoleGraphRoot m) 0) 1 := by
  have heq : (m + 1 - 3) + 1 = (m - 3) + 1 + 1 := by omega
  change glueAtAssocIso (cycleGraph 3) (pathGraph ((m - 3) + 1)) (⊤ : SimpleGraph (Fin 2))
      0 0 (Fin.last (m - 3)) 0
      (gluingInr _ (pathGraphSuccIsoGlueAt (m - 3)
        (pathGraphIsoOfEq heq (Fin.last (m + 1 - 3))))) = _
  rw [pathGraphIsoOfEq_last heq]
  have hstep : pathGraphSuccIsoGlueAt (m - 3) (Fin.last ((m - 3) + 1)) =
      gluingInr (pointGluingIso (pathGraph ((m - 3) + 1)) (⊤ : SimpleGraph (Fin 2))
        (Fin.last (m - 3)) 0) 1 := by
    dsimp only [pathGraphSuccIsoGlueAt, RelIso.coe_fn_mk, Equiv.coe_fn_mk, Fin.last]
    split_ifs with hlt
    · omega
    · rfl
  rw [hstep]
  rfl

/-- For `3 ≤ m`, `tadpoleGraph m` has `m` vertices. -/
theorem card_vertex_tadpoleGraph {m : ℕ} (hm : 3 ≤ m) :
    Fintype.card (TadpoleVertex m) = m := by
  have h := card_vertex_glueAt (cycleGraph 3) (pathGraph ((m - 3) + 1)) 0 0
  rw [Fintype.card_fin, Fintype.card_fin] at h
  change Fintype.card (GluingVertex (pointGluingIso (cycleGraph 3)
    (pathGraph ((m - 3) + 1)) 0 0)) = m
  omega

/-- For `3 ≤ m`, `tadpoleGraph m` is a unicyclic graph. -/
theorem isUnicyclic_tadpoleGraph {m : ℕ} (hm : 3 ≤ m) :
    (tadpoleGraph m).IsUnicyclic := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  induction k with
  | zero =>
      exact (tadpoleGraphThreeIso.isUnicyclic_iff).mpr cycleGraph_three_isUnicyclic
  | succ k ih =>
      have hk3 : 3 ≤ k + 3 := by omega
      have hplus : k + 1 + 3 = k + 3 + 1 := by omega
      rw [hplus]
      have htree : (⊤ : SimpleGraph (Fin 2)).IsTree := by
        rw [isTree_iff_connected_and_card]
        refine ⟨connected_top, ?_⟩
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card]
        decide
      have hglue := isUnicyclic_glueAt_of_isUnicyclic_of_isTree (tadpoleGraph (k + 3))
        (⊤ : SimpleGraph (Fin 2)) (tadpoleGraphRoot (k + 3)) 0 (ih hk3) htree
      exact ((tadpoleGraphSuccIso hk3).isUnicyclic_iff).mpr hglue

private lemma pairConnectedSetCount_top_two :
    pairConnectedSetCount (⊤ : SimpleGraph (Fin 2)) 1 0 = 1 := by
  classical
  have h : @Finset.filter (Finset (Fin 2)) (fun U ↦ (1 : Fin 2) ∈ U ∧ (0 : Fin 2) ∈ U)
      (Classical.decPred _) (connectedSets (⊤ : SimpleGraph (Fin 2))) = {Finset.univ} := by
    ext U
    simp only [Finset.mem_filter, mem_connectedSets_top_iff, Finset.mem_singleton]
    exact ⟨fun ⟨_, h1, h0⟩ ↦ Finset.eq_univ_iff_forall.mpr fun j ↦ by fin_cases j <;> assumption,
      fun hU ↦ hU ▸ ⟨⟨0, Finset.mem_univ _⟩, Finset.mem_univ _, Finset.mem_univ _⟩⟩
  rw [pairConnectedSetCount_def, h, Finset.card_singleton]

/-- At its distinguished root `tadpoleGraphRoot m`, `tadpoleGraph m` (`3 ≤ m`) has `m + 1`
rooted connected vertex sets. -/
@[simp]
theorem rootedConnectedSetCount_tadpoleGraph_root {m : ℕ} (hm : 3 ≤ m) :
    rootedConnectedSetCount (tadpoleGraph m) (tadpoleGraphRoot m) = m + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  induction k with
  | zero =>
      have he := Iso.rootedConnectedSetCount_eq tadpoleGraphThreeIso (tadpoleGraphRoot 3)
      rw [tadpoleGraphThreeIso_root, rootedConnectedSetCount_cycleGraph 3 (by omega) 0] at he
      norm_num at he
      exact he
  | succ k ih =>
      have hk3 : 3 ≤ k + 3 := by omega
      have hplus : k + 1 + 3 = k + 3 + 1 := by omega
      rw [hplus]
      have he :=
        Iso.rootedConnectedSetCount_eq (tadpoleGraphSuccIso hk3) (tadpoleGraphRoot (k + 3 + 1))
      rw [tadpoleGraphSuccIso_root hk3,
        rootedConnectedSetCount_glueAt_inr_ne (tadpoleGraph (k + 3)) (⊤ : SimpleGraph (Fin 2))
          (tadpoleGraphRoot (k + 3)) (by decide : (1 : Fin 2) ≠ 0)] at he
      have hK2r : rootedConnectedSetCount (⊤ : SimpleGraph (Fin 2)) 1 = 2 := by simp
      rw [he, hK2r, pairConnectedSetCount_top_two, ih hk3]
      omega

private lemma even_mul_tadpole_poly (m : ℕ) : Even ((m - 1) * (m + 4)) := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine ⟨(2 * k - 1) * (k + 2), ?_⟩
    have h1 : k + k + 4 = 2 * (k + 2) := by ring
    have h2 : k + k - 1 = 2 * k - 1 := by omega
    rw [h1, h2]; ring
  · refine ⟨k * (2 * k + 5), ?_⟩
    have h1 : 2 * k + 1 - 1 = 2 * k := by omega
    rw [h1]; ring

/-- For `3 ≤ m`, `tadpoleGraph m` has `(m - 1) * (m + 4) / 2` connected vertex sets. -/
theorem connectedSetCount_tadpoleGraph {m : ℕ} (hm : 3 ≤ m) :
    connectedSetCount (tadpoleGraph m) = (m - 1) * (m + 4) / 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  induction k with
  | zero =>
      rw [Iso.connectedSetCount_eq tadpoleGraphThreeIso, connectedSetCount_cycleGraph 3 (by omega)]
      norm_num
  | succ k ih =>
      have hk3 : 3 ≤ k + 3 := by omega
      have hplus : k + 1 + 3 = k + 3 + 1 := by omega
      rw [hplus]
      have he := Iso.connectedSetCount_eq (tadpoleGraphSuccIso hk3)
      have hg := connectedSetCount_glueAt (tadpoleGraph (k + 3)) (⊤ : SimpleGraph (Fin 2))
        (tadpoleGraphRoot (k + 3)) 0
      have hK2 : connectedSetCount (⊤ : SimpleGraph (Fin 2)) = 3 := by simp
      have hK2r : rootedConnectedSetCount (⊤ : SimpleGraph (Fin 2)) 0 = 2 := by simp
      rw [← he, hK2, hK2r, ih hk3, rootedConnectedSetCount_tadpoleGraph_root hk3] at hg
      have hev1 : 2 * (((k + 3 - 1) * (k + 3 + 4)) / 2) = (k + 3 - 1) * (k + 3 + 4) :=
        Nat.two_mul_div_two_of_even (even_mul_tadpole_poly (k + 3))
      have hev2 : 2 * (((k + 3 + 1 - 1) * (k + 3 + 1 + 4)) / 2) =
          (k + 3 + 1 - 1) * (k + 3 + 1 + 4) :=
        Nat.two_mul_div_two_of_even (even_mul_tadpole_poly (k + 3 + 1))
      have hquad : (k + 3 - 1) * (k + 3 + 4) + 2 * (k + 3 + 2) =
          (k + 3 + 1 - 1) * (k + 3 + 1 + 4) := by
        have h1 : k + 3 - 1 = k + 2 := by omega
        have h2 : k + 3 + 1 - 1 = k + 3 := by omega
        rw [h1, h2]; ring
      omega

end TadpoleGraphs

/-! ### 2. Pendant-Free Unicyclic Classification and Rooted Lower Bound -/

section PendantFreeAndRootedBound

/-- Every finite unicyclic graph has at least `3` vertices. -/
theorem IsUnicyclic.three_le_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) : 3 ≤ Fintype.card V :=
  three_le_card_of_not_isAcyclic hG.not_isAcyclic

private lemma forall_degree_eq_two_of_isUnicyclic_of_forall_not_isPendant {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (hNoPend : ∀ v : V, ¬G.IsPendant v) : ∀ v : V, G.degree v = 2 := by
  have hge2 : ∀ v ∈ Finset.univ, 2 ≤ G.degree v := fun v _ ↦
    two_le_degree_of_mem_nonPendantSet hG.1 hG.not_isAcyclic (hNoPend v)
  have hsum : ∑ v ∈ Finset.univ, G.degree v = ∑ _v : V, 2 := by
    rw [G.sum_degrees_eq_twice_card_edges, hG.2]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  intro v
  by_contra hne2
  have hgt : 2 < G.degree v := Nat.lt_of_le_of_ne (hge2 v (Finset.mem_univ v)) (Ne.symm hne2)
  have hlt := Finset.sum_lt_sum hge2 ⟨v, Finset.mem_univ v, hgt⟩
  omega

private noncomputable def subgraphCoeIsoOfEq {V : Type*} {G : SimpleGraph V} {H K : G.Subgraph}
    (h : H = K) : H.coe ≃g K.coe where
  toFun x := ⟨x.val, h ▸ x.property⟩
  invFun y := ⟨y.val, h.symm ▸ y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by subst h; intro _ _; rfl

private lemma adj_toSubgraph_of_not_nil {V : Type*} {G : SimpleGraph V} {u v : V}
    {q : G.Walk u v} (hq : ¬q.Nil) : q.toSubgraph.Adj u q.snd := by
  cases q with
  | nil => simp at hq
  | cons hadj r => exact Walk.adj_toSubgraph_iff_mem_edges.mpr (by simp)

/-- Every finite unicyclic graph `G` with no pendant vertices is isomorphic to
`cycleGraph (Fintype.card V)`. -/
theorem IsUnicyclic.nonempty_cycleGraph_iso_of_forall_not_isPendant {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (hNoPend : ∀ v : V, ¬G.IsPendant v) :
    Nonempty (G ≃g cycleGraph (Fintype.card V)) := by
  classical
  have hdeg2 := forall_degree_eq_two_of_isUnicyclic_of_forall_not_isPendant hG hNoPend
  have hCyc : ¬G.IsAcyclic := hG.not_isAcyclic
  rw [isAcyclic_iff_forall_not_isCycle] at hCyc
  push Not at hCyc
  obtain ⟨u, c, hc⟩ := hCyc
  have hnbr_eq : ∀ x ∈ c.support, c.toSubgraph.neighborSet x = G.neighborSet x := by
    intro x hx
    let c' := c.rotate x hx
    have hc' : c'.IsCycle := hc.rotate hx
    have hsub2 : ({c'.snd, c'.penultimate} : Set V) ⊆ c.toSubgraph.neighborSet x := by
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      have hrot : c'.toSubgraph = c.toSubgraph := Walk.toSubgraph_rotate c hx
      rw [← hrot]
      rcases hw with rfl | rfl
      · exact adj_toSubgraph_of_not_nil hc'.not_nil
      · have hrev_not_nil : ¬c'.reverse.Nil := by simp [hc'.not_nil]
        have hadj_rev := adj_toSubgraph_of_not_nil hrev_not_nil
        rw [Walk.snd_reverse, Walk.toSubgraph_reverse] at hadj_rev
        exact hadj_rev
    have hle_sub : c.toSubgraph.neighborSet x ⊆ G.neighborSet x := fun _ hw ↦ hw.adj_sub
    have hcard_eq : (c.toSubgraph.neighborSet x).ncard = (G.neighborSet x).ncard := by
      have h1 : 2 ≤ (c.toSubgraph.neighborSet x).ncard := by
        rw [← Set.ncard_pair hc'.snd_ne_penultimate]
        exact Set.ncard_le_ncard hsub2 (Set.toFinite _)
      have h2 : (c.toSubgraph.neighborSet x).ncard ≤ (G.neighborSet x).ncard :=
        Set.ncard_le_ncard hle_sub (Set.toFinite _)
      rw [ncard_neighborSet, hdeg2 x] at h2 ⊢
      omega
    exact Set.eq_of_subset_of_ncard_le hle_sub (by omega) (Set.toFinite _)
  have hverts : ∀ y : V, y ∈ c.support := by
    intro y
    obtain ⟨p⟩ := hG.1 u y
    suffices ∀ {a b : V}, G.Walk a b → a ∈ c.support → b ∈ c.support from
      this p c.start_mem_support
    intro a b q
    induction q with
    | nil => exact id
    | @cons x z _ hxz _ ih =>
        intro hx
        have hz_nbr : z ∈ G.neighborSet x := hxz
        rw [← hnbr_eq x hx] at hz_nbr
        exact ih (c.mem_verts_toSubgraph.mp (c.toSubgraph.neighborSet_subset_verts x hz_nbr))
  have htop : c.toSubgraph = ⊤ := by
    ext a b
    · simpa [c.mem_verts_toSubgraph] using hverts a
    · rw [Subgraph.top_adj]
      refine ⟨fun h ↦ h.adj_sub, fun hab ↦ ?_⟩
      have hb : b ∈ G.neighborSet a := hab
      rw [← hnbr_eq a (hverts a)] at hb
      exact hb
  have hiso : G ≃g cycleGraph c.length :=
    (Subgraph.topIso.symm.trans (subgraphCoeIsoOfEq htop.symm)).trans
      (Walk.IsCycle.cycleGraphIsoToSubgraph hc).symm
  have hlen : c.length = Fintype.card V := by
    rw [← Fintype.card_fin c.length]
    exact (Fintype.card_congr hiso.toEquiv).symm
  exact ⟨hlen ▸ hiso⟩

private lemma isUnicyclic_induce_compl_of_isPendant {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic) {x x' : V} (hx : G.IsPendant x)
    (hxx' : G.Adj x x') : (G.induce ({x}ᶜ : Set V)).IsUnicyclic := by
  have he := isoGlueAtTopFinTwoOfIsPendant hx hxx'
  have hconn : (G.induce ({x}ᶜ : Set V)).Connected :=
    ((connected_glueAt_iff (G.induce ({x}ᶜ : Set V)) (⊤ : SimpleGraph (Fin 2))
      ⟨x', hxx'.symm.ne⟩ 0).mp (he.connected_iff.mp hG.1)).1
  have hV := card_vertex_glueAt (G.induce ({x}ᶜ : Set V)) (⊤ : SimpleGraph (Fin 2))
    ⟨x', hxx'.symm.ne⟩ 0
  rw [← Fintype.card_congr he.toEquiv, Fintype.card_fin] at hV
  have hE := card_edgeFinset_glueAt (G.induce ({x}ᶜ : Set V)) (⊤ : SimpleGraph (Fin 2))
    ⟨x', hxx'.symm.ne⟩ 0
  rw [← he.card_edgeFinset_eq] at hE
  have hK2E : (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 := by decide
  rw [isUnicyclic_iff] at hG ⊢
  exact ⟨hconn, by omega⟩

private lemma card_compl_singleton_add_one {V : Type*} [Fintype V] [DecidableEq V] (x : V) :
    Fintype.card ({x}ᶜ : Set V) + 1 = Fintype.card V := by
  rw [Fintype.card_compl_set]
  have hsing : Fintype.card ({x} : Set V) = 1 := Fintype.card_unique
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  omega

universe u in
/-- Every vertex `v` of a finite unicyclic graph `G` belongs to at least `|V| + 1` connected
vertex sets (`N(G, v) ≥ |V| + 1`). -/
theorem IsUnicyclic.card_add_one_le_rootedConnectedSetCount {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic) (v : V) :
    Fintype.card V + 1 ≤ rootedConnectedSetCount G v := by
  suffices h : ∀ (n : ℕ) {W : Type u} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj],
      H.IsUnicyclic → Fintype.card W = n →
        ∀ w : W, Fintype.card W + 1 ≤ rootedConnectedSetCount H w
    from h (Fintype.card V) hG rfl v
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ H _ hH hn w
    classical
    by_cases hPend : ∃ x : W, H.IsPendant x
    · obtain ⟨x, hx⟩ := hPend
      obtain ⟨x', hxx', _⟩ := hx.existsUnique_adj
      let W' := ({x}ᶜ : Set W)
      have hH' : (H.induce W').IsUnicyclic :=
        isUnicyclic_induce_compl_of_isPendant hH hx hxx'
      have hcard' : Fintype.card W' + 1 = Fintype.card W :=
        card_compl_singleton_add_one x
      rcases eq_or_ne w x with rfl | hwx
      · have hstep := rootedConnectedSetCount_eq_one_add_of_isPendant hx hxx'
        have hih := ih (Fintype.card W') (by omega) hH' rfl ⟨x', hxx'.symm.ne⟩
        dsimp only [W'] at hcard' hih; omega
      · have hstep := rootedConnectedSetCount_eq_induce_compl_add_pair H (u := w) (v := x) hwx
        have hih := ih (Fintype.card W') (by omega) hH' rfl ⟨w, hwx⟩
        have hp := one_le_pairConnectedSetCount_of_connected hH.1 w x
        dsimp only [W'] at hcard' hih; omega
    · push Not at hPend
      obtain ⟨φ⟩ := IsUnicyclic.nonempty_cycleGraph_iso_of_forall_not_isPendant hH hPend
      have h3 : 3 ≤ Fintype.card W := IsUnicyclic.three_le_card hH
      rw [Iso.rootedConnectedSetCount_eq φ w,
        rootedConnectedSetCount_cycleGraph (Fintype.card W) (by omega) (φ w)]
      have hch : Fintype.card W ≤ (Fintype.card W).choose 2 := by
        rw [Nat.choose_two_right]
        have : 2 * Fintype.card W ≤ Fintype.card W * (Fintype.card W - 1) := by
          obtain ⟨k, hk⟩ : ∃ k, Fintype.card W = k + 3 := ⟨Fintype.card W - 3, by omega⟩
          rw [hk]
          have hsub : k + 3 - 1 = k + 2 := by omega
          rw [hsub]
          nlinarith
        omega
      omega

end PendantFreeAndRootedBound

/-! ### 3. Global Unicyclic Minimization Theorem -/

section GlobalUnicyclicMin

private lemma pairConnectedSetCount_pathGraph_zero (n : ℕ) (j : Fin (n + 1)) :
    pairConnectedSetCount (pathGraph (n + 1)) j 0 = (n + 1) - j.val := by
  classical
  rw [pairConnectedSetCount_def, ← Nat.card_Ico j.val (n + 1)]
  refine (Finset.card_bij
    (fun (b : ℕ) (hb : b ∈ Finset.Ico j.val (n + 1)) ↦
      Finset.Icc (0 : Fin (n + 1)) ⟨b, (Finset.mem_Ico.mp hb).2⟩) ?_ ?_ ?_).symm
  · intro b hb
    obtain ⟨hjb, hbk⟩ := Finset.mem_Ico.mp hb
    simp only [Finset.mem_filter]
    exact ⟨mem_connectedSets_pathGraph_iff.mpr
        ⟨0, ⟨b, hbk⟩, Fin.zero_le _, rfl⟩,
      Finset.mem_Icc.mpr ⟨Fin.zero_le j, Fin.le_iff_val_le_val.mpr hjb⟩,
      Finset.left_mem_Icc.mpr (Fin.zero_le _)⟩
  · intro b₁ hb₁ b₂ hb₂ h
    have hmem1 : (⟨b₁, (Finset.mem_Ico.mp hb₁).2⟩ : Fin (n + 1)) ∈
        Finset.Icc (0 : Fin (n + 1)) ⟨b₂, (Finset.mem_Ico.mp hb₂).2⟩ := by
      rw [← h]; exact Finset.right_mem_Icc.mpr (Fin.zero_le _)
    have hmem2 : (⟨b₂, (Finset.mem_Ico.mp hb₂).2⟩ : Fin (n + 1)) ∈
        Finset.Icc (0 : Fin (n + 1)) ⟨b₁, (Finset.mem_Ico.mp hb₁).2⟩ := by
      rw [h]; exact Finset.right_mem_Icc.mpr (Fin.zero_le _)
    rw [Finset.mem_Icc] at hmem1 hmem2
    exact congrArg Fin.val (le_antisymm hmem1.2 hmem2.2)
  · intro U hU
    simp only [Finset.mem_filter, mem_connectedSets_pathGraph_iff] at hU
    obtain ⟨⟨a, b, hab, rfl⟩, hj, h0⟩ := hU
    rw [Finset.mem_Icc] at h0 hj
    have ha0 : a = 0 := le_antisymm h0.1 (Fin.zero_le a)
    subst ha0
    exact ⟨b.val, Finset.mem_Ico.mpr ⟨Fin.le_iff_val_le_val.mp hj.2, b.isLt⟩, rfl⟩

private def cycleGraphThreeComplZeroIsoPathTwo :
    ((cycleGraph 3).induce ({(0 : Fin 3)}ᶜ : Set (Fin 3))) ≃g pathGraph 2 where
  toFun x := if x.val = 1 then 0 else 1
  invFun
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨2, by decide⟩
  left_inv := by
    rintro ⟨x, hx⟩
    have hx' : x ≠ 0 := hx
    fin_cases x <;> [exact (hx' rfl).elim; rfl; rfl]
  right_inv i := by fin_cases i <;> rfl
  map_rel_iff' := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    have hx' : x ≠ 0 := hx
    have hy' : y ≠ 0 := hy
    fin_cases x <;> fin_cases y <;> simp_all [pathGraph_adj, cycleGraph_adj]

private lemma pairConnectedSetCount_cycleGraph_three (i : Fin 3) (hi : i ≠ 0) :
    pairConnectedSetCount (cycleGraph 3) i 0 = 2 := by
  have h1 := rootedConnectedSetCount_eq_induce_compl_add_pair (cycleGraph 3) (u := i) (v := 0) hi
  rw [rootedConnectedSetCount_cycleGraph 3 (by omega) i] at h1
  have h2 := Iso.rootedConnectedSetCount_eq cycleGraphThreeComplZeroIsoPathTwo ⟨i, hi⟩
  rw [rootedConnectedSetCount_pathGraph] at h2
  rcases Fin.exists_fin_two.mp ⟨cycleGraphThreeComplZeroIsoPathTwo ⟨i, hi⟩, rfl⟩ with hy | hy
  · rw [hy] at h2; norm_num at h2; rw [h2] at h1
    have hch3 : Nat.choose 3 2 = 3 := by decide
    omega
  · rw [hy] at h2; norm_num at h2; rw [h2] at h1
    have hch3 : Nat.choose 3 2 = 3 := by decide
    omega

private lemma exists_tadpoleGraph_iso_root_of_rootedConnectedSetCount_eq {m : ℕ} (hm : 3 ≤ m)
    {r₀ : TadpoleVertex m} (hr₀ : rootedConnectedSetCount (tadpoleGraph m) r₀ = m + 1) :
    ∃ α : tadpoleGraph m ≃g tadpoleGraph m, α r₀ = tadpoleGraphRoot m := by
  by_cases hm3 : m = 3
  · subst hm3
    let y : Fin 3 := tadpoleGraphThreeIso r₀
    let rot : cycleGraph 3 ≃g cycleGraph 3 := TauCeti.cycleGraphAddRightIso (-y)
    refine ⟨(tadpoleGraphThreeIso.trans rot).trans tadpoleGraphThreeIso.symm, ?_⟩
    have hy : rot y = 0 := by simp [rot, TauCeti.cycleGraphAddRightIso_apply]
    change tadpoleGraphThreeIso.symm (rot y) = tadpoleGraphRoot 3
    rw [hy, ← tadpoleGraphThreeIso_root]
    exact tadpoleGraphThreeIso.symm_apply_apply (tadpoleGraphRoot 3)
  · have hm4 : 4 ≤ m := by omega
    have hch3 : Nat.choose 3 2 = 3 := by decide
    let φm := pointGluingIso (cycleGraph 3) (pathGraph ((m - 3) + 1)) 0 0
    have hC3_0 : rootedConnectedSetCount (cycleGraph 3) 0 = 4 := by
      rw [rootedConnectedSetCount_cycleGraph 3 (by omega) 0, hch3]
    have hPk_0 : rootedConnectedSetCount (pathGraph ((m - 3) + 1)) 0 = m - 2 := by
      rw [rootedConnectedSetCount_pathGraph]
      simp only [Fin.val_zero, zero_add, tsub_zero, one_mul]
      omega
    rcases gluingVertex_eq_inl_or_inr φm (show GluingVertex φm from r₀) with ⟨a, ha⟩ | ⟨b, hb⟩
    · rw [← ha] at hr₀
      exfalso
      by_cases ha0 : a = 0
      · subst ha0
        have hroot : rootedConnectedSetCount (tadpoleGraph m) (gluingInl φm 0) = 4 * (m - 2) := by
          rw [tadpoleGraph_def, ← glueAtRoot_eq_inl, rootedConnectedSetCount_glueAt_root,
            hC3_0, hPk_0]
        omega
      · have hinl := rootedConnectedSetCount_glueAt_inl_ne (cycleGraph 3)
          (pathGraph ((m - 3) + 1)) ha0 0
        have hC3_a : rootedConnectedSetCount (cycleGraph 3) a = 4 := by
          rw [rootedConnectedSetCount_cycleGraph 3 (by omega) a, hch3]
        rw [← tadpoleGraph_def, hC3_a,
          pairConnectedSetCount_cycleGraph_three a ha0, hPk_0] at hinl
        rw [hinl] at hr₀
        omega
    · rw [← hb] at hr₀
      refine ⟨RelIso.refl _, ?_⟩
      have hb_count : rootedConnectedSetCount (tadpoleGraph m) (gluingInr φm b) =
          (b.val + 4) * ((m - 2) - b.val) := by
        by_cases hb0 : b = 0
        · subst hb0
          rw [tadpoleGraph_def, ← glueAtRoot_eq_inr, rootedConnectedSetCount_glueAt_root,
            hC3_0, hPk_0]
          simp only [Fin.val_zero, zero_add, tsub_zero]
        · have hinr := rootedConnectedSetCount_glueAt_inr_ne (cycleGraph 3)
            (pathGraph ((m - 3) + 1)) 0 hb0
          rw [← tadpoleGraph_def, rootedConnectedSetCount_pathGraph,
            pairConnectedSetCount_pathGraph_zero, hC3_0] at hinr
          have hlen' : (m - 3) + 1 - b.val = (m - 2) - b.val := by omega
          rw [hlen'] at hinr
          zify [show b.val ≤ m - 2 by omega] at hinr ⊢
          linarith
      have hb_eq : (b.val + 4) * ((m - 2) - b.val) = m + 1 := hb_count.symm.trans hr₀
      have hb_val : b.val = m - 3 := by
        have hlt : b.val < m - 2 := by omega
        by_contra hne
        have hle : b.val ≤ m - 4 := by omega
        generalize hbv_eq : b.val = bv at hb_eq hle
        have hbv0 : 0 ≤ bv := Nat.zero_le bv
        have h2m : 2 ≤ m := by omega
        zify [show bv ≤ m - 2 by omega, h2m, hm4] at hb_eq hle hbv0
        nlinarith
      rw [RelIso.refl_apply, ← hb]
      change gluingInr φm b = tadpoleGraphRoot m
      rw [tadpoleGraphRoot_def]
      exact congrArg (gluingInr φm) (Fin.ext hb_val)

universe u in
private lemma unicyclic_connectedSetCount_bounds_aux :
    ∀ (n : ℕ) {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj],
      G.IsUnicyclic → Fintype.card V = n →
      (Fintype.card V - 1) * (Fintype.card V + 4) / 2 ≤ connectedSetCount G ∧
        (connectedSetCount G = (Fintype.card V - 1) * (Fintype.card V + 4) / 2 →
          Nonempty (G ≃g tadpoleGraph (Fintype.card V))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G _ hG hn
    classical
    have h3 : 3 ≤ Fintype.card V := IsUnicyclic.three_le_card hG
    by_cases hPend : ∃ v : V, G.IsPendant v
    · obtain ⟨v, hv⟩ := hPend
      obtain ⟨v', hvv', _⟩ := hv.existsUnique_adj
      have hH : (G.induce ({v}ᶜ : Set V)).IsUnicyclic :=
        isUnicyclic_induce_compl_of_isPendant hG hv hvv'
      have hcard' : Fintype.card ({v}ᶜ : Set V) + 1 = Fintype.card V :=
        card_compl_singleton_add_one v
      have h3' : 3 ≤ Fintype.card ({v}ᶜ : Set V) := IsUnicyclic.three_le_card hH
      obtain ⟨hih_le, hih_eq⟩ := ih (Fintype.card ({v}ᶜ : Set V)) (by omega) hH rfl
      have hroot_le :=
        IsUnicyclic.card_add_one_le_rootedConnectedSetCount hH ⟨v', hvv'.symm.ne⟩
      have hdel := connectedSetCount_eq_induce_compl_add_one_add_rooted_of_isPendant hv hvv'
      have hev1 : 2 * (((Fintype.card ({v}ᶜ : Set V) - 1) *
          (Fintype.card ({v}ᶜ : Set V) + 4)) / 2) =
          (Fintype.card ({v}ᶜ : Set V) - 1) * (Fintype.card ({v}ᶜ : Set V) + 4) :=
        Nat.two_mul_div_two_of_even (even_mul_tadpole_poly _)
      have hev2 : 2 * (((Fintype.card V - 1) * (Fintype.card V + 4)) / 2) =
          (Fintype.card V - 1) * (Fintype.card V + 4) :=
        Nat.two_mul_div_two_of_even (even_mul_tadpole_poly _)
      have hquad : (Fintype.card ({v}ᶜ : Set V) - 1) * (Fintype.card ({v}ᶜ : Set V) + 4) +
          2 * (Fintype.card V + 1) = (Fintype.card V - 1) * (Fintype.card V + 4) := by
        obtain ⟨k, hk⟩ : ∃ k, Fintype.card ({v}ᶜ : Set V) = k + 3 :=
          ⟨Fintype.card ({v}ᶜ : Set V) - 3, by omega⟩
        have hkV : Fintype.card V = k + 4 := by omega
        rw [hk, hkV]
        have h1 : k + 3 - 1 = k + 2 := by omega
        have h2 : k + 4 - 1 = k + 3 := by omega
        rw [h1, h2]; ring
      refine ⟨by omega, fun heq ↦ ?_⟩
      have hH_eq : connectedSetCount (G.induce ({v}ᶜ : Set V)) =
          (Fintype.card ({v}ᶜ : Set V) - 1) * (Fintype.card ({v}ᶜ : Set V) + 4) / 2 := by
        omega
      have hr_eq : rootedConnectedSetCount (G.induce ({v}ᶜ : Set V)) ⟨v', hvv'.symm.ne⟩ =
          Fintype.card ({v}ᶜ : Set V) + 1 := by
        omega
      obtain ⟨ψ⟩ := hih_eq hH_eq
      rw [Iso.rootedConnectedSetCount_eq ψ ⟨v', hvv'.symm.ne⟩] at hr_eq
      obtain ⟨α, hα⟩ := exists_tadpoleGraph_iso_root_of_rootedConnectedSetCount_eq h3' hr_eq
      let φ : G.induce ({v}ᶜ : Set V) ≃g tadpoleGraph (Fintype.card ({v}ᶜ : Set V)) := ψ.trans α
      have hφv' : φ ⟨v', hvv'.symm.ne⟩ = tadpoleGraphRoot (Fintype.card ({v}ᶜ : Set V)) := hα
      have hG_iso : G ≃g tadpoleGraph (Fintype.card ({v}ᶜ : Set V) + 1) :=
        ((isoGlueAtTopFinTwoOfIsPendant hv hvv').trans
          (glueAtCongr φ (RelIso.refl _) hφv' rfl)).trans
          (tadpoleGraphSuccIso h3').symm
      exact ⟨hcard' ▸ hG_iso⟩
    · push Not at hPend
      obtain ⟨φ⟩ := IsUnicyclic.nonempty_cycleGraph_iso_of_forall_not_isPendant hG hPend
      rw [Iso.connectedSetCount_eq φ]
      have hcyc := connectedSetCount_cycleGraph (Fintype.card V) (by omega)
      have hev : 2 * (((Fintype.card V - 1) * (Fintype.card V + 4)) / 2) =
          (Fintype.card V - 1) * (Fintype.card V + 4) :=
        Nat.two_mul_div_two_of_even (even_mul_tadpole_poly _)
      have hdiff : (Fintype.card V - 1) * (Fintype.card V + 4) +
          (Fintype.card V - 2) * (Fintype.card V - 3) =
          2 * ((Fintype.card V) ^ 2 - Fintype.card V + 1) := by
        obtain ⟨k, hk⟩ : ∃ k, Fintype.card V = k + 3 := ⟨Fintype.card V - 3, by omega⟩
        rw [hk]
        have h1 : k + 3 - 1 = k + 2 := by omega
        have h2 : k + 3 - 2 = k + 1 := by omega
        have h3' : k + 3 - 3 = k := by omega
        have h4 : (k + 3) ^ 2 - (k + 3) + 1 = k ^ 2 + 5 * k + 7 := by
          zify [show k + 3 ≤ (k + 3) ^ 2 by nlinarith]; ring
        rw [h1, h2, h3', h4]; ring
      refine ⟨by omega, fun heq ↦ ?_⟩
      have hprod0 : (Fintype.card V - 2) * (Fintype.card V - 3) = 0 := by omega
      have hcard3 : Fintype.card V = 3 := by
        rcases Nat.mul_eq_zero.mp hprod0 with h0 | h0 <;> omega
      have hG3 : Nonempty (G ≃g tadpoleGraph 3) := ⟨φ.trans (hcard3 ▸ tadpoleGraphThreeIso.symm)⟩
      exact hcard3 ▸ hG3

/-- Every finite unicyclic simple graph `G` on `V` has at least `(Fintype.card V - 1) *
(Fintype.card V + 4) / 2` connected vertex sets (Dossou-Olory 2019). -/
theorem IsUnicyclic.connectedSetCount_ge_tadpoleGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic) :
    (Fintype.card V - 1) * (Fintype.card V + 4) / 2 ≤ connectedSetCount G :=
  (unicyclic_connectedSetCount_bounds_aux (Fintype.card V) hG rfl).1

/-- A finite unicyclic simple graph `G` achieves the minimum connected vertex set count
`(Fintype.card V - 1) * (Fintype.card V + 4) / 2` if and only if `G` is isomorphic to
`tadpoleGraph (Fintype.card V)` (Dossou-Olory 2019). -/
theorem IsUnicyclic.connectedSetCount_eq_tadpoleGraph_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic) :
    connectedSetCount G = (Fintype.card V - 1) * (Fintype.card V + 4) / 2 ↔
      Nonempty (G ≃g tadpoleGraph (Fintype.card V)) :=
  ⟨(unicyclic_connectedSetCount_bounds_aux (Fintype.card V) hG rfl).2,
    fun ⟨φ⟩ ↦ by
      rw [Iso.connectedSetCount_eq φ,
        connectedSetCount_tadpoleGraph (IsUnicyclic.three_le_card hG)]⟩

end GlobalUnicyclicMin

/-! ### 4. Concrete Four-Vertex Witness -/

section Witnesses

/-- `tadpoleGraph 4` has `12` connected vertex sets (`(4 - 1) * (4 + 4) / 2 = 12`). -/
theorem connectedSetCount_tadpoleGraph_four : connectedSetCount (tadpoleGraph 4) = 12 :=
  connectedSetCount_tadpoleGraph (by omega)

/-- `tadpoleGraph 4` has `5` connected vertex sets containing `tadpoleGraphRoot 4`. -/
theorem rootedConnectedSetCount_tadpoleGraph_four_root :
    rootedConnectedSetCount (tadpoleGraph 4) (tadpoleGraphRoot 4) = 5 :=
  rootedConnectedSetCount_tadpoleGraph_root (by omega)

/-- `tadpoleGraph 4` is unicyclic. -/
theorem isUnicyclic_tadpoleGraph_four : (tadpoleGraph 4).IsUnicyclic :=
  isUnicyclic_tadpoleGraph (by omega)

/-- `tadpoleGraph 4` strictly minimizes `connectedSetCount` relative to `cycleGraph 4` (`12 < 13`).
-/
theorem connectedSetCount_tadpoleGraph_four_lt_cycleGraph_four :
    connectedSetCount (tadpoleGraph 4) < connectedSetCount (cycleGraph 4) := by
  rw [connectedSetCount_tadpoleGraph_four, connectedSetCount_cycleGraph_four]; omega

end Witnesses

end PaperLib.SimpleGraph
