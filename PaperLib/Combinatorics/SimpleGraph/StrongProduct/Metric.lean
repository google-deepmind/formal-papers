module

public import PaperLib.Combinatorics.Chessboard.Basic
public import PaperLib.Combinatorics.SimpleGraph.MutualVisibility
public import PaperLib.Combinatorics.SimpleGraph.StrongProduct.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Strong-Product Walk Constructions, Metrics, Diameters, and King Grid Graphs

This module develops the diagonal-plus-tail delayed-final-step walk construction
`PaperLib.SimpleGraph.Walk.strongProdJoin` and coordinate walk projections on binary and indexed
strong products, proving exact $\ell_\infty$ extended and finite shortest-walk distance formulas,
reachability, connectedness, and diameter characterizations for arbitrary binary strong products and
finite indexed strong products, and specializations to rectangular king grid graphs
`pathGraph m ⊠ pathGraph n` and `Combinatorics.Chessboard.kingGraph (rectBoard m n)`.

## Main declarations

- **Binary strong-product walks**: `PaperLib.SimpleGraph.Walk.strongProdJoin`,
  `PaperLib.SimpleGraph.Walk.strongProdJoin_nil_nil`,
  `PaperLib.SimpleGraph.Walk.length_strongProdJoin`,
  `PaperLib.SimpleGraph.Walk.mem_support_strongProdJoin`,
  `PaperLib.SimpleGraph.Walk.support_strongProdJoin_map_fst_of_le`,
  `PaperLib.SimpleGraph.Walk.support_strongProdJoin_map_snd_of_le`,
  `PaperLib.SimpleGraph.Walk.internalVertices_strongProdJoin_map_fst_of_le`,
  `PaperLib.SimpleGraph.Walk.internalVertices_strongProdJoin_map_snd_of_le`,
  `PaperLib.SimpleGraph.Walk.mem_internalVertices_strongProdJoin`,
  `PaperLib.SimpleGraph.Walk.strongProdFst`, `PaperLib.SimpleGraph.Walk.strongProdSnd`,
  `PaperLib.SimpleGraph.Walk.length_strongProdFst_le`,
  `PaperLib.SimpleGraph.Walk.length_strongProdSnd_le`.
- **Binary strong-product metric, connectedness, and diameter**:
  `PaperLib.SimpleGraph.reachable_strongProd_iff`, `PaperLib.SimpleGraph.edist_strongProd`,
  `PaperLib.SimpleGraph.dist_strongProd_of_reachable`, `PaperLib.SimpleGraph.dist_strongProd`,
  `PaperLib.SimpleGraph.Preconnected.strongProd`, `PaperLib.SimpleGraph.Connected.strongProd`,
  `PaperLib.SimpleGraph.connected_strongProd_iff`, `PaperLib.SimpleGraph.ediam_strongProd`,
  `PaperLib.SimpleGraph.diam_strongProd`, `PaperLib.SimpleGraph.diam_strongProd_of_connected`.
- **Finite indexed strong-product metric and connectedness**:
  `PaperLib.SimpleGraph.Walk.projPiStrongProd`,
  `PaperLib.SimpleGraph.Walk.length_projPiStrongProd_le`,
  `PaperLib.SimpleGraph.exists_walk_piStrongProd_of_le`,
  `PaperLib.SimpleGraph.reachable_piStrongProd_iff`, `PaperLib.SimpleGraph.edist_piStrongProd`,
  `PaperLib.SimpleGraph.dist_piStrongProd_of_reachable`,
  `PaperLib.SimpleGraph.dist_piStrongProd`, `PaperLib.SimpleGraph.Preconnected.piStrongProd`,
  `PaperLib.SimpleGraph.Connected.piStrongProd`,
  `PaperLib.SimpleGraph.connected_piStrongProd_iff`.
- **King grid graphs and chessboard isomorphism**:
  `PaperLib.SimpleGraph.preconnected_pathGraph_strongProd`,
  `PaperLib.SimpleGraph.connected_pathGraph_strongProd`,
  `PaperLib.SimpleGraph.connected_pathGraph_strongProd_of_pos`,
  `PaperLib.SimpleGraph.edist_pathGraph_strongProd`,
  `PaperLib.SimpleGraph.dist_pathGraph_strongProd`,
  `PaperLib.SimpleGraph.ediam_pathGraph_strongProd`,
  `PaperLib.SimpleGraph.diam_pathGraph_strongProd`,
  `PaperLib.SimpleGraph.pathGraphStrongProdIsoKingGraph`,
  `PaperLib.SimpleGraph.pathGraphStrongProdIsoKingGraph_toEquiv`,
  `PaperLib.SimpleGraph.pathGraphStrongProdIsoKingGraph_apply`,
  `PaperLib.SimpleGraph.pathGraphStrongProdIsoKingGraph_symm_apply`,
  `PaperLib.SimpleGraph.connected_kingGraph_rectBoard`,
  `PaperLib.SimpleGraph.edist_kingGraph_rectBoard`,
  `PaperLib.SimpleGraph.dist_kingGraph_rectBoard`,
  `PaperLib.SimpleGraph.ediam_kingGraph_rectBoard`,
  `PaperLib.SimpleGraph.diam_kingGraph_rectBoard`.
- **Concrete witnesses**: `PaperLib.SimpleGraph.strongProd_pathGraph_two_three_dist`,
  `PaperLib.SimpleGraph.strongProd_pathGraph_three_four_dist`.

## References

* Serafino Cicerone, Gabriele Di Stefano, Sandi Klavžar, Ismael G. Yero, *Mutual-visibility in
  strong products of graphs via total mutual-visibility*, arXiv:2210.07835 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open SimpleGraph
open PaperLib.GrundyDomination (strongProd_adj)

namespace PaperLib.SimpleGraph

/-! ### 1. Strong-Product Walk Join and Coordinate Projections -/

section BinaryWalks

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Diagonal-plus-tail strong-product walk construction with delayed final steps: joins a walk
`p : G.Walk g g'` and a walk `q : H.Walk h h'` into a walk in `G ⊠ H` from `(g, h)` to `(g', h')`
of length `max p.length q.length`, delaying the final step of a length-`1` walk whenever the other
walk still has length at least `2`. -/
@[expose]
def Walk.strongProdJoin {g g' : V} {h h' : W} :
    G.Walk g g' → H.Walk h h' → (G ⊠ H).Walk (g, h) (g', h')
  | .nil, .nil => .nil
  | .cons hp p', .nil =>
    .cons (strongProd_adj_left.mpr hp) (Walk.strongProdJoin p' .nil)
  | .nil, .cons hq q' =>
    .cons (strongProd_adj_right.mpr hq) (Walk.strongProdJoin .nil q')
  | .cons hp (.cons hp2 p''), .cons hq .nil =>
    .cons (strongProd_adj_left.mpr hp)
      (Walk.strongProdJoin (.cons hp2 p'') (.cons hq .nil))
  | .cons hp .nil, .cons hq (.cons hq2 q'') =>
    .cons (strongProd_adj_right.mpr hq)
      (Walk.strongProdJoin (.cons hp .nil) (.cons hq2 q''))
  | .cons hp .nil, .cons hq .nil =>
    .cons (strongProd_adj.mpr ⟨fun heq ↦ hp.ne (congrArg Prod.fst heq), Or.inr hp, Or.inr hq⟩)
      .nil
  | .cons hp (.cons hp2 p''), .cons hq (.cons hq2 q'') =>
    .cons (strongProd_adj.mpr ⟨fun heq ↦ hp.ne (congrArg Prod.fst heq), Or.inr hp, Or.inr hq⟩)
      (Walk.strongProdJoin (.cons hp2 p'') (.cons hq2 q''))
termination_by p q => p.length + q.length

/-- Joining two trivial walks produces the trivial walk in `G ⊠ H`. -/
@[simp]
theorem Walk.strongProdJoin_nil_nil {g : V} {h : W} :
    Walk.strongProdJoin (.nil : G.Walk g g) (.nil : H.Walk h h) = .nil := by
  simp [Walk.strongProdJoin]

/-- Exact length of `PaperLib.SimpleGraph.Walk.strongProdJoin`: equals `max p.length q.length`. -/
@[simp]
theorem Walk.length_strongProdJoin {g g' : V} {h h' : W} (p : G.Walk g g') (q : H.Walk h h') :
    (Walk.strongProdJoin p q).length = max p.length q.length := by
  fun_induction Walk.strongProdJoin p q <;> simp_all [_root_.SimpleGraph.Walk.length_cons]

/-- Every vertex appearing in `PaperLib.SimpleGraph.Walk.strongProdJoin p q` projects into the
support of `p` and the support of `q`. -/
theorem Walk.mem_support_strongProdJoin {g g' : V} {h h' : W} (p : G.Walk g g') (q : H.Walk h h')
    {x : V × W} (hx : x ∈ (Walk.strongProdJoin p q).support) :
    x.1 ∈ p.support ∧ x.2 ∈ q.support := by
  fun_induction Walk.strongProdJoin p q with
  | case1 =>
    simp only [_root_.SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    subst hx
    simp
  | case2 =>
    rename_i ih
    rw [_root_.SimpleGraph.Walk.support_cons] at hx ⊢
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨List.mem_cons_self, _root_.SimpleGraph.Walk.start_mem_support _⟩
    · obtain ⟨h1, h2⟩ := ih hx
      exact ⟨List.mem_cons_of_mem _ h1, h2⟩
  | case3 =>
    rename_i ih
    rw [_root_.SimpleGraph.Walk.support_cons] at hx ⊢
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_root_.SimpleGraph.Walk.start_mem_support _, List.mem_cons_self⟩
    · obtain ⟨h1, h2⟩ := ih hx
      exact ⟨h1, List.mem_cons_of_mem _ h2⟩
  | case4 =>
    rename_i ih
    rw [_root_.SimpleGraph.Walk.support_cons] at hx ⊢
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨List.mem_cons_self, List.mem_cons_self⟩
    · obtain ⟨h1, h2⟩ := ih hx
      exact ⟨List.mem_cons_of_mem _ h1, h2⟩
  | case5 =>
    rename_i ih
    rw [_root_.SimpleGraph.Walk.support_cons] at hx ⊢
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨List.mem_cons_self, List.mem_cons_self⟩
    · obtain ⟨h1, h2⟩ := ih hx
      exact ⟨h1, List.mem_cons_of_mem _ h2⟩
  | case6 =>
    simp only [_root_.SimpleGraph.Walk.support_cons, _root_.SimpleGraph.Walk.support_nil,
      List.mem_cons] at hx ⊢
    rcases hx with rfl | rfl | hfalse
    · exact ⟨Or.inl rfl, Or.inl rfl⟩
    · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩
    · simp at hfalse
  | case7 =>
    rename_i ih
    rw [_root_.SimpleGraph.Walk.support_cons] at hx ⊢
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨List.mem_cons_self, List.mem_cons_self⟩
    · obtain ⟨h1, h2⟩ := ih hx
      exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

/-- When `q.length ≤ p.length`, projecting the support of `Walk.strongProdJoin p q` onto the
first factor reproduces `p.support`. -/
theorem Walk.support_strongProdJoin_map_fst_of_le {g g' : V} {h h' : W} {p : G.Walk g g'}
    {q : H.Walk h h'} (hle : q.length ≤ p.length) :
    (Walk.strongProdJoin p q).support.map Prod.fst = p.support := by
  fun_induction Walk.strongProdJoin p q with
  | case1 => rfl
  | case2 =>
    rename_i ih
    simp [ih (Nat.zero_le _)]
  | case3 => simp at hle
  | case4 =>
    rename_i ih
    simp [ih (by simp [_root_.SimpleGraph.Walk.length_cons])]
  | case5 =>
    simp only [_root_.SimpleGraph.Walk.length_cons, _root_.SimpleGraph.Walk.length_nil] at hle
    omega
  | case6 => rfl
  | case7 =>
    rename_i ih
    rw [_root_.SimpleGraph.Walk.support_cons, List.map_cons, ih (Nat.le_of_succ_le_succ hle)]
    conv_rhs => rw [_root_.SimpleGraph.Walk.support_cons]

/-- When `p.length ≤ q.length`, projecting the support of `Walk.strongProdJoin p q` onto the
second factor reproduces `q.support`. -/
theorem Walk.support_strongProdJoin_map_snd_of_le {g g' : V} {h h' : W} {p : G.Walk g g'}
    {q : H.Walk h h'} (hle : p.length ≤ q.length) :
    (Walk.strongProdJoin p q).support.map Prod.snd = q.support := by
  fun_induction Walk.strongProdJoin p q with
  | case1 => rfl
  | case2 => simp at hle
  | case3 =>
    rename_i ih
    simp [ih (Nat.zero_le _)]
  | case4 =>
    simp only [_root_.SimpleGraph.Walk.length_cons, _root_.SimpleGraph.Walk.length_nil] at hle
    omega
  | case5 =>
    rename_i ih
    simp [ih (by simp [_root_.SimpleGraph.Walk.length_cons])]
  | case6 => rfl
  | case7 =>
    rename_i ih
    rw [_root_.SimpleGraph.Walk.support_cons, List.map_cons, ih (Nat.le_of_succ_le_succ hle)]
    conv_rhs => rw [_root_.SimpleGraph.Walk.support_cons]

/-- When `q.length ≤ p.length`, projecting the internal vertices of `Walk.strongProdJoin p q`
onto the first factor reproduces `p.internalVertices`. -/
theorem Walk.internalVertices_strongProdJoin_map_fst_of_le {g g' : V} {h h' : W} {p : G.Walk g g'}
    {q : H.Walk h h'} (hle : q.length ≤ p.length) :
    (Walk.strongProdJoin p q).internalVertices.map Prod.fst = p.internalVertices := by
  rw [_root_.SimpleGraph.Walk.internalVertices_def, _root_.SimpleGraph.Walk.internalVertices_def,
    List.map_dropLast, List.map_tail, Walk.support_strongProdJoin_map_fst_of_le hle]

/-- When `p.length ≤ q.length`, projecting the internal vertices of `Walk.strongProdJoin p q`
onto the second factor reproduces `q.internalVertices`. -/
theorem Walk.internalVertices_strongProdJoin_map_snd_of_le {g g' : V} {h h' : W} {p : G.Walk g g'}
    {q : H.Walk h h'} (hle : p.length ≤ q.length) :
    (Walk.strongProdJoin p q).internalVertices.map Prod.snd = q.internalVertices := by
  rw [_root_.SimpleGraph.Walk.internalVertices_def, _root_.SimpleGraph.Walk.internalVertices_def,
    List.map_dropLast, List.map_tail, Walk.support_strongProdJoin_map_snd_of_le hle]

private lemma Walk.support_cons_dropLast {α : Type*} {K : SimpleGraph α} {a b c : α}
    (hab : K.Adj a b) (q : K.Walk b c) :
    (_root_.SimpleGraph.Walk.cons hab q).support.dropLast = a :: q.support.dropLast := by
  rw [_root_.SimpleGraph.Walk.support_cons,
    List.dropLast_cons_of_ne_nil (_root_.SimpleGraph.Walk.support_ne_nil _)]

private lemma Walk.mem_dropLast_support_strongProdJoin {g g' : V} {h h' : W}
    (p : G.Walk g g') (q : H.Walk h h') (hp : 1 ≤ p.length) (hq : 1 ≤ q.length)
    {x : V × W} (hx : x ∈ (Walk.strongProdJoin p q).support.dropLast) :
    x.1 ∈ p.support.dropLast ∧ x.2 ∈ q.support.dropLast := by
  fun_induction Walk.strongProdJoin p q with
  | case1 => simp at hp
  | case2 => simp at hq
  | case3 => simp at hp
  | case4 =>
    rename_i ih
    rw [Walk.support_cons_dropLast] at hx ⊢
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨List.mem_cons_self, by simp [_root_.SimpleGraph.Walk.support_cons]⟩
    · obtain ⟨h1, h2⟩ := ih (by simp [_root_.SimpleGraph.Walk.length_cons])
        (by simp [_root_.SimpleGraph.Walk.length_cons]) hx
      exact ⟨List.mem_cons_of_mem _ h1, h2⟩
  | case5 =>
    rename_i ih
    rw [Walk.support_cons_dropLast] at hx
    rw [Walk.support_cons_dropLast]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨by simp, List.mem_cons_self⟩
    · obtain ⟨h1, h2⟩ := ih (by simp [_root_.SimpleGraph.Walk.length_cons])
        (by simp [_root_.SimpleGraph.Walk.length_cons]) hx
      exact ⟨h1, List.mem_cons_of_mem _ h2⟩
  | case6 =>
    simp only [_root_.SimpleGraph.Walk.support_cons, _root_.SimpleGraph.Walk.support_nil,
      List.dropLast] at hx ⊢
    simp only [List.mem_singleton] at hx ⊢
    exact ⟨congrArg Prod.fst hx, congrArg Prod.snd hx⟩
  | case7 =>
    rename_i ih
    rw [Walk.support_cons_dropLast] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [Walk.support_cons_dropLast, Walk.support_cons_dropLast]
      exact ⟨List.mem_cons_self, List.mem_cons_self⟩
    · obtain ⟨h1, h2⟩ := ih (by simp [_root_.SimpleGraph.Walk.length_cons])
        (by simp [_root_.SimpleGraph.Walk.length_cons]) hx
      refine ⟨?_, ?_⟩
      · rw [Walk.support_cons_dropLast]
        exact List.mem_cons_of_mem _ h1
      · rw [Walk.support_cons_dropLast]
        exact List.mem_cons_of_mem _ h2

/-- Whenever `2 ≤ p.length` and `2 ≤ q.length`, every internal vertex of
`Walk.strongProdJoin p q` has both coordinates internal in `p` and `q` respectively. -/
theorem Walk.mem_internalVertices_strongProdJoin {g g' : V} {h h' : W}
    {p : G.Walk g g'} {q : H.Walk h h'} (hp : 2 ≤ p.length) (hq : 2 ≤ q.length) :
    ∀ x ∈ (Walk.strongProdJoin p q).internalVertices,
      x.1 ∈ p.internalVertices ∧ x.2 ∈ q.internalVertices := by
  intro x hx
  cases p with
  | nil => simp at hp
  | cons hp₁ p' =>
    cases p' with
    | nil => simp at hp
    | cons hp₂ p'' =>
      cases q with
      | nil => simp at hq
      | cons hq₁ q' =>
        cases q' with
        | nil => simp at hq
        | cons hq₂ q'' =>
          have hmem :
              x ∈ (Walk.strongProdJoin (.cons hp₂ p'') (.cons hq₂ q'')).support.dropLast := by
            simpa [_root_.SimpleGraph.Walk.internalVertices_def, Walk.strongProdJoin] using hx
          have hres := Walk.mem_dropLast_support_strongProdJoin (.cons hp₂ p'')
            (.cons hq₂ q'') (by simp [_root_.SimpleGraph.Walk.length_cons])
            (by simp [_root_.SimpleGraph.Walk.length_cons]) hmem
          simpa [_root_.SimpleGraph.Walk.internalVertices_def] using hres

/-- First-coordinate walk projection from `G ⊠ H` to `G`, collapsing stationary first-coordinate
steps. -/
@[expose]
noncomputable def Walk.strongProdFst {x y : V × W} : (G ⊠ H).Walk x y → G.Walk x.1 y.1
  | .nil => .nil
  | .cons (v := z) hadj q => by
    classical
    exact if h : x.1 = z.1 then (Walk.strongProdFst q).copy h.symm rfl
    else .cons ((strongProd_adj.mp hadj).2.1.resolve_left h) (Walk.strongProdFst q)

/-- Second-coordinate walk projection from `G ⊠ H` to `H`, collapsing stationary
second-coordinate steps. -/
@[expose]
noncomputable def Walk.strongProdSnd {x y : V × W} : (G ⊠ H).Walk x y → H.Walk x.2 y.2
  | .nil => .nil
  | .cons (v := z) hadj q => by
    classical
    exact if h : x.2 = z.2 then (Walk.strongProdSnd q).copy h.symm rfl
    else .cons ((strongProd_adj.mp hadj).2.2.resolve_left h) (Walk.strongProdSnd q)

/-- The first-coordinate projection of the trivial walk is trivial. -/
@[simp]
theorem Walk.strongProdFst_nil {x : V × W} :
    Walk.strongProdFst (.nil : (G ⊠ H).Walk x x) = .nil :=
  rfl

/-- The second-coordinate projection of the trivial walk is trivial. -/
@[simp]
theorem Walk.strongProdSnd_nil {x : V × W} :
    Walk.strongProdSnd (.nil : (G ⊠ H).Walk x x) = .nil :=
  rfl

/-- Projecting a walk in `G ⊠ H` onto the first coordinate does not increase walk length. -/
theorem Walk.length_strongProdFst_le {x y : V × W} (w : (G ⊠ H).Walk x y) :
    (Walk.strongProdFst w).length ≤ w.length := by
  classical
  induction w with
  | nil => simp
  | @cons x z y hadj q ih =>
    by_cases h : x.1 = z.1 <;> simp [Walk.strongProdFst, h] <;> omega

/-- Projecting a walk in `G ⊠ H` onto the second coordinate does not increase walk length. -/
theorem Walk.length_strongProdSnd_le {x y : V × W} (w : (G ⊠ H).Walk x y) :
    (Walk.strongProdSnd w).length ≤ w.length := by
  classical
  induction w with
  | nil => simp
  | @cons x z y hadj q ih =>
    by_cases h : x.2 = z.2 <;> simp [Walk.strongProdSnd, h] <;> omega

end BinaryWalks

/-! ### 2. Binary Strong-Product Metrics and Connectedness -/

section BinaryMetric

variable {V W : Type*}

/-- Two pairs are reachable in `G ⊠ H` if and only if both coordinates are reachable in their
respective factor graphs. -/
theorem reachable_strongProd_iff {G : SimpleGraph V} {H : SimpleGraph W} {x y : V × W} :
    (G ⊠ H).Reachable x y ↔ G.Reachable x.1 y.1 ∧ H.Reachable x.2 y.2 :=
  ⟨fun ⟨w⟩ ↦ ⟨⟨Walk.strongProdFst w⟩, ⟨Walk.strongProdSnd w⟩⟩,
    fun ⟨⟨p⟩, ⟨q⟩⟩ ↦ ⟨Walk.strongProdJoin p q⟩⟩

/-- Exact extended shortest-walk distance in a binary strong product (without connectivity
assumptions): `(G ⊠ H).edist x y = max (G.edist x.1 y.1) (H.edist x.2 y.2)`. -/
@[simp]
theorem edist_strongProd (G : SimpleGraph V) (H : SimpleGraph W) (x y : V × W) :
    (G ⊠ H).edist x y = max (G.edist x.1 y.1) (H.edist x.2 y.2) := by
  refine le_antisymm ?_ ?_
  · by_cases hreach : G.Reachable x.1 y.1 ∧ H.Reachable x.2 y.2
    · obtain ⟨p, hp⟩ := hreach.1.exists_walk_length_eq_edist
      obtain ⟨q, hq⟩ := hreach.2.exists_walk_length_eq_edist
      calc (G ⊠ H).edist x y
          ≤ ((Walk.strongProdJoin p q).length : ℕ∞) := edist_le _
        _ = max (p.length : ℕ∞) (q.length : ℕ∞) := by
          rw [Walk.length_strongProdJoin, Nat.mono_cast.map_max]
        _ = max (G.edist x.1 y.1) (H.edist x.2 y.2) := by rw [hp, hq]
    · rw [not_and_or] at hreach
      rcases hreach with h1 | h2
      · rw [edist_eq_top_of_not_reachable h1]
        simp
      · rw [edist_eq_top_of_not_reachable h2]
        simp
  · rw [edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨w, rfl⟩
    refine max_le ?_ ?_
    · exact (edist_le (Walk.strongProdFst w)).trans
        (Nat.cast_le.mpr (Walk.length_strongProdFst_le w))
    · exact (edist_le (Walk.strongProdSnd w)).trans
        (Nat.cast_le.mpr (Walk.length_strongProdSnd_le w))

/-- Exact natural-number shortest-walk distance in `G ⊠ H` whenever both coordinate pairs are
reachable. -/
theorem dist_strongProd_of_reachable {G : SimpleGraph V} {H : SimpleGraph W} {x y : V × W}
    (hx : G.Reachable x.1 y.1) (hy : H.Reachable x.2 y.2) :
    (G ⊠ H).dist x y = max (G.dist x.1 y.1) (H.dist x.2 y.2) := by
  have hcast :
      ((G ⊠ H).dist x y : ℕ∞) = ((max (G.dist x.1 y.1) (H.dist x.2 y.2) : ℕ) : ℕ∞) := by
    rw [(reachable_strongProd_iff.mpr ⟨hx, hy⟩).coe_dist_eq_edist, edist_strongProd,
      ← hx.coe_dist_eq_edist, ← hy.coe_dist_eq_edist, ← Nat.mono_cast.map_max]
  exact Nat.cast_injective hcast

/-- Exact natural-number shortest-walk distance in `G ⊠ H` when both factor graphs are
connected. -/
theorem dist_strongProd {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected)
    (hH : H.Connected) (x y : V × W) :
    (G ⊠ H).dist x y = max (G.dist x.1 y.1) (H.dist x.2 y.2) :=
  dist_strongProd_of_reachable (hG x.1 y.1) (hH x.2 y.2)

/-- The strong product of two preconnected simple graphs is preconnected. -/
theorem Preconnected.strongProd {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Preconnected)
    (hH : H.Preconnected) : (G ⊠ H).Preconnected := fun x y ↦
  reachable_strongProd_iff.mpr ⟨hG x.1 y.1, hH x.2 y.2⟩

/-- The strong product of two connected simple graphs is connected. -/
theorem Connected.strongProd {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected)
    (hH : H.Connected) : (G ⊠ H).Connected :=
  have := hG.nonempty
  have := hH.nonempty
  ⟨Preconnected.strongProd hG.preconnected hH.preconnected⟩

/-- A binary strong product `G ⊠ H` is connected if and only if both `G` and `H` are
connected. -/
@[simp]
theorem connected_strongProd_iff {G : SimpleGraph V} {H : SimpleGraph W} :
    (G ⊠ H).Connected ↔ G.Connected ∧ H.Connected := by
  refine ⟨fun h ↦ ?_, fun ⟨hG, hH⟩ ↦ Connected.strongProd hG hH⟩
  obtain ⟨g₀, h₀⟩ := h.nonempty
  have : Nonempty V := ⟨g₀⟩
  have : Nonempty W := ⟨h₀⟩
  exact ⟨⟨fun a₁ a₂ ↦ (reachable_strongProd_iff.mp (h (a₁, h₀) (a₂, h₀))).1⟩,
    ⟨fun b₁ b₂ ↦ (reachable_strongProd_iff.mp (h (g₀, b₁) (g₀, b₂))).2⟩⟩

/-- Exact extended diameter of the strong product `G ⊠ H` of nonempty graphs:
`(G ⊠ H).ediam = max G.ediam H.ediam`. -/
theorem ediam_strongProd [Nonempty V] [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊠ H).ediam = max G.ediam H.ediam := by
  refine le_antisymm ?_ ?_
  · refine ediam_le_of_edist_le fun x y ↦ ?_
    rw [edist_strongProd]
    exact max_le_max edist_le_ediam edist_le_ediam
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    obtain ⟨w₀⟩ := ‹Nonempty W›
    refine max_le ?_ ?_
    · rw [ediam_def]
      refine iSup_le fun ⟨u₁, u₂⟩ ↦ ?_
      calc G.edist u₁ u₂
          = (G ⊠ H).edist (u₁, w₀) (u₂, w₀) := by simp
        _ ≤ (G ⊠ H).ediam := edist_le_ediam
    · rw [ediam_def]
      refine iSup_le fun ⟨w₁, w₂⟩ ↦ ?_
      calc H.edist w₁ w₂
          = (G ⊠ H).edist (v₀, w₁) (v₀, w₂) := by simp
        _ ≤ (G ⊠ H).ediam := edist_le_ediam

/-- Exact finite diameter of the strong product `G ⊠ H` of nonempty graphs with finite extended
diameters. -/
theorem diam_strongProd [Nonempty V] [Nonempty W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.ediam ≠ ⊤) (hH : H.ediam ≠ ⊤) :
    (G ⊠ H).diam = max G.diam H.diam := by
  have heq : (G ⊠ H).ediam = ((max G.diam H.diam : ℕ) : ℕ∞) := by
    rw [ediam_strongProd, ← natCast_diam_eq_ediam_iff.mpr hG,
      ← natCast_diam_eq_ediam_iff.mpr hH, ← Nat.mono_cast.map_max]
  rw [diam, heq, ENat.toNat_natCast]

/-- Exact finite diameter of the strong product `G ⊠ H` of finite connected graphs. -/
theorem diam_strongProd_of_connected [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected) :
    (G ⊠ H).diam = max G.diam H.diam := by
  have : Nonempty V := hG.nonempty
  have : Nonempty W := hH.nonempty
  exact diam_strongProd (connected_iff_ediam_ne_top.mp hG) (connected_iff_ediam_ne_top.mp hH)

end BinaryMetric

/-! ### 3. Finite Indexed Strong-Product Metrics and Connectedness -/

section IndexedMetric

variable {ι : Type*} {V : ι → Type*}

/-- Coordinate walk projection from `PaperLib.SimpleGraph.piStrongProd G` onto factor `G i`,
collapsing stationary steps at coordinate `i`. -/
@[expose]
noncomputable def Walk.projPiStrongProd {G : ∀ i, SimpleGraph (V i)} (i : ι) :
    ∀ {x y : ∀ k, V k}, (piStrongProd G).Walk x y → (G i).Walk (x i) (y i)
  | _, _, .nil => .nil
  | x, _, .cons (v := z) hadj q => by
    classical
    exact if h : x i = z i then (Walk.projPiStrongProd i q).copy h.symm rfl
    else .cons ((piStrongProd_adj.mp hadj).2 i |>.resolve_left h) (Walk.projPiStrongProd i q)

/-- The coordinate projection of the trivial indexed strong-product walk is trivial. -/
@[simp]
theorem Walk.projPiStrongProd_nil {G : ∀ i, SimpleGraph (V i)} (i : ι) (x : ∀ k, V k) :
    Walk.projPiStrongProd i (.nil : (piStrongProd G).Walk x x) = .nil :=
  rfl

/-- Projecting a walk in `PaperLib.SimpleGraph.piStrongProd G` onto coordinate `i` does not
increase walk length. -/
theorem Walk.length_projPiStrongProd_le {G : ∀ i, SimpleGraph (V i)} (i : ι)
    {x y : ∀ k, V k} (w : (piStrongProd G).Walk x y) :
    (Walk.projPiStrongProd i w).length ≤ w.length := by
  classical
  induction w with
  | nil => simp
  | @cons x z y hadj q ih =>
    by_cases h : x i = z i <;> simp [Walk.projPiStrongProd, h] <;> omega

private def walkStepVert {α : Type*} {K : SimpleGraph α} {u v : α} : K.Walk u v → α
  | .nil => u
  | .cons (v := z) _ _ => z

private def walkStepTail {α : Type*} {K : SimpleGraph α} {u v : α} :
    (p : K.Walk u v) → K.Walk (walkStepVert p) v
  | .nil => .nil
  | .cons _ q => q

private lemma walkStepVert_eq_or_adj {α : Type*} {K : SimpleGraph α} {u v : α}
    (p : K.Walk u v) : u = walkStepVert p ∨ K.Adj u (walkStepVert p) := by
  cases p with
  | nil => exact Or.inl rfl
  | cons hadj _ => exact Or.inr hadj

private lemma length_walkStepTail_le {α : Type*} {K : SimpleGraph α} {u v : α}
    {p : K.Walk u v} {m : ℕ} (hp : p.length ≤ m + 1) : (walkStepTail p).length ≤ m := by
  cases p with
  | nil =>
    simp only [walkStepTail]
    exact Nat.zero_le m
  | cons _ q =>
    simp only [_root_.SimpleGraph.Walk.length_cons] at hp
    exact Nat.le_of_succ_le_succ hp

/-- Synchronized product-walk construction on `PaperLib.SimpleGraph.piStrongProd G`: given
coordinate walks `p i` of length at most `M`, constructs a walk in `piStrongProd G` of length at
most `M`. -/
theorem exists_walk_piStrongProd_of_le {G : ∀ i, SimpleGraph (V i)}
    {x y : ∀ i, V i} (p : ∀ i, (G i).Walk (x i) (y i)) (M : ℕ)
    (hM : ∀ i, (p i).length ≤ M) :
    ∃ w : (piStrongProd G).Walk x y, w.length ≤ M := by
  classical
  induction M generalizing x with
  | zero =>
    have hxy : x = y := funext fun i ↦
      _root_.SimpleGraph.Walk.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero (hM i))
    subst hxy
    exact ⟨.nil, le_rfl⟩
  | succ m ih =>
    let x' : ∀ i, V i := fun i ↦ walkStepVert (p i)
    let p' : ∀ i, (G i).Walk (x' i) (y i) := fun i ↦ walkStepTail (p i)
    obtain ⟨w', hw'⟩ := ih p' fun i ↦ length_walkStepTail_le (hM i)
    by_cases hxx' : x = x'
    · exact ⟨w'.copy hxx'.symm rfl, by simpa using hw'.trans (Nat.le_succ m)⟩
    · have hadj : (piStrongProd G).Adj x x' :=
        piStrongProd_adj.mpr ⟨hxx', fun i ↦ walkStepVert_eq_or_adj (p i)⟩
      exact ⟨.cons hadj w',
        by simpa [_root_.SimpleGraph.Walk.length_cons] using Nat.succ_le_succ hw'⟩

/-- Two tuples in a finite indexed strong product `PaperLib.SimpleGraph.piStrongProd G` are
reachable from each other if and only if their coordinates are reachable in every factor `G i`. -/
theorem reachable_piStrongProd_iff [Finite ι] {G : ∀ i, SimpleGraph (V i)} {x y : ∀ i, V i} :
    (piStrongProd G).Reachable x y ↔ ∀ i, (G i).Reachable (x i) (y i) := by
  refine ⟨fun ⟨w⟩ i ↦ ⟨Walk.projPiStrongProd i w⟩, fun hreach ↦ ?_⟩
  have := Fintype.ofFinite ι
  let p : ∀ i, (G i).Walk (x i) (y i) := fun i ↦ Classical.choice (hreach i)
  let M : ℕ := Finset.univ.sup fun i ↦ (p i).length
  obtain ⟨w, _⟩ := exists_walk_piStrongProd_of_le p M
    fun i ↦ Finset.le_sup (f := fun j ↦ (p j).length) (Finset.mem_univ i)
  exact ⟨w⟩

/-- Exact extended shortest-walk distance on a finite indexed strong product (without connectivity
assumptions): `(piStrongProd G).edist x y = ⨆ i, (G i).edist (x i) (y i)`. -/
theorem edist_piStrongProd [Finite ι] (G : ∀ i, SimpleGraph (V i)) (x y : ∀ i, V i) :
    (piStrongProd G).edist x y = ⨆ i, (G i).edist (x i) (y i) := by
  refine le_antisymm ?_ ?_
  · by_cases hreach : ∀ i, (G i).Reachable (x i) (y i)
    · by_cases hne : Nonempty ι
      · have := Fintype.ofFinite ι
        choose p hp using fun i ↦ (hreach i).exists_walk_length_eq_edist
        let M : ℕ := Finset.univ.sup fun i ↦ (p i).length
        obtain ⟨w, hw⟩ := exists_walk_piStrongProd_of_le p M
          fun i ↦ Finset.le_sup (f := fun j ↦ (p j).length) (Finset.mem_univ i)
        obtain ⟨i₀, -, hi₀⟩ :=
          Finset.univ.exists_mem_eq_sup Finset.univ_nonempty fun i ↦ (p i).length
        calc (piStrongProd G).edist x y
            ≤ (w.length : ℕ∞) := edist_le w
          _ ≤ (M : ℕ∞) := Nat.cast_le.mpr hw
          _ = ((p i₀).length : ℕ∞) := congrArg Nat.cast hi₀
          _ = (G i₀).edist (x i₀) (y i₀) := hp i₀
          _ ≤ ⨆ i, (G i).edist (x i) (y i) := le_iSup (fun i ↦ (G i).edist (x i) (y i)) i₀
      · have : IsEmpty ι := not_nonempty_iff.mp hne
        have hxy : x = y := funext isEmptyElim
        rw [hxy, edist_self]
        exact bot_le
    · push Not at hreach
      obtain ⟨i₀, hi₀⟩ := hreach
      have htop : (⨆ i, (G i).edist (x i) (y i)) = ⊤ :=
        eq_top_iff.mpr <| (edist_eq_top_of_not_reachable hi₀).symm.trans_le
          (le_iSup (fun i ↦ (G i).edist (x i) (y i)) i₀)
      rw [htop]
      exact le_top
  · refine iSup_le fun i ↦ ?_
    rw [edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨w, rfl⟩
    exact (edist_le (Walk.projPiStrongProd i w)).trans
      (Nat.cast_le.mpr (Walk.length_projPiStrongProd_le i w))

/-- Exact natural-number shortest-walk distance on a finite indexed strong product whenever every
coordinate pair is reachable. -/
theorem dist_piStrongProd_of_reachable [Finite ι] {G : ∀ i, SimpleGraph (V i)} {x y : ∀ i, V i}
    (hreach : ∀ i, (G i).Reachable (x i) (y i)) :
    (piStrongProd G).dist x y = ⨆ i, (G i).dist (x i) (y i) := by
  by_cases hne : Nonempty ι
  · refine le_antisymm ?_ ?_
    · refine (Nat.cast_le (α := ℕ∞)).mp ?_
      rw [(reachable_piStrongProd_iff.mpr hreach).coe_dist_eq_edist, edist_piStrongProd]
      refine iSup_le fun i ↦ ?_
      rw [← (hreach i).coe_dist_eq_edist]
      exact (Nat.cast_le (α := ℕ∞)).mpr
        (le_ciSup (Finite.bddAbove_range (fun j ↦ (G j).dist (x j) (y j))) i)
    · refine ciSup_le fun i ↦ ?_
      refine (Nat.cast_le (α := ℕ∞)).mp ?_
      rw [(hreach i).coe_dist_eq_edist,
        (reachable_piStrongProd_iff.mpr hreach).coe_dist_eq_edist, edist_piStrongProd]
      exact le_iSup (fun j ↦ (G j).edist (x j) (y j)) i
  · have h_empty : IsEmpty ι := not_nonempty_iff.mp hne
    have hxy : x = y := funext isEmptyElim
    rw [hxy, dist_self, iSup, Set.range_eq_empty, sSup_empty]
    rfl

/-- Exact natural-number shortest-walk distance on a finite indexed strong product of connected
graphs. -/
theorem dist_piStrongProd [Finite ι] {G : ∀ i, SimpleGraph (V i)} (hG : ∀ i, (G i).Connected)
    (x y : ∀ i, V i) :
    (piStrongProd G).dist x y = ⨆ i, (G i).dist (x i) (y i) :=
  dist_piStrongProd_of_reachable fun i ↦ hG i (x i) (y i)

/-- A finite indexed strong product of preconnected graphs is preconnected. -/
theorem Preconnected.piStrongProd [Finite ι] {G : ∀ i, SimpleGraph (V i)}
    (hG : ∀ i, (G i).Preconnected) : (piStrongProd G).Preconnected := fun x y ↦
  reachable_piStrongProd_iff.mpr fun i ↦ hG i (x i) (y i)

/-- A finite indexed strong product of connected graphs is connected. -/
theorem Connected.piStrongProd [Finite ι] {G : ∀ i, SimpleGraph (V i)}
    (hG : ∀ i, (G i).Connected) : (piStrongProd G).Connected :=
  have : Nonempty (∀ i, V i) := ⟨fun i ↦ Classical.choice (hG i).nonempty⟩
  ⟨Preconnected.piStrongProd fun i ↦ (hG i).preconnected⟩

/-- A finite indexed strong product `PaperLib.SimpleGraph.piStrongProd G` is connected if and only
if every factor `G i` is connected. -/
@[grind =]
theorem connected_piStrongProd_iff [Finite ι] {G : ∀ i, SimpleGraph (V i)} :
    (piStrongProd G).Connected ↔ ∀ i, (G i).Connected := by
  classical
  refine ⟨fun h i ↦ ?_, fun hG ↦ Connected.piStrongProd hG⟩
  obtain ⟨b⟩ := h.nonempty
  have : Nonempty (V i) := ⟨b i⟩
  refine ⟨fun u v ↦ ?_⟩
  have hreach := reachable_piStrongProd_iff.mp (h (Function.update b i u) (Function.update b i v)) i
  simpa using hreach

end IndexedMetric

/-! ### 4. King Grid Graphs (`pathGraph m ⊠ pathGraph n`) and Chessboard Isomorphism -/

section KingGrid

open Combinatorics.Chessboard

private lemma pathGraph_length_walk {N : ℕ} {i j : Fin N} (p : (pathGraph N).Walk i j) :
    (j : ℕ) - i + (i - j) ≤ p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [pathGraph_adj] at h
    rw [_root_.SimpleGraph.Walk.length_cons]
    omega

private lemma edist_pathGraph_add_le {N : ℕ} :
    ∀ (d : ℕ) (i : Fin N) (hi : i + d < N), (pathGraph N).edist i ⟨i + d, hi⟩ ≤ d
  | 0, i, _ => by simp
  | d + 1, i, hi => by
    have h1 := edist_pathGraph_add_le d i (by omega)
    have h2 : (pathGraph N).edist ⟨i + d, by omega⟩ ⟨i + (d + 1), hi⟩ ≤ 1 :=
      edist_le_one_iff_adj_or_eq.2 (.inl (pathGraph_adj.2 (.inl rfl)))
    calc (pathGraph N).edist i ⟨i + (d + 1), hi⟩
        ≤ (pathGraph N).edist i ⟨i + d, by omega⟩ +
          (pathGraph N).edist ⟨i + d, by omega⟩ ⟨i + (d + 1), hi⟩ := (pathGraph N).edist_triangle
      _ ≤ d + 1 := add_le_add h1 h2
      _ = ((d + 1 : ℕ) : ℕ∞) := by push_cast; rfl

private lemma edist_pathGraph_eq {N : ℕ} (i j : Fin N) :
    (pathGraph N).edist i j = ((j : ℕ) - i + (i - j) : ℕ) := by
  refine le_antisymm ?_ ?_
  · rcases le_total (i : ℕ) j with h | h
    · have hle := edist_pathGraph_add_le (j - i) i (by omega)
      have hj : (⟨i + (j - i), by omega⟩ : Fin N) = j := Fin.ext (by dsimp; omega)
      rw [hj] at hle
      rwa [show (j : ℕ) - i + (i - j) = j - i by omega]
    · have hle := edist_pathGraph_add_le (i - j) j (by omega)
      have hi : (⟨j + (i - j), by omega⟩ : Fin N) = i := Fin.ext (by dsimp; omega)
      rw [hi, edist_comm] at hle
      rwa [show (j : ℕ) - i + (i - j) = i - j by omega]
  · obtain ⟨p, hp⟩ := (preconnected_pathGraph N i j).exists_walk_length_eq_edist
    rw [← hp]
    exact_mod_cast pathGraph_length_walk p

private lemma ediam_pathGraph_eq (n : ℕ) : (pathGraph n).ediam = ((n - 1 : ℕ) : ℕ∞) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ediam_eq_zero_of_subsingleton
  · refine le_antisymm (ediam_le_of_edist_le fun u v ↦ ?_) ?_
    · rw [edist_pathGraph_eq, Nat.cast_le]
      omega
    · calc ((n - 1 : ℕ) : ℕ∞)
          = (pathGraph n).edist ⟨0, hn⟩ ⟨n - 1, by omega⟩ := by
            rw [edist_pathGraph_eq]
            simp
        _ ≤ (pathGraph n).ediam := edist_le_ediam

/-- The strong product `pathGraph m ⊠ pathGraph n` is preconnected for all `m, n : ℕ`. -/
theorem preconnected_pathGraph_strongProd (m n : ℕ) :
    (pathGraph m ⊠ pathGraph n).Preconnected :=
  Preconnected.strongProd (preconnected_pathGraph m) (preconnected_pathGraph n)

/-- The strong product `pathGraph m ⊠ pathGraph n` is connected whenever `m` and `n` are
nonzero. -/
theorem connected_pathGraph_strongProd {m n : ℕ} [NeZero m] [NeZero n] :
    (pathGraph m ⊠ pathGraph n).Connected :=
  Connected.strongProd (connected_pathGraph.mpr (NeZero.ne m))
    (connected_pathGraph.mpr (NeZero.ne n))

/-- The strong product `pathGraph m ⊠ pathGraph n` is connected whenever `0 < m` and `0 < n`. -/
theorem connected_pathGraph_strongProd_of_pos {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (pathGraph m ⊠ pathGraph n).Connected :=
  Connected.strongProd (connected_pathGraph.mpr hm.ne') (connected_pathGraph.mpr hn.ne')

-- `@[simp]` omitted: `simp` already simplifies `(pathGraph m ⊠ pathGraph n).edist u v`
-- via `edist_strongProd`.
/-- Exact extended Chebyshev distance on `pathGraph m ⊠ pathGraph n`. -/
theorem edist_pathGraph_strongProd {m n : ℕ} (u v : Fin m × Fin n) :
    (pathGraph m ⊠ pathGraph n).edist u v =
      (max (Int.natAbs ((u.1 : ℤ) - v.1)) (Int.natAbs ((u.2 : ℤ) - v.2)) : ℕ) := by
  rw [edist_strongProd, edist_pathGraph_eq, edist_pathGraph_eq, ← Nat.mono_cast.map_max]
  congr 1; omega

/-- Exact natural-number Chebyshev distance on `pathGraph m ⊠ pathGraph n`. -/
@[simp]
theorem dist_pathGraph_strongProd {m n : ℕ} (u v : Fin m × Fin n) :
    (pathGraph m ⊠ pathGraph n).dist u v =
      max (Int.natAbs ((u.1 : ℤ) - v.1)) (Int.natAbs ((u.2 : ℤ) - v.2)) := by
  change ((pathGraph m ⊠ pathGraph n).edist u v).toNat = _
  rw [edist_pathGraph_strongProd, ENat.toNat_natCast]

/-- Exact extended diameter of `pathGraph m ⊠ pathGraph n` for nonzero `m` and `n`. -/
theorem ediam_pathGraph_strongProd (m n : ℕ) [NeZero m] [NeZero n] :
    (pathGraph m ⊠ pathGraph n).ediam = ((max (m - 1) (n - 1) : ℕ) : ℕ∞) := by
  have hm : (pathGraph m).Connected := connected_pathGraph.mpr (NeZero.ne m)
  have hn : (pathGraph n).Connected := connected_pathGraph.mpr (NeZero.ne n)
  have : Nonempty (Fin m) := hm.nonempty
  have : Nonempty (Fin n) := hn.nonempty
  rw [ediam_strongProd, ediam_pathGraph_eq, ediam_pathGraph_eq, ← Nat.mono_cast.map_max]

/-- Exact finite diameter of `pathGraph m ⊠ pathGraph n` for nonzero `m` and `n`. -/
theorem diam_pathGraph_strongProd (m n : ℕ) [NeZero m] [NeZero n] :
    (pathGraph m ⊠ pathGraph n).diam = max (m - 1) (n - 1) := by
  rw [diam, ediam_pathGraph_strongProd, ENat.toNat_natCast]

private lemma eq_or_pathGraph_adj_iff_abs_sub_le_one {k : ℕ} (a b : Fin k) :
    a = b ∨ (pathGraph k).Adj a b ↔ |(a : ℤ) - (b : ℤ)| ≤ 1 := by
  rw [pathGraph_adj, Fin.ext_iff, abs_le]
  omega

/-- Canonical bundled graph isomorphism identifying the `m × n` king grid
`pathGraph m ⊠ pathGraph n` with `Combinatorics.Chessboard.kingGraph (rectBoard m n)`. -/
def pathGraphStrongProdIsoKingGraph (m n : ℕ) :
    pathGraph m ⊠ pathGraph n ≃g kingGraph (rectBoard m n) where
  toEquiv := (rectBoardEquivFin m n).symm
  map_rel_iff' {u v} := by
    rw [kingGraph_adj, kingAdj_def, strongProd_adj,
      eq_or_pathGraph_adj_iff_abs_sub_le_one u.1 v.1,
      eq_or_pathGraph_adj_iff_abs_sub_le_one u.2 v.2]
    simp only [rectBoardEquivFin_symm_apply, add_sub_add_right_eq_sub, ne_eq, Prod.ext_iff,
      Fin.ext_iff]
    omega

/-- Definitional identification of the underlying equivalence of
`PaperLib.SimpleGraph.pathGraphStrongProdIsoKingGraph`. -/
theorem pathGraphStrongProdIsoKingGraph_toEquiv (m n : ℕ) :
    (pathGraphStrongProdIsoKingGraph m n).toEquiv = (rectBoardEquivFin m n).symm := by
  rfl

@[simp, grind =]
theorem pathGraphStrongProdIsoKingGraph_apply {m n : ℕ} (w : Fin m × Fin n) :
    (pathGraphStrongProdIsoKingGraph m n w : ℤ × ℤ) = ((w.1 : ℤ) + 1, (w.2 : ℤ) + 1) := by
  rfl

@[simp, grind =]
theorem pathGraphStrongProdIsoKingGraph_symm_apply {m n : ℕ} (u : rectBoard m n) :
    (pathGraphStrongProdIsoKingGraph m n).symm u =
      (⟨(u.val.1 - 1).toNat, by have := mem_rectBoard_iff.mp u.property; omega⟩,
       ⟨(u.val.2 - 1).toNat, by have := mem_rectBoard_iff.mp u.property; omega⟩) := by
  rfl

/-- The rectangular chessboard king graph `kingGraph (rectBoard m n)` is connected whenever
`m` and `n` are nonzero. -/
theorem connected_kingGraph_rectBoard {m n : ℕ} [NeZero m] [NeZero n] :
    (kingGraph (rectBoard m n)).Connected := by
  have hc : (pathGraph m ⊠ pathGraph n).Connected := connected_pathGraph_strongProd
  have _ : Nonempty (rectBoard m n) :=
    hc.nonempty.map (pathGraphStrongProdIsoKingGraph m n)
  exact ⟨(pathGraphStrongProdIsoKingGraph m n).preconnected_iff.mp hc.preconnected⟩

/-- Exact extended Chebyshev distance on `Combinatorics.Chessboard.kingGraph (rectBoard m n)`. -/
theorem edist_kingGraph_rectBoard {m n : ℕ} (u v : rectBoard m n) :
    (kingGraph (rectBoard m n)).edist u v =
      (max (Int.natAbs (u.val.1 - v.val.1)) (Int.natAbs (u.val.2 - v.val.2)) : ℕ) := by
  let e := pathGraphStrongProdIsoKingGraph m n
  have hu : u = e (e.symm u) := (e.apply_symm_apply u).symm
  have hv : v = e (e.symm v) := (e.apply_symm_apply v).symm
  conv_lhs => rw [hu, hv, e.edist_eq, edist_pathGraph_strongProd]
  have h1 : (((e.symm u).1 : ℤ) - ((e.symm v).1 : ℤ)) = u.val.1 - v.val.1 := by
    have hu' := mem_rectBoard_iff.mp u.property
    have hv' := mem_rectBoard_iff.mp v.property
    simp only [e, pathGraphStrongProdIsoKingGraph_symm_apply]
    omega
  have h2 : (((e.symm u).2 : ℤ) - ((e.symm v).2 : ℤ)) = u.val.2 - v.val.2 := by
    have hu' := mem_rectBoard_iff.mp u.property
    have hv' := mem_rectBoard_iff.mp v.property
    simp only [e, pathGraphStrongProdIsoKingGraph_symm_apply]
    omega
  rw [h1, h2]

/-- Exact natural-number Chebyshev distance on
`Combinatorics.Chessboard.kingGraph (rectBoard m n)`. -/
theorem dist_kingGraph_rectBoard {m n : ℕ} (u v : rectBoard m n) :
    (kingGraph (rectBoard m n)).dist u v =
      max (Int.natAbs (u.val.1 - v.val.1)) (Int.natAbs (u.val.2 - v.val.2)) := by
  change ((kingGraph (rectBoard m n)).edist u v).toNat = _
  rw [edist_kingGraph_rectBoard, ENat.toNat_natCast]

private lemma iso_ediam_eq {α β : Type*} {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    (e : G₁ ≃g G₂) : G₁.ediam = G₂.ediam := by
  refine le_antisymm (ediam_le_of_edist_le fun x y ↦ ?_) (ediam_le_of_edist_le fun u v ↦ ?_)
  · rw [← e.edist_eq]
    exact edist_le_ediam
  · calc G₂.edist u v
        = G₂.edist (e (e.symm u)) (e (e.symm v)) := by simp
      _ = G₁.edist (e.symm u) (e.symm v) := e.edist_eq _ _
      _ ≤ G₁.ediam := edist_le_ediam

/-- Exact extended diameter of `Combinatorics.Chessboard.kingGraph (rectBoard m n)` for
nonzero `m` and `n`. -/
theorem ediam_kingGraph_rectBoard (m n : ℕ) [NeZero m] [NeZero n] :
    (kingGraph (rectBoard m n)).ediam = ((max (m - 1) (n - 1) : ℕ) : ℕ∞) := by
  rw [← iso_ediam_eq (pathGraphStrongProdIsoKingGraph m n), ediam_pathGraph_strongProd]

/-- Exact finite diameter of `Combinatorics.Chessboard.kingGraph (rectBoard m n)` for
nonzero `m` and `n`. -/
theorem diam_kingGraph_rectBoard (m n : ℕ) [NeZero m] [NeZero n] :
    (kingGraph (rectBoard m n)).diam = max (m - 1) (n - 1) := by
  rw [diam, ediam_kingGraph_rectBoard, ENat.toNat_natCast]

end KingGrid

/-! ### 5. Concrete Metric, Diameter, and Delayed-Walk Witnesses -/

section ConcreteMetricWitnesses

private lemma pathGraph_two_dist_0_1 : (pathGraph 2).dist 0 1 = 1 := by
  have he : (pathGraph 2).edist 0 1 = 1 :=
    edist_eq_one_iff_adj.mpr (by rw [pathGraph_adj]; decide)
  exact Nat.cast_injective (R := ℕ∞) <|
    ((connected_pathGraph.mpr (by decide) 0 1).coe_dist_eq_edist.trans he).trans Nat.cast_one.symm

private lemma pathGraph_three_dist_0_2 : (pathGraph 3).dist 0 2 = 2 := by
  have he : (pathGraph 3).edist 0 2 = 2 := edist_eq_two_iff.mpr
    ⟨by decide, fun h ↦ by rw [pathGraph_adj] at h; exact absurd h (by decide),
      ⟨1, by rw [mem_commonNeighbors, pathGraph_adj, pathGraph_adj]; decide⟩⟩
  exact Nat.cast_injective (R := ℕ∞) <|
    ((connected_pathGraph.mpr (by decide) 0 2).coe_dist_eq_edist.trans he).trans
      (Nat.cast_ofNat (R := ℕ∞)).symm

private lemma pathGraph_four_dist_0_3 : (pathGraph 4).dist 0 3 = 3 := by
  let w : (pathGraph 4).Walk 0 3 :=
    .cons (v := (1 : Fin 4)) (by rw [pathGraph_adj]; decide)
      (.cons (v := (2 : Fin 4)) (by rw [pathGraph_adj]; decide)
        (.cons (by rw [pathGraph_adj]; decide) .nil))
  have hle : (pathGraph 4).edist 0 3 ≤ 3 := by simpa [w] using edist_le w
  have hlt : 2 < (pathGraph 4).edist 0 3 := by
    rw [two_lt_edist_iff]
    refine ⟨by decide, fun h ↦ by rw [pathGraph_adj] at h; exact absurd h (by decide), ?_⟩
    ext x
    fin_cases x <;> simp [mem_commonNeighbors, pathGraph_adj]
  have he : (pathGraph 4).edist 0 3 = 3 := le_antisymm hle (Order.add_one_le_of_lt hlt)
  exact Nat.cast_injective (R := ℕ∞) <|
    ((connected_pathGraph.mpr (by decide) 0 3).coe_dist_eq_edist.trans he).trans
      (Nat.cast_ofNat (R := ℕ∞)).symm

/-- Concrete distance witness on `pathGraph 2 ⊠ pathGraph 3`:
`(pathGraph 2 ⊠ pathGraph 3).dist (0, 0) (1, 2) = max 1 2 = 2`. -/
theorem strongProd_pathGraph_two_three_dist :
    (pathGraph 2 ⊠ pathGraph 3).dist (0, 0) (1, 2) = 2 ∧
      (pathGraph 2 ⊠ pathGraph 3).edist (0, 0) (1, 2) = 2 := by
  have hdist : (pathGraph 2 ⊠ pathGraph 3).dist (0, 0) (1, 2) = 2 := by
    rw [dist_strongProd (connected_pathGraph.mpr (by decide))
      (connected_pathGraph.mpr (by decide)), pathGraph_two_dist_0_1, pathGraph_three_dist_0_2]
    rfl
  have hed : (pathGraph 2 ⊠ pathGraph 3).edist (0, 0) (1, 2) = 2 := by
    rw [← (connected_strongProd_iff.mpr ⟨connected_pathGraph.mpr (by decide),
      connected_pathGraph.mpr (by decide)⟩ (0, 0) (1, 2)).coe_dist_eq_edist, hdist]
    rfl
  exact ⟨hdist, hed⟩

/-- Concrete opposite-corner distance witness on `pathGraph 3 ⊠ pathGraph 4`:
`(pathGraph 3 ⊠ pathGraph 4).dist (0, 0) (2, 3) = max 2 3 = 3`. -/
theorem strongProd_pathGraph_three_four_dist :
    (pathGraph 3 ⊠ pathGraph 4).dist (0, 0) (2, 3) = 3 ∧
      (pathGraph 3 ⊠ pathGraph 4).edist (0, 0) (2, 3) = 3 := by
  have hdist : (pathGraph 3 ⊠ pathGraph 4).dist (0, 0) (2, 3) = 3 := by
    rw [dist_strongProd (connected_pathGraph.mpr (by decide))
      (connected_pathGraph.mpr (by decide)), pathGraph_three_dist_0_2, pathGraph_four_dist_0_3]
    rfl
  have hed : (pathGraph 3 ⊠ pathGraph 4).edist (0, 0) (2, 3) = 3 := by
    rw [← (connected_strongProd_iff.mpr ⟨connected_pathGraph.mpr (by decide),
      connected_pathGraph.mpr (by decide)⟩ (0, 0) (2, 3)).coe_dist_eq_edist, hdist]
    rfl
  exact ⟨hdist, hed⟩

/- Concrete delayed-final-step walk witness for `PaperLib.SimpleGraph.Walk.strongProdJoin`:
joining the length-`2` path `(0, 1, 2)` in `pathGraph 3` with the length-`3` path `(0, 1, 2, 3)`
in `pathGraph 4` produces a walk of length `3` whose internal vertices project strictly inside
`p.internalVertices` and `q.internalVertices` simultaneously. -/
example :
    let p : (pathGraph 3).Walk 0 2 :=
      .cons (v := (1 : Fin 3)) (by rw [pathGraph_adj]; decide)
        (.cons (by rw [pathGraph_adj]; decide) .nil)
    let q : (pathGraph 4).Walk 0 3 :=
      .cons (v := (1 : Fin 4)) (by rw [pathGraph_adj]; decide)
        (.cons (v := (2 : Fin 4)) (by rw [pathGraph_adj]; decide)
          (.cons (by rw [pathGraph_adj]; decide) .nil))
    (Walk.strongProdJoin p q).length = 3 ∧
      (Walk.strongProdJoin p q).internalVertices.map Prod.snd = q.internalVertices ∧
      ∀ x ∈ (Walk.strongProdJoin p q).internalVertices,
        x.1 ∈ p.internalVertices ∧ x.2 ∈ q.internalVertices := by
  intro p q
  refine ⟨by rw [Walk.length_strongProdJoin]; rfl,
    Walk.internalVertices_strongProdJoin_map_snd_of_le (by decide),
    Walk.mem_internalVertices_strongProdJoin (by decide) (by decide)⟩

/- Concrete finite indexed metric and connectedness witness on `Fin 3` for the family
`i ↦ pathGraph (i.1 + 2)` (`P₂`, `P₃`, `P₄`): the indexed strong product is connected and
has opposite-corner distance `⨆ i, dist = 3`. -/
example :
    let G : ∀ i : Fin 3, SimpleGraph (Fin (i.val + 2)) := fun i ↦ pathGraph (i.val + 2)
    (piStrongProd G).Connected ∧
      (piStrongProd G).dist (fun _ ↦ 0) (fun i ↦ ⟨i.val + 1, by omega⟩) = 3 := by
  intro G
  have hconn : ∀ i : Fin 3, (G i).Connected := fun i ↦ connected_pathGraph.mpr (by omega)
  refine ⟨connected_piStrongProd_iff.mpr hconn, ?_⟩
  rw [dist_piStrongProd hconn]
  have h0 : (G 0).dist 0 ⟨0 + 1, by omega⟩ = 1 := pathGraph_two_dist_0_1
  have h1 : (G 1).dist 0 ⟨1 + 1, by omega⟩ = 2 := pathGraph_three_dist_0_2
  have h2 : (G 2).dist 0 ⟨2 + 1, by omega⟩ = 3 := pathGraph_four_dist_0_3
  refine le_antisymm (ciSup_le fun i ↦ ?_) ?_
  · fin_cases i
    · change (G 0).dist 0 ⟨0 + 1, by omega⟩ ≤ 3
      rw [h0]
      decide
    · change (G 1).dist 0 ⟨1 + 1, by omega⟩ ≤ 3
      rw [h1]
      decide
    · change (G 2).dist 0 ⟨2 + 1, by omega⟩ ≤ 3
      rw [h2]
  · calc (3 : ℕ)
        = (G 2).dist 0 ⟨2 + 1, by omega⟩ := h2.symm
      _ ≤ ⨆ i : Fin 3, (G i).dist 0 ⟨i.val + 1, by omega⟩ :=
          le_ciSup
            (Finite.bddAbove_range (fun i : Fin 3 ↦ (G i).dist 0 ⟨i.val + 1, by omega⟩)) 2

/- Non-vacuity adjacency, non-adjacency, and diameter witness on `pathGraph 3 ⊠ pathGraph 4`, and
Chebyshev distance witness on `kingGraph (rectBoard 3 4)`. -/
example :
    (pathGraph 3 ⊠ pathGraph 4).Adj ((0 : Fin 3), (0 : Fin 4)) ((1 : Fin 3), (1 : Fin 4)) ∧
      ¬ (pathGraph 3 ⊠ pathGraph 4).Adj
          ((0 : Fin 3), (0 : Fin 4)) ((2 : Fin 3), (1 : Fin 4)) ∧
      (pathGraph 3 ⊠ pathGraph 4).diam = 3 ∧
      (Combinatorics.Chessboard.kingGraph (Combinatorics.Chessboard.rectBoard 3 4)).dist
          ⟨(1, 1), by rw [Combinatorics.Chessboard.mem_rectBoard_iff]; omega⟩
          ⟨(3, 4), by rw [Combinatorics.Chessboard.mem_rectBoard_iff]; omega⟩ = 3 := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · rw [diam_pathGraph_strongProd]
    decide
  · rw [dist_kingGraph_rectBoard]
    decide

/- Sharpness witness for `dist_strongProd_of_reachable`: when the left coordinates are unreachable
(`⊥` on `Fin 2`), the totalized `dist` in `(⊥ : SimpleGraph (Fin 2)) ⊠ pathGraph 3` is `0`,
strictly smaller than `max ((⊥ : SimpleGraph (Fin 2)).dist 0 1) ((pathGraph 3).dist 0 2) = 2`. -/
example :
    ((⊥ : SimpleGraph (Fin 2)) ⊠ pathGraph 3).dist ((0 : Fin 2), (0 : Fin 3))
        ((1 : Fin 2), (2 : Fin 3)) = 0 ∧
      max ((⊥ : SimpleGraph (Fin 2)).dist (0 : Fin 2) (1 : Fin 2))
          ((pathGraph 3).dist (0 : Fin 3) (2 : Fin 3)) = 2 := by
  refine ⟨?_, ?_⟩
  · apply dist_eq_zero_of_not_reachable
    rw [reachable_strongProd_iff]
    rintro ⟨⟨w⟩, -⟩
    cases w with
    | cons h _ => exact h
  · simp [dist_bot, pathGraph_three_dist_0_2]

/- Sharpness witness for `ediam_strongProd`: when the right factor is empty (`pathGraph 0`),
`(pathGraph 3 ⊠ pathGraph 0).ediam = 0 ≠ 2 = max (pathGraph 3).ediam (pathGraph 0).ediam`. -/
example :
    (pathGraph 3 ⊠ pathGraph 0).ediam = 0 ∧
      max (pathGraph 3).ediam (pathGraph 0).ediam = 2 := by
  refine ⟨ediam_eq_zero_of_subsingleton, ?_⟩
  rw [ediam_pathGraph_eq, ediam_pathGraph_eq]
  decide

end ConcreteMetricWitnesses

end PaperLib.SimpleGraph
