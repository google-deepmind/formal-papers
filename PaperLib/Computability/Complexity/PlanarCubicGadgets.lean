module

public import PaperLib.Computability.Complexity.PlanarThreeColoring.Templates
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Planar Cubic Tile Gadgets for Mohar's Vertex Cover Reduction

Formalizes the ten $66$-vertex planar subcubic tile templates (`idleTile`, `vertWire`, the four
ninety-degree turns `cornerNE`, `cornerES`, `cornerSW`, `cornerWN`, the polarity taps `tapPos`
and `tapNeg`, the `crossover` gadget, and the `clauseTile` junction) inside the integer box
$[1, 79]^2$, establishing their exact boundary-port valencies ($2$ on ports $0 \\ldots 7$ and $3$ on
interior vertices $8 \\ldots 65$), local straight-line planarity under arbitrary integer shifts,
connectedness and bipolar $st$-numbering certificates for punctured non-border port escape, and
exact clique-partition independent-set budgets ($26$ on `crossover` and $25$ on all other tiles)
with tight port-propagation soundness and completeness witnesses.

## Main declarations

- **Coordinates, edge lists, and tile graphs**:
  `Computability.pvcTileCoords`, `Computability.pvcTileCoords_ports`,
  `Computability.pvcTileCoords_interior_bounds`, `Computability.pvcTileCoords_box_bounds`,
  `Computability.pvcTileCoords_injective`, `Computability.pvcTileEdges`,
  `Computability.pvcTileAdjBool`, `Computability.pvcTileGraph`.
- **Exact valencies and shifted straight-line planarity**:
  `Computability.pvcTileGraph_not_adj_ports`, `Computability.pvcTileGraph_degree_port`,
  `Computability.pvcTileGraph_degree_interior`,
  `Computability.segment_intShift_pvcTileCoords_mem_openBox`,
  `Computability.pvcTileGraph_not_mem_segment_Ioo`,
  `Computability.pvcTileGraph_disjoint_segment_Ioo`.
- **Connectedness and punctured boundary-port escape**:
  `Computability.pvcTileGraph_connected`, `Computability.pvcCapEdge`,
  `Computability.pvcCappedTileGraph`,
  `Computability.pvcCappedTileGraph_exists_reachable_uncapped_port`.
- **Clique-partition independent-set budgets, soundness, and completeness**:
  `Computability.pvcTileBudget`, `Computability.pvcTileGraph_indep_card_le`,
  `Computability.pvcTightPortSound`, `Computability.pvcTileGraph_tight_port_sound`,
  `Computability.pvcPortSpecValid`, `Computability.exists_tight_indepSet_pvcTileGraph`.
-/

public section

namespace Computability

/-! ### Section 1: Coordinates, Edge Lists, and the 10 Planar Subcubic Tile Templates -/

section TileDefinitions

private def pvcSharedLoCoords : List (ℕ × ℕ) :=
  [(35,1),(45,1),(35,79),(45,79),(1,35),(1,45),(79,35),(79,45),(40,22),(40,58),(22,40),(58,40),
   (34,8),(38,8),(37,14),(34,72),(38,72),(37,66),(8,34),(8,38),(14,37),(72,34),(72,38),(66,37)]

private def pvcSharedHiCoords : List (ℕ × ℕ) :=
  [(43,18),(45,20),(44,9),(47,9),(43,62),(45,60),(44,71),(47,71),(18,43),(20,45),(9,44),(9,47),
   (62,43),(60,45),(71,44),(71,47)]

private def pvcCoreNatCoords : Fin 10 → List (ℕ × ℕ)
  | 0 => [(25,43),(27,48),(30,45),(32,53),(35,50),(37,55),(43,55),(48,53),(45,50),(53,48),(50,45),
    (55,43),(55,37),(53,32),(50,35),(48,27),(45,30),(43,25),(37,25),(25,38),(34,29),(31,26),
    (25,36),(27,29),(24,33),(28,33)]
  | 1 => [(43,47),(43,33),(54,43),(54,37),(47,46),(47,34),(50,42),(50,38),(37,25),(32,27),(35,30),
    (27,32),(30,35),(25,37),(23,42),(22,45),(27,43),(24,48),(29,46),(28,49),(31,52),(32,56),
    (34,51),(35,58),(37,53),(38,57)]
  | 2 => [(25,43),(27,48),(30,45),(32,53),(35,50),(37,55),(55,37),(53,32),(50,35),(48,27),(45,30),
    (43,25),(39,23),(36,22),(39,26),(34,24),(37,28),(34,27),(32,29),(24,38),(30,32),(28,29),
    (24,36),(25,31),(23,34),(27,34)]
  | 3 => [(43,55),(48,53),(45,50),(53,48),(50,45),(55,43),(37,25),(32,27),(35,30),(27,32),(30,35),
    (25,37),(23,41),(22,44),(26,41),(24,46),(28,43),(27,46),(29,48),(38,56),(32,50),(29,52),
    (36,56),(31,55),(34,57),(34,53)]
  | 4 => [(55,37),(53,32),(50,35),(48,27),(45,30),(43,25),(25,43),(27,48),(30,45),(32,53),(35,50),
    (37,55),(41,57),(44,58),(41,54),(46,56),(43,52),(46,53),(48,51),(56,42),(50,48),(52,51),
    (56,44),(55,49),(57,46),(53,46)]
  | 5 => [(37,25),(32,27),(35,30),(27,32),(30,35),(25,37),(43,55),(48,53),(45,50),(53,48),(50,45),
    (55,43),(57,39),(58,36),(54,39),(56,34),(52,37),(53,34),(51,32),(42,24),(48,30),(51,28),
    (44,24),(49,25),(46,23),(46,27)]
  | 6 => [(37,47),(37,33),(26,43),(26,37),(33,46),(33,34),(30,42),(30,38),(41,57),(44,59),(41,54),
    (46,58),(43,53),(46,55),(48,53),(51,54),(48,50),(53,52),(50,48),(53,49),(55,47),(58,46),
    (53,44),(59,44),(54,42),(57,41)]
  | 7 => [(37,33),(37,47),(26,37),(26,43),(33,34),(33,46),(30,38),(30,42),(41,23),(44,21),(41,26),
    (46,22),(43,27),(46,25),(48,27),(51,26),(48,30),(53,28),(50,32),(53,31),(55,33),(58,34),
    (53,36),(59,36),(54,38),(57,39)]
  | 8 => [(40,43),(40,37),(26,54),(28,52),(29,49),(31,51),(32,48),(34,46),(54,54),(52,52),(51,49),
    (49,51),(48,48),(46,46),(54,26),(52,28),(51,31),(49,29),(48,32),(46,34),(26,26),(28,28),
    (29,31),(31,29),(32,32),(34,34)]
  | 9 => [(32,36),(38,42),(38,30),(36,53),(36,50),(34,47),(38,47),(37,45),(25,42),(25,47),(29,43),
    (29,50),(33,46),(33,51),(43,55),(48,53),(45,50),(53,48),(50,45),(55,43),(55,37),(53,32),
    (50,35),(48,27),(45,30),(43,25)]

private def pvcNatCoords (tk : Fin 10) (i : ℕ) : ℕ × ℕ :=
  if i < 24 then pvcSharedLoCoords.getD i (0, 0)
  else if i < 50 then (pvcCoreNatCoords tk).getD (i - 24) (0, 0)
  else pvcSharedHiCoords.getD (i - 50) (0, 0)

private def toIntPt (p : ℕ × ℕ) : ℤ × ℤ := ((p.1 : ℤ), (p.2 : ℤ))

/-- Integer coordinates in $[1, 79]^2$ for vertex `s : Fin 66` of planar cubic tile template
`tk : Fin 10`. Boundary ports `0 .. 7` occupy fixed paired positions on the four sides of
$[1, 79]^2$, while interior vertices `8 .. 65` lie strictly inside $[2, 78]^2$. -/
def pvcTileCoords (tk : Fin 10) (s : Fin 66) : ℤ × ℤ :=
  toIntPt (pvcNatCoords tk s.val)

/-- Exact coordinates of the eight boundary ports `0 .. 7` across every tile template `tk`. -/
theorem pvcTileCoords_ports (tk : Fin 10) :
    pvcTileCoords tk 0 = (35, 1) ∧ pvcTileCoords tk 1 = (45, 1) ∧
    pvcTileCoords tk 2 = (35, 79) ∧ pvcTileCoords tk 3 = (45, 79) ∧
    pvcTileCoords tk 4 = (1, 35) ∧ pvcTileCoords tk 5 = (1, 45) ∧
    pvcTileCoords tk 6 = (79, 35) ∧ pvcTileCoords tk 7 = (79, 45) := by
  revert tk; decide

/-- Every interior vertex `s ≥ 8` of `pvcTileCoords tk` lies in the closed box `[2, 78]^2`. -/
theorem pvcTileCoords_interior_bounds (tk : Fin 10) {s : Fin 66} (hs : 8 ≤ s.val) :
    2 ≤ (pvcTileCoords tk s).1 ∧ (pvcTileCoords tk s).1 ≤ 78 ∧
    2 ≤ (pvcTileCoords tk s).2 ∧ (pvcTileCoords tk s).2 ≤ 78 := by
  have hcert : ∀ k : Fin 10,
      ((List.finRange 66).all fun v ↦
        !(decide (8 ≤ v.val)) ||
          (decide (2 ≤ (pvcNatCoords k v.val).1) && decide ((pvcNatCoords k v.val).1 ≤ 78) &&
           decide (2 ≤ (pvcNatCoords k v.val).2) && decide ((pvcNatCoords k v.val).2 ≤ 78))) =
        true := by decide
  have hv := List.all_eq_true.mp (hcert tk) s (List.mem_finRange s)
  simp only [hs, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  dsimp only [pvcTileCoords, toIntPt]
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3, by exact_mod_cast h4⟩

/-- Every vertex of `pvcTileCoords tk` lies in `[1, 79]^2`, and only the corresponding paired
boundary ports attain coordinates `1` or `79`. -/
theorem pvcTileCoords_box_bounds (tk : Fin 10) (s : Fin 66) :
    1 ≤ (pvcTileCoords tk s).1 ∧ (pvcTileCoords tk s).1 ≤ 79 ∧
    1 ≤ (pvcTileCoords tk s).2 ∧ (pvcTileCoords tk s).2 ≤ 79 ∧
    ((pvcTileCoords tk s).1 = 1 → s = 4 ∨ s = 5) ∧
    ((pvcTileCoords tk s).1 = 79 → s = 6 ∨ s = 7) ∧
    ((pvcTileCoords tk s).2 = 1 → s = 0 ∨ s = 1) ∧
    ((pvcTileCoords tk s).2 = 79 → s = 2 ∨ s = 3) := by
  by_cases hs8 : 8 ≤ s.val
  · obtain ⟨hx1, hx2, hy1, hy2⟩ := pvcTileCoords_interior_bounds tk hs8
    refine ⟨by omega, by omega, by omega, by omega,
      fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩
  · have hp := pvcTileCoords_ports tk
    have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 := by
      simp only [Fin.ext_iff]; change s.val = 0 ∨ s.val = 1 ∨ s.val = 2 ∨ s.val = 3 ∨
        s.val = 4 ∨ s.val = 5 ∨ s.val = 6 ∨ s.val = 7; omega
    rcases hs_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hp.1]; decide
    · rw [hp.2.1]; decide
    · rw [hp.2.2.1]; decide
    · rw [hp.2.2.2.1]; decide
    · rw [hp.2.2.2.2.1]; decide
    · rw [hp.2.2.2.2.2.1]; decide
    · rw [hp.2.2.2.2.2.2.1]; decide
    · rw [hp.2.2.2.2.2.2.2]; decide

private def listNodupBool66 {α : Type*} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.any (· == x)) && listNodupBool66 xs

private lemma nodup_of_listNodupBool66 {α : Type*} [DecidableEq α] :
    ∀ {l : List α}, listNodupBool66 l = true → l.Nodup
  | [], _ => List.nodup_nil
  | _ :: _, h => by
    simp only [listNodupBool66, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
      beq_iff_eq] at h
    exact List.nodup_cons.mpr ⟨fun hx ↦ h.1 _ hx rfl, nodup_of_listNodupBool66 h.2⟩

/-- For every template `tk : Fin 10`, all $66$ vertices have pairwise distinct coordinates. -/
theorem pvcTileCoords_injective (tk : Fin 10) : Function.Injective (pvcTileCoords tk) := by
  have hnodup : ∀ k : Fin 10,
      listNodupBool66 ((List.finRange 66).map fun s ↦ pvcNatCoords k s.val) = true := by decide
  have hinj := (List.nodup_map_iff_inj_on (List.nodup_finRange 66)).mp
    (nodup_of_listNodupBool66 (hnodup tk))
  intro u v heq
  have h1 : (pvcNatCoords tk u.val).1 = (pvcNatCoords tk v.val).1 :=
    Int.ofNat.inj (congrArg Prod.fst heq)
  have h2 : (pvcNatCoords tk u.val).2 = (pvcNatCoords tk v.val).2 :=
    Int.ofNat.inj (congrArg Prod.snd heq)
  exact hinj u (List.mem_finRange u) v (List.mem_finRange v) (Prod.ext h1 h2)

private def pvcSharedEdges : List (ℕ × ℕ) :=
  [(0,12),(0,13),(1,52),(1,53),(2,15),(2,16),(3,56),(3,57),(4,18),(4,19),(5,60),(5,61),(6,21),
   (6,22),(7,64),(7,65),(8,14),(8,50),(9,17),(9,54),(10,20),(10,58),(11,23),(11,62),(12,13),
   (12,14),(13,14),(15,16),(15,17),(16,17),(18,19),(18,20),(19,20),(21,22),(21,23),(22,23),(24,25),
   (30,31),(33,34),(33,35),(36,37),(39,40),(39,41),(44,45),(45,47),(46,48),(47,48),(48,49),(50,51),
   (50,52),(51,53),(52,53),(54,55),(54,56),(55,57),(56,57),(58,59),(58,60),(59,61),(60,61),(62,63),
   (62,64),(63,65),(64,65)]

private def pvcExtraEdges0 : List (ℕ × ℕ) := [(24,26),(25,26),(25,27),(26,28),(27,29),(28,29),
  (27,28),(9,29),(30,32),(31,32),(31,33),(32,34),(34,35),(11,36),(36,38),(37,38),(37,39),(38,40),
  (40,41),(8,42),(10,43),(42,44),(42,45),(43,44),(43,46),(46,49),(47,49),(41,51),(30,55),(24,59),
  (35,63)]
private def pvcExtraEdges1 : List (ℕ × ℕ) := [(11,27),(24,28),(25,29),(26,28),(26,30),(28,30),
  (27,29),(27,31),(29,31),(8,32),(32,33),(32,34),(34,36),(35,37),(35,36),(10,37),(38,39),(38,40),
  (40,42),(41,43),(42,43),(41,42),(43,44),(44,46),(45,46),(47,49),(9,49),(25,51),(24,55),(38,59),
  (26,63)]
private def pvcExtraEdges2 : List (ℕ × ℕ) := [(24,26),(25,26),(25,27),(26,28),(27,29),(28,29),
  (27,28),(9,29),(11,30),(30,32),(31,32),(31,33),(32,34),(34,35),(8,36),(36,38),(37,38),(37,39),
  (38,40),(40,41),(41,42),(10,43),(42,44),(42,45),(43,44),(43,46),(46,49),(47,49),(35,51),(24,59),
  (55,63)]
private def pvcExtraEdges3 : List (ℕ × ℕ) := [(24,26),(25,26),(25,27),(26,28),(27,29),(28,29),
  (27,28),(8,30),(30,32),(31,32),(31,33),(32,34),(34,35),(10,35),(36,38),(37,38),(37,39),(38,40),
  (40,41),(41,42),(9,43),(42,44),(42,45),(43,44),(43,46),(46,49),(47,49),(11,51),(24,55),(36,59),
  (29,63)]
private def pvcExtraEdges4 : List (ℕ × ℕ) := [(8,10),(11,24),(24,26),(25,26),(25,27),(26,28),
  (27,29),(28,29),(27,28),(30,32),(31,32),(31,33),(32,34),(34,35),(9,35),(36,38),(37,38),(37,39),
  (38,40),(40,41),(41,42),(42,44),(42,45),(43,44),(43,46),(46,49),(47,49),(29,51),(36,55),(30,59),
  (43,63)]
private def pvcExtraEdges5 : List (ℕ × ℕ) := [(8,24),(24,26),(25,26),(25,27),(26,28),(27,29),
  (28,29),(27,28),(10,29),(30,32),(31,32),(31,33),(32,34),(34,35),(11,36),(36,38),(37,38),(37,39),
  (38,40),(40,41),(41,42),(42,44),(42,45),(43,44),(43,46),(46,49),(47,49),(43,51),(30,55),(9,59),
  (35,63)]
private def pvcExtraEdges6 : List (ℕ × ℕ) := [(9,24),(8,25),(10,27),(24,28),(25,29),(26,28),
  (26,30),(28,30),(27,29),(27,31),(29,31),(32,33),(32,34),(34,36),(35,37),(35,36),(38,39),(38,40),
  (40,42),(41,43),(42,43),(41,42),(44,46),(45,46),(47,49),(37,38),(43,44),(11,51),(32,55),(26,59),
  (49,63)]
private def pvcExtraEdges7 : List (ℕ × ℕ) := [(8,24),(9,25),(10,26),(24,28),(25,29),(26,28),
  (26,30),(28,30),(27,29),(27,31),(29,31),(32,33),(32,34),(34,36),(35,37),(35,36),(38,39),(38,40),
  (40,42),(41,43),(42,43),(41,42),(44,46),(45,46),(47,49),(37,38),(43,44),(11,49),(32,51),(27,59),
  (55,63)]
private def pvcExtraEdges8 : List (ℕ × ℕ) := [(9,26),(26,27),(28,29),(27,28),(27,29),(28,30),
  (29,30),(24,31),(32,33),(34,35),(34,36),(35,36),(24,37),(11,38),(38,39),(40,41),(40,42),(41,42),
  (42,43),(25,43),(8,44),(10,44),(46,47),(45,46),(25,49),(31,37),(43,49),(38,51),(32,55),(26,59),
  (32,63)]
private def pvcExtraEdges9 : List (ℕ × ℕ) := [(25,26),(24,26),(10,24),(8,26),(9,27),(27,28),
  (29,30),(28,29),(28,30),(29,31),(25,31),(32,33),(32,34),(34,36),(35,37),(35,36),(27,37),(38,39),
  (38,40),(40,42),(41,43),(42,43),(41,42),(11,44),(44,46),(45,46),(47,49),(49,51),(38,55),(32,59),
  (43,63)]

private def pvcNatEdges : Fin 10 → List (ℕ × ℕ)
  | 0 => pvcSharedEdges ++ pvcExtraEdges0 | 1 => pvcSharedEdges ++ pvcExtraEdges1
  | 2 => pvcSharedEdges ++ pvcExtraEdges2 | 3 => pvcSharedEdges ++ pvcExtraEdges3
  | 4 => pvcSharedEdges ++ pvcExtraEdges4 | 5 => pvcSharedEdges ++ pvcExtraEdges5
  | 6 => pvcSharedEdges ++ pvcExtraEdges6 | 7 => pvcSharedEdges ++ pvcExtraEdges7
  | 8 => pvcSharedEdges ++ pvcExtraEdges8 | 9 => pvcSharedEdges ++ pvcExtraEdges9

/-- Explicit $95$-edge list on `Fin 66` for each of the ten planar subcubic tile templates:
`0` (`idleTile`), `1` (`vertWire`), `2..5` (`cornerNE`, `cornerES`, `cornerSW`, `cornerWN`),
`6` (`tapPos`), `7` (`tapNeg`), `8` (`crossover`), and `9` (`clauseTile`). -/
def pvcTileEdges (tk : Fin 10) : List (Fin 66 × Fin 66) :=
  (pvcNatEdges tk).map fun e ↦ (Fin.ofNat 66 e.1, Fin.ofNat 66 e.2)

/-- Computable symmetric loopless Boolean adjacency for tile template `tk : Fin 10`. -/
@[expose] def pvcTileAdjBool (tk : Fin 10) (u v : Fin 66) : Bool :=
  adjBoolOfEdgeList (pvcTileEdges tk) u v

lemma pvcTileAdjBool_def (tk : Fin 10) (u v : Fin 66) :
    pvcTileAdjBool tk u v = adjBoolOfEdgeList (pvcTileEdges tk) u v := rfl

@[simp, grind =]
theorem pvcTileAdjBool_eq_true_iff {tk : Fin 10} {u v : Fin 66} :
    pvcTileAdjBool tk u v = true ↔
      u ≠ v ∧ ((u, v) ∈ pvcTileEdges tk ∨ (v, u) ∈ pvcTileEdges tk) :=
  adjBoolOfEdgeList_eq_true_iff

/-- The `tk`-th $66$-vertex planar subcubic tile graph on `Fin 66`. -/
@[expose] def pvcTileGraph (tk : Fin 10) : SimpleGraph (Fin 66) :=
  graphOfEdgeList (pvcTileEdges tk)

lemma pvcTileGraph_def (tk : Fin 10) :
    pvcTileGraph tk = graphOfEdgeList (pvcTileEdges tk) := rfl

/-- Computable `DecidableRel` instance for `(pvcTileGraph tk).Adj`. -/
instance instDecidableRelPvcTileGraph (tk : Fin 10) : DecidableRel (pvcTileGraph tk).Adj :=
  instDecidableRelGraphOfEdgeList (pvcTileEdges tk)

@[simp, grind =]
theorem pvcTileGraph_adj {tk : Fin 10} {u v : Fin 66} :
    (pvcTileGraph tk).Adj u v ↔
      u ≠ v ∧ ((u, v) ∈ pvcTileEdges tk ∨ (v, u) ∈ pvcTileEdges tk) :=
  graphOfEdgeList_adj

theorem pvcTileAdjBool_eq_decide_adj (tk : Fin 10) (u v : Fin 66) :
    pvcTileAdjBool tk u v = decide ((pvcTileGraph tk).Adj u v) := by
  rw [Bool.eq_iff_iff, pvcTileAdjBool_eq_true_iff, decide_eq_true_eq, pvcTileGraph_adj]

end TileDefinitions

/-! ### Section 2: Exact Valencies and Shifted Straight-Line Planarity -/

section ValencyAndPlanarity

/-- No two boundary ports (`< 8`) are directly adjacent inside `pvcTileGraph tk`. -/
theorem pvcTileGraph_not_adj_ports (tk : Fin 10) {u v : Fin 66} (hu : u.val < 8) (hv : v.val < 8) :
    ¬ (pvcTileGraph tk).Adj u v := by
  have hcert : ∀ k : Fin 10,
      ((pvcTileEdges k).all fun e ↦ !(decide (e.1.val < 8) && decide (e.2.val < 8))) = true := by
    decide
  have hnot : ∀ {a b : Fin 66}, a.val < 8 → b.val < 8 → (a, b) ∉ pvcTileEdges tk :=
    fun ha hb hm ↦ by
      have h1 := List.all_eq_true.mp (hcert tk) _ hm
      simp [ha, hb] at h1
  intro hadj
  exact (pvcTileGraph_adj.mp hadj).2.elim (hnot hu hv) (hnot hv hu)

private def incNeighbors66 (edges : List (Fin 66 × Fin 66)) (v : Fin 66) : List (Fin 66) :=
  edges.filterMap fun e ↦
    if e.1 == v then some e.2 else if e.2 == v then some e.1 else none

private lemma pvcTileEdges_irrefl_and_deg :
    ∀ tk : Fin 10,
      ((pvcNatEdges tk).all fun e ↦ decide (e.1 < 66) && decide (e.2 < 66)) = true ∧
      ((pvcTileEdges tk).all fun e ↦ e.1 != e.2) = true ∧
      ((List.finRange 66).all fun v ↦
        listNodupBool66 (incNeighbors66 (pvcTileEdges tk) v) &&
        decide ((incNeighbors66 (pvcTileEdges tk) v).length =
          if v.val < 8 then 2 else 3)) = true := by decide

private lemma mem_pvcNatEdges_of_mem_pvcTileEdges {tk : Fin 10} {a b : Fin 66}
    (hm : (a, b) ∈ pvcTileEdges tk) : (a.val, b.val) ∈ pvcNatEdges tk := by
  obtain ⟨⟨x, y⟩, hxy, heq⟩ := List.mem_map.mp hm
  have hlt := List.all_eq_true.mp (pvcTileEdges_irrefl_and_deg tk).1 (x, y) hxy
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
  have ha : a.val = x := by
    have h1 := congrArg (fun p : Fin 66 × Fin 66 ↦ p.1.val) heq
    dsimp only [Fin.val_ofNat] at h1
    rw [Nat.mod_eq_of_lt hlt.1] at h1
    exact h1.symm
  have hb : b.val = y := by
    have h2 := congrArg (fun p : Fin 66 × Fin 66 ↦ p.2.val) heq
    dsimp only [Fin.val_ofNat] at h2
    rw [Nat.mod_eq_of_lt hlt.2] at h2
    exact h2.symm
  rwa [ha, hb]

private lemma degree_pvcTileGraph_eq_ite (tk : Fin 10) (v : Fin 66) :
    (pvcTileGraph tk).degree v = if v.val < 8 then 2 else 3 := by
  obtain ⟨_, hirr, hall⟩ := pvcTileEdges_irrefl_and_deg tk
  have hv := List.all_eq_true.mp hall v (List.mem_finRange v)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  have hset : (incNeighbors66 (pvcTileEdges tk) v).toFinset =
      (pvcTileGraph tk).neighborFinset v := by
    ext w
    simp only [List.mem_toFinset, incNeighbors66, List.mem_filterMap,
      SimpleGraph.mem_neighborFinset, pvcTileGraph_adj]
    constructor
    · rintro ⟨⟨a, b⟩, hm, hopt⟩
      have hne_ab : a ≠ b := by
        simpa [bne_iff_ne] using List.all_eq_true.mp hirr (a, b) hm
      by_cases hav : a == v
      · simp only [hav, ↓reduceIte, Option.some.injEq] at hopt
        have ha_eq : a = v := beq_iff_eq.mp hav
        subst ha_eq hopt
        exact ⟨hne_ab, Or.inl hm⟩
      · simp only [hav, Bool.false_eq_true, ↓reduceIte] at hopt
        by_cases hbv : b == v
        · simp only [hbv, ↓reduceIte, Option.some.injEq] at hopt
          have hb_eq : b = v := beq_iff_eq.mp hbv
          subst hb_eq hopt
          exact ⟨hne_ab.symm, Or.inr hm⟩
        · simp [hbv] at hopt
    · rintro ⟨hne, hm | hm⟩
      · exact ⟨(v, w), hm, by simp⟩
      · exact ⟨(w, v), hm, by simp [beq_false_of_ne hne.symm]⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hset,
    List.toFinset_card_of_nodup (nodup_of_listNodupBool66 hv.1), hv.2]

/-- Every boundary port `p < 8` has exact degree $2$ in `pvcTileGraph tk`. -/
theorem pvcTileGraph_degree_port (tk : Fin 10) {p : Fin 66} (hp : p.val < 8) :
    (pvcTileGraph tk).degree p = 2 := by
  rw [degree_pvcTileGraph_eq_ite]; simp [hp]

/-- Every interior vertex `i ≥ 8` has exact degree $3$ in `pvcTileGraph tk`. -/
theorem pvcTileGraph_degree_interior (tk : Fin 10) {i : Fin 66} (hi : 8 ≤ i.val) :
    (pvcTileGraph tk).degree i = 3 := by
  rw [degree_pvcTileGraph_eq_ite]
  have h : ¬ i.val < 8 := by omega
  simp [h]

private lemma segment_intPointToComplex_re_im' (p q : ℤ × ℤ) (t : unitInterval) :
    (_root_.Path.segment (intPointToComplex p) (intPointToComplex q) t).re =
        (p.1 : ℝ) + (t : ℝ) * ((q.1 : ℝ) - (p.1 : ℝ)) ∧
      (_root_.Path.segment (intPointToComplex p) (intPointToComplex q) t).im =
        (p.2 : ℝ) + (t : ℝ) * ((q.2 : ℝ) - (p.2 : ℝ)) := by
  rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, intPointToComplex_re, intPointToComplex_im,
    zero_mul, sub_zero, add_zero]
  constructor <;> ring

private lemma convex_strict_in_1_79 (d a b : ℤ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (ha1 : 1 ≤ a) (ha79 : a ≤ 79) (hb1 : 1 ≤ b) (hb79 : b ≤ 79)
    (hstrict : (2 ≤ a ∧ a ≤ 78) ∨ (2 ≤ b ∧ b ≤ 78)) :
    (d : ℝ) + 1 < (d : ℝ) + (a : ℝ) + t * ((d : ℝ) + (b : ℝ) - ((d : ℝ) + (a : ℝ))) ∧
      (d : ℝ) + (a : ℝ) + t * ((d : ℝ) + (b : ℝ) - ((d : ℝ) + (a : ℝ))) < (d : ℝ) + 79 := by
  have ha1R : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
  have ha79R : (a : ℝ) ≤ 79 := by exact_mod_cast ha79
  have hb1R : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
  have hb79R : (b : ℝ) ≤ 79 := by exact_mod_cast hb79
  rcases hstrict with ⟨h2, h78⟩ | ⟨h2, h78⟩
  · have h2R : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast h2
    have h78R : (a : ℝ) ≤ 78 := by exact_mod_cast h78
    constructor <;> nlinarith
  · have h2R : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast h2
    have h78R : (b : ℝ) ≤ 78 := by exact_mod_cast h78
    constructor <;> nlinarith

/-- For every edge `(a, b)` of `pvcTileGraph tk` and any integer shift `(dx, dy)`, the open segment
between the shifted placements of `a` and `b` lies strictly inside the open box
`(dx + 1, dx + 79) × (dy + 1, dy + 79)`. -/
theorem segment_intShift_pvcTileCoords_mem_openBox {tk : Fin 10} {dx dy : ℤ} {a b : Fin 66}
    (hab : (pvcTileGraph tk).Adj a b) {z : ℂ}
    (hz : z ∈
      _root_.Path.segment (intPointToComplex (intShift dx dy (pvcTileCoords tk a)))
        (intPointToComplex (intShift dx dy (pvcTileCoords tk b))) ''
        Set.Ioo (0 : unitInterval) 1) :
    (dx : ℝ) + 1 < z.re ∧ z.re < (dx : ℝ) + 79 ∧
      (dy : ℝ) + 1 < z.im ∧ z.im < (dy : ℝ) + 79 := by
  rcases hz with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have ha := pvcTileCoords_box_bounds tk a
  have hb := pvcTileCoords_box_bounds tk b
  have hint : 8 ≤ a.val ∨ 8 ≤ b.val := by
    by_contra h; push Not at h; exact pvcTileGraph_not_adj_ports tk h.1 h.2 hab
  have hstr_x : (2 ≤ (pvcTileCoords tk a).1 ∧ (pvcTileCoords tk a).1 ≤ 78) ∨
      (2 ≤ (pvcTileCoords tk b).1 ∧ (pvcTileCoords tk b).1 ≤ 78) :=
    hint.imp (fun h ↦ ⟨(pvcTileCoords_interior_bounds tk h).1,
      (pvcTileCoords_interior_bounds tk h).2.1⟩)
      (fun h ↦ ⟨(pvcTileCoords_interior_bounds tk h).1,
        (pvcTileCoords_interior_bounds tk h).2.1⟩)
  have hstr_y : (2 ≤ (pvcTileCoords tk a).2 ∧ (pvcTileCoords tk a).2 ≤ 78) ∨
      (2 ≤ (pvcTileCoords tk b).2 ∧ (pvcTileCoords tk b).2 ≤ 78) :=
    hint.imp (fun h ↦ ⟨(pvcTileCoords_interior_bounds tk h).2.2.1,
      (pvcTileCoords_interior_bounds tk h).2.2.2⟩)
      (fun h ↦ ⟨(pvcTileCoords_interior_bounds tk h).2.2.1,
        (pvcTileCoords_interior_bounds tk h).2.2.2⟩)
  obtain ⟨hre, him⟩ := segment_intPointToComplex_re_im'
    (intShift dx dy (pvcTileCoords tk a)) (intShift dx dy (pvcTileCoords tk b)) t
  simp only [intShift_fst, intShift_snd, Int.cast_add] at hre him
  obtain ⟨hx1, hx2⟩ := convex_strict_in_1_79 dx (pvcTileCoords tk a).1 (pvcTileCoords tk b).1
    ht0 ht1 ha.1 ha.2.1 hb.1 hb.2.1 hstr_x
  obtain ⟨hy1, hy2⟩ := convex_strict_in_1_79 dy (pvcTileCoords tk a).2 (pvcTileCoords tk b).2
    ht0 ht1 ha.2.2.1 ha.2.2.2.1 hb.2.2.1 hb.2.2.2.1 hstr_y
  rw [hre, him]
  exact ⟨hx1, hx2, hy1, hy2⟩

private def natAvoidsBox (u v w : ℕ × ℕ) : Bool :=
  (decide (w.1 < u.1) && decide (w.1 < v.1)) ||
  (decide (u.1 < w.1) && decide (v.1 < w.1)) ||
  (decide (w.2 < u.2) && decide (w.2 < v.2)) ||
  (decide (u.2 < w.2) && decide (v.2 < w.2))

private def natBoxesDisjoint (u₁ v₁ u₂ v₂ : ℕ × ℕ) : Bool :=
  (decide (u₁.1 < u₂.1) && decide (u₁.1 < v₂.1) && decide (v₁.1 < u₂.1) && decide (v₁.1 < v₂.1)) ||
  (decide (u₂.1 < u₁.1) && decide (u₂.1 < v₁.1) && decide (v₂.1 < u₁.1) && decide (v₂.1 < v₁.1)) ||
  (decide (u₁.2 < u₂.2) && decide (u₁.2 < v₂.2) && decide (v₁.2 < u₂.2) && decide (v₁.2 < v₂.2)) ||
  (decide (u₂.2 < u₁.2) && decide (u₂.2 < v₁.2) && decide (v₂.2 < u₁.2) && decide (v₂.2 < v₁.2))

private def canonNatEdge (e : ℕ × ℕ) : ℕ × ℕ :=
  if e.1 ≤ e.2 then e else (e.2, e.1)

private def canonLtNat (c₁ c₂ : ℕ × ℕ) : Bool :=
  decide (c₁.1 < c₂.1) || (c₁.1 == c₂.1 && decide (c₁.2 < c₂.2))

private lemma canonLtNat_or_symm {c₁ c₂ : ℕ × ℕ} (hne : c₁ ≠ c₂) :
    canonLtNat c₁ c₂ = true ∨ canonLtNat c₂ c₁ = true := by
  rcases c₁ with ⟨a₁, b₁⟩; rcases c₂ with ⟨a₂, b₂⟩
  simp only [canonLtNat, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  have hne' : a₁ ≠ a₂ ∨ b₁ ≠ b₂ := by
    by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
  omega

private def avoidNatCheck (coords : ℕ → ℕ × ℕ) (edges : List (ℕ × ℕ)) : Bool :=
  let pts := (List.range 66).map coords
  edges.all fun e ↦
    let u := coords e.1; let v := coords e.2
    pts.all fun w ↦
      natAvoidsBox u v w || vertexAvoidsOpenEdge (toIntPt u) (toIntPt v) (toIntPt w)

private def disjNatCheck (coords : ℕ → ℕ × ℕ) (edges : List (ℕ × ℕ)) : Bool :=
  let sc := edges.map fun e ↦ (canonNatEdge e, coords e.1, coords e.2)
  sc.all fun s1 ↦ sc.all fun s2 ↦
    !(canonLtNat s1.1 s2.1) ||
    natBoxesDisjoint s1.2.1 s1.2.2 s2.2.1 s2.2.2 ||
    edgesDisjointOpenInteriors (toIntPt s1.2.1) (toIntPt s1.2.2) (toIntPt s2.2.1) (toIntPt s2.2.2)

private lemma pvcAvoidNat_0 : avoidNatCheck (pvcNatCoords 0) (pvcNatEdges 0) = true := by decide
private lemma pvcDisjNat_0 : disjNatCheck (pvcNatCoords 0) (pvcNatEdges 0) = true := by decide
private lemma pvcAvoidNat_1 : avoidNatCheck (pvcNatCoords 1) (pvcNatEdges 1) = true := by decide
private lemma pvcDisjNat_1 : disjNatCheck (pvcNatCoords 1) (pvcNatEdges 1) = true := by decide
private lemma pvcAvoidNat_2 : avoidNatCheck (pvcNatCoords 2) (pvcNatEdges 2) = true := by decide
private lemma pvcDisjNat_2 : disjNatCheck (pvcNatCoords 2) (pvcNatEdges 2) = true := by decide
private lemma pvcAvoidNat_3 : avoidNatCheck (pvcNatCoords 3) (pvcNatEdges 3) = true := by decide
private lemma pvcDisjNat_3 : disjNatCheck (pvcNatCoords 3) (pvcNatEdges 3) = true := by decide
private lemma pvcAvoidNat_4 : avoidNatCheck (pvcNatCoords 4) (pvcNatEdges 4) = true := by decide
private lemma pvcDisjNat_4 : disjNatCheck (pvcNatCoords 4) (pvcNatEdges 4) = true := by decide
private lemma pvcAvoidNat_5 : avoidNatCheck (pvcNatCoords 5) (pvcNatEdges 5) = true := by decide
private lemma pvcDisjNat_5 : disjNatCheck (pvcNatCoords 5) (pvcNatEdges 5) = true := by decide
private lemma pvcAvoidNat_6 : avoidNatCheck (pvcNatCoords 6) (pvcNatEdges 6) = true := by decide
private lemma pvcDisjNat_6 : disjNatCheck (pvcNatCoords 6) (pvcNatEdges 6) = true := by decide
private lemma pvcAvoidNat_7 : avoidNatCheck (pvcNatCoords 7) (pvcNatEdges 7) = true := by decide
private lemma pvcDisjNat_7 : disjNatCheck (pvcNatCoords 7) (pvcNatEdges 7) = true := by decide
private lemma pvcAvoidNat_8 : avoidNatCheck (pvcNatCoords 8) (pvcNatEdges 8) = true := by decide
private lemma pvcDisjNat_8 : disjNatCheck (pvcNatCoords 8) (pvcNatEdges 8) = true := by decide
private lemma pvcAvoidNat_9 : avoidNatCheck (pvcNatCoords 9) (pvcNatEdges 9) = true := by decide
private lemma pvcDisjNat_9 : disjNatCheck (pvcNatCoords 9) (pvcNatEdges 9) = true := by decide

private lemma pvcAvoidNat_all : ∀ tk : Fin 10,
    avoidNatCheck (pvcNatCoords tk) (pvcNatEdges tk) = true
  | 0 => pvcAvoidNat_0 | 1 => pvcAvoidNat_1 | 2 => pvcAvoidNat_2 | 3 => pvcAvoidNat_3
  | 4 => pvcAvoidNat_4 | 5 => pvcAvoidNat_5 | 6 => pvcAvoidNat_6 | 7 => pvcAvoidNat_7
  | 8 => pvcAvoidNat_8 | 9 => pvcAvoidNat_9

private lemma pvcDisjNat_all : ∀ tk : Fin 10,
    disjNatCheck (pvcNatCoords tk) (pvcNatEdges tk) = true
  | 0 => pvcDisjNat_0 | 1 => pvcDisjNat_1 | 2 => pvcDisjNat_2 | 3 => pvcDisjNat_3
  | 4 => pvcDisjNat_4 | 5 => pvcDisjNat_5 | 6 => pvcDisjNat_6 | 7 => pvcDisjNat_7
  | 8 => pvcDisjNat_8 | 9 => pvcDisjNat_9

private lemma not_mem_segment_of_natAvoidsBox {u v w : ℕ × ℕ} (dx dy : ℤ)
    (h : natAvoidsBox u v w = true) :
    intPointToComplex (intShift dx dy (toIntPt w)) ∉
      _root_.Path.segment (intPointToComplex (intShift dx dy (toIntPt u)))
        (intPointToComplex (intShift dx dy (toIntPt v))) '' Set.Ioo (0 : unitInterval) 1 := by
  rintro ⟨t, ⟨ht0, ht1⟩, htw⟩
  have ht0' : (0 : ℝ) < (t : ℝ) := ht0
  have ht1' : (t : ℝ) < 1 := ht1
  have hre := congrArg Complex.re htw
  have him := congrArg Complex.im htw
  rw [(segment_intPointToComplex_re_im' _ _ t).1, intPointToComplex_re] at hre
  rw [(segment_intPointToComplex_re_im' _ _ t).2, intPointToComplex_im] at him
  simp only [intShift_fst, intShift_snd, toIntPt, Int.cast_add, Int.cast_natCast] at hre him
  simp only [natAvoidsBox, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩ <;>
    (have := Nat.cast_lt (α := ℝ).mpr h1; have := Nat.cast_lt (α := ℝ).mpr h2; nlinarith)

private lemma sep_lt_contradiction {a₁ b₁ a₂ b₂ s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (ht0 : 0 < t) (ht1 : t < 1) (h1 : a₁ < a₂) (h2 : a₁ < b₂) (h3 : b₁ < a₂) (h4 : b₁ < b₂)
    (heq : (1 - s) * a₁ + s * b₁ = (1 - t) * a₂ + t * b₂) : False := by
  have hlo : (1 - s) * a₁ + s * b₁ ≤ max a₁ b₁ := by
    have := le_max_left a₁ b₁; have := le_max_right a₁ b₁; nlinarith
  have hhi : min a₂ b₂ ≤ (1 - t) * a₂ + t * b₂ := by
    have := min_le_left a₂ b₂; have := min_le_right a₂ b₂; nlinarith
  have hlt : max a₁ b₁ < min a₂ b₂ := max_lt (lt_min h1 h2) (lt_min h3 h4)
  linarith

private lemma disjoint_segment_of_natBoxesDisjoint {u₁ v₁ u₂ v₂ : ℕ × ℕ} (dx dy : ℤ)
    (h : natBoxesDisjoint u₁ v₁ u₂ v₂ = true) :
    Disjoint
      (_root_.Path.segment (intPointToComplex (intShift dx dy (toIntPt u₁)))
        (intPointToComplex (intShift dx dy (toIntPt v₁))) '' Set.Ioo (0 : unitInterval) 1)
      (_root_.Path.segment (intPointToComplex (intShift dx dy (toIntPt u₂)))
        (intPointToComplex (intShift dx dy (toIntPt v₂))) '' Set.Ioo (0 : unitInterval) 1) := by
  refine Set.disjoint_left.mpr fun z ⟨s, ⟨hs0, hs1⟩, hzs⟩ ⟨t, ⟨ht0, ht1⟩, hzt⟩ ↦ ?_
  have hs0' : (0 : ℝ) < (s : ℝ) := hs0; have hs1' : (s : ℝ) < 1 := hs1
  have ht0' : (0 : ℝ) < (t : ℝ) := ht0; have ht1' : (t : ℝ) < 1 := ht1
  have hst := hzs.trans hzt.symm
  have hre := congrArg Complex.re hst; have him := congrArg Complex.im hst
  rw [(segment_intPointToComplex_re_im' _ _ s).1, (segment_intPointToComplex_re_im' _ _ t).1] at hre
  rw [(segment_intPointToComplex_re_im' _ _ s).2, (segment_intPointToComplex_re_im' _ _ t).2] at him
  simp only [intShift_fst, intShift_snd, toIntPt, Int.cast_add, Int.cast_natCast] at hre him
  have hre' : (1 - (s : ℝ)) * (u₁.1 : ℝ) + (s : ℝ) * (v₁.1 : ℝ) =
      (1 - (t : ℝ)) * (u₂.1 : ℝ) + (t : ℝ) * (v₂.1 : ℝ) := by linarith
  have him' : (1 - (s : ℝ)) * (u₁.2 : ℝ) + (s : ℝ) * (v₁.2 : ℝ) =
      (1 - (t : ℝ)) * (u₂.2 : ℝ) + (t : ℝ) * (v₂.2 : ℝ) := by linarith
  simp only [natBoxesDisjoint, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (((⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩) | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩) |
    ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩)
  · exact sep_lt_contradiction hs0' hs1' ht0' ht1' (Nat.cast_lt.mpr h1) (Nat.cast_lt.mpr h2)
      (Nat.cast_lt.mpr h3) (Nat.cast_lt.mpr h4) hre'
  · exact sep_lt_contradiction ht0' ht1' hs0' hs1' (Nat.cast_lt.mpr h1) (Nat.cast_lt.mpr h2)
      (Nat.cast_lt.mpr h3) (Nat.cast_lt.mpr h4) hre'.symm
  · exact sep_lt_contradiction hs0' hs1' ht0' ht1' (Nat.cast_lt.mpr h1) (Nat.cast_lt.mpr h2)
      (Nat.cast_lt.mpr h3) (Nat.cast_lt.mpr h4) him'
  · exact sep_lt_contradiction ht0' ht1' hs0' hs1' (Nat.cast_lt.mpr h1) (Nat.cast_lt.mpr h2)
      (Nat.cast_lt.mpr h3) (Nat.cast_lt.mpr h4) him'.symm

/-- In any shifted placement `intShift dx dy ∘ pvcTileCoords tk` of `pvcTileGraph tk`, no vertex of
the tile lies in the open line segment of any edge of the tile. -/
theorem pvcTileGraph_not_mem_segment_Ioo {tk : Fin 10} {a b : Fin 66}
    (hab : (pvcTileGraph tk).Adj a b) (w : Fin 66) (dx dy : ℤ) :
    intPointToComplex (intShift dx dy (pvcTileCoords tk w)) ∉
      _root_.Path.segment (intPointToComplex (intShift dx dy (pvcTileCoords tk a)))
        (intPointToComplex (intShift dx dy (pvcTileCoords tk b))) ''
        Set.Ioo (0 : unitInterval) 1 := by
  have hinj : ∀ {u v : Fin 66}, u ≠ v →
      intShift dx dy (pvcTileCoords tk u) ≠ intShift dx dy (pvcTileCoords tk v) :=
    fun hne heq ↦ hne (pvcTileCoords_injective tk (intShift_injective dx dy heq))
  have hdir : ∀ {u v : Fin 66}, u ≠ v → (u, v) ∈ pvcTileEdges tk →
      intPointToComplex (intShift dx dy (pvcTileCoords tk w)) ∉
        _root_.Path.segment (intPointToComplex (intShift dx dy (pvcTileCoords tk u)))
          (intPointToComplex (intShift dx dy (pvcTileCoords tk v))) ''
          Set.Ioo (0 : unitInterval) 1 := fun {u v} hne hm ↦ by
    have h1 := List.all_eq_true.mp (pvcAvoidNat_all tk) (u.val, v.val)
      (mem_pvcNatEdges_of_mem_pvcTileEdges hm)
    have h2 := List.all_eq_true.mp h1 (pvcNatCoords tk w.val)
      (List.mem_map_of_mem (List.mem_range.mpr w.isLt))
    rw [Bool.or_eq_true] at h2
    rcases h2 with hbox | havoid
    · exact not_mem_segment_of_natAvoidsBox dx dy hbox
    · refine not_mem_segment_Ioo_of_vertexAvoidsOpenEdge (hinj hne) ?_
      rw [vertexAvoidsOpenEdge_intShift]
      exact havoid
  rcases pvcTileGraph_adj.mp hab with ⟨hne, hm | hm⟩
  · exact hdir hne hm
  · rw [← segment_image_Ioo_symm]
    exact hdir hne.symm hm

private lemma sym2_eq_iff_canonNatEdge_eq (a₁ b₁ a₂ b₂ : Fin 66) :
    s(a₁, b₁) = s(a₂, b₂) ↔ canonNatEdge (a₁.val, b₁.val) = canonNatEdge (a₂.val, b₂.val) := by
  simp only [Sym2.eq_iff, canonNatEdge, Fin.ext_iff]
  split_ifs <;> simp only [Prod.mk.injEq] <;> omega

private lemma pvcTileEdges_oriented_disjoint {tk : Fin 10} {u₁ v₁ u₂ v₂ : Fin 66}
    (hne1 : u₁ ≠ v₁)
    (hm₁ : (u₁, v₁) ∈ pvcTileEdges tk) (hm₂ : (u₂, v₂) ∈ pvcTileEdges tk)
    (hcanon : canonLtNat (canonNatEdge (u₁.val, v₁.val)) (canonNatEdge (u₂.val, v₂.val)) = true)
    (dx dy : ℤ) :
    Disjoint
      (_root_.Path.segment (intPointToComplex (intShift dx dy (pvcTileCoords tk u₁)))
        (intPointToComplex (intShift dx dy (pvcTileCoords tk v₁))) ''
        Set.Ioo (0 : unitInterval) 1)
      (_root_.Path.segment (intPointToComplex (intShift dx dy (pvcTileCoords tk u₂)))
        (intPointToComplex (intShift dx dy (pvcTileCoords tk v₂))) ''
        Set.Ioo (0 : unitInterval) 1) := by
  have hinj : ∀ {u v : Fin 66}, u ≠ v →
      intShift dx dy (pvcTileCoords tk u) ≠ intShift dx dy (pvcTileCoords tk v) :=
    fun hne heq ↦ hne (pvcTileCoords_injective tk (intShift_injective dx dy heq))
  have hs₁ := List.mem_map_of_mem
    (f := fun e : ℕ × ℕ ↦ (canonNatEdge e, pvcNatCoords tk e.1, pvcNatCoords tk e.2))
    (mem_pvcNatEdges_of_mem_pvcTileEdges hm₁)
  have hs₂ := List.mem_map_of_mem
    (f := fun e : ℕ × ℕ ↦ (canonNatEdge e, pvcNatCoords tk e.1, pvcNatCoords tk e.2))
    (mem_pvcNatEdges_of_mem_pvcTileEdges hm₂)
  have hp := List.all_eq_true.mp (List.all_eq_true.mp (pvcDisjNat_all tk) _ hs₁) _ hs₂
  simp only [hcanon, Bool.not_true, Bool.false_or, Bool.or_eq_true] at hp
  rcases hp with hbox | hdisj
  · exact disjoint_segment_of_natBoxesDisjoint dx dy hbox
  · refine disjoint_segment_Ioo_of_edgesDisjointOpenInteriors (hinj hne1) ?_
    rw [edgesDisjointOpenInteriors_intShift]
    exact hdisj

/-- In any shifted placement `intShift dx dy ∘ pvcTileCoords tk`, distinct undirected edges of
`pvcTileGraph tk` have disjoint open line segments in `ℂ`. -/
theorem pvcTileGraph_disjoint_segment_Ioo {tk : Fin 10} {a₁ b₁ a₂ b₂ : Fin 66}
    (h₁ : (pvcTileGraph tk).Adj a₁ b₁) (h₂ : (pvcTileGraph tk).Adj a₂ b₂)
    (hne : s(a₁, b₁) ≠ s(a₂, b₂)) (dx dy : ℤ) :
    Disjoint
      (_root_.Path.segment (intPointToComplex (intShift dx dy (pvcTileCoords tk a₁)))
        (intPointToComplex (intShift dx dy (pvcTileCoords tk b₁))) ''
        Set.Ioo (0 : unitInterval) 1)
      (_root_.Path.segment (intPointToComplex (intShift dx dy (pvcTileCoords tk a₂)))
        (intPointToComplex (intShift dx dy (pvcTileCoords tk b₂))) ''
        Set.Ioo (0 : unitInterval) 1) := by
  rcases pvcTileGraph_adj.mp h₁ with ⟨hne₁, hm₁⟩
  rcases pvcTileGraph_adj.mp h₂ with ⟨hne₂, hm₂⟩
  have horient : ∀ {u₁ v₁ u₂ v₂ : Fin 66}, u₁ ≠ v₁ → u₂ ≠ v₂ →
      s(u₁, v₁) ≠ s(u₂, v₂) → (u₁, v₁) ∈ pvcTileEdges tk → (u₂, v₂) ∈ pvcTileEdges tk →
      Disjoint
        (_root_.Path.segment (intPointToComplex (intShift dx dy (pvcTileCoords tk u₁)))
          (intPointToComplex (intShift dx dy (pvcTileCoords tk v₁))) ''
          Set.Ioo (0 : unitInterval) 1)
        (_root_.Path.segment (intPointToComplex (intShift dx dy (pvcTileCoords tk u₂)))
          (intPointToComplex (intShift dx dy (pvcTileCoords tk v₂))) ''
          Set.Ioo (0 : unitInterval) 1) := fun {u₁ v₁ u₂ v₂} ha hb hsym hmA hmB ↦ by
    have hce : canonNatEdge (u₁.val, v₁.val) ≠ canonNatEdge (u₂.val, v₂.val) :=
      fun hc ↦ hsym ((sym2_eq_iff_canonNatEdge_eq u₁ v₁ u₂ v₂).mpr hc)
    rcases canonLtNat_or_symm hce with hlt | hlt
    · exact pvcTileEdges_oriented_disjoint ha hmA hmB hlt dx dy
    · exact (pvcTileEdges_oriented_disjoint hb hmB hmA hlt dx dy).symm
  rcases hm₁ with hm₁ | hm₁ <;> rcases hm₂ with hm₂ | hm₂
  · exact horient hne₁ hne₂ hne hm₁ hm₂
  · rw [segment_image_Ioo_symm (intPointToComplex (intShift dx dy (pvcTileCoords tk b₂)))
      (intPointToComplex (intShift dx dy (pvcTileCoords tk a₂)))]
    exact horient hne₁ hne₂.symm (fun h ↦ hne (h.trans Sym2.eq_swap)) hm₁ hm₂
  · rw [segment_image_Ioo_symm (intPointToComplex (intShift dx dy (pvcTileCoords tk b₁)))
      (intPointToComplex (intShift dx dy (pvcTileCoords tk a₁)))]
    exact horient hne₁.symm hne₂ (fun h ↦ hne (Sym2.eq_swap.trans h)) hm₁ hm₂
  · rw [segment_image_Ioo_symm (intPointToComplex (intShift dx dy (pvcTileCoords tk b₁)))
      (intPointToComplex (intShift dx dy (pvcTileCoords tk a₁))),
      segment_image_Ioo_symm (intPointToComplex (intShift dx dy (pvcTileCoords tk b₂)))
      (intPointToComplex (intShift dx dy (pvcTileCoords tk a₂)))]
    exact horient hne₁.symm hne₂.symm
      (fun h ↦ hne (Sym2.eq_swap.trans (h.trans Sym2.eq_swap))) hm₁ hm₂

end ValencyAndPlanarity

/-! ### Section 3: Connectedness and Bipolar $st$-Numbering Escape Certificates -/

section ConnectivityAndEscape

private def pvcConnOrder : Fin 10 → List (Fin 66)
  | 0 => [0,12,13,14,8,42,50,44,45,51,52,1,41,43,47,53,10,39,40,46,48,49,20,37,38,58,18,19,36,59,
    60,4,5,11,24,61,23,25,26,62,21,22,27,28,63,64,6,7,29,35,65,9,33,34,17,31,32,54,15,16,30,55,56,
    2,3,57]
  | 1 => [0,12,13,14,8,32,50,33,34,51,52,1,25,35,36,53,24,29,37,10,27,28,31,55,11,20,26,30,54,57,
    58,3,9,18,19,23,56,59,60,62,63,4,5,17,21,22,38,49,61,64,65,6,7,15,16,39,40,47,48,2,41,42,45,46,
    43,44]
  | 2 => [0,12,13,14,8,36,50,37,38,51,52,1,35,39,40,53,33,34,41,31,32,42,30,44,45,11,43,47,10,23,
    46,48,49,62,20,21,22,58,63,64,6,7,18,19,55,59,60,65,4,5,24,54,57,61,3,9,25,26,56,17,27,28,29,
    15,16,2]
  | 3 => [0,12,13,14,8,30,50,31,32,51,52,1,11,33,34,53,23,35,62,10,21,22,63,64,6,7,20,29,58,65,18,
    19,27,28,59,60,4,5,25,26,36,61,24,37,38,39,40,55,41,54,57,3,9,42,56,17,43,44,45,15,16,46,47,2,
    48,49]
  | 4 => [0,12,13,14,8,10,50,20,51,52,58,1,18,19,29,53,59,60,4,5,27,28,30,61,25,26,31,32,24,33,34,
    11,35,9,23,62,17,21,22,54,63,64,6,7,15,16,43,55,56,65,2,3,36,44,46,57,37,38,42,45,48,49,39,40,
    41,47]
  | 5 => [0,12,13,14,8,24,50,25,26,51,52,1,27,28,43,53,29,44,46,10,42,45,48,49,20,41,47,58,18,19,
    39,40,59,60,4,5,9,37,38,61,17,36,54,11,15,16,55,56,2,3,23,30,57,62,21,22,31,32,63,64,6,7,33,34,
    35,65]
  | 6 => [0,12,13,14,8,25,50,24,29,51,52,1,9,11,27,28,31,53,10,17,23,26,30,54,62,15,16,20,21,22,55,
    56,58,59,63,64,2,3,6,7,18,19,32,49,57,60,61,65,4,5,33,34,47,48,35,36,45,46,37,44,38,43,39,40,
    41,42]
  | 7 => [0,12,13,14,8,24,50,25,28,51,52,1,9,26,29,30,32,53,10,17,27,31,33,34,54,15,16,20,35,36,55,
    56,58,59,2,3,18,19,37,57,60,61,63,4,5,38,62,65,7,11,39,40,64,23,41,42,49,21,22,43,47,48,6,44,
    45,46]
  | 8 => [0,12,13,14,8,44,50,10,45,51,52,1,20,38,46,47,53,58,11,18,19,39,48,59,60,4,5,23,26,40,41,
    49,61,62,9,21,22,25,27,42,43,63,64,6,7,17,24,28,29,32,54,65,15,16,30,31,33,37,55,56,2,3,34,35,
    36,57]
  | 9 => [0,12,13,14,8,26,50,24,25,51,52,1,10,31,49,53,20,29,30,47,48,58,18,19,28,45,46,59,60,4,5,
    27,32,44,61,9,11,33,34,37,17,23,35,36,54,62,15,16,21,22,55,56,63,64,2,3,6,7,38,43,57,65,39,40,
    41,42]

private lemma mem_incNeighbors66_adj {edges : List (Fin 66 × Fin 66)}
    (hirr : (edges.all fun e ↦ e.1 != e.2) = true) {v w : Fin 66}
    (hw : w ∈ incNeighbors66 edges v) : (graphOfEdgeList edges).Adj v w := by
  simp only [incNeighbors66, List.mem_filterMap] at hw
  rcases hw with ⟨⟨a, b⟩, hm, hopt⟩
  have hne : a ≠ b := by simpa [bne_iff_ne] using List.all_eq_true.mp hirr (a, b) hm
  by_cases hav : a == v
  · simp only [hav, ↓reduceIte, Option.some.injEq] at hopt
    have ha_eq : a = v := beq_iff_eq.mp hav; subst ha_eq hopt
    exact graphOfEdgeList_adj.mpr ⟨hne, Or.inl hm⟩
  · simp only [hav, Bool.false_eq_true, ↓reduceIte] at hopt
    by_cases hbv : b == v
    · simp only [hbv, ↓reduceIte, Option.some.injEq] at hopt
      have hb_eq : b = v := beq_iff_eq.mp hbv; subst hb_eq hopt
      exact graphOfEdgeList_adj.mpr ⟨hne.symm, Or.inr hm⟩
    · simp [hbv] at hopt

private lemma pvcConn_cert :
    ∀ tk : Fin 10,
      let ord := pvcConnOrder tk
      ((List.finRange 66).all fun v ↦
        v == 0 ||
          ((incNeighbors66 (pvcTileEdges tk) v).any fun u ↦
            decide (ord.idxOf u < ord.idxOf v))) = true := by decide

/-- Every tile template `pvcTileGraph tk` (`tk : Fin 10`) is connected on `Fin 66`. -/
theorem pvcTileGraph_connected (tk : Fin 10) : (pvcTileGraph tk).Connected := by
  let ord := pvcConnOrder tk
  obtain ⟨_, hirr, _⟩ := pvcTileEdges_irrefl_and_deg tk
  have hreach0 : ∀ (d : ℕ) (v : Fin 66), ord.idxOf v = d →
      (pvcTileGraph tk).Reachable 0 v := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro v hd
      have hv := List.all_eq_true.mp (pvcConn_cert tk) v (List.mem_finRange v)
      simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, decide_eq_true_eq] at hv
      rcases hv with rfl | ⟨u, hu_nb, hlt⟩
      · exact SimpleGraph.Reachable.refl 0
      · rw [hd] at hlt
        have hadj : (pvcTileGraph tk).Adj v u := mem_incNeighbors66_adj hirr hu_nb
        exact (ih _ hlt u rfl).trans hadj.symm.reachable
  exact { preconnected := fun u v ↦ (hreach0 _ u rfl).symm.trans (hreach0 _ v rfl) }

/-- Boundary self-cap relation pairing `(2 * d, 2 * d + 1)` on sides `d : Fin 4` with
`caps d = true`. -/
@[expose] def pvcCapEdge (caps : Fin 4 → Bool) (u v : Fin 66) : Prop :=
  ∃ d : Fin 4, caps d = true ∧
    ((u.val = 2 * d.val ∧ v.val = 2 * d.val + 1) ∨ (u.val = 2 * d.val + 1 ∧ v.val = 2 * d.val))

lemma pvcCapEdge_def (caps : Fin 4 → Bool) (u v : Fin 66) :
    pvcCapEdge caps u v =
      (∃ d : Fin 4, caps d = true ∧
        ((u.val = 2 * d.val ∧ v.val = 2 * d.val + 1) ∨ (u.val = 2 * d.val + 1 ∧
            v.val = 2 * d.val))) := rfl

lemma pvcCapEdge_symm {caps : Fin 4 → Bool} {u v : Fin 66} (h : pvcCapEdge caps u v) :
    pvcCapEdge caps v u := by
  rcases h with ⟨d, hd, h1 | h2⟩
  · exact ⟨d, hd, Or.inr ⟨h1.2, h1.1⟩⟩
  · exact ⟨d, hd, Or.inl ⟨h2.2, h2.1⟩⟩

lemma pvcCapEdge_ne {caps : Fin 4 → Bool} {u v : Fin 66} (h : pvcCapEdge caps u v) :
    u ≠ v := by
  rcases h with ⟨d, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> intro rfl <;> omega

/-- Tile graph `pvcTileGraph tk` augmented with boundary self-cap edges on all sides `d : Fin 4`
satisfying `caps d = true`. -/
@[expose] def pvcCappedTileGraph (tk : Fin 10) (caps : Fin 4 → Bool) :
    SimpleGraph (Fin 66) where
  Adj u v := (pvcTileGraph tk).Adj u v ∨ pvcCapEdge caps u v
  symm := ⟨fun _ _ h ↦ h.imp SimpleGraph.Adj.symm pvcCapEdge_symm⟩
  loopless := ⟨fun _ h ↦ h.elim (SimpleGraph.Adj.ne · rfl) (pvcCapEdge_ne · rfl)⟩

@[simp, grind =]
theorem pvcCappedTileGraph_adj {tk : Fin 10} {caps : Fin 4 → Bool} {u v : Fin 66} :
    (pvcCappedTileGraph tk caps).Adj u v ↔ (pvcTileGraph tk).Adj u v ∨ pvcCapEdge caps u v :=
  Iff.rfl

private def supCaps (northEscape : Bool) (d : Fin 4) : Bool :=
  if northEscape then d != 1 else d != 0

private def supCapPairs (northEscape : Bool) : List (Fin 66 × Fin 66) :=
  if northEscape then [(0, 1), (4, 5), (6, 7)] else [(2, 3), (4, 5), (6, 7)]

private def supNeighbors (tk : Fin 10) (ne : Bool) (v : Fin 66) : List (Fin 66) :=
  incNeighbors66 (pvcTileEdges tk ++ supCapPairs ne) v

private lemma cap_of_mem_supCapPairs {ne : Bool} {a b : Fin 66} (hc : (a, b) ∈ supCapPairs ne) :
    pvcCapEdge (supCaps ne) a b := by
  cases ne <;> simp only [supCapPairs, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq] at hc <;>
    (rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | exact ⟨0, by decide, Or.inl ⟨rfl, rfl⟩⟩ | exact ⟨1, by decide, Or.inl ⟨rfl, rfl⟩⟩ |
        exact ⟨2, by decide, Or.inl ⟨rfl, rfl⟩⟩ | exact ⟨3, by decide, Or.inl ⟨rfl, rfl⟩⟩)

private lemma supAdj_of_mem_supNeighbors {tk : Fin 10} {ne : Bool} {v w : Fin 66}
    (hw : w ∈ supNeighbors tk ne v) :
    (pvcCappedTileGraph tk (supCaps ne)).Adj v w := by
  have hirr : ∀ (k : Fin 10) (b : Bool),
      ((pvcTileEdges k ++ supCapPairs b).all fun e ↦ e.1 != e.2) = true := by decide
  rcases graphOfEdgeList_adj.mp (mem_incNeighbors66_adj (hirr tk ne) hw) with ⟨hne, hm | hm⟩
  · exact (List.mem_append.mp hm).elim (fun ht ↦ Or.inl (pvcTileGraph_adj.mpr ⟨hne, Or.inl ht⟩))
      (fun hc ↦ Or.inr (cap_of_mem_supCapPairs hc))
  · exact (List.mem_append.mp hm).elim (fun ht ↦ Or.inl (pvcTileGraph_adj.mpr ⟨hne, Or.inr ht⟩))
      (fun hc ↦ Or.inr (pvcCapEdge_symm (cap_of_mem_supCapPairs hc)))

private def sPort (northEscape : Bool) : Fin 66 := if northEscape then 2 else 0
private def tPort (northEscape : Bool) : Fin 66 := if northEscape then 3 else 1

private def stOrder : Fin 10 → Bool → List (Fin 66)
  | 0, false => [0,13,12,14,8,50,42,44,45,47,49,48,46,43,10,58,20,18,19,4,5,60,61,59,24,25,27,26,
    28,29,9,17,16,15,2,3,56,57,54,55,30,32,34,31,33,35,63,65,64,7,6,21,22,23,62,11,36,37,39,38,40,
    41,51,53,52,1]
  | 0, true => [2,15,16,17,9,29,28,27,26,25,24,59,58,61,60,5,4,18,19,20,10,43,44,46,48,49,47,45,42,
    8,50,14,13,12,0,1,52,53,51,41,40,39,37,38,36,11,62,23,21,22,6,7,64,65,63,35,34,33,32,31,30,54,
    55,57,56,3]
  | 1, false => [0,13,12,14,8,32,33,35,34,36,37,10,58,20,18,19,4,5,60,61,59,38,40,42,39,41,43,44,
    45,47,46,48,49,9,17,16,15,2,3,56,57,54,55,24,28,26,63,65,64,7,6,21,22,23,62,11,27,30,31,29,25,
    51,50,52,53,1]
  | 1, true => [2,15,16,17,9,54,49,48,47,45,46,44,43,42,41,40,39,38,59,58,61,60,5,4,18,19,20,10,37,
    36,35,34,33,32,8,50,14,13,12,0,1,52,53,51,25,29,27,11,23,21,22,6,7,64,65,62,63,31,30,26,28,24,
    55,57,56,3]
  | 2, false => [0,13,12,14,8,50,36,37,39,38,40,41,42,44,45,47,49,48,46,43,10,58,20,18,19,4,5,60,
    61,59,24,25,27,26,28,29,9,17,16,15,2,3,56,57,54,55,63,65,64,7,6,21,22,23,62,11,30,32,34,31,33,
    35,51,53,52,1]
  | 2, true => [2,15,16,17,9,29,28,27,26,25,24,59,58,61,60,5,4,18,19,20,10,43,44,46,48,49,47,45,42,
    41,40,39,37,38,36,8,50,14,13,12,0,1,52,53,51,35,34,33,32,31,30,11,62,23,21,22,6,7,64,65,63,54,
    55,57,56,3]
  | 3, false => [0,13,12,14,8,50,30,32,34,31,33,35,10,58,20,18,19,4,5,60,61,59,36,37,39,38,40,41,
    42,44,45,47,49,48,46,43,9,17,16,15,2,3,56,57,54,55,24,25,27,26,28,29,63,65,64,7,6,21,22,23,62,
    11,51,53,52,1]
  | 3, true => [2,15,16,17,9,43,44,46,48,49,47,45,42,41,40,39,37,38,36,59,58,61,60,5,4,18,19,20,10,
    35,34,33,32,31,30,8,50,14,13,12,0,1,52,53,51,11,62,23,21,22,6,7,64,65,63,29,28,27,26,25,24,54,
    55,57,56,3]
  | 4, false => [0,13,12,14,8,50,10,58,20,18,19,4,5,60,61,59,30,32,34,31,33,35,9,17,16,15,2,3,56,
    57,54,55,36,37,39,38,40,41,42,44,45,47,49,48,46,43,63,65,64,7,6,21,22,23,62,11,24,25,27,26,28,
    29,51,53,52,1]
  | 4, true => [2,15,16,17,9,35,34,33,32,31,30,59,58,61,60,5,4,18,19,20,10,8,50,14,13,12,0,1,52,53,
    51,29,28,27,26,25,24,11,62,23,21,22,6,7,64,65,63,43,44,46,48,49,47,45,42,41,40,39,37,38,36,54,
    55,57,56,3]
  | 5, false => [0,13,12,14,8,24,25,27,26,28,29,10,58,20,18,19,4,5,60,61,59,9,17,16,15,2,3,56,57,
    54,55,30,32,34,31,33,35,63,65,64,7,6,21,22,23,62,11,36,37,39,38,40,41,42,44,45,47,49,48,46,43,
    51,50,52,53,1]
  | 5, true => [2,15,16,17,9,59,58,61,60,5,4,18,19,20,10,29,28,27,26,25,24,8,50,14,13,12,0,1,52,53,
    51,43,44,46,48,49,47,45,42,41,40,39,37,38,36,11,62,23,21,22,6,7,64,65,63,35,34,33,32,31,30,54,
    55,57,56,3]
  | 6, false => [0,13,12,14,8,25,29,27,10,58,20,19,18,4,5,60,61,59,31,30,26,28,24,9,17,16,15,2,3,
    56,57,54,55,32,33,35,34,36,37,38,40,42,39,41,43,44,45,47,46,48,49,63,65,64,7,6,21,22,23,62,11,
    51,50,52,53,1]
  | 6, true => [2,15,16,17,9,24,28,26,59,58,61,60,5,4,18,19,20,10,27,30,31,29,25,8,50,14,13,12,0,1,
    52,53,51,11,62,23,21,22,6,7,64,65,63,49,48,47,45,46,44,43,42,41,40,39,38,37,36,35,34,33,32,54,
    55,57,56,3]
  | 7, false => [0,13,12,14,8,24,28,26,10,58,20,18,19,4,5,60,61,59,27,30,31,29,25,9,17,16,15,2,3,
    56,57,54,55,63,65,64,7,6,21,22,23,62,11,49,48,47,45,46,44,43,42,41,40,39,38,37,36,35,34,33,32,
    51,50,52,53,1]
  | 7, true => [2,15,16,17,9,54,25,29,27,59,58,61,60,5,4,19,18,20,10,31,30,26,28,24,8,50,14,13,12,
    0,1,52,53,51,32,33,35,34,36,37,38,40,42,39,41,43,44,45,47,46,48,49,11,62,23,21,22,6,7,64,65,63,
    55,57,56,3]
  | 8, false => [0,13,12,14,8,50,44,10,58,20,19,18,4,5,60,61,59,26,27,28,29,30,31,24,25,37,36,35,
    34,33,9,17,16,15,2,3,56,57,54,55,32,63,65,64,62,7,6,21,22,23,11,45,46,47,48,49,43,42,41,40,39,
    38,51,53,52,1]
  | 8, true => [2,15,16,17,9,26,27,28,29,30,31,24,25,37,36,35,34,33,59,58,61,60,5,4,18,19,20,10,44,
    8,50,14,13,12,0,1,52,53,51,45,46,47,48,49,43,42,41,40,39,38,11,62,23,21,22,6,7,64,65,63,32,54,
    55,57,56,3]
  | 9, false => [0,13,12,14,8,50,26,24,10,58,20,18,19,4,5,60,61,59,32,33,35,34,36,37,25,31,30,29,
    28,27,9,17,16,15,2,3,56,57,54,55,38,40,42,39,41,43,63,65,64,7,6,21,22,23,62,11,44,45,47,46,48,
    49,51,53,52,1]
  | 9, true => [2,15,16,17,9,27,28,29,30,31,37,36,35,34,33,32,59,58,61,60,5,4,18,19,20,10,24,25,26,
    8,50,14,13,12,0,1,52,53,51,49,48,47,45,46,44,11,62,23,21,22,6,7,64,65,63,43,42,41,40,39,38,54,
    55,57,56,3]

private lemma stNumbering_cert :
    ∀ (tk : Fin 10) (ne : Bool),
      let ord := stOrder tk ne
      (ord.idxOf (sPort ne) == 0) = true ∧
      (ord.idxOf (tPort ne) == 65) = true ∧
      ((List.finRange 66).all fun v ↦
        let rkv := ord.idxOf v
        decide (rkv ≤ 65) &&
        (ord.getD rkv 0 == v) &&
        (v == sPort ne || v == tPort ne ||
          (((supNeighbors tk ne v).any fun w ↦ decide (ord.idxOf w < rkv)) &&
           ((supNeighbors tk ne v).any fun w ↦ decide (rkv < ord.idxOf w))))) = true := by
  decide

private lemma supCapped_exists_reachable_st (tk : Fin 10) (ne : Bool) (rem v : Fin 66)
    (hv : v ≠ rem) :
    ∃ (q : Fin 66) (hq_ne : q ≠ rem),
      (q = sPort ne ∨ q = tPort ne) ∧
        ((pvcCappedTileGraph tk (supCaps ne)).induce ({rem}ᶜ : Set (Fin 66))).Reachable
          ⟨v, hv⟩ ⟨q, hq_ne⟩ := by
  let ord := stOrder tk ne
  obtain ⟨hs0, ht65, hall⟩ := stNumbering_cert tk ne
  rw [beq_iff_eq] at hs0 ht65
  let rk : Fin 66 → ℕ := fun x ↦ ord.idxOf x
  have hv_all : ∀ x : Fin 66,
      rk x ≤ 65 ∧ ord.getD (rk x) 0 = x ∧
      (x = sPort ne ∨ x = tPort ne ∨
        ((∃ lo ∈ supNeighbors tk ne x, rk lo < rk x) ∧
         (∃ hi ∈ supNeighbors tk ne x, rk x < rk hi))) := fun x ↦ by
    have hx := List.all_eq_true.mp hall x (List.mem_finRange x)
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true,
      decide_eq_true_eq] at hx
    rcases hx with ⟨⟨hle, hord⟩, (hs | ht) | ⟨hlo, hhi⟩⟩
    · exact ⟨hle, hord, Or.inl hs⟩
    · exact ⟨hle, hord, Or.inr (Or.inl ht)⟩
    · exact ⟨hle, hord, Or.inr (Or.inr ⟨hlo, hhi⟩)⟩
  have hrk_inj : Function.Injective rk := fun x y hxy ↦ by
    have hx := (hv_all x).2.1; have hy := (hv_all y).2.1
    rw [← hx, ← hy, hxy]
  have hrk_ne : rk v ≠ rk rem := fun heq ↦ hv (hrk_inj heq)
  have hrk_s : rk (sPort ne) = 0 := hs0
  have hrk_t : rk (tPort ne) = 65 := ht65
  rcases lt_or_gt_of_ne hrk_ne with hlt | hgt
  · have hs_ne : sPort ne ≠ rem := fun heq ↦ by subst heq; omega
    have hdown : ∀ (k : ℕ) (u : Fin 66) (hu : u ≠ rem), rk u = k → k < rk rem →
        ((pvcCappedTileGraph tk (supCaps ne)).induce ({rem}ᶜ : Set (Fin 66))).Reachable
          ⟨u, hu⟩ ⟨sPort ne, hs_ne⟩ := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro u hu hk hk_lt
        rcases (hv_all u).2.2 with rfl | rfl | ⟨⟨lo, hloM, hloR⟩, _⟩
        · exact SimpleGraph.Reachable.refl _
        · exfalso; have hrem65 := (hv_all rem).1; omega
        · have hlo_lt : rk lo < k := hk ▸ hloR
          have hlo_ne : lo ≠ rem := fun heq ↦ by subst heq; omega
          have hadj : ((pvcCappedTileGraph tk (supCaps ne)).induce ({rem}ᶜ : Set (Fin 66))).Adj
              ⟨u, hu⟩ ⟨lo, hlo_ne⟩ := supAdj_of_mem_supNeighbors hloM
          exact hadj.reachable.trans (ih (rk lo) hlo_lt lo hlo_ne rfl (by omega))
    exact ⟨sPort ne, hs_ne, Or.inl rfl, hdown (rk v) v hv rfl hlt⟩
  · have ht_ne : tPort ne ≠ rem := fun heq ↦ by
      subst heq; have hv65 := (hv_all v).1; omega
    have hup : ∀ (m : ℕ) (u : Fin 66) (hu : u ≠ rem), 65 - rk u = m → rk rem < rk u →
        ((pvcCappedTileGraph tk (supCaps ne)).induce ({rem}ᶜ : Set (Fin 66))).Reachable
          ⟨u, hu⟩ ⟨tPort ne, ht_ne⟩ := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro u hu hm hm_gt
        rcases (hv_all u).2.2 with rfl | rfl | ⟨_, ⟨hi, hhiM, hhiR⟩⟩
        · exfalso; omega
        · exact SimpleGraph.Reachable.refl _
        · have hhi65 : rk hi ≤ 65 := (hv_all hi).1
          have hhi_m : 65 - rk hi < m := by omega
          have hhi_ne : hi ≠ rem := fun heq ↦ by subst heq; omega
          have hadj : ((pvcCappedTileGraph tk (supCaps ne)).induce ({rem}ᶜ : Set (Fin 66))).Adj
              ⟨u, hu⟩ ⟨hi, hhi_ne⟩ := supAdj_of_mem_supNeighbors hhiM
          exact hadj.reachable.trans (ih (65 - rk hi) hhi_m hi hhi_ne rfl (by omega))
    exact ⟨tPort ne, ht_ne, Or.inr rfl, hup (65 - rk v) v hv rfl hgt⟩

/-- **Punctured Non-Border Port Escape**: if at least one of the South (`0`) or North (`1`) sides is
uncapped (`caps 0 = false ∨ caps 1 = false`), then deleting any single vertex `rem : Fin 66` from
`pvcCappedTileGraph tk caps` leaves every remaining vertex `v ≠ rem` able to reach some surviving
boundary port `p` (`p.1 < 8`, `p ≠ rem`) whose side `⟨p.1 / 2, _⟩` is uncapped. -/
theorem pvcCappedTileGraph_exists_reachable_uncapped_port (tk : Fin 10) (caps : Fin 4 → Bool)
    (hSN : caps 0 = false ∨ caps 1 = false) (rem v : Fin 66) (hv : v ≠ rem) :
    ∃ (p : Fin 66) (hp_ne : p ≠ rem) (hp8 : p.val < 8),
      caps ⟨p.val / 2, by omega⟩ = false ∧
        ((pvcCappedTileGraph tk caps).induce ({rem}ᶜ : Set (Fin 66))).Reachable
          ⟨v, hv⟩ ⟨p, hp_ne⟩ := by
  let ne : Bool := if caps 0 = false then false else true
  obtain ⟨q, hq_ne, hq_st, ⟨W⟩⟩ := supCapped_exists_reachable_st tk ne rem v hv
  have hq8 : q.val < 8 := by
    rcases hq_st with rfl | rfl <;> (dsimp only [sPort, tPort]; split_ifs <;> decide)
  have hq_uncap : caps ⟨q.val / 2, by omega⟩ = false := by
    by_cases hc0 : caps 0 = false
    · have hne0 : ne = false := by simp [ne, hc0]
      rcases hq_st with rfl | rfl <;>
        (simp only [sPort, tPort, hne0, Bool.false_eq_true, ↓reduceIte]; exact hc0)
    · have hc1 : caps 1 = false := hSN.resolve_left hc0
      have hne1 : ne = true := by simp [ne, hc0]
      rcases hq_st with rfl | rfl <;>
        (simp only [sPort, tPort, hne1, ↓reduceIte]; exact hc1)
  have htrunc : ∀ {x y : ↑({rem}ᶜ : Set (Fin 66))}
      (_ : ((pvcCappedTileGraph tk (supCaps ne)).induce ({rem}ᶜ : Set (Fin 66))).Walk x y)
      (hy8 : y.val.val < 8) (_ : caps ⟨y.val.val / 2, by omega⟩ = false),
      ∃ (p : Fin 66) (hp_ne : p ≠ rem) (hp8 : p.val < 8),
        caps ⟨p.val / 2, by omega⟩ = false ∧
          ((pvcCappedTileGraph tk caps).induce ({rem}ᶜ : Set (Fin 66))).Reachable x ⟨p, hp_ne⟩ := by
    intro x y walk
    induction walk with
    | @nil u =>
      intro hy8 hyc
      exact ⟨u.val, u.property, hy8, hyc, SimpleGraph.Reachable.refl u⟩
    | @cons u w z hadj _ ih =>
      intro hz8 hzc
      obtain ⟨p, hp_ne, hp8, hpc, hreach⟩ := ih hz8 hzc
      change (pvcCappedTileGraph tk (supCaps ne)).Adj u.val w.val at hadj
      rcases hadj with htile | ⟨d, _, hpair⟩
      · have hadj' : ((pvcCappedTileGraph tk caps).induce ({rem}ᶜ : Set (Fin 66))).Adj u w :=
          Or.inl htile
        exact ⟨p, hp_ne, hp8, hpc, hadj'.reachable.trans hreach⟩
      · by_cases hcd : caps d = true
        · have hadj' : ((pvcCappedTileGraph tk caps).induce ({rem}ᶜ : Set (Fin 66))).Adj u w :=
            Or.inr ⟨d, hcd, hpair⟩
          exact ⟨p, hp_ne, hp8, hpc, hadj'.reachable.trans hreach⟩
        · have hcdf : caps d = false := Bool.eq_false_iff.mpr hcd
          have hd4 : d.val < 4 := d.isLt
          have hu8 : u.val.val < 8 := by rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
          have hud : (⟨u.val.val / 2, by omega⟩ : Fin 4) = d :=
            Fin.ext (by rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩ <;> dsimp only <;> omega)
          exact ⟨u.val, u.property, hu8, hud ▸ hcdf, SimpleGraph.Reachable.refl u⟩
  exact htrunc W hq8 hq_uncap

end ConnectivityAndEscape

/-! ### Section 4: Clique-Partition Independent-Set Budgets, Soundness, and Completeness -/

section CliquePartitionAndWitnesses

/-- Maximum independent-set cardinality inside `pvcTileGraph tk` ($26$ on `8` = `crossover`, and
$25$ on all other nine templates). -/
@[expose] def pvcTileBudget (tk : Fin 10) : ℕ :=
  if tk = 8 then 26 else 25

lemma pvcTileBudget_def (tk : Fin 10) :
    pvcTileBudget tk = if tk = 8 then 26 else 25 := rfl

@[simp, grind =]
theorem pvcTileBudget_eq_twentyFive_add (tk : Fin 10) :
    pvcTileBudget tk = 25 + if tk = 8 then 1 else 0 := by
  dsimp only [pvcTileBudget]; split_ifs <;> rfl

private def pvcSharedCliques : List (List (Fin 66)) :=
  [[0,12,13],[1,52,53],[2,15,16],[3,56,57],[4,18,19],[5,60,61],[6,21,22],[7,64,65],[8,14],[9,17],
   [10,20],[11,23],[50,51],[54,55],[58,59],[62,63]]

private def pvcExtraCliques : Fin 10 → List (List (Fin 66))
  | 0 => [[24,25,26],[27,28,29],[30,31,32],[33,34,35],[36,37,38],[39,40,41],[42,44,45],[43,46],
    [47,48,49]]
  | 1 => [[24,25],[26,28,30],[27,29,31],[32,33,34],[35,36,37],[38,39,40],[41,42,43],[44,45,46],
    [47,48,49]]
  | 2 => [[24,25,26],[27,28,29],[30,31,32],[33,34,35],[36,37,38],[39,40,41],[42,44,45],[43,46],
    [47,48,49]]
  | 3 => [[24,25,26],[27,28,29],[30,31,32],[33,34,35],[36,37,38],[39,40,41],[42,44,45],[43,46],
    [47,48,49]]
  | 4 => [[24,25,26],[27,28,29],[30,31,32],[33,34,35],[36,37,38],[39,40,41],[42,44,45],[43,46],
    [47,48,49]]
  | 5 => [[24,25,26],[27,28,29],[30,31,32],[33,34,35],[36,37,38],[39,40,41],[42,44,45],[43,46],
    [47,48,49]]
  | 6 => [[24,25],[26,28,30],[27,29,31],[32,33,34],[35,36,37],[38,39,40],[41,42,43],[44,45,46],
    [47,48,49]]
  | 7 => [[24,25],[26,28,30],[27,29,31],[32,33,34],[35,36,37],[38,39,40],[41,42,43],[44,45,46],
    [47,48,49]]
  | 8 => [[26,27],[28,29,30],[32,33],[34,35,36],[38,39],[40,41,42],[44,45],[46,47,48],[24,31,37],
    [25,43,49]]
  | 9 => [[24,25,26],[27,28],[29,30,31],[32,33,34],[35,36,37],[38,39,40],[41,42,43],[44,45,46],
    [47,48,49]]

private def pvcTileCliques (tk : Fin 10) : List (List (Fin 66)) :=
  pvcSharedCliques ++ pvcExtraCliques tk

private lemma pvcTileCliques_cert :
    ∀ tk : Fin 10,
      ((pvcTileCliques tk).length == pvcTileBudget tk) = true ∧
      ((List.finRange 66).all fun v ↦ (pvcTileCliques tk).any fun C ↦ C.elem v) = true ∧
      ((pvcTileCliques tk).all fun C ↦
        C.all fun u ↦ C.all fun v ↦ u == v || pvcTileAdjBool tk u v) = true := by decide

private def unionInter66 (S : Finset (Fin 66)) (L : List (List (Fin 66))) : Finset (Fin 66) :=
  L.foldr (fun C acc ↦ (S ∩ C.toFinset) ∪ acc) ∅

private lemma card_inter_clique_le_one {tk : Fin 10} {S : Finset (Fin 66)}
    (hS : (pvcTileGraph tk).IsIndepSet (S : Set (Fin 66))) {C : List (Fin 66)}
    (hC : C ∈ pvcTileCliques tk) : (S ∩ C.toFinset).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun u hu v hv ↦ ?_
  rw [Finset.mem_inter, List.mem_toFinset] at hu hv
  by_contra hne
  have hclq := List.all_eq_true.mp (pvcTileCliques_cert tk).2.2 C hC
  have huv := List.all_eq_true.mp (List.all_eq_true.mp hclq u hu.2) v hv.2
  simp only [beq_false_of_ne hne, Bool.false_or, pvcTileAdjBool_eq_decide_adj,
    decide_eq_true_eq] at huv
  exact hS hu.1 hv.1 hne huv

private lemma unionInter66_cons (S : Finset (Fin 66)) (C : List (Fin 66))
    (Cs : List (List (Fin 66))) :
    unionInter66 S (C :: Cs) = (S ∩ C.toFinset) ∪ unionInter66 S Cs := rfl

private lemma card_unionInter66_le (S : Finset (Fin 66)) :
    ∀ (L : List (List (Fin 66))), (∀ C ∈ L, (S ∩ C.toFinset).card ≤ 1) →
      (unionInter66 S L).card ≤ L.length
  | [], _ => by simp [unionInter66]
  | C :: Cs, hle => by
    have h1 := hle C List.mem_cons_self
    have h2 := card_unionInter66_le S Cs (fun D hD ↦ hle D (List.mem_cons_of_mem C hD))
    rw [unionInter66_cons, List.length_cons]
    exact le_trans (Finset.card_union_le _ _) (by omega)

private lemma card_unionInter66_lt_of_empty (S : Finset (Fin 66)) :
    ∀ (L : List (List (Fin 66))), (∀ C ∈ L, (S ∩ C.toFinset).card ≤ 1) →
      (∃ C ∈ L, S ∩ C.toFinset = ∅) → (unionInter66 S L).card + 1 ≤ L.length
  | [], _, ⟨_, hmem, _⟩ => nomatch hmem
  | C :: Cs, hle, ⟨D, hD, hemp⟩ => by
    rw [unionInter66_cons, List.length_cons]
    rcases List.mem_cons.mp hD with rfl | hDCs
    · have h0 : (S ∩ D.toFinset).card = 0 := by simp [hemp]
      have h2 := card_unionInter66_le S Cs (fun E hE ↦ hle E (List.mem_cons_of_mem D hE))
      have hu := Finset.card_union_le (S ∩ D.toFinset) (unionInter66 S Cs)
      omega
    · have h1 := hle C List.mem_cons_self
      have h2 := card_unionInter66_lt_of_empty S Cs
        (fun E hE ↦ hle E (List.mem_cons_of_mem C hE)) ⟨D, hDCs, hemp⟩
      have hu := Finset.card_union_le (S ∩ C.toFinset) (unionInter66 S Cs)
      omega

private lemma subset_unionInter66_cliques (tk : Fin 10) (S : Finset (Fin 66)) :
    S ⊆ unionInter66 S (pvcTileCliques tk) := by
  intro v hv
  have hcov := List.all_eq_true.mp (pvcTileCliques_cert tk).2.1 v (List.mem_finRange v)
  rw [List.any_eq_true] at hcov
  rcases hcov with ⟨C, hC, hvC⟩
  have hmem : ∀ (L : List (List (Fin 66))), C ∈ L → v ∈ unionInter66 S L := by
    intro L hCL
    induction L with
    | nil => nomatch hCL
    | cons D Ds ih =>
      dsimp only [unionInter66, List.foldr_cons]
      rcases List.mem_cons.mp hCL with rfl | hCDs
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv,
          List.mem_toFinset.mpr (List.mem_of_elem_eq_true hvC)⟩)
      · exact Finset.mem_union_right _ (ih hCDs)
  exact hmem (pvcTileCliques tk) hC

/-- **Clique-Partition Upper Bound**: every independent set `S` in `pvcTileGraph tk` has cardinality
at most `pvcTileBudget tk`. -/
theorem pvcTileGraph_indep_card_le (tk : Fin 10) (S : Finset (Fin 66))
    (hS : (pvcTileGraph tk).IsIndepSet (S : Set (Fin 66))) :
    S.card ≤ pvcTileBudget tk := by
  have hlen : (pvcTileCliques tk).length = pvcTileBudget tk :=
    beq_iff_eq.mp (pvcTileCliques_cert tk).1
  rw [← hlen]
  exact le_trans (Finset.card_le_card (subset_unionInter66_cliques tk S))
    (card_unionInter66_le S (pvcTileCliques tk) fun _ hC ↦ card_inter_clique_le_one hS hC)

private lemma exists_mem_clique_of_tight {tk : Fin 10} {S : Finset (Fin 66)}
    (hS : (pvcTileGraph tk).IsIndepSet (S : Set (Fin 66))) (hcard : S.card = pvcTileBudget tk)
    {C : List (Fin 66)} (hC : C ∈ pvcTileCliques tk) : ∃ u ∈ C, u ∈ S := by
  have hlen : (pvcTileCliques tk).length = pvcTileBudget tk :=
    beq_iff_eq.mp (pvcTileCliques_cert tk).1
  by_contra hno
  push Not at hno
  have hemp : S ∩ C.toFinset = ∅ := by
    ext x; simp only [Finset.mem_inter, List.mem_toFinset, Finset.notMem_empty, iff_false, not_and]
    exact fun hxS hxC ↦ hno x hxC hxS
  have hlt := card_unionInter66_lt_of_empty S (pvcTileCliques tk)
    (fun _ hD ↦ card_inter_clique_le_one hS hD) ⟨C, hC, hemp⟩
  have hge := Finset.card_le_card (subset_unionInter66_cliques tk S)
  omega

private def applyTraceSteps (tk : Fin 10) (forb : List (Fin 66)) :
    List (ℕ × Fin 66) → Option (List (Fin 66))
  | [] => some forb
  | (ci, w) :: rest =>
    let C := (pvcTileCliques tk).getD ci []
    if decide (ci < (pvcTileCliques tk).length) &&
        ((C.filter fun u ↦ !forb.elem u).all fun u ↦ pvcTileAdjBool tk u w) then
      applyTraceSteps tk (w :: forb) rest
    else none

private def traceRefutes (tk : Fin 10) (forbInit : List (Fin 66))
    (steps : List (ℕ × Fin 66)) (ciFin : ℕ) : Bool :=
  match applyTraceSteps tk forbInit steps with
  | none => false
  | some forbFin =>
    decide (ciFin < (pvcTileCliques tk).length) &&
      ((pvcTileCliques tk).getD ciFin []).all fun u ↦ forbFin.elem u

private lemma getD_mem_of_lt {α : Type*} (L : List α) (d : α) {i : ℕ} (hi : i < L.length) :
    L.getD i d ∈ L := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

private lemma not_tight_of_traceRefutes {tk : Fin 10} {S : Finset (Fin 66)}
    (hS : (pvcTileGraph tk).IsIndepSet (S : Set (Fin 66))) (hcard : S.card = pvcTileBudget tk)
    {forbInit : List (Fin 66)} (hinit : ∀ v ∈ forbInit, v ∉ S)
    {steps : List (ℕ × Fin 66)} {ciFin : ℕ}
    (href : traceRefutes tk forbInit steps ciFin = true) : False := by
  have hstep : ∀ (st : List (ℕ × Fin 66)) (fb fbFin : List (Fin 66)),
      applyTraceSteps tk fb st = some fbFin → (∀ v ∈ fb, v ∉ S) → ∀ v ∈ fbFin, v ∉ S := by
    intro st
    induction st with
    | nil =>
      intro fb fbFin heq hfb
      simp only [applyTraceSteps, Option.some.injEq] at heq
      exact heq ▸ hfb
    | cons p rest ih =>
      rcases p with ⟨ci, w⟩
      intro fb fbFin heq hfb
      dsimp only [applyTraceSteps] at heq
      split_ifs at heq with hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      have hC_mem : (pvcTileCliques tk).getD ci [] ∈ pvcTileCliques tk :=
        getD_mem_of_lt _ [] hok.1
      obtain ⟨u, huC, huS⟩ := exists_mem_clique_of_tight hS hcard hC_mem
      have hu_not_fb : (!fb.elem u) = true := by
        cases h : fb.elem u <;> [rfl; exact (hfb u (List.mem_of_elem_eq_true h) huS).elim]
      have hu_flt : u ∈ ((pvcTileCliques tk).getD ci []).filter (fun x ↦ !fb.elem x) :=
        List.mem_filter.mpr ⟨huC, hu_not_fb⟩
      have hadjB := List.all_eq_true.mp hok.2 u hu_flt
      have hadj : (pvcTileGraph tk).Adj u w := by
        rwa [pvcTileAdjBool_eq_decide_adj, decide_eq_true_eq] at hadjB
      have hw_not_S : w ∉ S := fun hwS ↦ hS huS hwS hadj.ne hadj
      refine ih (w :: fb) fbFin heq fun v hv ↦ ?_
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact hw_not_S
      · exact hfb v hv'
  dsimp only [traceRefutes] at href
  cases happly : applyTraceSteps tk forbInit steps with
  | none => simp [happly] at href
  | some forbFin =>
    rw [happly] at href
    simp only [Bool.and_eq_true, decide_eq_true_eq] at href
    have hfin := hstep steps forbInit forbFin happly hinit
    obtain ⟨u, huC, huS⟩ := exists_mem_clique_of_tight hS hcard (getD_mem_of_lt _ [] href.1)
    have hu_fb := List.mem_of_elem_eq_true (List.all_eq_true.mp href.2 u huC)
    exact hfin u hu_fb huS

private def refuteSteps_1_0 : List (ℕ × Fin 66) := [(0,14),(2,17),(8,32),(8,50),(9,49),(9,54),
  (12,25),(12,53),(13,24)]
private def refuteSteps_2_0 : List (ℕ × Fin 66) := [(2,17),(6,23),(9,29),(9,54),(11,30),(11,62),
  (13,57),(13,63)]
private def refuteSteps_3_0 : List (ℕ × Fin 66) := [(0,14),(6,23),(8,30),(8,50),(11,51)]
private def refuteSteps_4_0 : List (ℕ × Fin 66) := [(0,14),(4,20),(8,10)]
private def refuteSteps_5_0 : List (ℕ × Fin 66) := [(2,17),(4,20),(9,54),(9,59),(10,29),(10,58)]
private def refuteSteps_6_0 : List (ℕ × Fin 66) := [(0,14),(2,17),(8,25),(8,50),(9,24)]
private def refuteSteps_6_1 : List (ℕ × Fin 66) := [(0,14),(6,23),(8,25),(8,50),(11,51)]
private def refuteSteps_7_0 : List (ℕ × Fin 66) := [(0,14),(2,17),(8,24),(8,50),(9,25)]
private def refuteSteps_7_1 : List (ℕ × Fin 66) := [(2,17),(6,23),(9,25),(9,54),(11,49),(11,62),
  (13,57),(13,63)]
private def refuteSteps_8_0 : List (ℕ × Fin 66) := [(0,14),(2,17),(8,44),(8,50),(9,26),(9,54),
  (12,38),(12,53),(13,32),(13,57),(16,28),(16,29),(17,31),(18,34),(18,35),(19,37),(20,40),(20,41),
  (21,43),(22,46),(22,47),(23,49),(24,25)]
private def refuteSteps_8_1 : List (ℕ × Fin 66) := [(4,20),(6,23),(10,44),(10,58),(11,38),(11,62),
  (14,26),(14,61),(15,32),(15,65),(16,28),(16,29),(17,31),(18,34),(18,35),(19,37),(20,40),(20,41),
  (21,43),(22,46),(22,47),(23,49),(24,25)]
private def refuteSteps_9_0 : List (ℕ × Fin 66) := [(0,14),(2,17),(4,20),(8,26),(8,50),(9,27),
  (9,54),(10,24),(10,58),(12,49),(12,53),(13,38),(13,57),(14,32),(14,61),(16,31),(17,29),(17,30)]

private lemma all_refute_traces_ok :
    (traceRefutes 1 [0,2] refuteSteps_1_0 16 &&
     traceRefutes 2 [2,6] refuteSteps_2_0 15 &&
     traceRefutes 3 [6,0] refuteSteps_3_0 12 &&
     traceRefutes 4 [0,4] refuteSteps_4_0 10 &&
     traceRefutes 5 [4,2] refuteSteps_5_0 14 &&
     traceRefutes 6 [0,2] refuteSteps_6_0 16 &&
     traceRefutes 6 [0,6] refuteSteps_6_1 12 &&
     traceRefutes 7 [0,2] refuteSteps_7_0 16 &&
     traceRefutes 7 [2,6] refuteSteps_7_1 15 &&
     traceRefutes 8 [0,2] refuteSteps_8_0 25 &&
     traceRefutes 8 [4,6] refuteSteps_8_1 25 &&
     traceRefutes 9 [0,2,4] refuteSteps_9_0 18) = true := by decide

/-- Port-membership soundness relation forced on any maximum-budget independent set `S` of
`pvcTileGraph tk` (`S.card = pvcTileBudget tk`) across signal ports `S0 = 0`, `N0 = 2`,
`W0 = 4`, and `E0 = 6`. -/
@[expose] def pvcTightPortSound (tk : Fin 10) (S : Finset (Fin 66)) : Prop :=
  match tk with
  | 0 => True
  | 1 => (0 : Fin 66) ∈ S ∨ (2 : Fin 66) ∈ S
  | 2 => (2 : Fin 66) ∈ S ∨ (6 : Fin 66) ∈ S
  | 3 => (6 : Fin 66) ∈ S ∨ (0 : Fin 66) ∈ S
  | 4 => (0 : Fin 66) ∈ S ∨ (4 : Fin 66) ∈ S
  | 5 => (4 : Fin 66) ∈ S ∨ (2 : Fin 66) ∈ S
  | 6 => ((0 : Fin 66) ∈ S ∨ (2 : Fin 66) ∈ S) ∧ ((0 : Fin 66) ∈ S ∨ (6 : Fin 66) ∈ S)
  | 7 => ((0 : Fin 66) ∈ S ∨ (2 : Fin 66) ∈ S) ∧ ((2 : Fin 66) ∈ S ∨ (6 : Fin 66) ∈ S)
  | 8 => ((0 : Fin 66) ∈ S ∨ (2 : Fin 66) ∈ S) ∧ ((4 : Fin 66) ∈ S ∨ (6 : Fin 66) ∈ S)
  | 9 => (0 : Fin 66) ∈ S ∨ (2 : Fin 66) ∈ S ∨ (4 : Fin 66) ∈ S

lemma pvcTightPortSound_def (tk : Fin 10) (S : Finset (Fin 66)) :
    pvcTightPortSound tk S =
      match tk with
      | 0 => True
      | 1 => (0 : Fin 66) ∈ S ∨ (2 : Fin 66) ∈ S
      | 2 => (2 : Fin 66) ∈ S ∨ (6 : Fin 66) ∈ S
      | 3 => (6 : Fin 66) ∈ S ∨ (0 : Fin 66) ∈ S
      | 4 => (0 : Fin 66) ∈ S ∨ (4 : Fin 66) ∈ S
      | 5 => (4 : Fin 66) ∈ S ∨ (2 : Fin 66) ∈ S
      | 6 => ((0 : Fin 66) ∈ S ∨ (2 : Fin 66) ∈ S) ∧ ((0 : Fin 66) ∈ S ∨ (6 : Fin 66) ∈ S)
      | 7 => ((0 : Fin 66) ∈ S ∨ (2 : Fin 66) ∈ S) ∧ ((2 : Fin 66) ∈ S ∨ (6 : Fin 66) ∈ S)
      | 8 => ((0 : Fin 66) ∈ S ∨ (2 : Fin 66) ∈ S) ∧ ((4 : Fin 66) ∈ S ∨ (6 : Fin 66) ∈ S)
      | 9 => (0 : Fin 66) ∈ S ∨ (2 : Fin 66) ∈ S ∨ (4 : Fin 66) ∈ S := rfl

private lemma pair_or_of_refute {tk : Fin 10} {S : Finset (Fin 66)}
    (hS : (pvcTileGraph tk).IsIndepSet (S : Set (Fin 66))) (hcard : S.card = pvcTileBudget tk)
    {a b : Fin 66} {steps : List (ℕ × Fin 66)} {ciFin : ℕ}
    (href : traceRefutes tk [a, b] steps ciFin = true) : a ∈ S ∨ b ∈ S := by
  by_contra h; push Not at h
  refine not_tight_of_traceRefutes hS hcard (fun v hv ↦ ?_) href
  rcases List.mem_cons.mp hv with rfl | hv'
  · exact h.1
  · rcases List.mem_cons.mp hv' with rfl | hnil
    · exact h.2
    · nomatch hnil

/-- **Tight Port-Propagation Soundness**: every independent set `S` in `pvcTileGraph tk` attaining
the clique-partition budget `pvcTileBudget tk` satisfies `pvcTightPortSound tk S`. -/
theorem pvcTileGraph_tight_port_sound {tk : Fin 10} {S : Finset (Fin 66)}
    (hS : (pvcTileGraph tk).IsIndepSet (S : Set (Fin 66))) (hcard : S.card = pvcTileBudget tk) :
    pvcTightPortSound tk S := by
  have hall := all_refute_traces_ok
  simp only [Bool.and_eq_true] at hall
  rcases hall with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨r1, r2⟩, r3⟩, r4⟩, r5⟩, r6a⟩, r6b⟩, r7a⟩, r7b⟩, r8a⟩, r8b⟩, r9⟩
  fin_cases tk
  · trivial
  · exact pair_or_of_refute hS hcard r1
  · exact pair_or_of_refute hS hcard r2
  · exact pair_or_of_refute hS hcard r3
  · exact pair_or_of_refute hS hcard r4
  · exact pair_or_of_refute hS hcard r5
  · exact ⟨pair_or_of_refute hS hcard r6a, pair_or_of_refute hS hcard r6b⟩
  · exact ⟨pair_or_of_refute hS hcard r7a, pair_or_of_refute hS hcard r7b⟩
  · exact ⟨pair_or_of_refute hS hcard r8a, pair_or_of_refute hS hcard r8b⟩
  · dsimp only [pvcTightPortSound]
    by_contra h; push Not at h
    refine not_tight_of_traceRefutes hS hcard (fun v hv ↦ ?_) r9
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact h.1
    · exact h.2.1
    · exact h.2.2

/-- Valid signal-port truth assignments `(bS0, bN0, bW0, bE0)` realized by tight independent sets
of cardinality `pvcTileBudget tk` avoiding all four structural ports `1, 3, 5, 7`. -/
@[expose] def pvcPortSpecValid (tk : Fin 10) (bS0 bN0 bW0 bE0 : Bool) : Bool :=
  match tk with
  | 0 => !bS0 && !bN0 && !bW0 && !bE0
  | 1 => (bS0 != bN0) && !bW0 && !bE0
  | 2 => !bS0 && !bW0 && (bN0 != bE0)
  | 3 => !bN0 && !bW0 && (bE0 != bS0)
  | 4 => !bN0 && !bE0 && (bS0 != bW0)
  | 5 => !bS0 && !bE0 && (bW0 != bN0)
  | 6 => !bW0 && ((bS0 && !bN0 && !bE0) || (!bS0 && bN0 && bE0))
  | 7 => !bW0 && ((!bS0 && bN0 && !bE0) || (bS0 && !bN0 && bE0))
  | 8 => (bS0 != bN0) && (bW0 != bE0)
  | 9 => !bE0 && ((bS0 && !bN0 && !bW0) || (!bS0 && bN0 && !bW0) || (!bS0 && !bN0 && bW0))

lemma pvcPortSpecValid_def (tk : Fin 10) (bS0 bN0 bW0 bE0 : Bool) :
    pvcPortSpecValid tk bS0 bN0 bW0 bE0 =
      match tk with
      | 0 => !bS0 && !bN0 && !bW0 && !bE0
      | 1 => (bS0 != bN0) && !bW0 && !bE0
      | 2 => !bS0 && !bW0 && (bN0 != bE0)
      | 3 => !bN0 && !bW0 && (bE0 != bS0)
      | 4 => !bN0 && !bE0 && (bS0 != bW0)
      | 5 => !bS0 && !bE0 && (bW0 != bN0)
      | 6 => !bW0 && ((bS0 && !bN0 && !bE0) || (!bS0 && bN0 && bE0))
      | 7 => !bW0 && ((!bS0 && bN0 && !bE0) || (bS0 && !bN0 && bE0))
      | 8 => (bS0 != bN0) && (bW0 != bE0)
      | 9 =>
        !bE0 && ((bS0 && !bN0 && !bW0) || (!bS0 && bN0 && !bW0) || (!bS0 && !bN0 && bW0)) := rfl

private def pvcWitnessList : Fin 10 → Bool → Bool → Bool → Bool → List (Fin 66)
  | 0, false, false, false, false => [8,9,10,11,12,15,18,21,25,28,31,34,37,40,44,46,47,51,52,55,56,
    59,60,63,64]
  | 1, true, false, false, false => [0,9,10,11,14,15,18,21,25,28,31,32,35,39,43,45,48,50,53,55,56,
    59,60,63,64]
  | 1, false, true, false, false => [2,8,10,11,12,17,18,21,24,29,30,33,36,39,43,45,49,51,52,54,57,
    59,60,63,64]
  | 2, false, true, false, false => [2,8,10,11,12,17,18,21,25,29,31,34,37,41,44,46,47,51,52,54,57,
    59,60,63,64]
  | 2, false, false, false, true => [6,8,9,10,12,15,18,23,25,28,30,33,37,41,44,46,47,51,52,55,56,
    59,60,62,65]
  | 3, false, false, false, true => [6,8,9,10,12,15,18,23,25,29,31,34,37,41,44,46,47,51,52,55,56,
    59,60,62,65]
  | 3, true, false, false, false => [0,9,10,11,14,15,18,21,25,28,30,33,37,41,44,46,47,50,53,55,56,
    59,60,63,64]
  | 4, true, false, false, false => [0,9,10,11,14,15,18,21,25,29,31,34,37,41,44,46,47,50,53,55,56,
    59,60,63,64]
  | 4, false, false, true, false => [4,8,9,11,12,15,20,21,25,28,30,33,37,41,44,46,47,51,52,55,56,
    58,61,63,64]
  | 5, false, false, true, false => [4,8,9,11,12,15,20,21,25,29,31,34,37,41,44,46,47,51,52,55,56,
    58,61,63,64]
  | 5, false, true, false, false => [2,8,10,11,12,17,18,21,25,28,30,33,37,41,44,46,47,51,52,54,57,
    59,60,63,64]
  | 6, true, false, false, false => [0,9,10,11,14,15,18,21,25,28,31,33,37,39,43,45,48,50,53,55,56,
    59,60,63,64]
  | 6, false, true, false, true => [2,6,8,10,12,17,18,23,24,29,30,32,37,39,43,45,49,51,52,54,57,59,
    60,62,65]
  | 7, false, true, false, false => [2,8,10,11,12,17,18,21,25,28,31,33,37,39,43,45,48,51,52,54,57,
    59,60,63,64]
  | 7, true, false, false, true => [0,6,9,10,14,15,18,23,24,29,30,32,37,39,43,45,49,50,53,55,56,59,
    60,62,65]
  | 8, true, false, true, false => [0,4,9,11,14,15,20,21,24,27,30,33,36,39,42,44,46,49,50,53,55,56,
    58,61,63,64]
  | 8, true, false, false, true => [0,6,9,10,14,15,18,23,24,27,30,33,36,38,40,43,45,48,50,53,55,56,
    59,60,62,65]
  | 8, false, true, true, false => [2,4,8,11,12,17,20,21,25,26,28,31,33,36,39,42,45,48,51,52,54,57,
    58,61,63,64]
  | 8, false, true, false, true => [2,6,8,10,12,17,18,23,25,27,30,32,34,37,39,42,45,48,51,52,54,57,
    59,60,62,65]
  | 9, true, false, false, false => [0,9,10,11,14,15,18,21,26,28,31,33,37,39,42,45,49,50,53,55,56,
    59,60,63,64]
  | 9, false, true, false, false => [2,8,10,11,12,17,18,21,25,27,29,33,36,38,41,45,48,51,52,54,57,
    59,60,63,64]
  | 9, false, false, true, false => [4,8,9,11,12,15,20,21,24,28,31,32,37,39,42,45,48,51,52,55,56,
    58,61,63,64]
  | _, _, _, _, _ => []

private def checkPvcWitness (tk : Fin 10) (bS0 bN0 bW0 bE0 : Bool) : Bool :=
  let w := pvcWitnessList tk bS0 bN0 bW0 bE0
  listNodupBool66 w &&
  decide (w.length = pvcTileBudget tk) &&
  ((pvcTileEdges tk).all fun e ↦ !(w.elem e.1 && w.elem e.2)) &&
  (w.elem 0 == bS0) && (w.elem 2 == bN0) && (w.elem 4 == bW0) && (w.elem 6 == bE0) &&
  !(w.elem 1) && !(w.elem 3) && !(w.elem 5) && !(w.elem 7)

private lemma checkPvcWitness_all :
    ∀ (tk : Fin 10) (bS0 bN0 bW0 bE0 : Bool),
      (!(pvcPortSpecValid tk bS0 bN0 bW0 bE0) || checkPvcWitness tk bS0 bN0 bW0 bE0) = true := by
  decide

/-- **Completeness of Tile Port Specifications**: for every `tk : Fin 10` and every valid
signal-port tuple `(bS0, bN0, bW0, bE0)` with `pvcPortSpecValid tk bS0 bN0 bW0 bE0 = true`,
`pvcTileGraph tk` admits an independent set `S` of cardinality `pvcTileBudget tk` realizing
`(bS0, bN0, bW0, bE0)` on `(0, 2, 4, 6)` and omitting all four structural ports `1, 3, 5, 7`. -/
theorem exists_tight_indepSet_pvcTileGraph {tk : Fin 10} {bS0 bN0 bW0 bE0 : Bool}
    (hvalid : pvcPortSpecValid tk bS0 bN0 bW0 bE0 = true) :
    ∃ S : Finset (Fin 66),
      (pvcTileGraph tk).IsIndepSet (S : Set (Fin 66)) ∧
      S.card = pvcTileBudget tk ∧
      decide ((0 : Fin 66) ∈ S) = bS0 ∧
      decide ((2 : Fin 66) ∈ S) = bN0 ∧
      decide ((4 : Fin 66) ∈ S) = bW0 ∧
      decide ((6 : Fin 66) ∈ S) = bE0 ∧
      (1 : Fin 66) ∉ S ∧ (3 : Fin 66) ∉ S ∧ (5 : Fin 66) ∉ S ∧ (7 : Fin 66) ∉ S := by
  have hc := checkPvcWitness_all tk bS0 bN0 bW0 bE0
  simp only [hvalid, Bool.not_true, Bool.false_or] at hc
  dsimp only [checkPvcWitness] at hc
  set w := pvcWitnessList tk bS0 bN0 bW0 bE0
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hc
  rcases hc with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnod, hlen⟩, hedg⟩, h0⟩, h2⟩, h4⟩, h6⟩, h1⟩, h3⟩, h5⟩, h7⟩
  have hmem_dec : ∀ p : Fin 66, decide (p ∈ w.toFinset) = w.elem p := fun p ↦ by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, List.mem_toFinset]
    exact ⟨List.elem_eq_true_of_mem, List.mem_of_elem_eq_true⟩
  refine ⟨w.toFinset, ?_, ?_, (hmem_dec 0).trans h0, (hmem_dec 2).trans h2,
    (hmem_dec 4).trans h4, (hmem_dec 6).trans h6, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv _ hadj
    simp only [Finset.mem_coe, List.mem_toFinset] at hu hv
    have hue : w.elem u = true := List.elem_eq_true_of_mem hu
    have hve : w.elem v = true := List.elem_eq_true_of_mem hv
    rcases (pvcTileGraph_adj.mp hadj).2 with hm | hm
    · have he := List.all_eq_true.mp hedg (u, v) hm
      rw [hue, hve] at he; cases he
    · have he := List.all_eq_true.mp hedg (v, u) hm
      rw [hve, hue] at he; cases he
  · rw [List.toFinset_card_of_nodup (nodup_of_listNodupBool66 hnod), hlen]
  · intro hm; rw [List.mem_toFinset] at hm; rw [List.elem_eq_true_of_mem hm] at h1; cases h1
  · intro hm; rw [List.mem_toFinset] at hm; rw [List.elem_eq_true_of_mem hm] at h3; cases h3
  · intro hm; rw [List.mem_toFinset] at hm; rw [List.elem_eq_true_of_mem hm] at h5; cases h5
  · intro hm; rw [List.mem_toFinset] at hm; rw [List.elem_eq_true_of_mem hm] at h7; cases h7

end CliquePartitionAndWitnesses

end Computability

end
