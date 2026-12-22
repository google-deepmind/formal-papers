module

public import PaperLib.Computability.Complexity.PlanarCubicGadgets
public import PaperLib.Computability.Complexity.VertexCover
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import PaperLib.Combinatorics.GraphMinor.GridForcing.MinorPacking
import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring

/-!
# Planar Cubic 2-Connected Tile-Grid Assembly and Topological Invariants

Assembles the ten $66$-vertex planar subcubic tile gadgets from
`PaperLib.Computability.Complexity.PlanarCubicGadgets` into a rectangular
$(3M + 2) \times (2V + 1)$ grid graph (`Computability.pvcNonemptyGraph`) for nonempty 3-SAT
instances $\Phi$ ($M \ge 1$ clauses over $V \ge 1$ variables, falling back to $(K_4, 3)$ when
$M = 0$), establishing uniform $3$-regularity, straight-line and Wagner planarity, and
$2$-vertex-connectivity across all output graphs of `Computability.pvcGridInstance`.

## Main declarations

- **Grid layout, tile assignment, and assembled instance**:
  `Computability.pvcRows`, `Computability.pvcCols`, `Computability.pvcLitVar`,
  `Computability.pvcLitPol`, `Computability.pvcTileKindNat`, `Computability.pvcTileKind`,
  `Computability.pvcBorderCaps`, `Computability.pvcTileAdjNat`, `Computability.pvcDirAdj`,
  `Computability.pvcGridAdjBool`, `Computability.pvcNonemptyGraph`,
  `Computability.pvcNonemptyFinGraph`, `Computability.pvcTotalBudget`,
  `Computability.pvcNonemptyTarget`, `Computability.pvcGridInstance`,
  `Computability.pvcVid`, `Computability.pvcRow`, `Computability.pvcCol`,
  `Computability.pvcSlot`.
- **Structural graph invariants ($3$-regularity, Wagner planarity, and $2$-connectivity)**:
  `Computability.isRegularOfDegree_three_pvcGridInstance`,
  `Computability.isWagnerPlanar_pvcGridInstance`,
  `Computability.isVertexConnected_two_pvcGridInstance`.
-/

public section

namespace Computability

/-! ### Section 1: 2D Tile-Grid Dimensions, Indexing, Tile Assignment, and Adjacency -/

section GridAssembly

/-- Grid row count `3 * Φ.clauses.length + 2` for a 3-SAT instance `Φ`. -/
@[expose] def pvcRows (Φ : ThreeSATInstance) : ℕ := 3 * Φ.clauses.length + 2

/-- Grid column count `2 * Φ.numVars + 1` for a 3-SAT instance `Φ`. -/
@[expose] def pvcCols (Φ : ThreeSATInstance) : ℕ := 2 * Φ.numVars + 1

theorem pvc_numVars_pos_of_clauses_pos {Φ : ThreeSATInstance} (hM : 1 ≤ Φ.clauses.length) :
    1 ≤ Φ.numVars := by
  have hv := (Φ.clauses[0]'(by omega)).1.1.isLt
  omega

theorem pvcRows_ge_five {Φ : ThreeSATInstance} (hM : 1 ≤ Φ.clauses.length) :
    5 ≤ pvcRows Φ := by dsimp only [pvcRows]; omega

theorem pvcCols_ge_three {Φ : ThreeSATInstance} (hM : 1 ≤ Φ.clauses.length) :
    3 ≤ pvcCols Φ := by have := pvc_numVars_pos_of_clauses_pos hM; dsimp only [pvcCols]; omega

theorem pvcCols_pos (Φ : ThreeSATInstance) : 0 < pvcCols Φ := by
  dsimp only [pvcCols]; omega

theorem pvcNumVerts_pos (Φ : ThreeSATInstance) : 0 < pvcRows Φ * pvcCols Φ * 66 := by
  have hR : 0 < pvcRows Φ := by dsimp only [pvcRows]; omega
  have hC := pvcCols_pos Φ
  positivity

/-- Variable index of literal `t ∈ {0, 1, 2}` in clause `j` of `Φ` (`0` if out of bounds). -/
@[expose] def pvcLitVar (Φ : ThreeSATInstance) (j t : ℕ) : ℕ :=
  if t = 0 then clauseLit1Var Φ j
  else if t = 1 then clauseLit2Var Φ j
  else clauseLit3Var Φ j

/-- Polarity bit of literal `t ∈ {0, 1, 2}` in clause `j` of `Φ` (`false` if out of bounds). -/
@[expose] def pvcLitPol (Φ : ThreeSATInstance) (j t : ℕ) : Bool :=
  if t = 0 then clauseLit1Pol Φ j
  else if t = 1 then clauseLit2Pol Φ j
  else clauseLit3Pol Φ j

theorem pvcLitVar_lt_numVars {Φ : ThreeSATInstance} {j : ℕ} (hj : j < Φ.clauses.length)
    (t : ℕ) : pvcLitVar Φ j t < Φ.numVars := by
  dsimp only [pvcLitVar]
  split_ifs with h0 h1
  · rw [clauseLit1Var_of_lt hj]; exact (Φ.clauses[j]'hj).1.1.isLt
  · rw [clauseLit2Var_of_lt hj]; exact (Φ.clauses[j]'hj).2.1.1.isLt
  · rw [clauseLit3Var_of_lt hj]; exact (Φ.clauses[j]'hj).2.2.1.isLt

/-- Natural-number code (`0 .. 9`) of the planar subcubic tile placed at `(r, c)` for `Φ`. -/
@[expose] def pvcTileKindNat (Φ : ThreeSATInstance) (r c : ℕ) : ℕ :=
  let R := pvcRows Φ
  let V := Φ.numVars
  if r = 0 then
    if c < 2 * V then (if c % 2 = 0 then 2 else 5) else 0
  else if r = R - 1 then
    if c < 2 * V then (if c % 2 = 0 then 3 else 4) else 0
  else
    let j := (r - 1) / 3
    let t := (r - 1) % 3
    let v := pvcLitVar Φ j t
    let pol := pvcLitPol Φ j t
    if c < 2 * V then
      if c ≤ 2 * v then 1
      else if c = 2 * v + 1 then (if pol then 6 else 7)
      else 8
    else
      if t = 0 then 5 else if t = 1 then 9 else 4

/-- Tile template index in `Fin 10` placed at cell `(r, c)` for `Φ`. -/
@[expose] def pvcTileKind (Φ : ThreeSATInstance) (r c : ℕ) : Fin 10 :=
  ⟨pvcTileKindNat Φ r c, by dsimp only [pvcTileKindNat]; split_ifs <;> omega⟩

/-- Boundary cap indicator for cell `(r, c)` in the `pvcRows Φ × pvcCols Φ` grid. -/
@[expose] def pvcBorderCaps (Φ : ThreeSATInstance) (r c : ℕ) (d : Fin 4) : Bool :=
  match d with
  | 0 => decide (r = 0)
  | 1 => decide (r = pvcRows Φ - 1)
  | 2 => decide (c = 0)
  | 3 => decide (c = pvcCols Φ - 1)

/-- Totalized natural-number wrapper around `pvcTileAdjBool`. -/
@[expose] def pvcTileAdjNat (tk su sv : ℕ) : Bool :=
  if h : tk < 10 ∧ su < 66 ∧ sv < 66 then
    pvcTileAdjBool ⟨tk, h.1⟩ ⟨su, h.2.1⟩ ⟨sv, h.2.2⟩
  else false

/-- Oriented grid adjacency test on raw vertex indices `u, v : ℕ`. -/
@[expose] def pvcDirAdj (Φ : ThreeSATInstance) (u v : ℕ) : Bool :=
  let R := pvcRows Φ; let C := pvcCols Φ; let N := R * C * 66
  let ru := (u / 66) / C; let cu := (u / 66) % C; let su := u % 66
  let rv := (v / 66) / C; let cv := (v / 66) % C; let sv := v % 66
  decide (u < N) && decide (v < N) &&
    ((decide (ru = rv) && decide (cu = cv) &&
        (pvcTileAdjNat (pvcTileKindNat Φ ru cu) su sv ||
         (decide (ru = 0) && decide (su = 0) && decide (sv = 1)) ||
         (decide (ru = R - 1) && decide (su = 2) && decide (sv = 3)) ||
         (decide (cu = 0) && decide (su = 4) && decide (sv = 5)) ||
         (decide (cu = C - 1) && decide (su = 6) && decide (sv = 7)))) ||
     (decide (rv = ru + 1) && decide (cv = cu) &&
       ((decide (su = 2) && decide (sv = 0)) || (decide (su = 3) && decide (sv = 1)))) ||
     (decide (rv = ru) && decide (cv = cu + 1) &&
       ((decide (su = 6) && decide (sv = 4)) || (decide (su = 7) && decide (sv = 5)))))

/-- Symmetric loopless Boolean adjacency on `0 .. pvcRows Φ * pvcCols Φ * 66 - 1`. -/
@[expose] def pvcGridAdjBool (Φ : ThreeSATInstance) (u v : ℕ) : Bool :=
  !decide (u = v) && (pvcDirAdj Φ u v || pvcDirAdj Φ v u)

/-- Assembled $(3M + 2) \times (2V + 1) \times 66$-vertex planar cubic grid graph for `Φ`. -/
@[expose] def pvcNonemptyGraph (Φ : ThreeSATInstance) :
    SimpleGraph (Fin (pvcRows Φ * pvcCols Φ * 66)) where
  Adj u v := pvcGridAdjBool Φ u.val v.val = true
  symm := ⟨fun u v h ↦ by
    simp only [pvcGridAdjBool, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      Bool.or_eq_true] at h ⊢
    exact ⟨Ne.symm h.1, h.2.symm⟩⟩
  loopless := ⟨fun u h ↦ by simp [pvcGridAdjBool] at h⟩

/-- Computable `DecidableRel` instance for `(pvcNonemptyGraph Φ).Adj`. -/
instance instDecidableRelPvcNonemptyGraph (Φ : ThreeSATInstance) :
    DecidableRel (pvcNonemptyGraph Φ).Adj :=
  fun u v ↦ decEq (pvcGridAdjBool Φ u.val v.val) true

/-- Bundled `SimpleGraph.FinGraph` of `pvcNonemptyGraph Φ`. -/
@[expose] def pvcNonemptyFinGraph (Φ : ThreeSATInstance) : SimpleGraph.FinGraph :=
  ⟨pvcRows Φ * pvcCols Φ * 66, pvcNonemptyGraph Φ⟩

/-- Sum of per-tile independent-set budgets across the `pvcRows Φ × pvcCols Φ` grid. -/
@[expose] def pvcTotalBudget (Φ : ThreeSATInstance) : ℕ :=
  ∑ r : Fin (pvcRows Φ), ∑ c : Fin (pvcCols Φ), pvcTileBudget (pvcTileKind Φ r.val c.val)

/-- Vertex-cover threshold `N - pvcTotalBudget Φ` on `pvcNonemptyFinGraph Φ`. -/
@[expose] def pvcNonemptyTarget (Φ : ThreeSATInstance) : ℕ :=
  pvcRows Φ * pvcCols Φ * 66 - pvcTotalBudget Φ

/-- Full many-one reduction map from `ThreeSATInstance` to `SimpleGraph.FinGraph × ℕ`, sending
empty-clause instances to `(⟨4, completeGraph (Fin 4)⟩, 3)` and nonempty-clause instances to
`(pvcNonemptyFinGraph Φ, pvcNonemptyTarget Φ)`. -/
@[expose] def pvcGridInstance (Φ : ThreeSATInstance) : SimpleGraph.FinGraph × ℕ :=
  if Φ.clauses.length = 0 then
    (⟨4, SimpleGraph.completeGraph (Fin 4)⟩, 3)
  else
    (pvcNonemptyFinGraph Φ, pvcNonemptyTarget Φ)

private lemma mul_add_div_eq' {q b r : ℕ} (hr : r < b) : (q * b + r) / b = q := by
  have hb : 0 < b := by omega
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hr, zero_add]

private lemma mul_add_mod_eq' {q b r : ℕ} (hr : r < b) : (q * b + r) % b = r := by
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

/-- Global vertex index `(r * pvcCols Φ + c) * 66 + s` in `pvcNonemptyGraph Φ`. -/
@[expose] def pvcVid (Φ : ThreeSATInstance) {r c : ℕ} (hr : r < pvcRows Φ) (hc : c < pvcCols Φ)
    (s : Fin 66) : Fin (pvcRows Φ * pvcCols Φ * 66) :=
  ⟨(r * pvcCols Φ + c) * 66 + s.val, by
    have hr1 : r + 1 ≤ pvcRows Φ := hr
    have hcell : r * pvcCols Φ + c + 1 ≤ pvcRows Φ * pvcCols Φ := by nlinarith
    have hs : s.val < 66 := s.isLt
    nlinarith⟩

/-- Cell row index `(u / 66) / pvcCols Φ` of a grid vertex `u`. -/
@[expose] def pvcRow (Φ : ThreeSATInstance) (u : Fin (pvcRows Φ * pvcCols Φ * 66)) : ℕ :=
  (u.val / 66) / pvcCols Φ

/-- Cell column index `(u / 66) % pvcCols Φ` of a grid vertex `u`. -/
@[expose] def pvcCol (Φ : ThreeSATInstance) (u : Fin (pvcRows Φ * pvcCols Φ * 66)) : ℕ :=
  (u.val / 66) % pvcCols Φ

/-- Intra-tile slot `u % 66 : Fin 66` of a grid vertex `u`. -/
@[expose] def pvcSlot (Φ : ThreeSATInstance) (u : Fin (pvcRows Φ * pvcCols Φ * 66)) : Fin 66 :=
  ⟨u.val % 66, Nat.mod_lt u.val (by decide)⟩

theorem pvcRow_lt (Φ : ThreeSATInstance) (u : Fin (pvcRows Φ * pvcCols Φ * 66)) :
    pvcRow Φ u < pvcRows Φ := by
  have hcell : u.val / 66 < pvcRows Φ * pvcCols Φ := Nat.div_lt_of_lt_mul (by linarith [u.isLt])
  exact Nat.div_lt_of_lt_mul (by linarith)

theorem pvcCol_lt (Φ : ThreeSATInstance) (u : Fin (pvcRows Φ * pvcCols Φ * 66)) :
    pvcCol Φ u < pvcCols Φ :=
  Nat.mod_lt _ (pvcCols_pos Φ)

theorem pvcVid_row_col_slot (Φ : ThreeSATInstance)
    (u : Fin (pvcRows Φ * pvcCols Φ * 66)) :
    pvcVid Φ (pvcRow_lt Φ u) (pvcCol_lt Φ u) (pvcSlot Φ u) = u := by
  apply Fin.ext
  dsimp only [pvcVid, pvcRow, pvcCol, pvcSlot]
  have hc : (u.val / 66) / pvcCols Φ * pvcCols Φ + (u.val / 66) % pvcCols Φ = u.val / 66 := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod (u.val / 66) (pvcCols Φ)
  rw [hc, Nat.mul_comm, Nat.div_add_mod u.val 66]

private lemma eq_of_pvcRow_pvcCol_pvcSlot_eq {Φ : ThreeSATInstance}
    {u v : Fin (pvcRows Φ * pvcCols Φ * 66)}
    (hr : pvcRow Φ u = pvcRow Φ v) (hc : pvcCol Φ u = pvcCol Φ v) (hs : pvcSlot Φ u = pvcSlot Φ v) :
    u = v := by
  rw [← pvcVid_row_col_slot Φ u, ← pvcVid_row_col_slot Φ v]
  apply Fin.ext; dsimp only [pvcVid]; rw [hr, hc, hs]

@[simp] theorem pvcRow_pvcVid (Φ : ThreeSATInstance) {r c : ℕ} (hr : r < pvcRows Φ)
    (hc : c < pvcCols Φ) (s : Fin 66) : pvcRow Φ (pvcVid Φ hr hc s) = r := by
  dsimp only [pvcRow, pvcVid]; rw [mul_add_div_eq' s.isLt, mul_add_div_eq' hc]

@[simp] theorem pvcCol_pvcVid (Φ : ThreeSATInstance) {r c : ℕ} (hr : r < pvcRows Φ)
    (hc : c < pvcCols Φ) (s : Fin 66) : pvcCol Φ (pvcVid Φ hr hc s) = c := by
  dsimp only [pvcCol, pvcVid]; rw [mul_add_div_eq' s.isLt, mul_add_mod_eq' hc]

@[simp] theorem pvcSlot_pvcVid (Φ : ThreeSATInstance) {r c : ℕ} (hr : r < pvcRows Φ)
    (hc : c < pvcCols Φ) (s : Fin 66) : pvcSlot Φ (pvcVid Φ hr hc s) = s := by
  apply Fin.ext; dsimp only [pvcSlot, pvcVid]; exact mul_add_mod_eq' s.isLt

theorem pvcVid_inj {Φ : ThreeSATInstance} {r₁ c₁ r₂ c₂ : ℕ}
    {hr₁ : r₁ < pvcRows Φ} {hc₁ : c₁ < pvcCols Φ} {hr₂ : r₂ < pvcRows Φ} {hc₂ : c₂ < pvcCols Φ}
    {s₁ s₂ : Fin 66} (h : pvcVid Φ hr₁ hc₁ s₁ = pvcVid Φ hr₂ hc₂ s₂) :
    r₁ = r₂ ∧ c₁ = c₂ ∧ s₁ = s₂ := by
  have hr := congrArg (pvcRow Φ) h; rw [pvcRow_pvcVid, pvcRow_pvcVid] at hr
  have hc := congrArg (pvcCol Φ) h; rw [pvcCol_pvcVid, pvcCol_pvcVid] at hc
  have hs := congrArg (pvcSlot Φ) h; rw [pvcSlot_pvcVid, pvcSlot_pvcVid] at hs
  exact ⟨hr, hc, hs⟩

theorem pvcDirAdj_iff (Φ : ThreeSATInstance) (u v : Fin (pvcRows Φ * pvcCols Φ * 66)) :
    pvcDirAdj Φ u.val v.val = true ↔
      (pvcRow Φ u = pvcRow Φ v ∧ pvcCol Φ u = pvcCol Φ v ∧
        ((pvcTileGraph (pvcTileKind Φ (pvcRow Φ u) (pvcCol Φ u))).Adj (pvcSlot Φ u) (pvcSlot Φ v) ∨
         (pvcRow Φ u = 0 ∧ (pvcSlot Φ u).val = 0 ∧ (pvcSlot Φ v).val = 1) ∨
         (pvcRow Φ u = pvcRows Φ - 1 ∧ (pvcSlot Φ u).val = 2 ∧ (pvcSlot Φ v).val = 3) ∨
         (pvcCol Φ u = 0 ∧ (pvcSlot Φ u).val = 4 ∧ (pvcSlot Φ v).val = 5) ∨
         (pvcCol Φ u = pvcCols Φ - 1 ∧ (pvcSlot Φ u).val = 6 ∧ (pvcSlot Φ v).val = 7))) ∨
      (pvcRow Φ v = pvcRow Φ u + 1 ∧ pvcCol Φ v = pvcCol Φ u ∧
        (((pvcSlot Φ u).val = 2 ∧ (pvcSlot Φ v).val = 0) ∨
         ((pvcSlot Φ u).val = 3 ∧ (pvcSlot Φ v).val = 1))) ∨
      (pvcRow Φ v = pvcRow Φ u ∧ pvcCol Φ v = pvcCol Φ u + 1 ∧
        (((pvcSlot Φ u).val = 6 ∧ (pvcSlot Φ v).val = 4) ∨
         ((pvcSlot Φ u).val = 7 ∧ (pvcSlot Φ v).val = 5))) := by
  have htk : pvcTileKindNat Φ ((u.val / 66) / pvcCols Φ) ((u.val / 66) % pvcCols Φ) < 10 :=
    (pvcTileKind Φ _ _).isLt
  have hsu : u.val % 66 < 66 := Nat.mod_lt u.val (by decide)
  have hsv : v.val % 66 < 66 := Nat.mod_lt v.val (by decide)
  have htadj :
      pvcTileAdjNat (pvcTileKindNat Φ ((u.val / 66) / pvcCols Φ) ((u.val / 66) % pvcCols Φ))
        (u.val % 66) (v.val % 66) =
      decide ((pvcTileGraph (pvcTileKind Φ ((u.val / 66) / pvcCols Φ)
          ((u.val / 66) % pvcCols Φ))).Adj
        ⟨u.val % 66, hsu⟩ ⟨v.val % 66, hsv⟩) := by
    simp only [pvcTileAdjNat, htk, hsu, hsv, and_self, ↓reduceDIte]
    exact pvcTileAdjBool_eq_decide_adj _ _ _
  dsimp only [pvcDirAdj, pvcRow, pvcCol, pvcSlot]
  rw [htadj]
  simp only [u.isLt, v.isLt, decide_true, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, and_assoc, or_assoc]

theorem pvcAdj_same_cell_iff {Φ : ThreeSATInstance} {r c : ℕ} (hr : r < pvcRows Φ)
    (hc : c < pvcCols Φ) (s₁ s₂ : Fin 66) :
    (pvcNonemptyGraph Φ).Adj (pvcVid Φ hr hc s₁) (pvcVid Φ hr hc s₂) ↔
      (pvcCappedTileGraph (pvcTileKind Φ r c) (pvcBorderCaps Φ r c)).Adj s₁ s₂ := by
  let u := pvcVid Φ hr hc s₁; let v := pvcVid Φ hr hc s₂
  change pvcGridAdjBool Φ u.val v.val = true ↔ _
  simp only [pvcGridAdjBool, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    Bool.or_eq_true, pvcDirAdj_iff, pvcCappedTileGraph_adj, pvcCapEdge_def]
  rw [pvcRow_pvcVid, pvcRow_pvcVid, pvcCol_pvcVid, pvcCol_pvcVid,
    pvcSlot_pvcVid, pvcSlot_pvcVid]
  constructor
  · rintro ⟨_, h1 | h2⟩
    · rcases h1 with ⟨_, _, ht | hb0 | hb1 | hb2 | hb3⟩ | ⟨hrow, _, _⟩ | ⟨_, hcol, _⟩
      · exact Or.inl ht
      · exact Or.inr ⟨0, by simp [pvcBorderCaps, hb0.1], Or.inl ⟨hb0.2.1, hb0.2.2⟩⟩
      · exact Or.inr ⟨1, by simp [pvcBorderCaps, hb1.1], Or.inl ⟨hb1.2.1, hb1.2.2⟩⟩
      · exact Or.inr ⟨2, by simp [pvcBorderCaps, hb2.1], Or.inl ⟨hb2.2.1, hb2.2.2⟩⟩
      · exact Or.inr ⟨3, by simp [pvcBorderCaps, hb3.1], Or.inl ⟨hb3.2.1, hb3.2.2⟩⟩
      · omega
      · omega
    · rcases h2 with ⟨_, _, ht | hb0 | hb1 | hb2 | hb3⟩ | ⟨hrow, _, _⟩ | ⟨_, hcol, _⟩
      · exact Or.inl ht.symm
      · exact Or.inr ⟨0, by simp [pvcBorderCaps, hb0.1], Or.inr ⟨hb0.2.2, hb0.2.1⟩⟩
      · exact Or.inr ⟨1, by simp [pvcBorderCaps, hb1.1], Or.inr ⟨hb1.2.2, hb1.2.1⟩⟩
      · exact Or.inr ⟨2, by simp [pvcBorderCaps, hb2.1], Or.inr ⟨hb2.2.2, hb2.2.1⟩⟩
      · exact Or.inr ⟨3, by simp [pvcBorderCaps, hb3.1], Or.inr ⟨hb3.2.2, hb3.2.1⟩⟩
      · omega
      · omega
  · intro hcap
    have hne_s : s₁ ≠ s₂ := (pvcCappedTileGraph _ _).ne_of_adj hcap
    have hne_uv : u.val ≠ v.val := fun heq ↦ hne_s (pvcVid_inj (Fin.ext heq)).2.2
    refine ⟨hne_uv, ?_⟩
    rcases hcap with ht | ⟨d, hd, hp⟩
    · exact Or.inl (Or.inl ⟨rfl, rfl, Or.inl ht⟩)
    · fin_cases d <;> simp only [pvcBorderCaps, decide_eq_true_eq] at hd <;>
        rcases hp with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inl (Or.inl ⟨rfl, rfl, Or.inr (Or.inl ⟨hd, ha, hb⟩)⟩)
      · exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr (Or.inl ⟨hd, hb, ha⟩)⟩)
      · exact Or.inl (Or.inl ⟨rfl, rfl, Or.inr (Or.inr (Or.inl ⟨hd, ha, hb⟩))⟩)
      · exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr (Or.inr (Or.inl ⟨hd, hb, ha⟩))⟩)
      · exact Or.inl (Or.inl ⟨rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨hd, ha, hb⟩)))⟩)
      · exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨hd, hb, ha⟩)))⟩)
      · exact Or.inl (Or.inl ⟨rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨hd, ha, hb⟩)))⟩)
      · exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨hd, hb, ha⟩)))⟩)

theorem pvcAdj_vert_link {Φ : ThreeSATInstance} {r c : ℕ} (hr : r < pvcRows Φ)
    (hr1 : r + 1 < pvcRows Φ) (hc : c < pvcCols Φ) {s₁ s₂ : Fin 66}
    (hs : (s₁.val = 2 ∧ s₂.val = 0) ∨ (s₁.val = 3 ∧ s₂.val = 1)) :
    (pvcNonemptyGraph Φ).Adj (pvcVid Φ hr hc s₁) (pvcVid Φ hr1 hc s₂) := by
  let u := pvcVid Φ hr hc s₁; let v := pvcVid Φ hr1 hc s₂
  have hne : u.val ≠ v.val := fun heq ↦ by have := (pvcVid_inj (Fin.ext heq)).1; omega
  change pvcGridAdjBool Φ u.val v.val = true
  simp only [pvcGridAdjBool, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    Bool.or_eq_true]
  refine ⟨hne, Or.inl ((pvcDirAdj_iff Φ u v).mpr (Or.inr (Or.inl ?_)))⟩
  rw [pvcRow_pvcVid, pvcRow_pvcVid, pvcCol_pvcVid, pvcCol_pvcVid,
    pvcSlot_pvcVid, pvcSlot_pvcVid]
  exact ⟨rfl, rfl, hs⟩

theorem pvcAdj_horiz_link {Φ : ThreeSATInstance} {r c : ℕ} (hr : r < pvcRows Φ)
    (hc : c < pvcCols Φ) (hc1 : c + 1 < pvcCols Φ) {s₁ s₂ : Fin 66}
    (hs : (s₁.val = 6 ∧ s₂.val = 4) ∨ (s₁.val = 7 ∧ s₂.val = 5)) :
    (pvcNonemptyGraph Φ).Adj (pvcVid Φ hr hc s₁) (pvcVid Φ hr hc1 s₂) := by
  let u := pvcVid Φ hr hc s₁; let v := pvcVid Φ hr hc1 s₂
  have hne : u.val ≠ v.val := fun heq ↦ by have := (pvcVid_inj (Fin.ext heq)).2.1; omega
  change pvcGridAdjBool Φ u.val v.val = true
  simp only [pvcGridAdjBool, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    Bool.or_eq_true]
  refine ⟨hne, Or.inl ((pvcDirAdj_iff Φ u v).mpr (Or.inr (Or.inr ?_)))⟩
  rw [pvcRow_pvcVid, pvcRow_pvcVid, pvcCol_pvcVid, pvcCol_pvcVid,
    pvcSlot_pvcVid, pvcSlot_pvcVid]
  exact ⟨rfl, rfl, hs⟩

end GridAssembly

/-! ### Section 2: Uniform Degree 3 (`IsRegularOfDegree 3`) -/

section CubicRegularity

private def portExtraNeighbor (Φ : ThreeSATInstance) (hM : 1 ≤ Φ.clauses.length)
    {r c : ℕ} (hr : r < pvcRows Φ) (hc : c < pvcCols Φ) (p : Fin 8) :
    Fin (pvcRows Φ * pvcCols Φ * 66) :=
  have _ := pvcRows_ge_five hM
  have _ := pvcCols_ge_three hM
  if p = 0 then (if r = 0 then pvcVid Φ hr hc 1 else pvcVid Φ (by omega : r - 1 < pvcRows Φ) hc 2)
  else if p = 1 then
    (if r = 0 then pvcVid Φ hr hc 0 else pvcVid Φ (by omega : r - 1 < pvcRows Φ) hc 3)
  else if p = 2 then (if h1 : r + 1 < pvcRows Φ then pvcVid Φ h1 hc 0 else pvcVid Φ hr hc 3)
  else if p = 3 then (if h1 : r + 1 < pvcRows Φ then pvcVid Φ h1 hc 1 else pvcVid Φ hr hc 2)
  else if p = 4 then
    (if c = 0 then pvcVid Φ hr hc 5 else pvcVid Φ hr (by omega : c - 1 < pvcCols Φ) 6)
  else if p = 5 then
    (if c = 0 then pvcVid Φ hr hc 4 else pvcVid Φ hr (by omega : c - 1 < pvcCols Φ) 7)
  else if p = 6 then (if h1 : c + 1 < pvcCols Φ then pvcVid Φ hr h1 4 else pvcVid Φ hr hc 7)
  else (if h1 : c + 1 < pvcCols Φ then pvcVid Φ hr h1 5 else pvcVid Φ hr hc 6)

private lemma pvcSlot_portExtraNeighbor_lt_eight (Φ : ThreeSATInstance) (hM : 1 ≤ Φ.clauses.length)
    {r c : ℕ} (hr : r < pvcRows Φ) (hc : c < pvcCols Φ) (p : Fin 8) :
    (pvcSlot Φ (portExtraNeighbor Φ hM hr hc p)).val < 8 := by
  fin_cases p <;> dsimp [portExtraNeighbor] <;> split_ifs <;> rw [pvcSlot_pvcVid] <;> decide

private lemma adj_pvcVid_iff (Φ : ThreeSATInstance) (hM : 1 ≤ Φ.clauses.length)
    {r c : ℕ} (hr : r < pvcRows Φ) (hc : c < pvcCols Φ) (s : Fin 66)
    (w : Fin (pvcRows Φ * pvcCols Φ * 66)) :
    (pvcNonemptyGraph Φ).Adj (pvcVid Φ hr hc s) w ↔
      (∃ s' : Fin 66, w = pvcVid Φ hr hc s' ∧
        (pvcTileGraph (pvcTileKind Φ r c)).Adj s s') ∨
      ∃ hp : s.val < 8, w = portExtraNeighbor Φ hM hr hc ⟨s.val, hp⟩ := by
  let u := pvcVid Φ hr hc s
  have hw_eq := (pvcVid_row_col_slot Φ w).symm
  let rw := pvcRow Φ w; let cw := pvcCol Φ w; let sw := pvcSlot Φ w
  have hrw : rw < pvcRows Φ := pvcRow_lt Φ w
  have hcw : cw < pvcCols Φ := pvcCol_lt Φ w
  have _ := pvcRows_ge_five hM; have _ := pvcCols_ge_three hM
  constructor
  · intro hadj
    change pvcGridAdjBool Φ u.val w.val = true at hadj
    simp only [pvcGridAdjBool, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      Bool.or_eq_true, pvcDirAdj_iff] at hadj
    rw [pvcRow_pvcVid, pvcCol_pvcVid, pvcSlot_pvcVid] at hadj
    rcases hadj with ⟨_, hfwd | hbwd⟩
    · rcases hfwd with ⟨hr_eq, hc_eq, ht | hb0 | hb1 | hb2 | hb3⟩ | ⟨hr_eq, hc_eq, hv⟩ |
        ⟨hr_eq, hc_eq, hh⟩
      · subst hr_eq hc_eq; exact Or.inl ⟨sw, hw_eq, ht⟩
      · refine Or.inr ⟨by omega, ?_⟩
        have hs0 : (⟨s.val, by omega⟩ : Fin 8) = 0 := Fin.ext hb0.2.1
        rw [hs0, hw_eq]; apply Fin.ext; dsimp [portExtraNeighbor, pvcVid]
        simp only [hb0.1, ↓reduceIte, hb0.2.2, ← hr_eq, ← hc_eq]
      · refine Or.inr ⟨by omega, ?_⟩
        have hs2 : (⟨s.val, by omega⟩ : Fin 8) = 2 := Fin.ext hb1.2.1
        have hnot : ¬ r + 1 < pvcRows Φ := by omega
        rw [hs2, hw_eq]; apply Fin.ext; dsimp [portExtraNeighbor, pvcVid]
        simp only [hnot, ↓reduceDIte, hb1.2.2, ← hr_eq, ← hc_eq]
      · refine Or.inr ⟨by omega, ?_⟩
        have hs4 : (⟨s.val, by omega⟩ : Fin 8) = 4 := Fin.ext hb2.2.1
        rw [hs4, hw_eq]; apply Fin.ext; dsimp [portExtraNeighbor, pvcVid]
        simp only [hb2.1, ↓reduceIte, hb2.2.2, ← hr_eq, ← hc_eq]
      · refine Or.inr ⟨by omega, ?_⟩
        have hs6 : (⟨s.val, by omega⟩ : Fin 8) = 6 := Fin.ext hb3.2.1
        have hnot : ¬ c + 1 < pvcCols Φ := by omega
        rw [hs6, hw_eq]; apply Fin.ext; dsimp [portExtraNeighbor, pvcVid]
        simp only [hnot, ↓reduceDIte, hb3.2.2, ← hr_eq, ← hc_eq]
      · rcases hv with ⟨hs2, hsw0⟩ | ⟨hs3, hsw1⟩
        · refine Or.inr ⟨by omega, ?_⟩
          have hsp : (⟨s.val, by omega⟩ : Fin 8) = 2 := Fin.ext hs2
          have hr1 : r + 1 < pvcRows Φ := hr_eq ▸ hrw
          rw [hsp, hw_eq]; apply Fin.ext; dsimp [portExtraNeighbor, pvcVid]
          simp only [hr1, ↓reduceDIte, hsw0, hr_eq, hc_eq]; rfl
        · refine Or.inr ⟨by omega, ?_⟩
          have hsp : (⟨s.val, by omega⟩ : Fin 8) = 3 := Fin.ext hs3
          have hr1 : r + 1 < pvcRows Φ := hr_eq ▸ hrw
          rw [hsp, hw_eq]; apply Fin.ext; dsimp [portExtraNeighbor, pvcVid]
          simp only [hr1, ↓reduceDIte, hsw1, hr_eq, hc_eq]
      · rcases hh with ⟨hs6, hsw4⟩ | ⟨hs7, hsw5⟩
        · refine Or.inr ⟨by omega, ?_⟩
          have hsp : (⟨s.val, by omega⟩ : Fin 8) = 6 := Fin.ext hs6
          have hc1 : c + 1 < pvcCols Φ := hc_eq ▸ hcw
          rw [hsp, hw_eq]; apply Fin.ext; dsimp [portExtraNeighbor, pvcVid]
          simp only [hc1, ↓reduceDIte, hsw4, hr_eq, hc_eq]
        · refine Or.inr ⟨by omega, ?_⟩
          have hsp : (⟨s.val, by omega⟩ : Fin 8) = 7 := Fin.ext hs7
          have hc1 : c + 1 < pvcCols Φ := hc_eq ▸ hcw
          rw [hsp, hw_eq]; apply Fin.ext; dsimp [portExtraNeighbor, pvcVid]
          simp only [hc1, ↓reduceDIte, hsw5, hr_eq, hc_eq]
    · rcases hbwd with ⟨hr_eq, hc_eq, ht | hb0 | hb1 | hb2 | hb3⟩ | ⟨hr_eq, hc_eq, hv⟩ |
        ⟨hr_eq, hc_eq, hh⟩
      · subst hr_eq hc_eq; exact Or.inl ⟨sw, hw_eq, ht.symm⟩
      · refine Or.inr ⟨by omega, ?_⟩
        have hs1 : (⟨s.val, by omega⟩ : Fin 8) = 1 := Fin.ext hb0.2.2
        rw [hs1, hw_eq]; apply Fin.ext; dsimp [portExtraNeighbor, pvcVid]
        simp only [← hr_eq, ← hc_eq, hb0.1, ↓reduceIte, hb0.2.1]; rfl
      · refine Or.inr ⟨by omega, ?_⟩
        have hs3 : (⟨s.val, by omega⟩ : Fin 8) = 3 := Fin.ext hb1.2.2
        have hnot : ¬ pvcRow Φ w + 1 < pvcRows Φ := by omega
        rw [hs3, hw_eq]; apply Fin.ext; dsimp [portExtraNeighbor, pvcVid]
        simp only [← hr_eq, ← hc_eq, hnot, ↓reduceDIte, hb1.2.1]
      · refine Or.inr ⟨by omega, ?_⟩
        have hs5 : (⟨s.val, by omega⟩ : Fin 8) = 5 := Fin.ext hb2.2.2
        rw [hs5, hw_eq]; apply Fin.ext; dsimp [portExtraNeighbor, pvcVid]
        simp only [← hr_eq, ← hc_eq, hb2.1, ↓reduceIte, hb2.2.1]
      · refine Or.inr ⟨by omega, ?_⟩
        have hs7 : (⟨s.val, by omega⟩ : Fin 8) = 7 := Fin.ext hb3.2.2
        have hnot : ¬ pvcCol Φ w + 1 < pvcCols Φ := by omega
        rw [hs7, hw_eq]; apply Fin.ext; dsimp [portExtraNeighbor, pvcVid]
        simp only [← hr_eq, ← hc_eq, hnot, ↓reduceDIte, hb3.2.1]
      · rcases hv with ⟨hsw2, hs0⟩ | ⟨hsw3, hs1⟩
        · refine Or.inr ⟨by omega, ?_⟩
          have hsp : (⟨s.val, by omega⟩ : Fin 8) = 0 := Fin.ext hs0
          have hr0 : r ≠ 0 := by omega
          have hr_sub : pvcRow Φ w = r - 1 := by omega
          rw [hsp, hw_eq]; apply Fin.ext; dsimp [portExtraNeighbor, pvcVid]
          simp only [hr0, ↓reduceIte, hsw2, hr_sub, hc_eq]
        · refine Or.inr ⟨by omega, ?_⟩
          have hsp : (⟨s.val, by omega⟩ : Fin 8) = 1 := Fin.ext hs1
          have hr0 : r ≠ 0 := by omega
          have hr_sub : pvcRow Φ w = r - 1 := by omega
          rw [hsp, hw_eq]; apply Fin.ext; dsimp [portExtraNeighbor, pvcVid]
          simp only [hr0, ↓reduceIte, hsw3, hr_sub, hc_eq]
      · rcases hh with ⟨hsw6, hs4⟩ | ⟨hsw7, hs5⟩
        · refine Or.inr ⟨by omega, ?_⟩
          have hsp : (⟨s.val, by omega⟩ : Fin 8) = 4 := Fin.ext hs4
          have hc0 : c ≠ 0 := by omega
          have hc_sub : pvcCol Φ w = c - 1 := by omega
          rw [hsp, hw_eq]; apply Fin.ext; dsimp [portExtraNeighbor, pvcVid]
          simp only [hc0, ↓reduceIte, hsw6, hr_eq, hc_sub]
        · refine Or.inr ⟨by omega, ?_⟩
          have hsp : (⟨s.val, by omega⟩ : Fin 8) = 5 := Fin.ext hs5
          have hc0 : c ≠ 0 := by omega
          have hc_sub : pvcCol Φ w = c - 1 := by omega
          rw [hsp, hw_eq]; apply Fin.ext; dsimp [portExtraNeighbor, pvcVid]
          simp only [hc0, ↓reduceIte, hsw7, hr_eq, hc_sub]
  · rintro (⟨s', rfl, htile⟩ | ⟨hp, rfl⟩)
    · exact (pvcAdj_same_cell_iff hr hc s s').mpr (Or.inl htile)
    · have hp_or : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 := by
        simp only [Fin.ext_iff]
        change s.val = 0 ∨ s.val = 1 ∨ s.val = 2 ∨ s.val = 3 ∨ s.val = 4 ∨ s.val = 5 ∨
            s.val = 6 ∨ s.val = 7
        omega
      rcases hp_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · dsimp [portExtraNeighbor]; split_ifs with h0
        · exact (pvcAdj_same_cell_iff hr hc 0 1).mpr
            (Or.inr ⟨0, by simp [pvcBorderCaps, h0], Or.inl ⟨rfl, rfl⟩⟩)
        · have hr' : (r - 1) + 1 < pvcRows Φ := by omega
          have hlink := (pvcAdj_vert_link (Φ := Φ) (by omega : r - 1 < pvcRows Φ) hr' hc
            (s₁ := 2) (s₂ := 0) (Or.inl ⟨rfl, rfl⟩)).symm
          have heq : pvcVid Φ hr hc 0 = pvcVid Φ hr' hc 0 :=
            Fin.ext (by dsimp only [pvcVid]; rw [Nat.sub_add_cancel (by omega)])
          rwa [heq]
      · dsimp [portExtraNeighbor]; split_ifs with h0
        · exact (pvcAdj_same_cell_iff hr hc 1 0).mpr
            (Or.inr ⟨0, by simp [pvcBorderCaps, h0], Or.inr ⟨rfl, rfl⟩⟩)
        · have hr' : (r - 1) + 1 < pvcRows Φ := by omega
          have hlink := (pvcAdj_vert_link (Φ := Φ) (by omega : r - 1 < pvcRows Φ) hr' hc
            (s₁ := 3) (s₂ := 1) (Or.inr ⟨rfl, rfl⟩)).symm
          have heq : pvcVid Φ hr hc 1 = pvcVid Φ hr' hc 1 :=
            Fin.ext (by dsimp only [pvcVid]; rw [Nat.sub_add_cancel (by omega)])
          rwa [heq]
      · dsimp [portExtraNeighbor]; split_ifs with h1
        · exact pvcAdj_vert_link hr h1 hc (Or.inl ⟨rfl, rfl⟩)
        · exact (pvcAdj_same_cell_iff hr hc 2 3).mpr
            (Or.inr ⟨1, by simp [pvcBorderCaps]; omega, Or.inl ⟨rfl, rfl⟩⟩)
      · dsimp [portExtraNeighbor]; split_ifs with h1
        · exact pvcAdj_vert_link hr h1 hc (Or.inr ⟨rfl, rfl⟩)
        · exact (pvcAdj_same_cell_iff hr hc 3 2).mpr
            (Or.inr ⟨1, by simp [pvcBorderCaps]; omega, Or.inr ⟨rfl, rfl⟩⟩)
      · dsimp [portExtraNeighbor]; split_ifs with h0
        · exact (pvcAdj_same_cell_iff hr hc 4 5).mpr
            (Or.inr ⟨2, by simp [pvcBorderCaps, h0], Or.inl ⟨rfl, rfl⟩⟩)
        · have hc' : (c - 1) + 1 < pvcCols Φ := by omega
          have hlink := (pvcAdj_horiz_link hr (by omega : c - 1 < pvcCols Φ) hc'
            (s₁ := 6) (s₂ := 4) (Or.inl ⟨rfl, rfl⟩)).symm
          have heq : pvcVid Φ hr hc 4 = pvcVid Φ hr hc' 4 :=
            Fin.ext (by dsimp only [pvcVid]; omega)
          rwa [heq]
      · dsimp [portExtraNeighbor]; split_ifs with h0
        · exact (pvcAdj_same_cell_iff hr hc 5 4).mpr
            (Or.inr ⟨2, by simp [pvcBorderCaps, h0], Or.inr ⟨rfl, rfl⟩⟩)
        · have hc' : (c - 1) + 1 < pvcCols Φ := by omega
          have hlink := (pvcAdj_horiz_link hr (by omega : c - 1 < pvcCols Φ) hc'
            (s₁ := 7) (s₂ := 5) (Or.inr ⟨rfl, rfl⟩)).symm
          have heq : pvcVid Φ hr hc 5 = pvcVid Φ hr hc' 5 :=
            Fin.ext (by dsimp only [pvcVid]; omega)
          rwa [heq]
      · dsimp [portExtraNeighbor]; split_ifs with h1
        · exact pvcAdj_horiz_link hr hc h1 (Or.inl ⟨rfl, rfl⟩)
        · exact (pvcAdj_same_cell_iff hr hc 6 7).mpr
            (Or.inr ⟨3, by simp [pvcBorderCaps]; omega, Or.inl ⟨rfl, rfl⟩⟩)
      · dsimp [portExtraNeighbor]; split_ifs with h1
        · exact pvcAdj_horiz_link hr hc h1 (Or.inr ⟨rfl, rfl⟩)
        · exact (pvcAdj_same_cell_iff hr hc 7 6).mpr
            (Or.inr ⟨3, by simp [pvcBorderCaps]; omega, Or.inr ⟨rfl, rfl⟩⟩)

private lemma isRegularOfDegree_three_pvcNonemptyGraph {Φ : ThreeSATInstance}
    (hM : 1 ≤ Φ.clauses.length) : (pvcNonemptyGraph Φ).IsRegularOfDegree 3 := by
  intro u
  rw [← pvcVid_row_col_slot Φ u]
  let r := pvcRow Φ u; let c := pvcCol Φ u; let s := pvcSlot Φ u
  have hr : r < pvcRows Φ := pvcRow_lt Φ u; have hc : c < pvcCols Φ := pvcCol_lt Φ u
  let emb : Fin 66 ↪ Fin (pvcRows Φ * pvcCols Φ * 66) :=
    ⟨pvcVid Φ hr hc, fun _ _ h ↦ (pvcVid_inj h).2.2⟩
  let intra := ((pvcTileGraph (pvcTileKind Φ r c)).neighborFinset s).map emb
  by_cases hs8 : s.val < 8
  · let mate := portExtraNeighbor Φ hM hr hc ⟨s.val, hs8⟩
    have hnot_mem : mate ∉ intra := by
      rw [Finset.mem_map]; rintro ⟨s', hs'_nb, h_eq⟩
      rw [SimpleGraph.mem_neighborFinset] at hs'_nb
      have hs'8 : 8 ≤ s'.val := by
        by_contra hlt; push Not at hlt
        exact pvcTileGraph_not_adj_ports _ hs8 hlt hs'_nb
      have hslt := pvcSlot_portExtraNeighbor_lt_eight Φ hM hr hc ⟨s.val, hs8⟩
      have hslot_eq : pvcSlot Φ mate = s' := by
        rw [← h_eq]; exact pvcSlot_pvcVid Φ hr hc s'
      rw [hslot_eq] at hslt; omega
    have hnb_eq : (pvcNonemptyGraph Φ).neighborFinset (pvcVid Φ hr hc s) = insert mate intra := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, adj_pvcVid_iff Φ hM hr hc s w, Finset.mem_insert,
        intra, Finset.mem_map, SimpleGraph.mem_neighborFinset, emb]
      constructor
      · rintro (⟨s', rfl, ht⟩ | ⟨_, rfl⟩)
        · exact Or.inr ⟨s', ht, rfl⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨s', ht, rfl⟩)
        · exact Or.inr ⟨hs8, rfl⟩
        · exact Or.inl ⟨s', rfl, ht⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb_eq, Finset.card_insert_of_notMem hnot_mem,
      Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree, pvcTileGraph_degree_port _ hs8]
  · have hnb_eq : (pvcNonemptyGraph Φ).neighborFinset (pvcVid Φ hr hc s) = intra := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, adj_pvcVid_iff Φ hM hr hc s w, intra,
        Finset.mem_map, SimpleGraph.mem_neighborFinset, emb]
      exact ⟨fun h ↦ h.elim (fun ⟨s', hw, ht⟩ ↦ ⟨s', ht, hw.symm⟩) (fun ⟨hp, _⟩ ↦ (hs8 hp).elim),
        fun ⟨s', ht, hw⟩ ↦ Or.inl ⟨s', hw.symm, ht⟩⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb_eq, Finset.card_map,
      SimpleGraph.card_neighborFinset_eq_degree, pvcTileGraph_degree_interior _ (by omega)]

/-- Every output graph of `pvcGridInstance Φ` is $3$-regular. -/
theorem isRegularOfDegree_three_pvcGridInstance (Φ : ThreeSATInstance) :
    (let _ := Classical.decRel (pvcGridInstance Φ).1.2.Adj
     (pvcGridInstance Φ).1.2.IsRegularOfDegree 3) := by
  rcases Nat.eq_zero_or_pos Φ.clauses.length with hM | hM
  · have hg : pvcGridInstance Φ = (⟨4, SimpleGraph.completeGraph (Fin 4)⟩, 3) := by
      simp [pvcGridInstance, hM]
    rw [hg]; dsimp only; intro v
    have hreg : (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree (4 - 1) :=
      SimpleGraph.IsRegularOfDegree.top
    convert hreg v
  · have hg : pvcGridInstance Φ = (pvcNonemptyFinGraph Φ, pvcNonemptyTarget Φ) := by
      simp [pvcGridInstance, Nat.ne_of_gt hM]
    rw [hg]; dsimp only [pvcNonemptyFinGraph]; intro v
    exact (congrArg (fun inst ↦ @SimpleGraph.degree _ _ v inst) (Subsingleton.elim _ _)).trans
      (isRegularOfDegree_three_pvcNonemptyGraph hM v)

end CubicRegularity

/-! ### Section 3: Straight-Line and Wagner Planarity (`IsWagnerPlanar`) -/

section GlobalPlanarity

private def pvcGridCoords (Φ : ThreeSATInstance) (u : Fin (pvcRows Φ * pvcCols Φ * 66)) : ℤ × ℤ :=
  intShift (80 * (pvcCol Φ u : ℤ)) (80 * (pvcRow Φ u : ℤ))
    (pvcTileCoords (pvcTileKind Φ (pvcRow Φ u) (pvcCol Φ u)) (pvcSlot Φ u))

private lemma pvcGridCoords_pvcVid (Φ : ThreeSATInstance) {r c : ℕ} (hr : r < pvcRows Φ)
    (hc : c < pvcCols Φ) (s : Fin 66) :
    pvcGridCoords Φ (pvcVid Φ hr hc s) =
      intShift (80 * (c : ℤ)) (80 * (r : ℤ)) (pvcTileCoords (pvcTileKind Φ r c) s) := by
  simp only [pvcGridCoords, pvcRow_pvcVid, pvcCol_pvcVid, pvcSlot_pvcVid]

private lemma pvcGridCoords_injective (Φ : ThreeSATInstance) :
    Function.Injective (pvcGridCoords Φ) := by
  intro u v heq
  have hbu := pvcTileCoords_box_bounds (pvcTileKind Φ (pvcRow Φ u) (pvcCol Φ u)) (pvcSlot Φ u)
  have hbv := pvcTileCoords_box_bounds (pvcTileKind Φ (pvcRow Φ v) (pvcCol Φ v)) (pvcSlot Φ v)
  have hx := congrArg Prod.fst heq; have hy := congrArg Prod.snd heq
  dsimp only [pvcGridCoords, intShift_def] at hx hy
  have hc_eq : pvcCol Φ u = pvcCol Φ v := by omega
  have hr_eq : pvcRow Φ u = pvcRow Φ v := by omega
  have hs_eq : pvcSlot Φ u = pvcSlot Φ v := by
    rw [hc_eq, hr_eq] at hx hy
    have hpt : pvcTileCoords (pvcTileKind Φ (pvcRow Φ v) (pvcCol Φ v)) (pvcSlot Φ u) =
        pvcTileCoords (pvcTileKind Φ (pvcRow Φ v) (pvcCol Φ v)) (pvcSlot Φ v) :=
      Prod.ext (by omega) (by omega)
    exact pvcTileCoords_injective _ hpt
  exact eq_of_pvcRow_pvcCol_pvcSlot_eq hr_eq hc_eq hs_eq

private lemma segment_re_im_grid (p q : ℤ × ℤ) (t : unitInterval) :
    (_root_.Path.segment (intPointToComplex p) (intPointToComplex q) t).re =
        (p.1 : ℝ) + (t : ℝ) * ((q.1 : ℝ) - (p.1 : ℝ)) ∧
      (_root_.Path.segment (intPointToComplex p) (intPointToComplex q) t).im =
        (p.2 : ℝ) + (t : ℝ) * ((q.2 : ℝ) - (p.2 : ℝ)) := by
  rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, intPointToComplex_re, intPointToComplex_im,
    zero_mul, sub_zero, add_zero]
  constructor <;> ring

private lemma horiz_seg_bounds {x₁ x₂ y₀ : ℤ} (h : x₁ < x₂) {z : ℂ}
    (hz : z ∈ _root_.Path.segment (intPointToComplex (x₁, y₀)) (intPointToComplex (x₂, y₀)) ''
      Set.Ioo (0 : unitInterval) 1) :
    (x₁ : ℝ) < z.re ∧ z.re < (x₂ : ℝ) ∧ z.im = (y₀ : ℝ) := by
  rcases hz with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have ht0' : (0 : ℝ) < (t : ℝ) := ht0; have ht1' : (t : ℝ) < 1 := ht1
  have hxR : (x₁ : ℝ) < (x₂ : ℝ) := by exact_mod_cast h
  obtain ⟨hre, him⟩ := segment_re_im_grid (x₁, y₀) (x₂, y₀) t
  rw [hre, him]; dsimp only
  exact ⟨by nlinarith, by nlinarith, by ring⟩

private lemma vert_seg_bounds {x₀ y₁ y₂ : ℤ} (h : y₁ < y₂) {z : ℂ}
    (hz : z ∈ _root_.Path.segment (intPointToComplex (x₀, y₁)) (intPointToComplex (x₀, y₂)) ''
      Set.Ioo (0 : unitInterval) 1) :
    z.re = (x₀ : ℝ) ∧ (y₁ : ℝ) < z.im ∧ z.im < (y₂ : ℝ) := by
  rcases hz with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have ht0' : (0 : ℝ) < (t : ℝ) := ht0; have ht1' : (t : ℝ) < 1 := ht1
  have hyR : (y₁ : ℝ) < (y₂ : ℝ) := by exact_mod_cast h
  obtain ⟨hre, him⟩ := segment_re_im_grid (x₀, y₁) (x₀, y₂) t
  rw [hre, him]; dsimp only
  exact ⟨by ring, by nlinarith, by nlinarith⟩

private lemma not_in_gap_of_in_box {k m : ℕ} {x : ℝ}
    (hg1 : 80 * (k : ℝ) + 79 < x) (hg2 : x < 80 * (k : ℝ) + 81)
    (hb1 : 80 * (m : ℝ) + 1 ≤ x) (hb2 : x ≤ 80 * (m : ℝ) + 79) : False := by
  rcases le_or_gt m k with hle | hgt
  · have : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
    linarith
  · have : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt
    linarith

private lemma eq_of_closed_boxes_overlap {k₁ k₂ : ℕ} {x : ℝ}
    (h1a : 80 * (k₁ : ℝ) + 1 ≤ x) (h1b : x ≤ 80 * (k₁ : ℝ) + 79)
    (h2a : 80 * (k₂ : ℝ) + 1 ≤ x) (h2b : x ≤ 80 * (k₂ : ℝ) + 79) : k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
    linarith
  · rfl
  · have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hgt
    linarith

private lemma eq_of_gaps_overlap {k₁ k₂ : ℕ} {x : ℝ}
    (h1a : 80 * (k₁ : ℝ) + 79 < x) (h1b : x < 80 * (k₁ : ℝ) + 81)
    (h2a : 80 * (k₂ : ℝ) + 79 < x) (h2b : x < 80 * (k₂ : ℝ) + 81) : k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
    linarith
  · rfl
  · have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hgt
    linarith

private inductive DirEdgeGeom (Φ : ThreeSATInstance) (u v : Fin (pvcRows Φ * pvcCols Φ * 66))
    (z : ℂ) : Prop
  | intra (hr : pvcRow Φ v = pvcRow Φ u) (hc : pvcCol Φ v = pvcCol Φ u)
      (hadj :
        (pvcTileGraph (pvcTileKind Φ (pvcRow Φ u) (pvcCol Φ u))).Adj (pvcSlot Φ u) (pvcSlot Φ v))
      (hx1 : 80 * (pvcCol Φ u : ℝ) + 1 < z.re) (hx2 : z.re < 80 * (pvcCol Φ u : ℝ) + 79)
      (hy1 : 80 * (pvcRow Φ u : ℝ) + 1 < z.im) (hy2 : z.im < 80 * (pvcRow Φ u : ℝ) + 79)
  | cap (d : Fin 4) (hr : pvcRow Φ v = pvcRow Φ u) (hc : pvcCol Φ v = pvcCol Φ u)
      (hsu : (pvcSlot Φ u).val = 2 * d.val) (hsv : (pvcSlot Φ v).val = 2 * d.val + 1)
      (hx1 : 80 * (pvcCol Φ u : ℝ) + 1 ≤ z.re) (hx2 : z.re ≤ 80 * (pvcCol Φ u : ℝ) + 79)
      (hy1 : 80 * (pvcRow Φ u : ℝ) + 1 ≤ z.im) (hy2 : z.im ≤ 80 * (pvcRow Φ u : ℝ) + 79)
      (hside :
        (d = 0 ∧ z.im = 80 * (pvcRow Φ u : ℝ) + 1 ∧
          80 * (pvcCol Φ u : ℝ) + 35 < z.re ∧ z.re < 80 * (pvcCol Φ u : ℝ) + 45) ∨
        (d = 1 ∧ z.im = 80 * (pvcRow Φ u : ℝ) + 79 ∧
          80 * (pvcCol Φ u : ℝ) + 35 < z.re ∧ z.re < 80 * (pvcCol Φ u : ℝ) + 45) ∨
        (d = 2 ∧ z.re = 80 * (pvcCol Φ u : ℝ) + 1 ∧
          80 * (pvcRow Φ u : ℝ) + 35 < z.im ∧ z.im < 80 * (pvcRow Φ u : ℝ) + 45) ∨
        (d = 3 ∧ z.re = 80 * (pvcCol Φ u : ℝ) + 79 ∧
          80 * (pvcRow Φ u : ℝ) + 35 < z.im ∧ z.im < 80 * (pvcRow Φ u : ℝ) + 45))
  | vlink (b : Bool) (hr : pvcRow Φ v = pvcRow Φ u + 1) (hc : pvcCol Φ v = pvcCol Φ u)
      (hsu : (pvcSlot Φ u).val = if b then 3 else 2) (hsv : (pvcSlot Φ v).val = if b then 1 else 0)
      (hx : z.re = 80 * (pvcCol Φ u : ℝ) + if b then 45 else 35)
      (hy1 : 80 * (pvcRow Φ u : ℝ) + 79 < z.im) (hy2 : z.im < 80 * (pvcRow Φ u : ℝ) + 81)
  | hlink (b : Bool) (hr : pvcRow Φ v = pvcRow Φ u) (hc : pvcCol Φ v = pvcCol Φ u + 1)
      (hsu : (pvcSlot Φ u).val = if b then 7 else 6) (hsv : (pvcSlot Φ v).val = if b then 5 else 4)
      (hx1 : 80 * (pvcCol Φ u : ℝ) + 79 < z.re) (hx2 : z.re < 80 * (pvcCol Φ u : ℝ) + 81)
      (hy : z.im = 80 * (pvcRow Φ u : ℝ) + if b then 45 else 35)

private lemma dirEdgeGeom_of_mem_seg {Φ : ThreeSATInstance}
    {u v : Fin (pvcRows Φ * pvcCols Φ * 66)} (hdir : pvcDirAdj Φ u.val v.val = true) {z : ℂ}
    (hz : z ∈ _root_.Path.segment (intPointToComplex (pvcGridCoords Φ u))
      (intPointToComplex (pvcGridCoords Φ v)) '' Set.Ioo (0 : unitInterval) 1) :
    DirEdgeGeom Φ u v z := by
  let ru := pvcRow Φ u; let cu := pvcCol Φ u; let su := pvcSlot Φ u
  let rv := pvcRow Φ v; let cv := pvcCol Φ v; let sv := pvcSlot Φ v
  have hp_u := pvcTileCoords_ports (pvcTileKind Φ ru cu)
  have hp_v := pvcTileCoords_ports (pvcTileKind Φ rv cv)
  rcases (pvcDirAdj_iff Φ u v).mp hdir with
    ⟨hr_eq, hc_eq, ht | hb0 | hb1 | hb2 | hb3⟩ | ⟨hr_eq, hc_eq, hv⟩ | ⟨hr_eq, hc_eq, hh⟩
  · have hcu : pvcGridCoords Φ v =
        intShift (80 * (cu : ℤ)) (80 * (ru : ℤ)) (pvcTileCoords (pvcTileKind Φ ru cu) sv) := by
      dsimp only [pvcGridCoords]; rw [← hr_eq, ← hc_eq]
    rw [hcu] at hz
    have hbox := segment_intShift_pvcTileCoords_mem_openBox ht hz
    simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at hbox
    exact .intra hr_eq.symm hc_eq.symm ht hbox.1 hbox.2.1 hbox.2.2.1 hbox.2.2.2
  · have hsu : su = 0 := Fin.ext hb0.2.1; have hsv : sv = 1 := Fin.ext hb0.2.2
    have hpu : pvcGridCoords Φ u = (80 * (cu : ℤ) + 35, 80 * (ru : ℤ) + 1) := by
      dsimp only [pvcGridCoords, intShift_def]; rw [show pvcSlot Φ u = 0 from hsu, hp_u.1]
    have hpv : pvcGridCoords Φ v = (80 * (cu : ℤ) + 45, 80 * (ru : ℤ) + 1) := by
      dsimp only [pvcGridCoords, intShift_def]
      rw [← hr_eq, ← hc_eq, show pvcSlot Φ v = 1 from hsv, hp_u.2.1]
    rw [hpu, hpv] at hz
    obtain ⟨hx1, hx2, hy⟩ := horiz_seg_bounds (by omega) hz
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_one]
      at hx1 hx2 hy
    exact .cap 0 hr_eq.symm hc_eq.symm hb0.2.1 hb0.2.2 (by linarith) (by linarith)
      (by linarith) (by linarith) (Or.inl ⟨rfl, hy, hx1, hx2⟩)
  · have hsu : su = 2 := Fin.ext hb1.2.1; have hsv : sv = 3 := Fin.ext hb1.2.2
    have hpu : pvcGridCoords Φ u = (80 * (cu : ℤ) + 35, 80 * (ru : ℤ) + 79) := by
      dsimp only [pvcGridCoords, intShift_def]; rw [show pvcSlot Φ u = 2 from hsu, hp_u.2.2.1]
    have hpv : pvcGridCoords Φ v = (80 * (cu : ℤ) + 45, 80 * (ru : ℤ) + 79) := by
      dsimp only [pvcGridCoords, intShift_def]
      rw [← hr_eq, ← hc_eq, show pvcSlot Φ v = 3 from hsv, hp_u.2.2.2.1]
    rw [hpu, hpv] at hz
    obtain ⟨hx1, hx2, hy⟩ := horiz_seg_bounds (by omega) hz
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at hx1 hx2 hy
    exact .cap 1 hr_eq.symm hc_eq.symm hb1.2.1 hb1.2.2 (by linarith) (by linarith)
      (by linarith) (by linarith) (Or.inr (Or.inl ⟨rfl, hy, hx1, hx2⟩))
  · have hsu : su = 4 := Fin.ext hb2.2.1; have hsv : sv = 5 := Fin.ext hb2.2.2
    have hpu : pvcGridCoords Φ u = (80 * (cu : ℤ) + 1, 80 * (ru : ℤ) + 35) := by
      dsimp only [pvcGridCoords, intShift_def]; rw [show pvcSlot Φ u = 4 from hsu, hp_u.2.2.2.2.1]
    have hpv : pvcGridCoords Φ v = (80 * (cu : ℤ) + 1, 80 * (ru : ℤ) + 45) := by
      dsimp only [pvcGridCoords, intShift_def]
      rw [← hr_eq, ← hc_eq, show pvcSlot Φ v = 5 from hsv, hp_u.2.2.2.2.2.1]
    rw [hpu, hpv] at hz
    obtain ⟨hx, hy1, hy2⟩ := vert_seg_bounds (by omega) hz
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_one]
      at hx hy1 hy2
    exact .cap 2 hr_eq.symm hc_eq.symm hb2.2.1 hb2.2.2 (by linarith) (by linarith)
      (by linarith) (by linarith) (Or.inr (Or.inr (Or.inl ⟨rfl, hx, hy1, hy2⟩)))
  · have hsu : su = 6 := Fin.ext hb3.2.1; have hsv : sv = 7 := Fin.ext hb3.2.2
    have hpu : pvcGridCoords Φ u = (80 * (cu : ℤ) + 79, 80 * (ru : ℤ) + 35) := by
      dsimp only [pvcGridCoords, intShift_def]
      rw [show pvcSlot Φ u = 6 from hsu, hp_u.2.2.2.2.2.2.1]
    have hpv : pvcGridCoords Φ v = (80 * (cu : ℤ) + 79, 80 * (ru : ℤ) + 45) := by
      dsimp only [pvcGridCoords, intShift_def]
      rw [← hr_eq, ← hc_eq, show pvcSlot Φ v = 7 from hsv, hp_u.2.2.2.2.2.2.2]
    rw [hpu, hpv] at hz
    obtain ⟨hx, hy1, hy2⟩ := vert_seg_bounds (by omega) hz
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at hx hy1 hy2
    exact .cap 3 hr_eq.symm hc_eq.symm hb3.2.1 hb3.2.2 (by linarith) (by linarith)
      (by linarith) (by linarith) (Or.inr (Or.inr (Or.inr ⟨rfl, hx, hy1, hy2⟩)))
  · rcases hv with ⟨h2, h0⟩ | ⟨h3, h1⟩
    · have hpu : pvcGridCoords Φ u = (80 * (cu : ℤ) + 35, 80 * (ru : ℤ) + 79) := by
        dsimp only [pvcGridCoords, intShift_def]
        rw [show pvcSlot Φ u = 2 from Fin.ext h2, hp_u.2.2.1]
      have hpv : pvcGridCoords Φ v = (80 * (cu : ℤ) + 35, 80 * (ru : ℤ) + 81) := by
        dsimp only [pvcGridCoords, intShift_def]
        rw [show pvcSlot Φ v = 0 from Fin.ext h0, hp_v.1, hr_eq, hc_eq]
        exact Prod.ext rfl (by push_cast; ring)
      rw [hpu, hpv] at hz
      obtain ⟨hx, hy1, hy2⟩ := vert_seg_bounds (by omega) hz
      simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at hx hy1 hy2
      exact .vlink false hr_eq hc_eq h2 h0 hx hy1 hy2
    · have hpu : pvcGridCoords Φ u = (80 * (cu : ℤ) + 45, 80 * (ru : ℤ) + 79) := by
        dsimp only [pvcGridCoords, intShift_def]
        rw [show pvcSlot Φ u = 3 from Fin.ext h3, hp_u.2.2.2.1]
      have hpv : pvcGridCoords Φ v = (80 * (cu : ℤ) + 45, 80 * (ru : ℤ) + 81) := by
        dsimp only [pvcGridCoords, intShift_def]
        rw [show pvcSlot Φ v = 1 from Fin.ext h1, hp_v.2.1, hr_eq, hc_eq]
        exact Prod.ext rfl (by push_cast; ring)
      rw [hpu, hpv] at hz
      obtain ⟨hx, hy1, hy2⟩ := vert_seg_bounds (by omega) hz
      simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at hx hy1 hy2
      exact .vlink true hr_eq hc_eq h3 h1 hx hy1 hy2
  · rcases hh with ⟨h6, h4⟩ | ⟨h7, h5⟩
    · have hpu : pvcGridCoords Φ u = (80 * (cu : ℤ) + 79, 80 * (ru : ℤ) + 35) := by
        dsimp only [pvcGridCoords, intShift_def]
        rw [show pvcSlot Φ u = 6 from Fin.ext h6, hp_u.2.2.2.2.2.2.1]
      have hpv : pvcGridCoords Φ v = (80 * (cu : ℤ) + 81, 80 * (ru : ℤ) + 35) := by
        dsimp only [pvcGridCoords, intShift_def]
        rw [show pvcSlot Φ v = 4 from Fin.ext h4, hp_v.2.2.2.2.1, hr_eq, hc_eq]
        exact Prod.ext (by push_cast; ring) rfl
      rw [hpu, hpv] at hz
      obtain ⟨hx1, hx2, hy⟩ := horiz_seg_bounds (by omega) hz
      simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at hx1 hx2 hy
      exact .hlink false hr_eq hc_eq h6 h4 hx1 hx2 hy
    · have hpu : pvcGridCoords Φ u = (80 * (cu : ℤ) + 79, 80 * (ru : ℤ) + 45) := by
        dsimp only [pvcGridCoords, intShift_def]
        rw [show pvcSlot Φ u = 7 from Fin.ext h7, hp_u.2.2.2.2.2.2.2]
      have hpv : pvcGridCoords Φ v = (80 * (cu : ℤ) + 81, 80 * (ru : ℤ) + 45) := by
        dsimp only [pvcGridCoords, intShift_def]
        rw [show pvcSlot Φ v = 5 from Fin.ext h5, hp_v.2.2.2.2.2.1, hr_eq, hc_eq]
        exact Prod.ext (by push_cast; ring) rfl
      rw [hpu, hpv] at hz
      obtain ⟨hx1, hx2, hy⟩ := horiz_seg_bounds (by omega) hz
      simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at hx1 hx2 hy
      exact .hlink true hr_eq hc_eq h7 h5 hx1 hx2 hy

private lemma not_mem_dir_seg {Φ : ThreeSATInstance}
    {u v : Fin (pvcRows Φ * pvcCols Φ * 66)} (hdir : pvcDirAdj Φ u.val v.val = true)
    (w : Fin (pvcRows Φ * pvcCols Φ * 66)) :
    intPointToComplex (pvcGridCoords Φ w) ∉
      _root_.Path.segment (intPointToComplex (pvcGridCoords Φ u))
        (intPointToComplex (pvcGridCoords Φ v)) '' Set.Ioo (0 : unitInterval) 1 := by
  intro hz
  have hbw := pvcTileCoords_box_bounds (pvcTileKind Φ (pvcRow Φ w) (pvcCol Φ w)) (pvcSlot Φ w)
  have hpw := pvcTileCoords_ports (pvcTileKind Φ (pvcRow Φ w) (pvcCol Φ w))
  set xw := (pvcTileCoords (pvcTileKind Φ (pvcRow Φ w) (pvcCol Φ w)) (pvcSlot Φ w)).1
  set yw := (pvcTileCoords (pvcTileKind Φ (pvcRow Φ w) (pvcCol Φ w)) (pvcSlot Φ w)).2
  have hw_re : (intPointToComplex (pvcGridCoords Φ w)).re = 80 * (pvcCol Φ w : ℝ) + (xw : ℝ) := by
    simp [pvcGridCoords, intShift_def, xw]
  have hw_im : (intPointToComplex (pvcGridCoords Φ w)).im = 80 * (pvcRow Φ w : ℝ) + (yw : ℝ) := by
    simp [pvcGridCoords, intShift_def, yw]
  have hxw1 : (1 : ℝ) ≤ (xw : ℝ) := by exact_mod_cast hbw.1
  have hxw79 : (xw : ℝ) ≤ 79 := by exact_mod_cast hbw.2.1
  have hyw1 : (1 : ℝ) ≤ (yw : ℝ) := by exact_mod_cast hbw.2.2.1
  have hyw79 : (yw : ℝ) ≤ 79 := by exact_mod_cast hbw.2.2.2.1
  have hwx1 : 80 * (pvcCol Φ w : ℝ) + 1 ≤ (intPointToComplex (pvcGridCoords Φ w)).re := by
    rw [hw_re]; linarith
  have hwx2 : (intPointToComplex (pvcGridCoords Φ w)).re ≤ 80 * (pvcCol Φ w : ℝ) + 79 := by
    rw [hw_re]; linarith
  have hwy1 : 80 * (pvcRow Φ w : ℝ) + 1 ≤ (intPointToComplex (pvcGridCoords Φ w)).im := by
    rw [hw_im]; linarith
  have hwy2 : (intPointToComplex (pvcGridCoords Φ w)).im ≤ 80 * (pvcRow Φ w : ℝ) + 79 := by
    rw [hw_im]; linarith
  rcases dirEdgeGeom_of_mem_seg hdir hz with
    ⟨hr_v, hc_v, hadj, hx1, hx2, hy1, hy2⟩ |
    ⟨d, _, _, _, _, hx1, hx2, hy1, hy2, hside⟩ |
    ⟨b, _, _, _, _, _, hy1, hy2⟩ |
    ⟨b, _, _, _, _, hx1, hx2, _⟩
  · have hc_eq := eq_of_closed_boxes_overlap hx1.le hx2.le hwx1 hwx2
    have hr_eq := eq_of_closed_boxes_overlap hy1.le hy2.le hwy1 hwy2
    have hvc : pvcGridCoords Φ v =
        intShift (80 * (pvcCol Φ u : ℤ)) (80 * (pvcRow Φ u : ℤ))
          (pvcTileCoords (pvcTileKind Φ (pvcRow Φ u) (pvcCol Φ u)) (pvcSlot Φ v)) := by
      dsimp only [pvcGridCoords]; rw [hr_v, hc_v]
    have hwc : pvcGridCoords Φ w =
        intShift (80 * (pvcCol Φ u : ℤ)) (80 * (pvcRow Φ u : ℤ))
          (pvcTileCoords (pvcTileKind Φ (pvcRow Φ u) (pvcCol Φ u)) (pvcSlot Φ w)) := by
      dsimp only [pvcGridCoords]; rw [← hr_eq, ← hc_eq]
    rw [hvc, hwc] at hz
    exact pvcTileGraph_not_mem_segment_Ioo hadj (pvcSlot Φ w) _ _ hz
  · have hc_eq := eq_of_closed_boxes_overlap hx1 hx2 hwx1 hwx2
    have hr_eq := eq_of_closed_boxes_overlap hy1 hy2 hwy1 hwy2
    rw [hw_re, hw_im, ← hc_eq, ← hr_eq] at hside
    rcases hside with ⟨_, him, hre1, hre2⟩ | ⟨_, him, hre1, hre2⟩ |
      ⟨_, hre, him1, him2⟩ | ⟨_, hre, him1, him2⟩
    · have hyw_eq : yw = 1 := by exact_mod_cast (by linarith : (yw : ℝ) = 1)
      rcases hbw.2.2.2.2.2.2.1 hyw_eq with hs | hs
      · have hxv : (xw : ℝ) = 35 := by exact_mod_cast (show xw = 35 by simp [xw, hs, hpw.1])
        linarith
      · have hxv : (xw : ℝ) = 45 := by exact_mod_cast (show xw = 45 by simp [xw, hs, hpw.2.1])
        linarith
    · have hyw_eq : yw = 79 := by exact_mod_cast (by linarith : (yw : ℝ) = 79)
      rcases hbw.2.2.2.2.2.2.2 hyw_eq with hs | hs
      · have hxv : (xw : ℝ) = 35 := by exact_mod_cast (show xw = 35 by simp [xw, hs, hpw.2.2.1])
        linarith
      · have hxv : (xw : ℝ) = 45 := by exact_mod_cast (show xw = 45 by simp [xw, hs, hpw.2.2.2.1])
        linarith
    · have hxw_eq : xw = 1 := by exact_mod_cast (by linarith : (xw : ℝ) = 1)
      rcases hbw.2.2.2.2.1 hxw_eq with hs | hs
      · have hyv : (yw : ℝ) = 35 := by
          exact_mod_cast (show yw = 35 by simp [yw, hs, hpw.2.2.2.2.1])
        linarith
      · have hyv : (yw : ℝ) = 45 := by
          exact_mod_cast (show yw = 45 by simp [yw, hs, hpw.2.2.2.2.2.1])
        linarith
    · have hxw_eq : xw = 79 := by exact_mod_cast (by linarith : (xw : ℝ) = 79)
      rcases hbw.2.2.2.2.2.1 hxw_eq with hs | hs
      · have hyv : (yw : ℝ) = 35 := by
          exact_mod_cast (show yw = 35 by simp [yw, hs, hpw.2.2.2.2.2.2.1])
        linarith
      · have hyv : (yw : ℝ) = 45 := by
          exact_mod_cast (show yw = 45 by simp [yw, hs, hpw.2.2.2.2.2.2.2])
        linarith
  · exact not_in_gap_of_in_box hy1 hy2 hwy1 hwy2
  · exact not_in_gap_of_in_box hx1 hx2 hwx1 hwx2

private lemma disjoint_dir_segs {Φ : ThreeSATInstance}
    {u₁ v₁ u₂ v₂ : Fin (pvcRows Φ * pvcCols Φ * 66)}
    (hd₁ : pvcDirAdj Φ u₁.val v₁.val = true) (hd₂ : pvcDirAdj Φ u₂.val v₂.val = true)
    (hne : s(u₁, v₁) ≠ s(u₂, v₂)) :
    Disjoint
      (_root_.Path.segment (intPointToComplex (pvcGridCoords Φ u₁))
        (intPointToComplex (pvcGridCoords Φ v₁)) '' Set.Ioo (0 : unitInterval) 1)
      (_root_.Path.segment (intPointToComplex (pvcGridCoords Φ u₂))
        (intPointToComplex (pvcGridCoords Φ v₂)) '' Set.Ioo (0 : unitInterval) 1) := by
  refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
  have hg₁ := dirEdgeGeom_of_mem_seg hd₁ hz₁
  have hg₂ := dirEdgeGeom_of_mem_seg hd₂ hz₂
  rcases hg₁ with
    ⟨hr1, hc1, hadj1, hx1a, hx1b, hy1a, hy1b⟩ |
    ⟨d1, hr1, hc1, hsu1, hsv1, hx1a, hx1b, hy1a, hy1b, hside1⟩ |
    ⟨b1, hr1, hc1, hsu1, hsv1, hx1, hy1a, hy1b⟩ |
    ⟨b1, hr1, hc1, hsu1, hsv1, hx1a, hx1b, hy1⟩ <;>
  rcases hg₂ with
    ⟨hr2, hc2, hadj2, hx2a, hx2b, hy2a, hy2b⟩ |
    ⟨d2, hr2, hc2, hsu2, hsv2, hx2a, hx2b, hy2a, hy2b, hside2⟩ |
    ⟨b2, hr2, hc2, hsu2, hsv2, hx2, hy2a, hy2b⟩ |
    ⟨b2, hr2, hc2, hsu2, hsv2, hx2a, hx2b, hy2⟩
  · -- intra vs intra
    have hc_eq := eq_of_closed_boxes_overlap hx1a.le hx1b.le hx2a.le hx2b.le
    have hr_eq := eq_of_closed_boxes_overlap hy1a.le hy1b.le hy2a.le hy2b.le
    have hne_s : s(pvcSlot Φ u₁, pvcSlot Φ v₁) ≠ s(pvcSlot Φ u₂, pvcSlot Φ v₂) := by
      intro hs; apply hne
      rw [Sym2.eq_iff] at hs ⊢
      rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inl ⟨eq_of_pvcRow_pvcCol_pvcSlot_eq hr_eq hc_eq ha,
          eq_of_pvcRow_pvcCol_pvcSlot_eq (by omega) (by omega) hb⟩
      · exact Or.inr ⟨eq_of_pvcRow_pvcCol_pvcSlot_eq (by omega) (by omega) ha,
          eq_of_pvcRow_pvcCol_pvcSlot_eq (by omega) (by omega) hb⟩
    have hv1c : pvcGridCoords Φ v₁ =
        intShift (80 * (pvcCol Φ u₁ : ℤ)) (80 * (pvcRow Φ u₁ : ℤ))
          (pvcTileCoords (pvcTileKind Φ (pvcRow Φ u₁) (pvcCol Φ u₁)) (pvcSlot Φ v₁)) := by
      dsimp only [pvcGridCoords]; rw [hr1, hc1]
    have hu2c : pvcGridCoords Φ u₂ =
        intShift (80 * (pvcCol Φ u₁ : ℤ)) (80 * (pvcRow Φ u₁ : ℤ))
          (pvcTileCoords (pvcTileKind Φ (pvcRow Φ u₁) (pvcCol Φ u₁)) (pvcSlot Φ u₂)) := by
      dsimp only [pvcGridCoords]; rw [← hr_eq, ← hc_eq]
    have hv2c : pvcGridCoords Φ v₂ =
        intShift (80 * (pvcCol Φ u₁ : ℤ)) (80 * (pvcRow Φ u₁ : ℤ))
          (pvcTileCoords (pvcTileKind Φ (pvcRow Φ u₁) (pvcCol Φ u₁)) (pvcSlot Φ v₂)) := by
      dsimp only [pvcGridCoords]; rw [hr2, hc2, ← hr_eq, ← hc_eq]
    have hadj2' : (pvcTileGraph (pvcTileKind Φ (pvcRow Φ u₁) (pvcCol Φ u₁))).Adj
        (pvcSlot Φ u₂) (pvcSlot Φ v₂) := by rwa [hr_eq, hc_eq]
    rw [hv1c] at hz₁; rw [hu2c, hv2c] at hz₂
    exact Set.disjoint_left.mp
      (pvcTileGraph_disjoint_segment_Ioo hadj1 hadj2' hne_s _ _) hz₁ hz₂
  · -- intra vs cap
    have hc_eq := eq_of_closed_boxes_overlap hx1a.le hx1b.le hx2a hx2b
    have hr_eq := eq_of_closed_boxes_overlap hy1a.le hy1b.le hy2a hy2b
    rw [← hc_eq, ← hr_eq] at hside2
    rcases hside2 with ⟨_, h, _, _⟩ | ⟨_, h, _, _⟩ | ⟨_, h, _, _⟩ | ⟨_, h, _, _⟩ <;> linarith
  · exact not_in_gap_of_in_box hy2a hy2b hy1a.le hy1b.le
  · exact not_in_gap_of_in_box hx2a hx2b hx1a.le hx1b.le
  · -- cap vs intra
    have hc_eq := eq_of_closed_boxes_overlap hx1a hx1b hx2a.le hx2b.le
    have hr_eq := eq_of_closed_boxes_overlap hy1a hy1b hy2a.le hy2b.le
    rw [hc_eq, hr_eq] at hside1
    rcases hside1 with ⟨_, h, _, _⟩ | ⟨_, h, _, _⟩ | ⟨_, h, _, _⟩ | ⟨_, h, _, _⟩ <;> linarith
  · -- cap vs cap
    have hc_eq := eq_of_closed_boxes_overlap hx1a hx1b hx2a hx2b
    have hr_eq := eq_of_closed_boxes_overlap hy1a hy1b hy2a hy2b
    rw [← hc_eq, ← hr_eq] at hside2
    have hd_eq : d1 = d2 := by
      rcases hside1 with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ <;>
      rcases hside2 with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ <;>
      first | rfl | linarith
    subst hd_eq
    apply hne; rw [Sym2.eq_iff]; refine Or.inl ⟨?_, ?_⟩
    · exact eq_of_pvcRow_pvcCol_pvcSlot_eq hr_eq hc_eq (Fin.ext (by omega))
    · exact eq_of_pvcRow_pvcCol_pvcSlot_eq (by omega) (by omega) (Fin.ext (by omega))
  · exact not_in_gap_of_in_box hy2a hy2b hy1a hy1b
  · exact not_in_gap_of_in_box hx2a hx2b hx1a hx1b
  · exact not_in_gap_of_in_box hy1a hy1b hy2a.le hy2b.le
  · exact not_in_gap_of_in_box hy1a hy1b hy2a hy2b
  · -- vlink vs vlink
    have hr_eq := eq_of_gaps_overlap hy1a hy1b hy2a hy2b
    have hbx1 : 80 * (pvcCol Φ u₁ : ℝ) + 1 ≤ z.re ∧ z.re ≤ 80 * (pvcCol Φ u₁ : ℝ) + 79 := by
      cases b1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx1 <;> constructor <;> linarith
    have hbx2 : 80 * (pvcCol Φ u₂ : ℝ) + 1 ≤ z.re ∧ z.re ≤ 80 * (pvcCol Φ u₂ : ℝ) + 79 := by
      cases b2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx2 <;> constructor <;> linarith
    have hc_eq := eq_of_closed_boxes_overlap hbx1.1 hbx1.2 hbx2.1 hbx2.2
    have hb_eq : b1 = b2 := by
      rw [← hc_eq] at hx2
      cases b1 <;> cases b2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx1 hx2 <;>
        first | rfl | linarith
    subst hb_eq
    apply hne; rw [Sym2.eq_iff]; refine Or.inl ⟨?_, ?_⟩
    · exact eq_of_pvcRow_pvcCol_pvcSlot_eq hr_eq hc_eq (Fin.ext (by omega))
    · exact eq_of_pvcRow_pvcCol_pvcSlot_eq (by omega) (by omega) (Fin.ext (by omega))
  · -- vlink vs hlink
    have hbx1 : 80 * (pvcCol Φ u₁ : ℝ) + 1 ≤ z.re ∧ z.re ≤ 80 * (pvcCol Φ u₁ : ℝ) + 79 := by
      cases b1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx1 <;> constructor <;> linarith
    exact not_in_gap_of_in_box hx2a hx2b hbx1.1 hbx1.2
  · exact not_in_gap_of_in_box hx1a hx1b hx2a.le hx2b.le
  · exact not_in_gap_of_in_box hx1a hx1b hx2a hx2b
  · -- hlink vs vlink
    have hby1 : 80 * (pvcRow Φ u₁ : ℝ) + 1 ≤ z.im ∧ z.im ≤ 80 * (pvcRow Φ u₁ : ℝ) + 79 := by
      cases b1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hy1 <;> constructor <;> linarith
    exact not_in_gap_of_in_box hy2a hy2b hby1.1 hby1.2
  · -- hlink vs hlink
    have hc_eq := eq_of_gaps_overlap hx1a hx1b hx2a hx2b
    have hby1 : 80 * (pvcRow Φ u₁ : ℝ) + 1 ≤ z.im ∧ z.im ≤ 80 * (pvcRow Φ u₁ : ℝ) + 79 := by
      cases b1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hy1 <;> constructor <;> linarith
    have hby2 : 80 * (pvcRow Φ u₂ : ℝ) + 1 ≤ z.im ∧ z.im ≤ 80 * (pvcRow Φ u₂ : ℝ) + 79 := by
      cases b2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hy2 <;> constructor <;> linarith
    have hr_eq := eq_of_closed_boxes_overlap hby1.1 hby1.2 hby2.1 hby2.2
    have hb_eq : b1 = b2 := by
      rw [← hr_eq] at hy2
      cases b1 <;> cases b2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hy1 hy2 <;>
        first | rfl | linarith
    subst hb_eq
    apply hne; rw [Sym2.eq_iff]; refine Or.inl ⟨?_, ?_⟩
    · exact eq_of_pvcRow_pvcCol_pvcSlot_eq hr_eq hc_eq (Fin.ext (by omega))
    · exact eq_of_pvcRow_pvcCol_pvcSlot_eq (by omega) (by omega) (Fin.ext (by omega))

private lemma isStraightLinePlanar_pvcNonemptyGraph (Φ : ThreeSATInstance) :
    (pvcNonemptyGraph Φ).IsStraightLinePlanar := by
  let ν : Fin (pvcRows Φ * pvcCols Φ * 66) → ℂ := fun u ↦ intPointToComplex (pvcGridCoords Φ u)
  have hinj : Function.Injective ν := intPointToComplex_injective.comp (pvcGridCoords_injective Φ)
  refine ⟨ν, SimpleGraph.isPlanarDrawing_iff.mpr ⟨hinj,
    fun u v h ↦ _root_.Path.segment_injective_of_ne (hinj.ne h.ne),
    fun u v _ ↦ by rw [← _root_.Path.segment_symm, _root_.Path.symm_range], ?_, ?_⟩⟩
  · intro u v huv w hz
    change pvcGridAdjBool Φ u.val v.val = true at huv
    simp only [pvcGridAdjBool, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      Bool.or_eq_true] at huv
    rcases huv.2 with hd | hd
    · exact not_mem_dir_seg hd w hz
    · rw [segment_image_Ioo_symm (ν v) (ν u)] at hz
      exact not_mem_dir_seg hd w hz
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne
    change pvcGridAdjBool Φ u₁.val v₁.val = true at h₁
    change pvcGridAdjBool Φ u₂.val v₂.val = true at h₂
    simp only [pvcGridAdjBool, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      Bool.or_eq_true] at h₁ h₂
    rcases h₁.2 with hd₁ | hd₁ <;> rcases h₂.2 with hd₂ | hd₂
    · exact disjoint_dir_segs hd₁ hd₂ hne
    · rw [segment_image_Ioo_symm (ν v₂) (ν u₂)]
      exact disjoint_dir_segs hd₁ hd₂ fun h ↦ hne (h.trans Sym2.eq_swap)
    · rw [segment_image_Ioo_symm (ν v₁) (ν u₁)]
      exact disjoint_dir_segs hd₁ hd₂ fun h ↦ hne (Sym2.eq_swap.trans h)
    · rw [segment_image_Ioo_symm (ν v₁) (ν u₁), segment_image_Ioo_symm (ν v₂) (ν u₂)]
      exact disjoint_dir_segs hd₁ hd₂ fun h ↦ hne (Sym2.eq_swap.trans (h.trans Sym2.eq_swap))

/-- Every output graph of `pvcGridInstance Φ` is Wagner-planar (`IsWagnerPlanar`). -/
theorem isWagnerPlanar_pvcGridInstance (Φ : ThreeSATInstance) :
    (pvcGridInstance Φ).1.2.IsWagnerPlanar := by
  rcases Nat.eq_zero_or_pos Φ.clauses.length with hM | hM
  · have hg : pvcGridInstance Φ = (⟨4, SimpleGraph.completeGraph (Fin 4)⟩, 3) := by
      simp [pvcGridInstance, hM]
    rw [hg]
    exact SimpleGraph.isWagnerPlanar_of_card_le_four (SimpleGraph.completeGraph (Fin 4)) (by decide)
  · have hg : pvcGridInstance Φ = (pvcNonemptyFinGraph Φ, pvcNonemptyTarget Φ) := by
      simp [pvcGridInstance, Nat.ne_of_gt hM]
    rw [hg]
    exact (isStraightLinePlanar_pvcNonemptyGraph Φ).isTopologicallyPlanar.isWagnerPlanar

end GlobalPlanarity

/-! ### Section 4: `2`-Vertex-Connectivity (`IsVertexConnected 2`) -/

section TwoVertexConnectivity

private lemma cell_ne_z {Φ : ThreeSATInstance} {z : Fin (pvcRows Φ * pvcCols Φ * 66)}
    {r c : ℕ} (hr : r < pvcRows Φ) (hc : c < pvcCols Φ)
    (hne : (r, c) ≠ (pvcRow Φ z, pvcCol Φ z)) (s : Fin 66) :
    pvcVid Φ hr hc s ≠ z := by
  intro heq; apply hne
  rw [← heq, pvcRow_pvcVid, pvcCol_pvcVid]

private lemma intact_tile_reachable {Φ : ThreeSATInstance}
    (z : Fin (pvcRows Φ * pvcCols Φ * 66)) {r c : ℕ} (hr : r < pvcRows Φ) (hc : c < pvcCols Φ)
    (hne : (r, c) ≠ (pvcRow Φ z, pvcCol Φ z)) (s₁ s₂ : Fin 66) :
    ((pvcNonemptyGraph Φ).induce ({z}ᶜ : Set _)).Reachable
      ⟨pvcVid Φ hr hc s₁, cell_ne_z hr hc hne s₁⟩
      ⟨pvcVid Φ hr hc s₂, cell_ne_z hr hc hne s₂⟩ := by
  obtain ⟨W⟩ := (pvcTileGraph_connected (pvcTileKind Φ r c)).preconnected s₁ s₂
  induction W with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b d hadj _ ih =>
    have hg : ((pvcNonemptyGraph Φ).induce ({z}ᶜ : Set _)).Adj
        ⟨pvcVid Φ hr hc a, cell_ne_z hr hc hne a⟩
        ⟨pvcVid Φ hr hc b, cell_ne_z hr hc hne b⟩ :=
      (pvcAdj_same_cell_iff hr hc a b).mpr (Or.inl hadj)
    exact hg.reachable.trans ih

private lemma intact_step_vert {Φ : ThreeSATInstance}
    (z : Fin (pvcRows Φ * pvcCols Φ * 66)) {r c : ℕ} (hr : r < pvcRows Φ)
    (hr1 : r + 1 < pvcRows Φ) (hc : c < pvcCols Φ)
    (h1 : (r, c) ≠ (pvcRow Φ z, pvcCol Φ z)) (h2 : (r + 1, c) ≠ (pvcRow Φ z, pvcCol Φ z)) :
    ((pvcNonemptyGraph Φ).induce ({z}ᶜ : Set _)).Reachable
      ⟨pvcVid Φ hr hc 0, cell_ne_z hr hc h1 0⟩
      ⟨pvcVid Φ hr1 hc 0, cell_ne_z hr1 hc h2 0⟩ := by
  have h02 := intact_tile_reachable z hr hc h1 0 2
  have hlink : ((pvcNonemptyGraph Φ).induce ({z}ᶜ : Set _)).Adj
      ⟨pvcVid Φ hr hc 2, cell_ne_z hr hc h1 2⟩
      ⟨pvcVid Φ hr1 hc 0, cell_ne_z hr1 hc h2 0⟩ :=
    pvcAdj_vert_link hr hr1 hc (Or.inl ⟨rfl, rfl⟩)
  exact h02.trans hlink.reachable

private lemma intact_step_horiz {Φ : ThreeSATInstance}
    (z : Fin (pvcRows Φ * pvcCols Φ * 66)) {r c : ℕ} (hr : r < pvcRows Φ)
    (hc : c < pvcCols Φ) (hc1 : c + 1 < pvcCols Φ)
    (h1 : (r, c) ≠ (pvcRow Φ z, pvcCol Φ z)) (h2 : (r, c + 1) ≠ (pvcRow Φ z, pvcCol Φ z)) :
    ((pvcNonemptyGraph Φ).induce ({z}ᶜ : Set _)).Reachable
      ⟨pvcVid Φ hr hc 0, cell_ne_z hr hc h1 0⟩
      ⟨pvcVid Φ hr hc1 0, cell_ne_z hr hc1 h2 0⟩ := by
  have h06 := intact_tile_reachable z hr hc h1 0 6
  have hlink : ((pvcNonemptyGraph Φ).induce ({z}ᶜ : Set _)).Adj
      ⟨pvcVid Φ hr hc 6, cell_ne_z hr hc h1 6⟩
      ⟨pvcVid Φ hr hc1 4, cell_ne_z hr hc1 h2 4⟩ :=
    pvcAdj_horiz_link hr hc hc1 (Or.inl ⟨rfl, rfl⟩)
  exact h06.trans (hlink.reachable.trans (intact_tile_reachable z hr hc1 h2 4 0))

private lemma intact_cell_reaches_ref {Φ : ThreeSATInstance} (hM : 1 ≤ Φ.clauses.length)
    (z : Fin (pvcRows Φ * pvcCols Φ * 66)) {r c : ℕ} (hr : r < pvcRows Φ) (hc : c < pvcCols Φ)
    (hne : (r, c) ≠ (pvcRow Φ z, pvcCol Φ z)) :
    let cref := if pvcCol Φ z = 0 then 1 else 0
    have hcref : cref < pvcCols Φ := by
      have := pvcCols_ge_three hM; dsimp only [cref]; split_ifs <;> omega
    have href_ne : (0, cref) ≠ (pvcRow Φ z, pvcCol Φ z) := by
      dsimp only [cref]; intro h; have := congrArg Prod.snd h; split_ifs at this <;> omega
    ((pvcNonemptyGraph Φ).induce ({z}ᶜ : Set _)).Reachable
      ⟨pvcVid Φ hr hc 0, cell_ne_z hr hc hne 0⟩
      ⟨pvcVid Φ (by have := pvcRows_ge_five hM; omega : 0 < pvcRows Φ) hcref 0,
        cell_ne_z _ _ href_ne 0⟩ := by
  have hR5 := pvcRows_ge_five hM; have hC3 := pvcCols_ge_three hM
  let cref := if pvcCol Φ z = 0 then 1 else 0
  have hcref : cref < pvcCols Φ := by dsimp only [cref]; split_ifs <;> omega
  have hcref_ne : cref ≠ pvcCol Φ z := by dsimp only [cref]; split_ifs <;> omega
  have hcol_ne : ∀ r' : ℕ, (r', cref) ≠ (pvcRow Φ z, pvcCol Φ z) :=
    fun _ h ↦ hcref_ne (congrArg Prod.snd h)
  have hcol_to_0 : ∀ (r' : ℕ) (hr' : r' < pvcRows Φ),
      ((pvcNonemptyGraph Φ).induce ({z}ᶜ : Set _)).Reachable
        ⟨pvcVid Φ hr' hcref 0, cell_ne_z hr' hcref (hcol_ne r') 0⟩
        ⟨pvcVid Φ (by omega : 0 < pvcRows Φ) hcref 0, cell_ne_z _ hcref (hcol_ne 0) 0⟩ := by
    intro r'
    induction r' with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk1
      have hk : k < pvcRows Φ := by omega
      exact (intact_step_vert z hk hk1 hcref (hcol_ne k) (hcol_ne (k + 1))).symm.trans (ih hk)
  have hrow_to_cref : ∀ {r' : ℕ} (hr' : r' < pvcRows Φ) (hr'_ne : r' ≠ pvcRow Φ z)
      (c' : ℕ) (hc' : c' < pvcCols Φ),
      ((pvcNonemptyGraph Φ).induce ({z}ᶜ : Set _)).Reachable
        ⟨pvcVid Φ hr' hc' 0, cell_ne_z hr' hc' (fun h ↦ hr'_ne (congrArg Prod.fst h)) 0⟩
        ⟨pvcVid Φ hr' hcref 0, cell_ne_z hr' hcref (hcol_ne r') 0⟩ := by
    intro r' hr' hr'_ne
    have hrow_0 : ∀ (k : ℕ) (hk : k < pvcCols Φ),
        ((pvcNonemptyGraph Φ).induce ({z}ᶜ : Set _)).Reachable
          ⟨pvcVid Φ hr' hk 0, cell_ne_z hr' hk (fun h ↦ hr'_ne (congrArg Prod.fst h)) 0⟩
          ⟨pvcVid Φ hr' (by omega : 0 < pvcCols Φ) 0,
            cell_ne_z hr' _ (fun h ↦ hr'_ne (congrArg Prod.fst h)) 0⟩ := by
      intro k
      induction k with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ m ihm =>
        intro hm1
        have hm : m < pvcCols Φ := by omega
        exact (intact_step_horiz z hr' hm hm1
          (fun h ↦ hr'_ne (congrArg Prod.fst h))
          (fun h ↦ hr'_ne (congrArg Prod.fst h))).symm.trans (ihm hm)
    intro c' hc'
    exact (hrow_0 c' hc').trans (hrow_0 cref hcref).symm
  by_cases hr_ne : r ≠ pvcRow Φ z
  · exact (hrow_to_cref hr hr_ne c hc).trans (hcol_to_0 r hr)
  · push Not at hr_ne
    have hc_ne : c ≠ pvcCol Φ z := fun h ↦ hne (Prod.ext hr_ne h)
    by_cases hr0 : r = 0
    · have hr1 : 1 < pvcRows Φ := by omega
      have h1_ne : (1 : ℕ) ≠ pvcRow Φ z := by omega
      have hstep : ((pvcNonemptyGraph Φ).induce ({z}ᶜ : Set _)).Reachable
          ⟨pvcVid Φ hr hc 0, cell_ne_z hr hc hne 0⟩
          ⟨pvcVid Φ hr1 hc 0, cell_ne_z hr1 hc (fun h ↦ h1_ne (congrArg Prod.fst h)) 0⟩ := by
        subst hr0
        exact intact_step_vert z hr hr1 hc hne (fun h ↦ h1_ne (congrArg Prod.fst h))
      exact hstep.trans ((hrow_to_cref hr1 h1_ne c hc).trans (hcol_to_0 1 hr1))
    · have hrm1 : r - 1 < pvcRows Φ := by omega
      have hrm1_ne : r - 1 ≠ pvcRow Φ z := by omega
      have hstep : ((pvcNonemptyGraph Φ).induce ({z}ᶜ : Set _)).Reachable
          ⟨pvcVid Φ hr hc 0, cell_ne_z hr hc hne 0⟩
          ⟨pvcVid Φ hrm1 hc 0, cell_ne_z hrm1 hc (fun h ↦ hrm1_ne (congrArg Prod.fst h)) 0⟩ := by
        have hsucc : (r - 1) + 1 < pvcRows Φ := by omega
        have hsucc_ne : ((r - 1) + 1, c) ≠ (pvcRow Φ z, pvcCol Φ z) := by
          convert hne using 2; omega
        have hv := (intact_step_vert z hrm1 hsucc hc
          (fun h ↦ hrm1_ne (congrArg Prod.fst h)) hsucc_ne).symm
        have heq : (⟨pvcVid Φ hr hc 0, cell_ne_z hr hc hne 0⟩ : ↑({z}ᶜ : Set _)) =
            ⟨pvcVid Φ hsucc hc 0, cell_ne_z hsucc hc hsucc_ne 0⟩ :=
          Subtype.ext (Fin.ext (by dsimp only [pvcVid]; rw [Nat.sub_add_cancel (by omega)]))
        rwa [heq]
      exact hstep.trans ((hrow_to_cref hrm1 hrm1_ne c hc).trans (hcol_to_0 (r - 1) hrm1))

private lemma punctured_preconnected_pvcNonemptyGraph {Φ : ThreeSATInstance}
    (hM : 1 ≤ Φ.clauses.length) (z : Fin (pvcRows Φ * pvcCols Φ * 66)) :
    ((pvcNonemptyGraph Φ).induce ({z}ᶜ : Set _)).Preconnected := by
  have hR5 := pvcRows_ge_five hM; have hC3 := pvcCols_ge_three hM
  let cref := if pvcCol Φ z = 0 then 1 else 0
  have hcref : cref < pvcCols Φ := by dsimp only [cref]; split_ifs <;> omega
  have href_ne : (0, cref) ≠ (pvcRow Φ z, pvcCol Φ z) := by
    dsimp only [cref]; intro h; have := congrArg Prod.snd h; split_ifs at this <;> omega
  let ref : ↑({z}ᶜ : Set _) :=
    ⟨pvcVid Φ (by omega : 0 < pvcRows Φ) hcref 0, cell_ne_z _ _ href_ne 0⟩
  have hto_ref : ∀ x : ↑({z}ᶜ : Set _),
      ((pvcNonemptyGraph Φ).induce ({z}ᶜ : Set _)).Reachable x ref := by
    rintro ⟨u, hu_ne⟩
    change u ≠ z at hu_ne
    let r := pvcRow Φ u; let c := pvcCol Φ u; let s := pvcSlot Φ u
    have hr : r < pvcRows Φ := pvcRow_lt Φ u; have hc : c < pvcCols Φ := pvcCol_lt Φ u
    have hu_vid : pvcVid Φ hr hc s = u := pvcVid_row_col_slot Φ u
    by_cases hcell : (r, c) = (pvcRow Φ z, pvcCol Φ z)
    · have hr0 : r = pvcRow Φ z := congrArg Prod.fst hcell
      have hc0 : c = pvcCol Φ z := congrArg Prod.snd hcell
      let rem := pvcSlot Φ z
      have hs_ne : s ≠ rem := fun hs_eq ↦ hu_ne (eq_of_pvcRow_pvcCol_pvcSlot_eq hr0 hc0 hs_eq)
      have hSN : pvcBorderCaps Φ r c 0 = false ∨ pvcBorderCaps Φ r c 1 = false := by
        simp only [pvcBorderCaps, decide_eq_false_iff_not]; omega
      obtain ⟨p, hp_ne, hp8, hpc, hwalk_loc⟩ :=
        pvcCappedTileGraph_exists_reachable_uncapped_port (pvcTileKind Φ r c)
          (pvcBorderCaps Φ r c) hSN rem s hs_ne
      let mkSub : ↑({rem}ᶜ : Set (Fin 66)) → ↑({z}ᶜ : Set _) := fun q ↦
        ⟨pvcVid Φ hr hc q.val, fun h ↦ q.property (by
          have := congrArg (pvcSlot Φ) h; rwa [pvcSlot_pvcVid] at this)⟩
      have hlift : ∀ {a b : ↑({rem}ᶜ : Set (Fin 66))},
          ((pvcCappedTileGraph (pvcTileKind Φ r c) (pvcBorderCaps Φ r c)).induce
            ({rem}ᶜ : Set (Fin 66))).Reachable a b →
          ((pvcNonemptyGraph Φ).induce ({z}ᶜ : Set _)).Reachable (mkSub a) (mkSub b) := by
        rintro a b ⟨W⟩
        induction W with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons x y q hadj _ ih =>
          change (pvcCappedTileGraph _ _).Adj x.val y.val at hadj
          have hg : ((pvcNonemptyGraph Φ).induce ({z}ᶜ : Set _)).Adj (mkSub x) (mkSub y) :=
            (pvcAdj_same_cell_iff hr hc x.val y.val).mpr hadj
          exact hg.reachable.trans ih
      have hreach_p := hlift hwalk_loc
      have hx_eq : (⟨u, hu_ne⟩ : ↑({z}ᶜ : Set _)) = mkSub ⟨s, hs_ne⟩ :=
        Subtype.ext hu_vid.symm
      rw [hx_eq]
      have hp_or : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by
        simp only [Fin.ext_iff]
        change p.val = 0 ∨ p.val = 1 ∨ p.val = 2 ∨ p.val = 3 ∨ p.val = 4 ∨ p.val = 5 ∨
            p.val = 6 ∨ p.val = 7
        omega
      rcases hp_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hr_ne0 : r ≠ 0 := by simpa [pvcBorderCaps] using hpc
        have hrm1 : r - 1 < pvcRows Φ := by omega
        have hne_nb : (r - 1, c) ≠ (pvcRow Φ z, pvcCol Φ z) := fun h ↦ by
          have := congrArg Prod.fst h; omega
        have hr_succ : (r - 1) + 1 < pvcRows Φ := by omega
        have hadj : ((pvcNonemptyGraph Φ).induce ({z}ᶜ : Set _)).Adj
            (mkSub ⟨0, hp_ne⟩) ⟨pvcVid Φ hrm1 hc 2, cell_ne_z hrm1 hc hne_nb 2⟩ := by
          have hl := (pvcAdj_vert_link hrm1 hr_succ hc (s₁ := 2) (s₂ := 0)
            (Or.inl ⟨rfl, rfl⟩)).symm
          have heq : pvcVid Φ hr hc 0 = pvcVid Φ hr_succ hc 0 :=
            Fin.ext (by dsimp only [pvcVid]; rw [Nat.sub_add_cancel (by omega)])
          change (pvcNonemptyGraph Φ).Adj (pvcVid Φ hr hc 0) (pvcVid Φ hrm1 hc 2)
          rwa [heq]
        exact hreach_p.trans (hadj.reachable.trans
          ((intact_tile_reachable z hrm1 hc hne_nb 2 0).trans
            (intact_cell_reaches_ref hM z hrm1 hc hne_nb)))
      · have hr_ne0 : r ≠ 0 := by simpa [pvcBorderCaps] using hpc
        have hrm1 : r - 1 < pvcRows Φ := by omega
        have hne_nb : (r - 1, c) ≠ (pvcRow Φ z, pvcCol Φ z) := fun h ↦ by
          have := congrArg Prod.fst h; omega
        have hr_succ : (r - 1) + 1 < pvcRows Φ := by omega
        have hadj : ((pvcNonemptyGraph Φ).induce ({z}ᶜ : Set _)).Adj
            (mkSub ⟨1, hp_ne⟩) ⟨pvcVid Φ hrm1 hc 3, cell_ne_z hrm1 hc hne_nb 3⟩ := by
          have hl := (pvcAdj_vert_link hrm1 hr_succ hc (s₁ := 3) (s₂ := 1)
            (Or.inr ⟨rfl, rfl⟩)).symm
          have heq : pvcVid Φ hr hc 1 = pvcVid Φ hr_succ hc 1 :=
            Fin.ext (by dsimp only [pvcVid]; rw [Nat.sub_add_cancel (by omega)])
          change (pvcNonemptyGraph Φ).Adj (pvcVid Φ hr hc 1) (pvcVid Φ hrm1 hc 3)
          rwa [heq]
        exact hreach_p.trans (hadj.reachable.trans
          ((intact_tile_reachable z hrm1 hc hne_nb 3 0).trans
            (intact_cell_reaches_ref hM z hrm1 hc hne_nb)))
      · have hr_neR : r ≠ pvcRows Φ - 1 := by simpa [pvcBorderCaps] using hpc
        have hrp1 : r + 1 < pvcRows Φ := by omega
        have hne_nb : (r + 1, c) ≠ (pvcRow Φ z, pvcCol Φ z) := fun h ↦ by
          have := congrArg Prod.fst h; omega
        have hadj : ((pvcNonemptyGraph Φ).induce ({z}ᶜ : Set _)).Adj
            (mkSub ⟨2, hp_ne⟩) ⟨pvcVid Φ hrp1 hc 0, cell_ne_z hrp1 hc hne_nb 0⟩ :=
          pvcAdj_vert_link hr hrp1 hc (Or.inl ⟨rfl, rfl⟩)
        exact hreach_p.trans (hadj.reachable.trans (intact_cell_reaches_ref hM z hrp1 hc hne_nb))
      · have hr_neR : r ≠ pvcRows Φ - 1 := by simpa [pvcBorderCaps] using hpc
        have hrp1 : r + 1 < pvcRows Φ := by omega
        have hne_nb : (r + 1, c) ≠ (pvcRow Φ z, pvcCol Φ z) := fun h ↦ by
          have := congrArg Prod.fst h; omega
        have hadj : ((pvcNonemptyGraph Φ).induce ({z}ᶜ : Set _)).Adj
            (mkSub ⟨3, hp_ne⟩) ⟨pvcVid Φ hrp1 hc 1, cell_ne_z hrp1 hc hne_nb 1⟩ :=
          pvcAdj_vert_link hr hrp1 hc (Or.inr ⟨rfl, rfl⟩)
        exact hreach_p.trans (hadj.reachable.trans
          ((intact_tile_reachable z hrp1 hc hne_nb 1 0).trans
            (intact_cell_reaches_ref hM z hrp1 hc hne_nb)))
      · have hc_ne0 : c ≠ 0 := by simpa [pvcBorderCaps] using hpc
        have hcm1 : c - 1 < pvcCols Φ := by omega
        have hne_nb : (r, c - 1) ≠ (pvcRow Φ z, pvcCol Φ z) := fun h ↦ by
          have := congrArg Prod.snd h; omega
        have hc_succ : (c - 1) + 1 < pvcCols Φ := by omega
        have hadj : ((pvcNonemptyGraph Φ).induce ({z}ᶜ : Set _)).Adj
            (mkSub ⟨4, hp_ne⟩) ⟨pvcVid Φ hr hcm1 6, cell_ne_z hr hcm1 hne_nb 6⟩ := by
          have hl := (pvcAdj_horiz_link hr hcm1 hc_succ (s₁ := 6) (s₂ := 4)
            (Or.inl ⟨rfl, rfl⟩)).symm
          have heq : pvcVid Φ hr hc 4 = pvcVid Φ hr hc_succ 4 :=
            Fin.ext (by dsimp only [pvcVid]; omega)
          change (pvcNonemptyGraph Φ).Adj (pvcVid Φ hr hc 4) (pvcVid Φ hr hcm1 6)
          rwa [heq]
        exact hreach_p.trans (hadj.reachable.trans
          ((intact_tile_reachable z hr hcm1 hne_nb 6 0).trans
            (intact_cell_reaches_ref hM z hr hcm1 hne_nb)))
      · have hc_ne0 : c ≠ 0 := by simpa [pvcBorderCaps] using hpc
        have hcm1 : c - 1 < pvcCols Φ := by omega
        have hne_nb : (r, c - 1) ≠ (pvcRow Φ z, pvcCol Φ z) := fun h ↦ by
          have := congrArg Prod.snd h; omega
        have hc_succ : (c - 1) + 1 < pvcCols Φ := by omega
        have hadj : ((pvcNonemptyGraph Φ).induce ({z}ᶜ : Set _)).Adj
            (mkSub ⟨5, hp_ne⟩) ⟨pvcVid Φ hr hcm1 7, cell_ne_z hr hcm1 hne_nb 7⟩ := by
          have hl := (pvcAdj_horiz_link hr hcm1 hc_succ (s₁ := 7) (s₂ := 5)
            (Or.inr ⟨rfl, rfl⟩)).symm
          have heq : pvcVid Φ hr hc 5 = pvcVid Φ hr hc_succ 5 :=
            Fin.ext (by dsimp only [pvcVid]; omega)
          change (pvcNonemptyGraph Φ).Adj (pvcVid Φ hr hc 5) (pvcVid Φ hr hcm1 7)
          rwa [heq]
        exact hreach_p.trans (hadj.reachable.trans
          ((intact_tile_reachable z hr hcm1 hne_nb 7 0).trans
            (intact_cell_reaches_ref hM z hr hcm1 hne_nb)))
      · have hc_neC : c ≠ pvcCols Φ - 1 := by simpa [pvcBorderCaps] using hpc
        have hcp1 : c + 1 < pvcCols Φ := by omega
        have hne_nb : (r, c + 1) ≠ (pvcRow Φ z, pvcCol Φ z) := fun h ↦ by
          have := congrArg Prod.snd h; omega
        have hadj : ((pvcNonemptyGraph Φ).induce ({z}ᶜ : Set _)).Adj
            (mkSub ⟨6, hp_ne⟩) ⟨pvcVid Φ hr hcp1 4, cell_ne_z hr hcp1 hne_nb 4⟩ :=
          pvcAdj_horiz_link hr hc hcp1 (Or.inl ⟨rfl, rfl⟩)
        exact hreach_p.trans (hadj.reachable.trans
          ((intact_tile_reachable z hr hcp1 hne_nb 4 0).trans
            (intact_cell_reaches_ref hM z hr hcp1 hne_nb)))
      · have hc_neC : c ≠ pvcCols Φ - 1 := by simpa [pvcBorderCaps] using hpc
        have hcp1 : c + 1 < pvcCols Φ := by omega
        have hne_nb : (r, c + 1) ≠ (pvcRow Φ z, pvcCol Φ z) := fun h ↦ by
          have := congrArg Prod.snd h; omega
        have hadj : ((pvcNonemptyGraph Φ).induce ({z}ᶜ : Set _)).Adj
            (mkSub ⟨7, hp_ne⟩) ⟨pvcVid Φ hr hcp1 5, cell_ne_z hr hcp1 hne_nb 5⟩ :=
          pvcAdj_horiz_link hr hc hcp1 (Or.inr ⟨rfl, rfl⟩)
        exact hreach_p.trans (hadj.reachable.trans
          ((intact_tile_reachable z hr hcp1 hne_nb 5 0).trans
            (intact_cell_reaches_ref hM z hr hcp1 hne_nb)))
    · have hx_eq : (⟨u, hu_ne⟩ : ↑({z}ᶜ : Set _)) =
          ⟨pvcVid Φ hr hc s, cell_ne_z hr hc hcell s⟩ := Subtype.ext hu_vid.symm
      rw [hx_eq]
      exact (intact_tile_reachable z hr hc hcell s 0).trans
        (intact_cell_reaches_ref hM z hr hc hcell)
  exact fun x y ↦ (hto_ref x).trans (hto_ref y).symm

/-- Every output graph of `pvcGridInstance Φ` is $2$-vertex-connected (`IsVertexConnected 2`). -/
theorem isVertexConnected_two_pvcGridInstance (Φ : ThreeSATInstance) :
    (pvcGridInstance Φ).1.2.IsVertexConnected 2 := by
  rcases Nat.eq_zero_or_pos Φ.clauses.length with hM | hM1
  · have hg : pvcGridInstance Φ = (⟨4, SimpleGraph.completeGraph (Fin 4)⟩, 3) := by
      simp [pvcGridInstance, hM]
    rw [hg]
    change (⊤ : SimpleGraph (Fin 4)).IsVertexConnected 2
    rw [SimpleGraph.isVertexConnected_top_iff, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    decide
  · have hg : pvcGridInstance Φ = (pvcNonemptyFinGraph Φ, pvcNonemptyTarget Φ) := by
      simp [pvcGridInstance, Nat.ne_of_gt hM1]
    rw [hg]
    have hR5 := pvcRows_ge_five hM1; have hC3 := pvcCols_ge_three hM1
    change (pvcNonemptyGraph Φ).IsVertexConnected 2
    rw [SimpleGraph.isVertexConnected_iff]
    refine ⟨?_, fun s hs ↦ ?_⟩
    · rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      exact_mod_cast (show 3 ≤ pvcRows Φ * pvcCols Φ * 66 by nlinarith)
    · have hsub : s.Subsingleton :=
        Set.encard_le_one_iff_subsingleton.mp (Order.le_of_lt_add_one hs)
      rcases s.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
      · let z₀ : Fin (pvcRows Φ * pvcCols Φ * 66) := pvcVid Φ (by omega : 0 < pvcRows Φ)
          (by omega : 0 < pvcCols Φ) 0
        let z₁ : Fin (pvcRows Φ * pvcCols Φ * 66) := pvcVid Φ (by omega : 0 < pvcRows Φ)
          (by omega : 1 < pvcCols Φ) 0
        have hz01 : z₁ ≠ z₀ := fun h ↦ by have := (pvcVid_inj h).2.1; omega
        have lift_compl : ∀ (q : Fin _) {a b : Fin _} (ha : a ≠ q) (hb : b ≠ q),
            ((pvcNonemptyGraph Φ).induce ({q}ᶜ : Set _)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ →
            ((pvcNonemptyGraph Φ).induce (∅ᶜ : Set _)).Reachable
              ⟨a, fun h ↦ nomatch h⟩ ⟨b, fun h ↦ nomatch h⟩ := by
          rintro q a b ha hb ⟨W⟩
          have hsub : ({q}ᶜ : Set _) ⊆ ∅ᶜ := fun _ _ h ↦ nomatch h
          exact ⟨W.map (SimpleGraph.induceHomOfLE _ hsub).toHom⟩
        let z₂ : Fin (pvcRows Φ * pvcCols Φ * 66) := pvcVid Φ (by omega : 0 < pvcRows Φ)
          (by omega : 2 < pvcCols Φ) 0
        have hz02 : z₀ ≠ z₂ := fun h ↦ by have := (pvcVid_inj h).2.1; omega
        have hz12 : z₁ ≠ z₂ := fun h ↦ by have := (pvcVid_inj h).2.1; omega
        have hto_z₁ : ∀ x : ↑(∅ᶜ : Set (Fin (pvcRows Φ * pvcCols Φ * 66))),
            ((pvcNonemptyGraph Φ).induce (∅ᶜ : Set _)).Reachable x ⟨z₁, fun h ↦ nomatch h⟩ := by
          rintro ⟨u, _⟩
          by_cases hu0 : u = z₀
          · subst hu0
            exact lift_compl z₂ hz02 hz12
              (punctured_preconnected_pvcNonemptyGraph hM1 z₂ ⟨z₀, hz02⟩ ⟨z₁, hz12⟩)
          · exact lift_compl z₀ hu0 hz01
              (punctured_preconnected_pvcNonemptyGraph hM1 z₀ ⟨u, hu0⟩ ⟨z₁, hz01⟩)
        exact fun x y ↦ (hto_z₁ x).trans (hto_z₁ y).symm
      · have hs_eq : s = {z} := Set.ext fun x ↦ ⟨fun hx ↦ hsub hx hz, fun hx ↦ hx ▸ hz⟩
        subst hs_eq
        exact punctured_preconnected_pvcNonemptyGraph hM1 z

end TwoVertexConnectivity

end Computability

end

