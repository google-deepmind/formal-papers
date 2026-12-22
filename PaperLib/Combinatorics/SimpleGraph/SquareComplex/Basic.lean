module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Logic.Relation

/-!
# Combinatorial Square Complexes, Path Homotopy, and Cayley Complexes

Foundational theory of simple combinatorial square complexes (`PaperLib.SquareComplex V E`):
oriented loopless simple graphs equipped with a dihedral-invariant set of oriented $4$-cycle
$2$-cells.

## Main declarations

- **Core**: `PaperLib.SquareComplex`, `PaperLib.SquareComplex.isSquare`,
  `PaperLib.SquareComplex.BoundsSquare`, `PaperLib.SquareComplex.oneSkeleton`,
  `PaperLib.SquareComplex.edgeOfAdj`.
- **Paths & distance**: `PaperLib.SquareComplex.IsPath`,
  `PaperLib.SquareComplex.reversePath`, `PaperLib.SquareComplex.walkOfIsPath`,
  `PaperLib.SquareComplex.pathOfWalk`, `PaperLib.SquareComplex.pathEquivWalk`,
  `PaperLib.SquareComplex.exists_isPath_length_eq_dist`,
  `PaperLib.SquareComplex.dist_eq_sInf_length_isPath`.
- **Homotopy & parity**: `PaperLib.SquareComplex.SquareFlipStep`,
  `PaperLib.SquareComplex.SquareSwapEquiv`, `PaperLib.SquareComplex.BacktrackStep`,
  `PaperLib.SquareComplex.HomotopyStep`, `PaperLib.SquareComplex.Homotopic`,
  `PaperLib.SquareComplex.equivalence_squareSwapEquiv`,
  `PaperLib.SquareComplex.equivalence_homotopic`,
  `PaperLib.SquareComplex.Homotopic.square_boundary_nil`,
  `PaperLib.SquareComplex.IsSimplyConnected.isBipartite_oneSkeleton`.
- **Structural axioms**: `PaperLib.SquareComplex.IsSimplyConnected`,
  `PaperLib.SquareComplex.IsEmbeddedSquares`,
  `PaperLib.SquareComplex.NoSharedConsecutiveEdges`,
  `PaperLib.SquareComplex.ThreeSquareCyclesSpanCube`, `PaperLib.SquareComplex.IsCATZero`,
  `PaperLib.SquareComplex.isSimplyConnected_of_connected_basepoint`,
  `PaperLib.SquareComplex.isEmbeddedSquares_iff_diag_ne`,
  `PaperLib.SquareComplex.noSharedConsecutiveEdges_iff_corner_eq`,
  `PaperLib.SquareComplex.ThreeSquareCyclesSpanCube.exists_apex`.
- **Cayley complexes**: `PaperLib.SquareComplex.dihedralClosure`,
  `PaperLib.SquareComplex.cayley`, `PaperLib.SquareComplex.oneSkeleton_cayley`,
  `PaperLib.SquareComplex.evalLetter`,
  `PaperLib.SquareComplex.isSimplyConnected_cayley_of_relators`,
  `PaperLib.SquareComplex.isSimplyConnected_cayley_presentedGroup`.
- **`[Nontrivial]` witnesses**: `PaperLib.SquareComplex.cubeIdealComplex`,
  `PaperLib.SquareComplex.cubeSquareComplex` ($Q_n$), `PaperLib.SquareComplex.cornerCubeThree`,
  `PaperLib.SquareComplex.cycleSixComplex` ($C_6$),
  `PaperLib.SquareComplex.k23SquareComplex` ($K_{2,3}$).

## References

- Y. Glasner and S. Mozes, *Automata and Square Complexes*, Geom. Dedicata **111** (2005), 43–64.
- D. T. Wise, *Complete square complexes*, Comment. Math. Helv. **82** (2007), 683–724.
- H. M. Mulder, *The structure of median graphs*, Discrete Math. **24** (1978), 197–204.
- M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer, 1999.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace PaperLib

/-- A simple combinatorial square complex with vertex type `V`, oriented edge type `E`, edge
reversal involution `opp`, and dihedral-invariant set of oriented square boundaries `squares`. -/
@[ext]
structure SquareComplex (V E : Type*) where
  /-- Source vertex of an oriented edge. -/
  src : E → V
  /-- Target vertex of an oriented edge. -/
  tgt : E → V
  /-- Opposite orientation of an oriented edge. -/
  opp : E → E
  /-- Reversing an oriented edge twice is the identity. -/
  opp_opp : ∀ e, opp (opp e) = e
  /-- The source of the opposite edge is the target of the original edge. -/
  src_opp : ∀ e, src (opp e) = tgt e
  /-- No oriented edge is a self-loop. -/
  src_ne_tgt : ∀ e, src e ≠ tgt e
  /-- Simplicity: at most one oriented edge joins a given ordered pair of vertices. -/
  eq_of_src_tgt : ∀ {e₁ e₂ : E}, src e₁ = src e₂ → tgt e₁ = tgt e₂ → e₁ = e₂
  /-- Oriented $2$-cell boundaries `(e₁, e₂, e₃, e₄)` listed in cyclic order. -/
  squares : Set (E × E × E × E)
  /-- Consecutive incidence for every oriented square boundary. -/
  tgt_eq_src_of_mem_squares : ∀ {e₁ e₂ e₃ e₄}, (e₁, e₂, e₃, e₄) ∈ squares → tgt e₁ = src e₂
  /-- Cyclic rotation invariance of the square set. -/
  rot_mem_squares : ∀ {e₁ e₂ e₃ e₄}, (e₁, e₂, e₃, e₄) ∈ squares → (e₂, e₃, e₄, e₁) ∈ squares
  /-- Orientation-reversal invariance of the square set. -/
  rev_mem_squares : ∀ {e₁ e₂ e₃ e₄},
    (e₁, e₂, e₃, e₄) ∈ squares → (opp e₄, opp e₃, opp e₂, opp e₁) ∈ squares

namespace SquareComplex

/-! ### 1. Basic Edge, Square, and `1`-Skeleton API -/
section Basic
variable {V E : Type*} (X : SquareComplex V E)
attribute [simp, grind =] opp_opp src_opp

@[simp, grind =] lemma tgt_opp (e : E) : X.tgt (X.opp e) = X.src e := by
  rw [← X.src_opp (X.opp e), X.opp_opp]

lemma opp_involutive : Function.Involutive X.opp := X.opp_opp
lemma opp_injective : Function.Injective X.opp := X.opp_involutive.injective
lemma tgt_ne_src (e : E) : X.tgt e ≠ X.src e := (X.src_ne_tgt e).symm
lemma opp_ne_self (e : E) : X.opp e ≠ e := fun h ↦ X.src_ne_tgt e (by rw [← X.src_opp e, h])
lemma opp_eq_iff {e₁ e₂ : E} : X.opp e₁ = e₂ ↔ e₁ = X.opp e₂ :=
  ⟨fun h ↦ by rw [← h, X.opp_opp], fun h ↦ by rw [h, X.opp_opp]⟩

lemma eq_opp_of_src_tgt {e₁ e₂ : E} (h₁ : X.src e₁ = X.tgt e₂) (h₂ : X.tgt e₁ = X.src e₂) :
    e₁ = X.opp e₂ :=
  X.eq_of_src_tgt (h₁.trans (X.src_opp e₂).symm) (h₂.trans (X.tgt_opp e₂).symm)

/-- Assert that `(e₁, e₂, e₃, e₄)` is an oriented square $2$-cell boundary in `X`. -/
@[expose] def isSquare (e₁ e₂ e₃ e₄ : E) : Prop := (e₁, e₂, e₃, e₄) ∈ X.squares

lemma isSquare_def (e₁ e₂ e₃ e₄ : E) :
    X.isSquare e₁ e₂ e₃ e₄ = ((e₁, e₂, e₃, e₄) ∈ X.squares) := rfl

@[simp, grind =] lemma isSquare_iff (e₁ e₂ e₃ e₄ : E) :
    X.isSquare e₁ e₂ e₃ e₄ ↔ (e₁, e₂, e₃, e₄) ∈ X.squares := Iff.rfl

variable {e₁ e₂ e₃ e₄ : E} {u v u₁ u₂ u₃ u₄ : V}
lemma isSquare_rot (h : X.isSquare e₁ e₂ e₃ e₄) : X.isSquare e₂ e₃ e₄ e₁ := X.rot_mem_squares h
lemma isSquare_rot_two (h : X.isSquare e₁ e₂ e₃ e₄) : X.isSquare e₃ e₄ e₁ e₂ :=
  X.isSquare_rot (X.isSquare_rot h)
lemma isSquare_rot_three (h : X.isSquare e₁ e₂ e₃ e₄) : X.isSquare e₄ e₁ e₂ e₃ :=
  X.isSquare_rot (X.isSquare_rot_two h)
lemma isSquare_rev (h : X.isSquare e₁ e₂ e₃ e₄) :
    X.isSquare (X.opp e₄) (X.opp e₃) (X.opp e₂) (X.opp e₁) := X.rev_mem_squares h
lemma isSquare_tgt_one (h : X.isSquare e₁ e₂ e₃ e₄) : X.tgt e₁ = X.src e₂ :=
  X.tgt_eq_src_of_mem_squares h
lemma isSquare_tgt_two (h : X.isSquare e₁ e₂ e₃ e₄) : X.tgt e₂ = X.src e₃ :=
  X.tgt_eq_src_of_mem_squares (X.isSquare_rot h)
lemma isSquare_tgt_three (h : X.isSquare e₁ e₂ e₃ e₄) : X.tgt e₃ = X.src e₄ :=
  X.tgt_eq_src_of_mem_squares (X.isSquare_rot_two h)
lemma isSquare_tgt_four (h : X.isSquare e₁ e₂ e₃ e₄) : X.tgt e₄ = X.src e₁ :=
  X.tgt_eq_src_of_mem_squares (X.isSquare_rot_three h)
lemma isSquare_rot_iff : X.isSquare e₂ e₃ e₄ e₁ ↔ X.isSquare e₁ e₂ e₃ e₄ :=
  ⟨X.isSquare_rot_three, X.isSquare_rot⟩
lemma isSquare_rev_iff :
    X.isSquare (X.opp e₄) (X.opp e₃) (X.opp e₂) (X.opp e₁) ↔ X.isSquare e₁ e₂ e₃ e₄ :=
  ⟨fun h ↦ by simpa only [X.opp_opp] using X.isSquare_rev h, X.isSquare_rev⟩

/-- Four vertices `(u₁, u₂, u₃, u₄)` bound a square $2$-cell in cyclic order in `X`. -/
@[expose] def BoundsSquare (u₁ u₂ u₃ u₄ : V) : Prop :=
  ∃ e₁ e₂ e₃ e₄ : E, X.isSquare e₁ e₂ e₃ e₄ ∧
    X.src e₁ = u₁ ∧ X.src e₂ = u₂ ∧ X.src e₃ = u₃ ∧ X.src e₄ = u₄

lemma boundsSquare_def (u₁ u₂ u₃ u₄ : V) :
    X.BoundsSquare u₁ u₂ u₃ u₄ = (∃ e₁ e₂ e₃ e₄ : E, X.isSquare e₁ e₂ e₃ e₄ ∧
      X.src e₁ = u₁ ∧ X.src e₂ = u₂ ∧ X.src e₃ = u₃ ∧ X.src e₄ = u₄) := rfl

lemma boundsSquare_of_isSquare (h : X.isSquare e₁ e₂ e₃ e₄) :
    X.BoundsSquare (X.src e₁) (X.src e₂) (X.src e₃) (X.src e₄) :=
  ⟨e₁, e₂, e₃, e₄, h, rfl, rfl, rfl, rfl⟩

lemma boundsSquare_rot (h : X.BoundsSquare u₁ u₂ u₃ u₄) : X.BoundsSquare u₂ u₃ u₄ u₁ := by
  obtain ⟨e₁, e₂, e₃, e₄, hsq, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨e₂, e₃, e₄, e₁, X.isSquare_rot hsq, rfl, rfl, rfl, rfl⟩

lemma boundsSquare_rev (h : X.BoundsSquare u₁ u₂ u₃ u₄) : X.BoundsSquare u₁ u₄ u₃ u₂ := by
  obtain ⟨e₁, e₂, e₃, e₄, hsq, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨X.opp e₄, X.opp e₃, X.opp e₂, X.opp e₁, X.isSquare_rev hsq,
    by rw [X.src_opp, X.isSquare_tgt_four hsq], by rw [X.src_opp, X.isSquare_tgt_three hsq],
    by rw [X.src_opp, X.isSquare_tgt_two hsq], by rw [X.src_opp, X.isSquare_tgt_one hsq]⟩

/-- The `1`-skeleton of a square complex as a Mathlib `SimpleGraph V`. -/
@[expose] def oneSkeleton : SimpleGraph V where
  Adj u v := ∃ e : E, X.src e = u ∧ X.tgt e = v
  symm := ⟨by rintro u v ⟨e, rfl, rfl⟩; exact ⟨X.opp e, X.src_opp e, X.tgt_opp e⟩⟩
  loopless := ⟨fun _ ⟨e, hs, ht⟩ ↦ X.src_ne_tgt e (hs.trans ht.symm)⟩

lemma oneSkeleton_def : X.oneSkeleton.Adj = fun u v ↦ ∃ e : E, X.src e = u ∧ X.tgt e = v := rfl

@[simp, grind =] lemma oneSkeleton_adj :
    X.oneSkeleton.Adj u v ↔ ∃ e : E, X.src e = u ∧ X.tgt e = v := Iff.rfl

lemma adj_src_tgt (e : E) : X.oneSkeleton.Adj (X.src e) (X.tgt e) := ⟨e, rfl, rfl⟩

/-- Every adjacent pair in `X.oneSkeleton` corresponds to a unique oriented edge of `X`. -/
theorem existsUnique_edge_of_adj (h : X.oneSkeleton.Adj u v) :
    ∃! e : E, X.src e = u ∧ X.tgt e = v := by
  obtain ⟨e, hs, ht⟩ := h
  exact ⟨e, ⟨hs, ht⟩, fun _ ⟨hs', ht'⟩ ↦ X.eq_of_src_tgt (hs'.trans hs.symm) (ht'.trans ht.symm)⟩

/-- Extract the unique oriented edge of `X` witnessing `X.oneSkeleton.Adj u v`. -/
noncomputable def edgeOfAdj (h : X.oneSkeleton.Adj u v) : E := h.choose

@[simp, grind =] lemma src_edgeOfAdj (h : X.oneSkeleton.Adj u v) : X.src (X.edgeOfAdj h) = u :=
  h.choose_spec.1

@[simp, grind =] lemma tgt_edgeOfAdj (h : X.oneSkeleton.Adj u v) : X.tgt (X.edgeOfAdj h) = v :=
  h.choose_spec.2

lemma edgeOfAdj_eq_iff (h : X.oneSkeleton.Adj u v) (e : E) :
    X.edgeOfAdj h = e ↔ X.src e = u ∧ X.tgt e = v :=
  ⟨fun he ↦ ⟨he ▸ X.src_edgeOfAdj h, he ▸ X.tgt_edgeOfAdj h⟩,
   fun ⟨hs, ht⟩ ↦
     X.eq_of_src_tgt ((X.src_edgeOfAdj h).trans hs.symm) ((X.tgt_edgeOfAdj h).trans ht.symm)⟩

@[simp] lemma edgeOfAdj_adj_src_tgt (e : E) : X.edgeOfAdj (X.adj_src_tgt e) = e :=
  (X.edgeOfAdj_eq_iff _ e).mpr ⟨rfl, rfl⟩

lemma edgeOfAdj_symm (h : X.oneSkeleton.Adj u v) : X.edgeOfAdj h.symm = X.opp (X.edgeOfAdj h) :=
  X.eq_opp_of_src_tgt (by simp) (by simp)

lemma boundsSquare_adj₁₂ (h : X.BoundsSquare u₁ u₂ u₃ u₄) : X.oneSkeleton.Adj u₁ u₂ := by
  obtain ⟨e₁, _, _, _, hsq, rfl, rfl, _, _⟩ := h; exact ⟨e₁, rfl, X.isSquare_tgt_one hsq⟩
end Basic

/-! ### 2. Edge Paths, Reversal, Walk Bijection, and Distance -/
section EdgePath
variable {V E : Type*}

/-- `X.IsPath u w v` means `w : List E` is a valid directed edge path from `u` to `v` in `X`. -/
@[expose] def IsPath (X : SquareComplex V E) : V → List E → V → Prop
  | u, [], v => u = v
  | u, e :: w, v => X.src e = u ∧ IsPath X (X.tgt e) w v

/-- Reverse an edge list by reversing order and replacing each oriented edge with its opposite. -/
@[expose] def reversePath (X : SquareComplex V E) (w : List E) : List E := w.reverse.map X.opp

lemma reversePath_def (X : SquareComplex V E) (w : List E) :
    X.reversePath w = w.reverse.map X.opp := rfl

@[simp, grind =] lemma reversePath_nil (X : SquareComplex V E) : X.reversePath [] = [] := rfl
@[simp, grind =] lemma reversePath_cons (X : SquareComplex V E) (e : E) (w : List E) :
    X.reversePath (e :: w) = X.reversePath w ++ [X.opp e] := by simp [reversePath]
@[simp, grind =] lemma reversePath_append (X : SquareComplex V E) (w₁ w₂ : List E) :
    X.reversePath (w₁ ++ w₂) = X.reversePath w₂ ++ X.reversePath w₁ := by simp [reversePath]
@[simp, grind =] lemma reversePath_reversePath (X : SquareComplex V E) (w : List E) :
    X.reversePath (X.reversePath w) = w := by
  simp [reversePath, List.map_reverse, Function.comp_def, X.opp_opp]
@[simp, grind =] lemma length_reversePath (X : SquareComplex V E) (w : List E) :
    (X.reversePath w).length = w.length := by simp [reversePath]

variable {X : SquareComplex V E} {u v m w₀ u₁ u₂ v₁ v₂ : V} {e : E} {w w₁ w₂ : List E}
@[simp, grind =] lemma isPath_nil : X.IsPath u [] v ↔ u = v := Iff.rfl
@[simp, grind =] lemma isPath_cons :
    X.IsPath u (e :: w) v ↔ X.src e = u ∧ X.IsPath (X.tgt e) w v := Iff.rfl
lemma isPath_singleton : X.IsPath u [e] v ↔ X.src e = u ∧ X.tgt e = v := by simp

lemma isPath_append : X.IsPath u (w₁ ++ w₂) v ↔ ∃ m, X.IsPath u w₁ m ∧ X.IsPath m w₂ v := by
  induction w₁ generalizing u with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.cons_append, isPath_cons, ih]
    exact ⟨fun ⟨h, m, a, b⟩ ↦ ⟨m, ⟨h, a⟩, b⟩, fun ⟨m, ⟨h, a⟩, b⟩ ↦ ⟨h, m, a, b⟩⟩

lemma IsPath.append (h₁ : X.IsPath u w₁ m) (h₂ : X.IsPath m w₂ v) : X.IsPath u (w₁ ++ w₂) v :=
  isPath_append.mpr ⟨m, h₁, h₂⟩

lemma IsPath.target_unique (h₁ : X.IsPath u w v₁) (h₂ : X.IsPath u w v₂) : v₁ = v₂ := by
  induction w generalizing u with
  | nil => exact h₁.symm.trans h₂ | cons _ _ ih => exact ih h₁.2 h₂.2

lemma IsPath.source_unique (h₁ : X.IsPath u₁ w v) (h₂ : X.IsPath u₂ w v) : u₁ = u₂ := by
  cases w with | nil => exact h₁.trans h₂.symm | cons _ _ => exact h₁.1.symm.trans h₂.1

lemma IsPath.reverse (h : X.IsPath u w v) : X.IsPath v (X.reversePath w) u := by
  induction w generalizing u with
  | nil => exact h.symm
  | cons e _ ih =>
    rw [reversePath_cons]
    exact (ih h.2).append (isPath_singleton.mpr ⟨X.src_opp e, by simp [h.1]⟩)

@[simp] lemma isPath_reversePath_iff : X.IsPath v (X.reversePath w) u ↔ X.IsPath u w v :=
  ⟨fun h ↦ by simpa only [X.reversePath_reversePath] using h.reverse, IsPath.reverse⟩

/-- Convert a valid directed edge path into a walk in `X.oneSkeleton`. -/
@[expose] def walkOfIsPath (X : SquareComplex V E) :
    ∀ {u v : V} {w : List E}, X.IsPath u w v → X.oneSkeleton.Walk u v
  | _, _, [], h => h ▸ .nil
  | _, _, e :: _, ⟨hs, hw⟩ => hs ▸ .cons (X.adj_src_tgt e) (walkOfIsPath X hw)

@[simp] lemma length_walkOfIsPath (h : X.IsPath u w v) : (X.walkOfIsPath h).length = w.length := by
  induction w generalizing u with
  | nil => cases h; rfl | cons _ _ ih => rcases h with ⟨rfl, hw⟩; simp [walkOfIsPath, ih hw]

/-- Extract the unique directed edge list of a walk in `X.oneSkeleton`. -/
noncomputable def pathOfWalk (X : SquareComplex V E) : ∀ {u v : V}, X.oneSkeleton.Walk u v → List E
  | _, _, .nil => []
  | _, _, .cons h p => X.edgeOfAdj h :: pathOfWalk X p

@[simp] lemma pathOfWalk_nil (X : SquareComplex V E) (u : V) :
    X.pathOfWalk (.nil : X.oneSkeleton.Walk u u) = [] := by
  rw [pathOfWalk]
@[simp] lemma pathOfWalk_cons (h : X.oneSkeleton.Adj u v) (p : X.oneSkeleton.Walk v w₀) :
    X.pathOfWalk (.cons h p) = X.edgeOfAdj h :: X.pathOfWalk p := by
  rw [pathOfWalk]

lemma isPath_pathOfWalk (p : X.oneSkeleton.Walk u v) : X.IsPath u (X.pathOfWalk p) v := by
  induction p with
  | nil => rfl
  | cons h _ ih => exact isPath_cons.mpr ⟨X.src_edgeOfAdj h, (X.tgt_edgeOfAdj h).symm ▸ ih⟩

@[simp] lemma length_pathOfWalk (p : X.oneSkeleton.Walk u v) :
    (X.pathOfWalk p).length = p.length := by
  induction p with | nil => rfl | cons _ _ ih => simp [ih]

lemma pathOfWalk_append (p : X.oneSkeleton.Walk u v) (q : X.oneSkeleton.Walk v w₀) :
    X.pathOfWalk (p.append q) = X.pathOfWalk p ++ X.pathOfWalk q := by
  induction p with | nil => rfl | cons _ _ ih => simp [ih]

lemma pathOfWalk_walkOfIsPath (h : X.IsPath u w v) : X.pathOfWalk (X.walkOfIsPath h) = w := by
  induction w generalizing u with
  | nil => cases h; rfl | cons _ _ ih => rcases h with ⟨rfl, hw⟩; simp [walkOfIsPath, ih hw]

lemma walkOfIsPath_pathOfWalk (p : X.oneSkeleton.Walk u v) :
    X.walkOfIsPath (isPath_pathOfWalk p) = p := by
  induction p with
  | nil => rfl
  | @cons _ _ _ h p ih =>
    have hs := X.src_edgeOfAdj h; have ht := X.tgt_edgeOfAdj h
    change X.walkOfIsPath (w := X.edgeOfAdj h :: X.pathOfWalk p)
      ⟨hs, ht.symm ▸ isPath_pathOfWalk p⟩ = SimpleGraph.Walk.cons h p
    generalize X.edgeOfAdj h = e at hs ht ⊢; subst hs ht
    exact congrArg (SimpleGraph.Walk.cons _) ih

/-- Canonical bijection between valid directed edge paths and walks in `X.oneSkeleton`. -/
noncomputable def pathEquivWalk (X : SquareComplex V E) (u v : V) :
    { w : List E // X.IsPath u w v } ≃ X.oneSkeleton.Walk u v where
  toFun w := X.walkOfIsPath w.property
  invFun p := ⟨X.pathOfWalk p, isPath_pathOfWalk p⟩
  left_inv w := Subtype.ext (pathOfWalk_walkOfIsPath w.property)
  right_inv p := walkOfIsPath_pathOfWalk p

@[simp] lemma pathEquivWalk_apply (X : SquareComplex V E) {u v : V}
    (w : { w : List E // X.IsPath u w v }) : X.pathEquivWalk u v w = X.walkOfIsPath w.property := by
  rw [pathEquivWalk]; rfl
@[simp] lemma pathEquivWalk_symm_apply (X : SquareComplex V E) {u v : V}
    (p : X.oneSkeleton.Walk u v) : ((X.pathEquivWalk u v).symm p).val = X.pathOfWalk p := by
  rw [pathEquivWalk]; rfl

lemma reachable_iff_exists_isPath : X.oneSkeleton.Reachable u v ↔ ∃ w : List E, X.IsPath u w v :=
  ⟨fun ⟨p⟩ ↦ ⟨X.pathOfWalk p, isPath_pathOfWalk p⟩, fun ⟨_, hw⟩ ↦ ⟨X.walkOfIsPath hw⟩⟩

lemma connected_oneSkeleton_iff (X : SquareComplex V E) :
    X.oneSkeleton.Connected ↔ Nonempty V ∧ ∀ u v : V, ∃ w : List E, X.IsPath u w v :=
  ⟨fun h ↦ ⟨h.nonempty, fun _ _ ↦ reachable_iff_exists_isPath.mp (h _ _)⟩,
   fun ⟨_, hall⟩ ↦ ⟨fun _ _ ↦ reachable_iff_exists_isPath.mpr (hall _ _)⟩⟩

lemma dist_le_length_of_isPath (h : X.IsPath u w v) : X.oneSkeleton.dist u v ≤ w.length :=
  length_walkOfIsPath h ▸ X.oneSkeleton.dist_le (X.walkOfIsPath h)

/-- For reachable vertices `u, v`, there exists an edge path realizing `X.oneSkeleton.dist u v`. -/
theorem exists_isPath_length_eq_dist (hr : X.oneSkeleton.Reachable u v) :
    ∃ w : List E, X.IsPath u w v ∧ w.length = X.oneSkeleton.dist u v := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  exact ⟨X.pathOfWalk p, isPath_pathOfWalk p, (length_pathOfWalk p).trans hp⟩

/-- For reachable `u, v`, `X.oneSkeleton.dist u v` is the infimum of edge path lengths. -/
theorem dist_eq_sInf_length_isPath (hr : X.oneSkeleton.Reachable u v) :
    X.oneSkeleton.dist u v = sInf { n : ℕ | ∃ w : List E, X.IsPath u w v ∧ w.length = n } := by
  obtain ⟨w₀, hw₀, hlen₀⟩ := exists_isPath_length_eq_dist hr
  exact le_antisymm (le_csInf ⟨w₀.length, w₀, hw₀, rfl⟩ fun _ ⟨_, hw, hn⟩ ↦
    hn ▸ dist_le_length_of_isPath hw) (Nat.sInf_le ⟨w₀, hw₀, hlen₀⟩)
end EdgePath

/-! ### 3. Combinatorial Homotopy and Parity -/

section Homotopy
variable {V E : Type*}

/-- Square-flip step replacing `[e₁, e₂]` with `[X.opp e₄, X.opp e₃]` across a square. -/
inductive SquareFlipStep (X : SquareComplex V E) : List E → List E → Prop
  | flip (p s : List E) {e₁ e₂ e₃ e₄ : E} (hsq : X.isSquare e₁ e₂ e₃ e₄) :
      SquareFlipStep X (p ++ e₁ :: e₂ :: s) (p ++ X.opp e₄ :: X.opp e₃ :: s)

/-- Equivalence relation generated by elementary square flips (`SquareFlipStep`). -/
@[expose] def SquareSwapEquiv (X : SquareComplex V E) : List E → List E → Prop :=
  Relation.ReflTransGen X.SquareFlipStep

variable {X : SquareComplex V E} {a b u v m : V} {w w₁ w₂ w₃ w₁' w₂' q : List E}
lemma squareSwapEquiv_def (X : SquareComplex V E) :
    X.SquareSwapEquiv = Relation.ReflTransGen X.SquareFlipStep := rfl
lemma SquareFlipStep.symm (h : X.SquareFlipStep w₁ w₂) : X.SquareFlipStep w₂ w₁ := by
  cases h with | flip p s hsq => simpa only [X.opp_opp] using flip p s (X.isSquare_rev hsq)
lemma SquareFlipStep.length_eq (h : X.SquareFlipStep w₁ w₂) : w₁.length = w₂.length := by
  cases h; simp
lemma SquareFlipStep.isPath_iff (h : X.SquareFlipStep w₁ w₂) :
    X.IsPath u w₁ v ↔ X.IsPath u w₂ v := by
  cases h with | @flip p s _ _ _ _ hsq =>
    simp only [isPath_append, isPath_cons]
    refine ⟨fun ⟨m, hm, hs₁, _, hs⟩ ↦ ⟨m, hm, by rw [X.src_opp, X.isSquare_tgt_four hsq, hs₁],
        by rw [X.src_opp, X.tgt_opp, X.isSquare_tgt_three hsq],
        by rwa [X.tgt_opp, ← X.isSquare_tgt_two hsq]⟩,
      fun ⟨m, hm, hs₄, _, hs⟩ ↦ ⟨m, hm, by rw [← X.isSquare_tgt_four hsq, ← X.src_opp, hs₄],
        (X.isSquare_tgt_one hsq).symm, by rwa [X.isSquare_tgt_two hsq, ← X.tgt_opp]⟩⟩
lemma SquareFlipStep.append_left (q : List E) (h : X.SquareFlipStep w₁ w₂) :
    X.SquareFlipStep (q ++ w₁) (q ++ w₂) := by
  cases h with | flip p s hsq => simpa only [List.append_assoc] using flip (q ++ p) s hsq
lemma SquareFlipStep.append_right (h : X.SquareFlipStep w₁ w₂) (q : List E) :
    X.SquareFlipStep (w₁ ++ q) (w₂ ++ q) := by
  cases h with | flip p s hsq =>
    simpa only [List.append_assoc, List.cons_append] using flip p (s ++ q) hsq
lemma SquareFlipStep.reverse (h : X.SquareFlipStep w₁ w₂) :
    X.SquareFlipStep (X.reversePath w₁) (X.reversePath w₂) := by
  cases h with | @flip p s _ _ _ _ hsq =>
    simpa only [reversePath_append, reversePath_cons, List.append_assoc, List.cons_append,
      List.nil_append, X.opp_opp] using
      flip (X.reversePath s) (X.reversePath p) (X.isSquare_rot_two (X.isSquare_rev hsq))
lemma SquareSwapEquiv.refl (w : List E) : X.SquareSwapEquiv w w := Relation.ReflTransGen.refl
lemma SquareSwapEquiv.trans (h₁ : X.SquareSwapEquiv w₁ w₂) (h₂ : X.SquareSwapEquiv w₂ w₃) :
    X.SquareSwapEquiv w₁ w₃ := Relation.ReflTransGen.trans h₁ h₂
lemma SquareSwapEquiv.symm (h : X.SquareSwapEquiv w₁ w₂) : X.SquareSwapEquiv w₂ w₁ := by
  induction h with | refl => exact .refl _ | tail _ hs ih => exact .head hs.symm ih

/-- `SquareSwapEquiv` is an equivalence relation on `List E`. -/
theorem equivalence_squareSwapEquiv (X : SquareComplex V E) : Equivalence X.SquareSwapEquiv :=
  ⟨SquareSwapEquiv.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

lemma SquareSwapEquiv.length_eq (h : X.SquareSwapEquiv w₁ w₂) : w₁.length = w₂.length := by
  induction h with | refl => rfl | tail _ hs ih => exact ih.trans hs.length_eq
lemma SquareSwapEquiv.isPath_iff (h : X.SquareSwapEquiv w₁ w₂) :
    X.IsPath u w₁ v ↔ X.IsPath u w₂ v := by
  induction h with | refl => exact Iff.rfl | tail _ hs ih => exact ih.trans hs.isPath_iff
lemma SquareSwapEquiv.append_left (h : X.SquareSwapEquiv w₁ w₂) (q : List E) :
    X.SquareSwapEquiv (q ++ w₁) (q ++ w₂) := by
  induction h with | refl => exact .refl _ | tail _ hs ih => exact ih.tail (hs.append_left q)
lemma SquareSwapEquiv.append_right (h : X.SquareSwapEquiv w₁ w₂) (q : List E) :
    X.SquareSwapEquiv (w₁ ++ q) (w₂ ++ q) := by
  induction h with | refl => exact .refl _ | tail _ hs ih => exact ih.tail (hs.append_right q)

/-- Elementary backtracking step between edge paths from `u` to `v`. -/
inductive BacktrackStep (X : SquareComplex V E) (u v : V) : List E → List E → Prop
  | insert {p s : List E} {m : V} {e : E} (hp : X.IsPath u p m) (hs : X.IsPath m s v)
      (he : X.src e = m) : BacktrackStep X u v (p ++ s) (p ++ e :: X.opp e :: s)
  | delete {p s : List E} {m : V} {e : E} (hp : X.IsPath u p m) (hs : X.IsPath m s v)
      (he : X.src e = m) : BacktrackStep X u v (p ++ e :: X.opp e :: s) (p ++ s)

lemma BacktrackStep.symm (h : X.BacktrackStep u v w₁ w₂) : X.BacktrackStep u v w₂ w₁ := by
  cases h with | insert a b c => exact .delete a b c | delete a b c => exact .insert a b c
lemma BacktrackStep.isPath_left (h : X.BacktrackStep u v w₁ w₂) : X.IsPath u w₁ v := by
  cases h with
  | insert hp hs _ => exact hp.append hs
  | delete hp hs he => exact hp.append ⟨he, ⟨X.src_opp _, by rwa [X.tgt_opp, he]⟩⟩
lemma BacktrackStep.isPath_right (h : X.BacktrackStep u v w₁ w₂) : X.IsPath u w₂ v :=
  h.symm.isPath_left
lemma BacktrackStep.length_mod_two (h : X.BacktrackStep u v w₁ w₂) :
    w₁.length % 2 = w₂.length % 2 := by cases h <;> simp <;> omega
lemma BacktrackStep.append_left (hq : X.IsPath a q u) (h : X.BacktrackStep u v w₁ w₂) :
    X.BacktrackStep a v (q ++ w₁) (q ++ w₂) := by
  cases h with
  | insert hp hs he => simpa only [List.append_assoc] using insert (hq.append hp) hs he
  | delete hp hs he => simpa only [List.append_assoc] using delete (hq.append hp) hs he
lemma BacktrackStep.append_right (h : X.BacktrackStep u v w₁ w₂) (hq : X.IsPath v q b) :
    X.BacktrackStep u b (w₁ ++ q) (w₂ ++ q) := by
  cases h with
  | insert hp hs he =>
      simpa only [List.append_assoc, List.cons_append] using insert hp (hs.append hq) he
  | delete hp hs he =>
      simpa only [List.append_assoc, List.cons_append] using delete hp (hs.append hq) he
lemma BacktrackStep.reverse (h : X.BacktrackStep u v w₁ w₂) :
    X.BacktrackStep v u (X.reversePath w₁) (X.reversePath w₂) := by
  cases h <;> simpa only [reversePath_append, reversePath_cons, List.append_assoc,
    List.cons_append, List.nil_append, X.opp_opp] using by
      first | exact insert ‹X.IsPath _ _ _›.reverse ‹X.IsPath _ _ _›.reverse ‹_›
            | exact delete ‹X.IsPath _ _ _›.reverse ‹X.IsPath _ _ _›.reverse ‹_›

/-- Single combinatorial homotopy move between edge paths from `u` to `v`. -/
inductive HomotopyStep (X : SquareComplex V E) (u v : V) : List E → List E → Prop
  | backtrack {w₁ w₂ : List E} (h : X.BacktrackStep u v w₁ w₂) : HomotopyStep X u v w₁ w₂
  | squareFlip {w₁ w₂ : List E} (hp : X.IsPath u w₁ v) (h : X.SquareFlipStep w₁ w₂) :
      HomotopyStep X u v w₁ w₂
lemma HomotopyStep.symm (h : X.HomotopyStep u v w₁ w₂) : X.HomotopyStep u v w₂ w₁ := by
  cases h with
  | backtrack hb => exact .backtrack hb.symm
  | squareFlip hp hf => exact .squareFlip (hf.isPath_iff.mp hp) hf.symm
lemma HomotopyStep.isPath_left (h : X.HomotopyStep u v w₁ w₂) : X.IsPath u w₁ v := by
  cases h with | backtrack hb => exact hb.isPath_left | squareFlip hp _ => exact hp
lemma HomotopyStep.isPath_right (h : X.HomotopyStep u v w₁ w₂) : X.IsPath u w₂ v :=
  h.symm.isPath_left
lemma HomotopyStep.length_mod_two (h : X.HomotopyStep u v w₁ w₂) :
    w₁.length % 2 = w₂.length % 2 := by
  cases h with | backtrack hb => exact hb.length_mod_two | squareFlip _ hf => rw [hf.length_eq]

/-- Combinatorial path homotopy relative to fixed endpoints `u, v`. -/
@[expose] def Homotopic (X : SquareComplex V E) (u v : V) : List E → List E → Prop :=
  Relation.ReflTransGen (X.HomotopyStep u v)
lemma homotopic_def (X : SquareComplex V E) (u v : V) :
    X.Homotopic u v = Relation.ReflTransGen (X.HomotopyStep u v) := rfl
lemma Homotopic.refl (w : List E) : X.Homotopic u v w w := Relation.ReflTransGen.refl
lemma Homotopic.trans (h₁ : X.Homotopic u v w₁ w₂) (h₂ : X.Homotopic u v w₂ w₃) :
    X.Homotopic u v w₁ w₃ := Relation.ReflTransGen.trans h₁ h₂
lemma Homotopic.symm (h : X.Homotopic u v w₁ w₂) : X.Homotopic u v w₂ w₁ := by
  induction h with | refl => exact .refl _ | tail _ hs ih => exact .head hs.symm ih

/-- `Homotopic u v` is an equivalence relation on `List E`. -/
theorem equivalence_homotopic (X : SquareComplex V E) (u v : V) : Equivalence (X.Homotopic u v) :=
  ⟨Homotopic.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

lemma Homotopic.of_squareSwapEquiv (hp : X.IsPath u w₁ v) (h : X.SquareSwapEquiv w₁ w₂) :
    X.Homotopic u v w₁ w₂ := by
  induction h with
  | refl => exact .refl _
  | tail hp' hs ih => exact ih.tail (.squareFlip ((SquareSwapEquiv.isPath_iff hp').mp hp) hs)
lemma Homotopic.isPath_iff (h : X.Homotopic u v w₁ w₂) : X.IsPath u w₁ v ↔ X.IsPath u w₂ v := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ hs ih => exact ⟨fun _ ↦ hs.isPath_right, fun _ ↦ ih.mpr hs.isPath_left⟩
lemma Homotopic.length_mod_two (h : X.Homotopic u v w₁ w₂) : w₁.length % 2 = w₂.length % 2 := by
  induction h with | refl => rfl | tail _ hs ih => exact ih.trans hs.length_mod_two
lemma Homotopic.append_left (h : X.Homotopic u v w₁ w₂) (hq : X.IsPath a q u) :
    X.Homotopic a v (q ++ w₁) (q ++ w₂) := by
  induction h with
  | refl => exact .refl _
  | tail _ hs ih => exact ih.tail (by cases hs with
    | backtrack hb => exact .backtrack (hb.append_left hq)
    | squareFlip hp hf => exact .squareFlip (hq.append hp) (hf.append_left q))
lemma Homotopic.append_right (h : X.Homotopic u v w₁ w₂) (hq : X.IsPath v q b) :
    X.Homotopic u b (w₁ ++ q) (w₂ ++ q) := by
  induction h with
  | refl => exact .refl _
  | tail _ hs ih => exact ih.tail (by cases hs with
    | backtrack hb => exact .backtrack (hb.append_right hq)
    | squareFlip hp hf => exact .squareFlip (hp.append hq) (hf.append_right q))
lemma Homotopic.append (h₁ : X.Homotopic u m w₁ w₁') (h₂ : X.Homotopic m v w₂ w₂')
    (hp₁' : X.IsPath u w₁' m) (hp₂ : X.IsPath m w₂ v) : X.Homotopic u v (w₁ ++ w₂) (w₁' ++ w₂') :=
  (h₁.append_right hp₂).trans (h₂.append_left hp₁')
lemma Homotopic.reverse (h : X.Homotopic u v w₁ w₂) :
    X.Homotopic v u (X.reversePath w₁) (X.reversePath w₂) := by
  induction h with
  | refl => exact .refl _
  | tail _ hs ih => exact ih.tail (by cases hs with
    | backtrack hb => exact .backtrack hb.reverse
    | squareFlip hp hf => exact .squareFlip hp.reverse hf.reverse)

/-- Concatenating a path with its reverse is combinatorially null-homotopic. -/
theorem Homotopic.append_reversePath_nil (h : X.IsPath u w v) :
    X.Homotopic u u (w ++ X.reversePath w) [] := by
  induction w generalizing u with
  | nil => exact .refl _
  | cons e w ih =>
    rcases h with ⟨rfl, hw⟩
    simpa only [reversePath_cons, List.cons_append, List.singleton_append, List.nil_append,
      List.append_assoc] using (((ih hw).append_left (isPath_singleton.mpr ⟨rfl, rfl⟩)).append_right
        (isPath_singleton.mpr ⟨X.src_opp e, X.tgt_opp e⟩)).trans (.single (.backtrack
          (BacktrackStep.delete (p := []) (s := []) (m := X.src e) rfl rfl rfl)))

lemma Homotopic.reversePath_append_nil (h : X.IsPath u w v) :
    X.Homotopic v v (X.reversePath w ++ w) [] := by
  simpa only [X.reversePath_reversePath] using Homotopic.append_reversePath_nil h.reverse

/-- The oriented boundary of any square $2$-cell is null-homotopic. -/
theorem Homotopic.square_boundary_nil {e₁ e₂ e₃ e₄ : E} (hsq : X.isSquare e₁ e₂ e₃ e₄) :
    X.Homotopic (X.src e₁) (X.src e₁) [e₁, e₂, e₃, e₄] [] := by
  have hp : X.IsPath (X.src e₁) [e₁, e₂, e₃, e₄] (X.src e₁) :=
    ⟨rfl, (X.isSquare_tgt_one hsq).symm, (X.isSquare_tgt_two hsq).symm,
      (X.isSquare_tgt_three hsq).symm, X.isSquare_tgt_four hsq⟩
  have h1 : X.Homotopic (X.src e₁) (X.src e₁) [e₁, e₂, e₃, e₄] [X.opp e₄, X.opp e₃, e₃, e₄] :=
    .single (.squareFlip hp (.flip [] [e₃, e₄] hsq))
  have h34 : X.IsPath (X.src e₃) [e₃, e₄] (X.src e₁) :=
    ⟨rfl, (X.isSquare_tgt_three hsq).symm, X.isSquare_tgt_four hsq⟩
  exact h1.trans (by simpa [reversePath] using Homotopic.reversePath_append_nil h34)
end Homotopy

/-! ### 4. Structural Axioms of Combinatorial Nonpositive Curvature -/

section Axioms
variable {V E : Type*}

/-- Combinatorial simple connectivity: `X.oneSkeleton` is connected and every closed edge path
is combinatorially null-homotopic. -/
@[expose] def IsSimplyConnected (X : SquareComplex V E) : Prop :=
  X.oneSkeleton.Connected ∧ ∀ (u : V) (w : List E), X.IsPath u w u → X.Homotopic u u w []

lemma isSimplyConnected_def (X : SquareComplex V E) : X.IsSimplyConnected =
    (X.oneSkeleton.Connected ∧ ∀ (u : V) (w : List E), X.IsPath u w u → X.Homotopic u u w []) :=
  rfl

/-- Simple connectivity reduces to null-homotopy of closed paths at a single basepoint `u₀`. -/
theorem isSimplyConnected_of_connected_basepoint {X : SquareComplex V E}
    (hconn : X.oneSkeleton.Connected) (u₀ : V)
    (hloop : ∀ w : List E, X.IsPath u₀ w u₀ → X.Homotopic u₀ u₀ w []) : X.IsSimplyConnected := by
  refine ⟨hconn, fun u w hw ↦ ?_⟩
  obtain ⟨p, hp⟩ := reachable_iff_exists_isPath.mp (hconn u₀ u)
  have hL := Homotopic.reversePath_append_nil hp
  have h1 : X.Homotopic u u ((X.reversePath p ++ p) ++ (w ++ (X.reversePath p ++ p)))
      (X.reversePath p ++ p) := by
    simpa only [List.append_nil, List.append_assoc] using
      ((hloop _ ((hp.append hw).append hp.reverse)).append_left hp.reverse).append_right hp
  have hb : X.Homotopic u u (w ++ (X.reversePath p ++ p)) w := by
    simpa only [List.append_nil] using hL.append_left hw
  exact (((hL.append_right (hw.append (hp.reverse.append hp))).trans hb).symm.trans h1).trans hL

/-- In a simply connected square complex, any two edge paths with the same endpoints are
combinatorially homotopic. -/
theorem IsSimplyConnected.homotopic_of_isPath {X : SquareComplex V E} (hSC : X.IsSimplyConnected)
    {u v : V} {w₁ w₂ : List E} (h₁ : X.IsPath u w₁ v) (h₂ : X.IsPath u w₂ v) :
    X.Homotopic u v w₁ w₂ :=
  (show X.Homotopic u v (w₁ ++ (X.reversePath w₂ ++ w₂)) w₁ by
      simpa only [List.append_nil] using
        (Homotopic.reversePath_append_nil h₂).append_left h₁).symm.trans
    (by simpa only [List.append_assoc, List.nil_append] using
      (hSC.2 u _ (h₁.append h₂.reverse)).append_right h₂)

lemma IsSimplyConnected.even_length_of_isPath {X : SquareComplex V E} (hSC : X.IsSimplyConnected)
    {u : V} {w : List E} (hw : X.IsPath u w u) : Even w.length :=
  Nat.even_iff.mpr (by simpa using (hSC.2 u w hw).length_mod_two)

lemma IsSimplyConnected.even_length_of_walk {X : SquareComplex V E} (hSC : X.IsSimplyConnected)
    {u : V} (p : X.oneSkeleton.Walk u u) : Even p.length :=
  length_pathOfWalk p ▸ hSC.even_length_of_isPath (isPath_pathOfWalk p)

/-- The `1`-skeleton of any simply connected square complex is bipartite (zero odd cycles). -/
theorem IsSimplyConnected.isBipartite_oneSkeleton {X : SquareComplex V E}
    (hSC : X.IsSimplyConnected) : X.oneSkeleton.IsBipartite := by
  obtain ⟨u₀⟩ := hSC.1.nonempty
  refine SimpleGraph.IsBipartiteWith.isBipartite (s := { v | Even (X.oneSkeleton.dist u₀ v) })
    (t := { v | Odd (X.oneSkeleton.dist u₀ v) })
    ⟨Set.disjoint_left.mpr fun _ h₁ h₂ ↦ Nat.not_even_iff_odd.mpr h₂ h₁, ?_⟩
  rintro _ _ ⟨e, rfl, rfl⟩
  obtain ⟨w₁, hw₁, hd₁⟩ := exists_isPath_length_eq_dist (hSC.1 u₀ (X.src e))
  obtain ⟨w₂, hw₂, hd₂⟩ := exists_isPath_length_eq_dist (hSC.1 u₀ (X.tgt e))
  have ⟨k, hk⟩ := hSC.even_length_of_isPath (hw₁.append (isPath_cons.mpr ⟨rfl, hw₂.reverse⟩))
  simp only [List.length_append, List.length_cons, length_reversePath, hd₁, hd₂] at hk
  rcases Nat.even_or_odd (X.oneSkeleton.dist u₀ (X.src e)) with hv | hv
  · have ⟨m, hm⟩ := hv; exact Or.inl ⟨hv, Nat.odd_iff.mpr (by omega)⟩
  · have ⟨m, hm⟩ := hv; exact Or.inr ⟨hv, Nat.even_iff.mpr (by omega)⟩

/-- Every square $2$-cell of `X` is embedded: its four boundary vertices are pairwise distinct. -/
@[expose] def IsEmbeddedSquares (X : SquareComplex V E) : Prop :=
  ∀ ⦃e₁ e₂ e₃ e₄ : E⦄, X.isSquare e₁ e₂ e₃ e₄ → [X.src e₁, X.src e₂, X.src e₃, X.src e₄].Nodup

lemma isEmbeddedSquares_def (X : SquareComplex V E) : X.IsEmbeddedSquares =
    (∀ ⦃e₁ e₂ e₃ e₄ : E⦄, X.isSquare e₁ e₂ e₃ e₄ →
      [X.src e₁, X.src e₂, X.src e₃, X.src e₄].Nodup) := rfl

/-- Embeddedness of squares is equivalent to opposite corners of every square being distinct. -/
theorem isEmbeddedSquares_iff_diag_ne (X : SquareComplex V E) :
    X.IsEmbeddedSquares ↔ ∀ ⦃e₁ e₂ e₃ e₄ : E⦄, X.isSquare e₁ e₂ e₃ e₄ → X.src e₁ ≠ X.src e₃ :=
  ⟨fun h _ _ _ _ hsq ↦ by
      have hn := h hsq; simp only [List.nodup_cons, List.mem_cons, not_or] at hn; exact hn.1.2.1,
    fun h e₁ e₂ e₃ e₄ hsq ↦ by
      simp [List.nodup_cons, X.isSquare_tgt_one hsq ▸ X.src_ne_tgt e₁, h hsq,
        X.isSquare_tgt_four hsq ▸ X.tgt_ne_src e₄, X.isSquare_tgt_two hsq ▸ X.src_ne_tgt e₂,
        h (X.isSquare_rot hsq), X.isSquare_tgt_three hsq ▸ X.src_ne_tgt e₃]⟩

/-- Two distinct squares never share two consecutive oriented edges. -/
@[expose] def NoSharedConsecutiveEdges (X : SquareComplex V E) : Prop :=
  ∀ ⦃e₁ e₂ e₃ e₄ e₃' e₄' : E⦄, X.isSquare e₁ e₂ e₃ e₄ → X.isSquare e₁ e₂ e₃' e₄' →
    e₃ = e₃' ∧ e₄ = e₄'

lemma noSharedConsecutiveEdges_def (X : SquareComplex V E) : X.NoSharedConsecutiveEdges =
    (∀ ⦃e₁ e₂ e₃ e₄ e₃' e₄' : E⦄, X.isSquare e₁ e₂ e₃ e₄ → X.isSquare e₁ e₂ e₃' e₄' →
      e₃ = e₃' ∧ e₄ = e₄') := rfl

/-- By simplicity, `NoSharedConsecutiveEdges` is equivalent to uniqueness of the opposite corner
vertex given two consecutive oriented edges. -/
theorem noSharedConsecutiveEdges_iff_corner_eq (X : SquareComplex V E) :
    X.NoSharedConsecutiveEdges ↔ ∀ ⦃e₁ e₂ e₃ e₄ e₃' e₄' : E⦄,
      X.isSquare e₁ e₂ e₃ e₄ → X.isSquare e₁ e₂ e₃' e₄' → X.src e₄ = X.src e₄' :=
  ⟨fun h _ _ _ _ _ _ h₁ h₂ ↦ congrArg X.src (h h₁ h₂).2,
   fun h _ _ _ _ _ _ h₁ h₂ ↦ let h4 := h h₁ h₂
     ⟨X.eq_of_src_tgt ((X.isSquare_tgt_two h₁).symm.trans (X.isSquare_tgt_two h₂))
        ((X.isSquare_tgt_three h₁).trans (h4.trans (X.isSquare_tgt_three h₂).symm)),
      X.eq_of_src_tgt h4 ((X.isSquare_tgt_four h₁).trans (X.isSquare_tgt_four h₂).symm)⟩⟩

lemma NoSharedConsecutiveEdges.boundsSquare_unique_corner {X : SquareComplex V E}
    (h : X.NoSharedConsecutiveEdges) {u₁ u₂ u₃ u₄ u₄' : V} (h₁ : X.BoundsSquare u₁ u₂ u₃ u₄)
    (h₂ : X.BoundsSquare u₁ u₂ u₃ u₄') : u₄ = u₄' := by
  obtain ⟨e₁, e₂, _, _, hsq₁, hs₁, hs₂, hs₃, hs₄⟩ := h₁
  obtain ⟨e₁', e₂', _, _, hsq₂, hs₁', hs₂', hs₃', hs₄'⟩ := h₂
  obtain rfl : e₁ = e₁' := X.eq_of_src_tgt (hs₁.trans hs₁'.symm) ((X.isSquare_tgt_one hsq₁).trans
    (hs₂.trans (hs₂'.symm.trans (X.isSquare_tgt_one hsq₂).symm)))
  obtain rfl : e₂ = e₂' := X.eq_of_src_tgt (hs₂.trans hs₂'.symm) ((X.isSquare_tgt_two hsq₁).trans
    (hs₃.trans (hs₃'.symm.trans (X.isSquare_tgt_two hsq₂).symm)))
  exact hs₄.symm.trans ((congrArg X.src (h hsq₁ hsq₂).2).trans hs₄')

/-- Link flag condition: every cycle of three squares meeting pairwise along three edges
`e₁, e₂, e₃` issuing from a common corner spans the remaining three faces of a $3$-cube. -/
@[expose] def ThreeSquareCyclesSpanCube (X : SquareComplex V E) : Prop :=
  ∀ ⦃e₁ e₂ e₃ f₁₂ f₂₁ f₂₃ f₃₂ f₁₃ f₃₁ : E⦄,
    X.isSquare e₁ f₁₂ (X.opp f₂₁) (X.opp e₂) → X.isSquare e₂ f₂₃ (X.opp f₃₂) (X.opp e₃) →
    X.isSquare e₁ f₁₃ (X.opp f₃₁) (X.opp e₃) → ∃ g₁ g₂ g₃ : E,
      X.isSquare f₁₂ g₃ (X.opp g₂) (X.opp f₁₃) ∧ X.isSquare f₂₁ g₃ (X.opp g₁) (X.opp f₂₃) ∧
      X.isSquare f₃₁ g₂ (X.opp g₁) (X.opp f₃₂)

lemma threeSquareCyclesSpanCube_def (X : SquareComplex V E) : X.ThreeSquareCyclesSpanCube =
    (∀ ⦃e₁ e₂ e₃ f₁₂ f₂₁ f₂₃ f₃₂ f₁₃ f₃₁ : E⦄,
      X.isSquare e₁ f₁₂ (X.opp f₂₁) (X.opp e₂) → X.isSquare e₂ f₂₃ (X.opp f₃₂) (X.opp e₃) →
      X.isSquare e₁ f₁₃ (X.opp f₃₁) (X.opp e₃) → ∃ g₁ g₂ g₃ : E,
        X.isSquare f₁₂ g₃ (X.opp g₂) (X.opp f₁₃) ∧ X.isSquare f₂₁ g₃ (X.opp g₁) (X.opp f₂₃) ∧
        X.isSquare f₃₁ g₂ (X.opp g₁) (X.opp f₃₂)) := rfl

/-- Vertex-level apex existence induced by `ThreeSquareCyclesSpanCube`. -/
theorem ThreeSquareCyclesSpanCube.exists_apex {X : SquareComplex V E}
    (h : X.ThreeSquareCyclesSpanCube) {u v₁ v₂ v₃ w₁₂ w₂₃ w₁₃ : V}
    (h12 : X.BoundsSquare u v₁ w₁₂ v₂) (h23 : X.BoundsSquare u v₂ w₂₃ v₃)
    (h13 : X.BoundsSquare u v₁ w₁₃ v₃) :
    ∃ z : V, X.BoundsSquare v₁ w₁₂ z w₁₃ ∧ X.BoundsSquare v₂ w₁₂ z w₂₃ ∧
      X.BoundsSquare v₃ w₁₃ z w₂₃ := by
  obtain ⟨e₁, f₁₂, p₂₁, q₂, hs12, rfl, hv₁, hw₁₂, hv₂⟩ := h12
  obtain ⟨e₂, f₂₃, p₃₂, q₃, hs23, hu2, hv₂', hw₂₃, hv₃⟩ := h23
  obtain ⟨e₁', f₁₃, p₃₁, q₃', hs13, hu1', hv₁', hw₁₃, hv₃'⟩ := h13
  have hq₂ : q₂ = X.opp e₂ := X.eq_opp_of_src_tgt
    (hv₂.trans (hv₂'.symm.trans (X.isSquare_tgt_one hs23).symm))
    ((X.isSquare_tgt_four hs12).trans hu2.symm)
  have hq₃ : q₃' = q₃ := X.eq_of_src_tgt (hv₃'.trans hv₃.symm) ((X.isSquare_tgt_four hs13).trans
    (hu1'.trans (hu2.symm.trans (X.isSquare_tgt_four hs23).symm)))
  have he₁' : e₁' = e₁ := X.eq_of_src_tgt hu1' ((X.isSquare_tgt_one hs13).trans
    (hv₁'.trans (hv₁.symm.trans (X.isSquare_tgt_one hs12).symm)))
  rw [hq₂] at hs12 hv₂; rw [hq₃, he₁'] at hs13; rw [hq₃] at hv₃'
  obtain ⟨g₁, g₂, g₃, hg1, hg2, hg3⟩ := h
    (by rwa [X.opp_opp] : X.isSquare e₁ f₁₂ (X.opp (X.opp p₂₁)) (X.opp e₂))
    (by rwa [X.opp_opp, X.opp_opp] : X.isSquare e₂ f₂₃ (X.opp (X.opp p₃₂)) (X.opp (X.opp q₃)))
    (by rwa [X.opp_opp, X.opp_opp] : X.isSquare e₁ f₁₃ (X.opp (X.opp p₃₁)) (X.opp (X.opp q₃)))
  have htg1 : X.tgt g₃ = X.tgt g₁ := by rw [← X.src_opp g₁, ← X.isSquare_tgt_two hg2]
  have htg2 : X.tgt g₃ = X.tgt g₂ := by rw [← X.src_opp g₂, ← X.isSquare_tgt_two hg1]
  have hg3' : X.isSquare (X.opp p₃₁) g₂ (X.opp g₁) p₃₂ := by rwa [X.opp_opp] at hg3
  exact ⟨X.tgt g₃,
    ⟨f₁₂, g₃, X.opp g₂, X.opp f₁₃, hg1, hv₁,
      (X.isSquare_tgt_one hg1).symm.trans ((X.isSquare_tgt_two hs12).trans hw₁₂),
      by rw [X.src_opp, ← htg2], by rw [X.src_opp, X.isSquare_tgt_two hs13]; exact hw₁₃⟩,
    ⟨X.opp p₂₁, g₃, X.opp g₁, X.opp f₂₃, hg2,
      by rw [X.src_opp, X.isSquare_tgt_three hs12]; exact hv₂,
      by rw [← X.isSquare_tgt_one hg2, X.tgt_opp]; exact hw₁₂, by rw [X.src_opp, ← htg1],
      by rw [X.src_opp, X.isSquare_tgt_two hs23]; exact hw₂₃⟩,
    ⟨X.opp p₃₁, g₂, X.opp g₁, p₃₂, hg3', by rw [X.src_opp, X.isSquare_tgt_three hs13]; exact hv₃',
      by rw [← X.isSquare_tgt_one hg3', X.tgt_opp]; exact hw₁₃, by rw [X.src_opp, ← htg1], hw₂₃⟩⟩

/-- Combinatorial $\mathrm{CAT}(0)$ square complex bundling the four axioms. -/
class IsCATZero (X : SquareComplex V E) : Prop where
  /-- Simple connectivity. -/
  simplyConnected : X.IsSimplyConnected
  /-- Embedded square $2$-cells. -/
  embeddedSquares : X.IsEmbeddedSquares
  /-- No two distinct squares share two consecutive oriented edges. -/
  noSharedConsecutiveEdges : X.NoSharedConsecutiveEdges
  /-- Every cycle of three squares spans the remaining three faces of a $3$-cube. -/
  threeSquareCyclesSpanCube : X.ThreeSquareCyclesSpanCube

lemma isCATZero_iff (X : SquareComplex V E) :
    X.IsCATZero ↔ X.IsSimplyConnected ∧ X.IsEmbeddedSquares ∧
      X.NoSharedConsecutiveEdges ∧ X.ThreeSquareCyclesSpanCube :=
  ⟨fun h ↦ ⟨h.simplyConnected, h.embeddedSquares, h.noSharedConsecutiveEdges,
    h.threeSquareCyclesSpanCube⟩, fun ⟨a, b, c, d⟩ ↦ ⟨a, b, c, d⟩⟩
end Axioms

/-! ### 5. Cayley Square Complexes and Simple Connectivity via Presentations -/

section Cayley
variable {G : Type*} [Group G]

/-- The dihedral closure of a $4$-relator predicate `R` on a group `G`. -/
@[expose] def dihedralClosure (R : G → G → G → G → Prop) (s₁ s₂ s₃ s₄ : G) : Prop :=
  R s₁ s₂ s₃ s₄ ∨ R s₂ s₃ s₄ s₁ ∨ R s₃ s₄ s₁ s₂ ∨ R s₄ s₁ s₂ s₃ ∨ R s₄⁻¹ s₃⁻¹ s₂⁻¹ s₁⁻¹ ∨
    R s₃⁻¹ s₂⁻¹ s₁⁻¹ s₄⁻¹ ∨ R s₂⁻¹ s₁⁻¹ s₄⁻¹ s₃⁻¹ ∨ R s₁⁻¹ s₄⁻¹ s₃⁻¹ s₂⁻¹

lemma dihedralClosure_rot {R : G → G → G → G → Prop} {s₁ s₂ s₃ s₄ : G}
    (h : dihedralClosure R s₁ s₂ s₃ s₄) : dihedralClosure R s₂ s₃ s₄ s₁ := by
  rcases h with h | h | h | h | h | h | h | h <;> tauto

lemma dihedralClosure_rev {R : G → G → G → G → Prop} {s₁ s₂ s₃ s₄ : G}
    (h : dihedralClosure R s₁ s₂ s₃ s₄) : dihedralClosure R s₄⁻¹ s₃⁻¹ s₂⁻¹ s₁⁻¹ := by
  rcases h with h | h | h | h | h | h | h | h <;> simp only [dihedralClosure, inv_inv] <;> tauto

lemma dihedralClosure_mul_eq_one {R : G → G → G → G → Prop}
    (hR : ∀ {a b c d : G}, R a b c d → a * b * c * d = 1) {s₁ s₂ s₃ s₄ : G}
    (h : dihedralClosure R s₁ s₂ s₃ s₄) : s₁ * s₂ * s₃ * s₄ = 1 := by
  have rot : ∀ {a b c d : G}, a * b * c * d = 1 → b * c * d * a = 1 := fun {a _ _ _} hab ↦ by
    simpa [mul_assoc] using congrArg (fun x ↦ a⁻¹ * x * a) hab
  have rev : ∀ {a b c d : G}, a * b * c * d = 1 → d⁻¹ * c⁻¹ * b⁻¹ * a⁻¹ = 1 := fun hab ↦ by
    simpa [mul_inv_rev, mul_assoc] using congrArg Inv.inv hab
  rcases h with h | h | h | h | h | h | h | h
  · exact hR h
  · exact rot (rot (rot (hR h)))
  · exact rot (rot (hR h))
  · exact rot (hR h)
  · simpa using rev (hR h)
  · simpa using rot (rev (hR h))
  · simpa using rot (rot (rev (hR h)))
  · simpa using rot (rot (rot (rev (hR h))))

/-- Cayley square complex of `G` with symmetric generating set `S` (`1 ∉ S`) and
dihedral-invariant $4$-relator predicate `R`. Oriented edges `(g, s) : G × S` go `g → g * s`. -/
@[expose] def cayley {S : Set G} (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : G) ∉ S)
    (R : G → G → G → G → Prop)
    (hR_mul : ∀ {s₁ s₂ s₃ s₄}, R s₁ s₂ s₃ s₄ → s₁ * s₂ * s₃ * s₄ = 1)
    (hR_rot : ∀ {s₁ s₂ s₃ s₄}, R s₁ s₂ s₃ s₄ → R s₂ s₃ s₄ s₁)
    (hR_rev : ∀ {s₁ s₂ s₃ s₄}, R s₁ s₂ s₃ s₄ → R s₄⁻¹ s₃⁻¹ s₂⁻¹ s₁⁻¹) :
    SquareComplex G (G × S) where
  src e := e.1
  tgt e := e.1 * e.2.val
  opp e := (e.1 * e.2.val, ⟨e.2.val⁻¹, hS_symm e.2.val e.2.property⟩)
  opp_opp e := by ext <;> simp
  src_opp _ := rfl
  src_ne_tgt e h := hS_one ((mul_left_cancel (h.symm.trans (mul_one e.1).symm)) ▸ e.2.property)
  eq_of_src_tgt h₁ h₂ := Prod.ext h₁ (Subtype.ext (mul_left_cancel (h₁ ▸ h₂)))
  squares := { q | q.1.1 * q.1.2.val = q.2.1.1 ∧ q.2.1.1 * q.2.1.2.val = q.2.2.1.1 ∧
    q.2.2.1.1 * q.2.2.1.2.val = q.2.2.2.1 ∧ R q.1.2.val q.2.1.2.val q.2.2.1.2.val q.2.2.2.2.val }
  tgt_eq_src_of_mem_squares h := h.1
  rot_mem_squares {e₁ e₂ _ _} h := ⟨h.2.1, h.2.2.1, by
    rw [← h.2.2.1, ← h.2.1, ← h.1, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc e₁.2.val,
      ← mul_assoc (e₁.2.val * e₂.2.val), hR_mul h.2.2.2, mul_one], hR_rot h.2.2.2⟩
  rev_mem_squares h := ⟨by simp [h.2.2.1], by simp [h.2.1], by simp [h.1], hR_rev h.2.2.2⟩

/-- Evaluate a signed letter `(a, b) : α × Bool` in `G` via `f : α → G`. -/
@[expose] def evalLetter {α : Type*} (f : α → G) (l : α × Bool) : G :=
  if l.2 then f l.1 else (f l.1)⁻¹

section CayleyAPI
variable {S : Set G} (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : G) ∉ S)
  {R : G → G → G → G → Prop}
  (hR_mul : ∀ {s₁ s₂ s₃ s₄}, R s₁ s₂ s₃ s₄ → s₁ * s₂ * s₃ * s₄ = 1)
  (hR_rot : ∀ {s₁ s₂ s₃ s₄}, R s₁ s₂ s₃ s₄ → R s₂ s₃ s₄ s₁)
  (hR_rev : ∀ {s₁ s₂ s₃ s₄}, R s₁ s₂ s₃ s₄ → R s₄⁻¹ s₃⁻¹ s₂⁻¹ s₁⁻¹)

@[simp, grind =] lemma cayley_src (e : G × S) :
    (cayley hS_symm hS_one R hR_mul hR_rot hR_rev).src e = e.1 := rfl
@[simp, grind =] lemma cayley_tgt (e : G × S) :
    (cayley hS_symm hS_one R hR_mul hR_rot hR_rev).tgt e = e.1 * e.2.val := rfl
@[simp, grind =] lemma cayley_opp (e : G × S) :
    (cayley hS_symm hS_one R hR_mul hR_rot hR_rev).opp e =
      (e.1 * e.2.val, ⟨e.2.val⁻¹, hS_symm _ e.2.property⟩) := rfl
@[grind =] lemma cayley_isSquare_iff (e₁ e₂ e₃ e₄ : G × S) :
    (cayley hS_symm hS_one R hR_mul hR_rot hR_rev).isSquare e₁ e₂ e₃ e₄ ↔
      e₁.1 * e₁.2.val = e₂.1 ∧ e₂.1 * e₂.2.val = e₃.1 ∧ e₃.1 * e₃.2.val = e₄.1 ∧
      R e₁.2.val e₂.2.val e₃.2.val e₄.2.val := Iff.rfl

/-- The `1`-skeleton of `SquareComplex.cayley` equals Mathlib's `SimpleGraph.mulCayley S`. -/
theorem oneSkeleton_cayley :
    (cayley hS_symm hS_one R hR_mul hR_rot hR_rev).oneSkeleton = SimpleGraph.mulCayley S := by
  ext u v; rw [oneSkeleton_adj, SimpleGraph.mulCayley_adj]; constructor
  · rintro ⟨⟨g, s, hs⟩, rfl, rfl⟩
    exact ⟨fun h ↦ hS_one ((mul_left_cancel (h.symm.trans (mul_one g).symm)) ▸ hs),
      Or.inl (by simpa using hs)⟩
  · rintro ⟨_, hv | hv⟩
    · exact ⟨(u, ⟨u⁻¹ * v, hv⟩), rfl, mul_inv_cancel_left u v⟩
    · exact ⟨(u, ⟨u⁻¹ * v, by simpa [mul_inv_rev] using hS_symm (v⁻¹ * u) hv⟩),
        rfl, mul_inv_cancel_left u v⟩

variable {α : Type*} {f : α → G}
private lemma evalLetter_mem (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hf : ∀ a, f a ∈ S) (l : α × Bool) :
    evalLetter f l ∈ S := by cases hb : l.2 <;> simp [evalLetter, hb, hf, hS_symm]
private lemma evalLetter_not (a : α) (b : Bool) :
    evalLetter f (a, !b) = (evalLetter f (a, b))⁻¹ := by cases b <;> simp [evalLetter]
private def evalWord (f : α → G) : List (α × Bool) → G
  | [] => 1 | l :: L => evalLetter f l * evalWord f L
private lemma evalWord_append (L₁ L₂ : List (α × Bool)) :
    evalWord f (L₁ ++ L₂) = evalWord f L₁ * evalWord f L₂ := by
  induction L₁ with | nil => simp [evalWord] | cons _ _ ih => simp [evalWord, ih, mul_assoc]
private lemma evalWord_eq_lift (L : List (α × Bool)) :
    evalWord f L = FreeGroup.lift f (FreeGroup.mk L) := by
  induction L with | nil => exact (map_one _).symm | cons l L ih =>
    rcases l with ⟨a, b⟩
    rw [show FreeGroup.mk ((a, b) :: L) = FreeGroup.mk [(a, b)] * FreeGroup.mk L from rfl,
      map_mul, evalWord, ih]; congr 1; cases b <;> simp [evalLetter]
private def cayleyWordPath (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hf : ∀ a, f a ∈ S) :
    G → List (α × Bool) → List (G × S)
  | _, [] => []
  | g, l :: L => (g, ⟨evalLetter f l, evalLetter_mem hS_symm hf l⟩) ::
      cayleyWordPath hS_symm hf (g * evalLetter f l) L
private lemma cayleyWordPath_append (hf : ∀ a, f a ∈ S) (g : G) (L₁ L₂ : List (α × Bool)) :
    cayleyWordPath hS_symm hf g (L₁ ++ L₂) =
      cayleyWordPath hS_symm hf g L₁ ++ cayleyWordPath hS_symm hf (g * evalWord f L₁) L₂ := by
  induction L₁ generalizing g with
  | nil => simp [cayleyWordPath, evalWord]
  | cons _ _ ih => simp [cayleyWordPath, evalWord, ih, mul_assoc]
private lemma isPath_cayleyWordPath (hf : ∀ a, f a ∈ S) (g : G) (L : List (α × Bool)) :
    (cayley hS_symm hS_one R hR_mul hR_rot hR_rev).IsPath g
      (cayleyWordPath hS_symm hf g L) (g * evalWord f L) := by
  induction L generalizing g with
  | nil => simp [cayleyWordPath, evalWord]
  | cons l _ ih => exact ⟨rfl, by simpa [evalWord, mul_assoc] using ih (g * evalLetter f l)⟩
private lemma cayleyWordPath_invRev (hf : ∀ a, f a ∈ S) (g : G) (L : List (α × Bool)) :
    cayleyWordPath hS_symm hf (g * evalWord f L) (FreeGroup.invRev L) =
      (cayley hS_symm hS_one R hR_mul hR_rot hR_rev).reversePath
        (cayleyWordPath hS_symm hf g L) := by
  induction L generalizing g with | nil => rfl | cons l L ih =>
    rcases l with ⟨a, b⟩
    have hev : evalWord f (FreeGroup.invRev L) = (evalWord f L)⁻¹ := by
      rw [evalWord_eq_lift, evalWord_eq_lift, ← map_inv]; rfl
    rw [show FreeGroup.invRev ((a, b) :: L) = FreeGroup.invRev L ++ [(a, !b)] by
        simp [FreeGroup.invRev], cayleyWordPath_append,
      show cayleyWordPath hS_symm hf g ((a, b) :: L) =
        (g, ⟨evalLetter f (a, b), evalLetter_mem hS_symm hf _⟩) ::
          cayleyWordPath hS_symm hf (g * evalLetter f (a, b)) L from rfl,
      reversePath_cons, show g * evalWord f ((a, b) :: L) =
        (g * evalLetter f (a, b)) * evalWord f L by simp [evalWord, mul_assoc]]
    refine congrArg₂ List.append (ih _) ?_
    rw [hev, mul_assoc, mul_inv_cancel, mul_one]
    exact congrArg (· :: []) (Prod.ext rfl (Subtype.ext (evalLetter_not a b)))

private lemma cayleyWordPath_homotopic_of_mk_eq (hf : ∀ a, f a ∈ S) (g : G)
    {L₁ L₂ : List (α × Bool)} (hmk : FreeGroup.mk L₁ = FreeGroup.mk L₂) :
    (cayley hS_symm hS_one R hR_mul hR_rot hR_rev).Homotopic g (g * evalWord f L₁)
      (cayleyWordPath hS_symm hf g L₁) (cayleyWordPath hS_symm hf g L₂) := by
  let X := cayley hS_symm hS_one R hR_mul hR_rot hR_rev
  have heq : ∀ {A B : List (α × Bool)}, Relation.EqvGen FreeGroup.Red.Step A B →
      evalWord f A = evalWord f B := fun h ↦ by
    rw [evalWord_eq_lift, evalWord_eq_lift]; exact congrArg _ (Quot.eq.mpr h)
  have hgen : ∀ {A B : List (α × Bool)}, Relation.EqvGen FreeGroup.Red.Step A B →
      X.Homotopic g (g * evalWord f A)
        (cayleyWordPath hS_symm hf g A) (cayleyWordPath hS_symm hf g B) := by
    intro A B h
    induction h with
    | rel _ _ hs => cases hs with | @not P Q a b =>
      have hev : evalWord f (P ++ (a, b) :: (a, !b) :: Q) = evalWord f (P ++ Q) := by
        simp [evalWord_append, evalWord, evalLetter_not]
      have hmid : g * evalWord f P * evalLetter f (a, b) * evalLetter f (a, !b) =
          g * evalWord f P := by rw [mul_assoc, evalLetter_not, mul_inv_cancel, mul_one]
      let e : G × S := (g * evalWord f P, ⟨evalLetter f (a, b), evalLetter_mem hS_symm hf _⟩)
      have heopp : X.opp e = (g * evalWord f P * evalLetter f (a, b),
          ⟨evalLetter f (a, !b), evalLetter_mem hS_symm hf _⟩) := by
        ext <;> simp [X, cayley, e, evalLetter_not]
      have hq : X.IsPath (g * evalWord f P) (cayleyWordPath hS_symm hf (g * evalWord f P) Q)
          (g * evalWord f (P ++ Q)) := by
        simpa only [evalWord_append, mul_assoc] using
          isPath_cayleyWordPath hS_symm hS_one hR_mul hR_rot hR_rev hf (g * evalWord f P) Q
      rw [hev, cayleyWordPath_append, cayleyWordPath, cayleyWordPath, ← heopp, hmid,
        cayleyWordPath_append]
      exact .single (.backtrack (BacktrackStep.delete (X := X) (e := e)
        (isPath_cayleyWordPath hS_symm hS_one hR_mul hR_rot hR_rev hf g P) hq rfl))
    | refl _ => exact .refl _
    | symm _ _ hAB ih => exact heq hAB ▸ ih.symm
    | trans _ _ _ hAB _ ih₁ ih₂ => exact ih₁.trans ((heq hAB).symm ▸ ih₂)
  exact hgen (Quot.eq.mp hmk)

/-- Van Kampen simple-connectivity criterion for a Cayley square complex: if `f : α → G`
generates `G`, covers `S`, and `ker (FreeGroup.lift f) ≤ normalClosure rels` where every relator
`r ∈ rels` is trivial, length $2$ (backtrack), or a length-$4$ relator in `R`, then
`SquareComplex.cayley` is simply connected. -/
theorem isSimplyConnected_cayley_of_relators (f : α → G) (rels : Set (FreeGroup α))
    (hf_mem : ∀ a : α, f a ∈ S) (hS_cover : ∀ s ∈ S, ∃ a : α, s = f a ∨ s = (f a)⁻¹)
    (hsurj : Function.Surjective (FreeGroup.lift f))
    (hker : MonoidHom.ker (FreeGroup.lift f) ≤ Subgroup.normalClosure rels)
    (hrels : ∀ r ∈ rels, FreeGroup.lift f r = 1 ∧
      (r = 1 ∨ (∃ l₁ l₂ : α × Bool, r = FreeGroup.mk [l₁, l₂]) ∨
       (∃ l₁ l₂ l₃ l₄ : α × Bool, r = FreeGroup.mk [l₁, l₂, l₃, l₄] ∧
         R (evalLetter f l₁) (evalLetter f l₂) (evalLetter f l₃) (evalLetter f l₄)))) :
    (cayley hS_symm hS_one R hR_mul hR_rot hR_rev).IsSimplyConnected := by
  let X := cayley hS_symm hS_one R hR_mul hR_rot hR_rev
  let wp := cayleyWordPath hS_symm hf_mem
  let mkE (g : G) (l : α × Bool) : G × S := (g, ⟨evalLetter f l, evalLetter_mem hS_symm hf_mem l⟩)
  have ip := isPath_cayleyWordPath hS_symm hS_one hR_mul hR_rot hR_rev hf_mem
  have ir := cayleyWordPath_invRev hS_symm hS_one hR_mul hR_rot hR_rev hf_mem
  have mkEx : ∀ x : FreeGroup α, ∃ L : List (α × Bool), FreeGroup.mk L = x :=
    fun x ↦ Quot.inductionOn x fun L ↦ ⟨L, rfl⟩
  have hmk : ∀ (g : G) {L₁ L₂ : List (α × Bool)}, FreeGroup.mk L₁ = FreeGroup.mk L₂ →
      FreeGroup.lift f (FreeGroup.mk L₁) = 1 → X.Homotopic g g (wp g L₁) (wp g L₂) :=
    fun g _ _ h h1 ↦ by
      have := cayleyWordPath_homotopic_of_mk_eq hS_symm hS_one hR_mul hR_rot hR_rev hf_mem g h
      rwa [evalWord_eq_lift, h1, mul_one] at this
  have hconn : X.oneSkeleton.Connected := (connected_oneSkeleton_iff X).mpr ⟨⟨1⟩, fun u v ↦ by
    obtain ⟨x, hx⟩ := hsurj (u⁻¹ * v); obtain ⟨L, rfl⟩ := mkEx x
    exact ⟨wp u L, by have hp := ip u L; rwa [evalWord_eq_lift, hx, mul_inv_cancel_left] at hp⟩⟩
  let H : Subgroup (FreeGroup α) :=
    { carrier := { x | FreeGroup.lift f x = 1 ∧
        ∀ (g : G) (L : List (α × Bool)), FreeGroup.mk L = x → X.Homotopic g g (wp g L) [] }
      one_mem' := ⟨map_one _, fun g L hL ↦ hmk g hL (by rw [hL, map_one])⟩
      mul_mem' := by
        rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩; obtain ⟨Lx, rfl⟩ := mkEx x; obtain ⟨Ly, rfl⟩ := mkEx y
        refine ⟨by rw [map_mul, hx1, hy1, mul_one], fun g L hL ↦ ?_⟩
        have h2 : wp g (Lx ++ Ly) = wp g Lx ++ wp g Ly := by
          simp only [wp, cayleyWordPath_append, evalWord_eq_lift, hx1, mul_one]
        exact (hmk g (L₂ := Lx ++ Ly) hL (by rw [hL, map_mul, hx1, hy1, mul_one])).trans
          (h2 ▸ Homotopic.append (hx2 g Lx rfl) (hy2 g Ly rfl) rfl
            (by simpa [evalWord_eq_lift, hy1] using ip g Ly))
      inv_mem' := by
        rintro x ⟨hx1, hx2⟩; obtain ⟨Lx, rfl⟩ := mkEx x
        refine ⟨by rw [map_inv, hx1, inv_one], fun g L hL ↦ ?_⟩
        have hr : wp g (FreeGroup.invRev Lx) = X.reversePath (wp g Lx) := by
          simpa [evalWord_eq_lift, hx1] using ir g Lx
        exact (hmk g (L₂ := FreeGroup.invRev Lx) hL (by rw [hL, map_inv, hx1, inv_one])).trans
          (hr ▸ (hx2 g Lx rfl).reverse) }
  have hH_normal : H.Normal := ⟨by
    intro x ⟨hx1, hx2⟩ w; obtain ⟨Lx, rfl⟩ := mkEx x; obtain ⟨Lw, rfl⟩ := mkEx w
    refine ⟨by rw [map_mul, map_mul, map_inv, hx1, mul_one, mul_inv_cancel], fun g L hL ↦ ?_⟩
    have hsp : wp g (Lw ++ Lx ++ FreeGroup.invRev Lw) =
        wp g Lw ++ wp (g * evalWord f Lw) Lx ++ X.reversePath (wp g Lw) := by
      simp only [wp, cayleyWordPath_append, evalWord_append, evalWord_eq_lift Lx, hx1, mul_one]
      exact congrArg _ (ir g Lw)
    have hmid := ((hx2 _ Lx rfl).append_left (ip g Lw)).append_right (ip g Lw).reverse
    rw [List.append_nil] at hmid
    exact ((hmk g (L₂ := Lw ++ Lx ++ FreeGroup.invRev Lw) hL
      (by rw [hL, map_mul, map_mul, map_inv, hx1, mul_one, mul_inv_cancel])).trans
      (hsp ▸ hmid)).trans (Homotopic.append_reversePath_nil (ip g Lw))⟩
  have hle : Subgroup.normalClosure rels ≤ H := Subgroup.normalClosure_le_normal fun r hr ↦ by
    obtain ⟨hr1, hcase⟩ := hrels r hr; refine ⟨hr1, fun g L hL ↦ ?_⟩
    rcases hcase with rfl | ⟨l₁, l₂, rfl⟩ | ⟨l₁, l₂, l₃, l₄, rfl, hR⟩
    · exact hmk g hL (by rw [hL, map_one])
    · have hinv : evalLetter f l₂ = (evalLetter f l₁)⁻¹ := eq_inv_of_mul_eq_one_right (by
        simpa only [evalWord, mul_one] using (evalWord_eq_lift [l₁, l₂]).trans hr1)
      have hp : wp g [l₁, l₂] = [mkE g l₁, X.opp (mkE g l₁)] := by
        simp only [wp, cayleyWordPath, List.cons.injEq, and_true, mkE, true_and]
        exact Prod.ext rfl (Subtype.ext hinv)
      exact (hmk g hL (hL ▸ hr1)).trans (hp ▸ .single (.backtrack
        (BacktrackStep.delete (p := []) (s := []) (m := g) rfl rfl rfl)))
    · exact (hmk g hL (hL ▸ hr1)).trans (Homotopic.square_boundary_nil (X := X) (e₁ := mkE g l₁)
        (e₂ := mkE (g * evalLetter f l₁) l₂) (e₃ := mkE (g * evalLetter f l₁ * evalLetter f l₂) l₃)
        (e₄ := mkE (g * evalLetter f l₁ * evalLetter f l₂ * evalLetter f l₃) l₄)
        ⟨rfl, rfl, rfl, hR⟩)
  refine ⟨hconn, fun u w hw ↦ ?_⟩
  have hlift : ∀ {a b : G} {w : List (G × S)}, X.IsPath a w b → ∃ L, wp a L = w := by
    intro a b w hw'; induction w generalizing a with | nil => exact ⟨[], rfl⟩ | cons e w ih =>
      rcases hw' with ⟨rfl, hw''⟩; obtain ⟨L, hL⟩ := ih hw''
      obtain ⟨c, b, hc⟩ : ∃ c b, e.2.val = evalLetter f (c, b) := by
        rcases hS_cover e.2.val e.2.property with ⟨c, h | h⟩
        · exact ⟨c, true, h⟩
        · exact ⟨c, false, h⟩
      exact ⟨(c, b) :: L, congrArg₂ List.cons (Prod.ext rfl (Subtype.ext hc.symm))
        (by simpa [wp, X, cayley, ← hc] using hL)⟩
  obtain ⟨L, hL⟩ := hlift hw
  have h1 : FreeGroup.lift f (FreeGroup.mk L) = 1 := (evalWord_eq_lift (f := f) L).symm.trans
    (mul_left_cancel ((IsPath.target_unique (hL ▸ ip u L) hw).trans (mul_one u).symm))
  exact hL ▸ (hle (hker h1)).2 u L rfl
end CayleyAPI

/-- Specialization of `isSimplyConnected_cayley_of_relators` to `PresentedGroup rels`. -/
theorem isSimplyConnected_cayley_presentedGroup {α : Type*} (rels : Set (FreeGroup α))
    {S : Set (PresentedGroup rels)} (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : _) ∉ S)
    {R : PresentedGroup rels → PresentedGroup rels →
      PresentedGroup rels → PresentedGroup rels → Prop}
    (hR_mul : ∀ {s₁ s₂ s₃ s₄}, R s₁ s₂ s₃ s₄ → s₁ * s₂ * s₃ * s₄ = 1)
    (hR_rot : ∀ {s₁ s₂ s₃ s₄}, R s₁ s₂ s₃ s₄ → R s₂ s₃ s₄ s₁)
    (hR_rev : ∀ {s₁ s₂ s₃ s₄}, R s₁ s₂ s₃ s₄ → R s₄⁻¹ s₃⁻¹ s₂⁻¹ s₁⁻¹)
    (hof_mem : ∀ a : α, PresentedGroup.of a ∈ S)
    (hS_cover : ∀ s ∈ S, ∃ a : α, s = PresentedGroup.of a ∨ s = (PresentedGroup.of a)⁻¹)
    (hrels : ∀ r ∈ rels, r = 1 ∨ (∃ l₁ l₂ : α × Bool, r = FreeGroup.mk [l₁, l₂]) ∨
      (∃ l₁ l₂ l₃ l₄ : α × Bool, r = FreeGroup.mk [l₁, l₂, l₃, l₄] ∧
        R (evalLetter PresentedGroup.of l₁) (evalLetter PresentedGroup.of l₂)
          (evalLetter PresentedGroup.of l₃) (evalLetter PresentedGroup.of l₄))) :
    (cayley hS_symm hS_one R hR_mul hR_rot hR_rev).IsSimplyConnected := by
  have heq : FreeGroup.lift (PresentedGroup.of (rels := rels)) = PresentedGroup.mk rels := by
    ext a; rfl
  exact isSimplyConnected_cayley_of_relators hS_symm hS_one hR_mul hR_rot hR_rev
    (PresentedGroup.of (rels := rels)) rels hof_mem hS_cover
    (heq ▸ PresentedGroup.mk_surjective rels)
    (fun x hx ↦ PresentedGroup.mk_eq_one_iff.mp (heq ▸ hx))
    (fun r hr ↦ ⟨heq.symm ▸ PresentedGroup.one_of_mem hr, hrels r hr⟩)
end Cayley

/-! ### 6. `[Nontrivial]` Positive and Sharpness Counterexample Witnesses -/

section Witnesses

private lemma isSimplyConnected_of_reduce {V E : Type*} {X : SquareComplex V E} (u₀ : V)
    (hconn : X.oneSkeleton.Connected) (μ : List E → ℕ)
    (hstep : ∀ w : List E, w ≠ [] → X.IsPath u₀ w u₀ → ∃ w', μ w' < μ w ∧ X.Homotopic u₀ u₀ w w') :
    X.IsSimplyConnected := by
  refine isSimplyConnected_of_connected_basepoint hconn u₀ fun w hw ↦ ?_
  induction hn : μ w using Nat.strong_induction_on generalizing w with | _ n ih =>
    by_cases hnil : w = []
    · subst hnil; exact .refl _
    · obtain ⟨w', hlt, hhom⟩ := hstep w hnil hw
      exact hhom.trans (ih (μ w') (hn ▸ hlt) w' (hhom.isPath_iff.mp hw) rfl)

private lemma exists_peak_split {V E : Type*} {X : SquareComplex V E} (wt : V → ℕ) {u₀ : V}
    (h0 : wt u₀ = 0) (hdiff : ∀ e : E, wt (X.src e) ≠ wt (X.tgt e)) {w : List E} (hne : w ≠ [])
    (hw : X.IsPath u₀ w u₀) : ∃ p e₁ e₂ s, w = p ++ e₁ :: e₂ :: s ∧
      wt (X.src e₁) < wt (X.tgt e₁) ∧ wt (X.tgt e₂) < wt (X.tgt e₁) := by
  rcases w with _ | ⟨e₀, r⟩; · exact absurd rfl hne
  have go : ∀ (r : List E) (e₁ : E), X.IsPath (X.tgt e₁) r u₀ → wt (X.src e₁) < wt (X.tgt e₁) →
      ∃ p a b s, e₁ :: r = p ++ a :: b :: s ∧
        wt (X.src a) < wt (X.tgt a) ∧ wt (X.tgt b) < wt (X.tgt a) := by
    intro r; induction r with
    | nil => intro e₁ hr hup; rw [show X.tgt e₁ = u₀ from hr, h0] at hup; omega
    | cons e₂ s ih =>
      intro e₁ ⟨hs₂, hsr⟩ hup
      by_cases hdn : wt (X.tgt e₂) < wt (X.tgt e₁)
      · exact ⟨[], e₁, e₂, s, rfl, hup, hdn⟩
      · have := hdiff e₂; rw [hs₂] at this
        obtain ⟨p, a, b, s', heq, ha, hb⟩ := ih e₂ hsr (by rw [hs₂]; omega)
        exact ⟨e₁ :: p, a, b, s', congrArg (e₁ :: ·) heq, ha, hb⟩
  have := hdiff e₀; exact go r e₀ hw.2 (by rw [hw.1, h0] at this ⊢; omega)

/-- Flip the `i`-th Boolean coordinate of `x : Fin n → Bool`. -/
@[expose] def flipBit {n : ℕ} (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update x i (!x i)

@[simp] lemma flipBit_self {n : ℕ} (x : Fin n → Bool) (i : Fin n) : flipBit x i i = !x i := by
  simp [flipBit]
lemma flipBit_apply_ne {n : ℕ} (x : Fin n → Bool) {i j : Fin n} (h : j ≠ i) :
    flipBit x i j = x j := by simp [flipBit, h]
@[simp] lemma flipBit_flipBit {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    flipBit (flipBit x i) i = x := by ext k; by_cases hk : k = i <;> simp [flipBit, hk]
lemma flipBit_ne {n : ℕ} (x : Fin n → Bool) (i : Fin n) : flipBit x i ≠ x := fun h ↦ by
  have := congrFun h i; simp [flipBit] at this
lemma flipBit_comm {n : ℕ} (x : Fin n → Bool) {i j : Fin n} (hij : i ≠ j) :
    flipBit (flipBit x i) j = flipBit (flipBit x j) i := by
  ext k; by_cases hki : k = i
  · subst hki; simp [flipBit, hij]
  · by_cases hkj : k = j <;> simp [flipBit, hki, hkj, hij.symm]
lemma flipBit_inj {n : ℕ} {x : Fin n → Bool} {i j : Fin n} (h : flipBit x i = flipBit x j) :
    i = j := by by_contra hij; have := congrFun h i; simp [flipBit, hij] at this

private def bitWt {n : ℕ} (x : Fin n → Bool) : ℕ := (List.finRange n).countP (fun i ↦ x i)
private lemma bitWt_zero (n : ℕ) : bitWt (fun _ : Fin n ↦ false) = 0 := by simp [bitWt]
private lemma bitWt_flipBit {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    bitWt (flipBit x i) + (if x i then 1 else 0) = bitWt x + (if x i then 0 else 1) := by
  obtain ⟨l₁, l₂, hfin⟩ := List.append_of_mem (List.mem_finRange i)
  have hnd := List.nodup_finRange n; rw [hfin, List.nodup_append, List.nodup_cons] at hnd
  have h1 : l₁.countP (fun k ↦ flipBit x i k) = l₁.countP (fun k ↦ x k) :=
    List.countP_congr fun k hk ↦ by simp [flipBit, Function.update_of_ne (hnd.2.2 k hk i (by simp))]
  have h2 : l₂.countP (fun k ↦ flipBit x i k) = l₂.countP (fun k ↦ x k) := List.countP_congr
    fun k hk ↦ by simp [flipBit, Function.update_of_ne (fun hki : k = i ↦ hnd.2.1.1 (hki ▸ hk))]
  simp only [bitWt, hfin, List.countP_append, List.countP_cons]; rw [h1, h2]
  simp only [flipBit, Function.update_self]; cases x i <;> simp <;> omega

/-- Oriented edge of `cubeIdealComplex n D`: a vertex `src ∈ D` and a coordinate `dir : Fin n`
whose flipped endpoint `flipBit src dir` also belongs to `D`. -/
@[ext]
structure CubeEdge (n : ℕ) (D : Set (Fin n → Bool)) : Type where
  /-- Base vertex of the oriented hypercube edge. -/
  src : Fin n → Bool
  /-- Flipped coordinate direction. -/
  dir : Fin n
  /-- Membership of `src` in `D`. -/
  src_mem : src ∈ D
  /-- Membership of `flipBit src dir` in `D`. -/
  tgt_mem : flipBit src dir ∈ D

/-- Raw oriented square-boundary predicate on `(Fin n → Bool) × Fin n` for hypercube complexes. -/
@[expose] def cubeSq {n : ℕ} (a b c d : (Fin n → Bool) × Fin n) : Prop :=
  a.2 ≠ b.2 ∧ b.1 = flipBit a.1 a.2 ∧
    c = (flipBit (flipBit a.1 a.2) b.2, a.2) ∧ d = (flipBit a.1 b.2, b.2)

/-- Downward-closed cubical ideal subcomplex of the unit $n$-cube $Q_n$ on `D ⊆ {0, 1}^n`. -/
@[expose] def cubeIdealComplex (n : ℕ) (D : Set (Fin n → Bool)) :
    SquareComplex { x : Fin n → Bool // x ∈ D } (CubeEdge n D) where
  src e := ⟨e.src, e.src_mem⟩
  tgt e := ⟨flipBit e.src e.dir, e.tgt_mem⟩
  opp e := ⟨flipBit e.src e.dir, e.dir, e.tgt_mem, by simpa using e.src_mem⟩
  opp_opp e := CubeEdge.ext (flipBit_flipBit _ _) rfl
  src_opp _ := rfl
  src_ne_tgt e h := flipBit_ne e.src e.dir (congrArg Subtype.val h).symm
  eq_of_src_tgt {e₁ e₂} h₁ h₂ := by
    rcases e₁ with ⟨x₁, i₁, _, _⟩; rcases e₂ with ⟨x₂, i₂, _, _⟩
    obtain rfl : x₁ = x₂ := congrArg Subtype.val h₁
    exact CubeEdge.ext rfl (flipBit_inj (congrArg Subtype.val h₂))
  squares := { q | cubeSq (q.1.src, q.1.dir) (q.2.1.src, q.2.1.dir)
    (q.2.2.1.src, q.2.2.1.dir) (q.2.2.2.src, q.2.2.2.dir) }
  tgt_eq_src_of_mem_squares h := Subtype.ext h.2.1.symm
  rot_mem_squares h := by
    have go : ∀ {a b c d : (Fin n → Bool) × Fin n}, cubeSq a b c d → cubeSq b c d a := by
      rintro ⟨x, i⟩ ⟨y, j⟩ ⟨z, k⟩ ⟨w, l⟩ ⟨hne, hy, h3, h4⟩
      dsimp only at hne hy h3 h4 ⊢; subst hy
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
      exact ⟨hne.symm, rfl, Prod.ext (by rw [flipBit_comm x hne, flipBit_flipBit]) rfl,
        Prod.ext (flipBit_flipBit x _).symm rfl⟩
    exact go h
  rev_mem_squares h := by
    have go : ∀ {a b c d : (Fin n → Bool) × Fin n}, cubeSq a b c d →
        cubeSq (flipBit d.1 d.2, d.2) (flipBit c.1 c.2, c.2)
          (flipBit b.1 b.2, b.2) (flipBit a.1 a.2, a.2) := by
      rintro ⟨x, i⟩ ⟨y, j⟩ ⟨z, k⟩ ⟨w, l⟩ ⟨hne, hy, h3, h4⟩
      dsimp only at hne hy h3 h4 ⊢; subst hy
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
      exact ⟨hne.symm, by rw [flipBit_comm x hne, flipBit_flipBit, flipBit_flipBit],
        Prod.ext (by rw [flipBit_flipBit, flipBit_comm x hne]) rfl,
        Prod.ext (by rw [flipBit_flipBit]) rfl⟩
    exact go h

lemma cubeIdealComplex_isSquare_iff {n : ℕ} {D : Set (Fin n → Bool)}
    (e₁ e₂ e₃ e₄ : CubeEdge n D) :
    (cubeIdealComplex n D).isSquare e₁ e₂ e₃ e₄ ↔
      e₁.dir ≠ e₂.dir ∧ e₂.src = flipBit e₁.src e₁.dir ∧
      e₃.src = flipBit (flipBit e₁.src e₁.dir) e₂.dir ∧ e₃.dir = e₁.dir ∧
      e₄.src = flipBit e₁.src e₂.dir ∧ e₄.dir = e₂.dir := by
  simp [cubeIdealComplex, cubeSq, Prod.mk.injEq, and_assoc]

private lemma cubeIdeal_corner_iff {n : ℕ} {D : Set (Fin n → Bool)}
    (e₁ f₁₂ f₂₁ e₂ : CubeEdge n D) :
    (cubeIdealComplex n D).isSquare e₁ f₁₂
        ((cubeIdealComplex n D).opp f₂₁) ((cubeIdealComplex n D).opp e₂) ↔
      e₁.dir ≠ f₁₂.dir ∧ f₁₂.src = flipBit e₁.src e₁.dir ∧
      f₂₁.src = flipBit e₁.src f₁₂.dir ∧ f₂₁.dir = e₁.dir ∧
      e₂.src = e₁.src ∧ e₂.dir = f₁₂.dir := by
  rcases e₁ with ⟨x, i, _, _⟩; rcases f₁₂ with ⟨y, j, _, _⟩
  rcases f₂₁ with ⟨z, i', _, _⟩; rcases e₂ with ⟨w, j', _, _⟩
  rw [cubeIdealComplex_isSquare_iff]
  change i ≠ j ∧ y = flipBit x i ∧
      flipBit z i' = flipBit (flipBit x i) j ∧ i' = i ∧
      flipBit w j' = flipBit x j ∧ j' = j ↔
    i ≠ j ∧ y = flipBit x i ∧ z = flipBit x j ∧ i' = i ∧ w = x ∧ j' = j
  refine ⟨fun ⟨hne, hy, hz, hi', hw, hj'⟩ ↦ ⟨hne, hy, ?_, hi', ?_, hj'⟩,
    fun ⟨hne, hy, hz, hi', hw, hj'⟩ ↦
      ⟨hne, hy, by rw [hz, hi', flipBit_comm x hne], hi', by rw [hw, hj'], hj'⟩⟩
  · rw [hi'] at hz; have := congrArg (flipBit · i) hz
    rwa [flipBit_comm x hne, flipBit_flipBit, flipBit_flipBit] at this
  · rw [hj'] at hw; have := congrArg (flipBit · j) hw
    rwa [flipBit_flipBit, flipBit_flipBit] at this

private lemma cubeIdeal_axioms (n : ℕ) (D : Set (Fin n → Bool))
    (h0 : (fun _ : Fin n ↦ false) ∈ D)
    (hdown : ∀ {x : Fin n → Bool} (i : Fin n), x ∈ D → x i = true → flipBit x i ∈ D) :
    (cubeIdealComplex n D).IsSimplyConnected ∧ (cubeIdealComplex n D).IsEmbeddedSquares ∧
      (cubeIdealComplex n D).NoSharedConsecutiveEdges := by
  let v0 : { x : Fin n → Bool // x ∈ D } := ⟨fun _ ↦ false, h0⟩
  have hdp : ∀ (x : Fin n → Bool) (hx : x ∈ D),
      ∃ w, (cubeIdealComplex n D).IsPath ⟨x, hx⟩ w v0 := by
    intro x hx; induction hk : bitWt x using Nat.strong_induction_on generalizing x with
    | _ k ih =>
      by_cases hz : x = fun _ ↦ false
      · subst hz; exact ⟨[], rfl⟩
      · obtain ⟨i, hi⟩ : ∃ i : Fin n, x i = true := by
          by_contra hall; push Not at hall
          exact hz (funext fun i ↦ Bool.eq_false_of_not_eq_true (hall i))
        have hlt : bitWt (flipBit x i) < k := by
          have := bitWt_flipBit x i; simp [hi] at this; omega
        obtain ⟨w, hw⟩ := ih _ hlt (flipBit x i) (hdown i hx hi) rfl
        exact ⟨⟨x, i, hx, hdown i hx hi⟩ :: w, ⟨rfl, hw⟩⟩
  refine ⟨isSimplyConnected_of_reduce v0 ((connected_oneSkeleton_iff _).mpr ⟨⟨v0⟩, fun u v ↦
      let ⟨p, hp⟩ := hdp u.val u.property
      let ⟨q, hq⟩ := hdp v.val v.property
      ⟨_, hp.append hq.reverse⟩⟩)
      (fun w ↦ (w.map fun e ↦ bitWt e.src + bitWt (flipBit e.src e.dir)).sum) ?_,
    (isEmbeddedSquares_iff_diag_ne _).mpr ?_, ?_⟩
  · intro w hne hw
    have hdiff : ∀ e : CubeEdge n D, bitWt ((cubeIdealComplex n D).src e).val ≠
        bitWt ((cubeIdealComplex n D).tgt e).val := fun e ↦ by
      have := bitWt_flipBit e.src e.dir; change bitWt e.src ≠ bitWt (flipBit e.src e.dir)
      cases h : e.src e.dir <;> simp [h] at this <;> omega
    obtain ⟨p, e₁, e₂, s, rfl, hlt1, hlt2⟩ := exists_peak_split
      (fun v : { x : Fin n → Bool // x ∈ D } ↦ bitWt v.val) (bitWt_zero n) hdiff hne hw
    obtain ⟨_, hp, hs1, hs2, hs⟩ := isPath_append.mp hw
    have ht1 : flipBit e₁.src e₁.dir = e₂.src := congrArg Subtype.val hs2.symm
    have hlt2' : bitWt (flipBit e₂.src e₂.dir) < bitWt e₂.src := by
      change bitWt (flipBit e₂.src e₂.dir) < bitWt (flipBit e₁.src e₁.dir) at hlt2
      rwa [ht1] at hlt2
    by_cases hdir : e₁.dir = e₂.dir
    · have hopp : e₂ = (cubeIdealComplex n D).opp e₁ := CubeEdge.ext ht1.symm hdir.symm
      have hs' : (cubeIdealComplex n D).IsPath ((cubeIdealComplex n D).src e₁) s v0 := by
        rwa [← (cubeIdealComplex n D).tgt_opp e₁, ← hopp]
      refine ⟨p ++ s, ?_, hopp ▸ .single (.backtrack (BacktrackStep.delete hp (hs1 ▸ hs') hs1))⟩
      simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      have : bitWt e₁.src < bitWt (flipBit e₁.src e₁.dir) := hlt1; omega
    · have hw1 := bitWt_flipBit e₁.src e₁.dir; have hw2 := bitWt_flipBit e₂.src e₂.dir
      have he1_f : e₁.src e₁.dir = false := by
        have : bitWt e₁.src < bitWt (flipBit e₁.src e₁.dir) := hlt1
        cases h : e₁.src e₁.dir <;> simp [h] at hw1 <;> [rfl; omega]
      have he2_t : e₂.src e₂.dir = true := by
        cases h : e₂.src e₂.dir <;> simp [h] at hw2 <;> [omega; rfl]
      have he1_j : e₁.src e₂.dir = true := by
        have := congrFun ht1 e₂.dir
        rwa [flipBit, Function.update_of_ne (Ne.symm hdir), he2_t] at this
      let f₁ : CubeEdge n D := ⟨e₁.src, e₂.dir, e₁.src_mem, hdown e₂.dir e₁.src_mem he1_j⟩
      let f₂ : CubeEdge n D := ⟨flipBit e₁.src e₂.dir, e₁.dir, hdown e₂.dir e₁.src_mem he1_j,
        by rw [← flipBit_comm e₁.src hdir, ht1]; exact e₂.tgt_mem⟩
      have hsq := (cubeIdeal_corner_iff e₁ e₂ f₂ f₁).mpr ⟨hdir, ht1.symm, rfl, rfl, rfl, rfl⟩
      refine ⟨p ++ f₁ :: f₂ :: s, ?_, .single (.squareFlip hw
        (by simpa only [(cubeIdealComplex n D).opp_opp] using
          SquareFlipStep.flip (X := cubeIdealComplex n D) p s hsq))⟩
      simp [he1_f] at hw1
      have hwj := bitWt_flipBit e₁.src e₂.dir; simp [he1_j] at hwj
      have hf2 : flipBit (flipBit e₁.src e₂.dir) e₁.dir = flipBit e₂.src e₂.dir := by
        rw [← flipBit_comm e₁.src hdir, ht1]
      simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, f₁, f₂, hf2]
      rw [← ht1] at hlt2' ⊢; omega
  · intro e₁ e₂ e₃ e₄ hsq h13; rw [cubeIdealComplex_isSquare_iff] at hsq
    have := congrFun (congrArg Subtype.val h13) e₁.dir
    simp [cubeIdealComplex, hsq.2.2.1, flipBit, hsq.1] at this
  · intro e₁ e₂ e₃ e₄ e₃' e₄' h₁ h₂; rw [cubeIdealComplex_isSquare_iff] at h₁ h₂
    exact ⟨CubeEdge.ext (h₁.2.2.1.trans h₂.2.2.1.symm) (h₁.2.2.2.1.trans h₂.2.2.2.1.symm),
      CubeEdge.ext (h₁.2.2.2.2.1.trans h₂.2.2.2.2.1.symm)
        (h₁.2.2.2.2.2.trans h₂.2.2.2.2.2.symm)⟩

/-- The unit $n$-cube square complex $Q_n$ (`Set.univ` ideal of `Fin n → Bool`). -/
abbrev cubeSquareComplex (n : ℕ) := cubeIdealComplex n Set.univ

/-- The unit $n$-cube $Q_n$ satisfies all four axioms of `SquareComplex.IsCATZero`. -/
theorem isCATZero_cubeSquareComplex (n : ℕ) : (cubeSquareComplex n).IsCATZero := by
  have ⟨hSC, hEmb, hNo⟩ := cubeIdeal_axioms n Set.univ trivial (fun _ _ _ ↦ trivial)
  refine ⟨hSC, hEmb, hNo, ?_⟩
  rintro ⟨x, i, _, _⟩ ⟨x₂, j₀, _, _⟩ ⟨x₃, k₀, _, _⟩ ⟨y₁₂, j, _, _⟩ ⟨z₂₁, i₁, _, _⟩
    ⟨y₂₃, k, _, _⟩ ⟨z₃₂, j₁, _, _⟩ ⟨y₁₃, k', _, _⟩ ⟨z₃₁, i₂, _, _⟩ hs12 hs23 hs13
  simp only [cubeIdeal_corner_iff] at hs12 hs23 hs13
  obtain ⟨hij, hy12, hz21, hi1, hx2, hj0⟩ := hs12; subst y₁₂ z₂₁ i₁ x₂ j₀
  obtain ⟨hjk, hy23, hz32, hj1, hx3, hk0⟩ := hs23; subst y₂₃ z₃₂ j₁ x₃ k₀
  obtain ⟨hik, hy13, hz31, hi2, _, hk'⟩ := hs13; subst y₁₃ z₃₁ i₂ k'
  exact ⟨⟨flipBit (flipBit x j) k, i, trivial, trivial⟩,
    ⟨flipBit (flipBit x i) k, j, trivial, trivial⟩,
    ⟨flipBit (flipBit x i) j, k, trivial, trivial⟩,
    (cubeIdeal_corner_iff _ _ _ _).mpr ⟨hjk, rfl, rfl, rfl, rfl, rfl⟩,
    (cubeIdeal_corner_iff _ _ _ _).mpr ⟨hik, flipBit_comm x hij, rfl, rfl, rfl, rfl⟩,
    (cubeIdeal_corner_iff _ _ _ _).mpr
      ⟨hij, flipBit_comm x hik, flipBit_comm x hjk, rfl, rfl, rfl⟩⟩

/-- The corner subcomplex of $Q_3$ deleting `(true, true, true)` (`7` vertices, `3` squares). -/
abbrev cornerCubeThree := cubeIdealComplex 3 { x : Fin 3 → Bool | x ≠ fun _ ↦ true }

/-- `cornerCubeThree` fails only `ThreeSquareCyclesSpanCube`. -/
theorem not_threeSquareCyclesSpanCube_cornerCubeThree :
    ¬ cornerCubeThree.ThreeSquareCyclesSpanCube ∧ cornerCubeThree.IsSimplyConnected ∧
      cornerCubeThree.IsEmbeddedSquares ∧ cornerCubeThree.NoSharedConsecutiveEdges := by
  have hnf : ∀ {x : Fin 3 → Bool} (k : Fin 3), x k = false → x ≠ fun _ ↦ true :=
    fun k hk h ↦ Bool.false_ne_true (hk ▸ congrFun h k)
  have ⟨hSC, hEmb, hNo⟩ := cubeIdeal_axioms 3 { x : Fin 3 → Bool | x ≠ fun _ ↦ true }
    (hnf 0 rfl) (fun i _ hi ↦ hnf i (by simp [flipBit, hi]))
  refine ⟨fun h ↦ ?_, hSC, hEmb, hNo⟩
  let v0 : Fin 3 → Bool := fun _ ↦ false
  let mkSq (i j : Fin 3) (hij : i ≠ j) (h0 : v0 ∈ { x : Fin 3 → Bool | x ≠ fun _ ↦ true })
      (hi : flipBit v0 i ∈ { x : Fin 3 → Bool | x ≠ fun _ ↦ true })
      (hj : flipBit v0 j ∈ { x : Fin 3 → Bool | x ≠ fun _ ↦ true })
      (hij' : flipBit (flipBit v0 i) j ∈ { x : Fin 3 → Bool | x ≠ fun _ ↦ true })
      (hji' : flipBit (flipBit v0 j) i ∈ { x : Fin 3 → Bool | x ≠ fun _ ↦ true }) :=
    (cubeIdeal_corner_iff ⟨v0, i, h0, hi⟩ ⟨flipBit v0 i, j, hi, hij'⟩
      ⟨flipBit v0 j, i, hj, hji'⟩ ⟨v0, j, h0, hj⟩).mpr ⟨hij, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨_, _, g₃, hg1, hg2, _⟩ := h
    (mkSq 0 1 (by decide) (hnf 0 rfl) (hnf 1 rfl) (hnf 0 rfl) (hnf 2 rfl) (hnf 2 rfl))
    (mkSq 1 2 (by decide) (hnf 0 rfl) (hnf 0 rfl) (hnf 0 rfl) (hnf 0 rfl) (hnf 0 rfl))
    (mkSq 0 2 (by decide) (hnf 0 rfl) (hnf 1 rfl) (hnf 0 rfl) (hnf 1 rfl) (hnf 1 rfl))
  rw [cubeIdealComplex_isSquare_iff] at hg1 hg2
  have hdir : g₃.dir = 2 := by
    have h1 := hg1.1.symm; have h0 := hg2.1.symm
    generalize g₃.dir = d at h1 h0 ⊢; fin_cases d <;> simp_all
  exact g₃.tgt_mem (by rw [hg1.2.1, hdir]; ext k; fin_cases k <;> simp [v0, flipBit])

/-- The empty-square $6$-cycle complex $C_6$ on `ZMod 6`. -/
@[expose] def cycleSixComplex : SquareComplex (ZMod 6) (ZMod 6 × Bool) where
  src e := e.1
  tgt e := if e.2 then e.1 + 1 else e.1 - 1
  opp e := (if e.2 then e.1 + 1 else e.1 - 1, !e.2)
  opp_opp e := by rcases e with ⟨a, _ | _⟩ <;> simp
  src_opp _ := rfl
  src_ne_tgt e := by rcases e with ⟨a, b⟩; fin_cases a <;> cases b <;> decide
  eq_of_src_tgt {e₁ e₂} h₁ h₂ := by
    rcases e₁ with ⟨a, b₁⟩; rcases e₂ with ⟨a', b₂⟩; obtain rfl : a = a' := h₁
    fin_cases a <;> cases b₁ <;> cases b₂ <;> first | rfl | exact absurd h₂ (by decide)
  squares := ∅
  tgt_eq_src_of_mem_squares h := h.elim
  rot_mem_squares h := h.elim
  rev_mem_squares h := h.elim

private def cycleWinding (w : List (ZMod 6 × Bool)) : ℤ :=
  (w.map fun e ↦ if e.2 then (1 : ℤ) else -1).sum

private lemma cycleWinding_homotopic {u v : ZMod 6} {w₁ w₂ : List (ZMod 6 × Bool)}
    (h : cycleSixComplex.Homotopic u v w₁ w₂) : cycleWinding w₁ = cycleWinding w₂ := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    rw [ih]; cases hs with
    | squareFlip _ hf => cases hf with | flip _ _ hsq => exact hsq.elim
    | backtrack hb => cases hb with
      | @insert _ _ _ e _ _ _ | @delete _ _ _ e _ _ _ =>
        rcases e with ⟨_, _ | _⟩ <;> simp [cycleWinding, cycleSixComplex]

/-- `C_6` (`cycleSixComplex`) fails only `IsSimplyConnected`. -/
theorem not_isSimplyConnected_cycleSixComplex :
    ¬ cycleSixComplex.IsSimplyConnected ∧ cycleSixComplex.IsEmbeddedSquares ∧
      cycleSixComplex.NoSharedConsecutiveEdges ∧ cycleSixComplex.ThreeSquareCyclesSpanCube := by
  refine ⟨fun hSC ↦ ?_, fun _ _ _ _ h ↦ h.elim, fun _ _ _ _ _ _ h _ ↦ h.elim,
    fun _ _ _ _ _ _ _ _ _ h _ _ ↦ h.elim⟩
  let loop : List (ZMod 6 × Bool) :=
    [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true)]
  have hw := cycleWinding_homotopic
    (hSC.2 0 loop (by dsimp only [loop, IsPath, cycleSixComplex]; decide))
  simp [cycleWinding, loop] at hw

/-- Adjacency predicate for $K_{2,3}$ on `Fin 5` with bipartition `{0, 2}` and `{1, 3, 4}`. -/
@[expose] def k23Adj (u v : Fin 5) : Prop :=
  ((u = 0 ∨ u = 2) ∧ (v = 1 ∨ v = 3 ∨ v = 4)) ∨ ((v = 0 ∨ v = 2) ∧ (u = 1 ∨ u = 3 ∨ u = 4))

/-- Cyclic vertex-quadruple predicate for `(0, 1, 2, 3)` and `(0, 1, 2, 4)` in $K_{2,3}$. -/
@[expose] def k23Sq (a b c d : Fin 5) : Prop :=
  (((a = 0 ∧ c = 2) ∨ (a = 2 ∧ c = 0)) ∧ ((b = 1 ∧ (d = 3 ∨ d = 4)) ∨ (d = 1 ∧ (b = 3 ∨ b = 4)))) ∨
  (((b = 0 ∧ d = 2) ∨ (b = 2 ∧ d = 0)) ∧ ((a = 1 ∧ (c = 3 ∨ c = 4)) ∨ (c = 1 ∧ (a = 3 ∨ a = 4))))

/-- Oriented edge of `k23SquareComplex`. -/
@[ext]
structure K23Edge : Type where
  /-- Source vertex in `Fin 5`. -/
  src : Fin 5
  /-- Target vertex in `Fin 5`. -/
  tgt : Fin 5
  /-- Adjacency in $K_{2,3}$. -/
  adj : k23Adj src tgt

/-- The square complex on $K_{2,3}$ (`Fin 5`) with squares `(0,1,2,3)` and `(0,1,2,4)` sharing
the consecutive edges `0→1` and `1→2`. -/
@[expose] def k23SquareComplex : SquareComplex (Fin 5) K23Edge where
  src e := e.src
  tgt e := e.tgt
  opp e := ⟨e.tgt, e.src, e.adj.symm⟩
  opp_opp _ := rfl
  src_opp _ := rfl
  src_ne_tgt e := by
    rcases e with ⟨u, v, hp⟩; dsimp only; intro h
    rcases hp with ⟨rfl | rfl, rfl | rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl | rfl⟩ <;> simp at h
  eq_of_src_tgt h₁ h₂ := K23Edge.ext h₁ h₂
  squares := { q | q.1.tgt = q.2.1.src ∧ q.2.1.tgt = q.2.2.1.src ∧
    q.2.2.1.tgt = q.2.2.2.src ∧ q.2.2.2.tgt = q.1.src ∧
    k23Sq q.1.src q.2.1.src q.2.2.1.src q.2.2.2.src }
  tgt_eq_src_of_mem_squares h := h.1
  rot_mem_squares h := ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.1, h.2.2.2.2.elim
    (fun ⟨a, b⟩ ↦ Or.inr ⟨a.elim (Or.inr ∘ And.symm) (Or.inl ∘ And.symm), b⟩)
    (fun ⟨a, b⟩ ↦ Or.inl ⟨a, b.symm⟩)⟩
  rev_mem_squares {e₁ e₂ e₃ e₄} h := by
    obtain ⟨h1, h2, h3, h4, hv⟩ := h
    refine ⟨h3.symm, h2.symm, h1.symm, h4.symm, ?_⟩
    change k23Sq e₄.tgt e₃.tgt e₂.tgt e₁.tgt; rw [h4, h3, h2, h1]
    exact hv.elim (fun ⟨a, b⟩ ↦ Or.inl ⟨a, b.symm⟩)
      (fun ⟨a, b⟩ ↦ Or.inr ⟨a.elim (Or.inr ∘ And.symm) (Or.inl ∘ And.symm), b⟩)

lemma k23SquareComplex_isSquare_iff (e₁ e₂ e₃ e₄ : K23Edge) :
    k23SquareComplex.isSquare e₁ e₂ e₃ e₄ ↔ e₁.tgt = e₂.src ∧ e₂.tgt = e₃.src ∧
      e₃.tgt = e₄.src ∧ e₄.tgt = e₁.src ∧ k23Sq e₁.src e₂.src e₃.src e₄.src := Iff.rfl

/-- `k23SquareComplex` fails `NoSharedConsecutiveEdges` while satisfying `IsEmbeddedSquares`
and `ThreeSquareCyclesSpanCube`. -/
theorem not_noSharedConsecutiveEdges_k23 :
    ¬ k23SquareComplex.NoSharedConsecutiveEdges ∧ k23SquareComplex.IsEmbeddedSquares ∧
      k23SquareComplex.ThreeSquareCyclesSpanCube := by
  refine ⟨fun h ↦ ?_, (isEmbeddedSquares_iff_diag_ne _).mpr ?_, ?_⟩
  · have heq := (h (e₁ := ⟨0, 1, by simp [k23Adj]⟩) (e₂ := ⟨1, 2, by simp [k23Adj]⟩)
      (e₃ := ⟨2, 3, by simp [k23Adj]⟩) (e₄ := ⟨3, 0, by simp [k23Adj]⟩)
      (e₃' := ⟨2, 4, by simp [k23Adj]⟩) (e₄' := ⟨4, 0, by simp [k23Adj]⟩)
      ⟨rfl, rfl, rfl, rfl, by simp [k23Sq]⟩ ⟨rfl, rfl, rfl, rfl, by simp [k23Sq]⟩).1
    exact absurd (congrArg K23Edge.tgt heq) (by decide)
  · rintro ⟨a, _, _⟩ ⟨b, _, _⟩ ⟨c, _, _⟩ ⟨d, _, _⟩ ⟨_, _, _, _, hv⟩; change a ≠ c
    rcases hv with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩ |
      ⟨_, ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩⟩ <;> decide
  · rintro ⟨u, v₁, _⟩ ⟨u₂, v₂, _⟩ ⟨u₃, v₃, _⟩ ⟨x₁, w₁₂, _⟩ ⟨_, z₂₁, _⟩
      ⟨x₂, w₂₃, _⟩ ⟨_, z₃₂, _⟩ ⟨x₃, w₁₃, _⟩ ⟨_, z₃₁, _⟩ h12 h23 h13
    rw [k23SquareComplex_isSquare_iff] at h12 h23 h13
    change v₁ = x₁ ∧ w₁₂ = z₂₁ ∧ _ ∧ u₂ = u ∧ k23Sq u x₁ z₂₁ v₂ at h12
    change v₂ = x₂ ∧ w₂₃ = z₃₂ ∧ _ ∧ u₃ = u₂ ∧ k23Sq u₂ x₂ z₃₂ v₃ at h23
    change v₁ = x₃ ∧ w₁₃ = z₃₁ ∧ _ ∧ u₃ = u ∧ k23Sq u x₃ z₃₁ v₃ at h13
    rcases h12 with ⟨rfl, _, _, rfl, hs12⟩; rcases h23 with ⟨rfl, _, _, rfl, hs23⟩
    rcases h13 with ⟨rfl, _, _, _, hs13⟩
    rcases hs12 with ⟨⟨rfl, _⟩ | ⟨rfl, _⟩, ⟨hv1, hv2 | hv2⟩ | ⟨hv2, hv1 | hv1⟩⟩ |
      ⟨⟨hv1, hv2⟩ | ⟨hv1, hv2⟩, ⟨rfl, _⟩ | ⟨_, rfl | rfl⟩⟩
    all_goals simp_all [k23Sq]

/-- Non-vacuity `[Nontrivial]` witnesses for all finite witness carriers. -/
theorem nontrivial_witness_carriers :
    Nontrivial { x : Fin 3 → Bool // x ∈ (Set.univ : Set (Fin 3 → Bool)) } ∧
    Nontrivial { x : Fin 3 → Bool // x ≠ fun _ ↦ true } ∧
    Nontrivial (ZMod 6) ∧ Nontrivial (Fin 5) :=
  ⟨⟨⟨fun _ ↦ false, trivial⟩, ⟨fun _ ↦ true, trivial⟩,
      fun h ↦ Bool.false_ne_true (congrFun (congrArg Subtype.val h) 0)⟩,
   ⟨⟨fun _ ↦ false, by decide⟩, ⟨flipBit (fun _ ↦ false) 0, by decide⟩,
    fun h ↦ Bool.false_ne_true (congrFun (congrArg Subtype.val h) 0)⟩,
   ⟨0, 1, by decide⟩, inferInstance⟩
end Witnesses

end SquareComplex

end PaperLib
