module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Planar Max-Degree-4 Tile Templates and Integer-Grid Straight-Line Geometry

Formalizes the two-dimensional integer-grid straight-line geometry certificates and the four
verified $69$-vertex planar maximum-degree-$4$ tile templates (`vertWire`, `splitRight`,
`crossover`, and `edgeCheck`) over a shared integer coordinate array in $[0, 80]^2$ for the
Garey--Johnson--Stockmeyer reduction to Planar Graph 3-Colorability of maximum degree $4$.

## Main declarations

- **Integer-grid straight-line geometry**:
  `Computability.intPointToComplex`, `Computability.intPointToComplex_injective`,
  `Computability.intShift`, `Computability.intShift_injective`, `Computability.intSub`,
  `Computability.intCross`, `Computability.intDot`, `Computability.vertexAvoidsOpenEdge`,
  `Computability.edgesDisjointOpenInteriors`, `Computability.intSub_intShift`,
  `Computability.vertexAvoidsOpenEdge_intShift`,
  `Computability.edgesDisjointOpenInteriors_intShift`,
  `Computability.not_mem_segment_Ioo_of_vertexAvoidsOpenEdge`,
  `Computability.disjoint_segment_Ioo_of_edgesDisjointOpenInteriors`,
  `Computability.segment_image_Ioo_symm`.
- **Shared $69$-vertex coordinate map and open-box containment**:
  `Computability.rotCW`, `Computability.rotCWIter`, `Computability.sectorPort`,
  `Computability.sIn0`, `Computability.corner0`, `Computability.sPort0`,
  `Computability.sPortVert`, `Computability.sInVert`, `Computability.cornerVert`,
  `Computability.tileCoords`, `Computability.tileCoords_ports`,
  `Computability.tileCoords_interior_bounds`, `Computability.tileCoords_injective`,
  `Computability.segment_intShift_tileCoords_mem_openBox`.
- **Splitter, diamond, and the four tile templates**:
  `Computability.adjBoolOfEdgeList`, `Computability.graphOfEdgeList`,
  `Computability.splitterLocalEdges`, `Computability.splitterGraph`,
  `Computability.splitterColoringVec`, `Computability.splitterColoring`,
  `Computability.splitterGraph_coloring_clones_eq`, `Computability.diamondEdges`,
  `Computability.diamondEdges_coloring_eq`, `Computability.portSplitterEdges`,
  `Computability.tileEdges`, `Computability.tileAdjBool`, `Computability.tileTemplate`.
- **Degree bounds, shifted straight-line planarity, and 3-coloring characterization**:
  `Computability.tileTemplate_not_adj_ports`, `Computability.tileTemplate_degree_port_le_two`,
  `Computability.tileTemplate_degree_interior_le_four`,
  `Computability.tileTemplate_not_mem_segment_Ioo`,
  `Computability.tileTemplate_disjoint_segment_Ioo`, `Computability.tilePortRel`,
  `Computability.exists_coloring_tileTemplate_iff`.
-/

@[expose] public section

namespace Computability

/-! ### Section 1: 2D Integer-Grid Straight-Line Geometry Helpers -/

section IntGeometry

/-- Embed an integer grid point `(x, y) : ℤ × ℤ` into `ℂ` as `x + y * I`. -/
def intPointToComplex (p : ℤ × ℤ) : ℂ := ((p.1 : ℝ) : ℂ) + ((p.2 : ℝ) : ℂ) * Complex.I

/-- Definitional expansion of `Computability.intPointToComplex`. -/
theorem intPointToComplex_def (p : ℤ × ℤ) :
    intPointToComplex p = ((p.1 : ℝ) : ℂ) + ((p.2 : ℝ) : ℂ) * Complex.I := rfl

@[simp, grind =] theorem intPointToComplex_re (p : ℤ × ℤ) :
    (intPointToComplex p).re = (p.1 : ℝ) := by simp [intPointToComplex]

@[simp, grind =] theorem intPointToComplex_im (p : ℤ × ℤ) :
    (intPointToComplex p).im = (p.2 : ℝ) := by simp [intPointToComplex]

/-- The integer-grid embedding `Computability.intPointToComplex` into `ℂ` is injective. -/
theorem intPointToComplex_injective : Function.Injective intPointToComplex := fun _ _ hpq ↦
  Prod.ext
    (Int.cast_injective (by simpa only [intPointToComplex_re] using congrArg Complex.re hpq))
    (Int.cast_injective (by simpa only [intPointToComplex_im] using congrArg Complex.im hpq))

/-- Translate an integer grid point `p` by `(dx, dy)`. -/
def intShift (dx dy : ℤ) (p : ℤ × ℤ) : ℤ × ℤ := (dx + p.1, dy + p.2)

/-- Definitional expansion of `Computability.intShift`. -/
theorem intShift_def (dx dy : ℤ) (p : ℤ × ℤ) : intShift dx dy p = (dx + p.1, dy + p.2) := rfl

@[simp, grind =] theorem intShift_fst (dx dy : ℤ) (p : ℤ × ℤ) :
    (intShift dx dy p).1 = dx + p.1 := rfl

@[simp, grind =] theorem intShift_snd (dx dy : ℤ) (p : ℤ × ℤ) :
    (intShift dx dy p).2 = dy + p.2 := rfl

/-- Integer translation `Computability.intShift dx dy` is injective. -/
theorem intShift_injective (dx dy : ℤ) : Function.Injective (intShift dx dy) := fun p q hpq ↦ by
  have h1 : dx + p.1 = dx + q.1 := congrArg Prod.fst hpq
  have h2 : dy + p.2 = dy + q.2 := congrArg Prod.snd hpq
  exact Prod.ext (by omega) (by omega)

/-- Vector difference of two integer grid points. -/
def intSub (p q : ℤ × ℤ) : ℤ × ℤ := (p.1 - q.1, p.2 - q.2)

/-- Definitional expansion of `Computability.intSub`. -/
theorem intSub_def (p q : ℤ × ℤ) : intSub p q = (p.1 - q.1, p.2 - q.2) := rfl

@[simp, grind =] theorem intSub_fst (p q : ℤ × ℤ) : (intSub p q).1 = p.1 - q.1 := rfl

@[simp, grind =] theorem intSub_snd (p q : ℤ × ℤ) : (intSub p q).2 = p.2 - q.2 := rfl

/-- Vector differences are invariant under simultaneous translation `Computability.intShift`. -/
@[simp, grind =]
theorem intSub_intShift (dx dy : ℤ) (p q : ℤ × ℤ) :
    intSub (intShift dx dy p) (intShift dx dy q) = intSub p q :=
  Prod.ext (by simp [intSub]) (by simp [intSub])

/-- Two-dimensional integer cross product `a.1 * b.2 - a.2 * b.1`. -/
def intCross (a b : ℤ × ℤ) : ℤ := a.1 * b.2 - a.2 * b.1

/-- Definitional expansion of `Computability.intCross`. -/
theorem intCross_def (a b : ℤ × ℤ) : intCross a b = a.1 * b.2 - a.2 * b.1 := rfl

/-- Two-dimensional integer dot product `a.1 * b.1 + a.2 * b.2`. -/
def intDot (a b : ℤ × ℤ) : ℤ := a.1 * b.1 + a.2 * b.2

/-- Definitional expansion of `Computability.intDot`. -/
theorem intDot_def (a b : ℤ × ℤ) : intDot a b = a.1 * b.1 + a.2 * b.2 := rfl

/-- Decidable certificate that integer point `w` avoids the open segment between `u` and `v`. -/
def vertexAvoidsOpenEdge (u v w : ℤ × ℤ) : Bool :=
  let r := intSub w u; let d := intSub v u
  intCross r d != 0 || decide (intDot r d ≤ 0) || decide (intDot d d ≤ intDot r d)

/-- Definitional expansion of `Computability.vertexAvoidsOpenEdge`. -/
theorem vertexAvoidsOpenEdge_def (u v w : ℤ × ℤ) :
    vertexAvoidsOpenEdge u v w =
      (intCross (intSub w u) (intSub v u) != 0 ||
        decide (intDot (intSub w u) (intSub v u) ≤ 0) ||
        decide (intDot (intSub v u) (intSub v u) ≤ intDot (intSub w u) (intSub v u))) := rfl

/-- Translation invariance of `Computability.vertexAvoidsOpenEdge`. -/
@[simp, grind =]
theorem vertexAvoidsOpenEdge_intShift (dx dy : ℤ) (u v w : ℤ × ℤ) :
    vertexAvoidsOpenEdge (intShift dx dy u) (intShift dx dy v) (intShift dx dy w) =
      vertexAvoidsOpenEdge u v w := by
  simp only [vertexAvoidsOpenEdge, intSub_intShift]

/-- Decidable certificate that the open line segments `(u₁, v₁)` and `(u₂, v₂)` are disjoint:
either the supporting line of one segment weakly separates the other without containing both
endpoints, or all four points are collinear with disjoint open projections along `v₁ - u₁`. -/
def edgesDisjointOpenInteriors (u₁ v₁ u₂ v₂ : ℤ × ℤ) : Bool :=
  let d₁ := intSub v₁ u₁; let d₂ := intSub v₂ u₂
  let o₁ := intCross d₁ (intSub u₂ u₁); let o₂ := intCross d₁ (intSub v₂ u₁)
  let o₃ := intCross d₂ (intSub u₁ u₂); let o₄ := intCross d₂ (intSub v₁ u₂)
  let a := intDot (intSub u₂ u₁) d₁; let b := intDot (intSub v₂ u₁) d₁
  (decide (0 ≤ o₁ * o₂) && (o₁ != 0 || o₂ != 0)) ||
  (decide (0 ≤ o₃ * o₄) && (o₃ != 0 || o₄ != 0)) ||
  ((o₁ == 0 && o₂ == 0) && (decide (max a b ≤ 0) || decide (intDot d₁ d₁ ≤ min a b)))

/-- Definitional expansion of `Computability.edgesDisjointOpenInteriors`. -/
theorem edgesDisjointOpenInteriors_def (u₁ v₁ u₂ v₂ : ℤ × ℤ) :
    edgesDisjointOpenInteriors u₁ v₁ u₂ v₂ =
      (let d₁ := intSub v₁ u₁; let d₂ := intSub v₂ u₂
       let o₁ := intCross d₁ (intSub u₂ u₁); let o₂ := intCross d₁ (intSub v₂ u₁)
       let o₃ := intCross d₂ (intSub u₁ u₂); let o₄ := intCross d₂ (intSub v₁ u₂)
       (decide (0 ≤ o₁ * o₂) && (o₁ != 0 || o₂ != 0)) ||
       (decide (0 ≤ o₃ * o₄) && (o₃ != 0 || o₄ != 0)) ||
       ((o₁ == 0 && o₂ == 0) &&
         (decide (max (intDot (intSub u₂ u₁) d₁) (intDot (intSub v₂ u₁) d₁) ≤ 0) ||
          decide (intDot d₁ d₁ ≤
            min (intDot (intSub u₂ u₁) d₁) (intDot (intSub v₂ u₁) d₁))))) := rfl

/-- Translation invariance of `Computability.edgesDisjointOpenInteriors`. -/
@[simp, grind =]
theorem edgesDisjointOpenInteriors_intShift (dx dy : ℤ) (u₁ v₁ u₂ v₂ : ℤ × ℤ) :
    edgesDisjointOpenInteriors (intShift dx dy u₁) (intShift dx dy v₁)
        (intShift dx dy u₂) (intShift dx dy v₂) =
      edgesDisjointOpenInteriors u₁ v₁ u₂ v₂ := by
  simp only [edgesDisjointOpenInteriors, intSub_intShift]

private lemma intDot_self_pos_of_ne {u v : ℤ × ℤ} (huv : u ≠ v) :
    (0 : ℝ) < ((intDot (intSub v u) (intSub v u) : ℤ) : ℝ) := by
  have hne : (v.1 : ℝ) - (u.1 : ℝ) ≠ 0 ∨ (v.2 : ℝ) - (u.2 : ℝ) ≠ 0 := by
    by_contra h; push Not at h
    exact huv (Prod.ext (Int.cast_injective (sub_eq_zero.mp h.1)).symm
      (Int.cast_injective (sub_eq_zero.mp h.2)).symm)
  simp only [intDot, intSub, Int.cast_add, Int.cast_mul, Int.cast_sub]
  rcases hne with h1 | h2 <;> (have hsq := mul_self_pos.mpr ‹_›; nlinarith)

private lemma segment_intPointToComplex_re_im (p q : ℤ × ℤ) (t : unitInterval) :
    (_root_.Path.segment (intPointToComplex p) (intPointToComplex q) t).re =
        (p.1 : ℝ) + (t : ℝ) * ((q.1 : ℝ) - (p.1 : ℝ)) ∧
      (_root_.Path.segment (intPointToComplex p) (intPointToComplex q) t).im =
        (p.2 : ℝ) + (t : ℝ) * ((q.2 : ℝ) - (p.2 : ℝ)) := by
  rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, intPointToComplex_re, intPointToComplex_im,
    zero_mul, sub_zero, add_zero]
  constructor <;> ring

/-- Soundness of `Computability.vertexAvoidsOpenEdge`: for `u ≠ v`, if the certificate evaluates
to `true`, then `intPointToComplex w` does not lie in the open segment between `u` and `v`. -/
theorem not_mem_segment_Ioo_of_vertexAvoidsOpenEdge {u v w : ℤ × ℤ} (huv : u ≠ v)
    (h : vertexAvoidsOpenEdge u v w = true) :
    intPointToComplex w ∉
      _root_.Path.segment (intPointToComplex u) (intPointToComplex v) ''
        Set.Ioo (0 : unitInterval) 1 := by
  rintro ⟨t, ⟨ht0, ht1⟩, htw⟩
  have ht0' : (0 : ℝ) < (t : ℝ) := ht0
  have ht1' : (t : ℝ) < 1 := ht1
  have hre := congrArg Complex.re htw
  have him := congrArg Complex.im htw
  rw [(segment_intPointToComplex_re_im u v t).1, intPointToComplex_re] at hre
  rw [(segment_intPointToComplex_re_im u v t).2, intPointToComplex_im] at him
  have hw1 : (w.1 : ℝ) - (u.1 : ℝ) = (t : ℝ) * ((v.1 : ℝ) - (u.1 : ℝ)) := by linarith
  have hw2 : (w.2 : ℝ) - (u.2 : ℝ) = (t : ℝ) * ((v.2 : ℝ) - (u.2 : ℝ)) := by linarith
  have hcrossR : ((intCross (intSub w u) (intSub v u) : ℤ) : ℝ) = 0 := by
    simp only [intCross, intSub, Int.cast_sub, Int.cast_mul]; rw [hw1, hw2]; ring
  have hcross : intCross (intSub w u) (intSub v u) = 0 := by exact_mod_cast hcrossR
  have hdotR : ((intDot (intSub w u) (intSub v u) : ℤ) : ℝ) =
      (t : ℝ) * ((intDot (intSub v u) (intSub v u) : ℤ) : ℝ) := by
    simp only [intDot, intSub, Int.cast_add, Int.cast_mul, Int.cast_sub]; rw [hw1, hw2]; ring
  have hdd_pos := intDot_self_pos_of_ne huv
  simp only [vertexAvoidsOpenEdge, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  rcases h with (hc | hle0) | hgedd
  · exact hc hcross
  · exact absurd (show ((intDot (intSub w u) (intSub v u) : ℤ) : ℝ) ≤ 0 by exact_mod_cast hle0)
      (by nlinarith)
  · exact absurd (show ((intDot (intSub v u) (intSub v u) : ℤ) : ℝ) ≤
        ((intDot (intSub w u) (intSub v u) : ℤ) : ℝ) by exact_mod_cast hgedd) (by nlinarith)

private lemma line_sep_contradiction {o₁ o₂ : ℤ} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hmul : 0 ≤ o₁ * o₂) (hne : o₁ ≠ 0 ∨ o₂ ≠ 0)
    (hlin : (1 - t) * (o₁ : ℝ) + t * (o₂ : ℝ) = 0) : False := by
  have hmulR : (0 : ℝ) ≤ (o₁ : ℝ) * (o₂ : ℝ) := by exact_mod_cast hmul
  rcases lt_trichotomy o₁ 0 with h1neg | rfl | h1pos
  · have ho1 : (o₁ : ℝ) < 0 := by exact_mod_cast h1neg
    have ho2 : (o₂ : ℝ) ≤ 0 := by nlinarith
    nlinarith
  · exact hne.elim (· rfl) fun h2 ↦
      mul_ne_zero (ne_of_gt ht0) (Int.cast_ne_zero.mpr h2) (by simpa using hlin)
  · have ho1 : (0 : ℝ) < (o₁ : ℝ) := by exact_mod_cast h1pos
    have ho2 : (0 : ℝ) ≤ (o₂ : ℝ) := by nlinarith
    nlinarith

private lemma cross_convex_eq_zero {u₁ v₁ u₂ v₂ : ℤ × ℤ} {s t : ℝ}
    (hre : (u₁.1 : ℝ) + s * ((v₁.1 : ℝ) - (u₁.1 : ℝ)) =
      (u₂.1 : ℝ) + t * ((v₂.1 : ℝ) - (u₂.1 : ℝ)))
    (him : (u₁.2 : ℝ) + s * ((v₁.2 : ℝ) - (u₁.2 : ℝ)) =
      (u₂.2 : ℝ) + t * ((v₂.2 : ℝ) - (u₂.2 : ℝ))) :
    (1 - t) * (intCross (intSub v₁ u₁) (intSub u₂ u₁) : ℝ) +
      t * (intCross (intSub v₁ u₁) (intSub v₂ u₁) : ℝ) = 0 := by
  have hx : (1 - t) * ((u₂.1 : ℝ) - (u₁.1 : ℝ)) + t * ((v₂.1 : ℝ) - (u₁.1 : ℝ)) =
      s * ((v₁.1 : ℝ) - (u₁.1 : ℝ)) := by linarith
  have hy : (1 - t) * ((u₂.2 : ℝ) - (u₁.2 : ℝ)) + t * ((v₂.2 : ℝ) - (u₁.2 : ℝ)) =
      s * ((v₁.2 : ℝ) - (u₁.2 : ℝ)) := by linarith
  have hcalc : (1 - t) * (intCross (intSub v₁ u₁) (intSub u₂ u₁) : ℝ) +
      t * (intCross (intSub v₁ u₁) (intSub v₂ u₁) : ℝ) =
      ((v₁.1 : ℝ) - (u₁.1 : ℝ)) *
        ((1 - t) * ((u₂.2 : ℝ) - (u₁.2 : ℝ)) + t * ((v₂.2 : ℝ) - (u₁.2 : ℝ))) -
      ((v₁.2 : ℝ) - (u₁.2 : ℝ)) *
        ((1 - t) * ((u₂.1 : ℝ) - (u₁.1 : ℝ)) + t * ((v₂.1 : ℝ) - (u₁.1 : ℝ))) := by
    simp only [intCross, intSub, Int.cast_sub, Int.cast_mul]; ring
  rw [hcalc, hx, hy]; ring

/-- Soundness of `Computability.edgesDisjointOpenInteriors`: for `u₁ ≠ v₁`, if the certificate
evaluates to `true`, then the open line segments `(u₁, v₁)` and `(u₂, v₂)` in `ℂ` are disjoint. -/
theorem disjoint_segment_Ioo_of_edgesDisjointOpenInteriors {u₁ v₁ u₂ v₂ : ℤ × ℤ}
    (h1 : u₁ ≠ v₁) (hcert : edgesDisjointOpenInteriors u₁ v₁ u₂ v₂ = true) :
    Disjoint
      (_root_.Path.segment (intPointToComplex u₁) (intPointToComplex v₁) ''
        Set.Ioo (0 : unitInterval) 1)
      (_root_.Path.segment (intPointToComplex u₂) (intPointToComplex v₂) ''
        Set.Ioo (0 : unitInterval) 1) := by
  refine Set.disjoint_left.mpr ?_
  rintro z ⟨s, ⟨hs0, hs1⟩, rfl⟩ ⟨t, ⟨ht0, ht1⟩, hst⟩
  have hs0' : (0 : ℝ) < (s : ℝ) := hs0; have hs1' : (s : ℝ) < 1 := hs1
  have ht0' : (0 : ℝ) < (t : ℝ) := ht0; have ht1' : (t : ℝ) < 1 := ht1
  have hre := congrArg Complex.re hst.symm
  have him := congrArg Complex.im hst.symm
  rw [(segment_intPointToComplex_re_im u₁ v₁ s).1,
    (segment_intPointToComplex_re_im u₂ v₂ t).1] at hre
  rw [(segment_intPointToComplex_re_im u₁ v₁ s).2,
    (segment_intPointToComplex_re_im u₂ v₂ t).2] at him
  simp only [edgesDisjointOpenInteriors, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] at hcert
  rcases hcert with (⟨hmul, hne⟩ | ⟨hmul, hne⟩) | ⟨_, hproj⟩
  · exact line_sep_contradiction ht0' ht1' hmul hne (cross_convex_eq_zero hre him)
  · exact line_sep_contradiction hs0' hs1' hmul hne (cross_convex_eq_zero hre.symm him.symm)
  · let d₁ := intSub v₁ u₁
    have hx1 : (1 - (t : ℝ)) * ((u₂.1 : ℝ) - (u₁.1 : ℝ)) +
        (t : ℝ) * ((v₂.1 : ℝ) - (u₁.1 : ℝ)) = (s : ℝ) * ((v₁.1 : ℝ) - (u₁.1 : ℝ)) := by linarith
    have hy1 : (1 - (t : ℝ)) * ((u₂.2 : ℝ) - (u₁.2 : ℝ)) +
        (t : ℝ) * ((v₂.2 : ℝ) - (u₁.2 : ℝ)) = (s : ℝ) * ((v₁.2 : ℝ) - (u₁.2 : ℝ)) := by linarith
    have hprojEq : (s : ℝ) * ((intDot d₁ d₁ : ℤ) : ℝ) =
        (1 - (t : ℝ)) * ((intDot (intSub u₂ u₁) d₁ : ℤ) : ℝ) +
          (t : ℝ) * ((intDot (intSub v₂ u₁) d₁ : ℤ) : ℝ) := by
      have hcalc : (1 - (t : ℝ)) * ((intDot (intSub u₂ u₁) d₁ : ℤ) : ℝ) +
          (t : ℝ) * ((intDot (intSub v₂ u₁) d₁ : ℤ) : ℝ) =
          ((1 - (t : ℝ)) * ((u₂.1 : ℝ) - (u₁.1 : ℝ)) + (t : ℝ) * ((v₂.1 : ℝ) - (u₁.1 : ℝ))) *
            ((v₁.1 : ℝ) - (u₁.1 : ℝ)) +
          ((1 - (t : ℝ)) * ((u₂.2 : ℝ) - (u₁.2 : ℝ)) + (t : ℝ) * ((v₂.2 : ℝ) - (u₁.2 : ℝ))) *
            ((v₁.2 : ℝ) - (u₁.2 : ℝ)) := by
        simp only [d₁, intDot, intSub, Int.cast_add, Int.cast_mul, Int.cast_sub]; ring
      rw [hcalc, hx1, hy1]
      simp only [d₁, intDot, intSub, Int.cast_add, Int.cast_mul, Int.cast_sub]; ring
    have hdd_pos := intDot_self_pos_of_ne h1
    rcases hproj with hle0 | hgedd
    · have ha : ((intDot (intSub u₂ u₁) d₁ : ℤ) : ℝ) ≤ 0 := by
        exact_mod_cast le_trans (le_max_left _ _) hle0
      have hb : ((intDot (intSub v₂ u₁) d₁ : ℤ) : ℝ) ≤ 0 := by
        exact_mod_cast le_trans (le_max_right _ _) hle0
      nlinarith
    · have ha : ((intDot d₁ d₁ : ℤ) : ℝ) ≤ ((intDot (intSub u₂ u₁) d₁ : ℤ) : ℝ) := by
        exact_mod_cast le_trans hgedd (min_le_left _ _)
      have hb : ((intDot d₁ d₁ : ℤ) : ℝ) ≤ ((intDot (intSub v₂ u₁) d₁ : ℤ) : ℝ) := by
        exact_mod_cast le_trans hgedd (min_le_right _ _)
      nlinarith

/-- Reversing the endpoints of a complex straight-line segment preserves its open interior. -/
theorem segment_image_Ioo_symm (x y : ℂ) :
    _root_.Path.segment y x '' Set.Ioo (0 : unitInterval) 1 =
      _root_.Path.segment x y '' Set.Ioo (0 : unitInterval) 1 := by
  have hsub : ∀ a b : ℂ, _root_.Path.segment b a '' Set.Ioo (0 : unitInterval) 1 ⊆
      _root_.Path.segment a b '' Set.Ioo (0 : unitInterval) 1 := by
    rintro a b _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨unitInterval.symm t, ⟨?_, ?_⟩, ?_⟩
    · change (0 : ℝ) < 1 - (t : ℝ); linarith [show (t : ℝ) < 1 from ht1]
    · change 1 - (t : ℝ) < 1; linarith [show (0 : ℝ) < (t : ℝ) from ht0]
    · rw [← _root_.Path.segment_symm, Path.symm_apply, Function.comp_apply,
        unitInterval.symm_symm]
  exact Set.Subset.antisymm (hsub x y) (hsub y x)

end IntGeometry

/-! ### Section 2: Shared 69-Vertex Coordinate Array and Open-Box Containment -/

section TileCoords

/-- Clockwise $90^\circ$ rotation `(x, y) ↦ (y, 80 - x)` around the tile center `(40, 40)`. -/
def rotCW (p : ℤ × ℤ) : ℤ × ℤ := (p.2, 80 - p.1)

/-- Definitional expansion of `Computability.rotCW`. -/
theorem rotCW_def (p : ℤ × ℤ) : rotCW p = (p.2, 80 - p.1) := rfl

@[simp, grind =] theorem rotCW_fst (p : ℤ × ℤ) : (rotCW p).1 = p.2 := rfl

@[simp, grind =] theorem rotCW_snd (p : ℤ × ℤ) : (rotCW p).2 = 80 - p.1 := rfl

/-- `k`-fold clockwise $90^\circ$ rotation around `(40, 40)`. -/
def rotCWIter (k : ℕ) (p : ℤ × ℤ) : ℤ × ℤ := rotCW^[k] p

/-- Definitional expansion of `Computability.rotCWIter`. -/
theorem rotCWIter_def (k : ℕ) (p : ℤ × ℤ) : rotCWIter k p = rotCW^[k] p := rfl

/-- Boundary port vertex associated with clockwise sector `k : Fin 4` (`0 ↦ top (1)`,
`1 ↦ right (3)`, `2 ↦ bottom (0)`, `3 ↦ left (2)`). -/
def sectorPort : Fin 4 → Fin 69
  | 0 => 1 | 1 => 3 | 2 => 0 | 3 => 2

/-- Definitional expansion of `Computability.sectorPort`. -/
theorem sectorPort_def (k : Fin 4) :
    sectorPort k = match k with | 0 => 1 | 1 => 3 | 2 => 0 | 3 => 2 := rfl

@[simp, grind =] theorem sectorPort_zero : sectorPort 0 = 1 := rfl

@[simp, grind =] theorem sectorPort_one : sectorPort 1 = 3 := rfl

@[simp, grind =] theorem sectorPort_two : sectorPort 2 = 0 := rfl

@[simp, grind =] theorem sectorPort_three : sectorPort 3 = 2 := rfl

/-- Base coordinates of the $8$ inner-splitter vertices in sector `0` (top sector). -/
def sIn0 : Fin 8 → ℤ × ℤ :=
  ![(36, 51), (39, 53), (39, 50), (40, 51), (41, 50), (41, 53), (44, 51), (40, 56)]

/-- Definitional expansion of `Computability.sIn0`. -/
theorem sIn0_def :
    sIn0 = ![(36, 51), (39, 53), (39, 50), (40, 51), (41, 50), (41, 53), (44, 51), (40, 56)] :=
  rfl

/-- Base coordinate of the corner vertex in sector `0`. -/
def corner0 : ℤ × ℤ := (25, 61)

/-- Definitional expansion of `Computability.corner0`. -/
theorem corner0_def : corner0 = (25, 61) := rfl

/-- Base coordinates of the $7$ interior port-splitter vertices in sector `0` (top sector). -/
def sPort0 : Fin 7 → ℤ × ℤ :=
  ![(36, 70), (39, 73), (39, 69), (40, 71), (41, 69), (41, 73), (44, 70)]

/-- Definitional expansion of `Computability.sPort0`. -/
theorem sPort0_def :
    sPort0 = ![(36, 70), (39, 73), (39, 69), (40, 71), (41, 69), (41, 73), (44, 70)] := rfl

/-- Vertex index in `Fin 69` of the `j`-th vertex of the `k`-th port splitter, sending `j = 7` to
`sectorPort k` and `j < 7` to `41 + 7 * k + j`. -/
def sPortVert (k : Fin 4) (j : Fin 8) : Fin 69 :=
  if h : j.val < 7 then ⟨41 + 7 * k.val + j.val, by omega⟩ else sectorPort k

/-- Definitional expansion of `Computability.sPortVert`. -/
theorem sPortVert_def (k : Fin 4) (j : Fin 8) :
    sPortVert k j = if h : j.val < 7 then ⟨41 + 7 * k.val + j.val, by omega⟩ else sectorPort k :=
      rfl

/-- Vertex index in `Fin 69` of the `j`-th vertex of the `k`-th inner splitter (`5 + 8 * k + j`). -/
def sInVert (k : Fin 4) (j : Fin 8) : Fin 69 := ⟨5 + 8 * k.val + j.val, by omega⟩

/-- Definitional expansion of `Computability.sInVert`. -/
theorem sInVert_def (k : Fin 4) (j : Fin 8) : sInVert k j = ⟨5 + 8 * k.val + j.val, by omega⟩ := rfl

/-- Vertex index in `Fin 69` of the `k`-th corner vertex (`37 + k`). -/
def cornerVert (k : Fin 4) : Fin 69 := ⟨37 + k.val, by omega⟩

/-- Definitional expansion of `Computability.cornerVert`. -/
theorem cornerVert_def (k : Fin 4) : cornerVert k = ⟨37 + k.val, by omega⟩ := rfl

/-- Shared integer-grid coordinate placement `Fin 69 → ℤ × ℤ` inside `[0, 80] × [0, 80]` for all
four tile templates: boundary ports `0..3`, center `4`, rotated inner splitters `5..36`, rotated
corners `37..40`, and rotated interior port splitters `41..68`. -/
def tileCoords (i : Fin 69) : ℤ × ℤ :=
  if i.val = 0 then (40, 0)
  else if i.val = 1 then (40, 80)
  else if i.val = 2 then (0, 40)
  else if i.val = 3 then (80, 40)
  else if i.val = 4 then (40, 40)
  else if h1 : i.val < 37 then
    let m := i.val - 5; rotCWIter (m / 8) (sIn0 ⟨m % 8, by omega⟩)
  else if h2 : i.val < 41 then rotCWIter (i.val - 37) corner0
  else
    let m := i.val - 41; rotCWIter (m / 7) (sPort0 ⟨m % 7, by omega⟩)

/-- Definitional expansion of `Computability.tileCoords`. -/
theorem tileCoords_def (i : Fin 69) :
    tileCoords i =
      if i.val = 0 then (40, 0)
      else if i.val = 1 then (40, 80)
      else if i.val = 2 then (0, 40)
      else if i.val = 3 then (80, 40)
      else if i.val = 4 then (40, 40)
      else if h1 : i.val < 37 then
        let m := i.val - 5; rotCWIter (m / 8) (sIn0 ⟨m % 8, by omega⟩)
      else if h2 : i.val < 41 then rotCWIter (i.val - 37) corner0
      else
        let m := i.val - 41; rotCWIter (m / 7) (sPort0 ⟨m % 7, by omega⟩) := rfl

@[simp, grind =] theorem tileCoords_zero : tileCoords 0 = (40, 0) := rfl

@[simp, grind =] theorem tileCoords_one : tileCoords 1 = (40, 80) := rfl

@[simp, grind =] theorem tileCoords_two : tileCoords 2 = (0, 40) := rfl

@[simp, grind =] theorem tileCoords_three : tileCoords 3 = (80, 40) := rfl

@[simp, grind =] theorem tileCoords_four : tileCoords 4 = (40, 40) := rfl

/-- Coordinates of the four boundary ports `0` (bottom), `1` (top), `2` (left), and `3` (right). -/
theorem tileCoords_ports :
    tileCoords 0 = (40, 0) ∧ tileCoords 1 = (40, 80) ∧
      tileCoords 2 = (0, 40) ∧ tileCoords 3 = (80, 40) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Every non-port vertex `i ≥ 4` lies strictly inside the open square `(0, 80) × (0, 80)`. -/
theorem tileCoords_interior_bounds (i : Fin 69) (hi : 4 ≤ i.val) :
    0 < (tileCoords i).1 ∧ (tileCoords i).1 < 80 ∧
      0 < (tileCoords i).2 ∧ (tileCoords i).2 < 80 := by
  revert i; decide

private def listNodupBool {α : Type*} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.any (· == x)) && listNodupBool xs

private lemma nodup_of_listNodupBool {α : Type*} [DecidableEq α] :
    ∀ {l : List α}, listNodupBool l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [listNodupBool, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
      beq_iff_eq] at h
    exact List.nodup_cons.mpr ⟨fun hx ↦ h.1 x hx rfl, nodup_of_listNodupBool h.2⟩

/-- All $69$ vertices in `Computability.tileCoords` have pairwise distinct integer coordinates. -/
theorem tileCoords_injective : Function.Injective tileCoords := by
  have hnodup : listNodupBool ((List.finRange 69).map tileCoords) = true := by decide
  have hinj := (List.nodup_map_iff_inj_on (List.nodup_finRange 69)).mp
    (nodup_of_listNodupBool hnodup)
  exact fun u v heq ↦ hinj u (List.mem_finRange u) v (List.mem_finRange v) heq

private lemma tileCoords_box_and_boundary :
    ∀ i : Fin 69,
      0 ≤ (tileCoords i).1 ∧ (tileCoords i).1 ≤ 80 ∧
      0 ≤ (tileCoords i).2 ∧ (tileCoords i).2 ≤ 80 ∧
      ((tileCoords i).1 = 0 → i = 2) ∧ ((tileCoords i).1 = 80 → i = 3) ∧
      ((tileCoords i).2 = 0 → i = 0) ∧ ((tileCoords i).2 = 80 → i = 1) := by decide

private lemma shifted_coord_in_open_interval (d a b : ℤ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 80) (hb0 : 0 ≤ b) (hb1 : b ≤ 80)
    (hnot0 : ¬ (a = 0 ∧ b = 0)) (hnot80 : ¬ (a = 80 ∧ b = 80)) :
    (d : ℝ) < (d : ℝ) + (a : ℝ) + t * ((d : ℝ) + (b : ℝ) - ((d : ℝ) + (a : ℝ))) ∧
      (d : ℝ) + (a : ℝ) + t * ((d : ℝ) + (b : ℝ) - ((d : ℝ) + (a : ℝ))) < (d : ℝ) + 80 := by
  have ha0R : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha0
  have ha1R : (a : ℝ) ≤ 80 := by exact_mod_cast ha1
  have hb0R : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb0
  have hb1R : (b : ℝ) ≤ 80 := by exact_mod_cast hb1
  have hpos : 1 ≤ a ∨ 1 ≤ b := by omega
  have hlt : a ≤ 79 ∨ b ≤ 79 := by omega
  constructor
  · rcases hpos with h1 | h1
    · have h1R : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast h1
      nlinarith
    · have h1R : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast h1
      nlinarith
  · rcases hlt with h1 | h1
    · have h1R : (a : ℝ) ≤ 79 := by exact_mod_cast h1
      nlinarith
    · have h1R : (b : ℝ) ≤ 79 := by exact_mod_cast h1
      nlinarith

/-- For any distinct `a ≠ b` in `Fin 69` and any integer shift `(dx, dy)`, every point `z` in the
open segment between shifted `tileCoords a` and shifted `tileCoords b` lies strictly inside the
open box `(dx, dx + 80) × (dy, dy + 80)`. -/
theorem segment_intShift_tileCoords_mem_openBox {dx dy : ℤ} {a b : Fin 69} (hab : a ≠ b) {z : ℂ}
    (hz : z ∈
      _root_.Path.segment (intPointToComplex (intShift dx dy (tileCoords a)))
        (intPointToComplex (intShift dx dy (tileCoords b))) '' Set.Ioo (0 : unitInterval) 1) :
    (dx : ℝ) < z.re ∧ z.re < (dx : ℝ) + 80 ∧ (dy : ℝ) < z.im ∧ z.im < (dy : ℝ) + 80 := by
  rcases hz with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have ha := tileCoords_box_and_boundary a; have hb := tileCoords_box_and_boundary b
  obtain ⟨hre, him⟩ := segment_intPointToComplex_re_im
    (intShift dx dy (tileCoords a)) (intShift dx dy (tileCoords b)) t
  simp only [intShift_fst, intShift_snd, Int.cast_add] at hre him
  obtain ⟨hx_lo, hx_hi⟩ := shifted_coord_in_open_interval dx (tileCoords a).1 (tileCoords b).1
    ht0 ht1 ha.1 ha.2.1 hb.1 hb.2.1
    (fun ⟨h1, h2⟩ ↦ hab ((ha.2.2.2.2.1 h1).trans (hb.2.2.2.2.1 h2).symm))
    (fun ⟨h1, h2⟩ ↦ hab ((ha.2.2.2.2.2.1 h1).trans (hb.2.2.2.2.2.1 h2).symm))
  obtain ⟨hy_lo, hy_hi⟩ := shifted_coord_in_open_interval dy (tileCoords a).2 (tileCoords b).2
    ht0 ht1 ha.2.2.1 ha.2.2.2.1 hb.2.2.1 hb.2.2.2.1
    (fun ⟨h1, h2⟩ ↦ hab ((ha.2.2.2.2.2.2.1 h1).trans (hb.2.2.2.2.2.2.1 h2).symm))
    (fun ⟨h1, h2⟩ ↦ hab ((ha.2.2.2.2.2.2.2 h1).trans (hb.2.2.2.2.2.2.2 h2).symm))
  rw [hre, him]
  exact ⟨hx_lo, hx_hi, hy_lo, hy_hi⟩

end TileCoords

/-! ### Section 3: Splitter, Diamond, and the 4 Tile Templates -/

section TileGraphs

/-- Computable loopless symmetric Boolean adjacency test on `Fin n` induced by a list of edges. -/
def adjBoolOfEdgeList {n : ℕ} (edges : List (Fin n × Fin n)) (u v : Fin n) : Bool :=
  u.val != v.val &&
    edges.any fun e ↦ (e.1.val == u.val && e.2.val == v.val) ||
      (e.1.val == v.val && e.2.val == u.val)

/-- Definitional expansion of `Computability.adjBoolOfEdgeList`. -/
theorem adjBoolOfEdgeList_def {n : ℕ} (edges : List (Fin n × Fin n)) (u v : Fin n) :
    adjBoolOfEdgeList edges u v =
      (u.val != v.val &&
        edges.any fun e ↦ (e.1.val == u.val && e.2.val == v.val) ||
          (e.1.val == v.val && e.2.val == u.val)) := rfl

@[simp, grind =]
theorem adjBoolOfEdgeList_eq_true_iff {n : ℕ} {edges : List (Fin n × Fin n)} {u v : Fin n} :
    adjBoolOfEdgeList edges u v = true ↔ u ≠ v ∧ ((u, v) ∈ edges ∨ (v, u) ∈ edges) := by
  simp only [adjBoolOfEdgeList, Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true,
    Bool.or_eq_true, beq_iff_eq, Fin.val_inj]
  constructor
  · rintro ⟨hne, ⟨⟨a, b⟩, hab, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩
    · exact ⟨hne, Or.inl hab⟩
    · exact ⟨hne, Or.inr hab⟩
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, ⟨(u, v), h, Or.inl ⟨rfl, rfl⟩⟩⟩
    · exact ⟨hne, ⟨(v, u), h, Or.inr ⟨rfl, rfl⟩⟩⟩

/-- Build a decidable `SimpleGraph (Fin n)` from an explicit list of oriented edge pairs. -/
def graphOfEdgeList {n : ℕ} (edges : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj u v := adjBoolOfEdgeList edges u v = true
  symm := ⟨fun _ _ h ↦ by
    rw [adjBoolOfEdgeList_eq_true_iff] at h ⊢; exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ (adjBoolOfEdgeList_eq_true_iff.mp h).1 rfl⟩

/-- Definitional expansion of `Computability.graphOfEdgeList`. -/
theorem graphOfEdgeList_def {n : ℕ} (edges : List (Fin n × Fin n)) :
    graphOfEdgeList edges =
      SimpleGraph.mk (fun u v : Fin n ↦ adjBoolOfEdgeList edges u v = true)
        ⟨fun _ _ h ↦ by
          rw [adjBoolOfEdgeList_eq_true_iff] at h ⊢; exact ⟨h.1.symm, h.2.symm⟩⟩
        ⟨fun _ h ↦ (adjBoolOfEdgeList_eq_true_iff.mp h).1 rfl⟩ := rfl

@[simp, grind =]
theorem graphOfEdgeList_adj {n : ℕ} {edges : List (Fin n × Fin n)} {u v : Fin n} :
    (graphOfEdgeList edges).Adj u v ↔ u ≠ v ∧ ((u, v) ∈ edges ∨ (v, u) ∈ edges) :=
  adjBoolOfEdgeList_eq_true_iff

/-- Computable `DecidableRel` instance for `Computability.graphOfEdgeList`. -/
instance instDecidableRelGraphOfEdgeList {n : ℕ} (edges : List (Fin n × Fin n)) :
    DecidableRel (graphOfEdgeList edges).Adj :=
  fun u v ↦ decEq (adjBoolOfEdgeList edges u v) true

/-- Local $13$-edge list of the $8$-vertex $3$-way color-cloning splitter gadget on `Fin 8`. -/
def splitterLocalEdges : List (Fin 8 × Fin 8) :=
  [(0, 1), (0, 2), (1, 2), (3, 1), (3, 2), (4, 2), (4, 3), (5, 3), (5, 4), (6, 4), (6, 5),
    (7, 1), (7, 5)]

/-- Definitional expansion of `Computability.splitterLocalEdges`. -/
theorem splitterLocalEdges_def :
    splitterLocalEdges =
      [(0, 1), (0, 2), (1, 2), (3, 1), (3, 2), (4, 2), (4, 3), (5, 3), (5, 4), (6, 4), (6, 5),
        (7, 1), (7, 5)] := rfl

/-- The $8$-vertex $3$-way splitter graph on `Fin 8`. -/
def splitterGraph : SimpleGraph (Fin 8) := graphOfEdgeList splitterLocalEdges

/-- Definitional expansion of `Computability.splitterGraph`. -/
theorem splitterGraph_def : splitterGraph = graphOfEdgeList splitterLocalEdges := rfl

/-- Computable `DecidableRel` instance for `Computability.splitterGraph`. -/
instance instDecidableRelSplitterGraph : DecidableRel splitterGraph.Adj :=
  instDecidableRelGraphOfEdgeList splitterLocalEdges

@[simp, grind =]
theorem splitterGraph_adj {u v : Fin 8} :
    splitterGraph.Adj u v ↔ u ≠ v ∧ ((u, v) ∈ splitterLocalEdges ∨ (v, u) ∈ splitterLocalEdges) :=
  graphOfEdgeList_adj

private lemma fin3_eq_of_ne_of_ne {x y u v : Fin 3} (huv : u ≠ v)
    (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v) : x = y := by
  simp only [Fin.ext_iff] at *; omega

/-- In any proper `Fin 3`-coloring of `Computability.splitterGraph`, output vertices `6` and `7`
must receive the same color as input vertex `0`. -/
theorem splitterGraph_coloring_clones_eq (c : splitterGraph.Coloring (Fin 3)) :
    c 6 = c 0 ∧ c 7 = c 0 := by
  have he : ∀ u v : Fin 8, (u, v) ∈ splitterLocalEdges → c u ≠ c v := fun u v hm ↦
    c.valid (splitterGraph_adj.mpr ⟨by revert u v hm; decide, Or.inl hm⟩)
  have h12 : c 1 ≠ c 2 := he 1 2 (by decide)
  have h30 : c 3 = c 0 := fin3_eq_of_ne_of_ne h12
    (he 3 1 (by decide)) (he 3 2 (by decide)) (he 0 1 (by decide)) (he 0 2 (by decide))
  have h23 : c 2 ≠ c 3 := (he 3 2 (by decide)).symm
  have h41 : c 4 = c 1 := fin3_eq_of_ne_of_ne h23
    (he 4 2 (by decide)) (he 4 3 (by decide)) h12 (he 3 1 (by decide)).symm
  have h34 : c 3 ≠ c 4 := (he 4 3 (by decide)).symm
  have h52 : c 5 = c 2 := fin3_eq_of_ne_of_ne h34
    (he 5 3 (by decide)) (he 5 4 (by decide)) h23 (he 4 2 (by decide)).symm
  have h45 : c 4 ≠ c 5 := (he 5 4 (by decide)).symm
  have h63 : c 6 = c 3 := fin3_eq_of_ne_of_ne h45
    (he 6 4 (by decide)) (he 6 5 (by decide)) h34 (he 5 3 (by decide)).symm
  have h70 : c 7 = c 0 := fin3_eq_of_ne_of_ne h12
    (he 7 1 (by decide)) (h52 ▸ he 7 5 (by decide)) (he 0 1 (by decide)) (he 0 2 (by decide))
  exact ⟨h63.trans h30, h70⟩

/-- Canonical `Fin 3`-coloring vector `![a, a + 1, a + 2, a, a + 1, a + 2, a, a]` of the
$8$-vertex splitter for any input color `a : Fin 3`. -/
def splitterColoringVec (a : Fin 3) : Fin 8 → Fin 3 :=
  ![a, a + 1, a + 2, a, a + 1, a + 2, a, a]

/-- Definitional expansion of `Computability.splitterColoringVec`. -/
theorem splitterColoringVec_def (a : Fin 3) :
    splitterColoringVec a = ![a, a + 1, a + 2, a, a + 1, a + 2, a, a] := rfl

private lemma splitterColoringVec_ne_of_mem (a : Fin 3) {u v : Fin 8}
    (h : (u, v) ∈ splitterLocalEdges) : splitterColoringVec a u ≠ splitterColoringVec a v := by
  revert a u v; decide

/-- Bundled proper `Fin 3`-coloring of `Computability.splitterGraph` sending `0, 6, 7 ↦ a`. -/
def splitterColoring (a : Fin 3) : splitterGraph.Coloring (Fin 3) :=
  SimpleGraph.Coloring.mk (splitterColoringVec a) fun {u v} huv ↦ by
    rcases (splitterGraph_adj.mp huv).2 with hm | hm
    · exact splitterColoringVec_ne_of_mem a hm
    · exact (splitterColoringVec_ne_of_mem a hm).symm

/-- Definitional expansion of `Computability.splitterColoring`. -/
theorem splitterColoring_def (a : Fin 3) :
    (splitterColoring a : Fin 8 → Fin 3) = splitterColoringVec a := rfl

/-- Five-edge diamond equality gadget between `a` and `b` with internal edge `(u, v)`. -/
def diamondEdges (a u v b : Fin 69) : List (Fin 69 × Fin 69) :=
  [(u, v), (a, u), (a, v), (b, u), (b, v)]

/-- Definitional expansion of `Computability.diamondEdges`. -/
theorem diamondEdges_def (a u v b : Fin 69) :
    diamondEdges a u v b = [(u, v), (a, u), (a, v), (b, u), (b, v)] := rfl

/-- Any `Fin 3`-coloring respecting all five edges of `diamondEdges a u v b` forces `c a = c b`. -/
theorem diamondEdges_coloring_eq {G : SimpleGraph (Fin 69)} (c : G.Coloring (Fin 3))
    (a u v b : Fin 69) (hadj : ∀ e ∈ diamondEdges a u v b, G.Adj e.1 e.2) : c a = c b :=
  fin3_eq_of_ne_of_ne
    (c.valid (hadj (u, v) (by simp [diamondEdges])))
    (c.valid (hadj (a, u) (by simp [diamondEdges])))
    (c.valid (hadj (a, v) (by simp [diamondEdges])))
    (c.valid (hadj (b, u) (by simp [diamondEdges])))
    (c.valid (hadj (b, v) (by simp [diamondEdges])))

/-- Oriented edge list of the `k`-th port splitter in `Fin 69`. -/
def portSplitterEdges (k : Fin 4) : List (Fin 69 × Fin 69) :=
  splitterLocalEdges.map fun (u, v) ↦ (sPortVert k u, sPortVert k v)

/-- Definitional expansion of `Computability.portSplitterEdges`. -/
theorem portSplitterEdges_def (k : Fin 4) :
    portSplitterEdges k = splitterLocalEdges.map fun (u, v) ↦ (sPortVert k u, sPortVert k v) := rfl

/-- Oriented edge lists for the four $69$-vertex tile templates:
`0` (`vertWire`), `1` (`splitRight`), `2` (`crossover`), and `3` (`edgeCheck`). -/
def tileEdges : Fin 4 → List (Fin 69 × Fin 69)
  | 0 => portSplitterEdges 0 ++ portSplitterEdges 2 ++ diamondEdges 47 4 5 55
  | 1 => portSplitterEdges 0 ++ portSplitterEdges 2 ++ diamondEdges 41 4 11 61 ++
      portSplitterEdges 1 ++ diamondEdges 47 13 15 48
  | 2 => (List.finRange 4).flatMap fun k ↦
      (splitterLocalEdges.map fun (u, v) ↦ (sInVert k u, sInVert k v)) ++
        portSplitterEdges k ++
        [(4, sInVert k 0), (sInVert k 6, sInVert (k + 1) 0),
          (sInVert k 7, cornerVert k), (sInVert k 7, sPortVert k 0),
          (sPortVert k 0, cornerVert k), (sPortVert k 6, cornerVert (k + 1))]
  | 3 => portSplitterEdges 0 ++ portSplitterEdges 2 ++ diamondEdges 47 4 5 55 ++
      portSplitterEdges 3 ++ [(62, 61)]

/-- Definitional expansion of `Computability.tileEdges`. -/
theorem tileEdges_def (tk : Fin 4) :
    tileEdges tk =
      match tk with
      | 0 => portSplitterEdges 0 ++ portSplitterEdges 2 ++ diamondEdges 47 4 5 55
      | 1 => portSplitterEdges 0 ++ portSplitterEdges 2 ++ diamondEdges 41 4 11 61 ++
          portSplitterEdges 1 ++ diamondEdges 47 13 15 48
      | 2 => (List.finRange 4).flatMap fun k ↦
          (splitterLocalEdges.map fun (u, v) ↦ (sInVert k u, sInVert k v)) ++
            portSplitterEdges k ++
            [(4, sInVert k 0), (sInVert k 6, sInVert (k + 1) 0),
              (sInVert k 7, cornerVert k), (sInVert k 7, sPortVert k 0),
              (sPortVert k 0, cornerVert k), (sPortVert k 6, cornerVert (k + 1))]
      | 3 => portSplitterEdges 0 ++ portSplitterEdges 2 ++ diamondEdges 47 4 5 55 ++
          portSplitterEdges 3 ++ [(62, 61)] := rfl

/-- Computable symmetric loopless Boolean adjacency for tile template `tk : Fin 4`. -/
def tileAdjBool (tk : Fin 4) (u v : Fin 69) : Bool := adjBoolOfEdgeList (tileEdges tk) u v

/-- Definitional expansion of `Computability.tileAdjBool`. -/
theorem tileAdjBool_def (tk : Fin 4) (u v : Fin 69) :
    tileAdjBool tk u v = adjBoolOfEdgeList (tileEdges tk) u v := rfl

@[simp, grind =]
theorem tileAdjBool_eq_true_iff {tk : Fin 4} {u v : Fin 69} :
    tileAdjBool tk u v = true ↔ u ≠ v ∧ ((u, v) ∈ tileEdges tk ∨ (v, u) ∈ tileEdges tk) :=
  adjBoolOfEdgeList_eq_true_iff

/-- The `tk`-th $69$-vertex planar degree-$\le 4$ tile template as a `SimpleGraph (Fin 69)`. -/
def tileTemplate (tk : Fin 4) : SimpleGraph (Fin 69) := graphOfEdgeList (tileEdges tk)

/-- Definitional expansion of `Computability.tileTemplate`. -/
theorem tileTemplate_def (tk : Fin 4) : tileTemplate tk = graphOfEdgeList (tileEdges tk) := rfl

/-- Computable `DecidableRel` instance for `(tileTemplate tk).Adj`. -/
instance instDecidableRelTileTemplate (tk : Fin 4) : DecidableRel (tileTemplate tk).Adj :=
  instDecidableRelGraphOfEdgeList (tileEdges tk)

@[simp, grind =]
theorem tileTemplate_adj {tk : Fin 4} {u v : Fin 69} :
    (tileTemplate tk).Adj u v ↔ u ≠ v ∧ ((u, v) ∈ tileEdges tk ∨ (v, u) ∈ tileEdges tk) :=
  graphOfEdgeList_adj

end TileGraphs

/-! ### Section 4: Degree Bounds and Local Straight-Line Planarity -/

section DegreeAndPlanarity

private def crossoverSectorChunks (k : Fin 4) : List (List (Fin 69 × Fin 69)) :=
  [splitterLocalEdges.map fun (u, v) ↦ (sInVert k u, sInVert k v),
    portSplitterEdges k,
    [(4, sInVert k 0), (sInVert k 6, sInVert (k + 1) 0),
      (sInVert k 7, cornerVert k), (sInVert k 7, sPortVert k 0),
      (sPortVert k 0, cornerVert k), (sPortVert k 6, cornerVert (k + 1))]]

private def tileChunks : Fin 4 → List (List (Fin 69 × Fin 69))
  | 0 => [portSplitterEdges 0, portSplitterEdges 2, diamondEdges 47 4 5 55]
  | 1 => [portSplitterEdges 0, portSplitterEdges 2, diamondEdges 41 4 11 61,
      portSplitterEdges 1, diamondEdges 47 13 15 48]
  | 2 => (List.finRange 4).flatMap crossoverSectorChunks
  | 3 => [portSplitterEdges 0, portSplitterEdges 2, diamondEdges 47 4 5 55,
      portSplitterEdges 3, [(62, 61)]]

private lemma mem_tileChunks_of_mem_tileEdges {tk : Fin 4} {e : Fin 69 × Fin 69}
    (he : e ∈ tileEdges tk) : ∃ ch ∈ tileChunks tk, e ∈ ch := by
  fin_cases tk
  · simp only [tileEdges, tileChunks, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at he ⊢
    rcases he with (h | h) | h
    · exact ⟨_, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr (Or.inl rfl), h⟩
    · exact ⟨_, Or.inr (Or.inr rfl), h⟩
  · simp only [tileEdges, tileChunks, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at he ⊢
    rcases he with (((h | h) | h) | h) | h
    · exact ⟨_, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr (Or.inl rfl), h⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), h⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), h⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr rfl))), h⟩
  · simp only [tileEdges, tileChunks, crossoverSectorChunks, List.mem_flatMap, List.mem_finRange,
      true_and, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he ⊢
    rcases he with ⟨k, (h | h) | h⟩
    · exact ⟨_, ⟨k, Or.inl rfl⟩, h⟩
    · exact ⟨_, ⟨k, Or.inr (Or.inl rfl)⟩, h⟩
    · exact ⟨_, ⟨k, Or.inr (Or.inr rfl)⟩, by simpa using h⟩
  · simp only [tileEdges, tileChunks, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at he ⊢
    rcases he with (((h | h) | h) | h) | rfl
    · exact ⟨_, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr (Or.inl rfl), h⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), h⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), h⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr rfl))), List.mem_singleton.mpr rfl⟩

/-- No two boundary ports (`< 4`) are directly adjacent in any tile template. -/
theorem tileTemplate_not_adj_ports (tk : Fin 4) {u v : Fin 69} (hu : u.val < 4) (hv : v.val < 4) :
    ¬ (tileTemplate tk).Adj u v := by
  have hno : ∀ k : Fin 4,
      ((tileChunks k).all fun ch ↦
        ch.all fun e ↦ !(decide (e.1.val < 4) && decide (e.2.val < 4))) = true := by decide
  have hnot_mem : ∀ {a b : Fin 69}, a.val < 4 → b.val < 4 → (a, b) ∉ tileEdges tk :=
    fun {a b} ha hb hm ↦ by
      obtain ⟨ch, hch, he⟩ := mem_tileChunks_of_mem_tileEdges hm
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp (hno tk) ch hch) (a, b) he
      simp [ha, hb] at h1
  intro hadj
  exact (tileTemplate_adj.mp hadj).2.elim (hnot_mem hu hv) (hnot_mem hv hu)

private def incNeighbors (edges : List (Fin 69 × Fin 69)) (v : Fin 69) : List (Fin 69) :=
  edges.filterMap fun e ↦
    if e.1 == v then some e.2 else if e.2 == v then some e.1 else none

private lemma degree_le_length_incNeighbors (tk : Fin 4) (v : Fin 69) :
    (tileTemplate tk).degree v ≤ (incNeighbors (tileEdges tk) v).length := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine le_trans (Finset.card_le_card ?_) (List.toFinset_card_le _)
  intro w hw
  rw [SimpleGraph.mem_neighborFinset, tileTemplate_adj] at hw
  rw [List.mem_toFinset, incNeighbors, List.mem_filterMap]
  rcases hw.2 with hm | hm
  · exact ⟨(v, w), hm, by simp⟩
  · exact ⟨(w, v), hm, by simp [beq_false_of_ne hw.1.symm]⟩

/-- Every boundary port `p < 4` has degree at most $2$ in `tileTemplate tk`. -/
theorem tileTemplate_degree_port_le_two (tk : Fin 4) {p : Fin 69} (hp : p.val < 4) :
    (tileTemplate tk).degree p ≤ 2 := by
  have hdeg : ∀ k : Fin 4,
      (([0, 1, 2, 3] : List (Fin 69)).all fun v ↦
        decide ((incNeighbors (tileEdges k) v).length ≤ 2)) = true := by decide
  have hmem : p ∈ ([0, 1, 2, 3] : List (Fin 69)) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff]
    change p.val = 0 ∨ p.val = 1 ∨ p.val = 2 ∨ p.val = 3; omega
  exact le_trans (degree_le_length_incNeighbors tk p)
    (of_decide_eq_true (List.all_eq_true.mp (hdeg tk) p hmem))

/-- Every interior vertex `i ≥ 4` has degree at most $4$ in `tileTemplate tk`. -/
theorem tileTemplate_degree_interior_le_four (tk : Fin 4) {i : Fin 69} (hi : 4 ≤ i.val) :
    (tileTemplate tk).degree i ≤ 4 := by
  have hdeg : ∀ k : Fin 4,
      ((List.finRange 69).all fun v ↦
        !(decide (4 ≤ v.val)) || decide ((incNeighbors (tileEdges k) v).length ≤ 4)) = true := by
    decide
  have hv := List.all_eq_true.mp (hdeg tk) i (List.mem_finRange i)
  simp only [hi, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hv
  exact le_trans (degree_le_length_incNeighbors tk i) hv

private def canonEdge (e : Fin 69 × Fin 69) : ℕ × ℕ :=
  if e.1.val ≤ e.2.val then (e.1.val, e.2.val) else (e.2.val, e.1.val)

private lemma sym2_eq_iff_canonEdge_eq (e₁ e₂ : Fin 69 × Fin 69) :
    s(e₁.1, e₁.2) = s(e₂.1, e₂.2) ↔ canonEdge e₁ = canonEdge e₂ := by
  rcases e₁ with ⟨a, b⟩; rcases e₂ with ⟨c, d⟩
  simp only [Sym2.eq_iff, canonEdge, Fin.ext_iff]
  split_ifs <;> simp only [Prod.mk.injEq] <;> omega

private def chunksAvoidBool (chunks : List (List (Fin 69 × Fin 69))) : Bool :=
  let pts := (List.finRange 69).map tileCoords
  chunks.all fun ch ↦
    let segs := ch.map fun e ↦ (tileCoords e.1, tileCoords e.2)
    segs.all fun s ↦ pts.all fun w ↦ vertexAvoidsOpenEdge s.1 s.2 w

private def canonLt (c₁ c₂ : ℕ × ℕ) : Bool :=
  decide (c₁.1 < c₂.1) || (c₁.1 == c₂.1 && decide (c₁.2 < c₂.2))

private lemma canonLt_or_symm {c₁ c₂ : ℕ × ℕ} (hne : c₁ ≠ c₂) :
    canonLt c₁ c₂ = true ∨ canonLt c₂ c₁ = true := by
  rcases c₁ with ⟨a₁, b₁⟩; rcases c₂ with ⟨a₂, b₂⟩
  simp only [canonLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  have hne' : a₁ ≠ a₂ ∨ b₁ ≠ b₂ := by
    by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
  omega

private def chunkPairDisjointBool (ch₁ ch₂ : List (Fin 69 × Fin 69)) : Bool :=
  let sc₁ := ch₁.map fun e ↦ (canonEdge e, tileCoords e.1, tileCoords e.2)
  let sc₂ := ch₂.map fun e ↦ (canonEdge e, tileCoords e.1, tileCoords e.2)
  sc₁.all fun s₁ ↦ sc₂.all fun s₂ ↦
    !(canonLt s₁.1 s₂.1) || edgesDisjointOpenInteriors s₁.2.1 s₁.2.2 s₂.2.1 s₂.2.2

private def chunksDisjointFromBool (src allChunks : List (List (Fin 69 × Fin 69))) : Bool :=
  src.all fun ch₁ ↦ allChunks.all fun ch₂ ↦ chunkPairDisjointBool ch₁ ch₂

private lemma tileChunks_vertexAvoids :
    ∀ tk : Fin 4, chunksAvoidBool (tileChunks tk) = true := by decide

private lemma tileChunks_disjoint_0 :
    chunksDisjointFromBool (tileChunks 0) (tileChunks 0) = true := by decide

private lemma tileChunks_disjoint_1 :
    chunksDisjointFromBool (tileChunks 1) (tileChunks 1) = true := by decide

private lemma tileChunks_disjoint_3 :
    chunksDisjointFromBool (tileChunks 3) (tileChunks 3) = true := by decide

private lemma tileChunks_disjoint_2_s0 :
    chunksDisjointFromBool (crossoverSectorChunks 0) (tileChunks 2) = true := by decide

private lemma tileChunks_disjoint_2_s1 :
    chunksDisjointFromBool (crossoverSectorChunks 1) (tileChunks 2) = true := by decide

private lemma tileChunks_disjoint_2_s2 :
    chunksDisjointFromBool (crossoverSectorChunks 2) (tileChunks 2) = true := by decide

private lemma tileChunks_disjoint_2_s3 :
    chunksDisjointFromBool (crossoverSectorChunks 3) (tileChunks 2) = true := by decide

private lemma chunkPairDisjoint_tileChunks (tk : Fin 4) {ch₁ ch₂ : List (Fin 69 × Fin 69)}
    (h₁ : ch₁ ∈ tileChunks tk) (h₂ : ch₂ ∈ tileChunks tk) :
    chunkPairDisjointBool ch₁ ch₂ = true := by
  fin_cases tk
  · exact List.all_eq_true.mp (List.all_eq_true.mp tileChunks_disjoint_0 ch₁ h₁) ch₂ h₂
  · exact List.all_eq_true.mp (List.all_eq_true.mp tileChunks_disjoint_1 ch₁ h₁) ch₂ h₂
  · change ch₁ ∈ (List.finRange 4).flatMap crossoverSectorChunks at h₁
    rcases List.mem_flatMap.mp h₁ with ⟨k, _, hk⟩
    fin_cases k
    · exact List.all_eq_true.mp (List.all_eq_true.mp tileChunks_disjoint_2_s0 ch₁ hk) ch₂ h₂
    · exact List.all_eq_true.mp (List.all_eq_true.mp tileChunks_disjoint_2_s1 ch₁ hk) ch₂ h₂
    · exact List.all_eq_true.mp (List.all_eq_true.mp tileChunks_disjoint_2_s2 ch₁ hk) ch₂ h₂
    · exact List.all_eq_true.mp (List.all_eq_true.mp tileChunks_disjoint_2_s3 ch₁ hk) ch₂ h₂
  · exact List.all_eq_true.mp (List.all_eq_true.mp tileChunks_disjoint_3 ch₁ h₁) ch₂ h₂

/-- In any shifted placement `intShift dx dy ∘ tileCoords` of `tileTemplate tk`, no vertex lies in
the open segment of any edge. -/
theorem tileTemplate_not_mem_segment_Ioo {tk : Fin 4} {a b : Fin 69}
    (hab : (tileTemplate tk).Adj a b) (w : Fin 69) (dx dy : ℤ) :
    intPointToComplex (intShift dx dy (tileCoords w)) ∉
      _root_.Path.segment (intPointToComplex (intShift dx dy (tileCoords a)))
        (intPointToComplex (intShift dx dy (tileCoords b))) '' Set.Ioo (0 : unitInterval) 1 := by
  have hcert_edge : ∀ {u v : Fin 69}, (u, v) ∈ tileEdges tk →
      vertexAvoidsOpenEdge (tileCoords u) (tileCoords v) (tileCoords w) = true := fun {u v} hm ↦ by
    obtain ⟨ch, hch, he⟩ := mem_tileChunks_of_mem_tileEdges hm
    have h1 := List.all_eq_true.mp (tileChunks_vertexAvoids tk) ch hch
    have h2 := List.all_eq_true.mp h1 (tileCoords u, tileCoords v) (List.mem_map_of_mem he)
    exact List.all_eq_true.mp h2 (tileCoords w) (List.mem_map_of_mem (List.mem_finRange w))
  have hinj : ∀ {u v : Fin 69}, u ≠ v →
      intShift dx dy (tileCoords u) ≠ intShift dx dy (tileCoords v) :=
    fun hne heq ↦ hne (tileCoords_injective (intShift_injective dx dy heq))
  rcases tileTemplate_adj.mp hab with ⟨hne, hm | hm⟩
  · refine not_mem_segment_Ioo_of_vertexAvoidsOpenEdge (hinj hne) ?_
    rw [vertexAvoidsOpenEdge_intShift]; exact hcert_edge hm
  · rw [← segment_image_Ioo_symm]
    refine not_mem_segment_Ioo_of_vertexAvoidsOpenEdge (hinj hne.symm) ?_
    rw [vertexAvoidsOpenEdge_intShift]; exact hcert_edge hm

/-- In any shifted placement `intShift dx dy ∘ tileCoords` of `tileTemplate tk`, distinct unoriented
edges have disjoint open line segments in `ℂ`. -/
theorem tileTemplate_disjoint_segment_Ioo {tk : Fin 4} {a₁ b₁ a₂ b₂ : Fin 69}
    (h₁ : (tileTemplate tk).Adj a₁ b₁) (h₂ : (tileTemplate tk).Adj a₂ b₂)
    (hne : s(a₁, b₁) ≠ s(a₂, b₂)) (dx dy : ℤ) :
    Disjoint
      (_root_.Path.segment (intPointToComplex (intShift dx dy (tileCoords a₁)))
        (intPointToComplex (intShift dx dy (tileCoords b₁))) '' Set.Ioo (0 : unitInterval) 1)
      (_root_.Path.segment (intPointToComplex (intShift dx dy (tileCoords a₂)))
        (intPointToComplex (intShift dx dy (tileCoords b₂))) '' Set.Ioo (0 : unitInterval) 1) := by
  have hnorm : ∀ {u v : Fin 69}, (tileTemplate tk).Adj u v →
      ∃ e ∈ tileEdges tk, e.1 ≠ e.2 ∧ s(e.1, e.2) = s(u, v) ∧
        _root_.Path.segment (intPointToComplex (intShift dx dy (tileCoords u)))
            (intPointToComplex (intShift dx dy (tileCoords v))) '' Set.Ioo (0 : unitInterval) 1 =
          _root_.Path.segment (intPointToComplex (intShift dx dy (tileCoords e.1)))
            (intPointToComplex (intShift dx dy (tileCoords e.2))) ''
              Set.Ioo (0 : unitInterval) 1 := by
    intro u v huv
    rcases tileTemplate_adj.mp huv with ⟨huv_ne, hm | hm⟩
    · exact ⟨(u, v), hm, huv_ne, rfl, rfl⟩
    · exact ⟨(v, u), hm, huv_ne.symm, Sym2.eq_swap, (segment_image_Ioo_symm _ _).symm⟩
  obtain ⟨e₁, he₁, hne₁, hs₁, hseg₁⟩ := hnorm h₁
  obtain ⟨e₂, he₂, hne₂, hs₂, hseg₂⟩ := hnorm h₂
  rw [hseg₁, hseg₂]
  obtain ⟨ch₁, hch₁, hm₁⟩ := mem_tileChunks_of_mem_tileEdges he₁
  obtain ⟨ch₂, hch₂, hm₂⟩ := mem_tileChunks_of_mem_tileEdges he₂
  have hce : canonEdge e₁ ≠ canonEdge e₂ := fun heq ↦
    hne (hs₁.symm.trans ((sym2_eq_iff_canonEdge_eq e₁ e₂).mpr heq |>.trans hs₂))
  let mapSeg := fun e : Fin 69 × Fin 69 ↦ (canonEdge e, tileCoords e.1, tileCoords e.2)
  have hlt_disj : ∀ {x₁ x₂ : Fin 69 × Fin 69} {c₁ c₂ : List (Fin 69 × Fin 69)},
      x₁.1 ≠ x₁.2 → c₁ ∈ tileChunks tk → c₂ ∈ tileChunks tk → x₁ ∈ c₁ → x₂ ∈ c₂ →
      canonLt (canonEdge x₁) (canonEdge x₂) = true →
      Disjoint
        (_root_.Path.segment (intPointToComplex (intShift dx dy (tileCoords x₁.1)))
          (intPointToComplex (intShift dx dy (tileCoords x₁.2))) '' Set.Ioo (0 : unitInterval) 1)
        (_root_.Path.segment (intPointToComplex (intShift dx dy (tileCoords x₂.1)))
          (intPointToComplex (intShift dx dy (tileCoords x₂.2))) ''
            Set.Ioo (0 : unitInterval) 1) := by
    intro x₁ x₂ c₁ c₂ hx₁ hc₁ hc₂ hx₁m hx₂m hlt
    have hsh : intShift dx dy (tileCoords x₁.1) ≠ intShift dx dy (tileCoords x₁.2) :=
      fun heq ↦ hx₁ (tileCoords_injective (intShift_injective dx dy heq))
    refine disjoint_segment_Ioo_of_edgesDisjointOpenInteriors hsh ?_
    rw [edgesDisjointOpenInteriors_intShift]
    have hp := List.all_eq_true.mp (chunkPairDisjoint_tileChunks tk hc₁ hc₂)
      (mapSeg x₁) (List.mem_map_of_mem hx₁m)
    have hq := List.all_eq_true.mp hp (mapSeg x₂) (List.mem_map_of_mem hx₂m)
    simpa only [mapSeg, hlt, Bool.not_true, Bool.false_or] using hq
  rcases canonLt_or_symm hce with hlt | hlt
  · exact hlt_disj hne₁ hch₁ hch₂ hm₁ hm₂ hlt
  · exact (hlt_disj hne₂ hch₂ hch₁ hm₂ hm₁ hlt).symm

end DegreeAndPlanarity

/-! ### Section 5: Exact 3-Coloring Characterization of All 4 Tile Templates -/

section TileColoring

/-- Target boundary-port `Fin 3`-coloring relation for each of the four tile templates:
`0` (`vertWire`: `p 0 = p 1`), `1` (`splitRight`: `p 0 = p 1 ∧ p 0 = p 3`),
`2` (`crossover`: `p 0 = p 1 ∧ p 2 = p 3`), and `3` (`edgeCheck`: `p 0 = p 1 ∧ p 2 ≠ p 0`). -/
def tilePortRel (tk : Fin 4) (p : Fin 4 → Fin 3) : Prop :=
  match tk with
  | 0 => p 0 = p 1
  | 1 => p 0 = p 1 ∧ p 0 = p 3
  | 2 => p 0 = p 1 ∧ p 2 = p 3
  | 3 => p 0 = p 1 ∧ p 2 ≠ p 0

/-- Definitional expansion of `Computability.tilePortRel`. -/
theorem tilePortRel_def (tk : Fin 4) (p : Fin 4 → Fin 3) :
    tilePortRel tk p =
      match tk with
      | 0 => p 0 = p 1
      | 1 => p 0 = p 1 ∧ p 0 = p 3
      | 2 => p 0 = p 1 ∧ p 2 = p 3
      | 3 => p 0 = p 1 ∧ p 2 ≠ p 0 := rfl

@[simp, grind =] theorem tilePortRel_zero (p : Fin 4 → Fin 3) : tilePortRel 0 p ↔ p 0 = p 1 :=
  Iff.rfl

@[simp, grind =] theorem tilePortRel_one (p : Fin 4 → Fin 3) :
    tilePortRel 1 p ↔ p 0 = p 1 ∧ p 0 = p 3 := Iff.rfl

@[simp, grind =] theorem tilePortRel_two (p : Fin 4 → Fin 3) :
    tilePortRel 2 p ↔ p 0 = p 1 ∧ p 2 = p 3 := Iff.rfl

@[simp, grind =] theorem tilePortRel_three (p : Fin 4 → Fin 3) :
    tilePortRel 3 p ↔ p 0 = p 1 ∧ p 2 ≠ p 0 := Iff.rfl

private lemma embedded_splitter_clones_eq {tk : Fin 4} (c : (tileTemplate tk).Coloring (Fin 3))
    (f : Fin 8 → Fin 69) (hinj : Function.Injective f)
    (hsub : ∀ e ∈ splitterLocalEdges, (f e.1, f e.2) ∈ tileEdges tk) :
    c (f 6) = c (f 0) ∧ c (f 7) = c (f 0) := by
  let c' : splitterGraph.Coloring (Fin 3) :=
    SimpleGraph.Coloring.mk (fun j ↦ c (f j)) fun {u v} huv ↦ by
      rcases splitterGraph_adj.mp huv with ⟨hne, hm | hm⟩
      · exact c.valid (tileTemplate_adj.mpr ⟨hinj.ne hne, Or.inl (hsub (u, v) hm)⟩)
      · exact c.valid (tileTemplate_adj.mpr ⟨hinj.ne hne, Or.inr (hsub (v, u) hm)⟩)
  exact splitterGraph_coloring_clones_eq c'

private lemma sPortVert_injective (k : Fin 4) : Function.Injective (sPortVert k) := by
  revert k; decide

private lemma sInVert_injective (k : Fin 4) : Function.Injective (sInVert k) := by
  revert k; decide

private lemma port_clones_eq {tk : Fin 4} (c : (tileTemplate tk).Coloring (Fin 3)) (k : Fin 4)
    (hsub : ∀ e ∈ portSplitterEdges k, e ∈ tileEdges tk) :
    c (sPortVert k 6) = c (sPortVert k 0) ∧ c (sPortVert k 7) = c (sPortVert k 0) :=
  embedded_splitter_clones_eq c (sPortVert k) (sPortVert_injective k) fun e he ↦
    hsub (sPortVert k e.1, sPortVert k e.2) (List.mem_map_of_mem he)

private lemma crossover_core_algebra (z : Fin 3) (x y w : Fin 4 → Fin 3)
    (hzx : ∀ k : Fin 4, z ≠ x k) (hxx : ∀ k : Fin 4, x k ≠ x (k + 1))
    (hxw : ∀ k : Fin 4, x k ≠ w k) (hxy : ∀ k : Fin 4, x k ≠ y k)
    (hyw : ∀ k : Fin 4, y k ≠ w k) (hyw_next : ∀ k : Fin 4, y k ≠ w (k + 1)) :
    y 2 = y 0 ∧ y 3 = y 1 := by
  have hx2 : x 2 = x 0 := fin3_eq_of_ne_of_ne (hzx 1)
    (hzx 2).symm (hxx 1).symm (hzx 0).symm (hxx 0)
  have hx3 : x 3 = x 1 := fin3_eq_of_ne_of_ne (hzx 2)
    (hzx 3).symm (hxx 2).symm (hzx 1).symm (hxx 1)
  have hy_or_w : ∀ k : Fin 4, y k = z ∨ w k = z := fun k ↦ by
    have h1 := hzx k; have h2 := hxw k; have h3 := hxy k; have h4 := hyw k
    simp only [Fin.ext_iff] at h1 h2 h3 h4 ⊢; omega
  rcases hy_or_w 0 with hy0 | hw0
  · have hy1 : y 1 = z := (hy_or_w 1).resolve_right fun h ↦ hyw_next 0 (hy0.trans h.symm)
    have hy2 : y 2 = z := (hy_or_w 2).resolve_right fun h ↦ hyw_next 1 (hy1.trans h.symm)
    have hy3 : y 3 = z := (hy_or_w 3).resolve_right fun h ↦ hyw_next 2 (hy2.trans h.symm)
    exact ⟨hy2.trans hy0.symm, hy3.trans hy1.symm⟩
  · have hw3 : w 3 = z := (hy_or_w 3).resolve_left fun h ↦ hyw_next 3 (h.trans hw0.symm)
    have hw2 : w 2 = z := (hy_or_w 2).resolve_left fun h ↦ hyw_next 2 (h.trans hw3.symm)
    have hw1 : w 1 = z := (hy_or_w 1).resolve_left fun h ↦ hyw_next 1 (h.trans hw2.symm)
    have hw_all : ∀ k : Fin 4, w k = z := fun k ↦ by fin_cases k <;> assumption
    have hy_eq_xnext : ∀ k : Fin 4, y k = x (k + 1) := fun k ↦
      fin3_eq_of_ne_of_ne (hzx k).symm (hxy k).symm (hw_all k ▸ hyw k)
        (hxx k).symm (hzx (k + 1)).symm
    exact ⟨(hy_eq_xnext 2).trans (hx3.trans (hy_eq_xnext 0).symm),
      (hy_eq_xnext 3).trans (hx2.symm.trans (hy_eq_xnext 1).symm)⟩

private def assembleTileColoring (z : Fin 3) (x w y : Fin 4 → Fin 3) (v : Fin 69) : Fin 3 :=
  if v.val = 0 then y 2
  else if v.val = 1 then y 0
  else if v.val = 2 then y 3
  else if v.val = 3 then y 1
  else if v.val = 4 then z
  else if h1 : v.val < 37 then
    let m := v.val - 5; splitterColoringVec (x ⟨m / 8, by omega⟩) ⟨m % 8, by omega⟩
  else if h2 : v.val < 41 then w ⟨v.val - 37, by omega⟩
  else
    let m := v.val - 41; splitterColoringVec (y ⟨m / 7, by omega⟩) ⟨m % 7, by omega⟩

private lemma assembleTileColoring_ports (z : Fin 3) (x w : Fin 4 → Fin 3) (p : Fin 4 → Fin 3)
    (j : Fin 4) :
    assembleTileColoring z x w ![p 1, p 3, p 0, p 2] ⟨j.val, by omega⟩ = p j := by
  fin_cases j <;> rfl

private lemma assembleTileColoring_four (z : Fin 3) (x w y : Fin 4 → Fin 3) :
    assembleTileColoring z x w y 4 = z := rfl

private lemma assembleTileColoring_sInVert (z : Fin 3) (x w y : Fin 4 → Fin 3)
    (k : Fin 4) (j : Fin 8) :
    assembleTileColoring z x w y (sInVert k j) = splitterColoringVec (x k) j := by
  fin_cases k <;> fin_cases j <;> rfl

private lemma assembleTileColoring_cornerVert (z : Fin 3) (x w y : Fin 4 → Fin 3) (k : Fin 4) :
    assembleTileColoring z x w y (cornerVert k) = w k := by fin_cases k <;> rfl

private lemma assembleTileColoring_sPortVert (z : Fin 3) (x w y : Fin 4 → Fin 3)
    (k : Fin 4) (j : Fin 8) :
    assembleTileColoring z x w y (sPortVert k j) = splitterColoringVec (y k) j := by
  fin_cases k <;> fin_cases j <;> rfl

private def coloringOfEdgesNe {tk : Fin 4} (c : Fin 69 → Fin 3)
    (h : ∀ e ∈ tileEdges tk, c e.1 ≠ c e.2) : (tileTemplate tk).Coloring (Fin 3) :=
  SimpleGraph.Coloring.mk c fun {u v} huv ↦
    (tileTemplate_adj.mp huv).2.elim (fun hm ↦ h (u, v) hm) (fun hm ↦ (h (v, u) hm).symm)

@[simp] private lemma coloringOfEdgesNe_apply {tk : Fin 4} (c : Fin 69 → Fin 3)
    (h : ∀ e ∈ tileEdges tk, c e.1 ≠ c e.2) (v : Fin 69) : coloringOfEdgesNe c h v = c v := rfl

private lemma diamond_ne_of_col (col : Fin 3) {a u v b : Fin 69} {c : Fin 69 → Fin 3}
    (ha : c a = col) (hb : c b = col)
    (hu_v : (c u = col + 1 ∧ c v = col + 2) ∨ (c u = col + 2 ∧ c v = col + 1)) :
    ∀ e ∈ diamondEdges a u v b, c e.1 ≠ c e.2 := by
  rintro e he
  simp only [diamondEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases hu_v with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
    rcases he with rfl | rfl | rfl | rfl | rfl <;>
    dsimp only <;> simp only [ha, hb, hu, hv] <;> fin_cases col <;> decide

private lemma diamond_adj_of_sub {tk : Fin 4} {a u v b : Fin 69}
    (hne : a ≠ u ∧ a ≠ v ∧ b ≠ u ∧ b ≠ v ∧ u ≠ v)
    (hsub : ∀ e ∈ diamondEdges a u v b, e ∈ tileEdges tk) :
    ∀ e ∈ diamondEdges a u v b, (tileTemplate tk).Adj e.1 e.2 := by
  intro e he
  simp only [diamondEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  have he_ne : e.1 ≠ e.2 := by
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact hne.2.2.2.2
    · exact hne.1
    · exact hne.2.1
    · exact hne.2.2.1
    · exact hne.2.2.2.1
  exact tileTemplate_adj.mpr ⟨he_ne, Or.inl (hsub e (by simpa [diamondEdges] using he))⟩

private lemma portSplitter_edges_ne (z : Fin 3) (x w y : Fin 4 → Fin 3) (k : Fin 4) :
    ∀ e ∈ portSplitterEdges k,
      assembleTileColoring z x w y e.1 ≠ assembleTileColoring z x w y e.2 := by
  intro e he
  rcases List.mem_map.mp he with ⟨⟨u, v⟩, huv, rfl⟩
  rw [assembleTileColoring_sPortVert, assembleTileColoring_sPortVert]
  exact splitterColoringVec_ne_of_mem (y k) huv

private def baseWireColoring (p : Fin 4 → Fin 3) : Fin 69 → Fin 3 :=
  assembleTileColoring (p 0 + 1) (fun _ ↦ p 0 + 2) (fun _ ↦ 0) ![p 1, p 3, p 0, p 2]

private lemma baseWireColoring_diamond_47_4_5_55 {p : Fin 4 → Fin 3} (hp01 : p 0 = p 1) :
    ∀ e ∈ diamondEdges 47 4 5 55, baseWireColoring p e.1 ≠ baseWireColoring p e.2 := by
  refine diamond_ne_of_col (p 0) ?_ ?_ (Or.inl ⟨rfl, rfl⟩)
  · change assembleTileColoring _ _ _ _ (sPortVert 0 6) = p 0
    rw [assembleTileColoring_sPortVert]; exact hp01.symm
  · change assembleTileColoring _ _ _ _ (sPortVert 2 0) = p 0
    rw [assembleTileColoring_sPortVert]; rfl

private lemma coloring_tileTemplate_zero_iff (p : Fin 4 → Fin 3) :
    (∃ c : (tileTemplate 0).Coloring (Fin 3), ∀ j : Fin 4, c ⟨j.val, by omega⟩ = p j) ↔
      p 0 = p 1 := by
  constructor
  · rintro ⟨c, hc⟩
    have hs0 := port_clones_eq c 0 fun e he ↦ by simp [tileEdges, he]
    have hs2 := port_clones_eq c 2 fun e he ↦ by simp [tileEdges, he]
    have hd : c 47 = c 55 := diamondEdges_coloring_eq c 47 4 5 55
      (diamond_adj_of_sub (by decide) fun e he ↦ by simp [tileEdges, he])
    change c 47 = c 41 ∧ c 1 = c 41 at hs0; change c 61 = c 55 ∧ c 0 = c 55 at hs2
    exact (hc 0).symm.trans (hs2.2.trans (hd.symm.trans (hs0.1.trans (hs0.2.symm.trans (hc 1)))))
  · intro hp01
    refine ⟨coloringOfEdgesNe (baseWireColoring p) ?_, fun j ↦ by
      rw [coloringOfEdgesNe_apply]; exact assembleTileColoring_ports _ _ _ p j⟩
    intro e he; simp only [tileEdges, List.mem_append] at he
    rcases he with (he | he) | he
    · exact portSplitter_edges_ne _ _ _ _ 0 e he
    · exact portSplitter_edges_ne _ _ _ _ 2 e he
    · exact baseWireColoring_diamond_47_4_5_55 hp01 e he

private lemma coloring_tileTemplate_one_iff (p : Fin 4 → Fin 3) :
    (∃ c : (tileTemplate 1).Coloring (Fin 3), ∀ j : Fin 4, c ⟨j.val, by omega⟩ = p j) ↔
      p 0 = p 1 ∧ p 0 = p 3 := by
  constructor
  · rintro ⟨c, hc⟩
    have hs0 := port_clones_eq c 0 fun e he ↦ by simp [tileEdges, he]
    have hs2 := port_clones_eq c 2 fun e he ↦ by simp [tileEdges, he]
    have hs1 := port_clones_eq c 1 fun e he ↦ by simp [tileEdges, he]
    have hd1 : c 41 = c 61 := diamondEdges_coloring_eq c 41 4 11 61
      (diamond_adj_of_sub (by decide) fun e he ↦ by simp [tileEdges, he])
    have hd2 : c 47 = c 48 := diamondEdges_coloring_eq c 47 13 15 48
      (diamond_adj_of_sub (by decide) fun e he ↦ by simp [tileEdges, he])
    change c 47 = c 41 ∧ c 1 = c 41 at hs0; change c 54 = c 48 ∧ c 3 = c 48 at hs1
    change c 61 = c 55 ∧ c 0 = c 55 at hs2
    have hp01 : p 0 = p 1 :=
      (hc 0).symm.trans (hs2.2.trans (hs2.1.symm.trans (hd1.symm.trans (hs0.2.symm.trans (hc 1)))))
    have hp13 : p 1 = p 3 :=
      (hc 1).symm.trans (hs0.2.trans (hs0.1.symm.trans (hd2.trans (hs1.2.symm.trans (hc 3)))))
    exact ⟨hp01, hp01.trans hp13⟩
  · rintro ⟨hp01, hp03⟩
    refine ⟨coloringOfEdgesNe (baseWireColoring p) ?_, fun j ↦ by
      rw [coloringOfEdgesNe_apply]; exact assembleTileColoring_ports _ _ _ p j⟩
    intro e he; simp only [tileEdges, List.mem_append] at he
    rcases he with (((he | he) | he) | he) | he
    · exact portSplitter_edges_ne _ _ _ _ 0 e he
    · exact portSplitter_edges_ne _ _ _ _ 2 e he
    · refine diamond_ne_of_col (p 0) ?_ ?_ (Or.inl ⟨rfl, rfl⟩) e he
      · change assembleTileColoring _ _ _ _ (sPortVert 0 0) = p 0
        rw [assembleTileColoring_sPortVert]; exact hp01.symm
      · change assembleTileColoring _ _ _ _ (sPortVert 2 6) = p 0
        rw [assembleTileColoring_sPortVert]; rfl
    · exact portSplitter_edges_ne _ _ _ _ 1 e he
    · refine diamond_ne_of_col (p 0) ?_ ?_ (Or.inr ⟨rfl, ?_⟩) e he
      · change assembleTileColoring _ _ _ _ (sPortVert 0 6) = p 0
        rw [assembleTileColoring_sPortVert]; exact hp01.symm
      · change assembleTileColoring _ _ _ _ (sPortVert 1 0) = p 0
        rw [assembleTileColoring_sPortVert]; exact hp03.symm
      · change splitterColoringVec (p 0 + 2) 2 = p 0 + 1
        have ha : ∀ a : Fin 3, a + 2 + 2 = a + 1 := by decide
        exact ha (p 0)

private lemma coloring_tileTemplate_two_iff (p : Fin 4 → Fin 3) :
    (∃ c : (tileTemplate 2).Coloring (Fin 3), ∀ j : Fin 4, c ⟨j.val, by omega⟩ = p j) ↔
      p 0 = p 1 ∧ p 2 = p 3 := by
  have hadj2 : ∀ {u v : Fin 69}, u ≠ v → (u, v) ∈ tileEdges 2 → (tileTemplate 2).Adj u v :=
    fun hne hm ↦ tileTemplate_adj.mpr ⟨hne, Or.inl hm⟩
  constructor
  · rintro ⟨c, hc⟩
    have hmem2 : ∀ (k : Fin 4) (e : Fin 69 × Fin 69),
        e ∈ (splitterLocalEdges.map fun (u, v) ↦ (sInVert k u, sInVert k v)) ++
          portSplitterEdges k ++
          [(4, sInVert k 0), (sInVert k 6, sInVert (k + 1) 0),
            (sInVert k 7, cornerVert k), (sInVert k 7, sPortVert k 0),
            (sPortVert k 0, cornerVert k), (sPortVert k 6, cornerVert (k + 1))] →
        e ∈ tileEdges 2 := fun k _ he ↦ List.mem_flatMap.mpr ⟨k, List.mem_finRange k, he⟩
    have hsIn : ∀ k : Fin 4, c (sInVert k 6) = c (sInVert k 0) ∧
        c (sInVert k 7) = c (sInVert k 0) := fun k ↦
      embedded_splitter_clones_eq c (sInVert k) (sInVert_injective k) fun _ he ↦
        hmem2 k _ (by simp [List.mem_map_of_mem he])
    have hsPort : ∀ k : Fin 4, c (sPortVert k 6) = c (sPortVert k 0) ∧
        c (sPortVert k 7) = c (sPortVert k 0) := fun k ↦
      port_clones_eq c k fun _ he ↦ hmem2 k _ (by simp [he])
    have hne_core : ∀ k : Fin 4,
        (4 : Fin 69) ≠ sInVert k 0 ∧ sInVert k 6 ≠ sInVert (k + 1) 0 ∧
          sInVert k 7 ≠ cornerVert k ∧ sInVert k 7 ≠ sPortVert k 0 ∧
          sPortVert k 0 ≠ cornerVert k ∧ sPortVert k 6 ≠ cornerVert (k + 1) := by decide
    obtain ⟨hy20, hy31⟩ := crossover_core_algebra (c 4)
      (fun k ↦ c (sInVert k 0)) (fun k ↦ c (sPortVert k 0)) (fun k ↦ c (cornerVert k))
      (fun k ↦ c.valid (hadj2 (hne_core k).1 (hmem2 k (4, sInVert k 0) (by simp))))
      (fun k ↦ (hsIn k).1 ▸ c.valid (hadj2 (hne_core k).2.1
        (hmem2 k (sInVert k 6, sInVert (k + 1) 0) (by simp))))
      (fun k ↦ (hsIn k).2 ▸ c.valid (hadj2 (hne_core k).2.2.1
        (hmem2 k (sInVert k 7, cornerVert k) (by simp))))
      (fun k ↦ (hsIn k).2 ▸ c.valid (hadj2 (hne_core k).2.2.2.1
        (hmem2 k (sInVert k 7, sPortVert k 0) (by simp))))
      (fun k ↦ c.valid (hadj2 (hne_core k).2.2.2.2.1
        (hmem2 k (sPortVert k 0, cornerVert k) (by simp))))
      (fun k ↦ (hsPort k).1 ▸ c.valid (hadj2 (hne_core k).2.2.2.2.2
        (hmem2 k (sPortVert k 6, cornerVert (k + 1)) (by simp))))
    exact ⟨((hc 0).symm.trans (hsPort 2).2).trans
        (hy20.trans ((hc 1).symm.trans (hsPort 0).2).symm),
      ((hc 2).symm.trans (hsPort 3).2).trans
        (hy31.trans ((hc 3).symm.trans (hsPort 1).2).symm)⟩
  · rintro ⟨hp01, hp23⟩
    let a := p 0; let b := p 2; let y : Fin 4 → Fin 3 := ![p 1, p 3, p 0, p 2]
    let z : Fin 3 := if a = b then a else -(a + b)
    let x : Fin 4 → Fin 3 := if a = b then ![a + 1, a + 2, a + 1, a + 2] else ![b, a, b, a]
    let w : Fin 4 → Fin 3 := if a = b then ![a + 2, a + 1, a + 2, a + 1] else fun _ ↦ -(a + b)
    let c := assembleTileColoring z x w y
    have hy_ab : y = ![a, b, a, b] := by ext k; fin_cases k <;> simp [y, a, b, hp01, hp23]
    have hcore_ok : ∀ k : Fin 4,
        z ≠ x k ∧ x k ≠ x (k + 1) ∧ x k ≠ w k ∧ x k ≠ y k ∧ y k ≠ w k ∧ y k ≠ w (k + 1) := by
      rw [hy_ab]
      have hchk : ∀ a' b' : Fin 3, ∀ k : Fin 4,
          let z' : Fin 3 := if a' = b' then a' else -(a' + b')
          let x' : Fin 4 → Fin 3 :=
            if a' = b' then ![a' + 1, a' + 2, a' + 1, a' + 2] else ![b', a', b', a']
          let w' : Fin 4 → Fin 3 :=
            if a' = b' then ![a' + 2, a' + 1, a' + 2, a' + 1] else fun _ ↦ -(a' + b')
          let y' : Fin 4 → Fin 3 := ![a', b', a', b']
          z' ≠ x' k ∧ x' k ≠ x' (k + 1) ∧ x' k ≠ w' k ∧
            x' k ≠ y' k ∧ y' k ≠ w' k ∧ y' k ≠ w' (k + 1) := by decide
      exact hchk a b
    refine ⟨coloringOfEdgesNe c ?_, fun j ↦ by
      rw [coloringOfEdgesNe_apply]; exact assembleTileColoring_ports _ _ _ p j⟩
    intro e he
    rcases List.mem_flatMap.mp he with ⟨k, _, hk⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with (hk | hk) | hk
    · rcases List.mem_map.mp hk with ⟨⟨u, v⟩, huv, rfl⟩
      simp only [c, assembleTileColoring_sInVert]
      exact splitterColoringVec_ne_of_mem (x k) huv
    · exact portSplitter_edges_ne z x w y k e hk
    · obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6⟩ := hcore_ok k
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
      · simpa [c, assembleTileColoring_four, assembleTileColoring_sInVert,
          splitterColoringVec] using hc1
      · simpa [c, assembleTileColoring_sInVert, splitterColoringVec] using hc2
      · simpa [c, assembleTileColoring_sInVert, assembleTileColoring_cornerVert,
          splitterColoringVec] using hc3
      · simpa [c, assembleTileColoring_sInVert, assembleTileColoring_sPortVert,
          splitterColoringVec] using hc4
      · simpa [c, assembleTileColoring_sPortVert, assembleTileColoring_cornerVert,
          splitterColoringVec] using hc5
      · simpa [c, assembleTileColoring_sPortVert, assembleTileColoring_cornerVert,
          splitterColoringVec] using hc6

private lemma coloring_tileTemplate_three_iff (p : Fin 4 → Fin 3) :
    (∃ c : (tileTemplate 3).Coloring (Fin 3), ∀ j : Fin 4, c ⟨j.val, by omega⟩ = p j) ↔
      p 0 = p 1 ∧ p 2 ≠ p 0 := by
  constructor
  · rintro ⟨c, hc⟩
    have hs0 := port_clones_eq c 0 fun e he ↦ by simp [tileEdges, he]
    have hs2 := port_clones_eq c 2 fun e he ↦ by simp [tileEdges, he]
    have hs3 := port_clones_eq c 3 fun e he ↦ by simp [tileEdges, he]
    have hd : c 47 = c 55 := diamondEdges_coloring_eq c 47 4 5 55
      (diamond_adj_of_sub (by decide) fun e he ↦ by simp [tileEdges, he])
    have h62_61 : c 62 ≠ c 61 :=
      c.valid (tileTemplate_adj.mpr ⟨by decide, Or.inl (by simp [tileEdges])⟩)
    change c 47 = c 41 ∧ c 1 = c 41 at hs0; change c 61 = c 55 ∧ c 0 = c 55 at hs2
    change c 68 = c 62 ∧ c 2 = c 62 at hs3
    refine ⟨(hc 0).symm.trans (hs2.2.trans (hd.symm.trans (hs0.1.trans (hs0.2.symm.trans (hc 1))))),
      fun heq ↦ h62_61 (hs3.2.symm.trans
        ((hc 2).trans (heq.trans ((hc 0).symm.trans (hs2.2.trans hs2.1.symm)))))⟩
  · rintro ⟨hp01, hp20⟩
    refine ⟨coloringOfEdgesNe (baseWireColoring p) ?_, fun j ↦ by
      rw [coloringOfEdgesNe_apply]; exact assembleTileColoring_ports _ _ _ p j⟩
    intro e he
    simp only [tileEdges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with (((he | he) | he) | he) | rfl
    · exact portSplitter_edges_ne _ _ _ _ 0 e he
    · exact portSplitter_edges_ne _ _ _ _ 2 e he
    · exact baseWireColoring_diamond_47_4_5_55 hp01 e he
    · exact portSplitter_edges_ne _ _ _ _ 3 e he
    · change assembleTileColoring _ _ _ _ (sPortVert 3 0) ≠
        assembleTileColoring _ _ _ _ (sPortVert 2 6)
      rw [assembleTileColoring_sPortVert, assembleTileColoring_sPortVert]; exact hp20

/-- Exact boundary-port $3$-coloring characterization for all four $69$-vertex tile templates:
a port color assignment `p : Fin 4 → Fin 3` on vertices `0, 1, 2, 3` extends to a proper
`Fin 3`-coloring of `tileTemplate tk` if and only if `tilePortRel tk p` holds. -/
theorem exists_coloring_tileTemplate_iff (tk : Fin 4) (p : Fin 4 → Fin 3) :
    (∃ c : (tileTemplate tk).Coloring (Fin 3), ∀ j : Fin 4, c ⟨j.val, by omega⟩ = p j) ↔
      tilePortRel tk p := by
  fin_cases tk
  · exact coloring_tileTemplate_zero_iff p
  · exact coloring_tileTemplate_one_iff p
  · exact coloring_tileTemplate_two_iff p
  · exact coloring_tileTemplate_three_iff p

end TileColoring

end Computability

end
