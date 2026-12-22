module

public import PaperLib.Dynamics.Surface.Origami
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Interval

import Mathlib.Tactic.Linarith

/-!
# Planar Polysquare Regions, Origami Streets, Symmetries, and Boundary Gluing

Planar polysquare regions on $\mathbb{Z}^2$ with optional horizontal and vertical interior walls,
street orbits/lengths/LCM and orientation symmetries on `Dynamics.Origami`, and canonical boundary
gluing `PolysquareRegion.toOrigami`.

## Main declarations

- `Dynamics.atomicSquareSet`, `Dynamics.SharesCorner`, `Dynamics.SharesHorizEdge`,
  `Dynamics.SharesVertEdge`, `Dynamics.SharesEdge`, `Dynamics.SharesCorner.inter_atomicSquareSet`,
  `Dynamics.disjoint_or_sharesCorner_or_sharesEdge_of_ne`: closed unit grid squares and planar
  disjoint / corner / edge trichotomy.
- `Dynamics.PolysquareRegion`, `Dynamics.PolysquareRegion.CanStepHoriz`,
  `Dynamics.PolysquareRegion.CanStepVert`, `Dynamics.PolysquareRegion.CanStep`,
  `Dynamics.PolysquareRegion.IsConnected`, `Dynamics.unitSquareRegion`, `Dynamics.lShapeRegion`,
  `Dynamics.fiveSquareRegion`, `Dynamics.twoDisjointSquareRegion`: planar polysquare regions with
  wall barriers, unblocked step adjacency, connectivity, and standard witnesses.
- `Dynamics.Origami.horizStreet`, `Dynamics.Origami.vertStreet`,
  `Dynamics.Origami.horizStreetLength`, `Dynamics.Origami.vertStreetLength`,
  `Dynamics.Origami.streetLCM`, `Dynamics.Origami.monodromySubgroup_eq_closure_σb_mul`,
  `Dynamics.Origami.IsConnected.not_invariant_proper_finset`, `Dynamics.Origami.transpose`,
  `Dynamics.Origami.reflectHoriz`, `Dynamics.Origami.reflectVert`: street orbits and lengths,
  street-LCM, monodromy generator equivalence, proper-finset non-invariance, and origami
  symmetries.
- `Dynamics.PolysquareRegion.toOrigami`,
  `Dynamics.PolysquareRegion.IsConnected.isConnected_toOrigami`,
  `Dynamics.isConnected_unitSquareRegion_toOrigami`,
  `Dynamics.streetLCM_unitSquareRegion_toOrigami`, `Dynamics.isConnected_lShapeRegion_toOrigami`,
  `Dynamics.streetLCM_lShapeRegion_toOrigami`, `Dynamics.card_vertices_lShapeRegion_toOrigami`,
  `Dynamics.genus_lShapeRegion_toOrigami`: canonical boundary gluing and unit-square / L-shape
  computations.

## References

* J. Beck, W. W. L. Chen, *Generalization of a density theorem of Khinchin and diophantine
  approximation*, arXiv:2104.09089 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

section AtomicSquares

/-- Closed geometric unit square $[i, i + 1] \times [j, j + 1] \subseteq \mathbb{R}^2$ at grid
coordinates $c = (i, j) \in \mathbb{Z} \times \mathbb{Z}$. -/
def atomicSquareSet (c : ℤ × ℤ) : Set (ℝ × ℝ) :=
  Set.Icc (c.1 : ℝ) ((c.1 : ℝ) + 1) ×ˢ Set.Icc (c.2 : ℝ) ((c.2 : ℝ) + 1)

lemma atomicSquareSet_def (c : ℤ × ℤ) :
    atomicSquareSet c =
      Set.Icc (c.1 : ℝ) ((c.1 : ℝ) + 1) ×ˢ Set.Icc (c.2 : ℝ) ((c.2 : ℝ) + 1) := rfl

@[simp, grind =] lemma mem_atomicSquareSet_iff (c : ℤ × ℤ) (p : ℝ × ℝ) :
    p ∈ atomicSquareSet c ↔
      ((c.1 : ℝ) ≤ p.1 ∧ p.1 ≤ (c.1 : ℝ) + 1) ∧
        ((c.2 : ℝ) ≤ p.2 ∧ p.2 ≤ (c.2 : ℝ) + 1) := Iff.rfl

/-- Two grid squares share a single corner when $|c_1.1 - c_2.1| = 1$ and $|c_1.2 - c_2.2| = 1$. -/
def SharesCorner (c₁ c₂ : ℤ × ℤ) : Prop :=
  (c₁.1 - c₂.1).natAbs = 1 ∧ (c₁.2 - c₂.2).natAbs = 1

lemma sharesCorner_def (c₁ c₂ : ℤ × ℤ) :
    SharesCorner c₁ c₂ = ((c₁.1 - c₂.1).natAbs = 1 ∧ (c₁.2 - c₂.2).natAbs = 1) := rfl

@[simp, grind =] lemma sharesCorner_iff (c₁ c₂ : ℤ × ℤ) :
    SharesCorner c₁ c₂ ↔ (c₁.1 - c₂.1).natAbs = 1 ∧ (c₁.2 - c₂.2).natAbs = 1 := Iff.rfl

/-- Two grid squares share a horizontal edge when $c_1.1 = c_2.1$ and $|c_1.2 - c_2.2| = 1$. -/
def SharesHorizEdge (c₁ c₂ : ℤ × ℤ) : Prop := c₁.1 = c₂.1 ∧ (c₁.2 - c₂.2).natAbs = 1

lemma sharesHorizEdge_def (c₁ c₂ : ℤ × ℤ) :
    SharesHorizEdge c₁ c₂ = (c₁.1 = c₂.1 ∧ (c₁.2 - c₂.2).natAbs = 1) := rfl

@[simp, grind =] lemma sharesHorizEdge_iff (c₁ c₂ : ℤ × ℤ) :
    SharesHorizEdge c₁ c₂ ↔ c₁.1 = c₂.1 ∧ (c₁.2 - c₂.2).natAbs = 1 := Iff.rfl

/-- Two grid squares share a vertical edge when $|c_1.1 - c_2.1| = 1$ and $c_1.2 = c_2.2$. -/
def SharesVertEdge (c₁ c₂ : ℤ × ℤ) : Prop := (c₁.1 - c₂.1).natAbs = 1 ∧ c₁.2 = c₂.2

lemma sharesVertEdge_def (c₁ c₂ : ℤ × ℤ) :
    SharesVertEdge c₁ c₂ = ((c₁.1 - c₂.1).natAbs = 1 ∧ c₁.2 = c₂.2) := rfl

@[simp, grind =] lemma sharesVertEdge_iff (c₁ c₂ : ℤ × ℤ) :
    SharesVertEdge c₁ c₂ ↔ (c₁.1 - c₂.1).natAbs = 1 ∧ c₁.2 = c₂.2 := Iff.rfl

/-- Two grid squares share a horizontal or vertical unit edge. -/
def SharesEdge (c₁ c₂ : ℤ × ℤ) : Prop := SharesHorizEdge c₁ c₂ ∨ SharesVertEdge c₁ c₂

lemma sharesEdge_def (c₁ c₂ : ℤ × ℤ) :
    SharesEdge c₁ c₂ = (SharesHorizEdge c₁ c₂ ∨ SharesVertEdge c₁ c₂) := rfl

@[simp, grind =] lemma sharesEdge_iff (c₁ c₂ : ℤ × ℤ) :
    SharesEdge c₁ c₂ ↔ SharesHorizEdge c₁ c₂ ∨ SharesVertEdge c₁ c₂ := Iff.rfl

/-- Decidability of `SharesCorner`. -/
instance instDecidableSharesCorner (c₁ c₂ : ℤ × ℤ) : Decidable (SharesCorner c₁ c₂) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Decidability of `SharesHorizEdge`. -/
instance instDecidableSharesHorizEdge (c₁ c₂ : ℤ × ℤ) : Decidable (SharesHorizEdge c₁ c₂) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Decidability of `SharesVertEdge`. -/
instance instDecidableSharesVertEdge (c₁ c₂ : ℤ × ℤ) : Decidable (SharesVertEdge c₁ c₂) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Decidability of `SharesEdge`. -/
instance instDecidableSharesEdge (c₁ c₂ : ℤ × ℤ) : Decidable (SharesEdge c₁ c₂) :=
  inferInstanceAs (Decidable (_ ∨ _))

lemma SharesCorner.symm {c₁ c₂ : ℤ × ℤ} (h : SharesCorner c₁ c₂) : SharesCorner c₂ c₁ :=
  ⟨by rw [sharesCorner_iff] at h; omega, by rw [sharesCorner_iff] at h; omega⟩

lemma SharesHorizEdge.symm {c₁ c₂ : ℤ × ℤ} (h : SharesHorizEdge c₁ c₂) : SharesHorizEdge c₂ c₁ :=
  ⟨h.1.symm, by rw [sharesHorizEdge_iff] at h; omega⟩

lemma SharesVertEdge.symm {c₁ c₂ : ℤ × ℤ} (h : SharesVertEdge c₁ c₂) : SharesVertEdge c₂ c₁ :=
  ⟨by rw [sharesVertEdge_iff] at h; omega, h.2.symm⟩

lemma SharesEdge.symm {c₁ c₂ : ℤ × ℤ} (h : SharesEdge c₁ c₂) : SharesEdge c₂ c₁ :=
  h.elim (fun h' ↦ Or.inl h'.symm) (fun h' ↦ Or.inr h'.symm)

private lemma disjoint_Icc_int_of_two_le_natAbs {a b : ℤ} (h : 2 ≤ (a - b).natAbs) :
    Disjoint (Set.Icc (a : ℝ) ((a : ℝ) + 1)) (Set.Icc (b : ℝ) ((b : ℝ) + 1)) := by
  rw [Set.disjoint_left]; intro x ha hb
  rcases (by omega : a - b ≤ -2 ∨ 2 ≤ a - b) with hle | hge
  · have : (a : ℝ) - (b : ℝ) ≤ -2 := by exact_mod_cast hle
    linarith [ha.2, hb.1]
  · have : (2 : ℝ) ≤ (a : ℝ) - (b : ℝ) := by exact_mod_cast hge
    linarith [ha.1, hb.2]

private lemma inter_Icc_int_of_natAbs_eq_one {a b : ℤ} (h : (a - b).natAbs = 1) :
    Set.Icc (a : ℝ) ((a : ℝ) + 1) ∩ Set.Icc (b : ℝ) ((b : ℝ) + 1) = {((max a b : ℤ) : ℝ)} := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_singleton_iff]
  rcases (by omega : a = b + 1 ∨ b = a + 1) with h1 | h2
  · have : (a : ℝ) = (b : ℝ) + 1 := by exact_mod_cast h1
    rw [max_eq_left (by omega : b ≤ a)]
    exact ⟨fun ⟨ha, hb⟩ ↦ by linarith, fun hx ↦ by subst hx; exact ⟨⟨le_rfl, by linarith⟩,
      ⟨by linarith, by linarith⟩⟩⟩
  · have : (b : ℝ) = (a : ℝ) + 1 := by exact_mod_cast h2
    rw [max_eq_right (by omega : a ≤ b)]
    exact ⟨fun ⟨ha, hb⟩ ↦ by linarith, fun hx ↦ by subst hx; exact ⟨⟨by linarith, by linarith⟩,
      ⟨le_rfl, by linarith⟩⟩⟩

/-- Two corner-sharing grid squares intersect in the single corner point
$(\max(c_1.1, c_2.1), \max(c_1.2, c_2.2))$. -/
theorem SharesCorner.inter_atomicSquareSet {c₁ c₂ : ℤ × ℤ} (h : SharesCorner c₁ c₂) :
    atomicSquareSet c₁ ∩ atomicSquareSet c₂ =
      {(((max c₁.1 c₂.1 : ℤ) : ℝ), ((max c₁.2 c₂.2 : ℤ) : ℝ))} := by
  rw [atomicSquareSet_def, atomicSquareSet_def, Set.prod_inter_prod,
    inter_Icc_int_of_natAbs_eq_one h.1, inter_Icc_int_of_natAbs_eq_one h.2,
    Set.singleton_prod_singleton]

/-- Planar atomic-square trichotomy: any two distinct grid squares either have disjoint closed
unit squares, share a single corner point, or share a horizontal or vertical edge. -/
theorem disjoint_or_sharesCorner_or_sharesEdge_of_ne {c₁ c₂ : ℤ × ℤ} (hne : c₁ ≠ c₂) :
    Disjoint (atomicSquareSet c₁) (atomicSquareSet c₂) ∨
      SharesCorner c₁ c₂ ∨ SharesEdge c₁ c₂ := by
  by_cases hx : 2 ≤ (c₁.1 - c₂.1).natAbs
  · exact Or.inl (Set.disjoint_left.mpr fun p hp1 hp2 ↦
      Set.disjoint_left.mp (disjoint_Icc_int_of_two_le_natAbs hx) hp1.1 hp2.1)
  · by_cases hy : 2 ≤ (c₁.2 - c₂.2).natAbs
    · exact Or.inl (Set.disjoint_left.mpr fun p hp1 hp2 ↦
        Set.disjoint_left.mp (disjoint_Icc_int_of_two_le_natAbs hy) hp1.2 hp2.2)
    · right
      have hne' : c₁.1 ≠ c₂.1 ∨ c₁.2 ≠ c₂.2 := by
        by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
      rcases (by omega :
          ((c₁.1 - c₂.1).natAbs = 1 ∧ (c₁.2 - c₂.2).natAbs = 1) ∨
          (c₁.1 = c₂.1 ∧ (c₁.2 - c₂.2).natAbs = 1) ∨
          ((c₁.1 - c₂.1).natAbs = 1 ∧ c₁.2 = c₂.2)) with h1 | h2 | h3
      exacts [Or.inl h1, Or.inr (Or.inl h2), Or.inr (Or.inr h3)]

end AtomicSquares

section PolysquareRegions

/-- A finite planar polysquare region given by grid squares `squares`, horizontal interior wall
barriers `horizWalls` (blocking stepping between $c$ and $(c.1, c.2 + 1)$), and vertical interior
wall barriers `vertWalls` (blocking stepping between $c$ and $(c.1 + 1, c.2)$). -/
@[ext]
structure PolysquareRegion where
  /-- Finite collection of integer grid coordinates of the atomic unit squares. -/
  squares : Finset (ℤ × ℤ)
  /-- Horizontal walls blocking vertical passage across the top edge of $c$. -/
  horizWalls : Finset (ℤ × ℤ) := ∅
  /-- Vertical walls blocking horizontal passage across the right edge of $c$. -/
  vertWalls : Finset (ℤ × ℤ) := ∅
  deriving DecidableEq

namespace PolysquareRegion

/-- Rightward unblocked horizontal step from $c$ to $(c.1 + 1, c.2)$ in `R`. -/
def CanStepHoriz (R : PolysquareRegion) (c : ℤ × ℤ) : Prop :=
  c ∈ R.squares ∧ (c.1 + 1, c.2) ∈ R.squares ∧ c ∉ R.vertWalls

lemma canStepHoriz_def (R : PolysquareRegion) (c : ℤ × ℤ) :
    R.CanStepHoriz c = (c ∈ R.squares ∧ (c.1 + 1, c.2) ∈ R.squares ∧ c ∉ R.vertWalls) := rfl

@[simp, grind =] lemma canStepHoriz_iff (R : PolysquareRegion) (c : ℤ × ℤ) :
    R.CanStepHoriz c ↔ c ∈ R.squares ∧ (c.1 + 1, c.2) ∈ R.squares ∧ c ∉ R.vertWalls := Iff.rfl

/-- Decidability of `PolysquareRegion.CanStepHoriz`. -/
instance instDecidableCanStepHoriz (R : PolysquareRegion) (c : ℤ × ℤ) :
    Decidable (R.CanStepHoriz c) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Upward unblocked vertical step from $c$ to $(c.1, c.2 + 1)$ in `R`. -/
def CanStepVert (R : PolysquareRegion) (c : ℤ × ℤ) : Prop :=
  c ∈ R.squares ∧ (c.1, c.2 + 1) ∈ R.squares ∧ c ∉ R.horizWalls

lemma canStepVert_def (R : PolysquareRegion) (c : ℤ × ℤ) :
    R.CanStepVert c = (c ∈ R.squares ∧ (c.1, c.2 + 1) ∈ R.squares ∧ c ∉ R.horizWalls) := rfl

@[simp, grind =] lemma canStepVert_iff (R : PolysquareRegion) (c : ℤ × ℤ) :
    R.CanStepVert c ↔ c ∈ R.squares ∧ (c.1, c.2 + 1) ∈ R.squares ∧ c ∉ R.horizWalls := Iff.rfl

/-- Decidability of `PolysquareRegion.CanStepVert`. -/
instance instDecidableCanStepVert (R : PolysquareRegion) (c : ℤ × ℤ) :
    Decidable (R.CanStepVert c) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Symmetric unblocked single-edge adjacency between squares $c_1, c_2 \in \mathbb{Z}^2$ in `R`. -/
def CanStep (R : PolysquareRegion) (c₁ c₂ : ℤ × ℤ) : Prop :=
  (R.CanStepHoriz c₁ ∧ c₂ = (c₁.1 + 1, c₁.2)) ∨ (R.CanStepHoriz c₂ ∧ c₁ = (c₂.1 + 1, c₂.2)) ∨
  (R.CanStepVert c₁ ∧ c₂ = (c₁.1, c₁.2 + 1)) ∨ (R.CanStepVert c₂ ∧ c₁ = (c₂.1, c₂.2 + 1))

lemma canStep_def (R : PolysquareRegion) (c₁ c₂ : ℤ × ℤ) :
    R.CanStep c₁ c₂ =
      ((R.CanStepHoriz c₁ ∧ c₂ = (c₁.1 + 1, c₁.2)) ∨ (R.CanStepHoriz c₂ ∧ c₁ = (c₂.1 + 1, c₂.2)) ∨
       (R.CanStepVert c₁ ∧ c₂ = (c₁.1, c₁.2 + 1)) ∨ (R.CanStepVert c₂ ∧ c₁ = (c₂.1, c₂.2 + 1))) :=
  rfl

@[simp, grind =] lemma canStep_iff (R : PolysquareRegion) (c₁ c₂ : ℤ × ℤ) :
    R.CanStep c₁ c₂ ↔
      (R.CanStepHoriz c₁ ∧ c₂ = (c₁.1 + 1, c₁.2)) ∨ (R.CanStepHoriz c₂ ∧ c₁ = (c₂.1 + 1, c₂.2)) ∨
      (R.CanStepVert c₁ ∧ c₂ = (c₁.1, c₁.2 + 1)) ∨ (R.CanStepVert c₂ ∧ c₁ = (c₂.1, c₂.2 + 1)) :=
  Iff.rfl

/-- Decidability of `PolysquareRegion.CanStep`. -/
instance instDecidableCanStep (R : PolysquareRegion) (c₁ c₂ : ℤ × ℤ) :
    Decidable (R.CanStep c₁ c₂) := inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

lemma CanStep.symm {R : PolysquareRegion} {c₁ c₂ : ℤ × ℤ} (h : R.CanStep c₁ c₂) :
    R.CanStep c₂ c₁ := by
  rcases h with h | h | h | h
  exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr (Or.inr h)), Or.inr (Or.inr (Or.inl h))]

lemma CanStep.left_mem {R : PolysquareRegion} {c₁ c₂ : ℤ × ℤ} (h : R.CanStep c₁ c₂) :
    c₁ ∈ R.squares := by
  rcases h with ⟨h, _⟩ | ⟨h, rfl⟩ | ⟨h, _⟩ | ⟨h, rfl⟩
  exacts [h.1, h.2.1, h.1, h.2.1]

lemma CanStep.right_mem {R : PolysquareRegion} {c₁ c₂ : ℤ × ℤ} (h : R.CanStep c₁ c₂) :
    c₂ ∈ R.squares := h.symm.left_mem

lemma CanStep.sharesEdge {R : PolysquareRegion} {c₁ c₂ : ℤ × ℤ} (h : R.CanStep c₁ c₂) :
    SharesEdge c₁ c₂ := by
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  exacts [Or.inr ⟨by simp, rfl⟩, Or.inr ⟨by simp, rfl⟩,
    Or.inl ⟨rfl, by simp⟩, Or.inl ⟨rfl, by simp⟩]

lemma reflTransGen_canStep_symm {R : PolysquareRegion} {c₁ c₂ : ℤ × ℤ}
    (h : Relation.ReflTransGen R.CanStep c₁ c₂) : Relation.ReflTransGen R.CanStep c₂ c₁ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single hstep.symm) ih

/-- A `PolysquareRegion` $R$ is connected if `R.squares` is nonempty and every two squares in
`R.squares` are connected by a finite chain of unblocked edge steps `R.CanStep`. -/
def IsConnected (R : PolysquareRegion) : Prop :=
  R.squares.Nonempty ∧ ∀ c₁ ∈ R.squares, ∀ c₂ ∈ R.squares, Relation.ReflTransGen R.CanStep c₁ c₂

lemma isConnected_def (R : PolysquareRegion) :
    R.IsConnected =
      (R.squares.Nonempty ∧
        ∀ c₁ ∈ R.squares, ∀ c₂ ∈ R.squares, Relation.ReflTransGen R.CanStep c₁ c₂) := rfl

@[simp, grind =] lemma isConnected_iff (R : PolysquareRegion) :
    R.IsConnected ↔
      R.squares.Nonempty ∧
        ∀ c₁ ∈ R.squares, ∀ c₂ ∈ R.squares, Relation.ReflTransGen R.CanStep c₁ c₂ := Iff.rfl

lemma IsConnected.nonempty {R : PolysquareRegion} (hR : R.IsConnected) : R.squares.Nonempty := hR.1

lemma IsConnected.card_pos {R : PolysquareRegion} (hR : R.IsConnected) : 0 < R.squares.card :=
  Finset.card_pos.mpr hR.1

lemma isConnected_of_star {R : PolysquareRegion} {c₀ : ℤ × ℤ} (hc₀ : c₀ ∈ R.squares)
    (hstar : ∀ c ∈ R.squares, Relation.ReflTransGen R.CanStep c₀ c) : R.IsConnected :=
  ⟨⟨c₀, hc₀⟩, fun c₁ hc₁ c₂ hc₂ ↦
    Relation.ReflTransGen.trans (reflTransGen_canStep_symm (hstar c₁ hc₁)) (hstar c₂ hc₂)⟩

end PolysquareRegion

/-- The $1$-square unit square region $[0, 1]^2$ with no walls. -/
def unitSquareRegion : PolysquareRegion := ⟨{(0, 0)}, ∅, ∅⟩

lemma unitSquareRegion_def : unitSquareRegion = ⟨{(0, 0)}, ∅, ∅⟩ := rfl

@[simp, grind =] lemma unitSquareRegion_squares : unitSquareRegion.squares = {(0, 0)} := rfl

@[simp, grind =] lemma unitSquareRegion_horizWalls : unitSquareRegion.horizWalls = ∅ := rfl

@[simp, grind =] lemma unitSquareRegion_vertWalls : unitSquareRegion.vertWalls = ∅ := rfl

/-- `unitSquareRegion` is connected. -/
theorem isConnected_unitSquareRegion : unitSquareRegion.IsConnected := by
  refine PolysquareRegion.isConnected_of_star (c₀ := (0, 0)) (by decide) fun c hc ↦ ?_
  simp only [unitSquareRegion_squares, Finset.mem_singleton] at hc; subst hc
  exact Relation.ReflTransGen.refl

/-- The $3$-square L-shape polysquare region $\{(0, 0), (1, 0), (0, 1)\}$ with no walls. -/
def lShapeRegion : PolysquareRegion := ⟨{(0, 0), (1, 0), (0, 1)}, ∅, ∅⟩

lemma lShapeRegion_def : lShapeRegion = ⟨{(0, 0), (1, 0), (0, 1)}, ∅, ∅⟩ := rfl

@[simp, grind =] lemma lShapeRegion_squares : lShapeRegion.squares = {(0, 0), (1, 0), (0, 1)} := rfl

@[simp, grind =] lemma lShapeRegion_horizWalls : lShapeRegion.horizWalls = ∅ := rfl

@[simp, grind =] lemma lShapeRegion_vertWalls : lShapeRegion.vertWalls = ∅ := rfl

/-- `lShapeRegion` is connected. -/
theorem isConnected_lShapeRegion : lShapeRegion.IsConnected := by
  refine PolysquareRegion.isConnected_of_star (c₀ := (0, 0)) (by decide) fun c hc ↦ ?_
  simp only [lShapeRegion_squares, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl
  exacts [Relation.ReflTransGen.refl, Relation.ReflTransGen.single (by decide),
    Relation.ReflTransGen.single (by decide)]

/-- The $5$-square polysquare region $\{(0, 0), (1, 0), (2, 0), (0, 1), (1, 1)\}$ with no walls. -/
def fiveSquareRegion : PolysquareRegion := ⟨{(0, 0), (1, 0), (2, 0), (0, 1), (1, 1)}, ∅, ∅⟩

lemma fiveSquareRegion_def :
    fiveSquareRegion = ⟨{(0, 0), (1, 0), (2, 0), (0, 1), (1, 1)}, ∅, ∅⟩ := rfl

@[simp, grind =] lemma fiveSquareRegion_squares :
    fiveSquareRegion.squares = {(0, 0), (1, 0), (2, 0), (0, 1), (1, 1)} := rfl

@[simp, grind =] lemma fiveSquareRegion_horizWalls : fiveSquareRegion.horizWalls = ∅ := rfl

@[simp, grind =] lemma fiveSquareRegion_vertWalls : fiveSquareRegion.vertWalls = ∅ := rfl

/-- `fiveSquareRegion` is connected. -/
theorem isConnected_fiveSquareRegion : fiveSquareRegion.IsConnected := by
  refine PolysquareRegion.isConnected_of_star (c₀ := (0, 0)) (by decide) fun c hc ↦ ?_
  simp only [fiveSquareRegion_squares, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  exacts [Relation.ReflTransGen.refl, Relation.ReflTransGen.single (by decide),
    Relation.ReflTransGen.tail (Relation.ReflTransGen.single (b := (1, 0)) (by decide)) (by decide),
    Relation.ReflTransGen.single (by decide),
    Relation.ReflTransGen.tail (Relation.ReflTransGen.single (b := (1, 0)) (by decide)) (by decide)]

/-- The disconnected $2$-square region $\{(0, 0), (2, 0)\}$ with no shared edge. -/
def twoDisjointSquareRegion : PolysquareRegion := ⟨{(0, 0), (2, 0)}, ∅, ∅⟩

lemma twoDisjointSquareRegion_def : twoDisjointSquareRegion = ⟨{(0, 0), (2, 0)}, ∅, ∅⟩ := rfl

@[simp, grind =] lemma twoDisjointSquareRegion_squares :
    twoDisjointSquareRegion.squares = {(0, 0), (2, 0)} := rfl

@[simp, grind =] lemma twoDisjointSquareRegion_horizWalls :
    twoDisjointSquareRegion.horizWalls = ∅ := rfl

@[simp, grind =] lemma twoDisjointSquareRegion_vertWalls :
    twoDisjointSquareRegion.vertWalls = ∅ := rfl

/-- `twoDisjointSquareRegion` is not connected. -/
theorem not_isConnected_twoDisjointSquareRegion : ¬ twoDisjointSquareRegion.IsConnected := by
  intro hconn
  have hstay : ∀ c, Relation.ReflTransGen twoDisjointSquareRegion.CanStep (0, 0) c →
      c = (0, 0) := fun c hc ↦ by
    induction hc with
    | refl => rfl
    | tail _ hstep ih =>
      subst ih; have hmem := hstep.right_mem
      simp only [twoDisjointSquareRegion_squares, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      exacts [rfl, absurd hstep (by decide)]
  exact absurd (hstay (2, 0) (hconn.2 (0, 0) (by decide) (2, 0) (by decide))) (by decide)

end PolysquareRegions

namespace Origami

section StreetsAndLCM

variable {Sq : Type*}

/-- The horizontal street of a square $s$ in an origami $O$ (its $\sigma_a$-orbit). -/
def horizStreet (O : Origami Sq) (s : Sq) : Set Sq := O.σa.orbitSet s

lemma horizStreet_def (O : Origami Sq) (s : Sq) : O.horizStreet s = O.σa.orbitSet s := rfl

@[simp, grind =] lemma mem_horizStreet_iff (O : Origami Sq) (s t : Sq) :
    t ∈ O.horizStreet s ↔ O.σa.SameCycle s t := Iff.rfl

lemma mem_horizStreet_self (O : Origami Sq) (s : Sq) : s ∈ O.horizStreet s :=
  Equiv.Perm.SameCycle.refl O.σa s

/-- The vertical street of a square $s$ in an origami $O$ (its $\sigma_b$-orbit). -/
def vertStreet (O : Origami Sq) (s : Sq) : Set Sq := O.σb.orbitSet s

lemma vertStreet_def (O : Origami Sq) (s : Sq) : O.vertStreet s = O.σb.orbitSet s := rfl

@[simp, grind =] lemma mem_vertStreet_iff (O : Origami Sq) (s t : Sq) :
    t ∈ O.vertStreet s ↔ O.σb.SameCycle s t := Iff.rfl

lemma mem_vertStreet_self (O : Origami Sq) (s : Sq) : s ∈ O.vertStreet s :=
  Equiv.Perm.SameCycle.refl O.σb s

/-- The horizontal street length `Function.minimalPeriod O.σa s` of $s$ in $O$. -/
noncomputable def horizStreetLength (O : Origami Sq) (s : Sq) : ℕ :=
  Function.minimalPeriod O.σa s

lemma horizStreetLength_def (O : Origami Sq) (s : Sq) :
    O.horizStreetLength s = Function.minimalPeriod O.σa s := rfl

/-- The vertical street length `Function.minimalPeriod O.σb s` of $s$ in $O$. -/
noncomputable def vertStreetLength (O : Origami Sq) (s : Sq) : ℕ :=
  Function.minimalPeriod O.σb s

lemma vertStreetLength_def (O : Origami Sq) (s : Sq) :
    O.vertStreetLength s = Function.minimalPeriod O.σb s := rfl

lemma card_horizStreet_eq_horizStreetLength [Finite Sq] (O : Origami Sq) (s : Sq)
    [inst : Fintype (O.horizStreet s)] : Fintype.card (O.horizStreet s) = O.horizStreetLength s :=
  @Equiv.Perm.card_orbitSet_eq_minimalPeriod Sq inferInstance O.σa s inst

lemma card_vertStreet_eq_vertStreetLength [Finite Sq] (O : Origami Sq) (s : Sq)
    [inst : Fintype (O.vertStreet s)] : Fintype.card (O.vertStreet s) = O.vertStreetLength s :=
  @Equiv.Perm.card_orbitSet_eq_minimalPeriod Sq inferInstance O.σb s inst

lemma horizStreetLength_pos [Finite Sq] (O : Origami Sq) (s : Sq) : 0 < O.horizStreetLength s :=
  O.σa.orbitMinPeriod_pos_of_finite (O.σa.mkOrbitQuotient s)

lemma vertStreetLength_pos [Finite Sq] (O : Origami Sq) (s : Sq) : 0 < O.vertStreetLength s :=
  O.σb.orbitMinPeriod_pos_of_finite (O.σb.mkOrbitQuotient s)

@[simp, grind =] lemma horizStreetLength_trivial (s : Unit) : trivial.horizStreetLength s = 1 := by
  simp [horizStreetLength_def]

@[simp, grind =] lemma vertStreetLength_trivial (s : Unit) : trivial.vertStreetLength s = 1 := by
  simp [vertStreetLength_def]

/-- The street-LCM of an origami $O$ on a finite square type `Sq`: the lowest common multiple of
all horizontal and vertical street lengths across $s \in \mathrm{Sq}$. -/
noncomputable def streetLCM [Fintype Sq] (O : Origami Sq) : ℕ :=
  Nat.lcm ((Finset.univ : Finset Sq).lcm O.horizStreetLength)
    ((Finset.univ : Finset Sq).lcm O.vertStreetLength)

lemma streetLCM_def [Fintype Sq] (O : Origami Sq) :
    O.streetLCM =
      Nat.lcm ((Finset.univ : Finset Sq).lcm O.horizStreetLength)
        ((Finset.univ : Finset Sq).lcm O.vertStreetLength) := rfl

lemma horizStreetLength_dvd_streetLCM [Fintype Sq] (O : Origami Sq) (s : Sq) :
    O.horizStreetLength s ∣ O.streetLCM :=
  dvd_trans (Finset.dvd_lcm (Finset.mem_univ s)) (Nat.dvd_lcm_left _ _)

lemma vertStreetLength_dvd_streetLCM [Fintype Sq] (O : Origami Sq) (s : Sq) :
    O.vertStreetLength s ∣ O.streetLCM :=
  dvd_trans (Finset.dvd_lcm (Finset.mem_univ s)) (Nat.dvd_lcm_right _ _)

/-- On any finite square set, `O.streetLCM` is strictly positive. -/
theorem streetLCM_pos [Fintype Sq] (O : Origami Sq) : 0 < O.streetLCM := by
  refine Nat.lcm_pos ?_ ?_
  · rw [Nat.pos_iff_ne_zero, Finset.lcm_ne_zero_iff]
    exact fun s _ ↦ (O.horizStreetLength_pos s).ne'
  · rw [Nat.pos_iff_ne_zero, Finset.lcm_ne_zero_iff]
    exact fun s _ ↦ (O.vertStreetLength_pos s).ne'

/-- The street-LCM of `Origami.trivial` is $1$. -/
@[simp, grind =] theorem streetLCM_trivial : trivial.streetLCM = 1 := by simp [streetLCM_def]

end StreetsAndLCM

section MonodromyAndSymmetries

variable {Sq : Type*}

/-- The monodromy subgroup $\langle \sigma_a, \sigma_b \rangle$ equals
$\langle \sigma_b, \sigma_b \sigma_a \rangle$. -/
theorem monodromySubgroup_eq_closure_σb_mul (O : Origami Sq) :
    O.monodromySubgroup = Subgroup.closure {O.σb, O.σb * O.σa} := by
  rw [O.monodromySubgroup_def]
  apply le_antisymm <;> rw [Subgroup.closure_le] <;> rintro g (rfl | rfl)
  · have hmem : O.σb⁻¹ * (O.σb * O.σa) ∈ Subgroup.closure {O.σb, O.σb * O.σa} :=
      Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure (Set.mem_insert _ _)))
        (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    rwa [inv_mul_cancel_left] at hmem
  · exact Subgroup.subset_closure (Set.mem_insert _ _)
  · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  · exact Subgroup.mul_mem _
      (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      (Subgroup.subset_closure (Set.mem_insert _ _))

private lemma finset_inv_of_perm_invariant {α : Type*} (σ : Equiv.Perm α) {S : Finset α}
    (hS : ∀ x ∈ S, σ x ∈ S) : ∀ x ∈ S, σ⁻¹ x ∈ S := by
  have heq : S.map σ.toEmbedding = S := Finset.eq_of_subset_of_card_le
    (fun y hy ↦ by rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩; exact hS x hx) (by simp)
  intro x hx; rw [← heq] at hx; rcases Finset.mem_map.mp hx with ⟨y, hy, hyx⟩
  rwa [show σ⁻¹ x = y by rw [← hyx]; exact σ.symm_apply_apply y]

/-- On a connected finite origami, no proper nonempty `Finset Sq` is invariant under `O.σa` and
`O.σb`. -/
theorem IsConnected.not_invariant_proper_finset [Fintype Sq] {O : Origami Sq}
    (hconn : O.IsConnected) (S : Finset Sq) (h1 : S.Nonempty) (h2 : S.card < Fintype.card Sq)
    (ha : ∀ s ∈ S, O.σa s ∈ S) (hb : ∀ s ∈ S, O.σb s ∈ S) : False := by
  have hmon : ∀ g ∈ O.monodromySubgroup, ∀ s ∈ S, g s ∈ S := fun g hg ↦ by
    induction hg using Subgroup.closure_induction with
    | mem x hx => rcases hx with rfl | rfl; exacts [ha, hb]
    | one => exact fun s hs ↦ hs
    | mul x y _ _ ihx ihy => exact fun s hs ↦ ihx _ (ihy s hs)
    | inv x _ ihx => exact finset_inv_of_perm_invariant x ihx
  obtain ⟨s₀, hs₀⟩ := h1
  have huniv : S = Finset.univ := by
    ext s; simp only [Finset.mem_univ, iff_true]
    obtain ⟨g, hg, rfl⟩ := hconn.exists_monodromy_apply s₀ s
    exact hmon g hg s₀ hs₀
  rw [huniv, Finset.card_univ] at h2; exact lt_irrefl _ h2

/-- On a connected finite origami, no proper nonempty `Finset Sq` is invariant under `O.σb` and
`O.σb * O.σa`. -/
theorem IsConnected.not_invariant_proper_finset_σb_mul [Fintype Sq] {O : Origami Sq}
    (hconn : O.IsConnected) (S : Finset Sq) (h1 : S.Nonempty) (h2 : S.card < Fintype.card Sq)
    (hb : ∀ s ∈ S, O.σb s ∈ S) (hba : ∀ s ∈ S, (O.σb * O.σa) s ∈ S) : False :=
  hconn.not_invariant_proper_finset S h1 h2
    (fun s hs ↦ by simpa using finset_inv_of_perm_invariant O.σb hb _ (hba s hs)) hb

/-- On a connected finite origami, no proper nonempty `Finset Sq` is invariant under `O.σa⁻¹` and
`O.σb`. -/
theorem IsConnected.not_invariant_proper_finset_σa_inv [Fintype Sq] {O : Origami Sq}
    (hconn : O.IsConnected) (S : Finset Sq) (h1 : S.Nonempty) (h2 : S.card < Fintype.card Sq)
    (ha_inv : ∀ s ∈ S, O.σa⁻¹ s ∈ S) (hb : ∀ s ∈ S, O.σb s ∈ S) : False :=
  hconn.not_invariant_proper_finset S h1 h2
    (by simpa using finset_inv_of_perm_invariant O.σa⁻¹ ha_inv) hb

/-- The transposed origami $(\sigma_b, \sigma_a)$ swapping horizontal and vertical directions. -/
def transpose (O : Origami Sq) : Origami Sq := ⟨O.σb, O.σa⟩

lemma transpose_def (O : Origami Sq) : O.transpose = ⟨O.σb, O.σa⟩ := rfl

@[simp, grind =] lemma transpose_σa (O : Origami Sq) : O.transpose.σa = O.σb := rfl

@[simp, grind =] lemma transpose_σb (O : Origami Sq) : O.transpose.σb = O.σa := rfl

@[simp, grind =] lemma transpose_transpose (O : Origami Sq) : O.transpose.transpose = O := by
  ext <;> rfl

/-- The horizontally reflected origami $(\sigma_a^{-1}, \sigma_b)$. -/
def reflectHoriz (O : Origami Sq) : Origami Sq := ⟨O.σa⁻¹, O.σb⟩

lemma reflectHoriz_def (O : Origami Sq) : O.reflectHoriz = ⟨O.σa⁻¹, O.σb⟩ := rfl

@[simp, grind =] lemma reflectHoriz_σa (O : Origami Sq) : O.reflectHoriz.σa = O.σa⁻¹ := rfl

@[simp, grind =] lemma reflectHoriz_σb (O : Origami Sq) : O.reflectHoriz.σb = O.σb := rfl

@[simp, grind =] lemma reflectHoriz_reflectHoriz (O : Origami Sq) :
    O.reflectHoriz.reflectHoriz = O := by ext <;> simp [reflectHoriz_def]

/-- The vertically reflected origami $(\sigma_a, \sigma_b^{-1})$. -/
def reflectVert (O : Origami Sq) : Origami Sq := ⟨O.σa, O.σb⁻¹⟩

lemma reflectVert_def (O : Origami Sq) : O.reflectVert = ⟨O.σa, O.σb⁻¹⟩ := rfl

@[simp, grind =] lemma reflectVert_σa (O : Origami Sq) : O.reflectVert.σa = O.σa := rfl

@[simp, grind =] lemma reflectVert_σb (O : Origami Sq) : O.reflectVert.σb = O.σb⁻¹ := rfl

@[simp, grind =] lemma reflectVert_reflectVert (O : Origami Sq) :
    O.reflectVert.reflectVert = O := by ext <;> simp [reflectVert_def]

private lemma isPeriodicPt_perm_inv_iff (σ : Equiv.Perm Sq) (n : ℕ) (s : Sq) :
    Function.IsPeriodicPt (⇑(σ⁻¹)) n s ↔ Function.IsPeriodicPt (⇑σ) n s := by
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, inv_pow]
  constructor
  · intro h; have h1 := congrArg (⇑(σ ^ n)) h
    rwa [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, eq_comm] at h1
  · intro h; have h1 := congrArg (⇑((σ ^ n)⁻¹)) h
    rwa [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply, eq_comm] at h1

private lemma minimalPeriod_perm_inv (σ : Equiv.Perm Sq) (s : Sq) :
    Function.minimalPeriod (⇑(σ⁻¹)) s = Function.minimalPeriod (⇑σ) s := by
  by_cases h : s ∈ Function.periodicPts (⇑σ)
  · exact Nat.dvd_antisymm
      ((isPeriodicPt_perm_inv_iff σ _ s).mpr
        (Function.isPeriodicPt_minimalPeriod _ s)).minimalPeriod_dvd
      ((isPeriodicPt_perm_inv_iff σ _ s).mp
        (Function.isPeriodicPt_minimalPeriod _ s)).minimalPeriod_dvd
  · have hinv : s ∉ Function.periodicPts (⇑(σ⁻¹)) := fun ⟨n, hn, hper⟩ ↦
      h ⟨n, hn, (isPeriodicPt_perm_inv_iff σ n s).mp hper⟩
    rw [Function.minimalPeriod_eq_zero_of_notMem_periodicPts h,
      Function.minimalPeriod_eq_zero_of_notMem_periodicPts hinv]

@[simp, grind =] lemma monodromySubgroup_transpose (O : Origami Sq) :
    O.transpose.monodromySubgroup = O.monodromySubgroup := by
  rw [monodromySubgroup_def, monodromySubgroup_def, transpose_σa, transpose_σb, Set.pair_comm]

private lemma closure_inv_left {G : Type*} [Group G] (a b : G) :
    Subgroup.closure ({a⁻¹, b} : Set G) = Subgroup.closure ({a, b} : Set G) := by
  apply le_antisymm <;> rw [Subgroup.closure_le] <;> rintro g (hg | hg)
  · rw [hg]; exact Subgroup.inv_mem _ (Subgroup.subset_closure (Set.mem_insert _ _))
  · rw [hg]; exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  · rw [hg]
    have hmem : a⁻¹ ∈ Subgroup.closure ({a⁻¹, b} : Set G) :=
      Subgroup.subset_closure (Set.mem_insert _ _)
    simpa using Subgroup.inv_mem _ hmem
  · rw [hg]; exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))

@[simp, grind =] lemma monodromySubgroup_reflectHoriz (O : Origami Sq) :
    O.reflectHoriz.monodromySubgroup = O.monodromySubgroup :=
  closure_inv_left O.σa O.σb

@[simp, grind =] lemma monodromySubgroup_reflectVert (O : Origami Sq) :
    O.reflectVert.monodromySubgroup = O.monodromySubgroup := by
  rw [monodromySubgroup_def, monodromySubgroup_def, reflectVert_σa, reflectVert_σb,
    Set.pair_comm O.σa, Set.pair_comm O.σa, closure_inv_left]

private lemma isConnected_iff_of_monodromySubgroup_eq {O₁ O₂ : Origami Sq}
    (h : O₁.monodromySubgroup = O₂.monodromySubgroup) : O₁.IsConnected ↔ O₂.IsConnected := by
  rw [isConnected_iff, isConnected_iff, h]

/-- Transposing preserves `Origami.IsConnected`. -/
@[grind =] theorem isConnected_transpose_iff (O : Origami Sq) :
    O.transpose.IsConnected ↔ O.IsConnected :=
  isConnected_iff_of_monodromySubgroup_eq (monodromySubgroup_transpose O)

/-- Transposing a connected origami yields a connected origami. -/
theorem IsConnected.transpose {O : Origami Sq} (h : O.IsConnected) : O.transpose.IsConnected :=
  (isConnected_transpose_iff O).mpr h

/-- Horizontal reflection preserves `Origami.IsConnected`. -/
@[grind =] theorem isConnected_reflectHoriz_iff (O : Origami Sq) :
    O.reflectHoriz.IsConnected ↔ O.IsConnected :=
  isConnected_iff_of_monodromySubgroup_eq (monodromySubgroup_reflectHoriz O)

/-- Horizontally reflecting a connected origami yields a connected origami. -/
theorem IsConnected.reflectHoriz {O : Origami Sq} (h : O.IsConnected) :
    O.reflectHoriz.IsConnected := (isConnected_reflectHoriz_iff O).mpr h

/-- Vertical reflection preserves `Origami.IsConnected`. -/
@[grind =] theorem isConnected_reflectVert_iff (O : Origami Sq) :
    O.reflectVert.IsConnected ↔ O.IsConnected :=
  isConnected_iff_of_monodromySubgroup_eq (monodromySubgroup_reflectVert O)

/-- Vertically reflecting a connected origami yields a connected origami. -/
theorem IsConnected.reflectVert {O : Origami Sq} (h : O.IsConnected) :
    O.reflectVert.IsConnected := (isConnected_reflectVert_iff O).mpr h

/-- Transposing an origami preserves `O.streetLCM`. -/
@[simp, grind =] theorem streetLCM_transpose [Fintype Sq] (O : Origami Sq) :
    O.transpose.streetLCM = O.streetLCM := by
  rw [streetLCM_def, streetLCM_def]; exact Nat.lcm_comm _ _

/-- Horizontal reflection preserves `O.streetLCM`. -/
@[simp, grind =] theorem streetLCM_reflectHoriz [Fintype Sq] (O : Origami Sq) :
    O.reflectHoriz.streetLCM = O.streetLCM := by
  rw [streetLCM_def, streetLCM_def]; congr 1
  exact Finset.lcm_congr rfl fun s _ ↦ minimalPeriod_perm_inv O.σa s

/-- Vertical reflection preserves `O.streetLCM`. -/
@[simp, grind =] theorem streetLCM_reflectVert [Fintype Sq] (O : Origami Sq) :
    O.reflectVert.streetLCM = O.streetLCM := by
  rw [streetLCM_def, streetLCM_def]; congr 1
  exact Finset.lcm_congr rfl fun s _ ↦ minimalPeriod_perm_inv O.σb s

end MonodromyAndSymmetries

end Origami

section BoundaryGluing

namespace PolysquareRegion

/-- Equivalence relation of lying in the same maximal unblocked horizontal street of `R`. -/
def SameHorizStreet (R : PolysquareRegion) (c₁ c₂ : ℤ × ℤ) : Prop :=
  c₁.2 = c₂.2 ∧
    (∀ x ∈ Finset.Icc (min c₁.1 c₂.1) (max c₁.1 c₂.1), (x, c₁.2) ∈ R.squares) ∧
    (∀ x ∈ Finset.Ico (min c₁.1 c₂.1) (max c₁.1 c₂.1), (x, c₁.2) ∉ R.vertWalls)

/-- Decidability of `PolysquareRegion.SameHorizStreet`. -/
instance instDecidableSameHorizStreet (R : PolysquareRegion) (c₁ c₂ : ℤ × ℤ) :
    Decidable (R.SameHorizStreet c₁ c₂) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private lemma sameHorizStreet_refl {R : PolysquareRegion} {c : ℤ × ℤ} (hc : c ∈ R.squares) :
    R.SameHorizStreet c c := by
  refine ⟨rfl, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [min_self, max_self, Finset.Icc_self, Finset.mem_singleton] at hx; rwa [hx]
  · simp only [min_self, max_self, Finset.Ico_self, Finset.notMem_empty] at hx

private lemma sameHorizStreet_symm {R : PolysquareRegion} {c₁ c₂ : ℤ × ℤ}
    (h : R.SameHorizStreet c₁ c₂) : R.SameHorizStreet c₂ c₁ :=
  ⟨h.1.symm, fun x hx ↦ by rw [← h.1]; exact h.2.1 x (by simpa [min_comm, max_comm] using hx),
    fun x hx ↦ by rw [← h.1]; exact h.2.2 x (by simpa [min_comm, max_comm] using hx)⟩

private lemma sameHorizStreet_trans {R : PolysquareRegion} {c₁ c₂ c₃ : ℤ × ℤ}
    (h12 : R.SameHorizStreet c₁ c₂) (h23 : R.SameHorizStreet c₂ c₃) :
    R.SameHorizStreet c₁ c₃ := by
  refine ⟨h12.1.trans h23.1, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [Finset.mem_Icc] at hx
    rcases (by omega : (min c₁.1 c₂.1 ≤ x ∧ x ≤ max c₁.1 c₂.1) ∨
        (min c₂.1 c₃.1 ≤ x ∧ x ≤ max c₂.1 c₃.1)) with h1 | h2
    · exact h12.2.1 x (Finset.mem_Icc.mpr h1)
    · rw [h12.1]; exact h23.2.1 x (Finset.mem_Icc.mpr h2)
  · simp only [Finset.mem_Ico] at hx
    rcases (by omega : (min c₁.1 c₂.1 ≤ x ∧ x < max c₁.1 c₂.1) ∨
        (min c₂.1 c₃.1 ≤ x ∧ x < max c₂.1 c₃.1)) with h1 | h2
    · exact h12.2.2 x (Finset.mem_Ico.mpr h1)
    · rw [h12.1]; exact h23.2.2 x (Finset.mem_Ico.mpr h2)

private lemma sameHorizStreet_add_one {R : PolysquareRegion} {c : ℤ × ℤ} (h : R.CanStepHoriz c) :
    R.SameHorizStreet c (c.1 + 1, c.2) := by
  refine ⟨rfl, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [Finset.mem_Icc] at hx
    rcases (by omega : x = c.1 ∨ x = c.1 + 1) with rfl | rfl
    exacts [h.1, h.2.1]
  · simp only [Finset.mem_Ico] at hx; obtain rfl : x = c.1 := by omega
    exact h.2.2

private lemma sameHorizStreet_sub_one {R : PolysquareRegion} {c : ℤ × ℤ}
    (h : R.CanStepHoriz (c.1 - 1, c.2)) : R.SameHorizStreet c (c.1 - 1, c.2) := by
  have h1 := sameHorizStreet_add_one h
  rw [show ((c.1 - 1, c.2).1 + 1, (c.1 - 1, c.2).2) = c by ext <;> simp] at h1
  exact sameHorizStreet_symm h1

/-- The $x$-coordinates of the maximal unblocked horizontal street of $R$ containing $c$. -/
def horizStreetXs (R : PolysquareRegion) (c : ℤ × ℤ) : Finset ℤ :=
  (R.squares.filter (R.SameHorizStreet c)).image Prod.fst

lemma mem_horizStreetXs_iff {R : PolysquareRegion} {c : ℤ × ℤ} {x : ℤ} :
    x ∈ R.horizStreetXs c ↔ (x, c.2) ∈ R.squares ∧ R.SameHorizStreet c (x, c.2) := by
  simp only [horizStreetXs, Finset.mem_image, Finset.mem_filter]
  refine ⟨fun ⟨d, ⟨hdS, hdc⟩, h⟩ ↦ ?_, fun ⟨hxS, hxc⟩ ↦ ⟨(x, c.2), ⟨hxS, hxc⟩, rfl⟩⟩
  subst h; have hd : d = (d.1, c.2) := Prod.ext rfl hdc.1.symm; rw [← hd]; exact ⟨hdS, hdc⟩

lemma horizStreetXs_nonempty {R : PolysquareRegion} {c : ℤ × ℤ} (hc : c ∈ R.squares) :
    (R.horizStreetXs c).Nonempty := ⟨c.1, mem_horizStreetXs_iff.mpr ⟨hc, sameHorizStreet_refl hc⟩⟩

private lemma horizStreetXs_eq_of_sameHorizStreet {R : PolysquareRegion} {c₁ c₂ : ℤ × ℤ}
    (h : R.SameHorizStreet c₁ c₂) : R.horizStreetXs c₁ = R.horizStreetXs c₂ := by
  ext x; rw [mem_horizStreetXs_iff, mem_horizStreetXs_iff, h.1]
  exact ⟨fun ⟨hxS, h1⟩ ↦ ⟨hxS, sameHorizStreet_trans (sameHorizStreet_symm h) h1⟩,
    fun ⟨hxS, h2⟩ ↦ ⟨hxS, sameHorizStreet_trans h h2⟩⟩

/-- Leftmost $x$-coordinate of the maximal unblocked horizontal street of $R$ containing $c$. -/
def horizMinX (R : PolysquareRegion) (c : ℤ × ℤ) (hc : c ∈ R.squares) : ℤ :=
  (R.horizStreetXs c).min' (horizStreetXs_nonempty hc)

/-- Rightmost $x$-coordinate of the maximal unblocked horizontal street of $R$ containing $c$. -/
def horizMaxX (R : PolysquareRegion) (c : ℤ × ℤ) (hc : c ∈ R.squares) : ℤ :=
  (R.horizStreetXs c).max' (horizStreetXs_nonempty hc)

private lemma not_canStepHoriz_sub_one_horizMinX {R : PolysquareRegion} {c : ℤ × ℤ}
    (hc : c ∈ R.squares) : ¬ R.CanStepHoriz (R.horizMinX c hc - 1, c.2) := fun hstep ↦ by
  have hmin_same := (mem_horizStreetXs_iff.mp
    (Finset.min'_mem (R.horizStreetXs c) (horizStreetXs_nonempty hc))).2
  have hle := Finset.min'_le (R.horizStreetXs c) _ (mem_horizStreetXs_iff.mpr
    ⟨hstep.1, sameHorizStreet_trans hmin_same (sameHorizStreet_sub_one hstep)⟩)
  change R.horizMinX c hc ≤ R.horizMinX c hc - 1 at hle; omega

private lemma not_canStepHoriz_horizMaxX {R : PolysquareRegion} {c : ℤ × ℤ}
    (hc : c ∈ R.squares) : ¬ R.CanStepHoriz (R.horizMaxX c hc, c.2) := fun hstep ↦ by
  have hmax_same := (mem_horizStreetXs_iff.mp
    (Finset.max'_mem (R.horizStreetXs c) (horizStreetXs_nonempty hc))).2
  have hle := Finset.le_max' (R.horizStreetXs c) _ (mem_horizStreetXs_iff.mpr
    ⟨hstep.2.1, sameHorizStreet_trans hmax_same (sameHorizStreet_add_one hstep)⟩)
  change R.horizMaxX c hc + 1 ≤ R.horizMaxX c hc at hle; omega

private lemma horizMaxX_eq_of_not_canStepHoriz {R : PolysquareRegion} {c : ℤ × ℤ}
    (hc : c ∈ R.squares) (hnot : ¬ R.CanStepHoriz c) : R.horizMaxX c hc = c.1 := by
  apply le_antisymm
  · refine Finset.max'_le (R.horizStreetXs c) (horizStreetXs_nonempty hc) c.1 fun x hx ↦ ?_
    by_contra hlt; have hxc := (mem_horizStreetXs_iff.mp hx).2
    exact hnot ⟨hc, hxc.2.1 (c.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
      hxc.2.2 c.1 (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)⟩
  · exact Finset.le_max' (R.horizStreetXs c) c.1
      (mem_horizStreetXs_iff.mpr ⟨hc, sameHorizStreet_refl hc⟩)

private lemma horizMinX_eq_of_not_canStepHoriz_sub_one {R : PolysquareRegion} {c : ℤ × ℤ}
    (hc : c ∈ R.squares) (hnot : ¬ R.CanStepHoriz (c.1 - 1, c.2)) : R.horizMinX c hc = c.1 := by
  apply le_antisymm
  · exact Finset.min'_le (R.horizStreetXs c) c.1
      (mem_horizStreetXs_iff.mpr ⟨hc, sameHorizStreet_refl hc⟩)
  · refine Finset.le_min' (R.horizStreetXs c) (horizStreetXs_nonempty hc) c.1 fun x hx ↦ ?_
    by_contra hlt; have hxc := (mem_horizStreetXs_iff.mp hx).2
    have hmem2 : ((c.1 - 1, c.2).1 + 1, (c.1 - 1, c.2).2) ∈ R.squares := by
      rwa [show ((c.1 - 1, c.2).1 + 1, (c.1 - 1, c.2).2) = c by ext <;> simp]
    exact hnot ⟨hxc.2.1 (c.1 - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), hmem2,
      hxc.2.2 (c.1 - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)⟩

/-- Forward horizontal street step on `R.squares`. -/
def horizNextCell (R : PolysquareRegion) (c : R.squares) : R.squares :=
  if h : R.CanStepHoriz c.val then ⟨(c.val.1 + 1, c.val.2), h.2.1⟩
  else ⟨(R.horizMinX c.val c.property, c.val.2), (mem_horizStreetXs_iff.mp
    (Finset.min'_mem (R.horizStreetXs c.val) (horizStreetXs_nonempty c.property))).1⟩

/-- Backward horizontal street step on `R.squares`. -/
def horizPrevCell (R : PolysquareRegion) (c : R.squares) : R.squares :=
  if h : R.CanStepHoriz (c.val.1 - 1, c.val.2) then ⟨(c.val.1 - 1, c.val.2), h.1⟩
  else ⟨(R.horizMaxX c.val c.property, c.val.2), (mem_horizStreetXs_iff.mp
    (Finset.max'_mem (R.horizStreetXs c.val) (horizStreetXs_nonempty c.property))).1⟩

lemma horizPrevCell_horizNextCell (R : PolysquareRegion) (c : R.squares) :
    R.horizPrevCell (R.horizNextCell c) = c := by
  unfold horizNextCell; split_ifs with h
  · unfold horizPrevCell
    have hstep : R.CanStepHoriz (c.val.1 + 1 - 1, c.val.2) := by
      rwa [show (c.val.1 + 1 - 1, c.val.2) = c.val by ext <;> simp]
    simp only [hstep, ↓reduceDIte]; ext <;> simp
  · unfold horizPrevCell; simp only [not_canStepHoriz_sub_one_horizMinX c.property, ↓reduceDIte]
    have hmin := mem_horizStreetXs_iff.mp
      (Finset.min'_mem (R.horizStreetXs c.val) (horizStreetXs_nonempty c.property))
    have heq_xs : R.horizStreetXs (R.horizMinX c.val c.property, c.val.2) = R.horizStreetXs c.val :=
      horizStreetXs_eq_of_sameHorizStreet (sameHorizStreet_symm hmin.2)
    ext
    · change (R.horizStreetXs (R.horizMinX c.val c.property, c.val.2)).max'
        (horizStreetXs_nonempty hmin.1) = c.val.1
      simp only [heq_xs]; exact horizMaxX_eq_of_not_canStepHoriz c.property h
    · rfl

lemma horizNextCell_horizPrevCell (R : PolysquareRegion) (c : R.squares) :
    R.horizNextCell (R.horizPrevCell c) = c := by
  unfold horizPrevCell; split_ifs with h
  · unfold horizNextCell; simp only [h, ↓reduceDIte]; ext <;> simp
  · unfold horizNextCell; simp only [not_canStepHoriz_horizMaxX c.property, ↓reduceDIte]
    have hmax := mem_horizStreetXs_iff.mp
      (Finset.max'_mem (R.horizStreetXs c.val) (horizStreetXs_nonempty c.property))
    have heq_xs : R.horizStreetXs (R.horizMaxX c.val c.property, c.val.2) = R.horizStreetXs c.val :=
      horizStreetXs_eq_of_sameHorizStreet (sameHorizStreet_symm hmax.2)
    ext
    · change (R.horizStreetXs (R.horizMaxX c.val c.property, c.val.2)).min'
        (horizStreetXs_nonempty hmax.1) = c.val.1
      simp only [heq_xs]; exact horizMinX_eq_of_not_canStepHoriz_sub_one c.property h
    · rfl

/-- Horizontal street-gluing permutation on `R.squares`. -/
def horizStreetPerm (R : PolysquareRegion) : Equiv.Perm R.squares where
  toFun := R.horizNextCell
  invFun := R.horizPrevCell
  left_inv := R.horizPrevCell_horizNextCell
  right_inv := R.horizNextCell_horizPrevCell

/-- Coordinate-swapped finset $\{(j, i) \mid (i, j) \in S\}$. -/
def swapFinset (S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  S.map (Equiv.prodComm ℤ ℤ).toEmbedding

@[simp, grind =] lemma mem_swapFinset_iff {S : Finset (ℤ × ℤ)} {c : ℤ × ℤ} :
    c ∈ swapFinset S ↔ Prod.swap c ∈ S := by
  simp only [swapFinset, Finset.mem_map, Equiv.toEmbedding_apply, Equiv.prodComm_apply]
  exact ⟨fun ⟨d, hd, h⟩ ↦ by subst h; simpa using hd, fun hc ↦ ⟨Prod.swap c, hc, Prod.swap_swap c⟩⟩

/-- Transposed polysquare region obtained by swapping coordinates and wall sets. -/
def transpose (R : PolysquareRegion) : PolysquareRegion where
  squares := swapFinset R.squares
  horizWalls := swapFinset R.vertWalls
  vertWalls := swapFinset R.horizWalls

/-- Canonical coordinate-swap equivalence between `R.squares` and `R.transpose.squares`. -/
def transposeEquiv (R : PolysquareRegion) : R.squares ≃ R.transpose.squares where
  toFun c := ⟨Prod.swap c.val, mem_swapFinset_iff.mpr (by simp [c.property])⟩
  invFun c := ⟨Prod.swap c.val, mem_swapFinset_iff.mp c.property⟩
  left_inv c := by ext <;> rfl
  right_inv c := by ext <;> rfl

/-- Vertical street-gluing permutation on `R.squares`. -/
def vertStreetPerm (R : PolysquareRegion) : Equiv.Perm R.squares :=
  R.transposeEquiv.trans (R.transpose.horizStreetPerm.trans R.transposeEquiv.symm)

/-- Canonical boundary-gluing origami `R.toOrigami : Dynamics.Origami R.squares`. -/
def toOrigami (R : PolysquareRegion) : Origami R.squares where
  σa := R.horizStreetPerm
  σb := R.vertStreetPerm

lemma toOrigami_def (R : PolysquareRegion) :
    R.toOrigami = ⟨R.horizStreetPerm, R.vertStreetPerm⟩ := rfl

@[simp, grind =] lemma toOrigami_σa (R : PolysquareRegion) :
    R.toOrigami.σa = R.horizStreetPerm := rfl

@[simp, grind =] lemma toOrigami_σb (R : PolysquareRegion) :
    R.toOrigami.σb = R.vertStreetPerm := rfl

lemma toOrigami_σa_apply_of_canStepHoriz {R : PolysquareRegion} (c : R.squares)
    (h : R.CanStepHoriz c.val) : R.toOrigami.σa c = ⟨(c.val.1 + 1, c.val.2), h.2.1⟩ := by
  change R.horizNextCell c = _; simp only [horizNextCell, h, ↓reduceDIte]

lemma toOrigami_σb_apply_of_canStepVert {R : PolysquareRegion} (c : R.squares)
    (h : R.CanStepVert c.val) : R.toOrigami.σb c = ⟨(c.val.1, c.val.2 + 1), h.2.1⟩ := by
  have htr : R.transpose.CanStepHoriz (R.transposeEquiv c).val := by
    refine ⟨(R.transposeEquiv c).property, ?_, fun hw ↦ ?_⟩
    · change (c.val.2 + 1, c.val.1) ∈ swapFinset R.squares
      exact mem_swapFinset_iff.mpr (by simpa using h.2.1)
    · have hw' : Prod.swap (Prod.swap c.val) ∈ R.horizWalls := mem_swapFinset_iff.mp hw
      rw [Prod.swap_swap] at hw'; exact h.2.2 hw'
  have hstep := toOrigami_σa_apply_of_canStepHoriz (R.transposeEquiv c) htr
  change R.transposeEquiv.symm (R.transpose.toOrigami.σa (R.transposeEquiv c)) = _
  rw [hstep]; ext <;> rfl

lemma exists_monodromy_of_canStep {R : PolysquareRegion} {c₁ c₂ : R.squares}
    (h : R.CanStep c₁.val c₂.val) : ∃ g ∈ R.toOrigami.monodromySubgroup, g c₁ = c₂ := by
  rcases h with ⟨hstep, heq⟩ | ⟨hstep, heq⟩ | ⟨hstep, heq⟩ | ⟨hstep, heq⟩
  · refine ⟨R.toOrigami.σa, R.toOrigami.σa_mem_monodromySubgroup, ?_⟩
    rw [toOrigami_σa_apply_of_canStepHoriz c₁ hstep]; exact Subtype.ext heq.symm
  · refine ⟨R.toOrigami.σa⁻¹, R.toOrigami.σa_inv_mem_monodromySubgroup, ?_⟩
    have hact : R.toOrigami.σa c₂ = c₁ := by
      rw [toOrigami_σa_apply_of_canStepHoriz c₂ hstep]; exact Subtype.ext heq.symm
    rw [← hact]; exact R.toOrigami.σa.symm_apply_apply c₂
  · refine ⟨R.toOrigami.σb, R.toOrigami.σb_mem_monodromySubgroup, ?_⟩
    rw [toOrigami_σb_apply_of_canStepVert c₁ hstep]; exact Subtype.ext heq.symm
  · refine ⟨R.toOrigami.σb⁻¹, R.toOrigami.σb_inv_mem_monodromySubgroup, ?_⟩
    have hact : R.toOrigami.σb c₂ = c₁ := by
      rw [toOrigami_σb_apply_of_canStepVert c₂ hstep]; exact Subtype.ext heq.symm
    rw [← hact]; exact R.toOrigami.σb.symm_apply_apply c₂

/-- Canonical boundary gluing preserves connectedness: if `R` is a connected `PolysquareRegion`,
then `R.toOrigami` is a connected `Dynamics.Origami`. -/
theorem IsConnected.isConnected_toOrigami {R : PolysquareRegion} (hR : R.IsConnected) :
    R.toOrigami.IsConnected := by
  obtain ⟨c₀, hc₀⟩ := hR.nonempty
  refine ⟨⟨⟨c₀, hc₀⟩⟩, ⟨fun s₁ s₂ ↦ ?_⟩⟩
  have hlift : ∀ a b : ℤ × ℤ, Relation.ReflTransGen R.CanStep a b →
      ∀ (ha : a ∈ R.squares) (hb : b ∈ R.squares),
        ∃ g ∈ R.toOrigami.monodromySubgroup, g ⟨a, ha⟩ = ⟨b, hb⟩ := fun a b hab ↦ by
    induction hab with
    | refl => intro ha _; exact ⟨1, Subgroup.one_mem _, rfl⟩
    | tail _ hstep ih =>
      intro ha hb
      obtain ⟨g₁, hg₁, hact₁⟩ := ih ha hstep.left_mem
      obtain ⟨g₂, hg₂, hact₂⟩ := exists_monodromy_of_canStep (c₁ := ⟨_, hstep.left_mem⟩)
        (c₂ := ⟨_, hb⟩) hstep
      exact ⟨g₂ * g₁, Subgroup.mul_mem _ hg₂ hg₁, by simp [hact₁, hact₂]⟩
  obtain ⟨g, hg, hgs⟩ :=
      hlift s₁.val s₂.val (hR.2 s₁.val s₁.property s₂.val s₂.property) s₁.property s₂.property
  exact ⟨⟨g, hg⟩, hgs⟩

end PolysquareRegion

/-- `unitSquareRegion.toOrigami` is connected. -/
theorem isConnected_unitSquareRegion_toOrigami : unitSquareRegion.toOrigami.IsConnected :=
  isConnected_unitSquareRegion.isConnected_toOrigami

/-- `unitSquareRegion.toOrigami` has street-LCM $1$. -/
@[simp, grind =] theorem streetLCM_unitSquareRegion_toOrigami :
    unitSquareRegion.toOrigami.streetLCM = 1 := by
  let s₀ : unitSquareRegion.squares := ⟨(0, 0), by decide⟩
  have huniv : (Finset.univ : Finset unitSquareRegion.squares) = {s₀} := by
    ext s; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subtype.ext (Finset.mem_singleton.mp s.property)
  have hhl : unitSquareRegion.toOrigami.horizStreetLength s₀ = 1 :=
    Function.minimalPeriod_eq_one_iff_isFixedPt.mpr
      (Subtype.ext (Finset.mem_singleton.mp (unitSquareRegion.toOrigami.σa s₀).property))
  have hvl : unitSquareRegion.toOrigami.vertStreetLength s₀ = 1 :=
    Function.minimalPeriod_eq_one_iff_isFixedPt.mpr
      (Subtype.ext (Finset.mem_singleton.mp (unitSquareRegion.toOrigami.σb s₀).property))
  simp only [Origami.streetLCM_def, huniv, Finset.lcm_singleton, hhl, hvl]; decide

/-- `lShapeRegion.toOrigami` is connected. -/
theorem isConnected_lShapeRegion_toOrigami : lShapeRegion.toOrigami.IsConnected :=
  isConnected_lShapeRegion.isConnected_toOrigami

private abbrev lSq0 : lShapeRegion.squares := ⟨(0, 0), by decide⟩

private abbrev lSq1 : lShapeRegion.squares := ⟨(1, 0), by decide⟩

private abbrev lSq2 : lShapeRegion.squares := ⟨(0, 1), by decide⟩

private lemma lShape_cases (s : lShapeRegion.squares) : s = lSq0 ∨ s = lSq1 ∨ s = lSq2 := by
  rcases s with ⟨c, hc⟩
  simp only [lShapeRegion_squares, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl
  exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]

private lemma minimalPeriod_two_of_swap {α : Type*} (σ : Equiv.Perm α) {x y : α}
    (hxy : x ≠ y) (h1 : σ x = y) (h2 : σ y = x) : Function.minimalPeriod (⇑σ) x = 2 := by
  have hper : Function.IsPeriodicPt (⇑σ) 2 x := by change σ (σ x) = x; rw [h1, h2]
  have hpos := Function.minimalPeriod_pos_of_mem_periodicPts ⟨2, by omega, hper⟩
  have hne1 : Function.minimalPeriod (⇑σ) x ≠ 1 := fun h ↦
    hxy (h1.symm.trans (Function.minimalPeriod_eq_one_iff_isFixedPt.mp h)).symm
  have hle := Nat.le_of_dvd (by omega) hper.minimalPeriod_dvd
  omega

/-- `lShapeRegion.toOrigami` has street-LCM $2$. -/
@[simp, grind =] theorem streetLCM_lShapeRegion_toOrigami :
    lShapeRegion.toOrigami.streetLCM = 2 := by
  have hhl0 : lShapeRegion.toOrigami.horizStreetLength lSq0 = 2 :=
    minimalPeriod_two_of_swap lShapeRegion.toOrigami.σa (y := lSq1)
      (by decide) (by decide) (by decide)
  have hhl1 : lShapeRegion.toOrigami.horizStreetLength lSq1 = 2 :=
    minimalPeriod_two_of_swap lShapeRegion.toOrigami.σa (y := lSq0)
      (by decide) (by decide) (by decide)
  have hhl2 : lShapeRegion.toOrigami.horizStreetLength lSq2 = 1 :=
    Function.minimalPeriod_eq_one_iff_isFixedPt.mpr (by decide)
  have hvl0 : lShapeRegion.toOrigami.vertStreetLength lSq0 = 2 :=
    minimalPeriod_two_of_swap lShapeRegion.toOrigami.σb (y := lSq2)
      (by decide) (by decide) (by decide)
  have hvl1 : lShapeRegion.toOrigami.vertStreetLength lSq1 = 1 :=
    Function.minimalPeriod_eq_one_iff_isFixedPt.mpr (by decide)
  have hvl2 : lShapeRegion.toOrigami.vertStreetLength lSq2 = 2 :=
    minimalPeriod_two_of_swap lShapeRegion.toOrigami.σb (y := lSq0)
      (by decide) (by decide) (by decide)
  have huniv : (Finset.univ : Finset lShapeRegion.squares) = {lSq0, lSq1, lSq2} := by
    ext s; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact lShape_cases s
  simp only [Origami.streetLCM_def, huniv, Finset.lcm_insert, Finset.lcm_singleton,
    hhl0, hhl1, hhl2, hvl0, hvl1, hvl2]; decide

/-- `lShapeRegion.toOrigami` has exactly $1$ vertex. -/
@[simp, grind =] theorem card_vertices_lShapeRegion_toOrigami :
    Fintype.card lShapeRegion.toOrigami.Vertices = 1 := by
  have hc0 : lShapeRegion.toOrigami.cornerPerm lSq0 = lSq1 := by decide
  have hc1 : lShapeRegion.toOrigami.cornerPerm lSq1 = lSq2 := by decide
  have hsub : Subsingleton lShapeRegion.toOrigami.Vertices := ⟨fun v₁ v₂ ↦ by
    obtain ⟨s₁, rfl⟩ := lShapeRegion.toOrigami.vertexMk_surjective v₁
    obtain ⟨s₂, rfl⟩ := lShapeRegion.toOrigami.vertexMk_surjective v₂
    have hto0 : ∀ s : lShapeRegion.squares,
        lShapeRegion.toOrigami.vertexMk s = lShapeRegion.toOrigami.vertexMk lSq0 := fun s ↦ by
      rcases lShape_cases s with rfl | rfl | rfl
      · rfl
      · rw [← hc0, Origami.vertexMk_cornerPerm_apply]
      · rw [← hc1, Origami.vertexMk_cornerPerm_apply, ← hc0, Origami.vertexMk_cornerPerm_apply]
    rw [hto0 s₁, hto0 s₂]⟩
  exact Fintype.card_eq_one_iff.mpr
    ⟨lShapeRegion.toOrigami.vertexMk lSq0, fun v ↦ Subsingleton.elim v _⟩

/-- `lShapeRegion.toOrigami` has topological genus $2$. -/
@[simp, grind =] theorem genus_lShapeRegion_toOrigami : lShapeRegion.toOrigami.genus = 2 := by
  have : Nonempty lShapeRegion.squares := ⟨lSq0⟩
  rw [Origami.genus_of_nonempty, card_vertices_lShapeRegion_toOrigami, Fintype.card_coe]; decide

end BoundaryGluing

end Dynamics
