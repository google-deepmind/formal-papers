module

public import PaperLib.Combinatorics.ImpartialGame.Remoteness

import Batteries.Data.Nat.Bitwise

/-!
# Three-Dimensional Monotone-Profile Chocolate-Bar Games

This module develops the combinatorial game theory of three-dimensional chocolate-bar games with
monotone ceiling profiles on `Digraph`, together with general P/N-position transfer on
forward-closed induced subdigraphs, an explicit digraph isomorphism between the coordinate move
model and the geometric cell-cutting model, the flat (`y = 0`) two-pile Nim characterization, and
canonical `Prop` formulations of the open conjectures of Miyadera, Manabe, and Nakamura (2022).

1. **Forward-closed induced subdigraph P/N transfer**:
   - `Digraph.Induce.wellFounded_flip`: reverse-move well-foundedness passes to every induced
     subdigraph `G.induce S`;
   - `Digraph.Induce.isPPosition_iff` and `Digraph.Induce.isNPosition_iff`: on a forward-closed
     vertex subset `S`, P-positions and N-positions of `G.induce S` agree with those of `G`.
2. **2D monotone ceilings and geometric 3D chocolate bars**:
   - `Digraph.IsMonotoneCeiling`, `Digraph.isMonotoneCeiling_iff_monotone_uncurry`,
     `Digraph.IsMonotoneCeiling.add_div`, and `Digraph.IsMonotoneCeiling.const`;
   - `Digraph.chocolateBarCells` (`CB(f, x, y, z)` as a `Finset (ℕ × ℕ × ℕ)` with bitter corner
     `(0, 0, 0)`), column cardinality `Digraph.card_filter_chocolateBarCells_column`, height
     truncation `Digraph.IsMonotoneCeiling.chocolateBarCells_eq_min`, and coordinate injectivity on
     valid triples `Digraph.IsMonotoneCeiling.chocolateBarCells_eq_iff`;
   - `Digraph.chocolateBarGeomDigraph` on `Finset (ℕ × ℕ × ℕ)` via strict planar groove cuts,
     together with `Digraph.chocolateBarGeomDigraph_wellFounded_flip`,
     `Digraph.chocolateBarGeomDigraph_isOutLocallyFinite`,
     `Digraph.chocolateBarGeomDigraph_isSink_singleton_zero`, and forward-closure
     `Digraph.chocolateBarCells_mem_of_geom_adj`.
3. **Coordinate move digraph and geometric isomorphism**:
   - `Digraph.chocolateBarMoveSet` and `Digraph.chocolateBarDigraph` on `ℕ × ℕ × ℕ`, with
     `Digraph.chocolateBarDigraph_wellFounded_flip`,
     `Digraph.chocolateBarDigraph_isOutLocallyFinite`, `Digraph.chocolateBarDigraph_isSink_iff`,
     valid-domain forward-closure `Digraph.IsMonotoneCeiling.valid_of_adj`, and horizontal
     reflection symmetry `Digraph.chocolateBarDigraphSwapIso`;
   - `Digraph.chocolateBarValidIsoGeom`: explicit computable `Digraph.Iso` between the valid
     coordinate subdigraph `(chocolateBarDigraph f).induce {p | p.2.1 ≤ f p.1 p.2.2}` and the
     reachable bar subdigraph `chocolateBarGeomDigraph.induce {B | ∃ x y z, B = ...}`, yielding
     `Digraph.IsMonotoneCeiling.geom_isPPosition_iff_of_le` and
     `Digraph.IsMonotoneCeiling.geom_isPPosition_iff`.
4. **Flat (`y = 0`) Nim characterization and canonical open conjectures**:
   - `Digraph.chocolateBar_zero_height_isPPosition_iff` and
     `Digraph.chocolateBar_zero_height_isPPosition_iff_xor`;
   - non-truncation exponent guards `Digraph.two_pow_le_two_pow_even_slope` and
     `Digraph.one_le_two_pow_even_slope`, and the canonical open conjecture `Prop` definitions
     `Digraph.ManabeEvenSlopeConjecture` and `Digraph.ChocolateBarModFourOneConjecture` with
     conditional geometric corollaries `Digraph.ManabeEvenSlopeConjecture.geom_isPPosition_iff` and
     `Digraph.ChocolateBarModFourOneConjecture.geom_isPPosition_iff`, plus a concrete 3D benchmark
     witness `Digraph.chocolateBar_slope_three_pn_witness`.

## Main declarations

- `Digraph.Induce.wellFounded_flip`, `Digraph.Induce.isPPosition_iff`,
  `Digraph.Induce.isNPosition_iff`
- `Digraph.IsMonotoneCeiling`, `Digraph.isMonotoneCeiling_iff_monotone_uncurry`,
  `Digraph.IsMonotoneCeiling.add_div`, `Digraph.IsMonotoneCeiling.const`
- `Digraph.chocolateBarCells`, `Digraph.card_filter_chocolateBarCells_column`,
  `Digraph.IsMonotoneCeiling.chocolateBarCells_eq_min`,
  `Digraph.IsMonotoneCeiling.chocolateBarCells_eq_iff`
- `Digraph.chocolateBarGeomDigraph`, `Digraph.chocolateBarGeomDigraph_wellFounded_flip`,
  `Digraph.chocolateBarGeomDigraph_isOutLocallyFinite`,
  `Digraph.chocolateBarGeomDigraph_isSink_singleton_zero`,
  `Digraph.chocolateBarCells_mem_of_geom_adj`
- `Digraph.chocolateBarMoveSet`, `Digraph.chocolateBarDigraph`,
  `Digraph.chocolateBarDigraph_wellFounded_flip`,
  `Digraph.chocolateBarDigraph_isOutLocallyFinite`, `Digraph.chocolateBarDigraph_isSink_iff`,
  `Digraph.IsMonotoneCeiling.valid_of_adj`, `Digraph.chocolateBarDigraphSwapIso`
- `Digraph.chocolateBarValidIsoGeom`, `Digraph.IsMonotoneCeiling.geom_isPPosition_iff_of_le`,
  `Digraph.IsMonotoneCeiling.geom_isPPosition_iff`
- `Digraph.chocolateBar_zero_height_isPPosition_iff`,
  `Digraph.chocolateBar_zero_height_isPPosition_iff_xor`,
  `Digraph.two_pow_le_two_pow_even_slope`, `Digraph.one_le_two_pow_even_slope`,
  `Digraph.ManabeEvenSlopeConjecture`, `Digraph.ChocolateBarModFourOneConjecture`,
  `Digraph.chocolateBar_slope_three_pn_witness`
-/

@[expose] public section

open Function Relation

namespace Digraph

section InducedSubdigraphPN
variable {V : Type*}

/-- If `flip G.Adj` is well-founded, then `flip (G.induce S).Adj` is well-founded on every vertex
subset `S : Set V`. -/
theorem Induce.wellFounded_flip {G : Digraph V} (hwf : WellFounded (flip G.Adj)) (S : Set V) :
    WellFounded (flip (G.induce S).Adj) :=
  Subrelation.wf (r := InvImage (flip G.Adj) Subtype.val) (fun {_ _} h ↦ induce_adj.mp h)
    (InvImage.wf Subtype.val hwf)

/-- On a forward-closed vertex subset `S` (`s ∈ S → G.Adj s t → t ∈ S`), a vertex `x : S` is a
P-position of `G.induce S` if and only if `x.1` is a P-position of `G`. -/
theorem Induce.isPPosition_iff {G : Digraph V} (hwf : WellFounded (flip G.Adj)) {S : Set V}
    (hS : ∀ ⦃s t : V⦄, s ∈ S → G.Adj s t → t ∈ S)
    (hwfS : WellFounded (flip (G.induce S).Adj)) (x : S) :
    (G.induce S).IsPPosition hwfS x ↔ G.IsPPosition hwf x.val := by
  induction x using hwfS.induction with
  | h x ih =>
    rw [Digraph.isPPosition_iff, Digraph.isPPosition_iff]
    constructor
    · intro hx t hxt
      have htS : t ∈ S := hS x.property hxt
      exact (ih ⟨t, htS⟩ (induce_adj.mpr hxt)).not.mp (hx ⟨t, htS⟩ (induce_adj.mpr hxt))
    · intro hx y hxy
      exact (ih y hxy).not.mpr (hx y.val (induce_adj.mp hxy))

/-- On a forward-closed vertex subset `S`, a vertex `x : S` is an N-position of `G.induce S` if
and only if `x.1` is an N-position of `G`. -/
theorem Induce.isNPosition_iff {G : Digraph V} (hwf : WellFounded (flip G.Adj)) {S : Set V}
    (hS : ∀ ⦃s t : V⦄, s ∈ S → G.Adj s t → t ∈ S)
    (hwfS : WellFounded (flip (G.induce S).Adj)) (x : S) :
    (G.induce S).IsNPosition hwfS x ↔ G.IsNPosition hwf x.val := by
  rw [isNPosition_iff_not_isPPosition, isNPosition_iff_not_isPPosition,
    Induce.isPPosition_iff hwf hS hwfS x]

end InducedSubdigraphPN

section MonotoneCeilingAndCells

/-- A two-variable function `f : ℕ → ℕ → ℕ` is a **monotone ceiling** if `u ≤ x` and `v ≤ z` imply
`f u v ≤ f x z`. -/
def IsMonotoneCeiling (f : ℕ → ℕ → ℕ) : Prop :=
  ∀ ⦃u v x z : ℕ⦄, u ≤ x → v ≤ z → f u v ≤ f x z

/-- Definitional unfolding of `Digraph.IsMonotoneCeiling`. -/
lemma isMonotoneCeiling_def (f : ℕ → ℕ → ℕ) :
    IsMonotoneCeiling f = ∀ ⦃u v x z : ℕ⦄, u ≤ x → v ≤ z → f u v ≤ f x z := rfl

@[simp, grind =] theorem isMonotoneCeiling_iff {f : ℕ → ℕ → ℕ} :
    IsMonotoneCeiling f ↔ ∀ ⦃u v x z : ℕ⦄, u ≤ x → v ≤ z → f u v ≤ f x z := .rfl

/-- `IsMonotoneCeiling f` is equivalent to `Monotone (Function.uncurry f)` on `ℕ × ℕ`. -/
theorem isMonotoneCeiling_iff_monotone_uncurry {f : ℕ → ℕ → ℕ} :
    IsMonotoneCeiling f ↔ Monotone (Function.uncurry f) :=
  ⟨fun hf ⟨_, _⟩ ⟨_, _⟩ h ↦ hf h.1 h.2,
    fun hf u v x z hux hvz ↦ hf (a := (u, v)) (b := (x, z)) ⟨hux, hvz⟩⟩

/-- For every `k : ℕ`, the linear floor ceiling `fun x z ↦ (x + z) / k` is monotone. -/
theorem IsMonotoneCeiling.add_div (k : ℕ) : IsMonotoneCeiling (fun x z ↦ (x + z) / k) :=
  fun _ _ _ _ hux hvz ↦ Nat.div_le_div_right (Nat.add_le_add hux hvz)

/-- Every constant ceiling `fun _ _ ↦ c` is monotone. -/
theorem IsMonotoneCeiling.const (c : ℕ) : IsMonotoneCeiling (fun _ _ ↦ c) :=
  fun _ _ _ _ _ _ ↦ le_rfl

/-- The finite set of unit-cube cells `(a, b, c) ∈ {0, …, x} × {0, …, y} × {0, …, z}` with
`b ≤ f a c` forming the three-dimensional chocolate bar `CB(f, x, y, z)`, with bitter corner cell
`(0, 0, 0)`. -/
def chocolateBarCells (f : ℕ → ℕ → ℕ) (x y z : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Iic x ×ˢ (Finset.Iic y ×ˢ Finset.Iic z)).filter fun p ↦ p.2.1 ≤ f p.1 p.2.2

/-- Definitional unfolding of `Digraph.chocolateBarCells`. -/
lemma chocolateBarCells_def (f : ℕ → ℕ → ℕ) (x y z : ℕ) :
    chocolateBarCells f x y z =
      (Finset.Iic x ×ˢ (Finset.Iic y ×ˢ Finset.Iic z)).filter fun p ↦ p.2.1 ≤ f p.1 p.2.2 := rfl

@[simp, grind =] theorem mem_chocolateBarCells {f : ℕ → ℕ → ℕ} {x y z : ℕ} {p : ℕ × ℕ × ℕ} :
    p ∈ chocolateBarCells f x y z ↔ p.1 ≤ x ∧ p.2.2 ≤ z ∧ p.2.1 ≤ min (f p.1 p.2.2) y := by
  simp only [chocolateBarCells, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic,
    Nat.le_min]
  tauto

/-- The bitter corner cell `(0, 0, 0)` belongs to every chocolate bar `chocolateBarCells f x y z`.
-/
theorem zero_mem_chocolateBarCells (f : ℕ → ℕ → ℕ) (x y z : ℕ) :
    (0, 0, 0) ∈ chocolateBarCells f x y z := by
  simp

/-- Every chocolate bar `chocolateBarCells f x y z` is nonempty. -/
theorem chocolateBarCells_nonempty (f : ℕ → ℕ → ℕ) (x y z : ℕ) :
    (chocolateBarCells f x y z).Nonempty :=
  ⟨(0, 0, 0), zero_mem_chocolateBarCells f x y z⟩

/-- For every ceiling profile `f`, the degenerate chocolate bar `chocolateBarCells f 0 0 0`
consists solely of the bitter corner cell `{(0, 0, 0)}`. -/
@[simp, grind =] theorem chocolateBarCells_zero_zero_zero (f : ℕ → ℕ → ℕ) :
    chocolateBarCells f 0 0 0 = {(0, 0, 0)} := by
  ext ⟨a, b, c⟩
  simp only [mem_chocolateBarCells, nonpos_iff_eq_zero, Nat.min_zero, Finset.mem_singleton,
    Prod.mk.injEq]
  tauto

/-- The vertical column of `chocolateBarCells f x y z` above any base coordinate `(u, w)` with
`u ≤ x` and `w ≤ z` has cardinality `min (f u w) y + 1`. -/
theorem card_filter_chocolateBarCells_column {f : ℕ → ℕ → ℕ} {x y z u w : ℕ}
    (hu : u ≤ x) (hw : w ≤ z) :
    ((chocolateBarCells f x y z).filter fun p ↦ p.1 = u ∧ p.2.2 = w).card =
      min (f u w) y + 1 := by
  have heq :
      ((chocolateBarCells f x y z).filter fun p ↦ p.1 = u ∧ p.2.2 = w) =
        (Finset.Iic (min (f u w) y)).map
          ⟨fun b ↦ (u, b, w), fun _ _ h ↦ (Prod.mk.inj ((Prod.mk.inj h).2)).1⟩ := by
    ext ⟨a, b, c⟩
    simp only [Finset.mem_filter, mem_chocolateBarCells, Finset.mem_map, Finset.mem_Iic]
    constructor
    · rintro ⟨⟨_, _, hb⟩, rfl, rfl⟩
      exact ⟨b, hb, rfl⟩
    · rintro ⟨b', hb', h⟩
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ h
      exact ⟨⟨hu, hw, hb'⟩, rfl, rfl⟩
  rw [heq, Finset.card_map, Nat.card_Iic]

/-- Under a monotone ceiling `f`, truncating `y` to `min (f x z) y` leaves the cell set
`chocolateBarCells f x y z` unchanged. -/
theorem IsMonotoneCeiling.chocolateBarCells_eq_min {f : ℕ → ℕ → ℕ} (hf : IsMonotoneCeiling f)
    (x y z : ℕ) :
    chocolateBarCells f x y z = chocolateBarCells f x (min (f x z) y) z := by
  ext p
  simp only [mem_chocolateBarCells]
  refine ⟨fun ⟨hx, hz, hy⟩ ↦ ⟨hx, hz, ?_⟩, fun ⟨hx, hz, hy⟩ ↦ ⟨hx, hz, ?_⟩⟩
  · have hfp : f p.1 p.2.2 ≤ f x z := hf hx hz
    omega
  · omega

/-- On valid coordinate triples (`y₁ ≤ f x₁ z₁` and `y₂ ≤ f x₂ z₂`), two chocolate bars have equal
cell sets if and only if their coordinate triples coincide. -/
theorem IsMonotoneCeiling.chocolateBarCells_eq_iff {f : ℕ → ℕ → ℕ} {x₁ y₁ z₁ x₂ y₂ z₂ : ℕ}
    (hy₁ : y₁ ≤ f x₁ z₁) (hy₂ : y₂ ≤ f x₂ z₂) :
    chocolateBarCells f x₁ y₁ z₁ = chocolateBarCells f x₂ y₂ z₂ ↔
      x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, hy, hz⟩ ↦ by subst hx hy hz; rfl⟩
  have hm₁ : (x₁, y₁, z₁) ∈ chocolateBarCells f x₂ y₂ z₂ := by
    rw [← h, mem_chocolateBarCells]
    exact ⟨le_rfl, le_rfl, le_min hy₁ le_rfl⟩
  have hm₂ : (x₂, y₂, z₂) ∈ chocolateBarCells f x₁ y₁ z₁ := by
    rw [h, mem_chocolateBarCells]
    exact ⟨le_rfl, le_rfl, le_min hy₂ le_rfl⟩
  rw [mem_chocolateBarCells] at hm₁ hm₂
  dsimp only at hm₁ hm₂
  omega

private lemma filter_fst_chocolateBarCells (f : ℕ → ℕ → ℕ) (x y z u : ℕ) :
    (chocolateBarCells f x y z).filter (fun p ↦ p.1 ≤ u) =
      chocolateBarCells f (min u x) y z := by
  ext p
  simp only [Finset.mem_filter, mem_chocolateBarCells, Nat.le_min]
  tauto

private lemma filter_snd_chocolateBarCells (f : ℕ → ℕ → ℕ) (x y z v : ℕ) :
    (chocolateBarCells f x y z).filter (fun p ↦ p.2.1 ≤ v) =
      chocolateBarCells f x (min v y) z := by
  ext p
  simp only [Finset.mem_filter, mem_chocolateBarCells, Nat.le_min]
  tauto

private lemma filter_thd_chocolateBarCells (f : ℕ → ℕ → ℕ) (x y z w : ℕ) :
    (chocolateBarCells f x y z).filter (fun p ↦ p.2.2 ≤ w) =
      chocolateBarCells f x y (min w z) := by
  ext p
  simp only [Finset.mem_filter, mem_chocolateBarCells, Nat.le_min]
  tauto

private lemma sup_fst_chocolateBarCells (f : ℕ → ℕ → ℕ) (x y z : ℕ) :
    (chocolateBarCells f x y z).sup Prod.fst = x := by
  refine le_antisymm (Finset.sup_le fun p hp ↦ (mem_chocolateBarCells.mp hp).1) ?_
  have hmem : (x, 0, 0) ∈ chocolateBarCells f x y z := by simp
  exact Finset.le_sup (f := Prod.fst) hmem

private lemma sup_snd_chocolateBarCells {f : ℕ → ℕ → ℕ} (hf : IsMonotoneCeiling f) (x y z : ℕ) :
    (chocolateBarCells f x y z).sup (fun p ↦ p.2.1) = min (f x z) y := by
  refine le_antisymm (Finset.sup_le fun p hp ↦ ?_) ?_
  · obtain ⟨hx, hz, hy⟩ := mem_chocolateBarCells.mp hp
    have hfp : f p.1 p.2.2 ≤ f x z := hf hx hz
    omega
  · have hmem : (x, min (f x z) y, z) ∈ chocolateBarCells f x y z := by simp
    exact Finset.le_sup (f := fun p : ℕ × ℕ × ℕ ↦ p.2.1) hmem

private lemma sup_thd_chocolateBarCells (f : ℕ → ℕ → ℕ) (x y z : ℕ) :
    (chocolateBarCells f x y z).sup (fun p ↦ p.2.2) = z := by
  refine le_antisymm (Finset.sup_le fun p hp ↦ (mem_chocolateBarCells.mp hp).2.1) ?_
  have hmem : (0, 0, z) ∈ chocolateBarCells f x y z := by simp
  exact Finset.le_sup (f := fun p : ℕ × ℕ × ℕ ↦ p.2.2) hmem

end MonotoneCeilingAndCells

section GeometricDigraph

/-- The geometric 3D chocolate-bar game digraph on `Finset (ℕ × ℕ × ℕ)`, where a legal move
`B → B'` cuts `B` strictly (`B' ⊂ B`) along an axis-aligned planar groove `p.1 ≤ u`, `p.2.1 ≤ v`,
or `p.2.2 ≤ w`. -/
def chocolateBarGeomDigraph : Digraph (Finset (ℕ × ℕ × ℕ)) where
  Adj B B' :=
    B' ⊂ B ∧
      ((∃ u : ℕ, B' = B.filter fun p ↦ p.1 ≤ u) ∨
        (∃ v : ℕ, B' = B.filter fun p ↦ p.2.1 ≤ v) ∨
        (∃ w : ℕ, B' = B.filter fun p ↦ p.2.2 ≤ w))

/-- Definitional unfolding of `Digraph.chocolateBarGeomDigraph`. -/
lemma chocolateBarGeomDigraph_def :
    chocolateBarGeomDigraph =
      ⟨fun B B' ↦
        B' ⊂ B ∧
          ((∃ u : ℕ, B' = B.filter fun p ↦ p.1 ≤ u) ∨
            (∃ v : ℕ, B' = B.filter fun p ↦ p.2.1 ≤ v) ∨
            (∃ w : ℕ, B' = B.filter fun p ↦ p.2.2 ≤ w))⟩ := rfl

@[simp, grind =] theorem chocolateBarGeomDigraph_adj_iff {B B' : Finset (ℕ × ℕ × ℕ)} :
    chocolateBarGeomDigraph.Adj B B' ↔
      B' ⊂ B ∧
        ((∃ u : ℕ, B' = B.filter fun p ↦ p.1 ≤ u) ∨
          (∃ v : ℕ, B' = B.filter fun p ↦ p.2.1 ≤ v) ∨
          (∃ w : ℕ, B' = B.filter fun p ↦ p.2.2 ≤ w)) := .rfl

/-- `chocolateBarGeomDigraph` has well-founded reverse adjacency since every legal cut strictly
decreases `Finset.card`. -/
theorem chocolateBarGeomDigraph_wellFounded_flip :
    WellFounded (flip chocolateBarGeomDigraph.Adj) :=
  wellFounded_flip_of_measure (f := Finset.card) fun h ↦ Finset.card_lt_card h.1

/-- `chocolateBarGeomDigraph` is out-locally finite since every option of `B` belongs to
`B.powerset`. -/
theorem chocolateBarGeomDigraph_isOutLocallyFinite :
    chocolateBarGeomDigraph.IsOutLocallyFinite :=
  fun B ↦ B.powerset.finite_toSet.subset fun _ h ↦ Finset.mem_powerset.mpr h.1.subset

/-- The single bitter corner cell `{(0, 0, 0)}` is a sink (terminal position) of
`chocolateBarGeomDigraph`. -/
theorem chocolateBarGeomDigraph_isSink_singleton_zero :
    chocolateBarGeomDigraph.IsSink {(0, 0, 0)} := by
  intro B' ⟨hss, hcut⟩
  have heq : B' = {(0, 0, 0)} := by
    rcases hcut with ⟨u, rfl⟩ | ⟨v, rfl⟩ | ⟨w, rfl⟩ <;> simp
  exact ssubset_irrefl _ (heq ▸ hss)

/-- The set `{B | ∃ x y z : ℕ, B = chocolateBarCells f x y z}` of bars generated by `f` is
forward-closed under legal cuts in `chocolateBarGeomDigraph`. -/
theorem chocolateBarCells_mem_of_geom_adj {f : ℕ → ℕ → ℕ} {B B' : Finset (ℕ × ℕ × ℕ)}
    (hB : B ∈ { B | ∃ x y z : ℕ, B = chocolateBarCells f x y z })
    (hadj : chocolateBarGeomDigraph.Adj B B') :
    B' ∈ { B | ∃ x y z : ℕ, B = chocolateBarCells f x y z } := by
  rcases hB with ⟨x, y, z, rfl⟩
  rcases hadj.2 with ⟨u, rfl⟩ | ⟨v, rfl⟩ | ⟨w, rfl⟩
  · exact ⟨min u x, y, z, filter_fst_chocolateBarCells f x y z u⟩
  · exact ⟨x, min v y, z, filter_snd_chocolateBarCells f x y z v⟩
  · exact ⟨x, y, min w z, filter_thd_chocolateBarCells f x y z w⟩

end GeometricDigraph

section CoordinateDigraphAndGeomIso

/-- The coordinate option set `move_f(x, y, z)` of a three-dimensional chocolate bar with ceiling
`f`, cutting either `x` to `u < x` (clamping `y` to `min (f u z) y`), `y` to `v < y`, or `z` to
`w < z` (clamping `y` to `min y (f x w)`). -/
def chocolateBarMoveSet (f : ℕ → ℕ → ℕ) (p : ℕ × ℕ × ℕ) : Set (ℕ × ℕ × ℕ) :=
  { q | ∃ u < p.1, q = (u, min (f u p.2.2) p.2.1, p.2.2) } ∪
    { q | ∃ v < p.2.1, q = (p.1, v, p.2.2) } ∪
    { q | ∃ w < p.2.2, q = (p.1, min p.2.1 (f p.1 w), w) }

/-- Definitional unfolding of `Digraph.chocolateBarMoveSet`. -/
lemma chocolateBarMoveSet_def (f : ℕ → ℕ → ℕ) (p : ℕ × ℕ × ℕ) :
    chocolateBarMoveSet f p =
      { q | ∃ u < p.1, q = (u, min (f u p.2.2) p.2.1, p.2.2) } ∪
        { q | ∃ v < p.2.1, q = (p.1, v, p.2.2) } ∪
        { q | ∃ w < p.2.2, q = (p.1, min p.2.1 (f p.1 w), w) } := rfl

@[simp, grind =] theorem mem_chocolateBarMoveSet_iff {f : ℕ → ℕ → ℕ} {p q : ℕ × ℕ × ℕ} :
    q ∈ chocolateBarMoveSet f p ↔
      (∃ u < p.1, q = (u, min (f u p.2.2) p.2.1, p.2.2)) ∨
        (∃ v < p.2.1, q = (p.1, v, p.2.2)) ∨
        (∃ w < p.2.2, q = (p.1, min p.2.1 (f p.1 w), w)) := by
  simp only [chocolateBarMoveSet, Set.mem_union, Set.mem_ofPred_eq, or_assoc]

/-- The coordinate game digraph on `ℕ × ℕ × ℕ` associated with ceiling profile `f`. -/
def chocolateBarDigraph (f : ℕ → ℕ → ℕ) : Digraph (ℕ × ℕ × ℕ) where
  Adj p q := q ∈ chocolateBarMoveSet f p

/-- Definitional unfolding of `Digraph.chocolateBarDigraph`. -/
lemma chocolateBarDigraph_def (f : ℕ → ℕ → ℕ) :
    chocolateBarDigraph f = ⟨fun p q ↦ q ∈ chocolateBarMoveSet f p⟩ := rfl

@[simp, grind =] theorem chocolateBarDigraph_adj_iff {f : ℕ → ℕ → ℕ} {p q : ℕ × ℕ × ℕ} :
    (chocolateBarDigraph f).Adj p q ↔
      (∃ u < p.1, q = (u, min (f u p.2.2) p.2.1, p.2.2)) ∨
        (∃ v < p.2.1, q = (p.1, v, p.2.2)) ∨
        (∃ w < p.2.2, q = (p.1, min p.2.1 (f p.1 w), w)) :=
  mem_chocolateBarMoveSet_iff

/-- `chocolateBarDigraph f` has well-founded reverse adjacency since every legal move strictly
decreases `p.1 + p.2.1 + p.2.2`. -/
theorem chocolateBarDigraph_wellFounded_flip (f : ℕ → ℕ → ℕ) :
    WellFounded (flip (chocolateBarDigraph f).Adj) := by
  refine wellFounded_flip_of_measure (f := fun p : ℕ × ℕ × ℕ ↦ p.1 + p.2.1 + p.2.2) ?_
  rintro ⟨x, y, z⟩ q hadj
  rcases chocolateBarDigraph_adj_iff.mp hadj with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨w, hw, rfl⟩ <;>
    (dsimp only at *; omega)

/-- `chocolateBarDigraph f` is out-locally finite since every option of `p` lies in the finite box
`Iic p.1 ×ˢ (Iic p.2.1 ×ˢ Iic p.2.2)`. -/
theorem chocolateBarDigraph_isOutLocallyFinite (f : ℕ → ℕ → ℕ) :
    (chocolateBarDigraph f).IsOutLocallyFinite := by
  rintro ⟨x, y, z⟩
  refine (Finset.Iic x ×ˢ (Finset.Iic y ×ˢ Finset.Iic z)).finite_toSet.subset ?_
  intro q hq
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Iic]
  rcases chocolateBarDigraph_adj_iff.mp hq with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨w, hw, rfl⟩ <;>
    (dsimp only at *; omega)

/-- For every ceiling profile `f`, the bitter corner `(0, 0, 0)` is the unique sink (terminal
position) of `chocolateBarDigraph f`. -/
@[simp, grind =] theorem chocolateBarDigraph_isSink_iff {f : ℕ → ℕ → ℕ} {p : ℕ × ℕ × ℕ} :
    (chocolateBarDigraph f).IsSink p ↔ p = (0, 0, 0) := by
  refine ⟨fun hs ↦ ?_, ?_⟩
  · rcases p with ⟨x, y, z⟩
    by_contra hne
    simp only [Prod.mk.injEq, not_and_or] at hne
    have hpos : 0 < x ∨ 0 < y ∨ 0 < z := by omega
    rcases hpos with hx | hy | hz
    · exact hs (0, min (f 0 z) y, z) (chocolateBarDigraph_adj_iff.mpr (.inl ⟨0, hx, rfl⟩))
    · exact hs (x, 0, z) (chocolateBarDigraph_adj_iff.mpr (.inr (.inl ⟨0, hy, rfl⟩)))
    · exact hs (x, min y (f x 0), 0)
        (chocolateBarDigraph_adj_iff.mpr (.inr (.inr ⟨0, hz, rfl⟩)))
  · rintro rfl q hq
    rcases chocolateBarDigraph_adj_iff.mp hq with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;>
      (dsimp only at h; omega)

/-- The valid coordinate domain `{p | p.2.1 ≤ f p.1 p.2.2}` is forward-closed in
`chocolateBarDigraph f`. -/
theorem IsMonotoneCeiling.valid_of_adj {f : ℕ → ℕ → ℕ} {p q : ℕ × ℕ × ℕ}
    (hp : p.2.1 ≤ f p.1 p.2.2) (hadj : (chocolateBarDigraph f).Adj p q) :
    q.2.1 ≤ f q.1 q.2.2 := by
  rcases p with ⟨x, y, z⟩
  dsimp only at hp
  rcases chocolateBarDigraph_adj_iff.mp hadj with ⟨u, _, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨w, _, rfl⟩ <;>
    (dsimp only at *; omega)

/-- Horizontal coordinate reflection `(x, y, z) ↦ (z, y, x)` as a digraph automorphism of
`chocolateBarDigraph f` whenever `f` is symmetric (`∀ x z, f x z = f z x`). -/
def chocolateBarDigraphSwapIso {f : ℕ → ℕ → ℕ} (hsym : ∀ x z : ℕ, f x z = f z x) :
    (chocolateBarDigraph f).Iso (chocolateBarDigraph f) where
  toFun p := (p.2.2, p.2.1, p.1)
  invFun p := (p.2.2, p.2.1, p.1)
  left_inv := fun ⟨_, _, _⟩ ↦ rfl
  right_inv := fun ⟨_, _, _⟩ ↦ rfl
  map_rel_iff' := by
    rintro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩
    simp only [Equiv.coe_fn_mk, chocolateBarDigraph_adj_iff, Prod.mk.injEq]
    constructor
    · rintro (⟨u, hu, hz, hy, hx⟩ | ⟨v, hv, hz, hy, hx⟩ | ⟨w, hw, hz, hy, hx⟩)
      · exact .inr (.inr ⟨u, hu, hx, by rw [hy, hsym u x₁, min_comm], hz⟩)
      · exact .inr (.inl ⟨v, hv, hx, hy, hz⟩)
      · exact .inl ⟨w, hw, hx, by rw [hy, hsym z₁ w, min_comm], hz⟩
    · rintro (⟨u, hu, hx, hy, hz⟩ | ⟨v, hv, hx, hy, hz⟩ | ⟨w, hw, hx, hy, hz⟩)
      · exact .inr (.inr ⟨u, hu, hz, by rw [hy, hsym u z₁, min_comm], hx⟩)
      · exact .inr (.inl ⟨v, hv, hz, hy, hx⟩)
      · exact .inl ⟨w, hw, hz, by rw [hy, hsym x₁ w, min_comm], hx⟩

@[simp] theorem chocolateBarDigraphSwapIso_apply {f : ℕ → ℕ → ℕ}
    (hsym : ∀ x z : ℕ, f x z = f z x) (p : ℕ × ℕ × ℕ) :
    chocolateBarDigraphSwapIso hsym p = (p.2.2, p.2.1, p.1) := rfl

@[simp] theorem chocolateBarDigraphSwapIso_symm_apply {f : ℕ → ℕ → ℕ}
    (hsym : ∀ x z : ℕ, f x z = f z x) (p : ℕ × ℕ × ℕ) :
    (chocolateBarDigraphSwapIso hsym).symm p = (p.2.2, p.2.1, p.1) := rfl

private lemma validIsoGeom_adj_iff {f : ℕ → ℕ → ℕ} (hf : IsMonotoneCeiling f)
    {x₁ y₁ z₁ x₂ y₂ z₂ : ℕ} (hy₁ : y₁ ≤ f x₁ z₁) (hy₂ : y₂ ≤ f x₂ z₂) :
    chocolateBarGeomDigraph.Adj (chocolateBarCells f x₁ y₁ z₁) (chocolateBarCells f x₂ y₂ z₂) ↔
      (chocolateBarDigraph f).Adj (x₁, y₁, z₁) (x₂, y₂, z₂) := by
  rw [chocolateBarGeomDigraph_adj_iff, chocolateBarDigraph_adj_iff]
  dsimp only
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨hss, ⟨u, hcut⟩ | ⟨v, hcut⟩ | ⟨w, hcut⟩⟩
    · rw [filter_fst_chocolateBarCells] at hcut
      have hu : u < x₁ := by
        by_contra hge
        have hmin : min u x₁ = x₁ := Nat.min_eq_right (Nat.le_of_not_lt hge)
        rw [hmin] at hcut
        exact ssubset_irrefl _ (hcut ▸ hss)
      rw [Nat.min_eq_left (le_of_lt hu), hf.chocolateBarCells_eq_min u y₁ z₁] at hcut
      obtain ⟨hx, hy, hz⟩ :=
        (IsMonotoneCeiling.chocolateBarCells_eq_iff hy₂ (Nat.min_le_left _ _)).mp hcut
      exact .inl ⟨u, hu, hx, hy, hz⟩
    · rw [filter_snd_chocolateBarCells] at hcut
      have hv : v < y₁ := by
        by_contra hge
        have hmin : min v y₁ = y₁ := Nat.min_eq_right (Nat.le_of_not_lt hge)
        rw [hmin] at hcut
        exact ssubset_irrefl _ (hcut ▸ hss)
      rw [Nat.min_eq_left (le_of_lt hv)] at hcut
      have hvf : v ≤ f x₁ z₁ := le_trans (le_of_lt hv) hy₁
      obtain ⟨hx, hy, hz⟩ := (IsMonotoneCeiling.chocolateBarCells_eq_iff hy₂ hvf).mp hcut
      exact .inr (.inl ⟨v, hv, hx, hy, hz⟩)
    · rw [filter_thd_chocolateBarCells] at hcut
      have hw : w < z₁ := by
        by_contra hge
        have hmin : min w z₁ = z₁ := Nat.min_eq_right (Nat.le_of_not_lt hge)
        rw [hmin] at hcut
        exact ssubset_irrefl _ (hcut ▸ hss)
      rw [Nat.min_eq_left (le_of_lt hw), hf.chocolateBarCells_eq_min x₁ y₁ w,
        Nat.min_comm] at hcut
      obtain ⟨hx, hy, hz⟩ :=
        (IsMonotoneCeiling.chocolateBarCells_eq_iff hy₂ (Nat.min_le_right _ _)).mp hcut
      exact .inr (.inr ⟨w, hw, hx, hy, hz⟩)
  · rintro (⟨u, hu, hx, hy, hz⟩ | ⟨v, hv, hx, hy, hz⟩ | ⟨w, hw, hx, hy, hz⟩)
    · rw [hx, hy, hz]
      have hcut : chocolateBarCells f u (min (f u z₁) y₁) z₁ =
          (chocolateBarCells f x₁ y₁ z₁).filter (fun p ↦ p.1 ≤ u) := by
        rw [filter_fst_chocolateBarCells, Nat.min_eq_left (le_of_lt hu),
          ← hf.chocolateBarCells_eq_min u y₁ z₁]
      refine ⟨?_, .inl ⟨u, hcut⟩⟩
      rw [hcut, Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
      exact ⟨(x₁, 0, 0), by simp, by simp [not_le.mpr hu]⟩
    · rw [hx, hy, hz]
      have hcut : chocolateBarCells f x₁ v z₁ =
          (chocolateBarCells f x₁ y₁ z₁).filter (fun p ↦ p.2.1 ≤ v) := by
        rw [filter_snd_chocolateBarCells, Nat.min_eq_left (le_of_lt hv)]
      refine ⟨?_, .inr (.inl ⟨v, hcut⟩)⟩
      rw [hcut, Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
      exact ⟨(x₁, y₁, z₁), by simp [hy₁], by simp [not_le.mpr hv]⟩
    · rw [hx, hy, hz]
      have hcut : chocolateBarCells f x₁ (min y₁ (f x₁ w)) w =
          (chocolateBarCells f x₁ y₁ z₁).filter (fun p ↦ p.2.2 ≤ w) := by
        rw [filter_thd_chocolateBarCells, Nat.min_eq_left (le_of_lt hw), Nat.min_comm,
          ← hf.chocolateBarCells_eq_min x₁ y₁ w]
      refine ⟨?_, .inr (.inr ⟨w, hcut⟩)⟩
      rw [hcut, Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
      exact ⟨(0, 0, z₁), by simp, by simp [not_le.mpr hw]⟩

/-- Explicit computable digraph isomorphism between the induced subdigraph of
`chocolateBarDigraph f` on valid coordinates `{p | p.2.1 ≤ f p.1 p.2.2}` and the induced subdigraph
of `chocolateBarGeomDigraph` on `{B | ∃ x y z, B = chocolateBarCells f x y z}`, sending `(x, y, z)`
to `chocolateBarCells f x y z` with inverse recovering `(sup fst, sup snd, sup thd)`. -/
def chocolateBarValidIsoGeom {f : ℕ → ℕ → ℕ} (hf : IsMonotoneCeiling f) :
    ((chocolateBarDigraph f).induce { p : ℕ × ℕ × ℕ | p.2.1 ≤ f p.1 p.2.2 }).Iso
      (chocolateBarGeomDigraph.induce { B | ∃ x y z : ℕ, B = chocolateBarCells f x y z }) where
  toFun p := ⟨chocolateBarCells f p.val.1 p.val.2.1 p.val.2.2, ⟨p.val.1, p.val.2.1, p.val.2.2, rfl⟩⟩
  invFun B :=
    ⟨(B.val.sup Prod.fst, B.val.sup (fun p ↦ p.2.1), B.val.sup (fun p ↦ p.2.2)), by
      rcases B.property with ⟨x, y, z, hB⟩
      change B.val.sup (fun p ↦ p.2.1) ≤ f (B.val.sup Prod.fst) (B.val.sup fun p ↦ p.2.2)
      rw [hB, sup_fst_chocolateBarCells, sup_snd_chocolateBarCells hf, sup_thd_chocolateBarCells]
      exact Nat.min_le_left _ _⟩
  left_inv := by
    rintro ⟨⟨x, y, z⟩, hy⟩
    apply Subtype.ext
    simp only [sup_fst_chocolateBarCells, sup_snd_chocolateBarCells hf,
      sup_thd_chocolateBarCells, Nat.min_eq_right hy]
  right_inv := by
    rintro ⟨B, ⟨x, y, z, rfl⟩⟩
    apply Subtype.ext
    simp only [sup_fst_chocolateBarCells, sup_snd_chocolateBarCells hf,
      sup_thd_chocolateBarCells, ← hf.chocolateBarCells_eq_min]
  map_rel_iff' := by
    rintro ⟨⟨x₁, y₁, z₁⟩, hy₁⟩ ⟨⟨x₂, y₂, z₂⟩, hy₂⟩
    simp only [Equiv.coe_fn_mk, induce_adj]
    exact validIsoGeom_adj_iff hf hy₁ hy₂

@[simp] theorem chocolateBarValidIsoGeom_apply_coe {f : ℕ → ℕ → ℕ} (hf : IsMonotoneCeiling f)
    (p : { p : ℕ × ℕ × ℕ | p.2.1 ≤ f p.1 p.2.2 }) :
    ((chocolateBarValidIsoGeom hf p :
      { B | ∃ x y z : ℕ, B = chocolateBarCells f x y z }) : Finset (ℕ × ℕ × ℕ)) =
      chocolateBarCells f p.val.1 p.val.2.1 p.val.2.2 := rfl

@[simp] theorem chocolateBarValidIsoGeom_symm_apply_coe {f : ℕ → ℕ → ℕ} (hf : IsMonotoneCeiling f)
    (B : { B | ∃ x y z : ℕ, B = chocolateBarCells f x y z }) :
    (((chocolateBarValidIsoGeom hf).symm B :
      { p : ℕ × ℕ × ℕ | p.2.1 ≤ f p.1 p.2.2 }) : ℕ × ℕ × ℕ) =
      (B.val.sup Prod.fst, B.val.sup (fun p ↦ p.2.1), B.val.sup (fun p ↦ p.2.2)) := rfl

/-- Under a monotone ceiling `f`, for every valid triple `y ≤ f x z`, the geometric bar
`chocolateBarCells f x y z` is a P-position in `chocolateBarGeomDigraph` if and only if `(x, y, z)`
is a P-position in `chocolateBarDigraph f`. -/
theorem IsMonotoneCeiling.geom_isPPosition_iff_of_le {f : ℕ → ℕ → ℕ} (hf : IsMonotoneCeiling f)
    {x y z : ℕ} (hy : y ≤ f x z) :
    chocolateBarGeomDigraph.IsPPosition chocolateBarGeomDigraph_wellFounded_flip
        (chocolateBarCells f x y z) ↔
      (chocolateBarDigraph f).IsPPosition (chocolateBarDigraph_wellFounded_flip f) (x, y, z) := by
  let hwfD := Induce.wellFounded_flip (chocolateBarDigraph_wellFounded_flip f)
    { p : ℕ × ℕ × ℕ | p.2.1 ≤ f p.1 p.2.2 }
  let hwfG := Induce.wellFounded_flip chocolateBarGeomDigraph_wellFounded_flip
    { B | ∃ x y z : ℕ, B = chocolateBarCells f x y z }
  let p : { p : ℕ × ℕ × ℕ | p.2.1 ≤ f p.1 p.2.2 } := ⟨(x, y, z), hy⟩
  have hpG := Induce.isPPosition_iff chocolateBarGeomDigraph_wellFounded_flip
    (fun {_ _} ↦ chocolateBarCells_mem_of_geom_adj) hwfG (chocolateBarValidIsoGeom hf p)
  have hpIso := (chocolateBarValidIsoGeom hf).isPPosition_iff hwfD hwfG p
  have hpD := Induce.isPPosition_iff (chocolateBarDigraph_wellFounded_flip f)
    (fun {_ _} ↦ IsMonotoneCeiling.valid_of_adj) hwfD p
  exact hpG.symm.trans (hpIso.trans hpD)

/-- Under a monotone ceiling `f`, for arbitrary coordinates `(x, y, z)`, the geometric bar
`chocolateBarCells f x y z` is a P-position in `chocolateBarGeomDigraph` if and only if the
height-clamped triple `(x, min (f x z) y, z)` is a P-position in `chocolateBarDigraph f`. -/
theorem IsMonotoneCeiling.geom_isPPosition_iff {f : ℕ → ℕ → ℕ} (hf : IsMonotoneCeiling f)
    (x y z : ℕ) :
    chocolateBarGeomDigraph.IsPPosition chocolateBarGeomDigraph_wellFounded_flip
        (chocolateBarCells f x y z) ↔
      (chocolateBarDigraph f).IsPPosition (chocolateBarDigraph_wellFounded_flip f)
        (x, min (f x z) y, z) := by
  rw [hf.chocolateBarCells_eq_min x y z]
  exact hf.geom_isPPosition_iff_of_le (min_le_left _ _)

end CoordinateDigraphAndGeomIso

section FlatNimAndConjectures

/-- For every ceiling profile `f`, a flat (`y = 0`) chocolate-bar position `(x, 0, z)` is a
P-position in `chocolateBarDigraph f` if and only if `x = z` (matching two-pile Nim with heap sizes
`x` and `z`). -/
theorem chocolateBar_zero_height_isPPosition_iff (f : ℕ → ℕ → ℕ) (x z : ℕ) :
    (chocolateBarDigraph f).IsPPosition (chocolateBarDigraph_wellFounded_flip f) (x, 0, z) ↔
      x = z := by
  induction hs : x + z using Nat.strong_induction_on generalizing x z with
  | ind n ih =>
    subst hs
    rw [isPPosition_iff]
    constructor
    · intro hP
      by_contra hne
      rcases lt_or_gt_of_ne hne with hxz | hzx
      · have hadj : (chocolateBarDigraph f).Adj (x, 0, z) (x, 0, x) := by
          rw [chocolateBarDigraph_adj_iff]
          exact .inr (.inr ⟨x, hxz, by simp⟩)
        exact hP (x, 0, x) hadj ((ih (x + x) (by omega) x x rfl).mpr rfl)
      · have hadj : (chocolateBarDigraph f).Adj (x, 0, z) (z, 0, z) := by
          rw [chocolateBarDigraph_adj_iff]
          exact .inl ⟨z, hzx, by simp⟩
        exact hP (z, 0, z) hadj ((ih (z + z) (by omega) z z rfl).mpr rfl)
    · rintro rfl q hadj
      rcases chocolateBarDigraph_adj_iff.mp hadj with ⟨u, hu, rfl⟩ | ⟨_, hv, _⟩ | ⟨w, hw, rfl⟩
      · dsimp only at hu ⊢
        rw [Nat.min_zero]
        exact (ih (u + x) (by omega) u x rfl).not.mpr (ne_of_lt hu)
      · dsimp only at hv
        omega
      · dsimp only at hw ⊢
        rw [Nat.zero_min]
        exact (ih (x + w) (by omega) x w rfl).not.mpr (ne_of_gt hw)

/-- Bitwise XOR formulation of the flat (`y = 0`) P-position characterization: `(x, 0, z)` is a
P-position of `chocolateBarDigraph f` if and only if `x ^^^ 0 ^^^ z = 0`. -/
theorem chocolateBar_zero_height_isPPosition_iff_xor (f : ℕ → ℕ → ℕ) (x z : ℕ) :
    (chocolateBarDigraph f).IsPPosition (chocolateBarDigraph_wellFounded_flip f) (x, 0, z) ↔
      x ^^^ 0 ^^^ z = 0 := by
  rw [chocolateBar_zero_height_isPPosition_iff, Nat.xor_zero, Nat.xor_eq_zero_iff]

/-- Exponent guard ensuring `2 ^ (2 * a + 2) - 2 ^ (a + 1)` in `ManabeEvenSlopeConjecture` is never
truncated in `ℕ`. -/
theorem two_pow_le_two_pow_even_slope (a : ℕ) : 2 ^ (a + 1) ≤ 2 ^ (2 * a + 2) :=
  Nat.pow_le_pow_right (by omega) (by omega)

/-- Exponent guard ensuring `2 ^ (2 * a + 1) - 1` in `ManabeEvenSlopeConjecture` is never truncated
in `ℕ`. -/
theorem one_le_two_pow_even_slope (a : ℕ) : 1 ≤ 2 ^ (2 * a + 1) :=
  Nat.one_le_two_pow

/-- **Miyadera–Manabe–Nakamura bounded even-slope conjecture**
(Ryohei Miyadera, Hikaru Manabe, and Shunsuke Nakamura, *"Previous Player's Positions of Impartial
Three-Dimensional Chocolate-Bar Games"*, arXiv:2205.11884, 2022): for all `a, m, x, y, z : ℕ` with
`x, z ≤ (2 ^ (2 * a + 2) - 2 ^ (a + 1)) * m + 2 ^ (2 * a + 1) - 1` and valid height
`y ≤ (x + z) / (2 ^ (a + 2) * m + 2 ^ (a + 1))`, the three-dimensional chocolate bar at `(x, y, z)`
with even inverse-slope `k = 2 ^ (a + 2) * m + 2 ^ (a + 1)` is a P-position if and only if its
Nim-sum vanishes (`x ^^^ y ^^^ z = 0`). -/
def ManabeEvenSlopeConjecture : Prop :=
  ∀ a m x y z : ℕ,
    x ≤ (2 ^ (2 * a + 2) - 2 ^ (a + 1)) * m + 2 ^ (2 * a + 1) - 1 →
    z ≤ (2 ^ (2 * a + 2) - 2 ^ (a + 1)) * m + 2 ^ (2 * a + 1) - 1 →
    y ≤ (x + z) / (2 ^ (a + 2) * m + 2 ^ (a + 1)) →
    ((chocolateBarDigraph (fun u w ↦ (u + w) / (2 ^ (a + 2) * m + 2 ^ (a + 1)))).IsPPosition
      (chocolateBarDigraph_wellFounded_flip _) (x, y, z) ↔ x ^^^ y ^^^ z = 0)

/-- Definitional unfolding of `Digraph.ManabeEvenSlopeConjecture`. -/
lemma manabeEvenSlopeConjecture_def :
    ManabeEvenSlopeConjecture =
      ∀ a m x y z : ℕ,
        x ≤ (2 ^ (2 * a + 2) - 2 ^ (a + 1)) * m + 2 ^ (2 * a + 1) - 1 →
        z ≤ (2 ^ (2 * a + 2) - 2 ^ (a + 1)) * m + 2 ^ (2 * a + 1) - 1 →
        y ≤ (x + z) / (2 ^ (a + 2) * m + 2 ^ (a + 1)) →
        ((chocolateBarDigraph (fun u w ↦ (u + w) / (2 ^ (a + 2) * m + 2 ^ (a + 1)))).IsPPosition
          (chocolateBarDigraph_wellFounded_flip _) (x, y, z) ↔ x ^^^ y ^^^ z = 0) := rfl

@[simp, grind =] theorem manabeEvenSlopeConjecture_iff :
    ManabeEvenSlopeConjecture ↔
      ∀ a m x y z : ℕ,
        x ≤ (2 ^ (2 * a + 2) - 2 ^ (a + 1)) * m + 2 ^ (2 * a + 1) - 1 →
        z ≤ (2 ^ (2 * a + 2) - 2 ^ (a + 1)) * m + 2 ^ (2 * a + 1) - 1 →
        y ≤ (x + z) / (2 ^ (a + 2) * m + 2 ^ (a + 1)) →
        ((chocolateBarDigraph (fun u w ↦ (u + w) / (2 ^ (a + 2) * m + 2 ^ (a + 1)))).IsPPosition
          (chocolateBarDigraph_wellFounded_flip _) (x, y, z) ↔ x ^^^ y ^^^ z = 0) := .rfl

/-- Conditional geometric consequence of `ManabeEvenSlopeConjecture`: under the conjecture, the
geometric bar `chocolateBarCells` for `k = 2 ^ (a + 2) * m + 2 ^ (a + 1)` on the valid bounded
domain is a P-position in `chocolateBarGeomDigraph` if and only if `x ^^^ y ^^^ z = 0`. -/
theorem ManabeEvenSlopeConjecture.geom_isPPosition_iff (h : ManabeEvenSlopeConjecture)
    {a m x y z : ℕ}
    (hx : x ≤ (2 ^ (2 * a + 2) - 2 ^ (a + 1)) * m + 2 ^ (2 * a + 1) - 1)
    (hz : z ≤ (2 ^ (2 * a + 2) - 2 ^ (a + 1)) * m + 2 ^ (2 * a + 1) - 1)
    (hy : y ≤ (x + z) / (2 ^ (a + 2) * m + 2 ^ (a + 1))) :
    chocolateBarGeomDigraph.IsPPosition chocolateBarGeomDigraph_wellFounded_flip
        (chocolateBarCells (fun u w ↦ (u + w) / (2 ^ (a + 2) * m + 2 ^ (a + 1))) x y z) ↔
      x ^^^ y ^^^ z = 0 :=
  ((IsMonotoneCeiling.add_div (2 ^ (a + 2) * m + 2 ^ (a + 1))).geom_isPPosition_iff_of_le hy).trans
    (h a m x y z hx hz hy)

/-- **Miyadera–Manabe–Nakamura `4m + 1` inverse-slope conjecture**
(adapted with non-truncated coordinates from Ryohei Miyadera, Hikaru Manabe, and Shunsuke Nakamura,
*"Previous Player's Positions of Impartial Three-Dimensional Chocolate-Bar Games"*,
arXiv:2205.11884, 2022): for all `m, x, y, z : ℕ` with valid height `y ≤ (x + z) / (4 * m + 1)`,
the three-dimensional chocolate bar at `(x, y, z)` with inverse-slope `k = 4 * m + 1` is a
P-position if and only if either `(x, y, z) = (0, 0, 0)` or `1 ≤ x`, `1 ≤ z`, and
`(x - 1) ^^^ y ^^^ (z - 1) = 0`. -/
def ChocolateBarModFourOneConjecture : Prop :=
  ∀ m x y z : ℕ,
    y ≤ (x + z) / (4 * m + 1) →
    ((chocolateBarDigraph (fun u w ↦ (u + w) / (4 * m + 1))).IsPPosition
      (chocolateBarDigraph_wellFounded_flip _) (x, y, z) ↔
      (x = 0 ∧ y = 0 ∧ z = 0) ∨ (1 ≤ x ∧ 1 ≤ z ∧ (x - 1) ^^^ y ^^^ (z - 1) = 0))

/-- Definitional unfolding of `Digraph.ChocolateBarModFourOneConjecture`. -/
lemma chocolateBarModFourOneConjecture_def :
    ChocolateBarModFourOneConjecture =
      ∀ m x y z : ℕ,
        y ≤ (x + z) / (4 * m + 1) →
        ((chocolateBarDigraph (fun u w ↦ (u + w) / (4 * m + 1))).IsPPosition
          (chocolateBarDigraph_wellFounded_flip _) (x, y, z) ↔
          (x = 0 ∧ y = 0 ∧ z = 0) ∨ (1 ≤ x ∧ 1 ≤ z ∧ (x - 1) ^^^ y ^^^ (z - 1) = 0)) := rfl

@[simp, grind =] theorem chocolateBarModFourOneConjecture_iff :
    ChocolateBarModFourOneConjecture ↔
      ∀ m x y z : ℕ,
        y ≤ (x + z) / (4 * m + 1) →
        ((chocolateBarDigraph (fun u w ↦ (u + w) / (4 * m + 1))).IsPPosition
          (chocolateBarDigraph_wellFounded_flip _) (x, y, z) ↔
          (x = 0 ∧ y = 0 ∧ z = 0) ∨ (1 ≤ x ∧ 1 ≤ z ∧ (x - 1) ^^^ y ^^^ (z - 1) = 0)) := .rfl

/-- Conditional geometric consequence of `ChocolateBarModFourOneConjecture`: under the conjecture,
the geometric bar `chocolateBarCells` for `k = 4 * m + 1` on valid coordinates is a P-position in
`chocolateBarGeomDigraph` if and only if `(x, y, z) = (0, 0, 0)` or `1 ≤ x`, `1 ≤ z`, and
`(x - 1) ^^^ y ^^^ (z - 1) = 0`. -/
theorem ChocolateBarModFourOneConjecture.geom_isPPosition_iff
    (h : ChocolateBarModFourOneConjecture) {m x y z : ℕ} (hy : y ≤ (x + z) / (4 * m + 1)) :
    chocolateBarGeomDigraph.IsPPosition chocolateBarGeomDigraph_wellFounded_flip
        (chocolateBarCells (fun u w ↦ (u + w) / (4 * m + 1)) x y z) ↔
      (x = 0 ∧ y = 0 ∧ z = 0) ∨ (1 ≤ x ∧ 1 ≤ z ∧ (x - 1) ^^^ y ^^^ (z - 1) = 0) :=
  ((IsMonotoneCeiling.add_div (4 * m + 1)).geom_isPPosition_iff_of_le hy).trans (h m x y z hy)

end FlatNimAndConjectures

section Witnesses

/-- Concrete three-dimensional (`y = 1 > 0`) P/N benchmark on ceiling `f(u, w) = (u + w) / 3`:
`(2, 1, 1)` is an N-position (via the height-clamping cut `x : 2 ↦ 1` landing on `(1, 0, 1)`),
whereas `(3, 1, 2)` is a P-position in both `chocolateBarDigraph f` and `chocolateBarGeomDigraph`.
-/
theorem chocolateBar_slope_three_pn_witness :
    let f : ℕ → ℕ → ℕ := fun u w ↦ (u + w) / 3
    (chocolateBarDigraph f).IsNPosition (chocolateBarDigraph_wellFounded_flip f) (2, 1, 1) ∧
      (chocolateBarDigraph f).IsPPosition (chocolateBarDigraph_wellFounded_flip f) (3, 1, 2) ∧
      chocolateBarGeomDigraph.IsPPosition chocolateBarGeomDigraph_wellFounded_flip
        (chocolateBarCells f 3 1 2) := by
  intro f
  have hP00 : (chocolateBarDigraph f).IsPPosition (chocolateBarDigraph_wellFounded_flip f)
      (0, 0, 0) := (chocolateBar_zero_height_isPPosition_iff f 0 0).mpr rfl
  have hP11 : (chocolateBarDigraph f).IsPPosition (chocolateBarDigraph_wellFounded_flip f)
      (1, 0, 1) := (chocolateBar_zero_height_isPPosition_iff f 1 1).mpr rfl
  have hP22 : (chocolateBarDigraph f).IsPPosition (chocolateBarDigraph_wellFounded_flip f)
      (2, 0, 2) := (chocolateBar_zero_height_isPPosition_iff f 2 2).mpr rfl
  have hN211 : (chocolateBarDigraph f).IsNPosition (chocolateBarDigraph_wellFounded_flip f)
      (2, 1, 1) := by
    rw [isNPosition_iff]
    exact ⟨(1, 0, 1), chocolateBarDigraph_adj_iff.mpr (.inl ⟨1, by omega, rfl⟩), hP11⟩
  have hP312 : (chocolateBarDigraph f).IsPPosition (chocolateBarDigraph_wellFounded_flip f)
      (3, 1, 2) := by
    rw [isPPosition_iff_forall_isNPosition]
    intro q hadj
    rcases chocolateBarDigraph_adj_iff.mp hadj with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨w, hw, rfl⟩
    · dsimp only at hu ⊢
      interval_cases u
      · rw [isNPosition_iff_not_isPPosition]
        exact (chocolateBar_zero_height_isPPosition_iff f 0 2).not.mpr (by omega)
      · rw [isNPosition_iff]
        have hmin1 : min (f 1 2) 1 = 1 := by decide
        have h112 : (chocolateBarDigraph f).Adj (1, 1, 2) (1, 0, 1) := by
          rw [chocolateBarDigraph_adj_iff]
          exact .inr (.inr ⟨1, by decide, by decide⟩)
        exact ⟨(1, 0, 1), by simpa [hmin1] using h112, hP11⟩
      · rw [isNPosition_iff]
        have hmin2 : min (f 2 2) 1 = 1 := by decide
        have h212 : (chocolateBarDigraph f).Adj (2, 1, 2) (2, 0, 2) := by
          rw [chocolateBarDigraph_adj_iff]
          exact .inr (.inl ⟨0, by decide, rfl⟩)
        exact ⟨(2, 0, 2), by simp only [hmin2]; exact h212, hP22⟩
    · dsimp only at hv ⊢
      interval_cases v
      rw [isNPosition_iff_not_isPPosition]
      exact (chocolateBar_zero_height_isPPosition_iff f 3 2).not.mpr (by omega)
    · dsimp only at hw ⊢
      interval_cases w
      · rw [isNPosition_iff]
        have hmin0 : min 1 (f 3 0) = 1 := by decide
        have h310 : (chocolateBarDigraph f).Adj (3, 1, 0) (0, 0, 0) := by
          rw [chocolateBarDigraph_adj_iff]
          exact .inl ⟨0, by omega, by decide⟩
        exact ⟨(0, 0, 0), by simpa [hmin0] using h310, hP00⟩
      · rw [isNPosition_iff]
        have hmin1 : min 1 (f 3 1) = 1 := by decide
        have h311 : (chocolateBarDigraph f).Adj (3, 1, 1) (1, 0, 1) := by
          rw [chocolateBarDigraph_adj_iff]
          exact .inl ⟨1, by omega, by decide⟩
        exact ⟨(1, 0, 1), by simpa [hmin1] using h311, hP11⟩
  have hGeom : chocolateBarGeomDigraph.IsPPosition chocolateBarGeomDigraph_wellFounded_flip
      (chocolateBarCells f 3 1 2) :=
    ((IsMonotoneCeiling.add_div 3).geom_isPPosition_iff_of_le (by decide)).mpr hP312
  exact ⟨hN211, hP312, hGeom⟩

end Witnesses

end Digraph
