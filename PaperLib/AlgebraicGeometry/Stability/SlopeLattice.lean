module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Slope Valuations, See-Saw Laws, and Diamond Inequalities on Modular Lattices

This module develops slope valuations and slope semistability on bounded lattices equipped with a
natural-valued modular rank valuation `Order.IsModularRank` and a concave (supermodular) or modular
degree valuation (`Order.IsConcaveDegree`, `Order.IsModularDegree`) valued in a linearly ordered
commutative ring. Using cross-multiplied slope determinants (`Order.slopeDet`, `Order.relSlopeDet`)
alongside rational field slopes (`Order.latticeSlope`, `Order.relLatticeSlope`), we establish
Birkhoff's modularity criterion, closed-interval restrictions, see-saw identities and equivalences,
equal-slope transitivity of interval semistability, and the modular diamond slope inequality.

## Main declarations

- `Order.IsModularRank`, `Order.IsConcaveDegree`, `Order.IsModularDegree`: modular rank, concave
  degree, and modular degree valuations on bounded lattices, with closed-interval restrictions and
  the subspace dimension instance `Submodule.instIsModularRankFinrank`.
- `Order.slopeDet`, `Order.relSlopeDet`, `Order.latticeSlope`, `Order.relLatticeSlope`: global and
  relative cross-multiplied slope determinants and guarded field slopes.
- `Order.IsIntervalSemistable`, `Order.IsIntervalStable`, `Order.IsLatticeSemistable`,
  `Order.IsLatticeStable`: interval and global slope semistability and stability predicates.
- `Order.relSlopeDet_eq_left`, `Order.relSlopeDet_eq_right`,
  `Order.IsIntervalSemistable.trans_of_relSlopeDet_eq_zero`, `Order.relSlopeDet_inf_sup_nonpos`:
  see-saw identities, equal-slope interval transitivity, and the modular diamond slope inequality.
- `Order.exists_submodule_rat_fin_two_slopeLattice_witnesses`: authentic `[Nontrivial]` positive and
  negative witnesses on `Submodule ℚ (Fin 2 → ℚ)`.
-/

@[expose] public section

namespace Order

/-! ### Section 1: Modular Rank, Concave Degree, and Slope Semistability -/

/-- A natural-valued map `rk : L → ℕ` on a bounded lattice is a *modular rank* if `rk ⊥ = 0`, `rk`
is strictly monotone, and `rk (x ⊔ y) + rk (x ⊓ y) = rk x + rk y` for all `x, y : L`. -/
class IsModularRank {L : Type*} [Lattice L] [BoundedOrder L] (rk : L → ℕ) : Prop where
  /-- The bottom element has rank zero. -/
  rk_bot : rk ⊥ = 0
  /-- Rank is strictly monotone along strict inclusions. -/
  strictMono : StrictMono rk
  /-- Rank satisfies the Grassmann modular valuation identity. -/
  rk_sup_add_rk_inf : ∀ x y : L, rk (x ⊔ y) + rk (x ⊓ y) = rk x + rk y

/-- Explicit conjunction characterization of `Order.IsModularRank`. -/
lemma isModularRank_iff {L : Type*} [Lattice L] [BoundedOrder L] {rk : L → ℕ} :
    IsModularRank rk ↔
      rk ⊥ = 0 ∧ StrictMono rk ∧ ∀ x y : L, rk (x ⊔ y) + rk (x ⊓ y) = rk x + rk y :=
  ⟨fun h ↦ ⟨h.rk_bot, h.strictMono, h.rk_sup_add_rk_inf⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

namespace IsModularRank

section Lattice

variable {L : Type*} [Lattice L] [BoundedOrder L] {rk : L → ℕ} [IsModularRank rk]

/-- Every modular rank is monotone. -/
lemma monotone : Monotone rk := IsModularRank.strictMono.monotone

/-- An element has modular rank zero if and only if it is `⊥`. -/
lemma rk_eq_zero_iff {x : L} : rk x = 0 ↔ x = ⊥ :=
  ⟨fun h ↦ by_contra fun hne ↦ (IsModularRank.strictMono (bot_lt_iff_ne_bot.mpr hne)).ne'
    (h.trans (IsModularRank.rk_bot (rk := rk)).symm), fun h ↦ h ▸ IsModularRank.rk_bot⟩

/-- An element has strictly positive modular rank if and only if it is strictly above `⊥`. -/
lemma rk_pos_iff {x : L} : 0 < rk x ↔ ⊥ < x :=
  Nat.pos_iff_ne_zero.trans ((not_congr rk_eq_zero_iff).trans bot_lt_iff_ne_bot.symm)

/-- For `x ≤ y`, equality of modular ranks `rk x = rk y` holds if and only if `x = y`. -/
lemma rk_eq_rk_iff_of_le {x y : L} (hxy : x ≤ y) : rk x = rk y ↔ x = y :=
  ⟨fun h ↦ eq_of_le_of_not_lt hxy fun hlt ↦ (IsModularRank.strictMono hlt).ne h, fun h ↦ h ▸ rfl⟩

/-- For `x ≤ y`, strict rank inequality `rk x < rk y` holds if and only if `x < y`. -/
lemma rk_lt_rk_iff_of_le {x y : L} (hxy : x ≤ y) : rk x < rk y ↔ x < y :=
  ⟨fun h ↦ lt_of_le_of_ne hxy fun he ↦ h.ne (he ▸ rfl), fun h ↦ IsModularRank.strictMono h⟩

/-- Natural-number diamond rank-step equality `rk x - rk (x ⊓ y) = rk (x ⊔ y) - rk y`. -/
lemma nat_rk_sub_rk_inf_eq_rk_sup_sub_rk (x y : L) :
    rk x - rk (x ⊓ y) = rk (x ⊔ y) - rk y := by
  have h₁ := IsModularRank.monotone (rk := rk) (inf_le_left : x ⊓ y ≤ x)
  have h₂ := IsModularRank.monotone (rk := rk) (le_sup_right : y ≤ x ⊔ y)
  have h₃ := IsModularRank.rk_sup_add_rk_inf (rk := rk) x y
  omega

/-- Whenever `¬ x ≤ y`, the diamond rank step `rk x - rk (x ⊓ y)` is strictly positive
(with `x ⊓ y < x` and `y < x ⊔ y` via `inf_lt_left` and `right_lt_sup`). -/
lemma rk_sub_rk_inf_pos_of_not_le {x y : L} (hxy : ¬ x ≤ y) : 0 < rk x - rk (x ⊓ y) :=
  Nat.sub_pos_of_lt (IsModularRank.strictMono (inf_lt_left.mpr hxy))

/-- Restricting a modular rank `rk` to `Set.Icc a b` (`a ≤ b`) via `z ↦ rk z.1 - rk a`. -/
lemma icc {a b : L} [Fact (a ≤ b)] : IsModularRank (fun z : Set.Icc a b ↦ rk z.val - rk a) where
  rk_bot := Nat.sub_self (rk a)
  strictMono x y hxy := by
    dsimp only
    have := IsModularRank.monotone (rk := rk) x.property.1
    have := IsModularRank.strictMono (rk := rk) hxy
    omega
  rk_sup_add_rk_inf x y := by
    dsimp only [Set.Icc.coe_sup, Set.Icc.coe_inf]
    have := IsModularRank.monotone (rk := rk) x.property.1
    have := IsModularRank.monotone (rk := rk) y.property.1
    have := IsModularRank.monotone (rk := rk) (le_inf x.property.1 y.property.1)
    have := IsModularRank.monotone (rk := rk) (x.property.1.trans le_sup_left : a ≤ x.val ⊔ y.val)
    have := IsModularRank.rk_sup_add_rk_inf (rk := rk) x.val y.val
    omega

end Lattice

/-- Birkhoff's criterion: any bounded lattice admitting a modular rank is modular. -/
lemma isModularLattice {L : Type*} [Lattice L] [BoundedOrder L] (rk : L → ℕ) [IsModularRank rk] :
    IsModularLattice L where
  sup_inf_le_assoc_of_le {x} y {z} hxz := by
    have hle : x ⊔ y ⊓ z ≤ (x ⊔ y) ⊓ z :=
      le_inf (sup_le_sup_left inf_le_left x) (sup_le hxz inf_le_right)
    refine ((rk_eq_rk_iff_of_le (rk := rk) hle).mp ?_).ge
    have hsup : (x ⊔ y) ⊔ z = y ⊔ z := by
      rw [sup_assoc, sup_comm y z, ← sup_assoc, sup_eq_right.mpr hxz, sup_comm]
    have hinf : x ⊓ (y ⊓ z) = x ⊓ y := by rw [← inf_assoc, inf_right_comm, inf_eq_left.mpr hxz]
    have h₁ := IsModularRank.rk_sup_add_rk_inf (rk := rk) (x ⊔ y) z
    have h₂ := IsModularRank.rk_sup_add_rk_inf (rk := rk) x (y ⊓ z)
    have h₃ := IsModularRank.rk_sup_add_rk_inf (rk := rk) x y
    have h₄ := IsModularRank.rk_sup_add_rk_inf (rk := rk) y z
    rw [hsup] at h₁; rw [hinf] at h₂; omega

end IsModularRank

/-- Vector-space dimension `Module.finrank K` defines a modular rank on the subspace lattice
`Submodule K V` of any finite-dimensional module over a division ring `K`. -/
instance _root_.Submodule.instIsModularRankFinrank {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [Module.Finite K V] :
    IsModularRank (fun W : Submodule K V ↦ Module.finrank K W) where
  rk_bot := finrank_bot K V
  strictMono _ _ h := Submodule.finrank_lt_finrank_of_lt h
  rk_sup_add_rk_inf U W := Submodule.finrank_sup_add_finrank_inf_eq U W

/-- A map `deg : L → G` on a bounded lattice is a *concave degree* if `deg ⊥ = 0` and
`deg x + deg y ≤ deg (x ⊔ y) + deg (x ⊓ y)` for all `x, y : L`. -/
class IsConcaveDegree {L G : Type*} [Lattice L] [BoundedOrder L] [AddCommMonoid G] [Preorder G]
    (deg : L → G) : Prop where
  /-- The bottom element has degree zero. -/
  deg_bot : deg ⊥ = 0
  /-- Degree satisfies the supermodular concavity inequality. -/
  deg_add_le_sup_inf : ∀ x y : L, deg x + deg y ≤ deg (x ⊔ y) + deg (x ⊓ y)

/-- Explicit conjunction characterization of `Order.IsConcaveDegree`. -/
lemma isConcaveDegree_iff {L G : Type*} [Lattice L] [BoundedOrder L] [AddCommMonoid G]
    [Preorder G] {deg : L → G} :
    IsConcaveDegree deg ↔ deg ⊥ = 0 ∧ ∀ x y : L, deg x + deg y ≤ deg (x ⊔ y) + deg (x ⊓ y) :=
  ⟨fun h ↦ ⟨h.deg_bot, h.deg_add_le_sup_inf⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- A map `deg : L → G` on a bounded lattice is a *modular degree* if `deg ⊥ = 0` and
`deg (x ⊔ y) + deg (x ⊓ y) = deg x + deg y` for all `x, y : L`. -/
class IsModularDegree {L G : Type*} [Lattice L] [BoundedOrder L] [AddCommMonoid G]
    (deg : L → G) : Prop where
  /-- The bottom element has degree zero. -/
  deg_bot : deg ⊥ = 0
  /-- Degree satisfies the exact modular valuation identity. -/
  deg_sup_add_deg_inf : ∀ x y : L, deg (x ⊔ y) + deg (x ⊓ y) = deg x + deg y

/-- Explicit conjunction characterization of `Order.IsModularDegree`. -/
lemma isModularDegree_iff {L G : Type*} [Lattice L] [BoundedOrder L] [AddCommMonoid G]
    {deg : L → G} :
    IsModularDegree deg ↔ deg ⊥ = 0 ∧ ∀ x y : L, deg (x ⊔ y) + deg (x ⊓ y) = deg x + deg y :=
  ⟨fun h ↦ ⟨h.deg_bot, h.deg_sup_add_deg_inf⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Every modular degree on a bounded lattice is a concave degree. -/
instance IsModularDegree.instIsConcaveDegree {L G : Type*} [Lattice L] [BoundedOrder L]
    [AddCommMonoid G] [Preorder G] {deg : L → G} [IsModularDegree deg] : IsConcaveDegree deg :=
  ⟨IsModularDegree.deg_bot, fun x y ↦ (IsModularDegree.deg_sup_add_deg_inf x y).ge⟩

/-- Restricting a concave degree `deg` to `Set.Icc a b` (`a ≤ b`) via `z ↦ deg z.1 - deg a`. -/
lemma IsConcaveDegree.icc {L G : Type*} [Lattice L] [BoundedOrder L] [AddCommGroup G]
    [PartialOrder G] [IsOrderedAddMonoid G] {deg : L → G} [IsConcaveDegree deg] {a b : L}
    [Fact (a ≤ b)] : IsConcaveDegree (fun z : Set.Icc a b ↦ deg z.val - deg a) where
  deg_bot := sub_self (deg a)
  deg_add_le_sup_inf x y := by
    dsimp only [Set.Icc.coe_sup, Set.Icc.coe_inf]
    have hc := IsConcaveDegree.deg_add_le_sup_inf (deg := deg) x.val y.val
    calc deg x.val - deg a + (deg y.val - deg a)
        = deg x.val + deg y.val - (deg a + deg a) := by abel
      _ ≤ deg (x.val ⊔ y.val) + deg (x.val ⊓ y.val) - (deg a + deg a) := sub_le_sub_right hc _
      _ = deg (x.val ⊔ y.val) - deg a + (deg (x.val ⊓ y.val) - deg a) := by abel

/-- Meet-rank valuation `x ↦ (rk (x ⊓ c) : G)` is a concave degree on any bounded lattice. -/
lemma IsConcaveDegree.of_rk_inf {L G : Type*} [Lattice L] [BoundedOrder L] [CommRing G]
    [PartialOrder G] [IsOrderedRing G] (rk : L → ℕ) [IsModularRank rk] (c : L) :
    IsConcaveDegree (fun x : L ↦ (rk (x ⊓ c) : G)) where
  deg_bot := by simp [IsModularRank.rk_bot (rk := rk)]
  deg_add_le_sup_inf x y := by
    have hinf : (x ⊓ c) ⊓ (y ⊓ c) = (x ⊓ y) ⊓ c := by
      rw [← inf_assoc, inf_right_comm x c y, inf_assoc, inf_idem]
    have hsup : (x ⊓ c) ⊔ (y ⊓ c) ≤ (x ⊔ y) ⊓ c :=
      sup_le (inf_le_inf_right c le_sup_left) (inf_le_inf_right c le_sup_right)
    have hrk : rk (x ⊓ c) + rk (y ⊓ c) ≤ rk ((x ⊔ y) ⊓ c) + rk ((x ⊓ y) ⊓ c) := by
      rw [← IsModularRank.rk_sup_add_rk_inf (rk := rk) (x ⊓ c) (y ⊓ c), hinf]
      exact Nat.add_le_add_right (IsModularRank.monotone hsup) _
    obtain ⟨k, hk⟩ := Nat.le.dest hrk
    have hkG : (rk (x ⊓ c) : G) + rk (y ⊓ c) + k = rk ((x ⊔ y) ⊓ c) + rk ((x ⊓ y) ⊓ c) := by
      simpa only [Nat.cast_add] using congrArg (Nat.cast (R := G)) hk
    exact hkG ▸ le_add_of_nonneg_right (Nat.cast_nonneg k)

/-- Restricting a modular degree `deg` to `Set.Icc a b` (`a ≤ b`) via `z ↦ deg z.1 - deg a`. -/
lemma IsModularDegree.icc {L G : Type*} [Lattice L] [BoundedOrder L] [AddCommGroup G]
    {deg : L → G} [IsModularDegree deg] {a b : L} [Fact (a ≤ b)] :
    IsModularDegree (fun z : Set.Icc a b ↦ deg z.val - deg a) where
  deg_bot := sub_self (deg a)
  deg_sup_add_deg_inf x y := by
    have h := IsModularDegree.deg_sup_add_deg_inf (deg := deg) x.val y.val
    dsimp only [Set.Icc.coe_sup, Set.Icc.coe_inf]
    calc deg (x.val ⊔ y.val) - deg a + (deg (x.val ⊓ y.val) - deg a)
        = deg (x.val ⊔ y.val) + deg (x.val ⊓ y.val) - (deg a + deg a) := by abel
      _ = deg x.val + deg y.val - (deg a + deg a) := by rw [h]
      _ = deg x.val - deg a + (deg y.val - deg a) := by abel

section SlopeDet
variable {L G : Type*} [CommRing G]

/-- Cross-multiplied global slope determinant `Δ(x, y) = deg x * rk y - deg y * rk x`. -/
def slopeDet (rk : L → ℕ) (deg : L → G) (x y : L) : G :=
  deg x * (rk y : G) - deg y * (rk x : G)

/-- Definitional unfolding of `Order.slopeDet`. -/
lemma slopeDet_def (rk : L → ℕ) (deg : L → G) (x y : L) :
    slopeDet rk deg x y = deg x * (rk y : G) - deg y * (rk x : G) := rfl

/-- The global slope determinant vanishes on identical arguments. -/
@[simp, grind =]
lemma slopeDet_self (rk : L → ℕ) (deg : L → G) (x : L) : slopeDet rk deg x x = 0 := sub_self _

/-- Antisymmetry of the global slope determinant: `Δ(x, y) = -Δ(y, x)`. -/
lemma slopeDet_swap (rk : L → ℕ) (deg : L → G) (x y : L) :
    slopeDet rk deg x y = -slopeDet rk deg y x := by simp only [slopeDet_def]; ring

/-- Plücker-type three-term identity scaling `Δ(x, z)` by `rk y`. -/
lemma slopeDet_mul_rk (rk : L → ℕ) (deg : L → G) (x y z : L) :
    slopeDet rk deg x z * (rk y : G) =
      slopeDet rk deg x y * (rk z : G) + slopeDet rk deg y z * (rk x : G) := by
  simp only [slopeDet_def]; ring

/-- Cross-multiplied relative slope determinant
`Δ_rel(a, x; b, y) = (deg x - deg a) * (rk y - rk b) - (deg y - deg b) * (rk x - rk a)`. -/
def relSlopeDet (rk : L → ℕ) (deg : L → G) (a x b y : L) : G :=
  (deg x - deg a) * ((rk y : G) - (rk b : G)) - (deg y - deg b) * ((rk x : G) - (rk a : G))

/-- Definitional unfolding of `Order.relSlopeDet`. -/
lemma relSlopeDet_def (rk : L → ℕ) (deg : L → G) (a x b y : L) :
    relSlopeDet rk deg a x b y =
      (deg x - deg a) * ((rk y : G) - (rk b : G)) -
        (deg y - deg b) * ((rk x : G) - (rk a : G)) := rfl

/-- The relative slope determinant vanishes when the left pair is degenerate (`a = x`). -/
@[simp, grind =]
lemma relSlopeDet_self_left (rk : L → ℕ) (deg : L → G) (a b y : L) :
    relSlopeDet rk deg a a b y = 0 := by simp [relSlopeDet_def]

/-- The relative slope determinant vanishes when the right pair is degenerate (`b = y`). -/
@[simp, grind =]
lemma relSlopeDet_self_right (rk : L → ℕ) (deg : L → G) (a x b : L) :
    relSlopeDet rk deg a x b b = 0 := by simp [relSlopeDet_def]

/-- The relative slope determinant vanishes on identical pairs `(a, b)` and `(a, b)`. -/
@[simp, grind =]
lemma relSlopeDet_self_pair (rk : L → ℕ) (deg : L → G) (a b : L) :
    relSlopeDet rk deg a b a b = 0 := sub_self _

/-- Antisymmetry of the relative slope determinant under swapping the two pairs. -/
lemma relSlopeDet_swap (rk : L → ℕ) (deg : L → G) (a x b y : L) :
    relSlopeDet rk deg a x b y = -relSlopeDet rk deg b y a x := by
  simp only [relSlopeDet_def]; ring

/-- Three-pair algebraic transitivity identity for relative slope determinants. -/
lemma relSlopeDet_mul_sub (rk : L → ℕ) (deg : L → G) (a₁ b₁ a₂ b₂ a₃ b₃ : L) :
    relSlopeDet rk deg a₁ b₁ a₃ b₃ * ((rk b₂ : G) - (rk a₂ : G)) =
      relSlopeDet rk deg a₁ b₁ a₂ b₂ * ((rk b₃ : G) - (rk a₃ : G)) +
        relSlopeDet rk deg a₂ b₂ a₃ b₃ * ((rk b₁ : G) - (rk a₁ : G)) := by
  simp only [relSlopeDet_def]; ring

end SlopeDet

section BoundedSlopeDet
variable {L G : Type*} [Lattice L] [BoundedOrder L] [CommRing G] {rk : L → ℕ} {deg : L → G}

/-- The global slope determinant vanishes when the left argument is `⊥`. -/
@[simp, grind =]
lemma slopeDet_bot_left [IsModularRank rk] [Preorder G] [IsConcaveDegree deg] (y : L) :
    slopeDet rk deg ⊥ y = 0 := by
  simp [slopeDet_def, IsModularRank.rk_bot (rk := rk), IsConcaveDegree.deg_bot (deg := deg)]

/-- The global slope determinant vanishes when the right argument is `⊥`. -/
@[simp, grind =]
lemma slopeDet_bot_right [IsModularRank rk] [Preorder G] [IsConcaveDegree deg] (x : L) :
    slopeDet rk deg x ⊥ = 0 := by
  simp [slopeDet_def, IsModularRank.rk_bot (rk := rk), IsConcaveDegree.deg_bot (deg := deg)]

/-- The relative slope determinant based at `⊥` reduces to the global slope determinant. -/
@[simp, grind =]
lemma relSlopeDet_bot [IsModularRank rk] [Preorder G] [IsConcaveDegree deg] (x y : L) :
    relSlopeDet rk deg ⊥ x ⊥ y = slopeDet rk deg x y := by
  simp [relSlopeDet_def, slopeDet_def, IsModularRank.rk_bot (rk := rk),
    IsConcaveDegree.deg_bot (deg := deg)]

/-- Modular rank diamond step equality in a commutative ring:
`(rk x : G) - (rk (x ⊓ y) : G) = (rk (x ⊔ y) : G) - (rk y : G)`. -/
lemma rk_sub_rk_inf_eq_rk_sup_sub_rk [IsModularRank rk] (x y : L) :
    (rk x : G) - (rk (x ⊓ y) : G) = (rk (x ⊔ y) : G) - (rk y : G) := by
  have hrk : (rk (x ⊔ y) : G) + (rk (x ⊓ y) : G) = (rk x : G) + (rk y : G) := by
    simpa only [Nat.cast_add] using
      congrArg (Nat.cast (R := G)) (IsModularRank.rk_sup_add_rk_inf (rk := rk) x y)
  calc (rk x : G) - (rk (x ⊓ y) : G)
      = ((rk x : G) + (rk y : G)) - (rk (x ⊓ y) : G) - (rk y : G) := by ring
    _ = ((rk (x ⊔ y) : G) + (rk (x ⊓ y) : G)) - (rk (x ⊓ y) : G) - (rk y : G) := by rw [hrk]
    _ = (rk (x ⊔ y) : G) - (rk y : G) := by ring

/-- For a modular degree, `Order.slopeDet` satisfies the modular valuation identity in its first
argument. -/
lemma slopeDet_sup_add_slopeDet_inf [IsModularRank rk] [IsModularDegree deg] (x y z : L) :
    slopeDet rk deg (x ⊔ y) z + slopeDet rk deg (x ⊓ y) z =
      slopeDet rk deg x z + slopeDet rk deg y z := by
  have hrk : (rk (x ⊔ y) : G) + (rk (x ⊓ y) : G) = (rk x : G) + (rk y : G) := by
    simpa only [Nat.cast_add] using
      congrArg (Nat.cast (R := G)) (IsModularRank.rk_sup_add_rk_inf (rk := rk) x y)
  have hdeg := IsModularDegree.deg_sup_add_deg_inf (deg := deg) x y
  calc slopeDet rk deg (x ⊔ y) z + slopeDet rk deg (x ⊓ y) z
      = (deg (x ⊔ y) + deg (x ⊓ y)) * (rk z : G) -
          deg z * ((rk (x ⊔ y) : G) + (rk (x ⊓ y) : G)) := by simp only [slopeDet_def]; ring
    _ = (deg x + deg y) * (rk z : G) - deg z * ((rk x : G) + (rk y : G)) := by rw [hdeg, hrk]
    _ = slopeDet rk deg x z + slopeDet rk deg y z := by simp only [slopeDet_def]; ring

/-- On a closed interval `Set.Icc a b`, the restricted global slope determinant agrees with
`Order.relSlopeDet` based at `a`. -/
lemma slopeDet_icc [IsModularRank rk] {a b : L} (u v : Set.Icc a b) :
    slopeDet (fun z : Set.Icc a b ↦ rk z.val - rk a) (fun z : Set.Icc a b ↦ deg z.val - deg a) u v =
      relSlopeDet rk deg a u.val a v.val := by
  simp only [slopeDet_def, relSlopeDet_def,
    Nat.cast_sub (IsModularRank.monotone u.property.1),
      Nat.cast_sub (IsModularRank.monotone v.property.1)]

/-- Restricting rank and degree to `Set.Icc a b` leaves `Order.relSlopeDet` unchanged. -/
lemma relSlopeDet_icc [IsModularRank rk] {a b : L} (x₁ x₂ y₁ y₂ : Set.Icc a b) :
    relSlopeDet (fun z : Set.Icc a b ↦ rk z.val - rk a) (fun z : Set.Icc a b ↦ deg z.val - deg a)
      x₁ x₂ y₁ y₂ = relSlopeDet rk deg x₁.val x₂.val y₁.val y₂.val := by
  simp only [relSlopeDet_def, Nat.cast_sub (IsModularRank.monotone x₁.property.1),
    Nat.cast_sub (IsModularRank.monotone x₂.property.1),
      Nat.cast_sub (IsModularRank.monotone y₁.property.1),
    Nat.cast_sub (IsModularRank.monotone y₂.property.1)]
  ring

end BoundedSlopeDet

section FieldDefs
variable {L K : Type*} [Field K]

/-- Global slope `μ(x) = deg x / rk x` valued in a field `K` (meaningful for `0 < rk x`). -/
def latticeSlope (rk : L → ℕ) (deg : L → K) (x : L) : K := deg x / (rk x : K)

/-- Definitional unfolding of `Order.latticeSlope`. -/
lemma latticeSlope_def (rk : L → ℕ) (deg : L → K) (x : L) :
    latticeSlope rk deg x = deg x / (rk x : K) := rfl

/-- Relative slope `μ(a, b) = (deg b - deg a) / (rk b - rk a)` valued in a field `K`
(meaningful for `rk a < rk b`). -/
def relLatticeSlope (rk : L → ℕ) (deg : L → K) (a b : L) : K :=
  (deg b - deg a) / ((rk b : K) - (rk a : K))

/-- Definitional unfolding of `Order.relLatticeSlope`. -/
lemma relLatticeSlope_def (rk : L → ℕ) (deg : L → K) (a b : L) :
    relLatticeSlope rk deg a b = (deg b - deg a) / ((rk b : K) - (rk a : K)) := rfl

/-- The relative field slope from `⊥` equals the global field slope. -/
@[simp, grind =]
lemma relLatticeSlope_bot [Lattice L] [BoundedOrder L] [Preorder K] {rk : L → ℕ} {deg : L → K}
    [IsModularRank rk] [IsConcaveDegree deg] (x : L) :
    relLatticeSlope rk deg ⊥ x = latticeSlope rk deg x := by
  simp [relLatticeSlope_def, latticeSlope_def, IsModularRank.rk_bot (rk := rk),
    IsConcaveDegree.deg_bot (deg := deg)]

end FieldDefs

section FieldSlopes
variable {L K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {rk : L → ℕ} {deg : L → K}

/-- Over a strictly ordered field, `μ(x) ≤ μ(y)` is equivalent to `Δ(x, y) ≤ 0` when
`0 < rk x` and `0 < rk y`. -/
lemma latticeSlope_le_iff_slopeDet_nonpos {x y : L} (hx : 0 < rk x) (hy : 0 < rk y) :
    latticeSlope rk deg x ≤ latticeSlope rk deg y ↔ slopeDet rk deg x y ≤ 0 := by
  rw [latticeSlope_def, latticeSlope_def,
    div_le_div_iff₀ (Nat.cast_pos.mpr hx) (Nat.cast_pos.mpr hy), slopeDet_def, sub_nonpos]

/-- Over a strictly ordered field, `μ(x) < μ(y)` is equivalent to `Δ(x, y) < 0` when
`0 < rk x` and `0 < rk y`. -/
lemma latticeSlope_lt_iff_slopeDet_neg {x y : L} (hx : 0 < rk x) (hy : 0 < rk y) :
    latticeSlope rk deg x < latticeSlope rk deg y ↔ slopeDet rk deg x y < 0 := by
  rw [latticeSlope_def, latticeSlope_def,
    div_lt_div_iff₀ (Nat.cast_pos.mpr hx) (Nat.cast_pos.mpr hy), slopeDet_def, sub_neg]

/-- Over a strictly ordered field, `μ(x) = μ(y)` is equivalent to `Δ(x, y) = 0` when
`0 < rk x` and `0 < rk y`. -/
lemma latticeSlope_eq_iff_slopeDet_eq_zero {x y : L} (hx : 0 < rk x) (hy : 0 < rk y) :
    latticeSlope rk deg x = latticeSlope rk deg y ↔ slopeDet rk deg x y = 0 := by
  rw [le_antisymm_iff, latticeSlope_le_iff_slopeDet_nonpos hx hy,
    latticeSlope_le_iff_slopeDet_nonpos hy hx, slopeDet_swap rk deg y x, neg_nonpos,
    ← le_antisymm_iff]

/-- Over a strictly ordered field, `μ(a, x) ≤ μ(b, y)` is equivalent to
`Δ_rel(a, x; b, y) ≤ 0` when `rk a < rk x` and `rk b < rk y`. -/
lemma relLatticeSlope_le_iff_relSlopeDet_nonpos {a x b y : L}
    (hx : rk a < rk x) (hy : rk b < rk y) :
    relLatticeSlope rk deg a x ≤ relLatticeSlope rk deg b y ↔ relSlopeDet rk deg a x b y ≤ 0 := by
  rw [relLatticeSlope_def, relLatticeSlope_def,
    div_le_div_iff₀ (sub_pos.mpr (Nat.cast_lt.mpr hx)) (sub_pos.mpr (Nat.cast_lt.mpr hy)),
    relSlopeDet_def, sub_nonpos]

/-- Over a strictly ordered field, `μ(a, x) < μ(b, y)` is equivalent to
`Δ_rel(a, x; b, y) < 0` when `rk a < rk x` and `rk b < rk y`. -/
lemma relLatticeSlope_lt_iff_relSlopeDet_neg {a x b y : L}
    (hx : rk a < rk x) (hy : rk b < rk y) :
    relLatticeSlope rk deg a x < relLatticeSlope rk deg b y ↔ relSlopeDet rk deg a x b y < 0 := by
  rw [relLatticeSlope_def, relLatticeSlope_def,
    div_lt_div_iff₀ (sub_pos.mpr (Nat.cast_lt.mpr hx)) (sub_pos.mpr (Nat.cast_lt.mpr hy)),
    relSlopeDet_def, sub_neg]

/-- Over a strictly ordered field, `μ(a, x) = μ(b, y)` is equivalent to
`Δ_rel(a, x; b, y) = 0` when `rk a < rk x` and `rk b < rk y`. -/
lemma relLatticeSlope_eq_iff_relSlopeDet_eq_zero {a x b y : L}
    (hx : rk a < rk x) (hy : rk b < rk y) :
    relLatticeSlope rk deg a x = relLatticeSlope rk deg b y ↔ relSlopeDet rk deg a x b y = 0 := by
  rw [le_antisymm_iff, relLatticeSlope_le_iff_relSlopeDet_nonpos hx hy,
    relLatticeSlope_le_iff_relSlopeDet_nonpos hy hx, relSlopeDet_swap rk deg b y a x, neg_nonpos,
    ← le_antisymm_iff]

end FieldSlopes

section IntervalSemistability
variable {L G : Type*} [Preorder L] [CommRing G] [Preorder G]

/-- An interval `[a, b]` with `a < b` is *slope-semistable* if `relSlopeDet rk deg a x a b ≤ 0`
for every `x` with `a ≤ x` and `x ≤ b`. -/
def IsIntervalSemistable (rk : L → ℕ) (deg : L → G) (a b : L) : Prop :=
  a < b ∧ ∀ x : L, a ≤ x → x ≤ b → relSlopeDet rk deg a x a b ≤ 0

/-- Definitional unfolding of `Order.IsIntervalSemistable`. -/
lemma isIntervalSemistable_def (rk : L → ℕ) (deg : L → G) (a b : L) :
    IsIntervalSemistable rk deg a b =
      (a < b ∧ ∀ x : L, a ≤ x → x ≤ b → relSlopeDet rk deg a x a b ≤ 0) := rfl

/-- Characterization of `Order.IsIntervalSemistable` via `Order.relSlopeDet`. -/
@[grind =]
lemma isIntervalSemistable_iff {rk : L → ℕ} {deg : L → G} {a b : L} :
    IsIntervalSemistable rk deg a b ↔
      a < b ∧ ∀ x : L, a ≤ x → x ≤ b → relSlopeDet rk deg a x a b ≤ 0 := Iff.rfl

/-- An interval `[a, b]` with `a < b` is *slope-stable* if `relSlopeDet rk deg a x a b < 0` for
every strictly intermediate element `a < x < b`. -/
def IsIntervalStable (rk : L → ℕ) (deg : L → G) (a b : L) : Prop :=
  a < b ∧ ∀ x : L, a < x → x < b → relSlopeDet rk deg a x a b < 0

/-- Definitional unfolding of `Order.IsIntervalStable`. -/
lemma isIntervalStable_def (rk : L → ℕ) (deg : L → G) (a b : L) :
    IsIntervalStable rk deg a b =
      (a < b ∧ ∀ x : L, a < x → x < b → relSlopeDet rk deg a x a b < 0) := rfl

/-- Characterization of `Order.IsIntervalStable` via `Order.relSlopeDet`. -/
@[grind =]
lemma isIntervalStable_iff {rk : L → ℕ} {deg : L → G} {a b : L} :
    IsIntervalStable rk deg a b ↔
      a < b ∧ ∀ x : L, a < x → x < b → relSlopeDet rk deg a x a b < 0 := Iff.rfl

/-- Every covering interval `a ⋖ b` is automatically slope-stable. -/
lemma CovBy.isIntervalStable (rk : L → ℕ) (deg : L → G) {a b : L} (hab : a ⋖ b) :
    IsIntervalStable rk deg a b :=
  ⟨hab.lt, fun x hax hxb ↦ (hab.2 (c := x) hax hxb).elim⟩

end IntervalSemistability

section GlobalSemistability
variable {L G : Type*} [Preorder L] [BoundedOrder L] [CommRing G] [Preorder G]

/-- A bounded order `L` is *slope-semistable* when `[⊥, ⊤]` is slope-semistable. -/
def IsLatticeSemistable (rk : L → ℕ) (deg : L → G) : Prop :=
  IsIntervalSemistable rk deg (⊥ : L) (⊤ : L)

/-- Definitional unfolding of `Order.IsLatticeSemistable`. -/
lemma isLatticeSemistable_def (rk : L → ℕ) (deg : L → G) :
    IsLatticeSemistable rk deg = IsIntervalSemistable rk deg (⊥ : L) (⊤ : L) := rfl

/-- Characterization of `Order.IsLatticeSemistable` via `Order.relSlopeDet` on `[⊥, ⊤]`. -/
@[grind =]
lemma isLatticeSemistable_iff {rk : L → ℕ} {deg : L → G} :
    IsLatticeSemistable rk deg ↔ (⊥ : L) < ⊤ ∧ ∀ x : L, relSlopeDet rk deg ⊥ x ⊥ ⊤ ≤ 0 := by
  simp [isLatticeSemistable_def, isIntervalSemistable_iff]

/-- A bounded order `L` is *slope-stable* when `[⊥, ⊤]` is slope-stable. -/
def IsLatticeStable (rk : L → ℕ) (deg : L → G) : Prop :=
  IsIntervalStable rk deg (⊥ : L) (⊤ : L)

/-- Definitional unfolding of `Order.IsLatticeStable`. -/
lemma isLatticeStable_def (rk : L → ℕ) (deg : L → G) :
    IsLatticeStable rk deg = IsIntervalStable rk deg (⊥ : L) (⊤ : L) := rfl

/-- Characterization of `Order.IsLatticeStable` via `Order.relSlopeDet` on strict subelements
of `[⊥, ⊤]`. -/
@[grind =]
lemma isLatticeStable_iff {rk : L → ℕ} {deg : L → G} :
    IsLatticeStable rk deg ↔
      (⊥ : L) < ⊤ ∧ ∀ x : L, ⊥ < x → x < ⊤ → relSlopeDet rk deg ⊥ x ⊥ ⊤ < 0 := by
  simp [isLatticeStable_def, isIntervalStable_iff]

end GlobalSemistability

section SemistabilityBridges

/-- Every slope-stable interval is slope-semistable. -/
lemma IsIntervalStable.isIntervalSemistable {L G : Type*} [PartialOrder L] [CommRing G]
    [PartialOrder G] {rk : L → ℕ} {deg : L → G} {a b : L} (h : IsIntervalStable rk deg a b) :
    IsIntervalSemistable rk deg a b := by
  refine ⟨h.1, fun x hax hxb ↦ ?_⟩
  rcases eq_or_lt_of_le hax with rfl | hax'; · simp
  rcases eq_or_lt_of_le hxb with rfl | hxb'; · simp
  exact (h.2 x hax' hxb').le

/-- Every slope-stable bounded order is slope-semistable. -/
lemma IsLatticeStable.isLatticeSemistable {L G : Type*} [PartialOrder L] [BoundedOrder L]
    [CommRing G] [PartialOrder G] {rk : L → ℕ} {deg : L → G} (h : IsLatticeStable rk deg) :
    IsLatticeSemistable rk deg :=
  IsIntervalStable.isIntervalSemistable h

variable {L G : Type*} [Lattice L] [BoundedOrder L] [CommRing G] [Preorder G]
  {rk : L → ℕ} {deg : L → G} [IsModularRank rk]

/-- Global slope-semistability expressed via `Order.slopeDet` against `⊤`. -/
lemma isLatticeSemistable_iff_slopeDet [IsConcaveDegree deg] :
    IsLatticeSemistable rk deg ↔ (⊥ : L) < ⊤ ∧ ∀ x : L, slopeDet rk deg x ⊤ ≤ 0 := by
  simp [isLatticeSemistable_iff]

/-- Global slope-stability expressed via `Order.slopeDet` against `⊤`. -/
lemma isLatticeStable_iff_slopeDet [IsConcaveDegree deg] :
    IsLatticeStable rk deg ↔ (⊥ : L) < ⊤ ∧ ∀ x : L, ⊥ < x → x < ⊤ → slopeDet rk deg x ⊤ < 0 := by
  simp [isLatticeStable_iff]

/-- Global slope-semistability of the restricted interval `Set.Icc a b` is equivalent to interval
slope-semistability of `[a, b]`. -/
lemma isLatticeSemistable_icc_iff {a b : L} [Fact (a ≤ b)] :
    IsLatticeSemistable (L := Set.Icc a b) (fun z ↦ rk z.val - rk a) (fun z ↦ deg z.val - deg a) ↔
      IsIntervalSemistable rk deg a b := by
  rw [isLatticeSemistable_iff, isIntervalSemistable_iff, ← Subtype.coe_lt_coe,
    Set.Icc.coe_bot, Set.Icc.coe_top]
  refine and_congr_right' ⟨fun h x hax hxb ↦ ?_, fun h z ↦ ?_⟩
  · simpa only [relSlopeDet_icc, Set.Icc.coe_bot, Set.Icc.coe_top] using h ⟨x, hax, hxb⟩
  · simpa only [relSlopeDet_icc, Set.Icc.coe_bot,
    Set.Icc.coe_top] using h z.val z.property.1 z.property.2

/-- Global slope-stability of the restricted interval `Set.Icc a b` is equivalent to interval
slope-stability of `[a, b]`. -/
lemma isLatticeStable_icc_iff {a b : L} [Fact (a ≤ b)] :
    IsLatticeStable (L := Set.Icc a b) (fun z ↦ rk z.val - rk a) (fun z ↦ deg z.val - deg a) ↔
      IsIntervalStable rk deg a b := by
  rw [isLatticeStable_iff, isIntervalStable_iff, ← Subtype.coe_lt_coe,
    Set.Icc.coe_bot, Set.Icc.coe_top]
  refine and_congr_right' ⟨fun h x hax hxb ↦ ?_, fun h z hbz hzt ↦ ?_⟩
  · simpa only [relSlopeDet_icc, Set.Icc.coe_bot, Set.Icc.coe_top] using
      h ⟨x, hax.le, hxb.le⟩ hax hxb
  · simpa only [relSlopeDet_icc, Set.Icc.coe_bot, Set.Icc.coe_top] using h z.val hbz hzt

end SemistabilityBridges

/-! ### Section 2: See-Saw Equivalences and the Modular Diamond Slope Inequality -/

section SeeSawAndDiamond

/-- First see-saw identity: `Δ_rel(a, x; a, b) = Δ_rel(a, x; x, b)`. -/
lemma relSlopeDet_eq_left {L G : Type*} [CommRing G] (rk : L → ℕ) (deg : L → G) (a x b : L) :
    relSlopeDet rk deg a x a b = relSlopeDet rk deg a x x b := by simp only [relSlopeDet_def]; ring

/-- Second see-saw identity: `Δ_rel(a, x; a, b) = Δ_rel(a, b; x, b)`. -/
lemma relSlopeDet_eq_right {L G : Type*} [CommRing G] (rk : L → ℕ) (deg : L → G) (a x b : L) :
    relSlopeDet rk deg a x a b = relSlopeDet rk deg a b x b := by simp only [relSlopeDet_def]; ring

section FieldSeeSaw

variable {L K : Type*} [Preorder L] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {rk : L → ℕ} {a x b : L}

/-- Left see-saw `≤` equivalence when `rk` is strictly monotone and `a < x < b`:
`μ(a, x) ≤ μ(a, b) ↔ μ(a, x) ≤ μ(x, b)`. -/
lemma relLatticeSlope_le_seesaw_left (hrk : StrictMono rk) (deg : L → K) (hax : a < x)
    (hxb : x < b) :
    relLatticeSlope rk deg a x ≤ relLatticeSlope rk deg a b ↔
      relLatticeSlope rk deg a x ≤ relLatticeSlope rk deg x b := by
  rw [relLatticeSlope_le_iff_relSlopeDet_nonpos (hrk hax) (hrk (hax.trans hxb)),
    relLatticeSlope_le_iff_relSlopeDet_nonpos (hrk hax) (hrk hxb), relSlopeDet_eq_left]

/-- Right see-saw `≤` equivalence when `rk` is strictly monotone and `a < x < b`:
`μ(a, x) ≤ μ(x, b) ↔ μ(a, b) ≤ μ(x, b)`. -/
lemma relLatticeSlope_le_seesaw_right (hrk : StrictMono rk) (deg : L → K) (hax : a < x)
    (hxb : x < b) :
    relLatticeSlope rk deg a x ≤ relLatticeSlope rk deg x b ↔
      relLatticeSlope rk deg a b ≤ relLatticeSlope rk deg x b := by
  rw [relLatticeSlope_le_iff_relSlopeDet_nonpos (hrk hax) (hrk hxb),
    relLatticeSlope_le_iff_relSlopeDet_nonpos (hrk (hax.trans hxb)) (hrk hxb),
    ← relSlopeDet_eq_left, relSlopeDet_eq_right]

/-- Left see-saw `<` equivalence when `rk` is strictly monotone and `a < x < b`:
`μ(a, x) < μ(a, b) ↔ μ(a, x) < μ(x, b)`. -/
lemma relLatticeSlope_lt_seesaw_left (hrk : StrictMono rk) (deg : L → K) (hax : a < x)
    (hxb : x < b) :
    relLatticeSlope rk deg a x < relLatticeSlope rk deg a b ↔
      relLatticeSlope rk deg a x < relLatticeSlope rk deg x b := by
  rw [relLatticeSlope_lt_iff_relSlopeDet_neg (hrk hax) (hrk (hax.trans hxb)),
    relLatticeSlope_lt_iff_relSlopeDet_neg (hrk hax) (hrk hxb), relSlopeDet_eq_left]

/-- Right see-saw `<` equivalence when `rk` is strictly monotone and `a < x < b`:
`μ(a, x) < μ(x, b) ↔ μ(a, b) < μ(x, b)`. -/
lemma relLatticeSlope_lt_seesaw_right (hrk : StrictMono rk) (deg : L → K) (hax : a < x)
    (hxb : x < b) :
    relLatticeSlope rk deg a x < relLatticeSlope rk deg x b ↔
      relLatticeSlope rk deg a b < relLatticeSlope rk deg x b := by
  rw [relLatticeSlope_lt_iff_relSlopeDet_neg (hrk hax) (hrk hxb),
    relLatticeSlope_lt_iff_relSlopeDet_neg (hrk (hax.trans hxb)) (hrk hxb),
    ← relSlopeDet_eq_left, relSlopeDet_eq_right]

/-- Left see-saw `=` equivalence when `rk` is strictly monotone and `a < x < b`:
`μ(a, x) = μ(a, b) ↔ μ(a, x) = μ(x, b)`. -/
lemma relLatticeSlope_eq_seesaw_left (hrk : StrictMono rk) (deg : L → K) (hax : a < x)
    (hxb : x < b) :
    relLatticeSlope rk deg a x = relLatticeSlope rk deg a b ↔
      relLatticeSlope rk deg a x = relLatticeSlope rk deg x b := by
  rw [relLatticeSlope_eq_iff_relSlopeDet_eq_zero (hrk hax) (hrk (hax.trans hxb)),
    relLatticeSlope_eq_iff_relSlopeDet_eq_zero (hrk hax) (hrk hxb), relSlopeDet_eq_left]

/-- Right see-saw `=` equivalence when `rk` is strictly monotone and `a < x < b`:
`μ(a, x) = μ(x, b) ↔ μ(a, b) = μ(x, b)`. -/
lemma relLatticeSlope_eq_seesaw_right (hrk : StrictMono rk) (deg : L → K) (hax : a < x)
    (hxb : x < b) :
    relLatticeSlope rk deg a x = relLatticeSlope rk deg x b ↔
      relLatticeSlope rk deg a b = relLatticeSlope rk deg x b := by
  rw [relLatticeSlope_eq_iff_relSlopeDet_eq_zero (hrk hax) (hrk hxb),
    relLatticeSlope_eq_iff_relSlopeDet_eq_zero (hrk (hax.trans hxb)) (hrk hxb),
    ← relSlopeDet_eq_left, relSlopeDet_eq_right]

end FieldSeeSaw

section OrderedRingTrans

variable {L G : Type*} [CommRing G] [LinearOrder G] [IsStrictOrderedRing G]
  {rk : L → ℕ} {deg : L → G}

/-- Transitivity of nonpositive relative slope determinants across pairs with nonnegative rank
differences and strictly positive middle rank difference. -/
lemma relSlopeDet_nonpos_trans {a₁ b₁ a₂ b₂ a₃ b₃ : L}
    (h₁ : rk a₁ ≤ rk b₁) (h₂ : rk a₂ < rk b₂) (h₃ : rk a₃ ≤ rk b₃)
    (h₁₂ : relSlopeDet rk deg a₁ b₁ a₂ b₂ ≤ 0) (h₂₃ : relSlopeDet rk deg a₂ b₂ a₃ b₃ ≤ 0) :
    relSlopeDet rk deg a₁ b₁ a₃ b₃ ≤ 0 := by
  have hr₁ : (0 : G) ≤ (rk b₁ : G) - (rk a₁ : G) := sub_nonneg.mpr (Nat.cast_le.mpr h₁)
  have hr₂ : (0 : G) < (rk b₂ : G) - (rk a₂ : G) := sub_pos.mpr (Nat.cast_lt.mpr h₂)
  have hr₃ : (0 : G) ≤ (rk b₃ : G) - (rk a₃ : G) := sub_nonneg.mpr (Nat.cast_le.mpr h₃)
  refine nonpos_of_mul_nonpos_left ?_ hr₂
  rw [relSlopeDet_mul_sub]
  exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg h₁₂ hr₃) (mul_nonpos_of_nonpos_of_nonneg h₂₃ hr₁)

/-- Strict transitivity: a nonpositive followed by a strictly negative relative slope determinant
yields a strictly negative relative slope determinant under positive rank differences. -/
lemma relSlopeDet_neg_of_nonpos_of_neg {a₁ b₁ a₂ b₂ a₃ b₃ : L}
    (h₁ : rk a₁ < rk b₁) (h₂ : rk a₂ < rk b₂) (h₃ : rk a₃ < rk b₃)
    (h₁₂ : relSlopeDet rk deg a₁ b₁ a₂ b₂ ≤ 0) (h₂₃ : relSlopeDet rk deg a₂ b₂ a₃ b₃ < 0) :
    relSlopeDet rk deg a₁ b₁ a₃ b₃ < 0 := by
  have hr₁ : (0 : G) < (rk b₁ : G) - (rk a₁ : G) := sub_pos.mpr (Nat.cast_lt.mpr h₁)
  have hr₂ : (0 : G) < (rk b₂ : G) - (rk a₂ : G) := sub_pos.mpr (Nat.cast_lt.mpr h₂)
  have hr₃ : (0 : G) < (rk b₃ : G) - (rk a₃ : G) := sub_pos.mpr (Nat.cast_lt.mpr h₃)
  refine neg_of_mul_neg_left ?_ hr₂.le
  rw [relSlopeDet_mul_sub]
  exact add_lt_of_le_of_neg (mul_nonpos_of_nonpos_of_nonneg h₁₂ hr₃.le)
    (mul_neg_of_neg_of_pos h₂₃ hr₁)

/-- Transitivity of strictly positive relative slope determinants under positive rank
differences. -/
lemma relSlopeDet_pos_trans {a₁ b₁ a₂ b₂ a₃ b₃ : L}
    (h₁ : rk a₁ < rk b₁) (h₂ : rk a₂ < rk b₂) (h₃ : rk a₃ < rk b₃)
    (h₁₂ : 0 < relSlopeDet rk deg a₁ b₁ a₂ b₂) (h₂₃ : 0 < relSlopeDet rk deg a₂ b₂ a₃ b₃) :
    0 < relSlopeDet rk deg a₁ b₁ a₃ b₃ := by
  rw [relSlopeDet_swap rk deg a₁ b₁ a₃ b₃, Left.neg_pos_iff]
  exact relSlopeDet_neg_of_nonpos_of_neg h₃ h₂ h₁
    (by rw [relSlopeDet_swap]; exact neg_nonpos.mpr h₂₃.le)
    (by rw [relSlopeDet_swap]; exact neg_neg_iff_pos.mpr h₁₂)

end OrderedRingTrans

section Diamond

variable {L G : Type*} [Lattice L] [BoundedOrder L] [CommRing G] [LinearOrder G]
  [IsStrictOrderedRing G] {rk : L → ℕ} {deg : L → G} [IsModularRank rk] [IsConcaveDegree deg]

/-- Equal-slope transitivity of interval semistability: if `[a, x]` and `[x, b]` are
slope-semistable with `relSlopeDet rk deg a x x b = 0`, then `[a, b]` is slope-semistable. -/
theorem IsIntervalSemistable.trans_of_relSlopeDet_eq_zero {a x b : L}
    (hax : IsIntervalSemistable rk deg a x) (hxb : IsIntervalSemistable rk deg x b)
    (heq : relSlopeDet rk deg a x x b = 0) : IsIntervalSemistable rk deg a b := by
  have hab : a < b := hax.1.trans hxb.1
  refine ⟨hab, fun z haz hzb ↦ ?_⟩
  set u := z ⊓ x; set v := z ⊔ x
  have hau : a ≤ u := le_inf haz hax.1.le
  have heq_l : relSlopeDet rk deg a x a b = 0 := (relSlopeDet_eq_left rk deg a x b).trans heq
  have heq_r : relSlopeDet rk deg x b a b = 0 := by
    rw [relSlopeDet_swap, ← relSlopeDet_eq_right, heq_l, neg_zero]
  have hu_ab := relSlopeDet_nonpos_trans (IsModularRank.monotone hau)
    (IsModularRank.strictMono hax.1) (IsModularRank.monotone hab.le)
    (hax.2 u hau inf_le_right) heq_l.le
  have hv_ab := relSlopeDet_nonpos_trans (IsModularRank.monotone le_sup_right)
    (IsModularRank.strictMono hxb.1) (IsModularRank.monotone hab.le)
    (hxb.2 v le_sup_right (sup_le hzb hxb.1.le)) heq_r.le
  have hrk : (rk v : G) + (rk u : G) = (rk z : G) + (rk x : G) := by
    simpa only [Nat.cast_add] using
      congrArg (Nat.cast (R := G)) (IsModularRank.rk_sup_add_rk_inf (rk := rk) z x)
  have hdeg : deg z - deg a ≤ (deg u - deg a) + (deg v - deg x) := by
    have hc := IsConcaveDegree.deg_add_le_sup_inf (deg := deg) z x
    calc deg z - deg a
        = (deg z + deg x) - (deg a + deg x) := by abel
      _ ≤ (deg v + deg u) - (deg a + deg x) := sub_le_sub_right hc _
      _ = (deg u - deg a) + (deg v - deg x) := by abel
  have hr : (0 : G) ≤ (rk b : G) - (rk a : G) :=
    sub_nonneg.mpr (Nat.cast_le.mpr (IsModularRank.monotone hab.le))
  have hmul := mul_le_mul_of_nonneg_right hdeg hr
  have hrk_sub : ((rk z : G) - (rk a : G)) =
      ((rk u : G) - (rk a : G)) + ((rk v : G) - (rk x : G)) := by
    calc (rk z : G) - (rk a : G)
        = ((rk z : G) + (rk x : G)) - (rk a : G) - (rk x : G) := by ring
      _ = ((rk v : G) + (rk u : G)) - (rk a : G) - (rk x : G) := by rw [hrk]
      _ = ((rk u : G) - (rk a : G)) + ((rk v : G) - (rk x : G)) := by ring
  refine le_trans ?_ (add_nonpos hu_ab hv_ab)
  calc relSlopeDet rk deg a z a b
      = (deg z - deg a) * ((rk b : G) - (rk a : G)) -
          (deg b - deg a) * (((rk u : G) - (rk a : G)) + ((rk v : G) - (rk x : G))) := by
        rw [relSlopeDet_def, hrk_sub]
    _ ≤ ((deg u - deg a) + (deg v - deg x)) * ((rk b : G) - (rk a : G)) -
          (deg b - deg a) * (((rk u : G) - (rk a : G)) + ((rk v : G) - (rk x : G))) :=
        sub_le_sub_right hmul _
    _ = relSlopeDet rk deg a u a b + relSlopeDet rk deg x v a b := by
        simp only [relSlopeDet_def]; ring

/-- Modular diamond slope inequality: `relSlopeDet rk deg (x ⊓ y) x y (x ⊔ y) ≤ 0`. -/
theorem relSlopeDet_inf_sup_nonpos (x y : L) :
    relSlopeDet rk deg (x ⊓ y) x y (x ⊔ y) ≤ 0 := by
  have hr_eq : (rk (x ⊔ y) : G) - (rk y : G) = (rk x : G) - (rk (x ⊓ y) : G) :=
    (rk_sub_rk_inf_eq_rk_sup_sub_rk (G := G) (rk := rk) x y).symm
  have hr_nonneg : (0 : G) ≤ (rk x : G) - (rk (x ⊓ y) : G) :=
    sub_nonneg.mpr (Nat.cast_le.mpr (IsModularRank.monotone inf_le_left))
  have hdeg : (deg x - deg (x ⊓ y)) - (deg (x ⊔ y) - deg y) ≤ 0 := by
    have hc := IsConcaveDegree.deg_add_le_sup_inf (deg := deg) x y
    calc (deg x - deg (x ⊓ y)) - (deg (x ⊔ y) - deg y)
        = (deg x + deg y) - (deg (x ⊔ y) + deg (x ⊓ y)) := by abel
      _ ≤ 0 := sub_nonpos.mpr hc
  calc relSlopeDet rk deg (x ⊓ y) x y (x ⊔ y)
      = ((deg x - deg (x ⊓ y)) - (deg (x ⊔ y) - deg y)) *
          ((rk x : G) - (rk (x ⊓ y) : G)) := by rw [relSlopeDet_def, hr_eq]; ring
    _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hdeg hr_nonneg

end Diamond

end SeeSawAndDiamond

/-! ### Section 3: Authentic Nontrivial Witnesses on `Submodule ℚ (Fin 2 → ℚ)` -/

section Witnesses

private abbrev PlaneQ := Fin 2 → ℚ

private def planeLine : Submodule ℚ PlaneQ :=
  LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 1)

private lemma planeLine_bot_lt : (⊥ : Submodule ℚ PlaneQ) < planeLine := by
  rw [bot_lt_iff_ne_bot]
  intro h
  have hm : (Pi.single 0 (1 : ℚ) : PlaneQ) ∈ planeLine := by simp [planeLine]
  rw [h, Submodule.mem_bot] at hm
  have := congrFun hm 0
  simp at this

private lemma planeLine_lt_top : planeLine < (⊤ : Submodule ℚ PlaneQ) := by
  rw [lt_top_iff_ne_top]
  intro h
  have hm : (Pi.single 1 (1 : ℚ) : PlaneQ) ∈ (⊤ : Submodule ℚ PlaneQ) := Submodule.mem_top
  rw [← h] at hm
  change Pi.single (M := fun _ : Fin 2 ↦ ℚ) 1 (1 : ℚ) 1 = 0 at hm
  simp at hm

private lemma finrank_planeLine : Module.finrank ℚ planeLine = 1 := by
  have h₁ : 0 < Module.finrank ℚ planeLine := by
    simpa using Submodule.finrank_lt_finrank_of_lt planeLine_bot_lt
  have h₂ : Module.finrank ℚ planeLine < 2 := by
    simpa [PlaneQ] using Submodule.finrank_lt_finrank_of_lt planeLine_lt_top
  omega

private noncomputable def planeStableDeg (W : Submodule ℚ PlaneQ) : ℤ := by
  classical
  exact if W = ⊤ then 1 else 0

private lemma isConcaveDegree_planeStableDeg : IsConcaveDegree planeStableDeg where
  deg_bot := by
    have hne : (⊥ : Submodule ℚ PlaneQ) ≠ ⊤ := (planeLine_bot_lt.trans planeLine_lt_top).ne
    simp [planeStableDeg, hne]
  deg_add_le_sup_inf x y := by
    classical
    by_cases hx : x = ⊤ <;> by_cases hy : y = ⊤ <;> simp [planeStableDeg, hx, hy]
    split_ifs <;> omega

private noncomputable def planeDestabDeg (W : Submodule ℚ PlaneQ) : ℤ :=
  (Module.finrank ℚ (W ⊓ planeLine : Submodule ℚ PlaneQ) : ℤ)

private lemma isConcaveDegree_planeDestabDeg : IsConcaveDegree planeDestabDeg :=
  IsConcaveDegree.of_rk_inf (G := ℤ) (fun W : Submodule ℚ PlaneQ ↦ Module.finrank ℚ W) planeLine

/-- Authentic `[Nontrivial]` positive and negative witnesses on `Submodule ℚ (Fin 2 → ℚ)` for
`Order.IsModularRank`, `Order.IsConcaveDegree`, `Order.IsModularDegree`, `Order.IsLatticeStable`,
and `Order.IsLatticeSemistable`. -/
theorem exists_submodule_rat_fin_two_slopeLattice_witnesses :
    Nontrivial (Submodule ℚ (Fin 2 → ℚ)) ∧
      (∃ rk : Submodule ℚ (Fin 2 → ℚ) → ℕ, IsModularRank rk) ∧
      (∃ rk : Submodule ℚ (Fin 2 → ℚ) → ℕ, ¬ IsModularRank rk) ∧
      (∃ deg : Submodule ℚ (Fin 2 → ℚ) → ℤ, IsConcaveDegree deg ∧ ¬ IsModularDegree deg) ∧
      (∃ deg : Submodule ℚ (Fin 2 → ℚ) → ℤ, ¬ IsConcaveDegree deg) ∧
      (∃ (rk : Submodule ℚ (Fin 2 → ℚ) → ℕ) (deg : Submodule ℚ (Fin 2 → ℚ) → ℤ),
        IsModularRank rk ∧ IsConcaveDegree deg ∧ IsLatticeStable rk deg) ∧
      (∃ (rk : Submodule ℚ (Fin 2 → ℚ) → ℕ) (deg : Submodule ℚ (Fin 2 → ℚ) → ℤ),
        IsModularRank rk ∧ IsModularDegree deg ∧
          IsLatticeSemistable rk deg ∧ ¬ IsLatticeStable rk deg) ∧
      (∃ (rk : Submodule ℚ (Fin 2 → ℚ) → ℕ) (deg : Submodule ℚ (Fin 2 → ℚ) → ℤ),
        IsModularRank rk ∧ IsConcaveDegree deg ∧ ¬ IsLatticeSemistable rk deg) := by
  let rkQ : Submodule ℚ PlaneQ → ℕ := fun W ↦ Module.finrank ℚ W
  have hrkQ : IsModularRank rkQ := Submodule.instIsModularRankFinrank
  have hbt_top : (⊥ : Submodule ℚ PlaneQ) < ⊤ := planeLine_bot_lt.trans planeLine_lt_top
  refine ⟨⟨⟨⊥, ⊤, hbt_top.ne⟩⟩, ⟨rkQ, hrkQ⟩, ⟨fun _ ↦ 0, fun h ↦ ?_⟩,
    ⟨planeStableDeg, isConcaveDegree_planeStableDeg, fun hmod ↦ ?_⟩,
    ⟨fun _ ↦ 1, fun hc ↦ by simpa using hc.deg_bot⟩,
    ⟨rkQ, planeStableDeg, hrkQ, isConcaveDegree_planeStableDeg, ?_⟩,
    ⟨rkQ, fun _ ↦ 0, hrkQ, ⟨rfl, fun _ _ ↦ rfl⟩, ?_, ?_⟩,
    ⟨rkQ, planeDestabDeg, hrkQ, isConcaveDegree_planeDestabDeg, ?_⟩⟩
  · exact (h.strictMono hbt_top).ne rfl
  · let line1 : Submodule ℚ PlaneQ :=
      LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 0)
    have hl1_ne_top : line1 ≠ ⊤ := by
      intro h
      have hm : (Pi.single 0 (1 : ℚ) : PlaneQ) ∈ (⊤ : Submodule ℚ PlaneQ) := Submodule.mem_top
      rw [← h] at hm
      change Pi.single (M := fun _ : Fin 2 ↦ ℚ) 0 (1 : ℚ) 0 = 0 at hm
      simp at hm
    have hsup_top : planeLine ⊔ line1 = ⊤ := Submodule.eq_top_iff'.mpr fun v ↦ by
      have hv : v = Pi.single 0 (v 0) + Pi.single 1 (v 1) := by
        ext j; fin_cases j <;> simp
      rw [hv]
      exact Submodule.add_mem_sup (by simp [planeLine]) (by simp [line1])
    have hmod_eq := hmod.deg_sup_add_deg_inf planeLine line1
    rw [hsup_top] at hmod_eq
    have hp0 : planeStableDeg planeLine = 0 := by simp [planeStableDeg, planeLine_lt_top.ne]
    have hl0 : planeStableDeg line1 = 0 := by simp [planeStableDeg, hl1_ne_top]
    have ht1 : planeStableDeg ⊤ = 1 := by simp [planeStableDeg]
    have hinf_ne : planeLine ⊓ line1 ≠ ⊤ :=
      (lt_of_le_of_lt inf_le_left planeLine_lt_top).ne
    have hi0 : planeStableDeg (planeLine ⊓ line1) = 0 := by simp [planeStableDeg, hinf_ne]
    omega
  · have : IsConcaveDegree planeStableDeg := isConcaveDegree_planeStableDeg
    rw [isLatticeStable_iff_slopeDet]
    refine ⟨hbt_top, fun W hW₀ hW₁ ↦ ?_⟩
    have hW_deg : planeStableDeg W = 0 := by simp [planeStableDeg, hW₁.ne]
    have htop_deg : planeStableDeg ⊤ = 1 := by simp [planeStableDeg]
    have hW_rk : 0 < rkQ W := IsModularRank.rk_pos_iff.mpr hW₀
    rw [slopeDet_def, hW_deg, htop_deg]
    omega
  · exact ⟨hbt_top, fun _ ↦ by simp [relSlopeDet_def]⟩
  · intro hst
    exact (hst.2 planeLine planeLine_bot_lt planeLine_lt_top).ne (by simp [relSlopeDet_def])
  · intro hss
    have : IsConcaveDegree planeDestabDeg := isConcaveDegree_planeDestabDeg
    have hle := (isLatticeSemistable_iff_slopeDet.mp hss).2 planeLine
    have hd_line : planeDestabDeg planeLine = 1 := by
      rw [planeDestabDeg, inf_idem, finrank_planeLine]; rfl
    have hd_top : planeDestabDeg ⊤ = 1 := by
      rw [planeDestabDeg, top_inf_eq, finrank_planeLine]; rfl
    have hrk_top : rkQ ⊤ = 2 := by simp [rkQ, PlaneQ]
    have hrk_line : rkQ planeLine = 1 := finrank_planeLine
    rw [slopeDet_def, hd_line, hd_top, hrk_top, hrk_line] at hle
    omega

end Witnesses

end Order
