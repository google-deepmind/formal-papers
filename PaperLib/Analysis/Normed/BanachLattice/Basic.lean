module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Operator.Basic

import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.Normed.Lp.PiLp.Dual
import TauCeti.Analysis.Normed.Lp.PiLp.Lipschitz
import TauCeti.Analysis.Normed.Lp.PiLp.ModuleTopology
import TauCeti.Analysis.Normed.Lp.PiLp.Sign
import TauCeti.Analysis.Normed.Lp.PiLp.Submodule
import TauCeti.Analysis.Normed.Lp.PiLp.Topology

/-!
# Normed Riesz Spaces, Abstract M- and L-Norms, and Solid Norm Calculus

This module develops foundational Banach-lattice infrastructure on Mathlib's solid-norm typeclass
(`HasSolidNorm`): coordinatewise lattice, ordered-monoid, scalar-monotonicity, and solid-norm
instances on `WithLp`, finite `Pi`, and finite `PiLp` products; Kakutani abstract `M`-norms
(`HasAMNorm`) and abstract `L`-norms (`HasALNorm`) with `ℝ`, finite `Pi`, and `PiLp 1` instances;
solid-norm monotonicity, disjoint norm identities, and solidity of closures; and the positive
unit-ball operator norm formula for continuous positive linear operators.

## Main declarations

- `WithLp.instLattice`, `WithLp.ofLp_le_ofLp`, `WithLp.toLp_le_toLp`, `WithLp.ofLp_sup`,
  `WithLp.ofLp_inf`, `WithLp.toLp_sup`, `WithLp.toLp_inf`, `WithLp.instIsOrderedAddMonoid`,
  `WithLp.instPosSMulMono`, `Pi.instHasSolidNorm`, `PiLp.instHasSolidNorm`: coordinatewise order
  and solid-norm instances on `WithLp`, finite `Pi`, and `PiLp`.
- `HasAMNorm`, `hasAMNorm_iff`, `norm_sup_eq_max_of_nonneg`, `Real.instHasAMNorm`,
  `Pi.instHasAMNorm`: abstract `M`-norms (`‖x ⊔ y‖ = max ‖x‖ ‖y‖` for `0 ≤ x, y`).
- `HasALNorm`, `hasALNorm_iff`, `norm_add_eq_add_of_nonneg`, `Real.instHasALNorm`,
  `PiLp.instOneHasALNorm`: abstract `L`-norms (`‖x + y‖ = ‖x‖ + ‖y‖` for `0 ≤ x, y`).
- `norm_le_norm_of_nonneg_of_le`, `norm_add_eq_norm_sub_of_abs_inf_eq_zero`,
  `norm_add_eq_norm_abs_add_abs_of_abs_inf_eq_zero`,
  `norm_add_eq_norm_abs_sup_abs_of_abs_inf_eq_zero`, `LatticeOrderedAddCommGroup.IsSolid.closure`:
  solid norm calculus, disjoint norm identities, and closure stability of solid sets.
- `ContinuousLinearMap.nonempty_norm_image_nonneg_closedBall`,
  `ContinuousLinearMap.bddAbove_norm_image_nonneg_closedBall`,
  `ContinuousLinearMap.opNorm_eq_sSup_nonneg_closedBall`: positive unit-ball operator norm
  realization for continuous positive linear operators.

## References

* Roger Arnau, Jose M. Calabuig, Ezgi Erdoğan, Enrique A. Sánchez Pérez, *Approximation of
  almost diagonal non-linear maps by lattice Lipschitz operators*, arXiv:2307.00927 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped ENNReal

/-! ### Coordinatewise Order and Solid Norm Instances on `WithLp` and `Pi` -/

namespace WithLp

/-- Coordinatewise lattice structure on `WithLp p V` inherited from `V`. -/
instance instLattice {p : ℝ≥0∞} {V : Type*} [Lattice V] : Lattice (WithLp p V) :=
  (WithLp.equiv p V).lattice

/-- Order comparison on `WithLp p V` agrees with comparison of underlying `ofLp` values. -/
@[simp, grind =]
lemma ofLp_le_ofLp {p : ℝ≥0∞} {V : Type*} [Lattice V] {x y : WithLp p V} :
    x.ofLp ≤ y.ofLp ↔ x ≤ y := Iff.rfl

/-- Order comparison on `WithLp.toLp p x` and `WithLp.toLp p y` agrees with comparison on `V`. -/
@[simp, grind =]
lemma toLp_le_toLp {p : ℝ≥0∞} {V : Type*} [Lattice V] {x y : V} :
    WithLp.toLp p x ≤ WithLp.toLp p y ↔ x ≤ y := Iff.rfl

/-- Underlying `ofLp` value of a join in `WithLp p V` is the join in `V`. -/
@[simp, grind =]
lemma ofLp_sup {p : ℝ≥0∞} {V : Type*} [Lattice V] (x y : WithLp p V) :
    (x ⊔ y).ofLp = x.ofLp ⊔ y.ofLp := rfl

/-- Underlying `ofLp` value of a meet in `WithLp p V` is the meet in `V`. -/
@[simp, grind =]
lemma ofLp_inf {p : ℝ≥0∞} {V : Type*} [Lattice V] (x y : WithLp p V) :
    (x ⊓ y).ofLp = x.ofLp ⊓ y.ofLp := rfl

/-- `WithLp.toLp p` preserves joins. -/
@[simp, grind =]
lemma toLp_sup {p : ℝ≥0∞} {V : Type*} [Lattice V] (x y : V) :
    WithLp.toLp p (x ⊔ y) = WithLp.toLp p x ⊔ WithLp.toLp p y := rfl

/-- `WithLp.toLp p` preserves meets. -/
@[simp, grind =]
lemma toLp_inf {p : ℝ≥0∞} {V : Type*} [Lattice V] (x y : V) :
    WithLp.toLp p (x ⊓ y) = WithLp.toLp p x ⊓ WithLp.toLp p y := rfl

/-- Translation-invariant ordered additive monoid structure on `WithLp p V`. -/
instance instIsOrderedAddMonoid {p : ℝ≥0∞} {V : Type*} [AddCommGroup V] [Lattice V]
    [IsOrderedAddMonoid V] : IsOrderedAddMonoid (WithLp p V) :=
  Function.Injective.isOrderedAddMonoid WithLp.ofLp (fun _ _ ↦ rfl) .rfl

/-- Nonnegative scalar monotonicity on `WithLp p V`. -/
instance instPosSMulMono {p : ℝ≥0∞} {R V : Type*} [Zero R] [Preorder R]
    [AddCommGroup V] [Lattice V] [SMulZeroClass R V] [PosSMulMono R V] :
    PosSMulMono R (WithLp p V) :=
  PosSMulMono.lift WithLp.ofLp .rfl (fun _ _ ↦ rfl)

end WithLp

namespace Pi

/-- Dependent finite `Pi` products of normed lattices with solid norms have a solid supremum norm,
generalizing `Mathlib`'s scalar `HasSolidNorm (ι → ℝ)`. -/
instance instHasSolidNorm {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, Lattice (E i)] [∀ i, HasSolidNorm (E i)] :
    HasSolidNorm (∀ i, E i) where
  solid _ y h := (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr fun i ↦
    (HasSolidNorm.solid (h i)).trans (norm_le_pi_norm y i)

end Pi

namespace PiLp

/-- Finite `L^p` products (`1 ≤ p`) of normed lattices with solid norms have a solid norm. -/
instance instHasSolidNorm {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, Lattice (E i)]
    [∀ i, HasSolidNorm (E i)] : HasSolidNorm (PiLp p E) where
  solid _ _ h := PiLp.norm_mono fun i ↦ HasSolidNorm.solid (h i)

end PiLp

/-! ### Abstract M-Norms and Abstract L-Norms -/

/-- A seminormed lattice `E` has an *abstract `M`-norm* (`AM`-norm) if
`‖x ⊔ y‖ = max ‖x‖ ‖y‖` for all `0 ≤ x` and `0 ≤ y`. -/
class HasAMNorm (E : Type*) [SeminormedAddCommGroup E] [Lattice E] : Prop where
  /-- Supremum of nonnegative vectors has norm equal to the maximum of their norms. -/
  norm_sup_eq_max : ∀ ⦃x y : E⦄, 0 ≤ x → 0 ≤ y → ‖x ⊔ y‖ = max ‖x‖ ‖y‖

/-- Defining equivalence for `HasAMNorm`. -/
@[grind =]
theorem hasAMNorm_iff (E : Type*) [SeminormedAddCommGroup E] [Lattice E] :
    HasAMNorm E ↔
      ∀ ⦃x y : E⦄, 0 ≤ x → 0 ≤ y → ‖x ⊔ y‖ = max ‖x‖ ‖y‖ :=
  ⟨fun h ↦ h.norm_sup_eq_max, fun h ↦ ⟨h⟩⟩

/-- In a seminormed lattice with `HasAMNorm`, `‖x ⊔ y‖ = max ‖x‖ ‖y‖` for `0 ≤ x, y`. -/
theorem norm_sup_eq_max_of_nonneg {E : Type*} [SeminormedAddCommGroup E] [Lattice E] [HasAMNorm E]
    {x y : E} (hx : 0 ≤ x) (hy : 0 ≤ y) : ‖x ⊔ y‖ = max ‖x‖ ‖y‖ :=
  HasAMNorm.norm_sup_eq_max hx hy

/-- A seminormed partially ordered group `E` has an *abstract `L`-norm* (`AL`-norm) if
`‖x + y‖ = ‖x‖ + ‖y‖` for all `0 ≤ x` and `0 ≤ y`. -/
class HasALNorm (E : Type*) [SeminormedAddCommGroup E] [PartialOrder E] : Prop where
  /-- Addition of nonnegative vectors is norm-additive. -/
  norm_add_eq_add : ∀ ⦃x y : E⦄, 0 ≤ x → 0 ≤ y → ‖x + y‖ = ‖x‖ + ‖y‖

/-- Defining equivalence for `HasALNorm`. -/
@[grind =]
theorem hasALNorm_iff (E : Type*) [SeminormedAddCommGroup E] [PartialOrder E] :
    HasALNorm E ↔ ∀ ⦃x y : E⦄, 0 ≤ x → 0 ≤ y → ‖x + y‖ = ‖x‖ + ‖y‖ :=
  ⟨fun h ↦ h.norm_add_eq_add, fun h ↦ ⟨h⟩⟩

/-- In a seminormed partially ordered group with `HasALNorm`, `‖x + y‖ = ‖x‖ + ‖y‖` for
`0 ≤ x, y`. -/
theorem norm_add_eq_add_of_nonneg {E : Type*} [SeminormedAddCommGroup E] [PartialOrder E]
    [HasALNorm E] {x y : E} (hx : 0 ≤ x) (hy : 0 ≤ y) : ‖x + y‖ = ‖x‖ + ‖y‖ :=
  HasALNorm.norm_add_eq_add hx hy

namespace Real

/-- The real line `ℝ` carries an abstract `M`-norm. -/
instance instHasAMNorm : HasAMNorm ℝ where
  norm_sup_eq_max _ _ hx hy := by
    simp [Real.norm_eq_abs, abs_of_nonneg hx, abs_of_nonneg hy,
      abs_of_nonneg (le_sup_of_le_left hx)]

/-- The real line `ℝ` carries an abstract `L`-norm. -/
instance instHasALNorm : HasALNorm ℝ where
  norm_add_eq_add _ _ hx hy := by
    simp [Real.norm_eq_abs, abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (add_nonneg hx hy)]

end Real

namespace Pi

/-- Finite `Pi` products of `AM`-seminormed lattices carry an abstract `M`-norm under the sup norm.
-/
instance instHasAMNorm {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, SeminormedAddCommGroup (E i)] [∀ i, Lattice (E i)]
    [∀ i, HasAMNorm (E i)] : HasAMNorm (∀ i, E i) where
  norm_sup_eq_max x y hx hy := le_antisymm
    ((pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg x))).mpr fun i ↦ by
      rw [Pi.sup_apply, HasAMNorm.norm_sup_eq_max (hx i) (hy i)]
      exact max_le_max (norm_le_pi_norm x i) (norm_le_pi_norm y i))
    (max_le
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦
        (le_max_left ‖x i‖ ‖y i‖).trans
          ((HasAMNorm.norm_sup_eq_max (hx i) (hy i)).symm.trans_le (norm_le_pi_norm (x ⊔ y) i)))
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦
        (le_max_right ‖x i‖ ‖y i‖).trans
          ((HasAMNorm.norm_sup_eq_max (hx i) (hy i)).symm.trans_le (norm_le_pi_norm (x ⊔ y) i))))

end Pi

namespace PiLp

/-- Finite `L¹` products (`PiLp 1`) of `AL`-seminormed lattices carry an abstract `L`-norm. -/
instance instOneHasALNorm {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, SeminormedAddCommGroup (E i)] [∀ i, Lattice (E i)] [∀ i, HasALNorm (E i)] :
    HasALNorm (PiLp 1 E) where
  norm_add_eq_add x y hx hy := by
    simp only [PiLp.norm_eq_of_L1, PiLp.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ HasALNorm.norm_add_eq_add (hx i) (hy i)

end PiLp

/-! ### Solid Norm Calculus and Disjoint Norm Identities -/

section SolidCalculus

private lemma abs_add_eq_add_abs_of_abs_inf_eq_zero {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] {x y : G} (h : |x| ⊓ |y| = 0) : |x + y| = |x| + |y| := by
  have hle {a b : G} (hab : |a| ⊓ |b| = 0) : |a| ≤ |a + b| := by
    have h1 : |a| = 0 ⊔ (|a| - |b|) := by rw [← sub_self |a|, ← sub_inf, hab, sub_zero]
    have h2 : |a| - |b| ≤ |a + b| :=
      sub_le_iff_le_add.mpr (by simpa [abs_neg] using abs_add_le (a + b) (-b))
    exact h1 ▸ sup_le (abs_nonneg _) h2
  have hsup : |x| + |y| = |x| ⊔ |y| := by rw [← inf_add_sup |x| |y|, h, zero_add]
  exact le_antisymm (abs_add_le x y)
    (hsup ▸ sup_le (hle h) (add_comm y x ▸ hle (inf_comm |x| |y| ▸ h)))

variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]

/-- In a normed lattice-ordered group, `0 ≤ x ≤ y` implies `‖x‖ ≤ ‖y‖`. -/
theorem norm_le_norm_of_nonneg_of_le {x y : E} (hx : 0 ≤ x) (hxy : x ≤ y) :
    ‖x‖ ≤ ‖y‖ :=
  HasSolidNorm.solid (abs_le_abs_of_nonneg hx hxy)

/-- If `|x| ⊓ |y| = 0`, then `‖x + y‖ = ‖x - y‖`. -/
theorem norm_add_eq_norm_sub_of_abs_inf_eq_zero {x y : E} (h : |x| ⊓ |y| = 0) :
    ‖x + y‖ = ‖x - y‖ := by
  have hneg : |x| ⊓ |-y| = 0 := by simpa only [abs_neg] using h
  rw [← norm_abs_eq_norm (x + y), ← norm_abs_eq_norm (x - y), sub_eq_add_neg,
    abs_add_eq_add_abs_of_abs_inf_eq_zero h, abs_add_eq_add_abs_of_abs_inf_eq_zero hneg, abs_neg]

/-- If `|x| ⊓ |y| = 0`, then `‖x + y‖ = ‖|x| + |y|‖`. -/
theorem norm_add_eq_norm_abs_add_abs_of_abs_inf_eq_zero {x y : E} (h : |x| ⊓ |y| = 0) :
    ‖x + y‖ = ‖|x| + |y|‖ := by
  rw [← norm_abs_eq_norm (x + y), abs_add_eq_add_abs_of_abs_inf_eq_zero h]

/-- If `|x| ⊓ |y| = 0`, then `‖x + y‖ = ‖|x| ⊔ |y|‖`. -/
theorem norm_add_eq_norm_abs_sup_abs_of_abs_inf_eq_zero {x y : E} (h : |x| ⊓ |y| = 0) :
    ‖x + y‖ = ‖|x| ⊔ |y|‖ := by
  rw [norm_add_eq_norm_abs_add_abs_of_abs_inf_eq_zero h, ← inf_add_sup |x| |y|, h, zero_add]

/-- The topological closure of any solid subset of a normed lattice-ordered group is again solid. -/
theorem LatticeOrderedAddCommGroup.IsSolid.closure {s : Set E}
    (hs : LatticeOrderedAddCommGroup.IsSolid s) :
    LatticeOrderedAddCommGroup.IsSolid (_root_.closure s) := by
  intro y hy x hxy
  let φ : E → E := fun z ↦ (x ⊓ |z|) ⊔ -|z|
  have habs : Continuous (fun z : E ↦ |z|) := continuous_id.sup continuous_neg
  have hcont : Continuous φ := (continuous_const.inf habs).sup habs.neg
  have hφy : φ y = x := by
    dsimp [φ]
    rw [inf_eq_left.mpr ((le_abs_self x).trans hxy),
      sup_eq_left.mpr (neg_le.mp ((neg_le_abs x).trans hxy))]
  have hmaps : MapsTo φ s s := fun w hw ↦ hs hw <| by
    dsimp [φ]
    refine sup_le (sup_le inf_le_right ((neg_nonpos.mpr (abs_nonneg w)).trans (abs_nonneg w))) ?_
    rw [neg_sup, neg_neg]
    exact inf_le_right
  exact hφy ▸ hmaps.closure hcont hy

end SolidCalculus

/-! ### Positive Unit-Ball Operator Norm Formula -/

namespace ContinuousLinearMap

section PositiveOpNormBounds

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Preorder E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- The set of operator-image norms on the positive closed unit ball is nonempty (at `0`). -/
theorem nonempty_norm_image_nonneg_closedBall (T : E →L[ℝ] F) :
    {r : ℝ | ∃ x : E, 0 ≤ x ∧ ‖x‖ ≤ 1 ∧ r = ‖T x‖}.Nonempty :=
  ⟨0, 0, le_rfl, by simp, by simp⟩

/-- The set of operator-image norms on the positive closed unit ball is bounded above by `‖T‖`.
-/
theorem bddAbove_norm_image_nonneg_closedBall (T : E →L[ℝ] F) :
    BddAbove {r : ℝ | ∃ x : E, 0 ≤ x ∧ ‖x‖ ≤ 1 ∧ r = ‖T x‖} :=
  ⟨‖T‖, fun _ ⟨x, _, hx1, hr⟩ ↦ hr ▸ (T.le_opNorm x).trans
    (mul_le_of_le_one_right (norm_nonneg T) hx1)⟩

end PositiveOpNormBounds

section PositiveOpNorm

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
  [PosSMulMono ℝ E] [HasSolidNorm E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F] [HasSolidNorm F]

/-- For a continuous positive linear operator `T : E →L[ℝ] F` between normed Riesz spaces, the
operator norm is realized as the supremum over the positive part of the closed unit ball. -/
theorem opNorm_eq_sSup_nonneg_closedBall (T : E →L[ℝ] F)
    (hT : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T x) :
    ‖T‖ = sSup {r : ℝ | ∃ x : E, 0 ≤ x ∧ ‖x‖ ≤ 1 ∧ r = ‖T x‖} := by
  have hb := bddAbove_norm_image_nonneg_closedBall T
  have hne := nonempty_norm_image_nonneg_closedBall T
  have hmono : Monotone T := fun a b hab ↦ by
    rw [← sub_nonneg] at hab ⊢; simpa only [map_sub] using hT hab
  have hc0 : 0 ≤ sSup {r : ℝ | ∃ x : E, 0 ≤ x ∧ ‖x‖ ≤ 1 ∧ r = ‖T x‖} :=
    le_csSup hb ⟨(0 : E), le_rfl, by simp, by simp⟩
  refine le_antisymm (T.opNorm_le_bound hc0 fun x ↦ ?_)
    (csSup_le hne fun _ ⟨x, _, hx1, hr⟩ ↦
      hr ▸ (T.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg T) hx1))
  by_cases hx : ‖x‖ = 0
  · rw [hx, mul_zero, norm_eq_zero.mp hx, map_zero, norm_zero]
  · have hxpos : 0 < ‖x‖ := (norm_nonneg x).lt_of_ne' hx
    let u : E := ‖x‖⁻¹ • |x|
    have hu1 : ‖u‖ ≤ 1 := by
      dsimp [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos), norm_abs_eq_norm,
        inv_mul_cancel₀ hx]
    have hTu := le_csSup hb ⟨u, smul_nonneg (inv_nonneg.mpr hxpos.le) (abs_nonneg x), hu1, rfl⟩
    have habsT : |T x| ≤ T |x| :=
      sup_le (hmono (le_abs_self x)) (map_neg T x ▸ hmono (neg_le_abs x))
    dsimp [u] at hTu
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos),
      inv_mul_le_iff₀ hxpos, mul_comm] at hTu
    exact (HasSolidNorm.solid (habsT.trans_eq (abs_of_nonneg (hT (abs_nonneg x))).symm)).trans hTu

end PositiveOpNorm

end ContinuousLinearMap

end
