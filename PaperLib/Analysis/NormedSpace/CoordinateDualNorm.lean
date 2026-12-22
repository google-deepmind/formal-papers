module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Data.Matrix.Basic
public import PaperLib.Analysis.Normed.SubmultiplicativeRay

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.Seminorm.Norm
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# Coordinate Norms, Dual Norms, Biduality, and Dual Subdifferentials

Coordinate norms (`ℓ¹`, `ℓ²`, `ℓ^∞`) on `ι → ℝ` for finite `ι`, the dual norm
`Seminorm.coordDual` of a definite seminorm, compactness of closed balls, attainment, biduality
`coordDual (coordDual ν hν) = ν`, explicit dual identifications `ℓ^∞ ↔ ℓ¹` and `ℓ² ↔ ℓ²`,
and the dual norm subdifferential `Seminorm.dualSubgrad` with its convex-analytic subgradient
inequality, proved under standard Lean axioms.

## Main declarations

* `Seminorm.l1Coord`, `Seminorm.l2Coord`, `Seminorm.lInfCoord`: coordinate `ℓ¹`, `ℓ²`, and `ℓ^∞`
  norms on `ι → ℝ`, with definiteness and standard comparison and pairing inequalities.
* `Seminorm.coordDual`: dual norm of a definite seminorm `ν` on `ι → ℝ`, with attainment
  (`Seminorm.exists_dotProduct_eq_coordDual`), definiteness (`Seminorm.isDefinite_coordDual`),
  biduality (`Seminorm.coordDual_coordDual`), and explicit formulas for `lInfCoord`, `l1Coord`,
  and `l2Coord`.
* `Seminorm.dualSubgrad`: dual norm subdifferential `{u | ν u ≤ 1 ∧ u ⬝ᵥ β = coordDual ν hν β}`,
  its nonemptiness, convexity, and subgradient inequality characterization
  (`Seminorm.mem_dualSubgrad_iff_subgrad_ineq`).
* `Seminorm.coordNorm_finTwo_witness`, `Seminorm.dualSubgrad_finTwo_witness`: concrete witnesses
  on `Fin 2 → ℝ` illustrating strict norm comparison and subdifferential structure.

## References

* Antônio H. Ribeiro, Dave Zachariah, Francis Bach, Thomas B. Schön, *Regularization properties
  of adversarially-trained linear regression*, arXiv:2310.10807 (2023) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Matrix Set

namespace Seminorm

/-! ### Section 1: Coordinate norms on `ι → ℝ` -/

section CoordinateNorms

/-- The coordinate `ℓ¹` norm `x ↦ ∑ i, |x i|` on `ι → ℝ`. -/
def l1Coord (ι : Type*) [Fintype ι] : Seminorm ℝ (ι → ℝ) :=
  Seminorm.of (fun x : ι → ℝ ↦ ∑ i : ι, |x i|)
    (fun x y ↦ (Finset.sum_le_sum fun i _ ↦ abs_add_le (x i) (y i)).trans_eq
      Finset.sum_add_distrib)
    (fun a x ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, Real.norm_eq_abs, ← Finset.mul_sum])

/-- Unapplied function formula for `Seminorm.l1Coord`. -/
theorem l1Coord_def (ι : Type*) [Fintype ι] :
    ⇑(l1Coord ι) = fun x : ι → ℝ ↦ ∑ i : ι, |x i| := by rfl

/-- Pointwise evaluation formula for `Seminorm.l1Coord`. -/
@[simp, grind =]
theorem l1Coord_apply (ι : Type*) [Fintype ι] (x : ι → ℝ) :
    l1Coord ι x = ∑ i : ι, |x i| := by rfl

/-- The coordinate `ℓ¹` norm is definite. -/
theorem isDefinite_l1Coord (ι : Type*) [Fintype ι] : (l1Coord ι).IsDefinite := fun x hx ↦ by
  rw [l1Coord_apply, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ abs_nonneg (x i)] at hx
  exact funext fun i ↦ abs_eq_zero.mp (hx i (Finset.mem_univ i))

/-- The coordinate `ℓ²` (Euclidean) norm `x ↦ Real.sqrt (∑ i, x i ^ 2)` on `ι → ℝ`. -/
def l2Coord (ι : Type*) [Fintype ι] : Seminorm ℝ (ι → ℝ) :=
  Seminorm.of (fun x : ι → ℝ ↦ Real.sqrt (∑ i : ι, x i ^ 2))
    (fun x y ↦ by
      refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
      have hcs : ∑ i : ι, x i * y i ≤
          Real.sqrt (∑ i : ι, x i ^ 2) * Real.sqrt (∑ i : ι, y i ^ 2) := by
        have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) x y
        rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        exact Real.le_sqrt_of_sq_le hsq
      have hexp : ∑ i : ι, (x + y) i ^ 2 =
          ∑ i : ι, x i ^ 2 + 2 * ∑ i : ι, x i * y i + ∑ i : ι, y i ^ 2 := by
        simp_rw [Pi.add_apply, add_sq, Finset.sum_add_distrib, Finset.mul_sum]
        ring_nf
      rw [hexp, add_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      linarith)
    (fun a x ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum,
        Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs, Real.norm_eq_abs])

/-- Unapplied function formula for `Seminorm.l2Coord`. -/
theorem l2Coord_def (ι : Type*) [Fintype ι] :
    ⇑(l2Coord ι) = fun x : ι → ℝ ↦ Real.sqrt (∑ i : ι, x i ^ 2) := by rfl

/-- Pointwise evaluation formula for `Seminorm.l2Coord`. -/
@[simp, grind =]
theorem l2Coord_apply (ι : Type*) [Fintype ι] (x : ι → ℝ) :
    l2Coord ι x = Real.sqrt (∑ i : ι, x i ^ 2) := by rfl

/-- Squared evaluation formula for `Seminorm.l2Coord`. -/
theorem l2Coord_sq (ι : Type*) [Fintype ι] (x : ι → ℝ) :
    l2Coord ι x ^ 2 = ∑ i : ι, x i ^ 2 := by
  rw [l2Coord_apply, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

/-- The coordinate `ℓ²` norm is definite. -/
theorem isDefinite_l2Coord (ι : Type*) [Fintype ι] : (l2Coord ι).IsDefinite := fun x hx ↦ by
  have hsq : ∑ i : ι, x i ^ 2 = 0 := by
    simpa [hx] using (l2Coord_sq ι x).symm
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (x i)] at hsq
  exact funext fun i ↦ sq_eq_zero_iff.mp (hsq i (Finset.mem_univ i))

/-- The coordinate `ℓ^∞` (supremum) norm `normSeminorm ℝ (ι → ℝ)` on `ι → ℝ`. -/
def lInfCoord (ι : Type*) [Fintype ι] : Seminorm ℝ (ι → ℝ) :=
  normSeminorm ℝ (ι → ℝ)

/-- Definitional unfolding of `Seminorm.lInfCoord`. -/
theorem lInfCoord_def (ι : Type*) [Fintype ι] :
    lInfCoord ι = normSeminorm ℝ (ι → ℝ) := by rfl

/-- Pointwise evaluation formula for `Seminorm.lInfCoord`. -/
@[simp, grind =]
theorem lInfCoord_apply (ι : Type*) [Fintype ι] (x : ι → ℝ) :
    lInfCoord ι x = ‖x‖ := by rfl

/-- The coordinate `ℓ^∞` norm is definite. -/
theorem isDefinite_lInfCoord (ι : Type*) [Fintype ι] : (lInfCoord ι).IsDefinite :=
  isDefinite_normSeminorm ℝ (ι → ℝ)

section CoordInequalities

variable {ι : Type*} [Fintype ι]

/-- Characterization of `lInfCoord ι x ≤ r` for `0 ≤ r` in terms of coordinate magnitudes. -/
theorem lInfCoord_le_iff {x : ι → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    lInfCoord ι x ≤ r ↔ ∀ i : ι, |x i| ≤ r := by
  simp only [lInfCoord_apply, pi_norm_le_iff_of_nonneg hr, Real.norm_eq_abs]

/-- Every coordinate magnitude `|x i|` is bounded by `lInfCoord ι x`. -/
theorem abs_apply_le_lInfCoord (x : ι → ℝ) (i : ι) : |x i| ≤ lInfCoord ι x := by
  simpa [lInfCoord_apply, Real.norm_eq_abs] using norm_le_pi_norm x i

/-- On a nonempty finite index type, `lInfCoord ι x` equals `Finset.univ.sup'` of `|x i|`. -/
theorem lInfCoord_eq_sup' [Nonempty ι] (x : ι → ℝ) :
    lInfCoord ι x = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i|) := by
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun i _ ↦ abs_apply_le_lInfCoord x i)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact (lInfCoord_le_iff ((abs_nonneg (x i₀)).trans
    (Finset.le_sup' (fun i ↦ |x i|) (Finset.mem_univ i₀)))).mpr
    fun i ↦ Finset.le_sup' (fun j ↦ |x j|) (Finset.mem_univ i)

/-- `lInfCoord ι x ≤ l2Coord ι x`. -/
theorem lInfCoord_le_l2Coord (x : ι → ℝ) : lInfCoord ι x ≤ l2Coord ι x := by
  refine (lInfCoord_le_iff (apply_nonneg (l2Coord ι) x)).mpr fun i ↦ ?_
  have hsq : |x i| ^ 2 ≤ l2Coord ι x ^ 2 := by
    rw [sq_abs, l2Coord_sq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
  exact (abs_le_of_sq_le_sq' hsq (apply_nonneg (l2Coord ι) x)).2

/-- `l2Coord ι x ≤ l1Coord ι x`. -/
theorem l2Coord_le_l1Coord (x : ι → ℝ) : l2Coord ι x ≤ l1Coord ι x := by
  refine Real.sqrt_le_iff.mpr ⟨apply_nonneg (l1Coord ι) x, ?_⟩
  have hsum := Finset.sum_sq_le_sq_sum_of_nonneg (fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (x i))
  simpa only [l1Coord_apply, sq_abs] using hsum

/-- `lInfCoord ι x ≤ l1Coord ι x`. -/
theorem lInfCoord_le_l1Coord (x : ι → ℝ) : lInfCoord ι x ≤ l1Coord ι x :=
  (lInfCoord_le_l2Coord x).trans (l2Coord_le_l1Coord x)

/-- `l2Coord ι x ≤ Real.sqrt (Fintype.card ι) * lInfCoord ι x`. -/
theorem l2Coord_le_sqrt_card_mul_lInfCoord (x : ι → ℝ) :
    l2Coord ι x ≤ Real.sqrt (Fintype.card ι) * lInfCoord ι x := by
  have hsq : l2Coord ι x ^ 2 ≤ (Real.sqrt (Fintype.card ι) * lInfCoord ι x) ^ 2 := by
    rw [l2Coord_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc
      ∑ i : ι, x i ^ 2 ≤ ∑ _i : ι, lInfCoord ι x ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_lInfCoord x i) 2
      _ = (Fintype.card ι : ℝ) * lInfCoord ι x ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]
  exact (abs_le_of_sq_le_sq' hsq
    (mul_nonneg (Real.sqrt_nonneg _) (apply_nonneg (lInfCoord ι) x))).2

/-- `l1Coord ι x ≤ Real.sqrt (Fintype.card ι) * l2Coord ι x`. -/
theorem l1Coord_le_sqrt_card_mul_l2Coord (x : ι → ℝ) :
    l1Coord ι x ≤ Real.sqrt (Fintype.card ι) * l2Coord ι x := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun _ ↦ (1 : ℝ)) (fun i ↦ |x i|)
  have hsq : l1Coord ι x ^ 2 ≤ (Real.sqrt (Fintype.card ι) * l2Coord ι x) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), l2Coord_sq]
    simpa [l1Coord_apply, sq_abs] using hcs
  exact (abs_le_of_sq_le_sq' hsq
    (mul_nonneg (Real.sqrt_nonneg _) (apply_nonneg (l2Coord ι) x))).2

/-- `l1Coord ι x ≤ Fintype.card ι * lInfCoord ι x`. -/
theorem l1Coord_le_card_mul_lInfCoord (x : ι → ℝ) :
    l1Coord ι x ≤ (Fintype.card ι : ℝ) * lInfCoord ι x := by
  calc
    l1Coord ι x = ∑ i : ι, |x i| := l1Coord_apply ι x
    _ ≤ ∑ _i : ι, lInfCoord ι x := Finset.sum_le_sum fun i _ ↦ abs_apply_le_lInfCoord x i
    _ = (Fintype.card ι : ℝ) * lInfCoord ι x := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Hölder `(1, ∞)` pairing inequality `|x ⬝ᵥ y| ≤ l1Coord ι x * lInfCoord ι y`. -/
theorem abs_dotProduct_le_l1Coord_mul_lInfCoord (x y : ι → ℝ) :
    |x ⬝ᵥ y| ≤ l1Coord ι x * lInfCoord ι y := by
  calc
    |x ⬝ᵥ y| = |∑ i : ι, x i * y i| := rfl
    _ ≤ ∑ i : ι, |x i * y i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : ι, |x i| * |y i| := Finset.sum_congr rfl fun i _ ↦ abs_mul (x i) (y i)
    _ ≤ ∑ i : ι, |x i| * lInfCoord ι y := Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (abs_apply_le_lInfCoord y i) (abs_nonneg (x i))
    _ = l1Coord ι x * lInfCoord ι y := by rw [← Finset.sum_mul, l1Coord_apply]

/-- Hölder `(∞, 1)` pairing inequality `|x ⬝ᵥ y| ≤ lInfCoord ι x * l1Coord ι y`. -/
theorem abs_dotProduct_le_lInfCoord_mul_l1Coord (x y : ι → ℝ) :
    |x ⬝ᵥ y| ≤ lInfCoord ι x * l1Coord ι y := by
  rw [dotProduct_comm, mul_comm]
  exact abs_dotProduct_le_l1Coord_mul_lInfCoord y x

/-- Cauchy–Schwarz pairing inequality `|x ⬝ᵥ y| ≤ l2Coord ι x * l2Coord ι y`. -/
theorem abs_dotProduct_le_l2Coord_mul_l2Coord (x y : ι → ℝ) :
    |x ⬝ᵥ y| ≤ l2Coord ι x * l2Coord ι y := by
  have hsq : |x ⬝ᵥ y| ^ 2 ≤ (l2Coord ι x * l2Coord ι y) ^ 2 := by
    rw [sq_abs, mul_pow, l2Coord_sq, l2Coord_sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  exact (abs_le_of_sq_le_sq' hsq
    (mul_nonneg (apply_nonneg (l2Coord ι) x) (apply_nonneg (l2Coord ι) y))).2

end CoordInequalities

end CoordinateNorms

/-! ### Section 2: Dual norm of a definite seminorm and biduality -/

section CoordDual

variable {ι : Type*} [Fintype ι]

/-- Nonemptiness of the dual norm supremum set `{r | ∃ x, ν x ≤ 1 ∧ r = |v ⬝ᵥ x|}`. -/
theorem coordDualSet_nonempty (ν : Seminorm ℝ (ι → ℝ)) (v : ι → ℝ) :
    {r : ℝ | ∃ x : ι → ℝ, ν x ≤ 1 ∧ r = |v ⬝ᵥ x|}.Nonempty :=
  ⟨0, 0, by simp, by simp⟩

/-- Boundedness above of the dual norm supremum set for any definite seminorm `ν`. -/
theorem bddAbove_coordDualSet {ν : Seminorm ℝ (ι → ℝ)} (hν : ν.IsDefinite) (v : ι → ℝ) :
    BddAbove {r : ℝ | ∃ x : ι → ℝ, ν x ≤ 1 ∧ r = |v ⬝ᵥ x|} := by
  obtain ⟨c, _, hc, _, hle⟩ := exists_pos_le_le (isDefinite_lInfCoord ι) hν
  refine ⟨l1Coord ι v / c, ?_⟩
  rintro r ⟨x, hx, rfl⟩
  have hinf : lInfCoord ι x ≤ 1 / c := (le_div_iff₀' hc).mpr ((hle x).1.trans hx)
  exact (abs_dotProduct_le_l1Coord_mul_lInfCoord v x).trans
    ((mul_le_mul_of_nonneg_left hinf (apply_nonneg (l1Coord ι) v)).trans_eq (by ring))

/-- The **dual norm** `coordDual ν hν` of a definite seminorm `ν` on `ι → ℝ`, defined by
`coordDual ν hν v = sSup {r : ℝ | ∃ x : ι → ℝ, ν x ≤ 1 ∧ r = |v ⬝ᵥ x|}`. -/
def coordDual (ν : Seminorm ℝ (ι → ℝ)) (hν : ν.IsDefinite) : Seminorm ℝ (ι → ℝ) :=
  Seminorm.ofSMulLE (fun v ↦ sSup {r : ℝ | ∃ x : ι → ℝ, ν x ≤ 1 ∧ r = |v ⬝ᵥ x|})
    (le_antisymm (csSup_le (coordDualSet_nonempty ν 0) fun _ ⟨_, _, hr⟩ ↦ by simp [hr])
      (Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _))
    (fun u v ↦ csSup_le (coordDualSet_nonempty ν (u + v)) fun _ ⟨x, hx, hr⟩ ↦ hr ▸ by
      calc
        |(u + v) ⬝ᵥ x| = |u ⬝ᵥ x + v ⬝ᵥ x| := by rw [add_dotProduct]
        _ ≤ |u ⬝ᵥ x| + |v ⬝ᵥ x| := abs_add_le _ _
        _ ≤ sSup {r : ℝ | ∃ y : ι → ℝ, ν y ≤ 1 ∧ r = |u ⬝ᵥ y|} +
            sSup {r : ℝ | ∃ y : ι → ℝ, ν y ≤ 1 ∧ r = |v ⬝ᵥ y|} :=
          add_le_add (le_csSup (bddAbove_coordDualSet hν u) ⟨x, hx, rfl⟩)
            (le_csSup (bddAbove_coordDualSet hν v) ⟨x, hx, rfl⟩))
    (fun a v ↦ csSup_le (coordDualSet_nonempty ν (a • v)) fun _ ⟨x, hx, hr⟩ ↦ hr ▸ by
      rw [smul_dotProduct, smul_eq_mul, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (le_csSup (bddAbove_coordDualSet hν v) ⟨x, hx, rfl⟩)
        (abs_nonneg a))

/-- Unapplied function formula for `Seminorm.coordDual`. -/
theorem coordDual_def (ν : Seminorm ℝ (ι → ℝ)) (hν : ν.IsDefinite) :
    ⇑(coordDual ν hν) = fun v ↦ sSup {r : ℝ | ∃ x : ι → ℝ, ν x ≤ 1 ∧ r = |v ⬝ᵥ x|} := by
  rfl

/-- Pointwise evaluation formula for `Seminorm.coordDual`. -/
theorem coordDual_apply (ν : Seminorm ℝ (ι → ℝ)) (hν : ν.IsDefinite) (v : ι → ℝ) :
    coordDual ν hν v = sSup {r : ℝ | ∃ x : ι → ℝ, ν x ≤ 1 ∧ r = |v ⬝ᵥ x|} := by
  rfl

/-- Signed-pairing supremum formula for `Seminorm.coordDual`. -/
theorem coordDual_eq_sSup_dotProduct (ν : Seminorm ℝ (ι → ℝ)) (hν : ν.IsDefinite) (v : ι → ℝ) :
    coordDual ν hν v = sSup {r : ℝ | ∃ x : ι → ℝ, ν x ≤ 1 ∧ r = v ⬝ᵥ x} := by
  have hne : {r : ℝ | ∃ x : ι → ℝ, ν x ≤ 1 ∧ r = v ⬝ᵥ x}.Nonempty := ⟨0, 0, by simp, by simp⟩
  have hbdd : BddAbove {r : ℝ | ∃ x : ι → ℝ, ν x ≤ 1 ∧ r = v ⬝ᵥ x} := by
    obtain ⟨M, hM⟩ := bddAbove_coordDualSet hν v
    exact ⟨M, fun _ ⟨x, hx, hr⟩ ↦ hr ▸ (le_abs_self _).trans (hM ⟨x, hx, rfl⟩)⟩
  refine le_antisymm ?_ (csSup_le hne fun _ ⟨x, hx, hr⟩ ↦ hr ▸ (le_abs_self _).trans
    (le_csSup (bddAbove_coordDualSet hν v) ⟨x, hx, rfl⟩))
  refine csSup_le (coordDualSet_nonempty ν v) fun _ ⟨x, hx, hr⟩ ↦ hr ▸ ?_
  rcases le_total 0 (v ⬝ᵥ x) with hpos | hneg
  · rw [abs_of_nonneg hpos]
    exact le_csSup hbdd ⟨x, hx, rfl⟩
  · rw [abs_of_nonpos hneg, ← dotProduct_neg]
    exact le_csSup hbdd ⟨-x, by simpa using hx, rfl⟩

/-- For `ν x ≤ 1`, `|v ⬝ᵥ x| ≤ coordDual ν hν v`. -/
theorem le_coordDual_of_le_one {ν : Seminorm ℝ (ι → ℝ)} (hν : ν.IsDefinite)
    {x : ι → ℝ} (hx : ν x ≤ 1) (v : ι → ℝ) : |v ⬝ᵥ x| ≤ coordDual ν hν v :=
  le_csSup (bddAbove_coordDualSet hν v) ⟨x, hx, rfl⟩

/-- Dual-pairing bound `|x ⬝ᵥ v| ≤ ν x * coordDual ν hν v`. -/
theorem abs_dotProduct_le_mul_coordDual (ν : Seminorm ℝ (ι → ℝ)) (hν : ν.IsDefinite)
    (x v : ι → ℝ) : |x ⬝ᵥ v| ≤ ν x * coordDual ν hν v := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hpos : 0 < ν x := hν.pos_of_ne_zero hx
    have hmem : ν ((ν x)⁻¹ • x) ≤ 1 := by
      rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hsup := le_coordDual_of_le_one hν hmem v
    rw [dotProduct_smul, smul_eq_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hpos.le),
      dotProduct_comm v x] at hsup
    exact (inv_mul_le_iff₀ hpos).mp hsup

/-- Signed dual-pairing bound `x ⬝ᵥ v ≤ ν x * coordDual ν hν v`. -/
theorem dotProduct_le_mul_coordDual (ν : Seminorm ℝ (ι → ℝ)) (hν : ν.IsDefinite)
    (x v : ι → ℝ) : x ⬝ᵥ v ≤ ν x * coordDual ν hν v :=
  (le_abs_self _).trans (abs_dotProduct_le_mul_coordDual ν hν x v)

/-- Dual-pairing bound `|v ⬝ᵥ x| ≤ coordDual ν hν v * ν x`. -/
theorem abs_dotProduct_le_coordDual_mul (ν : Seminorm ℝ (ι → ℝ)) (hν : ν.IsDefinite)
    (v x : ι → ℝ) : |v ⬝ᵥ x| ≤ coordDual ν hν v * ν x := by
  rw [dotProduct_comm, mul_comm]
  exact abs_dotProduct_le_mul_coordDual ν hν x v

/-- Upper-bound characterization of `coordDual ν hν v ≤ C` over `{x | ν x ≤ 1}`. -/
theorem coordDual_le_iff {ν : Seminorm ℝ (ι → ℝ)} (hν : ν.IsDefinite) {v : ι → ℝ} {C : ℝ} :
    coordDual ν hν v ≤ C ↔ ∀ x : ι → ℝ, ν x ≤ 1 → |v ⬝ᵥ x| ≤ C := by
  refine ⟨fun hv x hx ↦ (le_coordDual_of_le_one hν hx v).trans hv, fun h ↦ ?_⟩
  rw [coordDual_apply]
  exact csSup_le (coordDualSet_nonempty ν v) fun _ ⟨x, hx, hr⟩ ↦ hr ▸ h x hx

/-- Signed upper-bound characterization of `coordDual ν hν v ≤ C` over `{x | ν x ≤ 1}`. -/
theorem coordDual_le_iff_dotProduct_le {ν : Seminorm ℝ (ι → ℝ)} (hν : ν.IsDefinite)
    {v : ι → ℝ} {C : ℝ} :
    coordDual ν hν v ≤ C ↔ ∀ x : ι → ℝ, ν x ≤ 1 → v ⬝ᵥ x ≤ C := by
  rw [coordDual_le_iff hν]
  refine ⟨fun h x hx ↦ (le_abs_self _).trans (h x hx), fun h x hx ↦ abs_le.mpr ⟨?_, h x hx⟩⟩
  have hneg := h (-x) (by simpa using hx)
  rw [dotProduct_neg] at hneg
  linarith

/-- Homogeneous upper-bound characterization `coordDual ν hν v ≤ C ↔ ∀ x, |v ⬝ᵥ x| ≤ C * ν x`
for `0 ≤ C`. -/
theorem coordDual_le_iff_forall {ν : Seminorm ℝ (ι → ℝ)} (hν : ν.IsDefinite)
    {v : ι → ℝ} {C : ℝ} (hC : 0 ≤ C) :
    coordDual ν hν v ≤ C ↔ ∀ x : ι → ℝ, |v ⬝ᵥ x| ≤ C * ν x := by
  refine ⟨fun hv x ↦ (abs_dotProduct_le_coordDual_mul ν hν v x).trans
      (mul_le_mul_of_nonneg_right hv (apply_nonneg ν x)), fun h ↦ ?_⟩
  exact (coordDual_le_iff hν).mpr fun x hx ↦
    (h x).trans (mul_le_of_le_one_right hC hx)

end CoordDual

section CompactClosedBall

private lemma continuous_of_isDefinite {ι : Type*} [Finite ι]
    {ν : Seminorm ℝ (ι → ℝ)} (hν : ν.IsDefinite) : Continuous ν := by
  let : Fintype ι := Fintype.ofFinite ι
  obtain ⟨_, C, _, hC, hle⟩ := exists_pos_le_le (isDefinite_lInfCoord ι) hν
  refine (LipschitzWith.of_dist_le_mul (K := C.toNNReal) fun x y ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal C hC.le]
  calc
    |ν x - ν y| ≤ ν (x - y) := by
      simpa [Real.norm_eq_abs] using Seminorm.norm_sub_map_le_sub ν x y
    _ ≤ C * lInfCoord ι (x - y) := (hle (x - y)).2
    _ = C * ‖x - y‖ := rfl

/-- Closed sublevel sets `{x : ι → ℝ | ν x ≤ r}` of a definite seminorm on `ι → ℝ` are
compact. -/
theorem isCompact_closedBall_of_isDefinite {ι : Type*} [Finite ι]
    {ν : Seminorm ℝ (ι → ℝ)} (hν : ν.IsDefinite) (r : ℝ) :
    IsCompact {x : ι → ℝ | ν x ≤ r} := by
  let : Fintype ι := Fintype.ofFinite ι
  obtain ⟨c, _, hc, _, hle⟩ := exists_pos_le_le (isDefinite_lInfCoord ι) hν
  have hclosed : IsClosed {x : ι → ℝ | ν x ≤ r} :=
    isClosed_le (continuous_of_isDefinite hν) continuous_const
  have hsub : {x : ι → ℝ | ν x ≤ r} ⊆ Metric.closedBall (0 : ι → ℝ) (r / c) := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (le_div_iff₀' hc).mpr ((hle x).1.trans hx)
  exact (isCompact_closedBall (0 : ι → ℝ) (r / c)).of_isClosed_subset hclosed hsub

end CompactClosedBall

section CoordDualBidual

variable {ι : Type*} [Fintype ι]

/-- Attainment of the dual norm: for any `v : ι → ℝ`, there exists `x` with `ν x ≤ 1` such that
`v ⬝ᵥ x = coordDual ν hν v`. -/
theorem exists_dotProduct_eq_coordDual {ν : Seminorm ℝ (ι → ℝ)} (hν : ν.IsDefinite)
    (v : ι → ℝ) : ∃ x : ι → ℝ, ν x ≤ 1 ∧ v ⬝ᵥ x = coordDual ν hν v := by
  let K : Set (ι → ℝ) := {x : ι → ℝ | ν x ≤ 1}
  have hK_comp : IsCompact K := isCompact_closedBall_of_isDefinite hν 1
  have hK_ne : K.Nonempty := ⟨0, by simp [K]⟩
  have hcont : Continuous (fun x : ι → ℝ ↦ v ⬝ᵥ x) :=
    (LipschitzWith.of_dist_le_mul (K := (l1Coord ι v).toNNReal) fun x y ↦ by
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (apply_nonneg _ _), ← dotProduct_sub]
      exact abs_dotProduct_le_l1Coord_mul_lInfCoord v (x - y)).continuous
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := hK_comp.exists_isMaxOn hK_ne hcont.continuousOn
  refine ⟨x₀, hx₀_mem,
    le_antisymm ((le_abs_self _).trans (le_coordDual_of_le_one hν hx₀_mem v)) ?_⟩
  exact (coordDual_le_iff_dotProduct_le hν).mpr fun x hx ↦ hx₀_max hx

/-- The dual norm of any definite seminorm on `ι → ℝ` is definite. -/
theorem isDefinite_coordDual {ν : Seminorm ℝ (ι → ℝ)} (hν : ν.IsDefinite) :
    (coordDual ν hν).IsDefinite := fun v hv ↦ funext fun i ↦ by
  classical
  let e : ι → ℝ := Pi.single i 1
  have he_ne : e ≠ 0 := fun h ↦ by
    have := congrFun h i
    simp [e] at this
  have he_pos : 0 < ν e := hν.pos_of_ne_zero he_ne
  let x : ι → ℝ := (ν e)⁻¹ • e
  have hx : ν x ≤ 1 := by
    rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr he_pos.le),
      inv_mul_cancel₀ he_pos.ne']
  have hdot := le_coordDual_of_le_one hν hx v
  rw [hv, abs_nonpos_iff, dotProduct_smul, smul_eq_mul, mul_eq_zero] at hdot
  have hvi : v ⬝ᵥ e = 0 := hdot.resolve_left (inv_ne_zero he_pos.ne')
  simpa [e] using hvi

/-- **Biduality theorem**: for every definite seminorm `ν` on `ι → ℝ`, taking the dual norm
twice recovers `ν`. -/
theorem coordDual_coordDual (ν : Seminorm ℝ (ι → ℝ)) (hν : ν.IsDefinite) :
    coordDual (coordDual ν hν) (isDefinite_coordDual hν) = ν := by
  classical
  refine Seminorm.ext fun x ↦ le_antisymm ?_ ?_
  · exact (coordDual_le_iff (isDefinite_coordDual hν)).mpr
      fun v hv ↦ (abs_dotProduct_le_mul_coordDual ν hν x v).trans
        (mul_le_of_le_one_right (apply_nonneg ν x) hv)
  · by_contra! hlt
    have hx_ne : x ≠ 0 := by
      rintro rfl
      simp only [map_zero] at hlt
      exact lt_irrefl 0 hlt
    have h0_nn : 0 ≤ coordDual (coordDual ν hν) (isDefinite_coordDual hν) x := apply_nonneg _ _
    have hνx_pos : 0 < ν x := hν.pos_of_ne_zero hx_ne
    let t : ℝ := (coordDual (coordDual ν hν) (isDefinite_coordDual hν) x + ν x) / 2
    have ht_pos : 0 < t := by dsimp only [t]; linarith
    have ht_lt : t < ν x := by dsimp only [t]; linarith
    have ht_gt : coordDual (coordDual ν hν) (isDefinite_coordDual hν) x < t := by
      dsimp only [t]; linarith
    let K : Set (ι → ℝ) := {y : ι → ℝ | ν y ≤ t}
    have hK_conv : Convex ℝ K := fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ by
      change ν (a • y₁ + b • y₂) ≤ t
      calc
        ν (a • y₁ + b • y₂) ≤ ν (a • y₁) + ν (b • y₂) := map_add_le_add ν _ _
        _ = a * ν y₁ + b * ν y₂ := by
          simp [map_smul_eq_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * t + b * t := add_le_add (mul_le_mul_of_nonneg_left hy₁ ha)
          (mul_le_mul_of_nonneg_left hy₂ hb)
        _ = t := by rw [← add_mul, hab, one_mul]
    have hK_closed : IsClosed K := (isCompact_closedBall_of_isDefinite hν t).isClosed
    have hx_not : x ∉ K := by
      change ¬ (ν x ≤ t)
      exact not_le_of_gt ht_lt
    obtain ⟨f, u, hfx, hKu⟩ := geometric_hahn_banach_point_closed hK_conv hK_closed hx_not
    have hu_neg : u < 0 := by
      have h0 : (0 : ι → ℝ) ∈ K := by
        change ν 0 ≤ t
        simpa using ht_pos.le
      simpa using hKu 0 h0
    let w : ι → ℝ := fun i ↦ -f (Pi.single i (1 : ℝ))
    have hfw : ∀ z : ι → ℝ, -f z = w ⬝ᵥ z := fun z ↦ by
      have hz : z = ∑ i : ι, z i • (Pi.single i (1 : ℝ) : ι → ℝ) := by
        ext j
        simp [Pi.single_apply]
      conv_lhs => rw [hz]
      simp [map_sum, map_smul, w, dotProduct, mul_comm]
    have hw_bd : coordDual ν hν w ≤ (-u) / t := by
      refine (coordDual_le_iff hν).mpr fun y hy ↦ ?_
      have hty : t • y ∈ K := by
        change ν (t • y) ≤ t
        rw [map_smul_eq_mul, Real.norm_of_nonneg ht_pos.le]
        exact mul_le_of_le_one_right ht_pos.le hy
      have hnty : -(t • y) ∈ K := by
        change ν (-(t • y)) ≤ t
        rw [map_neg_eq_map]
        exact hty
      have h1 : t * (w ⬝ᵥ y) < -u := by
        have hlt1 := hKu (t • y) hty
        have hlt2 : -f (t • y) < -u := neg_lt_neg hlt1
        rwa [hfw (t • y), dotProduct_smul, smul_eq_mul] at hlt2
      have h2 : -(t * (w ⬝ᵥ y)) < -u := by
        have hlt1 := hKu (-(t • y)) hnty
        have hlt2 : -f (-(t • y)) < -u := neg_lt_neg hlt1
        rwa [hfw (-(t • y)), dotProduct_neg, dotProduct_smul, smul_eq_mul] at hlt2
      exact abs_le.mpr ⟨neg_le.mp ((le_div_iff₀' ht_pos).mpr (by linarith)),
        (le_div_iff₀' ht_pos).mpr h1.le⟩
    let v : ι → ℝ := (t / (-u)) • w
    have htu_pos : 0 < t / (-u) := div_pos ht_pos (neg_pos.mpr hu_neg)
    have hv_norm : coordDual ν hν v ≤ 1 := by
      rw [map_smul_eq_mul, Real.norm_of_nonneg htu_pos.le]
      exact (mul_le_mul_of_nonneg_left hw_bd htu_pos.le).trans_eq
        (by field_simp [ht_pos.ne', hu_neg.ne])
    have hv_dot : t < |x ⬝ᵥ v| := by
      have hwx : -u < w ⬝ᵥ x := by
        rw [← hfw x]
        exact neg_lt_neg hfx
      have hmul : (t / (-u)) * (-u) < (t / (-u)) * (w ⬝ᵥ x) :=
        mul_lt_mul_of_pos_left hwx htu_pos
      have hxv : t < x ⬝ᵥ v := by
        have heq : (t / (-u)) * (-u) = t := by field_simp [hu_neg.ne]
        rw [heq] at hmul
        simpa [v, dotProduct_smul, smul_eq_mul, dotProduct_comm] using hmul
      exact hxv.trans_le (le_abs_self _)
    exact ht_gt.asymm
      (hv_dot.trans_le (le_coordDual_of_le_one (isDefinite_coordDual hν) hv_norm x))

end CoordDualBidual

section CoordDualExplicit

/-- The dual norm of `lInfCoord ι` is `l1Coord ι`. -/
theorem coordDual_lInfCoord (ι : Type*) [Fintype ι] :
    coordDual (lInfCoord ι) (isDefinite_lInfCoord ι) = l1Coord ι := by
  refine Seminorm.ext fun v ↦ le_antisymm ?_ ?_
  · exact (coordDual_le_iff (isDefinite_lInfCoord ι)).mpr
      fun x hx ↦ (abs_dotProduct_le_l1Coord_mul_lInfCoord v x).trans
        (mul_le_of_le_one_right (apply_nonneg (l1Coord ι) v) hx)
  · let sgn : ι → ℝ := fun i ↦ if 0 ≤ v i then 1 else -1
    have hsgn : lInfCoord ι sgn ≤ 1 :=
      (lInfCoord_le_iff zero_le_one).mpr fun i ↦ by dsimp [sgn]; split_ifs <;> norm_num
    have hdot : |v ⬝ᵥ sgn| = l1Coord ι v := by
      have hsum : v ⬝ᵥ sgn = l1Coord ι v := by
        rw [l1Coord_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [sgn]
        split_ifs with h
        · rw [mul_one, abs_of_nonneg h]
        · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]
      rw [hsum, abs_of_nonneg (apply_nonneg (l1Coord ι) v)]
    exact hdot ▸ le_coordDual_of_le_one (isDefinite_lInfCoord ι) hsgn v

/-- The dual norm of `l1Coord ι` is `lInfCoord ι`. -/
theorem coordDual_l1Coord (ι : Type*) [Fintype ι] :
    coordDual (l1Coord ι) (isDefinite_l1Coord ι) = lInfCoord ι := by
  classical
  refine Seminorm.ext fun v ↦ le_antisymm ?_ ?_
  · exact (coordDual_le_iff (isDefinite_l1Coord ι)).mpr
      fun x hx ↦ (abs_dotProduct_le_lInfCoord_mul_l1Coord v x).trans
        (mul_le_of_le_one_right (apply_nonneg (lInfCoord ι) v) hx)
  · refine (lInfCoord_le_iff (apply_nonneg _ v)).mpr fun i ↦ ?_
    have he : l1Coord ι (Pi.single i (1 : ℝ)) ≤ 1 := by
      rw [l1Coord_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    simpa [dotProduct_single] using le_coordDual_of_le_one (isDefinite_l1Coord ι) he v

/-- The dual norm of `l2Coord ι` is `l2Coord ι`. -/
theorem coordDual_l2Coord (ι : Type*) [Fintype ι] :
    coordDual (l2Coord ι) (isDefinite_l2Coord ι) = l2Coord ι := by
  refine Seminorm.ext fun v ↦ le_antisymm ?_ ?_
  · exact (coordDual_le_iff (isDefinite_l2Coord ι)).mpr
      fun x hx ↦ (abs_dotProduct_le_l2Coord_mul_l2Coord v x).trans
        (mul_le_of_le_one_right (apply_nonneg (l2Coord ι) v) hx)
  · by_cases hv : v = 0
    · subst hv; simp
    · have hv_pos : 0 < l2Coord ι v := (isDefinite_l2Coord ι).pos_of_ne_zero hv
      let x : ι → ℝ := (l2Coord ι v)⁻¹ • v
      have hx : l2Coord ι x ≤ 1 := by
        rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
          inv_mul_cancel₀ hv_pos.ne']
      have hdot : |v ⬝ᵥ x| = l2Coord ι v := by
        have hvv : v ⬝ᵥ v = l2Coord ι v ^ 2 := by
          rw [l2Coord_sq]
          exact Finset.sum_congr rfl fun i _ ↦ (sq (v i)).symm
        rw [dotProduct_smul, smul_eq_mul, hvv, sq, ← mul_assoc, inv_mul_cancel₀ hv_pos.ne',
          one_mul, abs_of_nonneg hv_pos.le]
      exact hdot ▸ le_coordDual_of_le_one (isDefinite_l2Coord ι) hx v

end CoordDualExplicit

/-! ### Section 3: Dual norm subdifferential -/

section DualSubgrad

variable {ι : Type*} [Fintype ι]

/-- The **dual norm subdifferential** of `coordDual ν hν` at `β : ι → ℝ`:
`{u : ι → ℝ | ν u ≤ 1 ∧ u ⬝ᵥ β = coordDual ν hν β}`. -/
def dualSubgrad (ν : Seminorm ℝ (ι → ℝ)) (hν : ν.IsDefinite) (β : ι → ℝ) : Set (ι → ℝ) :=
  {u | ν u ≤ 1 ∧ u ⬝ᵥ β = coordDual ν hν β}

/-- Definitional unfolding of `Seminorm.dualSubgrad`. -/
theorem dualSubgrad_def (ν : Seminorm ℝ (ι → ℝ)) (hν : ν.IsDefinite) (β : ι → ℝ) :
    dualSubgrad ν hν β = {u | ν u ≤ 1 ∧ u ⬝ᵥ β = coordDual ν hν β} := by rfl

/-- Membership characterization for `Seminorm.dualSubgrad`. -/
@[simp, grind =]
theorem mem_dualSubgrad_iff (ν : Seminorm ℝ (ι → ℝ)) (hν : ν.IsDefinite) (β u : ι → ℝ) :
    u ∈ dualSubgrad ν hν β ↔ ν u ≤ 1 ∧ u ⬝ᵥ β = coordDual ν hν β := by rfl

/-- At `β = 0`, the dual norm subdifferential equals the closed `ν`-unit ball `{u | ν u ≤ 1}`. -/
theorem dualSubgrad_zero (ν : Seminorm ℝ (ι → ℝ)) (hν : ν.IsDefinite) :
    dualSubgrad ν hν 0 = {u : ι → ℝ | ν u ≤ 1} := by
  ext u; simp

/-- The dual norm subdifferential is nonempty at every `β : ι → ℝ`. -/
theorem nonempty_dualSubgrad (ν : Seminorm ℝ (ι → ℝ)) (hν : ν.IsDefinite) (β : ι → ℝ) :
    (dualSubgrad ν hν β).Nonempty := by
  obtain ⟨u, hu, huv⟩ := exists_dotProduct_eq_coordDual hν β
  exact ⟨u, hu, by rwa [dotProduct_comm]⟩

/-- The dual norm subdifferential `dualSubgrad ν hν β` is convex. -/
theorem convex_dualSubgrad (ν : Seminorm ℝ (ι → ℝ)) (hν : ν.IsDefinite) (β : ι → ℝ) :
    Convex ℝ (dualSubgrad ν hν β) := by
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab
  rw [mem_dualSubgrad_iff] at hu₁ hu₂ ⊢
  refine ⟨?_, ?_⟩
  · calc
      ν (a • u₁ + b • u₂) ≤ ν (a • u₁) + ν (b • u₂) := map_add_le_add ν _ _
      _ = a * ν u₁ + b * ν u₂ := by
        simp [map_smul_eq_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hu₁.1 ha)
        (mul_le_mul_of_nonneg_left hu₂.1 hb)
      _ = 1 := by rw [← add_mul, hab, one_mul]
  · rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      hu₁.2, hu₂.2, ← add_mul, hab, one_mul]

/-- Subgradient inequality characterization of `Seminorm.dualSubgrad`. -/
theorem mem_dualSubgrad_iff_subgrad_ineq (ν : Seminorm ℝ (ι → ℝ)) (hν : ν.IsDefinite)
    (β u : ι → ℝ) :
    u ∈ dualSubgrad ν hν β ↔
      ∀ w : ι → ℝ, coordDual ν hν β + u ⬝ᵥ (w - β) ≤ coordDual ν hν w := by
  rw [mem_dualSubgrad_iff]
  refine ⟨fun ⟨hu_norm, hu_eq⟩ w ↦ ?_, fun h ↦ ?_⟩
  · have hlin : coordDual ν hν β + u ⬝ᵥ (w - β) = u ⬝ᵥ w := by
      rw [dotProduct_sub, hu_eq]; ring
    rw [hlin, dotProduct_comm]
    exact (le_abs_self _).trans (le_coordDual_of_le_one hν hu_norm w)
  · have h0 := h 0
    have h2 := h ((2 : ℝ) • β)
    rw [zero_sub, dotProduct_neg, map_zero] at h0
    have hsub : (2 : ℝ) • β - β = β := by module
    have hnorm : coordDual ν hν ((2 : ℝ) • β) = 2 * coordDual ν hν β := by
      rw [map_smul_eq_mul, Real.norm_of_nonneg (by norm_num)]
    rw [hsub, hnorm] at h2
    have heq : u ⬝ᵥ β = coordDual ν hν β := le_antisymm (by linarith) (by linarith)
    refine ⟨?_, heq⟩
    have hbd : ∀ z : ι → ℝ, |u ⬝ᵥ z| ≤ coordDual ν hν z := fun z ↦ by
      have hpos : u ⬝ᵥ z ≤ coordDual ν hν z := by
        have hz := h (z + β)
        rw [add_sub_cancel_right] at hz
        exact le_of_add_le_add_left (hz.trans (map_add_le_add (coordDual ν hν) z β) |>.trans_eq
          (add_comm _ _))
      have hneg : -(u ⬝ᵥ z) ≤ coordDual ν hν z := by
        have hz := h (-z + β)
        rw [add_sub_cancel_right, dotProduct_neg] at hz
        have hle := hz.trans (map_add_le_add (coordDual ν hν) (-z) β)
        rw [map_neg_eq_map, add_comm (coordDual ν hν z)] at hle
        exact le_of_add_le_add_left hle
      exact abs_le.mpr ⟨by linarith, hpos⟩
    rw [← coordDual_coordDual ν hν]
    exact (coordDual_le_iff (isDefinite_coordDual hν)).mpr fun z hz ↦ (hbd z).trans hz

end DualSubgrad

/-! ### Section 4: Concrete `Fin 2` witnesses -/

section Witnesses

/-- Concrete evaluations of `l1Coord`, `l2Coord`, `lInfCoord`, and `coordDual` on
`![(3 : ℝ), -4]` and `![(1 : ℝ), 0]`, exhibiting strictness of the norm comparison chain and
attainment on `Fin 2 → ℝ`. -/
theorem coordNorm_finTwo_witness :
    let v₁ : Fin 2 → ℝ := ![3, -4]
    let v₂ : Fin 2 → ℝ := ![1, 0]
    (lInfCoord (Fin 2) v₁ = 4 ∧ l2Coord (Fin 2) v₁ = 5 ∧ l1Coord (Fin 2) v₁ = 7 ∧
      lInfCoord (Fin 2) v₁ < l2Coord (Fin 2) v₁ ∧ l2Coord (Fin 2) v₁ < l1Coord (Fin 2) v₁ ∧
      coordDual (lInfCoord (Fin 2)) (isDefinite_lInfCoord (Fin 2)) v₁ = 7 ∧
      coordDual (l1Coord (Fin 2)) (isDefinite_l1Coord (Fin 2)) v₁ = 4 ∧
      coordDual (l2Coord (Fin 2)) (isDefinite_l2Coord (Fin 2)) v₁ = 5) ∧
    (lInfCoord (Fin 2) v₂ = 1 ∧ l2Coord (Fin 2) v₂ = 1 ∧ l1Coord (Fin 2) v₂ = 1 ∧
      coordDual (lInfCoord (Fin 2)) (isDefinite_lInfCoord (Fin 2)) v₂ = 1 ∧
      coordDual (l1Coord (Fin 2)) (isDefinite_l1Coord (Fin 2)) v₂ = 1 ∧
      coordDual (l2Coord (Fin 2)) (isDefinite_l2Coord (Fin 2)) v₂ = 1) := by
  intro v₁ v₂
  have h1_inf : lInfCoord (Fin 2) v₁ = 4 := by
    rw [lInfCoord_eq_sup']
    simp [v₁, Fin.univ_succ]
    norm_num
  have h1_l2 : l2Coord (Fin 2) v₁ = 5 := by
    rw [l2Coord_apply, Fin.sum_univ_two]
    norm_num [v₁]
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1_l1 : l1Coord (Fin 2) v₁ = 7 := by
    rw [l1Coord_apply, Fin.sum_univ_two]
    norm_num [v₁]
  have h2_inf : lInfCoord (Fin 2) v₂ = 1 := by
    rw [lInfCoord_eq_sup']
    simp [v₂, Fin.univ_succ]
  have h2_l2 : l2Coord (Fin 2) v₂ = 1 := by
    rw [l2Coord_apply, Fin.sum_univ_two]
    norm_num [v₂]
  have h2_l1 : l1Coord (Fin 2) v₂ = 1 := by
    rw [l1Coord_apply, Fin.sum_univ_two]
    norm_num [v₂]
  refine ⟨⟨h1_inf, h1_l2, h1_l1, by linarith, by linarith, ?_, ?_, ?_⟩,
    ⟨h2_inf, h2_l2, h2_l1, ?_, ?_, ?_⟩⟩
  · rw [coordDual_lInfCoord]; exact h1_l1
  · rw [coordDual_l1Coord]; exact h1_inf
  · rw [coordDual_l2Coord]; exact h1_l2
  · rw [coordDual_lInfCoord]; exact h2_l1
  · rw [coordDual_l1Coord]; exact h2_inf
  · rw [coordDual_l2Coord]; exact h2_l2

/-- Concrete evaluations of `dualSubgrad` on `![(3 : ℝ), -4]` and `![(1 : ℝ), 0]`, showing
subdifferential attainment across `ℓ^∞`, `ℓ¹`, and `ℓ²` and non-singleton vs strict separation at
`![(1 : ℝ), 0]`. -/
theorem dualSubgrad_finTwo_witness :
    let v₁ : Fin 2 → ℝ := ![3, -4]
    let v₂ : Fin 2 → ℝ := ![1, 0]
    (![(1 : ℝ), -1] ∈ dualSubgrad (lInfCoord (Fin 2)) (isDefinite_lInfCoord (Fin 2)) v₁ ∧
      ![(0 : ℝ), -1] ∈ dualSubgrad (l1Coord (Fin 2)) (isDefinite_l1Coord (Fin 2)) v₁ ∧
      ![(3 / 5 : ℝ), -4 / 5] ∈ dualSubgrad (l2Coord (Fin 2)) (isDefinite_l2Coord (Fin 2)) v₁) ∧
    (![(1 : ℝ), 0] ∈ dualSubgrad (lInfCoord (Fin 2)) (isDefinite_lInfCoord (Fin 2)) v₂ ∧
      ![(1 : ℝ), 1] ∈ dualSubgrad (lInfCoord (Fin 2)) (isDefinite_lInfCoord (Fin 2)) v₂ ∧
      ![(1 : ℝ), -1] ∈ dualSubgrad (lInfCoord (Fin 2)) (isDefinite_lInfCoord (Fin 2)) v₂ ∧
      ![(1 : ℝ), 0] ∈ dualSubgrad (l1Coord (Fin 2)) (isDefinite_l1Coord (Fin 2)) v₂ ∧
      ![(1 : ℝ), 0] ∈ dualSubgrad (l2Coord (Fin 2)) (isDefinite_l2Coord (Fin 2)) v₂ ∧
      ![(1 : ℝ), 1] ∉ dualSubgrad (l1Coord (Fin 2)) (isDefinite_l1Coord (Fin 2)) v₂) := by
  intro v₁ v₂
  have hw := coordNorm_finTwo_witness
  dsimp only at hw
  rcases hw with ⟨⟨_, _, _, _, _, hd1_inf, hd1_l1, hd1_l2⟩, ⟨_, _, _, hd2_inf, hd2_l1, hd2_l2⟩⟩
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [mem_dualSubgrad_iff, hd1_inf, lInfCoord_eq_sup']
    simp [dotProduct, Fin.univ_succ, v₁]
    norm_num
  · rw [mem_dualSubgrad_iff, hd1_l1, l1Coord_apply]
    simp [dotProduct, Fin.sum_univ_two, v₁]
  · rw [mem_dualSubgrad_iff, hd1_l2, l2Coord_apply]
    simp [dotProduct, Fin.sum_univ_two, v₁]
    norm_num
  · rw [mem_dualSubgrad_iff, hd2_inf, lInfCoord_eq_sup']
    simp [dotProduct, Fin.univ_succ, v₂]
  · rw [mem_dualSubgrad_iff, hd2_inf, lInfCoord_eq_sup']
    simp [dotProduct, Fin.univ_succ, v₂]
  · rw [mem_dualSubgrad_iff, hd2_inf, lInfCoord_eq_sup']
    simp [dotProduct, Fin.univ_succ, v₂]
  · rw [mem_dualSubgrad_iff, hd2_l1, l1Coord_apply]
    simp [dotProduct, Fin.sum_univ_two, v₂]
  · rw [mem_dualSubgrad_iff, hd2_l2, l2Coord_apply]
    simp [dotProduct, Fin.sum_univ_two, v₂]
  · rw [mem_dualSubgrad_iff, hd2_l1, l1Coord_apply]
    simp [Fin.sum_univ_two]

end Witnesses

end Seminorm

end
