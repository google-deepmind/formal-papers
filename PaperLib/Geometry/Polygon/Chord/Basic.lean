module

public import PaperLib.Geometry.Polygon.Regular.Basic

/-!
# Step-Chord Sums and Unit Regular Polygons

Step-chord squared sums `Polygon.stepChordSqSum` for `n`-gons in pseudometric spaces,
circumradii `Polygon.unitRegularRadius`, and unit-edge regular planar polygons
`Polygon.unitRegularOfBasis` and `Polygon.unitRegular` with exact `k`-step chord-length formulas
and equilateral regularity characterization.

## Main declarations

* `Polygon.stepChordSqSum`, `Polygon.stepChordSqSum_def`, `Polygon.stepChordSqSum_zero`,
  `Polygon.stepChordSqSum_one`, `Polygon.stepChordSqSum_rotate`, `Polygon.stepChordSqSum_reverse`,
  `Polygon.stepChordSqSum_map_isometry`.
* `Polygon.unitRegularRadius`, `Polygon.unitRegularRadius_pos`, `Polygon.unitRegularRadius_nonneg`,
  `Polygon.unitRegularOfBasis`, `Polygon.edgeLength_unitRegularOfBasis`, `Polygon.unitRegular`,
  `Polygon.edgeLength_unitRegular`, `Polygon.isPosRegular_unitRegular`,
  `Polygon.isRegular_unitRegular`, `Polygon.isStrictlyPosConvex_unitRegular`,
  `Polygon.dist_unitRegular_step`, `Polygon.stepChordSqSum_unitRegular`,
  `Polygon.isRegular_and_unitEdges_iff_exists_unitRegular`.

## References

* Shiu-Yuen Cheng, Zhongzi Wang, *Distributions of points on non-extensible closed curves in ℝ³
  realizing maximum energies*, arXiv:2306.10488 (2023) (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped Real EuclideanGeometry

namespace Polygon

section StepChordSqSum

variable {P P' : Type*} {n : ℕ} [PseudoMetricSpace P]

/-- The sum of squared `k`-step chord lengths
`∑ i : Fin n, dist (poly i) (poly ((finRotate n)^[k] i)) ^ 2`. -/
def stepChordSqSum (poly : Polygon P n) (k : ℕ) : ℝ :=
  ∑ i : Fin n, dist (poly i) (poly ((finRotate n)^[k] i)) ^ 2

/-- Definitional unfolding of `Polygon.stepChordSqSum`. -/
theorem stepChordSqSum_def (poly : Polygon P n) (k : ℕ) :
    poly.stepChordSqSum k = ∑ i : Fin n, dist (poly i) (poly ((finRotate n)^[k] i)) ^ 2 := rfl

/-- The `0`-step chord sum vanishes identically. -/
@[simp]
theorem stepChordSqSum_zero (poly : Polygon P n) : poly.stepChordSqSum 0 = 0 := by
  simp [stepChordSqSum_def]

/-- The `1`-step chord sum equals the sum of squared edge lengths. -/
@[simp]
theorem stepChordSqSum_one (poly : Polygon P n) :
    poly.stepChordSqSum 1 = ∑ i : Fin n, poly.edgeLength i ^ 2 := by
  simp [stepChordSqSum_def, edgeLength_def]

/-- Cyclic relabelling preserves `Polygon.stepChordSqSum`. -/
@[simp, grind =]
theorem stepChordSqSum_rotate (poly : Polygon P n) (k : ℕ) :
    poly.rotate.stepChordSqSum k = poly.stepChordSqSum k := by
  simp only [stepChordSqSum_def, rotate_apply]
  have hcomm : ∀ i : Fin n,
      finRotate n ((finRotate n)^[k] i) = (finRotate n)^[k] (finRotate n i) := fun i ↦
    (Function.iterate_succ_apply' (finRotate n) k i).symm.trans
      (Function.iterate_succ_apply (finRotate n) k i)
  simp_rw [hcomm]
  exact Equiv.sum_comp (finRotate n) fun j ↦ dist (poly j) (poly ((finRotate n)^[k] j)) ^ 2

private lemma neg_finRotate (n : ℕ) (x : Fin n) : -(finRotate n x) = (finRotate n).symm (-x) := by
  cases n with
  | zero => exact x.elim0
  | succ m =>
    rw [finRotate_apply, finRotate_symm_apply, sub_eq_add_neg]
    abel

private lemma neg_finRotate_iterate (n k : ℕ) (i : Fin n) :
    -((finRotate n)^[k] i) = (finRotate n).symm^[k] (-i) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', neg_finRotate, ih]

/-- Reversing orientation preserves `Polygon.stepChordSqSum`. -/
@[simp, grind =]
theorem stepChordSqSum_reverse (poly : Polygon P n) (k : ℕ) :
    poly.reverse.stepChordSqSum k = poly.stepChordSqSum k := by
  simp only [stepChordSqSum_def, reverse_apply, neg_finRotate_iterate]
  let p : Equiv.Perm (Fin n) := (finRotate n)⁻¹ ^ k
  let σ : Fin n ≃ Fin n := (Equiv.neg (Fin n)).trans p
  have hsum := Equiv.sum_comp σ fun j ↦ dist (poly j) (poly ((finRotate n)^[k] j)) ^ 2
  rw [← hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hσ : σ i = (finRotate n).symm^[k] (-i) := by
    change (((finRotate n)⁻¹ ^ k : Equiv.Perm (Fin n)) : Fin n → Fin n) (-i) = _
    rw [Equiv.Perm.coe_pow]
    rfl
  have hinv : (finRotate n)^[k] ((finRotate n).symm^[k] (-i)) = -i := by
    change ((finRotate n ^ k : Equiv.Perm (Fin n)) (((finRotate n)⁻¹ ^ k : Equiv.Perm (Fin n))
      (-i))) = -i
    rw [← Equiv.Perm.mul_apply, inv_pow, mul_inv_cancel, Equiv.Perm.one_apply]
  rw [hσ, hinv, dist_comm]

/-- Mapping a polygon by an isometry preserves `Polygon.stepChordSqSum`. -/
@[simp]
theorem stepChordSqSum_map_isometry [PseudoMetricSpace P'] {f : P → P'} (hf : Isometry f)
    (poly : Polygon P n) (k : ℕ) :
    (poly.map f).stepChordSqSum k = poly.stepChordSqSum k := by
  simp [stepChordSqSum_def, map_apply, hf.dist_eq]

end StepChordSqSum

section UnitRegular

variable {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma sin_pi_div_pos {n : ℕ} (hn : 2 ≤ n) : 0 < Real.sin (Real.pi / n) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  exact Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hn_pos)
    ((div_lt_iff₀ hn_pos).mpr (by nlinarith [Real.pi_pos]))

/-- Circumradius `(2 * Real.sin (Real.pi / n))⁻¹` of a regular `n`-gon of edge length `1`. -/
noncomputable def unitRegularRadius (n : ℕ) : ℝ := (2 * Real.sin (Real.pi / n))⁻¹

/-- Definitional unfolding of `Polygon.unitRegularRadius`. -/
theorem unitRegularRadius_def (n : ℕ) :
    unitRegularRadius n = (2 * Real.sin (Real.pi / n))⁻¹ := rfl

/-- Positivity of `Polygon.unitRegularRadius n` for `2 ≤ n`. -/
theorem unitRegularRadius_pos {n : ℕ} (hn : 2 ≤ n) : 0 < unitRegularRadius n :=
  inv_pos.mpr (mul_pos two_pos (sin_pi_div_pos hn))

/-- Nonnegativity of `Polygon.unitRegularRadius n` for `2 ≤ n`. -/
theorem unitRegularRadius_nonneg {n : ℕ} (hn : 2 ≤ n) : 0 ≤ unitRegularRadius n :=
  (unitRegularRadius_pos hn).le

/-- Unit-edge regular planar `n`-gon over `b : OrthonormalBasis (Fin 2) ℝ E`. -/
noncomputable def unitRegularOfBasis [AddTorsor E P] (b : OrthonormalBasis (Fin 2) ℝ E)
    (n : ℕ) (c : P) (θ₀ : ℝ) : Polygon P n :=
  regularOfBasis b n c (unitRegularRadius n) θ₀

/-- Definitional unfolding of `Polygon.unitRegularOfBasis`. -/
theorem unitRegularOfBasis_def [AddTorsor E P] (b : OrthonormalBasis (Fin 2) ℝ E)
    (n : ℕ) (c : P) (θ₀ : ℝ) :
    unitRegularOfBasis b n c θ₀ = regularOfBasis b n c (unitRegularRadius n) θ₀ := rfl

/-- Every edge of `Polygon.unitRegularOfBasis` has length `1` (`2 ≤ n`). -/
theorem edgeLength_unitRegularOfBasis [MetricSpace P] [NormedAddTorsor E P]
    (b : OrthonormalBasis (Fin 2) ℝ E) {n : ℕ} (hn : 2 ≤ n) (c : P) (θ₀ : ℝ) (i : Fin n) :
    (unitRegularOfBasis b n c θ₀).edgeLength i = 1 := by
  rw [unitRegularOfBasis_def, edgeLength_regularOfBasis b hn c (unitRegularRadius_nonneg hn) θ₀ i,
    unitRegularRadius_def]
  have hs := (sin_pi_div_pos hn).ne'
  field_simp [hs]

/-- Canonical unit-edge regular `n`-gon in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def unitRegular (n : ℕ) (c : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ) :
    Polygon (EuclideanSpace ℝ (Fin 2)) n :=
  regular n c (unitRegularRadius n) θ₀

/-- Definitional unfolding of `Polygon.unitRegular`. -/
theorem unitRegular_def (n : ℕ) (c : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ) :
    unitRegular n c θ₀ = regular n c (unitRegularRadius n) θ₀ := rfl

/-- Every edge of `Polygon.unitRegular` has length `1` (`2 ≤ n`). -/
theorem edgeLength_unitRegular {n : ℕ} (hn : 2 ≤ n) (c : EuclideanSpace ℝ (Fin 2))
    (θ₀ : ℝ) (i : Fin n) : (unitRegular n c θ₀).edgeLength i = 1 := by
  rw [unitRegular_def, edgeLength_regular hn c (unitRegularRadius_nonneg hn) θ₀ i,
    unitRegularRadius_def]
  have hs := (sin_pi_div_pos hn).ne'
  field_simp [hs]

/-- Every `Polygon.unitRegular` (`2 ≤ n`) is positively regular in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isPosRegular_unitRegular {n : ℕ} (hn : 2 ≤ n) (c : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ) :
    (unitRegular n c θ₀).IsPosRegular EuclideanGeometry.stdPlaneOrientation :=
  isPosRegular_regular n c (unitRegularRadius_nonneg hn) θ₀

/-- Every `Polygon.unitRegular` (`2 ≤ n`) is regular in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isRegular_unitRegular {n : ℕ} (hn : 2 ≤ n) (c : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ) :
    (unitRegular n c θ₀).IsRegular EuclideanGeometry.stdPlaneOrientation :=
  (isPosRegular_unitRegular hn c θ₀).isRegular

/-- Every `Polygon.unitRegular` (`3 ≤ n`) is strictly positively convex. -/
theorem isStrictlyPosConvex_unitRegular {n : ℕ} (hn : 3 ≤ n) (c : EuclideanSpace ℝ (Fin 2))
    (θ₀ : ℝ) :
    (unitRegular n c θ₀).IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation :=
  isStrictlyPosConvex_regular hn c (unitRegularRadius_pos (by omega)) θ₀

private lemma finRotate_iterate_val {n : ℕ} (k : ℕ) (i : Fin n) :
    ((finRotate n)^[k] i : ℕ) = (i.val + k) % n := by
  have h1 : (finRotate n)^[k] i = (finRotate n ^ k) i := by rw [Equiv.Perm.coe_pow]
  rw [h1, Fin.coe_finRotate_pow]

/-- Exact `k`-step chord length of `Polygon.unitRegular` (`2 ≤ n`). -/
theorem dist_unitRegular_step {n : ℕ} (hn : 2 ≤ n) (c : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ)
    (k : ℕ) (i : Fin n) :
    dist (unitRegular n c θ₀ i) (unitRegular n c θ₀ ((finRotate n)^[k] i)) =
      |Real.sin (k * Real.pi / n)| / Real.sin (Real.pi / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsin_pos := sin_pi_div_pos hn
  have hq : ((i.val + k : ℕ) : ℝ) =
      ((i.val + k) / n : ℕ) * (n : ℝ) + ((finRotate n)^[k] i : ℕ) := by
    rw [finRotate_iterate_val]
    exact_mod_cast (by rw [mul_comm]; exact (Nat.div_add_mod (i.val + k) n).symm)
  push_cast at hq
  set q : ℕ := (i.val + k) / n
  have hθ : θ₀ + 2 * Real.pi * ((finRotate n)^[k] i : ℕ) / n =
      (θ₀ + 2 * Real.pi * i.val / n + 2 * Real.pi * k / n) + (-q : ℤ) * (2 * Real.pi) := by
    push_cast
    field_simp [hn_pos.ne']
    linear_combination -2 * Real.pi * hq
  have hcos : Real.cos (θ₀ + 2 * Real.pi * ((finRotate n)^[k] i : ℕ) / n) =
      Real.cos (θ₀ + 2 * Real.pi * i.val / n + 2 * Real.pi * k / n) := by
    rw [hθ, Real.cos_add_int_mul_two_pi]
  have hsin : Real.sin (θ₀ + 2 * Real.pi * ((finRotate n)^[k] i : ℕ) / n) =
      Real.sin (θ₀ + 2 * Real.pi * i.val / n + 2 * Real.pi * k / n) := by
    rw [hθ, Real.sin_add_int_mul_two_pi]
  rw [dist_comm, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [unitRegular_def, regular_apply, ↓reduceIte, Fin.isValue,
    show ¬((1 : Fin 2) = 0) by decide,
    add_sub_add_left_eq_sub, Real.dist_eq, sq_abs, hcos, hsin]
  set α := θ₀ + 2 * Real.pi * i.val / n
  set δ := 2 * Real.pi * k / n
  have hcd : Real.cos δ = 1 - 2 * Real.sin (k * Real.pi / n) ^ 2 := by
    have h2 : Real.cos (2 * (k * Real.pi / n)) =
        Real.cos (k * Real.pi / n) ^ 2 - Real.sin (k * Real.pi / n) ^ 2 :=
      Real.cos_two_mul' (k * Real.pi / n)
    rw [show 2 * (k * Real.pi / n) = δ by dsimp [δ]; ring] at h2
    linarith [Real.sin_sq_add_cos_sq (k * Real.pi / n)]
  have hc := Real.cos_sub (α + δ) α
  rw [add_sub_cancel_left, hcd] at hc
  have hident : (Real.cos (α + δ) - Real.cos α) ^ 2 + (Real.sin (α + δ) - Real.sin α) ^ 2 =
      4 * Real.sin (k * Real.pi / n) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq (α + δ), Real.sin_sq_add_cos_sq α]
  have hsq : (unitRegularRadius n * Real.cos (α + δ) - unitRegularRadius n * Real.cos α) ^ 2 +
      (unitRegularRadius n * Real.sin (α + δ) - unitRegularRadius n * Real.sin α) ^ 2 =
      (|Real.sin (k * Real.pi / n)| / Real.sin (Real.pi / n)) ^ 2 := by
    calc
      (unitRegularRadius n * Real.cos (α + δ) - unitRegularRadius n * Real.cos α) ^ 2 +
          (unitRegularRadius n * Real.sin (α + δ) - unitRegularRadius n * Real.sin α) ^ 2
        = unitRegularRadius n ^ 2 *
            ((Real.cos (α + δ) - Real.cos α) ^ 2 + (Real.sin (α + δ) - Real.sin α) ^ 2) := by
          ring
      _ = (2 * Real.sin (Real.pi / n))⁻¹ ^ 2 * (4 * Real.sin (k * Real.pi / n) ^ 2) := by
          rw [unitRegularRadius_def, hident]
      _ = (|Real.sin (k * Real.pi / n)| / Real.sin (Real.pi / n)) ^ 2 := by
          rw [div_pow, sq_abs]
          field_simp [hsin_pos.ne']
          ring
  rw [hsq, Real.sqrt_sq (div_nonneg (abs_nonneg _) hsin_pos.le)]

/-- Exact `k`-step squared chord sum of `Polygon.unitRegular` (`2 ≤ n`). -/
theorem stepChordSqSum_unitRegular {n : ℕ} (hn : 2 ≤ n) (c : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ)
    (k : ℕ) :
    (unitRegular n c θ₀).stepChordSqSum k =
      (Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2 * n := by
  rw [stepChordSqSum_def]
  simp_rw [dist_unitRegular_step hn c θ₀ k, div_pow, sq_abs, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, mul_comm]

/-- A planar `n`-gon (`3 ≤ n`) is regular with all edges of length `1` iff it or its reversal
equals `Polygon.unitRegular n c θ₀` for some `c` and `θ₀`. -/
theorem isRegular_and_unitEdges_iff_exists_unitRegular {n : ℕ} (hn : 3 ≤ n)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} :
    (poly.IsRegular EuclideanGeometry.stdPlaneOrientation ∧ ∀ i : Fin n, poly.edgeLength i = 1) ↔
      ∃ (c : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ),
        poly = unitRegular n c θ₀ ∨ poly.reverse = unitRegular n c θ₀ := by
  have hsin := sin_pi_div_pos (by omega : 2 ≤ n)
  refine ⟨fun ⟨hreg, hedge⟩ ↦ ?_, fun ⟨c, θ₀, h⟩ ↦ ?_⟩
  · have i0 : Fin n := ⟨0, by omega⟩
    have hedge_rev : poly.reverse.edgeLength i0 = 1 := by
      rw [edgeLength_reverse]; exact hedge (-finRotate n i0)
    rcases isRegular_iff_exists_regular.mp hreg with
      ⟨c, r, θ₀, hr, rfl⟩ | ⟨c, r, θ₀, hr, hrev⟩
    · have h1 := hedge i0
      rw [edgeLength_regular (by omega) c hr θ₀ i0] at h1
      have hr_eq : r = unitRegularRadius n := by
        rw [unitRegularRadius_def]
        exact eq_inv_of_mul_eq_one_left (by linarith)
      exact ⟨c, θ₀, Or.inl (by rw [hr_eq]; rfl)⟩
    · have h1 := hedge_rev
      rw [hrev, edgeLength_regular (by omega) c hr θ₀ i0] at h1
      have hr_eq : r = unitRegularRadius n := by
        rw [unitRegularRadius_def]
        exact eq_inv_of_mul_eq_one_left (by linarith)
      exact ⟨c, θ₀, Or.inr (by rw [hrev, hr_eq]; rfl)⟩
  · rcases h with rfl | hrev
    · exact ⟨isRegular_unitRegular (by omega) c θ₀, edgeLength_unitRegular (by omega) c θ₀⟩
    · refine ⟨(isRegular_reverse_iff _ _).mp (hrev ▸ isRegular_unitRegular (by omega) c θ₀),
        fun i ↦ ?_⟩
      have he := edgeLength_unitRegular (by omega) c θ₀ (-finRotate n i)
      rw [← hrev, edgeLength_reverse, Fin.finRotate_neg_finRotate, neg_neg] at he
      exact he

end UnitRegular

end Polygon
