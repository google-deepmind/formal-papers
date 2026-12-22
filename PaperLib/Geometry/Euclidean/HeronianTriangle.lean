module

public import PaperLib.Geometry.Euclidean.BarycentricLine

/-!
# Heronian Triangles, Planar Realization, and Equable Classification

This module develops the arithmetic and planar Euclidean geometry of Heronian triangles (triangles
with positive integer side lengths and positive integer area):

* **Heronian triangles and semiperimeter invariants**: `EuclideanGeometry.HeronianTriangle`
  packages positive integer side lengths $(a, b, c)$ satisfying the strict triangle inequalities
  together with positive integer area $A$ satisfying Heron's identity
  $16 A^2 = (a + b + c)(b + c - a)(a + c - b)(a + b - c)$. We prove that the perimeter
  $p = a + b + c$ is always even, the semiperimeter $s = p / 2$ and semiperimeter differences
  $x = s - a$, $y = s - b$, $z = s - c$ are positive integers satisfying $s x y z = A^2$, and
  $16 A^2$ matches `EuclideanGeometry.heronPoly16`.
* **Planar Euclidean realization**: `EuclideanGeometry.HeronianTriangle.toEuclideanTriangle`
  constructs an explicit affinely independent triangle in $\mathbb{R}^2$ whose pairwise vertex
  distances equal $(a, b, c)$.
* **Congruence, sorted semiperimeter differences, and equable triangles**: `AreCongruent`
  identifies Heronian triangles up to side-length permutation via `sortedSides`,
  `sortedSubA ≤ sortedSubB ≤ sortedSubC` orders the semiperimeter differences canonically,
  `IsEquable` ($A = p$) and `AreAmicable` ($A_1 = p_2$ and $A_2 = p_1$) formalize equable and
  amicable Heronian triangles, and `HeronianTriangle.isEquable_iff_areCongruent` proves Dickson's
  complete classification of the five equable Heronian triangles: $(5, 12, 13)$, $(6, 8, 10)$,
  $(6, 25, 29)$, $(7, 15, 20)$, and $(9, 10, 17)$.

## Main declarations

* `EuclideanGeometry.HeronianTriangle`: structure representing a Heronian triangle with integer
  sides $(a, b, c)$ and integer area $A$.
* `EuclideanGeometry.HeronianTriangle.perimeter`,
  `EuclideanGeometry.HeronianTriangle.semiperimeter`,
  `EuclideanGeometry.HeronianTriangle.subA`,
  `EuclideanGeometry.HeronianTriangle.subB`,
  `EuclideanGeometry.HeronianTriangle.subC`: perimeter, semiperimeter, and semiperimeter
  differences, with `two_mul_semiperimeter` and `semiperimeter_mul_subs_eq_area_sq`.
* `EuclideanGeometry.HeronianTriangle.heronPoly16_intCast`: bridge to
  `EuclideanGeometry.heronPoly16`.
* `EuclideanGeometry.HeronianTriangle.toEuclideanTriangle`: realization as an
  `Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))` with exact side lengths $(a, b, c)$.
* `EuclideanGeometry.HeronianTriangle.sortedSides`,
  `EuclideanGeometry.HeronianTriangle.AreCongruent`,
  `EuclideanGeometry.HeronianTriangle.sortedSubA`,
  `EuclideanGeometry.HeronianTriangle.sortedSubB`,
  `EuclideanGeometry.HeronianTriangle.sortedSubC`: congruence up to permutation of sides and
  canonical sorted semiperimeter differences.
* `EuclideanGeometry.HeronianTriangle.IsEquable`,
  `EuclideanGeometry.HeronianTriangle.AreAmicable`,
  `EuclideanGeometry.HeronianTriangle.isEquable_iff_areCongruent`: equable and amicable Heronian
  triangles and the classification of all five equable Heronian triangles.

## Source correspondence

* Section:
  - Definition:
    `EuclideanGeometry.HeronianTriangle`,
    `EuclideanGeometry.HeronianTriangle.perimeter`,
    `EuclideanGeometry.HeronianTriangle.semiperimeter`,
    `EuclideanGeometry.HeronianTriangle.subA`,
    `EuclideanGeometry.HeronianTriangle.subB`,
    `EuclideanGeometry.HeronianTriangle.subC`.
  - Proposition:
    `EuclideanGeometry.HeronianTriangle.two_mul_semiperimeter`,
    `EuclideanGeometry.HeronianTriangle.even_perimeter`,
    `EuclideanGeometry.HeronianTriangle.subA_pos`,
    `EuclideanGeometry.HeronianTriangle.subB_pos`,
    `EuclideanGeometry.HeronianTriangle.subC_pos`,
    `EuclideanGeometry.HeronianTriangle.subA_add_subB_add_subC`,
    `EuclideanGeometry.HeronianTriangle.subB_add_subC`,
    `EuclideanGeometry.HeronianTriangle.subA_add_subC`,
    `EuclideanGeometry.HeronianTriangle.subA_add_subB`,
    `EuclideanGeometry.HeronianTriangle.semiperimeter_mul_subs_eq_area_sq`,
    `EuclideanGeometry.HeronianTriangle.heronPoly16_intCast`.
  - Proposition:
    `EuclideanGeometry.HeronianTriangle.toEuclideanVertices`,
    `EuclideanGeometry.HeronianTriangle.affineIndependent_toEuclideanVertices`,
    `EuclideanGeometry.HeronianTriangle.toEuclideanTriangle`,
    `EuclideanGeometry.HeronianTriangle.dist_toEuclideanTriangle_zero_one`,
    `EuclideanGeometry.HeronianTriangle.dist_toEuclideanTriangle_zero_two`,
    `EuclideanGeometry.HeronianTriangle.dist_toEuclideanTriangle_one_two`.
  - Definition:
    `EuclideanGeometry.HeronianTriangle.sortedSides`,
    `EuclideanGeometry.HeronianTriangle.AreCongruent`,
    `EuclideanGeometry.HeronianTriangle.sortedSubA`,
    `EuclideanGeometry.HeronianTriangle.sortedSubB`,
    `EuclideanGeometry.HeronianTriangle.sortedSubC`,
    `EuclideanGeometry.HeronianTriangle.areCongruent_iff_sortedSubs_eq`.
  - Theorem:
    `EuclideanGeometry.HeronianTriangle.IsEquable`,
    `EuclideanGeometry.HeronianTriangle.AreAmicable`,
    `EuclideanGeometry.HeronianTriangle.equableTriFiveTwelveThirteen`,
    `EuclideanGeometry.HeronianTriangle.equableTriSixEightTen`,
    `EuclideanGeometry.HeronianTriangle.equableTriSixTwentyFiveTwentyNine`,
    `EuclideanGeometry.HeronianTriangle.equableTriSevenFifteenTwenty`,
    `EuclideanGeometry.HeronianTriangle.equableTriNineTenSeventeen`,
    `EuclideanGeometry.HeronianTriangle.isEquable_iff_areCongruent`.

## References

* Nart Shalqini, *N-sociable Heronian Triangles*, arXiv:2112.05517 (2021) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open scoped EuclideanGeometry

namespace EuclideanGeometry

/-! ### Heronian triangles and semiperimeter invariants -/

/-- A Heronian triangle: a non-degenerate triangle with positive integer side lengths $(a, b, c)$
and positive integer area $A$ satisfying Heron's formula
$16 A^2 = (a + b + c)(b + c - a)(a + c - b)(a + b - c)$. -/
@[ext]
structure HeronianTriangle where
  /-- First side length. -/
  a : ℕ
  /-- Second side length. -/
  b : ℕ
  /-- Third side length. -/
  c : ℕ
  /-- Positive integer area. -/
  area : ℕ
  /-- Positivity of the first side length. -/
  a_pos : 0 < a
  /-- Positivity of the second side length. -/
  b_pos : 0 < b
  /-- Positivity of the third side length. -/
  c_pos : 0 < c
  /-- Positivity of the integer area. -/
  area_pos : 0 < area
  /-- First strict triangle inequality. -/
  a_lt_b_add_c : a < b + c
  /-- Second strict triangle inequality. -/
  b_lt_a_add_c : b < a + c
  /-- Third strict triangle inequality. -/
  c_lt_a_add_b : c < a + b
  /-- Heron's integer area identity $16 A^2 = (a+b+c)(b+c-a)(a+c-b)(a+b-c)$. -/
  heron_eq : 16 * area ^ 2 = (a + b + c) * (b + c - a) * (a + c - b) * (a + b - c)

namespace HeronianTriangle

/-- Perimeter $p = a + b + c$ of a Heronian triangle. -/
def perimeter (H : HeronianTriangle) : ℕ := H.a + H.b + H.c

theorem perimeter_def (H : HeronianTriangle) : H.perimeter = H.a + H.b + H.c := rfl

/-- Integer semiperimeter $s = (a + b + c) / 2$ of a Heronian triangle. -/
def semiperimeter (H : HeronianTriangle) : ℕ := H.perimeter / 2

theorem semiperimeter_def (H : HeronianTriangle) : H.semiperimeter = H.perimeter / 2 := rfl

/-- First semiperimeter difference $x = s - a$. -/
def subA (H : HeronianTriangle) : ℕ := H.semiperimeter - H.a

theorem subA_def (H : HeronianTriangle) : H.subA = H.semiperimeter - H.a := rfl

/-- Second semiperimeter difference $y = s - b$. -/
def subB (H : HeronianTriangle) : ℕ := H.semiperimeter - H.b

theorem subB_def (H : HeronianTriangle) : H.subB = H.semiperimeter - H.b := rfl

/-- Third semiperimeter difference $z = s - c$. -/
def subC (H : HeronianTriangle) : ℕ := H.semiperimeter - H.c

theorem subC_def (H : HeronianTriangle) : H.subC = H.semiperimeter - H.c := rfl

/-- The perimeter of a Heronian triangle is even, so $2 s = p$. -/
theorem two_mul_semiperimeter (H : HeronianTriangle) : 2 * H.semiperimeter = H.perimeter := by
  have ha := H.a_lt_b_add_c
  have hb := H.b_lt_a_add_c
  have hc := H.c_lt_a_add_b
  have hheron := H.heron_eq
  rw [semiperimeter_def, perimeter_def] at *
  by_cases hp : (H.a + H.b + H.c) % 2 = 0
  · omega
  · exfalso
    have h1 : (H.a + H.b + H.c) % 2 = 1 := by omega
    have h2 : (H.b + H.c - H.a) % 2 = 1 := by omega
    have h3 : (H.a + H.c - H.b) % 2 = 1 := by omega
    have h4 : (H.a + H.b - H.c) % 2 = 1 := by omega
    have hrhs : ((H.a + H.b + H.c) * (H.b + H.c - H.a) * (H.a + H.c - H.b) *
        (H.a + H.b - H.c)) % 2 = 1 := by
      simp [Nat.mul_mod, h1, h2, h3, h4]
    have hlhs : (16 * H.area ^ 2) % 2 = 0 := by omega
    omega

/-- The perimeter of every Heronian triangle is even. -/
theorem even_perimeter (H : HeronianTriangle) : Even H.perimeter :=
  ⟨H.semiperimeter, by linarith [H.two_mul_semiperimeter]⟩

/-- The semiperimeter of a Heronian triangle is at least $2$. -/
theorem two_le_semiperimeter (H : HeronianTriangle) : 2 ≤ H.semiperimeter := by
  have := H.two_mul_semiperimeter
  have := H.a_pos; have := H.b_pos; have := H.c_pos
  rw [perimeter_def] at *
  omega

/-- Positivity of the semiperimeter $s > 0$. -/
theorem semiperimeter_pos (H : HeronianTriangle) : 0 < H.semiperimeter :=
  lt_of_lt_of_le (by decide) H.two_le_semiperimeter

/-- Positivity of $x = s - a$. -/
theorem subA_pos (H : HeronianTriangle) : 0 < H.subA := by
  have := H.two_mul_semiperimeter; have := H.a_lt_b_add_c
  rw [subA_def, perimeter_def] at *; omega

/-- Positivity of $y = s - b$. -/
theorem subB_pos (H : HeronianTriangle) : 0 < H.subB := by
  have := H.two_mul_semiperimeter; have := H.b_lt_a_add_c
  rw [subB_def, perimeter_def] at *; omega

/-- Positivity of $z = s - c$. -/
theorem subC_pos (H : HeronianTriangle) : 0 < H.subC := by
  have := H.two_mul_semiperimeter; have := H.c_lt_a_add_b
  rw [subC_def, perimeter_def] at *; omega

/-- Sum of semiperimeter differences: $x + y + z = s$. -/
theorem subA_add_subB_add_subC (H : HeronianTriangle) :
    H.subA + H.subB + H.subC = H.semiperimeter := by
  have := H.two_mul_semiperimeter; have := H.a_lt_b_add_c
  have := H.b_lt_a_add_c; have := H.c_lt_a_add_b
  rw [subA_def, subB_def, subC_def, perimeter_def] at *; omega

/-- Side reconstruction $y + z = a$. -/
theorem subB_add_subC (H : HeronianTriangle) : H.subB + H.subC = H.a := by
  have := H.two_mul_semiperimeter; have := H.b_lt_a_add_c; have := H.c_lt_a_add_b
  rw [subB_def, subC_def, perimeter_def] at *; omega

/-- Side reconstruction $x + z = b$. -/
theorem subA_add_subC (H : HeronianTriangle) : H.subA + H.subC = H.b := by
  have := H.two_mul_semiperimeter; have := H.a_lt_b_add_c; have := H.c_lt_a_add_b
  rw [subA_def, subC_def, perimeter_def] at *; omega

/-- Side reconstruction $x + y = c$. -/
theorem subA_add_subB (H : HeronianTriangle) : H.subA + H.subB = H.c := by
  have := H.two_mul_semiperimeter; have := H.a_lt_b_add_c; have := H.b_lt_a_add_c
  rw [subA_def, subB_def, perimeter_def] at *; omega

theorem two_mul_subA (H : HeronianTriangle) : 2 * H.subA = H.b + H.c - H.a := by
  have := H.two_mul_semiperimeter; have := H.a_lt_b_add_c
  rw [subA_def, perimeter_def] at *; omega

theorem two_mul_subB (H : HeronianTriangle) : 2 * H.subB = H.a + H.c - H.b := by
  have := H.two_mul_semiperimeter; have := H.b_lt_a_add_c
  rw [subB_def, perimeter_def] at *; omega

theorem two_mul_subC (H : HeronianTriangle) : 2 * H.subC = H.a + H.b - H.c := by
  have := H.two_mul_semiperimeter; have := H.c_lt_a_add_b
  rw [subC_def, perimeter_def] at *; omega

/-- Heron's semiperimeter identity: $s x y z = A^2$. -/
theorem semiperimeter_mul_subs_eq_area_sq (H : HeronianTriangle) :
    H.semiperimeter * H.subA * H.subB * H.subC = H.area ^ 2 := by
  have h16 : 16 * (H.semiperimeter * H.subA * H.subB * H.subC) =
      (2 * H.semiperimeter) * (2 * H.subA) * (2 * H.subB) * (2 * H.subC) := by ring
  rw [H.two_mul_semiperimeter, H.perimeter_def, H.two_mul_subA, H.two_mul_subB,
    H.two_mul_subC, ← H.heron_eq] at h16
  omega

/-- Connection to `EuclideanGeometry.heronPoly16`:
$\mathrm{heronPoly16}(a, b, c) = 16 A^2$. -/
theorem heronPoly16_intCast (H : HeronianTriangle) :
    heronPoly16 (H.a : ℤ) (H.b : ℤ) (H.c : ℤ) = 16 * (H.area : ℤ) ^ 2 := by
  rw [heronPoly16_eq_factored]
  have ha : ((H.b + H.c - H.a : ℕ) : ℤ) = -(H.a : ℤ) + (H.b : ℤ) + (H.c : ℤ) := by
    have := H.a_lt_b_add_c; omega
  have hb : ((H.a + H.c - H.b : ℕ) : ℤ) = (H.a : ℤ) - (H.b : ℤ) + (H.c : ℤ) := by
    have := H.b_lt_a_add_c; omega
  have hc : ((H.a + H.b - H.c : ℕ) : ℤ) = (H.a : ℤ) + (H.b : ℤ) - (H.c : ℤ) := by
    have := H.c_lt_a_add_b; omega
  have hcast : ((16 * H.area ^ 2 : ℕ) : ℤ) =
      (((H.a + H.b + H.c) * (H.b + H.c - H.a) * (H.a + H.c - H.b) *
        (H.a + H.b - H.c) : ℕ) : ℤ) :=
    congrArg Nat.cast H.heron_eq
  push_cast at hcast
  rw [ha, hb, hc] at hcast
  linarith

/-! ### Planar Euclidean realization -/

/-- Explicit vertex coordinates in $\mathbb{R}^2$ realizing a Heronian triangle with
$P_0 = (0, 0)$, $P_1 = (c, 0)$, and $P_2 = \bigl(\frac{b^2 + c^2 - a^2}{2c}, \frac{2A}{c}\bigr)$. -/
noncomputable def toEuclideanVertices (H : HeronianTriangle) :
    Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[0, 0]
  | 1 => !₂[(H.c : ℝ), 0]
  | 2 => !₂[((H.b : ℝ) ^ 2 + (H.c : ℝ) ^ 2 - (H.a : ℝ) ^ 2) / (2 * (H.c : ℝ)),
      2 * (H.area : ℝ) / (H.c : ℝ)]

theorem toEuclideanVertices_zero (H : HeronianTriangle) :
    H.toEuclideanVertices 0 = !₂[0, 0] := rfl

theorem toEuclideanVertices_one (H : HeronianTriangle) :
    H.toEuclideanVertices 1 = !₂[(H.c : ℝ), 0] := rfl

theorem toEuclideanVertices_two (H : HeronianTriangle) :
    H.toEuclideanVertices 2 =
      !₂[((H.b : ℝ) ^ 2 + (H.c : ℝ) ^ 2 - (H.a : ℝ) ^ 2) / (2 * (H.c : ℝ)),
        2 * (H.area : ℝ) / (H.c : ℝ)] := rfl

/-- The three realization vertices in $\mathbb{R}^2$ are affinely independent. -/
theorem affineIndependent_toEuclideanVertices (H : HeronianTriangle) :
    AffineIndependent ℝ H.toEuclideanVertices := by
  rw [affineIndependent_iff_of_fintype]
  intro w hwsum hw
  have hc : (H.c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt H.c_pos)
  have hA : (H.area : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt H.area_pos)
  have hw' := Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero
    (s := Finset.univ) (p := H.toEuclideanVertices) w hwsum 0
  rw [hw', Finset.weightedVSubOfPoint_apply] at hw
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hw
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hw
  rw [Fin.sum_univ_three] at hwsum h0 h1
  simp only [toEuclideanVertices_zero, toEuclideanVertices_one, toEuclideanVertices_two,
    vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, sub_zero] at h0 h1
  change w 0 * 0 + w 1 * (H.c : ℝ) +
      w 2 * (((H.b : ℝ) ^ 2 + (H.c : ℝ) ^ 2 - (H.a : ℝ) ^ 2) / (2 * (H.c : ℝ))) = 0 at h0
  change w 0 * 0 + w 1 * 0 + w 2 * (2 * (H.area : ℝ) / (H.c : ℝ)) = 0 at h1
  simp only [mul_zero, zero_add] at h0 h1
  have hw2 : w 2 = 0 :=
    (mul_eq_zero.mp h1).resolve_right (div_ne_zero (mul_ne_zero two_ne_zero hA) hc)
  have hw1 : w 1 = 0 := by
    rw [hw2, zero_mul, add_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_right hc
  have hw0 : w 0 = 0 := by linarith
  intro i
  fin_cases i
  · exact hw0
  · exact hw1
  · exact hw2

/-- Realization of a Heronian triangle as an `Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))`. -/
noncomputable def toEuclideanTriangle (H : HeronianTriangle) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨H.toEuclideanVertices, H.affineIndependent_toEuclideanVertices⟩

@[simp]
theorem toEuclideanTriangle_points (H : HeronianTriangle) :
    H.toEuclideanTriangle.points = H.toEuclideanVertices := rfl

private theorem heronPoly16_realCast (H : HeronianTriangle) :
    heronPoly16 (H.a : ℝ) (H.b : ℝ) (H.c : ℝ) = 16 * (H.area : ℝ) ^ 2 := by
  have hz := H.heronPoly16_intCast
  have hr : ((heronPoly16 (H.a : ℤ) (H.b : ℤ) (H.c : ℤ) : ℤ) : ℝ) =
      ((16 * (H.area : ℤ) ^ 2 : ℤ) : ℝ) := congrArg Int.cast hz
  rw [heronPoly16_apply] at hr ⊢
  push_cast at hr
  exact hr

/-- Side length $d(P_0, P_1) = c$ in the Euclidean plane realization. -/
theorem dist_toEuclideanTriangle_zero_one (H : HeronianTriangle) :
    dist (H.toEuclideanTriangle.points 0) (H.toEuclideanTriangle.points 1) = (H.c : ℝ) := by
  rw [toEuclideanTriangle_points, toEuclideanVertices_zero, toEuclideanVertices_one,
    EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.dist_eq, sub_zero, sq_abs]
  norm_num

/-- Side length $d(P_0, P_2) = b$ in the Euclidean plane realization. -/
theorem dist_toEuclideanTriangle_zero_two (H : HeronianTriangle) :
    dist (H.toEuclideanTriangle.points 0) (H.toEuclideanTriangle.points 2) = (H.b : ℝ) := by
  have hc : (H.c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt H.c_pos)
  have hheron := H.heronPoly16_realCast
  rw [heronPoly16_eq_four_mul_sq_sub_conwaySA_sq, conwaySA_apply] at hheron
  rw [toEuclideanTriangle_points, toEuclideanVertices_zero, toEuclideanVertices_two,
    EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.dist_eq, zero_sub, sq_abs, neg_sq]
  have hsq : (((H.b : ℝ) ^ 2 + (H.c : ℝ) ^ 2 - (H.a : ℝ) ^ 2) / (2 * (H.c : ℝ))) ^ 2 +
      (2 * (H.area : ℝ) / (H.c : ℝ)) ^ 2 = (H.b : ℝ) ^ 2 := by
    field_simp [hc]
    linarith
  rw [hsq]
  exact Real.sqrt_sq (Nat.cast_nonneg H.b)

/-- Side length $d(P_1, P_2) = a$ in the Euclidean plane realization. -/
theorem dist_toEuclideanTriangle_one_two (H : HeronianTriangle) :
    dist (H.toEuclideanTriangle.points 1) (H.toEuclideanTriangle.points 2) = (H.a : ℝ) := by
  have hc : (H.c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt H.c_pos)
  have hheron := H.heronPoly16_realCast
  rw [heronPoly16_eq_four_mul_sq_sub_conwaySA_sq, conwaySA_apply] at hheron
  rw [toEuclideanTriangle_points, toEuclideanVertices_one, toEuclideanVertices_two,
    EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.dist_eq, zero_sub, sq_abs, neg_sq]
  have hsq : ((H.c : ℝ) - ((H.b : ℝ) ^ 2 + (H.c : ℝ) ^ 2 - (H.a : ℝ) ^ 2) /
      (2 * (H.c : ℝ))) ^ 2 + (2 * (H.area : ℝ) / (H.c : ℝ)) ^ 2 = (H.a : ℝ) ^ 2 := by
    field_simp [hc]
    linarith
  rw [hsq]
  exact Real.sqrt_sq (Nat.cast_nonneg H.a)

/-! ### Congruence and sorted semiperimeter differences -/

private theorem sort3_prod_aux (x y z : ℕ) :
    min x (min y z) * (x + y + z - min x (min y z) - max x (max y z)) * max x (max y z) =
      x * y * z := by
  by_cases hxy : x ≤ y <;> by_cases hyz : y ≤ z <;> by_cases hxz : x ≤ z
  · have hm : min x (min y z) = x := by omega
    have hM : max x (max y z) = z := by omega
    have hb : x + y + z - x - z = y := by omega
    rw [hm, hM, hb]
  · omega
  · have hm : min x (min y z) = x := by omega
    have hM : max x (max y z) = y := by omega
    have hb : x + y + z - x - y = z := by omega
    rw [hm, hM, hb]; ring
  · have hm : min x (min y z) = z := by omega
    have hM : max x (max y z) = y := by omega
    have hb : x + y + z - z - y = x := by omega
    rw [hm, hM, hb]; ring
  · have hm : min x (min y z) = y := by omega
    have hM : max x (max y z) = z := by omega
    have hb : x + y + z - y - z = x := by omega
    rw [hm, hM, hb]; ring
  · have hm : min x (min y z) = y := by omega
    have hM : max x (max y z) = x := by omega
    have hb : x + y + z - y - x = z := by omega
    rw [hm, hM, hb]; ring
  · omega
  · have hm : min x (min y z) = z := by omega
    have hM : max x (max y z) = x := by omega
    have hb : x + y + z - z - x = y := by omega
    rw [hm, hM, hb]; ring

/-- Non-decreasing rearrangement $(a_{\mathrm{sort}} \le b_{\mathrm{sort}} \le c_{\mathrm{sort}})$
of the side lengths $(a, b, c)$ of a Heronian triangle. -/
def sortedSides (H : HeronianTriangle) : ℕ × ℕ × ℕ :=
  (min H.a (min H.b H.c),
   H.a + H.b + H.c - min H.a (min H.b H.c) - max H.a (max H.b H.c),
   max H.a (max H.b H.c))

theorem sortedSides_def (H : HeronianTriangle) :
    H.sortedSides =
      (min H.a (min H.b H.c),
       H.a + H.b + H.c - min H.a (min H.b H.c) - max H.a (max H.b H.c),
       max H.a (max H.b H.c)) := rfl

theorem sortedSides_le (H : HeronianTriangle) :
    H.sortedSides.1 ≤ H.sortedSides.2.1 ∧ H.sortedSides.2.1 ≤ H.sortedSides.2.2 := by
  dsimp [sortedSides]; omega

/-- Two Heronian triangles are congruent if their sorted side-length triples coincide. -/
def AreCongruent (H₁ H₂ : HeronianTriangle) : Prop := H₁.sortedSides = H₂.sortedSides

theorem areCongruent_def (H₁ H₂ : HeronianTriangle) :
    H₁.AreCongruent H₂ = (H₁.sortedSides = H₂.sortedSides) := rfl

@[refl]
theorem AreCongruent.refl (H : HeronianTriangle) : H.AreCongruent H := rfl

@[symm]
theorem AreCongruent.symm {H₁ H₂ : HeronianTriangle} (h : H₁.AreCongruent H₂) :
    H₂.AreCongruent H₁ := Eq.symm h

@[trans]
theorem AreCongruent.trans {H₁ H₂ H₃ : HeronianTriangle}
    (h₁ : H₁.AreCongruent H₂) (h₂ : H₂.AreCongruent H₃) : H₁.AreCongruent H₃ :=
  Eq.trans h₁ h₂

/-- Congruent Heronian triangles have equal perimeters. -/
theorem AreCongruent.perimeter_eq {H₁ H₂ : HeronianTriangle} (h : H₁.AreCongruent H₂) :
    H₁.perimeter = H₂.perimeter := by
  rw [areCongruent_def, sortedSides_def, sortedSides_def] at h
  have h1 : min H₁.a (min H₁.b H₁.c) = min H₂.a (min H₂.b H₂.c) := congrArg Prod.fst h
  have h2 : H₁.a + H₁.b + H₁.c - min H₁.a (min H₁.b H₁.c) - max H₁.a (max H₁.b H₁.c) =
      H₂.a + H₂.b + H₂.c - min H₂.a (min H₂.b H₂.c) - max H₂.a (max H₂.b H₂.c) :=
    congrArg (fun p : ℕ × ℕ × ℕ ↦ p.2.1) h
  have h3 : max H₁.a (max H₁.b H₁.c) = max H₂.a (max H₂.b H₂.c) :=
    congrArg (fun p : ℕ × ℕ × ℕ ↦ p.2.2) h
  rw [perimeter_def, perimeter_def]
  omega

/-- Congruent Heronian triangles have equal semiperimeters. -/
theorem AreCongruent.semiperimeter_eq {H₁ H₂ : HeronianTriangle} (h : H₁.AreCongruent H₂) :
    H₁.semiperimeter = H₂.semiperimeter := by
  rw [semiperimeter_def, semiperimeter_def, h.perimeter_eq]

/-- Smallest semiperimeter difference $x \le y \le z$ of a Heronian triangle. -/
def sortedSubA (H : HeronianTriangle) : ℕ := min H.subA (min H.subB H.subC)

/-- Middle semiperimeter difference $x \le y \le z$ of a Heronian triangle. -/
def sortedSubB (H : HeronianTriangle) : ℕ :=
  H.subA + H.subB + H.subC - min H.subA (min H.subB H.subC) - max H.subA (max H.subB H.subC)

/-- Largest semiperimeter difference $x \le y \le z$ of a Heronian triangle. -/
def sortedSubC (H : HeronianTriangle) : ℕ := max H.subA (max H.subB H.subC)

theorem sortedSubA_le_sortedSubB (H : HeronianTriangle) : H.sortedSubA ≤ H.sortedSubB := by
  dsimp [sortedSubA, sortedSubB]; omega

theorem sortedSubB_le_sortedSubC (H : HeronianTriangle) : H.sortedSubB ≤ H.sortedSubC := by
  dsimp [sortedSubB, sortedSubC]; omega

theorem sortedSubA_pos (H : HeronianTriangle) : 0 < H.sortedSubA := by
  dsimp [sortedSubA]
  have := H.subA_pos; have := H.subB_pos; have := H.subC_pos
  omega

theorem sortedSubB_pos (H : HeronianTriangle) : 0 < H.sortedSubB :=
  lt_of_lt_of_le H.sortedSubA_pos H.sortedSubA_le_sortedSubB

theorem sortedSubC_pos (H : HeronianTriangle) : 0 < H.sortedSubC :=
  lt_of_lt_of_le H.sortedSubB_pos H.sortedSubB_le_sortedSubC

theorem sortedSubA_add_sortedSubB_add_sortedSubC (H : HeronianTriangle) :
    H.sortedSubA + H.sortedSubB + H.sortedSubC = H.semiperimeter := by
  dsimp [sortedSubA, sortedSubB, sortedSubC]
  have hs := H.subA_add_subB_add_subC
  omega

theorem semiperimeter_mul_sortedSubs_eq_area_sq (H : HeronianTriangle) :
    H.semiperimeter * H.sortedSubA * H.sortedSubB * H.sortedSubC = H.area ^ 2 := by
  dsimp [sortedSubA, sortedSubB, sortedSubC]
  have hp := sort3_prod_aux H.subA H.subB H.subC
  calc
    H.semiperimeter * min H.subA (min H.subB H.subC) *
        (H.subA + H.subB + H.subC - min H.subA (min H.subB H.subC) -
          max H.subA (max H.subB H.subC)) *
        max H.subA (max H.subB H.subC)
        = H.semiperimeter * (min H.subA (min H.subB H.subC) *
            (H.subA + H.subB + H.subC - min H.subA (min H.subB H.subC) -
              max H.subA (max H.subB H.subC)) *
            max H.subA (max H.subB H.subC)) := by ring
    _ = H.semiperimeter * (H.subA * H.subB * H.subC) := by rw [hp]
    _ = H.semiperimeter * H.subA * H.subB * H.subC := by ring
    _ = H.area ^ 2 := H.semiperimeter_mul_subs_eq_area_sq

private theorem min_sub_eq_sub_max (s a b c : ℕ) (ha : a ≤ s) (hb : b ≤ s) (hc : c ≤ s) :
    min (s - a) (min (s - b) (s - c)) = s - max a (max b c) := by omega

private theorem max_sub_eq_sub_min (s a b c : ℕ) (ha : a ≤ s) (hb : b ≤ s) (hc : c ≤ s) :
    max (s - a) (max (s - b) (s - c)) = s - min a (min b c) := by omega

/-- Two Heronian triangles are congruent if and only if they have the same sorted semiperimeter
differences $(x, y, z)$. -/
theorem areCongruent_iff_sortedSubs_eq (H₁ H₂ : HeronianTriangle) :
    H₁.AreCongruent H₂ ↔
      H₁.sortedSubA = H₂.sortedSubA ∧
      H₁.sortedSubB = H₂.sortedSubB ∧
      H₁.sortedSubC = H₂.sortedSubC := by
  rw [areCongruent_def, sortedSides_def, sortedSides_def]
  dsimp [sortedSubA, sortedSubB, sortedSubC]
  have hmin1 : min H₁.subA (min H₁.subB H₁.subC) =
      H₁.semiperimeter - max H₁.a (max H₁.b H₁.c) :=
    min_sub_eq_sub_max H₁.semiperimeter H₁.a H₁.b H₁.c
      (by have := H₁.subA_pos; rw [subA_def] at this; omega)
      (by have := H₁.subB_pos; rw [subB_def] at this; omega)
      (by have := H₁.subC_pos; rw [subC_def] at this; omega)
  have hmax1 : max H₁.subA (max H₁.subB H₁.subC) =
      H₁.semiperimeter - min H₁.a (min H₁.b H₁.c) :=
    max_sub_eq_sub_min H₁.semiperimeter H₁.a H₁.b H₁.c
      (by have := H₁.subA_pos; rw [subA_def] at this; omega)
      (by have := H₁.subB_pos; rw [subB_def] at this; omega)
      (by have := H₁.subC_pos; rw [subC_def] at this; omega)
  have hmin2 : min H₂.subA (min H₂.subB H₂.subC) =
      H₂.semiperimeter - max H₂.a (max H₂.b H₂.c) :=
    min_sub_eq_sub_max H₂.semiperimeter H₂.a H₂.b H₂.c
      (by have := H₂.subA_pos; rw [subA_def] at this; omega)
      (by have := H₂.subB_pos; rw [subB_def] at this; omega)
      (by have := H₂.subC_pos; rw [subC_def] at this; omega)
  have hmax2 : max H₂.subA (max H₂.subB H₂.subC) =
      H₂.semiperimeter - min H₂.a (min H₂.b H₂.c) :=
    max_sub_eq_sub_min H₂.semiperimeter H₂.a H₂.b H₂.c
      (by have := H₂.subA_pos; rw [subA_def] at this; omega)
      (by have := H₂.subB_pos; rw [subB_def] at this; omega)
      (by have := H₂.subC_pos; rw [subC_def] at this; omega)
  rw [hmin1, hmax1, hmin2, hmax2]
  have hs1 := H₁.subA_add_subB_add_subC
  have hs2 := H₂.subA_add_subB_add_subC
  have hp1 := H₁.two_mul_semiperimeter
  have hp2 := H₂.two_mul_semiperimeter
  rw [perimeter_def] at hp1 hp2
  have hle1a : max H₁.a (max H₁.b H₁.c) ≤ H₁.semiperimeter := by
    have := H₁.subA_pos; have := H₁.subB_pos; have := H₁.subC_pos
    rw [subA_def, subB_def, subC_def] at *; omega
  have hle2a : max H₂.a (max H₂.b H₂.c) ≤ H₂.semiperimeter := by
    have := H₂.subA_pos; have := H₂.subB_pos; have := H₂.subC_pos
    rw [subA_def, subB_def, subC_def] at *; omega
  have hmM1 : min H₁.a (min H₁.b H₁.c) + max H₁.a (max H₁.b H₁.c) ≤ H₁.a + H₁.b + H₁.c := by
    have : min H₁.a (min H₁.b H₁.c) ≤ H₁.a := min_le_left _ _
    omega
  have hmM2 : min H₂.a (min H₂.b H₂.c) + max H₂.a (max H₂.b H₂.c) ≤ H₂.a + H₂.b + H₂.c := by
    have : min H₂.a (min H₂.b H₂.c) ≤ H₂.a := min_le_left _ _
    omega
  have hmM1_ge : H₁.semiperimeter ≤ min H₁.a (min H₁.b H₁.c) + max H₁.a (max H₁.b H₁.c) := by
    have := H₁.a_lt_b_add_c; have := H₁.b_lt_a_add_c; have := H₁.c_lt_a_add_b
    omega
  have hmM2_ge : H₂.semiperimeter ≤ min H₂.a (min H₂.b H₂.c) + max H₂.a (max H₂.b H₂.c) := by
    have := H₂.a_lt_b_add_c; have := H₂.b_lt_a_add_c; have := H₂.c_lt_a_add_b
    omega
  have hm1_le_M1 : min H₁.a (min H₁.b H₁.c) ≤ max H₁.a (max H₁.b H₁.c) :=
    min_le_of_left_le (le_max_left _ _)
  have hm2_le_M2 : min H₂.a (min H₂.b H₂.c) ≤ max H₂.a (max H₂.b H₂.c) :=
    min_le_of_left_le (le_max_left _ _)
  generalize hm₁ : min H₁.a (min H₁.b H₁.c) = m₁
  generalize hM₁ : max H₁.a (max H₁.b H₁.c) = M₁
  generalize hm₂ : min H₂.a (min H₂.b H₂.c) = m₂
  generalize hM₂ : max H₂.a (max H₂.b H₂.c) = M₂
  rw [hM₁] at hle1a
  rw [hm₁, hM₁] at hmM1 hmM1_ge hm1_le_M1
  rw [hM₂] at hle2a
  rw [hm₂, hM₂] at hmM2 hmM2_ge hm2_le_M2
  clear hm₁ hM₁ hm₂ hM₂
  constructor
  · intro h
    have e1 : m₁ = m₂ := congrArg Prod.fst h
    have e2 : H₁.a + H₁.b + H₁.c - m₁ - M₁ = H₂.a + H₂.b + H₂.c - m₂ - M₂ :=
      congrArg (fun p : ℕ × ℕ × ℕ ↦ p.2.1) h
    have e3 : M₁ = M₂ := congrArg (fun p : ℕ × ℕ × ℕ ↦ p.2.2) h
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · rintro ⟨e1, e2, e3⟩
    rw [hs1, hs2] at e2
    have hsum1 : (H₁.semiperimeter - M₁) +
        (H₁.semiperimeter - (H₁.semiperimeter - M₁) - (H₁.semiperimeter - m₁)) +
        (H₁.semiperimeter - m₁) = H₁.semiperimeter := by omega
    have hsum2 : (H₂.semiperimeter - M₂) +
        (H₂.semiperimeter - (H₂.semiperimeter - M₂) - (H₂.semiperimeter - m₂)) +
        (H₂.semiperimeter - m₂) = H₂.semiperimeter := by omega
    have hs_eq : H₁.semiperimeter = H₂.semiperimeter := by linarith [e1, e2, e3, hsum1, hsum2]
    have f1 : m₁ = m₂ := by omega
    have f2 : H₁.a + H₁.b + H₁.c - m₁ - M₁ = H₂.a + H₂.b + H₂.c - m₂ - M₂ := by omega
    have f3 : M₁ = M₂ := by omega
    exact Prod.ext f1 (Prod.ext f2 f3)

/-- Congruent Heronian triangles have equal areas. -/
theorem AreCongruent.area_eq {H₁ H₂ : HeronianTriangle} (h : H₁.AreCongruent H₂) :
    H₁.area = H₂.area := by
  have hs := h.semiperimeter_eq
  obtain ⟨hx, hy, hz⟩ := (areCongruent_iff_sortedSubs_eq H₁ H₂).mp h
  have hsq : H₁.area ^ 2 = H₂.area ^ 2 := by
    rw [← H₁.semiperimeter_mul_sortedSubs_eq_area_sq, ← H₂.semiperimeter_mul_sortedSubs_eq_area_sq,
      hs, hx, hy, hz]
  exact Nat.pow_left_injective (by decide : 2 ≠ 0) hsq

/-- Construct a Heronian triangle from sorted semiperimeter differences $0 < x \le y \le z$
and positive integer area $A$ satisfying $(x + y + z) x y z = A^2$. -/
def ofSortedSubs (x y z A : ℕ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hA : 0 < A)
    (hsq : (x + y + z) * x * y * z = A ^ 2) : HeronianTriangle where
  a := y + z
  b := x + z
  c := x + y
  area := A
  a_pos := by omega
  b_pos := by omega
  c_pos := by omega
  area_pos := hA
  a_lt_b_add_c := by omega
  b_lt_a_add_c := by omega
  c_lt_a_add_b := by omega
  heron_eq := by
    have hp : (y + z) + (x + z) + (x + y) = 2 * (x + y + z) := by omega
    have ha : (x + z) + (x + y) - (y + z) = 2 * x := by omega
    have hb : (y + z) + (x + y) - (x + z) = 2 * y := by omega
    have hc : (y + z) + (x + z) - (x + y) = 2 * z := by omega
    rw [hp, ha, hb, hc]
    linarith

theorem sortedSubs_ofSortedSubs {x y z A : ℕ} (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hA : 0 < A) (hsq : (x + y + z) * x * y * z = A ^ 2) :
    let H := ofSortedSubs x y z A hx (by omega) (by omega) hA hsq
    H.sortedSubA = x ∧ H.sortedSubB = y ∧ H.sortedSubC = z := by
  dsimp [ofSortedSubs, sortedSubA, sortedSubB, sortedSubC, subA, subB, subC, semiperimeter,
    perimeter]
  omega

/-! ### Equable and amicable Heronian triangles -/

/-- A Heronian triangle is *equable* (or *superhero*) if its area equals its perimeter. -/
def IsEquable (H : HeronianTriangle) : Prop := H.area = H.perimeter

theorem isEquable_def (H : HeronianTriangle) : H.IsEquable = (H.area = H.perimeter) := rfl

theorem AreCongruent.isEquable_iff {H₁ H₂ : HeronianTriangle} (h : H₁.AreCongruent H₂) :
    H₁.IsEquable ↔ H₂.IsEquable := by
  rw [isEquable_def, isEquable_def, h.area_eq, h.perimeter_eq]

/-- Two Heronian triangles form an *amicable pair* if the area of each equals the perimeter of
the other. -/
def AreAmicable (H₁ H₂ : HeronianTriangle) : Prop :=
  H₁.area = H₂.perimeter ∧ H₂.area = H₁.perimeter

theorem areAmicable_def (H₁ H₂ : HeronianTriangle) :
    H₁.AreAmicable H₂ = (H₁.area = H₂.perimeter ∧ H₂.area = H₁.perimeter) := rfl

theorem AreAmicable.symm {H₁ H₂ : HeronianTriangle} (h : H₁.AreAmicable H₂) :
    H₂.AreAmicable H₁ := ⟨h.2, h.1⟩

/-- The equable Heronian triangle $(5, 12, 13)$ with area and perimeter $30$. -/
def equableTriFiveTwelveThirteen : HeronianTriangle where
  a := 5
  b := 12
  c := 13
  area := 30
  a_pos := by decide
  b_pos := by decide
  c_pos := by decide
  area_pos := by decide
  a_lt_b_add_c := by decide
  b_lt_a_add_c := by decide
  c_lt_a_add_b := by decide
  heron_eq := by decide

/-- The equable Heronian triangle $(6, 8, 10)$ with area and perimeter $24$. -/
def equableTriSixEightTen : HeronianTriangle where
  a := 6
  b := 8
  c := 10
  area := 24
  a_pos := by decide
  b_pos := by decide
  c_pos := by decide
  area_pos := by decide
  a_lt_b_add_c := by decide
  b_lt_a_add_c := by decide
  c_lt_a_add_b := by decide
  heron_eq := by decide

/-- The equable Heronian triangle $(6, 25, 29)$ with area and perimeter $60$. -/
def equableTriSixTwentyFiveTwentyNine : HeronianTriangle where
  a := 6
  b := 25
  c := 29
  area := 60
  a_pos := by decide
  b_pos := by decide
  c_pos := by decide
  area_pos := by decide
  a_lt_b_add_c := by decide
  b_lt_a_add_c := by decide
  c_lt_a_add_b := by decide
  heron_eq := by decide

/-- The equable Heronian triangle $(7, 15, 20)$ with area and perimeter $42$. -/
def equableTriSevenFifteenTwenty : HeronianTriangle where
  a := 7
  b := 15
  c := 20
  area := 42
  a_pos := by decide
  b_pos := by decide
  c_pos := by decide
  area_pos := by decide
  a_lt_b_add_c := by decide
  b_lt_a_add_c := by decide
  c_lt_a_add_b := by decide
  heron_eq := by decide

/-- The equable Heronian triangle $(9, 10, 17)$ with area and perimeter $36$. -/
def equableTriNineTenSeventeen : HeronianTriangle where
  a := 9
  b := 10
  c := 17
  area := 36
  a_pos := by decide
  b_pos := by decide
  c_pos := by decide
  area_pos := by decide
  a_lt_b_add_c := by decide
  b_lt_a_add_c := by decide
  c_lt_a_add_b := by decide
  heron_eq := by decide

theorem isEquable_equableTriFiveTwelveThirteen :
    equableTriFiveTwelveThirteen.IsEquable := rfl

theorem isEquable_equableTriSixEightTen :
    equableTriSixEightTen.IsEquable := rfl

theorem isEquable_equableTriSixTwentyFiveTwentyNine :
    equableTriSixTwentyFiveTwentyNine.IsEquable := rfl

theorem isEquable_equableTriSevenFifteenTwenty :
    equableTriSevenFifteenTwenty.IsEquable := rfl

theorem isEquable_equableTriNineTenSeventeen :
    equableTriNineTenSeventeen.IsEquable := rfl

private theorem equable_sortedSubs_cases {x y z : ℕ}
    (hx : 1 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (heq : x * y * z = 4 * (x + y + z)) :
    (x = 2 ∧ y = 3 ∧ z = 10) ∨
    (x = 2 ∧ y = 4 ∧ z = 6) ∨
    (x = 1 ∧ y = 5 ∧ z = 24) ∨
    (x = 1 ∧ y = 6 ∧ z = 14) ∨
    (x = 1 ∧ y = 8 ∧ z = 9) := by
  have hx_le : x ≤ 3 := by
    by_contra h
    have hx4 : 4 ≤ x := by omega
    have hz1 : 1 ≤ z := by omega
    have hxy16 : 16 ≤ x * y := by nlinarith
    have h1 : 16 * z ≤ x * y * z := by nlinarith
    have h2 : 4 * (x + y + z) ≤ 12 * z := by omega
    have h3 : 16 * z ≤ 12 * z := by linarith
    omega
  interval_cases x
  · have hy_gt : 5 ≤ y := by
      by_contra h
      have hy4 : y ≤ 4 := by omega
      nlinarith
    have hy_le : y ≤ 8 := by
      by_contra h
      have hy9 : 9 ≤ y := by omega
      nlinarith
    interval_cases y
    · right; right; left; exact ⟨rfl, rfl, by omega⟩
    · right; right; right; left; exact ⟨rfl, rfl, by omega⟩
    · exfalso; omega
    · right; right; right; right; exact ⟨rfl, rfl, by omega⟩
  · have hy_gt : 3 ≤ y := by
      by_contra h
      have hy2 : y ≤ 2 := by omega
      nlinarith
    have hy_le : y ≤ 4 := by
      by_contra h
      have hy5 : 5 ≤ y := by omega
      nlinarith
    interval_cases y
    · left; exact ⟨rfl, rfl, by omega⟩
    · right; left; exact ⟨rfl, rfl, by omega⟩
  · exfalso
    have hy_le : y ≤ 4 := by
      by_contra h
      have hy5 : 5 ≤ y := by omega
      nlinarith
    interval_cases y <;> omega

/-- **Dickson's classification of equable Heronian triangles**: a Heronian triangle is equable
($A = p$) if and only if it is congruent to one of $(5, 12, 13)$, $(6, 8, 10)$, $(6, 25, 29)$,
$(7, 15, 20)$, or $(9, 10, 17)$. -/
theorem isEquable_iff_areCongruent (H : HeronianTriangle) :
    H.IsEquable ↔
      H.AreCongruent equableTriFiveTwelveThirteen ∨
      H.AreCongruent equableTriSixEightTen ∨
      H.AreCongruent equableTriSixTwentyFiveTwentyNine ∨
      H.AreCongruent equableTriSevenFifteenTwenty ∨
      H.AreCongruent equableTriNineTenSeventeen := by
  constructor
  · intro heq
    rw [isEquable_def] at heq
    have hsq := H.semiperimeter_mul_sortedSubs_eq_area_sq
    have hs := H.sortedSubA_add_sortedSubB_add_sortedSubC
    have hp := H.two_mul_semiperimeter
    have hs_pos := H.semiperimeter_pos
    have hmul : H.semiperimeter * (H.sortedSubA * H.sortedSubB * H.sortedSubC) =
        H.semiperimeter * (4 * (H.sortedSubA + H.sortedSubB + H.sortedSubC)) := by
      calc
        H.semiperimeter * (H.sortedSubA * H.sortedSubB * H.sortedSubC)
            = H.semiperimeter * H.sortedSubA * H.sortedSubB * H.sortedSubC := by ring
        _ = H.area ^ 2 := hsq
        _ = (2 * H.semiperimeter) ^ 2 := by rw [heq, ← hp]
        _ = H.semiperimeter * (4 * H.semiperimeter) := by ring
        _ = H.semiperimeter * (4 * (H.sortedSubA + H.sortedSubB + H.sortedSubC)) := by rw [hs]
    have heq' : H.sortedSubA * H.sortedSubB * H.sortedSubC =
        4 * (H.sortedSubA + H.sortedSubB + H.sortedSubC) :=
      Nat.eq_of_mul_eq_mul_left hs_pos hmul
    rcases equable_sortedSubs_cases H.sortedSubA_pos H.sortedSubA_le_sortedSubB
      H.sortedSubB_le_sortedSubC heq' with
      ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩
    · left; rw [areCongruent_iff_sortedSubs_eq]; exact ⟨hx, hy, hz⟩
    · right; left; rw [areCongruent_iff_sortedSubs_eq]; exact ⟨hx, hy, hz⟩
    · right; right; left; rw [areCongruent_iff_sortedSubs_eq]; exact ⟨hx, hy, hz⟩
    · right; right; right; left; rw [areCongruent_iff_sortedSubs_eq]; exact ⟨hx, hy, hz⟩
    · right; right; right; right; rw [areCongruent_iff_sortedSubs_eq]; exact ⟨hx, hy, hz⟩
  · rintro (h | h | h | h | h)
    · exact h.isEquable_iff.mpr isEquable_equableTriFiveTwelveThirteen
    · exact h.isEquable_iff.mpr isEquable_equableTriSixEightTen
    · exact h.isEquable_iff.mpr isEquable_equableTriSixTwentyFiveTwentyNine
    · exact h.isEquable_iff.mpr isEquable_equableTriSevenFifteenTwenty
    · exact h.isEquable_iff.mpr isEquable_equableTriNineTenSeventeen

end HeronianTriangle

end EuclideanGeometry
