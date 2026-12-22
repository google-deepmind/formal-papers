module

public import PaperLib.Geometry.Polygon.Pick
public import PaperLib.Geometry.Toric.NewtonPolygon
public import PaperLib.Geometry.Toric.NormalFan

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Strictly Positively Convex Polygon Structure and Pick's Canonical-Degree Identity

For a finite set $S \subset \mathbb{Z}^2$ whose Newton polygon $P = \mathrm{conv}(i_2(S))$ has
nonempty interior and lattice point set $L = P \cap \mathbb{Z}^2$, this module constructs the
counterclockwise strictly positively convex lattice polygon `poly` of $P$, extracts its primitive
edge directions $w_i$, primitive inward edge normals $n_i$, lattice edge lengths $\ell_i$, and
support minima $h_i = \min_{m \in L} \langle m, n_i \rangle$, and proves Pick's canonical-degree
identity $\sum_i (-h_i - 1)\ell_i = 2 |P^\circ \cap \mathbb{Z}^2| - 2$.

## Main definitions and results

- `PaperLib.AlgebraicGeometry.PlanarLatticePolygon`: bundled CCW lattice polygon geometry for
  `newtonPolygonHull S`.
- `PaperLib.AlgebraicGeometry.exists_planarLatticePolygon`: existence of `PlanarLatticePolygon`
  standard Lean axioms whenever `(interior (newtonPolygonHull S)).Nonempty`.

## References

- G. Pick, *Geometrisches zur Zahlenlehre*, Sitzungsber. Lotos **19** (1899), 311–319.
- D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*, GSM **124**, AMS, 2011, Section 10.5.
- A. G. Khovanskii, Funct. Anal. Appl. **11** (1977), 289–296 (DOI: `10.1007/bf01077143`).
-/

public section
noncomputable section

open Set EuclideanGeometry Polygon TauCeti TauCeti.Toric _root_.AlgebraicGeometry
open scoped Real

namespace PaperLib.AlgebraicGeometry

/-! ### 1. Euclidean Equivalence and Helper Lemmas -/

private def toEuc : (Fin 2 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm

private lemma toEuc_intCastVec (m : Fin 2 → ℤ) :
    toEuc (intCastVec m) = intToEuclidean 2 m := by
  ext i; simp [toEuc, intCastVec_apply, intToEuclidean_apply]

private lemma toEuc_apply (x : Fin 2 → ℝ) (i : Fin 2) : (toEuc x) i = x i := rfl

private lemma toEuc_symm_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (toEuc.symm x) i = x i := rfl

private lemma areaForm_toEuc (u v : Fin 2 → ℝ) :
    stdPlaneOrientation.areaForm (toEuc u) (toEuc v) = u 0 * v 1 - u 1 * v 0 := by
  simp [stdPlaneOrientation_areaForm_apply, toEuc_apply]

private def vecToComplex (v : Fin 2 → ℝ) : ℂ := ⟨v 0, v 1⟩

private lemma vecToComplex_ne_zero {v : Fin 2 → ℝ} (hv : v ≠ 0) : vecToComplex v ≠ 0 := by
  intro h; apply hv; ext i; fin_cases i
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

private lemma vecToComplex_re (v : Fin 2 → ℝ) : (vecToComplex v).re = v 0 := rfl

private lemma vecToComplex_im (v : Fin 2 → ℝ) : (vecToComplex v).im = v 1 := rfl

private lemma det_eq_norm_mul_sin_sub (u v : Fin 2 → ℝ) (hu : u ≠ 0) (hv : v ≠ 0) :
    u 0 * v 1 - u 1 * v 0 =
      ‖vecToComplex u‖ * ‖vecToComplex v‖ *
        Real.sin (Complex.arg (vecToComplex v) - Complex.arg (vecToComplex u)) := by
  have hu' : vecToComplex u ≠ 0 := vecToComplex_ne_zero hu
  have hv' : vecToComplex v ≠ 0 := vecToComplex_ne_zero hv
  have hnu : ‖vecToComplex u‖ ≠ 0 := norm_ne_zero_iff.2 hu'
  have hnv : ‖vecToComplex v‖ ≠ 0 := norm_ne_zero_iff.2 hv'
  rw [Real.sin_sub, Complex.sin_arg, Complex.cos_arg hu', Complex.sin_arg, Complex.cos_arg hv']
  simp only [vecToComplex_re, vecToComplex_im]
  field_simp [hnu, hnv]

private lemma dot_cos_sin_eq_norm_mul_cos_sub (u : Fin 2 → ℝ) (hu : u ≠ 0) (α : ℝ) :
    u 0 * Real.cos α + u 1 * Real.sin α =
      ‖vecToComplex u‖ * Real.cos (Complex.arg (vecToComplex u) - α) := by
  have hu' : vecToComplex u ≠ 0 := vecToComplex_ne_zero hu
  have hnu : ‖vecToComplex u‖ ≠ 0 := norm_ne_zero_iff.2 hu'
  rw [Real.cos_sub, Complex.cos_arg hu', Complex.sin_arg]
  simp only [vecToComplex_re, vecToComplex_im]
  field_simp [hnu]

private lemma interior_not_mem_extremePoints {P : Set (Fin 2 → ℝ)} {x : Fin 2 → ℝ}
    (hx : x ∈ interior P) : x ∉ P.extremePoints ℝ := by
  intro hext
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
  let δ : Fin 2 → ℝ := ![ε / 2, 0]
  have hmem_plus : x + δ ∈ P := hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, pi_norm_lt_iff hε]
    intro i; fin_cases i <;> [simp [δ, abs_of_pos hε, half_lt_self hε]; simp [δ, hε]])
  have hmem_minus : x - δ ∈ P := hball (by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, pi_norm_lt_iff hε]
    intro i; fin_cases i <;> [simp [δ, abs_of_pos hε, half_lt_self hε]; simp [δ, hε]])
  have hopen : x ∈ openSegment ℝ (x - δ) (x + δ) := by
    refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hEq : x - δ = x :=
    (mem_extremePoints_iff_left.1 hext).2 (x - δ) hmem_minus (x + δ) hmem_plus hopen
  have h0 := congrFun hEq 0
  simp only [Pi.sub_apply, δ, Matrix.cons_val_zero] at h0
  linarith

private lemma extreme_point_not_pos_combo {P : Set (Fin 2 → ℝ)} (hP : Convex ℝ P)
    {x₀ p q r : Fin 2 → ℝ} (hx₀ : x₀ ∈ P) (hp : p ∈ P) (hq : q ∈ P) (_hr : r ∈ P)
    (hrext : r ∈ P.extremePoints ℝ) (hrp : r ≠ p)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b ≤ 1)
    (hcomb : r - x₀ = a • (p - x₀) + b • (q - x₀)) : False := by
  have hreq : r = (1 - a - b) • x₀ + a • p + b • q := by
    ext i; have hi := congrFun hcomb i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith
  have h1ab : 0 ≤ 1 - a - b := by linarith
  have h1a : 0 < 1 - a := by linarith
  let y : Fin 2 → ℝ := ((1 - a - b) / (1 - a)) • x₀ + (b / (1 - a)) • q
  have hyP : y ∈ P := hP hx₀ hq (div_nonneg h1ab h1a.le) (div_nonneg hb.le h1a.le)
    (by field_simp [h1a.ne']; ring)
  have hropen : r ∈ openSegment ℝ p y := by
    refine ⟨a, 1 - a, ha, h1a, by ring, ?_⟩
    ext i; have hi := congrFun hreq i
    simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    field_simp [h1a.ne'] at hi ⊢; linarith
  exact hrp ((mem_extremePoints_iff_left.1 hrext).2 p hp y hyP hropen).symm

private lemma det_pos_of_pos_angle_lt_pi {u v : Fin 2 → ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hpos : 0 < Complex.arg (vecToComplex v) - Complex.arg (vecToComplex u))
    (hlt : Complex.arg (vecToComplex v) - Complex.arg (vecToComplex u) < π) :
    0 < u 0 * v 1 - u 1 * v 0 := by
  rw [det_eq_norm_mul_sin_sub u v hu hv]
  exact mul_pos (mul_pos (norm_pos_iff.2 (vecToComplex_ne_zero hu))
    (norm_pos_iff.2 (vecToComplex_ne_zero hv))) (Real.sin_pos_of_pos_of_lt_pi hpos hlt)

private lemma det_pos_of_wrap_angle_lt_pi {u v : Fin 2 → ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hpos : 0 < Complex.arg (vecToComplex v) + 2 * π - Complex.arg (vecToComplex u))
    (hlt : Complex.arg (vecToComplex v) + 2 * π - Complex.arg (vecToComplex u) < π) :
    0 < u 0 * v 1 - u 1 * v 0 := by
  rw [det_eq_norm_mul_sin_sub u v hu hv]
  have hsin : Real.sin (Complex.arg (vecToComplex v) - Complex.arg (vecToComplex u)) =
      Real.sin (Complex.arg (vecToComplex v) + 2 * π - Complex.arg (vecToComplex u)) := by
    rw [show Complex.arg (vecToComplex v) + 2 * π - Complex.arg (vecToComplex u) =
      (Complex.arg (vecToComplex v) - Complex.arg (vecToComplex u)) + 2 * π by ring,
      Real.sin_add_two_pi]
  rw [hsin]
  exact mul_pos (mul_pos (norm_pos_iff.2 (vecToComplex_ne_zero hu))
    (norm_pos_iff.2 (vecToComplex_ne_zero hv))) (Real.sin_pos_of_pos_of_lt_pi hpos hlt)

private lemma vec_combo_of_three_rays {u v w : Fin 2 → ℝ}
    (huv : 0 < u 0 * v 1 - u 1 * v 0) (hvw : 0 < v 0 * w 1 - v 1 * w 0)
    (huw : 0 < u 0 * w 1 - u 1 * w 0) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ v = a • u + b • w ∧
      (v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0) =
        (a + b - 1) * (u 0 * w 1 - u 1 * w 0) := by
  let D := u 0 * w 1 - u 1 * w 0
  let a := (v 0 * w 1 - v 1 * w 0) / D
  let b := (u 0 * v 1 - u 1 * v 0) / D
  have hD : D ≠ 0 := huw.ne'
  refine ⟨a, b, div_pos hvw huw, div_pos huv huw, ?_, ?_⟩
  · ext i; fin_cases i
    · change v 0 = a * u 0 + b * w 0
      dsimp only [a, b]; field_simp [hD]; dsimp only [D]; ring
    · change v 1 = a * u 1 + b * w 1
      dsimp only [a, b]; field_simp [hD]; dsimp only [D]; ring
  · dsimp only [a, b]; field_simp [hD]; dsimp only [D]; ring

private lemma cos_nonpos_of_pi_div_two_le_le_three_pi_div_two {t : ℝ}
    (h1 : π / 2 ≤ t) (h2 : t ≤ 3 * π / 2) : Real.cos t ≤ 0 := by
  rw [show t = (t - π) + π by ring, Real.cos_add_pi]
  have hcos : 0 ≤ Real.cos (t - π) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  linarith

private lemma int_gcd_div_isPrimitive {v : Fin 2 → ℤ} (hv : v ≠ 0) :
    let g : ℕ := Int.gcd (v 0) (v 1)
    0 < g ∧ IsPrimitive (fun k ↦ v k / (g : ℤ)) ∧
      v = (g : ℤ) • (fun k ↦ v k / (g : ℤ)) := by
  set g : ℕ := Int.gcd (v 0) (v 1)
  have hg_ne : g ≠ 0 := by
    intro h0; apply hv; have h := Int.gcd_eq_zero_iff.1 h0
    ext i; fin_cases i <;> [exact h.1; exact h.2]
  have hg_pos : 0 < g := Nat.pos_of_ne_zero hg_ne
  have h0 : (g : ℤ) * (v 0 / (g : ℤ)) = v 0 := Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)
  have h1 : (g : ℤ) * (v 1 / (g : ℤ)) = v 1 := Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)
  have hprim : IsPrimitive (fun k ↦ v k / (g : ℤ)) := by
    rw [isPrimitive_iff_gcd_eq_one]
    set d : ℕ := Int.gcd (v 0 / (g : ℤ)) (v 1 / (g : ℤ))
    have hdvd : g * d ∣ g := Int.dvd_gcd
      (by rw [Nat.cast_mul, ← h0]; exact mul_dvd_mul_left (g : ℤ) (Int.gcd_dvd_left _ _))
      (by rw [Nat.cast_mul, ← h1]; exact mul_dvd_mul_left (g : ℤ) (Int.gcd_dvd_right _ _))
    obtain ⟨k, hk⟩ := hdvd
    exact Nat.dvd_one.1 ⟨k, Nat.eq_of_mul_eq_mul_left hg_pos (by linarith)⟩
  refine ⟨hg_pos, hprim, ?_⟩
  ext k; fin_cases k
  · simp [h0]
  · simp [h1]

/-! ### 2. Bundled Lattice Polygon Geometry Data -/

/-- Complete counterclockwise lattice polygon geometry associated with a full-dimensional Newton
polygon `P = newtonPolygonHull S` and its lattice point set `L = P ∩ ℤ²`. -/
structure PlanarLatticePolygon (S L : Finset (Fin 2 → ℤ)) where
  /-- Number of extreme vertices (and edges) of the polygon (`3 ≤ r`). -/
  r : ℕ
  /-- At least three vertices. -/
  hr : 3 ≤ r
  /-- Vertices of the polygon in strict counterclockwise order. -/
  z : Fin r → Fin 2 → ℤ
  /-- The corresponding Euclidean polygon `i ↦ intToEuclidean 2 (z i)`. -/
  poly : Polygon (EuclideanSpace ℝ (Fin 2)) r
  /-- Vertex identification `poly i = intToEuclidean 2 (z i)`. -/
  hpoly : ∀ i : Fin r, poly i = intToEuclidean 2 (z i)
  /-- Strict positive convexity in the standard oriented Euclidean plane. -/
  hconvex : poly.IsStrictlyPosConvex stdPlaneOrientation
  /-- Hull identification with `newtonPolygonHull S`. -/
  hhull : poly.hull ℝ = (EuclideanSpace.equiv (Fin 2) ℝ).symm '' newtonPolygonHull S
  /-- Every vertex is an extreme point of `newtonPolygonHull S`. -/
  hz_ext : ∀ i : Fin r, intCastVec (z i) ∈ (newtonPolygonHull S).extremePoints ℝ
  /-- Every vertex belongs to `L`. -/
  hz_mem : ∀ i : Fin r, z i ∈ L
  /-- Lattice edge lengths `ℓ i = latticeSegmentDist (z i) (z (finRotate r i)) > 0`. -/
  ℓ : Fin r → ℕ
  /-- Edge length formula. -/
  hℓ_def : ∀ i : Fin r, ℓ i = latticeSegmentDist (z i) (z (finRotate r i))
  /-- Strict positivity of every edge length. -/
  hℓ_pos : ∀ i : Fin r, 0 < ℓ i
  /-- Primitive counterclockwise edge direction vectors `w i`. -/
  w : Fin r → Fin 2 → ℤ
  /-- Primitivity of every edge direction. -/
  hw_prim : ∀ i : Fin r, IsPrimitive (w i)
  /-- Edge vector factorization `z (finRotate r i) - z i = ℓ i • w i`. -/
  hzw : ∀ i : Fin r, z (finRotate r i) - z i = (ℓ i : ℤ) • w i
  /-- Primitive inward edge normal vectors `n i = planarPerp (w i)`. -/
  n : Fin r → Fin 2 → ℤ
  /-- Inward normal formula `n i = planarPerp (w i)`. -/
  hn_def : ∀ i : Fin r, n i = planarPerp (w i)
  /-- Primitivity of every inward edge normal. -/
  hn_prim : ∀ i : Fin r, IsPrimitive (n i)
  /-- Support minimum `hmin i = planarDot (z i) (n i)` along edge `i`. -/
  hmin : Fin r → ℤ
  /-- Support minimum definition. -/
  hmin_def : ∀ i : Fin r, hmin i = planarDot (z i) (n i)
  /-- Exact half-plane description of `newtonPolygonHull S`. -/
  h_mem_hull : ∀ x : Fin 2 → ℝ, x ∈ newtonPolygonHull S ↔
    ∀ i : Fin r, (hmin i : ℝ) ≤ x 0 * (n i 0 : ℝ) + x 1 * (n i 1 : ℝ)
  /-- Exact strict half-plane description of `interior (newtonPolygonHull S)`. -/
  h_mem_int : ∀ x : Fin 2 → ℝ, x ∈ interior (newtonPolygonHull S) ↔
    ∀ i : Fin r, (hmin i : ℝ) < x 0 * (n i 0 : ℝ) + x 1 * (n i 1 : ℝ)
  /-- Support minimum bound for lattice points `m ∈ L`. -/
  h_le_dot : ∀ i : Fin r, ∀ m ∈ L, hmin i ≤ planarDot m (n i)
  /-- Exact characterization of lattice points achieving the edge minimum. -/
  h_eq_dot : ∀ i : Fin r, ∀ m ∈ L,
    (planarDot m (n i) = hmin i ↔ ∃ k : ℕ, k ≤ ℓ i ∧ m = z i + (k : ℤ) • w i)
  /-- Every lattice point along edge `i` belongs to `L`. -/
  h_seg_mem : ∀ i : Fin r, ∀ k : ℕ, k ≤ ℓ i → z i + (k : ℤ) • w i ∈ L
  /-- Positive determinant of consecutive inward edge normals. -/
  h_det_pos : ∀ i : Fin r, 0 < finTwoDet (n ((finRotate r).symm i)) (n i)
  /-- Uniqueness of the vertex `z i` as the simultaneous minimizer of the two incident normals. -/
  h_vertex_unique : ∀ i : Fin r, ∀ m ∈ L,
    planarDot m (n ((finRotate r).symm i)) = hmin ((finRotate r).symm i) →
    planarDot m (n i) = hmin i → m = z i
  /-- Any nonzero integer direction whose minimum on `L` is attained at two distinct points is a
  positive integer multiple of a unique inward edge normal `n i`. -/
  h_unique_min_edge : ∀ v : Fin 2 → ℤ, v ≠ 0 →
    (∃ m₁ ∈ L, ∃ m₂ ∈ L, m₁ ≠ m₂ ∧
      (∀ m ∈ L, planarDot m₁ v ≤ planarDot m v) ∧
      (∀ m ∈ L, planarDot m₂ v ≤ planarDot m v)) →
    ∃! i : Fin r, ∃ k : ℕ, 0 < k ∧ v = (k : ℤ) • n i
  /-- Pick's canonical-degree identity `∑ i, (-hmin i - 1) * ℓ i = 2 * I - 2`. -/
  h_pick : ∑ i : Fin r, (-hmin i - 1) * (ℓ i : ℤ) =
    2 * ({m : Fin 2 → ℤ | intCastVec m ∈ interior (newtonPolygonHull S)}.ncard : ℤ) - 2

/-! ### 3. Construction of `PlanarLatticePolygon` -/

private lemma strict_interior_dot_gt {P : Set (Fin 2 → ℝ)} {v : Fin 2 → ℤ} {c : ℝ} {x : Fin 2 → ℝ}
    (hv : v ≠ 0) (hx : x ∈ interior P)
    (hle : ∀ y ∈ P, c ≤ y 0 * (v 0 : ℝ) + y 1 * (v 1 : ℝ)) :
    c < x 0 * (v 0 : ℝ) + x 1 * (v 1 : ℝ) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
  have hvnz : (v 0 : ℝ) ≠ 0 ∨ (v 1 : ℝ) ≠ 0 := by
    by_contra! h; apply hv; ext k; fin_cases k
    · exact Int.cast_eq_zero.1 h.1
    · exact Int.cast_eq_zero.1 h.2
  rcases hvnz with hv0 | hv1
  · let sgn : ℝ := if (0 : ℝ) < (v 0 : ℝ) then -1 else 1
    have hsgn_mul : sgn * (v 0 : ℝ) < 0 := by
      dsimp only [sgn]; split_ifs with h
      · linarith
      · exact lt_of_le_of_ne (not_lt.1 h) hv0 |> fun h' ↦ by linarith
    have hstep : x + ![sgn * (ε / 2), 0] ∈ P := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, pi_norm_lt_iff hε]
      intro k; fin_cases k
      · change |sgn * (ε / 2)| < ε
        dsimp [sgn]; split_ifs <;> simp [abs_of_pos (half_pos hε), half_lt_self hε]
      · simp [hε])
    have hle' := hle _ hstep
    simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero] at hle'
    nlinarith [half_pos hε]
  · let sgn : ℝ := if (0 : ℝ) < (v 1 : ℝ) then -1 else 1
    have hsgn_mul : sgn * (v 1 : ℝ) < 0 := by
      dsimp only [sgn]; split_ifs with h
      · linarith
      · exact lt_of_le_of_ne (not_lt.1 h) hv1 |> fun h' ↦ by linarith
    have hstep : x + ![0, sgn * (ε / 2)] ∈ P := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, pi_norm_lt_iff hε]
      intro k; fin_cases k
      · simp [hε]
      · change |sgn * (ε / 2)| < ε
        dsimp [sgn]; split_ifs <;> simp [abs_of_pos (half_pos hε), half_lt_self hε])
    have hle' := hle _ hstep
    simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero] at hle'
    nlinarith [half_pos hε]

private lemma unique_min_edge_of_polygon {S L : Finset (Fin 2 → ℤ)} {r : ℕ}
    {z w n : Fin r → Fin 2 → ℤ} {ℓ : Fin r → ℕ} {hmin : Fin r → ℤ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) r} {x₀ : Fin 2 → ℝ} {E : Finset (Fin 2 → ℤ)}
    (hL : ∀ m : Fin 2 → ℤ, m ∈ L ↔ intCastVec m ∈ newtonPolygonHull S)
    (hx₀_int : x₀ ∈ interior (newtonPolygonHull S))
    (hP_conv : Convex ℝ (newtonPolygonHull S))
    (hP_eq_convE : convexHull ℝ ((intCastVec (d := 2)) '' (E : Set (Fin 2 → ℤ))) =
      newtonPolygonHull S)
    (hE_L : ∀ m ∈ E, m ∈ L)
    (hpoly_eq : ∀ i : Fin r, poly i = intToEuclidean 2 (z i))
    (hconvex : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hz_L : ∀ i : Fin r, z i ∈ L)
    (hℓ_pos : ∀ i : Fin r, 0 < ℓ i)
    (hn_def : ∀ i : Fin r, n i = planarPerp (w i))
    (hn_prim : ∀ i : Fin r, IsPrimitive (n i))
    (hmin_def : ∀ i : Fin r, hmin i = planarDot (z i) (n i))
    (harea_eq : ∀ (i : Fin r) (x : Fin 2 → ℝ),
      stdPlaneOrientation.areaForm (poly.edgeVec i) (toEuc x -ᵥ poly i) =
        (ℓ i : ℝ) * ((x 0 * (n i 0 : ℝ) + x 1 * (n i 1 : ℝ)) - (hmin i : ℝ)))
    (h_mem_hull : ∀ x : Fin 2 → ℝ, x ∈ newtonPolygonHull S ↔
      ∀ i : Fin r, (hmin i : ℝ) ≤ x 0 * (n i 0 : ℝ) + x 1 * (n i 1 : ℝ))
    (h_mem_int : ∀ x : Fin 2 → ℝ, x ∈ interior (newtonPolygonHull S) ↔
      ∀ i : Fin r, (hmin i : ℝ) < x 0 * (n i 0 : ℝ) + x 1 * (n i 1 : ℝ))
    (h_le_dot : ∀ i : Fin r, ∀ m ∈ L, hmin i ≤ planarDot m (n i))
    (h_eq_dot : ∀ i : Fin r, ∀ m ∈ L,
      (planarDot m (n i) = hmin i ↔ ∃ k : ℕ, k ≤ ℓ i ∧ m = z i + (k : ℤ) • w i))
    (h_det_pos : ∀ i : Fin r, 0 < finTwoDet (n ((finRotate r).symm i)) (n i)) :
    ∀ v : Fin 2 → ℤ, v ≠ 0 →
      (∃ m₁ ∈ L, ∃ m₂ ∈ L, m₁ ≠ m₂ ∧
        (∀ m ∈ L, planarDot m₁ v ≤ planarDot m v) ∧
        (∀ m ∈ L, planarDot m₂ v ≤ planarDot m v)) →
      ∃! i : Fin r, ∃ k : ℕ, 0 < k ∧ v = (k : ℤ) • n i := by
  intro v hv ⟨m₁, hm₁, m₂, hm₂, hne12, hmin1, hmin2⟩
  have hle_P : ∀ x ∈ newtonPolygonHull S,
      (planarDot m₁ v : ℝ) ≤ x 0 * (v 0 : ℝ) + x 1 * (v 1 : ℝ) := by
    intro x hx; rw [← hP_eq_convE] at hx
    have hsub : convexHull ℝ ((intCastVec (d := 2)) '' (E : Set (Fin 2 → ℤ))) ⊆
        {y : Fin 2 → ℝ | (planarDot m₁ v : ℝ) ≤ y 0 * (v 0 : ℝ) + y 1 * (v 1 : ℝ)} := by
      refine convexHull_min ?_ ?_
      · rintro _ ⟨m, hm, rfl⟩
        have hR : (planarDot m₁ v : ℝ) ≤ (planarDot m v : ℝ) := by
          exact_mod_cast hmin1 m (hE_L m hm)
        simpa [planarDot_def, intCastVec_apply] using hR
      · intro y₁ hy₁ y₂ hy₂ a b ha hb hab
        simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hy₁ hy₂ ⊢
        have h1 : (planarDot m₁ v : ℝ) = (a + b) * (planarDot m₁ v : ℝ) := by rw [hab, one_mul]
        nlinarith
    exact hsub hx
  have hlt_x₀ : (planarDot m₁ v : ℝ) < x₀ 0 * (v 0 : ℝ) + x₀ 1 * (v 1 : ℝ) :=
    strict_interior_dot_gt hv hx₀_int hle_P
  let y : Fin 2 → ℝ := (1 / 2 : ℝ) • intCastVec m₁ + (1 / 2 : ℝ) • intCastVec m₂
  have hy_P : y ∈ newtonPolygonHull S :=
    hP_conv ((hL m₁).1 hm₁) ((hL m₂).1 hm₂) (by norm_num) (by norm_num) (by norm_num)
  have hdot_eq : planarDot m₁ v = planarDot m₂ v := le_antisymm (hmin1 m₂ hm₂) (hmin2 m₁ hm₁)
  have hy_not_int : y ∉ interior (newtonPolygonHull S) := by
    intro hyi
    have hlt_y := strict_interior_dot_gt hv hyi hle_P
    have hy_val : y 0 * (v 0 : ℝ) + y 1 * (v 1 : ℝ) = (planarDot m₁ v : ℝ) := by
      have h12 : (planarDot m₁ v : ℝ) = (planarDot m₂ v : ℝ) := by exact_mod_cast hdot_eq
      simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, intCastVec_apply,
        planarDot_def, Int.cast_add, Int.cast_mul] at h12 ⊢
      linarith
    linarith
  have hy_exists : ∃ i : Fin r, y 0 * (n i 0 : ℝ) + y 1 * (n i 1 : ℝ) = (hmin i : ℝ) := by
    by_contra hall; push Not at hall
    apply hy_not_int; rw [h_mem_int]; intro i
    exact lt_of_le_of_ne ((h_mem_hull y).1 hy_P i) (Ne.symm (hall i))
  obtain ⟨i, hi_y⟩ := hy_exists
  have havg : (planarDot m₁ (n i) : ℝ) + (planarDot m₂ (n i) : ℝ) = 2 * (hmin i : ℝ) := by
    simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, intCastVec_apply] at hi_y
    simp only [planarDot_def, Int.cast_add, Int.cast_mul]; linarith
  have h1R : (hmin i : ℝ) ≤ (planarDot m₁ (n i) : ℝ) := by exact_mod_cast h_le_dot i m₁ hm₁
  have h2R : (hmin i : ℝ) ≤ (planarDot m₂ (n i) : ℝ) := by exact_mod_cast h_le_dot i m₂ hm₂
  have hm1_ni : planarDot m₁ (n i) = hmin i := by
    exact_mod_cast (by linarith : (planarDot m₁ (n i) : ℝ) = (hmin i : ℝ))
  have hm2_ni : planarDot m₂ (n i) = hmin i := by
    exact_mod_cast (by linarith : (planarDot m₂ (n i) : ℝ) = (hmin i : ℝ))
  obtain ⟨k₁, _, rfl⟩ := (h_eq_dot i m₁ hm₁).1 hm1_ni
  obtain ⟨k₂, _, rfl⟩ := (h_eq_dot i m₂ hm₂).1 hm2_ni
  have hk12 : (k₁ : ℤ) ≠ (k₂ : ℤ) := fun heq ↦ hne12 (by rw [heq])
  have hwv : planarDot (w i) v = 0 := by
    have hsub : planarDot ((z i + (k₁ : ℤ) • w i) - (z i + (k₂ : ℤ) • w i)) v = 0 := by
      rw [planarDot_sub_left, hdot_eq, sub_self]
    have hsimp : (z i + (k₁ : ℤ) • w i) - (z i + (k₂ : ℤ) • w i) =
        ((k₁ : ℤ) - (k₂ : ℤ)) • w i := by
      ext c; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsimp, planarDot_smul_left] at hsub
    exact (mul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 hk12)
  have hdet_nv : finTwoDet (n i) v = 0 := by
    rw [hn_def i]; simp only [finTwoDet_apply, planarPerp_zero_coord, planarPerp_one_coord]
    simp only [planarDot_def] at hwv; linarith
  have hgcd : Int.gcd (n i 0) (n i 1) = 1 := (isPrimitive_iff_gcd_eq_one (n i)).1 (hn_prim i)
  let a := Int.gcdA (n i 0) (n i 1); let b := Int.gcdB (n i 0) (n i 1)
  have hab : n i 0 * a + n i 1 * b = 1 := by
    have := Int.gcd_eq_gcd_ab (n i 0) (n i 1); rw [hgcd, Nat.cast_one] at this; exact this.symm
  let c : ℤ := v 0 * a + v 1 * b
  have hvc : v = c • n i := by
    simp only [finTwoDet_apply] at hdet_nv
    ext t; fin_cases t
    · change v 0 = c * n i 0; dsimp only [c]; linear_combination -v 0 * hab - b * hdet_nv
    · change v 1 = c * n i 1; dsimp only [c]; linear_combination -v 1 * hab + a * hdet_nv
  have hc_pos : 0 < c := by
    have hx₀_gt : (hmin i : ℝ) < x₀ 0 * (n i 0 : ℝ) + x₀ 1 * (n i 1 : ℝ) :=
      (h_mem_int x₀).1 hx₀_int i
    have hv_eq : x₀ 0 * (v 0 : ℝ) + x₀ 1 * (v 1 : ℝ) -
        (planarDot (z i + (k₁ : ℤ) • w i) v : ℝ) =
        (c : ℝ) * (x₀ 0 * (n i 0 : ℝ) + x₀ 1 * (n i 1 : ℝ) - (hmin i : ℝ)) := by
      rw [hvc, planarDot_smul_right, hm1_ni]
      simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul]; ring
    have hcR : (0 : ℝ) < (c : ℝ) := by nlinarith
    exact_mod_cast hcR
  refine ⟨i, ⟨c.toNat, by omega, by rw [hvc, Int.toNat_of_nonneg hc_pos.le]⟩, ?_⟩
  rintro j ⟨k, hk, hvk⟩
  by_contra hji
  have hni_eq : n j = n i := by
    have h1 : (k : ℤ) • n j = c • n i := hvk.symm.trans hvc
    have hkc : (k : ℤ) = c := by
      have hgcd_l : Int.gcd (((k : ℤ) • n j) 0) (((k : ℤ) • n j) 1) = k := by
        have hg := (isPrimitive_iff_gcd_eq_one (n j)).1 (hn_prim j)
        simp only [Pi.smul_apply, smul_eq_mul, Int.gcd, Int.natAbs_mul, Int.natAbs_natCast,
          Nat.gcd_mul_left]
        rw [show (n j 0).natAbs.gcd (n j 1).natAbs = 1 from hg, mul_one]
      have hgcd_r : Int.gcd ((c • n i) 0) ((c • n i) 1) = c.toNat := by
        have hg := (isPrimitive_iff_gcd_eq_one (n i)).1 (hn_prim i)
        have hcn : c.natAbs = c.toNat := by omega
        simp only [Pi.smul_apply, smul_eq_mul, Int.gcd, Int.natAbs_mul, hcn, Nat.gcd_mul_left]
        rw [show (n i 0).natAbs.gcd (n i 1).natAbs = 1 from hg, mul_one]
      rw [h1] at hgcd_l; omega
    rw [hkc] at h1
    ext t; have ht := congrFun h1 t; simp only [Pi.smul_apply, smul_eq_mul] at ht
    exact mul_left_cancel₀ hc_pos.ne' ht
  have hne_rot : j ≠ finRotate r i := by
    intro heq; subst heq
    have hdet := h_det_pos (finRotate r i)
    rw [(finRotate r).symm_apply_apply, hni_eq] at hdet
    simp at hdet
  have hopen := hconvex.vertex_mem_openEdgeHalfPlane i j hji hne_rot
  rw [mem_openEdgeHalfPlane_iff, hpoly_eq j, ← toEuc_intCastVec,
    harea_eq i (intCastVec (z j))] at hopen
  have hℓi : (0 : ℝ) < (ℓ i : ℝ) := Nat.cast_pos.2 (hℓ_pos i)
  have hgtR : (hmin i : ℝ) < (planarDot (z j) (n i) : ℝ) := by
    have h1 : (hmin i : ℝ) < intCastVec (z j) 0 * (n i 0 : ℝ) +
        intCastVec (z j) 1 * (n i 1 : ℝ) := by nlinarith
    simpa [planarDot_def, intCastVec_apply] using h1
  have hgt : hmin i < planarDot (z j) (n i) := by exact_mod_cast hgtR
  have hle := h_le_dot j (z i) (hz_L i)
  rw [hmin_def j, hni_eq, ← hmin_def i] at hle
  omega

private lemma pick_canonical_of_polygon {S L : Finset (Fin 2 → ℤ)} {r : ℕ}
    {z w n : Fin r → Fin 2 → ℤ} {ℓ : Fin r → ℕ} {hmin : Fin r → ℤ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) r}
    (hr3 : 3 ≤ r)
    (hL : ∀ m : Fin 2 → ℤ, m ∈ L ↔ intCastVec m ∈ newtonPolygonHull S)
    (hpoly_eq : ∀ i : Fin r, poly i = intToEuclidean 2 (z i))
    (hconvex : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hhull : poly.hull ℝ = toEuc '' newtonPolygonHull S)
    (hz_L : ∀ i : Fin r, z i ∈ L)
    (hℓ_pos : ∀ i : Fin r, 0 < ℓ i)
    (hw_prim : ∀ i : Fin r, IsPrimitive (w i))
    (hzw : ∀ i : Fin r, z (finRotate r i) - z i = (ℓ i : ℤ) • w i)
    (hn_def : ∀ i : Fin r, n i = planarPerp (w i))
    (hmin_def : ∀ i : Fin r, hmin i = planarDot (z i) (n i))
    (harea_eq : ∀ (i : Fin r) (x : Fin 2 → ℝ),
      stdPlaneOrientation.areaForm (poly.edgeVec i) (toEuc x -ᵥ poly i) =
        (ℓ i : ℝ) * ((x 0 * (n i 0 : ℝ) + x 1 * (n i 1 : ℝ)) - (hmin i : ℝ)))
    (h_mem_int : ∀ x : Fin 2 → ℝ, x ∈ interior (newtonPolygonHull S) ↔
      ∀ i : Fin r, (hmin i : ℝ) < x 0 * (n i 0 : ℝ) + x 1 * (n i 1 : ℝ))
    (h_le_dot : ∀ i : Fin r, ∀ m ∈ L, hmin i ≤ planarDot m (n i))
    (h_eq_dot : ∀ i : Fin r, ∀ m ∈ L,
      (planarDot m (n i) = hmin i ↔ ∃ k : ℕ, k ≤ ℓ i ∧ m = z i + (k : ℤ) • w i))
    (h_seg_mem : ∀ i : Fin r, ∀ k : ℕ, k ≤ ℓ i → z i + (k : ℤ) • w i ∈ L) :
    ∑ i : Fin r, (-hmin i - 1) * (ℓ i : ℤ) =
      2 * ({m : Fin 2 → ℤ | intCastVec m ∈ interior (newtonPolygonHull S)}.ncard : ℤ) - 2 := by
  have hshoelace : ∑ i : Fin r, intDet2 (z i) (z (finRotate r i)) =
      ∑ i : Fin r, (-hmin i) * (ℓ i : ℤ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrot_eq : z (finRotate r i) = z i + (ℓ i : ℤ) • w i := by
      ext c; have := congrFun (hzw i) c
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢; linarith
    rw [hrot_eq, hmin_def i, hn_def i]
    simp only [intDet2_def, planarDot_def, planarPerp_zero_coord, planarPerp_one_coord,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hB_eq : (latticePoints (frontier (poly.hull ℝ))).ncard = ∑ i : Fin r, ℓ i := by
    rw [hconvex.frontier_hull_eq_boundary]
    let edgeHalfOpen (i : Fin r) : Finset (Fin 2 → ℤ) :=
      (Finset.range (ℓ i)).image fun k : ℕ ↦ z i + (k : ℤ) • w i
    have hedge_card (i : Fin r) : (edgeHalfOpen i).card = ℓ i := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_range (ℓ i)
      · intro k₁ k₂ heq
        have hw_ne : w i ≠ 0 := fun h0 ↦ by
          have := (isPrimitive_iff_gcd_eq_one (w i)).1 (hw_prim i)
          simp [h0] at this
        have hsub : ((k₁ : ℤ) - (k₂ : ℤ)) • w i = 0 := by
          ext c; have hc := congrFun heq c
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc ⊢; linarith
        have hnz : w i 0 ≠ 0 ∨ w i 1 ≠ 0 := by
          by_contra! h; apply hw_ne; ext c; fin_cases c <;> [exact h.1; exact h.2]
        rcases hnz with hw0 | hw1
        · have := congrFun hsub 0; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
          have := (mul_eq_zero.1 this).resolve_right hw0; omega
        · have := congrFun hsub 1; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
          have := (mul_eq_zero.1 this).resolve_right hw1; omega
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin r)) edgeHalfOpen := by
      intro i _ j _ hij
      change Disjoint (edgeHalfOpen i) (edgeHalfOpen j)
      rw [Finset.disjoint_left]; intro m hmi hmj
      obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.1 hmi
      obtain ⟨k₂, hk₂, heq⟩ := Finset.mem_image.1 hmj
      rw [Finset.mem_range] at hk₁ hk₂
      have hmL : z i + (k₁ : ℤ) • w i ∈ L := h_seg_mem i k₁ hk₁.le
      have hdot_i : planarDot (z i + (k₁ : ℤ) • w i) (n i) = hmin i :=
        (h_eq_dot i _ hmL).2 ⟨k₁, hk₁.le, rfl⟩
      have hdot_j : planarDot (z i + (k₁ : ℤ) • w i) (n j) = hmin j :=
        (h_eq_dot j _ hmL).2 ⟨k₂, hk₂.le, heq.symm⟩
      have hvertex_mem (a : Fin r) (k : ℕ) (hk : k < ℓ a) (b : Fin r) (hab : a ≠ b)
          (hdot_b : planarDot (z a + (k : ℤ) • w a) (n b) = hmin b) :
          k = 0 ∧ b = (finRotate r).symm a := by
        have ha_le := h_le_dot b (z a) (hz_L a)
        have ha'_le := h_le_dot b (z (finRotate r a)) (hz_L (finRotate r a))
        have hcombo : (ℓ a : ℤ) * planarDot (z a + (k : ℤ) • w a) (n b) =
            ((ℓ a : ℤ) - (k : ℤ)) * planarDot (z a) (n b) +
            (k : ℤ) * planarDot (z (finRotate r a)) (n b) := by
          have hzw_a : z (finRotate r a) = z a + (ℓ a : ℤ) • w a := by
            ext c; have := congrFun (hzw a) c
            simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢; linarith
          rw [hzw_a]; simp only [planarDot_add_left, planarDot_smul_left]; ring
        rw [hdot_b] at hcombo
        have hza_eq : planarDot (z a) (n b) = hmin b := by nlinarith
        have ha_eq_or : a = b ∨ a = finRotate r b := by
          by_contra hneither; push Not at hneither
          have hopen := hconvex.vertex_mem_openEdgeHalfPlane b a hneither.1 hneither.2
          rw [mem_openEdgeHalfPlane_iff, hpoly_eq a, ← toEuc_intCastVec,
            harea_eq b (intCastVec (z a))] at hopen
          have hℓb : (0 : ℝ) < (ℓ b : ℝ) := Nat.cast_pos.2 (hℓ_pos b)
          have hR : (hmin b : ℝ) < (planarDot (z a) (n b) : ℝ) := by
            have h1 : (hmin b : ℝ) < intCastVec (z a) 0 * (n b 0 : ℝ) +
                intCastVec (z a) 1 * (n b 1 : ℝ) := by nlinarith
            simpa [planarDot_def, intCastVec_apply] using h1
          have : hmin b < planarDot (z a) (n b) := by exact_mod_cast hR
          omega
        have hb_eq : b = (finRotate r).symm a := by
          rcases ha_eq_or with rfl | rfl
          · exact absurd rfl hab
          · exact ((finRotate r).symm_apply_apply b).symm
        refine ⟨?_, hb_eq⟩
        by_contra hk0
        have hk_pos : (0 : ℤ) < (k : ℤ) := by omega
        have hza'_eq : planarDot (z (finRotate r a)) (n b) = hmin b := by nlinarith
        have hne1 : finRotate r a ≠ b := by
          intro heq
          have hrot2 : finRotate r (finRotate r b) = b := by
            have hba : finRotate r b = a := by rw [hb_eq, (finRotate r).apply_symm_apply]
            rw [hba, heq]
          have : NeZero r := ⟨by omega⟩
          exact TauCeti.add_one_add_one_ne_self hr3 b (by simpa [finRotate_apply] using hrot2)
        have hne2 : finRotate r a ≠ finRotate r b := by
          rw [hb_eq, (finRotate r).apply_symm_apply]
          have : NeZero r := ⟨by omega⟩
          simpa [finRotate_apply] using TauCeti.add_one_ne_self (by omega) a
        have hopen := hconvex.vertex_mem_openEdgeHalfPlane b (finRotate r a) hne1 hne2
        rw [mem_openEdgeHalfPlane_iff, hpoly_eq (finRotate r a), ← toEuc_intCastVec,
          harea_eq b (intCastVec (z (finRotate r a)))] at hopen
        have hℓb : (0 : ℝ) < (ℓ b : ℝ) := Nat.cast_pos.2 (hℓ_pos b)
        have hR : (hmin b : ℝ) < (planarDot (z (finRotate r a)) (n b) : ℝ) := by
          have h1 : (hmin b : ℝ) < intCastVec (z (finRotate r a)) 0 * (n b 0 : ℝ) +
              intCastVec (z (finRotate r a)) 1 * (n b 1 : ℝ) := by nlinarith
          simpa [planarDot_def, intCastVec_apply] using h1
        have : hmin b < planarDot (z (finRotate r a)) (n b) := by exact_mod_cast hR
        omega
      have h1 := hvertex_mem i k₁ hk₁ j hij hdot_j
      have h2 := hvertex_mem j k₂ hk₂ i hij.symm (heq ▸ hdot_i)
      have hrot2 : finRotate r (finRotate r j) = j := by
        have hji : finRotate r j = i := by rw [h1.2, (finRotate r).apply_symm_apply]
        have hij' : finRotate r i = j := by rw [h2.2, (finRotate r).apply_symm_apply]
        rw [hji, hij']
      have : NeZero r := ⟨by omega⟩
      exact TauCeti.add_one_add_one_ne_self hr3 j (by simpa [finRotate_apply] using hrot2)
    have hunion : latticePoints (poly.boundary ℝ) =
        ((Finset.univ.biUnion edgeHalfOpen : Finset (Fin 2 → ℤ)) : Set (Fin 2 → ℤ)) := by
      ext m; simp only [mem_latticePoints, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ,
        true_and, edgeHalfOpen, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hm
        rw [← hconvex.frontier_hull_eq_boundary] at hm
        have hm_hull : toEuc (intCastVec m) ∈ poly.hull ℝ := by
          rw [toEuc_intCastVec]; exact poly.isCompact_hull.isClosed.frontier_subset hm
        have hmL : m ∈ L := by
          rw [hL]; rw [hhull] at hm_hull
          obtain ⟨x, hx, hxe⟩ := hm_hull; exact toEuc.injective hxe ▸ hx
        have hm_not_int : intCastVec m ∉ interior (newtonPolygonHull S) := by
          intro hint; apply hm.2
          have himg_int : toEuc '' interior (newtonPolygonHull S) =
              interior (toEuc '' newtonPolygonHull S) := toEuc.toHomeomorph.image_interior _
          rw [hhull, ← himg_int]
          exact ⟨intCastVec m, hint, toEuc_intCastVec m⟩
        have hex : ∃ i : Fin r, planarDot m (n i) = hmin i := by
          by_contra hall; push Not at hall
          apply hm_not_int; rw [h_mem_int]; intro i
          have hlt : hmin i < planarDot m (n i) :=
            lt_of_le_of_ne (h_le_dot i m hmL) (Ne.symm (hall i))
          have hltR : (hmin i : ℝ) < (planarDot m (n i) : ℝ) := by exact_mod_cast hlt
          simpa [planarDot_def, intCastVec_apply] using hltR
        obtain ⟨i, hi⟩ := hex
        obtain ⟨k, hk, rfl⟩ := (h_eq_dot i m hmL).1 hi
        rcases hk.lt_or_eq with hlt | rfl
        · exact ⟨i, k, hlt, rfl⟩
        · refine ⟨finRotate r i, 0, hℓ_pos _, ?_⟩
          simp only [Nat.cast_zero, zero_smul, add_zero]
          ext c; have := congrFun (hzw i) c
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢; linarith
      · rintro ⟨i, k, hk, rfl⟩
        rw [← hconvex.frontier_hull_eq_boundary]
        refine ⟨subset_closure ?_, ?_⟩
        · rw [hhull]; exact ⟨intCastVec _, (hL _).1 (h_seg_mem i k hk.le), toEuc_intCastVec _⟩
        · rw [hconvex.interior_hull_eq_iInter_openEdgeHalfPlane, mem_iInter]; intro hall
          have hopen := hall i
          rw [mem_openEdgeHalfPlane_iff, ← toEuc_intCastVec, harea_eq i] at hopen
          have hdot : planarDot (z i + (k : ℤ) • w i) (n i) = hmin i :=
            (h_eq_dot i _ (h_seg_mem i k hk.le)).2 ⟨k, hk.le, rfl⟩
          have h0 : intCastVec (z i + (k : ℤ) • w i) 0 * (n i 0 : ℝ) +
              intCastVec (z i + (k : ℤ) • w i) 1 * (n i 1 : ℝ) - (hmin i : ℝ) = 0 := by
            have hR : (planarDot (z i + (k : ℤ) • w i) (n i) : ℝ) = (hmin i : ℝ) := by
              exact_mod_cast hdot
            simpa [planarDot_def, intCastVec_apply] using sub_eq_zero.2 hR
          rw [h0, mul_zero] at hopen; exact lt_irrefl 0 hopen
    rw [hunion, Set.ncard_coe_finset, Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun i _ ↦ hedge_card i
  have hpick := hconvex.pick_theorem_int hpoly_eq
  have hclosed : IsClosed (poly.hull ℝ) := poly.isCompact_hull.isClosed
  have hsplit : poly.hull ℝ = interior (poly.hull ℝ) ∪ frontier (poly.hull ℝ) := by
    rw [hclosed.frontier_eq, union_sdiff_cancel interior_subset]
  have hdisj_ib : Disjoint (latticePoints (interior (poly.hull ℝ)))
      (latticePoints (frontier (poly.hull ℝ))) :=
    Set.disjoint_iff.2 fun _ ⟨hi, hf⟩ ↦ (mem_latticePoints.1 hf).2 (mem_latticePoints.1 hi)
  have hfin := finite_latticePoints_of_isBounded poly.isBounded_hull
  have hN_split : (latticePoints (poly.hull ℝ)).ncard =
      (latticePoints (interior (poly.hull ℝ))).ncard +
      (latticePoints (frontier (poly.hull ℝ))).ncard := by
    conv_lhs => rw [hsplit]
    rw [latticePoints_union, Set.ncard_union_eq hdisj_ib
      (hfin.subset (latticePoints_subset_latticePoints interior_subset))
      (hfin.subset (latticePoints_subset_latticePoints hclosed.frontier_subset))]
  have hI_eq : latticePoints (interior (poly.hull ℝ)) =
      {m : Fin 2 → ℤ | intCastVec m ∈ interior (newtonPolygonHull S)} := by
    have himg_int : toEuc '' interior (newtonPolygonHull S) =
        interior (toEuc '' newtonPolygonHull S) := toEuc.toHomeomorph.image_interior _
    ext m; simp only [mem_latticePoints, Set.mem_ofPred_eq, hhull, ← himg_int, ← toEuc_intCastVec]
    exact ⟨fun ⟨x, hx, hxe⟩ ↦ toEuc.injective hxe ▸ hx, fun hm ↦ ⟨intCastVec m, hm, rfl⟩⟩
  rw [hshoelace, hN_split, hI_eq, hB_eq, Nat.cast_add, Nat.cast_sum] at hpick
  have hsum_expand : ∑ i : Fin r, (-hmin i - 1) * (ℓ i : ℤ) =
      (∑ i : Fin r, (-hmin i) * (ℓ i : ℤ)) - ∑ i : Fin r, (ℓ i : ℤ) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Every planar lattice polygon with nonempty interior admits a strictly positively convex CCW
lattice polygon structure satisfying Pick's canonical-degree identity. -/
theorem exists_planarLatticePolygon
    (S : Finset (Fin 2 → ℤ)) (hInt : (interior (newtonPolygonHull S)).Nonempty)
    (L : Finset (Fin 2 → ℤ)) (hL : ∀ m : Fin 2 → ℤ, m ∈ L ↔ intCastVec m ∈ newtonPolygonHull S) :
    Nonempty (PlanarLatticePolygon S L) := by
  classical
  obtain ⟨x₀, hx₀_int⟩ := hInt
  have hx₀_P : x₀ ∈ newtonPolygonHull S := interior_subset hx₀_int
  have hP_conv : Convex ℝ (newtonPolygonHull S) := convex_newtonPolygonHull S
  have hS_fin : ((intCastVec (d := 2)) '' (S : Set (Fin 2 → ℤ))).Finite :=
    S.finite_toSet.image _
  have hP_cpt : IsCompact (newtonPolygonHull S) := by
    rw [newtonPolygonHull_def]; exact hS_fin.isCompact_convexHull ℝ
  have hext_sub : (newtonPolygonHull S).extremePoints ℝ ⊆
      (intCastVec (d := 2)) '' (S : Set (Fin 2 → ℤ)) :=
    newtonPolygonHull_def S ▸ extremePoints_convexHull_subset
  let E : Finset (Fin 2 → ℤ) :=
    S.filter fun m ↦ intCastVec m ∈ (newtonPolygonHull S).extremePoints ℝ
  have hE_img : (intCastVec (d := 2)) '' (E : Set (Fin 2 → ℤ)) =
      (newtonPolygonHull S).extremePoints ℝ := by
    ext x; simp only [Set.mem_image, Finset.mem_coe, E, Finset.mem_filter]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨m, ⟨_, hm⟩, rfl⟩; exact hm
    · obtain ⟨m, hmS, rfl⟩ := hext_sub hx; exact ⟨m, ⟨hmS, hx⟩, rfl⟩
  have hP_eq_convE : convexHull ℝ ((intCastVec (d := 2)) '' (E : Set (Fin 2 → ℤ))) =
      newtonPolygonHull S := by
    rw [hE_img, ← ((hS_fin.subset hext_sub).isCompact_convexHull ℝ).isClosed.closure_eq]
    exact closure_convexHull_extremePoints hP_cpt hP_conv
  -- Offset vectors from `x₀` and their complex arguments.
  have hne_x₀ : ∀ m ∈ E, intCastVec m - x₀ ≠ 0 := fun m hm h0 ↦
    interior_not_mem_extremePoints hx₀_int (by
      have heq : intCastVec m = x₀ := sub_eq_zero.1 h0
      exact heq ▸ (Finset.mem_filter.1 hm).2)
  let argOf (m : Fin 2 → ℤ) : ℝ := Complex.arg (vecToComplex (intCastVec m - x₀))
  have harg_inj : Set.InjOn argOf (E : Set (Fin 2 → ℤ)) := by
    intro m₁ hm₁ m₂ hm₂ harg
    have h1ne : vecToComplex (intCastVec m₁ - x₀) ≠ 0 := vecToComplex_ne_zero (hne_x₀ m₁ hm₁)
    have h2ne : vecToComplex (intCastVec m₂ - x₀) ≠ 0 := vecToComplex_ne_zero (hne_x₀ m₂ hm₂)
    have hscale := (Complex.arg_eq_arg_iff h1ne h2ne).1 harg
    set t : ℝ := ‖vecToComplex (intCastVec m₂ - x₀)‖ / ‖vecToComplex (intCastVec m₁ - x₀)‖
    have ht_pos : 0 < t := div_pos (norm_pos_iff.2 h2ne) (norm_pos_iff.2 h1ne)
    have hvec : intCastVec m₂ - x₀ = t • (intCastVec m₁ - x₀) := by
      ext i; fin_cases i
      · have hre := congrArg Complex.re hscale
        simpa [vecToComplex, t, Complex.mul_re] using hre.symm
      · have him := congrArg Complex.im hscale
        simpa [vecToComplex, t, Complex.mul_im] using him.symm
    have hm1_ext : intCastVec m₁ ∈ (newtonPolygonHull S).extremePoints ℝ :=
      (Finset.mem_filter.1 hm₁).2
    have hm2_ext : intCastVec m₂ ∈ (newtonPolygonHull S).extremePoints ℝ :=
      (Finset.mem_filter.1 hm₂).2
    rcases lt_trichotomy t 1 with hlt | heq | hgt
    · exfalso
      have hopen : intCastVec m₂ ∈ openSegment ℝ x₀ (intCastVec m₁) := by
        refine ⟨1 - t, t, by linarith, ht_pos, by ring, ?_⟩
        ext i; have hi := congrFun hvec i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith
      have hx_eq := (mem_extremePoints_iff_left.1 hm2_ext).2 x₀ hx₀_P (intCastVec m₁)
        (extremePoints_subset hm1_ext) hopen
      exact hne_x₀ m₂ hm₂ (sub_eq_zero.2 hx_eq.symm)
    · have hveq : intCastVec m₁ = intCastVec m₂ := by
        rw [heq, one_smul] at hvec; ext i; have := congrFun hvec i
        simp only [Pi.sub_apply] at this; linarith
      exact (isIntegralLattice_intCast 2).injective hveq
    · exfalso
      have hopen : intCastVec m₁ ∈ openSegment ℝ x₀ (intCastVec m₂) := by
        refine ⟨1 - t⁻¹, t⁻¹, sub_pos.2 (inv_lt_one_of_one_lt₀ hgt), inv_pos.2 ht_pos, by ring, ?_⟩
        ext i; have hi := congrFun hvec i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
        field_simp [ht_pos.ne'] at hi ⊢; linarith
      have hx_eq := (mem_extremePoints_iff_left.1 hm1_ext).2 x₀ hx₀_P (intCastVec m₂)
        (extremePoints_subset hm2_ext) hopen
      exact hne_x₀ m₁ hm₁ (sub_eq_zero.2 hx_eq.symm)
  -- Order `E` by strictly increasing `argOf`.
  let A : Finset ℝ := E.image argOf
  have hA_card : A.card = E.card := Finset.card_image_of_injOn harg_inj
  set r : ℕ := E.card
  let eA : Fin r ≃o A := A.orderIsoOfFin hA_card
  have hex_z (i : Fin r) : ∃ m ∈ E, argOf m = (eA i).val := Finset.mem_image.1 (eA i).property
  choose z hz_E hz_arg using hex_z
  have hz_ext (i : Fin r) : intCastVec (z i) ∈ (newtonPolygonHull S).extremePoints ℝ :=
    (Finset.mem_filter.1 (hz_E i)).2
  have hz_P (i : Fin r) : intCastVec (z i) ∈ newtonPolygonHull S :=
    extremePoints_subset (hz_ext i)
  have hz_L (i : Fin r) : z i ∈ L := (hL _).2 (hz_P i)
  have hθ_strict : StrictMono (fun i : Fin r ↦ argOf (z i)) := fun i j hij ↦ by
    dsimp only; rw [hz_arg i, hz_arg j]; exact eA.strictMono hij
  have hz_inj : Function.Injective z := fun i j hij ↦
    hθ_strict.injective (by rw [hij])
  have hz_surj : ∀ m ∈ E, ∃ i : Fin r, z i = m := fun m hm ↦ by
    let i := eA.symm ⟨argOf m, Finset.mem_image_of_mem argOf hm⟩
    refine ⟨i, harg_inj (hz_E i) hm ?_⟩
    rw [hz_arg i]; simp [i]
  have hr3 : 3 ≤ r := by
    by_contra hrlt; push Not at hrlt
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    have hsub_line : ∃ p v : Fin 2 → ℝ, v ≠ 0 ∧ ∀ m ∈ E,
        (intCastVec m 0 - p 0) * v 0 + (intCastVec m 1 - p 1) * v 1 = 0 := by
      rcases hr_cases with hr0 | hr1 | hr2
      · refine ⟨0, ![1, 0], fun h ↦ by simpa using congrFun h 0, fun m hm ↦ ?_⟩
        obtain ⟨i, _⟩ := hz_surj m hm; exact absurd i.isLt (by omega)
      · let m₀ := z ⟨0, by omega⟩
        refine ⟨intCastVec m₀, ![1, 0], fun h ↦ by simpa using congrFun h 0, fun m hm ↦ ?_⟩
        obtain ⟨i, rfl⟩ := hz_surj m hm
        have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
        rw [hi]; simp [m₀]
      · let m₀ := z ⟨0, by omega⟩; let m₁ := z ⟨1, by omega⟩
        let d := intCastVec m₁ - intCastVec m₀
        have hd : d ≠ 0 := fun h ↦ by
          have : m₁ = m₀ := (isIntegralLattice_intCast 2).injective (sub_eq_zero.1 h)
          exact absurd (hz_inj this) (by simp [Fin.ext_iff])
        let v : Fin 2 → ℝ := ![-d 1, d 0]
        have hv : v ≠ 0 := fun h ↦ hd (by
          ext k; fin_cases k
          · exact congrFun h 1
          · have h0 := congrFun h 0
            simp only [v, Matrix.cons_val_zero, Pi.zero_apply] at h0
            exact neg_eq_zero.1 h0)
        refine ⟨intCastVec m₀, v, hv, fun m hm ↦ ?_⟩
        obtain ⟨i, rfl⟩ := hz_surj m hm
        have hi : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
          rcases (show i.val = 0 ∨ i.val = 1 by omega) with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext h)
        rcases hi with rfl | rfl
        · simp [m₀]
        · simp only [m₁, v, d, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    obtain ⟨p, v, hv, hline⟩ := hsub_line
    let H : Set (Fin 2 → ℝ) := {x | (x 0 - p 0) * v 0 + (x 1 - p 1) * v 1 = 0}
    have hP_sub : newtonPolygonHull S ⊆ H := by
      rw [← hP_eq_convE]; refine convexHull_min ?_ ?_
      · rintro _ ⟨m, hm, rfl⟩; exact hline m hm
      · intro y₁ hy₁ y₂ hy₂ a b _ _ hab
        simp only [H, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hy₁ hy₂ ⊢
        linear_combination a * hy₁ + b * hy₂ + (p 0 * v 0 + p 1 * v 1) * hab
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      (mem_interior_iff_mem_nhds.1 (interior_mono hP_sub hx₀_int))
    have hx0H : (x₀ 0 - p 0) * v 0 + (x₀ 1 - p 1) * v 1 = 0 := hball (Metric.mem_ball_self hε)
    have hvnz : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra! h; apply hv; ext k; fin_cases k <;> [exact h.1; exact h.2]
    rcases hvnz with hv0 | hv1
    · have hpt : x₀ + ![ε / 2, 0] ∈ Metric.ball x₀ ε := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, pi_norm_lt_iff hε]
        intro k; fin_cases k
        · change ‖ε / 2‖ < ε
          rw [Real.norm_eq_abs, abs_of_pos (half_pos hε)]; exact half_lt_self hε
        · change ‖(0 : ℝ)‖ < ε; simpa using hε
      have hmem := hball hpt
      simp only [H, Set.mem_ofPred_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        add_zero] at hmem
      have : (ε / 2) * v 0 = 0 := by linarith
      exact mul_ne_zero (half_pos hε).ne' hv0 this
    · have hpt : x₀ + ![0, ε / 2] ∈ Metric.ball x₀ ε := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, pi_norm_lt_iff hε]
        intro k; fin_cases k
        · change ‖(0 : ℝ)‖ < ε; simpa using hε
        · change ‖ε / 2‖ < ε
          rw [Real.norm_eq_abs, abs_of_pos (half_pos hε)]; exact half_lt_self hε
      have hmem := hball hpt
      simp only [H, Set.mem_ofPred_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        add_zero] at hmem
      have : (ε / 2) * v 1 = 0 := by linarith
      exact mul_ne_zero (half_pos hε).ne' hv1 this
  -- Consecutive cyclic angle gap is strictly less than `π`.
  let vVec (i : Fin r) : Fin 2 → ℝ := intCastVec (z i) - x₀
  have hv_ne (i : Fin r) : vVec i ≠ 0 := hne_x₀ (z i) (hz_E i)
  let θ (i : Fin r) : ℝ := argOf (z i)
  have hθ_range (i : Fin r) : -π < θ i ∧ θ i ≤ π :=
    ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  let gap (i : Fin r) : ℝ :=
    if i.val + 1 < r then θ (finRotate r i) - θ i else θ (finRotate r i) + 2 * π - θ i
  have hgap_pos (i : Fin r) : 0 < gap i := by
    dsimp only [gap]; split_ifs with h
    · have hrot : finRotate r i = ⟨i.val + 1, h⟩ :=
        Fin.ext (Fin.coe_finRotate_of_add_one_lt h)
      rw [hrot]; exact sub_pos.2 (hθ_strict (Fin.mk_lt_mk.2 (by omega)))
    · have h1 := (hθ_range (finRotate r i)).1; have h2 := (hθ_range i).2; linarith
  have hgap_lt_pi (i : Fin r) : gap i < π := by
    by_contra hge; push Not at hge
    let α : ℝ := θ i + gap i / 2
    have hcos_le : ∀ k : Fin r, Real.cos (θ k - α) ≤ 0 := by
      intro k
      dsimp only [α, gap]
      split_ifs with hi
      · have hrot : finRotate r i = ⟨i.val + 1, hi⟩ :=
          Fin.ext (Fin.coe_finRotate_of_add_one_lt hi)
        have hgap_eq : gap i = θ (finRotate r i) - θ i := by simp [gap, hi]
        by_cases hle : k.val ≤ i.val
        · have hθk : θ k ≤ θ i := by
            rcases hle.lt_or_eq with hlt | heq
            · exact (hθ_strict hlt).le
            · rw [Fin.ext heq]
          have hlo : θ k - (θ i + (θ (finRotate r i) - θ i) / 2) + 2 * π ≥ π / 2 := by
            have := (hθ_range k).1; have := (hθ_range (finRotate r i)).2; linarith
          have hhi : θ k - (θ i + (θ (finRotate r i) - θ i) / 2) + 2 * π ≤ 3 * π / 2 := by
            linarith
          rw [← Real.cos_add_two_pi]
          exact cos_nonpos_of_pi_div_two_le_le_three_pi_div_two hlo hhi
        · have hge_rot : (finRotate r i).val ≤ k.val := by rw [hrot]; dsimp; omega
          have hθk : θ (finRotate r i) ≤ θ k := by
            rcases hge_rot.lt_or_eq with hlt | heq
            · exact (hθ_strict hlt).le
            · rw [Fin.ext heq.symm]
          have hlo : π / 2 ≤ θ k - (θ i + (θ (finRotate r i) - θ i) / 2) := by linarith
          have hhi : θ k - (θ i + (θ (finRotate r i) - θ i) / 2) ≤ 3 * π / 2 := by
            have := (hθ_range k).2; have := (hθ_range i).1; linarith
          exact cos_nonpos_of_pi_div_two_le_le_three_pi_div_two hlo hhi
      · have hi_last : i.val = r - 1 := by omega
        have hrot0 : finRotate r i = ⟨0, by omega⟩ := by
          ext; rw [Fin.coe_finRotate_eq_ite]; simp [hi_last]; omega
        have hθ_ge0 : θ (finRotate r i) ≤ θ k := by
          rw [hrot0]
          rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
          · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
            rw [hk_eq]
          · exact (hθ_strict (Fin.mk_lt_mk.2 hkpos)).le
        have hθ_lei : θ k ≤ θ i := by
          rcases (show k.val ≤ i.val by omega).lt_or_eq with hlt | heq
          · exact (hθ_strict hlt).le
          · rw [Fin.ext heq]
        have hgap_eq : gap i = θ (finRotate r i) + 2 * π - θ i := by simp [gap, hi]
        have hlo : π / 2 ≤ θ k - (θ i + (θ (finRotate r i) + 2 * π - θ i) / 2) + 2 * π := by
          linarith
        have hhi : θ k - (θ i + (θ (finRotate r i) + 2 * π - θ i) / 2) + 2 * π ≤ 3 * π / 2 := by
          linarith
        rw [← Real.cos_add_two_pi]
        exact cos_nonpos_of_pi_div_two_le_le_three_pi_div_two hlo hhi
    let dir : Fin 2 → ℝ := ![Real.cos α, Real.sin α]
    let H : Set (Fin 2 → ℝ) := {x | (x 0 - x₀ 0) * dir 0 + (x 1 - x₀ 1) * dir 1 ≤ 0}
    have hP_sub : newtonPolygonHull S ⊆ H := by
      rw [← hP_eq_convE]; refine convexHull_min ?_ ?_
      · rintro _ ⟨m, hm, rfl⟩
        obtain ⟨k, rfl⟩ := hz_surj m hm
        change (vVec k 0) * Real.cos α + (vVec k 1) * Real.sin α ≤ 0
        rw [dot_cos_sin_eq_norm_mul_cos_sub (vVec k) (hv_ne k) α]
        exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) (hcos_le k)
      · intro y₁ hy₁ y₂ hy₂ a b ha hb hab
        simp only [H, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hy₁ hy₂ ⊢
        have : ((a * y₁ 0 + b * y₂ 0) - x₀ 0) * dir 0 + ((a * y₁ 1 + b * y₂ 1) - x₀ 1) * dir 1 =
            a * ((y₁ 0 - x₀ 0) * dir 0 + (y₁ 1 - x₀ 1) * dir 1) +
            b * ((y₂ 0 - x₀ 0) * dir 0 + (y₂ 1 - x₀ 1) * dir 1) := by
          linear_combination (x₀ 0 * dir 0 + x₀ 1 * dir 1) * hab
        rw [this]; exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hy₁)
          (mul_nonpos_of_nonneg_of_nonpos hb hy₂)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      (mem_interior_iff_mem_nhds.1 (interior_mono hP_sub hx₀_int))
    have hdir_le : ‖dir‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro k; fin_cases k
      · simpa [dir] using Real.abs_cos_le_one α
      · simpa [dir] using Real.abs_sin_le_one α
    have hstep_mem : x₀ + (ε / 2) • dir ∈ H := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hε)]
      nlinarith)
    simp only [H, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      add_sub_cancel_left, dir, Matrix.cons_val_zero, Matrix.cons_val_one] at hstep_mem
    have hsq : Real.cos α * Real.cos α + Real.sin α * Real.sin α = 1 := by
      simpa [sq] using Real.cos_sq_add_sin_sq α
    have hpos : 0 < ε / 2 * Real.cos α * Real.cos α + ε / 2 * Real.sin α * Real.sin α := by
      calc _ = (ε / 2) * (Real.cos α * Real.cos α + Real.sin α * Real.sin α) := by ring
        _ = ε / 2 := by rw [hsq, mul_one]
        _ > 0 := half_pos hε
    linarith
  -- Construct `poly` and verify strict positive convexity!
  let poly : Polygon (EuclideanSpace ℝ (Fin 2)) r := ⟨fun i ↦ intToEuclidean 2 (z i)⟩
  have hpoly_eq (i : Fin r) : poly i = intToEuclidean 2 (z i) := rfl
  have hdet_consec (i : Fin r) : 0 < vVec i 0 * vVec (finRotate r i) 1 -
      vVec i 1 * vVec (finRotate r i) 0 := by
    have hgp := hgap_pos i; have hgl := hgap_lt_pi i
    dsimp only [gap] at hgp hgl
    split_ifs at hgp hgl with h
    · exact det_pos_of_pos_angle_lt_pi (hv_ne i) (hv_ne _) hgp hgl
    · exact det_pos_of_wrap_angle_lt_pi (hv_ne i) (hv_ne _) hgp hgl
  -- Cyclic angle `β(i, k) ∈ (0, 2π)` from `vVec i` to `vVec k`.
  have hconvex : poly.IsStrictlyPosConvex stdPlaneOrientation := by
    refine ⟨hr3, fun i k hki hkr ↦ ?_⟩
    rw [mem_openEdgeHalfPlane_iff, edgeVec_def, vsub_eq_sub, vsub_eq_sub]
    have h_area : stdPlaneOrientation.areaForm (poly (finRotate r i) - poly i) (poly k - poly i) =
        (vVec (finRotate r i) 0 - vVec i 0) * (vVec k 1 - vVec i 1) -
        (vVec (finRotate r i) 1 - vVec i 1) * (vVec k 0 - vVec i 0) := by
      have h1 : poly (finRotate r i) - poly i = toEuc (vVec (finRotate r i) - vVec i) := by
        ext t; simp [poly, toEuc, intToEuclidean_apply, vVec, intCastVec_apply]
      have h2 : poly k - poly i = toEuc (vVec k - vVec i) := by
        ext t; simp [poly, toEuc, intToEuclidean_apply, vVec, intCastVec_apply]
      rw [h1, h2, areaForm_toEuc]; rfl
    rw [h_area]
    set j := finRotate r i
    -- Define the cyclic angle `β ∈ (0, 2π)` from `vVec i` to `vVec k`.
    let β : ℝ := if θ i < θ k then θ k - θ i else θ k + 2 * π - θ i
    have hβ_gt_gap : gap i < β := by
      dsimp only [gap, β]
      split_ifs with h1 h2 h3
      · have hrot : j = ⟨i.val + 1, h1⟩ := Fin.ext (Fin.coe_finRotate_of_add_one_lt h1)
        have hki' : i.val < k.val := by
          by_contra hle; push Not at hle
          rcases hle.lt_or_eq with hlt | heq
          · exact absurd (hθ_strict hlt) (not_lt.2 h2.le)
          · exact hki (Fin.ext heq)
        have hjk : j < k := by
          rw [hrot, Fin.lt_def]; dsimp
          have : k.val ≠ i.val + 1 := fun heq ↦ hkr (Fin.ext (by rw [hrot]; exact heq))
          omega
        linarith [hθ_strict hjk]
      · have := (hθ_range k).1; have := (hθ_range j).2; linarith
      · exfalso
        have hi_last : i.val = r - 1 := by omega
        have hki' : k.val < i.val := by
          have : k.val ≠ i.val := fun heq ↦ hki (Fin.ext heq); omega
        exact absurd (hθ_strict hki') (not_lt.2 h3.le)
      · have hi_last : i.val = r - 1 := by omega
        have hrot0 : j = ⟨0, by omega⟩ := by
          ext; rw [Fin.coe_finRotate_eq_ite]; simp [hi_last]; omega
        have hjk : j < k := by
          rw [hrot0, Fin.lt_def]; dsimp
          have : k.val ≠ 0 := fun heq ↦ hkr (Fin.ext (by rw [hrot0]; exact heq))
          omega
        linarith [hθ_strict hjk]
    have hβ_lt_2pi : β < 2 * π := by
      dsimp only [β]; split_ifs with h
      · have := (hθ_range k).2; have := (hθ_range i).1; linarith
      · have hne : θ k ≠ θ i := fun heq ↦ hki (hθ_strict.injective heq)
        have hlt : θ k < θ i := lt_of_le_of_ne (not_lt.1 h) hne
        linarith
    have hβ_pos : 0 < β := (hgap_pos i).trans hβ_gt_gap
    have hdet_ij : 0 < vVec i 0 * vVec j 1 - vVec i 1 * vVec j 0 := hdet_consec i
    have hsin_ik : vVec i 0 * vVec k 1 - vVec i 1 * vVec k 0 =
        ‖vecToComplex (vVec i)‖ * ‖vecToComplex (vVec k)‖ * Real.sin β := by
      rw [det_eq_norm_mul_sin_sub (vVec i) (vVec k) (hv_ne i) (hv_ne k)]
      congr 1; dsimp only [β]; split_ifs with h
      · rfl
      · rw [show θ k + 2 * π - θ i = (θ k - θ i) + 2 * π by ring, Real.sin_add_two_pi]
    have hsin_jk : vVec j 0 * vVec k 1 - vVec j 1 * vVec k 0 =
        ‖vecToComplex (vVec j)‖ * ‖vecToComplex (vVec k)‖ * Real.sin (β - gap i) := by
      rw [det_eq_norm_mul_sin_sub (vVec j) (vVec k) (hv_ne j) (hv_ne k)]
      congr 1; dsimp only [β, gap]; split_ifs with h1 h2 h3
      · congr 1; ring
      · rw [show θ k - θ i - (θ j + 2 * π - θ i) = (θ k - θ j) - 2 * π by ring,
          Real.sin_sub_two_pi]
      · rw [show θ k + 2 * π - θ i - (θ j - θ i) = (θ k - θ j) + 2 * π by ring,
          Real.sin_add_two_pi]
      · congr 1; ring
    have hn_i : 0 < ‖vecToComplex (vVec i)‖ := norm_pos_iff.2 (vecToComplex_ne_zero (hv_ne i))
    have hn_j : 0 < ‖vecToComplex (vVec j)‖ := norm_pos_iff.2 (vecToComplex_ne_zero (hv_ne j))
    have hn_k : 0 < ‖vecToComplex (vVec k)‖ := norm_pos_iff.2 (vecToComplex_ne_zero (hv_ne k))
    by_contra hle; push Not at hle
    rcases lt_trichotomy β π with hβ_lt | hβ_eq | hβ_gt
    · -- Case A: `0 < gap i < β < π`: `vVec j` is a positive combo of `vVec i` and `vVec k`.
      have hdet_ik : 0 < vVec i 0 * vVec k 1 - vVec i 1 * vVec k 0 := by
        rw [hsin_ik]; exact mul_pos (mul_pos hn_i hn_k) (Real.sin_pos_of_pos_of_lt_pi hβ_pos hβ_lt)
      have hdet_jk : 0 < vVec j 0 * vVec k 1 - vVec j 1 * vVec k 0 := by
        rw [hsin_jk]; exact mul_pos (mul_pos hn_j hn_k)
          (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hgap_pos i]))
      obtain ⟨a, b, ha, hb, hcomb, hdet_id⟩ := vec_combo_of_three_rays hdet_ij hdet_jk hdet_ik
      have hab : a + b ≤ 1 := by nlinarith
      exact extreme_point_not_pos_combo hP_conv hx₀_P (hz_P i) (hz_P k) (hz_P j) (hz_ext j)
        (fun heq ↦ hkr.symm (by
          have : j = i := hz_inj ((isIntegralLattice_intCast 2).injective heq)
          exact absurd this (by
            intro hji; have hval := congrArg Fin.val hji
            rw [Fin.coe_finRotate_eq_ite] at hval
            split_ifs at hval <;> omega)))
        ha hb hab hcomb
    · -- Case B: `β = π`, so `vVec k = -t • vVec i` with `t > 0`.
      have hsin0 : vVec i 0 * vVec k 1 - vVec i 1 * vVec k 0 = 0 := by
        rw [hsin_ik, hβ_eq, Real.sin_pi, mul_zero]
      have hdet_jk : 0 < vVec j 0 * vVec k 1 - vVec j 1 * vVec k 0 := by
        rw [hsin_jk]; exact mul_pos (mul_pos hn_j hn_k)
          (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hgap_pos i]))
      have hid : (vVec j 0 - vVec i 0) * (vVec k 1 - vVec i 1) -
          (vVec j 1 - vVec i 1) * (vVec k 0 - vVec i 0) =
          (vVec i 0 * vVec j 1 - vVec i 1 * vVec j 0) +
          (vVec j 0 * vVec k 1 - vVec j 1 * vVec k 0) -
          (vVec i 0 * vVec k 1 - vVec i 1 * vVec k 0) := by ring
      linarith
    · -- Case C: `π < β < 2π`. Compare `β - gap i` with `π`.
      have hdet_ki : 0 < vVec k 0 * vVec i 1 - vVec k 1 * vVec i 0 := by
        have hneg : vVec k 0 * vVec i 1 - vVec k 1 * vVec i 0 =
            -(vVec i 0 * vVec k 1 - vVec i 1 * vVec k 0) := by ring
        rw [hneg, hsin_ik]
        have hsin_neg : Real.sin β < 0 := by
          rw [show β = (β - π) + π by ring, Real.sin_add_pi]
          exact neg_lt_zero.2 (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
        nlinarith [mul_pos hn_i hn_k]
      rcases lt_trichotomy (β - gap i) π with hγ_lt | hγ_eq | hγ_gt
      · -- Subcase C1: `β - gap i < π`, so `det(v_j, v_k) > 0` as well!
        have hdet_jk : 0 < vVec j 0 * vVec k 1 - vVec j 1 * vVec k 0 := by
          rw [hsin_jk]
          exact mul_pos (mul_pos hn_j hn_k) (Real.sin_pos_of_pos_of_lt_pi (by linarith) hγ_lt)
        have hid : (vVec j 0 - vVec i 0) * (vVec k 1 - vVec i 1) -
            (vVec j 1 - vVec i 1) * (vVec k 0 - vVec i 0) =
            (vVec i 0 * vVec j 1 - vVec i 1 * vVec j 0) +
            (vVec j 0 * vVec k 1 - vVec j 1 * vVec k 0) +
            (vVec k 0 * vVec i 1 - vVec k 1 * vVec i 0) := by ring
        linarith
      · -- Subcase C2: `β - gap i = π`, so `det(v_j, v_k) = 0`.
        have hdet_jk : vVec j 0 * vVec k 1 - vVec j 1 * vVec k 0 = 0 := by
          rw [hsin_jk, hγ_eq, Real.sin_pi, mul_zero]
        have hid : (vVec j 0 - vVec i 0) * (vVec k 1 - vVec i 1) -
            (vVec j 1 - vVec i 1) * (vVec k 0 - vVec i 0) =
            (vVec i 0 * vVec j 1 - vVec i 1 * vVec j 0) +
            (vVec j 0 * vVec k 1 - vVec j 1 * vVec k 0) +
            (vVec k 0 * vVec i 1 - vVec k 1 * vVec i 0) := by ring
        linarith
      · -- Subcase C3: `β - gap i > π`, so `vVec i` is a positive combo of `vVec k` and `vVec j`!
        have hdet_kj : 0 < vVec k 0 * vVec j 1 - vVec k 1 * vVec j 0 := by
          have hneg : vVec k 0 * vVec j 1 - vVec k 1 * vVec j 0 =
              -(vVec j 0 * vVec k 1 - vVec j 1 * vVec k 0) := by ring
          rw [hneg, hsin_jk]
          have hsin_neg : Real.sin (β - gap i) < 0 := by
            rw [show β - gap i = (β - gap i - π) + π by ring, Real.sin_add_pi]
            exact neg_lt_zero.2
              (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hgap_pos i]))
          nlinarith [mul_pos hn_j hn_k]
        obtain ⟨a, b, ha, hb, hcomb, hdet_id⟩ := vec_combo_of_three_rays hdet_ki hdet_ij hdet_kj
        have hsame : (vVec j 0 - vVec i 0) * (vVec k 1 - vVec i 1) -
            (vVec j 1 - vVec i 1) * (vVec k 0 - vVec i 0) =
            (vVec i 0 - vVec k 0) * (vVec j 1 - vVec k 1) -
            (vVec i 1 - vVec k 1) * (vVec j 0 - vVec k 0) := by ring
        have hab : a + b ≤ 1 := by nlinarith
        exact extreme_point_not_pos_combo hP_conv hx₀_P (hz_P k) (hz_P j) (hz_P i) (hz_ext i)
          (fun heq ↦ hki (hz_inj ((isIntegralLattice_intCast 2).injective heq)).symm)
          ha hb hab hcomb
  -- Hull identification `poly.hull ℝ = toEuc '' newtonPolygonHull S`.
  have hhull : poly.hull ℝ = toEuc '' newtonPolygonHull S := by
    rw [← hP_eq_convE, Polygon.hull_def]
    have himg : toEuc '' convexHull ℝ ((intCastVec (d := 2)) '' (E : Set (Fin 2 → ℤ))) =
        convexHull ℝ (toEuc '' ((intCastVec (d := 2)) '' (E : Set (Fin 2 → ℤ)))) := by
      simpa using toEuc.toLinearMap.image_convexHull
        ((intCastVec (d := 2)) '' (E : Set (Fin 2 → ℤ)))
    rw [himg]
    congr 1; ext y; simp only [Polygon.vertexSet_def, Set.mem_range, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨intCastVec (z i), ⟨z i, hz_E i, rfl⟩, (toEuc_intCastVec (z i)).symm⟩
    · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
      obtain ⟨i, rfl⟩ := hz_surj m hm
      exact ⟨i, toEuc_intCastVec (z i)⟩
  -- Edge parameters `ℓ`, `w`, `n`, `hmin`.
  let ℓ (i : Fin r) : ℕ := latticeSegmentDist (z i) (z (finRotate r i))
  have hdiff_ne (i : Fin r) : z (finRotate r i) - z i ≠ 0 := fun h0 ↦ by
    have heq := sub_eq_zero.1 h0
    have hne : finRotate r i ≠ i := by
      have : NeZero r := ⟨by omega⟩
      simpa only [finRotate_apply] using TauCeti.add_one_ne_self (by omega) i
    exact hne (hz_inj heq)
  have hℓ_pos (i : Fin r) : 0 < ℓ i :=
    Nat.pos_of_ne_zero fun h0 ↦
      hdiff_ne i (sub_eq_zero.2 (latticeSegmentDist_eq_zero_iff.1 h0).symm)
  let w (i : Fin r) : Fin 2 → ℤ := fun k ↦ (z (finRotate r i) k - z i k) / (ℓ i : ℤ)
  have hw_prim (i : Fin r) : IsPrimitive (w i) :=
    (int_gcd_div_isPrimitive (hdiff_ne i)).2.1
  have hzw (i : Fin r) : z (finRotate r i) - z i = (ℓ i : ℤ) • w i :=
    (int_gcd_div_isPrimitive (hdiff_ne i)).2.2
  let n (i : Fin r) : Fin 2 → ℤ := planarPerp (w i)
  have hn_prim (i : Fin r) : IsPrimitive (n i) := isPrimitive_planarPerp_iff.2 (hw_prim i)
  let hmin (i : Fin r) : ℤ := planarDot (z i) (n i)
  -- Relate `stdPlaneOrientation.areaForm` on `poly.edgeVec i` to `⟨x, n i⟩ - hmin i`.
  have harea_eq (i : Fin r) (x : Fin 2 → ℝ) :
      stdPlaneOrientation.areaForm (poly.edgeVec i) (toEuc x -ᵥ poly i) =
        (ℓ i : ℝ) * ((x 0 * (n i 0 : ℝ) + x 1 * (n i 1 : ℝ)) - (hmin i : ℝ)) := by
    have h1 : poly.edgeVec i = toEuc (intCastVec (z (finRotate r i) - z i)) := by
      ext c
      simp [Polygon.edgeVec_def, hpoly_eq, toEuc_apply, intToEuclidean_apply, intCastVec_apply]
    have h2 : toEuc x -ᵥ poly i = toEuc (x - intCastVec (z i)) := by
      rw [vsub_eq_sub, hpoly_eq, ← toEuc_intCastVec, ← map_sub]
    rw [h1, h2, areaForm_toEuc, hzw i]
    simp only [intCastVec_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_mul,
      Int.cast_natCast, hmin, planarDot_def, n, planarPerp_zero_coord, planarPerp_one_coord,
      Int.cast_add, Int.cast_neg]
    ring
  -- Half-plane descriptions of `newtonPolygonHull S` and its interior.
  have h_mem_hull (x : Fin 2 → ℝ) : x ∈ newtonPolygonHull S ↔
      ∀ i : Fin r, (hmin i : ℝ) ≤ x 0 * (n i 0 : ℝ) + x 1 * (n i 1 : ℝ) := by
    have h1 : x ∈ newtonPolygonHull S ↔ toEuc x ∈ poly.hull ℝ := by
      rw [hhull]; exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ toEuc.injective hyx ▸ hy⟩
    rw [h1, hconvex.hull_eq_iInter_closedEdgeHalfPlane, mem_iInter]
    refine forall_congr' fun i ↦ ?_
    rw [mem_closedEdgeHalfPlane_iff, harea_eq]
    have hℓR : (0 : ℝ) < (ℓ i : ℝ) := Nat.cast_pos.2 (hℓ_pos i)
    constructor <;> intro h
    · nlinarith
    · exact mul_nonneg hℓR.le (by linarith)
  have h_mem_int (x : Fin 2 → ℝ) : x ∈ interior (newtonPolygonHull S) ↔
      ∀ i : Fin r, (hmin i : ℝ) < x 0 * (n i 0 : ℝ) + x 1 * (n i 1 : ℝ) := by
    have himg_int : toEuc '' interior (newtonPolygonHull S) =
        interior (toEuc '' newtonPolygonHull S) := toEuc.toHomeomorph.image_interior _
    have h1 : x ∈ interior (newtonPolygonHull S) ↔ toEuc x ∈ interior (poly.hull ℝ) := by
      rw [hhull, ← himg_int]
      exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ toEuc.injective hyx ▸ hy⟩
    rw [h1, hconvex.interior_hull_eq_iInter_openEdgeHalfPlane, mem_iInter]
    refine forall_congr' fun i ↦ ?_
    rw [mem_openEdgeHalfPlane_iff, harea_eq]
    have hℓR : (0 : ℝ) < (ℓ i : ℝ) := Nat.cast_pos.2 (hℓ_pos i)
    constructor <;> intro h
    · nlinarith
    · exact mul_pos hℓR (by linarith)
  have h_le_dot (i : Fin r) (m : Fin 2 → ℤ) (hm : m ∈ L) : hmin i ≤ planarDot m (n i) := by
    have hR := (h_mem_hull (intCastVec m)).1 ((hL m).1 hm) i
    have hR' : (hmin i : ℝ) ≤ (planarDot m (n i) : ℝ) := by
      simpa [planarDot_def, intCastVec_apply] using hR
    exact_mod_cast hR'
  have h_seg_mem (i : Fin r) (k : ℕ) (hk : k ≤ ℓ i) : z i + (k : ℤ) • w i ∈ L := by
    rw [hL]
    have hℓR : (0 : ℝ) < (ℓ i : ℝ) := Nat.cast_pos.2 (hℓ_pos i)
    let t : ℝ := (k : ℝ) / (ℓ i : ℝ)
    have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg k) hℓR.le
    have ht1 : t ≤ 1 := (div_le_one hℓR).2 (Nat.cast_le.2 hk)
    have hcombo : intCastVec (z i + (k : ℤ) • w i) =
        (1 - t) • intCastVec (z i) + t • intCastVec (z (finRotate r i)) := by
      ext c
      have hzw_c := congrFun (hzw i) c
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hzw_c
      have hzwR : (z (finRotate r i) c : ℝ) - (z i c : ℝ) = (ℓ i : ℝ) * (w i c : ℝ) := by
        exact_mod_cast hzw_c
      simp only [intCastVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
        Int.cast_mul, Int.cast_natCast, t]
      field_simp [hℓR.ne']; nlinarith
    rw [hcombo]; exact hP_conv (hz_P i) (hz_P (finRotate r i)) (by linarith) ht0 (by ring)
  -- Positive determinant of consecutive edge directions and inward edge normals.
  have hw_det_pos (i : Fin r) : 0 < finTwoDet (w ((finRotate r).symm i)) (w i) := by
    let j := (finRotate r).symm i
    have hrotj : finRotate r j = i := (finRotate r).apply_symm_apply i
    have hrot_ne : finRotate r i ≠ j := by
      intro heq
      have hrot2 : finRotate r (finRotate r j) = j := by rw [hrotj, heq]
      have : NeZero r := ⟨by omega⟩
      exact TauCeti.add_one_add_one_ne_self hr3 j (by simpa [finRotate_apply] using hrot2)
    have hrot_ne' : finRotate r i ≠ finRotate r j := by
      rw [hrotj]; have : NeZero r := ⟨by omega⟩
      simpa [finRotate_apply] using TauCeti.add_one_ne_self (by omega) i
    have hopen := hconvex.vertex_mem_openEdgeHalfPlane j (finRotate r i) hrot_ne hrot_ne'
    rw [mem_openEdgeHalfPlane_iff, hpoly_eq (finRotate r i), ← toEuc_intCastVec,
      harea_eq j (intCastVec (z (finRotate r i)))] at hopen
    have hℓj : (0 : ℝ) < (ℓ j : ℝ) := Nat.cast_pos.2 (hℓ_pos j)
    have hposR : (0 : ℝ) < ((planarDot (z (finRotate r i) - z j) (n j) : ℤ) : ℝ) := by
      have h1 : (hmin j : ℝ) < intCastVec (z (finRotate r i)) 0 * (n j 0 : ℝ) +
          intCastVec (z (finRotate r i)) 1 * (n j 1 : ℝ) := by nlinarith
      rw [planarDot_sub_left, Int.cast_sub]
      simpa [planarDot_def, hmin, intCastVec_apply] using sub_pos.2 h1
    have hposZ : 0 < planarDot (z (finRotate r i) - z j) (n j) := by exact_mod_cast hposR
    have hsplit : z (finRotate r i) - z j = (z (finRotate r i) - z i) + (z i - z j) := by
      ext c; simp
    rw [hsplit, planarDot_add_left, hzw i, ← hrotj, hzw j, planarDot_smul_left,
      planarDot_smul_left, planarDot_comm (w j)] at hposZ
    dsimp only [n] at hposZ
    rw [planarDot_planarPerp_self, mul_zero, add_zero, planarDot_comm,
      ← finTwoDet_eq_planarDot_planarPerp, hrotj] at hposZ
    exact pos_of_mul_pos_right hposZ (Nat.cast_nonneg _)
  have h_det_pos (i : Fin r) : 0 < finTwoDet (n ((finRotate r).symm i)) (n i) := by
    have heq : finTwoDet (n ((finRotate r).symm i)) (n i) =
        finTwoDet (w ((finRotate r).symm i)) (w i) := by
      simp only [n, finTwoDet_apply, planarPerp_zero_coord, planarPerp_one_coord]; ring
    rw [heq]; exact hw_det_pos i
  have h_eq_dot (i : Fin r) (m : Fin 2 → ℤ) (hm : m ∈ L) :
      planarDot m (n i) = hmin i ↔ ∃ k : ℕ, k ≤ ℓ i ∧ m = z i + (k : ℤ) • w i := by
    constructor
    · intro hdot
      have hdet0 : finTwoDet (w i) (m - z i) = 0 := by
        rw [finTwoDet_eq_planarDot_planarPerp]; change planarDot (n i) (m - z i) = 0
        rw [planarDot_comm, planarDot_sub_left, hdot]; dsimp only [hmin]; rw [sub_self]
      have hgcd : Int.gcd (w i 0) (w i 1) = 1 := (isPrimitive_iff_gcd_eq_one (w i)).1 (hw_prim i)
      let a := Int.gcdA (w i 0) (w i 1); let b := Int.gcdB (w i 0) (w i 1)
      have hab : w i 0 * a + w i 1 * b = 1 := by
        have := Int.gcd_eq_gcd_ab (w i 0) (w i 1); rw [hgcd, Nat.cast_one] at this; exact this.symm
      let k : ℤ := (m 0 - z i 0) * a + (m 1 - z i 1) * b
      have hmk : m - z i = k • w i := by
        simp only [finTwoDet_apply, Pi.sub_apply] at hdet0
        ext c; fin_cases c
        · change m 0 - z i 0 = k * w i 0; dsimp only [k]
          linear_combination -(m 0 - z i 0) * hab - b * hdet0
        · change m 1 - z i 1 = k * w i 1; dsimp only [k]
          linear_combination -(m 1 - z i 1) * hab + a * hdet0
      have hprev_pos : 0 < finTwoDet (w ((finRotate r).symm i)) (w i) := hw_det_pos i
      have hnext_pos : 0 < finTwoDet (w i) (w (finRotate r i)) := by
        have h := hw_det_pos (finRotate r i)
        rwa [(finRotate r).symm_apply_apply] at h
      have hk_nonneg : 0 ≤ k := by
        let j := (finRotate r).symm i
        have hrotj : finRotate r j = i := (finRotate r).apply_symm_apply i
        have hle_j : hmin j ≤ planarDot m (n j) := h_le_dot j m hm
        have hzi_j : planarDot (z i) (n j) = hmin j := by
          have hsplit : z i = z j + (ℓ j : ℤ) • w j := by
            have := hzw j; rw [hrotj] at this; ext c; have := congrFun this c
            simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢; linarith
          rw [hsplit, planarDot_add_left, planarDot_smul_left, planarDot_comm (w j)]
          dsimp only [n, hmin]; rw [planarDot_planarPerp_self, mul_zero, add_zero]
        have hmeq : m = z i + k • w i := by
          ext c; have := congrFun hmk c
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢; linarith
        rw [hmeq, planarDot_add_left, hzi_j, planarDot_smul_left, planarDot_comm (w i)] at hle_j
        dsimp only [n] at hle_j
        rw [← finTwoDet_eq_planarDot_planarPerp] at hle_j
        have hmul : 0 ≤ k * finTwoDet (w j) (w i) := by linarith
        exact nonneg_of_mul_nonneg_left hmul hprev_pos
      have hk_le : k ≤ (ℓ i : ℤ) := by
        let i' := finRotate r i
        have hle_i' : hmin i' ≤ planarDot m (n i') := h_le_dot i' m hm
        have hmeq : m = z i' + (k - (ℓ i : ℤ)) • w i := by
          ext c; have h1 := congrFun hmk c; have h2 := congrFun (hzw i) c
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
          linarith
        rw [hmeq, planarDot_add_left, planarDot_smul_left] at hle_i'
        have hneg : planarDot (w i) (n i') = -finTwoDet (w i) (w i') := by
          rw [planarDot_comm]; dsimp only [n]; rw [← finTwoDet_eq_planarDot_planarPerp]
          simp only [finTwoDet_apply]; ring
        rw [hneg] at hle_i'
        have hmul : 0 ≤ ((ℓ i : ℤ) - k) * finTwoDet (w i) (w i') := by linarith
        have hsub : 0 ≤ (ℓ i : ℤ) - k := nonneg_of_mul_nonneg_left hmul hnext_pos
        linarith
      refine ⟨k.toNat, by omega, ?_⟩
      ext c; have := congrFun hmk c
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      rw [Int.toNat_of_nonneg hk_nonneg]; linarith
    · rintro ⟨k, -, rfl⟩
      rw [planarDot_add_left, planarDot_smul_left, planarDot_comm (w i)]
      dsimp only [n, hmin]; rw [planarDot_planarPerp_self, mul_zero, add_zero]
  -- Unique simultaneous minimizer at vertex `z i`.
  have h_vertex_unique (i : Fin r) (m : Fin 2 → ℤ) (_hm : m ∈ L)
      (h1 : planarDot m (n ((finRotate r).symm i)) = hmin ((finRotate r).symm i))
      (h2 : planarDot m (n i) = hmin i) : m = z i := by
    let j := (finRotate r).symm i
    have hrotj : finRotate r j = i := (finRotate r).apply_symm_apply i
    have hzi_j : planarDot (z i) (n j) = hmin j := by
      have hsplit : z i = z j + (ℓ j : ℤ) • w j := by
        have := hzw j; rw [hrotj] at this; ext c; have := congrFun this c
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢; linarith
      rw [hsplit, planarDot_add_left, planarDot_smul_left, planarDot_comm (w j)]
      dsimp only [n, hmin]; rw [planarDot_planarPerp_self, mul_zero, add_zero]
    have hd1 : planarDot (m - z i) (n j) = 0 := by rw [planarDot_sub_left, h1, hzi_j, sub_self]
    have hd2 : planarDot (m - z i) (n i) = 0 := by
      rw [planarDot_sub_left, h2]; dsimp only [hmin]; rw [sub_self]
    have hdet : finTwoDet (n j) (n i) ≠ 0 := (h_det_pos i).ne'
    simp only [planarDot_def, Pi.sub_apply] at hd1 hd2
    simp only [finTwoDet_apply] at hdet
    ext c; fin_cases c
    · have : (m 0 - z i 0) * (n j 0 * n i 1 - n j 1 * n i 0) = 0 := by
        linear_combination n i 1 * hd1 - n j 1 * hd2
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hdet)
    · have : (m 1 - z i 1) * (n j 0 * n i 1 - n j 1 * n i 0) = 0 := by
        linear_combination -n i 0 * hd1 + n j 0 * hd2
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hdet)
  have hE_L : ∀ m ∈ E, m ∈ L :=
    fun m hm ↦ (hL m).2 (extremePoints_subset (Finset.mem_filter.1 hm).2)
  have h_unique_min_edge := unique_min_edge_of_polygon hL hx₀_int hP_conv hP_eq_convE hE_L
    hpoly_eq hconvex hz_L hℓ_pos (fun _ ↦ rfl) hn_prim (fun _ ↦ rfl) harea_eq h_mem_hull
    h_mem_int h_le_dot h_eq_dot h_det_pos
  have h_pick := pick_canonical_of_polygon hr3 hL hpoly_eq hconvex hhull hz_L hℓ_pos hw_prim hzw
    (fun _ ↦ rfl) (fun _ ↦ rfl) harea_eq h_mem_int h_le_dot h_eq_dot h_seg_mem
  exact ⟨⟨r, hr3, z, poly, hpoly_eq, hconvex, hhull, hz_ext, hz_L, ℓ, fun _ ↦ rfl, hℓ_pos,
    w, hw_prim, hzw, n, fun _ ↦ rfl, hn_prim, hmin, fun _ ↦ rfl, h_mem_hull, h_mem_int,
    h_le_dot, h_eq_dot, h_seg_mem, h_det_pos, h_vertex_unique, h_unique_min_edge, h_pick⟩⟩

end PaperLib.AlgebraicGeometry
