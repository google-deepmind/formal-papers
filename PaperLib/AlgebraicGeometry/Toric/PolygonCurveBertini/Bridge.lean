/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.AlgebraicGeometry.Toric.PolygonCurveBertini.Irreducibility
public import PaperLib.AlgebraicGeometry.Toric.PolygonCurveBertini.ToricCurveModel
public import PaperLib.AlgebraicGeometry.Toric.PolygonCurveBertini.Genus

/-!
# Assembly Bridge for the Baker–Khovanskii–Bertini Theorem

This module assembles the four pillars of the proof of the Baker–Khovanskii–Bertini theorem for
planar lattice polygons under standard Lean axioms:
1. `exists_planarLatticePolygon` (`LatticePolygonGeometry.lean`): polygon geometry and Pick.
2. `exists_irreducibility_poly` (`Irreducibility.lean`): generic irreducibility in `ℂ[ℤ²]`.
3. `exists_regularProjectiveCurve_of_toricHypersurface` (`ToricCurveModel.lean`): smooth regular
   projective toric curve model over `ℂ`.
4. `genus_toricCurve_eq_interior_card` (`Genus.lean`): Baker–Khovanskii genus formula.

Given any nonzero homogeneous face-nondegeneracy discriminant `Δ₁` (supplied by
`khovanskii_toricPolygonCurve_nondegeneracy` in `PolygonCurveBertini.lean`), we deduce vertex
nonvanishing, torus smoothness, edge nondegeneracy, and full ray-chart smoothness, and combine
`Δ := Δ₁ * Δ₂` to obtain the complete Baker–Khovanskii–Bertini theorem.

## References

* H. F. Baker, *Examples of applications of Newton's polygon to the theory of singular points of
  algebraic functions*, Trans. Cambridge Philos. Soc. **15** (1893), 403–450.
* A. G. Khovanskii, *Newton polyhedra and toroidal varieties*, Functional Analysis and Its
  Applications **11** (1977), 289–296.
* A. G. Khovanskii, *Newton polyhedra and the genus of complete intersections*, Functional Analysis
  and Its Applications **12** (1978), 38–46.
* D. A. Cox, J. B. Little, and H. K. Schenck, *Toric Varieties*, Graduate Studies in Mathematics
  **124**, AMS, 2011, Section 10.5, Proposition 10.5.8.
-/

public section

open AlgebraicGeometry CategoryTheory MvPolynomial TauCeti TauCeti.AlgebraicGeometry TauCeti.Toric

namespace PaperLib.AlgebraicGeometry

/-- Helper: if both `planarDot m (D.n i)`-weighted and `finTwoDet m (D.rayBasisVec i)`-weighted
sums vanish on a subset `T ⊆ L`, then both coordinate Euler-weighted sums vanish on `T`. -/
private lemma euler_sums_eq_zero_of_rayBasis_sums_eq_zero {S L : Finset (Fin 2 → ℤ)}
    (D : PlanarLatticePolygon S L) (i : Fin D.r) (T : Finset L) (w : L → ℂ)
    (hdot : ∑ m ∈ T, w m * ((planarDot m.val (D.n i) : ℤ) : ℂ) = 0)
    (hdet : ∑ m ∈ T, w m * ((finTwoDet m.val (D.rayBasisVec i) : ℤ) : ℂ) = 0) (j : Fin 2) :
    ∑ m ∈ T, w m * (m.val j : ℂ) = 0 := by
  have hcoord (m : L) :
      (m.val j : ℂ) = ((planarDot m.val (D.n i) : ℤ) : ℂ) * (D.rayBasisVec i j : ℂ) +
        ((finTwoDet m.val (D.rayBasisVec i) : ℤ) : ℂ) * (D.w i j : ℂ) := by
    have hm := congrFun (rayBasis_decomp D i m.val) j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hm
    exact_mod_cast hm
  have hsum : ∑ m ∈ T, w m * (m.val j : ℂ) =
      (D.rayBasisVec i j : ℂ) * (∑ m ∈ T, w m * ((planarDot m.val (D.n i) : ℤ) : ℂ)) +
        (D.w i j : ℂ) * (∑ m ∈ T, w m * ((finTwoDet m.val (D.rayBasisVec i) : ℤ) : ℂ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hcoord m]; ring
  rw [hsum, hdot, hdet, mul_zero, mul_zero, add_zero]

private lemma finTwoDet_sub_left (u v w : Fin 2 → ℤ) :
    finTwoDet (u - v) w = finTwoDet u w - finTwoDet v w := by
  simp [finTwoDet_apply]; ring

/-- **Baker–Khovanskii–Bertini Assembly Theorem**: given a nonzero homogeneous face-nondegeneracy
discriminant `Δ₁` on `ℂ^L`, multiplying by the generic irreducibility discriminant `Δ₂` produces a
nonzero homogeneous polynomial `Δ` on whose complement every Laurent polynomial is irreducible and
defines a smooth regular projective toric curve of genus equal to the number of interior lattice
points of `newtonPolygonHull S`. -/
theorem khovanskii_toricPolygonCurve_bertini_of_faceNondegeneracy
    (S : Finset (Fin 2 → ℤ)) (hInt : (interior (newtonPolygonHull S)).Nonempty)
    (L : Finset (Fin 2 → ℤ)) (hL : ∀ m : Fin 2 → ℤ, m ∈ L ↔ intCastVec m ∈ newtonPolygonHull S)
    (eDual : (Fin 2 → ℝ) → StrongDual ℝ (Fin 2 → ℝ))
    (heDual : ∀ p v : Fin 2 → ℝ, eDual p v = p 0 * v 0 + p 1 * v 1)
    {ι : Type*} [Finite ι] (u : ι → Fin 2 → ℤ) (b : ι → ℝ)
    (hbdd : Bornology.IsBounded (facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin 2)) u b))
    (h_int : ∃ x₀ ∈ facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin 2)) u b,
      activeSet (facetPairing ((Int.castAddHom ℝ).compLeft (Fin 2)) u) b x₀ = ∅)
    (hPoly : eDual '' newtonPolygonHull S =
      facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin 2)) u b)
    (hne : Nonempty (normalFan (isIntegralLattice_intCast 2) hbdd h_int).cones)
    (Δ₁ : MvPolynomial L ℂ) (d₁ : ℕ) (hΔ₁_ne : Δ₁ ≠ 0) (hΔ₁_hom : Δ₁.IsHomogeneous d₁)
    (hΔ₁_nd : ∀ c : L → ℂ, aeval c Δ₁ ≠ 0 →
      ∀ (n : Fin 2 → ℤ) (a b : ℂ), a ≠ 0 → b ≠ 0 →
        let F_n : Finset L := Finset.univ.filter fun m : L ↦
          ∀ m' ∈ L, planarDot m.val n ≤ planarDot m' n
        (∑ m ∈ F_n, c m * a ^ m.val 0 * b ^ m.val 1) = 0 →
        (∑ m ∈ F_n, c m * (m.val 0 : ℂ) * a ^ m.val 0 * b ^ m.val 1) ≠ 0 ∨
          (∑ m ∈ F_n, c m * (m.val 1 : ℂ) * a ^ m.val 0 * b ^ m.val 1) ≠ 0) :
    let Φ := normalFan (isIntegralLattice_intCast 2) hbdd h_int
    let _ := Φ.algebraicRealization_over
    ∃ (Δ : MvPolynomial L ℂ) (d : ℕ), Δ ≠ 0 ∧ Δ.IsHomogeneous d ∧
      ∀ c : L → ℂ, aeval c Δ ≠ 0 →
        Irreducible (∑ m : L, AddMonoidAlgebra.single m.val (c m)) ∧
        ∃ (C : RegularProjectiveCurveCat ℂ)
          (e : C.toScheme ≅ (toricCurveIdealSheaf Φ hne
            (∑ m : L, AddMonoidAlgebra.single m.val (c m))).subscheme),
          e.hom.IsOver (Spec (.of ℂ)) ∧
          genus ℂ C.toScheme.functionField =
            {m : Fin 2 → ℤ | intCastVec m ∈ interior (newtonPolygonHull S)}.ncard := by
  classical
  intro Φ _
  obtain ⟨D⟩ := exists_planarLatticePolygon S hInt L hL
  obtain ⟨Δ₂, d₂, hΔ₂_ne, hΔ₂_hom, hΔ₂_irr⟩ :=
    exists_irreducibility_poly S hInt L hL D.n (fun i ↦ (D.hmin i : ℝ)) D.h_mem_hull
  refine ⟨Δ₁ * Δ₂, d₁ + d₂, mul_ne_zero hΔ₁_ne hΔ₂_ne, hΔ₁_hom.mul hΔ₂_hom, fun c hc ↦ ?_⟩
  have hc₁ : aeval c Δ₁ ≠ 0 := fun h0 ↦ hc (by simp [map_mul, h0])
  have hc₂ : aeval c Δ₂ ≠ 0 := fun h0 ↦ hc (by simp [map_mul, h0])
  have hf_irr : Irreducible (∑ m : L, AddMonoidAlgebra.single m.val (c m)) := hΔ₂_irr c hc₂
  have hface := hΔ₁_nd c hc₁
  have hc_vert : ∀ i : Fin D.r, c ⟨D.z i, D.hz_mem i⟩ ≠ 0 := by
    intro i hc0
    let j : Fin D.r := (finRotate D.r).symm i
    let n_v : Fin 2 → ℤ := D.n j + D.n i
    have hzi_j : planarDot (D.z i) (D.n j) = D.hmin j := by
      have hrot : finRotate D.r j = i := (finRotate D.r).apply_symm_apply i
      have hsplit : D.z i = D.z j + (D.ℓ j : ℤ) • D.w j := by
        have := D.hzw j; rw [hrot] at this; rw [← this]; abel
      have hwn : planarDot (D.w j) (D.n j) = 0 := by
        rw [planarDot_comm, D.hn_def j, planarDot_planarPerp_self]
      rw [hsplit, planarDot_add_left, planarDot_smul_left, hwn, mul_zero, add_zero, D.hmin_def j]
    have hFn_eq : (Finset.univ.filter fun m : L ↦
        ∀ m' ∈ L, planarDot m.val n_v ≤ planarDot m' n_v) = {⟨D.z i, D.hz_mem i⟩} := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hmin
        have hle := hmin (D.z i) (D.hz_mem i)
        simp only [n_v, planarDot_add_right, hzi_j, ← D.hmin_def i] at hle
        have hle1 : D.hmin j ≤ planarDot m.val (D.n j) := D.h_le_dot j m.val m.property
        have hle2 : D.hmin i ≤ planarDot m.val (D.n i) := D.h_le_dot i m.val m.property
        have heq1 :
            planarDot m.val (D.n ((finRotate D.r).symm i)) = D.hmin ((finRotate D.r).symm i) := by
          change planarDot m.val (D.n j) = D.hmin j; omega
        exact Subtype.ext (D.h_vertex_unique i m.val m.property heq1 (by omega))
      · rintro rfl m' hm'
        simp only [n_v, planarDot_add_right, hzi_j, ← D.hmin_def i]
        linarith [D.h_le_dot j m' hm', D.h_le_dot i m' hm']
    have hnd := hface n_v 1 1 one_ne_zero one_ne_zero
    simp only [hFn_eq, Finset.sum_singleton, hc0, zero_mul, one_zpow, mul_one, or_self] at hnd
    exact (hnd trivial) rfl
  have h_torus_nd : ∀ a b : ℂ, a ≠ 0 → b ≠ 0 →
      (∑ m : L, c m * a ^ m.val 0 * b ^ m.val 1) = 0 →
      (∑ m : L, c m * (m.val 0 : ℂ) * a ^ m.val 0 * b ^ m.val 1) ≠ 0 ∨
        (∑ m : L, c m * (m.val 1 : ℂ) * a ^ m.val 0 * b ^ m.val 1) ≠ 0 := by
    intro a b ha hb h0
    have hF0 : (Finset.univ.filter fun m : L ↦
        ∀ m' ∈ L, planarDot m.val 0 ≤ planarDot m' 0) = Finset.univ := by
      ext m; simp [planarDot_def]
    have hnd := hface 0 a b ha hb
    simpa only [hF0] using hnd (by simpa only [hF0] using h0)
  have h_edge_nd : ∀ (i : Fin D.r) (b : ℂ), b ≠ 0 →
      aeval ![0, b] (rayChartPoly D c i) = 0 →
      aeval ![0, b] (pderiv 1 (rayChartPoly D c i)) ≠ 0 := by
    intro i b hb hP0 hpd0
    let F_i : Finset L := Finset.univ.filter fun m : L ↦
      ∀ m' ∈ L, planarDot m.val (D.n i) ≤ planarDot m' (D.n i)
    have hmem_Fi (m : L) : m ∈ F_i ↔ planarDot m.val (D.n i) = D.hmin i := by
      simp only [F_i, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hmin
        have h1 := hmin (D.z i) (D.hz_mem i)
        have h2 := D.h_le_dot i m.val m.property
        rw [← D.hmin_def i] at h1; omega
      · intro heq m' hm'; rw [heq]; exact D.h_le_dot i m' hm'
    let z₀ : ℂ := b ^ (D.rayBasisVec i 1)
    let z₁ : ℂ := b ^ (-D.rayBasisVec i 0)
    have hz₀ : z₀ ≠ 0 := zpow_ne_zero _ hb
    have hz₁ : z₁ ≠ 0 := zpow_ne_zero _ hb
    have hz_pow (m : Fin 2 → ℤ) : z₀ ^ m 0 * z₁ ^ m 1 = b ^ finTwoDet m (D.rayBasisVec i) := by
      dsimp only [z₀, z₁]
      rw [← zpow_mul, ← zpow_mul, ← zpow_add₀ hb]
      congr 1; simp only [finTwoDet_apply]; ring
    let K_exp : ℤ := (rayChartShift D i : ℤ) - finTwoDet (D.z i) (D.rayBasisVec i)
    have hK_ne : b ^ K_exp ≠ 0 := zpow_ne_zero _ hb
    have hP0_eq : aeval ![0, b] (rayChartPoly D c i) =
        b ^ K_exp * ∑ m ∈ F_i, c m * z₀ ^ m.val 0 * z₁ ^ m.val 1 := by
      rw [rayChartPoly_def, map_sum, Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ F_i)]
      · refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hdot : planarDot m.val (D.n i) = D.hmin i := (hmem_Fi m).mp hm
        have hsub0 : planarDot (m.val - D.z i) (D.n i) = 0 := by
          rw [planarDot_sub_left, ← D.hmin_def i, hdot, sub_self]
        have hnn := rayChartShift_add_nonneg D i m.property
        simp only [map_mul, map_pow, aeval_C, aeval_X, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, hsub0, Int.toNat_zero, pow_zero, mul_one]
        rw [← zpow_natCast b, Int.toNat_of_nonneg hnn, mul_assoc (c m), hz_pow, mul_left_comm,
          ← zpow_add₀ hb]
        congr 2; simp only [K_exp, finTwoDet_sub_left]; ring
      · intro m _ hm
        have hne : planarDot m.val (D.n i) ≠ D.hmin i := fun h ↦ hm ((hmem_Fi m).mpr h)
        have hle := D.h_le_dot i m.val m.property
        have hpos : (planarDot (m.val - D.z i) (D.n i)).toNat ≠ 0 := by
          rw [planarDot_sub_left, ← D.hmin_def i]; omega
        simp only [map_mul, map_pow, aeval_C, aeval_X, Matrix.cons_val_zero, zero_pow hpos,
          mul_zero, zero_mul]
    have hsum0 : ∑ m ∈ F_i, c m * z₀ ^ m.val 0 * z₁ ^ m.val 1 = 0 :=
      (mul_eq_zero.mp (hP0_eq.symm.trans hP0)).resolve_left hK_ne
    have hpd_eq : b * aeval ![0, b] (pderiv 1 (rayChartPoly D c i)) =
        b ^ K_exp * ∑ m ∈ F_i,
          c m * ((finTwoDet (m.val - D.z i) (D.rayBasisVec i) + (rayChartShift D i : ℤ) : ℤ) : ℂ) *
            z₀ ^ m.val 0 * z₁ ^ m.val 1 := by
      rw [rayChartPoly_def, map_sum, map_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_subset (Finset.subset_univ F_i)]
      · refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hdot : planarDot m.val (D.n i) = D.hmin i := (hmem_Fi m).mp hm
        have hsub0 : planarDot (m.val - D.z i) (D.n i) = 0 := by
          rw [planarDot_sub_left, ← D.hmin_def i, hdot, sub_self]
        set β := (finTwoDet (m.val - D.z i) (D.rayBasisVec i) + (rayChartShift D i : ℤ)).toNat
        have hnn := rayChartShift_add_nonneg D i m.property
        have hβ_cast :
            ((finTwoDet (m.val - D.z i) (D.rayBasisVec i) + (rayChartShift D i : ℤ) : ℤ) : ℂ) =
              (β : ℂ) := by exact_mod_cast (Int.toNat_of_nonneg hnn).symm
        rw [hsub0, Int.toNat_zero, pow_zero, mul_one, hβ_cast]
        simp only [Derivation.leibniz, pderiv_C, pderiv_pow, pderiv_X, Pi.single_eq_same,
          smul_zero, add_zero, mul_one]
        cases hβ0 : β with
        | zero => simp
        | succ k =>
          simp only [Nat.add_sub_cancel, smul_eq_mul, map_mul, map_pow, aeval_C, aeval_X,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, map_natCast]
          have hb_pow : b * b ^ k = b ^ K_exp * (z₀ ^ m.val 0 * z₁ ^ m.val 1) := by
            rw [← pow_succ', ← hβ0, ← zpow_natCast b, Int.toNat_of_nonneg hnn, hz_pow,
              ← zpow_add₀ hb]
            congr 1; simp only [K_exp, finTwoDet_sub_left]; ring
          calc b * (c m * (((k + 1 : ℕ) : ℂ) * b ^ k))
              = c m * ((k + 1 : ℕ) : ℂ) * (b * b ^ k) := by ring
            _ = c m * ((k + 1 : ℕ) : ℂ) * (b ^ K_exp * (z₀ ^ m.val 0 * z₁ ^ m.val 1)) := by
                rw [hb_pow]
            _ = b ^ K_exp * (c m * ((k + 1 : ℕ) : ℂ) * z₀ ^ m.val 0 * z₁ ^ m.val 1) := by ring
      · intro m _ hm
        have hne : planarDot m.val (D.n i) ≠ D.hmin i := fun h ↦ hm ((hmem_Fi m).mpr h)
        have hle := D.h_le_dot i m.val m.property
        have hpos : (planarDot (m.val - D.z i) (D.n i)).toNat ≠ 0 := by
          rw [planarDot_sub_left, ← D.hmin_def i]; omega
        simp only [Derivation.leibniz, pderiv_C, pderiv_pow, pderiv_X, Pi.single_eq_same,
          Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero, add_zero,
          mul_one, smul_eq_mul, map_mul, map_pow, aeval_C, aeval_X, Matrix.cons_val_zero,
          zero_pow hpos]
        ring
    rw [hpd0, mul_zero] at hpd_eq
    have hdet_shift0 : ∑ m ∈ F_i,
        c m * ((finTwoDet (m.val - D.z i) (D.rayBasisVec i) + (rayChartShift D i : ℤ) : ℤ) : ℂ) *
          z₀ ^ m.val 0 * z₁ ^ m.val 1 = 0 :=
      (mul_eq_zero.mp hpd_eq.symm).resolve_left hK_ne
    have hdet0 : ∑ m ∈ F_i, (c m * z₀ ^ m.val 0 * z₁ ^ m.val 1) *
        ((finTwoDet m.val (D.rayBasisVec i) : ℤ) : ℂ) = 0 := by
      have heq : ∑ m ∈ F_i, (c m * z₀ ^ m.val 0 * z₁ ^ m.val 1) *
            ((finTwoDet m.val (D.rayBasisVec i) : ℤ) : ℂ) =
          (∑ m ∈ F_i,
            c m * ((finTwoDet (m.val - D.z i) (D.rayBasisVec i) +
              (rayChartShift D i : ℤ) : ℤ) : ℂ) *
              z₀ ^ m.val 0 * z₁ ^ m.val 1) -
          (K_exp : ℂ) * (∑ m ∈ F_i, c m * z₀ ^ m.val 0 * z₁ ^ m.val 1) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [K_exp, finTwoDet_sub_left, Int.cast_add, Int.cast_sub]; ring
      rw [heq, hdet_shift0, hsum0, mul_zero, sub_zero]
    have hdot0 : ∑ m ∈ F_i, (c m * z₀ ^ m.val 0 * z₁ ^ m.val 1) *
        ((planarDot m.val (D.n i) : ℤ) : ℂ) = 0 := by
      have heq : ∑ m ∈ F_i, (c m * z₀ ^ m.val 0 * z₁ ^ m.val 1) *
            ((planarDot m.val (D.n i) : ℤ) : ℂ) =
          (D.hmin i : ℂ) * ∑ m ∈ F_i, c m * z₀ ^ m.val 0 * z₁ ^ m.val 1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [(hmem_Fi m).mp hm]; ring
      rw [heq, hsum0, mul_zero]
    have he0 := euler_sums_eq_zero_of_rayBasis_sums_eq_zero D i F_i
      (fun m ↦ c m * z₀ ^ m.val 0 * z₁ ^ m.val 1) hdot0 hdet0 0
    have he1 := euler_sums_eq_zero_of_rayBasis_sums_eq_zero D i F_i
      (fun m ↦ c m * z₀ ^ m.val 0 * z₁ ^ m.val 1) hdot0 hdet0 1
    have hne := hface (D.n i) z₀ z₁ hz₀ hz₁ hsum0
    rcases hne with h0 | h1
    · apply h0; rw [← he0]; refine Finset.sum_congr rfl fun m _ ↦ by ring
    · apply h1; rw [← he1]; refine Finset.sum_congr rfl fun m _ ↦ by ring
  have hsm : ∀ (i : Fin D.r) (a : Fin 2 → ℂ), a 1 ≠ 0 → aeval a (rayChartPoly D c i) = 0 →
      aeval a (pderiv 0 (rayChartPoly D c i)) ≠ 0 ∨
        aeval a (pderiv 1 (rayChartPoly D c i)) ≠ 0 := by
    intro i a ha1 hP0
    by_cases ha0 : a 0 = 0
    · have ha_eq : a = ![0, a 1] := by ext j; fin_cases j <;> simp [ha0]
      rw [ha_eq] at hP0 ⊢
      exact Or.inr (h_edge_nd i (a 1) ha1 hP0)
    · by_contra hboth
      push Not at hboth
      obtain ⟨hpd0, hpd1⟩ := hboth
      let z₀ : ℂ := (a 0) ^ (D.n i 0) * (a 1) ^ (D.rayBasisVec i 1)
      let z₁ : ℂ := (a 0) ^ (D.n i 1) * (a 1) ^ (-D.rayBasisVec i 0)
      have hz₀ : z₀ ≠ 0 := mul_ne_zero (zpow_ne_zero _ ha0) (zpow_ne_zero _ ha1)
      have hz₁ : z₁ ≠ 0 := mul_ne_zero (zpow_ne_zero _ ha0) (zpow_ne_zero _ ha1)
      have hz_pow (m : Fin 2 → ℤ) :
          z₀ ^ m 0 * z₁ ^ m 1 =
            (a 0) ^ planarDot m (D.n i) * (a 1) ^ finTwoDet m (D.rayBasisVec i) := by
        dsimp only [z₀, z₁]
        rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul]
        calc (a 0) ^ (D.n i 0 * m 0) * (a 1) ^ (D.rayBasisVec i 1 * m 0) *
              ((a 0) ^ (D.n i 1 * m 1) * (a 1) ^ (-D.rayBasisVec i 0 * m 1))
            = ((a 0) ^ (D.n i 0 * m 0) * (a 0) ^ (D.n i 1 * m 1)) *
              ((a 1) ^ (D.rayBasisVec i 1 * m 0) * (a 1) ^ (-D.rayBasisVec i 0 * m 1)) := by ring
          _ = (a 0) ^ planarDot m (D.n i) * (a 1) ^ finTwoDet m (D.rayBasisVec i) := by
              rw [← zpow_add₀ ha0, ← zpow_add₀ ha1]
              congr 2
              · simp only [planarDot_def]; ring
              · simp only [finTwoDet_apply]; ring
      let K_exp : ℤ := (rayChartShift D i : ℤ) - finTwoDet (D.z i) (D.rayBasisVec i)
      let C_fac : ℂ := (a 0) ^ (-D.hmin i) * (a 1) ^ K_exp
      have hC_ne : C_fac ≠ 0 := mul_ne_zero (zpow_ne_zero _ ha0) (zpow_ne_zero _ ha1)
      have hterm_pow (m : L) :
          (a 0) ^ (planarDot (m.val - D.z i) (D.n i)).toNat *
            (a 1) ^ (finTwoDet (m.val - D.z i) (D.rayBasisVec i) + (rayChartShift D i : ℤ)).toNat =
          C_fac * (z₀ ^ m.val 0 * z₁ ^ m.val 1) := by
        have hnn0 : 0 ≤ planarDot (m.val - D.z i) (D.n i) := by
          rw [planarDot_sub_left, ← D.hmin_def i]; linarith [D.h_le_dot i m.val m.property]
        have hnn1 := rayChartShift_add_nonneg D i m.property
        rw [← zpow_natCast (a 0), ← zpow_natCast (a 1), Int.toNat_of_nonneg hnn0,
          Int.toNat_of_nonneg hnn1, hz_pow]
        dsimp only [C_fac]
        calc (a 0) ^ planarDot (m.val - D.z i) (D.n i) *
              (a 1) ^ (finTwoDet (m.val - D.z i) (D.rayBasisVec i) + (rayChartShift D i : ℤ))
            = ((a 0) ^ (-D.hmin i) * (a 0) ^ planarDot m.val (D.n i)) *
              ((a 1) ^ K_exp * (a 1) ^ finTwoDet m.val (D.rayBasisVec i)) := by
              rw [← zpow_add₀ ha0, ← zpow_add₀ ha1]
              congr 2
              · rw [planarDot_sub_left, ← D.hmin_def i]; ring
              · simp only [K_exp, finTwoDet_sub_left]; ring
          _ = (a 0) ^ (-D.hmin i) * (a 1) ^ K_exp *
              ((a 0) ^ planarDot m.val (D.n i) * (a 1) ^ finTwoDet m.val (D.rayBasisVec i)) := by
              ring
      have hP0_eq : aeval a (rayChartPoly D c i) =
          C_fac * ∑ m : L, c m * z₀ ^ m.val 0 * z₁ ^ m.val 1 := by
        rw [rayChartPoly_def, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [map_mul, map_pow, aeval_C, aeval_X, Algebra.algebraMap_self, RingHom.id_apply]
        rw [mul_assoc (c m), hterm_pow m]; ring
      have hsum0 : ∑ m : L, c m * z₀ ^ m.val 0 * z₁ ^ m.val 1 = 0 :=
        (mul_eq_zero.mp (hP0_eq.symm.trans hP0)).resolve_left hC_ne
      have hpd0_eq : a 0 * aeval a (pderiv 0 (rayChartPoly D c i)) =
          C_fac * ∑ m : L, c m * ((planarDot (m.val - D.z i) (D.n i) : ℤ) : ℂ) *
            z₀ ^ m.val 0 * z₁ ^ m.val 1 := by
        rw [rayChartPoly_def, map_sum, map_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        set α := (planarDot (m.val - D.z i) (D.n i)).toNat
        set β := (finTwoDet (m.val - D.z i) (D.rayBasisVec i) + (rayChartShift D i : ℤ)).toNat
        have hnn0 : 0 ≤ planarDot (m.val - D.z i) (D.n i) := by
          rw [planarDot_sub_left, ← D.hmin_def i]; linarith [D.h_le_dot i m.val m.property]
        have hα_cast : ((planarDot (m.val - D.z i) (D.n i) : ℤ) : ℂ) = (α : ℂ) := by
          exact_mod_cast (Int.toNat_of_nonneg hnn0).symm
        rw [hα_cast]
        simp only [Derivation.leibniz, pderiv_C, pderiv_pow, pderiv_X, Pi.single_eq_same,
          Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), smul_zero, mul_zero, add_zero,
          zero_add, mul_one]
        cases hα0 : α with
        | zero => simp
        | succ k =>
          simp only [Nat.add_sub_cancel, smul_eq_mul, map_mul, map_pow, aeval_C, aeval_X,
            map_natCast]
          have ha_pow : a 0 * (a 0 ^ k * a 1 ^ β) = C_fac * (z₀ ^ m.val 0 * z₁ ^ m.val 1) := by
            rw [← mul_assoc, ← pow_succ', ← hα0]; exact hterm_pow m
          calc a 0 * (a 1 ^ β * (c m * (((k + 1 : ℕ) : ℂ) * a 0 ^ k)))
              = c m * ((k + 1 : ℕ) : ℂ) * (a 0 * (a 0 ^ k * a 1 ^ β)) := by ring
            _ = c m * ((k + 1 : ℕ) : ℂ) * (C_fac * (z₀ ^ m.val 0 * z₁ ^ m.val 1)) := by rw [ha_pow]
            _ = C_fac * (c m * ((k + 1 : ℕ) : ℂ) * z₀ ^ m.val 0 * z₁ ^ m.val 1) := by ring
      have hpd1_eq : a 1 * aeval a (pderiv 1 (rayChartPoly D c i)) =
          C_fac * ∑ m : L,
            c m * ((finTwoDet (m.val - D.z i) (D.rayBasisVec i) +
              (rayChartShift D i : ℤ) : ℤ) : ℂ) *
              z₀ ^ m.val 0 * z₁ ^ m.val 1 := by
        rw [rayChartPoly_def, map_sum, map_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        set α := (planarDot (m.val - D.z i) (D.n i)).toNat
        set β := (finTwoDet (m.val - D.z i) (D.rayBasisVec i) + (rayChartShift D i : ℤ)).toNat
        have hnn1 := rayChartShift_add_nonneg D i m.property
        have hβ_cast :
            ((finTwoDet (m.val - D.z i) (D.rayBasisVec i) + (rayChartShift D i : ℤ) : ℤ) : ℂ) =
              (β : ℂ) := by exact_mod_cast (Int.toNat_of_nonneg hnn1).symm
        rw [hβ_cast]
        simp only [Derivation.leibniz, pderiv_C, pderiv_pow, pderiv_X, Pi.single_eq_same,
          Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), smul_zero, mul_zero, add_zero, mul_one]
        cases hβ0 : β with
        | zero => simp
        | succ k =>
          simp only [Nat.add_sub_cancel, smul_eq_mul, map_mul, map_pow, aeval_C, aeval_X,
            map_natCast]
          have hb_pow : a 1 * (a 0 ^ α * a 1 ^ k) = C_fac * (z₀ ^ m.val 0 * z₁ ^ m.val 1) := by
            rw [mul_left_comm, ← pow_succ', ← hβ0]; exact hterm_pow m
          calc a 1 * (c m * a 0 ^ α * (((k + 1 : ℕ) : ℂ) * a 1 ^ k))
              = c m * ((k + 1 : ℕ) : ℂ) * (a 1 * (a 0 ^ α * a 1 ^ k)) := by ring
            _ = c m * ((k + 1 : ℕ) : ℂ) * (C_fac * (z₀ ^ m.val 0 * z₁ ^ m.val 1)) := by rw [hb_pow]
            _ = C_fac * (c m * ((k + 1 : ℕ) : ℂ) * z₀ ^ m.val 0 * z₁ ^ m.val 1) := by ring
      rw [hpd0, mul_zero] at hpd0_eq
      rw [hpd1, mul_zero] at hpd1_eq
      have hdot_shift0 : ∑ m : L, c m * ((planarDot (m.val - D.z i) (D.n i) : ℤ) : ℂ) *
          z₀ ^ m.val 0 * z₁ ^ m.val 1 = 0 := (mul_eq_zero.mp hpd0_eq.symm).resolve_left hC_ne
      have hdet_shift0 : ∑ m : L,
          c m * ((finTwoDet (m.val - D.z i) (D.rayBasisVec i) + (rayChartShift D i : ℤ) : ℤ) : ℂ) *
            z₀ ^ m.val 0 * z₁ ^ m.val 1 = 0 := (mul_eq_zero.mp hpd1_eq.symm).resolve_left hC_ne
      have hdot0 : ∑ m : L, (c m * z₀ ^ m.val 0 * z₁ ^ m.val 1) *
          ((planarDot m.val (D.n i) : ℤ) : ℂ) = 0 := by
        have heq : ∑ m : L, (c m * z₀ ^ m.val 0 * z₁ ^ m.val 1) *
              ((planarDot m.val (D.n i) : ℤ) : ℂ) =
            (∑ m : L, c m * ((planarDot (m.val - D.z i) (D.n i) : ℤ) : ℂ) *
              z₀ ^ m.val 0 * z₁ ^ m.val 1) +
            (D.hmin i : ℂ) * (∑ m : L, c m * z₀ ^ m.val 0 * z₁ ^ m.val 1) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [planarDot_sub_left, ← D.hmin_def i, Int.cast_sub]; ring
        rw [heq, hdot_shift0, hsum0, mul_zero, add_zero]
      have hdet0 : ∑ m : L, (c m * z₀ ^ m.val 0 * z₁ ^ m.val 1) *
          ((finTwoDet m.val (D.rayBasisVec i) : ℤ) : ℂ) = 0 := by
        have heq : ∑ m : L, (c m * z₀ ^ m.val 0 * z₁ ^ m.val 1) *
              ((finTwoDet m.val (D.rayBasisVec i) : ℤ) : ℂ) =
            (∑ m : L,
              c m * ((finTwoDet (m.val - D.z i) (D.rayBasisVec i) +
                (rayChartShift D i : ℤ) : ℤ) : ℂ) * z₀ ^ m.val 0 * z₁ ^ m.val 1) -
            (K_exp : ℂ) * (∑ m : L, c m * z₀ ^ m.val 0 * z₁ ^ m.val 1) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          simp only [K_exp, finTwoDet_sub_left, Int.cast_add, Int.cast_sub]; ring
        rw [heq, hdet_shift0, hsum0, mul_zero, sub_zero]
      have he0 := euler_sums_eq_zero_of_rayBasis_sums_eq_zero D i Finset.univ
        (fun m ↦ c m * z₀ ^ m.val 0 * z₁ ^ m.val 1) hdot0 hdet0 0
      have he1 := euler_sums_eq_zero_of_rayBasis_sums_eq_zero D i Finset.univ
        (fun m ↦ c m * z₀ ^ m.val 0 * z₁ ^ m.val 1) hdot0 hdet0 1
      rcases h_torus_nd z₀ z₁ hz₀ hz₁ hsum0 with h0 | h1
      · apply h0; rw [← he0]; refine Finset.sum_congr rfl fun m _ ↦ by ring
      · apply h1; rw [← he1]; refine Finset.sum_congr rfl fun m _ ↦ by ring
  obtain ⟨C, e, he_over, ⟨eF⟩⟩ :=
    exists_regularProjectiveCurve_of_toricHypersurface D eDual heDual u b hbdd h_int hPoly hne
      hc_vert hf_irr hsm
  have hF : IsFunctionField ℂ C.toScheme.functionField :=
    Scheme.IsCurveOver.isFunctionField (k := ℂ) (X := C.toScheme)
  have hgenus : genus ℂ C.toScheme.functionField =
      {m : Fin 2 → ℤ | intCastVec m ∈ interior (newtonPolygonHull S)}.ncard :=
    genus_toricCurve_eq_interior_card D hc_vert hf_irr h_torus_nd h_edge_nd hF eF
  exact ⟨hf_irr, C, e, he_over, hgenus⟩

end PaperLib.AlgebraicGeometry
