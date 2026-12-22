/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Euclidean.SegmentCrossing

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar Point-Splitting Perturbations and Convex-Hull Boundary Lines

Under standard Lean axioms, this module proves open stability of proper planar segment crossings,
general-position $\varepsilon$-ball point-splitting perturbations on `EuclideanSpace ℝ (Fin 2)`,
and cardinality and vertex-incidence bounds for supporting convex-hull boundary lines of finite
planar point sets in convex position.

## Main definitions

* `PaperLib.EuclideanGeometry.IsConvexHullBoundaryPair`: positively oriented directed boundary
  pairs `(u, v)` of a finite planar point set `C`.
* `PaperLib.EuclideanGeometry.convexHullBoundaryLines`: finite set of supporting boundary lines of
  `convexHull ℝ (C : Set _)` when `3 ≤ C.card`.

## Main results

* `PaperLib.EuclideanGeometry.exists_perturbation_radius_of_finite`: open stability of proper
  segment crossings and disjointness of `ε`-balls on finite planar point sets.
* `PaperLib.EuclideanGeometry.exists_generalPosition_lifts`: existence of injective general-position
  point lifts inside prescribed `ε`-balls around arbitrary planar centers.
* `PaperLib.EuclideanGeometry.isInConvexPosition_inAffineGeneralPosition`,
  `PaperLib.EuclideanGeometry.card_convexHullBoundaryLines_le`,
  `PaperLib.EuclideanGeometry.exists_two_convexHullBoundaryLines_through`: general-position
  transfer, `≤ C.card` cardinality bound, and existence of two distinct boundary lines through
  every point of a planar convex-position set `C` with `3 ≤ C.card`.

## References

* M. de Berg, O. Cheong, M. van Kreveld, and M. Overmars, *Computational Geometry: Algorithms and
  Applications*, 3rd ed., Springer, 2008, ISBN 978-3-540-77973-5 (Chapters 1–2).
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics **212**, Springer,
  2002, ISBN 978-0-387-95373-1 (Chapter 1).
* Guilherme D. da Fonseca, Yan Gerard, Bastien Rivier, *On the Longest Flip Sequence to Untangle
  Segments in the Plane*, arXiv:2210.12036 (2022) (source licensed under CC BY 4.0).

## Tags

computational geometry, point perturbation, general position, convex hull, supporting lines
-/

public section

open scoped Affine Sym2

namespace PaperLib.EuclideanGeometry

/-! ### Open stability of segment crossings and general-position point perturbations -/

/-- For any finite planar point set `P`, there exists a positive perturbation radius `ε > 0` such
that `ε`-balls around distinct points of `P` are disjoint and every proper segment crossing on `P`
persists for arbitrary endpoint perturbations within those `ε`-balls. -/
theorem exists_perturbation_radius_of_finite (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q →
        ∀ x y : EuclideanSpace ℝ (Fin 2), dist x p < ε → dist y q < ε → x ≠ y) ∧
      (∀ p₁ ∈ P, ∀ p₂ ∈ P, ∀ p₃ ∈ P, ∀ p₄ ∈ P,
        SegmentsCross s(p₁, p₃) s(p₂, p₄) →
        ∀ q₁ q₂ q₃ q₄ : EuclideanSpace ℝ (Fin 2),
          dist q₁ p₁ < ε → dist q₂ p₂ < ε → dist q₃ p₃ < ε → dist q₄ p₄ < ε →
          SegmentsCross s(q₁, q₃) s(q₂, q₄)) := by
  classical
  have hsep : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      ∀ x y : EuclideanSpace ℝ (Fin 2), dist x p < ε₁ → dist y q < ε₁ → x ≠ y := by
    let pairs := P.offDiag
    by_cases hne : pairs.Nonempty
    · obtain ⟨⟨p₀, q₀⟩, hpq₀, hmin⟩ :=
        pairs.exists_min_image (fun pq ↦ dist pq.1 pq.2) hne
      have hpq_ne : p₀ ≠ q₀ := (Finset.mem_offDiag.mp hpq₀).2.2
      have hd_pos : 0 < dist p₀ q₀ := dist_pos.mpr hpq_ne
      refine ⟨dist p₀ q₀ / 2, half_pos hd_pos, fun p hp q hq hpq x y hxp hyq hxy ↦ ?_⟩
      subst hxy
      have hle : dist p₀ q₀ ≤ dist p q := hmin (p, q) (Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩)
      have htri : dist p q ≤ dist x p + dist x q := by
        rw [dist_comm x p]
        exact dist_triangle p x q
      linarith
    · refine ⟨1, zero_lt_one, fun p hp q hq hpq _ _ _ _ _ ↦ ?_⟩
      exact hne ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩⟩
  let Q4 := ((P ×ˢ P) ×ˢ (P ×ˢ P)).filter fun t ↦
    SegmentsCross s(t.1.1, t.2.1) s(t.1.2, t.2.2)
  have hstab : ∀ t ∈ Q4, ∃ δ : ℝ, 0 < δ ∧
      ∀ q₁ q₂ q₃ q₄ : EuclideanSpace ℝ (Fin 2),
        dist q₁ t.1.1 < δ → dist q₂ t.1.2 < δ → dist q₃ t.2.1 < δ → dist q₄ t.2.2 < δ →
        SegmentsCross s(q₁, q₃) s(q₂, q₄) := by
    intro t ht
    have hcr : SegmentsCross s(t.1.1, t.2.1) s(t.1.2, t.2.2) := (Finset.mem_filter.mp ht).2
    let Φ : ((EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
        (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) → ℝ × ℝ :=
      fun z ↦
        (cross2D (z.2.1 - z.1.1) (z.1.2 - z.1.1) * cross2D (z.2.1 - z.1.1) (z.2.2 - z.1.1),
         cross2D (z.2.2 - z.1.2) (z.1.1 - z.1.2) * cross2D (z.2.2 - z.1.2) (z.2.1 - z.1.2))
    have hcont : Continuous Φ := by
      dsimp [Φ]
      fun_prop
    have hopen : IsOpen (Φ ⁻¹' (Set.Iio (0 : ℝ) ×ˢ Set.Iio (0 : ℝ))) :=
      (isOpen_Iio.prod isOpen_Iio).preimage hcont
    have ht_mem : t ∈ Φ ⁻¹' (Set.Iio (0 : ℝ) ×ˢ Set.Iio (0 : ℝ)) :=
      segmentsCross_mk_iff_cross2D.mp hcr
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen t ht_mem
    refine ⟨δ, hδ_pos, fun q₁ q₂ q₃ q₄ hd1 hd2 hd3 hd4 ↦ ?_⟩
    rw [segmentsCross_mk_iff_cross2D]
    have hdist : dist ((q₁, q₂), (q₃, q₄)) t < δ := by
      simp only [Prod.dist_eq, max_lt_iff]
      exact ⟨⟨hd1, hd2⟩, ⟨hd3, hd4⟩⟩
    exact hball hdist
  choose δf hδ_pos hδ_spec using fun t (ht : t ∈ Q4) ↦ hstab t ht
  obtain ⟨ε₁, hε₁_pos, hε₁_sep⟩ := hsep
  by_cases hQ4 : Q4.Nonempty
  · obtain ⟨t₀, _, hmin⟩ :=
      Q4.attach.exists_min_image (fun x ↦ δf x.val x.property) (Finset.attach_nonempty_iff.mpr hQ4)
    let ε := min ε₁ (δf t₀.val t₀.property)
    have hε_pos : 0 < ε := lt_min hε₁_pos (hδ_pos t₀.val t₀.property)
    refine ⟨ε, hε_pos, fun p hp q hq hpq x y hxp hyq ↦
      hε₁_sep p hp q hq hpq x y (hxp.trans_le (min_le_left _ _))
        (hyq.trans_le (min_le_left _ _)),
      fun p₁ hp₁ p₂ hp₂ p₃ hp₃ p₄ hp₄ hcr q₁ q₂ q₃ q₄ hd1 hd2 hd3 hd4 ↦ ?_⟩
    have ht_mem : ((p₁, p₂), (p₃, p₄)) ∈ Q4 :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hp₁, hp₂⟩,
        Finset.mem_product.mpr ⟨hp₃, hp₄⟩⟩, hcr⟩
    have hle : ε ≤ δf ((p₁, p₂), (p₃, p₄)) ht_mem :=
      (min_le_right _ _).trans (hmin ⟨((p₁, p₂), (p₃, p₄)), ht_mem⟩ (Finset.mem_attach _ _))
    exact hδ_spec ((p₁, p₂), (p₃, p₄)) ht_mem q₁ q₂ q₃ q₄
      (hd1.trans_le hle) (hd2.trans_le hle) (hd3.trans_le hle) (hd4.trans_le hle)
  · refine ⟨ε₁, hε₁_pos, hε₁_sep, fun p₁ hp₁ p₂ hp₂ p₃ hp₃ p₄ hp₄ hcr _ _ _ _ _ _ _ _ ↦ ?_⟩
    exfalso
    exact hQ4 ⟨((p₁, p₂), (p₃, p₄)),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hp₁, hp₂⟩,
        Finset.mem_product.mpr ⟨hp₃, hp₄⟩⟩, hcr⟩⟩

/-- At most two distinct real numbers can satisfy a nontrivial quadratic equation
`A * r ^ 2 + B * r + C = 0` with `(A, B) ≠ (0, 0)`. -/
private theorem quad_not_three_roots {A B C r₁ r₂ r₃ : ℝ}
    (hAB : A ≠ 0 ∨ B ≠ 0) (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃)
    (hr1 : A * r₁ ^ 2 + B * r₁ + C = 0)
    (hr2 : A * r₂ ^ 2 + B * r₂ + C = 0)
    (hr3 : A * r₃ ^ 2 + B * r₃ + C = 0) : False := by
  have hd12 : (r₁ - r₂) * (A * (r₁ + r₂) + B) = 0 := by linarith
  have hd23 : (r₂ - r₃) * (A * (r₂ + r₃) + B) = 0 := by linarith
  have hl12 : A * (r₁ + r₂) + B = 0 := (mul_eq_zero.mp hd12).resolve_left (sub_ne_zero.mpr h12)
  have hl23 : A * (r₂ + r₃) + B = 0 := (mul_eq_zero.mp hd23).resolve_left (sub_ne_zero.mpr h23)
  have hA_sub : A * (r₁ - r₃) = 0 := by linarith
  have hA0 : A = 0 := (mul_eq_zero.mp hA_sub).resolve_right (sub_ne_zero.mpr h13)
  have hB0 : B = 0 := by rw [hA0, zero_mul, zero_add] at hl12; exact hl12
  exact hAB.elim (fun h ↦ h hA0) (fun h ↦ h hB0)

/-- **General-Position Point-Splitting Perturbation**: given any finite index type `ι`, target
centers `c : ι → EuclideanSpace ℝ (Fin 2)`, and radius `ε > 0`, there exists an injective family
`f : ι → EuclideanSpace ℝ (Fin 2)` with `dist (f i) (c i) < ε` for all `i` whose image
`Set.range f` is in affine general position (`EuclideanSpace.InAffineGeneralPosition`). -/
theorem exists_generalPosition_lifts {ι : Type*} [Finite ι]
    (c : ι → EuclideanSpace ℝ (Fin 2)) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ι → EuclideanSpace ℝ (Fin 2),
      Function.Injective f ∧ (∀ i : ι, dist (f i) (c i) < ε) ∧
        EuclideanSpace.InAffineGeneralPosition (Set.range f) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  suffices hfin : ∀ (k : ℕ) (c₀ : Fin k → EuclideanSpace ℝ (Fin 2)),
      ∃ f₀ : Fin k → EuclideanSpace ℝ (Fin 2),
        Function.Injective f₀ ∧ (∀ i : Fin k, dist (f₀ i) (c₀ i) < ε) ∧
          EuclideanSpace.InAffineGeneralPosition (Set.range f₀) by
    let e := Fintype.equivFin ι
    obtain ⟨f₀, hinj, hdist, hgp⟩ := hfin (Fintype.card ι) (c ∘ e.symm)
    refine ⟨f₀ ∘ e, hinj.comp e.injective, fun i ↦ ?_, ?_⟩
    · simpa [Function.comp_apply] using hdist (e i)
    · have hrange : Set.range (f₀ ∘ e) = Set.range f₀ := e.surjective.range_comp f₀
      rwa [hrange]
  intro k
  induction k with
  | zero =>
    intro c₀
    refine ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, ?_⟩
    rw [inAffineGeneralPosition_fin_two_iff_cross2D_ne_zero]
    rintro _ ⟨i, _⟩
    exact i.elim0
  | succ k ih =>
    intro c₀
    obtain ⟨f₀, hinj₀, hdist₀, hgp₀⟩ := ih (fun i : Fin k ↦ c₀ i.castSucc)
    let clast := c₀ (Fin.last k)
    let η : ℝ := min (ε / 3) (1 / 2)
    have hη_pos : 0 < η := lt_min (by linarith) (by norm_num)
    let τ : ℕ → ℝ := fun m ↦ η / ((m : ℝ) + 2)
    let cand : ℕ → EuclideanSpace ℝ (Fin 2) := fun m ↦ clast + pt2 (τ m) ((τ m) ^ 2)
    have hτ_inj : Function.Injective τ := by
      intro m₁ m₂ hm
      dsimp [τ] at hm
      have hd1 : (0 : ℝ) < (m₁ : ℝ) + 2 := by positivity
      have hd2 : (0 : ℝ) < (m₂ : ℝ) + 2 := by positivity
      rw [div_eq_div_iff hd1.ne' hd2.ne'] at hm
      have hcast : (m₁ : ℝ) = (m₂ : ℝ) := by nlinarith
      exact Nat.cast_injective hcast
    have hcand_inj : Function.Injective cand := by
      intro m₁ m₂ hm
      have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hm
      simp only [cand, PiLp.add_apply, pt2_apply_zero] at h0
      exact hτ_inj (by linarith)
    have hcand_dist : ∀ m : ℕ, dist (cand m) clast < ε := by
      intro m
      have hτ_pos : 0 < τ m := by dsimp [τ]; positivity
      have hτ_lt : τ m < η := by
        dsimp [τ]
        rw [div_lt_iff₀ (by positivity)]
        have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith
      have hη_le1 : η ≤ ε / 3 := min_le_left _ _
      have hη_le2 : η ≤ 1 / 2 := min_le_right _ _
      have hd_sq : dist (cand m) clast ^ 2 < ε ^ 2 := by
        rw [dist_sq_eq]
        simp only [cand, PiLp.add_apply, pt2_apply_zero, pt2_apply_one, add_sub_cancel_left]
        have hτ2 : (τ m) ^ 2 < τ m := by nlinarith
        have hτ4 : (τ m) ^ 4 < (τ m) ^ 2 := by nlinarith
        nlinarith
      nlinarith [dist_nonneg (x := cand m) (y := clast)]
    let N : ℕ := k + 2 * (k * k)
    let U : Finset ℕ := Finset.range (N + 1)
    let badEq : Fin k → Finset ℕ := fun i ↦ U.filter fun m ↦ cand m = f₀ i
    have hcard_eq : ∀ i : Fin k, (badEq i).card ≤ 1 := by
      intro i
      refine Finset.card_le_one.mpr fun m₁ hm₁ m₂ hm₂ ↦ hcand_inj ?_
      rw [(Finset.mem_filter.mp hm₁).2, (Finset.mem_filter.mp hm₂).2]
    let badCol : Fin k × Fin k → Finset ℕ := fun ij ↦
      if ij.1 = ij.2 then ∅
      else U.filter fun m ↦ cross2D (f₀ ij.2 - f₀ ij.1) (cand m - f₀ ij.1) = 0
    have hcard_col : ∀ ij : Fin k × Fin k, (badCol ij).card ≤ 2 := by
      intro ⟨i, j⟩
      dsimp [badCol]
      split_ifs with hij
      · simp
      · by_contra hgt
        have h3 : 2 < (U.filter fun m ↦ cross2D (f₀ j - f₀ i) (cand m - f₀ i) = 0).card :=
          not_le.mp hgt
        obtain ⟨S3, hS3_sub, hS3_card⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt h3)
        rw [Finset.card_eq_three] at hS3_card
        rcases hS3_card with ⟨m₁, m₂, m₃, hm12, hm13, hm23, rfl⟩
        have hroot : ∀ m ∈ ({m₁, m₂, m₃} : Finset ℕ),
            (f₀ j 0 - f₀ i 0) * (τ m) ^ 2 + (-(f₀ j 1 - f₀ i 1)) * (τ m) +
              ((f₀ j 0 - f₀ i 0) * (clast 1 - f₀ i 1) -
                (f₀ j 1 - f₀ i 1) * (clast 0 - f₀ i 0)) = 0 := by
          intro m hm
          have hcr := (Finset.mem_filter.mp (hS3_sub hm)).2
          have hsplit : cand m - f₀ i = (clast - f₀ i) + pt2 (τ m) ((τ m) ^ 2) := by
            dsimp [cand]
            abel
          rw [hsplit, cross2D_add_right, ← pt2_eta (f₀ j - f₀ i),
            ← pt2_eta (clast - f₀ i), cross2D_pt2, cross2D_pt2] at hcr
          simp only [PiLp.sub_apply] at hcr
          linarith
        have hAB : f₀ j 0 - f₀ i 0 ≠ 0 ∨ -(f₀ j 1 - f₀ i 1) ≠ 0 := by
          by_contra hboth
          push Not at hboth
          apply hij
          apply hinj₀
          rw [ext_fin_two]
          exact ⟨by linarith, by linarith⟩
        exact quad_not_three_roots hAB (hτ_inj.ne hm12) (hτ_inj.ne hm13) (hτ_inj.ne hm23)
          (hroot m₁ (by simp)) (hroot m₂ (by simp)) (hroot m₃ (by simp))
    let allBad : Finset ℕ :=
      Finset.univ.biUnion badEq ∪ Finset.univ.biUnion badCol
    have hallBad_card : allBad.card < U.card := by
      have hc1 : (Finset.univ.biUnion badEq).card ≤ k := by
        calc (Finset.univ.biUnion badEq).card
            ≤ ∑ i : Fin k, (badEq i).card := Finset.card_biUnion_le
          _ ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum fun i _ ↦ hcard_eq i
          _ = k := by simp
      have hc2 : (Finset.univ.biUnion badCol).card ≤ 2 * (k * k) := by
        calc (Finset.univ.biUnion badCol).card
            ≤ ∑ ij : Fin k × Fin k, (badCol ij).card := Finset.card_biUnion_le
          _ ≤ ∑ _ij : Fin k × Fin k, 2 := Finset.sum_le_sum fun ij _ ↦ hcard_col ij
          _ = 2 * (k * k) := by simp [Nat.mul_comm]
      have hU : U.card = N + 1 := Finset.card_range (N + 1)
      calc allBad.card
          ≤ (Finset.univ.biUnion badEq).card + (Finset.univ.biUnion badCol).card :=
            Finset.card_union_le _ _
        _ ≤ k + 2 * (k * k) := Nat.add_le_add hc1 hc2
        _ < N + 1 := Nat.lt_succ_self N
        _ = U.card := hU.symm
    obtain ⟨m₀, hm₀U, hm₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hallBad_card
    let y := cand m₀
    have hy_not_eq : ∀ i : Fin k, y ≠ f₀ i := by
      intro i hyi
      apply hm₀_not
      simp only [allBad, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact Or.inl ⟨i, Finset.mem_filter.mpr ⟨hm₀U, hyi⟩⟩
    have hy_not_col : ∀ i j : Fin k, i ≠ j → cross2D (f₀ j - f₀ i) (y - f₀ i) ≠ 0 := by
      intro i j hij hcr
      apply hm₀_not
      simp only [allBad, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
      refine Or.inr ⟨(i, j), ?_⟩
      simp only [badCol, hij, ↓reduceIte, Finset.mem_filter]
      exact ⟨hm₀U, hcr⟩
    let f : Fin (k + 1) → EuclideanSpace ℝ (Fin 2) := Fin.snoc f₀ y
    have hf_inj : Function.Injective f := by
      intro a b hab
      by_cases ha : a = Fin.last k
      · subst ha
        by_cases hb : b = Fin.last k
        · exact hb.symm
        · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hb
          simp only [f, Fin.snoc_last, Fin.snoc_castSucc] at hab
          exact absurd hab (hy_not_eq j)
      · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr ha
        by_cases hb : b = Fin.last k
        · subst hb
          simp only [f, Fin.snoc_last, Fin.snoc_castSucc] at hab
          exact absurd hab.symm (hy_not_eq i)
        · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hb
          simp only [f, Fin.snoc_castSucc] at hab
          exact congrArg Fin.castSucc (hinj₀ hab)
    have hf_dist : ∀ a : Fin (k + 1), dist (f a) (c₀ a) < ε := by
      refine Fin.lastCases ?_ (fun i ↦ ?_)
      · simpa [f, Fin.snoc_last] using hcand_dist m₀
      · simpa [f, Fin.snoc_castSucc] using hdist₀ i
    have hf_gp : EuclideanSpace.InAffineGeneralPosition (Set.range f) := by
      have hgp₀_cr := (inAffineGeneralPosition_fin_two_iff_cross2D_ne_zero (Set.range f₀)).mp hgp₀
      rw [inAffineGeneralPosition_fin_two_iff_cross2D_ne_zero]
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _ ⟨d, rfl⟩ hab had hbd
      have ha_ne_b : a ≠ b := fun h ↦ hab (congrArg f h)
      have ha_ne_d : a ≠ d := fun h ↦ had (congrArg f h)
      have hb_ne_d : b ≠ d := fun h ↦ hbd (congrArg f h)
      by_cases ha : a = Fin.last k
      · subst ha
        rcases Fin.exists_castSucc_eq.mpr ha_ne_b.symm with ⟨ib, rfl⟩
        rcases Fin.exists_castSucc_eq.mpr ha_ne_d.symm with ⟨id, rfl⟩
        have hib_id : ib ≠ id := fun h ↦ hb_ne_d (congrArg Fin.castSucc h)
        simp only [f, Fin.snoc_last, Fin.snoc_castSucc]
        intro hcr
        apply hy_not_col ib id hib_id
        rw [cross2D_sub_cycle y (f₀ ib) (f₀ id)] at hcr
        exact hcr
      · obtain ⟨ia, rfl⟩ := Fin.exists_castSucc_eq.mpr ha
        by_cases hb : b = Fin.last k
        · subst hb
          rcases Fin.exists_castSucc_eq.mpr hb_ne_d.symm with ⟨id, rfl⟩
          have hia_id : ia ≠ id := fun h ↦ ha_ne_d (congrArg Fin.castSucc h)
          simp only [f, Fin.snoc_last, Fin.snoc_castSucc]
          intro hcr
          apply hy_not_col ia id hia_id
          rw [cross2D_anticomm] at hcr
          linarith
        · obtain ⟨ib, rfl⟩ := Fin.exists_castSucc_eq.mpr hb
          by_cases hd : d = Fin.last k
          · subst hd
            have hia_ib : ia ≠ ib := fun h ↦ ha_ne_b (congrArg Fin.castSucc h)
            simp only [f, Fin.snoc_last, Fin.snoc_castSucc]
            exact hy_not_col ia ib hia_ib
          · obtain ⟨id, rfl⟩ := Fin.exists_castSucc_eq.mpr hd
            simp only [f, Fin.snoc_castSucc] at hab had hbd ⊢
            exact hgp₀_cr (f₀ ia) ⟨ia, rfl⟩ (f₀ ib) ⟨ib, rfl⟩ (f₀ id) ⟨id, rfl⟩ hab had hbd
    exact ⟨f, hf_inj, hf_dist, hf_gp⟩

/-! ### Supporting boundary lines of planar point sets in convex position -/

/-- A directed pair `(u, v)` of distinct points in a finite planar set `C` is a positively
oriented convex-hull boundary pair if every remaining point `c ∈ C \ {u, v}` lies strictly in the
open positive half-plane `0 < cross2D (v - u) (c - u)`. -/
def IsConvexHullBoundaryPair (C : Finset (EuclideanSpace ℝ (Fin 2)))
    (u v : EuclideanSpace ℝ (Fin 2)) : Prop :=
  u ∈ C ∧ v ∈ C ∧ u ≠ v ∧ ∀ c ∈ C, c ≠ u → c ≠ v → 0 < cross2D (v - u) (c - u)

/-- Unfolding characterization of `IsConvexHullBoundaryPair C u v`. -/
theorem isConvexHullBoundaryPair_iff {C : Finset (EuclideanSpace ℝ (Fin 2))}
    {u v : EuclideanSpace ℝ (Fin 2)} :
    IsConvexHullBoundaryPair C u v ↔
      u ∈ C ∧ v ∈ C ∧ u ≠ v ∧ ∀ c ∈ C, c ≠ u → c ≠ v → 0 < cross2D (v - u) (c - u) :=
  Iff.rfl

/-- Finite set of affine boundary lines of `convexHull ℝ (C : Set _)` for a finite planar point set
`C` (empty when `C.card < 3`, and spanned by `IsConvexHullBoundaryPair C` when `3 ≤ C.card`). -/
noncomputable def convexHullBoundaryLines (C : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact if 3 ≤ C.card then
    ((C ×ˢ C).filter fun uv ↦ IsConvexHullBoundaryPair C uv.1 uv.2).image
      fun uv ↦ line[ℝ, uv.1, uv.2]
  else ∅

/-- When `C.card < 3`, `convexHullBoundaryLines C` is empty. -/
theorem convexHullBoundaryLines_eq_empty_of_lt {C : Finset (EuclideanSpace ℝ (Fin 2))}
    (hcard : C.card < 3) :
    convexHullBoundaryLines C = ∅ := by
  unfold convexHullBoundaryLines
  have hnot : ¬ 3 ≤ C.card := not_le.mpr hcard
  simp [hnot]

/-- Membership characterization for `convexHullBoundaryLines C` when `3 ≤ C.card`. -/
theorem mem_convexHullBoundaryLines_iff {C : Finset (EuclideanSpace ℝ (Fin 2))}
    (hcard : 3 ≤ C.card) {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} :
    ℓ ∈ convexHullBoundaryLines C ↔
      ∃ u v : EuclideanSpace ℝ (Fin 2), IsConvexHullBoundaryPair C u v ∧ ℓ = line[ℝ, u, v] := by
  classical
  unfold convexHullBoundaryLines
  simp only [hcard, ↓reduceIte, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨u, v⟩, ⟨_, hbnd⟩, hℓ⟩
    exact ⟨u, v, hbnd, hℓ.symm⟩
  · rintro ⟨u, v, hbnd, rfl⟩
    exact ⟨(u, v), ⟨⟨hbnd.1, hbnd.2.1⟩, hbnd⟩, rfl⟩

/-- At most one outgoing vertex `v ∈ C` can form a positively oriented convex-hull boundary pair
`(u, v)` from a given vertex `u ∈ C`. -/
private theorem isConvexHullBoundaryPair_unique_right {C : Finset (EuclideanSpace ℝ (Fin 2))}
    {u v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (h1 : IsConvexHullBoundaryPair C u v₁) (h2 : IsConvexHullBoundaryPair C u v₂) :
    v₁ = v₂ := by
  by_contra hne
  have hpos1 : 0 < cross2D (v₁ - u) (v₂ - u) := h1.2.2.2 v₂ h2.2.1 h2.2.2.1.symm (Ne.symm hne)
  have hpos2 : 0 < cross2D (v₂ - u) (v₁ - u) := h2.2.2.2 v₁ h1.2.1 h1.2.2.1.symm hne
  rw [cross2D_anticomm] at hpos2
  linarith

/-- Every planar point set `C` in convex position (`_root_.EuclideanGeometry.IsInConvexPosition C`)
is also in affine general position (`EuclideanSpace.InAffineGeneralPosition (C : Set _)`). -/
theorem isInConvexPosition_inAffineGeneralPosition
    {C : Finset (EuclideanSpace ℝ (Fin 2))}
    (hconv : _root_.EuclideanGeometry.IsInConvexPosition C) :
    EuclideanSpace.InAffineGeneralPosition (C : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [inAffineGeneralPosition_fin_two_iff_cross2D_ne_zero]
  intro p hp q hq r hr hpq hpr hqr hcr
  have hr_line : r ∈ line[ℝ, p, q] := (mem_line_iff_cross2D_eq_zero hpq).mpr hcr
  rw [← vsub_vadd r p, vadd_left_mem_affineSpan_pair] at hr_line
  simp only [vsub_eq_sub] at hr_line
  rcases hr_line with ⟨t, ht⟩
  have hr_eq : r = (1 - t) • p + t • q := by
    calc r = (r - p) + p := (sub_add_cancel r p).symm
      _ = t • (q - p) + p := by rw [← ht]
      _ = (1 - t) • p + t • q := by
          ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have ht0 : t ≠ 0 := by rintro rfl; apply hpr; simp [hr_eq]
  have ht1 : t ≠ 1 := by rintro rfl; apply hqr; simp [hr_eq]
  have hnotMem := _root_.EuclideanGeometry.isInConvexPosition_iff.mp hconv
  rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
  · have hp_seg : p ∈ segment ℝ r q := by
      rw [segment_eq_image]
      refine ⟨-t / (1 - t), ⟨div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
      have hden : 1 - t ≠ 0 := by linarith
      rw [hr_eq]
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hden]
      ring
    have hr_sdiff : r ∈ (C : Set (EuclideanSpace ℝ (Fin 2))) \ {p} := ⟨hr, hpr.symm⟩
    have hq_sdiff : q ∈ (C : Set (EuclideanSpace ℝ (Fin 2))) \ {p} := ⟨hq, hpq.symm⟩
    exact hnotMem p hp (segment_subset_convexHull hr_sdiff hq_sdiff hp_seg)
  · rcases lt_or_gt_of_ne ht1 with ht_lt1 | ht_gt1
    · have hr_seg : r ∈ segment ℝ p q := by
        rw [segment_eq_image]
        exact ⟨t, ⟨ht_pos.le, ht_lt1.le⟩, hr_eq.symm⟩
      have hp_sdiff : p ∈ (C : Set (EuclideanSpace ℝ (Fin 2))) \ {r} := ⟨hp, hpr⟩
      have hq_sdiff : q ∈ (C : Set (EuclideanSpace ℝ (Fin 2))) \ {r} := ⟨hq, hqr⟩
      exact hnotMem r hr (segment_subset_convexHull hp_sdiff hq_sdiff hr_seg)
    · have hq_seg : q ∈ segment ℝ p r := by
        rw [segment_eq_image]
        refine ⟨1 / t, ⟨div_nonneg zero_le_one ht_pos.le,
          (div_le_one ht_pos).mpr ht_gt1.le⟩, ?_⟩
        have ht_ne : t ≠ 0 := ht_pos.ne'
        rw [hr_eq]
        ext i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [ht_ne]
        ring
      have hp_sdiff : p ∈ (C : Set (EuclideanSpace ℝ (Fin 2))) \ {q} := ⟨hp, hpq⟩
      have hr_sdiff : r ∈ (C : Set (EuclideanSpace ℝ (Fin 2))) \ {q} := ⟨hr, hqr.symm⟩
      exact hnotMem q hq (segment_subset_convexHull hp_sdiff hr_sdiff hq_seg)

/-- The number of convex-hull boundary lines of any finite planar point set `C` is at most
`C.card`. -/
theorem card_convexHullBoundaryLines_le (C : Finset (EuclideanSpace ℝ (Fin 2))) :
    (convexHullBoundaryLines C).card ≤ C.card := by
  classical
  unfold convexHullBoundaryLines
  split_ifs with hcard
  · let B := (C ×ˢ C).filter fun uv ↦ IsConvexHullBoundaryPair C uv.1 uv.2
    have hB_le : B.card ≤ C.card := by
      have hinj :
          Set.InjOn Prod.fst (B : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) := by
        rintro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 (rfl : u₁ = u₂)
        have hb1 := (Finset.mem_filter.mp h1).2
        have hb2 := (Finset.mem_filter.mp h2).2
        exact Prod.ext rfl (isConvexHullBoundaryPair_unique_right hb1 hb2)
      have hsub : B.image Prod.fst ⊆ C := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨⟨u', v'⟩, huv, rfl⟩
        exact (Finset.mem_filter.mp huv).2.1
      calc B.card = (B.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ C.card := Finset.card_le_card hsub
    exact Finset.card_image_le.trans hB_le
  · simp

/-- For a finite planar point set `C` in convex position with `3 ≤ C.card`, every vertex `q ∈ C`
lies on two distinct boundary lines in `convexHullBoundaryLines C`. -/
theorem exists_two_convexHullBoundaryLines_through
    {C : Finset (EuclideanSpace ℝ (Fin 2))}
    (hconv : _root_.EuclideanGeometry.IsInConvexPosition C) (hcard : 3 ≤ C.card)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ C) :
    ∃ ℓ₁ ∈ convexHullBoundaryLines C, ∃ ℓ₂ ∈ convexHullBoundaryLines C,
      ℓ₁ ≠ ℓ₂ ∧ q ∈ ℓ₁ ∧ q ∈ ℓ₂ := by
  classical
  have hgp := isInConvexPosition_inAffineGeneralPosition hconv
  have hgp_cr := (inAffineGeneralPosition_fin_two_iff_cross2D_ne_zero (C : Set _)).mp hgp
  let C' : Finset (EuclideanSpace ℝ (Fin 2)) := C.erase q
  have hC'_card : 2 ≤ C'.card := by
    rw [Finset.card_erase_of_mem hq]
    omega
  have hC'_coe : (C' : Set (EuclideanSpace ℝ (Fin 2))) = (C : Set _) \ {q} :=
    Finset.coe_erase q C
  have hq_not_ch : q ∉ convexHull ℝ (C' : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [hC'_coe]
    exact _root_.EuclideanGeometry.isInConvexPosition_iff.mp hconv q hq
  have hclosed : IsClosed (convexHull ℝ (C' : Set (EuclideanSpace ℝ (Fin 2)))) :=
    C'.finite_toSet.isClosed_convexHull ℝ
  obtain ⟨φ, u₀, hφq, hφ_rest⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hclosed hq_not_ch
  let nφ : EuclideanSpace ℝ (Fin 2) := pt2 (φ (pt2 0 1)) (-φ (pt2 1 0))
  have hφ_eq : ∀ w : EuclideanSpace ℝ (Fin 2), φ w = cross2D nφ w := by
    intro w
    conv_lhs => rw [eq_coord_smul_pt2 w]
    rw [map_add, map_smul, map_smul, ← pt2_eta w]
    simp only [nφ, cross2D_pt2, pt2_apply_zero, pt2_apply_one, smul_eq_mul]
    ring
  have hpos_C' : ∀ c ∈ C', 0 < cross2D nφ (c - q) := by
    intro c hc
    have hc_ch : c ∈ convexHull ℝ (C' : Set (EuclideanSpace ℝ (Fin 2))) :=
      subset_convexHull ℝ _ hc
    have hlt : φ q < φ c := hφq.trans (hφ_rest c hc_ch)
    have hsub : φ (c - q) = cross2D nφ (c - q) := hφ_eq (c - q)
    rw [map_sub] at hsub
    linarith
  have hnφ_sq : 0 < nφ 0 ^ 2 + nφ 1 ^ 2 := by
    obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (by omega : 0 < C'.card)
    have hp := hpos_C' c₀ hc₀
    by_contra hle
    have h0 : nφ 0 = 0 := by nlinarith [sq_nonneg (nφ 0), sq_nonneg (nφ 1)]
    have h1 : nφ 1 = 0 := by nlinarith [sq_nonneg (nφ 0), sq_nonneg (nφ 1)]
    have hn0 : nφ = 0 := ext_fin_two.mpr ⟨h0, h1⟩
    rw [hn0, cross2D_zero_left] at hp
    exact lt_irrefl 0 hp
  let score : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun c ↦ (nφ 0 * (c 0 - q 0) + nφ 1 * (c 1 - q 1)) / cross2D nφ (c - q)
  have hscore_iff : ∀ c₁ ∈ C', ∀ c₂ ∈ C',
      score c₂ < score c₁ ↔ 0 < cross2D (c₁ - q) (c₂ - q) := by
    intro c₁ hc₁ c₂ hc₂
    have hd1 : 0 < cross2D nφ (c₁ - q) := hpos_C' c₁ hc₁
    have hd2 : 0 < cross2D nφ (c₂ - q) := hpos_C' c₂ hc₂
    dsimp [score]
    rw [div_lt_div_iff₀ hd2 hd1]
    have hid := norm_sq_mul_cross2D_eq nφ (c₁ - q) (c₂ - q)
    simp only [PiLp.sub_apply] at hid
    constructor
    · intro hlt
      have hmul : 0 < (nφ 0 ^ 2 + nφ 1 ^ 2) * cross2D (c₁ - q) (c₂ - q) := by linarith
      exact (mul_pos_iff_of_pos_left hnφ_sq).mp hmul
    · intro hcr
      have hmul : 0 < (nφ 0 ^ 2 + nφ 1 ^ 2) * cross2D (c₁ - q) (c₂ - q) :=
        mul_pos hnφ_sq hcr
      linarith
  have hC'_ne : C'.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨vMax, hvMax_mem, hvMax⟩ := C'.exists_max_image score hC'_ne
  obtain ⟨vMin, hvMin_mem, hvMin⟩ := C'.exists_min_image score hC'_ne
  have hvMax_C : vMax ∈ C := Finset.mem_of_mem_erase hvMax_mem
  have hvMax_ne_q : vMax ≠ q := Finset.ne_of_mem_erase hvMax_mem
  have hvMin_C : vMin ∈ C := Finset.mem_of_mem_erase hvMin_mem
  have hvMin_ne_q : vMin ≠ q := Finset.ne_of_mem_erase hvMin_mem
  have hvMax_ne_vMin : vMax ≠ vMin := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < C'.card)
    intro heq
    have ha_le : score a ≤ score vMax := hvMax a ha
    have ha_ge : score vMin ≤ score a := hvMin a ha
    have hb_le : score b ≤ score vMax := hvMax b hb
    have hb_ge : score vMin ≤ score b := hvMin b hb
    rw [← heq] at ha_ge hb_ge
    have hscore_eq : score a = score b := by linarith
    rcases lt_trichotomy (score b) (score a) with hlt | heq' | hgt
    · exact absurd hscore_eq hlt.ne'
    · have hnot1 : ¬ 0 < cross2D (a - q) (b - q) :=
        fun hp ↦ (lt_irrefl (score a)) (heq' ▸ (hscore_iff a ha b hb).mpr hp)
      have hnot2 : ¬ 0 < cross2D (b - q) (a - q) :=
        fun hp ↦ (lt_irrefl (score a)) (heq' ▸ (hscore_iff b hb a ha).mpr hp)
      rw [cross2D_anticomm] at hnot2
      have hzero : cross2D (a - q) (b - q) = 0 := by linarith
      exact hgp_cr q hq a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
        (Finset.ne_of_mem_erase ha).symm (Finset.ne_of_mem_erase hb).symm hab hzero
    · exact absurd hscore_eq hgt.ne
  have hbnd1 : IsConvexHullBoundaryPair C q vMax := by
    refine ⟨hq, hvMax_C, hvMax_ne_q.symm, fun c hc hcq hcv ↦ ?_⟩
    have hc' : c ∈ C' := Finset.mem_erase.mpr ⟨hcq, hc⟩
    have hle : score c ≤ score vMax := hvMax c hc'
    have hne_sc : score c ≠ score vMax := by
      intro heq
      have hnot1 : ¬ 0 < cross2D (vMax - q) (c - q) :=
        fun hp ↦ (lt_irrefl (score c)) (heq ▸ (hscore_iff vMax hvMax_mem c hc').mpr hp)
      have hnot2 : ¬ 0 < cross2D (c - q) (vMax - q) :=
        fun hp ↦ (lt_irrefl (score c)) (heq ▸ (hscore_iff c hc' vMax hvMax_mem).mpr hp)
      rw [cross2D_anticomm] at hnot2
      exact hgp_cr q hq vMax hvMax_C c hc hvMax_ne_q.symm hcq.symm hcv.symm (by linarith)
    exact (hscore_iff vMax hvMax_mem c hc').mp (lt_of_le_of_ne hle hne_sc)
  have hbnd2 : IsConvexHullBoundaryPair C vMin q := by
    refine ⟨hvMin_C, hq, hvMin_ne_q, fun c hc hcv hcq ↦ ?_⟩
    have hc' : c ∈ C' := Finset.mem_erase.mpr ⟨hcq, hc⟩
    have hle : score vMin ≤ score c := hvMin c hc'
    have hne_sc : score vMin ≠ score c := by
      intro heq
      have hnot1 : ¬ 0 < cross2D (c - q) (vMin - q) :=
        fun hp ↦ (lt_irrefl (score vMin)) (heq ▸ (hscore_iff c hc' vMin hvMin_mem).mpr hp)
      have hnot2 : ¬ 0 < cross2D (vMin - q) (c - q) :=
        fun hp ↦ (lt_irrefl (score vMin)) (heq ▸ (hscore_iff vMin hvMin_mem c hc').mpr hp)
      rw [cross2D_anticomm (c - q) (vMin - q)] at hnot1
      exact hgp_cr q hq vMin hvMin_C c hc hvMin_ne_q.symm hcq.symm hcv.symm (by linarith)
    have hpos : 0 < cross2D (c - q) (vMin - q) :=
      (hscore_iff c hc' vMin hvMin_mem).mp (lt_of_le_of_ne hle hne_sc)
    have hid : cross2D (q - vMin) (c - vMin) = cross2D (c - q) (vMin - q) := by
      rw [cross2D_sub_cycle vMin q c, cross2D_sub_cycle q c vMin]
    rwa [hid]
  have hℓ1_mem : line[ℝ, q, vMax] ∈ convexHullBoundaryLines C :=
    (mem_convexHullBoundaryLines_iff hcard).mpr ⟨q, vMax, hbnd1, rfl⟩
  have hℓ2_mem : line[ℝ, vMin, q] ∈ convexHullBoundaryLines C :=
    (mem_convexHullBoundaryLines_iff hcard).mpr ⟨vMin, q, hbnd2, rfl⟩
  have hℓ_ne : line[ℝ, q, vMax] ≠ line[ℝ, vMin, q] := by
    intro heq
    have hpair := (line_eq_line_iff_pair_eq_of_inAffineGeneralPosition hgp
      hq hvMax_C hvMin_C hq hvMax_ne_q.symm hvMin_ne_q).mp heq
    rw [Sym2.eq_iff] at hpair
    rcases hpair with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hvMin_ne_q h1.symm
    · exact hvMax_ne_vMin h2
  exact ⟨line[ℝ, q, vMax], hℓ1_mem, line[ℝ, vMin, q], hℓ2_mem, hℓ_ne,
    left_mem_affineSpan_pair ℝ q vMax, right_mem_affineSpan_pair ℝ vMin q⟩

/-! ### Private sanity witnesses -/

private example :
    IsConvexHullBoundaryPair {pt2 0 0, pt2 1 0, pt2 0 1} (pt2 0 0) (pt2 1 0) := by
  refine ⟨by simp, by simp, ?_, fun c hc hc0 hc1 ↦ ?_⟩
  · intro h; have := congrArg (fun p ↦ p 0) h; norm_num at this
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · exact absurd rfl hc0
    · exact absurd rfl hc1
    · simp only [sub_pt2, cross2D_pt2]
      norm_num

end PaperLib.EuclideanGeometry
