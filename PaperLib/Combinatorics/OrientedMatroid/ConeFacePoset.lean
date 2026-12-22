module

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Sign.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import PaperLib.Analysis.PolyhedralBanach.FacePoly
import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Data.SignType.Basic

/-!
# Chirotope Sign Invariance of Cones, Sliced Polytopes, and Face Posets

This module establishes the chirotope (maximal-minor sign) invariance of strict cone feasibility,
polyhedral cone face posets, sliced polyhedron face posets, and affine dimension of polytopes
under face-lattice order isomorphism:

- **Strict cone feasibility (`cone_strict_feasibility_of_sign_det_eq`)**: over any linearly
  ordered field `K`, if `A, A' : Matrix m n K` have full column rank and identical `n × n` minor
  signs `SignType.sign (A.submatrix I id).det`, then strict feasibility with zero locus `Z` and
  target row `s` is invariant.
- **Cone and sliced-polyhedron face posets (`coneFaceOrderIso`,
  `slicedPolyhedronFaceOrderIso`)**: over `ℝ`, identical maximal-minor signs
  induce canonical order isomorphisms between the face lattices of `{x | ∀ r, 0 ≤ (A *ᵥ x) r}`
  and of `slicedPolyhedron A L = {x | (∀ r, 0 ≤ (A *ᵥ x) r) ∧ L x = 1}`.
- **Affine dimension invariance (`affineDim_eq_of_face_orderIso`,
  `Convex.CombinatoriallyEquivalent.affineDim_eq`)**: face-poset order isomorphisms between
  nonempty convex polytopes preserve `Convex.affineDim`.
- **Concrete witnesses**: positive `3 × 2` witnesses with identical minor signs and distinct
  cones/polytopes, plus single-minor sharpness witnesses separating strict feasibility, cone face
  posets, and sliced-polytope affine dimension.

## References

* Jan Draisma, Linda Hoyer, Irem Portakal, *On the dimensions of correlated equilibrium
  polytopes of generic games*, arXiv:2608.04924 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace OrientedMatroid

/-! ### 1. Maximal-Minor Sign Invariance of Strict Cone Feasibility -/

section ConeFeasibility

private lemma submatrix_det_ne_zero_transfer {K m n : Type*} [Field K] [LinearOrder K]
    [Fintype n] [DecidableEq n] {A A' : Matrix m n K}
    (hfull : ∃ I₀ : n → m, (A.submatrix I₀ id).det ≠ 0)
    (hsign : ∀ I : n → m,
      SignType.sign (A.submatrix I id).det = SignType.sign (A'.submatrix I id).det) :
    ∃ I₀ : n → m, (A'.submatrix I₀ id).det ≠ 0 := by
  obtain ⟨I₀, hI₀⟩ := hfull
  exact ⟨I₀, fun h0 ↦ hI₀ (sign_eq_zero_iff.mp (by rw [hsign I₀, h0, sign_zero]))⟩

private lemma mulVec_eq_zero_of_det_ne_zero {K n : Type*} [Field K] [Fintype n] [DecidableEq n]
    {M : Matrix n n K} (hdet : M.det ≠ 0) {x : n → K} (hx : M *ᵥ x = 0) : x = 0 := by
  have hadj := congrArg (M.adjugate *ᵥ ·) hx
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hadj
  exact (smul_eq_zero.mp hadj).resolve_left hdet

private lemma mulVec_eq_zero_of_submatrix_det_ne_zero {K m n : Type*} [Field K] [Fintype n]
    [DecidableEq n] {A : Matrix m n K} {I₀ : n → m} (hdet : (A.submatrix I₀ id).det ≠ 0)
    {x : n → K} (hx : A *ᵥ x = 0) : x = 0 :=
  mulVec_eq_zero_of_det_ne_zero hdet (by ext k; exact congrFun hx (I₀ k))

private lemma exists_minimal_farkas_dual {K m n : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype m] [Fintype n] (A' : Matrix m n K) (Z : Set m) (s : m)
    (hsZ : s ∉ Z)
    (hno : ∀ x' : n → K, (∀ r, 0 ≤ (A' *ᵥ x') r) → (∀ r ∈ Z, (A' *ᵥ x') r = 0) →
      (A' *ᵥ x') s ≤ 0) :
    ∃ (w_min : m → K) (S : Finset m),
      A'ᵀ *ᵥ w_min = 0 ∧ 0 < w_min s ∧ (∀ r ∉ Z, 0 ≤ w_min r) ∧ s ∈ S ∧
        (∀ r, r ∈ S ↔ w_min r ≠ 0) ∧
        (∀ v : m → K, (∀ r ∉ S, v r = 0) → A'ᵀ *ᵥ v = 0 → v s = 0 → v = 0) := by
  classical
  let B : Matrix (m ⊕ m) n K := Matrix.of fun i j ↦ match i with
    | Sum.inl r => -A' r j
    | Sum.inr r => if r ∈ Z then A' r j else 0
  have hB_inl (x' : n → K) (r : m) : (B *ᵥ x') (Sum.inl r) = -(A' *ᵥ x') r := by
    simp [B, Matrix.mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib]
  have hB_inr (x' : n → K) (r : m) :
      (B *ᵥ x') (Sum.inr r) = if r ∈ Z then (A' *ᵥ x') r else 0 := by
    by_cases hr : r ∈ Z <;> simp [B, Matrix.mulVec, dotProduct, hr]
  have hB_imp : ∀ x' : n → K, B *ᵥ x' ≤ 0 → (A' s) ⬝ᵥ x' ≤ 0 := fun x' hx' ↦
    hno x' (fun r ↦ neg_nonpos.mp (hB_inl x' r ▸ hx' (Sum.inl r))) fun r hr ↦
      le_antisymm (by have h := hx' (Sum.inr r); simpa [hB_inr x' r, hr] using h)
        (neg_nonpos.mp (hB_inl x' r ▸ hx' (Sum.inl r)))
  obtain ⟨u, hu_nn, hBu⟩ := (B.farkas_homogeneous (A' s)).mpr hB_imp
  let w : m → K := fun r ↦
    (u (Sum.inl r) - if r ∈ Z then u (Sum.inr r) else 0) + if r = s then 1 else 0
  have hw_init : A'ᵀ *ᵥ w = 0 ∧ 0 < w s ∧ ∀ r ∉ Z, 0 ≤ w r := by
    refine ⟨?_, ?_, ?_⟩
    · ext j
      have hj := congrFun hBu j
      rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] at hj
      have hAj : (A'ᵀ *ᵥ w) j = (∑ r : m, A' r j * u (Sum.inl r)) -
          (∑ r : m, if r ∈ Z then A' r j * u (Sum.inr r) else 0) + A' s j := by
        simp only [w, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_add, mul_sub,
          Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp only [B, Matrix.transpose_apply, Matrix.of_apply, neg_mul,
        Finset.sum_neg_distrib] at hj
      have hsum : (∑ r : m, (if r ∈ Z then A' r j else 0) * u (Sum.inr r)) =
          ∑ r : m, if r ∈ Z then A' r j * u (Sum.inr r) else 0 :=
        Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> simp
      rw [hsum] at hj
      rw [hAj, Pi.zero_apply]; linarith
    · have hs_nn : 0 ≤ u (Sum.inl s) := hu_nn (Sum.inl s)
      simp only [w, hsZ, ↓reduceIte, sub_zero]; linarith
    · intro r hrZ
      have hr_nn : 0 ≤ u (Sum.inl r) := hu_nn (Sum.inl r)
      simp only [w, hrZ, ↓reduceIte, sub_zero]; split_ifs <;> linarith
  let Wpred : (m → K) → Prop := fun y ↦ A'ᵀ *ᵥ y = 0 ∧ 0 < y s ∧ ∀ r ∉ Z, 0 ≤ y r
  let suppCard : (m → K) → ℕ := fun y ↦ (Finset.univ.filter fun r ↦ y r ≠ 0).card
  have hex_k : ∃ k : ℕ, ∃ y : m → K, Wpred y ∧ suppCard y = k := ⟨suppCard w, w, hw_init, rfl⟩
  let k₀ := Nat.find hex_k
  obtain ⟨w_min, ⟨hw_eq, hw_s, hw_nn⟩, hw_card⟩ := Nat.find_spec hex_k
  let S : Finset m := Finset.univ.filter fun r ↦ w_min r ≠ 0
  have hsS : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hw_s.ne'⟩
  have hS_iff : ∀ r, r ∈ S ↔ w_min r ≠ 0 := fun r ↦ by simp [S]
  refine ⟨w_min, S, hw_eq, hw_s, hw_nn, hsS, hS_iff, fun v hv_supp hv_eq hv_s ↦ ?_⟩
  by_contra hv_ne
  have hcard_lt : ∀ w' : m → K, Wpred w' → (∀ r ∉ S, w' r = 0) →
      (∃ r₀ ∈ S, w' r₀ = 0) → False := fun w' hw' hw'_supp ⟨r₀, hr₀S, hr₀0⟩ ↦ by
    have hss : (Finset.univ.filter fun r ↦ w' r ≠ 0) ⊂ S := Finset.ssubset_iff_of_subset
      (fun r hr ↦ by by_contra hrS; exact (Finset.mem_filter.mp hr).2 (hw'_supp r hrS)) |>.mpr
      ⟨r₀, hr₀S, fun hmem ↦ (Finset.mem_filter.mp hmem).2 hr₀0⟩
    exact Nat.find_min hex_k (by
      change _ < k₀; dsimp [k₀]; rw [← hw_card]; exact Finset.card_lt_card hss) ⟨w', hw', rfl⟩
  by_cases hSZ : ∀ r ∈ S, r ∉ Z → v r = 0
  · have hv_nZ : ∀ r ∉ Z, v r = 0 := fun r hrZ ↦
      if hrS : r ∈ S then hSZ r hrS hrZ else hv_supp r hrS
    obtain ⟨r₀, hr₀⟩ : ∃ r₀, v r₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hv_ne (funext hall)
    have hr₀S : r₀ ∈ S := by by_contra hnot; exact hr₀ (hv_supp r₀ hnot)
    let w' : m → K := w_min - (w_min r₀ / v r₀) • v
    refine hcard_lt w'
      ⟨by simp [w', Matrix.mulVec_sub, Matrix.mulVec_smul, hw_eq, hv_eq],
       by simp [w', hv_s, hw_s],
       fun r hrZ ↦ by simp [w', hv_nZ r hrZ, hw_nn r hrZ]⟩
      (fun r hrS ↦ by
        have hwr0 : w_min r = 0 := not_ne_iff.mp fun hne ↦ hrS ((hS_iff r).mpr hne)
        simp [w', hwr0, hv_supp r hrS])
      ⟨r₀, hr₀S, by simp [w', div_mul_cancel₀ _ hr₀]⟩
  · push Not at hSZ
    obtain ⟨r₁, hr₁S, hr₁Z, hr₁_ne⟩ := hSZ
    obtain ⟨v', hv'_supp, hv'_eq, hv'_s, hr₁_pos⟩ :
        ∃ v' : m → K, (∀ r ∉ S, v' r = 0) ∧ A'ᵀ *ᵥ v' = 0 ∧ v' s = 0 ∧ 0 < v' r₁ := by
      rcases lt_or_gt_of_ne hr₁_ne with hlt | hgt
      · exact ⟨-v, fun r hr ↦ by simp [hv_supp r hr],
          by simp [Matrix.mulVec_neg, hv_eq], by simp [hv_s], neg_pos.mpr hlt⟩
      · exact ⟨v, hv_supp, hv_eq, hv_s, hgt⟩
    obtain ⟨r₀, hr₀T, hr₀_min⟩ := Finset.exists_min_image
      (S.filter fun r ↦ r ∉ Z ∧ 0 < v' r) (fun r ↦ w_min r / v' r)
      ⟨r₁, Finset.mem_filter.mpr ⟨hr₁S, hr₁Z, hr₁_pos⟩⟩
    have hr₀S : r₀ ∈ S := (Finset.mem_filter.mp hr₀T).1
    have hr₀_pos : 0 < v' r₀ := (Finset.mem_filter.mp hr₀T).2.2
    have ht_pos : 0 < w_min r₀ / v' r₀ := div_pos
      (lt_of_le_of_ne (hw_nn r₀ (Finset.mem_filter.mp hr₀T).2.1) ((hS_iff r₀).mp hr₀S).symm)
      hr₀_pos
    let t : K := w_min r₀ / v' r₀
    let w' : m → K := w_min - t • v'
    refine hcard_lt w'
      ⟨by simp [w', Matrix.mulVec_sub, Matrix.mulVec_smul, hw_eq, hv'_eq],
       by simp [w', hv'_s, hw_s], fun r hrZ ↦ ?_⟩
      (fun r hrS ↦ by
        have hwr0 : w_min r = 0 := not_ne_iff.mp fun hne ↦ hrS ((hS_iff r).mpr hne)
        simp [w', hwr0, hv'_supp r hrS])
      ⟨r₀, hr₀S, by simp [w', t, div_mul_cancel₀ _ hr₀_pos.ne']⟩
    by_cases hrS : r ∈ S
    · by_cases hvr : 0 < v' r
      · have hmul := (le_div_iff₀ hvr).mp
          (hr₀_min r (Finset.mem_filter.mpr ⟨hrS, hrZ, hvr⟩))
        change 0 ≤ w_min r - t * v' r; linarith
      · have hvle : v' r ≤ 0 := not_lt.mp hvr
        change 0 ≤ w_min r - t * v' r; nlinarith [hw_nn r hrZ, ht_pos]
    · have hwr0 : w_min r = 0 := not_ne_iff.mp fun hne ↦ hrS ((hS_iff r).mpr hne)
      simp [w', hwr0, hv'_supp r hrS]

private lemma extend_rows_to_submatrix_basis {K m n : Type*} [Field K] [Finite m] [Fintype n]
    [DecidableEq n] (A' : Matrix m n K) (hfull' : ∃ I₀ : n → m, (A'.submatrix I₀ id).det ≠ 0)
    (S' : Finset m) (hS'_li : LinearIndepOn K A'.row (S' : Set m)) :
    ∃ I : n → m, Function.Injective I ∧ (∀ r ∈ S', ∃ k : n, I k = r) ∧
      (A'.submatrix I id).det ≠ 0 := by
  classical
  have : Fintype m := Fintype.ofFinite m
  obtain ⟨B, -, hS'B, hB_span_range, hB_li⟩ :=
    exists_linearIndepOn_extension hS'_li (Set.subset_univ (S' : Set m))
  obtain ⟨I₀, hI₀_det⟩ := hfull'
  have hspan_top : Submodule.span K (Set.range A'.row) = ⊤ := by
    rw [eq_top_iff]; intro y _
    let M₀ : Matrix n n K := A'.submatrix I₀ id
    have hmul : M₀ᵀ *ᵥ (M₀ᵀ⁻¹ *ᵥ y) = y := by
      rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv M₀ᵀ (isUnit_iff_ne_zero.mpr (by rwa [Matrix.det_transpose])),
        Matrix.one_mulVec]
    have hy_eq : y = ∑ k : n, (M₀ᵀ⁻¹ *ᵥ y) k • A'.row (I₀ k) := by
      ext j
      simpa [M₀, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, mul_comm] using (congrFun hmul j).symm
    rw [hy_eq]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨I₀ k, rfl⟩)
  have hB_span : ⊤ ≤ Submodule.span K (Set.range (B.domRestrict A'.row)) := by
    have himg : Set.range (B.domRestrict A'.row) = A'.row '' B := by ext v; simp
    rw [himg, ← hspan_top, Submodule.span_le]
    rintro y ⟨r, rfl⟩; exact hB_span_range ⟨r, Set.mem_univ r, rfl⟩
  let bB : Module.Basis B K (n → K) := Module.Basis.mk hB_li.linearIndependent_restrict hB_span
  have hcard : Fintype.card n = Fintype.card B := by
    have h1 := Module.finrank_eq_card_basis bB; rwa [Module.finrank_pi] at h1
  let e : n ≃ B := Fintype.equivOfCardEq hcard
  let I : n → m := fun k ↦ (e k).val
  refine ⟨I, Subtype.val_injective.comp e.injective,
    fun r hr ↦ ⟨e.symm ⟨r, hS'B hr⟩, by simp [I]⟩, ?_⟩
  have hM'_li : LinearIndependent K (A'.submatrix I id).row := by
    have hrow : (A'.submatrix I id).row = bB ∘ e := by
      ext k j; dsimp only [bB, Function.comp_apply]; rw [Module.Basis.coe_mk]; rfl
    rw [hrow]; exact bB.linearIndependent.comp e e.injective
  exact (Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.linearIndependent_row_iff_isUnit).mp hM'_li)
    |>.ne_zero

private lemma cone_strict_feasibility_mp {K m n : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Finite m] [Fintype n] [DecidableEq n]
    {A A' : Matrix m n K} (hfull' : ∃ I₀ : n → m, (A'.submatrix I₀ id).det ≠ 0)
    (hsign : ∀ I : n → m,
      SignType.sign (A.submatrix I id).det = SignType.sign (A'.submatrix I id).det)
    (Z : Set m) (s : m)
    (hx : ∃ x : n → K, (∀ r, 0 ≤ (A *ᵥ x) r) ∧ (∀ r ∈ Z, (A *ᵥ x) r = 0) ∧ 0 < (A *ᵥ x) s) :
    ∃ x' : n → K, (∀ r, 0 ≤ (A' *ᵥ x') r) ∧ (∀ r ∈ Z, (A' *ᵥ x') r = 0) ∧ 0 < (A' *ᵥ x') s := by
  classical
  have : Fintype m := Fintype.ofFinite m
  obtain ⟨x, hx_nn, hx_Z, hx_s⟩ := hx
  by_cases hsZ : s ∈ Z
  · exact False.elim (hx_s.ne' (hx_Z s hsZ))
  by_contra hno; push Not at hno
  obtain ⟨w_min, S, hw_eq, hw_s, hw_nn, hsS, hS_iff, hmin_zero⟩ :=
    exists_minimal_farkas_dual A' Z s hsZ hno
  let S' : Finset m := S.erase s
  have hS'_li : LinearIndepOn K A'.row (S' : Set m) := by
    rw [linearIndepOn_iff']; intro t g htS hsum
    let v : m → K := fun r ↦ if r ∈ t then g r else 0
    have hv_zero : v = 0 := hmin_zero v
      (fun r hrS ↦ ite_eq_right_iff.mpr fun hrt ↦
        False.elim (hrS (Finset.erase_subset s S (htS hrt))))
      (by
        ext j
        simpa [v, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, mul_comm] using congrFun hsum j)
      (ite_eq_right_iff.mpr fun hst ↦ False.elim ((Finset.notMem_erase s S) (htS hst)))
    intro r hr; simpa [v, hr] using congrFun hv_zero r
  obtain ⟨I, hI_inj, hS'_mem, hM'_det⟩ := extend_rows_to_submatrix_basis A' hfull' S' hS'_li
  let M' : Matrix n n K := A'.submatrix I id
  let M : Matrix n n K := A.submatrix I id
  have hM_det : M.det ≠ 0 := fun h0 ↦ by
    have h := hsign I; change SignType.sign M.det = SignType.sign M'.det at h
    rw [h0, sign_zero] at h; exact hM'_det (sign_eq_zero_iff.mp h.symm)
  let c' : n → K := (M'.det)⁻¹ • M'ᵀ.cramer (A' s)
  let c : n → K := (M.det)⁻¹ • Mᵀ.cramer (A s)
  have hM'c' : M'ᵀ *ᵥ c' = A' s := by
    dsimp [c']; rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, Matrix.det_transpose, smul_smul,
      inv_mul_cancel₀ hM'_det, one_smul]
  have hMc : Mᵀ *ᵥ c = A s := by
    dsimp [c]; rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, Matrix.det_transpose, smul_smul,
      inv_mul_cancel₀ hM_det, one_smul]
  let d' : n → K := fun k ↦ if I k ∈ S' then -w_min (I k) / w_min s else 0
  have hc'_eq_d' : c' = d' := by
    have hsum_w : ∑ r ∈ S, w_min r • A' r = 0 := by
      ext j
      have hj : ∑ r : m, w_min r * A' r j = 0 := by
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using congrFun hw_eq j
      rw [← Finset.sum_subset (Finset.subset_univ S)] at hj
      · simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
      · intro r _ hrS
        have hwr0 : w_min r = 0 := not_ne_iff.mp fun hne ↦ hrS ((hS_iff r).mpr hne)
        simp [hwr0]
    have hAs_eq : A' s = ∑ r ∈ S', (-w_min r / w_min s) • A' r := by
      have hsplit := Finset.add_sum_erase S (fun r ↦ w_min r • A' r) hsS
      rw [hsum_w] at hsplit
      have h2 := congrArg ((w_min s)⁻¹ • ·) (eq_neg_of_add_eq_zero_left hsplit)
      rw [smul_smul, inv_mul_cancel₀ hw_s.ne', one_smul, smul_neg, Finset.smul_sum] at h2
      rw [h2, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [← neg_smul, smul_smul]; congr 1; ring
    have hM'd' : M'ᵀ *ᵥ d' = A' s := by
      have himg : (Finset.univ.filter fun k : n ↦ I k ∈ S').image I = S' := by
        ext r; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨k, hk, hkr⟩ ↦ hkr ▸ hk,
          fun hr ↦ let ⟨k, hk⟩ := hS'_mem r hr; ⟨k, hk ▸ hr, hk⟩⟩
      have hsum_d' : ∑ k : n, d' k • A' (I k) = A' s := by
        calc ∑ k : n, d' k • A' (I k)
            = ∑ k ∈ Finset.univ.filter (fun k : n ↦ I k ∈ S'),
                (-w_min (I k) / w_min s) • A' (I k) := by
              rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ ↦ ?_
              dsimp [d']; split_ifs <;> simp
          _ = ∑ r ∈ (Finset.univ.filter fun k : n ↦ I k ∈ S').image I,
                (-w_min r / w_min s) • A' r :=
              (Finset.sum_image (f := fun r ↦ (-w_min r / w_min s) • A' r)
                fun k₁ _ k₂ _ hk ↦ hI_inj hk).symm
          _ = A' s := by rw [himg, ← hAs_eq]
      ext j; simpa [M', Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, mul_comm] using congrFun hsum_d' j
    have hdiff : M'ᵀ *ᵥ (c' - d') = 0 := by rw [Matrix.mulVec_sub, hM'c', hM'd', sub_self]
    exact sub_eq_zero.mp (mulVec_eq_zero_of_det_ne_zero (by rwa [Matrix.det_transpose]) hdiff)
  have hsign_c : ∀ k : n, SignType.sign (c k) = SignType.sign (c' k) := fun k ↦ by
    have hupd : M.updateRow k (A s) = A.submatrix (Function.update I k s) id := by
      ext i j; by_cases hi : i = k <;> simp [M, hi]
    have hupd' : M'.updateRow k (A' s) = A'.submatrix (Function.update I k s) id := by
      ext i j; by_cases hi : i = k <;> simp [M', hi]
    have hck : c k = (A.submatrix (Function.update I k s) id).det / (A.submatrix I id).det := by
      dsimp [c]; rw [Matrix.cramer_transpose_apply, hupd, div_eq_inv_mul]
    have hc'k :
        c' k = (A'.submatrix (Function.update I k s) id).det / (A'.submatrix I id).det := by
      dsimp [c']; rw [Matrix.cramer_transpose_apply, hupd', div_eq_inv_mul]
    rw [hck, hc'k, TauCeti.sign_div, TauCeti.sign_div, hsign (Function.update I k s), hsign I]
  have hc_zero : ∀ k : n, I k ∉ S' → c k = 0 := fun k hk ↦
    sign_eq_zero_iff.mp (by rw [hsign_c k, show c' k = 0 by simp [hc'_eq_d', d', hk], sign_zero])
  have hc_neg : ∀ k : n, I k ∈ S' → I k ∉ Z → c k < 0 := fun k hkS' hkZ ↦ by
    have hwIk_pos : 0 < w_min (I k) :=
      lt_of_le_of_ne (hw_nn (I k) hkZ) ((hS_iff (I k)).mp (Finset.erase_subset s S hkS')).symm
    have hc'k_neg : c' k < 0 := by
      rw [hc'_eq_d']; dsimp [d']; simp only [hkS', ↓reduceIte]
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hwIk_pos) hw_s
    exact sign_eq_neg_one_iff.mp (by rw [hsign_c k, sign_neg hc'k_neg])
  let u_dual : m → K := Pi.single s (1 : K) - ∑ k : n, (Pi.single (I k) (c k) : m → K)
  have hu_eq : Aᵀ *ᵥ u_dual = 0 := by
    have hAs : Aᵀ *ᵥ (Pi.single s (1 : K)) = A s := by
      ext j; simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply]
    have hAI : ∀ k : n, Aᵀ *ᵥ (Pi.single (I k) (c k) : m → K) = c k • A (I k) := fun k ↦ by
      ext j; simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply, mul_comm]
    have hsum_c : ∑ k : n, c k • A (I k) = A s := by
      ext j; simpa [M, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, mul_comm] using congrFun hMc j
    rw [show u_dual = Pi.single s (1 : K) - ∑ k : n, (Pi.single (I k) (c k) : m → K) from rfl,
      Matrix.mulVec_sub, hAs, Matrix.mulVec_sum]
    simp_rw [hAI, hsum_c, sub_self]
  have hu_s : u_dual s = 1 := by
    have hsum0 : (∑ k : n, (Pi.single (I k) (c k) : m → K)) s = 0 := by
      rw [Finset.sum_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hks : I k = s
      · rw [hks, Pi.single_eq_same, hc_zero k fun h ↦
          Finset.notMem_erase s S (by change I k ∈ S.erase s at h; rwa [hks] at h)]
      · exact Pi.single_eq_of_ne (Ne.symm hks) _
    simp [u_dual, hsum0]
  have hu_nn' : ∀ r ∉ Z, 0 ≤ u_dual r := fun r hrZ ↦ by
    by_cases hrs : r = s
    · subst hrs; simp [hu_s]
    · by_cases h : ∃ k : n, I k = r
      · obtain ⟨k, hk⟩ := h
        have hsum_r : (∑ k' : n, (Pi.single (I k') (c k') : m → K)) r = c k := by
          rw [Finset.sum_apply, Finset.sum_eq_single k]
          · simp [hk]
          · intro k' _ hk'
            exact Pi.single_eq_of_ne (fun h' ↦ hk' (hI_inj (h'.symm.trans hk.symm))) _
          · intro hk'; exact False.elim (hk' (Finset.mem_univ k))
        simp only [u_dual, Pi.sub_apply, Pi.single_eq_of_ne hrs, zero_sub, hsum_r]
        by_cases hkS' : I k ∈ S'
        · exact neg_nonneg.mpr (hc_neg k hkS' (hk ▸ hrZ)).le
        · rw [hc_zero k hkS', neg_zero]
      · push Not at h
        have hsum_r : (∑ k' : n, (Pi.single (I k') (c k') : m → K)) r = 0 := by
          rw [Finset.sum_apply]
          exact Finset.sum_eq_zero fun k' _ ↦ Pi.single_eq_of_ne (Ne.symm (h k')) _
        simp [u_dual, Pi.single_eq_of_ne hrs, hsum_r]
  have hpair : (Aᵀ *ᵥ u_dual) ⬝ᵥ x = u_dual ⬝ᵥ (A *ᵥ x) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hdot_zero : u_dual ⬝ᵥ (A *ᵥ x) = 0 := by rw [← hpair, hu_eq, zero_dotProduct]
  have hdot_pos : 0 < u_dual ⬝ᵥ (A *ᵥ x) := lt_of_lt_of_le (by rw [hu_s, one_mul]; exact hx_s)
    (Finset.single_le_sum (fun r _ ↦ by
      by_cases hrZ : r ∈ Z
      · rw [hx_Z r hrZ, mul_zero]
      · exact mul_nonneg (hu_nn' r hrZ) (hx_nn r)) (Finset.mem_univ s))
  exact hdot_pos.ne' hdot_zero

/-- **Chirotope / maximal-minor sign invariance of strict cone feasibility.** Over any linearly
ordered field `K`, if `A, A' : Matrix m n K` satisfy `∃ I₀, (A.submatrix I₀ id).det ≠ 0` and
have identical `n × n` minor signs `SignType.sign (A.submatrix I id).det`, then for any zero
locus `Z : Set m` and strict target row `s : m`, `A *ᵥ x ≥ 0`, `(A *ᵥ x)|_Z = 0`, `(A *ᵥ x)_s > 0`
is feasible for `A` if and only if it is feasible for `A'`. -/
theorem cone_strict_feasibility_of_sign_det_eq {K m n : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Finite m] [Fintype n] [DecidableEq n]
    {A A' : Matrix m n K} (hfull : ∃ I₀ : n → m, (A.submatrix I₀ id).det ≠ 0)
    (hsign : ∀ I : n → m,
      SignType.sign (A.submatrix I id).det = SignType.sign (A'.submatrix I id).det)
    (Z : Set m) (s : m) :
    (∃ x : n → K, (∀ r, 0 ≤ (A *ᵥ x) r) ∧ (∀ r ∈ Z, (A *ᵥ x) r = 0) ∧ 0 < (A *ᵥ x) s) ↔
      (∃ x' : n → K, (∀ r, 0 ≤ (A' *ᵥ x') r) ∧ (∀ r ∈ Z, (A' *ᵥ x') r = 0) ∧ 0 < (A' *ᵥ x') s) :=
  ⟨cone_strict_feasibility_mp (submatrix_det_ne_zero_transfer hfull hsign) hsign Z s,
   cone_strict_feasibility_mp hfull (fun I ↦ (hsign I).symm) Z s⟩

/-- Specialization of `OrientedMatroid.cone_strict_feasibility_of_sign_det_eq` to `Z = ∅`:
existence of a cone point strictly positive at row `s` is invariant under maximal-minor sign
equivalence. -/
theorem cone_strict_positivity_iff_of_sign_det_eq {K m n : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Finite m] [Fintype n] [DecidableEq n]
    {A A' : Matrix m n K} (hfull : ∃ I₀ : n → m, (A.submatrix I₀ id).det ≠ 0)
    (hsign : ∀ I : n → m,
      SignType.sign (A.submatrix I id).det = SignType.sign (A'.submatrix I id).det)
    (s : m) :
    (∃ x : n → K, (∀ r, 0 ≤ (A *ᵥ x) r) ∧ 0 < (A *ᵥ x) s) ↔
      (∃ x' : n → K, (∀ r, 0 ≤ (A' *ᵥ x') r) ∧ 0 < (A' *ᵥ x') s) := by
  simpa using cone_strict_feasibility_of_sign_det_eq hfull hsign ∅ s

end ConeFeasibility

/-! ### 2. Shared Zero-Set Face-Poset Machinery and Cone Face Isomorphisms -/

section ConeFaces

private def coneZeroSet {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (F : Set (n → ℝ)) :
    Set m :=
  {r | ∀ y ∈ F, (A *ᵥ y) r = 0}

private def interZeroSet {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (Q : Set (n → ℝ))
    (Z : Set m) : Set (n → ℝ) :=
  {x ∈ Q | ∀ r ∈ Z, (A *ᵥ x) r = 0}

private lemma isFace_inter_zeroSet {m n : Type*} [Finite m] [Fintype n]
    (A : Matrix m n ℝ) {Q : Set (n → ℝ)} (hQ : ∀ x ∈ Q, ∀ r, 0 ≤ (A *ᵥ x) r) (Z : Set m) :
    Convex.IsFace Q (interZeroSet A Q Z) := by
  classical
  have : Fintype m := Fintype.ofFinite m
  rcases (interZeroSet A Q Z).eq_empty_or_nonempty with h_emp | ⟨x₀, hx₀Q, hx₀Z⟩
  · rw [h_emp]; exact Convex.isFace_empty _
  intro _
  let Zfin : Finset m := Z.toFinset
  let ℓ : StrongDual ℝ (n → ℝ) := -∑ r ∈ Zfin, ∑ j : n, A r j • ContinuousLinearMap.proj j
  have hℓ (x : n → ℝ) : ℓ x = -∑ r ∈ Zfin, (A *ᵥ x) r := by
    simp [ℓ, Matrix.mulVec, dotProduct]
  refine ⟨ℓ, ?_⟩
  ext x; simp only [interZeroSet, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hxQ, hxZ⟩ ↦ ⟨hxQ, fun y hyQ ↦ ?_⟩, fun ⟨hxQ, hmax⟩ ↦ ⟨hxQ, fun r hrZ ↦ ?_⟩⟩
  · rw [hℓ x, hℓ y]
    have hx0 : ∑ r ∈ Zfin, (A *ᵥ x) r = 0 :=
      Finset.sum_eq_zero fun r hr ↦ hxZ r (Set.mem_toFinset.mp hr)
    have hy0 : 0 ≤ ∑ r ∈ Zfin, (A *ᵥ y) r := Finset.sum_nonneg fun r _ ↦ hQ y hyQ r
    linarith
  · have h0 := hmax x₀ hx₀Q; rw [hℓ x₀, hℓ x] at h0
    have hx₀_sum : ∑ r' ∈ Zfin, (A *ᵥ x₀) r' = 0 :=
      Finset.sum_eq_zero fun r' hr' ↦ hx₀Z r' (Set.mem_toFinset.mp hr')
    rw [hx₀_sum, neg_zero] at h0
    have hsum_eq : ∑ r' ∈ Zfin, (A *ᵥ x) r' = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun r' _ ↦ hQ x hxQ r')
    exact (Finset.sum_eq_zero_iff_of_nonneg fun r' _ ↦ hQ x hxQ r').mp hsum_eq r
      (Set.mem_toFinset.mpr hrZ)

private lemma coneZeroSet_interZeroSet_eq {m n : Type*} [Fintype n]
    {A A' : Matrix m n ℝ} {Q Q' : Set (n → ℝ)}
    (hQ : ∀ x ∈ Q, ∀ r, 0 ≤ (A *ᵥ x) r)
    (hPos : ∀ (Z : Set m) (s : m),
      (∃ x ∈ Q, (∀ r ∈ Z, (A *ᵥ x) r = 0) ∧ 0 < (A *ᵥ x) s) →
      ∃ x' ∈ Q', (∀ r ∈ Z, (A' *ᵥ x') r = 0) ∧ 0 < (A' *ᵥ x') s)
    {F : Set (n → ℝ)} (hFQ : F ⊆ Q) :
    coneZeroSet A' (interZeroSet A' Q' (coneZeroSet A F)) = coneZeroSet A F := by
  ext s; refine ⟨fun hs ↦ ?_, fun hs _ hy' ↦ hy'.2 s hs⟩
  by_contra hsnot; change ¬ ∀ y ∈ F, (A *ᵥ y) s = 0 at hsnot; push Not at hsnot
  obtain ⟨y, hyF, hys⟩ := hsnot
  obtain ⟨y', hy'Q', hy'Z, hy's⟩ := hPos (coneZeroSet A F) s
    ⟨y, hFQ hyF, fun r hr ↦ hr y hyF, lt_of_le_of_ne (hQ y (hFQ hyF) s) hys.symm⟩
  exact hy's.ne' (hs y' ⟨hy'Q', hy'Z⟩)

private noncomputable def zeroSetFaceMap {m n : Type*} [Finite m] [Fintype n]
    (A A' : Matrix m n ℝ) (Q Q' : Set (n → ℝ)) (hQ' : ∀ x' ∈ Q', ∀ r, 0 ≤ (A' *ᵥ x') r)
    (F : {F : Set (n → ℝ) // Convex.IsFace Q F}) :
    {F' : Set (n → ℝ) // Convex.IsFace Q' F'} := by
  classical
  exact if F.val.Nonempty then
    ⟨interZeroSet A' Q' (coneZeroSet A F.val), isFace_inter_zeroSet A' hQ' _⟩
  else ⟨∅, Convex.isFace_empty _⟩

private lemma zeroSetFaceMap_empty {m n : Type*} [Finite m] [Fintype n]
    (A A' : Matrix m n ℝ) (Q Q' : Set (n → ℝ)) (hQ' : ∀ x' ∈ Q', ∀ r, 0 ≤ (A' *ᵥ x') r) :
    (zeroSetFaceMap A A' Q Q' hQ' ⟨∅, Convex.isFace_empty _⟩).val = ∅ := by
  classical
  dsimp [zeroSetFaceMap]
  rw [ite_eq_right_iff.mpr fun h ↦ False.elim (Set.not_nonempty_empty h)]

private lemma zeroSetFaceMap_apply_of_nonempty {m n : Type*} [Finite m] [Fintype n]
    (A A' : Matrix m n ℝ) (Q Q' : Set (n → ℝ)) (hQ' : ∀ x' ∈ Q', ∀ r, 0 ≤ (A' *ᵥ x') r)
    {F : Set (n → ℝ)} (hF : Convex.IsFace Q F) (hFne : F.Nonempty) :
    (zeroSetFaceMap A A' Q Q' hQ' ⟨F, hF⟩).val = interZeroSet A' Q' (coneZeroSet A F) := by
  classical
  dsimp [zeroSetFaceMap]
  rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hFne)]

private noncomputable def zeroSetFaceOrderIso {m n : Type*} [Finite m] [Fintype n]
    (A A' : Matrix m n ℝ) (Q Q' : Set (n → ℝ))
    (hQ : ∀ x ∈ Q, ∀ r, 0 ≤ (A *ᵥ x) r) (hQ' : ∀ x' ∈ Q', ∀ r, 0 ≤ (A' *ᵥ x') r)
    (hFwd_ne : ∀ {F}, Convex.IsFace Q F → F.Nonempty →
      (interZeroSet A' Q' (coneZeroSet A F)).Nonempty)
    (hInv_ne : ∀ {F'}, Convex.IsFace Q' F' → F'.Nonempty →
      (interZeroSet A Q (coneZeroSet A' F')).Nonempty)
    (hFwd_eq : ∀ {F}, Convex.IsFace Q F → F.Nonempty → F = interZeroSet A Q (coneZeroSet A F))
    (hInv_eq : ∀ {F'}, Convex.IsFace Q' F' → F'.Nonempty →
      F' = interZeroSet A' Q' (coneZeroSet A' F'))
    (hZ_fwd : ∀ {F}, Convex.IsFace Q F → F.Nonempty →
      coneZeroSet A' (interZeroSet A' Q' (coneZeroSet A F)) = coneZeroSet A F)
    (hZ_inv : ∀ {F'}, Convex.IsFace Q' F' → F'.Nonempty →
      coneZeroSet A (interZeroSet A Q (coneZeroSet A' F')) = coneZeroSet A' F') :
    {F : Set (n → ℝ) // Convex.IsFace Q F} ≃o {F' : Set (n → ℝ) // Convex.IsFace Q' F'} := by
  let fwd := zeroSetFaceMap A A' Q Q' hQ'
  let inv := zeroSetFaceMap A' A Q' Q hQ
  refine ⟨⟨fwd, inv, fun F ↦ Subtype.ext ?_, fun F' ↦ Subtype.ext ?_⟩, ?_⟩
  · rcases F.val.eq_empty_or_nonempty with h0 | hF
    · have hF0 : F = ⟨∅, Convex.isFace_empty _⟩ := Subtype.ext h0
      have hfwd0 : fwd ⟨∅, Convex.isFace_empty _⟩ = ⟨∅, Convex.isFace_empty _⟩ :=
        Subtype.ext (zeroSetFaceMap_empty _ _ _ _ _)
      rw [hF0, hfwd0]; exact zeroSetFaceMap_empty _ _ _ _ _
    · have h1 := zeroSetFaceMap_apply_of_nonempty A A' Q Q' hQ' F.property hF
      have h2 := zeroSetFaceMap_apply_of_nonempty A' A Q' Q hQ (fwd F).property
          (h1 ▸ hFwd_ne F.property hF)
      change (inv (fwd F)).val =
          F.val; rw [h2, h1, hZ_fwd F.property hF]; exact (hFwd_eq F.property hF).symm
  · rcases F'.val.eq_empty_or_nonempty with h0 | hF'
    · have hF'0 : F' = ⟨∅, Convex.isFace_empty _⟩ := Subtype.ext h0
      have hinv0 : inv ⟨∅, Convex.isFace_empty _⟩ = ⟨∅, Convex.isFace_empty _⟩ :=
        Subtype.ext (zeroSetFaceMap_empty _ _ _ _ _)
      rw [hF'0, hinv0]; exact zeroSetFaceMap_empty _ _ _ _ _
    · have h1 := zeroSetFaceMap_apply_of_nonempty A' A Q' Q hQ F'.property hF'
      have h2 := zeroSetFaceMap_apply_of_nonempty A A' Q Q' hQ' (inv F').property
          (h1 ▸ hInv_ne F'.property hF')
      change (fwd (inv F')).val =
          F'.val; rw [h2, h1, hZ_inv F'.property hF']; exact (hInv_eq F'.property hF').symm
  · intro F₁ F₂
    change (fwd F₁).val ⊆ (fwd F₂).val ↔ F₁.val ⊆ F₂.val
    rcases F₁.val.eq_empty_or_nonempty with h1e | h1
    · have hF1 : F₁ = ⟨∅, Convex.isFace_empty _⟩ := Subtype.ext h1e
      rw [hF1, zeroSetFaceMap_empty]; simp
    · rcases F₂.val.eq_empty_or_nonempty with h2e | h2
      · have hF2 : F₂ = ⟨∅, Convex.isFace_empty _⟩ := Subtype.ext h2e
        rw [hF2, zeroSetFaceMap_empty, zeroSetFaceMap_apply_of_nonempty A A' Q Q' hQ' F₁.property
            h1]
        exact ⟨fun hsub ↦ False.elim ((hFwd_ne F₁.property h1).ne_empty
            (Set.subset_empty_iff.mp hsub)),
          fun hsub ↦ False.elim (h1.ne_empty (Set.subset_empty_iff.mp hsub))⟩
      · rw [zeroSetFaceMap_apply_of_nonempty A A' Q Q' hQ' F₁.property h1,
          zeroSetFaceMap_apply_of_nonempty A A' Q Q' hQ' F₂.property h2]
        refine ⟨fun hsub x hx1 ↦ ?_,
          fun hsub y' hy' ↦ ⟨hy'.1, fun r hr2 ↦ hy'.2 r fun x hx1 ↦ hr2 x (hsub hx1)⟩⟩
        have hx1' : x ∈ interZeroSet A Q (coneZeroSet A F₁.val) := (hFwd_eq F₁.property h1) ▸ hx1
        have hx2' : x ∈ interZeroSet A Q (coneZeroSet A F₂.val) :=
          ⟨hx1'.1, fun r hr2 ↦ hx1'.2 r <| by
            rw [← hZ_fwd F₁.property h1]; intro y' hy'; exact (hsub hy').2 r hr2⟩
        exact (hFwd_eq F₂.property h2).symm ▸ hx2'

private lemma isFace_cone_eq_interZeroSet {m n : Type*} [Finite m] [Fintype n]
    (A : Matrix m n ℝ) {F : Set (n → ℝ)}
    (hF : Convex.IsFace {x : n → ℝ | ∀ r, 0 ≤ (A *ᵥ x) r} F) (hFne : F.Nonempty) :
    F = interZeroSet A {x : n → ℝ | ∀ r, 0 ≤ (A *ᵥ x) r} (coneZeroSet A F) := by
  let g : m → ((n → ℝ) →ᴬ[ℝ] ℝ) := fun r ↦
    -(∑ j : n, A r j • ContinuousLinearMap.proj j).toContinuousAffineMap
  have hg (r : m) (x : n → ℝ) : g r x = -(A *ᵥ x) r := by simp [g, Matrix.mulVec, dotProduct]
  have hQ : {x : n → ℝ | ∀ r, 0 ≤ (A *ᵥ x) r} = {x | ∀ r, g r x ≤ 0} := by ext x; simp [hg]
  conv_lhs => rw [Convex.isFace_eq_inter_tight_defining g hQ hF hFne]
  ext x; simp [interZeroSet, coneZeroSet, hg]

/-- **Chirotope invariance of cone face posets.** If `A, A' : Matrix m n ℝ` have full column rank
and identical `n × n` minor signs, then the face lattices of their polyhedral cones
`{x | ∀ r, 0 ≤ (A *ᵥ x) r}` and `{x | ∀ r, 0 ≤ (A' *ᵥ x) r}` are canonically order-isomorphic. -/
noncomputable def coneFaceOrderIso {m n : Type*} [Finite m] [Fintype n]
    [DecidableEq n] {A A' : Matrix m n ℝ}
    (hfull : ∃ I₀ : n → m, (A.submatrix I₀ id).det ≠ 0)
    (hsign : ∀ I : n → m,
      SignType.sign (A.submatrix I id).det = SignType.sign (A'.submatrix I id).det) :
    {F : Set (n → ℝ) // Convex.IsFace {x | ∀ r, 0 ≤ (A *ᵥ x) r} F} ≃o
      {F' : Set (n → ℝ) // Convex.IsFace {x | ∀ r, 0 ≤ (A' *ᵥ x) r} F'} :=
  zeroSetFaceOrderIso A A' {x | ∀ r, 0 ≤ (A *ᵥ x) r} {x | ∀ r, 0 ≤ (A' *ᵥ x) r}
    (fun _ hx ↦ hx) (fun _ hx ↦ hx)
    (fun _ _ ↦ ⟨0, fun _ ↦ by simp, fun _ _ ↦ by simp⟩)
    (fun _ _ ↦ ⟨0, fun _ ↦ by simp, fun _ _ ↦ by simp⟩)
    (fun hF hFne ↦ isFace_cone_eq_interZeroSet A hF hFne)
    (fun hF' hF'ne ↦ isFace_cone_eq_interZeroSet A' hF' hF'ne)
    (fun hF _ ↦ coneZeroSet_interZeroSet_eq (fun _ hx ↦ hx)
      (fun Z s ↦ (cone_strict_feasibility_of_sign_det_eq hfull hsign Z s).mp) hF.subset)
    (fun hF' _ ↦ coneZeroSet_interZeroSet_eq (fun _ hx ↦ hx)
      (fun Z s ↦ (cone_strict_feasibility_of_sign_det_eq hfull hsign Z s).mpr) hF'.subset)

@[simp]
theorem coneFaceOrderIso_empty {m n : Type*} [Finite m] [Fintype n]
    [DecidableEq n] {A A' : Matrix m n ℝ}
    (hfull : ∃ I₀ : n → m, (A.submatrix I₀ id).det ≠ 0)
    (hsign : ∀ I : n → m,
      SignType.sign (A.submatrix I id).det = SignType.sign (A'.submatrix I id).det) :
    (coneFaceOrderIso hfull hsign
      ⟨(∅ : Set (n → ℝ)), Convex.isFace_empty _⟩).val = ∅ := by
  dsimp [coneFaceOrderIso, zeroSetFaceOrderIso]
  exact zeroSetFaceMap_empty _ _ _ _ _

theorem coneFaceOrderIso_apply_of_nonempty {m n : Type*} [Finite m]
    [Fintype n] [DecidableEq n] {A A' : Matrix m n ℝ}
    (hfull : ∃ I₀ : n → m, (A.submatrix I₀ id).det ≠ 0)
    (hsign : ∀ I : n → m,
      SignType.sign (A.submatrix I id).det = SignType.sign (A'.submatrix I id).det)
    {F : Set (n → ℝ)} (hF : Convex.IsFace {x | ∀ r, 0 ≤ (A *ᵥ x) r} F) (hFne : F.Nonempty) :
    (coneFaceOrderIso hfull hsign ⟨F, hF⟩).val =
      {x' : n → ℝ |
        (∀ r, 0 ≤ (A' *ᵥ x') r) ∧ ∀ r, (∀ y ∈ F, (A *ᵥ y) r = 0) → (A' *ᵥ x') r = 0} := by
  dsimp [coneFaceOrderIso, zeroSetFaceOrderIso]
  exact zeroSetFaceMap_apply_of_nonempty _ _ _ _ _ hF hFne

@[simp]
theorem coneFaceOrderIso_symm_empty {m n : Type*} [Finite m] [Fintype n]
    [DecidableEq n] {A A' : Matrix m n ℝ}
    (hfull : ∃ I₀ : n → m, (A.submatrix I₀ id).det ≠ 0)
    (hsign : ∀ I : n → m,
      SignType.sign (A.submatrix I id).det = SignType.sign (A'.submatrix I id).det) :
    ((coneFaceOrderIso hfull hsign).symm
      ⟨(∅ : Set (n → ℝ)), Convex.isFace_empty _⟩).val = ∅ := by
  dsimp [coneFaceOrderIso, zeroSetFaceOrderIso]
  exact zeroSetFaceMap_empty _ _ _ _ _

theorem coneFaceOrderIso_symm_apply_of_nonempty {m n : Type*} [Finite m]
    [Fintype n] [DecidableEq n] {A A' : Matrix m n ℝ}
    (hfull : ∃ I₀ : n → m, (A.submatrix I₀ id).det ≠ 0)
    (hsign : ∀ I : n → m,
      SignType.sign (A.submatrix I id).det = SignType.sign (A'.submatrix I id).det)
    {F' : Set (n → ℝ)} (hF' : Convex.IsFace {x | ∀ r, 0 ≤ (A' *ᵥ x) r} F')
    (hF'ne : F'.Nonempty) :
    ((coneFaceOrderIso hfull hsign).symm ⟨F', hF'⟩).val =
      {x : n → ℝ |
        (∀ r, 0 ≤ (A *ᵥ x) r) ∧ ∀ r, (∀ y' ∈ F', (A' *ᵥ y') r = 0) → (A *ᵥ x) r = 0} := by
  dsimp [coneFaceOrderIso, zeroSetFaceOrderIso]
  exact zeroSetFaceMap_apply_of_nonempty _ _ _ _ _ hF' hF'ne

/-- Polyhedral cones over `n → ℝ` defined by matrices with identical maximal-minor signs (with a
nonsingular maximal minor) are combinatorially equivalent. -/
theorem cone_combinatoriallyEquivalent_of_sign_det_eq {m n : Type*} [Finite m] [Fintype n]
    [DecidableEq n] {A A' : Matrix m n ℝ}
    (hfull : ∃ I₀ : n → m, (A.submatrix I₀ id).det ≠ 0)
    (hsign : ∀ I : n → m,
      SignType.sign (A.submatrix I id).det = SignType.sign (A'.submatrix I id).det) :
    Convex.CombinatoriallyEquivalent {x : n → ℝ | ∀ r, 0 ≤ (A *ᵥ x) r}
      {x : n → ℝ | ∀ r, 0 ≤ (A' *ᵥ x) r} :=
  ⟨coneFaceOrderIso hfull hsign⟩

end ConeFaces

/-! ### 3. Sliced Polyhedra and Face-Poset Isomorphisms -/

section SlicedPolyhedron

/-- The **sliced polyhedron** `P(A, L) = {x ∈ ℝⁿ | A x ≥ 0, L x = 1}` cut out by intersecting
the cone `{x | ∀ r, 0 ≤ (A *ᵥ x) r}` with the affine hyperplane `{x | L x = 1}`. -/
def slicedPolyhedron {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (L : (n → ℝ) →ₗ[ℝ] ℝ) : Set (n → ℝ) :=
  {x | (∀ r, 0 ≤ (A *ᵥ x) r) ∧ L x = 1}

/-- Definitional unfolding of `OrientedMatroid.slicedPolyhedron`. -/
theorem slicedPolyhedron_def {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (L : (n → ℝ) →ₗ[ℝ] ℝ) :
    slicedPolyhedron A L = {x | (∀ r, 0 ≤ (A *ᵥ x) r) ∧ L x = 1} := by
  rfl

/-- Membership characterization for `OrientedMatroid.slicedPolyhedron`. -/
@[simp, grind =]
theorem mem_slicedPolyhedron_iff {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {L : (n → ℝ) →ₗ[ℝ] ℝ} {x : n → ℝ} :
    x ∈ slicedPolyhedron A L ↔ (∀ r, 0 ≤ (A *ᵥ x) r) ∧ L x = 1 := by
  rfl

/-- Every `slicedPolyhedron A L` is convex. -/
theorem convex_slicedPolyhedron {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (L : (n → ℝ) →ₗ[ℝ] ℝ) :
    Convex ℝ (slicedPolyhedron A L) := by
  intro x hx y hy a b ha hb hab
  rw [mem_slicedPolyhedron_iff] at hx hy ⊢
  refine ⟨fun r ↦ ?_, ?_⟩
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 r)) (mul_nonneg hb (hy.1 r))
  · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hx.2, hy.2, mul_one, mul_one, hab]

/-- Every `slicedPolyhedron A L` is closed in `n → ℝ`. -/
theorem isClosed_slicedPolyhedron {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (L : (n → ℝ) →ₗ[ℝ] ℝ) :
    IsClosed (slicedPolyhedron A L) := by
  have heq : slicedPolyhedron A L =
      (⋂ r : m, (fun x : n → ℝ ↦ (A *ᵥ x) r) ⁻¹' Set.Ici (0 : ℝ)) ∩ L ⁻¹' {1} := by
    ext x; simp [slicedPolyhedron_def]
  rw [heq]
  exact IsClosed.inter
    (isClosed_iInter fun r ↦ isClosed_Ici.preimage
      (LinearMap.proj r ∘ₗ A.mulVecLin).continuous_of_finiteDimensional)
    (isClosed_singleton.preimage L.continuous_of_finiteDimensional)

private noncomputable def slicedAffFun {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (L : (n → ℝ) →ₗ[ℝ] ℝ) : m ⊕ Bool → ((n → ℝ) →ᴬ[ℝ] ℝ) :=
  let Lc : StrongDual ℝ (n → ℝ) := L.toContinuousLinearMap
  Sum.elim
    (fun r ↦ -(∑ j : n, A r j • ContinuousLinearMap.proj j).toContinuousAffineMap)
    (fun b ↦ if b then Lc.toContinuousAffineMap - ContinuousAffineMap.const ℝ _ 1
      else ContinuousAffineMap.const ℝ _ 1 - Lc.toContinuousAffineMap)

private lemma slicedAffFun_inl {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (L : (n → ℝ) →ₗ[ℝ] ℝ)
    (r : m) (x : n → ℝ) : slicedAffFun A L (Sum.inl r) x = -(A *ᵥ x) r := by
  simp [slicedAffFun, Matrix.mulVec, dotProduct]

private lemma slicedPolyhedron_eq_setOf_le {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (L : (n → ℝ) →ₗ[ℝ] ℝ) :
    slicedPolyhedron A L = {x : n → ℝ | ∀ i, slicedAffFun A L i x ≤ 0} := by
  ext x; rw [mem_slicedPolyhedron_iff]
  refine ⟨fun ⟨h1, h2⟩ i ↦ ?_, fun h ↦ ⟨fun r ↦ ?_, ?_⟩⟩
  · rcases i with r | b
    · simpa [slicedAffFun_inl] using h1 r
    · cases b <;> simp [slicedAffFun, h2]
  · have hr := h (Sum.inl r); rwa [slicedAffFun_inl, neg_nonpos] at hr
  · have ht := h (Sum.inr true); have hf := h (Sum.inr false)
    simp only [slicedAffFun, Sum.elim_inr, ↓reduceIte, Bool.false_eq_true] at ht hf
    change L x - 1 ≤ 0 at ht; change 1 - L x ≤ 0 at hf; linarith

/-- If `L : (n → ℝ) →ₗ[ℝ] ℝ` is nonnegative on the cone `{x | ∀ r, 0 ≤ (A *ᵥ x) r}` and vanishes
only at `0` there, then `slicedPolyhedron A L` is a convex polytope (`Convex.IsPolytope`). -/
theorem isPolytope_slicedPolyhedron {m n : Type*} [Finite m] [Fintype n]
    (A : Matrix m n ℝ) (L : (n → ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀ x, (∀ r, 0 ≤ (A *ᵥ x) r) → 0 ≤ L x ∧ (L x = 0 → x = 0)) :
    Convex.IsPolytope (slicedPolyhedron A L) := by
  rcases (slicedPolyhedron A L).eq_empty_or_nonempty with h_emp | hne
  · rw [h_emp]; exact Convex.isPolytope_empty
  have hpoly : TauCeti.IsConvexPolyhedron (slicedPolyhedron A L) := by
    rw [slicedPolyhedron_eq_setOf_le]; exact TauCeti.isConvexPolyhedron_setOf_forall _
  refine (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp ⟨hne, ?_, hpoly⟩).2
  let S : Set (n → ℝ) := {x | ∀ r, 0 ≤ (A *ᵥ x) r} ∩ Metric.sphere (0 : n → ℝ) 1
  have hS_closed : IsClosed S := by
    refine IsClosed.inter ?_ Metric.isClosed_sphere
    rw [show {x : n → ℝ | ∀ r, 0 ≤ (A *ᵥ x) r} =
      ⋂ r : m, (fun x : n → ℝ ↦ (A *ᵥ x) r) ⁻¹' Set.Ici (0 : ℝ) from by ext; simp]
    exact isClosed_iInter fun r ↦ isClosed_Ici.preimage
      (LinearMap.proj r ∘ₗ A.mulVecLin).continuous_of_finiteDimensional
  have hS_comp : IsCompact S := Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨hS_closed, Metric.isBounded_sphere.subset Set.inter_subset_right⟩
  have hS_ne : S.Nonempty := by
    obtain ⟨x, hx⟩ := hne; rw [mem_slicedPolyhedron_iff] at hx
    have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr fun h ↦ by simp [h] at hx
    refine ⟨‖x‖⁻¹ • x, fun r ↦ ?_, ?_⟩
    · rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hnorm.le) (hx.1 r)
    · rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hnorm.ne']
  obtain ⟨u, huS, hu_min⟩ :=
    hS_comp.exists_isMinOn hS_ne L.continuous_of_finiteDimensional.continuousOn
  have hu_ne0 : u ≠ 0 := fun h ↦ by
    have hs := huS.2; rw [h, Metric.mem_sphere, dist_zero_right, norm_zero] at hs
    exact one_ne_zero hs.symm
  have hu_pos : 0 < L u :=
    lt_of_le_of_ne (hL u huS.1).1 fun h0 ↦ hu_ne0 ((hL u huS.1).2 h0.symm)
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_slicedPolyhedron A L,
    Metric.isBounded_iff_subset_closedBall (0 : n → ℝ) |>.mpr ⟨(L u)⁻¹, fun x hx ↦ ?_⟩⟩
  rw [mem_slicedPolyhedron_iff] at hx
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr fun h ↦ by simp [h] at hx
  have hle : L u ≤ L (‖x‖⁻¹ • x) := hu_min ⟨fun r ↦ by
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hnorm.le) (hx.1 r), by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hnorm.ne']⟩
  rw [map_smul, smul_eq_mul, hx.2, mul_one] at hle
  rw [Metric.mem_closedBall, dist_zero_right]; exact (le_inv_comm₀ hu_pos hnorm).mp hle

/-- Strict positivity on a sliced polyhedron `slicedPolyhedron A L` with prescribed zero locus `Z`
is invariant under maximal-minor sign equivalence whenever `L` is positive on both cones away
from `0`. -/
theorem slicedPolyhedron_strict_positivity_iff_of_sign_det_eq {m n : Type*} [Finite m] [Fintype n]
    [DecidableEq n] {A A' : Matrix m n ℝ} {L : (n → ℝ) →ₗ[ℝ] ℝ}
    (hfull : ∃ I₀ : n → m, (A.submatrix I₀ id).det ≠ 0)
    (hsign : ∀ I : n → m,
      SignType.sign (A.submatrix I id).det = SignType.sign (A'.submatrix I id).det)
    (hL : ∀ x, (∀ r, 0 ≤ (A *ᵥ x) r) → 0 ≤ L x ∧ (L x = 0 → x = 0))
    (hL' : ∀ x', (∀ r, 0 ≤ (A' *ᵥ x') r) → 0 ≤ L x' ∧ (L x' = 0 → x' = 0))
    (Z : Set m) (s : m) :
    (∃ x ∈ slicedPolyhedron A L, (∀ r ∈ Z, (A *ᵥ x) r = 0) ∧ 0 < (A *ᵥ x) s) ↔
      (∃ x' ∈ slicedPolyhedron A' L, (∀ r ∈ Z, (A' *ᵥ x') r = 0) ∧ 0 < (A' *ᵥ x') s) := by
  have hmp : ∀ {B B' : Matrix m n ℝ}, (∃ I₀ : n → m, (B.submatrix I₀ id).det ≠ 0) →
      (∀ I : n → m,
        SignType.sign (B.submatrix I id).det = SignType.sign (B'.submatrix I id).det) →
      (∀ x', (∀ r, 0 ≤ (B' *ᵥ x') r) → 0 ≤ L x' ∧ (L x' = 0 → x' = 0)) →
      (∃ x ∈ slicedPolyhedron B L, (∀ r ∈ Z, (B *ᵥ x) r = 0) ∧ 0 < (B *ᵥ x) s) →
      ∃ x' ∈ slicedPolyhedron B' L, (∀ r ∈ Z, (B' *ᵥ x') r = 0) ∧ 0 < (B' *ᵥ x') s := by
    intro B B' hB_full hB_sign hLB' ⟨x, hx, hxZ, hxs⟩
    rw [mem_slicedPolyhedron_iff] at hx
    obtain ⟨y', hy'_nn, hy'_Z, hy'_s⟩ :=
      (cone_strict_feasibility_of_sign_det_eq hB_full hB_sign Z s).mp ⟨x, hx.1, hxZ, hxs⟩
    have hLy'_pos : 0 < L y' := lt_of_le_of_ne (hLB' y' hy'_nn).1 fun h0 ↦ by
      have hy'0 : y' = 0 := (hLB' y' hy'_nn).2 h0.symm; simp [hy'0] at hy'_s
    refine ⟨(L y')⁻¹ • y', mem_slicedPolyhedron_iff.mpr ⟨fun r ↦ ?_, ?_⟩, fun r hr ↦ ?_, ?_⟩
    · rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hLy'_pos.le) (hy'_nn r)
    · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hLy'_pos.ne']
    · rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hy'_Z r hr, mul_zero]
    · rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_pos (inv_pos.mpr hLy'_pos) hy'_s
  exact ⟨hmp hfull hsign hL',
    hmp (submatrix_det_ne_zero_transfer hfull hsign) (fun I ↦ (hsign I).symm) hL⟩

/-- Specialization of `slicedPolyhedron_strict_positivity_iff_of_sign_det_eq` to `Z = ∅`. -/
theorem slicedPolyhedron_positivity_iff_of_sign_det_eq {m n : Type*} [Finite m] [Fintype n]
    [DecidableEq n] {A A' : Matrix m n ℝ} {L : (n → ℝ) →ₗ[ℝ] ℝ}
    (hfull : ∃ I₀ : n → m, (A.submatrix I₀ id).det ≠ 0)
    (hsign : ∀ I : n → m,
      SignType.sign (A.submatrix I id).det = SignType.sign (A'.submatrix I id).det)
    (hL : ∀ x, (∀ r, 0 ≤ (A *ᵥ x) r) → 0 ≤ L x ∧ (L x = 0 → x = 0))
    (hL' : ∀ x', (∀ r, 0 ≤ (A' *ᵥ x') r) → 0 ≤ L x' ∧ (L x' = 0 → x' = 0))
    (s : m) :
    (∃ x ∈ slicedPolyhedron A L, 0 < (A *ᵥ x) s) ↔
      (∃ x' ∈ slicedPolyhedron A' L, 0 < (A' *ᵥ x') s) := by
  simpa using slicedPolyhedron_strict_positivity_iff_of_sign_det_eq hfull hsign hL hL' ∅ s

/-- Nonemptiness of a sliced polyhedron `slicedPolyhedron A L` is invariant under maximal-minor
sign equivalence. -/
theorem slicedPolyhedron_nonempty_iff_of_sign_det_eq {m n : Type*} [Finite m] [Fintype n]
    [DecidableEq n] {A A' : Matrix m n ℝ} {L : (n → ℝ) →ₗ[ℝ] ℝ}
    (hfull : ∃ I₀ : n → m, (A.submatrix I₀ id).det ≠ 0)
    (hsign : ∀ I : n → m,
      SignType.sign (A.submatrix I id).det = SignType.sign (A'.submatrix I id).det)
    (hL : ∀ x, (∀ r, 0 ≤ (A *ᵥ x) r) → 0 ≤ L x ∧ (L x = 0 → x = 0))
    (hL' : ∀ x', (∀ r, 0 ≤ (A' *ᵥ x') r) → 0 ≤ L x' ∧ (L x' = 0 → x' = 0)) :
    (slicedPolyhedron A L).Nonempty ↔ (slicedPolyhedron A' L).Nonempty := by
  have hmp : ∀ {B B' : Matrix m n ℝ}, (∃ I₀ : n → m, (B.submatrix I₀ id).det ≠ 0) →
      (∀ I : n → m,
        SignType.sign (B.submatrix I id).det = SignType.sign (B'.submatrix I id).det) →
      (∀ x, (∀ r, 0 ≤ (B *ᵥ x) r) → 0 ≤ L x ∧ (L x = 0 → x = 0)) →
      (∀ x', (∀ r, 0 ≤ (B' *ᵥ x') r) → 0 ≤ L x' ∧ (L x' = 0 → x' = 0)) →
      (slicedPolyhedron B L).Nonempty → (slicedPolyhedron B' L).Nonempty := by
    intro B B' ⟨I₀, hI₀⟩ hB_sign hLB hLB' ⟨x, hx⟩
    rw [mem_slicedPolyhedron_iff] at hx
    have hx_ne0 : x ≠ 0 := fun h ↦ by simp [h] at hx
    obtain ⟨s, hs⟩ : ∃ s : m, (B *ᵥ x) s ≠ 0 := by
      by_contra hall; push Not at hall
      exact hx_ne0 (mulVec_eq_zero_of_submatrix_det_ne_zero hI₀ (funext hall))
    obtain ⟨x', hx', _⟩ :=
      (slicedPolyhedron_positivity_iff_of_sign_det_eq ⟨I₀, hI₀⟩ hB_sign hLB hLB' s).mp
        ⟨x, mem_slicedPolyhedron_iff.mpr hx, lt_of_le_of_ne (hx.1 s) hs.symm⟩
    exact ⟨x', hx'⟩
  exact ⟨hmp hfull hsign hL hL',
    hmp (submatrix_det_ne_zero_transfer hfull hsign) (fun I ↦ (hsign I).symm) hL' hL⟩

private lemma isFace_slicedPolyhedron_eq_interZeroSet {m n : Type*} [Finite m] [Fintype n]
    (A : Matrix m n ℝ) (L : (n → ℝ) →ₗ[ℝ] ℝ) {F : Set (n → ℝ)}
    (hF : Convex.IsFace (slicedPolyhedron A L) F) (hFne : F.Nonempty) :
    F = interZeroSet A (slicedPolyhedron A L) (coneZeroSet A F) := by
  conv_lhs => rw [Convex.isFace_eq_inter_tight_defining (slicedAffFun A L)
    (slicedPolyhedron_eq_setOf_le A L) hF hFne]
  ext x; simp only [interZeroSet, coneZeroSet, Set.mem_ofPred_eq, and_congr_right_iff]
  intro hxP; rw [Sum.forall]
  have hsum_inl : ∀ (r : m) (y : n → ℝ), slicedAffFun A L (Sum.inl r) y = -(A *ᵥ y) r :=
    fun r y ↦ by simp [slicedAffFun, Matrix.mulVec, dotProduct]
  refine ⟨fun h r hr ↦ neg_eq_zero.mp (by
      rw [← hsum_inl r x]
      exact h.1 r fun y hy ↦ (by rw [hsum_inl r y, neg_eq_zero]; exact hr y hy)),
    fun h ↦ ⟨fun r hr ↦ ?_, fun b ↦ ?_⟩⟩
  · rw [hsum_inl r x, neg_eq_zero]; exact h r fun y hy ↦ neg_eq_zero.mp (hsum_inl r y ▸ hr y hy)
  · have hxL := (mem_slicedPolyhedron_iff.mp hxP).2
    cases b <;> simp [slicedAffFun, hxL]

private lemma slicedFace_nonempty_of_isFace {m n : Type*} [Finite m] [Fintype n]
    [DecidableEq n] {A A' : Matrix m n ℝ} {L : (n → ℝ) →ₗ[ℝ] ℝ}
    (hfull : ∃ I₀ : n → m, (A.submatrix I₀ id).det ≠ 0)
    (hsign : ∀ I : n → m,
      SignType.sign (A.submatrix I id).det = SignType.sign (A'.submatrix I id).det)
    (hL : ∀ x, (∀ r, 0 ≤ (A *ᵥ x) r) → 0 ≤ L x ∧ (L x = 0 → x = 0))
    (hL' : ∀ x', (∀ r, 0 ≤ (A' *ᵥ x') r) → 0 ≤ L x' ∧ (L x' = 0 → x' = 0))
    {F : Set (n → ℝ)} (hF : Convex.IsFace (slicedPolyhedron A L) F) (hFne : F.Nonempty) :
    (interZeroSet A' (slicedPolyhedron A' L) (coneZeroSet A F)).Nonempty := by
  obtain ⟨I₀, hI₀⟩ := hfull; obtain ⟨x, hxF⟩ := hFne
  have hxP := hF.subset hxF; rw [mem_slicedPolyhedron_iff] at hxP
  have hx_ne0 : x ≠ 0 := fun h ↦ by simp [h] at hxP
  obtain ⟨s, hs⟩ : ∃ s : m, (A *ᵥ x) s ≠ 0 := by
    by_contra hall; push Not at hall
    exact hx_ne0 (mulVec_eq_zero_of_submatrix_det_ne_zero hI₀ (funext hall))
  obtain ⟨x', hx'P, hx'Z, _⟩ :=
    (slicedPolyhedron_strict_positivity_iff_of_sign_det_eq ⟨I₀, hI₀⟩ hsign hL hL'
      (coneZeroSet A F) s).mp ⟨x, mem_slicedPolyhedron_iff.mpr hxP,
        fun r hr ↦ hr x hxF, lt_of_le_of_ne (hxP.1 s) hs.symm⟩
  exact ⟨x', hx'P, hx'Z⟩

/-- **Chirotope invariance of sliced-polyhedron face posets.** If `A, A' : Matrix m n ℝ` have
full column rank and identical `n × n` minor signs, and `L : (n → ℝ) →ₗ[ℝ] ℝ` is positive on
both cones away from `0`, then the face lattices of `slicedPolyhedron A L` and
`slicedPolyhedron A' L` are canonically order-isomorphic. -/
noncomputable def slicedPolyhedronFaceOrderIso {m n : Type*} [Finite m]
    [Fintype n] [DecidableEq n] {A A' : Matrix m n ℝ} {L : (n → ℝ) →ₗ[ℝ] ℝ}
    (hfull : ∃ I₀ : n → m, (A.submatrix I₀ id).det ≠ 0)
    (hsign : ∀ I : n → m,
      SignType.sign (A.submatrix I id).det = SignType.sign (A'.submatrix I id).det)
    (hL : ∀ x, (∀ r, 0 ≤ (A *ᵥ x) r) → 0 ≤ L x ∧ (L x = 0 → x = 0))
    (hL' : ∀ x', (∀ r, 0 ≤ (A' *ᵥ x') r) → 0 ≤ L x' ∧ (L x' = 0 → x' = 0)) :
    {F : Set (n → ℝ) // Convex.IsFace (slicedPolyhedron A L) F} ≃o
      {F' : Set (n → ℝ) // Convex.IsFace (slicedPolyhedron A' L) F'} :=
  zeroSetFaceOrderIso A A' (slicedPolyhedron A L) (slicedPolyhedron A' L)
    (fun _ hx ↦ (mem_slicedPolyhedron_iff.mp hx).1)
    (fun _ hx ↦ (mem_slicedPolyhedron_iff.mp hx).1)
    (fun hF hFne ↦ slicedFace_nonempty_of_isFace hfull hsign hL hL' hF hFne)
    (fun hF' hF'ne ↦ slicedFace_nonempty_of_isFace
      (submatrix_det_ne_zero_transfer hfull hsign) (fun I ↦ (hsign I).symm) hL' hL hF' hF'ne)
    (fun hF hFne ↦ isFace_slicedPolyhedron_eq_interZeroSet A L hF hFne)
    (fun hF' hF'ne ↦ isFace_slicedPolyhedron_eq_interZeroSet A' L hF' hF'ne)
    (fun hF _ ↦ coneZeroSet_interZeroSet_eq (fun _ hx ↦ (mem_slicedPolyhedron_iff.mp hx).1)
      (fun Z s ↦
        (slicedPolyhedron_strict_positivity_iff_of_sign_det_eq hfull hsign hL hL' Z s).mp)
      hF.subset)
    (fun hF' _ ↦ coneZeroSet_interZeroSet_eq (fun _ hx ↦ (mem_slicedPolyhedron_iff.mp hx).1)
      (fun Z s ↦
        (slicedPolyhedron_strict_positivity_iff_of_sign_det_eq hfull hsign hL hL' Z s).mpr)
      hF'.subset)

@[simp]
theorem slicedPolyhedronFaceOrderIso_empty {m n : Type*} [Finite m] [Fintype n]
    [DecidableEq n] {A A' : Matrix m n ℝ} {L : (n → ℝ) →ₗ[ℝ] ℝ}
    (hfull : ∃ I₀ : n → m, (A.submatrix I₀ id).det ≠ 0)
    (hsign : ∀ I : n → m,
      SignType.sign (A.submatrix I id).det = SignType.sign (A'.submatrix I id).det)
    (hL : ∀ x, (∀ r, 0 ≤ (A *ᵥ x) r) → 0 ≤ L x ∧ (L x = 0 → x = 0))
    (hL' : ∀ x', (∀ r, 0 ≤ (A' *ᵥ x') r) → 0 ≤ L x' ∧ (L x' = 0 → x' = 0)) :
    (slicedPolyhedronFaceOrderIso hfull hsign hL hL'
      ⟨(∅ : Set (n → ℝ)), Convex.isFace_empty _⟩).val = ∅ := by
  dsimp [slicedPolyhedronFaceOrderIso, zeroSetFaceOrderIso]
  exact zeroSetFaceMap_empty A A' _ _ (fun _ hx ↦ (mem_slicedPolyhedron_iff.mp hx).1)

theorem slicedPolyhedronFaceOrderIso_apply_of_nonempty {m n : Type*} [Finite m]
    [Fintype n] [DecidableEq n] {A A' : Matrix m n ℝ} {L : (n → ℝ) →ₗ[ℝ] ℝ}
    (hfull : ∃ I₀ : n → m, (A.submatrix I₀ id).det ≠ 0)
    (hsign : ∀ I : n → m,
      SignType.sign (A.submatrix I id).det = SignType.sign (A'.submatrix I id).det)
    (hL : ∀ x, (∀ r, 0 ≤ (A *ᵥ x) r) → 0 ≤ L x ∧ (L x = 0 → x = 0))
    (hL' : ∀ x', (∀ r, 0 ≤ (A' *ᵥ x') r) → 0 ≤ L x' ∧ (L x' = 0 → x' = 0))
    {F : Set (n → ℝ)} (hF : Convex.IsFace (slicedPolyhedron A L) F) (hFne : F.Nonempty) :
    (slicedPolyhedronFaceOrderIso hfull hsign hL hL' ⟨F, hF⟩).val =
      {x' ∈ slicedPolyhedron A' L | ∀ r, (∀ y ∈ F, (A *ᵥ y) r = 0) → (A' *ᵥ x') r = 0} := by
  dsimp [slicedPolyhedronFaceOrderIso, zeroSetFaceOrderIso]
  exact zeroSetFaceMap_apply_of_nonempty A A' _ _
    (fun _ hx ↦ (mem_slicedPolyhedron_iff.mp hx).1) hF hFne

@[simp]
theorem slicedPolyhedronFaceOrderIso_symm_empty {m n : Type*} [Finite m]
    [Fintype n] [DecidableEq n] {A A' : Matrix m n ℝ} {L : (n → ℝ) →ₗ[ℝ] ℝ}
    (hfull : ∃ I₀ : n → m, (A.submatrix I₀ id).det ≠ 0)
    (hsign : ∀ I : n → m,
      SignType.sign (A.submatrix I id).det = SignType.sign (A'.submatrix I id).det)
    (hL : ∀ x, (∀ r, 0 ≤ (A *ᵥ x) r) → 0 ≤ L x ∧ (L x = 0 → x = 0))
    (hL' : ∀ x', (∀ r, 0 ≤ (A' *ᵥ x') r) → 0 ≤ L x' ∧ (L x' = 0 → x' = 0)) :
    ((slicedPolyhedronFaceOrderIso hfull hsign hL hL').symm
      ⟨(∅ : Set (n → ℝ)), Convex.isFace_empty _⟩).val = ∅ := by
  dsimp [slicedPolyhedronFaceOrderIso, zeroSetFaceOrderIso]
  exact zeroSetFaceMap_empty A' A _ _ (fun _ hx ↦ (mem_slicedPolyhedron_iff.mp hx).1)

theorem slicedPolyhedronFaceOrderIso_symm_apply_of_nonempty {m n : Type*} [Finite m]
    [Fintype n] [DecidableEq n] {A A' : Matrix m n ℝ} {L : (n → ℝ) →ₗ[ℝ] ℝ}
    (hfull : ∃ I₀ : n → m, (A.submatrix I₀ id).det ≠ 0)
    (hsign : ∀ I : n → m,
      SignType.sign (A.submatrix I id).det = SignType.sign (A'.submatrix I id).det)
    (hL : ∀ x, (∀ r, 0 ≤ (A *ᵥ x) r) → 0 ≤ L x ∧ (L x = 0 → x = 0))
    (hL' : ∀ x', (∀ r, 0 ≤ (A' *ᵥ x') r) → 0 ≤ L x' ∧ (L x' = 0 → x' = 0))
    {F' : Set (n → ℝ)} (hF' : Convex.IsFace (slicedPolyhedron A' L) F') (hF'ne : F'.Nonempty) :
    ((slicedPolyhedronFaceOrderIso hfull hsign hL hL').symm ⟨F', hF'⟩).val =
      {x ∈ slicedPolyhedron A L | ∀ r, (∀ y' ∈ F', (A' *ᵥ y') r = 0) → (A *ᵥ x) r = 0} := by
  dsimp [slicedPolyhedronFaceOrderIso, zeroSetFaceOrderIso]
  exact zeroSetFaceMap_apply_of_nonempty A' A _ _
    (fun _ hx ↦ (mem_slicedPolyhedron_iff.mp hx).1) hF' hF'ne

/-- Sliced polyhedra `slicedPolyhedron A L` and `slicedPolyhedron A' L` defined by matrices with
identical maximal-minor signs (and cone-positive `L`) are combinatorially equivalent. -/
theorem slicedPolyhedron_combinatoriallyEquivalent_of_sign_det_eq {m n : Type*} [Finite m]
    [Fintype n] [DecidableEq n] {A A' : Matrix m n ℝ} {L : (n → ℝ) →ₗ[ℝ] ℝ}
    (hfull : ∃ I₀ : n → m, (A.submatrix I₀ id).det ≠ 0)
    (hsign : ∀ I : n → m,
      SignType.sign (A.submatrix I id).det = SignType.sign (A'.submatrix I id).det)
    (hL : ∀ x, (∀ r, 0 ≤ (A *ᵥ x) r) → 0 ≤ L x ∧ (L x = 0 → x = 0))
    (hL' : ∀ x', (∀ r, 0 ≤ (A' *ᵥ x') r) → 0 ≤ L x' ∧ (L x' = 0 → x' = 0)) :
    Convex.CombinatoriallyEquivalent (slicedPolyhedron A L) (slicedPolyhedron A' L) :=
  ⟨slicedPolyhedronFaceOrderIso hfull hsign hL hL'⟩

end SlicedPolyhedron

/-! ### 4. Affine Dimension Invariance Under Face-Poset Isomorphism -/

section AffineDimInvariance

private lemma nonempty_map_iff_of_face_orderIso {E E' : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup E'] [Module ℝ E'] [TopologicalSpace E']
    {P : Set E} {Q : Set E'}
    (e : {F : Set E // Convex.IsFace P F} ≃o {F' : Set E' // Convex.IsFace Q F'})
    (F : {F : Set E // Convex.IsFace P F}) :
    (e F).val.Nonempty ↔ F.val.Nonempty := by
  have h0 : e ⟨∅, Convex.isFace_empty P⟩ = ⟨∅, Convex.isFace_empty Q⟩ := by
    apply Subtype.ext
    have hle : (⟨∅, Convex.isFace_empty P⟩ : {F : Set E // Convex.IsFace P F}) ≤
        e.symm ⟨∅, Convex.isFace_empty Q⟩ := Set.empty_subset _
    have hle' := e.map_rel_iff.mpr hle; rw [e.apply_symm_apply] at hle'
    exact Set.subset_empty_iff.mp hle'
  rw [← Set.ne_empty_iff_nonempty, ← Set.ne_empty_iff_nonempty]
  refine ⟨fun hne hF0 ↦ hne ?_, fun hne hF'0 ↦ hne ?_⟩
  · have hFsub : F = ⟨∅, Convex.isFace_empty P⟩ := Subtype.ext hF0; rw [hFsub, h0]
  · have hFe : e F = e ⟨∅, Convex.isFace_empty P⟩ := by rw [h0]; exact Subtype.ext hF'0
    exact congrArg Subtype.val (e.injective hFe)

private lemma affineDim_le_of_face_orderIso {E E' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {P : Set E} {Q : Set E'}
    (hP : Convex.IsPolytope P) (hPne : P.Nonempty) (hQ : Convex.IsPolytope Q)
    (e : {F : Set E // Convex.IsFace P F} ≃o {F' : Set E' // Convex.IsFace Q F'}) :
    Convex.affineDim P ≤ Convex.affineDim Q := by
  have hchain : ∀ k : ℕ, k ≤ Convex.affineDim P →
      ∃ (F : Set E) (hF : Convex.IsKFace P k F), k ≤ Convex.affineDim (e ⟨F, hF.1⟩).val := by
    intro k; induction k with
    | zero =>
      intro _
      have hex_ne : (P.extremePoints ℝ).Nonempty := by
        by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
        exact hPne.ne_empty (by rw [hP.convexHull_extremePoints, h, convexHull_empty])
      obtain ⟨v, hv⟩ := hex_ne
      exact ⟨{v}, Convex.isKFace_iff.mpr ⟨(hP.isFace_iff_isExtreme (convex_singleton v)).mpr
        (isExtreme_singleton.mpr hv), Set.singleton_nonempty v, Convex.affineDim_singleton v⟩,
        Nat.zero_le _⟩
    | succ k ih =>
      intro hk_le
      obtain ⟨F, hF, hdimF⟩ := ih (Nat.le_of_succ_le hk_le)
      obtain ⟨G, hFG, hG⟩ := Convex.exists_isKFace_succ_of_isKFace hP hF (Nat.lt_of_succ_le hk_le)
      have hFG_ne : F ≠ G := fun heq ↦ by have := hF.2.2; rw [heq, hG.2.2] at this; omega
      have hlt : Convex.affineDim (e ⟨F, hF.1⟩).val < Convex.affineDim (e ⟨G, hG.1⟩).val :=
        Convex.affineDim_lt_of_isFace_ne (hQ.of_isFace (e ⟨G, hG.1⟩).property).convex
          ((e ⟨F, hF.1⟩).property.mono (e ⟨G, hG.1⟩).property.subset (e.monotone hFG))
          ((nonempty_map_iff_of_face_orderIso e ⟨F, hF.1⟩).mpr hF.2.1)
          (fun heq ↦ hFG_ne (congrArg Subtype.val (e.injective (Subtype.ext heq))))
      exact ⟨G, hG, by omega⟩
  obtain ⟨F, hF, hdim⟩ := hchain (Convex.affineDim P) le_rfl
  exact hdim.trans (Convex.affineDim_mono (e ⟨F, hF.1⟩).property.subset)

/-- **Affine dimension invariance under face-poset isomorphism.** If `P ⊆ E` and `Q ⊆ E'` are
nonempty convex polytopes in finite-dimensional real normed spaces whose face lattices are
order-isomorphic, then `Convex.affineDim P = Convex.affineDim Q`. -/
theorem affineDim_eq_of_face_orderIso {E E' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {P : Set E} {Q : Set E'}
    (hP : Convex.IsPolytope P) (hPne : P.Nonempty)
    (hQ : Convex.IsPolytope Q) (hQne : Q.Nonempty)
    (e : {F : Set E // Convex.IsFace P F} ≃o {F' : Set E' // Convex.IsFace Q F'}) :
    Convex.affineDim P = Convex.affineDim Q :=
  le_antisymm (affineDim_le_of_face_orderIso hP hPne hQ e)
    (affineDim_le_of_face_orderIso hQ hQne hP e.symm)

/-- Sliced polyhedra `slicedPolyhedron A L` and `slicedPolyhedron A' L` defined by matrices with
identical maximal-minor signs and cone-positive `L` have equal affine dimension when nonempty. -/
theorem slicedPolyhedron_affineDim_eq_of_sign_det_eq {m n : Type*} [Finite m] [Fintype n]
    [DecidableEq n] {A A' : Matrix m n ℝ} {L : (n → ℝ) →ₗ[ℝ] ℝ}
    (hfull : ∃ I₀ : n → m, (A.submatrix I₀ id).det ≠ 0)
    (hsign : ∀ I : n → m,
      SignType.sign (A.submatrix I id).det = SignType.sign (A'.submatrix I id).det)
    (hL : ∀ x, (∀ r, 0 ≤ (A *ᵥ x) r) → 0 ≤ L x ∧ (L x = 0 → x = 0))
    (hL' : ∀ x', (∀ r, 0 ≤ (A' *ᵥ x') r) → 0 ≤ L x' ∧ (L x' = 0 → x' = 0))
    (hne : (slicedPolyhedron A L).Nonempty) :
    Convex.affineDim (slicedPolyhedron A L) = Convex.affineDim (slicedPolyhedron A' L) :=
  affineDim_eq_of_face_orderIso (isPolytope_slicedPolyhedron A L hL) hne
    (isPolytope_slicedPolyhedron A' L hL')
    ((slicedPolyhedron_nonempty_iff_of_sign_det_eq hfull hsign hL hL').mp hne)
    (slicedPolyhedronFaceOrderIso hfull hsign hL hL')

end AffineDimInvariance

end OrientedMatroid

namespace Convex

/-- Combinatorially equivalent nonempty convex polytopes in a finite-dimensional real normed space
have equal affine dimension. -/
theorem CombinatoriallyEquivalent.affineDim_eq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P Q : Set E} (h : CombinatoriallyEquivalent P Q)
    (hP : IsPolytope P) (hPne : P.Nonempty) (hQ : IsPolytope Q) (hQne : Q.Nonempty) :
    affineDim P = affineDim Q :=
  OrientedMatroid.affineDim_eq_of_face_orderIso hP hPne hQ hQne h.some

end Convex

/-! ### 5. Concrete Positive and Single-Minor Sharpness Witnesses -/

namespace OrientedMatroid

section Witnesses

private lemma fin2_fin3_cases (P : (Fin 2 → Fin 3) → Prop) (h : ∀ a b : Fin 3, P ![a, b])
    (I : Fin 2 → Fin 3) : P I := by
  rw [show I = ![I 0, I 1] from by ext k; fin_cases k <;> rfl]
  exact h (I 0) (I 1)

private def sumCoordLinear : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1

private lemma sumCoordLinear_apply (x : Fin 2 → ℝ) : sumCoordLinear x = x 0 + x 1 := rfl

private def posWitnessA : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![2, -1], ![-1, 2], ![1, 1]]

private def posWitnessB : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![3, -1], ![-1, 2], ![1, 2]]

private lemma posWitness_hfull :
    ∃ I₀ : Fin 2 → Fin 3, (posWitnessA.submatrix I₀ id).det ≠ 0 := by
  refine ⟨Fin.castLE (by decide), ?_⟩
  rw [Matrix.det_fin_two]; simp [posWitnessA]; norm_num

private lemma sign_eq_of_cases {a b : ℝ}
    (h : (a = 0 ∧ b = 0) ∨ (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0)) :
    SignType.sign a = SignType.sign b := by
  rcases h with ⟨rfl, rfl⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rfl
  · rw [sign_pos ha, sign_pos hb]
  · rw [sign_neg ha, sign_neg hb]

private lemma posWitness_hsign : ∀ I : Fin 2 → Fin 3,
    SignType.sign (posWitnessA.submatrix I id).det =
      SignType.sign (posWitnessB.submatrix I id).det :=
  fin2_fin3_cases _ fun a b ↦ by
    fin_cases a <;> fin_cases b <;>
      (apply sign_eq_of_cases
       rw [Matrix.det_fin_two, Matrix.det_fin_two]
       simp only [Matrix.submatrix_apply, id_eq, posWitnessA, posWitnessB, Matrix.of_apply,
         Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
         Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one]
       norm_num)

private lemma posWitnessA_hL (x : Fin 2 → ℝ) (hx : ∀ r, 0 ≤ (posWitnessA *ᵥ x) r) :
    0 ≤ sumCoordLinear x ∧ (sumCoordLinear x = 0 → x = 0) := by
  have h0 := hx 0; have h1 := hx 1
  simp only [posWitnessA, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  rw [sumCoordLinear_apply]; refine ⟨by linarith, fun hsum ↦ ?_⟩
  ext i; fin_cases i <;> simp <;> linarith

private lemma posWitnessB_hL (x : Fin 2 → ℝ) (hx : ∀ r, 0 ≤ (posWitnessB *ᵥ x) r) :
    0 ≤ sumCoordLinear x ∧ (sumCoordLinear x = 0 → x = 0) := by
  have h0 := hx 0; have h1 := hx 1
  simp only [posWitnessB, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  rw [sumCoordLinear_apply]; refine ⟨by linarith, fun hsum ↦ ?_⟩
  ext i; fin_cases i <;> simp <;> linarith

/-- **Positive witness**: there exist distinct `3 × 2` real matrices `A ≠ A'` with full column
rank and identical `2 × 2` minor signs whose cones and sliced polytopes are distinct, yet their
cone face posets and sliced-polytope face posets are order-isomorphic and their sliced polytopes
have equal affine dimension. -/
theorem exists_cone_and_slicedPolyhedron_face_orderIso_ne :
    ∃ (A A' : Matrix (Fin 3) (Fin 2) ℝ) (L : (Fin 2 → ℝ) →ₗ[ℝ] ℝ),
      A ≠ A' ∧
      (∃ I₀ : Fin 2 → Fin 3, (A.submatrix I₀ id).det ≠ 0) ∧
      (∀ I : Fin 2 → Fin 3,
        SignType.sign (A.submatrix I id).det = SignType.sign (A'.submatrix I id).det) ∧
      slicedPolyhedron A L ≠ slicedPolyhedron A' L ∧
      (slicedPolyhedron A L).Nonempty ∧ (slicedPolyhedron A' L).Nonempty ∧
      Convex.CombinatoriallyEquivalent
        {x : Fin 2 → ℝ | ∀ r, 0 ≤ (A *ᵥ x) r}
        {x : Fin 2 → ℝ | ∀ r, 0 ≤ (A' *ᵥ x) r} ∧
      Convex.CombinatoriallyEquivalent (slicedPolyhedron A L) (slicedPolyhedron A' L) ∧
      Convex.affineDim (slicedPolyhedron A L) = Convex.affineDim (slicedPolyhedron A' L) := by
  have hA_ne : (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∈ slicedPolyhedron posWitnessA sumCoordLinear :=
    mem_slicedPolyhedron_iff.mpr ⟨fun r ↦ by
      fin_cases r <;> simp [posWitnessA, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
        norm_num,
      by simp [sumCoordLinear_apply]; norm_num⟩
  have hB_ne : (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∈ slicedPolyhedron posWitnessB sumCoordLinear :=
    mem_slicedPolyhedron_iff.mpr ⟨fun r ↦ by
      fin_cases r <;> simp [posWitnessB, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
        norm_num,
      by simp [sumCoordLinear_apply]; norm_num⟩
  refine ⟨posWitnessA, posWitnessB, sumCoordLinear, ?_, posWitness_hfull, posWitness_hsign,
    ?_, ⟨_, hA_ne⟩, ⟨_, hB_ne⟩,
    cone_combinatoriallyEquivalent_of_sign_det_eq posWitness_hfull posWitness_hsign,
    slicedPolyhedron_combinatoriallyEquivalent_of_sign_det_eq
      posWitness_hfull posWitness_hsign posWitnessA_hL posWitnessB_hL,
    slicedPolyhedron_affineDim_eq_of_sign_det_eq
      posWitness_hfull posWitness_hsign posWitnessA_hL posWitnessB_hL ⟨_, hA_ne⟩⟩
  · intro h; have h00 := congrFun (congrFun h 0) 0; simp [posWitnessA, posWitnessB] at h00
  · intro h
    have hmem : (![1 / 4, 3 / 4] : Fin 2 → ℝ) ∈ slicedPolyhedron posWitnessB sumCoordLinear :=
      mem_slicedPolyhedron_iff.mpr ⟨fun r ↦ by
        fin_cases r <;> simp [posWitnessB, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
          norm_num,
        by simp [sumCoordLinear_apply]; norm_num⟩
    rw [← h, mem_slicedPolyhedron_iff] at hmem; have h0 := hmem.1 0
    simp [posWitnessA, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0; norm_num at h0

private def sharpWitnessA : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![1, 1]]

private def sharpWitnessB : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![1, -1]]

/-- **Sharpness witness (general-position strict feasibility)**: there exist `3 × 2` real
matrices `A, B` with all `2 × 2` minors on distinct rows nonzero whose minor signs agree on
every `I : Fin 2 → Fin 3` except those with range `{0, 2}`, yet strict cone feasibility on
`Z = {0}` with target `s = 2` holds for `A` and fails for `B`. -/
theorem exists_single_minor_sign_diff_strict_feasibility_ne :
    ∃ (A B : Matrix (Fin 3) (Fin 2) ℝ),
      (∃ I₀ : Fin 2 → Fin 3, (A.submatrix I₀ id).det ≠ 0) ∧
      (∃ I₁ : Fin 2 → Fin 3, (B.submatrix I₁ id).det ≠ 0) ∧
      (∀ I : Fin 2 → Fin 3, Function.Injective I → (A.submatrix I id).det ≠ 0) ∧
      (∀ I : Fin 2 → Fin 3, Function.Injective I → (B.submatrix I id).det ≠ 0) ∧
      (∀ I : Fin 2 → Fin 3, Set.range I ≠ ({0, 2} : Set (Fin 3)) →
        SignType.sign (A.submatrix I id).det = SignType.sign (B.submatrix I id).det) ∧
      (∃ x : Fin 2 → ℝ, (∀ r, 0 ≤ (A *ᵥ x) r) ∧ (∀ r ∈ ({0} : Set (Fin 3)), (A *ᵥ x) r = 0) ∧
        0 < (A *ᵥ x) 2) ∧
      ¬ (∃ x' : Fin 2 → ℝ, (∀ r, 0 ≤ (B *ᵥ x') r) ∧
        (∀ r ∈ ({0} : Set (Fin 3)), (B *ᵥ x') r = 0) ∧ 0 < (B *ᵥ x') 2) := by
  refine ⟨sharpWitnessA, sharpWitnessB,
    ⟨Fin.castLE (by decide), by rw [Matrix.det_fin_two]; simp [sharpWitnessA]⟩,
    ⟨Fin.castLE (by decide), by rw [Matrix.det_fin_two]; simp [sharpWitnessB]⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · refine fin2_fin3_cases _ fun a b hI ↦ ?_
    fin_cases a <;> fin_cases b <;>
      first
        | exact absurd (@hI 0 1 rfl) (by decide)
        | (rw [Matrix.det_fin_two]; simp [sharpWitnessA])
  · refine fin2_fin3_cases _ fun a b hI ↦ ?_
    fin_cases a <;> fin_cases b <;>
      first
        | exact absurd (@hI 0 1 rfl) (by decide)
        | (rw [Matrix.det_fin_two]; simp [sharpWitnessB])
  · refine fin2_fin3_cases _ fun a b hrange ↦ ?_
    by_cases h02 : (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)
    · exfalso; apply hrange; ext k
      rcases h02 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases k <;> simp
    · fin_cases a <;> fin_cases b <;>
        first
          | (exfalso; apply h02; decide)
          | (apply sign_eq_of_cases
             rw [Matrix.det_fin_two, Matrix.det_fin_two]
             simp only [Matrix.submatrix_apply, id_eq, sharpWitnessA, sharpWitnessB,
               Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
               Matrix.cons_val_fin_one, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one]
             norm_num)
  · refine ⟨![0, 1], fun r ↦ ?_, fun r hr ↦ ?_, ?_⟩
    · fin_cases r <;> simp [sharpWitnessA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · rw [Set.mem_singleton_iff.mp hr]
      simp [sharpWitnessA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [sharpWitnessA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rintro ⟨x, hx_nn, hx_Z, hx_2⟩
    have hx0 : (sharpWitnessB *ᵥ x) 0 = 0 := hx_Z 0 (Set.mem_singleton 0)
    have hx1 : 0 ≤ (sharpWitnessB *ᵥ x) 1 := hx_nn 1
    simp only [sharpWitnessB, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul, zero_mul,
      add_zero, zero_add] at hx0 hx1 hx_2
    linarith

private def dimDropWitnessA : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![2, 0]]

private def dimDropWitnessB : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![-1, 0]]

private lemma dimDropWitness_hL (M : Matrix (Fin 3) (Fin 2) ℝ)
    (h01 : ∀ x : Fin 2 → ℝ, (∀ r, 0 ≤ (M *ᵥ x) r) → 0 ≤ x 0 ∧ 0 ≤ x 1)
    (x : Fin 2 → ℝ) (hx : ∀ r, 0 ≤ (M *ᵥ x) r) :
    0 ≤ sumCoordLinear x ∧ (sumCoordLinear x = 0 → x = 0) := by
  obtain ⟨hx0, hx1⟩ := h01 x hx; rw [sumCoordLinear_apply]; refine ⟨by linarith, fun hsum ↦ ?_⟩
  ext i; fin_cases i <;> simp <;> linarith

private lemma dimDropWitnessA_hL : ∀ x : Fin 2 → ℝ,
    (∀ r, 0 ≤ (dimDropWitnessA *ᵥ x) r) → 0 ≤ sumCoordLinear x ∧ (sumCoordLinear x = 0 → x = 0) :=
  dimDropWitness_hL dimDropWitnessA fun x hx ↦ ⟨by
    simpa [dimDropWitnessA, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hx 0, by
    simpa [dimDropWitnessA, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hx 1⟩

private lemma dimDropWitnessB_hL : ∀ x : Fin 2 → ℝ,
    (∀ r, 0 ≤ (dimDropWitnessB *ᵥ x) r) → 0 ≤ sumCoordLinear x ∧ (sumCoordLinear x = 0 → x = 0) :=
  dimDropWitness_hL dimDropWitnessB fun x hx ↦ ⟨by
    simpa [dimDropWitnessB, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hx 0, by
    simpa [dimDropWitnessB, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hx 1⟩

private lemma dimDropWitnessB_cone_faces_linear (G₁ G₂ : Set (Fin 2 → ℝ))
    (hG₁ : Convex.IsFace {x | ∀ r, 0 ≤ (dimDropWitnessB *ᵥ x) r} G₁)
    (hG₂ : Convex.IsFace {x | ∀ r, 0 ≤ (dimDropWitnessB *ᵥ x) r} G₂) :
    G₁ ⊆ G₂ ∨ G₂ ⊆ G₁ := by
  let C : Set (Fin 2 → ℝ) := {x | ∀ r, 0 ≤ (dimDropWitnessB *ᵥ x) r}
  have hC_char : ∀ x : Fin 2 → ℝ, x ∈ C ↔ x 0 = 0 ∧ 0 ≤ x 1 := fun x ↦
    ⟨fun hx ↦ by
      have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
      simp only [dimDropWitnessB, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul, zero_mul, add_zero,
        zero_add, neg_mul] at h0 h1 h2
      exact ⟨by linarith, h1⟩,
    fun ⟨hx0, hx1⟩ r ↦ by
      fin_cases r <;>
        simp [dimDropWitnessB, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hx0, hx1]⟩
  have hclass : ∀ G : Set (Fin 2 → ℝ), Convex.IsFace C G → G = ∅ ∨ G = {0} ∨ G = C := by
    intro G hG; rcases G.eq_empty_or_nonempty with rfl | hGne
    · exact Or.inl rfl
    · right; obtain ⟨l, hGl⟩ := hG hGne; obtain ⟨x₀, hx₀⟩ := hGne
      have hx₀_pair : x₀ ∈ C ∧ ∀ y ∈ C, l y ≤ l x₀ := by rwa [hGl] at hx₀
      have hl01_le : l ![0, 1] ≤ 0 := by
        have hle := hx₀_pair.2 (x₀ + ![0, 1]) ((hC_char _).mpr
          ⟨by simp [((hC_char x₀).mp hx₀_pair.1).1],
           by simp; linarith [((hC_char x₀).mp hx₀_pair.1).2]⟩)
        rw [map_add] at hle; linarith
      have hx_scale (x : Fin 2 → ℝ) (hx : x ∈ C) : x = x 1 • ![0, 1] := by
        ext i; fin_cases i <;> simp [((hC_char x).mp hx).1]
      rcases lt_or_eq_of_le hl01_le with hlt | heq0
      · left; rw [hGl]; ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        refine ⟨fun ⟨hxC, hmax⟩ ↦ ?_, fun h ↦ h ▸ ⟨(hC_char 0).mpr ⟨rfl, le_rfl⟩, fun y hyC ↦ by
          rw [hx_scale y hyC, map_smul, smul_eq_mul, map_zero]
          exact mul_nonpos_of_nonneg_of_nonpos ((hC_char y).mp hyC).2 hlt.le⟩⟩
        have hle := hmax 0 ((hC_char 0).mpr ⟨rfl, le_rfl⟩)
        rw [hx_scale x hxC, map_smul, smul_eq_mul, map_zero] at hle
        have hx1_eq : x 1 = 0 :=
          le_antisymm (not_lt.mp fun hpos ↦ by nlinarith) ((hC_char x).mp hxC).2
        ext i; fin_cases i
        · exact ((hC_char x).mp hxC).1
        · exact hx1_eq
      · right; rw [hGl]; ext x; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
        intro hxC y hyC
        rw [hx_scale x hxC, hx_scale y hyC, map_smul, map_smul, smul_eq_mul, smul_eq_mul, heq0,
          mul_zero, mul_zero]
  rcases hclass G₁ hG₁ with rfl | rfl | rfl <;> rcases hclass G₂ hG₂ with rfl | rfl | rfl <;>
    first
      | exact Or.inl Set.Subset.rfl
      | exact Or.inl (Set.empty_subset _)
      | exact Or.inr (Set.empty_subset _)
      | exact Or.inl (Set.singleton_subset_iff.mpr ((hC_char 0).mpr ⟨rfl, le_rfl⟩))
      | exact Or.inr (Set.singleton_subset_iff.mpr ((hC_char 0).mpr ⟨rfl, le_rfl⟩))

/-- **Sharpness witness (face-poset non-isomorphism and dimension drop)**: there exist `3 × 2`
real matrices `A, B` of full column rank whose `2 × 2` minor signs agree on all pairs except
`{1, 2}`, yet strict positivity at `s = 0` holds for `A` and fails for `B`, the cone face posets
are not order-isomorphic, and the sliced polytopes under `L(x) = x₀ + x₁` have distinct affine
dimensions (`1 ≠ 0`) and are not combinatorially equivalent. -/
theorem exists_single_minor_sign_diff_face_posets_noniso :
    ∃ (A B : Matrix (Fin 3) (Fin 2) ℝ) (L : (Fin 2 → ℝ) →ₗ[ℝ] ℝ),
      (∃ I₀ : Fin 2 → Fin 3, (A.submatrix I₀ id).det ≠ 0) ∧
      (∃ I₁ : Fin 2 → Fin 3, (B.submatrix I₁ id).det ≠ 0) ∧
      (∀ I : Fin 2 → Fin 3, Set.range I ≠ ({1, 2} : Set (Fin 3)) →
        SignType.sign (A.submatrix I id).det = SignType.sign (B.submatrix I id).det) ∧
      (∃ x : Fin 2 → ℝ, (∀ r, 0 ≤ (A *ᵥ x) r) ∧ 0 < (A *ᵥ x) 0) ∧
      ¬ (∃ x' : Fin 2 → ℝ, (∀ r, 0 ≤ (B *ᵥ x') r) ∧ 0 < (B *ᵥ x') 0) ∧
      ¬ Convex.CombinatoriallyEquivalent
        {x : Fin 2 → ℝ | ∀ r, 0 ≤ (A *ᵥ x) r}
        {x : Fin 2 → ℝ | ∀ r, 0 ≤ (B *ᵥ x) r} ∧
      ¬ Convex.CombinatoriallyEquivalent (slicedPolyhedron A L) (slicedPolyhedron B L) ∧
      Convex.affineDim (slicedPolyhedron A L) ≠ Convex.affineDim (slicedPolyhedron B L) := by
  let PA := slicedPolyhedron dimDropWitnessA sumCoordLinear
  let PB := slicedPolyhedron dimDropWitnessB sumCoordLinear
  have h10 : (![1, 0] : Fin 2 → ℝ) ∈ PA := mem_slicedPolyhedron_iff.mpr ⟨fun r ↦ by
    fin_cases r <;> simp [dimDropWitnessA, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
    by simp [sumCoordLinear_apply]⟩
  have h01 : (![0, 1] : Fin 2 → ℝ) ∈ PA := mem_slicedPolyhedron_iff.mpr ⟨fun r ↦ by
    fin_cases r <;> simp [dimDropWitnessA, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
    by simp [sumCoordLinear_apply]⟩
  have hPB_ne : PB.Nonempty := ⟨![0, 1], mem_slicedPolyhedron_iff.mpr ⟨fun r ↦ by
    fin_cases r <;> simp [dimDropWitnessB, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
    by simp [sumCoordLinear_apply]⟩⟩
  have hdim_ne : Convex.affineDim PA ≠ Convex.affineDim PB := by
    have hPA_pos : Convex.affineDim PA ≠ 0 := fun h0 ↦ by
      rw [Convex.affineDim_eq_zero_iff_subsingleton] at h0
      have heq := congrFun (h0 h10 h01) 0; norm_num at heq
    have hPB_zero : Convex.affineDim PB = 0 := by
      rw [Convex.affineDim_eq_zero_iff_subsingleton]; intro x hx y hy
      have hsub (z : Fin 2 → ℝ) (hz : z ∈ PB) : z = ![0, 1] := by
        rw [mem_slicedPolyhedron_iff] at hz
        have hz0 := hz.1 0; have hz2 := hz.1 2; have hzs := hz.2
        simp only [dimDropWitnessB, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul, zero_mul, add_zero,
          neg_mul, sumCoordLinear_apply] at hz0 hz2 hzs
        ext i; fin_cases i <;> simp <;> linarith
      rw [hsub x hx, hsub y hy]
    omega
  refine ⟨dimDropWitnessA, dimDropWitnessB, sumCoordLinear,
    ⟨Fin.castLE (by decide), by rw [Matrix.det_fin_two]; simp [dimDropWitnessA]⟩,
    ⟨Fin.castLE (by decide), by rw [Matrix.det_fin_two]; simp [dimDropWitnessB]⟩,
    ?_, ?_, ?_, ?_, ?_, hdim_ne⟩
  · refine fin2_fin3_cases _ fun a b hrange ↦ ?_
    by_cases h12 : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)
    · exfalso; apply hrange; ext k
      rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases k <;> simp
    · fin_cases a <;> fin_cases b <;>
        first
          | (exfalso; apply h12; decide)
          | (apply sign_eq_of_cases
             rw [Matrix.det_fin_two, Matrix.det_fin_two]
             simp only [Matrix.submatrix_apply, id_eq, dimDropWitnessA, dimDropWitnessB,
               Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
               Matrix.cons_val_fin_one, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one]
             norm_num)
  · refine ⟨![1, 0], fun r ↦ ?_, ?_⟩
    · fin_cases r <;> simp [dimDropWitnessA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [dimDropWitnessA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rintro ⟨x, hx_nn, hx0⟩; have hx2 := hx_nn 2
    simp only [dimDropWitnessB, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul, zero_mul, add_zero,
      neg_mul] at hx0 hx2
    linarith
  · rintro ⟨e⟩
    let CA : Set (Fin 2 → ℝ) := {x | ∀ r, 0 ≤ (dimDropWitnessA *ᵥ x) r}
    have hF1 := isFace_inter_zeroSet dimDropWitnessA (Q := CA) (fun _ hx ↦ hx) {0}
    have hF2 := isFace_inter_zeroSet dimDropWitnessA (Q := CA) (fun _ hx ↦ hx) {1}
    rcases dimDropWitnessB_cone_faces_linear
        (e ⟨interZeroSet dimDropWitnessA CA {0}, hF1⟩).val
        (e ⟨interZeroSet dimDropWitnessA CA {1}, hF2⟩).val
        (e ⟨interZeroSet dimDropWitnessA CA {0}, hF1⟩).property
        (e ⟨interZeroSet dimDropWitnessA CA {1}, hF2⟩).property with hsub | hsub
    · have hle := e.map_rel_iff.mp hsub
      have h01' : (![0, 1] : Fin 2 → ℝ) ∈ interZeroSet dimDropWitnessA CA {0} :=
        ⟨fun r ↦ by
          fin_cases r <;> simp [dimDropWitnessA, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
         fun r hr ↦ by
          rw [Set.mem_singleton_iff.mp hr]; simp [dimDropWitnessA, Matrix.mulVec, dotProduct]⟩
      have hmem := (hle h01').2 1 (Set.mem_singleton 1)
      simp [dimDropWitnessA, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hmem
    · have hle := e.map_rel_iff.mp hsub
      have h10' : (![1, 0] : Fin 2 → ℝ) ∈ interZeroSet dimDropWitnessA CA {1} :=
        ⟨fun r ↦ by
          fin_cases r <;> simp [dimDropWitnessA, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
         fun r hr ↦ by
          rw [Set.mem_singleton_iff.mp hr]; simp [dimDropWitnessA, Matrix.mulVec, dotProduct]⟩
      have hmem := (hle h10').2 0 (Set.mem_singleton 0)
      simp [dimDropWitnessA, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hmem
  · intro heq
    exact hdim_ne (heq.affineDim_eq
      (isPolytope_slicedPolyhedron dimDropWitnessA sumCoordLinear dimDropWitnessA_hL) ⟨_, h10⟩
      (isPolytope_slicedPolyhedron dimDropWitnessB sumCoordLinear dimDropWitnessB_hL) hPB_ne)

end Witnesses

end OrientedMatroid
