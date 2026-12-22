module

public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.IntegerProgramming.VertexCone
public import Mathlib.Geometry.Convex.Cone.Dual
public import Mathlib.Geometry.Convex.Cone.Face.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import PaperLib.Geometry.Convex.PolyhedralCone.AdjacentRays
import PaperLib.Optimization.IntegerProgramming.IntegerHull.MinkowskiWeyl
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Geometry.Convex.Cone.FiniteGeneration

/-!
# Bimodular Integer Hulls and Veselov–Chirkov Vertex-Cone Theorems

This module develops unimodular vertex integrality (`Δ = 1`) and the Veselov–Chirkov geometric
characterization of extreme points of the integer hull of a bimodular (`Δ = 2`) vertex cone,
proved unconditionally under standard Lean axioms.

## Main declarations

- `Optimization.mem_intPoints_of_isSubdetBounded_one`,
  `Optimization.integerHull_eq_self_of_isSubdetBounded_one`: unimodular vertex integrality and
  integer-hull equality (`Δ = 1`).
- `Optimization.eq_or_exists_ray_of_mem_extremePoints_integerHull`,
  `Optimization.mem_edge_of_mem_extremePoints_integerHull_vertexCone`,
  `Optimization.exists_segment_of_mem_extremePoints_integerHull`: Veselov–Chirkov Theorem 2 and its
  extremal-ray and segment forms for bimodular polytopes (`Δ = 2`).
- `Optimization.bimodularTriangleMatrix`, `Optimization.bimodularTriangle_vertex_edge_witness`,
  `Optimization.trimodularCounterexampleMatrix`,
  `Optimization.not_mem_edge_trimodularCounterexample`: 2-dimensional bimodular vertex/edge witness
  and 3-modular (`Δ = 3`) sharpness counterexample.

## References

* Martin Henk, Stefan Kuhlmann, Robert Weismantel, *On Lattice Width of Lattice-Free Polyhedra
  and Height of Hilbert Bases*, arXiv:2110.02893 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Optimization

/-! ### Unimodular integrality and Veselov–Chirkov bimodular vertex-cone theorems -/

section BimodularVertexCone

open scoped Matrix

private lemma det_smul_eq_adjugate_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℤ) (u : n → ℤ) {x : n → ℝ}
    (hx : (M.map (Int.cast : ℤ → ℝ)) *ᵥ x = fun j ↦ (u j : ℝ)) :
    (M.det : ℝ) • x = fun j ↦ ((M.adjugate *ᵥ u) j : ℝ) := by
  have hcast : (fun j ↦ ((M.adjugate *ᵥ u) j : ℝ)) =
      (M.adjugate.map (Int.cast : ℤ → ℝ)) *ᵥ (fun j ↦ (u j : ℝ)) := by
    ext i; simp [Matrix.mulVec, dotProduct]
  have hmul : (M.adjugate.map (Int.cast : ℤ → ℝ)) * (M.map (Int.cast : ℤ → ℝ)) =
      (M.det : ℝ) • (1 : Matrix n n ℝ) := by
    ext i j; have hij := congr_fun (congr_fun (Matrix.adjugate_mul M) i) j
    simpa [Matrix.mul_apply, Matrix.one_apply] using congr_arg (Int.cast : ℤ → ℝ) hij
  rw [hcast, ← hx, Matrix.mulVec_mulVec, hmul, Matrix.smul_mulVec, Matrix.one_mulVec]

private lemma mem_intPoints_of_det_natAbs_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℤ} (hdet : M.det.natAbs = 1) {u : n → ℤ} {x : n → ℝ}
    (hx : (M.map (Int.cast : ℤ → ℝ)) *ᵥ x = fun j ↦ (u j : ℝ)) : x ∈ intPoints n := by
  have hsmul := det_smul_eq_adjugate_mulVec M u hx
  refine mem_intPoints_iff.mpr fun j ↦ ?_
  have hj : (M.det : ℝ) * x j = ((M.adjugate *ᵥ u) j : ℝ) := by
    simpa [Pi.smul_apply, smul_eq_mul] using congr_fun hsmul j
  rcases (by omega : M.det = 1 ∨ M.det = -1) with hd1 | hd1
  · exact ⟨(M.adjugate *ᵥ u) j, by rw [hd1, Int.cast_one, one_mul] at hj; exact hj.symm⟩
  · refine ⟨-((M.adjugate *ᵥ u) j), ?_⟩
    rw [hd1, Int.cast_neg, Int.cast_one] at hj; push_cast; linarith

private lemma det_ne_zero_of_rows_linearIndependent {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hli : LinearIndependent ℝ (fun i : n ↦ M i)) : M.det ≠ 0 := by
  intro h0; obtain ⟨c, hc_ne, hvec⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  exact hc_ne (funext (Fintype.linearIndependent_iff.mp hli c (by
    ext j; simpa [Matrix.vecMul, dotProduct] using congr_fun hvec j)))

private lemma exists_active_basis_submatrix {m n : Type*} [Finite m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℤ} {S : Set m}
    (hker : ∀ w : n → ℝ, (∀ i ∈ S, ((A.map (Int.cast : ℤ → ℝ)) *ᵥ w) i = 0) → w = 0) :
    ∃ eJ : n ↪ m, (∀ j : n, eJ j ∈ S) ∧ (A.submatrix eJ id).det ≠ 0 := by
  classical
  let I := {i : m // i ∈ S}; let _ := Fintype.ofFinite I
  let rowI : I → (n → ℝ) := fun i ↦ (A.map (Int.cast : ℤ → ℝ)) i.val
  have hspan_top : Submodule.span ℝ (Set.range rowI) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    let w : n → ℝ := fun j ↦ φ (Pi.single j 1)
    have hφ_eq : ∀ x : n → ℝ, φ x = x ⬝ᵥ w := fun x ↦ by
      conv_lhs => rw [pi_eq_sum_univ' x]
      simp [map_sum, map_smul, dotProduct, w]
    have hw0 : w = 0 := hker w fun i hi ↦ by
      have hdot : rowI ⟨i, hi⟩ ⬝ᵥ w = 0 := by
        rw [← hφ_eq]; exact hφ_ker (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
      simpa [Matrix.mulVec, dotProduct, rowI] using hdot
    exact hφ_ne (LinearMap.ext fun x ↦ by simp [hφ_eq x, hw0])
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent ℝ (Set.range rowI)
  let _ : Fintype b := ((Set.finite_range rowI).subset hb_sub).fintype
  let B : Module.Basis b ℝ (n → ℝ) :=
    Module.Basis.mk hb_li (by rw [Subtype.range_coe, hb_span.trans hspan_top])
  have hcard : Fintype.card b = Fintype.card n := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_pi]
  let e₀ : n ≃ b := (Fintype.equivOfCardEq hcard).symm
  choose g hg using fun x : b ↦ hb_sub x.property
  have hg_inj : Function.Injective (fun j : n ↦ (g (e₀ j)).val) := fun j₁ j₂ heq ↦
    e₀.injective (Subtype.ext (by rw [← hg (e₀ j₁), ← hg (e₀ j₂), Subtype.ext heq]))
  let eJ : n ↪ m := ⟨fun j ↦ (g (e₀ j)).val, hg_inj⟩
  refine ⟨eJ, fun j ↦ (g (e₀ j)).property, ?_⟩
  have hrows : (fun j : n ↦ ((A.submatrix eJ id).map (Int.cast : ℤ → ℝ)) j) =
      fun j : n ↦ (e₀ j : n → ℝ) := by
    ext j k; change rowI (g (e₀ j)) k = (e₀ j : n → ℝ) k; rw [hg]
  have hdet_real := det_ne_zero_of_rows_linearIndependent
    (by rw [hrows]; exact hb_li.comp e₀ e₀.injective)
  have hcast : (((A.submatrix eJ id).det : ℤ) : ℝ) =
      ((A.submatrix eJ id).map (Int.cast : ℤ → ℝ)).det := by
    simpa using RingHom.map_det (Int.castRingHom ℝ) (A.submatrix eJ id)
  exact fun hzero ↦ hdet_real (by rw [← hcast, hzero, Int.cast_zero])

/-- **Unimodular vertex integrality.** If an integer matrix `A : Matrix m n ℤ` satisfies
`A.IsSubdetBounded 1`, every extreme point of `(A.map Int.cast).halfspacePolyhedron b` is
integral. -/
theorem mem_intPoints_of_isSubdetBounded_one {m n : Type*} [Finite m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℤ} {b : m → ℤ} {v : n → ℝ} (huni : A.IsSubdetBounded 1)
    (hv : v ∈ Set.extremePoints ℝ
      ((A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ)))) : v ∈ intPoints n := by
  rw [Matrix.mem_extremePoints_halfspacePolyhedron_iff] at hv
  obtain ⟨eJ, heJ_act, hdet_ne⟩ := exists_active_basis_submatrix
    (S := {i : m | ((A.map (Int.cast : ℤ → ℝ)) *ᵥ v) i = (b i : ℝ)}) hv.2
  have hdet1 : (A.submatrix eJ id).det.natAbs = 1 :=
    Nat.le_antisymm (huni eJ) (Int.natAbs_pos.mpr hdet_ne)
  refine mem_intPoints_of_det_natAbs_eq_one hdet1 (u := fun j ↦ b (eJ j)) ?_
  ext j; simpa [Matrix.mulVec, dotProduct] using heJ_act j

/-- **Unimodular integer-hull equality.** For a bounded polyhedron cut out by an integer system
`A *ᵥ x ≤ b` with `A.IsSubdetBounded 1`, the integer hull coincides with the polyhedron itself. -/
theorem integerHull_eq_self_of_isSubdetBounded_one {m n : Type*} [Finite m] [Fintype n]
    [DecidableEq n] {A : Matrix m n ℤ} {b : m → ℤ}
    (hbdd : Bornology.IsBounded
      ((A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))))
    (huni : A.IsSubdetBounded 1) :
    integerHull ((A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))) =
      (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ)) := by
  set P := (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))
  rcases P.eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · obtain ⟨_, hconv⟩ := convexHull_extremePoints_of_isRationalPolyhedron_of_isBounded
      (isRationalPolyhedron_int_halfspacePolyhedron A b) hbdd hne
    have hsub : convexHull ℝ (Set.extremePoints ℝ P) ⊆ integerHull P := by
      rw [integerHull_def]
      exact convexHull_mono fun x hx ↦ ⟨hx.1, mem_intPoints_of_isSubdetBounded_one huni hx⟩
    exact Set.Subset.antisymm
      (integerHull_subset_of_convex (Matrix.convex_halfspacePolyhedron _ _))
      (by rwa [hconv] at hsub)

private lemma two_smul_mem_intPoints_of_det_natAbs_eq_two {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℤ} (hdet : M.det.natAbs = 2) {x : n → ℝ}
    (hx : (M.map (Int.cast : ℤ → ℝ)) *ᵥ x ∈ intPoints n) :
    ∃ (z u : n → ℤ), (2 : ℝ) • x = (fun j ↦ (z j : ℝ)) ∧ M *ᵥ z = (2 : ℤ) • u := by
  rcases hx with ⟨u, hu⟩
  have hsmul := det_smul_eq_adjugate_mulVec M u (funext fun j ↦ (congr_fun hu j).symm)
  have hM_adj : M *ᵥ (M.adjugate *ᵥ u) = M.det • u := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  rcases (by omega : M.det = 2 ∨ M.det = -2) with hd | hd
  · exact ⟨M.adjugate *ᵥ u, u, by simpa [hd] using hsmul, by simpa [hd] using hM_adj⟩
  · refine ⟨-(M.adjugate *ᵥ u), u, ?_, ?_⟩
    · ext j; have hj := congr_fun hsmul j
      simp only [hd, Int.cast_neg, Int.cast_ofNat, Pi.smul_apply, smul_eq_mul,
        Pi.neg_apply] at hj ⊢; linarith
    · rw [Matrix.mulVec_neg, hM_adj, hd]; ext i; simp [Pi.smul_apply]

private lemma prod_pair_compl_eq_one {n : Type*} [Fintype n]
    {j₁ j₂ : n} (hne : j₁ ≠ j₂) (f : n → ℤ) (h1 : ∀ k : n, k ≠ j₁ → k ≠ j₂ → f k = 1) :
    (∏ k : n, f k) = f j₁ * f j₂ := by
  classical
  have hfilt : ({j₁, j₂} : Finset n) = Finset.univ.filter (fun k ↦ k = j₁ ∨ k = j₂) := by
    ext k; simp
  have hsp := Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k ↦ k = j₁ ∨ k = j₂) f
  have hrest : (∏ k ∈ Finset.univ.filter (fun k ↦ ¬ (k = j₁ ∨ k = j₂)), f k) = 1 :=
    Finset.prod_eq_one fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hk; exact h1 k hk.1 hk.2
  rw [← hfilt, Finset.prod_pair hne, hrest, mul_one] at hsp; exact hsp.symm

private lemma not_two_columns_even_of_det_natAbs_eq_two {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℤ} (hdet : M.det.natAbs = 2) {z₁ z₂ u₁ u₂ : n → ℤ}
    (hz₁ : M *ᵥ z₁ = (2 : ℤ) • u₁) (hz₂ : M *ᵥ z₂ = (2 : ℤ) • u₂)
    {j₁ j₂ : n} (hj₁ : ¬ (2 : ℤ) ∣ z₁ j₁) (hz₂_j₁ : (2 : ℤ) ∣ z₂ j₁)
    (hj₂ : ¬ (2 : ℤ) ∣ z₂ j₂) : False := by
  have hne : j₁ ≠ j₂ := fun heq ↦ hj₂ (heq ▸ hz₂_j₁)
  let B : Matrix n n ℤ := ((1 : Matrix n n ℤ).updateCol j₁ z₁).updateCol j₂ z₂
  let d : n → ℤ := fun k ↦ if k = j₁ ∨ k = j₂ then 2 else 1
  let C : Matrix n n ℤ := Matrix.of fun i k ↦
    if k = j₂ then u₂ i else if k = j₁ then u₁ i else M i k
  have hMB : M * B = C * Matrix.diagonal d := by
    ext i k; rw [Matrix.mul_apply, Matrix.mul_diagonal]
    by_cases hk2 : k = j₂
    · subst hk2; rw [show (∑ l : n, M i l * B l k) = (M *ᵥ z₂) i by
        simp [B, Matrix.mulVec, dotProduct], hz₂]; simp [C, d, Pi.smul_apply, mul_comm]
    · by_cases hk1 : k = j₁
      · subst hk1; rw [show (∑ l : n, M i l * B l k) = (M *ᵥ z₁) i by
          simp [B, hk2, Matrix.mulVec, dotProduct], hz₁]; simp [C, d, hk2, Pi.smul_apply, mul_comm]
      · rw [show (∑ l : n, M i l * B l k) = M i k by simp [B, hk1, hk2, Matrix.one_apply]]
        simp [C, d, hk1, hk2]
  have hprod_d : (∏ k : n, d k) = 4 := by
    rw [prod_pair_compl_eq_one hne d (fun k hk1 hk2 ↦ by simp [d, hk1, hk2])]; simp [d, hne]
  have hdet_MB : M.det * B.det = 4 * C.det := by
    have h1 := congr_arg Matrix.det hMB
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, hprod_d] at h1; linarith
  have hdvd_B : (2 : ℤ) ∣ B.det := by
    rcases (by omega : M.det = 2 ∨ M.det = -2) with hm | hm <;> rw [hm] at hdet_MB
    exacts [⟨C.det, by omega⟩, ⟨-C.det, by omega⟩]
  have hB_det : B.det = z₁ j₁ * z₂ j₂ - z₁ j₂ * z₂ j₁ := by
    rw [Matrix.det_apply]
    have hvan : ∀ σ : Equiv.Perm n, σ ≠ 1 → σ ≠ Equiv.swap j₁ j₂ →
        Equiv.Perm.sign σ • (∏ k : n, B (σ k) k) = 0 := fun σ hσ1 hσ_swap ↦ by
      obtain ⟨k₀, hk₀1, hk₀2, hσk₀⟩ : ∃ k : n, k ≠ j₁ ∧ k ≠ j₂ ∧ σ k ≠ k := by
        by_contra! hall
        by_cases hfix1 : σ j₁ = j₁
        · refine hσ1 (Equiv.ext fun k ↦ ?_)
          by_cases hk1 : k = j₁
          · simpa [hk1] using hfix1
          · by_cases hk2 : k = j₂
            · subst hk2; change σ k = k; by_contra hne2
              exact hne2 (σ.injective (hall (σ k)
                (fun h ↦ hne (σ.injective (h.trans hfix1.symm)).symm) hne2))
            · exact hall k hk1 hk2
        · refine hσ_swap (Equiv.ext fun k ↦ ?_)
          have hσj1 : σ j₁ = j₂ := by
            by_contra hne2; exact hfix1 (σ.injective ((hall (σ j₁) hfix1 hne2).symm ▸ rfl))
          by_cases hk1 : k = j₁
          · simp [hk1, hσj1, Equiv.swap_apply_left]
          · by_cases hk2 : k = j₂
            · subst hk2; rw [Equiv.swap_apply_right]; by_contra hne1
              exact (fun h ↦ hne (σ.injective (hσj1.trans h.symm)))
                (σ.injective (hall (σ k) hne1 (fun h ↦ hne (σ.injective (hσj1.trans h.symm)))))
            · rw [Equiv.swap_apply_of_ne_of_ne hk1 hk2]; exact hall k hk1 hk2
      rw [Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [B, hk₀1, hk₀2, hσk₀]), smul_zero]
    have hpair : (∑ σ : Equiv.Perm n, Equiv.Perm.sign σ • ∏ k : n, B (σ k) k) =
        ∑ σ ∈ ({1, Equiv.swap j₁ j₂} : Finset (Equiv.Perm n)),
          Equiv.Perm.sign σ • ∏ k : n, B (σ k) k :=
      (Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact hvan σ hnot.1 hnot.2).symm
    have hswap_ne : (1 : Equiv.Perm n) ≠ Equiv.swap j₁ j₂ := fun heq ↦ by
      have h := Equiv.congr_fun heq j₁; simp [Equiv.swap_apply_left, hne] at h
    rw [hpair, Finset.sum_pair hswap_ne, Equiv.Perm.sign_one, one_smul, Equiv.Perm.sign_swap hne,
      Units.neg_smul, one_smul]
    have hprod1 : (∏ k : n, B ((1 : Equiv.Perm n) k) k) = z₁ j₁ * z₂ j₂ := by
      change (∏ k : n, B k k) = _
      rw [prod_pair_compl_eq_one hne (fun k ↦ B k k) (fun k hk1 hk2 ↦ by simp [B, hk1, hk2])]
      simp [B, hne]
    have hprod2 : (∏ k : n, B (Equiv.swap j₁ j₂ k) k) = z₁ j₂ * z₂ j₁ := by
      rw [prod_pair_compl_eq_one hne (fun k ↦ B (Equiv.swap j₁ j₂ k) k)
        (fun k hk1 hk2 ↦ by simp [B, hk1, hk2, Equiv.swap_apply_of_ne_of_ne hk1 hk2])]
      simp [B, hne, Equiv.swap_apply_left, Equiv.swap_apply_right]
    linarith [hprod1, hprod2]
  rw [hB_det] at hdvd_B; rcases hdvd_B with ⟨q, hq⟩; rcases hz₂_j₁ with ⟨r, hr⟩
  have h1_odd : z₁ j₁ = 2 * (z₁ j₁ / 2) + 1 := by omega
  have h2_odd : z₂ j₂ = 2 * (z₂ j₂ / 2) + 1 := by omega
  have hmod : (z₁ j₁ * z₂ j₂ - z₁ j₂ * z₂ j₁) =
      2 * (2 * (z₁ j₁ / 2) * (z₂ j₂ / 2) + (z₁ j₁ / 2) + (z₂ j₂ / 2) - z₁ j₂ * r) + 1 := by
    rw [hr]; conv_lhs => rw [h1_odd, h2_odd]
    ring
  omega

private lemma sub_mem_intPoints_of_det_natAbs_eq_two {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℤ} (hdet : M.det.natAbs = 2) {x y : n → ℝ}
    (hx_lat : (M.map (Int.cast : ℤ → ℝ)) *ᵥ x ∈ intPoints n)
    (hy_lat : (M.map (Int.cast : ℤ → ℝ)) *ᵥ y ∈ intPoints n)
    (hx_not : x ∉ intPoints n) (hy_not : y ∉ intPoints n) : x - y ∈ intPoints n := by
  obtain ⟨zx, ux, hzx, hux⟩ := two_smul_mem_intPoints_of_det_natAbs_eq_two hdet hx_lat
  obtain ⟨zy, uy, hzy, huy⟩ := two_smul_mem_intPoints_of_det_natAbs_eq_two hdet hy_lat
  have hex_odd : ∀ (w : n → ℝ) (zw : n → ℤ),
      (2 : ℝ) • w = (fun j ↦ (zw j : ℝ)) → w ∉ intPoints n → ∃ j : n, ¬ (2 : ℤ) ∣ zw j := by
    intro w zw hzw hw_not; by_contra! hall
    refine hw_not (mem_intPoints_iff.mpr fun j ↦ ⟨zw j / 2, ?_⟩)
    have h2wj : 2 * w j = (zw j : ℝ) := by simpa [Pi.smul_apply, smul_eq_mul] using congr_fun hzw j
    have hcast : (zw j : ℝ) = 2 * ((zw j / 2 : ℤ) : ℝ) := by
      exact_mod_cast (Int.mul_ediv_cancel' (hall j)).symm
    linarith
  obtain ⟨j₁, hj₁⟩ := hex_odd x zx hzx hx_not
  obtain ⟨j₂, hj₂⟩ := hex_odd y zy hzy hy_not
  have hdvd_diff : ∀ j : n, (2 : ℤ) ∣ (zx j - zy j) := fun j ↦ by
    by_contra hnot_diff
    by_cases hy_j1 : (2 : ℤ) ∣ zy j₁
    · exact not_two_columns_even_of_det_natAbs_eq_two hdet hux huy hj₁ hy_j1 hj₂
    · have hM_diff : M *ᵥ (zx - zy) = (2 : ℤ) • (ux - uy) := by
        rw [Matrix.mulVec_sub, hux, huy, smul_sub]
      exact not_two_columns_even_of_det_natAbs_eq_two hdet hux hM_diff hj₁
        (by change (2 : ℤ) ∣ zx j₁ - zy j₁; omega) hnot_diff
  refine mem_intPoints_iff.mpr fun j ↦ ⟨(zx j - zy j) / 2, ?_⟩
  have h2xj : 2 * x j = (zx j : ℝ) := by simpa [Pi.smul_apply, smul_eq_mul] using congr_fun hzx j
  have h2yj : 2 * y j = (zy j : ℝ) := by simpa [Pi.smul_apply, smul_eq_mul] using congr_fun hzy j
  have hcast : ((zx j - zy j : ℤ) : ℝ) = 2 * (((zx j - zy j) / 2 : ℤ) : ℝ) := by
    exact_mod_cast (Int.mul_ediv_cancel' (hdvd_diff j)).symm
  push_cast at hcast; simp only [Pi.sub_apply]; linarith

private noncomputable def activeCone {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (v : n → ℝ) : PointedCone ℝ (n → ℝ) :=
  PointedCone.dual (LinearMap.id : Module.Dual ℝ (n → ℝ) →ₗ[ℝ] Module.Dual ℝ (n → ℝ))
    (Set.range fun i : {i : m // (A *ᵥ v) i = b i} ↦ LinearMap.proj i.val ∘ₗ A.mulVecLin)

private lemma mem_activeCone_iff {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {v y : n → ℝ} :
    y ∈ activeCone A b v ↔ ∀ i : m, (A *ᵥ v) i = b i → 0 ≤ (A *ᵥ y) i := by
  simp [activeCone, PointedCone.mem_dual]

private lemma fg_activeCone {m n : Type*} [Finite m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (v : n → ℝ) : (activeCone A b v).FG := by
  classical
  let I := {i : m // (A *ᵥ v) i = b i}; let _ := Fintype.ofFinite I
  have hdual : (activeCone A b v).DualFG
      (LinearMap.id : Module.Dual ℝ (n → ℝ) →ₗ[ℝ] Module.Dual ℝ (n → ℝ)) :=
    ⟨Finset.univ.image (fun i : I ↦ LinearMap.proj i.val ∘ₗ A.mulVecLin), by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; rfl⟩
  exact hdual.fg

private lemma salient_activeCone {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {v : n → ℝ}
    (hv : v ∈ Set.extremePoints ℝ (A.halfspacePolyhedron b)) :
    (activeCone A b v : ConvexCone ℝ (n → ℝ)).Salient := by
  rw [Matrix.mem_extremePoints_halfspacePolyhedron_iff] at hv
  intro y hy hy_ne hneg
  change y ∈ activeCone A b v at hy; change -y ∈ activeCone A b v at hneg
  rw [mem_activeCone_iff] at hy hneg
  refine hy_ne (hv.2 y fun i hi ↦ ?_)
  have h1 := hy i hi; have h3 := hneg i hi
  have h2 : (A *ᵥ (-y)) i = -(A *ᵥ y) i := by simp [Matrix.mulVec_neg]
  linarith

private lemma exists_nonneg_upper_bound {α : Type*} [Finite α] (f : α → ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a : α, f a ≤ B := by
  let _ := Fintype.ofFinite α
  refine ⟨∑ a : α, |f a|, Finset.sum_nonneg fun a _ ↦ abs_nonneg _, fun a ↦
    (le_abs_self (f a)).trans (Finset.single_le_sum (fun b _ ↦ abs_nonneg (f b))
      (Finset.mem_univ a))⟩

private lemma snoc_row_embedding {m n : Type*} {N : ℕ} (en : Fin (N + 1) ≃ n)
    (eK : Fin N ↪ m) {k : m} (hk : k ∉ Set.range eK) :
    ∃ e' : n ↪ m,
      ∀ j : n, e' j = @Fin.snoc N (fun _ ↦ m) (fun p ↦ eK p) k (en.symm j) := by
  let f : Fin (N + 1) → m := @Fin.snoc N (fun _ ↦ m) (fun p ↦ eK p) k
  have hinj : Function.Injective f := fun a b hab ↦ by
    revert hab
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => intro _; rfl
      | cast pb =>
        intro hab; simp only [f, Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact (hk ⟨pb, hab.symm⟩).elim
    | cast pa =>
      induction b using Fin.lastCases with
      | last =>
        intro hab; simp only [f, Fin.snoc_castSucc, Fin.snoc_last] at hab
        exact (hk ⟨pa, hab⟩).elim
      | cast pb =>
        intro hab; simp only [f, Fin.snoc_castSucc] at hab
        exact congr_arg Fin.castSucc (eK.injective hab)
  exact ⟨⟨f ∘ en.symm, hinj.comp en.symm.injective⟩, fun _ ↦ rfl⟩

private lemma ker_activeZero_eq_span_of_isExtremalRayGen {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {v r₀ : n → ℝ}
    (hr₀ : (activeCone A b v).IsExtremalRayGen r₀) :
    LinearMap.ker (A.submatrix
      (Subtype.val : {i : m // (A *ᵥ v) i = b i ∧ (A *ᵥ r₀) i = 0} → m) id).mulVecLin =
      ℝ ∙ r₀ := by
  refine le_antisymm (fun w hw ↦ ?_) ?_
  · have hw_zero : ∀ i : m, (A *ᵥ v) i = b i → (A *ᵥ r₀) i = 0 → (A *ᵥ w) i = 0 :=
        fun i hi hr0_i ↦ by
      have h1 : ((A.submatrix
          (Subtype.val : {i : m // (A *ᵥ v) i = b i ∧ (A *ᵥ r₀) i = 0} → m) id) *ᵥ w)
          ⟨i, hi, hr0_i⟩ = 0 := congr_fun hw ⟨i, hi, hr0_i⟩
      simpa [Matrix.mulVec, dotProduct] using h1
    have hr₀_nn : ∀ i : m, (A *ᵥ v) i = b i → 0 ≤ (A *ᵥ r₀) i := mem_activeCone_iff.mp hr₀.mem
    obtain ⟨S, hS_nn, hS_le⟩ := exists_nonneg_upper_bound (fun i : m ↦ |(A *ᵥ w) i| / (A *ᵥ r₀) i)
    let ε : ℝ := (1 + S)⁻¹
    have hε_pos : 0 < ε := inv_pos.mpr (by linarith)
    have hbound : ∀ i : m, (A *ᵥ v) i = b i → ε * |(A *ᵥ w) i| ≤ (A *ᵥ r₀) i := fun i hi ↦ by
      rcases (hr₀_nn i hi).eq_or_lt with h0 | hpos
      · rw [hw_zero i hi h0.symm]; simp [← h0]
      · exact (inv_mul_le_iff₀ (by linarith)).mpr (by
          nlinarith [abs_nonneg ((A *ᵥ w) i), (div_le_iff₀ hpos).mp (hS_le i)])
    have hplus : r₀ + ε • w ∈ activeCone A b v := mem_activeCone_iff.mpr fun i hi ↦ by
      have hb := hbound i hi
      have hc : (A *ᵥ (r₀ + ε • w)) i = (A *ᵥ r₀) i + ε * (A *ᵥ w) i := by
        simp [Matrix.mulVec_add, Matrix.mulVec_smul]
      nlinarith [neg_abs_le ((A *ᵥ w) i)]
    have hminus : r₀ - ε • w ∈ activeCone A b v := mem_activeCone_iff.mpr fun i hi ↦ by
      have hb := hbound i hi
      have hc : (A *ᵥ (r₀ - ε • w)) i = (A *ᵥ r₀) i - ε * (A *ᵥ w) i := by
        simp [Matrix.mulVec_sub, Matrix.mulVec_smul]
      nlinarith [le_abs_self ((A *ᵥ w) i)]
    have hsum_ray : (r₀ + ε • w) + (r₀ - ε • w) ∈ (ℝ ∙₊ r₀) :=
      (by module : (r₀ + ε • w) + (r₀ - ε • w) = (2 : ℝ) • r₀) ▸
        PointedCone.mem_hull_singleton.mpr ⟨2, by norm_num, rfl⟩
    obtain ⟨t, _, ht⟩ := PointedCone.mem_hull_singleton.mp
      (hr₀.isFaceOf.mem_of_add_mem_left hplus hminus hsum_ray)
    refine Submodule.mem_span_singleton.mpr ⟨(t - 1) / ε, ?_⟩
    ext j; have hj := congr_fun ht j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
    have hε_ne : ε ≠ 0 := hε_pos.ne'; field_simp; linarith
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]; ext i; exact i.property.2

private lemma exists_cofactor_ray_of_extremalRayGen {m n : Type*} [Finite m] [Fintype n]
    [DecidableEq n] [Nonempty n] {A : Matrix m n ℤ} {b : m → ℤ} {v r₀ : n → ℝ}
    (hbimod : A.IsSubdetBounded 2) (hv_not_int : v ∉ intPoints n)
    (hr₀ : (activeCone (A.map (Int.cast : ℤ → ℝ)) (fun i ↦ (b i : ℝ)) v).IsExtremalRayGen r₀) :
    ∃ (r : n → ℤ) (c : ℝ), r ≠ 0 ∧ 0 < c ∧ (fun j ↦ (r j : ℝ)) = c • r₀ ∧
      (∀ k : m, |(A *ᵥ r) k| ≤ 2) ∧
      (∀ i : m, ((A.map (Int.cast : ℤ → ℝ)) *ᵥ v) i = b i →
        (A *ᵥ r) i = 0 ∨ (A *ᵥ r) i = 2) := by
  classical
  set AR : Matrix m n ℝ := A.map (Int.cast : ℤ → ℝ); set bR : m → ℝ := fun i ↦ (b i : ℝ)
  let I₀ := {i : m // (AR *ᵥ v) i = bR i ∧ (AR *ᵥ r₀) i = 0}; let _ := Fintype.ofFinite I₀
  let M₀ : Matrix I₀ n ℝ := AR.submatrix Subtype.val id
  have hr₀_nn : ∀ i : m, (AR *ᵥ v) i = bR i → 0 ≤ (AR *ᵥ r₀) i := mem_activeCone_iff.mp hr₀.mem
  have hker_M₀ : LinearMap.ker M₀.mulVecLin = ℝ ∙ r₀ :=
    ker_activeZero_eq_span_of_isExtremalRayGen hr₀
  set N : ℕ := Fintype.card n
  have hN_add : (N - 1) + 1 = N := Nat.sub_add_cancel Fintype.card_pos
  have hrank_M₀ : Module.finrank ℝ (Submodule.span ℝ (Set.range M₀)) = N - 1 := by
    have hr := LinearMap.finrank_range_add_finrank_ker M₀.mulVecLin
    rw [hker_M₀, finrank_span_singleton hr₀.ne_zero, Module.finrank_pi] at hr
    have hrank_eq : Module.finrank ℝ (LinearMap.range M₀.mulVecLin) =
        Module.finrank ℝ (Submodule.span ℝ (Set.range M₀)) := by
      rw [Matrix.range_mulVecLin, Matrix.finrank_span_range_col, ← Matrix.finrank_span_range_row]
      rfl
    omega
  obtain ⟨b_set, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent ℝ (Set.range M₀)
  let _ : Fintype b_set := ((Set.finite_range M₀).subset hb_sub).fintype
  have hcard_b : Fintype.card b_set = N - 1 := by
    have h1 := finrank_span_eq_card hb_li
    rw [Subtype.range_coe, hb_span, hrank_M₀] at h1; exact h1.symm
  let eb : Fin (N - 1) ≃ b_set := (Fintype.equivFinOfCardEq hcard_b).symm
  choose g hg using fun x : b_set ↦ hb_sub x.property
  have hg_inj : Function.Injective (fun p : Fin (N - 1) ↦ (g (eb p)).val) := fun p₁ p₂ heq ↦
    eb.injective (Subtype.ext (by rw [← hg (eb p₁), ← hg (eb p₂), Subtype.ext heq]))
  let eK : Fin (N - 1) ↪ m := ⟨fun p ↦ (g (eb p)).val, hg_inj⟩
  have heK_I₀ : ∀ p : Fin (N - 1), (AR *ᵥ v) (eK p) = bR (eK p) ∧ (AR *ᵥ r₀) (eK p) = 0 :=
    fun p ↦ (g (eb p)).property
  have hrows : (fun p : Fin (N - 1) ↦ AR (eK p)) = fun p ↦ (eb p : n → ℝ) :=
    funext fun p ↦ funext fun j ↦ congr_fun (hg (eb p)) j
  have hli_eK : LinearIndependent ℝ (fun p : Fin (N - 1) ↦ AR (eK p)) := by
    rw [hrows]; exact hb_li.comp eb eb.injective
  have hspan_eK : Submodule.span ℝ (Set.range fun p : Fin (N - 1) ↦ AR (eK p)) =
      Submodule.span ℝ (Set.range M₀) := by
    rw [hrows]; have hrange : Set.range (fun p : Fin (N - 1) ↦ (eb p : n → ℝ)) = b_set := by
      ext x; exact ⟨fun ⟨p, hp⟩ ↦ hp ▸ (eb p).property, fun hx ↦ ⟨eb.symm ⟨x, hx⟩, by simp⟩⟩
    rw [hrange, hb_span]
  let en : Fin ((N - 1) + 1) ≃ n := (Fintype.equivFinOfCardEq hN_add.symm).symm
  let augMat : (n → ℤ) → Matrix (Fin ((N - 1) + 1)) (Fin ((N - 1) + 1)) ℤ :=
    fun w ↦ Matrix.of (@Fin.snoc (N - 1) (fun _ ↦ Fin ((N - 1) + 1) → ℤ)
      (fun p q ↦ A (eK p) (en q)) (fun q ↦ w (en q)))
  let r' : n → ℤ := fun j ↦ (-1 : ℤ) ^ ((N - 1) + (en.symm j : ℕ)) *
    (Matrix.of fun (p : Fin (N - 1)) (q' : Fin (N - 1)) ↦
      A (eK p) (en ((en.symm j).succAbove q'))).det
  have hdot : ∀ w : n → ℤ, w ⬝ᵥ r' = (augMat w).det := fun w ↦ by
    rw [Matrix.det_succ_row (augMat w) (Fin.last (N - 1))]
    change ∑ j : n, w j * r' j = _; rw [← en.sum_comp]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hsub : (augMat w).submatrix (Fin.last (N - 1)).succAbove q.succAbove =
        Matrix.of fun (p q' : Fin (N - 1)) ↦ A (eK p) (en (q.succAbove q')) := by
      ext p q'; simp [augMat, Fin.succAbove_last]
    rw [hsub]
    simp only [augMat, Matrix.of_apply, Fin.snoc_last, Fin.val_last, r', en.symm_apply_apply]; ring
  have hr'_ne : r' ≠ 0 := by
    have hnot_top : Submodule.span ℝ (Set.range fun p : Fin (N - 1) ↦ AR (eK p)) ≠ ⊤ := fun htop ↦
      by have hf := hrank_M₀; rw [← hspan_eK, htop, finrank_top, Module.finrank_pi] at hf; omega
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : n, (Pi.single j₀ (1 : ℝ) : n → ℝ) ∉
        Submodule.span ℝ (Set.range fun p : Fin (N - 1) ↦ AR (eK p)) := by
      by_contra! hall; refine hnot_top (top_unique fun x _ ↦ ?_)
      rw [pi_eq_sum_univ' x]; exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hall j)
    have hli_aug : LinearIndependent ℝ (fun idx : Fin ((N - 1) + 1) ↦
        ((augMat (Pi.single j₀ 1)).map (Int.cast : ℤ → ℝ)) idx) := by
      rw [Fintype.linearIndependent_iff]; intro c hc idx
      have hcomb : ∑ p : Fin (N - 1), c p.castSucc • AR (eK p) +
          c (Fin.last (N - 1)) • (Pi.single j₀ (1 : ℝ) : n → ℝ) = 0 := by
        ext j; have hq := congr_fun hc (en.symm j); rw [Fin.sum_univ_castSucc] at hq
        simpa [augMat, AR, Pi.single_apply, apply_ite] using hq
      have hlast0 : c (Fin.last (N - 1)) = 0 := by
        by_contra hne0
        have heq : (Pi.single j₀ (1 : ℝ) : n → ℝ) =
            (c (Fin.last (N - 1)))⁻¹ • (-∑ p : Fin (N - 1), c p.castSucc • AR (eK p)) := by
          rw [← eq_neg_of_add_eq_zero_right hcomb, inv_smul_smul₀ hne0]
        exact hj₀ (heq ▸ Submodule.smul_mem _ _ (Submodule.neg_mem _
          (Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩))))
      rw [hlast0, zero_smul, add_zero] at hcomb
      exact Fin.lastCases hlast0 (Fintype.linearIndependent_iff.mp hli_eK _ hcomb) idx
    have hdet_real := det_ne_zero_of_rows_linearIndependent hli_aug
    have hcast : (((augMat (Pi.single j₀ 1)).det : ℤ) : ℝ) =
        ((augMat (Pi.single j₀ 1)).map (Int.cast : ℤ → ℝ)).det := by
      simpa using RingHom.map_det (Int.castRingHom ℝ) (augMat (Pi.single j₀ 1))
    have hr'j₀ : r' j₀ = (augMat (Pi.single j₀ 1)).det := by simpa using hdot (Pi.single j₀ 1)
    exact fun hr0 ↦ hdet_real (by
      rw [← hcast, show (augMat (Pi.single j₀ 1)).det = 0 from by rw [← hr'j₀, hr0, Pi.zero_apply],
        Int.cast_zero])
  have hr'_eK : ∀ p : Fin (N - 1), (A *ᵥ r') (eK p) = 0 := fun p ↦ by
    change A (eK p) ⬝ᵥ r' = 0; rw [hdot]
    exact Matrix.det_zero_of_row_eq (Fin.castSucc_ne_last p) (by ext q; simp [augMat])
  have hr'_ker : (fun j ↦ (r' j : ℝ)) ∈ LinearMap.ker M₀.mulVecLin := by
    ext i
    have hi_mem : M₀ i ∈ Submodule.span ℝ (Set.range fun p : Fin (N - 1) ↦ AR (eK p)) :=
      hspan_eK ▸ Submodule.subset_span ⟨i, rfl⟩
    have hvan : ∀ u ∈ Submodule.span ℝ (Set.range fun p : Fin (N - 1) ↦ AR (eK p)),
        u ⬝ᵥ (fun j ↦ (r' j : ℝ)) = 0 := fun u hu ↦ by
      refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
        (fun _ _ _ _ hx hy ↦ by simp [add_dotProduct, hx, hy])
        (fun _ _ _ hx ↦ by simp [smul_dotProduct, hx]) hu
      rcases hx with ⟨p, rfl⟩
      have hp' : ((A (eK p) ⬝ᵥ r' : ℤ) : ℝ) = 0 := by exact_mod_cast hr'_eK p
      simpa [AR, dotProduct] using hp'
    simpa [M₀, Matrix.mulVec] using hvan (M₀ i) hi_mem
  obtain ⟨c₀, hc₀⟩ := Submodule.mem_span_singleton.mp (hker_M₀ ▸ hr'_ker)
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_smul] at hc₀
    exact hr'_ne (funext fun j ↦ Int.cast_injective (α := ℝ) (by
      simpa using (congr_fun hc₀ j).symm))
  have haug_sub : ∀ (k : m) (e' : n ↪ m),
      (∀ j : n, e' j = @Fin.snoc (N - 1) (fun _ ↦ m) (fun p ↦ eK p) k (en.symm j)) →
      (augMat (A k)).det = (A.submatrix e' id).det := fun k e' he' ↦ by
    have hsub : augMat (A k) = (A.submatrix e' id).submatrix en en := by
      ext a b_idx; change augMat (A k) a b_idx = A (e' (en a)) (en b_idx)
      rw [he', en.symm_apply_apply]; refine Fin.lastCases ?_ (fun _ ↦ ?_) a <;> simp [augMat]
    rw [hsub, Matrix.det_submatrix_equiv_self en]
  have habs_r' : ∀ k : m, |(A *ᵥ r') k| ≤ 2 := fun k ↦ by
    by_cases hk : k ∈ Set.range eK
    · rcases hk with ⟨p, rfl⟩; simp [hr'_eK p]
    · obtain ⟨e', he'⟩ := snoc_row_embedding en eK hk
      change |A k ⬝ᵥ r'| ≤ 2; rw [hdot, haug_sub k e' he']
      exact (Matrix.isSubdetBounded_iff_abs_le.mp hbimod) e'
  have hnot_one : ∀ i : m, (AR *ᵥ v) i = bR i → |(A *ᵥ r') i| ≠ 1 := fun i hi h1 ↦ by
    have hi_not : i ∉ Set.range eK := by rintro ⟨p, rfl⟩; rw [hr'_eK p] at h1; norm_num at h1
    obtain ⟨e', he'⟩ := snoc_row_embedding en eK hi_not
    have hnat1 : (A.submatrix e' id).det.natAbs = 1 :=
      Int.ofNat_inj.mp (by rw [Int.natCast_natAbs, ← haug_sub i e' he', ← hdot]; exact h1)
    refine hv_not_int (mem_intPoints_of_det_natAbs_eq_one hnat1 (u := fun j ↦ b (e' j)) ?_)
    ext j; have hv_act : (AR *ᵥ v) (e' j) = bR (e' j) := by
      rw [he']; exact Fin.lastCases (by simpa using hi) (fun p ↦ by simpa using (heK_I₀ p).1)
        (en.symm j)
    simpa [AR, bR, Matrix.mulVec, dotProduct] using hv_act
  let r : n → ℤ := if 0 < c₀ then r' else -r'; let c : ℝ := if 0 < c₀ then c₀ else -c₀
  have hr_ne : r ≠ 0 := by by_cases hc : 0 < c₀ <;> simp [r, hc, hr'_ne]
  have hc_pos : 0 < c := by
    change 0 < if 0 < c₀ then c₀ else -c₀
    split_ifs with hpos
    · exact hpos
    · exact neg_pos.mpr ((lt_or_gt_of_ne hc₀_ne).resolve_right hpos)
  have hrc : (fun j ↦ (r j : ℝ)) = c • r₀ := by
    ext j; have hj := congr_fun hc₀ j
    by_cases hc : 0 < c₀
    · simpa [r, c, hc] using hj.symm
    · simp only [r, c, hc, ↓reduceIte, Pi.neg_apply, Int.cast_neg, Pi.smul_apply,
        smul_eq_mul] at hj ⊢; linarith
  have habs_r : ∀ k : m, |(A *ᵥ r) k| ≤ 2 := fun k ↦ by
    by_cases hc : 0 < c₀ <;> simpa [r, hc, Matrix.mulVec_neg] using habs_r' k
  refine ⟨r, c, hr_ne, hc_pos, hrc, habs_r, fun i hi ↦ ?_⟩
  have hcast_eq : (((A *ᵥ r) i : ℤ) : ℝ) = c * (AR *ᵥ r₀) i := by
    have hm : (AR *ᵥ (fun j ↦ (r j : ℝ))) i = c * (AR *ᵥ r₀) i := by
      rw [hrc, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    simpa [AR, Matrix.mulVec, dotProduct] using hm
  have hi_nn : 0 ≤ (A *ᵥ r) i := by
    exact_mod_cast hcast_eq.symm ▸ mul_nonneg hc_pos.le (hr₀_nn i hi)
  have hi_le2 : (A *ᵥ r) i ≤ 2 := le_of_abs_le (habs_r i)
  have hi_ne1 : (A *ᵥ r) i ≠ 1 := fun h1 ↦ hnot_one i hi (by
    have habs_eq : |(A *ᵥ r) i| = |(A *ᵥ r') i| := by
      by_cases hc : 0 < c₀ <;> simp [r, hc, Matrix.mulVec_neg]
    rw [← habs_eq, h1]; norm_num)
  omega

/-- **Bimodular vertex-cone extreme-ray theorem.** Let `A : Matrix m n ℤ` satisfy
`A.IsSubdetBounded 2`, let `v` be an extreme point of
`P = (A.map Int.cast).halfspacePolyhedron b`, and let `z` be an extreme point of
`integerHull ((A.map Int.cast).vertexCone b v)`. If `n` is nonempty, then either `v ∈ intPoints n`
and `z = v`, or `v ∉ intPoints n`, `(2 : ℝ) • v ∈ intPoints n`, and there exists a nonzero integer
vector `r : n → ℤ` with `|(A *ᵥ r) k| ≤ 2` for all `k`, `(A *ᵥ r) i ∈ {0, 2}` on all active rows
at `v`, `z = v - (1 / 2 : ℝ) • r`, and `r` generates an extremal ray of the active cone at `v`. -/
theorem eq_or_exists_ray_of_mem_extremePoints_integerHull
    {m n : Type*} [Finite m] [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix m n ℤ} {b : m → ℤ} {v z : n → ℝ}
    (hbimod : A.IsSubdetBounded 2)
    (hv : v ∈ Set.extremePoints ℝ
      ((A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))))
    (hz : z ∈ Set.extremePoints ℝ
      (integerHull ((A.map (Int.cast : ℤ → ℝ)).vertexCone (fun i ↦ (b i : ℝ)) v))) :
    (v ∈ intPoints n ∧ z = v) ∨
      (v ∉ intPoints n ∧ (2 : ℝ) • v ∈ intPoints n ∧ ∃ r : n → ℤ, r ≠ 0 ∧
        (∀ k : m, |(A *ᵥ r) k| ≤ 2) ∧
        (∀ i : m, ((A.map (Int.cast : ℤ → ℝ)) *ᵥ v) i = b i →
          (A *ᵥ r) i = 0 ∨ (A *ᵥ r) i = 2) ∧
        z = v - (1 / 2 : ℝ) • (fun j ↦ (r j : ℝ)) ∧
        PointedCone.IsFaceOf (PointedCone.hull ℝ {(fun j ↦ (r j : ℝ))})
          (PointedCone.dual (LinearMap.id : Module.Dual ℝ (n → ℝ) →ₗ[ℝ] Module.Dual ℝ (n → ℝ))
            (Set.range fun i : {i : m // ((A.map (Int.cast : ℤ → ℝ)) *ᵥ v) i = b i} ↦
              LinearMap.proj i.val ∘ₗ (A.map (Int.cast : ℤ → ℝ)).mulVecLin))) := by
  classical
  set AR : Matrix m n ℝ := A.map (Int.cast : ℤ → ℝ); set bR : m → ℝ := fun i ↦ (b i : ℝ)
  set Cv := AR.vertexCone bR v
  obtain ⟨hz_Cv, hz_int⟩ : z ∈ Cv ∧ z ∈ intPoints n := extremePoints_convexHull_subset hz
  have hrefl : ∀ w : n → ℝ, w ∈ intPoints n →
      (∀ i : m, (AR *ᵥ v) i = bR i → (AR *ᵥ z) i ≤ (AR *ᵥ w) i ∧ (AR *ᵥ w) i ≤ bR i) →
      w = z := fun w hw_int hw_ord ↦ by
    have h2z_eq : ((2 : ℤ) • z - w : n → ℝ) = (2 : ℝ) • z - w := by ext j; simp [two_smul]
    have h2z_Cv : (2 : ℝ) • z - w ∈ Cv := fun i hi ↦ by
      have ho := hw_ord i hi
      have hc : (AR *ᵥ ((2 : ℝ) • z - w)) i = 2 * (AR *ᵥ z) i - (AR *ᵥ w) i := by
        simp [Matrix.mulVec_sub, Matrix.mulVec_smul]
      linarith
    exact hz.2 (subset_convexHull ℝ _ ⟨fun i hi ↦ (hw_ord i hi).2, hw_int⟩)
      (subset_convexHull ℝ _
        ⟨h2z_Cv, h2z_eq ▸ sub_mem_intPoints (zsmul_mem_intPoints hz_int 2) hw_int⟩)
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  by_cases hv_int : v ∈ intPoints n
  · exact Or.inl ⟨hv_int, (hrefl v hv_int fun i hi ↦ ⟨hi.symm ▸ hz_Cv i hi, hi.le⟩).symm⟩
  · have hv_ext := Matrix.mem_extremePoints_halfspacePolyhedron_iff.mp hv
    obtain ⟨eJ, heJ_act, hdet_ne⟩ := exists_active_basis_submatrix
      (S := {i : m | (AR *ᵥ v) i = bR i}) hv_ext.2
    set MJ : Matrix n n ℤ := A.submatrix eJ id
    have hv_MJ : (MJ.map (Int.cast : ℤ → ℝ)) *ᵥ v = fun j ↦ (b (eJ j) : ℝ) := by
      ext j; simpa [MJ, AR, bR, Matrix.mulVec, dotProduct] using heJ_act j
    have hdet_MJ : MJ.det.natAbs = 2 := by
      have hle2 : MJ.det.natAbs ≤ 2 := hbimod eJ; have hpos := Int.natAbs_pos.mpr hdet_ne
      have hne1 : MJ.det.natAbs ≠ 1 := fun h1 ↦ hv_int (mem_intPoints_of_det_natAbs_eq_one h1 hv_MJ)
      omega
    obtain ⟨zv, _, h2v, _⟩ :=
      two_smul_mem_intPoints_of_det_natAbs_eq_two hdet_MJ (hv_MJ ▸ intCast_mem_intPoints _)
    refine Or.inr ⟨hv_int, h2v.symm ▸ intCast_mem_intPoints zv, ?_⟩
    set K := activeCone AR bR v; set y₀ : n → ℝ := v - z
    have hy₀_ne : y₀ ≠ 0 := fun h0 ↦ hv_int (sub_eq_zero.mp h0 ▸ hz_int)
    have hy₀_K : y₀ ∈ K := mem_activeCone_iff.mpr fun i hi ↦ by
      have hzi := hz_Cv i hi; simp [y₀, Matrix.mulVec_sub]; linarith
    let I := {i : m // (AR *ᵥ v) i = bR i}; let _ := Fintype.ofFinite I
    let φ : I → Module.Dual ℝ (n → ℝ) := fun i ↦ LinearMap.proj i.val ∘ₗ AR.mulVecLin
    let S₀ : Finset I := Finset.univ.filter fun i : I ↦ φ i y₀ = 0
    let ψ : Module.Dual ℝ (n → ℝ) := ∑ i ∈ S₀, φ i
    have hψ_apply : ∀ y : n → ℝ, ψ y = ∑ i ∈ S₀, (AR *ᵥ y) i.val := fun y ↦ by
      simp [ψ, φ, LinearMap.sum_apply]
    let F : PointedCone ℝ (n → ℝ) := K ⊓ PointedCone.ofSubmodule (LinearMap.ker ψ)
    have hsupp : K.IsSupportingFunctional ψ F :=
      ⟨fun y hy ↦ (hψ_apply y).symm ▸ Finset.sum_nonneg fun i _ ↦
        (mem_activeCone_iff.mp hy) i.val i.property, rfl⟩
    have hF_face : F.IsFaceOf K := hsupp.isFaceOf
    have hF_sal : (F : ConvexCone ℝ (n → ℝ)).Salient := fun x hx hne hneg ↦
      salient_activeCone hv x (hF_face.le hx) hne (hF_face.le hneg)
    have hy₀_F : y₀ ∈ F := (hsupp.mem_face_iff hy₀_K).mpr <| (hψ_apply y₀).symm ▸
      Finset.sum_eq_zero fun i hi ↦ by simpa [φ] using (Finset.mem_filter.mp hi).2
    obtain ⟨gens, hgens_ext, hF_hull⟩ :=
      PointedCone.FG.eq_hull_extremalRayGens (hF_face.fg (fg_activeCone AR bR v)) hF_sal
    have hgens_ne : gens.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      simp only [hemp, Finset.coe_empty, Submodule.span_empty] at hF_hull
      rw [hF_hull] at hy₀_F; exact hy₀_ne hy₀_F
    obtain ⟨r₀, hr₀_in⟩ := hgens_ne
    have hr₀_F : r₀ ∈ F := hF_hull ▸ PointedCone.subset_hull hr₀_in
    have hr₀_K_ext : K.IsExtremalRayGen r₀ := (hgens_ext r₀ hr₀_in).of_isFaceOf hF_face
    obtain ⟨r, c, hr_ne, hc_pos, hrc, habs_r, hact_r⟩ :=
      exists_cofactor_ray_of_extremalRayGen hbimod hv_int hr₀_K_ext
    set rR : n → ℝ := fun j ↦ (r j : ℝ); set uhalf : n → ℝ := (1 / 2 : ℝ) • rR
    have huhalf_ne : uhalf ≠ 0 := smul_ne_zero (by norm_num) fun h0 ↦
      hr_ne (funext fun j ↦ Int.cast_injective (α := ℝ) (by simpa [rR] using congr_fun h0 j))
    rcases hz_int with ⟨z_int, hz_int_eq⟩
    have huhalf_bounds : ∀ i : m, (AR *ᵥ v) i = bR i →
        0 ≤ (AR *ᵥ uhalf) i ∧ (AR *ᵥ uhalf) i ≤ bR i - (AR *ᵥ z) i := fun i hi ↦ by
      have hmul_half : (AR *ᵥ uhalf) i = (1 / 2 : ℝ) * ((A *ᵥ r) i : ℝ) := by
        rw [show (AR *ᵥ uhalf) i = (1 / 2 : ℝ) * (AR *ᵥ rR) i by simp [uhalf, Matrix.mulVec_smul]]
        congr 1; simp [AR, rR, Matrix.mulVec, dotProduct]
      rcases hact_r i hi with hr0_i | hr2_i
      · rw [hmul_half, hr0_i, Int.cast_zero, mul_zero]; exact ⟨le_rfl, sub_nonneg.mpr (hz_Cv i hi)⟩
      · rw [hmul_half, hr2_i, Int.cast_ofNat]; refine ⟨by norm_num, ?_⟩
        have hr₀_pos : 0 < (AR *ᵥ r₀) i := by
          have hm : ((A *ᵥ r) i : ℝ) = c * (AR *ᵥ r₀) i := by
            have h1 : (AR *ᵥ rR) i = c * (AR *ᵥ r₀) i := by
              rw [hrc, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
            simpa [AR, rR, Matrix.mulVec, dotProduct] using h1
          rw [hr2_i, Int.cast_ofNat] at hm; nlinarith
        have hy₀_pos : 0 < (AR *ᵥ y₀) i := by
          rcases ((mem_activeCone_iff.mp hy₀_K) i hi).eq_or_lt with h0 | hlt
          · exfalso
            have hi_S₀ : (⟨i, hi⟩ : I) ∈ S₀ :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [φ] using h0.symm⟩
            have hψ_r₀ : ψ r₀ = 0 := (hsupp.mem_face_iff hr₀_K_ext.mem).mp hr₀_F
            rw [hψ_apply] at hψ_r₀
            have hz_all := (Finset.sum_eq_zero_iff_of_nonneg fun idx _ ↦
              (mem_activeCone_iff.mp hr₀_K_ext.mem) idx.val idx.property).mp hψ_r₀
            linarith [hz_all ⟨i, hi⟩ hi_S₀]
          · exact hlt
        have hy₀_int : bR i - (AR *ᵥ z) i = ((b i - (A *ᵥ z_int) i : ℤ) : ℝ) := by
          rw [← hz_int_eq]; simp [AR, bR, Matrix.mulVec, dotProduct]
        have hy₀_diff : (AR *ᵥ y₀) i = bR i - (AR *ᵥ z) i := by simp [y₀, Matrix.mulVec_sub, hi]
        rw [hy₀_diff, hy₀_int] at hy₀_pos
        have h1R : (1 : ℝ) ≤ ((b i - (A *ᵥ z_int) i : ℤ) : ℝ) := by
          exact_mod_cast (by exact_mod_cast hy₀_pos : (0 : ℤ) < b i - (A *ᵥ z_int) i)
        rw [hy₀_int]; linarith
    have huhalf_not_int : uhalf ∉ intPoints n := fun hu_int ↦ by
      have hw_eq : z + uhalf = z := hrefl (z + uhalf) (add_mem_intPoints ⟨z_int, hz_int_eq⟩ hu_int)
        fun i hi ↦ by
          obtain ⟨_, _⟩ := huhalf_bounds i hi
          have hc : (AR *ᵥ (z + uhalf)) i = (AR *ᵥ z) i + (AR *ᵥ uhalf) i := by
            simp [Matrix.mulVec_add]
          exact ⟨by linarith, by linarith⟩
      exact huhalf_ne (add_left_cancel (hw_eq.trans (add_zero z).symm))
    have huhalf_MJ : (MJ.map (Int.cast : ℤ → ℝ)) *ᵥ uhalf ∈ intPoints n := by
      refine mem_intPoints_iff.mpr fun j ↦ ⟨(A *ᵥ r) (eJ j) / 2, ?_⟩
      have hc : ((MJ.map (Int.cast : ℤ → ℝ)) *ᵥ uhalf) j =
          (1 / 2 : ℝ) * (((A *ᵥ r) (eJ j) : ℤ) : ℝ) := by
        change ((MJ.map (Int.cast : ℤ → ℝ)) *ᵥ ((1 / 2 : ℝ) • rR)) j = _
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]; congr 1
        simp [MJ, rR, Matrix.mulVec, dotProduct]
      rcases hact_r (eJ j) (heJ_act j) with h0 | h2 <;> [rw [hc, h0]; rw [hc, h2]] <;> norm_num
    have hz_final : v - uhalf = z := hrefl (v - uhalf)
      (sub_mem_intPoints_of_det_natAbs_eq_two hdet_MJ (hv_MJ ▸ intCast_mem_intPoints _)
        huhalf_MJ hv_int huhalf_not_int)
      fun i hi ↦ by
        obtain ⟨_, _⟩ := huhalf_bounds i hi; simp [Matrix.mulVec_sub, hi]; constructor <;> linarith
    have hrR_ext : K.IsExtremalRayGen rR :=
      hrc ▸ (PointedCone.isExtremalRayGen_smul_iff hc_pos).mpr hr₀_K_ext
    exact ⟨r, hr_ne, habs_r, hact_r, hz_final.symm, hrR_ext.isFaceOf⟩

private lemma ray_inter_isPolytopeEdge {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {v d : n → ℝ}
    (hbdd : Bornology.IsBounded (A.halfspacePolyhedron b))
    (hv : v ∈ Set.extremePoints ℝ (A.halfspacePolyhedron b))
    (hd : (activeCone A b v).IsExtremalRayGen d) :
    ∃ tmax : ℝ, 0 < tmax ∧
      IsPolytopeEdge (A.halfspacePolyhedron b) (segment ℝ v (v - tmax • d)) ∧
      {x ∈ A.halfspacePolyhedron b | v - x ∈ (ℝ ∙₊ d)} = segment ℝ v (v - tmax • d) := by
  classical
  set P := A.halfspacePolyhedron b
  have hv_P : v ∈ P := hv.1; have hd_ne : d ≠ 0 := hd.ne_zero
  have hd_nn : ∀ i : m, (A *ᵥ v) i = b i → 0 ≤ (A *ᵥ d) i := mem_activeCone_iff.mp hd.mem
  have hv_ext := Matrix.mem_extremePoints_halfspacePolyhedron_iff.mp hv
  set T : Set ℝ := {t : ℝ | v - t • d ∈ P}
  obtain ⟨S, _, hS_le⟩ :=
    exists_nonneg_upper_bound (fun k : m ↦ |(A *ᵥ d) k| / (b k - (A *ᵥ v) k))
  let t₀ : ℝ := (1 + S)⁻¹; have ht₀_pos : 0 < t₀ := inv_pos.mpr (by linarith)
  have ht₀_T : t₀ ∈ T := fun k ↦ by
    rw [show (A *ᵥ (v - t₀ • d)) k = (A *ᵥ v) k - t₀ * (A *ᵥ d) k by
      simp [Matrix.mulVec_sub, Matrix.mulVec_smul]]
    rcases (sub_nonneg.mpr (hv_ext.1 k)).eq_or_lt with hact | hslack
    · have := hd_nn k (sub_eq_zero.mp hact.symm).symm; nlinarith
    · have hle := (div_le_iff₀ hslack).mp (hS_le k)
      have hb : t₀ * |(A *ᵥ d) k| ≤ b k - (A *ᵥ v) k :=
        (inv_mul_le_iff₀ (by linarith)).mpr (by nlinarith [abs_nonneg ((A *ᵥ d) k)])
      nlinarith [neg_abs_le ((A *ᵥ d) k)]
  have hT_closed : IsClosed T := (A.isClosed_halfspacePolyhedron b).preimage
    (continuous_const.sub (continuous_id.smul continuous_const))
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hd_ne
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hbdd
  have hT_bdd : BddAbove T := ⟨(|C| + |v j₀|) / |d j₀|, fun t ht ↦
    le_trans (le_abs_self t) ((le_div_iff₀ (abs_pos.mpr hj₀)).mpr (by
      have hcoord : |v j₀ - t * d j₀| ≤ C :=
        (norm_le_pi_norm (v - t • d) j₀).trans (by simpa using hC ht)
      have habs : |t| * |d j₀| ≤ |v j₀ - t * d j₀| + |v j₀| := by
        rw [← abs_mul, ← abs_neg (v j₀ - t * d j₀)]
        simpa [sub_eq_add_neg, mul_comm] using abs_add_le (-(v j₀ - t * d j₀)) (v j₀)
      linarith [le_abs_self C]))⟩
  set tmax : ℝ := sSup T
  have htmax_mem : tmax ∈ T := hT_closed.csSup_mem ⟨0, by simpa [T] using hv_P⟩ hT_bdd
  have htmax_pos : 0 < tmax := lt_of_lt_of_le ht₀_pos (le_csSup hT_bdd ht₀_T)
  have hset_eq : {x ∈ P | v - x ∈ (ℝ ∙₊ d)} = segment ℝ v (v - tmax • d) := by
    refine Set.Subset.antisymm (fun x ⟨hxP, hx_ray⟩ ↦ ?_) (fun x hx_seg ↦ ?_)
    · obtain ⟨t, ht_nn, htx⟩ := PointedCone.mem_hull_singleton.mp hx_ray
      have hx_eq : x = v - t • d := by
        ext j; have hj := congr_fun htx j
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hj ⊢; linarith
      have ht_le : t ≤ tmax := le_csSup hT_bdd (by change v - t • d ∈ P; rwa [← hx_eq])
      rw [hx_eq]
      refine ⟨1 - t / tmax, t / tmax, sub_nonneg.mpr ((div_le_one htmax_pos).mpr ht_le),
        div_nonneg ht_nn htmax_pos.le, by ring, ?_⟩
      ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hne_tm : tmax ≠ 0 := htmax_pos.ne'; field_simp; ring
    · refine ⟨(A.convex_halfspacePolyhedron b).segment_subset hv_P htmax_mem hx_seg, ?_⟩
      rcases hx_seg with ⟨a, b_coef, _, hb_nn, hab, rfl⟩
      refine PointedCone.mem_hull_singleton.mpr ⟨b_coef * tmax, mul_nonneg hb_nn htmax_pos.le, ?_⟩
      calc (b_coef * tmax) • d = (a + b_coef) • v - (a • v + b_coef • (v - tmax • d)) := by module
        _ = v - (a • v + b_coef • (v - tmax • d)) := by rw [hab, one_smul]
  have hext_ray : IsExtreme ℝ P {x ∈ P | v - x ∈ (ℝ ∙₊ d)} := by
    refine ⟨Set.sep_subset _ _, fun x₁ hx₁ x₂ hx₂ x hx_in hopen ↦ ⟨hx₁, ?_⟩⟩
    rcases hopen with ⟨a, b_coef, ha_pos, hb_pos, hab, rfl⟩
    have hvx₁ : v - x₁ ∈ activeCone A b v := mem_activeCone_iff.mpr fun i hi ↦ by
      have := hx₁ i; simp [Matrix.mulVec_sub, hi]; linarith
    have hvx₂ : v - x₂ ∈ activeCone A b v := mem_activeCone_iff.mpr fun i hi ↦ by
      have := hx₂ i; simp [Matrix.mulVec_sub, hi]; linarith
    have hcomb : a • (v - x₁) + b_coef • (v - x₂) ∈ (ℝ ∙₊ d) := by
      have heq : a • (v - x₁) + b_coef • (v - x₂) = v - (a • x₁ + b_coef • x₂) := by
        calc a • (v - x₁) + b_coef • (v - x₂)
            = (a + b_coef) • v - (a • x₁ + b_coef • x₂) := by module
          _ = v - (a • x₁ + b_coef • x₂) := by rw [hab, one_smul]
      rw [heq]; exact hx_in.2
    exact hd.isFaceOf.mem_of_smul_add_smul_mem_left hvx₁ hvx₂ ha_pos hb_pos hcomb
  have hu_ne : v - tmax • d ≠ v := fun heq ↦
    (smul_ne_zero htmax_pos.ne' hd_ne) (by
      calc tmax • d = v - (v - tmax • d) := by module
        _ = 0 := by rw [heq, sub_self])
  exact ⟨tmax, htmax_pos, isPolytopeEdge_segment_of_isExtreme hu_ne (hset_eq ▸ hext_ray), hset_eq⟩

/-- **Veselov–Chirkov bimodular polytope edge theorem.** Let `A : Matrix m n ℤ` and `b : m → ℤ`
cut out a full-dimensional bounded polytope
`P = (A.map Int.cast).halfspacePolyhedron (fun i ↦ (b i : ℝ))` in `n → ℝ` with `n` nonempty and
`A.IsSubdetBounded 2`. For every extreme point `v` of `P` and every extreme point `z` of
`integerHull ((A.map Int.cast).vertexCone (fun i ↦ (b i : ℝ)) v)`, there exists an edge `E` of `P`
(`IsPolytopeEdge P E`) containing both `v` and `z`. -/
theorem mem_edge_of_mem_extremePoints_integerHull_vertexCone
    {m n : Type*} [Finite m] [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix m n ℤ} {b : m → ℤ} {v z : n → ℝ}
    (hbdd : Bornology.IsBounded
      ((A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))))
    (hfull : (interior
      ((A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ)))).Nonempty)
    (hbimod : A.IsSubdetBounded 2)
    (hv : v ∈ Set.extremePoints ℝ
      ((A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))))
    (hz : z ∈ Set.extremePoints ℝ
      (integerHull ((A.map (Int.cast : ℤ → ℝ)).vertexCone (fun i ↦ (b i : ℝ)) v))) :
    ∃ E : Set (n → ℝ),
      IsPolytopeEdge
        ((A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))) E ∧
      v ∈ E ∧ z ∈ E := by
  classical
  set AR : Matrix m n ℝ := A.map (Int.cast : ℤ → ℝ); set bR : m → ℝ := fun i ↦ (b i : ℝ)
  set P := AR.halfspacePolyhedron bR
  rcases eq_or_exists_ray_of_mem_extremePoints_integerHull hbimod hv hz with
    ⟨_, hz_eq_v⟩ | ⟨_, h2v_int, r, hr_ne, habs_r, _, hz_eq, hr_face⟩
  · obtain ⟨x₀, hx₀_int⟩ := hfull
    have hx₀_ne : v - x₀ ≠ 0 := fun h0 ↦ by
      have hv_int : v ∈ interior P := sub_eq_zero.mp h0 ▸ hx₀_int
      obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hv_int)
      let j₀ : n := Classical.arbitrary n; let δ : n → ℝ := Pi.single j₀ (ε / 2)
      have hδ_norm : ‖δ‖ < ε := lt_of_le_of_lt
        ((pi_norm_le_iff_of_nonneg (half_pos hε_pos).le).mpr fun j ↦ by
          by_cases hj : j = j₀ <;> simp [δ, hj, abs_of_pos hε_pos, (half_pos hε_pos).le])
        (by linarith)
      have hplus : v + δ ∈ P := hball (by rw [Metric.mem_ball, dist_eq_norm]; simpa using hδ_norm)
      have hminus : v - δ ∈ P :=
        hball (by rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hδ_norm)
      have heq := hv.2 hplus hminus ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
      have hδ0 : δ j₀ = 0 := congr_fun (add_left_cancel (heq.trans (add_zero v).symm)) j₀
      simp only [δ, Pi.single_eq_same] at hδ0; linarith
    have hx₀_K : v - x₀ ∈ activeCone AR bR v := mem_activeCone_iff.mpr fun i hi ↦ by
      have := (interior_subset hx₀_int) i; simp [Matrix.mulVec_sub, hi]; linarith
    obtain ⟨gens, hgens_ext, hK_hull⟩ :=
      PointedCone.FG.eq_hull_extremalRayGens (fg_activeCone AR bR v) (salient_activeCone hv)
    have hgens_ne : gens.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      simp only [hemp, Finset.coe_empty, Submodule.span_empty] at hK_hull
      change v - x₀ ∈ activeCone AR bR v at hx₀_K; rw [hK_hull] at hx₀_K; exact hx₀_ne hx₀_K
    obtain ⟨d, hd_in⟩ := hgens_ne
    obtain ⟨tmax, _, hEdge, _⟩ := ray_inter_isPolytopeEdge hbdd hv (hgens_ext d hd_in)
    exact ⟨segment ℝ v (v - tmax • d), hEdge, left_mem_segment ℝ _ _,
      hz_eq_v ▸ left_mem_segment ℝ _ _⟩
  · set rR : n → ℝ := fun j ↦ (r j : ℝ)
    have hrR_ne : rR ≠ 0 := fun h0 ↦
      hr_ne (funext fun j ↦ Int.cast_injective (α := ℝ) (by simpa [rR] using congr_fun h0 j))
    obtain ⟨tmax, _, hEdge, hset_eq⟩ := ray_inter_isPolytopeEdge hbdd hv ⟨hrR_ne, hr_face⟩
    rcases (extremePoints_convexHull_subset hz).2 with ⟨z_int, hz_int_eq⟩
    rcases h2v_int with ⟨zv, hzv_eq⟩
    have hv_ext := Matrix.mem_extremePoints_halfspacePolyhedron_iff.mp hv
    have hz_P : z ∈ P := fun k ↦ by
      have hcalc : (AR *ᵥ z) k = (AR *ᵥ v) k - (1 / 2 : ℝ) * ((A *ᵥ r) k : ℝ) := by
        rw [hz_eq, Matrix.mulVec_sub, Matrix.mulVec_smul]; simp [AR, rR, Matrix.mulVec, dotProduct]
      have hvk_le := hv_ext.1 k; have hrk_lo := neg_le_of_abs_le (habs_r k)
      rcases (by omega : (A *ᵥ r) k ≥ 0 ∨ (A *ᵥ r) k = -1 ∨ (A *ᵥ r) k = -2) with
        hr_nn | hr_m1 | hr_m2
      · have : (0 : ℝ) ≤ ((A *ᵥ r) k : ℝ) := by exact_mod_cast hr_nn
        linarith
      · rcases eq_or_lt_of_le hvk_le with hact | hslack
        · exact (extremePoints_convexHull_subset hz).1 k hact
        · have h2vk : 2 * (AR *ᵥ v) k = ((A *ᵥ zv) k : ℝ) := by
            rw [show (2 : ℝ) * (AR *ᵥ v) k = (AR *ᵥ ((2 : ℝ) • v)) k by simp [Matrix.mulVec_smul],
              ← hzv_eq]; simp [AR, Matrix.mulVec, dotProduct]
          have hlt_Z : (A *ᵥ zv) k < 2 * b k := by
            exact_mod_cast (by push_cast; have hbR : bR k = (b k : ℝ) := rfl; linarith :
              ((A *ᵥ zv) k : ℝ) < ((2 * b k : ℤ) : ℝ))
          have hle_R : ((A *ᵥ zv) k : ℝ) ≤ 2 * (b k : ℝ) - 1 := by
            exact_mod_cast (by omega : (A *ᵥ zv) k ≤ 2 * b k - 1)
          rw [hcalc, hr_m1, Int.cast_neg, Int.cast_one]
          have hbR : bR k = (b k : ℝ) := rfl; linarith
      · rcases eq_or_lt_of_le hvk_le with hact | hslack
        · exact (extremePoints_convexHull_subset hz).1 k hact
        · have hzk : (AR *ᵥ z) k = (((A *ᵥ z_int) k : ℤ) : ℝ) := by
            rw [← hz_int_eq]; simp [AR, Matrix.mulVec, dotProduct]
          have hvk_eq : (AR *ᵥ v) k = (((A *ᵥ z_int) k - 1 : ℤ) : ℝ) := by
            rw [hcalc, hr_m2, Int.cast_neg, Int.cast_ofNat] at hzk; push_cast; linarith
          have hlt_Z : (A *ᵥ z_int) k - 1 < b k := by
            exact_mod_cast (hvk_eq ▸ hslack : (((A *ᵥ z_int) k - 1 : ℤ) : ℝ) < (b k : ℝ))
          have hle_R : (((A *ᵥ z_int) k : ℤ) : ℝ) ≤ (b k : ℝ) := by
            exact_mod_cast (by omega : (A *ᵥ z_int) k ≤ b k)
          rwa [hzk]
    have hz_in_seg : z ∈ segment ℝ v (v - tmax • rR) := by
      rw [← hset_eq]; refine ⟨hz_P, PointedCone.mem_hull_singleton.mpr ⟨1 / 2, by norm_num, ?_⟩⟩
      rw [hz_eq]; module
    exact ⟨segment ℝ v (v - tmax • rR), hEdge, left_mem_segment ℝ _ _, hz_in_seg⟩

/-- **Segment form of the Veselov–Chirkov bimodular polytope edge theorem.** Under the hypotheses
of `mem_edge_of_mem_extremePoints_integerHull_vertexCone`, there exists an adjacent vertex
`u ≠ v` of `P` such that `segment ℝ v u` is an extreme subset of `P` and `z ∈ segment ℝ v u`. -/
theorem exists_segment_of_mem_extremePoints_integerHull
    {m n : Type*} [Finite m] [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix m n ℤ} {b : m → ℤ} {v z : n → ℝ}
    (hbdd : Bornology.IsBounded
      ((A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))))
    (hfull : (interior
      ((A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ)))).Nonempty)
    (hbimod : A.IsSubdetBounded 2)
    (hv : v ∈ Set.extremePoints ℝ
      ((A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))))
    (hz : z ∈ Set.extremePoints ℝ
      (integerHull ((A.map (Int.cast : ℤ → ℝ)).vertexCone (fun i ↦ (b i : ℝ)) v))) :
    ∃ u ∈ Set.extremePoints ℝ
      ((A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))),
      u ≠ v ∧
      IsExtreme ℝ ((A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ)))
        (segment ℝ v u) ∧
      z ∈ segment ℝ v u := by
  obtain ⟨E, hE, hvE, hzE⟩ :=
    mem_edge_of_mem_extremePoints_integerHull_vertexCone hbdd hfull hbimod hv hz
  obtain ⟨u, hu_ext, hu_ne, rfl⟩ :=
    hE.exists_eq_segment (isRationalPolyhedron_int_halfspacePolyhedron A b) hbdd hvE hv
  exact ⟨u, hu_ext, hu_ne, hE.isExtreme, hzE⟩

end BimodularVertexCone

/-! ### Concrete 2-dimensional bimodular witness and 3-modular sharpness counterexample -/

section Benchmarks

private lemma isSubdetBounded_fin_three_fin_two (A : Matrix (Fin 3) (Fin 2) ℤ) (Δ : ℕ)
    (h01 : (A 0 0 * A 1 1 - A 0 1 * A 1 0).natAbs ≤ Δ)
    (h02 : (A 0 0 * A 2 1 - A 0 1 * A 2 0).natAbs ≤ Δ)
    (h12 : (A 1 0 * A 2 1 - A 1 1 * A 2 0).natAbs ≤ Δ) : A.IsSubdetBounded Δ := fun e ↦ by
  rw [Matrix.det_fin_two]; simp only [Matrix.submatrix_apply, id_eq]
  have hne : e 0 ≠ e 1 := fun h ↦ absurd (e.injective h) (by decide)
  have hsw : ∀ a b : ℤ, (a - b).natAbs = (b - a).natAbs := fun a b ↦ by
    rw [show a - b = -(b - a) by ring, Int.natAbs_neg]
  have h01' : (A 1 0 * A 0 1 - A 1 1 * A 0 0).natAbs ≤ Δ := by rw [hsw]; convert h01 using 2; ring
  have h02' : (A 2 0 * A 0 1 - A 2 1 * A 0 0).natAbs ≤ Δ := by rw [hsw]; convert h02 using 2; ring
  have h12' : (A 2 0 * A 1 1 - A 2 1 * A 1 0).natAbs ≤ Δ := by rw [hsw]; convert h12 using 2; ring
  match he0 : e 0, he1 : e 1 with
  | 0, 0 | 1, 1 | 2, 2 => exact (hne (he0.trans he1.symm)).elim
  | 0, 1 => exact h01 | 0, 2 => exact h02 | 1, 0 => exact h01'
  | 1, 2 => exact h12 | 2, 0 => exact h02' | 2, 1 => exact h12'

private lemma not_isSubdetBounded_of_rows_fin_two (A : Matrix (Fin 3) (Fin 2) ℤ) (Δ : ℕ)
    (i₀ i₁ : Fin 3) (hgt : Δ < (A i₀ 0 * A i₁ 1 - A i₀ 1 * A i₁ 0).natAbs) :
    ¬ A.IsSubdetBounded Δ := fun hle ↦ by
  have hne : i₀ ≠ i₁ := by
    rintro rfl; rw [mul_comm (A i₀ 0) (A i₀ 1), sub_self] at hgt; norm_num at hgt
  have h := hle ⟨![i₀, i₁], fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | rfl | exact (hne hab).elim | exact (hne hab.symm).elim⟩
  rw [Matrix.det_fin_two] at h
  change (A i₀ 0 * A i₁ 1 - A i₀ 1 * A i₁ 0).natAbs ≤ Δ at h; omega

private lemma fin_two_poly_witness {P : Set (Fin 2 → ℝ)}
    (hbox : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) (c₀ c₁ r : ℝ) (hr : 0 < r)
    (hball : ∀ x : Fin 2 → ℝ, |x 0 - c₀| < r → |x 1 - c₁| < r → x ∈ P) :
    Bornology.IsBounded P ∧ (interior P).Nonempty := by
  refine ⟨(Metric.isBounded_iff_subset_closedBall 0).mpr ⟨1, fun x hx ↦
    Metric.mem_closedBall.mpr <| (dist_zero_right x).symm ▸
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
        fin_cases j <;> [exact (hbox x hx).1; exact (hbox x hx).2]⟩,
    ⟨![c₀, c₁], mem_interior.mpr ⟨Metric.ball ![c₀, c₁] r, fun x hx ↦ ?_,
      Metric.isOpen_ball, Metric.mem_ball_self hr⟩⟩⟩
  rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hr] at hx
  exact hball x (by simpa using hx 0) (by simpa using hx 1)

private lemma mulVec_int_fin_two_apply (A : Matrix (Fin 3) (Fin 2) ℤ) (x : Fin 2 → ℝ) (i : Fin 3) :
    (Matrix.mulVec (A.map (Int.cast : ℤ → ℝ)) x) i = (A i 0 : ℝ) * x 0 + (A i 1 : ℝ) * x 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma mem_halfspacePolyhedron_fin_three (A : Matrix (Fin 3) (Fin 2) ℤ) (b : Fin 3 → ℤ)
    (x : Fin 2 → ℝ) :
    x ∈ (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ)) ↔
      (A 0 0 : ℝ) * x 0 + (A 0 1 : ℝ) * x 1 ≤ (b 0 : ℝ) ∧
      (A 1 0 : ℝ) * x 0 + (A 1 1 : ℝ) * x 1 ≤ (b 1 : ℝ) ∧
      (A 2 0 : ℝ) * x 0 + (A 2 1 : ℝ) * x 1 ≤ (b 2 : ℝ) := by
  rw [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
  exact ⟨fun h ↦ ⟨by simpa [← mulVec_int_fin_two_apply] using h 0,
      by simpa [← mulVec_int_fin_two_apply] using h 1,
      by simpa [← mulVec_int_fin_two_apply] using h 2⟩,
    fun ⟨_, _, _⟩ i ↦ by fin_cases i <;> simpa [mulVec_int_fin_two_apply]⟩

private lemma le_of_mem_integerHull_fin_two {C : Set (Fin 2 → ℝ)} (a₀ a₁ r : ℝ)
    (hS : ∀ y ∈ C ∩ intPoints (Fin 2), a₀ * y 0 + a₁ * y 1 ≤ r)
    {x : Fin 2 → ℝ} (hx : x ∈ integerHull C) : a₀ * x 0 + a₁ * x 1 ≤ r := by
  have hconv : Convex ℝ {y : Fin 2 → ℝ | a₀ * y 0 + a₁ * y 1 ≤ r} :=
    fun y₁ hy₁ y₂ hy₂ c₁ c₂ hc₁ hc₂ hsum ↦ by
    change a₀ * y₁ 0 + a₁ * y₁ 1 ≤ r at hy₁; change a₀ * y₂ 0 + a₁ * y₂ 1 ≤ r at hy₂
    calc a₀ * (c₁ * y₁ 0 + c₂ * y₂ 0) + a₁ * (c₁ * y₁ 1 + c₂ * y₂ 1)
        = c₁ * (a₀ * y₁ 0 + a₁ * y₁ 1) + c₂ * (a₀ * y₂ 0 + a₁ * y₂ 1) := by ring
      _ ≤ c₁ * r + c₂ * r := by gcongr
      _ = r := by rw [← add_mul, hsum, one_mul]
  rw [integerHull_def] at hx; exact convexHull_min (fun _ h ↦ hS _ h) hconv hx

private lemma extremePoint_fin_two_of_two_le {S : Set (Fin 2 → ℝ)} {z : Fin 2 → ℝ} (hz : z ∈ S)
    (a₀ a₁ r b₀ b₁ s : ℝ) (hdet : a₀ * b₁ - a₁ * b₀ ≠ 0)
    (ha : ∀ x ∈ S, a₀ * x 0 + a₁ * x 1 ≤ r) (hza : a₀ * z 0 + a₁ * z 1 = r)
    (hb : ∀ x ∈ S, b₀ * x 0 + b₁ * x 1 ≤ s) (hzb : b₀ * z 0 + b₁ * z 1 = s) :
    z ∈ Set.extremePoints ℝ S := by
  refine ⟨hz, fun x₁ hx₁ x₂ hx₂ ⟨c₁, c₂, hc₁, hc₂, hsum, hmid⟩ ↦ ?_⟩
  have hm0 : c₁ * x₁ 0 + c₂ * x₂ 0 = z 0 := by simpa using congr_fun hmid 0
  have hm1 : c₁ * x₁ 1 + c₂ * x₂ 1 = z 1 := by simpa using congr_fun hmid 1
  have ha1 := ha x₁ hx₁; have ha2 := ha x₂ hx₂; have hb1 := hb x₁ hx₁; have hb2 := hb x₂ hx₂
  have hca : c₁ * (a₀ * x₁ 0 + a₁ * x₁ 1 - r) + c₂ * (a₀ * x₂ 0 + a₁ * x₂ 1 - r) = 0 := by
    calc c₁ * (a₀ * x₁ 0 + a₁ * x₁ 1 - r) + c₂ * (a₀ * x₂ 0 + a₁ * x₂ 1 - r)
        = a₀ * (c₁ * x₁ 0 + c₂ * x₂ 0) + a₁ * (c₁ * x₁ 1 + c₂ * x₂ 1) - (c₁ + c₂) * r := by ring
      _ = 0 := by rw [hm0, hm1, hsum, one_mul, hza, sub_self]
  have hcb : c₁ * (b₀ * x₁ 0 + b₁ * x₁ 1 - s) + c₂ * (b₀ * x₂ 0 + b₁ * x₂ 1 - s) = 0 := by
    calc c₁ * (b₀ * x₁ 0 + b₁ * x₁ 1 - s) + c₂ * (b₀ * x₂ 0 + b₁ * x₂ 1 - s)
        = b₀ * (c₁ * x₁ 0 + c₂ * x₂ 0) + b₁ * (c₁ * x₁ 1 + c₂ * x₂ 1) - (c₁ + c₂) * s := by ring
      _ = 0 := by rw [hm0, hm1, hsum, one_mul, hzb, sub_self]
  have hxa : a₀ * x₁ 0 + a₁ * x₁ 1 = r := by nlinarith
  have hxb : b₀ * x₁ 0 + b₁ * x₁ 1 = s := by nlinarith
  have hx0 : x₁ 0 = z 0 := sub_eq_zero.mp ((mul_eq_zero.mp (by
    linear_combination b₁ * hxa - a₁ * hxb - b₁ * hza + a₁ * hzb :
      (a₀ * b₁ - a₁ * b₀) * (x₁ 0 - z 0) = 0)).resolve_left hdet)
  have hx1 : x₁ 1 = z 1 := sub_eq_zero.mp ((mul_eq_zero.mp (by
    linear_combination a₀ * hxb - b₀ * hxa - a₀ * hzb + b₀ * hza :
      (a₀ * b₁ - a₁ * b₀) * (x₁ 1 - z 1) = 0)).resolve_left hdet)
  ext j; fin_cases j <;> simp [hx0, hx1]

/-- Benchmark bimodular matrix `A₂` cutting out the triangle
`{(x₀, x₁) | x₀ + x₁ ≤ 1, x₀ - x₁ ≤ 0, -x₀ ≤ 0}`. -/
@[expose] def bimodularTriangleMatrix : Matrix (Fin 3) (Fin 2) ℤ :=
  Matrix.of ![![1, 1], ![1, -1], ![-1, 0]]

/-- Definitional unfolding of `Optimization.bimodularTriangleMatrix`. -/
lemma bimodularTriangleMatrix_def :
    bimodularTriangleMatrix = Matrix.of ![![1, 1], ![1, -1], ![-1, 0]] := rfl

/-- Coordinate evaluation of `Optimization.bimodularTriangleMatrix`. -/
@[simp, grind =]
lemma bimodularTriangleMatrix_apply (i : Fin 3) (j : Fin 2) :
    bimodularTriangleMatrix i j = (![![1, 1], ![1, -1], ![-1, 0]] : Fin 3 → Fin 2 → ℤ) i j := rfl

/-- Right-hand side `b₂ = ![1, 0, 0]` for the 2-dimensional bimodular triangle benchmark. -/
@[expose] def bimodularTriangleRhs : Fin 3 → ℤ := ![1, 0, 0]

/-- Definitional unfolding of `Optimization.bimodularTriangleRhs`. -/
lemma bimodularTriangleRhs_def : bimodularTriangleRhs = ![1, 0, 0] := rfl

/-- Coordinate evaluation of `Optimization.bimodularTriangleRhs`. -/
@[simp, grind =]
lemma bimodularTriangleRhs_apply (i : Fin 3) :
    bimodularTriangleRhs i = (![1, 0, 0] : Fin 3 → ℤ) i := rfl

/-- The benchmark matrix `bimodularTriangleMatrix` is strictly bimodular: every `2 × 2` minor has
`natAbs ≤ 2`, and `bimodularTriangleMatrix.IsSubdetBounded 1` fails. -/
theorem isSubdetBounded_bimodularTriangleMatrix :
    bimodularTriangleMatrix.IsSubdetBounded 2 ∧ ¬ bimodularTriangleMatrix.IsSubdetBounded 1 :=
  ⟨isSubdetBounded_fin_three_fin_two _ 2 (by decide) (by decide) (by decide),
    not_isSubdetBounded_of_rows_fin_two _ 1 0 1 (by decide)⟩

/-- **Concrete 2-dimensional bimodular vertex and edge witness.** For `bimodularTriangleMatrix`
and `bimodularTriangleRhs`, the polytope `P₂` is bounded and full-dimensional, the fractional
point `v₂ = ![1/2, 1/2]` is a non-integral extreme point of `P₂`, the origin `z₂ = ![0, 0]` is an
extreme point of the integer hull of the vertex cone at `v₂`, and an edge of `P₂` contains both
`v₂` and `z₂`. -/
theorem bimodularTriangle_vertex_edge_witness :
    let P₂ :=
      (bimodularTriangleMatrix.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
        (fun i ↦ (bimodularTriangleRhs i : ℝ))
    let v₂ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let z₂ : Fin 2 → ℝ := ![0, 0]
    Bornology.IsBounded P₂ ∧ (interior P₂).Nonempty ∧ v₂ ∈ Set.extremePoints ℝ P₂ ∧
      v₂ ∉ intPoints (Fin 2) ∧ z₂ ∈ Set.extremePoints ℝ
        (integerHull ((bimodularTriangleMatrix.map (Int.cast : ℤ → ℝ)).vertexCone
          (fun i ↦ (bimodularTriangleRhs i : ℝ)) v₂)) ∧
      ∃ E : Set (Fin 2 → ℝ), IsPolytopeEdge P₂ E ∧ v₂ ∈ E ∧ z₂ ∈ E := by
  classical
  set A₂R := bimodularTriangleMatrix.map (Int.cast : ℤ → ℝ)
  set b₂R : Fin 3 → ℝ := fun i ↦ (bimodularTriangleRhs i : ℝ)
  set P₂ := A₂R.halfspacePolyhedron b₂R
  set v₂ : Fin 2 → ℝ := ![1 / 2, 1 / 2]; set z₂ : Fin 2 → ℝ := ![0, 0]
  have hP₂ : ∀ x : Fin 2 → ℝ, x ∈ P₂ ↔ x 0 + x 1 ≤ 1 ∧ x 0 - x 1 ≤ 0 ∧ -x 0 ≤ 0 := fun x ↦ by
    simpa [P₂, A₂R, b₂R] using
      mem_halfspacePolyhedron_fin_three bimodularTriangleMatrix bimodularTriangleRhs x
  obtain ⟨hbdd, hfull⟩ := fin_two_poly_witness
    (fun x hx ↦ by obtain ⟨_, _, _⟩ := (hP₂ x).mp hx; exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
      abs_le.mpr ⟨by linarith, by linarith⟩⟩)
    (1 / 6) (1 / 2) (1 / 12) (by norm_num) fun x hx0 hx1 ↦ by
      rw [abs_lt] at hx0 hx1; exact (hP₂ x).mpr ⟨by linarith, by linarith, by linarith⟩
  have hv₂_ext : v₂ ∈ Set.extremePoints ℝ P₂ :=
    extremePoint_fin_two_of_two_le ((hP₂ v₂).mpr (by norm_num [v₂])) 1 1 1 1 (-1) 0 (by norm_num)
      (fun x hx ↦ by linarith [(hP₂ x).mp hx]) (by norm_num [v₂])
      (fun x hx ↦ by linarith [(hP₂ x).mp hx]) (by norm_num [v₂])
  have hv₂_not : v₂ ∉ intPoints (Fin 2) := fun ⟨z, hz⟩ ↦ by
    have h0 : (z 0 : ℝ) = 1 / 2 := by simpa [v₂] using congr_fun hz 0
    have : (0 : ℤ) < z 0 := by exact_mod_cast (by linarith : (0 : ℝ) < (z 0 : ℝ))
    have : z 0 < 1 := by exact_mod_cast (by linarith : (z 0 : ℝ) < 1)
    omega
  have hC₂ : ∀ y ∈ A₂R.vertexCone b₂R v₂, y 0 + y 1 ≤ 1 ∧ y 0 - y 1 ≤ 0 := fun y hy ↦ by
    have h0 := hy 0 (by rw [mulVec_int_fin_two_apply]; norm_num [v₂, b₂R])
    have h1 := hy 1 (by rw [mulVec_int_fin_two_apply]; norm_num [v₂, b₂R])
    rw [mulVec_int_fin_two_apply] at h0 h1; norm_num [b₂R] at h0 h1
    exact ⟨by linarith, by linarith⟩
  have hz₂_cone : z₂ ∈ A₂R.vertexCone b₂R v₂ := fun i _ ↦ by
    rw [mulVec_int_fin_two_apply]; fin_cases i <;> simp [z₂, b₂R]
  have hz₂_ext : z₂ ∈ Set.extremePoints ℝ (integerHull (A₂R.vertexCone b₂R v₂)) :=
    extremePoint_fin_two_of_two_le
      (subset_convexHull ℝ _ ⟨hz₂_cone, ⟨0, by ext j; fin_cases j <;> simp [z₂]⟩⟩)
      1 0 0 1 (-1) 0 (by norm_num)
      (fun x hx ↦ by
        simpa using le_of_mem_integerHull_fin_two 1 0 0 (fun y ⟨hy_cone, ⟨m, hm⟩⟩ ↦ by
          obtain ⟨_, _⟩ := hC₂ y hy_cone; have hm0 : (m 0 : ℝ) = y 0 := congr_fun hm 0
          have hm1 : (m 1 : ℝ) = y 1 := congr_fun hm 1
          have h2Z : 2 * m 0 ≤ 1 := by
            exact_mod_cast (by push_cast; linarith : ((2 * m 0 : ℤ) : ℝ) ≤ (1 : ℝ))
          have hm0_le : ((m 0 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast (by omega : m 0 ≤ 0)
          linarith) hx) (by norm_num [z₂])
      (fun x hx ↦ by
        have h := le_of_mem_integerHull_fin_two 1 (-1) 0
          (fun y hy ↦ by linarith [(hC₂ y hy.1).2]) hx
        linarith) (by norm_num [z₂])
  obtain ⟨E, hE, hvE, hzE⟩ := mem_edge_of_mem_extremePoints_integerHull_vertexCone
    hbdd hfull isSubdetBounded_bimodularTriangleMatrix.1 hv₂_ext hz₂_ext
  exact ⟨hbdd, hfull, hv₂_ext, hv₂_not, hz₂_ext, E, hE, hvE, hzE⟩

/-- Counterexample 3-modular matrix `A₃` with rows `(3, 2)`, `(-3, -1)`, `(0, -1)`. Every
`2 × 2` minor has `|det| = 3`, showing sharpness of `Δ = 2` in Veselov–Chirkov Theorem 2. -/
@[expose] def trimodularCounterexampleMatrix : Matrix (Fin 3) (Fin 2) ℤ :=
  Matrix.of ![![3, 2], ![-3, -1], ![0, -1]]

/-- Definitional unfolding of `Optimization.trimodularCounterexampleMatrix`. -/
lemma trimodularCounterexampleMatrix_def :
    trimodularCounterexampleMatrix = Matrix.of ![![3, 2], ![-3, -1], ![0, -1]] := rfl

/-- Coordinate evaluation of `Optimization.trimodularCounterexampleMatrix`. -/
@[simp, grind =]
lemma trimodularCounterexampleMatrix_apply (i : Fin 3) (j : Fin 2) :
    trimodularCounterexampleMatrix i j =
      (![![3, 2], ![-3, -1], ![0, -1]] : Fin 3 → Fin 2 → ℤ) i j := rfl

/-- Right-hand side `b₃ = ![1, 0, 0]` for the 3-modular counterexample. -/
@[expose] def trimodularCounterexampleRhs : Fin 3 → ℤ := ![1, 0, 0]

/-- Definitional unfolding of `Optimization.trimodularCounterexampleRhs`. -/
lemma trimodularCounterexampleRhs_def : trimodularCounterexampleRhs = ![1, 0, 0] := rfl

/-- Coordinate evaluation of `Optimization.trimodularCounterexampleRhs`. -/
@[simp, grind =]
lemma trimodularCounterexampleRhs_apply (i : Fin 3) :
    trimodularCounterexampleRhs i = (![1, 0, 0] : Fin 3 → ℤ) i := rfl

/-- Every `2 × 2` full-column subdeterminant of `trimodularCounterexampleMatrix` has absolute
value at most `3` (and `IsSubdetBounded 2` fails). -/
theorem isSubdetBounded_trimodularCounterexampleMatrix :
    trimodularCounterexampleMatrix.IsSubdetBounded 3 ∧
      ¬ trimodularCounterexampleMatrix.IsSubdetBounded 2 :=
  ⟨isSubdetBounded_fin_three_fin_two _ 3 (by decide) (by decide) (by decide),
    not_isSubdetBounded_of_rows_fin_two _ 2 0 1 (by decide)⟩

/-- **3-modular sharpness counterexample (`Δ = 3`).** The triangle `P₃` cut out by
`trimodularCounterexampleMatrix *ᵥ x ≤ ![1, 0, 0]` is bounded and full-dimensional with extreme
point `v₃ = ![-1/3, 1]`. The integer point `z₃ = ![1, -1]` is an extreme point of the integer hull
of the vertex cone at `v₃`, yet `z₃ ∉ P₃` and therefore no edge (nor subset) of `P₃` contains
`z₃`. -/
theorem not_mem_edge_trimodularCounterexample :
    let P₃ :=
      (trimodularCounterexampleMatrix.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
        (fun i ↦ (trimodularCounterexampleRhs i : ℝ))
    let v₃ : Fin 2 → ℝ := ![-1 / 3, 1]
    let z₃ : Fin 2 → ℝ := ![1, -1]
    Bornology.IsBounded P₃ ∧ (interior P₃).Nonempty ∧ v₃ ∈ Set.extremePoints ℝ P₃ ∧
      z₃ ∈ Set.extremePoints ℝ
        (integerHull ((trimodularCounterexampleMatrix.map (Int.cast : ℤ → ℝ)).vertexCone
          (fun i ↦ (trimodularCounterexampleRhs i : ℝ)) v₃)) ∧
      z₃ ∉ P₃ ∧ ¬ ∃ E : Set (Fin 2 → ℝ), IsPolytopeEdge P₃ E ∧ z₃ ∈ E := by
  classical
  set A₃R := trimodularCounterexampleMatrix.map (Int.cast : ℤ → ℝ)
  set b₃R : Fin 3 → ℝ := fun i ↦ (trimodularCounterexampleRhs i : ℝ)
  set P₃ := A₃R.halfspacePolyhedron b₃R
  set v₃ : Fin 2 → ℝ := ![-1 / 3, 1]; set z₃ : Fin 2 → ℝ := ![1, -1]
  have hP₃ : ∀ x : Fin 2 → ℝ,
      x ∈ P₃ ↔ 3 * x 0 + 2 * x 1 ≤ 1 ∧ -3 * x 0 - x 1 ≤ 0 ∧ -x 1 ≤ 0 := fun x ↦ by
    simpa [P₃, A₃R, b₃R] using
      mem_halfspacePolyhedron_fin_three trimodularCounterexampleMatrix trimodularCounterexampleRhs x
  obtain ⟨hbdd, hfull⟩ := fin_two_poly_witness
    (fun x hx ↦ by obtain ⟨_, _, _⟩ := (hP₃ x).mp hx; exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
      abs_le.mpr ⟨by linarith, by linarith⟩⟩)
    0 (1 / 4) (1 / 20) (by norm_num) fun x hx0 hx1 ↦ by
      rw [abs_lt] at hx0 hx1; exact (hP₃ x).mpr ⟨by linarith, by linarith, by linarith⟩
  have hv₃_ext : v₃ ∈ Set.extremePoints ℝ P₃ :=
    extremePoint_fin_two_of_two_le ((hP₃ v₃).mpr (by norm_num [v₃])) 3 2 1 (-3) (-1) 0 (by norm_num)
      (fun x hx ↦ by linarith [(hP₃ x).mp hx]) (by norm_num [v₃])
      (fun x hx ↦ by linarith [(hP₃ x).mp hx]) (by norm_num [v₃])
  have hC₃ : ∀ y ∈ A₃R.vertexCone b₃R v₃, 3 * y 0 + 2 * y 1 ≤ 1 ∧ -3 * y 0 - y 1 ≤ 0 :=
    fun y hy ↦ by
      have h0 := hy 0 (by rw [mulVec_int_fin_two_apply]; norm_num [v₃, b₃R])
      have h1 := hy 1 (by rw [mulVec_int_fin_two_apply]; norm_num [v₃, b₃R])
      rw [mulVec_int_fin_two_apply] at h0 h1; norm_num [b₃R] at h0 h1
      exact ⟨by linarith, by linarith⟩
  have hz₃_cone : z₃ ∈ A₃R.vertexCone b₃R v₃ := fun i hi ↦ by
    rw [mulVec_int_fin_two_apply]; fin_cases i
    · norm_num [z₃, b₃R]
    · norm_num [z₃, b₃R]
    · exfalso; rw [mulVec_int_fin_two_apply] at hi; norm_num [v₃, b₃R] at hi
  have hz₃_ext : z₃ ∈ Set.extremePoints ℝ (integerHull (A₃R.vertexCone b₃R v₃)) :=
    extremePoint_fin_two_of_two_le
      (subset_convexHull ℝ _ ⟨hz₃_cone, ⟨![1, -1], by ext j; fin_cases j <;> simp [z₃]⟩⟩)
      3 2 1 1 1 0 (by norm_num)
      (fun x hx ↦ le_of_mem_integerHull_fin_two 3 2 1 (fun y hy ↦ (hC₃ y hy.1).1) hx)
      (by norm_num [z₃])
      (fun x hx ↦ by
        have h := le_of_mem_integerHull_fin_two 1 1 0 (fun y ⟨hy_cone, ⟨m, hm⟩⟩ ↦ by
          obtain ⟨_, _⟩ := hC₃ y hy_cone; have hm0 : (m 0 : ℝ) = y 0 := congr_fun hm 0
          have hm1 : (m 1 : ℝ) = y 1 := congr_fun hm 1
          have h1Z : 3 * m 0 + 2 * m 1 ≤ 1 := by
            exact_mod_cast (by push_cast; linarith : ((3 * m 0 + 2 * m 1 : ℤ) : ℝ) ≤ (1 : ℝ))
          have h2Z : -3 * m 0 - m 1 ≤ 0 := by
            exact_mod_cast (by push_cast; linarith : ((-3 * m 0 - m 1 : ℤ) : ℝ) ≤ (0 : ℝ))
          have h11R : ((m 0 + m 1 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast (by omega : m 0 + m 1 ≤ 0)
          rw [Int.cast_add, hm0, hm1] at h11R; linarith) hx
        linarith) (by norm_num [z₃])
  have hz₃_not_P₃ : z₃ ∉ P₃ := fun hz_mem ↦ by
    have hrow2 := hz_mem 2; rw [mulVec_int_fin_two_apply] at hrow2; norm_num [z₃, b₃R] at hrow2
  exact ⟨hbdd, hfull, hv₃_ext, hz₃_ext, hz₃_not_P₃, fun ⟨E, hE, hzE⟩ ↦ hz₃_not_P₃ (hE.subset hzE)⟩

end Benchmarks

end Optimization
