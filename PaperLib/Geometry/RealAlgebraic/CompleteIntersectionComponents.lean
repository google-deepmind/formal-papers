/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import TauCeti.Analysis.MvPolynomial.Jacobian
public import TauCeti.Topology.Algebra.MvPolynomial.ZeroLocus

import PaperLib.AlgebraicGeometry.ParahoricFlag.FiniteBezout
import PaperLib.AlgebraicGeometry.ParahoricFlag.JacobianSmooth
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.LocalizationLocalization
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Manifold.Morse.Hessian
import TauCeti.Geometry.Manifold.Morse.SquaredDistance
import TauCeti.Geometry.Manifold.RegularValue.Polynomial
import TauCeti.RingTheory.Localization.Away.Quotient
import TauCeti.RingTheory.Smooth.Jacobian
import TauCeti.RingTheory.Smooth.KrullDimension

/-!
# Connected-Component Bound for Smooth Real Complete Intersections

This module proves an explicit upper bound on the number of connected components of a smooth real
affine complete intersection `TauCeti.affineZeroLocus q ⊆ ℝ^n` cut out by `j ≤ n` polynomials
`q : Fin j → MvPolynomial (Fin n) ℝ` of total degree at most `d ≥ 1` with surjective Jacobian
everywhere on the zero locus:

`Nat.card (ConnectedComponents (TauCeti.affineZeroLocus q)) ≤ d ^ (n + j)`.

The proof combines:
1. **Generic Morse squared distance**: by
   `TauCeti.ae_forall_isManifoldNondegenerateCriticalPoint_norm_sq_sub_comp` and properness
   (`TauCeti.isProperMap_norm_sq_sub_toLp_affineZeroLocus`), choosing a generic center `a ∈ ℝ^n`
   yields a proper Morse function `x ↦ ‖x - a‖²` attaining a local minimum—hence a nondegenerate
   critical point—on every connected component of `M`.
2. **Lagrange multiplier polynomial system**: every critical point `x` of `x ↦ ‖x - a‖²` on `M`
   lifts uniquely to a zero `(x, λ) ∈ ℝ^{n + j}` of the polynomial system `G` of `n + j` equations
   of degree at most `d`, and nondegeneracy of the critical Hessian forces the `(n + j) × (n + j)`
   Jacobian determinant `u_det` of `G` to be nonzero at `(x, λ)`.
3. **Exact affine Bézout bound**: inverting `u_det` produces a smooth locus whose intermediate
   complete intersections have Krull dimension at most `(n + j) - s`, so
   `AlgebraicGeometry.Parahoric.card_minimalPrimes_le_bezout` bounds the number of critical points—
   and hence the number of connected components—by `d ^ (n + j)`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory MvPolynomial
open scoped ContDiff Manifold

namespace MvPolynomial

/-! ### 1. Krull Dimension Bound Away from the Full Jacobian Determinant -/

section JacobianKrullDim

/-- Over a field `K`, if an `M × M` matrix `A` has nonzero determinant, then for every `s ≤ M`,
its first `s` rows admit an invertible `s × s` minor. -/
private lemma exists_submatrix_det_ne_zero_of_det_ne_zero {K : Type*} [Field K] {M s : ℕ}
    (hs : s ≤ M) (A : Matrix (Fin M) (Fin M) K) (hdet : A.det ≠ 0) :
    ∃ col : Fin s ↪ Fin M,
      (Matrix.of fun (i j : Fin s) ↦ A ⟨j.val, by omega⟩ (col i)).det ≠ 0 := by
  classical
  have hrow_li : LinearIndependent K (fun r : Fin M ↦ A r) :=
    Matrix.linearIndependent_rows_of_det_ne_zero hdet
  let emb : Fin s ↪ Fin M := ⟨fun j ↦ ⟨j.val, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
  let B : Matrix (Fin s) (Fin M) K := Matrix.of fun j c ↦ A (emb j) c
  have hB_row_li : LinearIndependent K (fun j : Fin s ↦ B j) := hrow_li.comp emb emb.injective
  have hB_surj : Function.Surjective B.mulVecLin := by
    rw [← LinearMap.range_eq_top]
    have hrank : B.rank = s := by
      have hli_rank := B.finrank_span_range_row
      have hrow_eq : B.row = fun j : Fin s ↦ B j := rfl
      rw [← hli_rank, hrow_eq, finrank_span_eq_card hB_row_li, Fintype.card_fin]
    have hfin : Module.finrank K (LinearMap.range B.mulVecLin) =
        Module.finrank K (Fin s → K) := by
      rw [B.finrank_range_mulVecLin, Module.finrank_fin_fun]
      exact hrank
    exact Submodule.eq_top_of_finrank_eq hfin
  have hspan_cols : Submodule.span K (Set.range (fun c : Fin M ↦ B.col c)) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨v, hv⟩ := hB_surj y
    rw [← hv]
    have hmul : B.mulVecLin v = ∑ c : Fin M, v c • B.col c := by
      ext j
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [hmul]
    exact Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
  obtain ⟨I, hI_sub, hI_span, hI_li⟩ :=
    exists_linearIndependent K (Set.range (fun c : Fin M ↦ B.col c))
  have hI_top : Submodule.span K I = ⊤ := hI_span.trans hspan_cols
  let b : Module.Basis I K (Fin s → K) :=
    Module.Basis.mk hI_li (by rw [Subtype.range_coe, hI_top])
  have _ : Finite I := Module.Finite.finite_basis b
  have hI_card : Nat.card I = s := by
    have := Module.finrank_eq_nat_card_basis b
    rw [Module.finrank_fin_fun] at this
    exact this.symm
  let eI : Fin s ≃ I := (Finite.equivFinOfCardEq hI_card).symm
  have hpick : ∀ i : Fin s, ∃ c : Fin M, B.col c = (eI i).val := fun i ↦ hI_sub (eI i).property
  choose f hf using hpick
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ hEq
    apply eI.injective
    apply Subtype.ext
    rw [← hf i₁, ← hf i₂, hEq]
  let col : Fin s ↪ Fin M := ⟨f, hf_inj⟩
  refine ⟨col, ?_⟩
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · simp
  have _ : Nonempty (Fin s) := ⟨⟨0, hs_pos⟩⟩
  have hli_cols : LinearIndependent K
      (Matrix.of fun (i j : Fin s) ↦ B j (col i)).row := by
    have hfun : (Matrix.of fun (i j : Fin s) ↦ B j (col i)).row =
        (fun i : Fin s ↦ (eI i).val) := by
      funext i j
      exact congrFun (hf i) j
    rw [hfun]
    exact hI_li.comp eI eI.injective
  exact (Matrix.isUnit_iff_isUnit_det _ |>.mp
    (Matrix.linearIndependent_row_iff_isUnit.mp hli_cols)).ne_zero

/-- If `G : Fin M → MvPolynomial (Fin M) ℝ` has Jacobian determinant `u`, then for every
`s : Fin (M + 1)` the quotient of `Localization.Away u` by the first `s` equations has Krull
dimension at most `M - s`. -/
private lemma ringKrullDim_localizationAway_quotient_le_of_jacobianDet {M : ℕ}
    (G : Fin M → MvPolynomial (Fin M) ℝ) :
    let u : MvPolynomial (Fin M) ℝ := (Matrix.of fun (i j : Fin M) ↦ pderiv j (G i)).det
    ∀ s : Fin (M + 1),
      ringKrullDim (Localization.Away u ⧸ Ideal.span (Set.range fun i : Fin s.val ↦
        algebraMap (MvPolynomial (Fin M) ℝ) (Localization.Away u) (G ⟨i.val, by omega⟩))) ≤
        ((M - s.val : ℕ) : WithBot ℕ∞) := by
  classical
  intro u s
  let R := MvPolynomial (Fin M) ℝ
  let L := Localization.Away u
  let gs : Fin s.val → R := fun i ↦ G ⟨i.val, by omega⟩
  let I : Ideal R := Ideal.span (Set.range gs)
  let S := R ⧸ I
  let IL : Ideal L := I.map (algebraMap R L)
  have hIL_eq : Ideal.span (Set.range fun i : Fin s.val ↦ algebraMap R L (gs i)) = IL := by
    change Ideal.span (Set.range (algebraMap R L ∘ gs)) = (Ideal.span (Set.range gs)).map _
    rw [Ideal.map_span, Set.range_comp]
  rw [hIL_eq]
  rw [ringKrullDim_le_iff_height_le]
  intro P hP
  let uS : S := Ideal.Quotient.mk I u
  let _ : Algebra S (L ⧸ IL) := Ideal.Quotient.algebraQuotientOfLEComap (Ideal.le_comap_map)
  have _ : IsLocalization.Away uS (L ⧸ IL) := IsLocalization.Away.quotient u I
  let P₀ : Ideal S := P.under S
  have hP₀_prime : P₀.IsPrime := Ideal.IsPrime.comap _
  have huS_notMem : uS ∉ P₀ := by
    intro hmem
    have hunit : IsUnit (algebraMap S (L ⧸ IL) uS) :=
      IsLocalization.Away.algebraMap_isUnit uS
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P hmem hunit)
  let q : Ideal R := P₀.comap (Ideal.Quotient.mk I)
  have _ : q.IsPrime := Ideal.IsPrime.comap _
  have hu_notMem : u ∉ q := huS_notMem
  let κ := FractionRing (R ⧸ q)
  let φ : R →+* κ := (algebraMap (R ⧸ q) κ).comp (Ideal.Quotient.mk q)
  have hφ_ker : ∀ r : R, φ r = 0 ↔ r ∈ q := fun r ↦ by
    simp only [φ, RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective (R ⧸ q) κ),
      Ideal.Quotient.eq_zero_iff_mem]
  let A : Matrix (Fin M) (Fin M) κ := Matrix.of fun i j ↦ φ (pderiv j (G i))
  have hA_det : A.det ≠ 0 := by
    have hmap : A.det = φ u := by
      change (Matrix.of fun i j ↦ φ (pderiv j (G i))).det =
        φ (Matrix.of fun i j ↦ pderiv j (G i)).det
      rw [RingHom.map_det]
      rfl
    rw [hmap]
    exact mt (hφ_ker u).mp hu_notMem
  obtain ⟨col, hcol_det⟩ :=
    exists_submatrix_det_ne_zero_of_det_ne_zero (Nat.lt_succ_iff.mp s.isLt) A hA_det
  have hminor_notMem : AlgebraicGeometry.Parahoric.jacobianMinor gs col ∉ q := by
    have hmap : φ (AlgebraicGeometry.Parahoric.jacobianMinor gs col) =
        (Matrix.of fun (i j : Fin s.val) ↦ A ⟨j.val, by omega⟩ (col i)).det := by
      rw [AlgebraicGeometry.Parahoric.jacobianMinor_def, RingHom.map_det]
      rfl
    intro hmem
    exact hcol_det (hmap.symm.trans ((hφ_ker _).mpr hmem))
  let pres := Algebra.PreSubmersivePresentation.naive (R := ℝ) (v := gs) col col.injective
  have hjac_eq : pres.jacobian =
      Ideal.Quotient.mk I (AlgebraicGeometry.Parahoric.jacobianMinor gs col) := by
    rw [pres.jacobian_eq_jacobiMatrix_det]
    have hmat : pres.jacobiMatrix = Matrix.of fun i j ↦ pderiv (col i) (gs j) :=
      Matrix.ext fun i j ↦
        Algebra.PreSubmersivePresentation.jacobiMatrix_naive
          (R := ℝ) (v := gs) col col.injective _ _ i j
    rw [hmat, ← AlgebraicGeometry.Parahoric.jacobianMinor_def]
    change algebraMap pres.Ring S (AlgebraicGeometry.Parahoric.jacobianMinor gs col) =
      Ideal.Quotient.mk I (AlgebraicGeometry.Parahoric.jacobianMinor gs col)
    rw [pres.algebraMap_eq]
    have haeval : aeval pres.val = Ideal.Quotient.mkₐ ℝ I := by
      ext j
      simp only [aeval_X, Ideal.Quotient.mkₐ_eq_mk]
      rfl
    exact AlgHom.congr_fun haeval (AlgebraicGeometry.Parahoric.jacobianMinor gs col)
  have hjac_notMem : pres.jacobian ∉ P₀ := by
    rw [hjac_eq]
    exact hminor_notMem
  have hdim_pres : pres.dimension = M - s.val := by
    simp [Algebra.Presentation.dimension]
  have hstd : Algebra.IsStandardSmoothOfRelativeDimension (M - s.val) ℝ
      (Localization.Away pres.jacobian) := by
    rw [← hdim_pres]
    exact pres.isStandardSmoothOfRelativeDimension_localizationAway
      (Localization.Away pres.jacobian)
  have hdisj : Disjoint (Submonoid.powers pres.jacobian : Set S) (P₀ : Set S) := by
    rwa [Ideal.disjoint_powers_iff_notMem_of_isPrime]
  let P₁ : Ideal (Localization.Away pres.jacobian) :=
    P₀.map (algebraMap S (Localization.Away pres.jacobian))
  have hP₁_prime : P₁.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint _ _ P₀ hP₀_prime hdisj
  have _ : Nontrivial (Localization.Away pres.jacobian) := ⟨⟨0, 1, fun h01 ↦
    hP₁_prime.ne_top (Ideal.eq_top_of_isUnit_mem P₁ (h01 ▸ P₁.zero_mem) isUnit_one)⟩⟩
  have hht1 : P.height = P₀.height := (IsLocalization.height_under (Submonoid.powers uS) P).symm
  have hht2 : P₁.height = P₀.height :=
    IsLocalization.height_map_of_disjoint (Submonoid.powers pres.jacobian) P₀ hdisj
  have hht3 : (P₁.height : WithBot ℕ∞) ≤ ringKrullDim (Localization.Away pres.jacobian) :=
    Ideal.height_le_ringKrullDim_of_ne_top hP₁_prime.ne_top
  have hdim_smooth :
      ringKrullDim (Localization.Away pres.jacobian) = ((M - s.val : ℕ) : WithBot ℕ∞) :=
    TauCeti.ringKrullDim_eq_of_isStandardSmoothOfRelativeDimension ℝ (M - s.val)
  have hht_le : (P.height : WithBot ℕ∞) ≤ ((M - s.val : ℕ) : WithBot ℕ∞) := by
    rw [hht1, ← hht2]
    exact hht3.trans_eq hdim_smooth
  exact_mod_cast hht_le

end JacobianKrullDim

/-! ### 2. Lagrange System and Morse Critical-Point Bound -/

section LagrangeMorse

/-- Linear algebra helper: if a surjective matrix `J : Matrix (Fin j) (Fin n) ℝ` satisfies
`∀ v, J *ᵥ v = 0 → ∑ r, g r * v r = 0`, then `g` lies in the row space of `J`, i.e., there exists
`lam : Fin j → ℝ` with `g r = ∑ i, lam i * J i r` for all `r`. -/
private lemma exists_lagrange_multipliers {n j : ℕ} (J : Matrix (Fin j) (Fin n) ℝ)
    (hJ : Function.Surjective J.mulVec) (g : Fin n → ℝ)
    (hvanish : ∀ v : Fin n → ℝ, J.mulVec v = 0 → ∑ r : Fin n, g r * v r = 0) :
    ∃ lam : Fin j → ℝ, ∀ r : Fin n, g r = ∑ i : Fin j, lam i * J i r := by
  let ℓ : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ ∑ r : Fin n, g r * v r
      map_add' := fun u v ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by simp [Finset.mul_sum, mul_left_comm] }
  have hker : LinearMap.ker J.mulVecLin ≤ LinearMap.ker ℓ := fun v hv ↦ hvanish v hv
  -- Factor `ℓ` through `(Fin n → ℝ) ⧸ ker J.mulVecLin ≃ₗ[ℝ] (Fin j → ℝ)`.
  let qmap : (Fin n → ℝ) ⧸ LinearMap.ker J.mulVecLin →ₗ[ℝ] ℝ :=
    Submodule.liftQ (LinearMap.ker J.mulVecLin) ℓ hker
  let e : ((Fin n → ℝ) ⧸ LinearMap.ker J.mulVecLin) ≃ₗ[ℝ] (Fin j → ℝ) :=
    (J.mulVecLin.quotKerEquivRange).trans (LinearEquiv.ofTop _ (LinearMap.range_eq_top.mpr hJ))
  let ψ : (Fin j → ℝ) →ₗ[ℝ] ℝ := qmap.comp e.symm.toLinearMap
  refine ⟨fun i ↦ ψ (Pi.single i 1), fun r ↦ ?_⟩
  have hψ_comp : ∀ v : Fin n → ℝ, ψ (J.mulVec v) = ℓ v := fun v ↦ by
    have hev : e (Submodule.Quotient.mk v) = J.mulVec v := rfl
    change qmap (e.symm (J.mulVec v)) = ℓ v
    rw [← hev, e.symm_apply_apply]
    rfl
  have hbasis : ∀ r : Fin n,
      J.mulVec (Pi.single r 1) = ∑ i : Fin j, J i r • Pi.single i (1 : ℝ) := by
    intro r
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply]
  have h1 := hψ_comp (Pi.single r 1)
  rw [hbasis r, map_sum] at h1
  simp only [map_smul, smul_eq_mul, ℓ, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
  simpa [mul_comm] using h1.symm

/-- For a polynomial `p : MvPolynomial (Fin n) ℝ`, the second Fréchet derivative of `y ↦ eval y p`
at `x` evaluated on `(w, v)` equals `∑ r, w r * ∑ s, eval x (pderiv s (pderiv r p)) * v s`. -/
private lemma fderiv_fderiv_eval_apply {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (x w v : Fin n → ℝ) :
    fderiv ℝ (fderiv ℝ (fun y : Fin n → ℝ ↦ eval y p)) x w v =
      ∑ r : Fin n, w r * (∑ s : Fin n, eval x (pderiv s (pderiv r p)) * v s) := by
  let pr : Fin n → ((Fin n → ℝ) →L[ℝ] ℝ) := fun r ↦ ContinuousLinearMap.proj (R := ℝ) r
  have hfderiv_eq : fderiv ℝ (fun y : Fin n → ℝ ↦ eval y p) =
      fun y ↦ ∑ r : Fin n, eval y (pderiv r p) • pr r := by
    funext y
    exact (p.hasFDerivAt_eval y).fderiv
  rw [hfderiv_eq]
  have hterm : ∀ r : Fin n, HasFDerivAt
      (fun y : Fin n → ℝ ↦ eval y (pderiv r p) • pr r)
      ((fderiv ℝ (fun y ↦ eval y (pderiv r p)) x).smulRight (pr r)) x := fun r ↦ by
    have h := ((pderiv r p).hasFDerivAt_eval x).smul_const (pr r)
    rwa [← ((pderiv r p).hasFDerivAt_eval x).fderiv] at h
  have hsum : HasFDerivAt
      (fun y : Fin n → ℝ ↦ ∑ r : Fin n, eval y (pderiv r p) • pr r)
      (∑ r : Fin n, (fderiv ℝ (fun y ↦ eval y (pderiv r p)) x).smulRight (pr r)) x := by
    simpa [Finset.sum_apply] using HasFDerivAt.fun_sum (u := Finset.univ) fun r _ ↦ hterm r
  rw [hsum.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    FunLike.coe_smul, Pi.smul_apply, pr, ContinuousLinearMap.proj_apply, smul_eq_mul]
  have h1 : ∀ r : Fin n,
      (fderiv ℝ (fun y ↦ eval y (pderiv r p)) x) w * v r =
        ∑ s : Fin n, w s * (eval x (pderiv r (pderiv s p)) * v r) := fun r ↦ by
    rw [((pderiv r p).hasFDerivAt_eval x).fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [MvPolynomial.pderiv_comm]
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum]

/-- The polynomial representing `y ↦ ‖WithLp.toLp 2 y - WithLp.toLp 2 a‖²`. -/
private noncomputable def normSqSubPoly {n : ℕ} (a : Fin n → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ r : Fin n, (X r - C (a r)) ^ 2

private lemma eval_normSqSubPoly {n : ℕ} (a y : Fin n → ℝ) :
    eval y (normSqSubPoly a) = ‖WithLp.toLp 2 y - WithLp.toLp 2 a‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [normSqSubPoly, map_sum, Real.norm_eq_abs, sq_abs]

private lemma pderiv_normSqSubPoly {n : ℕ} (a : Fin n → ℝ) (r : Fin n) :
    pderiv r (normSqSubPoly a) = C (2 : ℝ) * (X r - C (a r)) := by
  simp only [normSqSubPoly, map_sum, pderiv_pow, map_sub, pderiv_X, pderiv_C, sub_zero,
    Nat.cast_ofNat]
  rw [Finset.sum_eq_single r]
  · simp [map_ofNat]
  · intro k _ hkr
    have hne : k ≠ r := hkr
    simp [Pi.single_eq_of_ne hne]
  · intro hr; exact (hr (Finset.mem_univ r)).elim

private lemma hasFDerivAt_norm_sq_sub_toLp {n : ℕ} (a x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ ↦ ‖WithLp.toLp 2 y - WithLp.toLp 2 a‖ ^ 2)
      (∑ r : Fin n, (2 * (x r - a r)) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) r)) x := by
  have hfun : (fun y : Fin n → ℝ ↦ ‖WithLp.toLp 2 y - WithLp.toLp 2 a‖ ^ 2) =
      fun y ↦ eval y (normSqSubPoly a) := _root_.funext fun y ↦ (eval_normSqSubPoly a y).symm
  rw [hfun]
  have hd := (normSqSubPoly a).hasFDerivAt_eval x
  convert hd using 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [pderiv_normSqSubPoly]
  simp

/-- Bounding the number of critical points of `x ↦ ‖x - a‖²` on a smooth affine complete
intersection `M = affineZeroLocus q` when every critical point is nondegenerate. -/
private lemma card_criticalPoints_norm_sq_le {n j d : ℕ} (hd : 1 ≤ d)
    {q : Fin j → MvPolynomial (Fin n) ℝ} (hdeg : ∀ i, (q i).totalDegree ≤ d)
    (hp : ∀ x ∈ TauCeti.affineZeroLocus q, Function.Surjective (TauCeti.jacobiMatrixAt q x).mulVec)
    (a : EuclideanSpace ℝ (Fin n))
    (hmorse :
      let _ := TauCeti.affineZeroLocusChartedSpace hp
      ∀ x ∈ TauCeti.criticalPoints 𝓘(ℝ, Fin (Fintype.card (Fin n) - Fintype.card (Fin j)) → ℝ)
          (fun y : TauCeti.affineZeroLocus q ↦ ‖WithLp.toLp 2 (y : Fin n → ℝ) - a‖ ^ 2),
        TauCeti.IsManifoldNondegenerateCriticalPoint
          𝓘(ℝ, Fin (Fintype.card (Fin n) - Fintype.card (Fin j)) → ℝ)
          (fun y : TauCeti.affineZeroLocus q ↦ ‖WithLp.toLp 2 (y : Fin n → ℝ) - a‖ ^ 2) x) :
    let _ := TauCeti.affineZeroLocusChartedSpace hp
    Finite (TauCeti.criticalPoints 𝓘(ℝ, Fin (Fintype.card (Fin n) - Fintype.card (Fin j)) → ℝ)
      (fun y : TauCeti.affineZeroLocus q ↦ ‖WithLp.toLp 2 (y : Fin n → ℝ) - a‖ ^ 2)) ∧
    Nat.card (TauCeti.criticalPoints 𝓘(ℝ, Fin (Fintype.card (Fin n) - Fintype.card (Fin j)) → ℝ)
      (fun y : TauCeti.affineZeroLocus q ↦ ‖WithLp.toLp 2 (y : Fin n → ℝ) - a‖ ^ 2)) ≤
      d ^ (n + j) := by
  classical
  let _ := TauCeti.affineZeroLocusChartedSpace hp
  let dimM := Fintype.card (Fin n) - Fintype.card (Fin j)
  let I := 𝓘(ℝ, Fin dimM → ℝ)
  let M := TauCeti.affineZeroLocus q
  have _ : IsManifold I 2 M := TauCeti.isManifold_affineZeroLocus hp 2
  let a' : Fin n → ℝ := fun r ↦ a r
  have ha_eq : WithLp.toLp 2 a' = a := rfl
  let f : M → ℝ := fun y ↦ ‖WithLp.toLp 2 (y : Fin n → ℝ) - a‖ ^ 2
  let N := n + j
  let embX : Fin n → Fin N := Fin.castAdd j
  let embL : Fin j → Fin N := Fin.natAdd n
  let G : Fin N → MvPolynomial (Fin N) ℝ :=
    Fin.append
      (fun r : Fin n ↦
        C (2 : ℝ) * (X (embX r) - C (a' r)) -
          ∑ i : Fin j, X (embL i) * rename embX (pderiv r (q i)))
      (fun i : Fin j ↦ rename embX (q i))
  have hG_left : ∀ r : Fin n, G (embX r) =
      C (2 : ℝ) * (X (embX r) - C (a' r)) -
        ∑ i : Fin j, X (embL i) * rename embX (pderiv r (q i)) := fun r ↦ Fin.append_left _ _ r
  have hG_right : ∀ i : Fin j, G (embL i) = rename embX (q i) := fun i ↦ Fin.append_right _ _ i
  have hG_deg : ∀ k : Fin N, (G k).totalDegree ≤ d := by
    intro k
    refine Fin.addCases (fun r ↦ ?_) (fun i ↦ ?_) k
    · rw [show Fin.castAdd j r = embX r from rfl, hG_left]
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, zero_add]
        refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
        · rw [totalDegree_X]; exact hd
        · rw [totalDegree_C]; exact Nat.zero_le d
      · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
        refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_X]
        have h1 : (rename embX (pderiv r (q i))).totalDegree ≤ (pderiv r (q i)).totalDegree :=
          totalDegree_rename_le embX _
        have h2 : (pderiv r (q i)).totalDegree ≤ (q i).totalDegree - 1 :=
          MvPolynomial.totalDegree_pderiv_le r (q i)
        have h3 := hdeg i
        omega
    · rw [show Fin.natAdd n i = embL i from rfl, hG_right]
      exact (totalDegree_rename_le embX (q i)).trans (hdeg i)
  let u : MvPolynomial (Fin N) ℝ := (Matrix.of fun k l ↦ pderiv l (G k)).det
  let R := MvPolynomial (Fin N) ℝ
  let L := Localization.Away u
  let IL : Ideal L := Ideal.span (Set.range fun k : Fin N ↦ algebraMap R L (G k))
  let A := L ⧸ IL
  have hdim_all := ringKrullDim_localizationAway_quotient_le_of_jacobianDet G
  have hbezout : Nat.card (minimalPrimes A) ≤ ∏ _ : Fin N, d :=
    AlgebraicGeometry.Parahoric.card_minimalPrimes_le_bezout (M := N) (t := N) le_rfl u G
      (fun _ ↦ d) hG_deg hdim_all
  rw [Finset.prod_const, Finset.card_fin] at hbezout
  have hdimA : ringKrullDim A ≤ (0 : WithBot ℕ∞) := by
    have hlast := hdim_all (Fin.last N)
    simp only [Fin.val_last, Nat.sub_self, Nat.cast_zero] at hlast
    exact hlast
  have hcrit_lift : ∀ x : TauCeti.criticalPoints I f,
      ∃ lam : Fin j → ℝ,
        (∀ k : Fin N, eval (Fin.append x.val.val lam) (G k) = 0) ∧
        eval (Fin.append x.val.val lam) u ≠ 0 := by
    rintro ⟨x, hx_crit⟩
    have hval_c2 : ContMDiff I 𝓘(ℝ, Fin n → ℝ) 2 (Subtype.val : M → Fin n → ℝ) :=
      TauCeti.contMDiff_coe_affineZeroLocus hp 2
    have hvanish : ∀ v : Fin n → ℝ, (TauCeti.jacobiMatrixAt q x.val).mulVec v = 0 →
        ∑ r : Fin n, (2 * (x.val r - a' r)) * v r = 0 := by
      intro v hv
      have hv_ker : v ∈ LinearMap.ker (TauCeti.jacobiMatrixAt q x.val).mulVecLin := hv
      obtain ⟨w, hw⟩ : v ∈ (mfderiv I 𝓘(ℝ, Fin n → ℝ) (Subtype.val : M → Fin n → ℝ) x).range :=
        (TauCeti.range_mfderiv_coe_affineZeroLocus hp x).symm ▸ hv_ker
      have hmf0 : mfderiv I 𝓘(ℝ, ℝ) f x = 0 :=
        TauCeti.mem_criticalPoints_iff_mfderiv_eq_zero.mp hx_crit
      have hcomp := mfderiv_comp (I := I) (I' := 𝓘(ℝ, Fin n → ℝ)) (I'' := 𝓘(ℝ, ℝ)) x
        ((hasFDerivAt_norm_sq_sub_toLp a' x.val).differentiableAt.mdifferentiableAt)
        ((hval_c2 x).mdifferentiableAt two_ne_zero)
      have h1 := congrArg (fun T ↦ NormedSpace.fromTangentSpace (f x) (T w)) hcomp
      change NormedSpace.fromTangentSpace (f x) ((mfderiv I 𝓘(ℝ, ℝ) f x) w) = _ at h1
      rw [hmf0, zero_apply, map_zero, ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv,
        (hasFDerivAt_norm_sq_sub_toLp a' x.val).fderiv] at h1
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at h1
      have h2 : NormedSpace.fromTangentSpace x.val
          ((mfderiv I 𝓘(ℝ, Fin n → ℝ) (Subtype.val : M → Fin n → ℝ) x) w) = v := hw
      rw [h2] at h1
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul] at h1
      exact h1.symm
    obtain ⟨lam, hlam⟩ := exists_lagrange_multipliers (TauCeti.jacobiMatrixAt q x.val)
      (hp x.val x.property) (fun r ↦ 2 * (x.val r - a' r)) hvanish
    let z : Fin N → ℝ := Fin.append x.val lam
    have hz_eval_rename : ∀ p : MvPolynomial (Fin n) ℝ, eval z (rename embX p) = eval x.val p :=
      fun p ↦ by
        rw [eval_rename]
        have hcomp_z : z ∘ embX = x.val := _root_.funext fun r ↦ Fin.append_left x.val lam r
        rw [hcomp_z]
    have hG_zero : ∀ k : Fin N, eval z (G k) = 0 := by
      intro k
      refine Fin.addCases (fun r ↦ ?_) (fun i ↦ ?_) k
      · rw [show Fin.castAdd j r = embX r from rfl, hG_left]
        simp only [map_sub, map_mul, eval_C, eval_X, map_sum, hz_eval_rename]
        have h1 : z (embX r) = x.val r := Fin.append_left x.val lam r
        have h2 : ∀ i, z (embL i) = lam i := fun i ↦ Fin.append_right x.val lam i
        simp only [h1, h2]
        have hlr := hlam r
        simp only [TauCeti.jacobiMatrixAt_apply] at hlr
        linarith
      · rw [show Fin.natAdd n i = embL i from rfl, hG_right, hz_eval_rename]
        exact (TauCeti.mem_affineZeroLocus.mp x.property) i
    have hu_ne : eval z u ≠ 0 := by
      let JG : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun k l ↦ eval z (pderiv l (G k))
      have hdet_eq : eval z u = JG.det := by
        change eval z (Matrix.of fun k l ↦ pderiv l (G k)).det = _
        rw [RingHom.map_det]
        rfl
      rw [hdet_eq]
      have hmul_inj : Function.Injective JG.mulVec := by
        have hlin : Function.Injective JG.mulVecLin := by
          rw [injective_iff_map_eq_zero]
          intro w hw
          let v : Fin n → ℝ := fun r ↦ w (embX r)
          let μ : Fin j → ℝ := fun i ↦ w (embL i)
          have hw_eq : w = Fin.append v μ := by
            funext k
            refine Fin.addCases (fun r ↦ ?_) (fun i ↦ ?_) k
            · simp [v, embX]
            · simp [μ, embL]
          have hpderiv_ren_X : ∀ (p : MvPolynomial (Fin n) ℝ) (s : Fin n),
              pderiv (embX s) (rename embX p) = rename embX (pderiv s p) := by
            intro p s
            induction p using MvPolynomial.induction_on with
            | C c => simp
            | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
            | mul_X p t h =>
              simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul, h]
              by_cases hts : t = s
              · subst hts; simp
              · have hne : embX t ≠ embX s := fun hEq ↦ hts (Fin.castAdd_injective n j hEq)
                simp [Pi.single_eq_of_ne hts, Pi.single_eq_of_ne hne]
          have hpderiv_ren_L : ∀ (p : MvPolynomial (Fin n) ℝ) (i : Fin j),
              pderiv (embL i) (rename embX p) = 0 := by
            intro p i
            induction p using MvPolynomial.induction_on with
            | C c => simp
            | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
            | mul_X p t h =>
              have hne : embX t ≠ embL i := by
                intro hEq
                have := congrArg Fin.val hEq
                simp [embX, embL] at this
                omega
              simp [map_mul, rename_X, Derivation.leibniz, h, pderiv_X, Pi.single_eq_of_ne hne]
          have hv_ker : (TauCeti.jacobiMatrixAt q x.val).mulVec v = 0 := by
            ext i
            have hrow := congrFun hw (embL i)
            simp only [JG, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
              Pi.zero_apply] at hrow ⊢
            rw [Fin.sum_univ_add, hG_right i] at hrow
            simp only [show ∀ s : Fin n, Fin.castAdd j s = embX s from fun _ ↦ rfl,
              show ∀ k : Fin j, Fin.natAdd n k = embL k from fun _ ↦ rfl,
              hpderiv_ren_X, hpderiv_ren_L, hz_eval_rename, map_zero, zero_mul,
              Finset.sum_const_zero, add_zero] at hrow
            simpa [TauCeti.jacobiMatrixAt_apply, v] using hrow
          have htop : ∀ r : Fin n,
              2 * v r -
                ∑ i : Fin j, lam i * (∑ s : Fin n, eval x.val (pderiv s (pderiv r (q i))) * v s) -
                ∑ i : Fin j, μ i * eval x.val (pderiv r (q i)) = 0 := by
            intro r
            have hrow := congrFun hw (embX r)
            simp only [JG, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
              Pi.zero_apply] at hrow
            rw [Fin.sum_univ_add, hG_left r] at hrow
            change ∑ s : Fin n, eval z (pderiv (embX s) (C (2 : ℝ) * (X (embX r) - C (a' r)) -
                ∑ i : Fin j, X (embL i) * rename embX (pderiv r (q i)))) * w (embX s) +
              ∑ i : Fin j, eval z (pderiv (embL i) (C (2 : ℝ) * (X (embX r) - C (a' r)) -
                ∑ k : Fin j, X (embL k) * rename embX (pderiv r (q k)))) * w (embL i) = 0 at hrow
            have hX_sum : ∑ s : Fin n,
                eval z (pderiv (embX s) (C (2 : ℝ) * (X (embX r) - C (a' r)) -
                  ∑ i : Fin j, X (embL i) * rename embX (pderiv r (q i)))) * w (embX s) =
                2 * v r -
                  ∑ i : Fin j, lam i *
                    (∑ s : Fin n, eval x.val (pderiv s (pderiv r (q i))) * v s) := by
              have hterm : ∀ s : Fin n,
                  eval z (pderiv (embX s) (C (2 : ℝ) * (X (embX r) - C (a' r)) -
                    ∑ i : Fin j, X (embL i) * rename embX (pderiv r (q i)))) * w (embX s) =
                  (if r = s then 2 * v s else 0) -
                    ∑ i : Fin j, lam i * (eval x.val (pderiv s (pderiv r (q i))) * v s) := by
                intro s
                have hne_XL : ∀ i : Fin j, embL i ≠ embX s := fun i hEq ↦ by
                  have := congrArg Fin.val hEq; simp [embX, embL] at this; omega
                have hpiL : ∀ i : Fin j, pderiv (embX s) (X (embL i) : R) = 0 := fun i ↦ by
                  rw [pderiv_X]; exact Pi.single_eq_of_ne (hne_XL i) 1
                have hpd : pderiv (embX s) (C (2 : ℝ) * (X (embX r) - C (a' r)) -
                    ∑ i : Fin j, X (embL i) * rename embX (pderiv r (q i))) =
                    C (2 : ℝ) * pderiv (embX s) (X (embX r)) -
                    ∑ i : Fin j, X (embL i) * rename embX (pderiv s (pderiv r (q i))) := by
                  simp only [map_sub, Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero,
                    sub_zero, add_zero, map_sum, hpiL, hpderiv_ren_X]
                rw [hpd, map_sub, map_mul, eval_C, map_sum, sub_mul, Finset.sum_mul]
                congr 1
                · by_cases hrs : r = s
                  · subst hrs; simp [pderiv_X, v]
                  · have hne : embX r ≠ embX s := fun hEq ↦ hrs (Fin.castAdd_injective n j hEq)
                    simp [hrs, pderiv_X, Pi.single_eq_of_ne hne]
                · refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [map_mul, eval_X, hz_eval_rename]
                  have hzi : z (embL i) = lam i := Fin.append_right x.val lam i
                  rw [hzi]; change lam i * eval x.val (pderiv s (pderiv r (q i))) * v s = _
                  ring
              simp_rw [hterm, Finset.sum_sub_distrib]
              rw [Finset.sum_ite_eq Finset.univ r (fun s ↦ 2 * v s)]
              simp only [Finset.mem_univ, ↓reduceIte]
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
            have hL_sum : ∑ i : Fin j,
                eval z (pderiv (embL i) (C (2 : ℝ) * (X (embX r) - C (a' r)) -
                  ∑ k : Fin j, X (embL k) * rename embX (pderiv r (q k)))) * w (embL i) =
                -(∑ i : Fin j, μ i * eval x.val (pderiv r (q i))) := by
              have hterm : ∀ i : Fin j,
                  eval z (pderiv (embL i) (C (2 : ℝ) * (X (embX r) - C (a' r)) -
                    ∑ k : Fin j, X (embL k) * rename embX (pderiv r (q k)))) * w (embL i) =
                  -(μ i * eval x.val (pderiv r (q i))) := by
                intro i
                have hne_LX : embX r ≠ embL i := fun hEq ↦ by
                  have := congrArg Fin.val hEq; simp [embX, embL] at this; omega
                have hpiX : pderiv (embL i) (X (embX r) : R) = 0 := by
                  rw [pderiv_X]; exact Pi.single_eq_of_ne hne_LX 1
                have hpd : pderiv (embL i) (C (2 : ℝ) * (X (embX r) - C (a' r)) -
                    ∑ k : Fin j, X (embL k) * rename embX (pderiv r (q k))) =
                    -(rename embX (pderiv r (q i))) := by
                  simp only [map_sub, Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero,
                    sub_zero, add_zero, hpiX, zero_sub, map_sum, hpderiv_ren_L, zero_add]
                  congr 1
                  rw [Finset.sum_eq_single i]
                  · simp [pderiv_X]
                  · intro k _ hki
                    have hne : embL k ≠ embL i := fun hEq ↦
                      hki (Fin.ext (by
                        have := congrArg Fin.val hEq
                        simp only [embL, Fin.val_natAdd] at this
                        omega))
                    simp [pderiv_X, Pi.single_eq_of_ne hne]
                  · intro hi; exact (hi (Finset.mem_univ i)).elim
                rw [hpd, map_neg, hz_eval_rename, neg_mul]
                change -(eval x.val (pderiv r (q i)) * μ i) = _
                ring
              simp_rw [hterm, Finset.sum_neg_distrib]
            rw [hX_sum, hL_sum] at hrow
            linarith
          -- Define the Lagrangian as a single polynomial `LagPoly`!
          let LagPoly : MvPolynomial (Fin n) ℝ :=
            normSqSubPoly a' - ∑ i : Fin j, C (lam i) * q i
          let Lag : (Fin n → ℝ) → ℝ := fun y ↦ eval y LagPoly
          have hLag_eq : ∀ y : Fin n → ℝ,
              Lag y = ‖WithLp.toLp 2 y - WithLp.toLp 2 a'‖ ^ 2 -
                ∑ i : Fin j, lam i * eval y (q i) :=
            fun y ↦ by simp [Lag, LagPoly, map_sub, map_sum, eval_normSqSubPoly]
          have hpderiv_Lag : ∀ r : Fin n,
              pderiv r LagPoly = C (2 : ℝ) * (X r - C (a' r)) -
                ∑ i : Fin j, C (lam i) * pderiv r (q i) := fun r ↦ by
            simp only [LagPoly, map_sub, pderiv_normSqSubPoly, map_sum, Derivation.leibniz,
              pderiv_C, smul_eq_mul, mul_zero, add_zero]
          have hLag_fderiv_zero : fderiv ℝ Lag x.val = 0 := by
            rw [(LagPoly.hasFDerivAt_eval x.val).fderiv]
            ext y
            simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
              ContinuousLinearMap.proj_apply, smul_eq_mul, zero_apply]
            refine Finset.sum_eq_zero fun r _ ↦ ?_
            rw [hpderiv_Lag r]
            simp only [map_sub, map_mul, eval_C, eval_X, map_sum]
            have hlr := hlam r
            simp only [TauCeti.jacobiMatrixAt_apply] at hlr
            have h0 : 2 * (x.val r - a' r) - ∑ i : Fin j, lam i * eval x.val (pderiv r (q i)) =
                0 := by
              linarith
            rw [h0, zero_mul]
          have hLag_c2 : ContDiff ℝ 2 Lag :=
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit ↦ ℝ) ()).contDiff.comp
              ((TauCeti.analyticOnNhd_eval_family (fun _ : Unit ↦ LagPoly)).contDiff
                (n := (2 : ℕ))))
          have hLag_hess : ∀ u₁ u₂ : Fin n → ℝ,
              fderiv ℝ (fderiv ℝ Lag) x.val u₁ u₂ =
                ∑ r : Fin n, u₁ r * (2 * u₂ r -
                  ∑ i : Fin j, lam i *
                    (∑ s : Fin n, eval x.val (pderiv s (pderiv r (q i))) * u₂ s)) := by
            intro u₁ u₂
            rw [fderiv_fderiv_eval_apply LagPoly x.val u₁ u₂]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            congr 1
            have hpd2 : ∀ s : Fin n,
                eval x.val (pderiv s (pderiv r LagPoly)) =
                  (if r = s then (2 : ℝ) else 0) -
                    ∑ i : Fin j, lam i * eval x.val (pderiv s (pderiv r (q i))) := fun s ↦ by
              rw [hpderiv_Lag r]
              simp only [map_sub, Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul, mul_zero,
                sub_zero, add_zero, map_sum, eval_C, map_mul]
              congr 1
              by_cases hrs : r = s
              · subst hrs; simp
              · simp [hrs]
            simp_rw [hpd2, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
            rw [Finset.sum_ite_eq Finset.univ r (fun s ↦ 2 * u₂ s)]
            simp only [Finset.mem_univ, ↓reduceIte]
            congr 1
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ ↦ by ring
          obtain ⟨u_tan, hu_tan⟩ : v ∈ (mfderiv I 𝓘(ℝ, Fin n → ℝ)
              (Subtype.val : M → Fin n → ℝ) x).range :=
            (TauCeti.range_mfderiv_coe_affineZeroLocus hp x).symm ▸ hv_ker
          have hhess_zero : ∀ t : TangentSpace I x, TauCeti.criticalHessian I f x t u_tan = 0 := by
            intro t
            let ψ := extChartAt I x
            have hcomp_eq : f ∘ ψ.symm = Lag ∘ (Subtype.val ∘ ψ.symm) := by
              funext y
              simp only [Function.comp_apply, f, hLag_eq, ha_eq]
              have hzero_q : ∀ i : Fin j, eval (ψ.symm y).val (q i) = 0 :=
                TauCeti.mem_affineZeroLocus.mp (ψ.symm y).property
              simp [hzero_q]
            have hψ_c2 : ContDiffAt ℝ 2 ((Subtype.val : M → Fin n → ℝ) ∘ ψ.symm) (ψ x) := by
              have h2 := (contMDiffAt_iff.mp (hval_c2 x)).2
              rw [modelWithCornersSelf_coe, Set.range_id] at h2
              exact h2.contDiffAt Filter.univ_mem
            have hψ_x : ((Subtype.val : M → Fin n → ℝ) ∘ ψ.symm) (ψ x) = x.val := by
              simp [ψ]
            let dt : Fin n → ℝ :=
              (mfderiv I 𝓘(ℝ, Fin n → ℝ) (Subtype.val : M → Fin n → ℝ) x) t
            have hval_df : ∀ s : Fin dimM → ℝ,
                fderiv ℝ ((Subtype.val : M → Fin n → ℝ) ∘ ψ.symm) (ψ x) s =
                  ((mfderiv I 𝓘(ℝ, Fin n → ℝ) (Subtype.val : M → Fin n → ℝ) x) s : Fin n → ℝ) :=
              fun s ↦ by
                have hmf := TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm
                  (f := (Subtype.val : M → Fin n → ℝ)) (I := I) (x := x)
                have h1 := congrArg (fun T ↦ T s) hmf
                exact h1.symm
            have hch : fderiv ℝ (fderiv ℝ (f ∘ ψ.symm)) (ψ x) t u_tan =
                fderiv ℝ (fderiv ℝ Lag) x.val
                  (fderiv ℝ ((Subtype.val : M → Fin n → ℝ) ∘ ψ.symm) (ψ x) t)
                  (fderiv ℝ ((Subtype.val : M → Fin n → ℝ) ∘ ψ.symm) (ψ x) u_tan) := by
              rw [hcomp_eq]
              have h2 := TauCeti.fderiv_fderiv_comp_apply_of_fderiv_eq_zero
                (hψ_x.symm ▸ hLag_c2.contDiffAt) hψ_c2 (hψ_x.symm ▸ hLag_fderiv_zero) t u_tan
              rwa [hψ_x] at h2
            rw [TauCeti.criticalHessian_def]
            change fderiv ℝ (fderiv ℝ (f ∘ ψ.symm)) (ψ x) t u_tan = 0
            rw [hch, hval_df t, hval_df u_tan]
            have hu_eq : ((mfderiv I 𝓘(ℝ, Fin n → ℝ) (Subtype.val : M → Fin n → ℝ) x) u_tan :
                Fin n → ℝ) = v := hu_tan
            change fderiv ℝ (fderiv ℝ Lag) x.val dt
              ((mfderiv I 𝓘(ℝ, Fin n → ℝ) (Subtype.val : M → Fin n → ℝ) x) u_tan : Fin n → ℝ) = 0
            rw [hu_eq, hLag_hess dt v]
            have hdt_ker : (TauCeti.jacobiMatrixAt q x.val).mulVec dt = 0 := by
              have hmem : dt ∈ (mfderiv I 𝓘(ℝ, Fin n → ℝ) (Subtype.val : M → Fin n → ℝ) x).range :=
                ⟨t, rfl⟩
              rw [TauCeti.range_mfderiv_coe_affineZeroLocus hp x] at hmem
              exact hmem
            have hpair_zero :
                ∑ r : Fin n, dt r * (∑ i : Fin j, μ i * eval x.val (pderiv r (q i))) = 0 := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_eq_zero fun i _ ↦ ?_
              have hi := congrFun hdt_ker i
              simp only [Matrix.mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply,
                Pi.zero_apply] at hi
              have hfactor : ∑ r : Fin n, dt r * (μ i * eval x.val (pderiv r (q i))) =
                  μ i * ∑ r : Fin n, eval x.val (pderiv r (q i)) * dt r := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun r _ ↦ by ring
              rw [hfactor, hi, mul_zero]
            have hsub_eq : ∀ r : Fin n,
                2 * v r -
                  ∑ i : Fin j, lam i *
                    (∑ s : Fin n, eval x.val (pderiv s (pderiv r (q i))) * v s) =
                ∑ i : Fin j, μ i * eval x.val (pderiv r (q i)) := fun r ↦ by linarith [htop r]
            simp_rw [hsub_eq]
            exact hpair_zero
          have hf_c2 : ContMDiff I 𝓘(ℝ, ℝ) 2 f := by
            have hnorm_c2 : ContDiff ℝ 2
                (fun y : Fin n → ℝ ↦ ‖WithLp.toLp 2 y - WithLp.toLp 2 a'‖ ^ 2) := by
              have hfun : (fun y : Fin n → ℝ ↦ ‖WithLp.toLp 2 y - WithLp.toLp 2 a'‖ ^ 2) =
                  fun y ↦ eval y (normSqSubPoly a') :=
                _root_.funext fun y ↦ (eval_normSqSubPoly a' y).symm
              rw [hfun]
              exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit ↦ ℝ) ()).contDiff.comp
                ((TauCeti.analyticOnNhd_eval_family (fun _ : Unit ↦ normSqSubPoly a')).contDiff
                  (n := (2 : ℕ)))
            exact hnorm_c2.contMDiff.comp hval_c2
          have hu_tan_zero : u_tan = 0 := by
            have hinv := (hmorse x hx_crit).isInvertible_criticalHessian
            have hlin_zero : TauCeti.criticalHessian I f x u_tan = 0 := by
              ext t
              rw [TauCeti.criticalHessian_apply_swap (hf_c2 x) u_tan t]
              exact hhess_zero t
            exact hinv.injective (by rw [hlin_zero, map_zero])
          have hv_zero : v = 0 := by
            rw [← hu_tan, hu_tan_zero, map_zero]
            rfl
          have hμ_zero : μ = 0 := by
            funext i
            obtain ⟨y, hy⟩ := hp x.val x.property (Pi.single i 1)
            have hsum0 : ∑ r : Fin n, (∑ k : Fin j, μ k * eval x.val (pderiv r (q k))) * y r =
                0 := by
              refine Finset.sum_eq_zero fun r _ ↦ ?_
              have hr := htop r
              simp only [hv_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero,
                zero_sub, neg_eq_zero] at hr
              rw [hr, zero_mul]
            have hswap : ∑ r : Fin n, (∑ k : Fin j, μ k * eval x.val (pderiv r (q k))) * y r =
                ∑ k : Fin j, μ k * ((TauCeti.jacobiMatrixAt q x.val).mulVec y k) := by
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              simp only [Matrix.mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ ↦ by ring
            rw [hswap, hy] at hsum0
            simpa [Pi.single_apply] using hsum0
          rw [hw_eq, hv_zero, hμ_zero]
          funext k
          refine Fin.addCases (fun r ↦ by simp) (fun i ↦ by simp) k
        exact hlin
      exact (Matrix.isUnit_iff_isUnit_det JG |>.mp
        (Matrix.mulVec_injective_iff_isUnit.mp hmul_inj)).ne_zero
    exact ⟨lam, hG_zero, hu_ne⟩
  choose lam hG_zero hu_ne using hcrit_lift
  let evL : TauCeti.criticalPoints I f → (L →+* ℝ) := fun x ↦
    IsLocalization.Away.lift u (g := eval (Fin.append x.val.val (lam x)))
      (isUnit_iff_ne_zero.mpr (hu_ne x))
  let evA : TauCeti.criticalPoints I f → (A →+* ℝ) := fun x ↦
    Ideal.Quotient.lift IL (evL x) fun y hy ↦ by
      have hker : IL ≤ RingHom.ker (evL x) := by
        rw [Ideal.span_le]
        rintro _ ⟨k, rfl⟩
        change evL x (algebraMap R L (G k)) = 0
        rw [IsLocalization.Away.lift_eq]
        exact hG_zero x k
      exact hker hy
  let φ : TauCeti.criticalPoints I f → minimalPrimes A := fun x ↦
    ⟨RingHom.ker (evA x), by
      have hsurj : Function.Surjective (evA x) := fun r ↦
        ⟨Ideal.Quotient.mk IL (algebraMap R L (C r)), by
          change evL x (algebraMap R L (C r)) = r
          rw [IsLocalization.Away.lift_eq, eval_C]⟩
      have hmax : (RingHom.ker (evA x)).IsMaximal :=
        RingHom.ker_isMaximal_of_surjective (evA x) hsurj
      refine ⟨⟨hmax.isPrime, bot_le⟩, fun Q hQ hle ↦ ?_⟩
      -- Since `ringKrullDim A ≤ 0`, `ker (evA x)` has height `0`, so no prime lies strictly below.
      have hht0 : (RingHom.ker (evA x)).height = 0 := by
        have hle0 : ((RingHom.ker (evA x)).height : WithBot ℕ∞) ≤ 0 :=
          (Ideal.height_le_ringKrullDim_of_ne_top hmax.ne_top).trans hdimA
        have hle0' : (RingHom.ker (evA x)).height ≤ 0 := by exact_mod_cast hle0
        exact le_antisymm hle0' bot_le
      by_contra hnotle
      have hlt : Q < RingHom.ker (evA x) := lt_of_le_of_ne hle fun hEq ↦ hnotle hEq.ge
      have _ : Q.IsPrime := hQ.1
      have _ : (RingHom.ker (evA x)).IsPrime := hmax.isPrime
      have h1 : Q.height < (RingHom.ker (evA x)).height :=
        Ideal.height_strict_mono_of_isPrime hlt
      rw [hht0] at h1
      exact not_lt_bot h1⟩
  have hφ_inj : Function.Injective φ := by
    intro x₁ x₂ hEq
    have hker_eq : RingHom.ker (evA x₁) = RingHom.ker (evA x₂) := congrArg Subtype.val hEq
    apply Subtype.ext
    apply Subtype.ext
    funext r
    let p : R := X (embX r) - C (x₁.val.val r)
    have hmem1 : Ideal.Quotient.mk IL (algebraMap R L p) ∈ RingHom.ker (evA x₁) := by
      change evL x₁ (algebraMap R L p) = 0
      rw [IsLocalization.Away.lift_eq]
      simp [p, embX]
    have hmem2 : Ideal.Quotient.mk IL (algebraMap R L p) ∈ RingHom.ker (evA x₂) :=
      hker_eq ▸ hmem1
    change evL x₂ (algebraMap R L p) = 0 at hmem2
    rw [IsLocalization.Away.lift_eq] at hmem2
    simp only [p, map_sub, eval_X, eval_C, sub_eq_zero] at hmem2
    have hleft : Fin.append x₂.val.val (lam x₂) (embX r) = x₂.val.val r := Fin.append_left _ _ r
    rw [hleft] at hmem2
    exact hmem2.symm
  have hfin_min : Finite (minimalPrimes A) := by
    have _ : IsNoetherianRing L := IsLocalization.isNoetherianRing (.powers u) L inferInstance
    have _ : IsNoetherianRing A := Ideal.Quotient.isNoetherianRing IL
    exact minimalPrimes.finite_of_isNoetherianRing A
  exact ⟨Finite.of_injective φ hφ_inj, (Nat.card_le_card_of_injective φ hφ_inj).trans hbezout⟩

end LagrangeMorse

/-! ### 3. Main Component Bound for Smooth Real Complete Intersections -/

section CompleteIntersectionComponents

/-- **Connected-component bound for smooth real complete intersections**: if
`q : Fin j → MvPolynomial (Fin n) ℝ` has every `q i` of total degree at most `d` with `1 ≤ d`,
and the Jacobian matrix of `q` is surjective at every common zero of `q`, then the real zero
locus `TauCeti.affineZeroLocus q` has at most `d ^ (n + j)` connected components. -/
theorem card_connectedComponents_affineZeroLocus_le {n j d : ℕ} (hd : 1 ≤ d)
    {q : Fin j → MvPolynomial (Fin n) ℝ} (hdeg : ∀ i, (q i).totalDegree ≤ d)
    (hp : ∀ x ∈ TauCeti.affineZeroLocus q,
      Function.Surjective (TauCeti.jacobiMatrixAt q x).mulVec) :
    Nat.card (ConnectedComponents (TauCeti.affineZeroLocus q)) ≤ d ^ (n + j) := by
  classical
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · have hpre : PreconnectedSpace (TauCeti.affineZeroLocus q) := by
      refine ⟨?_⟩
      have heq : TauCeti.affineZeroLocus q = Set.univ := by
        ext x; simp [TauCeti.mem_affineZeroLocus]
      have e : TauCeti.affineZeroLocus q ≃ₜ (Fin n → ℝ) :=
        (Homeomorph.setCongr heq).trans (Homeomorph.Set.univ (Fin n → ℝ))
      have : IsPreconnected (e.symm '' (Set.univ : Set (Fin n → ℝ))) :=
        isPreconnected_univ.image e.symm e.symm.continuous.continuousOn
      simpa [Set.image_univ, e.symm.surjective.range_eq] using this
    have _ : Subsingleton (ConnectedComponents (TauCeti.affineZeroLocus q)) :=
      ConnectedComponents.subsingleton
    have hle1 : Nat.card (ConnectedComponents (TauCeti.affineZeroLocus q)) ≤ 1 := by
      have : Fintype (ConnectedComponents (TauCeti.affineZeroLocus q)) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance
    exact hle1.trans (Nat.one_le_pow _ _ hd)
  let _ := TauCeti.affineZeroLocusChartedSpace hp
  let dimM := Fintype.card (Fin n) - Fintype.card (Fin j)
  let I := 𝓘(ℝ, Fin dimM → ℝ)
  let M := TauCeti.affineZeroLocus q
  have _ : IsManifold I 2 M := TauCeti.isManifold_affineZeroLocus hp 2
  have _ : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (Fin dimM → ℝ) M
  let ι : M → EuclideanSpace ℝ (Fin n) := fun y ↦ WithLp.toLp 2 (y : Fin n → ℝ)
  have hι_c2 : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 2 ι := by
    have heq : ι = (EuclideanSpace.equiv (Fin n) ℝ).symm ∘ Subtype.val := by
      funext y; rfl
    rw [heq]
    exact (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.contMDiff.comp
      (TauCeti.contMDiff_coe_affineZeroLocus hp 2)
  have hι_inj : ∀ x : M, Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι x) := by
    intro x v₁ v₂ hv
    have heq : ι = (EuclideanSpace.equiv (Fin n) ℝ).symm ∘ Subtype.val := by funext y; rfl
    rw [heq] at hv
    let e := (EuclideanSpace.equiv (Fin n) ℝ).symm
    have hcomp := mfderiv_comp (I := I) (I' := 𝓘(ℝ, Fin n → ℝ))
      (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) x e.differentiableAt.mdifferentiableAt
      ((TauCeti.contMDiff_coe_affineZeroLocus hp 2 x).mdifferentiableAt two_ne_zero)
    rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv,
      e.fderiv] at hv
    have hv' := congrArg (NormedSpace.fromTangentSpace (e x.val)) hv
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] at hv'
    exact TauCeti.injective_mfderiv_coe_affineZeroLocus hp x (e.injective hv')
  have hae := TauCeti.ae_forall_isManifoldNondegenerateCriticalPoint_norm_sq_sub_comp volume
    hι_c2 hι_inj
  have hne : ({a : EuclideanSpace ℝ (Fin n) |
      ∀ x ∈ TauCeti.criticalPoints I (fun y : M ↦ ‖ι y - a‖ ^ 2),
        TauCeti.IsManifoldNondegenerateCriticalPoint I
          (fun y : M ↦ ‖ι y - a‖ ^ 2) x}).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hcompl : ({a : EuclideanSpace ℝ (Fin n) |
        ∀ x ∈ TauCeti.criticalPoints I (fun y : M ↦ ‖ι y - a‖ ^ 2),
          TauCeti.IsManifoldNondegenerateCriticalPoint I (fun y : M ↦ ‖ι y - a‖ ^ 2) x})ᶜ =
        Set.univ := by rw [h, Set.compl_empty]
    have hvol0 : volume (Set.univ : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
      rw [← hcompl]; exact ae_iff.mp hae
    exact (NeZero.ne (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (Measure.measure_univ_eq_zero.mp hvol0)
  obtain ⟨a, ha_morse⟩ := hne
  let f : M → ℝ := fun y ↦ ‖ι y - a‖ ^ 2
  have hf_proper : IsProperMap f := TauCeti.isProperMap_norm_sq_sub_toLp_affineZeroLocus q a
  have hf_cont : Continuous f := hf_proper.continuous
  have hex_crit : ∀ C : ConnectedComponents M,
      ∃ x : M, ConnectedComponents.mk x = C ∧ x ∈ TauCeti.criticalPoints I f := by
    intro C
    obtain ⟨x₀, rfl⟩ := ConnectedComponents.surjective_coe C
    let K : Set M := connectedComponent x₀ ∩ f ⁻¹' Set.Icc 0 (f x₀)
    have hK_ne : K.Nonempty := ⟨x₀, mem_connectedComponent, sq_nonneg _, le_rfl⟩
    have hK_compact : IsCompact K := by
      have hsub : IsCompact (f ⁻¹' Set.Icc 0 (f x₀)) := hf_proper.isCompact_preimage isCompact_Icc
      exact hsub.inter_left isClosed_connectedComponent
    obtain ⟨x_min, hx_min_K, hx_min⟩ := hK_compact.exists_isMinOn hK_ne hf_cont.continuousOn
    have hmin_cc : IsMinOn f (connectedComponent x₀) x_min := fun y hy ↦ by
      by_cases hle : f y ≤ f x₀
      · exact hx_min ⟨hy, sq_nonneg _, hle⟩
      · exact hx_min_K.2.2.trans (le_of_not_ge hle)
    have hloc : IsLocalMin f x_min :=
      hmin_cc.isLocalMin (isOpen_connectedComponent.mem_nhds hx_min_K.1)
    exact ⟨x_min, ConnectedComponents.coe_eq_coe'.mpr hx_min_K.1,
      hloc.mem_criticalPoints BoundarylessManifold.isInteriorPoint⟩
  choose crit hcrit_cc hcrit_mem using hex_crit
  let ψ : ConnectedComponents M → TauCeti.criticalPoints I f := fun C ↦ ⟨crit C, hcrit_mem C⟩
  have hψ_inj : Function.Injective ψ := fun C₁ C₂ hEq ↦ by
    have hval : crit C₁ = crit C₂ := congrArg Subtype.val hEq
    rw [← hcrit_cc C₁, ← hcrit_cc C₂, hval]
  obtain ⟨hfin_crit, hbound⟩ := card_criticalPoints_norm_sq_le hd hdeg hp a ha_morse
  exact (Nat.card_le_card_of_injective ψ hψ_inj).trans hbound

end CompleteIntersectionComponents

end MvPolynomial
