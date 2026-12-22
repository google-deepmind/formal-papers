module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Geometry.Manifold.IntegralCurve.Maximal
public import TauCeti.Geometry.Manifold.RegularValue.Level.Basic
public import TauCeti.Geometry.Manifold.RegularValue.Level.CylindricalGraph
public import TauCeti.Geometry.Manifold.RegularValue.Level.Graph
public import TauCeti.Geometry.Manifold.RegularValue.Level.Open
public import TauCeti.Geometry.Manifold.Sard.Basic

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Cofactor Tangent Field and Regular Level Curve Trajectories

This module constructs the normalized cofactor tangent vector field `Manifold.cofactorTangentField`
for a smooth map `f : (Fin n → ℝ) × ℝ → (Fin n → ℝ)` and proves existence, uniqueness, unit-speed
smoothness, and boundary-accumulation properties for maximal forward integral curves through a
regular initial point `(y₀, 1)`:

1. **Cofactor tangent field (`Manifold.cofactorTangentField`)**: the Euclidean-normalized signed
   cofactor vector of the `n × (n + 1)` Jacobian matrix `Df(p)`, lying in `ker Df(p)` with
   Euclidean norm `1` at every regular point and strictly negative parameter velocity at `(y₀, 1)`
   when `D_y f(y₀, 1)` is bijective.
2. **Maximal forward trajectory (`Manifold.exists_smoothCurve_through_regularPoint`)**: on an open
   set `U` where `0` is a regular value of `f` and `(y₀, 1)` is the unique zero at parameter `1`,
   the maximal forward integral curve `γ : [0, sMax) → U ∩ f ⁻¹' {0}` is smooth, unit-speed,
   injective, starts with `(deriv γ 0).2 < 0`, and has no cluster point in `U` as `s → sMax⁻`
   whenever `sMax < ⊤`.
3. **Finite arc-length on bounded domains
   (`Manifold.exists_finite_smoothCurve_through_regularPoint`)**: if `U` is bounded and `f` extends
   smoothly across `closure U` as a submersion on `f ⁻¹' {0}`, then `sMax < ∞` and `γ` accumulates
   at `frontier U` as `s → sMax⁻`.

## Main declarations

- `Manifold.cofactorTangentField`, `Manifold.fderiv_cofactorTangentField`,
  `Manifold.euclideanNorm_cofactorTangentField`, `Manifold.norm_cofactorTangentField_le_one`,
  `Manifold.cofactorTangentField_snd_neg`, `Manifold.contDiffOn_cofactorTangentField`.
- `Manifold.exists_smoothCurve_through_regularPoint`.
- `Manifold.exists_finite_smoothCurve_through_regularPoint`.
-/

public section

open Filter Function Module Set Topology
open scoped ContDiff Manifold Topology

namespace Manifold

section CofactorField

private noncomputable def jacobianMatrix {n : ℕ}
    (f : (Fin n → ℝ) × ℝ → (Fin n → ℝ)) (p : (Fin n → ℝ) × ℝ) :
    Matrix (Fin n) (Fin (n + 1)) ℝ :=
  Matrix.of fun i k ↦
    Fin.lastCases (fderiv ℝ f p (0, 1) i) (fun j ↦ fderiv ℝ f p (Pi.single j 1, 0) i) k

private def vecOfSplit {n : ℕ} (v : (Fin n → ℝ) × ℝ) : Fin (n + 1) → ℝ :=
  Fin.lastCases v.2 v.1

private def splitOfVec {n : ℕ} (w : Fin (n + 1) → ℝ) : (Fin n → ℝ) × ℝ :=
  (fun j ↦ w (Fin.castSucc j), w (Fin.last n))

private lemma vecOfSplit_splitOfVec {n : ℕ} (w : Fin (n + 1) → ℝ) :
    vecOfSplit (splitOfVec w) = w := by
  ext k
  refine Fin.lastCases ?_ ?_ k
  · simp [vecOfSplit, splitOfVec]
  · intro j
    simp [vecOfSplit, splitOfVec]

private lemma splitOfVec_vecOfSplit {n : ℕ} (v : (Fin n → ℝ) × ℝ) :
    splitOfVec (vecOfSplit v) = v := by
  ext j <;> simp [splitOfVec, vecOfSplit]

private lemma jacobianMatrix_mulVec_vecOfSplit {n : ℕ}
    (f : (Fin n → ℝ) × ℝ → (Fin n → ℝ)) (p v : (Fin n → ℝ) × ℝ) :
    (jacobianMatrix f p).mulVec (vecOfSplit v) = fderiv ℝ f p v := by
  have hv : v = (∑ j : Fin n, v.1 j • (Pi.single j 1, (0 : ℝ))) + v.2 • ((0 : Fin n → ℝ), 1) := by
    ext j
    · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [Prod.snd_sum]
  ext i
  calc
    (jacobianMatrix f p).mulVec (vecOfSplit v) i
      = ∑ k : Fin (n + 1), jacobianMatrix f p i k * vecOfSplit v k := rfl
    _ = (∑ j : Fin n, jacobianMatrix f p i (Fin.castSucc j) * vecOfSplit v (Fin.castSucc j)) +
          jacobianMatrix f p i (Fin.last n) * vecOfSplit v (Fin.last n) :=
        Fin.sum_univ_castSucc _
    _ = (∑ j : Fin n, v.1 j * fderiv ℝ f p (Pi.single j 1, 0) i) +
          v.2 * fderiv ℝ f p (0, 1) i := by
        simp [jacobianMatrix, vecOfSplit, mul_comm]
    _ = fderiv ℝ f p
          ((∑ j : Fin n, v.1 j • (Pi.single j 1, (0 : ℝ))) + v.2 • ((0 : Fin n → ℝ), 1)) i := by
        simp only [map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
    _ = fderiv ℝ f p v i := by rw [← hv]

private def cofactorVec {n : ℕ} (A : Matrix (Fin n) (Fin (n + 1)) ℝ) : Fin (n + 1) → ℝ :=
  fun k ↦ (-1 : ℝ) ^ (k : ℕ) * (A.submatrix id k.succAbove).det

private lemma mulVec_cofactorVec {n : ℕ} (A : Matrix (Fin n) (Fin (n + 1)) ℝ) :
    A.mulVec (cofactorVec A) = 0 := by
  ext i
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun r k ↦ Fin.cases (A i k) (fun r' ↦ A r' k) r
  have hrow : B 0 = B (Fin.succ i) := by
    ext k
    simp [B]
  have hdet0 : B.det = 0 := Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i).symm hrow
  have hexp := Matrix.det_succ_row_zero B
  rw [hdet0] at hexp
  rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
  calc
    (∑ k : Fin (n + 1), A i k * cofactorVec A k)
      = ∑ k : Fin (n + 1), (-1 : ℝ) ^ (k : ℕ) * B 0 k * (B.submatrix Fin.succ k.succAbove).det := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hsub : B.submatrix Fin.succ k.succAbove = A.submatrix id k.succAbove := by
            ext r c
            simp [B]
          simp only [B, Matrix.of_apply, Fin.cases_zero, hsub, cofactorVec]
          ring
    _ = 0 := hexp.symm

private lemma det_ne_zero_of_linearIndependent_cols {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hli : LinearIndependent ℝ (fun j : Fin n ↦ fun i : Fin n ↦ M i j)) :
    M.det ≠ 0 := by
  have hinj : Function.Injective (Matrix.mulVecLin M) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro w hw
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw
    have hsum : ∑ j : Fin n, w j • (fun i : Fin n ↦ M i j) = 0 := by
      ext i
      simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using congrFun hw i
    ext j
    exact Fintype.linearIndependent_iff.1 hli w hsum j
  have hbij : Function.Bijective (Matrix.mulVecLin M) :=
    ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := LinearEquiv.ofBijective (Matrix.mulVecLin M) hbij
  have hunit : IsUnit M := by
    rw [← Matrix.isUnit_mulVecLin_iff]
    exact ⟨⟨e.toLinearMap, e.symm.toLinearMap,
      LinearMap.ext e.right_inv, LinearMap.ext e.left_inv⟩, rfl⟩
  exact ((Matrix.isUnit_iff_isUnit_det M).1 hunit).ne_zero

private lemma cofactorVec_ne_zero_of_surjective_mulVec {n : ℕ}
    {A : Matrix (Fin n) (Fin (n + 1)) ℝ} (hsurj : Function.Surjective A.mulVec) :
    cofactorVec A ≠ 0 := by
  intro hzero
  have hdet_zero : ∀ k : Fin (n + 1), (A.submatrix id k.succAbove).det = 0 := by
    intro k
    have hk := congrFun hzero k
    simp only [cofactorVec, Pi.zero_apply, mul_eq_zero, pow_eq_zero_iff', neg_eq_zero,
      one_ne_zero, ne_eq, false_and, false_or] at hk
    exact hk
  let col : Fin (n + 1) → (Fin n → ℝ) := fun k i ↦ A i k
  have hspan : Submodule.span ℝ (Set.range col) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨w, rfl⟩ := hsurj y
    have hmul : A.mulVec w = ∑ k : Fin (n + 1), w k • col k := by
      ext i
      simp [Matrix.mulVec, dotProduct, col, Finset.sum_apply, mul_comm]
    rw [hmul]
    exact sum_mem fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℝ (Set.range col)
  rw [hspan] at hs_span
  have hs_fin : s.Finite := (Set.finite_range col).subset hs_sub
  let := hs_fin.fintype
  have hcard_s : Fintype.card s = n := by
    have hfr := finrank_span_set_eq_card (R := ℝ) (M := Fin n → ℝ) hs_li
    rw [hs_span, finrank_top, Module.finrank_pi, Fintype.card_fin, Set.toFinset_card] at hfr
    exact hfr.symm
  choose idx hidx using fun x : s ↦ hs_sub x.property
  have hidx_inj : Function.Injective idx := by
    intro x y hxy
    apply Subtype.ext
    rw [← hidx x, ← hidx y, hxy]
  let e : Fin n ≃ s := (Fintype.equivFinOfCardEq hcard_s).symm
  let σ : Fin n → Fin (n + 1) := idx ∘ e
  have hσ_inj : Function.Injective σ := hidx_inj.comp e.injective
  have hσ_li : LinearIndependent ℝ (col ∘ σ) := by
    have hcomp : col ∘ σ = ((↑) : s → Fin n → ℝ) ∘ e := by
      ext j i
      exact congrFun (hidx (e j)) i
    rw [hcomp]
    exact hs_li.comp e e.injective
  have hnot_surj : ¬ Function.Surjective σ := by
    intro hσ_surj
    have hcard_le := Fintype.card_le_of_surjective σ hσ_surj
    simp at hcard_le
  rw [Function.Surjective, not_forall] at hnot_surj
  obtain ⟨k, hk_not_mem⟩ := hnot_surj
  have hsub_range : ∀ j : Fin n, σ j ∈ Set.range k.succAbove := by
    intro j
    rw [Fin.range_succAbove]
    exact fun h ↦ hk_not_mem ⟨j, h⟩
  choose τ hτ using hsub_range
  have hτ_inj : Function.Injective τ := by
    intro j₁ j₂ h12
    apply hσ_inj
    rw [← hτ j₁, ← hτ j₂, h12]
  have hτ_bij : Function.Bijective τ :=
    (Fintype.bijective_iff_injective_and_card τ).2 ⟨hτ_inj, rfl⟩
  let eτ : Fin n ≃ Fin n := Equiv.ofBijective τ hτ_bij
  have hcols_li : LinearIndependent ℝ (col ∘ k.succAbove) := by
    have hcomp : col ∘ k.succAbove = (col ∘ σ) ∘ eτ.symm := by
      ext j i
      have hj : k.succAbove (eτ (eτ.symm j)) = σ (eτ.symm j) := hτ (eτ.symm j)
      rw [eτ.apply_symm_apply] at hj
      simp [hj]
    rw [hcomp]
    exact hσ_li.comp eτ.symm eτ.symm.injective
  exact det_ne_zero_of_linearIndependent_cols hcols_li (hdet_zero k)

private lemma cofactorVec_last_ne_zero_of_bijective {n : ℕ}
    {f : (Fin n → ℝ) × ℝ → (Fin n → ℝ)} {y₀ : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f (y₀, 1))
    (hbij : Function.Bijective (fderiv ℝ (fun y ↦ f (y, 1)) y₀)) :
    cofactorVec (jacobianMatrix f (y₀, 1)) (Fin.last n) ≠ 0 := by
  simp only [cofactorVec, Fin.val_last, mul_eq_zero, pow_eq_zero_iff', neg_eq_zero,
    one_ne_zero, ne_eq, false_and, false_or]
  have hcol : (fun j : Fin n ↦ fun i : Fin n ↦
      ((jacobianMatrix f (y₀, 1)).submatrix id (Fin.last n).succAbove) i j) =
      fun j : Fin n ↦ fderiv ℝ (fun y ↦ f (y, 1)) y₀ (Pi.single j 1) := by
    ext j i
    have hmk : HasFDerivAt (fun y : Fin n → ℝ ↦ (y, (1 : ℝ)))
        ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod 0) y₀ :=
      (hasFDerivAt_id y₀).prodMk (hasFDerivAt_const (1 : ℝ) y₀)
    have hcomp : fderiv ℝ (fun y ↦ f (y, 1)) y₀ (Pi.single j 1) =
        fderiv ℝ f (y₀, 1) (Pi.single j 1, 0) := by
      change fderiv ℝ (f ∘ fun y ↦ (y, (1 : ℝ))) y₀ (Pi.single j 1) = _
      rw [fderiv_comp y₀ hf hmk.differentiableAt, hmk.fderiv]
      simp
    simp [jacobianMatrix, Fin.succAbove_last, hcomp]
  have hli : LinearIndependent ℝ (fun j : Fin n ↦ fun i : Fin n ↦
      ((jacobianMatrix f (y₀, 1)).submatrix id (Fin.last n).succAbove) i j) := by
    rw [hcol]
    have hli0 := (Pi.basisFun ℝ (Fin n)).linearIndependent.map'
      (fderiv ℝ (fun y ↦ f (y, 1)) y₀).toLinearMap (LinearMap.ker_eq_bot.2 hbij.1)
    convert hli0 using 1
    ext j
    simp [Pi.basisFun_apply]
  exact det_ne_zero_of_linearIndependent_cols hli

private noncomputable def rawCofactorField {n : ℕ}
    (f : (Fin n → ℝ) × ℝ → (Fin n → ℝ)) (p₀ p : (Fin n → ℝ) × ℝ) :
    (Fin n → ℝ) × ℝ :=
  (if 0 < cofactorVec (jacobianMatrix f p₀) (Fin.last n) then (-1 : ℝ) else 1) •
    splitOfVec (cofactorVec (jacobianMatrix f p))

private def eucNormSq {n : ℕ} (v : (Fin n → ℝ) × ℝ) : ℝ :=
  (∑ i : Fin n, (v.1 i) ^ 2) + v.2 ^ 2

private lemma eucNormSq_nonneg {n : ℕ} (v : (Fin n → ℝ) × ℝ) : 0 ≤ eucNormSq v :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)

private lemma eucNormSq_eq_zero_iff {n : ℕ} (v : (Fin n → ℝ) × ℝ) :
    eucNormSq v = 0 ↔ v = 0 := by
  constructor
  · intro h
    unfold eucNormSq at h
    have h1 : 0 ≤ ∑ i : Fin n, (v.1 i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h2 : 0 ≤ v.2 ^ 2 := sq_nonneg v.2
    have hsum : ∑ i : Fin n, (v.1 i) ^ 2 = 0 := by linarith
    have hv2 : v.2 ^ 2 = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hsum
    ext j
    · exact sq_eq_zero_iff.1 (hsum j (Finset.mem_univ j))
    · exact sq_eq_zero_iff.1 hv2
  · rintro rfl
    simp [eucNormSq]

private lemma rawCofactorField_ne_zero_of_surjective {n : ℕ}
    {f : (Fin n → ℝ) × ℝ → (Fin n → ℝ)} {p₀ p : (Fin n → ℝ) × ℝ}
    (hsurj : Function.Surjective (fderiv ℝ f p)) :
    rawCofactorField f p₀ p ≠ 0 := by
  have hmul_surj : Function.Surjective (jacobianMatrix f p).mulVec := by
    intro y
    obtain ⟨v, hv⟩ := hsurj y
    exact ⟨vecOfSplit v, (jacobianMatrix_mulVec_vecOfSplit f p v).trans hv⟩
  have hcof := cofactorVec_ne_zero_of_surjective_mulVec hmul_surj
  intro hraw
  simp only [rawCofactorField, smul_eq_zero] at hraw
  rcases hraw with hsign | hvec
  · split_ifs at hsign <;> norm_num at hsign
  · apply hcof
    rw [← vecOfSplit_splitOfVec (cofactorVec (jacobianMatrix f p)), hvec]
    ext k
    refine Fin.lastCases ?_ ?_ k <;> simp [vecOfSplit]

private lemma contDiffOn_rawCofactorField {n : ℕ}
    {U : Set ((Fin n → ℝ) × ℝ)} (hU : IsOpen U)
    {f : (Fin n → ℝ) × ℝ → (Fin n → ℝ)} (hf : ContDiffOn ℝ ⊤ f U)
    (p₀ : (Fin n → ℝ) × ℝ) :
    ContDiffOn ℝ ⊤ (rawCofactorField f p₀) U := by
  have hfderiv : ContDiffOn ℝ ⊤ (fderiv ℝ f) U := by
    intro p hp
    exact ((hf.contDiffAt (hU.mem_nhds hp)).fderiv_right
      (le_top : (⊤ : ℕ∞ω) + 1 ≤ ⊤)).contDiffWithinAt
  have hentry : ∀ (i : Fin n) (k : Fin (n + 1)),
      ContDiffOn ℝ ⊤ (fun p ↦ jacobianMatrix f p i k) U := by
    intro i k
    refine Fin.lastCases ?_ ?_ k
    · simp only [jacobianMatrix, Matrix.of_apply, Fin.lastCases_last]
      exact (ContinuousLinearMap.proj i).contDiff.comp_contDiffOn
        ((ContinuousLinearMap.apply ℝ (Fin n → ℝ)
          ((0 : Fin n → ℝ), (1 : ℝ))).contDiff.comp_contDiffOn hfderiv)
    · intro j
      simp only [jacobianMatrix, Matrix.of_apply, Fin.lastCases_castSucc]
      exact (ContinuousLinearMap.proj i).contDiff.comp_contDiffOn
        ((ContinuousLinearMap.apply ℝ (Fin n → ℝ)
          (Pi.single j 1, (0 : ℝ))).contDiff.comp_contDiffOn hfderiv)
  have hcof : ∀ k : Fin (n + 1), ContDiffOn ℝ ⊤ (fun p ↦ cofactorVec (jacobianMatrix f p) k) U := by
    intro k
    simp only [cofactorVec, Matrix.det_apply]
    refine contDiffOn_const.mul (ContDiffOn.sum fun σ _ ↦ ?_)
    have hprod : ContDiffOn ℝ ⊤
        (fun p ↦ ∏ i : Fin n, (jacobianMatrix f p).submatrix id k.succAbove (σ i) i) U := by
      induction (Finset.univ : Finset (Fin n)) using Finset.induction with
      | empty => simpa using contDiffOn_const
      | @insert a s ha ih =>
        simpa [Finset.prod_insert ha] using (hentry (σ a) (k.succAbove a)).mul ih
    exact hprod.const_smul (Equiv.Perm.sign σ)
  have hsplit : ContDiffOn ℝ ⊤ (fun p ↦ splitOfVec (cofactorVec (jacobianMatrix f p))) U :=
    (contDiffOn_pi.2 fun j ↦ hcof (Fin.castSucc j)).prodMk (hcof (Fin.last n))
  exact hsplit.const_smul _

/-- **Unit-speed cofactor tangent vector field.** Given `f : (Fin n → ℝ) × ℝ → (Fin n → ℝ)` and a
reference point `p₀`, `Manifold.cofactorTangentField f p₀ p` is the Euclidean-normalized signed
cofactor vector of the `n × (n + 1)` Jacobian matrix `Df(p)`, lying in `ker Df(p)` and oriented
so that its last component at `p₀` is strictly negative whenever `D_y f(p₀)` is bijective. -/
noncomputable def cofactorTangentField {n : ℕ}
    (f : (Fin n → ℝ) × ℝ → (Fin n → ℝ)) (p₀ p : (Fin n → ℝ) × ℝ) :
    (Fin n → ℝ) × ℝ :=
  (Real.sqrt (eucNormSq (rawCofactorField f p₀ p)))⁻¹ • rawCofactorField f p₀ p

/-- At every point `p`, `Manifold.cofactorTangentField f p₀ p` lies in the kernel of
`fderiv ℝ f p`. -/
theorem fderiv_cofactorTangentField {n : ℕ}
    (f : (Fin n → ℝ) × ℝ → (Fin n → ℝ)) (p₀ p : (Fin n → ℝ) × ℝ) :
    fderiv ℝ f p (cofactorTangentField f p₀ p) = 0 := by
  simp only [cofactorTangentField, map_smul]
  have hraw : fderiv ℝ f p (rawCofactorField f p₀ p) = 0 := by
    simp only [rawCofactorField, map_smul]
    rw [← jacobianMatrix_mulVec_vecOfSplit, vecOfSplit_splitOfVec, mulVec_cofactorVec, smul_zero]
  rw [hraw, smul_zero]

/-- Wherever `fderiv ℝ f p` is surjective, `Manifold.cofactorTangentField f p₀ p` has Euclidean
norm `1`. -/
theorem euclideanNorm_cofactorTangentField {n : ℕ}
    {f : (Fin n → ℝ) × ℝ → (Fin n → ℝ)} {p₀ p : (Fin n → ℝ) × ℝ}
    (hsurj : Function.Surjective (fderiv ℝ f p)) :
    Real.sqrt ((∑ i : Fin n, ((cofactorTangentField f p₀ p).1 i) ^ 2) +
      (cofactorTangentField f p₀ p).2 ^ 2) = 1 := by
  have hne := rawCofactorField_ne_zero_of_surjective (p₀ := p₀) hsurj
  have hpos : 0 < eucNormSq (rawCofactorField f p₀ p) :=
    lt_of_le_of_ne (eucNormSq_nonneg _) (Ne.symm ((eucNormSq_eq_zero_iff _).not.2 hne))
  have hsq : (∑ i : Fin n, ((cofactorTangentField f p₀ p).1 i) ^ 2) +
      (cofactorTangentField f p₀ p).2 ^ 2 = 1 := by
    simp only [cofactorTangentField, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      smul_eq_mul, mul_pow, ← Finset.mul_sum]
    have hsqrt : (Real.sqrt (eucNormSq (rawCofactorField f p₀ p))) ^ 2 =
        eucNormSq (rawCofactorField f p₀ p) := Real.sq_sqrt hpos.le
    calc
      ((Real.sqrt (eucNormSq (rawCofactorField f p₀ p)))⁻¹) ^ 2 *
          ∑ i : Fin n, (rawCofactorField f p₀ p).1 i ^ 2 +
          ((Real.sqrt (eucNormSq (rawCofactorField f p₀ p)))⁻¹) ^ 2 *
          (rawCofactorField f p₀ p).2 ^ 2
        = ((Real.sqrt (eucNormSq (rawCofactorField f p₀ p))) ^ 2)⁻¹ *
            eucNormSq (rawCofactorField f p₀ p) := by
          simp only [eucNormSq, inv_pow]
          ring
      _ = 1 := by
          rw [hsqrt, inv_mul_cancel₀ hpos.ne']
  rw [hsq, Real.sqrt_one]

/-- At every point `p`, `Manifold.cofactorTangentField f p₀ p` has ambient sup-norm at most `1`. -/
theorem norm_cofactorTangentField_le_one {n : ℕ}
    (f : (Fin n → ℝ) × ℝ → (Fin n → ℝ)) (p₀ p : (Fin n → ℝ) × ℝ) :
    ‖cofactorTangentField f p₀ p‖ ≤ 1 := by
  set w := rawCofactorField f p₀ p
  set r := Real.sqrt (eucNormSq w)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  rw [cofactorTangentField, Prod.norm_def]
  refine max_le ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    change |(r⁻¹ • w).1 i| ≤ 1
    simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv]
    by_cases hr0 : r = 0
    · simp [hr0]
    · rw [abs_of_nonneg hr_nonneg, inv_mul_le_iff₀ (lt_of_le_of_ne hr_nonneg (Ne.symm hr0)),
        mul_one]
      have hle : (w.1 i) ^ 2 ≤ eucNormSq w :=
        le_add_of_le_of_nonneg
          (Finset.single_le_sum (fun j _ ↦ sq_nonneg (w.1 j)) (Finset.mem_univ i))
          (sq_nonneg w.2)
      calc
        |w.1 i| = Real.sqrt ((w.1 i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ r := Real.sqrt_le_sqrt hle
  · change |(r⁻¹ • w).2| ≤ 1
    simp only [Prod.smul_snd, smul_eq_mul, abs_mul, abs_inv]
    by_cases hr0 : r = 0
    · simp [hr0]
    · rw [abs_of_nonneg hr_nonneg, inv_mul_le_iff₀ (lt_of_le_of_ne hr_nonneg (Ne.symm hr0)),
        mul_one]
      have hle : w.2 ^ 2 ≤ eucNormSq w :=
        le_add_of_nonneg_of_le (Finset.sum_nonneg fun j _ ↦ sq_nonneg (w.1 j)) le_rfl
      calc
        |w.2| = Real.sqrt (w.2 ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ r := Real.sqrt_le_sqrt hle

/-- When `fderiv ℝ (fun y ↦ f (y, p₀.2)) p₀.1` is bijective, the parameter component of
`Manifold.cofactorTangentField f p₀ p₀` is strictly negative. -/
theorem cofactorTangentField_snd_neg {n : ℕ}
    {f : (Fin n → ℝ) × ℝ → (Fin n → ℝ)} {y₀ : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f (y₀, 1))
    (hbij : Function.Bijective (fderiv ℝ (fun y ↦ f (y, 1)) y₀)) :
    (cofactorTangentField f (y₀, 1) (y₀, 1)).2 < 0 := by
  have hc_ne := cofactorVec_last_ne_zero_of_bijective hf hbij
  have hraw_snd : (rawCofactorField f (y₀, 1) (y₀, 1)).2 < 0 := by
    simp only [rawCofactorField, splitOfVec, Prod.smul_snd, smul_eq_mul]
    split_ifs with hpos
    · linarith
    · push Not at hpos
      have hlt : cofactorVec (jacobianMatrix f (y₀, 1)) (Fin.last n) < 0 :=
        lt_of_le_of_ne hpos hc_ne
      linarith
  have hraw_ne : rawCofactorField f (y₀, 1) (y₀, 1) ≠ 0 := by
    intro h0
    rw [h0] at hraw_snd
    simp at hraw_snd
  have hr_pos : 0 < Real.sqrt (eucNormSq (rawCofactorField f (y₀, 1) (y₀, 1))) :=
    Real.sqrt_pos.2 (lt_of_le_of_ne (eucNormSq_nonneg _)
      (Ne.symm ((eucNormSq_eq_zero_iff _).not.2 hraw_ne)))
  simp only [cofactorTangentField, Prod.smul_snd, smul_eq_mul]
  exact mul_neg_of_pos_of_neg (inv_pos.2 hr_pos) hraw_snd

/-- On any open set `U` where `f` is smooth and `fderiv ℝ f p` is surjective,
`Manifold.cofactorTangentField f p₀` is smooth on `U`. -/
theorem contDiffOn_cofactorTangentField {n : ℕ}
    {U : Set ((Fin n → ℝ) × ℝ)} (hU : IsOpen U)
    {f : (Fin n → ℝ) × ℝ → (Fin n → ℝ)} (hf : ContDiffOn ℝ ⊤ f U)
    (hsurj : ∀ p ∈ U, Function.Surjective (fderiv ℝ f p))
    (p₀ : (Fin n → ℝ) × ℝ) :
    ContDiffOn ℝ ⊤ (cofactorTangentField f p₀) U := by
  have hraw := contDiffOn_rawCofactorField hU hf p₀
  have hsq : ContDiffOn ℝ ⊤ (fun p ↦ eucNormSq (rawCofactorField f p₀ p)) U := by
    simp only [eucNormSq]
    refine (ContDiffOn.sum fun i _ ↦ ?_).add ((contDiff_snd.comp_contDiffOn hraw).pow 2)
    exact ((ContinuousLinearMap.proj i).contDiff.comp_contDiffOn
      (contDiff_fst.comp_contDiffOn hraw)).pow 2
  have hpos : ∀ p ∈ U, eucNormSq (rawCofactorField f p₀ p) ≠ 0 := by
    intro p hp
    exact (eucNormSq_eq_zero_iff _).not.2 (rawCofactorField_ne_zero_of_surjective (hsurj p hp))
  have hsqrt : ContDiffOn ℝ ⊤ (fun p ↦ Real.sqrt (eucNormSq (rawCofactorField f p₀ p))) U :=
    hsq.sqrt hpos
  have hinv : ContDiffOn ℝ ⊤
      (fun p ↦ (Real.sqrt (eucNormSq (rawCofactorField f p₀ p)))⁻¹) U :=
    hsqrt.inv fun p hp ↦ (Real.sqrt_ne_zero (eucNormSq_nonneg _)).2 (hpos p hp)
  exact hinv.smul hraw

end CofactorField

section RegularLevelTrajectories

private lemma isOpen_surjective_fderiv {n : ℕ}
    {U : Set ((Fin n → ℝ) × ℝ)} (hU : IsOpen U)
    {f : (Fin n → ℝ) × ℝ → (Fin n → ℝ)} (hf : ContDiffOn ℝ ⊤ f U) :
    IsOpen {p ∈ U | Function.Surjective (fderiv ℝ f p)} := by
  have hraw := contDiffOn_rawCofactorField hU hf (0, 0)
  have heq : {p ∈ U | Function.Surjective (fderiv ℝ f p)} =
      U ∩ (rawCofactorField f (0, 0)) ⁻¹' {0}ᶜ := by
    ext p
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_compl_iff, mem_singleton_iff]
    refine ⟨fun ⟨hpU, hsurj⟩ ↦ ⟨hpU, rawCofactorField_ne_zero_of_surjective hsurj⟩, ?_⟩
    rintro ⟨hpU, hne⟩
    refine ⟨hpU, ?_⟩
    by_contra hnsurj
    apply hne
    have hnot_surj : ¬ Function.Surjective (jacobianMatrix f p).mulVec := by
      intro hm
      apply hnsurj
      intro y
      obtain ⟨w, hw⟩ := hm y
      refine ⟨splitOfVec w, ?_⟩
      rw [← jacobianMatrix_mulVec_vecOfSplit, vecOfSplit_splitOfVec]
      exact hw
    have hdet_all : ∀ k : Fin (n + 1), ((jacobianMatrix f p).submatrix id k.succAbove).det = 0 := by
      intro k
      apply Matrix.det_eq_zero_of_not_linearIndependent_cols
      intro hli
      apply hnot_surj
      intro y
      by_cases hn : n = 0
      · subst hn
        exact ⟨0, by simp [Subsingleton.elim y 0]⟩
      · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
        have hfin : Module.finrank ℝ (Fin n → ℝ) = Fintype.card (Fin n) := by simp
        have hspan : Submodule.span ℝ (Set.range
            (fun j : Fin n ↦ fun i : Fin n ↦ (jacobianMatrix f p) i (k.succAbove j))) = ⊤ :=
          hli.span_eq_top_of_card_eq_finrank hfin.symm
        have hy : y ∈ Submodule.span ℝ (Set.range
            (fun j : Fin n ↦ fun i : Fin n ↦ (jacobianMatrix f p) i (k.succAbove j))) := by
          rw [hspan]
          exact Submodule.mem_top
        rw [Finsupp.mem_span_range_iff_exists_finsupp] at hy
        obtain ⟨c, hc⟩ := hy
        refine ⟨fun m ↦ ∑ j : Fin n, if k.succAbove j = m then c j else 0, ?_⟩
        ext i
        rw [← congrFun hc i, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
        simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single (k.succAbove j)]
        · simp [mul_comm]
        · intro m _ hm
          simp [Ne.symm hm]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
    simp only [rawCofactorField, smul_eq_zero]
    right
    ext j
    · simp [splitOfVec, cofactorVec, hdet_all]
    · have hlast := hdet_all (Fin.last n)
      rw [Fin.succAbove_last] at hlast
      simp [splitOfVec, cofactorVec, hlast]
  rw [heq]
  exact hraw.continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton

private lemma open_preconnected_Ioo_cover {S : Set ℝ} (hS_open : IsOpen S)
    (hS_conn : IsPreconnected S) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    ∃ a b : ℝ, Ioo a b ⊆ S ∧ x ∈ Ioo a b ∧ y ∈ Ioo a b := by
  have hmin_mem : min x y ∈ S := by
    rcases le_total x y with hxy | hyx
    · rwa [min_eq_left hxy]
    · rwa [min_eq_right hyx]
  have hmax_mem : max x y ∈ S := by
    rcases le_total x y with hxy | hyx
    · rwa [max_eq_right hxy]
    · rwa [max_eq_left hyx]
  obtain ⟨ε₁, hε₁, hball1⟩ := Metric.isOpen_iff.1 hS_open (min x y) hmin_mem
  obtain ⟨ε₂, hε₂, hball2⟩ := Metric.isOpen_iff.1 hS_open (max x y) hmax_mem
  set ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  refine ⟨min x y - ε, max x y + ε, ?_, ?_, ?_⟩
  · intro u hu
    rcases lt_trichotomy u (min x y) with hlt | rfl | hgt
    · refine hball1 (Metric.ball_subset_ball (min_le_left ε₁ ε₂) ?_)
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.2 hlt)]
      linarith [hu.1]
    · exact hmin_mem
    · rcases le_or_gt u (max x y) with hle | hgt2
      · exact hS_conn.ordConnected.uIcc_subset hmin_mem hmax_mem
          (by rw [uIcc_of_le min_le_max]; exact ⟨hgt.le, hle⟩)
      · refine hball2 (Metric.ball_subset_ball (min_le_right ε₁ ε₂) ?_)
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hgt2)]
        linarith [hu.2]
  · exact ⟨by linarith [min_le_left x y], by linarith [le_max_left x y]⟩
  · exact ⟨by linarith [min_le_right x y], by linarith [le_max_right x y]⟩

private lemma cmdiff_tangentSection_opens
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M₀ : TopologicalSpace.Opens E) {T : E → E} (hT : ContDiffOn ℝ ⊤ T M₀) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (fun x : M₀ ↦
      (⟨x, (T x.val : TangentSpace 𝓘(ℝ, E) x)⟩ : TangentBundle 𝓘(ℝ, E) M₀)) := by
  intro x₀
  refine ((Bundle.contMDiffAt_section_iff x₀).2 ?_).of_le le_top
  have heq : (fun x : M₀ ↦
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀ ⟨x, (T x.val : TangentSpace 𝓘(ℝ, E) x)⟩).2) =
      fun x : M₀ ↦ T x.val := by
    ext x
    let v : TangentSpace 𝓘(ℝ, E) x := T x.val
    change (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀ ⟨x, v⟩).2 = T x.val
    rw [TangentBundle.trivializationAt_snd_eq_tangentCoordChange]
    have hx : x ∈ (chartAt E x₀).source := by simp [TopologicalSpace.Opens.chartAt_eq]
    have hx0 : x₀ ∈ (chartAt E x₀).source := mem_chart_source E x₀
    have hcc : tangentCoordChange 𝓘(ℝ, E) x x₀ x = ContinuousLinearMap.id ℝ E := by
      ext w
      have hagree_chart : ∀ y : M₀, extChartAt 𝓘(ℝ, E) x₀ y = extChartAt 𝓘(ℝ, E) x y :=
        fun _ ↦ rfl
      have hev : (extChartAt 𝓘(ℝ, E) x₀ ∘ (extChartAt 𝓘(ℝ, E) x).symm) =ᶠ[
          𝓝 (extChartAt 𝓘(ℝ, E) x x)] id := by
        have hmem := (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x).mem_nhds
          (mem_extChartAt_target (I := 𝓘(ℝ, E)) x)
        filter_upwards [hmem] with z hz
        simp only [Function.comp_apply, id_eq, hagree_chart]
        exact (extChartAt 𝓘(ℝ, E) x).right_inv hz
      simp only [tangentCoordChange_def]
      rw [ModelWithCorners.range_eq_univ, fderivWithin_univ, hev.fderiv_eq, fderiv_id]
    rw [hcc]
    rfl
  rw [heq]
  exact (hT.contMDiffOn.contMDiffAt (M₀.is_open'.mem_nhds x₀.property)).comp x₀
    (contMDiff_subtypeVal x₀)

private lemma hasDerivAt_of_isMIntegralCurveOn_opens
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M₀ : TopologicalSpace.Opens E} {v : (x : M₀) → TangentSpace 𝓘(ℝ, E) x}
    {γ₀ : ℝ → M₀} {I : Set ℝ} (hI : IsOpen I) (hγ : IsMIntegralCurveOn γ₀ v I)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ (γ₀ s).val) (v (γ₀ t)) t := by
  have hat : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ₀ t
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (v (γ₀ t))) := by
    have h := (isMIntegralCurveOn_iff_isMIntegralCurveAt hI).1 hγ t ht
    exact h.self_of_nhds
  have hval : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : M₀ → E) (γ₀ t)
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) (γ₀ t)).toContinuousLinearMap := by
    rw [← TauCeti.Manifold.mfderiv_subtype_val]
    exact (contMDiff_subtypeVal.mdifferentiableAt WithTop.top_ne_zero).hasMFDerivAt
  have hcomp := hasMFDerivAt_iff_hasFDerivAt.1 (hval.comp t hat)
  let w : E := v (γ₀ t)
  change HasDerivAt (fun s ↦ (γ₀ s).val) w t
  rw [hasDerivAt_iff_hasFDerivAt]
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext_ring ?_)
  change TauCeti.Manifold.tangentSpaceOpenEquiv (γ₀ t) ((1 : ℝ) • v (γ₀ t)) = (1 : ℝ) • w
  rw [one_smul, one_smul, TauCeti.Manifold.tangentSpaceOpenEquiv_apply]

private lemma f_eq_zero_along_curve {n : ℕ}
    {U : Set ((Fin n → ℝ) × ℝ)} (hU : IsOpen U)
    {f : (Fin n → ℝ) × ℝ → (Fin n → ℝ)} (hf : ContDiffOn ℝ ⊤ f U)
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (h0I : (0 : ℝ) ∈ I)
    {γ : ℝ → (Fin n → ℝ) × ℝ} (hγ0 : f (γ 0) = 0)
    (hγU : ∀ s ∈ I, γ s ∈ U)
    (hγ_deriv : ∀ s ∈ I, HasDerivAt γ (cofactorTangentField f (γ 0) (γ s)) s) :
    ∀ s ∈ I, f (γ s) = 0 := by
  intro s hs
  have hconst := hI_open.is_const_of_deriv_eq_zero hI_conn (f := f ∘ γ)
    (fun t ht ↦ by
      have hf_diff : DifferentiableAt ℝ f (γ t) :=
        (hf.differentiableOn WithTop.top_ne_zero).differentiableAt (hU.mem_nhds (hγU t ht))
      exact (hf_diff.comp t (hγ_deriv t ht).differentiableAt).differentiableWithinAt)
    (fun t ht ↦ by
      have hf_diff : DifferentiableAt ℝ f (γ t) :=
        (hf.differentiableOn WithTop.top_ne_zero).differentiableAt (hU.mem_nhds (hγU t ht))
      have hd : HasDerivAt (f ∘ γ)
          (fderiv ℝ f (γ t) (cofactorTangentField f (γ 0) (γ t))) t :=
        hf_diff.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t ht)
      rw [fderiv_cofactorTangentField] at hd
      exact hd.deriv)
    h0I hs
  simpa [Function.comp_apply, hγ0] using hconst.symm

private lemma injOn_maximalCurve_of_unique_initial {n : ℕ}
    {U : Set ((Fin n → ℝ) × ℝ)} (hU : IsOpen U)
    {f : (Fin n → ℝ) × ℝ → (Fin n → ℝ)} (hf : ContDiffOn ℝ ⊤ f U)
    {y₀ : Fin n → ℝ} (hy₀U : (y₀, 1) ∈ U) (hy₀f : f (y₀, 1) = 0)
    (hreg : ∀ p ∈ U, f p = 0 → Function.Surjective (fderiv ℝ f p))
    (hbij : Function.Bijective (fderiv ℝ (fun y ↦ f (y, 1)) y₀))
    (huniq : ∀ p ∈ U, f p = 0 → p.2 = 1 → p = (y₀, 1)) :
    let U₀ := {p ∈ U | Function.Surjective (fderiv ℝ f p)}
    let M₀ : TopologicalSpace.Opens ((Fin n → ℝ) × ℝ) := ⟨U₀, isOpen_surjective_fderiv hU hf⟩
    let v : (x : M₀) → TangentSpace 𝓘(ℝ, (Fin n → ℝ) × ℝ) x :=
      fun x ↦ cofactorTangentField f (y₀, 1) x.val
    let x₀ : M₀ := ⟨(y₀, 1), ⟨hy₀U, hreg (y₀, 1) hy₀U hy₀f⟩⟩
    Set.InjOn (fun s ↦ (maximalIntegralCurve v x₀ s).val) (maximalIntegralCurveInterval v x₀) := by
  intro U₀ M₀ v x₀
  have hT_smooth : ContDiffOn ℝ ⊤ (cofactorTangentField f (y₀, 1)) M₀ :=
    contDiffOn_cofactorTangentField M₀.is_open' (hf.mono fun _ hp ↦ hp.1) (fun _ hp ↦ hp.2) (y₀, 1)
  have hv : ContMDiff 𝓘(ℝ, (Fin n → ℝ) × ℝ) 𝓘(ℝ, (Fin n → ℝ) × ℝ).tangent 1
      (fun x : M₀ ↦
        (⟨x, (cofactorTangentField f (y₀, 1) x.val :
          TangentSpace 𝓘(ℝ, (Fin n → ℝ) × ℝ) x)⟩ :
          TangentBundle 𝓘(ℝ, (Fin n → ℝ) × ℝ) M₀)) :=
    cmdiff_tangentSection_opens M₀ hT_smooth
  let I := maximalIntegralCurveInterval v x₀
  let γ₀ := maximalIntegralCurve v x₀
  let γ : ℝ → (Fin n → ℝ) × ℝ := fun s ↦ (γ₀ s).val
  have hI_open : IsOpen I := isOpen_maximalIntegralCurveInterval
  have hI_conn : IsPreconnected I := isPreconnected_maximalIntegralCurveInterval
  have h0I : (0 : ℝ) ∈ I := zero_mem_maximalIntegralCurveInterval hv.contMDiffAt
  have hγ0 : γ 0 = (y₀, 1) := by
    simp [γ, γ₀, maximalIntegralCurve_zero, x₀]
  have hγ_deriv : ∀ s ∈ I, HasDerivAt γ (cofactorTangentField f (y₀, 1) (γ s)) s :=
    fun s hs ↦ hasDerivAt_of_isMIntegralCurveOn_opens hI_open
      (isMIntegralCurveOn_maximalIntegralCurve hv) hs
  have hγf : ∀ s ∈ I, f (γ s) = 0 := by
    refine f_eq_zero_along_curve hU hf hI_open hI_conn h0I ?_ (fun s _ ↦ (γ₀ s).property.1) ?_
    · rw [hγ0]; exact hy₀f
    · intro s hs; rw [hγ0]; exact hγ_deriv s hs
  have hT0_neg : (cofactorTangentField f (y₀, 1) (y₀, 1)).2 < 0 :=
    cofactorTangentField_snd_neg
      ((hf.differentiableOn WithTop.top_ne_zero).differentiableAt (hU.mem_nhds hy₀U)) hbij
  have hno_period : ∀ T₀ : ℝ, 0 < T₀ → T₀ ∈ I → γ T₀ ≠ (y₀, 1) := by
    intro T₀ hT₀_pos hT₀_I hγT₀
    let S : Set ℝ := {s : ℝ | 0 < s ∧ s ∈ I ∧ γ s = (y₀, 1)}
    have hS_ne : S.Nonempty := ⟨T₀, hT₀_pos, hT₀_I, hγT₀⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.le⟩
    let tstar := sInf S
    have hT0_ne : cofactorTangentField f (y₀, 1) (y₀, 1) ≠ 0 := by
      intro h0
      rw [h0] at hT0_neg
      simp at hT0_neg
    have h0_deriv : HasDerivAt γ (cofactorTangentField f (y₀, 1) (y₀, 1)) 0 := by
      simpa [hγ0] using hγ_deriv 0 h0I
    have hloc_ne : ∀ᶠ s in 𝓝[≠] (0 : ℝ), γ s ≠ (y₀, 1) := by
      have hlim := h0_deriv.tendsto_slope_zero
      have hopen_ne : IsOpen {w : (Fin n → ℝ) × ℝ | w ≠ 0} := isOpen_compl_singleton
      filter_upwards [hlim (hopen_ne.mem_nhds hT0_ne), self_mem_nhdsWithin] with s hs _ hEq
      apply hs
      simp [hEq, hγ0]
    rw [Metric.nhdsWithin_basis_ball.eventually_iff] at hloc_ne
    obtain ⟨δ, hδ_pos, hδ_prop⟩ := hloc_ne
    have htstar_ge : δ ≤ tstar := by
      refine le_csInf hS_ne fun s hs ↦ ?_
      by_contra hlt
      push Not at hlt
      have hmem : s ∈ Metric.ball (0 : ℝ) δ ∩ ({0} : Set ℝ)ᶜ :=
        ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hs.1] using hlt, hs.1.ne'⟩
      exact hδ_prop hmem hs.2.2
    have htstar_pos : 0 < tstar := lt_of_lt_of_le hδ_pos htstar_ge
    have htstar_le : tstar ≤ T₀ := csInf_le hS_bdd ⟨hT₀_pos, hT₀_I, hγT₀⟩
    have htstar_I : tstar ∈ I :=
      ordConnected_maximalIntegralCurveInterval.out h0I hT₀_I ⟨htstar_pos.le, htstar_le⟩
    have hγ_tstar : γ tstar = (y₀, 1) := by
      have hmem_clo : tstar ∈ closure S := csInf_mem_closure hS_ne hS_bdd
      have hcont_tstar : ContinuousAt γ tstar := (hγ_deriv tstar htstar_I).continuousAt
      have : (𝓝[S] tstar).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hmem_clo
      exact (isClosed_singleton (x := (y₀, 1))).mem_of_tendsto
        (hcont_tstar.mono_left (nhdsWithin_le_nhds (s := S)))
        (eventually_nhdsWithin_of_forall fun s (hs : s ∈ S) ↦ hs.2.2)
    have htstar_deriv : HasDerivAt γ (cofactorTangentField f (y₀, 1) (y₀, 1)) tstar := by
      simpa [hγ_tstar] using hγ_deriv tstar htstar_I
    have hlam0 : HasDerivAt (fun s ↦ (γ s).2) (cofactorTangentField f (y₀, 1) (y₀, 1)).2 0 :=
      h0_deriv.snd
    have hlamT : HasDerivAt (fun s ↦ (γ s).2) (cofactorTangentField f (y₀, 1) (y₀, 1)).2 tstar :=
      htstar_deriv.snd
    have ha_ex : ∃ a ∈ Ioo (0 : ℝ) (tstar / 2), (γ a).2 < 1 := by
      have hlim := hlam0.tendsto_slope_zero
      have hev1 : ∀ᶠ a in 𝓝[>] (0 : ℝ), a⁻¹ • ((γ (0 + a)).2 - (γ 0).2) < 0 :=
        (hlim.mono_left (nhdsGT_le_nhdsNE (0 : ℝ))) (Iio_mem_nhds hT0_neg)
      have hev := hev1.and (Ioo_mem_nhdsGT (half_pos htstar_pos))
      obtain ⟨a, ha_slope, ha_mem⟩ := hev.exists
      refine ⟨a, ha_mem, ?_⟩
      simp only [hγ0, zero_add, smul_eq_mul] at ha_slope
      have hmul := mul_lt_mul_of_pos_left ha_slope ha_mem.1
      rw [mul_zero, ← mul_assoc, mul_inv_cancel₀ ha_mem.1.ne', one_mul] at hmul
      linarith
    have hb_ex : ∃ b ∈ Ioo (tstar / 2) tstar, 1 < (γ b).2 := by
      have hlim := hlamT.tendsto_slope_zero
      have hev0 : ∀ᶠ δ in 𝓝[<] (0 : ℝ), δ⁻¹ • ((γ (tstar + δ)).2 - (γ tstar).2) < 0 :=
        (hlim.mono_left (nhdsLT_le_nhdsNE (0 : ℝ))) (Iio_mem_nhds hT0_neg)
      rw [Metric.nhdsWithin_basis_ball.eventually_iff] at hev0
      obtain ⟨ε, hε_pos, hε_prop⟩ := hev0
      set δ := -min (ε / 2) (tstar / 4)
      have hδ_neg : δ < 0 := neg_lt_zero.2 (lt_min (half_pos hε_pos) (by linarith))
      have hδ_mem : δ ∈ Metric.ball (0 : ℝ) ε ∩ Iio 0 := by
        refine ⟨?_, hδ_neg⟩
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg hδ_neg, neg_neg]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε_pos)
      have hb_slope : δ⁻¹ • ((γ (tstar + δ)).2 - (γ tstar).2) < 0 := hε_prop hδ_mem
      refine ⟨tstar + δ, ⟨?_, by linarith⟩, ?_⟩
      · have : min (ε / 2) (tstar / 4) ≤ tstar / 4 := min_le_right _ _
        linarith
      · simp only [hγ_tstar, smul_eq_mul] at hb_slope
        have hmul := mul_lt_mul_of_neg_left hb_slope hδ_neg
        rw [mul_zero, ← mul_assoc, mul_inv_cancel₀ hδ_neg.ne, one_mul] at hmul
        linarith
    obtain ⟨a, ha_mem, ha_lt⟩ := ha_ex
    obtain ⟨b, hb_mem, hb_gt⟩ := hb_ex
    have hab : a ≤ b := le_trans ha_mem.2.le hb_mem.1.le
    have hcont_lam : ContinuousOn (fun s ↦ (γ s).2) (Icc a b) := by
      intro s hs
      have hsI : s ∈ I := ordConnected_maximalIntegralCurveInterval.out h0I htstar_I
        ⟨le_trans ha_mem.1.le hs.1, le_trans hs.2 hb_mem.2.le⟩
      exact (continuous_snd.continuousAt.comp (hγ_deriv s hsI).continuousAt).continuousWithinAt
    obtain ⟨s₃, hs₃_mem, hs₃_eq⟩ := intermediate_value_Icc hab hcont_lam ⟨ha_lt.le, hb_gt.le⟩
    have hs₃_pos : 0 < s₃ := lt_of_lt_of_le ha_mem.1 hs₃_mem.1
    have hs₃_lt : s₃ < tstar := lt_of_le_of_lt hs₃_mem.2 hb_mem.2
    have hs₃_I : s₃ ∈ I := ordConnected_maximalIntegralCurveInterval.out h0I htstar_I
      ⟨hs₃_pos.le, hs₃_lt.le⟩
    have hγs₃ : γ s₃ = (y₀, 1) :=
      huniq (γ s₃) (γ₀ s₃).property.1 (hγf s₃ hs₃_I) hs₃_eq
    have htstar_le_s₃ : tstar ≤ s₃ := csInf_le hS_bdd ⟨hs₃_pos, hs₃_I, hγs₃⟩
    linarith
  have hshift_mem : ∀ (x : M₀) (τ : ℝ), τ ∈ maximalIntegralCurveInterval v x →
      ∀ t ∈ maximalIntegralCurveInterval v (maximalIntegralCurve v x τ),
        t + τ ∈ maximalIntegralCurveInterval v x ∧
          maximalIntegralCurve v x (t + τ) =
            maximalIntegralCurve v (maximalIntegralCurve v x τ) t := by
    classical
    intro x τ hτ
    let y := maximalIntegralCurve v x τ
    let Ix := maximalIntegralCurveInterval v x
    let Iy := maximalIntegralCurveInterval v y
    let S : Set ℝ := {s | s - τ ∈ Iy}
    let φ : ℝ → M₀ := fun s ↦ maximalIntegralCurve v y (s - τ)
    have hS_open : IsOpen S :=
      isOpen_maximalIntegralCurveInterval.preimage (continuous_id.sub continuous_const)
    have hS_conn : IsPreconnected S :=
      (Homeomorph.subRight τ).isPreconnected_preimage.2 isPreconnected_maximalIntegralCurveInterval
    have hτ_S : τ ∈ S := by
      simpa [S] using zero_mem_maximalIntegralCurveInterval (v := v) (x := y) hv.contMDiffAt
    have hφ_curve : IsMIntegralCurveOn φ v S :=
      (isMIntegralCurveOn_comp_add (dt := -τ)).2
        (isMIntegralCurveOn_maximalIntegralCurve (v := v) (x := y) hv)
    have hφ_τ : φ τ = maximalIntegralCurve v x τ := by
      simp [φ, y, maximalIntegralCurve_zero]
    have hagree : EqOn φ (maximalIntegralCurve v x) (maximalIntegralCurveInterval v x ∩ S) := by
      intro s hs
      obtain ⟨a, b, hab_sub, hτ_ab, hs_ab⟩ := open_preconnected_Ioo_cover
        (isOpen_maximalIntegralCurveInterval.inter hS_open)
        (isPreconnected_maximalIntegralCurveInterval.convex.inter hS_conn.convex).isPreconnected
        ⟨hτ, hτ_S⟩ hs
      have hsub_Ix : Ioo a b ⊆ Ix := hab_sub.trans inter_subset_left
      have hsub_S : Ioo a b ⊆ S := hab_sub.trans inter_subset_right
      have heq_set : {t : ℝ | t + τ ∈ Ioo a b} = Ioo (a - τ) (b - τ) := by
        ext u
        simp only [mem_ofPred_eq, mem_Ioo]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
      have hsh1 : IsMIntegralCurveOn (φ ∘ (· + τ)) v (Ioo (a - τ) (b - τ)) :=
        heq_set ▸ (isMIntegralCurveOn_comp_add (dt := τ)).2 (hφ_curve.mono hsub_S)
      have hsh2 : IsMIntegralCurveOn (maximalIntegralCurve v x ∘ (· + τ)) v (Ioo (a - τ) (b - τ)) :=
        heq_set ▸ (isMIntegralCurveOn_comp_add (dt := τ)).2
          ((isMIntegralCurveOn_maximalIntegralCurve hv).mono hsub_Ix)
      have h0_ab : (0 : ℝ) ∈ Ioo (a - τ) (b - τ) := ⟨by linarith [hτ_ab.1], by linarith [hτ_ab.2]⟩
      have hst_ab : s - τ ∈ Ioo (a - τ) (b - τ) := ⟨by linarith [hs_ab.1], by linarith [hs_ab.2]⟩
      have heq1 := hsh1.eqOn_maximalIntegralCurve hv h0_ab (by simpa [y] using hφ_τ) hst_ab
      have heq2 := hsh2.eqOn_maximalIntegralCurve hv h0_ab
        (show (maximalIntegralCurve v x ∘ (· + τ)) 0 = y by
          dsimp only [Function.comp_apply, y]
          rw [zero_add])
        hst_ab
      simpa [sub_add_cancel] using heq1.symm.trans heq2
    let ψ_union : ℝ → M₀ := fun s ↦ if s ∈ Ix then maximalIntegralCurve v x s else φ s
    have hψ_Ix : IsMIntegralCurveOn ψ_union v Ix :=
      (isMIntegralCurveOn_maximalIntegralCurve hv).congr fun u (hu : u ∈ Ix) ↦
        ite_eq_left_iff.2 fun h ↦ absurd hu h
    have hψ_S : IsMIntegralCurveOn ψ_union v S :=
      hφ_curve.congr fun u hu ↦ by
        dsimp only [ψ_union]
        split_ifs with huIx
        · exact (hagree ⟨huIx, hu⟩).symm
        · rfl
    have hunion_curve : IsMIntegralCurveOn ψ_union v (Ix ∪ S) := by
      refine (isMIntegralCurveOn_iff_isMIntegralCurveAt
        (isOpen_maximalIntegralCurveInterval.union hS_open)).2 fun s hs ↦ ?_
      rcases hs with hsIx | hsS
      · exact (isMIntegralCurveOn_iff_isMIntegralCurveAt isOpen_maximalIntegralCurveInterval).1
          hψ_Ix s hsIx
      · exact (isMIntegralCurveOn_iff_isMIntegralCurveAt hS_open).1 hψ_S s hsS
    have h0_union : (0 : ℝ) ∈ Ix ∪ S :=
      Or.inl (zero_mem_maximalIntegralCurveInterval hv.contMDiffAt)
    have hψ0_union : ψ_union 0 = x := by
      have h0Ix : (0 : ℝ) ∈ Ix := zero_mem_maximalIntegralCurveInterval hv.contMDiffAt
      simp [ψ_union, h0Ix, maximalIntegralCurve_zero]
    have hunion_conn : IsPreconnected (Ix ∪ S) :=
      isPreconnected_maximalIntegralCurveInterval.union τ hτ hτ_S hS_conn
    have hunion_open : IsOpen (Ix ∪ S) :=
      isOpen_maximalIntegralCurveInterval.union hS_open
    have hS_sub_Ix : S ⊆ Ix := by
      intro s hsS
      obtain ⟨a, b, hab_sub, h0_ab, hs_ab⟩ :=
        open_preconnected_Ioo_cover hunion_open hunion_conn h0_union (Or.inr hsS)
      exact (hunion_curve.mono hab_sub).subset_maximalIntegralCurveInterval h0_ab hψ0_union hs_ab
    intro t ht
    have htτ_S : t + τ ∈ S := by simpa [S, add_sub_cancel_right] using ht
    have htτ_Ix : t + τ ∈ Ix := hS_sub_Ix htτ_S
    refine ⟨htτ_Ix, ?_⟩
    have h := hagree ⟨htτ_Ix, htτ_S⟩
    simpa [φ, add_sub_cancel_right] using h.symm
  have hlt_absurd : ∀ s₁ s₂ : ℝ, s₁ ∈ I → s₂ ∈ I → s₁ < s₂ → γ s₁ = γ s₂ → False := by
    intro s₁ s₂ hs₁ hs₂ hlt hEq
    have hsub12 : γ₀ s₁ = γ₀ s₂ := Subtype.ext hEq
    set T₀ := s₂ - s₁
    have hT₀ : 0 < T₀ := sub_pos.2 hlt
    have hcurve1 : IsMIntegralCurveOn (γ₀ ∘ (· + s₁)) v {t | t + s₁ ∈ I} :=
      (isMIntegralCurveOn_comp_add (dt := s₁)).2 (isMIntegralCurveOn_maximalIntegralCurve hv)
    have hopen1 : IsOpen {t : ℝ | t + s₁ ∈ I} :=
      hI_open.preimage (continuous_id.add continuous_const)
    have hconn1 : IsPreconnected {t : ℝ | t + s₁ ∈ I} :=
      (Homeomorph.addRight s₁).isPreconnected_preimage.2 hI_conn
    have h0_mem1 : (0 : ℝ) ∈ {t : ℝ | t + s₁ ∈ I} := by simpa using hs₁
    have hrel1 : ∀ t : ℝ, t + s₁ ∈ I →
        t ∈ maximalIntegralCurveInterval v (γ₀ s₁) ∧
          maximalIntegralCurve v (γ₀ s₁) t = γ₀ (t + s₁) := by
      intro t ht
      obtain ⟨a, b, hsub_r, h0_ab, ht_ab⟩ :=
        open_preconnected_Ioo_cover hopen1 hconn1 h0_mem1 ht
      refine ⟨(hcurve1.mono hsub_r).subset_maximalIntegralCurveInterval h0_ab (by simp) ht_ab, ?_⟩
      exact (hcurve1.mono hsub_r).eqOn_maximalIntegralCurve hv h0_ab (by simp) ht_ab
    have hneg_s1 : -s₁ ∈ maximalIntegralCurveInterval v (γ₀ s₁) ∧
        maximalIntegralCurve v (γ₀ s₁) (-s₁) = x₀ := by
      obtain ⟨hm, he⟩ := hrel1 (-s₁) (by simpa using h0I)
      have he0 : maximalIntegralCurve v (γ₀ s₁) (-s₁) = γ₀ 0 := by simpa using he
      exact ⟨hm, he0.trans maximalIntegralCurve_zero⟩
    have hT₀_Iψ : T₀ ∈ maximalIntegralCurveInterval v (γ₀ s₁) ∧
        maximalIntegralCurve v (γ₀ s₁) T₀ = γ₀ s₁ := by
      obtain ⟨hm, he⟩ := hrel1 T₀ (by simpa [T₀, sub_add_cancel] using hs₂)
      exact ⟨hm, by simpa [T₀, sub_add_cancel, hsub12] using he⟩
    have hneg_s1' : -s₁ ∈ maximalIntegralCurveInterval v (maximalIntegralCurve v (γ₀ s₁) T₀) := by
      rw [hT₀_Iψ.2]
      exact hneg_s1.1
    have hstep_T₀ := hshift_mem (γ₀ s₁) T₀ hT₀_Iψ.1 (-s₁) hneg_s1'
    rw [hT₀_Iψ.2] at hstep_T₀
    have hstep_s1 := hshift_mem x₀ s₁ hs₁ (-s₁ + T₀) hstep_T₀.1
    have hT₀_I : T₀ ∈ I := by simpa [T₀] using hstep_s1.1
    have hγ₀_T₀ : γ₀ T₀ = x₀ := by
      have h1 : γ₀ T₀ = maximalIntegralCurve v (γ₀ s₁) (-s₁ + T₀) := by simpa [T₀] using hstep_s1.2
      exact h1.trans (hstep_T₀.2.trans hneg_s1.2)
    exact hno_period T₀ hT₀ hT₀_I (congrArg Subtype.val hγ₀_T₀)
  intro s₁ hs₁ s₂ hs₂ hEq
  rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
  · exact absurd (hlt_absurd s₁ s₂ hs₁ hs₂ hlt hEq) id
  · rfl
  · exact absurd (hlt_absurd s₂ s₁ hs₂ hs₁ hgt hEq.symm) id

/-- **Regular level curve trajectory through a regular point.** Let
`f : (Fin n → ℝ) × ℝ → (Fin n → ℝ)` be smooth on an open set `U` with `0` a regular value of `f` on
`U`. Suppose `(y₀, 1) ∈ U` satisfies `f (y₀, 1) = 0`, `fderiv ℝ (fun y ↦ f (y, 1)) y₀` is
bijective, and `(y₀, 1)` is the unique zero of `f` in `U ∩ {p | p.2 = 1}`. Then there exist a
maximal forward existence time `sMax : WithTop ℝ` with `0 < sMax` and a curve
`γ : ℝ → (Fin n → ℝ) × ℝ` such that:
1. `γ 0 = (y₀, 1)`;
2. for every `s : ℝ` with `0 ≤ s` and `(s : WithTop ℝ) < sMax`, `γ s ∈ U`, `f (γ s) = 0`,
   `HasDerivAt γ (cofactorTangentField f (y₀, 1) (γ s)) s`, and `deriv γ s` has Euclidean norm `1`;
3. `(deriv γ 0).2 < 0`;
4. `γ` is injective on `{s : ℝ | 0 ≤ s ∧ (s : WithTop ℝ) < sMax}`;
5. if `sMax = (b : WithTop ℝ)` for some `b : ℝ`, then `0 < b` and `γ` has no cluster point in `U`
   as `s → 𝓝[<] b`. -/
theorem exists_smoothCurve_through_regularPoint {n : ℕ}
    {U : Set ((Fin n → ℝ) × ℝ)} (hU : IsOpen U)
    {f : (Fin n → ℝ) × ℝ → (Fin n → ℝ)} (hf : ContDiffOn ℝ ⊤ f U)
    {y₀ : Fin n → ℝ} (hy₀U : (y₀, 1) ∈ U) (hy₀f : f (y₀, 1) = 0)
    (hreg : ∀ p ∈ U, f p = 0 → Function.Surjective (fderiv ℝ f p))
    (hbij : Function.Bijective (fderiv ℝ (fun y ↦ f (y, 1)) y₀))
    (huniq : ∀ p ∈ U, f p = 0 → p.2 = 1 → p = (y₀, 1)) :
    ∃ (sMax : WithTop ℝ) (γ : ℝ → (Fin n → ℝ) × ℝ),
      0 < sMax ∧
      γ 0 = (y₀, 1) ∧
      (∀ s : ℝ, 0 ≤ s → (s : WithTop ℝ) < sMax →
        γ s ∈ U ∧ f (γ s) = 0 ∧
        HasDerivAt γ (cofactorTangentField f (y₀, 1) (γ s)) s ∧
        Real.sqrt ((∑ i : Fin n, ((deriv γ s).1 i) ^ 2) + (deriv γ s).2 ^ 2) = 1) ∧
      (deriv γ 0).2 < 0 ∧
      Set.InjOn γ {s : ℝ | 0 ≤ s ∧ (s : WithTop ℝ) < sMax} ∧
      (∀ b : ℝ, sMax = (b : WithTop ℝ) →
        0 < b ∧ ∀ p ∈ U, ¬ MapClusterPt p (𝓝[<] b) γ) := by
  let U₀ := {p ∈ U | Function.Surjective (fderiv ℝ f p)}
  let M₀ : TopologicalSpace.Opens ((Fin n → ℝ) × ℝ) := ⟨U₀, isOpen_surjective_fderiv hU hf⟩
  let v : (x : M₀) → TangentSpace 𝓘(ℝ, (Fin n → ℝ) × ℝ) x :=
    fun x ↦ cofactorTangentField f (y₀, 1) x.val
  let x₀ : M₀ := ⟨(y₀, 1), ⟨hy₀U, hreg (y₀, 1) hy₀U hy₀f⟩⟩
  have hT_smooth : ContDiffOn ℝ ⊤ (cofactorTangentField f (y₀, 1)) M₀ :=
    contDiffOn_cofactorTangentField M₀.is_open' (hf.mono fun _ hp ↦ hp.1) (fun _ hp ↦ hp.2) (y₀, 1)
  have hv := cmdiff_tangentSection_opens M₀ hT_smooth
  let I := maximalIntegralCurveInterval v x₀
  let γ₀ := maximalIntegralCurve v x₀
  let γ : ℝ → (Fin n → ℝ) × ℝ := fun s ↦ (γ₀ s).val
  have hI_open : IsOpen I := isOpen_maximalIntegralCurveInterval
  have hI_conn : IsPreconnected I := isPreconnected_maximalIntegralCurveInterval
  have h0I : (0 : ℝ) ∈ I := zero_mem_maximalIntegralCurveInterval hv.contMDiffAt
  have hγ0 : γ 0 = (y₀, 1) := by simp [γ, γ₀, maximalIntegralCurve_zero, x₀]
  have hγ_deriv : ∀ s ∈ I, HasDerivAt γ (cofactorTangentField f (y₀, 1) (γ s)) s :=
    fun s hs ↦ hasDerivAt_of_isMIntegralCurveOn_opens hI_open
      (isMIntegralCurveOn_maximalIntegralCurve hv) hs
  have hγf : ∀ s ∈ I, f (γ s) = 0 := by
    refine f_eq_zero_along_curve hU hf hI_open hI_conn h0I ?_ (fun s _ ↦ (γ₀ s).property.1) ?_
    · rw [hγ0]; exact hy₀f
    · intro s hs; rw [hγ0]; exact hγ_deriv s hs
  have hinj : Set.InjOn γ I :=
    injOn_maximalCurve_of_unique_initial hU hf hy₀U hy₀f hreg hbij huniq
  have hderiv0_neg : (deriv γ 0).2 < 0 := by
    have hd0 := hγ_deriv 0 h0I
    rw [hd0.deriv, hγ0]
    exact cofactorTangentField_snd_neg
      ((hf.differentiableOn WithTop.top_ne_zero).differentiableAt (hU.mem_nhds hy₀U)) hbij
  have hstep_props : ∀ s ∈ I,
      γ s ∈ U ∧ f (γ s) = 0 ∧
      HasDerivAt γ (cofactorTangentField f (y₀, 1) (γ s)) s ∧
      Real.sqrt ((∑ i : Fin n, ((deriv γ s).1 i) ^ 2) + (deriv γ s).2 ^ 2) = 1 := by
    intro s hs
    have hd := hγ_deriv s hs
    refine ⟨(γ₀ s).property.1, hγf s hs, hd, ?_⟩
    rw [hd.deriv]
    exact euclideanNorm_cofactorTangentField (γ₀ s).property.2
  by_cases hbdd : BddAbove I
  · let b := sSup I
    have hb_lub : IsLUB I b := isLUB_csSup ⟨0, h0I⟩ hbdd
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.1 hI_open 0 h0I
    have hb_pos : 0 < b := by
      have hmem_half : ε / 2 ∈ I := by
        refine hε_sub ?_
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε_pos)]
        exact half_lt_self hε_pos
      exact lt_of_lt_of_le (half_pos hε_pos) (hb_lub.1 hmem_half)
    have hIco_sub : Ico 0 b ⊆ I := by
      intro s hs
      obtain ⟨t, htI, hst⟩ := exists_lt_of_lt_csSup ⟨0, h0I⟩ hs.2
      exact ordConnected_maximalIntegralCurveInterval.out h0I htI ⟨hs.1, hst.le⟩
    refine ⟨(b : WithTop ℝ), γ, WithTop.coe_pos.2 hb_pos, hγ0, ?_, hderiv0_neg, ?_, ?_⟩
    · intro s hs0 hsb
      exact hstep_props s (hIco_sub ⟨hs0, WithTop.coe_lt_coe.1 hsb⟩)
    · refine Set.InjOn.mono (s₁ := {s : ℝ | 0 ≤ s ∧ (s : WithTop ℝ) < (b : WithTop ℝ)})
        (s₂ := I) (fun s hs ↦ hIco_sub ⟨hs.1, WithTop.coe_lt_coe.1 hs.2⟩) hinj
    · intro b' hb'
      obtain rfl : b = b' := WithTop.coe_inj.1 hb'
      refine ⟨hb_pos, fun p hpU hcl ↦ ?_⟩
      have hf_ev : (f ∘ γ) =ᶠ[𝓝[<] b] fun _ ↦ (0 : Fin n → ℝ) := by
        filter_upwards [Ico_mem_nhdsLT hb_pos] with s hs
        exact hγf s (hIco_sub hs)
      have hf_cont : ContinuousAt f p := hf.continuousOn.continuousAt (hU.mem_nhds hpU)
      have hcl_f : MapClusterPt (f p) (𝓝[<] b) (f ∘ γ) := hf_cont.mapClusterPt hcl
      have hne : NeBot (𝓝[<] b) := nhdsLT_neBot b
      have hmap_eq : Filter.map (f ∘ γ) (𝓝[<] b) = pure (0 : Fin n → ℝ) :=
        (Filter.map_congr hf_ev).trans Filter.map_const
      rw [MapClusterPt, hmap_eq, ← principal_singleton] at hcl_f
      have hfp : f p = 0 :=
        mem_singleton_iff.1
          ((isClosed_singleton (x := (0 : Fin n → ℝ))).closure_eq ▸
            mem_closure_iff_clusterPt.2 hcl_f)
      let xp : M₀ := ⟨p, ⟨hpU, hreg p hpU hfp⟩⟩
      have hcl' : MapClusterPt (Subtype.val xp) (𝓝[<] b) (Subtype.val ∘ γ₀) := hcl
      have hcl_M₀ : MapClusterPt xp (𝓝[<] b) γ₀ :=
        Topology.IsEmbedding.subtypeVal.isInducing.mapClusterPt_iff.1 hcl'
      exact not_mapClusterPt_nhdsLT_maximalIntegralCurve hv hb_lub xp hcl_M₀
  · have hIci_sub : Ici (0 : ℝ) ⊆ I := by
      intro s hs
      obtain ⟨t, htI, hst⟩ := not_bddAbove_iff.1 hbdd s
      exact ordConnected_maximalIntegralCurveInterval.out h0I htI ⟨hs, hst.le⟩
    refine ⟨⊤, γ, WithTop.coe_lt_top 0, hγ0, ?_, hderiv0_neg, ?_, ?_⟩
    · intro s hs0 _
      exact hstep_props s (hIci_sub hs0)
    · exact Set.InjOn.mono (s₁ := {s : ℝ | 0 ≤ s ∧ (s : WithTop ℝ) < ⊤}) (s₂ := I)
        (fun s hs ↦ hIci_sub hs.1) hinj
    · intro b hb
      exact absurd hb (WithTop.coe_ne_top).symm

/-- **Finite arc-length regular level curve trajectory on a bounded open domain.** Under the
hypotheses of `Manifold.exists_smoothCurve_through_regularPoint`, if `U` is bounded and `f` extends
smoothly to an open neighborhood `W` of `closure U` on which `0` remains a regular value, then the
maximal forward existence time `sMax` is finite (`0 < sMax`), the unit-speed trajectory `γ` maps
`[0, sMax)` injectively into `U ∩ f ⁻¹' {0}`, and `γ` accumulates at `frontier U` as `s → sMax⁻`. -/
theorem exists_finite_smoothCurve_through_regularPoint {n : ℕ}
    {U W : Set ((Fin n → ℝ) × ℝ)} (hU : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hW : IsOpen W) (hUW : closure U ⊆ W)
    {f : (Fin n → ℝ) × ℝ → (Fin n → ℝ)} (hf : ContDiffOn ℝ ⊤ f W)
    {y₀ : Fin n → ℝ} (hy₀U : (y₀, 1) ∈ U) (hy₀f : f (y₀, 1) = 0)
    (hreg : ∀ p ∈ W, f p = 0 → Function.Surjective (fderiv ℝ f p))
    (hbij : Function.Bijective (fderiv ℝ (fun y ↦ f (y, 1)) y₀))
    (huniq : ∀ p ∈ U, f p = 0 → p.2 = 1 → p = (y₀, 1)) :
    ∃ (sMax : ℝ) (γ : ℝ → (Fin n → ℝ) × ℝ),
      0 < sMax ∧
      γ 0 = (y₀, 1) ∧
      (∀ s ∈ Set.Ico 0 sMax,
        γ s ∈ U ∧ f (γ s) = 0 ∧
        HasDerivAt γ (cofactorTangentField f (y₀, 1) (γ s)) s ∧
        Real.sqrt ((∑ i : Fin n, ((deriv γ s).1 i) ^ 2) + (deriv γ s).2 ^ 2) = 1) ∧
      (deriv γ 0).2 < 0 ∧
      Set.InjOn γ (Set.Ico 0 sMax) ∧
      (∃ p ∈ frontier U, MapClusterPt p (𝓝[<] sMax) γ) := by
  obtain ⟨sMaxTop, γ, hsMax_pos, hγ0, hγ_props, hderiv0, hinj, hfin⟩ :=
    exists_smoothCurve_through_regularPoint hU (hf.mono (subset_closure.trans hUW)) hy₀U hy₀f
      (fun p hpU hfp ↦ hreg p (hUW (subset_closure hpU)) hfp) hbij huniq
  have hcomp_clo : IsCompact (closure U) := hU_bdd.isCompact_closure
  have hnot_top : sMaxTop ≠ ⊤ := by
    intro htop
    have hlt_top : ∀ s : ℝ, (s : WithTop ℝ) < sMaxTop := fun s ↦ by
      rw [htop]; exact WithTop.coe_lt_top s
    have hIci_props : ∀ s : ℝ, 0 ≤ s →
        γ s ∈ U ∧ f (γ s) = 0 ∧
        HasDerivAt γ (cofactorTangentField f (y₀, 1) (γ s)) s := by
      intro s hs
      obtain ⟨h1, h2, h3, _⟩ := hγ_props s hs (hlt_top s)
      exact ⟨h1, h2, h3⟩
    have hinj_Ici : Set.InjOn γ (Ici 0) :=
      Set.InjOn.mono (s₁ := Ici 0) (s₂ := {s : ℝ | 0 ≤ s ∧ (s : WithTop ℝ) < sMaxTop})
        (fun s hs ↦ ⟨hs, hlt_top s⟩) hinj
    obtain ⟨pstar, hpstar_clo, φ, hφ_mono, hφ_lim'⟩ :=
      hcomp_clo.tendsto_subseq (fun k : ℕ ↦ subset_closure (hIci_props k (Nat.cast_nonneg k)).1)
    have hpstar_W : pstar ∈ W := hUW hpstar_clo
    have hfpstar : f pstar = 0 := by
      have hf_cont : ContinuousAt f pstar := hf.continuousOn.continuousAt (hW.mem_nhds hpstar_W)
      have hlim0 : Tendsto (fun k : ℕ ↦ f (γ (φ k))) atTop (𝓝 (f pstar)) :=
        hf_cont.tendsto.comp hφ_lim'
      have heq0 : (fun k : ℕ ↦ f (γ (φ k))) = fun _ ↦ (0 : Fin n → ℝ) :=
        funext fun k ↦ (hIci_props (φ k) (Nat.cast_nonneg _)).2.1
      rw [heq0] at hlim0
      exact (tendsto_const_nhds_iff.1 hlim0).symm
    have hsurj_star : Function.Surjective (fderiv ℝ f pstar) := hreg pstar hpstar_W hfpstar
    set Tstar := cofactorTangentField f (y₀, 1) pstar
    let L : ((Fin n → ℝ) × ℝ) →L[ℝ] ℝ :=
      (∑ i : Fin n, Tstar.1 i • ((ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ))) +
        Tstar.2 • (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ)
    have hL_apply : ∀ v : (Fin n → ℝ) × ℝ,
        L v = (∑ i : Fin n, Tstar.1 i * v.1 i) + Tstar.2 * v.2 := by
      intro v; simp [L, sum_apply, smul_eq_mul]
    have hTstar_ne : Tstar ≠ 0 := by
      dsimp only [Tstar, cofactorTangentField]
      have hraw_ne := rawCofactorField_ne_zero_of_surjective (p₀ := (y₀, 1)) hsurj_star
      have hr_pos : 0 < Real.sqrt (eucNormSq (rawCofactorField f (y₀, 1) pstar)) :=
        Real.sqrt_pos.2 (lt_of_le_of_ne (eucNormSq_nonneg _)
          (Ne.symm ((eucNormSq_eq_zero_iff _).not.2 hraw_ne)))
      exact smul_ne_zero (inv_ne_zero hr_pos.ne') hraw_ne
    have hLTstar_pos : 0 < L Tstar := by
      rw [hL_apply]
      have hnonneg : 0 ≤ (∑ i : Fin n, Tstar.1 i * Tstar.1 i) + Tstar.2 * Tstar.2 :=
        add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _) (mul_self_nonneg _)
      refine lt_of_le_of_ne hnonneg (Ne.symm fun h0 ↦ hTstar_ne ?_)
      have hsum0 : ∑ i : Fin n, Tstar.1 i * Tstar.1 i = 0 :=
        le_antisymm (by linarith [mul_self_nonneg Tstar.2])
          (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
      have hsnd0 : Tstar.2 = 0 := by
        have hsum_nn : 0 ≤ ∑ i : Fin n, Tstar.1 i * Tstar.1 i :=
          Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
        exact mul_self_eq_zero.1 (by linarith)
      ext i
      · have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (Tstar.1 j)).1
          hsum0 i (Finset.mem_univ i)
        exact mul_self_eq_zero.1 hi
      · exact hsnd0
    let DΦ : ((Fin n → ℝ) × ℝ) →L[ℝ] (Fin n → ℝ) × ℝ := (fderiv ℝ f pstar).prod L
    have hDΦ_inj : Function.Injective DΦ.toLinearMap := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker] at hv
      have hfv : fderiv ℝ f pstar v = 0 := congrArg Prod.fst hv
      have hLv : L v = 0 := congrArg Prod.snd hv
      have hker_eq : Submodule.span ℝ ({Tstar} : Set ((Fin n → ℝ) × ℝ)) =
          LinearMap.ker (fderiv ℝ f pstar).toLinearMap := by
        refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
        · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
          exact fderiv_cofactorTangentField f (y₀, 1) pstar
        · rw [finrank_span_singleton hTstar_ne]
          have hrk := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ f pstar).toLinearMap
          have hrg : LinearMap.range (fderiv ℝ f pstar).toLinearMap = ⊤ :=
            LinearMap.range_eq_top.2 hsurj_star
          rw [hrg, finrank_top, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin,
            Module.finrank_self] at hrk
          omega
      have hv_span : v ∈ Submodule.span ℝ ({Tstar} : Set ((Fin n → ℝ) × ℝ)) := by
        rw [hker_eq, LinearMap.mem_ker]; exact hfv
      rw [Submodule.mem_span_singleton] at hv_span
      obtain ⟨c, rfl⟩ := hv_span
      rw [map_smul, smul_eq_mul, mul_eq_zero] at hLv
      rcases hLv with rfl | h0
      · simp
      · exact absurd h0 hLTstar_pos.ne'
    have hDΦ_bij : Function.Bijective DΦ.toLinearMap :=
      ⟨hDΦ_inj, LinearMap.injective_iff_surjective.1 hDΦ_inj⟩
    let DΦ_equiv : ((Fin n → ℝ) × ℝ) ≃L[ℝ] (Fin n → ℝ) × ℝ :=
      (LinearEquiv.ofBijective DΦ.toLinearMap hDΦ_bij).toContinuousLinearEquiv
    let Φ : ((Fin n → ℝ) × ℝ) → (Fin n → ℝ) × ℝ := fun p ↦ (f p, L (p - pstar))
    have hΦ_strict :
        HasStrictFDerivAt Φ (DΦ_equiv : ((Fin n → ℝ) × ℝ) →L[ℝ] (Fin n → ℝ) × ℝ) pstar := by
      have hf_strict : HasStrictFDerivAt f (fderiv ℝ f pstar) pstar :=
        (hf.contDiffAt (hW.mem_nhds hpstar_W)).hasStrictFDerivAt
          ((hf.differentiableOn WithTop.top_ne_zero).differentiableAt
            (hW.mem_nhds hpstar_W)).hasFDerivAt WithTop.top_ne_zero
      have hL_strict : HasStrictFDerivAt (fun p ↦ L (p - pstar)) L pstar := by
        simpa using L.hasStrictFDerivAt.comp pstar ((hasStrictFDerivAt_id pstar).sub_const pstar)
      exact hf_strict.prodMk hL_strict
    let Φ_homeo := hΦ_strict.toOpenPartialHomeomorph Φ
    have hpstar_src : pstar ∈ Φ_homeo.source := hΦ_strict.mem_toOpenPartialHomeomorph_source
    have hW0_open : IsOpen {p ∈ W | Function.Surjective (fderiv ℝ f p)} :=
      isOpen_surjective_fderiv hW hf
    have hLT_cont : ContinuousAt (fun p ↦ L (cofactorTangentField f (y₀, 1) p)) pstar :=
      L.continuous.continuousAt.comp
        ((contDiffOn_cofactorTangentField hW0_open (hf.mono fun _ hp ↦ hp.1)
          (fun _ hp ↦ hp.2) (y₀, 1)).continuousOn.continuousAt
          (hW0_open.mem_nhds ⟨hpstar_W, hsurj_star⟩))
    have hball_mem : ∀ᶠ p in 𝓝 pstar,
        p ∈ Φ_homeo.source ∧ L Tstar / 2 < L (cofactorTangentField f (y₀, 1) p) :=
      Filter.Eventually.and (Φ_homeo.open_source.mem_nhds hpstar_src)
        (hLT_cont (Ioi_mem_nhds (half_lt_self hLTstar_pos)))
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.1 hball_mem
    set δL := (L Tstar / 2) * (r / 2)
    have hδL_pos : 0 < δL := mul_pos (half_pos hLTstar_pos) (half_pos hr_pos)
    set r₀ := min (r / 4) (δL / (4 * (‖L‖ + 1)))
    have hr₀_pos : 0 < r₀ := lt_min (by linarith) (div_pos hδL_pos (by positivity))
    have hseg : ∀ t₀ : ℝ, 0 ≤ t₀ → (∀ s ∈ Icc t₀ (t₀ + r / 2), dist (γ s) pstar < r) →
        (∀ s ∈ Icc t₀ (t₀ + r / 2), γ s ∈ Φ_homeo.source) ∧
        δL ≤ L (γ (t₀ + r / 2) - pstar) - L (γ t₀ - pstar) := by
      intro t₀ ht₀ hball_seg
      refine ⟨fun s hs ↦ (hr_sub (hball_seg s hs)).1, ?_⟩
      let g : ℝ → ℝ := fun s ↦ L (γ s - pstar)
      have hg_deriv : ∀ s ∈ Icc t₀ (t₀ + r / 2),
          HasDerivAt g (L (cofactorTangentField f (y₀, 1) (γ s))) s :=
        fun s hs ↦ L.hasFDerivAt.comp_hasDerivAt s
          ((hIci_props s (le_trans ht₀ hs.1)).2.2.sub_const pstar)
      obtain ⟨c, hc_mem, hc_slope⟩ := exists_hasDerivAt_eq_slope g
        (fun s ↦ L (cofactorTangentField f (y₀, 1) (γ s))) (by linarith : t₀ < t₀ + r / 2)
        (fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ hg_deriv s (Ioo_subset_Icc_self hs))
      have hc_gt : L Tstar / 2 < L (cofactorTangentField f (y₀, 1) (γ c)) :=
        (hr_sub (hball_seg c (Ioo_subset_Icc_self hc_mem))).2
      rw [hc_slope, add_sub_cancel_left, lt_div_iff₀ (half_pos hr_pos)] at hc_gt
      exact hc_gt.le
    have hev_ball : ∀ᶠ k : ℕ in atTop, γ (φ k) ∈ Metric.ball pstar r₀ :=
      hφ_lim'.eventually (Metric.ball_mem_nhds pstar hr₀_pos)
    rw [Filter.eventually_atTop] at hev_ball
    obtain ⟨N₁, hN₁⟩ := hev_ball
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((φ N₁ : ℝ) + r / 2)
    let k₁ := N₁
    let k₂ := max (N₁ + 1) N₂
    have hk₁_ball : γ (φ k₁) ∈ Metric.ball pstar r₀ := hN₁ k₁ le_rfl
    have hk₂_ball : γ (φ k₂) ∈ Metric.ball pstar r₀ :=
      hN₁ k₂ (le_trans (Nat.le_succ N₁) (le_max_left _ _))
    have hk₁_lt_k₂ : (φ k₁ : ℝ) + r / 2 < (φ k₂ : ℝ) := by
      have hle : N₂ ≤ φ k₂ := le_trans (le_max_right _ _) (hφ_mono.id_le k₂)
      exact lt_of_lt_of_le hN₂ (Nat.cast_le.2 hle)
    have hL_bound : ∀ p ∈ Metric.ball pstar r₀, |L (p - pstar)| < δL / 4 := by
      intro p hp
      have hdist : ‖p - pstar‖ < r₀ := by simpa [dist_eq_norm] using Metric.mem_ball.1 hp
      have hle1 : |L (p - pstar)| ≤ ‖L‖ * ‖p - pstar‖ := L.le_opNorm (p - pstar)
      have hr₀_le : r₀ ≤ δL / (4 * (‖L‖ + 1)) := min_le_right _ _
      have hmul : ‖L‖ * ‖p - pstar‖ ≤ ‖L‖ * (δL / (4 * (‖L‖ + 1))) :=
        mul_le_mul_of_nonneg_left (le_trans hdist.le hr₀_le) (norm_nonneg L)
      have hlt2 : ‖L‖ * (δL / (4 * (‖L‖ + 1))) < δL / 4 := by
        rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [norm_nonneg L]
      exact lt_of_le_of_lt (le_trans hle1 hmul) hlt2
    have hk₁_L := abs_lt.1 (hL_bound (γ (φ k₁)) hk₁_ball)
    have hk₂_L := abs_lt.1 (hL_bound (γ (φ k₂)) hk₂_ball)
    have hk₁_r4 : γ (φ k₁) ∈ Metric.ball pstar (r / 4) :=
      Metric.ball_subset_ball (min_le_left _ _) hk₁_ball
    have hk₂_r4 : γ (φ k₂) ∈ Metric.ball pstar (r / 4) :=
      Metric.ball_subset_ball (min_le_left _ _) hk₂_ball
    have hball_of_anchor : ∀ t₀ t_anc : ℝ, 0 ≤ t₀ →
        t_anc ∈ Icc t₀ (t₀ + r / 2) → γ t_anc ∈ Metric.ball pstar (r / 4) →
        ∀ s ∈ Icc t₀ (t₀ + r / 2), dist (γ s) pstar < r := by
      intro t₀ t_anc ht₀ hanc hanc_ball s hs
      have hlip := (convex_Icc t₀ (t₀ + r / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u (hu : u ∈ Icc t₀ (t₀ + r / 2)) ↦
          (hIci_props u (le_trans ht₀ hu.1)).2.2.hasDerivWithinAt)
        (fun u _ ↦ norm_cofactorTangentField_le_one f (y₀, 1) (γ u))
        hanc hs
      have hdist_anc : dist (γ s) (γ t_anc) ≤ r / 2 := by
        rw [dist_eq_norm]
        rw [one_mul, Real.norm_eq_abs] at hlip
        have habs : |s - t_anc| ≤ r / 2 :=
          abs_le.2 ⟨by linarith [hs.1, hanc.2], by linarith [hs.2, hanc.1]⟩
        linarith
      have h2 : dist (γ t_anc) pstar < r / 4 := Metric.mem_ball.1 hanc_ball
      linarith [dist_triangle (γ s) (γ t_anc) pstar]
    by_cases hcmp : L (γ (φ k₁) - pstar) ≤ L (γ (φ k₂) - pstar)
    · have hball1 := hball_of_anchor (φ k₁) (φ k₁) (Nat.cast_nonneg _)
        (left_mem_Icc.2 (by linarith)) hk₁_r4
      obtain ⟨hsrc1, hgain1⟩ := hseg (φ k₁) (Nat.cast_nonneg _) hball1
      have hcont1 : ContinuousOn (fun s ↦ L (γ s - pstar)) (Icc (φ k₁ : ℝ) ((φ k₁ : ℝ) + r / 2)) :=
        fun s hs ↦ (L.continuous.continuousAt.comp
          ((hIci_props s (le_trans (Nat.cast_nonneg _) hs.1)).2.2.continuousAt.sub
            continuousAt_const)).continuousWithinAt
      obtain ⟨sstar, hsstar_mem, hsstar_eq⟩ := intermediate_value_Icc
        (by linarith : (φ k₁ : ℝ) ≤ (φ k₁ : ℝ) + r / 2) hcont1
        ⟨hcmp, by linarith [hk₁_L.1, hk₂_L.2, hgain1]⟩
      have hΦ_eq : Φ (γ sstar) = Φ (γ (φ k₂)) :=
        Prod.ext ((hIci_props sstar (le_trans (Nat.cast_nonneg _) hsstar_mem.1)).2.1.trans
          (hIci_props (φ k₂) (Nat.cast_nonneg _)).2.1.symm) hsstar_eq
      have hγ_eq : γ sstar = γ (φ k₂) :=
        Φ_homeo.injOn (hsrc1 sstar hsstar_mem)
          (hr_sub (lt_trans (Metric.mem_ball.1 hk₂_r4) (by linarith))).1 hΦ_eq
      have hs_eq : sstar = (φ k₂ : ℝ) :=
        hinj_Ici (le_trans (Nat.cast_nonneg _) hsstar_mem.1) (Nat.cast_nonneg _) hγ_eq
      linarith [hsstar_mem.2]
    · push Not at hcmp
      have hball2 := hball_of_anchor (φ k₂) (φ k₂) (Nat.cast_nonneg _)
        (left_mem_Icc.2 (by linarith)) hk₂_r4
      obtain ⟨hsrc2, hgain2⟩ := hseg (φ k₂) (Nat.cast_nonneg _) hball2
      have hcont2 : ContinuousOn (fun s ↦ L (γ s - pstar)) (Icc (φ k₂ : ℝ) ((φ k₂ : ℝ) + r / 2)) :=
        fun s hs ↦ (L.continuous.continuousAt.comp
          ((hIci_props s (le_trans (Nat.cast_nonneg _) hs.1)).2.2.continuousAt.sub
            continuousAt_const)).continuousWithinAt
      obtain ⟨sstar, hsstar_mem, hsstar_eq⟩ := intermediate_value_Icc
        (by linarith : (φ k₂ : ℝ) ≤ (φ k₂ : ℝ) + r / 2) hcont2
        ⟨hcmp.le, by linarith [hk₁_L.2, hk₂_L.1, hgain2]⟩
      have hΦ_eq : Φ (γ sstar) = Φ (γ (φ k₁)) :=
        Prod.ext ((hIci_props sstar (le_trans (Nat.cast_nonneg _) hsstar_mem.1)).2.1.trans
          (hIci_props (φ k₁) (Nat.cast_nonneg _)).2.1.symm) hsstar_eq
      have hγ_eq : γ sstar = γ (φ k₁) :=
        Φ_homeo.injOn (hsrc2 sstar hsstar_mem)
          (hr_sub (lt_trans (Metric.mem_ball.1 hk₁_r4) (by linarith))).1 hΦ_eq
      have hs_eq : sstar = (φ k₁ : ℝ) :=
        hinj_Ici (le_trans (Nat.cast_nonneg _) hsstar_mem.1) (Nat.cast_nonneg _) hγ_eq
      linarith [hsstar_mem.1]
  cases sMaxTop with
  | top => exact absurd rfl hnot_top
  | coe sMax =>
    obtain ⟨hsMax_b, hno_cl⟩ := hfin sMax rfl
    have hcoe_lt : ∀ s ∈ Ico 0 sMax, (s : WithTop ℝ) < (sMax : WithTop ℝ) :=
      fun _ hs ↦ WithTop.coe_lt_coe.2 hs.2
    refine ⟨sMax, γ, WithTop.coe_pos.1 hsMax_pos, hγ0, ?_, hderiv0, ?_, ?_⟩
    · intro s hs
      exact hγ_props s hs.1 (hcoe_lt s hs)
    · exact Set.InjOn.mono (s₁ := Ico 0 sMax)
        (s₂ := {s : ℝ | 0 ≤ s ∧ (s : WithTop ℝ) < (sMax : WithTop ℝ)})
        (fun s hs ↦ ⟨hs.1, WithTop.coe_lt_coe.2 hs.2⟩) hinj
    · have hmaps : MapsTo γ (Ico 0 sMax) (closure U) :=
        fun s hs ↦ subset_closure (hγ_props s hs.1 (hcoe_lt s hs)).1
      have hfreq : ∃ᶠ s in 𝓝[<] sMax, γ s ∈ closure U :=
        Filter.Eventually.frequently (by
          filter_upwards [Ico_mem_nhdsLT hsMax_b] with s hs; exact hmaps hs)
      obtain ⟨p, hp_clo, hp_cl⟩ := hcomp_clo.exists_mapClusterPt_of_frequently hfreq
      exact ⟨p, ⟨hp_clo, fun hpU ↦ hno_cl p (interior_subset hpU) hp_cl⟩, hp_cl⟩

end RegularLevelTrajectories

end Manifold
