/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.WeylCayley

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
public import TauCeti.RepresentationTheory.Compact.Haar

/-!
# GOE Weyl Integration Formula and Eigenvalue Density

Establishes the exact Weyl integration formula for `GOE(N)` under standard Lean axioms:
1. The real symmetric eigenvalue map `c ↦ realIncreasingEigenvalues (realSymOfCoord c)` is
   continuous and its colliding-eigenvalue locus has Lebesgue and `goeCoordMeasure N` measure zero
   via the characteristic-polynomial discriminant resultant.
2. Every real symmetric matrix is orthogonally diagonalized into `realIncreasingEigenvalues`, and
   the Cayley Weyl chart images cover each simple-spectrum matrix with constant Haar multiplicity
   `2^N * haarProb (cayleyNbhd N)` in `O(N)`.
3. Combining Tonelli's theorem with the factored Jacobian determinant from `WeylCayley` yields
   `goeEigenvalueMeasure N`, finiteness and positivity of `goePartitionFn N`, and exact pushforward
   identities from `goeCoordMeasure N` and `Measure.pi (goeEntryMeasure N)`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Matrix Polynomial

namespace ProbabilityTheory

/-! ### Continuity of `realIncreasingEigenvalues` and discriminant zero-locus -/

/-- Continuity of `c ↦ realSymOfCoord c` from symmetric coordinates to real matrices. -/
theorem continuous_realSymOfCoord (N : ℕ) :
    Continuous (realSymOfCoord (N := N)) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have hfun : (fun c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) ↦
      realSymOfCoord c i j) =
      if hij : i = j then fun c ↦ c.1 i
      else if hlt : i < j then fun c ↦ c.2 ⟨(i, j), hlt⟩
      else fun c ↦ c.2 ⟨(j, i), lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij)⟩ := by
    funext c
    rw [realSymOfCoord_def, Matrix.of_apply]
    split_ifs <;> rfl
  rw [hfun]
  split_ifs
  · exact (continuous_apply i).comp continuous_fst
  · exact (continuous_apply _).comp continuous_snd
  · exact (continuous_apply _).comp continuous_snd

/-- Continuity of the nondecreasing eigenvalue map on symmetric coordinates. -/
theorem continuous_realIncreasingEigenvalues (N : ℕ) :
    Continuous (fun c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) ↦
      realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c)) := by
  have hsub :
      Continuous (fun c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) ↦
        (⟨realSymOfCoord c, isHermitian_realSymOfCoord c⟩ :
          {A : Matrix (Fin N) (Fin N) ℝ // A.IsHermitian})) :=
    (continuous_realSymOfCoord N).subtype_mk _
  refine continuous_pi fun i ↦ ?_
  have hfun : (fun c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) ↦
      realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c) i) =
      (fun μ : Fin (Fintype.card (Fin N)) → ℝ ↦
        μ (i.rev.cast (Fintype.card_fin N).symm)) ∘
      (fun A : {A : Matrix (Fin N) (Fin N) ℝ // A.IsHermitian} ↦ A.property.eigenvalues₀) ∘
      (fun c ↦ ⟨realSymOfCoord c, isHermitian_realSymOfCoord c⟩) := by
    funext c
    rw [Function.comp_apply, Function.comp_apply, realIncreasingEigenvalues_def]
  rw [hfun]
  exact ((continuous_apply _).comp
    (Matrix.continuous_eigenvalues₀ (n := Fin N) (𝕜 := ℝ))).comp hsub

private def symCoordEquivSum (N : ℕ) :
    ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) ≃ᵐ
      (Fin N ⊕ {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) where
  toFun c := Sum.elim c.1 c.2
  invFun z := (fun i ↦ z (Sum.inl i), fun p ↦ z (Sum.inr p))
  left_inv c := Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl)
  right_inv z := funext fun α ↦ by cases α <;> rfl
  measurable_toFun := by
    refine measurable_pi_iff.mpr fun α ↦ ?_
    cases α with
    | inl i => exact (measurable_pi_apply i).comp measurable_fst
    | inr p => exact (measurable_pi_apply p).comp measurable_snd
  measurable_invFun :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Sum.inl i)).prodMk
      (measurable_pi_iff.mpr fun p ↦ measurable_pi_apply (Sum.inr p))

private lemma measurePreserving_symCoordEquivSum_volume (N : ℕ) :
    MeasurePreserving (symCoordEquivSum N) volume volume := by
  refine ⟨(symCoordEquivSum N).measurable, ?_⟩
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply (symCoordEquivSum N).measurable (MeasurableSet.univ_pi hs)]
  have hpre : symCoordEquivSum N ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun i : Fin N ↦ s (Sum.inl i)) ×ˢ
        (Set.univ.pi fun p : {ij : Fin N × Fin N // ij.1 < ij.2} ↦ s (Sum.inr p)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
      symCoordEquivSum, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    constructor
    · intro h
      exact ⟨fun i ↦ h (Sum.inl i), fun p ↦ h (Sum.inr p)⟩
    · rintro ⟨h1, h2⟩ α
      cases α with
      | inl i => exact h1 i
      | inr p => exact h2 p
  rw [hpre]
  change ((volume : Measure (Fin N → ℝ)).prod
      (volume : Measure ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ))) _ = _
  rw [Measure.prod_prod, volume_pi_pi, volume_pi_pi, Fintype.prod_sum_type]

private def symPolyMatrix (N : ℕ) :
    Matrix (Fin N) (Fin N) (MvPolynomial (Fin N ⊕ {ij : Fin N × Fin N // ij.1 < ij.2}) ℝ) :=
  Matrix.of fun i j ↦
    if hij : i = j then MvPolynomial.X (Sum.inl i)
    else if hlt : i < j then MvPolynomial.X (Sum.inr ⟨(i, j), hlt⟩)
    else MvPolynomial.X (Sum.inr ⟨(j, i), lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij)⟩)

private def symDiscPoly (N : ℕ) :
    MvPolynomial (Fin N ⊕ {ij : Fin N × Fin N // ij.1 < ij.2}) ℝ :=
  Polynomial.resultant (symPolyMatrix N).charpoly
    (Polynomial.derivative (symPolyMatrix N).charpoly) N (N - 1)

private lemma eval_symDiscPoly {N : ℕ}
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    MvPolynomial.eval (Sum.elim c.1 c.2) (symDiscPoly N) =
      ∏ i : Fin N, ∏ j ∈ Finset.univ.erase i,
        ((isHermitian_realSymOfCoord c).eigenvalues i -
          (isHermitian_realSymOfCoord c).eigenvalues j) := by
  set φ : MvPolynomial (Fin N ⊕ {ij : Fin N × Fin N // ij.1 < ij.2}) ℝ →+* ℝ :=
    MvPolynomial.eval (Sum.elim c.1 c.2)
  set A := realSymOfCoord c
  set hA := isHermitian_realSymOfCoord c
  have hmap : (symPolyMatrix N).map φ = A := by
    ext i j
    simp only [Matrix.map_apply, symPolyMatrix, Matrix.of_apply, A, realSymOfCoord_def]
    split_ifs <;> simp [φ]
  have hchar : (symPolyMatrix N).charpoly.map φ = A.charpoly := by
    rw [← Matrix.charpoly_map, hmap]
  have hdeg : A.charpoly.natDegree = N := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hdeg_deriv : (Polynomial.derivative A.charpoly).natDegree ≤ N - 1 := by
    calc (Polynomial.derivative A.charpoly).natDegree
        ≤ A.charpoly.natDegree - 1 := Polynomial.natDegree_derivative_le _
      _ = N - 1 := by rw [hdeg]
  have hres : φ (symDiscPoly N) =
      Polynomial.resultant A.charpoly (Polynomial.derivative A.charpoly)
        A.charpoly.natDegree (N - 1) := by
    rw [symDiscPoly, ← Polynomial.resultant_map_map, ← Polynomial.derivative_map, hchar, hdeg]
  rw [show MvPolynomial.eval (Sum.elim c.1 c.2) (symDiscPoly N) = φ (symDiscPoly N) from rfl,
    hres, Polynomial.resultant_eq_prod_eval _ _ _ hdeg_deriv hA.splits_charpoly,
    (Matrix.charpoly_monic A).leadingCoeff, one_pow, one_mul, hA.roots_charpoly_eq_eigenvalues]
  simp only [Multiset.map_map, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq]
  change ∏ i : Fin N, (Polynomial.derivative A.charpoly).eval (hA.eigenvalues i) = _
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [hA.charpoly_eq]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [Polynomial.derivative_prod_finset]
  change Polynomial.evalRingHom (hA.eigenvalues i) _ = _
  rw [map_sum, Finset.sum_eq_single i]
  · rw [map_mul, map_prod]
    simp only [Polynomial.coe_evalRingHom, Polynomial.derivative_X_sub_C, Polynomial.eval_one,
      mul_one, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  · intro a _ hai
    rw [map_mul, map_prod]
    simp only [Polynomial.coe_evalRingHom]
    have hi_mem : i ∈ Finset.univ.erase a :=
      Finset.mem_erase.mpr ⟨hai.symm, Finset.mem_univ i⟩
    have hzero : ∏ b ∈ Finset.univ.erase a,
        (Polynomial.X - Polynomial.C (hA.eigenvalues b)).eval (hA.eigenvalues i) = 0 :=
      Finset.prod_eq_zero hi_mem (by simp)
    rw [hzero, zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma realIncreasingEigenvalues_eq_eigenvalues_comp {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsHermitian) :
    ∃ e : Fin N ≃ Fin N,
      ∀ i : Fin N, realIncreasingEigenvalues A hA i = hA.eigenvalues (e i) := by
  let e : Fin N ≃ Fin N :=
    Fin.revPerm.trans
      ((Fin.castOrderIso (Fintype.card_fin N).symm).toEquiv.trans
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))))
  refine ⟨e, fun i ↦ ?_⟩
  rw [realIncreasingEigenvalues_def, Matrix.IsHermitian.eigenvalues]
  simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- The set of real symmetric matrices with repeated eigenvalues has Lebesgue measure zero. -/
theorem volume_realIncreasingEigenvalues_not_mem_chamber (N : ℕ) :
    volume {c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) |
      realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c) ∉
        dysonWeylChamber N} = 0 := by
  by_cases hN2 : 2 ≤ N
  · have hne : symDiscPoly N ≠ 0 := by
      intro h0
      let c₀ : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) :=
        (fun i : Fin N ↦ (i.val : ℝ), 0)
      have hev := eval_symDiscPoly c₀
      rw [h0, map_zero] at hev
      have hdiag : realSymOfCoord c₀ = Matrix.diagonal (fun i : Fin N ↦ (i.val : ℝ)) := by
        ext i j
        simp only [realSymOfCoord_def, Matrix.of_apply, Matrix.diagonal_apply, c₀, Pi.zero_apply]
        split_ifs with hij hlt
        · rfl
        · rfl
        · rfl
      have hmono : StrictMono (fun i : Fin N ↦ (i.val : ℝ)) :=
        fun _ _ h ↦ Nat.cast_lt.mpr h
      obtain ⟨e, he⟩ := realIncreasingEigenvalues_eq_eigenvalues_comp
        (realSymOfCoord c₀) (isHermitian_realSymOfCoord c₀)
      have hre : realIncreasingEigenvalues (realSymOfCoord c₀) (isHermitian_realSymOfCoord c₀) =
          fun i : Fin N ↦ (i.val : ℝ) := by
        have h1 :
            realIncreasingEigenvalues (realSymOfCoord c₀) (isHermitian_realSymOfCoord c₀) =
              realIncreasingEigenvalues (Matrix.diagonal (fun i : Fin N ↦ (i.val : ℝ)))
                (Matrix.isHermitian_diagonal _) := by
          congr 1
        rw [h1, realIncreasingEigenvalues_diagonal hmono.monotone]
      have hinj : Function.Injective (isHermitian_realSymOfCoord c₀).eigenvalues := by
        intro a b hab
        have ha : realIncreasingEigenvalues (realSymOfCoord c₀) (isHermitian_realSymOfCoord c₀)
            (e.symm a) = (isHermitian_realSymOfCoord c₀).eigenvalues a := by
          rw [he, Equiv.apply_symm_apply]
        have hb : realIncreasingEigenvalues (realSymOfCoord c₀) (isHermitian_realSymOfCoord c₀)
            (e.symm b) = (isHermitian_realSymOfCoord c₀).eigenvalues b := by
          rw [he, Equiv.apply_symm_apply]
        rw [hre] at ha hb
        have heq : e.symm a = e.symm b := hmono.injective (ha.trans (hab.trans hb.symm))
        exact e.symm.injective heq
      have hprod_ne : (∏ i : Fin N, ∏ j ∈ Finset.univ.erase i,
          ((isHermitian_realSymOfCoord c₀).eigenvalues i -
            (isHermitian_realSymOfCoord c₀).eigenvalues j)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦
          Finset.prod_ne_zero_iff.mpr fun j hj ↦
            sub_ne_zero.mpr (hinj.ne (Finset.ne_of_mem_erase hj).symm)
      exact hprod_ne hev.symm
    have hsub : {c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) |
        realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c) ∉
          dysonWeylChamber N} ⊆
        symCoordEquivSum N ⁻¹' {z | MvPolynomial.eval z (symDiscPoly N) = 0} := by
      intro c hc
      change MvPolynomial.eval (Sum.elim c.1 c.2) (symDiscPoly N) = 0
      rw [eval_symDiscPoly]
      have hnot : ¬ StrictMono
          (realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c)) :=
        fun h ↦ hc (mem_dysonWeylChamber_iff.mpr h)
      have hmono := monotone_realIncreasingEigenvalues (realSymOfCoord c)
        (isHermitian_realSymOfCoord c)
      rw [StrictMono] at hnot
      push Not at hnot
      obtain ⟨a, b, hab, hge⟩ := hnot
      have heq_ab : realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c) a =
          realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c) b :=
        le_antisymm (hmono hab.le) hge
      obtain ⟨e, he⟩ := realIncreasingEigenvalues_eq_eigenvalues_comp
        (realSymOfCoord c) (isHermitian_realSymOfCoord c)
      have hne_e : e b ≠ e a := e.injective.ne hab.ne'
      refine Finset.prod_eq_zero (Finset.mem_univ (e a)) ?_
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne_e, Finset.mem_univ (e b)⟩) ?_
      rw [← he a, ← he b, heq_ab, sub_self]
    refine measure_mono_null hsub ?_
    rw [(measurePreserving_symCoordEquivSum_volume N).measure_preimage_equiv]
    exact MvPolynomial.volume_setOfPred_eval_eq_zero (symDiscPoly N) hne
  · have hemp : {c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) |
        realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c) ∉
          dysonWeylChamber N} = ∅ := by
      ext c
      change (realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c) ∉
          dysonWeylChamber N) ↔ False
      simp only [iff_false, not_not, mem_dysonWeylChamber_iff]
      intro i j hij
      omega
    rw [hemp, measure_empty]

/-- Under `goeCoordMeasure N`, almost every matrix has strictly increasing eigenvalues. -/
theorem goeCoordMeasure_realIncreasingEigenvalues_not_mem_chamber {N : ℕ} (hN : 1 ≤ N) :
    goeCoordMeasure N {c |
      realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c) ∉
        dysonWeylChamber N} = 0 := by
  rw [goeCoordMeasure_eq_withDensity hN]
  exact withDensity_absolutelyContinuous _ _ (volume_realIncreasingEigenvalues_not_mem_chamber N)

/-! ### Orthogonal diagonalization and constant Haar fiber multiplicity -/

/-- Every real symmetric `N × N` matrix is orthogonally conjugate to the diagonal matrix of its
nondecreasing eigenvalues `realIncreasingEigenvalues A hA`. -/
theorem exists_orthogonal_diag_realIncreasingEigenvalues {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsHermitian) :
    ∃ V : Matrix.unitaryGroup (Fin N) ℝ,
      A = V.val * Matrix.diagonal (realIncreasingEigenvalues A hA) * V.valᵀ := by
  obtain ⟨e, he⟩ := realIncreasingEigenvalues_eq_eigenvalues_comp A hA
  let P : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i k ↦ if i = e k then 1 else 0
  have hP_mem : P ∈ Matrix.unitaryGroup (Fin N) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, P, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e.symm i)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : j ≠ i := Ne.symm hij
        simp [hij, hne]
    · intro k _ hk
      have hne : i ≠ e k := fun h ↦ hk (by rw [h, Equiv.symm_apply_apply])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  let Pu : Matrix.unitaryGroup (Fin N) ℝ := ⟨P, hP_mem⟩
  refine ⟨hA.eigenvectorUnitary * Pu, ?_⟩
  have hspec : A = hA.eigenvectorUnitary.val * Matrix.diagonal hA.eigenvalues *
      hA.eigenvectorUnitary.valᵀ := by
    have h := hA.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using h
  have hPdiag : P * Matrix.diagonal (realIncreasingEigenvalues A hA) * Pᵀ =
      Matrix.diagonal hA.eigenvalues := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, P, Matrix.of_apply,
      Matrix.diagonal_apply]
    rw [Finset.sum_eq_single (e.symm i)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, mul_one, he, Equiv.apply_symm_apply]
      · have hne : j ≠ i := Ne.symm hij
        simp [hij, hne]
    · intro k _ hk
      have hne : i ≠ e k := fun h ↦ hk (by rw [h, Equiv.symm_apply_apply])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  change A = (hA.eigenvectorUnitary.val * P) * Matrix.diagonal (realIncreasingEigenvalues A hA) *
      (hA.eigenvectorUnitary.val * P)ᵀ
  rw [Matrix.transpose_mul]
  calc A = hA.eigenvectorUnitary.val * Matrix.diagonal hA.eigenvalues *
            hA.eigenvectorUnitary.valᵀ := hspec
    _ = hA.eigenvectorUnitary.val * (P * Matrix.diagonal (realIncreasingEigenvalues A hA) * Pᵀ) *
          hA.eigenvectorUnitary.valᵀ := by rw [hPdiag]
    _ = (hA.eigenvectorUnitary.val * P) * Matrix.diagonal (realIncreasingEigenvalues A hA) *
          (Pᵀ * hA.eigenvectorUnitary.valᵀ) := by simp only [Matrix.mul_assoc]

/-- Image of the Weyl chamber times the Cayley box under the chart `weylChart U`. -/
def weylChartImage {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℝ) :
    Set ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :=
  weylChart U '' (dysonWeylChamber N ×ˢ cayleyBox N)

/-- Definitional expansion of `ProbabilityTheory.weylChartImage`. -/
theorem weylChartImage_def {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℝ) :
    weylChartImage U = weylChart U '' (dysonWeylChamber N ×ˢ cayleyBox N) := (rfl)

/-- Equivariance of `weylChartImage`:
`c ∈ weylChartImage U ↔ adSymCLM U⁻¹ c ∈ weylChartImage 1`. -/
theorem mem_weylChartImage_iff_adSymCLM {N : ℕ}
    (U : Matrix.unitaryGroup (Fin N) ℝ)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    c ∈ weylChartImage U ↔ adSymCLM U⁻¹ c ∈ weylChartImage 1 := by
  rw [weylChartImage_def, weylChartImage_def]
  constructor
  · rintro ⟨xk, hxk, rfl⟩
    refine ⟨xk, hxk, ?_⟩
    rw [weylChart_eq_adSymCLM U xk, adSymCLM_inv_apply]
  · rintro ⟨xk, hxk, heq⟩
    refine ⟨xk, hxk, ?_⟩
    rw [weylChart_eq_adSymCLM U xk, heq, adSymCLM_apply_inv]

/-- `weylChartImage U` is Borel measurable. -/
theorem measurableSet_weylChartImage {N : ℕ} (hN : 1 ≤ N)
    (U : Matrix.unitaryGroup (Fin N) ℝ) :
    MeasurableSet (weylChartImage U) := by
  rw [weylChartImage_def]
  exact measurable_image_of_fderivWithin
    ((isOpen_dysonWeylChamber N).measurableSet.prod (isOpen_cayleyBox N).measurableSet)
    (fun p _ ↦ (hasFDerivAt_weylChart U p).hasFDerivWithinAt)
    (injOn_weylChart hN U)

private lemma continuous_adSym_inv_uncurry (N : ℕ) :
    Continuous (fun p : Matrix.unitaryGroup (Fin N) ℝ ×
      ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) ↦
        adSymCLM p.1⁻¹ p.2) := by
  have hmat : Continuous (fun p : Matrix.unitaryGroup (Fin N) ℝ ×
      ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) ↦
        p.1.valᵀ * realSymOfCoord p.2 * p.1.val) := by
    have hU : Continuous (fun p : Matrix.unitaryGroup (Fin N) ℝ ×
        ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) ↦ p.1.val) :=
      continuous_subtypeVal.comp continuous_fst
    have hUt : Continuous (fun p : Matrix.unitaryGroup (Fin N) ℝ ×
        ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) ↦ p.1.valᵀ) :=
      continuous_pi fun i ↦ continuous_pi fun j ↦
        (continuous_apply i).comp ((continuous_apply j).comp hU)
    have hA : Continuous (fun p : Matrix.unitaryGroup (Fin N) ℝ ×
        ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) ↦
          realSymOfCoord p.2) :=
      (continuous_realSymOfCoord N).comp continuous_snd
    exact (hUt.mul hA).mul hU
  have heq : (fun p : Matrix.unitaryGroup (Fin N) ℝ ×
      ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) ↦
        adSymCLM p.1⁻¹ p.2) =
      fun p ↦ (fun i : Fin N ↦ (p.1.valᵀ * realSymOfCoord p.2 * p.1.val) i i,
        fun q : {ij : Fin N × Fin N // ij.1 < ij.2} ↦
          (p.1.valᵀ * realSymOfCoord p.2 * p.1.val) q.val.1 q.val.2) := by
    funext ⟨U, c⟩
    rw [adSymCLM_def, symCoordOfReal_def]
    have hinv : (U⁻¹).val = U.valᵀ := by
      change star U.val = U.valᵀ
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [hinv, Matrix.transpose_transpose]
  rw [heq]
  exact (continuous_pi fun i ↦
      (continuous_apply i).comp ((continuous_apply i).comp hmat)).prodMk
    (continuous_pi fun q : {ij : Fin N × Fin N // ij.1 < ij.2} ↦
      (continuous_apply q.val.2).comp ((continuous_apply q.val.1).comp hmat))

private lemma measurableSet_weylChartImage_uncurry {N : ℕ} (hN : 1 ≤ N) :
    MeasurableSet {p : Matrix.unitaryGroup (Fin N) ℝ ×
      ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) |
        p.2 ∈ weylChartImage p.1} := by
  have heq : {p : Matrix.unitaryGroup (Fin N) ℝ ×
      ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) |
        p.2 ∈ weylChartImage p.1} =
      (fun p ↦ adSymCLM p.1⁻¹ p.2) ⁻¹' weylChartImage 1 := by
    ext ⟨U, c⟩
    exact mem_weylChartImage_iff_adSymCLM U c
  rw [heq]
  exact (continuous_adSym_inv_uncurry N).measurable (measurableSet_weylChartImage hN 1)

/-- Constant Haar fiber multiplicity `2^N * haarProb (cayleyNbhd N)` of the Weyl chart cover. -/
def weylHaarFiberConst (N : ℕ) : ℝ≥0∞ :=
  ((2 : ℝ≥0∞) ^ N) * TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℝ) (cayleyNbhd N)

/-- Definitional expansion of `ProbabilityTheory.weylHaarFiberConst`. -/
theorem weylHaarFiberConst_def (N : ℕ) :
    weylHaarFiberConst N =
      ((2 : ℝ≥0∞) ^ N) *
        TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℝ) (cayleyNbhd N) := (rfl)

/-- `weylHaarFiberConst N` is strictly positive and finite for `1 ≤ N`. -/
theorem weylHaarFiberConst_pos_and_ne_top {N : ℕ} (hN : 1 ≤ N) :
    0 < weylHaarFiberConst N ∧ weylHaarFiberConst N ≠ ⊤ := by
  rw [weylHaarFiberConst_def]
  have hpos : 0 < TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℝ) (cayleyNbhd N) :=
    (isOpen_cayleyNbhd N).measure_pos _ ⟨1, one_mem_cayleyNbhd hN⟩
  have hne : TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℝ) (cayleyNbhd N) ≠ ⊤ :=
    measure_ne_top _ _
  have h2pos : (0 : ℝ≥0∞) < (2 : ℝ≥0∞) ^ N := by positivity
  have h2ne : (2 : ℝ≥0∞) ^ N ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  exact ⟨ENNReal.mul_pos h2pos.ne' hpos.ne', ENNReal.mul_ne_top h2ne hne⟩

/-- For every simple-spectrum real symmetric matrix `c`, the Haar measure of orthogonal frames `U`
for which `c ∈ weylChartImage U` equals `weylHaarFiberConst N`. -/
theorem lintegral_haar_indicator_weylChartImage {N : ℕ} (hN : 1 ≤ N)
    {c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)}
    (hc : realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c) ∈
      dysonWeylChamber N) :
    ∫⁻ U : Matrix.unitaryGroup (Fin N) ℝ,
      (weylChartImage U).indicator (fun _ ↦ (1 : ℝ≥0∞)) c
        ∂(TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℝ)) = weylHaarFiberConst N := by
  set x := realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c)
  obtain ⟨V₀, hV₀⟩ := exists_orthogonal_diag_realIncreasingEigenvalues
    (realSymOfCoord c) (isHermitian_realSymOfCoord c)
  let T : (Fin N → Bool) → Set (Matrix.unitaryGroup (Fin N) ℝ) :=
    fun s ↦ (fun U ↦ (V₀ * diagSign s)⁻¹ * U) ⁻¹' cayleyNbhd N
  have hfiber : {U : Matrix.unitaryGroup (Fin N) ℝ | c ∈ weylChartImage U} =
      ⋃ s : Fin N → Bool, T s := by
    ext U
    change c ∈ weylChartImage U ↔ U ∈ ⋃ s : Fin N → Bool, T s
    simp only [Set.mem_iUnion, T, Set.mem_preimage]
    constructor
    · rintro ⟨⟨x', k⟩, ⟨hx', hk⟩, hEq⟩
      have hmat := congr_arg realSymOfCoord hEq
      rw [realSymOfCoord_weylChart] at hmat
      have hxx' : x' = x := by
        have h1 := realIncreasingEigenvalues_conj (Matrix.isHermitian_diagonal x')
          (U * cayleyUnitary k)
        rw [realIncreasingEigenvalues_diagonal (mem_dysonWeylChamber_iff.mp hx').monotone] at h1
        calc x' = realIncreasingEigenvalues _ (bgg_isHerm_conj_unitary
                (Matrix.isHermitian_diagonal x') (U * cayleyUnitary k)) := h1.symm
          _ = x := by congr 1
      subst hxx'
      set Q := cayleyUnitary k
      have hQ_mem : Q ∈ cayleyNbhd N := (cayleyUnitary_mem_cayleyNbhd_iff k).mpr hk
      set W : Matrix.unitaryGroup (Fin N) ℝ := V₀⁻¹ * (U * Q)
      have hV0t : V₀.valᵀ * V₀.val = 1 := by
        have h := Matrix.mem_unitaryGroup_iff'.mp V₀.property
        simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
      have hUQt : (U * Q).valᵀ * (U * Q).val = 1 := by
        have h := Matrix.mem_unitaryGroup_iff'.mp (U * Q).property
        simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
      have hWval : W.val = V₀.valᵀ * (U * Q).val := by
        change (V₀⁻¹).val * (U * Q).val = _
        have hinv : (V₀⁻¹).val = V₀.valᵀ := by
          change star V₀.val = V₀.valᵀ
          rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
        rw [hinv]
      have hcomm : W.val * Matrix.diagonal x = Matrix.diagonal x * W.val := by
        have hconj := congr_arg (fun M ↦ V₀.valᵀ * M * (U * Q).val) (hmat.trans hV₀)
        dsimp only at hconj
        have hl : V₀.valᵀ * ((U * Q).val * Matrix.diagonal x * (U * Q).valᵀ) * (U * Q).val =
            W.val * Matrix.diagonal x := by
          calc V₀.valᵀ * ((U * Q).val * Matrix.diagonal x * (U * Q).valᵀ) * (U * Q).val
              = (V₀.valᵀ * (U * Q).val) * Matrix.diagonal x * ((U * Q).valᵀ * (U * Q).val) := by
                simp only [Matrix.mul_assoc]
            _ = W.val * Matrix.diagonal x := by rw [hUQt, Matrix.mul_one, hWval]
        have hr : V₀.valᵀ * (V₀.val * Matrix.diagonal x * V₀.valᵀ) * (U * Q).val =
            Matrix.diagonal x * W.val := by
          calc V₀.valᵀ * (V₀.val * Matrix.diagonal x * V₀.valᵀ) * (U * Q).val
              = (V₀.valᵀ * V₀.val) * Matrix.diagonal x * (V₀.valᵀ * (U * Q).val) := by
                simp only [Matrix.mul_assoc]
            _ = Matrix.diagonal x * W.val := by rw [hV0t, one_mul, hWval]
        rw [hl, hr] at hconj
        exact hconj
      have hW_off : ∀ i j : Fin N, i ≠ j → W.val i j = 0 := fun i j hij ↦ by
        have h := congr_fun (congr_fun hcomm i) j
        simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at h
        have hne : x i - x j ≠ 0 :=
          sub_ne_zero.mpr ((mem_dysonWeylChamber_iff.mp hc).injective.ne hij)
        have hmul : W.val i j * (x j - x i) = 0 := by linarith
        rcases mul_eq_zero.mp hmul with h0 | h0
        · exact h0
        · exact absurd (by linarith) hne
      have hW_diag : ∀ i : Fin N, W.val i i = 1 ∨ W.val i i = -1 := fun i ↦ by
        have hWtW : W.valᵀ * W.val = 1 := by
          have h := Matrix.mem_unitaryGroup_iff'.mp W.property
          simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
        have hcol : ∑ l : Fin N, (W.val l i) ^ 2 = 1 := by
          have h := congr_fun (congr_fun hWtW i) i
          simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using h
        have hsum : ∑ l : Fin N, (W.val l i) ^ 2 = (W.val i i) ^ 2 := by
          rw [Finset.sum_eq_single i]
          · intro l _ hli; rw [hW_off l i hli]; ring
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [hsum] at hcol
        exact sq_eq_one_iff.mp hcol
      let s : Fin N → Bool := fun i ↦ decide (0 < W.val i i)
      have hWs : W = diagSign s := by
        apply Subtype.ext
        ext i j
        rw [diagSign_def, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte]
          rcases hW_diag i with h1 | hm1
          · have hs : s i = true := by simp [s, h1]
            rw [h1, hs]; simp
          · have hs : s i = false := by simp [s, hm1]
            rw [hm1, hs]; simp
        · simp only [hij, ↓reduceIte]
          exact hW_off i j hij
      refine ⟨s, ?_⟩
      have hrel : (V₀ * diagSign s)⁻¹ * U = Q⁻¹ := by
        have hUQ : U * Q = V₀ * diagSign s := by
          rw [← hWs, show V₀ * (V₀⁻¹ * (U * Q)) = U * Q by group]
        calc (V₀ * diagSign s)⁻¹ * U = (U * Q)⁻¹ * U := by rw [hUQ]
          _ = Q⁻¹ * U⁻¹ * U := by rw [mul_inv_rev]
          _ = Q⁻¹ := by group
      rw [hrel, inv_mem_cayleyNbhd_iff]
      exact hQ_mem
    · rintro ⟨s, hQ⟩
      set Q : Matrix.unitaryGroup (Fin N) ℝ := ((V₀ * diagSign s)⁻¹ * U)⁻¹
      have hQ_mem : Q ∈ cayleyNbhd N := (inv_mem_cayleyNbhd_iff _).mpr hQ
      rw [cayleyNbhd_def] at hQ_mem
      let k : {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ :=
        fun p ↦ invCayleyMatrix Q.val p.val.1 p.val.2
      have hk_mem : k ∈ cayleyBox N := by
        rw [cayleyBox_def]
        exact fun p ↦ hQ_mem.2 p
      have hskew_eq : skewOfCoord k = invCayleyMatrix Q.val := by
        have hsk := (invCayleyMatrix_skew_and_transpose hQ_mem.1).1
        ext i j
        rw [skewOfCoord_def, Matrix.of_apply]
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · simp only [hlt.ne, hlt, ↓reduceDIte, k]
        · simp only [↓reduceDIte]
          have h := congr_fun (congr_fun hsk i) i
          simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
          linarith
        · simp only [hgt.ne', not_lt.mpr hgt.le, ↓reduceDIte, k]
          have h := congr_fun (congr_fun hsk j) i
          simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
          linarith
      have hQk : cayleyUnitary k = Q := by
        apply Subtype.ext
        rw [cayleyUnitary_def, hskew_eq, cayleyMatrix_invCayleyMatrix hQ_mem.1]
      refine ⟨(x, k), ⟨hc, hk_mem⟩, ?_⟩
      have hUQ : U * cayleyUnitary k = V₀ * diagSign s := by
        rw [hQk]
        change U * ((V₀ * diagSign s)⁻¹ * U)⁻¹ = V₀ * diagSign s
        group
      have hds_diag : (diagSign s).val * Matrix.diagonal x * (diagSign s).valᵀ =
          Matrix.diagonal x := by
        rw [diagSign_def, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_mul_diagonal]
        congr 1
        funext i
        cases s i <;> simp
      have hmat : realSymOfCoord (weylChart U (x, k)) = realSymOfCoord c := by
        rw [realSymOfCoord_weylChart, hUQ, hV₀]
        change (V₀.val * (diagSign s).val) * Matrix.diagonal x * (V₀.val * (diagSign s).val)ᵀ = _
        rw [Matrix.transpose_mul]
        calc (V₀.val * (diagSign s).val) * Matrix.diagonal x * ((diagSign s).valᵀ * V₀.valᵀ)
            = V₀.val * ((diagSign s).val * Matrix.diagonal x * (diagSign s).valᵀ) * V₀.valᵀ := by
              simp only [Matrix.mul_assoc]
          _ = V₀.val * Matrix.diagonal x * V₀.valᵀ := by rw [hds_diag]
      have := congr_arg symCoordOfReal hmat
      rwa [symCoordOfReal_realSymOfCoord, symCoordOfReal_realSymOfCoord] at this
  have hdisj : Pairwise (Disjoint on T) := by
    intro s₁ s₂ hne
    change Disjoint (T s₁) (T s₂)
    rw [Set.disjoint_left]
    intro U hU1 hU2
    have heq : diagSign s₁ * ((V₀ * diagSign s₁)⁻¹ * U) =
        diagSign s₂ * ((V₀ * diagSign s₂)⁻¹ * U) := by
      have h1 : V₀ * (diagSign s₁ * ((V₀ * diagSign s₁)⁻¹ * U)) = U := by group
      have h2 : V₀ * (diagSign s₂ * ((V₀ * diagSign s₂)⁻¹ * U)) = U := by group
      exact mul_left_cancel (h1.trans h2.symm)
    exact hne ((diagSign_mul_cayleyNbhd_eq_iff hN hU1 hU2).mp heq).1
  have hmeas_T : ∀ s : Fin N → Bool, MeasurableSet (T s) := fun s ↦
    (continuous_const.mul continuous_id).measurable (isOpen_cayleyNbhd N).measurableSet
  have hind : (fun U : Matrix.unitaryGroup (Fin N) ℝ ↦
      (weylChartImage U).indicator (fun _ ↦ (1 : ℝ≥0∞)) c) =
      (⋃ s : Fin N → Bool, T s).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    funext U
    have hiff : c ∈ weylChartImage U ↔ U ∈ ⋃ s : Fin N → Bool, T s := by
      rw [← hfiber]; rfl
    by_cases hU : c ∈ weylChartImage U
    · rw [Set.indicator_of_mem hU, Set.indicator_of_mem (hiff.mp hU)]
    · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem (fun h ↦ hU (hiff.mpr h))]
  rw [hind, lintegral_indicator (MeasurableSet.iUnion hmeas_T), setLIntegral_one,
    measure_iUnion hdisj hmeas_T]
  have hcard : ∀ s : Fin N → Bool,
      TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℝ) (T s) =
        TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℝ) (cayleyNbhd N) := fun s ↦
    measure_preimage_mul (TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℝ))
      (V₀ * diagSign s)⁻¹ (cayleyNbhd N)
  simp_rw [hcard, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [weylHaarFiberConst_def]

/-! ### Cayley Jacobian integral and Weyl integration formula -/

/-- Integral of `|cayleyJacDet k|` over `cayleyBox N`. -/
def cayleyJacIntegral (N : ℕ) : ℝ≥0∞ :=
  ∫⁻ k in cayleyBox N, ENNReal.ofReal |cayleyJacDet k| ∂volume

/-- Definitional expansion of `ProbabilityTheory.cayleyJacIntegral`. -/
theorem cayleyJacIntegral_def (N : ℕ) :
    cayleyJacIntegral N =
      ∫⁻ k in cayleyBox N, ENNReal.ofReal |cayleyJacDet k| ∂volume := (rfl)

/-- `cayleyJacIntegral N` is strictly positive and finite for `1 ≤ N`. -/
theorem cayleyJacIntegral_pos_and_ne_top {N : ℕ} (hN : 1 ≤ N) :
    0 < cayleyJacIntegral N ∧ cayleyJacIntegral N ≠ ⊤ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [cayleyJacIntegral_def]
  constructor
  · have hpos0 : 0 < |cayleyJacDet (0 : {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)| :=
      abs_pos.mpr (cayleyJacDet_zero_pos N).ne'
    set ε : ℝ := |cayleyJacDet (0 : {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)| / 2
    have hε_pos : 0 < ε := by positivity
    let U : Set ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) :=
      cayleyBox N ∩ {k | ε < |cayleyJacDet k|}
    have hU_open : IsOpen U :=
      (isOpen_cayleyBox N).inter
        (isOpen_lt continuous_const (continuous_abs.comp (continuous_cayleyJacDet N)))
    have h0_mem : (0 : {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) ∈ U := by
      refine ⟨?_, ?_⟩
      · rw [cayleyBox_def]
        intro p
        simp only [Pi.zero_apply, abs_zero]
        positivity
      · change ε < |cayleyJacDet 0|
        dsimp only [ε]
        linarith
    have hvol_pos : 0 < volume U := hU_open.measure_pos _ ⟨0, h0_mem⟩
    have hle : ENNReal.ofReal ε * volume U ≤
        ∫⁻ k in cayleyBox N, ENNReal.ofReal |cayleyJacDet k| ∂volume := by
      calc ENNReal.ofReal ε * volume U
          = ∫⁻ _ in U, ENNReal.ofReal ε ∂volume := by rw [setLIntegral_const]
        _ ≤ ∫⁻ k in U, ENNReal.ofReal |cayleyJacDet k| ∂volume :=
            setLIntegral_mono' hU_open.measurableSet fun k hk ↦
              ENNReal.ofReal_le_ofReal hk.2.le
        _ ≤ ∫⁻ k in cayleyBox N, ENNReal.ofReal |cayleyJacDet k| ∂volume :=
            lintegral_mono_set Set.inter_subset_left
    exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hε_pos).ne' hvol_pos.ne') hle
  · let K : Set ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) :=
      Set.univ.pi fun _ ↦ Set.Icc (-(4 * (N : ℝ))⁻¹) (4 * (N : ℝ))⁻¹
    have hsub : cayleyBox N ⊆ K := fun k hk p _ ↦ by
      rw [cayleyBox_def] at hk
      exact abs_le.mp (hk p).le
    have hK_cpt : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
    obtain ⟨M, hM⟩ := hK_cpt.exists_bound_of_continuousOn
      (continuous_cayleyJacDet N).continuousOn
    have hM_nn : 0 ≤ max M 0 := le_max_right _ _
    have hle : ∫⁻ k in cayleyBox N, ENNReal.ofReal |cayleyJacDet k| ∂volume ≤
        ENNReal.ofReal (max M 0) * volume K := by
      calc ∫⁻ k in cayleyBox N, ENNReal.ofReal |cayleyJacDet k| ∂volume
          ≤ ∫⁻ k in K, ENNReal.ofReal |cayleyJacDet k| ∂volume := lintegral_mono_set hsub
        _ ≤ ∫⁻ _ in K, ENNReal.ofReal (max M 0) ∂volume :=
            setLIntegral_mono' hK_cpt.measurableSet fun k hk ↦
              ENNReal.ofReal_le_ofReal ((hM k hk).trans (le_max_left _ _))
        _ = ENNReal.ofReal (max M 0) * volume K := by rw [setLIntegral_const]
    exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK_cpt.measure_lt_top.ne) hle

/-- GOE log-gas potential `H_N(x) = (N / 4) ∑ x_i^2 - ∑_{i < j} log(x_j - x_i)`. -/
def goeWeylPotential (N : ℕ) (x : Fin N → ℝ) : ℝ :=
  (N : ℝ) / 4 * (∑ i : Fin N, (x i) ^ 2) -
    ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, Real.log (x p.val.2 - x p.val.1)

/-- Definitional expansion of `ProbabilityTheory.goeWeylPotential`. -/
theorem goeWeylPotential_def (N : ℕ) (x : Fin N → ℝ) :
    goeWeylPotential N x =
      (N : ℝ) / 4 * (∑ i : Fin N, (x i) ^ 2) -
        ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, Real.log (x p.val.2 - x p.val.1) := (rfl)

/-- Unnormalized `GOE(N)` Weyl chamber weight
`1_{𝒲_N}(x) * exp(-(N / 4) ∑ x_i^2) * ∏_{i < j} (x_j - x_i)`. -/
def goeWeylWeight (N : ℕ) (x : Fin N → ℝ) : ℝ≥0∞ :=
  (dysonWeylChamber N).indicator
    (fun y ↦ ENNReal.ofReal (Real.exp (-(N : ℝ) / 4 * ∑ i : Fin N, (y i) ^ 2) *
      ∏ p : {ij : Fin N × Fin N // ij.1 < ij.2}, (y p.val.2 - y p.val.1))) x

/-- Definitional expansion of `ProbabilityTheory.goeWeylWeight`. -/
theorem goeWeylWeight_def (N : ℕ) (x : Fin N → ℝ) :
    goeWeylWeight N x =
      (dysonWeylChamber N).indicator
        (fun y ↦ ENNReal.ofReal (Real.exp (-(N : ℝ) / 4 * ∑ i : Fin N, (y i) ^ 2) *
          ∏ p : {ij : Fin N × Fin N // ij.1 < ij.2}, (y p.val.2 - y p.val.1))) x := (rfl)

/-- Outside `dysonWeylChamber N`, `goeWeylWeight N` vanishes. -/
@[simp] theorem goeWeylWeight_of_not_mem {N : ℕ} {x : Fin N → ℝ}
    (hx : x ∉ dysonWeylChamber N) :
    goeWeylWeight N x = 0 := by
  rw [goeWeylWeight_def, Set.indicator_of_notMem hx]

/-- On `dysonWeylChamber N`,
`goeWeylWeight N x = ENNReal.ofReal (Real.exp (-goeWeylPotential N x))`. -/
theorem goeWeylWeight_eq_exp_neg_potential {N : ℕ} {x : Fin N → ℝ}
    (hx : x ∈ dysonWeylChamber N) :
    goeWeylWeight N x = ENNReal.ofReal (Real.exp (-goeWeylPotential N x)) := by
  rw [goeWeylWeight_def, goeWeylPotential_def, Set.indicator_of_mem hx]
  congr 1
  have hsub : -((N : ℝ) / 4 * ∑ i : Fin N, (x i) ^ 2 -
      ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, Real.log (x p.val.2 - x p.val.1)) =
      -(N : ℝ) / 4 * ∑ i : Fin N, (x i) ^ 2 +
        ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, Real.log (x p.val.2 - x p.val.1) := by ring
  rw [hsub, Real.exp_add, Real.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  exact (Real.exp_log (sub_pos.mpr (lt_of_mem_dysonWeylChamber hx p.property))).symm

/-- Measurability of `goeWeylWeight N`. -/
theorem measurable_goeWeylWeight (N : ℕ) : Measurable (goeWeylWeight N) := by
  have heq : goeWeylWeight N = (dysonWeylChamber N).indicator fun x ↦
      ENNReal.ofReal (Real.exp (-(N : ℝ) / 4 * ∑ i : Fin N, (x i) ^ 2) *
        ∏ p : {ij : Fin N × Fin N // ij.1 < ij.2}, (x p.val.2 - x p.val.1)) :=
    funext fun x ↦ goeWeylWeight_def N x
  rw [heq]
  refine Measurable.indicator ?_ (isOpen_dysonWeylChamber N).measurableSet
  refine ENNReal.continuous_ofReal.measurable.comp ?_
  have h1 : Continuous (fun x : Fin N → ℝ ↦
      Real.exp (-(N : ℝ) / 4 * ∑ i : Fin N, (x i) ^ 2)) :=
    Real.continuous_exp.comp
      (continuous_const.mul (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).pow 2))
  have h2 : Continuous (fun x : Fin N → ℝ ↦
      ∏ p : {ij : Fin N × Fin N // ij.1 < ij.2}, (x p.val.2 - x p.val.1)) :=
    continuous_finsetProd _ fun p _ ↦ (continuous_apply p.val.2).sub (continuous_apply p.val.1)
  exact (h1.mul h2).measurable

/-- Partition function `Z_N = ∫_{𝒲_N} goeWeylWeight N x dx` of the `GOE(N)` density. -/
def goePartitionFn (N : ℕ) : ℝ≥0∞ :=
  ∫⁻ x in dysonWeylChamber N, goeWeylWeight N x ∂volume

/-- Definitional expansion of `ProbabilityTheory.goePartitionFn`. -/
theorem goePartitionFn_def (N : ℕ) :
    goePartitionFn N = ∫⁻ x in dysonWeylChamber N, goeWeylWeight N x ∂volume := (rfl)

/-- The `GOE(N)` ordered eigenvalue probability measure on `Fin N → ℝ`, supported on
`dysonWeylChamber N` with density proportional to
`exp(-(N/4) ∑ x_i^2) ∏_{i < j} (x_j - x_i)`. -/
def goeEigenvalueMeasure (N : ℕ) : Measure (Fin N → ℝ) :=
  (goePartitionFn N)⁻¹ • (volume.restrict (dysonWeylChamber N)).withDensity (goeWeylWeight N)

/-- Definitional expansion of `ProbabilityTheory.goeEigenvalueMeasure`. -/
theorem goeEigenvalueMeasure_def (N : ℕ) :
    goeEigenvalueMeasure N =
      (goePartitionFn N)⁻¹ •
        (volume.restrict (dysonWeylChamber N)).withDensity (goeWeylWeight N) := (rfl)

/-- Core Tonelli + Jacobian Weyl identity relating expectations under `goeCoordMeasure N` to the
unnormalized `goeWeylWeight N` integral on `dysonWeylChamber N`. -/
theorem weylHaarFiberConst_mul_lintegral_goeCoord {N : ℕ} (hN : 1 ≤ N)
    {F : (Fin N → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    weylHaarFiberConst N *
      ∫⁻ c, F (realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c))
        ∂(goeCoordMeasure N) =
      ENNReal.ofReal (goeMatrixDensityConst N) * cayleyJacIntegral N *
        ∫⁻ x in dysonWeylChamber N, goeWeylWeight N x * F x ∂volume := by
  let eig : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) → (Fin N → ℝ) :=
    fun c ↦ realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c)
  have heig_meas : Measurable eig := (continuous_realIncreasingEigenvalues N).measurable
  have hFeig : Measurable (fun c ↦ F (eig c)) := hF.comp heig_meas
  let g : Matrix.unitaryGroup (Fin N) ℝ →
      ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) → ℝ≥0∞ :=
    fun U c ↦ (weylChartImage U).indicator (fun c' ↦ F (eig c')) c
  have hg_meas : Measurable (Function.uncurry g) := by
    have heq : Function.uncurry g =
        {p : Matrix.unitaryGroup (Fin N) ℝ ×
            ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) |
          p.2 ∈ weylChartImage p.1}.indicator (fun p ↦ F (eig p.2)) := by
      funext ⟨U, c⟩
      change (weylChartImage U).indicator (fun c' ↦ F (eig c')) c = _
      by_cases hc : c ∈ weylChartImage U
      · rw [Set.indicator_of_mem hc, Set.indicator_of_mem (show (U, c) ∈ _ from hc)]
      · rw [Set.indicator_of_notMem hc, Set.indicator_of_notMem (show (U, c) ∉ _ from hc)]
    rw [heq]
    exact (hF.comp (heig_meas.comp measurable_snd)).indicator
      (measurableSet_weylChartImage_uncurry hN)
  have hLHS :
      ∫⁻ U : Matrix.unitaryGroup (Fin N) ℝ, ∫⁻ c, g U c ∂(goeCoordMeasure N)
        ∂(TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℝ)) =
      weylHaarFiberConst N * ∫⁻ c, F (eig c) ∂(goeCoordMeasure N) := by
    rw [lintegral_lintegral_swap hg_meas.aemeasurable]
    rw [← lintegral_const_mul _ hFeig]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_iff.mpr (goeCoordMeasure_realIncreasingEigenvalues_not_mem_chamber hN)]
      with c hc
    have hc' : eig c ∈ dysonWeylChamber N := hc
    have hsplit : (fun U ↦ g U c) = fun U ↦
        (weylChartImage U).indicator (fun _ ↦ (1 : ℝ≥0∞)) c * F (eig c) := by
      funext U
      change (weylChartImage U).indicator (fun c' ↦ F (eig c')) c = _
      by_cases hU : c ∈ weylChartImage U
      · rw [Set.indicator_of_mem hU, Set.indicator_of_mem hU, one_mul]
      · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem hU, zero_mul]
    rw [hsplit, lintegral_mul_const _ (by
      exact (measurable_const.indicator
        ((measurableSet_weylChartImage_uncurry hN).preimage
          (measurable_id.prodMk measurable_const)))),
      lintegral_haar_indicator_weylChartImage hN hc']
  have hinner : ∀ U : Matrix.unitaryGroup (Fin N) ℝ,
      ∫⁻ c, g U c ∂(goeCoordMeasure N) =
        ENNReal.ofReal (goeMatrixDensityConst N) * cayleyJacIntegral N *
          ∫⁻ x in dysonWeylChamber N, goeWeylWeight N x * F x ∂volume := fun U ↦ by
    have hdens_meas : Measurable (fun c : (Fin N → ℝ) ×
        ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) ↦
          ENNReal.ofReal (goeMatrixDensityConst N *
            Real.exp (-(N : ℝ) / 4 * (realSymOfCoord c ^ 2).trace))) := by
      refine ENNReal.continuous_ofReal.measurable.comp ?_
      refine (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul ?_))).measurable
      have hsq : Continuous (fun c : (Fin N → ℝ) ×
          ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) ↦ realSymOfCoord c ^ 2) :=
        (continuous_realSymOfCoord N).pow 2
      exact continuous_finsetSum _ fun i _ ↦
        (continuous_apply i).comp ((continuous_apply i).comp hsq)
    change ∫⁻ c, (weylChartImage U).indicator (fun c' ↦ F (eig c')) c
        ∂(goeCoordMeasure N) = _
    rw [lintegral_indicator (measurableSet_weylChartImage hN U), goeCoordMeasure_eq_withDensity hN,
      setLIntegral_withDensity_eq_setLIntegral_mul _ hdens_meas hFeig
        (measurableSet_weylChartImage hN U)]
    rw [weylChartImage_def]
    have hchg := lintegral_image_eq_lintegral_abs_det_fderiv_mul
      ((volume : Measure (Fin N → ℝ)).prod
        (volume : Measure ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)))
      ((isOpen_dysonWeylChamber N).measurableSet.prod (isOpen_cayleyBox N).measurableSet)
      (fun p _ ↦ (hasFDerivAt_weylChart U p).hasFDerivWithinAt)
      (injOn_weylChart hN U)
      (fun c ↦ ENNReal.ofReal (goeMatrixDensityConst N *
        Real.exp (-(N : ℝ) / 4 * (realSymOfCoord c ^ 2).trace)) * F (eig c))
    simp only [Pi.mul_apply]
    change ∫⁻ c in weylChart U '' (dysonWeylChamber N ×ˢ cayleyBox N), _
        ∂((volume : Measure (Fin N → ℝ)).prod
          (volume : Measure ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ))) = _
    rw [hchg]
    have hcongr : ∫⁻ p in dysonWeylChamber N ×ˢ cayleyBox N,
          ENNReal.ofReal |(weylChartFDeriv U p).det| *
            (ENNReal.ofReal (goeMatrixDensityConst N *
              Real.exp (-(N : ℝ) / 4 * (realSymOfCoord (weylChart U p) ^ 2).trace)) *
              F (eig (weylChart U p)))
          ∂((volume : Measure (Fin N → ℝ)).prod
            (volume : Measure ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ))) =
        ∫⁻ p in dysonWeylChamber N ×ˢ cayleyBox N,
          (ENNReal.ofReal (goeMatrixDensityConst N) * (goeWeylWeight N p.1 * F p.1)) *
            ENNReal.ofReal |cayleyJacDet p.2|
          ∂((volume : Measure (Fin N → ℝ)).prod
            (volume : Measure ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ))) := by
      refine setLIntegral_congr_fun
        ((isOpen_dysonWeylChamber N).measurableSet.prod (isOpen_cayleyBox N).measurableSet)
        fun ⟨x, k⟩ ⟨hx, _⟩ ↦ ?_
      have heig_val : eig (weylChart U (x, k)) = x := by
        dsimp only [eig]
        have hmat := realSymOfCoord_weylChart U (x, k)
        have h1 := realIncreasingEigenvalues_conj (Matrix.isHermitian_diagonal x)
          (U * cayleyUnitary k)
        rw [realIncreasingEigenvalues_diagonal (mem_dysonWeylChamber_iff.mp hx).monotone] at h1
        calc realIncreasingEigenvalues (realSymOfCoord (weylChart U (x, k)))
                (isHermitian_realSymOfCoord _)
            = realIncreasingEigenvalues _ (bgg_isHerm_conj_unitary
                (Matrix.isHermitian_diagonal x) (U * cayleyUnitary k)) := by congr 1
          _ = x := h1
      have htr_val : (realSymOfCoord (weylChart U (x, k)) ^ 2).trace =
          ∑ i : Fin N, (x i) ^ 2 := by
        set Q := U * cayleyUnitary k
        have hQtQ : Q.valᵀ * Q.val = 1 := by
          have h := Matrix.mem_unitaryGroup_iff'.mp Q.property
          simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
        rw [sq, realSymOfCoord_weylChart]
        calc (Q.val * Matrix.diagonal x * Q.valᵀ * (Q.val * Matrix.diagonal x * Q.valᵀ)).trace
            = (Q.val * Matrix.diagonal x *
                (Q.valᵀ * Q.val) * Matrix.diagonal x * Q.valᵀ).trace := by
              simp only [Matrix.mul_assoc]
          _ = (Q.val * Matrix.diagonal x * Matrix.diagonal x * Q.valᵀ).trace := by
              rw [hQtQ, Matrix.mul_one]
          _ = (Q.valᵀ * Q.val * Matrix.diagonal x * Matrix.diagonal x).trace := by
              rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
          _ = (Matrix.diagonal x * Matrix.diagonal x).trace := by rw [hQtQ, one_mul]
          _ = ∑ i : Fin N, (x i) ^ 2 := by
              rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
              refine Finset.sum_congr rfl fun i _ ↦ (sq (x i)).symm
      rw [abs_det_weylChartFDeriv U hx, heig_val, htr_val, goeWeylWeight_def,
        Set.indicator_of_mem hx]
      have hprod_nn : 0 ≤ ∏ p : {ij : Fin N × Fin N // ij.1 < ij.2}, (x p.val.2 - x p.val.1) :=
        Finset.prod_nonneg fun p _ ↦ sub_nonneg.mpr (lt_of_mem_dysonWeylChamber hx p.property).le
      rw [ENNReal.ofReal_mul (abs_nonneg _),
        ENNReal.ofReal_mul (goeMatrixDensityConst_pos hN).le,
        ENNReal.ofReal_mul (Real.exp_pos _).le]
      ring
    have hwf : Measurable (fun x : Fin N → ℝ ↦ goeWeylWeight N x * F x) :=
      (measurable_goeWeylWeight N).mul hF
    have h1m : Measurable (fun x : Fin N → ℝ ↦
        ENNReal.ofReal (goeMatrixDensityConst N) * (goeWeylWeight N x * F x)) :=
      measurable_const.mul hwf
    have h2m : Measurable (fun k : {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ ↦
        ENNReal.ofReal |cayleyJacDet k|) :=
      ENNReal.continuous_ofReal.measurable.comp
        (continuous_abs.comp (continuous_cayleyJacDet N)).measurable
    rw [hcongr, ← Measure.prod_restrict, lintegral_prod_mul h1m.aemeasurable h2m.aemeasurable,
      lintegral_const_mul _ hwf, ← cayleyJacIntegral_def]
    ring
  rw [← hLHS]
  simp_rw [hinner]
  rw [lintegral_const, measure_univ, mul_one]

/-- The `GOE(N)` Weyl partition function is strictly positive and finite for `1 ≤ N`. -/
theorem goePartitionFn_pos_and_ne_top {N : ℕ} (hN : 1 ≤ N) :
    0 < goePartitionFn N ∧ goePartitionFn N ≠ ⊤ := by
  have h1 := weylHaarFiberConst_mul_lintegral_goeCoord hN (F := fun _ ↦ (1 : ℝ≥0∞))
    measurable_const
  simp only [lintegral_const, measure_univ, mul_one, ← goePartitionFn_def] at h1
  obtain ⟨hCO_pos, hCO_ne⟩ := weylHaarFiberConst_pos_and_ne_top hN
  obtain ⟨hCJ_pos, hCJ_ne⟩ := cayleyJacIntegral_pos_and_ne_top hN
  have hC_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (goeMatrixDensityConst N) :=
    ENNReal.ofReal_pos.mpr (goeMatrixDensityConst_pos hN)
  have hC_ne : ENNReal.ofReal (goeMatrixDensityConst N) ≠ ⊤ := ENNReal.ofReal_ne_top
  constructor
  · by_contra hle
    have h0 : goePartitionFn N = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
    rw [h0, mul_zero] at h1
    exact hCO_pos.ne' h1
  · intro htop
    rw [htop, ENNReal.mul_top (ENNReal.mul_pos hC_pos.ne' hCJ_pos.ne').ne'] at h1
    exact hCO_ne h1

/-- Exact `lintegral` transfer from `goeCoordMeasure N` to `goeEigenvalueMeasure N`. -/
theorem lintegral_realIncreasingEigenvalues_goeCoord {N : ℕ} (hN : 1 ≤ N)
    {F : (Fin N → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ c, F (realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c))
        ∂(goeCoordMeasure N) =
      ∫⁻ x, F x ∂(goeEigenvalueMeasure N) := by
  have hF_eq := weylHaarFiberConst_mul_lintegral_goeCoord hN hF
  have h1_eq := weylHaarFiberConst_mul_lintegral_goeCoord hN (F := fun _ ↦ (1 : ℝ≥0∞))
    measurable_const
  simp only [lintegral_const, measure_univ, mul_one, ← goePartitionFn_def] at h1_eq
  obtain ⟨hCO_pos, hCO_ne⟩ := weylHaarFiberConst_pos_and_ne_top hN
  obtain ⟨hZ_pos, hZ_ne⟩ := goePartitionFn_pos_and_ne_top hN
  set A := ENNReal.ofReal (goeMatrixDensityConst N) * cayleyJacIntegral N
  have hA_eq : A = weylHaarFiberConst N * (goePartitionFn N)⁻¹ := by
    calc A = A * (goePartitionFn N * (goePartitionFn N)⁻¹) := by
          rw [ENNReal.mul_inv_cancel hZ_pos.ne' hZ_ne, mul_one]
      _ = (A * goePartitionFn N) * (goePartitionFn N)⁻¹ := by rw [← mul_assoc]
      _ = weylHaarFiberConst N * (goePartitionFn N)⁻¹ := by rw [← h1_eq]
  rw [hA_eq, mul_assoc] at hF_eq
  have hcancel :
      ∫⁻ c, F (realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c))
          ∂(goeCoordMeasure N) =
        (goePartitionFn N)⁻¹ *
          ∫⁻ x in dysonWeylChamber N, goeWeylWeight N x * F x ∂volume :=
    (ENNReal.mul_right_inj hCO_pos.ne' hCO_ne).mp hF_eq
  rw [hcancel, goeEigenvalueMeasure_def, lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_goeWeylWeight N) hF]
  rfl

/-- Exact Weyl pushforward theorem: the nondecreasing eigenvalues of `GOE(N)` under
`goeCoordMeasure N` have distribution `goeEigenvalueMeasure N`. -/
theorem map_realIncreasingEigenvalues_goeCoord {N : ℕ} (hN : 1 ≤ N) :
    (goeCoordMeasure N).map
        (fun c ↦ realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c)) =
      goeEigenvalueMeasure N := by
  ext s hs
  rw [Measure.map_apply (continuous_realIncreasingEigenvalues N).measurable hs,
    ← lintegral_indicator_one ((continuous_realIncreasingEigenvalues N).measurable hs),
    ← lintegral_indicator_one hs]
  exact lintegral_realIncreasingEigenvalues_goeCoord hN (measurable_const.indicator hs)

/-- `goeEigenvalueMeasure N` is a probability measure for `1 ≤ N`. -/
theorem isProbabilityMeasure_goeEigenvalueMeasure {N : ℕ} (hN : 1 ≤ N) :
    IsProbabilityMeasure (goeEigenvalueMeasure N) := by
  rw [← map_realIncreasingEigenvalues_goeCoord hN]
  exact (Measure.isProbabilityMeasure_map_iff
    (continuous_realIncreasingEigenvalues N).measurable.aemeasurable).mpr inferInstance

/-- Pushforward of the complex `symMatrixOfUpper` increasing eigenvalues under
`Measure.pi (goeEntryMeasure N)` equals `goeEigenvalueMeasure N`. -/
theorem map_complexIncreasingEigenvalues_goeEntry {N : ℕ} (hN : 1 ≤ N) :
    (Measure.pi (goeEntryMeasure N)).map
        (fun u (i : Fin N) ↦
          (isHermitian_symMatrixOfUpper u).eigenvalues₀ (i.rev.cast (Fintype.card_fin N).symm)) =
      goeEigenvalueMeasure N := by
  have hcomp : (fun u (i : Fin N) ↦
        (isHermitian_symMatrixOfUpper u).eigenvalues₀ (i.rev.cast (Fintype.card_fin N).symm)) =
      (fun c ↦ realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c)) ∘
        (upperEquivSymCoord N) := by
    funext u i
    rw [Function.comp_apply]
    have hmat := symMatrixOfUpper_eq_map_realSymOfCoord u
    have hEq := realIncreasingEigenvalues_eq_complex
      (realSymOfCoord (upperEquivSymCoord N u)) (isHermitian_realSymOfCoord _)
      (by rw [← hmat]; exact isHermitian_symMatrixOfUpper u) i
    rw [hEq]
    congr 1
  rw [hcomp, ← Measure.map_map (continuous_realIncreasingEigenvalues N).measurable
    (upperEquivSymCoord N).measurable, ← goeCoordMeasure_def,
    map_realIncreasingEigenvalues_goeCoord hN]

end ProbabilityTheory
