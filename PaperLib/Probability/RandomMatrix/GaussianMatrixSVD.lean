module

public import PaperLib.Probability.RandomMatrix.GaussianMatrixGram
public import PaperLib.Probability.RandomMatrix.HaarOrthogonalMinors

import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

/-!
# Singular Value Distinctness, Measurable SVD, and Haar-Orthogonal SVD Independence

Foundational results for square standard Gaussian matrices `TauCeti.Probability.stdGaussianMatrix`
(all proved under standard Lean axioms only):
1. Decreasing and increasing singular-value maps (`decreasingSingularValues`,
   `orderedSingularValues`), continuity, Borel measurability, and almost-sure positivity and
   strict separation `σ_0 > σ_1 > ... > σ_{s-1} > 0`.
2. Explicit Borel-measurable SVD factors `(svdLeft, svdDiag, svdRight)` on
   `O(s) × (Fin s → ℝ) × O(s)` satisfying `svdLeft G * diagonal (svdDiag G) * (svdRight G)ᵀ = G`
   almost surely.
3. Haar-orthogonal SVD independence (`exists_haar_svd_stdGaussianMatrix`), Haar uniformity of
   individual columns and rows (`map_mulVec_single_haarOrthogonalMeasure`,
   `map_transpose_mulVec_single_haarOrthogonalMeasure`), and independence of singular vector
   columns/rows from the singular-value spectrum (`hasLaw_svd_col_and_indep_singularValues`).
4. Non-degenerate concrete `2 × 2` witness `Matrix.diagonal ![3, 1]`.

## References

* Christian E. Häggblom, *Gaussian Critical-Threshold Instability in Real Phase Retrieval*,
  arXiv:2609.28198 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Real
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Section 1: Ordered singular values and almost-sure distinctness -/

section HaarSVD

private abbrev SqMat (s : ℕ) := Matrix (Fin s) (Fin s) ℝ

private abbrev Orth (s : ℕ) := Matrix.orthogonalGroup (Fin s) ℝ

private lemma frobenius_norm_eq_euclideanSpace_norm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    @Norm.norm (Matrix (Fin m) (Fin n) ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm A =
      ‖WithLp.toLp 2 (fun p : Fin m × Fin n ↦ A p.1 p.2)‖ := by
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := Fin m) (n := Fin n) (α := ℝ)
  rw [Matrix.frobenius_norm_def, EuclideanSpace.norm_eq, Fintype.sum_prod_type]
  simp [Real.sqrt_eq_rpow]

private lemma continuous_toEuclideanMatrix (m n : ℕ) :
    Continuous (fun G : Matrix (Fin m) (Fin n) ℝ ↦
      WithLp.toLp 2 (fun p : Fin m × Fin n ↦ G p.1 p.2)) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin m × Fin n ↦ ℝ)).comp
    (continuous_pi fun p ↦ (continuous_apply p.2).comp
      (continuous_apply p.1 : Continuous fun G : Matrix (Fin m) (Fin n) ℝ ↦ G p.1))

private def selectMeasurable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    ∀ {N : ℕ}, (Fin N → Set α) → (Fin N → α → β) → (α → β) → α → β
  | 0, _, _, d, x => d x
  | _ + 1, s, f, d, x =>
    have := Classical.decPred (· ∈ s 0)
    if x ∈ s 0 then f 0 x else selectMeasurable (fun i ↦ s i.succ) (fun i ↦ f i.succ) d x

private lemma measurable_selectMeasurable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    ∀ {N : ℕ} {s : Fin N → Set α} {f : Fin N → α → β} {d : α → β},
      (∀ i, MeasurableSet (s i)) → (∀ i, Measurable (f i)) → Measurable d →
        Measurable (selectMeasurable s f d)
  | 0, _, _, _, _, _, hd => hd
  | _ + 1, s, f, d, hs, hf, hd => by
    classical
    exact Measurable.ite (hs 0) (hf 0)
      (measurable_selectMeasurable (fun i ↦ hs i.succ) (fun i ↦ hf i.succ) hd)

private lemma selectMeasurable_spec {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    ∀ {N : ℕ} (s : Fin N → Set α) (f : Fin N → α → β) (d : α → β) (x : α),
      (∃ i, x ∈ s i ∧ selectMeasurable s f d x = f i x) ∨
        ((∀ i, x ∉ s i) ∧ selectMeasurable s f d x = d x)
  | 0, _, _, _, _ => Or.inr ⟨fun i ↦ Fin.elim0 i, rfl⟩
  | _ + 1, s, f, d, x => by
    classical
    dsimp [selectMeasurable]; by_cases hx : x ∈ s 0
    · simp only [hx, ↓reduceIte]; exact Or.inl ⟨0, hx, rfl⟩
    · simp only [hx, ↓reduceIte]
      rcases selectMeasurable_spec (fun i ↦ s i.succ) (fun i ↦ f i.succ) d x with
        ⟨i, hi, heq⟩ | ⟨hnone, heq⟩
      · exact Or.inl ⟨i.succ, hi, heq⟩
      · exact Or.inr ⟨fun j ↦ Fin.cases hx hnone j, heq⟩

/-- Decreasing singular values `σ_0 ≥ ... ≥ σ_{s-1} ≥ 0` of a square real matrix. -/
def decreasingSingularValues {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) : Fin s → ℝ :=
  fun k ↦ G.singularValue k

/-- Evaluation of `decreasingSingularValues`. -/
@[simp]
theorem decreasingSingularValues_apply {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) (k : Fin s) :
    decreasingSingularValues G k = G.singularValue k := by rfl

/-- Increasing singular values `0 ≤ ρ_0 ≤ ... ≤ ρ_{s-1}` of a square real matrix. -/
def orderedSingularValues {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) : Fin s → ℝ :=
  fun k ↦ G.singularValue (s - 1 - k.val)

/-- Evaluation of `orderedSingularValues`. -/
@[simp]
theorem orderedSingularValues_apply {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) (k : Fin s) :
    orderedSingularValues G k = G.singularValue (s - 1 - k.val) := by rfl

/-- `decreasingSingularValues G` is antitone. -/
theorem decreasingSingularValues_antitone {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) :
    Antitone (decreasingSingularValues G) := fun _ _ hab ↦ G.singularValue_antitone hab

/-- `orderedSingularValues G` is monotone. -/
theorem orderedSingularValues_monotone {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) :
    Monotone (orderedSingularValues G) := fun _ _ hab ↦ G.singularValue_antitone (by omega)

/-- `orderedSingularValues G k = decreasingSingularValues G k.rev`. -/
theorem orderedSingularValues_eq_decreasing_rev {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ)
    (k : Fin s) : orderedSingularValues G k = decreasingSingularValues G k.rev := by
  simp only [orderedSingularValues_apply, decreasingSingularValues_apply, Fin.val_rev]
  congr 1; omega

/-- `decreasingSingularValues` is continuous. -/
@[fun_prop]
theorem continuous_decreasingSingularValues (s : ℕ) :
    Continuous (decreasingSingularValues (s := s)) := by
  refine continuous_pi fun k ↦ ?_
  have hlip : LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin s × Fin s) ↦
      (Matrix.of fun i j ↦ x (i, j)).singularValue k) := by
    rw [lipschitzWith_iff_dist_le_mul]; intro x y
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, Real.norm_eq_abs]
    have hle := Matrix.abs_singularValue_sub_le_frobenius_norm
      (Matrix.of fun i j ↦ x (i, j)) (Matrix.of fun i j ↦ y (i, j)) k
    rwa [frobenius_norm_eq_euclideanSpace_norm] at hle
  have hcomp : (fun G : SqMat s ↦ decreasingSingularValues G k) =
      (fun x : EuclideanSpace ℝ (Fin s × Fin s) ↦
        (Matrix.of fun i j ↦ x (i, j)).singularValue k) ∘
      (fun G : SqMat s ↦ WithLp.toLp 2 fun p : Fin s × Fin s ↦ G p.1 p.2) :=
    funext fun _ ↦ congrArg (fun M : SqMat s ↦ M.singularValue k) (Matrix.ext fun _ _ ↦ rfl)
  rw [hcomp]; exact hlip.continuous.comp (continuous_toEuclideanMatrix s s)

/-- `decreasingSingularValues` is Borel measurable. -/
@[fun_prop]
theorem measurable_decreasingSingularValues (s : ℕ) :
    Measurable (decreasingSingularValues (s := s)) :=
  (continuous_decreasingSingularValues s).measurable

/-- `orderedSingularValues` is continuous. -/
@[fun_prop]
theorem continuous_orderedSingularValues (s : ℕ) :
    Continuous (orderedSingularValues (s := s)) :=
  continuous_pi fun k ↦ by
    have h : (fun G : SqMat s ↦ orderedSingularValues G k) =
        fun G ↦ decreasingSingularValues G k.rev :=
      funext fun G ↦ orderedSingularValues_eq_decreasing_rev G k
    exact h ▸ (continuous_apply k.rev).comp (continuous_decreasingSingularValues s)

/-- `orderedSingularValues` is Borel measurable. -/
@[fun_prop]
theorem measurable_orderedSingularValues (s : ℕ) :
    Measurable (orderedSingularValues (s := s)) :=
  (continuous_orderedSingularValues s).measurable

private lemma charpoly_eq_prod_singularValue_sq {s : ℕ} (G : SqMat s) :
    (G * Gᵀ).charpoly = ∏ k : Fin s, (Polynomial.X - Polynomial.C (G.singularValue k ^ 2)) := by
  have hH : (G * Gᵀ).IsHermitian := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_mul_conjTranspose_self G
  let U : SqMat s := (hH.eigenvectorUnitary : SqMat s)
  have hU_inv : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property
  have hU_unit : IsUnit U.det := isUnit_iff_ne_zero.mpr fun h0 ↦ by
    have h1 : U.det * Uᵀ.det = 1 := by rw [← Matrix.det_mul, hU_inv, Matrix.det_one]
    simp [h0] at h1
  have hspec : G * Gᵀ = U * Matrix.diagonal hH.eigenvalues * U⁻¹ := by
    rw [Matrix.inv_eq_right_inv hU_inv]
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using hH.spectral_theorem
  rw [hspec, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hU_unit, Matrix.one_mul, Matrix.charpoly_diagonal]
  let e : Fin s ≃ Fin s :=
    (Fintype.equivOfCardEq (Fintype.card_fin _)).symm.trans (finCongr (Fintype.card_fin s))
  refine Fintype.prod_equiv e _ _ fun i ↦ ?_; congr 2
  have heig : hH.eigenvalues i = hH.eigenvalues₀ (Fin.cast (Fintype.card_fin s).symm (e i)) := by
    dsimp [Matrix.IsHermitian.eigenvalues, e]; congr 1
  rw [heig]; simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (singularValue_sq_eq_eigenvalues₀_mul_transpose G (e i)).symm

private lemma isCoprime_prod_X_sub_C_deriv {ι : Type*} [Fintype ι] {d : ι → ℝ}
    (hinj : Function.Injective d) :
    IsCoprime (∏ i : ι, (Polynomial.X - Polynomial.C (d i)))
      (∏ i : ι, (Polynomial.X - Polynomial.C (d i))).derivative := by
  refine Polynomial.separable_prod' (fun i _ j _ hij ↦ ?_)
    (fun _ _ ↦ Polynomial.separable_X_sub_C)
  have hne : d j - d i ≠ 0 := sub_ne_zero.mpr fun h ↦ hij (hinj h.symm)
  refine ⟨Polynomial.C (d j - d i)⁻¹, -Polynomial.C (d j - d i)⁻¹, ?_⟩
  have h : Polynomial.C (d j - d i)⁻¹ * (Polynomial.X - Polynomial.C (d i)) +
      -Polynomial.C (d j - d i)⁻¹ * (Polynomial.X - Polynomial.C (d j)) =
      Polynomial.C ((d j - d i)⁻¹ * (d j - d i)) := by
    simp [Polynomial.C_mul, Polynomial.C_sub]; ring
  rw [h, inv_mul_cancel₀ hne, map_one]

private lemma injective_of_isCoprime_prod_X_sub_C_deriv {ι : Type*} [Fintype ι] {d : ι → ℝ}
    (hcop : IsCoprime (∏ i : ι, (Polynomial.X - Polynomial.C (d i)))
      (∏ i : ι, (Polynomial.X - Polynomial.C (d i))).derivative) : Function.Injective d := by
  classical
  intro i j hij; by_contra hne
  let f : Polynomial ℝ := ∏ k : ι, (Polynomial.X - Polynomial.C (d k))
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j⟩
  have hf_eq : f = (Polynomial.X - Polynomial.C (d i)) ^ 2 *
      ∏ k ∈ (Finset.univ.erase i).erase j, (Polynomial.X - Polynomial.C (d k)) :=
    calc f = (Polynomial.X - Polynomial.C (d i)) *
          ∏ k ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (d k)) :=
          (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
      _ = (Polynomial.X - Polynomial.C (d i)) * ((Polynomial.X - Polynomial.C (d j)) *
          ∏ k ∈ (Finset.univ.erase i).erase j, (Polynomial.X - Polynomial.C (d k))) := by
          congr 1; exact (Finset.mul_prod_erase _ _ hj_mem).symm
      _ = _ := by rw [hij]; ring
  obtain ⟨a, b, hab⟩ := hcop
  have h1 := congrArg (Polynomial.eval (d i)) hab
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one] at h1
  change a.eval (d i) * f.eval (d i) + b.eval (d i) * f.derivative.eval (d i) = 1 at h1
  rw [show f.eval (d i) = 0 by rw [hf_eq]; simp,
    show f.derivative.eval (d i) = 0 by
      rw [hf_eq, Polynomial.derivative_mul, Polynomial.derivative_pow]; simp] at h1
  norm_num at h1

/-- Almost surely, `G ~ stdGaussianMatrix s s` has strictly positive, strictly decreasing singular
values `σ_0 > σ_1 > ... > σ_{s-1} > 0`. -/
theorem ae_strictAnti_decreasingSingularValues_stdGaussianMatrix (s : ℕ) :
    ∀ᵐ G ∂TauCeti.Probability.stdGaussianMatrix s s,
      (∀ k : Fin s, 0 < decreasingSingularValues G k) ∧
        StrictAnti (decreasingSingularValues G) := by
  cases s with
  | zero => exact Filter.Eventually.of_forall fun _ ↦ ⟨fun k ↦ Fin.elim0 k, fun a _ _ ↦ Fin.elim0 a⟩
  | succ m =>
    let s := m + 1
    let Xmat : Matrix (Fin s) (Fin s) (MvPolynomial (Fin s × Fin s) ℝ) :=
      Matrix.of fun i j ↦ MvPolynomial.X (i, j)
    let Wmat := Xmat * Xmatᵀ
    let P_res : MvPolynomial (Fin s × Fin s) ℝ :=
      Polynomial.resultant Wmat.charpoly Wmat.charpoly.derivative s m
    have heval : ∀ x : Fin s × Fin s → ℝ,
        MvPolynomial.eval x P_res =
          Polynomial.resultant
            (((Matrix.of fun i j ↦ x (i, j)) * (Matrix.of fun i j ↦ x (i, j))ᵀ).charpoly)
            (((Matrix.of fun i j ↦ x (i, j)) * (Matrix.of fun i j ↦ x (i, j))ᵀ).charpoly).derivative
            s m := fun x ↦ by
      let G : SqMat s := Matrix.of fun i j ↦ x (i, j)
      have hWmap : Wmat.map (MvPolynomial.eval x) = G * Gᵀ := by
        ext i j; simp [Wmat, Xmat, G, Matrix.mul_apply]
      have hcp : Wmat.charpoly.map (MvPolynomial.eval x) = (G * Gᵀ).charpoly := by
        rw [← Matrix.charpoly_map, hWmap]
      have hcpd : Wmat.charpoly.derivative.map (MvPolynomial.eval x) =
          (G * Gᵀ).charpoly.derivative := by rw [← Polynomial.derivative_map, hcp]
      exact (Polynomial.resultant_map_map Wmat.charpoly Wmat.charpoly.derivative s m
        (MvPolynomial.eval x)).symm.trans (by rw [hcp, hcpd])
    have hres_def : ∀ G : SqMat s,
        Polynomial.resultant (G * Gᵀ).charpoly (G * Gᵀ).charpoly.derivative s m =
          Polynomial.resultant (G * Gᵀ).charpoly (G * Gᵀ).charpoly.derivative := fun G ↦ by
      have hdeg : (G * Gᵀ).charpoly.natDegree = s := by simp [Matrix.charpoly_natDegree_eq_dim]
      have hddeg : (G * Gᵀ).charpoly.derivative.natDegree = m := by
        rw [Polynomial.natDegree_derivative, hdeg]; omega
      congr 1 <;> [exact hdeg.symm; exact hddeg.symm]
    have hP_ne : P_res ≠ 0 := by
      intro h0
      let x₀ : Fin s × Fin s → ℝ := fun p ↦ if p.1 = p.2 then (p.1.val : ℝ) + 1 else 0
      have hW₀ : (Matrix.of fun i j ↦ x₀ (i, j)) * (Matrix.of fun i j ↦ x₀ (i, j))ᵀ =
          Matrix.diagonal (fun i : Fin s ↦ ((i.val : ℝ) + 1) ^ 2) := by
        rw [show (Matrix.of fun i j ↦ x₀ (i, j)) =
            Matrix.diagonal (fun i : Fin s ↦ (i.val : ℝ) + 1) by
          ext i j; simp [x₀, Matrix.diagonal_apply],
          Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
        congr 1; funext i; ring
      have hev0 : MvPolynomial.eval x₀ P_res = 0 := by rw [h0, map_zero]
      rw [heval x₀, hres_def, hW₀, Matrix.charpoly_diagonal] at hev0
      have hinj : Function.Injective (fun i : Fin s ↦ ((i.val : ℝ) + 1) ^ 2) := fun a b hab ↦
        Fin.ext (Nat.cast_injective
          (add_right_cancel ((sq_eq_sq₀ (by positivity) (by positivity)).mp hab)))
      exact Polynomial.resultant_ne_zero _ _ (isCoprime_prod_X_sub_C_deriv hinj) hev0
    have hnull_pi : (Measure.pi fun _ : Fin s × Fin s ↦ gaussianReal 0 1)
        {x | MvPolynomial.eval x P_res = 0} = 0 := by
      have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by norm_num)
      exact MvPolynomial.measure_pi_setOfPred_eval_eq_zero _ P_res hP_ne
    have hae_res : ∀ᵐ G ∂TauCeti.Probability.stdGaussianMatrix s s,
        Polynomial.resultant (G * Gᵀ).charpoly (G * Gᵀ).charpoly.derivative ≠ 0 := by
      have hmp := TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix s s
      refine ae_iff.mpr (by simpa using (show (TauCeti.Probability.stdGaussianMatrix s s)
          {G | Polynomial.resultant (G * Gᵀ).charpoly (G * Gᵀ).charpoly.derivative = 0} = 0 by
        have hpre : {G : SqMat s |
            Polynomial.resultant (G * Gᵀ).charpoly (G * Gᵀ).charpoly.derivative = 0} =
            (fun G (p : Fin s × Fin s) ↦ G p.1 p.2) ⁻¹' {x | MvPolynomial.eval x P_res = 0} := by
          ext G; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
          rw [heval (fun p ↦ G p.1 p.2)]; exact (hres_def G).symm ▸ Iff.rfl
        rw [hpre, hmp.measure_preimage
          (MvPolynomial.measurableSet_setOfPred_eval_eq_zero P_res).nullMeasurableSet, hnull_pi]))
    filter_upwards [ae_isUnit_det_stdGaussianMatrix s, hae_res] with G hunit hres
    have hpos : ∀ k : Fin s, 0 < decreasingSingularValues G k := fun k ↦ by
      rw [decreasingSingularValues_apply, Matrix.singularValue_pos_iff,
        Matrix.rank_of_isUnit G ((Matrix.isUnit_iff_isUnit_det G).mpr hunit), Fintype.card_fin]
      exact k.isLt
    refine ⟨hpos, ?_⟩
    have hcop : IsCoprime (G * Gᵀ).charpoly (G * Gᵀ).charpoly.derivative := by
      by_contra hncop
      exact hres (Polynomial.resultant_eq_zero_iff.mpr
        ⟨Or.inl (Matrix.charpoly_monic _).ne_zero, hncop⟩)
    rw [charpoly_eq_prod_singularValue_sq G] at hcop
    have hinj_sq := injective_of_isCoprime_prod_X_sub_C_deriv hcop
    intro a b hab
    exact lt_of_le_of_ne (decreasingSingularValues_antitone G hab.le) fun heq ↦
      ne_of_lt hab (hinj_sq (by
        simpa [decreasingSingularValues_apply] using congrArg (· ^ 2) heq.symm))

/-- Almost surely, `G ~ stdGaussianMatrix s s` has strictly positive, strictly increasing ordered
singular values `0 < ρ_0 < ρ_1 < ... < ρ_{s-1}`. -/
theorem ae_strictMono_singularValues_stdGaussianMatrix (s : ℕ) :
    ∀ᵐ G ∂TauCeti.Probability.stdGaussianMatrix s s,
      (∀ k : Fin s, 0 < orderedSingularValues G k) ∧ StrictMono (orderedSingularValues G) := by
  filter_upwards [ae_strictAnti_decreasingSingularValues_stdGaussianMatrix s] with G ⟨hpos, hanti⟩
  refine ⟨fun k ↦ by rw [orderedSingularValues_eq_decreasing_rev]; exact hpos k.rev,
    fun a b hab ↦ ?_⟩
  rw [orderedSingularValues_eq_decreasing_rev, orderedSingularValues_eq_decreasing_rev]
  exact hanti (Fin.rev_lt_rev.mpr hab)

/-! ### Section 2: Explicit Borel-measurable SVD and Haar-orthogonal independence -/

private def goodSVDSet (s : ℕ) : Set (SqMat s) :=
  {G | (∀ k : Fin s, 0 < decreasingSingularValues G k) ∧ StrictAnti (decreasingSingularValues G)}

private lemma measurableSet_goodSVDSet (s : ℕ) : MeasurableSet (goodSVDSet s) := by
  have hm := fun k ↦ ((continuous_apply k).comp (continuous_decreasingSingularValues s)).measurable
  have h1 : MeasurableSet {G : SqMat s | ∀ k : Fin s, 0 < decreasingSingularValues G k} := by
    rw [show {G : SqMat s | ∀ k : Fin s, 0 < decreasingSingularValues G k} =
        ⋂ k : Fin s, {G : SqMat s | 0 < decreasingSingularValues G k} by ext; simp]
    exact MeasurableSet.iInter fun k ↦ measurableSet_lt measurable_const (hm k)
  have h2 : MeasurableSet {G : SqMat s | StrictAnti (decreasingSingularValues G)} := by
    rw [show {G : SqMat s | StrictAnti (decreasingSingularValues G)} =
        ⋂ (a : Fin s) (b : Fin s) (_ : a < b),
          {G : SqMat s | decreasingSingularValues G b < decreasingSingularValues G a} by
      ext; simp [StrictAnti]]
    exact MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (hm b) (hm a)
  exact h1.inter h2

private def spectralProjFactor {s : ℕ} (G : SqMat s) (k j : Fin s) : SqMat s :=
  (G.singularValue k ^ 2 - G.singularValue j ^ 2)⁻¹ •
    (G * Gᵀ - G.singularValue j ^ 2 • (1 : SqMat s))

private def spectralProj {s : ℕ} (G : SqMat s) (k : Fin s) : SqMat s :=
  (((List.finRange s).erase k).map (spectralProjFactor G k)).prod

private lemma measurable_spectralProj (s : ℕ) (k : Fin s) :
    Measurable (fun G : SqMat s ↦ spectralProj G k) := by
  have hσ : ∀ r : Fin s, Measurable (fun G : SqMat s ↦ G.singularValue r ^ 2) := fun r ↦
    ((continuous_apply r).comp (continuous_decreasingSingularValues s)).measurable.pow_const 2
  have hW : Measurable (fun G : SqMat s ↦ G * Gᵀ) :=
    (continuous_id.matrix_mul continuous_id.matrix_transpose).measurable
  have hfac : ∀ j : Fin s, Measurable (fun G : SqMat s ↦ spectralProjFactor G k j) := fun j ↦
    Matrix.measurable_iff.mpr fun a b ↦
      (show (fun G : SqMat s ↦ spectralProjFactor G k j a b) = fun G ↦
        (G.singularValue k ^ 2 - G.singularValue j ^ 2)⁻¹ *
          ((G * Gᵀ) a b - G.singularValue j ^ 2 * (1 : SqMat s) a b) by
        funext G; simp [spectralProjFactor]) ▸
      ((hσ k).sub (hσ j)).inv.mul (hW.eval_matrix.sub ((hσ j).mul measurable_const))
  suffices ∀ l : List (Fin s), Measurable (fun G ↦ (l.map (spectralProjFactor G k)).prod) from
    this ((List.finRange s).erase k)
  intro l; induction l with
  | nil => simp only [List.map_nil, List.prod_nil]; exact measurable_const
  | cons j t ih =>
    refine Matrix.measurable_iff.mpr fun a b ↦ ?_
    exact (show (fun G ↦ ((j :: t).map (spectralProjFactor G k)).prod a b) = fun G ↦
        ∑ r : Fin s, spectralProjFactor G k j a r * (t.map (spectralProjFactor G k)).prod r b by
      funext G; simp [List.prod_cons, Matrix.mul_apply]) ▸
      Finset.measurable_sum Finset.univ fun _ _ ↦ (hfac j).eval_matrix.mul ih.eval_matrix

private lemma list_prod_spectralProjFactor_mulVec {s : ℕ} (G : SqMat s) (k : Fin s)
    {v : Fin s → ℝ} {μ : ℝ} (hv : (G * Gᵀ) *ᵥ v = μ • v) :
    ∀ l : List (Fin s), (l.map (spectralProjFactor G k)).prod *ᵥ v =
      (l.map fun j : Fin s ↦ (G.singularValue k ^ 2 - G.singularValue j ^ 2)⁻¹ *
        (μ - G.singularValue j ^ 2)).prod • v
  | [] => by simp
  | j :: t => by
    rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec,
      list_prod_spectralProjFactor_mulVec G k hv t, Matrix.mulVec_smul]
    have hstep : spectralProjFactor G k j *ᵥ v =
        ((G.singularValue k ^ 2 - G.singularValue j ^ 2)⁻¹ * (μ - G.singularValue j ^ 2)) • v := by
      dsimp [spectralProjFactor]
      rw [Matrix.smul_mulVec, Matrix.sub_mulVec, hv, Matrix.smul_mulVec, Matrix.one_mulVec,
        ← sub_smul, smul_smul]
    rw [hstep, smul_smul, List.map_cons, List.prod_cons, mul_comm]

private lemma singularValue_sq_ne {s : ℕ} {G : SqMat s} (hG : G ∈ goodSVDSet s)
    {i j : Fin s} (hij : i ≠ j) : G.singularValue i ^ 2 ≠ G.singularValue j ^ 2 := by
  have hneq : G.singularValue i ≠ G.singularValue j := by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact ne_of_gt (hG.2 hlt)
    · exact absurd rfl hij
    · exact ne_of_lt (hG.2 hgt)
  exact fun hsq ↦ hneq ((sq_eq_sq₀ (Matrix.singularValue_nonneg G i)
    (Matrix.singularValue_nonneg G j)).mp hsq)

private lemma spectralProj_mulVec_eigenvector {s : ℕ} {G : SqMat s}
    (hG : G ∈ goodSVDSet s) (k : Fin s) {v : Fin s → ℝ} {i : Fin s}
    (hv : (G * Gᵀ) *ᵥ v = (G.singularValue i ^ 2) • v) :
    spectralProj G k *ᵥ v = if i = k then v else 0 := by
  rw [spectralProj, list_prod_spectralProjFactor_mulVec G k hv]
  split_ifs with hik
  · subst hik; rw [List.prod_eq_one, one_smul]
    intro x hx; rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
    have hji : i ≠ j := fun h ↦ by subst h; exact (List.nodup_finRange s).not_mem_erase hj
    exact inv_mul_cancel₀ (sub_ne_zero.mpr (singularValue_sq_ne hG hji))
  · rw [List.prod_eq_zero (List.mem_map.mpr
      ⟨i, (List.mem_erase_of_ne hik).mpr (List.mem_finRange i), by simp⟩), zero_smul]

private def svdLeftVec {s : ℕ} (G : SqMat s) (k : Fin s) : Fin s → ℝ :=
  selectMeasurable
    (fun c : Fin s ↦ {G : SqMat s | spectralProj G k *ᵥ Pi.single (M := fun _ ↦ ℝ) c 1 ≠ 0})
    (fun c G ↦ let w := spectralProj G k *ᵥ Pi.single (M := fun _ ↦ ℝ) c 1; ‖WithLp.toLp 2 w‖⁻¹ • w)
    (fun _ ↦ 0) G

private lemma measurable_svdLeftVec (s : ℕ) (k : Fin s) :
    Measurable (fun G : SqMat s ↦ svdLeftVec G k) := by
  have hcol : ∀ c : Fin s,
      Measurable (fun G : SqMat s ↦ spectralProj G k *ᵥ Pi.single (M := fun _ ↦ ℝ) c (1 : ℝ)) :=
    fun c ↦ measurable_pi_iff.mpr fun i ↦
      (show (fun G : SqMat s ↦ (spectralProj G k *ᵥ Pi.single (M := fun _ ↦ ℝ) c 1) i) =
          fun G ↦ spectralProj G k i c by
        funext G; simp [Matrix.mulVec, dotProduct, Pi.single_apply]) ▸
      (measurable_spectralProj s k).eval_matrix
  exact measurable_selectMeasurable (fun c ↦
      (measurableSet_singleton (0 : Fin s → ℝ)).compl.preimage (hcol c))
    (fun c ↦ measurable_pi_iff.mpr fun i ↦ (continuous_norm.measurable.comp
      ((PiLp.continuous_toLp 2 (fun _ : Fin s ↦ ℝ)).measurable.comp (hcol c))).inv.mul
      ((measurable_pi_apply i).comp (hcol c))) measurable_const

private lemma svdLeftVec_props {s : ℕ} {G : SqMat s} (hG : G ∈ goodSVDSet s) (k : Fin s) :
    dotProduct (svdLeftVec G k) (svdLeftVec G k) = 1 ∧
      (G * Gᵀ) *ᵥ svdLeftVec G k = (G.singularValue k ^ 2) • svdLeftVec G k := by
  have hH : (G * Gᵀ).IsHermitian := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_mul_conjTranspose_self G
  let e : Fin s ≃ Fin s :=
    (Fintype.equivOfCardEq (Fintype.card_fin _)).symm.trans (finCongr (Fintype.card_fin s))
  let hv_basis := hH.eigenvectorBasis.reindex e
  let v : Fin s → (Fin s → ℝ) := fun i ↦ (hv_basis i).ofLp
  have hv_eig : ∀ i : Fin s, (G * Gᵀ) *ᵥ v i = (G.singularValue i ^ 2) • v i := fun i ↦ by
    have heig : hH.eigenvalues (e.symm i) = G.singularValue i ^ 2 := by
      have h1 : hH.eigenvalues (e.symm i) =
          hH.eigenvalues₀ (Fin.cast (Fintype.card_fin s).symm i) := by
        dsimp [Matrix.IsHermitian.eigenvalues, e]; congr 1; ext; simp
      rw [h1]; simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (singularValue_sq_eq_eigenvalues₀_mul_transpose G i).symm
    simpa [v, hv_basis, heig] using hH.mulVec_eigenvectorBasis (e.symm i)
  have hP_proj : ∀ x : Fin s → ℝ,
      spectralProj G k *ᵥ x = (hv_basis.repr (WithLp.toLp 2 x) k) • v k := fun x ↦ by
    have hx_eq : x = ∑ i : Fin s, (hv_basis.repr (WithLp.toLp 2 x) i) • v i := by
      simpa [v] using congrArg WithLp.ofLp (hv_basis.sum_repr (WithLp.toLp 2 x)).symm
    conv_lhs => rw [hx_eq]
    rw [Matrix.mulVec_sum]
    simp_rw [Matrix.mulVec_smul, spectralProj_mulVec_eigenvector hG k (hv_eig _)]; simp
  have hex_col : ∃ c : Fin s, spectralProj G k *ᵥ Pi.single (M := fun _ ↦ ℝ) c 1 ≠ 0 := by
    by_contra hall; push Not at hall
    have hP0 : spectralProj G k = 0 := by
      ext i c; simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun (hall c) i
    have hvk_eq : spectralProj G k *ᵥ v k = v k := by
      simpa using spectralProj_mulVec_eigenvector hG k (hv_eig k)
    rw [hP0, Matrix.zero_mulVec] at hvk_eq
    have hnorm := hv_basis.orthonormal.1 k
    rw [show hv_basis k = 0 by ext i; exact (congrFun hvk_eq i).symm, norm_zero] at hnorm
    norm_num at hnorm
  rcases selectMeasurable_spec
    (fun c : Fin s ↦ {G : SqMat s | spectralProj G k *ᵥ Pi.single (M := fun _ ↦ ℝ) c 1 ≠ 0})
    (fun c G ↦ let w := spectralProj G k *ᵥ Pi.single (M := fun _ ↦ ℝ) c 1; ‖WithLp.toLp 2 w‖⁻¹ • w)
    (fun _ ↦ 0) G with ⟨c, hc, heq⟩ | ⟨hnone, _⟩
  · change svdLeftVec G k = _ at heq; rw [heq]
    set w := spectralProj G k *ᵥ Pi.single (M := fun _ ↦ ℝ) c 1
    have hnw : ‖WithLp.toLp 2 w‖ ≠ 0 := norm_ne_zero_iff.mpr fun h0 ↦
      hc (funext fun i ↦ congrArg (fun z : EuclideanSpace ℝ (Fin s) ↦ z i) h0)
    refine ⟨?_, ?_⟩
    · have hdot : dotProduct w w = ‖WithLp.toLp 2 w‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
      rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, hdot]; field_simp [hnw]
    · dsimp only
      have hw : w = (hv_basis.repr (WithLp.toLp 2 (Pi.single (M := fun _ ↦ ℝ) c 1)) k) • v k :=
        hP_proj _
      rw [Matrix.mulVec_smul, hw, Matrix.mulVec_smul, hv_eig k]
      simp only [smul_smul]; congr 1; ring
  · obtain ⟨c, hc⟩ := hex_col; exact absurd hc (hnone c)

private def svdLeftMat {s : ℕ} (G : SqMat s) : SqMat s := Matrix.of fun i k ↦ svdLeftVec G k i

private lemma svdLeftMat_transpose_mul_self {s : ℕ} {G : SqMat s} (hG : G ∈ goodSVDSet s) :
    (svdLeftMat G)ᵀ * svdLeftMat G = 1 := by
  ext j k; rw [Matrix.mul_apply, Matrix.one_apply]
  have hcol : ∑ i : Fin s, (svdLeftMat G)ᵀ j i * svdLeftMat G i k =
      dotProduct (svdLeftVec G j) (svdLeftVec G k) := by simp [svdLeftMat, dotProduct]
  rw [hcol]; split_ifs with hjk
  · subst hjk; exact (svdLeftVec_props hG j).1
  · have hsym : (G * Gᵀ).IsSymm := by simp [Matrix.IsSymm]
    have heq1 : dotProduct (svdLeftVec G j) ((G * Gᵀ) *ᵥ svdLeftVec G k) =
        G.singularValue k ^ 2 * dotProduct (svdLeftVec G j) (svdLeftVec G k) := by
      rw [(svdLeftVec_props hG k).2, dotProduct_smul, smul_eq_mul]
    have heq2 : dotProduct (svdLeftVec G j) ((G * Gᵀ) *ᵥ svdLeftVec G k) =
        G.singularValue j ^ 2 * dotProduct (svdLeftVec G j) (svdLeftVec G k) := by
      rw [hsym.dotProduct_mulVec_comm, (svdLeftVec_props hG j).2, dotProduct_smul,
        smul_eq_mul, dotProduct_comm]
    exact (mul_eq_zero.mp (show (G.singularValue j ^ 2 - G.singularValue k ^ 2) *
      dotProduct (svdLeftVec G j) (svdLeftVec G k) = 0 by linarith)).resolve_left
        (sub_ne_zero.mpr (singularValue_sq_ne hG hjk))

private lemma mul_transpose_mul_svdLeftMat {s : ℕ} {G : SqMat s} (hG : G ∈ goodSVDSet s) :
    (G * Gᵀ) * svdLeftMat G =
      svdLeftMat G * Matrix.diagonal (fun k : Fin s ↦ G.singularValue k ^ 2) := by
  ext i k; rw [Matrix.mul_diagonal]
  rw [show ((G * Gᵀ) * svdLeftMat G) i k = ((G * Gᵀ) *ᵥ svdLeftVec G k) i by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, svdLeftMat], (svdLeftVec_props hG k).2]
  simp [svdLeftMat, mul_comm]

/-- Singular values diagonal vector `svdDiag G = decreasingSingularValues G`. -/
def svdDiag {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) : Fin s → ℝ := decreasingSingularValues G

/-- Definitional unfolding of `svdDiag`. -/
theorem svdDiag_def {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) :
    svdDiag G = decreasingSingularValues G := by rfl

/-- Explicit Borel-measurable left singular vector matrix `svdLeft G ∈ O(s)`, equal to `1`
outside the full-measure locus of distinct positive singular values. -/
def svdLeft {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) : Matrix.orthogonalGroup (Fin s) ℝ :=
  have := Classical.dec (G ∈ goodSVDSet s)
  if hG : G ∈ goodSVDSet s then
    ⟨svdLeftMat G, by
      rw [Matrix.mem_unitaryGroup_iff']
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        svdLeftMat_transpose_mul_self hG⟩
  else 1

/-- Explicit Borel-measurable right singular vector matrix `svdRight G ∈ O(s)`. -/
def svdRight {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) : Matrix.orthogonalGroup (Fin s) ℝ :=
  have := Classical.dec (G ∈ goodSVDSet s)
  if hG : G ∈ goodSVDSet s then
    ⟨Gᵀ * svdLeftMat G * Matrix.diagonal (fun k : Fin s ↦ (G.singularValue k)⁻¹), by
      rw [Matrix.mem_unitaryGroup_iff']
      set Dinv : SqMat s := Matrix.diagonal (fun k : Fin s ↦ (G.singularValue k)⁻¹)
      have h1 : (Gᵀ * svdLeftMat G * Dinv)ᵀ * (Gᵀ * svdLeftMat G * Dinv) =
          Dinv * ((svdLeftMat G)ᵀ * ((G * Gᵀ) * svdLeftMat G)) * Dinv := by
        simp [Matrix.transpose_mul, Dinv, Matrix.mul_assoc]
      change (Gᵀ * svdLeftMat G * Dinv)ᴴ * (Gᵀ * svdLeftMat G * Dinv) = 1
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, h1, mul_transpose_mul_svdLeftMat hG,
        ← Matrix.mul_assoc (svdLeftMat G)ᵀ, svdLeftMat_transpose_mul_self hG, Matrix.one_mul,
        Matrix.mul_assoc]
      simp only [Dinv, Matrix.diagonal_mul_diagonal]
      ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with hij
      · subst hij; have hpos : G.singularValue i ≠ 0 := ne_of_gt (hG.1 i); field_simp [hpos]
      · rfl⟩
  else 1

/-- `svdLeft` is Borel measurable. -/
theorem measurable_svdLeft (s : ℕ) : Measurable (svdLeft (s := s)) := by
  classical
  refine Measurable.subtype_mk ?_
  have hmat : Measurable (svdLeftMat (s := s)) :=
    Matrix.measurable_iff.mpr fun i k ↦ (measurable_pi_apply i).comp (measurable_svdLeftVec s k)
  exact (show (fun G : SqMat s ↦ (svdLeft G : SqMat s)) =
      fun G ↦ if G ∈ goodSVDSet s then svdLeftMat G else 1 by
    funext G; dsimp [svdLeft]; split_ifs <;> rfl) ▸
    Measurable.ite (measurableSet_goodSVDSet s) hmat measurable_const

/-- `svdRight` is Borel measurable. -/
theorem measurable_svdRight (s : ℕ) : Measurable (svdRight (s := s)) := by
  classical
  refine Measurable.subtype_mk ?_
  have hL : Measurable (svdLeftMat (s := s)) :=
    Matrix.measurable_iff.mpr fun i k ↦ (measurable_pi_apply i).comp (measurable_svdLeftVec s k)
  have hmat : Measurable (fun G : SqMat s ↦
      Gᵀ * svdLeftMat G * Matrix.diagonal (fun k : Fin s ↦ (G.singularValue k)⁻¹)) :=
    Matrix.measurable_iff.mpr fun i j ↦
      (show (fun G : SqMat s ↦
          (Gᵀ * svdLeftMat G * Matrix.diagonal (fun k : Fin s ↦ (G.singularValue k)⁻¹)) i j) =
          fun G ↦ (∑ r : Fin s, G r i * svdLeftMat G r j) * (G.singularValue j)⁻¹ by
        funext G; rw [Matrix.mul_diagonal]; simp [Matrix.mul_apply]) ▸
      (Finset.measurable_sum Finset.univ fun _ _ ↦ Matrix.measurable_apply.mul hL.eval_matrix).mul
        (((continuous_apply j).comp (continuous_decreasingSingularValues s)).measurable.inv)
  exact (show (fun G : SqMat s ↦ (svdRight G : SqMat s)) = fun G ↦ if G ∈ goodSVDSet s then
      Gᵀ * svdLeftMat G * Matrix.diagonal (fun k : Fin s ↦ (G.singularValue k)⁻¹) else 1 by
    funext G; dsimp [svdRight]; split_ifs <;> rfl) ▸
    Measurable.ite (measurableSet_goodSVDSet s) hmat measurable_const

/-- On the full-measure locus of distinct positive singular values,
`svdLeft G * diagonal (svdDiag G) * (svdRight G)ᵀ = G`. -/
theorem ae_svdLeft_mul_diag_mul_svdRight_transpose_eq (s : ℕ) :
    ∀ᵐ G ∂TauCeti.Probability.stdGaussianMatrix s s,
      (svdLeft G : Matrix (Fin s) (Fin s) ℝ) * Matrix.diagonal (svdDiag G) *
        (svdRight G : Matrix (Fin s) (Fin s) ℝ)ᵀ = G := by
  classical
  filter_upwards [ae_strictAnti_decreasingSingularValues_stdGaussianMatrix s] with G hG
  have hmem : G ∈ goodSVDSet s := hG
  rw [show (svdLeft G : SqMat s) = svdLeftMat G by dsimp [svdLeft]; simp [hmem],
    show (svdRight G : SqMat s) = Gᵀ * svdLeftMat G *
      Matrix.diagonal (fun k : Fin s ↦ (G.singularValue k)⁻¹) by dsimp [svdRight]; simp [hmem],
    svdDiag_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
    Matrix.transpose_transpose]
  have hUU : svdLeftMat G * (svdLeftMat G)ᵀ = 1 :=
    mul_eq_one_comm.mp (svdLeftMat_transpose_mul_self hmem)
  have hDD : Matrix.diagonal (decreasingSingularValues G) *
      Matrix.diagonal (fun k : Fin s ↦ (G.singularValue k)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply, decreasingSingularValues_apply]
    split_ifs with hij
    · subst hij; exact mul_inv_cancel₀ (ne_of_gt (hG.1 i))
    · rfl
  simp only [← Matrix.mul_assoc]; rw [Matrix.mul_assoc (svdLeftMat G), hDD, Matrix.mul_one,
    hUU, Matrix.one_mul]

private lemma measurable_entry_orth (s : ℕ) (i j : Fin s) :
    Measurable (fun Q : Orth s ↦ (Q : SqMat s) i j) :=
  (Matrix.measurable_apply (i := i) (j := j)).comp measurable_subtypeVal

private lemma measurable_mul_orthogonalGroup (s : ℕ) :
    Measurable (fun p : Orth s × Orth s ↦ p.1 * p.2) :=
  Measurable.subtype_mk (Matrix.measurable_iff.mpr fun i j ↦ by
    convert Finset.measurable_sum Finset.univ fun r _ ↦
      ((measurable_entry_orth s i r).comp measurable_fst).mul
        ((measurable_entry_orth s r j).comp measurable_snd) using 1
    funext p; exact Matrix.mul_apply)

private lemma measurable_inv_orthogonalGroup (s : ℕ) :
    Measurable (Inv.inv : Orth s → Orth s) :=
  Measurable.subtype_mk (Matrix.measurable_iff.mpr fun i j ↦ by
    convert measurable_entry_orth s j i using 1; funext Q; rfl)

private lemma measurable_mulVec_single_orth (s : ℕ) (k : Fin s) :
    Measurable (fun Q : Orth s ↦ (Q : SqMat s) *ᵥ Pi.single (M := fun _ ↦ ℝ) k 1) :=
  measurable_pi_iff.mpr fun i ↦ by
    convert measurable_entry_orth s i k using 1
    funext Q; simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma measurable_transpose_mulVec_single_orth (s : ℕ) (k : Fin s) :
    Measurable (fun Q : Orth s ↦ (Q : SqMat s)ᵀ *ᵥ Pi.single (M := fun _ ↦ ℝ) k 1) :=
  measurable_pi_iff.mpr fun i ↦ by
    convert measurable_entry_orth s k i using 1
    funext Q; simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma map_svd_triple_eq (s : ℕ) :
    let P := (haarOrthogonalMeasure s).prod
      ((haarOrthogonalMeasure s).prod (TauCeti.Probability.stdGaussianMatrix s s))
    P.map (fun ω ↦ (ω.1 * svdLeft ω.2.2, (ω.2.1 * svdRight ω.2.2,
        decreasingSingularValues ω.2.2))) =
      (haarOrthogonalMeasure s).prod ((haarOrthogonalMeasure s).prod
        ((TauCeti.Probability.stdGaussianMatrix s s).map decreasingSingularValues)) := by
  intro P; let μ := haarOrthogonalMeasure s; let ν := TauCeti.Probability.stdGaussianMatrix s s
  let Φ : Orth s × Orth s × SqMat s → Orth s × Orth s × (Fin s → ℝ) :=
    fun ω ↦ (ω.1 * svdLeft ω.2.2, (ω.2.1 * svdRight ω.2.2, decreasingSingularValues ω.2.2))
  have hΦ : Measurable Φ :=
    ((measurable_mul_orthogonalGroup s).comp
      (measurable_fst.prodMk
        ((measurable_svdLeft s).comp (measurable_snd.comp measurable_snd)))).prodMk
      (((measurable_mul_orthogonalGroup s).comp
        ((measurable_fst.comp measurable_snd).prodMk
          ((measurable_svdRight s).comp (measurable_snd.comp measurable_snd)))).prodMk
        ((measurable_decreasingSingularValues s).comp (measurable_snd.comp measurable_snd)))
  ext S hS; rw [Measure.map_apply hΦ hS, Measure.prod_apply (hΦ hS)]
  have h1 : ∀ Q₁, (μ.prod ν) (Prod.mk Q₁ ⁻¹' (Φ ⁻¹' S)) =
      ∫⁻ G, ∫⁻ Q₂, S.indicator 1
        (Q₁ * svdLeft G, (Q₂ * svdRight G, decreasingSingularValues G)) ∂μ ∂ν := fun Q₁ ↦ by
    have hp := (hΦ hS).preimage (measurable_prodMk_left (x := Q₁))
    rw [Measure.prod_apply_symm hp]; refine lintegral_congr fun G ↦ ?_
    rw [← lintegral_indicator_one (hp.preimage measurable_prodMk_right)]; rfl
  refine (lintegral_congr h1).trans ?_
  have hmL : Measurable (fun p : Orth s × SqMat s ↦ ∫⁻ Q₂, S.indicator 1
      (p.1 * svdLeft p.2, (Q₂ * svdRight p.2, decreasingSingularValues p.2)) ∂μ) :=
    Measurable.lintegral_prod_right' ((measurable_const.indicator hS).comp
      (((measurable_mul_orthogonalGroup s).comp ((measurable_fst.comp measurable_fst).prodMk
            ((measurable_svdLeft s).comp (measurable_snd.comp measurable_fst)))).prodMk
        (((measurable_mul_orthogonalGroup s).comp (measurable_snd.prodMk
            ((measurable_svdRight s).comp (measurable_snd.comp measurable_fst)))).prodMk
          ((measurable_decreasingSingularValues s).comp (measurable_snd.comp measurable_fst)))))
  rw [lintegral_lintegral_swap hmL.aemeasurable]
  have hstep : (∫⁻ G, ∫⁻ Q₁, ∫⁻ Q₂, S.indicator 1
        (Q₁ * svdLeft G, (Q₂ * svdRight G, decreasingSingularValues G)) ∂μ ∂μ ∂ν) =
      ∫⁻ G, ∫⁻ Q₁, ∫⁻ Q₂, S.indicator 1
        (Q₁, (Q₂, decreasingSingularValues G)) ∂μ ∂μ ∂ν := by
    refine lintegral_congr fun G ↦ ?_
    rw [lintegral_mul_right_eq_self (μ := μ)
      (fun Q₁ ↦ ∫⁻ Q₂, S.indicator 1 (Q₁, (Q₂ * svdRight G, decreasingSingularValues G)) ∂μ)
      (svdLeft G)]
    exact lintegral_congr fun Q₁ ↦ lintegral_mul_right_eq_self (μ := μ)
      (fun Q₂ ↦ S.indicator 1 (Q₁, (Q₂, decreasingSingularValues G))) (svdRight G)
  rw [hstep]
  have hmR : Measurable (fun p : SqMat s × Orth s ↦
      ∫⁻ Q₂, S.indicator 1 (p.2, (Q₂, decreasingSingularValues p.1)) ∂μ) :=
    Measurable.lintegral_prod_right' ((measurable_const.indicator hS).comp
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.prodMk
        ((measurable_decreasingSingularValues s).comp (measurable_fst.comp measurable_fst)))))
  rw [lintegral_lintegral_swap hmR.aemeasurable, Measure.prod_apply hS]
  refine lintegral_congr fun Q₁ ↦ ?_
  have hS1 : MeasurableSet (Prod.mk Q₁ ⁻¹' S) := hS.preimage measurable_prodMk_left
  have hmeas_int : Measurable (fun σ : Fin s → ℝ ↦ ∫⁻ Q₂, S.indicator 1 (Q₁, (Q₂, σ)) ∂μ) :=
    Measurable.lintegral_prod_right' ((measurable_const.indicator hS).comp
      (measurable_const.prodMk (measurable_snd.prodMk measurable_fst)))
  have hmeas_eq : (fun σ : Fin s → ℝ ↦ μ ((Prod.mk · σ) ⁻¹' (Prod.mk Q₁ ⁻¹' S))) =
      fun σ ↦ ∫⁻ Q₂, S.indicator 1 (Q₁, (Q₂, σ)) ∂μ :=
    funext fun σ ↦ by rw [← lintegral_indicator_one (hS1.preimage measurable_prodMk_right)]; rfl
  rw [Measure.prod_apply_symm hS1,
    lintegral_map (hmeas_eq ▸ hmeas_int) (measurable_decreasingSingularValues s)]
  exact lintegral_congr fun G ↦ by
    rw [← lintegral_indicator_one (hS1.preimage measurable_prodMk_right)]; rfl

private lemma laws_indep_of_map_prod3 {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {P : Measure Ω} {μ : Measure α} {ν : Measure β}
    {ρ : Measure γ} [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} (hX : Measurable X)
    (hY : Measurable Y) (hZ : Measurable Z)
    (ht : P.map (fun ω ↦ (X ω, (Y ω, Z ω))) = μ.prod (ν.prod ρ)) :
    HasLaw X μ P ∧ HasLaw Y ν P ∧ HasLaw Z ρ P ∧ IndepFun (fun ω ↦ (X ω, Y ω)) Z P ∧
      IndepFun X Y P ∧ IndepFun X (fun ω ↦ (Y ω, Z ω)) P ∧
      IndepFun Y (fun ω ↦ (X ω, Z ω)) P := by
  have hT : Measurable (fun ω ↦ (X ω, (Y ω, Z ω))) := hX.prodMk (hY.prodMk hZ)
  have hXL : HasLaw X μ P := ⟨hX.aemeasurable, by
    rw [show X = Prod.fst ∘ (fun ω ↦ (X ω, (Y ω, Z ω))) from rfl,
      ← Measure.map_map measurable_fst hT, ht, Measure.map_fst_prod, measure_univ, one_smul]⟩
  have hYZ : P.map (fun ω ↦ (Y ω, Z ω)) = ν.prod ρ := by
    rw [show (fun ω ↦ (Y ω, Z ω)) = Prod.snd ∘ (fun ω ↦ (X ω, (Y ω, Z ω))) from rfl,
      ← Measure.map_map measurable_snd hT, ht, Measure.map_snd_prod, measure_univ, one_smul]
  have hYL : HasLaw Y ν P := ⟨hY.aemeasurable, by
    rw [show Y = Prod.fst ∘ (fun ω ↦ (Y ω, Z ω)) from rfl,
      ← Measure.map_map measurable_fst (hY.prodMk hZ), hYZ, Measure.map_fst_prod,
      measure_univ, one_smul]⟩
  have hZL : HasLaw Z ρ P := ⟨hZ.aemeasurable, by
    rw [show Z = Prod.snd ∘ (fun ω ↦ (Y ω, Z ω)) from rfl,
      ← Measure.map_map measurable_snd (hY.prodMk hZ), hYZ, Measure.map_snd_prod,
      measure_univ, one_smul]⟩
  have hXY : P.map (fun ω ↦ (X ω, Y ω)) = μ.prod ν := by
    rw [show (fun ω ↦ (X ω, Y ω)) = Prod.map id Prod.fst ∘ (fun ω ↦ (X ω, (Y ω, Z ω))) from rfl,
      ← Measure.map_map (measurable_id.prodMap measurable_fst) hT, ht,
      ← Measure.map_prod_map μ (ν.prod ρ) measurable_id measurable_fst, Measure.map_id,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hXZ : P.map (fun ω ↦ (X ω, Z ω)) = μ.prod ρ := by
    rw [show (fun ω ↦ (X ω, Z ω)) = Prod.map id Prod.snd ∘ (fun ω ↦ (X ω, (Y ω, Z ω))) from rfl,
      ← Measure.map_map (measurable_id.prodMap measurable_snd) hT, ht,
      ← Measure.map_prod_map μ (ν.prod ρ) measurable_id measurable_snd, Measure.map_id,
      Measure.map_snd_prod, measure_univ, one_smul]
  refine ⟨hXL, hYL, hZL, ?_,
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mpr
      (by rw [hXY, hXL.map_eq, hYL.map_eq]),
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable (hY.prodMk hZ).aemeasurable).mpr
      (by rw [ht, hXL.map_eq, hYZ]), ?_⟩
  · rw [indepFun_iff_map_prod_eq_prod_map_map (hX.prodMk hY).aemeasurable hZ.aemeasurable,
      hXY, hZL.map_eq, show (fun ω ↦ ((X ω, Y ω), Z ω)) =
        (MeasurableEquiv.prodAssoc).symm ∘ (fun ω ↦ (X ω, (Y ω, Z ω))) from rfl,
      ← Measure.map_map (MeasurableEquiv.prodAssoc).symm.measurable hT, ht]
    exact (MeasureTheory.measurePreserving_prodAssoc μ ν ρ).symm.map_eq
  · rw [indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable (hX.prodMk hZ).aemeasurable,
      hYL.map_eq, hXZ]
    have hsw : MeasurePreserving (fun t : α × β × γ ↦ (t.2.1, (t.1, t.2.2)))
        (μ.prod (ν.prod ρ)) (ν.prod (μ.prod ρ)) :=
      (MeasureTheory.measurePreserving_prodAssoc ν μ ρ).comp
        (((Measure.measurePreserving_swap (μ := μ) (ν := ν)).prod (MeasurePreserving.id ρ)).comp
          (MeasureTheory.measurePreserving_prodAssoc μ ν ρ).symm)
    rw [show (fun ω ↦ (Y ω, (X ω, Z ω))) =
        (fun t ↦ (t.2.1, (t.1, t.2.2))) ∘ (fun ω ↦ (X ω, (Y ω, Z ω))) from rfl,
      ← Measure.map_map hsw.measurable hT, ht, hsw.map_eq]

/-- **Haar-orthogonal SVD independence for square Gaussian matrices.** -/
theorem exists_haar_svd_stdGaussianMatrix (s : ℕ) :
    let P := (haarOrthogonalMeasure s).prod
      ((haarOrthogonalMeasure s).prod (TauCeti.Probability.stdGaussianMatrix s s))
    let U : Matrix.orthogonalGroup (Fin s) ℝ × Matrix.orthogonalGroup (Fin s) ℝ ×
        Matrix (Fin s) (Fin s) ℝ → Matrix.orthogonalGroup (Fin s) ℝ :=
      fun ω ↦ ω.1 * svdLeft ω.2.2
    let V : Matrix.orthogonalGroup (Fin s) ℝ × Matrix.orthogonalGroup (Fin s) ℝ ×
        Matrix (Fin s) (Fin s) ℝ → Matrix.orthogonalGroup (Fin s) ℝ :=
      fun ω ↦ ω.2.1 * svdRight ω.2.2
    let σ : Matrix.orthogonalGroup (Fin s) ℝ × Matrix.orthogonalGroup (Fin s) ℝ ×
        Matrix (Fin s) (Fin s) ℝ → (Fin s → ℝ) :=
      fun ω ↦ decreasingSingularValues ω.2.2
    HasLaw (fun ω ↦ (U ω : Matrix (Fin s) (Fin s) ℝ) * Matrix.diagonal (σ ω) *
        (V ω : Matrix (Fin s) (Fin s) ℝ)ᵀ)
      (TauCeti.Probability.stdGaussianMatrix s s) P ∧
    HasLaw U (haarOrthogonalMeasure s) P ∧
    HasLaw V (haarOrthogonalMeasure s) P ∧
    HasLaw σ ((TauCeti.Probability.stdGaussianMatrix s s).map decreasingSingularValues) P ∧
    IndepFun (fun ω ↦ (U ω, V ω)) σ P ∧
    IndepFun U V P ∧
    IndepFun U (fun ω ↦ (V ω, σ ω)) P ∧
    IndepFun V (fun ω ↦ (U ω, σ ω)) P := by
  intro P U V σ
  let μ := haarOrthogonalMeasure s; let ν := TauCeti.Probability.stdGaussianMatrix s s
  have hU_m : Measurable U := (measurable_mul_orthogonalGroup s).comp
    (measurable_fst.prodMk ((measurable_svdLeft s).comp (measurable_snd.comp measurable_snd)))
  have hV_m : Measurable V := (measurable_mul_orthogonalGroup s).comp
    ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_svdRight s).comp (measurable_snd.comp measurable_snd)))
  have hσ_m : Measurable σ :=
    (measurable_decreasingSingularValues s).comp (measurable_snd.comp measurable_snd)
  have hrec_m : Measurable (fun ω ↦ (U ω : SqMat s) * Matrix.diagonal (σ ω) * (V ω : SqMat s)ᵀ) :=
    Matrix.measurable_iff.mpr fun i j ↦ by
      convert Finset.measurable_sum Finset.univ fun r _ ↦
        ((measurable_entry_orth s i r).comp hU_m).mul
          (((measurable_pi_apply r).comp hσ_m).mul
            ((measurable_entry_orth s j r).comp hV_m)) using 1
      funext ω; rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [Matrix.mul_diagonal, Matrix.transpose_apply, mul_assoc]; rfl
  refine ⟨⟨hrec_m.aemeasurable, ?_⟩,
    laws_indep_of_map_prod3 hU_m hV_m hσ_m (map_svd_triple_eq s)⟩
  let rot : Orth s × Orth s × SqMat s → SqMat s :=
    fun ω ↦ (ω.1 : SqMat s) * ω.2.2 * (ω.2.1 : SqMat s)ᵀ
  have hae_eq :
      (fun ω ↦ (U ω : SqMat s) * Matrix.diagonal (σ ω) * (V ω : SqMat s)ᵀ) =ᵐ[P] rot := by
    have hP_ae := ((measurePreserving_snd (μ := μ) (ν := ν)).comp
      (measurePreserving_snd (μ := μ) (ν := μ.prod ν))).quasiMeasurePreserving.ae
      (ae_svdLeft_mul_diag_mul_svdRight_transpose_eq s)
    filter_upwards [hP_ae] with ω hω
    dsimp only [Function.comp_apply] at hω
    calc ((ω.1 : SqMat s) * (svdLeft ω.2.2 : SqMat s)) * Matrix.diagonal (svdDiag ω.2.2) *
          ((ω.2.1 : SqMat s) * (svdRight ω.2.2 : SqMat s))ᵀ
        = (ω.1 : SqMat s) * ((svdLeft ω.2.2 : SqMat s) * Matrix.diagonal (svdDiag ω.2.2) *
            (svdRight ω.2.2 : SqMat s)ᵀ) * (ω.2.1 : SqMat s)ᵀ := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = rot ω := by rw [hω]
  rw [Measure.map_congr hae_eq]
  have hrot_m : Measurable rot := Matrix.measurable_iff.mpr fun i j ↦
    (show (fun ω : Orth s × Orth s × SqMat s ↦ rot ω i j) = fun ω ↦
        ∑ r : Fin s, (∑ a : Fin s, (ω.1 : SqMat s) i a * ω.2.2 a r) * (ω.2.1 : SqMat s) j r by
      funext ω; simp [rot, Matrix.mul_apply]) ▸
    Finset.measurable_sum Finset.univ fun r _ ↦ (Finset.measurable_sum Finset.univ fun a _ ↦
      ((measurable_entry_orth s i a).comp measurable_fst).mul
        ((Matrix.measurable_apply (i := a) (j := r)).comp
          (measurable_snd.comp measurable_snd))).mul
      ((measurable_entry_orth s j r).comp (measurable_fst.comp measurable_snd))
  ext A hA; rw [Measure.map_apply hrot_m hA, Measure.prod_apply (hrot_m hA)]
  refine (lintegral_congr fun Q₁ ↦ ?_).trans (by rw [lintegral_const, measure_univ, mul_one])
  rw [Measure.prod_apply ((hrot_m hA).preimage measurable_prodMk_left)]
  refine (lintegral_congr fun Q₂ ↦ ?_).trans (by rw [lintegral_const, measure_univ, mul_one])
  have hQ₁ : (Q₁ : SqMat s)ᵀ * (Q₁ : SqMat s) = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp Q₁.property
  have hQ₂ : ((Q₂ : SqMat s)ᵀ)ᵀ * (Q₂ : SqMat s)ᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp Q₂.property
  exact ((TauCeti.Probability.measurePreserving_mul_right_stdGaussianMatrix (m := s) hQ₂).comp
    (TauCeti.Probability.measurePreserving_mul_left_stdGaussianMatrix (n := s)
      hQ₁)).measure_preimage hA.nullMeasurableSet

/-- Under `haarOrthogonalMeasure s`, every column `Q *ᵥ Pi.single k 1` has the same law as
column `j` (`Q *ᵥ Pi.single j 1`). -/
theorem map_mulVec_single_haarOrthogonalMeasure (s : ℕ) (j k : Fin s) :
    (haarOrthogonalMeasure s).map
        (fun Q : Matrix.orthogonalGroup (Fin s) ℝ ↦
          (Q : Matrix (Fin s) (Fin s) ℝ) *ᵥ Pi.single (M := fun _ ↦ ℝ) k 1) =
      (haarOrthogonalMeasure s).map
        (fun Q : Matrix.orthogonalGroup (Fin s) ℝ ↦
          (Q : Matrix (Fin s) (Fin s) ℝ) *ᵥ Pi.single (M := fun _ ↦ ℝ) j 1) := by
  let σ : Equiv.Perm (Fin s) := Equiv.swap j k
  let P : Orth s := ⟨σ.permMatrix ℝ, Matrix.permMatrix_mem_orthogonalGroup ℝ σ⟩
  have hcol : ∀ Q : Orth s, ((Q * P : Orth s) : SqMat s) *ᵥ Pi.single (M := fun _ ↦ ℝ) j 1 =
      (Q : SqMat s) *ᵥ Pi.single (M := fun _ ↦ ℝ) k 1 := fun Q ↦ by
    change ((Q : SqMat s) * σ.permMatrix ℝ) *ᵥ Pi.single (M := fun _ ↦ ℝ) j 1 = _
    rw [← Matrix.mulVec_mulVec]; congr 1; ext i
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, Equiv.Perm.permMatrix,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, σ]
    by_cases hik : k = i
    · subst hik; simp
    · simp [Equiv.swap_apply_def]; split_ifs <;> simp_all
  have hmulP : Measurable (fun Q : Orth s ↦ Q * P) :=
    (measurable_mul_orthogonalGroup s).comp (measurable_id.prodMk measurable_const)
  rw [show (fun Q : Orth s ↦ (Q : SqMat s) *ᵥ Pi.single (M := fun _ ↦ ℝ) k 1) =
        (fun Q : Orth s ↦ (Q : SqMat s) *ᵥ Pi.single (M := fun _ ↦ ℝ) j 1) ∘ (· * P) from
      funext fun Q ↦ (hcol Q).symm,
    ← Measure.map_map (measurable_mulVec_single_orth s j) hmulP,
    MeasureTheory.map_mul_right_eq_self (haarOrthogonalMeasure s) P]

/-- Under `haarOrthogonalMeasure s`, every row `Qᵀ *ᵥ Pi.single k 1` has the same law as
column `j` (`Q *ᵥ Pi.single j 1`). -/
theorem map_transpose_mulVec_single_haarOrthogonalMeasure (s : ℕ) (j k : Fin s) :
    (haarOrthogonalMeasure s).map
        (fun Q : Matrix.orthogonalGroup (Fin s) ℝ ↦
          (Q : Matrix (Fin s) (Fin s) ℝ)ᵀ *ᵥ Pi.single (M := fun _ ↦ ℝ) k 1) =
      (haarOrthogonalMeasure s).map
        (fun Q : Matrix.orthogonalGroup (Fin s) ℝ ↦
          (Q : Matrix (Fin s) (Fin s) ℝ) *ᵥ Pi.single (M := fun _ ↦ ℝ) j 1) := by
  rw [show (fun Q : Orth s ↦ (Q : SqMat s)ᵀ *ᵥ Pi.single (M := fun _ ↦ ℝ) k 1) =
        (fun Q : Orth s ↦ (Q : SqMat s) *ᵥ Pi.single (M := fun _ ↦ ℝ) k 1) ∘ Inv.inv from
      funext fun Q ↦ by
        change _ = (star (Q : SqMat s)) *ᵥ _
        simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial],
    ← Measure.map_map (measurable_mulVec_single_orth s k) (measurable_inv_orthogonalGroup s),
    Measure.map_inv_eq_self, map_mulVec_single_haarOrthogonalMeasure s j k]

/-- In the Haar SVD of a square `(s + 1) × (s + 1)` Gaussian matrix, both the last column
`U *ᵥ Pi.single (Fin.last s) 1` and the last row `Uᵀ *ᵥ Pi.single (Fin.last s) 1` have the Haar
sphere law (same law as column `0` of `haarOrthogonalMeasure (s + 1)`) and are independent of the
singular-value spectrum `σ`. -/
theorem hasLaw_svd_col_and_indep_singularValues (s : ℕ) :
    let P := (haarOrthogonalMeasure (s + 1)).prod
      ((haarOrthogonalMeasure (s + 1)).prod (TauCeti.Probability.stdGaussianMatrix (s + 1) (s + 1)))
    let U : Matrix.orthogonalGroup (Fin (s + 1)) ℝ × Matrix.orthogonalGroup (Fin (s + 1)) ℝ ×
        Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ → Matrix.orthogonalGroup (Fin (s + 1)) ℝ :=
      fun ω ↦ ω.1 * svdLeft ω.2.2
    let σ : Matrix.orthogonalGroup (Fin (s + 1)) ℝ × Matrix.orthogonalGroup (Fin (s + 1)) ℝ ×
        Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ → (Fin (s + 1) → ℝ) :=
      fun ω ↦ decreasingSingularValues ω.2.2
    let sphereLaw := (haarOrthogonalMeasure (s + 1)).map
      (fun Q : Matrix.orthogonalGroup (Fin (s + 1)) ℝ ↦
        (Q : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ) *ᵥ Pi.single (M := fun _ ↦ ℝ) 0 1)
    HasLaw (fun ω ↦ (U ω : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ) *ᵥ
        Pi.single (M := fun _ ↦ ℝ) (Fin.last s) 1) sphereLaw P ∧
    HasLaw (fun ω ↦ (U ω : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ)ᵀ *ᵥ
        Pi.single (M := fun _ ↦ ℝ) (Fin.last s) 1) sphereLaw P ∧
    IndepFun (fun ω ↦ (U ω : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ) *ᵥ
        Pi.single (M := fun _ ↦ ℝ) (Fin.last s) 1) σ P ∧
    IndepFun (fun ω ↦ (U ω : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ)ᵀ *ᵥ
        Pi.single (M := fun _ ↦ ℝ) (Fin.last s) 1) σ P := by
  intro P U σ sphereLaw
  obtain ⟨_, hU_law, _, _, _, _, hU_Vσ, _⟩ := exists_haar_svd_stdGaussianMatrix (s + 1)
  have hcol_m := measurable_mulVec_single_orth (s + 1) (Fin.last s)
  have hrow_m := measurable_transpose_mulVec_single_orth (s + 1) (Fin.last s)
  have hU_σ : IndepFun U σ P := hU_Vσ.comp measurable_id measurable_snd
  refine ⟨⟨hcol_m.aemeasurable.comp_aemeasurable hU_law.aemeasurable, ?_⟩,
    ⟨hrow_m.aemeasurable.comp_aemeasurable hU_law.aemeasurable, ?_⟩,
    hU_σ.comp hcol_m measurable_id, hU_σ.comp hrow_m measurable_id⟩
  · rw [show (fun ω ↦ (U ω : SqMat (s + 1)) *ᵥ Pi.single (M := fun _ ↦ ℝ) (Fin.last s) 1) =
        (fun Q : Orth (s + 1) ↦ (Q : SqMat (s + 1)) *ᵥ
          Pi.single (M := fun _ ↦ ℝ) (Fin.last s) 1) ∘ U from rfl,
      ← AEMeasurable.map_map_of_aemeasurable hcol_m.aemeasurable hU_law.aemeasurable,
      hU_law.map_eq, map_mulVec_single_haarOrthogonalMeasure (s + 1) 0 (Fin.last s)]
  · rw [show (fun ω ↦ (U ω : SqMat (s + 1))ᵀ *ᵥ Pi.single (M := fun _ ↦ ℝ) (Fin.last s) 1) =
        (fun Q : Orth (s + 1) ↦ (Q : SqMat (s + 1))ᵀ *ᵥ
          Pi.single (M := fun _ ↦ ℝ) (Fin.last s) 1) ∘ U from rfl,
      ← AEMeasurable.map_map_of_aemeasurable hrow_m.aemeasurable hU_law.aemeasurable,
      hU_law.map_eq, map_transpose_mulVec_single_haarOrthogonalMeasure (s + 1) 0 (Fin.last s)]

end HaarSVD

/-! ### Section 3: Non-degenerate concrete witness -/

section Witness

/-- Non-degenerate `2 × 2` concrete witness (`D = Matrix.diagonal ![3, 1]`): verifies exact values
of `decreasingSingularValues`, `orderedSingularValues`, `StrictAnti`, and `StrictMono`. -/
theorem decreasingSingularValues_diag_fin_two_witness :
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 1]
    decreasingSingularValues D 0 = 3 ∧
    decreasingSingularValues D 1 = 1 ∧
    orderedSingularValues D 0 = 1 ∧
    orderedSingularValues D 1 = 3 ∧
    StrictAnti (decreasingSingularValues D) ∧
    StrictMono (orderedSingularValues D) := by
  intro D
  have hDD : D * Dᵀ = Matrix.diagonal (![9, 1] : Fin 2 → ℝ) := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; fin_cases i <;> norm_num
  have hcp := charpoly_eq_prod_singularValue_sq D
  rw [hDD, Matrix.charpoly_diagonal, Fin.prod_univ_two, Fin.prod_univ_two] at hcp
  have h9 := congrArg (Polynomial.eval 9) hcp
  have h1 := congrArg (Polynomial.eval 1) hcp
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one, sub_self, zero_mul,
    mul_zero] at h9 h1
  have hsqle : D.singularValue 1 ^ 2 ≤ D.singularValue 0 ^ 2 :=
    pow_le_pow_left₀ (Matrix.singularValue_nonneg D 1)
      (Matrix.singularValue_antitone D (by decide)) 2
  have hsq : D.singularValue 0 ^ 2 = 9 ∧ D.singularValue 1 ^ 2 = 1 := by
    rcases mul_eq_zero.mp h9.symm with h | h <;> rcases mul_eq_zero.mp h1.symm with h' | h' <;>
      exact ⟨by linarith, by linarith⟩
  have hσ0 : D.singularValue 0 = 3 := by nlinarith [Matrix.singularValue_nonneg D 0, hsq.1]
  have hσ1 : D.singularValue 1 = 1 := by nlinarith [Matrix.singularValue_nonneg D 1, hsq.2]
  have hlt : D.singularValue 1 < D.singularValue 0 := by linarith
  refine ⟨hσ0, hσ1, hσ1, hσ0, fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩
  · fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | exact hlt
  · fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | exact hlt

end Witness

end ProbabilityTheory
