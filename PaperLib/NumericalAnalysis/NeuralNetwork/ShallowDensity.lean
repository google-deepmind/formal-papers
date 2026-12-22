module

public import PaperLib.Analysis.Approximation.ShallowNetwork.Basic
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.RingTheory.MvPolynomial.Polarization

/-!
# Shallow Density Helpers: Mollification, Riemann Sums, and Multivariate Polynomial Synthesis

This helper module provides the single-hidden-layer (`length = 2`) bridge and non-polynomial
mollification / Stone–Weierstrass synthesis supporting
`PaperLib.NumericalAnalysis.NeuralNetwork.UniversalApproximation`:

1. **Shallow parameter-to-ANN and coordinate-combination bridges**:
   `NeuralNetwork.ANN.shallowOfParams` converts `ShallowNetwork.Params k N` into a depth-`2`
   `ANN` with hidden width `max N 1 ≥ 1`, and `NeuralNetwork.ANN.combineSameLengthScalar`
   combines `D` equal-depth scalar-output networks sharing input dimension `k` into a single
   `Fin k → ℝ` to `Fin D → ℝ` network preserving depth and positive dimensions.
2. **Non-polynomial mollification and hypothesis-space density**:
   `NeuralNetwork.exists_mem_hypothesisSpace_approx_mvPoly_of_not_polynomial` proves that for
   every continuous non-polynomial activation `σ : ℝ → ℝ`, compact set
   `K ⊆ EuclideanSpace ℝ (Fin k)`, and `p : MvPolynomial (Fin k) ℝ`,
   `ShallowNetwork.hypothesisSpace k σ` uniformly approximates `p` on `K`, via compact-support
   smooth bump mollification, Lagrange interpolation non-degeneracy, compact Riemann sums, and
   polarization of homogeneous polynomials.
3. **Multivariate polynomial density on compact sets**:
   `NeuralNetwork.exists_mvPoly_approx_continuousOn` derives uniform polynomial approximation of
   continuous scalar functions on any compact set `W ⊆ Fin k → ℝ` via Stone–Weierstrass.

## Main declarations

- `NeuralNetwork.ANN.shallowOfParams`
- `NeuralNetwork.ANN.combineSameLengthScalar`
- `NeuralNetwork.continuous_mvPoly_eval`
- `NeuralNetwork.exists_mvPoly_approx_continuousOn`
- `NeuralNetwork.exists_mem_hypothesisSpace_approx_mvPoly_of_not_polynomial`

## References

* Yalchin Efendiev, Wing Tat Leung, Wenyuan Li, Zecheng Zhang, *Hybrid explicit-implicit
  learning for multiscale problems with time dependent source*, arXiv:2208.06790 (2022) (source
  licensed under CC BY 4.0).
-/

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Convolution InnerProductSpace

namespace NeuralNetwork

/-! ### Shallow Parameter Bridge and Equal-Depth Coordinate Combination -/

namespace ANN

public section

/-- Convert shallow-network parameters `P : ShallowNetwork.Params k N` into a depth-`2`
feedforward network `ANN` from `ℝ^k` to `ℝ^1` with hidden width `max N 1 ≥ 1`. -/
@[expose]
def shallowOfParams {k N : ℕ} (P : ShallowNetwork.Params k N) : ANN :=
  let P' := P.pad (max N 1)
  let L₁ : AffineLayer k (max N 1) := ⟨Matrix.of fun i j ↦ (P'.dirs i).ofLp j, P'.biases⟩
  let L₂ : AffineLayer (max N 1) 1 := ⟨Matrix.of fun _ i ↦ P'.weights i, 0⟩
  ANN.mk k 1 (ANNChain.cons L₁ (ANNChain.single L₂))

lemma shallowOfParams_def {k N : ℕ} (P : ShallowNetwork.Params k N) :
    shallowOfParams P =
      ANN.mk k 1 (ANNChain.cons
        ⟨Matrix.of fun i j ↦ ((P.pad (max N 1)).dirs i).ofLp j, (P.pad (max N 1)).biases⟩
        (ANNChain.single ⟨Matrix.of fun _ i ↦ (P.pad (max N 1)).weights i, 0⟩)) := rfl

@[simp, grind =]
lemma inDim_shallowOfParams {k N : ℕ} (P : ShallowNetwork.Params k N) :
    (shallowOfParams P).inDim = k := rfl

@[simp, grind =]
lemma outDim_shallowOfParams {k N : ℕ} (P : ShallowNetwork.Params k N) :
    (shallowOfParams P).outDim = 1 := rfl

@[simp, grind =]
lemma length_shallowOfParams {k N : ℕ} (P : ShallowNetwork.Params k N) :
    (shallowOfParams P).length = 2 := rfl

/-- When `0 < k`, `ANN.shallowOfParams P` has strictly positive layer dimensions. -/
theorem hasPosDims_shallowOfParams {k N : ℕ} (hk : 0 < k)
    (P : ShallowNetwork.Params k N) : (shallowOfParams P).HasPosDims := by
  rw [hasPosDims_iff]
  intro j hj
  rw [length_shallowOfParams] at hj
  match j with
  | 0 => exact hk
  | 1 => exact lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)
  | 2 => exact Nat.zero_lt_one
  | _ + 3 => omega

/-- Evaluation of `ANN.shallowOfParams P` coincides with `ShallowNetwork.eval` on
`WithLp.toLp 2 x`. -/
@[grind =]
theorem realizeAt_shallowOfParams {k N : ℕ} (P : ShallowNetwork.Params k N)
    (σ : ℝ → ℝ) (x : Fin k → ℝ) :
    (shallowOfParams P).realizeAt σ (inDim_shallowOfParams P) (outDim_shallowOfParams P) x 0 =
      ShallowNetwork.eval σ P (WithLp.toLp 2 x) := by
  rw [← ShallowNetwork.eval_pad σ P (le_max_left N 1), realizeAt_apply]
  dsimp only [shallowOfParams]
  simp only [realize_mk, ANNChain.realize_cons, ANNChain.realize_single, AffineLayer.eval_def,
    Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply, Pi.zero_apply, add_zero,
    multidimAct_apply, castVec_rfl, ShallowNetwork.eval_def, ShallowNetwork.ridgeAtom_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

/-- Combine `D` scalar-output networks `Φ : Fin D → ANN` sharing depth `L` and input dimension `k`
into one network from `ℝ^k` to `ℝ^D` of the same depth `L`. -/
@[expose]
def combineSameLengthScalar (L k D : ℕ) (Φ : Fin D → ANN)
    (hL : ∀ i, (Φ i).length = L) (hin : ∀ i, (Φ i).inDim = k)
    (hout : ∀ i, (Φ i).outDim = 1) : ANN :=
  let projMat : Matrix (Fin D) (Fin (D * 1)) ℝ :=
    Matrix.of fun i j ↦ if j = finProdFinEquiv (i, 0) then 1 else 0
  let par := parallelizeConstInOut L k 1 Φ hL hin hout
  let mid := par.comp (extensionANN k D) (by rw [inDim_parallelizeConstInOut, outDim_extensionANN])
  (matrixANN projMat).comp mid
    (by rw [inDim_matrixANN, outDim_comp, outDim_parallelizeConstInOut])

lemma combineSameLengthScalar_def (L k D : ℕ) (Φ : Fin D → ANN)
    (hL : ∀ i, (Φ i).length = L) (hin : ∀ i, (Φ i).inDim = k)
    (hout : ∀ i, (Φ i).outDim = 1) :
    combineSameLengthScalar L k D Φ hL hin hout =
      (matrixANN (Matrix.of fun (i : Fin D) (j : Fin (D * 1)) ↦
        if j = finProdFinEquiv (i, (0 : Fin 1)) then (1 : ℝ) else 0)).comp
        ((parallelizeConstInOut L k 1 Φ hL hin hout).comp (extensionANN k D)
          (by rw [inDim_parallelizeConstInOut, outDim_extensionANN]))
        (by rw [inDim_matrixANN, outDim_comp, outDim_parallelizeConstInOut]) := rfl

@[simp, grind =]
lemma inDim_combineSameLengthScalar {L k D : ℕ} (Φ : Fin D → ANN)
    (hL : ∀ i, (Φ i).length = L) (hin : ∀ i, (Φ i).inDim = k)
    (hout : ∀ i, (Φ i).outDim = 1) :
    (combineSameLengthScalar L k D Φ hL hin hout).inDim = k := rfl

@[simp, grind =]
lemma outDim_combineSameLengthScalar {L k D : ℕ} (Φ : Fin D → ANN)
    (hL : ∀ i, (Φ i).length = L) (hin : ∀ i, (Φ i).inDim = k)
    (hout : ∀ i, (Φ i).outDim = 1) :
    (combineSameLengthScalar L k D Φ hL hin hout).outDim = D := rfl

/-- For `1 ≤ L`, `ANN.combineSameLengthScalar` preserves the depth `L`. -/
@[simp, grind =]
theorem length_combineSameLengthScalar {L k D : ℕ} (hL1 : 1 ≤ L) (Φ : Fin D → ANN)
    (hL : ∀ i, (Φ i).length = L) (hin : ∀ i, (Φ i).inDim = k)
    (hout : ∀ i, (Φ i).outDim = 1) :
    (combineSameLengthScalar L k D Φ hL hin hout).length = L := by
  dsimp only [combineSameLengthScalar]
  rw [length_comp, length_matrixANN, length_comp, length_parallelizeConstInOut hL1,
    length_extensionANN]
  omega

/-- When `1 ≤ L`, `0 < k`, `0 < D`, and every coordinate network has strictly positive dimensions,
`ANN.combineSameLengthScalar` has strictly positive dimensions. -/
theorem hasPosDims_combineSameLengthScalar {L k D : ℕ} (hL1 : 1 ≤ L) (hk : 0 < k)
    (hD : 0 < D) (Φ : Fin D → ANN) (hL : ∀ i, (Φ i).length = L) (hin : ∀ i, (Φ i).inDim = k)
    (hout : ∀ i, (Φ i).outDim = 1) (hpos : ∀ i, (Φ i).HasPosDims) :
    (combineSameLengthScalar L k D Φ hL hin hout).HasPosDims := by
  rw [hasPosDims_iff]
  intro j hj
  have hlen := length_combineSameLengthScalar hL1 Φ hL hin hout
  have hj' : j ≤ L := hlen ▸ hj
  have hdimL : (combineSameLengthScalar L k D Φ hL hin hout).dimAt L = D := by
    calc (combineSameLengthScalar L k D Φ hL hin hout).dimAt L
        = (combineSameLengthScalar L k D Φ hL hin hout).dimAt
            (combineSameLengthScalar L k D Φ hL hin hout).length := by rw [hlen]
      _ = (combineSameLengthScalar L k D Φ hL hin hout).outDim := dimAt_length _
      _ = D := outDim_combineSameLengthScalar Φ hL hin hout
  rcases eq_or_lt_of_le hj' with hjeq | hjlt
  · rw [hjeq, hdimL]; exact hD
  · cases j with
    | zero => rw [dimAt_zero, inDim_combineSameLengthScalar]; exact hk
    | succ j' =>
      have hj1 : 1 ≤ j' + 1 := Nat.succ_le_succ (Nat.zero_le _)
      dsimp only [combineSameLengthScalar]
      have hmid_len : ((parallelizeConstInOut L k 1 Φ hL hin hout).comp
          (extensionANN k D)
          (by rw [inDim_parallelizeConstInOut, outDim_extensionANN])).length = L := by
        rw [length_comp, length_parallelizeConstInOut hL1, length_extensionANN]; omega
      rw [dimAt_comp_of_lt _ _ _ (by rw [hmid_len]; exact hjlt),
        dimAt_comp_of_le _ _ _ (by rw [length_extensionANN]; exact hj1),
        length_extensionANN, show j' + 1 + 1 - 1 = j' + 1 by omega,
        dimAt_parallelizeConstInOut hL1 k 1 Φ hL hin hout hjlt.le]
      have i₀ : Fin D := ⟨0, hD⟩
      have hi₀ : 0 < (Φ i₀).dimAt (j' + 1) :=
        ((Φ i₀).hasPosDims_iff.mp (hpos i₀)) (j' + 1) (by rw [hL i₀]; exact hjlt.le)
      exact lt_of_lt_of_le hi₀ (Finset.single_le_sum (f := fun i ↦ (Φ i).dimAt (j' + 1))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))

/-- Each `i`-th output coordinate of `ANN.combineSameLengthScalar` equals `(Φ i).realizeAt σ`. -/
@[grind =]
theorem realizeAt_combineSameLengthScalar {L k D : ℕ} (Φ : Fin D → ANN)
    (hL : ∀ i, (Φ i).length = L) (hin : ∀ i, (Φ i).inDim = k)
    (hout : ∀ i, (Φ i).outDim = 1) (σ : ℝ → ℝ) (x : Fin k → ℝ) (i : Fin D) :
    (combineSameLengthScalar L k D Φ hL hin hout).realizeAt σ
        (inDim_combineSameLengthScalar Φ hL hin hout)
        (outDim_combineSameLengthScalar Φ hL hin hout) x i =
      (Φ i).realizeAt σ (hin i) (hout i) x 0 := by
  let projMat : Matrix (Fin D) (Fin (D * 1)) ℝ :=
    Matrix.of fun a b ↦ if b = finProdFinEquiv (a, 0) then 1 else 0
  let par := parallelizeConstInOut L k 1 Φ hL hin hout
  let ext := extensionANN k D
  have h1 := realizeAt_comp (matrixANN projMat) (par.comp ext
    (by rw [inDim_parallelizeConstInOut, outDim_extensionANN]))
    (by rw [inDim_matrixANN, outDim_comp, outDim_parallelizeConstInOut])
    σ (inDim_extensionANN k D) (by rw [outDim_comp, outDim_parallelizeConstInOut])
    (inDim_matrixANN projMat) (outDim_matrixANN projMat) x
  have h2 := realizeAt_comp par ext
    (by rw [inDim_parallelizeConstInOut, outDim_extensionANN])
    σ (inDim_extensionANN k D) (outDim_extensionANN k D)
    (inDim_parallelizeConstInOut L k 1 Φ hL hin hout)
    (outDim_parallelizeConstInOut L k 1 Φ hL hin hout) x
  have hext : ext.realizeAt σ (inDim_extensionANN k D) (outDim_extensionANN k D) x =
      concatVec (fun _ : Fin D ↦ x) := realize_extensionANN k D σ x
  have hpar : par.realizeAt σ (inDim_parallelizeConstInOut L k 1 Φ hL hin hout)
      (outDim_parallelizeConstInOut L k 1 Φ hL hin hout) (concatVec fun _ : Fin D ↦ x) =
      concatVec (fun q ↦ (Φ q).realizeAt σ (hin q) (hout q) x) :=
    realize_parallelizeConstInOut L k 1 Φ hL hin hout σ (fun _ : Fin D ↦ x)
  have hfull : (combineSameLengthScalar L k D Φ hL hin hout).realizeAt σ
      (inDim_combineSameLengthScalar Φ hL hin hout)
      (outDim_combineSameLengthScalar Φ hL hin hout) x =
      (matrixANN projMat).realizeAt σ (inDim_matrixANN projMat) (outDim_matrixANN projMat)
        (concatVec (fun q ↦ (Φ q).realizeAt σ (hin q) (hout q) x)) := by
    change ((matrixANN projMat).comp (par.comp ext _) _).realizeAt σ _ _ x = _
    rw [h1, h2, hext, hpar]
  rw [hfull]
  change (matrixANN projMat).realize σ
    (concatVec (fun q ↦ (Φ q).realizeAt σ (hin q) (hout q) x)) i = _
  rw [realize_matrixANN, Matrix.mulVec, dotProduct]
  simp only [projMat, Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, concatVec_apply]

end

end ANN

/-! ### Non-Polynomial Mollification, Riemann Sums, and Multivariate Polynomial Density -/

private lemma exists_interval_not_poly_lt {σ : ℝ → ℝ}
    (hnp : ¬ ∃ p : Polynomial ℝ, ∀ t : ℝ, σ t = p.eval t) (m : ℕ) :
    ∃ R : ℝ, (m : ℝ) ≤ R ∧ 1 ≤ R ∧
      ¬ ∃ p : Polynomial ℝ, p.degree < (m : WithBot ℕ) ∧ ∀ t ∈ Icc (-R) R, σ t = p.eval t := by
  by_contra h
  push Not at h
  let v : Fin m → ℝ := fun i ↦ (i : ℝ)
  have hvinj : Set.InjOn v (Finset.univ : Finset (Fin m)) := fun a _ b _ hab ↦
    Fin.ext (Nat.cast_injective (by dsimp [v] at hab; exact hab))
  let P₀ : Polynomial ℝ := Lagrange.interpolate Finset.univ v (fun i ↦ σ (v i))
  apply hnp
  refine ⟨P₀, fun t ↦ ?_⟩
  set N : ℕ := max (max m 1) (Nat.ceil |t|)
  have hmN : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_left m 1) (le_max_left _ _)
  have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_right m 1) (le_max_left _ _)
  obtain ⟨p, hpdeg, hp⟩ := h (N : ℝ) hmN h1N
  have hp_eq : p = P₀ := by
    refine Lagrange.eq_interpolate_of_eval_eq (fun i ↦ σ (v i)) hvinj
      (by simpa using hpdeg) fun i _ ↦ (hp (v i) ?_).symm
    exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) i.val, h1N],
      (Nat.cast_le.mpr i.isLt.le).trans hmN⟩
  rw [← hp_eq]
  exact hp t (abs_le.mp <|
    (Nat.le_ceil |t|).trans (by exact_mod_cast le_max_right (max m 1) (Nat.ceil |t|)))

private lemma exists_dist_from_poly_lt {σ : ℝ → ℝ}
    (hnp : ¬ ∃ p : Polynomial ℝ, ∀ t : ℝ, σ t = p.eval t) (m : ℕ) :
    ∃ R η : ℝ, (m : ℝ) ≤ R ∧ 1 ≤ R ∧ 0 < η ∧
      ∀ f : ℝ → ℝ, (∀ t ∈ Icc (-R) R, |f t - σ t| < η) →
        ¬ ∃ p : Polynomial ℝ, p.degree < (m : WithBot ℕ) ∧ ∀ t ∈ Icc (-R) R, f t = p.eval t := by
  classical
  obtain ⟨R, hmR, h1R, hnot⟩ := exists_interval_not_poly_lt hnp m
  let v : Fin m → ℝ := fun i ↦ (i : ℝ)
  have hvinj : Set.InjOn v (Finset.univ : Finset (Fin m)) := fun a _ b _ hab ↦
    Fin.ext (Nat.cast_injective (by dsimp [v] at hab; exact hab))
  have hv_mem : ∀ i : Fin m, v i ∈ Icc (-R) R := fun i ↦
    ⟨by linarith [Nat.cast_nonneg (α := ℝ) i.val, h1R],
      (Nat.cast_le.mpr i.isLt.le).trans hmR⟩
  let Pσ : Polynomial ℝ := Lagrange.interpolate Finset.univ v (fun i ↦ σ (v i))
  have hPσ_deg : Pσ.degree < (m : WithBot ℕ) := by
    simpa [Pσ] using Lagrange.degree_interpolate_lt (fun i ↦ σ (v i)) hvinj
  have hex : ∃ t₀ ∈ Icc (-R) R, σ t₀ ≠ Pσ.eval t₀ := by
    by_contra h; push Not at h; exact hnot ⟨Pσ, hPσ_deg, h⟩
  obtain ⟨t₀, ht₀, hne⟩ := hex
  set d := |σ t₀ - Pσ.eval t₀|
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hne)
  set C : ℝ := 1 + ∑ i : Fin m, |(Lagrange.basis Finset.univ v i).eval t₀|
  have hC : 0 < C := by positivity
  set η : ℝ := d / C
  refine ⟨R, η, hmR, h1R, div_pos hd hC, fun f hf ⟨p, hpdeg, hp⟩ ↦ ?_⟩
  have hp_eq : p = Lagrange.interpolate Finset.univ v (fun i ↦ f (v i)) :=
    Lagrange.eq_interpolate_of_eval_eq (fun i ↦ f (v i)) hvinj (by simpa using hpdeg)
      fun i _ ↦ (hp (v i) (hv_mem i)).symm
  have hft₀ : f t₀ = ∑ i : Fin m, f (v i) * (Lagrange.basis Finset.univ v i).eval t₀ := by
    rw [hp t₀ ht₀, hp_eq, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
    simp [Polynomial.eval_mul, Polynomial.eval_C]
  have hPσt₀ : Pσ.eval t₀ = ∑ i : Fin m, σ (v i) * (Lagrange.basis Finset.univ v i).eval t₀ := by
    dsimp only [Pσ]
    rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
    simp [Polynomial.eval_mul, Polynomial.eval_C]
  have hdiff_le : |f t₀ - Pσ.eval t₀| ≤
      η * ∑ i : Fin m, |(Lagrange.basis Finset.univ v i).eval t₀| := by
    rw [hft₀, hPσt₀, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (hf (v i) (hv_mem i)).le (abs_nonneg _)
  have htri : d ≤ |σ t₀ - f t₀| + |f t₀ - Pσ.eval t₀| := by
    dsimp only [d]
    calc |σ t₀ - Pσ.eval t₀| = |(σ t₀ - f t₀) + (f t₀ - Pσ.eval t₀)| := by ring_nf
      _ ≤ |σ t₀ - f t₀| + |f t₀ - Pσ.eval t₀| := abs_add_le _ _
  have hlt1 : |σ t₀ - f t₀| < η := by rw [abs_sub_comm]; exact hf t₀ ht₀
  have hsum : η + η * ∑ i : Fin m, |(Lagrange.basis Finset.univ v i).eval t₀| = d := by
    dsimp only [η, C]; rw [← mul_one_add]; exact div_mul_cancel₀ d hC.ne'
  linarith

private lemma exists_mollifier_iteratedDeriv_ne_zero {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hnp : ¬ ∃ p : Polynomial ℝ, ∀ t : ℝ, σ t = p.eval t) (m : ℕ) :
    ∃ b : ContDiffBump (0 : ℝ),
      ContDiff ℝ ∞ (b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] σ) ∧
      ∃ a : ℝ, iteratedDeriv m
        (b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] σ) a ≠ 0 := by
  obtain ⟨R, η, _, _, hηpos, hdist⟩ := exists_dist_from_poly_lt hnp m
  have hsub : thickening 1 (Icc (-R) R) ⊆ Icc (-R - 1) (R + 1) := fun x hx ↦ by
    obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp hx
    rw [Real.dist_eq, abs_lt] at hxy
    exact ⟨by linarith [hy.1, hxy.1], by linarith [hy.2, hxy.2]⟩
  have huc : UniformContinuousOn σ (thickening 1 (Icc (-R) R)) :=
    (isCompact_Icc.uniformContinuousOn_of_continuous hσ.continuousOn).mono hsub
  have htend := ContDiffBump.tendstoUniformlyOn_normed_convolution (μ := volume)
    (ContDiffBump.tendsto_rOut_shrinking (c := (0 : ℝ)) one_pos) one_pos huc
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp htend η hηpos).exists
  let b : ContDiffBump (0 : ℝ) := ContDiffBump.shrinking one_pos n
  let ρ : ℝ → ℝ := b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] σ
  have hρ_cd : ContDiff ℝ ∞ ρ :=
    b.hasCompactSupport_normed.contDiff_convolution_left _ b.contDiff_normed hσ.locallyIntegrable
  refine ⟨b, hρ_cd, ?_⟩
  by_contra hzero; push Not at hzero
  apply hdist ρ fun t ht ↦ by simpa [ρ, b, Real.dist_eq, abs_sub_comm] using hn t ht
  cases m with
  | zero => exact ⟨0, by simp, fun t _ ↦ by simpa [iteratedDeriv_zero] using hzero t⟩
  | succ k =>
    let P : Polynomial ℝ := ∑ i ∈ Finset.range (k + 1),
      Polynomial.C ((i.factorial : ℝ)⁻¹ * iteratedDeriv i ρ 0) * Polynomial.X ^ i
    have hP_deg : P.degree < ((k + 1 : ℕ) : WithBot ℕ) := by
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      have hbot : (⊥ : WithBot ℕ) < ((k + 1 : ℕ) : WithBot ℕ) := WithBot.bot_lt_coe (k + 1)
      rw [Finset.sup_lt_iff hbot]
      intro i hi
      rw [Finset.mem_range] at hi
      calc (Polynomial.C ((i.factorial : ℝ)⁻¹ * iteratedDeriv i ρ 0) * Polynomial.X ^ i).degree
          ≤ 0 + (i : WithBot ℕ) := (Polynomial.degree_mul_le _ _).trans
            (add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X_pow]))
        _ < ((k + 1 : ℕ) : WithBot ℕ) := by rw [zero_add]; exact WithBot.coe_lt_coe.mpr hi
    refine ⟨P, hP_deg, fun t _ ↦ ?_⟩
    have hev : P.eval t = ∑ i ∈ Finset.range (k + 1),
        (i.factorial : ℝ)⁻¹ * iteratedDeriv i ρ 0 * t ^ i := by
      simp [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
    rw [hev]
    rcases eq_or_ne (0 : ℝ) t with rfl | ht
    · rw [Finset.sum_eq_single 0 (fun _ _ hi ↦ by simp [zero_pow hi])
        (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h0)]
      simp [iteratedDeriv_zero]
    · obtain ⟨x', _, hx'⟩ := taylor_mean_remainder_lagrange_iteratedDeriv ht
        (hρ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
      rw [hzero x', zero_mul, zero_div, sub_eq_zero, taylor_within_apply] at hx'
      rw [hx']
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc ht)
        ((hρ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt) left_mem_uIcc]
      simp [smul_eq_mul]; ring

private lemma abs_intervalIntegral_lt_mul' {a b C : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc a b)) (hbound : ∀ x ∈ Icc a b, |f x| < C) :
    |∫ x in a..b, f x| < C * (b - a) := by
  obtain ⟨xm, hxm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hcont.abs
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := |f xm|)
    (f := f) fun x hx ↦ by
      simpa [Real.norm_eq_abs] using
        hmax ⟨(uIoc_of_le hab.le ▸ hx).1.le, (uIoc_of_le hab.le ▸ hx).2⟩
  rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hab)] at hint
  exact hint.trans_lt (mul_lt_mul_of_pos_right (hbound xm hxm) (sub_pos.mpr hab))

private lemma exists_riemann_sum_continuous_sub_lt {r : ℝ} (hr : 0 < r)
    {φ σ : ℝ → ℝ} (hφ : Continuous φ) (hσ : Continuous σ) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (c s : Fin N → ℝ), ∀ t ∈ Icc (-R) R,
      |(∑ i : Fin N, c i * σ (t - s i)) - ∫ y in (-r)..r, φ y * σ (t - y)| < ε := by
  let G : ℝ → ℝ → ℝ := fun y u ↦ φ y * σ (u - y)
  have hGcont : Continuous fun p : ℝ × ℝ ↦ G p.1 p.2 :=
    (hφ.comp continuous_fst).mul (hσ.comp (continuous_snd.sub continuous_fst))
  let K : Set (ℝ × ℝ) := Icc (-r) r ×ˢ Icc (-max R 0) (max R 0)
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hGcont.continuousOn)
    (ε / (2 * r)) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * r / δ)
  let N := N₀ + 1
  let h := 2 * r / (N : ℝ)
  have hNpos : 0 < N := Nat.succ_pos N₀
  have hhpos : 0 < h := by positivity
  have hhlt : h < δ := (div_lt_iff₀ (Nat.cast_pos.mpr hNpos)).mpr
    (by linarith [(div_lt_iff₀ hδpos).mp (hN₀.trans (Nat.cast_lt.mpr (Nat.lt_succ_self N₀)))])
  let pt (i : ℕ) : ℝ := -r + (i : ℝ) * h
  have hpt_sub (i : ℕ) : pt (i + 1) - pt i = h := by simp [pt, Nat.cast_add]; ring
  have hptN : pt N = r := by
    simp only [pt, h]; field_simp [Nat.cast_ne_zero.mpr hNpos.ne']; ring
  refine ⟨N, fun i ↦ h * φ (pt i.val), fun i ↦ pt i.val, fun t ht ↦ ?_⟩
  have ht' : t ∈ Icc (-max R 0) (max R 0) :=
    ⟨by linarith [ht.1, le_max_left R 0], ht.2.trans (le_max_left R 0)⟩
  have hint_g (a b : ℝ) : IntervalIntegrable (fun y ↦ G y t) volume a b :=
    (hGcont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable a b
  have hsub : (∑ i : Fin N, h * φ (pt i.val) * σ (t - pt i.val)) - ∫ y in (-r)..r, G y t =
      ∑ i : Fin N, ∫ y in pt i.val..pt (i.val + 1), (G (pt i.val) t - G y t) := by
    have hsp : ∫ y in (-r)..r, G y t = ∑ i : Fin N, ∫ y in pt i.val..pt (i.val + 1), G y t := by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ ∫ y in pt i..pt (i + 1), G y t),
        intervalIntegral.sum_integral_adjacent_intervals fun i _ ↦ hint_g _ _]
      simp [pt, hptN]
    rw [hsp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hint_g _ _),
      intervalIntegral.integral_const, smul_eq_mul, hpt_sub]
    dsimp only [G]; ring
  rw [hsub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
  calc ∑ i : Fin N, |∫ y in pt i.val..pt (i.val + 1), (G (pt i.val) t - G y t)|
      < ∑ _i : Fin N, (ε / (2 * r)) * h := Finset.sum_lt_sum_of_nonempty
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, hNpos⟩⟩) fun i _ ↦ by
        have hlt_pt : pt i.val < pt (i.val + 1) := by linarith [hpt_sub i.val]
        have hmem {u : ℝ} (h1 : pt i.val ≤ u) (h2 : u ≤ pt (i.val + 1)) : (u, t) ∈ K := by
          have hiN : (i.val + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast i.isLt
          have : -r ≤ pt i.val := by simp only [pt]; nlinarith [Nat.cast_nonneg (α := ℝ) i.val]
          have : -r + (N : ℝ) * h = r := by simpa [pt] using hptN
          have : pt (i.val + 1) = -r + (i.val + 1 : ℝ) * h := by simp [pt]
          exact ⟨⟨by linarith, by nlinarith⟩, ht'⟩
        have hlt_i := abs_intervalIntegral_lt_mul' hlt_pt
          (continuous_const.sub (hGcont.comp (continuous_id.prodMk continuous_const))).continuousOn
          fun y hy ↦ by
            have hd : dist (pt i.val, t) (y, t) < δ := by
              rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
              exact (abs_le.mpr ⟨by linarith [hy.2, hpt_sub i.val], by linarith [hy.1]⟩).trans_lt
                  hhlt
            simpa [Real.dist_eq] using
              hδ (pt i.val, t) (hmem le_rfl hlt_pt.le) (y, t) (hmem hy.1 hy.2) hd
        rwa [hpt_sub i.val] at hlt_i
    _ = ε := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h]
        field_simp [Nat.cast_ne_zero.mpr hNpos.ne', (show (2 * r : ℝ) ≠ 0 by linarith)]

private lemma exists_mem_hypothesisSpace_approx_ridgeAtom_mollified {d : ℕ} {σ : ℝ → ℝ}
    (hσ : Continuous σ) (b : ContDiffBump (0 : ℝ))
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (v : EuclideanSpace ℝ (Fin d)) (b₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let ρ : ℝ → ℝ := b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] σ
    ∃ g ∈ ShallowNetwork.hypothesisSpace d σ,
      ∀ y ∈ K, |g y - ShallowNetwork.ridgeAtom ρ v b₀ y| < ε := by
  intro ρ
  have hρ_fun : ∀ u : ℝ, ρ u = ∫ y in (-b.rOut)..b.rOut, b.normed volume y * σ (u - y) :=
    fun u ↦ by
      rw [intervalIntegral.integral_of_le (by linarith [b.rOut_pos])]; symm
      have hsupp : Function.support (fun y ↦ b.normed volume y * σ (u - y)) ⊆
          Ioc (-b.rOut) b.rOut := fun y hy ↦ by
        have hb : y ∈ ball (0 : ℝ) b.rOut := b.support_normed_eq.subset (left_ne_zero_of_mul hy)
        rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at hb
        exact ⟨hb.1, hb.2.le⟩
      simpa [ρ, convolution, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
        setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hy ↦ by_contra fun h ↦ hy (hsupp h)
  have hcont_lin : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪v, y⟫_ℝ + b₀) :=
    (continuous_const.inner continuous_id).add continuous_const
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn hcont_lin.continuousOn
  obtain ⟨N, c, s, hN⟩ := exists_riemann_sum_continuous_sub_lt b.rOut_pos
    (b.contDiff_normed (n := (0 : ℕ∞))).continuous hσ (max R 0) hε
  refine ⟨∑ i : Fin N, c i • ShallowNetwork.ridgeAtom σ v (b₀ - s i), ?_, fun y hy ↦ ?_⟩
  · exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (ShallowNetwork.ridgeAtom_mem_hypothesisSpace σ v (b₀ - s i))
  · have hy_mem : ⟪v, y⟫_ℝ + b₀ ∈ Icc (-max R 0) (max R 0) := abs_le.mp <|
      (by simpa [Real.norm_eq_abs] using hR y hy : |⟪v, y⟫_ℝ + b₀| ≤ R).trans (le_max_left R 0)
    have heq : (∑ i : Fin N, c i • ShallowNetwork.ridgeAtom σ v (b₀ - s i)) y -
        ShallowNetwork.ridgeAtom ρ v b₀ y =
        (∑ i : Fin N, c i * σ ((⟪v, y⟫_ℝ + b₀) - s i)) -
          ∫ z in (-b.rOut)..b.rOut, b.normed volume z * σ ((⟪v, y⟫_ℝ + b₀) - z) := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ShallowNetwork.ridgeAtom_def,
        hρ_fun]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring_nf
    rw [heq]; exact hN (⟪v, y⟫_ℝ + b₀) hy_mem

private lemma exists_mem_hypothesisSpace_approx_span_C0 {d : ℕ} {σ : ℝ → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin d))} {S : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hS : ∀ f ∈ S, ∀ ε > 0, ∃ g ∈ ShallowNetwork.hypothesisSpace d σ, ∀ y ∈ K, |g y - f y| < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ Submodule.span ℝ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ ShallowNetwork.hypothesisSpace d σ, ∀ y ∈ K, |g y - f y| < ε := by
  induction hf using Submodule.span_induction generalizing ε with
  | mem v hv => exact hS v hv ε hε
  | zero => exact ⟨0, zero_mem _, fun y _ ↦ by simpa using hε⟩
  | add v₁ v₂ _ _ ih₁ ih₂ =>
    obtain ⟨g₁, hg₁, h1⟩ := ih₁ (half_pos hε)
    obtain ⟨g₂, hg₂, h2⟩ := ih₂ (half_pos hε)
    refine ⟨g₁ + g₂, add_mem hg₁ hg₂, fun y hy ↦ ?_⟩
    rw [show (g₁ + g₂) y - (v₁ + v₂) y = (g₁ y - v₁ y) + (g₂ y - v₂ y) by simp; ring]
    exact (abs_add_le _ _).trans_lt (by linarith [h1 y hy, h2 y hy])
  | smul c v _ ih =>
    have hc : 0 < |c| + 1 := by positivity
    obtain ⟨g, hg, h1⟩ := ih (div_pos hε hc)
    refine ⟨c • g, Submodule.smul_mem _ c hg, fun y hy ↦ ?_⟩
    rw [show (c • g) y - (c • v) y = c * (g y - v y) by simp [smul_eq_mul]; ring, abs_mul]
    calc |c| * |g y - v y| ≤ |c| * (ε / (|c| + 1)) :=
          mul_le_mul_of_nonneg_left (h1 y hy).le (abs_nonneg c)
      _ < (|c| + 1) * (ε / (|c| + 1)) := mul_lt_mul_of_pos_right (lt_add_one |c|) (div_pos hε hc)
      _ = ε := mul_div_cancel₀ ε hc.ne'

private lemma mvPoly_mem_span_ridgePowers_eval {d : ℕ} (p : MvPolynomial (Fin d) ℝ) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval x.ofLp p) ∈
      Submodule.span ℝ {f : EuclideanSpace ℝ (Fin d) → ℝ |
        ∃ (w : EuclideanSpace ℝ (Fin d)) (m : ℕ), f = fun x ↦ ⟪w, x⟫_ℝ ^ m} := by
  have hlin : ∀ (v : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)),
      MvPolynomial.eval x.ofLp (∑ i : Fin d, v i • MvPolynomial.X i) = ⟪WithLp.toLp 2 v, x⟫_ℝ :=
    fun v x ↦ by
      rw [map_sum, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C,
        MvPolynomial.eval_X, mul_comm]
  let ev : MvPolynomial (Fin d) ℝ →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ) :=
    { toFun := fun q x ↦ MvPolynomial.eval x.ofLp q
      map_add' := fun q₁ q₂ ↦ funext fun _ ↦ map_add _ q₁ q₂
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [Algebra.smul_def, MvPolynomial.algebraMap_eq] }
  change ev p ∈ _
  rw [← MvPolynomial.sum_homogeneousComponent p, map_sum]
  refine Submodule.sum_mem _ fun m _ ↦ ?_
  have hdense : ∀ q : MvPolynomial (Fin d) ℝ,
      (∀ x ∈ (Set.univ : Set (Fin d → ℝ)), MvPolynomial.eval x q = 0) → q = 0 :=
    fun q hq ↦ MvPolynomial.funext fun x ↦ by simpa using hq x (mem_univ x)
  have hmem : MvPolynomial.homogeneousComponent m p ∈ Submodule.span ℝ
      ((fun v : Fin d → ℝ ↦ (∑ i : Fin d, v i • MvPolynomial.X i) ^ m) '' Set.univ) := by
    rw [TauCeti.MvPolynomial.span_sum_smul_X_pow_eq_homogeneousSubmodule Set.univ hdense m]
    exact MvPolynomial.homogeneousComponent_isHomogeneous m p
  have hmap := Submodule.mem_map_of_mem (f := ev) hmem
  rw [Submodule.map_span] at hmap
  refine Submodule.span_mono ?_ hmap
  rintro _ ⟨_, ⟨v, -, rfl⟩, rfl⟩
  exact ⟨WithLp.toLp 2 v, m, funext fun x ↦ by
    change MvPolynomial.eval x.ofLp ((∑ i : Fin d, v i • MvPolynomial.X i) ^ m) = _
    rw [map_pow, hlin v x]⟩

private lemma exists_span_approx_shiftedDeriv_C0 {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (b : ℝ) :
    ∀ (m : ℕ) (w R : ℝ) {ε : ℝ}, 0 < ε →
      ∃ g ∈ Submodule.span ℝ {f : ℝ → ℝ | ∃ a : ℝ, f = fun u ↦ ρ (a * u + b)},
        ∀ u ∈ Icc (-R) R, |g u - u ^ m * iteratedDeriv m ρ (w * u + b)| < ε := by
  intro m
  induction m with
  | zero =>
    intro w R ε hε
    exact ⟨fun u ↦ ρ (w * u + b), Submodule.subset_span ⟨w, rfl⟩, fun u _ ↦ by
      simpa [iteratedDeriv_zero] using hε⟩
  | succ m ih =>
    intro w R ε hε
    have hcont : Continuous fun p : ℝ × ℝ ↦
        p.2 ^ (m + 1) * iteratedDeriv (m + 1) ρ (p.1 * p.2 + b) := by
      have hcd : Continuous (iteratedDeriv (m + 1) ρ) :=
        hρ.continuous_iteratedDeriv (m + 1) (by simp)
      exact (continuous_snd.pow (m + 1)).mul
        (hcd.comp ((continuous_fst.mul continuous_snd).add continuous_const))
    have huc : UniformContinuousOn
        (fun p : ℝ × ℝ ↦ p.2 ^ (m + 1) * iteratedDeriv (m + 1) ρ (p.1 * p.2 + b))
        (Icc w (w + 1) ×ˢ Icc (-R) R) :=
      (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hcont.continuousOn
    obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
    set h : ℝ := min 1 (δ / 2)
    have hhpos : 0 < h := lt_min zero_lt_one (half_pos hδpos)
    have hhle1 : h ≤ 1 := min_le_left _ _
    have hhltδ : h < δ := (min_le_right _ _).trans_lt (half_lt_self hδpos)
    obtain ⟨g₁, hg₁, h1⟩ := ih (w + h) R (by positivity : 0 < h * ε / 4)
    obtain ⟨g₂, hg₂, h2⟩ := ih w R (by positivity : 0 < h * ε / 4)
    refine ⟨h⁻¹ • (g₁ - g₂), Submodule.smul_mem _ _ (sub_mem hg₁ hg₂), fun u hu ↦ ?_⟩
    have hderiv : ∀ s : ℝ, HasDerivAt (fun t ↦ u ^ m * iteratedDeriv m ρ (t * u + b))
        (u ^ (m + 1) * iteratedDeriv (m + 1) ρ (s * u + b)) s := fun s ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ t * u + b) u s := by
        simpa using ((hasDerivAt_id s).mul_const u).add_const b
      have hrho : HasDerivAt (iteratedDeriv m ρ)
          (iteratedDeriv (m + 1) ρ (s * u + b)) (s * u + b) := by
        rw [iteratedDeriv_succ]
        exact (hρ.differentiable_iteratedDeriv m (by exact_mod_cast WithTop.coe_lt_top m)
          _).hasDerivAt
      simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using
        (hrho.comp s hlin).const_mul (u ^ m)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope
      (fun t ↦ u ^ m * iteratedDeriv m ρ (t * u + b))
      (fun t ↦ u ^ (m + 1) * iteratedDeriv (m + 1) ρ (t * u + b))
      (lt_add_of_pos_right w hhpos)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ hderiv t)
    have hslope' : h⁻¹ * (u ^ m * iteratedDeriv m ρ ((w + h) * u + b) -
        u ^ m * iteratedDeriv m ρ (w * u + b)) =
        u ^ (m + 1) * iteratedDeriv (m + 1) ρ (ξ * u + b) := by
      rw [add_sub_cancel_left] at hslope
      rw [hslope, div_eq_inv_mul]
    have hdist : dist (ξ, u) (w, u) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
        abs_of_pos (sub_pos.mpr hξ.1)]
      linarith [hξ.2]
    have hdiff : |u ^ (m + 1) * iteratedDeriv (m + 1) ρ (ξ * u + b) -
        u ^ (m + 1) * iteratedDeriv (m + 1) ρ (w * u + b)| < ε / 2 := by
      simpa [Real.dist_eq] using hδ (ξ, u) ⟨⟨hξ.1.le, by linarith [hξ.2]⟩, hu⟩
        (w, u) ⟨⟨le_rfl, by linarith⟩, hu⟩ hdist
    have hsplit : (h⁻¹ • (g₁ - g₂)) u - u ^ (m + 1) * iteratedDeriv (m + 1) ρ (w * u + b) =
        (h⁻¹ * (g₁ u - u ^ m * iteratedDeriv m ρ ((w + h) * u + b)) +
          -(h⁻¹ * (g₂ u - u ^ m * iteratedDeriv m ρ (w * u + b)))) +
        (u ^ (m + 1) * iteratedDeriv (m + 1) ρ (ξ * u + b) -
          u ^ (m + 1) * iteratedDeriv (m + 1) ρ (w * u + b)) := by
      rw [← hslope']; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    rw [hsplit]
    have htri : ∀ x y z : ℝ, |(x + y) + z| ≤ |x| + |y| + |z| := fun x y z ↦ by
      linarith [abs_add_le (x + y) z, abs_add_le x y]
    have hbd := htri (h⁻¹ * (g₁ u - u ^ m * iteratedDeriv m ρ ((w + h) * u + b)))
      (-(h⁻¹ * (g₂ u - u ^ m * iteratedDeriv m ρ (w * u + b))))
      (u ^ (m + 1) * iteratedDeriv (m + 1) ρ (ξ * u + b) -
        u ^ (m + 1) * iteratedDeriv (m + 1) ρ (w * u + b))
    rw [abs_neg, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hhpos)] at hbd
    have h1' := mul_lt_mul_of_pos_left (h1 u hu) (inv_pos.mpr hhpos)
    have h2' := mul_lt_mul_of_pos_left (h2 u hu) (inv_pos.mpr hhpos)
    have hmul : h⁻¹ * (h * ε / 4) = ε / 4 := by field_simp [hhpos.ne']
    linarith

private lemma exists_mem_hypothesisSpace_approx_inner_pow_C0 {d : ℕ} {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) {m : ℕ} (hm : ∃ b : ℝ, iteratedDeriv m ρ b ≠ 0)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (w : EuclideanSpace ℝ (Fin d))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ ShallowNetwork.hypothesisSpace d ρ, ∀ y ∈ K, |g y - ⟪w, y⟫_ℝ ^ m| < ε := by
  obtain ⟨b, hb⟩ := hm
  obtain ⟨R₀, hR₀⟩ := hK.exists_bound_of_continuousOn
    (continuous_const.inner continuous_id :
      Continuous fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪w, y⟫_ℝ).continuousOn
  set R : ℝ := max R₀ 0
  have hR : ∀ y ∈ K, ⟪w, y⟫_ℝ ∈ Icc (-R) R := fun y hy ↦ by
    apply abs_le.mp
    rw [← Real.norm_eq_abs]
    exact (hR₀ y hy).trans (le_max_left R₀ 0)
  obtain ⟨g, hg, happrox⟩ :=
    exists_span_approx_shiftedDeriv_C0 hρ b m 0 R (mul_pos (abs_pos.mpr hb) hε)
  have hlift : ∀ {f : ℝ → ℝ},
      f ∈ Submodule.span ℝ {h : ℝ → ℝ | ∃ a : ℝ, h = fun u ↦ ρ (a * u + b)} →
        (fun y : EuclideanSpace ℝ (Fin d) ↦ f ⟪w, y⟫_ℝ) ∈ ShallowNetwork.hypothesisSpace d ρ := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨a, rfl⟩
      have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ ρ (a * ⟪w, y⟫_ℝ + b)) =
          ShallowNetwork.ridgeAtom ρ (a • w) b :=
        funext fun _ ↦ by simp [ShallowNetwork.ridgeAtom_def, inner_smul_left]
      rw [heq, ShallowNetwork.hypothesisSpace_def]
      exact Submodule.subset_span ⟨a • w, b, rfl⟩
    | zero => exact zero_mem _
    | add _ _ _ _ h1 h2 => exact add_mem h1 h2
    | smul c _ _ ih => exact Submodule.smul_mem _ c ih
  refine ⟨(iteratedDeriv m ρ b)⁻¹ • (fun y ↦ g ⟪w, y⟫_ℝ),
    Submodule.smul_mem _ _ (hlift hg), fun y hy ↦ ?_⟩
  have heq : ((iteratedDeriv m ρ b)⁻¹ • (fun z ↦ g ⟪w, z⟫_ℝ)) y - ⟪w, y⟫_ℝ ^ m =
      (iteratedDeriv m ρ b)⁻¹ *
        (g ⟪w, y⟫_ℝ - ⟪w, y⟫_ℝ ^ m * iteratedDeriv m ρ (0 * ⟪w, y⟫_ℝ + b)) := by
    simp only [Pi.smul_apply, smul_eq_mul, zero_mul, zero_add]
    field_simp [hb]
  rw [heq, abs_mul, abs_inv]
  have hlt := mul_lt_mul_of_pos_left (happrox ⟪w, y⟫_ℝ (hR y hy)) (inv_pos.mpr (abs_pos.mpr hb))
  rwa [inv_mul_cancel_left₀ (abs_ne_zero.mpr hb)] at hlt

public section

/-- For any continuous non-polynomial activation `σ : ℝ → ℝ`, compact set
`K ⊆ EuclideanSpace ℝ (Fin k)`, and `p : MvPolynomial (Fin k) ℝ`, the shallow-network hypothesis
space `ShallowNetwork.hypothesisSpace k σ` uniformly approximates `y ↦ MvPolynomial.eval y.ofLp p`
within `ε > 0` on `K`. -/
theorem exists_mem_hypothesisSpace_approx_mvPoly_of_not_polynomial {k : ℕ} {σ : ℝ → ℝ}
    (hσ : Continuous σ) (hnp : ¬ ∃ p : Polynomial ℝ, ∀ t : ℝ, σ t = p.eval t)
    {K : Set (EuclideanSpace ℝ (Fin k))} (hK : IsCompact K)
    (p : MvPolynomial (Fin k) ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ ShallowNetwork.hypothesisSpace k σ,
      ∀ y ∈ K, |g y - MvPolynomial.eval y.ofLp p| < ε := by
  refine exists_mem_hypothesisSpace_approx_span_C0 ?_ (mvPoly_mem_span_ridgePowers_eval p) hε
  rintro _ ⟨w, m, rfl⟩ η hη
  obtain ⟨b, hρ_cd, hb_deriv⟩ := exists_mollifier_iteratedDeriv_ne_zero hσ hnp m
  obtain ⟨f, hf_mem, hf_approx⟩ :=
    exists_mem_hypothesisSpace_approx_inner_pow_C0 hρ_cd hb_deriv hK w (half_pos hη)
  rw [ShallowNetwork.hypothesisSpace_def] at hf_mem
  obtain ⟨g, hg, hg_approx⟩ := exists_mem_hypothesisSpace_approx_span_C0
    (by
      rintro _ ⟨v, b₀, rfl⟩ δ hδ
      exact exists_mem_hypothesisSpace_approx_ridgeAtom_mollified hσ b hK v b₀ hδ)
    hf_mem (half_pos hη)
  refine ⟨g, hg, fun y hy ↦ ?_⟩
  linarith [abs_sub_le (g y) (f y) (⟪w, y⟫_ℝ ^ m), hg_approx y hy, hf_approx y hy]

/-- Evaluation of a multivariate polynomial `p : MvPolynomial (Fin k) ℝ` is continuous on
`Fin k → ℝ`. -/
theorem continuous_mvPoly_eval (k : ℕ) (p : MvPolynomial (Fin k) ℝ) :
    Continuous (fun x : Fin k → ℝ ↦ MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add _ _ h₁ h₂ => simp_rw [map_add]; exact h₁.add h₂
  | mul_X _ i ih => simp_rw [map_mul, MvPolynomial.eval_X]; exact ih.mul (continuous_apply i)

/-- Every real-valued function continuous on a compact set `W ⊆ Fin k → ℝ` is uniformly
approximated within `ε > 0` on `W` by a multivariate polynomial `p : MvPolynomial (Fin k) ℝ`. -/
theorem exists_mvPoly_approx_continuousOn {k : ℕ} {W : Set (Fin k → ℝ)} (hW : IsCompact W)
    {h : (Fin k → ℝ) → ℝ} (hh : ContinuousOn h W) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : MvPolynomial (Fin k) ℝ, ∀ x ∈ W, |MvPolynomial.eval x p - h x| < ε := by
  have : CompactSpace W := isCompact_iff_compactSpace.mp hW
  let ev : MvPolynomial (Fin k) ℝ →ₐ[ℝ] C(W, ℝ) :=
    { toFun := fun p ↦ ⟨fun x ↦ MvPolynomial.eval x.val p,
        (continuous_mvPoly_eval k p).comp continuous_subtypeVal⟩
      map_one' := by ext x; simp
      map_mul' := fun p q ↦ by ext x; simp
      map_zero' := by ext x; simp
      map_add' := fun p q ↦ by ext x; simp
      commutes' := fun r ↦ by ext x; simp }
  let A : Subalgebra ℝ C(W, ℝ) := ev.range
  have hsep : A.SeparatesPoints := fun x y hxy ↦ by
    have hne : (x : Fin k → ℝ) ≠ y := fun h0 ↦ hxy (Subtype.ext h0)
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    exact ⟨ev (MvPolynomial.X j), ⟨ev (MvPolynomial.X j), ⟨MvPolynomial.X j, rfl⟩, rfl⟩, by
      simpa [ev] using hj⟩
  let fW : C(W, ℝ) := ⟨fun x ↦ h x.val, hh.domRestrict⟩
  obtain ⟨⟨_, p, rfl⟩, happrox⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints A hsep fW ε hε
  refine ⟨p, fun x hx ↦ ?_⟩
  have hpt := (ContinuousMap.norm_lt_iff _ hε).mp happrox ⟨x, hx⟩
  change ‖MvPolynomial.eval x p - h x‖ < ε at hpt
  simpa [Real.norm_eq_abs] using hpt

end

end NeuralNetwork
