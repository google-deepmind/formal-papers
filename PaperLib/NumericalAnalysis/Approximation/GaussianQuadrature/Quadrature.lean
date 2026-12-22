module

public import PaperLib.NumericalAnalysis.Approximation.GaussianQuadrature.GolubWelsch
public import PaperLib.NumericalAnalysis.Approximation.Lagrange

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Gaussian Quadrature Weights, Exactness, Barrier, and Pólya–Steklov Error Bound

This module develops the Christoffel–Darboux and Golub–Welsch quadrature weight formulas,
degree-$(2n - 1)$ exactness, the universal degree-$2n$ impossibility barrier, and the
Pólya–Steklov uniform polynomial approximation error bound for three-term orthonormal polynomial
systems on $[a, b]$ (`Polynomial.IsThreeTermOrthonormalSystem`):

1. **Christoffel–Darboux and Golub–Welsch weights (`Polynomial.gaussWeight`,
   `Polynomial.gaussWeight_pos`, `Polynomial.mul_sq_apply_zero_eq_gaussWeight`,
   `Polynomial.sum_gaussWeight_mul_eval_mul_eval`, `Polynomial.sum_gaussWeight`)**: strict
   positivity $w_j > 0$, the first-component unit-eigenvector identity $m_0 (v_0^{(j)})^2 = w_j$,
   discrete row-orthogonality of $\{p_0, \dots, p_{n-1}\}$, and total mass conservation
   $\sum_{j=0}^{n-1} w_j = m_0$.
2. **Degree-$(2n - 1)$ exactness and degree-$2n$ barrier
   (`Polynomial.integral_eval_eq_sum_gaussWeight_mul`,
   `Polynomial.exists_degreeLE_two_mul_integral_ne_sum`)**: exact integration on
   $\mathcal{P}_{2n-1}$ and impossibility of exactness on $\mathcal{P}_{2n}$ for arbitrary
   $n$-point rules.
3. **Pólya–Steklov uniform error bound (`Polynomial.abs_integral_sub_sum_gaussWeight_le`)**:
   $\left|\int_{[a,b]} f\,d\mu - \sum_{j=0}^{n-1} w_j f(x_j)\right| \le 2 m_0 E_{2n-1}(f)$ for
   every $f \in C([a, b])$.

## Main declarations

* `Polynomial.gaussWeight`, `Polynomial.gaussWeight_def`, and `Polynomial.gaussWeight_pos`:
  Gaussian quadrature weights $w_j = (\sum_{k=0}^{n-1} p_k(x_j)^2)^{-1}$ and their strict
  positivity.
* `Polynomial.mul_sq_apply_zero_eq_gaussWeight`: Golub–Welsch unit-eigenvector first-component
  formula $m_0 (v_0^{(j)})^2 = w_j$.
* `Polynomial.sum_gaussWeight_mul_eval_mul_eval` and `Polynomial.sum_gaussWeight`: discrete
  orthonormality of $\{p_0, \dots, p_{n-1}\}$ at the Gaussian nodes and total mass conservation
  $\sum_{j=0}^{n-1} w_j = \mu([a, b])$.
* `Polynomial.integral_eval_eq_sum_gaussWeight_mul`: exactness of $n$-point Gaussian quadrature on
  `Polynomial.degreeLE ℝ (2 * n - 1)`.
* `Polynomial.exists_degreeLE_two_mul_integral_ne_sum`: universal degree-$2n$ impossibility barrier
  for arbitrary $n$-point quadrature rules.
* `Polynomial.abs_integral_sub_sum_gaussWeight_le`: Pólya–Steklov uniform approximation error
  estimate on `C(Set.Icc a b, ℝ)`.
-/

public section

open MeasureTheory
open scoped Polynomial

namespace Polynomial

/-! ### Christoffel–Darboux / Golub–Welsch weights and degree-`(2n - 1)` exactness -/

section MomentVecSmul

open scoped Matrix

variable {a b : ℝ} {μ : Measure ℝ} {p : ℕ → ℝ[X]} {α β : ℕ → ℝ}

private lemma exists_smul_orthonormalMomentVec_of_mulVec_eq
    (hs : IsThreeTermOrthonormalSystem a b μ p α β) {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} {u : Fin n → ℝ} (hu : jacobiMatrix α β n *ᵥ u = x • u) :
    ∃ c : ℝ, u = c • orthonormalMomentVec p n x := by
  rcases (mulVec_jacobiMatrix_eq_smul_iff hs hn x u).mp hu with rfl | ⟨-, c, hc⟩
  · exact ⟨0, (zero_smul _ _).symm⟩
  · exact ⟨c, hc⟩

end MomentVecSmul

section Quadrature

open scoped Matrix

variable {a b : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ] {p : ℕ → ℝ[X]} {α β : ℕ → ℝ}

/-- The `j`-th Gaussian quadrature weight `w_j = (∑ k : Fin n, p_k(x_j)^2)⁻¹` associated with a
three-term orthonormal polynomial system `hs` (`1 ≤ n`). -/
noncomputable def gaussWeight
    (hs : IsThreeTermOrthonormalSystem a b μ p α β) {n : ℕ} (hn : 1 ≤ n) (j : Fin n) : ℝ :=
  (∑ k : Fin n, (p k).eval (gaussNode hs hn j) ^ 2)⁻¹

/-- Definitional unfolding of `Polynomial.gaussWeight`. -/
theorem gaussWeight_def
    (hs : IsThreeTermOrthonormalSystem a b μ p α β) {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    gaussWeight hs hn j = (∑ k : Fin n, (p k).eval (gaussNode hs hn j) ^ 2)⁻¹ := by
  rfl

private lemma sum_eval_sq_gaussNode_pos
    (hs : IsThreeTermOrthonormalSystem a b μ p α β) {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    0 < ∑ k : Fin n, (p k).eval (gaussNode hs hn j) ^ 2 := by
  refine Finset.sum_pos' (fun k _ ↦ sq_nonneg _) ⟨⟨0, hn⟩, Finset.mem_univ _, ?_⟩
  rw [hs.eval_zero_poly]
  exact sq_pos_of_pos (Real.rpow_pos_of_pos hs.measureReal_Icc_pos _)

/-- Every Gaussian quadrature weight is strictly positive (`0 < w_j`). -/
theorem gaussWeight_pos
    (hs : IsThreeTermOrthonormalSystem a b μ p α β) {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    0 < gaussWeight hs hn j :=
  inv_pos.mpr (sum_eval_sq_gaussNode_pos hs hn j)

/-- **Golub–Welsch eigenvector-first-component weight formula**: for every unit eigenvector
`v : EuclideanSpace ℝ (Fin n)` (`‖v‖ = 1`) of `jacobiMatrix α β n` with eigenvalue
`gaussNode hs hn j`, one has `μ.real (Set.Icc a b) * (v ⟨0, hn⟩) ^ 2 = w_j`. -/
theorem mul_sq_apply_zero_eq_gaussWeight
    (hs : IsThreeTermOrthonormalSystem a b μ p α β) {n : ℕ} (hn : 1 ≤ n) (j : Fin n)
    {v : EuclideanSpace ℝ (Fin n)} (hv_norm : ‖v‖ = 1)
    (hv_eig : jacobiMatrix α β n *ᵥ v.ofLp = gaussNode hs hn j • v.ofLp) :
    μ.real (Set.Icc a b) * v ⟨0, hn⟩ ^ 2 = gaussWeight hs hn j := by
  obtain ⟨c, hc⟩ := exists_smul_orthonormalMomentVec_of_mulVec_eq hs hn hv_eig
  have hv_sq : ∑ k : Fin n, v k ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hv_norm, one_pow]
  have hvc : ∀ k : Fin n, v k = c * (p k).eval (gaussNode hs hn j) := fun k ↦ by
    simpa [orthonormalMomentVec_apply] using congrFun hc k
  have hc_sq : c ^ 2 * ∑ k : Fin n, (p k).eval (gaussNode hs hn j) ^ 2 = 1 := by
    calc c ^ 2 * ∑ k : Fin n, (p k).eval (gaussNode hs hn j) ^ 2
        = ∑ k : Fin n, (c * (p k).eval (gaussNode hs hn j)) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ k : Fin n, v k ^ 2 := by simp_rw [← hvc]
      _ = 1 := hv_sq
  have hm₀ : 0 < μ.real (Set.Icc a b) := hs.measureReal_Icc_pos
  have hp0_sq : μ.real (Set.Icc a b) * (p 0).eval (gaussNode hs hn j) ^ 2 = 1 := by
    have hrpow : (μ.real (Set.Icc a b)) ^ (-(1 / 2 : ℝ)) *
        (μ.real (Set.Icc a b)) ^ (-(1 / 2 : ℝ)) = (μ.real (Set.Icc a b))⁻¹ := by
      rw [← Real.rpow_add hm₀]
      norm_num
      exact Real.rpow_neg_one _
    rw [hs.eval_zero_poly, sq, hrpow, mul_inv_cancel₀ hm₀.ne']
  rw [hvc ⟨0, hn⟩, gaussWeight_def]
  have hgoal : μ.real (Set.Icc a b) * (c * (p 0).eval (gaussNode hs hn j)) ^ 2 = c ^ 2 := by
    calc μ.real (Set.Icc a b) * (c * (p 0).eval (gaussNode hs hn j)) ^ 2
        = c ^ 2 * (μ.real (Set.Icc a b) * (p 0).eval (gaussNode hs hn j) ^ 2) := by ring
      _ = c ^ 2 * 1 := by rw [hp0_sq]
      _ = c ^ 2 := mul_one _
  rw [hgoal]
  exact eq_inv_of_mul_eq_one_left hc_sq

/-- Discrete Christoffel–Darboux row-orthogonality of the polynomials `p_0, …, p_{n-1}` with
respect to the Gaussian quadrature nodes and weights. -/
theorem sum_gaussWeight_mul_eval_mul_eval
    (hs : IsThreeTermOrthonormalSystem a b μ p α β) {n : ℕ} (hn : 1 ≤ n) (k l : Fin n) :
    ∑ j : Fin n,
        gaussWeight hs hn j * (p k).eval (gaussNode hs hn j) * (p l).eval (gaussNode hs hn j) =
      if k = l then 1 else 0 := by
  classical
  set hJ := jacobiMatrix_isHermitian α β n
  have hinj_eig : Function.Injective hJ.eigenvalues := by
    intro i j hij
    by_contra hne
    let b := hJ.eigenvectorBasis
    have hvi : jacobiMatrix α β n *ᵥ ⇑(b i) = hJ.eigenvalues i • ⇑(b i) :=
      hJ.mulVec_eigenvectorBasis i
    have hvj : jacobiMatrix α β n *ᵥ ⇑(b j) = hJ.eigenvalues i • ⇑(b j) :=
      hij ▸ hJ.mulVec_eigenvectorBasis j
    obtain ⟨ci, hci⟩ := exists_smul_orthonormalMomentVec_of_mulVec_eq hs hn hvi
    obtain ⟨cj, hcj⟩ := exists_smul_orthonormalMomentVec_of_mulVec_eq hs hn hvj
    have horth : inner ℝ (b i) (b j) = 0 := b.orthonormal.2 hne
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hci, hcj,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at horth
    have hci_ne : ci ≠ 0 := by
      intro h0
      have hbi0 : ⇑(b i) = 0 := by simp [hci, h0]
      exact b.orthonormal.ne_zero i (PiLp.ext fun r ↦ congrFun hbi0 r)
    have hcj_ne : cj ≠ 0 := by
      intro h0
      have hbj0 : ⇑(b j) = 0 := by simp [hcj, h0]
      exact b.orthonormal.ne_zero j (PiLp.ext fun r ↦ congrFun hbj0 r)
    have hdot_pos : 0 < dotProduct (orthonormalMomentVec p n (hJ.eigenvalues i))
        (orthonormalMomentVec p n (hJ.eigenvalues i)) := by
      rw [dotProduct]
      refine Finset.sum_pos' (fun r _ ↦ mul_self_nonneg _) ⟨⟨0, hn⟩, Finset.mem_univ _, ?_⟩
      simp only [orthonormalMomentVec_apply, hs.eval_zero_poly]
      exact mul_pos (Real.rpow_pos_of_pos hs.measureReal_Icc_pos _)
        (Real.rpow_pos_of_pos hs.measureReal_Icc_pos _)
    exact hdot_pos.ne'
      (((mul_eq_zero.mp horth).resolve_left hci_ne |> mul_eq_zero.mp).resolve_left hcj_ne)
  have hrange : ∀ i : Fin n, ∃ j : Fin n, gaussNode hs hn j = hJ.eigenvalues i := by
    intro i
    rw [← exists_ne_zero_mulVec_jacobiMatrix_iff hs hn]
    refine ⟨⇑(hJ.eigenvectorBasis i), ?_, hJ.mulVec_eigenvectorBasis i⟩
    intro h0
    exact hJ.eigenvectorBasis.orthonormal.ne_zero i (PiLp.ext fun r ↦ congrFun h0 r)
  let σ : Fin n ≃ Fin n :=
    Equiv.ofBijective (fun i ↦ Classical.choose (hrange i))
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i₁ i₂ h ↦ by
        have h1 : gaussNode hs hn (Classical.choose (hrange i₁)) = hJ.eigenvalues i₁ :=
          Classical.choose_spec (hrange i₁)
        have h2 : gaussNode hs hn (Classical.choose (hrange i₂)) = hJ.eigenvalues i₂ :=
          Classical.choose_spec (hrange i₂)
        exact hinj_eig (h1.symm.trans ((congrArg (gaussNode hs hn) h).trans h2)), rfl⟩)
  have hσ : ∀ i : Fin n, gaussNode hs hn (σ i) = hJ.eigenvalues i := fun i ↦
    Classical.choose_spec (hrange i)
  let U := hJ.eigenvectorUnitary
  have hU_row : ∑ i : Fin n, hJ.eigenvectorBasis i k * hJ.eigenvectorBasis i l =
      if k = l then 1 else 0 := by
    have hmul : ((U : Matrix (Fin n) (Fin n) ℝ) * star (U : Matrix (Fin n) (Fin n) ℝ)) k l =
        (1 : Matrix (Fin n) (Fin n) ℝ) k l :=
      congrArg (fun M ↦ M k l) (Unitary.coe_mul_star_self U)
    simpa [U, Matrix.mul_apply, Matrix.one_apply] using hmul
  have hterm : ∀ i : Fin n,
      hJ.eigenvectorBasis i k * hJ.eigenvectorBasis i l =
        gaussWeight hs hn (σ i) * (p k).eval (gaussNode hs hn (σ i)) *
          (p l).eval (gaussNode hs hn (σ i)) := by
    intro i
    have heig : jacobiMatrix α β n *ᵥ (hJ.eigenvectorBasis i).ofLp =
        gaussNode hs hn (σ i) • (hJ.eigenvectorBasis i).ofLp := by
      rw [hσ i]
      exact hJ.mulVec_eigenvectorBasis i
    obtain ⟨c, hc⟩ := exists_smul_orthonormalMomentVec_of_mulVec_eq hs hn heig
    have hnorm : ‖hJ.eigenvectorBasis i‖ = 1 := hJ.eigenvectorBasis.orthonormal.1 i
    have hv_sq : ∑ r : Fin n, hJ.eigenvectorBasis i r ^ 2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq, hnorm, one_pow]
    have hvc : ∀ r : Fin n,
        hJ.eigenvectorBasis i r = c * (p r).eval (gaussNode hs hn (σ i)) := fun r ↦ by
      simpa [orthonormalMomentVec_apply] using congrFun hc r
    have hc_sq : c ^ 2 = gaussWeight hs hn (σ i) := by
      rw [gaussWeight_def]
      refine eq_inv_of_mul_eq_one_left ?_
      calc c ^ 2 * ∑ r : Fin n, (p r).eval (gaussNode hs hn (σ i)) ^ 2
          = ∑ r : Fin n, (c * (p r).eval (gaussNode hs hn (σ i))) ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ ↦ by ring
        _ = ∑ r : Fin n, hJ.eigenvectorBasis i r ^ 2 := by simp_rw [← hvc]
        _ = 1 := hv_sq
    rw [hvc k, hvc l, ← hc_sq]
    ring
  rw [← σ.sum_comp fun j ↦
    gaussWeight hs hn j * (p k).eval (gaussNode hs hn j) * (p l).eval (gaussNode hs hn j)]
  simp_rw [← hterm]
  exact hU_row

/-- The sum of the `n` Gaussian quadrature weights equals the total mass `μ.real (Set.Icc a b)`. -/
@[simp, grind =]
theorem sum_gaussWeight
    (hs : IsThreeTermOrthonormalSystem a b μ p α β) {n : ℕ} (hn : 1 ≤ n) :
    ∑ j : Fin n, gaussWeight hs hn j = μ.real (Set.Icc a b) := by
  have h00 := sum_gaussWeight_mul_eval_mul_eval hs hn ⟨0, hn⟩ ⟨0, hn⟩
  simp only [↓reduceIte, hs.eval_zero_poly] at h00
  have hm₀ : 0 < μ.real (Set.Icc a b) := hs.measureReal_Icc_pos
  have hp0_sq : μ.real (Set.Icc a b) *
      ((μ.real (Set.Icc a b)) ^ (-(1 / 2 : ℝ)) * (μ.real (Set.Icc a b)) ^ (-(1 / 2 : ℝ))) = 1 := by
    have hrpow : (μ.real (Set.Icc a b)) ^ (-(1 / 2 : ℝ)) *
        (μ.real (Set.Icc a b)) ^ (-(1 / 2 : ℝ)) = (μ.real (Set.Icc a b))⁻¹ := by
      rw [← Real.rpow_add hm₀]
      norm_num
      exact Real.rpow_neg_one _
    rw [hrpow, mul_inv_cancel₀ hm₀.ne']
  calc ∑ j : Fin n, gaussWeight hs hn j
      = ∑ j : Fin n, gaussWeight hs hn j *
          (μ.real (Set.Icc a b) *
            ((μ.real (Set.Icc a b)) ^ (-(1 / 2 : ℝ)) *
              (μ.real (Set.Icc a b)) ^ (-(1 / 2 : ℝ)))) := by
          simp_rw [hp0_sq, mul_one]
    _ = μ.real (Set.Icc a b) *
          ∑ j : Fin n, gaussWeight hs hn j * (μ.real (Set.Icc a b)) ^ (-(1 / 2 : ℝ)) *
            (μ.real (Set.Icc a b)) ^ (-(1 / 2 : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = μ.real (Set.Icc a b) * 1 := by rw [h00]
    _ = μ.real (Set.Icc a b) := mul_one _

private lemma integral_eval_eq_sum_gaussWeight_of_mem_degreeLT
    (hs : IsThreeTermOrthonormalSystem a b μ p α β) {n : ℕ} (hn : 1 ≤ n)
    {r : ℝ[X]} (hr : r ∈ Polynomial.degreeLT ℝ n) :
    ∫ x, r.eval x ∂μ = ∑ j : Fin n, gaussWeight hs hn j * r.eval (gaussNode hs hn j) := by
  rw [← span_poly_Iio_eq_degreeLT hs n] at hr
  induction hr using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨k, hk_mem, rfl⟩ := hq
    have hk : k < n := Set.mem_Iio.mp hk_mem
    have hm₀ : 0 < μ.real (Set.Icc a b) := hs.measureReal_Icc_pos
    have hp0_inv : (μ.real (Set.Icc a b)) ^ (1 / 2 : ℝ) *
        (μ.real (Set.Icc a b)) ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add hm₀]
      norm_num
    have hint_pk : ∫ x, (p k).eval x ∂μ =
        (μ.real (Set.Icc a b)) ^ (1 / 2 : ℝ) * ∫ x, (p k).eval x * (p 0).eval x ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp
      rw [hs.eval_zero_poly]
      calc (p k).eval x = (p k).eval x * 1 := (mul_one _).symm
        _ = (p k).eval x *
              ((μ.real (Set.Icc a b)) ^ (1 / 2 : ℝ) *
                (μ.real (Set.Icc a b)) ^ (-(1 / 2 : ℝ))) := by rw [hp0_inv]
        _ = (μ.real (Set.Icc a b)) ^ (1 / 2 : ℝ) *
              ((p k).eval x * (μ.real (Set.Icc a b)) ^ (-(1 / 2 : ℝ))) := by ring
    have hsum_pk : ∑ j : Fin n, gaussWeight hs hn j * (p k).eval (gaussNode hs hn j) =
        (μ.real (Set.Icc a b)) ^ (1 / 2 : ℝ) *
          ∑ j : Fin n, gaussWeight hs hn j * (p k).eval (gaussNode hs hn j) *
            (p 0).eval (gaussNode hs hn j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hs.eval_zero_poly]
      calc gaussWeight hs hn j * (p k).eval (gaussNode hs hn j)
          = gaussWeight hs hn j * (p k).eval (gaussNode hs hn j) *
              ((μ.real (Set.Icc a b)) ^ (1 / 2 : ℝ) *
                (μ.real (Set.Icc a b)) ^ (-(1 / 2 : ℝ))) := by rw [hp0_inv, mul_one]
        _ = (μ.real (Set.Icc a b)) ^ (1 / 2 : ℝ) *
              (gaussWeight hs hn j * (p k).eval (gaussNode hs hn j) *
                (μ.real (Set.Icc a b)) ^ (-(1 / 2 : ℝ))) := by ring
    rw [hint_pk, hsum_pk, hs.integral_eval_mul k 0]
    have hdisc := sum_gaussWeight_mul_eval_mul_eval hs hn ⟨k, hk⟩ ⟨0, hn⟩
    dsimp at hdisc
    rw [hdisc]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hne : (⟨k, hk⟩ : Fin n) ≠ ⟨0, hn⟩ := fun h ↦ hk0 (congrArg Fin.val h)
      simp [hk0, hne]
  | zero => simp
  | add q₁ q₂ _ _ ih₁ ih₂ =>
    have h1 : Integrable (fun x ↦ q₁.eval x) μ := hs.integrable_of_continuous q₁.continuous
    have h2 : Integrable (fun x ↦ q₂.eval x) μ := hs.integrable_of_continuous q₂.continuous
    simp_rw [eval_add, mul_add]
    rw [integral_add h1 h2, Finset.sum_add_distrib, ih₁, ih₂]
  | smul c q _ ih =>
    simp_rw [eval_smul, smul_eq_mul]
    rw [integral_const_mul, ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Degree-`(2n - 1)` exactness of Gaussian quadrature**: for `1 ≤ n` and every polynomial
`q ∈ Polynomial.degreeLE ℝ (2 * n - 1)`,
`∫ x, q.eval x ∂μ = ∑ j : Fin n, gaussWeight hs hn j * q.eval (gaussNode hs hn j)`. -/
theorem integral_eval_eq_sum_gaussWeight_mul
    (hs : IsThreeTermOrthonormalSystem a b μ p α β) {n : ℕ} (hn : 1 ≤ n)
    {q : ℝ[X]} (hq : q ∈ Polynomial.degreeLE ℝ (2 * n - 1 : ℕ)) :
    ∫ x, q.eval x ∂μ = ∑ j : Fin n, gaussWeight hs hn j * q.eval (gaussNode hs hn j) := by
  set g : ℝ[X] := C (p n).leadingCoeff⁻¹ * p n
  have hκ_ne : (p n).leadingCoeff ≠ 0 := (hs.leadingCoeff_pos n).ne'
  have hg_monic : g.Monic := by
    rw [Polynomial.Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hκ_ne]
  have hg_deg : g.degree = n := by
    rw [degree_C_mul (inv_ne_zero hκ_ne), hs.degree_eq n]
  have hg_natDeg : g.natDegree = n := natDegree_eq_of_degree_eq_some hg_deg
  let r : ℝ[X] := q %ₘ g
  let s : ℝ[X] := q /ₘ g
  have hdiv : r + g * s = q := Polynomial.modByMonic_add_div q g
  have hr_deg : r ∈ Polynomial.degreeLT ℝ n := by
    rw [Polynomial.mem_degreeLT, ← hg_deg]
    exact Polynomial.degree_modByMonic_lt q hg_monic
  have hs_deg : s ∈ Polynomial.degreeLT ℝ n := by
    rw [Polynomial.mem_degreeLT]
    by_cases hs0 : s = 0
    · rw [hs0, degree_zero]
      exact WithBot.bot_lt_coe n
    · have hq0 : q ≠ 0 := by
        intro h0
        apply hs0
        dsimp [s]
        rw [h0, zero_divByMonic]
      rw [degree_eq_natDegree hs0]
      have hs_nd : s.natDegree = q.natDegree - n := by
        dsimp [s]
        rw [Polynomial.natDegree_divByMonic q hg_monic, hg_natDeg]
      have hq_nd : q.natDegree ≤ 2 * n - 1 := by
        rw [Polynomial.mem_degreeLE, degree_eq_natDegree hq0, Nat.cast_le] at hq
        exact hq
      rw [Nat.cast_lt]
      omega
  have hq_decomp : q = r + (C (p n).leadingCoeff⁻¹ * s) * p n := by
    calc q = r + g * s := hdiv.symm
      _ = r + (C (p n).leadingCoeff⁻¹ * s) * p n := by
          dsimp [g]
          ring
  have hcs_deg : C (p n).leadingCoeff⁻¹ * s ∈ Polynomial.degreeLT ℝ n := by
    have hsmul : C (p n).leadingCoeff⁻¹ * s = (p n).leadingCoeff⁻¹ • s :=
      (smul_eq_C_mul _).symm
    rw [hsmul]
    exact Submodule.smul_mem _ _ hs_deg
  have hint_orth : ∫ x, ((C (p n).leadingCoeff⁻¹ * s) * p n).eval x ∂μ = 0 := by
    have hmul : ∀ x, ((C (p n).leadingCoeff⁻¹ * s) * p n).eval x =
        (C (p n).leadingCoeff⁻¹ * s).eval x * (p n).eval x := fun x ↦ eval_mul
    simp_rw [hmul]
    exact integral_eval_mul_eq_zero_of_mem_degreeLT hs hcs_deg
  have hint_r : Integrable (fun x ↦ r.eval x) μ := hs.integrable_of_continuous r.continuous
  have hint_sp : Integrable (fun x ↦ ((C (p n).leadingCoeff⁻¹ * s) * p n).eval x) μ :=
    hs.integrable_of_continuous ((C (p n).leadingCoeff⁻¹ * s) * p n).continuous
  have hint_q : ∫ x, q.eval x ∂μ = ∫ x, r.eval x ∂μ := by
    rw [hq_decomp]
    simp_rw [eval_add]
    rw [integral_add hint_r hint_sp, hint_orth, add_zero]
  have hsum_q : ∑ j : Fin n, gaussWeight hs hn j * q.eval (gaussNode hs hn j) =
      ∑ j : Fin n, gaussWeight hs hn j * r.eval (gaussNode hs hn j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hq_decomp, eval_add, eval_mul, eval_gaussNode hs hn j, mul_zero, add_zero]
  rw [hint_q, hsum_q]
  exact integral_eval_eq_sum_gaussWeight_of_mem_degreeLT hs hn hr_deg

end Quadrature

/-! ### Universal degree-`2n` barrier and Pólya–Steklov uniform error bound -/

section Barrier

variable {a b : ℝ} {μ : Measure ℝ} {p : ℕ → ℝ[X]} {α β : ℕ → ℝ}

/-- **Degree-`2n` impossibility barrier**: for arbitrary nodes `z : Fin n → ℝ` and weights
`u : Fin n → ℝ`, there exists `q ∈ Polynomial.degreeLE ℝ (2 * n)` such that
`∫ x, q.eval x ∂μ ≠ ∑ j : Fin n, u j * q.eval (z j)`. -/
theorem exists_degreeLE_two_mul_integral_ne_sum
    (hs : IsThreeTermOrthonormalSystem a b μ p α β) {n : ℕ} (z u : Fin n → ℝ) :
    ∃ q ∈ Polynomial.degreeLE ℝ (2 * n : ℕ),
      ∫ x, q.eval x ∂μ ≠ ∑ j : Fin n, u j * q.eval (z j) := by
  let r : ℝ[X] := ∏ j : Fin n, (X - C (z j))
  have hr_monic : r.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _
  have hr_natDeg : r.natDegree = n := by
    rw [Polynomial.natDegree_prod _ _ fun j _ ↦ (Polynomial.monic_X_sub_C _).ne_zero]
    simp
  refine ⟨r ^ 2, ?_, ?_⟩
  · rw [Polynomial.mem_degreeLE]
    have hr2_monic : (r ^ 2).Monic := hr_monic.pow 2
    rw [degree_eq_natDegree hr2_monic.ne_zero, Polynomial.natDegree_pow, hr_natDeg,
      mul_comm, Nat.cast_mul, Nat.cast_ofNat]
  · have hsum0 : ∑ j : Fin n, u j * (r ^ 2).eval (z j) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hr0 : r.eval (z j) = 0 := by
        simp only [r, eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
      simp [eval_pow, hr0]
    rw [hsum0]
    have hint_pos : 0 < ∫ x, (r ^ 2).eval x ∂μ := by
      simp_rw [eval_pow]
      exact hs.integral_eval_sq_pos hr_monic.ne_zero
    exact hint_pos.ne'

end Barrier

section PolyaSteklov

variable {a b : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ] {p : ℕ → ℝ[X]} {α β : ℕ → ℝ}

/-- **Pólya–Steklov best uniform approximation error bound**: for `1 ≤ n` and every
`f : C(Set.Icc a b, ℝ)`, the error between the integral of `f` over `Set.Icc a b` (with respect
to the subspace measure `μ.comap Subtype.val`) and the `n`-point Gaussian quadrature sum is at
most `2 * μ.real (Set.Icc a b) * E_{2n-1}(f)`. -/
theorem abs_integral_sub_sum_gaussWeight_le
    (hs : IsThreeTermOrthonormalSystem a b μ p α β) {n : ℕ} (hn : 1 ≤ n)
    (f : C(Set.Icc a b, ℝ)) :
    |(∫ x : Set.Icc a b, f x ∂Measure.comap Subtype.val μ) -
        ∑ j : Fin n, gaussWeight hs hn j * f ⟨gaussNode hs hn j, gaussNode_mem_Icc hs hn j⟩| ≤
      2 * μ.real (Set.Icc a b) * Polynomial.bestUniformError a b (2 * n - 1) f := by
  obtain ⟨q, hq_deg, hq_err⟩ := Polynomial.exists_bestUniformApproximant a b (2 * n - 1) f
  set g : C(Set.Icc a b, ℝ) := f - q.toContinuousMapOn (Set.Icc a b)
  let extF : ℝ → ℝ := fun x ↦ f (Set.projIcc a b hs.le x)
  let extG : ℝ → ℝ := fun x ↦ g (Set.projIcc a b hs.le x)
  have hextG_cont : Continuous extG := g.continuous.comp continuous_projIcc
  have hsub_int : ∫ x : Set.Icc a b, f x ∂Measure.comap Subtype.val μ = ∫ x, extF x ∂μ := by
    have h1 : (fun x : Set.Icc a b ↦ f x) = fun x : Set.Icc a b ↦ extF x.val := by
      ext x
      simp [extF, Set.projIcc_val]
    rw [h1, integral_subtype_comap measurableSet_Icc extF,
      Measure.restrict_eq_self_of_ae_mem hs.ae_mem_Icc]
  have hae_decomp : extF =ᵐ[μ] fun x ↦ extG x + q.eval x := by
    filter_upwards [hs.ae_mem_Icc] with x hx
    have hp : Set.projIcc a b hs.le x = ⟨x, hx⟩ := Set.projIcc_of_mem hs.le hx
    simp [extF, extG, g, hp]
  have hint_decomp : ∫ x, extF x ∂μ = ∫ x, extG x ∂μ + ∫ x, q.eval x ∂μ := by
    have h1 := hs.integrable_of_continuous hextG_cont
    have h2 := hs.integrable_of_continuous q.continuous
    rw [integral_congr_ae hae_decomp, integral_add h1 h2]
  have hsum_decomp :
      ∑ j : Fin n, gaussWeight hs hn j * f ⟨gaussNode hs hn j, gaussNode_mem_Icc hs hn j⟩ =
        (∑ j : Fin n, gaussWeight hs hn j * g ⟨gaussNode hs hn j, gaussNode_mem_Icc hs hn j⟩) +
          ∑ j : Fin n, gaussWeight hs hn j * q.eval (gaussNode hs hn j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfg : f ⟨gaussNode hs hn j, gaussNode_mem_Icc hs hn j⟩ =
        g ⟨gaussNode hs hn j, gaussNode_mem_Icc hs hn j⟩ + q.eval (gaussNode hs hn j) := by
      simp [g]
    rw [hfg, mul_add]
  have hexact := integral_eval_eq_sum_gaussWeight_mul hs hn hq_deg
  have hdiff :
      (∫ x : Set.Icc a b, f x ∂Measure.comap Subtype.val μ) -
          ∑ j : Fin n, gaussWeight hs hn j * f ⟨gaussNode hs hn j, gaussNode_mem_Icc hs hn j⟩ =
        (∫ x, extG x ∂μ) -
          ∑ j : Fin n, gaussWeight hs hn j * g ⟨gaussNode hs hn j, gaussNode_mem_Icc hs hn j⟩ := by
    rw [hsub_int, hint_decomp, hsum_decomp, hexact]
    ring
  have hbound_int : |∫ x, extG x ∂μ| ≤ μ.real (Set.Icc a b) * ‖g‖ := by
    calc |∫ x, extG x ∂μ|
        = ‖∫ x, extG x ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖g‖ * μ.real Set.univ :=
          norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun x ↦
            ContinuousMap.norm_coe_le_norm g (Set.projIcc a b hs.le x))
      _ = μ.real (Set.Icc a b) * ‖g‖ := by
          rw [hs.measureReal_Icc_eq_univ, mul_comm]
  have hbound_sum :
      |∑ j : Fin n, gaussWeight hs hn j * g ⟨gaussNode hs hn j, gaussNode_mem_Icc hs hn j⟩| ≤
        μ.real (Set.Icc a b) * ‖g‖ := by
    calc |∑ j : Fin n, gaussWeight hs hn j * g ⟨gaussNode hs hn j, gaussNode_mem_Icc hs hn j⟩|
        ≤ ∑ j : Fin n, |gaussWeight hs hn j * g ⟨gaussNode hs hn j, gaussNode_mem_Icc hs hn j⟩| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n,
            gaussWeight hs hn j * |g ⟨gaussNode hs hn j, gaussNode_mem_Icc hs hn j⟩| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_of_pos (gaussWeight_pos hs hn j)]
      _ ≤ ∑ j : Fin n, gaussWeight hs hn j * ‖g‖ := by
          gcongr with j
          · exact (gaussWeight_pos hs hn j).le
          · simpa [Real.norm_eq_abs] using
              ContinuousMap.norm_coe_le_norm g ⟨gaussNode hs hn j, gaussNode_mem_Icc hs hn j⟩
      _ = (∑ j : Fin n, gaussWeight hs hn j) * ‖g‖ := (Finset.sum_mul _ _ _).symm
      _ = μ.real (Set.Icc a b) * ‖g‖ := by rw [sum_gaussWeight hs hn]
  rw [hdiff]
  calc |(∫ x, extG x ∂μ) -
          ∑ j : Fin n, gaussWeight hs hn j * g ⟨gaussNode hs hn j, gaussNode_mem_Icc hs hn j⟩|
      ≤ |∫ x, extG x ∂μ| +
          |∑ j : Fin n, gaussWeight hs hn j * g ⟨gaussNode hs hn j, gaussNode_mem_Icc hs hn j⟩| :=
        abs_sub _ _
    _ ≤ μ.real (Set.Icc a b) * ‖g‖ + μ.real (Set.Icc a b) * ‖g‖ :=
        add_le_add hbound_int hbound_sum
    _ = 2 * μ.real (Set.Icc a b) * Polynomial.bestUniformError a b (2 * n - 1) f := by
        rw [← hq_err]
        ring

end PolyaSteklov

end Polynomial

end
