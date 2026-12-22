/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.HilbertStiefel.Defs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import PaperLib.Geometry.Riemannian.WeightedStiefelExp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Harms–Mennucci Geodesics, Subspace Reduction, and Sectional Curvature on $S_K(E)$

Riemannian geodesic flow, exponential map, isometric finite-dimensional subspace reduction, and
sectional curvature bounds on the $K$-frame Hilbert–Stiefel manifold $S_K(E)$:

1. **Harms–Mennucci Riemannian geodesics**: $2K \times 2K$ block generator `geodesicBlock`,
   closed-form geodesic curve `hilbertStiefelExpCurve` and exponential map `hilbertStiefelExp`,
   scalar ray scaling `hilbertStiefelExpCurve_smul`, global $C^\infty$ smoothness
   `contDiff_hilbertStiefelExp`, first and second Fréchet derivatives at zero
   ($D\exp_\Phi(0) = \mathrm{id}$, $D^2\exp_\Phi(0)[\Psi, \Psi] = -\Phi(\Psi^* \Psi) \in
   N_\Phi S_K(E)$), global $S_K(E)$ invariance `hilbertStiefelExpCurve_mem`, constant speed
   `norm_hilbertStiefelExpVel`, semigroup flow law `hilbertStiefelExpCurve_add`, and time reversal
   `hilbertStiefelExpCurve_neg_vel`.
2. **Isometric subspace reduction and sectional curvature**: functorial transport `mapQuasimatrix`
   along linear isometries $T : E \to_{\mathrm{li}} E'$, universal $2K$-subspace isometric
   reduction `exists_subspace_isometry_to_euclidean` into $\mathbb{R}^{2K}$, and the sharp
   universal Gauss-equation sectional curvature bound `secCurvature_le_one` ($K_{\max} \le 1$).

## Main declarations

* `HilbertStiefel.geodesicBlock`, `HilbertStiefel.hilbertStiefelExpCurve`,
  `HilbertStiefel.hilbertStiefelExp`, `HilbertStiefel.hilbertStiefelExpVel`.
* `HilbertStiefel.contDiff_hilbertStiefelExp`, `HilbertStiefel.hasFDerivAt_hilbertStiefelExp_zero`,
  `HilbertStiefel.secondDeriv_hilbertStiefelExp_zero`,
  `HilbertStiefel.tangentProjCLM_secondDeriv_hilbertStiefelExp_zero`.
* `HilbertStiefel.hilbertStiefelExpCurve_mem`, `HilbertStiefel.hilbertStiefelExp_mem`,
  `HilbertStiefel.outerProd_hilbertStiefelExpVel`, `HilbertStiefel.norm_hilbertStiefelExpVel`,
  `HilbertStiefel.hilbertStiefelExpCurve_add`, `HilbertStiefel.hilbertStiefelExpCurve_neg_vel`.
* `HilbertStiefel.mapQuasimatrix`, `HilbertStiefel.exists_subspace_isometry_to_euclidean`,
  `HilbertStiefel.secCurvature`, `HilbertStiefel.secCurvature_le_one`.

## References

* Harshwardhan Praveen, Jacob Brown, Christopher Earls, *chebgreen: Learning and Interpolating
  Continuous Empirical Green's Functions from Data*, arXiv:2501.18715 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Topology
open scoped BigOperators ContDiff InnerProductSpace Manifold Matrix Matrix.Norms.Frobenius

namespace HilbertStiefel

private lemma eq_of_sq_eq_sq_nonneg {a b : ℝ} (h : a ^ 2 = b ^ 2) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a = b :=
  le_antisymm (le_of_sq_le_sq h.le hb) (le_of_sq_le_sq h.symm.le ha)

/-! ### 1. Harms–Mennucci Riemannian Geodesics and Exponential Map -/

section Geodesics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : ℕ}

/-- The $2K \times 2K$ block generator matrix
$B(\Phi, \Psi) = \begin{bmatrix} \Phi^* \Psi & -\Psi^* \Psi \\ I_K & \Phi^* \Psi \end{bmatrix}$
governing the closed-form Harms–Mennucci Riemannian geodesic on $S_K(E)$. -/
def geodesicBlock (Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)) :
    Matrix (Fin K ⊕ Fin K) (Fin K ⊕ Fin K) ℝ :=
  Matrix.fromBlocks (outerProd Φ Ψ) (-(outerProd Ψ Ψ)) 1 (outerProd Φ Ψ)

/-- Definitional expansion of `HilbertStiefel.geodesicBlock`. -/
theorem geodesicBlock_def (Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)) :
    geodesicBlock Φ Ψ = Matrix.fromBlocks (outerProd Φ Ψ) (-(outerProd Ψ Ψ)) 1 (outerProd Φ Ψ) :=
  rfl

/-- Closed-form Harms–Mennucci Riemannian geodesic curve $\gamma_{\Phi, \Psi}(t)$ on $S_K(E)$
starting at $\Phi$ with initial velocity $\Psi$:
$\gamma_{\Phi, \Psi}(t) = (\Phi M(t) + \Psi N(t)) \exp(-t \Phi^* \Psi)$, where
$\exp(t B(\Phi, \Psi)) = \begin{bmatrix} M(t) & * \\ N(t) & * \end{bmatrix}$. -/
noncomputable def hilbertStiefelExpCurve (Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)) (t : ℝ) :
    PiLp 2 (fun _ : Fin K ↦ E) :=
  let Emat := NormedSpace.exp (t • geodesicBlock Φ Ψ)
  rightMatMul (rightMatMul Φ Emat.toBlocks₁₁ + rightMatMul Ψ Emat.toBlocks₂₁)
    (NormedSpace.exp (-(t • outerProd Φ Ψ)))

/-- Definitional expansion of `HilbertStiefel.hilbertStiefelExpCurve`. -/
theorem hilbertStiefelExpCurve_def (Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)) (t : ℝ) :
    hilbertStiefelExpCurve Φ Ψ t =
      let Emat := NormedSpace.exp (t • geodesicBlock Φ Ψ)
      rightMatMul (rightMatMul Φ Emat.toBlocks₁₁ + rightMatMul Ψ Emat.toBlocks₂₁)
        (NormedSpace.exp (-(t • outerProd Φ Ψ))) := rfl

/-- The Riemannian exponential map $\exp_\Phi(\Psi) = \gamma_{\Phi, \Psi}(1)$ on $S_K(E)$. -/
noncomputable def hilbertStiefelExp (Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)) :
    PiLp 2 (fun _ : Fin K ↦ E) :=
  hilbertStiefelExpCurve Φ Ψ 1

/-- Definitional expansion of `HilbertStiefel.hilbertStiefelExp`. -/
theorem hilbertStiefelExp_def (Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)) :
    hilbertStiefelExp Φ Ψ = hilbertStiefelExpCurve Φ Ψ 1 := rfl

@[simp]
theorem hilbertStiefelExpCurve_zero (Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)) :
    hilbertStiefelExpCurve Φ Ψ 0 = Φ := by
  have h1mat : NormedSpace.exp ((0 : ℝ) • geodesicBlock Φ Ψ) = 1 := by
    rw [zero_smul, NormedSpace.exp_zero]
  have h11 : (1 : Matrix (Fin K ⊕ Fin K) (Fin K ⊕ Fin K) ℝ).toBlocks₁₁ = 1 := by
    ext i j
    simp [Matrix.toBlocks₁₁, Matrix.one_apply]
  have h21 : (1 : Matrix (Fin K ⊕ Fin K) (Fin K ⊕ Fin K) ℝ).toBlocks₂₁ = 0 := by
    ext i j
    simp [Matrix.toBlocks₂₁]
  rw [hilbertStiefelExpCurve_def, h1mat]
  dsimp only
  rw [h11, h21, rightMatMul_one, rightMatMul_zero, add_zero, zero_smul, neg_zero,
    NormedSpace.exp_zero, rightMatMul_one]

@[simp]
theorem hilbertStiefelExp_zero (Φ : PiLp 2 (fun _ : Fin K ↦ E)) :
    hilbertStiefelExp Φ 0 = Φ := by
  rw [hilbertStiefelExp_def, hilbertStiefelExpCurve_def]
  let Z : Matrix (Fin K) (Fin K) ℝ := 0
  let I : Matrix (Fin K) (Fin K) ℝ := 1
  let N : Matrix (Fin K ⊕ Fin K) (Fin K ⊕ Fin K) ℝ := Matrix.fromBlocks Z Z I Z
  have hB0 : geodesicBlock Φ (0 : PiLp 2 (fun _ : Fin K ↦ E)) = N := by
    simp [geodesicBlock, N, Z, I]
  have hBsq : (1 : ℝ) • geodesicBlock Φ (0 : PiLp 2 (fun _ : Fin K ↦ E)) = N := by
    rw [one_smul, hB0]
  have hsq0 : N ^ 2 = 0 := by
    rw [sq, Matrix.fromBlocks_multiply]
    simp [Z]
  have hpow0 : ∀ k : ℕ, 2 ≤ k → N ^ k = 0 := fun k hk ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, k = 2 + m := ⟨k - 2, by omega⟩
    rw [pow_add, hsq0, Matrix.zero_mul]
  have hexpB : NormedSpace.exp N = 1 + N := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    have hfin : (∑' k : ℕ, (Nat.factorial k : ℝ)⁻¹ • N ^ k) =
        ∑ k ∈ Finset.range 2, (Nat.factorial k : ℝ)⁻¹ • N ^ k := by
      refine tsum_eq_sum fun k hk ↦ ?_
      have hk2 : 2 ≤ k := by
        rw [Finset.mem_range, not_lt] at hk
        exact hk
      rw [hpow0 k hk2, smul_zero]
    dsimp only
    rw [hfin, Finset.sum_range_succ, Finset.sum_range_one]
    simp
  have h11 : (1 + N).toBlocks₁₁ = 1 := by
    ext i j
    simp [Matrix.toBlocks₁₁, N, Z, Matrix.one_apply]
  rw [hBsq, hexpB]
  dsimp only
  rw [h11, rightMatMul_one, zero_rightMatMul, add_zero, outerProd_zero_right,
    smul_zero, neg_zero, NormedSpace.exp_zero, rightMatMul_one]

private lemma exp_intertwine {n : Type*} [Fintype n] [DecidableEq n]
    (D X Y : Matrix n n ℝ) (h : D * X = Y * D) :
    D * NormedSpace.exp X = NormedSpace.exp Y * D :=
  (SemiconjBy.exp_right h).eq

/-- Exact scaling law $\gamma_{\Phi, s\Psi}(t) = \gamma_{\Phi, \Psi}(t s)$ for all scalars
$s, t \in \mathbb{R}$, proved via non-singular block-diagonal intertwining without division by
$s$. -/
theorem hilbertStiefelExpCurve_smul (Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)) (s t : ℝ) :
    hilbertStiefelExpCurve Φ (s • Ψ) t = hilbertStiefelExpCurve Φ Ψ (t * s) := by
  let D : Matrix (Fin K ⊕ Fin K) (Fin K ⊕ Fin K) ℝ :=
    Matrix.fromBlocks (1 : Matrix (Fin K) (Fin K) ℝ) 0 0 (s • (1 : Matrix (Fin K) (Fin K) ℝ))
  have hinter : D * (t • geodesicBlock Φ (s • Ψ)) = ((t * s) • geodesicBlock Φ Ψ) * D := by
    ext (i | i) (j | j) <;>
      simp [D, geodesicBlock, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply,
        mul_assoc, mul_left_comm, mul_comm]
  have hexp :=
    exp_intertwine D (t • geodesicBlock Φ (s • Ψ)) ((t * s) • geodesicBlock Φ Ψ) hinter
  have h11 : (NormedSpace.exp (t • geodesicBlock Φ (s • Ψ))).toBlocks₁₁ =
      (NormedSpace.exp ((t * s) • geodesicBlock Φ Ψ)).toBlocks₁₁ := by
    ext i j
    have hij := congrFun (congrFun hexp (Sum.inl i)) (Sum.inl j)
    change NormedSpace.exp (t • geodesicBlock Φ (s • Ψ)) (Sum.inl i) (Sum.inl j) =
      NormedSpace.exp ((t * s) • geodesicBlock Φ Ψ) (Sum.inl i) (Sum.inl j)
    simpa [D, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using hij
  have h21 : s • (NormedSpace.exp (t • geodesicBlock Φ (s • Ψ))).toBlocks₂₁ =
      (NormedSpace.exp ((t * s) • geodesicBlock Φ Ψ)).toBlocks₂₁ := by
    ext i j
    have hij := congrFun (congrFun hexp (Sum.inr i)) (Sum.inl j)
    change s * NormedSpace.exp (t • geodesicBlock Φ (s • Ψ)) (Sum.inr i) (Sum.inl j) =
      NormedSpace.exp ((t * s) • geodesicBlock Φ Ψ) (Sum.inr i) (Sum.inl j)
    simpa [D, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using hij
  rw [hilbertStiefelExpCurve_def, hilbertStiefelExpCurve_def]
  dsimp only
  rw [h11, rightMatMul_smul_left, ← rightMatMul_smul_right, h21, outerProd_smul_right, smul_smul]

/-- Ray characterization of the exponential map:
$\exp_\Phi(t \Psi) = \gamma_{\Phi, \Psi}(t)$ for all $t \in \mathbb{R}$. -/
theorem hilbertStiefelExp_smul_eq_curve (Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)) (t : ℝ) :
    hilbertStiefelExp Φ (t • Ψ) = hilbertStiefelExpCurve Φ Ψ t := by
  rw [hilbertStiefelExp_def, hilbertStiefelExpCurve_smul, one_mul]

private noncomputable def matrixEntryCLM {l m : Type} [Fintype l] [Fintype m]
    (r : l) (c : m) : Matrix l m ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M r c
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun M ↦ by
      rw [one_mul]
      refine le_of_sq_le_sq ?_ (norm_nonneg M)
      rw [Real.norm_eq_abs, sq_abs, ← real_inner_self_eq_norm_sq,
        Matrix.frobenius_real_inner_eq_sum_mul]
      simp only [← sq]
      exact (Finset.single_le_sum (fun j _ ↦ sq_nonneg (M r j)) (Finset.mem_univ c)).trans
        (Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (M i j))
          (Finset.mem_univ r))

private def basisMatrix {l m : Type} [DecidableEq l] [DecidableEq m]
    (r : l) (c : m) : Matrix l m ℝ :=
  Matrix.of fun i j ↦ if i = r ∧ j = c then 1 else 0

private lemma matrix_eq_sum_basisMatrix {l m : Type} [Fintype l] [Fintype m]
    [DecidableEq l] [DecidableEq m] (M : Matrix l m ℝ) :
    M = ∑ r : l, ∑ c : m, M r c • basisMatrix r c := by
  ext i j
  simp only [basisMatrix, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  simp [ite_and]

private lemma contDiff_geodesicBlock {n : ℕ∞ω} :
    ContDiff ℝ n (fun p : PiLp 2 (fun _ : Fin K ↦ E) × PiLp 2 (fun _ : Fin K ↦ E) ↦
      geodesicBlock p.1 p.2) := by
  have hA : ContDiff ℝ n (fun p : PiLp 2 (fun _ : Fin K ↦ E) × PiLp 2 (fun _ : Fin K ↦ E) ↦
      outerProd p.1 p.2) := contDiff_outerProd
  have hG : ContDiff ℝ n (fun p : PiLp 2 (fun _ : Fin K ↦ E) × PiLp 2 (fun _ : Fin K ↦ E) ↦
      -outerProd p.2 p.2) :=
    (contDiff_outerProd.comp (contDiff_snd.prodMk contDiff_snd)).neg
  have hcoord : ∀ r c : Fin K ⊕ Fin K,
      ContDiff ℝ n (fun p : PiLp 2 (fun _ : Fin K ↦ E) × PiLp 2 (fun _ : Fin K ↦ E) ↦
        geodesicBlock p.1 p.2 r c) := by
    rintro (r | r) (c | c)
    · exact (matrixEntryCLM r c).contDiff.comp hA
    · exact (matrixEntryCLM r c).contDiff.comp hG
    · exact contDiff_const
    · exact (matrixEntryCLM r c).contDiff.comp hA
  have hsum : (fun p : PiLp 2 (fun _ : Fin K ↦ E) × PiLp 2 (fun _ : Fin K ↦ E) ↦
      geodesicBlock p.1 p.2) = fun p ↦
      ∑ r : Fin K ⊕ Fin K, ∑ c : Fin K ⊕ Fin K,
        (geodesicBlock p.1 p.2 r c) • basisMatrix r c :=
    funext fun p ↦ matrix_eq_sum_basisMatrix (geodesicBlock p.1 p.2)
  rw [hsum]
  exact ContDiff.sum fun r _ ↦ ContDiff.sum fun c _ ↦ (hcoord r c).smul contDiff_const

/-- Joint $C^\infty$ smoothness of the Riemannian exponential map
$(\Phi, \Psi) \mapsto \exp_\Phi(\Psi)$ on $E^K \times E^K$. -/
theorem contDiff_hilbertStiefelExp {n : ℕ∞ω} :
    ContDiff ℝ n (fun p : PiLp 2 (fun _ : Fin K ↦ E) × PiLp 2 (fun _ : Fin K ↦ E) ↦
      hilbertStiefelExp p.1 p.2) := by
  have hexp_sm : ∀ (m : Type) [Fintype m] [DecidableEq m],
      ContDiff ℝ n (NormedSpace.exp : Matrix m m ℝ → Matrix m m ℝ) := fun m _ _ ↦
    contDiff_iff_contDiffAt.mpr fun x ↦ (NormedSpace.exp_analytic x).contDiffAt
  have hexpB : ContDiff ℝ n (fun p : PiLp 2 (fun _ : Fin K ↦ E) × PiLp 2 (fun _ : Fin K ↦ E) ↦
      NormedSpace.exp (geodesicBlock p.1 p.2)) :=
    (hexp_sm (Fin K ⊕ Fin K)).comp contDiff_geodesicBlock
  have hcoordB : ∀ (r c : Fin K ⊕ Fin K),
      ContDiff ℝ n (fun p : PiLp 2 (fun _ : Fin K ↦ E) × PiLp 2 (fun _ : Fin K ↦ E) ↦
        NormedSpace.exp (geodesicBlock p.1 p.2) r c) := fun r c ↦
    (matrixEntryCLM r c).contDiff.comp hexpB
  have h11 : ContDiff ℝ n (fun p : PiLp 2 (fun _ : Fin K ↦ E) × PiLp 2 (fun _ : Fin K ↦ E) ↦
      (NormedSpace.exp (geodesicBlock p.1 p.2)).toBlocks₁₁) := by
    have hsum : (fun p : PiLp 2 (fun _ : Fin K ↦ E) × PiLp 2 (fun _ : Fin K ↦ E) ↦
        (NormedSpace.exp (geodesicBlock p.1 p.2)).toBlocks₁₁) = fun p ↦
        ∑ i : Fin K, ∑ j : Fin K,
          NormedSpace.exp (geodesicBlock p.1 p.2) (Sum.inl i) (Sum.inl j) •
            basisMatrix i j :=
      funext fun p ↦ matrix_eq_sum_basisMatrix _
    rw [hsum]
    exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
      (hcoordB (Sum.inl i) (Sum.inl j)).smul contDiff_const
  have h21 : ContDiff ℝ n (fun p : PiLp 2 (fun _ : Fin K ↦ E) × PiLp 2 (fun _ : Fin K ↦ E) ↦
      (NormedSpace.exp (geodesicBlock p.1 p.2)).toBlocks₂₁) := by
    have hsum : (fun p : PiLp 2 (fun _ : Fin K ↦ E) × PiLp 2 (fun _ : Fin K ↦ E) ↦
        (NormedSpace.exp (geodesicBlock p.1 p.2)).toBlocks₂₁) = fun p ↦
        ∑ i : Fin K, ∑ j : Fin K,
          NormedSpace.exp (geodesicBlock p.1 p.2) (Sum.inr i) (Sum.inl j) •
            basisMatrix i j :=
      funext fun p ↦ matrix_eq_sum_basisMatrix _
    rw [hsum]
    exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
      (hcoordB (Sum.inr i) (Sum.inl j)).smul contDiff_const
  have hexpA : ContDiff ℝ n (fun p : PiLp 2 (fun _ : Fin K ↦ E) × PiLp 2 (fun _ : Fin K ↦ E) ↦
      NormedSpace.exp (-outerProd p.1 p.2)) :=
    (hexp_sm (Fin K)).comp contDiff_outerProd.neg
  have hfront : ContDiff ℝ n (fun p : PiLp 2 (fun _ : Fin K ↦ E) × PiLp 2 (fun _ : Fin K ↦ E) ↦
      rightMatMul p.1 (NormedSpace.exp (geodesicBlock p.1 p.2)).toBlocks₁₁ +
        rightMatMul p.2 (NormedSpace.exp (geodesicBlock p.1 p.2)).toBlocks₂₁) :=
    (contDiff_rightMatMul.comp (contDiff_fst.prodMk h11)).add
      (contDiff_rightMatMul.comp (contDiff_snd.prodMk h21))
  have heq :
      ((fun p : PiLp 2 (fun _ : Fin K ↦ E) × Matrix (Fin K) (Fin K) ℝ ↦
          rightMatMul p.1 p.2) ∘
        fun p : PiLp 2 (fun _ : Fin K ↦ E) × PiLp 2 (fun _ : Fin K ↦ E) ↦
          (rightMatMul p.1 (NormedSpace.exp (geodesicBlock p.1 p.2)).toBlocks₁₁ +
              rightMatMul p.2 (NormedSpace.exp (geodesicBlock p.1 p.2)).toBlocks₂₁,
            NormedSpace.exp (-outerProd p.1 p.2))) =
      fun p : PiLp 2 (fun _ : Fin K ↦ E) × PiLp 2 (fun _ : Fin K ↦ E) ↦
        hilbertStiefelExp p.1 p.2 := by
    ext1 p
    simp only [Function.comp_apply, hilbertStiefelExp_def, hilbertStiefelExpCurve_def, one_smul]
  rw [← heq]
  exact contDiff_rightMatMul.comp (hfront.prodMk hexpA)

/-- $C^\infty$ smoothness of $\exp_\Phi : E^K \to E^K$ for each basepoint $\Phi$. -/
theorem contDiff_hilbertStiefelExp_right (Φ : PiLp 2 (fun _ : Fin K ↦ E)) {n : ℕ∞ω} :
    ContDiff ℝ n (hilbertStiefelExp Φ) := by
  have heq :
      ((fun p : PiLp 2 (fun _ : Fin K ↦ E) × PiLp 2 (fun _ : Fin K ↦ E) ↦
          hilbertStiefelExp p.1 p.2) ∘
        fun y : PiLp 2 (fun _ : Fin K ↦ E) ↦ (Φ, y)) =
      hilbertStiefelExp Φ :=
    funext fun _ ↦ rfl
  rw [← heq]
  exact (@contDiff_hilbertStiefelExp E _ _ K n).comp
    ((contDiff_const (c := Φ)).prodMk (contDiff_id (E := PiLp 2 (fun _ : Fin K ↦ E))))

private lemma hasDerivAt_matrix_mul_local {l m n : Type*} [Finite l] [Fintype m] [Finite n]
    {f : ℝ → Matrix l m ℝ} {g : ℝ → Matrix m n ℝ} {f' : Matrix l m ℝ} {g' : Matrix m n ℝ}
    {t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s * g s) (f' * g t + f t * g') t := by
  have := Fintype.ofFinite l
  have := Fintype.ofFinite n
  let B : Matrix l m ℝ →L[ℝ] Matrix m n ℝ →L[ℝ] Matrix l n ℝ :=
    LinearMap.mkContinuous₂
      { toFun := fun X ↦
          { toFun := fun Y ↦ X * Y
            map_add' := Matrix.mul_add X
            map_smul' := fun c Y ↦ Matrix.mul_smul X c Y }
        map_add' := fun X₁ X₂ ↦ by ext i j; simp [Matrix.add_mul]
        map_smul' := fun c X ↦ by ext i j; simp [Matrix.smul_mul] }
      1 (fun X Y ↦ by rw [one_mul]; exact Matrix.frobenius_norm_mul X Y)
  exact (B.hasDerivAt_of_bilinear (fun _ ↦ hf) (fun _ ↦ hg)).congr_deriv (add_comm _ _)

private lemma hasDerivAt_rightMatMul
    {f : ℝ → PiLp 2 (fun _ : Fin K ↦ E)} {A : ℝ → Matrix (Fin K) (Fin K) ℝ}
    {f' : PiLp 2 (fun _ : Fin K ↦ E)} {A' : Matrix (Fin K) (Fin K) ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hA : HasDerivAt A A' t) :
    HasDerivAt (fun s ↦ rightMatMul (f s) (A s)) (rightMatMul f' (A t) + rightMatMul (f t) A') t :=
  ((rightMatMulBL E K).hasDerivAt_of_bilinear (fun _ ↦ hf) (fun _ ↦ hA)).congr_deriv
    (add_comm _ _)

private noncomputable def toBlocksCLM (K : ℕ) :
    (Matrix (Fin K ⊕ Fin K) (Fin K ⊕ Fin K) ℝ →L[ℝ] Matrix (Fin K) (Fin K) ℝ) ×
    (Matrix (Fin K ⊕ Fin K) (Fin K ⊕ Fin K) ℝ →L[ℝ] Matrix (Fin K) (Fin K) ℝ) ×
    (Matrix (Fin K ⊕ Fin K) (Fin K ⊕ Fin K) ℝ →L[ℝ] Matrix (Fin K) (Fin K) ℝ) ×
    (Matrix (Fin K ⊕ Fin K) (Fin K ⊕ Fin K) ℝ →L[ℝ] Matrix (Fin K) (Fin K) ℝ) :=
  let mk (f : Matrix (Fin K ⊕ Fin K) (Fin K ⊕ Fin K) ℝ →ₗ[ℝ] Matrix (Fin K) (Fin K) ℝ)
      (hle : ∀ M, ‖f M‖ ≤ ‖M‖) :
      Matrix (Fin K ⊕ Fin K) (Fin K ⊕ Fin K) ℝ →L[ℝ] Matrix (Fin K) (Fin K) ℝ :=
    f.mkContinuous 1 fun M ↦ by rw [one_mul]; exact hle M
  have hle_sum : ∀ (M : Matrix (Fin K ⊕ Fin K) (Fin K ⊕ Fin K) ℝ)
      (r : Fin K → Fin K ⊕ Fin K) (c : Fin K → Fin K ⊕ Fin K)
      (hr : Function.Injective r) (hc : Function.Injective c),
      ‖Matrix.of (fun i j ↦ M (r i) (c j))‖ ≤ ‖M‖ := by
    intro M r c hr hc
    refine le_of_sq_le_sq ?_ (norm_nonneg M)
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Matrix.of_apply, ← sq]
    calc ∑ i : Fin K, ∑ j : Fin K, M (r i) (c j) ^ 2
        ≤ ∑ i : Fin K, ∑ y : Fin K ⊕ Fin K, M (r i) y ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← Finset.sum_image (f := fun y ↦ M (r i) y ^ 2) (fun a _ b _ h ↦ hc h)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ ↦ sq_nonneg _
      _ ≤ ∑ x : Fin K ⊕ Fin K, ∑ y : Fin K ⊕ Fin K, M x y ^ 2 := by
          rw [← Finset.sum_image (f := fun x ↦ ∑ y : Fin K ⊕ Fin K, M x y ^ 2)
            (fun a _ b _ h ↦ hr h)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  (mk { toFun := Matrix.toBlocks₁₁, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      (fun M ↦ hle_sum M Sum.inl Sum.inl Sum.inl_injective Sum.inl_injective),
   mk { toFun := Matrix.toBlocks₁₂, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      (fun M ↦ hle_sum M Sum.inl Sum.inr Sum.inl_injective Sum.inr_injective),
   mk { toFun := Matrix.toBlocks₂₁, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      (fun M ↦ hle_sum M Sum.inr Sum.inl Sum.inr_injective Sum.inl_injective),
   mk { toFun := Matrix.toBlocks₂₂, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      (fun M ↦ hle_sum M Sum.inr Sum.inr Sum.inr_injective Sum.inr_injective))

private lemma hasDerivAt_toBlocks₁₁ {f : ℝ → Matrix (Fin K ⊕ Fin K) (Fin K ⊕ Fin K) ℝ}
    {f' : Matrix (Fin K ⊕ Fin K) (Fin K ⊕ Fin K) ℝ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (f s).toBlocks₁₁) f'.toBlocks₁₁ t :=
  ((toBlocksCLM K).1.hasFDerivAt.comp_hasDerivAt t hf).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)

private lemma hasDerivAt_toBlocks₁₂ {f : ℝ → Matrix (Fin K ⊕ Fin K) (Fin K ⊕ Fin K) ℝ}
    {f' : Matrix (Fin K ⊕ Fin K) (Fin K ⊕ Fin K) ℝ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (f s).toBlocks₁₂) f'.toBlocks₁₂ t :=
  ((toBlocksCLM K).2.1.hasFDerivAt.comp_hasDerivAt t hf).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)

private lemma hasDerivAt_toBlocks₂₁ {f : ℝ → Matrix (Fin K ⊕ Fin K) (Fin K ⊕ Fin K) ℝ}
    {f' : Matrix (Fin K ⊕ Fin K) (Fin K ⊕ Fin K) ℝ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (f s).toBlocks₂₁) f'.toBlocks₂₁ t :=
  ((toBlocksCLM K).2.2.1.hasFDerivAt.comp_hasDerivAt t hf).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)

private lemma hasDerivAt_toBlocks₂₂ {f : ℝ → Matrix (Fin K ⊕ Fin K) (Fin K ⊕ Fin K) ℝ}
    {f' : Matrix (Fin K ⊕ Fin K) (Fin K ⊕ Fin K) ℝ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (f s).toBlocks₂₂) f'.toBlocks₂₂ t :=
  ((toBlocksCLM K).2.2.2.hasFDerivAt.comp_hasDerivAt t hf).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)

/-- First derivative $D\exp_\Phi(0) = \mathrm{id}_{E^K}$ of the Riemannian exponential map at the
origin of $T_\Phi S_K(E)$. -/
theorem hasFDerivAt_hilbertStiefelExp_zero (Φ : PiLp 2 (fun _ : Fin K ↦ E)) :
    HasFDerivAt (hilbertStiefelExp Φ)
      (ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin K ↦ E))) 0 := by
  have hdiff : DifferentiableAt ℝ (hilbertStiefelExp Φ) 0 :=
    (contDiff_hilbertStiefelExp_right Φ (n := 1)).differentiable (by norm_num) 0
  refine hdiff.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun Ψ ↦ ?_)
  have hcurve : (fun t : ℝ ↦ hilbertStiefelExp Φ (t • Ψ)) = hilbertStiefelExpCurve Φ Ψ :=
    funext (hilbertStiefelExp_smul_eq_curve Φ Ψ)
  have h1 : HasDerivAt (fun t : ℝ ↦ hilbertStiefelExp Φ (t • Ψ))
      (fderiv ℝ (hilbertStiefelExp Φ) 0 Ψ) 0 := by
    have hsmul : HasDerivAt (fun t : ℝ ↦ t • Ψ) Ψ (0 : ℝ) :=
      ((hasDerivAt_id (0 : ℝ)).smul_const Ψ).congr_deriv (one_smul ℝ Ψ)
    have hdiff0 : HasFDerivAt (hilbertStiefelExp Φ) (fderiv ℝ (hilbertStiefelExp Φ) 0)
        ((0 : ℝ) • Ψ) := by
      rw [zero_smul]
      exact hdiff.hasFDerivAt
    exact (hdiff0.comp_hasDerivAt (0 : ℝ) hsmul).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have h2 : HasDerivAt (hilbertStiefelExpCurve Φ Ψ) Ψ 0 := by
    let B := geodesicBlock Φ Ψ
    let A := outerProd Φ Ψ
    have hB : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • B)) B 0 := by
      have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) B (0 : ℝ)
      rw [zero_smul, NormedSpace.exp_zero, Matrix.one_mul] at h
      exact h
    have hA : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (-(u • A))) (-A) 0 := by
      have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-A) (0 : ℝ)
      rw [zero_smul, NormedSpace.exp_zero, Matrix.one_mul] at h
      exact h.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u ↦ congrArg NormedSpace.exp (smul_neg u A).symm)
    have hM := hasDerivAt_toBlocks₁₁ hB
    have hN := hasDerivAt_toBlocks₂₁ hB
    have hfront : HasDerivAt (fun u : ℝ ↦
        rightMatMul Φ (NormedSpace.exp (u • B)).toBlocks₁₁ +
          rightMatMul Ψ (NormedSpace.exp (u • B)).toBlocks₂₁) (rightMatMul Φ A + Ψ) 0 := by
      have hf1 := hasDerivAt_rightMatMul (hasDerivAt_const (0 : ℝ) Φ) hM
      have hf2 := hasDerivAt_rightMatMul (hasDerivAt_const (0 : ℝ) Ψ) hN
      refine ((hf1.add hf2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      simp [B, geodesicBlock, A]
    have htot := hasDerivAt_rightMatMul hfront hA
    have h11 : (1 : Matrix (Fin K ⊕ Fin K) (Fin K ⊕ Fin K) ℝ).toBlocks₁₁ = 1 := by
      ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]
    have h21 : (1 : Matrix (Fin K ⊕ Fin K) (Fin K ⊕ Fin K) ℝ).toBlocks₂₁ = 0 := by
      ext i j; simp [Matrix.toBlocks₂₁]
    refine htot.congr_deriv ?_
    rw [zero_smul, neg_zero, zero_smul, NormedSpace.exp_zero, NormedSpace.exp_zero,
      rightMatMul_one, h11, h21, rightMatMul_one, rightMatMul_zero, add_zero,
      rightMatMul_neg_right, add_neg_cancel_comm]
  rw [hcurve] at h1
  exact h1.unique h2

@[simp]
theorem fderiv_hilbertStiefelExp_zero (Φ : PiLp 2 (fun _ : Fin K ↦ E)) :
    fderiv ℝ (hilbertStiefelExp Φ) 0 =
      ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin K ↦ E)) :=
  (hasFDerivAt_hilbertStiefelExp_zero Φ).fderiv

/-- Velocity curve $\dot{\gamma}_{\Phi, \Psi}(t)$ along the Harms–Mennucci geodesic. -/
noncomputable def hilbertStiefelExpVel (Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)) (t : ℝ) :
    PiLp 2 (fun _ : Fin K ↦ E) :=
  let Emat := NormedSpace.exp (t • geodesicBlock Φ Ψ)
  rightMatMul (rightMatMul Φ Emat.toBlocks₁₂ + rightMatMul Ψ Emat.toBlocks₂₂)
    (NormedSpace.exp (-(t • outerProd Φ Ψ)))

/-- Definitional expansion of `HilbertStiefel.hilbertStiefelExpVel`. -/
theorem hilbertStiefelExpVel_def (Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)) (t : ℝ) :
    hilbertStiefelExpVel Φ Ψ t =
      let Emat := NormedSpace.exp (t • geodesicBlock Φ Ψ)
      rightMatMul (rightMatMul Φ Emat.toBlocks₁₂ + rightMatMul Ψ Emat.toBlocks₂₂)
        (NormedSpace.exp (-(t • outerProd Φ Ψ))) := rfl

/-- Exact first derivative $\frac{d}{dt}\gamma_{\Phi, \Psi}(t) = \dot{\gamma}_{\Phi, \Psi}(t)$
for every $t \in \mathbb{R}$. -/
theorem hasDerivAt_hilbertStiefelExpCurve (Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)) (t : ℝ) :
    HasDerivAt (hilbertStiefelExpCurve Φ Ψ) (hilbertStiefelExpVel Φ Ψ t) t := by
  let B := geodesicBlock Φ Ψ
  let A := outerProd Φ Ψ
  let E := fun u : ℝ ↦ NormedSpace.exp (u • B)
  have hB : HasDerivAt E (E t * B) t :=
    hasDerivAt_exp_smul_const (𝕂 := ℝ) B t
  have hA : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (-(u • A)))
      (NormedSpace.exp (-(t • A)) * (-A)) t := by
    have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-A) t
    rw [smul_neg] at h
    exact h.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ congrArg NormedSpace.exp (smul_neg u A).symm)
  have hM11 : (E t * B).toBlocks₁₁ = (E t).toBlocks₁₁ * A + (E t).toBlocks₁₂ := by
    ext i j
    simp [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.mul_apply, Fintype.sum_sum_type,
      B, geodesicBlock, A, Matrix.one_apply]
  have hM21 : (E t * B).toBlocks₂₁ = (E t).toBlocks₂₁ * A + (E t).toBlocks₂₂ := by
    ext i j
    simp [Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type,
      B, geodesicBlock, A, Matrix.one_apply]
  have hf1 := hasDerivAt_rightMatMul (hasDerivAt_const t Φ) (hasDerivAt_toBlocks₁₁ hB)
  have hf2 := hasDerivAt_rightMatMul (hasDerivAt_const t Ψ) (hasDerivAt_toBlocks₂₁ hB)
  have hfront : HasDerivAt
      (fun s : ℝ ↦ rightMatMul Φ (E s).toBlocks₁₁ + rightMatMul Ψ (E s).toBlocks₂₁)
      ((rightMatMul 0 (E t).toBlocks₁₁ + rightMatMul Φ (E t * B).toBlocks₁₁) +
        (rightMatMul 0 (E t).toBlocks₂₁ + rightMatMul Ψ (E t * B).toBlocks₂₁)) t :=
    (hf1.add hf2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have htot := hasDerivAt_rightMatMul hfront hA
  refine htot.congr_deriv ?_
  rw [zero_rightMatMul, zero_add, zero_rightMatMul, zero_add, hM11, hM21,
    hilbertStiefelExpVel_def]
  dsimp only
  have hcommA : NormedSpace.exp (-(t • A)) * A = A * NormedSpace.exp (-(t • A)) := by
    simpa only [neg_smul] using ((Commute.refl A).smul_left (-t)).exp_left.eq
  simp only [rightMatMul_add_left, rightMatMul_add_right, rightMatMul_mul, Matrix.mul_neg,
    rightMatMul_neg_right, Matrix.mul_assoc, hcommA]
  dsimp only [E, B, A]
  abel

/-- Exact second derivative of the Harms–Mennucci geodesic curve at every $t \in \mathbb{R}$:
$\frac{d}{dt}\dot{\gamma}_{\Phi, \Psi}(t) =
-\gamma_{\Phi, \Psi}(t)\bigl(\exp(t \Phi^* \Psi)(\Psi^* \Psi)\exp(-t \Phi^* \Psi)\bigr)$. -/
theorem hasDerivAt_hilbertStiefelExpVel (Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)) (t : ℝ) :
    HasDerivAt (hilbertStiefelExpVel Φ Ψ)
      (-rightMatMul (hilbertStiefelExpCurve Φ Ψ t)
        (NormedSpace.exp (t • outerProd Φ Ψ) * outerProd Ψ Ψ *
          NormedSpace.exp (-(t • outerProd Φ Ψ)))) t := by
  let B := geodesicBlock Φ Ψ
  let A := outerProd Φ Ψ
  let G := outerProd Ψ Ψ
  let E := fun u : ℝ ↦ NormedSpace.exp (u • B)
  have hB : HasDerivAt E (E t * B) t :=
    hasDerivAt_exp_smul_const (𝕂 := ℝ) B t
  have hA : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (-(u • A)))
      (NormedSpace.exp (-(t • A)) * (-A)) t := by
    have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-A) t
    rw [smul_neg] at h
    exact h.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ congrArg NormedSpace.exp (smul_neg u A).symm)
  have hM12 : (E t * B).toBlocks₁₂ = (E t).toBlocks₁₁ * (-G) + (E t).toBlocks₁₂ * A := by
    ext i j
    simp [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.mul_apply, Fintype.sum_sum_type,
      B, geodesicBlock, A, G]
  have hM22 : (E t * B).toBlocks₂₂ = (E t).toBlocks₂₁ * (-G) + (E t).toBlocks₂₂ * A := by
    ext i j
    simp [Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type,
      B, geodesicBlock, A, G]
  have hf1 := hasDerivAt_rightMatMul (hasDerivAt_const t Φ) (hasDerivAt_toBlocks₁₂ hB)
  have hf2 := hasDerivAt_rightMatMul (hasDerivAt_const t Ψ) (hasDerivAt_toBlocks₂₂ hB)
  have hfront : HasDerivAt
      (fun s : ℝ ↦ rightMatMul Φ (E s).toBlocks₁₂ + rightMatMul Ψ (E s).toBlocks₂₂)
      ((rightMatMul 0 (E t).toBlocks₁₂ + rightMatMul Φ (E t * B).toBlocks₁₂) +
        (rightMatMul 0 (E t).toBlocks₂₂ + rightMatMul Ψ (E t * B).toBlocks₂₂)) t :=
    (hf1.add hf2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have htot := hasDerivAt_rightMatMul hfront hA
  refine htot.congr_deriv ?_
  rw [zero_rightMatMul, zero_add, zero_rightMatMul, zero_add, hM12, hM22,
    hilbertStiefelExpCurve_def]
  dsimp only
  have hcommA : NormedSpace.exp (-(t • A)) * A = A * NormedSpace.exp (-(t • A)) := by
    simpa only [neg_smul] using ((Commute.refl A).smul_left (-t)).exp_left.eq
  have hcancel : NormedSpace.exp (-(t • A)) * NormedSpace.exp (t • A) = 1 := by
    rw [← Matrix.exp_add_of_commute (-(t • A)) (t • A) (Commute.refl _).neg_left,
      neg_add_cancel, NormedSpace.exp_zero]
  trans -rightMatMul (rightMatMul Φ (E t).toBlocks₁₁ + rightMatMul Ψ (E t).toBlocks₂₁)
      (G * NormedSpace.exp (-(t • A)))
  · simp only [rightMatMul_add_left, rightMatMul_add_right, rightMatMul_mul, Matrix.mul_neg,
      rightMatMul_neg_right, rightMatMul_neg_left, Matrix.mul_assoc, hcommA]
    dsimp only [E, B, A, G]
    abel
  · rw [rightMatMul_mul]
    congr 1
    have hcancel' : NormedSpace.exp (-(t • outerProd Φ Ψ)) *
        NormedSpace.exp (t • outerProd Φ Ψ) = 1 := hcancel
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hcancel', Matrix.one_mul]

/-- Normal second derivative of the Riemannian exponential map at the origin: for all
$\Phi, \Psi \in E^K$, $D^2\exp_\Phi(0)[\Psi, \Psi] = -\Phi (\Psi^* \Psi)$. -/
theorem secondDeriv_hilbertStiefelExp_zero (Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)) :
    fderiv ℝ (fderiv ℝ (hilbertStiefelExp Φ)) 0 Ψ Ψ =
      -rightMatMul Φ (outerProd Ψ Ψ) := by
  have hsm : ContDiff ℝ ∞ (hilbertStiefelExp Φ) := contDiff_hilbertStiefelExp_right Φ
  have hdf1 : DifferentiableAt ℝ (fderiv ℝ (hilbertStiefelExp Φ)) 0 :=
    ((hsm.fderiv_right (m := 2) (by norm_num)).differentiable (by simp)) 0
  have hline_deriv : HasDerivAt (fun t : ℝ ↦ fderiv ℝ (hilbertStiefelExp Φ) (t • Ψ))
      (fderiv ℝ (fderiv ℝ (hilbertStiefelExp Φ)) 0 Ψ) 0 := by
    have hs : HasDerivAt (fun t : ℝ ↦ t • Ψ) Ψ (0 : ℝ) :=
      (((hasDerivAt_id (0 : ℝ)).smul_const Ψ).congr_deriv (one_smul ℝ Ψ)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hdf0 : HasFDerivAt (fderiv ℝ (hilbertStiefelExp Φ))
        (fderiv ℝ (fderiv ℝ (hilbertStiefelExp Φ)) 0) ((0 : ℝ) • Ψ) := by
      rw [zero_smul]
      exact hdf1.hasFDerivAt
    exact (hdf0.comp_hasDerivAt (0 : ℝ) hs).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by simp)
  have heval_deriv : HasDerivAt (fun t : ℝ ↦ fderiv ℝ (hilbertStiefelExp Φ) (t • Ψ) Ψ)
      (fderiv ℝ (fderiv ℝ (hilbertStiefelExp Φ)) 0 Ψ Ψ) 0 :=
    (hline_deriv.clm_apply (hasDerivAt_const 0 Ψ)).congr_deriv (by simp)
  have hmatch : (fun t : ℝ ↦ fderiv ℝ (hilbertStiefelExp Φ) (t • Ψ) Ψ) =
      hilbertStiefelExpVel Φ Ψ := by
    ext1 t
    have hcurve : (fun u : ℝ ↦ hilbertStiefelExp Φ (u • Ψ)) = hilbertStiefelExpCurve Φ Ψ :=
      funext (hilbertStiefelExp_smul_eq_curve Φ Ψ)
    have h1 : HasDerivAt (fun u : ℝ ↦ hilbertStiefelExp Φ (u • Ψ))
        (fderiv ℝ (hilbertStiefelExp Φ) (t • Ψ) Ψ) t := by
      have hdf : DifferentiableAt ℝ (hilbertStiefelExp Φ) (t • Ψ) :=
        (hsm.differentiable (by simp)) (t • Ψ)
      have hs : HasDerivAt (fun u : ℝ ↦ u • Ψ) Ψ t :=
        (((hasDerivAt_id t).smul_const Ψ).congr_deriv (one_smul ℝ Ψ)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      exact hdf.hasFDerivAt.comp_hasDerivAt t hs
    rw [hcurve] at h1
    exact h1.unique (hasDerivAt_hilbertStiefelExpCurve Φ Ψ t)
  rw [hmatch] at heval_deriv
  have hvel0 := hasDerivAt_hilbertStiefelExpVel Φ Ψ 0
  have hrhs : -rightMatMul (hilbertStiefelExpCurve Φ Ψ 0)
      (NormedSpace.exp ((0 : ℝ) • outerProd Φ Ψ) * outerProd Ψ Ψ *
        NormedSpace.exp (-((0 : ℝ) • outerProd Φ Ψ))) =
      -rightMatMul Φ (outerProd Ψ Ψ) := by
    simp
  rw [hrhs] at hvel0
  exact heval_deriv.unique hvel0

/-- Vanishing tangential second derivative at the origin: for all $\Phi \in S_K(E)$ and all
$\Psi \in E^K$, $P_\Phi\bigl(D^2\exp_\Phi(0)[\Psi, \Psi]\bigr) = 0$. -/
theorem tangentProjCLM_secondDeriv_hilbertStiefelExp_zero
    {Φ : PiLp 2 (fun _ : Fin K ↦ E)} (hΦ : Φ ∈ stiefelSet E K)
    (Ψ : PiLp 2 (fun _ : Fin K ↦ E)) :
    tangentProjCLM Φ (fderiv ℝ (fderiv ℝ (hilbertStiefelExp Φ)) 0 Ψ Ψ) = 0 := by
  have hsym : Matrix.symPart (outerProd Ψ Ψ) = outerProd Ψ Ψ := by
    ext i j
    simp [Matrix.symPart_apply, outerProd_apply, real_inner_comm]
    ring
  rw [secondDeriv_hilbertStiefelExp_zero, map_neg, tangentProjCLM_apply,
    outerProd_self_rightMatMul hΦ, hsym, sub_self, neg_zero]

private lemma exp_geodesicBlock_gram {Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)}
    (hΨ : Ψ ∈ tangentSubmodule E K Φ) (t : ℝ) :
    let B := geodesicBlock Φ Ψ
    let Kmat : Matrix (Fin K ⊕ Fin K) (Fin K ⊕ Fin K) ℝ :=
      Matrix.fromBlocks (1 : Matrix (Fin K) (Fin K) ℝ) (outerProd Φ Ψ)
        (-outerProd Φ Ψ) (outerProd Ψ Ψ)
    (NormedSpace.exp (t • B))ᵀ * Kmat * NormedSpace.exp (t • B) = Kmat := by
  intro B Kmat
  have hAskew : (outerProd Φ Ψ)ᵀ = -outerProd Φ Ψ :=
    (mem_tangentSubmodule_iff_transpose_eq_neg Φ Ψ).mp hΨ
  have hGsymm : (outerProd Ψ Ψ)ᵀ = outerProd Ψ Ψ := isSymm_outerProd_self Ψ
  have hskewK : Bᵀ * Kmat + Kmat * B = 0 := by
    have hBt : Bᵀ = Matrix.fromBlocks (-outerProd Φ Ψ) 1 (-outerProd Ψ Ψ) (-outerProd Φ Ψ) := by
      change (Matrix.fromBlocks (outerProd Φ Ψ) (-outerProd Ψ Ψ) 1 (outerProd Φ Ψ))ᵀ = _
      rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_neg, hAskew, hGsymm]
    rw [hBt]
    simp only [B, geodesicBlock, Kmat, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
    ext (i | i) (j | j) <;> simp
  have hderiv : ∀ u : ℝ, HasDerivAt
      (fun r ↦ (NormedSpace.exp (r • B))ᵀ * Kmat * NormedSpace.exp (r • B)) 0 u := fun u ↦ by
    have hE : HasDerivAt (fun r ↦ NormedSpace.exp (r • B))
        (B * NormedSpace.exp (u • B)) u :=
      hasDerivAt_exp_smul_const' (𝕂 := ℝ) B u
    have hEt : HasDerivAt (fun r ↦ (NormedSpace.exp (r • B))ᵀ)
        (B * NormedSpace.exp (u • B))ᵀ u := by
      let T : Matrix (Fin K ⊕ Fin K) (Fin K ⊕ Fin K) ℝ →L[ℝ]
          Matrix (Fin K ⊕ Fin K) (Fin K ⊕ Fin K) ℝ :=
        (Matrix.transposeLinearEquiv (Fin K ⊕ Fin K) (Fin K ⊕ Fin K) ℝ ℝ).toLinearMap.mkContinuous
          1 fun X ↦ by rw [one_mul]; exact (Matrix.frobenius_norm_transpose X).le
      exact T.hasFDerivAt.comp_hasDerivAt u hE
    have h1 := hasDerivAt_matrix_mul_local hEt (hasDerivAt_const u Kmat)
    refine (hasDerivAt_matrix_mul_local h1 hE).congr_deriv ?_
    rw [Matrix.mul_zero, add_zero, Matrix.transpose_mul]
    calc (NormedSpace.exp (u • B))ᵀ * Bᵀ * Kmat * NormedSpace.exp (u • B) +
          (NormedSpace.exp (u • B))ᵀ * Kmat * (B * NormedSpace.exp (u • B))
        = (NormedSpace.exp (u • B))ᵀ * (Bᵀ * Kmat + Kmat * B) * NormedSpace.exp (u • B) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hskewK, Matrix.mul_zero, Matrix.zero_mul]
  have hc := is_const_of_deriv_eq_zero (fun u ↦ (hderiv u).differentiableAt)
    (fun u ↦ (hderiv u).deriv) t 0
  rw [zero_smul, NormedSpace.exp_zero, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at hc
  exact hc

private lemma exp_geodesicBlock_gram_blocks {Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)}
    (hΨ : Ψ ∈ tangentSubmodule E K Φ) (t : ℝ) :
    let Emat := NormedSpace.exp (t • geodesicBlock Φ Ψ)
    let M11 := Emat.toBlocks₁₁
    let M12 := Emat.toBlocks₁₂
    let M21 := Emat.toBlocks₂₁
    let M22 := Emat.toBlocks₂₂
    let A := outerProd Φ Ψ
    let G := outerProd Ψ Ψ
    (M11ᵀ * M11 + M21ᵀ * (-A) * M11 + (M11ᵀ * A + M21ᵀ * G) * M21 = 1) ∧
    (M11ᵀ * M12 + M21ᵀ * (-A) * M12 + (M11ᵀ * A + M21ᵀ * G) * M22 = A) ∧
    (M12ᵀ * M12 + M22ᵀ * (-A) * M12 + (M12ᵀ * A + M22ᵀ * G) * M22 = G) := by
  intro Emat M11 M12 M21 M22 A G
  have hgram := exp_geodesicBlock_gram hΨ t
  dsimp only at hgram
  have hblocks_eq :
      Matrix.fromBlocks
        (M11ᵀ * M11 + M21ᵀ * (-A) * M11 + (M11ᵀ * A + M21ᵀ * G) * M21)
        (M11ᵀ * M12 + M21ᵀ * (-A) * M12 + (M11ᵀ * A + M21ᵀ * G) * M22)
        (M12ᵀ * M11 + M22ᵀ * (-A) * M11 + (M12ᵀ * A + M22ᵀ * G) * M21)
        (M12ᵀ * M12 + M22ᵀ * (-A) * M12 + (M12ᵀ * A + M22ᵀ * G) * M22) =
      Matrix.fromBlocks (1 : Matrix (Fin K) (Fin K) ℝ) A (-A) G := by
    calc _
        = (NormedSpace.exp (t • geodesicBlock Φ Ψ))ᵀ *
            Matrix.fromBlocks (1 : Matrix (Fin K) (Fin K) ℝ) A (-A) G *
            NormedSpace.exp (t • geodesicBlock Φ Ψ) := by
          conv_rhs =>
            arg 1; arg 1; arg 1
            rw [← Matrix.fromBlocks_toBlocks (NormedSpace.exp (t • geodesicBlock Φ Ψ))]
          conv_rhs =>
            arg 2
            rw [← Matrix.fromBlocks_toBlocks (NormedSpace.exp (t • geodesicBlock Φ Ψ))]
          simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.mul_one,
            Matrix.add_mul, Matrix.mul_assoc]
          rfl
      _ = Matrix.fromBlocks (1 : Matrix (Fin K) (Fin K) ℝ) A (-A) G := hgram
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    have hij := congrFun (congrFun hblocks_eq (Sum.inl i)) (Sum.inl j)
    simpa only [Matrix.fromBlocks_apply₁₁] using hij
  · ext i j
    have hij := congrFun (congrFun hblocks_eq (Sum.inl i)) (Sum.inr j)
    simpa only [Matrix.fromBlocks_apply₁₂] using hij
  · ext i j
    have hij := congrFun (congrFun hblocks_eq (Sum.inr i)) (Sum.inr j)
    simpa only [Matrix.fromBlocks_apply₂₂] using hij

private lemma outerProd_linear_comb (Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E))
    (X Y U V : Matrix (Fin K) (Fin K) ℝ) :
    outerProd (rightMatMul Φ X + rightMatMul Ψ Y) (rightMatMul Φ U + rightMatMul Ψ V) =
      Xᵀ * outerProd Φ Φ * U + Yᵀ * outerProd Ψ Φ * U +
        (Xᵀ * outerProd Φ Ψ + Yᵀ * outerProd Ψ Ψ) * V := by
  simp only [outerProd_add_left, outerProd_add_right, outerProd_rightMatMul_left,
    outerProd_rightMatMul_right, ← Matrix.add_mul]

/-- Global $S_K(E)$ invariance along the Riemannian geodesic: for $\Phi \in S_K(E)$ and
$\Psi \in T_\Phi S_K(E)$, $\gamma_{\Phi, \Psi}(t) \in S_K(E)$ for every $t \in \mathbb{R}$. -/
theorem hilbertStiefelExpCurve_mem {Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)}
    (hΦ : Φ ∈ stiefelSet E K) (hΨ : Ψ ∈ tangentSubmodule E K Φ) (t : ℝ) :
    hilbertStiefelExpCurve Φ Ψ t ∈ stiefelSet E K := by
  let A := outerProd Φ Ψ
  let G := outerProd Ψ Ψ
  let Emat := NormedSpace.exp (t • geodesicBlock Φ Ψ)
  let M11 := Emat.toBlocks₁₁
  let M21 := Emat.toBlocks₂₁
  have hAskew : Aᵀ = -A := (mem_tangentSubmodule_iff_transpose_eq_neg Φ Ψ).mp hΨ
  have hQ : (NormedSpace.exp (-(t • A)))ᵀ * NormedSpace.exp (-(t • A)) = 1 := by
    rw [← smul_neg]
    exact WeightedStiefel.transpose_exp_smul_mul_exp_smul_of_skew
      (by rw [Matrix.transpose_neg, hAskew]) t
  have hb11 : M11ᵀ * M11 + M21ᵀ * (-A) * M11 + (M11ᵀ * A + M21ᵀ * G) * M21 = 1 :=
    (exp_geodesicBlock_gram_blocks hΨ t).1
  have htr : outerProd Ψ Φ = -A := (mem_tangentSubmodule_iff).mp hΨ
  have hfront : outerProd (rightMatMul Φ M11 + rightMatMul Ψ M21)
      (rightMatMul Φ M11 + rightMatMul Ψ M21) = 1 := by
    rw [outerProd_linear_comb, mem_stiefelSet_iff.mp hΦ, Matrix.mul_one, htr]
    exact hb11
  rw [mem_stiefelSet_iff, hilbertStiefelExpCurve_def]
  dsimp only
  rw [outerProd_rightMatMul_left, outerProd_rightMatMul_right, hfront, Matrix.one_mul, hQ]

/-- Manifold membership of the Riemannian exponential: for $\Phi \in S_K(E)$ and
$\Psi \in T_\Phi S_K(E)$, $\exp_\Phi(\Psi) \in S_K(E)$. -/
theorem hilbertStiefelExp_mem {Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)}
    (hΦ : Φ ∈ stiefelSet E K) (hΨ : Ψ ∈ tangentSubmodule E K Φ) :
    hilbertStiefelExp Φ Ψ ∈ stiefelSet E K :=
  hilbertStiefelExpCurve_mem hΦ hΨ 1

/-- Cross-Gram identities along the geodesic curve:
$\gamma(t)^* \dot{\gamma}(t) = \Phi^* \Psi$ (constant) and
$\dot{\gamma}(t)^* \dot{\gamma}(t) = \exp(t \Phi^* \Psi)(\Psi^* \Psi)\exp(-t \Phi^* \Psi)$. -/
theorem outerProd_hilbertStiefelExpVel {Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)}
    (hΦ : Φ ∈ stiefelSet E K) (hΨ : Ψ ∈ tangentSubmodule E K Φ) (t : ℝ) :
    outerProd (hilbertStiefelExpCurve Φ Ψ t) (hilbertStiefelExpVel Φ Ψ t) = outerProd Φ Ψ ∧
      outerProd (hilbertStiefelExpVel Φ Ψ t) (hilbertStiefelExpVel Φ Ψ t) =
        NormedSpace.exp (t • outerProd Φ Ψ) * outerProd Ψ Ψ *
          NormedSpace.exp (-(t • outerProd Φ Ψ)) := by
  let A := outerProd Φ Ψ
  let G := outerProd Ψ Ψ
  let Emat := NormedSpace.exp (t • geodesicBlock Φ Ψ)
  let M11 := Emat.toBlocks₁₁
  let M12 := Emat.toBlocks₁₂
  let M21 := Emat.toBlocks₂₁
  let M22 := Emat.toBlocks₂₂
  have hAskew : Aᵀ = -A := (mem_tangentSubmodule_iff_transpose_eq_neg Φ Ψ).mp hΨ
  have hQt : (NormedSpace.exp (-(t • A)))ᵀ = NormedSpace.exp (t • A) := by
    rw [← Matrix.exp_transpose, Matrix.transpose_neg, Matrix.transpose_smul, hAskew,
      smul_neg, neg_neg]
  have hcomm : Commute (NormedSpace.exp (t • A)) A :=
    (Commute.refl A).smul_left t |>.exp_left
  have hcancel : NormedSpace.exp (t • A) * NormedSpace.exp (-(t • A)) = 1 := by
    rw [← Matrix.exp_add_of_commute (t • A) (-(t • A)) (Commute.refl _).neg_right,
      add_neg_cancel, NormedSpace.exp_zero]
  have hblocks := exp_geodesicBlock_gram_blocks hΨ t
  have hb12 : M11ᵀ * M12 + M21ᵀ * (-A) * M12 + (M11ᵀ * A + M21ᵀ * G) * M22 = A :=
    hblocks.2.1
  have hb22 : M12ᵀ * M12 + M22ᵀ * (-A) * M12 + (M12ᵀ * A + M22ᵀ * G) * M22 = G :=
    hblocks.2.2
  have htr : outerProd Ψ Φ = -A := (mem_tangentSubmodule_iff).mp hΨ
  have h12_front : outerProd (rightMatMul Φ M11 + rightMatMul Ψ M21)
      (rightMatMul Φ M12 + rightMatMul Ψ M22) = A := by
    rw [outerProd_linear_comb, mem_stiefelSet_iff.mp hΦ, Matrix.mul_one, htr]
    exact hb12
  have h22_front : outerProd (rightMatMul Φ M12 + rightMatMul Ψ M22)
      (rightMatMul Φ M12 + rightMatMul Ψ M22) = G := by
    rw [outerProd_linear_comb, mem_stiefelSet_iff.mp hΦ, Matrix.mul_one, htr]
    exact hb22
  rw [hilbertStiefelExpCurve_def, hilbertStiefelExpVel_def]
  dsimp only
  simp only [outerProd_rightMatMul_left, outerProd_rightMatMul_right]
  rw [h12_front, h22_front]
  refine ⟨?_, ?_⟩
  · calc (NormedSpace.exp (-(t • outerProd Φ Ψ)))ᵀ * A * NormedSpace.exp (-(t • outerProd Φ Ψ))
        = NormedSpace.exp (t • A) * A * NormedSpace.exp (-(t • A)) := by rw [hQt]
      _ = (A * NormedSpace.exp (t • A)) * NormedSpace.exp (-(t • A)) := by rw [hcomm.eq]
      _ = A * (NormedSpace.exp (t • A) * NormedSpace.exp (-(t • A))) := Matrix.mul_assoc _ _ _
      _ = outerProd Φ Ψ := by rw [hcancel, Matrix.mul_one]
  · rw [hQt]

/-- Tangentiality of the geodesic velocity $\dot{\gamma}_{\Phi, \Psi}(t) \in
T_{\gamma_{\Phi, \Psi}(t)} S_K(E)$ for every $t \in \mathbb{R}$. -/
theorem hilbertStiefelExpVel_mem_tangent {Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)}
    (hΦ : Φ ∈ stiefelSet E K) (hΨ : Ψ ∈ tangentSubmodule E K Φ) (t : ℝ) :
    hilbertStiefelExpVel Φ Ψ t ∈ tangentSubmodule E K (hilbertStiefelExpCurve Φ Ψ t) := by
  rw [mem_tangentSubmodule_iff, ← transpose_outerProd, (outerProd_hilbertStiefelExpVel hΦ hΨ t).1,
    transpose_outerProd]
  exact (mem_tangentSubmodule_iff).mp hΨ

/-- Exact second derivative of the geodesic curve in intrinsic normal form:
$\ddot{\gamma}_{\Phi, \Psi}(t) = -\gamma_{\Phi, \Psi}(t)\bigl(\dot{\gamma}_{\Phi, \Psi}(t)^*
\dot{\gamma}_{\Phi, \Psi}(t)\bigr)$ for every $t \in \mathbb{R}$. -/
theorem hasSecondDerivAt_hilbertStiefelExpCurve {Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)}
    (hΦ : Φ ∈ stiefelSet E K) (hΨ : Ψ ∈ tangentSubmodule E K Φ) (t : ℝ) :
    HasDerivAt (hilbertStiefelExpVel Φ Ψ)
      (-rightMatMul (hilbertStiefelExpCurve Φ Ψ t)
        (outerProd (hilbertStiefelExpVel Φ Ψ t) (hilbertStiefelExpVel Φ Ψ t))) t := by
  rw [(outerProd_hilbertStiefelExpVel hΦ hΨ t).2]
  exact hasDerivAt_hilbertStiefelExpVel Φ Ψ t

/-- Constant-speed property of geodesics on $S_K(E)$:
$\|\dot{\gamma}_{\Phi, \Psi}(t)\|_{E^K} = \|\Psi\|_{E^K}$ for all $t \in \mathbb{R}$. -/
theorem norm_hilbertStiefelExpVel {Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)}
    (hΦ : Φ ∈ stiefelSet E K) (hΨ : Ψ ∈ tangentSubmodule E K Φ) (t : ℝ) :
    ‖hilbertStiefelExpVel Φ Ψ t‖ = ‖Ψ‖ := by
  have hsq : ‖hilbertStiefelExpVel Φ Ψ t‖ ^ 2 = ‖Ψ‖ ^ 2 := by
    have hcancel : NormedSpace.exp (-(t • outerProd Φ Ψ)) *
        NormedSpace.exp (t • outerProd Φ Ψ) = 1 := by
      rw [← Matrix.exp_add_of_commute (-(t • outerProd Φ Ψ)) (t • outerProd Φ Ψ)
        (Commute.refl _).neg_left, neg_add_cancel, NormedSpace.exp_zero]
    rw [norm_sq_eq_trace_outerProd, (outerProd_hilbertStiefelExpVel hΦ hΨ t).2,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, hcancel, Matrix.one_mul,
      ← norm_sq_eq_trace_outerProd]
  exact eq_of_sq_eq_sq_nonneg hsq (norm_nonneg _) (norm_nonneg _)

/-- Exact geodesic semigroup / flow property:
$\gamma_{\gamma_{\Phi, \Psi}(t), \, \dot{\gamma}_{\Phi, \Psi}(t)}(s) = \gamma_{\Phi, \Psi}(t + s)$
for all $t, s \in \mathbb{R}$. -/
theorem hilbertStiefelExpCurve_add {Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)}
    (hΦ : Φ ∈ stiefelSet E K) (hΨ : Ψ ∈ tangentSubmodule E K Φ) (t s : ℝ) :
    hilbertStiefelExpCurve (hilbertStiefelExpCurve Φ Ψ t)
      (hilbertStiefelExpVel Φ Ψ t) s = hilbertStiefelExpCurve Φ Ψ (t + s) := by
  let A := outerProd Φ Ψ
  let G := outerProd Ψ Ψ
  let Y := NormedSpace.exp (-(t • A))
  let Yinv := NormedSpace.exp (t • A)
  have hY2 : Y * Yinv = 1 := by
    rw [← Matrix.exp_add_of_commute (-(t • A)) (t • A) (Commute.refl _).neg_left,
      neg_add_cancel, NormedSpace.exp_zero]
  have hcommY : Commute Y A := by
    simpa only [Y, neg_smul] using ((Commute.refl A).smul_left (-t)).exp_left
  let R : Matrix (Fin K ⊕ Fin K) (Fin K ⊕ Fin K) ℝ :=
    Matrix.fromBlocks Y 0 0 Y
  have hgram := outerProd_hilbertStiefelExpVel hΦ hΨ t
  have hinter : R * (s • geodesicBlock (hilbertStiefelExpCurve Φ Ψ t)
      (hilbertStiefelExpVel Φ Ψ t)) = (s • geodesicBlock Φ Ψ) * R := by
    rw [geodesicBlock, geodesicBlock, hgram.1, hgram.2]
    simp only [R, Matrix.fromBlocks_smul, Matrix.fromBlocks_multiply, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, neg_zero, smul_zero, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul]
    rw [hcommY.eq]
    congr 2
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hY2, Matrix.one_mul]
  have hexpR := exp_intertwine R (s • geodesicBlock (hilbertStiefelExpCurve Φ Ψ t)
    (hilbertStiefelExpVel Φ Ψ t)) (s • geodesicBlock Φ Ψ) hinter
  have hexp_add : NormedSpace.exp (t • geodesicBlock Φ Ψ) *
      NormedSpace.exp (s • geodesicBlock Φ Ψ) =
      NormedSpace.exp ((t + s) • geodesicBlock Φ Ψ) := by
    rw [add_smul, Matrix.exp_add_of_commute (t • geodesicBlock Φ Ψ) (s • geodesicBlock Φ Ψ)
      (((Commute.refl _).smul_left t).smul_right s)]
  have hexp_add_A : NormedSpace.exp (-(t • A)) * NormedSpace.exp (-(s • A)) =
      NormedSpace.exp (-((t + s) • A)) := by
    have hcommA : Commute (-(t • A)) (-(s • A)) :=
      (((Commute.refl A).smul_left t).smul_right s).neg_left.neg_right
    rw [← Matrix.exp_add_of_commute _ _ hcommA, ← neg_add, ← add_smul]
  let Et := NormedSpace.exp (t • geodesicBlock Φ Ψ)
  let Es := NormedSpace.exp (s • geodesicBlock Φ Ψ)
  let Et' := NormedSpace.exp (s • geodesicBlock (hilbertStiefelExpCurve Φ Ψ t)
    (hilbertStiefelExpVel Φ Ψ t))
  have hM11 : Y * Et'.toBlocks₁₁ = Es.toBlocks₁₁ * Y := by
    ext i j
    have hij := congrFun (congrFun hexpR (Sum.inl i)) (Sum.inl j)
    dsimp only [Matrix.toBlocks₁₁]
    simpa [R, Et', Es, Matrix.mul_apply, Fintype.sum_sum_type] using hij
  have hM21 : Y * Et'.toBlocks₂₁ = Es.toBlocks₂₁ * Y := by
    ext i j
    have hij := congrFun (congrFun hexpR (Sum.inr i)) (Sum.inl j)
    dsimp only [Matrix.toBlocks₂₁]
    simpa [R, Et', Es, Matrix.mul_apply, Fintype.sum_sum_type] using hij
  have hcomb1 : Et.toBlocks₁₁ * (Y * Et'.toBlocks₁₁) + Et.toBlocks₁₂ * (Y * Et'.toBlocks₂₁) =
      (NormedSpace.exp ((t + s) • geodesicBlock Φ Ψ)).toBlocks₁₁ * Y := by
    rw [hM11, hM21, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.add_mul, ← hexp_add]
    congr 1
    ext i j
    dsimp only [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁]
    simp [Et, Es, Matrix.mul_apply, Fintype.sum_sum_type]
  have hcomb2 : Et.toBlocks₂₁ * (Y * Et'.toBlocks₁₁) + Et.toBlocks₂₂ * (Y * Et'.toBlocks₂₁) =
      (NormedSpace.exp ((t + s) • geodesicBlock Φ Ψ)).toBlocks₂₁ * Y := by
    rw [hM11, hM21, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.add_mul, ← hexp_add]
    congr 1
    ext i j
    dsimp only [Matrix.toBlocks₁₁, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]
    simp [Et, Es, Matrix.mul_apply, Fintype.sum_sum_type]
  have hc : hilbertStiefelExpCurve Φ Ψ t =
      rightMatMul (rightMatMul Φ Et.toBlocks₁₁ + rightMatMul Ψ Et.toBlocks₂₁) Y := rfl
  have hv : hilbertStiefelExpVel Φ Ψ t =
      rightMatMul (rightMatMul Φ Et.toBlocks₁₂ + rightMatMul Ψ Et.toBlocks₂₂) Y := rfl
  change rightMatMul
      (rightMatMul (hilbertStiefelExpCurve Φ Ψ t) Et'.toBlocks₁₁ +
        rightMatMul (hilbertStiefelExpVel Φ Ψ t) Et'.toBlocks₂₁)
      (NormedSpace.exp (-(s • outerProd (hilbertStiefelExpCurve Φ Ψ t)
        (hilbertStiefelExpVel Φ Ψ t)))) =
    hilbertStiefelExpCurve Φ Ψ (t + s)
  rw [hgram.1, hc, hv]
  have hfront :
      (rightMatMul (rightMatMul (rightMatMul Φ Et.toBlocks₁₁ + rightMatMul Ψ Et.toBlocks₂₁) Y)
          Et'.toBlocks₁₁ +
        rightMatMul (rightMatMul (rightMatMul Φ Et.toBlocks₁₂ + rightMatMul Ψ Et.toBlocks₂₂) Y)
          Et'.toBlocks₂₁) =
      rightMatMul Φ ((NormedSpace.exp ((t + s) • geodesicBlock Φ Ψ)).toBlocks₁₁ * Y) +
      rightMatMul Ψ ((NormedSpace.exp ((t + s) • geodesicBlock Φ Ψ)).toBlocks₂₁ * Y) := by
    simp only [rightMatMul_add_left, rightMatMul_mul, Matrix.mul_assoc]
    rw [← hcomb1, ← hcomb2, rightMatMul_add_right, rightMatMul_add_right]
    abel
  rw [hfront]
  simp only [rightMatMul_add_left, rightMatMul_mul, Matrix.mul_assoc]
  have hY : Y * NormedSpace.exp (-(s • outerProd Φ Ψ)) =
      NormedSpace.exp (-((t + s) • outerProd Φ Ψ)) := hexp_add_A
  rw [hY]
  rw [hilbertStiefelExpCurve_def]
  dsimp only
  simp only [rightMatMul_add_left, rightMatMul_mul]

/-- Time-reversal identity $\gamma_{\Phi, -\Psi}(s) = \gamma_{\Phi, \Psi}(-s)$ along geodesics. -/
theorem hilbertStiefelExpCurve_neg_vel (Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)) (s : ℝ) :
    hilbertStiefelExpCurve Φ (-Ψ) s = hilbertStiefelExpCurve Φ Ψ (-s) := by
  have h := hilbertStiefelExpCurve_smul Φ Ψ (-1) s
  simpa only [neg_one_smul, mul_neg_one] using h

end Geodesics

/-! ### 2. Isometric Subspace Reduction and Universal Sectional Curvature Bound -/

section SubspaceReductionAndCurvature

/-- Transport of column quasimatrices along a linear isometry $T : E \to_{\mathrm{li}} E'$. -/
def mapQuasimatrix {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] {K : ℕ}
    (T : E →ₗᵢ[ℝ] E') (Φ : PiLp 2 (fun _ : Fin K ↦ E)) :
    PiLp 2 (fun _ : Fin K ↦ E') :=
  WithLp.toLp 2 (fun k ↦ T (Φ k))

@[simp, grind =]
theorem mapQuasimatrix_apply {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] {K : ℕ}
    (T : E →ₗᵢ[ℝ] E') (Φ : PiLp 2 (fun _ : Fin K ↦ E)) (k : Fin K) :
    mapQuasimatrix T Φ k = T (Φ k) := by
  simp [mapQuasimatrix]

@[simp]
theorem outerProd_mapQuasimatrix {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] {K : ℕ}
    (T : E →ₗᵢ[ℝ] E') (Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)) :
    outerProd (mapQuasimatrix T Φ) (mapQuasimatrix T Ψ) = outerProd Φ Ψ := by
  ext i j
  simp [T.inner_map_map]

@[simp]
theorem rightMatMul_mapQuasimatrix {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] {K : ℕ}
    (T : E →ₗᵢ[ℝ] E') (Φ : PiLp 2 (fun _ : Fin K ↦ E)) (A : Matrix (Fin K) (Fin K) ℝ) :
    rightMatMul (mapQuasimatrix T Φ) A = mapQuasimatrix T (rightMatMul Φ A) := by
  ext k
  simp [map_sum, map_smul]

@[simp]
theorem norm_mapQuasimatrix {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] {K : ℕ}
    (T : E →ₗᵢ[ℝ] E') (Φ : PiLp 2 (fun _ : Fin K ↦ E)) :
    ‖mapQuasimatrix T Φ‖ = ‖Φ‖ := by
  have hsq : ‖mapQuasimatrix T Φ‖ ^ 2 = ‖Φ‖ ^ 2 := by
    rw [norm_sq_eq_trace_outerProd, outerProd_mapQuasimatrix, ← norm_sq_eq_trace_outerProd]
  exact eq_of_sq_eq_sq_nonneg hsq (norm_nonneg _) (norm_nonneg _)

@[simp]
theorem mapQuasimatrix_sub {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] {K : ℕ}
    (T : E →ₗᵢ[ℝ] E') (Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)) :
    mapQuasimatrix T (Φ - Ψ) = mapQuasimatrix T Φ - mapQuasimatrix T Ψ := by
  ext k
  simp

/-- Linear isometry transport preserves $S_K$. -/
theorem mapQuasimatrix_mem_stiefelSet {E E' : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] {K : ℕ}
    (T : E →ₗᵢ[ℝ] E') (Φ : PiLp 2 (fun _ : Fin K ↦ E)) :
    mapQuasimatrix T Φ ∈ stiefelSet E' K ↔ Φ ∈ stiefelSet E K := by
  simp [mem_stiefelSet_iff]

/-- Linear isometry transport preserves tangent spaces $T_\Phi S_K$. -/
theorem mapQuasimatrix_mem_tangentSubmodule {E E' : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] {K : ℕ}
    (T : E →ₗᵢ[ℝ] E') (Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)) :
    mapQuasimatrix T Ψ ∈ tangentSubmodule E' K (mapQuasimatrix T Φ) ↔
      Ψ ∈ tangentSubmodule E K Φ := by
  simp [mem_tangentSubmodule_iff]

/-- Linear isometry transport commutes with the tangent projection $P_\Phi$. -/
theorem tangentProjCLM_mapQuasimatrix {E E' : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] {K : ℕ}
    (T : E →ₗᵢ[ℝ] E') (Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)) :
    tangentProjCLM (mapQuasimatrix T Φ) (mapQuasimatrix T Ψ) =
      mapQuasimatrix T (tangentProjCLM Φ Ψ) := by
  rw [tangentProjCLM_apply, outerProd_mapQuasimatrix, rightMatMul_mapQuasimatrix,
    tangentProjCLM_apply, mapQuasimatrix_sub]

@[simp]
theorem hilbertStiefelExpCurve_mapQuasimatrix {E E' : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] {K : ℕ}
    (T : E →ₗᵢ[ℝ] E') (Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)) (t : ℝ) :
    hilbertStiefelExpCurve (mapQuasimatrix T Φ) (mapQuasimatrix T Ψ) t =
      mapQuasimatrix T (hilbertStiefelExpCurve Φ Ψ t) := by
  rw [hilbertStiefelExpCurve_def, hilbertStiefelExpCurve_def]
  dsimp only
  have hB : geodesicBlock (mapQuasimatrix T Φ) (mapQuasimatrix T Ψ) = geodesicBlock Φ Ψ := by
    simp [geodesicBlock]
  rw [hB, outerProd_mapQuasimatrix]
  ext k
  simp [rightMatMul_apply, map_sum, map_smul]

@[simp]
theorem hilbertStiefelExp_mapQuasimatrix {E E' : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] {K : ℕ}
    (T : E →ₗᵢ[ℝ] E') (Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)) :
    hilbertStiefelExp (mapQuasimatrix T Φ) (mapQuasimatrix T Ψ) =
      mapQuasimatrix T (hilbertStiefelExp Φ Ψ) :=
  hilbertStiefelExpCurve_mapQuasimatrix T Φ Ψ 1

/-- Canonical isometric coordinate embedding $\mathbb{R}^d \hookrightarrow \mathbb{R}^m$ for
$d \le m$. -/
def euclideanCastLE {d m : ℕ} (h : d ≤ m) :
    EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) where
  toLinearMap :=
    { toFun := fun x ↦ WithLp.toLp 2 fun j : Fin m ↦
        if hj : j.val < d then x ⟨j.val, hj⟩ else 0
      map_add' := fun x y ↦ by
        ext j
        by_cases hj : j.val < d <;> simp [hj]
      map_smul' := fun c x ↦ by
        ext j
        by_cases hj : j.val < d <;> simp [hj] }
  norm_map' := fun x ↦ by
    have hsq : ‖WithLp.toLp 2 (fun j : Fin m ↦
        if hj : j.val < d then x ⟨j.val, hj⟩ else 0)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      simp only
      rw [Finset.sum_fin_eq_sum_range, Finset.sum_fin_eq_sum_range,
        ← Nat.add_sub_of_le h, Finset.sum_range_add]
      have h1 : ∑ j ∈ Finset.range d,
          (if hj : j < d + (m - d) then
            ‖if hk : j < d then x ⟨j, hk⟩ else 0‖ ^ 2 else 0) =
          ∑ j ∈ Finset.range d, (if hk : j < d then ‖x ⟨j, hk⟩‖ ^ 2 else 0) :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hj' : j < d := Finset.mem_range.mp hj
          have hlt : j < d + (m - d) := by omega
          simp [hj', hlt]
      have h2 : ∑ j ∈ Finset.range (m - d),
          (if hj : d + j < d + (m - d) then
            ‖if hk : d + j < d then x ⟨d + j, hk⟩ else 0‖ ^ 2 else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have hge : ¬(d + j < d) := by omega
          by_cases hlt : d + j < d + (m - d) <;> simp [hge, hlt]
      rw [h1, h2, add_zero]
    exact eq_of_sq_eq_sq_nonneg hsq (norm_nonneg _) (norm_nonneg _)

/-- Universal isometric embedding of the finite-dimensional subspace
$V = \mathrm{span}(\mathrm{range}(\Phi) \cup \mathrm{range}(\Psi)) \subset E$ into
$\mathbb{R}^{2K}$, reducing any pair $(\Phi, \Psi) \in E^K \times E^K$ to the canonical
finite-dimensional Euclidean space $\mathbb{R}^{2K}$ without any rank or completeness
restriction on $E$. -/
theorem exists_subspace_isometry_to_euclidean {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} (Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)) :
    ∃ (Φ₀ Ψ₀ : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin (2 * K)))),
      outerProd Φ₀ Φ₀ = outerProd Φ Φ ∧
      outerProd Φ₀ Ψ₀ = outerProd Φ Ψ ∧
      outerProd Ψ₀ Ψ₀ = outerProd Ψ Ψ ∧
      ‖Ψ₀‖ = ‖Ψ‖ ∧
      ‖hilbertStiefelExp Φ₀ Ψ₀ - Φ₀‖ = ‖hilbertStiefelExp Φ Ψ - Φ‖ ∧
      ‖Ψ₀ - tangentProjCLM Φ₀ (hilbertStiefelExp Φ₀ Ψ₀ - Φ₀)‖ =
        ‖Ψ - tangentProjCLM Φ (hilbertStiefelExp Φ Ψ - Φ)‖ := by
  let V : Submodule ℝ E := Submodule.span ℝ (Set.range (⇑Φ) ∪ Set.range (⇑Ψ))
  have : FiniteDimensional ℝ V :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_range _).union (Set.finite_range _))
  have hrank : Module.finrank ℝ V ≤ 2 * K := by
    have h1 : Module.finrank ℝ V ≤ (Set.range (⇑Φ) ∪ Set.range (⇑Ψ)).ncard :=
      finrank_span_le_ncard _ ((Set.finite_range _).union (Set.finite_range _))
    have h2 : (Set.range (⇑Φ) ∪ Set.range (⇑Ψ)).ncard ≤
        (Set.range (⇑Φ)).ncard + (Set.range (⇑Ψ)).ncard := Set.ncard_union_le _ _
    have h3 : (Set.range (⇑Φ)).ncard ≤ K := by
      rw [← Set.image_univ]
      simpa only [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] using
        Set.ncard_image_le (f := (⇑Φ)) Set.finite_univ
    have h4 : (Set.range (⇑Ψ)).ncard ≤ K := by
      rw [← Set.image_univ]
      simpa only [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] using
        Set.ncard_image_le (f := (⇑Ψ)) Set.finite_univ
    omega
  let b := stdOrthonormalBasis ℝ V
  let T : V →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * K)) :=
    (euclideanCastLE hrank).comp b.repr.toLinearIsometry
  let ΦV : PiLp 2 (fun _ : Fin K ↦ V) := WithLp.toLp 2 fun k ↦
    ⟨Φ k, Submodule.subset_span (Or.inl ⟨k, rfl⟩)⟩
  let ΨV : PiLp 2 (fun _ : Fin K ↦ V) := WithLp.toLp 2 fun k ↦
    ⟨Ψ k, Submodule.subset_span (Or.inr ⟨k, rfl⟩)⟩
  let inc : V →ₗᵢ[ℝ] E := V.subtypeₗᵢ
  have hΦeq : Φ = mapQuasimatrix inc ΦV := by ext k; simp [inc, ΦV]
  have hΨeq : Ψ = mapQuasimatrix inc ΨV := by ext k; simp [inc, ΨV]
  refine ⟨mapQuasimatrix T ΦV, mapQuasimatrix T ΨV, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [outerProd_mapQuasimatrix]
    conv_rhs => rw [hΦeq]
    rw [outerProd_mapQuasimatrix]
  · rw [outerProd_mapQuasimatrix]
    conv_rhs => rw [hΦeq, hΨeq]
    rw [outerProd_mapQuasimatrix]
  · rw [outerProd_mapQuasimatrix]
    conv_rhs => rw [hΨeq]
    rw [outerProd_mapQuasimatrix]
  · rw [norm_mapQuasimatrix]
    conv_rhs => rw [hΨeq]
    rw [norm_mapQuasimatrix]
  · have hsub1 : mapQuasimatrix T (hilbertStiefelExp ΦV ΨV - ΦV) =
        hilbertStiefelExp (mapQuasimatrix T ΦV) (mapQuasimatrix T ΨV) - mapQuasimatrix T ΦV := by
      rw [mapQuasimatrix_sub, ← hilbertStiefelExp_mapQuasimatrix]
    have hsub2 : mapQuasimatrix inc (hilbertStiefelExp ΦV ΨV - ΦV) =
        hilbertStiefelExp Φ Ψ - Φ := by
      rw [mapQuasimatrix_sub, ← hilbertStiefelExp_mapQuasimatrix, ← hΦeq, ← hΨeq]
    rw [← hsub1, ← hsub2, norm_mapQuasimatrix, norm_mapQuasimatrix]
  · have hsub1 : mapQuasimatrix T (ΨV - tangentProjCLM ΦV (hilbertStiefelExp ΦV ΨV - ΦV)) =
        mapQuasimatrix T ΨV - tangentProjCLM (mapQuasimatrix T ΦV)
          (hilbertStiefelExp (mapQuasimatrix T ΦV) (mapQuasimatrix T ΨV) -
            mapQuasimatrix T ΦV) := by
      rw [mapQuasimatrix_sub, ← tangentProjCLM_mapQuasimatrix, mapQuasimatrix_sub,
        ← hilbertStiefelExp_mapQuasimatrix]
    have hsub2 : mapQuasimatrix inc (ΨV - tangentProjCLM ΦV (hilbertStiefelExp ΦV ΨV - ΦV)) =
        Ψ - tangentProjCLM Φ (hilbertStiefelExp Φ Ψ - Φ) := by
      rw [mapQuasimatrix_sub, ← tangentProjCLM_mapQuasimatrix, mapQuasimatrix_sub,
        ← hilbertStiefelExp_mapQuasimatrix, ← hΦeq, ← hΨeq]
    rw [← hsub1, ← hsub2, norm_mapQuasimatrix, norm_mapQuasimatrix]

/-- Sectional curvature quadratic form
$\mathrm{Rm}(X, Y, Y, X) = \mathrm{tr}\bigl((X^* X)(Y^* Y)\bigr) - \|\mathrm{sym}(X^* Y)\|_F^2$
on tangent vectors $X, Y \in T_\Phi S_K(E)$ via the Gauss equation for the second fundamental form
$\mathrm{II}_\Phi(X, Y) = -\Phi\,\mathrm{sym}(X^* Y)$. -/
noncomputable def secCurvature {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (X Y : PiLp 2 (fun _ : Fin K ↦ E)) : ℝ :=
  (outerProd X X * outerProd Y Y).trace -
    ∑ i : Fin K, ∑ j : Fin K, Matrix.symPart (outerProd X Y) i j ^ 2

/-- **Universal sharp sectional curvature upper bound $K_{\max} \le 1$**: for every inner product
space $E$, every rank $K$, and any two unit-norm tangent vectors $X, Y \in T_\Phi S_K(E)$, the
unnormalized sectional curvature satisfies $\mathrm{Rm}(X, Y, Y, X) \le \|X\|^2 \|Y\|^2 \le 1$. -/
theorem secCurvature_le_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} {X Y : PiLp 2 (fun _ : Fin K ↦ E)} (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) :
    secCurvature X Y ≤ 1 := by
  have htr : (outerProd X X * outerProd Y Y).trace =
      ∑ i : Fin K, ∑ j : Fin K, ⟪X i, X j⟫_ℝ * ⟪Y j, Y i⟫_ℝ := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, outerProd_apply]
  have hcs1 : ∑ i : Fin K, ∑ j : Fin K, ⟪X i, X j⟫_ℝ * ⟪Y j, Y i⟫_ℝ ≤
      ∑ i : Fin K, ∑ j : Fin K, ‖X i‖ * ‖X j‖ * (‖Y j‖ * ‖Y i‖) := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    exact (le_abs_self _).trans <| by
      rw [abs_mul]
      exact mul_le_mul (abs_real_inner_le_norm (X i) (X j)) (abs_real_inner_le_norm (Y j) (Y i))
        (abs_nonneg _) (by positivity)
  have hfact : ∑ i : Fin K, ∑ j : Fin K, ‖X i‖ * ‖X j‖ * (‖Y j‖ * ‖Y i‖) =
      (∑ i : Fin K, ‖X i‖ * ‖Y i‖) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hcs2 : (∑ i : Fin K, ‖X i‖ * ‖Y i‖) ^ 2 ≤
      (∑ i : Fin K, ‖X i‖ ^ 2) * (∑ i : Fin K, ‖Y i‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖X i‖) (fun i ↦ ‖Y i‖)
  have hnorms : (∑ i : Fin K, ‖X i‖ ^ 2) * (∑ i : Fin K, ‖Y i‖ ^ 2) = ‖X‖ ^ 2 * ‖Y‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2]
  have hprod1 : ‖X‖ ^ 2 * ‖Y‖ ^ 2 ≤ 1 := by
    have hx2 : ‖X‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg X]
    have hy2 : ‖Y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg Y]
    nlinarith [sq_nonneg ‖X‖, sq_nonneg ‖Y‖]
  have hpen : 0 ≤ ∑ i : Fin K, ∑ j : Fin K, Matrix.symPart (outerProd X Y) i j ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  rw [secCurvature, htr]
  linarith

end SubspaceReductionAndCurvature

end HilbertStiefel
