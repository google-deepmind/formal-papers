module

public import PaperLib.Analysis.OperatorSystem.MatrixIsometry
public import Mathlib.Analysis.InnerProductSpace.Orthogonal

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.Matrix.Order
import TauCeti.LinearAlgebra.Dimension.DirectSum

/-!
# Fixed-Point Eigenspaces and Cayley Perturbation for Matrix Order Isomorphisms

Fixed-point eigenspace geometry, codomain dimension bounds, two-plane pigeonhole estimates, and
Cayley-transform polynomial perturbation for unital Hermitian order isomorphisms
$\varphi : \mathrm{Mat}_d(\mathbb{C}) \to \mathrm{Mat}_r(\mathbb{C})$ under standard Lean axioms.

## Main declarations

- `Matrix.eigenspaceOne`, `Matrix.eigenspaceOne_def`, `Matrix.mem_eigenspaceOne_iff`: the
  eigenvalue-$1$ subspace $\ker(I_r - M) \subseteq \mathbb{C}^r$ of an $r \times r$ complex matrix.
- `Matrix.IsHermitianOrderIso.eigenspaceOne_orthogonal`,
  `Matrix.IsHermitianOrderIso.eigenspaceOne_mono`,
  `Matrix.IsHermitianOrderIso.exists_unit_mem_eigenspaceOne_vecMulVec`: orthogonality,
  monotonicity, and unit-eigenvector existence for fixed-point eigenspaces of positive contractions
  under a unital Hermitian order isomorphism.
- `Matrix.IsHermitianOrderIso.le_rank`: any unital Hermitian order isomorphism
  $\varphi : \mathrm{Mat}_d(\mathbb{C}) \to \mathrm{Mat}_r(\mathbb{C})$ satisfies $d \le r$.
- `Matrix.IsHermitianOrderIso.exists_unitary_all_rankOne_and_rankTwo`: for $d \ge 2$ and
  $r \le 2d - 2$, there exists a unitary matrix $W \in \mathrm{U}(d)$ whose columns satisfy
  $\dim_{\mathbb{C}} \ker(I_r - \varphi(w_i w_i^*)) = 1$ for all $i$ and
  $\dim_{\mathbb{C}} \ker(I_r - \varphi(w_j w_j^* + w_k w_k^*)) = 2$ for all $j < k$.

## References

* Martin Berger, Tom Drescher, Tim Netzer, *Classifying linear matrix inequalities via abstract
  operator systems*, arXiv:2301.11054 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ComplexOrder

namespace Matrix

/-! ### Fixed-point eigenspaces of Hermitian contractions and characteristic polynomials -/

section EigenspaceOne

/-- The eigenvalue-$1$ subspace $\ker(I_r - M)$ of a matrix $M \in \mathrm{Mat}_r(\mathbb{C})$
acting on $\mathbb{C}^r$. -/
def eigenspaceOne {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) :
    Submodule ℂ (EuclideanSpace ℂ (Fin r)) :=
  LinearMap.ker (1 - toEuclideanLin M)

/-- Explicit kernel definition of `Matrix.eigenspaceOne`. -/
theorem eigenspaceOne_def {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) :
    eigenspaceOne M = LinearMap.ker (1 - toEuclideanLin M) := by rfl

/-- A vector $x \in \mathbb{C}^r$ belongs to `Matrix.eigenspaceOne M` if and only if $M x = x$. -/
@[simp, grind =]
theorem mem_eigenspaceOne_iff {r : ℕ} {M : Matrix (Fin r) (Fin r) ℂ}
    {x : EuclideanSpace ℂ (Fin r)} : x ∈ eigenspaceOne M ↔ M *ᵥ x.ofLp = x.ofLp := by
  simp only [eigenspaceOne, LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero]
  exact ⟨fun h ↦ congrArg WithLp.ofLp h.symm, fun h ↦ by ext i; exact congrFun h.symm i⟩

private lemma mulVec_eq_zero_of_psd_dotProduct_eq_zero {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosSemidef) {u : Fin n → ℂ}
    (hu : star u ⬝ᵥ (M *ᵥ u) = 0) : M *ᵥ u = 0 := by
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (show 0 ≤ CStarMatrix.ofMatrix M by rwa [CStarMatrix.nonneg_iff_posSemidef])
  let S : Matrix (Fin n) (Fin n) ℂ := CStarMatrix.ofMatrix.symm R
  have hMS : M = Sᴴ * S := by simpa [S] using congrArg CStarMatrix.ofMatrix.symm hR
  have h0 : star (S *ᵥ u) ⬝ᵥ (S *ᵥ u) = 0 := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← hMS]; exact hu
  rw [hMS, ← mulVec_mulVec, dotProduct_star_self_eq_zero.mp h0, mulVec_zero]

private lemma vecMulVec_self_mulVec' {n : ℕ} (u x : Fin n → ℂ) :
    vecMulVec u (star u) *ᵥ x = (star u ⬝ᵥ x) • u := by
  ext i
  change ∑ j : Fin n, u i * star (u j) * x j = (∑ j : Fin n, star (u j) * x j) * u i
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma isHermitian_vecMulVec_self' {n : ℕ} (u : Fin n → ℂ) :
    (vecMulVec u (star u)).IsHermitian := by
  ext i j; simp [vecMulVec_apply, mul_comm]

private lemma posSemidef_vecMulVec_self' {n : ℕ} (u : Fin n → ℂ) :
    (vecMulVec u (star u)).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_vecMulVec_self' u, fun x ↦ ?_⟩
  rw [vecMulVec_self_mulVec', dotProduct_smul, smul_eq_mul,
    show star x ⬝ᵥ u = star (star u ⬝ᵥ x) by simp [dotProduct, star_sum, mul_comm]]
  exact mul_star_self_nonneg (star u ⬝ᵥ x)

private lemma posSemidef_one_sub_vecMulVec' {n : ℕ} {u : Fin n → ℂ}
    (hu : star u ⬝ᵥ u = 1) : (1 - vecMulVec u (star u)).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_one.sub (isHermitian_vecMulVec_self' u), fun x ↦ ?_⟩
  let w : Fin n → ℂ := x - (star u ⬝ᵥ x) • u
  have huw : star u ⬝ᵥ w = 0 := by simp [w, dotProduct_sub, dotProduct_smul, hu]
  have hxw : star x ⬝ᵥ w = star w ⬝ᵥ w := by
    conv_lhs => rw [show x = (star u ⬝ᵥ x) • u + w by simp [w]]
    simp [star_add, star_smul, add_dotProduct, smul_dotProduct, huw]
  rw [sub_mulVec, one_mulVec, vecMulVec_self_mulVec', hxw]
  exact dotProduct_star_self_nonneg w

private lemma posSemidef_one_sub_two_vecMulVec' {n : ℕ} {u w : Fin n → ℂ}
    (hu : star u ⬝ᵥ u = 1) (hw : star w ⬝ᵥ w = 1) (huw : star u ⬝ᵥ w = 0) :
    (1 - vecMulVec u (star u) - vecMulVec w (star w)).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨(isHermitian_one.sub (isHermitian_vecMulVec_self' u)).sub
    (isHermitian_vecMulVec_self' w), fun x ↦ ?_⟩
  have hwu : star w ⬝ᵥ u = 0 := by simpa [dotProduct, star_sum, mul_comm] using congrArg star huw
  let z : Fin n → ℂ := x - (star u ⬝ᵥ x) • u - (star w ⬝ᵥ x) • w
  have huz : star u ⬝ᵥ z = 0 := by simp [z, dotProduct_sub, dotProduct_smul, hu, huw]
  have hwz : star w ⬝ᵥ z = 0 := by simp [z, dotProduct_sub, dotProduct_smul, hw, hwu]
  have hxz : star x ⬝ᵥ z = star z ⬝ᵥ z := by
    conv_lhs => rw [show x = (star u ⬝ᵥ x) • u + (star w ⬝ᵥ x) • w + z by simp [z]]
    simp [star_add, star_smul, add_dotProduct, smul_dotProduct, huz, hwz]
  rw [sub_mulVec, sub_mulVec, one_mulVec, vecMulVec_self_mulVec', vecMulVec_self_mulVec', hxz]
  exact dotProduct_star_self_nonneg z

/-- Under a unital Hermitian order isomorphism $\varphi$, whenever $P_2 \ge 0$ and
$I_d - P_1 - P_2 \ge 0$, the eigenvalue-$1$ subspaces of $\varphi(P_1)$ and $\varphi(P_2)$ are
mutually orthogonal. -/
theorem IsHermitianOrderIso.eigenspaceOne_orthogonal {d r : ℕ}
    {φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ}
    (hφ : IsHermitianOrderIso φ) {P₁ P₂ : Matrix (Fin d) (Fin d) ℂ}
    (hP₂ : P₂.PosSemidef) (hsum : (1 - P₁ - P₂).PosSemidef) :
    eigenspaceOne (φ P₁) ⟂ eigenspaceOne (φ P₂) := by
  rw [Submodule.isOrtho_iff_inner_eq]; intro x hx y hy
  rw [mem_eigenspaceOne_iff] at hx hy
  have hφP₂ : (φ P₂).PosSemidef := (hφ.posSemidef_iff_of_all P₂).mp hP₂
  have hφsum : (1 - φ P₁ - φ P₂).PosSemidef := by
    rw [← hφ.map_one, ← map_sub, ← map_sub]; exact (hφ.posSemidef_iff_of_all _).mp hsum
  have hq := hφsum.dotProduct_mulVec_nonneg x.ofLp
  rw [sub_mulVec, sub_mulVec, one_mulVec, hx, dotProduct_sub, dotProduct_sub, sub_self,
    zero_sub, Left.nonneg_neg_iff] at hq
  have hφP₂x : φ P₂ *ᵥ x.ofLp = 0 := mulVec_eq_zero_of_psd_dotProduct_eq_zero hφP₂
    (le_antisymm hq (hφP₂.dotProduct_mulVec_nonneg x.ofLp))
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm y.ofLp, ← hy,
    dotProduct_mulVec (star x.ofLp) (φ P₂) y.ofLp, ← hφP₂.1.eq, ← star_mulVec, hφP₂x,
    star_zero, zero_dotProduct]

/-- Under a unital Hermitian order isomorphism $\varphi$, whenever $P_2 - P_1 \ge 0$ and
$I_d - P_2 \ge 0$, the eigenvalue-$1$ subspace of $\varphi(P_1)$ is contained in that of
$\varphi(P_2)$. -/
theorem IsHermitianOrderIso.eigenspaceOne_mono {d r : ℕ}
    {φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ}
    (hφ : IsHermitianOrderIso φ) {P₁ P₂ : Matrix (Fin d) (Fin d) ℂ}
    (hP₂₁ : (P₂ - P₁).PosSemidef) (hP₂ : (1 - P₂).PosSemidef) :
    eigenspaceOne (φ P₁) ≤ eigenspaceOne (φ P₂) := by
  intro x hx; rw [mem_eigenspaceOne_iff] at hx ⊢
  have hφ21 : (φ P₂ - φ P₁).PosSemidef := (hφ.posSemidef_sub_iff P₁ P₂).mp hP₂₁
  have hle : ((1 - φ P₁) - (φ P₂ - φ P₁)).PosSemidef := by
    rw [sub_sub_sub_cancel_right, ← hφ.map_one, ← map_sub]
    exact (hφ.posSemidef_iff_of_all _).mp hP₂
  have hq := hle.dotProduct_mulVec_nonneg x.ofLp
  rw [sub_mulVec, sub_mulVec, one_mulVec, hx, sub_self, dotProduct_sub, dotProduct_zero,
    zero_sub, Left.nonneg_neg_iff] at hq
  have hdiff : (φ P₂ - φ P₁) *ᵥ x.ofLp = 0 := mulVec_eq_zero_of_psd_dotProduct_eq_zero hφ21
    (le_antisymm hq (hφ21.dotProduct_mulVec_nonneg x.ofLp))
  rw [sub_mulVec, sub_eq_zero] at hdiff; exact hdiff.trans hx

/-- Under a unital Hermitian order isomorphism $\varphi$, the image $\varphi(u u^*)$ of any
rank-one orthogonal projection ($u^* u = 1$) admits a unit eigenvector with eigenvalue $1$. -/
theorem IsHermitianOrderIso.exists_unit_mem_eigenspaceOne_vecMulVec {d r : ℕ}
    {φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ}
    (hφ : IsHermitianOrderIso φ) {u : Fin d → ℂ} (hu : star u ⬝ᵥ u = 1) :
    ∃ v : EuclideanSpace ℂ (Fin r), ‖v‖ = 1 ∧ v ∈ eigenspaceOne (φ (vecMulVec u (star u))) := by
  let P := vecMulVec u (star u)
  have hφP : (φ P).IsHermitian := hφ.isHermitian_map (isHermitian_vecMulVec_self' u)
  have hr_pos : 0 < r := by
    by_contra hr0; obtain rfl : r = 0 := Nat.eq_zero_of_not_pos hr0
    have hP0 : P = 0 := hφ.injective (Matrix.ext fun i ↦ Fin.elim0 i)
    have h1 : star u ⬝ᵥ (P *ᵥ u) = 1 := by
      rw [vecMulVec_self_mulVec', dotProduct_smul, hu, smul_eq_mul, mul_one]
    rw [hP0, zero_mulVec, dotProduct_zero] at h1; exact zero_ne_one h1
  have : Nonempty (Fin r) := ⟨⟨0, hr_pos⟩⟩
  by_cases hex : ∃ j : Fin r, hφP.eigenvalues j = 1
  · obtain ⟨j, hj⟩ := hex
    exact ⟨hφP.eigenvectorBasis j, hφP.eigenvectorBasis.orthonormal.1 j,
      mem_eigenspaceOne_iff.mpr (by rw [hφP.mulVec_eigenvectorBasis, hj, one_smul])⟩
  · exfalso; push Not at hex
    have hle1 : ∀ j : Fin r, hφP.eigenvalues j ≤ 1 := fun j ↦ by
      have h1P : (1 - φ P).PosSemidef := by
        rw [← hφ.map_one, ← map_sub]
        exact (hφ.posSemidef_iff_of_all _).mp (posSemidef_one_sub_vecMulVec' hu)
      let vj := (hφP.eigenvectorBasis j).ofLp
      have hvj : star vj ⬝ᵥ vj = 1 := by
        have hi : @inner ℂ _ _ (hφP.eigenvectorBasis j) (hφP.eigenvectorBasis j) = 1 := by
          rw [inner_self_eq_norm_sq_to_K, hφP.eigenvectorBasis.orthonormal.1 j]; simp
        rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm vj] at hi
      have hq := h1P.dotProduct_mulVec_nonneg vj
      rw [sub_mulVec, one_mulVec, hφP.mulVec_eigenvectorBasis, dotProduct_sub, dotProduct_smul,
        hvj, Complex.real_smul, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.nonneg_iff, Complex.ofReal_re] at hq
      linarith [hq.1]
    let μ : ℝ := Finset.univ.sup' Finset.univ_nonempty hφP.eigenvalues
    have hμ_lt : μ < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun j _ ↦
      lt_of_le_of_ne (hle1 j) (hex j)
    have hμ_psd : ((μ : ℂ) • 1 - φ P).PosSemidef := by
      let U := (hφP.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ)
      let D : Matrix (Fin r) (Fin r) ℂ :=
        Matrix.diagonal (fun j ↦ ((μ - hφP.eigenvalues j : ℝ) : ℂ))
      have hD_psd : D.PosSemidef := by
        rw [posSemidef_iff_dotProduct_mulVec]
        refine ⟨by ext a b; by_cases hab : a = b <;> simp [D, hab, eq_comm], fun x ↦ ?_⟩
        simp only [D, dotProduct, mulVec_diagonal, Pi.star_apply]
        refine Finset.sum_nonneg fun j _ ↦ ?_
        rw [mul_left_comm]
        have hnn : (0 : ℂ) ≤ ((μ - hφP.eigenvalues j : ℝ) : ℂ) := by
          exact_mod_cast sub_nonneg.mpr (Finset.le_sup' hφP.eigenvalues (Finset.mem_univ j))
        exact mul_nonneg hnn (star_mul_self_nonneg (x j))
      have hφP_eq : φ P = U * Matrix.diagonal (fun j ↦ (hφP.eigenvalues j : ℂ)) * Uᴴ := by
        simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def,
          Matrix.star_eq_conjTranspose] using hφP.spectral_theorem
      have hUU : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hφP.eigenvectorUnitary.property
      have hUμ : (μ : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) = U * ((μ : ℂ) • 1) * Uᴴ := by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
      rw [hφP_eq, hUμ, ← Matrix.sub_mul, ← Matrix.mul_sub,
        show (μ : ℂ) • 1 - Matrix.diagonal (fun j ↦ (hφP.eigenvalues j : ℂ)) = D by
          ext a b; by_cases hab : a = b <;> simp [D, hab]]
      exact hD_psd.mul_mul_conjTranspose_same U
    have hpre : ((μ : ℂ) • 1 - P).PosSemidef := by
      rw [hφ.posSemidef_sub_iff P ((μ : ℂ) • 1), map_smul, hφ.map_one]; exact hμ_psd
    have hq := hpre.dotProduct_mulVec_nonneg u
    rw [sub_mulVec, smul_mulVec, one_mulVec, vecMulVec_self_mulVec', dotProduct_sub,
      dotProduct_smul, dotProduct_smul, hu, smul_eq_mul, mul_one, smul_eq_mul, mul_one,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.nonneg_iff, Complex.ofReal_re] at hq
    linarith [hq.1]

private lemma one_le_finrank_eigenspaceOne_vecMulVec {d r : ℕ}
    {φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ}
    (hφ : IsHermitianOrderIso φ) {u : Fin d → ℂ} (hu : star u ⬝ᵥ u = 1) :
    1 ≤ Module.finrank ℂ (eigenspaceOne (φ (vecMulVec u (star u)))) := by
  obtain ⟨v, hv_norm, hv_mem⟩ := hφ.exists_unit_mem_eigenspaceOne_vecMulVec hu
  rw [Submodule.one_le_finrank_iff]; intro hbot; rw [hbot] at hv_mem
  have hv0 : v = 0 := by simpa using hv_mem
  simp [hv0] at hv_norm

private lemma two_le_finrank_eigenspaceOne_two_vecMulVec {d r : ℕ}
    {φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ}
    (hφ : IsHermitianOrderIso φ) {u w : Fin d → ℂ}
    (hu : star u ⬝ᵥ u = 1) (hw : star w ⬝ᵥ w = 1) (huw : star u ⬝ᵥ w = 0) :
    2 ≤ Module.finrank ℂ
      (eigenspaceOne (φ (vecMulVec u (star u) + vecMulVec w (star w)))) := by
  have h1sub : (1 - (vecMulVec u (star u) + vecMulVec w (star w))).PosSemidef := by
    simpa [sub_add_eq_sub_sub] using posSemidef_one_sub_two_vecMulVec' hu hw huw
  have hsup_le :
      eigenspaceOne (φ (vecMulVec u (star u))) ⊔ eigenspaceOne (φ (vecMulVec w (star w))) ≤
        eigenspaceOne (φ (vecMulVec u (star u) + vecMulVec w (star w))) :=
    sup_le (hφ.eigenspaceOne_mono (by simpa using posSemidef_vecMulVec_self' w) h1sub)
      (hφ.eigenspaceOne_mono (by simpa [add_sub_cancel_right] using posSemidef_vecMulVec_self' u)
        h1sub)
  have hortho := hφ.eigenspaceOne_orthogonal (posSemidef_vecMulVec_self' w)
    (posSemidef_one_sub_two_vecMulVec' hu hw huw)
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq
    (eigenspaceOne (φ (vecMulVec u (star u)))) (eigenspaceOne (φ (vecMulVec w (star w))))
  rw [hortho.disjoint.eq_bot, finrank_bot, add_zero] at hmod
  have h1 := one_le_finrank_eigenspaceOne_vecMulVec hφ hu
  have h2 := one_le_finrank_eigenspaceOne_vecMulVec hφ hw
  have hle := Submodule.finrank_mono hsup_le
  omega

private lemma finrank_eigenspaceOne_eq_card_zero_eigenvalues {r : ℕ}
    {M : Matrix (Fin r) (Fin r) ℂ} (hM : M.IsHermitian) :
    Module.finrank ℂ (eigenspaceOne M) =
      (Finset.univ.filter fun i : Fin r ↦ (isHermitian_one.sub hM).eigenvalues i = 0).card := by
  let A := 1 - M
  have hA : A.IsHermitian := isHermitian_one.sub hM
  let U := (hA.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ)
  let D : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ))
  have hA_eq : A = U * D * Uᴴ := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, Function.comp_def,
      Matrix.star_eq_conjTranspose] using hA.spectral_theorem
  have hUU : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.property
  have hUU' : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.property
  let S := Finset.univ.filter fun i : Fin r ↦ hA.eigenvalues i = 0
  let f : (S → ℂ) →ₗ[ℂ] eigenspaceOne M :=
    { toFun := fun c ↦ ⟨WithLp.toLp 2 (U *ᵥ fun j ↦ if hj : j ∈ S then c ⟨j, hj⟩ else 0), by
        rw [mem_eigenspaceOne_iff]
        have hDv : D *ᵥ (fun j ↦ if hj : j ∈ S then c ⟨j, hj⟩ else 0) = 0 := by
          ext j; by_cases hj : j ∈ S
          · simp [D, mulVec_diagonal, hj, (Finset.mem_filter.mp hj).2]
          · simp [D, mulVec_diagonal, hj]
        have hAv : A *ᵥ (U *ᵥ fun j ↦ if hj : j ∈ S then c ⟨j, hj⟩ else 0) = 0 := by
          rw [hA_eq, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec _ Uᴴ U, hUU',
            one_mulVec, hDv, mulVec_zero]
        simp only [A, sub_mulVec, one_mulVec, sub_eq_zero] at hAv; exact hAv.symm⟩
      map_add' := fun c₁ c₂ ↦ by
        ext a; change (U *ᵥ _) a = (U *ᵥ _ + U *ᵥ _) a
        rw [← mulVec_add]; congr 1; ext j; by_cases hj : j ∈ S <;> simp [hj]
      map_smul' := fun α c ↦ by
        ext a; change (U *ᵥ _) a = (α • U *ᵥ _) a
        rw [← mulVec_smul]; congr 1; ext j; by_cases hj : j ∈ S <;> simp [hj] }
  let e : (S → ℂ) ≃ₗ[ℂ] eigenspaceOne M := LinearEquiv.ofBijective f ⟨fun c₁ c₂ hc ↦ by
      ext i
      have hU := congrArg (fun x : eigenspaceOne M ↦ Uᴴ *ᵥ x.val.ofLp) hc
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk, mulVec_mulVec, hUU', one_mulVec] at hU
      simpa [i.property] using congrFun hU i.val,
    fun x ↦ by
      refine ⟨fun i ↦ (Uᴴ *ᵥ x.val.ofLp) i.val, ?_⟩
      have hx1 := mem_eigenspaceOne_iff.mp x.property
      have hxA : A *ᵥ x.val.ofLp = 0 := by simp [A, sub_mulVec, one_mulVec, hx1]
      have hDx : D *ᵥ (Uᴴ *ᵥ x.val.ofLp) = 0 := by
        have h1 : U *ᵥ (D *ᵥ (Uᴴ *ᵥ x.val.ofLp)) = 0 := by
          simpa [hA_eq, Matrix.mul_assoc, mulVec_mulVec] using hxA
        have h2 := congrArg (Uᴴ *ᵥ ·) h1
        rwa [mulVec_mulVec, hUU', one_mulVec, mulVec_zero] at h2
      have hsupp : (fun j ↦ if hj : j ∈ S then (Uᴴ *ᵥ x.val.ofLp) j else 0) = Uᴴ *ᵥ x.val.ofLp := by
        ext j; by_cases hj : j ∈ S
        · simp [hj]
        · have hj0 := congrFun hDx j
          simp only [D, mulVec_diagonal, Pi.zero_apply] at hj0
          have hne : (hA.eigenvalues j : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (by simpa [S] using hj)
          simp [hj, (mul_eq_zero.mp hj0).resolve_left hne]
      ext a; change (U *ᵥ _) a = x.val.ofLp a
      rw [hsupp, mulVec_mulVec, hUU, one_mulVec]⟩
  rw [← e.finrank_eq, Module.finrank_pi, Fintype.card_coe]

private lemma charpoly_one_sub_eq_prod {r : ℕ} {M : Matrix (Fin r) (Fin r) ℂ} (hM : M.IsHermitian) :
    (1 - M).charpoly =
      ∏ i : Fin r, (Polynomial.X - Polynomial.C ((isHermitian_one.sub hM).eigenvalues i : ℂ)) := by
  let A := 1 - M
  have hA : A.IsHermitian := isHermitian_one.sub hM
  let U := (hA.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ)
  let D : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ))
  have hA_eq : A = U * D * Uᴴ := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, Function.comp_def,
      Matrix.star_eq_conjTranspose] using hA.spectral_theorem
  have hUU' : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.property
  calc
    A.charpoly = ((U * D) * Uᴴ).charpoly := by rw [hA_eq]
    _ = (Uᴴ * (U * D)).charpoly := Matrix.charpoly_mul_comm _ _
    _ = D.charpoly := by rw [← Matrix.mul_assoc, hUU', Matrix.one_mul]
    _ = ∏ i : Fin r, (Polynomial.X - Polynomial.C (hA.eigenvalues i : ℂ)) :=
      Matrix.charpoly_diagonal _

private lemma prod_X_sub_coeff_spec {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    let P : Polynomial ℂ := ∏ i ∈ s, (Polynomial.X - Polynomial.C (f i : ℂ))
    let k : ℕ := (s.filter fun i ↦ f i = 0).card
    (∀ j < k, P.coeff j = 0) ∧ P.coeff k ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨ih_lt, ih_eq⟩ := ih; dsimp only
    rw [Finset.prod_insert ha, Finset.filter_insert]
    by_cases ha0 : f a = 0
    · have hnm : a ∉ s.filter (fun i ↦ f i = 0) := fun h ↦ ha (Finset.mem_filter.mp h).1
      simp only [ha0, ↓reduceIte, Finset.card_insert_of_notMem hnm, Complex.ofReal_zero,
        map_zero, sub_zero]
      refine ⟨fun j hj ↦ ?_, by rw [Polynomial.coeff_X_mul]; exact ih_eq⟩
      cases j with
      | zero => simp
      | succ j => rw [Polynomial.coeff_X_mul]; exact ih_lt j (by omega)
    · simp only [ha0, ↓reduceIte, sub_mul]
      have hca : (f a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0
      refine ⟨fun j hj ↦ ?_, ?_⟩
      · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, ih_lt j hj, mul_zero, sub_zero]
        cases j with
        | zero => simp
        | succ j => rw [Polynomial.coeff_X_mul]; exact ih_lt j (by omega)
      · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        cases hk : (s.filter fun i ↦ f i = 0).card with
        | zero =>
          rw [hk] at ih_eq
          simpa [Polynomial.coeff_X_mul_zero] using mul_ne_zero hca ih_eq
        | succ m =>
          rw [hk] at ih_eq
          rw [Polynomial.coeff_X_mul, ih_lt m (by omega), zero_sub, neg_ne_zero]
          exact mul_ne_zero hca ih_eq

private lemma finrank_eigenspaceOne_eq_iff_charpoly_coeff_ne_zero {r : ℕ}
    {M : Matrix (Fin r) (Fin r) ℂ} (hM : M.IsHermitian)
    {m : ℕ} (hm : m ≤ Module.finrank ℂ (eigenspaceOne M)) :
    Module.finrank ℂ (eigenspaceOne M) = m ↔ (1 - M).charpoly.coeff m ≠ 0 := by
  obtain ⟨hlt, heq⟩ := prod_X_sub_coeff_spec Finset.univ (isHermitian_one.sub hM).eigenvalues
  rw [← finrank_eigenspaceOne_eq_card_zero_eigenvalues hM, ← charpoly_one_sub_eq_prod hM] at hlt heq
  exact ⟨fun h ↦ h ▸ heq, fun hne ↦ by
    by_contra hnm; exact hne (hlt m (lt_of_le_of_ne hm (Ne.symm hnm)))⟩

end EigenspaceOne

/-! ### Lower bound on codomain rank and two-plane pigeonhole -/

section RankAndPigeonhole

variable {d r : ℕ} {φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ}

private lemma unitary_col_dotProduct {n : ℕ} (W : Matrix.unitaryGroup (Fin n) ℂ) (j k : Fin n) :
    star (W.val.col j) ⬝ᵥ W.val.col k = if j = k then 1 else 0 := by
  have hW := congrArg (fun M ↦ M j k) (mem_unitaryGroup_iff'.mp W.property)
  change ∑ m : Fin n, star (W.val m j) * W.val m k = (1 : Matrix (Fin n) (Fin n) ℂ) j k at hW
  simpa [dotProduct, Matrix.col_apply, Matrix.one_apply] using hW

private lemma iSupIndep_of_pairwise_isOrtho {n r : ℕ}
    (E : Fin n → Submodule ℂ (EuclideanSpace ℂ (Fin r)))
    (horth : Pairwise fun j k ↦ E j ⟂ E k) : iSupIndep E := by
  rw [iSupIndep_def]; intro i; rw [Submodule.disjoint_def]; intro x hxi hxsup
  have hle : (⨆ j, ⨆ (_ : j ≠ i), E j) ≤ (Submodule.span ℂ ({x} : Set _))ᗮ :=
    iSup_le fun j ↦ iSup_le fun hji y hy ↦
      Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
        ((Submodule.isOrtho_iff_inner_eq.mp (horth hji)) y hy x hxi)
  exact inner_self_eq_zero.mp (Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hle hxsup))

/-- Any unital Hermitian order isomorphism $\varphi : \mathrm{Mat}_d(\mathbb{C}) \to
\mathrm{Mat}_r(\mathbb{C})$ requires $d \le r$. -/
theorem IsHermitianOrderIso.le_rank (hφ : IsHermitianOrderIso φ) : d ≤ r := by
  have hsingle : ∀ i : Fin d,
      Matrix.single i i (1 : ℂ) = vecMulVec (Pi.single i 1) (star (Pi.single i 1)) :=
    fun i ↦ by rw [Matrix.single_eq_single_vecMulVec_single]; simp
  choose v hv_norm hv_mem using fun k : Fin d ↦
    (hsingle k ▸ hφ.exists_unit_mem_eigenspaceOne_vecMulVec (by simp) :
      ∃ v, ‖v‖ = 1 ∧ v ∈ eigenspaceOne (φ (Matrix.single k k 1)))
  have hortho : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]; intro j k
    by_cases hjk : j = k
    · subst hjk; simp [inner_self_eq_norm_sq_to_K, hv_norm j]
    · simp only [hjk, ↓reduceIte]
      have hperp := hφ.eigenspaceOne_orthogonal (P₁ := Matrix.single j j 1)
        (P₂ := Matrix.single k k 1)
        (by rw [hsingle k]; exact posSemidef_vecMulVec_self' _)
        (by rw [hsingle j, hsingle k]
            exact posSemidef_one_sub_two_vecMulVec' (by simp) (by simp) (by simp [hjk]))
      exact (Submodule.isOrtho_iff_inner_eq.mp hperp) (v j) (hv_mem j) (v k) (hv_mem k)
  simpa [finrank_euclideanSpace] using hortho.linearIndependent.fintype_card_le_finrank

private lemma exists_unit_finrank_eigenspaceOne_eq_one_of_le_two_mul_sub_two
    (hφ : IsHermitianOrderIso φ) (hd : 2 ≤ d) (hr : r ≤ 2 * d - 2)
    (W : Matrix.unitaryGroup (Fin d) ℂ) :
    ∃ k : Fin d,
      Module.finrank ℂ (eigenspaceOne (φ (vecMulVec (W.val.col k) (star (W.val.col k))))) = 1 := by
  have hcol_unit : ∀ k : Fin d, star (W.val.col k) ⬝ᵥ W.val.col k = 1 := fun k ↦ by
    simpa using unitary_col_dotProduct W k k
  have hcol_ortho : ∀ j k : Fin d, j ≠ k → star (W.val.col j) ⬝ᵥ W.val.col k = 0 := fun j k hjk ↦ by
    simpa [hjk] using unitary_col_dotProduct W j k
  by_contra hall; push Not at hall
  let E : Fin d → Submodule ℂ (EuclideanSpace ℂ (Fin r)) :=
    fun k ↦ eigenspaceOne (φ (vecMulVec (W.val.col k) (star (W.val.col k))))
  have hE_ge2 : ∀ k : Fin d, 2 ≤ Module.finrank ℂ (E k) := fun k ↦
    Nat.lt_of_le_of_ne (one_le_finrank_eigenspaceOne_vecMulVec hφ (hcol_unit k)) (Ne.symm (hall k))
  have hE_ortho : Pairwise fun j k ↦ E j ⟂ E k := fun j k hjk ↦
    hφ.eigenspaceOne_orthogonal (posSemidef_vecMulVec_self' _)
      (posSemidef_one_sub_two_vecMulVec' (hcol_unit j) (hcol_unit k) (hcol_ortho j k hjk))
  have hdim_sum := TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep
    (iSupIndep_of_pairwise_isOrtho E hE_ortho)
  have hle_r : ∑ k : Fin d, Module.finrank ℂ (E k) ≤ r := by
    rw [← hdim_sum]; simpa [finrank_euclideanSpace, Fintype.card_fin] using
      Submodule.finrank_le (⨆ k : Fin d, E k : Submodule ℂ (EuclideanSpace ℂ (Fin r)))
  have hge_2d : 2 * d ≤ ∑ k : Fin d, Module.finrank ℂ (E k) :=
    calc 2 * d = ∑ _k : Fin d, 2 := by simp [mul_comm]
      _ ≤ ∑ k : Fin d, Module.finrank ℂ (E k) := Finset.sum_le_sum fun k _ ↦ hE_ge2 k
  omega

private lemma exists_pair_finrank_eigenspaceOne_eq_two_of_all_one
    (hφ : IsHermitianOrderIso φ) (hd : 2 ≤ d) (hr : r ≤ 2 * d - 2)
    (W : Matrix.unitaryGroup (Fin d) ℂ)
    (hall1 : ∀ k : Fin d,
      Module.finrank ℂ (eigenspaceOne (φ (vecMulVec (W.val.col k) (star (W.val.col k))))) = 1) :
    ∃ j k : Fin d, j < k ∧ Module.finrank ℂ (eigenspaceOne
      (φ (vecMulVec (W.val.col j) (star (W.val.col j)) +
        vecMulVec (W.val.col k) (star (W.val.col k))))) = 2 := by
  let w : Fin d → (Fin d → ℂ) := fun k ↦ W.val.col k
  have hw_unit : ∀ k : Fin d, star (w k) ⬝ᵥ w k = 1 := fun k ↦ by
    simpa [w] using unitary_col_dotProduct W k k
  have hw_ortho : ∀ j k : Fin d, j ≠ k → star (w j) ⬝ᵥ w k = 0 := fun j k hjk ↦ by
    simpa [w, hjk] using unitary_col_dotProduct W j k
  have hw_sum : ∑ k : Fin d, vecMulVec (w k) (star (w k)) = 1 := by
    ext a b
    simpa [w, Matrix.sum_apply, vecMulVec_apply, Matrix.mul_apply, conjTranspose_apply,
      Matrix.col_apply] using congrArg (fun M ↦ M a b) (mem_unitaryGroup_iff.mp W.property)
  let k₀ : Fin d := ⟨0, by omega⟩
  by_contra hno; push Not at hno
  let E : Fin d → Submodule ℂ (EuclideanSpace ℂ (Fin r)) :=
    fun k ↦ eigenspaceOne (φ (vecMulVec (w k) (star (w k))))
  have hE_ortho : Pairwise fun j k ↦ E j ⟂ E k := fun j k hjk ↦
    hφ.eigenspaceOne_orthogonal (posSemidef_vecMulVec_self' _)
      (posSemidef_one_sub_two_vecMulVec' (hw_unit j) (hw_unit k) (hw_ortho j k hjk))
  let H₀ : Submodule ℂ (EuclideanSpace ℂ (Fin r)) := ⨆ k : Fin d, E k
  have hR_dim : Module.finrank ℂ H₀ᗮ = r - d := by
    have hH₀ : Module.finrank ℂ H₀ = d := by
      rw [TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep
        (iSupIndep_of_pairwise_isOrtho E hE_ortho)]
      simp [E, w, hall1]
    have htot := Submodule.finrank_add_finrank_orthogonal H₀
    rw [hH₀, finrank_euclideanSpace, Fintype.card_fin] at htot; omega
  have hz_ex : ∀ k : Fin d, k ≠ k₀ → ∃ z : EuclideanSpace ℂ (Fin r), z ≠ 0 ∧ z ∈ H₀ᗮ ∧
      z ∈ eigenspaceOne (φ (vecMulVec (w k₀) (star (w k₀)) + vecMulVec (w k) (star (w k)))) := by
    intro k hk
    let Fk := eigenspaceOne (φ (vecMulVec (w k₀) (star (w k₀)) + vecMulVec (w k) (star (w k))))
    have h1sub :
        (1 - (vecMulVec (w k₀) (star (w k₀)) + vecMulVec (w k) (star (w k)))).PosSemidef := by
      simpa [sub_add_eq_sub_sub] using
        posSemidef_one_sub_two_vecMulVec' (hw_unit k₀) (hw_unit k) (hw_ortho k₀ k (Ne.symm hk))
    have hEk₀_le : E k₀ ≤ Fk := hφ.eigenspaceOne_mono
      (by simpa using posSemidef_vecMulVec_self' (w k)) h1sub
    have hEk_le : E k ≤ Fk := hφ.eigenspaceOne_mono
      (by simpa [add_sub_cancel_right] using posSemidef_vecMulVec_self' (w k₀)) h1sub
    let G : Submodule ℂ (EuclideanSpace ℂ (Fin r)) := E k₀ ⊔ E k
    have hG_le : G ≤ Fk := sup_le hEk₀_le hEk_le
    have hG_dim : Module.finrank ℂ G = 2 := by
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq (E k₀) (E k)
      have h1 : Module.finrank ℂ (E k₀) = 1 := hall1 k₀
      have h2 : Module.finrank ℂ (E k) = 1 := hall1 k
      rw [(hE_ortho (Ne.symm hk)).disjoint.eq_bot, finrank_bot, add_zero, h1, h2] at hmod
      exact hmod
    have hFk_dim : 3 ≤ Module.finrank ℂ Fk := Nat.lt_of_le_of_ne
      (two_le_finrank_eigenspaceOne_two_vecMulVec hφ (hw_unit k₀) (hw_unit k)
        (hw_ortho k₀ k (Ne.symm hk)))
      (Ne.symm (hno k₀ k (lt_of_le_of_ne (Nat.zero_le _) (Ne.symm hk))))
    let G' : Submodule ℂ Fk := G.comap Fk.subtype
    have hG'_dim : Module.finrank ℂ G' = 2 := by
      rw [← hG_dim]; exact LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hG_le)
    have hG'o_pos : 0 < Module.finrank ℂ G'ᗮ := by
      have := Submodule.finrank_add_finrank_orthogonal G'; omega
    have : Nontrivial G'ᗮ := Module.finrank_pos_iff.mp hG'o_pos
    obtain ⟨⟨⟨z, hzFk⟩, hzG'⟩, hz_sub_ne⟩ := exists_ne (0 : G'ᗮ)
    refine ⟨z, fun h0 ↦ hz_sub_ne (Subtype.ext (Subtype.ext h0)), ?_, hzFk⟩
    rw [Submodule.mem_orthogonal]; intro u hu
    have hu' : u ∈ Submodule.span ℂ (⋃ i, (E i : Set (EuclideanSpace ℂ (Fin r)))) := by
      simpa [H₀, Submodule.iSup_eq_span] using hu
    refine Submodule.span_induction (p := fun y _ ↦ inner ℂ y z = 0)
      (fun y hy ↦ ?_) (by simp)
      (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hu'
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hy
    by_cases hmk₀ : m = k₀
    · subst hmk₀
      have h0 := (Submodule.mem_orthogonal' G' ⟨z, hzFk⟩).mp hzG' ⟨y, hEk₀_le hm⟩
        (Submodule.mem_sup_left hm)
      exact inner_eq_zero_symm.mp (by simpa using h0)
    · by_cases hmk : m = k
      · subst hmk
        have h0 := (Submodule.mem_orthogonal' G' ⟨z, hzFk⟩).mp hzG' ⟨y, hEk_le hm⟩
          (Submodule.mem_sup_right hm)
        exact inner_eq_zero_symm.mp (by simpa using h0)
      · have h1sub3 : (1 - vecMulVec (w m) (star (w m)) -
            (vecMulVec (w k₀) (star (w k₀)) + vecMulVec (w k) (star (w k)))).PosSemidef := by
          have hk_in : k ∈ Finset.univ.erase k₀ := Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩
          have hm_in : m ∈ (Finset.univ.erase k₀).erase k :=
            Finset.mem_erase.mpr ⟨hmk, Finset.mem_erase.mpr ⟨hmk₀, Finset.mem_univ m⟩⟩
          have hs1 := Finset.add_sum_erase Finset.univ (fun i ↦ vecMulVec (w i) (star (w i)))
            (Finset.mem_univ k₀)
          have hs2 := Finset.add_sum_erase (Finset.univ.erase k₀)
            (fun i ↦ vecMulVec (w i) (star (w i))) hk_in
          have hs3 := Finset.add_sum_erase ((Finset.univ.erase k₀).erase k)
            (fun i ↦ vecMulVec (w i) (star (w i))) hm_in
          have hdecomp : 1 - vecMulVec (w m) (star (w m)) -
              (vecMulVec (w k₀) (star (w k₀)) + vecMulVec (w k) (star (w k))) =
              ∑ i ∈ ((Finset.univ.erase k₀).erase k).erase m, vecMulVec (w i) (star (w i)) := by
            rw [← hw_sum, ← hs1, ← hs2, ← hs3]; abel
          rw [hdecomp]; exact posSemidef_sum _ fun i _ ↦ posSemidef_vecMulVec_self' (w i)
        exact (Submodule.isOrtho_iff_inner_eq.mp (hφ.eigenspaceOne_orthogonal
          ((posSemidef_vecMulVec_self' (w k₀)).add (posSemidef_vecMulVec_self' (w k))) h1sub3))
          y hm z hzFk
  let idx : Fin (d - 1) → Fin d := fun i ↦ ⟨i.val + 1, by omega⟩
  have hidx_ne : ∀ i : Fin (d - 1), idx i ≠ k₀ := fun i h ↦ by
    have := congrArg Fin.val h; simp [idx, k₀] at this
  have hidx_inj : Function.Injective idx := fun i j h ↦ by
    ext; have := congrArg Fin.val h; simp [idx] at this; omega
  choose z hz_ne hz_R hz_Fk using fun i : Fin (d - 1) ↦ hz_ex (idx i) (hidx_ne i)
  let T : Fin d → Matrix (Fin r) (Fin r) ℂ := fun m ↦ φ (vecMulVec (w m) (star (w m)))
  have hT_psd : ∀ m : Fin d, (T m).PosSemidef := fun m ↦
    (hφ.posSemidef_iff_of_all _).mp (posSemidef_vecMulVec_self' (w m))
  have hT_sum : ∑ m : Fin d, T m = 1 := by simp only [T, ← map_sum, hw_sum, hφ.map_one]
  have hT_z_eq : ∀ i : Fin (d - 1), (1 - T k₀) *ᵥ (z i).ofLp = T (idx i) *ᵥ (z i).ofLp := fun i ↦ by
    have hfk := mem_eigenspaceOne_iff.mp (hz_Fk i)
    rw [map_add, add_mulVec] at hfk; rw [sub_mulVec, one_mulVec]; linear_combination -hfk
  have hT_z_other : ∀ (i : Fin (d - 1)) (m : Fin d), m ≠ k₀ → m ≠ idx i →
      T m *ᵥ (z i).ofLp = 0 := by
    intro i m hmk₀ hmi
    have hsum_z : ∑ a : Fin d, star (z i).ofLp ⬝ᵥ (T a *ᵥ (z i).ofLp) =
        star (z i).ofLp ⬝ᵥ (z i).ofLp := by
      rw [← dotProduct_sum, ← sum_mulVec, hT_sum, one_mulVec]
    have htwo_z : star (z i).ofLp ⬝ᵥ (T k₀ *ᵥ (z i).ofLp) +
        star (z i).ofLp ⬝ᵥ (T (idx i) *ᵥ (z i).ofLp) = star (z i).ofLp ⬝ᵥ (z i).ofLp := by
      have hfk := mem_eigenspaceOne_iff.mp (hz_Fk i)
      rw [map_add, add_mulVec] at hfk; rw [← dotProduct_add, hfk]
    have h_e1 := Finset.add_sum_erase Finset.univ
      (fun a ↦ star (z i).ofLp ⬝ᵥ (T a *ᵥ (z i).ofLp)) (Finset.mem_univ k₀)
    have h_e2 := Finset.add_sum_erase (Finset.univ.erase k₀)
      (fun a ↦ star (z i).ofLp ⬝ᵥ (T a *ᵥ (z i).ofLp))
      (Finset.mem_erase.mpr ⟨hidx_ne i, Finset.mem_univ _⟩)
    rw [← h_e1, ← h_e2, ← add_assoc, htwo_z] at hsum_z
    have hrem0 : ∑ a ∈ (Finset.univ.erase k₀).erase (idx i),
        (star (z i).ofLp ⬝ᵥ (T a *ᵥ (z i).ofLp)).re = 0 := by
      have hre := congrArg Complex.re hsum_z; rw [Complex.add_re, Complex.re_sum] at hre; linarith
    have hm_re := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      (Complex.nonneg_iff.mp ((hT_psd a).dotProduct_mulVec_nonneg (z i).ofLp)).1).mp hrem0 m
      (Finset.mem_erase.mpr ⟨hmi, Finset.mem_erase.mpr ⟨hmk₀, Finset.mem_univ m⟩⟩)
    have hm_im := (Complex.nonneg_iff.mp ((hT_psd m).dotProduct_mulVec_nonneg (z i).ofLp)).2.symm
    exact mulVec_eq_zero_of_psd_dotProduct_eq_zero (hT_psd m) (Complex.ext hm_re hm_im)
  have hA0_psd : (1 - T k₀).PosSemidef := by
    rw [show 1 - T k₀ = φ (1 - vecMulVec (w k₀) (star (w k₀))) by rw [map_sub, hφ.map_one]]
    exact (hφ.posSemidef_iff_of_all _).mp (posSemidef_one_sub_vecMulVec' (hw_unit k₀))
  have hA0_pos : ∀ i : Fin (d - 1),
      star (z i).ofLp ⬝ᵥ ((1 - T k₀) *ᵥ (z i).ofLp) ≠ 0 := fun i h0 ↦ by
    have hmul0 := mulVec_eq_zero_of_psd_dotProduct_eq_zero hA0_psd h0
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at hmul0
    exact hz_ne i (inner_self_eq_zero.mp ((Submodule.mem_orthogonal H₀ (z i)).mp (hz_R i) (z i)
      (Submodule.mem_iSup_of_mem k₀ (mem_eigenspaceOne_iff.mpr hmul0.symm))))
  have hA0_ortho : ∀ i j : Fin (d - 1), i ≠ j →
      star (z i).ofLp ⬝ᵥ ((1 - T k₀) *ᵥ (z j).ofLp) = 0 := fun i j hij ↦ by
    rw [hT_z_eq j, dotProduct_mulVec (star (z i).ofLp) (T (idx j)) (z j).ofLp,
      ← (hT_psd (idx j)).1.eq, ← star_mulVec,
      hT_z_other i (idx j) (hidx_ne j) (fun h ↦ hij (hidx_inj h.symm)), star_zero, zero_dotProduct]
  have hli : LinearIndependent ℂ (fun i : Fin (d - 1) ↦ (⟨z i, hz_R i⟩ : H₀ᗮ)) := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hofLp : ∑ j : Fin (d - 1), c j • (z j).ofLp = 0 := by
      ext a; simpa using congrArg (fun v : EuclideanSpace ℂ (Fin r) ↦ v.ofLp a)
        (show ∑ j : Fin (d - 1), c j • z j = 0 by simpa using congrArg Subtype.val hc)
    have hdot := congrArg (fun u : Fin r → ℂ ↦ star (z i).ofLp ⬝ᵥ ((1 - T k₀) *ᵥ u)) hofLp
    rw [mulVec_zero, dotProduct_zero, mulVec_sum, dotProduct_sum, Finset.sum_eq_single i] at hdot
    · simp only [mulVec_smul, dotProduct_smul, smul_eq_mul] at hdot
      exact (mul_eq_zero.mp hdot).resolve_right (hA0_pos i)
    · intro j _ hji; simp [mulVec_smul, dotProduct_smul, hA0_ortho i j (Ne.symm hji)]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have hcard_le := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, hR_dim] at hcard_le; omega

end RankAndPigeonhole

/-! ### Cayley transform and simultaneous nonvanishing along Hermitian lines -/

section CayleyTransform

variable {d r : ℕ} {φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ}

private def cayleyOfHermitian {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (1 - Complex.I • H) * (1 + Complex.I • H)⁻¹

private lemma det_one_add_I_smul_ne_zero {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) : (1 + Complex.I • H).det ≠ 0 ∧ (1 - Complex.I • H).det ≠ 0 := by
  let U := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ))
  have hH_eq : H = U * D * Uᴴ := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, Function.comp_def,
      Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  have hUU : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property
  have hUdet : U.det * Uᴴ.det = 1 := by rw [← Matrix.det_mul, hUU, Matrix.det_one]
  have hplus : 1 + Complex.I • H = U * (1 + Complex.I • D) * Uᴴ := by
    rw [hH_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hUU, Matrix.mul_smul,
      Matrix.smul_mul]
  have hminus : 1 - Complex.I • H = U * (1 - Complex.I • D) * Uᴴ := by
    rw [hH_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU, Matrix.mul_smul,
      Matrix.smul_mul]
  refine ⟨?_, ?_⟩
  · rw [hplus, show 1 + Complex.I • D =
        Matrix.diagonal (fun i ↦ 1 + Complex.I * (hH.eigenvalues i : ℂ)) by
        ext a b; by_cases hab : a = b <;> simp [D, hab],
      Matrix.det_mul, Matrix.det_mul, mul_right_comm, hUdet, one_mul, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ h0 ↦ by have := congrArg Complex.re h0; simp at this
  · rw [hminus, show 1 - Complex.I • D =
        Matrix.diagonal (fun i ↦ 1 - Complex.I * (hH.eigenvalues i : ℂ)) by
        ext a b; by_cases hab : a = b <;> simp [D, hab],
      Matrix.det_mul, Matrix.det_mul, mul_right_comm, hUdet, one_mul, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ h0 ↦ by have := congrArg Complex.re h0; simp at this

private lemma cayleyOfHermitian_mem_unitaryGroup {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) : cayleyOfHermitian H ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  obtain ⟨hplus_det, hminus_det⟩ := det_one_add_I_smul_ne_zero hH
  let A := 1 + Complex.I • H
  let B := 1 - Complex.I • H
  have hAB_comm : A * B = B * A := by
    simp only [A, B, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub]; abel
  have hAh : Aᴴ = B := by simp [A, B, conjTranspose_smul, hH.eq, sub_eq_add_neg]
  have hBh : Bᴴ = A := by simp [A, B, conjTranspose_smul, hH.eq, sub_eq_add_neg]
  rw [mem_unitaryGroup_iff']
  calc
    (cayleyOfHermitian H)ᴴ * cayleyOfHermitian H = (A⁻¹)ᴴ * Bᴴ * (B * A⁻¹) := by
      simp [cayleyOfHermitian, A, B, conjTranspose_mul]
    _ = B⁻¹ * (A * B) * A⁻¹ := by
      rw [Matrix.conjTranspose_nonsing_inv, hAh, hBh]; simp only [Matrix.mul_assoc]
    _ = (B⁻¹ * B) * (A * A⁻¹) := by rw [hAB_comm]; simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [Matrix.nonsing_inv_mul B (IsUnit.mk0 _ hminus_det),
        Matrix.mul_nonsing_inv A (IsUnit.mk0 _ hplus_det), Matrix.mul_one]

private lemma exists_unit_scalar_mul_eq_cayleyOfHermitian {n : ℕ}
    (W : Matrix.unitaryGroup (Fin n) ℂ) :
    ∃ (ζ : ℂ) (H : Matrix (Fin n) (Fin n) ℂ),
      star ζ * ζ = 1 ∧ H.IsHermitian ∧ W.val = ζ • cayleyOfHermitian H := by
  let M_poly : Matrix (Fin n) (Fin n) (Polynomial ℂ) := Matrix.of fun i j ↦
    (1 + Polynomial.C Complex.I * Polynomial.X) *
        Polynomial.C ((1 : Matrix (Fin n) (Fin n) ℂ) i j) +
      (1 - Polynomial.C Complex.I * Polynomial.X) * Polynomial.C (W.val i j)
  let P : Polynomial ℂ := M_poly.det
  have hP_eval : ∀ z : ℂ, P.eval z =
      ((1 + Complex.I * z) • (1 : Matrix (Fin n) (Fin n) ℂ) +
        (1 - Complex.I * z) • W.val).det := fun z ↦ by
    have hmap : M_poly.map (Polynomial.evalRingHom z) =
        (1 + Complex.I * z) • (1 : Matrix (Fin n) (Fin n) ℂ) + (1 - Complex.I * z) • W.val := by
      ext i j; simp [M_poly]
    calc P.eval z = ((Polynomial.evalRingHom z).mapMatrix M_poly).det :=
          RingHom.map_det (Polynomial.evalRingHom z) M_poly
      _ = _ := by rw [← hmap]; rfl
  have hP_ne : P ≠ 0 := fun h0 ↦ by
    have hi := hP_eval Complex.I
    rw [h0, Polynomial.eval_zero, show (1 : ℂ) + Complex.I * Complex.I = 0 by simp,
      show (1 : ℂ) - Complex.I * Complex.I = 2 by
        have := Complex.I_mul_I; linear_combination -this,
      zero_smul, zero_add, Matrix.det_smul, Fintype.card_fin] at hi
    have hW_det : W.val.det ≠ 0 := fun hdet0 ↦ by
      have h1 := congrArg Matrix.det (mem_unitaryGroup_iff.mp W.property)
      rw [Matrix.det_mul, hdet0, zero_mul, Matrix.det_one] at h1; exact zero_ne_one h1
    exact mul_ne_zero (pow_ne_zero n (by norm_num)) hW_det hi.symm
  obtain ⟨_, ⟨t₀, rfl⟩, ht₀_notMem⟩ :=
    (Set.infinite_range_of_injective Complex.ofReal_injective).exists_notMem_finset P.roots.toFinset
  have ht₀_ne : P.eval (t₀ : ℂ) ≠ 0 := fun hev ↦
    ht₀_notMem (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr hev))
  let c1 : ℂ := 1 + Complex.I * (t₀ : ℂ)
  let c2 : ℂ := 1 - Complex.I * (t₀ : ℂ)
  have hc1_ne : c1 ≠ 0 := fun h0 ↦ by have := congrArg Complex.re h0; simp [c1] at this
  have hc1_star : star c1 = c2 := by simp [c1, c2, sub_eq_add_neg]
  have hc2_star : star c2 = c1 := by rw [← hc1_star, star_star]
  have hc2_ne : c2 ≠ 0 := hc1_star ▸ star_ne_zero.mpr hc1_ne
  let α : ℂ := c2 * c1⁻¹
  have hα_unit : star α * α = 1 := by
    simp only [α, star_mul, star_inv₀, hc1_star, hc2_star]; field_simp [hc1_ne, hc2_ne]
  let V : Matrix (Fin n) (Fin n) ℂ := α • W.val
  have hVV : V * Vᴴ = 1 := by
    calc V * Vᴴ = (star α * α) • (W.val * star W.val) := by
          simp only [V, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            Matrix.star_eq_conjTranspose]
      _ = 1 := by rw [hα_unit, mem_unitaryGroup_iff.mp W.property, one_smul]
  have hVV' : Vᴴ * V = 1 := by
    calc Vᴴ * V = (star α * α) • (star W.val * W.val) := by
          simp only [V, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            mul_comm α, Matrix.star_eq_conjTranspose]
      _ = 1 := by rw [hα_unit, mem_unitaryGroup_iff'.mp W.property, one_smul]
  have h1V_det : (1 + V).det ≠ 0 := fun h0 ↦ by
    have hmul : c1 • (1 + V) = c1 • 1 + c2 • W.val := by
      rw [smul_add, show c1 • V = (c1 * (c2 * c1⁻¹)) • W.val by simp [V, α, smul_smul],
        mul_comm c1, mul_assoc, inv_mul_cancel₀ hc1_ne, mul_one]
    have hd := congrArg Matrix.det hmul
    rw [Matrix.det_smul, h0, mul_zero, ← hP_eval t₀] at hd; exact ht₀_ne hd.symm
  have h1V_inv : (1 + V) * (1 + V)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ h1V_det)
  have h1V_inv' : (1 + V)⁻¹ * (1 + V) = 1 := Matrix.nonsing_inv_mul _ (IsUnit.mk0 _ h1V_det)
  let S : Matrix (Fin n) (Fin n) ℂ := (1 - V) * (1 + V)⁻¹
  let H : Matrix (Fin n) (Fin n) ℂ := (-Complex.I) • S
  have hcomm : (1 - V) * (1 + V) = (1 + V) * (1 - V) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one]; abel
  have hcomm_inv : (1 - V) * (1 + V)⁻¹ = (1 + V)⁻¹ * (1 - V) := by
    calc (1 - V) * (1 + V)⁻¹ = (1 + V)⁻¹ * ((1 + V) * (1 - V)) * (1 + V)⁻¹ := by
          simp [← Matrix.mul_assoc, h1V_inv']
      _ = (1 + V)⁻¹ * ((1 - V) * (1 + V)) * (1 + V)⁻¹ := by rw [hcomm]
      _ = (1 + V)⁻¹ * (1 - V) := by simp [Matrix.mul_assoc, h1V_inv]
  have hSh : Sᴴ = -S := by
    have h1Vh : (1 + V)ᴴ = Vᴴ * (1 + V) := by
      rw [conjTranspose_add, conjTranspose_one, Matrix.mul_add, Matrix.mul_one, hVV', add_comm]
    have h1Vh_inv : ((1 + V)⁻¹)ᴴ = (1 + V)⁻¹ * V := by
      rw [Matrix.conjTranspose_nonsing_inv, h1Vh]
      exact Matrix.inv_eq_right_inv (by
        calc (Vᴴ * (1 + V)) * ((1 + V)⁻¹ * V) = Vᴴ * ((1 + V) * (1 + V)⁻¹) * V := by
              simp [Matrix.mul_assoc]
          _ = 1 := by rw [h1V_inv, Matrix.mul_one, hVV'])
    have h1mVh : (1 - V)ᴴ = -Vᴴ * (1 - V) := by
      rw [conjTranspose_sub, conjTranspose_one, Matrix.neg_mul, Matrix.mul_sub, Matrix.mul_one,
        hVV', neg_sub]
    calc Sᴴ = ((1 + V)⁻¹ * V) * (-Vᴴ * (1 - V)) := by simp [S, conjTranspose_mul, h1Vh_inv, h1mVh]
      _ = -((1 + V)⁻¹ * (V * Vᴴ) * (1 - V)) := by simp [Matrix.mul_assoc]
      _ = -S := by rw [hVV, Matrix.mul_one, ← hcomm_inv]
  have h1S : 1 + S = (2 : ℂ) • (1 + V)⁻¹ := by
    calc 1 + S = ((1 + V) + (1 - V)) * (1 + V)⁻¹ := by rw [Matrix.add_mul, h1V_inv]
      _ = (2 : ℂ) • (1 + V)⁻¹ := by
        rw [show (1 + V) + (1 - V) = (2 : ℂ) • 1 by rw [two_smul]; abel,
          Matrix.smul_mul, Matrix.one_mul]
  have h1mS : 1 - S = (2 : ℂ) • (V * (1 + V)⁻¹) := by
    calc 1 - S = ((1 + V) - (1 - V)) * (1 + V)⁻¹ := by rw [Matrix.sub_mul, h1V_inv]
      _ = (2 : ℂ) • (V * (1 + V)⁻¹) := by
        rw [show (1 + V) - (1 - V) = (2 : ℂ) • V by rw [two_smul]; abel, Matrix.smul_mul]
  have hcayley : cayleyOfHermitian H = V := by
    have hIH : Complex.I • H = S := by simp [H, smul_smul]
    simp only [cayleyOfHermitian, hIH, h1S, h1mS]
    have hinv2 : ((2 : ℂ) • (1 + V)⁻¹)⁻¹ = (2⁻¹ : ℂ) • (1 + V) := Matrix.inv_eq_right_inv (by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (by norm_num), one_smul,
        h1V_inv'])
    rw [hinv2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (by norm_num),
      one_smul, Matrix.mul_assoc, h1V_inv', Matrix.mul_one]
  refine ⟨star α, H, by simpa [mul_comm] using hα_unit,
    by rw [IsHermitian]; simp [H, conjTranspose_smul, hSh], ?_⟩
  rw [hcayley, show star α • (α • W.val) =
      (star α * α) • W.val by rw [smul_smul], hα_unit, one_smul]

private lemma smul_charpoly_coeff_ne_zero {n : ℕ} {α : ℂ} (hα : α ≠ 0)
    (B : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) :
    (α • B).charpoly.coeff m ≠ 0 ↔ B.charpoly.coeff m ≠ 0 := by
  let f : Polynomial ℂ →+* Polynomial ℂ :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.C α * Polynomial.X)
  let A_mat := Matrix.scalar (Fin n) Polynomial.X - (α • B).map Polynomial.C
  have hmat : f.mapMatrix A_mat =
      Polynomial.C α • (Matrix.scalar (Fin n) Polynomial.X - B.map Polynomial.C) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [A_mat, f, Matrix.scalar_apply, mul_sub, ← map_mul]
    · simp [A_mat, f, Matrix.scalar_apply, hij, ← map_mul]
  have hid : (α • B).charpoly.comp (Polynomial.C α * Polynomial.X) =
      Polynomial.C α ^ n * B.charpoly :=
    calc (α • B).charpoly.comp (Polynomial.C α * Polynomial.X) = f A_mat.det := by
          simp [Matrix.charpoly, Matrix.charmatrix, A_mat, f, Polynomial.comp]
      _ = (f.mapMatrix A_mat).det := RingHom.map_det f A_mat
      _ = Polynomial.C α ^ n * B.charpoly := by rw [hmat, Matrix.det_smul, Fintype.card_fin]; rfl
  have hcoeff := congrArg (fun p : Polynomial ℂ ↦ p.coeff m) hid
  rw [Polynomial.comp_C_mul_X_coeff, ← map_pow, Polynomial.coeff_C_mul] at hcoeff
  refine ⟨fun hne hB0 ↦ hne ?_, fun hBne hα0 ↦ hBne ?_⟩
  · have h0 : (α • B).charpoly.coeff m * α ^ m = 0 := by rw [hcoeff, hB0, mul_zero]
    exact (mul_eq_zero.mp h0).resolve_right (pow_ne_zero m hα)
  · have h0 : α ^ n * B.charpoly.coeff m = 0 := by rw [← hcoeff, hα0, zero_mul]
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero n hα)

private def cayleyColProj {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (k : Fin n) :
    Matrix (Fin n) (Fin n) ℂ :=
  vecMulVec ((cayleyOfHermitian H).col k) (star ((cayleyOfHermitian H).col k))

private def cayleyNormDen {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  (1 + Complex.I • H).det * (1 - Complex.I • H).det

private def cayleyColNumer {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (k : Fin n) :
    Matrix (Fin n) (Fin n) ℂ :=
  let N := (1 - Complex.I • H) * (1 + Complex.I • H).adjugate
  let M := (1 + Complex.I • H) * (1 - Complex.I • H).adjugate
  Matrix.of fun a b ↦ N a k * M k b

private lemma cayleyNormDen_smul_cayleyColProj {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) (k : Fin n) :
    cayleyNormDen H • cayleyColProj H k = cayleyColNumer H k := by
  let U := cayleyOfHermitian H
  have hU_star : Uᴴ = U⁻¹ :=
    (inv_eq_left_inv (mem_unitaryGroup_iff'.mp (cayleyOfHermitian_mem_unitaryGroup hH))).symm
  obtain ⟨hplus_det, hminus_det⟩ := det_one_add_I_smul_ne_zero hH
  have hU_inv : U⁻¹ = (1 + Complex.I • H) * (1 - Complex.I • H)⁻¹ := Matrix.inv_eq_right_inv (by
    calc (1 - Complex.I • H) * (1 + Complex.I • H)⁻¹ *
          ((1 + Complex.I • H) * (1 - Complex.I • H)⁻¹) =
        (1 - Complex.I • H) * (((1 + Complex.I • H)⁻¹ * (1 + Complex.I • H)) *
          (1 - Complex.I • H)⁻¹) := by simp [Matrix.mul_assoc]
      _ = 1 := by
        rw [Matrix.nonsing_inv_mul _ (IsUnit.mk0 _ hplus_det), Matrix.one_mul,
          Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ hminus_det)])
  have hU_eq : U =
      ((1 + Complex.I • H).det)⁻¹ • ((1 - Complex.I • H) * (1 + Complex.I • H).adjugate) := by
    simp only [U, cayleyOfHermitian, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.mul_smul]
  have hUh_eq : Uᴴ =
      ((1 - Complex.I • H).det)⁻¹ • ((1 + Complex.I • H) * (1 - Complex.I • H).adjugate) := by
    rw [hU_star, hU_inv, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.mul_smul]
  ext a b
  change ((1 + Complex.I • H).det * (1 - Complex.I • H).det) * (U a k * Uᴴ k b) = _
  rw [hUh_eq, hU_eq]; simp only [Matrix.smul_apply, smul_eq_mul, cayleyColNumer, Matrix.of_apply]
  field_simp [hplus_det, hminus_det]

private lemma linearMap_poly_eval {d r : ℕ}
    (φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ)
    (Q : Matrix (Fin d) (Fin d) (Polynomial ℂ)) (z : ℂ) :
    (∑ a : Fin d, ∑ b : Fin d, Q a b • (φ (Matrix.single a b 1)).map Polynomial.C).map
      (Polynomial.evalRingHom z) = φ (Q.map (Polynomial.evalRingHom z)) := by
  have hQ : Q.map (Polynomial.evalRingHom z) =
      ∑ a : Fin d, ∑ b : Fin d, (Q a b).eval z • Matrix.single a b 1 := by
    ext i j; rw [Matrix.sum_apply, Finset.sum_eq_single i]
    · rw [Matrix.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [hbj]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    · intro a _ hai; rw [Matrix.sum_apply]; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hai]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  rw [hQ, map_sum]; ext i j
  change (Polynomial.evalRingHom z)
      ((∑ a : Fin d, ∑ b : Fin d, Q a b • (φ (Matrix.single a b 1)).map Polynomial.C) i j) =
    (∑ a : Fin d, φ (∑ b : Fin d, (Q a b).eval z • Matrix.single a b 1)) i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_sum,
    map_mul, map_smul, Polynomial.coe_evalRingHom, Polynomial.eval_C]

private lemma exists_hermitian_line_nonvanishing
    (φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ)
    (H₀ H₁ : Matrix (Fin d) (Fin d) ℂ) (hH₀ : H₀.IsHermitian) (hH₁ : H₁.IsHermitian)
    (S₁ : Finset (Fin d))
    (hS₁ : ∀ i ∈ S₁, (1 - φ (cayleyColProj H₀ i)).charpoly.coeff 1 ≠ 0)
    (S₂ : Finset (Fin d × Fin d))
    (hS₂ : ∀ p ∈ S₂, (1 - φ (cayleyColProj H₀ p.1 + cayleyColProj H₀ p.2)).charpoly.coeff 2 ≠ 0)
    (extra : Sum
      {i : Fin d // (1 - φ (cayleyColProj H₁ i)).charpoly.coeff 1 ≠ 0}
      {p : Fin d × Fin d //
        (1 - φ (cayleyColProj H₁ p.1 + cayleyColProj H₁ p.2)).charpoly.coeff 2 ≠ 0}) :
    ∃ H' : Matrix (Fin d) (Fin d) ℂ, H'.IsHermitian ∧
      (∀ i ∈ S₁, (1 - φ (cayleyColProj H' i)).charpoly.coeff 1 ≠ 0) ∧
      (∀ p ∈ S₂, (1 - φ (cayleyColProj H' p.1 + cayleyColProj H' p.2)).charpoly.coeff 2 ≠ 0) ∧
      (match extra with
        | Sum.inl ⟨i, _⟩ => (1 - φ (cayleyColProj H' i)).charpoly.coeff 1 ≠ 0
        | Sum.inr ⟨p, _⟩ =>
          (1 - φ (cayleyColProj H' p.1 + cayleyColProj H' p.2)).charpoly.coeff 2 ≠ 0) := by
  let H_poly : Matrix (Fin d) (Fin d) (Polynomial ℂ) := Matrix.of fun a b ↦
    Polynomial.C (H₀ a b) * (1 - Polynomial.X) + Polynomial.C (H₁ a b) * Polynomial.X
  let H_line : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t ↦ ((1 - t : ℝ) : ℂ) • H₀ + (t : ℂ) • H₁
  have hH_line_herm : ∀ t : ℝ, (H_line t).IsHermitian := fun t ↦ by
    rw [IsHermitian]; simp only [H_line, conjTranspose_add, conjTranspose_smul, hH₀.eq, hH₁.eq]
    rw [Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
  have hH_poly_eval : ∀ t : ℝ, H_poly.map (Polynomial.evalRingHom (t : ℂ)) = H_line t := fun t ↦ by
    ext a b; simp [H_poly, H_line]; ring
  let Δ_poly : Polynomial ℂ :=
    (1 + Polynomial.C Complex.I • H_poly).det * (1 - Polynomial.C Complex.I • H_poly).det
  let N_poly :=
    (1 - Polynomial.C Complex.I • H_poly) * (1 + Polynomial.C Complex.I • H_poly).adjugate
  let M_poly :=
    (1 + Polynomial.C Complex.I • H_poly) * (1 - Polynomial.C Complex.I • H_poly).adjugate
  have hplus_eval : ∀ t : ℝ,
      (1 + Polynomial.C Complex.I • H_poly).map (Polynomial.evalRingHom (t : ℂ)) =
        1 + Complex.I • H_line t := fun t ↦ by
    rw [← hH_poly_eval t]; ext a b; by_cases hab : a = b <;> simp [hab]
  have hminus_eval : ∀ t : ℝ,
      (1 - Polynomial.C Complex.I • H_poly).map (Polynomial.evalRingHom (t : ℂ)) =
        1 - Complex.I • H_line t := fun t ↦ by
    rw [← hH_poly_eval t]; ext a b; by_cases hab : a = b <;> simp [hab]
  have hΔ_eval : ∀ t : ℝ, Δ_poly.eval (t : ℂ) = cayleyNormDen (H_line t) := fun t ↦ by
    let f := Polynomial.evalRingHom (t : ℂ)
    have hd1 : f (1 + Polynomial.C Complex.I • H_poly).det = (1 + Complex.I • H_line t).det := by
      rw [RingHom.map_det f]; exact congrArg Matrix.det (hplus_eval t)
    have hd2 : f (1 - Polynomial.C Complex.I • H_poly).det = (1 - Complex.I • H_line t).det := by
      rw [RingHom.map_det f]; exact congrArg Matrix.det (hminus_eval t)
    change f Δ_poly = _; dsimp only [Δ_poly, cayleyNormDen]; rw [map_mul, hd1, hd2]
  let Q1_poly : Fin d → Matrix (Fin d) (Fin d) (Polynomial ℂ) :=
    fun k ↦ Matrix.of fun a b ↦ N_poly a k * M_poly k b
  have hQ1_eval : ∀ (k : Fin d) (t : ℝ),
      (Q1_poly k).map (Polynomial.evalRingHom (t : ℂ)) = cayleyColNumer (H_line t) k := fun k t ↦ by
    let f := Polynomial.evalRingHom (t : ℂ)
    have hN : N_poly.map f = (1 - Complex.I • H_line t) * (1 + Complex.I • H_line t).adjugate := by
      dsimp only [N_poly]
      have hadj : (1 + Polynomial.C Complex.I • H_poly).adjugate.map f =
          (1 + Complex.I • H_line t).adjugate :=
        (RingHom.map_adjugate f _).trans (congrArg Matrix.adjugate (hplus_eval t))
      rw [Matrix.map_mul, hminus_eval t, hadj]
    have hM : M_poly.map f = (1 + Complex.I • H_line t) * (1 - Complex.I • H_line t).adjugate := by
      dsimp only [M_poly]
      have hadj : (1 - Polynomial.C Complex.I • H_poly).adjugate.map f =
          (1 - Complex.I • H_line t).adjugate :=
        (RingHom.map_adjugate f _).trans (congrArg Matrix.adjugate (hminus_eval t))
      rw [Matrix.map_mul, hplus_eval t, hadj]
    ext a b
    simp only [Q1_poly, cayleyColNumer, Matrix.map_apply, Matrix.of_apply, map_mul, f] at *
    exact congrArg₂ (· * ·) (congrArg (fun X ↦ X a k) hN) (congrArg (fun X ↦ X k b) hM)
  let polyCoeff (Q : Matrix (Fin d) (Fin d) (Polynomial ℂ)) (m : ℕ) : Polynomial ℂ :=
    let ΦQ := ∑ a : Fin d, ∑ b : Fin d, Q a b • (φ (Matrix.single a b 1)).map Polynomial.C
    (Matrix.scalar (Fin r) Δ_poly - ΦQ).charpoly.coeff m
  have hpolyCoeff_eval : ∀ (Q : Matrix (Fin d) (Fin d) (Polynomial ℂ)) (m : ℕ) (t : ℝ),
      (polyCoeff Q m).eval (t : ℂ) =
        (cayleyNormDen (H_line t) • (1 : Matrix (Fin r) (Fin r) ℂ) -
          φ (Q.map (Polynomial.evalRingHom (t : ℂ)))).charpoly.coeff m := fun Q m t ↦ by
    let ΦQ := ∑ a : Fin d, ∑ b : Fin d, Q a b • (φ (Matrix.single a b 1)).map Polynomial.C
    let f := Polynomial.evalRingHom (t : ℂ)
    have hmat : (Matrix.scalar (Fin r) Δ_poly - ΦQ).map f =
        cayleyNormDen (H_line t) • 1 - φ (Q.map f) := by
      ext a b
      have hΦab : f (ΦQ a b) = φ (Q.map f) a b :=
        congrArg (fun M ↦ M a b) (linearMap_poly_eval φ Q (t : ℂ))
      change f ((Matrix.scalar (Fin r) Δ_poly) a b - ΦQ a b) = _
      rw [map_sub, hΦab]; by_cases hab : a = b <;> simp [f, hab, Matrix.scalar_apply, hΔ_eval t]
    have hcp := congrArg Matrix.charpoly hmat
    rw [Matrix.charpoly_map] at hcp
    have hcm := congrArg (fun p : Polynomial ℂ ↦ p.coeff m) hcp
    rwa [Polynomial.coeff_map, Polynomial.coe_evalRingHom] at hcm
  have hden_ne : ∀ t : ℝ, cayleyNormDen (H_line t) ≠ 0 := fun t ↦
    mul_ne_zero (det_one_add_I_smul_ne_zero (hH_line_herm t)).1
      (det_one_add_I_smul_ne_zero (hH_line_herm t)).2
  have h1_iff : ∀ (i : Fin d) (t : ℝ), (polyCoeff (Q1_poly i) 1).eval (t : ℂ) ≠ 0 ↔
      (1 - φ (cayleyColProj (H_line t) i)).charpoly.coeff 1 ≠ 0 := fun i t ↦ by
    rw [hpolyCoeff_eval, hQ1_eval i t, ← cayleyNormDen_smul_cayleyColProj (hH_line_herm t) i,
      map_smul, ← smul_sub]
    exact smul_charpoly_coeff_ne_zero (hden_ne t) _ 1
  have h2_iff : ∀ (p : Fin d × Fin d) (t : ℝ),
      (polyCoeff (Q1_poly p.1 + Q1_poly p.2) 2).eval (t : ℂ) ≠ 0 ↔
        (1 - φ (cayleyColProj (H_line t) p.1 +
          cayleyColProj (H_line t) p.2)).charpoly.coeff 2 ≠ 0 := fun p t ↦ by
    have hadd : (Q1_poly p.1 + Q1_poly p.2).map (Polynomial.evalRingHom (t : ℂ)) =
        cayleyColNumer (H_line t) p.1 + cayleyColNumer (H_line t) p.2 := by
      ext a b; simp [← hQ1_eval p.1 t, ← hQ1_eval p.2 t]
    rw [hpolyCoeff_eval, hadd, ← cayleyNormDen_smul_cayleyColProj (hH_line_herm t) p.1,
      ← cayleyNormDen_smul_cayleyColProj (hH_line_herm t) p.2, ← smul_add, map_smul, ← smul_sub]
    exact smul_charpoly_coeff_ne_zero (hden_ne t) _ 2
  let P_extra : Polynomial ℂ := match extra with
    | Sum.inl ⟨i, _⟩ => polyCoeff (Q1_poly i) 1
    | Sum.inr ⟨p, _⟩ => polyCoeff (Q1_poly p.1 + Q1_poly p.2) 2
  have hP_extra_ne : P_extra ≠ 0 := fun h0 ↦ by
    cases extra with
    | inl ei =>
      rcases ei with ⟨i, hi⟩; dsimp only [P_extra] at h0
      exact hi (by_contra fun hne ↦ ((h1_iff i 1).mpr (by simpa [H_line] using hne))
        (by rw [h0, Polynomial.eval_zero]))
    | inr ep =>
      rcases ep with ⟨p, hp⟩; dsimp only [P_extra] at h0
      exact hp (by_contra fun hne ↦ ((h2_iff p 1).mpr (by simpa [H_line] using hne))
        (by rw [h0, Polynomial.eval_zero]))
  let P_tot : Polynomial ℂ := (∏ i ∈ S₁, polyCoeff (Q1_poly i) 1) *
    (∏ p ∈ S₂, polyCoeff (Q1_poly p.1 + Q1_poly p.2) 2) * P_extra
  have hP_tot_ne : P_tot ≠ 0 := mul_ne_zero (mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun i hi h0 ↦
      hS₁ i hi (by_contra fun hne ↦ ((h1_iff i 0).mpr (by simpa [H_line] using hne))
        (by rw [h0, Polynomial.eval_zero])))
    (Finset.prod_ne_zero_iff.mpr fun p hp h0 ↦
      hS₂ p hp (by_contra fun hne ↦ ((h2_iff p 0).mpr (by simpa [H_line] using hne))
        (by rw [h0, Polynomial.eval_zero])))) hP_extra_ne
  have hinf := Set.infinite_range_of_injective Complex.ofReal_injective
  obtain ⟨_, ⟨t_star, rfl⟩, ht_notMem⟩ := hinf.exists_notMem_finset P_tot.roots.toFinset
  have ht_ne : P_tot.eval (t_star : ℂ) ≠ 0 := fun hev ↦
    ht_notMem (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_tot_ne).mpr hev))
  simp only [P_tot, Polynomial.eval_mul, Polynomial.eval_prod] at ht_ne
  refine ⟨H_line t_star, hH_line_herm t_star,
    fun i hi ↦ (h1_iff i t_star).mp
      (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul ht_ne)) i hi),
    fun p hp ↦ (h2_iff p t_star).mp
      (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul ht_ne)) p hp), ?_⟩
  cases extra with
  | inl ei => rcases ei with ⟨i, _⟩; exact (h1_iff i t_star).mp (right_ne_zero_of_mul ht_ne)
  | inr ep => rcases ep with ⟨p, _⟩; exact (h2_iff p t_star).mp (right_ne_zero_of_mul ht_ne)

private def permUnitary {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨Matrix.of fun a b ↦ if σ b = a then 1 else 0, by
    rw [mem_unitaryGroup_iff']; ext a b
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ a)]
    · by_cases hab : a = b
      · subst hab; simp
      · simp [hab, Ne.symm hab]
    · intro j _ hja; simp [Ne.symm hja]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))⟩

/-- For $d \ge 2$ and $r \le 2d - 2$, every unital Hermitian order isomorphism
$\varphi : \mathrm{Mat}_d(\mathbb{C}) \to \mathrm{Mat}_r(\mathbb{C})$ admits a unitary matrix
$W \in \mathrm{U}(d)$ whose columns $w_i$ simultaneously satisfy
$\dim_{\mathbb{C}} \ker(I_r - \varphi(w_i w_i^*)) = 1$ for all $i$ and
$\dim_{\mathbb{C}} \ker(I_r - \varphi(w_j w_j^* + w_k w_k^*)) = 2$ for all $j < k$. -/
theorem IsHermitianOrderIso.exists_unitary_all_rankOne_and_rankTwo
    (hφ : IsHermitianOrderIso φ) (hd : 2 ≤ d) (hr : r ≤ 2 * d - 2) :
    ∃ W : Matrix.unitaryGroup (Fin d) ℂ,
      (∀ i : Fin d, Module.finrank ℂ
        (eigenspaceOne (φ (vecMulVec (W.val.col i) (star (W.val.col i))))) = 1) ∧
      (∀ j k : Fin d, j < k → Module.finrank ℂ
        (eigenspaceOne (φ (vecMulVec (W.val.col j) (star (W.val.col j)) +
          vecMulVec (W.val.col k) (star (W.val.col k))))) = 2) := by
  let I_u : Matrix.unitaryGroup (Fin d) ℂ := 1
  obtain ⟨k₀, hk₀⟩ := exists_unit_finrank_eigenspaceOne_eq_one_of_le_two_mul_sub_two hφ hd hr I_u
  have hcol_unit : ∀ (W : Matrix.unitaryGroup (Fin d) ℂ) (i : Fin d),
      star (W.val.col i) ⬝ᵥ W.val.col i = 1 := fun W i ↦ by simpa using unitary_col_dotProduct W i i
  have hcol_ortho : ∀ (W : Matrix.unitaryGroup (Fin d) ℂ) (j k : Fin d), j ≠ k →
      star (W.val.col j) ⬝ᵥ W.val.col k = 0 := fun W j k hjk ↦ by
    simpa [hjk] using unitary_col_dotProduct W j k
  have h1_iff : ∀ (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian) (i : Fin d),
      Module.finrank ℂ (eigenspaceOne (φ (cayleyColProj H i))) = 1 ↔
        (1 - φ (cayleyColProj H i)).charpoly.coeff 1 ≠ 0 := fun H hH i ↦
    finrank_eigenspaceOne_eq_iff_charpoly_coeff_ne_zero
      (hφ.isHermitian_map (isHermitian_vecMulVec_self' _))
      (one_le_finrank_eigenspaceOne_vecMulVec hφ
        (hcol_unit ⟨cayleyOfHermitian H, cayleyOfHermitian_mem_unitaryGroup hH⟩ i))
  have h2_iff : ∀ (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian) (j k : Fin d), j < k →
      (Module.finrank ℂ (eigenspaceOne (φ (cayleyColProj H j + cayleyColProj H k))) = 2 ↔
        (1 - φ (cayleyColProj H j + cayleyColProj H k)).charpoly.coeff 2 ≠ 0) := fun H hH j k hjk ↦
    let W : Matrix.unitaryGroup (Fin d) ℂ :=
      ⟨cayleyOfHermitian H, cayleyOfHermitian_mem_unitaryGroup hH⟩
    finrank_eigenspaceOne_eq_iff_charpoly_coeff_ne_zero
      (hφ.isHermitian_map ((isHermitian_vecMulVec_self' _).add (isHermitian_vecMulVec_self' _)))
      (two_le_finrank_eigenspaceOne_two_vecMulVec hφ
        (hcol_unit W j) (hcol_unit W k) (hcol_ortho W j k (ne_of_lt hjk)))
  have h_perm_single : ∀ i : Fin d, ∃ H : Matrix (Fin d) (Fin d) ℂ,
      H.IsHermitian ∧ Module.finrank ℂ (eigenspaceOne (φ (cayleyColProj H i))) = 1 := fun i ↦ by
    let Pσ := permUnitary (Equiv.swap i k₀)
    obtain ⟨ζ, H, hζ, hH, hPσ⟩ := exists_unit_scalar_mul_eq_cayleyOfHermitian Pσ
    have hcol : vecMulVec (Pσ.val.col i) (star (Pσ.val.col i)) = cayleyColProj H i := by
      rw [show Pσ.val.col i = ζ • (cayleyOfHermitian H).col i by ext a; simp [hPσ],
        star_smul, smul_vecMulVec, vecMulVec_smul, smul_smul, mul_comm ζ, hζ, one_smul]; rfl
    have hPcol : Pσ.val.col i = I_u.val.col k₀ := by
      ext a; simp [Pσ, permUnitary, I_u, Matrix.one_apply, eq_comm]
    refine ⟨H, hH, ?_⟩; rw [← hcol, hPcol]; exact hk₀
  have h_all1 : ∃ H : Matrix (Fin d) (Fin d) ℂ, H.IsHermitian ∧
      ∀ i : Fin d, Module.finrank ℂ (eigenspaceOne (φ (cayleyColProj H i))) = 1 := by
    suffices h : ∀ S : Finset (Fin d), ∃ H : Matrix (Fin d) (Fin d) ℂ, H.IsHermitian ∧
        ∀ i ∈ S, Module.finrank ℂ (eigenspaceOne (φ (cayleyColProj H i))) = 1 from
      let ⟨H, hH, hall⟩ := h Finset.univ; ⟨H, hH, fun i ↦ hall i (Finset.mem_univ i)⟩
    intro S; induction S using Finset.induction_on with
    | empty =>
      obtain ⟨H, hH, _⟩ := h_perm_single k₀
      exact ⟨H, hH, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
    | @insert a S _ ih =>
      obtain ⟨H₀, hH₀, hS⟩ := ih; obtain ⟨H₁, hH₁, ha1⟩ := h_perm_single a
      obtain ⟨H', hH', hS', _, ha'⟩ := exists_hermitian_line_nonvanishing φ H₀ H₁ hH₀ hH₁
        S (fun i hi ↦ (h1_iff H₀ hH₀ i).mp (hS i hi))
        ∅ (fun _ h ↦ False.elim (Finset.notMem_empty _ h))
        (Sum.inl ⟨a, (h1_iff H₁ hH₁ a).mp ha1⟩)
      refine ⟨H', hH', fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hiS
      · exact (h1_iff H' hH' i).mpr ha'
      · exact (h1_iff H' hH' i).mpr (hS' i hiS)
  obtain ⟨H_base, hH_base, hall1_base⟩ := h_all1
  let W_base : Matrix.unitaryGroup (Fin d) ℂ :=
    ⟨cayleyOfHermitian H_base, cayleyOfHermitian_mem_unitaryGroup hH_base⟩
  obtain ⟨j₀, k₁, hj₀k₁, hp₀⟩ :=
    exists_pair_finrank_eigenspaceOne_eq_two_of_all_one hφ hd hr W_base hall1_base
  have h_perm_pair : ∀ (j k : Fin d), j < k → ∃ H : Matrix (Fin d) (Fin d) ℂ, H.IsHermitian ∧
      Module.finrank ℂ (eigenspaceOne (φ (cayleyColProj H j + cayleyColProj H k))) = 2 :=
      fun j k hjk ↦ by
    let σ₁ := Equiv.swap j j₀
    have hk'j₀ : σ₁ k ≠ j₀ := fun h0 ↦ by
      have : k = j := σ₁.injective (by simpa [σ₁] using h0); omega
    let σ := σ₁.trans (Equiv.swap (σ₁ k) k₁)
    have hσj : σ j = j₀ := by
      simp [σ, σ₁, Equiv.swap_apply_of_ne_of_ne hk'j₀.symm (ne_of_lt hj₀k₁)]
    have hσk : σ k = k₁ := by simp [σ]
    let W_prod : Matrix.unitaryGroup (Fin d) ℂ := W_base * permUnitary σ
    obtain ⟨ζ, H, hζ, hH, hW_prod⟩ := exists_unit_scalar_mul_eq_cayleyOfHermitian W_prod
    have hcol_eq : ∀ x : Fin d, W_prod.val.col x = W_base.val.col (σ x) := fun x ↦ by
      have hmul : W_prod.val = W_base.val * (permUnitary σ).val := rfl
      ext a
      rw [Matrix.col_apply, Matrix.col_apply, hmul, Matrix.mul_apply,
        Finset.sum_eq_single (σ x)]
      · simp [permUnitary]
      · intro b _ hb; simp [permUnitary, Ne.symm hb]
      · intro hx; exact False.elim (hx (Finset.mem_univ _))
    have hproj_eq : ∀ x : Fin d,
        vecMulVec (W_prod.val.col x) (star (W_prod.val.col x)) = cayleyColProj H x := fun x ↦ by
      rw [show W_prod.val.col x = ζ • (cayleyOfHermitian H).col x by ext a; simp [hW_prod],
        star_smul, smul_vecMulVec, vecMulVec_smul, smul_smul, mul_comm ζ, hζ, one_smul]; rfl
    refine ⟨H, hH, ?_⟩; rw [← hproj_eq j, ← hproj_eq k, hcol_eq j, hcol_eq k, hσj, hσk]; exact hp₀
  let pairs : Finset (Fin d × Fin d) := Finset.univ.filter fun p : Fin d × Fin d ↦ p.1 < p.2
  have h_all_both : ∃ H : Matrix (Fin d) (Fin d) ℂ, H.IsHermitian ∧
      (∀ i : Fin d, Module.finrank ℂ (eigenspaceOne (φ (cayleyColProj H i))) = 1) ∧
      (∀ p ∈ pairs, Module.finrank ℂ
        (eigenspaceOne (φ (cayleyColProj H p.1 + cayleyColProj H p.2))) = 2) := by
    suffices h : ∀ S : Finset (Fin d × Fin d), S ⊆ pairs → ∃ H : Matrix (Fin d) (Fin d) ℂ,
        H.IsHermitian ∧
        (∀ i : Fin d, Module.finrank ℂ (eigenspaceOne (φ (cayleyColProj H i))) = 1) ∧
        (∀ p ∈ S, Module.finrank ℂ
          (eigenspaceOne (φ (cayleyColProj H p.1 + cayleyColProj H p.2))) = 2) from
      h pairs (Finset.Subset.refl _)
    intro S; induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨H_base, hH_base, hall1_base, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
    | @insert p S _ ih =>
      intro hSp
      obtain ⟨H₀, hH₀, h1_0, h2_0⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) hSp)
      have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp (hSp (Finset.mem_insert_self _ _))).2
      obtain ⟨H₁, hH₁, hp2⟩ := h_perm_pair p.1 p.2 hp_lt
      obtain ⟨H', hH', h1', h2', hp'⟩ := exists_hermitian_line_nonvanishing φ H₀ H₁ hH₀ hH₁
        Finset.univ (fun i _ ↦ (h1_iff H₀ hH₀ i).mp (h1_0 i))
        S (fun q hq ↦ (h2_iff H₀ hH₀ q.1 q.2
          (Finset.mem_filter.mp (hSp (Finset.mem_insert_of_mem hq))).2).mp (h2_0 q hq))
        (Sum.inr ⟨p, (h2_iff H₁ hH₁ p.1 p.2 hp_lt).mp hp2⟩)
      refine ⟨H', hH', fun i ↦ (h1_iff H' hH' i).mpr (h1' i (Finset.mem_univ i)), fun q hq ↦ ?_⟩
      rcases Finset.mem_insert.mp hq with rfl | hqS
      · exact (h2_iff H' hH' q.1 q.2 hp_lt).mpr hp'
      · exact (h2_iff H' hH' q.1 q.2
          (Finset.mem_filter.mp (hSp (Finset.mem_insert_of_mem hqS))).2).mpr (h2' q hqS)
  obtain ⟨H_star, hH_star, h1_star, h2_star⟩ := h_all_both
  exact ⟨⟨cayleyOfHermitian H_star, cayleyOfHermitian_mem_unitaryGroup hH_star⟩, h1_star,
    fun j k hjk ↦ h2_star (j, k) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩)⟩

end CayleyTransform

/-- Concrete $d = 2, r = 2$ non-degenerate witness for
`Matrix.IsHermitianOrderIso.exists_unitary_all_rankOne_and_rankTwo` on the identity map. -/
theorem exists_unitary_all_rankOne_and_rankTwo_id_two :
    let φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ := LinearMap.id
    IsHermitianOrderIso φ ∧ (2 : ℕ) ≤ 2 ∧ (2 : ℕ) ≤ 2 * 2 - 2 ∧
      ∃ W : Matrix.unitaryGroup (Fin 2) ℂ,
        (∀ i : Fin 2, Module.finrank ℂ
          (eigenspaceOne (φ (vecMulVec (W.val.col i) (star (W.val.col i))))) = 1) ∧
        (∀ j k : Fin 2, j < k → Module.finrank ℂ
          (eigenspaceOne (φ (vecMulVec (W.val.col j) (star (W.val.col j)) +
            vecMulVec (W.val.col k) (star (W.val.col k))))) = 2) :=
  ⟨isHermitianOrderIso_id 2, by norm_num, by norm_num,
    (isHermitianOrderIso_id 2).exists_unitary_all_rankOne_and_rankTwo (by norm_num) (by norm_num)⟩

end Matrix
