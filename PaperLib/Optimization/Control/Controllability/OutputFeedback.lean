module

public import PaperLib.Optimization.Control.Controllability.Steering
public import PaperLib.Optimization.Control.TransferFunction
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Separable

import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Zero
import TauCeti.LinearAlgebra.Matrix.Determinant.RankOne

/-!
# Static Output Feedback, SISO Coprimality, and the Davison–Wang Theorem

This module develops the algebraic and spectral theory of rank-one perturbations, minimal
single-input single-output (SISO) transfer functions, and static output feedback
$A \mapsto A + B H C$ for finite-dimensional linear control systems:

1. **Affine rank-one characteristic-polynomial identity**: over any commutative ring $R$
   (without any invertibility assumption on $A$), applying `Matrix.det_add_vecMulVec` gives
   $\chi_{A + \alpha b c^\top}(X) = \chi_A(X) - \alpha N_{A, b, c}(X)$.
2. **Minimal SISO transfer coprimality, Wronskian, and shift-determinant polynomials**: over an
   algebraically closed field and over $\mathbb{R}$, controllability of $(A, b)$ and observability
   of $(A, c^\top)$ imply coprimality of $\chi_A$ and `Matrix.sisoNumerPoly A b c`, together with
   nonvanishing of the polynomial Wronskian $D' U - D U'$ and shift determinant
   $D(X) U(X + d) - D(X + d) U(X)$.
3. **Real hyperplane avoidance and the Davison–Wang distinct-eigenvalue theorem**: finite families
   of nonzero complex vectors admit a real vector with nonzero inner products, and every minimal
   real MIMO triple $(A, B, C)$ admits a static output-feedback gain $H$ making the closed-loop
   characteristic polynomial $\chi_{A + B H C}$ separable (all complex eigenvalues distinct), as
   well as vectors $(v, w)$ reducing $(A + B H C, B v, w^\top C)$ to a minimal SISO triple.

## Main declarations

- `Matrix.charpoly_add_smul_vecMulVec`.
- `Matrix.isCoprime_charpoly_sisoNumerPoly_of_minimal`,
  `Matrix.isCoprime_charpoly_sisoNumerPoly_real`,
  `Matrix.sisoNumerPoly_ne_zero_of_minimal`, `Matrix.natDegree_sisoNumerPoly_lt_card`.
- `Matrix.wronskian_ne_zero_of_isCoprime`, `Matrix.shift_det_poly_ne_zero_of_isCoprime`.
- `Matrix.exists_real_forall_dotProduct_ne_zero`,
  `Matrix.exists_separable_charpoly_add_mul_mul`,
  `Matrix.exists_nodup_roots_charpoly_add_mul_mul`,
  `Matrix.exists_minimal_siso_reduction`.
- `Matrix.firstOutputFinTwo`, `Matrix.det_add_vecMulVec_shiftMatrixFinTwo`,
  `Matrix.isCoprime_charpoly_sisoNumerPoly_shiftMatrixFinTwo`,
  `Matrix.exists_separable_outputFeedback_shiftMatrixFinTwo`.

## References

* Kang-Kang Zhang, Emilia Fridman, *Using delays for prescribed-time static output feedback
  stabilization of LTI controllable and observable systems*, arXiv:2610.38417 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Polynomial

namespace Matrix

/-! ### Section 1: Affine rank-one characteristic polynomial identity -/

section RankOneAdjugate
variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- **Affine Rank-One Characteristic Polynomial Identity**: over any commutative ring $R$, adding
a scaled rank-one perturbation $\alpha \, b c^\top$ shifts the characteristic polynomial by
$-\alpha \, N_{A, b, c}(X)$:
$\chi_{A + \alpha b c^\top}(X) = \chi_A(X) - \alpha \, \mathrm{sisoNumerPoly}(A, b, c)$. -/
theorem charpoly_add_smul_vecMulVec (A : Matrix n n R) (b c : n → R) (α : R) :
    (A + α • vecMulVec b c).charpoly = A.charpoly - Polynomial.C α * sisoNumerPoly A b c := by
  have hcm : (A + α • vecMulVec b c).charmatrix =
      A.charmatrix + vecMulVec (-(Polynomial.C α) • (Polynomial.C ∘ b)) (Polynomial.C ∘ c) := by
    refine Matrix.ext fun i j ↦ ?_; by_cases hij : i = j
    · subst hij; simp only [charmatrix_apply_eq, Matrix.add_apply, Matrix.smul_apply,
        vecMulVec_apply, smul_eq_mul, map_add, map_mul, Pi.smul_apply, Function.comp_apply]; ring
    · simp only [charmatrix_apply_ne _ _ _ hij, Matrix.add_apply, Matrix.smul_apply,
        vecMulVec_apply, smul_eq_mul, map_add, map_mul, Pi.smul_apply, Function.comp_apply]; ring
  rw [charpoly, hcm, Matrix.det_add_vecMulVec, ← charpoly, mulVec_smul, dotProduct_smul,
    smul_eq_mul, neg_mul, ← sub_eq_add_neg, sisoNumerPoly_def]

end RankOneAdjugate

/-! ### Section 2: Minimal SISO coprimality, Wronskian, and shift-determinant polynomials -/

section MinimalSISOCoprimality
variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma not_exists_left_eigenvector_mulVec_zero_of_isControllable {K m : Type*} [Field K]
    [Fintype m] {A : Matrix n n K} {B : Matrix n m K} (hctrl : IsControllable A B) {z : K}
    {l : n → K} (hl : l ≠ 0) (hAl : Aᵀ *ᵥ l = z • l) (hBl : Bᵀ *ᵥ l = 0) : False := by
  have hpow : ∀ k : ℕ, (Aᵀ ^ k) *ᵥ l = z ^ k • l := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hAl, smul_smul, pow_succ]
  let S : Submodule K (n → K) :=
    { carrier := {y | l ⬝ᵥ y = 0}
      add_mem' := fun {x₁ x₂} h₁ h₂ ↦ by dsimp at h₁ h₂ ⊢; rw [dotProduct_add, h₁, h₂, add_zero]
      zero_mem' := by simp
      smul_mem' := fun c {x} hx ↦ by dsimp at hx ⊢; rw [dotProduct_smul, hx, smul_zero] }
  have hle : reachableSubmodule A B ≤ S := by
    rw [reachableSubmodule_def]; refine iSup_le fun k ↦ ?_; rintro y ⟨v, rfl⟩
    change l ⬝ᵥ ((A ^ k * B) *ᵥ v) = 0
    rw [← dotProduct_transpose_mulVec, Matrix.transpose_mul, Matrix.transpose_pow,
      ← mulVec_mulVec, hpow k, mulVec_smul, hBl, smul_zero]; simp
  exact hl (funext fun i ↦ by
    simpa [S, dotProduct_single, mul_one] using hle (by rw [hctrl]; trivial : Pi.single i 1 ∈ _))

private lemma not_exists_right_eigenvector_mulVec_zero_of_isObservable {K p : Type*} [Field K]
    {A : Matrix n n K} {C : Matrix p n K} (hobs : IsObservable A C) {z : K}
    {r : n → K} (hr : r ≠ 0) (hAr : A *ᵥ r = z • r) (hCr : C *ᵥ r = 0) : False := by
  have hpow : ∀ k : ℕ, (A ^ k) *ᵥ r = z ^ k • r := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hAr, smul_smul, pow_succ]
  refine hr (isObservable_iff_forall_eq_zero.mp hobs r fun k ↦ ?_)
  rw [← mulVec_mulVec, hpow k, mulVec_smul, hCr, smul_zero]

private lemma finrank_ker_transpose_le_one_of_isControllable_replicateCol {K : Type*} [Field K]
    {A : Matrix n n K} {b : n → K} (hctrl : IsControllable A (replicateCol (Fin 1) b)) (z : K) :
    Module.finrank K (LinearMap.ker (z • (1 : Matrix n n K) - A)ᵀ.mulVecLin) ≤ 1 := by
  set M : Matrix n n K := z • (1 : Matrix n n K) - A
  let φ : LinearMap.ker Mᵀ.mulVecLin →ₗ[K] K :=
    { toFun := fun x ↦ x.val ⬝ᵥ b
      map_add' := fun x y ↦ add_dotProduct x.val y.val b
      map_smul' := fun c x ↦ by simp [smul_dotProduct] }
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx; by_contra hx0
    have hMx : Mᵀ *ᵥ x.val = 0 := x.property
    have hAx : Aᵀ *ᵥ x.val = z • x.val := (sub_eq_zero.mp <| by
      simpa [M, Matrix.transpose_sub, Matrix.transpose_smul, sub_mulVec, smul_mulVec]
        using hMx).symm
    have hBx : (replicateCol (Fin 1) b)ᵀ *ᵥ x.val = 0 := funext fun j ↦ by
      have hj : ((replicateCol (Fin 1) b)ᵀ *ᵥ x.val) j = b ⬝ᵥ x.val := by
        simp [mulVec, dotProduct, replicateCol_apply]
      rw [hj, dotProduct_comm, Pi.zero_apply]; exact hx
    exact not_exists_left_eigenvector_mulVec_zero_of_isControllable hctrl
      (fun h ↦ hx0 (Subtype.ext h)) hAx hBx
  exact (LinearMap.finrank_le_finrank_of_injective hφ_inj).trans_eq (Module.finrank_self K)

private lemma rank_one_adjugate_factorization {K : Type*} [Field K] {M : Matrix n n K}
    (hdet : M.det = 0) (hkerT : Module.finrank K (LinearMap.ker Mᵀ.mulVecLin) ≤ 1) :
    ∃ r l : n → K, r ≠ 0 ∧ l ≠ 0 ∧ M *ᵥ r = 0 ∧ Mᵀ *ᵥ l = 0 ∧
      M.adjugate = vecMulVec r l := by
  have hcard_pos : 0 < Fintype.card n := by
    by_contra h0
    have hempty : IsEmpty n := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h0)
    exact one_ne_zero (M.det_isEmpty.symm.trans hdet)
  have hrn_M := M.mulVecLin.finrank_range_add_finrank_ker
  have hrn_MT := Mᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Matrix.finrank_range_mulVecLin] at hrn_M hrn_MT
  rw [M.rank_transpose] at hrn_MT
  have hrank_lt : M.rank < Fintype.card n := by
    by_contra hge
    have heq : M.rank = Fintype.card n := le_antisymm M.rank_le_card_width (not_lt.mp hge)
    have hinj : Function.Injective M.mulVecLin := by
      have hker0 : Module.finrank K (LinearMap.ker M.mulVecLin) = 0 := by omega
      rwa [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    exact ((isUnit_iff_isUnit_det M).mp (M.mulVec_injective_iff_isUnit.mp hinj)).ne_zero hdet
  obtain ⟨V, U, e, -, -, hVMU⟩ := M.exists_rank_normal_form
  have hsub_one : Fintype.card n - M.rank = 1 := by omega
  let e₁ : n ≃ Fin M.rank ⊕ Fin 1 :=
    e.trans ((Equiv.refl (Fin M.rank)).sumCongr (finCongr hsub_one))
  let D : Matrix (Fin M.rank ⊕ Fin 1) (Fin M.rank ⊕ Fin 1) K :=
    fromBlocks (1 : Matrix (Fin M.rank) (Fin M.rank) K) 0 0 (0 : Matrix (Fin 1) (Fin 1) K)
  have hVMU₁ : V * M * U = D.submatrix e₁ e₁ := by
    rw [hVMU]; ext i j
    rcases he : e i with k | k <;> rcases he' : e j with k' | k' <;> simp [e₁, D, he, he']
  have hadjD : D.adjugate =
      fromBlocks (0 : Matrix (Fin M.rank) (Fin M.rank) K) 0 0 (1 : Matrix (Fin 1) (Fin 1) K) := by
    have hdiag : D = diagonal (Sum.elim (fun _ : Fin M.rank ↦ (1 : K)) (fun _ : Fin 1 ↦ 0)) := by
      dsimp only [D]; rw [← diagonal_one, ← diagonal_zero, fromBlocks_diagonal]
    rw [hdiag, adjugate_diagonal, ← diagonal_zero, ← diagonal_one, fromBlocks_diagonal]
    congr 1; ext x; cases x with
    | inl i =>
      exact Finset.prod_eq_zero
        (Finset.mem_erase.mpr ⟨Sum.inr_ne_inl, Finset.mem_univ (Sum.inr 0)⟩) (by simp)
    | inr i =>
      fin_cases i; refine Finset.prod_eq_one fun y hy ↦ ?_
      rcases y with k | k
      · simp
      · fin_cases k; exact absurd rfl (Finset.mem_erase.mp hy).1
  have hadj_ne : M.adjugate ≠ 0 := fun hadj0 ↦ by
    have hprod : (V * M * U).adjugate = 0 := by
      rw [adjugate_mul_distrib, adjugate_mul_distrib, hadj0, Matrix.zero_mul, Matrix.mul_zero]
    rw [hVMU₁, adjugate_submatrix_equiv_self, hadjD] at hprod
    simpa using congrFun (congrFun hprod (e₁.symm (Sum.inr 0))) (e₁.symm (Sum.inr 0))
  have hcol_ker : ∀ j : n, M.adjugate.col j ∈ LinearMap.ker M.mulVecLin := fun j ↦ by
    change M *ᵥ M.adjugate.col j = 0; ext i
    simpa [Matrix.mul_apply, mulVec, dotProduct, hdet] using congrFun (congrFun M.mul_adjugate i) j
  have hker_dim : Module.finrank K (LinearMap.ker M.mulVecLin) = 1 := by omega
  obtain ⟨⟨r, hr_ker⟩, hr_span⟩ := finrank_le_one_iff.mp hker_dim.le
  have hcol_mul : ∀ j : n, ∃ c : K, c • r = M.adjugate.col j := fun j ↦ by
    obtain ⟨c, hc⟩ := hr_span ⟨M.adjugate.col j, hcol_ker j⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  choose l hl using hcol_mul
  have hadj_eq : M.adjugate = vecMulVec r l := by
    ext i j; have hij := congrFun (hl j) i
    simp only [Pi.smul_apply, smul_eq_mul, col_apply] at hij; rw [vecMulVec_apply, ← hij, mul_comm]
  have hr_ne : r ≠ 0 := fun hr0 ↦ hadj_ne (by simp [hadj_eq, hr0])
  have hl_ne : l ≠ 0 := fun hl0 ↦ hadj_ne (by simp [hadj_eq, hl0])
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hr_ne
  have hMTl : Mᵀ *ᵥ l = 0 := funext fun k ↦ by
    have hprod := M.adjugate_mul; rw [hdet, zero_smul, hadj_eq] at hprod
    have hik := congrFun (congrFun hprod i₀) k
    simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.zero_apply] at hik
    refine (mul_eq_zero.mp (?_ : r i₀ * (Mᵀ *ᵥ l) k = 0)).resolve_left hi₀
    rw [← hik]; simp only [mulVec, dotProduct, transpose_apply, Finset.mul_sum, mul_assoc]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  exact ⟨r, l, hr_ne, hl_ne, hr_ker, hMTl, hadj_eq⟩

/-- **Minimal SISO Transfer Coprimality over Algebraically Closed Fields**: over an algebraically
closed field $K$, if $(A, b)$ is controllable and $(A, c^\top)$ is observable, then the
characteristic polynomial $\chi_A$ and the SISO numerator polynomial `Matrix.sisoNumerPoly A b c`
are coprime in $K[X]$. -/
theorem isCoprime_charpoly_sisoNumerPoly_of_minimal {K : Type*} [Field K] [IsAlgClosed K]
    {A : Matrix n n K} {b c : n → K}
    (hctrl : IsControllable A (replicateCol (Fin 1) b))
    (hobs : IsObservable A (replicateRow (Fin 1) c)) :
    IsCoprime A.charpoly (sisoNumerPoly A b c) := by
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := K) K]; intro z
  simp only [Polynomial.coe_aeval_eq_eval]
  by_cases hz : A.charpoly.eval z = 0
  · right; rw [sisoNumerPoly_eval]
    set M : Matrix n n K := z • (1 : Matrix n n K) - A
    have hdet : M.det = 0 := by
      have hev := sisoDenomPoly_eval A z; rwa [sisoDenomPoly_def, hz, eq_comm] at hev
    obtain ⟨r, l, hr_ne, hl_ne, hMr, hMTl, hadj⟩ := rank_one_adjugate_factorization hdet
      (finrank_ker_transpose_le_one_of_isControllable_replicateCol hctrl z)
    have hAr : A *ᵥ r = z • r :=
      (sub_eq_zero.mp (by simpa [M, sub_mulVec, smul_mulVec] using hMr)).symm
    have hATl : Aᵀ *ᵥ l = z • l := (sub_eq_zero.mp <| by
      simpa [M, Matrix.transpose_sub, Matrix.transpose_smul, sub_mulVec, smul_mulVec]
        using hMTl).symm
    have hcr : c ⬝ᵥ r ≠ 0 := fun hcr0 ↦
      not_exists_right_eigenvector_mulVec_zero_of_isObservable hobs hr_ne hAr <| by
        ext i; simp [mulVec, replicateRow_apply, hcr0]
    have hlb : l ⬝ᵥ b ≠ 0 := fun hlb0 ↦
      not_exists_left_eigenvector_mulVec_zero_of_isControllable hctrl hl_ne hATl <| by
        ext i; rw [show ((replicateCol (Fin 1) b)ᵀ *ᵥ l) i = b ⬝ᵥ l by
          simp [mulVec, dotProduct, replicateCol_apply], dotProduct_comm, hlb0, Pi.zero_apply]
    have hdot : c ⬝ᵥ (M.adjugate *ᵥ b) = (c ⬝ᵥ r) * (l ⬝ᵥ b) := by
      rw [hadj]
      calc c ⬝ᵥ (vecMulVec r l *ᵥ b) = ∑ i : n, c i * (r i * (l ⬝ᵥ b)) :=
            Finset.sum_congr rfl fun i _ ↦ congrArg (c i * ·)
              (by simp [mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, mul_assoc])
        _ = (c ⬝ᵥ r) * (l ⬝ᵥ b) := by simp only [dotProduct, Finset.sum_mul, mul_assoc]
    exact hdot ▸ mul_ne_zero hcr hlb
  · exact Or.inl hz

/-- **Minimal SISO Transfer Coprimality over $\mathbb{R}$**: if $(A, b)$ is controllable and
$(A, c^\top)$ is observable over $\mathbb{R}$, then `A.charpoly` and `Matrix.sisoNumerPoly A b c`
are coprime in $\mathbb{R}[X]$. -/
theorem isCoprime_charpoly_sisoNumerPoly_real {A : Matrix n n ℝ} {b c : n → ℝ}
    (hctrl : IsControllable A (replicateCol (Fin 1) b))
    (hobs : IsObservable A (replicateRow (Fin 1) c)) :
    IsCoprime A.charpoly (sisoNumerPoly A b c) := by
  rw [← Polynomial.isCoprime_map (f := algebraMap ℝ ℂ), ← charpoly_map, ← sisoNumerPoly_map]
  have hB : (replicateCol (Fin 1) b).map (algebraMap ℝ ℂ) =
      replicateCol (Fin 1) (algebraMap ℝ ℂ ∘ b) := by ext i j; simp [replicateCol_apply]
  have hC : (replicateRow (Fin 1) c).map (algebraMap ℝ ℂ) =
      replicateRow (Fin 1) (algebraMap ℝ ℂ ∘ c) := by ext i j; simp [replicateRow_apply]
  exact isCoprime_charpoly_sisoNumerPoly_of_minimal
    (hB ▸ (Matrix.isControllable_map_iff (algebraMap ℝ ℂ) A (replicateCol (Fin 1) b)).mpr hctrl)
    (hC ▸ (Matrix.isObservable_map_iff (algebraMap ℝ ℂ) A (replicateRow (Fin 1) c)).mpr hobs)

/-- Degree bound for the SISO numerator polynomial over any commutative ring when the state index
type is nonempty: $\deg N_{A, b, c} < |n|$. -/
theorem natDegree_sisoNumerPoly_lt_card {R : Type*} [CommRing R] [Nonempty n]
    (A : Matrix n n R) (b c : n → R) :
    (sisoNumerPoly A b c).natDegree < Fintype.card n := by
  have hpos : 0 < Fintype.card n := Fintype.card_pos
  have hle : (sisoNumerPoly A b c).natDegree ≤ Fintype.card n - 1 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦
      coeff_sisoNumerPoly_eq_zero_of_card_le A b c (by omega)
  omega

/-- Over a nonempty state space, any minimal SISO triple $(A, b, c)$ over $\mathbb{R}$ has a
nonzero transfer numerator polynomial `Matrix.sisoNumerPoly A b c ≠ 0`. -/
theorem sisoNumerPoly_ne_zero_of_minimal [Nonempty n] {A : Matrix n n ℝ} {b c : n → ℝ}
    (hctrl : IsControllable A (replicateCol (Fin 1) b))
    (hobs : IsObservable A (replicateRow (Fin 1) c)) :
    sisoNumerPoly A b c ≠ 0 := fun h0 ↦ by
  have hcop := isCoprime_charpoly_sisoNumerPoly_real hctrl hobs
  rw [h0, isCoprime_zero_right] at hcop
  have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hcop
  rw [A.charpoly_natDegree_eq_dim] at hdeg
  exact Fintype.card_ne_zero hdeg

end MinimalSISOCoprimality

section PolynomialWronskianAndShift

/-- **Nonvanishing Polynomial Wronskian**: over a field of characteristic zero, if $D$ is monic,
$U \neq 0$, and $\deg U < \deg D$, then the Wronskian $D' U - D U'$ is nonzero. -/
theorem wronskian_ne_zero_of_isCoprime {K : Type*} [Field K] [CharZero K] {D U : K[X]}
    (hD : D.Monic) (hU : U ≠ 0) (hdeg : U.natDegree < D.natDegree) :
    Polynomial.derivative D * U - D * Polynomial.derivative U ≠ 0 := fun hW ↦ by
  have hd_ne : D.natDegree ≠ 0 := (Nat.zero_lt_of_lt hdeg).ne'
  have hdD_coeff : (Polynomial.derivative D).coeff (D.natDegree - 1) = (D.natDegree : K) := by
    rw [Polynomial.coeff_derivative, show D.natDegree - 1 + 1 = D.natDegree by omega,
      ← Polynomial.leadingCoeff, hD.leadingCoeff, one_mul]
    exact_mod_cast (by omega : D.natDegree - 1 + 1 = D.natDegree)
  have hdD_ne : Polynomial.derivative D ≠ 0 := fun h0 ↦ Nat.cast_ne_zero.mpr hd_ne
    (by rw [h0, Polynomial.coeff_zero] at hdD_coeff; exact hdD_coeff.symm)
  have hdD_deg : (Polynomial.derivative D).natDegree = D.natDegree - 1 :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (Nat.le_sub_one_of_lt (Polynomial.natDegree_derivative_lt hd_ne))
      (hdD_coeff ▸ Nat.cast_ne_zero.mpr hd_ne)
  by_cases hdU : Polynomial.derivative U = 0
  · rw [hdU, mul_zero, sub_zero] at hW; exact mul_ne_zero hdD_ne hU hW
  · have hu_ne : U.natDegree ≠ 0 := fun h0 ↦ hdU (Polynomial.derivative_of_natDegree_zero h0)
    have hdU_coeff : (Polynomial.derivative U).coeff (U.natDegree - 1) =
        U.leadingCoeff * (U.natDegree : K) := by
      rw [Polynomial.coeff_derivative, show U.natDegree - 1 + 1 = U.natDegree by omega,
        ← Polynomial.leadingCoeff]
      exact congrArg (U.leadingCoeff * ·)
        (by exact_mod_cast (by omega : U.natDegree - 1 + 1 = U.natDegree))
    have hdU_deg : (Polynomial.derivative U).natDegree = U.natDegree - 1 :=
      Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
        (Nat.le_sub_one_of_lt (Polynomial.natDegree_derivative_lt hu_ne))
        (hdU_coeff ▸ mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hU)
          (Nat.cast_ne_zero.mpr hu_ne))
    have hlead := congrArg Polynomial.leadingCoeff (sub_eq_zero.mp hW)
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, hD.leadingCoeff, one_mul,
      show (Polynomial.derivative D).leadingCoeff = (D.natDegree : K) by
        rw [Polynomial.leadingCoeff, hdD_deg, hdD_coeff],
      show (Polynomial.derivative U).leadingCoeff = U.leadingCoeff * (U.natDegree : K) by
        rw [Polynomial.leadingCoeff, hdU_deg, hdU_coeff],
      mul_comm (D.natDegree : K) U.leadingCoeff] at hlead
    exact absurd (Nat.cast_injective
      (mul_left_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hU) hlead)) (by omega)

/-- **Nonvanishing Shift-Determinant Polynomial**: over a field $K$ of characteristic zero, if
$D$ and $U$ are coprime, $D$ is monic, $U \neq 0$, $\deg U < \deg D$, and $d \neq 0$, then
$D(X) U(X + d) - D(X + d) U(X) \neq 0$. -/
theorem shift_det_poly_ne_zero_of_isCoprime {K : Type*} [Field K] [CharZero K] {D U : K[X]}
    {d : K} (hcop : IsCoprime D U) (hD : D.Monic) (hU : U ≠ 0)
    (hdeg : U.natDegree < D.natDegree) (hd : d ≠ 0) :
    D * U.comp (X + C d) - D.comp (X + C d) * U ≠ 0 := by
  classical
  intro hzero
  have heq : D * U.comp (X + C d) = D.comp (X + C d) * U := sub_eq_zero.mp hzero
  have hU_comp_ne : U.comp (X + C d) ≠ 0 := fun h0 ↦ hU <| by
    have hU0 : U = (U.comp (X + C d)).comp (X - C d) := by simp [Polynomial.comp_assoc]
    rwa [h0, Polynomial.zero_comp] at hU0
  obtain ⟨Q, hQ⟩ := hcop.dvd_of_dvd_mul_right ⟨U.comp (X + C d), heq.symm⟩
  have hXCd_deg : (X + C d).natDegree = 1 := Polynomial.natDegree_X_add_C d
  have hcomp_monic : (D.comp (X + C d)).Monic := by
    rw [Polynomial.Monic.def, Polynomial.leadingCoeff_comp (by rw [hXCd_deg]; norm_num),
      hD.leadingCoeff, (Polynomial.monic_X_add_C d).leadingCoeff, one_pow, mul_one]
  have hQ_ne : Q ≠ 0 := fun hQ0 ↦ mul_ne_zero hcomp_monic.ne_zero hU (by simp [hQ, hQ0])
  have hQ_deg : Q.natDegree = 0 := by
    have hmul_deg := congrArg Polynomial.natDegree (heq.trans (hQ ▸ mul_right_comm D Q U))
    rw [Polynomial.natDegree_mul hD.ne_zero hU_comp_ne,
      Polynomial.natDegree_mul (mul_ne_zero hD.ne_zero hU) hQ_ne,
      Polynomial.natDegree_mul hD.ne_zero hU, Polynomial.natDegree_comp, hXCd_deg, mul_one]
      at hmul_deg
    omega
  have hQ_monic : Q.Monic := by
    have hl := congrArg Polynomial.leadingCoeff hQ
    rwa [hcomp_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hD.leadingCoeff, one_mul, eq_comm]
      at hl
  have hD_shift : D.comp (X + C d) = D := by
    rw [hQ, Polynomial.eq_one_of_monic_natDegree_zero hQ_monic hQ_deg, mul_one]
  have heval : ∀ k : ℕ, D.eval ((k : K) * d) = D.eval 0 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := congrArg (Polynomial.eval ((k : K) * d)) hD_shift
      rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, ih] at hk
      simpa [Nat.cast_succ, add_mul, one_mul] using hk
  set P : K[X] := D - C (D.eval 0)
  have hP_ne : P ≠ 0 := fun hP0 ↦ by
    have hdeg0 : D.natDegree = 0 := by rw [sub_eq_zero.mp hP0, Polynomial.natDegree_C]
    omega
  let f : ℕ ↪ K := ⟨fun k ↦ (k : K) * d, fun _ _ h ↦ Nat.cast_injective (mul_right_cancel₀ hd h)⟩
  have hcard_le : ((Finset.range (P.natDegree + 1)).map f).card ≤ P.roots.toFinset.card :=
    Finset.card_le_card fun x hx ↦ by
      rcases Finset.mem_map.mp hx with ⟨k, _, rfl⟩
      refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr ?_)
      change P.eval ((k : K) * d) = 0
      rw [Polynomial.eval_sub, Polynomial.eval_C, heval k, sub_self]
  have hroots_le := (Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P)
  rw [Finset.card_map, Finset.card_range] at hcard_le; omega

end PolynomialWronskianAndShift

/-! ### Section 3: Real hyperplane avoidance and the Davison–Wang output-feedback theorem -/

section RealHyperplaneAvoidance

/-- **Real Avoidance of Complex Hyperplanes**: for any finite family $\{f_i\}_{i \in s}$ of nonzero
vectors in $\mathbb{C}^m$, there exists a real vector $v \in \mathbb{R}^m$ whose complexification
has nonzero dot product with every $f_i$ ($i \in s$). -/
theorem exists_real_forall_dotProduct_ne_zero {ι m : Type*} [Fintype m] (s : Finset ι)
    (f : ι → m → ℂ) (hf : ∀ i ∈ s, f i ≠ 0) :
    ∃ v : m → ℝ, ∀ i ∈ s, f i ⬝ᵥ (algebraMap ℝ ℂ ∘ v) ≠ 0 := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | cons a T haT ih =>
    obtain ⟨v, hv⟩ := ih (fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
    by_cases hva : f a ⬝ᵥ (algebraMap ℝ ℂ ∘ v) ≠ 0
    · exact ⟨v, fun i hi ↦ (Finset.mem_cons.mp hi).elim (· ▸ hva) (hv i)⟩
    · push Not at hva
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp (hf a (Finset.mem_cons_self a T))
      let w : m → ℝ := Pi.single j₀ 1
      have hwa : f a ⬝ᵥ (algebraMap ℝ ℂ ∘ w) ≠ 0 := by
        rw [dotProduct, Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [w, hj])
          (fun h ↦ absurd (Finset.mem_univ j₀) h)]
        simpa [w] using hj₀
      let bad : Finset ℝ := insert 0 (T.biUnion fun i ↦
        if f i ⬝ᵥ (algebraMap ℝ ℂ ∘ w) = 0 then ∅
        else { -((f i ⬝ᵥ (algebraMap ℝ ℂ ∘ v)) / (f i ⬝ᵥ (algebraMap ℝ ℂ ∘ w))).re })
      let t : ℝ := bad.max' ⟨0, Finset.mem_insert_self 0 _⟩ + 1
      have ht_not_mem : t ∉ bad := fun hmem ↦ by linarith [bad.le_max' t hmem]
      have ht_ne : t ≠ 0 := fun h0 ↦ ht_not_mem (h0 ▸ Finset.mem_insert_self 0 _)
      refine ⟨v + t • w, fun i hi ↦ ?_⟩
      have hlin : f i ⬝ᵥ (algebraMap ℝ ℂ ∘ (v + t • w)) =
          f i ⬝ᵥ (algebraMap ℝ ℂ ∘ v) + (t : ℂ) * (f i ⬝ᵥ (algebraMap ℝ ℂ ∘ w)) := by
        simp only [dotProduct, Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          map_add, map_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        refine congrArg (_ + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
        change f i k * ((t : ℂ) * (w k : ℂ)) = (t : ℂ) * (f i k * (w k : ℂ)); ring
      rw [hlin]
      rcases Finset.mem_cons.mp hi with rfl | hiT
      · rw [hva, zero_add]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht_ne) hwa
      · intro hzero
        by_cases hwi : f i ⬝ᵥ (algebraMap ℝ ℂ ∘ w) = 0
        · rw [hwi, mul_zero, add_zero] at hzero; exact hv i hiT hzero
        · have hre := congrArg Complex.re
            (eq_div_of_mul_eq hwi (eq_neg_of_add_eq_zero_right hzero))
          simp only [Complex.ofReal_re, neg_div, Complex.neg_re] at hre
          exact ht_not_mem <| Finset.mem_insert_of_mem <| Finset.mem_biUnion.mpr
            ⟨i, hiT, by rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hwi)]; simp [hre]⟩

end RealHyperplaneAvoidance

section FeedbackAndBlockHelpers
variable {R n m p : Type*} [CommRing R] [Fintype n] [DecidableEq n]

private lemma isControllable_conj {K n₁ n₂ m : Type*} [Field K] [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] [Fintype m] {A : Matrix n₁ n₁ K} {B : Matrix n₁ m K}
    (Q : Matrix n₁ n₂ K) (P : Matrix n₂ n₁ K) (hQP : Q * P = 1) (hPQ : P * Q = 1)
    (hctrl : IsControllable A B) :
    IsControllable (P * A * Q) (P * B) := by
  have hpow : ∀ k : ℕ, (P * A * Q) ^ k * (P * B) = P * (A ^ k * B) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      calc (P * A * Q) ^ (k + 1) * (P * B) = (P * A) * (Q * P) * (A ^ k * B) := by
            rw [pow_succ', Matrix.mul_assoc, ih]; simp [Matrix.mul_assoc]
        _ = P * (A ^ (k + 1) * B) := by
            rw [hQP, Matrix.mul_one, Matrix.mul_assoc, ← Matrix.mul_assoc A, ← pow_succ']
  rw [isControllable_iff, Submodule.eq_top_iff'] at hctrl ⊢; intro y
  obtain ⟨N, u, hu⟩ := mem_reachableSubmodule_iff_exists_control.mp (hctrl (Q *ᵥ y))
  rw [mem_reachableSubmodule_iff_exists_control]; refine ⟨N, u, ?_⟩
  rw [controlTrajectory_eq_pow_add_sum] at hu ⊢; simp only [mulVec_zero, zero_add] at hu ⊢
  have h1 := congrArg P.mulVecLin hu
  rw [map_sum, mulVecLin_apply, mulVec_mulVec, hPQ, one_mulVec] at h1; rw [← h1]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hpow, mulVecLin_apply, mulVec_mulVec]

private lemma isObservable_conj {K n₁ n₂ p : Type*} [Field K] [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] {A : Matrix n₁ n₁ K} {C : Matrix p n₁ K}
    (Q : Matrix n₁ n₂ K) (P : Matrix n₂ n₁ K) (hQP : Q * P = 1) (hPQ : P * Q = 1)
    (hobs : IsObservable A C) :
    IsObservable (P * A * Q) (C * Q) := by
  have hpow : ∀ k : ℕ, (C * Q) * (P * A * Q) ^ k = (C * A ^ k) * Q := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      calc (C * Q) * (P * A * Q) ^ (k + 1) = (C * A ^ k) * (Q * P) * A * Q := by
            rw [pow_succ, ← Matrix.mul_assoc, ih]; simp [Matrix.mul_assoc]
        _ = (C * A ^ (k + 1)) * Q := by
            rw [hQP, Matrix.mul_one, Matrix.mul_assoc C (A ^ k) A, ← pow_succ]
  rw [isObservable_iff_forall_eq_zero] at hobs ⊢; intro y hy
  have hQy : Q *ᵥ y = 0 := hobs (Q *ᵥ y) fun k ↦ by
    have hk := hy k; rwa [hpow k, ← mulVec_mulVec] at hk
  have h0 := congrArg (P *ᵥ ·) hQy; rwa [mulVec_mulVec, hPQ, one_mulVec, mulVec_zero] at h0

private lemma isControllable_fromBlocks_left {K n₀ n₁ m : Type*} [Field K] [Fintype n₀]
    [DecidableEq n₀] [Fintype n₁] [DecidableEq n₁] [Fintype m]
    {F₀ : Matrix n₀ n₀ K} {F₁ : Matrix n₁ n₁ K} {B₀ : Matrix n₀ m K} {B₁ : Matrix n₁ m K}
    (hctrl : IsControllable (fromBlocks F₀ 0 0 F₁)
      (Matrix.of fun i j ↦ Sum.elim (fun i₀ ↦ B₀ i₀ j) (fun i₁ ↦ B₁ i₁ j) i)) :
    IsControllable F₀ B₀ := by
  let B : Matrix (n₀ ⊕ n₁) m K :=
    Matrix.of fun i j ↦ Sum.elim (fun i₀ ↦ B₀ i₀ j) (fun i₁ ↦ B₁ i₁ j) i
  have hpow : ∀ k : ℕ, (fromBlocks F₀ 0 0 F₁) ^ k * B = Matrix.of (fun i j ↦
      Sum.elim (fun i₀ ↦ (F₀ ^ k * B₀) i₀ j) (fun i₁ ↦ (F₁ ^ k * B₁) i₁ j) i) := fun k ↦ by
    induction k with
    | zero => ext i j; rcases i with i₀ | i₁ <;> simp [B]
    | succ k ih =>
      rw [pow_succ', Matrix.mul_assoc, ih]; ext i j; rcases i with i₀ | i₁ <;>
      · simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
          pow_succ', Matrix.mul_apply, Fintype.sum_sum_type, of_apply, Sum.elim_inl, Sum.elim_inr,
          Matrix.zero_apply, zero_mul, add_zero, zero_add, Finset.sum_const_zero]
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
  rw [isControllable_iff, Submodule.eq_top_iff'] at hctrl ⊢; intro y₀
  obtain ⟨N, u, hu⟩ := mem_reachableSubmodule_iff_exists_control.mp (hctrl (Sum.elim y₀ 0))
  rw [mem_reachableSubmodule_iff_exists_control]; refine ⟨N, u, ?_⟩
  rw [controlTrajectory_eq_pow_add_sum] at hu ⊢; simp only [mulVec_zero, zero_add] at hu ⊢
  ext i₀; have hi := congrFun hu (Sum.inl i₀); simp only [Finset.sum_apply, Sum.elim_inl] at hi ⊢
  rw [← hi]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  change ((F₀ ^ (N - 1 - k) * B₀) *ᵥ u k) i₀ =
    (((fromBlocks F₀ 0 0 F₁ ^ (N - 1 - k) * B)) *ᵥ u k) (Sum.inl i₀)
  rw [hpow]; rfl

private lemma isObservable_fromBlocks_left {K n₀ n₁ p : Type*} [Field K] [Fintype n₀]
    [DecidableEq n₀] [Fintype n₁] [DecidableEq n₁]
    {F₀ : Matrix n₀ n₀ K} {F₁ : Matrix n₁ n₁ K} {C₀ : Matrix p n₀ K} {C₁ : Matrix p n₁ K}
    (hobs : IsObservable (fromBlocks F₀ 0 0 F₁) (Matrix.of fun i ↦ Sum.elim (C₀ i) (C₁ i))) :
    IsObservable F₀ C₀ := by
  let C : Matrix p (n₀ ⊕ n₁) K := Matrix.of fun i ↦ Sum.elim (C₀ i) (C₁ i)
  have hpow : ∀ k : ℕ, C * (fromBlocks F₀ 0 0 F₁) ^ k =
      Matrix.of (fun i ↦ Sum.elim ((C₀ * F₀ ^ k) i) ((C₁ * F₁ ^ k) i)) := fun k ↦ by
    induction k with
    | zero => ext i j; rcases j with j₀ | j₁ <;> simp [C]
    | succ k ih =>
      rw [pow_succ, ← Matrix.mul_assoc, ih]; ext i j; rcases j with j₀ | j₁ <;>
        simp [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
          Matrix.mul_apply, Fintype.sum_sum_type, pow_succ, ← Matrix.mul_assoc]
  rw [isObservable_iff_forall_eq_zero] at hobs ⊢; intro x₀ hx₀
  have hx := hobs (Sum.elim x₀ 0) fun k ↦ funext fun i ↦ by
    rw [hpow]; simpa [mulVec, dotProduct, Fintype.sum_sum_type] using congrFun (hx₀ k) i
  ext i₀; simpa using congrFun hx (Sum.inl i₀)

private lemma sisoNumerPoly_conj {K n₁ n₂ : Type*} [Field K] [Infinite K] [Fintype n₁]
    [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] (A : Matrix n₁ n₁ K) (b c : n₁ → K)
    (Q : Matrix n₁ n₂ K) (P : Matrix n₂ n₁ K) (hQP : Q * P = 1) (hPQ : P * Q = 1) :
    sisoNumerPoly (P * A * Q) (P *ᵥ b) (Qᵀ *ᵥ c) = sisoNumerPoly A b c := by
  have heq_card : Fintype.card n₁ = Fintype.card n₂ := by
    let eL : (n₂ → K) ≃ₗ[K] (n₁ → K) := LinearEquiv.ofLinearMap Q.mulVecLin P.mulVecLin
      (LinearMap.ext fun x ↦ by simp [mulVec_mulVec, hQP])
      (LinearMap.ext fun x ↦ by simp [mulVec_mulVec, hPQ])
    simpa [Module.finrank_fintype_fun_eq_card] using eL.finrank_eq.symm
  let e : n₁ ≃ n₂ := Fintype.equivOfCardEq heq_card
  let Q' : Matrix n₁ n₁ K := Q.submatrix id e
  let P' : Matrix n₁ n₁ K := P.submatrix e id
  have hP'Q' : P' * Q' = 1 := by
    have hsub := congrArg (fun M ↦ M.submatrix e e) hPQ
    ext i j; have hij := congrFun (congrFun hsub i) j
    simp only [submatrix_apply, Matrix.one_apply, e.apply_eq_iff_eq] at hij ⊢
    rw [← hij]; simp [P', Q', Matrix.mul_apply]
  have hdet1 : P'.det * Q'.det = 1 := by rw [← det_mul, hP'Q', det_one]
  have hunit : sisoNumerPoly (P' * A * Q') (P' *ᵥ b) (Q'ᵀ *ᵥ c) = sisoNumerPoly A b c := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ <| Set.infinite_univ.mono fun z _ ↦ ?_
    simp only [Set.mem_ofPred_eq, sisoNumerPoly_eval]
    have hshift : z • (1 : Matrix n₁ n₁ K) - P' * A * Q' =
        P' * (z • (1 : Matrix n₁ n₁ K) - A) * Q' := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hP'Q']
    rw [hshift, adjugate_mul_distrib, adjugate_mul_distrib]
    have hvec : (Q'.adjugate * ((z • (1 : Matrix n₁ n₁ K) - A).adjugate * P'.adjugate)) *ᵥ
        (P' *ᵥ b) = P'.det • (Q'.adjugate *ᵥ ((z • (1 : Matrix n₁ n₁ K) - A).adjugate *ᵥ b)) := by
      rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, P'.adjugate_mul, Matrix.mul_smul,
        Matrix.mul_one, Matrix.mul_smul, smul_mulVec, ← mulVec_mulVec]
    have hdotQ : (Q'ᵀ *ᵥ c) ⬝ᵥ (Q'.adjugate *ᵥ ((z • (1 : Matrix n₁ n₁ K) - A).adjugate *ᵥ b)) =
        c ⬝ᵥ ((Q' * Q'.adjugate) *ᵥ ((z • (1 : Matrix n₁ n₁ K) - A).adjugate *ᵥ b)) := by
      rw [← vecMul_transpose, dotProduct_mulVec, vecMul_vecMul, Matrix.transpose_transpose,
        ← dotProduct_mulVec]
    rw [hvec, dotProduct_smul, hdotQ, Q'.mul_adjugate, smul_mulVec, one_mulVec,
      dotProduct_smul, smul_smul, hdet1, one_smul]
  have hre : sisoNumerPoly (P * A * Q) (P *ᵥ b) (Qᵀ *ᵥ c) =
      sisoNumerPoly ((P' * A * Q').submatrix e.symm e.symm)
        ((P' *ᵥ b) ∘ e.symm) ((Q'ᵀ *ᵥ c) ∘ e.symm) := by
    congr 1
    · ext i j; simp [P', Q', Matrix.mul_apply]
    · ext i; simp [P', mulVec, dotProduct]
    · ext i; simp [Q', mulVec, dotProduct]
  rw [hre, ← hunit]
  refine Polynomial.eq_of_infinite_eval_eq _ _ <| Set.infinite_univ.mono fun z _ ↦ ?_
  simp only [Set.mem_ofPred_eq, sisoNumerPoly_eval]
  rw [show z • (1 : Matrix n₂ n₂ K) - (P' * A * Q').submatrix e.symm e.symm =
      (z • (1 : Matrix n₁ n₁ K) - P' * A * Q').submatrix e.symm e.symm by
    ext i j; simp [Matrix.one_apply, Equiv.eq_symm_apply], adjugate_submatrix_equiv_self]
  simp only [dotProduct, mulVec, submatrix_apply, Function.comp_apply]
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg ((Q'ᵀ *ᵥ c) (e.symm i) * ·) ?_
  rw [← e.symm.sum_comp]

private lemma sisoNumerPoly_fromBlocks_zero {K n₀ n₁ : Type*} [Field K] [Infinite K]
    [Fintype n₀] [DecidableEq n₀] [Fintype n₁] [DecidableEq n₁]
    (F₀ : Matrix n₀ n₀ K) (F₁ : Matrix n₁ n₁ K) (b₀ c₀ : n₀ → K) (b₁ c₁ : n₁ → K) :
    sisoNumerPoly (fromBlocks F₀ 0 0 F₁) (Sum.elim b₀ b₁) (Sum.elim c₀ c₁) =
      F₁.charpoly * sisoNumerPoly F₀ b₀ c₀ + F₀.charpoly * sisoNumerPoly F₁ b₁ c₁ := by
  classical
  let bad : Finset K := F₀.charpoly.roots.toFinset ∪ F₁.charpoly.roots.toFinset
  refine Polynomial.eq_of_infinite_eval_eq _ _ <|
    (Set.infinite_univ.sdiff bad.finite_toSet).mono fun z hz ↦ ?_
  set M₀ : Matrix n₀ n₀ K := z • (1 : Matrix n₀ n₀ K) - F₀
  set M₁ : Matrix n₁ n₁ K := z • (1 : Matrix n₁ n₁ K) - F₁
  have hdet₀ : M₀.det ≠ 0 := fun h0 ↦ hz.2 <| Finset.mem_union_left _ <|
    Multiset.mem_toFinset.mpr <| (Polynomial.mem_roots F₀.charpoly_monic.ne_zero).mpr <| by
      have hev := sisoDenomPoly_eval F₀ z; rwa [sisoDenomPoly_def, h0] at hev
  have hdet₁ : M₁.det ≠ 0 := fun h0 ↦ hz.2 <| Finset.mem_union_right _ <|
    Multiset.mem_toFinset.mpr <| (Polynomial.mem_roots F₁.charpoly_monic.ne_zero).mpr <| by
      have hev := sisoDenomPoly_eval F₁ z; rwa [sisoDenomPoly_def, h0] at hev
  have hreg : IsLeftRegular (fromBlocks M₀ 0 0 M₁).det := by
    rw [det_fromBlocks_zero₁₂]
    exact (isUnit_iff_ne_zero.mpr (mul_ne_zero hdet₀ hdet₁)).isRegular.left
  have hadj : (fromBlocks M₀ 0 0 M₁).adjugate =
      fromBlocks (M₁.det • M₀.adjugate) 0 0 (M₀.det • M₁.adjugate) := by
    refine (isRegular_of_isLeftRegular_det hreg).left ?_
    change fromBlocks M₀ 0 0 M₁ * (fromBlocks M₀ 0 0 M₁).adjugate =
      fromBlocks M₀ 0 0 M₁ * fromBlocks (M₁.det • M₀.adjugate) 0 0 (M₀.det • M₁.adjugate)
    rw [mul_adjugate, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_smul,
      mul_adjugate, smul_smul, det_fromBlocks_zero₁₂, mul_comm M₁.det M₀.det]
    ext i j; rcases i with i₀ | i₁ <;> rcases j with j₀ | j₁ <;> simp [Matrix.one_apply]
  have hshift : z • (1 : Matrix (n₀ ⊕ n₁) (n₀ ⊕ n₁) K) - fromBlocks F₀ 0 0 F₁ =
      fromBlocks M₀ 0 0 M₁ := by
    ext i j; rcases i with i₀ | i₁ <;> rcases j with j₀ | j₁ <;> simp [M₀, M₁, Matrix.one_apply]
  simp only [Set.mem_ofPred_eq, Polynomial.eval_add, Polynomial.eval_mul, sisoNumerPoly_eval,
    ← sisoDenomPoly_def, sisoDenomPoly_eval, hshift, hadj, dotProduct, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, mulVec, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, add_zero, zero_add,
    Finset.sum_const_zero, Matrix.smul_apply, smul_eq_mul]
  congr 1 <;>
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma sisoNumerPoly_nilpotent_shift {K n₀ : Type*} [Field K] [Infinite K]
    [Fintype n₀] [DecidableEq n₀] {N₀ : Matrix n₀ n₀ K}
    (hN : N₀ ^ Fintype.card n₀ = 0) (μ₀ : K) (b₀ c₀ : n₀ → K) :
    sisoNumerPoly (μ₀ • (1 : Matrix n₀ n₀ K) + N₀) b₀ c₀ =
      ∑ j ∈ Finset.range (Fintype.card n₀),
        Polynomial.C (c₀ ⬝ᵥ (N₀ ^ j *ᵥ b₀)) * (X - C μ₀) ^ (Fintype.card n₀ - 1 - j) := by
  set d₀ : ℕ := Fintype.card n₀
  have hchar : N₀.charpoly = X ^ d₀ := sub_eq_zero.mp
    (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent ⟨d₀, hN⟩).eq_zero
  refine Polynomial.eq_of_infinite_eval_eq _ _ <|
    (Set.infinite_univ.sdiff (Set.finite_singleton μ₀)).mono fun z hz ↦ ?_
  have hz_ne : z - μ₀ ≠ 0 := sub_ne_zero.mpr hz.2
  set w : K := z - μ₀; set M : Matrix n₀ n₀ K := w • (1 : Matrix n₀ n₀ K) - N₀
  have hshift : z • (1 : Matrix n₀ n₀ K) - (μ₀ • (1 : Matrix n₀ n₀ K) + N₀) = M := by
    ext i j; simp [M, w, sub_smul, sub_add_eq_sub_sub]
  have hdet : M.det = w ^ d₀ := by
    have hev := sisoDenomPoly_eval N₀ w
    rw [sisoDenomPoly_def, hchar, Polynomial.eval_pow, Polynomial.eval_X] at hev; exact hev.symm
  have hgeom : M * (∑ j ∈ Finset.range d₀, w ^ (d₀ - 1 - j) • N₀ ^ j) =
      w ^ d₀ • (1 : Matrix n₀ n₀ K) := by
    have hstep : ∀ k ≤ d₀, M * (∑ j ∈ Finset.range k, w ^ (d₀ - 1 - j) • N₀ ^ j) =
        w ^ d₀ • (1 : Matrix n₀ n₀ K) - w ^ (d₀ - k) • N₀ ^ k := fun k hk ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Matrix.mul_add, ih (Nat.le_of_succ_le hk)]
        have hterm : M * (w ^ (d₀ - 1 - k) • N₀ ^ k) =
            w ^ (d₀ - k) • N₀ ^ k - w ^ (d₀ - (k + 1)) • N₀ ^ (k + 1) := by
          dsimp only [M]; rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
            smul_smul, ← pow_succ', ← pow_succ' N₀, show d₀ - 1 - k + 1 = d₀ - k by omega,
            show d₀ - (k + 1) = d₀ - 1 - k by omega]
        rw [hterm]; abel
    simpa [hN] using hstep d₀ le_rfl
  have hreg : IsLeftRegular M.det :=
    (isUnit_iff_ne_zero.mpr (hdet ▸ pow_ne_zero d₀ hz_ne)).isRegular.left
  have hadj : M.adjugate = ∑ j ∈ Finset.range d₀, w ^ (d₀ - 1 - j) • N₀ ^ j :=
    (isRegular_of_isLeftRegular_det hreg).left (by
      change M * M.adjugate = M * ∑ j ∈ Finset.range d₀, w ^ (d₀ - 1 - j) • N₀ ^ j
      rw [mul_adjugate, hdet, hgeom])
  simp only [Set.mem_ofPred_eq, sisoNumerPoly_eval, hshift, hadj, sum_mulVec, dotProduct_sum,
    smul_mulVec, dotProduct_smul, smul_eq_mul]
  change (∑ j ∈ Finset.range d₀, w ^ (d₀ - 1 - j) * (c₀ ⬝ᵥ (N₀ ^ j *ᵥ b₀))) =
    (Polynomial.evalRingHom z)
      (∑ j ∈ Finset.range d₀, C (c₀ ⬝ᵥ (N₀ ^ j *ᵥ b₀)) * (X - C μ₀) ^ (d₀ - 1 - j))
  rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [w, mul_comm]

end FeedbackAndBlockHelpers

section DavisonWang
variable {n m p : Type*} [Fintype n] [DecidableEq n]

private lemma exists_coprime_monic_gcd_factorization {D U : ℂ[X]} {μ₀ : ℂ}
    (hD : D.Monic) (hU : U ≠ 0) (hdeg : U.natDegree < D.natDegree)
    (hmult : rootMultiplicity μ₀ U < rootMultiplicity μ₀ D) (hμ₀_two : 2 ≤ rootMultiplicity μ₀ D) :
    ∃ g D₁ U₁ : ℂ[X], g ≠ 0 ∧ D₁.Monic ∧ U₁ ≠ 0 ∧ IsCoprime D₁ U₁ ∧
      U₁.natDegree < D₁.natDegree ∧ D = g * D₁ ∧ U = g * U₁ ∧
      D.roots.toFinset.card < g.roots.toFinset.card + D₁.natDegree := by
  classical
  set g0 : ℂ[X] := GCDMonoid.gcd D U; have hg0_ne : g0 ≠ 0 := gcd_ne_zero_of_right hU
  set lc : ℂ := g0.leadingCoeff; have hlc_ne : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg0_ne
  set g : ℂ[X] := C lc⁻¹ * g0
  have hg_monic : g.Monic := by
    rw [Polynomial.Monic.def, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact inv_mul_cancel₀ hlc_ne
  have hg_ne : g ≠ 0 := hg_monic.ne_zero
  set D₁ : ℂ[X] := C lc * (D / g0); set U₁ : ℂ[X] := C lc * (U / g0)
  have hC_inv : C lc⁻¹ * C lc = (1 : ℂ[X]) := by rw [← C.map_mul, inv_mul_cancel₀ hlc_ne, C.map_one]
  have hD_fac : D = g * D₁ := by
    calc D = g0 * (D / g0) :=
          (EuclideanDomain.mul_div_cancel' hg0_ne (GCDMonoid.gcd_dvd_left D U)).symm
      _ = (C lc⁻¹ * C lc) * (g0 * (D / g0)) := by rw [hC_inv, one_mul]
      _ = g * D₁ := by dsimp only [g, D₁]; ring
  have hU_fac : U = g * U₁ := by
    calc U = g0 * (U / g0) :=
          (EuclideanDomain.mul_div_cancel' hg0_ne (GCDMonoid.gcd_dvd_right D U)).symm
      _ = (C lc⁻¹ * C lc) * (g0 * (U / g0)) := by rw [hC_inv, one_mul]
      _ = g * U₁ := by dsimp only [g, U₁]; ring
  have hD₁_monic : D₁.Monic := by
    have h1 : (g * D₁).leadingCoeff = 1 := hD_fac ▸ hD.leadingCoeff
    rwa [Polynomial.leadingCoeff_mul, hg_monic.leadingCoeff, one_mul] at h1
  have hU₁_ne : U₁ ≠ 0 := fun h0 ↦ hU (by simp [hU_fac, h0])
  have hcop₁ : IsCoprime D₁ U₁ := by
    have hu : IsUnit (C lc : ℂ[X]) := (isUnit_iff_ne_zero.mpr hlc_ne).map C
    exact (isCoprime_mul_unit_left_left hu _ _).mpr
      ((isCoprime_mul_unit_left_right hu _ _).mpr (isCoprime_div_gcd_div_gcd (p := D) hU))
  have hdeg₁ : U₁.natDegree < D₁.natDegree := by
    have hdD := hD_fac ▸ Polynomial.natDegree_mul hg_ne hD₁_monic.ne_zero
    have hdU := hU_fac ▸ Polynomial.natDegree_mul hg_ne hU₁_ne; omega
  have hrmD : rootMultiplicity μ₀ D = rootMultiplicity μ₀ g + rootMultiplicity μ₀ D₁ := by
    rw [hD_fac, Polynomial.rootMultiplicity_mul (mul_ne_zero hg_ne hD₁_monic.ne_zero)]
  have hrmU : rootMultiplicity μ₀ U = rootMultiplicity μ₀ g + rootMultiplicity μ₀ U₁ := by
    rw [hU_fac, Polynomial.rootMultiplicity_mul (mul_ne_zero hg_ne hU₁_ne)]
  have hD₁_pos : 0 < rootMultiplicity μ₀ D₁ := by omega
  have hroots_D : D.roots.toFinset = g.roots.toFinset ∪ D₁.roots.toFinset := by
    rw [hD_fac, Polynomial.roots_mul (mul_ne_zero hg_ne hD₁_monic.ne_zero), Multiset.toFinset_add]
  have hcard_D₁_le : D₁.roots.toFinset.card ≤ D₁.natDegree :=
    (Multiset.toFinset_card_le D₁.roots).trans (Polynomial.card_roots' D₁)
  refine ⟨g, D₁, U₁, hg_ne, hD₁_monic, hU₁_ne, hcop₁, hdeg₁, hD_fac, hU_fac, ?_⟩
  by_cases hμg : μ₀ ∈ g.roots.toFinset
  · have hμD₁ : μ₀ ∈ D₁.roots.toFinset := Multiset.mem_toFinset.mpr <|
      (Polynomial.mem_roots hD₁_monic.ne_zero).mpr <|
        (Polynomial.rootMultiplicity_pos hD₁_monic.ne_zero).mp hD₁_pos
    have hinter : 1 ≤ (g.roots.toFinset ∩ D₁.roots.toFinset).card :=
      Finset.one_le_card.mpr ⟨μ₀, Finset.mem_inter.mpr ⟨hμg, hμD₁⟩⟩
    have hunion := Finset.card_union_add_card_inter g.roots.toFinset D₁.roots.toFinset
    rw [hroots_D]; omega
  · have hrg0 : rootMultiplicity μ₀ g = 0 := by
      by_contra hne; exact hμg <| Multiset.mem_toFinset.mpr <| (Polynomial.mem_roots hg_ne).mpr <|
        (Polynomial.rootMultiplicity_pos hg_ne).mp (Nat.pos_of_ne_zero hne)
    have hnot_nodup : ¬ D₁.roots.Nodup := fun hnd ↦ by
      have hle1 := Multiset.nodup_iff_count_le_one.mp hnd μ₀; rw [Polynomial.count_roots] at hle1
      omega
    have hcard_roots : D₁.roots.card = D₁.natDegree :=
      (IsAlgClosed.splits D₁).natDegree_eq_card_roots.symm
    have hne : D₁.roots.toFinset.card ≠ D₁.roots.card := fun heq ↦
      hnot_nodup (Multiset.toFinset_card_eq_card_iff_nodup.mp heq)
    have hle := Multiset.toFinset_card_le D₁.roots
    have hunion := Finset.card_union_le g.roots.toFinset D₁.roots.toFinset
    rw [hroots_D]; omega

private lemma exists_real_gain_increase_distinct_roots {D U : ℂ[X]} {μ₀ : ℂ}
    (hD : D.Monic) (hU : U ≠ 0) (hdeg : U.natDegree < D.natDegree)
    (hmult : rootMultiplicity μ₀ U < rootMultiplicity μ₀ D) (hμ₀_two : 2 ≤ rootMultiplicity μ₀ D) :
    ∃ α : ℝ, D.roots.toFinset.card < (D - C (α : ℂ) * U).roots.toFinset.card := by
  classical
  obtain ⟨g, D₁, U₁, hg_ne, hD₁_monic, hU₁_ne, hcop₁, hdeg₁, hD_fac, hU_fac, hstrict_bound⟩ :=
    exists_coprime_monic_gcd_factorization hD hU hdeg hmult hμ₀_two
  set W : ℂ[X] := Polynomial.derivative D₁ * U₁ - D₁ * Polynomial.derivative U₁
  have hW_ne : W ≠ 0 := wronskian_ne_zero_of_isCoprime hD₁_monic hU₁_ne hdeg₁
  set Z : Finset ℂ := W.roots.toFinset ∪ g.roots.toFinset
  let bad : Finset ℝ := insert 0 (Z.image fun z ↦ (D₁.eval z / U₁.eval z).re)
  let α : ℝ := bad.max' ⟨0, Finset.mem_insert_self 0 _⟩ + 1
  have hα_not_mem : α ∉ bad := fun hmem ↦ by linarith [bad.le_max' α hmem]
  set Q : ℂ[X] := D₁ - C (α : ℂ) * U₁ with hQ_def
  have hdeg_lt : (C (α : ℂ) * U₁).degree < D₁.degree :=
    Polynomial.degree_lt_degree ((Polynomial.natDegree_C_mul_le (α : ℂ) U₁).trans_lt hdeg₁)
  have hQ_monic : Q.Monic := Polynomial.Monic.sub_of_left hD₁_monic hdeg_lt
  have hQ_deg : Q.natDegree = D₁.natDegree :=
    Polynomial.natDegree_sub_eq_left_of_natDegree_lt <|
      (Polynomial.natDegree_C_mul_le (α : ℂ) U₁).trans_lt hdeg₁
  have hα_avoid : ∀ z ∈ Z, Q.eval z ≠ 0 := fun z hz hQz ↦ by
    have hev : D₁.eval z - (α : ℂ) * U₁.eval z = 0 := by simpa [Q] using hQz
    have hUz : U₁.eval z ≠ 0 := fun hUz0 ↦ by
      have hDz : D₁.eval z = 0 := by simpa [hUz0] using hev
      obtain ⟨u, v, huv⟩ := hcop₁
      have h1 := congrArg (Polynomial.eval z) huv; simp [hDz, hUz0] at h1
    have hre := congrArg Complex.re ((eq_div_iff hUz).mpr (sub_eq_zero.mp hev).symm)
    rw [Complex.ofReal_re] at hre
    exact hα_not_mem <| Finset.mem_insert_of_mem <| Finset.mem_image.mpr ⟨z, hz, hre.symm⟩
  have hQ_nodup : Q.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]; intro z; rw [Polynomial.count_roots]; by_contra hgt
    have hz_root : Q.IsRoot z := (Polynomial.rootMultiplicity_pos hQ_monic.ne_zero).mp (by omega)
    have hderiv_pos : 0 < rootMultiplicity z (Polynomial.derivative Q) := by
      have h := Polynomial.derivative_rootMultiplicity_of_root hz_root; omega
    have hdQ_ne : Polynomial.derivative Q ≠ 0 := fun h0 ↦ by
      rw [h0, Polynomial.rootMultiplicity_zero] at hderiv_pos; omega
    have hdQ_root : (Polynomial.derivative Q).eval z = 0 :=
      (Polynomial.rootMultiplicity_pos hdQ_ne).mp hderiv_pos
    have hdQ_eq : Polynomial.derivative Q =
        Polynomial.derivative D₁ - C (α : ℂ) * Polynomial.derivative U₁ := by
      rw [hQ_def, map_sub, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
    have hW_id : W = Polynomial.derivative Q * U₁ - Q * Polynomial.derivative U₁ := by
      rw [hdQ_eq, hQ_def]; dsimp only [W]; ring
    have hWz : W.eval z = 0 := by rw [hW_id]; simp [show Q.eval z = 0 from hz_root, hdQ_root]
    exact hα_avoid z (Finset.mem_union_left _
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hW_ne).mpr hWz))) hz_root
  have hQ_card : Q.roots.toFinset.card = D₁.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hQ_nodup,
      ← (IsAlgClosed.splits Q).natDegree_eq_card_roots, hQ_deg]
  have hdisj : Disjoint g.roots.toFinset Q.roots.toFinset :=
    Finset.disjoint_left.mpr fun z hzg hzQ ↦ hα_avoid z (Finset.mem_union_right _ hzg)
      ((Polynomial.mem_roots hQ_monic.ne_zero).mp (Multiset.mem_toFinset.mp hzQ))
  refine ⟨α, ?_⟩
  rw [show D - C (α : ℂ) * U = g * Q by rw [hD_fac, hU_fac, hQ_def]; ring,
    Polynomial.roots_mul (mul_ne_zero hg_ne hQ_monic.ne_zero), Multiset.toFinset_add,
    Finset.card_union_of_disjoint hdisj, hQ_card]
  exact hstrict_bound

private lemma exists_markov_ne_zero_of_minimal_nilpotent [Fintype m] {d₀ : ℕ} (hd₀ : 0 < d₀)
    {F₀ : Matrix (Fin d₀) (Fin d₀) ℂ} {B₀ : Matrix (Fin d₀) m ℂ} {C₀ : Matrix p (Fin d₀) ℂ}
    (μ₀ : ℂ) (hN : (F₀ - μ₀ • (1 : Matrix (Fin d₀) (Fin d₀) ℂ)) ^ d₀ = 0)
    (hctrl₀ : IsControllable F₀ B₀) (hobs₀ : IsObservable F₀ C₀) :
    ∃ j < d₀, C₀ * (F₀ - μ₀ • (1 : Matrix (Fin d₀) (Fin d₀) ℂ)) ^ j * B₀ ≠ 0 := by
  set N₀ : Matrix (Fin d₀) (Fin d₀) ℂ := F₀ - μ₀ • (1 : Matrix (Fin d₀) (Fin d₀) ℂ)
  have hctrlN : reachableSubmodule N₀ B₀ = ⊤ := by
    rw [eq_top_iff, ← hctrl₀, reachableSubmodule_def]; refine iSup_le fun k ↦ ?_
    induction k with
    | zero => rintro y ⟨v, rfl⟩; simpa using mulVec_mem_reachableSubmodule N₀ B₀ v
    | succ k ih =>
      rintro y ⟨v, rfl⟩
      have hexp : (F₀ ^ (k + 1) * B₀) *ᵥ v =
          N₀ *ᵥ ((F₀ ^ k * B₀) *ᵥ v) + μ₀ • ((F₀ ^ k * B₀) *ᵥ v) := by
        calc (F₀ ^ (k + 1) * B₀) *ᵥ v = F₀ *ᵥ ((F₀ ^ k * B₀) *ᵥ v) := by
              rw [pow_succ', Matrix.mul_assoc, mulVec_mulVec]
          _ = (N₀ + μ₀ • (1 : Matrix (Fin d₀) (Fin d₀) ℂ)) *ᵥ ((F₀ ^ k * B₀) *ᵥ v) := by
              rw [show F₀ = N₀ + μ₀ • (1 : Matrix (Fin d₀) (Fin d₀) ℂ) by simp [N₀]]
          _ = N₀ *ᵥ ((F₀ ^ k * B₀) *ᵥ v) + μ₀ • ((F₀ ^ k * B₀) *ᵥ v) := by
              rw [add_mulVec, smul_mulVec, one_mulVec]
      change (F₀ ^ (k + 1) * B₀) *ᵥ v ∈ reachableSubmodule N₀ B₀
      rw [hexp]; have hmem := ih ⟨v, rfl⟩
      exact add_mem (map_mulVecLin_reachableSubmodule_le N₀ B₀ ⟨_, hmem, rfl⟩)
        (Submodule.smul_mem _ μ₀ hmem)
  have hobsN : unobservableSubmodule N₀ C₀ = ⊥ := by
    rw [← isObservable_iff, isObservable_iff_forall_eq_zero]
    rw [isObservable_iff_forall_eq_zero] at hobs₀; intro x hx
    have hall : ∀ s r : ℕ, (C₀ * F₀ ^ s) *ᵥ (N₀ ^ r *ᵥ x) = 0 := fun s ↦ by
      induction s with
      | zero => intro r; simpa [Matrix.one_mul, mulVec_mulVec] using hx r
      | succ s ihs =>
        intro r
        have hv : F₀ *ᵥ (N₀ ^ r *ᵥ x) = N₀ ^ (r + 1) *ᵥ x + μ₀ • (N₀ ^ r *ᵥ x) := by
          rw [show F₀ = N₀ + μ₀ • (1 : Matrix (Fin d₀) (Fin d₀) ℂ) by simp [N₀],
            add_mulVec, smul_mulVec, one_mulVec, pow_succ', ← mulVec_mulVec]
        rw [pow_succ, ← Matrix.mul_assoc, ← mulVec_mulVec, hv, mulVec_add, mulVec_smul,
          ihs (r + 1), ihs r, smul_zero, add_zero]
    exact hobs₀ x fun k ↦ by simpa using hall k 0
  by_contra hall; push Not at hall
  have hCNB : ∀ k : ℕ, C₀ * N₀ ^ k * B₀ = 0 := fun k ↦ by
    by_cases hk : k < d₀
    · exact hall k hk
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hk)
      rw [pow_add, hN, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mul]
  have hle : reachableSubmodule N₀ B₀ ≤ unobservableSubmodule N₀ C₀ := by
    rw [reachableSubmodule_def]; refine iSup_le fun k ↦ ?_; rintro y ⟨v, rfl⟩
    rw [mem_unobservableSubmodule_iff]; intro r
    change (C₀ * N₀ ^ r) *ᵥ ((N₀ ^ k * B₀) *ᵥ v) = 0
    rw [mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_assoc C₀, ← pow_add, hCNB, zero_mulVec]
  rw [hctrlN, hobsN] at hle
  let i₀ : Fin d₀ := ⟨0, hd₀⟩
  have h0 : Pi.single i₀ (1 : ℂ) = 0 := (Submodule.mem_bot ℂ).mp (hle Submodule.mem_top)
  exact (one_ne_zero (α := ℂ)) (by simpa using congrFun h0 i₀)

private lemma exists_fitting_block_decomp (F_C : Matrix n n ℂ) (μ₀ : ℂ) :
    ∃ (d₀ d₁ : ℕ) (Q : Matrix n (Fin d₀ ⊕ Fin d₁) ℂ) (P : Matrix (Fin d₀ ⊕ Fin d₁) n ℂ)
      (F₀ : Matrix (Fin d₀) (Fin d₀) ℂ) (F₁ : Matrix (Fin d₁) (Fin d₁) ℂ),
      d₀ = rootMultiplicity μ₀ F_C.charpoly ∧ Q * P = 1 ∧ P * Q = 1 ∧
      P * F_C * Q = fromBlocks F₀ 0 0 F₁ ∧
      (F₀ - μ₀ • (1 : Matrix (Fin d₀) (Fin d₀) ℂ)) ^ d₀ = 0 ∧
      F₀.charpoly = (X - Polynomial.C μ₀) ^ d₀ ∧ F₁.charpoly.eval μ₀ ≠ 0 := by
  let ψ : Module.End ℂ (n → ℂ) := F_C.mulVecLin
  let φ : Module.End ℂ (n → ℂ) := ψ - μ₀ • (1 : Module.End ℂ (n → ℂ))
  set V₀ : Submodule ℂ (n → ℂ) := Module.End.maxGenEigenspace ψ μ₀ with hV₀_def
  have hV₀_ker : V₀ = ⨆ k : ℕ, LinearMap.ker (φ ^ k) := by
    rw [hV₀_def, Module.End.maxGenEigenspace_eq_maxGenEigenspace_zero,
      ← Module.End.iSup_genEigenspace_eq]
    exact iSup_congr fun k ↦ by simp [Module.End.genEigenspace_nat, φ]
  let V₁ : Submodule ℂ (n → ℂ) := ⨅ k : ℕ, LinearMap.range (φ ^ k)
  have hVW : IsCompl V₀ V₁ := hV₀_ker ▸ LinearMap.isCompl_iSup_ker_pow_iInf_range_pow φ
  have hφV₀ : ∀ x ∈ V₀, φ x ∈ V₀ := by
    simp only [V₀, Module.End.mem_maxGenEigenspace, forall_exists_index]; intro x k hx
    exact ⟨k, by rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp, hx, map_zero]⟩
  have hφV₁ : ∀ x ∈ V₁, φ x ∈ V₁ := fun x hx ↦ by
    rw [Submodule.mem_iInf] at hx ⊢; intro k; obtain ⟨y, rfl⟩ := hx k
    refine ⟨φ y, ?_⟩; change (φ ^ k) (φ y) = φ ((φ ^ k) y)
    rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp]
  have hFV₀ : ∀ x ∈ V₀, ψ x ∈ V₀ := fun x hx ↦ by
    rw [show ψ x = φ x + μ₀ • x by simp [φ]]; exact add_mem (hφV₀ x hx) (Submodule.smul_mem _ μ₀ hx)
  have hFV₁ : ∀ x ∈ V₁, ψ x ∈ V₁ := fun x hx ↦ by
    rw [show ψ x = φ x + μ₀ • x by simp [φ]]; exact add_mem (hφV₁ x hx) (Submodule.smul_mem _ μ₀ hx)
  set d₀ : ℕ := Module.finrank ℂ V₀; set d₁ : ℕ := Module.finrank ℂ V₁
  have hd₀_rm : d₀ = rootMultiplicity μ₀ F_C.charpoly := by
    dsimp only [d₀, V₀, ψ]; rw [LinearMap.finrank_maxGenEigenspace_eq, Matrix.charpoly_mulVecLin]
  let b₀ : Module.Basis (Fin d₀) ℂ V₀ := Module.finBasis ℂ V₀
  let b₁ : Module.Basis (Fin d₁) ℂ V₁ := Module.finBasis ℂ V₁
  let e_compl : (V₀ × V₁) ≃ₗ[ℂ] (n → ℂ) := Submodule.prodEquivOfIsCompl V₀ V₁ hVW
  let b : Module.Basis (Fin d₀ ⊕ Fin d₁) ℂ (n → ℂ) := (b₀.prod b₁).map e_compl
  let b_std : Module.Basis n ℂ (n → ℂ) := Pi.basisFun ℂ n
  let Q : Matrix n (Fin d₀ ⊕ Fin d₁) ℂ := b_std.toMatrix b
  let P : Matrix (Fin d₀ ⊕ Fin d₁) n ℂ := b.toMatrix b_std
  let f₀ : Module.End ℂ V₀ := ψ.restrict hFV₀; let f₁ : Module.End ℂ V₁ := ψ.restrict hFV₁
  let F₀ : Matrix (Fin d₀) (Fin d₀) ℂ := LinearMap.toMatrix b₀ b₀ f₀
  let F₁ : Matrix (Fin d₁) (Fin d₁) ℂ := LinearMap.toMatrix b₁ b₁ f₁
  have hPFQ : P * F_C * Q = fromBlocks F₀ 0 0 F₁ := by
    have hψ : ψ = e_compl.conj (f₀.prodMap f₁) := b.ext fun j ↦ by
      rcases j with j₀ | j₁ <;> simp [LinearEquiv.conj_apply, b, e_compl, f₀, f₁]
    have hstd : LinearMap.toMatrix b_std b_std ψ = F_C := by ext i j; simp [b_std, ψ]
    calc P * F_C * Q = b.toMatrix b_std * LinearMap.toMatrix b_std b_std ψ * b_std.toMatrix b := by
          rw [hstd]
      _ = LinearMap.toMatrix b b ψ :=
          basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b b_std b b_std ψ
      _ = LinearMap.toMatrix (b₀.prod b₁) (b₀.prod b₁) (f₀.prodMap f₁) := by
          rw [hψ]; ext i j; simp [b, LinearMap.toMatrix_apply, LinearEquiv.conj_apply]
      _ = fromBlocks F₀ 0 0 F₁ := LinearMap.toMatrix_prodMap b₀ b₁ b₀ b₁ f₀ f₁
  set N₀ : Matrix (Fin d₀) (Fin d₀) ℂ := F₀ - μ₀ • (1 : Matrix (Fin d₀) (Fin d₀) ℂ)
  let φ₀ : Module.End ℂ V₀ := f₀ - μ₀ • (1 : Module.End ℂ V₀)
  have hN₀_mat : LinearMap.toMatrix b₀ b₀ φ₀ = N₀ := by
    change LinearMap.toMatrixAlgEquiv b₀ φ₀ = N₀; rw [map_sub, map_smul, map_one]; rfl
  have hφ₀_coe : ∀ z : V₀, (φ₀ z).val = φ z.val := fun z ↦ by simp [φ₀, f₀, φ]
  have hN₀_char : N₀.charpoly = X ^ d₀ := by
    rw [← hN₀_mat, LinearMap.charpoly_toMatrix]
    refine (LinearMap.charpoly_eq_X_pow_iff φ₀).mpr fun x ↦ ?_
    obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace ψ μ₀ x.val).mp x.property
    refine ⟨k, Subtype.ext ?_⟩; rw [ZeroMemClass.coe_zero]; refine Eq.trans ?_ hk
    clear hk; induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      exact (hφ₀_coe _).trans (congrArg φ ih)
  have hN₀_pow : N₀ ^ d₀ = 0 := by
    have hch := Matrix.aeval_self_charpoly N₀; rwa [hN₀_char, map_pow, aeval_X] at hch
  have hF₀_char : F₀.charpoly = (X - Polynomial.C μ₀) ^ d₀ := by
    have hF₀_eq : N₀ - scalar (Fin d₀) (-μ₀) = F₀ := by
      ext i j; by_cases h : i = j <;> simp [N₀, h]
    rw [← hF₀_eq, Matrix.charpoly_sub_scalar, hN₀_char, Polynomial.pow_comp, Polynomial.X_comp]
    simp [sub_eq_add_neg]
  let φ₁ : Module.End ℂ V₁ := f₁ - μ₀ • (1 : Module.End ℂ V₁)
  have hF₁_eval : F₁.charpoly.eval μ₀ ≠ 0 := by
    have hmat₁ : LinearMap.toMatrix b₁ b₁ φ₁ = F₁ - scalar (Fin d₁) μ₀ := by
      change LinearMap.toMatrixAlgEquiv b₁ φ₁ = _; rw [map_sub, map_smul, map_one]
      ext i j; by_cases h : i = j <;> simp [F₁, h] <;> rfl
    have hcc : Polynomial.constantCoeff φ₁.charpoly ≠ 0 :=
      ((LinearMap.not_hasEigenvalue_zero_tfae φ₁).out 3 6).mpr fun x hx ↦ Subtype.ext <| by
        have hφx : φ x.val = 0 := by simpa [φ₁, f₁, φ] using congrArg Subtype.val hx
        have hx0 : x.val ∈ V₀ ⊓ V₁ := ⟨(Module.End.mem_maxGenEigenspace ψ μ₀ x.val).mpr
          ⟨1, by rw [pow_one]; exact hφx⟩, x.property⟩
        rw [hVW.inf_eq_bot, Submodule.mem_bot] at hx0; exact hx0
    rw [← LinearMap.charpoly_toMatrix φ₁ b₁, hmat₁, Matrix.charpoly_sub_scalar,
      Polynomial.constantCoeff_apply, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add] at hcc
    exact hcc
  exact ⟨d₀, d₁, Q, P, F₀, F₁, hd₀_rm, Module.Basis.toMatrix_mul_toMatrix_flip b_std b,
    Module.Basis.toMatrix_mul_toMatrix_flip b b_std, hPFQ, hN₀_pow, hF₀_char, hF₁_eval⟩

private lemma exists_siso_factor_of_nilpotent_shift {d₀ : ℕ}
    {N₀ : Matrix (Fin d₀) (Fin d₀) ℂ} (hN₀ : N₀ ^ d₀ = 0) (μ₀ : ℂ) (b₀ c₀ : Fin d₀ → ℂ)
    {j₀ : ℕ} (hj₀_lt : j₀ < d₀) (hj₀_ne : c₀ ⬝ᵥ (N₀ ^ j₀ *ᵥ b₀) ≠ 0)
    (hj₀_max : ∀ j < d₀, j₀ < j → c₀ ⬝ᵥ (N₀ ^ j *ᵥ b₀) = 0) :
    ∃ R₀ : ℂ[X],
      sisoNumerPoly (μ₀ • (1 : Matrix (Fin d₀) (Fin d₀) ℂ) + N₀) b₀ c₀ =
        (X - Polynomial.C μ₀) ^ (d₀ - 1 - j₀) * R₀ ∧ R₀.eval μ₀ ≠ 0 := by
  have hsiso₀ := sisoNumerPoly_nilpotent_shift (by simpa using hN₀) μ₀ b₀ c₀
  rw [Fintype.card_fin] at hsiso₀
  have hsplit : ∑ j ∈ Finset.range d₀,
      Polynomial.C (c₀ ⬝ᵥ (N₀ ^ j *ᵥ b₀)) * (X - Polynomial.C μ₀) ^ (d₀ - 1 - j) =
      ∑ j ∈ Finset.range (j₀ + 1),
        Polynomial.C (c₀ ⬝ᵥ (N₀ ^ j *ᵥ b₀)) * (X - Polynomial.C μ₀) ^ (d₀ - 1 - j) := by
    symm; refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj₁ hj₂ ↦ ?_
    have hj_gt : j₀ < j := by simp only [Finset.mem_range, not_lt] at hj₂; omega
    simp [hj₀_max j (Finset.mem_range.mp hj₁) hj_gt]
  let R₀ : ℂ[X] := ∑ j ∈ Finset.range (j₀ + 1),
    Polynomial.C (c₀ ⬝ᵥ (N₀ ^ j *ᵥ b₀)) * (X - Polynomial.C μ₀) ^ (j₀ - j)
  refine ⟨R₀, ?_, ?_⟩
  · rw [hsiso₀, hsplit, Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ j₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← mul_assoc, mul_comm ((X - Polynomial.C μ₀) ^ (d₀ - 1 - j₀)), mul_assoc, ← pow_add,
      show d₀ - 1 - j₀ + (j₀ - j) = d₀ - 1 - j by omega]
  · dsimp only [R₀]; rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
      Polynomial.eval_add, Polynomial.eval_C]
    have hzero_prev : (∑ x ∈ Finset.range j₀,
        Polynomial.C (c₀ ⬝ᵥ (N₀ ^ x *ᵥ b₀)) * (X - Polynomial.C μ₀) ^ (j₀ - x)).eval μ₀ = 0 := by
      change (Polynomial.evalRingHom μ₀) _ = 0; rw [map_sum]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx_lt : x < j₀ := Finset.mem_range.mp hx; simp [zero_pow (by omega : j₀ - x ≠ 0)]
    rwa [hzero_prev, zero_add]

private lemma exists_rank_one_step_of_multiple_root [Fintype m] [Fintype p]
    {F : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    (hctrl : IsControllable F B) (hobs : IsObservable F C) {μ₀ : ℂ}
    (hμ₀ : 2 ≤ rootMultiplicity μ₀ (F.charpoly.map (algebraMap ℝ ℂ))) :
    ∃ (v : m → ℝ) (w : p → ℝ) (α : ℝ),
      (F.charpoly.map (algebraMap ℝ ℂ)).roots.toFinset.card <
        ((F + B * (α • vecMulVec v w) * C).charpoly.map (algebraMap ℝ ℂ)).roots.toFinset.card := by
  classical
  set F_C : Matrix n n ℂ := F.map (algebraMap ℝ ℂ); set B_C : Matrix n m ℂ := B.map (algebraMap ℝ ℂ)
  set C_C : Matrix p n ℂ := C.map (algebraMap ℝ ℂ)
  have hD_eq : F.charpoly.map (algebraMap ℝ ℂ) = F_C.charpoly := (charpoly_map F _).symm
  set D_C : ℂ[X] := F_C.charpoly; have hμ₀_D : 2 ≤ rootMultiplicity μ₀ D_C := hD_eq ▸ hμ₀
  obtain ⟨d₀, d₁, Q, P, F₀, F₁, hd₀_rm, hQP, hPQ, hPFQ, hN₀_pow, hF₀_char, hF₁_eval⟩ :=
    exists_fitting_block_decomp F_C μ₀
  have hd₀_two : 2 ≤ d₀ := hd₀_rm ▸ hμ₀_D; have hd₀_pos : 0 < d₀ := by omega
  set N₀ : Matrix (Fin d₀) (Fin d₀) ℂ := F₀ - μ₀ • (1 : Matrix (Fin d₀) (Fin d₀) ℂ)
  let B₀ : Matrix (Fin d₀) m ℂ := Matrix.of fun i₀ j ↦ (P * B_C) (Sum.inl i₀) j
  let B₁ : Matrix (Fin d₁) m ℂ := Matrix.of fun i₁ j ↦ (P * B_C) (Sum.inr i₁) j
  let C₀ : Matrix p (Fin d₀) ℂ := Matrix.of fun i j₀ ↦ (C_C * Q) i (Sum.inl j₀)
  let C₁ : Matrix p (Fin d₁) ℂ := Matrix.of fun i j₁ ↦ (C_C * Q) i (Sum.inr j₁)
  have hctrl₀ : IsControllable F₀ B₀ := by
    have hc := isControllable_conj Q P hQP hPQ
      ((Matrix.isControllable_map_iff (algebraMap ℝ ℂ) F B).mpr hctrl)
    rw [hPFQ, show P * B_C = Matrix.of (fun i j ↦ Sum.elim (fun i₀ ↦ B₀ i₀ j)
      (fun i₁ ↦ B₁ i₁ j) i) by ext i j; rcases i with _ | _ <;> rfl] at hc
    exact isControllable_fromBlocks_left hc
  have hobs₀ : IsObservable F₀ C₀ := by
    have ho := isObservable_conj Q P hQP hPQ
      ((Matrix.isObservable_map_iff (algebraMap ℝ ℂ) F C).mpr hobs)
    rw [hPFQ, show C_C * Q = Matrix.of (fun i ↦ Sum.elim (C₀ i) (C₁ i)) by
      ext i j; rcases j with _ | _ <;> rfl] at ho
    exact isObservable_fromBlocks_left ho
  obtain ⟨j_ex, hj_ex_lt, hj_ex_ne⟩ :=
    exists_markov_ne_zero_of_minimal_nilpotent hd₀_pos μ₀ hN₀_pow hctrl₀ hobs₀
  let S_nz : Finset ℕ := (Finset.range d₀).filter fun j ↦ C₀ * N₀ ^ j * B₀ ≠ 0
  have hS_ne : S_nz.Nonempty :=
    ⟨j_ex, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_ex_lt, hj_ex_ne⟩⟩
  let j₀ : ℕ := S_nz.max' hS_ne; have hj₀_mem : j₀ ∈ S_nz := S_nz.max'_mem hS_ne
  have hj₀_lt : j₀ < d₀ := Finset.mem_range.mp (Finset.mem_filter.mp hj₀_mem).1
  obtain ⟨i_out, hi_row⟩ := Function.ne_iff.mp (Finset.mem_filter.mp hj₀_mem).2
  obtain ⟨l_in, hil_ne⟩ := Function.ne_iff.mp hi_row
  let w : p → ℝ := Pi.single i_out 1; let v : m → ℝ := Pi.single l_in 1
  let b_vec : n → ℝ := B *ᵥ v; let c_vec : n → ℝ := Cᵀ *ᵥ w
  set U_C : ℂ[X] := (sisoNumerPoly F b_vec c_vec).map (algebraMap ℝ ℂ) with hU_C_def
  let b₀_v : Fin d₀ → ℂ := B₀ *ᵥ Pi.single l_in 1; let b₁_v : Fin d₁ → ℂ := B₁ *ᵥ Pi.single l_in 1
  let c₀_w : Fin d₀ → ℂ := C₀ᵀ *ᵥ Pi.single i_out 1
  let c₁_w : Fin d₁ → ℂ := C₁ᵀ *ᵥ Pi.single i_out 1
  have hPb : P *ᵥ (algebraMap ℝ ℂ ∘ b_vec) = Sum.elim b₀_v b₁_v := by
    have hb_C : (algebraMap ℝ ℂ ∘ b_vec) = B_C *ᵥ Pi.single l_in 1 := by
      ext k; simp only [Function.comp_apply, b_vec, v, B_C, mulVec, dotProduct, map_sum, map_mul,
        Matrix.map_apply, Pi.single_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j = l_in <;> simp [hj]
    rw [hb_C, mulVec_mulVec]; ext k; rcases k with _ | _ <;> simp [B₀, B₁, b₀_v, b₁_v]
  have hQc : Qᵀ *ᵥ (algebraMap ℝ ℂ ∘ c_vec) = Sum.elim c₀_w c₁_w := by
    have hc_C : (algebraMap ℝ ℂ ∘ c_vec) = C_Cᵀ *ᵥ Pi.single i_out 1 := by
      ext k; simp only [Function.comp_apply, c_vec, w, C_C, mulVec, dotProduct, map_sum, map_mul,
        Matrix.map_apply, transpose_apply, Pi.single_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i = i_out <;> simp [hi]
    have hCQ_tr : Qᵀ * C_Cᵀ = (C_C * Q)ᵀ := (Matrix.transpose_mul C_C Q).symm
    rw [hc_C, mulVec_mulVec, hCQ_tr]; ext k; rcases k with _ | _ <;>
      simp only [mulVec_single, C₀, C₁, c₀_w, c₁_w, Sum.elim_inl, Sum.elim_inr] <;> rfl
  have hU_eq : U_C = F₁.charpoly * sisoNumerPoly F₀ b₀_v c₀_w +
      F₀.charpoly * sisoNumerPoly F₁ b₁_v c₁_w := by
    rw [hU_C_def, ← sisoNumerPoly_map, ← sisoNumerPoly_conj F_C _ _ Q P hQP hPQ, hPFQ, hPb, hQc,
      sisoNumerPoly_fromBlocks_zero]
  have hmarkov_entry : ∀ j : ℕ, c₀_w ⬝ᵥ (N₀ ^ j *ᵥ b₀_v) = (C₀ * N₀ ^ j * B₀) i_out l_in :=
    fun j ↦ by
      rw [show b₀_v = fun r ↦ B₀ r l_in by ext r; simp [b₀_v],
        show c₀_w = fun r ↦ C₀ i_out r by ext r; simp [c₀_w]]
      simp only [dotProduct, mulVec, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
  have hj₀_max : ∀ j < d₀, j₀ < j → c₀_w ⬝ᵥ (N₀ ^ j *ᵥ b₀_v) = 0 := fun j hj hgt ↦ by
    rw [hmarkov_entry]; have hzero : C₀ * N₀ ^ j * B₀ = 0 := by
      by_contra hne; exact absurd (S_nz.le_max' j
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hne⟩)) (by omega)
    simp [hzero]
  obtain ⟨R₀, hR₀_eq, hR₀_eval⟩ := exists_siso_factor_of_nilpotent_shift hN₀_pow μ₀ b₀_v c₀_w
    hj₀_lt (hmarkov_entry j₀ ▸ hil_ne) hj₀_max
  rw [show μ₀ • (1 : Matrix (Fin d₀) (Fin d₀) ℂ) + N₀ = F₀ by simp [N₀]] at hR₀_eq
  set r₀ : ℕ := d₀ - 1 - j₀
  let Q_tot : ℂ[X] := F₁.charpoly * R₀ +
    (X - Polynomial.C μ₀) ^ (j₀ + 1) * sisoNumerPoly F₁ b₁_v c₁_w
  have hU_fac_tot : U_C = (X - Polynomial.C μ₀) ^ r₀ * Q_tot := by
    rw [hU_eq, hR₀_eq, hF₀_char, show d₀ = r₀ + (j₀ + 1) by omega, pow_add]
    dsimp only [Q_tot]; ring
  have hQ_tot_eval : Q_tot.eval μ₀ ≠ 0 := by
    dsimp only [Q_tot]
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self,
      zero_pow (Nat.succ_ne_zero j₀), zero_mul, add_zero]
    exact mul_ne_zero hF₁_eval hR₀_eval
  have hQ_tot_ne : Q_tot ≠ 0 := fun h0 ↦ hQ_tot_eval (by simp [h0])
  have hU_ne : U_C ≠ 0 := hU_fac_tot ▸
    mul_ne_zero (pow_ne_zero r₀ (Polynomial.X_sub_C_ne_zero μ₀)) hQ_tot_ne
  have hrm_U : rootMultiplicity μ₀ U_C = r₀ := by
    rw [hU_fac_tot, mul_comm, Polynomial.rootMultiplicity_mul_X_sub_C_pow hQ_tot_ne,
      Polynomial.rootMultiplicity_eq_zero hQ_tot_eval, zero_add]
  have hNonempty_n : Nonempty n := Fintype.card_pos_iff.mp <| by
    have hdeg_pos : 0 < D_C.natDegree := Nat.pos_of_ne_zero fun h0 ↦ by
      have h1 : D_C = 1 := Polynomial.eq_one_of_monic_natDegree_zero F_C.charpoly_monic h0
      have hm := hμ₀_D; rw [h1, Polynomial.rootMultiplicity_eq_zero (by simp)] at hm; omega
    rwa [F_C.charpoly_natDegree_eq_dim] at hdeg_pos
  have hdeg_U : U_C.natDegree < D_C.natDegree := by
    rw [F_C.charpoly_natDegree_eq_dim]
    exact Polynomial.natDegree_map_le.trans_lt (natDegree_sisoNumerPoly_lt_card F b_vec c_vec)
  obtain ⟨α, hα_inc⟩ := exists_real_gain_increase_distinct_roots
    F_C.charpoly_monic hU_ne hdeg_U (by rw [hrm_U, ← hd₀_rm]; omega) hμ₀_D
  refine ⟨v, w, α, ?_⟩
  have hmat_id : B * (α • vecMulVec v w) * C = α • vecMulVec b_vec c_vec := by
    rw [Matrix.mul_smul, Matrix.smul_mul]; congr 1; ext r s
    simp only [vecMulVec_apply, Matrix.mul_apply, b_vec, c_vec, mulVec, dotProduct, transpose_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hchar_α : ((F + B * (α • vecMulVec v w) * C).charpoly).map (algebraMap ℝ ℂ) =
      D_C - Polynomial.C (α : ℂ) * U_C := by
    rw [hmat_id, charpoly_add_smul_vecMulVec, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_C, hD_eq]; rfl
  rwa [hD_eq, hchar_α]

/-- **Davison–Wang Distinct-Eigenvalue Output-Feedback Theorem (complex root form)**: for any
minimal real linear system $(A, B, C)$ (`IsControllable A B` and `IsObservable A C`), there exists
a real static output-feedback matrix $H \in \mathbb{R}^{m \times p}$ such that the complexified
closed-loop characteristic polynomial $\chi_{A + B H C}$ has $|n|$ pairwise distinct roots in
$\mathbb{C}$. -/
theorem exists_nodup_roots_charpoly_add_mul_mul [Fintype m] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    (hctrl : IsControllable A B) (hobs : IsObservable A C) :
    ∃ H : Matrix m p ℝ,
      ((A + B * H * C).charpoly.map (algebraMap ℝ ℂ)).roots.Nodup ∧
        ((A + B * H * C).charpoly.map (algebraMap ℝ ℂ)).roots.card = Fintype.card n := by
  classical
  have hmain : ∀ k : ℕ, ∀ H : Matrix m p ℝ,
      Fintype.card n - ((A + B * H * C).charpoly.map (algebraMap ℝ ℂ)).roots.toFinset.card ≤ k →
      ∃ H' : Matrix m p ℝ,
        ((A + B * H' * C).charpoly.map (algebraMap ℝ ℂ)).roots.Nodup ∧
          ((A + B * H' * C).charpoly.map (algebraMap ℝ ℂ)).roots.card = Fintype.card n := by
    intro k; induction k with
    | zero =>
      intro H hle
      set F : Matrix n n ℝ := A + B * H * C; set D : ℂ[X] := F.charpoly.map (algebraMap ℝ ℂ)
      have hcard_roots : D.roots.card = Fintype.card n := by
        rw [← (IsAlgClosed.splits D).natDegree_eq_card_roots,
          Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
          F.charpoly_natDegree_eq_dim]
      have heq_tf : D.roots.toFinset.card = D.roots.card :=
        le_antisymm (Multiset.toFinset_card_le D.roots) (by omega)
      exact ⟨H, Multiset.toFinset_card_eq_card_iff_nodup.mp heq_tf, hcard_roots⟩
    | succ k ih =>
      intro H hle
      set F : Matrix n n ℝ := A + B * H * C
      set D : ℂ[X] := F.charpoly.map (algebraMap ℝ ℂ) with hD_def
      have hcard_roots : D.roots.card = Fintype.card n := by
        rw [← (IsAlgClosed.splits D).natDegree_eq_card_roots,
          Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
          F.charpoly_natDegree_eq_dim]
      by_cases hnd : D.roots.Nodup
      · exact ⟨H, hnd, hcard_roots⟩
      · have hnot_le1 : ¬ ∀ z : ℂ, D.roots.count z ≤ 1 := fun h ↦
          hnd (Multiset.nodup_iff_count_le_one.mpr h)
        push Not at hnot_le1; obtain ⟨μ₀, hμ₀_gt⟩ := hnot_le1; rw [Polynomial.count_roots] at hμ₀_gt
        obtain ⟨v, w, α, hinc⟩ := exists_rank_one_step_of_multiple_root
          ((Matrix.isControllable_add_mul_mul_iff H C).mpr hctrl)
          ((Matrix.isObservable_add_mul_mul_iff B H).mpr hobs)
          (Nat.succ_le_of_lt hμ₀_gt)
        let H₁ : Matrix m p ℝ := H + α • vecMulVec v w
        rw [show F + B * (α • vecMulVec v w) * C = A + B * H₁ * C by
          dsimp only [F, H₁]; rw [Matrix.mul_add, Matrix.add_mul, ← add_assoc], ← hD_def] at hinc
        have hne_tf : D.roots.toFinset.card ≠ D.roots.card := fun heq ↦
          hnd (Multiset.toFinset_card_eq_card_iff_nodup.mp heq)
        have hle_tf := Multiset.toFinset_card_le D.roots; exact ih H₁ (by omega)
  exact hmain (Fintype.card n) 0 (Nat.sub_le _ _)

/-- **Davison–Wang (1973) Distinct-Eigenvalue Output-Feedback Theorem**: for any controllable and
observable real linear system $(A, B, C)$, there exists a real static output-feedback matrix
$H \in \mathbb{R}^{m \times p}$ such that the closed-loop characteristic polynomial
$\chi_{A + B H C}$ is separable. -/
theorem exists_separable_charpoly_add_mul_mul [Fintype m] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    (hctrl : IsControllable A B) (hobs : IsObservable A C) :
    ∃ H : Matrix m p ℝ, Polynomial.Separable (A + B * H * C).charpoly := by
  obtain ⟨H, hnd, -⟩ := exists_nodup_roots_charpoly_add_mul_mul hctrl hobs
  refine ⟨H, ?_⟩; set P : ℝ[X] := (A + B * H * C).charpoly
  exact (Polynomial.nodup_aroots_iff_of_splits (A + B * H * C).charpoly_monic.ne_zero
    (IsAlgClosed.splits (P.map (algebraMap ℝ ℂ)))).mp hnd

end DavisonWang

/-! ### Section 4: Minimal SISO reduction under distinct eigenvalues and output feedback -/

section MinimalSISOReduction
variable {n m p : Type*} [Fintype n] [DecidableEq n]

private lemma exists_observable_replicateRow_of_nodup_roots [Fintype p]
    {F : Matrix n n ℝ} {C : Matrix p n ℝ}
    (hnd : (F.charpoly.map (algebraMap ℝ ℂ)).roots.Nodup) (hobs : IsObservable F C) :
    ∃ w : p → ℝ, IsObservable F (replicateRow (Fin 1) (Cᵀ *ᵥ w)) := by
  classical
  set F_C : Matrix n n ℂ := F.map (algebraMap ℝ ℂ); set C_C : Matrix p n ℂ := C.map (algebraMap ℝ ℂ)
  have hobsC : IsObservable F_C C_C :=
    (Matrix.isObservable_map_iff (algebraMap ℝ ℂ) F C).mpr hobs
  have hndC : F_C.charpoly.roots.Nodup := (charpoly_map F (algebraMap ℝ ℂ)).symm ▸ hnd
  let S : Finset ℂ := F_C.charpoly.roots.toFinset
  have hex_eig : ∀ z ∈ S, ∃ r : n → ℂ, r ≠ 0 ∧ F_C *ᵥ r = z • r := fun z hz ↦ by
    have hrz : F_C.charpoly.eval z = 0 :=
      (Polynomial.mem_roots F_C.charpoly_monic.ne_zero).mp (Multiset.mem_toFinset.mp hz)
    set Mz : Matrix n n ℂ := z • (1 : Matrix n n ℂ) - F_C
    have hdet0 : Mz.det = 0 := by
      have hev := sisoDenomPoly_eval F_C z; rwa [sisoDenomPoly_def, hrz, eq_comm] at hev
    have hnot_inj : ¬ Function.Injective Mz.mulVecLin := fun hinj ↦
      ((isUnit_iff_isUnit_det Mz).mp (Mz.mulVec_injective_iff_isUnit.mp hinj)).ne_zero hdet0
    rw [← LinearMap.ker_eq_bot] at hnot_inj
    obtain ⟨r, hr_ker, hr_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnot_inj
    have hsub : z • r - F_C *ᵥ r = 0 := by simpa [Mz, sub_mulVec, smul_mulVec] using hr_ker
    exact ⟨r, hr_ne, (sub_eq_zero.mp hsub).symm⟩
  let r_vec : ℂ → (n → ℂ) := fun z ↦ if hz : z ∈ S then (hex_eig z hz).choose else 0
  have hr_spec : ∀ z ∈ S, r_vec z ≠ 0 ∧ F_C *ᵥ r_vec z = z • r_vec z := fun z hz ↦ by
    simpa [r_vec, hz] using (hex_eig z hz).choose_spec
  have hf_ne : ∀ z ∈ S, C_C *ᵥ r_vec z ≠ 0 := fun z hz h0 ↦
    not_exists_right_eigenvector_mulVec_zero_of_isObservable hobsC (hr_spec z hz).1
      (hr_spec z hz).2 h0
  obtain ⟨w, hw⟩ := exists_real_forall_dotProduct_ne_zero S (fun z ↦ C_C *ᵥ r_vec z) hf_ne
  let w_C : p → ℂ := algebraMap ℝ ℂ ∘ w; let c_C : n → ℂ := C_Cᵀ *ᵥ w_C
  have hc_map : (replicateRow (Fin 1) (Cᵀ *ᵥ w)).map (algebraMap ℝ ℂ) =
      replicateRow (Fin 1) c_C := by
    ext i j; simp [replicateRow_apply, c_C, w_C, C_C, mulVec, dotProduct]
  refine ⟨w, (Matrix.isObservable_map_iff (algebraMap ℝ ℂ) F _).mp ?_⟩
  rw [hc_map, isObservable_iff]; by_contra hW_ne
  set W : Submodule ℂ (n → ℂ) := unobservableSubmodule F_C (replicateRow (Fin 1) c_C)
  have hW_inv : ∀ x ∈ W, F_C.mulVecLin x ∈ W := fun x hx ↦
    map_mulVecLin_unobservableSubmodule_le F_C (replicateRow (Fin 1) c_C) ⟨x, hx, rfl⟩
  let g : Module.End ℂ W := F_C.mulVecLin.restrict hW_inv
  have hfin_pos : 0 < Module.finrank ℂ W :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hW_ne)
  have hdeg_g : g.charpoly.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree g.charpoly_monic.ne_zero, LinearMap.charpoly_natDegree]
    exact_mod_cast hfin_pos.ne'
  obtain ⟨z, hz_root⟩ := IsAlgClosed.exists_root g.charpoly hdeg_g
  have hcc0 : Polynomial.constantCoeff (g - z • (1 : Module.End ℂ W)).charpoly = 0 := by
    rw [LinearMap.charpoly_sub_smul, Polynomial.constantCoeff_apply,
      Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, zero_add]; exact hz_root
  obtain ⟨xW, hxW_ne, hxW_ker⟩ := (LinearMap.charpoly_constantCoeff_eq_zero_iff _).mp hcc0
  have hx_ne : xW.val ≠ 0 := fun h0 ↦ hxW_ne (Subtype.ext h0)
  have hFx : F_C *ᵥ xW.val = z • xW.val := sub_eq_zero.mp (congrArg Subtype.val hxW_ker)
  have hz_S : z ∈ S := by
    set Mz : Matrix n n ℂ := z • (1 : Matrix n n ℂ) - F_C
    have hdet0 : Mz.det = 0 := by
      by_contra hne; have hinj := Mz.mulVec_injective_iff_isUnit.mpr
        ((isUnit_iff_isUnit_det Mz).mpr (isUnit_iff_ne_zero.mpr hne))
      exact hx_ne (hinj (by simp [Mz, sub_mulVec, smul_mulVec, hFx]))
    have hev0 : F_C.charpoly.eval z = 0 := by
      have hev := sisoDenomPoly_eval F_C z; rwa [sisoDenomPoly_def, hdet0] at hev
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots F_C.charpoly_monic.ne_zero).mpr hev0)
  have hdim_eig : Module.finrank ℂ (Module.End.eigenspace F_C.mulVecLin z) ≤ 1 := by
    calc Module.finrank ℂ (Module.End.eigenspace F_C.mulVecLin z)
        ≤ rootMultiplicity z F_C.mulVecLin.charpoly := LinearMap.finrank_eigenspace_le _ z
      _ = F_C.charpoly.roots.count z := by rw [Matrix.charpoly_mulVecLin, Polynomial.count_roots]
      _ ≤ 1 := Multiset.nodup_iff_count_le_one.mp hndC z
  obtain ⟨u, hu_span⟩ := finrank_le_one_iff.mp hdim_eig
  obtain ⟨cr, hcr⟩ := hu_span ⟨r_vec z, Module.End.mem_eigenspace_iff.mpr (hr_spec z hz_S).2⟩
  obtain ⟨cx, hcx⟩ := hu_span ⟨xW.val, Module.End.mem_eigenspace_iff.mpr hFx⟩
  have hcr_val : cr • u.val = r_vec z := congrArg Subtype.val hcr
  have hcx_val : cx • u.val = xW.val := congrArg Subtype.val hcx
  have hcx_ne : cx ≠ 0 := fun h0 ↦ hx_ne (by simp [← hcx_val, h0])
  have hprop : r_vec z = (cr * cx⁻¹) • xW.val := by
    rw [← hcx_val, smul_smul, mul_assoc, inv_mul_cancel₀ hcx_ne, mul_one, hcr_val]
  have hcx_dot : c_C ⬝ᵥ xW.val = 0 := by
    simpa [pow_zero, Matrix.mul_one, mulVec, replicateRow_apply] using
      congrFun ((mem_unobservableSubmodule_iff.mp xW.property) 0) 0
  have hcr_dot : (C_C *ᵥ r_vec z) ⬝ᵥ w_C = 0 := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose,
      show C_Cᵀ *ᵥ w_C = c_C from rfl, hprop, dotProduct_smul, hcx_dot, smul_zero]
  exact hw z hz_S hcr_dot

/-- **Minimal SISO Reduction via Static Output Feedback**: for any controllable and observable real
MIMO triple $(A, B, C)$, there exist a static output-feedback gain $H \in \mathbb{R}^{m \times p}$,
an input-combining vector $v \in \mathbb{R}^m$, and an output-combining vector $w \in \mathbb{R}^p$
such that $\chi_{A + B H C}$ is separable, $(A + B H C, B v)$ is controllable, and
$(A + B H C, (C^\top w)^\top)$ is observable. -/
theorem exists_minimal_siso_reduction [Fintype m] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    (hctrl : IsControllable A B) (hobs : IsObservable A C) :
    ∃ (H : Matrix m p ℝ) (v : m → ℝ) (w : p → ℝ),
      Polynomial.Separable (A + B * H * C).charpoly ∧
        IsControllable (A + B * H * C) (replicateCol (Fin 1) (B *ᵥ v)) ∧
        IsObservable (A + B * H * C) (replicateRow (Fin 1) (Cᵀ *ᵥ w)) := by
  obtain ⟨H, hnd, -⟩ := exists_nodup_roots_charpoly_add_mul_mul hctrl hobs
  set F : Matrix n n ℝ := A + B * H * C
  have hsep : Polynomial.Separable F.charpoly :=
    (Polynomial.nodup_aroots_iff_of_splits F.charpoly_monic.ne_zero
      (IsAlgClosed.splits (F.charpoly.map (algebraMap ℝ ℂ)))).mp hnd
  obtain ⟨w, hw⟩ := exists_observable_replicateRow_of_nodup_roots hnd
    ((Matrix.isObservable_add_mul_mul_iff B H).mpr hobs)
  obtain ⟨v, hvT⟩ := exists_observable_replicateRow_of_nodup_roots
    (F.charpoly_transpose.symm ▸ hnd)
    (isControllable_iff_isObservable_transpose.mp
      ((Matrix.isControllable_add_mul_mul_iff H C).mpr hctrl))
  refine ⟨H, v, w, hsep, ?_, hw⟩
  rw [isControllable_iff_isObservable_transpose, show (replicateCol (Fin 1) (B *ᵥ v))ᵀ =
    replicateRow (Fin 1) ((Bᵀ)ᵀ *ᵥ v) by ext i j; simp [replicateCol_apply, replicateRow_apply]]
  exact hvT

end MinimalSISOReduction

/-! ### Section 5: Concrete `Fin 2` non-vacuity witnesses -/

section Fin2Witnesses

/-- The first standard basis output row $C = [1\;\;0]$ on `Fin 2`. -/
def firstOutputFinTwo : Matrix (Fin 1) (Fin 2) ℝ := replicateRow (Fin 1) (![1, 0] : Fin 2 → ℝ)

/-- Definitional formula for `Matrix.firstOutputFinTwo`. -/
theorem firstOutputFinTwo_def :
    firstOutputFinTwo = replicateRow (Fin 1) (![1, 0] : Fin 2 → ℝ) := rfl

/-- Entrywise evaluation of `Matrix.firstOutputFinTwo`. -/
@[simp, grind =]
lemma firstOutputFinTwo_apply (i : Fin 1) (j : Fin 2) :
    firstOutputFinTwo i j = (![1, 0] : Fin 2 → ℝ) j := rfl

/-- The defective Jordan shift block `Matrix.shiftMatrixFinTwo` with output row $C = [1\;\;0]$ is
observable over $\mathbb{R}$. -/
theorem isObservable_shiftMatrixFinTwo_firstOutputFinTwo :
    IsObservable shiftMatrixFinTwo firstOutputFinTwo := by
  rw [isObservable_iff_forall_eq_zero]; intro x hx
  have hx0 : x 0 = 0 := by
    simpa [firstOutputFinTwo, mulVec, dotProduct, Fin.sum_univ_two] using congrFun (hx 0) 0
  have hx1 : x 1 = 0 := by
    simpa [firstOutputFinTwo, shiftMatrixFinTwo_apply, pow_one, Matrix.mul_apply, mulVec,
      dotProduct, Fin.sum_univ_two] using congrFun (hx 1) 0
  ext i; fin_cases i <;> assumption

/-- Concrete `Fin 2` witness of `Matrix.det_add_vecMulVec` on the singular Jordan
block `Matrix.shiftMatrixFinTwo` ($\det M = 0$, $\det(M + u v^\top) = -1$). -/
theorem det_add_vecMulVec_shiftMatrixFinTwo :
    (shiftMatrixFinTwo + vecMulVec (![0, 1] : Fin 2 → ℝ) (![1, 0] : Fin 2 → ℝ)).det = -1 ∧
      shiftMatrixFinTwo.det + (![1, 0] : Fin 2 → ℝ) ⬝ᵥ
        (shiftMatrixFinTwo.adjugate *ᵥ (![0, 1] : Fin 2 → ℝ)) = -1 := by
  have hrhs : shiftMatrixFinTwo.det + (![1, 0] : Fin 2 → ℝ) ⬝ᵥ
      (shiftMatrixFinTwo.adjugate *ᵥ (![0, 1] : Fin 2 → ℝ)) = -1 := by
    simp [Matrix.det_fin_two, Matrix.adjugate_fin_two, shiftMatrixFinTwo_apply, mulVec, dotProduct,
      Fin.sum_univ_two]
  exact ⟨(Matrix.det_add_vecMulVec shiftMatrixFinTwo
    (![0, 1] : Fin 2 → ℝ) (![1, 0] : Fin 2 → ℝ)).trans hrhs, hrhs⟩

/-- Concrete `Fin 2` witness of `Matrix.isCoprime_charpoly_sisoNumerPoly_real` on the defective
double-integrator Jordan block `(shiftMatrixFinTwo, ![0, 1], ![1, 0])`. -/
theorem isCoprime_charpoly_sisoNumerPoly_shiftMatrixFinTwo :
    IsCoprime shiftMatrixFinTwo.charpoly
      (sisoNumerPoly shiftMatrixFinTwo (![0, 1] : Fin 2 → ℝ) (![1, 0] : Fin 2 → ℝ)) := by
  have hB : replicateCol (Fin 1) (![0, 1] : Fin 2 → ℝ) = singleInputFinTwo := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [replicateCol_apply, singleInputFinTwo_apply]
  exact isCoprime_charpoly_sisoNumerPoly_real
    (by rw [hB]; exact isControllable_shiftMatrixFinTwo)
    isObservable_shiftMatrixFinTwo_firstOutputFinTwo

/-- Concrete `Fin 2` witness of the Davison–Wang theorem on the non-separable defective Jordan
block `Matrix.shiftMatrixFinTwo` ($\chi_A(X) = X^2$). -/
theorem exists_separable_outputFeedback_shiftMatrixFinTwo :
    ¬ Polynomial.Separable shiftMatrixFinTwo.charpoly ∧
      ∃ H : Matrix (Fin 1) (Fin 1) ℝ,
        Polynomial.Separable
          (shiftMatrixFinTwo + singleInputFinTwo * H * firstOutputFinTwo).charpoly := by
  refine ⟨?_, exists_separable_charpoly_add_mul_mul isControllable_shiftMatrixFinTwo
    isObservable_shiftMatrixFinTwo_firstOutputFinTwo⟩
  have hchar : shiftMatrixFinTwo.charpoly = X ^ 2 := by
    rw [Matrix.charpoly_fin_two]
    simp [Matrix.trace_fin_two, Matrix.det_fin_two, shiftMatrixFinTwo_apply]
  rw [hchar]; intro hsep
  have hnd := (Polynomial.nodup_aroots_iff_of_splits (pow_ne_zero 2 Polynomial.X_ne_zero)
    (IsAlgClosed.splits ((X ^ 2 : ℝ[X]).map (algebraMap ℝ ℂ)))).mpr hsep
  have hcnt := Multiset.nodup_iff_count_le_one.mp hnd 0; simp at hcnt

end Fin2Witnesses

end Matrix
