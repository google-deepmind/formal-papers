module

public import PaperLib.Analysis.EquiangularTightFrame.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

import Mathlib.Data.Sym.Card

/-!
# Van Lint–Seidel Relative Bounds and Symmetric Outer-Product Gerzon Bounds

Hermitian trace and Welch inner-product inequalities, the van Lint–Seidel relative coherence bound
for equiangular systems, the characteristic-free `R`-linear equivalence between symmetric `n × n`
matrices (`selfAdjointMatricesSubmodule (1 : Matrix n n R)`) and functions on unordered pairs
(`Sym2 n → R`), characteristic-free rank-1 outer-product linear independence, and the sharp real
Gerzon bound `card J ≤ card I * (card I + 1) / 2`.

## Main declarations

- Symmetric matrix submodule and characteristic-free outer-product Gerzon bound (`Matrix`):
  `Matrix.mem_selfAdjointMatricesSubmodule_one`, `Matrix.selfAdjointMatricesSubmoduleOneEquivSym2`,
  `Matrix.selfAdjointMatricesSubmoduleOneEquivSym2_apply_mk`,
  `Matrix.coe_selfAdjointMatricesSubmoduleOneEquivSym2_symm_apply`,
  `Matrix.finrank_selfAdjointMatricesSubmodule_one`, `Matrix.vecMulVec_self_isSymm`,
  `Matrix.vecMulVec_self_mem_selfAdjointMatricesSubmodule_one`, `Matrix.trace_vecMulVec_self`,
  `Matrix.trace_vecMulVec_self_mul`, `Matrix.linearIndependent_vecMulVec_self_of_dotProduct`,
  `Matrix.card_le_choose_of_dotProduct_sq_eq`.
- Sharp real Gerzon bound (`Matrix`): `Matrix.IsEquiangular.card_le_choose_of_lt`,
  `Matrix.IsETF.card_le_choose_real`, `Matrix.IsETF.not_real_card_two_four`.
- Hermitian Welch inequality and van Lint–Seidel relative bounds (`Matrix`):
  `Matrix.IsHermitian.re_trace_sq_le_card_mul_re_trace_mul_self`, `Matrix.welch_sum_norm_inner_sq`,
  `Matrix.IsEquiangular.vanLintSeidel_bound_of_nonempty`,
  `Matrix.IsEquiangular.vanLintSeidel_bound`, `Matrix.IsEquiangular.card_le_div_of_lt`.
- Concrete saturation and sharpness witnesses (`Matrix`): `Matrix.regularTetrahedronMatrix`,
  `Matrix.regularTetrahedronMatrix_def`, `Matrix.regularTetrahedronMatrix_apply`,
  `Matrix.isETF_regularTetrahedronMatrix`, `Matrix.antipodalFinOneTwoMatrix`,
  `Matrix.antipodalFinOneTwoMatrix_def`, `Matrix.antipodalFinOneTwoMatrix_apply`,
  `Matrix.isEquiangular_antipodalFinOneTwoMatrix`.

## References

* K. Mahesh Krishna, *p-adic Equiangular Lines and p-adic van Lint-Seidel Relative Bound*,
  arXiv:2408.00810 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate

namespace Matrix

/-! ### Symmetric matrix submodule and characteristic-free outer-product Gerzon bound -/

section SymmetricSubmodule

/-- Over a commutative ring `R`, membership in `selfAdjointMatricesSubmodule (1 : Matrix n n R)` is
equivalent to matrix symmetry `A.IsSymm`. -/
theorem mem_selfAdjointMatricesSubmodule_one {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    {A : Matrix n n R} : A ∈ selfAdjointMatricesSubmodule (1 : Matrix n n R) ↔ A.IsSymm := by
  rw [mem_selfAdjointMatricesSubmodule, Matrix.IsSelfAdjoint, Matrix.IsAdjointPair, Matrix.mul_one,
    Matrix.one_mul, Matrix.IsSymm]

/-- Canonical characteristic-free `R`-linear equivalence between the symmetric matrix submodule
`selfAdjointMatricesSubmodule (1 : Matrix n n R)` and functions on unordered pairs `Sym2 n → R`,
constructed via `Sym2.lift` without any ordering on `n` or division by `2`. -/
def selfAdjointMatricesSubmoduleOneEquivSym2 (R n : Type*) [CommRing R] [Fintype n]
    [DecidableEq n] : selfAdjointMatricesSubmodule (1 : Matrix n n R) ≃ₗ[R] (Sym2 n → R) where
  toFun A := Sym2.lift ⟨fun i j ↦ A.val i j,
    fun i j ↦ (mem_selfAdjointMatricesSubmodule_one.mp A.property).apply j i⟩
  invFun f := ⟨Matrix.of fun i j ↦ f s(i, j), mem_selfAdjointMatricesSubmodule_one.mpr
    (Matrix.IsSymm.ext fun _ _ ↦ congrArg f Sym2.eq_swap)⟩
  left_inv _ := Subtype.ext <| Matrix.ext fun _ _ ↦ rfl
  right_inv _ := funext <| Sym2.ind fun _ _ ↦ rfl
  map_add' _ _ := funext <| Sym2.ind fun _ _ ↦ rfl
  map_smul' _ _ := funext <| Sym2.ind fun _ _ ↦ rfl

@[simp, grind =]
theorem selfAdjointMatricesSubmoduleOneEquivSym2_apply_mk {R n : Type*} [CommRing R] [Fintype n]
    [DecidableEq n] (A : selfAdjointMatricesSubmodule (1 : Matrix n n R)) (i j : n) :
    selfAdjointMatricesSubmoduleOneEquivSym2 R n A s(i, j) = A.val i j := rfl

@[simp, grind =]
theorem coe_selfAdjointMatricesSubmoduleOneEquivSym2_symm_apply {R n : Type*} [CommRing R]
    [Fintype n] [DecidableEq n] (f : Sym2 n → R) (i j : n) :
    ((selfAdjointMatricesSubmoduleOneEquivSym2 R n).symm f : Matrix n n R) i j = f s(i, j) := rfl

/-- Over any field `K` (of arbitrary characteristic), the submodule of symmetric `n × n` matrices
`selfAdjointMatricesSubmodule (1 : Matrix n n K)` has dimension
`Fintype.card n * (Fintype.card n + 1) / 2`. -/
theorem finrank_selfAdjointMatricesSubmodule_one (K n : Type*) [Field K] [Fintype n]
    [DecidableEq n] :
    Module.finrank K (selfAdjointMatricesSubmodule (1 : Matrix n n K)) =
      Fintype.card n * (Fintype.card n + 1) / 2 := by
  rw [(selfAdjointMatricesSubmoduleOneEquivSym2 K n).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Sym2.card, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

end SymmetricSubmodule

section OuterProductGerzon

/-- Every rank-1 self outer product `Matrix.vecMulVec x x` over a commutative semiring is
symmetric. -/
theorem vecMulVec_self_isSymm {R I : Type*} [CommSemiring R] (x : I → R) :
    (Matrix.vecMulVec x x).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by simp [Matrix.vecMulVec_apply, mul_comm]

/-- Every rank-1 self outer product `Matrix.vecMulVec x x` over a commutative ring lies in
`selfAdjointMatricesSubmodule (1 : Matrix I I R)`. -/
theorem vecMulVec_self_mem_selfAdjointMatricesSubmodule_one {R I : Type*} [CommRing R] [Fintype I]
    [DecidableEq I] (x : I → R) :
    Matrix.vecMulVec x x ∈ selfAdjointMatricesSubmodule (1 : Matrix I I R) :=
  mem_selfAdjointMatricesSubmodule_one.mpr (vecMulVec_self_isSymm x)

/-- The trace of a rank-1 self outer product `Matrix.vecMulVec x x` equals `x ⬝ᵥ x`. -/
theorem trace_vecMulVec_self {R I : Type*} [CommSemiring R] [Fintype I] (x : I → R) :
    (Matrix.vecMulVec x x).trace = x ⬝ᵥ x :=
  Matrix.trace_vecMulVec x x

/-- The trace of the product of two rank-1 self outer products `Matrix.vecMulVec x x` and
`Matrix.vecMulVec y y` equals `(x ⬝ᵥ y) ^ 2`. -/
theorem trace_vecMulVec_self_mul {R I : Type*} [CommSemiring R] [Fintype I] (x y : I → R) :
    (Matrix.vecMulVec x x * Matrix.vecMulVec y y).trace = (x ⬝ᵥ y) ^ 2 := by
  rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_smul, smul_eq_mul, sq]

/-- **Characteristic-free rank-1 outer-product linear independence**: over any commutative integral
domain `R`, if `v : J → I → R` satisfies `v j ⬝ᵥ v j = a` (`a ≠ 0`) for all `j` and
`(v j ⬝ᵥ v k) ^ 2 = b` (`a ^ 2 ≠ b`) for all `j ≠ k`, then the symmetric rank-1 outer products
`j ↦ Matrix.vecMulVec (v j) (v j)` are `R`-linearly independent. -/
theorem linearIndependent_vecMulVec_self_of_dotProduct {R I J : Type*} [CommRing R] [IsDomain R]
    [Fintype I] {v : J → I → R} {a b : R} (ha : a ≠ 0) (hab : a ^ 2 ≠ b)
    (hdiag : ∀ j, v j ⬝ᵥ v j = a) (hoff : ∀ j k, j ≠ k → (v j ⬝ᵥ v k) ^ 2 = b) :
    LinearIndependent R (fun j : J ↦ Matrix.vecMulVec (v j) (v j)) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc
  have htr₁ : (∑ j ∈ s, c j • Matrix.vecMulVec (v j) (v j)).trace = 0 := by simp [hc]
  rw [Matrix.trace_sum] at htr₁
  have hsum_a : (∑ j ∈ s, c j) * a = 0 := by
    calc (∑ j ∈ s, c j) * a = ∑ j ∈ s, c j * (v j ⬝ᵥ v j) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hdiag j]
      _ = ∑ j ∈ s, (c j • Matrix.vecMulVec (v j) (v j)).trace :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [Matrix.trace_smul, trace_vecMulVec_self, smul_eq_mul]
      _ = 0 := htr₁
  have hsum_c : ∑ j ∈ s, c j = 0 := (mul_eq_zero.mp hsum_a).resolve_right ha
  intro k hk
  have htr₂ : ((∑ j ∈ s, c j • Matrix.vecMulVec (v j) (v j)) *
      Matrix.vecMulVec (v k) (v k)).trace = 0 := by simp [hc]
  rw [Finset.sum_mul, Matrix.trace_sum] at htr₂
  have hterm (j : J) : (c j • Matrix.vecMulVec (v j) (v j) *
      Matrix.vecMulVec (v k) (v k)).trace =
      c j * b + if j = k then c j * (a ^ 2 - b) else 0 := by
    rw [Matrix.smul_mul, Matrix.trace_smul, trace_vecMulVec_self_mul, smul_eq_mul]
    by_cases hjk : j = k
    · subst hjk; simp [hdiag j]; ring
    · simp [hjk, hoff j k hjk]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_c, zero_mul, zero_add] at htr₂
  rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk]) (fun hks ↦ (hks hk).elim)] at htr₂
  simp only [↓reduceIte] at htr₂
  exact (mul_eq_zero.mp htr₂).resolve_right (sub_ne_zero.mpr hab)

/-- **Universal symmetric outer-product Gerzon bound**: over any field `K` (of arbitrary
characteristic), if `v : J → I → K` satisfies `v j ⬝ᵥ v j = a ≠ 0` for all `j` and
`(v j ⬝ᵥ v k) ^ 2 = b ≠ a ^ 2` for all `j ≠ k`, then
`Fintype.card J ≤ Fintype.card I * (Fintype.card I + 1) / 2`. -/
theorem card_le_choose_of_dotProduct_sq_eq {K I J : Type*} [Field K] [Fintype I] [Fintype J]
    {v : J → I → K} {a b : K} (ha : a ≠ 0) (hab : a ^ 2 ≠ b) (hdiag : ∀ j, v j ⬝ᵥ v j = a)
    (hoff : ∀ j k, j ≠ k → (v j ⬝ᵥ v k) ^ 2 = b) :
    Fintype.card J ≤ Fintype.card I * (Fintype.card I + 1) / 2 := by
  classical
  let f : J → selfAdjointMatricesSubmodule (1 : Matrix I I K) := fun j ↦
    ⟨Matrix.vecMulVec (v j) (v j), vecMulVec_self_mem_selfAdjointMatricesSubmodule_one (v j)⟩
  have hli : LinearIndependent K f :=
    LinearIndependent.of_comp (selfAdjointMatricesSubmodule (1 : Matrix I I K)).subtype
      (linearIndependent_vecMulVec_self_of_dotProduct ha hab hdiag hoff)
  simpa only [finrank_selfAdjointMatricesSubmodule_one] using hli.fintype_card_le_finrank

end OuterProductGerzon

/-! ### Sharp real Gerzon bound -/

section RealGerzon

variable {I J : Type*} [Fintype I] [Fintype J]

/-- **Sharp real Gerzon bound for equiangular matrices**: if `Φ : Matrix I J ℝ` is
`(b, a)`-equiangular with `a < b`, then
`Fintype.card J ≤ Fintype.card I * (Fintype.card I + 1) / 2`. -/
theorem IsEquiangular.card_le_choose_of_lt {Φ : Matrix I J ℝ} {b a : ℝ}
    (h : Φ.IsEquiangular b a) (hab : a < b) :
    Fintype.card J ≤ Fintype.card I * (Fintype.card I + 1) / 2 := by
  let v : J → I → ℝ := fun j i ↦ Φ i j
  have hdot (j k : J) : v j ⬝ᵥ v k = ⟪frameCol Φ j, frameCol Φ k⟫_ℝ := by
    simp [v, dotProduct, PiLp.inner_apply, mul_comm]
  refine card_le_choose_of_dotProduct_sq_eq (v := v) (a := b) (b := a ^ 2) h.sq_norm_pos.ne'
    (by nlinarith [h.coherence_nonneg, hab]) (fun j ↦ ?_) (fun j k hjk ↦ ?_)
  · rw [hdot, real_inner_self_eq_norm_sq, h.norm_frameCol_sq j]
  · have hnorm := h.norm_inner_frameCol_of_ne hjk
    rw [← hdot, Real.norm_eq_abs] at hnorm
    rw [← sq_abs, hnorm]

/-- **Sharp real Gerzon bound for ETFs**: when `1 < Fintype.card I`, every real ETF
`Φ : Matrix I J ℝ` satisfies `Fintype.card J ≤ Fintype.card I * (Fintype.card I + 1) / 2`. -/
theorem IsETF.card_le_choose_real [DecidableEq I] {Φ : Matrix I J ℝ} {A b a : ℝ}
    (h : Φ.IsETF A b a) (hI : 1 < Fintype.card I) :
    Fintype.card J ≤ Fintype.card I * (Fintype.card I + 1) / 2 := by
  have _ : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hJ : 1 < Fintype.card J := lt_of_lt_of_le hI h.card_le_card
  have _ : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.mp hJ
  have hab : a < b := lt_of_le_of_ne h.isEquiangular.coherence_le_sq_norm fun heq ↦ by
    have hsq := h.coherence_sq_eq hJ
    rw [heq] at hsq
    have hd0 : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
    have hn1 : (0 : ℝ) < (Fintype.card J : ℝ) - 1 := by
      linarith [show (1 : ℝ) < Fintype.card J by exact_mod_cast hJ]
    have hmul := (eq_div_iff (mul_pos hd0 hn1).ne').mp hsq
    have hred : (Fintype.card I : ℝ) * ((Fintype.card J : ℝ) - 1) =
        (Fintype.card J : ℝ) - Fintype.card I :=
      mul_left_cancel₀ (pow_pos h.isEquiangular.sq_norm_pos 2).ne' (by linarith)
    have hd1 : (0 : ℝ) < (Fintype.card I : ℝ) - 1 := by
      linarith [show (1 : ℝ) < Fintype.card I by exact_mod_cast hI]
    linarith [mul_pos hd1 (show (0 : ℝ) < Fintype.card J by linarith)]
  exact h.isEquiangular.card_le_choose_of_lt hab

/-- No real `(2, 4)`-ETF exists (in contrast to complex SIC-POVMs in `ℂ²`). -/
theorem IsETF.not_real_card_two_four (Φ : Matrix (Fin 2) (Fin 4) ℝ) (A b a : ℝ) :
    ¬ Φ.IsETF A b a := by
  intro h
  have hle := h.card_le_choose_real (by decide)
  norm_num at hle

end RealGerzon

/-! ### Hermitian Welch trace inequality and van Lint–Seidel relative bounds -/

section VanLintSeidel

variable {𝕜 I J : Type*} [RCLike 𝕜] [Fintype I]

/-- **Hermitian trace Cauchy–Schwarz inequality**: for every Hermitian matrix `S : Matrix I I 𝕜`,
`(RCLike.re S.trace) ^ 2 ≤ (Fintype.card I : ℝ) * RCLike.re (S * S).trace`. -/
theorem IsHermitian.re_trace_sq_le_card_mul_re_trace_mul_self {S : Matrix I I 𝕜}
    (hS : S.IsHermitian) :
    (RCLike.re S.trace) ^ 2 ≤ (Fintype.card I : ℝ) * RCLike.re (S * S).trace := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : I ↦ (1 : ℝ))
    (fun i : I ↦ RCLike.re (S i i))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
  have htr : RCLike.re S.trace = ∑ i : I, RCLike.re (S i i) := by
    simp [Matrix.trace, Matrix.diag_apply]
  have hrow (i : I) : (RCLike.re (S i i)) ^ 2 ≤ ∑ k : I, ‖S i k‖ ^ 2 := by
    have hre : (RCLike.re (S i i)) ^ 2 ≤ ‖S i i‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (RCLike.abs_re_le_norm (S i i)) 2
    exact hre.trans (Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖S i k‖) (Finset.mem_univ i))
  have htr2 : RCLike.re (S * S).trace = ∑ i : I, ∑ k : I, ‖S i k‖ ^ 2 := by
    have hent (i k : I) : S i k * S k i = ((‖S i k‖ ^ 2 : ℝ) : 𝕜) := by
      have hki : S k i = star (S i k) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hS.eq k) i).symm
      rw [hki, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hent, map_sum, RCLike.ofReal_re]
  rw [htr, htr2]
  exact hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hrow i)
    (Nat.cast_nonneg _))

section WithCols

variable [Fintype J]

/-- **Hermitian Welch inner-product inequality**: for any matrix `Φ : Matrix I J 𝕜`,
`(∑ j, ‖frameCol Φ j‖ ^ 2) ^ 2 ≤ card I * ∑ j, ∑ k, ‖⟪frameCol Φ j, frameCol Φ k⟫_𝕜‖ ^ 2`. -/
theorem welch_sum_norm_inner_sq (Φ : Matrix I J 𝕜) :
    (∑ j : J, ‖frameCol Φ j‖ ^ 2) ^ 2 ≤
      (Fintype.card I : ℝ) * ∑ j : J, ∑ k : J, ‖⟪frameCol Φ j, frameCol Φ k⟫_𝕜‖ ^ 2 := by
  let S : Matrix I I 𝕜 := Φ * Φᴴ
  have hS : S.IsHermitian := Matrix.isHermitian_mul_conjTranspose_self Φ
  have htr1 : RCLike.re S.trace = ∑ j : J, ‖frameCol Φ j‖ ^ 2 := by
    have hcomm : S.trace = (Φᴴ * Φ).trace := Matrix.trace_mul_comm Φ Φᴴ
    have hdiag (j : J) : (Φᴴ * Φ) j j = ((‖frameCol Φ j‖ ^ 2 : ℝ) : 𝕜) := by
      rw [← inner_frameCol_eq_conjTranspose_mul, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
    rw [hcomm, Matrix.trace]
    simp [Matrix.diag_apply, hdiag]
  have htr2 : RCLike.re (S * S).trace =
      ∑ j : J, ∑ k : J, ‖⟪frameCol Φ j, frameCol Φ k⟫_𝕜‖ ^ 2 := by
    have hcomm : (S * S).trace = ((Φᴴ * Φ) * (Φᴴ * Φ)).trace := by
      calc ((Φ * Φᴴ) * (Φ * Φᴴ)).trace = (Φ * (Φᴴ * Φ * Φᴴ)).trace := by simp [Matrix.mul_assoc]
        _ = ((Φᴴ * Φ * Φᴴ) * Φ).trace := Matrix.trace_mul_comm Φ (Φᴴ * Φ * Φᴴ)
        _ = ((Φᴴ * Φ) * (Φᴴ * Φ)).trace := by simp [Matrix.mul_assoc]
    have hent (j k : J) : (Φᴴ * Φ) j k * (Φᴴ * Φ) k j =
        ((‖⟪frameCol Φ j, frameCol Φ k⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
      rw [← inner_frameCol_eq_conjTranspose_mul, ← inner_frameCol_eq_conjTranspose_mul,
        ← inner_conj_symm (frameCol Φ k) (frameCol Φ j), RCLike.mul_conj, ← RCLike.ofReal_pow]
    rw [hcomm]
    have hsum : ((Φᴴ * Φ) * (Φᴴ * Φ)).trace =
        ∑ j : J, ∑ k : J, ((‖⟪frameCol Φ j, frameCol Φ k⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ hent j k
    rw [hsum]
    simp only [map_sum, RCLike.ofReal_re]
  simpa only [htr1, htr2] using hS.re_trace_sq_le_card_mul_re_trace_mul_self

/-- **Van Lint–Seidel relative bound (nonempty index set)**: for any `(b, a)`-equiangular matrix
`Φ : Matrix I J 𝕜` with `[Nonempty J]`,
`card J * (b ^ 2 - card I * a ^ 2) ≤ card I * (b ^ 2 - a ^ 2)`. -/
theorem IsEquiangular.vanLintSeidel_bound_of_nonempty [Nonempty J] {Φ : Matrix I J 𝕜} {b a : ℝ}
    (h : Φ.IsEquiangular b a) :
    (Fintype.card J : ℝ) * (b ^ 2 - (Fintype.card I : ℝ) * a ^ 2) ≤
      (Fintype.card I : ℝ) * (b ^ 2 - a ^ 2) := by
  classical
  have hwelch := welch_sum_norm_inner_sq Φ
  have hlhs : ∑ j : J, ‖frameCol Φ j‖ ^ 2 = (Fintype.card J : ℝ) * b := by
    simp [h.norm_frameCol_sq]
  have hrow (j : J) : ∑ k : J, ‖⟪frameCol Φ j, frameCol Φ k⟫_𝕜‖ ^ 2 =
      b ^ 2 + ((Fintype.card J : ℝ) - 1) * a ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    have hdiag : ‖⟪frameCol Φ j, frameCol Φ j⟫_𝕜‖ ^ 2 = b ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, h.norm_frameCol_sq j,
        RCLike.norm_ofReal, abs_of_pos h.sq_norm_pos]
    have hoff : ∑ k ∈ Finset.univ.erase j, ‖⟪frameCol Φ j, frameCol Φ k⟫_𝕜‖ ^ 2 =
        ((Fintype.card J : ℝ) - 1) * a ^ 2 := by
      have hcongr : ∑ k ∈ Finset.univ.erase j, ‖⟪frameCol Φ j, frameCol Φ k⟫_𝕜‖ ^ 2 =
          ∑ _k ∈ Finset.univ.erase j, a ^ 2 :=
        Finset.sum_congr rfl fun k hk ↦ by
          rw [h.norm_inner_frameCol_of_ne (Finset.ne_of_mem_erase hk).symm]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
        nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    rw [hdiag, hoff]
  have hrhs : ∑ j : J, ∑ k : J, ‖⟪frameCol Φ j, frameCol Φ k⟫_𝕜‖ ^ 2 =
      (Fintype.card J : ℝ) * (b ^ 2 + ((Fintype.card J : ℝ) - 1) * a ^ 2) := by
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hlhs, hrhs] at hwelch
  have hn_pos : (0 : ℝ) < Fintype.card J := Nat.cast_pos.mpr Fintype.card_pos
  have hcancel : (Fintype.card J : ℝ) * b ^ 2 ≤
      (Fintype.card I : ℝ) * (b ^ 2 + ((Fintype.card J : ℝ) - 1) * a ^ 2) :=
    le_of_mul_le_mul_left (by linarith) hn_pos
  linarith

/-- **Van Lint–Seidel relative bound**: for any `(b, a)`-equiangular matrix `Φ : Matrix I J 𝕜`
satisfying `a ≤ b`, `card J * (b ^ 2 - card I * a ^ 2) ≤ card I * (b ^ 2 - a ^ 2)`. -/
theorem IsEquiangular.vanLintSeidel_bound {Φ : Matrix I J 𝕜} {b a : ℝ}
    (h : Φ.IsEquiangular b a) (hab : a ≤ b) :
    (Fintype.card J : ℝ) * (b ^ 2 - (Fintype.card I : ℝ) * a ^ 2) ≤
      (Fintype.card I : ℝ) * (b ^ 2 - a ^ 2) := by
  rcases isEmpty_or_nonempty J with _ | _
  · simp only [Fintype.card_eq_zero, Nat.cast_zero, zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (by nlinarith [h.coherence_nonneg, hab])
  · exact h.vanLintSeidel_bound_of_nonempty

/-- **Fractional van Lint–Seidel relative bound**: whenever `(Fintype.card I : ℝ) * a ^ 2 < b ^ 2`,
every `(b, a)`-equiangular matrix `Φ : Matrix I J 𝕜` satisfies
`card J ≤ card I * (b ^ 2 - a ^ 2) / (b ^ 2 - card I * a ^ 2)` unconditionally on `J` and on
`a ≤ b`. -/
theorem IsEquiangular.card_le_div_of_lt {Φ : Matrix I J 𝕜} {b a : ℝ}
    (h : Φ.IsEquiangular b a) (hda : (Fintype.card I : ℝ) * a ^ 2 < b ^ 2) :
    (Fintype.card J : ℝ) ≤
      (Fintype.card I : ℝ) * (b ^ 2 - a ^ 2) / (b ^ 2 - (Fintype.card I : ℝ) * a ^ 2) := by
  have hden : 0 < b ^ 2 - (Fintype.card I : ℝ) * a ^ 2 := sub_pos.mpr hda
  rcases isEmpty_or_nonempty J with _ | _
  · simp only [Fintype.card_eq_zero, Nat.cast_zero]
    rcases isEmpty_or_nonempty I with _ | _
    · simp
    · have hd1 : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
      have hba : 0 ≤ b ^ 2 - a ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_right hd1 (sq_nonneg a), hda]
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hba) hden.le
  · exact (le_div_iff₀ hden).mpr h.vanLintSeidel_bound_of_nonempty

end WithCols

end VanLintSeidel

/-! ### Concrete saturation and sharpness witnesses -/

section Witnesses

/-- The `3 × 4` regular tetrahedron `±1` matrix over `ℝ`, whose columns have squared norm `3` and
pairwise inner product `-1`. -/
def regularTetrahedronMatrix : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 | 0, 1 => 1  | 0, 2 => -1 | 0, 3 => -1
    | 1, 0 => 1 | 1, 1 => -1 | 1, 2 => 1  | 1, 3 => -1
    | 2, 0 => 1 | 2, 1 => -1 | 2, 2 => -1 | 2, 3 => 1

/-- Definitional equation for `Matrix.regularTetrahedronMatrix`. -/
theorem regularTetrahedronMatrix_def :
    regularTetrahedronMatrix = Matrix.of fun (i : Fin 3) (j : Fin 4) ↦
      match i, j with
      | 0, 0 => 1 | 0, 1 => 1  | 0, 2 => -1 | 0, 3 => -1
      | 1, 0 => 1 | 1, 1 => -1 | 1, 2 => 1  | 1, 3 => -1
      | 2, 0 => 1 | 2, 1 => -1 | 2, 2 => -1 | 2, 3 => 1 := rfl

@[simp, grind =]
theorem regularTetrahedronMatrix_apply (i : Fin 3) (j : Fin 4) :
    regularTetrahedronMatrix i j =
      match i, j with
      | 0, 0 => 1 | 0, 1 => 1  | 0, 2 => -1 | 0, 3 => -1
      | 1, 0 => 1 | 1, 1 => -1 | 1, 2 => 1  | 1, 3 => -1
      | 2, 0 => 1 | 2, 1 => -1 | 2, 2 => -1 | 2, 3 => 1 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- `Matrix.regularTetrahedronMatrix` is a `(4, 3, 1)`-ETF in `ℝ^(3 × 4)` that saturates
`Matrix.IsEquiangular.vanLintSeidel_bound` with equality and satisfies the real Gerzon bound
`4 ≤ 3 * (3 + 1) / 2`. -/
theorem isETF_regularTetrahedronMatrix :
    regularTetrahedronMatrix.IsETF 4 3 1 ∧
    (Fintype.card (Fin 4) : ℝ) * (3 ^ 2 - (Fintype.card (Fin 3) : ℝ) * 1 ^ 2) =
      (Fintype.card (Fin 3) : ℝ) * (3 ^ 2 - 1 ^ 2) ∧
    Fintype.card (Fin 4) ≤ Fintype.card (Fin 3) * (Fintype.card (Fin 3) + 1) / 2 := by
  have hetf : regularTetrahedronMatrix.IsETF 4 3 1 := by
    refine ⟨⟨by norm_num, ?_⟩, ⟨by norm_num, by norm_num, fun j ↦ ?_, fun j k hjk ↦ ?_⟩⟩
    · ext i₁ i₂
      fin_cases i₁ <;> fin_cases i₂ <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
    · fin_cases j <;>
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] <;> norm_num
    · fin_cases j <;> fin_cases k <;>
        simp_all [PiLp.inner_apply, Fin.sum_univ_three]
  exact ⟨hetf, by norm_num, hetf.card_le_choose_real (by decide)⟩

/-- The `1 × 2` real antipodal matrix `[1, -1]` witnessing sharpness of `a < b` in
`Matrix.IsEquiangular.card_le_choose_of_lt`. -/
def antipodalFinOneTwoMatrix : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 else -1

/-- Definitional equation for `Matrix.antipodalFinOneTwoMatrix`. -/
theorem antipodalFinOneTwoMatrix_def :
    antipodalFinOneTwoMatrix = Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then 1 else -1 :=
  rfl

@[simp, grind =]
theorem antipodalFinOneTwoMatrix_apply (i : Fin 1) (j : Fin 2) :
    antipodalFinOneTwoMatrix i j = if j = 0 then 1 else -1 := rfl

/-- Sharpness counterexample for `hab : a < b` in `Matrix.IsEquiangular.card_le_choose_of_lt`:
`Matrix.antipodalFinOneTwoMatrix` is `(1, 1)`-equiangular over `ℝ`, yet violates the Gerzon bound
`Fintype.card (Fin 2) ≤ Fintype.card (Fin 1) * (Fintype.card (Fin 1) + 1) / 2`. -/
theorem isEquiangular_antipodalFinOneTwoMatrix :
    antipodalFinOneTwoMatrix.IsEquiangular 1 1 ∧
    ¬ (Fintype.card (Fin 2) ≤ Fintype.card (Fin 1) * (Fintype.card (Fin 1) + 1) / 2) := by
  refine ⟨⟨by norm_num, by norm_num, fun j ↦ ?_, fun j k hjk ↦ ?_⟩, by decide⟩
  · fin_cases j <;> simp [EuclideanSpace.norm_sq_eq]
  · fin_cases j <;> fin_cases k <;> simp_all [PiLp.inner_apply]

end Witnesses

end Matrix
