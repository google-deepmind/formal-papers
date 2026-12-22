/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.UnitaryGroup.Torus
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.RepresentationTheory.SU2.BinaryDihedral

/-!
# Special Unitary Exponential, Curtis–Reiner Commutator Bounds, and Center-Ball Abelianness

This module develops Lie-exponential surjectivity onto the complex special unitary group and the
quantitative Frobenius-norm commutator theory of Curtis–Reiner and Sawicki–Karnas:

1. **Exponential surjectivity onto `Matrix.specialUnitaryGroup N ℂ`**: every element of `SU(N)` is
   the matrix exponential `NormedSpace.exp H` of a traceless skew-Hermitian matrix `H` (proved via
   unitary diagonalization into the maximal torus and integer `2π`-phase adjustment on one
   coordinate when `Nonempty N`, and trivially when `IsEmpty N`).
2. **Curtis–Reiner Theorems 36.15 and 36.16 in Frobenius norm**:
   - Under `Matrix.Norms.Frobenius`, for normal `A` and arbitrary `X`,
     `‖A * X - X * A‖ ≤ √2 * ‖A‖ * ‖X‖` (hence `‖A * B - B * A‖ ≤ √2 * ‖A - 1‖ * ‖B - 1‖`), and
     for unitary `A, B`, `‖A * B * A⁻¹ * B⁻¹ - 1‖ ≤ √2 * ‖A - 1‖ * ‖B - 1‖`.
   - Under `Matrix.Norms.Frobenius`, if `A` and `B` are unitary with `Commute A (A * B * A⁻¹ * B⁻¹)`
     and `‖B - 1‖ < 2`, then `Commute A B` (`A * B * A⁻¹ * B⁻¹ = 1`).
3. **Center balls and finite-subgroup abelianness**: for any subgroup `K ≤ U(N)`, the Frobenius
   center ball `Matrix.UnitaryGroup.centerBall K` (the `1 / √2`-neighborhood of `Subgroup.center K`)
   with conjugation invariance, centralizer commutator estimates (`sInf` and pointwise forms), and
   abelianness of `H ∩ centerBall K` whenever `H ≤ K` is finite.
4. **Positive and sharpness witnesses**: concrete non-commuting elements of `SU(2)` inside
   `centerBall SU(2)` verifying Curtis–Reiner 36.15, a nontrivial finite non-abelian binary dihedral
   subgroup of `SU(2)` witnessing nontrivial abelianness on `H ∩ centerBall SU(2)`, and a sharp
   `Fin 3` negative witness under `Matrix.Norms.L2Operator` (`D = diag(1, ω, ω²)`, cyclic shift
   `S` with `‖S - 1‖_op = √3 < 2`, `Commute D (D * S * D⁻¹ * S⁻¹)`, yet `¬ Commute D S`).

## Main declarations

- `Matrix.SpecialUnitaryGroup.exists_exp_eq`.
- `Matrix.frobenius_norm_diagonal_commutator_le`,
  `Matrix.frobenius_norm_commutator_le_of_isStarNormal`,
  `Matrix.frobenius_norm_commutator_sub_one_le_of_isStarNormal`,
  `Matrix.frobenius_norm_commutator_sub_one_le_of_mem_unitaryGroup`,
  `Matrix.UnitaryGroup.frobenius_norm_commutator_sub_one_le`,
  `Matrix.UnitaryGroup.commute_of_commute_commutator`,
  `Matrix.UnitaryGroup.commutator_eq_one_of_commutator_commutator_eq_one`,
  `Matrix.commute_of_commute_commutator_of_mem_unitaryGroup`.
- `Matrix.UnitaryGroup.centerBallAt`, `Matrix.UnitaryGroup.centerBallAt_def`,
  `Matrix.UnitaryGroup.mem_centerBallAt_iff`, `Matrix.UnitaryGroup.centerBall`,
  `Matrix.UnitaryGroup.centerBall_def`, `Matrix.UnitaryGroup.mem_centerBall_iff`,
  `Matrix.UnitaryGroup.centerBall_eq_biUnion_centerBallAt`,
  `Matrix.UnitaryGroup.mem_centerBall_iff_sInf_lt`, `Matrix.UnitaryGroup.one_mem_centerBall`,
  `Matrix.UnitaryGroup.inv_mem_centerBall`, `Matrix.UnitaryGroup.inv_mem_centerBall_iff`,
  `Matrix.UnitaryGroup.conj_mem_centerBall`, `Matrix.UnitaryGroup.conj_mem_centerBall_iff`,
  `Matrix.UnitaryGroup.frobenius_norm_commutator_sub_one_le_of_mem_center`,
  `Matrix.UnitaryGroup.frobenius_norm_commutator_sub_one_le_sInf`,
  `Matrix.UnitaryGroup.commute_of_commute_commutator_of_mem_centerBall`,
  `Matrix.UnitaryGroup.mul_comm_of_mem_subgroup_of_mem_centerBall`,
  `Matrix.UnitaryGroup.commute_of_mem_centerBall_of_finite`.
- `Matrix.UnitaryGroup.exists_su2_commutator_witness`,
  `Matrix.UnitaryGroup.exists_finite_nonabelian_centerBall_witness`,
  `Matrix.UnitaryGroup.l2_opNorm_commutator_sharpness_fin_three`.

## References

* Lorenzo Mattioli, Adam Sawicki, *On the universality and membership problems for quantum
  gates*, arXiv:2110.04210 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Matrix

/-! ### 1. Exponential Surjectivity onto `Matrix.specialUnitaryGroup N ℂ` -/

section SpecialUnitaryExponential

namespace SpecialUnitaryGroup

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Every matrix in `Matrix.specialUnitaryGroup N ℂ` is the matrix exponential `NormedSpace.exp H`
of a traceless skew-Hermitian matrix `H`. -/
theorem exists_exp_eq (g : specialUnitaryGroup N ℂ) :
    ∃ H : Matrix N N ℂ,
      H ∈ skewAdjoint (Matrix N N ℂ) ∧ H.trace = 0 ∧ NormedSpace.exp H = (g : Matrix N N ℂ) := by
  rcases isEmpty_or_nonempty N with hN | hN
  · refine ⟨0, zero_mem _, trace_zero N ℂ, ?_⟩
    ext i
    exact (hN.false i).elim
  · obtain ⟨i₀⟩ := hN
    let gU : unitaryGroup N ℂ :=
        ⟨(g : Matrix N N ℂ), specialUnitaryGroup_le_unitaryGroup g.property⟩
    obtain ⟨z, hz⟩ := TauCeti.exists_isConj_unitaryTorusHom gU
    obtain ⟨u, hu⟩ := isConj_iff.mp hz.symm
    choose φ hφ using fun i : N ↦ Circle.exp_surjective (z i)
    have hprod_z : (∏ i : N, z i) = 1 := by
      apply Circle.ext
      have hdet_u : (u * TauCeti.unitaryTorusHom N z * u⁻¹ : unitaryGroup N ℂ).val.det =
          (g : Matrix N N ℂ).det := by
        simpa [gU] using congrArg (fun x : unitaryGroup N ℂ ↦ (x : Matrix N N ℂ).det) hu
      have hdet_su : (g : Matrix N N ℂ).det = 1 := (mem_specialUnitaryGroup_iff.mp g.property).2
      have hdet_conj : (u * TauCeti.unitaryTorusHom N z * u⁻¹ : unitaryGroup N ℂ).val.det =
          (TauCeti.unitaryTorusHom N z : Matrix N N ℂ).det := by
        simp only [Submonoid.coe_mul, Unitary.coe_star, det_mul, ← Unitary.star_eq_inv]
        have hu_det : (u : Matrix N N ℂ).det * (star (u : Matrix N N ℂ)).det = 1 := by
          rw [← det_mul, mem_unitaryGroup_iff.mp u.property, det_one]
        calc
          (u : Matrix N N ℂ).det * (TauCeti.unitaryTorusHom N z : Matrix N N ℂ).det *
              (star (u : Matrix N N ℂ)).det
              = (TauCeti.unitaryTorusHom N z : Matrix N N ℂ).det *
                  ((u : Matrix N N ℂ).det * (star (u : Matrix N N ℂ)).det) := by ring
          _ = (TauCeti.unitaryTorusHom N z : Matrix N N ℂ).det := by rw [hu_det, mul_one]
      rw [hdet_su] at hdet_u
      rw [hdet_u, TauCeti.coe_unitaryTorusHom, det_diagonal] at hdet_conj
      let coeHom : Circle →* ℂ :=
        { toFun := (↑), map_one' := Circle.coe_one, map_mul' := Circle.coe_mul }
      have hcoe_prod : ((∏ i : N, z i : Circle) : ℂ) = ∏ i : N, (z i : ℂ) :=
        map_prod coeHom z Finset.univ
      simpa only [hcoe_prod, Circle.coe_one] using hdet_conj.symm
    have hexp_sum : ∀ s : Finset N, Circle.exp (∑ i ∈ s, φ i) = ∏ i ∈ s, Circle.exp (φ i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, Circle.exp_add, ih]
    have hsum_exp : Circle.exp (∑ i : N, φ i) = 1 := by
      rw [hexp_sum Finset.univ, Finset.prod_congr rfl fun i _ ↦ hφ i, hprod_z]
    obtain ⟨k, hk⟩ := Circle.exp_eq_one.mp hsum_exp
    let θ : N → ℝ := fun i ↦ if i = i₀ then φ i - k * (2 * Real.pi) else φ i
    have hθ_sum : ∑ i : N, θ i = 0 := by
      have hsplit : ∑ i : N, θ i = (∑ i : N, φ i) - (k : ℝ) * (2 * Real.pi) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have hrest : ∑ i ∈ Finset.univ.erase i₀, θ i = ∑ i ∈ Finset.univ.erase i₀, φ i := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          dsimp only [θ]
          split_ifs with h
          · exact absurd h (Finset.ne_of_mem_erase hi)
          · rfl
        rw [hrest, ← Finset.add_sum_erase Finset.univ φ (Finset.mem_univ i₀)]
        simp [θ]
      rw [hsplit, hk, sub_self]
    have hθ_exp : ∀ i : N, Circle.exp (θ i) = z i := fun i ↦ by
      by_cases hi : i = i₀
      · subst hi
        simp only [θ, ↓reduceIte]
        rw [← hφ i, Circle.exp_eq_exp]
        exact ⟨-k, by push_cast; ring⟩
      · change Circle.exp (if i = i₀ then φ i - k * (2 * Real.pi) else φ i) = z i
        rw [ite_eq_right_of_eq_false _ _ (eq_false hi)]
        exact hφ i
    let D : Matrix N N ℂ := diagonal fun i ↦ (θ i : ℂ) * Complex.I
    have hD_skew : D ∈ skewAdjoint (Matrix N N ℂ) := by
      rw [skewAdjoint.mem_iff, star_eq_conjTranspose, diagonal_conjTranspose]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [D, Complex.conj_I]
      · simp [D, hij]
    let H : Matrix N N ℂ := (u : Matrix N N ℂ) * D * star (u : Matrix N N ℂ)
    refine ⟨H, skewAdjoint.conjugate hD_skew (u : Matrix N N ℂ), ?_, ?_⟩
    · have hu_mul : star (u : Matrix N N ℂ) * (u : Matrix N N ℂ) = 1 :=
        mem_unitaryGroup_iff'.mp u.property
      calc
        H.trace = (star (u : Matrix N N ℂ) * ((u : Matrix N N ℂ) * D)).trace := by
          simpa only [H, Matrix.mul_assoc] using
            Matrix.trace_mul_comm ((u : Matrix N N ℂ) * D) (star (u : Matrix N N ℂ))
        _ = D.trace := by rw [← Matrix.mul_assoc, hu_mul, Matrix.one_mul]
        _ = ∑ i : N, (θ i : ℂ) * Complex.I := trace_diagonal _
        _ = ((∑ i : N, θ i : ℝ) : ℂ) * Complex.I := by push_cast; rw [Finset.sum_mul]
        _ = 0 := by rw [hθ_sum, Complex.ofReal_zero, zero_mul]
    · have hexp_D : NormedSpace.exp D = (TauCeti.unitaryTorusHom N z : Matrix N N ℂ) := by
        rw [exp_diagonal, TauCeti.coe_unitaryTorusHom]
        refine congrArg diagonal (funext fun i ↦ ?_)
        simpa only [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Circle.coe_exp] using
          congrArg (fun w : Circle ↦ (w : ℂ)) (hθ_exp i)
      have hconj_exp : NormedSpace.exp H =
          (u : Matrix N N ℂ) * NormedSpace.exp D * star (u : Matrix N N ℂ) := by
        simpa only [H, ← map_inv, Unitary.val_toUnits_apply, ← Unitary.star_eq_inv,
          Unitary.coe_star] using Matrix.exp_units_conj (Unitary.toUnits u) D
      have hu_coe : (u : Matrix N N ℂ) * (TauCeti.unitaryTorusHom N z : Matrix N N ℂ) *
          star (u : Matrix N N ℂ) = (g : Matrix N N ℂ) := by
        simpa only [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star, gU] using
          congrArg Subtype.val hu
      rw [hconj_exp, hexp_D, hu_coe]

end SpecialUnitaryGroup

end SpecialUnitaryExponential

/-! ### 2. Curtis–Reiner Commutator Bounds in Frobenius Norm -/

section FrobeniusCommutatorBounds

open scoped Matrix.Norms.Frobenius

private lemma isStarNormal_of_mem_unitaryGroup {N : Type*} [Fintype N] [DecidableEq N]
    {A : Matrix N N ℂ} (hA : A ∈ unitaryGroup N ℂ) : IsStarNormal A := by
  refine ⟨?_⟩
  rw [Commute, SemiconjBy, mem_unitaryGroup_iff'.mp hA, mem_unitaryGroup_iff.mp hA]

private lemma frobenius_norm_sq_diagonal {𝕜 N : Type*} [SeminormedAddCommGroup 𝕜]
    [Fintype N] [DecidableEq N] (d : N → 𝕜) :
    ‖diagonal d‖ ^ 2 = ∑ k : N, ‖d k‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_norm_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hij
    simp [hij.symm]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- Under `Matrix.Norms.Frobenius`, commuting a diagonal matrix `diagonal d` with any matrix `X`
satisfies `‖diagonal d * X - X * diagonal d‖ ≤ √2 * ‖diagonal d‖ * ‖X‖`. -/
theorem frobenius_norm_diagonal_commutator_le {𝕜 N : Type*} [RCLike 𝕜] [Fintype N] [DecidableEq N]
    (d : N → 𝕜) (X : Matrix N N 𝕜) :
    ‖diagonal d * X - X * diagonal d‖ ≤ Real.sqrt 2 * ‖diagonal d‖ * ‖X‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have hsq_rhs : (Real.sqrt 2 * ‖diagonal d‖ * ‖X‖) ^ 2 =
      2 * (∑ k : N, ‖d k‖ ^ 2) * ∑ i : N, ∑ j : N, ‖X i j‖ ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), frobenius_norm_sq_diagonal,
      frobenius_norm_sq_eq_sum_norm_sq]
  rw [hsq_rhs, frobenius_norm_sq_eq_sum_norm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hentry : (diagonal d * X - X * diagonal d) i j = (d i - d j) * X i j := by
    simp [diagonal_mul, mul_diagonal, sub_mul, mul_comm (X i j) (d j)]
  rw [hentry, norm_mul, mul_pow]
  by_cases hij : i = j
  · subst hij
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul]
    positivity
  · have hpair : ‖d i‖ ^ 2 + ‖d j‖ ^ 2 ≤ ∑ k : N, ‖d k‖ ^ 2 := by
      have hsub : ({i, j} : Finset N) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k : N ↦ ‖d k‖ ^ 2)
        hsub fun k _ _ ↦ sq_nonneg ‖d k‖
      simpa [Finset.sum_pair hij] using hle
    have hdiff : ‖d i - d j‖ ^ 2 ≤ 2 * ∑ k : N, ‖d k‖ ^ 2 := by
      have htri : ‖d i - d j‖ ≤ ‖d i‖ + ‖d j‖ := norm_sub_le _ _
      have hsq : ‖d i - d j‖ ^ 2 ≤ (‖d i‖ + ‖d j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h2 : (‖d i‖ + ‖d j‖) ^ 2 ≤ 2 * (‖d i‖ ^ 2 + ‖d j‖ ^ 2) := by
        nlinarith [sq_nonneg (‖d i‖ - ‖d j‖)]
      linarith
    exact mul_le_mul_of_nonneg_right hdiff (sq_nonneg _)

/-- Under `Matrix.Norms.Frobenius`, for a complex normal matrix `A` and any matrix `X`,
`‖A * X - X * A‖ ≤ √2 * ‖A‖ * ‖X‖`. -/
theorem frobenius_norm_commutator_le_of_isStarNormal {N : Type*} [Fintype N] [DecidableEq N]
    (A X : Matrix N N ℂ) [IsStarNormal A] :
    ‖A * X - X * A‖ ≤ Real.sqrt 2 * ‖A‖ * ‖X‖ := by
  obtain ⟨U, hU, d, hd⟩ := exists_mem_unitaryGroup_star_mul_mul_eq_diagonal A
  let u : unitaryGroup N ℂ := ⟨U, hU⟩
  let uInv : unitaryGroup N ℂ := star u
  have hconj (M : Matrix N N ℂ) : ‖star U * M * U‖ = ‖M‖ := by
    have h1 : star U = (uInv : Matrix N N ℂ) := rfl
    have h2 : U = (uInv : Matrix N N ℂ)ᴴ := by simp [uInv, u, star_eq_conjTranspose]
    rw [h1, h2]
    exact UnitaryGroup.frobenius_norm_conj uInv M
  have hu_mul : U * star U = 1 := mem_unitaryGroup_iff.mp hU
  let X' : Matrix N N ℂ := star U * X * U
  have hcomm : star U * (A * X - X * A) * U = diagonal d * X' - X' * diagonal d := by
    have h1 : star U * (A * X) * U = diagonal d * X' := by
      calc
        star U * (A * X) * U = star U * A * (U * star U) * X * U := by
          simp only [Matrix.mul_assoc, hu_mul, Matrix.one_mul]
        _ = (star U * A * U) * (star U * X * U) := by simp only [Matrix.mul_assoc]
        _ = diagonal d * X' := by rw [hd]
    have h2 : star U * (X * A) * U = X' * diagonal d := by
      calc
        star U * (X * A) * U = star U * X * (U * star U) * A * U := by
          simp only [Matrix.mul_assoc, hu_mul, Matrix.one_mul]
        _ = (star U * X * U) * (star U * A * U) := by simp only [Matrix.mul_assoc]
        _ = X' * diagonal d := by rw [hd]
    rw [Matrix.mul_sub, Matrix.sub_mul, h1, h2]
  calc
    ‖A * X - X * A‖ = ‖star U * (A * X - X * A) * U‖ := (hconj _).symm
    _ = ‖diagonal d * X' - X' * diagonal d‖ := congrArg norm hcomm
    _ ≤ Real.sqrt 2 * ‖diagonal d‖ * ‖X'‖ := frobenius_norm_diagonal_commutator_le d X'
    _ = Real.sqrt 2 * ‖A‖ * ‖X‖ := by rw [← hd, hconj A, hconj X]

/-- Under `Matrix.Norms.Frobenius`, for a complex normal matrix `A` and any matrix `X`,
`‖A * X - X * A‖ ≤ √2 * ‖A - 1‖ * ‖X - 1‖`. -/
theorem frobenius_norm_commutator_sub_one_le_of_isStarNormal {N : Type*} [Fintype N]
    [DecidableEq N] (A X : Matrix N N ℂ) [IsStarNormal A] :
    ‖A * X - X * A‖ ≤ Real.sqrt 2 * ‖A - 1‖ * ‖X - 1‖ := by
  have hsub_normal : IsStarNormal (A - 1) := by
    refine ⟨?_⟩
    rw [Commute, SemiconjBy, star_sub, star_one]
    simp only [sub_mul, mul_sub, one_mul, mul_one, star_comm_self']
    abel
  have hid : A * X - X * A = (A - 1) * (X - 1) - (X - 1) * (A - 1) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one]
    abel
  rw [hid]
  exact frobenius_norm_commutator_le_of_isStarNormal (A - 1) (X - 1)

/-- Unbundled Curtis–Reiner commutator bound under `Matrix.Norms.Frobenius`: for unitary matrices
`A, B : Matrix N N ℂ`, `‖A * B * Aᴴ * Bᴴ - 1‖ ≤ √2 * ‖A - 1‖ * ‖B - 1‖`. -/
theorem frobenius_norm_commutator_sub_one_le_of_mem_unitaryGroup {N : Type*} [Fintype N]
    [DecidableEq N] {A B : Matrix N N ℂ} (hA : A ∈ unitaryGroup N ℂ)
    (hB : B ∈ unitaryGroup N ℂ) :
    ‖A * B * Aᴴ * Bᴴ - 1‖ ≤ Real.sqrt 2 * ‖A - 1‖ * ‖B - 1‖ := by
  have : IsStarNormal A := isStarNormal_of_mem_unitaryGroup hA
  let BA : unitaryGroup N ℂ := ⟨B, hB⟩ * ⟨A, hA⟩
  have hBA_coe : (BA : Matrix N N ℂ) = B * A := rfl
  have hconjA : Aᴴ * A = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hA
  have hconjB : Bᴴ * B = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hB
  have hmul : (A * B * Aᴴ * Bᴴ - 1) * (BA : Matrix N N ℂ) = A * B - B * A := by
    rw [hBA_coe, sub_mul, one_mul, Matrix.mul_assoc (A * B * Aᴴ) Bᴴ (B * A),
      ← Matrix.mul_assoc Bᴴ B A, hconjB, Matrix.one_mul, Matrix.mul_assoc (A * B) Aᴴ A,
      hconjA, Matrix.mul_one]
  calc
    ‖A * B * Aᴴ * Bᴴ - 1‖ = ‖(A * B * Aᴴ * Bᴴ - 1) * (BA : Matrix N N ℂ)‖ :=
      (UnitaryGroup.frobenius_norm_mul_right BA _).symm
    _ = ‖A * B - B * A‖ := congrArg norm hmul
    _ ≤ Real.sqrt 2 * ‖A - 1‖ * ‖B - 1‖ :=
      frobenius_norm_commutator_sub_one_le_of_isStarNormal A B

namespace UnitaryGroup

/-- Curtis–Reiner commutator bound under `Matrix.Norms.Frobenius` on `Matrix.unitaryGroup N ℂ`:
`‖((A * B * A⁻¹ * B⁻¹ : unitaryGroup N ℂ) : Matrix N N ℂ) - 1‖ ≤ √2 * ‖A - 1‖ * ‖B - 1‖`. -/
theorem frobenius_norm_commutator_sub_one_le {N : Type*} [Fintype N] [DecidableEq N]
    (A B : unitaryGroup N ℂ) :
    ‖((A * B * A⁻¹ * B⁻¹ : unitaryGroup N ℂ) : Matrix N N ℂ) - 1‖ ≤
      Real.sqrt 2 * ‖(A : Matrix N N ℂ) - 1‖ * ‖(B : Matrix N N ℂ) - 1‖ := by
  have hcoe : ((A * B * A⁻¹ * B⁻¹ : unitaryGroup N ℂ) : Matrix N N ℂ) =
      (A : Matrix N N ℂ) * (B : Matrix N N ℂ) * (A : Matrix N N ℂ)ᴴ * (B : Matrix N N ℂ)ᴴ := by
    simp [← star_eq_conjTranspose]
  rw [hcoe]
  exact frobenius_norm_commutator_sub_one_le_of_mem_unitaryGroup A.property B.property

private lemma frobenius_norm_sub_one_sq_ge_two_mul_card_of_diag_zero {N : Type*}
    [Fintype N] [DecidableEq N] (B : unitaryGroup N ℂ) (S : Finset N)
    (hdiag : ∀ i ∈ S, (B : Matrix N N ℂ) i i = 0) :
    2 * (S.card : ℝ) ≤ ‖(B : Matrix N N ℂ) - 1‖ ^ 2 := by
  have hrow_eq : ∀ i ∈ S, ∑ j : N, Complex.normSq (((B : Matrix N N ℂ) - 1) i j) = 2 := by
    intro i hiS
    have hBii : (B : Matrix N N ℂ) i i = 0 := hdiag i hiS
    have hrow_sum : ∑ j : N, Complex.normSq ((B : Matrix N N ℂ) i j) = 1 := by
      have h1 := congrFun (congrFun (mem_unitaryGroup_iff.mp B.property) i) i
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
      have hre := congrArg Complex.re h1
      simp only [Matrix.star_apply, Complex.star_def, Complex.mul_conj, Complex.one_re] at hre
      simpa only [Complex.re_sum, Complex.ofReal_re] using hre
    have hrow_erase : ∑ j ∈ Finset.univ.erase i, Complex.normSq ((B : Matrix N N ℂ) i j) = 1 := by
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun j : N ↦ Complex.normSq ((B : Matrix N N ℂ) i j)) (Finset.mem_univ i)
      rw [hBii, map_zero, zero_add] at hsplit
      exact hsplit.trans hrow_sum
    rw [← Finset.add_sum_erase Finset.univ
      (fun j : N ↦ Complex.normSq (((B : Matrix N N ℂ) - 1) i j)) (Finset.mem_univ i)]
    have hii_sub : Complex.normSq (((B : Matrix N N ℂ) - 1) i i) = 1 := by simp [hBii]
    have hoff_sub : ∑ j ∈ Finset.univ.erase i, Complex.normSq (((B : Matrix N N ℂ) - 1) i j) =
        ∑ j ∈ Finset.univ.erase i, Complex.normSq ((B : Matrix N N ℂ) i j) :=
      Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.ne_of_mem_erase hj).symm]
    rw [hii_sub, hoff_sub, hrow_erase]
    norm_num
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  have hsub : ∑ i ∈ S, ∑ j : N, Complex.normSq (((B : Matrix N N ℂ) - 1) i j) ≤
      ∑ i : N, ∑ j : N, Complex.normSq (((B : Matrix N N ℂ) - 1) i j) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  calc
    2 * (S.card : ℝ) = ∑ _i ∈ S, (2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ i ∈ S, ∑ j : N, Complex.normSq (((B : Matrix N N ℂ) - 1) i j) :=
      Finset.sum_congr rfl fun i hi ↦ (hrow_eq i hi).symm
    _ ≤ ∑ i : N, ∑ j : N, Complex.normSq (((B : Matrix N N ℂ) - 1) i j) := hsub

/-- Curtis–Reiner commuting-commutator rigidity under `Matrix.Norms.Frobenius`: if
`A, B : unitaryGroup N ℂ` satisfy `Commute A (A * B * A⁻¹ * B⁻¹)` and
`‖(B : Matrix N N ℂ) - 1‖ < 2`, then `Commute A B`. -/
theorem commute_of_commute_commutator {N : Type*} [Fintype N] [DecidableEq N]
    {A B : unitaryGroup N ℂ} (hcomm : Commute A (A * B * A⁻¹ * B⁻¹))
    (hB : ‖(B : Matrix N N ℂ) - 1‖ < 2) : Commute A B := by
  by_contra hnc
  let C : unitaryGroup N ℂ := A * B * A⁻¹ * B⁻¹
  have hC_ne : C ≠ 1 := fun h1 ↦ hnc (by
    rw [Commute, SemiconjBy]
    calc
      A * B = C * (B * A) := by simp [C, mul_assoc]
      _ = B * A := by rw [h1, one_mul])
  let fam : Bool → Matrix N N ℂ := fun b ↦ if b then (A : Matrix N N ℂ) else (C : Matrix N N ℂ)
  have hnorm : ∀ b, IsStarNormal (fam b) := fun b ↦ by
    cases b
    · exact isStarNormal_of_mem_unitaryGroup C.property
    · exact isStarNormal_of_mem_unitaryGroup A.property
  have hpair : Pairwise fun b₁ b₂ ↦ Commute (fam b₁) (fam b₂) := by
    intro b₁ b₂ hne
    have hAC : Commute (A : Matrix N N ℂ) (C : Matrix N N ℂ) := by
      simpa only [C, Commute, SemiconjBy, Submonoid.coe_mul] using congrArg Subtype.val hcomm.eq
    cases b₁ <;> cases b₂ <;> first | exact (hne rfl).elim | exact hAC | exact hAC.symm
  obtain ⟨U, hU, d, hd⟩ := TauCeti.exists_mem_unitaryGroup_forall_star_mul_mul_eq_diagonal
    fam hnorm hpair
  let u : unitaryGroup N ℂ := ⟨U, hU⟩
  let A' : unitaryGroup N ℂ := u⁻¹ * A * u
  let B' : unitaryGroup N ℂ := u⁻¹ * B * u
  let C' : unitaryGroup N ℂ := u⁻¹ * C * u
  let α : N → ℂ := d true
  let γ : N → ℂ := d false
  have hA'_diag : (A' : Matrix N N ℂ) = diagonal α := by
    simpa [A', fam, u, ← Unitary.star_eq_inv] using hd true
  have hC'_diag : (C' : Matrix N N ℂ) = diagonal γ := by
    simpa [C', fam, u, ← Unitary.star_eq_inv] using hd false
  have hC'_eq : C' = A' * B' * A'⁻¹ * B'⁻¹ := by simp only [C', A', B', C]; group
  have hCB' : C' * B' = A' * B' * A'⁻¹ := by rw [hC'_eq]; group
  have hC'_ne : C' ≠ 1 := fun h1 ↦ hC_ne (by
    have hconj : u * C' * u⁻¹ = C := by simp only [C']; group
    rw [← hconj, h1, mul_one, mul_inv_cancel])
  have hdiag_vanish : ∀ i : N, γ i ≠ 1 → (B' : Matrix N N ℂ) i i = 0 := by
    intro i hγi
    have hii := congrFun (congrFun (congrArg Subtype.val hCB') i) i
    have hlhs : ((C' * B' : unitaryGroup N ℂ) : Matrix N N ℂ) i i =
        γ i * (B' : Matrix N N ℂ) i i := by
      rw [Submonoid.coe_mul, hC'_diag, diagonal_mul]
    have hA'_inv : ((A'⁻¹ : unitaryGroup N ℂ) : Matrix N N ℂ) =
        diagonal fun k ↦ star (α k) := by
      rw [UnitaryGroup.inv_val, hA'_diag, star_eq_conjTranspose, diagonal_conjTranspose]; rfl
    have hα_unit : α i * star (α i) = 1 := by
      have h1 := congrFun (congrFun (congrArg Subtype.val (mul_inv_cancel A')) i) i
      rw [Submonoid.coe_mul, hA'_diag, hA'_inv, diagonal_mul_diagonal,
        UnitaryGroup.one_val, Matrix.one_apply_eq] at h1
      simpa using h1
    have hrhs : ((A' * B' * A'⁻¹ : unitaryGroup N ℂ) : Matrix N N ℂ) i i =
        (B' : Matrix N N ℂ) i i := by
      rw [Submonoid.coe_mul, Submonoid.coe_mul, hA'_diag, hA'_inv, Matrix.mul_assoc,
        diagonal_mul, mul_diagonal]
      calc
        α i * ((B' : Matrix N N ℂ) i i * star (α i))
            = (α i * star (α i)) * (B' : Matrix N N ℂ) i i := by ring
        _ = (B' : Matrix N N ℂ) i i := by rw [hα_unit, one_mul]
    rw [hlhs, hrhs] at hii
    have hmul0 : (γ i - 1) * (B' : Matrix N N ℂ) i i = 0 := by linear_combination hii
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hγi)
  let S : Finset N := Finset.univ.filter fun i ↦ γ i ≠ 1
  have hdet_C' : (C' : Matrix N N ℂ).det = 1 := by
    have hA'det : IsUnit (A' : Matrix N N ℂ).det := UnitaryGroup.det_isUnit A'
    have hB'det : IsUnit (B' : Matrix N N ℂ).det := UnitaryGroup.det_isUnit B'
    have hinv_det (X : unitaryGroup N ℂ) :
        ((X⁻¹ : unitaryGroup N ℂ) : Matrix N N ℂ).det = ((X : Matrix N N ℂ).det)⁻¹ := by
      have h := congrArg det (congrArg Subtype.val (mul_inv_cancel X))
      rw [Submonoid.coe_mul, det_mul, UnitaryGroup.one_val, det_one] at h
      exact eq_inv_of_mul_eq_one_right h
    rw [hC'_eq, Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul, det_mul, det_mul, det_mul,
      hinv_det A', hinv_det B']
    calc
      (A' : Matrix N N ℂ).det * (B' : Matrix N N ℂ).det *
          ((A' : Matrix N N ℂ).det)⁻¹ * ((B' : Matrix N N ℂ).det)⁻¹
          = ((A' : Matrix N N ℂ).det * ((A' : Matrix N N ℂ).det)⁻¹) *
              ((B' : Matrix N N ℂ).det * ((B' : Matrix N N ℂ).det)⁻¹) := by ring
      _ = 1 := by rw [hA'det.mul_inv_cancel, hB'det.mul_inv_cancel, mul_one]
  have hprod_S : ∏ i ∈ S, γ i = 1 := by
    have hprod_univ : ∏ i : N, γ i = 1 := by simpa [hC'_diag, det_diagonal] using hdet_C'
    have hsub : ∏ i ∈ S, γ i = ∏ i : N, γ i :=
      Finset.prod_subset (Finset.filter_subset _ _) fun i _ hiS ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hiS
        exact hiS
    exact hsub.trans hprod_univ
  have hS_ne_empty : S ≠ ∅ := by
    intro hS0
    apply hC'_ne
    ext i j
    have hγi : γ i = 1 := by
      by_contra hne
      have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      rw [hS0] at hi
      exact Finset.notMem_empty i hi
    rw [hC'_diag, UnitaryGroup.one_val]
    by_cases hij : i = j
    · subst hij; simp [hγi]
    · simp [hij]
  have hS_ne_one : S.card ≠ 1 := by
    intro hS1
    obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hS1
    have hi₀_mem : i₀ ∈ S := by rw [hi₀]; exact Finset.mem_singleton_self i₀
    have hγi₀ : γ i₀ ≠ 1 := (Finset.mem_filter.mp hi₀_mem).2
    exact hγi₀ (by simpa [hi₀] using hprod_S)
  have hS_ge_two : 2 ≤ S.card := by
    have hS0 : S.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.ne_empty_iff_nonempty.mp hS_ne_empty)
    omega
  have hB'_norm_eq : ‖(B' : Matrix N N ℂ) - 1‖ = ‖(B : Matrix N N ℂ) - 1‖ := by
    let uInv : unitaryGroup N ℂ := star u
    have h1 : (B' : Matrix N N ℂ) - 1 =
        (uInv : Matrix N N ℂ) * ((B : Matrix N N ℂ) - 1) * (uInv : Matrix N N ℂ)ᴴ := by
      have hu_conj : (uInv : Matrix N N ℂ)ᴴ = U := by simp [uInv, u, star_eq_conjTranspose]
      rw [hu_conj]
      simp only [B', Submonoid.coe_mul, UnitaryGroup.inv_val, Unitary.coe_star, uInv, u,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, mem_unitaryGroup_iff'.mp hU]
    rw [h1]
    exact frobenius_norm_conj uInv _
  have hge4 : 4 ≤ ‖(B : Matrix N N ℂ) - 1‖ ^ 2 := by
    rw [← hB'_norm_eq]
    have h2S := frobenius_norm_sub_one_sq_ge_two_mul_card_of_diag_zero B' S fun i hiS ↦
      hdiag_vanish i (Finset.mem_filter.mp hiS).2
    have hS2 : (2 : ℝ) ≤ S.card := by exact_mod_cast hS_ge_two
    linarith
  nlinarith [norm_nonneg ((B : Matrix N N ℂ) - 1)]

/-- Commutator-equation form of Curtis–Reiner rigidity under `Matrix.Norms.Frobenius`. -/
theorem commutator_eq_one_of_commutator_commutator_eq_one {N : Type*} [Fintype N] [DecidableEq N]
    {A B : unitaryGroup N ℂ}
    (hcomm : A * (A * B * A⁻¹ * B⁻¹) * A⁻¹ * (A * B * A⁻¹ * B⁻¹)⁻¹ = 1)
    (hB : ‖(B : Matrix N N ℂ) - 1‖ < 2) : A * B * A⁻¹ * B⁻¹ = 1 := by
  have hAB : Commute A B := by
    refine commute_of_commute_commutator ?_ hB
    rw [Commute, SemiconjBy]
    calc
      A * (A * B * A⁻¹ * B⁻¹) =
          (A * (A * B * A⁻¹ * B⁻¹) * A⁻¹ * (A * B * A⁻¹ * B⁻¹)⁻¹) *
            ((A * B * A⁻¹ * B⁻¹) * A) := by group
      _ = (A * B * A⁻¹ * B⁻¹) * A := by rw [hcomm, one_mul]
  rw [Commute, SemiconjBy] at hAB
  rw [hAB]
  group

end UnitaryGroup

/-- Unbundled matrix form of Curtis–Reiner rigidity under `Matrix.Norms.Frobenius`: for unitary
matrices `A, B : Matrix N N ℂ`, if `Commute A (A * B * Aᴴ * Bᴴ)` and `‖B - 1‖ < 2`, then
`Commute A B`. -/
theorem commute_of_commute_commutator_of_mem_unitaryGroup {N : Type*} [Fintype N] [DecidableEq N]
    {A B : Matrix N N ℂ} (hA : A ∈ unitaryGroup N ℂ) (hB : B ∈ unitaryGroup N ℂ)
    (hcomm : Commute A (A * B * Aᴴ * Bᴴ)) (hB_norm : ‖B - 1‖ < 2) : Commute A B := by
  let uA : unitaryGroup N ℂ := ⟨A, hA⟩
  let uB : unitaryGroup N ℂ := ⟨B, hB⟩
  have hcomm_u : Commute uA (uA * uB * uA⁻¹ * uB⁻¹) := by
    apply Subtype.ext
    simpa [uA, uB, ← star_eq_conjTranspose] using hcomm.eq
  have hres := UnitaryGroup.commute_of_commute_commutator hcomm_u hB_norm
  exact congrArg Subtype.val hres.eq

end FrobeniusCommutatorBounds

/-! ### 3. Center Balls, Centralizer Inequality, and Finite-Subgroup Abelianness -/

section FrobeniusCenterBall

open scoped Matrix.Norms.Frobenius

namespace UnitaryGroup

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The open Frobenius ball of radius `1 / √2` centered at `c` inside a subgroup
`K ≤ Matrix.unitaryGroup N ℂ`. -/
def centerBallAt (K : Subgroup (unitaryGroup N ℂ)) (c : K) : Set K :=
  {g : K | ‖(g : Matrix N N ℂ) - (c : Matrix N N ℂ)‖ < 1 / Real.sqrt 2}

/-- Unfolding identity for `Matrix.UnitaryGroup.centerBallAt`. -/
theorem centerBallAt_def (K : Subgroup (unitaryGroup N ℂ)) (c : K) :
    centerBallAt K c = {g : K | ‖(g : Matrix N N ℂ) - (c : Matrix N N ℂ)‖ < 1 / Real.sqrt 2} :=
  rfl

/-- Membership characterization for `Matrix.UnitaryGroup.centerBallAt`. -/
@[simp, grind =]
theorem mem_centerBallAt_iff {K : Subgroup (unitaryGroup N ℂ)} {c g : K} :
    g ∈ centerBallAt K c ↔ ‖(g : Matrix N N ℂ) - (c : Matrix N N ℂ)‖ < 1 / Real.sqrt 2 :=
  Iff.rfl

/-- The **center ball** of a subgroup `K ≤ Matrix.unitaryGroup N ℂ`: the union of the open
Frobenius balls of radius `1 / √2` centered at elements of `Subgroup.center K`. -/
def centerBall (K : Subgroup (unitaryGroup N ℂ)) : Set K :=
  {g : K | ∃ c ∈ Subgroup.center K, ‖(g : Matrix N N ℂ) - (c : Matrix N N ℂ)‖ < 1 / Real.sqrt 2}

/-- Unfolding identity for `Matrix.UnitaryGroup.centerBall`. -/
theorem centerBall_def (K : Subgroup (unitaryGroup N ℂ)) :
    centerBall K =
      {g : K | ∃ c ∈ Subgroup.center K,
        ‖(g : Matrix N N ℂ) - (c : Matrix N N ℂ)‖ < 1 / Real.sqrt 2} :=
  rfl

/-- Membership characterization for `Matrix.UnitaryGroup.centerBall`. -/
@[simp, grind =]
theorem mem_centerBall_iff {K : Subgroup (unitaryGroup N ℂ)} {g : K} :
    g ∈ centerBall K ↔
      ∃ c ∈ Subgroup.center K, ‖(g : Matrix N N ℂ) - (c : Matrix N N ℂ)‖ < 1 / Real.sqrt 2 :=
  Iff.rfl

/-- `Matrix.UnitaryGroup.centerBall K` is the union of `centerBallAt K c` over the center of
`K`. -/
theorem centerBall_eq_biUnion_centerBallAt (K : Subgroup (unitaryGroup N ℂ)) :
    centerBall K = ⋃ c ∈ Subgroup.center K, centerBallAt K c := by
  ext g
  simp

private lemma centerDistSet_nonempty (K : Subgroup (unitaryGroup N ℂ)) (g : K) :
    ((fun c : K ↦ ‖(g : Matrix N N ℂ) - (c : Matrix N N ℂ)‖) ''
      (Subgroup.center K : Set K)).Nonempty :=
  ⟨‖(g : Matrix N N ℂ) - 1‖, 1, Subgroup.one_mem _, rfl⟩

private lemma centerDistSet_bddBelow (K : Subgroup (unitaryGroup N ℂ)) (g : K) :
    BddBelow ((fun c : K ↦ ‖(g : Matrix N N ℂ) - (c : Matrix N N ℂ)‖) ''
      (Subgroup.center K : Set K)) :=
  ⟨0, by rintro _ ⟨c, _, rfl⟩; exact norm_nonneg _⟩

/-- Infimum distance characterization of `Matrix.UnitaryGroup.centerBall K`. -/
theorem mem_centerBall_iff_sInf_lt {K : Subgroup (unitaryGroup N ℂ)} {g : K} :
    g ∈ centerBall K ↔
      sInf ((fun c : K ↦ ‖(g : Matrix N N ℂ) - (c : Matrix N N ℂ)‖) ''
        (Subgroup.center K : Set K)) < 1 / Real.sqrt 2 := by
  rw [mem_centerBall_iff, csInf_lt_iff (centerDistSet_bddBelow K g) (centerDistSet_nonempty K g)]
  constructor
  · rintro ⟨c, hc, hlt⟩
    exact ⟨_, ⟨c, hc, rfl⟩, hlt⟩
  · rintro ⟨_, ⟨c, hc, rfl⟩, hlt⟩
    exact ⟨c, hc, hlt⟩

/-- The identity lies in `Matrix.UnitaryGroup.centerBall K`. -/
theorem one_mem_centerBall (K : Subgroup (unitaryGroup N ℂ)) : (1 : K) ∈ centerBall K := by
  refine mem_centerBall_iff.mpr ⟨1, Subgroup.one_mem _, ?_⟩
  rw [sub_self, norm_zero]
  positivity

/-- Inversion preserves `Matrix.UnitaryGroup.centerBall K`. -/
theorem inv_mem_centerBall {K : Subgroup (unitaryGroup N ℂ)} {g : K} (hg : g ∈ centerBall K) :
    g⁻¹ ∈ centerBall K := by
  obtain ⟨c, hc, hlt⟩ := mem_centerBall_iff.mp hg
  refine mem_centerBall_iff.mpr ⟨c⁻¹, inv_mem hc, ?_⟩
  have hmul : ((g : unitaryGroup N ℂ) : Matrix N N ℂ) *
      (((g⁻¹ : K) : Matrix N N ℂ) - ((c⁻¹ : K) : Matrix N N ℂ)) *
      ((c : unitaryGroup N ℂ) : Matrix N N ℂ) =
      (c : Matrix N N ℂ) - (g : Matrix N N ℂ) := by
    have hg1 : ((g : unitaryGroup N ℂ) : Matrix N N ℂ) * ((g⁻¹ : K) : Matrix N N ℂ) = 1 := by
      simpa only [Subgroup.coe_mul, Submonoid.coe_mul, OneMemClass.coe_one] using
        congrArg (fun x : K ↦ (x : Matrix N N ℂ)) (mul_inv_cancel g)
    have hc1 : ((c⁻¹ : K) : Matrix N N ℂ) * ((c : unitaryGroup N ℂ) : Matrix N N ℂ) = 1 := by
      simpa only [Subgroup.coe_mul, Submonoid.coe_mul, OneMemClass.coe_one] using
        congrArg (fun x : K ↦ (x : Matrix N N ℂ)) (inv_mul_cancel c)
    rw [mul_sub, sub_mul, hg1, Matrix.one_mul,
      Matrix.mul_assoc ((g : unitaryGroup N ℂ) : Matrix N N ℂ)
        ((c⁻¹ : K) : Matrix N N ℂ), hc1, Matrix.mul_one]
  have hnorm : ‖((g⁻¹ : K) : Matrix N N ℂ) - ((c⁻¹ : K) : Matrix N N ℂ)‖ =
      ‖(g : Matrix N N ℂ) - (c : Matrix N N ℂ)‖ := by
    calc
      ‖((g⁻¹ : K) : Matrix N N ℂ) - ((c⁻¹ : K) : Matrix N N ℂ)‖
          = ‖((g : unitaryGroup N ℂ) : Matrix N N ℂ) *
              (((g⁻¹ : K) : Matrix N N ℂ) - ((c⁻¹ : K) : Matrix N N ℂ)) *
              ((c : unitaryGroup N ℂ) : Matrix N N ℂ)‖ := by
            rw [frobenius_norm_mul_right (c : unitaryGroup N ℂ),
              frobenius_norm_mul_left (g : unitaryGroup N ℂ)]
      _ = ‖(c : Matrix N N ℂ) - (g : Matrix N N ℂ)‖ := congrArg norm hmul
      _ = ‖(g : Matrix N N ℂ) - (c : Matrix N N ℂ)‖ := norm_sub_rev _ _
  rwa [hnorm]

/-- Inversion invariance equivalence for `Matrix.UnitaryGroup.centerBall K`. -/
theorem inv_mem_centerBall_iff {K : Subgroup (unitaryGroup N ℂ)} {g : K} :
    g⁻¹ ∈ centerBall K ↔ g ∈ centerBall K :=
  ⟨fun h ↦ by simpa only [inv_inv] using inv_mem_centerBall h, inv_mem_centerBall⟩

/-- Conjugation by any element of `K` preserves `Matrix.UnitaryGroup.centerBall K`. -/
theorem conj_mem_centerBall {K : Subgroup (unitaryGroup N ℂ)} {g : K} (h : K)
    (hg : g ∈ centerBall K) : h * g * h⁻¹ ∈ centerBall K := by
  obtain ⟨c, hc, hlt⟩ := mem_centerBall_iff.mp hg
  refine mem_centerBall_iff.mpr ⟨c, hc, ?_⟩
  have hcc : h * c * h⁻¹ = c := by
    rw [Subgroup.mem_center_iff] at hc
    rw [hc h, mul_assoc, mul_inv_cancel, mul_one]
  have hcoe : ((h * g * h⁻¹ : K) : Matrix N N ℂ) - (c : Matrix N N ℂ) =
      ((h : unitaryGroup N ℂ) : Matrix N N ℂ) * ((g : Matrix N N ℂ) - (c : Matrix N N ℂ)) *
      ((h : unitaryGroup N ℂ) : Matrix N N ℂ)ᴴ := by
    conv_lhs => rw [← hcc]
    simp [mul_sub, sub_mul, ← star_eq_conjTranspose]
  rw [hcoe, frobenius_norm_conj (h : unitaryGroup N ℂ)]
  exact hlt

/-- Conjugation invariance equivalence for `Matrix.UnitaryGroup.centerBall K`. -/
theorem conj_mem_centerBall_iff {K : Subgroup (unitaryGroup N ℂ)} {g h : K} :
    h * g * h⁻¹ ∈ centerBall K ↔ g ∈ centerBall K :=
  ⟨fun hconj ↦ by simpa [mul_assoc] using conj_mem_centerBall h⁻¹ hconj, conj_mem_centerBall h⟩

private lemma commutator_center_shift_eq {G : Type*} [Group G] (g h c₁ c₂ : G)
    (hc₁ : c₁ ∈ Subgroup.center G) (hc₂ : c₂ ∈ Subgroup.center G) :
    (c₁⁻¹ * g) * (c₂⁻¹ * h) * (c₁⁻¹ * g)⁻¹ * (c₂⁻¹ * h)⁻¹ = g * h * g⁻¹ * h⁻¹ := by
  rw [Subgroup.mem_center_iff] at hc₁ hc₂
  have hstep1 : (c₁⁻¹ * g) * (c₂⁻¹ * h) * (c₁⁻¹ * g)⁻¹ = g * (c₂⁻¹ * h) * g⁻¹ := by
    rw [_root_.mul_inv_rev, inv_inv]
    calc
      (c₁⁻¹ * g) * (c₂⁻¹ * h) * (g⁻¹ * c₁)
          = c₁⁻¹ * (g * (c₂⁻¹ * h) * g⁻¹ * c₁) := by simp only [mul_assoc]
      _ = c₁⁻¹ * (c₁ * (g * (c₂⁻¹ * h) * g⁻¹)) := by rw [← hc₁ (g * (c₂⁻¹ * h) * g⁻¹)]
      _ = g * (c₂⁻¹ * h) * g⁻¹ := by rw [← mul_assoc, inv_mul_cancel, one_mul]
  rw [hstep1]
  calc
    g * (c₂⁻¹ * h) * g⁻¹ * (c₂⁻¹ * h)⁻¹
        = g * (c₂⁻¹ * (h * g⁻¹ * h⁻¹ * c₂)) := by simp only [_root_.mul_inv_rev, inv_inv, mul_assoc]
    _ = g * (c₂⁻¹ * (c₂ * (h * g⁻¹ * h⁻¹))) := by rw [← hc₂ (h * g⁻¹ * h⁻¹)]
    _ = g * h * g⁻¹ * h⁻¹ := by
      rw [← mul_assoc c₂⁻¹ c₂, inv_mul_cancel, one_mul]
      simp only [mul_assoc]

private lemma frobenius_norm_inv_mul_sub_one {K : Subgroup (unitaryGroup N ℂ)} (c g : K) :
    ‖((c⁻¹ * g : K) : Matrix N N ℂ) - 1‖ = ‖(g : Matrix N N ℂ) - (c : Matrix N N ℂ)‖ := by
  have hmul : ((c : unitaryGroup N ℂ) : Matrix N N ℂ) * (((c⁻¹ * g : K) : Matrix N N ℂ) - 1) =
      (g : Matrix N N ℂ) - (c : Matrix N N ℂ) := by
    have hc1 : ((c : unitaryGroup N ℂ) : Matrix N N ℂ) * ((c⁻¹ * g : K) : Matrix N N ℂ) =
        (g : Matrix N N ℂ) := by
      simpa only [← Submonoid.coe_mul] using
        congrArg (fun x : K ↦ (x : Matrix N N ℂ)) (mul_inv_cancel_left c g)
    rw [mul_sub, hc1, mul_one]
  calc
    ‖((c⁻¹ * g : K) : Matrix N N ℂ) - 1‖ =
        ‖((c : unitaryGroup N ℂ) : Matrix N N ℂ) * (((c⁻¹ * g : K) : Matrix N N ℂ) - 1)‖ :=
      (frobenius_norm_mul_left (c : unitaryGroup N ℂ) _).symm
    _ = ‖(g : Matrix N N ℂ) - (c : Matrix N N ℂ)‖ := congrArg norm hmul

/-- Pointwise central-shift commutator estimate under `Matrix.Norms.Frobenius`. -/
theorem frobenius_norm_commutator_sub_one_le_of_mem_center {K : Subgroup (unitaryGroup N ℂ)}
    (g h : K) {c₁ c₂ : K} (hc₁ : c₁ ∈ Subgroup.center K) (hc₂ : c₂ ∈ Subgroup.center K) :
    ‖((g * h * g⁻¹ * h⁻¹ : K) : Matrix N N ℂ) - 1‖ ≤
      Real.sqrt 2 * ‖(g : Matrix N N ℂ) - (c₁ : Matrix N N ℂ)‖ *
        ‖(h : Matrix N N ℂ) - (c₂ : Matrix N N ℂ)‖ := by
  have hcomm := commutator_center_shift_eq g h c₁ c₂ hc₁ hc₂
  have hbd := frobenius_norm_commutator_sub_one_le
    ((c₁⁻¹ * g : K) : unitaryGroup N ℂ) ((c₂⁻¹ * h : K) : unitaryGroup N ℂ)
  have hcoe_comm :
      (((c₁⁻¹ * g : K) : unitaryGroup N ℂ) * ((c₂⁻¹ * h : K) : unitaryGroup N ℂ) *
        (((c₁⁻¹ * g : K) : unitaryGroup N ℂ))⁻¹ *
        (((c₂⁻¹ * h : K) : unitaryGroup N ℂ))⁻¹ : unitaryGroup N ℂ) =
      ((g * h * g⁻¹ * h⁻¹ : K) : unitaryGroup N ℂ) := by
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv] using
      congrArg (fun x : K ↦ (x : unitaryGroup N ℂ)) hcomm
  rw [hcoe_comm, frobenius_norm_inv_mul_sub_one c₁ g, frobenius_norm_inv_mul_sub_one c₂ h] at hbd
  exact hbd

/-- Infimum central-distance commutator estimate under `Matrix.Norms.Frobenius`. -/
theorem frobenius_norm_commutator_sub_one_le_sInf {K : Subgroup (unitaryGroup N ℂ)} (g h : K) :
    ‖((g * h * g⁻¹ * h⁻¹ : K) : Matrix N N ℂ) - 1‖ ≤
      Real.sqrt 2 *
        sInf ((fun c : K ↦ ‖(g : Matrix N N ℂ) - (c : Matrix N N ℂ)‖) ''
          (Subgroup.center K : Set K)) *
        sInf ((fun c : K ↦ ‖(h : Matrix N N ℂ) - (c : Matrix N N ℂ)‖) ''
          (Subgroup.center K : Set K)) := by
  let d₁ : ℝ := sInf ((fun c : K ↦ ‖(g : Matrix N N ℂ) - (c : Matrix N N ℂ)‖) ''
    (Subgroup.center K : Set K))
  let d₂ : ℝ := sInf ((fun c : K ↦ ‖(h : Matrix N N ℂ) - (c : Matrix N N ℂ)‖) ''
    (Subgroup.center K : Set K))
  change ‖((g * h * g⁻¹ * h⁻¹ : K) : Matrix N N ℂ) - 1‖ ≤ Real.sqrt 2 * d₁ * d₂
  have hd₁_nonneg : 0 ≤ d₁ :=
    le_csInf (centerDistSet_nonempty K g) (by rintro _ ⟨c, _, rfl⟩; exact norm_nonneg _)
  have hstep1 : ∀ c₂ ∈ Subgroup.center K,
      ‖((g * h * g⁻¹ * h⁻¹ : K) : Matrix N N ℂ) - 1‖ ≤
        Real.sqrt 2 * d₁ * ‖(h : Matrix N N ℂ) - (c₂ : Matrix N N ℂ)‖ := by
    intro c₂ hc₂
    by_cases hzero : ‖(h : Matrix N N ℂ) - (c₂ : Matrix N N ℂ)‖ = 0
    · have h1 := frobenius_norm_commutator_sub_one_le_of_mem_center g h (Subgroup.one_mem _) hc₂
      rw [hzero, mul_zero] at h1 ⊢
      exact h1
    · have hpos : 0 < Real.sqrt 2 * ‖(h : Matrix N N ℂ) - (c₂ : Matrix N N ℂ)‖ :=
        mul_pos (Real.sqrt_pos.mpr (by norm_num))
          (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero))
      have hdiv : ‖((g * h * g⁻¹ * h⁻¹ : K) : Matrix N N ℂ) - 1‖ /
          (Real.sqrt 2 * ‖(h : Matrix N N ℂ) - (c₂ : Matrix N N ℂ)‖) ≤ d₁ := by
        refine le_csInf (centerDistSet_nonempty K g) ?_
        rintro _ ⟨c₁, hc₁, rfl⟩
        rw [div_le_iff₀ hpos]
        have hpt := frobenius_norm_commutator_sub_one_le_of_mem_center g h hc₁ hc₂
        linarith
      rw [div_le_iff₀ hpos] at hdiv
      linarith
  by_cases hd₁_zero : d₁ = 0
  · have h1 := hstep1 1 (Subgroup.one_mem _)
    rw [hd₁_zero, mul_zero, zero_mul] at h1 ⊢
    exact h1
  · have hpos : 0 < Real.sqrt 2 * d₁ :=
      mul_pos (Real.sqrt_pos.mpr (by norm_num)) (lt_of_le_of_ne hd₁_nonneg (Ne.symm hd₁_zero))
    have hdiv : ‖((g * h * g⁻¹ * h⁻¹ : K) : Matrix N N ℂ) - 1‖ / (Real.sqrt 2 * d₁) ≤ d₂ := by
      refine le_csInf (centerDistSet_nonempty K h) ?_
      rintro _ ⟨c₂, hc₂, rfl⟩
      rw [div_le_iff₀ hpos]
      exact (hstep1 c₂ hc₂).trans_eq (mul_comm _ _)
    rw [div_le_iff₀ hpos] at hdiv
    linarith

/-- Center-ball version of Curtis–Reiner commutator rigidity: for `g, h : K` with
`Commute h (h * g * h⁻¹ * g⁻¹)` and `g ∈ Matrix.UnitaryGroup.centerBall K`, we have
`Commute h g`. -/
theorem commute_of_commute_commutator_of_mem_centerBall {K : Subgroup (unitaryGroup N ℂ)} {g h : K}
    (hcomm : Commute h (h * g * h⁻¹ * g⁻¹)) (hg : g ∈ centerBall K) : Commute h g := by
  obtain ⟨c, hc, hlt⟩ := mem_centerBall_iff.mp hg
  let g' : K := c⁻¹ * g
  have hcomm_g' : h * g' * h⁻¹ * g'⁻¹ = h * g * h⁻¹ * g⁻¹ := by
    have hshift := commutator_center_shift_eq h g 1 c (Subgroup.one_mem _) hc
    simpa [g'] using hshift
  have hcomm_u : Commute (h : unitaryGroup N ℂ)
      ((h : unitaryGroup N ℂ) * (g' : unitaryGroup N ℂ) * (h : unitaryGroup N ℂ)⁻¹ *
        (g' : unitaryGroup N ℂ)⁻¹) := by
    have h1 : (h : unitaryGroup N ℂ) * (g' : unitaryGroup N ℂ) * (h : unitaryGroup N ℂ)⁻¹ *
        (g' : unitaryGroup N ℂ)⁻¹ = ((h * g * h⁻¹ * g⁻¹ : K) : unitaryGroup N ℂ) := by
      simpa only [Subgroup.coe_mul, Subgroup.coe_inv] using
        congrArg (fun x : K ↦ (x : unitaryGroup N ℂ)) hcomm_g'
    rw [h1]
    exact hcomm.map K.subtype
  have hnorm_g' : ‖((g' : K) : Matrix N N ℂ) - 1‖ < 2 := by
    have hnorm_eq : ‖((g' : K) : Matrix N N ℂ) - 1‖ = ‖(g : Matrix N N ℂ) - (c : Matrix N N ℂ)‖ :=
      frobenius_norm_inv_mul_sub_one c g
    have hsqrt2_gt : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hinv_lt : 1 / Real.sqrt 2 < 2 := by
      have hdiv : 1 / Real.sqrt 2 < 1 :=
        (div_lt_one (Real.sqrt_pos.mpr (by norm_num))).mpr hsqrt2_gt
      linarith
    exact hnorm_eq ▸ hlt.trans hinv_lt
  have hcomm_ug' : Commute (h : unitaryGroup N ℂ) (g' : unitaryGroup N ℂ) :=
    commute_of_commute_commutator hcomm_u hnorm_g'
  have hcomm_kg' : Commute h g' := Subtype.ext hcomm_ug'.eq
  have hc_comm_h : Commute h c := Subgroup.mem_center_iff.mp hc h
  have hmul_cg' : c * g' = g := mul_inv_cancel_left c g
  rw [← hmul_cg']
  exact hc_comm_h.mul_right hcomm_kg'

/-- Finite-subgroup abelianness on the center ball (element-membership form): if
`K : Subgroup (unitaryGroup N ℂ)` and `H : Subgroup K` is finite, then any two elements
`x, y ∈ H` lying in `Matrix.UnitaryGroup.centerBall K` commute (`x * y = y * x`). -/
theorem mul_comm_of_mem_subgroup_of_mem_centerBall {K : Subgroup (unitaryGroup N ℂ)}
    {H : Subgroup K} [Finite H] {x y : K} (hxH : x ∈ H) (hyH : y ∈ H)
    (hxB : x ∈ centerBall K) (hyB : y ∈ centerBall K) : x * y = y * x := by
  obtain ⟨c₁, hc₁, hr₁⟩ := mem_centerBall_iff.mp hxB
  obtain ⟨c₂, hc₂, hr₂⟩ := mem_centerBall_iff.mp hyB
  let g : ℕ → K := Nat.rec y fun _ prev ↦ x * prev * x⁻¹ * prev⁻¹
  have hg_zero : g 0 = y := rfl
  have hg_succ (k : ℕ) : g (k + 1) = x * g k * x⁻¹ * (g k)⁻¹ := rfl
  have hg_mem : ∀ k : ℕ, g k ∈ H := by
    intro k
    induction k with
    | zero => exact hyH
    | succ k ih => exact H.mul_mem (H.mul_mem (H.mul_mem hxH ih) (H.inv_mem hxH)) (H.inv_mem ih)
  let q : ℝ := Real.sqrt 2 * ‖(x : Matrix N N ℂ) - (c₁ : Matrix N N ℂ)‖
  have hq_nonneg : 0 ≤ q := by positivity
  have hq_lt : q < 1 := by
    have hmul := mul_lt_mul_of_pos_left hr₁ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
    have h1 : Real.sqrt 2 * (1 / Real.sqrt 2) = 1 :=
      mul_one_div_cancel (Real.sqrt_ne_zero'.mpr (by norm_num))
    simpa [q, h1] using hmul
  have hg1_lt : ‖((g 1).val : Matrix N N ℂ) - 1‖ < 1 / Real.sqrt 2 := by
    have hbd := frobenius_norm_commutator_sub_one_le_of_mem_center x y hc₁ hc₂
    change ‖((g 1).val : Matrix N N ℂ) - 1‖ ≤
      q * ‖(y : Matrix N N ℂ) - (c₂ : Matrix N N ℂ)‖ at hbd
    have hle : q * ‖(y : Matrix N N ℂ) - (c₂ : Matrix N N ℂ)‖ ≤
        ‖(y : Matrix N N ℂ) - (c₂ : Matrix N N ℂ)‖ :=
      mul_le_of_le_one_left (norm_nonneg _) hq_lt.le
    exact hbd.trans_lt (hle.trans_lt hr₂)
  have hg_step (k : ℕ) : ‖((g (k + 1)).val : Matrix N N ℂ) - 1‖ ≤
      q * ‖((g k).val : Matrix N N ℂ) - 1‖ := by
    have hbd := frobenius_norm_commutator_sub_one_le_of_mem_center x (g k) hc₁ (Subgroup.one_mem _)
    simpa [hg_succ k, q] using hbd
  have hg_pow (d k : ℕ) : ‖((g (k + d)).val : Matrix N N ℂ) - 1‖ ≤
      q ^ d * ‖((g k).val : Matrix N N ℂ) - 1‖ := by
    induction d with
    | zero => simp
    | succ d ih =>
      calc
        ‖((g (k + (d + 1))).val : Matrix N N ℂ) - 1‖
            = ‖((g ((k + d) + 1)).val : Matrix N N ℂ) - 1‖ := by ring_nf
        _ ≤ q * ‖((g (k + d)).val : Matrix N N ℂ) - 1‖ := hg_step (k + d)
        _ ≤ q * (q ^ d * ‖((g k).val : Matrix N N ℂ) - 1‖) :=
          mul_le_mul_of_nonneg_left ih hq_nonneg
        _ = q ^ (d + 1) * ‖((g k).val : Matrix N N ℂ) - 1‖ := by ring
  have hg_succ_lt : ∀ k : ℕ, ‖((g (k + 1)).val : Matrix N N ℂ) - 1‖ < 1 / Real.sqrt 2 := by
    intro k
    induction k with
    | zero => exact hg1_lt
    | succ k ih =>
      have hle : q * ‖((g (k + 1)).val : Matrix N N ℂ) - 1‖ ≤
          ‖((g (k + 1)).val : Matrix N N ℂ) - 1‖ :=
        mul_le_of_le_one_left (norm_nonneg _) hq_lt.le
      exact (hg_step (k + 1)).trans_lt (hle.trans_lt ih)
  have hg_ball : ∀ k : ℕ, g k ∈ centerBall K := by
    intro k
    cases k with
    | zero => exact hyB
    | succ k => exact mem_centerBall_iff.mpr ⟨1, Subgroup.one_mem _, hg_succ_lt k⟩
  let f : ℕ → H := fun n ↦ ⟨g (n + 1), hg_mem (n + 1)⟩
  obtain ⟨a, b, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have exists_repeat : ∃ m d : ℕ, 0 < d ∧ g (m + 1) = g (m + 1 + d) := by
    rcases lt_or_gt_of_ne hne with hab | hba
    · refine ⟨a, b - a, Nat.sub_pos_of_lt hab, ?_⟩
      have hsub : a + 1 + (b - a) = b + 1 := by omega
      rw [hsub]
      exact congrArg Subtype.val heq
    · refine ⟨b, a - b, Nat.sub_pos_of_lt hba, ?_⟩
      have hsub : b + 1 + (a - b) = a + 1 := by omega
      rw [hsub]
      exact congrArg Subtype.val heq.symm
  obtain ⟨m, d, hd_pos, hrep⟩ := exists_repeat
  have hnorm_le := hg_pow d (m + 1)
  rw [← hrep] at hnorm_le
  have hqpow_lt : q ^ d < 1 := pow_lt_one₀ hq_nonneg hq_lt hd_pos.ne'
  have hnorm_zero : ‖((g (m + 1)).val : Matrix N N ℂ) - 1‖ = 0 := by
    nlinarith [norm_nonneg (((g (m + 1)).val : Matrix N N ℂ) - 1)]
  have gm_eq_one : g (m + 1) = 1 := by
    have hmat : ((g (m + 1)).val : Matrix N N ℂ) = 1 :=
      sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)
    apply (Subtype.coe_injective (p := (· ∈ K)))
    apply (Subtype.coe_injective (p := (· ∈ unitaryGroup N ℂ)))
    exact hmat
  have hdesc : ∀ k : ℕ, g (k + 1) = 1 → g 1 = 1 := by
    intro k
    induction k with
    | zero => exact id
    | succ k ih =>
      intro hk2
      have hcomm_gk : Commute x (x * g k * x⁻¹ * (g k)⁻¹) := by
        rw [← hg_succ k, Commute, SemiconjBy]
        have h1 : x * g (k + 1) * x⁻¹ * (g (k + 1))⁻¹ = 1 := by simpa [hg_succ (k + 1)] using hk2
        calc
          x * g (k + 1) = (x * g (k + 1) * x⁻¹ * (g (k + 1))⁻¹) * (g (k + 1) * x) := by group
          _ = g (k + 1) * x := by rw [h1, one_mul]
      have hcomm_x_gk := commute_of_commute_commutator_of_mem_centerBall hcomm_gk (hg_ball k)
      have hk1 : g (k + 1) = 1 := by
        rw [hg_succ k, hcomm_x_gk.eq]
        group
      exact ih hk1
  have hg1_one : x * y * x⁻¹ * y⁻¹ = 1 := hdesc m gm_eq_one
  calc
    x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
    _ = y * x := by rw [hg1_one, one_mul]

/-- Finite-subgroup abelianness on the center ball (subtype form): if
`K : Subgroup (unitaryGroup N ℂ)` and `H : Subgroup K` is `Finite H`, then any `x, y : H` with
`(x : K), (y : K) ∈ Matrix.UnitaryGroup.centerBall K` satisfy `x * y = y * x`. -/
theorem commute_of_mem_centerBall_of_finite {K : Subgroup (unitaryGroup N ℂ)}
    {H : Subgroup K} [Finite H] {x y : H}
    (hx : (x : K) ∈ centerBall K) (hy : (y : K) ∈ centerBall K) : x * y = y * x :=
  Subtype.ext (mul_comm_of_mem_subgroup_of_mem_centerBall x.property y.property hx hy)

end UnitaryGroup

end FrobeniusCenterBall

/-! ### 4. Positive Witnesses in `SU(2)` -/

section FrobeniusWitnesses

open scoped Matrix.Norms.Frobenius

namespace UnitaryGroup

private noncomputable def su2Subgroup : Subgroup (unitaryGroup (Fin 2) ℂ) :=
  (Submonoid.inclusion (specialUnitaryGroup_le_unitaryGroup (n := Fin 2) (α := ℂ))).range

private noncomputable def su2ToSubgroupHom : specialUnitaryGroup (Fin 2) ℂ →* su2Subgroup :=
  (Submonoid.inclusion (specialUnitaryGroup_le_unitaryGroup (n := Fin 2) (α := ℂ))).codRestrict
    su2Subgroup fun g ↦ ⟨g, rfl⟩

/-- Positive witness in `SU(2)`: two non-commuting elements inside `centerBall SU(2)` verifying the
Curtis–Reiner commutator bound and showing that finiteness in the center-ball abelianness theorem
cannot be omitted. -/
theorem exists_su2_commutator_witness :
    let K : Subgroup (unitaryGroup (Fin 2) ℂ) :=
      (Submonoid.inclusion (specialUnitaryGroup_le_unitaryGroup (n := Fin 2) (α := ℂ))).range
    ∃ (A B : specialUnitaryGroup (Fin 2) ℂ) (hA :
        (⟨A.val, specialUnitaryGroup_le_unitaryGroup A.property⟩ :
        unitaryGroup (Fin 2) ℂ) ∈ K) (hB :
            (⟨B.val, specialUnitaryGroup_le_unitaryGroup B.property⟩ :
        unitaryGroup (Fin 2) ℂ) ∈ K),
      A * B ≠ B * A ∧
      ⟨⟨A.val, specialUnitaryGroup_le_unitaryGroup A.property⟩, hA⟩ ∈ centerBall K ∧
      ⟨⟨B.val, specialUnitaryGroup_le_unitaryGroup B.property⟩, hB⟩ ∈ centerBall K ∧
      ‖((A * B * A⁻¹ * B⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
        Real.sqrt 2 * ‖(A : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ *
          ‖(B : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ := by
  intro K
  let c0 : ℝ := 24 / 25
  let s0 : ℝ := 7 / 25
  let z : ℂ := (c0 : ℂ) + (s0 : ℂ) * Complex.I
  let Amat : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun i : Fin 2 ↦ if i = 0 then z else star z
  let Bmat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j : Fin 2 ↦
    if i = j then (c0 : ℂ) else if i = 0 then (s0 : ℂ) else -(s0 : ℂ)
  have hz_mul : z * starRingEnd ℂ z = 1 := by
    apply Complex.ext
    · simp only [z, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.mul_im,
        Complex.ofReal_im, Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_zero, add_zero,
        Complex.add_im, zero_add, Complex.conj_re, Complex.conj_im, Complex.one_re]
      norm_num [c0, s0]
    · simp only [z, Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_zero, add_zero,
        Complex.add_im, zero_add, Complex.conj_im, Complex.conj_re, Complex.one_im]
      norm_num [c0, s0]
  have hstarz_mul : starRingEnd ℂ z * z = 1 := by rw [mul_comm, hz_mul]
  have hA_mem : Amat ∈ specialUnitaryGroup (Fin 2) ℂ := by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Amat, Matrix.mul_apply, Fin.sum_univ_two, hz_mul, hstarz_mul]
    · rw [det_diagonal, Fin.prod_univ_two]
      simpa [Amat, Complex.star_def] using hz_mul
  have hB_mem : Bmat ∈ specialUnitaryGroup (Fin 2) ℂ := by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Bmat, Matrix.mul_apply, Fin.sum_univ_two, star_eq_conjTranspose] <;>
        norm_cast <;> norm_num [c0, s0]
    · rw [det_fin_two]
      simp only [Bmat, Matrix.of_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq]
      norm_cast
      norm_num [c0, s0]
  let A : specialUnitaryGroup (Fin 2) ℂ := ⟨Amat, hA_mem⟩
  let B : specialUnitaryGroup (Fin 2) ℂ := ⟨Bmat, hB_mem⟩
  have hA_in : (⟨A.val, specialUnitaryGroup_le_unitaryGroup A.property⟩ : unitaryGroup
      (Fin 2) ℂ) ∈ K :=
    ⟨A, rfl⟩
  have hB_in : (⟨B.val, specialUnitaryGroup_le_unitaryGroup B.property⟩ : unitaryGroup
      (Fin 2) ℂ) ∈ K :=
    ⟨B, rfl⟩
  refine ⟨A, B, hA_in, hB_in, ?_, ?_, ?_, ?_⟩
  · intro hab
    have h01 := congrArg (fun M : specialUnitaryGroup (Fin 2) ℂ ↦
      ((M : Matrix (Fin 2) (Fin 2) ℂ) 0 1).im) hab
    simp only [Submonoid.coe_mul, A, B, Amat, Bmat, Matrix.mul_apply, Fin.sum_univ_two,
      diagonal_apply, Matrix.of_apply, z, c0, s0] at h01
    norm_num at h01
  · refine mem_centerBall_iff.mpr ⟨1, Subgroup.one_mem _, ?_⟩
    have hsq : ‖(A : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ^ 2 < (1 / Real.sqrt 2) ^ 2 := by
      rw [Matrix.frobenius_norm_sq_eq_sum_normSq, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      simp only [Fin.sum_univ_two, A, Amat, z, c0, s0]
      norm_num [Complex.normSq_apply]
    exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  · refine mem_centerBall_iff.mpr ⟨1, Subgroup.one_mem _, ?_⟩
    have hsq : ‖(B : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ^ 2 < (1 / Real.sqrt 2) ^ 2 := by
      rw [Matrix.frobenius_norm_sq_eq_sum_normSq, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      simp only [Fin.sum_univ_two, B, Bmat, c0, s0]
      norm_num [Complex.normSq_apply]
    exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  · let uA : unitaryGroup (Fin 2) ℂ := ⟨A.val, specialUnitaryGroup_le_unitaryGroup A.property⟩
    let uB : unitaryGroup (Fin 2) ℂ := ⟨B.val, specialUnitaryGroup_le_unitaryGroup B.property⟩
    have hcoe : ((A * B * A⁻¹ * B⁻¹ : specialUnitaryGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) =
        ((uA * uB * uA⁻¹ * uB⁻¹ : unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
      rfl
    rw [hcoe]
    exact frobenius_norm_commutator_sub_one_le uA uB

/-- Positive witness of a nontrivial finite non-abelian subgroup `H ≤ SU(2)` (the binary dihedral
group of order `32`) containing non-central elements inside `centerBall SU(2)` on which `H`
commutes. -/
theorem exists_finite_nonabelian_centerBall_witness :
    ∃ (K : Subgroup (unitaryGroup (Fin 2) ℂ)) (H : Subgroup K),
      Finite H ∧
      (∃ a b : H, a * b ≠ b * a) ∧
      (∃ x : H, (x : K) ∉ Subgroup.center K ∧ (x : K) ∈ centerBall K) ∧
      (∀ x y : H, (x : K) ∈ centerBall K → (y : K) ∈ centerBall K → x * y = y * x) := by
  let H : Subgroup su2Subgroup := (TauCeti.SU2.binaryDihedralSubgroup 8).map su2ToSubgroupHom
  have hH_fin : Finite H := by
    have hsurj : Function.Surjective
        (fun x : TauCeti.SU2.binaryDihedralSubgroup 8 ↦
          (⟨su2ToSubgroupHom x.val, ⟨x.val, x.property, rfl⟩⟩ : H)) := by
      rintro ⟨y, a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
    exact Finite.of_surjective _ hsurj
  let rSU : TauCeti.SU2 := TauCeti.SU2.binaryDihedralRotation 8
  let sSU : TauCeti.SU2 := TauCeti.SU2.weylElement⁻¹
  let rK : su2Subgroup := su2ToSubgroupHom rSU
  let sK : su2Subgroup := su2ToSubgroupHom sSU
  have hrH : rK ∈ H := ⟨rSU, TauCeti.SU2.binaryDihedralRotation_mem_binaryDihedralSubgroup 8, rfl⟩
  have hsH : sK ∈ H :=
    ⟨sSU, inv_mem (TauCeti.SU2.weylElement_mem_binaryDihedralSubgroup 8), rfl⟩
  have hr_ne_inv : rSU ≠ rSU⁻¹ := by
    intro hinv
    have hsq : rSU ^ 2 = 1 := by
      rw [sq, mul_eq_one_iff_eq_inv]
      exact hinv
    have hord := TauCeti.SU2.orderOf_binaryDihedralRotation 8
    have hdvd : orderOf rSU ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
    rw [hord] at hdvd
    omega
  have hrs_ne : rSU * sSU ≠ sSU * rSU := by
    intro hcomm
    have hconj := TauCeti.SU2.weylElement_inv_conj_binaryDihedralRotation 8
    have heq : rSU = rSU⁻¹ := by
      calc
        rSU = sSU * rSU * sSU⁻¹ := by
          rw [← hcomm, mul_assoc, mul_inv_cancel, mul_one]
        _ = rSU⁻¹ := by simpa [sSU, rSU] using hconj
    exact hr_ne_inv heq
  have hinj : Function.Injective su2ToSubgroupHom := by
    intro a b hab
    apply Subtype.ext
    exact congrArg (fun x : su2Subgroup ↦ ((x : unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ))
      hab
  have hrs_K_ne : rK * sK ≠ sK * rK := by
    intro h
    apply hrs_ne
    apply hinj
    simpa [rK, sK, map_mul] using h
  have hr_not_center : rK ∉ Subgroup.center su2Subgroup := by
    intro hc
    exact hrs_K_ne (Subgroup.mem_center_iff.mp hc sK).symm
  have hr_ball : rK ∈ centerBall su2Subgroup := by
    refine mem_centerBall_iff.mpr ⟨1, Subgroup.one_mem _, ?_⟩
    have hcos_gt : (7 / 8 : ℝ) < Real.cos (Real.pi / 8) := by
      have hnonneg : 0 ≤ Real.cos (Real.pi / 8) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hdouble : Real.cos (Real.pi / 4) = 2 * Real.cos (Real.pi / 8) ^ 2 - 1 := by
        have h := Real.cos_two_mul (Real.pi / 8)
        simpa [show 2 * (Real.pi / 8) = Real.pi / 4 by ring] using h
      rw [Real.cos_pi_div_four] at hdouble
      have hsqrt_gt : (7 / 5 : ℝ) < Real.sqrt 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hsq_gt : (7 / 8 : ℝ) ^ 2 < Real.cos (Real.pi / 8) ^ 2 := by nlinarith
      exact (sq_lt_sq₀ (by norm_num) hnonneg).mp hsq_gt
    have hcoe_r : (rK : Matrix (Fin 2) (Fin 2) ℂ) =
        diagonal ![Complex.exp (Real.pi * Complex.I / 8),
          Complex.exp (-(Real.pi * Complex.I / 8))] := by
      change (rSU : Matrix (Fin 2) (Fin 2) ℂ) = _
      exact TauCeti.SU2.coe_binaryDihedralRotation 8
    have hm : diagonal ![Complex.exp (Real.pi * Complex.I / 8),
          Complex.exp (-(Real.pi * Complex.I / 8))] - 1 =
        diagonal ![Complex.exp (Real.pi * Complex.I / 8) - 1,
          Complex.exp (-(Real.pi * Complex.I / 8)) - 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    have hnorm_sq : ‖(rK : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ^ 2 < (1 / Real.sqrt 2) ^ 2 := by
      rw [Matrix.frobenius_norm_sq_eq_sum_normSq, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      have harg : (Real.pi : ℂ) * Complex.I / 8 = ((Real.pi / 8 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have hn1 : Complex.normSq (Complex.exp (Real.pi * Complex.I / 8) - 1) =
          2 - 2 * Real.cos (Real.pi / 8) := by
        rw [harg, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im,
          sub_zero]
        nlinarith [Real.cos_sq_add_sin_sq (Real.pi / 8)]
      have hn2 : Complex.normSq (Complex.exp (-(Real.pi * Complex.I / 8)) - 1) =
          2 - 2 * Real.cos (Real.pi / 8) := by
        rw [harg, ← neg_mul, ← Complex.ofReal_neg, Complex.normSq_apply, Complex.sub_re,
          Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
          Complex.one_re, Complex.one_im, sub_zero]
        have hsc := Real.cos_sq_add_sin_sq (-(Real.pi / 8))
        rw [Real.cos_neg] at hsc
        rw [Real.cos_neg]
        nlinarith
      simp only [hcoe_r, hm, Fin.sum_univ_two, diagonal_apply_eq,
        Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
        Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0),
        map_zero, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hn1, hn2]
      linarith
    exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp hnorm_sq
  refine ⟨su2Subgroup, H, hH_fin, ?_, ?_, ?_⟩
  · refine ⟨⟨rK, hrH⟩, ⟨sK, hsH⟩, ?_⟩
    intro h
    exact hrs_K_ne (congrArg Subtype.val h)
  · exact ⟨⟨rK, hrH⟩, hr_not_center, hr_ball⟩
  · exact fun x y hx hy ↦ commute_of_mem_centerBall_of_finite hx hy

end UnitaryGroup

end FrobeniusWitnesses

/-! ### 5. Negative Sharpness Witness Against the `L2Operator` Norm -/

section L2OpSharpnessWitness

open scoped Matrix.Norms.L2Operator

namespace UnitaryGroup

/-- Sharpness of Curtis–Reiner commuting-commutator rigidity with respect to the norm: under
`Matrix.Norms.L2Operator` on `Fin 3`, the diagonal unitary matrix `D = diag(1, ω, ω²)` with
`ω = exp(2πi / 3)` and the cyclic shift matrix `S` satisfy `Commute D (D * S * D⁻¹ * S⁻¹)` and
`‖S - 1‖_op = √3 < 2`, yet `¬ Commute D S`. -/
theorem l2_opNorm_commutator_sharpness_fin_three :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    let D : Matrix (Fin 3) (Fin 3) ℂ := diagonal fun i : Fin 3 ↦ ω ^ (i : ℕ)
    let S : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of fun i j : Fin 3 ↦ if j = i + 1 then (1 : ℂ) else 0
    ∃ (hD : D ∈ unitaryGroup (Fin 3) ℂ) (hS : S ∈ unitaryGroup (Fin 3) ℂ),
      let uD : unitaryGroup (Fin 3) ℂ := ⟨D, hD⟩
      let uS : unitaryGroup (Fin 3) ℂ := ⟨S, hS⟩
      Commute uD (uD * uS * uD⁻¹ * uS⁻¹) ∧
      ‖(uS : Matrix (Fin 3) (Fin 3) ℂ) - 1‖ = Real.sqrt 3 ∧
      ‖(uS : Matrix (Fin 3) (Fin 3) ℂ) - 1‖ < 2 ∧
      ¬ Commute uD uS := by
  intro ω D S
  have hω_arg : 2 * Real.pi * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hω_norm : ‖ω‖ = 1 := by
    rw [show ω = Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) from
      congrArg Complex.exp hω_arg]
    exact Complex.norm_exp_ofReal_mul_I _
  have hω_star : star ω * ω = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hω_norm,
      one_pow, Complex.ofReal_one]
  have hω_cube : ω ^ 3 = 1 := by
    have h : 3 * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by ring
    rw [show ω ^ 3 = Complex.exp (3 * (2 * Real.pi * Complex.I / 3)) from
      (Complex.exp_natCast_mul 3 _).symm, h]
    exact Complex.exp_two_pi_mul_I
  have hω_re : ω.re = -1 / 2 := by
    rw [show ω = Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) from
      congrArg Complex.exp hω_arg, Complex.exp_ofReal_mul_I_re]
    have hpi : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [hpi, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  have hω_ne_one : ω ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    rw [hω_re, Complex.one_re] at this
    norm_num at this
  have hω_sum : 1 + ω + ω ^ 2 = 0 := by
    have hfac : (ω - 1) * (1 + ω + ω ^ 2) = ω ^ 3 - 1 := by ring
    rw [hω_cube, sub_self] at hfac
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_ne_one)
  have hD_mem : D ∈ unitaryGroup (Fin 3) ℂ := by
    rw [diagonal_mem_unitary, Pi.mem_unitary_iff]
    intro i
    rw [Unitary.mem_iff, star_pow, ← mul_pow, ← mul_pow, mul_comm ω (star ω), hω_star, one_pow,
      and_self_iff]
  have hS_mem : S ∈ unitaryGroup (Fin 3) ℂ := by
    rw [mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, Matrix.mul_apply, star_eq_conjTranspose]
  have hid (x : Fin 3 → ℂ) :
      ∑ i : Fin 3, ‖((S - 1) *ᵥ x) i‖ ^ 2 + ‖x 0 + x 1 + x 2‖ ^ 2 =
        3 * ∑ i : Fin 3, ‖x i‖ ^ 2 := by
    simp only [Fin.sum_univ_three, mulVec, dotProduct, S, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    norm_num
    ring
  have hle : ‖S - 1‖ ≤ Real.sqrt 3 := by
    rw [← l2_opNorm_toEuclideanCLM]
    refine (toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (S - 1)).opNorm_le_bound
      (Real.sqrt_nonneg 3) fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [ofLp_toEuclideanCLM]
    have hx := hid x.ofLp
    have hnonneg : 0 ≤ ‖x.ofLp 0 + x.ofLp 1 + x.ofLp 2‖ ^ 2 := sq_nonneg _
    linarith
  have hge : Real.sqrt 3 ≤ ‖S - 1‖ := by
    let v : EuclideanSpace ℂ (Fin 3) := (EuclideanSpace.equiv (Fin 3) ℂ).symm fun i ↦ ω ^ (i : ℕ)
    have hv_sum : v.ofLp 0 + v.ofLp 1 + v.ofLp 2 = 0 := by simpa [v] using hω_sum
    have hv_norm_sq : ‖v‖ ^ 2 = 3 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      norm_num [v, hω_norm]
    have hv_pos : 0 < ‖v‖ := by nlinarith [norm_nonneg v]
    have hSv_sq : ‖toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (S - 1) v‖ ^ 2 = 3 * ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [ofLp_toEuclideanCLM]
      have hx := hid v.ofLp
      rw [hv_sum, norm_zero, zero_pow (by norm_num), add_zero] at hx
      exact hx
    have hSv_eq : ‖toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (S - 1) v‖ = Real.sqrt 3 * ‖v‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [hSv_sq, mul_pow, Real.sq_sqrt (by norm_num)]
    have hop := (toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (S - 1)).le_opNorm v
    rw [l2_opNorm_toEuclideanCLM, hSv_eq] at hop
    exact le_of_mul_le_mul_right hop hv_pos
  have hS_norm : ‖S - 1‖ = Real.sqrt 3 := le_antisymm hle hge
  refine ⟨hD_mem, hS_mem, ?_, ?_, ?_, ?_⟩
  · -- `[D, S] = ω² • 1`, which commutes with `D`.
    let uD : unitaryGroup (Fin 3) ℂ := ⟨D, hD_mem⟩
    let uS : unitaryGroup (Fin 3) ℂ := ⟨S, hS_mem⟩
    have hcomm_mat : ((uD * uS * uD⁻¹ * uS⁻¹ : unitaryGroup (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) =
        (ω ^ 2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
      have hω_inv : star ω = ω ^ 2 := by
        have h1 : star ω * ω = ω ^ 2 * ω := by rw [hω_star, ← pow_succ, hω_cube]
        exact mul_right_cancel₀ (fun h0 ↦ by simp [h0] at hω_star) h1
      have hω4 : ω * (ω ^ 2) ^ 2 = ω ^ 2 := by
        calc
          ω * (ω ^ 2) ^ 2 = ω ^ 3 * ω ^ 2 := by ring
          _ = ω ^ 2 := by rw [hω_cube, one_mul]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [uD, uS, D, S, Matrix.mul_apply, Fin.sum_univ_three, star_eq_conjTranspose, hω_inv,
          hω4]
    apply Subtype.ext
    change (uD : Matrix (Fin 3) (Fin 3) ℂ) *
        ((uD * uS * uD⁻¹ * uS⁻¹ : unitaryGroup (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) =
      ((uD * uS * uD⁻¹ * uS⁻¹ : unitaryGroup (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) *
        (uD : Matrix (Fin 3) (Fin 3) ℂ)
    rw [hcomm_mat, mul_smul_comm, smul_mul_assoc, Matrix.mul_one, Matrix.one_mul]
  · exact hS_norm
  · have hlt : Real.sqrt 3 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact hS_norm.symm ▸ hlt
  · intro hcomm
    have h01 := congrArg (fun u : unitaryGroup (Fin 3) ℂ ↦
      (u : Matrix (Fin 3) (Fin 3) ℂ) 0 1) hcomm.eq
    simp only [Submonoid.coe_mul, D, S, Matrix.mul_apply, Fin.sum_univ_three, diagonal_apply,
      Matrix.of_apply] at h01
    norm_num at h01
    exact hω_ne_one h01.symm

end UnitaryGroup

end L2OpSharpnessWitness

end Matrix

