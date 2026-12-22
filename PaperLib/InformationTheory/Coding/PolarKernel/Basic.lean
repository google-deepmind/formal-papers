module

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Coding.PolarCode.Transform
public import PaperLib.LinearAlgebra.Matrix.MonomialPower
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Tactic.FinCases

/-!
# Polarization Kernels, Digit-Reversal Generator Matrices, and Recursive Channel Likelihoods

This module develops the algebraic and information-theoretic foundations of polar coding over
arbitrary $l \times l$ kernels:

1. **Kronecker powers of matrices**: mixed-radix entry evaluation formulas
   `Matrix.kroneckerPowerMat_succ_right_apply` and `Matrix.kroneckerPowerMat_succ_left_apply`, and
   unit preservation `Matrix.isUnit_kroneckerPowerMat` for `Matrix.kroneckerPowerMat`.
2. **Base-$l$ digit-reversal permutations and polarizing generator matrices**: inductive
   base-$l$ digit-reversal permutation `InformationTheory.digitRevPerm l m` on `Fin (l ^ m)`,
   involution symmetry `InformationTheory.digitRevPerm_involutive`, the polarizing generator
   matrix `InformationTheory.polarKernelTransformMatrix K m = (K.kroneckerPowerMat m).submatrix
   (digitRevPerm l m) id`, invertibility preservation
   `InformationTheory.isUnit_polarKernelTransformMatrix`, and the two-scale factorization
   `InformationTheory.polarKernelTransformMatrix_succ_apply`.
3. **Binary polarization kernels**: the polarization kernel predicate
   `InformationTheory.IsPolarizationKernel` requiring invertibility over $\mathbb{F}_2$ and
   non-upper-triangularity under all column permutations, together with verification of Arıkan's
   $2 \times 2$ kernel `InformationTheory.arikanKernel` and separation from the $2 \times 2$
   identity matrix.
4. **Channel block likelihoods and recursive polar channel decomposition**: discrete memoryless
   channel weight extraction `InformationTheory.channelWeightOfDiscrete`, block likelihoods
   `InformationTheory.channelBlockLikelihood`, polar subchannel prefix weights
   `InformationTheory.polarPrefixWeight`, max-product path metrics
   `InformationTheory.polarApproxPrefixWeight`, bit log-likelihood ratios
   `InformationTheory.polarBitLLR`, and the recursive polar subchannel likelihood identity
   `InformationTheory.polarPrefixWeight_polarKernelTransformMatrix`.

## Main declarations

* **Kronecker powers**: `Matrix.mul_pow_add_lt`, `Matrix.mul_add_lt_pow`,
  `Matrix.kroneckerPowerMat_zero_apply`, `Matrix.kroneckerPowerMat_succ_right_apply`,
  `Matrix.kroneckerPowerMat_succ_left_apply`, `Matrix.isUnit_kroneckerPowerMat`.
* **Digit-reversal & generator matrices**: `InformationTheory.digitRevPerm`,
  `InformationTheory.digitRevPerm_zero`, `InformationTheory.digitRevPerm_succ_apply`,
  `InformationTheory.digitRevPerm_involutive`, `InformationTheory.digitRevPerm_symm_eq`,
  `InformationTheory.polarKernelTransformMatrix`,
  `InformationTheory.polarKernelTransformMatrix_def`,
  `InformationTheory.polarKernelTransformMatrix_zero`,
  `InformationTheory.polarKernelTransformMatrix_zero_apply`,
  `InformationTheory.polarKernelTransformMatrix_one`,
  `InformationTheory.polarKernelTransformMatrix_one_apply`,
  `InformationTheory.isUnit_polarKernelTransformMatrix`,
  `InformationTheory.polarKernelTransformMatrix_succ_apply`.
* **Binary polarization kernels**: `InformationTheory.IsPolarizationKernel`,
  `InformationTheory.isPolarizationKernel_def`, `InformationTheory.isPolarizationKernel_iff`,
  `InformationTheory.IsPolarizationKernel.isUnit`,
  `InformationTheory.isPolarizationKernel_arikanKernel`,
  `InformationTheory.not_isPolarizationKernel_one`.
* **Channel likelihoods & recursive polar decomposition**:
  `InformationTheory.channelWeightOfDiscrete`, `InformationTheory.channelWeightOfDiscrete_def`,
  `InformationTheory.channelWeightOfDiscrete_apply`,
  `InformationTheory.channelWeightOfDiscrete_nonneg`,
  `InformationTheory.channelWeightOfDiscrete_le_one`, `InformationTheory.channelBlockLikelihood`,
  `InformationTheory.channelBlockLikelihood_def`, `InformationTheory.channelBlockLikelihood_apply`,
  `InformationTheory.channelBlockLikelihood_nonneg`,
  `InformationTheory.channelBlockLikelihood_channelWeightOfDiscrete`,
  `InformationTheory.polarPrefixFinset`, `InformationTheory.mem_polarPrefixFinset_iff`,
  `InformationTheory.polarPrefixFinset_nonempty`, `InformationTheory.polarPrefixWeight`,
  `InformationTheory.polarPrefixWeight_def`, `InformationTheory.polarPrefixWeight_nonneg`,
  `InformationTheory.polarApproxPrefixWeight`, `InformationTheory.polarApproxPrefixWeight_def`,
  `InformationTheory.le_polarApproxPrefixWeight`,
  `InformationTheory.polarApproxPrefixWeight_le_iff`,
  `InformationTheory.exists_eq_polarApproxPrefixWeight`,
  `InformationTheory.polarApproxPrefixWeight_eq_sSup`,
  `InformationTheory.polarApproxPrefixWeight_pos`,
  `InformationTheory.polarApproxPrefixWeight_le_polarPrefixWeight`,
  `InformationTheory.polarBitLLR`, `InformationTheory.polarBitLLR_def`,
  `InformationTheory.polarBitLLR_eq_log_sub`, `InformationTheory.polarBitLLR_nonneg_iff`,
  `InformationTheory.subslice`, `InformationTheory.subslice_def`,
  `InformationTheory.subslice_apply`, `InformationTheory.tail_sub_lt`,
  `InformationTheory.thetaBlock`, `InformationTheory.thetaBlock_def`,
  `InformationTheory.thetaBlock_apply`,
  `InformationTheory.polarPrefixWeight_polarKernelTransformMatrix`.

## References

* Grigorii Trofimiuk, Peter Trifonov, *Window Processing of Binary Polarization Kernels*,
  arXiv:2010.07884 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators Kronecker Matrix

namespace Matrix

/-- Mixed-radix index bound `a * l ^ m + b < l ^ (m + 1)` for `a : Fin l` and `b : Fin (l ^ m)`.
-/
theorem mul_pow_add_lt {l m : ℕ} (a : Fin l) (b : Fin (l ^ m)) :
    a.val * l ^ m + b.val < l ^ (m + 1) := by
  rw [pow_succ']
  calc a.val * l ^ m + b.val
      < a.val * l ^ m + l ^ m := Nat.add_lt_add_left b.isLt _
    _ = (a.val + 1) * l ^ m := (Nat.succ_mul a.val (l ^ m)).symm
    _ ≤ l * l ^ m := Nat.mul_le_mul_right _ a.isLt

/-- Mixed-radix index bound `s * l + φ < l ^ (m + 1)` for `s : Fin (l ^ m)` and `φ : Fin l`. -/
theorem mul_add_lt_pow {l m : ℕ} (s : Fin (l ^ m)) (φ : Fin l) :
    s.val * l + φ.val < l ^ (m + 1) := by
  rw [pow_succ]
  calc s.val * l + φ.val
      < s.val * l + l := Nat.add_lt_add_left φ.isLt _
    _ = (s.val + 1) * l := (Nat.succ_mul s.val l).symm
    _ ≤ l ^ m * l := Nat.mul_le_mul_right _ s.isLt

private def rightKronEquiv (l m : ℕ) : Fin (l ^ m) × Fin l ≃ Fin (l ^ (m + 1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ l m).symm)

private lemma rightKronEquiv_apply {l m : ℕ} (s : Fin (l ^ m)) (φ : Fin l) :
    rightKronEquiv l m (s, φ) = ⟨s.val * l + φ.val, mul_add_lt_pow s φ⟩ := by
  ext; simp [rightKronEquiv, Nat.add_comm, Nat.mul_comm]

/-- Entrywise evaluation of `A.kroneckerPowerMat 0`. -/
theorem kroneckerPowerMat_zero_apply {l₁ l₂ : ℕ} {R : Type*} [MulZeroOneClass R]
    (A : Matrix (Fin l₁) (Fin l₂) R) (i : Fin (l₁ ^ 0)) (j : Fin (l₂ ^ 0)) :
    A.kroneckerPowerMat 0 i j = 1 := by
  rw [Matrix.kroneckerPowerMat_zero, Fin.eq_zero i, Fin.eq_zero j]
  simp

/-- Right mixed-radix evaluation of `A.kroneckerPowerMat (m + 1)`: at row `s * l₁ + φ` and column
`t * l₂ + ψ`, the entry equals `A.kroneckerPowerMat m s t * A φ ψ`. -/
theorem kroneckerPowerMat_succ_right_apply {l₁ l₂ : ℕ} {R : Type*} [MulZeroOneClass R]
    (A : Matrix (Fin l₁) (Fin l₂) R) (m : ℕ) (s : Fin (l₁ ^ m)) (t : Fin (l₂ ^ m))
    (φ : Fin l₁) (ψ : Fin l₂)
    (hs : s.val * l₁ + φ.val < l₁ ^ (m + 1) := mul_add_lt_pow s φ)
    (ht : t.val * l₂ + ψ.val < l₂ ^ (m + 1) := mul_add_lt_pow t ψ) :
    A.kroneckerPowerMat (m + 1) ⟨s.val * l₁ + φ.val, hs⟩ ⟨t.val * l₂ + ψ.val, ht⟩ =
      A.kroneckerPowerMat m s t * A φ ψ := by
  change kronMat (A.kroneckerPowerMat m) A
      ⟨s.val * l₁ + φ.val, mul_add_lt_pow s φ⟩ ⟨t.val * l₂ + ψ.val, mul_add_lt_pow t ψ⟩ =
    A.kroneckerPowerMat m s t * A φ ψ
  rw [show (⟨s.val * l₁ + φ.val, mul_add_lt_pow s φ⟩ : Fin (l₁ ^ m * l₁)) =
      finProdFinEquiv (s, φ) from Fin.ext (by simp [Nat.add_comm, Nat.mul_comm]),
    show (⟨t.val * l₂ + ψ.val, mul_add_lt_pow t ψ⟩ : Fin (l₂ ^ m * l₂)) =
      finProdFinEquiv (t, ψ) from Fin.ext (by simp [Nat.add_comm, Nat.mul_comm])]
  exact kronMat_apply_finProdFinEquiv (A.kroneckerPowerMat m) A s φ t ψ

/-- Left mixed-radix evaluation of `A.kroneckerPowerMat (m + 1)`: at row `a * l₁ ^ m + b` and
column `c * l₂ ^ m + d`, the entry equals `A a c * A.kroneckerPowerMat m b d`. -/
theorem kroneckerPowerMat_succ_left_apply {l₁ l₂ : ℕ} {R : Type*} [MonoidWithZero R]
    (A : Matrix (Fin l₁) (Fin l₂) R) (m : ℕ) (a : Fin l₁) (c : Fin l₂)
    (b : Fin (l₁ ^ m)) (d : Fin (l₂ ^ m))
    (ha : a.val * l₁ ^ m + b.val < l₁ ^ (m + 1) := mul_pow_add_lt a b)
    (hc : c.val * l₂ ^ m + d.val < l₂ ^ (m + 1) := mul_pow_add_lt c d) :
    A.kroneckerPowerMat (m + 1) ⟨a.val * l₁ ^ m + b.val, ha⟩ ⟨c.val * l₂ ^ m + d.val, hc⟩ =
      A a c * A.kroneckerPowerMat m b d := by
  induction m generalizing a c with
  | zero =>
    have hb0 : b = 0 := Fin.eq_zero b
    have hd0 : d = 0 := Fin.eq_zero d
    subst hb0 hd0
    have h1 : (⟨a.val * l₁ ^ 0 + (0 : Fin (l₁ ^ 0)).val, ha⟩ : Fin (l₁ ^ 1)) =
        ⟨(0 : Fin (l₁ ^ 0)).val * l₁ + a.val, mul_add_lt_pow 0 a⟩ := Fin.ext (by simp)
    have h2 : (⟨c.val * l₂ ^ 0 + (0 : Fin (l₂ ^ 0)).val, hc⟩ : Fin (l₂ ^ 1)) =
        ⟨(0 : Fin (l₂ ^ 0)).val * l₂ + c.val, mul_add_lt_pow 0 c⟩ := Fin.ext (by simp)
    rw [h1, h2, kroneckerPowerMat_succ_right_apply, kroneckerPowerMat_zero_apply, one_mul, mul_one]
  | succ m ih =>
    obtain ⟨⟨b₀, φ⟩, hb_eq⟩ := (rightKronEquiv l₁ m).surjective b
    obtain ⟨⟨d₀, ψ⟩, hd_eq⟩ := (rightKronEquiv l₂ m).surjective d
    rw [rightKronEquiv_apply] at hb_eq hd_eq
    subst hb_eq hd_eq
    have hrow : (⟨a.val * l₁ ^ (m + 1) + (b₀.val * l₁ + φ.val), ha⟩ : Fin (l₁ ^ (m + 2))) =
        ⟨(a.val * l₁ ^ m + b₀.val) * l₁ + φ.val,
          mul_add_lt_pow ⟨a.val * l₁ ^ m + b₀.val, mul_pow_add_lt a b₀⟩ φ⟩ :=
      Fin.ext (by dsimp only; rw [pow_succ]; ring)
    have hcol : (⟨c.val * l₂ ^ (m + 1) + (d₀.val * l₂ + ψ.val), hc⟩ : Fin (l₂ ^ (m + 2))) =
        ⟨(c.val * l₂ ^ m + d₀.val) * l₂ + ψ.val,
          mul_add_lt_pow ⟨c.val * l₂ ^ m + d₀.val, mul_pow_add_lt c d₀⟩ ψ⟩ :=
      Fin.ext (by dsimp only; rw [pow_succ]; ring)
    rw [hrow, hcol, kroneckerPowerMat_succ_right_apply A (m + 1)
      ⟨a.val * l₁ ^ m + b₀.val, mul_pow_add_lt a b₀⟩ ⟨c.val * l₂ ^ m +
          d₀.val, mul_pow_add_lt c d₀⟩ φ ψ,
      ih a c b₀ d₀ (mul_pow_add_lt a b₀) (mul_pow_add_lt c d₀), mul_assoc,
      kroneckerPowerMat_succ_right_apply A m b₀ d₀ φ ψ]

/-- Every Kronecker power `K.kroneckerPowerMat m` of an invertible square matrix `K` over a
commutative ring is invertible. -/
theorem isUnit_kroneckerPowerMat {l : ℕ} {R : Type*} [CommRing R]
    {K : Matrix (Fin l) (Fin l) R} (hK : IsUnit K) (m : ℕ) :
    IsUnit (K.kroneckerPowerMat m) := by
  rw [Matrix.isUnit_iff_isUnit_det] at hK ⊢
  induction m with
  | zero =>
    have h1 : (K.kroneckerPowerMat 0) = (1 : Matrix (Fin (l ^ 0)) (Fin (l ^ 0)) R) := by
      ext i j
      rw [kroneckerPowerMat_zero_apply, Fin.eq_zero i, Fin.eq_zero j]
      change (1 : R) = (1 : Matrix (Fin (l ^ 0)) (Fin (l ^ 0)) R) 0 0
      simp
    rw [h1, Matrix.det_one]
    exact isUnit_one
  | succ m ih =>
    change IsUnit (kronMat (K.kroneckerPowerMat m) K).det
    rw [kronMat_def, Matrix.det_reindex_self, Matrix.det_kronecker]
    exact (ih.pow _).mul (hK.pow _)

end Matrix

namespace InformationTheory

private def rightDigitEquiv (l m : ℕ) : Fin (l ^ m) × Fin l ≃ Fin (l ^ (m + 1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ l m).symm)

private def leftDigitEquiv (l m : ℕ) : Fin l × Fin (l ^ m) ≃ Fin (l ^ (m + 1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ' l m).symm)

private lemma rightDigitEquiv_apply {l m : ℕ} (s : Fin (l ^ m)) (φ : Fin l) :
    rightDigitEquiv l m (s, φ) = ⟨s.val * l + φ.val, Matrix.mul_add_lt_pow s φ⟩ := by
  ext; simp [rightDigitEquiv, Nat.add_comm, Nat.mul_comm]

private lemma leftDigitEquiv_apply {l m : ℕ} (φ : Fin l) (t : Fin (l ^ m)) :
    leftDigitEquiv l m (φ, t) = ⟨φ.val * l ^ m + t.val, Matrix.mul_pow_add_lt φ t⟩ := by
  ext; simp [leftDigitEquiv, Nat.add_comm, Nat.mul_comm]

/-- Base-$l$ digit-reversal permutation on `Fin (l ^ m)`: the identity at `m = 0`, and at
`m + 1` mapping `s * l + φ` (`s : Fin (l ^ m)`, `φ : Fin l`) to
`φ * l ^ m + digitRevPerm l m s`. -/
def digitRevPerm (l : ℕ) : (m : ℕ) → Equiv.Perm (Fin (l ^ m))
  | 0 => Equiv.refl _
  | m + 1 =>
    (finProdFinEquiv.trans (finCongr (pow_succ l m).symm)).symm.trans
      ((Equiv.prodComm (Fin (l ^ m)) (Fin l)).trans
        ((Equiv.prodCongr (Equiv.refl (Fin l)) (digitRevPerm l m)).trans
          (finProdFinEquiv.trans (finCongr (pow_succ' l m).symm))))

/-- At `m = 0`, `digitRevPerm l 0` is the identity permutation. -/
@[simp, grind =]
theorem digitRevPerm_zero (l : ℕ) : digitRevPerm l 0 = Equiv.refl _ := (rfl)

/-- Evaluation of `digitRevPerm l (m + 1)` on `s * l + φ` yields
`φ * l ^ m + digitRevPerm l m s`. -/
@[simp]
theorem digitRevPerm_succ_apply (l m : ℕ) (s : Fin (l ^ m)) (φ : Fin l)
    (hs : s.val * l + φ.val < l ^ (m + 1) := Matrix.mul_add_lt_pow s φ) :
    digitRevPerm l (m + 1) ⟨s.val * l + φ.val, hs⟩ =
      ⟨φ.val * l ^ m + (digitRevPerm l m s).val, Matrix.mul_pow_add_lt φ (digitRevPerm l m s)⟩ := by
  change leftDigitEquiv l m
    (Equiv.prodCongr (Equiv.refl (Fin l)) (digitRevPerm l m)
      (Equiv.prodComm (Fin (l ^ m)) (Fin l)
        ((rightDigitEquiv l m).symm ⟨s.val * l + φ.val, hs⟩))) = _
  rw [← rightDigitEquiv_apply s φ, Equiv.symm_apply_apply]
  exact leftDigitEquiv_apply φ (digitRevPerm l m s)

/-- Base-$l$ digit-reversal `digitRevPerm l m` is an involution for all `l` and `m`. -/
theorem digitRevPerm_involutive (l m : ℕ) : Function.Involutive (digitRevPerm l m) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | k
    · intro x; rfl
    · intro x
      obtain ⟨⟨s, φ⟩, rfl⟩ := (rightDigitEquiv l k).surjective x
      rw [rightDigitEquiv_apply]
      rcases k with _ | k'
      · have hs0 : s = 0 := Fin.eq_zero s
        subst hs0
        rw [digitRevPerm_succ_apply]
        have h2 : (⟨φ.val * l ^ 0 + (digitRevPerm l 0 0).val,
            Matrix.mul_pow_add_lt φ (digitRevPerm l 0 0)⟩ : Fin (l ^ 1)) =
            ⟨(0 : Fin (l ^ 0)).val * l + φ.val, Matrix.mul_add_lt_pow 0 φ⟩ := Fin.ext (by simp)
        rw [h2, digitRevPerm_succ_apply]
        exact Fin.ext (by simp)
      · obtain ⟨⟨d, s₀⟩, hs_eq⟩ := (leftDigitEquiv l k').surjective s
        rw [leftDigitEquiv_apply] at hs_eq
        subst hs_eq
        set t : Fin (l ^ k') := digitRevPerm l k' s₀
        have ht_inv : digitRevPerm l k' t = s₀ := ih k' (by omega) s₀
        have hs_rev : digitRevPerm l (k' + 1)
            ⟨d.val * l ^ k' + s₀.val, Matrix.mul_pow_add_lt d s₀⟩ =
            ⟨t.val * l + d.val, Matrix.mul_add_lt_pow t d⟩ := by
          have hstep := digitRevPerm_succ_apply l k' t d (Matrix.mul_add_lt_pow t d)
          have hval : (⟨d.val * l ^ k' + (digitRevPerm l k' t).val,
              Matrix.mul_pow_add_lt d (digitRevPerm l k' t)⟩ : Fin (l ^ (k' + 1))) =
              ⟨d.val * l ^ k' + s₀.val, Matrix.mul_pow_add_lt d s₀⟩ := Fin.ext (by simp [ht_inv])
          rw [hval] at hstep
          have happ := congrArg (digitRevPerm l (k' + 1)) hstep
          rwa [ih (k' + 1) (by omega) ⟨t.val * l + d.val, Matrix.mul_add_lt_pow t d⟩,
            eq_comm] at happ
        rw [digitRevPerm_succ_apply, hs_rev]
        have hregrp : (⟨φ.val * l ^ (k' + 1) + (t.val * l + d.val),
            Matrix.mul_pow_add_lt φ ⟨t.val * l + d.val, Matrix.mul_add_lt_pow t d⟩⟩ :
            Fin (l ^ (k' + 2))) = ⟨(φ.val * l ^ k' + t.val) * l + d.val,
              Matrix.mul_add_lt_pow ⟨φ.val * l ^ k' + t.val, Matrix.mul_pow_add_lt φ t⟩ d⟩ :=
          Fin.ext (by dsimp only; rw [pow_succ']; ring)
        rw [hregrp, digitRevPerm_succ_apply l (k' + 1)
          ⟨φ.val * l ^ k' + t.val, Matrix.mul_pow_add_lt φ t⟩ d]
        have hmid : (⟨φ.val * l ^ k' + t.val, Matrix.mul_pow_add_lt φ t⟩ : Fin (l ^ (k' + 1))) =
            digitRevPerm l (k' + 1) ⟨s₀.val * l + φ.val, Matrix.mul_add_lt_pow s₀ φ⟩ :=
          (digitRevPerm_succ_apply l k' s₀ φ (Matrix.mul_add_lt_pow s₀ φ)).symm
        rw [hmid, ih (k' + 1) (by omega) ⟨s₀.val * l + φ.val, Matrix.mul_add_lt_pow s₀ φ⟩]
        exact Fin.ext (by dsimp only; rw [pow_succ']; ring)

/-- The inverse of `digitRevPerm l m` equals `digitRevPerm l m`. -/
@[simp]
theorem digitRevPerm_symm_eq (l m : ℕ) : (digitRevPerm l m).symm = digitRevPerm l m :=
  Equiv.ext fun x ↦ (digitRevPerm l m).symm_apply_eq.mpr (digitRevPerm_involutive l m x).symm

/-- The $m$-stage polarizing generator matrix $G_{l^m} = B_{l^m} K^{\otimes m}$ associated with
kernel `K : Matrix (Fin l) (Fin l) R`, obtained by permuting the rows of `K.kroneckerPowerMat m`
by `digitRevPerm l m`. -/
def polarKernelTransformMatrix {l : ℕ} {R : Type*} [MulZeroOneClass R]
    (K : Matrix (Fin l) (Fin l) R) (m : ℕ) : Matrix (Fin (l ^ m)) (Fin (l ^ m)) R :=
  (K.kroneckerPowerMat m).submatrix (digitRevPerm l m) id

/-- Definitional unfolding of `polarKernelTransformMatrix`. -/
lemma polarKernelTransformMatrix_def {l : ℕ} {R : Type*} [MulZeroOneClass R]
    (K : Matrix (Fin l) (Fin l) R) (m : ℕ) :
    polarKernelTransformMatrix K m = (K.kroneckerPowerMat m).submatrix (digitRevPerm l m) id :=
  (rfl)

/-- At `m = 0`, `polarKernelTransformMatrix K 0` is the $1 \times 1$ identity matrix. -/
@[simp]
theorem polarKernelTransformMatrix_zero {l : ℕ} {R : Type*} [MulZeroOneClass R]
    (K : Matrix (Fin l) (Fin l) R) :
    polarKernelTransformMatrix K 0 = (1 : Matrix (Fin (l ^ 0)) (Fin (l ^ 0)) R) := by
  ext i j
  rw [polarKernelTransformMatrix_def, Matrix.submatrix_apply, id_eq,
    Matrix.kroneckerPowerMat_zero_apply, Fin.eq_zero i, Fin.eq_zero j]
  change (1 : R) = (1 : Matrix (Fin (l ^ 0)) (Fin (l ^ 0)) R) 0 0
  simp

/-- Entrywise evaluation of `polarKernelTransformMatrix K 0`. -/
theorem polarKernelTransformMatrix_zero_apply {l : ℕ} {R : Type*} [MulZeroOneClass R]
    (K : Matrix (Fin l) (Fin l) R) (i j : Fin (l ^ 0)) :
    polarKernelTransformMatrix K 0 i j = 1 := by
  rw [polarKernelTransformMatrix_zero, Fin.eq_zero i, Fin.eq_zero j]
  change (1 : Matrix (Fin (l ^ 0)) (Fin (l ^ 0)) R) 0 0 = 1
  simp

/-- Entrywise evaluation of `polarKernelTransformMatrix K 1` recovers `K`. -/
theorem polarKernelTransformMatrix_one_apply {l : ℕ} {R : Type*} [MonoidWithZero R]
    (K : Matrix (Fin l) (Fin l) R) (i j : Fin l)
    (hi : i.val < l ^ 1 := by simp) (hj : j.val < l ^ 1 := by simp) :
    polarKernelTransformMatrix K 1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ = K i j := by
  rw [polarKernelTransformMatrix_def, Matrix.submatrix_apply, id_eq]
  have hi0 : (⟨i.val, hi⟩ : Fin (l ^ 1)) =
      ⟨(0 : Fin (l ^ 0)).val * l + i.val, Matrix.mul_add_lt_pow 0 i⟩ := Fin.ext (by simp)
  have hj0 : (⟨j.val, hj⟩ : Fin (l ^ 1)) =
      ⟨j.val * l ^ 0 + (0 : Fin (l ^ 0)).val, Matrix.mul_pow_add_lt j 0⟩ := Fin.ext (by simp)
  rw [hi0, digitRevPerm_succ_apply, hj0, Matrix.kroneckerPowerMat_succ_left_apply,
    Matrix.kroneckerPowerMat_zero_apply, mul_one]

/-- At `m = 1`, reindexing `polarKernelTransformMatrix K 1` along `finCongr (pow_one l)` equals
`K`. -/
@[simp]
theorem polarKernelTransformMatrix_one {l : ℕ} {R : Type*} [MonoidWithZero R]
    (K : Matrix (Fin l) (Fin l) R) :
    (polarKernelTransformMatrix K 1).submatrix (finCongr (pow_one l).symm)
      (finCongr (pow_one l).symm) = K := by
  ext i j; exact polarKernelTransformMatrix_one_apply K i j

/-- Every polarizing generator matrix `polarKernelTransformMatrix K m` of an invertible kernel
`K` over a commutative ring is invertible. -/
theorem isUnit_polarKernelTransformMatrix {l : ℕ} {R : Type*} [CommRing R]
    {K : Matrix (Fin l) (Fin l) R} (hK : IsUnit K) (m : ℕ) :
    IsUnit (polarKernelTransformMatrix K m) := by
  rw [polarKernelTransformMatrix_def, Matrix.isUnit_iff_isUnit_det, Matrix.det_permute]
  exact ((Equiv.Perm.sign (digitRevPerm l m)).isUnit.map (Int.castRingHom R)).mul
    ((Matrix.isUnit_iff_isUnit_det (K.kroneckerPowerMat m)).mp
      (Matrix.isUnit_kroneckerPowerMat hK m))

/-- Recursive two-scale entry formula for `polarKernelTransformMatrix K (m + 1)`: at row
`s * l + φ` and column `j * l ^ m + b`, the entry equals
`K φ j * polarKernelTransformMatrix K m s b`. -/
@[simp]
theorem polarKernelTransformMatrix_succ_apply {l : ℕ} {R : Type*} [MonoidWithZero R]
    (K : Matrix (Fin l) (Fin l) R) (m : ℕ)
    (s : Fin (l ^ m)) (φ j : Fin l) (b : Fin (l ^ m))
    (hsφ : s.val * l + φ.val < l ^ (m + 1) := Matrix.mul_add_lt_pow s φ)
    (hjb : j.val * l ^ m + b.val < l ^ (m + 1) := Matrix.mul_pow_add_lt j b) :
    polarKernelTransformMatrix K (m + 1) ⟨s.val * l + φ.val, hsφ⟩ ⟨j.val * l ^ m + b.val, hjb⟩ =
      K φ j * polarKernelTransformMatrix K m s b := by
  rw [polarKernelTransformMatrix_def, Matrix.submatrix_apply, id_eq,
    digitRevPerm_succ_apply l m s φ, Matrix.kroneckerPowerMat_succ_left_apply]
  rfl

/-! ### Binary polarization kernels -/

/-- A binary square matrix `K : Matrix (Fin l) (Fin l) (ZMod 2)` is a *polarization kernel* if
it is invertible over `ZMod 2` and no column permutation `σ` makes `K.submatrix id σ` upper
triangular. -/
def IsPolarizationKernel {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2)) : Prop :=
  IsUnit K ∧ ∀ σ : Equiv.Perm (Fin l), ¬ Matrix.BlockTriangular (K.submatrix id σ) id

/-- Definitional unfolding of `IsPolarizationKernel`. -/
lemma isPolarizationKernel_def {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2)) :
    IsPolarizationKernel K ↔
      IsUnit K ∧ ∀ σ : Equiv.Perm (Fin l), ¬ Matrix.BlockTriangular (K.submatrix id σ) id := Iff.rfl

/-- Characterization of `IsPolarizationKernel K`. -/
@[simp, grind =]
theorem isPolarizationKernel_iff {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2)) :
    IsPolarizationKernel K ↔
      IsUnit K ∧ ∀ σ : Equiv.Perm (Fin l), ¬ Matrix.BlockTriangular (K.submatrix id σ) id := Iff.rfl

/-- Every binary polarization kernel is invertible over `ZMod 2`. -/
theorem IsPolarizationKernel.isUnit {l : ℕ} {K : Matrix (Fin l) (Fin l) (ZMod 2)}
    (hK : IsPolarizationKernel K) : IsUnit K := hK.1

/-- Arıkan's $2 \times 2$ kernel `InformationTheory.arikanKernel` is a binary polarization
kernel. -/
theorem isPolarizationKernel_arikanKernel : IsPolarizationKernel arikanKernel := by
  refine ⟨⟨⟨arikanKernel, arikanKernel, arikanKernel_mul_self, arikanKernel_mul_self⟩, rfl⟩,
    fun σ htri ↦ ?_⟩
  have hlt : (id (0 : Fin 2) : Fin 2) < id (1 : Fin 2) := by decide
  have hzero := htri hlt
  rw [Matrix.submatrix_apply, id_eq, arikanKernel_apply] at hzero
  simp at hzero

/-- The $2 \times 2$ identity matrix is not a binary polarization kernel. -/
theorem not_isPolarizationKernel_one :
    ¬ IsPolarizationKernel (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
  rintro ⟨_, hnot⟩
  refine hnot (Equiv.refl (Fin 2)) fun i j hij ↦ ?_
  rw [Matrix.submatrix_apply, id_eq, Equiv.refl_apply]
  exact Matrix.one_apply_ne (ne_of_gt hij)

/-! ### Channel block likelihoods, polar prefix weights, and recursive polar decomposition -/

/-- Real-valued transition probability weight $W(y \mid c) \in \mathbb{R}$ extracted from a
discrete channel `W : DiscreteChannel (ZMod 2) Y`. -/
def channelWeightOfDiscrete {Y : Type*} (W : DiscreteChannel (ZMod 2) Y)
    (c : ZMod 2) (y : Y) : ℝ := (W c y).toReal

/-- Definitional unfolding of `channelWeightOfDiscrete`. -/
lemma channelWeightOfDiscrete_def {Y : Type*} (W : DiscreteChannel (ZMod 2) Y)
    (c : ZMod 2) (y : Y) : channelWeightOfDiscrete W c y = (W c y).toReal := (rfl)

/-- Pointwise evaluation of `channelWeightOfDiscrete`. -/
@[simp, grind =]
theorem channelWeightOfDiscrete_apply {Y : Type*} (W : DiscreteChannel (ZMod 2) Y)
    (c : ZMod 2) (y : Y) : channelWeightOfDiscrete W c y = (W c y).toReal := (rfl)

/-- Channel weights extracted from a discrete channel are nonnegative. -/
theorem channelWeightOfDiscrete_nonneg {Y : Type*} (W : DiscreteChannel (ZMod 2) Y)
    (c : ZMod 2) (y : Y) : 0 ≤ channelWeightOfDiscrete W c y := ENNReal.toReal_nonneg

/-- Channel weights extracted from a discrete channel are at most `1`. -/
theorem channelWeightOfDiscrete_le_one {Y : Type*} (W : DiscreteChannel (ZMod 2) Y)
    (c : ZMod 2) (y : Y) : channelWeightOfDiscrete W c y ≤ 1 := by
  rw [channelWeightOfDiscrete_apply, ← ENNReal.toReal_one]
  exact (ENNReal.toReal_le_toReal (PMF.apply_ne_top (W c) y) ENNReal.one_ne_top).mpr
    (PMF.coe_le_one (W c) y)

/-- Memoryless block likelihood $\prod_{i=0}^{n-1} W(c_i, y_i)$ of a length-`n` binary input
word `c` and output word `y` under channel weight function `W`. -/
def channelBlockLikelihood {Y : Type*} {n : ℕ} (W : ZMod 2 → Y → ℝ)
    (c : Fin n → ZMod 2) (y : Fin n → Y) : ℝ := ∏ i : Fin n, W (c i) (y i)

/-- Definitional unfolding of `channelBlockLikelihood`. -/
lemma channelBlockLikelihood_def {Y : Type*} {n : ℕ} (W : ZMod 2 → Y → ℝ)
    (c : Fin n → ZMod 2) (y : Fin n → Y) :
    channelBlockLikelihood W c y = ∏ i : Fin n, W (c i) (y i) := (rfl)

/-- Pointwise evaluation of `channelBlockLikelihood`. -/
@[simp, grind =]
theorem channelBlockLikelihood_apply {Y : Type*} {n : ℕ} (W : ZMod 2 → Y → ℝ)
    (c : Fin n → ZMod 2) (y : Fin n → Y) :
    channelBlockLikelihood W c y = ∏ i : Fin n, W (c i) (y i) := (rfl)

/-- Block likelihoods of nonnegative channel weights are nonnegative. -/
theorem channelBlockLikelihood_nonneg {Y : Type*} {n : ℕ} {W : ZMod 2 → Y → ℝ}
    (hW : ∀ c y, 0 ≤ W c y) (c : Fin n → ZMod 2) (y : Fin n → Y) :
    0 ≤ channelBlockLikelihood W c y := Finset.prod_nonneg fun i _ ↦ hW (c i) (y i)

/-- On `channelWeightOfDiscrete W`, `channelBlockLikelihood` matches the memoryless channel
extension `(dmcExtend n W c y).toReal`. -/
theorem channelBlockLikelihood_channelWeightOfDiscrete {Y : Type*} {n : ℕ}
    (W : DiscreteChannel (ZMod 2) Y) (c : Fin n → ZMod 2) (y : Fin n → Y) :
    channelBlockLikelihood (channelWeightOfDiscrete W) c y = (dmcExtend n W c y).toReal := by
  rw [channelBlockLikelihood_def, dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod]
  rfl

/-- Finite set of all length-`n` binary input words `uFull` agreeing with prefix
`u : Fin (i + 1) → ZMod 2` on all indices `k : Fin (i + 1)` with `k.1 < n`. -/
def polarPrefixFinset (n i : ℕ) (u : Fin (i + 1) → ZMod 2) : Finset (Fin n → ZMod 2) :=
  Finset.univ.filter fun uFull ↦ ∀ (k : Fin (i + 1)) (hk : k.val < n), uFull ⟨k.val, hk⟩ = u k

/-- Membership characterization for `polarPrefixFinset`. -/
@[simp, grind =]
theorem mem_polarPrefixFinset_iff {n i : ℕ} {u : Fin (i + 1) → ZMod 2} {uFull : Fin n → ZMod 2} :
    uFull ∈ polarPrefixFinset n i u ↔
      ∀ (k : Fin (i + 1)) (hk : k.val < n), uFull ⟨k.val, hk⟩ = u k := by
  simp [polarPrefixFinset]

/-- The filtered prefix set `polarPrefixFinset n i u` is always nonempty. -/
theorem polarPrefixFinset_nonempty (n i : ℕ) (u : Fin (i + 1) → ZMod 2) :
    (polarPrefixFinset n i u).Nonempty := by
  refine ⟨fun k : Fin n ↦ if hk : k.val < i + 1 then u ⟨k.val, hk⟩ else 0, ?_⟩
  rw [mem_polarPrefixFinset_iff]
  intro k hk
  split_ifs with hlt
  · rfl
  · exact False.elim (hlt k.isLt)

/-- Polar subchannel prefix likelihood weight: sum of `channelBlockLikelihood W (uFull ᵥ* G) y`
over all `uFull : Fin n → ZMod 2` agreeing with `u : Fin (i + 1) → ZMod 2` on indices `< n`. -/
def polarPrefixWeight {Y : Type*} {n : ℕ} (W : ZMod 2 → Y → ℝ)
    (G : Matrix (Fin n) (Fin n) (ZMod 2)) (i : ℕ) (u : Fin (i + 1) → ZMod 2)
    (y : Fin n → Y) : ℝ :=
  ∑ uFull ∈ polarPrefixFinset n i u, channelBlockLikelihood W (uFull ᵥ* G) y

/-- Definitional unfolding of `polarPrefixWeight`. -/
lemma polarPrefixWeight_def {Y : Type*} {n : ℕ} (W : ZMod 2 → Y → ℝ)
    (G : Matrix (Fin n) (Fin n) (ZMod 2)) (i : ℕ) (u : Fin (i + 1) → ZMod 2) (y : Fin n → Y) :
    polarPrefixWeight W G i u y =
      ∑ uFull ∈ polarPrefixFinset n i u, channelBlockLikelihood W (uFull ᵥ* G) y := (rfl)

/-- Polar prefix weights of nonnegative channel weights are nonnegative. -/
theorem polarPrefixWeight_nonneg {Y : Type*} {n : ℕ} {W : ZMod 2 → Y → ℝ}
    (hW : ∀ c y, 0 ≤ W c y) (G : Matrix (Fin n) (Fin n) (ZMod 2)) (i : ℕ)
    (u : Fin (i + 1) → ZMod 2) (y : Fin n → Y) : 0 ≤ polarPrefixWeight W G i u y :=
  Finset.sum_nonneg fun uFull _ ↦ channelBlockLikelihood_nonneg hW (uFull ᵥ* G) y

/-- Max-product polar prefix metric: supremum of `channelBlockLikelihood W (uFull ᵥ* G) y` over
all `uFull : Fin n → ZMod 2` agreeing with `u : Fin (i + 1) → ZMod 2` on indices `< n`. -/
def polarApproxPrefixWeight {Y : Type*} {n : ℕ} (W : ZMod 2 → Y → ℝ)
    (G : Matrix (Fin n) (Fin n) (ZMod 2)) (i : ℕ) (u : Fin (i + 1) → ZMod 2)
    (y : Fin n → Y) : ℝ :=
  (polarPrefixFinset n i u).sup' (polarPrefixFinset_nonempty n i u)
    fun uFull ↦ channelBlockLikelihood W (uFull ᵥ* G) y

/-- Definitional unfolding of `polarApproxPrefixWeight`. -/
lemma polarApproxPrefixWeight_def {Y : Type*} {n : ℕ} (W : ZMod 2 → Y → ℝ)
    (G : Matrix (Fin n) (Fin n) (ZMod 2)) (i : ℕ) (u : Fin (i + 1) → ZMod 2) (y : Fin n → Y) :
    polarApproxPrefixWeight W G i u y =
      (polarPrefixFinset n i u).sup' (polarPrefixFinset_nonempty n i u)
        fun uFull ↦ channelBlockLikelihood W (uFull ᵥ* G) y := (rfl)

/-- Every prefix extension `uFull ∈ polarPrefixFinset n i u` has block likelihood bounded above
by `polarApproxPrefixWeight W G i u y`. -/
theorem le_polarApproxPrefixWeight {Y : Type*} {n : ℕ} (W : ZMod 2 → Y → ℝ)
    (G : Matrix (Fin n) (Fin n) (ZMod 2)) (i : ℕ) (u : Fin (i + 1) → ZMod 2)
    (y : Fin n → Y) {uFull : Fin n → ZMod 2} (hu : uFull ∈ polarPrefixFinset n i u) :
    channelBlockLikelihood W (uFull ᵥ* G) y ≤ polarApproxPrefixWeight W G i u y :=
  Finset.le_sup' (fun v ↦ channelBlockLikelihood W (v ᵥ* G) y) hu

/-- Upper-bound characterization of `polarApproxPrefixWeight`. -/
theorem polarApproxPrefixWeight_le_iff {Y : Type*} {n : ℕ} (W : ZMod 2 → Y → ℝ)
    (G : Matrix (Fin n) (Fin n) (ZMod 2)) (i : ℕ) (u : Fin (i + 1) → ZMod 2)
    (y : Fin n → Y) {M : ℝ} :
    polarApproxPrefixWeight W G i u y ≤ M ↔
      ∀ uFull ∈ polarPrefixFinset n i u, channelBlockLikelihood W (uFull ᵥ* G) y ≤ M :=
  Finset.sup'_le_iff (polarPrefixFinset_nonempty n i u)
    (fun v ↦ channelBlockLikelihood W (v ᵥ* G) y)

/-- Attainment of `polarApproxPrefixWeight` by a maximizing prefix extension in
`polarPrefixFinset n i u`. -/
theorem exists_eq_polarApproxPrefixWeight {Y : Type*} {n : ℕ} (W : ZMod 2 → Y → ℝ)
    (G : Matrix (Fin n) (Fin n) (ZMod 2)) (i : ℕ) (u : Fin (i + 1) → ZMod 2) (y : Fin n → Y) :
    ∃ uFull ∈ polarPrefixFinset n i u,
      polarApproxPrefixWeight W G i u y = channelBlockLikelihood W (uFull ᵥ* G) y :=
  Finset.exists_mem_eq_sup' (polarPrefixFinset_nonempty n i u)
    (fun v ↦ channelBlockLikelihood W (v ᵥ* G) y)

/-- Set-supremum representation of `polarApproxPrefixWeight`. -/
theorem polarApproxPrefixWeight_eq_sSup {Y : Type*} {n : ℕ} (W : ZMod 2 → Y → ℝ)
    (G : Matrix (Fin n) (Fin n) (ZMod 2)) (i : ℕ) (u : Fin (i + 1) → ZMod 2) (y : Fin n → Y) :
    polarApproxPrefixWeight W G i u y =
      sSup ((fun uFull ↦ channelBlockLikelihood W (uFull ᵥ* G) y) ''
        (polarPrefixFinset n i u : Set (Fin n → ZMod 2))) := by
  obtain ⟨uFull, hu, hmax⟩ := exists_eq_polarApproxPrefixWeight W G i u y
  have hgreat : IsGreatest ((fun v ↦ channelBlockLikelihood W (v ᵥ* G) y) ''
      (polarPrefixFinset n i u : Set (Fin n → ZMod 2))) (polarApproxPrefixWeight W G i u y) := by
    refine ⟨⟨uFull, hu, hmax.symm⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact le_polarApproxPrefixWeight W G i u y hv
  exact hgreat.csSup_eq.symm

/-- Positivity of `polarApproxPrefixWeight` when `W 0 (y j)` and `W 1 (y j)` are positive for
all `j : Fin n`. -/
theorem polarApproxPrefixWeight_pos {Y : Type*} {n : ℕ} (W : ZMod 2 → Y → ℝ)
    (G : Matrix (Fin n) (Fin n) (ZMod 2)) (i : ℕ) (u : Fin (i + 1) → ZMod 2)
    (y : Fin n → Y) (hy : ∀ j, 0 < W 0 (y j) ∧ 0 < W 1 (y j)) :
    0 < polarApproxPrefixWeight W G i u y := by
  obtain ⟨uFull, hu⟩ := polarPrefixFinset_nonempty n i u
  refine lt_of_lt_of_le (Finset.prod_pos fun j _ ↦ ?_)
    (le_polarApproxPrefixWeight W G i u y hu)
  generalize (uFull ᵥ* G) j = b
  fin_cases b
  · exact (hy j).1
  · exact (hy j).2

/-- For nonnegative channel weights, the max-product prefix weight is bounded above by the
sum-product prefix weight `polarPrefixWeight`. -/
theorem polarApproxPrefixWeight_le_polarPrefixWeight {Y : Type*} {n : ℕ}
    {W : ZMod 2 → Y → ℝ} (hW : ∀ c y, 0 ≤ W c y)
    (G : Matrix (Fin n) (Fin n) (ZMod 2)) (i : ℕ) (u : Fin (i + 1) → ZMod 2) (y : Fin n → Y) :
    polarApproxPrefixWeight W G i u y ≤ polarPrefixWeight W G i u y := by
  rw [polarApproxPrefixWeight_le_iff]
  exact fun uFull hu ↦
    Finset.single_le_sum (fun v _ ↦ channelBlockLikelihood_nonneg hW (v ᵥ* G) y) hu

/-- Log-likelihood ratio $\ln \frac{W_n^{(i)}(y, u_0^{i-1}, 0)}{W_n^{(i)}(y, u_0^{i-1}, 1)}$ of
the $i$-th polarized bit given previous prefix `uPrev : Fin i → ZMod 2` and received word `y`. -/
def polarBitLLR {Y : Type*} {n : ℕ} (W : ZMod 2 → Y → ℝ)
    (G : Matrix (Fin n) (Fin n) (ZMod 2)) (i : ℕ) (uPrev : Fin i → ZMod 2) (y : Fin n → Y) : ℝ :=
  Real.log (polarPrefixWeight W G i (Fin.snoc uPrev 0) y /
    polarPrefixWeight W G i (Fin.snoc uPrev 1) y)

/-- Definitional unfolding of `polarBitLLR`. -/
lemma polarBitLLR_def {Y : Type*} {n : ℕ} (W : ZMod 2 → Y → ℝ)
    (G : Matrix (Fin n) (Fin n) (ZMod 2)) (i : ℕ) (uPrev : Fin i → ZMod 2) (y : Fin n → Y) :
    polarBitLLR W G i uPrev y =
      Real.log (polarPrefixWeight W G i (Fin.snoc uPrev 0) y /
        polarPrefixWeight W G i (Fin.snoc uPrev 1) y) := (rfl)

/-- Difference-of-logarithms formula for `polarBitLLR` when both bit hypotheses have strictly
positive prefix weights. -/
theorem polarBitLLR_eq_log_sub {Y : Type*} {n : ℕ} (W : ZMod 2 → Y → ℝ)
    (G : Matrix (Fin n) (Fin n) (ZMod 2)) (i : ℕ) (uPrev : Fin i → ZMod 2) (y : Fin n → Y)
    (h0 : 0 < polarPrefixWeight W G i (Fin.snoc uPrev 0) y)
    (h1 : 0 < polarPrefixWeight W G i (Fin.snoc uPrev 1) y) :
    polarBitLLR W G i uPrev y =
      Real.log (polarPrefixWeight W G i (Fin.snoc uPrev 0) y) -
        Real.log (polarPrefixWeight W G i (Fin.snoc uPrev 1) y) :=
  Real.log_div h0.ne' h1.ne'

/-- Nonnegativity of `polarBitLLR` characterizes maximum-likelihood preference for bit `0` over
bit `1` when both prefix weights are strictly positive. -/
theorem polarBitLLR_nonneg_iff {Y : Type*} {n : ℕ} (W : ZMod 2 → Y → ℝ)
    (G : Matrix (Fin n) (Fin n) (ZMod 2)) (i : ℕ) (uPrev : Fin i → ZMod 2) (y : Fin n → Y)
    (h0 : 0 < polarPrefixWeight W G i (Fin.snoc uPrev 0) y)
    (h1 : 0 < polarPrefixWeight W G i (Fin.snoc uPrev 1) y) :
    0 ≤ polarBitLLR W G i uPrev y ↔
      polarPrefixWeight W G i (Fin.snoc uPrev 1) y ≤
        polarPrefixWeight W G i (Fin.snoc uPrev 0) y := by
  rw [polarBitLLR_def, Real.log_nonneg_iff (div_pos h0 h1), one_le_div h1]

/-- Length-$l^m$ subblock $b \mapsto y(j l^m + b)$ of a length-$l^{m+1}$ output word `y`
indexed by outer block `j : Fin l`. -/
def subslice {Y : Type*} {l m : ℕ} (y : Fin (l ^ (m + 1)) → Y) (j : Fin l) : Fin (l ^ m) → Y :=
  fun b ↦ y ⟨j.val * l ^ m + b.val, Matrix.mul_pow_add_lt j b⟩

/-- Definitional unfolding of `subslice`. -/
lemma subslice_def {Y : Type*} {l m : ℕ} (y : Fin (l ^ (m + 1)) → Y) (j : Fin l) :
    subslice y j = fun b ↦ y ⟨j.val * l ^ m + b.val, Matrix.mul_pow_add_lt j b⟩ := (rfl)

/-- Pointwise evaluation of `subslice y j` at `b : Fin (l ^ m)`. -/
@[simp, grind =]
theorem subslice_apply {Y : Type*} {l m : ℕ} (y : Fin (l ^ (m + 1)) → Y) (j : Fin l)
    (b : Fin (l ^ m)) : subslice y j b = y ⟨j.val * l ^ m + b.val, Matrix.mul_pow_add_lt j b⟩ :=
        (rfl)

private lemma eq_of_le_of_not_mul_add_lt {a b l c d : ℕ}
    (hab : a ≤ b) (hd : d < l) (hge : ¬ (a * l + d < b * l + c + 1)) : a = b := by
  by_contra hne
  have hlt : a < b := Nat.lt_of_le_of_ne hab hne
  have hmul : (a + 1) * l ≤ b * l := Nat.mul_le_mul_right l hlt
  rw [Nat.succ_mul] at hmul
  omega

/-- Tail index bound `φ' - (φ + 1) < l - 1 - φ` when `s' ≤ s` and
`s * l + φ + 1 ≤ s' * l + φ'`. -/
theorem tail_sub_lt {l m : ℕ} (s : Fin (l ^ m)) (φ : Fin l)
    (s' : Fin (s.val + 1)) (φ' : Fin l) (hge : ¬ (s'.val * l + φ'.val < s.val * l + φ.val + 1)) :
    φ'.val - (φ.val + 1) < l - 1 - φ.val := by
  have hs' : s'.val = s.val := eq_of_le_of_not_mul_add_lt (Nat.lt_succ_iff.mp s'.isLt) φ'.isLt hge
  rw [hs'] at hge
  omega

/-- Induced length-$(s + 1)$ prefix on the $j$-th subchannel of size $l^m$, formed by
multiplying each $l$-bit input row (completed on row `s` beyond `φ` by `uExt`) on the right by
the $j$-th column of `K`. -/
def thetaBlock {l m : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (s : Fin (l ^ m)) (φ : Fin l) (u : Fin (s.val * l + φ.val + 1) → ZMod 2)
    (uExt : Fin (l - 1 - φ.val) → ZMod 2) (j : Fin l) : Fin (s.val + 1) → ZMod 2 :=
  fun s' ↦ ∑ φ' : Fin l,
    (if h : s'.val * l + φ'.val < s.val * l + φ.val + 1 then u ⟨s'.val * l + φ'.val, h⟩
      else uExt ⟨φ'.val - (φ.val + 1), tail_sub_lt s φ s' φ' h⟩) * K φ' j

/-- Definitional unfolding of `thetaBlock`. -/
lemma thetaBlock_def {l m : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (s : Fin (l ^ m)) (φ : Fin l) (u : Fin (s.val * l + φ.val + 1) → ZMod 2)
    (uExt : Fin (l - 1 - φ.val) → ZMod 2) (j : Fin l) :
    thetaBlock K s φ u uExt j = fun s' ↦ ∑ φ' : Fin l,
      (if h : s'.val * l + φ'.val < s.val * l + φ.val + 1 then u ⟨s'.val * l + φ'.val, h⟩
        else uExt ⟨φ'.val - (φ.val + 1), tail_sub_lt s φ s' φ' h⟩) * K φ' j := (rfl)

/-- Pointwise evaluation of `thetaBlock K s φ u uExt j` at `s' : Fin (s.1 + 1)`. -/
@[simp, grind =]
theorem thetaBlock_apply {l m : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (s : Fin (l ^ m)) (φ : Fin l) (u : Fin (s.val * l + φ.val + 1) → ZMod 2)
    (uExt : Fin (l - 1 - φ.val) → ZMod 2) (j : Fin l) (s' : Fin (s.val + 1)) :
    thetaBlock K s φ u uExt j s' = ∑ φ' : Fin l,
      (if h : s'.val * l + φ'.val < s.val * l + φ.val + 1 then u ⟨s'.val * l + φ'.val, h⟩
        else uExt ⟨φ'.val - (φ.val + 1), tail_sub_lt s φ s' φ' h⟩) * K φ' j := (rfl)

private abbrev PolarPrefixSet (n i : ℕ) (u : Fin (i + 1) → ZMod 2) : Type :=
  { uFull : Fin n → ZMod 2 // ∀ (k : Fin (i + 1)) (hk : k.val < n), uFull ⟨k.val, hk⟩ = u k }

private def rowTransform {l m : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (uFull : Fin (l ^ (m + 1)) → ZMod 2) (j : Fin l) (s' : Fin (l ^ m)) : ZMod 2 :=
  ∑ φ' : Fin l, uFull ⟨s'.val * l + φ'.val, Matrix.mul_add_lt_pow s' φ'⟩ * K φ' j

private lemma vecMul_polarKernelTransformMatrix_succ {l m : ℕ}
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) (uFull : Fin (l ^ (m + 1)) → ZMod 2)
    (j : Fin l) (b : Fin (l ^ m)) :
    (uFull ᵥ* polarKernelTransformMatrix K (m + 1))
        ⟨j.val * l ^ m + b.val, Matrix.mul_pow_add_lt j b⟩ =
      (rowTransform K uFull j ᵥ* polarKernelTransformMatrix K m) b := by
  simp only [Matrix.vecMul_apply, Matrix.col_apply, dotProduct, rowTransform]
  rw [← Equiv.sum_comp (rightDigitEquiv l m), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun φ' _ ↦ ?_
  rw [rightDigitEquiv_apply, polarKernelTransformMatrix_succ_apply K m s' φ' j b, mul_assoc]

private lemma channelBlockLikelihood_polarKernelTransformMatrix_succ {Y : Type*} {l m : ℕ}
    (W : ZMod 2 → Y → ℝ) (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (uFull : Fin (l ^ (m + 1)) → ZMod 2) (y : Fin (l ^ (m + 1)) → Y) :
    channelBlockLikelihood W (uFull ᵥ* polarKernelTransformMatrix K (m + 1)) y =
      ∏ j : Fin l, channelBlockLikelihood W
        (rowTransform K uFull j ᵥ* polarKernelTransformMatrix K m) (subslice y j) := by
  rw [channelBlockLikelihood_def, ← Equiv.prod_comp (leftDigitEquiv l m), Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [channelBlockLikelihood_def]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  rw [leftDigitEquiv_apply, vecMul_polarKernelTransformMatrix_succ, subslice_apply]

private lemma sigma_polarPrefix_ext {l m : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (s : Fin (l ^ m)) (φ : Fin l) (u : Fin (s.val * l + φ.val + 1) → ZMod 2)
    {uExt₁ uExt₂ : Fin (l - 1 - φ.val) → ZMod 2}
    {v₁ : ∀ j : Fin l, PolarPrefixSet (l ^ m) s.val (thetaBlock K s φ u uExt₁ j)}
    {v₂ : ∀ j : Fin l, PolarPrefixSet (l ^ m) s.val (thetaBlock K s φ u uExt₂ j)}
    (hu : uExt₁ = uExt₂)
    (hv : ∀ (j : Fin l) (s' : Fin (l ^ m)), (v₁ j).val s' = (v₂ j).val s') :
    (⟨uExt₁, v₁⟩ : Σ uExt,
        ∀ j : Fin l, PolarPrefixSet (l ^ m) s.val (thetaBlock K s φ u uExt j)) =
      ⟨uExt₂, v₂⟩ := by
  subst hu; congr 1; funext j; exact Subtype.ext (funext (hv j))

private def splitRightFin {l m : ℕ} (hl : 0 < l) (r : Fin (l ^ (m + 1))) :
    Fin (l ^ m) × Fin l :=
  (⟨r.val / l, Nat.div_lt_of_lt_mul
      (by rw [← pow_succ']; exact r.isLt)⟩, ⟨r.val % l, Nat.mod_lt r.val hl⟩)

private lemma splitRightFin_eq {l m : ℕ} (hl : 0 < l) (r : Fin (l ^ (m + 1))) :
    (splitRightFin hl r).1.val * l + (splitRightFin hl r).2.val = r.val := by
  change (r.val / l) * l + r.val % l = r.val; rw [Nat.mul_comm, Nat.div_add_mod]

private lemma splitRightFin_mul_add {l m : ℕ} (hl : 0 < l) (s : Fin (l ^ m)) (φ : Fin l) :
    splitRightFin hl ⟨s.val * l + φ.val, Matrix.mul_add_lt_pow s φ⟩ = (s, φ) := by
  ext
  · change (s.val * l + φ.val) / l = s.val
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hl, Nat.div_eq_of_lt φ.isLt, Nat.zero_add]
  · change (s.val * l + φ.val) % l = φ.val
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt φ.isLt]

private def splitPrefixCell {l m : ℕ} {K : Matrix (Fin l) (Fin l) (ZMod 2)}
    (s : Fin (l ^ m)) (φ : Fin l)
    (u : Fin (s.val * l + φ.val + 1) → ZMod 2) (uExt : Fin (l - 1 - φ.val) → ZMod 2)
    (v : ∀ j : Fin l, PolarPrefixSet (l ^ m) s.val (thetaBlock K s φ u uExt j))
    (Kinv : Matrix (Fin l) (Fin l) (ZMod 2)) (sp : Fin (l ^ m) × Fin l) : ZMod 2 :=
  if hs' : sp.1.val < s.val + 1 then
    if hlt : sp.1.val * l + sp.2.val < s.val * l + φ.val + 1 then u ⟨sp.1.val * l + sp.2.val, hlt⟩
    else uExt ⟨sp.2.val - (φ.val + 1), tail_sub_lt s φ ⟨sp.1.val, hs'⟩ sp.2 hlt⟩
  else ((fun j : Fin l ↦ (v j).val sp.1) ᵥ* Kinv) sp.2

private lemma splitPrefixCell_apply {l m : ℕ} {K : Matrix (Fin l) (Fin l) (ZMod 2)}
    (s : Fin (l ^ m)) (φ : Fin l)
    (u : Fin (s.val * l + φ.val + 1) → ZMod 2) (uExt : Fin (l - 1 - φ.val) → ZMod 2)
    (v : ∀ j : Fin l, PolarPrefixSet (l ^ m) s.val (thetaBlock K s φ u uExt j))
    (Kinv : Matrix (Fin l) (Fin l) (ZMod 2)) (sp : Fin (l ^ m) × Fin l) :
    splitPrefixCell s φ u uExt v Kinv sp =
      if hs' : sp.1.val < s.val + 1 then
        if hlt : sp.1.val * l + sp.2.val < s.val * l + φ.val + 1 then u ⟨sp.1.val * l +
            sp.2.val, hlt⟩
        else uExt ⟨sp.2.val - (φ.val + 1), tail_sub_lt s φ ⟨sp.1.val, hs'⟩ sp.2 hlt⟩
      else ((fun j : Fin l ↦ (v j).val sp.1) ᵥ* Kinv) sp.2 := rfl

private lemma splitPrefixCell_mul_add {l m : ℕ} (hl : 0 < l)
    {K : Matrix (Fin l) (Fin l) (ZMod 2)} (s : Fin (l ^ m)) (φ : Fin l)
    (u : Fin (s.val * l + φ.val + 1) → ZMod 2) (uExt : Fin (l - 1 - φ.val) → ZMod 2)
    (v : ∀ j : Fin l, PolarPrefixSet (l ^ m) s.val (thetaBlock K s φ u uExt j))
    (Kinv : Matrix (Fin l) (Fin l) (ZMod 2)) (s' : Fin (l ^ m)) (φ' : Fin l) :
    splitPrefixCell s φ u uExt v Kinv
        (splitRightFin hl ⟨s'.val * l + φ'.val, Matrix.mul_add_lt_pow s' φ'⟩) =
      if hs' : s'.val < s.val + 1 then
        if hlt : s'.val * l + φ'.val < s.val * l + φ.val + 1 then u ⟨s'.val * l + φ'.val, hlt⟩
        else uExt ⟨φ'.val - (φ.val + 1), tail_sub_lt s φ ⟨s'.val, hs'⟩ φ' hlt⟩
      else ((fun j : Fin l ↦ (v j).val s') ᵥ* Kinv) φ' := by
  rw [splitRightFin_mul_add hl s' φ', splitPrefixCell_apply]

private def polarPrefixSplitEquiv {l m : ℕ} (hl : 0 < l)
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) (hK : IsUnit K)
    (s : Fin (l ^ m)) (φ : Fin l) (u : Fin (s.val * l + φ.val + 1) → ZMod 2) :
    PolarPrefixSet (l ^ (m + 1)) (s.val * l + φ.val) u ≃
      Σ uExt : Fin (l - 1 - φ.val) → ZMod 2,
        ∀ j : Fin l, PolarPrefixSet (l ^ m) s.val (thetaBlock K s φ u uExt j) where
  toFun uFull :=
    let uExt : Fin (l - 1 - φ.val) → ZMod 2 := fun t ↦
      uFull.val ⟨s.val * l + (φ.val + 1 + t.val), Matrix.mul_add_lt_pow s ⟨φ.val + 1 +
          t.val, by omega⟩⟩
    ⟨uExt, fun j ↦ ⟨rowTransform K uFull.val j, fun k hk ↦ by
      rw [rowTransform, thetaBlock_apply]
      refine Finset.sum_congr rfl fun φ' _ ↦ congrArg (· * K φ' j) ?_
      split_ifs with hlt
      · exact uFull.property ⟨k.val * l +
          φ'.val, hlt⟩ (Nat.lt_of_lt_of_le hlt (Matrix.mul_add_lt_pow s φ))
      · have hk_eq : k.val = s.val :=
          eq_of_le_of_not_mul_add_lt (Nat.lt_succ_iff.mp k.isLt) φ'.isLt hlt
        rw [hk_eq] at hlt
        refine congrArg uFull.val (Fin.ext ?_); dsimp only; rw [hk_eq]; omega⟩⟩
  invFun p :=
    let Kinv : Matrix (Fin l) (Fin l) (ZMod 2) := ↑(hK.unit⁻¹)
    ⟨fun r ↦ splitPrefixCell s φ u p.1 p.2 Kinv (splitRightFin hl r), fun k hk ↦ by
      have hdm := splitRightFin_eq hl ⟨k.val, hk⟩
      dsimp only at hdm
      have hs'_lt : (splitRightFin hl ⟨k.val, hk⟩).1.val < s.val + 1 := by
        by_contra hge
        have hmul : (s.val + 1) * l ≤ (splitRightFin hl ⟨k.val, hk⟩).1.val * l :=
          Nat.mul_le_mul_right l (Nat.le_of_not_gt hge)
        rw [Nat.succ_mul] at hmul; omega
      have hlt : (splitRightFin hl ⟨k.val, hk⟩).1.val * l +
          (splitRightFin hl ⟨k.val, hk⟩).2.val < s.val * l + φ.val + 1 := by rw [hdm]; exact k.isLt
      dsimp only; rw [splitPrefixCell_apply]; split_ifs
      exact congrArg u (Fin.ext hdm)⟩
  left_inv uFull := by
    ext r
    have hdm := splitRightFin_eq hl r
    dsimp only; rw [splitPrefixCell_apply]
    split_ifs with hs' hlt
    · rw [← uFull.property ⟨(splitRightFin hl r).1.val * l + (splitRightFin hl r).2.val, hlt⟩
        (Nat.lt_of_lt_of_le hlt (Matrix.mul_add_lt_pow s φ))]
      exact congrArg uFull.val (Fin.ext hdm)
    · have hs'_eq : (splitRightFin hl r).1.val = s.val :=
        eq_of_le_of_not_mul_add_lt (Nat.lt_succ_iff.mp hs') (splitRightFin hl r).2.isLt hlt
      rw [hs'_eq] at hlt
      refine congrArg uFull.val (Fin.ext ?_); dsimp only
      calc s.val * l + (φ.val + 1 + ((splitRightFin hl r).2.val - (φ.val + 1)))
          = (splitRightFin hl r).1.val * l + (splitRightFin hl r).2.val := by rw [hs'_eq]; omega
        _ = r.val := hdm
    · have hrow : (fun j : Fin l ↦ rowTransform K uFull.val j (splitRightFin hl r).1) =
          (fun ψ : Fin l ↦ uFull.val ⟨(splitRightFin hl r).1.val * l + ψ.val,
            Matrix.mul_add_lt_pow (splitRightFin hl r).1 ψ⟩) ᵥ* K := by
        ext j; rw [rowTransform, Matrix.vecMul_eq_sum]; simp [smul_eq_mul]
      have hmul_inv : K * (↑(hK.unit⁻¹) : Matrix (Fin l) (Fin l) (ZMod 2)) = 1 := by
        simpa [hK.unit_spec] using hK.unit.mul_inv
      rw [hrow, Matrix.vecMul_vecMul, hmul_inv, Matrix.vecMul_one]
      exact congrArg uFull.val (Fin.ext hdm)
  right_inv p := by
    obtain ⟨uExt, v⟩ := p
    set Kinv : Matrix (Fin l) (Fin l) (ZMod 2) := ↑(hK.unit⁻¹)
    have huExt : (fun t : Fin (l - 1 - φ.val) ↦
        splitPrefixCell s φ u uExt v Kinv (splitRightFin hl ⟨s.val * l + (φ.val + 1 + t.val),
          Matrix.mul_add_lt_pow s ⟨φ.val + 1 + t.val, by omega⟩⟩)) = uExt := by
      funext t
      rw [splitPrefixCell_mul_add hl s φ u uExt v Kinv s ⟨φ.val + 1 + t.val, by omega⟩]
      split_ifs with hs' hlt
      · exfalso; dsimp only at hlt; omega
      · refine congrArg uExt (Fin.ext ?_); dsimp only; omega
      · exfalso; exact hs' (Nat.lt_succ_self s.val)
    refine sigma_polarPrefix_ext K s φ u huExt fun j s' ↦ ?_
    by_cases hs' : s'.val < s.val + 1
    · trans thetaBlock K s φ u uExt j ⟨s'.val, hs'⟩
      · dsimp only [rowTransform]; rw [thetaBlock_apply]
        refine Finset.sum_congr rfl fun φ' _ ↦ congrArg (· * K φ' j) ?_
        rw [splitPrefixCell_mul_add hl s φ u uExt v Kinv s' φ']
        split_ifs <;> rfl
      · exact ((v j).property ⟨s'.val, hs'⟩ s'.isLt).symm
    · have hrow : (fun φ' : Fin l ↦ splitPrefixCell s φ u uExt v Kinv
          (splitRightFin hl ⟨s'.val * l + φ'.val, Matrix.mul_add_lt_pow s' φ'⟩)) =
          (fun j' : Fin l ↦ (v j').val s') ᵥ* Kinv := by
        funext φ'; rw [splitPrefixCell_mul_add hl s φ u uExt v Kinv s' φ']; split_ifs; rfl
      change (∑ φ' : Fin l, _ * K φ' j) = (v j).val s'
      have hcongr : (∑ φ' : Fin l, splitPrefixCell s φ u uExt v Kinv
          (splitRightFin hl ⟨s'.val * l + φ'.val, Matrix.mul_add_lt_pow s' φ'⟩) * K φ' j) =
          (∑ φ' : Fin l, ((fun j' : Fin l ↦ (v j').val s') ᵥ* Kinv) φ' * K φ' j) :=
        Finset.sum_congr rfl fun φ' _ ↦ by rw [congrFun hrow φ']
      have hsum : (∑ φ' : Fin l, ((fun j' : Fin l ↦ (v j').val s') ᵥ* Kinv) φ' * K φ' j) =
          ((((fun j' : Fin l ↦ (v j').val s') ᵥ* Kinv) ᵥ* K) j) := by
        simp only [Matrix.vecMul_apply, Matrix.col_apply, dotProduct]
      have hinv_mul : Kinv * K = 1 := by simpa [Kinv, hK.unit_spec] using hK.unit.inv_mul
      rw [hcongr, hsum, Matrix.vecMul_vecMul, hinv_mul, Matrix.vecMul_one]

/-- **Recursive polar subchannel likelihood decomposition**: for any kernel size `l > 0`,
invertible binary kernel `K : Matrix (Fin l) (Fin l) (ZMod 2)`, block index `s : Fin (l ^ m)`,
phase `φ : Fin l`, prefix `u : Fin (s.1 * l + φ.1 + 1) → ZMod 2`, and output word
`y : Fin (l ^ (m + 1)) → Y`, the `(m + 1)`-stage polar prefix weight at index `s * l + φ`
factors as the sum over tail extensions `uExt : Fin (l - 1 - φ.1) → ZMod 2` of the product
over `j : Fin l` of the `m`-stage polar prefix weights at index `s` along `thetaBlock K s φ u
uExt j` and `subslice y j`. -/
theorem polarPrefixWeight_polarKernelTransformMatrix {Y : Type*} {l m : ℕ} (hl : 0 < l)
    (W : ZMod 2 → Y → ℝ) (K : Matrix (Fin l) (Fin l) (ZMod 2)) (hK : IsUnit K)
    (s : Fin (l ^ m)) (φ : Fin l) (u : Fin (s.val * l + φ.val + 1) → ZMod 2)
    (y : Fin (l ^ (m + 1)) → Y) :
    polarPrefixWeight W (polarKernelTransformMatrix K (m + 1)) (s.val * l + φ.val) u y =
      ∑ uExt : Fin (l - 1 - φ.val) → ZMod 2,
        ∏ j : Fin l,
          polarPrefixWeight W (polarKernelTransformMatrix K m) s.val
            (thetaBlock K s φ u uExt j) (subslice y j) := by
  calc polarPrefixWeight W (polarKernelTransformMatrix K (m + 1)) (s.val * l + φ.val) u y
      = ∑ uFull : PolarPrefixSet (l ^ (m + 1)) (s.val * l + φ.val) u,
          channelBlockLikelihood W (uFull.val ᵥ* polarKernelTransformMatrix K (m + 1)) y := by
        rw [polarPrefixWeight_def]
        exact Finset.sum_subtype (polarPrefixFinset (l ^ (m + 1)) (s.val * l + φ.val) u)
          (fun x ↦ mem_polarPrefixFinset_iff)
          (fun uFull ↦
            channelBlockLikelihood W (uFull ᵥ* polarKernelTransformMatrix K (m + 1)) y)
    _ = ∑ p : (Σ uExt : Fin (l - 1 - φ.val) → ZMod 2,
          ∀ j : Fin l, PolarPrefixSet (l ^ m) s.val (thetaBlock K s φ u uExt j)),
          ∏ j : Fin l, channelBlockLikelihood W
            ((p.2 j).val ᵥ* polarKernelTransformMatrix K m) (subslice y j) :=
        Fintype.sum_equiv (polarPrefixSplitEquiv hl K hK s φ u) _ _ fun uFull ↦
          channelBlockLikelihood_polarKernelTransformMatrix_succ W K uFull.val y
    _ = ∑ uExt : Fin (l - 1 - φ.val) → ZMod 2,
          ∑ v : (∀ j : Fin l, PolarPrefixSet (l ^ m) s.val (thetaBlock K s φ u uExt j)),
            ∏ j : Fin l, channelBlockLikelihood W
              ((v j).val ᵥ* polarKernelTransformMatrix K m) (subslice y j) :=
        Fintype.sum_sigma _
    _ = ∑ uExt : Fin (l - 1 - φ.val) → ZMod 2,
          ∏ j : Fin l,
            ∑ vj : PolarPrefixSet (l ^ m) s.val (thetaBlock K s φ u uExt j),
              channelBlockLikelihood W
                (vj.val ᵥ* polarKernelTransformMatrix K m) (subslice y j) :=
        Finset.sum_congr rfl fun uExt _ ↦ (Fintype.prod_sum fun j
          (vj : PolarPrefixSet (l ^ m) s.val (thetaBlock K s φ u uExt j)) ↦
          channelBlockLikelihood W (vj.val ᵥ* polarKernelTransformMatrix K m) (subslice y j)).symm
    _ = ∑ uExt : Fin (l - 1 - φ.val) → ZMod 2,
          ∏ j : Fin l,
            polarPrefixWeight W (polarKernelTransformMatrix K m) s.val
              (thetaBlock K s φ u uExt j) (subslice y j) := by
        refine Finset.sum_congr rfl fun uExt _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
        rw [polarPrefixWeight_def]
        exact (Finset.sum_subtype (polarPrefixFinset (l ^ m) s.val (thetaBlock K s φ u uExt j))
          (fun x ↦ mem_polarPrefixFinset_iff)
          (fun vj ↦
            channelBlockLikelihood W (vj ᵥ* polarKernelTransformMatrix K m) (subslice y j))).symm

end InformationTheory
