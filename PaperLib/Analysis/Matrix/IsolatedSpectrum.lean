module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.Analysis.Complex.Conformal.Rouche
public import TauCeti.Analysis.Matrix.Exponential.Block
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Normed.Ring.StableSequence

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.Polynomial.Order
import TauCeti.LinearAlgebra.Matrix.Charpoly.Symplectic

/-!
# Isolated Simple Eigenvalue Perturbation, Matrix Exponential Stability, and Symplectic Multipliers

For complete normed algebras and finite square matrices over `ℝ` and `ℂ`, this module develops:

1. **Banach-algebra and matrix exponential perturbation**: noncommutative power perturbation,
   `‖exp (t • (x + y)) - exp (t • x)‖ ≤ |t| * Real.exp (|t| * (‖x‖ + ‖y‖)) * ‖y‖` with `ℓ_∞` and
   `ℓ₂` matrix specializations, and block-diagonal exponential scaling.
2. **Determinant perturbation and Rouché isolated simple eigenvalue stability**: Hadamard–Leibniz
   bounds `‖(1 + B).det - 1‖ ≤ (∏ i, (1 + ∑ j, ‖B i j‖)) - 1 ≤ (1 + ‖B‖) ^ N - 1`, exact Rouché
   zero-count preservation around an isolated simple eigenvalue of `A = V * diagonal d * V⁻¹`,
   local existence/uniqueness of a simple perturbed root, and linear sensitivity
   `‖ν - d i₀‖ ≤ 2 * N ^ 2 * TauCeti.conditionNumber V * ‖E‖`.
3. **Symplectic reciprocal-conjugate symmetry and unit-circle persistence**: complex symmetry
   `ν ≠ 0 ∧ charpoly.IsRoot (star ν)⁻¹` for real symplectic matrices, Möbius reflection distance
   `‖(star ν)⁻¹ - μ‖ = ‖ν - μ‖ / ‖ν‖`, Krein unit-circle locking `‖ν‖ = 1`, and persistence for
   diagonalizable unit-circle multipliers.
4. **Two-dimensional non-vacuity and sharpness witnesses**: `2 × 2` witnesses for isolated simple
   eigenvalue perturbation and symplectic rotation persistence, plus a Krein-collision
   counterexample splitting a repeated `+1` eigenvalue off the unit circle.

## Main declarations

- `NormedSpace.norm_add_pow_sub_pow_le`, `NormedSpace.norm_exp_add_sub_exp_le`,
  `NormedSpace.norm_exp_smul_add_sub_exp_smul_le`,
  `NormedSpace.norm_exp_real_smul_add_sub_exp_real_smul_le`,
  `Matrix.linfty_opNorm_exp_smul_add_sub_exp_smul_le`,
  `Matrix.l2_opNorm_exp_smul_add_sub_exp_smul_le`, `Matrix.exp_fromBlocks_diagonal_smul`.
- `Matrix.norm_det_one_add_sub_one_le_prod`, `Matrix.norm_det_one_add_sub_one_le`,
  `Matrix.finsum_analyticOrderNatAt_charpoly_diagonal_add_eq_one`,
  `Matrix.existsUnique_ball_isRoot_charpoly_add_of_linftyCondNumber`,
  `Matrix.existsUnique_ball_isRoot_charpoly_add_of_l2CondNumber`,
  `Matrix.existsUnique_ball_half_sep_isRoot_and_norm_sub_le`.
- `Complex.norm_inv_star_sub_of_norm_eq_one`,
  `Matrix.norm_eq_one_of_existsUnique_ball_of_isRoot_inv_star`,
  `Matrix.ne_zero_and_isRoot_inv_star_of_mem_symplecticGroup_real`,
  `Matrix.existsUnique_unit_circle_isRoot_of_mem_symplecticGroup_real`.
- `Matrix.isolated_simple_eig_twoByTwo_witness`, `Matrix.symplectic_unit_circle_rotation_witness`,
  `Matrix.symplectic_krein_collision_counterexample`.
-/

public section

open scoped Nat

namespace NormedSpace

variable {𝔸 : Type*} [NormedRing 𝔸]

/-- Noncommutative power perturbation bound in any normed ring. -/
theorem norm_add_pow_sub_pow_le (x y : 𝔸) :
    ∀ k : ℕ, ‖(x + y) ^ k - x ^ k‖ ≤ k * (‖x‖ + ‖y‖) ^ (k - 1) * ‖y‖
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
    have ih := norm_add_pow_sub_pow_le x y (k + 1)
    have hsplit : (x + y) ^ (k + 2) - x ^ (k + 2) =
        ((x + y) ^ (k + 1) - x ^ (k + 1)) * x + (x + y) ^ (k + 1) * y := by
      simp only [pow_succ]; noncomm_ring
    have hpow : ‖(x + y) ^ (k + 1)‖ ≤ (‖x‖ + ‖y‖) ^ (k + 1) :=
      (norm_pow_le' (x + y) (Nat.succ_pos k)).trans
        (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) _)
    calc ‖(x + y) ^ (k + 2) - x ^ (k + 2)‖
        ≤ ‖((x + y) ^ (k + 1) - x ^ (k + 1)) * x‖ + ‖(x + y) ^ (k + 1) * y‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ ‖(x + y) ^ (k + 1) - x ^ (k + 1)‖ * ‖x‖ + ‖(x + y) ^ (k + 1)‖ * ‖y‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ ((↑(k + 1) : ℝ) * (‖x‖ + ‖y‖) ^ k * ‖y‖) * ‖x‖ + (‖x‖ + ‖y‖) ^ (k + 1) * ‖y‖ := by
          gcongr; simpa using ih
      _ ≤ ((↑(k + 1) : ℝ) * (‖x‖ + ‖y‖) ^ k * ‖y‖) * (‖x‖ + ‖y‖) +
            (‖x‖ + ‖y‖) ^ (k + 1) * ‖y‖ := by gcongr; linarith [norm_nonneg y]
      _ = (↑(k + 2) : ℝ) * (‖x‖ + ‖y‖) ^ (k + 1) * ‖y‖ := by push_cast; ring

/-- Exponential perturbation bound in any complete normed `ℚ`-algebra. -/
theorem norm_exp_add_sub_exp_le [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] (x y : 𝔸) :
    ‖exp (x + y) - exp x‖ ≤ Real.exp (‖x‖ + ‖y‖) * ‖y‖ := by
  have hdiff : HasSum (fun k : ℕ ↦ (k !⁻¹ : ℚ) • ((x + y) ^ k - x ^ k)) (exp (x + y) - exp x) := by
    simpa only [smul_sub] using
      (exp_series_hasSum_exp' (𝕂 := ℚ) (x + y)).sub (exp_series_hasSum_exp' (𝕂 := ℚ) x)
  have hshift : HasSum (fun k : ℕ ↦ ((k + 1)!⁻¹ : ℚ) • ((x + y) ^ (k + 1) - x ^ (k + 1)))
      (exp (x + y) - exp x) := by rw [← hasSum_nat_add_iff' 1] at hdiff; simpa using hdiff
  have hreal : HasSum (fun k : ℕ ↦ ((k !⁻¹ : ℝ) * (‖x‖ + ‖y‖) ^ k) * ‖y‖)
      (Real.exp (‖x‖ + ‖y‖) * ‖y‖) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa only [smul_eq_mul] using (exp_series_hasSum_exp' (𝕂 := ℝ) (‖x‖ + ‖y‖)).mul_right ‖y‖
  rw [← hshift.tsum_eq]; refine tsum_of_norm_bounded hreal fun k ↦ ?_
  rw [norm_smul, ← Rat.norm_cast_real]
  have hfac : ‖(((k + 1)!⁻¹ : ℚ) : ℝ)‖ = ((k + 1)! : ℝ)⁻¹ := by
    rw [Rat.cast_inv, Rat.cast_natCast, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hpow : ‖(x + y) ^ (k + 1) - x ^ (k + 1)‖ ≤ (↑(k + 1) : ℝ) * (‖x‖ + ‖y‖) ^ k * ‖y‖ := by
    simpa using norm_add_pow_sub_pow_le x y (k + 1)
  have hcancel : ((k + 1)! : ℝ)⁻¹ * (↑(k + 1) : ℝ) = (k ! : ℝ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm ((↑(k + 1) : ℝ)⁻¹),
      inv_mul_cancel_right₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))]
  calc ‖(((k + 1)!⁻¹ : ℚ) : ℝ)‖ * ‖(x + y) ^ (k + 1) - x ^ (k + 1)‖
      ≤ ((k + 1)! : ℝ)⁻¹ * ((↑(k + 1) : ℝ) * (‖x‖ + ‖y‖) ^ k * ‖y‖) := by
        rw [hfac]; exact mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = (((k + 1)! : ℝ)⁻¹ * (↑(k + 1) : ℝ)) * (‖x‖ + ‖y‖) ^ k * ‖y‖ := by ring
    _ = ((k !⁻¹ : ℝ) * (‖x‖ + ‖y‖) ^ k) * ‖y‖ := by rw [hcancel]

/-- Scaled exponential perturbation bound in any complete normed `𝕜`-algebra (`[RCLike 𝕜]`). -/
theorem norm_exp_smul_add_sub_exp_smul_le {𝕜 : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 𝔸]
    [CompleteSpace 𝔸] (t : 𝕜) (x y : 𝔸) :
    ‖exp (t • (x + y)) - exp (t • x)‖ ≤ ‖t‖ * Real.exp (‖t‖ * (‖x‖ + ‖y‖)) * ‖y‖ := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ 𝕜 𝔸
  rw [smul_add]; have h1 := norm_exp_add_sub_exp_le (t • x) (t • y)
  rw [norm_smul, norm_smul, ← mul_add] at h1; exact h1.trans_eq (by ring)

/-- Real-time exponential perturbation bound in any complete normed `ℝ`-algebra. -/
theorem norm_exp_real_smul_add_sub_exp_real_smul_le [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (t : ℝ) (x y : 𝔸) :
    ‖exp (t • (x + y)) - exp (t • x)‖ ≤ |t| * Real.exp (|t| * (‖x‖ + ‖y‖)) * ‖y‖ := by
  simpa only [Real.norm_eq_abs] using norm_exp_smul_add_sub_exp_smul_le t x y

end NormedSpace

namespace Complex

/-- **Möbius unit-circle reflection distance**: for `μ, ν : ℂ` with `‖μ‖ = 1` and `ν ≠ 0`,
`‖(star ν)⁻¹ - μ‖ = ‖ν - μ‖ / ‖ν‖`. -/
theorem norm_inv_star_sub_of_norm_eq_one {μ ν : ℂ} (hμ : ‖μ‖ = 1) (hν : ν ≠ 0) :
    ‖(star ν)⁻¹ - μ‖ = ‖ν - μ‖ / ‖ν‖ := by
  have hstar_ne : star ν ≠ 0 := star_ne_zero.mpr hν
  have hμ_mul : μ * star μ = 1 := by
    rw [star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ, one_pow, Complex.ofReal_one]
  rw [show (star ν)⁻¹ - μ = -μ * star (ν - μ) / star ν by
      rw [eq_div_iff hstar_ne, sub_mul, inv_mul_cancel₀ hstar_ne, star_sub]
      linear_combination -hμ_mul,
    norm_div, norm_mul, norm_neg, hμ, one_mul, norm_star, norm_star]

end Complex

namespace Matrix

/-- Scaled block-diagonal matrix exponential factorization over any complete normed `ℚ`-algebra. -/
@[simp] theorem exp_fromBlocks_diagonal_smul {R S m n : Type*} [NormedRing R] [CompleteSpace R]
    [NormedAlgebra ℚ R] [SMulZeroClass S R] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (t : S) (A : Matrix m m R) (D : Matrix n n R) :
    NormedSpace.exp (t • fromBlocks A 0 0 D) =
      fromBlocks (NormedSpace.exp (t • A)) 0 0 (NormedSpace.exp (t • D)) := by
  rw [fromBlocks_smul, show t • (0 : Matrix m n R) = 0 by ext; exact smul_zero t,
    show t • (0 : Matrix n m R) = 0 by ext; exact smul_zero t, Matrix.exp_fromBlocks_diagonal]

section LinftyOp
open scoped Matrix.Norms.Operator

/-- `ℓ_∞` operator-norm perturbation bound for the matrix exponential over `[RCLike 𝕜]`. -/
theorem linfty_opNorm_exp_smul_add_sub_exp_smul_le {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] (t : ℝ) (A E : Matrix n n 𝕜) :
    ‖NormedSpace.exp (t • (A + E)) - NormedSpace.exp (t • A)‖ ≤
      |t| * Real.exp (|t| * (‖A‖ + ‖E‖)) * ‖E‖ :=
  NormedSpace.norm_exp_real_smul_add_sub_exp_real_smul_le t A E

end LinftyOp

section L2Op
open scoped Matrix.Norms.L2Operator
attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-- Euclidean `ℓ₂` operator-norm perturbation bound for the matrix exponential over `[RCLike 𝕜]`. -/
theorem l2_opNorm_exp_smul_add_sub_exp_smul_le {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] (t : ℝ) (A E : Matrix n n 𝕜) :
    ‖NormedSpace.exp (t • (A + E)) - NormedSpace.exp (t • A)‖ ≤
      |t| * Real.exp (|t| * (‖A‖ + ‖E‖)) * ‖E‖ :=
  NormedSpace.norm_exp_real_smul_add_sub_exp_real_smul_le t A E

end L2Op

section DetOneAddPerturbation

open scoped Matrix.Norms.Operator NNReal

/-- Hadamard-type Leibniz row-sum bound for `det (1 + B) - 1` over any normed commutative ring:
`‖(1 + B).det - 1‖ ≤ (∏ i, (1 + ∑ j, ‖B i j‖)) - 1`. -/
theorem norm_det_one_add_sub_one_le_prod {n R : Type*} [Fintype n] [DecidableEq n]
    [NormedCommRing R] (B : Matrix n n R) :
    ‖(1 + B).det - 1‖ ≤ (∏ i : n, (1 + ∑ j : n, ‖B i j‖)) - 1 := by
  classical
  have hdet : (1 + B).det =
      ∑ σ : Equiv.Perm n, ∑ S ∈ Finset.univ.powerset.filter (fun S : Finset n ↦ ∀ i ∈ S, σ i = i),
        Equiv.Perm.sign σ • ∏ i ∈ Sᶜ, B i (σ i) := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← Finset.smul_sum]
    have hsum : (∏ i : n, (1 + B).transpose (σ i) i) =
        ∑ S ∈ Finset.univ.powerset.filter (fun S : Finset n ↦ ∀ i ∈ S, σ i = i),
          ∏ i ∈ Sᶜ, B i (σ i) := by
      rw [Finset.prod_congr rfl fun i _ ↦ (by simp [Matrix.one_apply, eq_comm] :
        (1 + B).transpose (σ i) i = (if σ i = i then (1 : R) else 0) + B i (σ i)), Finset.prod_add,
        ← Finset.sum_subset (Finset.filter_subset (fun S : Finset n ↦ ∀ i ∈ S, σ i = i)
          Finset.univ.powerset) fun S _ hnot ↦ by
          rw [Finset.mem_filter] at hnot; push Not at hnot
          obtain ⟨i, hiS, hne⟩ := hnot (Finset.mem_powerset.mpr (Finset.subset_univ S))
          rw [Finset.prod_eq_zero hiS (ite_eq_right hne), zero_mul]]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [Finset.prod_eq_one fun i hi ↦ ite_eq_left ((Finset.mem_filter.mp hS).2 i hi),
        one_mul, Finset.compl_eq_univ_sdiff]
    rw [hsum]
  let P : (Σ _ : Equiv.Perm n, Finset n) → Prop := fun p ↦ ∀ i ∈ p.2, p.1 i = i
  let T : Finset (Σ _ : Equiv.Perm n, Finset n) :=
    Finset.univ.sigma fun σ : Equiv.Perm n ↦ Finset.univ.powerset.filter (fun S ↦ ∀ i ∈ S, σ i = i)
  have hmemT : ∀ p : Σ _ : Equiv.Perm n, Finset n, p ∈ T ↔ P p := fun p ↦ by simp [T, P]
  let p₀ : Σ _ : Equiv.Perm n, Finset n := ⟨1, Finset.univ⟩
  have hp₀ : p₀ ∈ T := (hmemT p₀).mpr fun _ _ ↦ rfl
  have hdet_sub : (1 + B).det - 1 =
      ∑ p ∈ T.erase p₀, Equiv.Perm.sign p.1 • ∏ i ∈ p.2ᶜ, B i (p.1 i) := by
    rw [hdet, ← Finset.sum_sigma (s := Finset.univ)
      (t := fun σ : Equiv.Perm n ↦ Finset.univ.powerset.filter (fun S ↦ ∀ i ∈ S, σ i = i))
      (f := fun p ↦ Equiv.Perm.sign p.1 • ∏ i ∈ p.2ᶜ, B i (p.1 i)),
      ← Finset.add_sum_erase _ _ hp₀]; simp [p₀]
  let emb : (Σ _ : Equiv.Perm n, Finset n) → (n → Option n) :=
    fun p i ↦ if i ∈ p.2 then none else some (p.1 i)
  have hemb_inj : Set.InjOn emb (T : Set (Σ _ : Equiv.Perm n, Finset n)) := by
    rintro ⟨σ₁, S₁⟩ h₁ ⟨σ₂, S₂⟩ h₂ heq
    have hS : S₁ = S₂ := by
      ext i; have hi := congr_fun heq i; dsimp [emb] at hi
      constructor <;> intro hiS <;> by_contra hnot <;> simp [hiS, hnot] at hi
    subst hS; congr 1; ext i; have hi := congr_fun heq i; dsimp [emb] at hi
    by_cases hiS : i ∈ S₁
    · rw [(hmemT _).mp h₁ i hiS, (hmemT _).mp h₂ i hiS]
    · simpa [hiS] using hi
  let g : n → Option n → ℝ := fun i o ↦ match o with | none => 1 | some j => ‖B i j‖
  let w : (n → Option n) → ℝ := fun f ↦ ∏ i : n, g i (f i)
  let f₀ : n → Option n := fun _ ↦ none
  have hemb_p₀ : emb p₀ = f₀ := by ext i; simp [emb, p₀, f₀]
  have hnorm_term : ∀ p ∈ T.erase p₀,
      ‖Equiv.Perm.sign p.1 • ∏ i ∈ p.2ᶜ, B i (p.1 i)‖ ≤ w (emb p) := fun p hp ↦ by
    have hsign : ‖Equiv.Perm.sign p.1 • ∏ i ∈ p.2ᶜ, B i (p.1 i)‖ = ‖∏ i ∈ p.2ᶜ, B i (p.1 i)‖ := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign p.1) with hs | hs <;> simp [hs]
    have hne : p.2ᶜ.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]; intro hemp; apply (Finset.mem_erase.mp hp).1
      have hpT : P p := (hmemT p).mp (Finset.erase_subset _ _ hp)
      rcases p with ⟨σ, S⟩; have huniv : S = Finset.univ := compl_eq_bot.mp hemp; subst huniv
      have hσ : σ = 1 := by ext i; exact hpT i (Finset.mem_univ i)
      subst hσ; rfl
    rw [hsign]; refine (Finset.norm_prod_le' p.2ᶜ hne _).trans_eq ?_
    dsimp [w, g, emb]; rw [← Finset.prod_compl_mul_prod p.2]
    have hright : (∏ i ∈ p.2, match (if i ∈ p.2 then none else some (p.1 i)) with
        | none => (1 : ℝ) | some j => ‖B i j‖) = 1 := Finset.prod_eq_one fun i hi ↦ by simp [hi]
    have hleft : (∏ i ∈ p.2ᶜ, match (if i ∈ p.2 then none else some (p.1 i)) with
        | none => (1 : ℝ) | some j => ‖B i j‖) = ∏ i ∈ p.2ᶜ, ‖B i (p.1 i)‖ :=
      Finset.prod_congr rfl fun i hi ↦ by rw [Finset.mem_compl] at hi; simp [hi]
    rw [hright, hleft, mul_one]
  calc ‖(1 + B).det - 1‖
      ≤ ∑ p ∈ T.erase p₀, ‖Equiv.Perm.sign p.1 • ∏ i ∈ p.2ᶜ, B i (p.1 i)‖ := by
        rw [hdet_sub]; exact norm_sum_le _ _
    _ ≤ ∑ p ∈ T.erase p₀, w (emb p) := Finset.sum_le_sum hnorm_term
    _ = ∑ f ∈ (T.erase p₀).image emb, w f := by
        rw [Finset.sum_image (hemb_inj.mono (Finset.coe_subset.mpr (Finset.erase_subset _ _)))]
    _ ≤ ∑ f ∈ Finset.univ.erase f₀, w f := Finset.sum_le_sum_of_subset_of_nonneg
        (fun f hf ↦ by
          rw [Finset.mem_image] at hf; obtain ⟨p, hp, rfl⟩ := hf
          exact Finset.mem_erase.mpr ⟨fun hEq ↦ (Finset.mem_erase.mp hp).1
            (hemb_inj (Finset.erase_subset _ _ hp) hp₀ (hEq.trans hemb_p₀.symm)),
            Finset.mem_univ _⟩)
        fun f _ _ ↦ Finset.prod_nonneg fun i _ ↦ by cases f i <;> simp [g, norm_nonneg]
    _ = (∑ f : n → Option n, w f) - w f₀ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ f₀)]; ring
    _ = (∏ i : n, (1 + ∑ j : n, ‖B i j‖)) - 1 := by
        dsimp [w]; rw [← Fintype.prod_sum g]; congr 1
        · exact Finset.prod_congr rfl fun i _ ↦ by simp [g, Fintype.sum_option]
        · simp [g, f₀]

/-- `ℓ_∞` operator-norm determinant perturbation bound over any normed commutative ring:
`‖(1 + B).det - 1‖ ≤ (1 + ‖B‖) ^ Fintype.card n - 1`. -/
theorem norm_det_one_add_sub_one_le {n R : Type*} [Fintype n] [DecidableEq n]
    [NormedCommRing R] (B : Matrix n n R) :
    ‖(1 + B).det - 1‖ ≤ (1 + ‖B‖) ^ Fintype.card n - 1 := by
  refine (norm_det_one_add_sub_one_le_prod B).trans (sub_le_sub_right ?_ 1)
  rw [show (1 + ‖B‖) ^ Fintype.card n = ∏ _ : n, (1 + ‖B‖) by simp]
  gcongr with i; rw [Matrix.linfty_opNorm_def]
  simpa only [NNReal.coe_sum, coe_nnNorm] using NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun r : n ↦ ∑ j : n, ‖B r j‖₊) (Finset.mem_univ i))

end DetOneAddPerturbation

section RoucheSimpleEigenvalue

open Polynomial Metric

private lemma charpoly_conj_add {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {V A E : Matrix n n R} {d : n → R} (hV : IsUnit V) (hA : A = V * diagonal d * V⁻¹) :
    (A + E).charpoly = (diagonal d + V⁻¹ * E * V).charpoly := by
  have hsim : V⁻¹ * (A + E) * V = diagonal d + V⁻¹ * E * V := by
    have hVV : V⁻¹ * V = 1 := nonsing_inv_mul V (V.isUnit_iff_isUnit_det.mp hV)
    rw [hA, mul_add, add_mul]; congr 1
    calc V⁻¹ * (V * diagonal d * V⁻¹) * V
        = (V⁻¹ * V) * diagonal d * (V⁻¹ * V) := by simp only [Matrix.mul_assoc]
      _ = diagonal d := by rw [hVV, Matrix.one_mul, Matrix.mul_one]
  obtain ⟨u, rfl⟩ := hV; rw [← Matrix.charpoly_units_conj' u (A + E), hsim]

private lemma analyticOrderNatAt_eval_eq_rootMultiplicity {p : ℂ[X]} (hp : p ≠ 0) (z : ℂ) :
    analyticOrderNatAt (fun w : ℂ ↦ p.eval w) z = p.rootMultiplicity z := by
  rw [analyticOrderNatAt, Polynomial.analyticOrderAt_eval hp z, ENat.toNat_natCast]

private lemma finsum_analyticOrderNatAt_charpoly_diagonal_eq_one {n : Type*} [Fintype n]
    [DecidableEq n] {d : n → ℂ} {i₀ : n} {r : ℝ} (hr : 0 < r)
    (hsep : ∀ j : n, j ≠ i₀ → r ≤ ‖d i₀ - d j‖) :
    (∑ᶠ z ∈ ball (d i₀) r, analyticOrderNatAt (fun w : ℂ ↦ (diagonal d).charpoly.eval w) z) =
      1 := by
  have hchar : (diagonal d).charpoly = ∏ j : n, (X - C (d j)) := Matrix.charpoly_diagonal d
  have hp_ne : (diagonal d).charpoly ≠ 0 := (Matrix.charpoly_monic (diagonal d)).ne_zero
  have hroot_iff : ∀ z ∈ ball (d i₀) r, (diagonal d).charpoly.eval z = 0 ↔ z = d i₀ := fun z hz ↦ by
    rw [hchar, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨j, -, hj⟩
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj
      subst hj; by_contra hji
      have hlt : ‖d j - d i₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hz
      rw [norm_sub_rev] at hlt; exact (hsep j fun h ↦ hji (congrArg d h)).not_gt hlt
    · rintro rfl; exact ⟨i₀, Finset.mem_univ i₀, by simp⟩
  have hmult_i₀ : (diagonal d).charpoly.rootMultiplicity (d i₀) = 1 := by
    rw [hchar, ← Finset.mul_prod_erase Finset.univ (fun j ↦ X - C (d j)) (Finset.mem_univ i₀)]
    have hnot_root : ¬ (∏ j ∈ Finset.univ.erase i₀, (X - C (d j))).IsRoot (d i₀) := by
      rw [Polynomial.IsRoot.def, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
      rintro ⟨j, hj, hj0⟩
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj0
      have hr_le := hsep j (Finset.mem_erase.mp hj).1; rw [hj0, sub_self, norm_zero] at hr_le
      linarith
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero (d i₀))
        fun h0 ↦ hnot_root (by simp [h0])),
      Polynomial.rootMultiplicity_X_sub_C, Polynomial.rootMultiplicity_eq_zero hnot_root]; simp
  rw [finsum_mem_eq_sum_of_subset _ (t := ({d i₀} : Finset ℂ))
    (fun z ⟨hzb, hzs⟩ ↦ by
      rw [Function.mem_support, analyticOrderNatAt_eval_eq_rootMultiplicity hp_ne z] at hzs
      simpa using (hroot_iff z hzb).mp (by
        by_contra hne0; exact hzs (rootMultiplicity_eq_zero hne0)))
    (fun z hz ↦ by simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hz; subst hz
                   exact mem_ball_self hr),
    Finset.sum_singleton, analyticOrderNatAt_eval_eq_rootMultiplicity hp_ne (d i₀), hmult_i₀]

private lemma existsUnique_ball_isRoot_of_finsum_eq_one {p : ℂ[X]} (hp : p ≠ 0) {c : ℂ} {r : ℝ}
    (hcount : (∑ᶠ z ∈ ball c r, analyticOrderNatAt (fun w : ℂ ↦ p.eval w) z) = 1) :
    (∃! ν : ℂ, ν ∈ ball c r ∧ p.IsRoot ν) ∧
      ∀ ν ∈ ball c r, p.IsRoot ν → p.rootMultiplicity ν = 1 := by
  classical
  have hfin : ({z : ℂ | z ∈ ball c r ∧
      analyticOrderNatAt (fun w : ℂ ↦ p.eval w) z ≠ 0}).Finite :=
    p.roots.toFinset.finite_toSet.subset fun z hz ↦ by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp]; by_contra hnot
      exact hz.2 ((analyticOrderNatAt_eval_eq_rootMultiplicity hp z).trans
        (Polynomial.rootMultiplicity_eq_zero hnot))
  let S : Finset ℂ := hfin.toFinset
  have hmemS : ∀ z : ℂ, z ∈ S ↔ z ∈ ball c r ∧ p.IsRoot z := fun z ↦ by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      analyticOrderNatAt_eval_eq_rootMultiplicity hp z, ne_eq, rootMultiplicity_eq_zero_iff]
    exact ⟨fun ⟨hb, hnot⟩ ↦ ⟨hb, by by_contra hr; exact hnot fun h ↦ (hr h).elim⟩,
      fun ⟨hb, hr⟩ ↦ ⟨hb, fun h ↦ hp (h hr)⟩⟩
  have hsum : (∑ z ∈ S, p.rootMultiplicity z) = 1 := by
    have hf := finsum_mem_eq_sum_of_subset
      (fun w : ℂ ↦ analyticOrderNatAt (fun u : ℂ ↦ p.eval u) w) (s := ball c r) (t := S)
      (fun z hz ↦ hfin.mem_toFinset.mpr ⟨hz.1, Function.mem_support.mp hz.2⟩)
      fun z hz ↦ ((hmemS z).mp hz).1
    rw [hcount] at hf
    exact (Finset.sum_congr rfl fun z _ ↦
      (analyticOrderNatAt_eval_eq_rootMultiplicity hp z).symm).trans hf.symm
  have hcard_le : S.card ≤ 1 := by
    calc S.card = ∑ _ ∈ S, 1 := by simp
      _ ≤ ∑ z ∈ S, p.rootMultiplicity z := Finset.sum_le_sum fun z hz ↦
          Polynomial.rootMultiplicity_pos hp |>.mpr ((hmemS z).mp hz).2
      _ = 1 := hsum
  have hne : S.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hsum; exact zero_ne_one hsum
  obtain ⟨ν₀, hS_eq⟩ := Finset.card_eq_one.mp (le_antisymm hcard_le hne.card_pos)
  have hall : ∀ ν ∈ ball c r, p.IsRoot ν → ν = ν₀ := fun ν hb hr ↦ by
    simpa [hS_eq] using (hmemS ν).mpr ⟨hb, hr⟩
  exact ⟨⟨ν₀, (hmemS ν₀).mp (hS_eq ▸ Finset.mem_singleton_self ν₀), fun ν hν ↦ hall ν hν.1 hν.2⟩,
    fun ν hb hr ↦ hall ν hb hr ▸ (by simpa [hS_eq] using hsum)⟩

private lemma norm_sub_le_of_exists_ball_isRoot {p : ℂ[X]} {c ν : ℂ} {C R : ℝ}
    (hC : 0 ≤ C) (huniq : ∃! w : ℂ, w ∈ ball c R ∧ p.IsRoot w)
    (hexists : ∀ r₀ : ℝ, 0 < r₀ → C ≤ r₀ → r₀ ≤ R → ∃ w ∈ ball c r₀, p.IsRoot w)
    (hν_ball : ν ∈ ball c R) (hν_root : p.IsRoot ν) : ‖ν - c‖ ≤ C := by
  by_contra hgt; push Not at hgt
  have hν_lt : ‖ν - c‖ < R := by simpa [mem_ball, dist_eq_norm] using hν_ball
  set r₀ : ℝ := (C + ‖ν - c‖) / 2
  obtain ⟨ν', hν'_ball, hν'_root⟩ := hexists r₀ (by dsimp [r₀]; linarith)
    (by dsimp [r₀]; linarith) (by dsimp [r₀]; linarith)
  have heq := huniq.unique ⟨ball_subset_ball (by dsimp [r₀]; linarith) hν'_ball, hν'_root⟩
    ⟨hν_ball, hν_root⟩
  rw [heq, mem_ball, dist_eq_norm] at hν'_ball; linarith [show r₀ < ‖ν - c‖ by dsimp [r₀]; linarith]

section LinftySimpleEig
open scoped Matrix.Norms.Operator

/-- Core Rouché zero-count preservation for `diagonal d + F` around an isolated simple diagonal
entry `d i₀` in `Matrix.Norms.Operator`. -/
theorem finsum_analyticOrderNatAt_charpoly_diagonal_add_eq_one {n : Type*} [Fintype n]
    [DecidableEq n] {d : n → ℂ} {i₀ : n} {F : Matrix n n ℂ} {δ r : ℝ}
    (hr : 0 < r) (hsep : ∀ j : n, j ≠ i₀ → δ ≤ ‖d i₀ - d j‖) (hrδ : r ≤ δ / 2)
    (hF : (1 + ‖F‖ / r) ^ Fintype.card n < 2) :
    (∑ᶠ z ∈ ball (d i₀) r, analyticOrderNatAt (fun w : ℂ ↦ (diagonal d + F).charpoly.eval w) z) =
      1 := by
  have hr_lt_δ : r < δ := by linarith
  have hsphere : ∀ z ∈ sphere (d i₀) r,
      ‖(diagonal d).charpoly.eval z - (diagonal d + F).charpoly.eval z‖ <
        ‖(diagonal d).charpoly.eval z‖ := fun z hz ↦ by
    have hz_norm : ‖z - d i₀‖ = r := by simpa [mem_sphere_iff_norm] using hz
    have hzj_ge : ∀ j : n, r ≤ ‖z - d j‖ := fun j ↦ by
      by_cases hji : j = i₀
      · subst hji; exact hz_norm.ge
      · have htri := norm_sub_le_norm_sub_add_norm_sub (d i₀) z (d j)
        rw [norm_sub_rev (d i₀) z, hz_norm] at htri; linarith [hsep j hji]
    have hzj_ne : ∀ j : n, z - d j ≠ 0 := fun j h0 ↦ by
      have h := hzj_ge j; rw [h0, norm_zero] at h; linarith
    let invDiag : Matrix n n ℂ := diagonal fun j ↦ (z - d j)⁻¹
    have hinv_norm : ‖invDiag‖ ≤ r⁻¹ := by
      rw [Matrix.linfty_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hr.le)).mpr fun j ↦
        (norm_inv _).trans_le (inv_anti₀ hr (hzj_ge j))
    let B : Matrix n n ℂ := -(invDiag * F)
    have hB_norm : ‖B‖ ≤ ‖F‖ / r := by
      dsimp [B]; rw [norm_neg, div_eq_inv_mul]
      exact (norm_mul_le invDiag F).trans (mul_le_mul_of_nonneg_right hinv_norm (norm_nonneg F))
    have hB_det : ‖(1 + B).det - 1‖ < 1 := by
      have h2 : (1 + ‖B‖) ^ Fintype.card n ≤ (1 + ‖F‖ / r) ^ Fintype.card n :=
        pow_le_pow_left₀ (add_nonneg zero_le_one (norm_nonneg B)) (by linarith) _
      linarith [norm_det_one_add_sub_one_le B]
    have hdet_D : (diagonal d).charpoly.eval z = (diagonal fun j ↦ z - d j).det := by
      rw [Matrix.eval_charpoly]; congr 1; ext a b; by_cases hab : a = b <;> simp [hab]
    have hdet_DF : (diagonal d + F).charpoly.eval z =
        (diagonal fun j ↦ z - d j).det * (1 + B).det := by
      rw [Matrix.eval_charpoly]
      have hmat : Matrix.scalar n z - (diagonal d + F) = (diagonal fun j ↦ z - d j) * (1 + B) := by
        dsimp [B, invDiag]
        rw [mul_add, mul_one, mul_neg, ← mul_assoc, Matrix.diagonal_mul_diagonal,
          show (diagonal fun j ↦ (z - d j) * (z - d j)⁻¹) = 1 by
            rw [← Matrix.diagonal_one]
            exact congrArg diagonal (funext fun j ↦ mul_inv_cancel₀ (hzj_ne j)),
          one_mul, ← Matrix.diagonal_sub, sub_add_eq_sub_sub, sub_eq_add_neg]
      rw [hmat, Matrix.det_mul]
    have hdet_D_pos : 0 < ‖(diagonal d).charpoly.eval z‖ := by
      rw [hdet_D, Matrix.det_diagonal, norm_pos_iff]
      exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hzj_ne j
    rw [hdet_DF, norm_sub_rev,
      show (diagonal fun j ↦ z - d j).det * (1 + B).det - (diagonal d).charpoly.eval z =
        (diagonal d).charpoly.eval z * ((1 + B).det - 1) by rw [hdet_D]; ring, norm_mul]
    exact mul_lt_of_lt_one_right hdet_D_pos hB_det
  exact (TauCeti.rouche
    ((AnalyticOnNhd.eval_polynomial (diagonal d).charpoly).mono (Set.subset_univ _))
    ((AnalyticOnNhd.eval_polynomial (diagonal d + F).charpoly).mono (Set.subset_univ _))
    hsphere).symm.trans
    (finsum_analyticOrderNatAt_charpoly_diagonal_eq_one hr fun j hj ↦ hr_lt_δ.le.trans (hsep j hj))

/-- **Rouché isolated simple eigenvalue perturbation theorem (`ℓ_∞` operator norm)**. -/
theorem existsUnique_ball_isRoot_charpoly_add_of_linftyCondNumber {n : Type*} [Fintype n]
    [DecidableEq n] {A V E : Matrix n n ℂ} {d : n → ℂ} {i₀ : n} {δ r : ℝ}
    (hV : IsUnit V) (hA : A = V * diagonal d * V⁻¹) (hr : 0 < r)
    (hsep : ∀ j : n, j ≠ i₀ → δ ≤ ‖d i₀ - d j‖) (hrδ : r ≤ δ / 2)
    (hE : (1 + TauCeti.conditionNumber V * ‖E‖ / r) ^ Fintype.card n < 2) :
    (∃! ν : ℂ, ν ∈ ball (d i₀) r ∧ (A + E).charpoly.IsRoot ν) ∧
      ∀ ν ∈ ball (d i₀) r, (A + E).charpoly.IsRoot ν →
        (A + E).charpoly.rootMultiplicity ν = 1 := by
  let F : Matrix n n ℂ := V⁻¹ * E * V
  have hF_norm : ‖F‖ ≤ TauCeti.conditionNumber V * ‖E‖ := by
    calc ‖V⁻¹ * E * V‖ ≤ ‖V⁻¹ * E‖ * ‖V‖ := norm_mul_le _ _
      _ ≤ ‖V⁻¹‖ * ‖E‖ * ‖V‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ = TauCeti.conditionNumber V * ‖E‖ := by
        rw [TauCeti.conditionNumber_def, ← Matrix.nonsing_inv_eq_ringInverse]; ring
  have hF_cond : (1 + ‖F‖ / r) ^ Fintype.card n < 2 :=
    (pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg (norm_nonneg F) hr.le))
      (add_le_add_right (div_le_div_of_nonneg_right hF_norm hr.le) 1) _).trans_lt hE
  refine existsUnique_ball_isRoot_of_finsum_eq_one (Matrix.charpoly_monic (A + E)).ne_zero ?_
  rw [charpoly_conj_add hV hA]
  exact finsum_analyticOrderNatAt_charpoly_diagonal_add_eq_one hr hsep hrδ hF_cond

end LinftySimpleEig

section L2SimpleEig
open scoped Matrix.Norms.L2Operator

private lemma linfty_le_card_mul_l2_opNorm {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (M : Matrix n n 𝕜) :
    (open scoped Matrix.Norms.Operator in ‖M‖) ≤ (Fintype.card n : ℝ) * ‖M‖ := by
  let b : ℝ := ‖M‖
  have hnn : 0 ≤ (Fintype.card n : ℝ) * b := mul_nonneg (Nat.cast_nonneg _) (norm_nonneg M)
  rw [show (open scoped Matrix.Norms.Operator in ‖M‖) =
      ((Finset.univ.sup fun i : n ↦ ∑ j : n, ‖M i j‖₊ : NNReal) : ℝ) from
    open scoped Matrix.Norms.Operator in Matrix.linfty_opNorm_def M]
  refine (NNReal.coe_le_coe.mpr <| Finset.sup_le fun i _ ↦
    (Real.le_toNNReal_iff_coe_le hnn).mpr ?_).trans_eq (Real.coe_toNNReal _ hnn)
  rw [NNReal.coe_sum]
  calc ∑ j : n, (‖M i j‖₊ : ℝ) = ∑ j : n, ‖M i j‖ := by simp
    _ ≤ ∑ _ : n, b := Finset.sum_le_sum fun j _ ↦ Matrix.norm_apply_le_l2_opNorm M i j
    _ = (Fintype.card n : ℝ) * b := by simp

/-- **Rouché isolated simple eigenvalue perturbation theorem (Euclidean `ℓ₂` operator norm)**. -/
theorem existsUnique_ball_isRoot_charpoly_add_of_l2CondNumber {n : Type*} [Fintype n]
    [DecidableEq n] {A V E : Matrix n n ℂ} {d : n → ℂ} {i₀ : n} {δ r : ℝ}
    (hV : IsUnit V) (hA : A = V * diagonal d * V⁻¹) (hr : 0 < r)
    (hsep : ∀ j : n, j ≠ i₀ → δ ≤ ‖d i₀ - d j‖) (hrδ : r ≤ δ / 2)
    (hE : 2 * (Fintype.card n : ℝ) ^ 2 * TauCeti.conditionNumber V * ‖E‖ ≤ r) :
    (∃! ν : ℂ, ν ∈ ball (d i₀) r ∧ (A + E).charpoly.IsRoot ν) ∧
      ∀ ν ∈ ball (d i₀) r, (A + E).charpoly.IsRoot ν →
        (A + E).charpoly.rootMultiplicity ν = 1 := by
  let F : Matrix n n ℂ := V⁻¹ * E * V
  have hF_l2 : ‖F‖ ≤ TauCeti.conditionNumber V * ‖E‖ := by
    calc ‖V⁻¹ * E * V‖ ≤ ‖V⁻¹ * E‖ * ‖V‖ := norm_mul_le _ _
      _ ≤ ‖V⁻¹‖ * ‖E‖ * ‖V‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ = TauCeti.conditionNumber V * ‖E‖ := by
        rw [TauCeti.conditionNumber_def, ← Matrix.nonsing_inv_eq_ringInverse]; ring
  have hF_linf : (open scoped Matrix.Norms.Operator in ‖F‖) ≤
      (Fintype.card n : ℝ) * TauCeti.conditionNumber V * ‖E‖ :=
    (linfty_le_card_mul_l2_opNorm F).trans
      ((mul_le_mul_of_nonneg_left hF_l2 (Nat.cast_nonneg _)).trans_eq (by ring))
  have hpow_lt : (1 + (open scoped Matrix.Norms.Operator in ‖F‖) / r) ^ Fintype.card n < 2 := by
    by_cases hcard0 : Fintype.card n = 0
    · rw [hcard0]; norm_num
    · set s : ℝ := (open scoped Matrix.Norms.Operator in ‖F‖) / r
      have hs_nn : 0 ≤ s := div_nonneg (open scoped Matrix.Norms.Operator in norm_nonneg F) hr.le
      have hprod_le : (Fintype.card n : ℝ) * s ≤ 1 / 2 := by
        rw [show s = (open scoped Matrix.Norms.Operator in ‖F‖) / r from rfl,
          ← mul_div_assoc, div_le_iff₀ hr]; nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card n)]
      have h2 : (1 + s) ^ Fintype.card n ≤ Real.exp (1 / 2) :=
        (pow_le_pow_left₀ (by linarith) (add_comm 1 s ▸ Real.add_one_le_exp s) _).trans
          (by rw [← Real.exp_natCast_mul]; exact Real.exp_le_exp.mpr hprod_le)
      have hneg : (1 / 2 : ℝ) < Real.exp (-1 / 2 : ℝ) := by
        linarith [Real.add_one_lt_exp (show (-1 / 2 : ℝ) ≠ 0 by norm_num)]
      have hmul : Real.exp (1 / 2 : ℝ) * Real.exp (-1 / 2 : ℝ) = 1 := by
        rw [← Real.exp_add]; norm_num
      exact h2.trans_lt (by nlinarith [Real.exp_pos (1 / 2 : ℝ)])
  refine existsUnique_ball_isRoot_of_finsum_eq_one (Matrix.charpoly_monic (A + E)).ne_zero ?_
  rw [charpoly_conj_add hV hA]
  exact open scoped Matrix.Norms.Operator in
    finsum_analyticOrderNatAt_charpoly_diagonal_add_eq_one hr hsep hrδ hpow_lt

/-- **Quantitative linear eigenvalue shift with local isolation**:
if `A = V * diagonal d * V⁻¹` (`IsUnit V`), `0 < δ`, `∀ j ≠ i₀, δ ≤ ‖d i₀ - d j‖`, and
`4 * (Fintype.card n : ℝ) ^ 2 * TauCeti.conditionNumber V * ‖E‖ < δ`, then `(A + E).charpoly` has a
unique root `ν` in `Metric.ball (d i₀) (δ / 2)`, `ν` is simple, and
`‖ν - d i₀‖ ≤ 2 * (Fintype.card n : ℝ) ^ 2 * TauCeti.conditionNumber V * ‖E‖`. -/
theorem existsUnique_ball_half_sep_isRoot_and_norm_sub_le {n : Type*} [Fintype n]
    [DecidableEq n] {A V E : Matrix n n ℂ} {d : n → ℂ} {i₀ : n} {δ : ℝ}
    (hV : IsUnit V) (hA : A = V * diagonal d * V⁻¹) (hδ : 0 < δ)
    (hsep : ∀ j : n, j ≠ i₀ → δ ≤ ‖d i₀ - d j‖)
    (hE : 4 * (Fintype.card n : ℝ) ^ 2 * TauCeti.conditionNumber V * ‖E‖ < δ) :
    (∃! ν : ℂ, ν ∈ ball (d i₀) (δ / 2) ∧ (A + E).charpoly.IsRoot ν) ∧
      ∀ ν ∈ ball (d i₀) (δ / 2), (A + E).charpoly.IsRoot ν →
        (A + E).charpoly.rootMultiplicity ν = 1 ∧
          ‖ν - d i₀‖ ≤ 2 * (Fintype.card n : ℝ) ^ 2 * TauCeti.conditionNumber V * ‖E‖ := by
  set C_E : ℝ := 2 * (Fintype.card n : ℝ) ^ 2 * TauCeti.conditionNumber V * ‖E‖
  have hCE_nn : 0 ≤ C_E := mul_nonneg
    (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (TauCeti.conditionNumber_nonneg V))
    (norm_nonneg E)
  have hbig := existsUnique_ball_isRoot_charpoly_add_of_l2CondNumber (E := E) hV hA
    (half_pos hδ) hsep le_rfl (by dsimp [C_E] at *; linarith)
  refine ⟨hbig.1, fun ν hν_ball hν_root ↦ ⟨hbig.2 ν hν_ball hν_root,
    norm_sub_le_of_exists_ball_isRoot hCE_nn hbig.1 (fun r₀ hr₀ hCr₀ hr₀δ ↦ ?_) hν_ball hν_root⟩⟩
  obtain ⟨⟨w, ⟨hw_ball, hw_root⟩, -⟩, -⟩ :=
    existsUnique_ball_isRoot_charpoly_add_of_l2CondNumber (E := E) hV hA hr₀ hsep hr₀δ hCr₀
  exact ⟨w, hw_ball, hw_root⟩

end L2SimpleEig

end RoucheSimpleEigenvalue

section SymplecticUnitCircle

open Polynomial Metric

/-- **Abstract Krein unit-circle locking under reciprocal-conjugate symmetry**. -/
theorem norm_eq_one_of_existsUnique_ball_of_isRoot_inv_star {p : ℂ[X]} {μ ν : ℂ} {r : ℝ}
    (hμ : ‖μ‖ = 1) (hr1 : r ≤ 1)
    (huniq : ∃! w : ℂ, w ∈ ball μ r ∧ p.IsRoot w)
    (hsym : ∀ w : ℂ, p.IsRoot w → w ≠ 0 ∧ p.IsRoot (star w)⁻¹)
    (hν_half : ν ∈ ball μ (r / 2)) (hν_root : p.IsRoot ν) :
    ‖ν‖ = 1 := by
  have hν_dist : ‖ν - μ‖ < r / 2 := by simpa [mem_ball, dist_eq_norm] using hν_half
  have hr_pos : 0 < r := by linarith [norm_nonneg (ν - μ)]
  have hν_norm_gt : 1 / 2 < ‖ν‖ := by
    have htri : ‖μ‖ ≤ ‖μ - ν‖ + ‖ν‖ := norm_le_norm_sub_add μ ν
    rw [hμ, norm_sub_rev] at htri; linarith
  obtain ⟨hν_ne, hinv_root⟩ := hsym ν hν_root
  have hinv_ball : (star ν)⁻¹ ∈ ball μ r := by
    rw [mem_ball, dist_eq_norm, Complex.norm_inv_star_sub_of_norm_eq_one hμ hν_ne,
      div_lt_iff₀ (by linarith)]
    nlinarith
  have hfix : ν = (star ν)⁻¹ :=
    huniq.unique ⟨ball_subset_ball (by linarith) hν_half, hν_root⟩ ⟨hinv_ball, hinv_root⟩
  have hnorm_eq : ‖ν‖ = ‖ν‖⁻¹ := by have h := congrArg norm hfix; rwa [norm_inv, norm_star] at h
  have hsq : ‖ν‖ * ‖ν‖ = 1 := by
    calc ‖ν‖ * ‖ν‖ = ‖ν‖⁻¹ * ‖ν‖ := by nth_rw 1 [hnorm_eq]
      _ = 1 := inv_mul_cancel₀ (by linarith)
  nlinarith [norm_nonneg ν]

/-- **Complex reciprocal-conjugate spectral symmetry of real symplectic matrices**. -/
theorem ne_zero_and_isRoot_inv_star_of_mem_symplecticGroup_real {l : Type*} [Fintype l]
    [DecidableEq l] {M : Matrix (l ⊕ l) (l ⊕ l) ℝ} (hM : M ∈ Matrix.symplecticGroup l ℝ)
    {ν : ℂ} (hν : (M.map (algebraMap ℝ ℂ)).charpoly.IsRoot ν) :
    ν ≠ 0 ∧ (M.map (algebraMap ℝ ℂ)).charpoly.IsRoot (star ν)⁻¹ := by
  let MC : Matrix (l ⊕ l) (l ⊕ l) ℂ := M.map (algebraMap ℝ ℂ)
  have hMC_symp : MC ∈ Matrix.symplecticGroup l ℂ := SymplecticGroup.map_mem hM (algebraMap ℝ ℂ)
  have hMC_det : MC.det = 1 := SymplecticGroup.det_eq_one hMC_symp
  have hν_ne : ν ≠ 0 := by
    rintro rfl
    have hdet0 : (-MC).det = 0 := by
      have heval : MC.charpoly.eval 0 = (-MC).det := by
        rw [Matrix.eval_charpoly, map_zero, zero_sub]
      exact heval ▸ hν
    rw [Matrix.det_neg, Fintype.card_sum, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul,
      hMC_det] at hdet0
    exact one_ne_zero hdet0
  refine ⟨hν_ne, ?_⟩
  have hconj_root : MC.charpoly.IsRoot (star ν) := by
    change MC.charpoly.eval (star ν) = 0; have hν0 : MC.charpoly.eval ν = 0 := hν
    rw [Matrix.charpoly_map M (algebraMap ℝ ℂ), Polynomial.eval_map_algebraMap] at hν0 ⊢
    have hstar : star (Polynomial.aeval ν M.charpoly) = 0 := by rw [hν0, star_zero]
    have haeval : Polynomial.aeval (Complex.conjAe ν) M.charpoly =
        Complex.conjAe (Polynomial.aeval ν M.charpoly) :=
      Polynomial.aeval_algHom_apply Complex.conjAe.toAlgHom ν M.charpoly
    change Polynomial.aeval (star ν) M.charpoly = star (Polynomial.aeval ν M.charpoly) at haeval
    exact haeval.trans hstar
  set w : ℂ := star ν; have hw_ne : w ≠ 0 := star_ne_zero.mpr hν_ne
  have hMM : MC * MC⁻¹ = 1 := mul_nonsing_inv MC (by simp [hMC_det])
  have hw_det : (Matrix.scalar (l ⊕ l) w - MC⁻¹).det = 0 := by
    rw [← Matrix.eval_charpoly, SymplecticGroup.charpoly_inv hMC_symp]; exact hconj_root
  change MC.charpoly.eval w⁻¹ = 0; rw [Matrix.eval_charpoly]
  have hfac : Matrix.scalar (l ⊕ l) w⁻¹ - MC =
      -(Matrix.scalar (l ⊕ l) w⁻¹ * MC * (Matrix.scalar (l ⊕ l) w - MC⁻¹)) := by
    have hww : Matrix.scalar (l ⊕ l) w⁻¹ * Matrix.scalar (l ⊕ l) w = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hw_ne, map_one]
    have h1 : Matrix.scalar (l ⊕ l) w⁻¹ * MC * Matrix.scalar (l ⊕ l) w = MC := by
      rw [Matrix.mul_assoc, ← Matrix.scalar_commute w (Commute.all w) MC, ← Matrix.mul_assoc,
        hww, Matrix.one_mul]
    rw [mul_sub, h1, Matrix.mul_assoc, hMM, Matrix.mul_one, neg_sub]
  rw [hfac, Matrix.det_neg, Matrix.det_mul, hw_det, mul_zero, mul_zero]

section SymplecticUnitCircleL2
open scoped Matrix.Norms.L2Operator

/-- **End-to-end symplectic unit-circle persistence for isolated simple Floquet multipliers**. -/
theorem existsUnique_unit_circle_isRoot_of_mem_symplecticGroup_real {l : Type*} [Fintype l]
    [DecidableEq l] {M M' : Matrix (l ⊕ l) (l ⊕ l) ℝ} {V : Matrix (l ⊕ l) (l ⊕ l) ℂ}
    {d : l ⊕ l → ℂ} {i₀ : l ⊕ l} {δ : ℝ}
    (hM' : M' ∈ Matrix.symplecticGroup l ℝ) (hV : IsUnit V)
    (hM_diag : M.map (algebraMap ℝ ℂ) = V * diagonal d * V⁻¹)
    (hunit : ‖d i₀‖ = 1) (hδ : 0 < δ) (hsep : ∀ j : l ⊕ l, j ≠ i₀ → δ ≤ ‖d i₀ - d j‖)
    (hpert : 4 * (Fintype.card (l ⊕ l) : ℝ) ^ 2 * TauCeti.conditionNumber V *
        ‖M'.map (algebraMap ℝ ℂ) - M.map (algebraMap ℝ ℂ)‖ ≤ min (δ / 2) 1) :
    let r : ℝ := min (δ / 2) 1
    let MC' : Matrix (l ⊕ l) (l ⊕ l) ℂ := M'.map (algebraMap ℝ ℂ)
    let E : Matrix (l ⊕ l) (l ⊕ l) ℂ := MC' - M.map (algebraMap ℝ ℂ)
    (∃! ν : ℂ, ν ∈ ball (d i₀) r ∧ MC'.charpoly.IsRoot ν) ∧
      ∀ ν ∈ ball (d i₀) r, MC'.charpoly.IsRoot ν →
        MC'.charpoly.rootMultiplicity ν = 1 ∧ ‖ν‖ = 1 ∧
          ‖ν - d i₀‖ ≤ 2 * (Fintype.card (l ⊕ l) : ℝ) ^ 2 * TauCeti.conditionNumber V * ‖E‖ := by
  dsimp only
  set r : ℝ := min (δ / 2) 1; set MC : Matrix (l ⊕ l) (l ⊕ l) ℂ := M.map (algebraMap ℝ ℂ)
  set MC' : Matrix (l ⊕ l) (l ⊕ l) ℂ := M'.map (algebraMap ℝ ℂ); set E := MC' - MC
  set C_E : ℝ := 2 * (Fintype.card (l ⊕ l) : ℝ) ^ 2 * TauCeti.conditionNumber V * ‖E‖
  have hCE_nn : 0 ≤ C_E := mul_nonneg
    (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (TauCeti.conditionNumber_nonneg V))
    (norm_nonneg E)
  have hadd : MC + E = MC' := add_sub_cancel MC MC'
  have hr_pos : 0 < r := lt_min (half_pos hδ) zero_lt_one
  have hr_le_δ : r ≤ δ / 2 := min_le_left _ _; have hr_le_one : r ≤ 1 := min_le_right _ _
  have h2CE : 2 * C_E ≤ r := by dsimp [C_E]; linarith
  have hbig := existsUnique_ball_isRoot_charpoly_add_of_l2CondNumber (E := E) hV hM_diag hr_pos
    hsep hr_le_δ (by linarith)
  have hhalf := existsUnique_ball_isRoot_charpoly_add_of_l2CondNumber (E := E) hV hM_diag
    (half_pos hr_pos) hsep (by linarith) (by linarith)
  rw [hadd] at hbig hhalf; obtain ⟨⟨ν₀, ⟨hν₀_half, hν₀_root⟩, -⟩, -⟩ := hhalf
  have hν₀_unit : ‖ν₀‖ = 1 := norm_eq_one_of_existsUnique_ball_of_isRoot_inv_star hunit hr_le_one
    hbig.1 (fun w hw ↦ ne_zero_and_isRoot_inv_star_of_mem_symplecticGroup_real hM' hw)
    hν₀_half hν₀_root
  refine ⟨hbig.1, fun ν hν_ball hν_root ↦ ⟨hbig.2 ν hν_ball hν_root,
    (hbig.1.unique ⟨hν_ball, hν_root⟩ ⟨ball_subset_ball (by linarith) hν₀_half, hν₀_root⟩) ▸
      hν₀_unit,
    norm_sub_le_of_exists_ball_isRoot hCE_nn hbig.1 (fun r₀ hr₀ hCr₀ hr₀r ↦ ?_) hν_ball hν_root⟩⟩
  have hmid := existsUnique_ball_isRoot_charpoly_add_of_l2CondNumber (E := E) hV hM_diag
    hr₀ hsep (hr₀r.trans hr_le_δ) hCr₀
  rw [hadd] at hmid; obtain ⟨⟨w, ⟨hw_ball, hw_root⟩, -⟩, -⟩ := hmid; exact ⟨w, hw_ball, hw_root⟩

end SymplecticUnitCircleL2

end SymplecticUnitCircle

section Witnesses

open Polynomial Metric
open scoped Matrix.Norms.L2Operator

private def fin2EquivFin1Sum : Fin 2 ≃ Fin 1 ⊕ Fin 1 where
  toFun := ![Sum.inl 0, Sum.inr 0]
  invFun s := match s with | Sum.inl _ => 0 | Sum.inr _ => 1
  left_inv i := by fin_cases i <;> rfl
  right_inv s := by rcases s with i | i <;> fin_cases i <;> rfl

/-- **Concrete `2 × 2` isolated simple eigenvalue perturbation witness**. -/
theorem isolated_simple_eig_twoByTwo_witness :
    let d : Fin 2 → ℂ := ![(1 : ℂ), -1]
    let A : Matrix (Fin 2) (Fin 2) ℂ := diagonal d
    let E : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(1 / 20 : ℂ), (-1 / 20 : ℂ)]
    (∃! ν : ℂ, ν ∈ ball (1 : ℂ) 1 ∧ (A + E).charpoly.IsRoot ν) ∧
      ∀ ν ∈ ball (1 : ℂ) 1, (A + E).charpoly.IsRoot ν →
        (A + E).charpoly.rootMultiplicity ν = 1 ∧ ‖ν - 1‖ ≤ 8 * ‖E‖ := by
  let d : Fin 2 → ℂ := ![(1 : ℂ), -1]
  let E : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(1 / 20 : ℂ), (-1 / 20 : ℂ)]
  change (∃! ν : ℂ, ν ∈ ball (1 : ℂ) 1 ∧ (diagonal d + E).charpoly.IsRoot ν) ∧
    ∀ ν ∈ ball (1 : ℂ) 1, (diagonal d + E).charpoly.IsRoot ν →
      (diagonal d + E).charpoly.rootMultiplicity ν = 1 ∧ ‖ν - 1‖ ≤ 8 * ‖E‖
  have hsep : ∀ j : Fin 2, j ≠ 0 → (2 : ℝ) ≤ ‖d 0 - d j‖ := fun j hj ↦ by
    fin_cases j
    · exact (hj rfl).elim
    · simp [d]; norm_num
  have hE_norm : ‖E‖ ≤ 1 / 20 := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by fin_cases i <;> norm_num
  have hcond : TauCeti.conditionNumber (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    TauCeti.conditionNumber_one
  have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by norm_num
  have hres := existsUnique_ball_half_sep_isRoot_and_norm_sub_le (A := diagonal d) (V := 1)
    (E := E) (d := d) (i₀ := 0) (δ := 2) isUnit_one (by simp) zero_lt_two hsep
    (by rw [hcard, hcond]; nlinarith)
  rw [show d 0 = 1 from rfl, show (2 : ℝ) / 2 = 1 by norm_num,
    show 2 * (Fintype.card (Fin 2) : ℝ) ^ 2 *
        TauCeti.conditionNumber (1 : Matrix (Fin 2) (Fin 2) ℂ) = 8 by
      rw [hcard, hcond]; norm_num] at hres
  exact hres

/-- **Symplectic unit-circle persistence witness (`2 × 2` canonical symplectic rotation)**. -/
theorem symplectic_unit_circle_rotation_witness :
    let J₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.J (Fin 1) ℝ
    J₀ ∈ Matrix.symplecticGroup (Fin 1) ℝ ∧
      (∃! ν : ℂ, ν ∈ ball Complex.I 1 ∧ (J₀.map (algebraMap ℝ ℂ)).charpoly.IsRoot ν) ∧
      ∀ ν ∈ ball Complex.I 1, (J₀.map (algebraMap ℝ ℂ)).charpoly.IsRoot ν → ‖ν‖ = 1 := by
  dsimp only; set J₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.J (Fin 1) ℝ
  have heval : ∀ z : ℂ, (J₀.map (algebraMap ℝ ℂ)).charpoly.eval z = z ^ 2 + 1 := fun z ↦ by
    rw [Matrix.eval_charpoly, ← Matrix.det_reindex_self fin2EquivFin1Sum.symm, Matrix.det_fin_two]
    simp [fin2EquivFin1Sum, J₀, Matrix.J]; ring
  have hroots : ∀ ν : ℂ, (J₀.map (algebraMap ℝ ℂ)).charpoly.IsRoot ν →
      ν = Complex.I ∨ ν = -Complex.I := fun ν hν ↦ by
    rw [Polynomial.IsRoot.def, heval] at hν
    rcases mul_eq_zero.mp (by linear_combination hν - Complex.I_sq :
        (ν - Complex.I) * (ν + Complex.I) = 0) with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  refine ⟨SymplecticGroup.J_mem (Fin 1) ℝ, ⟨Complex.I, ⟨mem_ball_self zero_lt_one,
    by rw [Polynomial.IsRoot.def, heval]; simp⟩, fun ν ⟨hν_ball, hν_root⟩ ↦ ?_⟩, fun ν _ hν ↦ ?_⟩
  · rcases hroots ν hν_root with rfl | rfl; · rfl
    exfalso; rw [mem_ball, dist_eq_norm, show -Complex.I - Complex.I = -(2 : ℂ) * Complex.I by ring,
      norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one] at hν_ball
    norm_num at hν_ball
  · rcases hroots ν hν with rfl | rfl <;> simp

/-- **Sharpness counterexample (Krein-type collision at a repeated eigenvalue `+1`)**:
for every `ε > 0`, the real symplectic hyperbolic boost `M_ε` near `1` has characteristic root
`Real.exp ε` strictly off the unit circle. -/
theorem symplectic_krein_collision_counterexample {ε : ℝ} (hε : 0 < ε) :
    let M_ε : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      fromBlocks (Matrix.scalar (Fin 1) (Real.cosh ε)) (Matrix.scalar (Fin 1) (Real.sinh ε))
        (Matrix.scalar (Fin 1) (Real.sinh ε)) (Matrix.scalar (Fin 1) (Real.cosh ε))
    M_ε ∈ Matrix.symplecticGroup (Fin 1) ℝ ∧
      (M_ε.map (algebraMap ℝ ℂ)).charpoly.IsRoot (Real.exp ε : ℂ) ∧
      ‖(Real.exp ε : ℂ)‖ ≠ 1 := by
  dsimp only
  set c := Matrix.scalar (Fin 1) (Real.cosh ε); set s := Matrix.scalar (Fin 1) (Real.sinh ε)
  set M_ε := fromBlocks c s s c
  refine ⟨?_, ?_, ?_⟩
  · rw [SymplecticGroup.fromBlocks_mem_iff]
    refine ⟨?_, ?_, ?_⟩
    · ext i j; fin_cases i; fin_cases j; simp [c, s]; ring
    · ext i j; fin_cases i; fin_cases j; simp [c, s]; ring
    · ext i j; fin_cases i; fin_cases j; simp [c, s]
      linear_combination Real.cosh_sq_sub_sinh_sq ε
  · rw [Polynomial.IsRoot.def, Matrix.eval_charpoly,
      ← Matrix.det_reindex_self fin2EquivFin1Sum.symm, Matrix.det_fin_two]
    have hexp : (Real.exp ε : ℂ) = (Real.cosh ε : ℂ) + (Real.sinh ε : ℂ) := by
      exact_mod_cast (Real.cosh_add_sinh ε).symm
    simp [fin2EquivFin1Sum, M_ε, c, s, hexp]
  · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg ε)]
    exact (Real.one_lt_exp_iff.mpr hε).ne'

end Witnesses

end Matrix
