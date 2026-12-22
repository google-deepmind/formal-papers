module

public import PaperLib.LinearAlgebra.Matrix.Spark
public import PaperLib.NumericalAnalysis.LinearAlgebra.SubspaceEmbedding
public import PaperLib.Probability.Concentration.LeverageScoreSampling
public import PaperLib.Probability.Concentration.RademacherConvex
public import TauCeti.Probability.Distributions.Uniform.Finite.Basic
public import TauCeti.Probability.Distributions.Uniform.Finite.Hoeffding
public import TauCeti.Probability.Distributions.Uniform.Finite.Inclusion
public import TauCeti.Probability.Distributions.Uniform.Finite.Moments
public import TauCeti.Probability.Distributions.Uniform.Finite.TotalVariation

import Mathlib.Algebra.Ring.GeomSum
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Subsampled Randomized Fourier and Hartley Oblivious Subspace Embeddings

Structured oblivious subspace embeddings from bounded-coherence unitary and orthogonal transforms
over `RCLike` fields (`ℝ` and `ℂ`), following Ailon–Chazelle (2009), Tropp (2011), and Woodruff
(2014): `IsBoundedCoherenceUnitary`, flat `dftMatrix` (`c = 1`) and `hartleyMatrix` (`c = 2`) for
all `p: ℕ` (`[NeZero p]`), `rademacherDiag`, `uniformRowSketch`, `srftFromUnitary`, `complexSRFT`,
`realSRFT`, `srftMeasure`, Rademacher row leverage-score flattening, strict `1 - δ` oblivious
subspace embedding bounds (with column-space and polynomial-`δ` corollaries), and `Fin 2` witnesses.

## Main declarations
- `Matrix.IsBoundedCoherenceUnitary`, `Matrix.hartleyMatrix`,
  `Matrix.isBoundedCoherenceUnitary_dftMatrix`, `Matrix.isBoundedCoherenceUnitary_hartleyMatrix`
- `Matrix.rademacherDiag`, `Matrix.uniformRowSketch`, `Matrix.srftFromUnitary`,
  `Matrix.complexSRFT`, `Matrix.realSRFT`, `Matrix.srftMeasure`,
  `Matrix.instIsProbabilityMeasureSrftMeasure`
- `Matrix.probReal_sqrt_leverageScore_mul_rademacherDiag_ge_le`,
  `Matrix.probReal_sqrt_leverageScore_mul_rademacherDiag_gt_le`,
  `Matrix.probReal_exists_leverageScore_mul_rademacherDiag_gt_le`,
  `Matrix.probReal_srftFromUnitary_isSubspaceEmbedding`,
  `Matrix.probReal_srftFromUnitary_isSubspaceEmbedding_range`,
  `Matrix.probReal_realSRFT_isSubspaceEmbedding`, `Matrix.probReal_complexSRFT_isSubspaceEmbedding`,
  `Matrix.probReal_realSRFT_isSubspaceEmbedding_range`,
  `Matrix.probReal_complexSRFT_isSubspaceEmbedding_range`,
  `Matrix.probReal_realSRFT_isSubspaceEmbedding_of_poly_delta`,
  `Matrix.probReal_complexSRFT_isSubspaceEmbedding_of_poly_delta`
- `Matrix.hartleyMatrix_two_and_dftMatrix_two_witness`,
  `Matrix.exists_realSRFT_isSubspaceEmbedding_witness_fin_two`,
  `Matrix.not_isSubspaceEmbedding_top_of_lt_card`,
  `Matrix.srftMeasure_realSRFT_isSubspaceEmbedding_top_fin_two_one_eq_zero`

## Source correspondence
 (




 ); Ailon–Chazelle (2009), Tropp (2011), Woodruff (2014).

## References

* Marco Miani, Lorenzo Beretta, Søren Hauberg, *Sketched Lanczos uncertainty score: a low-memory
  summary of the Fisher information*, arXiv:2409.15008 (2024) (source licensed under CC BY 4.0).
-/
public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder
  Matrix.Norms.L2Operator
attribute [local instance] Matrix.l2OpNormedAlgebraReal
namespace Matrix
/-! ### 1. Bounded-coherence unitary and orthogonal matrices -/
section BoundedCoherence
variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
/-- `F : Matrix n n 𝕜` is `c`-bounded-coherence unitary if `Fᴴ * F = 1`, `0 ≤ c`, and
`‖F i j‖ ^ 2 ≤ c / |n|` for all `i, j`. -/
def IsBoundedCoherenceUnitary (F : Matrix n n 𝕜) (c : ℝ) : Prop :=
  Fᴴ * F = 1 ∧ 0 ≤ c ∧ ∀ i j : n, ‖F i j‖ ^ 2 ≤ c / (Fintype.card n : ℝ)

/-- Definitional unfolding of `Matrix.IsBoundedCoherenceUnitary`. -/
theorem isBoundedCoherenceUnitary_def (F : Matrix n n 𝕜) (c : ℝ) : F.IsBoundedCoherenceUnitary c ↔
    Fᴴ * F = 1 ∧ 0 ≤ c ∧ ∀ i j : n, ‖F i j‖ ^ 2 ≤ c / (Fintype.card n : ℝ) := by rfl

/-- Simplification characterization of `Matrix.IsBoundedCoherenceUnitary`. -/
@[simp, grind =] theorem isBoundedCoherenceUnitary_iff {F : Matrix n n 𝕜} {c : ℝ} :
    F.IsBoundedCoherenceUnitary c ↔
      Fᴴ * F = 1 ∧ 0 ≤ c ∧ ∀ i j : n, ‖F i j‖ ^ 2 ≤ c / (Fintype.card n : ℝ) := by rfl

/-- Left unitarity `Fᴴ * F = 1` of a bounded-coherence unitary matrix. -/
theorem IsBoundedCoherenceUnitary.conjTranspose_mul_self {F : Matrix n n 𝕜} {c : ℝ}
    (hF : F.IsBoundedCoherenceUnitary c) : Fᴴ * F = 1 := hF.1

/-- Right unitarity `F * Fᴴ = 1` of a bounded-coherence unitary matrix. -/
theorem IsBoundedCoherenceUnitary.mul_conjTranspose_self {F : Matrix n n 𝕜} {c : ℝ}
    (hF : F.IsBoundedCoherenceUnitary c) : F * Fᴴ = 1 := mul_eq_one_comm.mp hF.1

/-- Nonnegativity of the coherence parameter `c`. -/
theorem IsBoundedCoherenceUnitary.nonneg {F : Matrix n n 𝕜} {c : ℝ}
    (hF : F.IsBoundedCoherenceUnitary c) : 0 ≤ c := hF.2.1

/-- Squared entrywise bound `‖F i j‖ ^ 2 ≤ c / |n|`. -/
theorem IsBoundedCoherenceUnitary.norm_entry_sq_le {F : Matrix n n 𝕜} {c : ℝ}
    (hF : F.IsBoundedCoherenceUnitary c) (i j : n) :
    ‖F i j‖ ^ 2 ≤ c / (Fintype.card n : ℝ) := hF.2.2 i j

/-- Entrywise modulus bound `‖F i j‖ ≤ √(c / |n|)`. -/
theorem IsBoundedCoherenceUnitary.norm_entry_le {F : Matrix n n 𝕜} {c : ℝ}
    (hF : F.IsBoundedCoherenceUnitary c) (i j : n) :
    ‖F i j‖ ≤ Real.sqrt (c / (Fintype.card n : ℝ)) :=
  Real.le_sqrt_of_sq_le (hF.norm_entry_sq_le i j)

/-- Monotonicity of `Matrix.IsBoundedCoherenceUnitary` in `c ≤ c'`. -/
theorem IsBoundedCoherenceUnitary.mono {F : Matrix n n 𝕜} {c c' : ℝ}
    (hF : F.IsBoundedCoherenceUnitary c) (hc : c ≤ c') : F.IsBoundedCoherenceUnitary c' :=
  ⟨hF.1, hF.2.1.trans hc, fun i j ↦ (hF.2.2 i j).trans
    (div_le_div_of_nonneg_right hc (Nat.cast_nonneg _))⟩

/-- On a nonempty index type `n`, every `c`-bounded-coherence unitary matrix satisfies `1 ≤ c`. -/
theorem IsBoundedCoherenceUnitary.one_le [Nonempty n] {F : Matrix n n 𝕜} {c : ℝ}
    (hF : F.IsBoundedCoherenceUnitary c) : 1 ≤ c := by
  have hpos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hsum := sum_leverageScore_eq_card hF.conjTranspose_mul_self
  simp_rw [leverageScore_def] at hsum; refine le_of_mul_le_mul_left ?_ hpos
  calc (Fintype.card n : ℝ) * 1 = ∑ i : n, ∑ j : n, ‖F i j‖ ^ 2 := by rw [mul_one, hsum]
    _ ≤ ∑ _i : n, ∑ _j : n, c / (Fintype.card n : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hF.norm_entry_sq_le i j
    _ = (Fintype.card n : ℝ) * c := by simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hpos.ne']
end BoundedCoherence
/-! ### 2. Canonical flat unitary DFT and discrete Hartley matrices -/
section FourierAndHartley
private lemma sum_exp_ite (p : ℕ) [NeZero p] (m : ℤ) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (p : ℂ))
    (∑ k : Fin p, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (p : ℂ))) =
      if ω = 1 then (p : ℂ) else 0 := by
  intro ω; have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hterm (k : Fin p) :
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (p : ℂ)) = ω ^ (k : ℕ) := by
    simp only [ω, ← Complex.exp_natCast_mul]; congr 1; ring
  simp_rw [hterm]; rw [Fin.sum_univ_eq_sum_range (fun j ↦ ω ^ j) p]; split_ifs with hω
  · simp [hω]
  · have hpow : ω ^ p = 1 := by
      simp only [ω, ← Complex.exp_natCast_mul]
      rw [show (p : ℂ) * (2 * ↑Real.pi * Complex.I * (m : ℂ) / (p : ℂ)) =
        (m : ℂ) * (2 * ↑Real.pi * Complex.I) by field_simp [hp], Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hω, hpow, sub_self, zero_div]

private lemma exp_sub_eq_one_iff {p : ℕ} [NeZero p] (a b : Fin p) :
    Complex.exp (2 * Real.pi * Complex.I * (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) / (p : ℂ)) = 1 ↔
      a = b := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; simp⟩
  by_contra hab; set d : ℤ := (a : ℤ) - (b : ℤ)
  have hd0 : d ≠ 0 := fun h0 ↦ hab (Fin.ext (by omega))
  have hdp : |d| < (p : ℤ) := by have := a.isLt; have := b.isLt; rw [abs_lt]; omega
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hpi : 0 < 2 * Real.pi := by positivity
  set θ : ℝ := 2 * Real.pi * (d : ℝ) / (p : ℝ)
  have hθ_lt : |θ| < 2 * Real.pi := by
    rw [show |θ| = 2 * Real.pi * (|(d : ℝ)| / (p : ℝ)) by
      simp only [θ, abs_div, abs_mul, abs_of_pos hpi, abs_of_pos hp, mul_div_assoc]]
    have hlt1 : |(d : ℝ)| / (p : ℝ) < 1 := (div_lt_one hp).mpr (by exact_mod_cast hdp); nlinarith
  have hre : Real.cos θ = 1 := by
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (p : ℂ)) =
        Complex.exp ((θ : ℂ) * Complex.I) := by congr 1; simp only [θ]; push_cast; ring
    simpa [Complex.exp_ofReal_mul_I_re] using congrArg Complex.re (hexp.symm.trans heq)
  have hθ0 := (Real.cos_eq_one_iff_of_lt_of_lt (abs_lt.mp hθ_lt).1 (abs_lt.mp hθ_lt).2).mp hre
  simp only [θ, div_eq_zero_iff, mul_eq_zero, hp.ne', or_false, hpi.ne', false_or] at hθ0
  exact Int.cast_ne_zero.mpr hd0 hθ0

private lemma sum_sin_eq_zero (p : ℕ) [NeZero p] (m : ℤ) :
    ∑ k : Fin p, Real.sin (2 * Real.pi * (m : ℝ) * (k : ℝ) / (p : ℝ)) = 0 := by
  have him (k : Fin p) : Real.sin (2 * Real.pi * (m : ℝ) * (k : ℝ) / (p : ℝ)) =
      (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (p : ℂ))).im := by
    set θ : ℝ := 2 * Real.pi * (m : ℝ) * (k : ℝ) / (p : ℝ)
    rw [show 2 * ↑Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (p : ℂ) = (θ : ℂ) * Complex.I by
      simp only [θ]; push_cast; ring, Complex.exp_ofReal_mul_I_im]
  simp_rw [him, ← Complex.im_sum]
  have hsum := sum_exp_ite p m; dsimp only at hsum; rw [hsum]; split_ifs <;> simp

private lemma sum_cos_sub_ite (p : ℕ) [NeZero p] (a b : Fin p) :
    (∑ k : Fin p, Real.cos (2 * Real.pi * ((a : ℝ) - (b : ℝ)) * (k : ℝ) / (p : ℝ))) =
      if a = b then (p : ℝ) else 0 := by
  set m : ℤ := (a : ℤ) - (b : ℤ)
  have hre (k : Fin p) : Real.cos (2 * Real.pi * ((a : ℝ) - (b : ℝ)) * (k : ℝ) / (p : ℝ)) =
      (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (p : ℂ))).re := by
    set θ : ℝ := 2 * Real.pi * ((a : ℝ) - (b : ℝ)) * (k : ℝ) / (p : ℝ)
    rw [show 2 * ↑Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (p : ℂ) = (θ : ℂ) * Complex.I by
      simp only [θ, m]; push_cast; ring, Complex.exp_ofReal_mul_I_re]
  simp_rw [hre, ← Complex.re_sum]; have hsum := sum_exp_ite p m; dsimp only at hsum
  rw [hsum]; simp only [m, exp_sub_eq_one_iff]; split_ifs <;> simp

/-- `Matrix.dftMatrix p` is complex symmetric (`(dftMatrix p)ᵀ = dftMatrix p`). -/
theorem isSymm_dftMatrix (p : ℕ) : (dftMatrix p).IsSymm := by
  ext a b; simp only [transpose_apply, dftMatrix_apply]; congr 2; ring

/-- Right unitarity `dftMatrix p * (dftMatrix p)ᴴ = 1` for every nonzero `p`. -/
theorem mul_conjTranspose_dftMatrix (p : ℕ) [NeZero p] : dftMatrix p * (dftMatrix p)ᴴ = 1 :=
  mul_eq_one_comm.mp (dftMatrix_conjTranspose_mul_self p)

/-- Every entry of `Matrix.dftMatrix p` (`[NeZero p]`) has modulus `(Real.sqrt p)⁻¹`. -/
theorem norm_dftMatrix_apply (p : ℕ) [NeZero p] (a b : Fin p) :
    ‖dftMatrix p a b‖ = (Real.sqrt p)⁻¹ := by
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  rw [dftMatrix_apply, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg p)]
  set θ : ℝ := -2 * Real.pi * (a : ℝ) * (b : ℝ) / (p : ℝ)
  rw [show -2 * ↑Real.pi * Complex.I * (a : ℂ) * (b : ℂ) / (p : ℂ) = (θ : ℂ) * Complex.I by
    simp only [θ]; push_cast; field_simp [hp.ne'], Complex.norm_exp_ofReal_mul_I, mul_one]

/-- `Matrix.dftMatrix p` (`[NeZero p]`) is a `1`-bounded-coherence unitary matrix. -/
theorem isBoundedCoherenceUnitary_dftMatrix (p : ℕ) [NeZero p] :
    (dftMatrix p).IsBoundedCoherenceUnitary 1 := by
  refine ⟨dftMatrix_conjTranspose_mul_self p, zero_le_one, fun a b ↦ ?_⟩
  rw [norm_dftMatrix_apply p a b, Fintype.card_fin, inv_pow, Real.sq_sqrt (Nat.cast_nonneg p),
    one_div]

/-- The `p × p` real discrete Hartley transform matrix with `(a, b)`-entry
`p⁻¹/² * (cos (2π a b / p) + sin (2π a b / p))`. -/
noncomputable def hartleyMatrix (p : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun a b ↦ (Real.sqrt p)⁻¹ * (Real.cos (2 * Real.pi * (a : ℝ) * (b : ℝ) / (p : ℝ)) +
    Real.sin (2 * Real.pi * (a : ℝ) * (b : ℝ) / (p : ℝ)))

/-- Definitional unfolding of `Matrix.hartleyMatrix`. -/
theorem hartleyMatrix_def (p : ℕ) : hartleyMatrix p = Matrix.of fun (a b : Fin p) ↦
    (Real.sqrt p)⁻¹ * (Real.cos (2 * Real.pi * (a : ℝ) * (b : ℝ) / (p : ℝ)) +
      Real.sin (2 * Real.pi * (a : ℝ) * (b : ℝ) / (p : ℝ))) := by rfl

/-- Entrywise evaluation of `Matrix.hartleyMatrix`. -/
@[simp, grind =] theorem hartleyMatrix_apply (p : ℕ) (a b : Fin p) : hartleyMatrix p a b =
    (Real.sqrt p)⁻¹ * (Real.cos (2 * Real.pi * (a : ℝ) * (b : ℝ) / (p : ℝ)) +
      Real.sin (2 * Real.pi * (a : ℝ) * (b : ℝ) / (p : ℝ))) := by rfl

/-- `Matrix.hartleyMatrix p` is symmetric (`(hartleyMatrix p)ᵀ = hartleyMatrix p`). -/
theorem isSymm_hartleyMatrix (p : ℕ) : (hartleyMatrix p).IsSymm := by
  ext a b; simp only [transpose_apply, hartleyMatrix_apply]; congr 2 <;> congr 1 <;> ring

/-- Left orthogonality `(hartleyMatrix p)ᵀ * hartleyMatrix p = 1` for every nonzero `p`. -/
theorem transpose_mul_hartleyMatrix (p : ℕ) [NeZero p] :
    (hartleyMatrix p)ᵀ * hartleyMatrix p = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hsq : (Real.sqrt p)⁻¹ * (Real.sqrt p)⁻¹ = (p : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg p)]
  ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm (k : Fin p) : (hartleyMatrix p)ᵀ a k * hartleyMatrix p k b =
      (p : ℝ)⁻¹ * (Real.cos (2 * Real.pi * ((a : ℝ) - (b : ℝ)) * (k : ℝ) / (p : ℝ)) +
        Real.sin (2 * Real.pi * ((((a : ℤ) + (b : ℤ) : ℤ) : ℝ)) * (k : ℝ) / (p : ℝ))) := by
    rw [transpose_apply, hartleyMatrix_apply, hartleyMatrix_apply, mul_mul_mul_comm, hsq]; congr 1
    set θ : ℝ := 2 * Real.pi * (k : ℝ) * (a : ℝ) / (p : ℝ)
    set φ : ℝ := 2 * Real.pi * (k : ℝ) * (b : ℝ) / (p : ℝ)
    rw [show (Real.cos θ + Real.sin θ) * (Real.cos φ + Real.sin φ) =
      Real.cos (θ - φ) + Real.sin (θ + φ) by rw [Real.cos_sub, Real.sin_add]; ring]
    congr 1 <;> congr 1 <;> simp only [θ, φ] <;> push_cast <;> ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, sum_cos_sub_ite p a b,
    sum_sin_eq_zero p ((a : ℤ) + (b : ℤ)), add_zero]
  split_ifs <;> simp [inv_mul_cancel₀ hp]

/-- Right orthogonality `hartleyMatrix p * (hartleyMatrix p)ᵀ = 1` for every nonzero `p`. -/
theorem mul_transpose_hartleyMatrix (p : ℕ) [NeZero p] : hartleyMatrix p * (hartleyMatrix p)ᵀ = 1 :=
  mul_eq_one_comm.mp (transpose_mul_hartleyMatrix p)

/-- Uniform squared entry bound `(hartleyMatrix p a b) ^ 2 ≤ 2 / p`. -/
theorem sq_hartleyMatrix_apply_le (p : ℕ) (a b : Fin p) :
    (hartleyMatrix p a b) ^ 2 ≤ 2 / (p : ℝ) := by
  rw [hartleyMatrix_apply, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
  set θ : ℝ := 2 * Real.pi * (a : ℝ) * (b : ℝ) / (p : ℝ)
  have hcs : (Real.cos θ + Real.sin θ) ^ 2 ≤ 2 := by
    have : 0 ≤ (Real.cos θ - Real.sin θ) ^ 2 := sq_nonneg _
    have : (Real.cos θ + Real.sin θ) ^ 2 + (Real.cos θ - Real.sin θ) ^ 2 = 2 := by
      linear_combination 2 * Real.cos_sq_add_sin_sq θ
    linarith
  exact (mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr (Nat.cast_nonneg p))).trans_eq (by ring)

/-- `Matrix.hartleyMatrix p` (`[NeZero p]`) is a `2`-bounded-coherence orthogonal matrix. -/
theorem isBoundedCoherenceUnitary_hartleyMatrix (p : ℕ) [NeZero p] :
    (hartleyMatrix p).IsBoundedCoherenceUnitary 2 := by
  refine ⟨by simpa [conjTranspose_eq_transpose_of_trivial] using transpose_mul_hartleyMatrix p,
    by norm_num, fun a b ↦ ?_⟩
  rw [Real.norm_eq_abs, sq_abs, Fintype.card_fin]; exact sq_hartleyMatrix_apply_le p a b
end FourierAndHartley
/-! ### 3. Rademacher diagonal, uniform row subsampling, SRFT ensemble, and SRFT measure -/
section SRFTEnsemble
/-- Diagonal `±1` Rademacher sign matrix (`true ↦ 1`, `false ↦ -1`) for `σ : n → Bool`. -/
def rademacherDiag {n 𝕜 : Type*} [DecidableEq n] [Ring 𝕜] (σ : n → Bool) : Matrix n n 𝕜 :=
  diagonal fun i ↦ if σ i then 1 else -1

/-- Definitional unfolding of `Matrix.rademacherDiag`. -/
theorem rademacherDiag_def {n 𝕜 : Type*} [DecidableEq n] [Ring 𝕜] (σ : n → Bool) :
    rademacherDiag (𝕜 := 𝕜) σ = diagonal fun i ↦ if σ i then 1 else -1 := by rfl

/-- Entrywise evaluation of `Matrix.rademacherDiag`. -/
@[simp, grind =] theorem rademacherDiag_apply {n 𝕜 : Type*} [DecidableEq n] [Ring 𝕜]
    (σ : n → Bool) (i j : n) :
    rademacherDiag (𝕜 := 𝕜) σ i j = if i = j then (if σ i then 1 else -1) else 0 := by
  simp [rademacherDiag_def, diagonal_apply]

/-- Over `RCLike 𝕜`, `Matrix.rademacherDiag` equals `diagonal (rademacherSign (σ i))`. -/
theorem rademacherDiag_eq_diagonal_rademacherSign {n 𝕜 : Type*} [DecidableEq n] [RCLike 𝕜]
    (σ : n → Bool) :
    rademacherDiag (𝕜 := 𝕜) σ = diagonal fun i ↦ (rademacherSign (σ i) : 𝕜) := by
  ext i j; rw [rademacherDiag_apply, diagonal_apply]
  rcases eq_or_ne i j with rfl | hij
  · cases σ i <;> simp
  · simp [hij]

/-- `Matrix.rademacherDiag σ` is self-adjoint over any `StarRing`. -/
@[simp, grind =] theorem conjTranspose_rademacherDiag {n 𝕜 : Type*} [DecidableEq n] [Ring 𝕜]
    [StarRing 𝕜] (σ : n → Bool) : (rademacherDiag (𝕜 := 𝕜) σ)ᴴ = rademacherDiag σ := by
  ext i j; rw [conjTranspose_apply, rademacherDiag_apply, rademacherDiag_apply]
  rcases eq_or_ne i j with rfl | hij
  · cases σ i <;> simp
  · simp [hij, hij.symm]

/-- `Matrix.rademacherDiag σ` is an involution: `rademacherDiag σ * rademacherDiag σ = 1`. -/
@[simp, grind =] theorem mul_self_rademacherDiag {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Ring 𝕜] (σ : n → Bool) :
    rademacherDiag (𝕜 := 𝕜) σ * rademacherDiag σ = 1 := by
  rw [rademacherDiag_def, diagonal_mul_diagonal]
  convert diagonal_one (n := n) (α := 𝕜) with i; cases σ i <;> simp

/-- `Matrix.rademacherDiag σ` is unitary: `(rademacherDiag σ)ᴴ * rademacherDiag σ = 1`. -/
theorem conjTranspose_mul_rademacherDiag {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Ring 𝕜] [StarRing 𝕜] (σ : n → Bool) :
    (rademacherDiag (𝕜 := 𝕜) σ)ᴴ * rademacherDiag σ = 1 := by
  rw [conjTranspose_rademacherDiag, mul_self_rademacherDiag]
section UniformSketch
variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {s : ℕ}
/-- Scaled uniform row-subsampling sketch `S : Matrix (Fin s) n 𝕜` with weight `√(|n| / s)`. -/
noncomputable def uniformRowSketch (idx : Fin s → n) : Matrix (Fin s) n 𝕜 :=
  rowSubsampleSketch (𝕜 := 𝕜) (fun _ ↦ (Fintype.card n : ℝ)⁻¹) idx

/-- Definitional unfolding of `Matrix.uniformRowSketch`. -/
theorem uniformRowSketch_def (idx : Fin s → n) : uniformRowSketch (𝕜 := 𝕜) idx =
    rowSubsampleSketch (𝕜 := 𝕜) (fun _ ↦ (Fintype.card n : ℝ)⁻¹) idx := by rfl

/-- Entrywise evaluation of `Matrix.uniformRowSketch`. -/
@[simp, grind =] theorem uniformRowSketch_apply (idx : Fin s → n) (t : Fin s) (i : n) :
    uniformRowSketch (𝕜 := 𝕜) idx t i =
      if i = idx t then ((Real.sqrt ((Fintype.card n : ℝ) / (s : ℝ)) : ℝ) : 𝕜) else 0 := by
  rw [uniformRowSketch_def, rowSubsampleSketch_apply]; split_ifs with h
  · congr 1; rw [← div_eq_mul_inv, Real.sqrt_div (Nat.cast_nonneg s), one_div, inv_div,
      ← Real.sqrt_div (Nat.cast_nonneg _)]
  · rfl

/-- General **subsampled randomized unitary transform (SRFT)** matrix
`uniformRowSketch ω.1 * F * rademacherDiag ω.2`. -/
noncomputable def srftFromUnitary (F : Matrix n n 𝕜) (ω : (Fin s → n) × (n → Bool)) :
    Matrix (Fin s) n 𝕜 := uniformRowSketch (𝕜 := 𝕜) ω.1 * F * rademacherDiag (𝕜 := 𝕜) ω.2

/-- Definitional unfolding of `Matrix.srftFromUnitary`. -/
theorem srftFromUnitary_def (F : Matrix n n 𝕜) (ω : (Fin s → n) × (n → Bool)) :
    srftFromUnitary F ω = uniformRowSketch (𝕜 := 𝕜) ω.1 * F * rademacherDiag (𝕜 := 𝕜) ω.2 := by rfl
end UniformSketch
/-- Rank-one Gram decomposition of `uniformRowSketch idx * V`. -/
theorem conjTranspose_uniformRowSketch_mul_self {n r 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {s : ℕ} (idx : Fin s → n) (V : Matrix n r 𝕜) :
    (uniformRowSketch (𝕜 := 𝕜) idx * V)ᴴ * (uniformRowSketch (𝕜 := 𝕜) idx * V) =
      ∑ t : Fin s, ((Fintype.card n : ℝ) / (s : ℝ)) • vecMulVec (star (V (idx t))) (V (idx t)) := by
  rw [uniformRowSketch_def,
    conjTranspose_rowSubsampleSketch_mul_self (fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) idx V]
  refine Finset.sum_congr rfl fun t _ ↦ by rw [← div_eq_mul_inv, inv_div]

/-- Complex subsampled randomized Fourier transform `Matrix (Fin s) (Fin p) ℂ`. -/
noncomputable def complexSRFT (p s : ℕ) (ω : (Fin s → Fin p) × (Fin p → Bool)) :
    Matrix (Fin s) (Fin p) ℂ := srftFromUnitary (dftMatrix p) ω

/-- Definitional unfolding of `Matrix.complexSRFT`. -/
theorem complexSRFT_def (p s : ℕ) (ω : (Fin s → Fin p) × (Fin p → Bool)) :
    complexSRFT p s ω = srftFromUnitary (dftMatrix p) ω := by rfl

/-- Real subsampled randomized discrete Hartley transform `Matrix (Fin s) (Fin p) ℝ`. -/
noncomputable def realSRFT (p s : ℕ) (ω : (Fin s → Fin p) × (Fin p → Bool)) :
    Matrix (Fin s) (Fin p) ℝ := srftFromUnitary (hartleyMatrix p) ω

/-- Definitional unfolding of `Matrix.realSRFT`. -/
theorem realSRFT_def (p s : ℕ) (ω : (Fin s → Fin p) × (Fin p → Bool)) :
    realSRFT p s ω = srftFromUnitary (hartleyMatrix p) ω := by rfl

/-- Product probability measure on `(Fin s → n) × (n → Bool)` pairing `s` i.i.d. uniform draws on
`n` with `ProbabilityTheory.rademacherPiMeasure n`. -/
noncomputable def srftMeasure (n : Type*) [Fintype n] [MeasurableSpace n] (s : ℕ) :
    Measure ((Fin s → n) × (n → Bool)) :=
  (Measure.pi fun _ : Fin s ↦ Measure.uniformOfFinset (Finset.univ : Finset n)).prod
    (rademacherPiMeasure n)

/-- Definitional unfolding of `Matrix.srftMeasure`. -/
theorem srftMeasure_def (n : Type*) [Fintype n] [MeasurableSpace n] (s : ℕ) :
    srftMeasure n s = (Measure.pi fun _ : Fin s ↦
      Measure.uniformOfFinset (Finset.univ : Finset n)).prod (rademacherPiMeasure n) := by rfl

/-- `Matrix.srftMeasure n s` is a probability measure on nonempty finite `n`. -/
instance instIsProbabilityMeasureSrftMeasure (n : Type*) [Fintype n] [Nonempty n]
    [MeasurableSpace n] (s : ℕ) : IsProbabilityMeasure (srftMeasure n s) := by
  rw [srftMeasure_def]; infer_instance
end SRFTEnsemble
/-! ### 4. Row leverage-score flattening and oblivious subspace embedding theorems -/
section ObliviousSubspaceEmbedding
/-- If `Fᴴ * F = 1` and `Qᴴ * Q = 1`, then `F * rademacherDiag σ * Q` has orthonormal columns. -/
theorem conjTranspose_mul_rademacherDiag_orthonormal {n r 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] [DecidableEq r] {F : Matrix n n 𝕜} (hF : Fᴴ * F = 1) (σ : n → Bool)
    {Q : Matrix n r 𝕜} (hQ : Qᴴ * Q = 1) :
    (F * rademacherDiag (𝕜 := 𝕜) σ * Q)ᴴ * (F * rademacherDiag (𝕜 := 𝕜) σ * Q) = 1 := by
  calc (F * rademacherDiag (𝕜 := 𝕜) σ * Q)ᴴ * (F * rademacherDiag (𝕜 := 𝕜) σ * Q)
      = Qᴴ * ((rademacherDiag (𝕜 := 𝕜) σ)ᴴ * ((Fᴴ * F) * rademacherDiag (𝕜 := 𝕜) σ)) * Q := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hF, Matrix.one_mul, conjTranspose_mul_rademacherDiag, Matrix.mul_one, hQ]
section RowFlattening
variable {n r 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
private noncomputable def rowFlatCLM [Fintype r] (F : Matrix n n 𝕜) (Q : Matrix n r 𝕜) (i : n) :
    EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ (r × Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 fun jb : r × Fin 2 ↦
        if jb.2 = 0 then RCLike.re (∑ ℓ : n, (u ℓ : 𝕜) * F i ℓ * Q ℓ jb.1)
        else RCLike.im (∑ ℓ : n, (u ℓ : 𝕜) * F i ℓ * Q ℓ jb.1)
      map_add' := fun u v ↦ by ext ⟨j, b⟩; fin_cases b <;> simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a u ↦ by
        ext ⟨j, b⟩; fin_cases b <;> simp [mul_sub, Finset.mul_sum, mul_add, mul_assoc] }

private lemma norm_sq_rowFlat [Fintype r] (F : Matrix n n 𝕜) (Q : Matrix n r 𝕜) (i : n)
    (u : EuclideanSpace ℝ n) :
    ‖rowFlatCLM F Q i u‖ ^ 2 = ∑ j : r, ‖∑ ℓ : n, (u ℓ : 𝕜) * F i ℓ * Q ℓ j‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.sum_univ_two]
  simp only [rowFlatCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    WithLp.ofLp_toLp, Fin.isValue, ↓reduceIte, one_ne_zero, Real.norm_eq_abs, sq_abs,
    RCLike.norm_sq_eq_def]; ring
variable [DecidableEq n]
private lemma norm_rowFlat_rademacherVec [Fintype r] (F : Matrix n n 𝕜) (Q : Matrix n r 𝕜) (i : n)
    (σ : n → Bool) : ‖rowFlatCLM F Q i (rademacherVec σ)‖ =
      Real.sqrt (leverageScore (F * rademacherDiag (𝕜 := 𝕜) σ * Q) i) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_rowFlat, leverageScore_def]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 2
  rw [Matrix.mul_assoc, Matrix.mul_apply]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Matrix.mul_apply, rademacherDiag_eq_diagonal_rademacherSign]
  simp [diagonal_apply, rademacherVec_apply, mul_comm, mul_left_comm]

private lemma sum_norm_sq_rowFlat_single_le [Fintype r] [DecidableEq r] {F : Matrix n n 𝕜} {c : ℝ}
    (hF : F.IsBoundedCoherenceUnitary c) {Q : Matrix n r 𝕜} (hQ : Qᴴ * Q = 1) (i : n) :
    ∑ ℓ : n, ‖rowFlatCLM F Q i (EuclideanSpace.single ℓ (1 : ℝ))‖ ^ 2 ≤
      c * (Fintype.card r : ℝ) / (Fintype.card n : ℝ) := by
  have hsingle (ℓ : n) : ‖rowFlatCLM F Q i (EuclideanSpace.single ℓ (1 : ℝ))‖ ^ 2 =
      ‖F i ℓ‖ ^ 2 * leverageScore Q ℓ := by
    rw [norm_sq_rowFlat, leverageScore_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single ℓ (fun m _ hm ↦ by simp [hm]) (fun h ↦ absurd (Finset.mem_univ ℓ) h)]
    simp [norm_mul, mul_pow]
  simp_rw [hsingle]
  calc ∑ ℓ : n, ‖F i ℓ‖ ^ 2 * leverageScore Q ℓ
      ≤ ∑ ℓ : n, (c / (Fintype.card n : ℝ)) * leverageScore Q ℓ := Finset.sum_le_sum fun ℓ _ ↦
        mul_le_mul_of_nonneg_right (hF.norm_entry_sq_le i ℓ) (leverageScore_nonneg Q ℓ)
    _ = c * (Fintype.card r : ℝ) / (Fintype.card n : ℝ) := by
        rw [← Finset.mul_sum, sum_leverageScore_eq_card hQ]; ring

private lemma opNorm_rowFlat_le [Fintype r] [DecidableEq r] {F : Matrix n n 𝕜} {c : ℝ}
    (hF : F.IsBoundedCoherenceUnitary c) {Q : Matrix n r 𝕜} (hQ : Qᴴ * Q = 1) (i : n) :
    ‖rowFlatCLM F Q i‖ ≤ Real.sqrt (c / (Fintype.card n : ℝ)) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt (div_nonneg hF.nonneg (Nat.cast_nonneg _)), norm_sq_rowFlat]
  set z : EuclideanSpace 𝕜 n := WithLp.toLp 2 fun ℓ ↦ (u ℓ : 𝕜) * star (F i ℓ)
  have hproj : ∑ j : r, ‖∑ ℓ : n, (u ℓ : 𝕜) * F i ℓ * Q ℓ j‖ ^ 2 = ‖(Qᴴ).toEuclideanLin z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hst : star (∑ ℓ : n, (u ℓ : 𝕜) * F i ℓ * Q ℓ j) = ((Qᴴ).toEuclideanLin z) j := by
      simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, conjTranspose_apply, z,
        WithLp.ofLp_toLp, star_sum, star_mul', RCLike.star_def, RCLike.conj_ofReal]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [← norm_star, hst]
  have hQ_contr : ‖(Qᴴ).toEuclideanLin z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    set P : Matrix n n 𝕜 := Q * Qᴴ
    have hPh : P.IsHermitian := by rw [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]
    have hPi : P * P = P := by
      rw [show P * P = Q * (Qᴴ * Q) * Qᴴ by simp only [P, Matrix.mul_assoc], hQ, Matrix.mul_one]
    have hpsd : ((1 : Matrix n n 𝕜) - P).PosSemidef := by
      rw [show (1 : Matrix n n 𝕜) - P = ((1 : Matrix n n 𝕜) - P)ᴴ * ((1 : Matrix n n 𝕜) - P) by
        rw [conjTranspose_sub, conjTranspose_one, hPh.eq, sub_mul, mul_sub, mul_sub,
          Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hPi]; abel]
      exact posSemidef_conjTranspose_mul_self _
    have h1 := inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) z
    have h2 := (Qᴴ).inner_toEuclideanLin_toEuclideanLin (1 : Matrix r r 𝕜) z
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
    rw [Matrix.mul_one, conjTranspose_conjTranspose, show Q * Qᴴ = P from rfl, toEuclideanLin,
      toLpLin_one, LinearMap.id_apply, inner_self_eq_norm_sq_to_K,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h2
    have h1r : RCLike.re (star z.ofLp ⬝ᵥ z.ofLp) = ‖z‖ ^ 2 := by
      simpa only [← RCLike.ofReal_pow, RCLike.ofReal_re] using congrArg RCLike.re h1
    have h2r : RCLike.re (star z.ofLp ⬝ᵥ P *ᵥ z.ofLp) = ‖(Qᴴ).toEuclideanLin z‖ ^ 2 := by
      simpa only [toEuclideanLin, toLpLin_apply, ← RCLike.ofReal_pow, RCLike.ofReal_re] using
        (congrArg RCLike.re h2).symm
    simpa only [sub_mulVec, one_mulVec, dotProduct_sub, map_sub, h1r, h2r, sub_nonneg] using
      hpsd.re_dotProduct_nonneg z.ofLp
  have hz_le : ‖z‖ ^ 2 ≤ c / (Fintype.card n : ℝ) * ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    simp only [z, norm_mul, RCLike.norm_ofReal, norm_star, Real.norm_eq_abs, mul_pow]
    exact (mul_le_mul_of_nonneg_left (hF.norm_entry_sq_le i ℓ) (sq_nonneg _)).trans_eq (by ring)
  exact (hproj.trans_le hQ_contr).trans hz_le

/-- **Single-row Rademacher leverage-score tail (non-strict threshold)** (Tropp 2011). -/
theorem probReal_sqrt_leverageScore_mul_rademacherDiag_ge_le [Nonempty n] [Fintype r]
    [DecidableEq r] {F : Matrix n n 𝕜} {c : ℝ} (hF : F.IsBoundedCoherenceUnitary c) (hc : 0 < c)
    {Q : Matrix n r 𝕜} (hQ : Qᴴ * Q = 1) (i : n) {t : ℝ} (ht : 0 ≤ t) :
    (rademacherPiMeasure n).real {σ | Real.sqrt (c * (Fintype.card r : ℝ) / (Fintype.card n : ℝ)) +
        t * Real.sqrt (c / (Fintype.card n : ℝ)) ≤
      Real.sqrt (leverageScore (F * rademacherDiag (𝕜 := 𝕜) σ * Q) i)} ≤
      Real.exp (-(t ^ 2) / 8) := by
  have hL : 0 < Real.sqrt (c / (Fintype.card n : ℝ)) :=
    Real.sqrt_pos.mpr (div_pos hc (Nat.cast_pos.mpr Fintype.card_pos))
  have hs := Real.sqrt_le_sqrt (sum_norm_sq_rowFlat_single_le hF hQ i)
  refine (measureReal_mono fun σ hσ ↦ ?_).trans
    (measureReal_norm_rademacherVec_ge_sqrt_add_le (rowFlatCLM F Q i) hL
      (opNorm_rowFlat_le hF hQ i) ht)
  simp only [mem_ofPred_eq, norm_rowFlat_rademacherVec] at hσ ⊢; linarith

/-- **Single-row Rademacher leverage-score tail (strict threshold)** (Tropp 2011). -/
theorem probReal_sqrt_leverageScore_mul_rademacherDiag_gt_le [Fintype r] [DecidableEq r]
    {F : Matrix n n 𝕜} {c : ℝ} (hF : F.IsBoundedCoherenceUnitary c) {Q : Matrix n r 𝕜}
    (hQ : Qᴴ * Q = 1) (i : n) {t : ℝ} (ht : 0 ≤ t) :
    (rademacherPiMeasure n).real {σ | Real.sqrt (c * (Fintype.card r : ℝ) / (Fintype.card n : ℝ)) +
        t * Real.sqrt (c / (Fintype.card n : ℝ)) <
      Real.sqrt (leverageScore (F * rademacherDiag (𝕜 := 𝕜) σ * Q) i)} ≤
      Real.exp (-(t ^ 2) / 8) := by
  have hs := Real.sqrt_le_sqrt (sum_norm_sq_rowFlat_single_le hF hQ i)
  refine (measureReal_mono fun σ hσ ↦ ?_).trans
    (measureReal_norm_rademacherVec_gt_sqrt_add_le (rowFlatCLM F Q i) (Real.sqrt_nonneg _)
      (opNorm_rowFlat_le hF hQ i) ht)
  simp only [mem_ofPred_eq, norm_rowFlat_rademacherVec] at hσ ⊢; linarith

/-- **Uniform row leverage-score flattening bound** (Tropp 2011): under `rademacherPiMeasure n`,
all rows of `F * rademacherDiag σ * Q` simultaneously have leverage score at most
`16 * c * (|r| + log (4 |n| / δ)) / |n|` except with probability at most `δ / 4`. -/
theorem probReal_exists_leverageScore_mul_rademacherDiag_gt_le [Nonempty n] [Fintype r]
    [DecidableEq r] {F : Matrix n n 𝕜} {c : ℝ} (hF : F.IsBoundedCoherenceUnitary c) (hc : 0 < c)
    {Q : Matrix n r 𝕜} (hQ : Qᴴ * Q = 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (rademacherPiMeasure n).real {σ | ∃ i : n,
        16 * c * ((Fintype.card r : ℝ) + Real.log (4 * (Fintype.card n : ℝ) / δ)) /
          (Fintype.card n : ℝ) < leverageScore (F * rademacherDiag (𝕜 := 𝕜) σ * Q) i} ≤ δ / 4 := by
  set N : ℝ := (Fintype.card n : ℝ); set R : ℝ := (Fintype.card r : ℝ)
  set L : ℝ := Real.log (4 * N / δ)
  have hn_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have h1n : 1 ≤ N := Nat.one_le_cast.mpr Fintype.card_pos
  have hL_pos : 0 < L := Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
  set t : ℝ := Real.sqrt (8 * L)
  set B : n → Set (n → Bool) := fun i ↦ {σ | Real.sqrt (c * R / N) + t * Real.sqrt (c / N) <
    Real.sqrt (leverageScore (F * rademacherDiag (𝕜 := 𝕜) σ * Q) i)}
  have hsub : {σ | ∃ i : n, 16 * c * (R + L) / N <
      leverageScore (F * rademacherDiag (𝕜 := 𝕜) σ * Q) i} ⊆ ⋃ i : n, B i := by
    rintro σ ⟨i, hi⟩; rw [mem_iUnion]; refine ⟨i, ?_⟩
    by_contra hle; rw [mem_ofPred_eq, not_lt] at hle
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rw [Real.sq_sqrt (leverageScore_nonneg _ _)] at hsq
    set a : ℝ := Real.sqrt (c * R / N); set b : ℝ := t * Real.sqrt (c / N)
    have hab : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
    have ha2 : a ^ 2 = c * R / N := Real.sq_sqrt (by positivity)
    have hb2 : b ^ 2 = 8 * c * L / N := by
      simp only [b, t, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 8 * L),
        Real.sq_sqrt (by positivity : 0 ≤ c / N)]; ring
    have hnum : 2 * (c * R) + 16 * c * L ≤ 16 * c * (R + L) := by
      have : 0 ≤ R := Nat.cast_nonneg _; nlinarith
    have hbound : 2 * (a ^ 2 + b ^ 2) ≤ 16 * c * (R + L) / N := by
      rw [ha2, hb2, show 2 * (c * R / N + 8 * c * L / N) = (2 * (c * R) + 16 * c * L) / N by ring]
      exact div_le_div_of_nonneg_right hnum hn_pos.le
    linarith
  have hexp : Real.exp (-(t ^ 2) / 8) = δ / (4 * N) := by
    rw [show -(t ^ 2) / 8 = -L by simp only [t, Real.sq_sqrt (by positivity : 0 ≤ 8 * L)]; ring,
      Real.exp_neg]; dsimp only [L]; rw [Real.exp_log (by positivity), inv_div]
  calc (rademacherPiMeasure n).real _ ≤ ∑ i : n, (rademacherPiMeasure n).real (B i) :=
        (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le B)
    _ ≤ ∑ _i : n, (δ / (4 * N)) := Finset.sum_le_sum fun i _ ↦
        (probReal_sqrt_leverageScore_mul_rademacherDiag_gt_le hF hQ i (Real.sqrt_nonneg _)).trans_eq
          hexp
    _ = δ / 4 := by simp [Finset.sum_const, nsmul_eq_mul, N]; field_simp [hn_pos.ne']
end RowFlattening
private lemma exists_orth_range_eq {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    (Y : Submodule 𝕜 (EuclideanSpace 𝕜 n)) : ∃ Q : Matrix n (Fin (Module.finrank 𝕜 Y)) 𝕜,
      Qᴴ * Q = 1 ∧ LinearMap.range Q.toEuclideanLin = Y := by
  classical
  set d := Module.finrank 𝕜 Y; let b := stdOrthonormalBasis 𝕜 Y
  let Q : Matrix n (Fin d) 𝕜 := Matrix.of fun i j ↦ (b j : EuclideanSpace 𝕜 n).ofLp i
  have hcol (j : Fin d) :
      Q.toEuclideanLin (EuclideanSpace.single j 1) = (b j : EuclideanSpace 𝕜 n) := by
    ext i; simp [Q, toEuclideanLin, toLpLin_apply, EuclideanSpace.single]
  have horth : Qᴴ * Q = 1 := by
    ext j₁ j₂
    have hi : ⟪(b j₁ : EuclideanSpace 𝕜 n), (b j₂ : EuclideanSpace 𝕜 n)⟫_𝕜 =
        if j₁ = j₂ then 1 else 0 := by
      simpa only [Submodule.coe_inner] using orthonormal_iff_ite.mp b.orthonormal j₁ j₂
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hi
    simpa only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, dotProduct, Pi.star_apply,
      Q, of_apply, mul_comm] using hi
  refine ⟨Q, horth, le_antisymm ?_ ?_⟩
  · rintro _ ⟨x, rfl⟩
    rw [show x = ∑ j : Fin d, x j • EuclideanSpace.single j 1 by
      ext j; simp [Pi.single_apply], map_sum]
    exact Y.sum_mem fun j _ ↦ by rw [map_smul, hcol]; exact Y.smul_mem (x j) (b j).property
  · intro y hy; let yY : Y := ⟨y, hy⟩
    refine ⟨WithLp.toLp 2 (fun j : Fin d ↦ (b.repr yY) j), ?_⟩
    have hval := congrArg Y.subtype (b.sum_repr yY)
    simp only [map_sum, map_smul, Submodule.coe_subtype] at hval
    rw [show (WithLp.toLp 2 fun j : Fin d ↦ (b.repr yY) j) =
      ∑ j : Fin d, (b.repr yY) j • EuclideanSpace.single j 1 by ext j; simp [Pi.single_apply],
      map_sum]
    exact (Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, hcol]).trans hval

private lemma star_dot_vecMulVec {r 𝕜 : Type*} [RCLike 𝕜] [Fintype r] (v x : r → 𝕜) :
    star x ⬝ᵥ vecMulVec (star v) v *ᵥ x = star (v ⬝ᵥ x) * (v ⬝ᵥ x) := by
  simp only [dotProduct, mulVec, vecMulVec_apply, Pi.star_apply, star_sum, star_mul',
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma unifRow_bounds {n r 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [Fintype r] [DecidableEq r]
    {V : Matrix n r 𝕜} {M : ℝ}
    (hlev : ∀ i : n, leverageScore V i ≤ M / (Fintype.card n : ℝ)) {s : ℕ} (hs : 0 < s) (i : n) :
    0 ≤ ((Fintype.card n : ℝ) / (s : ℝ)) • vecMulVec (star (V i)) (V i) ∧
      ((Fintype.card n : ℝ) / (s : ℝ)) • vecMulVec (star (V i)) (V i) ≤
        (M / (s : ℝ)) • (1 : Matrix r r 𝕜) := by
  set N : ℝ := (Fintype.card n : ℝ); have hc_nn : 0 ≤ N / (s : ℝ) := by positivity
  have : Nonempty n := ⟨i⟩; have hnp : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hvv_h : (vecMulVec (star (V i)) (V i)).IsHermitian := by
    rw [IsHermitian]; ext a b; simp [vecMulVec_apply, mul_comm]
  have hvv_psd : (vecMulVec (star (V i)) (V i)).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg hvv_h fun x ↦ ?_
    rw [star_dot_vecMulVec, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow,
      RCLike.nonneg_iff]
    exact ⟨by rw [RCLike.ofReal_re]; exact sq_nonneg _, by simp⟩
  refine ⟨Matrix.nonneg_iff_posSemidef.mpr (hvv_psd.smul hc_nn), ?_⟩; rw [Matrix.le_iff]
  have hH : ((M / (s : ℝ)) • (1 : Matrix r r 𝕜) -
      (N / (s : ℝ)) • vecMulVec (star (V i)) (V i)).IsHermitian := by
    simp only [IsHermitian, conjTranspose_sub, conjTranspose_smul, star_trivial, conjTranspose_one,
      hvv_h.eq]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun x ↦
    RCLike.nonneg_iff.mpr ⟨?_, hH.im_star_dotProduct_mulVec_self x⟩
  have hq1 : RCLike.re (star x ⬝ᵥ (1 : Matrix r r 𝕜) *ᵥ x) = ∑ j : r, ‖x j‖ ^ 2 := by
    simp only [one_mulVec, dotProduct, Pi.star_apply, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hq2 : RCLike.re (star x ⬝ᵥ vecMulVec (star (V i)) (V i) *ᵥ x) = ‖V i ⬝ᵥ x‖ ^ 2 := by
    rw [star_dot_vecMulVec, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hcs : ‖V i ⬝ᵥ x‖ ^ 2 ≤ leverageScore V i * ∑ j : r, ‖x j‖ ^ 2 := by
    rw [leverageScore_def]
    exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le Finset.univ fun j ↦ V i j * x j).trans_eq
      (by simp [norm_mul])) 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖V i j‖) (fun j ↦ ‖x j‖))
  simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, map_sub, RCLike.smul_re,
    hq1, hq2, sub_nonneg]
  calc (N / (s : ℝ)) * ‖V i ⬝ᵥ x‖ ^ 2 ≤ (N / (s : ℝ)) * ((M / N) * ∑ j : r, ‖x j‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_right (hlev i)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))) hc_nn
    _ = M / (s : ℝ) * ∑ j : r, ‖x j‖ ^ 2 := by field_simp [hnp, (Nat.cast_pos.mpr hs).ne']

private lemma sum_integral_unifRow_eq_one {n r 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [Nonempty n]
    [MeasurableSpace n] [DiscreteMeasurableSpace n] [Fintype r] [DecidableEq r]
    {V : Matrix n r 𝕜} (hV : Vᴴ * V = 1) {s : ℕ} (hs : 0 < s) :
    let μIdx := Measure.pi fun _ : Fin s ↦ Measure.uniformOfFinset (Finset.univ : Finset n)
    ∑ t : Fin s, ∫ idx, ((Fintype.card n : ℝ) / (s : ℝ)) •
      vecMulVec (star (V (idx t))) (V (idx t)) ∂μIdx = (1 : Matrix r r 𝕜) := by
  intro μIdx; set ν := Measure.uniformOfFinset (Finset.univ : Finset n)
  let g : n → Matrix r r 𝕜 :=
    fun i ↦ ((Fintype.card n : ℝ) / (s : ℝ)) • vecMulVec (star (V i)) (V i)
  have hn_ne : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  have hsingle (t : Fin s) : ∫ idx, g (idx t) ∂μIdx = ((s : ℝ)⁻¹ : ℝ) • (1 : Matrix r r 𝕜) := by
    have hmp := measurePreserving_eval (fun _ : Fin s ↦ ν) t
    have hmap : ∫ idx, g (idx t) ∂μIdx = ∫ i, g i ∂ν := by
      rw [← hmp.map_eq]
      exact (integral_map (measurable_pi_apply t).aemeasurable
        (measurable_of_finite g).aestronglyMeasurable).symm
    rw [hmap]; dsimp only [ν]
    rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset, Finset.integral_uniformOn_finset,
      Finset.card_univ]; simp only [g, ← Finset.smul_sum, smul_smul]
    have hvv : ∑ i : n, vecMulVec (star (V i)) (V i) = 1 := by
      rw [← hV]; ext a b; rw [Matrix.sum_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [vecMulVec_apply, Pi.star_apply, conjTranspose_apply]
    rw [hvv]; congr 1; field_simp [hn_ne, hs_ne]
  simp_rw [show ∀ (t : Fin s) (idx : Fin s → n),
    ((Fintype.card n : ℝ) / (s : ℝ)) • vecMulVec (star (V (idx t))) (V (idx t)) = g (idx t)
    from fun _ _ ↦ rfl, hsingle, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hs_ne, one_smul]
section GeneralOSE
variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Nonempty n] [MeasurableSpace n]
  [DiscreteMeasurableSpace n]
/-- **Master oblivious subspace embedding theorem for bounded-coherence unitary SRFTs**
(Tropp 2011; Woodruff 2014): if `F.IsBoundedCoherenceUnitary c` (`1 ≤ c`), `Y` has dimension `≤ k`
(`1 ≤ k`), `0 < ε < 1`, `0 < δ < 1`, and
`48 * c * ε⁻¹ ^ 2 * (k + log (4 |n| / δ)) * log (8 k / δ) ≤ s`, then `srftFromUnitary F ω` is an
`ε`-subspace embedding for `Y` with strict probability `> 1 - δ`. -/
theorem probReal_srftFromUnitary_isSubspaceEmbedding {F : Matrix n n 𝕜} {c : ℝ}
    (hF : F.IsBoundedCoherenceUnitary c) (hc : 1 ≤ c) {Y : Submodule 𝕜 (EuclideanSpace 𝕜 n)}
    {k s : ℕ} (hk : 1 ≤ k) (hY : Module.finrank 𝕜 Y ≤ k) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hs : 48 * c * ε⁻¹ ^ 2 * ((k : ℝ) + Real.log (4 * (Fintype.card n : ℝ) / δ)) *
      Real.log (8 * (k : ℝ) / δ) ≤ (s : ℝ)) :
    1 - δ < (srftMeasure n s).real {ω | (srftFromUnitary F ω).IsSubspaceEmbedding Y ε} := by
  set d := Module.finrank 𝕜 Y; rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
  · have huniv : {ω : (Fin s → n) × (n → Bool) |
        (srftFromUnitary F ω).IsSubspaceEmbedding Y ε} = univ := by
      ext ω; simp [Submodule.finrank_eq_zero.mp hd0, isSubspaceEmbedding_iff, hε0.le, hε1]
    rw [huniv, probReal_univ]; linarith
  · have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
    obtain ⟨Q, hQ, hQ_range⟩ := exists_orth_range_eq Y
    set N : ℝ := (Fintype.card n : ℝ); set L₁ : ℝ := Real.log (4 * N / δ)
    set L₂ : ℝ := Real.log (8 * (k : ℝ) / δ); have hc_pos : 0 < c := zero_lt_one.trans_le hc
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have h1k : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    have hdk : (d : ℝ) ≤ k := Nat.cast_le.mpr hY
    have hn_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
    have h1n : 1 ≤ N := Nat.one_le_cast.mpr Fintype.card_pos
    have hL1_pos : 0 < L₁ := Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
    have hL2_pos : 0 < L₂ := Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
    have hs_pos_r : (0 : ℝ) < s := lt_of_lt_of_le (by positivity) hs
    have hs_pos : 0 < s := Nat.cast_pos.mp hs_pos_r
    set M : ℝ := 16 * c * ((k : ℝ) + L₁); have hM_pos : 0 < M := by positivity
    set μIdx := Measure.pi fun _ : Fin s ↦ Measure.uniformOfFinset (Finset.univ : Finset n)
    set μSig := rademacherPiMeasure n
    set E : Set ((Fin s → n) × (n → Bool)) := {ω | (srftFromUnitary F ω).IsSubspaceEmbedding Y ε}
    set B : Set (n → Bool) := {σ | ∃ i : n, 16 * c * ((Fintype.card (Fin d) : ℝ) + L₁) / N <
      leverageScore (F * rademacherDiag (𝕜 := 𝕜) σ * Q) i}
    have hB_prob : μSig.real B ≤ δ / 4 :=
      probReal_exists_leverageScore_mul_rademacherDiag_gt_le hF hc_pos hQ hδ0 hδ1.le
    have hslice_good (σ : n → Bool) (hσ : σ ∉ B) :
        μIdx.real {idx : Fin s → n | (idx, σ) ∉ E} ≤ δ / 4 := by
      set V : Matrix n (Fin d) 𝕜 := F * rademacherDiag (𝕜 := 𝕜) σ * Q
      have hV_orth : Vᴴ * V = 1 :=
        conjTranspose_mul_rademacherDiag_orthonormal hF.conjTranspose_mul_self σ hQ
      have hV_lev (i : n) : leverageScore V i ≤ M / N := by
        have hle_d : leverageScore V i ≤ 16 * c * ((d : ℝ) + L₁) / N := by
          by_contra hgt; exact hσ ⟨i, by simpa [Fintype.card_fin, V] using not_le.mp hgt⟩
        exact hle_d.trans (div_le_div_of_nonneg_right (by dsimp only [M]; nlinarith) hn_pos.le)
      set X : Fin s → (Fin s → n) → Matrix (Fin d) (Fin d) 𝕜 := fun t idx ↦
        (N / (s : ℝ)) • vecMulVec (star (V (idx t))) (V (idx t))
      have hX_ind : iIndepFun X μIdx :=
        (iIndepFun_pi (X := fun _ : Fin s ↦ (id : n → n)) (fun _ ↦ aemeasurable_id)).comp
          (fun _ i ↦ (N / (s : ℝ)) • vecMulVec (star (V i)) (V i)) (fun _ ↦ measurable_of_finite _)
      have hX_meas (t : Fin s) : AEMeasurable (X t) μIdx :=
        (measurable_of_finite (X t)).aemeasurable
      have hnn : ∀ t ∈ (Finset.univ : Finset (Fin s)), ∀ idx, 0 ≤ X t idx :=
        fun _ _ idx ↦ (unifRow_bounds hV_lev hs_pos (idx _)).1
      set R : ℝ := M / (s : ℝ); have hR : 0 < R := div_pos hM_pos hs_pos_r
      have hX_le (t : Fin s) : ∀ᵐ idx ∂μIdx, X t idx ≤ R • (1 : Matrix (Fin d) (Fin d) 𝕜) :=
        Filter.Eventually.of_forall fun idx ↦ (unifRow_bounds hV_lev hs_pos (idx t)).2
      have hmean : ∑ t : Fin s, ∫ idx, X t idx ∂μIdx = (1 : Matrix (Fin d) (Fin d) 𝕜) :=
        sum_integral_unifRow_eq_one hV_orth hs_pos
      have hup := probReal_maxEigenvalue_sum_ge_le_exp_div_three hX_ind hX_meas hR
        (s := Finset.univ) (μ_max := 1) (δ := ε) hnn (fun t _ ↦ hX_le t)
        (by rw [hmean, one_smul]) hε0.le hε1.le
      have hlo := probReal_minEigenvalue_sum_le_exp_div_three hX_ind hX_meas hR zero_le_one
        (s := Finset.univ) (μ_min := 1) (δ := ε) hnn (fun t _ ↦ hX_le t)
        (by rw [hmean, one_smul]) hε0.le hε1
      simp only [mul_one, Fintype.card_fin] at hup hlo
      have hcompl : {idx : Fin s → n | (idx, σ) ∉ E} ⊆
          {idx | 1 + ε ≤ (isHermitian_sum_of_nonneg hnn idx).maxEigenvalue} ∪
          {idx | (isHermitian_sum_of_nonneg hnn idx).minEigenvalue ≤ 1 - ε} := fun idx hidx ↦ by
        by_contra hnot; rw [mem_union, not_or] at hnot; apply hidx
        rw [mem_ofPred_eq, isSubspaceEmbedding_iff]; refine ⟨hε0.le, hε1, ?_⟩
        rw [← hQ_range]; rintro _ ⟨x, rfl⟩
        have hQx : ‖Q.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
          have h1 := Q.inner_toEuclideanLin_toEuclideanLin (1 : Matrix n n 𝕜) x
          simp only [Matrix.mul_one, toEuclideanLin, toLpLin_one, LinearMap.id_apply, hQ,
            inner_self_eq_norm_sq_to_K] at h1; exact_mod_cast h1
        have hSVx : ‖(srftFromUnitary F (idx, σ)).toEuclideanLin (Q.toEuclideanLin x)‖ ^ 2 =
            RCLike.re ⟪x, (∑ t : Fin s, X t idx).toEuclideanLin x⟫_𝕜 := by
          have hmul : (srftFromUnitary F (idx, σ)).toEuclideanLin (Q.toEuclideanLin x) =
              (uniformRowSketch (𝕜 := 𝕜) idx * V).toEuclideanLin x := by
            simp [srftFromUnitary_def, V, toEuclideanLin, toLpLin_mul_same, Matrix.mul_assoc]
          have h1 := (uniformRowSketch (𝕜 := 𝕜) idx * V).inner_toEuclideanLin_toEuclideanLin
            (1 : Matrix (Fin s) (Fin s) 𝕜) x
          rw [Matrix.mul_one, show (1 : Matrix (Fin s) (Fin s) 𝕜).toEuclideanLin = LinearMap.id by
            ext; simp [toEuclideanLin], LinearMap.id_apply,
            conjTranspose_uniformRowSketch_mul_self idx V, inner_self_eq_norm_sq_to_K,
            ← RCLike.ofReal_pow] at h1
          rw [hmul]; simpa only [RCLike.ofReal_re] using congrArg RCLike.re h1
        set hH := isHermitian_sum_of_nonneg hnn idx; rw [hQx, hSVx]
        exact ⟨(mul_le_mul_of_nonneg_right (not_le.mp hnot.2).le (sq_nonneg ‖x‖)).trans
            (hH.minEigenvalue_mul_norm_sq_le_re_inner x),
          (hH.re_inner_le_maxEigenvalue_mul_norm_sq x).trans
            (mul_le_mul_of_nonneg_right (not_le.mp hnot.1).le (sq_nonneg ‖x‖))⟩
      have hlog_le : L₂ ≤ ε ^ 2 / (3 * R) := by
        have hm := mul_le_mul_of_nonneg_right hs
          (div_nonneg (sq_nonneg ε) (by positivity : 0 ≤ 3 * M))
        have hne : (k : ℝ) + L₁ ≠ 0 := by positivity
        have hlhs : 48 * c * ε⁻¹ ^ 2 * ((k : ℝ) + L₁) * L₂ * (ε ^ 2 / (3 * M)) = L₂ := by
          simp only [M]; field_simp [hε0.ne', hc_pos.ne', hne]; ring
        have hrhs : (s : ℝ) * (ε ^ 2 / (3 * M)) = ε ^ 2 / (3 * R) := by
          simp only [R]; field_simp [hs_pos_r.ne', hM_pos.ne']
        rwa [hlhs, hrhs] at hm
      have hexp : Real.exp (-ε ^ 2 / (3 * R)) ≤ δ / (8 * (k : ℝ)) := by
        rw [show -ε ^ 2 / (3 * R) = -(ε ^ 2 / (3 * R)) by ring]
        exact (Real.exp_le_exp.mpr (neg_le_neg hlog_le)).trans_eq
          (by rw [Real.exp_neg]; dsimp only [L₂]; rw [Real.exp_log (by positivity), inv_div])
      have htail : (d : ℝ) * Real.exp (-ε ^ 2 / (3 * R)) ≤ δ / 8 :=
        (mul_le_mul hdk hexp (Real.exp_nonneg _) hk_pos.le).trans_eq (by field_simp [hk_pos.ne'])
      exact (measureReal_mono hcompl).trans (((measureReal_union_le _ _).trans
        (add_le_add hup hlo)).trans ((add_le_add htail htail).trans_eq (by ring)))
    have hprod_compl : (srftMeasure n s).real Eᶜ ≤ δ / 2 := by
      classical
      have hind_eq : (srftMeasure n s).real Eᶜ =
          ∫ σ, μIdx.real {idx : Fin s → n | (idx, σ) ∉ E} ∂μSig := by
        rw [← integral_indicator_one MeasurableSet.of_discrete, srftMeasure_def,
          integral_prod_symm _ Integrable.of_finite]
        refine integral_congr_ae (Filter.Eventually.of_forall fun σ ↦ ?_)
        have hsec : (fun idx : Fin s → n ↦ Eᶜ.indicator
            (1 : ((Fin s → n) × (n → Bool)) → ℝ) (idx, σ)) =
            ({idx : Fin s → n | (idx, σ) ∉ E}).indicator (1 : (Fin s → n) → ℝ) := by
          ext idx; simp [indicator]
        dsimp only; rw [hsec, integral_indicator_one MeasurableSet.of_discrete]
      rw [hind_eq]; let indB := B.indicator (1 : (n → Bool) → ℝ)
      have hg_le (σ : n → Bool) :
          μIdx.real {idx : Fin s → n | (idx, σ) ∉ E} ≤ indB σ + δ / 4 := by
        by_cases hσ : σ ∈ B
        · have h1 : μIdx.real {idx : Fin s → n | (idx, σ) ∉ E} ≤ 1 := measureReal_le_one
          simp only [indB, indicator_of_mem hσ, Pi.one_apply]; linarith
        · have h2 := hslice_good σ hσ; simp only [indB, indicator_of_notMem hσ]; linarith
      calc ∫ σ, μIdx.real {idx : Fin s → n | (idx, σ) ∉ E} ∂μSig
          ≤ ∫ σ, (indB σ + δ / 4) ∂μSig :=
            integral_mono Integrable.of_finite Integrable.of_finite hg_le
        _ = (∫ σ, indB σ ∂μSig) + ∫ _σ, (δ / 4 : ℝ) ∂μSig :=
            integral_add Integrable.of_finite Integrable.of_finite
        _ = μSig.real B + δ / 4 := by
            simp only [indB]; rw [integral_indicator_one MeasurableSet.of_discrete, integral_const,
              smul_eq_mul, probReal_univ, one_mul]
        _ ≤ δ / 2 := by linarith
    have hprob_compl_eq : (srftMeasure n s).real Eᶜ = 1 - (srftMeasure n s).real E := by
      rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ]
    linarith

/-- **Matrix column-space oblivious subspace embedding corollary** for arbitrary
`U : Matrix n (Fin k) 𝕜` (`1 ≤ k`, no full-rank assumption required). -/
theorem probReal_srftFromUnitary_isSubspaceEmbedding_range {F : Matrix n n 𝕜} {c : ℝ}
    (hF : F.IsBoundedCoherenceUnitary c) (hc : 1 ≤ c) {k s : ℕ} (hk : 1 ≤ k)
    (U : Matrix n (Fin k) 𝕜) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hs : 48 * c * ε⁻¹ ^ 2 * ((k : ℝ) + Real.log (4 * (Fintype.card n : ℝ) / δ)) *
      Real.log (8 * (k : ℝ) / δ) ≤ (s : ℝ)) :
    1 - δ < (srftMeasure n s).real
      {ω | (srftFromUnitary F ω).IsSubspaceEmbedding (LinearMap.range U.toEuclideanLin) ε} :=
  probReal_srftFromUnitary_isSubspaceEmbedding hF hc hk
    (U.toEuclideanLin.finrank_range_le.trans_eq (by simp [finrank_euclideanSpace]))
    hε0 hε1 hδ0 hδ1 hs
end GeneralOSE
private lemma poly_delta_bound {p k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k) {C ε δ γ : ℝ} (hC : 0 ≤ C)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hγ : 0 < γ) (hδ_poly : (p : ℝ) ^ (-γ) ≤ δ) :
    C * ε⁻¹ ^ 2 * ((k : ℝ) + Real.log (4 * (p : ℝ) / δ)) * Real.log (8 * (k : ℝ) / δ) ≤
      C * (γ + 3) * ε⁻¹ ^ 2 * ((k : ℝ) + Real.log (p : ℝ)) * Real.log (8 * (k : ℝ) / δ) := by
  have hp2 : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hp; have hp_pos : (0 : ℝ) < p := by linarith
  have h4 : (4 : ℝ) ≤ (p : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith
  have hd_inv : δ⁻¹ ≤ (p : ℝ) ^ γ :=
    (inv_anti₀ (Real.rpow_pos_of_pos hp_pos (-γ)) hδ_poly).trans_eq
      (by rw [Real.rpow_neg hp_pos.le, inv_inv])
  have hquot : 4 * (p : ℝ) / δ ≤ (p : ℝ) ^ (γ + 3) := by
    rw [div_eq_mul_inv]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right h4 hp_pos.le) hd_inv
      (inv_nonneg.mpr hδ0.le) (by positivity)).trans_eq
      (by rw [← Real.rpow_add_one hp_pos.ne' 2, ← Real.rpow_add hp_pos]; congr 1; ring)
  have hlog : Real.log (4 * (p : ℝ) / δ) ≤ (γ + 3) * Real.log (p : ℝ) :=
    (Real.log_le_log (by positivity) hquot).trans_eq (Real.log_rpow hp_pos _)
  have hterm1 :
      (k : ℝ) + Real.log (4 * (p : ℝ) / δ) ≤ (γ + 3) * ((k : ℝ) + Real.log (p : ℝ)) := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; nlinarith
  have hlog2_nn : 0 ≤ Real.log (8 * (k : ℝ) / δ) := Real.log_nonneg (by
    rw [le_div_iff₀ hδ0]; have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk; linarith)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hterm1 (by positivity))
    hlog2_nn).trans_eq (by ring)
section FHCorollaries
variable {p k s : ℕ} [NeZero p]
/-- **Real discrete Hartley SRFT oblivious subspace embedding theorem** (`c = 2`, constant `96`). -/
theorem probReal_realSRFT_isSubspaceEmbedding {Y : Submodule ℝ (EuclideanSpace ℝ (Fin p))}
    (hk : 1 ≤ k) (hY : Module.finrank ℝ Y ≤ k) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hs : 96 * ε⁻¹ ^ 2 * ((k : ℝ) + Real.log (4 * (p : ℝ) / δ)) *
      Real.log (8 * (k : ℝ) / δ) ≤ (s : ℝ)) :
    1 - δ < (srftMeasure (Fin p) s).real {ω | (realSRFT p s ω).IsSubspaceEmbedding Y ε} := by
  simpa only [realSRFT_def] using
    probReal_srftFromUnitary_isSubspaceEmbedding (isBoundedCoherenceUnitary_hartleyMatrix p)
      (by norm_num) hk hY hε0 hε1 hδ0 hδ1
      (by simpa only [Fintype.card_fin] using (by linarith : 48 * (2 : ℝ) * ε⁻¹ ^ 2 *
        ((k : ℝ) + Real.log (4 * (p : ℝ) / δ)) * Real.log (8 * (k : ℝ) / δ) ≤ (s : ℝ)))

/-- **Real discrete Hartley SRFT column-space corollary** for any `U : Matrix (Fin p) (Fin k) ℝ`. -/
theorem probReal_realSRFT_isSubspaceEmbedding_range (hk : 1 ≤ k) (U : Matrix (Fin p) (Fin k) ℝ)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hs : 96 * ε⁻¹ ^ 2 * ((k : ℝ) + Real.log (4 * (p : ℝ) / δ)) * Real.log (8 * (k : ℝ) / δ) ≤
      (s : ℝ)) :
    1 - δ < (srftMeasure (Fin p) s).real
      {ω | (realSRFT p s ω).IsSubspaceEmbedding (LinearMap.range U.toEuclideanLin) ε} :=
  probReal_realSRFT_isSubspaceEmbedding hk
    (U.toEuclideanLin.finrank_range_le.trans_eq (by simp [finrank_euclideanSpace]))
    hε0 hε1 hδ0 hδ1 hs

/-- **Complex unitary DFT SRFT oblivious subspace embedding theorem** (`c = 1`, constant `48`). -/
theorem probReal_complexSRFT_isSubspaceEmbedding {Y : Submodule ℂ (EuclideanSpace ℂ (Fin p))}
    (hk : 1 ≤ k) (hY : Module.finrank ℂ Y ≤ k) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hs : 48 * ε⁻¹ ^ 2 * ((k : ℝ) + Real.log (4 * (p : ℝ) / δ)) *
      Real.log (8 * (k : ℝ) / δ) ≤ (s : ℝ)) :
    1 - δ < (srftMeasure (Fin p) s).real {ω | (complexSRFT p s ω).IsSubspaceEmbedding Y ε} := by
  simpa only [complexSRFT_def] using
    probReal_srftFromUnitary_isSubspaceEmbedding (isBoundedCoherenceUnitary_dftMatrix p)
      le_rfl hk hY hε0 hε1 hδ0 hδ1 (by simpa only [Fintype.card_fin, mul_one] using hs)

/-- **Complex unitary DFT SRFT column-space corollary** for any `U : Matrix (Fin p) (Fin k) ℂ`. -/
theorem probReal_complexSRFT_isSubspaceEmbedding_range (hk : 1 ≤ k) (U : Matrix (Fin p) (Fin k) ℂ)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hs : 48 * ε⁻¹ ^ 2 * ((k : ℝ) + Real.log (4 * (p : ℝ) / δ)) * Real.log (8 * (k : ℝ) / δ) ≤
      (s : ℝ)) :
    1 - δ < (srftMeasure (Fin p) s).real
      {ω | (complexSRFT p s ω).IsSubspaceEmbedding (LinearMap.range U.toEuclideanLin) ε} :=
  probReal_complexSRFT_isSubspaceEmbedding hk
    (U.toEuclideanLin.finrank_range_le.trans_eq (by simp [finrank_euclideanSpace]))
    hε0 hε1 hδ0 hδ1 hs

/-- **Polynomial-`δ` sample-complexity corollary for real Hartley SRFTs** (Woodruff 2014): when
`2 ≤ p`, `0 < γ`, and `p ^ (-γ) ≤ δ < 1` (`0 < δ`), sample size
`96 * (γ + 3) * ε⁻¹ ^ 2 * (k + log p) * log (8 k / δ) ≤ s` suffices. -/
theorem probReal_realSRFT_isSubspaceEmbedding_of_poly_delta (hp : 2 ≤ p)
    {Y : Submodule ℝ (EuclideanSpace ℝ (Fin p))} (hk : 1 ≤ k) (hY : Module.finrank ℝ Y ≤ k)
    {ε δ γ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hγ : 0 < γ)
    (hδ_poly : (p : ℝ) ^ (-γ) ≤ δ) (hs : 96 * (γ + 3) * ε⁻¹ ^ 2 * ((k : ℝ) + Real.log (p : ℝ)) *
      Real.log (8 * (k : ℝ) / δ) ≤ (s : ℝ)) :
    1 - δ < (srftMeasure (Fin p) s).real {ω | (realSRFT p s ω).IsSubspaceEmbedding Y ε} :=
  probReal_realSRFT_isSubspaceEmbedding hk hY hε0 hε1 hδ0 hδ1
    ((poly_delta_bound hp hk (by norm_num) hδ0 hδ1 hγ hδ_poly).trans hs)

/-- **Polynomial-`δ` sample-complexity corollary for complex DFT SRFTs** (Woodruff 2014): when
`2 ≤ p`, `0 < γ`, and `p ^ (-γ) ≤ δ < 1` (`0 < δ`), sample size
`48 * (γ + 3) * ε⁻¹ ^ 2 * (k + log p) * log (8 k / δ) ≤ s` suffices. -/
theorem probReal_complexSRFT_isSubspaceEmbedding_of_poly_delta (hp : 2 ≤ p)
    {Y : Submodule ℂ (EuclideanSpace ℂ (Fin p))} (hk : 1 ≤ k) (hY : Module.finrank ℂ Y ≤ k)
    {ε δ γ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hγ : 0 < γ)
    (hδ_poly : (p : ℝ) ^ (-γ) ≤ δ) (hs : 48 * (γ + 3) * ε⁻¹ ^ 2 * ((k : ℝ) + Real.log (p : ℝ)) *
      Real.log (8 * (k : ℝ) / δ) ≤ (s : ℝ)) :
    1 - δ < (srftMeasure (Fin p) s).real {ω | (complexSRFT p s ω).IsSubspaceEmbedding Y ε} :=
  probReal_complexSRFT_isSubspaceEmbedding hk hY hε0 hε1 hδ0 hδ1
    ((poly_delta_bound hp hk (by norm_num) hδ0 hδ1 hγ hδ_poly).trans hs)
end FHCorollaries
end ObliviousSubspaceEmbedding
/-! ### 5. Dimension-`2` witnesses and rank-deficiency sharpness -/
section Witnesses
/-- Concrete `p = 2` evaluation and bounded-coherence verification for `Matrix.hartleyMatrix 2`
and `Matrix.dftMatrix 2`. -/
theorem hartleyMatrix_two_and_dftMatrix_two_witness :
    hartleyMatrix 2 0 0 = (Real.sqrt 2)⁻¹ ∧ hartleyMatrix 2 0 1 = (Real.sqrt 2)⁻¹ ∧
      hartleyMatrix 2 1 0 = (Real.sqrt 2)⁻¹ ∧ hartleyMatrix 2 1 1 = -(Real.sqrt 2)⁻¹ ∧
      dftMatrix 2 0 0 = (Real.sqrt 2 : ℂ)⁻¹ ∧ dftMatrix 2 1 1 = -(Real.sqrt 2 : ℂ)⁻¹ ∧
      (hartleyMatrix 2).IsBoundedCoherenceUnitary 2 ∧
      (dftMatrix 2).IsBoundedCoherenceUnitary 1 := by
  refine ⟨by simp [hartleyMatrix_apply], by simp [hartleyMatrix_apply],
    by simp [hartleyMatrix_apply], ?_, by simp [dftMatrix_apply], ?_,
    isBoundedCoherenceUnitary_hartleyMatrix 2, isBoundedCoherenceUnitary_dftMatrix 2⟩
  · rw [hartleyMatrix_apply]
    simp only [Fin.isValue, Fin.val_one, Nat.cast_one, Nat.cast_ofNat, mul_one,
      mul_div_cancel_left₀ _ (two_ne_zero' ℝ), Real.cos_pi, Real.sin_pi, add_zero, mul_neg_one]
  · rw [dftMatrix_apply]
    simp only [Fin.isValue, Fin.val_one, Nat.cast_one, Nat.cast_ofNat, mul_one]
    rw [show -2 * ↑Real.pi * Complex.I / (2 : ℂ) = -(↑Real.pi * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one, mul_neg_one]

/-- Positive intended-domain non-vacuity witness on `Fin 2` for
`Matrix.probReal_realSRFT_isSubspaceEmbedding` (`Y = ⊤`, `k = 2`, `ε = 1 / 2`, `δ = 1 / 2`). -/
theorem exists_realSRFT_isSubspaceEmbedding_witness_fin_two :
    ∃ s : ℕ, 0 < s ∧ 1 / 2 < (srftMeasure (Fin 2) s).real
        {ω | (realSRFT 2 s ω).IsSubspaceEmbedding ⊤ (1 / 2)} ∧
      ∃ ω : (Fin s → Fin 2) × (Fin 2 → Bool),
        (realSRFT 2 s ω).IsSubspaceEmbedding ⊤ (1 / 2) := by
  set B : ℝ := 96 * (1 / 2 : ℝ)⁻¹ ^ 2 * ((2 : ℝ) + Real.log (4 * (2 : ℝ) / (1 / 2))) *
    Real.log (8 * (2 : ℝ) / (1 / 2)); set s : ℕ := Nat.ceil B
  have hlog16 : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have hlog32 : 0 < Real.log 32 := Real.log_pos (by norm_num)
  have hB_pos : 0 < B := by
    dsimp only [B]
    rw [show 4 * (2 : ℝ) / (1 / 2) = 16 by norm_num, show 8 * (2 : ℝ) / (1 / 2) = 32 by norm_num]
    positivity
  have hrank : Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) ≤ 2 := by
    simp [finrank_euclideanSpace]
  have hprob : 1 - (1 / 2 : ℝ) < (srftMeasure (Fin 2) s).real
      {ω | (realSRFT 2 s ω).IsSubspaceEmbedding ⊤ (1 / 2)} :=
    probReal_realSRFT_isSubspaceEmbedding (by omega) hrank (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (Nat.le_ceil B)
  have hprob' : 1 / 2 < (srftMeasure (Fin 2) s).real
      {ω | (realSRFT 2 s ω).IsSubspaceEmbedding ⊤ (1 / 2)} := by linarith
  refine ⟨s, Nat.ceil_pos.mpr hB_pos, hprob', ?_⟩; by_contra hempty; push Not at hempty
  have hset : {ω | (realSRFT 2 s ω).IsSubspaceEmbedding ⊤ (1 / 2)} = ∅ :=
    eq_empty_iff_forall_notMem.mpr hempty
  rw [hset, measureReal_empty] at hprob'; linarith

/-- **Dimension-deficit sharpness**: if `s < Fintype.card n`, no `s × |n|` matrix `Θ` can be an
`ε`-subspace embedding for `⊤ : Submodule 𝕜 (EuclideanSpace 𝕜 n)` for any `ε : ℝ`. -/
theorem not_isSubspaceEmbedding_top_of_lt_card {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {s : ℕ} (hs : s < Fintype.card n) (Θ : Matrix (Fin s) n 𝕜) (ε : ℝ) :
    ¬ Θ.IsSubspaceEmbedding ⊤ ε := by
  intro hΘ
  have hle := LinearMap.finrank_le_finrank_of_injective fun x y hxy ↦
    hΘ.injOn Submodule.mem_top Submodule.mem_top hxy
  simp only [finrank_euclideanSpace, Fintype.card_fin] at hle; omega

/-- Negative `Fin 2` witness: when `s = 1 < 2`, `realSRFT 2 1 ω` fails to embed `⊤` for every draw
`ω` and every `ε : ℝ`, so the subspace-embedding event has `srftMeasure (Fin 2) 1` probability `0`.
-/
theorem srftMeasure_realSRFT_isSubspaceEmbedding_top_fin_two_one_eq_zero (ε : ℝ) :
    (∀ ω : (Fin 1 → Fin 2) × (Fin 2 → Bool), ¬ (realSRFT 2 1 ω).IsSubspaceEmbedding ⊤ ε) ∧
      (srftMeasure (Fin 2) 1).real {ω | (realSRFT 2 1 ω).IsSubspaceEmbedding ⊤ ε} = 0 := by
  have hall : ∀ ω, ¬ (realSRFT 2 1 ω).IsSubspaceEmbedding ⊤ ε := fun ω ↦
    not_isSubspaceEmbedding_top_of_lt_card (by simp) (realSRFT 2 1 ω) ε
  have hemp : {ω : (Fin 1 → Fin 2) × (Fin 2 → Bool) |
      (realSRFT 2 1 ω).IsSubspaceEmbedding ⊤ ε} = ∅ := eq_empty_iff_forall_notMem.mpr hall
  exact ⟨hall, by rw [hemp, measureReal_empty]⟩
end Witnesses
end Matrix
