module

public import PaperLib.Analysis.Matrix.SchattenDuhamel
public import PaperLib.Analysis.Matrix.SchattenNorm

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Schatten `p`-Norm Product Inequalities, Trace Duality, and Kronecker Scaling

Finite-dimensional matrix Schatten `p`-norm product bounds, Schatten–Hölder trace duality,
exponent doubling and continuity, and Kronecker identity scaling over `RCLike` fields `𝕜`
(`ℝ` or `ℂ`), proved under standard Lean axioms.

## Main declarations

- `Matrix.schattenNorm_mul_le_min`, `Matrix.schattenNorm_mul_conjTranspose_le_min`:
  two-factor and three-factor Schatten `p`-norm bounds against the Euclidean operator norm.
- `Matrix.schattenNorm_mul_le_of_inv_add_inv`, `Matrix.schattenNorm_one_mul_le`,
  `Matrix.norm_trace_mul_le_schattenNorm`, `Matrix.abs_re_trace_mul_le_schattenNorm`,
  `Matrix.schattenNorm_le_of_posSemidef_le`:
  Schatten–Hölder product and trace duality, and Loewner monotonicity.
- `Matrix.cfc_diagonal_ofReal`, `Matrix.schattenNorm_two_mul_sq_eq_conjTranspose_mul`,
  `Matrix.schattenNorm_two_mul_sq_eq_mul_conjTranspose`,
  `Matrix.continuousOn_schattenNorm`, `Matrix.schattenNorm_kronecker_one`:
  diagonal functional calculus, exponent doubling, continuity on `(0, ∞)`, and Kronecker scaling
  `‖Z ⊗ Iₙ‖_q = |n|^(1/q) ‖Z‖_q`.

## References

* Jakub Czartowski, Adam Sawicki, Karol Życzkowski, *Approximate pushforward designs and image
  bounds on approximations*, arXiv:2512.01858 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped BigOperators ENNReal Kronecker Matrix.Norms.L2Operator InnerProductSpace
open scoped ComplexOrder MatrixOrder

namespace Matrix

section ProductBounds

variable {𝕜 m n k : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
  [Fintype k] [DecidableEq k]

/-- Two-sided operator-norm comparison for a matrix product: for `1 ≤ p`,
`‖A * B‖_p ≤ min (‖A‖_p * ‖B‖) (‖A‖ * ‖B‖_p)`. -/
theorem schattenNorm_mul_le_min {p : ℝ} (hp : 1 ≤ p)
    (A : Matrix m n 𝕜) (B : Matrix n k 𝕜) :
    schattenNorm p (A * B) ≤ min (schattenNorm p A * ‖B‖) (‖A‖ * schattenNorm p B) :=
  le_min (schattenNorm_mul_le_mul_l2_opNorm (zero_lt_one.trans_le hp) A B)
    (schattenNorm_mul_le_l2_opNorm_mul (zero_lt_one.trans_le hp) A B)

/-- Three-operator congruence bound: for `1 ≤ p`,
`‖A * B * Aᴴ‖_p ≤ min (‖A‖_p * ‖A‖ * ‖B‖) (‖B‖_p * ‖A‖ ^ 2)`. -/
theorem schattenNorm_mul_conjTranspose_le_min [DecidableEq m] {p : ℝ} (hp : 1 ≤ p)
    (A : Matrix m n 𝕜) (B : Matrix n n 𝕜) :
    schattenNorm p (A * B * Aᴴ) ≤
      min (schattenNorm p A * ‖A‖ * ‖B‖) (schattenNorm p B * ‖A‖ ^ 2) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine le_min ?_ ?_
  · calc schattenNorm p (A * B * Aᴴ)
        ≤ schattenNorm p (A * B) * ‖Aᴴ‖ :=
          schattenNorm_mul_le_mul_l2_opNorm hp0 (A * B) Aᴴ
      _ ≤ (schattenNorm p A * ‖B‖) * ‖A‖ := by
          rw [l2_opNorm_conjTranspose]
          exact mul_le_mul_of_nonneg_right
            (schattenNorm_mul_le_mul_l2_opNorm hp0 A B) (norm_nonneg A)
      _ = schattenNorm p A * ‖A‖ * ‖B‖ := by ring
  · calc schattenNorm p (A * B * Aᴴ)
        = schattenNorm p (A * (B * Aᴴ)) := by rw [Matrix.mul_assoc]
      _ ≤ ‖A‖ * schattenNorm p (B * Aᴴ) :=
          schattenNorm_mul_le_l2_opNorm_mul hp0 A (B * Aᴴ)
      _ ≤ ‖A‖ * (schattenNorm p B * ‖Aᴴ‖) :=
          mul_le_mul_of_nonneg_left
            (schattenNorm_mul_le_mul_l2_opNorm hp0 B Aᴴ) (norm_nonneg A)
      _ = schattenNorm p B * ‖A‖ ^ 2 := by
          rw [l2_opNorm_conjTranspose]; ring

end ProductBounds

section TraceDuality

variable {𝕜 m n k : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
  [Fintype k] [DecidableEq k]

/-- **Schatten–Hölder product inequality:** for `1 ≤ p, q, r` with
`1 / p + 1 / q = 1 / r`, `‖A * B‖_r ≤ ‖A‖_p * ‖B‖_q`. -/
theorem schattenNorm_mul_le_of_inv_add_inv {p q r : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hr : 1 ≤ r) (hpqr : 1 / p + 1 / q = 1 / r) (A : Matrix m n 𝕜) (B : Matrix n k 𝕜) :
    schattenNorm r (A * B) ≤ schattenNorm p A * schattenNorm q B :=
  schattenNorm_mul_le (zero_lt_one.trans_le hp) (zero_lt_one.trans_le hq)
    (zero_lt_one.trans_le hr) hpqr.symm A B

/-- **Schatten–Hölder nuclear norm bound for matrix products:** for `1 ≤ p, q` with
`1 / p + 1 / q = 1`, `‖A * B‖₁ ≤ ‖A‖_p * ‖B‖_q`. -/
theorem schattenNorm_one_mul_le {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hpq : 1 / p + 1 / q = 1) (A : Matrix m n 𝕜) (B : Matrix n k 𝕜) :
    schattenNorm 1 (A * B) ≤ schattenNorm p A * schattenNorm q B :=
  schattenNorm_mul_le_of_inv_add_inv hp hq le_rfl (by simpa using hpq) A B

/-- **Schatten–Hölder trace duality:** for `1 ≤ p, q` with `1 / p + 1 / q = 1`,
`‖(A * B).trace‖ ≤ ‖A‖_p * ‖B‖_q`. -/
theorem norm_trace_mul_le_schattenNorm [DecidableEq m] {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hpq : 1 / p + 1 / q = 1) (A : Matrix m n 𝕜) (B : Matrix n m 𝕜) :
    ‖(A * B).trace‖ ≤ schattenNorm p A * schattenNorm q B :=
  (norm_trace_le_schattenNorm_one (A * B)).trans (schattenNorm_one_mul_le hp hq hpq A B)

/-- Real-part trace duality: for `1 ≤ p, q` with `1 / p + 1 / q = 1`,
`|RCLike.re (A * B).trace| ≤ ‖A‖_p * ‖B‖_q`. -/
theorem abs_re_trace_mul_le_schattenNorm [DecidableEq m] {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hpq : 1 / p + 1 / q = 1) (A : Matrix m n 𝕜) (B : Matrix n m 𝕜) :
    |RCLike.re (A * B).trace| ≤ schattenNorm p A * schattenNorm q B :=
  (RCLike.abs_re_le_norm _).trans (norm_trace_mul_le_schattenNorm hp hq hpq A B)

/-- Loewner-order monotonicity of `Matrix.schattenNorm` on positive semidefinite matrices for
`r > 0`. -/
theorem schattenNorm_le_of_posSemidef_le [DecidableEq m] {r : ℝ} (hr : 0 < r)
    {A B : Matrix m m 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hAB : ∀ x : EuclideanSpace 𝕜 m,
      RCLike.re ⟪A.toEuclideanLin x, x⟫_𝕜 ≤ RCLike.re ⟪B.toEuclideanLin x, x⟫_𝕜) :
    schattenNorm r A ≤ schattenNorm r B := by
  have hsing (k : Fin (Fintype.card m)) :
      A.toEuclideanLin.singularValues k ≤ B.toEuclideanLin.singularValues k := by
    have hAs := isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
    have hBs := isSymmetric_toEuclideanLin_iff.mpr hB.isHermitian
    obtain ⟨M₀, hM₀, hM₀_low⟩ :=
      hAs.exists_submodule_forall_unit_eigenvalue_le_re_inner finrank_euclideanSpace k
    obtain ⟨x, hxM, hx1, hxB⟩ :=
      hBs.exists_unit_vector_re_inner_le_eigenvalue finrank_euclideanSpace k M₀ hM₀
    rw [singularValues_toEuclideanLin_of_posSemidef hA k,
      singularValues_toEuclideanLin_of_posSemidef hB k]
    exact (hM₀_low x hxM hx1).trans ((hAB x).trans hxB)
  rw [schattenNorm_def, schattenNorm_def]
  refine Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (A.toEuclideanLin.singularValues_nonneg i) r)
    (Finset.sum_le_sum fun i _ ↦
      Real.rpow_le_rpow (A.toEuclideanLin.singularValues_nonneg i) (hsing i) hr.le)
    (one_div_pos.mpr hr).le

end TraceDuality

section DiagonalCFC

variable {𝕜 k : Type*} [RCLike 𝕜] [Fintype k] [DecidableEq k]

/-- Functional calculus of a real diagonal matrix over `RCLike 𝕜`. -/
theorem cfc_diagonal_ofReal (d : k → ℝ) (f : ℝ → ℝ) :
    cfc f (diagonal (RCLike.ofReal ∘ d) : Matrix k k 𝕜) =
      diagonal (RCLike.ofReal ∘ fun i ↦ f (d i)) := by
  refine toEuclideanLin.injective ((EuclideanSpace.basisFun k 𝕜).toBasis.ext fun i ↦ ?_)
  have heig : toEuclideanLin (diagonal (RCLike.ofReal ∘ d) : Matrix k k 𝕜)
      (EuclideanSpace.basisFun k 𝕜 i) = (d i : 𝕜) • EuclideanSpace.basisFun k 𝕜 i := by
    ext j
    simp only [toLpLin_apply, mulVec_diagonal, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.basisFun_apply, PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Function.comp_apply]
    by_cases hji : j = i <;> simp [hji]
  have hD : Matrix.IsHermitian (diagonal (RCLike.ofReal ∘ d) : Matrix k k 𝕜) := by
    rw [Matrix.IsHermitian, diagonal_conjTranspose]
    ext a b; by_cases hab : a = b <;> simp [hab]
  have hcfc := Matrix.IsHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul hD f heig
  simp only [OrthonormalBasis.coe_toBasis]
  rw [hcfc]
  ext j
  simp only [toLpLin_apply, mulVec_diagonal, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.basisFun_apply, PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Function.comp_apply]
  by_cases hji : j = i <;> simp [hji]

private lemma schattenNorm_diagonal_ofReal (q : ℝ) (v : k → ℝ) (hv : ∀ i, 0 ≤ v i) :
    schattenNorm q (diagonal (RCLike.ofReal ∘ v) : Matrix k k 𝕜) =
      (∑ i : k, v i ^ q) ^ (1 / q) := by
  have hpsd : (diagonal (RCLike.ofReal ∘ v) : Matrix k k 𝕜).PosSemidef :=
    PosSemidef.diagonal fun i ↦ by simp [hv i]
  rw [schattenNorm_eq_re_trace_rpow, abs_of_posSemidef hpsd,
    CFC.rpow_eq_cfc_real hpsd.nonneg, cfc_diagonal_ofReal v fun x : ℝ ↦ x ^ q,
    trace_diagonal, map_sum]
  simp

end DiagonalCFC

section DoublingContinuityKronecker

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- Exponent doubling for conjugate-transpose products: `‖A‖_{2r}^2 = ‖Aᴴ * A‖_r` for `r > 0`. -/
theorem schattenNorm_two_mul_sq_eq_conjTranspose_mul {r : ℝ} (hr : 0 < r) (A : Matrix m n 𝕜) :
    schattenNorm (2 * r) A ^ 2 = schattenNorm r (Aᴴ * A) := by
  have hsing (k : Fin (Fintype.card n)) :
      (Aᴴ * A).toEuclideanLin.singularValues k = A.toEuclideanLin.singularValues k ^ 2 := by
    have hT := isSymmetric_toEuclideanLin_iff.mpr (posSemidef_conjTranspose_mul_self A).isHermitian
    let b := hT.eigenvectorBasis finrank_euclideanSpace
    have hb (i : Fin (Fintype.card n)) :
        (LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin) (b i) =
          ((hT.eigenvalues finrank_euclideanSpace i : ℝ) : 𝕜) • b i := by
      have hcomp :
          LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin = (Aᴴ * A).toEuclideanLin := by
        apply LinearMap.ext; intro x
        apply ext_inner_left 𝕜; intro y
        rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
        change ⟪WithLp.toLp 2 (A *ᵥ y.ofLp), WithLp.toLp 2 (A *ᵥ x.ofLp)⟫_𝕜 =
          ⟪y, WithLp.toLp 2 ((Aᴴ * A) *ᵥ x.ofLp)⟫_𝕜
        simp only [PiLp.inner_apply, RCLike.inner_apply', conjTranspose_apply, Matrix.mul_apply,
          mulVec, dotProduct, map_sum, map_mul, RCLike.star_def]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        ring
      rw [hcomp]
      exact hT.apply_eigenvectorBasis finrank_euclideanSpace i
    have hanti : Antitone (hT.eigenvalues finrank_euclideanSpace) :=
      hT.eigenvalues_antitone finrank_euclideanSpace
    have hsq := A.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis b hanti hb k
    rw [singularValues_toEuclideanLin_of_posSemidef (posSemidef_conjTranspose_mul_self A) k]
    exact hsq.symm
  rw [schattenNorm_def, schattenNorm_def]
  have hsum :
      ∑ i : Fin (Fintype.card n), ((Aᴴ * A).toEuclideanLin.singularValues i) ^ r =
        ∑ i : Fin (Fintype.card n), (A.toEuclideanLin.singularValues i) ^ (2 * r) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsing i, ← Real.rpow_natCast, ← Real.rpow_mul (A.toEuclideanLin.singularValues_nonneg i),
      Nat.cast_ofNat, mul_comm]
  have hnonneg :
      0 ≤ ∑ i : Fin (Fintype.card n), (A.toEuclideanLin.singularValues i) ^ (2 * r) :=
    Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (A.toEuclideanLin.singularValues_nonneg _) (2 * r)
  rw [hsum, ← Real.rpow_natCast (_ ^ (1 / (2 * r))), ← Real.rpow_mul hnonneg, Nat.cast_ofNat]
  congr 1
  field_simp [hr.ne']

/-- Exponent doubling for left-product Gram matrices: `‖A‖_{2r}^2 = ‖A * Aᴴ‖_r` for `r > 0`. -/
theorem schattenNorm_two_mul_sq_eq_mul_conjTranspose [DecidableEq m] {r : ℝ} (hr : 0 < r)
    (A : Matrix m n 𝕜) :
    schattenNorm (2 * r) A ^ 2 = schattenNorm r (A * Aᴴ) := by
  have h2r : 0 < 2 * r := by positivity
  calc schattenNorm (2 * r) A ^ 2
      = schattenNorm (2 * r) Aᴴ ^ 2 := by rw [schattenNorm_conjTranspose h2r A]
    _ = schattenNorm r ((Aᴴ)ᴴ * Aᴴ) :=
        schattenNorm_two_mul_sq_eq_conjTranspose_mul hr Aᴴ
    _ = schattenNorm r (A * Aᴴ) := by rw [conjTranspose_conjTranspose]

/-- Continuity of `p ↦ schattenNorm p A` on `(0, ∞)`. -/
theorem continuousOn_schattenNorm (A : Matrix m n 𝕜) :
    ContinuousOn (fun p : ℝ ↦ schattenNorm p A) (Set.Ioi 0) := by
  have hsum : ContinuousOn
      (fun p : ℝ ↦ ∑ i : Fin (Fintype.card n), (A.toEuclideanLin.singularValues i) ^ p)
      (Set.Ioi 0) := by
    classical
    induction (Finset.univ : Finset (Fin (Fintype.card n))) using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      refine ContinuousOn.add ?_ ih
      rcases eq_or_lt_of_le (A.toEuclideanLin.singularValues_nonneg i) with h0 | hpos
      · rw [← h0]
        exact (continuousOn_const (c := (0 : ℝ))).congr fun p (hp : 0 < p) ↦
          Real.zero_rpow hp.ne'
      · exact continuousOn_of_forall_continuousAt fun _ _ ↦ Real.continuousAt_const_rpow hpos.ne'
  have hexp : ContinuousOn (fun p : ℝ ↦ 1 / p) (Set.Ioi 0) :=
    continuousOn_const.div continuousOn_id fun p (hp : 0 < p) ↦ hp.ne'
  refine (hsum.rpow hexp ?_).congr fun p _ ↦ schattenNorm_def p A
  intro p hp
  right
  exact one_div_pos.mpr hp

private lemma schattenNorm_abs {k : Type*} [Fintype k] [DecidableEq k]
    (p : ℝ) (A : Matrix k k 𝕜) :
    schattenNorm p (CFC.abs A) = schattenNorm p A := by
  simp only [schattenNorm_def,
    LinearMap.singularValues_eq_of_norm_apply_eq (norm_toEuclideanLin_abs A)]

/-- Kronecker scaling by an identity factor: `‖Z ⊗ₖ 1‖_q = (card n)^(1 / q) * ‖Z‖_q` for
`q > 0`. -/
theorem schattenNorm_kronecker_one [DecidableEq m] {q : ℝ} (hq : 0 < q) (Z : Matrix m m 𝕜) :
    schattenNorm q (Z ⊗ₖ (1 : Matrix n n 𝕜)) =
      (Fintype.card n : ℝ) ^ (1 / q) * schattenNorm q Z := by
  rcases isEmpty_or_nonempty n with hn | hn
  · have hZ1 : Z ⊗ₖ (1 : Matrix n n 𝕜) = 0 := by ext ⟨_, b⟩; exact (IsEmpty.false b).elim
    rw [hZ1, schattenNorm_zero hq, Fintype.card_eq_zero, Nat.cast_zero,
      Real.zero_rpow (one_div_ne_zero hq.ne'), zero_mul]
  have habs : CFC.abs (Z ⊗ₖ (1 : Matrix n n 𝕜)) = CFC.abs Z ⊗ₖ (1 : Matrix n n 𝕜) := by
    have hsq : (Z ⊗ₖ (1 : Matrix n n 𝕜))ᴴ * (Z ⊗ₖ (1 : Matrix n n 𝕜)) =
        (CFC.abs Z ⊗ₖ (1 : Matrix n n 𝕜)) * (CFC.abs Z ⊗ₖ (1 : Matrix n n 𝕜)) := by
      rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
        mul_one, abs_mul_self]
    rw [CFC.abs, star_eq_conjTranspose, hsq]
    exact CFC.sqrt_mul_self _ ((posSemidef_abs Z).kronecker PosSemidef.one).nonneg
  have hA := isHermitian_abs Z
  let U : unitaryGroup m 𝕜 := hA.eigenvectorUnitary
  let d : m → ℝ := hA.eigenvalues
  have hd : ∀ i, 0 ≤ d i := (posSemidef_abs Z).eigenvalues_nonneg
  have hspec : CFC.abs Z =
      (U : Matrix m m 𝕜) * diagonal (RCLike.ofReal ∘ d) * (U : Matrix m m 𝕜)ᴴ := by
    have hst := hA.spectral_theorem
    rwa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] at hst
  let W : unitaryGroup (m × n) 𝕜 :=
    ⟨(U : Matrix m m 𝕜) ⊗ₖ (1 : Matrix n n 𝕜), by
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
        ← mul_kronecker_mul, mul_one, ← star_eq_conjTranspose, ← Unitary.coe_star,
        Unitary.coe_mul_star_self, one_kronecker_one]⟩
  have hdiag_eq : CFC.abs Z ⊗ₖ (1 : Matrix n n 𝕜) =
      (W : Matrix (m × n) (m × n) 𝕜) *
        diagonal (RCLike.ofReal ∘ fun p : m × n ↦ d p.1) *
        (W : Matrix (m × n) (m × n) 𝕜)ᴴ := by
    rw [hspec]
    simp only [W, conjTranspose_kronecker, conjTranspose_one]
    calc ((U : Matrix m m 𝕜) * diagonal (RCLike.ofReal ∘ d) * (U : Matrix m m 𝕜)ᴴ) ⊗ₖ
          (1 : Matrix n n 𝕜)
        = ((U : Matrix m m 𝕜) * diagonal (RCLike.ofReal ∘ d) * (U : Matrix m m 𝕜)ᴴ) ⊗ₖ
            (1 * 1 * 1) := by simp
      _ = ((U : Matrix m m 𝕜) ⊗ₖ 1) * (diagonal (RCLike.ofReal ∘ d) ⊗ₖ 1) *
            ((U : Matrix m m 𝕜)ᴴ ⊗ₖ 1) := by
          rw [mul_kronecker_mul, mul_kronecker_mul]
      _ = _ := by
          congr 1; congr 1
          ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
          by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj]
  rw [← schattenNorm_abs q (Z ⊗ₖ (1 : Matrix n n 𝕜)), habs, hdiag_eq,
    ← star_eq_conjTranspose, ← Unitary.coe_star,
    schattenNorm_mul_unitary, schattenNorm_unitary_mul,
    schattenNorm_diagonal_ofReal q (fun p : m × n ↦ d p.1) (fun p ↦ hd p.1),
    ← schattenNorm_abs q Z, hspec, ← star_eq_conjTranspose, ← Unitary.coe_star,
    schattenNorm_mul_unitary, schattenNorm_unitary_mul,
    schattenNorm_diagonal_ofReal q d hd, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, Real.mul_rpow (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hd i) q)]

end DoublingContinuityKronecker

end Matrix
