module

public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.SaddleSystem
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Radial Point Interpolation, Universal Kriging, and Schur-Complement Equivalence

This module develops the linear-algebraic, variational, and differential theory of polynomial-drift
meshfree shape operators — **Radial Point Interpolation (RPI)** and **Universal / Moving Kriging
Interpolation (MKI)** — together with their exact Schur-complement equivalence:

1. **Saddle-point Radial Point Interpolation (`PaperLib.MovingKriging.rpiSaddleMatrix`,
   `PaperLib.MovingKriging.rpiShapeVec`, `PaperLib.MovingKriging.rpiMultiplierVec`)**:
   symmetric-pattern block matrix `Matrix.fromBlocks R P Pᵀ 0`, nonsingularity under drift
   injectivity and kernel anisotropy on `ker Pᵀ`, bridge from `Matrix.IsStrictlyCPD` and
   `RadialBasis.IsPolyUnisolventOn`, singularity under non-injective `P.mulVec`, nodal Kronecker
   delta, exact drift reproduction, partition of unity, $C^\nu$ smoothness, and Fréchet-derivative
   and Euclidean-gradient reproduction.
2. **Universal / Moving Kriging and BLUP Optimality (`PaperLib.MovingKriging.krigingGram`,
   `PaperLib.MovingKriging.krigingDriftMatrix`, `PaperLib.MovingKriging.krigingCorrMatrix`,
   `PaperLib.MovingKriging.krigingShapeVec`)**: SPD drift Gram matrix `Pᵀ * C⁻¹ * P`, oblique
   projector and residual identities, nodal Kronecker delta, drift reproduction, unbiasedness,
   smoothness, and the Pythagorean variance decomposition proving strict unique **Best Linear
   Unbiased Predictor (BLUP)** optimality over `{w | Pᵀ *ᵥ w = pVec}`.
3. **Schur-complement equivalence (`MKI = RPI`) and separation witnesses**: block determinant and
   invertibility equivalence, explicit $2 \times 2$ block inverse of `rpiSaddleMatrix C P`,
   pointwise, Fréchet-derivative, and Euclidean-gradient identity `krigingShapeVec = rpiShapeVec`,
   and concrete `Fin 2` / `Fin 1` positive and unenriched-RBF negative separation witnesses.

All results are proved under standard Lean axioms.

## Main declarations

* RPI system & shape operator: `PaperLib.MovingKriging.rpiSaddleMatrix`,
  `PaperLib.MovingKriging.isSymm_rpiSaddleMatrix`,
  `PaperLib.MovingKriging.isUnit_rpiSaddleMatrix_of_ker_anisotropic`,
  `PaperLib.MovingKriging.not_isUnit_rpiSaddleMatrix_of_not_injective_mulVec`,
  `PaperLib.MovingKriging.injective_polyEvalMatrix_mulVec_iff`,
  `PaperLib.MovingKriging.isUnit_rpiSaddleMatrix_of_isStrictlyCPD`,
  `PaperLib.MovingKriging.rpiShapeVec`, `PaperLib.MovingKriging.rpiMultiplierVec`,
  `PaperLib.MovingKriging.rpiShapeVec_row`, `PaperLib.MovingKriging.rpiMultiplierVec_row`,
  `PaperLib.MovingKriging.sum_rpiShapeVec_mul_col`,
  `PaperLib.MovingKriging.rpiShapeVec_dotProduct_mulVec`,
  `PaperLib.MovingKriging.sum_rpiShapeVec_eq_one`,
  `PaperLib.MovingKriging.sum_rpiShapeVec_eq_one_of_col`,
  `PaperLib.MovingKriging.contDiff_rpiShapeVec`,
  `PaperLib.MovingKriging.differentiableAt_rpiShapeVec`,
  `PaperLib.MovingKriging.fderiv_rpiShapeVec`,
  `PaperLib.MovingKriging.sum_fderiv_rpiShapeVec_mul_col`,
  `PaperLib.MovingKriging.sum_fderiv_rpiShapeVec_eq_zero`,
  `PaperLib.MovingKriging.sum_gradient_rpiShapeVec_mul_col`,
  `PaperLib.MovingKriging.sum_gradient_rpiShapeVec_eq_zero`.
* Moving Kriging & BLUP: `PaperLib.MovingKriging.krigingGram`,
  `PaperLib.MovingKriging.krigingDriftMatrix`, `PaperLib.MovingKriging.krigingCorrMatrix`,
  `PaperLib.MovingKriging.krigingShapeVec`, `PaperLib.MovingKriging.posDef_krigingGram`,
  `PaperLib.MovingKriging.isUnit_krigingGram`,
  `PaperLib.MovingKriging.krigingDriftMatrix_mul_self`,
  `PaperLib.MovingKriging.mul_krigingDriftMatrix_idem`,
  `PaperLib.MovingKriging.krigingCorrMatrix_mul_drift`,
  `PaperLib.MovingKriging.transpose_mul_krigingCorrMatrix`,
  `PaperLib.MovingKriging.mul_krigingDriftMatrix_add_mul_krigingCorrMatrix`,
  `PaperLib.MovingKriging.krigingShapeVec_row`,
  `PaperLib.MovingKriging.transpose_mulVec_krigingShapeVec`,
  `PaperLib.MovingKriging.sum_krigingShapeVec_mul_col`,
  `PaperLib.MovingKriging.krigingShapeVec_dotProduct_mulVec`,
  `PaperLib.MovingKriging.sum_krigingShapeVec_eq_one`,
  `PaperLib.MovingKriging.sum_krigingShapeVec_eq_one_of_col`,
  `PaperLib.MovingKriging.contDiff_krigingShapeVec`,
  `PaperLib.MovingKriging.krigingShapeVec_blup_variance_decomp`,
  `PaperLib.MovingKriging.krigingShapeVec_blup_le`,
  `PaperLib.MovingKriging.krigingShapeVec_blup_lt_of_ne`,
  `PaperLib.MovingKriging.existsUnique_krigingShapeVec_blup`.
* Equivalence & witnesses: `PaperLib.MovingKriging.det_rpiSaddleMatrix_of_isUnit`,
  `PaperLib.MovingKriging.isUnit_rpiSaddleMatrix_iff_isUnit_krigingGram`,
  `PaperLib.MovingKriging.rpiSaddleMatrix_inv_eq_fromBlocks`,
  `PaperLib.MovingKriging.krigingShapeVec_eq_rpiShapeVec`,
  `PaperLib.MovingKriging.fderiv_krigingShapeVec_eq_fderiv_rpiShapeVec`,
  `PaperLib.MovingKriging.gradient_krigingShapeVec_eq_gradient_rpiShapeVec`,
  `PaperLib.MovingKriging.exists_movingKriging_fin_two`,
  `PaperLib.MovingKriging.exists_unenriched_rbf_sum_ne_one_fin_two`.

## References

* H. Wendland, *Scattered Data Approximation*, Cambridge University Press, 2004,
  DOI `10.1017/cbo9780511617539`.
* N. A. C. Cressie, *Statistics for Spatial Data*, Wiley, 1993,
  DOI `10.1002/9781119115151`.
* G. E. Fasshauer, *Meshfree Approximation Methods with MATLAB*, World Scientific, 2007,
  DOI `10.1142/6437`.
* Sourav Saha, Chanwook Park, Stefan Knapik, Jiachen Guo, Owen Huang, et al., *Deep Learning
  Discrete Calculus (DLDC): A Family of Discrete Numerical Methods by Universal Approximation
  for STEM Education to Frontier Research*, arXiv:2211.16610 (2022) (source licensed under CC BY
  4.0).
-/

public section

open scoped Matrix

namespace PaperLib.MovingKriging

open Matrix

private lemma sum_elim_vecMul_fromBlocks {n₁ m₁ n₂ m₂ : Type*} [Fintype n₁] [Fintype m₁]
    (u : n₁ → ℝ) (v : m₁ → ℝ) (A : Matrix n₁ n₂ ℝ) (B : Matrix n₁ m₂ ℝ)
    (C : Matrix m₁ n₂ ℝ) (D : Matrix m₁ m₂ ℝ) :
    Sum.elim u v ᵥ* Matrix.fromBlocks A B C D =
      Sum.elim (u ᵥ* A + v ᵥ* C) (u ᵥ* B + v ᵥ* D) := by
  ext (j | k) <;> simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type]

/-! ### 1. Saddle-Point Radial Point Interpolation (RPI) Matrix and Shape Operator -/

section RpiSaddleBasic

variable {n m : Type*}

/-- The augmented Radial Point Interpolation (RPI) saddle-point matrix
$\begin{pmatrix} R & P \\ P^\top & 0 \end{pmatrix}$ on `n ⊕ m`. -/
@[expose] def rpiSaddleMatrix (R : Matrix n n ℝ) (P : Matrix n m ℝ) :
    Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  Matrix.fromBlocks R P Pᵀ 0

/-- Definitional block representation of `PaperLib.MovingKriging.rpiSaddleMatrix`. -/
theorem rpiSaddleMatrix_def (R : Matrix n n ℝ) (P : Matrix n m ℝ) :
    rpiSaddleMatrix R P = Matrix.fromBlocks R P Pᵀ 0 := rfl

@[simp, grind =] theorem rpiSaddleMatrix_inl_inl (R : Matrix n n ℝ) (P : Matrix n m ℝ) (i j : n) :
    rpiSaddleMatrix R P (Sum.inl i) (Sum.inl j) = R i j := rfl

@[simp, grind =] theorem rpiSaddleMatrix_inl_inr (R : Matrix n n ℝ) (P : Matrix n m ℝ) (i : n)
    (k : m) : rpiSaddleMatrix R P (Sum.inl i) (Sum.inr k) = P i k := rfl

@[simp, grind =] theorem rpiSaddleMatrix_inr_inl (R : Matrix n n ℝ) (P : Matrix n m ℝ) (k : m)
    (j : n) : rpiSaddleMatrix R P (Sum.inr k) (Sum.inl j) = P j k := rfl

@[simp, grind =] theorem rpiSaddleMatrix_inr_inr (R : Matrix n n ℝ) (P : Matrix n m ℝ) (k l : m) :
    rpiSaddleMatrix R P (Sum.inr k) (Sum.inr l) = 0 := rfl

/-- If `R` is symmetric, then `rpiSaddleMatrix R P` is symmetric. -/
theorem isSymm_rpiSaddleMatrix {R : Matrix n n ℝ} (hR : R.IsSymm) (P : Matrix n m ℝ) :
    (rpiSaddleMatrix R P).IsSymm :=
  Matrix.IsSymm.fromBlocks hR rfl Matrix.isSymm_zero

end RpiSaddleBasic

section RpiNonsingular

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- **Anisotropic-kernel nonsingularity of `rpiSaddleMatrix`**: if `R` is symmetric, `P.mulVec` is
injective, and `c ⬝ᵥ (R *ᵥ c) ≠ 0` for all nonzero `c` in `ker Pᵀ`, then `rpiSaddleMatrix R P` is
invertible. -/
theorem isUnit_rpiSaddleMatrix_of_ker_anisotropic {R : Matrix n n ℝ} {P : Matrix n m ℝ}
    (hR : R.IsSymm) (hP : Function.Injective P.mulVec)
    (hker : ∀ c : n → ℝ, c ≠ 0 → Pᵀ *ᵥ c = 0 → c ⬝ᵥ (R *ᵥ c) ≠ 0) :
    IsUnit (rpiSaddleMatrix R P) := by
  rw [← Matrix.vecMul_injective_iff_isUnit]
  intro u v huv
  change u ᵥ* rpiSaddleMatrix R P = v ᵥ* rpiSaddleMatrix R P at huv
  suffices h0 : u - v = 0 from sub_eq_zero.mp h0
  have hmul : (u - v) ᵥ* rpiSaddleMatrix R P = 0 := by rw [Matrix.sub_vecMul, huv, sub_self]
  let c : n → ℝ := (u - v) ∘ Sum.inl
  let β : m → ℝ := (u - v) ∘ Sum.inr
  have hdecomp : u - v = Sum.elim c β := (Sum.elim_comp_inl_inr (u - v)).symm
  rw [hdecomp, rpiSaddleMatrix_def, sum_elim_vecMul_fromBlocks, Matrix.vecMul_zero,
    add_zero] at hmul
  have hleft : c ᵥ* R + β ᵥ* Pᵀ = 0 := funext fun j ↦ by simpa using congrFun hmul (Sum.inl j)
  have hright : c ᵥ* P = 0 := funext fun k ↦ by simpa using congrFun hmul (Sum.inr k)
  have hPtc : Pᵀ *ᵥ c = 0 := by rwa [Matrix.mulVec_transpose]
  have hRc_eq : R *ᵥ c + P *ᵥ β = 0 := by
    rw [← hR.eq, Matrix.mulVec_transpose R, ← Matrix.vecMul_transpose P, hleft]
  have hc0 : c = 0 := by
    by_contra hcne
    have hdot : c ⬝ᵥ (R *ᵥ c + P *ᵥ β) = 0 := by rw [hRc_eq, dotProduct_zero]
    rw [dotProduct_add, dotProduct_mulVec c P β, hright, zero_dotProduct, add_zero] at hdot
    exact hker c hcne hPtc hdot
  have hβ0 : β = 0 := hP (by simpa [hc0] using hRc_eq)
  rw [hdecomp, hc0, hβ0]; ext (i | k) <;> rfl

/-- **Singularity under rank-deficient drift**: if `P.mulVec` is not injective, then
`rpiSaddleMatrix R P` is singular for any `R`. -/
theorem not_isUnit_rpiSaddleMatrix_of_not_injective_mulVec (R : Matrix n n ℝ) {P : Matrix n m ℝ}
    (hP : ¬ Function.Injective P.mulVec) : ¬ IsUnit (rpiSaddleMatrix R P) := by
  obtain ⟨β, hβmem, hβne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun hbot ↦ hP (LinearMap.ker_eq_bot.mp hbot) : LinearMap.ker P.mulVecLin ≠ ⊥)
  have hPβ : P *ᵥ β = 0 := LinearMap.mem_ker.mp hβmem
  intro hunit
  have hzero : rpiSaddleMatrix R P *ᵥ Sum.elim (0 : n → ℝ) β = 0 := by
    rw [rpiSaddleMatrix_def, Matrix.fromBlocks_mulVec]
    have hinl : Sum.elim (0 : n → ℝ) β ∘ Sum.inl = 0 := rfl
    have hinr : Sum.elim (0 : n → ℝ) β ∘ Sum.inr = β := rfl
    rw [hinl, hinr, Matrix.mulVec_zero, hPβ, add_zero, Matrix.mulVec_zero, Matrix.zero_mulVec,
      add_zero]
    ext (i | k) <;> rfl
  have helim0 : Sum.elim (0 : n → ℝ) β = 0 :=
    Matrix.mulVec_injective_iff_isUnit.mpr hunit (by rw [hzero, Matrix.mulVec_zero])
  exact hβne (funext fun k ↦ congrFun helim0 (Sum.inr k))

end RpiNonsingular

section RpiStrictlyCPD

private lemma euclideanPolyBasis_sum_repr_apply {d deg : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ RadialBasis.euclideanPolySubspace d deg) (z : EuclideanSpace ℝ (Fin d)) :
    ∑ α : MvPolynomial.PrincipalLattice d deg,
      (RadialBasis.euclideanPolyBasis d deg).repr ⟨p, hp⟩ α *
        RadialBasis.euclideanMonomial d α.val z = p z := by
  have h := congrArg (Submodule.subtype (RadialBasis.euclideanPolySubspace d deg))
    ((RadialBasis.euclideanPolyBasis d deg).sum_repr ⟨p, hp⟩)
  simpa only [Submodule.subtype_apply, map_sum, map_smul, RadialBasis.coe_euclideanPolyBasis,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun h z

/-- Polynomial unisolvency of a Euclidean node family `x` is equivalent to injectivity of
`(RadialBasis.polyEvalMatrix d deg x).mulVec`. -/
theorem injective_polyEvalMatrix_mulVec_iff {d deg : ℕ} {n : Type*}
    {x : n → EuclideanSpace ℝ (Fin d)} :
    Function.Injective (RadialBasis.polyEvalMatrix d deg x).mulVec ↔
      RadialBasis.IsPolyUnisolventOn d deg x := by
  constructor
  · intro hinj p hp hvan
    let β : MvPolynomial.PrincipalLattice d deg → ℝ :=
      (RadialBasis.euclideanPolyBasis d deg).repr ⟨p, hp⟩
    have hPβ : RadialBasis.polyEvalMatrix d deg x *ᵥ β = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, RadialBasis.polyEvalMatrix_apply, Pi.zero_apply]
      simpa only [mul_comm] using (euclideanPolyBasis_sum_repr_apply hp (x i)).trans (hvan i)
    have hβ0 : β = 0 := hinj (by simpa using hPβ)
    ext z; rw [← euclideanPolyBasis_sum_repr_apply hp z]; simp [β, hβ0]
  · intro huni
    change Function.Injective (RadialBasis.polyEvalMatrix d deg x).mulVecLin
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro β hβ
    have hPβ : RadialBasis.polyEvalMatrix d deg x *ᵥ β = 0 := LinearMap.mem_ker.mp hβ
    let q : EuclideanSpace ℝ (Fin d) → ℝ :=
      ∑ α : MvPolynomial.PrincipalLattice d deg, β α • RadialBasis.euclideanMonomial d α.val
    have hq_mem : q ∈ RadialBasis.euclideanPolySubspace d deg :=
      (RadialBasis.euclideanPolySubspace d deg).sum_mem fun α _ ↦
        (RadialBasis.euclideanPolySubspace d deg).smul_mem (β α)
          (RadialBasis.euclideanMonomial_mem_euclideanPolySubspace α.property)
    have hq_van : ∀ i : n, q (x i) = 0 := fun i ↦ by
      have hi := congrFun hPβ i
      simp only [Matrix.mulVec, dotProduct, RadialBasis.polyEvalMatrix_apply, Pi.zero_apply] at hi
      simpa only [q, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hi
    exact funext (Fintype.linearIndependent_iff.mp
      (RadialBasis.linearIndependent_euclideanMonomial d deg) β (huni q hq_mem hq_van))

/-- **Bridge from `Matrix.IsStrictlyCPD` to `PaperLib.MovingKriging.rpiSaddleMatrix`
nonsingularity**: if `s ≠ 0`, `(x, y) ↦ s * Φ x y` is strictly conditionally positive definite
with respect to `RadialBasis.euclideanPolySubspace d deg`, and `x` is injective and
polynomial-unisolvent, then `rpiSaddleMatrix (Matrix.of fun i j ↦ Φ (x i) (x j))
(RadialBasis.polyEvalMatrix d deg x)` is invertible. -/
theorem isUnit_rpiSaddleMatrix_of_isStrictlyCPD {d deg : ℕ} {n : Type*} [Fintype n]
    [DecidableEq n] {s : ℝ} (hs : s ≠ 0)
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hΦ : IsStrictlyCPD (RadialBasis.euclideanPolySubspace d deg) (fun x y ↦ s * Φ x y))
    {x : n → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective x)
    (huni : RadialBasis.IsPolyUnisolventOn d deg x) :
    IsUnit (rpiSaddleMatrix (Matrix.of fun i j ↦ Φ (x i) (x j))
      (RadialBasis.polyEvalMatrix d deg x)) := by
  let R : Matrix n n ℝ := Matrix.of fun i j ↦ Φ (x i) (x j)
  have hRsym : R.IsSymm := by ext i j; exact mul_left_cancel₀ hs (hΦ.symm (x j) (x i))
  refine isUnit_rpiSaddleMatrix_of_ker_anisotropic hRsym
    (injective_polyEvalMatrix_mulVec_iff.mpr huni) fun c hc hPtc ↦ ?_
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.mpr ⟨i₀⟩).ne'
  let e : Fin (N + 1) ≃ n := (Fintype.equivFinOfCardEq hN).symm
  have hc' : c ∘ e ≠ 0 := fun h0 ↦ hi₀ (by simpa using congrFun h0 (e.symm i₀))
  have hann : ∀ p ∈ RadialBasis.euclideanPolySubspace d deg,
      ∑ j : Fin (N + 1), (c ∘ e) j * p ((x ∘ e) j) = 0 := by
    intro p hp
    rw [Fintype.sum_equiv e (fun j ↦ (c ∘ e) j * p ((x ∘ e) j)) (fun i : n ↦ c i * p (x i))
      (fun _ ↦ rfl)]
    let γ := (RadialBasis.euclideanPolyBasis d deg).repr ⟨p, hp⟩
    calc
      ∑ i : n, c i * p (x i)
          = ∑ i : n, ∑ α, c i * (γ α * RadialBasis.euclideanMonomial d α.val (x i)) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [← euclideanPolyBasis_sum_repr_apply hp (x i), Finset.mul_sum]
      _ = ∑ α, γ α * ∑ i : n, c i * RadialBasis.euclideanMonomial d α.val (x i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 0 := Finset.sum_eq_zero fun α _ ↦ by
        have hα := congrFun hPtc α
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          RadialBasis.polyEvalMatrix_apply, Pi.zero_apply] at hα
        have hα' : ∑ i : n, c i * RadialBasis.euclideanMonomial d α.val (x i) = 0 := by
          simpa only [mul_comm] using hα
        rw [hα', mul_zero]
  have hpos := (isStrictlyCPD_iff.mp hΦ).2 N (x ∘ e) (hx.comp e.injective) (c ∘ e) hc' hann
  have hquad_eq :
      (∑ j : Fin (N + 1), ∑ k : Fin (N + 1),
        (c ∘ e) j * (c ∘ e) k * (s * Φ ((x ∘ e) j) ((x ∘ e) k))) = s * (c ⬝ᵥ (R *ᵥ c)) := by
    rw [Fintype.sum_equiv e
      (fun j ↦ ∑ k : Fin (N + 1), (c ∘ e) j * (c ∘ e) k * (s * Φ ((x ∘ e) j) ((x ∘ e) k)))
      (fun i : n ↦ ∑ k : Fin (N + 1), c i * c (e k) * (s * Φ (x i) (x (e k)))) (fun _ ↦ rfl)]
    trans ∑ i : n, ∑ j : n, c i * c j * (s * Φ (x i) (x j))
    · refine Finset.sum_congr rfl fun i _ ↦
        Fintype.sum_equiv e (fun k ↦ c i * c (e k) * (s * Φ (x i) (x (e k))))
          (fun j : n ↦ c i * c j * (s * Φ (x i) (x j))) fun _ ↦ rfl
    · simp only [dotProduct, Matrix.mulVec, R, Matrix.of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad_eq] at hpos
  intro hzero; rw [hzero, mul_zero] at hpos; exact lt_irrefl 0 hpos

end RpiStrictlyCPD

section RpiShapeOperator

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- The RPI shape vector $\phi^{\mathrm{RPI}}(r, p) \in \mathbb{R}^n$, extracted as the `Sum.inl`
block of `(Sum.elim rVec pVec) ᵥ* (rpiSaddleMatrix R P)⁻¹`. -/
@[expose] noncomputable def rpiShapeVec (R : Matrix n n ℝ) (P : Matrix n m ℝ)
    (rVec : n → ℝ) (pVec : m → ℝ) : n → ℝ :=
  fun j ↦ ((Sum.elim rVec pVec) ᵥ* (rpiSaddleMatrix R P)⁻¹) (Sum.inl j)

/-- The RPI Lagrange multiplier vector $\mu^{\mathrm{RPI}}(r, p) \in \mathbb{R}^m$, extracted as
the `Sum.inr` block of `(Sum.elim rVec pVec) ᵥ* (rpiSaddleMatrix R P)⁻¹`. -/
@[expose] noncomputable def rpiMultiplierVec (R : Matrix n n ℝ) (P : Matrix n m ℝ)
    (rVec : n → ℝ) (pVec : m → ℝ) : m → ℝ :=
  fun k ↦ ((Sum.elim rVec pVec) ᵥ* (rpiSaddleMatrix R P)⁻¹) (Sum.inr k)

/-- Definitional formula for `PaperLib.MovingKriging.rpiShapeVec`. -/
theorem rpiShapeVec_def (R : Matrix n n ℝ) (P : Matrix n m ℝ) (rVec : n → ℝ) (pVec : m → ℝ) :
    rpiShapeVec R P rVec pVec =
      fun j ↦ ((Sum.elim rVec pVec) ᵥ* (rpiSaddleMatrix R P)⁻¹) (Sum.inl j) := rfl

theorem rpiShapeVec_apply (R : Matrix n n ℝ) (P : Matrix n m ℝ) (rVec : n → ℝ) (pVec : m → ℝ)
    (j : n) : rpiShapeVec R P rVec pVec j =
      ((Sum.elim rVec pVec) ᵥ* (rpiSaddleMatrix R P)⁻¹) (Sum.inl j) := rfl

/-- Definitional formula for `PaperLib.MovingKriging.rpiMultiplierVec`. -/
theorem rpiMultiplierVec_def (R : Matrix n n ℝ) (P : Matrix n m ℝ) (rVec : n → ℝ) (pVec : m → ℝ) :
    rpiMultiplierVec R P rVec pVec =
      fun k ↦ ((Sum.elim rVec pVec) ᵥ* (rpiSaddleMatrix R P)⁻¹) (Sum.inr k) := rfl

theorem rpiMultiplierVec_apply (R : Matrix n n ℝ) (P : Matrix n m ℝ) (rVec : n → ℝ) (pVec : m → ℝ)
    (k : m) : rpiMultiplierVec R P rVec pVec k =
      ((Sum.elim rVec pVec) ᵥ* (rpiSaddleMatrix R P)⁻¹) (Sum.inr k) := rfl

/-- Concatenating `rpiShapeVec` and `rpiMultiplierVec` recovers
`(Sum.elim rVec pVec) ᵥ* (rpiSaddleMatrix R P)⁻¹`. -/
theorem sumElim_rpiShapeVec_rpiMultiplierVec (R : Matrix n n ℝ) (P : Matrix n m ℝ)
    (rVec : n → ℝ) (pVec : m → ℝ) :
    Sum.elim (rpiShapeVec R P rVec pVec) (rpiMultiplierVec R P rVec pVec) =
      (Sum.elim rVec pVec) ᵥ* (rpiSaddleMatrix R P)⁻¹ := by ext (j | k) <;> rfl

/-- Explicit expansion of `rpiShapeVec R P rVec pVec j` in terms of `(rpiSaddleMatrix R P)⁻¹`. -/
theorem rpiShapeVec_eq_sum (R : Matrix n n ℝ) (P : Matrix n m ℝ) (rVec : n → ℝ) (pVec : m → ℝ)
    (j : n) :
    rpiShapeVec R P rVec pVec j =
      (∑ i : n, rVec i * (rpiSaddleMatrix R P)⁻¹ (Sum.inl i) (Sum.inl j)) +
        ∑ k : m, pVec k * (rpiSaddleMatrix R P)⁻¹ (Sum.inr k) (Sum.inl j) := by
  simp only [rpiShapeVec_apply, Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr]

@[simp, grind =] theorem rpiShapeVec_zero (R : Matrix n n ℝ) (P : Matrix n m ℝ) :
    rpiShapeVec R P 0 0 = 0 := by ext j; simp [rpiShapeVec_eq_sum]

@[simp, grind =] theorem rpiMultiplierVec_zero (R : Matrix n n ℝ) (P : Matrix n m ℝ) :
    rpiMultiplierVec R P 0 0 = 0 := by
  ext k; simp [rpiMultiplierVec_apply, Matrix.vecMul, dotProduct]

/-- Joint additivity of `PaperLib.MovingKriging.rpiShapeVec` in `(rVec, pVec)`. -/
theorem rpiShapeVec_add (R : Matrix n n ℝ) (P : Matrix n m ℝ) (r₁ r₂ : n → ℝ) (p₁ p₂ : m → ℝ) :
    rpiShapeVec R P (r₁ + r₂) (p₁ + p₂) = rpiShapeVec R P r₁ p₁ + rpiShapeVec R P r₂ p₂ := by
  have hsum : Sum.elim (r₁ + r₂) (p₁ + p₂) = Sum.elim r₁ p₁ + Sum.elim r₂ p₂ := by
    ext (i | k) <;> rfl
  ext j; simp only [rpiShapeVec_apply, hsum, Matrix.add_vecMul, Pi.add_apply]

/-- Joint scalar homogeneity of `PaperLib.MovingKriging.rpiShapeVec` in `(rVec, pVec)`. -/
theorem rpiShapeVec_smul (R : Matrix n n ℝ) (P : Matrix n m ℝ) (a : ℝ) (rVec : n → ℝ)
    (pVec : m → ℝ) :
    rpiShapeVec R P (a • rVec) (a • pVec) = a • rpiShapeVec R P rVec pVec := by
  have hsmul : Sum.elim (a • rVec) (a • pVec) = a • Sum.elim rVec pVec := by ext (i | k) <;> rfl
  ext j; simp only [rpiShapeVec_apply, hsmul, Matrix.smul_vecMul, Pi.smul_apply]

/-- Joint additivity of `PaperLib.MovingKriging.rpiMultiplierVec` in `(rVec, pVec)`. -/
theorem rpiMultiplierVec_add (R : Matrix n n ℝ) (P : Matrix n m ℝ) (r₁ r₂ : n → ℝ)
    (p₁ p₂ : m → ℝ) :
    rpiMultiplierVec R P (r₁ + r₂) (p₁ + p₂) =
      rpiMultiplierVec R P r₁ p₁ + rpiMultiplierVec R P r₂ p₂ := by
  have hsum : Sum.elim (r₁ + r₂) (p₁ + p₂) = Sum.elim r₁ p₁ + Sum.elim r₂ p₂ := by
    ext (i | k) <;> rfl
  ext k; simp only [rpiMultiplierVec_apply, hsum, Matrix.add_vecMul, Pi.add_apply]

/-- Joint scalar homogeneity of `PaperLib.MovingKriging.rpiMultiplierVec` in `(rVec, pVec)`. -/
theorem rpiMultiplierVec_smul (R : Matrix n n ℝ) (P : Matrix n m ℝ) (a : ℝ) (rVec : n → ℝ)
    (pVec : m → ℝ) :
    rpiMultiplierVec R P (a • rVec) (a • pVec) = a • rpiMultiplierVec R P rVec pVec := by
  have hsmul : Sum.elim (a • rVec) (a • pVec) = a • Sum.elim rVec pVec := by ext (i | k) <;> rfl
  ext k; simp only [rpiMultiplierVec_apply, hsmul, Matrix.smul_vecMul, Pi.smul_apply]

/-- Right saddle-point equation solved by `(rpiShapeVec, rpiMultiplierVec)` when
`rpiSaddleMatrix R P` is invertible. -/
theorem sumElim_rpiShapeVec_vecMul_rpiSaddleMatrix {R : Matrix n n ℝ} {P : Matrix n m ℝ}
    (hG : IsUnit (rpiSaddleMatrix R P)) (rVec : n → ℝ) (pVec : m → ℝ) :
    Sum.elim (rpiShapeVec R P rVec pVec) (rpiMultiplierVec R P rVec pVec) ᵥ*
        rpiSaddleMatrix R P = Sum.elim rVec pVec := by
  rw [sumElim_rpiShapeVec_rpiMultiplierVec, Matrix.vecMul_vecMul,
    Matrix.nonsing_inv_mul _ ((rpiSaddleMatrix R P).isUnit_iff_isUnit_det.mp hG),
    Matrix.vecMul_one]

private lemma sumElim_row_vecMul_rpiSaddleMatrix_inv {R : Matrix n n ℝ} {P : Matrix n m ℝ}
    (hG : IsUnit (rpiSaddleMatrix R P)) (i : n) :
    Sum.elim (R i) (P i) ᵥ* (rpiSaddleMatrix R P)⁻¹ = Sum.elim (Pi.single i (1 : ℝ)) 0 := by
  have hrow : Sum.elim (Pi.single i (1 : ℝ)) (0 : m → ℝ) ᵥ* rpiSaddleMatrix R P =
      Sum.elim (R i) (P i) := by
    rw [rpiSaddleMatrix_def, sum_elim_vecMul_fromBlocks]; ext (j | k) <;> simp
  rw [← hrow, Matrix.vecMul_vecMul,
    Matrix.mul_nonsing_inv _ ((rpiSaddleMatrix R P).isUnit_iff_isUnit_det.mp hG),
    Matrix.vecMul_one]

/-- **Nodal Kronecker delta of RPI**: evaluating at rows `R i` and `P i` yields `Pi.single i 1`. -/
theorem rpiShapeVec_row {R : Matrix n n ℝ} {P : Matrix n m ℝ}
    (hG : IsUnit (rpiSaddleMatrix R P)) (i : n) : rpiShapeVec R P (R i) (P i) = Pi.single i 1 :=
  funext fun j ↦ congrFun (sumElim_row_vecMul_rpiSaddleMatrix_inv hG i) (Sum.inl j)

/-- **Vanishing nodal Lagrange multipliers**: evaluating `rpiMultiplierVec` at `R i`, `P i` gives
`0`. -/
theorem rpiMultiplierVec_row {R : Matrix n n ℝ} {P : Matrix n m ℝ}
    (hG : IsUnit (rpiSaddleMatrix R P)) (i : n) : rpiMultiplierVec R P (R i) (P i) = 0 :=
  funext fun k ↦ congrFun (sumElim_row_vecMul_rpiSaddleMatrix_inv hG i) (Sum.inr k)

/-- **Exact drift-column reproduction of RPI**: `rpiShapeVec` reproduces every column `k` of `P`. -/
theorem sum_rpiShapeVec_mul_col {R : Matrix n n ℝ} {P : Matrix n m ℝ}
    (hG : IsUnit (rpiSaddleMatrix R P)) (rVec : n → ℝ) (pVec : m → ℝ) (k : m) :
    ∑ j : n, rpiShapeVec R P rVec pVec j * P j k = pVec k := by
  have h := sumElim_rpiShapeVec_vecMul_rpiSaddleMatrix hG rVec pVec
  rw [rpiSaddleMatrix_def, sum_elim_vecMul_fromBlocks, Matrix.vecMul_zero, add_zero] at h
  simpa only [Sum.elim_inr, Matrix.vecMul, dotProduct] using congrFun h (Sum.inr k)

/-- **Exact linear-combination drift reproduction of RPI**:
`rpiShapeVec R P rVec pVec ⬝ᵥ (P *ᵥ β) = pVec ⬝ᵥ β`. -/
theorem rpiShapeVec_dotProduct_mulVec {R : Matrix n n ℝ} {P : Matrix n m ℝ}
    (hG : IsUnit (rpiSaddleMatrix R P)) (rVec : n → ℝ) (pVec : m → ℝ) (β : m → ℝ) :
    rpiShapeVec R P rVec pVec ⬝ᵥ (P *ᵥ β) = pVec ⬝ᵥ β := by
  have hvec : rpiShapeVec R P rVec pVec ᵥ* P = pVec := funext (sum_rpiShapeVec_mul_col hG rVec pVec)
  rw [dotProduct_mulVec, hvec]

/-- **Partition of unity for RPI** (general span form): when `P *ᵥ β = 1` and `pVec ⬝ᵥ β = 1`. -/
theorem sum_rpiShapeVec_eq_one {R : Matrix n n ℝ} {P : Matrix n m ℝ}
    (hG : IsUnit (rpiSaddleMatrix R P)) {rVec : n → ℝ} {pVec : m → ℝ} {β : m → ℝ}
    (hPβ : P *ᵥ β = 1) (hpβ : pVec ⬝ᵥ β = 1) : ∑ j : n, rpiShapeVec R P rVec pVec j = 1 := by
  calc
    ∑ j : n, rpiShapeVec R P rVec pVec j
        = rpiShapeVec R P rVec pVec ⬝ᵥ (1 : n → ℝ) := by simp [dotProduct]
    _ = rpiShapeVec R P rVec pVec ⬝ᵥ (P *ᵥ β) := by rw [hPβ]
    _ = 1 := (rpiShapeVec_dotProduct_mulVec hG rVec pVec β).trans hpβ

/-- **Partition of unity for RPI** (unit column form): when `∀ j, P j k₀ = 1` and `pVec k₀ = 1`. -/
theorem sum_rpiShapeVec_eq_one_of_col {R : Matrix n n ℝ} {P : Matrix n m ℝ}
    (hG : IsUnit (rpiSaddleMatrix R P)) (rVec : n → ℝ) {pVec : m → ℝ} {k₀ : m}
    (hPcol : ∀ j : n, P j k₀ = 1) (hpcol : pVec k₀ = 1) :
    ∑ j : n, rpiShapeVec R P rVec pVec j = 1 := by
  simpa only [hPcol, mul_one, hpcol] using sum_rpiShapeVec_mul_col hG rVec pVec k₀

end RpiShapeOperator

section RpiCalculus

variable {n m E : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **$C^\nu$ smoothness inheritance of RPI shape functions** along spatial maps `rMap`, `pMap`. -/
theorem contDiff_rpiShapeVec (R : Matrix n n ℝ) (P : Matrix n m ℝ) {ν : WithTop ℕ∞}
    {rMap : E → n → ℝ} {pMap : E → m → ℝ}
    (hr : ∀ i : n, ContDiff ℝ ν (fun x ↦ rMap x i))
    (hp : ∀ k : m, ContDiff ℝ ν (fun x ↦ pMap x k)) (j : n) :
    ContDiff ℝ ν (fun x ↦ rpiShapeVec R P (rMap x) (pMap x) j) := by
  have heq : (fun x ↦ rpiShapeVec R P (rMap x) (pMap x) j) =
      fun x ↦ (∑ i : n, rMap x i * (rpiSaddleMatrix R P)⁻¹ (Sum.inl i) (Sum.inl j)) +
        ∑ k : m, pMap x k * (rpiSaddleMatrix R P)⁻¹ (Sum.inr k) (Sum.inl j) :=
    funext fun x ↦ rpiShapeVec_eq_sum R P (rMap x) (pMap x) j
  rw [heq]
  exact (ContDiff.sum fun i _ ↦ (hr i).mul contDiff_const).add
    (ContDiff.sum fun k _ ↦ (hp k).mul contDiff_const)

private lemma hasFDerivAt_rpiShapeVec (R : Matrix n n ℝ) (P : Matrix n m ℝ)
    {rMap : E → n → ℝ} {pMap : E → m → ℝ} {z : E}
    (hr : ∀ i : n, DifferentiableAt ℝ (fun x ↦ rMap x i) z)
    (hp : ∀ k : m, DifferentiableAt ℝ (fun x ↦ pMap x k) z) (j : n) :
    HasFDerivAt (fun x ↦ rpiShapeVec R P (rMap x) (pMap x) j)
      ((∑ i : n, (rpiSaddleMatrix R P)⁻¹ (Sum.inl i) (Sum.inl j) •
          fderiv ℝ (fun x ↦ rMap x i) z) +
        ∑ k : m, (rpiSaddleMatrix R P)⁻¹ (Sum.inr k) (Sum.inl j) •
          fderiv ℝ (fun x ↦ pMap x k) z) z := by
  have heq : (fun x ↦ rpiShapeVec R P (rMap x) (pMap x) j) =
      ((∑ i ∈ Finset.univ,
          (rpiSaddleMatrix R P)⁻¹ (Sum.inl i) (Sum.inl j) • fun x ↦ rMap x i) +
        ∑ k ∈ Finset.univ,
          (rpiSaddleMatrix R P)⁻¹ (Sum.inr k) (Sum.inl j) • fun x ↦ pMap x k) := by
    ext x
    simp only [rpiShapeVec_eq_sum, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_comm]
  rw [heq]
  exact (HasFDerivAt.sum fun i _ ↦ (hr i).hasFDerivAt.const_smul _).add
    (HasFDerivAt.sum fun k _ ↦ (hp k).hasFDerivAt.const_smul _)

/-- Fréchet differentiability of `x ↦ rpiShapeVec R P (rMap x) (pMap x) j` at `z : E`. -/
theorem differentiableAt_rpiShapeVec (R : Matrix n n ℝ) (P : Matrix n m ℝ)
    {rMap : E → n → ℝ} {pMap : E → m → ℝ} {z : E}
    (hr : ∀ i : n, DifferentiableAt ℝ (fun x ↦ rMap x i) z)
    (hp : ∀ k : m, DifferentiableAt ℝ (fun x ↦ pMap x k) z) (j : n) :
    DifferentiableAt ℝ (fun x ↦ rpiShapeVec R P (rMap x) (pMap x) j) z :=
  (hasFDerivAt_rpiShapeVec R P hr hp j).differentiableAt

/-- Explicit Fréchet derivative of `x ↦ rpiShapeVec R P (rMap x) (pMap x) j` at `z : E`. -/
theorem fderiv_rpiShapeVec (R : Matrix n n ℝ) (P : Matrix n m ℝ)
    {rMap : E → n → ℝ} {pMap : E → m → ℝ} {z : E}
    (hr : ∀ i : n, DifferentiableAt ℝ (fun x ↦ rMap x i) z)
    (hp : ∀ k : m, DifferentiableAt ℝ (fun x ↦ pMap x k) z) (j : n) :
    fderiv ℝ (fun x ↦ rpiShapeVec R P (rMap x) (pMap x) j) z =
      (∑ i : n, (rpiSaddleMatrix R P)⁻¹ (Sum.inl i) (Sum.inl j) •
          fderiv ℝ (fun x ↦ rMap x i) z) +
        ∑ k : m, (rpiSaddleMatrix R P)⁻¹ (Sum.inr k) (Sum.inl j) •
          fderiv ℝ (fun x ↦ pMap x k) z :=
  (hasFDerivAt_rpiShapeVec R P hr hp j).fderiv

/-- **Exact Fréchet-derivative reproduction of RPI**: linear combinations of shape-function
Fréchet derivatives reproduce `fderiv ℝ (fun x ↦ pMap x k) z`. -/
theorem sum_fderiv_rpiShapeVec_mul_col {R : Matrix n n ℝ} {P : Matrix n m ℝ}
    (hG : IsUnit (rpiSaddleMatrix R P)) {rMap : E → n → ℝ} {pMap : E → m → ℝ} {z : E}
    (hr : ∀ i : n, DifferentiableAt ℝ (fun x ↦ rMap x i) z)
    (hp : ∀ l : m, DifferentiableAt ℝ (fun x ↦ pMap x l) z) (k : m) :
    ∑ j : n, P j k • fderiv ℝ (fun x ↦ rpiShapeVec R P (rMap x) (pMap x) j) z =
      fderiv ℝ (fun x ↦ pMap x k) z := by
  have hfun : (fun x ↦ pMap x k) =
      ∑ j ∈ Finset.univ, (P j k • fun x ↦ rpiShapeVec R P (rMap x) (pMap x) j) := by
    ext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm (P _ k)]
    exact (sum_rpiShapeVec_mul_col hG (rMap x) (pMap x) k).symm
  have hhas : HasFDerivAt
      (∑ j ∈ Finset.univ, (P j k • fun x ↦ rpiShapeVec R P (rMap x) (pMap x) j))
      (∑ j ∈ Finset.univ, P j k • fderiv ℝ (fun x ↦ rpiShapeVec R P (rMap x) (pMap x) j) z) z :=
    HasFDerivAt.sum fun j _ ↦
      (differentiableAt_rpiShapeVec R P hr hp j).hasFDerivAt.const_smul (P j k)
  rw [hfun, hhas.fderiv]

/-- **Partition-of-unity derivative annihilation for RPI** on a constant column `k₀`. -/
theorem sum_fderiv_rpiShapeVec_eq_zero {R : Matrix n n ℝ} {P : Matrix n m ℝ}
    (hG : IsUnit (rpiSaddleMatrix R P)) {rMap : E → n → ℝ} {pMap : E → m → ℝ} {z : E}
    (hr : ∀ i : n, DifferentiableAt ℝ (fun x ↦ rMap x i) z)
    (hp : ∀ l : m, DifferentiableAt ℝ (fun x ↦ pMap x l) z) {k₀ : m}
    (hPcol : ∀ j : n, P j k₀ = 1) (hpcol : ∀ x : E, pMap x k₀ = 1) :
    ∑ j : n, fderiv ℝ (fun x ↦ rpiShapeVec R P (rMap x) (pMap x) j) z = 0 := by
  have hpconst : (fun x : E ↦ pMap x k₀) = Function.const E (1 : ℝ) := funext hpcol
  simpa only [hPcol, one_smul, hpconst, fderiv_const, Pi.zero_apply] using
    sum_fderiv_rpiShapeVec_mul_col hG hr hp k₀

end RpiCalculus

section RpiEuclideanGradient

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- **Exact Euclidean gradient reproduction of RPI** on `EuclideanSpace ℝ (Fin d)`. -/
theorem sum_gradient_rpiShapeVec_mul_col {d : ℕ} {R : Matrix n n ℝ} {P : Matrix n m ℝ}
    (hG : IsUnit (rpiSaddleMatrix R P))
    {rMap : EuclideanSpace ℝ (Fin d) → n → ℝ} {pMap : EuclideanSpace ℝ (Fin d) → m → ℝ}
    {z : EuclideanSpace ℝ (Fin d)}
    (hr : ∀ i : n, DifferentiableAt ℝ (fun x ↦ rMap x i) z)
    (hp : ∀ l : m, DifferentiableAt ℝ (fun x ↦ pMap x l) z) (k : m) :
    ∑ j : n, P j k • gradient (fun x ↦ rpiShapeVec R P (rMap x) (pMap x) j) z =
      gradient (fun x ↦ pMap x k) z := by
  simpa only [gradient, map_sum, map_smul] using
    congrArg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
      (sum_fderiv_rpiShapeVec_mul_col hG hr hp k)

/-- **Vanishing sum of Euclidean gradients for RPI** on `EuclideanSpace ℝ (Fin d)` with a unit
drift column `k₀`. -/
theorem sum_gradient_rpiShapeVec_eq_zero {d : ℕ} {R : Matrix n n ℝ} {P : Matrix n m ℝ}
    (hG : IsUnit (rpiSaddleMatrix R P))
    {rMap : EuclideanSpace ℝ (Fin d) → n → ℝ} {pMap : EuclideanSpace ℝ (Fin d) → m → ℝ}
    {z : EuclideanSpace ℝ (Fin d)}
    (hr : ∀ i : n, DifferentiableAt ℝ (fun x ↦ rMap x i) z)
    (hp : ∀ l : m, DifferentiableAt ℝ (fun x ↦ pMap x l) z) {k₀ : m}
    (hPcol : ∀ j : n, P j k₀ = 1) (hpcol : ∀ x : EuclideanSpace ℝ (Fin d), pMap x k₀ = 1) :
    ∑ j : n, gradient (fun x ↦ rpiShapeVec R P (rMap x) (pMap x) j) z = 0 := by
  simpa only [gradient, map_sum, map_zero] using
    congrArg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
      (sum_fderiv_rpiShapeVec_eq_zero hG hr hp hPcol hpcol)

end RpiEuclideanGradient

/-! ### 2. Universal / Moving Kriging Matrices, Shape Vector, and BLUP Optimality -/

section KrigingDefs

variable {n m : Type*} [Fintype n] [DecidableEq n]

/-- The generalized-least-squares kriging drift Gram matrix $G_P = P^\top C^{-1} P$. -/
@[expose] noncomputable def krigingGram (C : Matrix n n ℝ) (P : Matrix n m ℝ) : Matrix m m ℝ :=
  Pᵀ * C⁻¹ * P

/-- Definitional formula for `PaperLib.MovingKriging.krigingGram`. -/
theorem krigingGram_def (C : Matrix n n ℝ) (P : Matrix n m ℝ) :
    krigingGram C P = Pᵀ * C⁻¹ * P := rfl

/-- If `C` is symmetric, then `krigingGram C P` is symmetric. -/
theorem isSymm_krigingGram {C : Matrix n n ℝ} (hC : C.IsSymm) (P : Matrix n m ℝ) :
    (krigingGram C P).IsSymm := by
  rw [Matrix.IsSymm, krigingGram_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hC.eq, Matrix.mul_assoc]

/-- If `C` is positive definite and `P.mulVec` is injective, then `krigingGram C P` is positive
definite. -/
theorem posDef_krigingGram [Fintype m] {C : Matrix n n ℝ} (hC : C.PosDef) {P : Matrix n m ℝ}
    (hP : Function.Injective P.mulVec) : (krigingGram C P).PosDef := by
  rw [krigingGram_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hC.inv.conjTranspose_mul_mul_same hP

/-- If `C` is positive definite and `P.mulVec` is injective, then `krigingGram C P` is
invertible. -/
theorem isUnit_krigingGram [Fintype m] [DecidableEq m] {C : Matrix n n ℝ} (hC : C.PosDef)
    {P : Matrix n m ℝ} (hP : Function.Injective P.mulVec) : IsUnit (krigingGram C P) :=
  (posDef_krigingGram hC hP).isUnit

end KrigingDefs

section KrigingOperators

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- The Moving Kriging drift matrix $D = (P^\top C^{-1} P)^{-1} P^\top C^{-1}$. -/
@[expose] noncomputable def krigingDriftMatrix (C : Matrix n n ℝ) (P : Matrix n m ℝ) :
    Matrix m n ℝ :=
  (krigingGram C P)⁻¹ * Pᵀ * C⁻¹

/-- The Moving Kriging correlation residual matrix $R_{\mathrm{corr}} = C^{-1}(I - P D)$. -/
@[expose] noncomputable def krigingCorrMatrix (C : Matrix n n ℝ) (P : Matrix n m ℝ) :
    Matrix n n ℝ :=
  C⁻¹ * (1 - P * krigingDriftMatrix C P)

/-- The Moving Kriging shape vector
$w^{\mathrm{MK}}(p, c) = p^\top D(C, P) + c^\top R_{\mathrm{corr}}(C, P)$. -/
@[expose] noncomputable def krigingShapeVec (C : Matrix n n ℝ) (P : Matrix n m ℝ)
    (pVec : m → ℝ) (cVec : n → ℝ) : n → ℝ :=
  pVec ᵥ* krigingDriftMatrix C P + cVec ᵥ* krigingCorrMatrix C P

/-- Definitional formula for `PaperLib.MovingKriging.krigingDriftMatrix`. -/
theorem krigingDriftMatrix_def (C : Matrix n n ℝ) (P : Matrix n m ℝ) :
    krigingDriftMatrix C P = (krigingGram C P)⁻¹ * Pᵀ * C⁻¹ := rfl

/-- Definitional formula for `PaperLib.MovingKriging.krigingCorrMatrix`. -/
theorem krigingCorrMatrix_def (C : Matrix n n ℝ) (P : Matrix n m ℝ) :
    krigingCorrMatrix C P = C⁻¹ * (1 - P * krigingDriftMatrix C P) := rfl

/-- Definitional formula for `PaperLib.MovingKriging.krigingShapeVec`. -/
theorem krigingShapeVec_def (C : Matrix n n ℝ) (P : Matrix n m ℝ)
    (pVec : m → ℝ) (cVec : n → ℝ) :
    krigingShapeVec C P pVec cVec =
      pVec ᵥ* krigingDriftMatrix C P + cVec ᵥ* krigingCorrMatrix C P := rfl

theorem krigingShapeVec_apply (C : Matrix n n ℝ) (P : Matrix n m ℝ)
    (pVec : m → ℝ) (cVec : n → ℝ) (j : n) :
    krigingShapeVec C P pVec cVec j =
      (pVec ᵥ* krigingDriftMatrix C P) j + (cVec ᵥ* krigingCorrMatrix C P) j := rfl

@[simp, grind =] theorem krigingShapeVec_zero (C : Matrix n n ℝ) (P : Matrix n m ℝ) :
    krigingShapeVec C P 0 0 = 0 := by simp [krigingShapeVec_def]

/-- Joint additivity of `PaperLib.MovingKriging.krigingShapeVec` in `(pVec, cVec)`. -/
theorem krigingShapeVec_add (C : Matrix n n ℝ) (P : Matrix n m ℝ)
    (p₁ p₂ : m → ℝ) (c₁ c₂ : n → ℝ) :
    krigingShapeVec C P (p₁ + p₂) (c₁ + c₂) =
      krigingShapeVec C P p₁ c₁ + krigingShapeVec C P p₂ c₂ := by
  rw [krigingShapeVec_def, krigingShapeVec_def, krigingShapeVec_def, Matrix.add_vecMul,
    Matrix.add_vecMul, add_add_add_comm]

/-- Joint scalar homogeneity of `PaperLib.MovingKriging.krigingShapeVec` in `(pVec, cVec)`. -/
theorem krigingShapeVec_smul (C : Matrix n n ℝ) (P : Matrix n m ℝ)
    (a : ℝ) (pVec : m → ℝ) (cVec : n → ℝ) :
    krigingShapeVec C P (a • pVec) (a • cVec) = a • krigingShapeVec C P pVec cVec := by
  rw [krigingShapeVec_def, krigingShapeVec_def, Matrix.smul_vecMul, Matrix.smul_vecMul, smul_add]

/-- If `C` is symmetric, then `(krigingDriftMatrix C P)ᵀ = C⁻¹ * P * (krigingGram C P)⁻¹`. -/
theorem transpose_krigingDriftMatrix {C : Matrix n n ℝ} (hC : C.IsSymm) (P : Matrix n m ℝ) :
    (krigingDriftMatrix C P)ᵀ = C⁻¹ * P * (krigingGram C P)⁻¹ := by
  rw [krigingDriftMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_nonsing_inv, hC.eq, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv,
    (isSymm_krigingGram hC P).eq, Matrix.mul_assoc]

/-- If `C` is symmetric, then `krigingCorrMatrix C P` is symmetric. -/
theorem isSymm_krigingCorrMatrix {C : Matrix n n ℝ} (hC : C.IsSymm) (P : Matrix n m ℝ) :
    (krigingCorrMatrix C P).IsSymm := by
  rw [Matrix.IsSymm, krigingCorrMatrix_def, Matrix.mul_sub, Matrix.mul_one, Matrix.transpose_sub,
    Matrix.transpose_nonsing_inv, hC.eq, Matrix.transpose_mul, Matrix.transpose_mul,
    transpose_krigingDriftMatrix hC P, Matrix.transpose_nonsing_inv, hC.eq,
    krigingDriftMatrix_def]
  simp only [Matrix.mul_assoc]

/-- **Right inverse property of `krigingDriftMatrix`**: `krigingDriftMatrix C P * P = 1`. -/
theorem krigingDriftMatrix_mul_self {C : Matrix n n ℝ} {P : Matrix n m ℝ}
    (hG : IsUnit (krigingGram C P)) : krigingDriftMatrix C P * P = 1 := by
  calc
    krigingDriftMatrix C P * P = (krigingGram C P)⁻¹ * (Pᵀ * C⁻¹ * P) := by
      rw [krigingDriftMatrix_def]; simp only [Matrix.mul_assoc]
    _ = 1 := Matrix.nonsing_inv_mul _ ((krigingGram C P).isUnit_iff_isUnit_det.mp hG)

/-- **Oblique-projector idempotence**: `(P * D) * (P * D) = P * D` when `IsUnit (krigingGram C P)`.
-/
theorem mul_krigingDriftMatrix_idem {C : Matrix n n ℝ} {P : Matrix n m ℝ}
    (hG : IsUnit (krigingGram C P)) :
    (P * krigingDriftMatrix C P) * (P * krigingDriftMatrix C P) = P * krigingDriftMatrix C P := by
  calc
    (P * krigingDriftMatrix C P) * (P * krigingDriftMatrix C P)
        = P * (krigingDriftMatrix C P * P) * krigingDriftMatrix C P := by
          simp only [Matrix.mul_assoc]
    _ = P * krigingDriftMatrix C P := by rw [krigingDriftMatrix_mul_self hG, Matrix.mul_one]

/-- **Right drift annihilation**: `krigingCorrMatrix C P * P = 0` when `IsUnit (krigingGram C P)`.
-/
theorem krigingCorrMatrix_mul_drift {C : Matrix n n ℝ} {P : Matrix n m ℝ}
    (hG : IsUnit (krigingGram C P)) : krigingCorrMatrix C P * P = 0 := by
  calc
    krigingCorrMatrix C P * P = C⁻¹ * (P - P * (krigingDriftMatrix C P * P)) := by
      rw [krigingCorrMatrix_def, Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    _ = 0 := by rw [krigingDriftMatrix_mul_self hG, Matrix.mul_one, sub_self, Matrix.mul_zero]

/-- **Left transpose-drift annihilation**: `Pᵀ * krigingCorrMatrix C P = 0` under `C.IsSymm`. -/
theorem transpose_mul_krigingCorrMatrix {C : Matrix n n ℝ} (hCsym : C.IsSymm)
    {P : Matrix n m ℝ} (hG : IsUnit (krigingGram C P)) : Pᵀ * krigingCorrMatrix C P = 0 := by
  rw [← (isSymm_krigingCorrMatrix hCsym P).eq, ← Matrix.transpose_mul,
    krigingCorrMatrix_mul_drift hG, Matrix.transpose_zero]

/-- **Complementary resolution of the identity**:
`P * krigingDriftMatrix C P + C * krigingCorrMatrix C P = 1` when `IsUnit C`. -/
theorem mul_krigingDriftMatrix_add_mul_krigingCorrMatrix {C : Matrix n n ℝ} (hC : IsUnit C)
    (P : Matrix n m ℝ) : P * krigingDriftMatrix C P + C * krigingCorrMatrix C P = 1 := by
  rw [krigingCorrMatrix_def, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (C.isUnit_iff_isUnit_det.mp hC), Matrix.one_mul, add_sub_cancel]

/-- **Nodal Kronecker delta of Moving Kriging**: `krigingShapeVec C P (P i) (C i) = Pi.single i 1`.
-/
theorem krigingShapeVec_row {C : Matrix n n ℝ} (hC : IsUnit C) (P : Matrix n m ℝ) (i : n) :
    krigingShapeVec C P (P i) (C i) = Pi.single i 1 := by
  have hPi : P i = Pi.single i (1 : ℝ) ᵥ* P := by ext k; simp
  have hCi : C i = Pi.single i (1 : ℝ) ᵥ* C := by ext j; simp
  calc
    krigingShapeVec C P (P i) (C i)
        = (Pi.single i (1 : ℝ) ᵥ* P) ᵥ* krigingDriftMatrix C P +
            (Pi.single i (1 : ℝ) ᵥ* C) ᵥ* krigingCorrMatrix C P := by
          rw [krigingShapeVec_def, ← hPi, ← hCi]
    _ = Pi.single i (1 : ℝ) ᵥ* (P * krigingDriftMatrix C P + C * krigingCorrMatrix C P) := by
          rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, Matrix.vecMul_add]
    _ = Pi.single i 1 := by
          rw [mul_krigingDriftMatrix_add_mul_krigingCorrMatrix hC P, Matrix.vecMul_one]

/-- **Unbiasedness of Moving Kriging**: `Pᵀ *ᵥ krigingShapeVec C P pVec cVec = pVec`. -/
theorem transpose_mulVec_krigingShapeVec {C : Matrix n n ℝ} {P : Matrix n m ℝ}
    (hG : IsUnit (krigingGram C P)) (pVec : m → ℝ) (cVec : n → ℝ) :
    Pᵀ *ᵥ krigingShapeVec C P pVec cVec = pVec := by
  rw [Matrix.mulVec_transpose, krigingShapeVec_def, Matrix.add_vecMul, Matrix.vecMul_vecMul,
    Matrix.vecMul_vecMul, krigingDriftMatrix_mul_self hG, krigingCorrMatrix_mul_drift hG,
    Matrix.vecMul_one, Matrix.vecMul_zero, add_zero]

/-- **Exact drift-column reproduction of Moving Kriging**:
`∑ j, krigingShapeVec C P pVec cVec j * P j k = pVec k`. -/
theorem sum_krigingShapeVec_mul_col {C : Matrix n n ℝ} {P : Matrix n m ℝ}
    (hG : IsUnit (krigingGram C P)) (pVec : m → ℝ) (cVec : n → ℝ) (k : m) :
    ∑ j : n, krigingShapeVec C P pVec cVec j * P j k = pVec k := by
  simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using
    congrFun (transpose_mulVec_krigingShapeVec hG pVec cVec) k

/-- **Exact linear-combination drift reproduction of Moving Kriging**:
`krigingShapeVec C P pVec cVec ⬝ᵥ (P *ᵥ β) = pVec ⬝ᵥ β`. -/
theorem krigingShapeVec_dotProduct_mulVec {C : Matrix n n ℝ} {P : Matrix n m ℝ}
    (hG : IsUnit (krigingGram C P)) (pVec : m → ℝ) (cVec : n → ℝ) (β : m → ℝ) :
    krigingShapeVec C P pVec cVec ⬝ᵥ (P *ᵥ β) = pVec ⬝ᵥ β := by
  rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, transpose_mulVec_krigingShapeVec hG]

/-- **Partition of unity for Moving Kriging** (general span form). -/
theorem sum_krigingShapeVec_eq_one {C : Matrix n n ℝ} {P : Matrix n m ℝ}
    (hG : IsUnit (krigingGram C P)) {pVec : m → ℝ} {cVec : n → ℝ} {β : m → ℝ}
    (hPβ : P *ᵥ β = 1) (hpβ : pVec ⬝ᵥ β = 1) :
    ∑ j : n, krigingShapeVec C P pVec cVec j = 1 := by
  calc
    ∑ j : n, krigingShapeVec C P pVec cVec j
        = krigingShapeVec C P pVec cVec ⬝ᵥ (1 : n → ℝ) := by simp [dotProduct]
    _ = krigingShapeVec C P pVec cVec ⬝ᵥ (P *ᵥ β) := by rw [hPβ]
    _ = 1 := (krigingShapeVec_dotProduct_mulVec hG pVec cVec β).trans hpβ

/-- **Partition of unity for Moving Kriging** (unit drift column form). -/
theorem sum_krigingShapeVec_eq_one_of_col {C : Matrix n n ℝ} {P : Matrix n m ℝ}
    (hG : IsUnit (krigingGram C P)) {pVec : m → ℝ} (cVec : n → ℝ) {k₀ : m}
    (hPcol : ∀ j : n, P j k₀ = 1) (hpcol : pVec k₀ = 1) :
    ∑ j : n, krigingShapeVec C P pVec cVec j = 1 := by
  simpa only [hPcol, mul_one, hpcol] using sum_krigingShapeVec_mul_col hG pVec cVec k₀

/-- **$C^\nu$ smoothness inheritance of Moving Kriging shape functions** along `pMap` and `cMap`. -/
theorem contDiff_krigingShapeVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Matrix n n ℝ) (P : Matrix n m ℝ) {ν : WithTop ℕ∞}
    {pMap : E → m → ℝ} {cMap : E → n → ℝ}
    (hp : ∀ k : m, ContDiff ℝ ν (fun x ↦ pMap x k))
    (hc : ∀ i : n, ContDiff ℝ ν (fun x ↦ cMap x i)) (j : n) :
    ContDiff ℝ ν (fun x ↦ krigingShapeVec C P (pMap x) (cMap x) j) := by
  have heq : (fun x ↦ krigingShapeVec C P (pMap x) (cMap x) j) =
      fun x ↦ (∑ k : m, pMap x k * krigingDriftMatrix C P k j) +
        ∑ i : n, cMap x i * krigingCorrMatrix C P i j := by
    ext x; simp [krigingShapeVec_apply, Matrix.vecMul, dotProduct]
  rw [heq]
  exact (ContDiff.sum fun k _ ↦ (hp k).mul contDiff_const).add
    (ContDiff.sum fun i _ ↦ (hc i).mul contDiff_const)

/-! #### Best Linear Unbiased Predictor (BLUP) Quadratic Optimality -/

private lemma mulVec_krigingShapeVec_sub_eq_mulVec {C : Matrix n n ℝ} (hCsym : C.IsSymm)
    (hC : IsUnit C) (P : Matrix n m ℝ) (pVec : m → ℝ) (cVec : n → ℝ) :
    C *ᵥ krigingShapeVec C P pVec cVec - cVec =
      P *ᵥ ((krigingGram C P)⁻¹ *ᵥ pVec - krigingDriftMatrix C P *ᵥ cVec) := by
  have hC_mul : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv _ (C.isUnit_iff_isUnit_det.mp hC)
  have hw₁ : pVec ᵥ* krigingDriftMatrix C P = (C⁻¹ * P * (krigingGram C P)⁻¹) *ᵥ pVec := by
    rw [← transpose_krigingDriftMatrix hCsym P, Matrix.mulVec_transpose]
  have hw₂ : cVec ᵥ* krigingCorrMatrix C P =
      (C⁻¹ * (1 - P * krigingDriftMatrix C P)) *ᵥ cVec := by
    rw [← krigingCorrMatrix_def, ← Matrix.mulVec_transpose, (isSymm_krigingCorrMatrix hCsym P).eq]
  have h₁ : C * (C⁻¹ * P * (krigingGram C P)⁻¹) = P * (krigingGram C P)⁻¹ := by
    rw [← Matrix.mul_assoc C, ← Matrix.mul_assoc C, hC_mul, Matrix.one_mul]
  have h₂ : C * (C⁻¹ * (1 - P * krigingDriftMatrix C P)) = 1 - P * krigingDriftMatrix C P := by
    rw [← Matrix.mul_assoc C, hC_mul, Matrix.one_mul]
  rw [krigingShapeVec_def, hw₁, hw₂, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, h₁, h₂, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.mulVec_sub]
  abel

/-- **BLUP Pythagorean variance decomposition**: if `C` is positive definite and `P.mulVec` is
injective, then for `w* = krigingShapeVec C P pVec cVec` and every unbiased `w : n → ℝ` with
`Pᵀ *ᵥ w = pVec`, `w ⬝ᵥ (C *ᵥ w) - 2 * (cVec ⬝ᵥ w)` equals the value at `w*` plus
`(w - w*) ⬝ᵥ (C *ᵥ (w - w*))`. -/
theorem krigingShapeVec_blup_variance_decomp {C : Matrix n n ℝ} (hC : C.PosDef)
    {P : Matrix n m ℝ} (hP : Function.Injective P.mulVec)
    {pVec : m → ℝ} (cVec : n → ℝ) {w : n → ℝ} (hw : Pᵀ *ᵥ w = pVec) :
    let wStar := krigingShapeVec C P pVec cVec
    w ⬝ᵥ (C *ᵥ w) - 2 * (cVec ⬝ᵥ w) =
      (wStar ⬝ᵥ (C *ᵥ wStar) - 2 * (cVec ⬝ᵥ wStar)) + (w - wStar) ⬝ᵥ (C *ᵥ (w - wStar)) := by
  intro wStar
  have hCsym : C.IsSymm := Matrix.isHermitian_iff_isSymm.mp hC.isHermitian
  have hwStar : Pᵀ *ᵥ wStar = pVec :=
    transpose_mulVec_krigingShapeVec (isUnit_krigingGram hC hP) pVec cVec
  let d : n → ℝ := w - wStar
  have hd_ker : d ᵥ* P = 0 := by
    rw [← Matrix.mulVec_transpose, Matrix.mulVec_sub, hw, hwStar, sub_self]
  have horth : d ⬝ᵥ (C *ᵥ wStar) = cVec ⬝ᵥ d := by
    have hdiff : d ⬝ᵥ (C *ᵥ wStar - cVec) = 0 := by
      rw [mulVec_krigingShapeVec_sub_eq_mulVec hCsym hC.isUnit P pVec cVec, dotProduct_mulVec,
        hd_ker, zero_dotProduct]
    rw [dotProduct_sub, sub_eq_zero] at hdiff
    rw [hdiff, dotProduct_comm]
  have hsym_cross : wStar ⬝ᵥ (C *ᵥ d) = cVec ⬝ᵥ d := by
    calc
      wStar ⬝ᵥ (C *ᵥ d) = (wStar ᵥ* C) ⬝ᵥ d := dotProduct_mulVec wStar C d
      _ = (C *ᵥ wStar) ⬝ᵥ d := by rw [← Matrix.mulVec_transpose, hCsym.eq]
      _ = cVec ⬝ᵥ d := (dotProduct_comm _ _).trans horth
  calc
    w ⬝ᵥ (C *ᵥ w) - 2 * (cVec ⬝ᵥ w)
        = (wStar + d) ⬝ᵥ (C *ᵥ (wStar + d)) - 2 * (cVec ⬝ᵥ (wStar + d)) := by
          rw [add_sub_cancel]
    _ = wStar ⬝ᵥ (C *ᵥ wStar) + wStar ⬝ᵥ (C *ᵥ d) + d ⬝ᵥ (C *ᵥ wStar) + d ⬝ᵥ (C *ᵥ d) -
          2 * (cVec ⬝ᵥ wStar + cVec ⬝ᵥ d) := by
          simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct]; ring
    _ = (wStar ⬝ᵥ (C *ᵥ wStar) - 2 * (cVec ⬝ᵥ wStar)) + d ⬝ᵥ (C *ᵥ d) := by
          rw [hsym_cross, horth]; ring

/-- **BLUP quadratic minimization**: `krigingShapeVec C P pVec cVec` minimizes
`w ↦ w ⬝ᵥ (C *ᵥ w) - 2 * (cVec ⬝ᵥ w)` over all unbiased `Pᵀ *ᵥ w = pVec`. -/
theorem krigingShapeVec_blup_le {C : Matrix n n ℝ} (hC : C.PosDef)
    {P : Matrix n m ℝ} (hP : Function.Injective P.mulVec)
    {pVec : m → ℝ} (cVec : n → ℝ) {w : n → ℝ} (hw : Pᵀ *ᵥ w = pVec) :
    krigingShapeVec C P pVec cVec ⬝ᵥ (C *ᵥ krigingShapeVec C P pVec cVec) -
        2 * (cVec ⬝ᵥ krigingShapeVec C P pVec cVec) ≤ w ⬝ᵥ (C *ᵥ w) - 2 * (cVec ⬝ᵥ w) := by
  rw [krigingShapeVec_blup_variance_decomp hC hP cVec hw]
  have hnonneg :
      0 ≤ (w - krigingShapeVec C P pVec cVec) ⬝ᵥ (C *ᵥ (w - krigingShapeVec C P pVec cVec)) := by
    simpa using hC.posSemidef.dotProduct_mulVec_nonneg (w - krigingShapeVec C P pVec cVec)
  linarith

/-- **Strict BLUP optimality**: strict inequality holds whenever `w ≠ krigingShapeVec C P pVec cVec`
and `Pᵀ *ᵥ w = pVec`. -/
theorem krigingShapeVec_blup_lt_of_ne {C : Matrix n n ℝ} (hC : C.PosDef)
    {P : Matrix n m ℝ} (hP : Function.Injective P.mulVec)
    {pVec : m → ℝ} (cVec : n → ℝ) {w : n → ℝ} (hw : Pᵀ *ᵥ w = pVec)
    (hne : w ≠ krigingShapeVec C P pVec cVec) :
    krigingShapeVec C P pVec cVec ⬝ᵥ (C *ᵥ krigingShapeVec C P pVec cVec) -
        2 * (cVec ⬝ᵥ krigingShapeVec C P pVec cVec) < w ⬝ᵥ (C *ᵥ w) - 2 * (cVec ⬝ᵥ w) := by
  rw [krigingShapeVec_blup_variance_decomp hC hP cVec hw]
  have hpos :
      0 < (w - krigingShapeVec C P pVec cVec) ⬝ᵥ (C *ᵥ (w - krigingShapeVec C P pVec cVec)) := by
    simpa using hC.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  linarith

end KrigingOperators

section KrigingBlupExistsUnique

variable {n m : Type*} [Fintype n] [Fintype m]

/-- **Unique BLUP minimizer theorem**: there exists a unique minimizer of
`w ↦ w ⬝ᵥ (C *ᵥ w) - 2 * (cVec ⬝ᵥ w)` over `{w : n → ℝ | Pᵀ *ᵥ w = pVec}`. -/
theorem existsUnique_krigingShapeVec_blup {C : Matrix n n ℝ} (hC : C.PosDef)
    {P : Matrix n m ℝ} (hP : Function.Injective P.mulVec) (pVec : m → ℝ) (cVec : n → ℝ) :
    ∃! wStar : n → ℝ, wStar ∈ {w : n → ℝ | Pᵀ *ᵥ w = pVec} ∧
      ∀ w ∈ {w : n → ℝ | Pᵀ *ᵥ w = pVec},
        wStar ⬝ᵥ (C *ᵥ wStar) - 2 * (cVec ⬝ᵥ wStar) ≤ w ⬝ᵥ (C *ᵥ w) - 2 * (cVec ⬝ᵥ w) := by
  classical
  refine ⟨krigingShapeVec C P pVec cVec,
    ⟨transpose_mulVec_krigingShapeVec (isUnit_krigingGram hC hP) pVec cVec,
      fun w hw ↦ krigingShapeVec_blup_le hC hP cVec hw⟩, ?_⟩
  rintro w ⟨hw_unb, hw_min⟩
  by_contra hne
  linarith [krigingShapeVec_blup_lt_of_ne hC hP cVec hw_unb hne,
    hw_min (krigingShapeVec C P pVec cVec)
      (transpose_mulVec_krigingShapeVec (isUnit_krigingGram hC hP) pVec cVec)]

end KrigingBlupExistsUnique

/-! ### 3. Exact Schur-Complement Equivalence (`MKI = RPI`) and Separation Witnesses -/

section SchurEquivalence

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- **Schur-complement determinant formula for `rpiSaddleMatrix`**: when `C` is invertible,
`(rpiSaddleMatrix C P).det = (-1) ^ Fintype.card m * C.det * (krigingGram C P).det`. -/
theorem det_rpiSaddleMatrix_of_isUnit {C : Matrix n n ℝ} (hC : IsUnit C) (P : Matrix n m ℝ) :
    (rpiSaddleMatrix C P).det = (-1 : ℝ) ^ Fintype.card m * C.det * (krigingGram C P).det := by
  cases hC.nonempty_invertible
  rw [rpiSaddleMatrix_def, Matrix.det_fromBlocks₁₁, invOf_eq_nonsing_inv, ← krigingGram_def,
    zero_sub, Matrix.det_neg]; ring

/-- **Nonsingularity equivalence**: when `C` is invertible, `rpiSaddleMatrix C P` is invertible if
and only if `krigingGram C P` is invertible. -/
theorem isUnit_rpiSaddleMatrix_iff_isUnit_krigingGram {C : Matrix n n ℝ} (hC : IsUnit C)
    (P : Matrix n m ℝ) : IsUnit (rpiSaddleMatrix C P) ↔ IsUnit (krigingGram C P) := by
  rw [(rpiSaddleMatrix C P).isUnit_iff_isUnit_det, (krigingGram C P).isUnit_iff_isUnit_det,
    det_rpiSaddleMatrix_of_isUnit hC P]
  exact ((IsUnit.pow _ isUnit_neg_one).mul (C.isUnit_iff_isUnit_det.mp hC)).mul_left_iff

/-- **Explicit Schur-complement block inverse of `rpiSaddleMatrix C P`** under `C.IsSymm`,
`IsUnit C`, and `IsUnit (krigingGram C P)`. -/
theorem rpiSaddleMatrix_inv_eq_fromBlocks {C : Matrix n n ℝ} (hCsym : C.IsSymm) (hC : IsUnit C)
    {P : Matrix n m ℝ} (hG : IsUnit (krigingGram C P)) :
    (rpiSaddleMatrix C P)⁻¹ =
      Matrix.fromBlocks (krigingCorrMatrix C P) (krigingDriftMatrix C P)ᵀ
        (krigingDriftMatrix C P) (-(krigingGram C P)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [rpiSaddleMatrix_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, add_zero]
  have h₁₁ : C * krigingCorrMatrix C P + P * krigingDriftMatrix C P = 1 := by
    rw [add_comm]; exact mul_krigingDriftMatrix_add_mul_krigingCorrMatrix hC P
  have h₁₂ : C * (krigingDriftMatrix C P)ᵀ + P * -(krigingGram C P)⁻¹ = 0 := by
    rw [transpose_krigingDriftMatrix hCsym P, ← Matrix.mul_assoc C, ← Matrix.mul_assoc C,
      Matrix.mul_nonsing_inv _ (C.isUnit_iff_isUnit_det.mp hC), Matrix.one_mul, Matrix.mul_neg,
      add_neg_cancel]
  have h₂₁ : Pᵀ * krigingCorrMatrix C P = 0 := transpose_mul_krigingCorrMatrix hCsym hG
  have h₂₂ : Pᵀ * (krigingDriftMatrix C P)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, krigingDriftMatrix_mul_self hG, Matrix.transpose_one]
  rw [h₁₁, h₁₂, h₂₁, h₂₂, Matrix.fromBlocks_one]

/-- **Headline Equivalence Theorem (`MKI = RPI`)**: under `C.IsSymm`, `IsUnit C`, and
`IsUnit (krigingGram C P)`, `krigingShapeVec C P pVec cVec = rpiShapeVec C P cVec pVec` for all
`pVec` and `cVec`. -/
theorem krigingShapeVec_eq_rpiShapeVec {C : Matrix n n ℝ} (hCsym : C.IsSymm) (hC : IsUnit C)
    {P : Matrix n m ℝ} (hG : IsUnit (krigingGram C P)) (pVec : m → ℝ) (cVec : n → ℝ) :
    krigingShapeVec C P pVec cVec = rpiShapeVec C P cVec pVec := by
  ext j
  rw [rpiShapeVec_apply, rpiSaddleMatrix_inv_eq_fromBlocks hCsym hC hG, sum_elim_vecMul_fromBlocks]
  simp only [Sum.elim_inl, Pi.add_apply, add_comm, krigingShapeVec_apply]

/-- Specialization of `krigingShapeVec_eq_rpiShapeVec` under `C.PosDef` and `P.mulVec`
injectivity. -/
theorem krigingShapeVec_eq_rpiShapeVec_of_posDef {C : Matrix n n ℝ} (hC : C.PosDef)
    {P : Matrix n m ℝ} (hP : Function.Injective P.mulVec) (pVec : m → ℝ) (cVec : n → ℝ) :
    krigingShapeVec C P pVec cVec = rpiShapeVec C P cVec pVec :=
  krigingShapeVec_eq_rpiShapeVec (Matrix.isHermitian_iff_isSymm.mp hC.isHermitian)
    hC.isUnit (isUnit_krigingGram hC hP) pVec cVec

/-- **Fréchet-derivative equivalence of Moving Kriging and RPI** along spatial maps `pMap`, `cMap`.
-/
theorem fderiv_krigingShapeVec_eq_fderiv_rpiShapeVec {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {C : Matrix n n ℝ} (hCsym : C.IsSymm) (hC : IsUnit C)
    {P : Matrix n m ℝ} (hG : IsUnit (krigingGram C P))
    (pMap : E → m → ℝ) (cMap : E → n → ℝ) (j : n) (z : E) :
    fderiv ℝ (fun x ↦ krigingShapeVec C P (pMap x) (cMap x) j) z =
      fderiv ℝ (fun x ↦ rpiShapeVec C P (cMap x) (pMap x) j) z := by
  congr 1; ext x
  exact congrFun (krigingShapeVec_eq_rpiShapeVec hCsym hC hG (pMap x) (cMap x)) j

/-- **Euclidean-gradient equivalence of Moving Kriging and RPI** on `EuclideanSpace ℝ (Fin d)`. -/
theorem gradient_krigingShapeVec_eq_gradient_rpiShapeVec {d : ℕ} {C : Matrix n n ℝ}
    (hCsym : C.IsSymm) (hC : IsUnit C) {P : Matrix n m ℝ} (hG : IsUnit (krigingGram C P))
    (pMap : EuclideanSpace ℝ (Fin d) → m → ℝ) (cMap : EuclideanSpace ℝ (Fin d) → n → ℝ)
    (j : n) (z : EuclideanSpace ℝ (Fin d)) :
    gradient (fun x ↦ krigingShapeVec C P (pMap x) (cMap x) j) z =
      gradient (fun x ↦ rpiShapeVec C P (cMap x) (pMap x) j) z := by
  simp only [gradient, fderiv_krigingShapeVec_eq_fderiv_rpiShapeVec hCsym hC hG pMap cMap j z]

end SchurEquivalence

/-! ### 4. Concrete Positive and Negative Separation Witnesses -/

section Witnesses

private def coupledTwoByTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else 1

private lemma posDef_coupledTwoByTwo : coupledTwoByTwo.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j; simp [coupledTwoByTwo, eq_comm]
  · have hquad : star x ⬝ᵥ (coupledTwoByTwo *ᵥ x) = x 0 ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2 := by
      simp only [coupledTwoByTwo, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
        star_trivial, ↓reduceIte, Fin.isValue]
      norm_num; ring
    rw [hquad]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hboth; push Not at hboth; apply hx; ext i; fin_cases i <;> simp [hboth.1, hboth.2]
    rcases hne with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0), sq_nonneg (x 0 + x 1)]

/-- **Positive `Fin 2` / `Fin 1` witness**: coupled SPD `C` and constant drift `P` (via `Matrix.of`)
jointly satisfying `C.PosDef`, `P.mulVec` injectivity, `krigingShapeVec = rpiShapeVec`, and exact
partition of unity. -/
theorem exists_movingKriging_fin_two :
    ∃ (C : Matrix (Fin 2) (Fin 2) ℝ) (P : Matrix (Fin 2) (Fin 1) ℝ),
      C.PosDef ∧ Function.Injective P.mulVec ∧ IsUnit (krigingGram C P) ∧
        IsUnit (rpiSaddleMatrix C P) ∧
        ∀ cVec : Fin 2 → ℝ,
          krigingShapeVec C P (fun _ ↦ 1) cVec = rpiShapeVec C P cVec (fun _ ↦ 1) ∧
            ∑ j : Fin 2, krigingShapeVec C P (fun _ ↦ 1) cVec j = 1 := by
  let P : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  have hPinj : Function.Injective P.mulVec := by
    intro u v huv
    have h0 : (P *ᵥ u) 0 = (P *ᵥ v) 0 := congrFun huv 0
    simp only [P, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, one_mul] at h0
    ext k; fin_cases k; exact h0
  have hC := posDef_coupledTwoByTwo
  have hG := isUnit_krigingGram hC hPinj
  refine ⟨coupledTwoByTwo, P, hC, hPinj, hG,
    (isUnit_rpiSaddleMatrix_iff_isUnit_krigingGram hC.isUnit P).mpr hG,
    fun cVec ↦ ⟨krigingShapeVec_eq_rpiShapeVec_of_posDef hC hPinj (fun _ ↦ 1) cVec,
      sum_krigingShapeVec_eq_one_of_col (k₀ := 0) hG cVec (fun _ ↦ rfl) rfl⟩⟩

/-- **Negative separation witness on `Fin 2`**: for the same SPD matrix $C$ and `cVec = (1, 1)`,
the unenriched RBF weight vector `cVec ᵥ* C⁻¹` sums to `2 / 3 ≠ 1`, failing constant reproduction.
-/
theorem exists_unenriched_rbf_sum_ne_one_fin_two :
    ∃ (C : Matrix (Fin 2) (Fin 2) ℝ) (cVec : Fin 2 → ℝ),
      C.PosDef ∧ (∑ j : Fin 2, (cVec ᵥ* C⁻¹) j = 2 / 3) ∧
        ∑ j : Fin 2, (cVec ᵥ* C⁻¹) j ≠ 1 := by
  let Cinv : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then (2 / 3 : ℝ) else (-1 / 3 : ℝ)
  have hinv : coupledTwoByTwo⁻¹ = Cinv := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [coupledTwoByTwo, Cinv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  refine ⟨coupledTwoByTwo, fun _ ↦ 1, posDef_coupledTwoByTwo, ?_, ?_⟩
  · rw [hinv]; simp [Cinv, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; norm_num
  · rw [hinv]; simp [Cinv, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; norm_num

end Witnesses

end PaperLib.MovingKriging
