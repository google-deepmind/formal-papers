module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Normed.Algebra.QuaternionExponential

import TauCeti.Analysis.Fourier.LpSpace

/-!
# The Two-Sided Quaternionic Fourier Transform

This file develops the two-sided Quaternionic Fourier Transform (QFT) on
`EuclideanSpace ℝ (Fin 2)` with values in Hamilton's quaternions `ℍ := Quaternion ℝ`:

`twoSidedQFT f ω = ∫ x, exp (-(2π x₀ ω₀) • i) * f x * exp (-(2π x₁ ω₁) • j)`.

The involution `q ↦ i * q * j` splits `ℍ` orthogonally into `±1` eigenspaces via
`splitEquiv : ℍ ≃ₗᵢ[ℝ] WithLp 2 (ℂ × ℂ)`, diagonalizing `twoSidedQFT` into two classical 2D
complex Fourier transforms (with second-coordinate reflection on the `+` component). From this we
derive Plancherel's theorem on `L¹ ∩ L²`, the unitary `L²` extension `twoSidedQFTL2`, a.e. and
pointwise inversion, the Schwartz automorphism `twoSidedQFTSchwartz`, and the quaternionic `L²`
inner product with Cauchy–Schwarz.

## Main declarations

* `Quaternion.quatI`, `Quaternion.quatJ`, `Quaternion.quatK`, `Quaternion.exp_smul_quatI`,
  `Quaternion.exp_smul_quatJ`: imaginary units and exponential phase calculus.
* `Quaternion.splitPlusCLM`, `Quaternion.splitMinusCLM`, `Quaternion.basisPlus`,
  `Quaternion.basisMinus`, `Quaternion.splitEquiv`, `Quaternion.splitPlusCLM_exp_mul_exp`,
  `Quaternion.splitMinusCLM_exp_mul_exp`: complex splitting and phase intertwining.
* `Quaternion.reflectSnd`: measure-preserving reflection isometry `(x₀, x₁) ↦ (x₀, -x₁)`.
* `Quaternion.twoSidedQFT`, `Quaternion.twoSidedQFTInv`, `Quaternion.splitPlusCLM_twoSidedQFT`,
  `Quaternion.splitMinusCLM_twoSidedQFT`, `Quaternion.splitPlusCLM_twoSidedQFTInv`,
  `Quaternion.splitMinusCLM_twoSidedQFTInv`: two-sided QFT, inverse, and complex splitting.
* `Quaternion.twoSidedQFTL2`, `Quaternion.eLpNorm_twoSidedQFT_two_eq`,
  `Quaternion.integral_norm_twoSidedQFT_sq`, `Quaternion.twoSidedQFTInv_twoSidedQFT_ae`,
  `Quaternion.twoSidedQFTInv_twoSidedQFT_of_continuous`, `Quaternion.twoSidedQFTSchwartz`:
  unitary `L²` extension, Plancherel, inversion, and Schwartz automorphism.
* `Quaternion.quatL2Inner`, `Quaternion.norm_integral_star_mul_sq_le`,
  `Quaternion.norm_quatL2Inner_sq_le`, `Quaternion.twoSidedQFT_gaussian`,
  `Quaternion.exists_exp_mul_exp_ne_mul_mul`: `L²` inner product, Cauchy–Schwarz, and witnesses.

## References

* Youssef El Haoui, Said Fahlaoui, *The uncertainty principle for the two-sided quaternion
  Fourier transform*, arXiv:1710.01131 (2017) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter
open scoped Quaternion FourierTransform RealInnerProductSpace SchwartzMap ENNReal

namespace Quaternion

/-! ### 1. Imaginary units and exponential phase calculus -/

/-- The imaginary quaternion unit `i = ⟨0, 1, 0, 0⟩`. -/
def quatI : ℍ := ⟨0, 1, 0, 0⟩

/-- The imaginary quaternion unit `j = ⟨0, 0, 1, 0⟩`. -/
def quatJ : ℍ := ⟨0, 0, 1, 0⟩

/-- The imaginary quaternion unit `k = ⟨0, 0, 0, 1⟩`. -/
def quatK : ℍ := ⟨0, 0, 0, 1⟩

theorem quatI_def : quatI = ⟨0, 1, 0, 0⟩ := (rfl)

theorem quatJ_def : quatJ = ⟨0, 0, 1, 0⟩ := (rfl)

theorem quatK_def : quatK = ⟨0, 0, 0, 1⟩ := (rfl)

@[simp] theorem re_quatI : quatI.re = 0 := (rfl)

@[simp] theorem imI_quatI : quatI.imI = 1 := (rfl)

@[simp] theorem imJ_quatI : quatI.imJ = 0 := (rfl)

@[simp] theorem imK_quatI : quatI.imK = 0 := (rfl)

@[simp] theorem re_quatJ : quatJ.re = 0 := (rfl)

@[simp] theorem imI_quatJ : quatJ.imI = 0 := (rfl)

@[simp] theorem imJ_quatJ : quatJ.imJ = 1 := (rfl)

@[simp] theorem imK_quatJ : quatJ.imK = 0 := (rfl)

@[simp] theorem re_quatK : quatK.re = 0 := (rfl)

@[simp] theorem imI_quatK : quatK.imI = 0 := (rfl)

@[simp] theorem imJ_quatK : quatK.imJ = 0 := (rfl)

@[simp] theorem imK_quatK : quatK.imK = 1 := (rfl)

@[simp] theorem quatI_mul_quatI : quatI * quatI = -1 := by ext <;> simp

@[simp] theorem quatJ_mul_quatJ : quatJ * quatJ = -1 := by ext <;> simp

@[simp] theorem quatK_mul_quatK : quatK * quatK = -1 := by ext <;> simp

@[simp] theorem quatI_mul_quatJ : quatI * quatJ = quatK := by ext <;> simp

@[simp] theorem quatJ_mul_quatI : quatJ * quatI = -quatK := by ext <;> simp

@[simp] theorem quatJ_mul_quatK : quatJ * quatK = quatI := by ext <;> simp

@[simp] theorem quatK_mul_quatJ : quatK * quatJ = -quatI := by ext <;> simp

@[simp] theorem quatK_mul_quatI : quatK * quatI = quatJ := by ext <;> simp

@[simp] theorem quatI_mul_quatK : quatI * quatK = -quatJ := by ext <;> simp

@[simp] theorem star_quatI : star quatI = -quatI := by ext <;> simp

@[simp] theorem star_quatJ : star quatJ = -quatJ := by ext <;> simp

@[simp] theorem star_quatK : star quatK = -quatK := by ext <;> simp

private lemma norm_eq_one_of_normSq_eq_one {q : ℍ} (h : normSq q = 1) : ‖q‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_self, h, Real.sqrt_one]

@[simp] theorem norm_quatI : ‖quatI‖ = 1 := norm_eq_one_of_normSq_eq_one (by simp [normSq_def'])

@[simp] theorem norm_quatJ : ‖quatJ‖ = 1 := norm_eq_one_of_normSq_eq_one (by simp [normSq_def'])

@[simp] theorem norm_quatK : ‖quatK‖ = 1 := norm_eq_one_of_normSq_eq_one (by simp [normSq_def'])

private lemma exp_smul_of_re_eq_zero_of_norm_eq_one {u : ℍ} (hre : u.re = 0) (hnorm : ‖u‖ = 1)
    (θ : ℝ) : NormedSpace.exp (θ • u) = ↑(Real.cos θ) + Real.sin θ • u := by
  rw [exp_of_re_eq_zero (θ • u) (by simp [hre]), norm_smul, Real.norm_eq_abs, hnorm, mul_one,
    Real.cos_abs, smul_smul]
  congr 2
  rcases lt_trichotomy θ 0 with hlt | rfl | hgt
  · rw [abs_of_neg hlt, Real.sin_neg]; field_simp [hlt.ne]
  · simp
  · rw [abs_of_pos hgt]; field_simp [hgt.ne']

/-- Euler's formula for the quaternion exponential along `quatI`. -/
theorem exp_smul_quatI (θ : ℝ) :
    NormedSpace.exp (θ • quatI) = ↑(Real.cos θ) + Real.sin θ • quatI :=
  exp_smul_of_re_eq_zero_of_norm_eq_one re_quatI norm_quatI θ

/-- Euler's formula for the quaternion exponential along `quatJ`. -/
theorem exp_smul_quatJ (θ : ℝ) :
    NormedSpace.exp (θ • quatJ) = ↑(Real.cos θ) + Real.sin θ • quatJ :=
  exp_smul_of_re_eq_zero_of_norm_eq_one re_quatJ norm_quatJ θ

/-- Unit-norm property of the quaternion exponential along `quatI`. -/
theorem norm_exp_smul_quatI (θ : ℝ) : ‖NormedSpace.exp (θ • quatI)‖ = 1 := by simp

/-- Unit-norm property of the quaternion exponential along `quatJ`. -/
theorem norm_exp_smul_quatJ (θ : ℝ) : ‖NormedSpace.exp (θ • quatJ)‖ = 1 := by simp

/-- Additivity of the quaternion exponential along `quatI`. -/
theorem exp_smul_quatI_add (θ₁ θ₂ : ℝ) :
    NormedSpace.exp ((θ₁ + θ₂) • quatI) =
      NormedSpace.exp (θ₁ • quatI) * NormedSpace.exp (θ₂ • quatI) := by
  ext <;> simp [exp_smul_quatI, Real.cos_add, Real.sin_add]; ring

/-- Additivity of the quaternion exponential along `quatJ`. -/
theorem exp_smul_quatJ_add (θ₁ θ₂ : ℝ) :
    NormedSpace.exp ((θ₁ + θ₂) • quatJ) =
      NormedSpace.exp (θ₁ • quatJ) * NormedSpace.exp (θ₂ • quatJ) := by
  ext <;> simp [exp_smul_quatJ, Real.cos_add, Real.sin_add]; ring

/-- Negation of the phase along `quatI` corresponds to quaternion conjugation. -/
theorem exp_smul_quatI_neg (θ : ℝ) :
    NormedSpace.exp ((-θ) • quatI) = star (NormedSpace.exp (θ • quatI)) := by
  rw [exp_smul_quatI, exp_smul_quatI]; ext <;> simp

/-- Negation of the phase along `quatJ` corresponds to quaternion conjugation. -/
theorem exp_smul_quatJ_neg (θ : ℝ) :
    NormedSpace.exp ((-θ) • quatJ) = star (NormedSpace.exp (θ • quatJ)) := by
  rw [exp_smul_quatJ, exp_smul_quatJ]; ext <;> simp

/-! ### 2. Orthogonal complex splitting and reflection isometry -/

private lemma eq_of_sq_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) :
    a = b := by nlinarith

private lemma le_of_sq_add_sq_eq {a b c : ℝ} (hc : 0 ≤ c) (h : a ^ 2 + b ^ 2 = c ^ 2) :
    a ≤ c := by nlinarith [sq_nonneg b]

private lemma norm_sq_split_components (q : ℍ) :
    ‖(⟨(q.re + q.imK) / Real.sqrt 2, (q.imI - q.imJ) / Real.sqrt 2⟩ : ℂ)‖ ^ 2 +
      ‖(⟨(q.re - q.imK) / Real.sqrt 2, (q.imI + q.imJ) / Real.sqrt 2⟩ : ℂ)‖ ^ 2 =
        ‖q‖ ^ 2 := by
  have hs : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt (by positivity), one_div]
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
    sq, ← normSq_eq_norm_mul_self, normSq_def']
  simp only [div_eq_mul_inv, ← sq, mul_pow, hs]; ring

/-- The `+1`-eigenspace projection `ℍ →L[ℝ] ℂ` for the involution `q ↦ i * q * j`. -/
noncomputable def splitPlusCLM : ℍ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun q ↦ ⟨(q.re + q.imK) / Real.sqrt 2, (q.imI - q.imJ) / Real.sqrt 2⟩
      map_add' := fun p q ↦ by apply Complex.ext <;> simp <;> ring
      map_smul' := fun r q ↦ by apply Complex.ext <;> simp <;> ring }
    1 fun q ↦ by
      rw [one_mul]; exact le_of_sq_add_sq_eq (norm_nonneg _) (norm_sq_split_components q)

/-- The `-1`-eigenspace projection `ℍ →L[ℝ] ℂ` for the involution `q ↦ i * q * j`. -/
noncomputable def splitMinusCLM : ℍ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun q ↦ ⟨(q.re - q.imK) / Real.sqrt 2, (q.imI + q.imJ) / Real.sqrt 2⟩
      map_add' := fun p q ↦ by apply Complex.ext <;> simp <;> ring
      map_smul' := fun r q ↦ by apply Complex.ext <;> simp <;> ring }
    1 fun q ↦ by
      rw [one_mul]
      exact le_of_sq_add_sq_eq (norm_nonneg _) (by rw [add_comm]; exact norm_sq_split_components q)

@[simp] theorem splitPlusCLM_apply (q : ℍ) :
    splitPlusCLM q = ⟨(q.re + q.imK) / Real.sqrt 2, (q.imI - q.imJ) / Real.sqrt 2⟩ := (rfl)

@[simp] theorem splitMinusCLM_apply (q : ℍ) :
    splitMinusCLM q = ⟨(q.re - q.imK) / Real.sqrt 2, (q.imI + q.imJ) / Real.sqrt 2⟩ := (rfl)

/-- Unit basis element `(1 / √2) • (1 + k)` generating the `+1`-eigenspace over `ℂ`. -/
noncomputable def basisPlus : ℍ := (1 / Real.sqrt 2 : ℝ) • (1 + quatK)

/-- Unit basis element `(1 / √2) • (1 - k)` generating the `-1`-eigenspace over `ℂ`. -/
noncomputable def basisMinus : ℍ := (1 / Real.sqrt 2 : ℝ) • (1 - quatK)

theorem basisPlus_def : basisPlus = (1 / Real.sqrt 2 : ℝ) • (1 + quatK) := (rfl)

theorem basisMinus_def : basisMinus = (1 / Real.sqrt 2 : ℝ) • (1 - quatK) := (rfl)

/-- Exact norm-squared decomposition for the orthogonal complex splitting of `ℍ`. -/
theorem norm_sq_eq_norm_splitPlus_sq_add_norm_splitMinus_sq (q : ℍ) :
    ‖q‖ ^ 2 = ‖splitPlusCLM q‖ ^ 2 + ‖splitMinusCLM q‖ ^ 2 :=
  (norm_sq_split_components q).symm

/-- Exact reconstruction of a quaternion from its `splitPlusCLM` and `splitMinusCLM` projections. -/
theorem eq_splitPlus_mul_basisPlus_add_splitMinus_mul_basisMinus (q : ℍ) :
    q = (splitPlusCLM q : ℍ) * basisPlus + (splitMinusCLM q : ℍ) * basisMinus := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  ext <;> simp [basisPlus, basisMinus] <;> field_simp [hne] <;> rw [hs] <;> ring

private lemma splitPlusCLM_coeComplex_mul_basisPlus (z : ℂ) :
    splitPlusCLM ((z : ℍ) * basisPlus) = z := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  apply Complex.ext <;> simp [basisPlus] <;> field_simp [hne] <;> rw [hs] <;> ring

private lemma splitPlusCLM_coeComplex_mul_basisMinus (z : ℂ) :
    splitPlusCLM ((z : ℍ) * basisMinus) = 0 := by apply Complex.ext <;> simp [basisMinus]

private lemma splitMinusCLM_coeComplex_mul_basisPlus (z : ℂ) :
    splitMinusCLM ((z : ℍ) * basisPlus) = 0 := by apply Complex.ext <;> simp [basisPlus]

private lemma splitMinusCLM_coeComplex_mul_basisMinus (z : ℂ) :
    splitMinusCLM ((z : ℍ) * basisMinus) = z := by apply Complex.ext <;> simp [basisMinus]

private noncomputable def mkRecombineCLM (b : ℍ)
    (hb : ∀ z : ℂ, ‖(z : ℍ) * b‖ ^ 2 = ‖z‖ ^ 2) : ℂ →L[ℝ] ℍ :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ (z : ℍ) * b
      map_add' := fun z w ↦ by simp [add_mul]
      map_smul' := fun r z ↦ by
        simp only [RingHom.id_apply]
        rw [Complex.real_smul, coeComplex_mul, coeComplex_coe, mul_assoc, coe_mul_eq_smul] }
    1 fun z ↦ by rw [one_mul]; exact (eq_of_sq_eq (norm_nonneg _) (norm_nonneg _) (hb z)).le

/-- Embedding of the `+1`-eigenspace `ℂ →L[ℝ] ℍ` sending `z ↦ (z : ℍ) * basisPlus`. -/
noncomputable def recombinePlusCLM : ℂ →L[ℝ] ℍ :=
  mkRecombineCLM basisPlus fun z ↦ by
    rw [norm_sq_eq_norm_splitPlus_sq_add_norm_splitMinus_sq,
      splitPlusCLM_coeComplex_mul_basisPlus, splitMinusCLM_coeComplex_mul_basisPlus]; simp

/-- Embedding of the `-1`-eigenspace `ℂ →L[ℝ] ℍ` sending `z ↦ (z : ℍ) * basisMinus`. -/
noncomputable def recombineMinusCLM : ℂ →L[ℝ] ℍ :=
  mkRecombineCLM basisMinus fun z ↦ by
    rw [norm_sq_eq_norm_splitPlus_sq_add_norm_splitMinus_sq,
      splitPlusCLM_coeComplex_mul_basisMinus, splitMinusCLM_coeComplex_mul_basisMinus]; simp

@[simp] theorem recombinePlusCLM_apply (z : ℂ) :
    recombinePlusCLM z = (z : ℍ) * basisPlus := (rfl)

@[simp] theorem recombineMinusCLM_apply (z : ℂ) :
    recombineMinusCLM z = (z : ℍ) * basisMinus := (rfl)

/-- The canonical orthogonal complex splitting `ℍ ≃ₗᵢ[ℝ] WithLp 2 (ℂ × ℂ)`. -/
noncomputable def splitEquiv : ℍ ≃ₗᵢ[ℝ] WithLp 2 (ℂ × ℂ) where
  toFun q := WithLp.toLp 2 (splitPlusCLM q, splitMinusCLM q)
  invFun p := (p.fst : ℍ) * basisPlus + (p.snd : ℍ) * basisMinus
  map_add' p q := WithLp.ofLp_injective 2 <|
    Prod.ext (splitPlusCLM.map_add p q) (splitMinusCLM.map_add p q)
  map_smul' r q := WithLp.ofLp_injective 2 <|
    Prod.ext (splitPlusCLM.map_smul r q) (splitMinusCLM.map_smul r q)
  left_inv q := (eq_splitPlus_mul_basisPlus_add_splitMinus_mul_basisMinus q).symm
  right_inv p := WithLp.ofLp_injective 2 <| Prod.ext
    (by change splitPlusCLM _ = p.fst; rw [map_add, splitPlusCLM_coeComplex_mul_basisPlus,
      splitPlusCLM_coeComplex_mul_basisMinus, add_zero])
    (by change splitMinusCLM _ = p.snd; rw [map_add, splitMinusCLM_coeComplex_mul_basisPlus,
      splitMinusCLM_coeComplex_mul_basisMinus, zero_add])
  norm_map' q := eq_of_sq_eq (norm_nonneg _) (norm_nonneg _) <| by
    change ‖WithLp.toLp 2 (splitPlusCLM q, splitMinusCLM q)‖ ^ 2 = ‖q‖ ^ 2
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact (norm_sq_eq_norm_splitPlus_sq_add_norm_splitMinus_sq q).symm

@[simp] theorem splitEquiv_apply (q : ℍ) :
    splitEquiv q = WithLp.toLp 2 (splitPlusCLM q, splitMinusCLM q) := (rfl)

@[simp] theorem splitEquiv_symm_apply (p : WithLp 2 (ℂ × ℂ)) :
    splitEquiv.symm p = (p.fst : ℍ) * basisPlus + (p.snd : ℍ) * basisMinus := (rfl)

private lemma eq_of_split_eq {p q : ℍ} (hP : splitPlusCLM p = splitPlusCLM q)
    (hM : splitMinusCLM p = splitMinusCLM q) : p = q :=
  splitEquiv.injective (WithLp.ofLp_injective 2 (Prod.ext hP hM))

/-- Intertwining of two-sided quaternion phase multiplication with `splitPlusCLM`. -/
theorem splitPlusCLM_exp_mul_exp (α β : ℝ) (q : ℍ) :
    splitPlusCLM (NormedSpace.exp (α • quatI) * q * NormedSpace.exp (β • quatJ)) =
      Complex.exp (((α - β : ℝ) : ℂ) * Complex.I) * splitPlusCLM q := by
  rw [exp_smul_quatI, exp_smul_quatJ, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  apply Complex.ext <;>
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Real.cos_sub, Real.sin_sub] <;> ring

/-- Intertwining of two-sided quaternion phase multiplication with `splitMinusCLM`. -/
theorem splitMinusCLM_exp_mul_exp (α β : ℝ) (q : ℍ) :
    splitMinusCLM (NormedSpace.exp (α • quatI) * q * NormedSpace.exp (β • quatJ)) =
      Complex.exp (((α + β : ℝ) : ℂ) * Complex.I) * splitMinusCLM q := by
  rw [exp_smul_quatI, exp_smul_quatJ, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  apply Complex.ext <;>
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Real.cos_add, Real.sin_add] <;> ring

/-- Reflection `(x₀, x₁) ↦ (x₀, -x₁)` as a linear isometry equivalence on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def reflectSnd :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![x 0, -x 1]
  invFun x := WithLp.toLp 2 ![x 0, -x 1]
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' r x := by ext i; fin_cases i <;> simp
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' x := eq_of_sq_eq (norm_nonneg _) (norm_nonneg _) <| by
    change ‖(WithLp.toLp 2 ![x 0, -x 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = ‖x‖ ^ 2
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

@[simp] theorem reflectSnd_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    reflectSnd x 0 = x 0 := (rfl)

@[simp] theorem reflectSnd_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    reflectSnd x 1 = -x 1 := (rfl)

@[simp] theorem reflectSnd_symm : reflectSnd.symm = reflectSnd := (rfl)

@[simp] theorem reflectSnd_involutive (x : EuclideanSpace ℝ (Fin 2)) :
    reflectSnd (reflectSnd x) = x := reflectSnd.left_inv x

/-- `reflectSnd` preserves the Euclidean norm on `EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_reflectSnd (x : EuclideanSpace ℝ (Fin 2)) : ‖reflectSnd x‖ = ‖x‖ :=
  reflectSnd.norm_map x

/-- `reflectSnd` preserves Lebesgue measure on `EuclideanSpace ℝ (Fin 2)`. -/
theorem measurePreserving_reflectSnd :
    MeasurePreserving reflectSnd (volume : Measure (EuclideanSpace ℝ (Fin 2))) volume :=
  reflectSnd.measurePreserving

/-! ### 3. Two-sided Quaternionic Fourier Transform and complex splitting -/

/-- The two-sided Quaternionic Fourier Transform on `EuclideanSpace ℝ (Fin 2)`:
`twoSidedQFT f ω = ∫ x, exp (-(2π x₀ ω₀) • i) * f x * exp (-(2π x₁ ω₁) • j)`. -/
noncomputable def twoSidedQFT (f : EuclideanSpace ℝ (Fin 2) → ℍ)
    (ω : EuclideanSpace ℝ (Fin 2)) : ℍ :=
  ∫ x : EuclideanSpace ℝ (Fin 2),
    NormedSpace.exp (-(2 * Real.pi * x 0 * ω 0) • quatI) * f x *
      NormedSpace.exp (-(2 * Real.pi * x 1 * ω 1) • quatJ)

/-- The inverse two-sided QFT on `EuclideanSpace ℝ (Fin 2)`:
`twoSidedQFTInv g x = ∫ ω, exp ((2π x₀ ω₀) • i) * g ω * exp ((2π x₁ ω₁) • j)`. -/
noncomputable def twoSidedQFTInv (g : EuclideanSpace ℝ (Fin 2) → ℍ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℍ :=
  ∫ ω : EuclideanSpace ℝ (Fin 2),
    NormedSpace.exp ((2 * Real.pi * x 0 * ω 0) • quatI) * g ω *
      NormedSpace.exp ((2 * Real.pi * x 1 * ω 1) • quatJ)

theorem twoSidedQFT_def (f : EuclideanSpace ℝ (Fin 2) → ℍ) (ω : EuclideanSpace ℝ (Fin 2)) :
    twoSidedQFT f ω = ∫ x : EuclideanSpace ℝ (Fin 2),
      NormedSpace.exp (-(2 * Real.pi * x 0 * ω 0) • quatI) * f x *
        NormedSpace.exp (-(2 * Real.pi * x 1 * ω 1) • quatJ) := (rfl)

theorem twoSidedQFTInv_def (g : EuclideanSpace ℝ (Fin 2) → ℍ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    twoSidedQFTInv g x = ∫ ω : EuclideanSpace ℝ (Fin 2),
      NormedSpace.exp ((2 * Real.pi * x 0 * ω 0) • quatI) * g ω *
        NormedSpace.exp ((2 * Real.pi * x 1 * ω 1) • quatJ) := (rfl)

private lemma continuous_exp_smul_coord {u : ℍ} (hre : u.re = 0) (hnorm : ‖u‖ = 1)
    (a : ℝ) (i : Fin 2) :
    Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ NormedSpace.exp ((a * x i) • u) := by
  have hc : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ a * x i :=
    continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i)
  have h : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
      ((Real.cos (a * x i) : ℝ) : ℍ) + Real.sin (a * x i) • u :=
    (Quaternion.continuous_coe.comp (Real.continuous_cos.comp hc)).add
      ((Real.continuous_sin.comp hc).smul continuous_const)
  simpa only [exp_smul_of_re_eq_zero_of_norm_eq_one hre hnorm] using h

private lemma integrable_qftIntegrand {f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf : Integrable f volume) (ω : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      NormedSpace.exp (-(2 * Real.pi * x 0 * ω 0) • quatI) * f x *
        NormedSpace.exp (-(2 * Real.pi * x 1 * ω 1) • quatJ)) volume := by
  have hL : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
      NormedSpace.exp (-(2 * Real.pi * x 0 * ω 0) • quatI) := by
    simpa only [neg_smul, show ∀ x : EuclideanSpace ℝ (Fin 2), -(2 * Real.pi * x 0 * ω 0) =
      -(2 * Real.pi * ω 0) * x 0 by intro; ring] using
      continuous_exp_smul_coord re_quatI norm_quatI (-(2 * Real.pi * ω 0)) 0
  have hR : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
      NormedSpace.exp (-(2 * Real.pi * x 1 * ω 1) • quatJ) := by
    simpa only [neg_smul, show ∀ x : EuclideanSpace ℝ (Fin 2), -(2 * Real.pi * x 1 * ω 1) =
      -(2 * Real.pi * ω 1) * x 1 by intro; ring] using
      continuous_exp_smul_coord re_quatJ norm_quatJ (-(2 * Real.pi * ω 1)) 1
  exact hf.norm.mono' ((hL.aestronglyMeasurable.mul hf.aestronglyMeasurable).mul
    hR.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by simp [norm_mul])

section QFTBasic

variable {f g : EuclideanSpace ℝ (Fin 2) → ℍ}

/-- The inverse two-sided QFT equals the forward two-sided QFT evaluated at `-x`. -/
theorem twoSidedQFTInv_eq_twoSidedQFT_neg (g : EuclideanSpace ℝ (Fin 2) → ℍ)
    (x : EuclideanSpace ℝ (Fin 2)) : twoSidedQFTInv g x = twoSidedQFT g (-x) :=
  integral_congr_ae (Eventually.of_forall fun ω ↦ by
    simp only [show 2 * Real.pi * x 0 * ω 0 = -(2 * Real.pi * ω 0 * (-x) 0) by
        simp only [PiLp.neg_apply]; ring,
      show 2 * Real.pi * x 1 * ω 1 = -(2 * Real.pi * ω 1 * (-x) 1) by
        simp only [PiLp.neg_apply]; ring, neg_smul])

/-- Additivity of the two-sided QFT on integrable functions. -/
theorem twoSidedQFT_add (hf : Integrable f volume) (hg : Integrable g volume)
    (ω : EuclideanSpace ℝ (Fin 2)) :
    twoSidedQFT (f + g) ω = twoSidedQFT f ω + twoSidedQFT g ω := by
  rw [twoSidedQFT_def, twoSidedQFT_def, twoSidedQFT_def,
    ← integral_add (integrable_qftIntegrand hf ω) (integrable_qftIntegrand hg ω)]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [mul_add, add_mul])

/-- Real homogeneity of the two-sided QFT. -/
theorem twoSidedQFT_smul (c : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℍ)
    (ω : EuclideanSpace ℝ (Fin 2)) : twoSidedQFT (c • f) ω = c • twoSidedQFT f ω := by
  rw [twoSidedQFT_def, twoSidedQFT_def, ← integral_smul]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp)

/-- The `L¹ → L^∞` bound `‖twoSidedQFT f ω‖ ≤ ∫ x, ‖f x‖`. -/
theorem norm_twoSidedQFT_le (f : EuclideanSpace ℝ (Fin 2) → ℍ)
    (ω : EuclideanSpace ℝ (Fin 2)) :
    ‖twoSidedQFT f ω‖ ≤ ∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ := by
  rw [twoSidedQFT_def]
  exact (norm_integral_le_integral_norm _).trans_eq
    (integral_congr_ae (Eventually.of_forall fun x ↦ by simp [norm_mul]))

/-- Almost-everywhere equal functions have the same two-sided QFT. -/
theorem twoSidedQFT_congr_ae (h : f =ᵐ[volume] g) (ω : EuclideanSpace ℝ (Fin 2)) :
    twoSidedQFT f ω = twoSidedQFT g ω := by
  rw [twoSidedQFT_def, twoSidedQFT_def]
  exact integral_congr_ae (h.mono fun x hx ↦ by dsimp only; rw [hx])

/-- Almost-everywhere equal functions have the same inverse two-sided QFT. -/
theorem twoSidedQFTInv_congr_ae (h : f =ᵐ[volume] g) (x : EuclideanSpace ℝ (Fin 2)) :
    twoSidedQFTInv f x = twoSidedQFTInv g x := by
  rw [twoSidedQFTInv_eq_twoSidedQFT_neg, twoSidedQFTInv_eq_twoSidedQFT_neg]
  exact twoSidedQFT_congr_ae h (-x)

/-- Complex splitting of `twoSidedQFT` on the `+1`-eigenspace. -/
theorem splitPlusCLM_twoSidedQFT (hf : Integrable f volume) (ω : EuclideanSpace ℝ (Fin 2)) :
    splitPlusCLM (twoSidedQFT f ω) = 𝓕 (fun x ↦ splitPlusCLM (f x)) (reflectSnd ω) := by
  rw [twoSidedQFT_def, ← splitPlusCLM.integral_comp_comm (integrable_qftIntegrand hf ω),
    Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [splitPlusCLM_exp_mul_exp, smul_eq_mul]
  refine congrArg (· * splitPlusCLM (f x)) (congrArg Complex.exp (congrArg (· * Complex.I)
    (congrArg Complex.ofReal ?_)))
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, reflectSnd_apply_zero, reflectSnd_apply_one]; ring

/-- Complex splitting of `twoSidedQFT` on the `-1`-eigenspace. -/
theorem splitMinusCLM_twoSidedQFT (hf : Integrable f volume) (ω : EuclideanSpace ℝ (Fin 2)) :
    splitMinusCLM (twoSidedQFT f ω) = 𝓕 (fun x ↦ splitMinusCLM (f x)) ω := by
  rw [twoSidedQFT_def, ← splitMinusCLM.integral_comp_comm (integrable_qftIntegrand hf ω),
    Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [splitMinusCLM_exp_mul_exp, smul_eq_mul]
  refine congrArg (· * splitMinusCLM (f x)) (congrArg Complex.exp (congrArg (· * Complex.I)
    (congrArg Complex.ofReal ?_)))
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring

/-- Complex splitting of `twoSidedQFTInv` on the `+1`-eigenspace. -/
theorem splitPlusCLM_twoSidedQFTInv (hg : Integrable g volume)
    (x : EuclideanSpace ℝ (Fin 2)) :
    splitPlusCLM (twoSidedQFTInv g x) = 𝓕⁻ (fun ω ↦ splitPlusCLM (g ω)) (reflectSnd x) := by
  rw [twoSidedQFTInv_eq_twoSidedQFT_neg, splitPlusCLM_twoSidedQFT hg (-x), map_neg,
    ← Real.fourierInv_eq_fourier_neg]

/-- Complex splitting of `twoSidedQFTInv` on the `-1`-eigenspace. -/
theorem splitMinusCLM_twoSidedQFTInv (hg : Integrable g volume) (x : EuclideanSpace ℝ (Fin 2)) :
    splitMinusCLM (twoSidedQFTInv g x) = 𝓕⁻ (fun ω ↦ splitMinusCLM (g ω)) x := by
  rw [twoSidedQFTInv_eq_twoSidedQFT_neg, splitMinusCLM_twoSidedQFT hg (-x),
    ← Real.fourierInv_eq_fourier_neg]

/-- The two-sided QFT of an integrable function is continuous. -/
theorem continuous_twoSidedQFT (hf : Integrable f volume) : Continuous (twoSidedQFT f) := by
  rw [show twoSidedQFT f = fun ω ↦
      recombinePlusCLM (𝓕 (fun x ↦ splitPlusCLM (f x)) (reflectSnd ω)) +
        recombineMinusCLM (𝓕 (fun x ↦ splitMinusCLM (f x)) ω) from funext fun ω ↦ by
    rw [eq_splitPlus_mul_basisPlus_add_splitMinus_mul_basisMinus (twoSidedQFT f ω),
      splitPlusCLM_twoSidedQFT hf ω, splitMinusCLM_twoSidedQFT hf ω]; rfl]
  exact (recombinePlusCLM.continuous.comp
      ((splitPlusCLM.integrable_comp hf).continuous_fourier.comp reflectSnd.continuous)).add
    (recombineMinusCLM.continuous.comp (splitMinusCLM.integrable_comp hf).continuous_fourier)

/-- The inverse two-sided QFT of an integrable function is continuous. -/
theorem continuous_twoSidedQFTInv (hg : Integrable g volume) : Continuous (twoSidedQFTInv g) := by
  rw [show twoSidedQFTInv g = fun x ↦ twoSidedQFT g (-x) from
    funext (twoSidedQFTInv_eq_twoSidedQFT_neg g)]
  exact (continuous_twoSidedQFT hg).comp continuous_neg

end QFTBasic

/-! ### 4. Unitary `L²` extension, Plancherel, inversion, and Schwartz automorphism -/

private lemma integral_norm_sq_eq_lp_norm_sq {E : Type*} [NormedAddCommGroup E]
    (f : Lp E 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    ∫ x, ‖f x‖ ^ 2 = ‖f‖ ^ 2 := by
  have h1 : ‖f‖ = (∫ x, ‖f x‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable f)]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.toReal_rpow, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ by positivity)
      ((Lp.aestronglyMeasurable f).norm.aemeasurable.pow aemeasurable_const).aestronglyMeasurable]
    congr 2; refine lintegral_congr fun x ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)]
  rw [h1, integral_congr_ae (Eventually.of_forall fun x ↦ Real.rpow_two ‖f x‖),
    ← Real.rpow_two, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]; norm_num

private lemma splitCLM_compLp_recombine_add (S : ℍ →L[ℝ] ℂ)
    (a b c : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (hpt : ∀ᵐ x ∂volume, S ((a x : ℍ) * basisPlus) + S ((b x : ℍ) * basisMinus) = c x) :
    S.compLp (recombinePlusCLM.compLp a + recombineMinusCLM.compLp b) = c := by
  ext1
  filter_upwards [S.coeFn_compLp (recombinePlusCLM.compLp a + recombineMinusCLM.compLp b),
    Lp.coeFn_add (recombinePlusCLM.compLp a) (recombineMinusCLM.compLp b),
    recombinePlusCLM.coeFn_compLp a, recombineMinusCLM.coeFn_compLp b, hpt]
    with x hs hadd hrP hrM hc
  rw [hs, hadd, Pi.add_apply, hrP, hrM, map_add, recombinePlusCLM_apply, recombineMinusCLM_apply]
  exact hc

private noncomputable def splitLpEquiv :
    Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ≃ₗᵢ[ℝ]
      WithLp 2 (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ×
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) where
  toFun f := WithLp.toLp 2 (splitPlusCLM.compLp f, splitMinusCLM.compLp f)
  invFun p := recombinePlusCLM.compLp p.fst + recombineMinusCLM.compLp p.snd
  map_add' f g := WithLp.ofLp_injective 2 <| Prod.ext
    ((splitPlusCLM.compLpₗ 2 volume).map_add f g) ((splitMinusCLM.compLpₗ 2 volume).map_add f g)
  map_smul' r f := WithLp.ofLp_injective 2 <| Prod.ext
    ((splitPlusCLM.compLpₗ 2 volume).map_smul r f)
    ((splitMinusCLM.compLpₗ 2 volume).map_smul r f)
  left_inv f := by
    dsimp only [WithLp.fst, WithLp.snd, WithLp.ofLp_toLp]; ext1
    filter_upwards [Lp.coeFn_add (recombinePlusCLM.compLp (splitPlusCLM.compLp f))
      (recombineMinusCLM.compLp (splitMinusCLM.compLp f)),
      recombinePlusCLM.coeFn_compLp _, recombineMinusCLM.coeFn_compLp _,
      splitPlusCLM.coeFn_compLp f, splitMinusCLM.coeFn_compLp f] with x h1 h2 h3 h4 h5
    rw [h1, Pi.add_apply, h2, h3, h4, h5]
    exact (eq_splitPlus_mul_basisPlus_add_splitMinus_mul_basisMinus (f x)).symm
  right_inv p := WithLp.ofLp_injective 2 <| Prod.ext
    (splitCLM_compLp_recombine_add splitPlusCLM p.fst p.snd p.fst <| Eventually.of_forall fun _ ↦
      by rw [splitPlusCLM_coeComplex_mul_basisPlus, splitPlusCLM_coeComplex_mul_basisMinus,
        add_zero])
    (splitCLM_compLp_recombine_add splitMinusCLM p.fst p.snd p.snd <| Eventually.of_forall fun _ ↦
      by rw [splitMinusCLM_coeComplex_mul_basisPlus, splitMinusCLM_coeComplex_mul_basisMinus,
        zero_add])
  norm_map' f := eq_of_sq_eq (norm_nonneg _) (norm_nonneg _) <| by
    change ‖WithLp.toLp 2 (splitPlusCLM.compLp f, splitMinusCLM.compLp f)‖ ^ 2 = ‖f‖ ^ 2
    rw [WithLp.prod_norm_sq_eq_of_L2]; dsimp only [WithLp.fst, WithLp.snd, WithLp.ofLp_toLp]
    rw [← integral_norm_sq_eq_lp_norm_sq, ← integral_norm_sq_eq_lp_norm_sq,
      ← integral_norm_sq_eq_lp_norm_sq,
      ← integral_add ((Lp.memLp _).integrable_norm_pow two_ne_zero)
        ((Lp.memLp _).integrable_norm_pow two_ne_zero)]
    refine integral_congr_ae ?_
    filter_upwards [splitPlusCLM.coeFn_compLp f, splitMinusCLM.coeFn_compLp f] with x h1 h2
    rw [h1, h2]; exact (norm_sq_eq_norm_splitPlus_sq_add_norm_splitMinus_sq (f x)).symm

private lemma compMeasurePreserving_reflectSnd_involutive
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    Lp.compMeasurePreserving reflectSnd measurePreserving_reflectSnd
      (Lp.compMeasurePreserving reflectSnd measurePreserving_reflectSnd f) = f := by
  rw [← Lp.compMeasurePreserving_comp_apply f measurePreserving_reflectSnd _]; ext1
  filter_upwards [Lp.coeFn_compMeasurePreserving f
    (measurePreserving_reflectSnd.comp measurePreserving_reflectSnd)] with x hx
  simpa [Function.comp_apply] using hx

private noncomputable def reflectSndLp :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ≃ₗᵢ[ℝ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) where
  toLinearMap := Lp.compMeasurePreservingₗ ℝ reflectSnd measurePreserving_reflectSnd
  invFun := Lp.compMeasurePreserving reflectSnd measurePreserving_reflectSnd
  left_inv := compMeasurePreserving_reflectSnd_involutive
  right_inv := compMeasurePreserving_reflectSnd_involutive
  norm_map' f := Lp.norm_compMeasurePreserving f measurePreserving_reflectSnd

private noncomputable def prodFourierL2 :
    WithLp 2 (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ×
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) ≃ₗᵢ[ℝ]
    WithLp 2 (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ×
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) where
  toFun p := WithLp.toLp 2 (reflectSndLp (𝓕 p.fst), 𝓕 p.snd)
  invFun p := WithLp.toLp 2 (𝓕⁻ (reflectSndLp p.fst), 𝓕⁻ p.snd)
  map_add' p q := WithLp.ofLp_injective 2 <| by ext1 <;> simp [map_add]
  map_smul' r p := WithLp.ofLp_injective 2 <| Prod.ext
    (by change reflectSndLp (𝓕 (r • p.fst)) = r • reflectSndLp (𝓕 p.fst)
        rw [← algebraMap_smul ℂ r p.fst, FourierTransform.fourier_smul, algebraMap_smul, map_smul])
    (by change 𝓕 (r • p.snd) = r • 𝓕 p.snd
        rw [← algebraMap_smul ℂ r p.snd, FourierTransform.fourier_smul, algebraMap_smul])
  left_inv p := WithLp.ofLp_injective 2 <| Prod.ext
    (by change 𝓕⁻ (reflectSndLp (reflectSndLp (𝓕 p.fst))) = p.fst
        rw [show reflectSndLp (reflectSndLp (𝓕 p.fst)) = 𝓕 p.fst from
          compMeasurePreserving_reflectSnd_involutive _, FourierTransform.fourierInv_fourier_eq])
    (FourierTransform.fourierInv_fourier_eq p.snd)
  right_inv p := WithLp.ofLp_injective 2 <| Prod.ext
    (by change reflectSndLp (𝓕 (𝓕⁻ (reflectSndLp p.fst))) = p.fst
        rw [FourierTransform.fourier_fourierInv_eq]
        exact compMeasurePreserving_reflectSnd_involutive _)
    (FourierTransform.fourier_fourierInv_eq p.snd)
  norm_map' p := eq_of_sq_eq (norm_nonneg _) (norm_nonneg _) <| by
    change ‖WithLp.toLp 2 (reflectSndLp (𝓕 p.fst), 𝓕 p.snd)‖ ^ 2 = ‖p‖ ^ 2
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change ‖reflectSndLp (𝓕 p.fst)‖ ^ 2 + ‖𝓕 p.snd‖ ^ 2 = ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2
    rw [reflectSndLp.norm_map, Lp.norm_fourier_eq, Lp.norm_fourier_eq]

/-- The unitary `L²` extension of the two-sided Quaternionic Fourier Transform as an
`ℝ`-linear isometry equivalence `Lp ℍ 2 volume ≃ₗᵢ[ℝ] Lp ℍ 2 volume`. -/
noncomputable def twoSidedQFTL2 :
    Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ≃ₗᵢ[ℝ]
      Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  (splitLpEquiv.trans prodFourierL2).trans splitLpEquiv.symm

section L2

variable (f : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))))

/-- `twoSidedQFTL2` preserves the `L²` norm. -/
theorem norm_twoSidedQFTL2 : ‖twoSidedQFTL2 f‖ = ‖f‖ := twoSidedQFTL2.norm_map f

/-- Left inverse identity for `twoSidedQFTL2` and `twoSidedQFTL2.symm`. -/
theorem twoSidedQFTL2_symm_twoSidedQFTL2 : twoSidedQFTL2.symm (twoSidedQFTL2 f) = f :=
  twoSidedQFTL2.symm_apply_apply f

/-- Plancherel's `L²` norm-squared identity for `twoSidedQFTL2`. -/
theorem integral_norm_twoSidedQFTL2_sq :
    ∫ ω, ‖twoSidedQFTL2 f ω‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [integral_norm_sq_eq_lp_norm_sq, integral_norm_sq_eq_lp_norm_sq, norm_twoSidedQFTL2]

/-- Almost-everywhere `+1`-eigenspace splitting of `twoSidedQFTL2` on all of `L²`. -/
theorem splitPlusCLM_coeFn_twoSidedQFTL2 :
    (fun ω ↦ splitPlusCLM (twoSidedQFTL2 f ω)) =ᵐ[volume]
      fun ω ↦ (𝓕 (splitPlusCLM.compLp f) : Lp ℂ 2 volume) (reflectSnd ω) := by
  have h1 : splitPlusCLM.compLp (twoSidedQFTL2 f) = reflectSndLp (𝓕 (splitPlusCLM.compLp f)) :=
    congrArg WithLp.fst (splitLpEquiv.apply_symm_apply (prodFourierL2 (splitLpEquiv f)))
  filter_upwards [splitPlusCLM.coeFn_compLp (twoSidedQFTL2 f),
    Lp.coeFn_compMeasurePreserving (𝓕 (splitPlusCLM.compLp f) : Lp ℂ 2 volume)
      measurePreserving_reflectSnd] with ω h2ω h3ω
  rw [← h2ω, h1]; exact h3ω

/-- Almost-everywhere `-1`-eigenspace splitting of `twoSidedQFTL2` on all of `L²`. -/
theorem splitMinusCLM_coeFn_twoSidedQFTL2 :
    (fun ω ↦ splitMinusCLM (twoSidedQFTL2 f ω)) =ᵐ[volume]
      (𝓕 (splitMinusCLM.compLp f) : Lp ℂ 2 volume) := by
  have h1 : splitMinusCLM.compLp (twoSidedQFTL2 f) = 𝓕 (splitMinusCLM.compLp f) :=
    congrArg WithLp.snd (splitLpEquiv.apply_symm_apply (prodFourierL2 (splitLpEquiv f)))
  filter_upwards [splitMinusCLM.coeFn_compLp (twoSidedQFTL2 f)] with ω hω
  rw [← hω, h1]

end L2

private lemma coeFn_fourierInv_toLp {g : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hg : Integrable g volume) (hg₂ : MemLp g 2 volume) :
    ⇑(𝓕⁻ (hg₂.toLp g) : Lp ℂ 2 volume) =ᵐ[volume] 𝓕⁻ g := by
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _ hg.continuous_fourierInv.locallyIntegrable
    fun φ ↦ ?_
  rw [← Lp.fourierInv_toTemperedDistribution_eq]
  exact Lp.fourierInv_toTemperedDistribution_apply _ hg hg₂.coeFn_toLp φ

private lemma compLp_toLp_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    {f : EuclideanSpace ℝ (Fin 2) → E} (hf : MemLp f 2 volume) :
    L.compLp (hf.toLp f) = (L.comp_memLp' hf).toLp (L ∘ f) := by
  ext1
  filter_upwards [L.coeFn_compLp (hf.toLp f), hf.coeFn_toLp, (L.comp_memLp' hf).coeFn_toLp]
    with x h1 h2 h3
  rw [h1, h2, h3, Function.comp_apply]

section PlancherelInversion

variable {f g : EuclideanSpace ℝ (Fin 2) → ℍ}

/-- On `L¹ ∩ L²`, `twoSidedQFTL2` agrees almost everywhere with `twoSidedQFT`. -/
theorem coeFn_twoSidedQFTL2_toLp (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    ⇑(twoSidedQFTL2 (hf₂.toLp f)) =ᵐ[volume] twoSidedQFT f := by
  have hP := splitPlusCLM_coeFn_twoSidedQFTL2 (hf₂.toLp f)
  have hM := splitMinusCLM_coeFn_twoSidedQFTL2 (hf₂.toLp f)
  rw [compLp_toLp_eq splitPlusCLM hf₂] at hP; rw [compLp_toLp_eq splitMinusCLM hf₂] at hM
  filter_upwards [hP, hM,
    measurePreserving_reflectSnd.quasiMeasurePreserving.ae_eq_comp
      ((splitPlusCLM.integrable_comp hf₁).coeFn_fourier_toLp (splitPlusCLM.comp_memLp' hf₂)),
    (splitMinusCLM.integrable_comp hf₁).coeFn_fourier_toLp (splitMinusCLM.comp_memLp' hf₂)]
    with ω hPω hMω hFPω hFMω
  dsimp only [Function.comp_apply] at hFPω
  exact eq_of_split_eq (hPω.trans <| hFPω.trans (splitPlusCLM_twoSidedQFT hf₁ ω).symm)
    (hMω.trans <| hFMω.trans (splitMinusCLM_twoSidedQFT hf₁ ω).symm)

/-- On `L¹ ∩ L²`, `twoSidedQFTL2.symm` agrees almost everywhere with `twoSidedQFTInv`. -/
theorem coeFn_twoSidedQFTL2_symm_toLp (hg₁ : Integrable g volume) (hg₂ : MemLp g 2 volume) :
    ⇑(twoSidedQFTL2.symm (hg₂.toLp g)) =ᵐ[volume] twoSidedQFTInv g := by
  have hgPr₁ : Integrable ((splitPlusCLM ∘ g) ∘ reflectSnd) volume :=
    (measurePreserving_reflectSnd.integrable_comp_emb
      reflectSnd.toHomeomorph.measurableEmbedding).mpr (splitPlusCLM.integrable_comp hg₁)
  have hgPr₂ : MemLp ((splitPlusCLM ∘ g) ∘ reflectSnd) 2 volume :=
    (splitPlusCLM.comp_memLp' hg₂).comp_measurePreserving measurePreserving_reflectSnd
  have hS := splitLpEquiv.apply_symm_apply (prodFourierL2.symm (splitLpEquiv (hg₂.toLp g)))
  have hPcomp : splitPlusCLM.compLp (twoSidedQFTL2.symm (hg₂.toLp g)) =
      𝓕⁻ (hgPr₂.toLp ((splitPlusCLM ∘ g) ∘ reflectSnd)) := by
    have h : splitPlusCLM.compLp (twoSidedQFTL2.symm (hg₂.toLp g)) =
        𝓕⁻ (reflectSndLp (splitPlusCLM.compLp (hg₂.toLp g))) := congrArg WithLp.fst hS
    rw [h, compLp_toLp_eq splitPlusCLM hg₂]; congr 1
  have hMcomp : splitMinusCLM.compLp (twoSidedQFTL2.symm (hg₂.toLp g)) =
      𝓕⁻ ((splitMinusCLM.comp_memLp' hg₂).toLp (splitMinusCLM ∘ g)) := by
    have h : splitMinusCLM.compLp (twoSidedQFTL2.symm (hg₂.toLp g)) =
        𝓕⁻ (splitMinusCLM.compLp (hg₂.toLp g)) := congrArg WithLp.snd hS
    rw [h, compLp_toLp_eq splitMinusCLM hg₂]
  filter_upwards [splitPlusCLM.coeFn_compLp (twoSidedQFTL2.symm (hg₂.toLp g)),
    splitMinusCLM.coeFn_compLp (twoSidedQFTL2.symm (hg₂.toLp g)),
    coeFn_fourierInv_toLp hgPr₁ hgPr₂,
    coeFn_fourierInv_toLp (splitMinusCLM.integrable_comp hg₁) (splitMinusCLM.comp_memLp' hg₂)]
    with x hPx hMx hFPx hFMx
  refine eq_of_split_eq ?_ ?_
  · rw [← hPx, hPcomp, hFPx, Real.fourierInv_comp_linearIsometry reflectSnd,
      splitPlusCLM_twoSidedQFTInv hg₁ x]; rfl
  · rw [← hMx, hMcomp]; exact hFMx.trans (splitMinusCLM_twoSidedQFTInv hg₁ x).symm

/-- **Plancherel's theorem on `L¹ ∩ L²` (eLpNorm form)**: `twoSidedQFT` preserves
`eLpNorm · 2`. -/
theorem eLpNorm_twoSidedQFT_two_eq (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    eLpNorm (twoSidedQFT f) 2 volume = eLpNorm f 2 volume := by
  rw [← eLpNorm_congr_ae (coeFn_twoSidedQFTL2_toLp hf₁ hf₂), ← eLpNorm_congr_ae hf₂.coeFn_toLp,
    ← ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _),
    ← Lp.norm_def, ← Lp.norm_def, norm_twoSidedQFTL2]

/-- The two-sided QFT of a function in `L¹ ∩ L²` lies in `L²`. -/
theorem memLp_twoSidedQFT_two (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    MemLp (twoSidedQFT f) 2 volume :=
  (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2
    ((eLpNorm_twoSidedQFT_two_eq hf₁ hf₂).trans_lt hf₂.eLpNorm_lt_top)

/-- **Plancherel's theorem on `L¹ ∩ L²` (integral form)**:
`∫ ω, ‖twoSidedQFT f ω‖ ^ 2 = ∫ x, ‖f x‖ ^ 2`. -/
theorem integral_norm_twoSidedQFT_sq (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    ∫ ω, ‖twoSidedQFT f ω‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  calc ∫ ω, ‖twoSidedQFT f ω‖ ^ 2 = ∫ ω, ‖twoSidedQFTL2 (hf₂.toLp f) ω‖ ^ 2 :=
      integral_congr_ae ((coeFn_twoSidedQFTL2_toLp hf₁ hf₂).mono fun _ h ↦ by dsimp; rw [h])
    _ = ∫ x, ‖hf₂.toLp f x‖ ^ 2 := integral_norm_twoSidedQFTL2_sq (hf₂.toLp f)
    _ = ∫ x, ‖f x‖ ^ 2 := integral_congr_ae (hf₂.coeFn_toLp.mono fun _ h ↦ by dsimp; rw [h])

private lemma fourierInv_fourier_ae {h : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hh : Integrable h volume) (hH : Integrable (𝓕 h) volume) :
    𝓕⁻ (𝓕 h) =ᵐ[volume] h := by
  let u : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 2))) := hh.toL1 h
  let v : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 2))) := hH.toL1 (𝓕 h)
  have hdist : 𝓕 (u : 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)) = v := by
    ext φ
    rw [Lp.fourier_toTemperedDistribution_apply u hh hh.coeFn_toL1 φ,
      Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (hH.coeFn_toL1.mono fun _ hx ↦ by dsimp only; rw [hx])
  filter_upwards [Lp.ae_eq_fourierInv_of_fourier_eq hdist, hh.coeFn_toL1] with x hx hu
  rw [← Real.fourierInv_congr_ae hH.coeFn_toL1 x, ← hx, hu]

/-- **Almost-everywhere inversion** for the two-sided Quaternionic Fourier Transform. -/
theorem twoSidedQFTInv_twoSidedQFT_ae (hf : Integrable f volume)
    (hF : Integrable (twoSidedQFT f) volume) : twoSidedQFTInv (twoSidedQFT f) =ᵐ[volume] f := by
  have hFP_eq : (fun ω ↦ splitPlusCLM (twoSidedQFT f ω)) =
      𝓕 (splitPlusCLM ∘ f) ∘ reflectSnd := funext fun ω ↦ splitPlusCLM_twoSidedQFT hf ω
  have hFM_eq : (fun ω ↦ splitMinusCLM (twoSidedQFT f ω)) = 𝓕 (splitMinusCLM ∘ f) :=
    funext fun ω ↦ splitMinusCLM_twoSidedQFT hf ω
  have hFP_int : Integrable (𝓕 (splitPlusCLM ∘ f)) volume :=
    (measurePreserving_reflectSnd.integrable_comp_emb
      reflectSnd.toHomeomorph.measurableEmbedding).mp (hFP_eq ▸ splitPlusCLM.integrable_comp hF)
  filter_upwards [fourierInv_fourier_ae (splitPlusCLM.integrable_comp hf) hFP_int,
    fourierInv_fourier_ae (splitMinusCLM.integrable_comp hf)
      (hFM_eq ▸ splitMinusCLM.integrable_comp hF)] with x hxP hxM
  refine eq_of_split_eq ?_ ?_
  · rw [splitPlusCLM_twoSidedQFTInv hF x, hFP_eq,
      Real.fourierInv_comp_linearIsometry reflectSnd, reflectSnd_involutive]; exact hxP
  · rw [splitMinusCLM_twoSidedQFTInv hF x, hFM_eq]; exact hxM

/-- **Pointwise inversion** for the two-sided Quaternionic Fourier Transform on continuous
integrable functions with integrable transform. -/
theorem twoSidedQFTInv_twoSidedQFT_of_continuous (hcont : Continuous f) (hf : Integrable f volume)
    (hF : Integrable (twoSidedQFT f) volume) (x : EuclideanSpace ℝ (Fin 2)) :
    twoSidedQFTInv (twoSidedQFT f) x = f x :=
  congrFun (((continuous_twoSidedQFTInv hF).ae_eq_iff_eq volume hcont).mp
    (twoSidedQFTInv_twoSidedQFT_ae hf hF)) x

end PlancherelInversion

private noncomputable def mkSchwartzQFTCLM
    (T : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    𝓢(EuclideanSpace ℝ (Fin 2), ℍ) →L[ℝ] 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) :=
  (SchwartzMap.postcompCLM recombinePlusCLM).comp
      ((SchwartzMap.compCLMOfContinuousLinearEquiv ℝ reflectSnd.toContinuousLinearEquiv).comp
        ((T.restrictScalars ℝ).comp (SchwartzMap.postcompCLM splitPlusCLM))) +
    (SchwartzMap.postcompCLM recombineMinusCLM).comp
      ((T.restrictScalars ℝ).comp (SchwartzMap.postcompCLM splitMinusCLM))

private lemma twoSidedQFTSchwartzCLM_apply (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ))
    (ω : EuclideanSpace ℝ (Fin 2)) :
    mkSchwartzQFTCLM (FourierTransform.fourierCLM ℂ 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) f ω =
      twoSidedQFT f ω := by
  change recombinePlusCLM (𝓕 (f.postcompCLM splitPlusCLM) (reflectSnd ω)) +
      recombineMinusCLM (𝓕 (f.postcompCLM splitMinusCLM) ω) = twoSidedQFT f ω
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
    eq_splitPlus_mul_basisPlus_add_splitMinus_mul_basisMinus (twoSidedQFT f ω),
    splitPlusCLM_twoSidedQFT (f.integrable (μ := volume)) ω,
    splitMinusCLM_twoSidedQFT (f.integrable (μ := volume)) ω]; rfl

private lemma twoSidedQFTInvSchwartzCLM_apply (g : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ))
    (x : EuclideanSpace ℝ (Fin 2)) :
    mkSchwartzQFTCLM (FourierTransform.fourierInvCLM ℂ 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) g x =
      twoSidedQFTInv g x := by
  change recombinePlusCLM (𝓕⁻ (g.postcompCLM splitPlusCLM) (reflectSnd x)) +
      recombineMinusCLM (𝓕⁻ (g.postcompCLM splitMinusCLM) x) = twoSidedQFTInv g x
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe,
    eq_splitPlus_mul_basisPlus_add_splitMinus_mul_basisMinus (twoSidedQFTInv g x),
    splitPlusCLM_twoSidedQFTInv (g.integrable (μ := volume)) x,
    splitMinusCLM_twoSidedQFTInv (g.integrable (μ := volume)) x]; rfl

private lemma fourier_fourierInv_postcomp (S : ℍ →L[ℝ] ℂ)
    (g : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ)) (ω : EuclideanSpace ℝ (Fin 2)) :
    𝓕 (𝓕⁻ fun u ↦ S (g u)) ω = S (g ω) := by
  have h : (fun u ↦ S (g u)) = ⇑(g.postcompCLM S) := rfl
  rw [h, ← SchwartzMap.fourierInv_coe, ← SchwartzMap.fourier_coe,
    FourierTransform.fourier_fourierInv_eq]; rfl

/-- The two-sided Quaternionic Fourier Transform as a continuous `ℝ`-linear automorphism of
the quaternionic Schwartz space `𝓢(EuclideanSpace ℝ (Fin 2), ℍ)`. -/
noncomputable def twoSidedQFTSchwartz :
    𝓢(EuclideanSpace ℝ (Fin 2), ℍ) ≃L[ℝ] 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (mkSchwartzQFTCLM (FourierTransform.fourierCLM ℂ 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)))
    (mkSchwartzQFTCLM (FourierTransform.fourierInvCLM ℂ 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)))
    (ContinuousLinearMap.ext fun g ↦ by
      ext1 ω
      dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
      have hG : ⇑(mkSchwartzQFTCLM (FourierTransform.fourierInvCLM ℂ _) g) = twoSidedQFTInv g :=
        funext (twoSidedQFTInvSchwartzCLM_apply g)
      rw [twoSidedQFTSchwartzCLM_apply, hG]
      have hg := g.integrable (μ := volume)
      have hGi := hG ▸ (mkSchwartzQFTCLM (FourierTransform.fourierInvCLM ℂ _) g).integrable
        (μ := volume)
      refine eq_of_split_eq ?_ ?_
      · rw [splitPlusCLM_twoSidedQFT hGi ω, show (fun x ↦ splitPlusCLM (twoSidedQFTInv g x)) =
            𝓕⁻ (fun u ↦ splitPlusCLM (g u)) ∘ reflectSnd from funext fun x ↦
              splitPlusCLM_twoSidedQFTInv hg x,
          Real.fourier_comp_linearIsometry reflectSnd, reflectSnd_involutive]
        exact fourier_fourierInv_postcomp splitPlusCLM g ω
      · rw [splitMinusCLM_twoSidedQFT hGi ω, show (fun x ↦ splitMinusCLM (twoSidedQFTInv g x)) =
            𝓕⁻ (fun u ↦ splitMinusCLM (g u)) from
              funext fun x ↦ splitMinusCLM_twoSidedQFTInv hg x]
        exact fourier_fourierInv_postcomp splitMinusCLM g ω)
    (ContinuousLinearMap.ext fun f ↦ by
      ext1 x
      dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
      have hF : ⇑(mkSchwartzQFTCLM (FourierTransform.fourierCLM ℂ _) f) = twoSidedQFT f :=
        funext (twoSidedQFTSchwartzCLM_apply f)
      rw [twoSidedQFTInvSchwartzCLM_apply, hF]
      exact twoSidedQFTInv_twoSidedQFT_of_continuous f.continuous (f.integrable (μ := volume))
        (hF ▸ (mkSchwartzQFTCLM (FourierTransform.fourierCLM ℂ _) f).integrable
          (μ := volume)) x)

@[simp] theorem twoSidedQFTSchwartz_apply (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ))
    (ω : EuclideanSpace ℝ (Fin 2)) : twoSidedQFTSchwartz f ω = twoSidedQFT f ω :=
  twoSidedQFTSchwartzCLM_apply f ω

@[simp] theorem twoSidedQFTSchwartz_symm_apply (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ))
    (x : EuclideanSpace ℝ (Fin 2)) : twoSidedQFTSchwartz.symm f x = twoSidedQFTInv f x :=
  twoSidedQFTInvSchwartzCLM_apply f x

/-- Pointwise inversion of the two-sided QFT on Schwartz functions. -/
theorem twoSidedQFTInv_twoSidedQFT_schwartz (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ))
    (x : EuclideanSpace ℝ (Fin 2)) : twoSidedQFTInv (twoSidedQFT f) x = f x := by
  have h1 := congrArg (fun h : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) ↦ h x)
    (twoSidedQFTSchwartz.symm_apply_apply f)
  rw [twoSidedQFTSchwartz_symm_apply] at h1
  rwa [show (twoSidedQFTSchwartz f : EuclideanSpace ℝ (Fin 2) → ℍ) = twoSidedQFT f from
    funext (twoSidedQFTSchwartz_apply f)] at h1

/-! ### 5. Quaternionic `L²` inner product and Cauchy–Schwarz -/

section QuatL2Inner

variable {α : Type*} [MeasurableSpace α]

/-- The quaternionic `L²` inner product `⟨f, g⟩_ℍ = ∫ x, f x * star (g x) ∂μ`. -/
noncomputable def quatL2Inner (μ : Measure α) (f g : α → ℍ) : ℍ :=
  ∫ x, f x * star (g x) ∂μ

theorem quatL2Inner_def (μ : Measure α) (f g : α → ℍ) :
    quatL2Inner μ f g = ∫ x, f x * star (g x) ∂μ := (rfl)

/-- The diagonal quaternionic `L²` inner product is real and equals
`∫ x, ‖f x‖ ^ 2 ∂μ`. -/
theorem quatL2Inner_self_eq_coe_integral_norm_sq (μ : Measure α) (f : α → ℍ) :
    quatL2Inner μ f f = ((∫ x, ‖f x‖ ^ 2 ∂μ : ℝ) : ℍ) := by
  rw [quatL2Inner_def, show (fun x ↦ f x * star (f x)) = fun x ↦ ((‖f x‖ ^ 2 : ℝ) : ℍ) from
      funext fun x ↦ by rw [self_mul_star, normSq_eq_norm_mul_self, sq]]
  by_cases hint : Integrable (fun x ↦ ‖f x‖ ^ 2) μ
  · exact (LinearMap.mkContinuous (Algebra.linearMap ℝ ℍ) 1 fun r ↦ by
      simp [Algebra.linearMap_apply]).integral_comp_comm hint
  · have hint' : ¬ Integrable (fun x ↦ ((‖f x‖ ^ 2 : ℝ) : ℍ)) μ := fun h ↦ hint <|
      (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1)).mkContinuous 1 (fun q ↦ by
        rw [one_mul, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, norm_eq_sqrt_real_inner, inner_self,
          normSq_def']; simp only [QuaternionAlgebra.reₗ_apply]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]))
        |>.integrable_comp h
    rw [integral_undef hint, integral_undef hint', coe_zero]

/-- The real part of `quatL2Inner μ f f` equals `∫ x, ‖f x‖ ^ 2 ∂μ`. -/
theorem quatL2Inner_self_re (μ : Measure α) (f : α → ℍ) :
    (quatL2Inner μ f f).re = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [quatL2Inner_self_eq_coe_integral_norm_sq, re_coe]

private lemma norm_integral_sq_le_of_norm_eq {μ : Measure α} {f g h : α → ℍ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : ∀ x, ‖h x‖ = ‖f x‖ * ‖g x‖) :
    ‖∫ x, h x ∂μ‖ ^ 2 ≤ (∫ x, ‖f x‖ ^ 2 ∂μ) * (∫ x, ‖g x‖ ^ 2 ∂μ) := by
  have hH := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (by simpa using hf) (by simpa using hg)
  rw [integral_congr_ae (Eventually.of_forall fun x ↦ Real.rpow_two ‖f x‖),
    integral_congr_ae (Eventually.of_forall fun x ↦ Real.rpow_two ‖g x‖)] at hH
  have h2 := ((norm_integral_le_integral_norm _).trans_eq
    (integral_congr_ae (Eventually.of_forall fun x ↦ hh x))).trans hH
  have hsq :
      ((∫ x, ‖f x‖ ^ 2 ∂μ) ^ (1 / (2 : ℝ)) * (∫ x, ‖g x‖ ^ 2 ∂μ) ^ (1 / (2 : ℝ))) ^ 2 =
        (∫ x, ‖f x‖ ^ 2 ∂μ) * (∫ x, ‖g x‖ ^ 2 ∂μ) := by
    rw [mul_pow, ← Real.rpow_two, ← Real.rpow_two,
      ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _),
      ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]; norm_num
  exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans_eq hsq

/-- Cauchy–Schwarz inequality for `∫ x, star (f x) * g x ∂μ` on a general measure space. -/
theorem norm_integral_star_mul_sq_le {μ : Measure α} {f g : α → ℍ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ x, star (f x) * g x ∂μ‖ ^ 2 ≤
      (∫ x, ‖f x‖ ^ 2 ∂μ) * (∫ x, ‖g x‖ ^ 2 ∂μ) :=
  norm_integral_sq_le_of_norm_eq hf hg fun x ↦ by rw [norm_mul, Quaternion.norm_star]

/-- Cauchy–Schwarz inequality for the quaternionic `L²` inner product `quatL2Inner`. -/
theorem norm_quatL2Inner_sq_le {μ : Measure α} {f g : α → ℍ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖quatL2Inner μ f g‖ ^ 2 ≤ (∫ x, ‖f x‖ ^ 2 ∂μ) * (∫ x, ‖g x‖ ^ 2 ∂μ) :=
  norm_integral_sq_le_of_norm_eq hf hg fun x ↦ by rw [norm_mul, Quaternion.norm_star]

end QuatL2Inner

/-! ### 6. Nontrivial witnesses -/

/-- The standard real Gaussian `x ↦ exp (-π ‖x‖²)` is a fixed point of `twoSidedQFT`. -/
theorem twoSidedQFT_gaussian (ω : EuclideanSpace ℝ (Fin 2)) :
    twoSidedQFT
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℍ)) ω =
      (Real.exp (-Real.pi * ‖ω‖ ^ 2) : ℍ) := by
  have hreal : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-Real.pi * ‖x‖ ^ 2))
      volume := (Complex.reCLM.integrable_comp (by
    simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos) 0 (0 : EuclideanSpace ℝ (Fin 2)))).congr
    (Eventually.of_forall fun x ↦ by
      dsimp only; rw [Complex.reCLM_apply, show -((Real.pi : ℂ) * ↑‖x‖ ^ 2) =
          ((-Real.pi * ‖x‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, Complex.ofReal_re])
  have hf : Integrable
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℍ)) volume :=
    (LinearMap.mkContinuous (Algebra.linearMap ℝ ℍ) 1 fun r ↦ by
      simp [Algebra.linearMap_apply]).integrable_comp hreal
  have hgauss (w : EuclideanSpace ℝ (Fin 2)) :
      𝓕 (fun x : EuclideanSpace ℝ (Fin 2) ↦
          (((Real.exp (-Real.pi * ‖x‖ ^ 2) / Real.sqrt 2 : ℝ) : ℂ))) w =
        (((Real.exp (-Real.pi * ‖w‖ ^ 2) / Real.sqrt 2 : ℝ) : ℂ)) := by
    rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (((Real.exp (-Real.pi * ‖x‖ ^ 2) / Real.sqrt 2 : ℝ) : ℂ))) =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) • fun x : EuclideanSpace ℝ (Fin 2) ↦
          Complex.exp (-(Real.pi : ℂ) * ‖x‖ ^ 2) from funext fun x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_exp,
          Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_one]; ring,
      Real.fourier_const_smul, Pi.smul_apply, smul_eq_mul,
      fourier_gaussian_innerProductSpace (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos)]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [div_self hpi, Complex.one_cpow, one_mul, Complex.ofReal_div, Complex.ofReal_div,
      Complex.ofReal_exp, Complex.ofReal_one, one_div, mul_comm, div_eq_mul_inv]
    congr 1; push_cast; field_simp [hpi]
  have hsplit (r : ℝ) : splitPlusCLM (r : ℍ) = ↑(r / Real.sqrt 2) ∧
      splitMinusCLM (r : ℍ) = ↑(r / Real.sqrt 2) :=
    ⟨by apply Complex.ext <;> simp, by apply Complex.ext <;> simp⟩
  exact eq_of_split_eq
    (by rw [splitPlusCLM_twoSidedQFT hf ω, funext fun x ↦ (hsplit _).1, hgauss (reflectSnd ω),
        norm_reflectSnd, (hsplit _).1])
    (by rw [splitMinusCLM_twoSidedQFT hf ω, funext fun x ↦ (hsplit _).2,
        hgauss ω, (hsplit _).2])

/-- Non-commutativity witness: two-sided phase multiplication `exp (α • i) * q * exp (β • j)`
differs in general from one-sided left multiplication `exp (α • i) * exp (β • j) * q`. -/
theorem exists_exp_mul_exp_ne_mul_mul :
    ∃ (α β : ℝ) (q : ℍ),
      NormedSpace.exp (α • quatI) * q * NormedSpace.exp (β • quatJ) ≠
        NormedSpace.exp (α • quatI) * NormedSpace.exp (β • quatJ) * q := by
  refine ⟨0, Real.pi / 2, quatI, ?_⟩
  rw [zero_smul, NormedSpace.exp_zero, one_mul, one_mul, exp_smul_quatJ, Real.cos_pi_div_two,
    Real.sin_pi_div_two, coe_zero, zero_add, one_smul, quatI_mul_quatJ, quatJ_mul_quatI]
  intro h; have hk := congrArg QuaternionAlgebra.imK h; norm_num at hk

end Quaternion
