module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.SurfaceImpedance
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Surface-Impedance Monotonicity, Parametric Derivatives, and Secular Uniqueness

For real matrices `T R Q : Matrix n n ℝ` satisfying `IsRotationalPosDef`, this module develops the
Riccati–Lyapunov comparison, parametric derivative, energy-positivity, and three-dimensional
spectral-inertia theory of `surfaceImpedance T R Q` and `surfaceDecayGenerator T R Q`:

1. **Sylvester–Lyapunov identities, improper integrals, and Loewner monotonicity**: two-generator
   and single-generator Sylvester equations for `M₁ - M₂`, improper Bochner integral formulas on
   `[0, ∞)`, and `PosSemidef`/`PosDef` monotonicity in `Q`.
2. **Parametric derivatives, real-vector positivity, and static energy block**: improper integral
   formulas for affine and quadratic-speed derivatives, vanishing derivative at `v = 0`, strict
   negative definiteness for `v > 0`, trace/real-vector positivity, and `PosDef` from
   `surfaceEnergyBlock` or Schur positivity.
3. **`Fin 3` positive inertia, secular uniqueness, and `Fin 4` sharpness**: on `Fin 3`, any
   `A_ℂ + i K_ℂ` (`A.PosDef`, `Kᵀ = -K`) has two positive ascending eigenvalues, equating the sign
   of `(M.det).re` with `hM.minEigenvalue` and giving `≤ 1` subsonic secular root on `[0, vHat)`.
   On `Fin 4`, `fin4SkewImpedanceWitnessK` satisfies `(M.det).re = 9 > 0` while failing `PosDef`.

## Source correspondence & references

References: Y. B. Fu & A. Mielke, *Proc. R. Soc. Lond. A* 458 (2002), 2523–2543; A. Mielke &
Y. B. Fu, *Math. Mech. Solids* 9 (2004), 5–15; A. Mielke & P. Sprenger, *J. Elasticity* 51 (1998).

## References

* Marius Apetrii, Emilian Bulgariu, Ionel-Dumitrel Ghiba, Hassam Khan, Patrizio Neff,
  *Propagation of Love waves in linear elastic isotropic Cosserat materials*, arXiv:2505.11103
  (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Topology
open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal

namespace Matrix

/-! ### 1. Complexification and Improper Lyapunov Integral Helpers -/

section Helpers

private lemma map_real_sub {m n : Type*} (A B : Matrix m n ℝ) :
    (A - B).map (algebraMap ℝ ℂ) = A.map (algebraMap ℝ ℂ) - B.map (algebraMap ℝ ℂ) := by
  ext i j; simp

private lemma map_real_neg {m n : Type*} (A : Matrix m n ℝ) :
    (-A).map (algebraMap ℝ ℂ) = -A.map (algebraMap ℝ ℂ) := by ext i j; simp

private lemma map_real_smul {m n : Type*} (c : ℝ) (A : Matrix m n ℝ) :
    (c • A).map (algebraMap ℝ ℂ) = c • A.map (algebraMap ℝ ℂ) := by
  ext i j; simp [Complex.real_smul]

private lemma map_real_mul {l m n : Type*} [Fintype m] (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    (A * B).map (algebraMap ℝ ℂ) = A.map (algebraMap ℝ ℂ) * B.map (algebraMap ℝ ℂ) := by
  ext i k; simp [Matrix.mul_apply]

private lemma conjTranspose_map_real {m n : Type*} (A : Matrix m n ℝ) :
    (A.map (algebraMap ℝ ℂ))ᴴ = (Aᵀ).map (algebraMap ℝ ℂ) := by ext i j; simp

private lemma isHermitian_map_real_iff {n : Type*} {A : Matrix n n ℝ} :
    (A.map (algebraMap ℝ ℂ)).IsHermitian ↔ A.IsSymm := by
  rw [Matrix.IsHermitian, conjTranspose_map_real, Matrix.IsSymm]
  exact ⟨fun h ↦ Matrix.ext fun i j ↦ Complex.ofReal_injective (congrFun (congrFun h i) j),
    fun h ↦ by rw [h]⟩

section FiniteIndex

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
private lemma dotProduct_map_real_of_isSymm {A : Matrix n n ℝ} (hA : A.IsSymm) (z : n → ℂ) :
    star z ⬝ᵥ (A.map (algebraMap ℝ ℂ) *ᵥ z) =
      (((fun i ↦ (z i).re) ⬝ᵥ (A *ᵥ fun i ↦ (z i).re) +
        (fun i ↦ (z i).im) ⬝ᵥ (A *ᵥ fun i ↦ (z i).im) : ℝ) : ℂ) := by
  set u : n → ℝ := fun i ↦ (z i).re; set v : n → ℝ := fun i ↦ (z i).im
  let uc : n → ℂ := fun i ↦ (u i : ℂ); let vc : n → ℂ := fun i ↦ (v i : ℂ)
  have hz : z = uc + Complex.I • vc := by ext i; simp [uc, vc, u, v, mul_comm Complex.I]
  have hsz : star z = uc - Complex.I • vc := by
    rw [hz, star_add, star_smul, Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg,
      show star uc = uc by ext i; simp [uc], show star vc = vc by ext i; simp [vc]]
  have hreal (a b : n → ℝ) :
      (fun i ↦ (a i : ℂ)) ⬝ᵥ (A.map (algebraMap ℝ ℂ) *ᵥ fun i ↦ (b i : ℂ)) =
        ((a ⬝ᵥ (A *ᵥ b) : ℝ) : ℂ) := by simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
  have hcross : v ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ (A *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq, dotProduct_comm]
  calc star z ⬝ᵥ (A.map (algebraMap ℝ ℂ) *ᵥ z)
      = (uc - Complex.I • vc) ⬝ᵥ (A.map (algebraMap ℝ ℂ) *ᵥ (uc + Complex.I • vc)) := by
          rw [hsz]; conv_lhs => rw [hz]
    _ = ((u ⬝ᵥ (A *ᵥ u) + v ⬝ᵥ (A *ᵥ v) : ℝ) : ℂ) := by
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, sub_dotProduct,
            sub_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct,
            hreal u u, hreal u v, hreal v u, hreal v v, hcross]
          simp only [smul_eq_mul, Complex.ofReal_add]; ring_nf; rw [Complex.I_sq]; ring

omit [Fintype n] [DecidableEq n] in
private lemma posSemidef_map_real [Finite n] {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    (A.map (algebraMap ℝ ℂ)).PosSemidef := by
  cases nonempty_fintype n; have hAsymm : A.IsSymm := isHermitian_iff_isSymm.mp hA.isHermitian
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_map_real_iff.mpr hAsymm) fun z ↦ ?_
  rw [dotProduct_map_real_of_isSymm hAsymm z, Complex.le_def]
  exact ⟨add_nonneg (hA.dotProduct_mulVec_nonneg _) (hA.dotProduct_mulVec_nonneg _), by simp⟩

omit [Fintype n] [DecidableEq n] in
private lemma posDef_map_real_iff [Finite n] {A : Matrix n n ℝ} :
    (A.map (algebraMap ℝ ℂ)).PosDef ↔ A.PosDef := by
  cases nonempty_fintype n; refine ⟨fun hAc ↦ ?_, fun hA ↦ ?_⟩
  · have hAsymm : A.IsSymm := isHermitian_map_real_iff.mp hAc.isHermitian
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hAsymm) fun w hw ↦ ?_
    let z : n → ℂ := fun i ↦ (w i : ℂ)
    have hz : z ≠ 0 := fun h0 ↦ hw (funext fun i ↦
      Complex.ofReal_injective (by simpa [z] using congrFun h0 i))
    have hpos := (Complex.lt_def.mp (hAc.dotProduct_mulVec_pos hz)).1
    rw [dotProduct_map_real_of_isSymm hAsymm z, Complex.ofReal_re,
      show (fun i ↦ (z i).re) = w from funext fun i ↦ Complex.ofReal_re (w i),
      show (fun i ↦ (z i).im) = 0 from funext fun i ↦ Complex.ofReal_im (w i),
      Matrix.mulVec_zero, dotProduct_zero, add_zero] at hpos
    exact hpos
  · have hAsymm : A.IsSymm := isHermitian_iff_isSymm.mp hA.isHermitian
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_map_real_iff.mpr hAsymm) fun z hz ↦ ?_
    rw [dotProduct_map_real_of_isSymm hAsymm z, Complex.lt_def]
    refine ⟨?_, by simp⟩; simp only [Complex.zero_re, Complex.ofReal_re]
    set u : n → ℝ := fun i ↦ (z i).re; set v : n → ℝ := fun i ↦ (z i).im
    by_cases hu : u = 0
    · have hv : v ≠ 0 := fun hv0 ↦ hz (funext fun i ↦ Complex.ext
        (by simpa [u] using congrFun hu i) (by simpa [v] using congrFun hv0 i))
      rw [hu, zero_dotProduct, zero_add]; exact hA.dotProduct_mulVec_pos hv
    · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos hu)
        (hA.posSemidef.dotProduct_mulVec_nonneg v)

private lemma map_real_inv_of_posDef {T : Matrix n n ℝ} (hT : T.PosDef) :
    (T.map (algebraMap ℝ ℂ))⁻¹ = (T⁻¹).map (algebraMap ℝ ℂ) := by
  have hdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT.isUnit
  exact Matrix.inv_eq_right_inv (by
    rw [← map_real_mul, Matrix.mul_nonsing_inv T hdet, Matrix.map_one _ (map_zero _) (map_one _)])

private lemma conjTranspose_exp (A : Matrix n n ℂ) :
    (NormedSpace.exp A)ᴴ = NormedSpace.exp (Aᴴ) := by
  let : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  rw [← star_eq_conjTranspose, ← star_eq_conjTranspose]
  exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).star.unique
    ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (star A)).congr_fun fun _ ↦ by
      rw [star_smul, star_trivial, star_pow])

private lemma exp_neg_smul_conjTranspose (E : Matrix n n ℂ) (x : ℝ) :
    NormedSpace.exp ((-x) • Eᴴ) = (NormedSpace.exp ((-x) • E))ᴴ := by
  rw [conjTranspose_exp, Matrix.conjTranspose_smul, star_trivial]

private lemma re_pos_of_mem_spectrum_conjTranspose {E : Matrix n n ℂ}
    (hE : ∀ μ ∈ spectrum ℂ E, 0 < μ.re) : ∀ μ ∈ spectrum ℂ (Eᴴ), 0 < μ.re := fun μ hμ ↦ by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not] at hμ
  have hconj : ((star μ • (1 : Matrix n n ℂ) - E)ᴴ).det = 0 := by
    simpa [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul] using hμ
  rw [Matrix.det_conjTranspose, star_eq_zero] at hconj
  have hmem : star μ ∈ spectrum ℂ E := by
    rwa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not]
  simpa [Complex.conj_re] using hE (star μ) hmem

private lemma hasDerivAt_exp_neg_smul_left (B : Matrix n n ℂ) (x : ℝ) :
    HasDerivAt (fun s ↦ NormedSpace.exp ((-s) • B)) (-(NormedSpace.exp ((-x) • B) * B)) x := by
  let : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  exact ((hasDerivAt_exp_smul_const B (-x)).scomp x (hasDerivAt_id x).neg).congr_deriv
    (neg_one_smul _ _)

private lemma hasDerivAt_exp_neg_smul_right (B : Matrix n n ℂ) (x : ℝ) :
    HasDerivAt (fun s ↦ NormedSpace.exp ((-s) • B)) (-(B * NormedSpace.exp ((-x) • B))) x := by
  let : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  exact ((hasDerivAt_exp_smul_const' B (-x)).scomp x (hasDerivAt_id x).neg).congr_deriv
    (neg_one_smul _ _)

private lemma integrableOn_exp_mul_Ici_of_neg {a : ℝ} (ha : a < 0) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (a * x)) (Set.Ici 0) :=
  (integrableOn_exp_mul_Ioi ha 0).congr_set_ae Ioi_ae_eq_Ici.symm

private lemma integrableOn_exp_bilin {B₁ B₂ : Matrix n n ℂ}
    (hB₁ : ∀ μ ∈ spectrum ℂ B₁, 0 < μ.re) (hB₂ : ∀ μ ∈ spectrum ℂ B₂, 0 < μ.re)
    (Z : Matrix n n ℂ) :
    IntegrableOn (fun x : ℝ ↦ NormedSpace.exp ((-x) • B₁) * Z * NormedSpace.exp ((-x) • B₂))
      (Set.Ici 0) := by
  let : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  obtain ⟨C₁, α₁, hC₁, hα₁, hd₁⟩ := exists_norm_exp_neg_smul_le_of_re_pos hB₁
  obtain ⟨C₂, α₂, _, hα₂, hd₂⟩ := exists_norm_exp_neg_smul_le_of_re_pos hB₂
  have hcont : Continuous
      (fun x : ℝ ↦ NormedSpace.exp ((-x) • B₁) * Z * NormedSpace.exp ((-x) • B₂)) :=
    (((NormedSpace.contDiff_exp (𝕂 := ℝ) (k := ⊤)).continuous.comp
      (continuous_neg.smul continuous_const)).mul continuous_const).mul
      ((NormedSpace.contDiff_exp (𝕂 := ℝ) (k := ⊤)).continuous.comp
        (continuous_neg.smul continuous_const))
  refine ((integrableOn_exp_mul_Ici_of_neg (neg_lt_zero.mpr (add_pos hα₁ hα₂))).const_mul
    (C₁ * ‖Z‖ * C₂)).mono' hcont.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ici]; filter_upwards with x hx
  have hexp : Real.exp (-α₁ * x) * Real.exp (-α₂ * x) = Real.exp (-(α₁ + α₂) * x) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ‖NormedSpace.exp ((-x) • B₁) * Z * NormedSpace.exp ((-x) • B₂)‖
      ≤ ‖NormedSpace.exp ((-x) • B₁)‖ * ‖Z‖ * ‖NormedSpace.exp ((-x) • B₂)‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (C₁ * Real.exp (-α₁ * x)) * ‖Z‖ * (C₂ * Real.exp (-α₂ * x)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hd₁ x hx) (norm_nonneg Z)) (hd₂ x hx)
          (norm_nonneg _) (mul_nonneg (mul_nonneg hC₁.le (Real.exp_nonneg _)) (norm_nonneg Z))
    _ = (C₁ * ‖Z‖ * C₂) * Real.exp (-(α₁ + α₂) * x) := by rw [← hexp]; ring

private lemma eq_integral_exp_bilin_of_sylvester {B₁ B₂ X Z : Matrix n n ℂ}
    (hB₁ : ∀ μ ∈ spectrum ℂ B₁, 0 < μ.re) (hB₂ : ∀ μ ∈ spectrum ℂ B₂, 0 < μ.re)
    (hsylv : B₁ * X + X * B₂ = Z) :
    X = ∫ x in Set.Ici (0 : ℝ),
      NormedSpace.exp ((-x) • B₁) * Z * NormedSpace.exp ((-x) • B₂) := by
  let F := fun x : ℝ ↦ NormedSpace.exp ((-x) • B₁) * X * NormedSpace.exp ((-x) • B₂)
  let g := fun x : ℝ ↦ NormedSpace.exp ((-x) • B₁) * Z * NormedSpace.exp ((-x) • B₂)
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    simpa [F] using ((tendsto_exp_neg_smul_atTop_zero hB₁).mul_const X).mul
      (tendsto_exp_neg_smul_atTop_zero hB₂)
  have hF_deriv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt F (-g x) x := fun x _ ↦
    (((hasDerivAt_exp_neg_smul_left B₁ x).mul_const X).mul
      (hasDerivAt_exp_neg_smul_right B₂ x)).congr_deriv (by
        simp only [g, ← hsylv, Matrix.mul_add, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg,
          Matrix.mul_assoc]; abel)
  have hg_int : IntegrableOn (fun x ↦ -g x) (Set.Ioi 0) :=
    ((integrableOn_exp_bilin hB₁ hB₂ Z).congr_set_ae Ioi_ae_eq_Ici).neg
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv hg_int hF_lim
  have hF0 : F 0 = X := by simp [F]
  rw [hF0, zero_sub, integral_neg, neg_inj, ← integral_Ici_eq_integral_Ioi] at hftc
  exact hftc.symm

private noncomputable def entryCLM (i j : n) : Matrix n n ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun M ↦ (Matrix.norm_apply_le_l2_opNorm M i j).trans_eq (one_mul ‖M‖).symm)

private noncomputable def reQuadCLM (v : n → ℂ) : Matrix n n ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp (LinearMap.mkContinuous
    { toFun := fun M : Matrix n n ℂ ↦ star v ⬝ᵥ (M *ᵥ v)
      map_add' := fun M N ↦ by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun r M ↦ by rw [Matrix.smul_mulVec, dotProduct_smul, RingHom.id_apply] }
    (∑ i : n, ‖star v i‖ * ∑ j : n, ‖v j‖) fun M ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Matrix.mulVec]
      refine (norm_sum_le _ _).trans ?_; rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_; rw [norm_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [norm_mul, mul_comm ‖v j‖]
      exact mul_le_mul_of_nonneg_right (Matrix.norm_apply_le_l2_opNorm M i j) (norm_nonneg _))

private lemma isHermitian_integral_exp_conj {E P : Matrix n n ℂ}
    (hE : ∀ μ ∈ spectrum ℂ E, 0 < μ.re) (hP : P.IsHermitian) :
    (∫ x in Set.Ici (0 : ℝ),
      NormedSpace.exp ((-x) • Eᴴ) * P * NormedSpace.exp ((-x) • E)).IsHermitian := by
  have hint := integrableOn_exp_bilin (re_pos_of_mem_spectrum_conjTranspose hE) hE P
  ext i j; let hstarL : Matrix n n ℂ →L[ℝ] ℂ :=
    Complex.conjCLE.toContinuousLinearMap.comp (entryCLM j i)
  change hstarL (∫ x in Set.Ici (0 : ℝ), _) = entryCLM i j (∫ x in Set.Ici (0 : ℝ), _)
  rw [← hstarL.integral_comp_comm hint, ← (entryCLM i j).integral_comp_comm hint]
  refine setIntegral_congr_fun measurableSet_Ici fun x _ ↦ ?_
  have hp : (NormedSpace.exp ((-x) • Eᴴ) * P * NormedSpace.exp ((-x) • E)).IsHermitian := by
    rw [exp_neg_smul_conjTranspose]
    exact isHermitian_conjTranspose_mul_mul (NormedSpace.exp ((-x) • E)) hP
  exact congrFun (congrFun hp.eq i) j

private lemma posSemidef_integral_exp_conj {E P : Matrix n n ℂ}
    (hE : ∀ μ ∈ spectrum ℂ E, 0 < μ.re) (hP : P.PosSemidef) :
    (∫ x in Set.Ici (0 : ℝ),
      NormedSpace.exp ((-x) • Eᴴ) * P * NormedSpace.exp ((-x) • E)).PosSemidef := by
  let I := ∫ x in Set.Ici (0 : ℝ), NormedSpace.exp ((-x) • Eᴴ) * P * NormedSpace.exp ((-x) • E)
  have hIH : I.IsHermitian := isHermitian_integral_exp_conj hE hP.isHermitian
  have hint := integrableOn_exp_bilin (re_pos_of_mem_spectrum_conjTranspose hE) hE P
  refine PosSemidef.of_dotProduct_mulVec_nonneg hIH fun v ↦ Complex.le_def.mpr
    ⟨?_, (Complex.conj_eq_iff_im.mp (hIH.star_dotProduct_mulVec_comm v v)).symm⟩
  change 0 ≤ reQuadCLM v I; rw [← (reQuadCLM v).integral_comp_comm hint]
  refine setIntegral_nonneg measurableSet_Ici fun x _ ↦ ?_
  have hpsd_x : (NormedSpace.exp ((-x) • Eᴴ) * P * NormedSpace.exp ((-x) • E)).PosSemidef :=
    exp_neg_smul_conjTranspose E x ▸ hP.conjTranspose_mul_mul_same (NormedSpace.exp ((-x) • E))
  exact (Complex.le_def.mp (hpsd_x.dotProduct_mulVec_nonneg v)).1

private lemma posDef_integral_exp_conj {E P : Matrix n n ℂ}
    (hE : ∀ μ ∈ spectrum ℂ E, 0 < μ.re) (hP : P.PosDef) :
    (∫ x in Set.Ici (0 : ℝ),
      NormedSpace.exp ((-x) • Eᴴ) * P * NormedSpace.exp ((-x) • E)).PosDef := by
  let : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  let g : ℝ → Matrix n n ℂ := fun x ↦ NormedSpace.exp ((-x) • Eᴴ) * P * NormedSpace.exp ((-x) • E)
  let I := ∫ x in Set.Ici (0 : ℝ), g x
  have hIH : I.IsHermitian := isHermitian_integral_exp_conj hE hP.isHermitian
  have hint := integrableOn_exp_bilin (re_pos_of_mem_spectrum_conjTranspose hE) hE P
  have hg_cont : Continuous g :=
    (((NormedSpace.contDiff_exp (𝕂 := ℝ) (k := ⊤)).continuous.comp
      (continuous_neg.smul continuous_const)).mul continuous_const).mul
      ((NormedSpace.contDiff_exp (𝕂 := ℝ) (k := ⊤)).continuous.comp
        (continuous_neg.smul continuous_const))
  refine PosDef.of_dotProduct_mulVec_pos hIH fun v hv ↦ Complex.lt_def.mpr
    ⟨?_, (Complex.conj_eq_iff_im.mp (hIH.star_dotProduct_mulVec_comm v v)).symm⟩
  let φ : ℝ → ℝ := fun x ↦ reQuadCLM v (g x)
  have hφ_cont : Continuous φ := (reQuadCLM v).continuous.comp hg_cont
  have hφ_int : IntegrableOn φ (Set.Ici 0) := (reQuadCLM v).integrable_comp hint
  have hφ_nonneg : ∀ x : ℝ, 0 ≤ φ x := fun x ↦ by
    have hpsd_x : (g x).PosSemidef := by
      dsimp only [g]; rw [exp_neg_smul_conjTranspose]
      exact hP.posSemidef.conjTranspose_mul_mul_same (NormedSpace.exp ((-x) • E))
    exact (Complex.le_def.mp (hpsd_x.dotProduct_mulVec_nonneg v)).1
  have hφ0 : 0 < φ 0 := by
    have hg0 : g 0 = P := by simp [g]
    change 0 < (star v ⬝ᵥ (g 0 *ᵥ v)).re; rw [hg0]
    exact (Complex.lt_def.mp (hP.dotProduct_mulVec_pos hv)).1
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.continuousAt_iff.mp hφ_cont.continuousAt (φ 0 / 2) (half_pos hφ0)
  have hlow : ∀ x ∈ Set.Icc (0 : ℝ) (δ / 2), φ 0 / 2 ≤ φ x := fun x hx ↦ by
    have hdist : dist x 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]; linarith [hx.2]
    linarith [(abs_lt.mp (Real.dist_eq (φ x) (φ 0) ▸ hδ_ball hdist)).1]
  have hsub_le : ∫ x in Set.Icc (0 : ℝ) (δ / 2), φ x ≤ ∫ x in Set.Ici (0 : ℝ), φ x :=
    setIntegral_mono_set hφ_int (Eventually.of_forall hφ_nonneg)
      (Eventually.of_forall fun _ hx ↦ hx.1)
  have hconst_le : ∫ _ in Set.Icc (0 : ℝ) (δ / 2), (φ 0 / 2) ≤
      ∫ x in Set.Icc (0 : ℝ) (δ / 2), φ x := setIntegral_mono_on (integrableOn_const (by simp))
    (hφ_int.mono_set fun _ hx ↦ hx.1) measurableSet_Icc hlow
  have hconst_pos : 0 < ∫ _ in Set.Icc (0 : ℝ) (δ / 2), (φ 0 / 2) := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), sub_zero, smul_eq_mul]
    exact mul_pos (half_pos hδ_pos) (half_pos hφ0)
  change 0 < reQuadCLM v I; rw [← (reQuadCLM v).integral_comp_comm hint]
  exact hconst_pos.trans_le (hconst_le.trans hsub_le)

private lemma exists_uniform_exp_neg_smul_bound {B₀ : Matrix n n ℂ}
    (hB₀ : ∀ μ ∈ spectrum ℂ B₀, 0 < μ.re) :
    ∃ δ C β : ℝ, 0 < δ ∧ 0 < C ∧ 0 < β ∧
      ∀ B : Matrix n n ℂ, ‖B - B₀‖ < δ → ∀ x : ℝ, 0 ≤ x →
        ‖NormedSpace.exp ((-x) • B)‖ ≤ C * Real.exp (-β * x) := by
  let : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  obtain ⟨C₀, α, _, hα, hd₀⟩ := exists_norm_exp_neg_smul_le_of_re_pos hB₀
  set β : ℝ := α / 2; have hβ : 0 < β := half_pos hα
  have htend : Tendsto (fun t : ℝ ↦ C₀ * Real.exp (-β * t)) atTop (𝓝 0) := by
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hβ))).const_mul C₀
  obtain ⟨t₁, ht₁⟩ := Filter.eventually_atTop.mp
    (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  set t₀ : ℝ := max t₁ 1; have ht₀_pos : 0 < t₀ := lt_of_lt_of_le zero_lt_one (le_max_right t₁ 1)
  have ht₀_bound : C₀ * Real.exp (-β * t₀) < 1 / 2 := ht₁ t₀ (le_max_left t₁ 1)
  let X : Matrix n n ℂ → Matrix n n ℂ := fun B ↦ t₀ • ((β : ℝ) • (1 : Matrix n n ℂ) - B)
  have hX_cont : Continuous (fun B ↦ NormedSpace.exp (X B)) :=
    (NormedSpace.contDiff_exp (𝕂 := ℝ) (k := ⊤)).continuous.comp
      ((continuous_const.sub continuous_id).const_smul t₀)
  have hX₀_norm : ‖NormedSpace.exp (X B₀)‖ < 1 / 2 := by
    have hsplit : X B₀ = (β * t₀) • (1 : Matrix n n ℂ) + (-t₀) • B₀ := by
      dsimp only [X]; rw [smul_sub, smul_smul, mul_comm t₀ β, neg_smul, sub_eq_add_neg]
    rw [hsplit, NormedSpace.exp_add_of_commute ((Commute.one_left _).smul_left _),
      NormedSpace.exp_real_smul_one, smul_mul_assoc, Matrix.one_mul, norm_smul,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hle := mul_le_mul_of_nonneg_left (hd₀ t₀ ht₀_pos.le) (Real.exp_nonneg (β * t₀))
    have heq : Real.exp (β * t₀) * (C₀ * Real.exp (-α * t₀)) = C₀ * Real.exp (-β * t₀) := by
      rw [mul_left_comm, ← Real.exp_add]; congr 2; dsimp [β]; ring
    exact (hle.trans_eq heq).trans_lt ht₀_bound
  obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ :=
    Metric.continuousAt_iff.mp (continuous_norm.comp hX_cont).continuousAt (1 / 2) (by norm_num)
  set δ : ℝ := min δ₀ 1; set R₀ : ℝ := ‖X B₀‖ + t₀ * δ
  refine ⟨δ, Real.exp R₀, β, lt_min hδ₀_pos zero_lt_one, Real.exp_pos R₀, hβ, fun B hB x hx ↦ ?_⟩
  have hdist : dist B B₀ < δ₀ := by rw [dist_eq_norm]; exact hB.trans_le (min_le_left δ₀ 1)
  have hexp_le_one : ‖NormedSpace.exp (X B)‖ ≤ 1 := by
    have habs := Real.dist_eq ‖NormedSpace.exp (X B)‖ ‖NormedSpace.exp (X B₀)‖ ▸ hδ₀_ball hdist
    linarith [(abs_lt.mp habs).2, hX₀_norm]
  have hpow_le : ∀ m : ℕ, ‖NormedSpace.exp (X B) ^ m‖ ≤ 1 := fun m ↦ by
    cases m with
    | zero => simpa only [pow_zero] using Matrix.l2_opNorm_one_le
    | succ k => exact (norm_pow_le' _ k.succ_pos).trans (pow_le_one₀ (norm_nonneg _) hexp_le_one)
  have hXB_norm : ‖X B‖ ≤ R₀ := by
    have hsub : X B - X B₀ = t₀ • (B₀ - B) := by dsimp only [X]; rw [← smul_sub]; congr 1; abel
    calc ‖X B‖ = ‖X B₀ + (X B - X B₀)‖ := by rw [add_sub_cancel]
      _ ≤ ‖X B₀‖ + ‖X B - X B₀‖ := norm_add_le _ _
      _ = ‖X B₀‖ + t₀ * ‖B - B₀‖ := by
          rw [hsub]; congr 1; rw [norm_smul, Real.norm_of_nonneg ht₀_pos.le, norm_sub_rev]
      _ ≤ R₀ := by dsimp [R₀]; linarith [mul_le_mul_of_nonneg_left hB.le ht₀_pos.le]
  have hscale : ‖NormedSpace.exp (((x / t₀ : ℝ) : ℂ) • X B)‖ ≤ Real.exp R₀ := by
    have h1 := TauCeti.norm_exp_smul_le_mul_exp_norm_of_norm_exp_pow_le (𝕜 := ℂ)
      Matrix.l2_opNorm_one_le hpow_le (div_nonneg hx ht₀_pos.le)
    rw [one_mul] at h1; exact h1.trans (Real.exp_le_exp.mpr hXB_norm)
  have harg_eq : ((-x) • B : Matrix n n ℂ) =
      ((-β * x) • (1 : Matrix n n ℂ)) + ((x / t₀ : ℝ) : ℂ) • X B := by
    rw [show (((x / t₀ : ℝ) : ℂ) • X B) = (x / t₀) • X B by ext i j; simp [Complex.real_smul]]
    dsimp only [X]; rw [smul_smul, div_mul_cancel₀ x ht₀_pos.ne', smul_sub, smul_smul]; ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  rw [harg_eq, NormedSpace.exp_add_of_commute ((Commute.one_left _).smul_left _),
    NormedSpace.exp_real_smul_one, smul_mul_assoc, Matrix.one_mul, norm_smul,
    Real.norm_of_nonneg (Real.exp_nonneg _), mul_comm (Real.exp (-β * x))]
  exact mul_le_mul_of_nonneg_right hscale (Real.exp_nonneg _)

end FiniteIndex

end Helpers

/-! ### 2. Sylvester–Lyapunov Difference, Improper Integral, and Loewner Monotonicity -/

section LyapunovMonotonicity

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma conjTranspose_surfaceDecayGenerator {T R Q : Matrix n n ℝ}
    (hrot : IsRotationalPosDef T R Q) :
    (surfaceDecayGenerator T R Q)ᴴ =
      (surfaceImpedance T R Q - Complex.I • R.map (algebraMap ℝ ℂ)) *
        (T⁻¹).map (algebraMap ℝ ℂ) := by
  have hTinv_symm : (T⁻¹)ᵀ = T⁻¹ := by rw [Matrix.transpose_nonsing_inv, hrot.isSymm_left.eq]
  rw [surfaceDecayGenerator_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_add,
    hrot.isHermitian_surfaceImpedance.eq, Matrix.conjTranspose_smul,
    conjTranspose_map_real, Matrix.transpose_transpose, conjTranspose_map_real, hTinv_symm,
    Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]

/-- **Two-generator Sylvester–Lyapunov difference identity**: for rotationally positive definite
`(T, R, Q₁)` and `(T, R, Q₂)`, `E₁ᴴ * (M₁ - M₂) + (M₁ - M₂) * E₂ = (Q₁ - Q₂)_ℂ`. -/
theorem sylvester_surfaceImpedance_sub {T R Q₁ Q₂ : Matrix n n ℝ}
    (h₁ : IsRotationalPosDef T R Q₁) (h₂ : IsRotationalPosDef T R Q₂) :
    (surfaceDecayGenerator T R Q₁)ᴴ * (surfaceImpedance T R Q₁ - surfaceImpedance T R Q₂) +
        (surfaceImpedance T R Q₁ - surfaceImpedance T R Q₂) * surfaceDecayGenerator T R Q₂ =
      (Q₁ - Q₂).map (algebraMap ℝ ℂ) := by
  let M₁ := surfaceImpedance T R Q₁; let M₂ := surfaceImpedance T R Q₂
  let X₁ := M₁ - Complex.I • R.map (algebraMap ℝ ℂ)
  let X₂ := M₂ - Complex.I • R.map (algebraMap ℝ ℂ)
  let Y₁ := M₁ + Complex.I • (Rᵀ).map (algebraMap ℝ ℂ)
  let Y₂ := M₂ + Complex.I • (Rᵀ).map (algebraMap ℝ ℂ); let Tic := (T⁻¹).map (algebraMap ℝ ℂ)
  have hric₁ : X₁ * Tic * Y₁ = Q₁.map (algebraMap ℝ ℂ) :=
    sub_eq_zero.mp h₁.riccati_eq_surfaceImpedance
  have hric₂ : X₂ * Tic * Y₂ = Q₂.map (algebraMap ℝ ℂ) :=
    sub_eq_zero.mp h₂.riccati_eq_surfaceImpedance
  have hX : M₁ - M₂ = X₁ - X₂ := by dsimp [X₁, X₂]; abel
  have hY : M₁ - M₂ = Y₁ - Y₂ := by dsimp [Y₁, Y₂]; abel
  rw [conjTranspose_surfaceDecayGenerator h₁, surfaceDecayGenerator_def]
  change X₁ * Tic * (M₁ - M₂) + (M₁ - M₂) * (Tic * Y₂) = (Q₁ - Q₂).map (algebraMap ℝ ℂ)
  have hstep : X₁ * Tic * (M₁ - M₂) + (M₁ - M₂) * (Tic * Y₂) =
      X₁ * Tic * (Y₁ - Y₂) + (X₁ - X₂) * Tic * Y₂ := by
    rw [← Matrix.mul_assoc (M₁ - M₂) Tic Y₂]
    exact congrArg₂ (· + ·) (congrArg (X₁ * Tic * ·) hY) (congrArg (· * Tic * Y₂) hX)
  rw [hstep, Matrix.mul_sub (X₁ * Tic) Y₁ Y₂, Matrix.sub_mul X₁ X₂ Tic,
    Matrix.sub_mul (X₁ * Tic) (X₂ * Tic) Y₂, sub_add_sub_cancel, hric₁, hric₂, map_real_sub]

/-- **Single-generator quadratic Sylvester–Lyapunov identity**:
`E₁ᴴ * (M₁ - M₂) + (M₁ - M₂) * E₁ = (Q₁ - Q₂)_ℂ + (M₁ - M₂) * (T⁻¹)_ℂ * (M₁ - M₂)`. -/
theorem sylvester_surfaceImpedance_sub_single {T R Q₁ Q₂ : Matrix n n ℝ}
    (h₁ : IsRotationalPosDef T R Q₁) (h₂ : IsRotationalPosDef T R Q₂) :
    (surfaceDecayGenerator T R Q₁)ᴴ * (surfaceImpedance T R Q₁ - surfaceImpedance T R Q₂) +
        (surfaceImpedance T R Q₁ - surfaceImpedance T R Q₂) * surfaceDecayGenerator T R Q₁ =
      (Q₁ - Q₂).map (algebraMap ℝ ℂ) +
        (surfaceImpedance T R Q₁ - surfaceImpedance T R Q₂) * (T⁻¹).map (algebraMap ℝ ℂ) *
          (surfaceImpedance T R Q₁ - surfaceImpedance T R Q₂) := by
  let ΔM := surfaceImpedance T R Q₁ - surfaceImpedance T R Q₂
  have hdiffE : surfaceDecayGenerator T R Q₁ - surfaceDecayGenerator T R Q₂ =
      (T⁻¹).map (algebraMap ℝ ℂ) * ΔM := by
    dsimp only [ΔM]; rw [surfaceDecayGenerator_def, surfaceDecayGenerator_def, ← Matrix.mul_sub]
    congr 1; abel
  have hsplit : (surfaceDecayGenerator T R Q₁)ᴴ * ΔM + ΔM * surfaceDecayGenerator T R Q₁ =
      ((surfaceDecayGenerator T R Q₁)ᴴ * ΔM + ΔM * surfaceDecayGenerator T R Q₂) +
        ΔM * (surfaceDecayGenerator T R Q₁ - surfaceDecayGenerator T R Q₂) := by
    rw [Matrix.mul_sub ΔM, add_assoc, add_sub_cancel]
  dsimp only [ΔM] at hsplit hdiffE
  rw [hsplit, sylvester_surfaceImpedance_sub h₁ h₂, hdiffE, Matrix.mul_assoc]

/-- **Bochner integrability of the two-generator Lyapunov kernel** on `[0, ∞)`. -/
theorem integrableOn_exp_surfaceDecayGenerator_sub {T R Q₁ Q₂ : Matrix n n ℝ}
    (h₁ : IsRotationalPosDef T R Q₁) (h₂ : IsRotationalPosDef T R Q₂) :
    IntegrableOn (fun x : ℝ ↦ NormedSpace.exp ((-x) • (surfaceDecayGenerator T R Q₁)ᴴ) *
      (Q₁ - Q₂).map (algebraMap ℝ ℂ) * NormedSpace.exp ((-x) • surfaceDecayGenerator T R Q₂))
      (Set.Ici 0) :=
  integrableOn_exp_bilin
    (re_pos_of_mem_spectrum_conjTranspose h₁.re_pos_of_mem_spectrum_surfaceDecayGenerator)
    h₂.re_pos_of_mem_spectrum_surfaceDecayGenerator ((Q₁ - Q₂).map (algebraMap ℝ ℂ))

/-- **Two-generator improper Lyapunov integral representation** of `M₁ - M₂`. -/
theorem surfaceImpedance_sub_eq_integral {T R Q₁ Q₂ : Matrix n n ℝ}
    (h₁ : IsRotationalPosDef T R Q₁) (h₂ : IsRotationalPosDef T R Q₂) :
    surfaceImpedance T R Q₁ - surfaceImpedance T R Q₂ = ∫ x in Set.Ici (0 : ℝ),
      NormedSpace.exp ((-x) • (surfaceDecayGenerator T R Q₁)ᴴ) * (Q₁ - Q₂).map (algebraMap ℝ ℂ) *
        NormedSpace.exp ((-x) • surfaceDecayGenerator T R Q₂) :=
  eq_integral_exp_bilin_of_sylvester
    (re_pos_of_mem_spectrum_conjTranspose h₁.re_pos_of_mem_spectrum_surfaceDecayGenerator)
    h₂.re_pos_of_mem_spectrum_surfaceDecayGenerator (sylvester_surfaceImpedance_sub h₁ h₂)

/-- **Single-generator quadratic Lyapunov integral representation** of `M₁ - M₂`. -/
theorem surfaceImpedance_sub_eq_quadratic_integral {T R Q₁ Q₂ : Matrix n n ℝ}
    (h₁ : IsRotationalPosDef T R Q₁) (h₂ : IsRotationalPosDef T R Q₂) :
    surfaceImpedance T R Q₁ - surfaceImpedance T R Q₂ = ∫ x in Set.Ici (0 : ℝ),
      NormedSpace.exp ((-x) • (surfaceDecayGenerator T R Q₁)ᴴ) *
        ((Q₁ - Q₂).map (algebraMap ℝ ℂ) +
          (surfaceImpedance T R Q₁ - surfaceImpedance T R Q₂) * (T⁻¹).map (algebraMap ℝ ℂ) *
            (surfaceImpedance T R Q₁ - surfaceImpedance T R Q₂)) *
        NormedSpace.exp ((-x) • surfaceDecayGenerator T R Q₁) :=
  eq_integral_exp_bilin_of_sylvester
    (re_pos_of_mem_spectrum_conjTranspose h₁.re_pos_of_mem_spectrum_surfaceDecayGenerator)
    h₁.re_pos_of_mem_spectrum_surfaceDecayGenerator (sylvester_surfaceImpedance_sub_single h₁ h₂)

private lemma posSemidef_quad_surfaceImpedance_sub {T R Q₁ Q₂ : Matrix n n ℝ}
    (h₁ : IsRotationalPosDef T R Q₁) (h₂ : IsRotationalPosDef T R Q₂) :
    ((surfaceImpedance T R Q₁ - surfaceImpedance T R Q₂) * (T⁻¹).map (algebraMap ℝ ℂ) *
      (surfaceImpedance T R Q₁ - surfaceImpedance T R Q₂)).PosSemidef := by
  have hΔMH := h₁.isHermitian_surfaceImpedance.sub h₂.isHermitian_surfaceImpedance
  simpa only [hΔMH.eq] using (posDef_map_real_iff.mpr
    h₁.posDef_left.inv).posSemidef.conjTranspose_mul_mul_same
      (surfaceImpedance T R Q₁ - surfaceImpedance T R Q₂)

/-- **Non-strict Loewner monotonicity of `surfaceImpedance`** with respect to `Q`. -/
theorem posSemidef_surfaceImpedance_sub_of_posSemidef {T R Q₁ Q₂ : Matrix n n ℝ}
    (h₁ : IsRotationalPosDef T R Q₁) (h₂ : IsRotationalPosDef T R Q₂)
    (hQ : (Q₁ - Q₂).PosSemidef) :
    (surfaceImpedance T R Q₁ - surfaceImpedance T R Q₂).PosSemidef := by
  rw [surfaceImpedance_sub_eq_quadratic_integral h₁ h₂]
  exact posSemidef_integral_exp_conj h₁.re_pos_of_mem_spectrum_surfaceDecayGenerator
    ((posSemidef_map_real hQ).add (posSemidef_quad_surfaceImpedance_sub h₁ h₂))

/-- **Strict Loewner monotonicity of `surfaceImpedance`** with respect to `Q`. -/
theorem posDef_surfaceImpedance_sub_of_posDef {T R Q₁ Q₂ : Matrix n n ℝ}
    (h₁ : IsRotationalPosDef T R Q₁) (h₂ : IsRotationalPosDef T R Q₂) (hQ : (Q₁ - Q₂).PosDef) :
    (surfaceImpedance T R Q₁ - surfaceImpedance T R Q₂).PosDef := by
  rw [surfaceImpedance_sub_eq_quadratic_integral h₁ h₂]
  exact posDef_integral_exp_conj h₁.re_pos_of_mem_spectrum_surfaceDecayGenerator
    ((posDef_map_real_iff.mpr hQ).add_posSemidef (posSemidef_quad_surfaceImpedance_sub h₁ h₂))

end LyapunovMonotonicity

/-! ### 3. Affine & Quadratic-Speed Derivatives, Real Positivity, and Static Energy Block -/

section DerivativesAndEnergy

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Affine-parameter derivative of `surfaceImpedance`**: for symmetric `K` and rotationally
positive definite `(T, R, Q₀ - s₀ • K)`, `d/ds|_{s₀} M = -∫_0^∞ exp(-x E₀ᴴ) K_ℂ exp(-x E₀) dx`. -/
theorem hasDerivAt_surfaceImpedance_sub_smul {T R Q₀ K : Matrix n n ℝ} {s₀ : ℝ}
    (hK : K.IsSymm) (hrot : IsRotationalPosDef T R (Q₀ - s₀ • K)) :
    HasDerivAt (fun s : ℝ ↦ surfaceImpedance T R (Q₀ - s • K))
      (-∫ x in Set.Ici (0 : ℝ),
        NormedSpace.exp ((-x) • (surfaceDecayGenerator T R (Q₀ - s₀ • K))ᴴ) *
          K.map (algebraMap ℝ ℂ) *
          NormedSpace.exp ((-x) • surfaceDecayGenerator T R (Q₀ - s₀ • K))) s₀ := by
  let : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  let E₀ := surfaceDecayGenerator T R (Q₀ - s₀ • K); let Kc := K.map (algebraMap ℝ ℂ)
  let Q : ℝ → Matrix n n ℝ := fun s ↦ Q₀ - s • K
  let M : ℝ → Matrix n n ℂ := fun s ↦ surfaceImpedance T R (Q s)
  let E : ℝ → Matrix n n ℂ := fun s ↦ surfaceDecayGenerator T R (Q s)
  have hQ_cont : Continuous Q := continuous_const.sub (continuous_id.smul continuous_const)
  have hQ_symm : ∀ s : ℝ, (Q s).IsSymm := fun s ↦ by
    have hrewrite : Q s = (Q₀ - s₀ • K) - (s - s₀) • K := by dsimp only [Q]; rw [sub_smul]; abel
    rw [hrewrite]; exact hrot.isSymm_right.sub (hK.smul (s - s₀))
  have hev_rot : ∀ᶠ s in 𝓝 s₀, IsRotationalPosDef T R (Q s) :=
    hrot.eventually_nhds continuousAt_const continuousAt_const hQ_cont.continuousAt
      (Eventually.of_forall fun _ ↦ hrot.isSymm_left) (Eventually.of_forall hQ_symm)
  have hE_cont : ContinuousAt (fun s : ℝ ↦ (E s)ᴴ) s₀ :=
    continuous_star.continuousAt.comp (continuousAt_surfaceDecayGenerator hrot
      continuousAt_const continuousAt_const hQ_cont.continuousAt)
  let F : ℝ → ℝ → Matrix n n ℂ :=
    fun s x ↦ NormedSpace.exp ((-x) • (E s)ᴴ) * Kc * NormedSpace.exp ((-x) • E₀)
  let J : ℝ → Matrix n n ℂ := fun s ↦ ∫ x in Set.Ici (0 : ℝ), F s x
  obtain ⟨δ, C₁, β₁, hδ, hC₁, hβ₁, hunif⟩ := exists_uniform_exp_neg_smul_bound
    (re_pos_of_mem_spectrum_conjTranspose hrot.re_pos_of_mem_spectrum_surfaceDecayGenerator)
  obtain ⟨C₂, α₂, _, hα₂, hd₂⟩ :=
    exists_norm_exp_neg_smul_le_of_re_pos hrot.re_pos_of_mem_spectrum_surfaceDecayGenerator
  have hev_ball : ∀ᶠ s in 𝓝 s₀, ‖(E s)ᴴ - E₀ᴴ‖ < δ := by
    simpa only [dist_eq_norm] using hE_cont.eventually (Metric.ball_mem_nhds E₀ᴴ hδ)
  let bound : ℝ → ℝ := fun x ↦ (C₁ * ‖Kc‖ * C₂) * Real.exp (-(β₁ + α₂) * x)
  have hbound_int : IntegrableOn bound (Set.Ici 0) :=
    (integrableOn_exp_mul_Ici_of_neg (neg_lt_zero.mpr (add_pos hβ₁ hα₂))).const_mul _
  have hJ_tendsto : Tendsto J (𝓝 s₀) (𝓝 (J s₀)) := by
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · exact Eventually.of_forall fun _ ↦
        ((((NormedSpace.contDiff_exp (𝕂 := ℝ) (k := ⊤)).continuous.comp
          (continuous_neg.smul continuous_const)).mul continuous_const).mul
          ((NormedSpace.contDiff_exp (𝕂 := ℝ) (k := ⊤)).continuous.comp
            (continuous_neg.smul continuous_const))).aestronglyMeasurable
    · filter_upwards [hev_ball] with s hs
      rw [ae_restrict_iff' measurableSet_Ici]; filter_upwards with x hx
      have hexp : Real.exp (-β₁ * x) * Real.exp (-α₂ * x) = Real.exp (-(β₁ + α₂) * x) := by
        rw [← Real.exp_add]; congr 1; ring
      calc ‖F s x‖ ≤ ‖NormedSpace.exp ((-x) • (E s)ᴴ)‖ * ‖Kc‖ * ‖NormedSpace.exp ((-x) • E₀)‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ (C₁ * Real.exp (-β₁ * x)) * ‖Kc‖ * (C₂ * Real.exp (-α₂ * x)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hunif (E s)ᴴ hs x hx) (norm_nonneg Kc))
              (hd₂ x hx) (norm_nonneg _)
              (mul_nonneg (mul_nonneg hC₁.le (Real.exp_nonneg _)) (norm_nonneg Kc))
        _ = bound x := by dsimp only [bound]; rw [← hexp]; ring
    · rw [ae_restrict_iff' measurableSet_Ici]; filter_upwards with x _
      exact (((NormedSpace.contDiff_exp (𝕂 := ℝ) (k := ⊤)).continuous.continuousAt.comp
        (hE_cont.const_smul (-x))).mul continuousAt_const).mul continuousAt_const
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  have hadd : Tendsto (fun h : ℝ ↦ s₀ + h) (𝓝 0) (𝓝 s₀) := by
    have hc : Continuous (fun h : ℝ ↦ s₀ + h) := continuous_const.add continuous_id
    simpa only [add_zero] using (hc.continuousAt (x := (0 : ℝ))).tendsto
  have hev_J_h : ∀ᶠ h in 𝓝 (0 : ℝ), ‖J (s₀ + h) - J s₀‖ ≤ ε := by
    filter_upwards [Metric.tendsto_nhds.mp (hJ_tendsto.comp hadd) ε hε] with h hh
    rw [dist_eq_norm] at hh; exact hh.le
  filter_upwards [hadd.eventually hev_rot, hev_J_h] with h hrot_h hJ_h
  have hQ_sub : Q (s₀ + h) - Q s₀ = (-h) • K := by ext i j; simp [Q]; ring
  have hM_sub : M (s₀ + h) - M s₀ = (-h) • J (s₀ + h) := by
    dsimp only [M]; rw [surfaceImpedance_sub_eq_integral hrot_h hrot, hQ_sub, map_real_smul]
    have hpull : (fun x : ℝ ↦ NormedSpace.exp ((-x) • (E (s₀ + h))ᴴ) * ((-h) • Kc) *
        NormedSpace.exp ((-x) • E₀)) = fun x : ℝ ↦ (-h) • F (s₀ + h) x := by
      funext x; dsimp only [F]; rw [mul_smul_comm, smul_mul_assoc]
    rw [hpull, integral_smul]
  calc ‖M (s₀ + h) - M s₀ - h • (-J s₀)‖
      = ‖(-h) • (J (s₀ + h) - J s₀)‖ := by rw [hM_sub, smul_neg, ← neg_smul, ← smul_sub]
    _ = |h| * ‖J (s₀ + h) - J s₀‖ := by rw [norm_smul, Real.norm_eq_abs, abs_neg]
    _ ≤ |h| * ε := mul_le_mul_of_nonneg_left hJ_h (abs_nonneg h)
    _ = ε * ‖h‖ := by rw [Real.norm_eq_abs, mul_comm]

/-- Explicit `deriv` formula for `s ↦ surfaceImpedance T R (Q₀ - s • K)`. -/
theorem deriv_surfaceImpedance_sub_smul {T R Q₀ K : Matrix n n ℝ} {s₀ : ℝ}
    (hK : K.IsSymm) (hrot : IsRotationalPosDef T R (Q₀ - s₀ • K)) :
    deriv (fun s : ℝ ↦ surfaceImpedance T R (Q₀ - s • K)) s₀ = -∫ x in Set.Ici (0 : ℝ),
      NormedSpace.exp ((-x) • (surfaceDecayGenerator T R (Q₀ - s₀ • K))ᴴ) *
        K.map (algebraMap ℝ ℂ) *
        NormedSpace.exp ((-x) • surfaceDecayGenerator T R (Q₀ - s₀ • K)) :=
  (hasDerivAt_surfaceImpedance_sub_smul hK hrot).deriv

/-- **Quadratic-speed `HasDerivAt` formula** for `u ↦ surfaceImpedance T R (Q₀ - (k² u²) • K)`. -/
theorem hasDerivAt_surfaceImpedance_speed {T R Q₀ K : Matrix n n ℝ} (k v : ℝ)
    (hK : K.IsSymm) (hrot : IsRotationalPosDef T R (Q₀ - (k ^ 2 * v ^ 2) • K)) :
    HasDerivAt (fun u : ℝ ↦ surfaceImpedance T R (Q₀ - (k ^ 2 * u ^ 2) • K))
      (-(2 * k ^ 2 * v) • ∫ x in Set.Ici (0 : ℝ),
        NormedSpace.exp ((-x) • (surfaceDecayGenerator T R (Q₀ - (k ^ 2 * v ^ 2) • K))ᴴ) *
          K.map (algebraMap ℝ ℂ) *
          NormedSpace.exp ((-x) • surfaceDecayGenerator T R (Q₀ - (k ^ 2 * v ^ 2) • K))) v := by
  have hpow : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * v) v := by
    convert hasDerivAt_pow 2 v using 1; ring
  have hquad : HasDerivAt (fun u : ℝ ↦ k ^ 2 * u ^ 2) (2 * k ^ 2 * v) v :=
    (hpow.const_mul (k ^ 2)).congr_deriv (by ring)
  exact ((hasDerivAt_surfaceImpedance_sub_smul hK hrot).scomp v hquad).congr_deriv
    (by rw [smul_neg, ← neg_smul])

/-- **Vanishing speed derivative at `v = 0`** of `surfaceImpedance T R (Q₀ - (k² u²) • K)`. -/
theorem hasDerivAt_surfaceImpedance_speed_zero {T R Q₀ K : Matrix n n ℝ} (k : ℝ)
    (hK : K.IsSymm) (hrot : IsRotationalPosDef T R Q₀) :
    HasDerivAt (fun u : ℝ ↦ surfaceImpedance T R (Q₀ - (k ^ 2 * u ^ 2) • K)) 0 0 := by
  simpa using hasDerivAt_surfaceImpedance_speed k 0 hK (by simpa using hrot)

/-- `deriv (fun u ↦ surfaceImpedance T R (Q₀ - (k² u²) • K)) 0 = 0`. -/
theorem deriv_surfaceImpedance_speed_zero {T R Q₀ K : Matrix n n ℝ} (k : ℝ)
    (hK : K.IsSymm) (hrot : IsRotationalPosDef T R Q₀) :
    deriv (fun u : ℝ ↦ surfaceImpedance T R (Q₀ - (k ^ 2 * u ^ 2) • K)) 0 = 0 :=
  (hasDerivAt_surfaceImpedance_speed_zero k hK hrot).deriv

/-- **Strict negative definiteness of the positive-speed derivative**: for `K.PosDef`, `k ≠ 0`,
and `0 < v`, `-deriv (u ↦ surfaceImpedance T R (Q₀ - (k² u²) • K)) v` is `PosDef`. -/
theorem posDef_neg_deriv_surfaceImpedance_speed {T R Q₀ K : Matrix n n ℝ} {k v : ℝ}
    (hK : K.PosDef) (hk : k ≠ 0) (hv : 0 < v)
    (hrot : IsRotationalPosDef T R (Q₀ - (k ^ 2 * v ^ 2) • K)) :
    (-deriv (fun u : ℝ ↦ surfaceImpedance T R (Q₀ - (k ^ 2 * u ^ 2) • K)) v).PosDef := by
  have hKs : K.IsSymm := isHermitian_iff_isSymm.mp hK.isHermitian
  rw [(hasDerivAt_surfaceImpedance_speed k v hKs hrot).deriv, neg_smul, neg_neg]
  set I := ∫ x in Set.Ici (0 : ℝ),
    NormedSpace.exp ((-x) • (surfaceDecayGenerator T R (Q₀ - (k ^ 2 * v ^ 2) • K))ᴴ) *
      K.map (algebraMap ℝ ℂ) *
      NormedSpace.exp ((-x) • surfaceDecayGenerator T R (Q₀ - (k ^ 2 * v ^ 2) • K))
  have hI_pd : I.PosDef := posDef_integral_exp_conj
    hrot.re_pos_of_mem_spectrum_surfaceDecayGenerator (posDef_map_real_iff.mpr hK)
  set c : ℝ := 2 * k ^ 2 * v
  have hc : 0 < c := mul_pos (mul_pos zero_lt_two (sq_pos_of_ne_zero hk)) hv
  have hH : (c • I).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hI_pd.isHermitian.eq]
  refine PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul]
  have hc_c : (0 : ℂ) < (c : ℂ) := Complex.lt_def.mpr
    ⟨by rw [Complex.zero_re, Complex.ofReal_re]; exact hc,
      by rw [Complex.zero_im, Complex.ofReal_im]⟩
  exact mul_pos hc_c (hI_pd.dotProduct_mulVec_pos hx)

omit [DecidableEq n] in
private lemma trace_eq_zero_of_skew {W : Matrix n n ℝ} (hW : Wᵀ = -W) : W.trace = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h := congrFun (congrFun hW i) i
  simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.diag_apply] at h ⊢; linarith

omit [DecidableEq n] in
private lemma dotProduct_mulVec_eq_zero_of_skew {W : Matrix n n ℝ} (hW : Wᵀ = -W) (w : n → ℝ) :
    w ⬝ᵥ (W *ᵥ w) = 0 := by
  have h : w ⬝ᵥ (W *ᵥ w) = -(w ⬝ᵥ (W *ᵥ w)) := calc
    w ⬝ᵥ (W *ᵥ w) = (Wᵀ *ᵥ w) ⬝ᵥ w := by rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    _ = -(w ⬝ᵥ (W *ᵥ w)) := by rw [hW, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
  linarith

private lemma trace_surfaceImpedance_eq_ofReal {T R Q : Matrix n n ℝ}
    (hrot : IsRotationalPosDef T R Q) :
    (surfaceImpedance T R Q).trace = ((Real.pi * ((barnettLotheH T R Q)⁻¹).trace : ℝ) : ℂ) := by
  rw [surfaceImpedance_eq_real_sub_I_skew, Matrix.trace_sub, Matrix.trace_smul]
  have htr1 : ((Real.pi • (barnettLotheH T R Q)⁻¹).map (algebraMap ℝ ℂ)).trace =
      ((Real.pi * ((barnettLotheH T R Q)⁻¹).trace : ℝ) : ℂ) := by
    simp [Matrix.trace, Finset.mul_sum]
  have htr2 : ((surfaceImpedanceSkew T R Q).map (algebraMap ℝ ℂ)).trace = 0 := by
    rw [show ((surfaceImpedanceSkew T R Q).map (algebraMap ℝ ℂ)).trace =
      (((surfaceImpedanceSkew T R Q).trace : ℝ) : ℂ) by simp [Matrix.trace],
      trace_eq_zero_of_skew hrot.transpose_surfaceImpedanceSkew, Complex.ofReal_zero]
  rw [htr1, htr2, smul_zero, sub_zero]

/-- Under `IsRotationalPosDef T R Q`, the trace of `surfaceImpedance T R Q` is purely real. -/
theorem im_trace_surfaceImpedance_eq_zero {T R Q : Matrix n n ℝ}
    (hrot : IsRotationalPosDef T R Q) : (surfaceImpedance T R Q).trace.im = 0 := by
  rw [trace_surfaceImpedance_eq_ofReal hrot, Complex.ofReal_im]

/-- Under `IsRotationalPosDef T R Q`, `Re tr(M) = π * tr(H⁻¹)`. -/
theorem re_trace_surfaceImpedance_eq {T R Q : Matrix n n ℝ} (hrot : IsRotationalPosDef T R Q) :
    (surfaceImpedance T R Q).trace.re = Real.pi * ((barnettLotheH T R Q)⁻¹).trace := by
  rw [trace_surfaceImpedance_eq_ofReal hrot, Complex.ofReal_re]

/-- Under `IsRotationalPosDef T R Q` on `[Nonempty n]`, the real part of `tr(M)` is positive. -/
theorem re_trace_surfaceImpedance_pos [Nonempty n] {T R Q : Matrix n n ℝ}
    (hrot : IsRotationalPosDef T R Q) : 0 < (surfaceImpedance T R Q).trace.re := by
  rw [re_trace_surfaceImpedance_eq hrot]
  exact mul_pos Real.pi_pos hrot.posDef_inv_barnettLotheH.trace_pos

/-- Under `IsRotationalPosDef T R Q`, `0 ≤ (surfaceImpedance T R Q).trace.re`. -/
theorem re_trace_surfaceImpedance_nonneg {T R Q : Matrix n n ℝ}
    (hrot : IsRotationalPosDef T R Q) : 0 ≤ (surfaceImpedance T R Q).trace.re := by
  rw [re_trace_surfaceImpedance_eq hrot]
  exact mul_nonneg Real.pi_nonneg hrot.posDef_inv_barnettLotheH.posSemidef.trace_nonneg

private lemma dotProduct_surfaceImpedance_real_eq_ofReal {T R Q : Matrix n n ℝ}
    (hrot : IsRotationalPosDef T R Q) (w : n → ℝ) :
    star (fun i ↦ (w i : ℂ)) ⬝ᵥ (surfaceImpedance T R Q *ᵥ fun i ↦ (w i : ℂ)) =
      ((Real.pi * (w ⬝ᵥ ((barnettLotheH T R Q)⁻¹ *ᵥ w)) : ℝ) : ℂ) := by
  let wc : n → ℂ := fun i ↦ (w i : ℂ)
  have hmap_quad (A : Matrix n n ℝ) :
      star wc ⬝ᵥ (A.map (algebraMap ℝ ℂ) *ᵥ wc) = ((w ⬝ᵥ (A *ᵥ w) : ℝ) : ℂ) := by
    simp [wc, dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [surfaceImpedance_eq_real_sub_I_skew, Matrix.sub_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_smul, hmap_quad, hmap_quad,
    dotProduct_mulVec_eq_zero_of_skew hrot.transpose_surfaceImpedanceSkew w,
    Complex.ofReal_zero, smul_zero, sub_zero, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- For any real vector `w : n → ℝ`, `⟪w_ℂ, M w_ℂ⟫` has zero imaginary part. -/
theorem im_dotProduct_surfaceImpedance_real_eq_zero {T R Q : Matrix n n ℝ}
    (hrot : IsRotationalPosDef T R Q) (w : n → ℝ) :
    (star (fun i ↦ (w i : ℂ)) ⬝ᵥ (surfaceImpedance T R Q *ᵥ fun i ↦ (w i : ℂ))).im = 0 := by
  rw [dotProduct_surfaceImpedance_real_eq_ofReal hrot w, Complex.ofReal_im]

/-- For any real vector `w : n → ℝ`, `Re ⟪w_ℂ, M w_ℂ⟫ = π * (w ⬝ᵥ (H⁻¹ *ᵥ w))`. -/
theorem re_dotProduct_surfaceImpedance_real_eq {T R Q : Matrix n n ℝ}
    (hrot : IsRotationalPosDef T R Q) (w : n → ℝ) :
    (star (fun i ↦ (w i : ℂ)) ⬝ᵥ (surfaceImpedance T R Q *ᵥ fun i ↦ (w i : ℂ))).re =
      Real.pi * (w ⬝ᵥ ((barnettLotheH T R Q)⁻¹ *ᵥ w)) := by
  rw [dotProduct_surfaceImpedance_real_eq_ofReal hrot w, Complex.ofReal_re]

/-- For any real vector `w : n → ℝ`, `0 ≤ Re ⟪w_ℂ, M w_ℂ⟫`. -/
theorem re_dotProduct_surfaceImpedance_real_nonneg {T R Q : Matrix n n ℝ}
    (hrot : IsRotationalPosDef T R Q) (w : n → ℝ) :
    0 ≤ (star (fun i ↦ (w i : ℂ)) ⬝ᵥ (surfaceImpedance T R Q *ᵥ fun i ↦ (w i : ℂ))).re := by
  rw [re_dotProduct_surfaceImpedance_real_eq hrot w]
  exact mul_nonneg Real.pi_nonneg
    (hrot.posDef_inv_barnettLotheH.posSemidef.dotProduct_mulVec_nonneg w)

/-- For any nonzero real vector `w ≠ 0`, `0 < Re ⟪w_ℂ, M w_ℂ⟫`. -/
theorem re_dotProduct_surfaceImpedance_real_pos {T R Q : Matrix n n ℝ}
    (hrot : IsRotationalPosDef T R Q) {w : n → ℝ} (hw : w ≠ 0) :
    0 < (star (fun i ↦ (w i : ℂ)) ⬝ᵥ (surfaceImpedance T R Q *ᵥ fun i ↦ (w i : ℂ))).re := by
  rw [re_dotProduct_surfaceImpedance_real_eq hrot w]
  exact mul_pos Real.pi_pos (hrot.posDef_inv_barnettLotheH.dotProduct_mulVec_pos hw)

/-- The `2n × 2n` static surface-energy block matrix `[[T_ℂ, i (Rᵀ)_ℂ], [-i R_ℂ, Q_ℂ]]`. -/
noncomputable def surfaceEnergyBlock {m : Type*} (T R Q : Matrix m m ℝ) :
    Matrix (m ⊕ m) (m ⊕ m) ℂ :=
  Matrix.fromBlocks (T.map (algebraMap ℝ ℂ)) (Complex.I • (Rᵀ).map (algebraMap ℝ ℂ))
    ((-Complex.I) • R.map (algebraMap ℝ ℂ)) (Q.map (algebraMap ℝ ℂ))

theorem surfaceEnergyBlock_def {m : Type*} (T R Q : Matrix m m ℝ) :
    surfaceEnergyBlock T R Q =
      Matrix.fromBlocks (T.map (algebraMap ℝ ℂ)) (Complex.I • (Rᵀ).map (algebraMap ℝ ℂ))
        ((-Complex.I) • R.map (algebraMap ℝ ℂ)) (Q.map (algebraMap ℝ ℂ)) := by
  rw [surfaceEnergyBlock]

@[simp, grind =]
theorem surfaceEnergyBlock_zero {m : Type*} : surfaceEnergyBlock (0 : Matrix m m ℝ) 0 0 = 0 := by
  ext i j; cases i <;> cases j <;> simp [surfaceEnergyBlock_def]

omit [Fintype n] [DecidableEq n] in
/-- When `T` and `Q` are symmetric, `surfaceEnergyBlock T R Q` is Hermitian. -/
theorem isHermitian_surfaceEnergyBlock {T R Q : Matrix n n ℝ} (hT : T.IsSymm) (hQ : Q.IsSymm) :
    (surfaceEnergyBlock T R Q).IsHermitian := by
  rw [surfaceEnergyBlock_def]
  refine IsHermitian.fromBlocks (isHermitian_map_real_iff.mpr hT) ?_
    (isHermitian_map_real_iff.mpr hQ)
  rw [Matrix.conjTranspose_smul, conjTranspose_map_real, Matrix.transpose_transpose,
    Complex.star_def, Complex.conj_I]

/-- **Schur-complement characterization of `surfaceEnergyBlock` positive definiteness**:
`(surfaceEnergyBlock T R Q).PosDef ↔ T.PosDef ∧ (Q - R * T⁻¹ * Rᵀ).PosDef`. -/
theorem posDef_surfaceEnergyBlock_iff_schur {T R Q : Matrix n n ℝ}
    (hT : T.IsSymm) (hQ : Q.IsSymm) :
    (surfaceEnergyBlock T R Q).PosDef ↔ T.PosDef ∧ (Q - R * T⁻¹ * Rᵀ).PosDef := by
  let A := T.map (algebraMap ℝ ℂ); let B := Complex.I • (Rᵀ).map (algebraMap ℝ ℂ)
  let D := Q.map (algebraMap ℝ ℂ)
  have hBconj : Bᴴ = (-Complex.I) • R.map (algebraMap ℝ ℂ) := by
    simp only [B, Matrix.conjTranspose_smul, conjTranspose_map_real, Matrix.transpose_transpose,
      Complex.star_def, Complex.conj_I]
  have hP_eq : surfaceEnergyBlock T R Q = Matrix.fromBlocks A B Bᴴ D := by
    rw [surfaceEnergyBlock_def, hBconj]
  have hSchur_calc (hTpd : T.PosDef) :
      D - Bᴴ * A⁻¹ * B = (Q - R * T⁻¹ * Rᵀ).map (algebraMap ℝ ℂ) := by
    have hI : (-Complex.I) * Complex.I = (1 : ℂ) := by simp
    dsimp only [A, B, D]
    rw [hBconj, map_real_inv_of_posDef hTpd, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
      smul_smul, hI, one_smul, ← map_real_mul R T⁻¹, ← map_real_mul (R * T⁻¹) Rᵀ, ← map_real_sub]
  refine ⟨fun hP ↦ ?_, fun ⟨hTpd, hSpd⟩ ↦ ?_⟩
  · have hApd : A.PosDef := by
      refine PosDef.of_dotProduct_mulVec_pos (isHermitian_map_real_iff.mpr hT) fun u hu ↦ ?_
      have hx_ne : Sum.elim u (0 : n → ℂ) ≠ 0 := fun h0 ↦
        hu (funext fun i ↦ by simpa using congrFun h0 (Sum.inl i))
      simpa [hP_eq, fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type] using
        hP.dotProduct_mulVec_pos hx_ne
    have hTpd : T.PosDef := posDef_map_real_iff.mp hApd
    let _ : Invertible A := hApd.isUnit.invertible
    have hSchur_eq := hSchur_calc hTpd
    have hSchur_symm : (Q - R * T⁻¹ * Rᵀ).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_sub, hQ.eq, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hT.eq, Matrix.mul_assoc]
    refine ⟨hTpd, posDef_map_real_iff.mp ?_⟩; rw [← hSchur_eq]
    refine PosDef.of_dotProduct_mulVec_pos
      (hSchur_eq ▸ isHermitian_map_real_iff.mpr hSchur_symm) fun v hv ↦ ?_
    let x : n ⊕ n → ℂ := Sum.elim (-((A⁻¹ * B) *ᵥ v)) v
    have hx_ne : x ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by simpa [x] using congrFun h0 (Sum.inr i))
    have hpos := hP.dotProduct_mulVec_pos hx_ne
    rw [hP_eq, Matrix.dotProduct_mulVec] at hpos; dsimp only [x] at hpos
    rwa [schur_complement_eq₁₁ B D _ _ hApd.isHermitian, neg_add_cancel, dotProduct_zero,
      zero_add, ← Matrix.dotProduct_mulVec] at hpos
  · have hApd : A.PosDef := posDef_map_real_iff.mpr hTpd
    let _ : Invertible A := hApd.isUnit.invertible
    have hSchur_pd : (D - Bᴴ * A⁻¹ * B).PosDef := hSchur_calc hTpd ▸ posDef_map_real_iff.mpr hSpd
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_surfaceEnergyBlock hT hQ) fun x hx ↦ ?_
    rw [hP_eq, Matrix.dotProduct_mulVec, ← Sum.elim_comp_inl_inr x,
      schur_complement_eq₁₁ B D _ _ hApd.isHermitian,
      ← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec (star (x ∘ Sum.inr))]
    by_cases hvr : x ∘ Sum.inr = 0
    · have hvl : x ∘ Sum.inl ≠ 0 := fun hvl0 ↦ hx (by
        rw [← Sum.elim_comp_inl_inr x, hvl0, hvr]; ext k; cases k <;> rfl)
      rw [hvr, Matrix.mulVec_zero, add_zero, Matrix.mulVec_zero, dotProduct_zero, add_zero]
      exact hApd.dotProduct_mulVec_pos hvl
    · exact add_pos_of_nonneg_of_pos (hApd.posSemidef.dotProduct_mulVec_nonneg _)
        (hSchur_pd.dotProduct_mulVec_pos hvr)

/-- **Positive definiteness of `surfaceImpedance` from static energy block positivity**. -/
theorem IsRotationalPosDef.posDef_surfaceImpedance_of_posDef_surfaceEnergyBlock
    {T R Q : Matrix n n ℝ} (hrot : IsRotationalPosDef T R Q)
    (hP : (surfaceEnergyBlock T R Q).PosDef) : (surfaceImpedance T R Q).PosDef := by
  let M := surfaceImpedance T R Q; let E := surfaceDecayGenerator T R Q
  let J : Matrix (n ⊕ n) n ℂ :=
    Matrix.of fun r j ↦ Sum.casesOn r (fun i ↦ (-E) i j) (fun i ↦ (1 : Matrix n n ℂ) i j)
  have hJ_inj : Function.Injective J.mulVec := fun u v huv ↦ funext fun i ↦ by
    have h1 (w : n → ℂ) : (J *ᵥ w) (Sum.inr i) = w i := by
      change ((1 : Matrix n n ℂ) *ᵥ w) i = w i; rw [Matrix.one_mulVec]
    simpa only [h1] using congrFun huv (Sum.inr i)
  have hPJ_col : surfaceEnergyBlock T R Q * J =
      Matrix.of fun r j ↦ Sum.casesOn r (fun i ↦ (-M) i j) (fun i ↦ (M * E) i j) := by
    have hM_eq : T.map (algebraMap ℝ ℂ) * E - Complex.I • (Rᵀ).map (algebraMap ℝ ℂ) = M :=
      (surfaceImpedance_eq_mul_surfaceDecayGenerator hrot.posDef_left).symm
    have hric : (M - Complex.I • R.map (algebraMap ℝ ℂ)) * E = Q.map (algebraMap ℝ ℂ) := by
      have h := hrot.riccati_eq_surfaceImpedance
      rw [Matrix.mul_assoc, ← surfaceDecayGenerator_def] at h; exact sub_eq_zero.mp h
    have hME_eq : Complex.I • R.map (algebraMap ℝ ℂ) * E + Q.map (algebraMap ℝ ℂ) = M * E := by
      rw [← hric, Matrix.sub_mul]; abel
    ext r j; cases r with
    | inl i =>
      have hrow : (surfaceEnergyBlock T R Q * J) (Sum.inl i) j =
          (T.map (algebraMap ℝ ℂ) * (-E) +
            Complex.I • (Rᵀ).map (algebraMap ℝ ℂ) * (1 : Matrix n n ℂ)) i j := by
        simp [J, surfaceEnergyBlock_def, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type]
      rw [hrow, Matrix.mul_neg, Matrix.mul_one, ← hM_eq]
      simp only [Matrix.of_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply]; ring
    | inr i =>
      have hrow : (surfaceEnergyBlock T R Q * J) (Sum.inr i) j =
          (((-Complex.I) • R.map (algebraMap ℝ ℂ)) * (-E) +
            Q.map (algebraMap ℝ ℂ) * (1 : Matrix n n ℂ)) i j := by
        simp [J, surfaceEnergyBlock_def, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type,
          Finset.mul_sum, mul_assoc]
      rw [hrow, neg_smul, neg_mul_neg, Matrix.mul_one, hME_eq]; rfl
  have hPJ_eq : Jᴴ * surfaceEnergyBlock T R Q * J = Eᴴ * M + M * E := by
    rw [Matrix.mul_assoc, hPJ_col]; ext i j; rw [Matrix.mul_apply, Fintype.sum_sum_type]
    have h1 : (∑ k : n, Jᴴ i (Sum.inl k) * (-M) k j) = (Eᴴ * M) i j := by
      simp [J, Matrix.mul_apply]
    have h2 : (∑ k : n, Jᴴ i (Sum.inr k) * (M * E) k j) = (M * E) i j := by
      have hJ2 : ∀ k : n, Jᴴ i (Sum.inr k) = (1 : Matrix n n ℂ) i k := fun k ↦ by
        simp [J, Matrix.one_apply, eq_comm]
      simp_rw [hJ2]; change ((1 : Matrix n n ℂ) * (M * E)) i j = (M * E) i j; rw [Matrix.one_mul]
    simpa only [Matrix.of_apply, Matrix.add_apply] using congrArg₂ (· + ·) h1 h2
  have hZ_pd : (Eᴴ * M + M * E).PosDef := hPJ_eq ▸ hP.conjTranspose_mul_mul_same hJ_inj
  have hM_int : M = ∫ x in Set.Ici (0 : ℝ),
      NormedSpace.exp ((-x) • Eᴴ) * (Eᴴ * M + M * E) * NormedSpace.exp ((-x) • E) :=
    eq_integral_exp_bilin_of_sylvester
      (re_pos_of_mem_spectrum_conjTranspose hrot.re_pos_of_mem_spectrum_surfaceDecayGenerator)
      hrot.re_pos_of_mem_spectrum_surfaceDecayGenerator rfl
  change M.PosDef; rw [hM_int]
  exact posDef_integral_exp_conj hrot.re_pos_of_mem_spectrum_surfaceDecayGenerator hZ_pd

/-- **Positive definiteness of `surfaceImpedance` from Schur-complement positivity**. -/
theorem IsRotationalPosDef.posDef_surfaceImpedance_of_posDef_schur {T R Q : Matrix n n ℝ}
    (hrot : IsRotationalPosDef T R Q) (hS : (Q - R * T⁻¹ * Rᵀ).PosDef) :
    (surfaceImpedance T R Q).PosDef :=
  hrot.posDef_surfaceImpedance_of_posDef_surfaceEnergyBlock
    ((posDef_surfaceEnergyBlock_iff_schur hrot.isSymm_left hrot.isSymm_right).mpr
      ⟨hrot.posDef_left, hS⟩)

end DerivativesAndEnergy

/-! ### 4. `Fin 3` Positive Inertia, Secular Root Uniqueness, and `Fin 4` Sharpness -/

section FinThreeAndFour

/-- For symmetric `A` and skew-symmetric `K`, `A_ℂ + i • K_ℂ` is Hermitian. -/
theorem isHermitian_map_add_I_smul_of_skew {n : Type*} {A K : Matrix n n ℝ}
    (hA : A.IsSymm) (hK : Kᵀ = -K) :
    (A.map (algebraMap ℝ ℂ) + Complex.I • K.map (algebraMap ℝ ℂ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    conjTranspose_map_real, conjTranspose_map_real, hA.eq, hK, map_real_neg,
    Complex.star_def, Complex.conj_I, neg_smul, smul_neg, neg_neg]

/-- The determinant of any complex Hermitian matrix has zero imaginary part. -/
@[simp, grind =]
theorem im_det_eq_zero_of_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian) : (M.det).im = 0 := by
  have hcast : (∏ i, (hM.eigenvalues i : ℂ)) = ((∏ i, hM.eigenvalues i : ℝ) : ℂ) := by simp
  rw [hM.det_eq_prod_eigenvalues]; have him := congrArg Complex.im hcast
  rwa [Complex.ofReal_im] at him

private lemma finThree_card_symm_zero :
    (finCongr (Fintype.card_fin 3)).symm 0 = (0 : Fin (Fintype.card (Fin 3))) := Fin.ext rfl

private lemma finThree_card_symm_one :
    (finCongr (Fintype.card_fin 3)).symm 1 = (1 : Fin (Fintype.card (Fin 3))) :=
  Fin.ext (by change 1 = 1 % Fintype.card (Fin 3); rw [Fintype.card_fin])

private lemma finThree_card_symm_two :
    (finCongr (Fintype.card_fin 3)).symm 2 = (2 : Fin (Fintype.card (Fin 3))) :=
  Fin.ext (by change 2 = 2 % Fintype.card (Fin 3); rw [Fintype.card_fin])

/-- For any `3 × 3` complex Hermitian matrix `M`, `(M.det).re = λ₀(M) * λ₁(M) * λ₂(M)`. -/
theorem re_det_eq_mul_eigenvaluesInc_fin3 {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : M.IsHermitian) :
    (M.det).re = hM.eigenvaluesInc 0 * hM.eigenvaluesInc 1 * hM.eigenvaluesInc 2 := by
  have hdet : M.det =
      ((hM.eigenvaluesInc 0 * hM.eigenvaluesInc 1 * hM.eigenvaluesInc 2 : ℝ) : ℂ) := by
    rw [hM.det_eq_prod_eigenvalues,
      ← Equiv.prod_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 3))))]
    simp only [hM.eigenvalues_apply_equivOfCardEq]
    rw [← Equiv.prod_comp Fin.revPerm]; simp only [Fin.revPerm_apply, ← hM.eigenvaluesInc_def]
    rw [← Equiv.prod_comp (finCongr (Fintype.card_fin 3)).symm, Fin.prod_univ_three,
      finThree_card_symm_zero, finThree_card_symm_one, finThree_card_symm_two]
    push_cast; rfl
  rw [hdet, Complex.ofReal_re]

/-- **Three-dimensional positive inertia (`λ₁(M) > 0`)**: for `A.PosDef` and `Kᵀ = -K` on `Fin 3`,
the middle ascending eigenvalue of `M = A_ℂ + i • K_ℂ` is strictly positive. -/
theorem eigenvaluesInc_one_pos_of_posDef_real_fin3 {A K : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.PosDef) (hK : Kᵀ = -K) :
    0 < (isHermitian_map_add_I_smul_of_skew (isHermitian_iff_isSymm.mp hA.isHermitian) hK
      |>.eigenvaluesInc 1) := by
  let hM := isHermitian_map_add_I_smul_of_skew (isHermitian_iff_isSymm.mp hA.isHermitian) hK
  let M := A.map (algebraMap ℝ ℂ) + Complex.I • K.map (algebraMap ℝ ℂ)
  by_contra hnot; have hlam₁ : hM.eigenvaluesInc 1 ≤ 0 := not_lt.mp hnot
  have hlam₀ : hM.eigenvaluesInc 0 ≤ 0 := (hM.eigenvaluesInc_mono (Fin.zero_le _)).trans hlam₁
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 3)))
  let i₀ : Fin 3 := e ((0 : Fin (Fintype.card (Fin 3))).rev)
  let i₁ : Fin 3 := e ((1 : Fin (Fintype.card (Fin 3))).rev)
  have h0_ne_1 : (0 : Fin (Fintype.card (Fin 3))) ≠ 1 := fun h01_eq ↦ by
    have hv := congrArg Fin.val h01_eq
    rw [← finThree_card_symm_zero, ← finThree_card_symm_one] at hv
    exact (by decide : (0 : Fin 3) ≠ 1)
      (by simpa using congrArg (finCongr (Fintype.card_fin 3)) (Fin.ext hv))
  have hi_ne : i₀ ≠ i₁ := fun heq ↦ h0_ne_1 (Fin.rev_injective (e.injective heq))
  let v₀ := (hM.eigenvectorBasis i₀).ofLp; let v₁ := (hM.eigenvectorBasis i₁).ofLp
  have hv_mul (k : Fin (Fintype.card (Fin 3))) :
      M *ᵥ (hM.eigenvectorBasis (e k.rev)).ofLp =
        (hM.eigenvaluesInc k : ℂ) • (hM.eigenvectorBasis (e k.rev)).ofLp := by
    have h := hM.mulVec_eigenvectorBasis (e k.rev)
    have heig : hM.eigenvalues (e k.rev) = hM.eigenvaluesInc k := by
      dsimp only [e]; rw [hM.eigenvalues_apply_equivOfCardEq, ← hM.eigenvaluesInc_def]
    rw [heig] at h; exact h.trans (by ext j; simp [Complex.real_smul])
  have hnorm (i : Fin 3) :
      star (hM.eigenvectorBasis i).ofLp ⬝ᵥ (hM.eigenvectorBasis i).ofLp = 1 := by
    have hinner : ⟪hM.eigenvectorBasis i, hM.eigenvectorBasis i⟫_ℂ = (1 : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, hM.eigenvectorBasis.orthonormal.1 i]; norm_num
    rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hinner
  have horth {i j : Fin 3} (hij : i ≠ j) :
      star (hM.eigenvectorBasis i).ofLp ⬝ᵥ (hM.eigenvectorBasis j).ofLp = 0 := by
    have h := hM.eigenvectorBasis.orthonormal.2 hij; dsimp only at h
    rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
  let zFun : (Fin 4 → ℝ) → (Fin 3 → ℂ) := fun c ↦
    ((c 0 : ℂ) + Complex.I * (c 1 : ℂ)) • v₀ + ((c 2 : ℂ) + Complex.I * (c 3 : ℂ)) • v₁
  let imLin : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun c j ↦ (zFun c j).im
      map_add' := fun c d ↦ by
        ext j; simp only [zFun, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; simp; ring
      map_smul' := fun r c ↦ by
        ext j; simp only [zFun, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        push_cast; simp; ring }
  have hdim : Module.finrank ℝ (Fin 3 → ℝ) < Module.finrank ℝ (Fin 4 → ℝ) := by simp
  obtain ⟨c, hc_mem, hc_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := imLin) hdim)
  rw [LinearMap.mem_ker] at hc_mem
  let α₀ : ℂ := (c 0 : ℂ) + Complex.I * (c 1 : ℂ); let α₁ : ℂ := (c 2 : ℂ) + Complex.I * (c 3 : ℂ)
  let z : Fin 3 → ℂ := zFun c
  have hα_not_both : ¬ (α₀ = 0 ∧ α₁ = 0) := by
    rintro ⟨h0, h1⟩; apply hc_ne; ext k; fin_cases k
    · simpa [α₀] using congrArg Complex.re h0
    · simpa [α₀] using congrArg Complex.im h0
    · simpa [α₁] using congrArg Complex.re h1
    · simpa [α₁] using congrArg Complex.im h1
  have hz_norm_pos : 0 < Complex.normSq α₀ + Complex.normSq α₁ := by
    by_cases h0 : α₀ = 0
    · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _)
        (Complex.normSq_pos.mpr fun h10 ↦ hα_not_both ⟨h0, h10⟩)
    · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr h0) (Complex.normSq_nonneg _)
  have hdot_expand (β₀ β₁ : ℂ) : star z ⬝ᵥ (β₀ • v₀ + β₁ • v₁) = star α₀ * β₀ + star α₁ * β₁ := by
    dsimp only [z, zFun]
    rw [star_add, star_smul, star_smul, add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
      hnorm i₀, hnorm i₁, horth hi_ne, horth hi_ne.symm]
    simp [smul_eq_mul, α₀, α₁]
  have hz_le : (star z ⬝ᵥ (M *ᵥ z)).re ≤ 0 := by
    have hMz : M *ᵥ z = (α₀ * (hM.eigenvaluesInc 0 : ℂ)) • v₀ +
        (α₁ * (hM.eigenvaluesInc 1 : ℂ)) • v₁ := by
      dsimp only [z, zFun, v₀, v₁, i₀, i₁]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hv_mul 0, hv_mul 1,
        smul_smul, smul_smul]
    have hsq (α : ℂ) (r : ℝ) : (star α * (α * (r : ℂ))).re = r * Complex.normSq α := by
      rw [← mul_assoc, mul_comm (star α) α, Complex.star_def, Complex.mul_conj',
        ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]; ring
    rw [hMz, hdot_expand, Complex.add_re, hsq α₀, hsq α₁]
    exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg hlam₀ (Complex.normSq_nonneg _))
      (mul_nonpos_of_nonpos_of_nonneg hlam₁ (Complex.normSq_nonneg _))
  let w : Fin 3 → ℝ := fun j ↦ (z j).re
  have hzw : z = fun j ↦ (w j : ℂ) := funext fun j ↦ Complex.ext rfl (congrFun hc_mem j)
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    have hz0 : z = 0 := by rw [hzw, hw0]; ext j; simp
    have hzz := hdot_expand α₀ α₁
    rw [show α₀ • v₀ + α₁ • v₁ = z from rfl, hz0, star_zero, zero_dotProduct,
      mul_comm (star α₀) α₀, mul_comm (star α₁) α₁] at hzz
    have hre := congrArg Complex.re hzz
    simp only [Complex.zero_re, Complex.add_re, Complex.star_def, Complex.mul_conj',
      ← Complex.ofReal_pow, Complex.ofReal_re, ← Complex.normSq_eq_norm_sq] at hre
    linarith
  have hz_pos : 0 < (star z ⬝ᵥ (M *ᵥ z)).re := by
    have hmap_quad (B : Matrix (Fin 3) (Fin 3) ℝ) :
        star (fun j ↦ (w j : ℂ)) ⬝ᵥ (B.map (algebraMap ℝ ℂ) *ᵥ fun j ↦ (w j : ℂ)) =
          ((w ⬝ᵥ (B *ᵥ w) : ℝ) : ℂ) := by simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [hzw]; dsimp only [M]
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      hmap_quad A, hmap_quad K, dotProduct_mulVec_eq_zero_of_skew hK w,
      Complex.ofReal_zero, smul_zero, add_zero, Complex.ofReal_re]
    exact hA.dotProduct_mulVec_pos hw_ne
  linarith

/-- **Three-dimensional positive inertia (`λ₂(M) > 0`)**: the largest ascending eigenvalue of
`M = A_ℂ + i • K_ℂ` (`A.PosDef`, `Kᵀ = -K`) on `Fin 3` is also strictly positive. -/
theorem eigenvaluesInc_two_pos_of_posDef_real_fin3 {A K : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.PosDef) (hK : Kᵀ = -K) :
    0 < (isHermitian_map_add_I_smul_of_skew (isHermitian_iff_isSymm.mp hA.isHermitian) hK
      |>.eigenvaluesInc 2) := by
  let hM := isHermitian_map_add_I_smul_of_skew (isHermitian_iff_isSymm.mp hA.isHermitian) hK
  have h12 : (1 : Fin (Fintype.card (Fin 3))) ≤ 2 := by
    rw [← finThree_card_symm_one, ← finThree_card_symm_two]; exact Fin.le_def.mpr (by decide)
  exact (eigenvaluesInc_one_pos_of_posDef_real_fin3 hA hK).trans_le (hM.eigenvaluesInc_mono h12)

private lemma minEigenvalue_eq_eigenvaluesInc_zero_fin3 {M : Matrix (Fin 3) (Fin 3) ℂ}
    (hM : M.IsHermitian) : hM.minEigenvalue = hM.eigenvaluesInc 0 := hM.minEigenvalue_def

private lemma mul_eigenvaluesInc_one_two_pos_fin3 {A K : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.PosDef) (hK : Kᵀ = -K) :
    0 < (isHermitian_map_add_I_smul_of_skew (isHermitian_iff_isSymm.mp hA.isHermitian) hK
      |>.eigenvaluesInc 1) * (isHermitian_map_add_I_smul_of_skew
        (isHermitian_iff_isSymm.mp hA.isHermitian) hK |>.eigenvaluesInc 2) :=
  mul_pos (eigenvaluesInc_one_pos_of_posDef_real_fin3 hA hK)
    (eigenvaluesInc_two_pos_of_posDef_real_fin3 hA hK)

/-- **Three-dimensional determinant positivity criterion**: for `A.PosDef` and `Kᵀ = -K` on
`Fin 3`, `(A_ℂ + i • K_ℂ).PosDef ↔ 0 < ((A_ℂ + i • K_ℂ).det).re`. -/
theorem posDef_iff_re_det_pos_fin3 {A K : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.PosDef) (hK : Kᵀ = -K) :
    (A.map (algebraMap ℝ ℂ) + Complex.I • K.map (algebraMap ℝ ℂ)).PosDef ↔
      0 < ((A.map (algebraMap ℝ ℂ) + Complex.I • K.map (algebraMap ℝ ℂ)).det).re := by
  let hM := isHermitian_map_add_I_smul_of_skew (isHermitian_iff_isSymm.mp hA.isHermitian) hK
  rw [hM.posDef_iff_minEigenvalue_pos, re_det_eq_mul_eigenvaluesInc_fin3 hM,
    ← minEigenvalue_eq_eigenvaluesInc_zero_fin3 hM, mul_assoc]
  exact (mul_pos_iff_of_pos_right (mul_eigenvaluesInc_one_two_pos_fin3 hA hK)).symm

/-- **Three-dimensional secular singularity criterion**: `M.det = 0 ↔ hM.minEigenvalue = 0`. -/
theorem det_eq_zero_iff_minEigenvalue_eq_zero_fin3 {A K : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.PosDef) (hK : Kᵀ = -K) :
    (A.map (algebraMap ℝ ℂ) + Complex.I • K.map (algebraMap ℝ ℂ)).det = 0 ↔
      (isHermitian_map_add_I_smul_of_skew (isHermitian_iff_isSymm.mp hA.isHermitian) hK
        |>.minEigenvalue) = 0 := by
  let hM := isHermitian_map_add_I_smul_of_skew (isHermitian_iff_isSymm.mp hA.isHermitian) hK
  have hdet_eq : (A.map (algebraMap ℝ ℂ) + Complex.I • K.map (algebraMap ℝ ℂ)).det = 0 ↔
      ((A.map (algebraMap ℝ ℂ) + Complex.I • K.map (algebraMap ℝ ℂ)).det).re = 0 :=
    ⟨fun h ↦ by rw [h, Complex.zero_re], fun h ↦ Complex.ext h (im_det_eq_zero_of_isHermitian hM)⟩
  rw [hdet_eq, re_det_eq_mul_eigenvaluesInc_fin3 hM,
    ← minEigenvalue_eq_eigenvaluesInc_zero_fin3 hM, mul_assoc, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_right (mul_eigenvaluesInc_one_two_pos_fin3 hA hK).ne', Or.inl⟩

/-- **Three-dimensional negative-determinant criterion** (`Fin 3`). -/
theorem re_det_lt_zero_iff_minEigenvalue_lt_zero_fin3 {A K : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.PosDef) (hK : Kᵀ = -K) :
    ((A.map (algebraMap ℝ ℂ) + Complex.I • K.map (algebraMap ℝ ℂ)).det).re < 0 ↔
      (isHermitian_map_add_I_smul_of_skew (isHermitian_iff_isSymm.mp hA.isHermitian) hK
        |>.minEigenvalue) < 0 := by
  let hM := isHermitian_map_add_I_smul_of_skew (isHermitian_iff_isSymm.mp hA.isHermitian) hK
  have hp := mul_eigenvaluesInc_one_two_pos_fin3 hA hK
  rw [re_det_eq_mul_eigenvaluesInc_fin3 hM,
    ← minEigenvalue_eq_eigenvaluesInc_zero_fin3 hM, mul_assoc]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_neg_of_pos h hp⟩

private lemma surfaceImpedance_eq_add_I_neg_skew {n : Type*} [Fintype n] [DecidableEq n]
    (T R Q : Matrix n n ℝ) :
    surfaceImpedance T R Q = (Real.pi • (barnettLotheH T R Q)⁻¹).map (algebraMap ℝ ℂ) +
      Complex.I • (-surfaceImpedanceSkew T R Q).map (algebraMap ℝ ℂ) := by
  rw [surfaceImpedance_eq_real_sub_I_skew, map_real_neg, smul_neg, sub_eq_add_neg]

private lemma posDef_pi_smul_inv_barnettLotheH {n : Type*} [Fintype n] [DecidableEq n]
    {T R Q : Matrix n n ℝ} (hrot : IsRotationalPosDef T R Q) :
    (Real.pi • (barnettLotheH T R Q)⁻¹).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (hrot.isSymm_barnettLotheH.inv.smul Real.pi)) fun x hx ↦ ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos Real.pi_pos (hrot.posDef_inv_barnettLotheH.dotProduct_mulVec_pos hx)

private lemma skew_neg_surfaceImpedanceSkew {n : Type*} [Fintype n] [DecidableEq n]
    {T R Q : Matrix n n ℝ} (hrot : IsRotationalPosDef T R Q) :
    (-surfaceImpedanceSkew T R Q)ᵀ = -(-surfaceImpedanceSkew T R Q) := by
  rw [Matrix.transpose_neg, hrot.transpose_surfaceImpedanceSkew]

private lemma minEigenvalue_surfaceImpedance_eq_fin3 {T R Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hrot : IsRotationalPosDef T R Q) :
    hrot.isHermitian_surfaceImpedance.minEigenvalue =
      (isHermitian_map_add_I_smul_of_skew
        (isHermitian_iff_isSymm.mp (posDef_pi_smul_inv_barnettLotheH hrot).isHermitian)
        (skew_neg_surfaceImpedanceSkew hrot)).minEigenvalue :=
  hrot.isHermitian_surfaceImpedance.minEigenvalue_congr
    (surfaceImpedance_eq_add_I_neg_skew T R Q) _

/-- On `Fin 3`, `(surfaceImpedance T R Q).PosDef ↔ 0 < ((surfaceImpedance T R Q).det).re`. -/
theorem IsRotationalPosDef.posDef_surfaceImpedance_iff_re_det_pos_fin3
    {T R Q : Matrix (Fin 3) (Fin 3) ℝ} (hrot : IsRotationalPosDef T R Q) :
    (surfaceImpedance T R Q).PosDef ↔ 0 < ((surfaceImpedance T R Q).det).re := by
  rw [surfaceImpedance_eq_add_I_neg_skew]
  exact posDef_iff_re_det_pos_fin3 (posDef_pi_smul_inv_barnettLotheH hrot)
    (skew_neg_surfaceImpedanceSkew hrot)

/-- On `Fin 3`, `(surfaceImpedance T R Q).det = 0 ↔ hM.minEigenvalue = 0`. -/
theorem IsRotationalPosDef.det_surfaceImpedance_eq_zero_iff_minEigenvalue_eq_zero_fin3
    {T R Q : Matrix (Fin 3) (Fin 3) ℝ} (hrot : IsRotationalPosDef T R Q) :
    (surfaceImpedance T R Q).det = 0 ↔ hrot.isHermitian_surfaceImpedance.minEigenvalue = 0 := by
  rw [minEigenvalue_surfaceImpedance_eq_fin3 hrot]
  conv_lhs => rw [surfaceImpedance_eq_add_I_neg_skew]
  exact det_eq_zero_iff_minEigenvalue_eq_zero_fin3 (posDef_pi_smul_inv_barnettLotheH hrot)
    (skew_neg_surfaceImpedanceSkew hrot)

/-- On `Fin 3`, `((surfaceImpedance T R Q).det).re < 0 ↔ hM.minEigenvalue < 0`. -/
theorem IsRotationalPosDef.re_det_surfaceImpedance_lt_zero_iff_minEigenvalue_lt_zero_fin3
    {T R Q : Matrix (Fin 3) (Fin 3) ℝ} (hrot : IsRotationalPosDef T R Q) :
    ((surfaceImpedance T R Q).det).re < 0 ↔
      hrot.isHermitian_surfaceImpedance.minEigenvalue < 0 := by
  rw [minEigenvalue_surfaceImpedance_eq_fin3 hrot]
  conv_lhs => rw [surfaceImpedance_eq_add_I_neg_skew]
  exact re_det_lt_zero_iff_minEigenvalue_lt_zero_fin3 (posDef_pi_smul_inv_barnettLotheH hrot)
    (skew_neg_surfaceImpedanceSkew hrot)

private lemma minEigenvalue_lt_of_sub_posDef {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : (A - B).PosDef) :
    hB.minEigenvalue < hA.minEigenvalue := by
  let last : Fin (Fintype.card n) := ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hle := hB.le_eigenvalues₀_add hAB.isHermitian (i := last) (j := last) (k := last)
    (by dsimp [last]; have := Fintype.card_pos (α := n); omega)
  have hcongr : (hB.add hAB.isHermitian).eigenvalues₀ last = hA.eigenvalues₀ last := by
    have hc := (hB.add hAB.isHermitian).minEigenvalue_congr (add_sub_cancel B A) hA
    rwa [IsHermitian.minEigenvalue_eq_eigenvalues₀_last,
      IsHermitian.minEigenvalue_eq_eigenvalues₀_last] at hc
  rw [hcongr, ← hB.minEigenvalue_eq_eigenvalues₀_last,
    ← hAB.isHermitian.minEigenvalue_eq_eigenvalues₀_last,
    ← hA.minEigenvalue_eq_eigenvalues₀_last] at hle
  linarith [hAB.minEigenvalue_pos]

private lemma minEigenvalue_surfaceImpedance_strictAnti_fin3
    {T R Q₀ W : Matrix (Fin 3) (Fin 3) ℝ} {vHat k : ℝ} (hk : k ≠ 0) (hW : W.PosDef)
    {u v : ℝ} (hu : u ∈ Set.Ico 0 vHat) (hv : v ∈ Set.Ico 0 vHat) (huv : u < v)
    (hrotu : IsRotationalPosDef T R (Q₀ - (k ^ 2 * u ^ 2) • W))
    (hrotv : IsRotationalPosDef T R (Q₀ - (k ^ 2 * v ^ 2) • W)) :
    hrotv.isHermitian_surfaceImpedance.minEigenvalue <
      hrotu.isHermitian_surfaceImpedance.minEigenvalue := by
  have hc : 0 < k ^ 2 * v ^ 2 - k ^ 2 * u ^ 2 := by
    have hsq : u ^ 2 < v ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_nonneg hu.1, abs_of_nonneg hv.1]; exact huv)
    nlinarith [sq_pos_of_ne_zero hk]
  have hQ_pd : ((Q₀ - (k ^ 2 * u ^ 2) • W) - (Q₀ - (k ^ 2 * v ^ 2) • W)).PosDef := by
    rw [show (Q₀ - (k ^ 2 * u ^ 2) • W) - (Q₀ - (k ^ 2 * v ^ 2) • W) =
      (k ^ 2 * v ^ 2 - k ^ 2 * u ^ 2) • W by rw [sub_smul]; abel]
    have hWs := isHermitian_iff_isSymm.mp hW.isHermitian
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr (hWs.smul _)) fun x hx ↦ ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_pos hc (hW.dotProduct_mulVec_pos hx)
  exact minEigenvalue_lt_of_sub_posDef hrotu.isHermitian_surfaceImpedance
    hrotv.isHermitian_surfaceImpedance (posDef_surfaceImpedance_sub_of_posDef hrotu hrotv hQ_pd)

/-- **Unconditional uniqueness of subsonic secular roots** on `Set.Ico 0 vHat` (`Fin 3`). -/
theorem subsingleton_secular_roots_fin3 {T R Q₀ W : Matrix (Fin 3) (Fin 3) ℝ} {vHat k : ℝ}
    (hk : k ≠ 0) (hW : W.PosDef)
    (hrot : ∀ v ∈ Set.Ico 0 vHat, IsRotationalPosDef T R (Q₀ - (k ^ 2 * v ^ 2) • W))
    {u v : ℝ} (hu : u ∈ Set.Ico 0 vHat) (hv : v ∈ Set.Ico 0 vHat)
    (hdet_u : (surfaceImpedance T R (Q₀ - (k ^ 2 * u ^ 2) • W)).det = 0)
    (hdet_v : (surfaceImpedance T R (Q₀ - (k ^ 2 * v ^ 2) • W)).det = 0) : u = v := by
  have hlamu := (hrot u hu).det_surfaceImpedance_eq_zero_iff_minEigenvalue_eq_zero_fin3.mp hdet_u
  have hlamv := (hrot v hv).det_surfaceImpedance_eq_zero_iff_minEigenvalue_eq_zero_fin3.mp hdet_v
  rcases lt_trichotomy u v with huv | rfl | hvu
  · linarith [minEigenvalue_surfaceImpedance_strictAnti_fin3 hk hW hu hv huv
      (hrot u hu) (hrot v hv)]
  · rfl
  · linarith [minEigenvalue_surfaceImpedance_strictAnti_fin3 hk hW hv hu hvu
      (hrot v hv) (hrot u hu)]

/-- **Subcritical positivity characterization (`Fin 3`)**: `(M_v).PosDef ↔ v < vStar`. -/
theorem posDef_surfaceImpedance_iff_lt_secular_root_fin3
    {T R Q₀ W : Matrix (Fin 3) (Fin 3) ℝ} {vHat k vStar v : ℝ} (hk : k ≠ 0) (hW : W.PosDef)
    (hrot : ∀ u ∈ Set.Ico 0 vHat, IsRotationalPosDef T R (Q₀ - (k ^ 2 * u ^ 2) • W))
    (hvStar : vStar ∈ Set.Ico 0 vHat)
    (hdetStar : (surfaceImpedance T R (Q₀ - (k ^ 2 * vStar ^ 2) • W)).det = 0)
    (hv : v ∈ Set.Ico 0 vHat) :
    (surfaceImpedance T R (Q₀ - (k ^ 2 * v ^ 2) • W)).PosDef ↔ v < vStar := by
  have hlamStar :=
    (hrot vStar hvStar).det_surfaceImpedance_eq_zero_iff_minEigenvalue_eq_zero_fin3.mp hdetStar
  rw [(hrot v hv).isHermitian_surfaceImpedance.posDef_iff_minEigenvalue_pos]
  rcases lt_trichotomy v vStar with hlt | rfl | hgt
  · exact ⟨fun _ ↦ hlt, fun _ ↦ by
      linarith [minEigenvalue_surfaceImpedance_strictAnti_fin3 hk hW hv hvStar hlt
        (hrot v hv) (hrot vStar hvStar)]⟩
  · exact ⟨fun hpos ↦ by linarith, fun hlt ↦ (lt_irrefl _ hlt).elim⟩
  · exact ⟨fun hpos ↦ by
      linarith [minEigenvalue_surfaceImpedance_strictAnti_fin3 hk hW hvStar hv hgt
        (hrot vStar hvStar) (hrot v hv)], fun hlt ↦ (not_lt.mpr hgt.le hlt).elim⟩

/-- **Supercritical determinant negativity (`Fin 3`)** for `vStar < v` on `Set.Ico 0 vHat`. -/
theorem re_det_surfaceImpedance_lt_zero_of_gt_secular_root_fin3
    {T R Q₀ W : Matrix (Fin 3) (Fin 3) ℝ} {vHat k vStar v : ℝ} (hk : k ≠ 0) (hW : W.PosDef)
    (hrot : ∀ u ∈ Set.Ico 0 vHat, IsRotationalPosDef T R (Q₀ - (k ^ 2 * u ^ 2) • W))
    (hvStar : vStar ∈ Set.Ico 0 vHat)
    (hdetStar : (surfaceImpedance T R (Q₀ - (k ^ 2 * vStar ^ 2) • W)).det = 0)
    (hv : v ∈ Set.Ico 0 vHat) (hgt : vStar < v) :
    ((surfaceImpedance T R (Q₀ - (k ^ 2 * v ^ 2) • W)).det).re < 0 := by
  have hlamStar :=
    (hrot vStar hvStar).det_surfaceImpedance_eq_zero_iff_minEigenvalue_eq_zero_fin3.mp hdetStar
  rw [(hrot v hv).re_det_surfaceImpedance_lt_zero_iff_minEigenvalue_lt_zero_fin3]
  linarith [minEigenvalue_surfaceImpedance_strictAnti_fin3 hk hW hvStar hv hgt
    (hrot vStar hvStar) (hrot v hv)]

/-- **Necessary and sufficient criterion for a unique subsonic secular root** (`Fin 3`). -/
theorem existsUnique_secular_root_fin3_iff {T R Q₀ W : Matrix (Fin 3) (Fin 3) ℝ}
    {vHat k : ℝ} (hvHat : 0 < vHat) (hk : k ≠ 0) (hW : W.PosDef)
    (hrot : ∀ v ∈ Set.Ico 0 vHat, IsRotationalPosDef T R (Q₀ - (k ^ 2 * v ^ 2) • W)) :
    (∃! v : ℝ, v ∈ Set.Ico 0 vHat ∧ (surfaceImpedance T R (Q₀ - (k ^ 2 * v ^ 2) • W)).det = 0) ↔
      0 ≤ ((surfaceImpedance T R (Q₀ - (k ^ 2 * 0 ^ 2) • W)).det).re ∧
        ∃ v₁ ∈ Set.Ico 0 vHat,
          ((surfaceImpedance T R (Q₀ - (k ^ 2 * v₁ ^ 2) • W)).det).re ≤ 0 := by
  let M : ℝ → Matrix (Fin 3) (Fin 3) ℂ := fun v ↦ surfaceImpedance T R (Q₀ - (k ^ 2 * v ^ 2) • W)
  refine ⟨fun ⟨vStar, ⟨hvStar, hdetStar⟩, _⟩ ↦ ?_, fun ⟨hd0, v₁, hv₁, hdv₁⟩ ↦ ?_⟩
  · refine ⟨?_, vStar, hvStar, by rw [hdetStar, Complex.zero_re]⟩
    rcases hvStar.1.eq_or_lt with rfl | hpos
    · rw [hdetStar, Complex.zero_re]
    · have hpd0 : (M 0).PosDef := (posDef_surfaceImpedance_iff_lt_secular_root_fin3
        hk hW hrot hvStar hdetStar ⟨le_rfl, hvHat⟩).mpr hpos
      exact ((hrot 0 ⟨le_rfl, hvHat⟩).posDef_surfaceImpedance_iff_re_det_pos_fin3.mp hpd0).le
  · let d : ℝ → ℝ := fun v ↦ ((M v).det).re
    have hd_cont : ContinuousOn d (Set.Icc 0 v₁) := fun v hv ↦ by
      have hQ_cont : Continuous (fun u : ℝ ↦ Q₀ - (k ^ 2 * u ^ 2) • W) :=
        continuous_const.sub ((continuous_const.mul (continuous_id.pow 2)).smul continuous_const)
      have hM_cont : ContinuousAt M v := continuousAt_surfaceImpedance
        (hrot v ⟨hv.1, hv.2.trans_lt hv₁.2⟩) continuousAt_const continuousAt_const
        hQ_cont.continuousAt
      exact (Complex.continuous_re.continuousAt.comp
        (continuous_id.matrix_det.continuousAt.comp hM_cont)).continuousWithinAt
    obtain ⟨vStar, hvStar_icc, hvStar_re⟩ := intermediate_value_Icc' hv₁.1 hd_cont ⟨hdv₁, hd0⟩
    have hvStar_ico : vStar ∈ Set.Ico 0 vHat := ⟨hvStar_icc.1, hvStar_icc.2.trans_lt hv₁.2⟩
    have hvStar_det : (M vStar).det = 0 := Complex.ext hvStar_re
      (im_det_eq_zero_of_isHermitian (hrot vStar hvStar_ico).isHermitian_surfaceImpedance)
    exact ⟨vStar, ⟨hvStar_ico, hvStar_det⟩, fun u ⟨hu_ico, hu_det⟩ ↦
      subsingleton_secular_roots_fin3 hk hW hrot hu_ico hvStar_ico hu_det hvStar_det⟩

/-- Explicit `4 × 4` block-diagonal real skew-symmetric witness `blockDiag(2 J₂, 2 J₂)`. -/
def fin4SkewImpedanceWitnessK : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 2, 0, 0], ![-2, 0, 0, 0], ![0, 0, 0, 2], ![0, 0, -2, 0]]

theorem fin4SkewImpedanceWitnessK_def : fin4SkewImpedanceWitnessK =
    Matrix.of ![![0, 2, 0, 0], ![-2, 0, 0, 0], ![0, 0, 0, 2], ![0, 0, -2, 0]] := by
  rw [fin4SkewImpedanceWitnessK]

/-- **Dimension-4 sharpness witness**: `(M.det).re = 9 > 0` and `¬ M.PosDef` on `Fin 4`. -/
theorem posDef_re_det_pos_not_posDef_fin4_witness :
    let A : Matrix (Fin 4) (Fin 4) ℝ := 1; let K := fin4SkewImpedanceWitnessK
    let M : Matrix (Fin 4) (Fin 4) ℂ :=
      A.map (algebraMap ℝ ℂ) + Complex.I • K.map (algebraMap ℝ ℂ)
    A.PosDef ∧ Kᵀ = -K ∧ M.IsHermitian ∧ (M.det).re = 9 ∧ 0 < (M.det).re ∧ ¬ M.PosDef := by
  dsimp only; let A : Matrix (Fin 4) (Fin 4) ℝ := 1; let K := fin4SkewImpedanceWitnessK
  let M : Matrix (Fin 4) (Fin 4) ℂ := A.map (algebraMap ℝ ℂ) + Complex.I • K.map (algebraMap ℝ ℂ)
  have hK : Kᵀ = -K := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [K, fin4SkewImpedanceWitnessK_def]
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 2 * Complex.I], ![-2 * Complex.I, 1]]
  have hB_det : B.det = -3 := by
    rw [Matrix.det_fin_two]; simp only [B, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring_nf; rw [Complex.I_sq]; norm_num
  have hsub : M.submatrix (finSumFinEquiv (m := 2) (n := 2))
      (finSumFinEquiv (m := 2) (n := 2)) = Matrix.fromBlocks B 0 0 B := by
    ext r c; cases r <;> cases c <;> rename_i i j <;> fin_cases i <;> fin_cases j <;>
      simp [M, A, K, B, fin4SkewImpedanceWitnessK_def, finSumFinEquiv] <;> ring
  have hM_det : M.det = 9 := by
    rw [← Matrix.det_submatrix_equiv_self (finSumFinEquiv (m := 2) (n := 2)) M, hsub,
      Matrix.det_fromBlocks_zero₁₂, hB_det]; norm_num
  have hnot_pd : ¬ M.PosDef := fun hpd ↦ by
    let z : Fin 4 → ℂ := ![1, Complex.I, 0, 0]
    have hz : z ≠ 0 := fun h0 ↦ one_ne_zero (α := ℂ) (by simpa [z] using congrFun h0 0)
    have hquad : star z ⬝ᵥ (M *ᵥ z) = (-2 : ℂ) := by
      simp only [z, M, A, K, fin4SkewImpedanceWitnessK_def, dotProduct, Matrix.mulVec,
        Fin.sum_univ_four, Pi.star_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
        Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
        Complex.star_def, map_one, Complex.conj_I, map_zero]
      push_cast; ring_nf; rw [Complex.I_sq]; norm_num
    have hpos := (Complex.lt_def.mp (hpd.dotProduct_mulVec_pos hz)).1
    rw [hquad] at hpos; norm_num at hpos
  refine ⟨PosDef.one, hK, isHermitian_map_add_I_smul_of_skew isSymm_one hK, ?_, ?_, hnot_pd⟩ <;>
    · rw [hM_det]; norm_num

end FinThreeAndFour

end Matrix
