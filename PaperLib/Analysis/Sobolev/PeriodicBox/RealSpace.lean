module

public import PaperLib.Analysis.Sobolev.PeriodicBox.Embedding
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import TauCeti.Analysis.Normed.Lp.DiscreteConvolution

/-!
# Real-Valued Periodic Box Sobolev Spaces, Parity Subspaces, and Tame Products

This module extends `PeriodicBox.Basic` and `PeriodicBox.Embedding` with:

1. **Tame complex bilinear products (`mulL2`, `mulCLM`)**: for `s > d / 2`, Fourier convolution
   defines a continuous bilinear map `mulL2 hs : Hˢ →L[ℂ] H⁰ →L[ℂ] H⁰` bounded by
   `embeddingConst L s * ‖u‖ * ‖v‖`, compatible with `mul`, `conj`, `inclusion`, and pointwise
   multiplication in `L²(Ω)`. We also bundle `mul hs` as a continuous bilinear map `mulCLM hs`.
2. **Real-valued periodic Sobolev Hilbert space (`RealPeriodicBoxSobolev L s`)**: the closed real
   Hilbert subspace `{u : PeriodicBoxSobolev L s | conj u = u}`, with real inner product
   `⟪u, v⟫_ℝ = (⟪u.toComplex, v.toComplex⟫_ℂ).re`, Parseval identities, real Sobolev inclusions
   `realInclusion`, continuous Fourier coefficient functionals `realCoeffCLM`, constant functions
   `realConst`, and real trigonometric modes `realCosMode` and `realSinMode`.
3. **Real pointwise evaluation and `L∞` embedding (`evalReal`, `realEvalSupNorm`)**: for
   `u : RealPeriodicBoxSobolev (b - a) s`, `evalReal a b u x = (eval a b u.toComplex x).re`
   satisfies `(evalReal a b u x : ℂ) = eval a b u.toComplex x`, continuity and periodicity for
   `s > d / 2`, uniform and `L∞(Ω)` bounds, and exact cosine/sine formulas on trigonometric modes.
4. **Real bilinear products (`realMul`, `realMulL2`)**: restrictions of `mul` and `mulL2` to
   continuous real bilinear maps on `RealPeriodicBoxSobolev`.
5. **Zero-mean subspace, coordinate reflections, and parity subspaces**: the closed real Hilbert
   subspaces `zeroMeanSubmodule L s`, `evenInCoord L s j`, and `oddInCoord L s j`, the involutive
   isometric coordinate reflection `reflectCoord j`, complementary even/odd decomposition, parity
   multiplication rules for `realMul` and `realMulL2`, pointwise evaluation characterizations at
   `a = 0`, and concrete nontriviality and non-membership witnesses.

## Main declarations

* Tame complex bilinear products: `PeriodicBox.mulL2`, `PeriodicBox.mulL2_coeff`,
  `PeriodicBox.norm_mulL2_le`, `PeriodicBox.conj_mulL2`, `PeriodicBox.mulL2_inclusion_eq`,
  `PeriodicBox.toL2_mulL2_ae_eq`, `PeriodicBox.mulCLM`, `PeriodicBox.mulCLM_apply`.
* Real periodic Sobolev space: `PeriodicBox.RealPeriodicBoxSobolev`,
  `PeriodicBox.RealPeriodicBoxSobolev.coeff`, `PeriodicBox.RealPeriodicBoxSobolev.coeff_injective`,
  `PeriodicBox.RealPeriodicBoxSobolev.coeff_neg`,
  `PeriodicBox.RealPeriodicBoxSobolev.coeff_zero_im`, `PeriodicBox.inner_toComplex_eq_ofReal`,
  `PeriodicBox.RealPeriodicBoxSobolev.hasSum_norm_sq`,
  `PeriodicBox.RealPeriodicBoxSobolev.norm_sq_eq_tsum`,
  `PeriodicBox.RealPeriodicBoxSobolev.hasSum_inner`,
  `PeriodicBox.RealPeriodicBoxSobolev.norm_coeff_le`, `PeriodicBox.toComplexₗᵢ`,
  `PeriodicBox.realCoeffCLM`, `PeriodicBox.realInclusion`, `PeriodicBox.realConst`,
  `PeriodicBox.realCosMode`, `PeriodicBox.realSinMode`.
* Real evaluation and `L∞` embedding: `PeriodicBox.evalReal`, `PeriodicBox.ofReal_evalReal`,
  `PeriodicBox.continuous_evalReal`, `PeriodicBox.evalReal_periodic`, `PeriodicBox.abs_evalReal_le`,
  `PeriodicBox.evalReal_realCosMode`, `PeriodicBox.evalReal_realSinMode`,
  `PeriodicBox.realEvalSupNorm`, `PeriodicBox.abs_evalReal_le_realEvalSupNorm`,
  `PeriodicBox.realEvalSupNorm_le`, `PeriodicBox.eLpNorm_toL2_real_le`.
* Real bilinear products: `PeriodicBox.realMul`, `PeriodicBox.norm_realMul_le`,
  `PeriodicBox.evalReal_realMul`, `PeriodicBox.realMulL2`, `PeriodicBox.norm_realMulL2_le`,
  `PeriodicBox.realMulL2_realInclusion_eq`, `PeriodicBox.realMul_realConst_left`,
  `PeriodicBox.realMulL2_realConst_left`.
* Zero-mean, reflection, and parity subspaces: `PeriodicBox.zeroMeanSubmodule`,
  `PeriodicBox.isClosed_zeroMeanSubmodule`, `PeriodicBox.reflectCoord`,
  `PeriodicBox.reflectCoord_involutive`, `PeriodicBox.reflectCoord_realMul`,
  `PeriodicBox.reflectCoord_realMulL2`, `PeriodicBox.evalReal_reflectCoord`,
  `PeriodicBox.evenInCoord`, `PeriodicBox.oddInCoord`, `PeriodicBox.isClosed_evenInCoord`,
  `PeriodicBox.isClosed_oddInCoord`, `PeriodicBox.isCompl_evenInCoord_oddInCoord`,
  `PeriodicBox.mem_evenInCoord_iff_evalReal`, `PeriodicBox.mem_oddInCoord_iff_evalReal`.

## References

* Noah Stevenson, *Periodic Gravity-Capillary Roll Wave Solutions to the Inclined Viscous
  Shallow Water Equations in Two Dimensions*, arXiv:2407.03478 (2024) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace DiscreteConvolution

namespace PeriodicBox

/-! ### 1. Tame Complex `Hˢ × H⁰ → H⁰` Bilinear Product and Bundled `mulCLM` -/

section TameComplexMul

variable {d : ℕ} {L : Fin d → ℝ} {s : ℝ}

private theorem summable_coeff_mul_sub_L2 (hs : (d : ℝ) / 2 < s) (u : PeriodicBoxSobolev L s)
    (v : PeriodicBoxSobolev L 0) (k : Fin d → ℤ) :
    Summable fun m ↦ u.coeff m * v.coeff (k - m) := by
  have hbound (m : Fin d → ℤ) : ‖v.coeff (k - m)‖ ≤ (Real.sqrt (boxVol L))⁻¹ * ‖v‖ := by
    rw [le_inv_mul_iff₀ (Real.sqrt_pos.2 (boxVol_pos L))]
    simpa only [normWeight_def, sobolevWeight_zero_left, mul_one] using norm_coeff_le v (k - m)
  exact ((summable_norm_coeff hs u).mul_right ((Real.sqrt (boxVol L))⁻¹ * ‖v‖)).of_norm_bounded
    fun m ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hbound m) (norm_nonneg _)

private theorem tsum_enorm_coeff_le_aux (hs : (d : ℝ) / 2 < s) (u : PeriodicBoxSobolev L s) :
    (∑' k, ‖u.coeff k‖ₑ) ≤ ENNReal.ofReal (embeddingConst L s * ‖u‖) := by
  have h1 : (∑' k, ‖u.coeff k‖ₑ) = ENNReal.ofReal (∑' k, ‖u.coeff k‖) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) (summable_norm_coeff hs u)]
    exact tsum_congr fun k ↦ (ofReal_norm _).symm
  rw [h1]; exact ENNReal.ofReal_le_ofReal (tsum_norm_coeff_le hs u)

private theorem tsum_sq_enorm_L2_eq (v : PeriodicBoxSobolev L 0) :
    ENNReal.ofReal (boxVol L) * ∑' k, ‖v.coeff k‖ₑ ^ 2 = ENNReal.ofReal (‖v‖ ^ 2) := by
  have hsum : HasSum (fun k ↦ boxVol L * ‖v.coeff k‖ ^ 2) (‖v‖ ^ 2) := by
    simpa only [Real.rpow_zero, mul_one] using hasSum_norm_sq v
  have hnn : ∀ k, 0 ≤ boxVol L * ‖v.coeff k‖ ^ 2 := fun _ ↦
    mul_nonneg (boxVol_pos L).le (sq_nonneg _)
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnn hsum.summable, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [ENNReal.ofReal_mul (boxVol_pos L).le, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem tsum_sq_conv_L2_enorm_le (hs : (d : ℝ) / 2 < s) (u : PeriodicBoxSobolev L s)
    (v : PeriodicBoxSobolev L 0) :
    ENNReal.ofReal (boxVol L) * ∑' k, ‖∑' m, u.coeff m * v.coeff (k - m)‖ₑ ^ 2 ≤
      ENNReal.ofReal ((embeddingConst L s * ‖u‖ * ‖v‖) ^ 2) := by
  let α : (Fin d → ℤ) → ℝ≥0∞ := fun k ↦ ‖u.coeff k‖ₑ
  let β : (Fin d → ℤ) → ℝ≥0∞ := fun k ↦ ‖v.coeff k‖ₑ
  have hpt (k : Fin d → ℤ) : ‖∑' m, u.coeff m * v.coeff (k - m)‖ₑ ≤ (α ⋆ᵣ₊ β) k := by
    rw [DiscreteConvolution.addRingConvolution_eq_tsum_sub, ← (Equiv.subLeft k).tsum_eq]
    refine eNorm_tsum_le_tsum_eNorm.trans (_root_.tsum_le_tsum fun m ↦ ?_)
    simp only [α, β, Equiv.subLeft_apply, sub_sub_cancel, eNorm_mul, le_rfl]
  calc
    ENNReal.ofReal (boxVol L) * ∑' k, ‖∑' m, u.coeff m * v.coeff (k - m)‖ₑ ^ 2
        ≤ ENNReal.ofReal (boxVol L) * ∑' k, (α ⋆ᵣ₊ β) k ^ 2 := by gcongr with k; exact hpt k
    _ ≤ ENNReal.ofReal (boxVol L) * ((∑' k, α k) ^ 2 * ∑' k, β k ^ 2) := by
      gcongr; exact DiscreteConvolution.tsum_addRingConvolution_sq_le' α β
    _ = (∑' k, α k) ^ 2 * (ENNReal.ofReal (boxVol L) * ∑' k, β k ^ 2) := by ring
    _ ≤ ENNReal.ofReal (embeddingConst L s * ‖u‖) ^ 2 * ENNReal.ofReal (‖v‖ ^ 2) := by
      rw [tsum_sq_enorm_L2_eq v]; gcongr; exact tsum_enorm_coeff_le_aux hs u
    _ = ENNReal.ofReal ((embeddingConst L s * ‖u‖ * ‖v‖) ^ 2) := by
      rw [← ENNReal.ofReal_pow (mul_nonneg (embeddingConst_nonneg L s) (norm_nonneg u)),
        ← ENNReal.ofReal_mul (sq_nonneg _)]; congr 1; ring

private def mulL2Aux (hs : (d : ℝ) / 2 < s) (u : PeriodicBoxSobolev L s)
    (v : PeriodicBoxSobolev L 0) : PeriodicBoxSobolev L 0 where
  coeff k := ∑' m : Fin d → ℤ, u.coeff m * v.coeff (k - m)
  memℓp := by
    rw [memℓp_gen_iff (by norm_num)]
    have hle : ∑' k, ENNReal.ofReal (boxVol L * ‖∑' m, u.coeff m * v.coeff (k - m)‖ ^ 2) ≤
        ENNReal.ofReal ((embeddingConst L s * ‖u‖ * ‖v‖) ^ 2) := by
      refine (le_of_eq ?_).trans (tsum_sq_conv_L2_enorm_le hs u v)
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun k ↦ by
        rw [ENNReal.ofReal_mul (boxVol_pos L).le, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have hsum := (ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)).congr
      fun _ ↦ ENNReal.toReal_ofReal (mul_nonneg (boxVol_pos L).le (sq_nonneg _))
    convert hsum using 1; ext k
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, Real.norm_of_nonneg
      (normWeight_nonneg L 0 k), mul_pow, normWeight_sq, Real.rpow_zero, mul_one]

private theorem norm_mulL2Aux_le (hs : (d : ℝ) / 2 < s) (u : PeriodicBoxSobolev L s)
    (v : PeriodicBoxSobolev L 0) : ‖mulL2Aux hs u v‖ ≤ embeddingConst L s * ‖u‖ * ‖v‖ := by
  have hsq : ENNReal.ofReal (‖mulL2Aux hs u v‖ ^ 2) ≤
      ENNReal.ofReal ((embeddingConst L s * ‖u‖ * ‖v‖) ^ 2) :=
    (tsum_sq_enorm_L2_eq (mulL2Aux hs u v)).symm.trans_le (tsum_sq_conv_L2_enorm_le hs u v)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg (embeddingConst_nonneg L s) (norm_nonneg u)) (norm_nonneg v))
    two_ne_zero).1 ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 hsq)

/-- Tame complex bilinear product `Hˢ × H⁰ → H⁰` (`s > d / 2`) defined via Fourier convolution. -/
def mulL2 (hs : (d : ℝ) / 2 < s) :
    PeriodicBoxSobolev L s →L[ℂ] PeriodicBoxSobolev L 0 →L[ℂ] PeriodicBoxSobolev L 0 :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ mulL2Aux hs u v
          map_add' := fun v w ↦ PeriodicBoxSobolev.ext <| funext fun k ↦ by
            change (∑' m, u.coeff m * (v.coeff (k - m) + w.coeff (k - m))) =
              (∑' m, u.coeff m * v.coeff (k - m)) + ∑' m, u.coeff m * w.coeff (k - m)
            simp_rw [_root_.mul_add]
            exact (summable_coeff_mul_sub_L2 hs u v k).tsum_add
              (summable_coeff_mul_sub_L2 hs u w k)
          map_smul' := fun c v ↦ PeriodicBoxSobolev.ext <| funext fun k ↦ by
            change (∑' m, u.coeff m * (c * v.coeff (k - m))) =
              c * ∑' m, u.coeff m * v.coeff (k - m)
            simp_rw [mul_left_comm, tsum_mul_left] }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ PeriodicBoxSobolev.ext <| funext fun k ↦ by
        change (∑' m, (u₁.coeff m + u₂.coeff m) * v.coeff (k - m)) =
          (∑' m, u₁.coeff m * v.coeff (k - m)) + ∑' m, u₂.coeff m * v.coeff (k - m)
        simp_rw [_root_.add_mul]
        exact (summable_coeff_mul_sub_L2 hs u₁ v k).tsum_add (summable_coeff_mul_sub_L2 hs u₂ v k)
      map_smul' := fun c u ↦ LinearMap.ext fun v ↦ PeriodicBoxSobolev.ext <| funext fun k ↦ by
        change (∑' m, (c * u.coeff m) * v.coeff (k - m)) = c * ∑' m, u.coeff m * v.coeff (k - m)
        simp_rw [_root_.mul_assoc, tsum_mul_left] }
    (embeddingConst L s) (norm_mulL2Aux_le hs)

theorem mulL2_def (hs : (d : ℝ) / 2 < s) (u : PeriodicBoxSobolev L s)
    (v : PeriodicBoxSobolev L 0) :
    (mulL2 hs u v).coeff = fun k ↦ ∑' m : Fin d → ℤ, u.coeff m * v.coeff (k - m) := by rfl

@[simp] theorem mulL2_coeff (hs : (d : ℝ) / 2 < s) (u : PeriodicBoxSobolev L s)
    (v : PeriodicBoxSobolev L 0) (k : Fin d → ℤ) :
    (mulL2 hs u v).coeff k = ∑' m : Fin d → ℤ, u.coeff m * v.coeff (k - m) := by rfl

/-- **Tame `Hˢ × H⁰ → H⁰` product bound**:
`‖mulL2 hs u v‖ ≤ embeddingConst L s * ‖u‖ * ‖v‖`. -/
theorem norm_mulL2_le (hs : (d : ℝ) / 2 < s) (u : PeriodicBoxSobolev L s)
    (v : PeriodicBoxSobolev L 0) : ‖mulL2 hs u v‖ ≤ embeddingConst L s * ‖u‖ * ‖v‖ :=
  norm_mulL2Aux_le hs u v

/-- Conjugation commutes with the tame bilinear product `mulL2`. -/
theorem conj_mulL2 (hs : (d : ℝ) / 2 < s) (u : PeriodicBoxSobolev L s)
    (v : PeriodicBoxSobolev L 0) : conj (mulL2 hs u v) = mulL2 hs (conj u) (conj v) := by
  ext k; simp only [conj_coeff, mulL2_coeff]
  rw [← Complex.conjCLE_apply, Complex.conjCLE.map_tsum, ← (Equiv.neg (Fin d → ℤ)).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  simp only [Equiv.neg_apply, Complex.conjCLE_apply, map_mul]; congr 2; abel_nf

/-- On `Hˢ`, `mulL2` agrees with the Banach algebra product `mul` via `inclusion`. -/
theorem mulL2_inclusion_eq (hs : (d : ℝ) / 2 < s) (u v : PeriodicBoxSobolev L s) :
    mulL2 hs u (inclusion (nonneg_of_div_two_lt hs) v) =
      inclusion (nonneg_of_div_two_lt hs) (mul hs u v) := by ext k; simp

private theorem mulL2_eq_mulByBounded_eval (a b : Fin d → ℝ) (hab : ∀ j, a j < b j)
    (hs : (d : ℝ) / 2 < s) (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s)
    (v : PeriodicBoxSobolev (fun j ↦ b j - a j) 0) :
    mulL2 hs u v =
      mulByBounded a b hab (eval a b u) (continuous_eval a b hs u).aestronglyMeasurable
        ⟨embeddingConst (fun j ↦ b j - a j) s * ‖u‖, Eventually.of_forall (norm_eval_le a b hs u)⟩
        v := by
  let L := fun j ↦ b j - a j
  let hm := (continuous_eval a b hs u).aestronglyMeasurable (μ := volume.restrict (boxDomain a b))
  let hb : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (boxDomain a b), ‖eval a b u x‖ ≤ M :=
    ⟨embeddingConst L s * ‖u‖, Eventually.of_forall (norm_eval_le a b hs u)⟩
  have h1 : Tendsto (fun N ↦ mulL2 hs u (proj L 0 N v)) atTop (𝓝 (mulL2 hs u v)) :=
    ((mulL2 hs u).continuous.tendsto v).comp (tendsto_proj L 0 v)
  have h2 : Tendsto (fun N ↦ mulByBounded a b hab (eval a b u) hm hb (proj L 0 N v)) atTop
      (𝓝 (mulByBounded a b hab (eval a b u) hm hb v)) :=
    ((mulByBounded a b hab (eval a b u) hm hb).continuous.tendsto v).comp (tendsto_proj L 0 v)
  have heq : (fun N ↦ mulByBounded a b hab (eval a b u) hm hb (proj L 0 N v)) =
      fun N ↦ mulL2 hs u (proj L 0 N v) := funext fun N ↦ by
    have hproj : proj L 0 N v = inclusion (nonneg_of_div_two_lt hs) (projLift L 0 s N v) := by
      ext k; simp
    rw [hproj, mulL2_inclusion_eq, mulByBounded_eval_eq_mul a b hab hs u (projLift L 0 s N v) hm hb]
  rw [heq] at h2; exact tendsto_nhds_unique h1 h2

/-- Under `toL2`, `mulL2 hs u v` agrees almost everywhere on `boxDomain a b` with the pointwise
product `eval a b u * toL2 a b hab v`. -/
theorem toL2_mulL2_ae_eq_eval (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) (hs : (d : ℝ) / 2 < s)
    (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s)
    (v : PeriodicBoxSobolev (fun j ↦ b j - a j) 0) :
    (toL2 a b hab (mulL2 hs u v) : (Fin d → ℝ) → ℂ) =ᵐ[volume.restrict (boxDomain a b)]
      fun x ↦ eval a b u x * (toL2 a b hab v) x := by
  rw [mulL2_eq_mulByBounded_eval a b hab hs u v]; exact toL2_mulByBounded_ae_eq a b hab _ _ _ v

/-- Under `toL2`, `mulL2 hs u v` agrees almost everywhere on `boxDomain a b` with the pointwise
product `toL2 a b hab (inclusion _ u) * toL2 a b hab v`. -/
theorem toL2_mulL2_ae_eq (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) (hs : (d : ℝ) / 2 < s)
    (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s)
    (v : PeriodicBoxSobolev (fun j ↦ b j - a j) 0) :
    (toL2 a b hab (mulL2 hs u v) : (Fin d → ℝ) → ℂ) =ᵐ[volume.restrict (boxDomain a b)]
      fun x ↦ (toL2 a b hab (inclusion (nonneg_of_div_two_lt hs) u) x) * (toL2 a b hab v) x := by
  filter_upwards [toL2_mulL2_ae_eq_eval a b hab hs u v,
    toL2_inclusion_ae_eq_eval a b hab hs u] with x h1 h2; rw [h1, h2]

/-- The Banach algebra product `mul hs` bundled as a continuous complex bilinear map
`Hˢ →L[ℂ] Hˢ →L[ℂ] Hˢ`. -/
def mulCLM (hs : (d : ℝ) / 2 < s) :
    PeriodicBoxSobolev L s →L[ℂ] PeriodicBoxSobolev L s →L[ℂ] PeriodicBoxSobolev L s :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ mul hs u v
          map_add' := mul_add hs u
          map_smul' := fun c v ↦ mul_smul hs c u v }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ add_mul hs u₁ u₂ v
      map_smul' := fun c u ↦ LinearMap.ext fun v ↦ smul_mul hs c u v }
    (algConst L s) (norm_mul_le hs)

theorem mulCLM_def (hs : (d : ℝ) / 2 < s) (u v : PeriodicBoxSobolev L s) :
    mulCLM hs u v = mul hs u v := by rfl

@[simp] theorem mulCLM_apply (hs : (d : ℝ) / 2 < s) (u v : PeriodicBoxSobolev L s) :
    mulCLM hs u v = mul hs u v := by rfl

end TameComplexMul

/-! ### 2. Real-Valued Periodic Box Sobolev Hilbert Space `RealPeriodicBoxSobolev L s` -/

/-- The real-valued periodic box Sobolev space `Hˢ(Ω; ℝ)`, consisting of elements of
`PeriodicBoxSobolev L s` invariant under Fourier-space conjugation `conj`. -/
@[ext]
structure RealPeriodicBoxSobolev {d : ℕ} (L : Fin d → ℝ) (s : ℝ) where
  /-- The underlying complex periodic Sobolev element. -/
  toComplex : PeriodicBoxSobolev L s
  /-- Reality condition: invariance under Fourier-space conjugation. -/
  conj_toComplex : conj toComplex = toComplex

section RealSobolevSpace

variable {d : ℕ} {L : Fin d → ℝ} {s t : ℝ}

/-- The underlying-element map `RealPeriodicBoxSobolev L s → PeriodicBoxSobolev L s` is
injective. -/
theorem toComplex_injective :
    Function.Injective (RealPeriodicBoxSobolev.toComplex (L := L) (s := s)) :=
  fun _ _ ↦ RealPeriodicBoxSobolev.ext

namespace RealPeriodicBoxSobolev

/-- The `k`-th Fourier coefficient of a real-valued periodic box Sobolev element. -/
def coeff (u : RealPeriodicBoxSobolev L s) (k : Fin d → ℤ) : ℂ := u.toComplex.coeff k

theorem coeff_def (u : RealPeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    u.coeff k = u.toComplex.coeff k := by rfl

/-- The Fourier coefficient map on `RealPeriodicBoxSobolev L s` is injective. -/
theorem coeff_injective :
    Function.Injective (RealPeriodicBoxSobolev.coeff (L := L) (s := s)) := fun _ _ h ↦
  RealPeriodicBoxSobolev.ext <| PeriodicBoxSobolev.ext h

/-- Hermitian symmetry of Fourier coefficients of a real-valued element:
`u.coeff (-k) = starRingEnd ℂ (u.coeff k)`. -/
theorem coeff_neg (u : RealPeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    u.coeff (-k) = starRingEnd ℂ (u.coeff k) := by
  have h := congrArg (fun w : PeriodicBoxSobolev L s ↦ w.coeff (-k)) u.conj_toComplex
  simpa only [conj_coeff, neg_neg, coeff_def] using h.symm

/-- The zeroth Fourier coefficient of a real-valued element has vanishing imaginary part. -/
theorem coeff_zero_im (u : RealPeriodicBoxSobolev L s) : (u.coeff 0).im = 0 := by
  have h := u.coeff_neg 0; rw [neg_zero] at h; exact Complex.conj_eq_iff_im.1 h.symm

end RealPeriodicBoxSobolev

instance : Zero (RealPeriodicBoxSobolev L s) := ⟨⟨0, by ext k; simp⟩⟩

instance : Add (RealPeriodicBoxSobolev L s) :=
  ⟨fun u v ↦ ⟨u.toComplex + v.toComplex, by rw [conj_add, u.conj_toComplex, v.conj_toComplex]⟩⟩

instance : Neg (RealPeriodicBoxSobolev L s) :=
  ⟨fun u ↦ ⟨-u.toComplex, by
    ext k; rw [conj_coeff, neg_coeff, map_neg, ← conj_coeff, u.conj_toComplex, neg_coeff]⟩⟩

instance : Sub (RealPeriodicBoxSobolev L s) :=
  ⟨fun u v ↦ ⟨u.toComplex - v.toComplex, by
    ext k; rw [conj_coeff, sub_coeff, map_sub, ← conj_coeff, ← conj_coeff, u.conj_toComplex,
      v.conj_toComplex, sub_coeff]⟩⟩

instance : SMul ℝ (RealPeriodicBoxSobolev L s) :=
  ⟨fun r u ↦ ⟨r • u.toComplex, by
    ext k; rw [conj_coeff, real_smul_coeff, map_mul, Complex.conj_ofReal, ← conj_coeff,
      u.conj_toComplex, real_smul_coeff]⟩⟩

instance : SMul ℕ (RealPeriodicBoxSobolev L s) := ⟨fun n u ↦ (n : ℝ) • u⟩

instance : SMul ℤ (RealPeriodicBoxSobolev L s) := ⟨fun n u ↦ (n : ℝ) • u⟩

@[simp] theorem toComplex_zero : (0 : RealPeriodicBoxSobolev L s).toComplex = 0 := by rfl

@[simp] theorem toComplex_add (u v : RealPeriodicBoxSobolev L s) :
    (u + v).toComplex = u.toComplex + v.toComplex := by rfl

@[simp] theorem toComplex_neg (u : RealPeriodicBoxSobolev L s) :
    (-u).toComplex = -u.toComplex := by rfl

@[simp] theorem toComplex_sub (u v : RealPeriodicBoxSobolev L s) :
    (u - v).toComplex = u.toComplex - v.toComplex := by rfl

@[simp] theorem toComplex_smul (r : ℝ) (u : RealPeriodicBoxSobolev L s) :
    (r • u).toComplex = r • u.toComplex := by rfl

namespace RealPeriodicBoxSobolev
@[simp] theorem zero_coeff (k : Fin d → ℤ) : (0 : RealPeriodicBoxSobolev L s).coeff k = 0 := by rfl

@[simp] theorem add_coeff (u v : RealPeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    (u + v).coeff k = u.coeff k + v.coeff k := by rfl

@[simp] theorem neg_coeff (u : RealPeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    (-u).coeff k = -u.coeff k := by rfl

@[simp] theorem sub_coeff (u v : RealPeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    (u - v).coeff k = u.coeff k - v.coeff k := by rfl

@[simp] theorem smul_coeff (r : ℝ) (u : RealPeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    (r • u).coeff k = (r : ℂ) * u.coeff k := by
  rw [coeff_def, toComplex_smul, real_smul_coeff, coeff_def]
end RealPeriodicBoxSobolev

instance : AddCommGroup (RealPeriodicBoxSobolev L s) :=
  toComplex_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun u n ↦ by change (n : ℝ) • u.toComplex = n • u.toComplex; rw [← Nat.cast_smul_eq_nsmul ℝ])
    (fun u n ↦ by change (n : ℝ) • u.toComplex = n • u.toComplex; rw [← Int.cast_smul_eq_zsmul ℝ])

instance : Module ℝ (RealPeriodicBoxSobolev L s) :=
  toComplex_injective.module ℝ ⟨⟨RealPeriodicBoxSobolev.toComplex, rfl⟩, fun _ _ ↦ rfl⟩
    fun _ _ ↦ rfl

instance : NormedAddCommGroup (RealPeriodicBoxSobolev L s) :=
  NormedAddCommGroup.induced _ _
    ({ toFun := RealPeriodicBoxSobolev.toComplex
       map_zero' := rfl
       map_add' := fun _ _ ↦ rfl } : RealPeriodicBoxSobolev L s →+ PeriodicBoxSobolev L s)
    toComplex_injective

instance : NormedSpace ℝ (RealPeriodicBoxSobolev L s) :=
  NormedSpace.induced ℝ _ _
    ({ toFun := RealPeriodicBoxSobolev.toComplex
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : RealPeriodicBoxSobolev L s →ₗ[ℝ] PeriodicBoxSobolev L s)

@[simp] theorem norm_toComplex (u : RealPeriodicBoxSobolev L s) : ‖u.toComplex‖ = ‖u‖ := by rfl

instance : Inner ℝ (RealPeriodicBoxSobolev L s) := ⟨fun u v ↦ (⟪u.toComplex, v.toComplex⟫_ℂ).re⟩

instance : InnerProductSpace ℝ (RealPeriodicBoxSobolev L s) where
  norm_sq_eq_re_inner u := by
    change ‖u.toComplex‖ ^ 2 = (⟪u.toComplex, u.toComplex⟫_ℂ).re
    exact @InnerProductSpace.norm_sq_eq_re_inner ℂ _ _ _ _ u.toComplex
  conj_inner_symm u v := by
    change (⟪v.toComplex, u.toComplex⟫_ℂ).re = (⟪u.toComplex, v.toComplex⟫_ℂ).re
    rw [← inner_conj_symm, Complex.conj_re]
  add_left u v w := by
    change (⟪u.toComplex + v.toComplex, w.toComplex⟫_ℂ).re =
      (⟪u.toComplex, w.toComplex⟫_ℂ).re + (⟪v.toComplex, w.toComplex⟫_ℂ).re
    rw [inner_add_left, Complex.add_re]
  smul_left u v r := by
    change (⟪r • u.toComplex, v.toComplex⟫_ℂ).re = r * (⟪u.toComplex, v.toComplex⟫_ℂ).re
    rw [← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]

/-- The complex inner product of two real-valued elements is real and equals the cast of their
real inner product. -/
theorem inner_toComplex_eq_ofReal (u v : RealPeriodicBoxSobolev L s) :
    ⟪u.toComplex, v.toComplex⟫_ℂ = (⟪u, v⟫_ℝ : ℂ) := by
  have hconj : ⟪conj u.toComplex, conj v.toComplex⟫_ℂ =
      starRingEnd ℂ ⟪u.toComplex, v.toComplex⟫_ℂ := by
    refine (PeriodicBox.hasSum_inner (conj u.toComplex) (conj v.toComplex)).unique ?_
    have h1 := Complex.conjCLE.toContinuousLinearMap.hasSum
      (PeriodicBox.hasSum_inner u.toComplex v.toComplex)
    have h2 := (Equiv.neg (Fin d → ℤ)).hasSum_iff.2 h1
    refine h2.congr_fun fun k ↦ ?_
    simp only [Function.comp_def, Equiv.neg_apply, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, conj_coeff, map_mul, Complex.conj_ofReal, freqSq_neg,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [u.conj_toComplex, v.conj_toComplex] at hconj
  exact (Complex.conj_eq_iff_re.1 hconj.symm).symm

/-- Isometric real-linear embedding `RealPeriodicBoxSobolev L s →ₗᵢ[ℝ] PeriodicBoxSobolev L s`. -/
def toComplexₗᵢ : RealPeriodicBoxSobolev L s →ₗᵢ[ℝ] PeriodicBoxSobolev L s where
  toFun := RealPeriodicBoxSobolev.toComplex
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

theorem toComplexₗᵢ_def (u : RealPeriodicBoxSobolev L s) : toComplexₗᵢ u = u.toComplex := by rfl

@[simp] theorem toComplexₗᵢ_apply (u : RealPeriodicBoxSobolev L s) :
    toComplexₗᵢ u = u.toComplex := by rfl

private theorem continuous_conj : Continuous (conj (L := L) (s := s)) := by
  refine Isometry.continuous (isometry_iff_dist_eq.2 fun u v ↦ ?_)
  rw [dist_eq_norm, dist_eq_norm, show conj u - conj v = conj (u - v) by ext k; simp, norm_conj]

instance : CompleteSpace (RealPeriodicBoxSobolev L s) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hc : CauchySeq fun n ↦ (u n).toComplex :=
    (toComplexₗᵢ (L := L) (s := s)).isometry.uniformContinuous.comp_cauchySeq hu
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hc
  have hconj : conj w = w := by
    have h1 : Tendsto (fun n ↦ conj (u n).toComplex) atTop (𝓝 (conj w)) :=
      (continuous_conj.tendsto w).comp hw
    have h2 : Tendsto (fun n ↦ conj (u n).toComplex) atTop (𝓝 w) := by
      simpa only [RealPeriodicBoxSobolev.conj_toComplex] using hw
    exact tendsto_nhds_unique h1 h2
  refine ⟨⟨w, hconj⟩, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero] at hw ⊢
  simpa only [← norm_toComplex, toComplex_sub] using hw

namespace RealPeriodicBoxSobolev

/-- Parseval's norm identity for `RealPeriodicBoxSobolev L s`. -/
theorem hasSum_norm_sq (u : RealPeriodicBoxSobolev L s) :
    HasSum (fun k ↦ boxVol L * (1 + freqSq L k) ^ s * ‖u.coeff k‖ ^ 2) (‖u‖ ^ 2) :=
  PeriodicBox.hasSum_norm_sq u.toComplex

/-- Parseval's norm formula as a `tsum` for `RealPeriodicBoxSobolev L s`. -/
theorem norm_sq_eq_tsum (u : RealPeriodicBoxSobolev L s) :
    ‖u‖ ^ 2 = boxVol L * ∑' k, (1 + freqSq L k) ^ s * ‖u.coeff k‖ ^ 2 :=
  PeriodicBox.norm_sq_eq_tsum u.toComplex

/-- Parseval's real inner product identity for `RealPeriodicBoxSobolev L s`. -/
theorem hasSum_inner (u v : RealPeriodicBoxSobolev L s) :
    HasSum (fun k ↦ boxVol L * (1 + freqSq L k) ^ s *
      (starRingEnd ℂ (u.coeff k) * v.coeff k).re) ⟪u, v⟫_ℝ := by
  have h : HasSum (fun k ↦ (Complex.reCLM (((boxVol L * (1 + freqSq L k) ^ s : ℝ) : ℂ) *
      starRingEnd ℂ (u.toComplex.coeff k) * v.toComplex.coeff k))) ⟪u, v⟫_ℝ :=
    Complex.reCLM.hasSum (PeriodicBox.hasSum_inner u.toComplex v.toComplex)
  refine h.congr_fun fun k ↦ ?_
  simp only [Complex.reCLM_apply, coeff_def, _root_.mul_assoc, Complex.re_ofReal_mul]

/-- Each weighted Fourier coefficient of `u : RealPeriodicBoxSobolev L s` is bounded by `‖u‖`. -/
theorem norm_coeff_le (u : RealPeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    normWeight L s k * ‖u.coeff k‖ ≤ ‖u‖ :=
  PeriodicBox.norm_coeff_le u.toComplex k

end RealPeriodicBoxSobolev

/-- Continuous real-linear evaluation of the `k`-th Fourier coefficient on
`RealPeriodicBoxSobolev L s`. -/
def realCoeffCLM (L : Fin d → ℝ) (s : ℝ) (k : Fin d → ℤ) : RealPeriodicBoxSobolev L s →L[ℝ] ℂ :=
  ((coeffCLM L s k).restrictScalars ℝ).comp (toComplexₗᵢ (L := L) (s := s)).toContinuousLinearMap

theorem realCoeffCLM_def (L : Fin d → ℝ) (s : ℝ) (k : Fin d → ℤ)
    (u : RealPeriodicBoxSobolev L s) : realCoeffCLM L s k u = u.coeff k := by
  change coeffCLM L s k u.toComplex = u.coeff k
  rw [coeffCLM_apply, RealPeriodicBoxSobolev.coeff_def]

@[simp] theorem realCoeffCLM_apply (L : Fin d → ℝ) (s : ℝ) (k : Fin d → ℤ)
    (u : RealPeriodicBoxSobolev L s) : realCoeffCLM L s k u = u.coeff k :=
  realCoeffCLM_def L s k u

private def realInclusionAux (h : t ≤ s) (u : RealPeriodicBoxSobolev L s) :
    RealPeriodicBoxSobolev L t where
  toComplex := inclusion h u.toComplex
  conj_toComplex := by
    ext k; rw [conj_coeff, inclusion_coeff, ← conj_coeff, u.conj_toComplex, inclusion_coeff]

/-- Continuous real Sobolev inclusion `Hˢ(Ω; ℝ) →L[ℝ] Hᵗ(Ω; ℝ)` for `t ≤ s`. -/
def realInclusion (h : t ≤ s) : RealPeriodicBoxSobolev L s →L[ℝ] RealPeriodicBoxSobolev L t :=
  LinearMap.mkContinuous
    { toFun := realInclusionAux h
      map_add' := fun _ _ ↦ RealPeriodicBoxSobolev.ext (map_add (inclusion h) _ _)
      map_smul' := fun r u ↦ RealPeriodicBoxSobolev.ext <| by
        change inclusion h (r • u.toComplex) = r • inclusion h u.toComplex
        rw [← Complex.coe_smul, map_smul, Complex.coe_smul] }
    1 fun u ↦ by
      change ‖inclusion h u.toComplex‖ ≤ 1 * ‖u.toComplex‖
      rw [one_mul]; exact norm_inclusion_le h u.toComplex

theorem realInclusion_def (h : t ≤ s) (u : RealPeriodicBoxSobolev L s) :
    (realInclusion h u).toComplex = inclusion h u.toComplex := by rfl

@[simp] theorem toComplex_realInclusion (h : t ≤ s) (u : RealPeriodicBoxSobolev L s) :
    (realInclusion h u).toComplex = inclusion h u.toComplex := by rfl

@[simp] theorem realInclusion_coeff (h : t ≤ s) (u : RealPeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    (realInclusion h u).coeff k = u.coeff k := by
  rw [RealPeriodicBoxSobolev.coeff_def, toComplex_realInclusion, inclusion_coeff,
    RealPeriodicBoxSobolev.coeff_def]

/-- The real Sobolev inclusion `Hˢ(Ω; ℝ) → Hᵗ(Ω; ℝ)` (`t ≤ s`) is a contraction. -/
theorem norm_realInclusion_le (h : t ≤ s) (u : RealPeriodicBoxSobolev L s) :
    ‖realInclusion h u‖ ≤ ‖u‖ := by
  rw [← norm_toComplex, toComplex_realInclusion, ← norm_toComplex]
  exact norm_inclusion_le h u.toComplex

/-- The real Sobolev inclusion `Hˢ(Ω; ℝ) → Hᵗ(Ω; ℝ)` (`t ≤ s`) is injective. -/
theorem realInclusion_injective (h : t ≤ s) : Function.Injective (realInclusion (L := L) h) :=
  fun _ _ huv ↦ RealPeriodicBoxSobolev.ext <| inclusion_injective h <| by
    simpa only [toComplex_realInclusion] using congrArg RealPeriodicBoxSobolev.toComplex huv

@[simp] theorem realInclusion_comp {r : ℝ} (h₁ : r ≤ t) (h₂ : t ≤ s)
    (u : RealPeriodicBoxSobolev L s) :
    realInclusion h₁ (realInclusion h₂ u) = realInclusion (h₁.trans h₂) u := by ext k; simp

@[simp] theorem realInclusion_refl (u : RealPeriodicBoxSobolev L s) :
    realInclusion le_rfl u = u := by ext k; simp

/-- The real constant function with value `c : ℝ` in `RealPeriodicBoxSobolev L s`. -/
def realConst (L : Fin d → ℝ) (s : ℝ) (c : ℝ) : RealPeriodicBoxSobolev L s where
  toComplex := single L s 0 (c : ℂ)
  conj_toComplex := by
    ext k; simp only [conj_coeff, single_coeff, neg_eq_zero]; split_ifs <;> simp

theorem realConst_def (L : Fin d → ℝ) (s : ℝ) (c : ℝ) :
    (realConst L s c).toComplex = single L s 0 (c : ℂ) := by rfl

@[simp] theorem toComplex_realConst (L : Fin d → ℝ) (s : ℝ) (c : ℝ) :
    (realConst L s c).toComplex = single L s 0 (c : ℂ) := by rfl

@[simp] theorem realConst_coeff (L : Fin d → ℝ) (s : ℝ) (c : ℝ) (k : Fin d → ℤ) :
    (realConst L s c).coeff k = if k = 0 then (c : ℂ) else 0 := by
  simp [RealPeriodicBoxSobolev.coeff_def]

/-- Concrete nontriviality witness: `RealPeriodicBoxSobolev L s` is nontrivial for every `L` and
`s`, witnessed by `realConst L s 1 ≠ 0`. -/
instance : Nontrivial (RealPeriodicBoxSobolev L s) :=
  ⟨⟨realConst L s 1, 0, fun h ↦ by
    have h0 := congrArg (fun u : RealPeriodicBoxSobolev L s ↦ u.coeff 0) h; simp at h0⟩⟩

/-- The real cosine mode `x ↦ cos(∑ j, freq L k j * (x j - a j))` in `RealPeriodicBoxSobolev L s`,
with Fourier coefficients `1 / 2` at `k` and `-k` (summing to `1` at `k = 0`). -/
def realCosMode (L : Fin d → ℝ) (s : ℝ) (k : Fin d → ℤ) : RealPeriodicBoxSobolev L s where
  toComplex := single L s k (1 / 2 : ℂ) + single L s (-k) (1 / 2 : ℂ)
  conj_toComplex := by
    ext m; simp only [conj_coeff, add_coeff, single_coeff, map_add, neg_eq_iff_eq_neg, neg_neg]
    rw [add_comm]; congr 1 <;> split_ifs <;> simp [map_ofNat]

theorem realCosMode_def (L : Fin d → ℝ) (s : ℝ) (k : Fin d → ℤ) :
    (realCosMode L s k).toComplex = single L s k (1 / 2 : ℂ) + single L s (-k) (1 / 2 : ℂ) := by
  rfl

@[simp] theorem toComplex_realCosMode (L : Fin d → ℝ) (s : ℝ) (k : Fin d → ℤ) :
    (realCosMode L s k).toComplex = single L s k (1 / 2 : ℂ) + single L s (-k) (1 / 2 : ℂ) := by
  rfl

@[simp] theorem realCosMode_coeff (L : Fin d → ℝ) (s : ℝ) (k m : Fin d → ℤ) :
    (realCosMode L s k).coeff m =
      (if m = k then (1 / 2 : ℂ) else 0) + (if m = -k then (1 / 2 : ℂ) else 0) := by
  simp [RealPeriodicBoxSobolev.coeff_def]

@[simp] theorem realCosMode_neg (L : Fin d → ℝ) (s : ℝ) (k : Fin d → ℤ) :
    realCosMode L s (-k) = realCosMode L s k := by ext m; simp [add_comm]

/-- The real sine mode `x ↦ sin(∑ j, freq L k j * (x j - a j))` in `RealPeriodicBoxSobolev L s`,
with Fourier coefficients `-i / 2` at `k` and `i / 2` at `-k` (cancelling to `0` at `k = 0`). -/
def realSinMode (L : Fin d → ℝ) (s : ℝ) (k : Fin d → ℤ) : RealPeriodicBoxSobolev L s where
  toComplex := single L s k (-Complex.I / 2) + single L s (-k) (Complex.I / 2)
  conj_toComplex := by
    ext m; simp only [conj_coeff, add_coeff, single_coeff, map_add, neg_eq_iff_eq_neg, neg_neg]
    rw [add_comm]; congr 1 <;> split_ifs <;> simp [neg_div, map_ofNat]

theorem realSinMode_def (L : Fin d → ℝ) (s : ℝ) (k : Fin d → ℤ) :
    (realSinMode L s k).toComplex =
      single L s k (-Complex.I / 2) + single L s (-k) (Complex.I / 2) := by rfl

@[simp] theorem toComplex_realSinMode (L : Fin d → ℝ) (s : ℝ) (k : Fin d → ℤ) :
    (realSinMode L s k).toComplex =
      single L s k (-Complex.I / 2) + single L s (-k) (Complex.I / 2) := by rfl

@[simp] theorem realSinMode_coeff (L : Fin d → ℝ) (s : ℝ) (k m : Fin d → ℤ) :
    (realSinMode L s k).coeff m =
      (if m = k then -Complex.I / 2 else 0) + (if m = -k then Complex.I / 2 else 0) := by
  simp [RealPeriodicBoxSobolev.coeff_def]

@[simp] theorem realSinMode_neg (L : Fin d → ℝ) (s : ℝ) (k : Fin d → ℤ) :
    realSinMode L s (-k) = -realSinMode L s k := by
  ext m; simp only [← RealPeriodicBoxSobolev.coeff_def, realSinMode_coeff, neg_neg,
    RealPeriodicBoxSobolev.neg_coeff, neg_add]
  rw [add_comm]; congr 1 <;> split_ifs <;> simp [neg_div]

end RealSobolevSpace

/-! ### 3. Real Pointwise Evaluation and `L∞` Embedding (`evalReal`, `realEvalSupNorm`) -/

section RealEvaluation

variable {d : ℕ}

/-- Real pointwise Fourier synthesis `evalReal a b u x = (eval a b u.toComplex x).re`. -/
def evalReal (a b : Fin d → ℝ) {s : ℝ} (u : RealPeriodicBoxSobolev (fun j ↦ b j - a j) s)
    (x : Fin d → ℝ) : ℝ := (eval a b u.toComplex x).re

theorem evalReal_def (a b : Fin d → ℝ) {s : ℝ} (u : RealPeriodicBoxSobolev (fun j ↦ b j - a j) s)
    (x : Fin d → ℝ) : evalReal a b u x = (eval a b u.toComplex x).re := by rfl

/-- Complex evaluation of a real-valued element equals the real cast of `evalReal`. -/
theorem ofReal_evalReal (a b : Fin d → ℝ) {s : ℝ}
    (u : RealPeriodicBoxSobolev (fun j ↦ b j - a j) s) (x : Fin d → ℝ) :
    (evalReal a b u x : ℂ) = eval a b u.toComplex x := by
  rw [evalReal_def]
  have h := eval_conj a b u.toComplex x; rw [u.conj_toComplex] at h
  exact Complex.conj_eq_iff_re.1 h.symm

/-- For `s > d / 2`, `evalReal a b u` is continuous on `ℝᵈ`. -/
theorem continuous_evalReal (a b : Fin d → ℝ) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u : RealPeriodicBoxSobolev (fun j ↦ b j - a j) s) : Continuous (evalReal a b u) :=
  Complex.continuous_re.comp (continuous_eval a b hs u.toComplex)

/-- `evalReal a b u` is periodic with respect to `∏ j, (b j - a j) ℤ` when `a j < b j`. -/
theorem evalReal_periodic {a b : Fin d → ℝ} (hab : ∀ j, a j < b j) {s : ℝ}
    (u : RealPeriodicBoxSobolev (fun j ↦ b j - a j) s) (x : Fin d → ℝ) (n : Fin d → ℤ) :
    evalReal a b u (fun j ↦ x j + (n j : ℝ) * (b j - a j)) = evalReal a b u x := by
  rw [evalReal_def, evalReal_def, eval_periodic hab u.toComplex x n]

@[simp] theorem evalReal_zero (a b : Fin d → ℝ) {s : ℝ} (x : Fin d → ℝ) :
    evalReal a b (0 : RealPeriodicBoxSobolev (fun j ↦ b j - a j) s) x = 0 := by simp [evalReal_def]

theorem evalReal_add (a b : Fin d → ℝ) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u v : RealPeriodicBoxSobolev (fun j ↦ b j - a j) s) (x : Fin d → ℝ) :
    evalReal a b (u + v) x = evalReal a b u x + evalReal a b v x := by
  rw [evalReal_def, evalReal_def, evalReal_def, toComplex_add,
    eval_add a b hs u.toComplex v.toComplex x, Complex.add_re]

theorem evalReal_sub (a b : Fin d → ℝ) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u v : RealPeriodicBoxSobolev (fun j ↦ b j - a j) s) (x : Fin d → ℝ) :
    evalReal a b (u - v) x = evalReal a b u x - evalReal a b v x := by
  rw [evalReal_def, evalReal_def, evalReal_def, toComplex_sub,
    eval_sub a b hs u.toComplex v.toComplex x, Complex.sub_re]

theorem evalReal_neg (a b : Fin d → ℝ) {s : ℝ}
    (u : RealPeriodicBoxSobolev (fun j ↦ b j - a j) s) (x : Fin d → ℝ) :
    evalReal a b (-u) x = -evalReal a b u x := by
  rw [evalReal_def, evalReal_def, toComplex_neg, eval_neg, Complex.neg_re]

theorem evalReal_smul (a b : Fin d → ℝ) {s : ℝ} (r : ℝ)
    (u : RealPeriodicBoxSobolev (fun j ↦ b j - a j) s) (x : Fin d → ℝ) :
    evalReal a b (r • u) x = r * evalReal a b u x := by
  rw [evalReal_def, evalReal_def, toComplex_smul, ← Complex.coe_smul, eval_smul,
    Complex.re_ofReal_mul]

@[simp] theorem evalReal_realInclusion (a b : Fin d → ℝ) {t s : ℝ} (h : t ≤ s)
    (u : RealPeriodicBoxSobolev (fun j ↦ b j - a j) s) (x : Fin d → ℝ) :
    evalReal a b (realInclusion h u) x = evalReal a b u x := by simp [evalReal_def]

/-- Pointwise uniform bound `|evalReal a b u x| ≤ embeddingConst (b - a) s * ‖u‖` for
`s > d / 2`. -/
theorem abs_evalReal_le (a b : Fin d → ℝ) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u : RealPeriodicBoxSobolev (fun j ↦ b j - a j) s) (x : Fin d → ℝ) :
    |evalReal a b u x| ≤ embeddingConst (fun j ↦ b j - a j) s * ‖u‖ := by
  have h := norm_eval_le a b hs u.toComplex x
  rwa [← ofReal_evalReal, Complex.norm_real, Real.norm_eq_abs, norm_toComplex] at h

/-- For `s > d / 2` and `a j < b j`, `evalReal a b` is injective. -/
theorem evalReal_injective (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) : Function.Injective (evalReal a b (s := s)) := fun u v huv ↦ by
  apply RealPeriodicBoxSobolev.ext; apply eval_injective a b hab hs
  ext x; rw [← ofReal_evalReal, ← ofReal_evalReal, congrFun huv x]

@[simp] theorem evalReal_realConst (a b : Fin d → ℝ) {s : ℝ} (c : ℝ) (x : Fin d → ℝ) :
    evalReal a b (realConst (fun j ↦ b j - a j) s c) x = c := by simp [evalReal_def]

private theorem eval_add_single (a b : Fin d → ℝ) {s : ℝ} (k₁ k₂ : Fin d → ℤ) (c₁ c₂ : ℂ)
    (x : Fin d → ℝ) :
    eval a b (single (fun j ↦ b j - a j) s k₁ c₁ + single (fun j ↦ b j - a j) s k₂ c₂) x =
      c₁ * boxChar a b k₁ x + c₂ * boxChar a b k₂ x := by
  have h1 : Summable fun m ↦ (single (fun j ↦ b j - a j) s k₁ c₁).coeff m * boxChar a b m x :=
    summable_of_ne_finset_zero (s := {k₁}) fun m hm ↦ by
      rw [single_coeff, ite_eq_right_iff.2 fun h ↦ absurd h (Finset.mem_singleton.not.1 hm),
        MulZeroClass.zero_mul]
  have h2 : Summable fun m ↦ (single (fun j ↦ b j - a j) s k₂ c₂).coeff m * boxChar a b m x :=
    summable_of_ne_finset_zero (s := {k₂}) fun m hm ↦ by
      rw [single_coeff, ite_eq_right_iff.2 fun h ↦ absurd h (Finset.mem_singleton.not.1 hm),
        MulZeroClass.zero_mul]
  rw [eval_def]; simp_rw [add_coeff, _root_.add_mul]
  rw [h1.tsum_add h2, ← eval_def, ← eval_def, eval_single, eval_single]

/-- Pointwise evaluation of `realCosMode` equals the real cosine of the phase
`∑ j, freq (b - a) k j * (x j - a j)`. -/
theorem evalReal_realCosMode (a b : Fin d → ℝ) {s : ℝ} (k : Fin d → ℤ) (x : Fin d → ℝ) :
    evalReal a b (realCosMode (fun j ↦ b j - a j) s k) x =
      Real.cos (∑ j, freq (fun i ↦ b i - a i) k j * (x j - a j)) := by
  set θ : ℝ := ∑ j, freq (fun i ↦ b i - a i) k j * (x j - a j)
  have hpos : boxChar a b k x = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [boxChar_def, _root_.mul_comm]
  have hneg : boxChar a b (-k) x = Complex.exp (-(θ : ℂ) * Complex.I) := by
    rw [← starRingEnd_boxChar, hpos, ← Complex.exp_conj]; simp [mul_neg]
  rw [evalReal_def, toComplex_realCosMode, eval_add_single, hpos, hneg]
  have hcos : (1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) +
      (1 / 2 : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) = (Real.cos θ : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]; ring
  rw [hcos, Complex.ofReal_re]

/-- Pointwise evaluation of `realSinMode` equals the real sine of the phase
`∑ j, freq (b - a) k j * (x j - a j)`. -/
theorem evalReal_realSinMode (a b : Fin d → ℝ) {s : ℝ} (k : Fin d → ℤ) (x : Fin d → ℝ) :
    evalReal a b (realSinMode (fun j ↦ b j - a j) s k) x =
      Real.sin (∑ j, freq (fun i ↦ b i - a i) k j * (x j - a j)) := by
  set θ : ℝ := ∑ j, freq (fun i ↦ b i - a i) k j * (x j - a j)
  have hpos : boxChar a b k x = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [boxChar_def, _root_.mul_comm]
  have hneg : boxChar a b (-k) x = Complex.exp (-(θ : ℂ) * Complex.I) := by
    rw [← starRingEnd_boxChar, hpos, ← Complex.exp_conj]; simp [mul_neg]
  rw [evalReal_def, toComplex_realSinMode, eval_add_single, hpos, hneg]
  have hsin : (-Complex.I / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) +
      (Complex.I / 2 : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) = (Real.sin θ : ℂ) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hI]; ring_nf
  rw [hsin, Complex.ofReal_re]

/-- The uniform supremum norm of `evalReal a b u`, defined as `evalSupNorm a b u.toComplex`. -/
def realEvalSupNorm (a b : Fin d → ℝ) {s : ℝ}
    (u : RealPeriodicBoxSobolev (fun j ↦ b j - a j) s) : ℝ := evalSupNorm a b u.toComplex

theorem realEvalSupNorm_def (a b : Fin d → ℝ) {s : ℝ}
    (u : RealPeriodicBoxSobolev (fun j ↦ b j - a j) s) :
    realEvalSupNorm a b u = evalSupNorm a b u.toComplex := by rfl

theorem realEvalSupNorm_eq_iSup (a b : Fin d → ℝ) {s : ℝ}
    (u : RealPeriodicBoxSobolev (fun j ↦ b j - a j) s) :
    realEvalSupNorm a b u = ⨆ x : Fin d → ℝ, |evalReal a b u x| := by
  rw [realEvalSupNorm_def, evalSupNorm_def]; congr 1; ext x
  rw [← ofReal_evalReal, Complex.norm_real, Real.norm_eq_abs]

theorem realEvalSupNorm_nonneg (a b : Fin d → ℝ) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u : RealPeriodicBoxSobolev (fun j ↦ b j - a j) s) : 0 ≤ realEvalSupNorm a b u :=
  evalSupNorm_nonneg a b hs u.toComplex

theorem abs_evalReal_le_realEvalSupNorm (a b : Fin d → ℝ) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u : RealPeriodicBoxSobolev (fun j ↦ b j - a j) s) (x : Fin d → ℝ) :
    |evalReal a b u x| ≤ realEvalSupNorm a b u := by
  have h := norm_eval_le_evalSupNorm a b hs u.toComplex x
  rwa [← ofReal_evalReal, Complex.norm_real, Real.norm_eq_abs] at h

theorem realEvalSupNorm_le (a b : Fin d → ℝ) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u : RealPeriodicBoxSobolev (fun j ↦ b j - a j) s) :
    realEvalSupNorm a b u ≤ embeddingConst (fun j ↦ b j - a j) s * ‖u‖ :=
  evalSupNorm_le a b hs u.toComplex

/-- `L∞(Ω)` embedding bound for `RealPeriodicBoxSobolev (b - a) s` (`s > d / 2`). -/
theorem eLpNorm_toL2_real_le (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) (u : RealPeriodicBoxSobolev (fun j ↦ b j - a j) s) :
    eLpNorm (toL2 a b hab (realInclusion (nonneg_of_div_two_lt hs) u).toComplex) ⊤
        (volume.restrict (boxDomain a b)) ≤
      ENNReal.ofReal (embeddingConst (fun j ↦ b j - a j) s * ‖u‖) := by
  rw [toComplex_realInclusion]; exact eLpNorm_toL2_inclusion_le a b hab hs u.toComplex

end RealEvaluation

/-! ### 4. Real Bilinear Products (`realMul`, `realMulL2`) -/

section RealBilinearProducts

variable {d : ℕ} {L : Fin d → ℝ} {s : ℝ}

private def realMulAux (hs : (d : ℝ) / 2 < s) (u v : RealPeriodicBoxSobolev L s) :
    RealPeriodicBoxSobolev L s :=
  ⟨mul hs u.toComplex v.toComplex, by rw [conj_mul, u.conj_toComplex, v.conj_toComplex]⟩

/-- Real Banach algebra bilinear product `Hˢ(Ω; ℝ) →L[ℝ] Hˢ(Ω; ℝ) →L[ℝ] Hˢ(Ω; ℝ)` for
`s > d / 2`. -/
def realMul (hs : (d : ℝ) / 2 < s) :
    RealPeriodicBoxSobolev L s →L[ℝ] RealPeriodicBoxSobolev L s →L[ℝ]
      RealPeriodicBoxSobolev L s :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ realMulAux hs u v
          map_add' := fun v w ↦ RealPeriodicBoxSobolev.ext (mul_add hs u.toComplex _ _)
          map_smul' := fun r v ↦ RealPeriodicBoxSobolev.ext <| by
            change mul hs u.toComplex (r • v.toComplex) = r • mul hs u.toComplex v.toComplex
            rw [← Complex.coe_smul, mul_smul, Complex.coe_smul] }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦
        RealPeriodicBoxSobolev.ext (add_mul hs u₁.toComplex u₂.toComplex v.toComplex)
      map_smul' := fun r u ↦ LinearMap.ext fun v ↦ RealPeriodicBoxSobolev.ext <| by
        change mul hs (r • u.toComplex) v.toComplex = r • mul hs u.toComplex v.toComplex
        rw [← Complex.coe_smul, smul_mul, Complex.coe_smul] }
    (algConst L s) fun u v ↦ by
      change ‖mul hs u.toComplex v.toComplex‖ ≤ algConst L s * ‖u.toComplex‖ * ‖v.toComplex‖
      exact norm_mul_le hs u.toComplex v.toComplex

theorem realMul_def (hs : (d : ℝ) / 2 < s) (u v : RealPeriodicBoxSobolev L s) :
    (realMul hs u v).toComplex = mul hs u.toComplex v.toComplex := by rfl

@[simp] theorem toComplex_realMul (hs : (d : ℝ) / 2 < s) (u v : RealPeriodicBoxSobolev L s) :
    (realMul hs u v).toComplex = mul hs u.toComplex v.toComplex := by rfl

@[simp] theorem realMul_coeff (hs : (d : ℝ) / 2 < s) (u v : RealPeriodicBoxSobolev L s)
    (k : Fin d → ℤ) :
    (realMul hs u v).coeff k = ∑' m : Fin d → ℤ, u.coeff m * v.coeff (k - m) := by
  rw [RealPeriodicBoxSobolev.coeff_def, toComplex_realMul, mul_coeff]; rfl

theorem realMul_comm (hs : (d : ℝ) / 2 < s) (u v : RealPeriodicBoxSobolev L s) :
    realMul hs u v = realMul hs v u :=
  RealPeriodicBoxSobolev.ext (mul_comm hs u.toComplex v.toComplex)

theorem realMul_assoc (hs : (d : ℝ) / 2 < s) (u v w : RealPeriodicBoxSobolev L s) :
    realMul hs (realMul hs u v) w = realMul hs u (realMul hs v w) :=
  RealPeriodicBoxSobolev.ext (mul_assoc hs u.toComplex v.toComplex w.toComplex)

/-- **Real Banach algebra product bound**: `‖realMul hs u v‖ ≤ algConst L s * ‖u‖ * ‖v‖`. -/
theorem norm_realMul_le (hs : (d : ℝ) / 2 < s) (u v : RealPeriodicBoxSobolev L s) :
    ‖realMul hs u v‖ ≤ algConst L s * ‖u‖ * ‖v‖ := norm_mul_le hs u.toComplex v.toComplex

/-- Pointwise evaluation is multiplicative on `RealPeriodicBoxSobolev`:
`evalReal a b (realMul hs u v) x = evalReal a b u x * evalReal a b v x`. -/
theorem evalReal_realMul (a b : Fin d → ℝ) (hs : (d : ℝ) / 2 < s)
    (u v : RealPeriodicBoxSobolev (fun j ↦ b j - a j) s) (x : Fin d → ℝ) :
    evalReal a b (realMul hs u v) x = evalReal a b u x * evalReal a b v x := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, ofReal_evalReal, ofReal_evalReal, ofReal_evalReal, toComplex_realMul,
    eval_mul a b hs]

/-- Multiplication on the left by `realConst L s c` acts as scalar multiplication by `c`. -/
theorem realMul_realConst_left (hs : (d : ℝ) / 2 < s) (c : ℝ) (u : RealPeriodicBoxSobolev L s) :
    realMul hs (realConst L s c) u = c • u := by
  ext k
  rw [← RealPeriodicBoxSobolev.coeff_def, ← RealPeriodicBoxSobolev.coeff_def, realMul_coeff,
    RealPeriodicBoxSobolev.smul_coeff, tsum_eq_single (0 : Fin d → ℤ) fun m hm ↦ by simp [hm]]
  simp

private def realMulL2Aux (hs : (d : ℝ) / 2 < s) (u : RealPeriodicBoxSobolev L s)
    (v : RealPeriodicBoxSobolev L 0) : RealPeriodicBoxSobolev L 0 :=
  ⟨mulL2 hs u.toComplex v.toComplex, by rw [conj_mulL2, u.conj_toComplex, v.conj_toComplex]⟩

/-- Tame real bilinear product `Hˢ(Ω; ℝ) →L[ℝ] H⁰(Ω; ℝ) →L[ℝ] H⁰(Ω; ℝ)` for `s > d / 2`. -/
def realMulL2 (hs : (d : ℝ) / 2 < s) :
    RealPeriodicBoxSobolev L s →L[ℝ] RealPeriodicBoxSobolev L 0 →L[ℝ]
      RealPeriodicBoxSobolev L 0 :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ realMulL2Aux hs u v
          map_add' := fun v w ↦ RealPeriodicBoxSobolev.ext (map_add (mulL2 hs u.toComplex) _ _)
          map_smul' := fun r v ↦ RealPeriodicBoxSobolev.ext <| by
            change mulL2 hs u.toComplex (r • v.toComplex) = r • mulL2 hs u.toComplex v.toComplex
            rw [← Complex.coe_smul, map_smul, Complex.coe_smul] }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ RealPeriodicBoxSobolev.ext <| by
        change mulL2 hs (u₁.toComplex + u₂.toComplex) v.toComplex =
          mulL2 hs u₁.toComplex v.toComplex + mulL2 hs u₂.toComplex v.toComplex
        rw [map_add, add_apply]
      map_smul' := fun r u ↦ LinearMap.ext fun v ↦ RealPeriodicBoxSobolev.ext <| by
        change mulL2 hs (r • u.toComplex) v.toComplex = r • mulL2 hs u.toComplex v.toComplex
        rw [← Complex.coe_smul, map_smul, smul_apply, Complex.coe_smul] }
    (embeddingConst L s) fun u v ↦ by
      change ‖mulL2 hs u.toComplex v.toComplex‖ ≤
        embeddingConst L s * ‖u.toComplex‖ * ‖v.toComplex‖
      exact norm_mulL2_le hs u.toComplex v.toComplex

theorem realMulL2_def (hs : (d : ℝ) / 2 < s) (u : RealPeriodicBoxSobolev L s)
    (v : RealPeriodicBoxSobolev L 0) :
    (realMulL2 hs u v).toComplex = mulL2 hs u.toComplex v.toComplex := by rfl

@[simp] theorem toComplex_realMulL2 (hs : (d : ℝ) / 2 < s) (u : RealPeriodicBoxSobolev L s)
    (v : RealPeriodicBoxSobolev L 0) :
    (realMulL2 hs u v).toComplex = mulL2 hs u.toComplex v.toComplex := by rfl

@[simp] theorem realMulL2_coeff (hs : (d : ℝ) / 2 < s) (u : RealPeriodicBoxSobolev L s)
    (v : RealPeriodicBoxSobolev L 0) (k : Fin d → ℤ) :
    (realMulL2 hs u v).coeff k = ∑' m : Fin d → ℤ, u.coeff m * v.coeff (k - m) := by rfl

/-- **Tame real `Hˢ × H⁰ → H⁰` product bound**:
`‖realMulL2 hs u v‖ ≤ embeddingConst L s * ‖u‖ * ‖v‖`. -/
theorem norm_realMulL2_le (hs : (d : ℝ) / 2 < s) (u : RealPeriodicBoxSobolev L s)
    (v : RealPeriodicBoxSobolev L 0) : ‖realMulL2 hs u v‖ ≤ embeddingConst L s * ‖u‖ * ‖v‖ :=
  norm_mulL2_le hs u.toComplex v.toComplex

/-- Compatibility of `realMulL2` and `realMul` under `realInclusion`. -/
theorem realMulL2_realInclusion_eq (hs : (d : ℝ) / 2 < s) (u v : RealPeriodicBoxSobolev L s) :
    realMulL2 hs u (realInclusion (nonneg_of_div_two_lt hs) v) =
      realInclusion (nonneg_of_div_two_lt hs) (realMul hs u v) := by
  apply RealPeriodicBoxSobolev.ext
  rw [toComplex_realMulL2, toComplex_realInclusion, toComplex_realInclusion, toComplex_realMul]
  exact mulL2_inclusion_eq hs u.toComplex v.toComplex

/-- Multiplication on the left in `realMulL2` by `realConst L s c` acts as scalar multiplication
by `c`. -/
theorem realMulL2_realConst_left (hs : (d : ℝ) / 2 < s) (c : ℝ) (v : RealPeriodicBoxSobolev L 0) :
    realMulL2 hs (realConst L s c) v = c • v := by
  ext k
  rw [← RealPeriodicBoxSobolev.coeff_def, ← RealPeriodicBoxSobolev.coeff_def, realMulL2_coeff,
    RealPeriodicBoxSobolev.smul_coeff, tsum_eq_single (0 : Fin d → ℤ) fun m hm ↦ by simp [hm]]
  simp

end RealBilinearProducts

/-! ### 5. Zero-Mean Subspace, Coordinate Reflections, and Even/Odd Parity Subspaces -/

section SubspacesAndParity

variable {d : ℕ} {L : Fin d → ℝ} {s t : ℝ}

/-- The closed real subspace of zero-mean elements `{u | u.coeff 0 = 0}` in
`RealPeriodicBoxSobolev L s`. -/
def zeroMeanSubmodule (L : Fin d → ℝ) (s : ℝ) : Submodule ℝ (RealPeriodicBoxSobolev L s) :=
  LinearMap.ker (realCoeffCLM L s 0).toLinearMap

theorem zeroMeanSubmodule_def (L : Fin d → ℝ) (s : ℝ) :
    zeroMeanSubmodule L s = LinearMap.ker (realCoeffCLM L s 0).toLinearMap := by rfl

@[simp] theorem mem_zeroMeanSubmodule_iff {u : RealPeriodicBoxSobolev L s} :
    u ∈ zeroMeanSubmodule L s ↔ u.coeff 0 = 0 := by
  rw [zeroMeanSubmodule_def, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, realCoeffCLM_apply]

/-- `zeroMeanSubmodule L s` is a closed subspace of `RealPeriodicBoxSobolev L s`. -/
theorem isClosed_zeroMeanSubmodule (L : Fin d → ℝ) (s : ℝ) :
    IsClosed (zeroMeanSubmodule L s : Set (RealPeriodicBoxSobolev L s)) :=
  isClosed_eq (realCoeffCLM L s 0).continuous continuous_const

instance : CompleteSpace (zeroMeanSubmodule L s) :=
  (isClosed_zeroMeanSubmodule L s).completeSpace_coe

theorem mem_zeroMeanSubmodule_realInclusion (h : t ≤ s) {u : RealPeriodicBoxSobolev L s} :
    realInclusion h u ∈ zeroMeanSubmodule L t ↔ u ∈ zeroMeanSubmodule L s := by
  simp [mem_zeroMeanSubmodule_iff]

/-- Negative witness for `zeroMeanSubmodule`: nonzero constants do not have zero mean. -/
theorem realConst_not_mem_zeroMeanSubmodule {c : ℝ} (hc : c ≠ 0) :
    realConst L s c ∉ zeroMeanSubmodule L s := by simp [hc]

/-- Positive witness for `zeroMeanSubmodule`: every nonzero cosine mode has zero mean. -/
theorem realCosMode_mem_zeroMeanSubmodule {k : Fin d → ℤ} (hk : k ≠ 0) :
    realCosMode L s k ∈ zeroMeanSubmodule L s := by
  have h1 : (0 : Fin d → ℤ) ≠ k := hk.symm
  have h2 : (0 : Fin d → ℤ) ≠ -k := fun h ↦ hk (by simpa using congrArg Neg.neg h.symm)
  simp [h1, h2]

/-- Positive witness for `zeroMeanSubmodule`: every sine mode has zero mean. -/
theorem realSinMode_mem_zeroMeanSubmodule (k : Fin d → ℤ) :
    realSinMode L s k ∈ zeroMeanSubmodule L s := by
  simp only [mem_zeroMeanSubmodule_iff, realSinMode_coeff]
  by_cases hk : (0 : Fin d → ℤ) = k
  · subst hk; simp [neg_div]
  · have hnk : (0 : Fin d → ℤ) ≠ -k := fun h ↦ hk (by simpa using congrArg Neg.neg h)
    simp [hk, hnk]

/-- Nontriviality witness for `zeroMeanSubmodule L s` whenever `d ≠ 0`. -/
instance [NeZero d] : Nontrivial (zeroMeanSubmodule L s) := by
  let j₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  let k₀ : Fin d → ℤ := Pi.single j₀ 1
  have hk0 : k₀ ≠ 0 := fun h ↦ by have := congrFun h j₀; simp [k₀] at this
  have hnk : k₀ ≠ -k₀ := fun h ↦ by have := congrFun h j₀; simp [k₀] at this
  refine ⟨⟨⟨realCosMode L s k₀, realCosMode_mem_zeroMeanSubmodule hk0⟩, 0, fun h ↦ ?_⟩⟩
  have hc := congrArg (fun w : zeroMeanSubmodule L s ↦ (w : RealPeriodicBoxSobolev L s).coeff k₀) h
  simp [hnk] at hc

private def flipCoordEquiv (j : Fin d) : (Fin d → ℤ) ≃ (Fin d → ℤ) where
  toFun k := Function.update k j (-k j)
  invFun k := Function.update k j (-k j)
  left_inv k := by ext i; by_cases h : i = j <;> simp [h]
  right_inv k := by ext i; by_cases h : i = j <;> simp [h]

private theorem flipCoordEquiv_involutive (j : Fin d) (k : Fin d → ℤ) :
    flipCoordEquiv j (flipCoordEquiv j k) = k := (flipCoordEquiv j).left_inv k

private theorem flipCoordEquiv_neg (j : Fin d) (k : Fin d → ℤ) :
    flipCoordEquiv j (-k) = -flipCoordEquiv j k := by
  ext i; by_cases h : i = j <;> simp [flipCoordEquiv, h]

private theorem flipCoordEquiv_sub (j : Fin d) (k m : Fin d → ℤ) :
    flipCoordEquiv j (k - m) = flipCoordEquiv j k - flipCoordEquiv j m := by
  ext i; by_cases h : i = j <;> simp [flipCoordEquiv, h, sub_eq_add_neg, add_comm]

private theorem freqSq_flipCoordEquiv (L : Fin d → ℝ) (j : Fin d) (k : Fin d → ℤ) :
    freqSq L (flipCoordEquiv j k) = freqSq L k := by
  rw [freqSq_def, freqSq_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : i = j
  · subst h; simp [freq_def, flipCoordEquiv, neg_div]
  · simp [freq_def, flipCoordEquiv, h]

private theorem normWeight_flipCoordEquiv (L : Fin d → ℝ) (s : ℝ) (j : Fin d) (k : Fin d → ℤ) :
    normWeight L s (flipCoordEquiv j k) = normWeight L s k := by
  rw [normWeight_def, normWeight_def, sobolevWeight_def, sobolevWeight_def, freqSq_flipCoordEquiv]

private theorem hasSum_sq_reflect (j : Fin d) (u : RealPeriodicBoxSobolev L s) :
    HasSum (fun k ↦ (normWeight L s k * ‖u.coeff (flipCoordEquiv j k)‖) ^ 2) (‖u‖ ^ 2) := by
  have h0 : HasSum (fun k ↦ (normWeight L s k * ‖u.coeff k‖) ^ 2) (‖u‖ ^ 2) := by
    convert u.hasSum_norm_sq using 2 with k; rw [mul_pow, normWeight_sq]
  simpa only [Function.comp_def, normWeight_flipCoordEquiv] using (flipCoordEquiv j).hasSum_iff.2 h0

private def reflectComplex (j : Fin d) (u : RealPeriodicBoxSobolev L s) :
    PeriodicBoxSobolev L s where
  coeff k := u.coeff (flipCoordEquiv j k)
  memℓp := by
    rw [memℓp_gen_iff (by norm_num)]
    convert (hasSum_sq_reflect j u).summable using 1; ext k
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul,
      Real.norm_of_nonneg (normWeight_nonneg L s k)]

private def reflectCoordAux (j : Fin d) (u : RealPeriodicBoxSobolev L s) :
    RealPeriodicBoxSobolev L s where
  toComplex := reflectComplex j u
  conj_toComplex := by
    ext k; rw [conj_coeff]
    change starRingEnd ℂ (u.coeff (flipCoordEquiv j (-k))) = u.coeff (flipCoordEquiv j k)
    rw [flipCoordEquiv_neg, u.coeff_neg, RingHomCompTriple.comp_apply, RingHom.id_apply]

/-- Isometric linear involution reflecting the `j`-th Fourier coordinate:
`(reflectCoord j u).coeff k = u.coeff (Function.update k j (-k j))`. -/
def reflectCoord (j : Fin d) :
    RealPeriodicBoxSobolev L s ≃ₗᵢ[ℝ] RealPeriodicBoxSobolev L s where
  toFun := reflectCoordAux j
  invFun := reflectCoordAux j
  map_add' _ _ := rfl
  map_smul' r u := RealPeriodicBoxSobolev.ext <| PeriodicBoxSobolev.ext <| funext fun k ↦ by
    change (r • u).coeff (flipCoordEquiv j k) = (r • reflectComplex j u).coeff k
    rw [RealPeriodicBoxSobolev.smul_coeff, real_smul_coeff]; rfl
  left_inv u := RealPeriodicBoxSobolev.ext <| PeriodicBoxSobolev.ext <| funext fun k ↦ by
    change u.coeff (flipCoordEquiv j (flipCoordEquiv j k)) = u.coeff k
    rw [flipCoordEquiv_involutive]
  right_inv u := RealPeriodicBoxSobolev.ext <| PeriodicBoxSobolev.ext <| funext fun k ↦ by
    change u.coeff (flipCoordEquiv j (flipCoordEquiv j k)) = u.coeff k
    rw [flipCoordEquiv_involutive]
  norm_map' u := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    have h1 : HasSum (fun k ↦ (normWeight L s k * ‖(reflectCoordAux j u).coeff k‖) ^ 2)
        (‖reflectCoordAux j u‖ ^ 2) := by
      convert (reflectCoordAux j u).hasSum_norm_sq using 2 with k; rw [mul_pow, normWeight_sq]
    exact h1.unique (hasSum_sq_reflect j u)

theorem reflectCoord_def (j : Fin d) (u : RealPeriodicBoxSobolev L s) :
    (reflectCoord j u).coeff = fun k ↦ u.coeff (Function.update k j (-k j)) := by rfl

@[simp] theorem reflectCoord_coeff (j : Fin d) (u : RealPeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    (reflectCoord j u).coeff k = u.coeff (Function.update k j (-k j)) := by rfl

/-- `reflectCoord j` is an involution. -/
theorem reflectCoord_involutive (j : Fin d) :
    Function.Involutive (reflectCoord (L := L) (s := s) j) := fun u ↦ (reflectCoord j).left_inv u

@[simp] theorem reflectCoord_reflectCoord (j : Fin d) (u : RealPeriodicBoxSobolev L s) :
    reflectCoord j (reflectCoord j u) = u := reflectCoord_involutive j u

@[simp] theorem reflectCoord_symm (j : Fin d) :
    (reflectCoord (L := L) (s := s) j).symm = reflectCoord j := by ext u k; rfl

theorem reflectCoord_realInclusion (h : t ≤ s) (j : Fin d) (u : RealPeriodicBoxSobolev L s) :
    reflectCoord j (realInclusion h u) = realInclusion h (reflectCoord j u) := by
  ext k; rw [← RealPeriodicBoxSobolev.coeff_def, ← RealPeriodicBoxSobolev.coeff_def,
    reflectCoord_coeff, realInclusion_coeff, realInclusion_coeff, reflectCoord_coeff]

/-- Coordinate reflection is an algebra automorphism for `realMul`. -/
theorem reflectCoord_realMul (hs : (d : ℝ) / 2 < s) (j : Fin d)
    (u v : RealPeriodicBoxSobolev L s) :
    reflectCoord j (realMul hs u v) = realMul hs (reflectCoord j u) (reflectCoord j v) := by
  ext k; simp only [← RealPeriodicBoxSobolev.coeff_def, reflectCoord_coeff, realMul_coeff]
  rw [← (flipCoordEquiv j).tsum_eq]; refine tsum_congr fun m ↦ ?_
  change u.coeff (flipCoordEquiv j m) * v.coeff (flipCoordEquiv j k - flipCoordEquiv j m) =
    u.coeff (flipCoordEquiv j m) * v.coeff (flipCoordEquiv j (k - m))
  rw [flipCoordEquiv_sub]

/-- Coordinate reflection intertwines the tame bilinear product `realMulL2`. -/
theorem reflectCoord_realMulL2 (hs : (d : ℝ) / 2 < s) (j : Fin d)
    (u : RealPeriodicBoxSobolev L s) (v : RealPeriodicBoxSobolev L 0) :
    reflectCoord j (realMulL2 hs u v) = realMulL2 hs (reflectCoord j u) (reflectCoord j v) := by
  ext k; simp only [← RealPeriodicBoxSobolev.coeff_def, reflectCoord_coeff, realMulL2_coeff]
  rw [← (flipCoordEquiv j).tsum_eq]; refine tsum_congr fun m ↦ ?_
  change u.coeff (flipCoordEquiv j m) * v.coeff (flipCoordEquiv j k - flipCoordEquiv j m) =
    u.coeff (flipCoordEquiv j m) * v.coeff (flipCoordEquiv j (k - m))
  rw [flipCoordEquiv_sub]

theorem mem_zeroMeanSubmodule_reflectCoord (j : Fin d) {u : RealPeriodicBoxSobolev L s} :
    reflectCoord j u ∈ zeroMeanSubmodule L s ↔ u ∈ zeroMeanSubmodule L s := by
  simp only [mem_zeroMeanSubmodule_iff, reflectCoord_coeff]
  rw [show Function.update (0 : Fin d → ℤ) j (-(0 : Fin d → ℤ) j) = 0 by
    ext i; by_cases h : i = j <;> simp [h]]

/-- On a box `∏ i, (a i, b i)`, Fourier coordinate reflection reflects `x j` across `a j` to
`2 * a j - x j`. -/
theorem evalReal_reflectCoord_box (a b : Fin d → ℝ) (j : Fin d)
    (u : RealPeriodicBoxSobolev (fun i ↦ b i - a i) s) (x : Fin d → ℝ) :
    evalReal a b (reflectCoord j u) x = evalReal a b u (Function.update x j (2 * a j - x j)) := by
  rw [evalReal_def, evalReal_def, eval_def, eval_def]; congr 1
  rw [← (flipCoordEquiv j).tsum_eq]; refine tsum_congr fun k ↦ ?_
  have hcoeff : (reflectCoord j u).toComplex.coeff (flipCoordEquiv j k) = u.toComplex.coeff k := by
    rw [← RealPeriodicBoxSobolev.coeff_def, reflectCoord_coeff]
    change u.coeff (flipCoordEquiv j (flipCoordEquiv j k)) = u.toComplex.coeff k
    rw [flipCoordEquiv_involutive, RealPeriodicBoxSobolev.coeff_def]
  rw [hcoeff]; congr 1; rw [boxChar_def, boxChar_def]; congr 3
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : i = j
  · subst h; simp only [flipCoordEquiv, Equiv.coe_fn_mk, Function.update_self, freq_def,
      Int.cast_neg]; ring
  · simp only [flipCoordEquiv, Equiv.coe_fn_mk, Function.update_of_ne h, freq_def]

/-- At `a = 0`, Fourier coordinate reflection corresponds to spatial reflection
`x ↦ Function.update x j (-x j)`. -/
theorem evalReal_reflectCoord (L : Fin d → ℝ) (j : Fin d)
    (u : RealPeriodicBoxSobolev (fun i ↦ L i - (0 : Fin d → ℝ) i) s) (x : Fin d → ℝ) :
    evalReal 0 L (reflectCoord j u) x = evalReal 0 L u (Function.update x j (-x j)) := by
  simpa using evalReal_reflectCoord_box 0 L j u x

/-- The closed real subspace of elements even in coordinate `j`:
`{u ∈ RealPeriodicBoxSobolev L s | reflectCoord j u = u}`. -/
def evenInCoord (L : Fin d → ℝ) (s : ℝ) (j : Fin d) :
    Submodule ℝ (RealPeriodicBoxSobolev L s) where
  carrier := {u | reflectCoord j u = u}
  add_mem' {u v} hu hv := by change reflectCoord j (u + v) = u + v; rw [map_add, hu, hv]
  zero_mem' := map_zero _
  smul_mem' r {u} hu := by change reflectCoord j (r • u) = r • u; rw [map_smul, hu]

theorem evenInCoord_def (L : Fin d → ℝ) (s : ℝ) (j : Fin d) :
    (evenInCoord L s j : Set (RealPeriodicBoxSobolev L s)) = {u | reflectCoord j u = u} := by rfl

@[simp] theorem mem_evenInCoord_iff {j : Fin d} {u : RealPeriodicBoxSobolev L s} :
    u ∈ evenInCoord L s j ↔ reflectCoord j u = u := Iff.rfl

/-- The closed real subspace of elements odd in coordinate `j`:
`{u ∈ RealPeriodicBoxSobolev L s | reflectCoord j u = -u}`. -/
def oddInCoord (L : Fin d → ℝ) (s : ℝ) (j : Fin d) :
    Submodule ℝ (RealPeriodicBoxSobolev L s) where
  carrier := {u | reflectCoord j u = -u}
  add_mem' {u v} hu hv := by
    change reflectCoord j (u + v) = -(u + v); rw [map_add, hu, hv, neg_add]
  zero_mem' := by change reflectCoord j 0 = -0; simp
  smul_mem' r {u} hu := by
    change reflectCoord j (r • u) = -(r • u); rw [map_smul, hu, smul_neg]

theorem oddInCoord_def (L : Fin d → ℝ) (s : ℝ) (j : Fin d) :
    (oddInCoord L s j : Set (RealPeriodicBoxSobolev L s)) = {u | reflectCoord j u = -u} := by rfl

@[simp] theorem mem_oddInCoord_iff {j : Fin d} {u : RealPeriodicBoxSobolev L s} :
    u ∈ oddInCoord L s j ↔ reflectCoord j u = -u := Iff.rfl

/-- `evenInCoord L s j` is closed in `RealPeriodicBoxSobolev L s`. -/
theorem isClosed_evenInCoord (L : Fin d → ℝ) (s : ℝ) (j : Fin d) :
    IsClosed (evenInCoord L s j : Set (RealPeriodicBoxSobolev L s)) :=
  isClosed_eq (reflectCoord j).continuous continuous_id

/-- `oddInCoord L s j` is closed in `RealPeriodicBoxSobolev L s`. -/
theorem isClosed_oddInCoord (L : Fin d → ℝ) (s : ℝ) (j : Fin d) :
    IsClosed (oddInCoord L s j : Set (RealPeriodicBoxSobolev L s)) :=
  isClosed_eq (reflectCoord j).continuous continuous_neg

instance (j : Fin d) : CompleteSpace (evenInCoord L s j) :=
  (isClosed_evenInCoord L s j).completeSpace_coe

instance (j : Fin d) : CompleteSpace (oddInCoord L s j) :=
  (isClosed_oddInCoord L s j).completeSpace_coe

/-- Every element odd in coordinate `j` has zero mean. -/
theorem oddInCoord_le_zeroMeanSubmodule (L : Fin d → ℝ) (s : ℝ) (j : Fin d) :
    oddInCoord L s j ≤ zeroMeanSubmodule L s := fun u hu ↦ by
  rw [mem_zeroMeanSubmodule_iff]
  have h := congrArg (fun w : RealPeriodicBoxSobolev L s ↦ w.coeff 0) (mem_oddInCoord_iff.1 hu)
  simp only [reflectCoord_coeff, RealPeriodicBoxSobolev.neg_coeff] at h
  rw [show Function.update (0 : Fin d → ℤ) j (-(0 : Fin d → ℤ) j) = 0 by
    ext i; by_cases hi : i = j <;> simp [hi]] at h
  exact CharZero.eq_neg_self_iff.1 h

/-- `evenInCoord L s j` and `oddInCoord L s j` are complementary subspaces of
`RealPeriodicBoxSobolev L s`. -/
theorem isCompl_evenInCoord_oddInCoord (L : Fin d → ℝ) (s : ℝ) (j : Fin d) :
    IsCompl (evenInCoord L s j) (oddInCoord L s j) := by
  constructor
  · rw [Submodule.disjoint_def]; intro u he ho
    rw [mem_evenInCoord_iff] at he; rw [mem_oddInCoord_iff] at ho
    have h2 : (2 : ℝ) • u = 0 := by
      rw [two_smul]; conv_rhs => rw [← add_neg_cancel u]
      exact congrArg (u + ·) (he.symm.trans ho)
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  · rw [codisjoint_iff, eq_top_iff]; intro u _
    let ue : RealPeriodicBoxSobolev L s := (2 : ℝ)⁻¹ • (u + reflectCoord j u)
    let uo : RealPeriodicBoxSobolev L s := (2 : ℝ)⁻¹ • (u - reflectCoord j u)
    have hue : ue ∈ evenInCoord L s j := by
      rw [mem_evenInCoord_iff]; dsimp only [ue]
      rw [map_smul, map_add, reflectCoord_reflectCoord, add_comm]
    have huo : uo ∈ oddInCoord L s j := by
      rw [mem_oddInCoord_iff]; dsimp only [uo]
      rw [map_smul, map_sub, reflectCoord_reflectCoord, ← smul_neg, neg_sub]
    have hsum : ue + uo = u := by
      dsimp only [ue, uo]
      rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ u, inv_smul_smul₀ two_ne_zero]
    rw [← hsum]; exact Submodule.add_mem_sup hue huo

/-- Even and odd elements in coordinate `j` are orthogonal in `RealPeriodicBoxSobolev L s`. -/
theorem inner_eq_zero_of_mem_evenInCoord_oddInCoord {j : Fin d} {u v : RealPeriodicBoxSobolev L s}
    (hu : u ∈ evenInCoord L s j) (hv : v ∈ oddInCoord L s j) : ⟪u, v⟫_ℝ = 0 := by
  have h := (reflectCoord j).inner_map_map u v
  rw [mem_evenInCoord_iff.1 hu, mem_oddInCoord_iff.1 hv, inner_neg_right] at h; linarith

theorem mem_evenInCoord_realInclusion (h : t ≤ s) (j : Fin d)
    {u : RealPeriodicBoxSobolev L s} :
    realInclusion h u ∈ evenInCoord L t j ↔ u ∈ evenInCoord L s j := by
  rw [mem_evenInCoord_iff, mem_evenInCoord_iff, reflectCoord_realInclusion]
  exact (realInclusion_injective h).eq_iff

theorem mem_oddInCoord_realInclusion (h : t ≤ s) (j : Fin d)
    {u : RealPeriodicBoxSobolev L s} :
    realInclusion h u ∈ oddInCoord L t j ↔ u ∈ oddInCoord L s j := by
  rw [mem_oddInCoord_iff, mem_oddInCoord_iff, reflectCoord_realInclusion, ← map_neg]
  exact (realInclusion_injective h).eq_iff

/-- Parity multiplication rule for `realMul`: even times even is even. -/
theorem realMul_mem_evenInCoord_of_even_even (hs : (d : ℝ) / 2 < s) {j : Fin d}
    {u v : RealPeriodicBoxSobolev L s} (hu : u ∈ evenInCoord L s j) (hv : v ∈ evenInCoord L s j) :
    realMul hs u v ∈ evenInCoord L s j := by
  rw [mem_evenInCoord_iff, reflectCoord_realMul, mem_evenInCoord_iff.1 hu,
    mem_evenInCoord_iff.1 hv]

/-- Parity multiplication rule for `realMul`: odd times odd is even. -/
theorem realMul_mem_evenInCoord_of_odd_odd (hs : (d : ℝ) / 2 < s) {j : Fin d}
    {u v : RealPeriodicBoxSobolev L s} (hu : u ∈ oddInCoord L s j) (hv : v ∈ oddInCoord L s j) :
    realMul hs u v ∈ evenInCoord L s j := by
  rw [mem_evenInCoord_iff, reflectCoord_realMul, mem_oddInCoord_iff.1 hu, mem_oddInCoord_iff.1 hv,
    map_neg, map_neg, neg_apply, neg_neg]

/-- Parity multiplication rule for `realMul`: even times odd is odd. -/
theorem realMul_mem_oddInCoord_of_even_odd (hs : (d : ℝ) / 2 < s) {j : Fin d}
    {u v : RealPeriodicBoxSobolev L s} (hu : u ∈ evenInCoord L s j) (hv : v ∈ oddInCoord L s j) :
    realMul hs u v ∈ oddInCoord L s j := by
  rw [mem_oddInCoord_iff, reflectCoord_realMul, mem_evenInCoord_iff.1 hu, mem_oddInCoord_iff.1 hv,
    map_neg]

/-- Parity multiplication rule for `realMul`: odd times even is odd. -/
theorem realMul_mem_oddInCoord_of_odd_even (hs : (d : ℝ) / 2 < s) {j : Fin d}
    {u v : RealPeriodicBoxSobolev L s} (hu : u ∈ oddInCoord L s j) (hv : v ∈ evenInCoord L s j) :
    realMul hs u v ∈ oddInCoord L s j := by
  rw [mem_oddInCoord_iff, reflectCoord_realMul, mem_oddInCoord_iff.1 hu, mem_evenInCoord_iff.1 hv,
    map_neg, neg_apply]

/-- Parity multiplication rule for `realMulL2`: even times even is even. -/
theorem realMulL2_mem_evenInCoord_of_even_even (hs : (d : ℝ) / 2 < s) {j : Fin d}
    {u : RealPeriodicBoxSobolev L s} {v : RealPeriodicBoxSobolev L 0}
    (hu : u ∈ evenInCoord L s j) (hv : v ∈ evenInCoord L 0 j) :
    realMulL2 hs u v ∈ evenInCoord L 0 j := by
  rw [mem_evenInCoord_iff, reflectCoord_realMulL2, mem_evenInCoord_iff.1 hu,
    mem_evenInCoord_iff.1 hv]

/-- Parity multiplication rule for `realMulL2`: odd times odd is even. -/
theorem realMulL2_mem_evenInCoord_of_odd_odd (hs : (d : ℝ) / 2 < s) {j : Fin d}
    {u : RealPeriodicBoxSobolev L s} {v : RealPeriodicBoxSobolev L 0}
    (hu : u ∈ oddInCoord L s j) (hv : v ∈ oddInCoord L 0 j) :
    realMulL2 hs u v ∈ evenInCoord L 0 j := by
  rw [mem_evenInCoord_iff, reflectCoord_realMulL2, mem_oddInCoord_iff.1 hu, mem_oddInCoord_iff.1 hv,
    map_neg, map_neg, neg_apply, neg_neg]

/-- Parity multiplication rule for `realMulL2`: even times odd is odd. -/
theorem realMulL2_mem_oddInCoord_of_even_odd (hs : (d : ℝ) / 2 < s) {j : Fin d}
    {u : RealPeriodicBoxSobolev L s} {v : RealPeriodicBoxSobolev L 0}
    (hu : u ∈ evenInCoord L s j) (hv : v ∈ oddInCoord L 0 j) :
    realMulL2 hs u v ∈ oddInCoord L 0 j := by
  rw [mem_oddInCoord_iff, reflectCoord_realMulL2, mem_evenInCoord_iff.1 hu,
    mem_oddInCoord_iff.1 hv, map_neg]

/-- Parity multiplication rule for `realMulL2`: odd times even is odd. -/
theorem realMulL2_mem_oddInCoord_of_odd_even (hs : (d : ℝ) / 2 < s) {j : Fin d}
    {u : RealPeriodicBoxSobolev L s} {v : RealPeriodicBoxSobolev L 0}
    (hu : u ∈ oddInCoord L s j) (hv : v ∈ evenInCoord L 0 j) :
    realMulL2 hs u v ∈ oddInCoord L 0 j := by
  rw [mem_oddInCoord_iff, reflectCoord_realMulL2, mem_oddInCoord_iff.1 hu,
    mem_evenInCoord_iff.1 hv, map_neg, neg_apply]

/-- Pointwise evaluation characterization of `evenInCoord` at `a = 0` when `∀ i, 0 < L i` and
`s > d / 2`. -/
theorem mem_evenInCoord_iff_evalReal {L : Fin d → ℝ} (hL : ∀ i, 0 < L i) (hs : (d : ℝ) / 2 < s)
    (j : Fin d) (u : RealPeriodicBoxSobolev (fun i ↦ L i - (0 : Fin d → ℝ) i) s) :
    u ∈ evenInCoord (fun i ↦ L i - (0 : Fin d → ℝ) i) s j ↔
      ∀ x, evalReal 0 L u (Function.update x j (-x j)) = evalReal 0 L u x := by
  constructor
  · intro hu x; rw [← evalReal_reflectCoord L j u x, mem_evenInCoord_iff.1 hu]
  · intro h; rw [mem_evenInCoord_iff]; apply evalReal_injective 0 L hL hs
    ext x; rw [evalReal_reflectCoord L j u x, h x]

/-- Pointwise evaluation characterization of `oddInCoord` at `a = 0` when `∀ i, 0 < L i` and
`s > d / 2`. -/
theorem mem_oddInCoord_iff_evalReal {L : Fin d → ℝ} (hL : ∀ i, 0 < L i) (hs : (d : ℝ) / 2 < s)
    (j : Fin d) (u : RealPeriodicBoxSobolev (fun i ↦ L i - (0 : Fin d → ℝ) i) s) :
    u ∈ oddInCoord (fun i ↦ L i - (0 : Fin d → ℝ) i) s j ↔
      ∀ x, evalReal 0 L u (Function.update x j (-x j)) = -evalReal 0 L u x := by
  constructor
  · intro hu x; rw [← evalReal_reflectCoord L j u x, mem_oddInCoord_iff.1 hu, evalReal_neg]
  · intro h; rw [mem_oddInCoord_iff]; apply evalReal_injective 0 L hL hs
    ext x; rw [evalReal_reflectCoord L j u x, evalReal_neg, h x]

private theorem flipCoord_eq_iff (j : Fin d) (m k : Fin d → ℤ) :
    (Function.update m j (-m j) = k) ↔ (m = Function.update k j (-k j)) :=
  ((flipCoordEquiv j).eq_symm_apply).symm

theorem reflectCoord_realCosMode (j : Fin d) (k : Fin d → ℤ) :
    reflectCoord j (realCosMode L s k) = realCosMode L s (Function.update k j (-k j)) := by
  ext m
  simp only [← RealPeriodicBoxSobolev.coeff_def, reflectCoord_coeff, realCosMode_coeff,
    flipCoord_eq_iff]
  rw [show Function.update (-k) j (-(-k) j) = -Function.update k j (-k j) from
    flipCoordEquiv_neg j k]

theorem reflectCoord_realSinMode (j : Fin d) (k : Fin d → ℤ) :
    reflectCoord j (realSinMode L s k) = realSinMode L s (Function.update k j (-k j)) := by
  ext m
  simp only [← RealPeriodicBoxSobolev.coeff_def, reflectCoord_coeff, realSinMode_coeff,
    flipCoord_eq_iff]
  rw [show Function.update (-k) j (-(-k) j) = -Function.update k j (-k j) from
    flipCoordEquiv_neg j k]

private theorem flipCoord_piSingle (j : Fin d) (n : ℤ) :
    Function.update (Pi.single j n : Fin d → ℤ) j (-(Pi.single j n : Fin d → ℤ) j) =
      -(Pi.single j n : Fin d → ℤ) := by ext i; by_cases h : i = j <;> simp [h]

/-- Positive witness for `evenInCoord`: every constant function is even in every coordinate. -/
theorem realConst_mem_evenInCoord (j : Fin d) (c : ℝ) : realConst L s c ∈ evenInCoord L s j := by
  rw [mem_evenInCoord_iff]; ext k
  simp only [← RealPeriodicBoxSobolev.coeff_def, reflectCoord_coeff, realConst_coeff]
  have h0 : (Function.update k j (-k j) = 0) ↔ k = 0 := by
    constructor <;> intro hk <;> ext i <;> by_cases h : i = j
    · subst h; have := congrFun hk i; simpa using this
    · have := congrFun hk i; simpa [h] using this
    · subst hk; simp [h]
    · subst hk; simp [h]
  simp only [h0]

/-- Positive witness for `evenInCoord`: the `j`-th single-axis cosine mode is even in `j`. -/
theorem realCosMode_single_mem_evenInCoord (j : Fin d) (n : ℤ) :
    realCosMode L s (Pi.single j n) ∈ evenInCoord L s j := by
  rw [mem_evenInCoord_iff, reflectCoord_realCosMode, flipCoord_piSingle, realCosMode_neg]

/-- Positive witness for `oddInCoord`: the `j`-th single-axis sine mode is odd in `j`. -/
theorem realSinMode_single_mem_oddInCoord (j : Fin d) (n : ℤ) :
    realSinMode L s (Pi.single j n) ∈ oddInCoord L s j := by
  rw [mem_oddInCoord_iff, reflectCoord_realSinMode, flipCoord_piSingle, realSinMode_neg]

/-- Negative witness for `evenInCoord`: the fundamental `j`-th sine mode is not even in `j`. -/
theorem realSinMode_single_not_mem_evenInCoord (j : Fin d) :
    realSinMode L s (Pi.single j 1) ∉ evenInCoord L s j := by
  intro he
  have h0 : realSinMode L s (Pi.single j 1) = 0 :=
    (Submodule.disjoint_def.1 (isCompl_evenInCoord_oddInCoord L s j).disjoint) _ he
      (realSinMode_single_mem_oddInCoord j 1)
  have hnk : (Pi.single j (1 : ℤ) : Fin d → ℤ) ≠ -Pi.single j 1 := fun h ↦ by
    have := congrFun h j; simp at this
  have hc := congrArg (fun w : RealPeriodicBoxSobolev L s ↦ w.coeff (Pi.single j 1)) h0
  simp [hnk, Complex.I_ne_zero] at hc

/-- Negative witness for `oddInCoord`: nonzero constants are not odd in any coordinate. -/
theorem realConst_not_mem_oddInCoord (j : Fin d) {c : ℝ} (hc : c ≠ 0) :
    realConst L s c ∉ oddInCoord L s j := fun ho ↦
  realConst_not_mem_zeroMeanSubmodule hc (oddInCoord_le_zeroMeanSubmodule L s j ho)

/-- Negative witness for `oddInCoord`: the fundamental `j`-th cosine mode is not odd in `j`. -/
theorem realCosMode_single_not_mem_oddInCoord (j : Fin d) :
    realCosMode L s (Pi.single j 1) ∉ oddInCoord L s j := by
  intro ho
  have h0 : realCosMode L s (Pi.single j 1) = 0 :=
    (Submodule.disjoint_def.1 (isCompl_evenInCoord_oddInCoord L s j).disjoint) _
      (realCosMode_single_mem_evenInCoord j 1) ho
  have hnk : (Pi.single j (1 : ℤ) : Fin d → ℤ) ≠ -Pi.single j 1 := fun h ↦ by
    have := congrFun h j; simp at this
  have hc := congrArg (fun w : RealPeriodicBoxSobolev L s ↦ w.coeff (Pi.single j 1)) h0
  simp [hnk] at hc

/-- Nontriviality witness for `evenInCoord L s j`, witnessed by `realConst L s 1 ≠ 0`. -/
instance (j : Fin d) : Nontrivial (evenInCoord L s j) :=
  ⟨⟨⟨realConst L s 1, realConst_mem_evenInCoord j 1⟩, 0, fun h ↦ by
    have hc := congrArg (fun w : evenInCoord L s j ↦ (w : RealPeriodicBoxSobolev L s).coeff 0) h
    simp at hc⟩⟩

/-- Nontriviality witness for `oddInCoord L s j`, witnessed by
`realSinMode L s (Pi.single j 1) ≠ 0`. -/
instance (j : Fin d) : Nontrivial (oddInCoord L s j) := by
  have hnk : (Pi.single j (1 : ℤ) : Fin d → ℤ) ≠ -Pi.single j 1 := fun h ↦ by
    have := congrFun h j; simp at this
  refine ⟨⟨⟨realSinMode L s (Pi.single j 1), realSinMode_single_mem_oddInCoord j 1⟩, 0, fun h ↦ ?_⟩⟩
  have hc := congrArg
    (fun w : oddInCoord L s j ↦ (w : RealPeriodicBoxSobolev L s).coeff (Pi.single j 1)) h
  simp [hnk, Complex.I_ne_zero] at hc

end SubspacesAndParity

end PeriodicBox
