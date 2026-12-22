module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Vector-Valued Interval Sobolev Spaces and Weighted Smoothing Splines

Vector-valued interval Sobolev spaces $H^2(a, b; E)$ and weighted cubic smoothing splines on a
compact interval $[a, b]$ taking values in a real Hilbert space $E$:

1. **Bounded Radon--Nikodym density $L^2$ transfer and stability split** (`MeasureTheory`):
   $L^2$ seminorm control under $\mu.\mathrm{withDensity}(\mathrm{ofReal} \circ w)$ for
   $w \le c$ a.e. ($0 \le c$) and stability-plus-approximation triangle inequality.
2. **Vector-valued interval Sobolev space `IntervalH2 a b E`** (`SmoothingSpline`):
   real Hilbert space structure via $(u(a), u'(a), u'') \in E \times E \times L^2((a, b]; E)$,
   reconstructed `deriv1`/`eval`, FTC-1 (`hasDerivAt_eval`), `evalCLM`, two-sided norm
   equivalence with `sobolevH2Norm`, $C^2$ embedding `ofContDiff`, higher-order Sobolev norm
   `intervalSobolevNorm`, `mapIsometry`, `affine`, and non-$C^2$ $H^2$ witness `hingeQuad`.
3. **Weighted smoothing-spline functional, coercivity, and unconditional existence & uniqueness**:
   double-FTC coercivity of `smoothingSplineBilin`, unique Lax--Milgram minimizer
   `smoothingSplineMinimizer`, quadratic excess identity, linear-isometry equivariance, affine
   exactness, and single-knot non-uniqueness sharpness counterexample.

## Main declarations

* `MeasureTheory.eLpNorm_withDensity_le_of_ae_le`, `MeasureTheory.l2Norm_withDensity_le`,
  `MeasureTheory.l2Dist_le_of_stability_approx`,
  `MeasureTheory.l2Dist_withDensity_le_of_stability_approx`
* `SmoothingSpline.IntervalH2`, `SmoothingSpline.IntervalH2.toProdEquiv`,
  `SmoothingSpline.IntervalH2.deriv1`, `SmoothingSpline.IntervalH2.eval`,
  `SmoothingSpline.IntervalH2.evalCLM`, `SmoothingSpline.IntervalH2.hasDerivAt_eval`,
  `SmoothingSpline.IntervalH2.sobolevH2Norm`, `SmoothingSpline.IntervalH2.sobolevH2Norm_equiv`,
  `SmoothingSpline.IntervalH2.ofContDiff`, `SmoothingSpline.intervalSobolevNorm`,
  `SmoothingSpline.IntervalH2.sobolevH2Norm_ofContDiff_le`, `SmoothingSpline.IntervalH2.affine`,
  `SmoothingSpline.IntervalH2.hingeQuad`,
  `SmoothingSpline.IntervalH2.not_differentiableAt_deriv_hingeQuad_eval`,
  `SmoothingSpline.IntervalH2.mapIsometry`
* `SmoothingSpline.smoothingSplineWeightSum`, `SmoothingSpline.smoothingSplineObjective`,
  `SmoothingSpline.smoothingSplineBilin`, `SmoothingSpline.isCoercive_smoothingSplineBilin`,
  `SmoothingSpline.smoothingSplineMinimizer`, `SmoothingSpline.isLeast_smoothingSplineObjective`,
  `SmoothingSpline.smoothingSplineObjective_lt_of_ne`,
  `SmoothingSpline.eq_smoothingSplineMinimizer_of_isMinOn`,
  `SmoothingSpline.smoothingSplineMinimizer_map_isometry`,
  `SmoothingSpline.smoothingSplineMinimizer_affine`,
  `SmoothingSpline.not_unique_smoothingSplineMinimizer_single_knot`

## References

* Christian H. Reinsch, *Smoothing by spline functions*, Numer. Math. 10 (1967), 177--183,
  DOI `10.1007/bf02162161`.
* Grace Wahba, *Spline Models for Observational Data*, CBMS-NSF Regional Conference Series in
  Applied Mathematics 59, SIAM, 1990, DOI `10.1137/1.9781611970128`.
* Carl de Boor, *A Practical Guide to Splines*, Applied Mathematical Sciences 27, Springer, 1978,
  DOI `10.1007/978-1-4612-6333-3`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology intervalIntegral
open scoped InnerProductSpace ENNReal NNReal

/-! ### 1. Bounded Radon--Nikodym Density $L^2$ Transfer and Stability Split -/

namespace MeasureTheory

section DensityTransfer

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]

/-- If `w ≤ c` almost everywhere with respect to `μ` for `0 ≤ c`, then the `L²` seminorm under
`μ.withDensity (fun t ↦ ENNReal.ofReal (w t))` is at most `ENNReal.ofReal (√c)` times the `L²`
seminorm under `μ`. -/
theorem eLpNorm_withDensity_le_of_ae_le {μ : Measure α} (f : α → E) {w : α → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hw : ∀ᵐ t ∂μ, w t ≤ c) :
    eLpNorm f 2 (μ.withDensity (fun t ↦ ENNReal.ofReal (w t))) ≤
      ENNReal.ofReal (Real.sqrt c) * eLpNorm f 2 μ := by
  have hle : μ.withDensity (fun t ↦ ENNReal.ofReal (w t)) ≤ ENNReal.ofReal c • μ := by
    rw [← withDensity_const (μ := μ) (ENNReal.ofReal c)]
    exact withDensity_mono (hw.mono fun _ ht ↦ ENNReal.ofReal_le_ofReal ht)
  calc eLpNorm f 2 (μ.withDensity (fun t ↦ ENNReal.ofReal (w t)))
      ≤ eLpNorm f 2 (ENNReal.ofReal c • μ) := eLpNorm_mono_measure f hle
    _ ≤ ENNReal.ofReal c ^ (1 / (2 : ℝ≥0∞)).toReal * eLpNorm f 2 μ :=
      eLpNorm_smul_measure_le (ENNReal.ofReal c) f 2 μ
    _ = ENNReal.ofReal (Real.sqrt c) * eLpNorm f 2 μ := by
      rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow,
        ENNReal.ofReal_rpow_of_nonneg hc (by norm_num), one_div]

/-- Real-valued (`toReal`) bounded-density `L²` transfer under `eLpNorm f 2 μ ≠ ⊤`. -/
theorem l2Norm_withDensity_le {μ : Measure α} {f : α → E} (hf : eLpNorm f 2 μ ≠ ⊤)
    {w : α → ℝ} {c : ℝ} (hc : 0 ≤ c) (hw : ∀ᵐ t ∂μ, w t ≤ c) :
    (eLpNorm f 2 (μ.withDensity (fun t ↦ ENNReal.ofReal (w t)))).toReal ≤
      Real.sqrt c * (eLpNorm f 2 μ).toReal :=
  (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf)
    (eLpNorm_withDensity_le_of_ae_le f hc hw)).trans_eq <| by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg c)]

/-- General `L²` stability plus exact-data approximation triangle inequality in `ℝ`. -/
theorem l2Dist_le_of_stability_approx {ρ : Measure α} {sNoisy sExact f : α → E}
    (h1Top : eLpNorm (fun t ↦ sNoisy t - sExact t) 2 ρ ≠ ⊤)
    (h2Top : eLpNorm (fun t ↦ sExact t - f t) 2 ρ ≠ ⊤) {bStab bApprox : ℝ}
    (hStab : (eLpNorm (fun t ↦ sNoisy t - sExact t) 2 ρ).toReal ≤ bStab)
    (hApprox : (eLpNorm (fun t ↦ sExact t - f t) 2 ρ).toReal ≤ bApprox) :
    (eLpNorm (fun t ↦ sNoisy t - f t) 2 ρ).toReal ≤ bStab + bApprox := by
  have htri : eLpNorm (fun t ↦ sNoisy t - f t) 2 ρ ≤
      eLpNorm (fun t ↦ sNoisy t - sExact t) 2 ρ + eLpNorm (fun t ↦ sExact t - f t) 2 ρ := by
    rw [show (fun t ↦ sNoisy t - f t) =
      (fun t ↦ sNoisy t - sExact t) + (fun t ↦ sExact t - f t) by ext t; simp [Pi.add_apply]]
    exact eLpNorm_add_le one_le_two
  have hadd := (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1Top, h2Top⟩) htri).trans_eq
    (ENNReal.toReal_add h1Top h2Top)
  linarith

/-- Combined bounded-density transfer and stability-plus-approximation triangle inequality. -/
theorem l2Dist_withDensity_le_of_stability_approx {μ : Measure α} {sNoisy sExact f : α → E}
    (h1Top : eLpNorm (fun t ↦ sNoisy t - sExact t) 2 μ ≠ ⊤)
    (h2Top : eLpNorm (fun t ↦ sExact t - f t) 2 μ ≠ ⊤)
    {w : α → ℝ} {c bStab bApprox : ℝ} (hc : 0 ≤ c) (hw : ∀ᵐ t ∂μ, w t ≤ c)
    (hStab : (eLpNorm (fun t ↦ sNoisy t - sExact t) 2 μ).toReal ≤ bStab)
    (hApprox : (eLpNorm (fun t ↦ sExact t - f t) 2 μ).toReal ≤ bApprox) :
    (eLpNorm (fun t ↦ sNoisy t - f t) 2
        (μ.withDensity (fun t ↦ ENNReal.ofReal (w t)))).toReal ≤
      Real.sqrt c * (bStab + bApprox) := by
  have hfin : eLpNorm (fun t ↦ sNoisy t - f t) 2 μ ≠ ⊤ := by
    rw [show (fun t ↦ sNoisy t - f t) =
      (fun t ↦ sNoisy t - sExact t) + (fun t ↦ sExact t - f t) by ext t; simp [Pi.add_apply]]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h1Top, h2Top⟩) (eLpNorm_add_le one_le_two)
  exact (l2Norm_withDensity_le hfin hc hw).trans (mul_le_mul_of_nonneg_left
    (l2Dist_le_of_stability_approx h1Top h2Top hStab hApprox) (Real.sqrt_nonneg c))

end DensityTransfer

end MeasureTheory

/-! ### 2. Vector-Valued Interval Sobolev Space `IntervalH2` and Higher-Order Sobolev Norms -/

namespace SmoothingSpline

/-- Vector-valued Sobolev space $H^2(a, b; E)$ modeled by endpoint value $u(a)$, endpoint first
derivative $u'(a)$, and weak second derivative $u'' \in L^2((a, b]; E)$. -/
@[ext]
structure IntervalH2 (a b : ℝ) (E : Type*) [NormedAddCommGroup E] where
  /-- Function value at the left endpoint `a`. -/
  valA : E
  /-- First-derivative value at the left endpoint `a`. -/
  derivA : E
  /-- Weak second derivative in `L²(Ioc a b; E)`. -/
  deriv2 : Lp E 2 (volume.restrict (Ioc a b))

namespace IntervalH2

private lemma finiteMeasure_Ioc (a b : ℝ) : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩

private lemma sq_add_le_two (x y : ℝ) : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

private lemma sq_add_three_le (x y z : ℝ) :
    (x + y + z) ^ 2 ≤ 3 * x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2 := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]

section Algebraic

variable {a b : ℝ} {E : Type*} [NormedAddCommGroup E]

instance : Zero (IntervalH2 a b E) := ⟨⟨0, 0, 0⟩⟩

instance : Add (IntervalH2 a b E) :=
  ⟨fun u v ↦ ⟨u.valA + v.valA, u.derivA + v.derivA, u.deriv2 + v.deriv2⟩⟩

instance : Neg (IntervalH2 a b E) := ⟨fun u ↦ ⟨-u.valA, -u.derivA, -u.deriv2⟩⟩

instance : Sub (IntervalH2 a b E) :=
  ⟨fun u v ↦ ⟨u.valA - v.valA, u.derivA - v.derivA, u.deriv2 - v.deriv2⟩⟩

@[simp, grind =] theorem zero_valA : (0 : IntervalH2 a b E).valA = 0 := rfl

@[simp, grind =] theorem zero_derivA : (0 : IntervalH2 a b E).derivA = 0 := rfl

@[simp, grind =] theorem zero_deriv2 : (0 : IntervalH2 a b E).deriv2 = 0 := rfl

@[simp, grind =] theorem add_valA (u v : IntervalH2 a b E) : (u + v).valA = u.valA + v.valA := rfl

@[simp, grind =] theorem add_derivA (u v : IntervalH2 a b E) :
    (u + v).derivA = u.derivA + v.derivA := rfl

@[simp, grind =] theorem add_deriv2 (u v : IntervalH2 a b E) :
    (u + v).deriv2 = u.deriv2 + v.deriv2 := rfl

@[simp, grind =] theorem neg_valA (u : IntervalH2 a b E) : (-u).valA = -u.valA := rfl

@[simp, grind =] theorem neg_derivA (u : IntervalH2 a b E) : (-u).derivA = -u.derivA := rfl

@[simp, grind =] theorem neg_deriv2 (u : IntervalH2 a b E) : (-u).deriv2 = -u.deriv2 := rfl

@[simp, grind =] theorem sub_valA (u v : IntervalH2 a b E) : (u - v).valA = u.valA - v.valA := rfl

@[simp, grind =] theorem sub_derivA (u v : IntervalH2 a b E) :
    (u - v).derivA = u.derivA - v.derivA := rfl

@[simp, grind =] theorem sub_deriv2 (u v : IntervalH2 a b E) :
    (u - v).deriv2 = u.deriv2 - v.deriv2 := rfl

instance : AddCommGroup (IntervalH2 a b E) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]

/-- `u.deriv2` is integrable on `Ioc a b`. -/
theorem integrableOn_deriv2 (u : IntervalH2 a b E) : IntegrableOn u.deriv2 (Ioc a b) volume := by
  have := finiteMeasure_Ioc a b; exact (Lp.memLp u.deriv2).integrable one_le_two

/-- `u.deriv2` is interval-integrable on `[a, b]` whenever `a ≤ b`. -/
theorem intervalIntegrable_deriv2 (hab : a ≤ b) (u : IntervalH2 a b E) :
    IntervalIntegrable u.deriv2 volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr u.integrableOn_deriv2

/-- `u.deriv2` is interval-integrable on `[a, t]` for every `t ∈ [a, b]`. -/
theorem intervalIntegrable_deriv2_of_mem_Icc (hab : a ≤ b) (u : IntervalH2 a b E)
    {t : ℝ} (ht : t ∈ Icc a b) : IntervalIntegrable u.deriv2 volume a t :=
  (u.intervalIntegrable_deriv2 hab).mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ht))

/-- Cauchy--Schwarz bound on the `L¹` integral of `‖u.deriv2‖` over `[a, b]`. -/
theorem integral_norm_deriv2_le (hab : a ≤ b) (u : IntervalH2 a b E) :
    ∫ s in a..b, ‖u.deriv2 s‖ ≤ Real.sqrt (b - a) * ‖u.deriv2‖ := by
  have := finiteMeasure_Ioc a b
  have h := Lp.integral_norm_le_mul_norm u.deriv2
  simp only [Measure.restrict_apply_univ, Real.volume_Ioc, ENNReal.toReal_ofNat] at h
  rw [intervalIntegral.integral_of_le hab, Real.sqrt_eq_rpow]
  have hpow : (ENNReal.ofReal (b - a) ^ (1 - 1 / (2 : ℝ))).toReal = (b - a) ^ (1 / (2 : ℝ)) := by
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]; norm_num
  rw [hpow] at h; exact h

variable [NormedSpace ℝ E]

instance : SMul ℝ (IntervalH2 a b E) :=
  ⟨fun c u ↦ ⟨c • u.valA, c • u.derivA, c • u.deriv2⟩⟩

@[simp, grind =] theorem smul_valA (c : ℝ) (u : IntervalH2 a b E) :
    (c • u).valA = c • u.valA := rfl

@[simp, grind =] theorem smul_derivA (c : ℝ) (u : IntervalH2 a b E) :
    (c • u).derivA = c • u.derivA := rfl

@[simp, grind =] theorem smul_deriv2 (c : ℝ) (u : IntervalH2 a b E) :
    (c • u).deriv2 = c • u.deriv2 := rfl

instance : Module ℝ (IntervalH2 a b E) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_smul]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [smul_add]
  add_smul _ _ _ := by ext <;> simp [add_smul]
  zero_smul _ := by ext <;> simp

end Algebraic

section HilbertStructure

section ExplicitDefs

variable (a b : ℝ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Product Hilbert-space inner product core on `IntervalH2 a b E`. -/
@[expose, instance_reducible]
def innerCore : InnerProductSpace.Core ℝ (IntervalH2 a b E) where
  inner u v := ⟪u.valA, v.valA⟫_ℝ + ⟪u.derivA, v.derivA⟫_ℝ + ⟪u.deriv2, v.deriv2⟫_ℝ
  conj_inner_symm _ _ := by simp only [conj_trivial, real_inner_comm]
  re_inner_nonneg _ := by
    rw [RCLike.re_to_real]
    exact add_nonneg (add_nonneg real_inner_self_nonneg real_inner_self_nonneg)
      real_inner_self_nonneg
  add_left _ _ _ := by simp only [add_valA, add_derivA, add_deriv2, inner_add_left]; ring
  smul_left _ _ _ := by
    simp only [smul_valA, smul_derivA, smul_deriv2, real_inner_smul_left, conj_trivial]; ring
  definite u hu := by
    have h1 : 0 ≤ ⟪u.valA, u.valA⟫_ℝ := real_inner_self_nonneg
    have h2 : 0 ≤ ⟪u.derivA, u.derivA⟫_ℝ := real_inner_self_nonneg
    have h3 : 0 ≤ ⟪u.deriv2, u.deriv2⟫_ℝ := real_inner_self_nonneg
    exact IntervalH2.ext ((inner_self_eq_zero (𝕜 := ℝ)).mp (by linarith))
      ((inner_self_eq_zero (𝕜 := ℝ)).mp (by linarith))
      ((inner_self_eq_zero (𝕜 := ℝ)).mp (by linarith))

end ExplicitDefs

variable {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

instance : NormedAddCommGroup (IntervalH2 a b E) :=
  (innerCore a b E).toNormedAddCommGroup

instance : InnerProductSpace ℝ (IntervalH2 a b E) :=
  InnerProductSpace.ofCore (innerCore a b E).toCore

theorem inner_def (u v : IntervalH2 a b E) :
    ⟪u, v⟫_ℝ = ⟪u.valA, v.valA⟫_ℝ + ⟪u.derivA, v.derivA⟫_ℝ + ⟪u.deriv2, v.deriv2⟫_ℝ := rfl

/-- Exact Pythagorean norm-squared identity on `IntervalH2 a b E`. -/
theorem norm_sq_eq (u : IntervalH2 a b E) :
    ‖u‖ ^ 2 = ‖u.valA‖ ^ 2 + ‖u.derivA‖ ^ 2 + ‖u.deriv2‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_def, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

theorem norm_valA_le (u : IntervalH2 a b E) : ‖u.valA‖ ≤ ‖u‖ := by
  nlinarith [norm_sq_eq u, norm_nonneg u, norm_nonneg u.valA,
    sq_nonneg ‖u.derivA‖, sq_nonneg ‖u.deriv2‖]

theorem norm_derivA_le (u : IntervalH2 a b E) : ‖u.derivA‖ ≤ ‖u‖ := by
  nlinarith [norm_sq_eq u, norm_nonneg u, norm_nonneg u.derivA,
    sq_nonneg ‖u.valA‖, sq_nonneg ‖u.deriv2‖]

theorem norm_deriv2_le (u : IntervalH2 a b E) : ‖u.deriv2‖ ≤ ‖u‖ := by
  nlinarith [norm_sq_eq u, norm_nonneg u, norm_nonneg u.deriv2,
    sq_nonneg ‖u.valA‖, sq_nonneg ‖u.derivA‖]

section ExplicitMaps

variable (a b E)

/-- Continuous linear projection `u ↦ u.deriv2`. -/
@[expose] def deriv2CLM : IntervalH2 a b E →L[ℝ] Lp E 2 (volume.restrict (Ioc a b)) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u.deriv2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun u ↦ by simpa using u.norm_deriv2_le

/-- Linear isometry equivalence between `IntervalH2 a b E` and `(E ×₂ E) ×₂ L²(Ioc a b; E)`. -/
@[expose] def toProdEquiv : IntervalH2 a b E ≃ₗᵢ[ℝ]
    WithLp 2 (WithLp 2 (E × E) × Lp E 2 (volume.restrict (Ioc a b))) where
  toFun u := WithLp.toLp 2 (WithLp.toLp 2 (u.valA, u.derivA), u.deriv2)
  invFun p := ⟨(WithLp.ofLp (WithLp.ofLp p).1).1, (WithLp.ofLp (WithLp.ofLp p).1).2,
    (WithLp.ofLp p).2⟩
  left_inv u := by ext <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' u := by
    change ‖WithLp.toLp 2 (WithLp.toLp 2 (u.valA, u.derivA), u.deriv2)‖ = ‖u‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    simp only [real_inner_self_eq_norm_sq, norm_sq_eq]

end ExplicitMaps

@[simp, grind =]
theorem deriv2CLM_apply (u : IntervalH2 a b E) : deriv2CLM a b E u = u.deriv2 := rfl

/-- Squared `L²` norm of `u.deriv2` written as a Bochner set integral over `Ioc a b`. -/
theorem norm_deriv2_sq_eq_integral (u : IntervalH2 a b E) :
    ‖u.deriv2‖ ^ 2 = ∫ t in Ioc a b, ‖u.deriv2 t‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]; simp_rw [real_inner_self_eq_norm_sq]

@[simp, grind =] theorem toProdEquiv_apply (u : IntervalH2 a b E) :
    toProdEquiv a b E u = WithLp.toLp 2 (WithLp.toLp 2 (u.valA, u.derivA), u.deriv2) := rfl

@[expose] instance [CompleteSpace E] : CompleteSpace (IntervalH2 a b E) :=
  (completeSpace_congr (e := (toProdEquiv a b E).toEquiv)
    ⟨(toProdEquiv a b E).isometry.isUniformInducing, (toProdEquiv a b E).injective⟩).mpr
    inferInstance

end HilbertStructure

section Evaluation

variable {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Reconstructed first derivative $u'(t) = u'(a) + \int_a^t u''(s)\,ds$. -/
@[expose] def deriv1 (u : IntervalH2 a b E) (t : ℝ) : E := u.derivA + ∫ s in a..t, u.deriv2 s

/-- Reconstructed function value $u(t) = u(a) + \int_a^t u'(r)\,dr$. -/
@[expose] def eval (u : IntervalH2 a b E) (t : ℝ) : E := u.valA + ∫ r in a..t, u.deriv1 r

theorem deriv1_def (u : IntervalH2 a b E) (t : ℝ) :
    u.deriv1 t = u.derivA + ∫ s in a..t, u.deriv2 s := rfl

theorem eval_def (u : IntervalH2 a b E) (t : ℝ) :
    u.eval t = u.valA + ∫ r in a..t, u.deriv1 r := rfl

@[simp, grind =] theorem deriv1_left (u : IntervalH2 a b E) : u.deriv1 a = u.derivA := by
  simp [deriv1_def]

@[simp, grind =] theorem eval_left (u : IntervalH2 a b E) : u.eval a = u.valA := by
  simp [eval_def]

theorem continuousOn_deriv1 (hab : a ≤ b) (u : IntervalH2 a b E) :
    ContinuousOn u.deriv1 (Icc a b) := by
  have hint : IntegrableOn u.deriv2 (uIcc a b) volume := by
    rw [uIcc_of_le hab]; exact u.integrableOn_deriv2.congr_set_ae Ioc_ae_eq_Icc.symm
  exact continuousOn_const.add (by
    simpa [uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval hint)

theorem intervalIntegrable_deriv1 (hab : a ≤ b) (u : IntervalH2 a b E) :
    IntervalIntegrable u.deriv1 volume a b :=
  (u.continuousOn_deriv1 hab).intervalIntegrable_of_Icc hab

theorem continuousOn_eval (hab : a ≤ b) (u : IntervalH2 a b E) :
    ContinuousOn u.eval (Icc a b) := by
  have hint : IntegrableOn u.deriv1 (uIcc a b) volume := by
    rw [uIcc_of_le hab]; exact (u.continuousOn_deriv1 hab).integrableOn_Icc
  exact continuousOn_const.add (by
    simpa [uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval hint)

private lemma ae_uIoc_of_ae_Ioc {t : ℝ} (ht : t ∈ Icc a b)
    {p : ℝ → Prop} (hp : ∀ᵐ s ∂volume.restrict (Ioc a b), p s) :
    ∀ᵐ s ∂volume, s ∈ uIoc a t → p s := by
  rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le ht.1]
  exact ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) hp

@[simp, grind =] theorem deriv1_zero {t : ℝ} (ht : t ∈ Icc a b) :
    (0 : IntervalH2 a b E).deriv1 t = 0 := by
  rw [deriv1_def, zero_derivA, zero_deriv2, zero_add,
    intervalIntegral.integral_congr_ae
      (ae_uIoc_of_ae_Ioc ht (Lp.coeFn_zero E 2 (volume.restrict (Ioc a b))))]; simp

@[simp, grind =] theorem eval_zero {t : ℝ} (ht : t ∈ Icc a b) :
    (0 : IntervalH2 a b E).eval t = 0 := by
  have hcongr : ∀ r ∈ uIoc a t, (0 : IntervalH2 a b E).deriv1 r = 0 := fun r hr ↦ by
    rw [uIoc_of_le ht.1] at hr; exact deriv1_zero ⟨hr.1.le, hr.2.trans ht.2⟩
  rw [eval_def, zero_valA, zero_add, intervalIntegral.integral_congr_ae (ae_of_all _ hcongr)]; simp

theorem deriv1_add (hab : a ≤ b) (u v : IntervalH2 a b E) {t : ℝ} (ht : t ∈ Icc a b) :
    (u + v).deriv1 t = u.deriv1 t + v.deriv1 t := by
  rw [deriv1_def, deriv1_def, deriv1_def, add_derivA, add_deriv2,
    intervalIntegral.integral_congr_ae (ae_uIoc_of_ae_Ioc ht (Lp.coeFn_add u.deriv2 v.deriv2))]
  simp only [Pi.add_apply]
  rw [intervalIntegral.integral_add (u.intervalIntegrable_deriv2_of_mem_Icc hab ht)
    (v.intervalIntegrable_deriv2_of_mem_Icc hab ht)]; abel

theorem deriv1_smul (c : ℝ) (u : IntervalH2 a b E) {t : ℝ} (ht : t ∈ Icc a b) :
    (c • u).deriv1 t = c • u.deriv1 t := by
  rw [deriv1_def, deriv1_def, smul_derivA, smul_deriv2,
    intervalIntegral.integral_congr_ae (ae_uIoc_of_ae_Ioc ht (Lp.coeFn_smul c u.deriv2))]
  simp only [Pi.smul_apply]; rw [intervalIntegral.integral_smul, smul_add]

theorem eval_add (hab : a ≤ b) (u v : IntervalH2 a b E) {t : ℝ} (ht : t ∈ Icc a b) :
    (u + v).eval t = u.eval t + v.eval t := by
  have hcongr : ∀ r ∈ uIoc a t, (u + v).deriv1 r = u.deriv1 r + v.deriv1 r := fun r hr ↦ by
    rw [uIoc_of_le ht.1] at hr; exact deriv1_add hab u v ⟨hr.1.le, hr.2.trans ht.2⟩
  rw [eval_def, eval_def, eval_def, add_valA,
    intervalIntegral.integral_congr_ae (ae_of_all _ hcongr),
    intervalIntegral.integral_add
      ((u.intervalIntegrable_deriv1 hab).mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ht)))
      ((v.intervalIntegrable_deriv1 hab).mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ht)))]
  abel

theorem eval_smul (c : ℝ) (u : IntervalH2 a b E) {t : ℝ} (ht : t ∈ Icc a b) :
    (c • u).eval t = c • u.eval t := by
  have hcongr : ∀ r ∈ uIoc a t, (c • u).deriv1 r = c • u.deriv1 r := fun r hr ↦ by
    rw [uIoc_of_le ht.1] at hr; exact deriv1_smul c u ⟨hr.1.le, hr.2.trans ht.2⟩
  rw [eval_def, eval_def, smul_valA, intervalIntegral.integral_congr_ae (ae_of_all _ hcongr),
    intervalIntegral.integral_smul, smul_add]

theorem eval_sub (hab : a ≤ b) (u v : IntervalH2 a b E) {t : ℝ} (ht : t ∈ Icc a b) :
    (u - v).eval t = u.eval t - v.eval t := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ v, eval_add hab _ _ ht, eval_smul _ _ ht,
    neg_one_smul, ← sub_eq_add_neg]

theorem norm_integral_deriv2_le (hab : a ≤ b) (u : IntervalH2 a b E) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖∫ s in a..t, u.deriv2 s‖ ≤ Real.sqrt (b - a) * ‖u.deriv2‖ :=
  (intervalIntegral.norm_integral_le_integral_norm ht.1).trans <|
    (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (ae_of_all _ fun _ ↦ norm_nonneg _) (u.intervalIntegrable_deriv2 hab).norm).trans
      (u.integral_norm_deriv2_le hab)

theorem norm_double_integral_deriv2_le (hab : a ≤ b) (u : IntervalH2 a b E)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖∫ r in a..t, ∫ s in a..r, u.deriv2 s‖ ≤ (b - a) * Real.sqrt (b - a) * ‖u.deriv2‖ := by
  have hbound : ∀ r ∈ uIoc a t,
      ‖∫ s in a..r, u.deriv2 s‖ ≤ Real.sqrt (b - a) * ‖u.deriv2‖ := fun r hr ↦ by
    rw [uIoc_of_le ht.1] at hr; exact u.norm_integral_deriv2_le hab ⟨hr.1.le, hr.2.trans ht.2⟩
  calc ‖∫ r in a..t, ∫ s in a..r, u.deriv2 s‖
      ≤ Real.sqrt (b - a) * ‖u.deriv2‖ * |t - a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ ≤ Real.sqrt (b - a) * ‖u.deriv2‖ * (b - a) := by
        rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) (by positivity)
    _ = (b - a) * Real.sqrt (b - a) * ‖u.deriv2‖ := by ring

theorem norm_deriv1_le (hab : a ≤ b) (u : IntervalH2 a b E) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖u.deriv1 t‖ ≤ ‖u.derivA‖ + Real.sqrt (b - a) * ‖u.deriv2‖ := by
  rw [deriv1_def]
  linarith [norm_add_le u.derivA (∫ s in a..t, u.deriv2 s), u.norm_integral_deriv2_le hab ht]

variable [CompleteSpace E]

/-- Fundamental Theorem of Calculus (part 1) on `(a, b)`: `u.eval` has derivative `u.deriv1 t`
at every interior point `t ∈ (a, b)`. -/
theorem hasDerivAt_eval (hab : a ≤ b) (u : IntervalH2 a b E) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt u.eval (u.deriv1 t) t := by
  have h := (hasDerivAt_const t u.valA).add (intervalIntegral.integral_hasDerivAt_right
    ((u.intervalIntegrable_deriv1 hab).mono_set
      (uIcc_subset_uIcc_left (Icc_subset_uIcc ⟨ht.1.le, ht.2.le⟩)))
    (((u.continuousOn_deriv1 hab).mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter
      isOpen_Ioo t ht)
    ((u.continuousOn_deriv1 hab).continuousAt (Icc_mem_nhds ht.1 ht.2)))
  rw [zero_add] at h; exact h

/-- Second-order Taylor representation of `u.eval t` around the left endpoint `a`. -/
theorem eval_eq_taylor (hab : a ≤ b) (u : IntervalH2 a b E) {t : ℝ} (ht : t ∈ Icc a b) :
    u.eval t = u.valA + (t - a) • u.derivA + ∫ r in a..t, ∫ s in a..r, u.deriv2 s := by
  have hint : IntegrableOn u.deriv2 (uIcc a b) volume := by
    rw [uIcc_of_le hab]; exact u.integrableOn_deriv2.congr_set_ae Ioc_ae_eq_Icc.symm
  have hprim : ContinuousOn (fun r ↦ ∫ s in a..r, u.deriv2 s) (Icc a b) := by
    simpa [uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval hint
  rw [eval_def]; simp_rw [deriv1_def]
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((hprim.intervalIntegrable_of_Icc hab).mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ht))),
    intervalIntegral.integral_const, add_assoc]

theorem norm_eval_le (hab : a ≤ b) (u : IntervalH2 a b E) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖u.eval t‖ ≤ ‖u.valA‖ + (b - a) * ‖u.derivA‖ + (b - a) * Real.sqrt (b - a) * ‖u.deriv2‖ := by
  rw [u.eval_eq_taylor hab ht]
  have h1 : ‖(t - a) • u.derivA‖ ≤ (b - a) * ‖u.derivA‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 a) (norm_nonneg _)
  linarith [norm_add_le (u.valA + (t - a) • u.derivA) (∫ r in a..t, ∫ s in a..r, u.deriv2 s),
    norm_add_le u.valA ((t - a) • u.derivA), u.norm_double_integral_deriv2_le hab ht]

private lemma norm_valA_sq_le_of_eval (hab : a ≤ b) (u : IntervalH2 a b E)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖u.valA‖ ^ 2 ≤ 3 * ‖u.eval t‖ ^ 2 + 3 * (b - a) ^ 2 * ‖u.derivA‖ ^ 2 +
      3 * (b - a) ^ 3 * ‖u.deriv2‖ ^ 2 := by
  set L : ℝ := b - a
  have hL : 0 ≤ L := sub_nonneg.mpr hab
  have hre : u.valA = u.eval t - (t - a) • u.derivA - ∫ r in a..t, ∫ s in a..r, u.deriv2 s := by
    rw [u.eval_eq_taylor hab ht]; abel
  have h1 : ‖(t - a) • u.derivA‖ ≤ L * ‖u.derivA‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 a) (norm_nonneg _)
  have hnorm : ‖u.valA‖ ≤ ‖u.eval t‖ + L * ‖u.derivA‖ + L * Real.sqrt L * ‖u.deriv2‖ := by
    rw [hre]
    linarith [norm_sub_le (u.eval t - (t - a) • u.derivA) (∫ r in a..t, ∫ s in a..r, u.deriv2 s),
      norm_sub_le (u.eval t) ((t - a) • u.derivA), u.norm_double_integral_deriv2_le hab ht]
  calc ‖u.valA‖ ^ 2 ≤ (‖u.eval t‖ + L * ‖u.derivA‖ + L * Real.sqrt L * ‖u.deriv2‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ 3 * ‖u.eval t‖ ^ 2 + 3 * (L * ‖u.derivA‖) ^ 2 +
        3 * (L * Real.sqrt L * ‖u.deriv2‖) ^ 2 := sq_add_three_le _ _ _
    _ = 3 * ‖u.eval t‖ ^ 2 + 3 * L ^ 2 * ‖u.derivA‖ ^ 2 + 3 * L ^ 3 * ‖u.deriv2‖ ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hL]; ring

end Evaluation

section SobolevNormBasic

variable {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Standard classical Sobolev $H^2$ norm
$\sqrt{\int_a^b \|u(t)\|^2\,dt + \int_a^b \|u'(t)\|^2\,dt + \int_a^b \|u''(t)\|^2\,dt}$. -/
@[expose] def sobolevH2Norm (u : IntervalH2 a b E) : ℝ :=
  Real.sqrt ((∫ t in Ioc a b, ‖u.eval t‖ ^ 2) +
    (∫ t in Ioc a b, ‖u.deriv1 t‖ ^ 2) + ‖u.deriv2‖ ^ 2)

theorem sobolevH2Norm_def (u : IntervalH2 a b E) :
    u.sobolevH2Norm = Real.sqrt ((∫ t in Ioc a b, ‖u.eval t‖ ^ 2) +
      (∫ t in Ioc a b, ‖u.deriv1 t‖ ^ 2) + ‖u.deriv2‖ ^ 2) := rfl

theorem sobolevH2Norm_nonneg (u : IntervalH2 a b E) : 0 ≤ u.sobolevH2Norm := Real.sqrt_nonneg _

theorem sobolevH2Norm_sq (u : IntervalH2 a b E) :
    u.sobolevH2Norm ^ 2 = (∫ t in Ioc a b, ‖u.eval t‖ ^ 2) +
      (∫ t in Ioc a b, ‖u.deriv1 t‖ ^ 2) + ‖u.deriv2‖ ^ 2 := by
  rw [sobolevH2Norm_def, Real.sq_sqrt]
  linarith [setIntegral_nonneg (μ := volume) (s := Ioc a b) measurableSet_Ioc
      (f := fun t ↦ ‖u.eval t‖ ^ 2) (fun _ _ ↦ sq_nonneg _),
    setIntegral_nonneg (μ := volume) (s := Ioc a b) measurableSet_Ioc
      (f := fun t ↦ ‖u.deriv1 t‖ ^ 2) (fun _ _ ↦ sq_nonneg _),
    sq_nonneg ‖u.deriv2‖]

/-- Second within-derivative of a $C^2([a, b]; E)$ function lies in $L^2((a, b]; E)$. -/
theorem memLp_secondDerivWithin (hab : a < b) (f : ℝ → E) (hf : ContDiffOn ℝ 2 f (Icc a b)) :
    MemLp (derivWithin (derivWithin f (Icc a b)) (Icc a b)) 2 (volume.restrict (Ioc a b)) := by
  have huniq := uniqueDiffOn_Icc hab
  have hf2 : ContinuousOn (derivWithin (derivWithin f (Icc a b)) (Icc a b)) (Icc a b) :=
    ((hf.derivWithin huniq (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).derivWithin huniq
      (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn
  have := finiteMeasure_Ioc a b
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf2
  refine MemLp.of_bound
    ((hf2.aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht; exact hC t (Ioc_subset_Icc_self ht)

/-- Canonical embedding of a $C^2([a, b]; E)$ function into `IntervalH2 a b E`. -/
@[expose] def ofContDiff (hab : a < b) (f : ℝ → E) (hf : ContDiffOn ℝ 2 f (Icc a b)) :
    IntervalH2 a b E :=
  ⟨f a, derivWithin f (Icc a b) a, (memLp_secondDerivWithin hab f hf).toLp _⟩

/-- The weak second derivative of `ofContDiff hab f hf` equals `deriv (deriv f)` a.e. -/
theorem ofContDiff_deriv2_ae_eq (hab : a < b) (f : ℝ → E) (hf : ContDiffOn ℝ 2 f (Icc a b)) :
    ((ofContDiff hab f hf).deriv2 : ℝ → E) =ᵐ[volume.restrict (Ioc a b)] deriv (deriv f) := by
  refine ((memLp_secondDerivWithin hab f hf).coeFn_toLp).trans ?_
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hEq : derivWithin f (Icc a b) =ᶠ[𝓝 t] deriv f := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2), hEq.deriv_eq]

/-- Higher-order Sobolev $H^m(a, b; E)$ norm
$\sqrt{\sum_{j=0}^m \int_a^b \|f^{(j)}(t)\|^2\,dt}$. -/
@[expose] def _root_.SmoothingSpline.intervalSobolevNorm (a b : ℝ) (m : ℕ) (f : ℝ → E) : ℝ :=
  Real.sqrt (∑ j ∈ Finset.range (m + 1), ∫ t in Ioc a b, ‖iteratedDeriv j f t‖ ^ 2)

theorem _root_.SmoothingSpline.intervalSobolevNorm_def (a b : ℝ) (m : ℕ) (f : ℝ → E) :
    SmoothingSpline.intervalSobolevNorm a b m f =
      Real.sqrt (∑ j ∈ Finset.range (m + 1), ∫ t in Ioc a b, ‖iteratedDeriv j f t‖ ^ 2) := rfl

theorem _root_.SmoothingSpline.intervalSobolevNorm_nonneg (a b : ℝ) (m : ℕ) (f : ℝ → E) :
    0 ≤ SmoothingSpline.intervalSobolevNorm a b m f := Real.sqrt_nonneg _

/-- Order monotonicity of `intervalSobolevNorm`. -/
theorem _root_.SmoothingSpline.intervalSobolevNorm_mono (a b : ℝ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    (f : ℝ → E) :
    SmoothingSpline.intervalSobolevNorm a b m₁ f ≤ SmoothingSpline.intervalSobolevNorm a b m₂ f :=
  Real.sqrt_le_sqrt <|
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hm 1))
      fun _ _ _ ↦ setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _

/-- Affine element $t \mapsto c_0 + t \cdot c_1$ in `IntervalH2 a b E`. -/
@[expose] def affine (a b : ℝ) (c₀ c₁ : E) : IntervalH2 a b E := ⟨c₀ + a • c₁, c₁, 0⟩

@[simp, grind =] theorem affine_valA (a b : ℝ) (c₀ c₁ : E) :
    (affine a b c₀ c₁).valA = c₀ + a • c₁ := rfl

@[simp, grind =] theorem affine_derivA (a b : ℝ) (c₀ c₁ : E) :
    (affine a b c₀ c₁).derivA = c₁ := rfl

@[simp, grind =] theorem affine_deriv2 (a b : ℝ) (c₀ c₁ : E) :
    (affine a b c₀ c₁).deriv2 = 0 := rfl

theorem affine_deriv1 (c₀ c₁ : E) {t : ℝ} (ht : t ∈ Icc a b) :
    (affine a b c₀ c₁).deriv1 t = c₁ := by
  rw [deriv1_def, affine_derivA, affine_deriv2,
    intervalIntegral.integral_congr_ae
      (ae_uIoc_of_ae_Ioc ht (Lp.coeFn_zero E 2 (volume.restrict (Ioc a b))))]; simp

/-- Piecewise-constant indicator `Set.indicator (Ioi c) (fun _ ↦ 2 • e)` lies in `L²`. -/
theorem memLp_hingeSecondDeriv (a b c : ℝ) (e : E) :
    MemLp (Set.indicator (Ioi c) (fun _ : ℝ ↦ (2 : ℝ) • e)) 2 (volume.restrict (Ioc a b)) := by
  have := finiteMeasure_Ioc a b
  refine MemLp.of_bound (aestronglyMeasurable_const.indicator measurableSet_Ioi)
    ‖(2 : ℝ) • e‖ (ae_of_all _ fun t ↦ ?_)
  by_cases ht : t ∈ Ioi c <;> simp [ht]

/-- Quadratic hinge witness $t \mapsto \max(0, t - c)^2 \cdot e$ in `IntervalH2 a b E`. -/
@[expose] def hingeQuad (a b c : ℝ) (e : E) : IntervalH2 a b E :=
  ⟨0, 0, (memLp_hingeSecondDeriv a b c e).toLp _⟩

/-- Functorial pushforward of `IntervalH2 a b E` along a linear isometry equivalence. -/
@[expose] def mapIsometry {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (Q : E ≃ₗᵢ[ℝ] F) : IntervalH2 a b E ≃ₗᵢ[ℝ] IntervalH2 a b F where
  toFun u :=
    ⟨Q u.valA, Q u.derivA, Q.toContinuousLinearEquiv.toContinuousLinearMap.compLp u.deriv2⟩
  invFun v :=
    ⟨Q.symm v.valA, Q.symm v.derivA,
      Q.symm.toContinuousLinearEquiv.toContinuousLinearMap.compLp v.deriv2⟩
  left_inv u := by
    refine IntervalH2.ext (Q.symm_apply_apply u.valA) (Q.symm_apply_apply u.derivA) (Lp.ext ?_)
    filter_upwards
      [ContinuousLinearMap.coeFn_compLp Q.symm.toContinuousLinearEquiv.toContinuousLinearMap _,
        ContinuousLinearMap.coeFn_compLp Q.toContinuousLinearEquiv.toContinuousLinearMap u.deriv2]
      with t h1 h2; rw [h1, h2]; exact Q.symm_apply_apply (u.deriv2 t)
  right_inv v := by
    refine IntervalH2.ext (Q.apply_symm_apply v.valA) (Q.apply_symm_apply v.derivA) (Lp.ext ?_)
    filter_upwards
      [ContinuousLinearMap.coeFn_compLp Q.toContinuousLinearEquiv.toContinuousLinearMap _,
        ContinuousLinearMap.coeFn_compLp Q.symm.toContinuousLinearEquiv.toContinuousLinearMap
          v.deriv2]
      with t h1 h2; rw [h1, h2]; exact Q.apply_symm_apply (v.deriv2 t)
  map_add' u v :=
    IntervalH2.ext (Q.map_add u.valA v.valA) (Q.map_add u.derivA v.derivA)
      (map_add (Q.toContinuousLinearEquiv.toContinuousLinearMap.compLpₗ (p := 2)
        (μ := volume.restrict (Ioc a b))) u.deriv2 v.deriv2)
  map_smul' c u :=
    IntervalH2.ext (Q.map_smul c u.valA) (Q.map_smul c u.derivA)
      (map_smul (Q.toContinuousLinearEquiv.toContinuousLinearMap.compLpₗ (p := 2)
        (μ := volume.restrict (Ioc a b))) c u.deriv2)
  norm_map' u := by
    change ‖(⟨Q u.valA, Q u.derivA,
      Q.toContinuousLinearEquiv.toContinuousLinearMap.compLp u.deriv2⟩ : IntervalH2 a b F)‖ = ‖u‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, norm_sq_eq, Q.norm_map, Q.norm_map]
    congr 1
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards
      [ContinuousLinearMap.coeFn_compLp Q.toContinuousLinearEquiv.toContinuousLinearMap u.deriv2]
      with t ht
    rw [ht, ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, Q.norm_map]

@[simp, grind =] theorem mapIsometry_valA {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (Q : E ≃ₗᵢ[ℝ] F) (u : IntervalH2 a b E) :
    (mapIsometry Q u).valA = Q u.valA := rfl

@[simp, grind =] theorem mapIsometry_derivA {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (Q : E ≃ₗᵢ[ℝ] F) (u : IntervalH2 a b E) :
    (mapIsometry Q u).derivA = Q u.derivA := rfl

@[simp, grind =] theorem mapIsometry_deriv2 {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (Q : E ≃ₗᵢ[ℝ] F) (u : IntervalH2 a b E) :
    (mapIsometry Q u).deriv2 =
      Q.toContinuousLinearEquiv.toContinuousLinearMap.compLp u.deriv2 := rfl

theorem norm_mapIsometry_deriv2 {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (Q : E ≃ₗᵢ[ℝ] F) (u : IntervalH2 a b E) : ‖(mapIsometry Q u).deriv2‖ = ‖u.deriv2‖ := by
  have hsq : ‖(mapIsometry Q u).deriv2‖ ^ 2 = ‖u.deriv2‖ ^ 2 := by
    have h1 := (mapIsometry Q u).norm_sq_eq; have h2 := u.norm_sq_eq
    rw [(mapIsometry Q).norm_map, mapIsometry_valA, mapIsometry_derivA, Q.norm_map, Q.norm_map]
      at h1; linarith
  exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _)) (le_of_sq_le_sq hsq.ge (norm_nonneg _))

end SobolevNormBasic

section SobolevNormComplete

variable {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Continuous linear point-evaluation functional $u \mapsto u(t)$ on `IntervalH2 a b E`. -/
@[expose] def evalCLM (hab : a ≤ b) (t : ℝ) (ht : t ∈ Icc a b) : IntervalH2 a b E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u.eval t
      map_add' := fun u v ↦ eval_add hab u v ht
      map_smul' := fun c u ↦ eval_smul c u ht }
    (1 + (b - a) + (b - a) * Real.sqrt (b - a)) fun u ↦ by
      change ‖u.eval t‖ ≤ (1 + (b - a) + (b - a) * Real.sqrt (b - a)) * ‖u‖
      have hL : 0 ≤ b - a := sub_nonneg.mpr hab
      have hR : 0 ≤ (b - a) * Real.sqrt (b - a) := by positivity
      nlinarith [u.norm_eval_le hab ht, u.norm_valA_le, u.norm_derivA_le, u.norm_deriv2_le]

@[simp, grind =] theorem evalCLM_apply (hab : a ≤ b) (t : ℝ) (ht : t ∈ Icc a b)
    (u : IntervalH2 a b E) : evalCLM hab t ht u = u.eval t := rfl

private lemma const_mul_le_of_le_mul_add_const (hab : a < b) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioc a b) volume) {A c B : ℝ}
    (hpt : ∀ t ∈ Ioc a b, A ≤ c * f t + B) :
    (b - a) * A ≤ c * (∫ t in Ioc a b, f t) + (b - a) * B := by
  have hconst : ∀ C : ℝ, IntegrableOn (fun _ : ℝ ↦ C) (Ioc a b) volume := fun C ↦
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have h := setIntegral_mono_on (hconst A) ((hf.const_mul c).add (hconst B))
    measurableSet_Ioc hpt
  simp only [Pi.add_apply] at h
  rw [setIntegral_const, Real.volume_real_Ioc_of_le hab.le, smul_eq_mul,
    integral_add (hf.const_mul c) (hconst B), MeasureTheory.integral_const_mul,
    setIntegral_const, Real.volume_real_Ioc_of_le hab.le, smul_eq_mul] at h
  exact h

private lemma integral_le_mul_const (hab : a < b) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioc a b) volume) {C : ℝ} (hpt : ∀ t ∈ Ioc a b, f t ≤ C) :
    ∫ t in Ioc a b, f t ≤ (b - a) * C := by
  have h := setIntegral_mono_on hf (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    measurableSet_Ioc hpt
  rwa [setIntegral_const, Real.volume_real_Ioc_of_le hab.le, smul_eq_mul] at h

/-- Two-sided norm equivalence between the Hilbert product norm on `IntervalH2 a b E` and the
classical Sobolev $H^2$ norm `sobolevH2Norm` whenever `a < b`. -/
theorem sobolevH2Norm_equiv (hab : a < b) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ u : IntervalH2 a b E,
      c₁ * ‖u‖ ≤ u.sobolevH2Norm ∧ u.sobolevH2Norm ≤ c₂ * ‖u‖ := by
  set L : ℝ := b - a; have hL : 0 < L := sub_pos.mpr hab
  set M_up : ℝ := 1 + 3 * L + 2 * L ^ 2 + 3 * L ^ 3 + 3 * L ^ 4
  set M_lo : ℝ := 3 / L + (1 + 3 * L ^ 2) * (2 / L) +
    (1 + (1 + 3 * L ^ 2) * (2 * L) + 3 * L ^ 3)
  have hMup : 0 < M_up := by positivity
  have hMlo : 0 < M_lo := by positivity
  refine ⟨(Real.sqrt M_lo)⁻¹, by positivity, Real.sqrt M_up, by positivity, fun u ↦ ?_⟩
  have hcont1 : IntegrableOn (fun t ↦ ‖u.deriv1 t‖ ^ 2) (Ioc a b) volume :=
    (((u.continuousOn_deriv1 hab.le).norm.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hcont0 : IntegrableOn (fun t ↦ ‖u.eval t‖ ^ 2) (Ioc a b) volume :=
    (((u.continuousOn_eval hab.le).norm.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hI0 : 0 ≤ ∫ t in Ioc a b, ‖u.eval t‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
  have hI1 : 0 ≤ ∫ t in Ioc a b, ‖u.deriv1 t‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
  have hsqL : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL.le
  constructor
  · have hint1 : L * ‖u.derivA‖ ^ 2 ≤
        2 * (∫ t in Ioc a b, ‖u.deriv1 t‖ ^ 2) + L * (2 * L * ‖u.deriv2‖ ^ 2) :=
      const_mul_le_of_le_mul_add_const hab hcont1 fun t ht ↦ by
        have hn : ‖u.derivA‖ ≤ ‖u.deriv1 t‖ + Real.sqrt L * ‖u.deriv2‖ := by
          rw [show u.derivA = u.deriv1 t - ∫ s in a..t, u.deriv2 s by rw [deriv1_def]; abel]
          linarith [norm_sub_le (u.deriv1 t) (∫ s in a..t, u.deriv2 s),
            u.norm_integral_deriv2_le hab.le (Ioc_subset_Icc_self ht)]
        calc ‖u.derivA‖ ^ 2 ≤ (‖u.deriv1 t‖ + Real.sqrt L * ‖u.deriv2‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hn 2
          _ ≤ 2 * ‖u.deriv1 t‖ ^ 2 + 2 * (Real.sqrt L * ‖u.deriv2‖) ^ 2 := sq_add_le_two _ _
          _ = 2 * ‖u.deriv1 t‖ ^ 2 + 2 * L * ‖u.deriv2‖ ^ 2 := by rw [mul_pow, hsqL]; ring
    have hderivA : ‖u.derivA‖ ^ 2 ≤
        (2 / L) * (∫ t in Ioc a b, ‖u.deriv1 t‖ ^ 2) + 2 * L * ‖u.deriv2‖ ^ 2 :=
      le_of_mul_le_mul_left (by
        have : L * ((2 / L) * (∫ t in Ioc a b, ‖u.deriv1 t‖ ^ 2) + 2 * L * ‖u.deriv2‖ ^ 2) =
            2 * (∫ t in Ioc a b, ‖u.deriv1 t‖ ^ 2) + L * (2 * L * ‖u.deriv2‖ ^ 2) := by
          field_simp [hL.ne']
        linarith) hL
    have hint0 : L * ‖u.valA‖ ^ 2 ≤ 3 * (∫ t in Ioc a b, ‖u.eval t‖ ^ 2) +
        L * (3 * L ^ 2 * ‖u.derivA‖ ^ 2 + 3 * L ^ 3 * ‖u.deriv2‖ ^ 2) :=
      const_mul_le_of_le_mul_add_const hab hcont0 fun t ht ↦ by
        linarith [u.norm_valA_sq_le_of_eval hab.le (Ioc_subset_Icc_self ht)]
    have hvalA : ‖u.valA‖ ^ 2 ≤ (3 / L) * (∫ t in Ioc a b, ‖u.eval t‖ ^ 2) +
        3 * L ^ 2 * ‖u.derivA‖ ^ 2 + 3 * L ^ 3 * ‖u.deriv2‖ ^ 2 :=
      le_of_mul_le_mul_left (by
        have : L * ((3 / L) * (∫ t in Ioc a b, ‖u.eval t‖ ^ 2) + 3 * L ^ 2 * ‖u.derivA‖ ^ 2 +
              3 * L ^ 3 * ‖u.deriv2‖ ^ 2) = 3 * (∫ t in Ioc a b, ‖u.eval t‖ ^ 2) +
            L * (3 * L ^ 2 * ‖u.derivA‖ ^ 2 + 3 * L ^ 3 * ‖u.deriv2‖ ^ 2) := by
          field_simp [hL.ne']; ring
        linarith) hL
    have hcomb : ‖u‖ ^ 2 ≤ M_lo * u.sobolevH2Norm ^ 2 := by
      rw [norm_sq_eq, sobolevH2Norm_sq]
      have ht1 : 0 ≤ 3 / L := by positivity
      have ht2 : 0 ≤ (1 + 3 * L ^ 2) * (2 / L) := by positivity
      have ht3 : 0 ≤ 1 + (1 + 3 * L ^ 2) * (2 * L) + 3 * L ^ 3 := by positivity
      calc ‖u.valA‖ ^ 2 + ‖u.derivA‖ ^ 2 + ‖u.deriv2‖ ^ 2
          ≤ (3 / L) * (∫ t in Ioc a b, ‖u.eval t‖ ^ 2) +
            ((1 + 3 * L ^ 2) * (2 / L)) * (∫ t in Ioc a b, ‖u.deriv1 t‖ ^ 2) +
            (1 + (1 + 3 * L ^ 2) * (2 * L) + 3 * L ^ 3) * ‖u.deriv2‖ ^ 2 := by
              nlinarith [sq_nonneg L]
        _ ≤ M_lo * (∫ t in Ioc a b, ‖u.eval t‖ ^ 2) + M_lo * (∫ t in Ioc a b, ‖u.deriv1 t‖ ^ 2) +
            M_lo * ‖u.deriv2‖ ^ 2 :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_right (by dsimp only [M_lo]; linarith) hI0)
            (mul_le_mul_of_nonneg_right (by dsimp only [M_lo]; linarith) hI1))
            (mul_le_mul_of_nonneg_right (by dsimp only [M_lo]; linarith) (sq_nonneg _))
        _ = M_lo * _ := by ring
    rw [inv_mul_le_iff₀ (Real.sqrt_pos.mpr hMlo)]
    exact le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt hMlo.le]; exact hcomb)
      (mul_nonneg (Real.sqrt_nonneg _) u.sobolevH2Norm_nonneg)
  · have hint1 : ∫ t in Ioc a b, ‖u.deriv1 t‖ ^ 2 ≤
        L * (2 * ‖u.derivA‖ ^ 2 + 2 * L * ‖u.deriv2‖ ^ 2) :=
      integral_le_mul_const hab hcont1 fun t ht ↦ by
        calc ‖u.deriv1 t‖ ^ 2 ≤ (‖u.derivA‖ + Real.sqrt L * ‖u.deriv2‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (u.norm_deriv1_le hab.le (Ioc_subset_Icc_self ht)) 2
          _ ≤ 2 * ‖u.derivA‖ ^ 2 + 2 * (Real.sqrt L * ‖u.deriv2‖) ^ 2 := sq_add_le_two _ _
          _ = 2 * ‖u.derivA‖ ^ 2 + 2 * L * ‖u.deriv2‖ ^ 2 := by rw [mul_pow, hsqL]; ring
    have hint0 : ∫ t in Ioc a b, ‖u.eval t‖ ^ 2 ≤
        L * (3 * ‖u.valA‖ ^ 2 + 3 * L ^ 2 * ‖u.derivA‖ ^ 2 + 3 * L ^ 3 * ‖u.deriv2‖ ^ 2) :=
      integral_le_mul_const hab hcont0 fun t ht ↦ by
        calc ‖u.eval t‖ ^ 2 ≤ (‖u.valA‖ + L * ‖u.derivA‖ + L * Real.sqrt L * ‖u.deriv2‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (u.norm_eval_le hab.le (Ioc_subset_Icc_self ht)) 2
          _ ≤ 3 * ‖u.valA‖ ^ 2 + 3 * (L * ‖u.derivA‖) ^ 2 +
              3 * (L * Real.sqrt L * ‖u.deriv2‖) ^ 2 := sq_add_three_le _ _ _
          _ = 3 * ‖u.valA‖ ^ 2 + 3 * L ^ 2 * ‖u.derivA‖ ^ 2 + 3 * L ^ 3 * ‖u.deriv2‖ ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, hsqL]; ring
    have hsq : u.sobolevH2Norm ^ 2 ≤ (Real.sqrt M_up * ‖u‖) ^ 2 := by
      rw [sobolevH2Norm_sq, mul_pow, Real.sq_sqrt hMup.le, norm_sq_eq]
      have hL2 : 0 ≤ L ^ 2 := sq_nonneg L
      have hL3 : 0 ≤ L ^ 3 := pow_nonneg hL.le 3
      have hL4 : 0 ≤ L ^ 4 := pow_nonneg hL.le 4
      calc _ ≤ (3 * L) * ‖u.valA‖ ^ 2 + (2 * L + 3 * L ^ 3) * ‖u.derivA‖ ^ 2 +
            (1 + 2 * L ^ 2 + 3 * L ^ 4) * ‖u.deriv2‖ ^ 2 := by linarith
        _ ≤ M_up * ‖u.valA‖ ^ 2 + M_up * ‖u.derivA‖ ^ 2 + M_up * ‖u.deriv2‖ ^ 2 :=
          add_le_add (add_le_add
            (mul_le_mul_of_nonneg_right (by dsimp only [M_up]; linarith) (sq_nonneg _))
            (mul_le_mul_of_nonneg_right (by dsimp only [M_up]; linarith) (sq_nonneg _)))
            (mul_le_mul_of_nonneg_right (by dsimp only [M_up]; linarith) (sq_nonneg _))
        _ = M_up * (‖u.valA‖ ^ 2 + ‖u.derivA‖ ^ 2 + ‖u.deriv2‖ ^ 2) := by ring
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- Reconstructed first derivative of `ofContDiff hab f hf` equals `derivWithin f (Icc a b)`. -/
theorem ofContDiff_deriv1 (hab : a < b) (f : ℝ → E) (hf : ContDiffOn ℝ 2 f (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) : (ofContDiff hab f hf).deriv1 t = derivWithin f (Icc a b) t := by
  have huniq := uniqueDiffOn_Icc hab
  have hf1 : ContDiffOn ℝ 1 (derivWithin f (Icc a b)) (Icc a b) :=
    hf.derivWithin huniq (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hf2 : ContinuousOn (derivWithin (derivWithin f (Icc a b)) (Icc a b)) (Icc a b) :=
    (hf1.derivWithin huniq (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn
  change derivWithin f (Icc a b) a +
      ∫ s in a..t, ((memLp_secondDerivWithin hab f hf).toLp _) s = _
  rw [intervalIntegral.integral_congr_ae
    (ae_uIoc_of_ae_Ioc ht (memLp_secondDerivWithin hab f hf).coeFn_toLp)]
  have hftc : ∫ s in a..t, derivWithin (derivWithin f (Icc a b)) (Icc a b) s =
      derivWithin f (Icc a b) t - derivWithin f (Icc a b) a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hf1.continuousOn.mono (Icc_subset_Icc_right ht.2)) (fun s hs ↦
        ((hf1.differentiableOn one_ne_zero s
          (Ioo_subset_Icc_self ⟨hs.1, hs.2.trans_le ht.2⟩)).hasDerivWithinAt).hasDerivAt
          (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)))
      ((hf2.intervalIntegrable_of_Icc hab.le).mono_set
        (uIcc_subset_uIcc_left (Icc_subset_uIcc ht)))
  rw [hftc, add_sub_cancel]

/-- Reconstructed value of `ofContDiff hab f hf` equals `f` on `[a, b]`. -/
theorem ofContDiff_eval (hab : a < b) (f : ℝ → E) (hf : ContDiffOn ℝ 2 f (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) : (ofContDiff hab f hf).eval t = f t := by
  have hf1 : ContDiffOn ℝ 1 (derivWithin f (Icc a b)) (Icc a b) :=
    hf.derivWithin (uniqueDiffOn_Icc hab) (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hcongr : ∀ r ∈ uIoc a t, (ofContDiff hab f hf).deriv1 r = derivWithin f (Icc a b) r :=
    fun r hr ↦ by
      rw [uIoc_of_le ht.1] at hr; exact ofContDiff_deriv1 hab f hf ⟨hr.1.le, hr.2.trans ht.2⟩
  change f a + ∫ r in a..t, (ofContDiff hab f hf).deriv1 r = f t
  rw [intervalIntegral.integral_congr_ae (ae_of_all _ hcongr)]
  have hftc : ∫ r in a..t, derivWithin f (Icc a b) r = f t - f a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hf.continuousOn.mono (Icc_subset_Icc_right ht.2)) (fun s hs ↦
        (((hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableOn one_ne_zero s
          (Ioo_subset_Icc_self ⟨hs.1, hs.2.trans_le ht.2⟩)).hasDerivWithinAt).hasDerivAt
          (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)))
      ((hf1.continuousOn.intervalIntegrable_of_Icc hab.le).mono_set
        (uIcc_subset_uIcc_left (Icc_subset_uIcc ht)))
  rw [hftc, add_sub_cancel]

/-- For `f ∈ C²([a, b]; E)`, `sobolevH2Norm (ofContDiff hab f hf) = intervalSobolevNorm a b 2 f`. -/
theorem sobolevH2Norm_ofContDiff_eq (hab : a < b) (f : ℝ → E) (hf : ContDiffOn ℝ 2 f (Icc a b)) :
    (ofContDiff hab f hf).sobolevH2Norm = SmoothingSpline.intervalSobolevNorm a b 2 f := by
  rw [sobolevH2Norm_def, SmoothingSpline.intervalSobolevNorm_def]; congr 1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : ∫ t in Ioc a b, ‖(ofContDiff hab f hf).eval t‖ ^ 2 =
      ∫ t in Ioc a b, ‖iteratedDeriv 0 f t‖ ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
      rw [ofContDiff_eval hab f hf (Ioc_subset_Icc_self ht), iteratedDeriv_zero]
  have h1 : ∫ t in Ioc a b, ‖(ofContDiff hab f hf).deriv1 t‖ ^ 2 =
      ∫ t in Ioc a b, ‖iteratedDeriv 1 f t‖ ^ 2 := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
      rw [ofContDiff_deriv1 hab f hf (Ioo_subset_Icc_self ht),
        derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2), iteratedDeriv_one]
  have h2 : ‖(ofContDiff hab f hf).deriv2‖ ^ 2 = ∫ t in Ioc a b, ‖iteratedDeriv 2 f t‖ ^ 2 := by
    rw [norm_deriv2_sq_eq_integral]; refine integral_congr_ae ?_
    filter_upwards [ofContDiff_deriv2_ae_eq hab f hf] with t ht
    rw [ht, iteratedDeriv_succ, iteratedDeriv_one]
  rw [h0, h1, h2]

/-- Order monotonicity `sobolevH2Norm (ofContDiff hab f hf) ≤ intervalSobolevNorm a b m f`. -/
theorem sobolevH2Norm_ofContDiff_le (hab : a < b) (f : ℝ → E) (hf : ContDiffOn ℝ 2 f (Icc a b))
    {m : ℕ} (hm : 2 ≤ m) :
    (ofContDiff hab f hf).sobolevH2Norm ≤ SmoothingSpline.intervalSobolevNorm a b m f := by
  rw [sobolevH2Norm_ofContDiff_eq hab f hf]; exact SmoothingSpline.intervalSobolevNorm_mono a b hm f

/-- Value of `affine a b c₀ c₁` at `t ∈ [a, b]` is `c₀ + t • c₁`. -/
theorem affine_eval (c₀ c₁ : E) {t : ℝ} (ht : t ∈ Icc a b) :
    (affine a b c₀ c₁).eval t = c₀ + t • c₁ := by
  have hcongr : ∀ r ∈ uIoc a t, (affine a b c₀ c₁).deriv1 r = c₁ := fun r hr ↦ by
    rw [uIoc_of_le ht.1] at hr; exact affine_deriv1 c₀ c₁ ⟨hr.1.le, hr.2.trans ht.2⟩
  rw [eval_def, affine_valA, intervalIntegral.integral_congr_ae (ae_of_all _ hcongr),
    intervalIntegral.integral_const, sub_smul]; abel

/-- First derivative of `hingeQuad a b c e` on `[a, b]` when `a < c < b`. -/
theorem hingeQuad_deriv1 {c : ℝ} (hac : a < c) (hcb : c < b) (e : E)
    {t : ℝ} (ht : t ∈ Icc a b) : (hingeQuad a b c e).deriv1 t = (2 * max 0 (t - c)) • e := by
  change (0 : E) + ∫ s in a..t, ((memLp_hingeSecondDeriv a b c e).toLp _) s = _
  rw [zero_add, intervalIntegral.integral_congr_ae
    (ae_uIoc_of_ae_Ioc ht (memLp_hingeSecondDeriv a b c e).coeFn_toLp)]
  by_cases htc : t ≤ c
  · have h0 : ∀ s ∈ uIoc a t, Set.indicator (Ioi c) (fun _ : ℝ ↦ (2 : ℝ) • e) s = 0 :=
      fun s hs ↦ by
        rw [uIoc_of_le ht.1] at hs; exact Set.indicator_of_notMem (not_lt.mpr (hs.2.trans htc)) _
    rw [intervalIntegral.integral_congr_ae (ae_of_all _ h0), intervalIntegral.integral_zero,
      max_eq_left (sub_nonpos.mpr htc), mul_zero, zero_smul]
  · push Not at htc; have := finiteMeasure_Ioc a b
    have hint : IntervalIntegrable (Set.indicator (Ioi c) (fun _ : ℝ ↦ (2 : ℝ) • e)) volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (hac.trans hcb).le).mpr
        ((memLp_hingeSecondDeriv a b c e).integrable one_le_two)
    have hL : ∀ s ∈ uIoc a c, Set.indicator (Ioi c) (fun _ : ℝ ↦ (2 : ℝ) • e) s = 0 :=
      fun s hs ↦ by rw [uIoc_of_le hac.le] at hs; exact Set.indicator_of_notMem (not_lt.mpr hs.2) _
    have hR : ∀ s ∈ uIoc c t, Set.indicator (Ioi c) (fun _ : ℝ ↦ (2 : ℝ) • e) s = (2 : ℝ) • e :=
      fun s hs ↦ by rw [uIoc_of_le htc.le] at hs; exact Set.indicator_of_mem hs.1 _
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ⟨hac.le, hcb.le⟩)))
      (hint.mono_set (by rw [uIcc_of_le htc.le, uIcc_of_le (hac.trans hcb).le]
                         exact Icc_subset_Icc hac.le ht.2)),
      intervalIntegral.integral_congr_ae (ae_of_all _ hL), intervalIntegral.integral_zero,
      zero_add, intervalIntegral.integral_congr_ae (ae_of_all _ hR),
      intervalIntegral.integral_const, smul_smul, max_eq_right (sub_nonneg.mpr htc.le), mul_comm]

/-- Pointwise evaluation of `hingeQuad a b c e` on `[a, b]` when `a < c < b`. -/
theorem hingeQuad_eval {c : ℝ} (hac : a < c) (hcb : c < b) (e : E)
    {t : ℝ} (ht : t ∈ Icc a b) : (hingeQuad a b c e).eval t = (max 0 (t - c) ^ 2) • e := by
  change (0 : E) + ∫ r in a..t, (hingeQuad a b c e).deriv1 r = _
  have h1 : ∀ r ∈ uIoc a t, (hingeQuad a b c e).deriv1 r = (2 * max 0 (r - c)) • e :=
    fun r hr ↦ by
      rw [uIoc_of_le ht.1] at hr
      exact hingeQuad_deriv1 hac hcb e ⟨hr.1.le, hr.2.trans ht.2⟩
  rw [zero_add, intervalIntegral.integral_congr_ae (ae_of_all _ h1)]
  by_cases htc : t ≤ c
  · have h0 : ∀ r ∈ uIoc a t, (2 * max 0 (r - c)) • e = 0 := fun r hr ↦ by
      rw [uIoc_of_le ht.1] at hr
      rw [max_eq_left (sub_nonpos.mpr (hr.2.trans htc)), mul_zero, zero_smul]
    rw [intervalIntegral.integral_congr_ae (ae_of_all _ h0), intervalIntegral.integral_zero,
      max_eq_left (sub_nonpos.mpr htc), zero_pow (by norm_num), zero_smul]
  · push Not at htc
    have hcont : Continuous (fun r : ℝ ↦ (2 * max 0 (r - c)) • e) := by fun_prop
    have hL : ∀ r ∈ uIoc a c, (2 * max 0 (r - c)) • e = 0 := fun r hr ↦ by
      rw [uIoc_of_le hac.le] at hr; rw [max_eq_left (sub_nonpos.mpr hr.2), mul_zero, zero_smul]
    have hR : ∀ r ∈ uIoc c t, (2 * max 0 (r - c)) • e = (2 * (r - c)) • e := fun r hr ↦ by
      rw [uIoc_of_le htc.le] at hr; rw [max_eq_right (sub_nonneg.mpr hr.1.le)]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable a c) (hcont.intervalIntegrable c t),
      intervalIntegral.integral_congr_ae (ae_of_all _ hL), intervalIntegral.integral_zero,
      zero_add, intervalIntegral.integral_congr_ae (ae_of_all _ hR),
      intervalIntegral.integral_smul_const]
    have hint : ∫ r in c..t, 2 * (r - c) = (t - c) ^ 2 := by
      have hderiv : ∀ x ∈ uIcc c t, HasDerivAt (fun r ↦ (r - c) * (r - c)) (2 * (x - c)) x :=
        fun x _ ↦ by
          convert ((hasDerivAt_id' x).sub_const c).mul ((hasDerivAt_id' x).sub_const c) using 1
          ring
      simpa [sq] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun r : ℝ ↦ 2 * (r - c)).intervalIntegrable c t)
    rw [hint, max_eq_right (sub_nonneg.mpr htc.le)]

/-- Non-$C^2$ $H^2$ witness: for `a < c < b` and `e ≠ 0`, `deriv (hingeQuad a b c e).eval` is not
differentiable at `c`. -/
theorem not_differentiableAt_deriv_hingeQuad_eval {c : ℝ} (hac : a < c) (hcb : c < b)
    {e : E} (he : e ≠ 0) : ¬ DifferentiableAt ℝ (deriv (hingeQuad a b c e).eval) c := by
  intro hdiff
  have heq : deriv (hingeQuad a b c e).eval =ᶠ[𝓝 c] fun t ↦ (2 * max 0 (t - c)) • e := by
    filter_upwards [Ioo_mem_nhds hac hcb] with t ht
    rw [((hingeQuad a b c e).hasDerivAt_eval (hac.trans hcb).le ht).deriv,
      hingeQuad_deriv1 hac hcb e (Ioo_subset_Icc_self ht)]
  have hd := (hdiff.congr_of_eventuallyEq heq.symm).hasDerivAt
  have hright : HasDerivWithinAt (fun t : ℝ ↦ (2 * max 0 (t - c)) • e) ((2 : ℝ) • e) (Ici c) c := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * (t - c)) 2 c := by
      simpa using ((hasDerivAt_id c).sub_const c).const_mul 2
    refine (by simpa using h1.smul_const e :
      HasDerivAt (fun t : ℝ ↦ (2 * (t - c)) • e) ((2 : ℝ) • e) c).hasDerivWithinAt.congr
      (fun t ht ↦ by rw [max_eq_right (sub_nonneg.mpr ht)]) (by simp)
  have hleft : HasDerivWithinAt (fun t : ℝ ↦ (2 * max 0 (t - c)) • e) 0 (Iic c) c :=
    (hasDerivWithinAt_const c (Iic c) (0 : E)).congr
      (fun t ht ↦ by rw [max_eq_left (sub_nonpos.mpr ht), mul_zero, zero_smul]) (by simp)
  have h2e : (2 : ℝ) • e = 0 :=
    ((uniqueDiffWithinAt_Ici c).eq_deriv _ hd.hasDerivWithinAt hright).symm.trans
      ((uniqueDiffWithinAt_Iic c).eq_deriv _ hd.hasDerivWithinAt hleft)
  exact he ((smul_eq_zero.mp h2e).resolve_left (by norm_num))

/-- `mapIsometry` commutes with `deriv1` on `[a, b]`. -/
theorem mapIsometry_deriv1 {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (hab : a ≤ b) (Q : E ≃ₗᵢ[ℝ] F) (u : IntervalH2 a b E)
    {t : ℝ} (ht : t ∈ Icc a b) : (mapIsometry Q u).deriv1 t = Q (u.deriv1 t) := by
  have hcomm := Q.toContinuousLinearEquiv.toContinuousLinearMap.intervalIntegral_comp_comm
    (u.intervalIntegrable_deriv2_of_mem_Icc hab ht)
  rw [deriv1_def, deriv1_def, mapIsometry_derivA, mapIsometry_deriv2,
    intervalIntegral.integral_congr_ae (ae_uIoc_of_ae_Ioc ht
      (ContinuousLinearMap.coeFn_compLp Q.toContinuousLinearEquiv.toContinuousLinearMap u.deriv2)),
    Q.map_add, hcomm]; rfl

/-- `mapIsometry` commutes with `eval` on `[a, b]`. -/
theorem mapIsometry_eval {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (hab : a ≤ b) (Q : E ≃ₗᵢ[ℝ] F) (u : IntervalH2 a b E)
    {t : ℝ} (ht : t ∈ Icc a b) : (mapIsometry Q u).eval t = Q (u.eval t) := by
  have hcongr : ∀ r ∈ uIoc a t, (mapIsometry Q u).deriv1 r = Q (u.deriv1 r) := fun r hr ↦ by
    rw [uIoc_of_le ht.1] at hr; exact mapIsometry_deriv1 hab Q u ⟨hr.1.le, hr.2.trans ht.2⟩
  have hcomm := Q.toContinuousLinearEquiv.toContinuousLinearMap.intervalIntegral_comp_comm
    ((u.intervalIntegrable_deriv1 hab).mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ht)))
  simp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    at hcomm
  rw [eval_def, eval_def, mapIsometry_valA,
    intervalIntegral.integral_congr_ae (ae_of_all _ hcongr), Q.map_add, hcomm]

end SobolevNormComplete

end IntervalH2

/-! ### 3. Weighted Smoothing-Spline Functional, Coercivity, Uniqueness, and Witnesses -/

section SmoothingSplineBasic

variable {a b : ℝ} {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Total sum of node weights $\sum_{i=0}^{N-1} \omega_i$. -/
@[expose] def smoothingSplineWeightSum (ω : Fin N → ℝ) : ℝ := ∑ i : Fin N, ω i

theorem smoothingSplineWeightSum_def (ω : Fin N → ℝ) :
    smoothingSplineWeightSum ω = ∑ i : Fin N, ω i := rfl

theorem smoothingSplineWeightSum_pos [Nonempty (Fin N)] {ω : Fin N → ℝ} (hω : ∀ i, 0 < ω i) :
    0 < smoothingSplineWeightSum ω := Finset.sum_pos (fun i _ ↦ hω i) Finset.univ_nonempty

/-- Weighted cubic smoothing-spline objective
$J_\alpha(s) = (\sum_i \omega_i)^{-1} \sum_i \omega_i \|y_i - s(\mu_i)\|^2 + \alpha \|s''\|^2$. -/
@[expose] def smoothingSplineObjective (a b : ℝ) (μ ω : Fin N → ℝ) (y : Fin N → E) (α : ℝ)
    (s : IntervalH2 a b E) : ℝ :=
  (∑ i : Fin N, ω i * ‖y i - s.eval (μ i)‖ ^ 2) / smoothingSplineWeightSum ω + α * ‖s.deriv2‖ ^ 2

theorem smoothingSplineObjective_def (a b : ℝ) (μ ω : Fin N → ℝ) (y : Fin N → E) (α : ℝ)
    (s : IntervalH2 a b E) :
    smoothingSplineObjective a b μ ω y α s =
      (∑ i : Fin N, ω i * ‖y i - s.eval (μ i)‖ ^ 2) / smoothingSplineWeightSum ω +
        α * ‖s.deriv2‖ ^ 2 := rfl

theorem smoothingSplineObjective_nonneg (μ : Fin N → ℝ) {ω : Fin N → ℝ} (hω : ∀ i, 0 ≤ ω i)
    (y : Fin N → E) {α : ℝ} (hα : 0 ≤ α) (s : IntervalH2 a b E) :
    0 ≤ smoothingSplineObjective a b μ ω y α s :=
  add_nonneg (div_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hω i) (sq_nonneg _))
    (Finset.sum_nonneg fun i _ ↦ hω i)) (mul_nonneg hα (sq_nonneg _))

/-- Integral form of the smoothing-spline objective. -/
theorem smoothingSplineObjective_eq_integral (a b : ℝ) (μ ω : Fin N → ℝ) (y : Fin N → E) (α : ℝ)
    (s : IntervalH2 a b E) :
    smoothingSplineObjective a b μ ω y α s =
      (∑ i : Fin N, ω i * ‖y i - s.eval (μ i)‖ ^ 2) / smoothingSplineWeightSum ω +
        α * ∫ t in Ioc a b, ‖s.deriv2 t‖ ^ 2 := by
  rw [smoothingSplineObjective_def, s.norm_deriv2_sq_eq_integral]

/-- Sharpness counterexample: with a single knot `μ 0 = a` (`N = 1`), both `0` and
`IntervalH2.affine a b (-(a • e)) e` (`e ≠ 0`) attain the global minimum `0` on `y = 0`. -/
theorem not_unique_smoothingSplineMinimizer_single_knot {α : ℝ} (hα : 0 < α)
    {e : E} (he : e ≠ 0) :
    let μ : Fin 1 → ℝ := fun _ ↦ a
    let ω : Fin 1 → ℝ := fun _ ↦ 1
    let y : Fin 1 → E := fun _ ↦ 0
    let s₁ : IntervalH2 a b E := 0
    let s₂ : IntervalH2 a b E := IntervalH2.affine a b (-(a • e)) e
    s₁ ≠ s₂ ∧ smoothingSplineObjective a b μ ω y α s₁ = 0 ∧
      smoothingSplineObjective a b μ ω y α s₂ = 0 ∧
      IsMinOn (smoothingSplineObjective a b μ ω y α) Set.univ s₁ ∧
      IsMinOn (smoothingSplineObjective a b μ ω y α) Set.univ s₂ := by
  intro μ ω y s₁ s₂
  have hne : s₁ ≠ s₂ := fun h ↦ he (congrArg IntervalH2.derivA h).symm
  have hs₁ : smoothingSplineObjective a b μ ω y α s₁ = 0 := by
    rw [smoothingSplineObjective_def]; simp [s₁, μ, ω, y, smoothingSplineWeightSum_def]
  have hs₂ : smoothingSplineObjective a b μ ω y α s₂ = 0 := by
    rw [smoothingSplineObjective_def]; simp [s₂, μ, ω, y, smoothingSplineWeightSum_def]
  have hnn : ∀ s : IntervalH2 a b E, 0 ≤ smoothingSplineObjective a b μ ω y α s :=
    smoothingSplineObjective_nonneg μ (fun _ ↦ by norm_num : ∀ i : Fin 1, 0 ≤ ω i) y hα.le
  exact ⟨hne, hs₁, hs₂, fun s _ ↦ hs₁.symm ▸ hnn s, fun s _ ↦ hs₂.symm ▸ hnn s⟩

/-- Specialization of the single-knot non-uniqueness counterexample to `a = 0`. -/
theorem not_unique_smoothingSplineMinimizer_single_knot_zero {α : ℝ} (hα : 0 < α)
    {e : E} (he : e ≠ 0) :
    let μ : Fin 1 → ℝ := fun _ ↦ 0; let ω : Fin 1 → ℝ := fun _ ↦ 1; let y : Fin 1 → E := fun _ ↦ 0
    (0 : IntervalH2 0 b E) ≠ IntervalH2.affine 0 b 0 e ∧
      smoothingSplineObjective 0 b μ ω y α (0 : IntervalH2 0 b E) = 0 ∧
      smoothingSplineObjective 0 b μ ω y α (IntervalH2.affine 0 b 0 e) = 0 := by
  have h := not_unique_smoothingSplineMinimizer_single_knot (a := 0) (b := b) hα he
  simp only [zero_smul, neg_zero] at h; exact ⟨h.1, h.2.1, h.2.2.1⟩

end SmoothingSplineBasic

section SmoothingSplineTheory

variable {a b : ℝ} {N : ℕ} {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Invariance of `smoothingSplineObjective` under pushforward by a linear isometry equivalence. -/
theorem smoothingSplineObjective_mapIsometry {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] (hab : a ≤ b) {μ : Fin N → ℝ}
    (hμ : ∀ i, μ i ∈ Icc a b) (ω : Fin N → ℝ) (y : Fin N → E) (α : ℝ) (Q : E ≃ₗᵢ[ℝ] F)
    (s : IntervalH2 a b E) :
    smoothingSplineObjective a b μ ω (Q ∘ y) α (IntervalH2.mapIsometry Q s) =
      smoothingSplineObjective a b μ ω y α s := by
  rw [smoothingSplineObjective_def, smoothingSplineObjective_def,
    IntervalH2.norm_mapIsometry_deriv2]
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Function.comp_apply, IntervalH2.mapIsometry_eval hab Q s (hμ i), ← Q.map_sub, Q.norm_map]

/-- Continuous symmetric bilinear form associated with the weighted smoothing-spline functional. -/
@[expose] def smoothingSplineBilin (hab : a ≤ b) (μ : Fin N → ℝ) (hμ : ∀ i, μ i ∈ Icc a b)
    (ω : Fin N → ℝ) (α : ℝ) : IntervalH2 a b E →L[ℝ] IntervalH2 a b E →L[ℝ] ℝ :=
  (smoothingSplineWeightSum ω)⁻¹ •
      ∑ i : Fin N, ω i •
        ((innerSL ℝ (E := E)).bilinearComp
          (IntervalH2.evalCLM hab (μ i) (hμ i)) (IntervalH2.evalCLM hab (μ i) (hμ i))) +
    α • ((innerSL ℝ (E := Lp E 2 (volume.restrict (Ioc a b)))).bilinearComp
      (IntervalH2.deriv2CLM a b E) (IntervalH2.deriv2CLM a b E))

@[simp, grind =]
theorem smoothingSplineBilin_apply (hab : a ≤ b) (μ : Fin N → ℝ) (hμ : ∀ i, μ i ∈ Icc a b)
    (ω : Fin N → ℝ) (α : ℝ) (u v : IntervalH2 a b E) :
    smoothingSplineBilin hab μ hμ ω α u v =
      (∑ i : Fin N, ω i * ⟪u.eval (μ i), v.eval (μ i)⟫_ℝ) / smoothingSplineWeightSum ω +
        α * ⟪u.deriv2, v.deriv2⟫_ℝ := by
  simp only [smoothingSplineBilin, add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply, IntervalH2.evalCLM_apply,
    IntervalH2.deriv2CLM_apply, smul_eq_mul, div_eq_inv_mul]

theorem smoothingSplineBilin_symm (hab : a ≤ b) (μ : Fin N → ℝ) (hμ : ∀ i, μ i ∈ Icc a b)
    (ω : Fin N → ℝ) (α : ℝ) (u v : IntervalH2 a b E) :
    smoothingSplineBilin hab μ hμ ω α u v = smoothingSplineBilin hab μ hμ ω α v u := by
  simp only [smoothingSplineBilin_apply, real_inner_comm]

theorem smoothingSplineBilin_self (hab : a ≤ b) (μ : Fin N → ℝ) (hμ : ∀ i, μ i ∈ Icc a b)
    (ω : Fin N → ℝ) (α : ℝ) (u : IntervalH2 a b E) :
    smoothingSplineBilin hab μ hμ ω α u u =
      (∑ i : Fin N, ω i * ‖u.eval (μ i)‖ ^ 2) / smoothingSplineWeightSum ω +
        α * ‖u.deriv2‖ ^ 2 := by
  simp only [smoothingSplineBilin_apply, real_inner_self_eq_norm_sq]

/-- Continuous linear forcing functional associated with the weighted smoothing-spline data `y`. -/
@[expose] def smoothingSplineLinear (hab : a ≤ b) (μ : Fin N → ℝ) (hμ : ∀ i, μ i ∈ Icc a b)
    (ω : Fin N → ℝ) (y : Fin N → E) : StrongDual ℝ (IntervalH2 a b E) :=
  (smoothingSplineWeightSum ω)⁻¹ •
    ∑ i : Fin N, ω i • ((innerSL ℝ (y i)).comp (IntervalH2.evalCLM hab (μ i) (hμ i)))

@[simp, grind =]
theorem smoothingSplineLinear_apply (hab : a ≤ b) (μ : Fin N → ℝ) (hμ : ∀ i, μ i ∈ Icc a b)
    (ω : Fin N → ℝ) (y : Fin N → E) (v : IntervalH2 a b E) :
    smoothingSplineLinear hab μ hμ ω y v =
      (∑ i : Fin N, ω i * ⟪y i, v.eval (μ i)⟫_ℝ) / smoothingSplineWeightSum ω := by
  simp only [smoothingSplineLinear, smul_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, IntervalH2.evalCLM_apply, smul_eq_mul,
    div_eq_inv_mul]

/-- Coercivity of `smoothingSplineBilin` on `IntervalH2 a b E` whenever there exist at least two
distinct knots in `[a, b]`, all weights are strictly positive, and `0 < α`. -/
theorem isCoercive_smoothingSplineBilin (hab : a ≤ b) (μ : Fin N → ℝ) (hμ : ∀ i, μ i ∈ Icc a b)
    (hdistinct : ∃ i j : Fin N, μ i ≠ μ j) (ω : Fin N → ℝ) (hω : ∀ i, 0 < ω i)
    {α : ℝ} (hα : 0 < α) : IsCoercive (smoothingSplineBilin (E := E) hab μ hμ ω α) := by
  obtain ⟨i₀, j₀, hne⟩ := hdistinct
  have : Nonempty (Fin N) := ⟨i₀⟩
  set W : ℝ := smoothingSplineWeightSum ω; have hW : 0 < W := smoothingSplineWeightSum_pos hω
  set L : ℝ := b - a; have hL : 0 ≤ L := sub_nonneg.mpr hab
  set δ : ℝ := |μ j₀ - μ i₀|; have hδ : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  set C1 : ℝ := 3 + (1 + 3 * L ^ 2) * (3 / δ ^ 2)
  set C2 : ℝ := (1 + 3 * L ^ 2) * (3 / δ ^ 2)
  set C3 : ℝ := 1 + 3 * L ^ 3 + (1 + 3 * L ^ 2) * (12 * L ^ 3 / δ ^ 2)
  set K : ℝ := C1 * (W / ω i₀) + C2 * (W / ω j₀) + C3 / α
  have hC1 : 0 < C1 := by positivity
  have hC2 : 0 < C2 := by positivity
  have hC3 : 0 < C3 := by positivity
  have hK : 0 < K := by have := hω i₀; have := hω j₀; positivity
  refine ⟨K⁻¹, inv_pos.mpr hK, fun u ↦ ?_⟩
  rw [mul_assoc, ← sq, inv_mul_le_iff₀ hK, smoothingSplineBilin_self]
  set Bval : ℝ := (∑ i : Fin N, ω i * ‖u.eval (μ i)‖ ^ 2) / W + α * ‖u.deriv2‖ ^ 2
  have hBk : ∀ k : Fin N, ‖u.eval (μ k)‖ ^ 2 ≤ (W / ω k) * Bval := fun k ↦ by
    have hterm : ω k * ‖u.eval (μ k)‖ ^ 2 ≤ ∑ i : Fin N, ω i * ‖u.eval (μ i)‖ ^ 2 :=
      Finset.single_le_sum (f := fun i ↦ ω i * ‖u.eval (μ i)‖ ^ 2)
        (fun i _ ↦ mul_nonneg (hω i).le (sq_nonneg _)) (Finset.mem_univ k)
    have h1 : (ω k / W) * ‖u.eval (μ k)‖ ^ 2 ≤ Bval := by
      have h2 := div_le_div_of_nonneg_right hterm hW.le
      have h3 : 0 ≤ α * ‖u.deriv2‖ ^ 2 := mul_nonneg hα.le (sq_nonneg _)
      dsimp only [Bval]
      linarith [show (ω k / W) * ‖u.eval (μ k)‖ ^ 2 = ω k * ‖u.eval (μ k)‖ ^ 2 / W by ring]
    have hmul : (W / ω k) * ((ω k / W) * ‖u.eval (μ k)‖ ^ 2) = ‖u.eval (μ k)‖ ^ 2 := by
      field_simp [(hω k).ne', hW.ne']
    rw [← hmul]; exact mul_le_mul_of_nonneg_left h1 (div_pos hW (hω k)).le
  have hBd2 : ‖u.deriv2‖ ^ 2 ≤ Bval / α := by
    rw [le_div_iff₀ hα]
    have hnn : 0 ≤ (∑ i : Fin N, ω i * ‖u.eval (μ i)‖ ^ 2) / W :=
      div_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hω i).le (sq_nonneg _)) hW.le
    dsimp only [Bval]; linarith
  set Ri : E := ∫ r in a..μ i₀, ∫ s in a..r, u.deriv2 s
  set Rj : E := ∫ r in a..μ j₀, ∫ s in a..r, u.deriv2 s
  have hdiff : (μ j₀ - μ i₀) • u.derivA = (u.eval (μ j₀) - u.eval (μ i₀)) - (Rj - Ri) := by
    rw [u.eval_eq_taylor hab (hμ j₀), u.eval_eq_taylor hab (hμ i₀)]
    rw [show (μ j₀ - μ i₀) • u.derivA = (μ j₀ - a) • u.derivA - (μ i₀ - a) • u.derivA by
      rw [← sub_smul]; ring_nf]; abel
  have hδnorm : δ * ‖u.derivA‖ ≤
      ‖u.eval (μ j₀)‖ + ‖u.eval (μ i₀)‖ + 2 * L * Real.sqrt L * ‖u.deriv2‖ := by
    rw [show δ * ‖u.derivA‖ = ‖(μ j₀ - μ i₀) • u.derivA‖ by rw [norm_smul, Real.norm_eq_abs], hdiff]
    linarith [norm_sub_le (u.eval (μ j₀) - u.eval (μ i₀)) (Rj - Ri),
      norm_sub_le (u.eval (μ j₀)) (u.eval (μ i₀)), norm_sub_le Rj Ri,
      u.norm_double_integral_deriv2_le hab (hμ i₀), u.norm_double_integral_deriv2_le hab (hμ j₀)]
  have hderivA : ‖u.derivA‖ ^ 2 ≤
      (3 / δ ^ 2) * ‖u.eval (μ j₀)‖ ^ 2 + (3 / δ ^ 2) * ‖u.eval (μ i₀)‖ ^ 2 +
        (12 * L ^ 3 / δ ^ 2) * ‖u.deriv2‖ ^ 2 := by
    have hsq : δ ^ 2 * ‖u.derivA‖ ^ 2 ≤
        3 * ‖u.eval (μ j₀)‖ ^ 2 + 3 * ‖u.eval (μ i₀)‖ ^ 2 + 12 * L ^ 3 * ‖u.deriv2‖ ^ 2 := by
      calc δ ^ 2 * ‖u.derivA‖ ^ 2 = (δ * ‖u.derivA‖) ^ 2 := by ring
        _ ≤ (‖u.eval (μ j₀)‖ + ‖u.eval (μ i₀)‖ + 2 * L * Real.sqrt L * ‖u.deriv2‖) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hδnorm 2
        _ ≤ 3 * ‖u.eval (μ j₀)‖ ^ 2 + 3 * ‖u.eval (μ i₀)‖ ^ 2 +
            3 * (2 * L * Real.sqrt L * ‖u.deriv2‖) ^ 2 := IntervalH2.sq_add_three_le _ _ _
        _ = 3 * ‖u.eval (μ j₀)‖ ^ 2 + 3 * ‖u.eval (μ i₀)‖ ^ 2 + 12 * L ^ 3 * ‖u.deriv2‖ ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hL]; ring
    have hmul : δ ^ 2 * ((3 / δ ^ 2) * ‖u.eval (μ j₀)‖ ^ 2 + (3 / δ ^ 2) * ‖u.eval (μ i₀)‖ ^ 2 +
        (12 * L ^ 3 / δ ^ 2) * ‖u.deriv2‖ ^ 2) =
        3 * ‖u.eval (μ j₀)‖ ^ 2 + 3 * ‖u.eval (μ i₀)‖ ^ 2 + 12 * L ^ 3 * ‖u.deriv2‖ ^ 2 := by
      field_simp [hδ.ne']
    exact le_of_mul_le_mul_left (by linarith) (sq_pos_of_pos hδ)
  have hvalA := u.norm_valA_sq_le_of_eval hab (hμ i₀)
  rw [u.norm_sq_eq]
  calc ‖u.valA‖ ^ 2 + ‖u.derivA‖ ^ 2 + ‖u.deriv2‖ ^ 2
      ≤ C1 * ‖u.eval (μ i₀)‖ ^ 2 + C2 * ‖u.eval (μ j₀)‖ ^ 2 + C3 * ‖u.deriv2‖ ^ 2 := by
        dsimp only [C1, C2, C3]; nlinarith [sq_nonneg L]
    _ ≤ C1 * ((W / ω i₀) * Bval) + C2 * ((W / ω j₀) * Bval) + C3 * (Bval / α) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hBk i₀) hC1.le)
          (mul_le_mul_of_nonneg_left (hBk j₀) hC2.le)) (mul_le_mul_of_nonneg_left hBd2 hC3.le)
    _ = K * Bval := by dsimp only [K]; ring

section Minimizer

variable (hab : a ≤ b) (μ : Fin N → ℝ) (hμ : ∀ i, μ i ∈ Icc a b)
  (hdistinct : ∃ i j : Fin N, μ i ≠ μ j) (ω : Fin N → ℝ) (hω : ∀ i, 0 < ω i)
  (y : Fin N → E) {α : ℝ} (hα : 0 < α)

/-- Unique global minimizer of the weighted cubic smoothing-spline objective on `IntervalH2 a b E`,
constructed via Lax--Milgram (`TauCeti.Analysis.InnerProductSpace.LaxMilgram`). -/
@[expose] def smoothingSplineMinimizer : IntervalH2 a b E :=
  (isCoercive_smoothingSplineBilin hab μ hμ hdistinct ω hω hα).solutionOfFunctional
    (smoothingSplineLinear hab μ hμ ω y)

theorem smoothingSplineMinimizer_def :
    smoothingSplineMinimizer hab μ hμ hdistinct ω hω y hα =
      (isCoercive_smoothingSplineBilin hab μ hμ hdistinct ω hω hα).solutionOfFunctional
        (smoothingSplineLinear hab μ hμ ω y) := rfl

/-- First-order variational equation satisfied by `smoothingSplineMinimizer`. -/
theorem smoothingSplineBilin_minimizer (v : IntervalH2 a b E) :
    smoothingSplineBilin hab μ hμ ω α
        (smoothingSplineMinimizer hab μ hμ hdistinct ω hω y hα) v =
      smoothingSplineLinear hab μ hμ ω y v :=
  (isCoercive_smoothingSplineBilin hab μ hμ hdistinct ω hω hα).apply_solutionOfFunctional_eq _ v

/-- Exact quadratic excess identity `J(s) - J(s*) = B(s - s*, s - s*)`. -/
theorem smoothingSplineObjective_sub_minimizer (s : IntervalH2 a b E) :
    smoothingSplineObjective a b μ ω y α s -
        smoothingSplineObjective a b μ ω y α
          (smoothingSplineMinimizer hab μ hμ hdistinct ω hω y hα) =
      smoothingSplineBilin hab μ hμ ω α
        (s - smoothingSplineMinimizer hab μ hμ hdistinct ω hω y hα)
        (s - smoothingSplineMinimizer hab μ hμ hdistinct ω hω y hα) := by
  set sStar := smoothingSplineMinimizer hab μ hμ hdistinct ω hω y hα
  set d := s - sStar
  have hvar : (∑ i : Fin N, ω i * ⟪sStar.eval (μ i), d.eval (μ i)⟫_ℝ) /
      smoothingSplineWeightSum ω + α * ⟪sStar.deriv2, d.deriv2⟫_ℝ =
      (∑ i : Fin N, ω i * ⟪y i, d.eval (μ i)⟫_ℝ) / smoothingSplineWeightSum ω := by
    simpa only [smoothingSplineBilin_apply, smoothingSplineLinear_apply] using
      smoothingSplineBilin_minimizer hab μ hμ hdistinct ω hω y hα d
  have hdata : ∀ i : Fin N,
      ‖y i - s.eval (μ i)‖ ^ 2 - ‖y i - sStar.eval (μ i)‖ ^ 2 =
        ‖d.eval (μ i)‖ ^ 2 + 2 * ⟪sStar.eval (μ i), d.eval (μ i)⟫_ℝ -
          2 * ⟪y i, d.eval (μ i)⟫_ℝ := fun i ↦ by
    have hsp : y i - s.eval (μ i) = (y i - sStar.eval (μ i)) - d.eval (μ i) := by
      dsimp only [d]; rw [IntervalH2.eval_sub hab s sStar (hμ i)]; abel
    rw [hsp, norm_sub_sq_real, inner_sub_left]; ring
  have hd2 : ‖s.deriv2‖ ^ 2 - ‖sStar.deriv2‖ ^ 2 =
      ‖d.deriv2‖ ^ 2 + 2 * ⟪sStar.deriv2, d.deriv2⟫_ℝ := by
    have hsp : s.deriv2 = sStar.deriv2 + d.deriv2 := by
      dsimp only [d]; rw [IntervalH2.sub_deriv2]; abel
    rw [hsp, norm_add_sq_real]; ring
  rw [smoothingSplineObjective_def, smoothingSplineObjective_def, smoothingSplineBilin_self,
    add_sub_add_comm, ← sub_div, ← Finset.sum_sub_distrib, ← mul_sub, hd2]
  simp_rw [← mul_sub, hdata, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    sub_div, add_div]
  have hfac : ∀ f : Fin N → ℝ, (∑ i : Fin N, ω i * (2 * f i)) = 2 * ∑ i : Fin N, ω i * f i :=
    fun f ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfac, hfac, mul_div_assoc, mul_div_assoc]; linarith

/-- Global optimality of `smoothingSplineMinimizer`. -/
theorem smoothingSplineObjective_minimizer_le (s : IntervalH2 a b E) :
    smoothingSplineObjective a b μ ω y α
        (smoothingSplineMinimizer hab μ hμ hdistinct ω hω y hα) ≤
      smoothingSplineObjective a b μ ω y α s := by
  have hex := smoothingSplineObjective_sub_minimizer hab μ hμ hdistinct ω hω y hα s
  have hnn := (isCoercive_smoothingSplineBilin hab μ hμ hdistinct ω hω hα).apply_self_nonneg
    (s - smoothingSplineMinimizer hab μ hμ hdistinct ω hω y hα)
  linarith

/-- `smoothingSplineMinimizer` attains the global least value of `smoothingSplineObjective`. -/
theorem isLeast_smoothingSplineObjective :
    IsLeast (Set.range (smoothingSplineObjective a b μ ω y α))
      (smoothingSplineObjective a b μ ω y α
        (smoothingSplineMinimizer hab μ hμ hdistinct ω hω y hα)) :=
  ⟨⟨_, rfl⟩, by
    rintro _ ⟨s, rfl⟩
    exact smoothingSplineObjective_minimizer_le hab μ hμ hdistinct ω hω y hα s⟩

/-- Strict uniqueness of `smoothingSplineMinimizer`. -/
theorem smoothingSplineObjective_lt_of_ne {s : IntervalH2 a b E}
    (hne : s ≠ smoothingSplineMinimizer hab μ hμ hdistinct ω hω y hα) :
    smoothingSplineObjective a b μ ω y α
        (smoothingSplineMinimizer hab μ hμ hdistinct ω hω y hα) <
      smoothingSplineObjective a b μ ω y α s := by
  have hex := smoothingSplineObjective_sub_minimizer hab μ hμ hdistinct ω hω y hα s
  obtain ⟨c, hc, hle⟩ := isCoercive_smoothingSplineBilin (E := E) hab μ hμ hdistinct ω hω hα
  have hd : 0 < ‖s - smoothingSplineMinimizer hab μ hμ hdistinct ω hω y hα‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hBpos : 0 < smoothingSplineBilin hab μ hμ ω α
      (s - smoothingSplineMinimizer hab μ hμ hdistinct ω hω y hα)
      (s - smoothingSplineMinimizer hab μ hμ hdistinct ω hω y hα) :=
    lt_of_lt_of_le (by positivity) (hle _)
  linarith

/-- Any global minimizer of `smoothingSplineObjective` coincides with `smoothingSplineMinimizer`. -/
theorem eq_smoothingSplineMinimizer_of_isMinOn {s : IntervalH2 a b E}
    (hs : IsMinOn (smoothingSplineObjective a b μ ω y α) Set.univ s) :
    s = smoothingSplineMinimizer hab μ hμ hdistinct ω hω y hα := by
  by_contra hne
  have hlt := smoothingSplineObjective_lt_of_ne hab μ hμ hdistinct ω hω y hα hne
  have hle : smoothingSplineObjective a b μ ω y α s ≤
      smoothingSplineObjective a b μ ω y α
        (smoothingSplineMinimizer hab μ hμ hdistinct ω hω y hα) :=
    hs (Set.mem_univ (smoothingSplineMinimizer hab μ hμ hdistinct ω hω y hα))
  linarith

include hab hμ hdistinct hω hα in
/-- Combined existence and uniqueness of the global smoothing-spline minimizer on `IntervalH2`. -/
theorem existsUnique_isMinOn_smoothingSplineObjective :
    ∃! s : IntervalH2 a b E, IsMinOn (smoothingSplineObjective a b μ ω y α) Set.univ s :=
  ⟨smoothingSplineMinimizer hab μ hμ hdistinct ω hω y hα,
    fun t _ ↦ smoothingSplineObjective_minimizer_le hab μ hμ hdistinct ω hω y hα t,
    fun _ hs ↦ eq_smoothingSplineMinimizer_of_isMinOn hab μ hμ hdistinct ω hω y hα hs⟩

/-- Linear-isometry equivariance of `smoothingSplineMinimizer`. -/
theorem smoothingSplineMinimizer_map_isometry {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] (Q : E ≃ₗᵢ[ℝ] F) :
    IntervalH2.mapIsometry Q (smoothingSplineMinimizer hab μ hμ hdistinct ω hω y hα) =
      smoothingSplineMinimizer hab μ hμ hdistinct ω hω (Q ∘ y) hα := by
  refine eq_smoothingSplineMinimizer_of_isMinOn hab μ hμ hdistinct ω hω (Q ∘ y) hα fun t _ ↦ ?_
  change smoothingSplineObjective a b μ ω (Q ∘ y) α _ ≤
    smoothingSplineObjective a b μ ω (Q ∘ y) α t
  have hsymm := smoothingSplineObjective_mapIsometry hab hμ ω y α Q
    ((IntervalH2.mapIsometry Q).symm t)
  rw [(IntervalH2.mapIsometry Q).apply_symm_apply] at hsymm
  rw [smoothingSplineObjective_mapIsometry hab hμ ω y α Q, hsymm]
  exact smoothingSplineObjective_minimizer_le hab μ hμ hdistinct ω hω y hα _

/-- Pointwise evaluation form of linear-isometry equivariance on `[a, b]`. -/
theorem smoothingSplineMinimizer_map_isometry_eval {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] (Q : E ≃ₗᵢ[ℝ] F) {t : ℝ} (ht : t ∈ Icc a b) :
    (smoothingSplineMinimizer hab μ hμ hdistinct ω hω (Q ∘ y) hα).eval t =
      Q ((smoothingSplineMinimizer hab μ hμ hdistinct ω hω y hα).eval t) := by
  rw [← smoothingSplineMinimizer_map_isometry hab μ hμ hdistinct ω hω y hα Q,
    IntervalH2.mapIsometry_eval hab Q _ ht]

end Minimizer

/-- Affine exactness witness: if `y i = c₀ + μ i • c₁`, then `affine a b c₀ c₁` is the unique
smoothing-spline minimizer with objective value `0`. -/
theorem smoothingSplineMinimizer_affine (hab : a ≤ b) (μ : Fin N → ℝ)
    (hμ : ∀ i, μ i ∈ Icc a b) (hdistinct : ∃ i j : Fin N, μ i ≠ μ j) (ω : Fin N → ℝ)
    (hω : ∀ i, 0 < ω i) {α : ℝ} (hα : 0 < α) (c₀ c₁ : E) :
    smoothingSplineMinimizer hab μ hμ hdistinct ω hω (fun i ↦ c₀ + μ i • c₁) hα =
      IntervalH2.affine a b c₀ c₁ := by
  symm
  refine eq_smoothingSplineMinimizer_of_isMinOn hab μ hμ hdistinct ω hω _ hα fun s _ ↦ ?_
  change smoothingSplineObjective a b μ ω _ α _ ≤ _
  have hzero : smoothingSplineObjective a b μ ω (fun i ↦ c₀ + μ i • c₁) α
      (IntervalH2.affine a b c₀ c₁) = 0 := by
    rw [smoothingSplineObjective_def, IntervalH2.affine_deriv2, norm_zero,
      Finset.sum_eq_zero fun i _ ↦ by
        rw [IntervalH2.affine_eval c₀ c₁ (hμ i), sub_self, norm_zero]; ring]; ring
  rw [hzero]; exact smoothingSplineObjective_nonneg μ (fun i ↦ (hω i).le) _ hα.le s

/-- Pointwise evaluation of the affine exactness witness on `[a, b]`. -/
theorem smoothingSplineMinimizer_affine_eval (hab : a ≤ b) (μ : Fin N → ℝ)
    (hμ : ∀ i, μ i ∈ Icc a b) (hdistinct : ∃ i j : Fin N, μ i ≠ μ j) (ω : Fin N → ℝ)
    (hω : ∀ i, 0 < ω i) {α : ℝ} (hα : 0 < α) (c₀ c₁ : E) {t : ℝ} (ht : t ∈ Icc a b) :
    (smoothingSplineMinimizer hab μ hμ hdistinct ω hω (fun i ↦ c₀ + μ i • c₁) hα).eval t =
      c₀ + t • c₁ := by
  rw [smoothingSplineMinimizer_affine hab μ hμ hdistinct ω hω hα c₀ c₁,
    IntervalH2.affine_eval c₀ c₁ ht]

end SmoothingSplineTheory

end SmoothingSpline
