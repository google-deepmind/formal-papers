module

public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Geometry.Sphere.LinearIsometry

/-!
# Weighted Moment Spaces, Whole-Space Sobolev $H^1(\mathbb{R}^d)$, and Parabolic Initial Spaces

Functional-analytic spaces for whole-space divergence-form parabolic Cauchy problems and coupled
nonlocal parabolic–ODE systems on $\mathbb{R}^d$: the Japanese bracket
$\langle v \rangle = \sqrt{1 + \|v\|^2}$, weighted moment spaces
$\mathcal{L}_\gamma(\mathbb{R}^d) = L^1_\gamma(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$, the
whole-space Sobolev space $H^1(\mathbb{R}^d)$ built on `TauCeti.HasWeakFDerivOn` and bridged to
`TauCeti.W1p`, the parabolic initial space
$X_d = \mathcal{L}_1(\mathbb{R}^d) \cap H^1(\mathbb{R}^d)$ with guarded extended and real
seminorms, weighted $L^2$ gradient-moment equivalence, $\mathrm{O}(d)$ rotational invariance via
unit-sphere transitivity, and radial Gaussian / constant-profile witnesses.

## Main declarations

- `TauCeti.PDE.japaneseBracket`: Japanese bracket $\langle v \rangle = \sqrt{1 + \|v\|^2}$.
- `TauCeti.PDE.MemWeightedL1`, `TauCeti.PDE.MemWeightedSpaceL`,
  `TauCeti.PDE.weightedSpaceLENorm`, `TauCeti.PDE.weightedSpaceLNorm`,
  `TauCeti.PDE.abs_integral_le_weightedSpaceLNorm_one`: weighted $L^1_\gamma \cap L^2$ moment
  spaces, seminorms, monotonicity, convergence, and first-moment integral bound.
- `TauCeti.PDE.MemWholeSpaceSobolevH1`, `TauCeti.PDE.wholeSpaceWeakGradient`,
  `TauCeti.PDE.MemWholeSpaceSobolevH1.exists_w1p`, `TauCeti.PDE.memWholeSpaceSobolevH1_w1p_value`:
  whole-space $H^1(\mathbb{R}^d)$ via `TauCeti.HasWeakFDerivOn`, weak-gradient calculus, and
  `TauCeti.W1p volume ⊤ 2` bridges.
- `TauCeti.PDE.MemParabolicInitialSpace`, `TauCeti.PDE.parabolicInitialSpaceENorm`,
  `TauCeti.PDE.parabolicInitialSpaceNorm`, `TauCeti.PDE.memLp_japaneseBracket_rpow_smul_iff`:
  parabolic initial space $X_d$, seminorm finiteness/triangle inequality/convergence, and weighted
  $L^2$ gradient-moment equivalence.
- `TauCeti.PDE.IsRotationallyInvariantProfile`,
  `TauCeti.PDE.isRotationallyInvariantProfile_iff_norm_eq`, `TauCeti.PDE.wholeSpaceGaussian`:
  $\mathrm{O}(d)$ invariance, norm-radiality equivalence, and Gaussian/constant witnesses.
-/

@[expose] public section

namespace TauCeti.PDE

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

/-! ### Japanese bracket -/

section JapaneseBracket

variable {E : Type*} [NormedAddCommGroup E]

/-- Japanese bracket $\langle v \rangle = \sqrt{1 + \|v\|^2}$ on a normed additive group. -/
noncomputable def japaneseBracket (v : E) : ℝ := Real.sqrt (1 + ‖v‖ ^ 2)

/-- Pointwise evaluation formula for `japaneseBracket`: $\langle v \rangle = \sqrt{1 + \|v\|^2}$. -/
@[simp, grind =]
lemma japaneseBracket_apply (v : E) : japaneseBracket v = Real.sqrt (1 + ‖v‖ ^ 2) := rfl

/-- Functional definition of `japaneseBracket` as $v \mapsto \sqrt{1 + \|v\|^2}$. -/
lemma japaneseBracket_def : japaneseBracket (E := E) = fun v ↦ Real.sqrt (1 + ‖v‖ ^ 2) := rfl

/-- The Japanese bracket $\langle v \rangle$ is strictly positive for every $v \in E$. -/
lemma japaneseBracket_pos (v : E) : 0 < japaneseBracket v := Real.sqrt_pos.mpr (by positivity)

/-- The Japanese bracket $\langle v \rangle$ is nonnegative for every $v \in E$. -/
lemma japaneseBracket_nonneg (v : E) : 0 ≤ japaneseBracket v := (japaneseBracket_pos v).le

/-- Lower bound $1 \le \langle v \rangle$ for every $v \in E$. -/
lemma one_le_japaneseBracket (v : E) : 1 ≤ japaneseBracket v := by
  rw [japaneseBracket_apply, Real.one_le_sqrt]; linarith [sq_nonneg ‖v‖]

/-- Norm comparison $\|v\| \le \langle v \rangle$ for every $v \in E$. -/
lemma norm_le_japaneseBracket (v : E) : ‖v‖ ≤ japaneseBracket v := by
  rw [japaneseBracket_apply, Real.le_sqrt (norm_nonneg v) (by positivity)]; linarith

/-- Square identity $\langle v \rangle^2 = 1 + \|v\|^2$ for every $v \in E$. -/
lemma japaneseBracket_sq (v : E) : japaneseBracket v ^ 2 = 1 + ‖v‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Real-power square identity $\langle v \rangle^{(2 : \mathbb{R})} = 1 + \|v\|^2$. -/
lemma japaneseBracket_rpow_two (v : E) : japaneseBracket v ^ (2 : ℝ) = 1 + ‖v‖ ^ 2 := by
  rw [Real.rpow_two, japaneseBracket_sq]

/-- The Japanese bracket $v \mapsto \langle v \rangle$ is continuous on $E$. -/
lemma continuous_japaneseBracket : Continuous (japaneseBracket (E := E)) :=
  Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))

/-- For every $p \in \mathbb{R}$, the power $v \mapsto \langle v \rangle^p$ is continuous on $E$. -/
lemma continuous_japaneseBracket_rpow (p : ℝ) : Continuous (fun v : E ↦ japaneseBracket v ^ p) :=
  continuous_japaneseBracket.rpow_const fun v ↦ Or.inl (japaneseBracket_pos v).ne'

end JapaneseBracket

/-! ### Weighted moment spaces $\mathcal{L}_\gamma(\mathbb{R}^d)$ -/

section WeightedMomentSpaces

variable {d : ℕ} {γ γ₁ γ₂ : ℝ} {f f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ}

private lemma tendsto_toReal_nhds_zero_iff {α : Type*} {l : Filter α} {e : α → ℝ≥0∞}
    (he : ∀ᶠ t in l, e t < ⊤) :
    Tendsto (fun t ↦ (e t).toReal) l (𝓝 0) ↔ Tendsto e l (𝓝 0) := by
  refine ⟨fun h ↦ ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_, fun h ↦ by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h⟩
  by_cases htop : ε = ⊤
  · subst htop; exact he.mono fun _ ht ↦ ht.le
  · filter_upwards [he, h.eventually (gt_mem_nhds (ENNReal.toReal_pos hε.ne' htop))]
      with _ ht ht_lt
    exact ((ENNReal.toReal_lt_toReal ht.ne htop).mp ht_lt).le

/-- Weighted $L^1_\gamma(\mathbb{R}^d)$ membership predicate, requiring integrability of
$v \mapsto \langle v \rangle^\gamma f(v)$ against Lebesgue measure on $\mathbb{R}^d$. -/
def MemWeightedL1 (γ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Integrable (fun v ↦ japaneseBracket v ^ γ * f v) volume

/-- Definitional characterization of `MemWeightedL1` via integrability of
$\langle v \rangle^\gamma f(v)$ against Lebesgue measure. -/
@[simp, grind =]
lemma memWeightedL1_iff :
    MemWeightedL1 γ f ↔ Integrable (fun v ↦ japaneseBracket v ^ γ * f v) volume := Iff.rfl

private lemma MemWeightedL1.aestronglyMeasurable (hf : MemWeightedL1 γ f) :
    AEStronglyMeasurable f volume := by
  have heq : f = fun v ↦ (japaneseBracket v ^ γ)⁻¹ * (japaneseBracket v ^ γ * f v) := by
    ext v; exact (inv_mul_cancel_left₀ (Real.rpow_pos_of_pos (japaneseBracket_pos v) γ).ne' _).symm
  rw [heq]
  exact ((continuous_japaneseBracket_rpow γ).inv₀
    fun v ↦ (Real.rpow_pos_of_pos (japaneseBracket_pos v) γ).ne').aestronglyMeasurable.mul
      (Integrable.aestronglyMeasurable hf)

/-- Weight-exponent monotonicity for `MemWeightedL1`: if $\gamma_1 \le \gamma_2$, then
$L^1_{\gamma_2}(\mathbb{R}^d) \subseteq L^1_{\gamma_1}(\mathbb{R}^d)$. -/
theorem MemWeightedL1.mono (hγ : γ₁ ≤ γ₂) (hf : MemWeightedL1 γ₂ f) : MemWeightedL1 γ₁ f := by
  refine Integrable.mono hf
    ((continuous_japaneseBracket_rpow γ₁).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun v ↦ ?_)
  rw [norm_mul, norm_mul,
    Real.norm_of_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg v) γ₁),
    Real.norm_of_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg v) γ₂)]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket v) hγ) (norm_nonneg _)

/-- Every function in $L^1_\gamma(\mathbb{R}^d)$ with $\gamma \ge 0$ is Lebesgue integrable. -/
theorem MemWeightedL1.integrable (hγ : 0 ≤ γ) (hf : MemWeightedL1 γ f) : Integrable f volume := by
  simpa [MemWeightedL1, Real.rpow_zero] using hf.mono hγ

/-- The zero function belongs to $L^1_\gamma(\mathbb{R}^d)$ for every $\gamma \in \mathbb{R}$. -/
lemma memWeightedL1_zero (γ : ℝ) : MemWeightedL1 γ (0 : EuclideanSpace ℝ (Fin d) → ℝ) := by
  simp [MemWeightedL1]

/-- Closure of `MemWeightedL1` under pointwise addition. -/
lemma MemWeightedL1.add (hf : MemWeightedL1 γ f) (hg : MemWeightedL1 γ g) :
    MemWeightedL1 γ (f + g) :=
  (Integrable.add hf hg).congr (Eventually.of_forall fun _ ↦ (mul_add _ _ _).symm)

/-- Closure of `MemWeightedL1` under pointwise negation. -/
lemma MemWeightedL1.neg (hf : MemWeightedL1 γ f) : MemWeightedL1 γ (-f) :=
  (Integrable.neg hf).congr (Eventually.of_forall fun _ ↦ (mul_neg _ _).symm)

/-- Closure of `MemWeightedL1` under pointwise subtraction. -/
lemma MemWeightedL1.sub (hf : MemWeightedL1 γ f) (hg : MemWeightedL1 γ g) :
    MemWeightedL1 γ (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Closure of `MemWeightedL1` under scalar multiplication by $\mathbb{R}$. -/
lemma MemWeightedL1.smul (c : ℝ) (hf : MemWeightedL1 γ f) : MemWeightedL1 γ (c • f) :=
  (Integrable.const_mul hf c).congr
    (Eventually.of_forall fun _ ↦ by simp [Pi.smul_apply, mul_left_comm])

/-- Invariance of `MemWeightedL1` under Lebesgue almost-everywhere equality. -/
lemma MemWeightedL1.congr_ae (hf₁ : MemWeightedL1 γ f₁) (heq : f₁ =ᵐ[volume] f₂) :
    MemWeightedL1 γ f₂ :=
  Integrable.congr hf₁ (heq.mono fun _ hv ↦ by simp [hv])

/-- Whole-space weighted moment space $\mathcal{L}_\gamma(\mathbb{R}^d) =
L^1_\gamma(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$. -/
def MemWeightedSpaceL (γ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  MemWeightedL1 γ f ∧ MemLp f 2 volume

/-- Definitional characterization of `MemWeightedSpaceL` as
$L^1_\gamma(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$. -/
@[simp, grind =]
lemma memWeightedSpaceL_iff :
    MemWeightedSpaceL γ f ↔ MemWeightedL1 γ f ∧ MemLp f 2 volume := Iff.rfl

/-- Extended $\mathbb{R}_{\ge 0}^\infty$-valued seminorm on $\mathcal{L}_\gamma(\mathbb{R}^d)$,
summing the weighted $L^1_\gamma$ and unweighted $L^2$ `eLpNorm`s. -/
noncomputable def weightedSpaceLENorm (γ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  eLpNorm (fun v ↦ japaneseBracket v ^ γ * f v) 1 volume + eLpNorm f 2 volume

/-- Pointwise formula for `weightedSpaceLENorm` as the sum of weighted $L^1_\gamma$ and
unweighted $L^2$ `eLpNorm`s. -/
@[simp, grind =]
lemma weightedSpaceLENorm_apply (γ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    weightedSpaceLENorm γ f =
      eLpNorm (fun v ↦ japaneseBracket v ^ γ * f v) 1 volume + eLpNorm f 2 volume := rfl

/-- Functional definition of `weightedSpaceLENorm` at weight exponent $\gamma$. -/
lemma weightedSpaceLENorm_def (γ : ℝ) :
    weightedSpaceLENorm (d := d) γ =
      fun f ↦ eLpNorm (fun v ↦ japaneseBracket v ^ γ * f v) 1 volume + eLpNorm f 2 volume := rfl

/-- Real-valued seminorm on $\mathcal{L}_\gamma(\mathbb{R}^d)$, summing the weighted $L^1_\gamma$
and unweighted $L^2$ `lpNorm`s. -/
noncomputable def weightedSpaceLNorm (γ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  lpNorm (fun v ↦ japaneseBracket v ^ γ * f v) 1 volume + lpNorm f 2 volume

/-- Pointwise formula for `weightedSpaceLNorm` as the sum of weighted $L^1_\gamma$ and
unweighted $L^2$ `lpNorm`s. -/
@[simp, grind =]
lemma weightedSpaceLNorm_apply (γ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    weightedSpaceLNorm γ f =
      lpNorm (fun v ↦ japaneseBracket v ^ γ * f v) 1 volume + lpNorm f 2 volume := rfl

/-- Functional definition of `weightedSpaceLNorm` at weight exponent $\gamma$. -/
lemma weightedSpaceLNorm_def (γ : ℝ) :
    weightedSpaceLNorm (d := d) γ =
      fun f ↦ lpNorm (fun v ↦ japaneseBracket v ^ γ * f v) 1 volume + lpNorm f 2 volume := rfl

/-- Weight-exponent monotonicity for `MemWeightedSpaceL`: if $\gamma_1 \le \gamma_2$, then
$\mathcal{L}_{\gamma_2}(\mathbb{R}^d) \subseteq \mathcal{L}_{\gamma_1}(\mathbb{R}^d)$. -/
theorem MemWeightedSpaceL.mono (hγ : γ₁ ≤ γ₂) (hf : MemWeightedSpaceL γ₂ f) :
    MemWeightedSpaceL γ₁ f := ⟨hf.1.mono hγ, hf.2⟩

/-- The zero function belongs to $\mathcal{L}_\gamma(\mathbb{R}^d)$ for every
$\gamma \in \mathbb{R}$. -/
lemma memWeightedSpaceL_zero (γ : ℝ) : MemWeightedSpaceL γ (0 : EuclideanSpace ℝ (Fin d) → ℝ) :=
  ⟨memWeightedL1_zero γ, MemLp.zero⟩

/-- Closure of `MemWeightedSpaceL` under pointwise addition. -/
lemma MemWeightedSpaceL.add (hf : MemWeightedSpaceL γ f) (hg : MemWeightedSpaceL γ g) :
    MemWeightedSpaceL γ (f + g) := ⟨hf.1.add hg.1, hf.2.add hg.2⟩

/-- Closure of `MemWeightedSpaceL` under pointwise negation. -/
lemma MemWeightedSpaceL.neg (hf : MemWeightedSpaceL γ f) : MemWeightedSpaceL γ (-f) :=
  ⟨hf.1.neg, hf.2.neg⟩

/-- Closure of `MemWeightedSpaceL` under pointwise subtraction. -/
lemma MemWeightedSpaceL.sub (hf : MemWeightedSpaceL γ f) (hg : MemWeightedSpaceL γ g) :
    MemWeightedSpaceL γ (f - g) := ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩

/-- Closure of `MemWeightedSpaceL` under scalar multiplication by $\mathbb{R}$. -/
lemma MemWeightedSpaceL.smul (c : ℝ) (hf : MemWeightedSpaceL γ f) :
    MemWeightedSpaceL γ (c • f) := ⟨hf.1.smul c, hf.2.const_smul c⟩

/-- Invariance of `MemWeightedSpaceL` under Lebesgue almost-everywhere equality. -/
lemma MemWeightedSpaceL.congr_ae (hf₁ : MemWeightedSpaceL γ f₁) (heq : f₁ =ᵐ[volume] f₂) :
    MemWeightedSpaceL γ f₂ := ⟨hf₁.1.congr_ae heq, hf₁.2.ae_eq heq⟩

/-- Every $f \in \mathcal{L}_\gamma(\mathbb{R}^d)$ has finite extended seminorm
`weightedSpaceLENorm`. -/
theorem MemWeightedSpaceL.weightedSpaceLENorm_lt_top (hf : MemWeightedSpaceL γ f) :
    weightedSpaceLENorm γ f < ⊤ :=
  ENNReal.add_lt_top.mpr ⟨(memLp_one_iff_integrable.mpr hf.1).eLpNorm_lt_top, hf.2.eLpNorm_lt_top⟩

/-- For $f \in \mathcal{L}_\gamma(\mathbb{R}^d)$, `weightedSpaceLNorm` equals the `ENNReal.toReal`
projection of `weightedSpaceLENorm`. -/
theorem MemWeightedSpaceL.weightedSpaceLNorm_eq_toReal (hf : MemWeightedSpaceL γ f) :
    weightedSpaceLNorm γ f = (weightedSpaceLENorm γ f).toReal := by
  have hlt := ENNReal.add_lt_top.mp hf.weightedSpaceLENorm_lt_top
  rw [weightedSpaceLNorm_apply, weightedSpaceLENorm_apply, ENNReal.toReal_add hlt.1.ne hlt.2.ne,
    lpNorm, lpNorm]

/-- Nonnegativity of `weightedSpaceLNorm` for every $\gamma \in \mathbb{R}$ and every profile
$f : \mathbb{R}^d \to \mathbb{R}$. -/
lemma weightedSpaceLNorm_nonneg (γ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ weightedSpaceLNorm γ f :=
  add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- Invariance of `weightedSpaceLENorm` under Lebesgue almost-everywhere equality. -/
lemma weightedSpaceLENorm_congr_ae (heq : f₁ =ᵐ[volume] f₂) :
    weightedSpaceLENorm γ f₁ = weightedSpaceLENorm γ f₂ := by
  have hw : (fun v ↦ japaneseBracket v ^ γ * f₁ v) =ᵐ[volume]
      fun v ↦ japaneseBracket v ^ γ * f₂ v := heq.mono fun _ hv ↦ by simp [hv]
  rw [weightedSpaceLENorm_apply, weightedSpaceLENorm_apply, eLpNorm_congr_ae hw,
    eLpNorm_congr_ae heq]

/-- Invariance of `weightedSpaceLNorm` under Lebesgue almost-everywhere equality. -/
lemma weightedSpaceLNorm_congr_ae (heq : f₁ =ᵐ[volume] f₂) :
    weightedSpaceLNorm γ f₁ = weightedSpaceLNorm γ f₂ := by
  have hw : (fun v ↦ japaneseBracket v ^ γ * f₁ v) =ᵐ[volume]
      fun v ↦ japaneseBracket v ^ γ * f₂ v := heq.mono fun _ hv ↦ by simp [hv]
  rw [weightedSpaceLNorm_apply, weightedSpaceLNorm_apply, lpNorm, lpNorm, lpNorm, lpNorm,
    eLpNorm_congr_ae hw, eLpNorm_congr_ae heq]

/-- Under eventual membership in `MemWeightedSpaceL`, convergence to $0$ in `weightedSpaceLNorm`
is equivalent to convergence to $0$ in the extended seminorm `weightedSpaceLENorm`. -/
theorem tendsto_weightedSpaceLNorm_nhds_zero_iff {α : Type*} {l : Filter α}
    {F : α → EuclideanSpace ℝ (Fin d) → ℝ} (hF : ∀ᶠ t in l, MemWeightedSpaceL γ (F t)) :
    Tendsto (fun t ↦ weightedSpaceLNorm γ (F t)) l (𝓝 0) ↔
      Tendsto (fun t ↦ weightedSpaceLENorm γ (F t)) l (𝓝 0) := by
  rw [tendsto_congr' (hF.mono fun _ ht ↦ ht.weightedSpaceLNorm_eq_toReal)]
  exact tendsto_toReal_nhds_zero_iff (hF.mono fun _ ht ↦ ht.weightedSpaceLENorm_lt_top)

/-- The absolute value of the total integral of any $f \in \mathcal{L}_1(\mathbb{R}^d)$ is
controlled by its $\mathcal{L}_1(\mathbb{R}^d)$ seminorm. -/
theorem abs_integral_le_weightedSpaceLNorm_one (hf : MemWeightedSpaceL 1 f) :
    |∫ v, f v| ≤ weightedSpaceLNorm 1 f := by
  have h1 : |∫ v, f v| ≤ ∫ v, ‖f v‖ := by
    rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm f
  have h2 : ∫ v, ‖f v‖ ≤ ∫ v, ‖japaneseBracket v ^ (1 : ℝ) * f v‖ := by
    refine integral_mono (hf.1.integrable zero_le_one).norm hf.1.norm fun v ↦ ?_
    rw [norm_mul, Real.rpow_one, Real.norm_of_nonneg (japaneseBracket_nonneg v)]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_japaneseBracket v)
  have h3 : ∫ v, ‖japaneseBracket v ^ (1 : ℝ) * f v‖ =
      lpNorm (fun v ↦ japaneseBracket v ^ (1 : ℝ) * f v) 1 volume := by
    rw [lpNorm, eLpNorm_one_eq_lintegral_eNorm (Integrable.aestronglyMeasurable hf.1)]
    exact integral_norm_eq_lintegral_eNorm (Integrable.aestronglyMeasurable hf.1)
  rw [weightedSpaceLNorm_apply, ← h3, lpNorm]
  exact (h1.trans h2).trans (le_add_of_nonneg_right ENNReal.toReal_nonneg)

end WeightedMomentSpaces

/-! ### Whole-space Sobolev space $H^1(\mathbb{R}^d)$ -/

section WholeSpaceSobolevH1

variable {d : ℕ} {f f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ}
  {g g₁ g₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Whole-space first-order Sobolev membership $f \in H^1(\mathbb{R}^d)$, defined via existence of
an $L^2(\mathbb{R}^d; \mathbb{R}^d)$ weak gradient satisfying `TauCeti.HasWeakFDerivOn` on
`(⊤ : Opens (EuclideanSpace ℝ (Fin d)))`. -/
def MemWholeSpaceSobolevH1 (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  MemLp f 2 volume ∧
    ∃ g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      TauCeti.HasWeakFDerivOn volume
          (⊤ : Opens (EuclideanSpace ℝ (Fin d))) f (fun x ↦ innerSL ℝ (g x)) ∧
        MemLp g 2 volume

/-- Definitional characterization of `MemWholeSpaceSobolevH1` as $L^2$ membership together with
existence of an $L^2$ weak gradient on `⊤`. -/
@[grind =]
lemma memWholeSpaceSobolevH1_iff :
    MemWholeSpaceSobolevH1 f ↔
      MemLp f 2 volume ∧
        ∃ g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
          TauCeti.HasWeakFDerivOn volume
              (⊤ : Opens (EuclideanSpace ℝ (Fin d))) f (fun x ↦ innerSL ℝ (g x)) ∧
            MemLp g 2 volume := Iff.rfl

/-- Canonical whole-space weak gradient representative $\nabla_v f : \mathbb{R}^d \to \mathbb{R}^d$
selected when $f$ admits a weak Fréchet derivative on `⊤`, and equal to $0$ otherwise. Any two weak
gradients of $f$ on $\mathbb{R}^d$ agree almost everywhere. -/
noncomputable def wholeSpaceWeakGradient (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : ∃ g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      TauCeti.HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) f
        (fun x ↦ innerSL ℝ (g x)) then Classical.choose h else 0

/-- Definitional unfolding of `wholeSpaceWeakGradient` via classical choice of a weak gradient on
`⊤`, defaulting to $0$ when none exists. -/
lemma wholeSpaceWeakGradient_def (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    wholeSpaceWeakGradient f = by
      classical
      exact if h : ∃ g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
          TauCeti.HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) f
            (fun x ↦ innerSL ℝ (g x)) then Classical.choose h else 0 := rfl

/-- Whenever $f$ admits a weak gradient on `⊤`, `wholeSpaceWeakGradient f` is a weak gradient of
$f$ on `⊤`. -/
lemma hasWeakFDerivOn_wholeSpaceWeakGradient
    (hw : TauCeti.HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) f
      (fun x ↦ innerSL ℝ (g x))) :
    TauCeti.HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) f
      (fun x ↦ innerSL ℝ (wholeSpaceWeakGradient f x)) := by
  have hex : ∃ g' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      TauCeti.HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) f
        (fun x ↦ innerSL ℝ (g' x)) := ⟨g, hw⟩
  have heq : wholeSpaceWeakGradient f = Classical.choose hex := by
    rw [wholeSpaceWeakGradient_def]
    exact @dite_eq_left_of_eq_true _ _ (Classical.propDecidable _) _ _ (eq_true hex)
  rw [heq]; exact Classical.choose_spec hex

/-- Any weak gradient $g$ of $f$ on $\mathbb{R}^d$ agrees almost everywhere with
`wholeSpaceWeakGradient`. -/
theorem wholeSpaceWeakGradient_ae_eq_of_hasWeakFDerivOn
    (hw : TauCeti.HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) f
      (fun x ↦ innerSL ℝ (g x))) :
    wholeSpaceWeakGradient f =ᵐ[volume] g := by
  have hderiv := (hasWeakFDerivOn_wholeSpaceWeakGradient hw).ae_eq hw
  rw [Opens.coe_top, Measure.restrict_univ] at hderiv
  exact hderiv.mono fun _ hx ↦ innerSL_inj.mp hx

/-- The canonical whole-space weak gradient of the zero function vanishes almost everywhere. -/
@[simp]
lemma wholeSpaceWeakGradient_zero_ae :
    wholeSpaceWeakGradient (0 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] 0 := by
  have hw : TauCeti.HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
      (0 : EuclideanSpace ℝ (Fin d) → ℝ) (fun _ ↦ innerSL ℝ (0 : EuclideanSpace ℝ (Fin d))) := by
    convert TauCeti.hasWeakFDerivOn_zero (μ := volume) (Ω := ⊤) (F := ℝ) using 1; ext; simp
  exact wholeSpaceWeakGradient_ae_eq_of_hasWeakFDerivOn hw

/-- For any $C^1$ profile $f : \mathbb{R}^d \to \mathbb{R}$, `wholeSpaceWeakGradient` agrees almost
everywhere with the classical Euclidean `gradient`. -/
theorem wholeSpaceWeakGradient_of_contDiff_ae (hf : ContDiff ℝ 1 f) :
    wholeSpaceWeakGradient f =ᵐ[volume] gradient f :=
  wholeSpaceWeakGradient_ae_eq_of_hasWeakFDerivOn
    (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn hf.contDiffOn)

/-- Every function in `MemWholeSpaceSobolevH1` belongs to $L^2(\mathbb{R}^d)$. -/
lemma MemWholeSpaceSobolevH1.memLp_two (hf : MemWholeSpaceSobolevH1 f) : MemLp f 2 volume := hf.1

/-- For every $f \in H^1(\mathbb{R}^d)$, `wholeSpaceWeakGradient f` satisfies
`TauCeti.HasWeakFDerivOn` on `⊤`. -/
lemma MemWholeSpaceSobolevH1.hasWeakFDerivOn_wholeSpaceWeakGradient
    (hf : MemWholeSpaceSobolevH1 f) :
    TauCeti.HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) f
      (fun x ↦ innerSL ℝ (wholeSpaceWeakGradient f x)) :=
  let ⟨_, _, hw, _⟩ := hf; TauCeti.PDE.hasWeakFDerivOn_wholeSpaceWeakGradient hw

/-- For every $f \in H^1(\mathbb{R}^d)$, `wholeSpaceWeakGradient f` belongs to
$L^2(\mathbb{R}^d; \mathbb{R}^d)$. -/
lemma MemWholeSpaceSobolevH1.memLp_wholeSpaceWeakGradient (hf : MemWholeSpaceSobolevH1 f) :
    MemLp (wholeSpaceWeakGradient f) 2 volume :=
  let ⟨_, _, hw, hg⟩ := hf; hg.ae_eq (wholeSpaceWeakGradient_ae_eq_of_hasWeakFDerivOn hw).symm

/-- Every $f \in H^1(\mathbb{R}^d)$ (`MemWholeSpaceSobolevH1`) lifts to an element of
`TauCeti.W1p volume ⊤ 2` whose value and gradient components agree almost everywhere with $f$ and
`wholeSpaceWeakGradient f`. -/
theorem MemWholeSpaceSobolevH1.exists_w1p (hf : MemWholeSpaceSobolevH1 f) :
    ∃ u : TauCeti.W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2,
      (TauCeti.W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] f ∧
        (TauCeti.W1p.gradient u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[volume]
          wholeSpaceWeakGradient f := by
  have hf_res : MemLp f 2 (volume.restrict (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) := by
    simpa using hf.memLp_two
  have hg_res : MemLp (wholeSpaceWeakGradient f) 2
      (volume.restrict (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) := by
    simpa using hf.memLp_wholeSpaceWeakGradient
  have hw : TauCeti.HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
      (hf_res.toLp f) (fun x ↦ innerSL ℝ (hg_res.toLp (wholeSpaceWeakGradient f) x)) :=
    (hf.hasWeakFDerivOn_wholeSpaceWeakGradient.congr_ae hf_res.coeFn_toLp.symm).congr_ae_deriv
      (hg_res.coeFn_toLp.mono fun _ hx ↦ by dsimp only; rw [hx])
  refine ⟨TauCeti.W1p.mk (hf_res.toLp f) (hg_res.toLp (wholeSpaceWeakGradient f)) hw, ?_, ?_⟩
  · rw [TauCeti.W1p.value_mk]
    simpa using hf_res.coeFn_toLp
  · rw [TauCeti.W1p.gradient_mk]
    simpa using hg_res.coeFn_toLp

/-- Conversely, the value representative of every element $u \in W^{1,2}(\mathbb{R}^d)$
(`TauCeti.W1p volume ⊤ 2`) satisfies `MemWholeSpaceSobolevH1`. -/
theorem memWholeSpaceSobolevH1_w1p_value
    (u : TauCeti.W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2) :
    MemWholeSpaceSobolevH1 (TauCeti.W1p.value u) :=
  ⟨TauCeti.W1p.memLp_value u, TauCeti.W1p.gradient u, TauCeti.W1p.hasWeakFDerivOn u, by
    simpa using Lp.memLp (TauCeti.W1p.gradient u)⟩

/-- Invariance of `MemWholeSpaceSobolevH1` under Lebesgue almost-everywhere equality. -/
lemma MemWholeSpaceSobolevH1.congr_ae (hf₁ : MemWholeSpaceSobolevH1 f₁) (heq : f₁ =ᵐ[volume] f₂) :
    MemWholeSpaceSobolevH1 f₂ :=
  let ⟨h₁, g, hw, hg⟩ := hf₁; ⟨h₁.ae_eq heq, g, hw.congr_ae (by simpa using heq), hg⟩

/-- Invariance of `wholeSpaceWeakGradient` (up to Lebesgue almost-everywhere equality) under
almost-everywhere equality of the input function. -/
lemma wholeSpaceWeakGradient_congr_ae (heq : f₁ =ᵐ[volume] f₂) :
    wholeSpaceWeakGradient f₁ =ᵐ[volume] wholeSpaceWeakGradient f₂ := by
  classical
  have heq_res : f₁ =ᵐ[volume.restrict (⊤ : Opens (EuclideanSpace ℝ (Fin d)))] f₂ := by
    simpa using heq
  by_cases h₁ : ∃ g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      TauCeti.HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) f₁
        (fun x ↦ innerSL ℝ (g x))
  · obtain ⟨g, hg⟩ := h₁
    exact (wholeSpaceWeakGradient_ae_eq_of_hasWeakFDerivOn hg).trans
      (wholeSpaceWeakGradient_ae_eq_of_hasWeakFDerivOn (hg.congr_ae heq_res)).symm
  · have h₂ : ¬∃ g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        TauCeti.HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) f₂
          (fun x ↦ innerSL ℝ (g x)) := fun ⟨g, hg⟩ ↦ h₁ ⟨g, hg.congr_ae heq_res.symm⟩
    have hz₁ : wholeSpaceWeakGradient f₁ = 0 := by
      rw [wholeSpaceWeakGradient_def]
      exact (@dite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h h₁
    have hz₂ : wholeSpaceWeakGradient f₂ = 0 := by
      rw [wholeSpaceWeakGradient_def]
      exact (@dite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h h₂
    rw [hz₁, hz₂]

/-- The zero function belongs to $H^1(\mathbb{R}^d)$. -/
lemma memWholeSpaceSobolevH1_zero : MemWholeSpaceSobolevH1 (0 : EuclideanSpace ℝ (Fin d) → ℝ) := by
  refine ⟨MemLp.zero, 0, ?_, MemLp.zero⟩
  convert TauCeti.hasWeakFDerivOn_zero (μ := volume) (Ω := ⊤) (F := ℝ) using 1; ext; simp

private lemma hasWeakFDerivOn_innerSL_add
    (hw₁ : TauCeti.HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) f₁
      (fun x ↦ innerSL ℝ (g₁ x)))
    (hw₂ : TauCeti.HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) f₂
      (fun x ↦ innerSL ℝ (g₂ x))) :
    TauCeti.HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) (f₁ + f₂)
      (fun x ↦ innerSL ℝ ((g₁ + g₂) x)) := by
  convert hw₁.add hw₂ using 1; ext; simp

private lemma hasWeakFDerivOn_innerSL_sub
    (hw₁ : TauCeti.HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) f₁
      (fun x ↦ innerSL ℝ (g₁ x)))
    (hw₂ : TauCeti.HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) f₂
      (fun x ↦ innerSL ℝ (g₂ x))) :
    TauCeti.HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) (f₁ - f₂)
      (fun x ↦ innerSL ℝ ((g₁ - g₂) x)) := by
  convert hw₁.sub hw₂ using 1; ext; simp

private lemma hasWeakFDerivOn_innerSL_smul (c : ℝ)
    (hw : TauCeti.HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) f
      (fun x ↦ innerSL ℝ (g x))) :
    TauCeti.HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) (c • f)
      (fun x ↦ innerSL ℝ ((c • g) x)) := by
  convert hw.const_smul c using 1; ext; simp

/-- Closure of `MemWholeSpaceSobolevH1` under pointwise addition. -/
lemma MemWholeSpaceSobolevH1.add (hf₁ : MemWholeSpaceSobolevH1 f₁)
    (hf₂ : MemWholeSpaceSobolevH1 f₂) : MemWholeSpaceSobolevH1 (f₁ + f₂) :=
  let ⟨h₁, g₁, hw₁, hg₁⟩ := hf₁; let ⟨h₂, g₂, hw₂, hg₂⟩ := hf₂
  ⟨h₁.add h₂, g₁ + g₂, hasWeakFDerivOn_innerSL_add hw₁ hw₂, hg₁.add hg₂⟩

/-- Closure of `MemWholeSpaceSobolevH1` under pointwise negation. -/
lemma MemWholeSpaceSobolevH1.neg (hf : MemWholeSpaceSobolevH1 f) : MemWholeSpaceSobolevH1 (-f) := by
  obtain ⟨h, g, hw, hg⟩ := hf
  exact ⟨h.neg, -g, by convert hw.neg using 1; ext; simp, hg.neg⟩

/-- Closure of `MemWholeSpaceSobolevH1` under pointwise subtraction. -/
lemma MemWholeSpaceSobolevH1.sub (hf₁ : MemWholeSpaceSobolevH1 f₁)
    (hf₂ : MemWholeSpaceSobolevH1 f₂) : MemWholeSpaceSobolevH1 (f₁ - f₂) := by
  simpa [sub_eq_add_neg] using hf₁.add hf₂.neg

/-- Closure of `MemWholeSpaceSobolevH1` under scalar multiplication by $\mathbb{R}$. -/
lemma MemWholeSpaceSobolevH1.smul (c : ℝ) (hf : MemWholeSpaceSobolevH1 f) :
    MemWholeSpaceSobolevH1 (c • f) :=
  let ⟨h, g, hw, hg⟩ := hf
  ⟨h.const_smul c, c • g, hasWeakFDerivOn_innerSL_smul c hw, hg.const_smul c⟩

/-- Additivity of `wholeSpaceWeakGradient` almost everywhere on `MemWholeSpaceSobolevH1`. -/
lemma wholeSpaceWeakGradient_add_ae (hf₁ : MemWholeSpaceSobolevH1 f₁)
    (hf₂ : MemWholeSpaceSobolevH1 f₂) :
    wholeSpaceWeakGradient (f₁ + f₂) =ᵐ[volume]
      wholeSpaceWeakGradient f₁ + wholeSpaceWeakGradient f₂ :=
  wholeSpaceWeakGradient_ae_eq_of_hasWeakFDerivOn
    (hasWeakFDerivOn_innerSL_add hf₁.hasWeakFDerivOn_wholeSpaceWeakGradient
      hf₂.hasWeakFDerivOn_wholeSpaceWeakGradient)

/-- Subtraction law for `wholeSpaceWeakGradient` almost everywhere on `MemWholeSpaceSobolevH1`. -/
lemma wholeSpaceWeakGradient_sub_ae (hf₁ : MemWholeSpaceSobolevH1 f₁)
    (hf₂ : MemWholeSpaceSobolevH1 f₂) :
    wholeSpaceWeakGradient (f₁ - f₂) =ᵐ[volume]
      wholeSpaceWeakGradient f₁ - wholeSpaceWeakGradient f₂ :=
  wholeSpaceWeakGradient_ae_eq_of_hasWeakFDerivOn
    (hasWeakFDerivOn_innerSL_sub hf₁.hasWeakFDerivOn_wholeSpaceWeakGradient
      hf₂.hasWeakFDerivOn_wholeSpaceWeakGradient)

/-- Homogeneity of `wholeSpaceWeakGradient` almost everywhere under scalar multiplication on
`MemWholeSpaceSobolevH1`. -/
lemma wholeSpaceWeakGradient_smul_ae (c : ℝ) (hf : MemWholeSpaceSobolevH1 f) :
    wholeSpaceWeakGradient (c • f) =ᵐ[volume] c • wholeSpaceWeakGradient f :=
  wholeSpaceWeakGradient_ae_eq_of_hasWeakFDerivOn
    (hasWeakFDerivOn_innerSL_smul c hf.hasWeakFDerivOn_wholeSpaceWeakGradient)

end WholeSpaceSobolevH1

/-! ### Parabolic initial space $X_d = \mathcal{L}_1(\mathbb{R}^d) \cap H^1(\mathbb{R}^d)$ -/

section ParabolicInitialSpace

variable {d : ℕ} {f f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Whole-space initial regularity predicate $f \in \mathcal{L}_1(\mathbb{R}^d) \cap
H^1(\mathbb{R}^d)$ for divergence-form parabolic Cauchy problems with first-moment control. -/
def MemParabolicInitialSpace (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  MemWeightedSpaceL 1 f ∧ MemWholeSpaceSobolevH1 f

/-- Definitional characterization of `MemParabolicInitialSpace` as
$\mathcal{L}_1(\mathbb{R}^d) \cap H^1(\mathbb{R}^d)$. -/
@[simp, grind =]
lemma memParabolicInitialSpace_iff :
    MemParabolicInitialSpace f ↔ MemWeightedSpaceL 1 f ∧ MemWholeSpaceSobolevH1 f := Iff.rfl

/-- Extended $\mathbb{R}_{\ge 0}^\infty$-valued seminorm on $X_d = \mathcal{L}_1(\mathbb{R}^d)
\cap H^1(\mathbb{R}^d)$, guarded to evaluate to $\top$ outside `MemWholeSpaceSobolevH1` so
finiteness characterizes `MemParabolicInitialSpace`. -/
noncomputable def parabolicInitialSpaceENorm (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ := by
  classical
  exact if MemWholeSpaceSobolevH1 f then
    weightedSpaceLENorm 1 f + eLpNorm (wholeSpaceWeakGradient f) 2 volume else ⊤

/-- Definitional unfolding of `parabolicInitialSpaceENorm` with its `MemWholeSpaceSobolevH1`
guard. -/
lemma parabolicInitialSpaceENorm_def (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    parabolicInitialSpaceENorm f = by
      classical
      exact if MemWholeSpaceSobolevH1 f then
        weightedSpaceLENorm 1 f + eLpNorm (wholeSpaceWeakGradient f) 2 volume else ⊤ := rfl

/-- Real-valued seminorm $\|f\|_{\mathcal{L}_1} + \|\nabla_v f\|_{L^2}$ on $X_d =
\mathcal{L}_1(\mathbb{R}^d) \cap H^1(\mathbb{R}^d)$. -/
noncomputable def parabolicInitialSpaceNorm (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  weightedSpaceLNorm 1 f + lpNorm (wholeSpaceWeakGradient f) 2 volume

/-- Pointwise formula for `parabolicInitialSpaceNorm` as
$\|f\|_{\mathcal{L}_1} + \|\nabla_v f\|_{L^2}$. -/
@[simp, grind =]
lemma parabolicInitialSpaceNorm_apply (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    parabolicInitialSpaceNorm f =
      weightedSpaceLNorm 1 f + lpNorm (wholeSpaceWeakGradient f) 2 volume := rfl

/-- Functional definition of `parabolicInitialSpaceNorm`. -/
lemma parabolicInitialSpaceNorm_def :
    parabolicInitialSpaceNorm (d := d) =
      fun f ↦ weightedSpaceLNorm 1 f + lpNorm (wholeSpaceWeakGradient f) 2 volume := rfl

/-- Invariance of `MemParabolicInitialSpace` under Lebesgue almost-everywhere equality. -/
lemma MemParabolicInitialSpace.congr_ae (hf₁ : MemParabolicInitialSpace f₁)
    (heq : f₁ =ᵐ[volume] f₂) : MemParabolicInitialSpace f₂ :=
  ⟨hf₁.1.congr_ae heq, hf₁.2.congr_ae heq⟩

/-- The zero function belongs to $X_d = \mathcal{L}_1(\mathbb{R}^d) \cap H^1(\mathbb{R}^d)$. -/
lemma memParabolicInitialSpace_zero :
    MemParabolicInitialSpace (0 : EuclideanSpace ℝ (Fin d) → ℝ) :=
  ⟨memWeightedSpaceL_zero 1, memWholeSpaceSobolevH1_zero⟩

/-- Closure of `MemParabolicInitialSpace` under pointwise addition. -/
lemma MemParabolicInitialSpace.add (hf₁ : MemParabolicInitialSpace f₁)
    (hf₂ : MemParabolicInitialSpace f₂) : MemParabolicInitialSpace (f₁ + f₂) :=
  ⟨hf₁.1.add hf₂.1, hf₁.2.add hf₂.2⟩

/-- Closure of `MemParabolicInitialSpace` under pointwise negation. -/
lemma MemParabolicInitialSpace.neg (hf : MemParabolicInitialSpace f) :
    MemParabolicInitialSpace (-f) := ⟨hf.1.neg, hf.2.neg⟩

/-- Closure of `MemParabolicInitialSpace` under pointwise subtraction. -/
lemma MemParabolicInitialSpace.sub (hf₁ : MemParabolicInitialSpace f₁)
    (hf₂ : MemParabolicInitialSpace f₂) : MemParabolicInitialSpace (f₁ - f₂) :=
  ⟨hf₁.1.sub hf₂.1, hf₁.2.sub hf₂.2⟩

/-- Closure of `MemParabolicInitialSpace` under scalar multiplication by $\mathbb{R}$. -/
lemma MemParabolicInitialSpace.smul (c : ℝ) (hf : MemParabolicInitialSpace f) :
    MemParabolicInitialSpace (c • f) := ⟨hf.1.smul c, hf.2.smul c⟩

/-- Finiteness of `parabolicInitialSpaceENorm` characterizes `MemParabolicInitialSpace` without
junk-value collapse. -/
theorem memParabolicInitialSpace_iff_enorm_lt_top :
    MemParabolicInitialSpace f ↔ parabolicInitialSpaceENorm f < ⊤ := by
  classical
  rw [parabolicInitialSpaceENorm_def]
  by_cases hH1 : MemWholeSpaceSobolevH1 f
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hH1 h, ENNReal.add_lt_top]
    refine ⟨fun hf ↦ ⟨hf.1.weightedSpaceLENorm_lt_top,
      hf.2.memLp_wholeSpaceWeakGradient.eLpNorm_lt_top⟩, fun ⟨hw, _⟩ ↦ ?_⟩
    rw [weightedSpaceLENorm_apply, ENNReal.add_lt_top] at hw
    exact ⟨⟨memLp_one_iff_integrable.mp ((memLp_iff_eLpNorm_of_ne_zero one_ne_zero).mpr hw.1),
      hH1.memLp_two⟩, hH1⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hH1]
    exact ⟨fun hf ↦ absurd hf.2 hH1, fun h ↦ absurd h (lt_irrefl ⊤)⟩

/-- For $f \in X_d$, `parabolicInitialSpaceNorm` equals the `ENNReal.toReal` projection of
`parabolicInitialSpaceENorm`. -/
theorem MemParabolicInitialSpace.parabolicInitialSpaceNorm_eq_toReal
    (hf : MemParabolicInitialSpace f) :
    parabolicInitialSpaceNorm f = (parabolicInitialSpaceENorm f).toReal := by
  classical
  have h1 := hf.1.weightedSpaceLENorm_lt_top
  have h2 := hf.2.memLp_wholeSpaceWeakGradient.eLpNorm_lt_top
  rw [parabolicInitialSpaceNorm_apply, parabolicInitialSpaceENorm_def,
    ite_eq_left_iff.mpr fun h ↦ absurd hf.2 h, ENNReal.toReal_add h1.ne h2.ne,
    hf.1.weightedSpaceLNorm_eq_toReal, lpNorm]

/-- Nonnegativity of `parabolicInitialSpaceNorm` for every profile
$f : \mathbb{R}^d \to \mathbb{R}$. -/
lemma parabolicInitialSpaceNorm_nonneg (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ parabolicInitialSpaceNorm f :=
  add_nonneg (weightedSpaceLNorm_nonneg 1 f) ENNReal.toReal_nonneg

/-- Invariance of `parabolicInitialSpaceNorm` under Lebesgue almost-everywhere equality. -/
lemma parabolicInitialSpaceNorm_congr_ae (heq : f₁ =ᵐ[volume] f₂) :
    parabolicInitialSpaceNorm f₁ = parabolicInitialSpaceNorm f₂ := by
  rw [parabolicInitialSpaceNorm_apply, parabolicInitialSpaceNorm_apply,
    weightedSpaceLNorm_congr_ae heq, lpNorm, lpNorm,
    eLpNorm_congr_ae (wholeSpaceWeakGradient_congr_ae heq)]

/-- Invariance of `parabolicInitialSpaceENorm` under Lebesgue almost-everywhere equality. -/
lemma parabolicInitialSpaceENorm_congr_ae (heq : f₁ =ᵐ[volume] f₂) :
    parabolicInitialSpaceENorm f₁ = parabolicInitialSpaceENorm f₂ := by
  classical
  rw [parabolicInitialSpaceENorm_def, parabolicInitialSpaceENorm_def]
  by_cases h₁ : MemWholeSpaceSobolevH1 f₁
  · have h₂ : MemWholeSpaceSobolevH1 f₂ := h₁.congr_ae heq
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h₁ h, ite_eq_left_iff.mpr fun h ↦ absurd h₂ h,
      weightedSpaceLENorm_congr_ae heq, eLpNorm_congr_ae (wholeSpaceWeakGradient_congr_ae heq)]
  · have h₂ : ¬MemWholeSpaceSobolevH1 f₂ := fun h ↦ h₁ (h.congr_ae heq.symm)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h₁, ite_eq_right_iff.mpr fun h ↦ absurd h h₂]

/-- Triangle inequality for `parabolicInitialSpaceNorm` on `MemParabolicInitialSpace`. -/
theorem parabolicInitialSpaceNorm_add_le (hf : MemParabolicInitialSpace f)
    (hg : MemParabolicInitialSpace g) :
    parabolicInitialSpaceNorm (f + g) ≤
      parabolicInitialSpaceNorm f + parabolicInitialSpaceNorm g := by
  classical
  have he_le : parabolicInitialSpaceENorm (f + g) ≤
      parabolicInitialSpaceENorm f + parabolicInitialSpaceENorm g := by
    have hfg := hf.add hg
    rw [parabolicInitialSpaceENorm_def, parabolicInitialSpaceENorm_def,
      parabolicInitialSpaceENorm_def, ite_eq_left_iff.mpr fun h ↦ absurd hfg.2 h,
      ite_eq_left_iff.mpr fun h ↦ absurd hf.2 h, ite_eq_left_iff.mpr fun h ↦ absurd hg.2 h,
      weightedSpaceLENorm_apply, weightedSpaceLENorm_apply, weightedSpaceLENorm_apply,
      eLpNorm_congr_ae (wholeSpaceWeakGradient_add_ae hf.2 hg.2),
      show (fun v ↦ japaneseBracket v ^ (1 : ℝ) * (f + g) v) =
        (fun v ↦ japaneseBracket v ^ (1 : ℝ) * f v) + fun v ↦ japaneseBracket v ^ (1 : ℝ) * g v
        from funext fun _ ↦ mul_add _ _ _]
    have h1 := eLpNorm_add_le (f := fun v ↦ japaneseBracket v ^ (1 : ℝ) * f v)
      (g := fun v ↦ japaneseBracket v ^ (1 : ℝ) * g v) (μ := volume) le_rfl
    have h2 := eLpNorm_add_le (f := f) (g := g) (μ := volume) (p := 2) one_le_two
    have h3 := eLpNorm_add_le (f := wholeSpaceWeakGradient f)
      (g := wholeSpaceWeakGradient g) (μ := volume) (p := 2) one_le_two
    calc
      _ ≤ ((eLpNorm (fun v ↦ japaneseBracket v ^ (1 : ℝ) * f v) 1 volume +
              eLpNorm (fun v ↦ japaneseBracket v ^ (1 : ℝ) * g v) 1 volume) +
            (eLpNorm f 2 volume + eLpNorm g 2 volume)) +
          (eLpNorm (wholeSpaceWeakGradient f) 2 volume +
            eLpNorm (wholeSpaceWeakGradient g) 2 volume) := add_le_add (add_le_add h1 h2) h3
      _ = _ := by ac_rfl
  have hf_fin := (memParabolicInitialSpace_iff_enorm_lt_top.mp hf).ne
  have hg_fin := (memParabolicInitialSpace_iff_enorm_lt_top.mp hg).ne
  rw [(hf.add hg).parabolicInitialSpaceNorm_eq_toReal, hf.parabolicInitialSpaceNorm_eq_toReal,
    hg.parabolicInitialSpaceNorm_eq_toReal, ← ENNReal.toReal_add hf_fin hg_fin]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf_fin, hg_fin⟩) he_le

/-- Under eventual membership in `MemParabolicInitialSpace`, convergence to $0$ in
`parabolicInitialSpaceNorm` is equivalent to convergence to $0$ in `parabolicInitialSpaceENorm`. -/
theorem tendsto_parabolicInitialSpaceNorm_nhds_zero_iff {α : Type*} {l : Filter α}
    {F : α → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ∀ᶠ t in l, MemParabolicInitialSpace (F t)) :
    Tendsto (parabolicInitialSpaceNorm ∘ F) l (𝓝 0) ↔
      Tendsto (parabolicInitialSpaceENorm ∘ F) l (𝓝 0) := by
  change Tendsto (fun t ↦ parabolicInitialSpaceNorm (F t)) l (𝓝 0) ↔
    Tendsto (fun t ↦ parabolicInitialSpaceENorm (F t)) l (𝓝 0)
  rw [tendsto_congr' (hF.mono fun _ ht ↦ ht.parabolicInitialSpaceNorm_eq_toReal)]
  exact tendsto_toReal_nhds_zero_iff
    (hF.mono fun _ ht ↦ memParabolicInitialSpace_iff_enorm_lt_top.mp ht)

/-- Equivalence for $\gamma \ge 0$ between Japanese-bracket weighted $L^2$ integrability
$\langle v \rangle^{\gamma/2} g \in L^2(\mathbb{R}^d; \mathbb{R}^d)$ and separate $L^2$
integrability of $g$ and $\|v\|^{\gamma/2} g$. -/
theorem memLp_japaneseBracket_rpow_smul_iff {γ : ℝ} (hγ : 0 ≤ γ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    MemLp (fun v ↦ (japaneseBracket v ^ (γ / 2)) • g v) 2 volume ↔
      MemLp g 2 volume ∧ MemLp (fun v ↦ (‖v‖ ^ (γ / 2)) • g v) 2 volume := by
  have hγ2 : 0 ≤ γ / 2 := div_nonneg hγ zero_le_two
  constructor
  · intro hg_w
    have haesm_g : AEStronglyMeasurable g volume := by
      have heq : g = fun v ↦ (japaneseBracket v ^ (γ / 2))⁻¹ •
          ((japaneseBracket v ^ (γ / 2)) • g v) := by
        ext1 v
        exact (inv_smul_smul₀ (Real.rpow_pos_of_pos (japaneseBracket_pos v) _).ne' (g v)).symm
      rw [heq]
      exact ((continuous_japaneseBracket_rpow (γ / 2)).inv₀
        fun v ↦ (Real.rpow_pos_of_pos (japaneseBracket_pos v) _).ne').aestronglyMeasurable.smul
          hg_w.aestronglyMeasurable
    refine ⟨hg_w.norm.mono' haesm_g (Eventually.of_forall fun v ↦ ?_),
      hg_w.norm.mono' ((continuous_norm.rpow_const fun _ ↦ Or.inr hγ2).aestronglyMeasurable.smul
        haesm_g) (Eventually.of_forall fun v ↦ ?_)⟩
    · rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg v) _)]
      exact le_mul_of_one_le_left (norm_nonneg _)
        (Real.one_le_rpow (one_le_japaneseBracket v) hγ2)
    · rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg v) _),
        Real.norm_of_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg v) _)]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (norm_nonneg v) (norm_le_japaneseBracket v) hγ2) (norm_nonneg _)
  · rintro ⟨hg0, hgm⟩
    refine ((hg0.norm.add hgm.norm).const_mul ((2 : ℝ) ^ (γ / 4))).mono'
      ((continuous_japaneseBracket_rpow (γ / 2)).aestronglyMeasurable.smul
        hg0.aestronglyMeasurable) (Eventually.of_forall fun v ↦ ?_)
    have hv_upper : japaneseBracket v ^ (γ / 2) ≤ (2 : ℝ) ^ (γ / 4) * (1 + ‖v‖ ^ (γ / 2)) := by
      have hbr : japaneseBracket v ^ (γ / 2) = (1 + ‖v‖ ^ 2) ^ (γ / 4) := by
        rw [japaneseBracket_apply, Real.sqrt_eq_rpow,
          ← Real.rpow_mul (add_nonneg zero_le_one (sq_nonneg ‖v‖))]; congr 1; ring
      rw [hbr]
      rcases le_or_gt ‖v‖ 1 with hv | hv
      · have hsq : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
        exact (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)).trans
          (le_mul_of_one_le_right (by positivity)
            (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg v) _)))
      · have hsq : 1 ≤ ‖v‖ ^ 2 := by nlinarith
        have h1 : (1 + ‖v‖ ^ 2) ^ (γ / 4) ≤ (2 * ‖v‖ ^ 2) ^ (γ / 4) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
        have h2 : (2 * ‖v‖ ^ 2) ^ (γ / 4) = (2 : ℝ) ^ (γ / 4) * ‖v‖ ^ (γ / 2) := by
          rw [Real.mul_rpow (by positivity) (sq_nonneg ‖v‖), ← Real.rpow_two,
            ← Real.rpow_mul (norm_nonneg v)]; ring_nf
        exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    simp only [Pi.add_apply, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg v) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg v) _)]
    calc
      japaneseBracket v ^ (γ / 2) * ‖g v‖
          ≤ ((2 : ℝ) ^ (γ / 4) * (1 + ‖v‖ ^ (γ / 2))) * ‖g v‖ :=
        mul_le_mul_of_nonneg_right hv_upper (norm_nonneg _)
      _ = (2 : ℝ) ^ (γ / 4) * (‖g v‖ + ‖v‖ ^ (γ / 2) * ‖g v‖) := by ring

end ParabolicInitialSpace

/-! ### Rotational invariance and Gaussian witnesses -/

section RotationalInvarianceAndGaussianWitnesses

variable {d : ℕ}

/-- Orthogonal $\mathrm{O}(d)$ rotational invariance predicate $f(R v) = f(v)$ for scalar profiles
$f : \mathbb{R}^d \to \mathbb{R}$. -/
def IsRotationallyInvariantProfile (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)), f (R v) = f v

/-- Definitional characterization of `IsRotationallyInvariantProfile` as invariance under every
linear isometry equivalence of $\mathbb{R}^d$. -/
@[grind =]
lemma isRotationallyInvariantProfile_iff {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsRotationallyInvariantProfile f ↔
      ∀ (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
        (v : EuclideanSpace ℝ (Fin d)), f (R v) = f v := Iff.rfl

/-- Characterization of $\mathrm{O}(d)$ rotational invariance as dependence solely on the
Euclidean norm. -/
theorem isRotationallyInvariantProfile_iff_norm_eq {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsRotationallyInvariantProfile f ↔
      ∀ x y : EuclideanSpace ℝ (Fin d), ‖x‖ = ‖y‖ → f x = f y := by
  refine ⟨fun hf x y hxy ↦ ?_, fun hf R v ↦ hf (R v) v (R.norm_map v)⟩
  by_cases hx : x = 0
  · subst hx; have hy : y = 0 := norm_eq_zero.mp (by simpa using hxy.symm); rw [hy]
  · have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hx_mem : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      simp [norm_smul, inv_mul_cancel₀ hr_pos.ne']
    have hy_mem : ‖x‖⁻¹ • y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      simp [norm_smul, ← hxy, inv_mul_cancel₀ hr_pos.ne']
    obtain ⟨R, hR⟩ := MulAction.exists_smul_eq
      (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
      (⟨‖x‖⁻¹ • x, hx_mem⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
      ⟨‖x‖⁻¹ • y, hy_mem⟩
    have hR_val : R (‖x‖⁻¹ • x) = ‖x‖⁻¹ • y := by
      simpa only [LinearIsometryEquiv.coe_smul_unitSphere] using congrArg Subtype.val hR
    have hRx : R x = y := by
      calc R x = R (‖x‖ • (‖x‖⁻¹ • x)) := by rw [smul_inv_smul₀ hr_pos.ne']
        _ = ‖x‖ • R (‖x‖⁻¹ • x) := map_smul R ‖x‖ _
        _ = y := by rw [hR_val, smul_inv_smul₀ hr_pos.ne']
    rw [← hRx]; exact (hf R x).symm

/-- Radial Gaussian profile $f(v) = c e^{-b \|v\|^2}$ on $\mathbb{R}^d$. -/
noncomputable def wholeSpaceGaussian (c b : ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  c * Real.exp (-b * ‖v‖ ^ 2)

/-- Pointwise evaluation formula for `wholeSpaceGaussian`: $f(v) = c e^{-b \|v\|^2}$. -/
@[simp, grind =]
lemma wholeSpaceGaussian_apply (c b : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    wholeSpaceGaussian c b v = c * Real.exp (-b * ‖v‖ ^ 2) := rfl

/-- Functional definition of `wholeSpaceGaussian` at amplitude $c$ and decay rate $b$. -/
lemma wholeSpaceGaussian_def (c b : ℝ) :
    wholeSpaceGaussian (d := d) c b = fun v ↦ c * Real.exp (-b * ‖v‖ ^ 2) := rfl

/-- Nonnegativity of `wholeSpaceGaussian c b` whenever $c \ge 0$. -/
lemma wholeSpaceGaussian_nonneg {c : ℝ} (hc : 0 ≤ c) (b : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ wholeSpaceGaussian c b v := mul_nonneg hc (Real.exp_nonneg _)

/-- Every `wholeSpaceGaussian` profile is $\mathrm{O}(d)$-invariant. -/
theorem isRotationallyInvariantProfile_wholeSpaceGaussian (c b : ℝ) :
    IsRotationallyInvariantProfile (wholeSpaceGaussian (d := d) c b) := fun _ _ ↦ by simp

/-- Negative witness for `IsRotationallyInvariantProfile` in positive dimension $d \ge 1$:
the first coordinate projection $v \mapsto v_0$ is not $\mathrm{O}(d)$-invariant. -/
theorem not_isRotationallyInvariantProfile_coord_zero [NeZero d] :
    ¬IsRotationallyInvariantProfile (fun v : EuclideanSpace ℝ (Fin d) ↦ v (0 : Fin d)) := by
  intro h
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) 1
  have hneg := h (LinearIsometryEquiv.neg ℝ) e0
  have h1 : e0 (0 : Fin d) = 1 := by simp [e0]
  have h2 : (LinearIsometryEquiv.neg ℝ e0) (0 : Fin d) = -1 := by simp [e0]
  linarith

/-- Smoothness ($C^\infty$) of `wholeSpaceGaussian c b` on $\mathbb{R}^d$ for all
$c, b \in \mathbb{R}$. -/
lemma contDiff_wholeSpaceGaussian (c b : ℝ) :
    ContDiff ℝ ∞ (wholeSpaceGaussian (d := d) c b) := by
  have heq : wholeSpaceGaussian (d := d) c b =
      fun v : EuclideanSpace ℝ (Fin d) ↦ c * Real.exp (-b * ⟪v, v⟫_ℝ) := by
    ext v; rw [wholeSpaceGaussian_apply, real_inner_self_eq_norm_sq]
  rw [heq]
  exact contDiff_const.mul ((contDiff_const.mul (contDiff_id.inner ℝ contDiff_id)).exp)

private lemma integrable_exp_neg_mul_sq_norm {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-b * ‖v‖ ^ 2)) volume := by
  have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := EuclideanSpace ℝ (Fin d)) (show 0 < (b : ℂ).re from hb) 0 0
  refine hc.norm.congr (Eventually.of_forall fun v ↦ ?_)
  dsimp only
  have hexp : -(b : ℂ) * (‖v‖ : ℂ) ^ 2 + 0 * (⟪(0 : EuclideanSpace ℝ (Fin d)), v⟫_ℝ : ℂ) =
      ((-b * ‖v‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hexp, Complex.norm_exp_ofReal]

/-- Weighted $L^1_\gamma(\mathbb{R}^d)$ integrability of `wholeSpaceGaussian c b` for all
$\gamma, c \in \mathbb{R}$ and $b > 0$. -/
lemma memWeightedL1_wholeSpaceGaussian (γ c : ℝ) {b : ℝ} (hb : 0 < b) :
    MemWeightedL1 γ (wholeSpaceGaussian (d := d) c b) := by
  set k : ℕ := Nat.ceil (max (γ / 2) 0)
  have hk_ge : γ / 2 ≤ (k : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
  have hb2 : 0 < b / 2 := half_pos hb
  set C : ℝ := |c| * ((k.factorial : ℝ) / (b / 2) ^ k * Real.exp (b / 2))
  refine ((integrable_exp_neg_mul_sq_norm (d := d) hb2).const_mul C).mono'
    ((continuous_japaneseBracket_rpow γ).aestronglyMeasurable.mul
      (contDiff_wholeSpaceGaussian c b).continuous.aestronglyMeasurable)
    (Eventually.of_forall fun v ↦ ?_)
  rw [wholeSpaceGaussian_apply, norm_mul, norm_mul,
    Real.norm_of_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg v) γ),
    Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have h1 : japaneseBracket v ^ γ ≤ (1 + ‖v‖ ^ 2) ^ k := by
    rw [japaneseBracket_apply, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (add_nonneg zero_le_one (sq_nonneg ‖v‖)),
      show (1 / 2 : ℝ) * γ = γ / 2 by ring, ← Real.rpow_natCast (1 + ‖v‖ ^ 2) k]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖v‖]) hk_ge
  have h2 : (1 + ‖v‖ ^ 2) ^ k ≤
      ((k.factorial : ℝ) / (b / 2) ^ k * Real.exp (b / 2)) * Real.exp ((b / 2) * ‖v‖ ^ 2) := by
    have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hmul : (b / 2) ^ k * (1 + ‖v‖ ^ 2) ^ k ≤
        (k.factorial : ℝ) * Real.exp ((b / 2) * (1 + ‖v‖ ^ 2)) := by
      rw [← mul_pow]
      exact ((div_le_iff₀ hfac).mp
        (Real.pow_div_factorial_le_exp ((b / 2) * (1 + ‖v‖ ^ 2)) (by positivity) k)).trans_eq
        (mul_comm _ _)
    have hdiv : (1 + ‖v‖ ^ 2) ^ k ≤
        ((k.factorial : ℝ) / (b / 2) ^ k) * Real.exp ((b / 2) * (1 + ‖v‖ ^ 2)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hb2 k), mul_comm]; exact hmul
    refine hdiv.trans_eq ?_; rw [mul_add, mul_one, Real.exp_add]; ring
  calc japaneseBracket v ^ γ * (|c| * Real.exp (-b * ‖v‖ ^ 2))
      = |c| * (japaneseBracket v ^ γ * Real.exp (-b * ‖v‖ ^ 2)) := by ring
    _ ≤ |c| * ((((k.factorial : ℝ) / (b / 2) ^ k * Real.exp (b / 2)) *
          Real.exp ((b / 2) * ‖v‖ ^ 2)) * Real.exp (-b * ‖v‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_nonneg _))
          (abs_nonneg c)
    _ = C * (Real.exp ((b / 2) * ‖v‖ ^ 2) * Real.exp (-b * ‖v‖ ^ 2)) := by
        simp only [C]; ring
    _ = C * Real.exp (-(b / 2) * ‖v‖ ^ 2) := by rw [← Real.exp_add]; congr 2; ring

/-- Explicit Lebesgue integral of `wholeSpaceGaussian c b` for $b > 0$:
$\int_{\mathbb{R}^d} c e^{-b \|v\|^2} \, dv = c (\pi / b)^{d / 2}$. -/
lemma integral_wholeSpaceGaussian (c : ℝ) {b : ℝ} (hb : 0 < b) :
    (∫ v : EuclideanSpace ℝ (Fin d), wholeSpaceGaussian c b v) =
      c * (Real.pi / b) ^ ((d : ℝ) / 2) := by
  simp only [wholeSpaceGaussian_apply, integral_const_mul]
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb, finrank_euclideanSpace_fin]

/-- A radial Gaussian `wholeSpaceGaussian c b` with $c \ne 0$ and $b > 0$ does not vanish almost
everywhere. -/
lemma not_ae_eq_zero_wholeSpaceGaussian {c b : ℝ} (hc : c ≠ 0) (hb : 0 < b) :
    ¬(wholeSpaceGaussian (d := d) c b =ᵐ[volume] 0) := by
  intro h0
  have hint0 : (∫ v : EuclideanSpace ℝ (Fin d), wholeSpaceGaussian c b v) = 0 := by
    rw [integral_congr_ae h0]; simp
  rw [integral_wholeSpaceGaussian c hb] at hint0
  exact mul_ne_zero hc (Real.rpow_pos_of_pos (div_pos Real.pi_pos hb) _).ne' hint0

/-- Square-integrability ($L^2(\mathbb{R}^d)$) of `wholeSpaceGaussian c b` for all
$c \in \mathbb{R}$ and $b > 0$. -/
lemma memLp_two_wholeSpaceGaussian (c : ℝ) {b : ℝ} (hb : 0 < b) :
    MemLp (wholeSpaceGaussian (d := d) c b) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm
    (contDiff_wholeSpaceGaussian c b).continuous.aestronglyMeasurable]
  have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖wholeSpaceGaussian c b v‖ ^ 2) =
      wholeSpaceGaussian (c ^ 2) (2 * b) := by
    ext v; rw [wholeSpaceGaussian_apply, wholeSpaceGaussian_apply, Real.norm_eq_abs, sq_abs,
      mul_pow, ← Real.exp_natCast_mul]; congr 2; ring
  rw [heq]
  exact (memWeightedL1_wholeSpaceGaussian 0 (c ^ 2) (mul_pos two_pos hb)).integrable le_rfl

/-- Positive witness for `MemWeightedSpaceL`: every radial Gaussian $c e^{-b \|v\|^2}$ with
$b > 0$ belongs to $\mathcal{L}_\gamma(\mathbb{R}^d)$ for all $\gamma \in \mathbb{R}$. -/
theorem memWeightedSpaceL_wholeSpaceGaussian (γ c : ℝ) {b : ℝ} (hb : 0 < b) :
    MemWeightedSpaceL γ (wholeSpaceGaussian (d := d) c b) :=
  ⟨memWeightedL1_wholeSpaceGaussian γ c hb, memLp_two_wholeSpaceGaussian c hb⟩

/-- Fréchet derivative of `wholeSpaceGaussian c b` at any $v \in \mathbb{R}^d$. -/
lemma hasFDerivAt_wholeSpaceGaussian (c b : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (wholeSpaceGaussian c b)
      ((-2 * b * wholeSpaceGaussian c b v) • innerSL ℝ v) v := by
  have hnsq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ -b * ‖w‖ ^ 2)
      ((-2 * b) • innerSL ℝ v) v := by
    have h0 := ((hasFDerivAt_id v).norm_sq).const_mul (-b)
    rw [← Nat.cast_smul_eq_nsmul ℝ 2, smul_smul] at h0
    refine h0.congr_fderiv ?_; congr 1; ring
  refine ((hnsq.exp).const_mul c).congr_fderiv ?_
  rw [smul_smul, smul_smul]; congr 1; rw [wholeSpaceGaussian_apply]; ring

/-- Classical Euclidean gradient of `wholeSpaceGaussian c b`: $\nabla f(v) = (-2 b f(v)) v$. -/
lemma gradient_wholeSpaceGaussian (c b : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    gradient (wholeSpaceGaussian c b) v = (-2 * b * wholeSpaceGaussian c b v) • v := by
  refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
  convert hasFDerivAt_wholeSpaceGaussian c b v using 1
  ext w; simp [InnerProductSpace.toDual_apply_apply]

/-- Positive witness for `MemWholeSpaceSobolevH1`: every radial Gaussian $c e^{-b \|v\|^2}$ with
$b > 0$ belongs to $H^1(\mathbb{R}^d)$. -/
theorem memWholeSpaceSobolevH1_wholeSpaceGaussian (c : ℝ) {b : ℝ} (hb : 0 < b) :
    MemWholeSpaceSobolevH1 (wholeSpaceGaussian (d := d) c b) := by
  refine ⟨memLp_two_wholeSpaceGaussian c hb, gradient (wholeSpaceGaussian c b),
    TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn
      ((contDiff_wholeSpaceGaussian c b).of_le (by simp)).contDiffOn, ?_⟩
  have hcont_grad : Continuous (gradient (wholeSpaceGaussian (d := d) c b)) := by
    rw [show gradient (wholeSpaceGaussian (d := d) c b) =
        fun v ↦ (-2 * b * wholeSpaceGaussian c b v) • v from
      funext fun v ↦ gradient_wholeSpaceGaussian c b v]
    exact (continuous_const.mul (contDiff_wholeSpaceGaussian c b).continuous).smul continuous_id
  rw [memLp_two_iff_integrable_sq_norm hcont_grad.aestronglyMeasurable]
  refine ((memWeightedL1_wholeSpaceGaussian 2 1 (mul_pos two_pos hb)).const_mul
      (4 * b ^ 2 * c ^ 2)).mono'
    (hcont_grad.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), gradient_wholeSpaceGaussian, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, wholeSpaceGaussian_apply, wholeSpaceGaussian_apply,
    japaneseBracket_rpow_two]
  have hexp2 : Real.exp (-b * ‖v‖ ^ 2) ^ 2 = Real.exp (-(2 * b) * ‖v‖ ^ 2) := by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  calc (-2 * b * (c * Real.exp (-b * ‖v‖ ^ 2))) ^ 2 * ‖v‖ ^ 2
      = (4 * b ^ 2 * c ^ 2) * (‖v‖ ^ 2 * Real.exp (-(2 * b) * ‖v‖ ^ 2)) := by rw [← hexp2]; ring
    _ ≤ (4 * b ^ 2 * c ^ 2) * ((1 + ‖v‖ ^ 2) * (1 * Real.exp (-(2 * b) * ‖v‖ ^ 2))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.exp_nonneg _)

/-- Positive witness for `MemParabolicInitialSpace`: every radial Gaussian $c e^{-b \|v\|^2}$
with $b > 0$ belongs to $X_d = \mathcal{L}_1(\mathbb{R}^d) \cap H^1(\mathbb{R}^d)$. -/
theorem memParabolicInitialSpace_wholeSpaceGaussian (c : ℝ) {b : ℝ} (hb : 0 < b) :
    MemParabolicInitialSpace (wholeSpaceGaussian (d := d) c b) :=
  ⟨memWeightedSpaceL_wholeSpaceGaussian 1 c hb, memWholeSpaceSobolevH1_wholeSpaceGaussian c hb⟩

private lemma not_memLp_two_const_one [NeZero d] :
    ¬MemLp (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) 2 volume := by
  intro hlp
  rw [memLp_const_iff ENNReal.ofNat_ne_top] at hlp
  rcases hlp with hzero | hfin
  · exact one_ne_zero hzero
  · have : Infinite (EuclideanSpace ℝ (Fin d)) :=
      Module.Free.infinite ℝ (EuclideanSpace ℝ (Fin d))
    exact not_lt_of_ge (by simp : (⊤ : ℝ≥0∞) ≤ volume (Set.univ : Set (EuclideanSpace ℝ (Fin d))))
      hfin

/-- Negative witness for `MemWeightedSpaceL` in positive dimension $d \ge 1$: the constant
profile $1$ does not belong to $\mathcal{L}_\gamma(\mathbb{R}^d)$ since $1 \notin
L^2(\mathbb{R}^d)$. -/
theorem not_memWeightedSpaceL_const_one [NeZero d] (γ : ℝ) :
    ¬MemWeightedSpaceL γ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) :=
  fun h ↦ not_memLp_two_const_one h.2

/-- Negative witness for `MemWholeSpaceSobolevH1` in positive dimension $d \ge 1$: the constant
profile $1$ does not belong to $H^1(\mathbb{R}^d)$. -/
theorem not_memWholeSpaceSobolevH1_const_one [NeZero d] :
    ¬MemWholeSpaceSobolevH1 (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) :=
  fun h ↦ not_memLp_two_const_one h.memLp_two

/-- Negative witness for `MemParabolicInitialSpace` in positive dimension $d \ge 1$: the constant
profile $1$ does not belong to $\mathcal{L}_1(\mathbb{R}^d) \cap H^1(\mathbb{R}^d)$. -/
theorem not_memParabolicInitialSpace_const_one [NeZero d] :
    ¬MemParabolicInitialSpace (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) :=
  fun h ↦ not_memWeightedSpaceL_const_one 1 h.1

end RotationalInvarianceAndGaussianWitnesses

end TauCeti.PDE
