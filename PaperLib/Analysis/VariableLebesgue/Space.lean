/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.VariableLebesgue.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Vector-Valued Variable Exponent Lebesgue Spaces, Embeddings, and Duality

Vector-valued variable exponent Lebesgue spaces $L^{q(\cdot)}(\Omega; F)$ on
`EuclideanSpace ℝ (Fin n)` with Lebesgue measure `MeasureTheory.volume` and normed target space
`F`, proved under standard Lean axioms:

- **Vector modular and Luxemburg norm**: `varVecModular`, `varVecLpNorm`, `MemVarLpVec`,
  scalar reduction, scaling, zero/a.e.-zero equivalence, finiteness characterization, and
  Minkowski's inequality (`varVecLpNorm_add_le`) for $q \in \mathscr{P}_1(\mathbb{R}^n)$.
- **Normed quotient space `VarLpVec q Ω F`**: `AEEqFun` equivalence classes with `AddCommGroup`,
  `Module ℝ`, `NormedAddCommGroup`, and `NormedSpace ℝ` under `[Fact (MemP1 q)]`, plus
  `VarLpVec.ofMemLpTop` on finite-measure domains.
- **Embeddings, duality, Young pairing, and $L^2$ modular convergence**: `memLp_one_of_memVarLpVec`,
  `memLp_two_of_memVarLpVec`, `VarLpVec.toLpTwoL`, `memVarLpVec_conjExponent_of_memLp_two`,
  `VarLpVec.ofLpTwoConjL`, `integrable_inner_of_memVarLpVec`, and
  `tendsto_lintegral_sq_of_tendsto_varVecModular`.
- **Non-vacuity witness**: $q(x) = 2 + (1 + \|x\|^2)^{-1}$ on `Metric.ball 0 1` in $\mathbb{R}^2$
  with target $F = \mathbb{R}^2$.

## Main declarations

- `MeasureTheory.VariableLebesgue.varVecModular`, `MeasureTheory.VariableLebesgue.varVecLpNorm`,
  `MeasureTheory.VariableLebesgue.MemVarLpVec`,
  `MeasureTheory.VariableLebesgue.varVecLpNorm_add_le`,
  `MeasureTheory.VariableLebesgue.varVecLpNorm_smul`,
  `MeasureTheory.VariableLebesgue.varVecLpNorm_lt_top_iff`,
  `MeasureTheory.VariableLebesgue.varVecLpNorm_eq_zero_iff_ae_eq_zero`,
  `MeasureTheory.VariableLebesgue.VarLpVec`, `MeasureTheory.VariableLebesgue.VarLpVec.ext`,
  `MeasureTheory.VariableLebesgue.VarLpVec.ofMemLpTop`,
  `MeasureTheory.VariableLebesgue.memLp_one_of_memVarLpVec`,
  `MeasureTheory.VariableLebesgue.memLp_two_of_memVarLpVec`,
  `MeasureTheory.VariableLebesgue.VarLpVec.toLpTwoL`,
  `MeasureTheory.VariableLebesgue.memVarLpVec_conjExponent_of_memLp_two`,
  `MeasureTheory.VariableLebesgue.VarLpVec.ofLpTwoConjL`,
  `MeasureTheory.VariableLebesgue.integrable_inner_of_memVarLpVec`,
  `MeasureTheory.VariableLebesgue.tendsto_lintegral_sq_of_tendsto_varVecModular`.

## References

* Adriana Aragon, Julian Fernandez Bonder, Diana Rubio, *Effective numerical computation of
  $p(x)-$Laplace equations in 2D*, arXiv:2204.08054 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MeasureTheory.VariableLebesgue

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

/-! ### Vector-valued variable modulars, Luxemburg norms, and membership -/

section VectorModular

variable {n : ℕ} {q : EuclideanSpace ℝ (Fin n) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {F : Type*}

/-- Vector-valued variable exponent modular
$\varrho_{q(\cdot),\Omega}(f) = \int_\Omega \|f(x)\|^{q(x)}\,dx$. -/
noncomputable def varVecModular [NormedAddCommGroup F] (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → F) : ℝ≥0∞ :=
  ∫⁻ x in Ω, ENNReal.ofReal ‖f x‖ ^ q x

/-- Definitional unfolding of `varVecModular`. -/
lemma varVecModular_def [NormedAddCommGroup F] (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → F) :
    varVecModular q Ω f = ∫⁻ x in Ω, ENNReal.ofReal ‖f x‖ ^ q x := rfl

/-- Reduction of `varVecModular` to the scalar variable modular of `fun x ↦ ‖f x‖`. -/
lemma varVecModular_eq_varModular_norm [NormedAddCommGroup F] (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → F) :
    varVecModular q Ω f = varModular q Ω (fun x ↦ ‖f x‖) := by
  rw [varVecModular_def, varModular_def]
  exact lintegral_congr fun x ↦ by simp [abs_of_nonneg (norm_nonneg _)]

/-- Compatibility between `varVecModular` and `varModular` for real-valued functions. -/
@[simp] lemma varVecModular_real_eq_varModular (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    varVecModular q Ω f = varModular q Ω f := rfl

/-- Zero modular lemma for vector-valued functions when $q(x) > 0$ everywhere. -/
@[simp] lemma varVecModular_zero [NormedAddCommGroup F] (hq : ∀ x, 0 < q x) :
    varVecModular q Ω (0 : EuclideanSpace ℝ (Fin n) → F) = 0 := by
  simp [varVecModular, ENNReal.zero_rpow_of_pos (hq _)]

/-- Negation invariance of `varVecModular`. -/
@[simp] lemma varVecModular_neg [NormedAddCommGroup F] (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → F) :
    varVecModular q Ω (-f) = varVecModular q Ω f := by simp [varVecModular]

/-- Pointwise norm monotonicity of `varVecModular` when $q \ge 0$. -/
lemma varVecModular_mono [NormedAddCommGroup F] {G : Type*} [NormedAddCommGroup G]
    (hq : ∀ x, 0 ≤ q x) {f₁ : EuclideanSpace ℝ (Fin n) → F}
    {f₂ : EuclideanSpace ℝ (Fin n) → G} (hfg : ∀ x, ‖f₁ x‖ ≤ ‖f₂ x‖) :
    varVecModular q Ω f₁ ≤ varVecModular q Ω f₂ :=
  lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hfg x)) (hq x)

/-- Almost-everywhere congruence of `varVecModular` on $\Omega$. -/
lemma varVecModular_congr_ae [NormedAddCommGroup F] {f₁ f₂ : EuclideanSpace ℝ (Fin n) → F}
    (hfg : f₁ =ᵐ[volume.restrict Ω] f₂) : varVecModular q Ω f₁ = varVecModular q Ω f₂ :=
  lintegral_congr_ae (hfg.mono fun x hx ↦ by simp [hx])

/-- Vector-valued variable exponent Luxemburg (quasi-)norm $\|f\|_{L^{q(\cdot)}(\Omega; F)}$. -/
noncomputable def varVecLpNorm [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : EuclideanSpace ℝ (Fin n) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → F) : ℝ≥0∞ :=
  sInf {η : ℝ≥0∞ | 0 < η ∧ η < ⊤ ∧ varVecModular q Ω (fun x ↦ η.toReal⁻¹ • f x) ≤ 1}

/-- Definitional unfolding of `varVecLpNorm`. -/
lemma varVecLpNorm_def [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : EuclideanSpace ℝ (Fin n) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → F) :
    varVecLpNorm q Ω f = sInf {η : ℝ≥0∞ |
      0 < η ∧ η < ⊤ ∧ varVecModular q Ω (fun x ↦ η.toReal⁻¹ • f x) ≤ 1} := rfl

/-- Reduction of `varVecLpNorm` to `varLpNorm` of `fun x ↦ ‖f x‖`. -/
lemma varVecLpNorm_eq_varLpNorm_norm [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : EuclideanSpace ℝ (Fin n) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → F) :
    varVecLpNorm q Ω f = varLpNorm q Ω (fun x ↦ ‖f x‖) := by
  rw [varVecLpNorm_def, varLpNorm_def]; congr 1; ext η
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [varVecModular_eq_varModular_norm, varModular_congr_ae
    (f₁ := fun x ↦ ‖η.toReal⁻¹ • f x‖) (f₂ := fun x ↦ ‖f x‖ / η.toReal)
    (Eventually.of_forall fun x ↦ by dsimp; rw [norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg), inv_mul_eq_div])]

/-- Compatibility between `varVecLpNorm` and `varLpNormENNReal` of `ENNReal.ofReal ‖f x‖`. -/
lemma varVecLpNorm_eq_varLpNormENNReal [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : EuclideanSpace ℝ (Fin n) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → F) :
    varVecLpNorm q Ω f = varLpNormENNReal q Ω (fun x ↦ ENNReal.ofReal ‖f x‖) := by
  rw [varVecLpNorm_eq_varLpNorm_norm, ← varLpNormENNReal_ofReal_abs]
  simp_rw [abs_of_nonneg (norm_nonneg _)]

/-- Compatibility between `varVecLpNorm` and `varLpNorm` for real-valued functions. -/
@[simp] lemma varVecLpNorm_real_eq_varLpNorm (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    varVecLpNorm q Ω f = varLpNorm q Ω f := by
  rw [varVecLpNorm_eq_varLpNorm_norm, ← varLpNormENNReal_ofReal_abs, ← varLpNormENNReal_ofReal_abs]
  simp [Real.norm_eq_abs]

/-- Upper bound on `varVecLpNorm` from an admissible parameter $\eta \in (0, \infty)$. -/
lemma varVecLpNorm_le_of_varVecModular_le_one [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin n) → F} {η : ℝ≥0∞} (hη0 : 0 < η) (hηtop : η < ⊤)
    (hmod : varVecModular q Ω (fun x ↦ η.toReal⁻¹ • f x) ≤ 1) : varVecLpNorm q Ω f ≤ η :=
  sInf_le ⟨hη0, hηtop, hmod⟩

private lemma varVecLpNorm_le_ofReal [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin n) → F} {η : ℝ} (hη : 0 < η)
    (hmod : varVecModular q Ω (fun x ↦ η⁻¹ • f x) ≤ 1) :
    varVecLpNorm q Ω f ≤ ENNReal.ofReal η :=
  varVecLpNorm_le_of_varVecModular_le_one (ENNReal.ofReal_pos.mpr hη) ENNReal.ofReal_lt_top
    (by simpa [ENNReal.toReal_ofReal hη.le] using hmod)

/-- Zero Luxemburg norm for vector-valued functions when $q(x) > 0$ everywhere. -/
@[simp] lemma varVecLpNorm_zero [NormedAddCommGroup F] [NormedSpace ℝ F] (hq : ∀ x, 0 < q x) :
    varVecLpNorm q Ω (0 : EuclideanSpace ℝ (Fin n) → F) = 0 := by
  have h0 : (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖(0 : EuclideanSpace ℝ (Fin n) → F) x‖) = 0 := by
    ext; simp
  rw [varVecLpNorm_eq_varLpNorm_norm, h0]; exact varLpNorm_zero hq

/-- Negation invariance of `varVecLpNorm`. -/
@[simp] lemma varVecLpNorm_neg [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : EuclideanSpace ℝ (Fin n) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → F) : varVecLpNorm q Ω (-f) = varVecLpNorm q Ω f := by
  simp [varVecLpNorm_eq_varLpNorm_norm]

/-- Positive homogeneity of `varVecLpNorm` under real scalar multiplication. -/
@[simp] theorem varVecLpNorm_smul [NormedAddCommGroup F] [NormedSpace ℝ F] (hq : ∀ x, 0 < q x)
    (c : ℝ) (f : EuclideanSpace ℝ (Fin n) → F) :
    varVecLpNorm q Ω (c • f) = ENNReal.ofReal |c| * varVecLpNorm q Ω f := by
  rw [varVecLpNorm_eq_varLpNormENNReal, varVecLpNorm_eq_varLpNormENNReal,
    ← varLpNormENNReal_const_mul hq ENNReal.ofReal_ne_top]
  congr 1; funext x; simp [norm_smul, ENNReal.ofReal_mul (abs_nonneg c)]

/-- Pointwise norm monotonicity of `varVecLpNorm` when $q \ge 0$. -/
lemma varVecLpNorm_mono [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hq : ∀ x, 0 ≤ q x) {f₁ : EuclideanSpace ℝ (Fin n) → F}
    {f₂ : EuclideanSpace ℝ (Fin n) → G} (hfg : ∀ x, ‖f₁ x‖ ≤ ‖f₂ x‖) :
    varVecLpNorm q Ω f₁ ≤ varVecLpNorm q Ω f₂ := by
  rw [varVecLpNorm_eq_varLpNormENNReal, varVecLpNorm_eq_varLpNormENNReal]
  exact varLpNormENNReal_mono hq fun x ↦ ENNReal.ofReal_le_ofReal (hfg x)

/-- Almost-everywhere congruence of `varVecLpNorm` on $\Omega$. -/
lemma varVecLpNorm_congr_ae [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → F} (hfg : f₁ =ᵐ[volume.restrict Ω] f₂) :
    varVecLpNorm q Ω f₁ = varVecLpNorm q Ω f₂ := by
  rw [varVecLpNorm_eq_varLpNormENNReal, varVecLpNorm_eq_varLpNormENNReal]
  exact varLpNormENNReal_congr_ae (hfg.mono fun x hx ↦ by simp [hx])

/-- Membership predicate for $L^{q(\cdot)}(\Omega; F)$. -/
def MemVarLpVec [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : EuclideanSpace ℝ (Fin n) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → F) : Prop :=
  AEStronglyMeasurable f (volume.restrict Ω) ∧
    ∃ η : ℝ, 0 < η ∧ varVecModular q Ω (fun x ↦ η⁻¹ • f x) < ⊤

/-- Definitional unfolding of `MemVarLpVec`. -/
lemma memVarLpVec_def [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : EuclideanSpace ℝ (Fin n) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → F) :
    MemVarLpVec q Ω f = (AEStronglyMeasurable f (volume.restrict Ω) ∧
      ∃ η : ℝ, 0 < η ∧ varVecModular q Ω (fun x ↦ η⁻¹ • f x) < ⊤) := rfl

/-- Characterization of `MemVarLpVec`. -/
@[simp, grind =] lemma memVarLpVec_iff [NormedAddCommGroup F] [NormedSpace ℝ F]
    {q : EuclideanSpace ℝ (Fin n) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → F} :
    MemVarLpVec q Ω f ↔ AEStronglyMeasurable f (volume.restrict Ω) ∧
      ∃ η : ℝ, 0 < η ∧ varVecModular q Ω (fun x ↦ η⁻¹ • f x) < ⊤ := Iff.rfl

/-- Compatibility between `MemVarLpVec` and `MemVarLp` for real-valued functions. -/
lemma memVarLpVec_real_iff_memVarLp (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    MemVarLpVec q Ω f ↔ MemVarLp q Ω f := by
  rw [memVarLpVec_def, memVarLp_def]
  simp_rw [varVecModular_real_eq_varModular, smul_eq_mul, div_eq_inv_mul]

/-- Reduction of `MemVarLpVec` to scalar `MemVarLp` of `fun x ↦ ‖f x‖`. -/
lemma memVarLpVec_iff_memVarLp_norm [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin n) → F} :
    MemVarLpVec q Ω f ↔
      AEStronglyMeasurable f (volume.restrict Ω) ∧ MemVarLp q Ω (fun x ↦ ‖f x‖) := by
  refine ⟨fun ⟨hf, η, hη, hmod⟩ ↦ ⟨hf, hf.norm, η, hη, ?_⟩,
    fun ⟨hf, _, η, hη, hmod⟩ ↦ ⟨hf, η, hη, ?_⟩⟩
  · rw [varVecModular_eq_varModular_norm] at hmod
    exact (varModular_congr_ae (f₁ := fun x ↦ ‖f x‖ / η) (f₂ := fun x ↦ ‖η⁻¹ • f x‖)
      (Eventually.of_forall fun x ↦ by dsimp; rw [norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hη.le), inv_mul_eq_div])).trans_lt hmod
  · rw [varVecModular_eq_varModular_norm]
    exact (varModular_congr_ae (f₁ := fun x ↦ ‖η⁻¹ • f x‖) (f₂ := fun x ↦ ‖f x‖ / η)
      (Eventually.of_forall fun x ↦ by dsimp; rw [norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hη.le), inv_mul_eq_div])).trans_lt hmod

/-- Almost-everywhere congruence invariance of `MemVarLpVec`. -/
lemma MemVarLpVec.congr_ae [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → F} (hf₁ : MemVarLpVec q Ω f₁)
    (hfg : f₁ =ᵐ[volume.restrict Ω] f₂) : MemVarLpVec q Ω f₂ := by
  obtain ⟨hm, η, hη, hmod⟩ := hf₁
  exact ⟨hm.congr hfg, η, hη, (varVecModular_congr_ae (f₁ := fun x ↦ η⁻¹ • f₂ x)
    (f₂ := fun x ↦ η⁻¹ • f₁ x) (hfg.symm.mono fun x hx ↦ by dsimp; rw [hx])).trans_lt hmod⟩

/-- For $q \in \mathscr{P}_0(\mathbb{R}^n)$ and a.e. strongly measurable $f$, finiteness of
$\|f\|_{L^{q(\cdot)}(\Omega; F)}$ is equivalent to `MemVarLpVec q Ω f`. -/
theorem varVecLpNorm_lt_top_iff [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin n) → F} (hq : MemP0 q)
    (hf : AEStronglyMeasurable f (volume.restrict Ω)) :
    varVecLpNorm q Ω f < ⊤ ↔ MemVarLpVec q Ω f := by
  rw [varVecLpNorm_eq_varLpNorm_norm, ← memVarLp_iff_varLpNorm_lt_top hq hf.norm,
    memVarLpVec_iff_memVarLp_norm]
  exact ⟨fun h ↦ ⟨hf, h⟩, fun h ↦ h.2⟩

private lemma aemeasurable_ofReal_norm_rpow [NormedAddCommGroup F] (hq : Measurable q)
    {f : EuclideanSpace ℝ (Fin n) → F} (hf : AEStronglyMeasurable f (volume.restrict Ω)) :
    AEMeasurable (fun x ↦ ENNReal.ofReal ‖f x‖ ^ q x) (volume.restrict Ω) :=
  (hf.norm.aemeasurable.ennreal_ofReal).pow hq.aemeasurable

private lemma ennreal_le_of_forall_pos_le_add' {a b : ℝ≥0∞} (hb : b ≠ ⊤)
    (h : ∀ ε : ℝ, 0 < ε → a ≤ b + ENNReal.ofReal ε) : a ≤ b := by
  have htop : ∀ ε : ℝ, b + ENNReal.ofReal ε ≠ ⊤ := fun _ ↦
    ENNReal.add_ne_top.mpr ⟨hb, ENNReal.ofReal_ne_top⟩
  rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top (htop 1) (h 1 one_pos)),
    ← ENNReal.ofReal_toReal hb]
  refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  have hm := ENNReal.toReal_mono (htop ε) (h ε hε)
  rwa [ENNReal.toReal_add hb ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le] at hm

/-- Minkowski's triangle inequality for `varVecLpNorm` when $q \in \mathscr{P}_1(\mathbb{R}^n)$. -/
theorem varVecLpNorm_add_le [NormedAddCommGroup F] [NormedSpace ℝ F] (hq : MemP1 q)
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → F} (hf₁ : AEStronglyMeasurable f₁ (volume.restrict Ω)) :
    varVecLpNorm q Ω (f₁ + f₂) ≤ varVecLpNorm q Ω f₁ + varVecLpNorm q Ω f₂ := by
  set N₁ := varVecLpNorm q Ω f₁; set N₂ := varVecLpNorm q Ω f₂
  by_cases htop : N₁ = ⊤ ∨ N₂ = ⊤
  · rcases htop with h | h <;> simp [h]
  push Not at htop
  refine ennreal_le_of_forall_pos_le_add' (ENNReal.add_ne_top.mpr htop) fun ε hε ↦ ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨η₁, ⟨hη₁0, hη₁top, hmod₁⟩, hη₁_lt⟩ := sInf_lt_iff.mp
    (ENNReal.lt_add_right htop.1 (ENNReal.ofReal_pos.mpr hε2).ne')
  obtain ⟨η₂, ⟨hη₂0, hη₂top, hmod₂⟩, hη₂_lt⟩ := sInf_lt_iff.mp
    (ENNReal.lt_add_right htop.2 (ENNReal.ofReal_pos.mpr hε2).ne')
  set a₁ := η₁.toReal; set a₂ := η₂.toReal
  have ha₁ : 0 < a₁ := ENNReal.toReal_pos hη₁0.ne' hη₁top.ne
  have ha₂ : 0 < a₂ := ENNReal.toReal_pos hη₂0.ne' hη₂top.ne
  set a := a₁ + a₂; have ha : 0 < a := add_pos ha₁ ha₂
  set w₁ := ENNReal.ofReal (a₁ / a); set w₂ := ENNReal.ofReal (a₂ / a)
  have hw : w₁ + w₂ = 1 := by
    rw [← ENNReal.ofReal_add (div_nonneg ha₁.le ha.le) (div_nonneg ha₂.le ha.le),
      ← add_div, div_self ha.ne', ENNReal.ofReal_one]
  have hpt : ∀ x, ENNReal.ofReal ‖a⁻¹ • (f₁ x + f₂ x)‖ ^ q x ≤
      w₁ * ENNReal.ofReal ‖a₁⁻¹ • f₁ x‖ ^ q x +
        w₂ * ENNReal.ofReal ‖a₂⁻¹ • f₂ x‖ ^ q x := fun x ↦ by
    have hnorm : ENNReal.ofReal ‖a⁻¹ • (f₁ x + f₂ x)‖ ≤
        w₁ * ENNReal.ofReal ‖a₁⁻¹ • f₁ x‖ + w₂ * ENNReal.ofReal ‖a₂⁻¹ • f₂ x‖ := by
      rw [← ENNReal.ofReal_mul (div_nonneg ha₁.le ha.le),
        ← ENNReal.ofReal_mul (div_nonneg ha₂.le ha.le), ← ENNReal.ofReal_add
          (mul_nonneg (div_nonneg ha₁.le ha.le) (norm_nonneg _))
          (mul_nonneg (div_nonneg ha₂.le ha.le) (norm_nonneg _))]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le),
        Real.norm_of_nonneg (inv_nonneg.mpr ha₁.le), Real.norm_of_nonneg (inv_nonneg.mpr ha₂.le)]
      calc a⁻¹ * ‖f₁ x + f₂ x‖ ≤ a⁻¹ * (‖f₁ x‖ + ‖f₂ x‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.mpr ha.le)
        _ = (a₁ / a) * (a₁⁻¹ * ‖f₁ x‖) + (a₂ / a) * (a₂⁻¹ * ‖f₂ x‖) := by
            field_simp [ha.ne', ha₁.ne', ha₂.ne']
    exact (ENNReal.rpow_le_rpow hnorm (zero_le_one.trans (hq.one_le x))).trans
      (ENNReal.rpow_arith_mean_le_arith_mean2_rpow w₁ w₂ _ _ hw (hq.one_le x))
  have haemeas₁ : AEMeasurable (fun x ↦ w₁ * ENNReal.ofReal ‖a₁⁻¹ • f₁ x‖ ^ q x)
      (volume.restrict Ω) :=
    aemeasurable_const.mul (aemeasurable_ofReal_norm_rpow hq.1 (hf₁.const_smul a₁⁻¹))
  have hmod_sum : varVecModular q Ω (fun x ↦ a⁻¹ • (f₁ x + f₂ x)) ≤ 1 := by
    calc varVecModular q Ω (fun x ↦ a⁻¹ • (f₁ x + f₂ x))
        ≤ ∫⁻ x in Ω, (w₁ * ENNReal.ofReal ‖a₁⁻¹ • f₁ x‖ ^ q x +
            w₂ * ENNReal.ofReal ‖a₂⁻¹ • f₂ x‖ ^ q x) := lintegral_mono hpt
      _ = w₁ * varVecModular q Ω (fun x ↦ a₁⁻¹ • f₁ x) +
            w₂ * varVecModular q Ω (fun x ↦ a₂⁻¹ • f₂ x) := by
          rw [lintegral_add_left' haemeas₁, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, varVecModular_def, varVecModular_def]
      _ ≤ w₁ * 1 + w₂ * 1 := add_le_add (mul_le_mul_right hmod₁ _) (mul_le_mul_right hmod₂ _)
      _ = 1 := by simp [hw]
  calc varVecLpNorm q Ω (f₁ + f₂) ≤ ENNReal.ofReal a := varVecLpNorm_le_ofReal ha hmod_sum
    _ = η₁ + η₂ := by rw [ENNReal.ofReal_add ha₁.le ha₂.le, ENNReal.ofReal_toReal hη₁top.ne,
        ENNReal.ofReal_toReal hη₂top.ne]
    _ ≤ (N₁ + ENNReal.ofReal (ε / 2)) + (N₂ + ENNReal.ofReal (ε / 2)) :=
        add_le_add hη₁_lt.le hη₂_lt.le
    _ = (N₁ + N₂) + (ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2)) := by ring
    _ = N₁ + N₂ + ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add hε2.le hε2.le, add_halves]

/-- Characterization of zero Luxemburg norm as almost-everywhere vanishing on $\Omega$. -/
theorem varVecLpNorm_eq_zero_iff_ae_eq_zero [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hq : MemP0 q) {f : EuclideanSpace ℝ (Fin n) → F}
    (hf : AEStronglyMeasurable f (volume.restrict Ω)) :
    varVecLpNorm q Ω f = 0 ↔ f =ᵐ[volume.restrict Ω] 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ (varVecLpNorm_congr_ae h0).trans (varVecLpNorm_zero hq.pos)⟩
  have hmeas_seq : ∀ m : ℕ, (volume.restrict Ω) {x | ((m : ℝ) + 1)⁻¹ ≤ ‖f x‖} = 0 := fun m ↦ by
    set δ : ℝ := ((m : ℝ) + 1)⁻¹; have hδ : 0 < δ := by positivity
    refine le_antisymm (ennreal_le_of_forall_pos_le_add' ENNReal.zero_ne_top fun ε hε ↦ ?_) zero_le
    rw [zero_add]; have hN1 : 1 ≤ max 1 (ε⁻¹ ^ (expInfUniv q)⁻¹) := le_max_left _ _
    set N : ℝ := max 1 (ε⁻¹ ^ (expInfUniv q)⁻¹); have hN : 0 < N := zero_lt_one.trans_le hN1
    obtain ⟨η, ⟨hη0, hηtop, hmod⟩, hηlt⟩ := sInf_lt_iff.mp
      (by rw [h0]; exact ENNReal.ofReal_pos.mpr (div_pos hδ hN) :
        varVecLpNorm q Ω f < ENNReal.ofReal (δ / N))
    have hηr : 0 < η.toReal := ENNReal.toReal_pos hη0.ne' hηtop.ne
    have hη_le : η.toReal ≤ δ / N := (ENNReal.ofReal_le_ofReal_iff (div_pos hδ hN).le).mp
      ((ENNReal.ofReal_toReal hηtop.ne).symm ▸ hηlt.le)
    have hsub : {x | δ ≤ ‖f x‖} ⊆
        {x | ENNReal.ofReal (N ^ expInfUniv q) ≤ ENNReal.ofReal ‖η.toReal⁻¹ • f x‖ ^ q x} :=
      fun x hx ↦ by
        have hNle : N ≤ ‖η.toReal⁻¹ • f x‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hηr.le), inv_mul_eq_div,
            le_div_iff₀ hηr]
          exact (mul_le_mul_of_nonneg_left hη_le hN.le).trans
            ((mul_div_cancel₀ δ hN.ne').le.trans hx)
        rw [← ENNReal.ofReal_rpow_of_nonneg hN.le hq.2.1.le]
        exact (ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_ofReal.mpr hN1)
          (hq.expInfUniv_le x)).trans
          (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hNle) (hq.pos x).le)
    have hpt : ENNReal.ofReal (N ^ expInfUniv q) * (volume.restrict Ω) {x | δ ≤ ‖f x‖} ≤ 1 :=
      ((mul_le_mul_right (measure_mono hsub) _).trans (mul_meas_ge_le_lintegral₀
        (aemeasurable_ofReal_norm_rpow hq.1 (hf.const_smul η.toReal⁻¹)) _)).trans
        (by simpa [varVecModular_def] using hmod)
    have hNpow : 0 < ENNReal.ofReal (N ^ expInfUniv q) :=
      ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hN _)
    have hle_inv : (volume.restrict Ω) {x | δ ≤ ‖f x‖} ≤ (ENNReal.ofReal (N ^ expInfUniv q))⁻¹ :=
      calc (volume.restrict Ω) {x | δ ≤ ‖f x‖}
          = (ENNReal.ofReal (N ^ expInfUniv q))⁻¹ *
              (ENNReal.ofReal (N ^ expInfUniv q) * (volume.restrict Ω) {x | δ ≤ ‖f x‖}) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hNpow.ne' ENNReal.ofReal_ne_top, one_mul]
        _ ≤ (ENNReal.ofReal (N ^ expInfUniv q))⁻¹ * 1 := mul_le_mul_right hpt _
        _ = (ENNReal.ofReal (N ^ expInfUniv q))⁻¹ := mul_one _
    refine hle_inv.trans ?_
    rw [← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hN _)]
    refine ENNReal.ofReal_le_ofReal ((inv_anti₀ (inv_pos.mpr hε) ?_).trans_eq (inv_inv ε))
    calc ε⁻¹ = (ε⁻¹ ^ (expInfUniv q)⁻¹) ^ expInfUniv q := by
          rw [← Real.rpow_mul (inv_nonneg.mpr hε.le), inv_mul_cancel₀ hq.2.1.ne', Real.rpow_one]
      _ ≤ N ^ expInfUniv q := Real.rpow_le_rpow (Real.rpow_nonneg (inv_nonneg.mpr hε.le) _)
          (le_max_right _ _) hq.2.1.le
  refine ae_iff.mpr (measure_mono_null (fun x hx ↦ ?_) (measure_iUnion_null hmeas_seq))
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hx)
  exact mem_iUnion.mpr ⟨m, by simpa [one_div] using hm.le⟩

end VectorModular

/-! ### The normed space `VarLpVec q Ω F` -/

section VarLpVecSpace

/-- The vector-valued variable exponent Lebesgue space $L^{q(\cdot)}(\Omega; F)$ as a subtype of
`AEEqFun (EuclideanSpace ℝ (Fin n)) F (volume.restrict Ω)`. -/
def VarLpVec {n : ℕ} (q : EuclideanSpace ℝ (Fin n) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] : Type _ :=
  {u : AEEqFun (EuclideanSpace ℝ (Fin n)) F (volume.restrict Ω) // MemVarLpVec q Ω u}

variable {n : ℕ} {q : EuclideanSpace ℝ (Fin n) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The `ℝ`-submodule of `AEEqFun` elements in $L^{q(\cdot)}(\Omega; F)$ for
$q \in \mathscr{P}_1(\mathbb{R}^n)$. -/
noncomputable def varLpVecSubmodule [hq : Fact (MemP1 q)] :
    Submodule ℝ (AEEqFun (EuclideanSpace ℝ (Fin n)) F (volume.restrict Ω)) where
  carrier := {u | MemVarLpVec q Ω u}
  zero_mem' := MemVarLpVec.congr_ae ⟨aestronglyMeasurable_zero, 1, one_pos, by
    simp [varVecModular, ENNReal.zero_rpow_of_pos (hq.out.memP0.pos _)]⟩ AEEqFun.coeFn_zero.symm
  add_mem' {u v} hu hv := MemVarLpVec.congr_ae (by
    rw [← varVecLpNorm_lt_top_iff hq.out.memP0 (hu.1.add hv.1)]
    exact (varVecLpNorm_add_le hq.out hu.1).trans_lt (ENNReal.add_lt_top.mpr
      ⟨(varVecLpNorm_lt_top_iff hq.out.memP0 hu.1).mpr hu,
       (varVecLpNorm_lt_top_iff hq.out.memP0 hv.1).mpr hv⟩)) (AEEqFun.coeFn_add u v).symm
  smul_mem' c {u} hu := MemVarLpVec.congr_ae (by
    rw [← varVecLpNorm_lt_top_iff hq.out.memP0 (hu.1.const_smul c),
      varVecLpNorm_smul hq.out.memP0.pos]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((varVecLpNorm_lt_top_iff hq.out.memP0 hu.1).mpr hu)) (AEEqFun.coeFn_smul c u).symm

namespace VarLpVec

/-- Coercion from `VarLpVec q Ω F` to its underlying representative function. -/
noncomputable instance instCoeFun :
    CoeFun (VarLpVec q Ω F) fun _ ↦ EuclideanSpace ℝ (Fin n) → F :=
  ⟨fun u ↦ (u.val : EuclideanSpace ℝ (Fin n) → F)⟩

/-- Construct an element of `VarLpVec q Ω F` from an explicit function in `MemVarLpVec q Ω`. -/
noncomputable def mk (f : EuclideanSpace ℝ (Fin n) → F) (hf : MemVarLpVec q Ω f) :
    VarLpVec q Ω F :=
  ⟨AEEqFun.mk f hf.1, hf.congr_ae (AEEqFun.coeFn_mk f hf.1).symm⟩

/-- Almost-everywhere equality between `VarLpVec.mk f hf` and `f`. -/
lemma coeFn_mk (f : EuclideanSpace ℝ (Fin n) → F) (hf : MemVarLpVec q Ω f) :
    (mk f hf : EuclideanSpace ℝ (Fin n) → F) =ᵐ[volume.restrict Ω] f := AEEqFun.coeFn_mk f hf.1

/-- Every element of `VarLpVec q Ω F` has a strongly measurable representative. -/
@[fun_prop] protected lemma stronglyMeasurable (u : VarLpVec q Ω F) : StronglyMeasurable u :=
  u.val.stronglyMeasurable

/-- Every element of `VarLpVec q Ω F` is a.e. strongly measurable on `Ω`. -/
@[fun_prop] protected lemma aestronglyMeasurable (u : VarLpVec q Ω F) :
    AEStronglyMeasurable u (volume.restrict Ω) := u.val.aestronglyMeasurable

/-- Every `u : VarLpVec q Ω F` satisfies `MemVarLpVec q Ω u`. -/
lemma memVarLpVec (u : VarLpVec q Ω F) : MemVarLpVec q Ω u := u.property

/-- Extensionality for `VarLpVec q Ω F` via almost-everywhere equality on $\Omega$. -/
@[ext] theorem ext {u v : VarLpVec q Ω F} (h : u =ᵐ[volume.restrict Ω] v) : u = v :=
  Subtype.ext (AEEqFun.ext h)

/-- Additive commutative group structure on `VarLpVec q Ω F`. -/
noncomputable instance instAddCommGroup [Fact (MemP1 q)] : AddCommGroup (VarLpVec q Ω F) :=
  fast_instance% (varLpVecSubmodule (q := q) (Ω := Ω) (F := F)).addCommGroup

/-- Real scalar-module structure on `VarLpVec q Ω F`. -/
noncomputable instance instModule [Fact (MemP1 q)] : Module ℝ (VarLpVec q Ω F) :=
  fast_instance% (varLpVecSubmodule (q := q) (Ω := Ω) (F := F)).module

/-- Almost-everywhere zero representative identity for `0 : VarLpVec q Ω F`. -/
lemma coeFn_zero [Fact (MemP1 q)] :
    ((0 : VarLpVec q Ω F) : EuclideanSpace ℝ (Fin n) → F) =ᵐ[volume.restrict Ω] 0 := by
  change ((0 : AEEqFun _ F (volume.restrict Ω)) : _) =ᵐ[volume.restrict Ω] 0
  exact AEEqFun.coeFn_zero

/-- Almost-everywhere negation representative identity on `VarLpVec q Ω F`. -/
lemma coeFn_neg [Fact (MemP1 q)] (u : VarLpVec q Ω F) :
    ((-u : VarLpVec q Ω F) : EuclideanSpace ℝ (Fin n) → F) =ᵐ[volume.restrict Ω] -u := by
  change ((-u.val : AEEqFun _ F (volume.restrict Ω)) : _) =ᵐ[volume.restrict Ω] -u.val
  exact AEEqFun.coeFn_neg u.val

/-- Almost-everywhere addition representative identity on `VarLpVec q Ω F`. -/
lemma coeFn_add [Fact (MemP1 q)] (u v : VarLpVec q Ω F) :
    ((u + v : VarLpVec q Ω F) : EuclideanSpace ℝ (Fin n) → F) =ᵐ[volume.restrict Ω] u + v := by
  change ((u.val + v.val : AEEqFun _ F (volume.restrict Ω)) : _) =ᵐ[volume.restrict Ω] u.val + v.val
  exact AEEqFun.coeFn_add u.val v.val

/-- Almost-everywhere subtraction representative identity on `VarLpVec q Ω F`. -/
lemma coeFn_sub [Fact (MemP1 q)] (u v : VarLpVec q Ω F) :
    ((u - v : VarLpVec q Ω F) : EuclideanSpace ℝ (Fin n) → F) =ᵐ[volume.restrict Ω] u - v := by
  change ((u.val - v.val : AEEqFun _ F (volume.restrict Ω)) : _) =ᵐ[volume.restrict Ω] u.val - v.val
  exact AEEqFun.coeFn_sub u.val v.val

/-- Almost-everywhere scalar-multiplication representative identity on `VarLpVec q Ω F`. -/
lemma coeFn_smul [Fact (MemP1 q)] (c : ℝ) (u : VarLpVec q Ω F) :
    ((c • u : VarLpVec q Ω F) : EuclideanSpace ℝ (Fin n) → F) =ᵐ[volume.restrict Ω] c • u := by
  change ((c • u.val : AEEqFun _ F (volume.restrict Ω)) : _) =ᵐ[volume.restrict Ω] c • u.val
  exact AEEqFun.coeFn_smul c u.val

/-- Luxemburg norm instance on `VarLpVec q Ω F`. -/
noncomputable instance instNorm : Norm (VarLpVec q Ω F) where norm u := (varVecLpNorm q Ω u).toReal

/-- Luxemburg distance instance on `VarLpVec q Ω F`. -/
noncomputable instance instDist [Fact (MemP1 q)] : Dist (VarLpVec q Ω F) where
  dist u v := ‖-u + v‖

/-- Extended Luxemburg distance instance on `VarLpVec q Ω F`. -/
noncomputable instance instEDist [Fact (MemP1 q)] : EDist (VarLpVec q Ω F) where
  edist u v := varVecLpNorm q Ω (-u + v)

/-- Definitional unfolding of the norm on `VarLpVec q Ω F`. -/
lemma norm_def (u : VarLpVec q Ω F) : ‖u‖ = (varVecLpNorm q Ω u).toReal := rfl

/-- Finiteness of `varVecLpNorm` on every member of `VarLpVec q Ω F`. -/
lemma varVecLpNorm_lt_top_of_mem [hq : Fact (MemP1 q)] (u : VarLpVec q Ω F) :
    varVecLpNorm q Ω u < ⊤ :=
  (varVecLpNorm_lt_top_iff hq.out.memP0 u.aestronglyMeasurable).mpr u.memVarLpVec

@[simp] lemma norm_mk (f : EuclideanSpace ℝ (Fin n) → F)
    (hf : MemVarLpVec q Ω f) : ‖mk f hf‖ = (varVecLpNorm q Ω f).toReal := by
  rw [norm_def, varVecLpNorm_congr_ae (coeFn_mk f hf)]

/-- Normed additive commutative group structure on `VarLpVec q Ω F`. -/
noncomputable instance instNormedAddCommGroup [hq : Fact (MemP1 q)] :
    NormedAddCommGroup (VarLpVec q Ω F) :=
  fast_instance%
  { AddGroupNorm.toNormedAddCommGroup
      { toFun := (norm : VarLpVec q Ω F → ℝ)
        map_zero' := by rw [norm_def, varVecLpNorm_congr_ae coeFn_zero,
          varVecLpNorm_zero hq.out.memP0.pos, ENNReal.toReal_zero]
        neg' := fun u ↦ by rw [norm_def, norm_def, varVecLpNorm_congr_ae (coeFn_neg u),
          varVecLpNorm_neg]
        add_le' := fun u v ↦ by
          rw [norm_def, norm_def, norm_def, varVecLpNorm_congr_ae (coeFn_add u v),
            ← ENNReal.toReal_add (varVecLpNorm_lt_top_of_mem u).ne
              (varVecLpNorm_lt_top_of_mem v).ne]
          exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
            ⟨(varVecLpNorm_lt_top_of_mem u).ne, (varVecLpNorm_lt_top_of_mem v).ne⟩)
            (varVecLpNorm_add_le hq.out u.aestronglyMeasurable)
        eq_zero_of_map_eq_zero' := fun u hu ↦ by
          rw [norm_def, ENNReal.toReal_eq_zero_iff] at hu
          rcases hu with h0 | htop
          · rw [varVecLpNorm_eq_zero_iff_ae_eq_zero hq.out.memP0 u.aestronglyMeasurable] at h0
            exact ext (h0.trans coeFn_zero.symm)
          · exact absurd htop (varVecLpNorm_lt_top_of_mem u).ne } with
    edist := edist
    edist_dist := fun u v ↦ by
      change varVecLpNorm q Ω (-u + v) = ENNReal.ofReal (varVecLpNorm q Ω (-u + v)).toReal
      exact (ENNReal.ofReal_toReal (varVecLpNorm_lt_top_of_mem (-u + v)).ne).symm }

/-- Real normed space structure on `VarLpVec q Ω F`. -/
noncomputable instance instNormedSpace [hq : Fact (MemP1 q)] :
    NormedSpace ℝ (VarLpVec q Ω F) where
  norm_smul_le c u := by
    rw [norm_def, norm_def, varVecLpNorm_congr_ae (coeFn_smul c u),
      varVecLpNorm_smul hq.out.memP0.pos, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg c),
      Real.norm_eq_abs]

example [Fact (MemP1 q)] :
    PseudoEMetricSpace.toEDist = (instEDist : EDist (VarLpVec q Ω F)) := by
  with_reducible_and_instances rfl

example [Fact (MemP1 q)] :
    PseudoMetricSpace.toDist = (instDist : Dist (VarLpVec q Ω F)) := by
  with_reducible_and_instances rfl

end VarLpVec

/-- Every $L^\infty(\Omega; F)$ function on a finite-measure set $\Omega$ belongs to
$L^{q(\cdot)}(\Omega; F)$ whenever $q \in \mathscr{P}_0(\mathbb{R}^n)$. -/
theorem memVarLpVec_of_memLp_top (hq : MemP0 q) (hΩ : volume Ω < ⊤)
    {f : EuclideanSpace ℝ (Fin n) → F} (hf : MemLp f ⊤ (volume.restrict Ω)) :
    MemVarLpVec q Ω f := by
  set M := eLpNorm f ⊤ (volume.restrict Ω); set η : ℝ := M.toReal + 1
  have hη : 0 < η := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg one_pos
  refine ⟨hf.aestronglyMeasurable, η, hη, ?_⟩
  have hae : ∀ᵐ x ∂volume.restrict Ω, ‖f x‖ ≤ M.toReal := by
    have h := ae_le_eLpNormEssSup (f := f) (μ := volume.restrict Ω)
    rw [← eLpNorm_exponent_top hf.aestronglyMeasurable] at h
    filter_upwards [h] with x hx
    rw [← toReal_eNorm]; exact ENNReal.toReal_mono hf.eLpNorm_ne_top hx
  have hpt : ∀ᵐ x ∂volume.restrict Ω, ENNReal.ofReal ‖η⁻¹ • f x‖ ^ q x ≤ 1 := by
    filter_upwards [hae] with x hx
    have hle1 : ‖η⁻¹ • f x‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hη.le), inv_mul_eq_div, div_le_one hη]
      linarith
    exact (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_one.mpr hle1) (hq.pos x).le).trans_eq
      (ENNReal.one_rpow _)
  exact (lintegral_mono_ae hpt).trans_lt (by simpa using hΩ)

/-- Embed an $L^\infty(\Omega; F)$ function into `VarLpVec q Ω F` on a finite-measure set
$\Omega$. -/
noncomputable def VarLpVec.ofMemLpTop (hq : MemP0 q) (hΩ : volume Ω < ⊤)
    (f : EuclideanSpace ℝ (Fin n) → F) (hf : MemLp f ⊤ (volume.restrict Ω)) : VarLpVec q Ω F :=
  VarLpVec.mk f (memVarLpVec_of_memLp_top hq hΩ hf)

/-- Almost-everywhere equality between `VarLpVec.ofMemLpTop` and its representative `f`. -/
lemma VarLpVec.coeFn_ofMemLpTop (hq : MemP0 q) (hΩ : volume Ω < ⊤)
    (f : EuclideanSpace ℝ (Fin n) → F) (hf : MemLp f ⊤ (volume.restrict Ω)) :
    (VarLpVec.ofMemLpTop hq hΩ f hf : EuclideanSpace ℝ (Fin n) → F) =ᵐ[volume.restrict Ω] f :=
  VarLpVec.coeFn_mk f (memVarLpVec_of_memLp_top hq hΩ hf)

end VarLpVecSpace

/-! ### Finite-measure embeddings, conjugate duality, Young pairing, and $L^2$ convergence -/

section EmbeddingsAndDuality

variable {n : ℕ} {q : EuclideanSpace ℝ (Fin n) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {F : Type*}

private lemma eLpNorm_ofReal_le_varVecLpNorm [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℝ} (hp1 : 1 ≤ p) (hqp : ∀ x, p ≤ q x) (hΩ : volume Ω < ⊤)
    {f : EuclideanSpace ℝ (Fin n) → F} (hf : AEStronglyMeasurable f (volume.restrict Ω)) :
    eLpNorm f (ENNReal.ofReal p) (volume.restrict Ω) ≤
      (volume Ω + 1) ^ (1 / p) * varVecLpNorm q Ω f := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    hf, ENNReal.toReal_ofReal hp0.le]
  set M : ℝ≥0∞ := (volume Ω + 1) ^ (1 / p)
  have hΩ1 : volume Ω + 1 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hΩ.ne, ENNReal.one_ne_top⟩
  have hM0 : M ≠ 0 := (ENNReal.rpow_pos (zero_lt_one.trans_le le_add_self) hΩ1).ne'
  have hMtop : M ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hΩ1
  by_cases hNtop : varVecLpNorm q Ω f = ⊤
  · rw [hNtop, ENNReal.mul_top hM0]; exact le_top
  refine ennreal_le_of_forall_pos_le_add' (ENNReal.mul_ne_top hMtop hNtop) fun ε hε ↦ ?_
  set δ : ℝ := ε / (M.toReal + 1)
  have hδ : 0 < δ := div_pos hε (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg one_pos)
  obtain ⟨η, ⟨hη0, hηtop, hmod⟩, hηlt⟩ := sInf_lt_iff.mp
    (ENNReal.lt_add_right hNtop (ENNReal.ofReal_pos.mpr hδ).ne')
  have hr : 0 < η.toReal := ENNReal.toReal_pos hη0.ne' hηtop.ne
  have hpt : ∀ x, ENNReal.ofReal ‖η.toReal⁻¹ • f x‖ ^ p ≤
      1 + ENNReal.ofReal ‖η.toReal⁻¹ • f x‖ ^ q x := fun x ↦ by
    rcases le_or_gt (ENNReal.ofReal ‖η.toReal⁻¹ • f x‖) 1 with ht1 | h1t
    · exact ((ENNReal.rpow_le_rpow ht1 hp0.le).trans_eq (ENNReal.one_rpow _)).trans le_self_add
    · exact (ENNReal.rpow_le_rpow_of_exponent_le h1t.le (hqp x)).trans le_add_self
  have hlint_le : ∫⁻ x in Ω, ENNReal.ofReal ‖η.toReal⁻¹ • f x‖ ^ p ≤ volume Ω + 1 :=
    (lintegral_mono hpt).trans ((by rw [lintegral_add_left' aemeasurable_const, setLIntegral_one,
      varVecModular_def] : ∫⁻ x in Ω, (1 + ENNReal.ofReal ‖η.toReal⁻¹ • f x‖ ^ q x) =
      volume Ω + varVecModular q Ω (fun x ↦ η.toReal⁻¹ • f x)).trans_le (add_le_add_right hmod _))
  have hscale : ∫⁻ x in Ω, ‖f x‖ₑ ^ p =
      η ^ p * ∫⁻ x in Ω, ENNReal.ofReal ‖η.toReal⁻¹ • f x‖ ^ p := by
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le hηtop.ne)]
    refine lintegral_congr fun x ↦ ?_; rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]; congr 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos hr, ENNReal.ofReal_toReal hηtop.ne, ← mul_assoc,
      ENNReal.mul_inv_cancel hη0.ne' hηtop.ne, one_mul, ofReal_norm]
  have hrpow : (∫⁻ x in Ω, ‖f x‖ₑ ^ p) ^ (1 / p) ≤ M * η := by
    rw [hscale]
    calc (η ^ p * ∫⁻ x in Ω, ENNReal.ofReal ‖η.toReal⁻¹ • f x‖ ^ p) ^ (1 / p)
        ≤ (η ^ p * (volume Ω + 1)) ^ (1 / p) :=
          ENNReal.rpow_le_rpow (mul_le_mul_right hlint_le _) (by positivity)
      _ = M * η := by rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp0.ne', ENNReal.rpow_one, mul_comm]
  refine hrpow.trans ((mul_le_mul_right hηlt.le M).trans ?_)
  rw [mul_add]; refine add_le_add_right ?_ _
  rw [← ENNReal.ofReal_toReal hMtop, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  have hdiv : M.toReal / (M.toReal + 1) ≤ 1 :=
    (div_le_one (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg one_pos)).mpr
      (le_add_of_nonneg_right zero_le_one)
  calc M.toReal * δ = (M.toReal / (M.toReal + 1)) * ε := by dsimp [δ]; ring
    _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hdiv hε.le
    _ = ε := one_mul ε

/-- Continuous $L^1$-embedding bound on finite-measure domains for
$q \in \mathscr{P}_1(\mathbb{R}^n)$. -/
theorem eLpNorm_one_le_varVecLpNorm [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hq : MemP1 q) (hΩ : volume Ω < ⊤) {f : EuclideanSpace ℝ (Fin n) → F}
    (hf : AEStronglyMeasurable f (volume.restrict Ω)) :
    eLpNorm f 1 (volume.restrict Ω) ≤ (volume Ω + 1) * varVecLpNorm q Ω f := by
  simpa using eLpNorm_ofReal_le_varVecLpNorm le_rfl hq.one_le hΩ hf

/-- Embedding $L^{q(\cdot)}(\Omega; F) \subseteq L^1(\Omega; F)$ on finite-measure domains
when $q \in \mathscr{P}_1(\mathbb{R}^n)$. -/
theorem memLp_one_of_memVarLpVec [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hq : MemP1 q) (hΩ : volume Ω < ⊤) {f : EuclideanSpace ℝ (Fin n) → F}
    (hf : MemVarLpVec q Ω f) : MemLp f 1 (volume.restrict Ω) :=
  (memLp_iff_eLpNorm_of_pos zero_lt_one).mpr ((eLpNorm_one_le_varVecLpNorm hq hΩ hf.1).trans_lt
    (ENNReal.mul_lt_top
      (ENNReal.add_lt_top.mpr ⟨hΩ, ENNReal.one_lt_top⟩)
      ((varVecLpNorm_lt_top_iff hq.memP0 hf.1).mpr hf)))

/-- Continuous $L^2$-embedding bound on finite-measure domains ($q \in \mathscr{P}(\mathbb{R}^n)$,
$2 \le q_-$). -/
theorem eLpNorm_two_le_varVecLpNorm [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hq : MemP q) (hq2 : 2 ≤ expInfUniv q) (hΩ : volume Ω < ⊤)
    {f : EuclideanSpace ℝ (Fin n) → F} (hf : AEStronglyMeasurable f (volume.restrict Ω)) :
    eLpNorm f 2 (volume.restrict Ω) ≤ (volume Ω + 1) ^ (1 / 2 : ℝ) * varVecLpNorm q Ω f := by
  simpa using eLpNorm_ofReal_le_varVecLpNorm (n := n) (q := q) (Ω := Ω) (F := F)
    one_le_two (fun x ↦ hq2.trans (hq.memP1.memP0.expInfUniv_le x)) hΩ hf

/-- Embedding $L^{q(\cdot)}(\Omega; F) \subseteq L^2(\Omega; F)$ on finite-measure domains
when $q \in \mathscr{P}(\mathbb{R}^n)$ and $2 \le q_-$. -/
theorem memLp_two_of_memVarLpVec [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hq : MemP q) (hq2 : 2 ≤ expInfUniv q) (hΩ : volume Ω < ⊤)
    {f : EuclideanSpace ℝ (Fin n) → F} (hf : MemVarLpVec q Ω f) :
    MemLp f 2 (volume.restrict Ω) :=
  (memLp_iff_eLpNorm_of_pos zero_lt_two).mpr ((eLpNorm_two_le_varVecLpNorm hq hq2 hΩ hf.1).trans_lt
    (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity)
        (ENNReal.add_ne_top.mpr ⟨hΩ.ne, ENNReal.one_ne_top⟩))
      ((varVecLpNorm_lt_top_iff hq.memP1.memP0 hf.1).mpr hf)))

/-- Real $L^2$-norm bound for `MemLp.toLp` in terms of `varVecLpNorm`. -/
theorem norm_toLp_two_le_varVecLpNorm [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hq : MemP q) (hq2 : 2 ≤ expInfUniv q) (hΩ : volume Ω < ⊤)
    {f : EuclideanSpace ℝ (Fin n) → F} (hf : MemVarLpVec q Ω f) :
    ‖(memLp_two_of_memVarLpVec hq hq2 hΩ hf).toLp f‖ ≤
      Real.sqrt ((volume Ω).toReal + 1) * (varVecLpNorm q Ω f).toReal := by
  rw [Lp.norm_toLp]
  have hfin := (varVecLpNorm_lt_top_iff hq.memP1.memP0 hf.1).mpr hf
  have h1 : (volume Ω + 1) ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.add_ne_top.mpr ⟨hΩ.ne, ENNReal.one_ne_top⟩)
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top h1 hfin.ne)
    (eLpNorm_two_le_varVecLpNorm hq hq2 hΩ hf.1)).trans_eq ?_
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_add hΩ.ne ENNReal.one_ne_top,
    ENNReal.toReal_one, Real.sqrt_eq_rpow, one_div]

/-- Continuous linear embedding $L^{q(\cdot)}(\Omega; F) \hookrightarrow L^2(\Omega; F)$ on
finite-measure domains when $q \in \mathscr{P}_1(\mathbb{R}^n)$ and $2 \le q_-$. -/
noncomputable def VarLpVec.toLpTwoL [NormedAddCommGroup F] [NormedSpace ℝ F]
    [hq : Fact (MemP1 q)] (hq2 : 2 ≤ expInfUniv q) (hΩ : volume Ω < ⊤) :
    VarLpVec q Ω F →L[ℝ] Lp F 2 (volume.restrict Ω) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_two_of_memVarLpVec ⟨hq.out.1, by linarith, hq.out.2.2⟩
        hq2 hΩ u.property).toLp u
      map_add' := fun u v ↦ by
        ext1
        exact (MemLp.coeFn_toLp _).trans ((VarLpVec.coeFn_add u v).trans
          ((Lp.coeFn_add _ _).trans ((MemLp.coeFn_toLp _).add (MemLp.coeFn_toLp _))).symm)
      map_smul' := fun c u ↦ by
        ext1
        exact (MemLp.coeFn_toLp _).trans ((VarLpVec.coeFn_smul c u).trans
          ((Lp.coeFn_smul c _).trans ((MemLp.coeFn_toLp _).const_smul c)).symm) }
    (Real.sqrt ((volume Ω).toReal + 1)) fun u ↦
      norm_toLp_two_le_varVecLpNorm ⟨hq.out.1, by linarith, hq.out.2.2⟩ hq2 hΩ u.property

/-- Almost-everywhere representative identity for `VarLpVec.toLpTwoL`. -/
lemma VarLpVec.coeFn_toLpTwoL [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Fact (MemP1 q)] (hq2 : 2 ≤ expInfUniv q) (hΩ : volume Ω < ⊤) (u : VarLpVec q Ω F) :
    (VarLpVec.toLpTwoL hq2 hΩ u : EuclideanSpace ℝ (Fin n) → F) =ᵐ[volume.restrict Ω] u := by
  dsimp [VarLpVec.toLpTwoL]; exact MemLp.coeFn_toLp _

/-- Operator norm bound for `VarLpVec.toLpTwoL`. -/
lemma VarLpVec.norm_toLpTwoL_le [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Fact (MemP1 q)] (hq2 : 2 ≤ expInfUniv q) (hΩ : volume Ω < ⊤) :
    ‖VarLpVec.toLpTwoL (F := F) (q := q) (Ω := Ω) hq2 hΩ‖ ≤
      Real.sqrt ((volume Ω).toReal + 1) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

private lemma conjExponent_le_two_of_two_le (hq : MemP q) (hq2 : 2 ≤ expInfUniv q)
    (x : EuclideanSpace ℝ (Fin n)) : conjExponent q x ≤ 2 := by
  have hqx : 2 ≤ q x := hq2.trans (hq.memP1.memP0.expInfUniv_le x)
  rw [conjExponent_apply, div_le_iff₀ (by linarith)]; linarith

/-- Luxemburg norm bound for the dual embedding $L^2(\Omega; F) \hookrightarrow
L^{q'(\cdot)}(\Omega; F)$ when $q \in \mathscr{P}(\mathbb{R}^n)$ and $2 \le q_-$. -/
theorem varVecLpNorm_conjExponent_le_eLpNorm_two [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hq : MemP q) (hq2 : 2 ≤ expInfUniv q) (hΩ : volume Ω < ⊤)
    {f : EuclideanSpace ℝ (Fin n) → F} (hf : MemLp f 2 (volume.restrict Ω)) :
    varVecLpNorm (conjExponent q) Ω f ≤
      2 * (volume Ω + 1) ^ (1 / 2 : ℝ) * eLpNorm f 2 (volume.restrict Ω) := by
  set N₂ := eLpNorm f 2 (volume.restrict Ω); set A := (volume Ω + 1) ^ (1 / 2 : ℝ)
  have hΩ1 : volume Ω + 1 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hΩ.ne, ENNReal.one_ne_top⟩
  have hAtop : A < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by positivity) hΩ1
  have hA1 : 1 ≤ A := ENNReal.one_le_rpow le_add_self (by positivity)
  by_cases hN0 : N₂ = 0
  · rw [hN0, mul_zero]
    exact le_of_eq ((varVecLpNorm_congr_ae
      ((eLpNorm_eq_zero_iff (p := 2) two_ne_zero).mp hN0)).trans
      (varVecLpNorm_zero hq.conjExponent.memP1.memP0.pos))
  set η : ℝ≥0∞ := 2 * (A * N₂)
  have hη0 : 0 < η := ENNReal.mul_pos two_ne_zero (ENNReal.mul_pos
    (zero_lt_one.trans_le hA1).ne' hN0).ne'
  have hηtop : η < ⊤ := ENNReal.mul_lt_top ENNReal.ofNat_lt_top
    (ENNReal.mul_lt_top hAtop hf.eLpNorm_lt_top)
  refine (varVecLpNorm_le_of_varVecModular_le_one hη0 hηtop ?_).trans_eq (by ring)
  have hpt : ∀ x, ENNReal.ofReal ‖η.toReal⁻¹ • f x‖ ^ conjExponent q x ≤
      η⁻¹ * ‖f x‖ₑ + (η⁻¹) ^ (2 : ℝ) * ‖f x‖ₑ ^ (2 : ℝ) := fun x ↦ by
    set t := ENNReal.ofReal ‖η.toReal⁻¹ • f x‖
    have ht_eq : t = η⁻¹ * ‖f x‖ₑ := by
      dsimp only [t]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg),
        ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg),
        ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hη0.ne' hηtop.ne),
        ENNReal.ofReal_toReal hηtop.ne, ofReal_norm]
    have hpow : t ^ conjExponent q x ≤ t + t ^ (2 : ℝ) := by
      rcases le_or_gt t 1 with ht1 | h1t
      · exact ((ENNReal.rpow_le_rpow_of_exponent_ge ht1
          (hq.conjExponent.memP1.one_le x)).trans_eq (ENNReal.rpow_one t)).trans le_self_add
      · exact (ENNReal.rpow_le_rpow_of_exponent_le h1t.le
          (conjExponent_le_two_of_two_le hq hq2 x)).trans le_add_self
    exact hpow.trans_eq (by rw [ht_eq, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two])
  have hL1 : ∫⁻ x in Ω, ‖f x‖ₑ ≤ volume Ω ^ (1 / 2 : ℝ) * N₂ := by
    have hc := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2)
      (by norm_num) hf.aestronglyMeasurable (μ := volume.restrict Ω)
    rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable, Measure.restrict_apply_univ] at hc
    simpa [mul_comm, show (1 : ℝ) - 2⁻¹ = 1 / 2 by norm_num] using hc
  have hL2 : ∫⁻ x in Ω, ‖f x‖ₑ ^ (2 : ℝ) = N₂ ^ (2 : ℝ) := by
    change ∫⁻ x in Ω, ‖f x‖ₑ ^ (2 : ℝ) = eLpNorm f 2 (volume.restrict Ω) ^ (2 : ℝ)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hf.aestronglyMeasurable, ENNReal.toReal_ofNat, ← ENNReal.rpow_mul]; simp
  have hAN_inv : η⁻¹ * (A * N₂) ≤ 2⁻¹ := by
    dsimp only [η]
    rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_assoc]
    exact (mul_le_mul_right (ENNReal.inv_mul_le_one (a := A * N₂)) _).trans_eq (mul_one _)
  have hterm1 : η⁻¹ * (volume Ω ^ (1 / 2 : ℝ) * N₂) ≤ 2⁻¹ :=
    (mul_le_mul_right (mul_le_mul_left (ENNReal.rpow_le_rpow le_self_add (by positivity)) N₂)
      η⁻¹).trans hAN_inv
  have hterm2 : (η⁻¹) ^ (2 : ℝ) * N₂ ^ (2 : ℝ) ≤ 2⁻¹ := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
    have hηN : η⁻¹ * N₂ ≤ 2⁻¹ :=
      (mul_le_mul_right ((one_mul N₂).symm.trans_le (mul_le_mul_left hA1 N₂)) η⁻¹).trans hAN_inv
    refine (ENNReal.rpow_le_rpow hηN zero_le_two).trans ?_
    change (2⁻¹ : ℝ≥0∞) ^ ((2 : ℕ) : ℝ) ≤ 2⁻¹
    rw [ENNReal.rpow_natCast, ← ENNReal.inv_pow, ENNReal.inv_le_inv]; norm_num
  have hsplit : ∫⁻ x in Ω, (η⁻¹ * ‖f x‖ₑ + (η⁻¹) ^ (2 : ℝ) * ‖f x‖ₑ ^ (2 : ℝ)) =
      η⁻¹ * (∫⁻ x in Ω, ‖f x‖ₑ) + (η⁻¹) ^ (2 : ℝ) * (∫⁻ x in Ω, ‖f x‖ₑ ^ (2 : ℝ)) := by
    rw [lintegral_add_left' (f := fun x ↦ η⁻¹ * ‖f x‖ₑ)
        (aemeasurable_const.mul hf.aestronglyMeasurable.eNorm),
      lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hη0.ne'),
      lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg zero_le_two
        (ENNReal.inv_ne_top.mpr hη0.ne'))]
  calc varVecModular (conjExponent q) Ω (fun x ↦ η.toReal⁻¹ • f x)
      ≤ ∫⁻ x in Ω, (η⁻¹ * ‖f x‖ₑ + (η⁻¹) ^ (2 : ℝ) * ‖f x‖ₑ ^ (2 : ℝ)) := lintegral_mono hpt
    _ = η⁻¹ * (∫⁻ x in Ω, ‖f x‖ₑ) + (η⁻¹) ^ (2 : ℝ) * (∫⁻ x in Ω, ‖f x‖ₑ ^ (2 : ℝ)) := hsplit
    _ ≤ η⁻¹ * (volume Ω ^ (1 / 2 : ℝ) * N₂) + (η⁻¹) ^ (2 : ℝ) * N₂ ^ (2 : ℝ) := by
        rw [hL2]; exact add_le_add (mul_le_mul_right hL1 _) le_rfl
    _ ≤ 2⁻¹ + 2⁻¹ := add_le_add hterm1 hterm2
    _ = 1 := ENNReal.inv_two_add_inv_two

/-- Embedding $L^2(\Omega; F) \subseteq L^{q'(\cdot)}(\Omega; F)$ on finite-measure domains
when $q \in \mathscr{P}(\mathbb{R}^n)$ and $2 \le q_-$. -/
theorem memVarLpVec_conjExponent_of_memLp_two [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hq : MemP q) (hq2 : 2 ≤ expInfUniv q) (hΩ : volume Ω < ⊤)
    {f : EuclideanSpace ℝ (Fin n) → F} (hf : MemLp f 2 (volume.restrict Ω)) :
    MemVarLpVec (conjExponent q) Ω f := by
  rw [← varVecLpNorm_lt_top_iff hq.conjExponent.memP1.memP0 hf.aestronglyMeasurable]
  exact (varVecLpNorm_conjExponent_le_eLpNorm_two hq hq2 hΩ hf).trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofNat_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (ENNReal.add_ne_top.mpr ⟨hΩ.ne, ENNReal.one_ne_top⟩))) hf.eLpNorm_lt_top)

/-- Continuous linear embedding $L^2(\Omega; F) \hookrightarrow L^{q'(\cdot)}(\Omega; F)$ on
finite-measure domains when $q \in \mathscr{P}(\mathbb{R}^n)$ and $2 \le q_-$. -/
noncomputable def VarLpVec.ofLpTwoConjL [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hq : MemP q) (hq2 : 2 ≤ expInfUniv q) (hΩ : volume Ω < ⊤)
    [Fact (MemP1 (conjExponent q))] :
    Lp F 2 (volume.restrict Ω) →L[ℝ] VarLpVec (conjExponent q) Ω F :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ VarLpVec.mk u (memVarLpVec_conjExponent_of_memLp_two hq hq2 hΩ (Lp.memLp u))
      map_add' := fun u v ↦ by
        ext1
        exact (VarLpVec.coeFn_mk _ _).trans ((Lp.coeFn_add u v).trans
          ((VarLpVec.coeFn_add _ _).trans
            ((VarLpVec.coeFn_mk _ _).add (VarLpVec.coeFn_mk _ _))).symm)
      map_smul' := fun c u ↦ by
        ext1
        exact (VarLpVec.coeFn_mk _ _).trans ((Lp.coeFn_smul c u).trans
          ((VarLpVec.coeFn_smul c _).trans ((VarLpVec.coeFn_mk _ _).const_smul c)).symm) }
    (2 * Real.sqrt ((volume Ω).toReal + 1)) fun u ↦ by
      dsimp; rw [VarLpVec.norm_mk, Lp.norm_def]
      have hfin : (2 * (volume Ω + 1) ^ (1 / 2 : ℝ) * eLpNorm u 2 (volume.restrict Ω)) ≠ ⊤ :=
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofNat_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (by positivity)
            (ENNReal.add_ne_top.mpr ⟨hΩ.ne, ENNReal.one_ne_top⟩))) (Lp.eLpNorm_lt_top u)).ne
      refine (ENNReal.toReal_mono hfin
        (varVecLpNorm_conjExponent_le_eLpNorm_two hq hq2 hΩ (Lp.memLp u))).trans_eq ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow,
        ENNReal.toReal_add hΩ.ne ENNReal.one_ne_top, ENNReal.toReal_one,
        Real.sqrt_eq_rpow, one_div]

/-- Almost-everywhere representative identity for `VarLpVec.ofLpTwoConjL`. -/
lemma VarLpVec.coeFn_ofLpTwoConjL [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hq : MemP q) (hq2 : 2 ≤ expInfUniv q) (hΩ : volume Ω < ⊤)
    [Fact (MemP1 (conjExponent q))] (u : Lp F 2 (volume.restrict Ω)) :
    (VarLpVec.ofLpTwoConjL hq hq2 hΩ u : EuclideanSpace ℝ (Fin n) → F)
      =ᵐ[volume.restrict Ω] u := by
  simpa [VarLpVec.ofLpTwoConjL] using VarLpVec.coeFn_mk (q := conjExponent q) (Ω := Ω) u
    (memVarLpVec_conjExponent_of_memLp_two hq hq2 hΩ (Lp.memLp u))

/-- Operator norm bound for `VarLpVec.ofLpTwoConjL`. -/
lemma VarLpVec.norm_ofLpTwoConjL_le [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hq : MemP q) (hq2 : 2 ≤ expInfUniv q) (hΩ : volume Ω < ⊤)
    [Fact (MemP1 (conjExponent q))] :
    ‖VarLpVec.ofLpTwoConjL (F := F) hq hq2 hΩ‖ ≤ 2 * Real.sqrt ((volume Ω).toReal + 1) :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Integrability of $\langle \eta(x), \xi(x) \rangle$ on $\Omega$ for
$\eta \in L^{q'(\cdot)}(\Omega; F)$ and $\xi \in L^{q(\cdot)}(\Omega; F)$ via Young's inequality
($q \in \mathscr{P}(\mathbb{R}^n)$). -/
theorem integrable_inner_of_memVarLpVec [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (hq : MemP q) {η ξ : EuclideanSpace ℝ (Fin n) → F}
    (hη : MemVarLpVec (conjExponent q) Ω η) (hξ : MemVarLpVec q Ω ξ) :
    Integrable (fun x ↦ ⟪η x, ξ x⟫_ℝ) (volume.restrict Ω) := by
  refine ⟨continuous_inner.comp_aestronglyMeasurable (hη.1.prodMk hξ.1), ?_⟩
  obtain ⟨hη_meas, a, ha, hmod_η⟩ := hη; obtain ⟨_, b, hb, hmod_ξ⟩ := hξ
  have haemeas := aemeasurable_ofReal_norm_rpow hq.conjExponent.1 (hη_meas.const_smul a⁻¹)
  have hdiv_le : ∀ {u d : ℝ≥0∞}, 1 ≤ d → u / d ≤ u := fun {u d} hd ↦ by
    rw [div_eq_mul_inv]; exact (mul_le_mul_right (ENNReal.inv_le_one.mpr hd) u).trans_eq (mul_one u)
  have hpt : ∀ x, ‖⟪η x, ξ x⟫_ℝ‖ₑ ≤
      ENNReal.ofReal (a * b) * (ENNReal.ofReal ‖a⁻¹ • η x‖ ^ conjExponent q x +
        ENNReal.ofReal ‖b⁻¹ • ξ x‖ ^ q x) := fun x ↦ by
    have hcs : ‖⟪η x, ξ x⟫_ℝ‖ ≤ (a * b) * (‖a⁻¹ • η x‖ * ‖b⁻¹ • ξ x‖) := by
      calc ‖⟪η x, ξ x⟫_ℝ‖ ≤ ‖η x‖ * ‖ξ x‖ := norm_inner_le_norm _ _
        _ = (a * b) * ((a⁻¹ * ‖η x‖) * (b⁻¹ * ‖ξ x‖)) := by field_simp [ha.ne', hb.ne']
        _ = (a * b) * (‖a⁻¹ • η x‖ * ‖b⁻¹ • ξ x‖) := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le),
              Real.norm_of_nonneg (inv_nonneg.mpr hb.le)]
    have hconj : (conjExponent q x).HolderConjugate (q x) := by
      refine Real.holderConjugate_iff.mpr ⟨hq.conjExponent.one_lt x, ?_⟩
      simpa [add_comm] using one_div_add_one_div_conjExponent
        (zero_lt_one.trans (hq.one_lt x)).ne' (hq.one_lt x).ne'
    have hy' : ENNReal.ofReal ‖a⁻¹ • η x‖ * ENNReal.ofReal ‖b⁻¹ • ξ x‖ ≤
        ENNReal.ofReal ‖a⁻¹ • η x‖ ^ conjExponent q x + ENNReal.ofReal ‖b⁻¹ • ξ x‖ ^ q x :=
      (ENNReal.young_inequality _ _ hconj).trans (add_le_add
        (hdiv_le (ENNReal.one_le_ofReal.mpr (hq.conjExponent.one_lt x).le))
        (hdiv_le (ENNReal.one_le_ofReal.mpr (hq.one_lt x).le)))
    calc ‖⟪η x, ξ x⟫_ℝ‖ₑ = ENNReal.ofReal ‖⟪η x, ξ x⟫_ℝ‖ := (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal ((a * b) * (‖a⁻¹ • η x‖ * ‖b⁻¹ • ξ x‖)) := ENNReal.ofReal_le_ofReal hcs
      _ = ENNReal.ofReal (a * b) * (ENNReal.ofReal ‖a⁻¹ • η x‖ * ENNReal.ofReal ‖b⁻¹ • ξ x‖) := by
          rw [ENNReal.ofReal_mul (mul_nonneg ha.le hb.le), ENNReal.ofReal_mul (norm_nonneg _)]
      _ ≤ _ := mul_le_mul_right hy' _
  change ∫⁻ x in Ω, ‖⟪η x, ξ x⟫_ℝ‖ₑ < ⊤
  calc ∫⁻ x in Ω, ‖⟪η x, ξ x⟫_ℝ‖ₑ
      ≤ ∫⁻ x in Ω, ENNReal.ofReal (a * b) * (ENNReal.ofReal ‖a⁻¹ • η x‖ ^ conjExponent q x +
          ENNReal.ofReal ‖b⁻¹ • ξ x‖ ^ q x) := lintegral_mono hpt
    _ = ENNReal.ofReal (a * b) * (varVecModular (conjExponent q) Ω (fun x ↦ a⁻¹ • η x) +
          varVecModular q Ω (fun x ↦ b⁻¹ • ξ x)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left'
          (f := fun x ↦ ENNReal.ofReal ‖a⁻¹ • η x‖ ^ conjExponent q x) haemeas]; rfl
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hmod_η, hmod_ξ⟩)

/-- Convergence $\int_\Omega \|f_k(x)\|^2\,dx \to 0$ deduced from variable modular convergence
$\int_\Omega \|f_k(x)\|^{q(x)}\,dx \to 0$ on a finite-measure domain $\Omega$ when
$q \in \mathscr{P}(\mathbb{R}^n)$ and $2 \le q_-$. -/
theorem tendsto_lintegral_sq_of_tendsto_varVecModular [NormedAddCommGroup F]
    {ι : Type*} {l : Filter ι} (hΩ : volume Ω < ⊤) (hq : MemP q) (hq2 : 2 ≤ expInfUniv q)
    {f : ι → EuclideanSpace ℝ (Fin n) → F}
    (htend : Tendsto (fun k ↦ ∫⁻ x in Ω, ENNReal.ofReal ‖f k x‖ ^ q x) l (𝓝 0)) :
    Tendsto (fun k ↦ ∫ x in Ω, ‖f k x‖ ^ 2) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  set V := (volume Ω).toReal; have hV : 0 ≤ V := ENNReal.toReal_nonneg
  set δ := min 1 (Real.sqrt (ε / (4 * (V + 1))))
  have hδpos : 0 < δ := lt_min one_pos (Real.sqrt_pos.mpr (by positivity))
  have hδsq_V : δ ^ 2 * V ≤ ε / 4 := by
    have h1 : δ ^ 2 ≤ ε / (4 * (V + 1)) := (pow_le_pow_left₀ hδpos.le
      (min_le_right _ _) 2).trans_eq (Real.sq_sqrt (by positivity))
    calc δ ^ 2 * V ≤ (ε / (4 * (V + 1))) * V := mul_le_mul_of_nonneg_right h1 hV
      _ = (V / (V + 1)) * (ε / 4) := by field_simp
      _ ≤ 1 * (ε / 4) := mul_le_mul_of_nonneg_right
          ((div_le_one (by linarith)).mpr (by linarith)) (by positivity)
      _ = ε / 4 := one_mul _
  set Cδ := δ ^ (2 - expSupUniv q)
  have hCδ_pos : 0 < Cδ := Real.rpow_pos_of_pos hδpos _
  filter_upwards [ENNReal.tendsto_nhds_zero.mp htend _ (ENNReal.ofReal_pos.mpr
    (by positivity : 0 < ε / (4 * Cδ)))] with k hk
  have hpt : ∀ x, ‖f k x‖ ^ 2 ≤ δ ^ 2 + Cδ * ‖f k x‖ ^ q x := fun x ↦ by
    rcases le_or_gt ‖f k x‖ δ with hle | hgt
    · exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans
        (le_add_of_nonneg_right (mul_nonneg hCδ_pos.le (Real.rpow_nonneg (norm_nonneg _) _)))
    · have hdiv := Real.rpow_le_rpow_of_exponent_le ((one_le_div hδpos).mpr hgt.le)
        (hq2.trans (hq.memP1.memP0.expInfUniv_le x))
      rw [Real.div_rpow (norm_nonneg _) hδpos.le, Real.div_rpow (norm_nonneg _) hδpos.le,
        div_le_iff₀ (Real.rpow_pos_of_pos hδpos 2)] at hdiv
      have hmul : ‖f k x‖ ^ 2 ≤ δ ^ (2 - q x) * ‖f k x‖ ^ q x := by
        calc ‖f k x‖ ^ 2 = ‖f k x‖ ^ (2 : ℝ) := by norm_cast
          _ ≤ ‖f k x‖ ^ q x / δ ^ q x * δ ^ (2 : ℝ) := hdiv
          _ = (δ ^ (2 : ℝ) / δ ^ q x) * ‖f k x‖ ^ q x := by ring
          _ = δ ^ (2 - q x) * ‖f k x‖ ^ q x := by rw [← Real.rpow_sub hδpos]
      exact hmul.trans ((mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hδpos
        (min_le_left _ _) (sub_le_sub_left (hq.memP1.memP0.le_expSupUniv x) 2))
        (Real.rpow_nonneg (norm_nonneg _) _)).trans (le_add_of_nonneg_left (sq_nonneg δ)))
  have hlint_sq : ∫⁻ x in Ω, ENNReal.ofReal (‖f k x‖ ^ 2) ≤ ENNReal.ofReal (ε / 2) := by
    have hpt_en : ∀ x, ENNReal.ofReal (‖f k x‖ ^ 2) ≤
        ENNReal.ofReal (δ ^ 2) + ENNReal.ofReal Cδ * ENNReal.ofReal ‖f k x‖ ^ q x := fun x ↦
      (ENNReal.ofReal_le_ofReal (hpt x)).trans_eq (by
        rw [ENNReal.ofReal_add (sq_nonneg δ)
            (mul_nonneg hCδ_pos.le (Real.rpow_nonneg (norm_nonneg _) _)),
          ENNReal.ofReal_mul hCδ_pos.le,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (zero_le_one.trans (hq.one_lt x).le)])
    calc ∫⁻ x in Ω, ENNReal.ofReal (‖f k x‖ ^ 2)
        ≤ ∫⁻ x in Ω, (ENNReal.ofReal (δ ^ 2) +
            ENNReal.ofReal Cδ * ENNReal.ofReal ‖f k x‖ ^ q x) := lintegral_mono hpt_en
      _ = ENNReal.ofReal (δ ^ 2) * volume Ω +
            ENNReal.ofReal Cδ * ∫⁻ x in Ω, ENNReal.ofReal ‖f k x‖ ^ q x := by
          rw [lintegral_add_left' aemeasurable_const, lintegral_const,
            Measure.restrict_apply_univ, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (δ ^ 2 * V) + ENNReal.ofReal (Cδ * (ε / (4 * Cδ))) := add_le_add
          (by rw [← ENNReal.ofReal_toReal hΩ.ne, ← ENNReal.ofReal_mul (sq_nonneg δ)])
          ((mul_le_mul_right hk _).trans_eq (ENNReal.ofReal_mul hCδ_pos.le).symm)
      _ ≤ ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) := add_le_add
          (ENNReal.ofReal_le_ofReal hδsq_V) (ENNReal.ofReal_le_ofReal (by
            rw [show Cδ * (ε / (4 * Cδ)) = ε / 4 by field_simp [hCδ_pos.ne']]))
      _ = ENNReal.ofReal (ε / 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  have hint_nonneg : 0 ≤ ∫ x in Ω, ‖f k x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hint_le : ∫ x in Ω, ‖f k x‖ ^ 2 ≤ (∫⁻ x in Ω, ENNReal.ofReal (‖f k x‖ ^ 2)).toReal := by
    by_cases hInt : Integrable (fun x ↦ ‖f k x‖ ^ 2) (volume.restrict Ω)
    · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
        hInt.aestronglyMeasurable]
    · rw [integral_undef hInt]; exact ENNReal.toReal_nonneg
  have hreal_lt : ∫ x in Ω, ‖f k x‖ ^ 2 ≤ ε / 2 := hint_le.trans
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_sq).trans_eq
      (ENNReal.toReal_ofReal (by positivity)))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hint_nonneg]; linarith

end EmbeddingsAndDuality

/-! ### Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section NonVacuityWitness

/-- Non-constant smooth variable exponent $q(x) = 2 + (1 + \|x\|^2)^{-1}$ on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def witnessExp (x : EuclideanSpace ℝ (Fin 2)) : ℝ := 2 + (1 + ‖x‖ ^ 2)⁻¹

/-- Definitional unfolding of `witnessExp`. -/
lemma witnessExp_def (x : EuclideanSpace ℝ (Fin 2)) : witnessExp x = 2 + (1 + ‖x‖ ^ 2)⁻¹ := rfl

private lemma witnessExp_bounds (x : EuclideanSpace ℝ (Fin 2)) :
    2 < witnessExp x ∧ witnessExp x ≤ 3 := by
  have hpos : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hinv_pos : 0 < (1 + ‖x‖ ^ 2)⁻¹ := inv_pos.mpr hpos
  have hinv_le : (1 + ‖x‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))
  exact ⟨by dsimp [witnessExp]; linarith, by dsimp [witnessExp]; linarith⟩

/-- `witnessExp` belongs to $\mathscr{P}(\mathbb{R}^2)$ and satisfies $2 \le q_-$. -/
theorem witnessExp_memP : MemP witnessExp ∧ 2 ≤ expInfUniv witnessExp := by
  have hcont : Continuous witnessExp := continuous_const.add
    ((continuous_const.add (continuous_norm.pow 2)).inv₀ fun x ↦
      (by positivity : 0 < 1 + ‖x‖ ^ 2).ne')
  have hinf2 : 2 ≤ expInfUniv witnessExp := by
    rw [expInfUniv_eq_sInf_range]
    exact le_csInf (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦ hx ▸ (witnessExp_bounds x).1.le
  exact ⟨⟨hcont.measurable, by linarith, ⟨3, fun _ ⟨x, hx⟩ ↦ hx ▸ (witnessExp_bounds x).2⟩⟩,
    hinf2⟩

/-- Non-degenerate non-vacuity witness on the unit ball $\Omega = B(0, 1) \subset \mathbb{R}^2$
with target $F = \mathbb{R}^2$. -/
theorem witness_varLpVec_nonvacuous :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let c₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let f₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ c₀
    volume Ω < ⊤ ∧ 0 < volume Ω ∧ MemVarLpVec witnessExp Ω f₀ ∧
      MemLp f₀ 2 (volume.restrict Ω) ∧ MemVarLpVec (conjExponent witnessExp) Ω f₀ ∧
      Integrable (fun x ↦ ⟪f₀ x, f₀ x⟫_ℝ) (volume.restrict Ω) ∧
      0 < (varVecLpNorm witnessExp Ω f₀).toReal := by
  intro Ω c₀ f₀
  have hΩ_lt : volume Ω < ⊤ := measure_ball_lt_top
  have hΩ_pos : 0 < volume Ω :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr one_pos)
  have hP := witnessExp_memP.1; have h2 := witnessExp_memP.2
  have hf_var : MemVarLpVec witnessExp Ω f₀ :=
    memVarLpVec_of_memLp_top hP.memP1.memP0 hΩ_lt (memLp_top_const c₀)
  have hf_two : MemLp f₀ 2 (volume.restrict Ω) := memLp_two_of_memVarLpVec hP h2 hΩ_lt hf_var
  have hf_conj : MemVarLpVec (conjExponent witnessExp) Ω f₀ :=
    memVarLpVec_conjExponent_of_memLp_two hP h2 hΩ_lt hf_two
  have hc₀_ne : c₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [c₀] at h0
  have hnorm_pos : 0 < (varVecLpNorm witnessExp Ω f₀).toReal := by
    have hfin := (varVecLpNorm_lt_top_iff hP.memP1.memP0 hf_var.1).mpr hf_var
    refine ENNReal.toReal_pos (fun h0 ↦ ?_) hfin.ne
    rw [varVecLpNorm_eq_zero_iff_ae_eq_zero hP.memP1.memP0 hf_var.1] at h0
    have hae : (volume.restrict Ω) {x | f₀ x ≠ 0} = 0 := ae_iff.mp h0
    have hsub : {x | f₀ x ≠ 0} = Set.univ := Set.eq_univ_iff_forall.mpr fun _ ↦ hc₀_ne
    rw [hsub, Measure.restrict_apply_univ] at hae; exact hΩ_pos.ne' hae
  exact ⟨hΩ_lt, hΩ_pos, hf_var, hf_two, hf_conj,
    integrable_inner_of_memVarLpVec hP hf_conj hf_var, hnorm_pos⟩

end NonVacuityWitness

end MeasureTheory.VariableLebesgue
