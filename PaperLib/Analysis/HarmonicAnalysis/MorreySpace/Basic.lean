module

public import TauCeti.MeasureTheory.Function.Campanato

import TauCeti.MeasureTheory.Covering.DensityTheorem
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Average.Oscillation
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Morrey Seminorms, Scale Specializations, and Campanato Comparison

This module defines Morrey extended seminorms and Morrey spaces
(`MeasureTheory.eMorreySeminormPow`, `MeasureTheory.eMorreySeminorm`, `MeasureTheory.MemMorrey`,
`MeasureTheory.morreySubmodule`) on pseudometric measure spaces, develops their basic algebraic and
order API, and proves scale specializations at `λ = 0` (`L^p`), open-versus-closed ball
equivalence, whole-space Campanato embedding, the endpoint identity `λ = finrank ℝ E` (`L^∞`), and
supercritical vanishing (`λ > finrank ℝ E`).

## Main declarations

* `MeasureTheory.eMorreySeminormPow`, `MeasureTheory.eMorreySeminorm`, `MeasureTheory.MemMorrey`,
  `MeasureTheory.morreySubmodule`: `p`-th power Morrey functional, Morrey extended seminorm, Morrey
  membership predicate, and submodule structure for `1 ≤ p`, with `_def`, `le_eMorreySeminormPow`,
  `eMorreySeminormPow_le_iff`, `eMorreySeminorm_rpow_eq`, `_congr_ae`, `@[simp]` `_zero`,
  `@[simp]` `_const_smul`, `eMorreySeminorm_add_le`, `@[simp, grind =] memMorrey_iff`, and algebraic
  closure rules.
* `MeasureTheory.eMorreySeminormPow_zero_growth`,
  `MeasureTheory.eMorreySeminorm_zero_growth_eq_eLpNorm`,
  `MeasureTheory.memMorrey_zero_growth_iff_memLp`,
  `MeasureTheory.iSup_openBall_le_eMorreySeminormPow`,
  `MeasureTheory.eMorreySeminormPow_le_max_mul_iSup_openBall`,
  `MeasureTheory.campanatoSeminormPow_univ_le_eMorreySeminormPow`,
  `MeasureTheory.eMorreySeminorm_finrank_eq_eLpNorm_top`,
  `MeasureTheory.ae_eq_zero_of_memMorrey_of_finrank_lt`: scale specializations, open/closed ball
  equivalence, Campanato comparison, `λ = finrank ℝ E` `L^∞` coincidence, and supercritical
  triviality.
-/

@[expose] public section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal Topology

namespace MeasureTheory

/-! ### 1. Morrey Seminorms and Morrey Spaces (`def:ha-morrey-space`) -/

section Definitions

variable {X F F' : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [ENorm F] [ENorm F']
  {μ : Measure X} {p lam : ℝ} {f : X → F} {g : X → F'} {r : ℝ} {C : ℝ≥0∞}

/-- The *`p`-th power Morrey functional* of `f : X → F` with respect to `μ`: the supremum of
`ENNReal.ofReal (r ^ (-lam)) * ∫⁻ y in closedBall x r, ‖f y‖ₑ ^ p ∂μ` over `x : X` and `0 < r`. -/
noncomputable def eMorreySeminormPow (μ : Measure X) (p lam : ℝ) (f : X → F) : ℝ≥0∞ :=
  ⨆ (x : X) (r : ℝ) (_ : 0 < r),
    ENNReal.ofReal (r ^ (-lam)) * ∫⁻ y in closedBall x r, ‖f y‖ₑ ^ p ∂μ

/-- The *Morrey extended seminorm* of `f : X → F` with respect to `μ`:
`‖f‖_{ℳ^{p, λ}(μ)} = (eMorreySeminormPow μ p lam f) ^ (1 / p)`. -/
noncomputable def eMorreySeminorm (μ : Measure X) (p lam : ℝ) (f : X → F) : ℝ≥0∞ :=
  eMorreySeminormPow μ p lam f ^ (1 / p)

theorem eMorreySeminormPow_def (μ : Measure X) (p lam : ℝ) (f : X → F) :
    eMorreySeminormPow μ p lam f =
      ⨆ (x : X) (r : ℝ) (_ : 0 < r),
        ENNReal.ofReal (r ^ (-lam)) * ∫⁻ y in closedBall x r, ‖f y‖ₑ ^ p ∂μ := rfl

theorem eMorreySeminorm_def (μ : Measure X) (p lam : ℝ) (f : X → F) :
    eMorreySeminorm μ p lam f = eMorreySeminormPow μ p lam f ^ (1 / p) := rfl

/-- Introduction bound for `eMorreySeminormPow` on any closed ball `closedBall x r` (`0 < r`). -/
theorem le_eMorreySeminormPow (x : X) (hr : 0 < r) :
    ENNReal.ofReal (r ^ (-lam)) * ∫⁻ y in closedBall x r, ‖f y‖ₑ ^ p ∂μ ≤
      eMorreySeminormPow μ p lam f :=
  le_iSup₂_of_le x r (le_iSup (fun _ : 0 < r ↦
    ENNReal.ofReal (r ^ (-lam)) * ∫⁻ y in closedBall x r, ‖f y‖ₑ ^ p ∂μ) hr)

/-- Upper-bound characterization of `eMorreySeminormPow`. -/
theorem eMorreySeminormPow_le_iff :
    eMorreySeminormPow μ p lam f ≤ C ↔
      ∀ (x : X) (r : ℝ), 0 < r →
        ENNReal.ofReal (r ^ (-lam)) * ∫⁻ y in closedBall x r, ‖f y‖ₑ ^ p ∂μ ≤ C := by
  simp only [eMorreySeminormPow_def, iSup_le_iff]

/-- Raising `eMorreySeminorm μ p lam f` to the power `p > 0` recovers `eMorreySeminormPow`. -/
theorem eMorreySeminorm_rpow_eq (hp : 0 < p) (μ : Measure X) (lam : ℝ) (f : X → F) :
    eMorreySeminorm μ p lam f ^ p = eMorreySeminormPow μ p lam f := by
  rw [eMorreySeminorm_def, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

/-- Pointwise `μ`-a.e. norm monotonicity of `eMorreySeminormPow` (`0 ≤ p`). -/
theorem eMorreySeminormPow_mono_ae (hp : 0 ≤ p) (h : ∀ᵐ y ∂μ, ‖f y‖ₑ ≤ ‖g y‖ₑ) :
    eMorreySeminormPow μ p lam f ≤ eMorreySeminormPow μ p lam g :=
  eMorreySeminormPow_le_iff.mpr fun x _ hr ↦
    (mul_le_mul_right (lintegral_mono_ae (ae_restrict_of_ae (h.mono fun _ hy ↦
      ENNReal.rpow_le_rpow hy hp))) _).trans (le_eMorreySeminormPow x hr)

/-- Pointwise `μ`-a.e. norm monotonicity of `eMorreySeminorm` (`0 < p`). -/
theorem eMorreySeminorm_mono_ae (hp : 0 < p) (h : ∀ᵐ y ∂μ, ‖f y‖ₑ ≤ ‖g y‖ₑ) :
    eMorreySeminorm μ p lam f ≤ eMorreySeminorm μ p lam g :=
  ENNReal.rpow_le_rpow (eMorreySeminormPow_mono_ae hp.le h) (by positivity)

/-- `μ`-a.e. extended-norm congruence of `eMorreySeminormPow`. -/
theorem eMorreySeminormPow_congr_ae_enorm (h : ∀ᵐ y ∂μ, ‖f y‖ₑ = ‖g y‖ₑ) :
    eMorreySeminormPow μ p lam f = eMorreySeminormPow μ p lam g := by
  simp only [eMorreySeminormPow_def]
  exact iSup_congr fun x ↦ iSup_congr fun s ↦ iSup_congr fun _ ↦
    congrArg _ (lintegral_congr_ae (ae_restrict_of_ae (h.mono fun _ hy ↦ by dsimp only; rw [hy])))

/-- `μ`-a.e. congruence of `eMorreySeminormPow`. -/
theorem eMorreySeminormPow_congr_ae {f₁ f₂ : X → F} (h : f₁ =ᵐ[μ] f₂) :
    eMorreySeminormPow μ p lam f₁ = eMorreySeminormPow μ p lam f₂ :=
  eMorreySeminormPow_congr_ae_enorm (h.mono fun _ hy ↦ by rw [hy])

/-- `μ`-a.e. congruence of `eMorreySeminorm`. -/
theorem eMorreySeminorm_congr_ae {f₁ f₂ : X → F} (h : f₁ =ᵐ[μ] f₂) :
    eMorreySeminorm μ p lam f₁ = eMorreySeminorm μ p lam f₂ :=
  congrArg (· ^ (1 / p)) (eMorreySeminormPow_congr_ae h)

@[simp] theorem eMorreySeminormPow_enorm (μ : Measure X) (p lam : ℝ) (f : X → F) :
    eMorreySeminormPow μ p lam (fun y ↦ ‖f y‖ₑ) = eMorreySeminormPow μ p lam f :=
  eMorreySeminormPow_congr_ae_enorm (.of_forall fun _ ↦ by simp)

@[simp] theorem eMorreySeminorm_enorm (μ : Measure X) (p lam : ℝ) (f : X → F) :
    eMorreySeminorm μ p lam (fun y ↦ ‖f y‖ₑ) = eMorreySeminorm μ p lam f :=
  congrArg (· ^ (1 / p)) (eMorreySeminormPow_enorm μ p lam f)

/-- Positive homogeneity of `eMorreySeminorm` for `0 < p`. -/
@[simp, grind =]
theorem eMorreySeminorm_const_smul {𝕜 : Type*} [NNNorm 𝕜] [SMul 𝕜 F] [ENormSMulClass 𝕜 F]
    (hp : 0 < p) (μ : Measure X) (lam : ℝ) (c : 𝕜) (f : X → F) :
    eMorreySeminorm μ p lam (c • f) = ‖c‖ₑ * eMorreySeminorm μ p lam f := by
  have hpow : eMorreySeminormPow μ p lam (c • f) = ‖c‖ₑ ^ p * eMorreySeminormPow μ p lam f := by
    rw [eMorreySeminormPow_def, eMorreySeminormPow_def, ENNReal.mul_iSup]
    refine iSup_congr fun x ↦ ?_; rw [ENNReal.mul_iSup]
    refine iSup_congr fun s ↦ ?_; rw [ENNReal.mul_iSup]
    refine iSup_congr fun _ ↦ ?_
    have hc_top : ‖c‖ₑ ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp.le eNorm_ne_top
    calc ENNReal.ofReal (s ^ (-lam)) * ∫⁻ y in closedBall x s, ‖(c • f) y‖ₑ ^ p ∂μ
      _ = ENNReal.ofReal (s ^ (-lam)) * ∫⁻ y in closedBall x s, ‖c‖ₑ ^ p * ‖f y‖ₑ ^ p ∂μ := by
          congr 1; refine lintegral_congr fun y ↦ ?_
          rw [Pi.smul_apply, eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
      _ = ‖c‖ₑ ^ p * (ENNReal.ofReal (s ^ (-lam)) * ∫⁻ y in closedBall x s, ‖f y‖ₑ ^ p ∂μ) := by
          rw [lintegral_const_mul' _ _ hc_top, mul_left_comm]
  rw [eMorreySeminorm_def, hpow, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one, ← eMorreySeminorm_def]

section AddMonoid

variable {G : Type*} [TopologicalSpace G] [ESeminormedAddMonoid G]

@[simp, grind =]
theorem eMorreySeminormPow_zero (hp : 0 < p) (μ : Measure X) (lam : ℝ) :
    eMorreySeminormPow μ p lam (0 : X → G) = 0 := by
  simp [eMorreySeminormPow_def, ENNReal.zero_rpow_of_pos hp]

@[simp, grind =]
theorem eMorreySeminorm_zero (hp : 0 < p) (μ : Measure X) (lam : ℝ) :
    eMorreySeminorm μ p lam (0 : X → G) = 0 := by
  rw [eMorreySeminorm_def, eMorreySeminormPow_zero hp,
    ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp)]

/-- Minkowski triangle inequality for `eMorreySeminorm` (`1 ≤ p`). -/
theorem eMorreySeminorm_add_le (hp : 1 ≤ p) {f₁ f₂ : X → G}
    (hf₁ : AEMeasurable (fun y ↦ ‖f₁ y‖ₑ) μ) (hf₂ : AEMeasurable (fun y ↦ ‖f₂ y‖ₑ) μ) :
    eMorreySeminorm μ p lam (f₁ + f₂) ≤
      eMorreySeminorm μ p lam f₁ + eMorreySeminorm μ p lam f₂ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [← ENNReal.rpow_le_rpow_iff hp0, eMorreySeminorm_rpow_eq hp0]
  refine eMorreySeminormPow_le_iff.mpr fun x s hs ↦ ?_
  have hterm (u : X → G) : (ENNReal.ofReal (s ^ (-lam)) *
      ∫⁻ y in closedBall x s, ‖u y‖ₑ ^ p ∂μ) ^ (1 / p) ≤ eMorreySeminorm μ p lam u :=
    ENNReal.rpow_le_rpow (le_eMorreySeminormPow x hs) (by positivity)
  have hmink : (∫⁻ y in closedBall x s, ‖(f₁ + f₂) y‖ₑ ^ p ∂μ) ^ (1 / p) ≤
      (∫⁻ y in closedBall x s, ‖f₁ y‖ₑ ^ p ∂μ) ^ (1 / p) +
        (∫⁻ y in closedBall x s, ‖f₂ y‖ₑ ^ p ∂μ) ^ (1 / p) :=
    (ENNReal.rpow_le_rpow (lintegral_mono fun y ↦
      ENNReal.rpow_le_rpow (eNorm_add_le (f₁ y) (f₂ y)) hp0.le) (by positivity)).trans
      (ENNReal.lintegral_Lp_add_le hf₁.restrict hf₂.restrict hp)
  rw [← ENNReal.rpow_le_rpow_iff (one_div_pos.mpr hp0), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  calc ENNReal.ofReal (s ^ (-lam)) ^ (1 / p) *
        (∫⁻ y in closedBall x s, ‖(f₁ + f₂) y‖ₑ ^ p ∂μ) ^ (1 / p)
    _ ≤ ENNReal.ofReal (s ^ (-lam)) ^ (1 / p) *
          ((∫⁻ y in closedBall x s, ‖f₁ y‖ₑ ^ p ∂μ) ^ (1 / p) +
            (∫⁻ y in closedBall x s, ‖f₂ y‖ₑ ^ p ∂μ) ^ (1 / p)) :=
        mul_le_mul_right hmink _
    _ = (ENNReal.ofReal (s ^ (-lam)) * ∫⁻ y in closedBall x s, ‖f₁ y‖ₑ ^ p ∂μ) ^ (1 / p) +
          (ENNReal.ofReal (s ^ (-lam)) * ∫⁻ y in closedBall x s, ‖f₂ y‖ₑ ^ p ∂μ) ^ (1 / p) := by
        rw [mul_add, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    _ ≤ eMorreySeminorm μ p lam f₁ + eMorreySeminorm μ p lam f₂ :=
        add_le_add (hterm f₁) (hterm f₂)

end AddMonoid

section MemMorrey

variable {G : Type*} [NormedAddCommGroup G]

/-- A map `f : X → G` into a normed group *belongs to the Morrey class* `ℳ^{p, λ}(X, G; μ)` if `f`
is `μ`-almost everywhere strongly measurable and `eMorreySeminorm μ p lam f < ∞`. -/
def MemMorrey (μ : Measure X) (p lam : ℝ) (f : X → G) : Prop :=
  AEStronglyMeasurable f μ ∧ eMorreySeminorm μ p lam f < ∞

theorem memMorrey_def (μ : Measure X) (p lam : ℝ) (f : X → G) :
    MemMorrey μ p lam f = (AEStronglyMeasurable f μ ∧ eMorreySeminorm μ p lam f < ∞) := rfl

@[simp, grind =] theorem memMorrey_iff {f : X → G} :
    MemMorrey μ p lam f ↔ AEStronglyMeasurable f μ ∧ eMorreySeminorm μ p lam f < ∞ := Iff.rfl

/-- Extraction of `AEStronglyMeasurable` from `MemMorrey`. -/
theorem MemMorrey.aestronglyMeasurable {f : X → G} (hf : MemMorrey μ p lam f) :
    AEStronglyMeasurable f μ := hf.1

/-- Extraction of finiteness of `eMorreySeminorm` from `MemMorrey`. -/
theorem MemMorrey.eMorreySeminorm_lt_top {f : X → G} (hf : MemMorrey μ p lam f) :
    eMorreySeminorm μ p lam f < ∞ := hf.2

/-- Finiteness of `eMorreySeminormPow` for `f ∈ MemMorrey μ p lam` (`0 < p`). -/
theorem MemMorrey.eMorreySeminormPow_lt_top (hp : 0 < p) {f : X → G} (hf : MemMorrey μ p lam f) :
    eMorreySeminormPow μ p lam f < ∞ :=
  eMorreySeminorm_rpow_eq hp μ lam f ▸ ENNReal.rpow_lt_top_of_nonneg hp.le hf.2.ne

/-- Almost-everywhere congruence of `MemMorrey`. -/
theorem MemMorrey.congr_ae {f₁ f₂ : X → G} (hf₁ : MemMorrey μ p lam f₁) (h : f₁ =ᵐ[μ] f₂) :
    MemMorrey μ p lam f₂ := ⟨hf₁.1.congr h, eMorreySeminorm_congr_ae h ▸ hf₁.2⟩

/-- The zero function belongs to `MemMorrey μ p lam` for `0 < p`. -/
theorem memMorrey_zero (hp : 0 < p) (μ : Measure X) (lam : ℝ) : MemMorrey μ p lam (0 : X → G) :=
  ⟨aestronglyMeasurable_zero, by simp [hp]⟩

/-- Closure of `MemMorrey` under scalar multiplication (`0 < p`). -/
theorem MemMorrey.const_smul {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 G] [NormSMulClass 𝕜 G]
    (hp : 0 < p) {f : X → G} (hf : MemMorrey μ p lam f) (c : 𝕜) : MemMorrey μ p lam (c • f) :=
  ⟨hf.1.const_smul c, (eMorreySeminorm_const_smul hp μ lam c f).trans_lt
    (ENNReal.mul_lt_top eNorm_lt_top hf.2)⟩

/-- Closure of `MemMorrey` under negation. -/
theorem MemMorrey.neg {f : X → G} (hf : MemMorrey μ p lam f) : MemMorrey μ p lam (-f) :=
  ⟨hf.1.neg, by
    rw [eMorreySeminorm_def, eMorreySeminormPow_congr_ae_enorm (g := f)
      (.of_forall fun _ ↦ by simp), ← eMorreySeminorm_def]; exact hf.2⟩

/-- Closure of `MemMorrey` under addition (`1 ≤ p`). -/
theorem MemMorrey.add (hp : 1 ≤ p) {f₁ f₂ : X → G} (hf₁ : MemMorrey μ p lam f₁)
    (hf₂ : MemMorrey μ p lam f₂) : MemMorrey μ p lam (f₁ + f₂) :=
  ⟨hf₁.1.add hf₂.1, (eMorreySeminorm_add_le hp hf₁.1.eNorm hf₂.1.eNorm).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hf₁.2, hf₂.2⟩)⟩

/-- Closure of `MemMorrey` under subtraction (`1 ≤ p`). -/
theorem MemMorrey.sub (hp : 1 ≤ p) {f₁ f₂ : X → G} (hf₁ : MemMorrey μ p lam f₁)
    (hf₂ : MemMorrey μ p lam f₂) : MemMorrey μ p lam (f₁ - f₂) := by
  simpa [sub_eq_add_neg] using hf₁.add hp hf₂.neg

/-- The Morrey space `ℳ^{p, λ}(X, G; μ)` as a `𝕜`-submodule of `X → G` for `1 ≤ p`. -/
def morreySubmodule (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 G] [NormSMulClass 𝕜 G]
    (μ : Measure X) {p : ℝ} (hp : 1 ≤ p) (lam : ℝ) : Submodule 𝕜 (X → G) where
  carrier := {f | MemMorrey μ p lam f}
  zero_mem' := memMorrey_zero (zero_lt_one.trans_le hp) μ lam
  add_mem' hf₁ hf₂ := hf₁.add hp hf₂
  smul_mem' c _ hf := hf.const_smul (zero_lt_one.trans_le hp) c

@[simp, grind =]
theorem mem_morreySubmodule_iff {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 G] [NormSMulClass 𝕜 G]
    (μ : Measure X) {p : ℝ} (hp : 1 ≤ p) (lam : ℝ) {f : X → G} :
    f ∈ morreySubmodule 𝕜 μ hp lam ↔ MemMorrey μ p lam f := Iff.rfl

end MemMorrey

end Definitions

/-! ### 2. Scale Specializations, Campanato Comparison, and Supercritical Triviality
(`prop:ha-morrey-campanato`) -/

section ScaleAndCampanato

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- At zero growth (`λ = 0`) on a nonempty pseudometric space, `eMorreySeminormPow` equals
`∫⁻ x, ‖f x‖ₑ ^ p ∂μ`. -/
theorem eMorreySeminormPow_zero_growth [Nonempty X] [ENorm F]
    (μ : Measure X) (p : ℝ) (f : X → F) :
    eMorreySeminormPow μ p 0 f = ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine le_antisymm
    (eMorreySeminormPow_le_iff.mpr fun _ _ _ ↦ by simp [setLIntegral_le_lintegral]) ?_
  have huniv : (univ : Set X) = ⋃ k : ℕ, closedBall x₀ ((k : ℝ) + 1) := by
    ext y; simp only [mem_univ, mem_iUnion, mem_closedBall, true_iff]
    obtain ⟨k, hk⟩ := exists_nat_ge (dist y x₀)
    exact ⟨k, hk.trans (by linarith)⟩
  have hdir : Directed (· ⊆ ·) fun k : ℕ ↦ closedBall x₀ ((k : ℝ) + 1) :=
    Monotone.directed_le fun _ _ hij ↦
      closedBall_subset_closedBall (by exact_mod_cast Nat.add_le_add_right hij 1)
  rw [← setLIntegral_univ, huniv, setLIntegral_iUnion_of_directed _ hdir]
  exact iSup_le fun k ↦ by
    simpa using le_eMorreySeminormPow (μ := μ) (p := p) (lam := 0) (f := f) x₀
      (by positivity : (0 : ℝ) < (k : ℝ) + 1)

/-- At `λ = 0` on a nonempty pseudometric space, the Morrey seminorm coincides with the `L^p`
seminorm (`0 < p`, `AEStronglyMeasurable f μ`). -/
theorem eMorreySeminorm_zero_growth_eq_eLpNorm [Nonempty X]
    [TopologicalSpace F] [ContinuousENorm F] (μ : Measure X) {p : ℝ} (hp : 0 < p) {f : X → F}
    (hf : AEStronglyMeasurable f μ) :
    eMorreySeminorm μ p 0 f = eLpNorm f (ENNReal.ofReal p) μ := by
  rw [eMorreySeminorm_def, eMorreySeminormPow_zero_growth,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hp.le]

/-- At `λ = 0` on a nonempty pseudometric space, `MemMorrey μ p 0 f` is equivalent to
`MemLp f (ENNReal.ofReal p) μ` (`0 < p`). -/
theorem memMorrey_zero_growth_iff_memLp [Nonempty X]
    {G : Type*} [NormedAddCommGroup G] (μ : Measure X) {p : ℝ} (hp : 0 < p) {f : X → G} :
    MemMorrey μ p 0 f ↔ MemLp f (ENNReal.ofReal p) μ := by
  constructor
  · rintro ⟨hf, hfin⟩
    exact (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hp)).mpr
      (by rwa [← eMorreySeminorm_zero_growth_eq_eLpNorm μ hp hf])
  · intro h
    exact ⟨h.aestronglyMeasurable,
      by rwa [eMorreySeminorm_zero_growth_eq_eLpNorm μ hp h.aestronglyMeasurable,
        ← memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hp)]⟩

/-- Open-ball lower bound for `eMorreySeminormPow`: replacing closed balls by open balls does not
increase the Morrey `p`-power functional. -/
theorem iSup_openBall_le_eMorreySeminormPow [ENorm F] (μ : Measure X) (p lam : ℝ) (f : X → F) :
    (⨆ (x : X) (r : ℝ) (_ : 0 < r),
      ENNReal.ofReal (r ^ (-lam)) * ∫⁻ y in ball x r, ‖f y‖ₑ ^ p ∂μ) ≤
        eMorreySeminormPow μ p lam f :=
  iSup_le fun x ↦ iSup_le fun _ ↦ iSup_le fun hr ↦
    (mul_le_mul_right (lintegral_mono_set ball_subset_closedBall) _).trans
      (le_eMorreySeminormPow x hr)

/-- Open-ball upper bound for `eMorreySeminormPow`: the closed-ball Morrey `p`-power functional is
at most `max 1 (2 ^ lam)` times the open-ball supremum. -/
theorem eMorreySeminormPow_le_max_mul_iSup_openBall [ENorm F] (μ : Measure X) (p lam : ℝ)
    (f : X → F) :
    eMorreySeminormPow μ p lam f ≤
      ENNReal.ofReal (max 1 (2 ^ lam)) *
        ⨆ (x : X) (r : ℝ) (_ : 0 < r),
          ENNReal.ofReal (r ^ (-lam)) * ∫⁻ y in ball x r, ‖f y‖ₑ ^ p ∂μ := by
  let S := ⨆ (x : X) (r : ℝ) (_ : 0 < r),
    ENNReal.ofReal (r ^ (-lam)) * ∫⁻ y in ball x r, ‖f y‖ₑ ^ p ∂μ
  refine eMorreySeminormPow_le_iff.mpr fun x r hr ↦ ?_
  have h2r : 0 < 2 * r := by positivity
  rcases le_or_gt 0 lam with hlam | hlam
  · have hpow : ENNReal.ofReal (r ^ (-lam)) =
        ENNReal.ofReal (2 ^ lam) * ENNReal.ofReal ((2 * r) ^ (-lam)) := by
      rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow zero_le_two hr.le, ← mul_assoc,
        ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul]
    calc ENNReal.ofReal (r ^ (-lam)) * ∫⁻ y in closedBall x r, ‖f y‖ₑ ^ p ∂μ
      _ ≤ ENNReal.ofReal (2 ^ lam) *
            (ENNReal.ofReal ((2 * r) ^ (-lam)) * ∫⁻ y in ball x (2 * r), ‖f y‖ₑ ^ p ∂μ) := by
          rw [hpow, mul_assoc]
          exact mul_le_mul_right (mul_le_mul_right
            (lintegral_mono_set (closedBall_subset_ball (lt_two_mul_self hr))) _) _
      _ ≤ ENNReal.ofReal (max 1 (2 ^ lam)) * S :=
          mul_le_mul (ENNReal.ofReal_le_ofReal (le_max_right _ _))
            (le_iSup₂_of_le x (2 * r) (le_iSup_of_le h2r le_rfl)) zero_le zero_le
  · have hpow_le : ENNReal.ofReal (r ^ (-lam)) ≤ ENNReal.ofReal ((2 * r) ^ (-lam)) :=
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hr.le (by linarith) (neg_pos.mpr hlam).le)
    have h1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (max 1 (2 ^ lam)) :=
      ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (le_max_left _ _)
    calc ENNReal.ofReal (r ^ (-lam)) * ∫⁻ y in closedBall x r, ‖f y‖ₑ ^ p ∂μ
      _ ≤ 1 * (ENNReal.ofReal ((2 * r) ^ (-lam)) * ∫⁻ y in ball x (2 * r), ‖f y‖ₑ ^ p ∂μ) := by
          rw [one_mul]
          exact mul_le_mul hpow_le
            (lintegral_mono_set (closedBall_subset_ball (lt_two_mul_self hr))) zero_le zero_le
      _ ≤ ENNReal.ofReal (max 1 (2 ^ lam)) * S :=
          mul_le_mul h1_le (le_iSup₂_of_le x (2 * r) (le_iSup_of_le h2r le_rfl)) zero_le zero_le

section NormedDomain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Whole-space Campanato comparison**: on a finite-dimensional real normed space with additive
Haar measure `μ`, for any real Banach space `G`, `1 ≤ p`, and locally integrable `f : E → G`,
`campanatoSeminormPow μ univ p lam f ≤ 2 ^ p * eMorreySeminormPow μ p lam f`. -/
theorem campanatoSeminormPow_univ_le_eMorreySeminormPow {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] {p : ℝ} (hp : 1 ≤ p) (lam : ℝ) {f : E → G}
    (hf : LocallyIntegrable f μ) :
    TauCeti.MeasureTheory.campanatoSeminormPow μ univ p lam f ≤
      (2 : ℝ≥0∞) ^ p * eMorreySeminormPow μ p lam f := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp_enn : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  refine TauCeti.MeasureTheory.campanatoSeminormPow_le_iff.mpr fun x _ r hr ↦ ?_
  rw [Measure.restrict_univ]
  have hQ_fin : μ (closedBall x r) ≠ ∞ := measure_closedBall_lt_top.ne
  have hf_on : IntegrableOn f (closedBall x r) μ :=
    hf.integrableOn_isCompact (isCompact_closedBall x r)
  have hosc := TauCeti.eLpNorm_sub_setAverage_le (μ := μ) (f := f) (s := closedBall x r) hQ_fin
    hp_enn 0
  have hsub_meas : AEStronglyMeasurable (fun y ↦ f y - ⨍ z in closedBall x r, f z ∂μ)
      (μ.restrict (closedBall x r)) := hf_on.aestronglyMeasurable.sub aestronglyMeasurable_const
  have hosc_pow : ∫⁻ y in closedBall x r, ‖f y - ⨍ z in closedBall x r, f z ∂μ‖ₑ ^ p ∂μ ≤
      (2 : ℝ≥0∞) ^ p * ∫⁻ y in closedBall x r, ‖f y‖ₑ ^ p ∂μ := by
    have h1 := ENNReal.rpow_le_rpow hosc hp0.le
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top hsub_meas,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top (by simpa [sub_zero] using hf_on.aestronglyMeasurable),
      ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at h1
    simpa only [sub_zero] using h1
  calc ENNReal.ofReal (r ^ (-lam)) *
        ∫⁻ y in closedBall x r, ‖f y - ⨍ z in closedBall x r, f z ∂μ‖ₑ ^ p ∂μ
    _ ≤ ENNReal.ofReal (r ^ (-lam)) *
          ((2 : ℝ≥0∞) ^ p * ∫⁻ y in closedBall x r, ‖f y‖ₑ ^ p ∂μ) :=
        mul_le_mul_right hosc_pow _
    _ = (2 : ℝ≥0∞) ^ p *
          (ENNReal.ofReal (r ^ (-lam)) * ∫⁻ y in closedBall x r, ‖f y‖ₑ ^ p ∂μ) :=
        mul_left_comm _ _ _
    _ ≤ (2 : ℝ≥0∞) ^ p * eMorreySeminormPow μ p lam f :=
        mul_le_mul_right (le_eMorreySeminormPow x hr) _

variable [BorelSpace E]

/-- Lebesgue differentiation upper bound along shrinking closed balls for functions with finite
Morrey `p`-power functional: for `μ`-a.e. `x`, there is a family `r ↦ A r` tending to `‖f x‖ₑ ^ p`
as `r → 0⁺` with `A r ≤ (eMorreySeminormPow μ p lam f / μ (closedBall 0 1)) * r ^ (lam - n)` for
`r ∈ (0, 1)`. -/
private lemma ae_exists_tendsto_le_morrey {G : Type*} [TopologicalSpace G]
    [ContinuousENorm G] (μ : Measure E) [μ.IsAddHaarMeasure] {p lam : ℝ} {f : E → G}
    (hf : AEStronglyMeasurable f μ) (hM_top : eMorreySeminormPow μ p lam f ≠ ∞) :
    ∀ᵐ x ∂μ, ∃ A : ℝ → ℝ≥0∞, Tendsto A (𝓝[>] 0) (𝓝 (‖f x‖ₑ ^ p)) ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0, A r ≤ eMorreySeminormPow μ p lam f / μ (closedBall (0 : E) 1) *
        ENNReal.ofReal (r ^ (lam - finrank ℝ E)) := by
  let M := eMorreySeminormPow μ p lam f
  have hballs : ∀ N : ℕ, ∀ᵐ x ∂μ.restrict (ball (0 : E) (N + 1)),
      ∃ A : ℝ → ℝ≥0∞, Tendsto A (𝓝[>] 0) (𝓝 (‖f x‖ₑ ^ p)) ∧
        ∀ᶠ r : ℝ in 𝓝[>] 0, A r ≤ M / μ (closedBall (0 : E) 1) *
          ENNReal.ofReal (r ^ (lam - finrank ℝ E)) := fun N ↦ by
    let B_N := closedBall (0 : E) (N + 2)
    let g_N : E → ℝ≥0∞ := B_N.indicator fun y ↦ ‖f y‖ₑ ^ p
    have hg_meas : AEMeasurable g_N μ :=
      (hf.eNorm.pow_const p).indicator measurableSet_closedBall
    have hg_fin : ∫⁻ y, g_N y ∂μ ≠ ∞ := by
      rw [lintegral_indicator measurableSet_closedBall]
      have hRN : (0 : ℝ) < (N : ℝ) + 2 := by positivity
      have hbound := le_eMorreySeminormPow (μ := μ) (p := p) (lam := lam) (f := f) 0 hRN
      have hr_ne0 : ENNReal.ofReal (((N : ℝ) + 2) ^ (-lam)) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hRN _)).ne'
      refine ne_top_of_le_ne_top (ENNReal.div_ne_top hM_top hr_ne0)
        ((ENNReal.le_div_iff_mul_le (.inl hr_ne0) (.inl ENNReal.ofReal_ne_top)).mpr ?_)
      rwa [mul_comm]
    have : IsFiniteMeasure (μ.withDensity g_N) := isFiniteMeasure_withDensity hg_fin
    filter_upwards [ae_restrict_of_ae
      (IsUnifLocDoublingMeasure.ae_tendsto_setLAverage_closedBall μ hg_meas),
      ae_restrict_mem measurableSet_ball] with x hx_tend hx_ball
    have hx_in : x ∈ B_N :=
      closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hx_ball)
    rw [show g_N x = ‖f x‖ₑ ^ p from indicator_of_mem hx_in _] at hx_tend
    refine ⟨fun r ↦ ⨍⁻ y in closedBall x r, g_N y ∂μ, hx_tend, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with r hr
    have hsub : closedBall x r ⊆ B_N := fun y hy ↦
      mem_closedBall.mpr ((dist_triangle y x 0).trans
        (by linarith [mem_closedBall.mp hy, mem_ball.mp hx_ball, hr.2]))
    rw [setLAverage_congr_fun measurableSet_closedBall (fun y hy ↦ indicator_of_mem (hsub hy) _),
      setLAverage_eq, μ.addHaar_closedBall' x hr.1.le, ← Real.rpow_natCast r]
    have hrn_pos : 0 < r ^ (finrank ℝ E : ℝ) := Real.rpow_pos_of_pos hr.1 _
    have hrn_ne0 : ENNReal.ofReal (r ^ (finrank ℝ E : ℝ)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hrn_pos).ne'
    have hsplit : (ENNReal.ofReal (r ^ (finrank ℝ E : ℝ)))⁻¹ =
        ENNReal.ofReal (r ^ (lam - finrank ℝ E)) * ENNReal.ofReal (r ^ (-lam)) := by
      rw [← ENNReal.ofReal_inv_of_pos hrn_pos, ← Real.rpow_neg hr.1.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.1.le _), ← Real.rpow_add hr.1,
        show lam - (finrank ℝ E : ℝ) + -lam = -(finrank ℝ E : ℝ) by ring]
    rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (.inl hrn_ne0) (.inl ENNReal.ofReal_ne_top),
      mul_comm (ENNReal.ofReal _)⁻¹, hsplit]
    calc (μ (closedBall (0 : E) 1))⁻¹ * (ENNReal.ofReal (r ^ (lam - finrank ℝ E)) *
          ENNReal.ofReal (r ^ (-lam))) * ∫⁻ y in closedBall x r, ‖f y‖ₑ ^ p ∂μ
      _ = (μ (closedBall (0 : E) 1))⁻¹ * (ENNReal.ofReal (r ^ (-lam)) *
            ∫⁻ y in closedBall x r, ‖f y‖ₑ ^ p ∂μ) *
              ENNReal.ofReal (r ^ (lam - finrank ℝ E)) := by ring
      _ ≤ M / μ (closedBall (0 : E) 1) * ENNReal.ofReal (r ^ (lam - finrank ℝ E)) := by
          rw [ENNReal.div_eq_inv_mul]
          exact mul_le_mul_left (mul_le_mul_right (le_eMorreySeminormPow x hr.1) _) _
  have h := (ae_restrict_iUnion_iff (fun N : ℕ ↦ ball (0 : E) (N + 1)) _).mpr hballs
  rwa [iUnion_ball_nat_succ, Measure.restrict_univ] at h

/-- **Endpoint `λ = finrank ℝ E`**: on a finite-dimensional real normed space `E` with additive Haar
measure `μ`, for `1 ≤ p` and `μ`-a.e. strongly measurable `f : E → G`,
`eMorreySeminorm μ p (finrank ℝ E) f = μ (closedBall 0 1) ^ (1 / p) * eLpNorm f ⊤ μ`. -/
theorem eMorreySeminorm_finrank_eq_eLpNorm_top {G : Type*} [TopologicalSpace G]
    [ContinuousENorm G] (μ : Measure E) [μ.IsAddHaarMeasure] {p : ℝ} (hp : 1 ≤ p) {f : E → G}
    (hf : AEStronglyMeasurable f μ) :
    eMorreySeminorm μ p (finrank ℝ E) f =
      μ (closedBall (0 : E) 1) ^ (1 / p) * eLpNorm f ⊤ μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hω₀ : μ (closedBall (0 : E) 1) ≠ 0 := (measure_closedBall_pos μ 0 one_pos).ne'
  have hω_top : μ (closedBall (0 : E) 1) ≠ ∞ := measure_closedBall_lt_top.ne
  refine le_antisymm ?_ ?_
  · have hpow_le : eMorreySeminormPow μ p (finrank ℝ E) f ≤
        μ (closedBall (0 : E) 1) * eLpNorm f ⊤ μ ^ p := by
      refine eMorreySeminormPow_le_iff.mpr fun x r hr ↦ ?_
      have hae : ∀ᵐ y ∂μ.restrict (closedBall x r), ‖f y‖ₑ ^ p ≤ eLpNorm f ⊤ μ ^ p :=
        ae_restrict_of_ae (ae_le_eLpNormEssSup.mono fun _ hy ↦
          ENNReal.rpow_le_rpow (hy.trans (eLpNorm_exponent_top hf).symm.le) hp0.le)
      calc ENNReal.ofReal (r ^ (-(finrank ℝ E : ℝ))) *
            ∫⁻ y in closedBall x r, ‖f y‖ₑ ^ p ∂μ
        _ ≤ ENNReal.ofReal (r ^ (-(finrank ℝ E : ℝ))) *
              (eLpNorm f ⊤ μ ^ p * μ (closedBall x r)) := by
            refine mul_le_mul_right ((lintegral_mono_ae hae).trans_eq ?_) _
            rw [setLIntegral_const]
        _ = μ (closedBall (0 : E) 1) * eLpNorm f ⊤ μ ^ p := by
            rw [μ.addHaar_closedBall' x hr.le, ← Real.rpow_natCast r]
            have hrc : ENNReal.ofReal (r ^ (-(finrank ℝ E : ℝ))) *
                ENNReal.ofReal (r ^ (finrank ℝ E : ℝ)) = 1 := by
              rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hr, neg_add_cancel,
                Real.rpow_zero, ENNReal.ofReal_one]
            calc ENNReal.ofReal (r ^ (-(finrank ℝ E : ℝ))) *
                  (eLpNorm f ⊤ μ ^ p * (ENNReal.ofReal (r ^ (finrank ℝ E : ℝ)) *
                    μ (closedBall (0 : E) 1)))
              _ = (ENNReal.ofReal (r ^ (-(finrank ℝ E : ℝ))) *
                    ENNReal.ofReal (r ^ (finrank ℝ E : ℝ))) *
                      (μ (closedBall (0 : E) 1) * eLpNorm f ⊤ μ ^ p) := by ring
              _ = μ (closedBall (0 : E) 1) * eLpNorm f ⊤ μ ^ p := by rw [hrc, one_mul]
    rw [eMorreySeminorm_def]
    refine (ENNReal.rpow_le_rpow hpow_le (by positivity)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  · rcases eq_or_ne (eMorreySeminormPow μ p (finrank ℝ E) f) ∞ with hM_top | hM_top
    · rw [eMorreySeminorm_def, hM_top, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp0)]; exact le_top
    let M := eMorreySeminormPow μ p (finrank ℝ E) f
    have hae_le : ∀ᵐ x ∂μ, ‖f x‖ₑ ^ p ≤ M / μ (closedBall (0 : E) 1) := by
      filter_upwards [ae_exists_tendsto_le_morrey μ hf hM_top] with x ⟨A, hx_tend, hev⟩
      refine isClosed_Iic.mem_of_tendsto hx_tend (hev.mono fun r hr ↦ ?_)
      simpa [sub_self] using hr
    have heLp : eLpNorm f ⊤ μ ≤ (M / μ (closedBall (0 : E) 1)) ^ (1 / p) := by
      rw [eLpNorm_exponent_top hf]
      refine eLpNormEssSup_le_of_ae_eNorm_bound (hae_le.mono fun x hx ↦ ?_)
      have h1 := ENNReal.rpow_le_rpow hx (one_div_nonneg.mpr hp0.le)
      rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at h1
    have hω_rpow0 : μ (closedBall (0 : E) 1) ^ (1 / p) ≠ 0 :=
      (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hω₀) hω_top).ne'
    have hω_rpow_top : μ (closedBall (0 : E) 1) ^ (1 / p) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) hω_top
    calc μ (closedBall (0 : E) 1) ^ (1 / p) * eLpNorm f ⊤ μ
      _ ≤ μ (closedBall (0 : E) 1) ^ (1 / p) * (M / μ (closedBall (0 : E) 1)) ^ (1 / p) :=
          mul_le_mul_right heLp _
      _ = eMorreySeminorm μ p (finrank ℝ E) f := by
          rw [ENNReal.div_rpow_of_nonneg _ _ (by positivity), mul_comm,
            ENNReal.div_mul_cancel hω_rpow0 hω_rpow_top, eMorreySeminorm_def]

/-- **Supercritical Morrey triviality (`finrank ℝ E < lam`)**: on a finite-dimensional real normed
space `E` with additive Haar measure `μ`, for `1 ≤ p` and `finrank ℝ E < lam`, every
`f ∈ ℳ^{p, λ}(E, G; μ)` vanishes `μ`-almost everywhere. -/
theorem ae_eq_zero_of_memMorrey_of_finrank_lt {G : Type*} [NormedAddCommGroup G]
    {p lam : ℝ} (hp : 1 ≤ p) (hlam : (finrank ℝ E : ℝ) < lam) {f : E → G}
    (hf : MemMorrey μ p lam f) :
    f =ᵐ[μ] 0 := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hM_lt : eMorreySeminormPow μ p lam f < ∞ := hf.eMorreySeminormPow_lt_top hp0
  let M := eMorreySeminormPow μ p lam f
  have hω₀ : μ (closedBall (0 : E) 1) ≠ 0 := (measure_closedBall_pos μ 0 one_pos).ne'
  have htend0 : Tendsto (fun r : ℝ ↦ M / μ (closedBall (0 : E) 1) *
      ENNReal.ofReal (r ^ (lam - finrank ℝ E))) (𝓝[>] 0) (𝓝 0) := by
    have hsub_pos : 0 < lam - finrank ℝ E := sub_pos.mpr hlam
    have hreal0 : Tendsto (fun r : ℝ ↦ r ^ (lam - finrank ℝ E)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hsub_pos.ne'] using
        ((Real.continuous_rpow_const hsub_pos.le).tendsto 0).mono_left nhdsWithin_le_nhds
    have henn0 : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (r ^ (lam - finrank ℝ E)))
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hreal0
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul henn0 (.inr (ENNReal.div_ne_top hM_lt.ne hω₀))
  filter_upwards [ae_exists_tendsto_le_morrey μ hf.1 hM_lt.ne] with x ⟨A, hx_tend, hev⟩
  have hx0 : ‖f x‖ₑ ^ p = 0 := tendsto_nhds_unique hx_tend
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend0
      (.of_forall fun _ ↦ zero_le) hev)
  simp only [ENNReal.rpow_eq_zero_iff, not_lt_of_gt hp0, and_false, or_false] at hx0
  exact eNorm_eq_zero.mp hx0.1

end NormedDomain

end ScaleAndCampanato

end MeasureTheory
