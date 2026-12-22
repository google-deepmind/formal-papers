/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Interpolation.HilbertRieszThorin
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Function.SimpleFunc.Basic
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense

/-!
# Hilbert-Space Riesz–Thorin Interpolation for $L^2$ Operators

This module extends the simple-function Hilbert-space Riesz–Thorin interpolation theorems of
`PaperLib.Analysis.Interpolation.HilbertRieszThorin` to bounded $\mathbb{C}$-linear operators
$T \colon L^2(\mu; E) \to L^2(\nu; E)$ satisfying endpoint $L^{p_i} \to L^{q_i}$ bounds on
$L^2 \cap L^{p_i}$, and deduces the corresponding $L^p \to L^p$ operator-norm bound for any
bounded operator $S \colon L^p(\mu; E) \to L^p(\nu; E)$ agreeing almost everywhere with $T$ on
$L^2 \cap L^p$.

All results in this module are proved under standard Lean axioms.

## References

* M. A. Perelmuter, *A short note on Meyers' theorem*, arXiv:2608.07030 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace MeasureTheory

open TauCeti

section Helpers

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}

private theorem memLp_restrict_of_measure_lt_top [NormedAddCommGroup E]
    (g : SimpleFunc α E) {s : Set α} (hsm : MeasurableSet s) (hs : μ s < ∞) (r : ℝ≥0∞) :
    MemLp (g.restrict s) r μ := by
  refine SimpleFunc.memLp_of_finite_measure_preimage r fun v hv ↦ ?_
  have hsub : (g.restrict s) ⁻¹' {v} ⊆ s := by
    intro x hx
    by_contra hxs
    have h0 : g.restrict s x = 0 := by
      rw [SimpleFunc.restrict_apply _ hsm, Set.indicator_of_notMem hxs]
    exact hv (hx.symm.trans h0)
  exact (measure_mono hsub).trans_lt hs

private theorem eLpNorm_apply_toLp_le_hilbert [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : Lp E 2 μ →L[ℂ] Lp E 2 ν)
    {p₀ p₁ p q₀ q₁ q : ℝ≥0∞} (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (hν : q ≠ ∞ ∨ SigmaFinite ν) {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f : Lp E 2 μ, MemLp f p₀ μ → eLpNorm (T f) q₀ ν ≤ M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f : Lp E 2 μ, MemLp f p₁ μ → eLpNorm (T f) q₁ ν ≤ M₁ * eLpNorm f p₁ μ)
    (s : SimpleFunc α E) (hs : MemLp s 2 μ) :
    eLpNorm (T (hs.toLp s)) q ν ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm s p μ := by
  set supp : Set α := (s ⁻¹' {0})ᶜ with hsupp_def
  have hsuppm : MeasurableSet supp := (s.measurableSet_fiber 0).compl
  have hsupp : μ supp < ∞ := by
    classical
    have hsub : supp ⊆ ⋃ v ∈ s.range.erase 0, s ⁻¹' {v} := by
      intro x hx
      refine Set.mem_biUnion (Finset.mem_erase.2 ⟨hx, s.mem_range_self x⟩) rfl
    refine (measure_mono hsub).trans_lt ?_
    refine (measure_biUnion_finset_le _ _).trans_lt (ENNReal.sum_lt_top.2 fun v hv ↦ ?_)
    exact SimpleFunc.measure_preimage_lt_top_of_memLp ENNReal.ofNat_ne_top s hs v
      (Finset.mem_erase.1 hv).1
  have hg2 : ∀ g : SimpleFunc α E, MemLp (g.restrict supp) 2 μ :=
    fun g ↦ memLp_restrict_of_measure_lt_top g hsuppm hsupp 2
  let U : SimpleFunc α E →ₗ[ℂ] (β →ₘ[ν] E) :=
    { toFun := fun g ↦ (T ((hg2 g).toLp (g.restrict supp)) : β →ₘ[ν] E)
      map_add' := fun a b ↦ by
        have hres : (a + b).restrict supp = a.restrict supp + b.restrict supp := by
          ext x
          by_cases hx : x ∈ supp <;> simp [SimpleFunc.restrict_apply _ hsuppm, hx]
        have h : T ((hg2 (a + b)).toLp ((a + b).restrict supp)) =
            T ((hg2 a).toLp (a.restrict supp)) + T ((hg2 b).toLp (b.restrict supp)) := by
          rw [← map_add, ← MemLp.toLp_add]
          exact congrArg T (MemLp.toLp_congr _ _ (by rw [hres]; simp))
        exact congrArg (fun u : Lp E 2 ν ↦ (u : β →ₘ[ν] E)) h
      map_smul' := fun c a ↦ by
        have hres : (c • a).restrict supp = c • a.restrict supp := by
          ext x
          by_cases hx : x ∈ supp <;> simp [SimpleFunc.restrict_apply _ hsuppm, hx]
        have h : T ((hg2 (c • a)).toLp ((c • a).restrict supp)) =
            c • T ((hg2 a).toLp (a.restrict supp)) := by
          rw [← map_smul, ← MemLp.toLp_const_smul]
          exact congrArg T (MemLp.toLp_congr _ _ (by rw [hres]; simp))
        exact congrArg (fun u : Lp E 2 ν ↦ (u : β →ₘ[ν] E)) h }
  have hrestrict_le : ∀ (g : SimpleFunc α E) (r : ℝ≥0∞),
      eLpNorm (g.restrict supp) r μ ≤ eLpNorm g r μ := fun g r ↦
    eLpNorm_mono_ae (g.restrict supp).aestronglyMeasurable <| Filter.Eventually.of_forall fun x ↦ by
      rw [SimpleFunc.restrict_apply _ hsuppm]
      by_cases hx : x ∈ supp <;> simp [hx]
  have hU₀ : ∀ g, eLpNorm (U g) q₀ ν ≤ M₀ * eLpNorm g p₀ μ := fun g ↦ by
    have hgp₀ : MemLp ((hg2 g).toLp (g.restrict supp)) p₀ μ :=
      (memLp_restrict_of_measure_lt_top g hsuppm hsupp p₀).ae_eq (hg2 g).coeFn_toLp.symm
    calc eLpNorm (U g) q₀ ν
        ≤ M₀ * eLpNorm ((hg2 g).toLp (g.restrict supp)) p₀ μ := h₀ _ hgp₀
      _ = M₀ * eLpNorm (g.restrict supp) p₀ μ := by rw [eLpNorm_congr_ae (hg2 g).coeFn_toLp]
      _ ≤ M₀ * eLpNorm g p₀ μ := by gcongr; exact hrestrict_le g p₀
  have hU₁ : ∀ g, eLpNorm (U g) q₁ ν ≤ M₁ * eLpNorm g p₁ μ := fun g ↦ by
    have hgp₁ : MemLp ((hg2 g).toLp (g.restrict supp)) p₁ μ :=
      (memLp_restrict_of_measure_lt_top g hsuppm hsupp p₁).ae_eq (hg2 g).coeFn_toLp.symm
    calc eLpNorm (U g) q₁ ν
        ≤ M₁ * eLpNorm ((hg2 g).toLp (g.restrict supp)) p₁ μ := h₁ _ hgp₁
      _ = M₁ * eLpNorm (g.restrict supp) p₁ μ := by rw [eLpNorm_congr_ae (hg2 g).coeFn_toLp]
      _ ≤ M₁ * eLpNorm g p₁ μ := by gcongr; exact hrestrict_le g p₁
  have hs_res : s.restrict supp = s := by
    ext x
    rw [SimpleFunc.restrict_apply _ hsuppm]
    by_cases hx : s x = 0
    · have hxE : x ∉ supp := by simp [hsupp_def, hx]
      simp [hxE, hx]
    · have hxE : x ∈ supp := by simp [hsupp_def, hx]
      simp [hxE]
  have hUs : U s = (T (hs.toLp s) : β →ₘ[ν] E) := by
    refine congrArg (fun u : Lp E 2 ν ↦ (u : β →ₘ[ν] E)) (congrArg T ?_)
    exact MemLp.toLp_congr _ _ (by rw [hs_res])
  rcases hν with hqtop | hσ
  · have key := eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_hilbert_of_ne_top hq₀ hq₁ hθ hp hq hqtop
      hU₀ hU₁ s
    rwa [hUs] at key
  · have key := eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_hilbert hq₀ hq₁ hθ hp hq hU₀ hU₁ s
    rwa [hUs] at key

private theorem eLpNorm_apply_le_of_ne_top_or_sigmaFinite_hilbert
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace E] [BorelSpace E]
    (T : Lp E 2 μ →L[ℂ] Lp E 2 ν)
    {p₀ p₁ p q₀ q₁ q : ℝ≥0∞} (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (hν : q ≠ ∞ ∨ SigmaFinite ν) {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f : Lp E 2 μ, MemLp f p₀ μ → eLpNorm (T f) q₀ ν ≤ M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f : Lp E 2 μ, MemLp f p₁ μ → eLpNorm (T f) q₁ ν ≤ M₁ * eLpNorm f p₁ μ)
    (f : Lp E 2 μ) (hf : MemLp f p μ) :
    eLpNorm (T f) q ν ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ := by
  have hθ' := Set.Ioo_subset_Icc_self hθ
  rcases eq_or_ne p ∞ with rfl | hptop
  · obtain ⟨rfl, rfl⟩ := (eq_top_iff_of_inv_eq hθ hp).1 rfl
    have h1θ : 0 ≤ 1 - θ := sub_nonneg.2 hθ.2.le
    calc eLpNorm (T f) q ν
        ≤ eLpNorm (T f) q₀ ν ^ (1 - θ) * eLpNorm (T f) q₁ ν ^ θ :=
          eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow hθ' hq
      _ ≤ (M₀ * eLpNorm f ∞ μ) ^ (1 - θ) * (M₁ * eLpNorm f ∞ μ) ^ θ :=
          mul_le_mul' (ENNReal.rpow_le_rpow (h₀ f hf) h1θ)
            (ENNReal.rpow_le_rpow (h₁ f hf) hθ.1.le)
      _ = ((M₀ : ℝ≥0∞) ^ (1 - θ) * (M₁ : ℝ≥0∞) ^ θ) *
            (eLpNorm f ∞ μ ^ (1 - θ) * eLpNorm f ∞ μ ^ θ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ h1θ, ENNReal.mul_rpow_of_nonneg _ _ hθ.1.le]
          ring
      _ = ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f ∞ μ := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ h1θ hθ.1.le, sub_add_cancel, ENNReal.rpow_one,
            ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ h1θ,
            ENNReal.coe_rpow_of_nonneg _ hθ.1.le]
  · exact T.continuous.eLpNorm_apply_le_of_forall_simpleFunc ENNReal.ofNat_ne_top
      (eLpNorm_apply_toLp_le_hilbert T hq₀ hq₁ hθ hp hq hν h₀ h₁) f

end Helpers

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Hilbert-space Riesz–Thorin interpolation on `L²` for finite target exponent.**
If `T : L²(μ; E) → L²(ν; E)` is a bounded complex-linear operator satisfying
`‖T f‖_{q₀} ≤ M₀ ‖f‖_{p₀}` on `L² ∩ L^{p₀}` and `‖T f‖_{q₁} ≤ M₁ ‖f‖_{p₁}` on `L² ∩ L^{p₁}`
with `1 ≤ p₀, p₁, q₀, q₁ ≤ ∞`, then for `0 < θ < 1` and intermediate exponents `p, q` with
`q < ∞`, `‖T f‖_q ≤ M₀ ^ (1 - θ) M₁ ^ θ ‖f‖_p` for every `f ∈ L²(μ; E) ∩ Lᵖ(μ; E)`. -/
theorem eLpNorm_apply_le_rpow_mul_rpow_mul_eLpNorm_hilbert_of_ne_top
    [MeasurableSpace E] [BorelSpace E]
    (T : Lp E 2 μ →L[ℂ] Lp E 2 ν) {p₀ p₁ p q₀ q₁ q : ℝ≥0∞}
    (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (hqtop : q ≠ ∞) {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f : Lp E 2 μ, MemLp f p₀ μ → eLpNorm (T f) q₀ ν ≤ M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f : Lp E 2 μ, MemLp f p₁ μ → eLpNorm (T f) q₁ ν ≤ M₁ * eLpNorm f p₁ μ)
    (f : Lp E 2 μ) (hf : MemLp f p μ) :
    eLpNorm (T f) q ν ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ :=
  eLpNorm_apply_le_of_ne_top_or_sigmaFinite_hilbert T hp₀ hp₁ hq₀ hq₁ hθ hp hq
    (Or.inl hqtop) h₀ h₁ f hf

/-- **Hilbert-space Riesz–Thorin interpolation on `L²`.**
On a σ-finite target space `(β, ν)`, if `T : L²(μ; E) → L²(ν; E)` is a bounded complex-linear
operator satisfying `‖T f‖_{q₀} ≤ M₀ ‖f‖_{p₀}` on `L² ∩ L^{p₀}` and `‖T f‖_{q₁} ≤ M₁ ‖f‖_{p₁}`
on `L² ∩ L^{p₁}` with `1 ≤ p₀, p₁, q₀, q₁ ≤ ∞`, then for `0 < θ < 1` and intermediate exponents
`p, q`, `‖T f‖_q ≤ M₀ ^ (1 - θ) M₁ ^ θ ‖f‖_p` for every `f ∈ L²(μ; E) ∩ Lᵖ(μ; E)`. -/
theorem eLpNorm_apply_le_rpow_mul_rpow_mul_eLpNorm_hilbert
    [SigmaFinite ν] [MeasurableSpace E] [BorelSpace E]
    (T : Lp E 2 μ →L[ℂ] Lp E 2 ν) {p₀ p₁ p q₀ q₁ q : ℝ≥0∞}
    (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f : Lp E 2 μ, MemLp f p₀ μ → eLpNorm (T f) q₀ ν ≤ M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f : Lp E 2 μ, MemLp f p₁ μ → eLpNorm (T f) q₁ ν ≤ M₁ * eLpNorm f p₁ μ)
    (f : Lp E 2 μ) (hf : MemLp f p μ) :
    eLpNorm (T f) q ν ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ :=
  eLpNorm_apply_le_of_ne_top_or_sigmaFinite_hilbert T hp₀ hp₁ hq₀ hq₁ hθ hp hq
    (Or.inr ‹_›) h₀ h₁ f hf

/-- **Operator-norm Riesz–Thorin bound on `Lᵖ` for Hilbert-space-valued functions.**
If `T : L²(μ; E) → L²(ν; E)` satisfies `L^{p₀} → L^{p₀}` bound `M₀` and `L^{p₁} → L^{p₁}`
bound `M₁` on `L² ∩ L^{pᵢ}` (`1 ≤ p₀, p₁ ≤ ∞`), and `S : Lᵖ(μ; E) → Lᵖ(ν; E)` (`1 ≤ p < ∞`,
`1 / p = (1 - θ) / p₀ + θ / p₁`, `0 < θ < 1`) agrees a.e. with `T` on `L² ∩ Lᵖ`, then
`‖S‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ`. -/
theorem opNorm_le_rpow_mul_rpow_of_L2_hilbert
    [MeasurableSpace E] [BorelSpace E]
    (T : Lp E 2 μ →L[ℂ] Lp E 2 ν) {p₀ p₁ p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f : Lp E 2 μ, MemLp f p₀ μ → eLpNorm (T f) p₀ ν ≤ M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f : Lp E 2 μ, MemLp f p₁ μ → eLpNorm (T f) p₁ ν ≤ M₁ * eLpNorm f p₁ μ)
    (S : Lp E p μ →L[ℂ] Lp E p ν)
    (hST : ∀ (f : Lp E 2 μ) (hf : MemLp f p μ), (S (hf.toLp f) : β → E) =ᵐ[ν] T f) :
    ‖S‖ ≤ (M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ := by
  set C : ℝ≥0 := M₀ ^ (1 - θ) * M₁ ^ θ
  have hC : (C : ℝ) = (M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ := by
    simp [C, NNReal.coe_mul, NNReal.coe_rpow]
  rw [← hC]
  refine ContinuousLinearMap.opNorm_le_bound S C.coe_nonneg fun x ↦ ?_
  have hclosed : IsClosed {y : Lp E p μ | ‖S y‖ ≤ (C : ℝ) * ‖y‖} :=
    isClosed_le (continuous_norm.comp S.continuous) (continuous_const.mul continuous_norm)
  have hdense : Dense {y : Lp E p μ | MemLp (y : α → E) 2 μ} :=
    Lp.dense_setOf_memLp hp_top 2
  have hsub : Set.univ ⊆ {y : Lp E p μ | ‖S y‖ ≤ (C : ℝ) * ‖y‖} := by
    rw [← hdense.closure_eq]
    refine hclosed.closure_subset_iff.2 fun y hy ↦ ?_
    have hy₂ : MemLp (y : α → E) 2 μ := hy
    set y₂ : Lp E 2 μ := hy₂.toLp (y : α → E)
    have hy₂p : MemLp (y₂ : α → E) p μ := (Lp.memLp y).ae_eq hy₂.coeFn_toLp.symm
    have heq : hy₂p.toLp (y₂ : α → E) = y := Lp.ext (hy₂p.coeFn_toLp.trans hy₂.coeFn_toLp)
    have hSy : (S y : β → E) =ᵐ[ν] T y₂ := by
      have h1 := hST y₂ hy₂p
      rwa [heq] at h1
    have hbound : eLpNorm (S y) p ν ≤ (C : ℝ≥0∞) * eLpNorm y p μ := by
      calc eLpNorm (S y) p ν = eLpNorm (T y₂) p ν := eLpNorm_congr_ae hSy
        _ ≤ (C : ℝ≥0∞) * eLpNorm y₂ p μ :=
            eLpNorm_apply_le_rpow_mul_rpow_mul_eLpNorm_hilbert_of_ne_top T hp₀ hp₁ hp₀ hp₁ hθ
              hp hp hp_top h₀ h₁ y₂ hy₂p
        _ = (C : ℝ≥0∞) * eLpNorm y p μ := by rw [eLpNorm_congr_ae hy₂.coeFn_toLp]
    change ‖S y‖ ≤ (C : ℝ) * ‖y‖
    rw [Lp.norm_def, Lp.norm_def]
    have htoReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top y)) hbound
    simpa [ENNReal.toReal_mul] using htoReal
  exact hsub (Set.mem_univ x)

end MeasureTheory
