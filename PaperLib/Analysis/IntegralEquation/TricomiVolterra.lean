module

public import PaperLib.Analysis.IntegralEquation.Compact
public import PaperLib.Analysis.Spectral.GeneralizedDrazin.Basic

import Mathlib.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Iterated

/-!
# Tricomi Quasinilpotency and Second-Kind Solvability for $L^2$ Volterra Kernels

Let $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ (`[RCLike 𝕜]`) and let $\mu_{a, b}$ denote Lebesgue
measure on $\mathbb{R}$ restricted to $[a, b]$. A square-integrable kernel
$K \in L^2([a, b]^2, \mu_{a, b} \otimes \mu_{a, b}; \mathbb{K})$ is a *forward $L^2$ Volterra
kernel* (`MeasureTheory.IsForwardVolterraKernelL2`) if $K(p, \omega) = 0$ almost everywhere for
$p < \omega$, and a *backward $L^2$ Volterra kernel* (`MeasureTheory.IsBackwardVolterraKernelL2`)
if $K(p, \omega) = 0$ almost everywhere for $\omega < p$.

Without any continuity or pointwise boundedness assumptions on $K$, Tricomi's method combines
slicewise Cauchy–Schwarz bounds with a one-dimensional Tonelli simplex identity in
$\mathbb{R}_{\ge 0}^\infty$ for the row-energy primitive to establish the iterated Hilbert–Schmidt
estimate $\|K^{\diamond (n + 2)}\|_{L^2} \le \|K\|_{L^2}^{n + 2} / \sqrt{n!}$. Consequently, the
associated Hilbert–Schmidt integral operator $\mathcal{T}_K$ is quasinilpotent (with spectrum
$\{0\}$ whenever $a < b$), $I - z \mathcal{T}_K$ and $I + \mathcal{T}_K$ are globally invertible,
and every second-kind equation $\mathcal{T}_K f + f = g$ in $L^2([a, b]; \mathbb{K})$ is uniquely
solved by the unconditionally convergent alternating Neumann series
$\sum_{m = 0}^\infty (-1)^m \mathcal{T}_K^m g$.

## Main declarations

- `MeasureTheory.IsForwardVolterraKernelL2`, `MeasureTheory.IsBackwardVolterraKernelL2`,
  `MeasureTheory.IsForwardVolterraKernelL2.coeFn_hilbertSchmidtIntegralCLM`,
  `MeasureTheory.IsBackwardVolterraKernelL2.coeFn_hilbertSchmidtIntegralCLM`: forward and backward
  $L^2$ Volterra kernel predicates on $[a, b]$ and a.e. causal/anti-causal integral formulas.
- `MeasureTheory.isForwardVolterraKernelL2_adjointKernelL2_iff`,
  `MeasureTheory.isBackwardVolterraKernelL2_adjointKernelL2_iff`,
  `MeasureTheory.IsForwardVolterraKernelL2.compKernelL2`,
  `MeasureTheory.IsForwardVolterraKernelL2.iteratedKernelL2`,
  `MeasureTheory.IsBackwardVolterraKernelL2.compKernelL2`,
  `MeasureTheory.IsBackwardVolterraKernelL2.iteratedKernelL2`: adjoint duality and composition
  closure.
- `MeasureTheory.IsForwardVolterraKernelL2.norm_iteratedKernelL2_succ_le`,
  `MeasureTheory.IsForwardVolterraKernelL2.norm_hilbertSchmidtIntegralCLM_pow_add_two_le`,
  `MeasureTheory.IsBackwardVolterraKernelL2.norm_iteratedKernelL2_succ_le`,
  `MeasureTheory.IsBackwardVolterraKernelL2.norm_hilbertSchmidtIntegralCLM_pow_add_two_le`:
  Tricomi's $1 / \sqrt{n!}$ iterated Hilbert–Schmidt and operator-power bounds.
- `MeasureTheory.IsForwardVolterraKernelL2.isQuasinilpotent`,
  `MeasureTheory.IsBackwardVolterraKernelL2.isQuasinilpotent`,
  `MeasureTheory.IsForwardVolterraKernelL2.spectrum_hilbertSchmidtIntegralCLM`,
  `MeasureTheory.IsBackwardVolterraKernelL2.spectrum_hilbertSchmidtIntegralCLM`,
  `MeasureTheory.IsForwardVolterraKernelL2.isUnit_one_sub_smul`,
  `MeasureTheory.IsForwardVolterraKernelL2.isUnit_one_add`,
  `MeasureTheory.IsForwardVolterraKernelL2.existsUnique_add_eq`,
  `MeasureTheory.IsForwardVolterraKernelL2.summable_neg_one_pow_smul_pow_apply`,
  `MeasureTheory.IsForwardVolterraKernelL2.hilbertSchmidtIntegralCLM_tsum_add_tsum_eq`,
  `MeasureTheory.IsForwardVolterraKernelL2.add_eq_iff_eq_tsum` (and `IsBackwardVolterraKernelL2`
  counterparts): quasinilpotency, spectrum $\{0\}$, and global Neumann series solvability.
- `MeasureTheory.linearForwardVolterraKernelL2`,
  `MeasureTheory.exists_nonconst_isForwardVolterraKernelL2_unitIcc`,
  `MeasureTheory.not_volterra_and_not_injective_const_neg_one_unitIcc`: unit-interval witnesses.

## References

* James W. Webber, *Generalized Abel equations and applications to translation invariant Radon
  transforms*, arXiv:2306.08180 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set
open scoped ENNReal Topology ComplexConjugate

namespace MeasureTheory

/-! ### 1. Forward and backward $L^2$ Volterra kernels and pointwise a.e. action -/

section DefinitionsAndAction

/-- A square-integrable kernel $K \in L^2([a, b]^2; \mathbb{K})$ is a **forward $L^2$ Volterra
kernel** on $[a, b]$ if $K(p, \omega) = 0$ for $(\mu_{a, b} \otimes \mu_{a, b})$-almost every
$(p, \omega)$ with $p < \omega$, where $\mu_{a, b} = \mathrm{Leb}|_{[a, b]}$. -/
def IsForwardVolterraKernelL2 {𝕜 : Type*} [RCLike 𝕜] (a b : ℝ)
    (K : Lp 𝕜 2 ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b)))) : Prop :=
  ∀ᵐ q ∂((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b))), q.1 < q.2 → K q = 0

theorem isForwardVolterraKernelL2_def {𝕜 : Type*} [RCLike 𝕜] (a b : ℝ)
    (K : Lp 𝕜 2 ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b)))) :
    IsForwardVolterraKernelL2 a b K ↔
      ∀ᵐ q ∂((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b))), q.1 < q.2 → K q = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isForwardVolterraKernelL2_iff {𝕜 : Type*} [RCLike 𝕜] {a b : ℝ}
    {K : Lp 𝕜 2 ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b)))} :
    IsForwardVolterraKernelL2 a b K ↔
      ∀ᵐ q ∂((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b))), q.1 < q.2 → K q = 0 :=
  Iff.rfl

/-- A square-integrable kernel $K \in L^2([a, b]^2; \mathbb{K})$ is a **backward $L^2$ Volterra
kernel** on $[a, b]$ if $K(p, \omega) = 0$ for $(\mu_{a, b} \otimes \mu_{a, b})$-almost every
$(p, \omega)$ with $\omega < p$, where $\mu_{a, b} = \mathrm{Leb}|_{[a, b]}$. -/
def IsBackwardVolterraKernelL2 {𝕜 : Type*} [RCLike 𝕜] (a b : ℝ)
    (K : Lp 𝕜 2 ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b)))) : Prop :=
  ∀ᵐ q ∂((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b))), q.2 < q.1 → K q = 0

theorem isBackwardVolterraKernelL2_def {𝕜 : Type*} [RCLike 𝕜] (a b : ℝ)
    (K : Lp 𝕜 2 ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b)))) :
    IsBackwardVolterraKernelL2 a b K ↔
      ∀ᵐ q ∂((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b))), q.2 < q.1 → K q = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isBackwardVolterraKernelL2_iff {𝕜 : Type*} [RCLike 𝕜] {a b : ℝ}
    {K : Lp 𝕜 2 ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b)))} :
    IsBackwardVolterraKernelL2 a b K ↔
      ∀ᵐ q ∂((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b))), q.2 < q.1 → K q = 0 :=
  Iff.rfl

/-- The zero kernel on $[a, b]^2$ is a forward $L^2$ Volterra kernel. -/
theorem isForwardVolterraKernelL2_zero (𝕜 : Type*) [RCLike 𝕜] (a b : ℝ) :
    IsForwardVolterraKernelL2 a b
      (0 : Lp 𝕜 2 ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b)))) := by
  rw [isForwardVolterraKernelL2_iff]
  filter_upwards [Lp.coeFn_zero 𝕜 2
    ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b)))] with q hq _
  exact hq

/-- The zero kernel on $[a, b]^2$ is a backward $L^2$ Volterra kernel. -/
theorem isBackwardVolterraKernelL2_zero (𝕜 : Type*) [RCLike 𝕜] (a b : ℝ) :
    IsBackwardVolterraKernelL2 a b
      (0 : Lp 𝕜 2 ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b)))) := by
  rw [isBackwardVolterraKernelL2_iff]
  filter_upwards [Lp.coeFn_zero 𝕜 2
    ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b)))] with q hq _
  exact hq

/-- **Pointwise almost-everywhere causal action of a forward $L^2$ Volterra kernel**:
$(\mathcal{T}_K f)(p) = \int_{[a, p]} K(p, \omega)\,f(\omega)\,d\omega$ for $\mu_{a, b}$-almost
every $p \in [a, b]$. -/
theorem IsForwardVolterraKernelL2.coeFn_hilbertSchmidtIntegralCLM {𝕜 : Type*} [RCLike 𝕜]
    {a b : ℝ} {K : Lp 𝕜 2 ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b)))}
    (hK : IsForwardVolterraKernelL2 a b K) (f : Lp 𝕜 2 (volume.restrict (Icc a b))) :
    ∀ᵐ p ∂(volume.restrict (Icc a b)),
      hilbertSchmidtIntegralCLM K f p = ∫ ω in Icc a p, K (p, ω) * f ω := by
  filter_upwards [MeasureTheory.coeFn_hilbertSchmidtIntegralCLM K f,
    Measure.ae_ae_of_ae_prod (isForwardVolterraKernelL2_iff.1 hK),
    ae_restrict_mem measurableSet_Icc] with p hTp hKp hp
  rw [hTp, ← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (((ae_restrict_iff' measurableSet_Icc).1 hKp).mono fun ω hω ↦ ?_)
  by_cases hmem : ω ∈ Icc a b
  · by_cases hle : ω ≤ p
    · have hmem' : ω ∈ Icc a p := ⟨hmem.1, hle⟩
      simp [hmem, hmem']
    · have hnot : ω ∉ Icc a p := fun h ↦ hle h.2
      simp [hmem, hnot, hω hmem (not_le.1 hle)]
  · have hnot : ω ∉ Icc a p := fun h ↦ hmem ⟨h.1, h.2.trans hp.2⟩
    simp [hmem, hnot]

/-- **Pointwise almost-everywhere anti-causal action of a backward $L^2$ Volterra kernel**:
$(\mathcal{T}_K f)(p) = \int_{[p, b]} K(p, \omega)\,f(\omega)\,d\omega$ for $\mu_{a, b}$-almost
every $p \in [a, b]$. -/
theorem IsBackwardVolterraKernelL2.coeFn_hilbertSchmidtIntegralCLM {𝕜 : Type*} [RCLike 𝕜]
    {a b : ℝ} {K : Lp 𝕜 2 ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b)))}
    (hK : IsBackwardVolterraKernelL2 a b K) (f : Lp 𝕜 2 (volume.restrict (Icc a b))) :
    ∀ᵐ p ∂(volume.restrict (Icc a b)),
      hilbertSchmidtIntegralCLM K f p = ∫ ω in Icc p b, K (p, ω) * f ω := by
  filter_upwards [MeasureTheory.coeFn_hilbertSchmidtIntegralCLM K f,
    Measure.ae_ae_of_ae_prod (isBackwardVolterraKernelL2_iff.1 hK),
    ae_restrict_mem measurableSet_Icc] with p hTp hKp hp
  rw [hTp, ← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (((ae_restrict_iff' measurableSet_Icc).1 hKp).mono fun ω hω ↦ ?_)
  by_cases hmem : ω ∈ Icc a b
  · by_cases hle : p ≤ ω
    · have hmem' : ω ∈ Icc p b := ⟨hle, hmem.2⟩
      simp [hmem, hmem']
    · have hnot : ω ∉ Icc p b := fun h ↦ hle h.1
      simp [hmem, hnot, hω hmem (not_le.1 hle)]
  · have hnot : ω ∉ Icc p b := fun h ↦ hmem ⟨hp.1.trans h.1, h.2⟩
    simp [hmem, hnot]

end DefinitionsAndAction

/-! ### 2. Adjoint involution duality and kernel composition closure -/

private lemma restrict_Icc_singleton (a b x : ℝ) :
    (volume.restrict (Icc a b)) {x} = 0 :=
  nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ {x}).trans_eq Real.volume_singleton)

private lemma ae_ne_restrict_Icc (a b x : ℝ) :
    ∀ᵐ r ∂(volume.restrict (Icc a b)), r ≠ x := by
  rw [eventually_iff, mem_ae_iff, show {r : ℝ | r ≠ x}ᶜ = {x} by ext r; simp]
  exact restrict_Icc_singleton a b x

section AdjointAndComposition

variable {𝕜 : Type*} [RCLike 𝕜] {a b : ℝ}

/-- If $K$ is a backward $L^2$ Volterra kernel on $[a, b]$, then its adjoint kernel $K^\dagger$ is
a forward $L^2$ Volterra kernel on $[a, b]$. -/
theorem IsBackwardVolterraKernelL2.adjointKernelL2
    {K : Lp 𝕜 2 ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b)))}
    (hK : IsBackwardVolterraKernelL2 a b K) :
    IsForwardVolterraKernelL2 a b (MeasureTheory.adjointKernelL2 K) := by
  let μ := volume.restrict (Icc a b)
  rw [isForwardVolterraKernelL2_iff]
  filter_upwards [coeFn_adjointKernelL2 K,
    (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.tendsto_ae.eventually
      (isBackwardVolterraKernelL2_iff.1 hK)] with q hadj hswap hlt
  rw [hadj, hswap hlt, map_zero]

/-- If $K$ is a forward $L^2$ Volterra kernel on $[a, b]$, then its adjoint kernel $K^\dagger$ is
a backward $L^2$ Volterra kernel on $[a, b]$. -/
theorem IsForwardVolterraKernelL2.adjointKernelL2
    {K : Lp 𝕜 2 ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b)))}
    (hK : IsForwardVolterraKernelL2 a b K) :
    IsBackwardVolterraKernelL2 a b (MeasureTheory.adjointKernelL2 K) := by
  let μ := volume.restrict (Icc a b)
  rw [isBackwardVolterraKernelL2_iff]
  filter_upwards [coeFn_adjointKernelL2 K,
    (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.tendsto_ae.eventually
      (isForwardVolterraKernelL2_iff.1 hK)] with q hadj hswap hlt
  rw [hadj, hswap hlt, map_zero]

/-- **Adjoint involution duality (forward/backward)**: $K^\dagger$ is a forward $L^2$ Volterra
kernel on $[a, b]$ if and only if $K$ is a backward $L^2$ Volterra kernel on $[a, b]$. -/
theorem isForwardVolterraKernelL2_adjointKernelL2_iff
    {K : Lp 𝕜 2 ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b)))} :
    IsForwardVolterraKernelL2 a b (adjointKernelL2 K) ↔ IsBackwardVolterraKernelL2 a b K :=
  ⟨fun h ↦ adjointKernelL2_adjointKernelL2 K ▸ h.adjointKernelL2, fun h ↦ h.adjointKernelL2⟩

/-- **Adjoint involution duality (backward/forward)**: $K^\dagger$ is a backward $L^2$ Volterra
kernel on $[a, b]$ if and only if $K$ is a forward $L^2$ Volterra kernel on $[a, b]$. -/
theorem isBackwardVolterraKernelL2_adjointKernelL2_iff
    {K : Lp 𝕜 2 ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b)))} :
    IsBackwardVolterraKernelL2 a b (adjointKernelL2 K) ↔ IsForwardVolterraKernelL2 a b K :=
  ⟨fun h ↦ adjointKernelL2_adjointKernelL2 K ▸ h.adjointKernelL2, fun h ↦ h.adjointKernelL2⟩

private theorem coeFn_compKernelL2_of_isForwardVolterraKernelL2
    {K₁ K₂ : Lp 𝕜 2 ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b)))}
    (hK₁ : IsForwardVolterraKernelL2 a b K₁) (hK₂ : IsForwardVolterraKernelL2 a b K₂) :
    ∀ᵐ q ∂((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b))),
      compKernelL2 K₁ K₂ q =
        ∫ r in Ioo q.2 q.1, K₁ (q.1, r) * K₂ (r, q.2) ∂(volume.restrict (Icc a b)) := by
  let μ := volume.restrict (Icc a b)
  have h₁ : ∀ᵐ q : ℝ × ℝ ∂(μ.prod μ), ∀ᵐ r ∂μ, q.1 < r → K₁ (q.1, r) = 0 :=
    ((Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).tendsto_ae.eventually
      (Measure.ae_ae_of_ae_prod (isForwardVolterraKernelL2_iff.1 hK₁))).mono fun _ hq ↦ hq
  have h₂_swap : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.2 < p.1 → K₂ p.swap = 0 :=
    ((Measure.measurePreserving_swap (μ := μ)
      (ν := μ)).quasiMeasurePreserving.tendsto_ae.eventually
      (isForwardVolterraKernelL2_iff.1 hK₂)).mono fun _ hp ↦ hp
  have h₂ : ∀ᵐ q : ℝ × ℝ ∂(μ.prod μ), ∀ᵐ r ∂μ, r < q.2 → K₂ (r, q.2) = 0 :=
    ((Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).tendsto_ae.eventually
      (Measure.ae_ae_of_ae_prod h₂_swap)).mono fun _ hq ↦ hq
  filter_upwards [coeFn_compKernelL2 K₁ K₂, h₁, h₂] with q hcomp hq₁ hq₂
  rw [hcomp, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [hq₁, hq₂, ae_ne_restrict_Icc a b q.1, ae_ne_restrict_Icc a b q.2]
    with r hr₁ hr₂ hnep hneω
  by_cases hmem : r ∈ Ioo q.2 q.1
  · simp [hmem]
  · simp only [mem_Ioo, not_and_or, not_lt] at hmem
    rcases hmem with hle | hge
    · simp [mem_Ioo, not_lt.2 hle, hr₂ (lt_of_le_of_ne hle hneω)]
    · simp [mem_Ioo, not_lt.2 hge, hr₁ (lt_of_le_of_ne hge hnep.symm)]

/-- **Composition closure of forward $L^2$ Volterra kernels**: if $K_1$ and $K_2$ are forward $L^2$
Volterra kernels on $[a, b]$, then so is $K_1 \diamond K_2$. -/
theorem IsForwardVolterraKernelL2.compKernelL2
    {K₁ K₂ : Lp 𝕜 2 ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b)))}
    (hK₁ : IsForwardVolterraKernelL2 a b K₁) (hK₂ : IsForwardVolterraKernelL2 a b K₂) :
    IsForwardVolterraKernelL2 a b (MeasureTheory.compKernelL2 K₁ K₂) := by
  rw [isForwardVolterraKernelL2_iff]
  filter_upwards [coeFn_compKernelL2_of_isForwardVolterraKernelL2 hK₁ hK₂] with q hq hlt
  rw [hq, Ioo_eq_empty (not_lt.2 hlt.le), Measure.restrict_empty, integral_zero_measure]

/-- **Iteration closure of forward $L^2$ Volterra kernels**: every iterated kernel
$K^{\diamond (n + 1)}$ ($n \in \mathbb{N}$) of a forward $L^2$ Volterra kernel $K$ is forward. -/
theorem IsForwardVolterraKernelL2.iteratedKernelL2
    {K : Lp 𝕜 2 ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b)))}
    (hK : IsForwardVolterraKernelL2 a b K) :
    ∀ n : ℕ, IsForwardVolterraKernelL2 a b (MeasureTheory.iteratedKernelL2 K n)
  | 0 => hK
  | n + 1 => hK.compKernelL2 (hK.iteratedKernelL2 n)

/-- **Composition closure of backward $L^2$ Volterra kernels**: if $K_1$ and $K_2$ are backward
$L^2$ Volterra kernels on $[a, b]$, then so is $K_1 \diamond K_2$. -/
theorem IsBackwardVolterraKernelL2.compKernelL2
    {K₁ K₂ : Lp 𝕜 2 ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b)))}
    (hK₁ : IsBackwardVolterraKernelL2 a b K₁) (hK₂ : IsBackwardVolterraKernelL2 a b K₂) :
    IsBackwardVolterraKernelL2 a b (MeasureTheory.compKernelL2 K₁ K₂) := by
  rw [← isForwardVolterraKernelL2_adjointKernelL2_iff, adjointKernelL2_compKernelL2]
  exact hK₂.adjointKernelL2.compKernelL2 hK₁.adjointKernelL2

/-- **Iteration closure of backward $L^2$ Volterra kernels**: every iterated kernel
$K^{\diamond (n + 1)}$ ($n \in \mathbb{N}$) of a backward $L^2$ Volterra kernel $K$ is backward. -/
theorem IsBackwardVolterraKernelL2.iteratedKernelL2
    {K : Lp 𝕜 2 ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b)))}
    (hK : IsBackwardVolterraKernelL2 a b K) (n : ℕ) :
    IsBackwardVolterraKernelL2 a b (MeasureTheory.iteratedKernelL2 K n) := by
  rw [← isForwardVolterraKernelL2_adjointKernelL2_iff, adjointKernelL2_iteratedKernelL2]
  exact hK.adjointKernelL2.iteratedKernelL2 n

end AdjointAndComposition

/-! ### 3. Tonelli simplex identity and Tricomi's iterated Hilbert–Schmidt bound -/

section TricomiBound

private lemma measurable_setLIntegral_Ioo {μ : Measure ℝ} [SFinite μ] {A : ℝ → ℝ≥0∞}
    (hA : Measurable A) (ω : ℝ) :
    Measurable (fun p : ℝ ↦ ∫⁻ r in Ioo ω p, A r ∂μ) := by
  have hm_ind : Measurable (fun q : ℝ × ℝ ↦ (Ioo ω q.1).indicator A q.2) := by
    have heq : (fun q : ℝ × ℝ ↦ (Ioo ω q.1).indicator A q.2) =
        {q : ℝ × ℝ | ω < q.2 ∧ q.2 < q.1}.indicator (fun q ↦ A q.2) := by
      ext ⟨p, r⟩; by_cases h : ω < r ∧ r < p <;> simp [Set.indicator, mem_Ioo, h]
    rw [heq]
    exact (hA.comp measurable_snd).indicator
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst))
  simpa only [lintegral_indicator measurableSet_Ioo] using hm_ind.lintegral_prod_right'

private lemma setLIntegral_Ioo_split {μ : Measure ℝ} (hμ : ∀ x : ℝ, μ {x} = 0) (A : ℝ → ℝ≥0∞)
    {ω r p : ℝ} (hr : r ∈ Ioo ω p) :
    ∫⁻ u in Ioo ω p, A u ∂μ = (∫⁻ u in Ioo ω r, A u ∂μ) + ∫⁻ u in Ioo r p, A u ∂μ := by
  have hunion : Ioo ω p = (Ioo ω r ∪ {r}) ∪ Ioo r p := by
    ext u
    simp only [mem_Ioo, mem_union, mem_singleton_iff]
    refine ⟨fun ⟨hωu, hup⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases lt_trichotomy u r with hur | rfl | hru
      · exact Or.inl (Or.inl ⟨hωu, hur⟩)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨hru, hup⟩
    · rcases h with (⟨hωu, hur⟩ | rfl) | ⟨hru, hup⟩
      · exact ⟨hωu, hur.trans hr.2⟩
      · exact ⟨hr.1, hr.2⟩
      · exact ⟨hr.1.trans hru, hup⟩
  have hdisj₁ : Disjoint (Ioo ω r) ({r} : Set ℝ) :=
    disjoint_singleton_right.2 fun h ↦ lt_irrefl r h.2
  have hdisj₂ : Disjoint (Ioo ω r ∪ {r}) (Ioo r p) := by
    rw [Set.disjoint_left]
    rintro u (⟨_, hur⟩ | rfl) ⟨hru, _⟩
    · exact lt_asymm hur hru
    · exact lt_irrefl u hru
  have hsing : ∫⁻ u in ({r} : Set ℝ), A u ∂μ = 0 := by
    rw [Measure.restrict_eq_zero.2 (hμ r), lintegral_zero_measure]
  rw [hunion, lintegral_union measurableSet_Ioo hdisj₂,
    lintegral_union (measurableSet_singleton r) hdisj₁, hsing, add_zero]

/-- **One-dimensional Tonelli simplex identity in $\mathbb{R}_{\ge 0}^\infty$**: for any $s$-finite
atomless measure $\mu$ on $\mathbb{R}$ and measurable $A \colon \mathbb{R} \to
\mathbb{R}_{\ge 0}^\infty$, setting $F(p) := \int_{(\omega, p)} A(r)\,d\mu(r)$ gives
$(n + 1) \int_{(\omega, p)} A(r) F(r)^n\,d\mu(r) = F(p)^{n + 1}$ for all $n \in \mathbb{N}$ and
$p \in \mathbb{R}$. -/
private theorem mul_setLIntegral_Ioo_pow_eq {μ : Measure ℝ} [SFinite μ]
    (hμ : ∀ x : ℝ, μ {x} = 0) {A : ℝ → ℝ≥0∞} (hA : Measurable A) (ω : ℝ) :
    ∀ (n : ℕ) (p : ℝ),
      ((n + 1 : ℕ) : ℝ≥0∞) *
          (∫⁻ r in Ioo ω p, A r * (∫⁻ u in Ioo ω r, A u ∂μ) ^ n ∂μ) =
        (∫⁻ r in Ioo ω p, A r ∂μ) ^ (n + 1)
  | 0, p => by simp
  | n + 1, p => by
    let F : ℝ → ℝ≥0∞ := fun q ↦ ∫⁻ u in Ioo ω q, A u ∂μ
    have hmF : Measurable F := measurable_setLIntegral_Ioo hA ω
    let J : ℕ → ℝ → ℝ≥0∞ := fun k q ↦ ∫⁻ r in Ioo ω q, A r * F r ^ k ∂μ
    have ih : ∀ q : ℝ, ((n + 1 : ℕ) : ℝ≥0∞) * J n q = F q ^ (n + 1) :=
      mul_setLIntegral_Ioo_pow_eq hμ hA ω n
    have hsplit : ∫⁻ r in Ioo ω p, A r * F r ^ n * F p ∂μ =
        J (n + 1) p + ∫⁻ r in Ioo ω p, A r * F r ^ n * (∫⁻ u in Ioo r p, A u ∂μ) ∂μ := by
      have hcongr : Set.EqOn (fun r ↦ A r * F r ^ n * F p)
          (fun r ↦ A r * F r ^ (n + 1) + A r * F r ^ n * ∫⁻ u in Ioo r p, A u ∂μ) (Ioo ω p) :=
        fun r hr ↦ by
          dsimp only [F]
          rw [setLIntegral_Ioo_split hμ A hr, mul_add, mul_assoc (A r) _ _, ← pow_succ]
      rw [setLIntegral_congr_fun measurableSet_Ioo hcongr,
        lintegral_add_left (hA.fun_mul (hmF.pow_const (n + 1)))]
    have htonelli : ∫⁻ r in Ioo ω p, A r * F r ^ n * (∫⁻ u in Ioo r p, A u ∂μ) ∂μ =
        ∫⁻ u in Ioo ω p, A u * J n u ∂μ := by
      let S : Set (ℝ × ℝ) := {z : ℝ × ℝ | ω < z.1 ∧ z.1 < z.2 ∧ z.2 < p}
      have hmS : MeasurableSet S :=
        (measurableSet_lt measurable_const measurable_fst).inter
          ((measurableSet_lt measurable_fst measurable_snd).inter
            (measurableSet_lt measurable_snd measurable_const))
      have hm_pair : Measurable (S.indicator fun z : ℝ × ℝ ↦ A z.1 * F z.1 ^ n * A z.2) :=
        (((hA.comp measurable_fst).fun_mul ((hmF.comp measurable_fst).pow_const n)).fun_mul
          (hA.comp measurable_snd)).indicator hmS
      have hlhs : ∫⁻ r in Ioo ω p, A r * F r ^ n * (∫⁻ u in Ioo r p, A u ∂μ) ∂μ =
          ∫⁻ r, ∫⁻ u, S.indicator (fun z ↦ A z.1 * F z.1 ^ n * A z.2) (r, u) ∂μ ∂μ := by
        rw [← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun r ↦ ?_
        by_cases hr : r ∈ Ioo ω p
        · simp only [hr, indicator_of_mem]
          rw [← lintegral_const_mul (A r * F r ^ n) hA, ← lintegral_indicator measurableSet_Ioo]
          refine lintegral_congr fun u ↦ ?_
          by_cases hu : u ∈ Ioo r p
          · have htri : (r, u) ∈ S := ⟨hr.1, hu.1, hu.2⟩
            rw [indicator_of_mem hu, indicator_of_mem htri]
          · have hnot : (r, u) ∉ S := fun h ↦ hu ⟨h.2.1, h.2.2⟩
            rw [indicator_of_notMem hu, indicator_of_notMem hnot]
        · rw [indicator_of_notMem hr]
          symm
          refine (lintegral_eq_zero_iff
            (hm_pair.comp (measurable_const.prodMk measurable_id))).2 (.of_forall fun u ↦ ?_)
          have hnot : (r, u) ∉ S := fun h ↦ hr ⟨h.1, h.2.1.trans h.2.2⟩
          exact indicator_of_notMem hnot _
      have hrhs : ∫⁻ u in Ioo ω p, A u * J n u ∂μ =
          ∫⁻ u, ∫⁻ r, S.indicator (fun z ↦ A z.1 * F z.1 ^ n * A z.2) (r, u) ∂μ ∂μ := by
        rw [← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun u ↦ ?_
        by_cases hu : u ∈ Ioo ω p
        · simp only [hu, indicator_of_mem, J]
          rw [← lintegral_const_mul (A u) (hA.fun_mul (hmF.pow_const n)),
            ← lintegral_indicator measurableSet_Ioo]
          refine lintegral_congr fun r ↦ ?_
          by_cases hr : r ∈ Ioo ω u
          · have htri : (r, u) ∈ S := ⟨hr.1, hr.2, hu.2⟩
            rw [indicator_of_mem hr, indicator_of_mem htri]
            ring
          · have hnot : (r, u) ∉ S := fun h ↦ hr ⟨h.1, h.2.1⟩
            rw [indicator_of_notMem hr, indicator_of_notMem hnot]
        · rw [indicator_of_notMem hu]
          symm
          refine (lintegral_eq_zero_iff
            (hm_pair.comp (measurable_id.prodMk measurable_const))).2 (.of_forall fun r ↦ ?_)
          have hnot : (r, u) ∉ S := fun h ↦ hu ⟨h.1.trans h.2.1, h.2.2⟩
          exact indicator_of_notMem hnot _
      rw [hlhs, hrhs, lintegral_lintegral_swap
        (f := fun r u ↦ S.indicator (fun z ↦ A z.1 * F z.1 ^ n * A z.2) (r, u))
        hm_pair.aemeasurable]
    have hlhs_pull : ∫⁻ r in Ioo ω p, A r * F r ^ n * F p ∂μ = F p * J n p := by
      simp_rw [mul_comm _ (F p)]
      exact lintegral_const_mul (F p) (hA.fun_mul (hmF.pow_const n))
    have hstep := congrArg (fun x ↦ ((n + 1 : ℕ) : ℝ≥0∞) * x)
      (hlhs_pull.symm.trans (hsplit.trans (by rw [htonelli])))
    have hmJ : Measurable (J n) := measurable_setLIntegral_Ioo (hA.fun_mul (hmF.pow_const n)) ω
    have hint_ih : ((n + 1 : ℕ) : ℝ≥0∞) * ∫⁻ u in Ioo ω p, A u * J n u ∂μ = J (n + 1) p := by
      rw [← lintegral_const_mul _ (hA.fun_mul hmJ)]
      refine setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
      calc ((n + 1 : ℕ) : ℝ≥0∞) * (A u * J n u)
          = A u * (((n + 1 : ℕ) : ℝ≥0∞) * J n u) := by ring
        _ = A u * F u ^ (n + 1) := by rw [ih u]
    change ((n + 1 : ℕ) : ℝ≥0∞) * (F p * J n p) =
      ((n + 1 : ℕ) : ℝ≥0∞) * (J (n + 1) p + ∫⁻ u in Ioo ω p, A u * J n u ∂μ) at hstep
    rw [← mul_assoc, mul_comm ((n + 1 : ℕ) : ℝ≥0∞) (F p), mul_assoc, ih p, ← pow_succ',
      mul_add, hint_ih] at hstep
    calc ((n + 1 + 1 : ℕ) : ℝ≥0∞) * J (n + 1) p
        = ((n + 1 : ℕ) : ℝ≥0∞) * J (n + 1) p + J (n + 1) p := by push_cast; ring
      _ = F p ^ (n + 2) := hstep.symm

private lemma enorm_sq_eq_lintegral_enorm_sq {α 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace α]
    {ρ : Measure α} (f : Lp 𝕜 2 ρ) :
    ‖f‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ρ := by
  have h : ‖f‖ₑ = eLpNorm f 2 ρ := by
    rw [← ofReal_norm, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)]
  rw [h, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (Lp.aestronglyMeasurable f)]
  simp only [ENNReal.toReal_ofNat, one_div, ENNReal.rpow_two]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat, inv_mul_cancel₀ two_ne_zero,
    ENNReal.rpow_one]

private lemma enorm_sq_integral_mul_le_lintegral_mul {𝕜 : Type*} [RCLike 𝕜] {ν : Measure ℝ}
    {f g : ℝ → 𝕜} (hf : AEMeasurable (fun r ↦ ‖f r‖ₑ) ν)
    (hg : AEMeasurable (fun r ↦ ‖g r‖ₑ) ν) :
    ‖∫ r, f r * g r ∂ν‖ₑ ^ 2 ≤ (∫⁻ r, ‖f r‖ₑ ^ 2 ∂ν) * ∫⁻ r, ‖g r‖ₑ ^ 2 ∂ν := by
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two hf hg
  have hrpow : ∀ h : ℝ → 𝕜,
      ((∫⁻ r, ‖h r‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ))) ^ 2 = ∫⁻ r, ‖h r‖ₑ ^ 2 ∂ν := fun h ↦ by
    simp only [ENNReal.rpow_two, ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
    norm_num
  calc ‖∫ r, f r * g r ∂ν‖ₑ ^ 2
      ≤ (∫⁻ r, ‖f r * g r‖ₑ ∂ν) ^ 2 :=
        pow_le_pow_left (eNorm_integral_le_lintegral_eNorm _) 2
    _ = (∫⁻ r, ‖f r‖ₑ * ‖g r‖ₑ ∂ν) ^ 2 := by simp_rw [eNorm_mul]
    _ ≤ (((∫⁻ r, ‖f r‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ))) *
          ((∫⁻ r, ‖g r‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ)))) ^ 2 := pow_le_pow_left hcs 2
    _ = (∫⁻ r, ‖f r‖ₑ ^ 2 ∂ν) * ∫⁻ r, ‖g r‖ₑ ^ 2 ∂ν := by
        rw [mul_pow, hrpow f, hrpow g]

section TricomiKernelBounds

variable {𝕜 : Type*} [RCLike 𝕜] {a b : ℝ}
  {K : Lp 𝕜 2 ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b)))}

/-- **Tricomi's iterated Hilbert–Schmidt kernel bound (forward case)**: for every forward $L^2$
Volterra kernel $K$ on $[a, b]$ and every $n \in \mathbb{N}$,
$\|K^{\diamond (n + 2)}\|_{L^2([a, b]^2)} \le \|K\|_{L^2([a, b]^2)}^{n + 2} / \sqrt{n!}$. -/
theorem IsForwardVolterraKernelL2.norm_iteratedKernelL2_succ_le
    (hK : IsForwardVolterraKernelL2 a b K) (n : ℕ) :
    ‖MeasureTheory.iteratedKernelL2 K (n + 1)‖ ≤ ‖K‖ ^ (n + 2) / √(n.factorial : ℝ) := by
  let μ := volume.restrict (Icc a b)
  have hmK : AEMeasurable (fun q : ℝ × ℝ ↦ ‖K q‖ₑ ^ 2) (μ.prod μ) :=
    (Lp.aestronglyMeasurable K).eNorm.pow_const 2
  let M : ℝ × ℝ → ℝ≥0∞ := hmK.mk _
  have hmM : Measurable M := hmK.measurable_mk
  have hMeq : (fun q : ℝ × ℝ ↦ ‖K q‖ₑ ^ 2) =ᵐ[μ.prod μ] M := hmK.ae_eq_mk
  let A : ℝ → ℝ≥0∞ := fun p ↦ ∫⁻ ω, M (p, ω) ∂μ
  let B : ℝ → ℝ≥0∞ := fun ω ↦ ∫⁻ p, M (p, ω) ∂μ
  have hmA : Measurable A := hmM.lintegral_prod_right'
  have hmB : Measurable B := hmM.lintegral_prod_left'
  let F : ℝ → ℝ → ℝ≥0∞ := fun ω p ↦ ∫⁻ r in Ioo ω p, A r ∂μ
  have hA_ae : ∀ᵐ p ∂μ, ∫⁻ ω, ‖K (p, ω)‖ₑ ^ 2 ∂μ = A p :=
    (Measure.ae_ae_of_ae_prod hMeq).mono fun _ hp ↦ lintegral_congr_ae hp
  have hB_ae : ∀ᵐ ω ∂μ, ∫⁻ p, ‖K (p, ω)‖ₑ ^ 2 ∂μ = B ω :=
    (Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := μ)
      (ν := μ)).quasiMeasurePreserving.ae_eq_comp hMeq)).mono fun _ hω ↦ lintegral_congr_ae hω
  have hcs_step : ∀ (L : Lp 𝕜 2 (μ.prod μ)), IsForwardVolterraKernelL2 a b L →
      ∀ᵐ q : ℝ × ℝ ∂(μ.prod μ), ‖MeasureTheory.compKernelL2 K L q‖ₑ ^ 2 ≤
        A q.1 * ∫⁻ r in Ioo q.2 q.1, ‖L (r, q.2)‖ₑ ^ 2 ∂μ := fun L hL ↦ by
    have hmK_s : ∀ᵐ q : ℝ × ℝ ∂(μ.prod μ), AEMeasurable (fun r ↦ ‖K (q.1, r)‖ₑ) μ :=
      (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).tendsto_ae.eventually
        ((Lp.memLp K).ae_memLp_prod_right.mono fun _ hp ↦ hp.aestronglyMeasurable.eNorm)
    have hmL_s : ∀ᵐ q : ℝ × ℝ ∂(μ.prod μ), AEMeasurable (fun r ↦ ‖L (r, q.2)‖ₑ) μ :=
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).tendsto_ae.eventually
        ((ae_memLp_kernel_snd L).mono fun _ hω ↦ hω.aestronglyMeasurable.eNorm)
    filter_upwards [coeFn_compKernelL2_of_isForwardVolterraKernelL2 hK hL, hmK_s, hmL_s,
      (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).tendsto_ae.eventually hA_ae]
      with q hcomp hmf hmg hAq
    rw [hcomp]
    refine (enorm_sq_integral_mul_le_lintegral_mul hmf.restrict hmg.restrict).trans ?_
    gcongr; rw [← hAq]; exact setLIntegral_le_lintegral _ _
  have hpt : ∀ m : ℕ, ∀ᵐ q : ℝ × ℝ ∂(μ.prod μ),
      (m.factorial : ℝ≥0∞) * ‖MeasureTheory.iteratedKernelL2 K (m + 1) q‖ₑ ^ 2 ≤
        A q.1 * B q.2 * F q.2 q.1 ^ m := by
    intro m; induction m with
    | zero =>
      filter_upwards [hcs_step K hK,
        (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).tendsto_ae.eventually hB_ae]
        with q hcs hBq
      simp only [Nat.factorial_zero, Nat.cast_one, one_mul, pow_zero, mul_one,
        iteratedKernelL2_succ, iteratedKernelL2_zero]
      exact hcs.trans (by gcongr; exact (setLIntegral_le_lintegral _ _).trans_eq hBq)
    | succ m ih =>
      let L := MeasureTheory.iteratedKernelL2 K (m + 1)
      have ih_swap : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ),
          (m.factorial : ℝ≥0∞) * ‖L p.swap‖ₑ ^ 2 ≤ A p.2 * B p.1 * F p.1 p.2 ^ m :=
        ((Measure.measurePreserving_swap (μ := μ)
          (ν := μ)).quasiMeasurePreserving.tendsto_ae.eventually ih).mono fun _ hp ↦ hp
      have ih_slice : ∀ᵐ q : ℝ × ℝ ∂(μ.prod μ), ∀ᵐ r ∂μ,
          (m.factorial : ℝ≥0∞) * ‖L (r, q.2)‖ₑ ^ 2 ≤ A r * B q.2 * F q.2 r ^ m :=
        ((Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).tendsto_ae.eventually
          (Measure.ae_ae_of_ae_prod ih_swap)).mono fun _ hq ↦ hq
      have hmL_s : ∀ᵐ q : ℝ × ℝ ∂(μ.prod μ), AEMeasurable (fun r ↦ ‖L (r, q.2)‖ₑ ^ 2) μ :=
        (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).tendsto_ae.eventually
          ((ae_memLp_kernel_snd L).mono fun _ hω ↦ hω.aestronglyMeasurable.eNorm.pow_const 2)
      filter_upwards [hcs_step L (hK.iteratedKernelL2 (m + 1)), ih_slice, hmL_s]
        with q hcs hslice hmL
      have hmF : Measurable (F q.2) := measurable_setLIntegral_Ioo hmA q.2
      rw [iteratedKernelL2_succ K (m + 1), Nat.factorial_succ, Nat.cast_mul]
      calc (((m + 1 : ℕ) : ℝ≥0∞) * (m.factorial : ℝ≥0∞)) * ‖MeasureTheory.compKernelL2 K L q‖ₑ ^ 2
          ≤ (((m + 1 : ℕ) : ℝ≥0∞) * (m.factorial : ℝ≥0∞)) *
              (A q.1 * ∫⁻ r in Ioo q.2 q.1, ‖L (r, q.2)‖ₑ ^ 2 ∂μ) := by gcongr
        _ = A q.1 * ((m + 1 : ℕ) : ℝ≥0∞) *
              ((m.factorial : ℝ≥0∞) * ∫⁻ r in Ioo q.2 q.1, ‖L (r, q.2)‖ₑ ^ 2 ∂μ) := by ring
        _ = A q.1 * ((m + 1 : ℕ) : ℝ≥0∞) *
              ∫⁻ r in Ioo q.2 q.1, (m.factorial : ℝ≥0∞) * ‖L (r, q.2)‖ₑ ^ 2 ∂μ := by
            rw [lintegral_const_mul'' _ hmL.restrict]
        _ ≤ A q.1 * ((m + 1 : ℕ) : ℝ≥0∞) *
              ∫⁻ r in Ioo q.2 q.1, A r * B q.2 * F q.2 r ^ m ∂μ :=
            mul_le_mul_of_nonneg_left (lintegral_mono_ae (ae_restrict_of_ae hslice)) _root_.zero_le
        _ = A q.1 * B q.2 *
              (((m + 1 : ℕ) : ℝ≥0∞) * ∫⁻ r in Ioo q.2 q.1, A r * F q.2 r ^ m ∂μ) := by
            have heq : (fun r ↦ A r * B q.2 * F q.2 r ^ m) =
                fun r ↦ B q.2 * (A r * F q.2 r ^ m) := funext fun _ ↦ by ring
            rw [heq, lintegral_const_mul _ (hmA.fun_mul (hmF.pow_const m))]; ring
        _ = A q.1 * B q.2 * F q.2 q.1 ^ (m + 1) := by
            rw [mul_setLIntegral_Ioo_pow_eq (restrict_Icc_singleton a b) hmA q.2 m q.1]
  have hM_int : ∫⁻ q, M q ∂(μ.prod μ) = ‖K‖ₑ ^ 2 := by
    rw [← lintegral_congr_ae hMeq, enorm_sq_eq_lintegral_enorm_sq K]
  have hA_int : ∫⁻ p, A p ∂μ = ‖K‖ₑ ^ 2 := by rw [← hM_int, lintegral_prod _ hmM.aemeasurable]
  have hB_int : ∫⁻ ω, B ω ∂μ = ‖K‖ₑ ^ 2 := by rw [← hM_int, lintegral_prod_symm _ hmM.aemeasurable]
  have hF_le : ∀ ω p : ℝ, F ω p ≤ ‖K‖ₑ ^ 2 := fun _ _ ↦
    (setLIntegral_le_lintegral _ _).trans_eq hA_int
  have hglobal : (n.factorial : ℝ≥0∞) * ‖MeasureTheory.iteratedKernelL2 K (n + 1)‖ₑ ^ 2 ≤
      ‖K‖ₑ ^ (2 * (n + 2)) := by
    rw [enorm_sq_eq_lintegral_enorm_sq (MeasureTheory.iteratedKernelL2 K (n + 1)),
      ← lintegral_const_mul'' _
        ((Lp.aestronglyMeasurable (MeasureTheory.iteratedKernelL2 K (n + 1))).eNorm.pow_const 2)]
    calc ∫⁻ q, (n.factorial : ℝ≥0∞) *
            ‖MeasureTheory.iteratedKernelL2 K (n + 1) q‖ₑ ^ 2 ∂(μ.prod μ)
        ≤ ∫⁻ q, A q.1 * B q.2 * (‖K‖ₑ ^ 2) ^ n ∂(μ.prod μ) :=
          lintegral_mono_ae ((hpt n).mono fun q hq ↦ hq.trans (by gcongr; exact hF_le q.2 q.1))
      _ = (∫⁻ p, A p ∂μ) * (∫⁻ ω, B ω ∂μ) * (‖K‖ₑ ^ 2) ^ n := by
          have hm_prod : Measurable (fun q : ℝ × ℝ ↦ A q.1 * B q.2 * (‖K‖ₑ ^ 2) ^ n) :=
            ((hmA.comp measurable_fst).fun_mul (hmB.comp measurable_snd)).mul_const _
          rw [lintegral_prod _ hm_prod.aemeasurable]
          simp_rw [mul_assoc, lintegral_const_mul _ (hmB.mul_const _),
            lintegral_mul_const _ hmB, lintegral_mul_const _ hmA]
      _ = ‖K‖ₑ ^ (2 * (n + 2)) := by rw [hA_int, hB_int, ← pow_mul]; ring
  have hreal_sq : (n.factorial : ℝ) * ‖MeasureTheory.iteratedKernelL2 K (n + 1)‖ ^ 2 ≤
      (‖K‖ ^ (n + 2)) ^ 2 := by
    refine ENNReal.ofReal_le_ofReal_iff (by positivity) |>.1 ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← pow_mul, mul_comm (n + 2) 2,
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    exact hglobal
  have hfac_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.2 (Nat.factorial_pos n)
  have hsq_div : ‖MeasureTheory.iteratedKernelL2 K (n + 1)‖ ^ 2 ≤
      (‖K‖ ^ (n + 2) / √(n.factorial : ℝ)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hfac_pos.le, le_div_iff₀' hfac_pos]; exact hreal_sq
  have hrhs_nonneg : 0 ≤ ‖K‖ ^ (n + 2) / √(n.factorial : ℝ) := by positivity
  simpa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hrhs_nonneg] using sq_le_sq.1 hsq_div

/-- **Tricomi's operator-power bound (forward case)**: for every forward $L^2$ Volterra kernel $K$
on $[a, b]$ and every $n \in \mathbb{N}$,
$\|\mathcal{T}_K^{n + 2}\| \le \|K\|_{L^2([a, b]^2)}^{n + 2} / \sqrt{n!}$. -/
theorem IsForwardVolterraKernelL2.norm_hilbertSchmidtIntegralCLM_pow_add_two_le
    (hK : IsForwardVolterraKernelL2 a b K) (n : ℕ) :
    ‖(hilbertSchmidtIntegralCLM K) ^ (n + 2)‖ ≤ ‖K‖ ^ (n + 2) / √(n.factorial : ℝ) := by
  rw [← hilbertSchmidtIntegralCLM_iteratedKernelL2 K (n + 1)]
  exact (norm_hilbertSchmidtIntegralCLM_apply_le _).trans (hK.norm_iteratedKernelL2_succ_le n)

/-- **Tricomi's iterated Hilbert–Schmidt kernel bound (backward case)**: for every backward $L^2$
Volterra kernel $K$ on $[a, b]$ and every $n \in \mathbb{N}$,
$\|K^{\diamond (n + 2)}\|_{L^2([a, b]^2)} \le \|K\|_{L^2([a, b]^2)}^{n + 2} / \sqrt{n!}$. -/
theorem IsBackwardVolterraKernelL2.norm_iteratedKernelL2_succ_le
    (hK : IsBackwardVolterraKernelL2 a b K) (n : ℕ) :
    ‖MeasureTheory.iteratedKernelL2 K (n + 1)‖ ≤ ‖K‖ ^ (n + 2) / √(n.factorial : ℝ) := by
  rw [← MeasureTheory.adjointKernelL2.norm_map (MeasureTheory.iteratedKernelL2 K (n + 1)),
    adjointKernelL2_iteratedKernelL2, ← MeasureTheory.adjointKernelL2.norm_map K]
  exact hK.adjointKernelL2.norm_iteratedKernelL2_succ_le n

/-- **Tricomi's operator-power bound (backward case)**: for every backward $L^2$ Volterra kernel
$K$ on $[a, b]$ and every $n \in \mathbb{N}$,
$\|\mathcal{T}_K^{n + 2}\| \le \|K\|_{L^2([a, b]^2)}^{n + 2} / \sqrt{n!}$. -/
theorem IsBackwardVolterraKernelL2.norm_hilbertSchmidtIntegralCLM_pow_add_two_le
    (hK : IsBackwardVolterraKernelL2 a b K) (n : ℕ) :
    ‖(hilbertSchmidtIntegralCLM K) ^ (n + 2)‖ ≤ ‖K‖ ^ (n + 2) / √(n.factorial : ℝ) := by
  rw [← hilbertSchmidtIntegralCLM_iteratedKernelL2 K (n + 1)]
  exact (norm_hilbertSchmidtIntegralCLM_apply_le _).trans (hK.norm_iteratedKernelL2_succ_le n)

end TricomiKernelBounds

end TricomiBound

/-! ### 4. Quasinilpotency, spectrum, and global second-kind solvability -/

section QuasinilpotentAndSecondKind

private lemma adjoint_pow_eq {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] (T : E →L[𝕜] E) :
    ∀ m : ℕ, (T ^ m).adjoint = T.adjoint ^ m
  | 0 => ContinuousLinearMap.adjoint_id
  | m + 1 => by
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
      adjoint_pow_eq T m, ← ContinuousLinearMap.mul_def, ← pow_succ]

section QuasinilpotentAndSpectrum

variable {𝕜 : Type*} [RCLike 𝕜] {a b : ℝ}
  {K : Lp 𝕜 2 ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b)))}

/-- **Tricomi's quasinilpotency theorem (forward case)**: for every forward $L^2$ Volterra kernel
$K$ on $[a, b]$, the integral operator $\mathcal{T}_K$ is quasinilpotent on
$L^2([a, b]; \mathbb{K})$. -/
theorem IsForwardVolterraKernelL2.isQuasinilpotent (hK : IsForwardVolterraKernelL2 a b K) :
    IsQuasinilpotent (hilbertSchmidtIntegralCLM K) := by
  rw [isQuasinilpotent_iff_tendsto_norm_pow_rpow]
  refine tendsto_order.2 ⟨fun c hc ↦ .of_forall fun _ ↦ hc.trans_le (by positivity), fun ε hε ↦ ?_⟩
  set C : ℝ := max ‖K‖ 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  set M : ℝ := (C / r) ^ 2
  have hM : 0 < M := by positivity
  set B : ℝ := C ^ 2 * r⁻¹ ^ 2 * √(Real.exp M)
  have hB : 0 < B := by positivity
  have htend : Tendsto (fun m : ℕ ↦ B ^ (m : ℝ)⁻¹ * r) atTop (𝓝 (1 * r)) :=
    (((Real.continuous_const_rpow hB.ne').tendsto' 0 1 (Real.rpow_zero _)).comp
      tendsto_inv_atTop_nhds_zero_nat).mul_const r
  have hlim_lt : 1 * r < ε := by simp [r]; linarith
  filter_upwards [htend.eventually_lt_const hlim_lt, eventually_ge_atTop 2] with m hm hm2
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm2
  have hm_pos : (0 : ℝ) < (n + 2 : ℕ) := by positivity
  have hfac : (C / r) ^ n / √(n.factorial : ℝ) ≤ √(Real.exp M) := by
    have hsq : ((C / r) ^ n / √(n.factorial : ℝ)) ^ 2 ≤ Real.exp M := by
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, mul_comm n 2, pow_mul]
      exact Real.pow_div_factorial_le_exp (hx := hM.le) (n := n)
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (C / r) ^ n / √(n.factorial : ℝ))]
    exact Real.sqrt_le_sqrt hsq
  have hpow_le : ‖(hilbertSchmidtIntegralCLM K) ^ (n + 2)‖ ≤ B * r ^ (n + 2) := by
    calc ‖(hilbertSchmidtIntegralCLM K) ^ (n + 2)‖
        ≤ ‖K‖ ^ (n + 2) / √(n.factorial : ℝ) := hK.norm_hilbertSchmidtIntegralCLM_pow_add_two_le n
      _ ≤ C ^ (n + 2) / √(n.factorial : ℝ) := by gcongr; exact le_max_left _ _
      _ = C ^ 2 * r⁻¹ ^ 2 * ((C / r) ^ n / √(n.factorial : ℝ)) * r ^ (n + 2) := by
          rw [div_pow]; field_simp [hr.ne']; ring
      _ ≤ C ^ 2 * r⁻¹ ^ 2 * √(Real.exp M) * r ^ (n + 2) := by gcongr
      _ = B * r ^ (n + 2) := rfl
  calc ‖(hilbertSchmidtIntegralCLM K) ^ (n + 2)‖ ^ ((n + 2 : ℕ) : ℝ)⁻¹
      ≤ (B * r ^ (n + 2)) ^ ((n + 2 : ℕ) : ℝ)⁻¹ :=
        Real.rpow_le_rpow (norm_nonneg _) hpow_le (by positivity)
    _ = B ^ ((n + 2 : ℕ) : ℝ)⁻¹ * r := by
        rw [Real.mul_rpow hB.le (by positivity), ← Real.rpow_natCast r (n + 2),
          ← Real.rpow_mul hr.le, mul_inv_cancel₀ hm_pos.ne', Real.rpow_one]
    _ < ε := hm

/-- **Tricomi's quasinilpotency theorem (backward case)**: for every backward $L^2$ Volterra kernel
$K$ on $[a, b]$, the integral operator $\mathcal{T}_K$ is quasinilpotent on
$L^2([a, b]; \mathbb{K})$. -/
theorem IsBackwardVolterraKernelL2.isQuasinilpotent (hK : IsBackwardVolterraKernelL2 a b K) :
    IsQuasinilpotent (hilbertSchmidtIntegralCLM K) := by
  rw [isQuasinilpotent_iff_tendsto_norm_pow_rpow]
  have hnorm : ∀ m : ℕ, ‖(hilbertSchmidtIntegralCLM K) ^ m‖ =
      ‖(hilbertSchmidtIntegralCLM (MeasureTheory.adjointKernelL2 K)) ^ m‖ := fun m ↦ by
    rw [← ContinuousLinearMap.adjoint.norm_map ((hilbertSchmidtIntegralCLM K) ^ m),
      adjoint_pow_eq, adjoint_hilbertSchmidtIntegralCLM]
  simp_rw [hnorm]
  exact (isForwardVolterraKernelL2_adjointKernelL2_iff.2 hK).isQuasinilpotent.tendsto_norm_pow_rpow

private theorem spectrum_eq_singleton_zero_of_isQuasinilpotent (hab : a < b)
    (hQ : IsQuasinilpotent (hilbertSchmidtIntegralCLM K)) :
    spectrum 𝕜 (hilbertSchmidtIntegralCLM K) = {0} := by
  let μ := volume.restrict (Icc a b)
  refine Subset.antisymm (fun z hz ↦ ?_) (singleton_subset_iff.2 ?_)
  · rw [mem_singleton_iff]; by_contra hne
    exact spectrum.notMem_iff.2 (hQ.isUnit_smul_sub hne) hz
  · rw [spectrum.zero_mem_iff]; rintro ⟨u, hu⟩
    have hid : (hilbertSchmidtIntegralCLM K).comp (↑u⁻¹ : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ) =
        ContinuousLinearMap.id 𝕜 (Lp 𝕜 2 μ) := by
      rw [← ContinuousLinearMap.mul_def, ← hu, u.mul_inv]; rfl
    have hcomp : IsCompactOperator (ContinuousLinearMap.id 𝕜 (Lp 𝕜 2 μ)) :=
      hid ▸ (isCompactOperator_hilbertSchmidtIntegralCLM K).comp_clm _
    have hfin : FiniteDimensional 𝕜 (Lp 𝕜 2 μ) := FiniteDimensional.of_isCompactOperator_id hcomp
    have hμ_eq : μ = volume.restrict (Ioo a b) := Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
    rw [hμ_eq] at hfin
    exact L2.not_finiteDimensional_restrict_of_isOpen volume isOpen_Ioo
      ⟨(a + b) / 2, by linarith, by linarith⟩ hfin

/-- When $a < b$, the spectrum of $\mathcal{T}_K$ for any forward $L^2$ Volterra kernel $K$ on
$[a, b]$ equals $\{0\}$. -/
theorem IsForwardVolterraKernelL2.spectrum_hilbertSchmidtIntegralCLM
    (hK : IsForwardVolterraKernelL2 a b K) (hab : a < b) :
    spectrum 𝕜 (hilbertSchmidtIntegralCLM K) = {0} :=
  spectrum_eq_singleton_zero_of_isQuasinilpotent hab hK.isQuasinilpotent

/-- When $a < b$, the spectrum of $\mathcal{T}_K$ for any backward $L^2$ Volterra kernel $K$ on
$[a, b]$ equals $\{0\}$. -/
theorem IsBackwardVolterraKernelL2.spectrum_hilbertSchmidtIntegralCLM
    (hK : IsBackwardVolterraKernelL2 a b K) (hab : a < b) :
    spectrum 𝕜 (hilbertSchmidtIntegralCLM K) = {0} :=
  spectrum_eq_singleton_zero_of_isQuasinilpotent hab hK.isQuasinilpotent

end QuasinilpotentAndSpectrum

private theorem summable_neg_pow_of_isQuasinilpotent {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] {T : E →L[𝕜] E}
    (hT : IsQuasinilpotent T) :
    Summable (fun m : ℕ ↦ (-T) ^ m) := by
  have hrad : gelfandRadius (-T) < 1 / 2 := by
    rw [isQuasinilpotent_iff.1 hT.neg]; norm_num
  obtain ⟨C, _, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt (-T) hrad
  exact .of_norm_bounded
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C) hC

private lemma neg_pow_apply_eq {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (T : E →L[𝕜] E) (m : ℕ) (g : E) :
    ((-T) ^ m) g = (-1 : 𝕜) ^ m • ((T ^ m) g) := by
  have hneg : (-T : E →L[𝕜] E) = (-1 : 𝕜) • T := (neg_one_smul 𝕜 T).symm
  rw [hneg, smul_pow, smul_apply]

private theorem summable_neg_one_pow_smul_pow_apply_of_isQuasinilpotent {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] {T : E →L[𝕜] E}
    (hT : IsQuasinilpotent T) (g : E) :
    Summable (fun m : ℕ ↦ (-1 : 𝕜) ^ m • ((T ^ m) g)) :=
  ((ContinuousLinearMap.apply 𝕜 E g).summable (summable_neg_pow_of_isQuasinilpotent hT)).congr
    fun m ↦ (neg_pow_apply_eq T m g)

private lemma tsum_neg_one_pow_smul_pow_apply_eq {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] {T : E →L[𝕜] E}
    (hT : IsQuasinilpotent T) (g : E) :
    (∑' m : ℕ, (-1 : 𝕜) ^ m • ((T ^ m) g)) = (∑' m : ℕ, (-T) ^ m) g := by
  have hsum := summable_neg_pow_of_isQuasinilpotent hT
  exact (tsum_congr fun m ↦ (neg_pow_apply_eq T m g).symm).trans
    ((ContinuousLinearMap.apply 𝕜 E g).map_tsum hsum).symm

private theorem apply_tsum_add_tsum_eq_of_isQuasinilpotent {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] {T : E →L[𝕜] E}
    (hT : IsQuasinilpotent T) (g : E) :
    T (∑' m : ℕ, (-1 : 𝕜) ^ m • ((T ^ m) g)) +
      (∑' m : ℕ, (-1 : 𝕜) ^ m • ((T ^ m) g)) = g := by
  have hsum := summable_neg_pow_of_isQuasinilpotent hT
  rw [tsum_neg_one_pow_smul_pow_apply_eq hT g]
  have hid := congrArg (fun A : E →L[𝕜] E ↦ A g) hsum.one_sub_mul_tsum_pow
  simpa [mul_apply_eq_comp, sub_neg_eq_add, add_comm] using hid

private theorem add_eq_iff_eq_tsum_of_isQuasinilpotent {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] {T : E →L[𝕜] E}
    (hT : IsQuasinilpotent T) {f g : E} :
    T f + f = g ↔ f = ∑' m : ℕ, (-1 : 𝕜) ^ m • ((T ^ m) g) := by
  refine ⟨fun hfg ↦ ?_, fun hf ↦ hf ▸ apply_tsum_add_tsum_eq_of_isQuasinilpotent hT g⟩
  have hsum := summable_neg_pow_of_isQuasinilpotent hT
  have hleft := congrArg (fun A : E →L[𝕜] E ↦ A f) hsum.tsum_pow_mul_one_sub
  simp only [mul_apply_eq_comp, sub_neg_eq_add, add_apply, one_apply_eq_self] at hleft
  rw [tsum_neg_one_pow_smul_pow_apply_eq hT g, ← hfg, add_comm (T f) f, hleft]

section SecondKindSolvability

variable {𝕜 : Type*} [RCLike 𝕜] {a b : ℝ}
  {K : Lp 𝕜 2 ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b)))}

/-- **Global invertibility of $I - z \mathcal{T}_K$ (forward case)**: for every forward $L^2$
Volterra kernel $K$ on $[a, b]$ and every $z \in \mathbb{K}$, $I - z \mathcal{T}_K$ is a unit in
$\mathcal{L}(L^2([a, b]; \mathbb{K}))$. -/
theorem IsForwardVolterraKernelL2.isUnit_one_sub_smul (hK : IsForwardVolterraKernelL2 a b K)
    (z : 𝕜) : IsUnit (1 - z • hilbertSchmidtIntegralCLM K) :=
  (hK.isQuasinilpotent.smul z).isUnit_one_sub

/-- **Global invertibility of $I + \mathcal{T}_K$ (forward case)** in
$\mathcal{L}(L^2([a, b]; \mathbb{K}))$. -/
theorem IsForwardVolterraKernelL2.isUnit_one_add (hK : IsForwardVolterraKernelL2 a b K) :
    IsUnit (1 + hilbertSchmidtIntegralCLM K) := by
  simpa [sub_neg_eq_add] using hK.isUnit_one_sub_smul (-1)

/-- **Unconditional summability of the alternating Neumann series (forward case)**: for every
forward $L^2$ Volterra kernel $K$ on $[a, b]$ and $g \in L^2([a, b]; \mathbb{K})$,
$\sum_{m = 0}^\infty (-1)^m \mathcal{T}_K^m g$ is summable in $L^2([a, b]; \mathbb{K})$. -/
theorem IsForwardVolterraKernelL2.summable_neg_one_pow_smul_pow_apply
    (hK : IsForwardVolterraKernelL2 a b K) (g : Lp 𝕜 2 (volume.restrict (Icc a b))) :
    Summable (fun m : ℕ ↦ (-1 : 𝕜) ^ m • ((hilbertSchmidtIntegralCLM K) ^ m) g) :=
  summable_neg_one_pow_smul_pow_apply_of_isQuasinilpotent hK.isQuasinilpotent g

/-- **Alternating Neumann series solution identity (forward case)**:
$f_* := \sum_{m = 0}^\infty (-1)^m \mathcal{T}_K^m g$ satisfies $\mathcal{T}_K f_* + f_* = g$. -/
theorem IsForwardVolterraKernelL2.hilbertSchmidtIntegralCLM_tsum_add_tsum_eq
    (hK : IsForwardVolterraKernelL2 a b K) (g : Lp 𝕜 2 (volume.restrict (Icc a b))) :
    hilbertSchmidtIntegralCLM K
        (∑' m : ℕ, (-1 : 𝕜) ^ m • ((hilbertSchmidtIntegralCLM K) ^ m) g) +
      (∑' m : ℕ, (-1 : 𝕜) ^ m • ((hilbertSchmidtIntegralCLM K) ^ m) g) = g :=
  apply_tsum_add_tsum_eq_of_isQuasinilpotent hK.isQuasinilpotent g

/-- **Characterization of the unique second-kind solution via the alternating Neumann series
(forward case)**: $\mathcal{T}_K f + f = g$ holds iff
$f = \sum_{m = 0}^\infty (-1)^m \mathcal{T}_K^m g$. -/
theorem IsForwardVolterraKernelL2.add_eq_iff_eq_tsum (hK : IsForwardVolterraKernelL2 a b K)
    {f g : Lp 𝕜 2 (volume.restrict (Icc a b))} :
    hilbertSchmidtIntegralCLM K f + f = g ↔
      f = ∑' m : ℕ, (-1 : 𝕜) ^ m • ((hilbertSchmidtIntegralCLM K) ^ m) g :=
  add_eq_iff_eq_tsum_of_isQuasinilpotent hK.isQuasinilpotent

/-- **Global existence and uniqueness for second-kind forward $L^2$ Volterra equations**: for every
$g \in L^2([a, b]; \mathbb{K})$, there exists a unique $f \in L^2([a, b]; \mathbb{K})$ satisfying
$\mathcal{T}_K f + f = g$. -/
theorem IsForwardVolterraKernelL2.existsUnique_add_eq (hK : IsForwardVolterraKernelL2 a b K)
    (g : Lp 𝕜 2 (volume.restrict (Icc a b))) :
    ∃! f : Lp 𝕜 2 (volume.restrict (Icc a b)), hilbertSchmidtIntegralCLM K f + f = g :=
  ⟨∑' m : ℕ, (-1 : 𝕜) ^ m • ((hilbertSchmidtIntegralCLM K) ^ m) g,
    hK.hilbertSchmidtIntegralCLM_tsum_add_tsum_eq g, fun _ hf ↦ hK.add_eq_iff_eq_tsum.1 hf⟩

/-- **Global invertibility of $I - z \mathcal{T}_K$ (backward case)**: for every backward $L^2$
Volterra kernel $K$ on $[a, b]$ and every $z \in \mathbb{K}$, $I - z \mathcal{T}_K$ is a unit in
$\mathcal{L}(L^2([a, b]; \mathbb{K}))$. -/
theorem IsBackwardVolterraKernelL2.isUnit_one_sub_smul (hK : IsBackwardVolterraKernelL2 a b K)
    (z : 𝕜) : IsUnit (1 - z • hilbertSchmidtIntegralCLM K) :=
  (hK.isQuasinilpotent.smul z).isUnit_one_sub

/-- **Global invertibility of $I + \mathcal{T}_K$ (backward case)** in
$\mathcal{L}(L^2([a, b]; \mathbb{K}))$. -/
theorem IsBackwardVolterraKernelL2.isUnit_one_add (hK : IsBackwardVolterraKernelL2 a b K) :
    IsUnit (1 + hilbertSchmidtIntegralCLM K) := by
  simpa [sub_neg_eq_add] using hK.isUnit_one_sub_smul (-1)

/-- **Unconditional summability of the alternating Neumann series (backward case)**: for every
backward $L^2$ Volterra kernel $K$ on $[a, b]$ and $g \in L^2([a, b]; \mathbb{K})$,
$\sum_{m = 0}^\infty (-1)^m \mathcal{T}_K^m g$ is summable in $L^2([a, b]; \mathbb{K})$. -/
theorem IsBackwardVolterraKernelL2.summable_neg_one_pow_smul_pow_apply
    (hK : IsBackwardVolterraKernelL2 a b K) (g : Lp 𝕜 2 (volume.restrict (Icc a b))) :
    Summable (fun m : ℕ ↦ (-1 : 𝕜) ^ m • ((hilbertSchmidtIntegralCLM K) ^ m) g) :=
  summable_neg_one_pow_smul_pow_apply_of_isQuasinilpotent hK.isQuasinilpotent g

/-- **Alternating Neumann series solution identity (backward case)**:
$f_* := \sum_{m = 0}^\infty (-1)^m \mathcal{T}_K^m g$ satisfies $\mathcal{T}_K f_* + f_* = g$. -/
theorem IsBackwardVolterraKernelL2.hilbertSchmidtIntegralCLM_tsum_add_tsum_eq
    (hK : IsBackwardVolterraKernelL2 a b K) (g : Lp 𝕜 2 (volume.restrict (Icc a b))) :
    hilbertSchmidtIntegralCLM K
        (∑' m : ℕ, (-1 : 𝕜) ^ m • ((hilbertSchmidtIntegralCLM K) ^ m) g) +
      (∑' m : ℕ, (-1 : 𝕜) ^ m • ((hilbertSchmidtIntegralCLM K) ^ m) g) = g :=
  apply_tsum_add_tsum_eq_of_isQuasinilpotent hK.isQuasinilpotent g

/-- **Characterization of the unique second-kind solution via the alternating Neumann series
(backward case)**: $\mathcal{T}_K f + f = g$ holds iff
$f = \sum_{m = 0}^\infty (-1)^m \mathcal{T}_K^m g$. -/
theorem IsBackwardVolterraKernelL2.add_eq_iff_eq_tsum (hK : IsBackwardVolterraKernelL2 a b K)
    {f g : Lp 𝕜 2 (volume.restrict (Icc a b))} :
    hilbertSchmidtIntegralCLM K f + f = g ↔
      f = ∑' m : ℕ, (-1 : 𝕜) ^ m • ((hilbertSchmidtIntegralCLM K) ^ m) g :=
  add_eq_iff_eq_tsum_of_isQuasinilpotent hK.isQuasinilpotent

/-- **Global existence and uniqueness for second-kind backward $L^2$ Volterra equations**: for
every $g \in L^2([a, b]; \mathbb{K})$, there exists a unique $f \in L^2([a, b]; \mathbb{K})$
satisfying $\mathcal{T}_K f + f = g$. -/
theorem IsBackwardVolterraKernelL2.existsUnique_add_eq (hK : IsBackwardVolterraKernelL2 a b K)
    (g : Lp 𝕜 2 (volume.restrict (Icc a b))) :
    ∃! f : Lp 𝕜 2 (volume.restrict (Icc a b)), hilbertSchmidtIntegralCLM K f + f = g :=
  ⟨∑' m : ℕ, (-1 : 𝕜) ^ m • ((hilbertSchmidtIntegralCLM K) ^ m) g,
    hK.hilbertSchmidtIntegralCLM_tsum_add_tsum_eq g, fun _ hf ↦ hK.add_eq_iff_eq_tsum.1 hf⟩

end SecondKindSolvability

end QuasinilpotentAndSecondKind

/-! ### 5. Concrete non-constant forward witness and non-Volterra sharpness on $[0, 1]$ -/

section BenchmarkWitnesses

/-- The non-constant causal function $(p, \omega) \mapsto (p + \omega)\mathbf{1}_{\{\omega \le p\}}$
belongs to $L^2([0, 1]^2; \mathbb{R})$. -/
theorem memLp_linearForwardVolterra :
    MemLp (fun q : ℝ × ℝ ↦ if q.2 ≤ q.1 then q.1 + q.2 else 0) 2
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
  let μ := volume.restrict (Icc (0 : ℝ) 1)
  have hm : Measurable (fun q : ℝ × ℝ ↦ if q.2 ≤ q.1 then q.1 + q.2 else 0) :=
    Measurable.ite (measurableSet_le measurable_snd measurable_fst)
      (measurable_fst.add measurable_snd) measurable_const
  have hae : ∀ᵐ q : ℝ × ℝ ∂(μ.prod μ), q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ Icc (0 : ℝ) 1 :=
    ((Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).tendsto_ae.eventually
      (ae_restrict_mem measurableSet_Icc)).and
      ((Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).tendsto_ae.eventually
        (ae_restrict_mem measurableSet_Icc))
  refine MemLp.of_bound hm.aestronglyMeasurable 2 (hae.mono fun q ⟨hq₁, hq₂⟩ ↦ ?_)
  split_ifs
  · rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hq₁.1, hq₂.1])]
    linarith [hq₁.2, hq₂.2]
  · simp

/-- Non-constant causal $L^2$ Volterra kernel $K_+(p, \omega) = (p + \omega)\mathbf{1}_{\{\omega
\le p\}}$ on $[0, 1]^2$. -/
def linearForwardVolterraKernelL2 :
    Lp ℝ 2 ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))) :=
  memLp_linearForwardVolterra.toLp (fun q : ℝ × ℝ ↦ if q.2 ≤ q.1 then q.1 + q.2 else 0)

theorem linearForwardVolterraKernelL2_def :
    linearForwardVolterraKernelL2 =
      memLp_linearForwardVolterra.toLp (fun q : ℝ × ℝ ↦ if q.2 ≤ q.1 then q.1 + q.2 else 0) := by
  rw [linearForwardVolterraKernelL2]

/-- `linearForwardVolterraKernelL2` agrees almost everywhere on $[0, 1]^2$ with
$(p, \omega) \mapsto (p + \omega)\mathbf{1}_{\{\omega \le p\}}$. -/
theorem coeFn_linearForwardVolterraKernelL2 :
    (linearForwardVolterraKernelL2 : ℝ × ℝ → ℝ) =ᵐ[(volume.restrict (Icc (0 : ℝ) 1)).prod
        (volume.restrict (Icc (0 : ℝ) 1))]
      fun q : ℝ × ℝ ↦ if q.2 ≤ q.1 then q.1 + q.2 else 0 :=
  memLp_linearForwardVolterra.coeFn_toLp

/-- `linearForwardVolterraKernelL2` is a forward $L^2$ Volterra kernel on $[0, 1]$. -/
theorem isForwardVolterraKernelL2_linearForwardVolterraKernelL2 :
    IsForwardVolterraKernelL2 0 1 linearForwardVolterraKernelL2 := by
  rw [isForwardVolterraKernelL2_iff]
  filter_upwards [coeFn_linearForwardVolterraKernelL2] with q hq hlt
  rw [hq]
  simp [not_le.2 hlt]

private lemma not_ae_notMem_unitIcc_subbox (a₁ b₁ a₂ b₂ : ℝ)
    (h₁ : Icc a₁ b₁ ⊆ Icc (0 : ℝ) 1) (hlt₁ : a₁ < b₁)
    (h₂ : Icc a₂ b₂ ⊆ Icc (0 : ℝ) 1) (hlt₂ : a₂ < b₂)
    (hae : ∀ᵐ q : ℝ × ℝ ∂((volume.restrict (Icc (0 : ℝ) 1)).prod
      (volume.restrict (Icc (0 : ℝ) 1))), q ∉ Icc a₁ b₁ ×ˢ Icc a₂ b₂) : False := by
  let S : Set (ℝ × ℝ) := Icc a₁ b₁ ×ˢ Icc a₂ b₂
  have hmeas0 : ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))) S = 0 :=
    by rwa [eventually_iff, mem_ae_iff, show {q : ℝ × ℝ | q ∉ S}ᶜ = S by ext q; simp] at hae
  rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Icc, inter_eq_left.2 h₁,
    Measure.restrict_apply measurableSet_Icc, inter_eq_left.2 h₂, Real.volume_Icc,
    Real.volume_Icc] at hmeas0
  exact mul_ne_zero (ENNReal.ofReal_pos.2 (sub_pos.2 hlt₁)).ne'
    (ENNReal.ofReal_pos.2 (sub_pos.2 hlt₂)).ne' hmeas0

/-- `linearForwardVolterraKernelL2` is not a backward $L^2$ Volterra kernel on $[0, 1]$. -/
theorem not_isBackwardVolterraKernelL2_linearForwardVolterraKernelL2 :
    ¬ IsBackwardVolterraKernelL2 0 1 linearForwardVolterraKernelL2 := fun hback ↦
  not_ae_notMem_unitIcc_subbox (1 / 2) 1 0 (1 / 3)
    (Icc_subset_Icc (by norm_num) le_rfl) (by norm_num)
    (Icc_subset_Icc le_rfl (by norm_num)) (by norm_num) <| by
    filter_upwards [coeFn_linearForwardVolterraKernelL2,
      isBackwardVolterraKernelL2_iff.1 hback] with q hq hzero ⟨⟨hp₁, _⟩, ⟨hω₁, hω₂⟩⟩
    have hlt : q.2 < q.1 := by linarith
    have hval := (hzero hlt).symm.trans hq
    simp only [hlt.le, ↓reduceIte] at hval
    linarith

/-- `linearForwardVolterraKernelL2` is nonzero in $L^2([0, 1]^2; \mathbb{R})$. -/
theorem linearForwardVolterraKernelL2_ne_zero :
    linearForwardVolterraKernelL2 ≠ 0 := fun h0 ↦
  not_isBackwardVolterraKernelL2_linearForwardVolterraKernelL2
    (h0 ▸ isBackwardVolterraKernelL2_zero ℝ 0 1)

/-- For the non-constant causal kernel $K_+(p, \omega) = (p + \omega)\mathbf{1}_{\{\omega \le p\}}$
on $[0, 1]$, the second-kind operator $\mathcal{T}_{K_+} + I$ is bijective on
$L^2([0, 1]; \mathbb{R})$. -/
theorem bijective_hilbertSchmidtIntegralCLM_linearForwardVolterraKernelL2_add_one :
    Function.Bijective ⇑(hilbertSchmidtIntegralCLM linearForwardVolterraKernelL2 + 1) :=
  (Function.bijective_iff_existsUnique _).2
    isForwardVolterraKernelL2_linearForwardVolterraKernelL2.existsUnique_add_eq

/-- **Positive benchmark witness on $[0, 1]$**: `linearForwardVolterraKernelL2` is a nonzero
forward (and non-backward) $L^2$ Volterra kernel whose integral operator is compact and satisfies
global second-kind bijectivity $\mathcal{T}_{K_+} + I$. -/
theorem exists_nonconst_isForwardVolterraKernelL2_unitIcc :
    IsForwardVolterraKernelL2 0 1 linearForwardVolterraKernelL2 ∧
      ¬ IsBackwardVolterraKernelL2 0 1 linearForwardVolterraKernelL2 ∧
      linearForwardVolterraKernelL2 ≠ 0 ∧
      IsCompactOperator (hilbertSchmidtIntegralCLM linearForwardVolterraKernelL2) ∧
      Function.Bijective ⇑(hilbertSchmidtIntegralCLM linearForwardVolterraKernelL2 + 1) :=
  ⟨isForwardVolterraKernelL2_linearForwardVolterraKernelL2,
    not_isBackwardVolterraKernelL2_linearForwardVolterraKernelL2,
    linearForwardVolterraKernelL2_ne_zero,
    isCompactOperator_hilbertSchmidtIntegralCLM linearForwardVolterraKernelL2,
    bijective_hilbertSchmidtIntegralCLM_linearForwardVolterraKernelL2_add_one⟩

/-- **Hypothesis-sharpness counterexample on $[0, 1]$**: the constant kernel $K_- \equiv -1$ on
$[0, 1]^2$ is neither a forward nor a backward $L^2$ Volterra kernel, and $\mathcal{T}_{K_-} + I$
is not injective on $L^2([0, 1]; \mathbb{R})$ (it annihilates the nonzero constant-$1$ function). -/
theorem not_volterra_and_not_injective_const_neg_one_unitIcc :
    let K := Lp.const 2
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))) (-1 : ℝ)
    ¬ IsForwardVolterraKernelL2 0 1 K ∧
      ¬ IsBackwardVolterraKernelL2 0 1 K ∧
      ¬ Function.Injective ⇑(hilbertSchmidtIntegralCLM K + 1) := by
  intro K
  let μ := volume.restrict (Icc (0 : ℝ) 1)
  have hnot_fwd : ¬ IsForwardVolterraKernelL2 0 1 K := fun hfwd ↦
    not_ae_notMem_unitIcc_subbox 0 (1 / 3) (2 / 3) 1
      (Icc_subset_Icc le_rfl (by norm_num)) (by norm_num)
      (Icc_subset_Icc (by norm_num) le_rfl) (by norm_num) <| by
      filter_upwards [Lp.coeFn_const 2 (μ.prod μ) (-1 : ℝ),
        isForwardVolterraKernelL2_iff.1 hfwd] with q hq hzero ⟨⟨_, hp₂⟩, ⟨hω₁, _⟩⟩
      have hval := (hzero (by linarith)).symm.trans hq
      norm_num [Function.const_apply] at hval
  have hnot_bwd : ¬ IsBackwardVolterraKernelL2 0 1 K := fun hbwd ↦
    not_ae_notMem_unitIcc_subbox (2 / 3) 1 0 (1 / 3)
      (Icc_subset_Icc (by norm_num) le_rfl) (by norm_num)
      (Icc_subset_Icc le_rfl (by norm_num)) (by norm_num) <| by
      filter_upwards [Lp.coeFn_const 2 (μ.prod μ) (-1 : ℝ),
        isBackwardVolterraKernelL2_iff.1 hbwd] with q hq hzero ⟨⟨hp₁, _⟩, ⟨_, hω₂⟩⟩
      have hval := (hzero (by linarith)).symm.trans hq
      norm_num [Function.const_apply] at hval
  have hnot_inj : ¬ Function.Injective ⇑(hilbertSchmidtIntegralCLM K + 1) := by
    intro hinj
    let u : Lp ℝ 2 μ := Lp.const 2 μ (1 : ℝ)
    have hTu : hilbertSchmidtIntegralCLM K u = Lp.const 2 μ (-1 : ℝ) := by
      refine hilbertSchmidtIntegralCLM_eq_iff.2 ?_
      filter_upwards [Measure.ae_ae_of_ae_prod (Lp.coeFn_const 2 (μ.prod μ) (-1 : ℝ)),
        Lp.coeFn_const 2 μ (-1 : ℝ)] with p hpK hpm
      rw [hpm, Function.const_apply]
      have hint : ∫ ω, K (p, ω) * u ω ∂μ = ∫ _ : ℝ, (-1 : ℝ) ∂μ :=
        integral_congr_ae ((hpK.and (Lp.coeFn_const 2 μ (1 : ℝ))).mono fun ω ⟨hωK, hωu⟩ ↦ by
          change K (p, ω) * u ω = -1
          rw [hωK, hωu, Function.const_apply, Function.const_apply, mul_one])
      rw [hint, integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Icc]
      norm_num
    have happly : (hilbertSchmidtIntegralCLM K + 1) u = (hilbertSchmidtIntegralCLM K + 1) 0 := by
      rw [map_zero, add_apply, one_apply_eq_self, hTu]
      change Lp.constL 2 μ ℝ (-1) + Lp.constL 2 μ ℝ 1 = 0
      rw [← map_add]; norm_num
    have hu0 : u = 0 := hinj happly
    have hnorm : ‖u‖ = 1 := by
      rw [Lp.norm_const' 2 _ _ two_ne_zero ENNReal.ofNat_ne_top, Measure.real,
        Measure.restrict_apply_univ, Real.volume_Icc]
      norm_num
    rw [hu0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  exact ⟨hnot_fwd, hnot_bwd, hnot_inj⟩

end BenchmarkWitnesses

end MeasureTheory
