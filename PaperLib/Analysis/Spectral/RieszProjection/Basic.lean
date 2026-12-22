module

public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import TauCeti.Analysis.Contour.Cycle.Circle
public import TauCeti.Analysis.Contour.Cycle.Fubini
public import TauCeti.Analysis.Contour.Cycle.HomologyCauchy
public import TauCeti.Analysis.Contour.Cycle.Residue
public import TauCeti.Analysis.Contour.Winding.Number.Rectangle
public import TauCeti.Analysis.Normed.Operator.Resolvent.Analytic
public import TauCeti.Analysis.Normed.Operator.Resolvent.Spectrum.Basic
public import TauCeti.Analysis.Normed.Operator.Resolvent.Spectrum.Parts
import TauCeti.Analysis.Contour.Cycle.Grid
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Characterization

/-!
# Dunford–Riesz Contour Calculus and Spectral Projections for Closed Operators

For a closed partial linear map `A : E →ₗ.[ℂ] E` on a complex Banach space `E`, this module
establishes closed-graph commutation with Bochner, interval, and contour-cycle integrals, defines
the Dunford–Riesz contour operator `A.rieszIntegral φ C` and spectral projection
`A.rieszProjection C`, and proves homology invariance, multiplicativity, idempotence, disjoint
orthogonality, and additivity over disjoint unions for spectral cycles.

## Main declarations

* `LinearPMap.IsClosed.integral_mem_graph`, `LinearPMap.IsClosed.integral_mem_domain`,
  `LinearPMap.IsClosed.apply_integral`, `LinearPMap.IsClosed.intervalIntegral_mem_graph`,
  `LinearPMap.IsClosed.cycleIntegral_mem_graph`: closed-graph commutation with integrals.
* `LinearPMap.rieszIntegral`, `LinearPMap.rieszProjection`: the Dunford–Riesz contour operator
  `(2πi)⁻¹ ∮_C φ(s) R(s, A) ds` and spectral projection `φ = 1`.
* `LinearPMap.rieszIntegral_mem_domain`, `LinearPMap.apply_rieszIntegral`,
  `LinearPMap.apply_rieszProjection`, `LinearPMap.rieszIntegral_comm_resolvent`,
  `LinearPMap.rieszIntegral_apply_comm`: domain membership and operator commutation.
* `LinearPMap.IsSpectralCycle`: predicate characterizing a contour cycle isolating a compact
  clopen spectral component `W ⊆ A.spectrum`, with circle (`isSpectralCycle_circleCycle`) and
  rectangle (`isSpectralCycle_rectPolygon_contourCycle`) constructors.
* `LinearPMap.rieszIntegral_eq_of_isSpectralCycle`,
  `LinearPMap.rieszProjection_eq_of_isSpectralCycle`,
  `LinearPMap.rieszIntegral_mul_rieszIntegral`, `LinearPMap.rieszProjection_mul_self`,
  `LinearPMap.rieszProjection_mul_eq_zero`, `LinearPMap.rieszProjection_union`: algebraic laws
  of the Dunford–Riesz functional calculus and Riesz projections.
-/

public section

noncomputable section

open Complex MeasureTheory Metric Set Topology TauCeti.Contour
open scoped Interval Real

namespace LinearPMap

/-! ## Closed-graph commutation with Bochner, interval, and cycle integrals -/

section ClosedGraphIntegral

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- **Closed-graph Bochner integral membership.** If `A` is a closed partial linear map between
complex Banach spaces and `(g a, h a)` lies in `A.graph` almost everywhere with `g` and `h`
integrable, then `(∫ g, ∫ h)` lies in `A.graph`. -/
theorem IsClosed.integral_mem_graph {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A : E →ₗ.[ℂ] F} (hA : A.IsClosed) {g : α → E} {h : α → F}
    (hg : Integrable g μ) (hh : Integrable h μ)
    (hgh : ∀ᵐ a ∂μ, (g a, h a) ∈ A.graph) :
    (∫ a, g a ∂μ, ∫ a, h a ∂μ) ∈ A.graph := by
  classical
  have : CompleteSpace A.graph := hA.completeSpace_coe
  let p : α → A.graph := fun a ↦
    if hp : (g a, h a) ∈ A.graph then ⟨(g a, h a), hp⟩ else 0
  have hp_ae : (fun a ↦ (A.graph.subtypeₗᵢ : A.graph → E × F) (p a)) =ᵐ[μ]
      fun a ↦ (g a, h a) := by
    filter_upwards [hgh] with a ha
    change ((if hp : (g a, h a) ∈ A.graph then ⟨(g a, h a), hp⟩ else (0 : A.graph) :
      A.graph) : E × F) = (g a, h a)
    rw [dite_eq_left ha]
  have hprod_int : Integrable (fun a ↦ (g a, h a)) μ := hg.prodMk hh
  have heq : (∫ a, g a ∂μ, ∫ a, h a ∂μ) = ∫ a, (g a, h a) ∂μ :=
    Prod.ext (fst_integral hprod_int).symm (snd_integral hprod_int).symm
  rw [heq, ← integral_congr_ae hp_ae, A.graph.subtypeₗᵢ.integral_comp_comm p]
  exact (∫ a, p a ∂μ).property

/-- If `A` is a closed partial linear map between complex Banach spaces and `g` takes values in
`A.domain` with both `g` and `A ∘ g` Bochner integrable, then `∫ g` belongs to `A.domain`. -/
theorem IsClosed.integral_mem_domain {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A : E →ₗ.[ℂ] F} (hA : A.IsClosed) {g : α → E}
    (hg_mem : ∀ a, g a ∈ A.domain) (hg : Integrable g μ)
    (hAg : Integrable (fun a ↦ A ⟨g a, hg_mem a⟩) μ) :
    (∫ a, g a ∂μ) ∈ A.domain :=
  mem_domain_of_mem_graph <|
    hA.integral_mem_graph hg hAg (.of_forall fun a ↦ A.mem_graph ⟨g a, hg_mem a⟩)

/-- **Closed-graph Bochner integral commutation.** Under the hypotheses of
`LinearPMap.IsClosed.integral_mem_domain`, `A` commutes with the Bochner integral. -/
theorem IsClosed.apply_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A : E →ₗ.[ℂ] F} (hA : A.IsClosed) {g : α → E}
    (hg_mem : ∀ a, g a ∈ A.domain) (hg : Integrable g μ)
    (hAg : Integrable (fun a ↦ A ⟨g a, hg_mem a⟩) μ) :
    A ⟨∫ a, g a ∂μ, hA.integral_mem_domain hg_mem hg hAg⟩ =
      ∫ a, A ⟨g a, hg_mem a⟩ ∂μ :=
  ((image_iff _).2 <|
    hA.integral_mem_graph hg hAg (.of_forall fun a ↦ A.mem_graph ⟨g a, hg_mem a⟩)).symm

/-- **Closed-graph interval integral membership.** If `A` is closed and `(g t, h t) ∈ A.graph`
for all `t ∈ uIcc a b` with `g` and `h` interval-integrable on `a..b`, then
`(∫ t in a..b, g t, ∫ t in a..b, h t) ∈ A.graph`. -/
theorem IsClosed.intervalIntegral_mem_graph {A : E →ₗ.[ℂ] F} (hA : A.IsClosed)
    {a b : ℝ} {g : ℝ → E} {h : ℝ → F}
    (hg : IntervalIntegrable g volume a b) (hh : IntervalIntegrable h volume a b)
    (hgh : ∀ t ∈ uIcc a b, (g t, h t) ∈ A.graph) :
    (∫ t in a..b, g t, ∫ t in a..b, h t) ∈ A.graph := by
  have h1 : (∫ t in Ioc a b, g t, ∫ t in Ioc a b, h t) ∈ A.graph :=
    hA.integral_mem_graph hg.1 hh.1
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
        hgh t (Ioc_subset_Icc_self.trans Icc_subset_uIcc ht))
  have h2 : (∫ t in Ioc b a, g t, ∫ t in Ioc b a, h t) ∈ A.graph :=
    hA.integral_mem_graph hg.2 hh.2
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
        hgh t (Ioc_subset_Icc_self.trans Icc_subset_uIcc' ht))
  simpa only [intervalIntegral, Prod.mk_sub_mk] using A.graph.sub_mem h1 h2

/-- **Closed-graph cycle integral membership.** If `A` is closed, `f` and `g` are continuous on the
trace of a contour cycle `C`, and `(f s, g s) ∈ A.graph` for all `s ∈ C.trace`, then
`(Cycle.integral f C, Cycle.integral g C) ∈ A.graph`. -/
theorem IsClosed.cycleIntegral_mem_graph {A : E →ₗ.[ℂ] F} (hA : A.IsClosed)
    {C : Cycle} {f : ℂ → E} {g : ℂ → F}
    (hf : ContinuousOn f (Cycle.trace C)) (hg : ContinuousOn g (Cycle.trace C))
    (hfg : ∀ s ∈ Cycle.trace C, (f s, g s) ∈ A.graph) :
    (Cycle.integral f C, Cycle.integral g C) ∈ A.graph := by
  rw [Cycle.integral_eq_sum_support, Cycle.integral_eq_sum_support]
  have hsum : (∑ γ ∈ FreeAddCommGroup.support C,
        FreeAddCommGroup.coeff γ C • (∫ t in γ.a..γ.b, deriv γ t • f (γ t)),
      ∑ γ ∈ FreeAddCommGroup.support C,
        FreeAddCommGroup.coeff γ C • (∫ t in γ.a..γ.b, deriv γ t • g (γ t))) =
      ∑ γ ∈ FreeAddCommGroup.support C,
        (FreeAddCommGroup.coeff γ C : ℂ) •
          (∫ t in γ.a..γ.b, deriv γ t • f (γ t), ∫ t in γ.a..γ.b, deriv γ t • g (γ t)) :=
    Prod.ext (by simp [Prod.fst_sum, Int.cast_smul_eq_zsmul])
      (by simp [Prod.snd_sum, Int.cast_smul_eq_zsmul])
  rw [hsum]
  refine A.graph.sum_mem fun γ hγ ↦ A.graph.smul_mem _ ?_
  refine hA.intervalIntegral_mem_graph (Cycle.intervalIntegrable_of_mem_support hf hγ)
    (Cycle.intervalIntegrable_of_mem_support hg hγ) fun t ht ↦ ?_
  have hmem := hfg (γ t) (Cycle.mem_trace_iff.mpr ⟨γ, hγ, t, ht, rfl⟩)
  simpa only [Prod.smul_mk] using A.graph.smul_mem (deriv γ t) hmem

end ClosedGraphIntegral

/-! ## The Dunford–Riesz contour integral and Riesz projection -/

section RieszIntegralDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The **Dunford–Riesz contour operator** of a partial linear map `A : E →ₗ.[ℂ] E` with weight
`φ : ℂ → ℂ` along a contour cycle `C`:
`(2πi)⁻¹ ∮_C φ(s) R(s, A) ds`. -/
def rieszIntegral (A : E →ₗ.[ℂ] E) (φ : ℂ → ℂ) (C : Cycle) : E →L[ℂ] E :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • Cycle.integral (fun s ↦ φ s • A.resolvent s) C

/-- Unfolding lemma for `LinearPMap.rieszIntegral`. -/
theorem rieszIntegral_def (A : E →ₗ.[ℂ] E) (φ : ℂ → ℂ) (C : Cycle) :
    A.rieszIntegral φ C =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • Cycle.integral (fun s ↦ φ s • A.resolvent s) C := by
  rw [rieszIntegral]

/-- The **Riesz projection** of a partial linear map `A : E →ₗ.[ℂ] E` along a contour cycle `C`,
defined as the Dunford–Riesz contour operator with constant weight `1`. -/
def rieszProjection (A : E →ₗ.[ℂ] E) (C : Cycle) : E →L[ℂ] E :=
  A.rieszIntegral (fun _ ↦ 1) C

/-- Unfolding lemma for `LinearPMap.rieszProjection`. -/
theorem rieszProjection_def (A : E →ₗ.[ℂ] E) (C : Cycle) :
    A.rieszProjection C = A.rieszIntegral (fun _ ↦ 1) C := by
  rw [rieszProjection]

/-- A nonzero cycle contained in `A.continuousResolventSet` witnesses that `A` is closed. -/
private theorem isClosed_of_isIn_resolventSet_of_ne_zero {A : E →ₗ.[ℂ] E} {C : Cycle}
    (hC : C.IsIn A.continuousResolventSet) (hC0 : C ≠ 0) : A.IsClosed := by
  have hsupp : (FreeAddCommGroup.support C).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, FreeAddCommGroup.support_eq_empty] at h
    exact hC0 h
  obtain ⟨γ, hγ⟩ := hsupp
  exact isClosed_of_mem_continuousResolventSet
    (Cycle.isIn_iff.mp hC (Cycle.mem_trace_iff.mpr ⟨γ, hγ, γ.a, left_mem_uIcc, rfl⟩))

@[simp]
theorem rieszIntegral_zero (A : E →ₗ.[ℂ] E) (φ : ℂ → ℂ) :
    A.rieszIntegral φ 0 = 0 := by
  simp [rieszIntegral_def]

@[simp]
theorem rieszProjection_zero (A : E →ₗ.[ℂ] E) :
    A.rieszProjection 0 = 0 := by
  simp [rieszProjection_def]

theorem rieszIntegral_add_cycle (A : E →ₗ.[ℂ] E) (φ : ℂ → ℂ) (C₁ C₂ : Cycle) :
    A.rieszIntegral φ (C₁ + C₂) = A.rieszIntegral φ C₁ + A.rieszIntegral φ C₂ := by
  simp [rieszIntegral_def, smul_add]

theorem rieszProjection_add_cycle (A : E →ₗ.[ℂ] E) (C₁ C₂ : Cycle) :
    A.rieszProjection (C₁ + C₂) = A.rieszProjection C₁ + A.rieszProjection C₂ :=
  A.rieszIntegral_add_cycle (fun _ ↦ 1) C₁ C₂

theorem rieszIntegral_sum_cycle {ι : Type*} (A : E →ₗ.[ℂ] E) (φ : ℂ → ℂ)
    (s : Finset ι) (C : ι → Cycle) :
    A.rieszIntegral φ (∑ i ∈ s, C i) = ∑ i ∈ s, A.rieszIntegral φ (C i) := by
  simp [rieszIntegral_def, map_sum, Finset.smul_sum]

theorem rieszIntegral_congr {A : E →ₗ.[ℂ] E} {φ ψ : ℂ → ℂ} {C : Cycle}
    (h : EqOn φ ψ (Cycle.trace C)) :
    A.rieszIntegral φ C = A.rieszIntegral ψ C := by
  rw [rieszIntegral_def, rieszIntegral_def]
  congr 1
  exact Cycle.integral_congr fun s hs ↦ by rw [h hs]

@[simp]
theorem rieszIntegral_const_smul (A : E →ₗ.[ℂ] E) (c : ℂ) (φ : ℂ → ℂ) (C : Cycle) :
    A.rieszIntegral (fun s ↦ c * φ s) C = c • A.rieszIntegral φ C := by
  rw [rieszIntegral_def, rieszIntegral_def,
    Cycle.integral_congr (g := fun s ↦ c • (φ s • A.resolvent s)) (fun s _ ↦ mul_smul _ _ _),
    Cycle.integral_smul, smul_comm]

end RieszIntegralDefs

section RieszIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The resolvent of `A` is continuous on the trace of any cycle lying in
`A.continuousResolventSet`. -/
private theorem continuousOn_resolvent_trace {A : E →ₗ.[ℂ] E} {C : Cycle}
    (hC : C.IsIn A.continuousResolventSet) :
    ContinuousOn A.resolvent (Cycle.trace C) :=
  A.analyticOnNhd_resolvent.continuousOn.mono (Cycle.isIn_iff.mp hC)

theorem rieszIntegral_add {A : E →ₗ.[ℂ] E} {φ ψ : ℂ → ℂ} {C : Cycle}
    (hC : C.IsIn A.continuousResolventSet) (hφ : ContinuousOn φ (Cycle.trace C))
    (hψ : ContinuousOn ψ (Cycle.trace C)) :
    A.rieszIntegral (fun s ↦ φ s + ψ s) C = A.rieszIntegral φ C + A.rieszIntegral ψ C := by
  have hR := continuousOn_resolvent_trace hC
  rw [rieszIntegral_def, rieszIntegral_def, rieszIntegral_def, ← smul_add]
  congr 1
  rw [Cycle.integral_congr (g := fun s ↦ φ s • A.resolvent s + ψ s • A.resolvent s)
    (fun s _ ↦ add_smul _ _ _)]
  exact Cycle.integral_add (hφ.smul hR) (hψ.smul hR)

theorem rieszIntegral_sub {A : E →ₗ.[ℂ] E} {φ ψ : ℂ → ℂ} {C : Cycle}
    (hC : C.IsIn A.continuousResolventSet) (hφ : ContinuousOn φ (Cycle.trace C))
    (hψ : ContinuousOn ψ (Cycle.trace C)) :
    A.rieszIntegral (fun s ↦ φ s - ψ s) C = A.rieszIntegral φ C - A.rieszIntegral ψ C := by
  have hR := continuousOn_resolvent_trace hC
  rw [rieszIntegral_def, rieszIntegral_def, rieszIntegral_def, ← smul_sub]
  congr 1
  rw [Cycle.integral_congr (g := fun s ↦ φ s • A.resolvent s - ψ s • A.resolvent s)
    (fun s _ ↦ sub_smul _ _ _)]
  exact Cycle.integral_sub (hφ.smul hR) (hψ.smul hR)

/-- Pointwise evaluation of `A.rieszIntegral φ C` at a vector `x : E`. -/
theorem rieszIntegral_apply {A : E →ₗ.[ℂ] E} {φ : ℂ → ℂ} {C : Cycle}
    (hC : C.IsIn A.continuousResolventSet) (hφ : ContinuousOn φ (Cycle.trace C)) (x : E) :
    A.rieszIntegral φ C x =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        Cycle.integral (fun s ↦ φ s • A.resolvent s x) C := by
  have hcont : ContinuousOn (fun s ↦ φ s • A.resolvent s) (Cycle.trace C) :=
    hφ.smul (continuousOn_resolvent_trace hC)
  rw [rieszIntegral_def, _root_.smul_apply]
  congr 1
  exact (Cycle.integral_comp_comm (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcont hγ)
    (ContinuousLinearMap.apply ℂ E x)).symm

/-- Graph membership identity for `A.rieszIntegral φ C x`: for every `x : E`,
`(A.rieszIntegral φ C x, A.rieszIntegral (fun s ↦ s * φ s) C x - ((2πi)⁻¹ * ∮_C φ) • x)` lies in
`A.graph`. -/
private theorem rieszIntegral_mem_graph {A : E →ₗ.[ℂ] E} {φ : ℂ → ℂ} {C : Cycle}
    (hC : C.IsIn A.continuousResolventSet) (hφ : ContinuousOn φ (Cycle.trace C)) (x : E) :
    (A.rieszIntegral φ C x,
      A.rieszIntegral (fun s ↦ s * φ s) C x -
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * Cycle.integral φ C) • x) ∈ A.graph := by
  by_cases hC0 : C = 0
  · subst hC0
    simp
  have hA : A.IsClosed := isClosed_of_isIn_resolventSet_of_ne_zero hC hC0
  have hRx : ContinuousOn (fun s ↦ A.resolvent s x) (Cycle.trace C) :=
    (ContinuousLinearMap.apply ℂ E x).continuous.comp_continuousOn (continuousOn_resolvent_trace hC)
  have hf : ContinuousOn (fun s ↦ φ s • A.resolvent s x) (Cycle.trace C) := hφ.smul hRx
  have hmul_φ : ContinuousOn (fun s ↦ s * φ s) (Cycle.trace C) := continuousOn_id.mul hφ
  have hg1 : ContinuousOn (fun s ↦ (s * φ s) • A.resolvent s x) (Cycle.trace C) := hmul_φ.smul hRx
  have hg2 : ContinuousOn (fun s ↦ φ s • x) (Cycle.trace C) := hφ.smul continuousOn_const
  have hg : ContinuousOn (fun s ↦ (s * φ s) • A.resolvent s x - φ s • x) (Cycle.trace C) :=
    hg1.sub hg2
  have hpair := hA.cycleIntegral_mem_graph hf hg fun s hs ↦ by
    have hsR : s ∈ A.continuousResolventSet := Cycle.isIn_iff.mp hC hs
    have hres_graph : (A.resolvent s x, s • A.resolvent s x - x) ∈ A.graph := by
      rw [← apply_resolvent hsR x]
      exact A.mem_graph ⟨A.resolvent s x, resolvent_mem_domain hsR x⟩
    have hsmul := A.graph.smul_mem (φ s) hres_graph
    simpa only [Prod.smul_mk, smul_sub, smul_smul, mul_comm (φ s) s] using hsmul
  have hscaled := A.graph.smul_mem (2 * (Real.pi : ℂ) * Complex.I)⁻¹ hpair
  have hfirst : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      Cycle.integral (fun s ↦ φ s • A.resolvent s x) C = A.rieszIntegral φ C x :=
    (rieszIntegral_apply hC hφ x).symm
  have hsecond : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      Cycle.integral (fun s ↦ (s * φ s) • A.resolvent s x - φ s • x) C =
      A.rieszIntegral (fun s ↦ s * φ s) C x -
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * Cycle.integral φ C) • x := by
    rw [Cycle.integral_sub hg1 hg2, Cycle.integral_smul_const, smul_sub,
      ← rieszIntegral_apply hC hmul_φ x, smul_smul]
  simpa only [Prod.smul_mk, hfirst, hsecond] using hscaled

/-- Every vector in the range of `A.rieszIntegral φ C` lies in `A.domain`. -/
theorem rieszIntegral_mem_domain {A : E →ₗ.[ℂ] E} {φ : ℂ → ℂ} {C : Cycle}
    (hC : C.IsIn A.continuousResolventSet) (hφ : ContinuousOn φ (Cycle.trace C)) (x : E) :
    A.rieszIntegral φ C x ∈ A.domain :=
  mem_domain_of_mem_graph (rieszIntegral_mem_graph hC hφ x)

/-- **Action of `A` on a Dunford–Riesz contour integral:**
`A (∮_C φ(s) R(s, A) x ds / 2πi) = (∮_C s φ(s) R(s, A) x ds / 2πi) - ((2πi)⁻¹ ∮_C φ(s) ds) • x`. -/
theorem apply_rieszIntegral {A : E →ₗ.[ℂ] E} {φ : ℂ → ℂ} {C : Cycle}
    (hC : C.IsIn A.continuousResolventSet) (hφ : ContinuousOn φ (Cycle.trace C)) (x : E) :
    A ⟨A.rieszIntegral φ C x, rieszIntegral_mem_domain hC hφ x⟩ =
      A.rieszIntegral (fun s ↦ s * φ s) C x -
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * Cycle.integral φ C) • x :=
  ((image_iff _).2 (rieszIntegral_mem_graph hC hφ x)).symm

/-- Every vector in the range of `A.rieszProjection C` lies in `A.domain`. -/
theorem rieszProjection_mem_domain {A : E →ₗ.[ℂ] E} {C : Cycle}
    (hC : C.IsIn A.continuousResolventSet) (x : E) :
    A.rieszProjection C x ∈ A.domain :=
  rieszIntegral_mem_domain hC continuousOn_const x

/-- **Action of `A` on the Riesz projection:** since `∮_C 1 ds = 0` for every contour cycle `C`,
`A (P x) = A.rieszIntegral id C x`. -/
theorem apply_rieszProjection {A : E →ₗ.[ℂ] E} {C : Cycle}
    (hC : C.IsIn A.continuousResolventSet) (x : E) :
    A ⟨A.rieszProjection C x, rieszProjection_mem_domain hC x⟩ =
      A.rieszIntegral id C x := by
  have h0 : Cycle.integral (fun _ : ℂ ↦ (1 : ℂ)) C = 0 :=
    Cycle.homologyCauchyTheorem isOpen_univ (Cycle.isIn_iff.mpr (subset_univ _))
      (differentiableOn_const 1) (Cycle.isNullHomologous_univ C)
  have h := apply_rieszIntegral hC (φ := fun _ ↦ 1) continuousOn_const x
  have hid : A.rieszIntegral (fun s ↦ s * 1) C = A.rieszIntegral id C :=
    rieszIntegral_congr fun s _ ↦ mul_one s
  simpa only [rieszProjection_def, h0, mul_zero, zero_smul, sub_zero, hid] using h

/-- The Dunford–Riesz operator commutes with `A.resolvent z` for every
`z ∈ A.continuousResolventSet`. -/
theorem rieszIntegral_comm_resolvent {A : E →ₗ.[ℂ] E} {φ : ℂ → ℂ} {C : Cycle}
    (hC : C.IsIn A.continuousResolventSet) (hφ : ContinuousOn φ (Cycle.trace C))
    {z : ℂ} (hz : z ∈ A.continuousResolventSet) :
    A.rieszIntegral φ C * A.resolvent z = A.resolvent z * A.rieszIntegral φ C := by
  have hcont : ContinuousOn (fun s ↦ φ s • A.resolvent s) (Cycle.trace C) :=
    hφ.smul (continuousOn_resolvent_trace hC)
  have hl := Cycle.integral_comp_comm (f := fun s ↦ φ s • A.resolvent s)
    (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcont hγ)
    (ContinuousLinearMap.mul ℂ (E →L[ℂ] E) (A.resolvent z))
  have hr := Cycle.integral_comp_comm (f := fun s ↦ φ s • A.resolvent s)
    (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcont hγ)
    ((ContinuousLinearMap.mul ℂ (E →L[ℂ] E)).flip (A.resolvent z))
  simp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply] at hl hr
  rw [rieszIntegral_def, smul_mul_assoc, mul_smul_comm, ← hl, ← hr]
  congr 1
  refine Cycle.integral_congr fun s hs ↦ ?_
  rw [smul_mul_assoc, mul_smul_comm]
  congr 1
  exact resolvent_comm (Cycle.isIn_iff.mp hC hs) hz

/-- The Riesz projection commutes with `A.resolvent z` for every `z ∈ A.continuousResolventSet`. -/
theorem rieszProjection_comm_resolvent {A : E →ₗ.[ℂ] E} {C : Cycle}
    (hC : C.IsIn A.continuousResolventSet) {z : ℂ} (hz : z ∈ A.continuousResolventSet) :
    A.rieszProjection C * A.resolvent z = A.resolvent z * A.rieszProjection C :=
  rieszIntegral_comm_resolvent hC continuousOn_const hz

/-- Two Dunford–Riesz contour operators of `A` commute with each other. -/
theorem rieszIntegral_comm_rieszIntegral {A : E →ₗ.[ℂ] E} {φ ψ : ℂ → ℂ} {C₁ C₂ : Cycle}
    (hC₁ : C₁.IsIn A.continuousResolventSet) (hφ : ContinuousOn φ (Cycle.trace C₁))
    (hC₂ : C₂.IsIn A.continuousResolventSet) (hψ : ContinuousOn ψ (Cycle.trace C₂)) :
    A.rieszIntegral φ C₁ * A.rieszIntegral ψ C₂ =
      A.rieszIntegral ψ C₂ * A.rieszIntegral φ C₁ := by
  have hcont : ContinuousOn (fun s ↦ ψ s • A.resolvent s) (Cycle.trace C₂) :=
    hψ.smul (continuousOn_resolvent_trace hC₂)
  have hl := Cycle.integral_comp_comm (f := fun s ↦ ψ s • A.resolvent s)
    (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcont hγ)
    (ContinuousLinearMap.mul ℂ (E →L[ℂ] E) (A.rieszIntegral φ C₁))
  have hr := Cycle.integral_comp_comm (f := fun s ↦ ψ s • A.resolvent s)
    (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcont hγ)
    ((ContinuousLinearMap.mul ℂ (E →L[ℂ] E)).flip (A.rieszIntegral φ C₁))
  simp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply] at hl hr
  rw [rieszIntegral_def (φ := ψ), mul_smul_comm, smul_mul_assoc, ← hl, ← hr]
  congr 1
  refine Cycle.integral_congr fun s hs ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc,
    rieszIntegral_comm_resolvent hC₁ hφ (Cycle.isIn_iff.mp hC₂ hs)]

/-- The Dunford–Riesz operator commutes with `A` on `A.domain`:
`A.rieszIntegral φ C (A x) = A (A.rieszIntegral φ C x)`. -/
theorem rieszIntegral_apply_comm {A : E →ₗ.[ℂ] E} {φ : ℂ → ℂ} {C : Cycle}
    (hC : C.IsIn A.continuousResolventSet) (hφ : ContinuousOn φ (Cycle.trace C)) (x : A.domain) :
    A.rieszIntegral φ C (A x) =
      A ⟨A.rieszIntegral φ C (x : E), rieszIntegral_mem_domain hC hφ (x : E)⟩ := by
  have hRx : ContinuousOn (fun s ↦ A.resolvent s (x : E)) (Cycle.trace C) :=
    (ContinuousLinearMap.apply ℂ E (x : E)).continuous.comp_continuousOn
      (continuousOn_resolvent_trace hC)
  have hmul_φ : ContinuousOn (fun s ↦ s * φ s) (Cycle.trace C) := continuousOn_id.mul hφ
  have hg1 : ContinuousOn (fun s ↦ (s * φ s) • A.resolvent s (x : E)) (Cycle.trace C) :=
    hmul_φ.smul hRx
  have hg2 : ContinuousOn (fun s ↦ φ s • (x : E)) (Cycle.trace C) := hφ.smul continuousOn_const
  rw [apply_rieszIntegral hC hφ (x : E), rieszIntegral_apply hC hφ (A x),
    rieszIntegral_apply hC hmul_φ (x : E)]
  have hcongr : Cycle.integral (fun s ↦ φ s • A.resolvent s (A x)) C =
      Cycle.integral (fun s ↦ (s * φ s) • A.resolvent s (x : E) - φ s • (x : E)) C := by
    refine Cycle.integral_congr fun s hs ↦ ?_
    have hsR : s ∈ A.continuousResolventSet := Cycle.isIn_iff.mp hC hs
    rw [resolvent_apply_comm hsR x, apply_resolvent hsR (x : E), smul_sub, smul_smul, mul_comm]
  rw [hcongr, Cycle.integral_sub hg1 hg2, Cycle.integral_smul_const, smul_sub, smul_smul]

/-- The Riesz projection commutes with `A` on `A.domain`:
`A.rieszProjection C (A x) = A (A.rieszProjection C x)`. -/
theorem rieszProjection_apply_comm {A : E →ₗ.[ℂ] E} {C : Cycle}
    (hC : C.IsIn A.continuousResolventSet) (x : A.domain) :
    A.rieszProjection C (A x) =
      A ⟨A.rieszProjection C (x : E), rieszProjection_mem_domain hC (x : E)⟩ :=
  rieszIntegral_apply_comm hC continuousOn_const x

end RieszIntegral

/-! ## Spectral cycles, homology invariance, and multiplicativity -/

section SpectralCycle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- A contour cycle `C` is a **spectral cycle** for a subset `W` of the spectrum of `A` when:
- `C` lies in `A.continuousResolventSet`,
- `W ⊆ A.spectrum` is compact and `A.spectrum \ W` is closed (so `W` is a compact clopen
  component of `A.spectrum`),
- `C` winds once around every point of `W` and zero times around every point of
  `A.spectrum \ W`. -/
structure IsSpectralCycle (A : E →ₗ.[ℂ] E) (W : Set ℂ) (C : Cycle) : Prop where
  /-- The trace of `C` lies in the resolvent set of `A`. -/
  isIn_resolventSet : C.IsIn A.continuousResolventSet
  /-- `W` is contained in the spectrum of `A`. -/
  subset_spectrum : W ⊆ A.spectrum
  /-- `W` is compact. -/
  isCompact : IsCompact W
  /-- The complementary spectral part `A.spectrum \ W` is closed. -/
  isClosed_sdiff : _root_.IsClosed (A.spectrum \ W)
  /-- `C` winds once around every point of `W`. -/
  windingNumber_eq_one : ∀ s ∈ W, Cycle.windingNumber s C = 1
  /-- `C` does not wind around any point of `A.spectrum \ W`. -/
  windingNumber_eq_zero : ∀ s ∈ A.spectrum \ W, Cycle.windingNumber s C = 0

omit [CompleteSpace E] in
/-- Unfolding lemma for `LinearPMap.IsSpectralCycle`. -/
theorem isSpectralCycle_iff {A : E →ₗ.[ℂ] E} {W : Set ℂ} {C : Cycle} :
    A.IsSpectralCycle W C ↔
      C.IsIn A.continuousResolventSet ∧ W ⊆ A.spectrum ∧ IsCompact W ∧
        _root_.IsClosed (A.spectrum \ W) ∧
        (∀ s ∈ W, Cycle.windingNumber s C = 1) ∧
        (∀ s ∈ A.spectrum \ W, Cycle.windingNumber s C = 0) :=
  ⟨fun h ↦ ⟨h.isIn_resolventSet, h.subset_spectrum, h.isCompact, h.isClosed_sdiff,
    h.windingNumber_eq_one, h.windingNumber_eq_zero⟩, fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3,
      h4,
      h5, h6⟩⟩

/-- The zero cycle is a spectral cycle for the empty spectral set. -/
theorem isSpectralCycle_empty_zero (A : E →ₗ.[ℂ] E) :
    A.IsSpectralCycle ∅ 0 where
  isIn_resolventSet := Cycle.IsIn.zero _
  subset_spectrum := empty_subset _
  isCompact := isCompact_empty
  isClosed_sdiff := by simpa using A.isClosed_spectrum
  windingNumber_eq_one := fun _ h ↦ h.elim
  windingNumber_eq_zero := fun _ _ ↦ by simp

omit [CompleteSpace E] in
/-- The sum of spectral cycles for two disjoint compact clopen spectral sets is a spectral cycle
for their union. -/
theorem IsSpectralCycle.add {A : E →ₗ.[ℂ] E} {W₁ W₂ : Set ℂ} {C₁ C₂ : Cycle}
    (h₁ : A.IsSpectralCycle W₁ C₁) (h₂ : A.IsSpectralCycle W₂ C₂) (hdisj : Disjoint W₁ W₂) :
    A.IsSpectralCycle (W₁ ∪ W₂) (C₁ + C₂) where
  isIn_resolventSet := h₁.isIn_resolventSet.add h₂.isIn_resolventSet
  subset_spectrum := union_subset h₁.subset_spectrum h₂.subset_spectrum
  isCompact := h₁.isCompact.union h₂.isCompact
  isClosed_sdiff := by
    have heq : A.spectrum \ (W₁ ∪ W₂) = (A.spectrum \ W₁) ∩ (A.spectrum \ W₂) := by
      ext s
      simp only [mem_sdiff, mem_union, mem_inter_iff]
      tauto
    rw [heq]
    exact h₁.isClosed_sdiff.inter h₂.isClosed_sdiff
  windingNumber_eq_one s hs := by
    rw [(Cycle.windingNumber s).map_add]
    rcases hs with hs₁ | hs₂
    · rw [h₁.windingNumber_eq_one s hs₁,
        h₂.windingNumber_eq_zero s ⟨h₁.subset_spectrum hs₁, disjoint_left.mp hdisj hs₁⟩, add_zero]
    · rw [h₁.windingNumber_eq_zero s ⟨h₂.subset_spectrum hs₂, disjoint_right.mp hdisj hs₂⟩,
        h₂.windingNumber_eq_one s hs₂, zero_add]
  windingNumber_eq_zero s hs := by
    rw [(Cycle.windingNumber s).map_add, h₁.windingNumber_eq_zero s ⟨hs.1, fun h ↦ hs.2 (Or.inl h)⟩,
      h₂.windingNumber_eq_zero s ⟨hs.1, fun h ↦ hs.2 (Or.inr h)⟩, add_zero]

/-- **Circle spectral-cycle constructor.** If `ball s₀ r ∩ A.spectrum = {s₀}` and `0 < ρ < r`,
then `circleCycle s₀ ρ` is a spectral cycle for `{s₀}`. -/
theorem isSpectralCycle_circleCycle {A : E →ₗ.[ℂ] E} {s₀ : ℂ} {r ρ : ℝ}
    (hiso : Metric.ball s₀ r ∩ A.spectrum = {s₀}) (hρ0 : 0 < ρ) (hρr : ρ < r) :
    A.IsSpectralCycle {s₀} (circleCycle s₀ ρ) where
  isIn_resolventSet := by
    rw [Cycle.isIn_iff, Cycle.trace_circleCycle, abs_of_pos hρ0]
    intro z hz
    have hball : z ∈ Metric.ball s₀ r := by
      rw [Metric.mem_ball]
      exact (Metric.mem_sphere.mp hz).trans_lt hρr
    have hne : z ≠ s₀ := by
      intro h
      subst h
      have := Metric.mem_sphere.mp hz
      rw [dist_self] at this
      linarith
    by_contra hnot
    have hspec : z ∈ A.spectrum := (mem_spectrum_iff A z).mpr hnot
    have hmem : z ∈ ({s₀} : Set ℂ) := hiso ▸ ⟨hball, hspec⟩
    exact hne hmem
  subset_spectrum := by
    intro s hs
    have hmem : s ∈ Metric.ball s₀ r ∩ A.spectrum := hiso.symm ▸ hs
    exact hmem.2
  isCompact := isCompact_singleton
  isClosed_sdiff := by
    have heq : A.spectrum \ {s₀} = A.spectrum ∩ (Metric.ball s₀ r)ᶜ := by
      ext s
      constructor
      · rintro ⟨hs, hne⟩
        refine ⟨hs, fun hball ↦ hne ?_⟩
        exact hiso ▸ ⟨hball, hs⟩
      · rintro ⟨hs, hnb⟩
        refine ⟨hs, fun heq' ↦ hnb ?_⟩
        rw [mem_singleton_iff.mp heq']
        exact Metric.mem_ball_self (hρ0.trans hρr)
    rw [heq]
    exact A.isClosed_spectrum.inter Metric.isOpen_ball.isClosed_compl
  windingNumber_eq_one s hs := by
    rw [mem_singleton_iff.mp hs]
    exact Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by simpa using hρ0)
  windingNumber_eq_zero s hs := by
    have hnb : s ∉ Metric.ball s₀ r := fun hball ↦ hs.2 (hiso ▸ ⟨hball, hs.1⟩)
    rw [Metric.mem_ball, not_lt] at hnb
    exact Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hρ0.le (hρr.trans_le hnb)

/-- **Rectangle spectral-cycle constructor.** If `z` is strictly below and to the left of `w`, and
the frontier of `Complex.Rectangle z w` lies in `A.continuousResolventSet`, then the
counterclockwise rectangle boundary cycle `(Complex.rectPolygon z w).contourCycle` is a spectral
cycle for `W = A.spectrum ∩ Complex.Rectangle z w`. -/
theorem isSpectralCycle_rectPolygon_contourCycle {A : E →ₗ.[ℂ] E} {z w : ℂ}
    (hre : z.re < w.re) (him : z.im < w.im)
    (hfr : frontier (Complex.Rectangle z w) ⊆ A.continuousResolventSet) :
    A.IsSpectralCycle (A.spectrum ∩ Complex.Rectangle z w)
      (Complex.rectPolygon z w).contourCycle := by
  have htrace : Cycle.trace (Complex.rectPolygon z w).contourCycle =
      frontier (Complex.Rectangle z w) := by
    rw [Polygon.trace_contourCycle, Complex.boundary_rectPolygon]
  have hwind : ∀ p : ℂ, Cycle.windingNumber p (Complex.rectPolygon z w).contourCycle =
      TauCeti.Contour.windingNumber (Complex.rectBoundary z w) 0 4 p := fun p ↦ by
    rw [Polygon.contourCycle_def, Polygon.contourCurve_def, Cycle.windingNumber_of_raw,
      Nat.cast_ofNat, ← Complex.rectBoundary_def]
  have hopen : interior (Complex.Rectangle z w) = Ioo z.re w.re ×ℂ Ioo z.im w.im :=
    Complex.interior_rectangle hre.le him.le
  refine
    { isIn_resolventSet := by rwa [Cycle.isIn_iff, htrace]
      subset_spectrum := inter_subset_left
      isCompact := (isCompact_uIcc.reProdIm isCompact_uIcc).inter_left A.isClosed_spectrum
      isClosed_sdiff := ?_
      windingNumber_eq_one := fun s hs ↦ ?_
      windingNumber_eq_zero := fun s hs ↦ ?_ }
  · have heq : A.spectrum \ (A.spectrum ∩ Complex.Rectangle z w) =
        A.spectrum ∩ (interior (Complex.Rectangle z w))ᶜ := by
      ext s
      constructor
      · rintro ⟨hs, hnot⟩
        exact ⟨hs, fun hint ↦ hnot ⟨hs, interior_subset hint⟩⟩
      · rintro ⟨hs, hnint⟩
        refine ⟨hs, fun hrect ↦ ?_⟩
        have hmem_fr : s ∈ frontier (Complex.Rectangle z w) :=
          ⟨(Complex.isClosed_rectangle z w).closure_eq.symm ▸ hrect.2, hnint⟩
        exact (mem_spectrum_iff A s).mp hs (hfr hmem_fr)
    rw [heq]
    exact A.isClosed_spectrum.inter isOpen_interior.isClosed_compl
  · have hnfr : s ∉ frontier (Complex.Rectangle z w) := fun h ↦
      (mem_spectrum_iff A s).mp hs.1 (hfr h)
    have hint : s ∈ interior (Complex.Rectangle z w) := by
      by_contra hnint
      exact hnfr ⟨(Complex.isClosed_rectangle z w).closure_eq.symm ▸ hs.2, hnint⟩
    rw [hwind, windingNumber_rectBoundary_eq_one (hopen ▸ hint)]
  · have hnrect : s ∉ Complex.Rectangle z w := fun h ↦ hs.2 ⟨hs.1, h⟩
    rw [hwind, windingNumber_rectBoundary_eq_zero hnrect]

/-- **Homology invariance of the Dunford–Riesz contour integral.** If `φ` is holomorphic on an
open set `U` and `C₁`, `C₂` are spectral cycles for the same spectral component `W` that lie in
`U` and are null-homologous in `U`, then `A.rieszIntegral φ C₁ = A.rieszIntegral φ C₂`. -/
theorem rieszIntegral_eq_of_isSpectralCycle {A : E →ₗ.[ℂ] E} {W U : Set ℂ} {φ : ℂ → ℂ}
    {C₁ C₂ : Cycle} (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U)
    (h₁ : A.IsSpectralCycle W C₁) (h₂ : A.IsSpectralCycle W C₂)
    (hC₁U : C₁.IsIn U) (hC₂U : C₂.IsIn U)
    (hnull₁ : C₁.IsNullHomologous U) (hnull₂ : C₂.IsNullHomologous U) :
    A.rieszIntegral φ C₁ = A.rieszIntegral φ C₂ := by
  rw [rieszIntegral_def, rieszIntegral_def]
  congr 1
  have hdiff : DifferentiableOn ℂ (fun s ↦ φ s • A.resolvent s) (U \ A.spectrum) :=
    (hφ.mono sdiff_subset).smul
      (A.analyticOnNhd_resolvent.differentiableOn.mono fun s hs ↦
        not_not.mp ((mem_spectrum_iff A s).not.mp hs.2))
  refine Cycle.integral_eq_of_windingNumber_eq hU A.isClosed_spectrum hdiff ?_ ?_ hnull₁ hnull₂ ?_
  · exact Cycle.isIn_iff.mpr fun s hs ↦
      ⟨Cycle.isIn_iff.mp hC₁U hs,
        (mem_spectrum_iff A s).not.mpr (not_not.mpr (Cycle.isIn_iff.mp h₁.isIn_resolventSet hs))⟩
  · exact Cycle.isIn_iff.mpr fun s hs ↦
      ⟨Cycle.isIn_iff.mp hC₂U hs,
        (mem_spectrum_iff A s).not.mpr (not_not.mpr (Cycle.isIn_iff.mp h₂.isIn_resolventSet hs))⟩
  · intro s hs
    by_cases hsW : s ∈ W
    · rw [h₁.windingNumber_eq_one s hsW, h₂.windingNumber_eq_one s hsW]
    · rw [h₁.windingNumber_eq_zero s ⟨hs, hsW⟩, h₂.windingNumber_eq_zero s ⟨hs, hsW⟩]

/-- **Homology invariance for entire weights.** For an entire function `φ`, any two spectral cycles
for `W` yield the same Dunford–Riesz operator. -/
theorem rieszIntegral_eq_of_isSpectralCycle_entire {A : E →ₗ.[ℂ] E} {W : Set ℂ} {φ : ℂ → ℂ}
    {C₁ C₂ : Cycle} (hφ : Differentiable ℂ φ)
    (h₁ : A.IsSpectralCycle W C₁) (h₂ : A.IsSpectralCycle W C₂) :
    A.rieszIntegral φ C₁ = A.rieszIntegral φ C₂ :=
  rieszIntegral_eq_of_isSpectralCycle isOpen_univ hφ.differentiableOn h₁ h₂
    (Cycle.isIn_iff.mpr (subset_univ _)) (Cycle.isIn_iff.mpr (subset_univ _))
    (Cycle.isNullHomologous_univ _) (Cycle.isNullHomologous_univ _)

/-- **Homology invariance of the Riesz projection.** Any two spectral cycles for the same spectral
component `W` define the same Riesz projection. -/
theorem rieszProjection_eq_of_isSpectralCycle {A : E →ₗ.[ℂ] E} {W : Set ℂ} {C₁ C₂ : Cycle}
    (h₁ : A.IsSpectralCycle W C₁) (h₂ : A.IsSpectralCycle W C₂) :
    A.rieszProjection C₁ = A.rieszProjection C₂ :=
  rieszIntegral_eq_of_isSpectralCycle_entire (differentiable_const 1) h₁ h₂

/-! ### Multiplicativity via Fubini and nested cycles -/

/-- Auxiliary evaluation of the inner cycle integral after splitting with the resolvent identity. -/
private theorem integral_div_sub_smul_resolvent {A : E →ₗ.[ℂ] E} {U : Set ℂ} (hU : IsOpen U)
    {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ U) {Γ₂ : Cycle} (c : ℂ) {z : ℂ}
    (hzR : z ∈ A.continuousResolventSet) (hΓ₂U : Γ₂.IsIn U) (hR₂ : Γ₂.IsIn A.continuousResolventSet)
    (hU₂ : Γ₂.IsNullHomologous U) (hz₂ : z ∉ Cycle.trace Γ₂) :
    Cycle.integral (fun w ↦ (c / (w - z)) • (ψ w • A.resolvent w)) Γ₂ =
      (2 * (Real.pi : ℂ) * Complex.I * Cycle.windingNumber z Γ₂ * ψ z) • (c • A.resolvent z) -
        (c • A.resolvent z) * Cycle.integral (fun w ↦ ψ w • A.resolvent w) Γ₂ := by
  have hsub : ∀ w ∈ Cycle.trace Γ₂, w - z ≠ 0 := fun w hw ↦ sub_ne_zero.mpr fun h ↦ hz₂ (h ▸ hw)
  have hψ₂ : ContinuousOn ψ (Cycle.trace Γ₂) := hψ.continuousOn.mono (Cycle.isIn_iff.mp hΓ₂U)
  have hψR₂ : ContinuousOn (fun w ↦ ψ w • A.resolvent w) (Cycle.trace Γ₂) :=
    hψ₂.smul (continuousOn_resolvent_trace hR₂)
  have hψz : ContinuousOn (fun w ↦ ψ w / (w - z)) (Cycle.trace Γ₂) :=
    hψ₂.div (continuousOn_id.sub continuousOn_const) hsub
  have hBz : ContinuousOn (fun w ↦ (c / (w - z)) • (ψ w • A.resolvent w)) (Cycle.trace Γ₂) :=
    (continuousOn_const.div (continuousOn_id.sub continuousOn_const) hsub).smul hψR₂
  have hmul := Cycle.integral_comp_comm (f := fun w ↦ ψ w • A.resolvent w)
    (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hψR₂ hγ)
    (ContinuousLinearMap.mul ℂ (E →L[ℂ] E) (c • A.resolvent z))
  simp only [ContinuousLinearMap.mul_apply'] at hmul
  have hsplit : Cycle.integral (fun w ↦ (c • A.resolvent z) * (ψ w • A.resolvent w)) Γ₂ =
      Cycle.integral (fun w ↦ (ψ w / (w - z)) • (c • A.resolvent z)) Γ₂ -
        Cycle.integral (fun w ↦ (c / (w - z)) • (ψ w • A.resolvent w)) Γ₂ := by
    rw [← Cycle.integral_sub (f := fun w ↦ (ψ w / (w - z)) • (c • A.resolvent z))
      (g := fun w ↦ (c / (w - z)) • (ψ w • A.resolvent w)) (hψz.smul continuousOn_const) hBz]
    refine Cycle.integral_congr fun w hw ↦ ?_
    have hres : A.resolvent z * A.resolvent w =
        (w - z)⁻¹ • (A.resolvent z - A.resolvent w) := by
      have hsub' := resolvent_sub_resolvent hzR (Cycle.isIn_iff.mp hR₂ hw)
      change A.resolvent z - A.resolvent w = (w - z) • (A.resolvent z * A.resolvent w) at hsub'
      rw [hsub', smul_smul, inv_mul_cancel₀ (hsub w hw), one_smul]
    rw [smul_mul_smul_comm, hres]
    module
  rw [← hmul, hsplit, Cycle.integral_smul_const,
    Cycle.cauchyIntegralFormula_nullHomologous hU hψ hΓ₂U hU₂ hz₂, sub_sub_cancel]

/-- Auxiliary double integral vanishing when `Γ₁` does not wind around any point of `Γ₂`. -/
private theorem integral_integral_div_sub_smul_resolvent {A : E →ₗ.[ℂ] E} {U₁ : Set ℂ}
    (hU₁ : IsOpen U₁) {φ ψ : ℂ → ℂ} {Γ₁ Γ₂ : Cycle} (hφ : DifferentiableOn ℂ φ U₁)
    (hψ : ContinuousOn ψ (Cycle.trace Γ₂))
    (hΓ₁U : Γ₁.IsIn U₁) (hR₂ : Γ₂.IsIn A.continuousResolventSet)
    (hnull₁ : Γ₁.IsNullHomologous U₁) (h₁₂ : Disjoint (Cycle.trace Γ₁) (Cycle.trace Γ₂))
    (hw₁ : ∀ w ∈ Cycle.trace Γ₂, Cycle.windingNumber w Γ₁ = 0) :
    Cycle.integral (fun z ↦ Cycle.integral (fun w ↦ (φ z / (w - z)) • (ψ w • A.resolvent w)) Γ₂)
      Γ₁ = 0 := by
  have hφ₁ : ContinuousOn φ (Cycle.trace Γ₁) := hφ.continuousOn.mono (Cycle.isIn_iff.mp hΓ₁U)
  have hψR₂ : ContinuousOn (fun w ↦ ψ w • A.resolvent w) (Cycle.trace Γ₂) :=
    hψ.smul (continuousOn_resolvent_trace hR₂)
  have hne : ∀ p ∈ Cycle.trace Γ₁ ×ˢ Cycle.trace Γ₂, p.2 - p.1 ≠ 0 := fun p hp ↦
    sub_ne_zero.mpr fun h ↦ disjoint_left.mp h₁₂ (mem_prod.mp hp).1 (h ▸ (mem_prod.mp hp).2)
  have hcont : ContinuousOn
      (Function.uncurry fun z w ↦ (φ z / (w - z)) • (ψ w • A.resolvent w))
      (Cycle.trace Γ₁ ×ˢ Cycle.trace Γ₂) :=
    ((hφ₁.comp continuousOn_fst fun _ hp ↦ (mem_prod.mp hp).1).div
      (continuousOn_snd.sub continuousOn_fst) hne).smul
      (hψR₂.comp continuousOn_snd fun _ hp ↦ (mem_prod.mp hp).2)
  rw [Cycle.integral_integral_swap hcont]
  have hzero : ∀ w ∈ Cycle.trace Γ₂,
      Cycle.integral (fun z ↦ (φ z / (w - z)) • (ψ w • A.resolvent w)) Γ₁ =
        (0 : ℂ) • (ψ w • A.resolvent w) := by
    intro w hw
    have hw₁' : w ∉ Cycle.trace Γ₁ := disjoint_right.mp h₁₂ hw
    have hcauchy : Cycle.integral (fun z ↦ φ z / (w - z)) Γ₁ = 0 := by
      rw [Cycle.integral_congr (g := fun z ↦ (-1 : ℂ) • (φ z / (z - w))) fun z _ ↦ by
            simp only [smul_eq_mul, ← neg_sub z w, div_neg, neg_one_mul],
        Cycle.integral_smul, Cycle.cauchyIntegralFormula_nullHomologous hU₁ hφ hΓ₁U hnull₁ hw₁',
        hw₁ w hw]
      simp
    rw [← hcauchy, ← Cycle.integral_smul_const]
  rw [Cycle.integral_congr hzero, Cycle.integral_smul, zero_smul]

/-- **Product formula for Dunford–Riesz contour integrals over disjoint cycles.** If `Γ₁` does not
wind around `Γ₂` and `Γ₂` has constant winding number `k` on `trace Γ₁`, then
`A.rieszIntegral φ Γ₁ * A.rieszIntegral ψ Γ₂ = k • A.rieszIntegral (φ * ψ) Γ₁`. -/
private theorem rieszIntegral_mul_rieszIntegral_of_disjoint {A : E →ₗ.[ℂ] E} {U₁ U₂ : Set ℂ}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) {φ ψ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ U₁) (hψ : DifferentiableOn ℂ ψ U₂) {Γ₁ Γ₂ : Cycle}
    (hΓ₁U : Γ₁.IsIn U₁) (hΓ₂U : Γ₂.IsIn U₂)
    (hR₁ : Γ₁.IsIn A.continuousResolventSet) (hR₂ : Γ₂.IsIn A.continuousResolventSet)
    (hnull₁ : Γ₁.IsNullHomologous U₁) (hnull₂ : Γ₂.IsNullHomologous U₂)
    (h₁₂ : Disjoint (Cycle.trace Γ₁) (Cycle.trace Γ₂))
    (hw₁ : ∀ w ∈ Cycle.trace Γ₂, Cycle.windingNumber w Γ₁ = 0)
    (k : ℂ) (hw₂ : ∀ z ∈ Cycle.trace Γ₁, Cycle.windingNumber z Γ₂ = k) :
    A.rieszIntegral φ Γ₁ * A.rieszIntegral ψ Γ₂ =
      k • A.rieszIntegral (fun z ↦ φ z * ψ z) Γ₁ := by
  have hφR₁ : ContinuousOn (fun z ↦ φ z • A.resolvent z) (Cycle.trace Γ₁) :=
    (hφ.continuousOn.mono (Cycle.isIn_iff.mp hΓ₁U)).smul (continuousOn_resolvent_trace hR₁)
  set I₂ := Cycle.integral (fun w ↦ ψ w • A.resolvent w) Γ₂
  have hinner : ∀ z ∈ Cycle.trace Γ₁,
      Cycle.integral (fun w ↦ (φ z / (w - z)) • (ψ w • A.resolvent w)) Γ₂ =
        (2 * (Real.pi : ℂ) * Complex.I * k * ψ z) • (φ z • A.resolvent z) -
          (φ z • A.resolvent z) * I₂ := fun z hz ↦ by
    rw [← hw₂ z hz]
    exact integral_div_sub_smul_resolvent hU₂ hψ (φ z) (Cycle.isIn_iff.mp hR₁ hz) hΓ₂U hR₂
      hnull₂ (disjoint_left.mp h₁₂ hz)
  have hB₀ := integral_integral_div_sub_smul_resolvent hU₁ hφ
    (hψ.continuousOn.mono (Cycle.isIn_iff.mp hΓ₂U)) hΓ₁U hR₂ hnull₁ h₁₂ hw₁
  have hI₁ := Cycle.integral_comp_comm (f := fun z ↦ φ z • A.resolvent z)
    (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hφR₁ hγ)
    ((ContinuousLinearMap.mul ℂ (E →L[ℂ] E)).flip I₂)
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply'] at hI₁
  have hfirst_cont : ContinuousOn
      (fun z ↦ (2 * (Real.pi : ℂ) * Complex.I * k * ψ z) • (φ z • A.resolvent z))
      (Cycle.trace Γ₁) := by
    by_cases hk : k = 0
    · subst hk
      simpa using continuousOn_const
    · have hψ₁ : ContinuousOn ψ (Cycle.trace Γ₁) :=
        hψ.continuousOn.mono fun z hz ↦ by
          by_contra hzU₂
          exact hk ((hw₂ z hz).symm.trans (Cycle.isNullHomologous_iff.mp hnull₂ z hzU₂))
      exact (continuousOn_const.mul hψ₁).smul hφR₁
  have hJ : Cycle.integral
      (fun z ↦ (2 * (Real.pi : ℂ) * Complex.I * k * ψ z) • (φ z • A.resolvent z)) Γ₁ =
      (2 * (Real.pi : ℂ) * Complex.I * k) •
        Cycle.integral (fun z ↦ (φ z * ψ z) • A.resolvent z) Γ₁ := by
    rw [← Cycle.integral_smul]
    exact Cycle.integral_congr fun z _ ↦ by module
  have hsecond_cont : ContinuousOn (fun z ↦ φ z • A.resolvent z * I₂) (Cycle.trace Γ₁) :=
    hφR₁.mul continuousOn_const
  rw [Cycle.integral_congr hinner, Cycle.integral_sub hfirst_cont hsecond_cont,
    hJ, hI₁, sub_eq_zero] at hB₀
  rw [rieszIntegral_def, rieszIntegral_def, rieszIntegral_def, smul_mul_smul_comm, ← hB₀,
    smul_smul, smul_smul]
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  congr 1
  field_simp [h2pi]

/-- **Multiplicativity of the Dunford–Riesz functional calculus.** For functions `φ, ψ` holomorphic
on an open set `U` and a spectral cycle `C` for `W` contained in `U` and null-homologous in `U`,
`A.rieszIntegral φ C * A.rieszIntegral ψ C = A.rieszIntegral (φ * ψ) C`. -/
theorem rieszIntegral_mul_rieszIntegral {A : E →ₗ.[ℂ] E} {W U : Set ℂ} {φ ψ : ℂ → ℂ} {C : Cycle}
    (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U) (hψ : DifferentiableOn ℂ ψ U)
    (hC : A.IsSpectralCycle W C) (hCU : C.IsIn U) (hnull : C.IsNullHomologous U) :
    A.rieszIntegral φ C * A.rieszIntegral ψ C = A.rieszIntegral (fun z ↦ φ z * ψ z) C := by
  have hWU : W ⊆ U := fun s hs ↦ by
    by_contra hsU
    have h0 := Cycle.isNullHomologous_iff.mp hnull s hsU
    rw [hC.windingNumber_eq_one s hs] at h0
    exact one_ne_zero h0
  set G := U \ (A.spectrum \ W)
  have hG : IsOpen G := hU.sdiff hC.isClosed_sdiff
  have hWG : W ⊆ G := fun s hs ↦ ⟨hWU hs, fun h ↦ h.2 hs⟩
  obtain ⟨Γ₁, Γ₂, h₁, h₂, hn₁, hn₂, hw₁, hw₂, hdisj, hw₁₂, hw₂₁⟩ :=
    hC.isCompact.exists_nested_cycles_windingNumber_eq_one hG hWG
  have hG_sdiff : G \ W = U \ A.spectrum := by
    ext s
    simp only [G, mem_sdiff]
    constructor
    · rintro ⟨⟨hsU, hsnot⟩, hsW⟩
      exact ⟨hsU, fun hsA ↦ hsnot ⟨hsA, hsW⟩⟩
    · rintro ⟨hsU, hsnotA⟩
      exact ⟨⟨hsU, fun h ↦ hsnotA h.1⟩, fun hsW ↦ hsnotA (hC.subset_spectrum hsW)⟩
  have hsc₁ : A.IsSpectralCycle W Γ₁ :=
    { isIn_resolventSet := Cycle.isIn_iff.mpr fun z hz ↦
        not_not.mp ((mem_spectrum_iff A z).not.mp ((hG_sdiff ▸ Cycle.isIn_iff.mp h₁ hz).2))
      subset_spectrum := hC.subset_spectrum
      isCompact := hC.isCompact
      isClosed_sdiff := hC.isClosed_sdiff
      windingNumber_eq_one := hw₁
      windingNumber_eq_zero := fun s hs ↦
        Cycle.isNullHomologous_iff.mp hn₁ s (fun hGmem ↦ hGmem.2 hs) }
  have hsc₂ : A.IsSpectralCycle W Γ₂ :=
    { isIn_resolventSet := Cycle.isIn_iff.mpr fun z hz ↦
        not_not.mp ((mem_spectrum_iff A z).not.mp ((hG_sdiff ▸ Cycle.isIn_iff.mp h₂ hz).2))
      subset_spectrum := hC.subset_spectrum
      isCompact := hC.isCompact
      isClosed_sdiff := hC.isClosed_sdiff
      windingNumber_eq_one := hw₂
      windingNumber_eq_zero := fun s hs ↦
        Cycle.isNullHomologous_iff.mp hn₂ s (fun hGmem ↦ hGmem.2 hs) }
  have hΓ₁U : Γ₁.IsIn U := Cycle.isIn_iff.mpr fun z hz ↦ (Cycle.isIn_iff.mp h₁ hz).1.1
  have hΓ₂U : Γ₂.IsIn U := Cycle.isIn_iff.mpr fun z hz ↦ (Cycle.isIn_iff.mp h₂ hz).1.1
  have hU₁ : Γ₁.IsNullHomologous U := hn₁.mono sdiff_subset
  have hU₂ : Γ₂.IsNullHomologous U := hn₂.mono sdiff_subset
  have hmul_diff : DifferentiableOn ℂ (fun z ↦ φ z * ψ z) U := hφ.mul hψ
  rw [rieszIntegral_eq_of_isSpectralCycle hU hφ hC hsc₁ hCU hΓ₁U hnull hU₁,
    rieszIntegral_eq_of_isSpectralCycle hU hψ hC hsc₂ hCU hΓ₂U hnull hU₂,
    rieszIntegral_eq_of_isSpectralCycle hU hmul_diff hC hsc₁ hCU hΓ₁U hnull hU₁]
  simpa using rieszIntegral_mul_rieszIntegral_of_disjoint hU hU hφ hψ hΓ₁U hΓ₂U
    hsc₁.isIn_resolventSet hsc₂.isIn_resolventSet hU₁ hU₂ hdisj hw₁₂ 1 hw₂₁

/-- **Idempotence of the Riesz projection:** `P * P = P`. -/
theorem rieszProjection_mul_self {A : E →ₗ.[ℂ] E} {W : Set ℂ} {C : Cycle}
    (hC : A.IsSpectralCycle W C) :
    A.rieszProjection C * A.rieszProjection C = A.rieszProjection C := by
  simpa only [rieszProjection_def, mul_one] using
    rieszIntegral_mul_rieszIntegral isOpen_univ (differentiableOn_const 1)
      (differentiableOn_const 1) hC (Cycle.isIn_iff.mpr (subset_univ _))
      (Cycle.isNullHomologous_univ _)

/-- Pointwise idempotence of the Riesz projection: `P (P x) = P x`. -/
theorem rieszProjection_apply_idem {A : E →ₗ.[ℂ] E} {W : Set ℂ} {C : Cycle}
    (hC : A.IsSpectralCycle W C) (x : E) :
    A.rieszProjection C (A.rieszProjection C x) = A.rieszProjection C x :=
  DFunLike.congr_fun (rieszProjection_mul_self hC) x

/-- **Orthogonality of Riesz projections for disjoint spectral components:** `P₁ * P₂ = 0`. -/
theorem rieszProjection_mul_eq_zero {A : E →ₗ.[ℂ] E} {W₁ W₂ : Set ℂ} {C₁ C₂ : Cycle}
    (h₁ : A.IsSpectralCycle W₁ C₁) (h₂ : A.IsSpectralCycle W₂ C₂) (hdisj : Disjoint W₁ W₂) :
    A.rieszProjection C₁ * A.rieszProjection C₂ = 0 := by
  obtain ⟨U₁, U₂, hU₁, hU₂, hW₁U₁, hW₂U₂, hUdisj⟩ :=
    SeparatedNhds.of_isCompact_isClosed h₁.isCompact h₂.isCompact.isClosed hdisj
  set G₁ := U₁ \ (A.spectrum \ W₁)
  set G₂ := U₂ \ (A.spectrum \ W₂)
  have hG₁ : IsOpen G₁ := hU₁.sdiff h₁.isClosed_sdiff
  have hG₂ : IsOpen G₂ := hU₂.sdiff h₂.isClosed_sdiff
  have hWG₁ : W₁ ⊆ G₁ := fun s hs ↦ ⟨hW₁U₁ hs, fun h ↦ h.2 hs⟩
  have hWG₂ : W₂ ⊆ G₂ := fun s hs ↦ ⟨hW₂U₂ hs, fun h ↦ h.2 hs⟩
  obtain ⟨Γ₁, hΓ₁, hn₁, hw₁⟩ := h₁.isCompact.exists_cycle_windingNumber_eq_one hG₁ hWG₁
  obtain ⟨Γ₂, hΓ₂, hn₂, hw₂⟩ := h₂.isCompact.exists_cycle_windingNumber_eq_one hG₂ hWG₂
  have hsc₁ : A.IsSpectralCycle W₁ Γ₁ :=
    { isIn_resolventSet := Cycle.isIn_iff.mpr fun z hz ↦ by
        have hz' := Cycle.isIn_iff.mp hΓ₁ hz
        exact not_not.mp ((mem_spectrum_iff A z).not.mp fun hA ↦ hz'.1.2 ⟨hA, hz'.2⟩)
      subset_spectrum := h₁.subset_spectrum
      isCompact := h₁.isCompact
      isClosed_sdiff := h₁.isClosed_sdiff
      windingNumber_eq_one := hw₁
      windingNumber_eq_zero := fun s hs ↦ Cycle.isNullHomologous_iff.mp hn₁ s (fun h ↦ h.2 hs) }
  have hsc₂ : A.IsSpectralCycle W₂ Γ₂ :=
    { isIn_resolventSet := Cycle.isIn_iff.mpr fun z hz ↦ by
        have hz' := Cycle.isIn_iff.mp hΓ₂ hz
        exact not_not.mp ((mem_spectrum_iff A z).not.mp fun hA ↦ hz'.1.2 ⟨hA, hz'.2⟩)
      subset_spectrum := h₂.subset_spectrum
      isCompact := h₂.isCompact
      isClosed_sdiff := h₂.isClosed_sdiff
      windingNumber_eq_one := hw₂
      windingNumber_eq_zero := fun s hs ↦ Cycle.isNullHomologous_iff.mp hn₂ s (fun h ↦ h.2 hs) }
  have hGdisj : Disjoint G₁ G₂ := hUdisj.mono sdiff_subset sdiff_subset
  have htr_disj : Disjoint (Cycle.trace Γ₁) (Cycle.trace Γ₂) :=
    hGdisj.mono (fun z hz ↦ (Cycle.isIn_iff.mp hΓ₁ hz).1)
      (fun z hz ↦ (Cycle.isIn_iff.mp hΓ₂ hz).1)
  rw [rieszProjection_eq_of_isSpectralCycle h₁ hsc₁,
    rieszProjection_eq_of_isSpectralCycle h₂ hsc₂, rieszProjection_def, rieszProjection_def]
  have hmul := rieszIntegral_mul_rieszIntegral_of_disjoint hG₁ hG₂ (differentiableOn_const 1)
    (differentiableOn_const 1) (Cycle.isIn_iff.mpr fun z hz ↦ (Cycle.isIn_iff.mp hΓ₁ hz).1)
    (Cycle.isIn_iff.mpr fun z hz ↦ (Cycle.isIn_iff.mp hΓ₂ hz).1)
    hsc₁.isIn_resolventSet hsc₂.isIn_resolventSet hn₁ hn₂ htr_disj
    (fun w hw ↦ Cycle.isNullHomologous_iff.mp hn₁ w
      (disjoint_right.mp hGdisj (Cycle.isIn_iff.mp hΓ₂ hw).1))
    0
    (fun z hz ↦ Cycle.isNullHomologous_iff.mp hn₂ z
      (disjoint_left.mp hGdisj (Cycle.isIn_iff.mp hΓ₁ hz).1))
  simpa using hmul

/-- **Additivity of Riesz projections over a disjoint union of spectral components.** -/
theorem rieszProjection_union {A : E →ₗ.[ℂ] E} {W₁ W₂ : Set ℂ} {C C₁ C₂ : Cycle}
    (hC : A.IsSpectralCycle (W₁ ∪ W₂) C)
    (h₁ : A.IsSpectralCycle W₁ C₁) (h₂ : A.IsSpectralCycle W₂ C₂) (hdisj : Disjoint W₁ W₂) :
    A.rieszProjection C = A.rieszProjection C₁ + A.rieszProjection C₂ := by
  rw [rieszProjection_eq_of_isSpectralCycle hC (h₁.add h₂ hdisj), rieszProjection_add_cycle]

end SpectralCycle

end LinearPMap

end
