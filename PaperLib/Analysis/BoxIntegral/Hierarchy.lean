module

public import Mathlib.NumberTheory.Real.Irrational
public import TauCeti.Analysis.BoxIntegral.Examples.GaugeFTC

import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Positivity Equivalence, McShane–Lebesgue Characterization, and the Box Integration Hierarchy

This module develops the order, absolute-integrability, and strict-separation structure of the
multidimensional gauge integration lattice `BoxIntegral.IntegrationParams` (containing Riemann,
McShane, Henstock–Kurzweil, and generalized Perron `GP` integration):

1. **Positivity equivalence and Banach-valued absolute integrability**: for any locally finite
   measure `μ` on `ι → ℝ`, any box `I`, and any non-Riemann regime `l` (`l.bRiemann = false`),
   a `μ|_I`-almost everywhere measurable function `f : (ι → ℝ) → ℝ` that is nonnegative on
   `Box.Icc I` has `l`-box integral `Y` if and only if `IntegrableOn f I μ` and
   `∫ x in I, f x ∂μ = Y`. Consequently, Lebesgue, McShane, Henstock–Kurzweil, and `GP`
   integrability coincide for nonnegative measurable integrands, and any `μ|_I`-almost everywhere
   strongly measurable Banach-valued integrand whose norm is box-integrable is Bochner integrable
   and McShane integrable with the Bochner norm bound.
2. **Lipschitz postcomposition on McShane integrals and McShane–Lebesgue equivalence**: for any
   global nonnegative scalar box-additive volume `v` (`∀ J, 0 ≤ v J`) and any Banach space `F`,
   postcomposing a McShane-integrable real function with a `K`-Lipschitz map `Φ : ℝ → F` preserves
   McShane integrability without any measurability hypothesis, via a two-tag switching argument on
   common prepartition refinements. Specializing `Φ` yields McShane closure under `|·|`, `max`,
   and `min`, and implies that a `μ|_I`-almost everywhere measurable real function is McShane
   integrable if and only if it is Lebesgue integrable.
3. **Darboux–Riemann boundedness and strict separation of integration regimes**: every function
   into a normed space that is Riemann integrable with respect to Lebesgue volume on `I` is norm
   bounded on `Box.Icc I` (without requiring completeness of the target space). On the unit
   interval box `TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one`, Dirichlet's rational indicator
   `dirichletBoxFun` separates McShane from Riemann integrability, while the conditional derivative
   `oscillatoryDerivBoxFun` of $t \mapsto t^2 \sin(t^{-2})$ separates Henstock–Kurzweil (and `GP`)
   from both McShane and Riemann integrability.

## Main declarations

- `BoxIntegral.hasIntegral_iff_integrableOn_of_nonneg`,
  `BoxIntegral.integrable_iff_integrableOn_of_nonneg`,
  `BoxIntegral.integral_eq_setIntegral_of_nonneg`,
  `BoxIntegral.integrable_nonneg_tfae`: equivalence between non-Riemann gauge integrability and
  Lebesgue integrability for nonnegative `μ|_I`-almost everywhere measurable functions.
- `BoxIntegral.integrableOn_of_integrable_norm`,
  `BoxIntegral.hasIntegral_mcShane_of_integrable_norm`,
  `BoxIntegral.hasIntegral_of_integrable_norm`,
  `BoxIntegral.norm_integral_le_integral_norm_of_integrable_norm`: Banach-valued Bochner and
  McShane integrability from box integrability of the pointwise norm.
- `LipschitzWith.integrable_mcShane_comp`, `BoxIntegral.Integrable.abs_mcShane`,
  `BoxIntegral.Integrable.max_mcShane`, `BoxIntegral.Integrable.min_mcShane`: measurability-free
  Lipschitz and lattice closure of McShane integrability over nonnegative box-additive volumes.
- `BoxIntegral.integrable_mcShane_iff_integrableOn`,
  `BoxIntegral.hasIntegral_mcShane_iff_integrableOn`,
  `BoxIntegral.integral_mcShane_eq_setIntegral`: the McShane–Lebesgue equivalence theorem.
- `BoxIntegral.Integrable.bddAbove_norm_Icc_of_riemann`,
  `BoxIntegral.Integrable.isBounded_image_Icc_of_riemann`: Darboux–Riemann norm boundedness on
  closed boxes.
- `BoxIntegral.dirichletBoxFun`, `BoxIntegral.hasIntegral_mcShane_dirichletBoxFun`,
  `BoxIntegral.not_integrable_riemann_dirichletBoxFun`: McShane-integrable, non-Riemann-integrable
  rational indicator witness on `(0, 1]`.
- `BoxIntegral.oscillatoryDerivBoxFun`,
  `BoxIntegral.hasIntegral_henstock_oscillatoryDerivBoxFun`,
  `BoxIntegral.not_integrable_mcShane_oscillatoryDerivBoxFun`,
  `BoxIntegral.not_bddAbove_norm_oscillatoryDerivBoxFun`,
  `BoxIntegral.not_integrable_riemann_oscillatoryDerivBoxFun`: unbounded Henstock–Kurzweil
  integrable, non-McShane-integrable, non-Riemann-integrable derivative witness on `(0, 1]`.

## References

* Yuri N. Berdinsky, *Henstock--Kurzweil Gauge Integral in the Non--Gaussian Regime: A
  Machine--Verified Construction*, arXiv:2609.10793 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set Filter Metric Finset
open scoped NNReal ENNReal Topology BoxIntegral

namespace BoxIntegral

/-! ### Positivity equivalence and Banach-valued absolute integrability -/

section Positivity

variable {ι : Type*} [Fintype ι]

/-- For a non-Riemann integration regime `l` (`l.bRiemann = false`), a `μ|_I`-almost everywhere
measurable real-valued function `f` that is nonnegative on `Box.Icc I` has `l`-box integral `Y`
on `I` with respect to `μ` if and only if `f` is Lebesgue integrable on `I` with
`∫ x in I, f x ∂μ = Y`. -/
theorem hasIntegral_iff_integrableOn_of_nonneg {l : IntegrationParams} (hl : l.bRiemann = false)
    {I : Box ι} {f : (ι → ℝ) → ℝ} {μ : Measure (ι → ℝ)} [IsLocallyFiniteMeasure μ]
    (hmeas : AEMeasurable f (μ.restrict I)) (hf0 : ∀ x ∈ Box.Icc I, 0 ≤ f x) {Y : ℝ} :
    HasIntegral I l f μ.toBoxAdditive.toSMul Y ↔ IntegrableOn f I μ ∧ ∫ x in I, f x ∂μ = Y := by
  constructor
  · intro hf
    have hI_fin : Fact (μ I < ∞) := ⟨I.measure_coe_lt_top μ⟩
    let fN : ℕ → (ι → ℝ) → ℝ := fun N x ↦ min (f x) N
    have hfN_meas (N : ℕ) : AEMeasurable (fN N) (μ.restrict I) :=
      hmeas.min aemeasurable_const
    have hfN_int (N : ℕ) : IntegrableOn (fN N) I μ := by
      refine Integrable.of_bound (hfN_meas N).aestronglyMeasurable N ?_
      filter_upwards [ae_restrict_mem I.measurableSet_coe] with x hx
      have hx0 : 0 ≤ f x := hf0 x (I.coe_subset_Icc hx)
      have hN0 : 0 ≤ fN N x := le_min hx0 (Nat.cast_nonneg N)
      rw [Real.norm_of_nonneg hN0]
      exact min_le_right (f x) N
    have hfN_le (N : ℕ) : ∫ x in I, fN N x ∂μ ≤ Y := by
      have hsub : HasIntegral I l (f - fN N) μ.toBoxAdditive.toSMul
          (Y - ∫ x in I, fN N x ∂μ) := hf.sub ((hfN_int N).hasBoxIntegral l hl)
      have hsub0 : ∀ x ∈ Box.Icc I, 0 ≤ (f - fN N) x := fun x _ ↦
        sub_nonneg.mpr (min_le_left (f x) N)
      have hnonneg : 0 ≤ Y - ∫ x in I, fN N x ∂μ := by
        rw [← hsub.integral_eq]
        exact integral_nonneg hsub0 μ
      linarith
    have hlintN (N : ℕ) :
        ∫⁻ x in I, ENNReal.ofReal (fN N x) ∂μ ≤ ENNReal.ofReal Y := by
      have hfN_nn : 0 ≤ᵐ[μ.restrict I] fN N := by
        filter_upwards [ae_restrict_mem I.measurableSet_coe] with x hx
        exact le_min (hf0 x (I.coe_subset_Icc hx)) (Nat.cast_nonneg N)
      rw [← ofReal_integral_eq_lintegral_ofReal (hfN_int N) hfN_nn]
      exact ENNReal.ofReal_le_ofReal (hfN_le N)
    have hmono : ∀ᵐ x ∂μ.restrict I, Monotone fun N : ℕ ↦ ENNReal.ofReal (fN N x) :=
      Eventually.of_forall fun x i j hij ↦
        ENNReal.ofReal_le_ofReal (min_le_min_left (f x) (Nat.cast_le.mpr hij))
    have hsup (x : ι → ℝ) : (⨆ N : ℕ, ENNReal.ofReal (fN N x)) = ENNReal.ofReal (f x) := by
      refine le_antisymm (iSup_le fun N ↦ ENNReal.ofReal_le_ofReal (min_le_left (f x) N)) ?_
      obtain ⟨N, hN⟩ := exists_nat_ge (f x)
      calc
        ENNReal.ofReal (f x) = ENNReal.ofReal (fN N x) := by
          simp only [fN, min_eq_left hN]
        _ ≤ ⨆ M : ℕ, ENNReal.ofReal (fN M x) :=
          le_iSup (fun M : ℕ ↦ ENNReal.ofReal (fN M x)) N
    have hlint : ∫⁻ x in I, ‖f x‖ₑ ∂μ < ∞ := by
      have hen : ∀ᵐ x ∂μ.restrict I, ‖f x‖ₑ = ENNReal.ofReal (f x) := by
        filter_upwards [ae_restrict_mem I.measurableSet_coe] with x hx
        exact Real.eNorm_eq_ofReal (hf0 x (I.coe_subset_Icc hx))
      rw [lintegral_congr_ae hen]
      simp_rw [← hsup]
      rw [lintegral_iSup' (fun N ↦ (hfN_meas N).ennreal_ofReal) hmono]
      exact (iSup_le hlintN).trans_lt ENNReal.ofReal_lt_top
    have hfI : IntegrableOn f I μ := ⟨hmeas.aestronglyMeasurable, hlint⟩
    exact ⟨hfI, (hfI.hasBoxIntegral l hl).unique hf⟩
  · rintro ⟨hfI, rfl⟩
    exact hfI.hasBoxIntegral l hl

/-- For a non-Riemann integration regime `l`, a `μ|_I`-almost everywhere measurable function `f`
that is nonnegative on `Box.Icc I` is `l`-box integrable on `I` with respect to `μ` if and only
if it is Lebesgue integrable on `I`. -/
theorem integrable_iff_integrableOn_of_nonneg {l : IntegrationParams} (hl : l.bRiemann = false)
    {I : Box ι} {f : (ι → ℝ) → ℝ} {μ : Measure (ι → ℝ)} [IsLocallyFiniteMeasure μ]
    (hmeas : AEMeasurable f (μ.restrict I)) (hf0 : ∀ x ∈ Box.Icc I, 0 ≤ f x) :
    Integrable I l f μ.toBoxAdditive.toSMul ↔ IntegrableOn f I μ :=
  ⟨fun ⟨_, hY⟩ ↦ ((hasIntegral_iff_integrableOn_of_nonneg hl hmeas hf0).mp hY).1,
    fun hfI ↦ ⟨_, hfI.hasBoxIntegral l hl⟩⟩

/-- When a nonnegative `μ|_I`-almost everywhere measurable function `f` is `l`-box integrable on
`I` under a non-Riemann regime `l`, its `l`-box integral equals its Lebesgue integral on `I`. -/
theorem integral_eq_setIntegral_of_nonneg {l : IntegrationParams} (hl : l.bRiemann = false)
    {I : Box ι} {f : (ι → ℝ) → ℝ} {μ : Measure (ι → ℝ)} [IsLocallyFiniteMeasure μ]
    (hmeas : AEMeasurable f (μ.restrict I)) (hf0 : ∀ x ∈ Box.Icc I, 0 ≤ f x)
    (hf : Integrable I l f μ.toBoxAdditive.toSMul) :
    integral I l f μ.toBoxAdditive.toSMul = ∫ x in I, f x ∂μ :=
  (((integrable_iff_integrableOn_of_nonneg hl hmeas hf0).mp hf).hasBoxIntegral l hl).integral_eq

/-- For a `μ|_I`-almost everywhere measurable function `f : (ι → ℝ) → ℝ` that is nonnegative on
`Box.Icc I`, Lebesgue integrability, McShane integrability, Henstock–Kurzweil integrability, and
generalized Perron (`GP`) integrability on `I` with respect to `μ` are all equivalent. -/
theorem integrable_nonneg_tfae {I : Box ι} {f : (ι → ℝ) → ℝ}
    {μ : Measure (ι → ℝ)} [IsLocallyFiniteMeasure μ]
    (hmeas : AEMeasurable f (μ.restrict I)) (hf0 : ∀ x ∈ Box.Icc I, 0 ≤ f x) :
    List.TFAE [IntegrableOn f I μ,
      Integrable I IntegrationParams.McShane f μ.toBoxAdditive.toSMul,
      Integrable I IntegrationParams.Henstock f μ.toBoxAdditive.toSMul,
      Integrable I IntegrationParams.GP f μ.toBoxAdditive.toSMul] := by
  tfae_have 1 → 2 := fun h ↦ ⟨_, h.hasBoxIntegral IntegrationParams.McShane rfl⟩
  tfae_have 2 → 3 := fun h ↦ h.mono IntegrationParams.henstock_le_mcShane
  tfae_have 3 → 4 := fun h ↦ h.mono IntegrationParams.gp_le
  tfae_have 4 → 1 :=
    (integrable_iff_integrableOn_of_nonneg (l := IntegrationParams.GP) rfl hmeas hf0).mp
  tfae_finish

end Positivity

section NormIntegrability

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

/-- If `g : (ι → ℝ) → E` is `μ|_I`-almost everywhere strongly measurable and `x ↦ ‖g x‖` is
`l`-box integrable on `I` with respect to `μ` (for any integration regime `l`, including weak
regimes such as `GP`), then `g` is Bochner integrable on `I` with respect to `μ`. -/
theorem integrableOn_of_integrable_norm {l : IntegrationParams} {I : Box ι} {g : (ι → ℝ) → E}
    {μ : Measure (ι → ℝ)} [IsLocallyFiniteMeasure μ]
    (hg : AEStronglyMeasurable g (μ.restrict I))
    (hnorm : Integrable I l (fun x ↦ ‖g x‖) μ.toBoxAdditive.toSMul) :
    IntegrableOn g I μ := by
  have hGP : Integrable I IntegrationParams.GP (fun x ↦ ‖g x‖) μ.toBoxAdditive.toSMul :=
    hnorm.mono IntegrationParams.gp_le
  have hnormI : IntegrableOn (fun x ↦ ‖g x‖) I μ :=
    (integrable_iff_integrableOn_of_nonneg (l := IntegrationParams.GP) rfl
      hg.norm.aemeasurable fun x _ ↦ norm_nonneg (g x)).mp hGP
  exact (integrable_norm_iff hg).mp hnormI

section Banach

variable [NormedSpace ℝ E] [CompleteSpace E]

/-- If `g` takes values in a real Banach space `E`, is `μ|_I`-almost everywhere strongly
measurable, and has `l₂`-box integrable norm on `I` for some integration regime `l₂`, then `g`
has `l₁`-box integral `∫ x in I, g x ∂μ` on `I` for every non-Riemann regime `l₁`. -/
theorem hasIntegral_of_integrable_norm {l₁ l₂ : IntegrationParams} (hl₁ : l₁.bRiemann = false)
    {I : Box ι} {g : (ι → ℝ) → E} {μ : Measure (ι → ℝ)} [IsLocallyFiniteMeasure μ]
    (hg : AEStronglyMeasurable g (μ.restrict I))
    (hnorm : Integrable I l₂ (fun x ↦ ‖g x‖) μ.toBoxAdditive.toSMul) :
    HasIntegral I l₁ g μ.toBoxAdditive.toSMul (∫ x in I, g x ∂μ) :=
  (integrableOn_of_integrable_norm hg hnorm).hasBoxIntegral l₁ hl₁

/-- If `g` takes values in a real Banach space `E`, is `μ|_I`-almost everywhere strongly
measurable, and has `l`-box integrable norm on `I` for any integration regime `l`, then `g` has
McShane box integral `∫ x in I, g x ∂μ` on `I`. -/
theorem hasIntegral_mcShane_of_integrable_norm {l : IntegrationParams} {I : Box ι}
    {g : (ι → ℝ) → E} {μ : Measure (ι → ℝ)} [IsLocallyFiniteMeasure μ]
    (hg : AEStronglyMeasurable g (μ.restrict I))
    (hnorm : Integrable I l (fun x ↦ ‖g x‖) μ.toBoxAdditive.toSMul) :
    HasIntegral I IntegrationParams.McShane g μ.toBoxAdditive.toSMul (∫ x in I, g x ∂μ) :=
  hasIntegral_of_integrable_norm rfl hg hnorm

/-- Under the Banach-valued norm-integrability hypothesis, the norm of the `l₁`-box integral of
`g` (for any non-Riemann regime `l₁`, including McShane) is bounded above by the `l₂`-box
integral of `x ↦ ‖g x‖`. -/
theorem norm_integral_le_integral_norm_of_integrable_norm {l₁ l₂ : IntegrationParams}
    (hl₁ : l₁.bRiemann = false) {I : Box ι} {g : (ι → ℝ) → E}
    {μ : Measure (ι → ℝ)} [IsLocallyFiniteMeasure μ]
    (hg : AEStronglyMeasurable g (μ.restrict I))
    (hnorm : Integrable I l₂ (fun x ↦ ‖g x‖) μ.toBoxAdditive.toSMul) :
    ‖integral I l₁ g μ.toBoxAdditive.toSMul‖ ≤
      integral I l₂ (fun x ↦ ‖g x‖) μ.toBoxAdditive.toSMul := by
  have hgI : IntegrableOn g I μ := integrableOn_of_integrable_norm hg hnorm
  have hgnormI : IntegrableOn (fun x ↦ ‖g x‖) I μ := hgI.norm
  have h1 : integral I l₁ g μ.toBoxAdditive.toSMul = ∫ x in I, g x ∂μ :=
    (hgI.hasBoxIntegral l₁ hl₁).integral_eq
  have h2 : integral I l₂ (fun x ↦ ‖g x‖) μ.toBoxAdditive.toSMul = ∫ x in I, ‖g x‖ ∂μ :=
    (hnorm.hasIntegral.mono IntegrationParams.gp_le).unique
      (hgnormI.hasBoxIntegral IntegrationParams.GP rfl)
  rw [h1, h2]
  exact MeasureTheory.norm_integral_le_integral_norm g

end Banach

end NormIntegrability

/-! ### Lipschitz postcomposition on McShane integrals and McShane–Lebesgue equivalence -/

section McShaneLipschitz

variable {ι F : Type*} [Fintype ι]

/-- Any tag assignment on a common refinement `π₁.toPrepartition ⊓ π₂.toPrepartition` that picks
between the inherited tags of `π₁` and `π₂` on each subbox forms a valid McShane prepartition
subordinate to the same gauge `r`. -/
private lemma mcShane_memBaseSet_of_tag_or {I : Box ι} {r : (ι → ℝ) → Ioi (0 : ℝ)}
    {π₁ π₂ : TaggedPrepartition I} (h₁ : π₁.IsSubordinate r) (h₂ : π₂.IsSubordinate r)
    {t : Box ι → (ι → ℝ)} (ht_mem : ∀ B, t B ∈ Box.Icc I)
    (ht_or : ∀ B ∈ π₁.toPrepartition ⊓ π₂.toPrepartition,
      t B = (π₁.infPrepartition π₂.toPrepartition).tag B ∨
        t B = (π₂.infPrepartition π₁.toPrepartition).tag B) :
    IntegrationParams.McShane.MemBaseSet I 0 r
      ⟨π₁.toPrepartition ⊓ π₂.toPrepartition, t, ht_mem⟩ where
  isSubordinate B hB := by
    dsimp only
    rcases ht_or B hB with hEq | hEq
    · rw [hEq]
      exact h₁.infPrepartition π₂.toPrepartition B hB
    · rw [hEq]
      exact h₂.infPrepartition π₁.toPrepartition B
        (TaggedPrepartition.mem_infPrepartition_comm.mp hB)
  isHenstock h := Bool.noConfusion h
  distortion_le h := Bool.noConfusion h
  exists_compl h := Bool.noConfusion h

/-- Postcomposing a McShane-integrable real-valued function `f : (ι → ℝ) → ℝ` with any
`K`-Lipschitz map `Φ : ℝ → F` into a real Banach space `F` preserves McShane integrability with
respect to any nonnegative global scalar box-additive volume `v`, without any measurability
assumption on `f`. -/
theorem _root_.LipschitzWith.integrable_mcShane_comp [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {I : Box ι} {v : ι →ᵇᵃ ℝ} {K : ℝ≥0} {Φ : ℝ → F}
    (hΦ : LipschitzWith K Φ) {f : (ι → ℝ) → ℝ}
    (hf : Integrable I IntegrationParams.McShane f v.toSMul) (hv : ∀ J, 0 ≤ v J) :
    Integrable I IntegrationParams.McShane (fun x ↦ Φ (f x)) v.toSMul := by
  classical
  refine integrable_iff_cauchy_basis.mpr fun ε hε ↦ ?_
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := add_pos_of_nonneg_of_pos K.coe_nonneg zero_lt_one
  set δ : ℝ := ε / ((K : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε hK1
  obtain ⟨r₀, _, hr₀⟩ := integrable_iff_cauchy_basis.mp hf δ hδ
  refine ⟨fun _ ↦ r₀ 0,
    fun _ ↦ IntegrationParams.rCond_of_bRiemann_eq_false _ rfl,
    fun c₁ c₂ π₁ π₂ h₁ h₁p h₂ h₂p ↦ ?_⟩
  let p : Prepartition I := π₁.toPrepartition ⊓ π₂.toPrepartition
  have hp : p.IsPartition := h₁p.inf h₂p
  let t₁ : Box ι → (ι → ℝ) := (π₁.infPrepartition π₂.toPrepartition).tag
  let t₂ : Box ι → (ι → ℝ) := (π₂.infPrepartition π₁.toPrepartition).tag
  let tMax : Box ι → (ι → ℝ) := fun B ↦ if f (t₂ B) ≤ f (t₁ B) then t₁ B else t₂ B
  let tMin : Box ι → (ι → ℝ) := fun B ↦ if f (t₂ B) ≤ f (t₁ B) then t₂ B else t₁ B
  have htMax_mem (B : Box ι) : tMax B ∈ Box.Icc I := by
    dsimp only [tMax]
    split_ifs
    · exact (π₁.infPrepartition π₂.toPrepartition).tag_mem_Icc B
    · exact (π₂.infPrepartition π₁.toPrepartition).tag_mem_Icc B
  have htMin_mem (B : Box ι) : tMin B ∈ Box.Icc I := by
    dsimp only [tMin]
    split_ifs
    · exact (π₂.infPrepartition π₁.toPrepartition).tag_mem_Icc B
    · exact (π₁.infPrepartition π₂.toPrepartition).tag_mem_Icc B
  let σMax : TaggedPrepartition I := ⟨p, tMax, htMax_mem⟩
  let σMin : TaggedPrepartition I := ⟨p, tMin, htMin_mem⟩
  have hσMax : IntegrationParams.McShane.MemBaseSet I 0 (r₀ 0) σMax :=
    mcShane_memBaseSet_of_tag_or h₁.isSubordinate h₂.isSubordinate htMax_mem fun B _ ↦ by
      dsimp only [tMax]; split_ifs <;> simp [t₁, t₂]
  have hσMin : IntegrationParams.McShane.MemBaseSet I 0 (r₀ 0) σMin :=
    mcShane_memBaseSet_of_tag_or h₁.isSubordinate h₂.isSubordinate htMin_mem fun B _ ↦ by
      dsimp only [tMin]; split_ifs <;> simp [t₁, t₂]
  have hSwitch (B : Box ι) : f (tMax B) - f (tMin B) = |f (t₁ B) - f (t₂ B)| := by
    dsimp only [tMax, tMin]
    split_ifs with hle
    · exact (abs_of_nonneg (sub_nonneg.mpr hle)).symm
    · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hle)), neg_sub]
  have hSumAbs : ∑ B ∈ p.boxes, v B * |f (t₁ B) - f (t₂ B)| ≤ δ := by
    have hDiff : ∑ B ∈ p.boxes, v B * |f (t₁ B) - f (t₂ B)| =
        integralSum f v.toSMul σMax - integralSum f v.toSMul σMin := by
      simp only [integralSum, σMax, σMin, BoxAdditiveMap.toSMul_apply, smul_eq_mul,
        ← Finset.sum_sub_distrib, ← mul_sub, hSwitch]
    rw [hDiff]
    exact (le_abs_self _).trans (by
      simpa only [Real.dist_eq] using hr₀ 0 0 σMax σMin hσMax hp hσMin hp)
  rw [dist_eq_norm, integralSum_sub_partitions _ _ h₁p h₂p]
  calc
    ‖∑ B ∈ p.boxes, (v.toSMul B (Φ (f (t₁ B))) - v.toSMul B (Φ (f (t₂ B))))‖
      ≤ ∑ B ∈ p.boxes, ‖v.toSMul B (Φ (f (t₁ B))) - v.toSMul B (Φ (f (t₂ B)))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ B ∈ p.boxes, v B * ((K : ℝ) * |f (t₁ B) - f (t₂ B)|) := by
        refine Finset.sum_le_sum fun B _ ↦ ?_
        rw [BoxAdditiveMap.toSMul_apply, BoxAdditiveMap.toSMul_apply, ← smul_sub, norm_smul,
          Real.norm_of_nonneg (hv B)]
        refine mul_le_mul_of_nonneg_left ?_ (hv B)
        simpa only [dist_eq_norm, Real.norm_eq_abs] using hΦ.dist_le_mul (f (t₁ B)) (f (t₂ B))
    _ = (K : ℝ) * ∑ B ∈ p.boxes, v B * |f (t₁ B) - f (t₂ B)| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B _ ↦ by ring
    _ ≤ (K : ℝ) * δ := mul_le_mul_of_nonneg_left hSumAbs K.coe_nonneg
    _ ≤ ((K : ℝ) + 1) * δ := by
        gcongr
        linarith
    _ = ε := mul_div_cancel₀ ε hK1.ne'

/-- Pointwise absolute value preserves McShane integrability for real-valued functions over any
nonnegative scalar box-additive volume `v`, without measurability assumptions. -/
theorem Integrable.abs_mcShane {I : Box ι} {v : ι →ᵇᵃ ℝ} {f : (ι → ℝ) → ℝ}
    (hf : Integrable I IntegrationParams.McShane f v.toSMul) (hv : ∀ J, 0 ≤ v J) :
    Integrable I IntegrationParams.McShane (fun x ↦ |f x|) v.toSMul := by
  have hLip : LipschitzWith 1 (fun r : ℝ ↦ |r|) := by
    simpa only [Real.dist_eq, sub_zero] using LipschitzWith.dist_left (0 : ℝ)
  exact hLip.integrable_mcShane_comp hf hv

/-- Pointwise maximum preserves McShane integrability for real-valued functions over any
nonnegative scalar box-additive volume `v`, without measurability assumptions. -/
theorem Integrable.max_mcShane {I : Box ι} {v : ι →ᵇᵃ ℝ} {f g : (ι → ℝ) → ℝ}
    (hf : Integrable I IntegrationParams.McShane f v.toSMul)
    (hg : Integrable I IntegrationParams.McShane g v.toSMul) (hv : ∀ J, 0 ≤ v J) :
    Integrable I IntegrationParams.McShane (fun x ↦ max (f x) (g x)) v.toSMul := by
  have hsum : Integrable I IntegrationParams.McShane
      ((2⁻¹ : ℝ) • ((f + g) + fun x ↦ |(f - g) x|)) v.toSMul :=
    ((hf.add hg).add ((hf.sub hg).abs_mcShane hv)).smul (2⁻¹ : ℝ)
  convert hsum using 1
  ext x
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  rcases le_total (f x) (g x) with hle | hge
  · rw [max_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hle)]
    ring
  · rw [max_eq_left hge, abs_of_nonneg (sub_nonneg.mpr hge)]
    ring

/-- Pointwise minimum preserves McShane integrability for real-valued functions over any
nonnegative scalar box-additive volume `v`, without measurability assumptions. -/
theorem Integrable.min_mcShane {I : Box ι} {v : ι →ᵇᵃ ℝ} {f g : (ι → ℝ) → ℝ}
    (hf : Integrable I IntegrationParams.McShane f v.toSMul)
    (hg : Integrable I IntegrationParams.McShane g v.toSMul) (hv : ∀ J, 0 ≤ v J) :
    Integrable I IntegrationParams.McShane (fun x ↦ min (f x) (g x)) v.toSMul := by
  have hneg : Integrable I IntegrationParams.McShane
      (fun x ↦ -max (-f x) (-g x)) v.toSMul :=
    (hf.neg.max_mcShane hg.neg hv).neg
  convert hneg using 1
  ext x
  rcases le_total (f x) (g x) with hle | hge
  · rw [min_eq_left hle, max_eq_left (neg_le_neg hle), neg_neg]
  · rw [min_eq_right hge, max_eq_right (neg_le_neg hge), neg_neg]

/-- **McShane–Lebesgue equivalence**: for a locally finite measure `μ` on `ι → ℝ` and a
`μ|_I`-almost everywhere measurable function `f : (ι → ℝ) → ℝ`, McShane integrability on `I`
with respect to `μ` is equivalent to Lebesgue integrability `IntegrableOn f I μ`. -/
theorem integrable_mcShane_iff_integrableOn {I : Box ι} {f : (ι → ℝ) → ℝ}
    {μ : Measure (ι → ℝ)} [IsLocallyFiniteMeasure μ]
    (hmeas : AEMeasurable f (μ.restrict I)) :
    Integrable I IntegrationParams.McShane f μ.toBoxAdditive.toSMul ↔ IntegrableOn f I μ := by
  refine ⟨fun hf ↦ ?_, fun hfI ↦ ⟨_, hfI.hasBoxIntegral IntegrationParams.McShane rfl⟩⟩
  have habs : Integrable I IntegrationParams.McShane (fun x ↦ ‖f x‖) μ.toBoxAdditive.toSMul := by
    simpa only [Real.norm_eq_abs] using hf.abs_mcShane fun _ ↦ measureReal_nonneg
  exact integrableOn_of_integrable_norm hmeas.aestronglyMeasurable habs

/-- For a locally finite measure `μ` and a `μ|_I`-almost everywhere measurable function
`f : (ι → ℝ) → ℝ`, `f` has McShane box integral `Y` on `I` if and only if `f` is Lebesgue
integrable on `I` and `∫ x in I, f x ∂μ = Y`. -/
theorem hasIntegral_mcShane_iff_integrableOn {I : Box ι} {f : (ι → ℝ) → ℝ}
    {μ : Measure (ι → ℝ)} [IsLocallyFiniteMeasure μ]
    (hmeas : AEMeasurable f (μ.restrict I)) {Y : ℝ} :
    HasIntegral I IntegrationParams.McShane f μ.toBoxAdditive.toSMul Y ↔
      IntegrableOn f I μ ∧ ∫ x in I, f x ∂μ = Y := by
  constructor
  · intro hf
    have hfI : IntegrableOn f I μ := (integrable_mcShane_iff_integrableOn hmeas).mp hf.integrable
    exact ⟨hfI, (hfI.hasBoxIntegral IntegrationParams.McShane rfl).unique hf⟩
  · rintro ⟨hfI, rfl⟩
    exact hfI.hasBoxIntegral IntegrationParams.McShane rfl

/-- When a `μ|_I`-almost everywhere measurable real-valued function `f` is McShane integrable on
`I` with respect to `μ`, its McShane box integral equals its Lebesgue integral
`∫ x in I, f x ∂μ`. -/
theorem integral_mcShane_eq_setIntegral {I : Box ι} {f : (ι → ℝ) → ℝ}
    {μ : Measure (ι → ℝ)} [IsLocallyFiniteMeasure μ]
    (hmeas : AEMeasurable f (μ.restrict I))
    (hf : Integrable I IntegrationParams.McShane f μ.toBoxAdditive.toSMul) :
    integral I IntegrationParams.McShane f μ.toBoxAdditive.toSMul = ∫ x in I, f x ∂μ :=
  (((integrable_mcShane_iff_integrableOn hmeas).mp hf).hasBoxIntegral
    IntegrationParams.McShane rfl).integral_eq

end McShaneLipschitz

/-! ### Darboux–Riemann boundedness and strict separation of integration regimes -/

section BoxClosure

/-- The topological closure of any rectangular box `J` in `ι → ℝ` is its closed box `Box.Icc J`. -/
private lemma closure_box_coe {ι : Type*} (J : Box ι) :
    closure (J : Set (ι → ℝ)) = Box.Icc J := by
  rw [J.coe_eq_pi, J.Icc_eq_pi, closure_pi_set]
  exact Set.pi_congr rfl fun i _ ↦ closure_Ioc (J.lower_ne_upper i)

/-- Every point of the closed box `Box.Icc I` belongs to `Box.Icc J` for at least one subbox
`J` of any finite partition `π` of `I`. -/
private lemma exists_mem_Icc_of_isPartition {ι : Type*} {I : Box ι} {π : TaggedPrepartition I}
    (hπ : π.IsPartition) {x : ι → ℝ} (hx : x ∈ Box.Icc I) :
    ∃ J ∈ π, x ∈ Box.Icc J := by
  have hcov : Box.Icc I = ⋃ J ∈ π.boxes, Box.Icc J := by
    calc
      Box.Icc I = closure (I : Set (ι → ℝ)) := (closure_box_coe I).symm
      _ = closure π.toPrepartition.iUnion := by rw [hπ.iUnion_eq]
      _ = closure (⋃ J ∈ π.boxes, (J : Set (ι → ℝ))) := rfl
      _ = ⋃ J ∈ π.boxes, closure (J : Set (ι → ℝ)) := π.boxes.closure_biUnion _
      _ = ⋃ J ∈ π.boxes, Box.Icc J :=
          Set.iUnion₂_congr fun J _ ↦ closure_box_coe J
  rw [hcov, Set.mem_iUnion₂] at hx
  rcases hx with ⟨J, hJ, hxJ⟩
  exact ⟨J, hJ, hxJ⟩

end BoxClosure

section RiemannBoundedness

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every rectangular box in `ι → ℝ` has strictly positive real Lebesgue volume. -/
private lemma volume_real_box_pos (J : Box ι) :
    0 < (volume : Measure (ι → ℝ)).real (J : Set (ι → ℝ)) := by
  rw [measureReal_def, J.volume_apply']
  exact Finset.prod_pos fun i _ ↦ sub_pos.mpr (J.lower_lt_upper i)

/-- Re-tagging any `(δ / 2)`-subordinate prepartition `π₀` of `I` with Henstock tags inside
`Box.Icc J` yields a Henstock prepartition subordinate to any constant gauge of radius `δ`. -/
private lemma riemann_memBaseSet_of_isHenstock {I : Box ι} {δ : ℝ} (hδ : 0 < δ)
    {r₀ : (ι → ℝ) → Ioi (0 : ℝ)} (hr₀ : ∀ x, (r₀ x : ℝ) = δ)
    {π₀ : TaggedPrepartition I}
    (hπ₀ : π₀.IsSubordinate (fun _ ↦ ⟨δ / 2, half_pos hδ⟩))
    {t' : Box ι → (ι → ℝ)} (ht'Mem : ∀ J, t' J ∈ Box.Icc I)
    (ht'Hen : ∀ J ∈ π₀, t' J ∈ Box.Icc J) :
    IntegrationParams.Riemann.MemBaseSet I 0 r₀ ⟨π₀.toPrepartition, t', ht'Mem⟩ where
  isSubordinate J hJ z hz := by
    dsimp only
    rw [Metric.mem_closedBall, hr₀]
    have hz0 : dist z (π₀.tag J) ≤ δ / 2 := Metric.mem_closedBall.mp (hπ₀ J hJ hz)
    have ht0 : dist (t' J) (π₀.tag J) ≤ δ / 2 :=
      Metric.mem_closedBall.mp (hπ₀ J hJ (ht'Hen J hJ))
    linarith [dist_triangle_right z (t' J) (π₀.tag J)]
  isHenstock _ J hJ := ht'Hen J hJ
  distortion_le h := Bool.noConfusion h
  exists_compl h := Bool.noConfusion h

/-- **Darboux–Riemann boundedness**: if `f : (ι → ℝ) → E` is Riemann integrable on a box `I` with
respect to Lebesgue volume (without requiring completeness of `E`), then `f` is norm bounded on
the closed box `Box.Icc I`. -/
theorem Integrable.bddAbove_norm_Icc_of_riemann {I : Box ι} {f : (ι → ℝ) → E}
    (hf : Integrable I IntegrationParams.Riemann f BoxAdditiveMap.volume) :
    ∃ C ≥ 0, ∀ x ∈ Box.Icc I, ‖f x‖ ≤ C := by
  classical
  obtain ⟨Y, hY⟩ := hf
  obtain ⟨r, hr_cond, hr⟩ := hasIntegral_iff.mp hY 1 zero_lt_one
  set δ : ℝ := (r 0 0 : ℝ)
  have hδ : 0 < δ := (r 0 0).property
  have hr₀_eq (x : ι → ℝ) : (r 0 x : ℝ) = δ := congr_arg Subtype.val (hr_cond 0 rfl x)
  obtain ⟨π₀, hπ₀_base, hπ₀p⟩ :=
    IntegrationParams.Riemann.exists_memBaseSet_isPartition I (le_refl I.distortion)
      (fun _ ↦ ⟨δ / 2, half_pos hδ⟩)
  have hπ₀_hen : π₀.IsHenstock := hπ₀_base.isHenstock rfl
  have hπ₀_mem : IntegrationParams.Riemann.MemBaseSet I 0 (r 0) π₀ :=
    riemann_memBaseSet_of_isHenstock hδ hr₀_eq hπ₀_base.isSubordinate π₀.tag_mem_Icc hπ₀_hen
  have hπ₀_dist : dist (integralSum f BoxAdditiveMap.volume π₀) Y ≤ 1 :=
    hr 0 π₀ hπ₀_mem hπ₀p
  let term (J : Box ι) : ℝ :=
    ‖f (π₀.tag J)‖ + 2 / (volume : Measure (ι → ℝ)).real (J : Set (ι → ℝ))
  have hterm_nonneg (J : Box ι) : 0 ≤ term J :=
    add_nonneg (norm_nonneg _) (div_nonneg zero_le_two (volume_real_box_pos J).le)
  refine ⟨∑ J ∈ π₀.boxes, term J, Finset.sum_nonneg fun J _ ↦ hterm_nonneg J, fun x hx ↦ ?_⟩
  obtain ⟨J₀, hJ₀, hxJ₀⟩ := exists_mem_Icc_of_isPartition hπ₀p hx
  let t_x : Box ι → (ι → ℝ) := fun J ↦ if J = J₀ then x else π₀.tag J
  have ht_x_mem (J : Box ι) : t_x J ∈ Box.Icc I := by
    dsimp only [t_x]
    split_ifs
    · exact hx
    · exact π₀.tag_mem_Icc J
  have ht_x_hen : ∀ J ∈ π₀, t_x J ∈ Box.Icc J := by
    intro J hJ
    dsimp only [t_x]
    split_ifs with hEq
    · exact hEq ▸ hxJ₀
    · exact hπ₀_hen J hJ
  let π_x : TaggedPrepartition I := ⟨π₀.toPrepartition, t_x, ht_x_mem⟩
  have hπ_x_mem : IntegrationParams.Riemann.MemBaseSet I 0 (r 0) π_x :=
    riemann_memBaseSet_of_isHenstock hδ hr₀_eq hπ₀_base.isSubordinate ht_x_mem ht_x_hen
  have hπ_x_dist : dist (integralSum f BoxAdditiveMap.volume π_x) Y ≤ 1 :=
    hr 0 π_x hπ_x_mem hπ₀p
  have hSumDiff : integralSum f BoxAdditiveMap.volume π_x -
      integralSum f BoxAdditiveMap.volume π₀ =
      (volume : Measure (ι → ℝ)).real (J₀ : Set (ι → ℝ)) • (f x - f (π₀.tag J₀)) := by
    simp only [integralSum, π_x, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single J₀]
    · simp only [t_x, ite_eq_left rfl, BoxAdditiveMap.volume, BoxAdditiveMap.toSMul_apply,
        Measure.toBoxAdditive_apply, ← smul_sub]
    · intro J _ hne
      simp only [t_x, ite_eq_right hne, sub_self]
    · intro hnotMem
      exact absurd hJ₀ hnotMem
  have hNormMul :
      (volume : Measure (ι → ℝ)).real (J₀ : Set (ι → ℝ)) * ‖f x - f (π₀.tag J₀)‖ ≤ 2 := by
    have hle2 : ‖integralSum f BoxAdditiveMap.volume π_x -
        integralSum f BoxAdditiveMap.volume π₀‖ ≤ 2 := by
      rw [← dist_eq_norm]
      linarith [dist_triangle_right (integralSum f BoxAdditiveMap.volume π_x)
        (integralSum f BoxAdditiveMap.volume π₀) Y]
    rw [hSumDiff, norm_smul, Real.norm_of_nonneg (volume_real_box_pos J₀).le] at hle2
    exact hle2
  have hDiffBound :
      ‖f x - f (π₀.tag J₀)‖ ≤ 2 / (volume : Measure (ι → ℝ)).real (J₀ : Set (ι → ℝ)) :=
    (le_div_iff₀' (volume_real_box_pos J₀)).mpr hNormMul
  have hx_term : ‖f x‖ ≤ term J₀ := by
    calc
      ‖f x‖ = ‖f (π₀.tag J₀) + (f x - f (π₀.tag J₀))‖ := by abel_nf
      _ ≤ ‖f (π₀.tag J₀)‖ + ‖f x - f (π₀.tag J₀)‖ := norm_add_le _ _
      _ ≤ term J₀ := add_le_add_right hDiffBound _
  exact hx_term.trans (Finset.single_le_sum (fun J _ ↦ hterm_nonneg J) hJ₀)

/-- If `f : (ι → ℝ) → E` is Riemann integrable on `I` with respect to Lebesgue volume, then its
image `f '' Box.Icc I` is bounded in `E`. -/
theorem Integrable.isBounded_image_Icc_of_riemann {I : Box ι} {f : (ι → ℝ) → E}
    (hf : Integrable I IntegrationParams.Riemann f BoxAdditiveMap.volume) :
    Bornology.IsBounded (f '' Box.Icc I) := by
  obtain ⟨C, _, hC⟩ := hf.bddAbove_norm_Icc_of_riemann
  rw [isBounded_iff_forall_norm_le]
  refine ⟨C, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  exact hC x hx

end RiemannBoundedness

section StrictSeparation

/-! #### Dirichlet's rational indicator on `Fin 1 → ℝ` -/

/-- Dirichlet's one-dimensional rational indicator on `Fin 1 → ℝ`, equal to `1` when the sole
coordinate `x 0` is rational and `0` when `x 0` is irrational. -/
def dirichletBoxFun : (Fin 1 → ℝ) → ℝ :=
  Set.indicator {x | ∃ q : ℚ, (q : ℝ) = x 0} 1

/-- Explicit indicator formula for `dirichletBoxFun`. -/
theorem dirichletBoxFun_def :
    dirichletBoxFun = Set.indicator {x | ∃ q : ℚ, (q : ℝ) = x 0} 1 :=
  (rfl)

/-- `dirichletBoxFun` evaluates to `1` at the constant rational point `fun _ ↦ (q : ℝ)`. -/
@[simp]
theorem dirichletBoxFun_ratCast (q : ℚ) :
    dirichletBoxFun (fun _ ↦ (q : ℝ)) = 1 := by
  rw [dirichletBoxFun_def]
  exact Set.indicator_of_mem (Set.mem_ofPred_eq.mpr ⟨q, rfl⟩) 1

/-- `dirichletBoxFun` evaluates to `1` whenever the sole coordinate `x 0` equals a rational `q`. -/
theorem dirichletBoxFun_apply_of_rat {x : Fin 1 → ℝ} {q : ℚ} (hq : (q : ℝ) = x 0) :
    dirichletBoxFun x = 1 := by
  rw [dirichletBoxFun_def]
  exact Set.indicator_of_mem (Set.mem_ofPred_eq.mpr ⟨q, hq⟩) 1

/-- `dirichletBoxFun` evaluates to `0` whenever the sole coordinate `x 0` is irrational. -/
theorem dirichletBoxFun_apply_of_irrational {x : Fin 1 → ℝ} (hx : Irrational (x 0)) :
    dirichletBoxFun x = 0 := by
  rw [dirichletBoxFun_def]
  exact Set.indicator_of_notMem (fun h ↦ hx (Set.mem_ofPred_eq.mp h)) 1

/-- `dirichletBoxFun x = 1` if and only if the coordinate `x 0` is rational. -/
@[simp, grind =]
theorem dirichletBoxFun_eq_one_iff {x : Fin 1 → ℝ} :
    dirichletBoxFun x = 1 ↔ ∃ q : ℚ, (q : ℝ) = x 0 := by
  by_cases h : ∃ q : ℚ, (q : ℝ) = x 0
  · obtain ⟨q, hq⟩ := h
    simp only [dirichletBoxFun_apply_of_rat hq, true_iff]
    exact ⟨q, hq⟩
  · have hirr : Irrational (x 0) := h
    rw [dirichletBoxFun_apply_of_irrational hirr]
    exact ⟨fun h01 ↦ absurd h01 zero_ne_one, fun h' ↦ absurd h' h⟩

/-- `dirichletBoxFun x = 0` if and only if the coordinate `x 0` is irrational. -/
@[simp, grind =]
theorem dirichletBoxFun_eq_zero_iff {x : Fin 1 → ℝ} :
    dirichletBoxFun x = 0 ↔ Irrational (x 0) := by
  by_cases h : ∃ q : ℚ, (q : ℝ) = x 0
  · obtain ⟨q, hq⟩ := h
    rw [dirichletBoxFun_apply_of_rat hq]
    exact ⟨fun h10 ↦ absurd h10 one_ne_zero, fun hirr ↦ absurd ⟨q, hq⟩ hirr⟩
  · have hirr : Irrational (x 0) := h
    rw [dirichletBoxFun_apply_of_irrational hirr]
    exact ⟨fun _ ↦ hirr, fun _ ↦ rfl⟩

/-- `dirichletBoxFun` takes nonnegative values everywhere on `Fin 1 → ℝ`. -/
theorem dirichletBoxFun_nonneg (x : Fin 1 → ℝ) : 0 ≤ dirichletBoxFun x := by
  rw [dirichletBoxFun_def]
  exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x

/-- `dirichletBoxFun` is bounded above by `1` everywhere on `Fin 1 → ℝ`. -/
theorem dirichletBoxFun_le_one (x : Fin 1 → ℝ) : dirichletBoxFun x ≤ 1 := by
  by_cases h : ∃ q : ℚ, (q : ℝ) = x 0
  · obtain ⟨q, hq⟩ := h
    rw [dirichletBoxFun_apply_of_rat hq]
  · rw [dirichletBoxFun_apply_of_irrational h]
    exact zero_le_one

/-- `dirichletBoxFun` is Borel measurable on `Fin 1 → ℝ`. -/
theorem measurable_dirichletBoxFun : Measurable dirichletBoxFun := by
  have hpre : {x : Fin 1 → ℝ | ∃ q : ℚ, (q : ℝ) = x 0} =
      (fun x : Fin 1 → ℝ ↦ x 0) ⁻¹' Set.range ((↑) : ℚ → ℝ) := rfl
  have hm : MeasurableSet {x : Fin 1 → ℝ | ∃ q : ℚ, (q : ℝ) = x 0} := by
    rw [hpre]
    exact (Set.countable_range ((↑) : ℚ → ℝ)).measurableSet.preimage (measurable_pi_apply 0)
  rw [dirichletBoxFun_def]
  exact measurable_const.indicator hm

/-- `dirichletBoxFun` vanishes almost everywhere with respect to Lebesgue measure on `Fin 1 → ℝ`. -/
theorem ae_eq_zero_dirichletBoxFun : dirichletBoxFun =ᵐ[volume] (0 : (Fin 1 → ℝ) → ℝ) := by
  have hnull : (volume : Measure ℝ) (Set.range ((↑) : ℚ → ℝ)) = 0 :=
    (Set.countable_range ((↑) : ℚ → ℝ)).measure_zero volume
  have h1d : Set.indicator (Set.range ((↑) : ℚ → ℝ)) (1 : ℝ → ℝ) =ᵐ[volume] (0 : ℝ → ℝ) := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun t ht ↦ ?_) hnull
    exact Set.indicator_apply_ne_zero.mp ht |>.1
  have hpres := MeasureTheory.volume_preserving_piUnique (fun _ : Fin 1 ↦ ℝ)
  exact hpres.quasiMeasurePreserving.ae_eq_comp h1d

/-- `dirichletBoxFun` is Lebesgue integrable on every one-dimensional box `I` in `Fin 1 → ℝ`. -/
theorem integrableOn_dirichletBoxFun (I : Box (Fin 1)) :
    IntegrableOn dirichletBoxFun I volume :=
  (MeasureTheory.integrable_zero _ _ _).congr
    (Filter.EventuallyEq.symm (ae_restrict_of_ae ae_eq_zero_dirichletBoxFun))

/-- For every non-Riemann integration regime `l`, `dirichletBoxFun` has `l`-box integral `0` on
every one-dimensional box `I` with respect to Lebesgue volume. -/
theorem hasIntegral_dirichletBoxFun_of_bRiemann_eq_false {l : IntegrationParams}
    (hl : l.bRiemann = false) (I : Box (Fin 1)) :
    HasIntegral I l dirichletBoxFun BoxAdditiveMap.volume 0 :=
  HasIntegral.of_aeEq_zero (ae_restrict_of_ae ae_eq_zero_dirichletBoxFun) hl

/-- Dirichlet's rational indicator has McShane box integral `0` on `(0, 1]`. -/
theorem hasIntegral_mcShane_dirichletBoxFun :
    HasIntegral (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one) IntegrationParams.McShane
      dirichletBoxFun BoxAdditiveMap.volume 0 :=
  hasIntegral_dirichletBoxFun_of_bRiemann_eq_false rfl _

/-- Dirichlet's rational indicator has Henstock–Kurzweil box integral `0` on `(0, 1]`. -/
theorem hasIntegral_henstock_dirichletBoxFun :
    HasIntegral (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one) IntegrationParams.Henstock
      dirichletBoxFun BoxAdditiveMap.volume 0 :=
  hasIntegral_dirichletBoxFun_of_bRiemann_eq_false rfl _

/-- Dirichlet's rational indicator has generalized Perron (`GP`) box integral `0` on `(0, 1]`. -/
theorem hasIntegral_gp_dirichletBoxFun :
    HasIntegral (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one) IntegrationParams.GP
      dirichletBoxFun BoxAdditiveMap.volume 0 :=
  hasIntegral_dirichletBoxFun_of_bRiemann_eq_false rfl _

/-- Dirichlet's rational indicator is **not** Riemann integrable on the unit interval box
`(0, 1]`, separating McShane integrability strictly from Riemann integrability. -/
theorem not_integrable_riemann_dirichletBoxFun :
    ¬ Integrable (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one) IntegrationParams.Riemann
        dirichletBoxFun BoxAdditiveMap.volume := by
  classical
  let I₁ := TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one
  rintro ⟨Y, hY⟩
  obtain ⟨r, hr_cond, hr⟩ := hasIntegral_iff.mp hY (1 / 4) (by norm_num)
  set δ : ℝ := (r 0 0 : ℝ)
  have hδ : 0 < δ := (r 0 0).property
  have hr₀_eq (x : Fin 1 → ℝ) : (r 0 x : ℝ) = δ := congr_arg Subtype.val (hr_cond 0 rfl x)
  obtain ⟨π₀, hπ₀_base, hπ₀p⟩ :=
    IntegrationParams.Riemann.exists_memBaseSet_isPartition I₁ (le_refl I₁.distortion)
      (fun _ ↦ ⟨δ / 2, half_pos hδ⟩)
  have hRat (J : Box (Fin 1)) : ∃ q : ℚ, J.lower 0 < (q : ℝ) ∧ (q : ℝ) < J.upper 0 :=
    exists_rat_btwn (J.lower_lt_upper 0)
  choose qJ hqJ_lo hqJ_hi using hRat
  have hIrr (J : Box (Fin 1)) :
      ∃ z : ℝ, Irrational z ∧ J.lower 0 < z ∧ z < J.upper 0 :=
    exists_irrational_btwn (J.lower_lt_upper 0)
  choose zJ hzJ_irr hzJ_lo hzJ_hi using hIrr
  have hqJ_Icc (J : Box (Fin 1)) : (fun _ : Fin 1 ↦ (qJ J : ℝ)) ∈ Box.Icc J :=
    ⟨fun i ↦ Fin.eq_zero i ▸ (hqJ_lo J).le, fun i ↦ Fin.eq_zero i ▸ (hqJ_hi J).le⟩
  have hzJ_Icc (J : Box (Fin 1)) : (fun _ : Fin 1 ↦ zJ J) ∈ Box.Icc J :=
    ⟨fun i ↦ Fin.eq_zero i ▸ (hzJ_lo J).le, fun i ↦ Fin.eq_zero i ▸ (hzJ_hi J).le⟩
  let tRat : Box (Fin 1) → (Fin 1 → ℝ) :=
    fun J ↦ if J ∈ π₀ then fun _ ↦ (qJ J : ℝ) else I₁.upper
  let tIrr : Box (Fin 1) → (Fin 1 → ℝ) :=
    fun J ↦ if J ∈ π₀ then fun _ ↦ zJ J else I₁.upper
  have htRat_mem (J : Box (Fin 1)) : tRat J ∈ Box.Icc I₁ := by
    dsimp only [tRat]
    split_ifs with hJ
    · exact Box.le_iff_Icc.mp (π₀.le_of_mem' J hJ) (hqJ_Icc J)
    · exact I₁.upper_mem_Icc
  have htIrr_mem (J : Box (Fin 1)) : tIrr J ∈ Box.Icc I₁ := by
    dsimp only [tIrr]
    split_ifs with hJ
    · exact Box.le_iff_Icc.mp (π₀.le_of_mem' J hJ) (hzJ_Icc J)
    · exact I₁.upper_mem_Icc
  have htRat_hen : ∀ J ∈ π₀, tRat J ∈ Box.Icc J := fun J hJ ↦ by
    simp only [tRat, ite_eq_left hJ]; exact hqJ_Icc J
  have htIrr_hen : ∀ J ∈ π₀, tIrr J ∈ Box.Icc J := fun J hJ ↦ by
    simp only [tIrr, ite_eq_left hJ]; exact hzJ_Icc J
  let πRat : TaggedPrepartition I₁ := ⟨π₀.toPrepartition, tRat, htRat_mem⟩
  let πIrr : TaggedPrepartition I₁ := ⟨π₀.toPrepartition, tIrr, htIrr_mem⟩
  have hBaseRat : IntegrationParams.Riemann.MemBaseSet I₁ 0 (r 0) πRat :=
    riemann_memBaseSet_of_isHenstock hδ hr₀_eq hπ₀_base.isSubordinate htRat_mem htRat_hen
  have hBaseIrr : IntegrationParams.Riemann.MemBaseSet I₁ 0 (r 0) πIrr :=
    riemann_memBaseSet_of_isHenstock hδ hr₀_eq hπ₀_base.isSubordinate htIrr_mem htIrr_hen
  have hSumRat : integralSum dirichletBoxFun BoxAdditiveMap.volume πRat = 1 := by
    calc
      integralSum dirichletBoxFun BoxAdditiveMap.volume πRat
        = ∑ J ∈ π₀.boxes, (volume : Measure (Fin 1 → ℝ)).real (J : Set (Fin 1 → ℝ)) := by
            refine Finset.sum_congr rfl fun J hJ ↦ ?_
            have hmem : J ∈ π₀ := hJ
            simp only [πRat, tRat, ite_eq_left hmem, dirichletBoxFun_ratCast, BoxAdditiveMap.volume,
              BoxAdditiveMap.toSMul_apply, Measure.toBoxAdditive_apply, smul_eq_mul, mul_one]
      _ = (volume : Measure (Fin 1 → ℝ)).real π₀.toPrepartition.iUnion :=
            (π₀.toPrepartition.measure_iUnion_toReal volume).symm
      _ = (volume : Measure (Fin 1 → ℝ)).real (I₁ : Set (Fin 1 → ℝ)) := by rw [hπ₀p.iUnion_eq]
      _ = 1 := by
            rw [measureReal_def, I₁.volume_apply', Fin.prod_univ_one]
            simp only [I₁, TauCeti.BoxIntegral.intervalBox_upper,
              TauCeti.BoxIntegral.intervalBox_lower, sub_zero]
  have hSumIrr : integralSum dirichletBoxFun BoxAdditiveMap.volume πIrr = 0 := by
    refine Finset.sum_eq_zero fun J hJ ↦ ?_
    have hmem : J ∈ π₀ := hJ
    have h0 : dirichletBoxFun (tIrr J) = 0 := by
      simp only [tIrr, ite_eq_left hmem]
      exact dirichletBoxFun_apply_of_irrational (hzJ_irr J)
    simp only [πIrr, h0, map_zero]
  have h1 : |1 - Y| ≤ 1 / 4 := by
    simpa only [Real.dist_eq, hSumRat] using hr 0 πRat hBaseRat hπ₀p
  have h2 : |0 - Y| ≤ 1 / 4 := by
    simpa only [Real.dist_eq, hSumIrr] using hr 0 πIrr hBaseIrr hπ₀p
  linarith [abs_le.mp h1, abs_le.mp h2]

/-! #### Conditional oscillatory derivative on `Fin 1 → ℝ` -/

/-- Pullback to `Fin 1 → ℝ` of the derivative of the everywhere-differentiable oscillatory
primitive $w(t) = t^2 \sin(t^{-2})$ ($w(0) = 0$). -/
def oscillatoryDerivBoxFun : (Fin 1 → ℝ) → ℝ :=
  fun x ↦ deriv TauCeti.BoxIntegral.Examples.oscillatoryPrimitive (x 0)

/-- Function-level formula for `oscillatoryDerivBoxFun`. -/
theorem oscillatoryDerivBoxFun_def :
    oscillatoryDerivBoxFun =
      fun x ↦ deriv TauCeti.BoxIntegral.Examples.oscillatoryPrimitive (x 0) :=
  (rfl)

/-- Pointwise evaluation of `oscillatoryDerivBoxFun` at `x : Fin 1 → ℝ`. -/
@[simp, grind =]
theorem oscillatoryDerivBoxFun_apply (x : Fin 1 → ℝ) :
    oscillatoryDerivBoxFun x = deriv TauCeti.BoxIntegral.Examples.oscillatoryPrimitive (x 0) :=
  (rfl)

/-- `oscillatoryDerivBoxFun` is Borel measurable on `Fin 1 → ℝ`. -/
theorem measurable_oscillatoryDerivBoxFun : Measurable oscillatoryDerivBoxFun :=
  (measurable_deriv TauCeti.BoxIntegral.Examples.oscillatoryPrimitive).comp (measurable_pi_apply 0)

/-- On the unit interval box `(0, 1]`, `oscillatoryDerivBoxFun` has Henstock–Kurzweil box integral
`Real.sin 1`. -/
theorem hasIntegral_henstock_oscillatoryDerivBoxFun :
    HasIntegral (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one) IntegrationParams.Henstock
      oscillatoryDerivBoxFun BoxAdditiveMap.volume (Real.sin 1) := by
  rw [oscillatoryDerivBoxFun_def]
  exact (TauCeti.BoxIntegral.hasHenstockIntervalIntegral_iff_of_lt zero_lt_one).mp
    TauCeti.BoxIntegral.Examples.hasHenstockIntervalIntegral_deriv_oscillatoryPrimitive

/-- On the unit interval box `(0, 1]`, `oscillatoryDerivBoxFun` has generalized Perron (`GP`) box
integral `Real.sin 1`. -/
theorem hasIntegral_gp_oscillatoryDerivBoxFun :
    HasIntegral (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one) IntegrationParams.GP
      oscillatoryDerivBoxFun BoxAdditiveMap.volume (Real.sin 1) :=
  hasIntegral_henstock_oscillatoryDerivBoxFun.mono IntegrationParams.gp_le

/-- `oscillatoryDerivBoxFun` is **not** Lebesgue integrable on the unit interval box `(0, 1]`. -/
theorem not_integrableOn_oscillatoryDerivBoxFun :
    ¬ IntegrableOn oscillatoryDerivBoxFun
        (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one) volume := by
  rw [oscillatoryDerivBoxFun_def, TauCeti.BoxIntegral.integrableOn_intervalBox_iff zero_lt_one]
  exact TauCeti.BoxIntegral.Examples.not_intervalIntegrable_deriv_oscillatoryPrimitive

/-- `oscillatoryDerivBoxFun` is **not** McShane integrable on `(0, 1]`, separating
Henstock–Kurzweil (and `GP`) integrability strictly from McShane integrability. -/
theorem not_integrable_mcShane_oscillatoryDerivBoxFun :
    ¬ Integrable (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one) IntegrationParams.McShane
        oscillatoryDerivBoxFun BoxAdditiveMap.volume := by
  intro hf
  exact not_integrableOn_oscillatoryDerivBoxFun
    ((integrable_mcShane_iff_integrableOn measurable_oscillatoryDerivBoxFun.aemeasurable).mp hf)

/-- `oscillatoryDerivBoxFun` is unbounded in norm on the closed unit interval box
`Box.Icc (intervalBox 0 1 zero_lt_one)`. -/
theorem not_bddAbove_norm_oscillatoryDerivBoxFun :
    ∀ C : ℝ, ∃ x ∈ Box.Icc (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one),
      C < ‖oscillatoryDerivBoxFun x‖ := by
  intro C
  by_contra! hC
  let I₁ := TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one
  have hfin : Fact ((volume : Measure (Fin 1 → ℝ)) I₁ < ∞) := ⟨I₁.measure_coe_lt_top volume⟩
  have hInt : IntegrableOn oscillatoryDerivBoxFun I₁ volume := by
    refine Integrable.of_bound measurable_oscillatoryDerivBoxFun.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem I₁.measurableSet_coe] with x hx
    exact hC x (I₁.coe_subset_Icc hx)
  exact not_integrableOn_oscillatoryDerivBoxFun hInt

/-- `oscillatoryDerivBoxFun` is **not** Riemann integrable on `(0, 1]`. -/
theorem not_integrable_riemann_oscillatoryDerivBoxFun :
    ¬ Integrable (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one) IntegrationParams.Riemann
        oscillatoryDerivBoxFun BoxAdditiveMap.volume := by
  intro hf
  obtain ⟨C, _, hC⟩ := hf.bddAbove_norm_Icc_of_riemann
  obtain ⟨x, hx, hxC⟩ := not_bddAbove_norm_oscillatoryDerivBoxFun C
  exact hxC.not_ge (hC x hx)

/-- Strict separation witness between McShane and Riemann integrability on `(0, 1]`. -/
theorem exists_integrable_mcShane_not_riemann :
    ∃ f : (Fin 1 → ℝ) → ℝ,
      Integrable (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one) IntegrationParams.McShane
        f BoxAdditiveMap.volume ∧
      ¬ Integrable (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one) IntegrationParams.Riemann
        f BoxAdditiveMap.volume :=
  ⟨dirichletBoxFun, hasIntegral_mcShane_dirichletBoxFun.integrable,
    not_integrable_riemann_dirichletBoxFun⟩

/-- Strict separation witness between Henstock–Kurzweil and McShane integrability on `(0, 1]`. -/
theorem exists_integrable_henstock_not_mcShane :
    ∃ f : (Fin 1 → ℝ) → ℝ,
      Integrable (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one) IntegrationParams.Henstock
        f BoxAdditiveMap.volume ∧
      ¬ Integrable (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one) IntegrationParams.McShane
        f BoxAdditiveMap.volume :=
  ⟨oscillatoryDerivBoxFun, hasIntegral_henstock_oscillatoryDerivBoxFun.integrable,
    not_integrable_mcShane_oscillatoryDerivBoxFun⟩

end StrictSeparation

end BoxIntegral

end
