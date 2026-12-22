module

public import PaperLib.Analysis.AnisotropicOrlicz.SymplecticSobolev

import Mathlib.Topology.Algebra.Module.Basic

/-!
# Duality and Dual Norm Characterization in Anisotropic Orlicz Spaces

The finite-element submodule `E^φ` of bounded measurable functions in `AnisoOrliczSpace E φ μ`
(`anisoOrliczFiniteSubmodule`), its coincidence with the full space under the anisotropic
$\Delta_2$-condition, finiteness of the conjugate Trudinger $G$-function when both `φ` and
`realGConj φ` are finite-valued $G$-functions, Ruf's dual Luxemburg norm characterization of
`AnisoOrliczSpace E (realGConj φ) μ` via pairings against `MemLp · ∞ μ` test functions, and
norm equivalence on periodic anisotropic Orlicz–Sobolev spaces `AnisoOrliczSobolevPeriodic E φ T`.

## Main declarations

* `MeasureTheory.anisoOrliczFiniteSubmodule`, `MeasureTheory.anisoOrliczFiniteSubmodule_def`,
  `MeasureTheory.memAnisoOrlicz_of_memLp_top`,
  `MeasureTheory.mem_anisoOrliczFiniteSubmodule_of_memLp_top`,
  `MeasureTheory.mem_anisoOrliczFiniteSubmodule_iff`,
  `MeasureTheory.anisoOrliczFiniteSubmodule_eq_top_of_delta2`,
  `MeasureTheory.anisoOrliczFiniteSubmodule_half_norm_sq_eq_top`.
* `MeasureTheory.gConj_ne_top_of_isRealGFunction_realGConj`,
  `MeasureTheory.memAnisoOrlicz_realGConj_of_abs_integral_inner_le`,
  `MeasureTheory.anisoLuxemburgNorm_realGConj_le_of_abs_integral_inner_le`.
* `MeasureTheory.anisoOrliczSobolevPeriodic_norm_equiv`.

## References

* Stefania M. Demaria, Fernando D. Mazzone, *Existence of periodic solutions for Hamiltonian
  inclusion systems using Clarke duality*, arXiv:2608.19289 (2026) (source licensed under CC BY
  4.0).
-/

open Bornology Filter Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace MeasureTheory

public noncomputable section

section FiniteSubmodule

variable {α : Type*} [MeasurableSpace α]

/-- The closed linear span `E^φ` of bounded measurable functions (`MemLp · ∞ μ`) in the
anisotropic Orlicz space `AnisoOrliczSpace E φ μ`. -/
@[expose] def anisoOrliczFiniteSubmodule (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (φ : E → ℝ) [Fact (IsRealGFunction φ)]
    (μ : Measure α := by volume_tac) :
    Submodule ℝ (AnisoOrliczSpace E φ μ) :=
  (Submodule.span ℝ {f : AnisoOrliczSpace E φ μ | MemLp (f : α → E) ∞ μ}).topologicalClosure

theorem anisoOrliczFiniteSubmodule_def (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (φ : E → ℝ) [Fact (IsRealGFunction φ)]
    (μ : Measure α := by volume_tac) :
    anisoOrliczFiniteSubmodule E φ μ =
      (Submodule.span ℝ {f : AnisoOrliczSpace E φ μ | MemLp (f : α → E) ∞ μ}).topologicalClosure :=
  rfl

private def anisoOrliczBoundedSubmodule (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : E → ℝ) [Fact (IsRealGFunction φ)] (μ : Measure α) :
    Submodule ℝ (AnisoOrliczSpace E φ μ) where
  carrier := {f : AnisoOrliczSpace E φ μ | MemLp (f : α → E) ∞ μ}
  zero_mem' := (MemLp.zero : MemLp (0 : α → E) ∞ μ).ae_eq AnisoOrliczSpace.coeFn_zero.symm
  add_mem' {f g} hf hg := (hf.add hg).ae_eq (AnisoOrliczSpace.coeFn_add f g).symm
  smul_mem' c {f} hf := (hf.const_smul c).ae_eq (AnisoOrliczSpace.coeFn_smul c f).symm

private lemma span_memLp_top_eq_boundedSubmodule (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (φ : E → ℝ) [Fact (IsRealGFunction φ)] (μ : Measure α) :
    Submodule.span ℝ {f : AnisoOrliczSpace E φ μ | MemLp (f : α → E) ∞ μ} =
      anisoOrliczBoundedSubmodule E φ μ :=
  le_antisymm (Submodule.span_le.2 fun _ hf ↦ hf) Submodule.subset_span

/-- On a finite measure space, every `f : α → E` in `L^∞(μ)` belongs to `MemAnisoOrlicz φ f μ`
whenever `φ` is continuous and bounded on closed balls (`[ProperSpace E]`). -/
theorem memAnisoOrlicz_of_memLp_top {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] {φ : E → ℝ} [hφ : Fact (IsRealGFunction φ)] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → E} (hf : MemLp f ∞ μ) :
    MemAnisoOrlicz φ f μ := by
  have hf_asm : AEStronglyMeasurable f μ := hf.aestronglyMeasurable
  set M : ℝ := (eLpNormEssSup f μ).toReal
  have htop : eLpNormEssSup f μ ≠ ⊤ := by
    rw [← eLpNorm_exponent_top hf_asm]
    exact hf.eLpNorm_ne_top
  have hae : ∀ᵐ x ∂μ, ‖f x‖ ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
    simpa [M, eNorm_eq_nnNorm] using ENNReal.toReal_mono htop hx
  obtain ⟨C, hC⟩ := hφ.out.bddAbove_closedBall (0 : E) M
  have hint : Integrable (fun x ↦ φ (f x)) μ := by
    refine (integrable_const (max C 0)).mono'
      (hφ.out.continuous.comp_aestronglyMeasurable hf_asm) ?_
    filter_upwards [hae] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hφ.out.nonneg _)]
    exact (hC ⟨f x, by simpa [Metric.mem_closedBall, dist_zero_right] using hx, rfl⟩).trans
      (le_max_left _ _)
  exact (anisoLuxemburgNorm_le_integral_add_one hφ.out hf_asm hint).1

/-- Every element of `AnisoOrliczSpace E φ μ` whose representative lies in `L^∞(μ)` belongs to the
finite submodule `anisoOrliczFiniteSubmodule E φ μ`. -/
theorem mem_anisoOrliczFiniteSubmodule_of_memLp_top {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {φ : E → ℝ} [Fact (IsRealGFunction φ)] {μ : Measure α}
    {f : AnisoOrliczSpace E φ μ} (hf : MemLp (f : α → E) ∞ μ) :
    f ∈ anisoOrliczFiniteSubmodule E φ μ :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span hf)

/-- Membership in `anisoOrliczFiniteSubmodule E φ μ` is equivalent to norm approximability by
bounded elements `MemLp · ∞ μ` of `AnisoOrliczSpace E φ μ`. -/
theorem mem_anisoOrliczFiniteSubmodule_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {φ : E → ℝ} [Fact (IsRealGFunction φ)] {μ : Measure α}
    {u : AnisoOrliczSpace E φ μ} :
    u ∈ anisoOrliczFiniteSubmodule E φ μ ↔
      ∀ ε > (0 : ℝ), ∃ f : AnisoOrliczSpace E φ μ, MemLp (f : α → E) ∞ μ ∧ ‖u - f‖ < ε := by
  have hmem : u ∈ (anisoOrliczFiniteSubmodule E φ μ : Set (AnisoOrliczSpace E φ μ)) ↔
      ∀ ε > (0 : ℝ), ∃ f : AnisoOrliczSpace E φ μ, MemLp (f : α → E) ∞ μ ∧ ‖u - f‖ < ε := by
    rw [anisoOrliczFiniteSubmodule_def E φ μ, Submodule.topologicalClosure_coe,
      span_memLp_top_eq_boundedSubmodule E φ μ, Metric.mem_closure_iff]
    simp only [SetLike.mem_coe, anisoOrliczBoundedSubmodule, Submodule.mem_mk,
      AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, dist_eq_norm]
  simpa only [SetLike.mem_coe] using hmem

private lemma anisoModular_indicator_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : E → ℝ} (hφ : IsRealGFunction φ) (A : Set α) (u : α → E) (μ : Measure α) :
    anisoModular φ (A.indicator u) μ ≤ anisoModular φ u μ := by
  rw [anisoModular_apply, anisoModular_apply]
  refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_
  by_cases hx : x ∈ A
  · simp [hx]
  · simp [hx, hφ.map_zero, hφ.nonneg]

private lemma memAnisoOrlicz_indicator_of_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {φ : E → ℝ} (hφ : IsRealGFunction φ) {μ : Measure α} {A : Set α}
    (hA : MeasurableSet A) {u : α → E} (hu : MemAnisoOrlicz φ u μ) :
    MemAnisoOrlicz φ (A.indicator u) μ := by
  refine memAnisoOrlicz_iff.2 ⟨hu.aestronglyMeasurable.indicator hA, ?_⟩
  refine lt_of_le_of_lt ?_ hu.anisoELuxemburgNorm_lt_top
  rw [anisoELuxemburgNorm_apply, anisoELuxemburgNorm_apply]
  refine iInf₂_mono fun r _ ↦ ?_
  have hrew : (fun x ↦ (r : ℝ)⁻¹ • A.indicator u x) = A.indicator (fun x ↦ (r : ℝ)⁻¹ • u x) := by
    ext x
    by_cases hx : x ∈ A <;> simp [hx]
  rw [hrew]
  exact iInf_mono' fun hmod ↦ ⟨(anisoModular_indicator_le hφ A _ μ).trans hmod, le_rfl⟩

/-- On a finite measure space, if `φ` satisfies the anisotropic $\Delta_2$-condition, then the
finite submodule `anisoOrliczFiniteSubmodule E φ μ` coincides with the entire space
`AnisoOrliczSpace E φ μ`. -/
theorem anisoOrliczFiniteSubmodule_eq_top_of_delta2 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {φ : E → ℝ} [hφ : Fact (IsRealGFunction φ)] {μ : Measure α}
    [IsFiniteMeasure μ] (hd2 : SatisfiesRealAnisoDelta2 φ) :
    anisoOrliczFiniteSubmodule E φ μ = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro u
  rw [mem_anisoOrliczFiniteSubmodule_iff]
  intro ε hε
  set r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  obtain ⟨_, r₀, hr₀, hmod₀⟩ :=
    (memAnisoOrlicz_iff_exists_anisoModular_lt_top hφ.out).1 (AnisoOrliczSpace.memAnisoOrlicz u)
  obtain ⟨K, _, M, _, hsmul⟩ := hd2.smul_le hφ.out (r⁻¹ * r₀)
  have hint_r₀ : Integrable (fun x ↦ φ (r₀⁻¹ • u x)) μ := by
    refine ⟨(hφ.out.continuous.comp_aestronglyMeasurable
      ((AnisoOrliczSpace.aestronglyMeasurable u).const_smul _)), ?_⟩
    rw [anisoModular_apply] at hmod₀
    simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal (hφ.out.nonneg _)] using hmod₀
  have hint_r : Integrable (fun x ↦ φ (r⁻¹ • u x)) μ := by
    refine Integrable.mono' ((hint_r₀.const_mul K).add (integrable_const M))
      (hφ.out.continuous.comp_aestronglyMeasurable
        ((AnisoOrliczSpace.aestronglyMeasurable u).const_smul _)) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hφ.out.nonneg _)]
    have hrew : r⁻¹ • u x = (r⁻¹ * r₀) • (r₀⁻¹ • u x) := by
      rw [smul_smul]; congr 1; field_simp [hr₀.ne']
    rw [hrew]
    exact hsmul (r₀⁻¹ • u x)
  let A : ℕ → Set α := fun k ↦ {x : α | ‖u x‖ ≤ (k : ℝ)}
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦
    measurableSet_le (AnisoOrliczSpace.stronglyMeasurable u).norm.measurable measurable_const
  let g : ℕ → α → ℝ := fun k x ↦ φ (r⁻¹ • ((u : α → E) x - (A k).indicator (u : α → E) x))
  have hg_meas : ∀ k, AEStronglyMeasurable (g k) μ := fun k ↦
    hφ.out.continuous.comp_aestronglyMeasurable
      (((AnisoOrliczSpace.aestronglyMeasurable u).sub
        ((AnisoOrliczSpace.aestronglyMeasurable u).indicator (hA_meas k))).const_smul _)
  have hg_bound : ∀ k, ∀ᵐ x ∂μ, ‖g k x‖ ≤ φ (r⁻¹ • u x) := fun k ↦
    Eventually.of_forall fun x ↦ by
      dsimp only [g]
      rw [Real.norm_eq_abs, abs_of_nonneg (hφ.out.nonneg _)]
      by_cases hx : x ∈ A k
      · simp [hx, hφ.out.map_zero, hφ.out.nonneg]
      · simp [hx]
  have hg_lim : ∀ᵐ x ∂μ, Tendsto (fun k ↦ g k x) atTop (𝓝 0) :=
    Eventually.of_forall fun x ↦ by
      obtain ⟨N, hN⟩ := exists_nat_ge ‖u x‖
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
      have hx : x ∈ A k := hN.trans (Nat.cast_le.2 hk)
      simp [g, hx, hφ.out.map_zero]
  have htend_int : Tendsto (fun k ↦ ∫ x, g k x ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun x ↦ φ (r⁻¹ • u x))
      hg_meas hint_r hg_bound hg_lim
  obtain ⟨k, hk⟩ := eventually_atTop.1 (htend_int.eventually (Iio_mem_nhds zero_lt_one))
  have huk_mem : MemAnisoOrlicz φ ((A k).indicator (u : α → E)) μ :=
    memAnisoOrlicz_indicator_of_mem hφ.out (hA_meas k) (AnisoOrliczSpace.memAnisoOrlicz u)
  let fk : AnisoOrliczSpace E φ μ := huk_mem.toAnisoOrliczSpace _
  refine ⟨fk, ?_, ?_⟩
  · refine (memLp_top_of_bound ((AnisoOrliczSpace.aestronglyMeasurable u).indicator (hA_meas k))
      (k : ℝ) (Eventually.of_forall fun x ↦ ?_)).ae_eq
      (AnisoOrliczSpace.coeFn_toAnisoOrliczSpace huk_mem).symm
    by_cases hx : x ∈ A k
    · simp only [A, indicator_of_mem hx]; exact hx
    · simp [hx, Nat.cast_nonneg]
  · have hdiff_ae : (⇑(u - fk) : α → E) =ᵐ[μ] (u : α → E) - (A k).indicator (u : α → E) :=
      (AnisoOrliczSpace.coeFn_sub u fk).trans
        (EventuallyEq.rfl.sub (AnisoOrliczSpace.coeFn_toAnisoOrliczSpace huk_mem))
    have hgk_int : Integrable (g k) μ := hint_r.mono' (hg_meas k) (hg_bound k)
    have hmod_le : anisoModular φ (fun x ↦ r⁻¹ • (⇑(u - fk) : α → E) x) μ ≤ 1 := by
      have hcongr : (fun x ↦ r⁻¹ • (⇑(u - fk) : α → E) x) =ᵐ[μ]
          fun x ↦ r⁻¹ • ((u : α → E) x - (A k).indicator (u : α → E) x) :=
        hdiff_ae.mono fun x hx ↦ by dsimp only; simp only [Pi.sub_apply] at hx; rw [hx]
      rw [anisoModular_congr_ae hcongr, anisoModular_apply,
        ← ofReal_integral_eq_lintegral_ofReal hgk_int
          (Eventually.of_forall fun x ↦ hφ.out.nonneg _)]
      exact ENNReal.ofReal_le_one.2 (hk k le_rfl).le
    have he_le : anisoELuxemburgNorm φ (⇑(u - fk) : α → E) μ ≤ ENNReal.ofReal r :=
      (anisoELuxemburgNorm_le_ofReal_iff hφ.out
        (AnisoOrliczSpace.aestronglyMeasurable (u - fk)) hr).2 hmod_le
    rw [AnisoOrliczSpace.norm_def, anisoLuxemburgNorm_apply]
    have hnorm_le : (anisoELuxemburgNorm φ (⇑(u - fk) : α → E) μ).toReal ≤ r := by
      simpa [hr.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top he_le
    linarith [show r < ε by dsimp [r]; linarith]

/-- On a finite measure space, the finite submodule `anisoOrliczFiniteSubmodule` for the quadratic
$G$-function `x ↦ (1 / 2) * ‖x‖ ^ 2` equals the entire space `AnisoOrliczSpace`. -/
theorem anisoOrliczFiniteSubmodule_half_norm_sq_eq_top {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure α} [IsFiniteMeasure μ] :
    anisoOrliczFiniteSubmodule E (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) μ = ⊤ :=
  anisoOrliczFiniteSubmodule_eq_top_of_delta2
    satisfiesGlobalAnisoDelta2_half_norm_sq.satisfiesRealAnisoDelta2

end FiniteSubmodule

section DualNormCharacterization

variable {α : Type*} [MeasurableSpace α]

/-- If both `φ` and `realGConj φ` are finite-valued Trudinger $G$-functions, then the extended-real
conjugate `gConj (fun x ↦ (φ x : EReal))` takes only finite values everywhere. -/
theorem gConj_ne_top_of_isRealGFunction_realGConj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {φ : E → ℝ} (hφ : IsRealGFunction φ)
    (hφ_conj : IsRealGFunction (realGConj φ)) (y : E) :
    gConj (fun x ↦ (φ x : EReal)) y ≠ ⊤ := by
  let D : Set E := {z | gConj (fun x ↦ (φ x : EReal)) z ≠ ⊤}
  have hD_conv : Convex ℝ D := TauCeti.convex_setOf_ne_top hφ.isGFunction.gConj.convex_epigraph
  have h0_mem : (0 : E) ∈ D := by
    rw [Set.mem_ofPred_eq, hφ.isGFunction.gConj.map_zero]
    exact EReal.coe_ne_top 0
  rcases eq_or_ne y 0 with rfl | hy
  · exact h0_mem
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy
  obtain ⟨R, -, hR⟩ :=
    (Metric.hasBasis_cobounded_compl_closedBall (0 : E)).eventually_iff.mp
      (hφ_conj.tendsto_cobounded (Filter.Ici_mem_atTop (1 : ℝ)))
  set s : ℝ := max 2 ((max R 0 + 1) / ‖y‖)
  have hs_gt : 1 < s := lt_of_lt_of_le one_lt_two (le_max_left _ _)
  have hs_pos : 0 < s := zero_lt_one.trans hs_gt
  have hs_norm : R < ‖s • y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
    have hdiv : (max R 0 + 1) / ‖y‖ ≤ s := le_max_right _ _
    have hmul := mul_le_mul_of_nonneg_right hdiv hy_pos.le
    rw [div_mul_cancel₀ _ hy_pos.ne'] at hmul
    linarith [le_max_left R 0]
  have hs_mem : s • y ∈ D := by
    have hge : (1 : ℝ) ≤ realGConj φ (s • y) :=
      hR (by simpa [Metric.mem_closedBall, dist_zero_right] using hs_norm)
    intro htop
    have h0 : realGConj φ (s • y) = 0 := by
      rw [realGConj_apply, htop, EReal.toReal_top]
    linarith
  have hcomb : (1 - s⁻¹) • (0 : E) + s⁻¹ • (s • y) = y := by
    rw [smul_zero, zero_add, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]
  have hs_inv_le : s⁻¹ ≤ 1 := (inv_le_one₀ hs_pos).2 hs_gt.le
  rw [← hcomb]
  exact hD_conv h0_mem hs_mem (sub_nonneg.2 hs_inv_le) (inv_nonneg.2 hs_pos.le)
    (sub_add_cancel 1 s⁻¹)

private lemma exists_denseSeq_zero (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ q : ℕ → E, q 0 = 0 ∧ DenseRange q := by
  obtain ⟨q', hq'⟩ := TopologicalSpace.exists_dense_seq E
  refine ⟨Nat.rec 0 (fun n _ ↦ q' n), rfl, ?_⟩
  rw [denseRange_iff_closure_range] at hq' ⊢
  refine Set.eq_univ_of_univ_subset fun x _ ↦ ?_
  have hx : x ∈ closure (Set.range q') := by rw [hq']; trivial
  exact closure_mono (Set.range_subset_iff.2 fun n ↦ Set.mem_range.2 ⟨n + 1, rfl⟩) hx

private lemma realGConj_eq_iSup_dense {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : E → ℝ} (hφ : IsRealGFunction φ) (hφ_conj : IsRealGFunction (realGConj φ))
    {q : ℕ → E} (hq : DenseRange q) (y : E) :
    realGConj φ y = ⨆ m : ℕ, (⟪y, q m⟫_ℝ - φ (q m)) := by
  have hne : gConj (fun x ↦ (φ x : EReal)) y ≠ ⊤ :=
    gConj_ne_top_of_isRealGFunction_realGConj hφ hφ_conj y
  have hbot : gConj (fun x ↦ (φ x : EReal)) y ≠ ⊥ := hφ.isGFunction.gConj.ne_bot y
  have hle_all : ∀ m : ℕ, ⟪y, q m⟫_ℝ - φ (q m) ≤ realGConj φ y := by
    intro m
    have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ E) (fun z ↦ (φ z : EReal)) (q m) y
    rw [innerₗ_apply_apply, real_inner_comm, ← EReal.coe_sub, ← gConj_apply,
      ← EReal.coe_toReal hne hbot, ← realGConj_apply, EReal.coe_le_coe_iff] at hsub
    exact hsub
  have hbdd : BddAbove (Set.range fun m : ℕ ↦ ⟪y, q m⟫_ℝ - φ (q m)) :=
    ⟨realGConj φ y, Set.forall_mem_range.2 hle_all⟩
  refine le_antisymm ?_ (ciSup_le hle_all)
  refine le_of_forall_lt fun r hr ↦ ?_
  have hr_ereal : (r : EReal) < gConj (fun x ↦ (φ x : EReal)) y := by
    rw [← EReal.coe_toReal hne hbot, ← realGConj_apply, EReal.coe_lt_coe_iff]
    exact hr
  rw [gConj_apply, TauCeti.fenchelConjugate_apply, lt_iSup_iff] at hr_ereal
  obtain ⟨x, hx⟩ := hr_ereal
  rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_lt_coe_iff, real_inner_comm] at hx
  have hcont : Continuous (fun z : E ↦ ⟪y, z⟫_ℝ - φ z) :=
    (continuous_const.inner continuous_id).sub hφ.continuous
  obtain ⟨m, hm⟩ := hq.exists_mem_open (isOpen_lt continuous_const hcont) ⟨x, hx⟩
  exact (lt_ciSup_iff hbdd).2 ⟨m, hm⟩

private def bestIdx {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : E → ℝ) (q : ℕ → E) : ℕ → E → ℕ
  | 0, _ => 0
  | N + 1, y =>
      let i := bestIdx φ q N y
      if ⟪y, q i⟫_ℝ - φ (q i) < ⟪y, q (N + 1)⟫_ℝ - φ (q (N + 1)) then N + 1 else i

private lemma bestIdx_mem_range {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : E → ℝ) (q : ℕ → E) (N : ℕ) (y : E) : bestIdx φ q N y ∈ Finset.range (N + 1) := by
  induction N with
  | zero => simp [bestIdx]
  | succ N ih =>
      dsimp only [bestIdx]
      split_ifs
      · exact Finset.self_mem_range_succ _
      · exact Finset.mem_range_succ_iff.2
          (Nat.le_succ_of_le (Finset.mem_range_succ_iff.1 ih))

private lemma le_val_bestIdx {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : E → ℝ) (q : ℕ → E) (N : ℕ) (y : E) {m : ℕ} (hm : m ∈ Finset.range (N + 1)) :
    ⟪y, q m⟫_ℝ - φ (q m) ≤ ⟪y, q (bestIdx φ q N y)⟫_ℝ - φ (q (bestIdx φ q N y)) := by
  induction N with
  | zero =>
      simp only [Nat.zero_add, Finset.range_one, Finset.mem_singleton] at hm
      subst hm
      simp [bestIdx]
  | succ N ih =>
      rw [Finset.mem_range_succ_iff, Nat.le_iff_lt_or_eq] at hm
      dsimp only [bestIdx]
      split_ifs with hlt
      · rcases hm with hm_lt | rfl
        · exact (ih (Finset.mem_range.2 hm_lt)).trans hlt.le
        · exact le_rfl
      · rcases hm with hm_lt | rfl
        · exact ih (Finset.mem_range.2 hm_lt)
        · exact not_lt.1 hlt

private lemma nonneg_val_bestIdx {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : E → ℝ} (hφ : IsRealGFunction φ) {q : ℕ → E} (hq0 : q 0 = 0) (N : ℕ) (y : E) :
    0 ≤ ⟪y, q (bestIdx φ q N y)⟫_ℝ - φ (q (bestIdx φ q N y)) := by
  have h0 := le_val_bestIdx φ q N y (Finset.mem_range.2 (Nat.zero_lt_succ N))
  simpa [hq0, hφ.map_zero] using h0

private lemma monotone_val_bestIdx {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : E → ℝ) (q : ℕ → E) (y : E) :
    Monotone (fun N ↦ ⟪y, q (bestIdx φ q N y)⟫_ℝ - φ (q (bestIdx φ q N y))) := by
  intro N M hNM
  refine le_val_bestIdx φ q M y ?_
  rw [Finset.mem_range_succ_iff]
  exact (Finset.mem_range_succ_iff.1 (bestIdx_mem_range φ q N y)).trans hNM

private lemma tendsto_val_bestIdx {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : E → ℝ} (hφ : IsRealGFunction φ) (hφ_conj : IsRealGFunction (realGConj φ))
    {q : ℕ → E} (hq : DenseRange q) (y : E) :
    Tendsto (fun N ↦ ⟪y, q (bestIdx φ q N y)⟫_ℝ - φ (q (bestIdx φ q N y))) atTop
      (𝓝 (realGConj φ y)) := by
  have hle_all : ∀ N : ℕ, ⟪y, q (bestIdx φ q N y)⟫_ℝ - φ (q (bestIdx φ q N y)) ≤
      realGConj φ y := by
    intro N
    rw [realGConj_eq_iSup_dense hφ hφ_conj hq y]
    have hne : gConj (fun x ↦ (φ x : EReal)) y ≠ ⊤ :=
      gConj_ne_top_of_isRealGFunction_realGConj hφ hφ_conj y
    have hbot : gConj (fun x ↦ (φ x : EReal)) y ≠ ⊥ := hφ.isGFunction.gConj.ne_bot y
    have hbdd : BddAbove (Set.range fun m : ℕ ↦ ⟪y, q m⟫_ℝ - φ (q m)) := by
      refine ⟨realGConj φ y, Set.forall_mem_range.2 fun m ↦ ?_⟩
      have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ E) (fun z ↦ (φ z : EReal)) (q m) y
      rw [innerₗ_apply_apply, real_inner_comm, ← EReal.coe_sub, ← gConj_apply,
        ← EReal.coe_toReal hne hbot, ← realGConj_apply, EReal.coe_le_coe_iff] at hsub
      exact hsub
    exact le_ciSup hbdd (bestIdx φ q N y)
  have hbdd_N : BddAbove (Set.range fun N ↦ ⟪y, q (bestIdx φ q N y)⟫_ℝ - φ (q (bestIdx φ q N y))) :=
    ⟨realGConj φ y, Set.forall_mem_range.2 hle_all⟩
  have hsup_eq : (⨆ N, (⟪y, q (bestIdx φ q N y)⟫_ℝ - φ (q (bestIdx φ q N y)))) = realGConj φ y := by
    refine le_antisymm (ciSup_le hle_all) ?_
    rw [realGConj_eq_iSup_dense hφ hφ_conj hq y]
    refine ciSup_le fun m ↦ ?_
    exact (le_val_bestIdx φ q m y (Finset.self_mem_range_succ m)).trans (le_ciSup hbdd_N m)
  rw [← hsup_eq]
  exact tendsto_atTop_ciSup (monotone_val_bestIdx φ q y) hbdd_N

private lemma measurable_bestIdx {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (φ : E → ℝ) (q : ℕ → E) (N : ℕ) :
    Measurable (bestIdx φ q N) := by
  induction N with
  | zero => exact measurable_const
  | succ N ih =>
      dsimp only [bestIdx]
      have hm1 : Measurable (fun y : E ↦ ⟪y, q (bestIdx φ q N y)⟫_ℝ - φ (q (bestIdx φ q N y))) := by
        have hq_cont : Continuous (fun k : ℕ ↦ q k) := continuous_of_discreteTopology
        exact ((continuous_fst.inner (hq_cont.comp continuous_snd)).measurable.comp
          (Measurable.prodMk measurable_id ih)).sub
          ((measurable_of_countable (fun k : ℕ ↦ φ (q k))).comp ih)
      have hm2 : Measurable (fun y : E ↦ ⟪y, q (N + 1)⟫_ℝ - φ (q (N + 1))) :=
        ((continuous_id.inner continuous_const).sub continuous_const).measurable
      exact Measurable.ite (measurableSet_lt hm1 hm2) measurable_const ih

private lemma anisoModular_realGConj_inv_smul_le_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ : E → ℝ} (hφ : IsRealGFunction φ)
    (hφ_conj : IsRealGFunction (realGConj φ)) {μ : Measure α} [SigmaFinite μ] {u : α → E}
    (hu : AEStronglyMeasurable u μ) {K : ℝ} (hK : 0 < K)
    (hbdd : ∀ ψ : α → E, AEStronglyMeasurable ψ μ → MemLp ψ ∞ μ →
      |∫ x, ⟪u x, ψ x⟫_ℝ ∂μ| ≤ K * anisoLuxemburgNorm φ ψ μ) :
    anisoModular (realGConj φ) (fun x ↦ K⁻¹ • u x) μ ≤ 1 := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have _ : Fact (IsRealGFunction φ) := ⟨hφ⟩
  let u' : α → E := hu.mk u
  have hu_ae : u =ᵐ[μ] u' := hu.ae_eq_mk
  have hu'_meas : Measurable u' := hu.stronglyMeasurable_mk.measurable
  obtain ⟨q, hq0, hq_dense⟩ := exists_denseSeq_zero E
  let A : ℕ → Set α := fun R ↦ spanningSets μ R ∩ {x : α | ‖u' x‖ ≤ (R : ℝ)}
  have hA_meas : ∀ R, MeasurableSet (A R) := fun R ↦
    (measurableSet_spanningSets μ R).inter (measurableSet_le hu'_meas.norm measurable_const)
  have hA_fin : ∀ R, μ (A R) < ⊤ := fun R ↦
    lt_of_le_of_lt (measure_mono Set.inter_subset_left) (measure_spanningSets_lt_top μ R)
  have hstep : ∀ R N : ℕ,
      ∫⁻ x, ENNReal.ofReal ((A R).indicator (fun z ↦
        ⟪K⁻¹ • u' z, q (bestIdx φ q N (K⁻¹ • u' z))⟫_ℝ -
          φ (q (bestIdx φ q N (K⁻¹ • u' z)))) x) ∂μ ≤ 1 := by
    intro R N
    let idx : α → ℕ := fun x ↦ bestIdx φ q N (K⁻¹ • u' x)
    have hidx_meas : Measurable idx :=
      (measurable_bestIdx φ q N).comp (hu'_meas.const_smul K⁻¹)
    let ψN : α → E := (A R).indicator (fun x ↦ q (idx x))
    have hψN_meas : Measurable ψN :=
      ((measurable_of_countable q).comp hidx_meas).indicator (hA_meas R)
    have hψN_asm : AEStronglyMeasurable ψN μ := hψN_meas.aestronglyMeasurable
    let B_q : ℝ := (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun m ↦ ‖q m‖)
    have hψN_bd : ∀ x, ‖ψN x‖ ≤ B_q := fun x ↦ by
      by_cases hx : x ∈ A R
      · simp only [ψN, indicator_of_mem hx]
        exact Finset.le_sup' (fun m ↦ ‖q m‖) (bestIdx_mem_range φ q N _)
      · simp only [ψN, indicator_of_notMem hx, norm_zero]
        exact (norm_nonneg (q 0)).trans
          (Finset.le_sup' (fun m ↦ ‖q m‖) (Finset.mem_range.2 (Nat.zero_lt_succ N)))
    have hψN_memLp : MemLp ψN ∞ μ :=
      memLp_top_of_bound hψN_asm B_q (Eventually.of_forall hψN_bd)
    have hψN_supp : ∀ x, x ∉ A R → ψN x = 0 := fun x hx ↦ indicator_of_notMem hx _
    have hφ_ψN_int : Integrable (fun x ↦ φ (ψN x)) μ := by
      obtain ⟨Cφ, hCφ⟩ := hφ.bddAbove_closedBall (0 : E) B_q
      refine Integrable.mono' ((integrableOn_const (C := max Cφ 0)
        (hs := (hA_fin R).ne)).integrable_indicator (hA_meas R))
        (hφ.continuous.comp_aestronglyMeasurable hψN_asm) (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hφ.nonneg _)]
      by_cases hx : x ∈ A R
      · rw [indicator_of_mem hx]
        exact (hCφ ⟨ψN x, by simpa [dist_zero_right] using hψN_bd x, rfl⟩).trans (le_max_left _ _)
      · simp [hx, hψN_supp x hx, hφ.map_zero]
    have hinner_int : Integrable (fun x ↦ ⟪u' x, ψN x⟫_ℝ) μ := by
      have hinner_asm : AEStronglyMeasurable (fun x ↦ ⟪u' x, ψN x⟫_ℝ) μ :=
        (continuous_fst.inner continuous_snd).comp_aestronglyMeasurable
          (hu'_meas.aestronglyMeasurable.prodMk hψN_asm)
      refine Integrable.mono' ((integrableOn_const (C := (R : ℝ) * B_q)
        (hs := (hA_fin R).ne)).integrable_indicator (hA_meas R)) hinner_asm
        (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ A R
      · rw [indicator_of_mem hx]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul hx.2 (hψN_bd x) (norm_nonneg _) (Nat.cast_nonneg R))
      · simp [hψN_supp x hx, indicator_of_notMem hx]
    let fRN : α → ℝ := (A R).indicator (fun z ↦
      ⟪K⁻¹ • u' z, q (bestIdx φ q N (K⁻¹ • u' z))⟫_ℝ - φ (q (bestIdx φ q N (K⁻¹ • u' z))))
    have hfRN_eq : ∀ x, fRN x = K⁻¹ * ⟪u' x, ψN x⟫_ℝ - φ (ψN x) := fun x ↦ by
      by_cases hx : x ∈ A R
      · simp [fRN, ψN, idx, indicator_of_mem hx, real_inner_smul_left]
      · simp [fRN, ψN, indicator_of_notMem hx, hφ.map_zero]
    have hfRN_int : Integrable fRN μ := by
      have hrew : fRN = fun x ↦ K⁻¹ * ⟪u' x, ψN x⟫_ℝ - φ (ψN x) := funext hfRN_eq
      rw [hrew]
      exact (hinner_int.const_mul K⁻¹).sub hφ_ψN_int
    set M : ℝ := ∫ x, φ (ψN x) ∂μ
    have hM_nn : 0 ≤ M := integral_nonneg fun x ↦ hφ.nonneg _
    have hpair_le : K⁻¹ * ∫ x, ⟪u' x, ψN x⟫_ℝ ∂μ ≤ anisoLuxemburgNorm φ ψN μ := by
      have hcongr_u : ∫ x, ⟪u x, ψN x⟫_ℝ ∂μ = ∫ x, ⟪u' x, ψN x⟫_ℝ ∂μ :=
        integral_congr_ae (hu_ae.mono fun x hx ↦ by dsimp only; rw [hx])
      have hb := hbdd ψN hψN_asm hψN_memLp
      rw [hcongr_u] at hb
      have h1 : ∫ x, ⟪u' x, ψN x⟫_ℝ ∂μ ≤ anisoLuxemburgNorm φ ψN μ * K :=
        ((le_abs_self _).trans hb).trans_eq (mul_comm _ _)
      rw [inv_mul_eq_div, div_le_iff₀ hK]
      exact h1
    have hfRN_le_one : ∫ x, fRN x ∂μ ≤ 1 := by
      have hint_eq : ∫ x, fRN x ∂μ = K⁻¹ * ∫ x, ⟪u' x, ψN x⟫_ℝ ∂μ - M := by
        have hrew : fRN = fun x ↦ K⁻¹ * ⟪u' x, ψN x⟫_ℝ - φ (ψN x) := funext hfRN_eq
        rw [hrew, integral_sub (hinner_int.const_mul K⁻¹) hφ_ψN_int, integral_const_mul]
      rw [hint_eq]
      rcases le_or_gt M 1 with hM1 | hM1
      · have hmod_le1 : anisoModular φ ψN μ ≤ 1 := by
          rw [anisoModular_apply,
            ← ofReal_integral_eq_lintegral_ofReal hφ_ψN_int
              (Eventually.of_forall fun x ↦ hφ.nonneg _)]
          exact ENNReal.ofReal_le_one.2 hM1
        have hψN_mem : MemAnisoOrlicz φ ψN μ :=
          memAnisoOrlicz_of_bdd_support hψN_asm (hA_meas R) (hA_fin R).ne hψN_bd hψN_supp
        have hnorm_le1 : anisoLuxemburgNorm φ ψN μ ≤ 1 :=
          (anisoLuxemburgNorm_le_one_iff hφ hψN_mem).2 hmod_le1
        linarith
      · have hM_pos : 0 < M := zero_lt_one.trans hM1
        have hmod_M : anisoModular φ (fun x ↦ M⁻¹ • ψN x) μ ≤ 1 := by
          refine (anisoModular_smul_le_of_le_one hφ (inv_nonneg.2 hM_pos.le)
            ((inv_le_one₀ hM_pos).2 hM1.le) ψN μ).trans ?_
          rw [anisoModular_apply,
            ← ofReal_integral_eq_lintegral_ofReal hφ_ψN_int
              (Eventually.of_forall fun x ↦ hφ.nonneg _),
            ← ENNReal.ofReal_mul (inv_nonneg.2 hM_pos.le), inv_mul_cancel₀ hM_pos.ne',
            ENNReal.ofReal_one]
        have he_M : anisoELuxemburgNorm φ ψN μ ≤ ENNReal.ofReal M :=
          (anisoELuxemburgNorm_le_ofReal_iff hφ hψN_asm hM_pos).2 hmod_M
        have hnorm_leM : anisoLuxemburgNorm φ ψN μ ≤ M := by
          rw [anisoLuxemburgNorm_apply]
          simpa [hM_pos.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top he_M
        linarith
    have hfRN_nn : ∀ x, 0 ≤ fRN x := fun x ↦ by
      by_cases hx : x ∈ A R
      · simp only [fRN, indicator_of_mem hx]
        exact nonneg_val_bestIdx hφ hq0 N _
      · simp [fRN, indicator_of_notMem hx]
    rw [← ofReal_integral_eq_lintegral_ofReal hfRN_int (Eventually.of_forall hfRN_nn)]
    exact ENNReal.ofReal_le_one.2 hfRN_le_one
  have hstep_R : ∀ R : ℕ,
      ∫⁻ x, ENNReal.ofReal ((A R).indicator (fun z ↦ realGConj φ (K⁻¹ • u' z)) x) ∂μ ≤ 1 := by
    intro R
    let F : ℕ → α → ℝ≥0∞ := fun N x ↦ ENNReal.ofReal ((A R).indicator (fun z ↦
      ⟪K⁻¹ • u' z, q (bestIdx φ q N (K⁻¹ • u' z))⟫_ℝ -
        φ (q (bestIdx φ q N (K⁻¹ • u' z)))) x)
    have hF_meas : ∀ N, Measurable (F N) := fun N ↦ by
      refine ENNReal.measurable_ofReal.comp (Measurable.indicator ?_ (hA_meas R))
      have hidx_meas : Measurable (fun z ↦ bestIdx φ q N (K⁻¹ • u' z)) :=
        (measurable_bestIdx φ q N).comp (hu'_meas.const_smul K⁻¹)
      have hq_cont : Continuous (fun k : ℕ ↦ q k) := continuous_of_discreteTopology
      exact ((continuous_fst.inner (hq_cont.comp continuous_snd)).measurable.comp
        (Measurable.prodMk (hu'_meas.const_smul K⁻¹) hidx_meas)).sub
        ((measurable_of_countable (fun k : ℕ ↦ φ (q k))).comp hidx_meas)
    have hF_mono : Monotone F := fun N M hNM x ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hx : x ∈ A R
      · simp only [indicator_of_mem hx]
        exact monotone_val_bestIdx φ q _ hNM
      · simp [indicator_of_notMem hx]
    have hF_sup : ∀ x, (⨆ N, F N x) =
        ENNReal.ofReal ((A R).indicator (fun z ↦ realGConj φ (K⁻¹ • u' z)) x) := by
      intro x
      by_cases hx : x ∈ A R
      · simp only [F, indicator_of_mem hx]
        have htend : Tendsto (fun N ↦ ENNReal.ofReal
            (⟪K⁻¹ • u' x, q (bestIdx φ q N (K⁻¹ • u' x))⟫_ℝ -
              φ (q (bestIdx φ q N (K⁻¹ • u' x))))) atTop
            (𝓝 (ENNReal.ofReal (realGConj φ (K⁻¹ • u' x)))) :=
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp
            (tendsto_val_bestIdx hφ hφ_conj hq_dense _)
        have hF_x_mono : Monotone (fun N ↦ ENNReal.ofReal
            (⟪K⁻¹ • u' x, q (bestIdx φ q N (K⁻¹ • u' x))⟫_ℝ -
              φ (q (bestIdx φ q N (K⁻¹ • u' x))))) := fun N M hNM ↦
          ENNReal.ofReal_le_ofReal (monotone_val_bestIdx φ q _ hNM)
        exact tendsto_nhds_unique (tendsto_atTop_iSup hF_x_mono) htend
      · simp [F, indicator_of_notMem hx]
    have hsup_int : (⨆ N, ∫⁻ x, F N x ∂μ) =
        ∫⁻ x, ENNReal.ofReal ((A R).indicator (fun z ↦ realGConj φ (K⁻¹ • u' z)) x) ∂μ := by
      rw [← lintegral_iSup hF_meas hF_mono]
      exact lintegral_congr hF_sup
    rw [← hsup_int]
    exact iSup_le fun N ↦ hstep R N
  let G : ℕ → α → ℝ≥0∞ := fun R x ↦
    ENNReal.ofReal ((A R).indicator (fun z ↦ realGConj φ (K⁻¹ • u' z)) x)
  have hG_meas : ∀ R, Measurable (G R) := fun R ↦
    ENNReal.measurable_ofReal.comp
      ((hφ_conj.continuous.measurable.comp (hu'_meas.const_smul K⁻¹)).indicator (hA_meas R))
  have hA_mono : Monotone A := fun R₁ R₂ hR ↦
    Set.inter_subset_inter (monotone_spanningSets μ hR) fun z hz ↦
      show ‖u' z‖ ≤ (R₂ : ℝ) from le_trans hz (Nat.cast_le.2 hR)
  have hG_mono : Monotone G := fun R₁ R₂ hR x ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hx₁ : x ∈ A R₁
    · simp [indicator_of_mem hx₁, indicator_of_mem (hA_mono hR hx₁)]
    · by_cases hx₂ : x ∈ A R₂
      · simp only [indicator_of_notMem hx₁, indicator_of_mem hx₂]
        exact hφ_conj.nonneg _
      · simp [indicator_of_notMem hx₁, indicator_of_notMem hx₂]
  have hA_union : (⋃ R, A R) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, A, Set.mem_inter_iff, Set.mem_ofPred_eq]
    obtain ⟨R₁, hR₁⟩ := Set.mem_iUnion.1 (iUnion_spanningSets μ ▸ Set.mem_univ x)
    obtain ⟨R₂, hR₂⟩ := exists_nat_ge ‖u' x‖
    exact ⟨max R₁ R₂, monotone_spanningSets μ (le_max_left _ _) hR₁,
      hR₂.trans (Nat.cast_le.2 (le_max_right _ _))⟩
  have hG_sup : ∀ x, (⨆ R, G R x) = ENNReal.ofReal (realGConj φ (K⁻¹ • u' x)) := by
    intro x
    obtain ⟨R₀, hR₀⟩ := Set.mem_iUnion.1 (hA_union ▸ Set.mem_univ x)
    refine le_antisymm (iSup_le fun R ↦ ENNReal.ofReal_le_ofReal ?_) ?_
    · by_cases hx : x ∈ A R
      · simp [indicator_of_mem hx]
      · simp only [indicator_of_notMem hx]
        exact hφ_conj.nonneg _
    · have hval : G R₀ x = ENNReal.ofReal (realGConj φ (K⁻¹ • u' x)) := by
        simp [G, indicator_of_mem hR₀]
      rw [← hval]
      exact le_iSup (fun R ↦ G R x) R₀
  have hcongr_mod : anisoModular (realGConj φ) (fun x ↦ K⁻¹ • u x) μ =
      anisoModular (realGConj φ) (fun x ↦ K⁻¹ • u' x) μ :=
    anisoModular_congr_ae (hu_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hcongr_mod, anisoModular_apply, ← lintegral_congr hG_sup, lintegral_iSup hG_meas hG_mono]
  exact iSup_le hstep_R

/-- **Ruf's dual membership characterization**: if `u : α → E` is `AEStronglyMeasurable` on a
$\sigma$-finite measure space and pairs continuously against bounded test functions `ψ ∈ L^∞(μ)`
with respect to the `L^φ` Luxemburg norm, then `MemAnisoOrlicz (realGConj φ) u μ`. -/
theorem memAnisoOrlicz_realGConj_of_abs_integral_inner_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ : E → ℝ} (hφ : IsRealGFunction φ)
    (hφ_conj : IsRealGFunction (realGConj φ)) {μ : Measure α} [SigmaFinite μ] {u : α → E}
    (hu : AEStronglyMeasurable u μ) {K : ℝ} (hK : 0 < K)
    (hbdd : ∀ ψ : α → E, AEStronglyMeasurable ψ μ → MemLp ψ ∞ μ →
      |∫ x, ⟪u x, ψ x⟫_ℝ ∂μ| ≤ K * anisoLuxemburgNorm φ ψ μ) :
    MemAnisoOrlicz (realGConj φ) u μ := by
  have hmod := anisoModular_realGConj_inv_smul_le_one hφ hφ_conj hu hK hbdd
  have he := (anisoELuxemburgNorm_le_ofReal_iff hφ_conj hu hK).2 hmod
  exact memAnisoOrlicz_iff.2 ⟨hu, he.trans_lt ENNReal.ofReal_lt_top⟩

/-- **Ruf's dual Luxemburg norm bound**: under the pairing bound
`|∫ ⟪u, ψ⟫ dμ| ≤ K * ‖ψ‖_{L^φ}` for all `ψ ∈ L^∞(μ)`, the conjugate Luxemburg norm satisfies
`anisoLuxemburgNorm (realGConj φ) u μ ≤ K`. -/
theorem anisoLuxemburgNorm_realGConj_le_of_abs_integral_inner_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ : E → ℝ}
    (hφ : IsRealGFunction φ) (hφ_conj : IsRealGFunction (realGConj φ)) {μ : Measure α}
    [SigmaFinite μ] {u : α → E} (hu : AEStronglyMeasurable u μ) {K : ℝ} (hK : 0 < K)
    (hbdd : ∀ ψ : α → E, AEStronglyMeasurable ψ μ → MemLp ψ ∞ μ →
      |∫ x, ⟪u x, ψ x⟫_ℝ ∂μ| ≤ K * anisoLuxemburgNorm φ ψ μ) :
    anisoLuxemburgNorm (realGConj φ) u μ ≤ K := by
  have hmod := anisoModular_realGConj_inv_smul_le_one hφ hφ_conj hu hK hbdd
  have he := (anisoELuxemburgNorm_le_ofReal_iff hφ_conj hu hK).2 hmod
  rw [anisoLuxemburgNorm_apply]
  simpa [hK.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top he

end DualNormCharacterization

section PeriodicSobolevNormEquiv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {φ : E → ℝ} [hφ : Fact (IsRealGFunction φ)] {T : ℝ}

/-- **Equivalent norm on periodic anisotropic Orlicz–Sobolev spaces**: for `0 < T`, the full
Sobolev norm `‖(u : AnisoOrliczSobolev E φ T)‖` on `AnisoOrliczSobolevPeriodic E φ T` is
equivalent to `‖intervalMean T u‖ + ‖(u : AnisoOrliczSobolev E φ T).derivOrlicz‖`. -/
theorem anisoOrliczSobolevPeriodic_norm_equiv (hT : 0 < T) :
    ∃ C > (0 : ℝ), ∀ u : AnisoOrliczSobolevPeriodic E φ T,
      ‖intervalMean T (u : AnisoOrliczSobolev E φ T)‖ +
        ‖(u : AnisoOrliczSobolev E φ T).derivOrlicz‖ ≤
        C * ‖(u : AnisoOrliczSobolev E φ T)‖ ∧
      ‖(u : AnisoOrliczSobolev E φ T)‖ ≤
        C * (‖intervalMean T (u : AnisoOrliczSobolev E φ T)‖ +
          ‖(u : AnisoOrliczSobolev E φ T).derivOrlicz‖) := by
  obtain ⟨C_sup, _, hsup⟩ := AnisoOrliczSobolev.norm_apply_le (E := E) (φ := φ) hT
  obtain ⟨C_PW, _, hpw⟩ := aniso_poincare_wirtinger_norm_le hφ.out
  obtain ⟨δ, hδ, M, hM⟩ := hφ.out.exists_bdd_nhds_zero
  set K₁ : ℝ := δ⁻¹ * (max M 0 * T + 1)
  set A₁ : ℝ := max 1 (C_PW * max T 1)
  refine ⟨max (C_sup + 1) (K₁ * A₁ + 1), by positivity, fun u ↦ ?_⟩
  let v : AnisoOrliczSobolev E φ T := u.val
  have hmean_le : ‖intervalMean T v‖ ≤ C_sup * ‖v‖ := by
    rw [intervalMean_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hT),
      intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
    have hv_norm_int : IntegrableOn (fun s ↦ ‖v s‖) (Set.Ioo 0 T) :=
      (v.continuous.norm.intervalIntegrable 0 T).1.mono_set Set.Ioo_subset_Ioc_self
    calc T⁻¹ * ‖∫ s in Set.Ioo 0 T, v s‖
        ≤ T⁻¹ * ∫ s in Set.Ioo 0 T, ‖v s‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.2 hT.le)
      _ ≤ T⁻¹ * ∫ _ in Set.Ioo 0 T, C_sup * ‖v‖ :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_on
            hv_norm_int (integrableOn_const (hs := by simp))
            measurableSet_Ioo fun s hs ↦ hsup v (Set.Ioo_subset_Icc_self hs))
            (inv_nonneg.2 hT.le)
      _ = C_sup * ‖v‖ := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
            ENNReal.toReal_ofReal hT.le]
          field_simp [hT.ne']
  have hderiv_le : ‖v.derivOrlicz‖ ≤ ‖v‖ := by
    rw [AnisoOrliczSobolev.norm_eq_of_pos hT]
    exact le_add_of_nonneg_left (anisoLuxemburgNorm_nonneg _ _ _)
  refine ⟨?_, ?_⟩
  · calc ‖intervalMean T v‖ + ‖v.derivOrlicz‖
        ≤ C_sup * ‖v‖ + ‖v‖ := add_le_add hmean_le hderiv_le
      _ = (C_sup + 1) * ‖v‖ := by ring
      _ ≤ max (C_sup + 1) (K₁ * A₁ + 1) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v)
  · set S : ℝ := ‖intervalMean T v‖ + ‖v.derivOrlicz‖
    have hS_nn : 0 ≤ S := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hv_pt : ∀ t ∈ Set.Ioo 0 T, ‖v t‖ ≤ A₁ * S := by
      intro t ht
      have hosc := hpw T hT v v.derivOrlicz (AnisoOrliczSpace.memAnisoOrlicz v.derivOrlicz)
        (fun s hs ↦ v.ftc_apply hs) t (Set.Ioo_subset_Icc_self ht)
      rw [intervalOscillation_apply] at hosc
      have htri : ‖v t‖ ≤ ‖intervalMean T v‖ + ‖v t - intervalMean T v‖ := by
        simpa using norm_add_le (intervalMean T v) (v t - intervalMean T v)
      calc ‖v t‖ ≤ ‖intervalMean T v‖ + C_PW * max T 1 * ‖v.derivOrlicz‖ :=
            htri.trans (add_le_add le_rfl hosc)
        _ ≤ A₁ * ‖intervalMean T v‖ + A₁ * ‖v.derivOrlicz‖ := by
            refine add_le_add ?_ ?_
            · exact le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)
            · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
        _ = A₁ * S := by dsimp [S]; ring
    have hv_lux : anisoLuxemburgNorm φ (fun t ↦ v t) (volume.restrict (Set.Ioo 0 T)) ≤
        K₁ * (A₁ * S) := by
      rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
      · have hae : (fun t ↦ v t) =ᵐ[volume.restrict (Set.Ioo 0 T)] 0 :=
          ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦
            norm_le_zero_iff.1 ((hv_pt t ht).trans (by rw [← hS0, mul_zero]))
        rw [anisoLuxemburgNorm_congr_ae hae, anisoLuxemburgNorm_zero hφ.out.map_zero,
          ← hS0, mul_zero, mul_zero]
      · set R : ℝ := A₁ * S
        have hR_pos : 0 < R := by positivity
        set lam : ℝ := K₁ * R
        have hlam_pos : 0 < lam := by positivity
        set s : ℝ := (max M 0 * T + 1)⁻¹
        have hs_pos : 0 < s := by positivity
        have hs_le_one : s ≤ 1 := (inv_le_one₀ (by positivity)).2 (by nlinarith [le_max_right M 0])
        have hmod : anisoModular φ (fun t ↦ lam⁻¹ • v t) (volume.restrict (Set.Ioo 0 T)) ≤ 1 := by
          rw [anisoModular_apply]
          have hpt : ∀ t ∈ Set.Ioo 0 T,
              ENNReal.ofReal (φ (lam⁻¹ • v t)) ≤ ENNReal.ofReal (s * max M 0) := by
            intro t ht
            have hn : ‖(R * δ⁻¹)⁻¹ • v t‖ ≤ δ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
                inv_mul_le_iff₀ (by positivity)]
              linarith [hv_pt t ht, show R * δ⁻¹ * δ = R by field_simp [hδ.ne']]
            have hrew : lam⁻¹ • v t = s • ((R * δ⁻¹)⁻¹ • v t) := by
              rw [smul_smul]; congr 1; dsimp [lam, K₁, s]; field_simp [hδ.ne', hR_pos.ne']
            refine ENNReal.ofReal_le_ofReal ?_
            rw [hrew]
            exact (hφ.out.smul_le_of_le_one hs_pos.le hs_le_one _).trans
              (mul_le_mul_of_nonneg_left ((hM _ hn).trans (le_max_left M 0)) hs_pos.le)
          calc ∫⁻ t in Set.Ioo 0 T, ENNReal.ofReal (φ (lam⁻¹ • v t))
              ≤ ∫⁻ _ in Set.Ioo 0 T, ENNReal.ofReal (s * max M 0) :=
                setLIntegral_mono' measurableSet_Ioo hpt
            _ = ENNReal.ofReal (s * max M 0) * volume (Set.Ioo 0 T) := setLIntegral_const _ _
            _ = ENNReal.ofReal (s * (max M 0 * T)) := by
                rw [Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (by positivity), mul_assoc]
            _ ≤ 1 := ENNReal.ofReal_le_one.2 (by
                dsimp [s]; rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]; linarith)
        have he : anisoELuxemburgNorm φ (fun t ↦ v t) (volume.restrict (Set.Ioo 0 T)) ≤
            ENNReal.ofReal lam :=
          (anisoELuxemburgNorm_le_ofReal_iff hφ.out
            (v.continuous.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
            hlam_pos).2 hmod
        rw [anisoLuxemburgNorm_apply]
        simpa [hlam_pos.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top he
    rw [AnisoOrliczSobolev.norm_eq_of_pos hT]
    calc anisoLuxemburgNorm φ (fun t ↦ v t) (volume.restrict (Set.Ioo 0 T)) + ‖v.derivOrlicz‖
        ≤ K₁ * (A₁ * S) + S :=
          add_le_add hv_lux (le_add_of_nonneg_left (norm_nonneg _))
      _ = (K₁ * A₁ + 1) * S := by ring
      _ ≤ max (C_sup + 1) (K₁ * A₁ + 1) * S :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hS_nn

end PeriodicSobolevNormEquiv

end

end MeasureTheory
