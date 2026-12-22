module

public import PaperLib.Analysis.UnconditionalBasisRigidity.PittGeneral
public import PaperLib.Analysis.UnconditionalBasisRigidity.Subprojective

import Mathlib.Topology.Metrizable.Uniformity
import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Analysis.Normed.Lp.Basis
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Analysis.Normed.Module.Bases.Dual.Basic
import TauCeti.Analysis.Normed.Module.Bases.Reflexive
import TauCeti.Analysis.Normed.Module.Bases.Unconditional
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basis

/-!
# Sobczyk's Theorem, Finol–Wójtowicz `ℓ¹`-Complementation, and James's `C₀`/`ℓ¹` Reflexivity

This module proves four foundational structural results for Banach spaces over `ℝ` or `ℂ`:

1. **Sobczyk's theorem (Veech's metric weak-* proof, 1971)**
   (`Submodule.closedComplemented_of_continuousLinearEquiv_zeroAtInfty`,
   `Submodule.exists_retraction_norm_le_of_continuousLinearEquiv_zeroAtInfty`): every subspace
   `M ≤ E` of a separable normed space `E` over `ℝ` or `ℂ` that is continuously linearly
   isomorphic to `C₀(ℕ, 𝕜)` is topologically complemented in `E`, via a continuous linear
   retraction of operator norm at most `2 * ‖e‖ * ‖e⁻¹‖`.
2. **Finol–Wójtowicz `ℓ¹`-complementation theorem (2008)**
   (`UnconditionalSchauderBasis.exists_closedComplemented_equiv_lp_one`): in any Banach space `X`
   over `ℝ` or `ℂ` admitting an `ℕ`-indexed unconditional Schauder basis, if `X` contains a
   subspace isomorphic to `ℓ^1(ℕ, 𝕜)`, then `X` contains a complemented closed subspace
   isomorphic to `ℓ^1(ℕ, 𝕜)`.
3. **James's `C₀`/`ℓ¹` unconditional-basis reflexivity theorem (1950)**
   (`UnconditionalSchauderBasis.surjective_inclusionInDoubleDual_of_no_zeroAtInfty_no_lp_one`,
   `UnconditionalSchauderBasis.surjective_inclusionInDoubleDual_iff_no_zeroAtInfty_no_lp_one`,
   `UnconditionalSchauderBasis.surjective_inclusionInDoubleDual_of_no_complemented_zeroAtInfty`,
   `UnconditionalSchauderBasis.surjective_inclusionInDoubleDual_iff_no_complemented_zeroAtInfty`,
   `NormedSpace.surjective_inclusionInDoubleDual_of_unconditionalBasis_of_no_proper_equiv`): a
   Banach space `X` over `ℝ` or `ℂ` with an `ℕ`-indexed unconditional Schauder basis is reflexive
   if and only if no closed subspace (equivalently, no complemented closed subspace) of `X` is
   isomorphic to `C₀(ℕ, 𝕜)` or `ℓ^1(ℕ, 𝕜)`; in particular, any Banach space with an `ℕ`-indexed
   unconditional basis that is not isomorphic to any proper closed subspace of itself is
   reflexive.
4. **Pairwise total incomparability of `{ℓ^p(ℕ, 𝕜) : 1 ≤ p < ∞} ∪ {C₀(ℕ, 𝕜)}`**
   (`lp.moduleFinite_of_closed_of_embed_of_ne`,
   `ZeroAtInftyContinuousMap.moduleFinite_of_closed_of_embed_lp`,
   `lp.moduleFinite_of_closed_of_embed_zeroAtInfty`): combining Pełczyński's subprojectivity
   theorem with Pitt's compactness theorem, no closed infinite-dimensional subspace of any member
   of `{ℓ^p(ℕ, 𝕜) : 1 ≤ p < ∞} ∪ {C₀(ℕ, 𝕜)}` admits a bounded-below continuous linear operator into
   any distinct member of the family.

## Main declarations

- `GeneralSchauderBasis.separableSpace`
- `Submodule.exists_retraction_norm_le_of_continuousLinearEquiv_zeroAtInfty`,
  `Submodule.closedComplemented_of_continuousLinearEquiv_zeroAtInfty`
- `UnconditionalSchauderBasis.exists_closedComplemented_equiv_lp_one_of_not_isShrinking`,
  `UnconditionalSchauderBasis.exists_closedComplemented_equiv_lp_one`,
  `UnconditionalSchauderBasis.exists_closed_equiv_zeroAtInfty_of_not_isBoundedlyComplete`
- `UnconditionalSchauderBasis.surjective_inclusionInDoubleDual_of_no_zeroAtInfty_no_lp_one`,
  `UnconditionalSchauderBasis.surjective_inclusionInDoubleDual_iff_no_zeroAtInfty_no_lp_one`,
  `UnconditionalSchauderBasis.surjective_inclusionInDoubleDual_of_no_complemented_zeroAtInfty`,
  `UnconditionalSchauderBasis.surjective_inclusionInDoubleDual_iff_no_complemented_zeroAtInfty`,
  `NormedSpace.surjective_inclusionInDoubleDual_of_unconditionalBasis_of_no_proper_equiv`
- `lp.moduleFinite_of_closed_of_embed_of_ne`,
  `ZeroAtInftyContinuousMap.moduleFinite_of_closed_of_embed_lp`,
  `lp.moduleFinite_of_closed_of_embed_zeroAtInfty`

## References

* Sanne ter Horst, Niels Jakob Laustsen, *Equivalence after extension and Schur coupling for
  Fredholm operators on Banach spaces*, arXiv:2210.16926 (2022) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter Finset Function Metric NormedSpace Set Topology
open scoped BigOperators ENNReal NNReal lp ZeroAtInfty ComplexConjugate

/-! ### Section 1: Separability from Countable Generalized Schauder Bases -/

namespace GeneralSchauderBasis

/-- Any normed space over a separable scalar field admitting a countable generalized Schauder
basis with nontrivial summation filter is separable. -/
theorem separableSpace {β 𝕜 X : Type*} [Countable β] [NontriviallyNormedField 𝕜]
    [TopologicalSpace.SeparableSpace 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {L : SummationFilter β} [L.NeBot] (b : GeneralSchauderBasis β 𝕜 X L) :
    TopologicalSpace.SeparableSpace X := by
  rw [← TopologicalSpace.isSeparable_univ_iff]
  have hrange : TopologicalSpace.IsSeparable (Set.range b) :=
    Set.Countable.isSeparable (Set.countable_range b)
  exact (hrange.span (R := 𝕜)).closure.mono (by rw [b.dense_span.closure_eq])

end GeneralSchauderBasis

/-! ### Section 2: Sobczyk's Theorem via Veech's Metric Weak-* Proof (`thm:ubr-sobczyk`) -/

section Sobczyk

/-- **Sobczyk's Theorem (quantitative Veech bound)**: if `E` is a separable normed space over `ℝ`
or `ℂ` and `e : M ≃L[𝕜] C₀(ℕ, 𝕜)` is a continuous linear equivalence on a subspace `M ≤ E`, then
there exists a continuous linear retraction `P : E →L[𝕜] M` (`∀ m : M, P m = m`) with
`‖P‖ ≤ 2 * ‖(e : M →L[𝕜] C₀(ℕ, 𝕜))‖ * ‖(e.symm : C₀(ℕ, 𝕜) →L[𝕜] M)‖`. -/
theorem Submodule.exists_retraction_norm_le_of_continuousLinearEquiv_zeroAtInfty
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [TopologicalSpace.SeparableSpace E] {M : Submodule 𝕜 E} (e : M ≃L[𝕜] C₀(ℕ, 𝕜)) :
    ∃ P : E →L[𝕜] M, (∀ m : M, P m = m) ∧
      ‖P‖ ≤ 2 * ‖(e : M →L[𝕜] C₀(ℕ, 𝕜))‖ * ‖(e.symm : C₀(ℕ, 𝕜) →L[𝕜] M)‖ := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  set C : ℝ := ‖(e : M →L[𝕜] C₀(ℕ, 𝕜))‖
  have hC : 0 ≤ C := norm_nonneg _
  let φ : ℕ → StrongDual 𝕜 M :=
    fun n ↦ (ZeroAtInftyContinuousMap.evalCLM 𝕜 n).comp (e : M →L[𝕜] C₀(ℕ, 𝕜))
  have hφ_norm (n : ℕ) : ‖φ n‖ ≤ C := by
    refine ContinuousLinearMap.opNorm_le_bound _ hC fun m ↦ ?_
    simpa [φ] using (ZeroAtInftyContinuousMap.norm_coe_le_norm (e m) n).trans
      ((e : M →L[𝕜] C₀(ℕ, 𝕜)).le_opNorm m)
  choose f hf_ext hf_norm using fun n ↦ exists_extension_norm_eq M (φ n)
  have hf_le (n : ℕ) : ‖f n‖ ≤ C := (hf_norm n).le.trans (hφ_norm n)
  let K : Set (WeakDual 𝕜 E) := WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 C
  have hK_compact : IsCompact K := WeakDual.isCompact_closedBall 0 C
  have : TopologicalSpace.MetrizableSpace K := WeakDual.metrizable_of_isCompact 𝕜 E K hK_compact
  let _ : MetricSpace K := TopologicalSpace.metrizableSpaceMetric K
  let H : Set K := {g : K | ∀ m : M, (g : WeakDual 𝕜 E) (m : E) = 0}
  have hH_closed : IsClosed H := by
    have : H = ⋂ m : M, {g : K | (g : WeakDual 𝕜 E) (m : E) = 0} := by ext g; simp [H]
    rw [this]
    exact isClosed_iInter fun m ↦
      isClosed_eq (WeakDual.continuous_eval continuous_subtypeVal (m : E)) continuous_const
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
  have hH_compact : IsCompact H := hH_closed.isCompact
  have heval_cont (x : E) : Continuous (fun g : K ↦ (g : WeakDual 𝕜 E) x) :=
    WeakDual.continuous_eval continuous_subtypeVal x
  let fk : ℕ → K := fun n ↦ ⟨StrongDual.toWeakDual (f n), by
    simpa [K, Metric.mem_closedBall, dist_zero_right] using hf_le n⟩
  have hH_ne : H.Nonempty := ⟨⟨0, by simp [K, hC]⟩, fun _ ↦ rfl⟩
  choose hk hhk_mem hhk_dist using fun n ↦ hH_compact.exists_infDist_eq_dist hH_ne (fk n)
  have hinf_tendsto : Tendsto (fun n ↦ Metric.infDist (fk n) H) atTop (𝓝 0) := by
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot; push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    have hex_step (k : ℕ) : ∃ n ≥ k, ε ≤ Metric.infDist (fk n) H := by
      obtain ⟨n, hnk, hdist⟩ := hfreq k
      rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hdist
      exact ⟨n, hnk, hdist⟩
    let σ : ℕ → ℕ := Nat.rec (hex_step 0).choose fun _ prev ↦ (hex_step (prev + 1)).choose
    have hσ_mono : StrictMono σ := strictMono_nat_of_lt_succ fun j ↦
      Nat.lt_of_succ_le (hex_step (σ j + 1)).choose_spec.1
    have hσ_ge (j : ℕ) : ε ≤ Metric.infDist (fk (σ j)) H := by
      cases j with
      | zero => exact (hex_step 0).choose_spec.2
      | succ j => exact (hex_step (σ j + 1)).choose_spec.2
    obtain ⟨g, ψ, hψ_mono, hψ_tend⟩ := CompactSpace.tendsto_subseq (fun j ↦ fk (σ j))
    have hgH : g ∈ H := fun m ↦ by
      have heval : Tendsto (fun j ↦ (fk (σ (ψ j)) : WeakDual 𝕜 E) (m : E)) atTop
          (𝓝 ((g : WeakDual 𝕜 E) (m : E))) :=
        (heval_cont (m : E)).tendsto g |>.comp hψ_tend
      have heq (j : ℕ) : (fk (σ (ψ j)) : WeakDual 𝕜 E) (m : E) = e m (σ (ψ j)) := by
        change f (σ (ψ j)) m = e m (σ (ψ j))
        simpa [φ] using hf_ext (σ (ψ j)) m
      simp_rw [heq] at heval
      have hnull : Tendsto (fun j ↦ e m (σ (ψ j))) atTop (𝓝 0) :=
        (Nat.cofinite_eq_atTop ▸ (e m).tendsto_cofinite : Tendsto (e m) atTop (𝓝 0)).comp
          (hσ_mono.comp hψ_mono).tendsto_atTop
      exact tendsto_nhds_unique heval hnull
    have hdist_tend : Tendsto (fun j ↦ dist (fk (σ (ψ j))) g) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hψ_tend
    obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hdist_tend ε hε
    have hlt : dist (fk (σ (ψ J))) g < ε := by
      simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hJ J le_rfl
    have hle : Metric.infDist (fk (σ (ψ J))) H ≤ dist (fk (σ (ψ J))) g :=
      Metric.infDist_le_dist_of_mem hgH
    linarith [hσ_ge (ψ J)]
  have hdist_hk : Tendsto (fun n ↦ dist (fk n) (hk n)) atTop (𝓝 0) := by
    simpa only [hhk_dist] using hinf_tendsto
  let h : ℕ → StrongDual 𝕜 E := fun n ↦ WeakDual.toStrongDual (hk n : WeakDual 𝕜 E)
  let ψ : ℕ → StrongDual 𝕜 E := fun n ↦ f n - h n
  have hψ_norm (n : ℕ) : ‖ψ n‖ ≤ 2 * C := by
    have hh_mem : WeakDual.toStrongDual (hk n : WeakDual 𝕜 E) ∈ Metric.closedBall 0 C :=
        (hk n).property
    have hh_le : ‖h n‖ ≤ C := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hh_mem
    linarith [norm_sub_le (f n) (h n), hf_le n]
  have hψ_mem (n : ℕ) (m : M) : ψ n (m : E) = e m n := by
    have hh0 : h n (m : E) = 0 := hhk_mem n m
    simp [ψ, hf_ext n m, hh0, φ]
  have hψ_null (x : E) : Tendsto (fun n ↦ ψ n x) cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop]
    have huc : UniformContinuous (fun g : K ↦ (g : WeakDual 𝕜 E) x) :=
      CompactSpace.uniformContinuous_of_continuous (heval_cont x)
    rw [Metric.uniformContinuous_iff] at huc
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hucδ⟩ := huc ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdist_hk δ hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdn : dist (fk n) (hk n) < δ := by
      simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hN n hn
    have hval : dist ((fk n : WeakDual 𝕜 E) x) ((hk n : WeakDual 𝕜 E) x) < ε := hucδ hdn
    simpa [ψ, fk, h, dist_eq_norm] using hval
  let Tlin : E →ₗ[𝕜] C₀(ℕ, 𝕜) :=
    { toFun := fun x ↦ ZeroAtInftyContinuousMap.mkOfDiscrete (fun n ↦ ψ n x) (hψ_null x)
      map_add' := fun x y ↦ by ext n; simp [map_add]
      map_smul' := fun c x ↦ by ext n; simp [map_smul] }
  let T : E →L[𝕜] C₀(ℕ, 𝕜) := Tlin.mkContinuous (2 * C) fun x ↦
    (ZeroAtInftyContinuousMap.norm_le (by positivity)).2 fun n ↦ by
      simpa [Tlin] using
        ((ψ n).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hψ_norm n) (norm_nonneg x))
  have hT_norm : ‖T‖ ≤ 2 * C := Tlin.mkContinuous_norm_le (by positivity) _
  have hT_mem (m : M) : T (m : E) = e m := by
    ext n; simpa [T, Tlin] using hψ_mem n m
  let P : E →L[𝕜] M := (e.symm : C₀(ℕ, 𝕜) →L[𝕜] M).comp T
  refine ⟨P, fun m ↦ by simp [P, hT_mem m], ?_⟩
  calc ‖P‖ ≤ ‖(e.symm : C₀(ℕ, 𝕜) →L[𝕜] M)‖ * ‖T‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖(e.symm : C₀(ℕ, 𝕜) →L[𝕜] M)‖ * (2 * C) :=
        mul_le_mul_of_nonneg_left hT_norm (norm_nonneg _)
    _ = 2 * C * ‖(e.symm : C₀(ℕ, 𝕜) →L[𝕜] M)‖ := by ring

/-- **Sobczyk's Theorem**: every subspace `M` of a separable normed space `E` over `ℝ` or `ℂ`
that is continuously linearly isomorphic to `C₀(ℕ, 𝕜)` is topologically complemented in `E`. -/
theorem Submodule.closedComplemented_of_continuousLinearEquiv_zeroAtInfty
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [TopologicalSpace.SeparableSpace E] {M : Submodule 𝕜 E} (e : M ≃L[𝕜] C₀(ℕ, 𝕜)) :
    M.ClosedComplemented := by
  obtain ⟨P, hP, _⟩ := Submodule.exists_retraction_norm_le_of_continuousLinearEquiv_zeroAtInfty e
  exact ⟨P, hP⟩

end Sobczyk

/-! ### Section 3: Finol–Wójtowicz `ℓ¹`-Complementation (`thm:ubr-finol-wojtowicz`) -/

section FinolWojtowicz

private lemma not_isShrinking_of_embed_lp_one {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (b : SchauderBasis 𝕜 X) {M₀ : Submodule 𝕜 X} (e₀ : M₀ ≃L[𝕜] ℓ^1(ℕ, 𝕜)) :
    ¬ b.IsShrinking := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  intro hsh
  let x : ℕ → X := fun n ↦ (e₀.symm (lp.single 1 n (1 : 𝕜)) : X)
  let C : ℝ := ‖(e₀.symm : ℓ^1(ℕ, 𝕜) →L[𝕜] M₀)‖
  have hx_norm (n : ℕ) : ‖x n‖ ≤ C := by
    simpa [x, C, lp.norm_single zero_lt_one] using
      (e₀.symm : ℓ^1(ℕ, 𝕜) →L[𝕜] M₀).le_opNorm (lp.single 1 n (1 : 𝕜))
  let R : ℕ → ℝ := fun i ↦ ‖b.coord i‖ * C
  let K : ℕ → Type _ := fun i ↦ Metric.closedBall (0 : 𝕜) (R i)
  let seqK : ℕ → ∀ i, K i := fun n i ↦ ⟨b.coord i (x n), by
    simpa [Metric.mem_closedBall, dist_zero_right, R] using
      ((b.coord i).le_opNorm (x n)).trans
        (mul_le_mul_of_nonneg_left (hx_norm n) (norm_nonneg _))⟩
  obtain ⟨a, σ, hσ_mono, hσ_tend⟩ := CompactSpace.tendsto_subseq seqK
  have hcoord_tend (i : ℕ) : Tendsto (fun k ↦ b.coord i (x (σ k))) atTop (𝓝 (a i : 𝕜)) := by
    have hcont : Continuous (fun g : ∀ j, K j ↦ (g i : 𝕜)) :=
      continuous_subtypeVal.comp (continuous_apply i)
    exact (hcont.tendsto a).comp hσ_tend
  let d : ℕ → X := fun k ↦ x (σ (2 * k)) - x (σ (2 * k + 1))
  have hd_coord (i : ℕ) : Tendsto (fun k ↦ b.coord i (d k)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ b.coord i (x (σ (2 * k)))) atTop (𝓝 (a i : 𝕜)) :=
      (hcoord_tend i).comp
        (strictMono_id.const_mul zero_lt_two : StrictMono fun k : ℕ ↦ 2 * k).tendsto_atTop
    have h2 : Tendsto (fun k ↦ b.coord i (x (σ (2 * k + 1)))) atTop (𝓝 (a i : 𝕜)) :=
      (hcoord_tend i).comp ((StrictMono.tendsto_atTop) fun k₁ k₂ hlt ↦ by omega)
    simpa [d, map_sub, sub_self] using h1.sub h2
  have hd_proj (N : ℕ) : Tendsto (fun k ↦ b.proj N (d k)) atTop (𝓝 0) := by
    simp only [SchauderBasis.proj_apply]
    induction N with
    | zero => simp
    | succ N ih =>
      simp_rw [Finset.sum_range_succ]
      simpa using ih.add ((hd_coord N).smul_const (b N))
  classical
  let w : ℓ^∞(ℕ, 𝕜) := ⟨fun n ↦ if n ∈ Set.range (fun k ↦ σ (2 * k)) then 1 else 0,
    memℓp_infty ⟨1, by
      rintro _ ⟨n, rfl⟩
      dsimp only
      by_cases hn : n ∈ Set.range (fun k ↦ σ (2 * k)) <;> simp [hn]⟩⟩
  let φ₀ : StrongDual 𝕜 M₀ :=
    (lp.dualEquiv 𝕜 ℕ ∞ 1 ENNReal.one_ne_top w).comp (e₀ : M₀ →L[𝕜] ℓ^1(ℕ, 𝕜))
  obtain ⟨F, hF_ext, _⟩ := exists_extension_norm_eq M₀ φ₀
  have hFx_even (k : ℕ) : F (x (σ (2 * k))) = 1 := by
    have h1 := hF_ext (e₀.symm (lp.single 1 (σ (2 * k)) 1))
    have h2 : φ₀ (e₀.symm (lp.single 1 (σ (2 * k)) 1)) = 1 := by
      simp only [φ₀, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply, lp.dualEquiv_apply_single, mul_one, w]
      exact ite_eq_left_iff.mpr fun hnot ↦ (hnot ⟨k, rfl⟩).elim
    exact h1.trans h2
  have hFx_odd (k : ℕ) : F (x (σ (2 * k + 1))) = 0 := by
    have h1 := hF_ext (e₀.symm (lp.single 1 (σ (2 * k + 1)) 1))
    have h2 : φ₀ (e₀.symm (lp.single 1 (σ (2 * k + 1)) 1)) = 0 := by
      simp only [φ₀, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply, lp.dualEquiv_apply_single, mul_one, w]
      refine ite_eq_right_iff.mpr ?_
      rintro ⟨j, hj⟩
      have := hσ_mono.injective hj
      omega
    exact h1.trans h2
  have hFd (k : ℕ) : F (d k) = 1 := by
    simp [d, map_sub, hFx_even k, hFx_odd k]
  have hF_tend := (b.isShrinking_iff_tendsto_comp_proj.mp hsh) F
  let B : ℝ := C + C
  have hd_norm (k : ℕ) : ‖d k‖ ≤ B :=
    (norm_sub_le _ _).trans (add_le_add (hx_norm _) (hx_norm _))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hF_tend (1 / (2 * (B + 1))) (by positivity)
  have hFN : ‖F.comp (b.proj N) - F‖ < 1 / (2 * (B + 1)) := by
    simpa [dist_eq_norm] using hN N le_rfl
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp ((F.continuous.tendsto 0).comp (hd_proj N))
    (1 / 4) (by norm_num)
  have hFK : ‖F (b.proj N (d K₀))‖ < 1 / 4 := by
    simpa [dist_eq_norm, map_zero] using hK₀ K₀ le_rfl
  have hdiff : ‖F (b.proj N (d K₀)) - F (d K₀)‖ ≤ 1 / 2 := by
    have hBp : (B + 1 : ℝ) ≠ 0 := by
      have : 0 ≤ C := norm_nonneg _; dsimp only [B]; linarith
    calc ‖(F.comp (b.proj N) - F) (d K₀)‖
        ≤ ‖F.comp (b.proj N) - F‖ * ‖d K₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (1 / (2 * (B + 1))) * (B + 1) :=
          mul_le_mul hFN.le ((hd_norm K₀).trans (by linarith)) (norm_nonneg _)
            (by have : 0 ≤ C := norm_nonneg _; dsimp only [B]; positivity)
      _ = 1 / 2 := by field_simp [hBp]
  have htri : (1 : ℝ) ≤ ‖F (b.proj N (d K₀))‖ + ‖F (b.proj N (d K₀)) - F (d K₀)‖ := by
    have h1 : ‖F (d K₀)‖ = 1 := by rw [hFd K₀, norm_one]
    have h2 : ‖F (d K₀)‖ ≤ ‖F (b.proj N (d K₀))‖ + ‖F (b.proj N (d K₀)) - F (d K₀)‖ := by
      nth_rw 1 [show F (d K₀) = F (b.proj N (d K₀)) - (F (b.proj N (d K₀)) - F (d K₀)) by abel]
      exact norm_sub_le _ _
    linarith
  linarith

/-- **Block `ℓ¹`-Complementation from Non-Shrinking Unconditional Basis**: if an `ℕ`-indexed
unconditional Schauder basis `b` of a Banach space `X` over `ℝ` or `ℂ` is not shrinking, then `X`
contains a complemented closed subspace linearly homeomorphic to `ℓ^1(ℕ, 𝕜)`. -/
theorem UnconditionalSchauderBasis.exists_closedComplemented_equiv_lp_one_of_not_isShrinking
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (b : UnconditionalSchauderBasis ℕ 𝕜 X) (hns : ¬ b.toSchauderBasis.IsShrinking) :
    ∃ N : Submodule 𝕜 X, N.ClosedComplemented ∧ Nonempty (N ≃L[𝕜] ℓ^1(ℕ, 𝕜)) := by
  classical
  rw [b.toSchauderBasis.isShrinking_iff_tendsto_comp_proj] at hns
  push Not at hns
  obtain ⟨f₀, hf₀_not⟩ := hns
  have hf₀_ne : f₀ ≠ 0 := fun h0 ↦ hf₀_not (by simp [h0])
  have hf₀_pos : 0 < ‖f₀‖ := norm_pos_iff.mpr hf₀_ne
  let f : StrongDual 𝕜 X := ((‖f₀‖ : ℝ) : 𝕜)⁻¹ • f₀
  have hf_norm : ‖f‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hf₀_pos, inv_mul_cancel₀ hf₀_pos.ne']
  have hf_not : ¬ Tendsto (fun n ↦ f.comp (b.toSchauderBasis.proj n)) atTop (𝓝 f) := fun ht ↦ by
    have h1 := ht.const_smul ((‖f₀‖ : ℝ) : 𝕜)
    have hscale : ((‖f₀‖ : ℝ) : 𝕜) • f = f₀ := by
      dsimp only [f]; rw [smul_smul, mul_inv_cancel₀ (mod_cast hf₀_pos.ne'), one_smul]
    have hfun : (fun n ↦ ((‖f₀‖ : ℝ) : 𝕜) • (f.comp (b.toSchauderBasis.proj n))) =
        fun n ↦ f₀.comp (b.toSchauderBasis.proj n) := by
      ext n x
      change ((‖f₀‖ : ℝ) : 𝕜) • f (b.toSchauderBasis.proj n x) = f₀ (b.toSchauderBasis.proj n x)
      rw [← smul_apply, hscale]
    rw [hfun, hscale] at h1
    exact hf₀_not h1
  rw [Metric.tendsto_atTop] at hf_not; push Not at hf_not
  obtain ⟨ε, hε, hfreq⟩ := hf_not
  set δ : ℝ := ε / 2
  have hδ : 0 < δ := by positivity
  have hstep (n : ℕ) : ∃ (n' : ℕ) (u : X), n < n' ∧
      b.proj (Finset.Ico n n') u = u ∧ f u = 1 ∧ 1 ≤ ‖u‖ ∧
      ‖u‖ ≤ (b.nnNormProjBound + 1) / δ := by
    obtain ⟨m₀, hm₀n, hdist⟩ := hfreq (n + 1)
    have hnm₀ : n < m₀ := by omega
    rw [dist_eq_norm, norm_sub_rev] at hdist
    have hnot_le : ¬ ‖f - f.comp (b.toSchauderBasis.proj m₀)‖ ≤ (3 / 4 : ℝ) * ε :=
      not_le.mpr (by linarith)
    rw [ContinuousLinearMap.opNorm_le_iff (by positivity)] at hnot_le; push Not at hnot_le
    obtain ⟨y₀, hy₀⟩ := hnot_le
    have hy₀_pos : 0 < ‖y₀‖ := by
      by_contra hle; simp [norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg y₀))] at hy₀
    let y : X := ((‖y₀‖ : ℝ) : 𝕜)⁻¹ • y₀
    have hy_norm : ‖y‖ = 1 := by
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hy₀_pos, inv_mul_cancel₀ hy₀_pos.ne']
    have hfy : (3 / 4 : ℝ) * ε < ‖(f - f.comp (b.toSchauderBasis.proj m₀)) y‖ := by
      rw [map_smul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hy₀_pos, inv_mul_eq_div,
        lt_div_iff₀ hy₀_pos]
      exact hy₀
    have htend : Tendsto (fun M ↦ f (b.proj (Finset.range M) y)) atTop (𝓝 (f y)) :=
      (f.continuous.tendsto y).comp
        (by simpa [GeneralSchauderBasis.proj_apply] using (b.expansion y).tendsto_sum_nat)
    obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp htend (ε / 4) (by positivity)
    let n' : ℕ := max (m₀ + 1) M₁
    have hm₀n' : m₀ < n' := lt_of_lt_of_le (Nat.lt_succ_self m₀) (le_max_left _ _)
    have hdistM : ‖f (b.proj (Finset.range n') y) - f y‖ < ε / 4 := by
      simpa [dist_eq_norm] using hM₁ n' (le_max_right _ _)
    let w : X := b.proj (Finset.Ico m₀ n') y
    have hw_eq : w = b.proj (Finset.range n') y - b.toSchauderBasis.proj m₀ y := by
      rw [UnconditionalSchauderBasis.toSchauderBasis_proj]
      simp only [w, GeneralSchauderBasis.proj_apply]
      have hdisj : Disjoint (Finset.range m₀) (Finset.Ico m₀ n') := by
        rw [Finset.disjoint_left]; intro i hi1 hi2
        rw [Finset.mem_range] at hi1; rw [Finset.mem_Ico] at hi2; omega
      have hsplit : Finset.range n' = Finset.range m₀ ∪ Finset.Ico m₀ n' := by
        ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
    have hfw : δ ≤ ‖f w‖ := by
      have h1 : f w = (f - f.comp (b.toSchauderBasis.proj m₀)) y +
          (f (b.proj (Finset.range n') y) - f y) := by
        rw [hw_eq, map_sub]; simp only [sub_apply, ContinuousLinearMap.comp_apply]; abel
      have htri : ‖(f - f.comp (b.toSchauderBasis.proj m₀)) y‖ ≤
          ‖f w‖ + ‖f (b.proj (Finset.range n') y) - f y‖ := by
        nth_rw 1 [show (f - f.comp (b.toSchauderBasis.proj m₀)) y =
          f w - (f (b.proj (Finset.range n') y) - f y) by rw [h1]; abel]
        exact norm_sub_le _ _
      dsimp only [δ]; linarith
    have hw_norm : ‖w‖ ≤ b.nnNormProjBound + 1 := by
      calc ‖w‖ ≤ b.nnNormProjBound * ‖y‖ :=
            (b.proj (Finset.Ico m₀ n')).le_of_opNorm_le (b.norm_proj_le_nnNormProjBound _) y
        _ ≤ b.nnNormProjBound + 1 := by rw [hy_norm, mul_one]; linarith
    have hfw_ne : f w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    let u : X := (f w)⁻¹ • w
    have hu_proj : b.proj (Finset.Ico n n') u = u := by
      have hsub : Finset.Ico m₀ n' ⊆ Finset.Ico n n' := fun i hi ↦ by
        rw [Finset.mem_Ico] at hi ⊢; omega
      have hw_proj : b.proj (Finset.Ico n n') w = w := by
        rw [GeneralSchauderBasis.proj_apply]
        have h1 : ∑ i ∈ Finset.Ico m₀ n', b.coord i w • b i =
            ∑ i ∈ Finset.Ico n n', b.coord i w • b i :=
          Finset.sum_subset hsub fun i _ hi2 ↦ by
            have hbi : b.coord i w = 0 := by
              simp [w, GeneralSchauderBasis.proj_apply, map_sum, b.ortho, Pi.single_apply, hi2]
            rw [hbi, zero_smul]
        have h2 : ∑ i ∈ Finset.Ico m₀ n', b.coord i w • b i = w := by
          dsimp only [w]
          rw [GeneralSchauderBasis.proj_apply]
          exact Finset.sum_congr rfl fun i hi ↦ by rw [b.coord_sum _ hi]
        exact h1.symm.trans h2
      simp [u, map_smul, hw_proj]
    have hfu : f u = 1 := by
      simp only [u, map_smul, smul_eq_mul]
      exact inv_mul_cancel₀ hfw_ne
    have hu_ge : 1 ≤ ‖u‖ := by
      have h1 := f.le_opNorm u
      rwa [hfu, norm_one, hf_norm, one_mul] at h1
    have hu_le : ‖u‖ ≤ (b.nnNormProjBound + 1) / δ := by
      rw [norm_smul, norm_inv, inv_mul_eq_div]
      exact div_le_div₀ (by positivity) hw_norm hδ hfw
    exact ⟨n', u, hnm₀.trans hm₀n', hu_proj, hfu, hu_ge, hu_le⟩
  let step : ∀ n : ℕ, { t : ℕ × X // n < t.1 ∧ b.proj (Finset.Ico n t.1) t.2 = t.2 ∧
      f t.2 = 1 ∧ 1 ≤ ‖t.2‖ ∧ ‖t.2‖ ≤ (b.nnNormProjBound + 1) / δ } :=
    fun n ↦ ⟨((hstep n).choose, (hstep n).choose_spec.choose),
      (hstep n).choose_spec.choose_spec⟩
  let m : ℕ → ℕ := Nat.rec 0 fun _ mk ↦ (step mk).val.1
  let u : ℕ → X := fun k ↦ (step (m k)).val.2
  have hm : ∀ k, m k < m (k + 1) := fun k ↦ (step (m k)).property.1
  have hu_proj : ∀ k, b.proj (Finset.Ico (m k) (m (k + 1))) (u k) = u k :=
    fun k ↦ (step (m k)).property.2.1
  have hfu : ∀ k, f (u k) = 1 := fun k ↦ (step (m k)).property.2.2.1
  have hu_le : ∀ k, ‖u k‖ ≤ (b.nnNormProjBound + 1) / δ := fun k ↦ (step (m k)).property.2.2.2.2
  have hdisj {j k : ℕ} (hjk : j ≠ k) :
      Disjoint (Finset.Ico (m j) (m (j + 1))) (Finset.Ico (m k) (m (k + 1))) := by
    have hmono : StrictMono m := strictMono_nat_of_lt_succ hm
    rw [Finset.disjoint_left]; intro i hij hik
    rw [Finset.mem_Ico] at hij hik
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have : m (j + 1) ≤ m k := hmono.monotone (Nat.succ_le_of_lt hlt); omega
    · have : m (k + 1) ≤ m j := hmono.monotone (Nat.succ_le_of_lt hgt); omega
  have hsum_phi (x : X) (s : Finset ℕ) :
      ∑ k ∈ s, ‖f (b.proj (Finset.Ico (m k) (m (k + 1))) x)‖ ≤
        4 * b.nnNormProjBound * ‖x‖ := by
    let gk : ℕ → 𝕜 := fun k ↦ f (b.proj (Finset.Ico (m k) (m (k + 1))) x)
    let phase : ℕ → 𝕜 := fun k ↦ if gk k = 0 then 0 else conj (gk k) * ((‖gk k‖ : ℝ) : 𝕜)⁻¹
    have hphase_norm (k : ℕ) : ‖phase k‖ ≤ 1 := by
      dsimp only [phase]; split_ifs with hk
      · simp
      · have hpos : 0 < ‖gk k‖ := norm_pos_iff.mpr hk
        rw [norm_mul, RCLike.norm_conj, norm_inv, RCLike.norm_ofReal, abs_of_pos hpos,
          mul_inv_cancel₀ hpos.ne']
    have hphase_mul (k : ℕ) : phase k * gk k = ((‖gk k‖ : ℝ) : 𝕜) := by
      dsimp only [phase]; split_ifs with hk
      · simp [hk]
      · have hpos : 0 < ‖gk k‖ := norm_pos_iff.mpr hk
        rw [mul_comm, ← mul_assoc, RCLike.mul_conj]
        have hsq : (‖gk k‖ : ℝ) ^ 2 * (‖gk k‖ : ℝ)⁻¹ = ‖gk k‖ := by
          rw [sq, mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
        exact_mod_cast hsq
    let A : Finset ℕ := s.biUnion fun k ↦ Finset.Ico (m k) (m (k + 1))
    let coeff : ℕ → 𝕜 := fun i ↦
      if hex : ∃ k ∈ s, i ∈ Finset.Ico (m k) (m (k + 1)) then phase hex.choose else 0
    have hcoeff_norm (i : ℕ) (_ : i ∈ A) : ‖coeff i‖ ≤ 1 := by
      dsimp only [coeff]; split_ifs with hex
      · exact hphase_norm hex.choose
      · simp
    have hvec_eq : ∑ i ∈ A, coeff i • b.coord i x • b i =
        ∑ k ∈ s, phase k • b.proj (Finset.Ico (m k) (m (k + 1))) x := by
      rw [Finset.sum_biUnion fun j _ k _ hjk ↦ hdisj hjk]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [GeneralSchauderBasis.proj_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hex : ∃ j ∈ s, i ∈ Finset.Ico (m j) (m (j + 1)) := ⟨k, hk, hi⟩
      have hcoeff_i : coeff i = phase k := by
        dsimp only [coeff]; rw [dite_eq_left_of_eq_true (eq_true hex)]
        congr 1; by_contra hne
        exact Finset.disjoint_left.mp (hdisj hne) hex.choose_spec.2 hi
      rw [hcoeff_i, smul_smul]
    have hval : f (∑ i ∈ A, coeff i • b.coord i x • b i) =
        ((∑ k ∈ s, ‖gk k‖ : ℝ) : 𝕜) := by
      rw [hvec_eq, map_sum]
      simp only [map_smul, smul_eq_mul]
      calc ∑ k ∈ s, phase k * gk k
          = ∑ k ∈ s, ((‖gk k‖ : ℝ) : 𝕜) := Finset.sum_congr rfl fun k _ ↦ hphase_mul k
        _ = ((∑ k ∈ s, ‖gk k‖ : ℝ) : 𝕜) := by push_cast; rfl
    have hnonneg : 0 ≤ ∑ k ∈ s, ‖gk k‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    calc ∑ k ∈ s, ‖gk k‖
        = ‖f (∑ i ∈ A, coeff i • b.coord i x • b i)‖ := by
          rw [hval, RCLike.norm_ofReal, abs_of_nonneg hnonneg]
      _ ≤ ‖f‖ * ‖∑ i ∈ A, coeff i • b.coord i x • b i‖ := f.le_opNorm _
      _ = ‖∑ i ∈ A, coeff i • b.coord i x • b i‖ := by rw [hf_norm, one_mul]
      _ ≤ 4 * 1 * b.nnNormProjBound * ‖x‖ :=
          b.norm_sum_smul_coord_smul_le b.norm_proj_le_nnNormProjBound A zero_le_one hcoeff_norm x
      _ = 4 * b.nnNormProjBound * ‖x‖ := by ring
  let Φlin : X →ₗ[𝕜] ℓ^1(ℕ, 𝕜) :=
    { toFun := fun x ↦ ⟨fun k ↦ f (b.proj (Finset.Ico (m k) (m (k + 1))) x),
        memℓp_gen' (C := 4 * b.nnNormProjBound * ‖x‖) fun s ↦ by
          simpa [ENNReal.toReal_one, Real.rpow_one] using hsum_phi x s⟩
      map_add' := fun x y ↦ by
        ext k; change f (b.proj _ (x + y)) = f (b.proj _ x) + f (b.proj _ y); simp [map_add]
      map_smul' := fun c x ↦ by
        ext k; change f (b.proj _ (c • x)) = c • f (b.proj _ x); simp [map_smul] }
  let Φ : X →L[𝕜] ℓ^1(ℕ, 𝕜) := Φlin.mkContinuous (4 * b.nnNormProjBound) fun x ↦
    lp.norm_le_of_forall_sum_le (by simp) (by positivity) fun s ↦ by
      simpa [Φlin, ENNReal.toReal_one, Real.rpow_one] using hsum_phi x s
  let M_ub : ℝ := (b.nnNormProjBound + 1) / δ
  have hM_pos : 0 < M_ub := by positivity
  have hΨ_summable (c : ℓ^1(ℕ, 𝕜)) : Summable (fun k ↦ c k • u k) :=
    Summable.of_norm_bounded (g := fun k ↦ ‖c k‖ * M_ub)
      ((lp.hasSum_norm_one c).summable.mul_right M_ub) fun k ↦ by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hu_le k) (norm_nonneg _)
  let Ψlin : ℓ^1(ℕ, 𝕜) →ₗ[𝕜] X :=
    { toFun := fun c ↦ ∑' k, c k • u k
      map_add' := fun c₁ c₂ ↦ by
        have heq : (fun k ↦ (c₁ + c₂) k • u k) = fun k ↦ c₁ k • u k + c₂ k • u k := by
          ext k; simp [add_smul]
        rw [heq]
        exact (hΨ_summable c₁).tsum_add (hΨ_summable c₂)
      map_smul' := fun r c ↦ by
        have heq : (fun k ↦ (r • c) k • u k) = fun k ↦ r • (c k • u k) := by
          ext k; simp [smul_smul]
        simp only [RingHom.id_apply, heq, tsum_const_smul'' r] }
  let Ψ : ℓ^1(ℕ, 𝕜) →L[𝕜] X := Ψlin.mkContinuous M_ub fun c ↦ by
    have hbnd := tsum_of_norm_bounded ((lp.hasSum_norm_one c).mul_right M_ub)
      (f := fun k ↦ c k • u k) fun k ↦ by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hu_le k) (norm_nonneg _)
    exact hbnd.trans_eq (mul_comm _ _)
  have hΦu (j k : ℕ) : Φ (u j) k = if k = j then 1 else 0 := by
    change f (b.proj (Finset.Ico (m k) (m (k + 1))) (u j)) = _
    by_cases hkj : k = j
    · subst hkj; simp [hu_proj k, hfu k]
    · simp only [hkj, ↓reduceIte]
      have hproj0 : b.proj (Finset.Ico (m k) (m (k + 1))) (u j) = 0 := by
        rw [← hu_proj j]
        simp only [GeneralSchauderBasis.proj_apply, map_sum, map_smul]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hjk : j ≠ k := Ne.symm hkj
        have hnot : i ∉ Finset.Ico (m k) (m (k + 1)) := Finset.disjoint_left.mp (hdisj hjk) hi
        have hinner : ∑ r ∈ Finset.Ico (m k) (m (k + 1)), b.coord r (b i) • b r = 0 :=
          Finset.sum_eq_zero fun r hr ↦ by simp [b.ortho, show r ≠ i from fun h ↦ hnot (h ▸ hr)]
        rw [hinner, smul_zero]
      rw [hproj0, map_zero]
  have hΦΨ : Φ.comp Ψ = ContinuousLinearMap.id 𝕜 ℓ^1(ℕ, 𝕜) := by
    ext c k
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    have hmap : HasSum (fun j ↦ ((lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 1 k).comp Φ) (c j • u j))
        (Φ (Ψ c) k) := (hΨ_summable c).hasSum.map _ (ContinuousLinearMap.continuous _)
    have hterm (j : ℕ) : ((lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 1 k).comp Φ) (c j • u j) =
        if j = k then c k else 0 := by
      simp only [ContinuousLinearMap.comp_apply, lp.evalCLM_apply, map_smul, smul_eq_mul, hΦu j k]
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [hjk, Ne.symm hjk]
    simp_rw [hterm] at hmap
    exact hmap.unique (hasSum_ite_eq k (c k))
  have hleft : LeftInverse Φ Ψ := fun c ↦ DFunLike.congr_fun hΦΨ c
  have hN_compl : Ψ.range.ClosedComplemented := Ψ.closedComplemented_range_of_leftInverse Φ hleft
  let eCLM : ℓ^1(ℕ, 𝕜) ≃L[𝕜] Ψ.range :=
    ContinuousLinearEquiv.ofContinuousLinearMap Ψ.rangeRestrict (Φ.comp Ψ.range.subtypeL)
      (ContinuousLinearMap.ext fun ⟨_, c, rfl⟩ ↦ Subtype.ext (congrArg Ψ (hleft c)))
      (ContinuousLinearMap.ext hleft)
  exact ⟨Ψ.range, hN_compl, ⟨eCLM.symm⟩⟩

/-- **Finol–Wójtowicz Theorem (2008)**: if `X` is a Banach space over `ℝ` or `ℂ` admitting an
`ℕ`-indexed unconditional Schauder basis and a subspace `M₀ ≤ X` continuously linearly isomorphic
to `ℓ^1(ℕ, 𝕜)`, then `X` contains a complemented closed subspace linearly homeomorphic to
`ℓ^1(ℕ, 𝕜)`. -/
theorem UnconditionalSchauderBasis.exists_closedComplemented_equiv_lp_one
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (b : UnconditionalSchauderBasis ℕ 𝕜 X) {M₀ : Submodule 𝕜 X} (e₀ : M₀ ≃L[𝕜] ℓ^1(ℕ, 𝕜)) :
    ∃ N : Submodule 𝕜 X, N.ClosedComplemented ∧ Nonempty (N ≃L[𝕜] ℓ^1(ℕ, 𝕜)) :=
  b.exists_closedComplemented_equiv_lp_one_of_not_isShrinking
    (not_isShrinking_of_embed_lp_one b.toSchauderBasis e₀)

end FinolWojtowicz

/-! ### Section 4: James's `C₀`/`ℓ¹` Unconditional-Basis Reflexivity Theorem
(`thm:ubr-james-unconditional-reflexivity`) -/

section JamesReflexivity

/-- **Block `C₀`-Complementation from Non-Boundedly-Complete Unconditional Basis**: if an
`ℕ`-indexed unconditional Schauder basis `b` of a Banach space `X` over `ℝ` or `ℂ` is not
boundedly complete, then `X` contains a complemented closed subspace linearly homeomorphic to
`C₀(ℕ, 𝕜)`. -/
theorem UnconditionalSchauderBasis.exists_closed_equiv_zeroAtInfty_of_not_isBoundedlyComplete
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (b : UnconditionalSchauderBasis ℕ 𝕜 X) (hnbc : ¬ b.toSchauderBasis.IsBoundedlyComplete) :
    ∃ M : Submodule 𝕜 X, M.ClosedComplemented ∧ Nonempty (M ≃L[𝕜] C₀(ℕ, 𝕜)) := by
  classical
  have : TopologicalSpace.SeparableSpace 𝕜 := by
    have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
    infer_instance
  have : TopologicalSpace.SeparableSpace X := b.separableSpace
  have hnbc' : ¬ ∀ a : ℕ → 𝕜,
      BddAbove (Set.range (fun n ↦ ‖∑ i ∈ Finset.range n, a i • b i‖)) →
      ∃ x, ∀ i, b.coord i x = a i := by
    intro hall
    refine hnbc (b.toSchauderBasis.isBoundedlyComplete_iff.mpr ?_)
    simpa only [UnconditionalSchauderBasis.coe_toSchauderBasis,
      UnconditionalSchauderBasis.toSchauderBasis_coord] using hall
  push Not at hnbc'
  obtain ⟨a, ⟨C₀, hC₀⟩, hncoord⟩ := hnbc'
  set C : ℝ := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let s : ℕ → X := fun n ↦ ∑ i ∈ Finset.range n, a i • b i
  have hs_le (n : ℕ) : ‖s n‖ ≤ C :=
    (hC₀ (Set.mem_range_self n)).trans (le_max_left _ _)
  have hnot_cauchy : ¬ CauchySeq s := fun hc ↦ by
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
    have hhs : HasSum (fun i ↦ a i • b.toSchauderBasis i) x (SummationFilter.conditional ℕ) := by
      rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
      have hs_eq : ((fun t ↦ ∑ i ∈ t, a i • b.toSchauderBasis i) ∘ Finset.range) = s := by
        ext n; simp [s]
      rwa [hs_eq]
    obtain ⟨i, hi⟩ := hncoord x
    have hci := b.toSchauderBasis.coord_eq_of_hasSum hhs i
      (by rw [SummationFilter.support_eq_univ]; trivial)
    rw [UnconditionalSchauderBasis.toSchauderBasis_coord] at hci
    exact hi hci
  rw [Metric.cauchySeq_iff] at hnot_cauchy; push Not at hnot_cauchy
  obtain ⟨δ, hδ, hfreq⟩ := hnot_cauchy
  have hex_block (n : ℕ) : ∃ m₁ m₂ : ℕ, n ≤ m₁ ∧ m₁ < m₂ ∧
      δ ≤ ‖∑ i ∈ Finset.Ico m₁ m₂, a i • b i‖ := by
    obtain ⟨k₁, hk₁, k₂, hk₂, hdist⟩ := hfreq n
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · refine ⟨k₁, k₂, hk₁, hlt, ?_⟩
      have heq : s k₂ - s k₁ = ∑ i ∈ Finset.Ico k₁ k₂, a i • b i := by
        have hdisj : Disjoint (Finset.range k₁) (Finset.Ico k₁ k₂) := by
          rw [Finset.disjoint_left]; intro i hi1 hi2
          rw [Finset.mem_range] at hi1; rw [Finset.mem_Ico] at hi2; omega
        have hsplit : Finset.range k₂ = Finset.range k₁ ∪ Finset.Ico k₁ k₂ := by
          ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
        dsimp only [s]; rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
      rw [← heq, ← dist_eq_norm, dist_comm]; exact hdist
    · simp at hdist; linarith
    · refine ⟨k₂, k₁, hk₂, hgt, ?_⟩
      have heq : s k₁ - s k₂ = ∑ i ∈ Finset.Ico k₂ k₁, a i • b i := by
        have hdisj : Disjoint (Finset.range k₂) (Finset.Ico k₂ k₁) := by
          rw [Finset.disjoint_left]; intro i hi1 hi2
          rw [Finset.mem_range] at hi1; rw [Finset.mem_Ico] at hi2; omega
        have hsplit : Finset.range k₁ = Finset.range k₂ ∪ Finset.Ico k₂ k₁ := by
          ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
        dsimp only [s]; rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
      rw [← heq, ← dist_eq_norm]; exact hdist
  let step : ∀ n : ℕ, { p : ℕ × ℕ // n ≤ p.1 ∧ p.1 < p.2 ∧
      δ ≤ ‖∑ i ∈ Finset.Ico p.1 p.2, a i • b i‖ } :=
    fun n ↦ ⟨((hex_block n).choose, (hex_block n).choose_spec.choose),
      (hex_block n).choose_spec.choose_spec⟩
  let m : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ (step prev).val.2
  have hm : ∀ k, m k < m (k + 1) := fun k ↦
    lt_of_le_of_lt (step (m k)).property.1 (step (m k)).property.2.1
  let p₁ : ℕ → ℕ := fun k ↦ (step (m k)).val.1
  let z : ℕ → X := fun k ↦ ∑ i ∈ Finset.Ico (p₁ k) (m (k + 1)), a i • b i
  have hz_ge : ∀ k, δ ≤ ‖z k‖ := fun k ↦ (step (m k)).property.2.2
  have hz_proj : ∀ k, b.proj (Finset.Ico (m k) (m (k + 1))) (z k) = z k := fun k ↦ by
    have hsub : Finset.Ico (p₁ k) (m (k + 1)) ⊆ Finset.Ico (m k) (m (k + 1)) := fun i hi ↦ by
      have hm_le : m k ≤ p₁ k := (step (m k)).property.1
      rw [Finset.mem_Ico] at hi ⊢; omega
    simp only [z, GeneralSchauderBasis.proj_apply]
    have h1 : ∑ i ∈ Finset.Ico (p₁ k) (m (k + 1)), b.coord i (z k) • b i =
        ∑ i ∈ Finset.Ico (m k) (m (k + 1)), b.coord i (z k) • b i :=
      Finset.sum_subset hsub fun i _ hi2 ↦ by
        have hbi : b.coord i (z k) = 0 := by
          simp [z, map_sum, b.ortho, Pi.single_apply, hi2]
        rw [hbi, zero_smul]
    have h2 : ∑ i ∈ Finset.Ico (p₁ k) (m (k + 1)), b.coord i (z k) • b i = z k := by
      dsimp only [z]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [b.coord_sum a hi]
    exact h1.symm.trans h2
  obtain ⟨bz, hbz_coe, hbz_coord⟩ := b.exists_block hm hz_proj hδ hz_ge
  let Z : Submodule 𝕜 X := (Submodule.span 𝕜 (Set.range z)).topologicalClosure
  have : CompleteSpace Z := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let bc0 := ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)
  have heq : bc0.IsEquivalent bz := by
    rw [UnconditionalSchauderBasis.isEquivalent_iff_exists_norm_sum_bounds]
    set Kinv : ℝ := δ⁻¹ * (b.nnNormProjBound + 1)
    have hKinv_pos : 0 < Kinv := by positivity
    refine ⟨Kinv⁻¹, inv_pos.mpr hKinv_pos, 4 * b.nnNormProjBound * C + 1, by positivity,
      fun A c ↦ ?_⟩
    have heval_bc0 (k : ℕ) : (∑ j ∈ A, c j • bc0 j) k = if k ∈ A then c k else 0 := by
      rw [← ZeroAtInftyContinuousMap.evalCLM_apply (𝕜 := 𝕜) k, map_sum]
      simp [ZeroAtInftyContinuousMap.evalCLM_apply, bc0,
        ZeroAtInftyContinuousMap.unconditionalBasis_apply,
        ZeroAtInftyContinuousMap.single_apply, Finset.sum_ite_eq A k c]
    constructor
    · rw [inv_mul_le_iff₀ hKinv_pos, mul_comm Kinv]
      refine (ZeroAtInftyContinuousMap.norm_le (by positivity)).2 fun k ↦ ?_
      rw [heval_bc0]
      by_cases hkA : k ∈ A
      · simp only [hkA, ↓reduceIte]
        have hck : c k = bz.coord k (∑ j ∈ A, c j • bz j) := (bz.coord_sum c hkA).symm
        rw [hck]
        calc ‖bz.coord k (∑ j ∈ A, c j • bz j)‖
            ≤ ‖bz.coord k‖ * ‖∑ j ∈ A, c j • bz j‖ := (bz.coord k).le_opNorm _
          _ ≤ (δ⁻¹ * b.nnNormProjBound) * ‖∑ j ∈ A, c j • bz j‖ :=
              mul_le_mul_of_nonneg_right (hbz_coord k) (norm_nonneg _)
          _ ≤ ‖∑ j ∈ A, c j • bz j‖ * Kinv := by
              rw [mul_comm]
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              dsimp only [Kinv]; gcongr; linarith
      · simp only [hkA, ↓reduceIte, norm_zero]; positivity
    · rw [← Submodule.norm_coe]
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, hbz_coe]
      by_cases hA : A.Nonempty
      · let Nmax : ℕ := A.sup (fun k ↦ m (k + 1))
        let B : Finset ℕ := A.biUnion fun k ↦ Finset.Ico (p₁ k) (m (k + 1))
        have hB_disj {j k : ℕ} (hjk : j ≠ k) :
            Disjoint (Finset.Ico (p₁ j) (m (j + 1))) (Finset.Ico (p₁ k) (m (k + 1))) := by
          have hmono : StrictMono m := strictMono_nat_of_lt_succ hm
          rw [Finset.disjoint_left]; intro i hij hik
          have hj_le : m j ≤ p₁ j := (step (m j)).property.1
          have hk_le : m k ≤ p₁ k := (step (m k)).property.1
          rw [Finset.mem_Ico] at hij hik
          rcases lt_or_gt_of_ne hjk with hlt | hgt
          · have : m (j + 1) ≤ m k := hmono.monotone (Nat.succ_le_of_lt hlt); omega
          · have : m (k + 1) ≤ m j := hmono.monotone (Nat.succ_le_of_lt hgt); omega
        let coeff : ℕ → 𝕜 := fun i ↦
          if hex : ∃ k ∈ A, i ∈ Finset.Ico (p₁ k) (m (k + 1)) then c hex.choose else 0
        have hcoeff_le (i : ℕ) (_ : i ∈ B) : ‖coeff i‖ ≤ ‖∑ k ∈ A, c k • bc0 k‖ := by
          dsimp only [coeff]; split_ifs with hex
          · have hkA : hex.choose ∈ A := hex.choose_spec.1
            have hbd := ZeroAtInftyContinuousMap.norm_coe_le_norm (∑ k ∈ A, c k • bc0 k) hex.choose
            rwa [heval_bc0 hex.choose, ite_eq_left_iff.mpr fun h ↦ (h hkA).elim] at hbd
          · simp
        have hB_sub : B ⊆ Finset.range Nmax := fun i hi ↦ by
          obtain ⟨k, hkA, hik⟩ := Finset.mem_biUnion.mp hi
          rw [Finset.mem_Ico] at hik; rw [Finset.mem_range]
          exact lt_of_lt_of_le hik.2 (Finset.le_sup (f := fun k ↦ m (k + 1)) hkA)
        have hsum_eq : ∑ k ∈ A, c k • z k =
            ∑ i ∈ B, coeff i • b.coord i (s Nmax) • b i := by
          dsimp only [B]; rw [Finset.sum_biUnion fun j _ k _ hjk ↦ hB_disj hjk]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          dsimp only [z]; rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hex : ∃ j ∈ A, i ∈ Finset.Ico (p₁ j) (m (j + 1)) := ⟨k, hk, hi⟩
          have hcoeff_i : coeff i = c k := by
            dsimp only [coeff]; rw [dite_eq_left_of_eq_true (eq_true hex)]
            congr 1; by_contra hne
            exact Finset.disjoint_left.mp (hB_disj hne) hex.choose_spec.2 hi
          have hsi : b.coord i (s Nmax) = a i :=
            b.coord_sum a (hB_sub (Finset.mem_biUnion.mpr ⟨k, hk, hi⟩))
          rw [hcoeff_i, hsi, smul_smul]
        rw [hsum_eq]
        calc ‖∑ i ∈ B, coeff i • b.coord i (s Nmax) • b i‖
            ≤ 4 * ‖∑ k ∈ A, c k • bc0 k‖ * b.nnNormProjBound * ‖s Nmax‖ :=
              b.norm_sum_smul_coord_smul_le b.norm_proj_le_nnNormProjBound B (norm_nonneg _)
                hcoeff_le (s Nmax)
          _ ≤ 4 * ‖∑ k ∈ A, c k • bc0 k‖ * b.nnNormProjBound * C :=
              mul_le_mul_of_nonneg_left (hs_le Nmax) (by positivity)
          _ ≤ (4 * b.nnNormProjBound * C + 1) * ‖∑ k ∈ A, c k • bc0 k‖ := by
              have : 0 ≤ ‖∑ k ∈ A, c k • bc0 k‖ := norm_nonneg _
              nlinarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hA]; simp
  let eZ : Z ≃L[𝕜] C₀(ℕ, 𝕜) := heq.equiv.symm
  exact ⟨Z, Submodule.closedComplemented_of_continuousLinearEquiv_zeroAtInfty eZ, ⟨eZ⟩⟩

/-- **James's Reflexivity Theorem for Unconditional Bases (complemented form)**: a Banach space
`X` over `ℝ` or `ℂ` admitting an `ℕ`-indexed unconditional Schauder basis is reflexive if it
contains neither a complemented closed subspace isomorphic to `C₀(ℕ, 𝕜)` nor a complemented
closed subspace isomorphic to `ℓ^1(ℕ, 𝕜)`. -/
theorem UnconditionalSchauderBasis.surjective_inclusionInDoubleDual_of_no_complemented_zeroAtInfty
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    (hc0 : ∀ M : Submodule 𝕜 X, M.ClosedComplemented → IsEmpty (M ≃L[𝕜] C₀(ℕ, 𝕜)))
    (hl1 : ∀ N : Submodule 𝕜 X, N.ClosedComplemented → IsEmpty (N ≃L[𝕜] ℓ^1(ℕ, 𝕜))) :
    Surjective (inclusionInDoubleDual 𝕜 X) := by
  rw [b.toSchauderBasis.surjective_inclusionInDoubleDual_iff]
  refine ⟨?_, ?_⟩
  · by_contra hns
    obtain ⟨N, hNc, ⟨eN⟩⟩ := b.exists_closedComplemented_equiv_lp_one_of_not_isShrinking hns
    exact (hl1 N hNc).false eN
  · by_contra hnbc
    obtain ⟨M, hMc, ⟨eM⟩⟩ :=
      b.exists_closed_equiv_zeroAtInfty_of_not_isBoundedlyComplete hnbc
    exact (hc0 M hMc).false eM

/-- **James's Reflexivity Theorem for Unconditional Bases (subspace form)**: a Banach space `X`
over `ℝ` or `ℂ` admitting an `ℕ`-indexed unconditional Schauder basis is reflexive if no closed
subspace of `X` is continuously linearly isomorphic to `C₀(ℕ, 𝕜)` or `ℓ^1(ℕ, 𝕜)`. -/
theorem UnconditionalSchauderBasis.surjective_inclusionInDoubleDual_of_no_zeroAtInfty_no_lp_one
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    (hc0 : ∀ M : Submodule 𝕜 X, IsClosed (M : Set X) → IsEmpty (M ≃L[𝕜] C₀(ℕ, 𝕜)))
    (hl1 : ∀ N : Submodule 𝕜 X, IsClosed (N : Set X) → IsEmpty (N ≃L[𝕜] ℓ^1(ℕ, 𝕜))) :
    Surjective (inclusionInDoubleDual 𝕜 X) :=
  b.surjective_inclusionInDoubleDual_of_no_complemented_zeroAtInfty
    (fun M hM ↦ hc0 M hM.isClosed) (fun N hN ↦ hl1 N hN.isClosed)

/-- **James's Reflexivity Equivalence for Unconditional Bases (subspace form)**: a Banach space
`X` over `ℝ` or `ℂ` admitting an `ℕ`-indexed unconditional Schauder basis is reflexive if and only
if no closed subspace of `X` is continuously linearly isomorphic to `C₀(ℕ, 𝕜)` or `ℓ^1(ℕ, 𝕜)`. -/
theorem UnconditionalSchauderBasis.surjective_inclusionInDoubleDual_iff_no_zeroAtInfty_no_lp_one
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (b : UnconditionalSchauderBasis ℕ 𝕜 X) :
    Surjective (inclusionInDoubleDual 𝕜 X) ↔
      (∀ M : Submodule 𝕜 X, IsClosed (M : Set X) → IsEmpty (M ≃L[𝕜] C₀(ℕ, 𝕜))) ∧
      (∀ N : Submodule 𝕜 X, IsClosed (N : Set X) → IsEmpty (N ≃L[𝕜] ℓ^1(ℕ, 𝕜))) := by
  refine ⟨fun hX ↦ ⟨fun M hM ↦ ⟨fun eM ↦ ?_⟩, fun N hN ↦ ⟨fun eN ↦ ?_⟩⟩,
    fun ⟨hc0, hl1⟩ ↦ b.surjective_inclusionInDoubleDual_of_no_zeroAtInfty_no_lp_one hc0 hl1⟩
  · exact ZeroAtInftyContinuousMap.not_surjective_inclusionInDoubleDual
      (eM.symm.surjective_inclusionInDoubleDual_iff.mpr (M.surjective_inclusionInDoubleDual hM hX))
  · exact lp.not_surjective_inclusionInDoubleDual_one
      (eN.symm.surjective_inclusionInDoubleDual_iff.mpr (N.surjective_inclusionInDoubleDual hN hX))

/-- **James's Reflexivity Equivalence for Unconditional Bases (complemented form, combining
Sobczyk and Finol–Wójtowicz)**: a Banach space `X` over `ℝ` or `ℂ` admitting an `ℕ`-indexed
unconditional Schauder basis is reflexive if and only if no complemented closed subspace of `X` is
continuously linearly isomorphic to `C₀(ℕ, 𝕜)` or `ℓ^1(ℕ, 𝕜)`. -/
theorem UnconditionalSchauderBasis.surjective_inclusionInDoubleDual_iff_no_complemented_zeroAtInfty
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (b : UnconditionalSchauderBasis ℕ 𝕜 X) :
    Surjective (inclusionInDoubleDual 𝕜 X) ↔
      (∀ M : Submodule 𝕜 X, M.ClosedComplemented → IsEmpty (M ≃L[𝕜] C₀(ℕ, 𝕜))) ∧
      (∀ N : Submodule 𝕜 X, N.ClosedComplemented → IsEmpty (N ≃L[𝕜] ℓ^1(ℕ, 𝕜))) := by
  refine ⟨fun hX ↦ ?_,
    fun ⟨hc0, hl1⟩ ↦ b.surjective_inclusionInDoubleDual_of_no_complemented_zeroAtInfty hc0 hl1⟩
  obtain ⟨hc0, hl1⟩ := b.surjective_inclusionInDoubleDual_iff_no_zeroAtInfty_no_lp_one.mp hX
  exact ⟨fun M hM ↦ hc0 M hM.isClosed, fun N hN ↦ hl1 N hN.isClosed⟩

private lemma exists_proper_closed_equiv_of_closedComplemented_shift {𝕜 X E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {M : Submodule 𝕜 X} (hM : M.ClosedComplemented) (eM : M ≃L[𝕜] E)
    (R L : E →L[𝕜] E) (hLR : L.comp R = ContinuousLinearMap.id 𝕜 E)
    {v₀ : E} (hv₀ : v₀ ≠ 0) (hLv₀ : L v₀ = 0) :
    ∃ W : Submodule 𝕜 X, IsClosed (W : Set X) ∧ W ≠ ⊤ ∧ Nonempty (W ≃L[𝕜] X) := by
  obtain ⟨Q, eSplit, _, _, _⟩ := hM.exists_submodule_equiv_prod
  let S : E →L[𝕜] M := (eM.symm : E →L[𝕜] M).comp R
  let T : M →L[𝕜] E := L.comp (eM : M →L[𝕜] E)
  have hTS_apply (y : E) : T (S y) = y := by
    have h1 := DFunLike.congr_fun hLR y
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
    simp [S, T, h1]
  let U : X →L[𝕜] X :=
    (eSplit.symm : M × Q →L[𝕜] X).comp
      (((S.comp (eM : M →L[𝕜] E)).prodMap (ContinuousLinearMap.id 𝕜 Q)).comp
        (eSplit : X →L[𝕜] M × Q))
  let V : X →L[𝕜] X :=
    (eSplit.symm : M × Q →L[𝕜] X).comp
      ((((eM.symm : E →L[𝕜] M).comp T).prodMap (ContinuousLinearMap.id 𝕜 Q)).comp
        (eSplit : X →L[𝕜] M × Q))
  have hVU : LeftInverse V U := fun x ↦ by
    obtain ⟨⟨m, q⟩, rfl⟩ := eSplit.symm.surjective x
    simp [U, V, hTS_apply (eM m)]
  have hW_compl : U.range.ClosedComplemented := U.closedComplemented_range_of_leftInverse V hVU
  have hW_cl : IsClosed (U.range : Set X) := hW_compl.isClosed
  have hW_ne : U.range ≠ ⊤ := by
    intro htop
    let m₀ : M := eM.symm v₀
    have hm₀_mem : eSplit.symm (m₀, 0) ∈ U.range := htop ▸ Submodule.mem_top
    obtain ⟨x, hx⟩ := hm₀_mem
    have hpair : (S (eM (eSplit x).1), (eSplit x).2) = (m₀, (0 : Q)) :=
      eSplit.symm.injective (by simpa [U] using hx)
    have hm_eq : S (eM (eSplit x).1) = m₀ := congrArg Prod.fst hpair
    have h1 := congrArg T hm_eq
    have hTm₀ : T m₀ = 0 := by simp [T, m₀, hLv₀]
    have h2 : eM (eSplit x).1 = 0 := by
      rwa [hTS_apply (eM (eSplit x).1), hTm₀] at h1
    rw [h2, map_zero] at hm_eq
    exact hv₀ (eM.symm.injective (by simpa [m₀] using hm_eq.symm))
  let eCLM : X ≃L[𝕜] U.range :=
    ContinuousLinearEquiv.ofContinuousLinearMap U.rangeRestrict (V.comp U.range.subtypeL)
      (ContinuousLinearMap.ext fun ⟨_, x, rfl⟩ ↦ Subtype.ext (congrArg U (hVU x)))
      (ContinuousLinearMap.ext hVU)
  exact ⟨U.range, hW_cl, hW_ne, ⟨eCLM.symm⟩⟩

/-- **Reflexivity of Hyperplane-Rigid Unconditional-Basis Spaces**: if `Z` is a Banach space
over `ℝ` or `ℂ` admitting an `ℕ`-indexed unconditional Schauder basis `b` such that `Z` is not
continuously linearly isomorphic to any proper closed subspace `W < ⊤`, then `Z` is reflexive
(`Surjective (inclusionInDoubleDual 𝕜 Z)`). -/
theorem NormedSpace.surjective_inclusionInDoubleDual_of_unconditionalBasis_of_no_proper_equiv
    {𝕜 Z : Type*} [RCLike 𝕜] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [CompleteSpace Z]
    (b : UnconditionalSchauderBasis ℕ 𝕜 Z)
    (hproper : ∀ W : Submodule 𝕜 Z, IsClosed (W : Set Z) → W ≠ ⊤ → IsEmpty (W ≃L[𝕜] Z)) :
    Surjective (inclusionInDoubleDual 𝕜 Z) := by
  refine b.surjective_inclusionInDoubleDual_of_no_complemented_zeroAtInfty
    (fun M hM ↦ ⟨fun eM ↦ ?_⟩) (fun N hN ↦ ⟨fun eN ↦ ?_⟩)
  · let Rc0lin : C₀(ℕ, 𝕜) →ₗ[𝕜] C₀(ℕ, 𝕜) :=
      { toFun := fun f ↦ ZeroAtInftyContinuousMap.mkOfDiscrete
          (fun n ↦ match n with | 0 => 0 | k + 1 => f k) (by
            rw [Nat.cofinite_eq_atTop]
            have ht := (Nat.cofinite_eq_atTop ▸ f.tendsto_cofinite : Tendsto f atTop (𝓝 0))
            rw [Metric.tendsto_atTop] at ht ⊢
            intro ε hε; obtain ⟨N, hN⟩ := ht ε hε
            refine ⟨N + 1, fun n hn ↦ ?_⟩
            cases n with
            | zero => omega
            | succ k => exact hN k (by omega))
        map_add' := fun f g ↦ by ext (_ | k) <;> simp
        map_smul' := fun c f ↦ by ext (_ | k) <;> simp }
    let Rc0 : C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜) := Rc0lin.mkContinuous 1 fun f ↦ by
      rw [one_mul]
      refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg f)).2 fun n ↦ ?_
      cases n with
      | zero => simp [Rc0lin]
      | succ k =>
        simpa [Rc0lin] using ZeroAtInftyContinuousMap.norm_coe_le_norm f k
    let Lc0lin : C₀(ℕ, 𝕜) →ₗ[𝕜] C₀(ℕ, 𝕜) :=
      { toFun := fun f ↦ ZeroAtInftyContinuousMap.mkOfDiscrete (fun n ↦ f (n + 1)) (by
          rw [Nat.cofinite_eq_atTop]
          exact (Nat.cofinite_eq_atTop ▸ f.tendsto_cofinite : Tendsto f atTop (𝓝 0)).comp
            ((StrictMono.tendsto_atTop) fun i j h ↦ Nat.succ_lt_succ h))
        map_add' := fun _ _ ↦ by ext n; simp
        map_smul' := fun _ _ ↦ by ext n; simp }
    let Lc0 : C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜) := Lc0lin.mkContinuous 1 fun f ↦ by
      rw [one_mul]
      exact (ZeroAtInftyContinuousMap.norm_le (norm_nonneg f)).2 fun n ↦ by
        simpa [Lc0lin] using ZeroAtInftyContinuousMap.norm_coe_le_norm f (n + 1)
    let v₀ : C₀(ℕ, 𝕜) := ZeroAtInftyContinuousMap.single 0 (1 : 𝕜)
    have hv₀ : v₀ ≠ 0 := fun h0 ↦ by
      have := congrArg (fun f : C₀(ℕ, 𝕜) ↦ f 0) h0; simp [v₀] at this
    obtain ⟨W, hW_cl, hW_ne, ⟨eW⟩⟩ := exists_proper_closed_equiv_of_closedComplemented_shift hM eM
      Rc0 Lc0 (by ext f n; simp [Rc0, Rc0lin, Lc0, Lc0lin]) hv₀ (by ext n; simp [Lc0, Lc0lin, v₀])
    exact (hproper W hW_cl hW_ne).false eW
  · have hR_inj : ({i : ℕ | 1 ≤ i} : Set ℕ).InjOn (fun i ↦ i - 1) :=
      fun a ha b hb (h : a - 1 = b - 1) ↦ by
        have ha' : 1 ≤ a := ha
        have hb' : 1 ≤ b := hb
        omega
    let Rl1lin : ℓ^1(ℕ, 𝕜) →ₗ[𝕜] ℓ^1(ℕ, 𝕜) :=
      { toFun := fun f ↦ ⟨({i : ℕ | 1 ≤ i} : Set ℕ).indicator (f ∘ fun i ↦ i - 1),
          (lp.memℓp f).indicator_comp hR_inj⟩
        map_add' := fun f g ↦ by
          ext i; simp only [FunLike.coe_add, Pi.add_apply]
          by_cases hi : 1 ≤ i <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hi]
        map_smul' := fun c f ↦ by
          ext i; simp only [RingHom.id_apply, FunLike.coe_smul, Pi.smul_apply]
          by_cases hi : 1 ≤ i <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hi] }
    let Rl1 : ℓ^1(ℕ, 𝕜) →L[𝕜] ℓ^1(ℕ, 𝕜) := Rl1lin.mkContinuous 1 fun f ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_eq_indicator_comp hR_inj fun _ ↦ rfl
    have hL_inj : (Set.univ : Set ℕ).InjOn (fun i : ℕ ↦ i + 1) := fun _ _ _ _ h ↦ Nat.succ.inj h
    let Ll1lin : ℓ^1(ℕ, 𝕜) →ₗ[𝕜] ℓ^1(ℕ, 𝕜) :=
      { toFun := fun f ↦ ⟨(Set.univ : Set ℕ).indicator (f ∘ fun i ↦ i + 1),
          (lp.memℓp f).indicator_comp hL_inj⟩
        map_add' := fun f g ↦ by
          ext n; simp only [FunLike.coe_add, Pi.add_apply]; simp
        map_smul' := fun c f ↦ by
          ext n; simp only [RingHom.id_apply, FunLike.coe_smul, Pi.smul_apply]; simp }
    let Ll1 : ℓ^1(ℕ, 𝕜) →L[𝕜] ℓ^1(ℕ, 𝕜) := Ll1lin.mkContinuous 1 fun f ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_eq_indicator_comp hL_inj fun _ ↦ rfl
    let v₀ : ℓ^1(ℕ, 𝕜) := lp.single 1 0 (1 : 𝕜)
    have hv₀ : v₀ ≠ 0 := fun h0 ↦ by
      have := congrArg (fun f : ℓ^1(ℕ, 𝕜) ↦ f 0) h0; simp [v₀] at this
    obtain ⟨W, hW_cl, hW_ne, ⟨eW⟩⟩ := exists_proper_closed_equiv_of_closedComplemented_shift hN eN
      Rl1 Ll1 (by ext f n; simp [Rl1, Rl1lin, Ll1, Ll1lin])
      hv₀ (by ext n; simp [Ll1, Ll1lin, v₀, lp.single_apply])
    exact (hproper W hW_cl hW_ne).false eW

end JamesReflexivity

/-! ### Section 5: Pairwise Total Incomparability of `{ℓ^p(ℕ, 𝕜) : 1 ≤ p < ∞} ∪ {C₀(ℕ, 𝕜)}` -/

section PairwiseTotalIncomparability

private lemma moduleFinite_of_isSubprojective_of_all_compact {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (hsub : NormedSpace.IsSubprojective 𝕜 X) (hcomp : ∀ L : X →L[𝕜] Y, IsCompactOperator L)
    {M : Submodule 𝕜 X} (hM_closed : IsClosed (M : Set X))
    (T : M →L[𝕜] Y) {c : ℝ} (hc : 0 < c) (hT : ∀ x : M, c * ‖x‖ ≤ ‖T x‖) :
    Module.Finite 𝕜 M := by
  by_contra hM_inf
  obtain ⟨N, hNM, _, hN_inf, P, hP⟩ :=
    NormedSpace.isSubprojective_iff.mp hsub M hM_closed hM_inf
  let incl : N →L[𝕜] M := (Submodule.inclusion hNM).mkContinuous 1 fun _ ↦ by rw [one_mul]; rfl
  let K : N →L[𝕜] Y := (T.comp (incl.comp P)).comp N.subtypeL
  have hK : IsCompactOperator K := (hcomp (T.comp (incl.comp P))).comp_clm N.subtypeL
  let K' : N →L[𝕜] Y := ((c⁻¹ : ℝ) : 𝕜) • K
  have hK' : IsCompactOperator K' := hK.smul ((c⁻¹ : ℝ) : 𝕜)
  let Z : N →L[𝕜] 𝕜 := 0
  have hfin : FiniteDimensional 𝕜 Z.ker :=
    Z.finiteDimensional_ker_of_compact_estimate (C := 0) hK' fun x ↦ by
      simp only [zero_mul, zero_add, K', smul_apply, norm_smul, RCLike.norm_ofReal,
        abs_of_pos (inv_pos.mpr hc), K, ContinuousLinearMap.comp_apply,
        Submodule.coe_subtypeL, Submodule.subtype_apply, hP x]
      calc ‖x‖ = c⁻¹ * (c * ‖incl x‖) := by
            rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]; rfl
        _ ≤ c⁻¹ * ‖T (incl x)‖ := mul_le_mul_of_nonneg_left (hT (incl x)) (inv_nonneg.mpr hc.le)
  have hker_top : Z.ker = ⊤ := LinearMap.ker_zero
  exact hN_inf (Module.Finite.equiv (Submodule.topEquiv.symm.trans
    (LinearEquiv.ofEq ⊤ Z.ker hker_top.symm)).symm)

private lemma moduleFinite_of_embed_symm {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (hyx : ∀ (N : Submodule 𝕜 Y), IsClosed (N : Set Y) → ∀ (S : N →L[𝕜] X) {d : ℝ},
      0 < d → (∀ y : N, d * ‖y‖ ≤ ‖S y‖) → Module.Finite 𝕜 N)
    {M : Submodule 𝕜 X} (hM_closed : IsClosed (M : Set X))
    (T : M →L[𝕜] Y) {c : ℝ} (hc : 0 < c) (hT : ∀ x : M, c * ‖x‖ ≤ ‖T x‖) :
    Module.Finite 𝕜 M := by
  have : CompleteSpace M := hM_closed.completeSpace_coe
  have hanti : AntilipschitzWith (Real.toNNReal c⁻¹) T := by
    refine AntilipschitzWith.of_le_mul_dist fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, Real.coe_toNNReal _ (inv_nonneg.mpr hc.le)]
    calc ‖x - y‖ = c⁻¹ * (c * ‖x - y‖) := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
      _ ≤ c⁻¹ * ‖T (x - y)‖ := mul_le_mul_of_nonneg_left (hT (x - y)) (inv_nonneg.mpr hc.le)
  have hN_closed : IsClosed (T.range : Set Y) :=
    (hanti.isClosedEmbedding T.uniformContinuous).isClosed_range
  let e : M ≃ₗ[𝕜] T.range :=
    LinearEquiv.ofBijective T.rangeRestrict
      ⟨fun _ _ h ↦ hanti.injective (congrArg Subtype.val h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  let Slin : T.range →ₗ[𝕜] X := M.subtype.comp e.symm.toLinearMap
  let S : T.range →L[𝕜] X := Slin.mkContinuous c⁻¹ fun ⟨_, x, rfl⟩ ↦ by
    have he : e x = ⟨T x, ⟨x, rfl⟩⟩ := rfl
    change ‖(e.symm ⟨T x, ⟨x, rfl⟩⟩ : M)‖ ≤ c⁻¹ * ‖T x‖
    rw [← he, e.symm_apply_apply]
    calc ‖x‖ = c⁻¹ * (c * ‖x‖) := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
      _ ≤ c⁻¹ * ‖T x‖ := mul_le_mul_of_nonneg_left (hT x) (inv_nonneg.mpr hc.le)
  have hN_fin : Module.Finite 𝕜 T.range :=
    hyx T.range hN_closed S (inv_pos.mpr (by positivity : 0 < ‖T‖ + 1)) fun ⟨_, x, rfl⟩ ↦ by
      have he : e x = ⟨T x, ⟨x, rfl⟩⟩ := rfl
      change (‖T‖ + 1)⁻¹ * ‖T x‖ ≤ ‖((e.symm ⟨T x, ⟨x, rfl⟩⟩ : M) : X)‖
      rw [← he, e.symm_apply_apply, Submodule.norm_coe, inv_mul_le_iff₀ (by positivity)]
      exact (T.le_opNorm x).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x))
  exact Module.Finite.equiv e.symm

/-- **Pairwise Total Incomparability of `ℓ^p(ℕ, 𝕜)` (`1 ≤ p, q < ∞`, `p ≠ q`)**: over `ℝ` or `ℂ`,
if `1 ≤ p, q < ∞` with `p ≠ q`, then no closed infinite-dimensional subspace of `ℓ^p(ℕ, 𝕜)` admits
a bounded-below continuous linear operator into `ℓ^q(ℕ, 𝕜)`. -/
theorem lp.moduleFinite_of_closed_of_embed_of_ne {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : p ≠ ⊤) (hq : q ≠ ⊤) (hpq : p ≠ q)
    {M : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p)}
    (hM_closed : IsClosed (M : Set (lp (fun _ : ℕ ↦ 𝕜) p)))
    (T : M →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) q) {c : ℝ} (hc : 0 < c) (hT : ∀ x : M, c * ‖x‖ ≤ ‖T x‖) :
    Module.Finite 𝕜 M := by
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · exact moduleFinite_of_embed_symm
      (fun _ hN S _ hd hS ↦ moduleFinite_of_isSubprojective_of_all_compact
        (lp.isSubprojective hq) (fun L ↦ lp.isCompactOperator_of_lt hlt hq L) hN S hd hS)
      hM_closed T hc hT
  · exact moduleFinite_of_isSubprojective_of_all_compact
      (lp.isSubprojective hp) (fun L ↦ lp.isCompactOperator_of_lt hgt hp L) hM_closed T hc hT

/-- **Total Incomparability of `C₀(ℕ, 𝕜)` into `ℓ^p(ℕ, 𝕜)` (`1 ≤ p < ∞`)**: over `ℝ` or `ℂ`, no
closed infinite-dimensional subspace of `C₀(ℕ, 𝕜)` admits a bounded-below continuous linear
operator into `ℓ^p(ℕ, 𝕜)`. -/
theorem ZeroAtInftyContinuousMap.moduleFinite_of_closed_of_embed_lp {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {M : Submodule 𝕜 C₀(ℕ, 𝕜)} (hM_closed : IsClosed (M : Set C₀(ℕ, 𝕜)))
    (T : M →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p) {c : ℝ} (hc : 0 < c) (hT : ∀ x : M, c * ‖x‖ ≤ ‖T x‖) :
    Module.Finite 𝕜 M :=
  moduleFinite_of_isSubprojective_of_all_compact
    ZeroAtInftyContinuousMap.isSubprojective
    (fun L ↦ ZeroAtInftyContinuousMap.isCompactOperator_to_lp hp L) hM_closed T hc hT

/-- **Total Incomparability of `ℓ^p(ℕ, 𝕜)` into `C₀(ℕ, 𝕜)` (`1 ≤ p < ∞`)**: over `ℝ` or `ℂ`, no
closed infinite-dimensional subspace of `ℓ^p(ℕ, 𝕜)` admits a bounded-below continuous linear
operator into `C₀(ℕ, 𝕜)`. -/
theorem lp.moduleFinite_of_closed_of_embed_zeroAtInfty {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {M : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p)}
    (hM_closed : IsClosed (M : Set (lp (fun _ : ℕ ↦ 𝕜) p)))
    (T : M →L[𝕜] C₀(ℕ, 𝕜)) {c : ℝ} (hc : 0 < c) (hT : ∀ x : M, c * ‖x‖ ≤ ‖T x‖) :
    Module.Finite 𝕜 M :=
  moduleFinite_of_embed_symm
    (fun _ hN S _ hd hS ↦ ZeroAtInftyContinuousMap.moduleFinite_of_closed_of_embed_lp hp hN S hd hS)
    hM_closed T hc hT

end PairwiseTotalIncomparability

end
