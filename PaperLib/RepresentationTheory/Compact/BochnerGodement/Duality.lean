module

public import PaperLib.RepresentationTheory.Compact.BochnerGodement.Synthesis

/-!
# Noncommutative Bochner–Godement Duality and Uniform Reconstruction

Forward GNS positivity, approximate-identity trace bounds, the noncommutative Bochner–Godement
theorem (`List.TFAE` and `↔` forms), uniform Fourier reconstruction in `C(G, ℂ)`, and identity
trace evaluation formulas on compact topological groups.

## Main declarations

* `TauCeti.isPositive_integral_smul_adjoint_of_isPositiveType`: forward GNS positivity
  (`(a) ⇒ (b)` of Bochner–Godement).
* `TauCeti.isBochnerPositiveFamily_fourierOp_of_forall_isPositive`: approximate-identity trace
  bound (`(b) ⇒ (c)` of Bochner–Godement).
* `TauCeti.bochnerSynthesis_fourierOp_eq_of_isBochnerPositiveFamily`,
  `TauCeti.isPositiveType_tfae`, `TauCeti.isPositiveType_iff_isPositive_integral`,
  `TauCeti.isPositiveType_iff_isPositive_integral_euclidean`,
  `TauCeti.isPositiveType_iff_isBochnerPositiveFamily`: noncommutative Bochner–Godement duality.
* `TauCeti.hasSum_bochnerTerm_fourierOp`, `TauCeti.bochnerSynthesis_fourierOp_eq`,
  `TauCeti.apply_one_eq_tsum_trace_fourierOp`, `TauCeti.re_apply_one_eq_tsum_re_trace_fourierOp`:
  uniform Fourier reconstruction in `C(G, ℂ)` and identity-evaluation trace formulas.
-/

public section

open Filter MeasureTheory Topology
open scoped ComplexOrder ENNReal InnerProductSpace

namespace TauCeti

/-! ### Noncommutative Bochner–Godement theorem and uniform reconstruction -/

section BochnerGodementTheorem

universe u

private lemma continuous_orbit_of_isPositiveType {G H : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {φ : C(G, ℂ)} (hφ : Group.IsPositiveType φ)
    {σ : ContRepresentation ℂ G H} (hσ : σ.IsUnitary) {ξ : H}
    (hξ : ∀ g : G, φ g = ⟪ξ, σ g ξ⟫_ℂ) :
    Continuous fun y : G ↦ σ y ξ := by
  rw [continuous_iff_continuousAt]; intro y₀
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  have hδ : 0 < ε ^ 2 / 2 := by positivity
  have hcomp : Continuous fun y : G ↦ φ (y₀⁻¹ * y) :=
    φ.continuous.comp (continuous_const.mul continuous_id)
  have h1 : Tendsto (fun y : G ↦ φ (y₀⁻¹ * y)) (𝓝 y₀) (𝓝 (φ 1)) := by
    simpa [inv_mul_cancel] using hcomp.tendsto y₀
  filter_upwards [(Metric.tendsto_nhds.mp h1) (ε ^ 2 / 2) hδ] with y hy
  rw [dist_eq_norm] at hy ⊢
  have hnorm_sq : ‖σ y ξ - σ y₀ ξ‖ ^ 2 = 2 * ((φ 1).re - (φ (y₀⁻¹ * y)).re) := by
    rw [@norm_sub_sq ℂ, ← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      hσ.inner_map_map, hσ.inner_map_map, ← hσ.inner_map_inv_mul,
      show ⟪ξ, ξ⟫_ℂ = φ 1 by simpa using (hξ 1).symm, ← hξ (y⁻¹ * y₀),
      show RCLike.re (φ 1) = (φ 1).re from rfl,
      show RCLike.re (φ (y⁻¹ * y₀)) = (φ (y⁻¹ * y₀)).re from rfl,
      show y⁻¹ * y₀ = (y₀⁻¹ * y)⁻¹ by group, hφ.re_map_inv]
    ring
  have hle : (φ 1).re - (φ (y₀⁻¹ * y)).re ≤ ‖φ (y₀⁻¹ * y) - φ 1‖ := by
    rw [norm_sub_rev, ← Complex.sub_re]; exact Complex.re_le_norm _
  have hsq : ‖σ y ξ - σ y₀ ξ‖ ^ 2 < ε ^ 2 := by linarith [hle.trans_lt hy]
  nlinarith [norm_nonneg (σ y ξ - σ y₀ ξ)]

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- **Forward GNS positivity (`(a) ⇒ (b)` of Bochner–Godement).** For any continuous function
`φ : C(G, ℂ)` of positive type and any finite-dimensional continuous unitary representation
`(π, V)` of `G`, the operator `∫ x, φ x • (π x).adjoint ∂haarProb G` is positive self-adjoint. -/
theorem isPositive_integral_smul_adjoint_of_isPositiveType {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {φ : C(G, ℂ)} (hφ : Group.IsPositiveType φ)
    {π : ContRepresentation ℂ G V} (hπ : Continuous π) (hu : π.IsUnitary) :
    (∫ x, φ x • (π x).adjoint ∂haarProb G).IsPositive := by
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  obtain ⟨H, _, _, _, σ, ξ, hσ, hξ⟩ := Group.isPositiveType_iff_exists_isUnitary.mp hφ
  let e := stdOrthonormalBasis ℂ V
  have horb_cont : Continuous fun y : G ↦ σ y ξ := continuous_orbit_of_isPositiveType hφ hσ hξ
  set S : V →L[ℂ] V := ∫ x, φ x • (π x).adjoint ∂haarProb G
  have hS_int : Integrable (fun x : G ↦ φ x • (π x).adjoint) (haarProb G) :=
    integrable_continuousMap G ⟨_, (φ.continuous.smul (hπ.comp continuous_inv)).congr fun x ↦
      congrArg (φ x • ·) (hu.adjoint_eq_inv x).symm⟩
  rw [ContinuousLinearMap.isPositive_iff_complex]; intro v
  have hSv_eq : ⟪v, S v⟫_ℂ = ∫ x, φ x * ⟪π x v, v⟫_ℂ ∂haarProb G := by
    rw [ContinuousLinearMap.integral_apply hS_int]; simp only [smul_apply]
    have hv_int : Integrable (fun x : G ↦ φ x • (π x).adjoint v) (haarProb G) := by
      simpa using (ContinuousLinearMap.apply ℂ V v).integrable_comp hS_int
    have hcomm := (innerSL ℂ v).integral_comp_comm hv_int
    dsimp only [innerSL_apply_apply] at hcomm; rw [← hcomm]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    change ⟪v, φ x • (π x).adjoint v⟫_ℂ = φ x * ⟪π x v, v⟫_ℂ
    rw [inner_smul_right, ContinuousLinearMap.adjoint_inner_right]
  let ψ : Fin (Module.finrank ℂ V) → C(G, H) := fun k ↦
    ⟨fun y ↦ ⟪π y v, e k⟫_ℂ • σ y ξ,
      ((hπ.clm_apply continuous_const).inner continuous_const).smul horb_cont⟩
  let ζ : Fin (Module.finrank ℂ V) → H := fun k ↦ ∫ y, ψ k y ∂haarProb G
  have hnorm_sum : ((∑ k, ‖ζ k‖ ^ 2 : ℝ) : ℂ) = ⟪v, S v⟫_ℂ := by
    rw [Complex.ofReal_sum]
    have hterm : ∀ k, ((‖ζ k‖ ^ 2 : ℝ) : ℂ) =
        ∫ y, ∫ z, (starRingEnd ℂ) ⟪π y v, e k⟫_ℂ * ⟪π z v, e k⟫_ℂ * φ (y⁻¹ * z)
          ∂haarProb G ∂haarProb G := fun k ↦ by
      have hint_ψk : Integrable (ψ k) (haarProb G) := integrable_continuousMap G (ψ k)
      have hsq_eq : ((‖ζ k‖ ^ 2 : ℝ) : ℂ) = ⟪ζ k, ζ k⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; push_cast; rfl
      have h_out : ⟪ζ k, ζ k⟫_ℂ = ∫ y, ⟪ψ k y, ζ k⟫_ℂ ∂haarProb G := by
        calc ⟪ζ k, ζ k⟫_ℂ = (starRingEnd ℂ) ⟪ζ k, ζ k⟫_ℂ := (inner_conj_symm _ _).symm
          _ = ∫ y, (starRingEnd ℂ) ⟪ζ k, ψ k y⟫_ℂ ∂haarProb G := by
              rw [← integral_inner hint_ψk (ζ k), ← integral_conj]
          _ = ∫ y, ⟪ψ k y, ζ k⟫_ℂ ∂haarProb G :=
              integral_congr_ae (Eventually.of_forall fun _ ↦ inner_conj_symm _ _)
      rw [hsq_eq, h_out]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); dsimp only
      have h_in : ⟪ψ k y, ζ k⟫_ℂ = ∫ z, ⟪ψ k y, ψ k z⟫_ℂ ∂haarProb G := by
        simpa [ζ] using ((innerSL ℂ (ψ k y)).integral_comp_comm hint_ψk).symm
      rw [h_in]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only [ψ, ContinuousMap.coe_mk]
      rw [inner_smul_left, inner_smul_right, ← hσ.inner_map_inv_mul, ← hξ]
      ring
    simp_rw [hterm]
    have hint_outer : ∀ k, Integrable (fun y : G ↦
        ∫ z, (starRingEnd ℂ) ⟪π y v, e k⟫_ℂ * ⟪π z v, e k⟫_ℂ * φ (y⁻¹ * z) ∂haarProb G)
        (haarProb G) := fun k ↦ by
      let Fk : C(G, C(G, ℂ)) := ContinuousMap.curry ⟨fun p : G × G ↦
        (starRingEnd ℂ) ⟪π p.1 v, e k⟫_ℂ * ⟪π p.2 v, e k⟫_ℂ * φ (p.1⁻¹ * p.2), by fun_prop⟩
      let gCM : C(G, ℂ) := ⟨fun y ↦ haarAverage G (𝕜 := ℂ) (Fk y),
        (haarAverage G (𝕜 := ℂ)).continuous.comp Fk.continuous⟩
      exact (integrable_continuousMap G gCM).congr
        (Eventually.of_forall fun y ↦ haarAverage_apply G (Fk y))
    rw [← integral_finsetSum _ fun k _ ↦ hint_outer k, hSv_eq]
    have hparseval : ∀ y z : G,
        (∑ k, (starRingEnd ℂ) ⟪π y v, e k⟫_ℂ * ⟪π z v, e k⟫_ℂ * φ (y⁻¹ * z)) =
        φ (y⁻¹ * z) * ⟪π z v, π y v⟫_ℂ := fun y z ↦ by
      rw [← Finset.sum_mul, mul_comm _ (φ (y⁻¹ * z))]; congr 1
      rw [← e.repr.inner_map_map (π z v) (π y v), EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Pi.star_apply, RCLike.star_def, e.repr_apply_apply, e.repr_apply_apply,
        ← inner_conj_symm (π y v) (e k), ← inner_conj_symm (π z v) (e k), RCLike.conj_conj]
    have dinner : ∀ y : G,
        (∑ k, ∫ z, (starRingEnd ℂ) ⟪π y v, e k⟫_ℂ * ⟪π z v, e k⟫_ℂ * φ (y⁻¹ * z) ∂haarProb G) =
        ∫ x, φ x * ⟪π x v, v⟫_ℂ ∂haarProb G := fun y ↦ by
      rw [← integral_finsetSum _ fun k _ ↦ integrable_continuousMap G
        ⟨fun z ↦ (starRingEnd ℂ) ⟪π y v, e k⟫_ℂ * ⟪π z v, e k⟫_ℂ * φ (y⁻¹ * z), by fun_prop⟩]
      simp_rw [hparseval y]
      rw [← integral_mul_left_eq_self (fun z ↦ φ (y⁻¹ * z) * ⟪π z v, π y v⟫_ℂ) y]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
      rw [inv_mul_cancel_left, map_mul, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, hu.inner_map_map]
    rw [integral_congr_ae (Eventually.of_forall dinner), integral_const]; simp
  have hsym : ⟪S v, v⟫_ℂ = ((∑ k, ‖ζ k‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm (S v) v, ← hnorm_sum, Complex.conj_ofReal]
  rw [hsym]; simp only [RCLike.re_to_complex, Complex.ofReal_re, true_and]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma fourierOp_mollifier_isSelfAdjoint {U : Set G} {k : C(G, ℂ)}
    (hk : IsMollifier U k) (m : IrrepModel ℂ G) :
    IsSelfAdjoint (m.fourierOp k) := by
  have hconv : convInvolution k = k := by
    ext g; rw [convInvolution_apply, RCLike.star_def, ← hk.inv_apply_eq_conj, inv_inv]
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, ← m.fourierOp_convInvolution, hconv]

private lemma continuousConv_mollifier_nonneg_and_integral {U : Set G} {k : C(G, ℂ)}
    (hk : IsMollifier U k) :
    (∀ x : G, 0 ≤ continuousConv k k x) ∧ ∫ x, continuousConv k k x ∂haarProb G = 1 := by
  refine ⟨fun x ↦ ?_, ?_⟩
  · rw [continuousConv_apply_eq_integral_mul_inv]
    have hint_r : Integrable (fun y : G ↦ ‖k (x * y⁻¹)‖ * ‖k y‖) (haarProb G) :=
      integrable_continuousMap G ⟨_, (continuous_norm.comp
        (k.continuous.comp (continuous_const.mul continuous_inv))).mul
          (continuous_norm.comp k.continuous)⟩
    have hcomm := Complex.ofRealCLM.integral_comp_comm hint_r
    have heq : ∫ y, k (x * y⁻¹) * k y ∂haarProb G =
        Complex.ofRealCLM (∫ y, ‖k (x * y⁻¹)‖ * ‖k y‖ ∂haarProb G) := by
      rw [← hcomm]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); dsimp only
      have h1 := hk.apply_eq_norm (x * y⁻¹); have h2 := hk.apply_eq_norm y
      conv_lhs => rw [h1, h2]
      exact (Complex.ofReal_mul _ _).symm
    rw [heq]; exact RCLike.ofReal_nonneg.mpr (integral_nonneg fun _ ↦ by positivity)
  · let Ψ : C(G, C(G, ℂ)) :=
      ContinuousMap.curry ⟨fun p : G × G ↦ k p.1 * k (p.1⁻¹ * p.2), by fun_prop⟩
    have hintΨ : Integrable Ψ (haarProb G) := integrable_continuousMap G Ψ
    have hkk : continuousConv k k = ∫ z, Ψ z ∂haarProb G := by
      ext x; rw [continuousConv_apply_eq_integral_inv_mul]
      simpa [Ψ] using (ContinuousMap.evalCLM ℂ x).integral_comp_comm hintΨ
    rw [← haarAverage_apply G (𝕜 := ℝ) (continuousConv k k), hkk,
      ← (haarAverage G (𝕜 := ℝ) (V := ℂ)).integral_comp_comm hintΨ]
    have h_inner : ∀ z : G, haarAverage G (𝕜 := ℝ) (Ψ z) = k z := fun z ↦ by
      rw [haarAverage_apply]; change ∫ x, k z * k (z⁻¹ * x) ∂haarProb G = k z
      rw [integral_const_mul, integral_mul_left_eq_self k z⁻¹, hk.integral_eq_one, mul_one]
    rw [integral_congr_ae (Eventually.of_forall h_inner), hk.integral_eq_one]

private lemma tendsto_fourierOp_mollifier (m : IrrepModel ℂ G)
    (k : {U : Set G // U ∈ 𝓝 (1 : G)} → C(G, ℂ)) (hk : ∀ U, IsMollifier U.val (k U)) :
    Tendsto (fun U : {U : Set G // U ∈ 𝓝 (1 : G)} ↦ m.fourierOp (k U))
      atBot (𝓝 (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m.dim)))) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have hadj_cont : Continuous fun x : G ↦ (m.rep x).adjoint :=
    (m.continuous_rep.comp continuous_inv).congr fun x ↦ (m.isUnitary.adjoint_eq_inv x).symm
  have h1 : (m.rep 1).adjoint = ContinuousLinearMap.id ℂ _ := by
    rw [map_one, ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id]
  have htend : Tendsto (fun x : G ↦ (m.rep x).adjoint) (𝓝 1)
      (𝓝 (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m.dim)))) := h1 ▸ hadj_cont.tendsto 1
  let V : Set G := (fun x : G ↦ (m.rep x).adjoint) ⁻¹'
    Metric.closedBall (ContinuousLinearMap.id ℂ _) (ε / 2)
  have hV : V ∈ 𝓝 (1 : G) := htend (Metric.closedBall_mem_nhds _ (half_pos hε))
  filter_upwards [eventually_le_atBot (⟨V, hV⟩ : {U : Set G // U ∈ 𝓝 (1 : G)})] with U hUV
  have hkV : IsMollifier V (k U) := (hk U).mono hUV
  rw [dist_eq_norm]
  have hid : ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m.dim)) =
      ∫ x, k U x • ContinuousLinearMap.id ℂ _ ∂haarProb G := by
    rw [integral_smul_const, hkV.integral_eq_one, one_smul]
  rw [IrrepModel.fourierOp_def, hid,
    ← integral_sub (m.integrable_smul_adjoint (integrable_continuousMap G (k U)))
      ((integrable_continuousMap G (k U)).smul_const _)]
  calc ‖∫ x, (k U x • (m.rep x).adjoint - k U x • ContinuousLinearMap.id ℂ _) ∂haarProb G‖
      ≤ ∫ x, ‖k U x‖ * (ε / 2) ∂haarProb G := by
        refine norm_integral_le_of_norm_le ((integrable_continuousMap G (k U)).norm.mul_const _)
          (Eventually.of_forall fun x ↦ ?_)
        rw [← smul_sub, norm_smul]
        by_cases hx : x ∈ V
        · have hx' : ‖(m.rep x).adjoint - ContinuousLinearMap.id ℂ _‖ ≤ ε / 2 := by
            simpa [V, Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm] using hx
          exact mul_le_mul_of_nonneg_left hx' (norm_nonneg _)
        · simp [hkV.eq_zero_of_notMem x hx]
    _ = ε / 2 := by rw [integral_mul_const, hkV.integral_norm_eq_one, one_mul]
    _ < ε := half_lt_self hε

/-- **Approximate-identity trace bound (`(b) ⇒ (c)` of Bochner–Godement).** If every skeleton
Fourier coefficient `(models i).fourierOp φ` of `φ : C(G, ℂ)` is positive self-adjoint, then the
Fourier operator family `i ↦ (models i).fourierOp φ` is Bochner trace-summable positive with total
weighted trace bounded by `‖φ‖`. -/
theorem isBochnerPositiveFamily_fourierOp_of_forall_isPositive {ι : Type*}
    {models : ι → IrrepModel ℂ G} (h : IsIrrepSkeleton models) {φ : C(G, ℂ)}
    (hpos : ∀ i : ι, ((models i).fourierOp φ).IsPositive) :
    IsBochnerPositiveFamily models (fun i ↦ (models i).fourierOp φ) := by
  refine isBochnerPositiveFamily_iff.mpr ⟨hpos, summable_of_sum_le (c := ‖φ‖)
    (fun i ↦ mul_nonneg (Nat.cast_nonneg _)
      (Complex.nonneg_iff.mp (hpos i).toLinearMap.trace_nonneg).1) fun S ↦ ?_⟩
  obtain ⟨k, hk, -⟩ := exists_isMollifier_tendsto_convolutionCLM_toLp ℂ G
  let h_ker : {U : Set G // U ∈ 𝓝 (1 : G)} → C(G, ℂ) := fun U ↦ continuousConv (k U) (k U)
  have h_bound : ∀ U : {U : Set G // U ∈ 𝓝 (1 : G)},
      (∑ i ∈ S, ((models i).dim : ℝ) *
        (LinearMap.trace ℂ _
          ((models i).fourierOp (k U) ∘L (models i).fourierOp φ ∘L
            (models i).fourierOp (k U)).toLinearMap).re) ≤ ‖φ‖ := fun U ↦ by
    have hparseval := tsum_trace_adjoint_fourierOp h
      (ContinuousMap.toLp 2 (haarProb G) ℂ (h_ker U)) (ContinuousMap.toLp 2 (haarProb G) ℂ φ)
    have hsa : ∀ i : ι, ((models i).fourierOp (k U)).adjoint = (models i).fourierOp (k U) :=
      fun i ↦ fourierOp_mollifier_isSelfAdjoint (hk U) (models i)
    have hterm_re : ∀ i : ι,
        (((models i).dim : ℂ) * LinearMap.trace ℂ _
          (((models i).fourierOp (ContinuousMap.toLp 2 (haarProb G) ℂ (h_ker U))).adjoint ∘L
            (models i).fourierOp (ContinuousMap.toLp 2 (haarProb G) ℂ φ)).toLinearMap).re =
        ((models i).dim : ℝ) * (LinearMap.trace ℂ _
          ((models i).fourierOp (k U) ∘L (models i).fourierOp φ ∘L
            (models i).fourierOp (k U)).toLinearMap).re := fun i ↦ by
      rw [(models i).fourierOp_congr_ae
          (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (haarProb G) (h_ker U)),
        (models i).fourierOp_congr_ae
          (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (haarProb G) φ),
        IrrepModel.fourierOp_continuousConv, ContinuousLinearMap.adjoint_comp, hsa i,
        ← Complex.ofReal_natCast, Complex.re_ofReal_mul, ContinuousLinearMap.comp_assoc,
        ContinuousLinearMap.toLinearMap_comp, LinearMap.trace_comp_comm']
      rfl
    have hterm_nn : ∀ i : ι, 0 ≤ ((models i).dim : ℝ) * (LinearMap.trace ℂ _
        ((models i).fourierOp (k U) ∘L (models i).fourierOp φ ∘L
          (models i).fourierOp (k U)).toLinearMap).re := fun i ↦ by
      refine mul_nonneg (Nat.cast_nonneg _) ?_
      have hKPK : ((models i).fourierOp (k U) ∘L (models i).fourierOp φ ∘L
          (models i).fourierOp (k U)).IsPositive := by
        simpa [hsa i, ContinuousLinearMap.comp_assoc] using
          (hpos i).conj_adjoint ((models i).fourierOp (k U))
      exact (Complex.nonneg_iff.mp hKPK.toLinearMap.trace_nonneg).1
    have hsum_c := summable_trace_adjoint_fourierOp h
      (ContinuousMap.toLp 2 (haarProb G) ℂ (h_ker U)) (ContinuousMap.toLp 2 (haarProb G) ℂ φ)
    have hsum_re := (Complex.reCLM.summable hsum_c).congr hterm_re
    have htsum_re : (∑' i : ι, ((models i).dim : ℝ) * (LinearMap.trace ℂ _
        ((models i).fourierOp (k U) ∘L (models i).fourierOp φ ∘L
          (models i).fourierOp (k U)).toLinearMap).re) =
        (⟪ContinuousMap.toLp 2 (haarProb G) ℂ (h_ker U),
          ContinuousMap.toLp 2 (haarProb G) ℂ φ⟫_ℂ).re :=
      (tsum_congr fun i ↦ (hterm_re i).symm).trans
        ((Complex.reCLM.map_tsum hsum_c).symm.trans (congrArg Complex.re hparseval))
    obtain ⟨hh_nn, hh_int⟩ := continuousConv_mollifier_nonneg_and_integral (hk U)
    have hnorm1 : ∫ x, ‖h_ker U x‖ ∂haarProb G = 1 := by
      have hc := Complex.ofRealCLM.integral_comp_comm (integrable_continuousMap G (h_ker U)).norm
      have hc' : Complex.ofRealCLM (∫ x, ‖h_ker U x‖ ∂haarProb G) = 1 := by
        rw [← hc, ← hh_int]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ RCLike.norm_of_nonneg' (hh_nn x))
      exact congrArg Complex.re hc'
    have hinner_le : (⟪ContinuousMap.toLp 2 (haarProb G) ℂ (h_ker U),
        ContinuousMap.toLp 2 (haarProb G) ℂ φ⟫_ℂ).re ≤ ‖φ‖ := by
      rw [ContinuousMap.inner_toLp]
      refine (Complex.re_le_norm _).trans ?_
      calc ‖∫ x, φ x * (starRingEnd ℂ) (h_ker U x) ∂haarProb G‖
          ≤ ∫ x, ‖h_ker U x‖ * ‖φ‖ ∂haarProb G :=
            norm_integral_le_of_norm_le ((integrable_continuousMap G (h_ker U)).norm.mul_const ‖φ‖)
              (Eventually.of_forall fun x ↦ by
                rw [norm_mul, RCLike.norm_conj, mul_comm]
                exact mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm x) (norm_nonneg _))
        _ = ‖φ‖ := by rw [integral_mul_const, hnorm1, one_mul]
    exact (hsum_re.sum_le_tsum S fun i _ ↦ hterm_nn i).trans (htsum_re.le.trans hinner_le)
  have htend_sum : Tendsto (fun U : {U : Set G // U ∈ 𝓝 (1 : G)} ↦
      ∑ i ∈ S, ((models i).dim : ℝ) * (LinearMap.trace ℂ _
        ((models i).fourierOp (k U) ∘L (models i).fourierOp φ ∘L
          (models i).fourierOp (k U)).toLinearMap).re)
      atBot (𝓝 (∑ i ∈ S, ((models i).dim : ℝ) *
        (LinearMap.trace ℂ _ ((models i).fourierOp φ).toLinearMap).re)) := by
    refine tendsto_finsetSum S fun i _ ↦ Tendsto.const_mul _ ?_
    have htK := tendsto_fourierOp_mollifier (models i) k hk
    let Sandwich : (EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
          EuclideanSpace ℂ (Fin (models i).dim)) ×
        (EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
          EuclideanSpace ℂ (Fin (models i).dim)) →
        EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
          EuclideanSpace ℂ (Fin (models i).dim) :=
      fun p ↦ p.1 ∘L (models i).fourierOp φ ∘L p.2
    have hSand_cont : Continuous Sandwich :=
      continuous_fst.clm_comp (continuous_const.clm_comp continuous_snd)
    have ht_op : Tendsto (fun U ↦
        (models i).fourierOp (k U) ∘L (models i).fourierOp φ ∘L (models i).fourierOp (k U))
        atBot (𝓝 ((models i).fourierOp φ)) := by
      have hid_sand : Sandwich (ContinuousLinearMap.id ℂ _, ContinuousLinearMap.id ℂ _) =
          (models i).fourierOp φ := by simp [Sandwich]
      exact hid_sand ▸ (hSand_cont.tendsto _).comp (htK.prodMk_nhds htK)
    have ht_tr := ((traceCLM ℂ (EuclideanSpace ℂ (Fin (models i).dim))).continuous.tendsto _).comp
      ht_op
    simpa only [Function.comp_def, traceCLM_apply] using
      (Complex.continuous_re.continuousAt.tendsto).comp ht_tr
  exact le_of_tendsto htend_sum (Eventually.of_forall h_bound)

/-- **Uniform Fourier synthesis identity `bochnerSynthesis = φ` for continuous positive-type
functions.** -/
theorem bochnerSynthesis_fourierOp_eq_of_isBochnerPositiveFamily {ι : Type*}
    {models : ι → IrrepModel ℂ G} (h : IsIrrepSkeleton models) {φ : C(G, ℂ)}
    (hB : IsBochnerPositiveFamily models (fun i ↦ (models i).fourierOp φ)) :
    bochnerSynthesis models (fun i ↦ (models i).fourierOp φ) = φ := by
  let g : C(G, ℂ) := bochnerSynthesis models (fun i ↦ (models i).fourierOp φ) - φ
  have hg_four : ∀ i : ι, (models i).fourierOp (ContinuousMap.toLp 2 (haarProb G) ℂ g) = 0 := by
    intro i
    rw [(models i).fourierOp_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (haarProb G) g),
      show (g : G → ℂ) = (bochnerSynthesis models (fun j ↦ (models j).fourierOp φ) : G → ℂ) -
        (φ : G → ℂ) from rfl,
      (models i).fourierOp_sub
        (integrable_continuousMap G (bochnerSynthesis models fun j ↦ (models j).fourierOp φ))
        (integrable_continuousMap G φ),
      fourierOp_bochnerSynthesis h hB i, sub_self]
  have hlp0 := eq_zero_of_fourierOp_eq_zero_l2 h hg_four
  exact sub_eq_zero.mp <| ContinuousMap.toLp_injective (E := ℂ) (𝕜 := ℂ) (p := 2) (haarProb G)
    (hlp0.trans (map_zero _).symm)

/-- **The Noncommutative Bochner–Godement Theorem (`List.TFAE` form)** equating
`Group.IsPositiveType φ`, positivity of `∫ x, φ x • (π x).adjoint ∂haarProb G` on all
finite-dimensional continuous unitary representations, and `IsBochnerPositiveFamily`. -/
theorem isPositiveType_tfae {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) (φ : C(G, ℂ)) :
    [Group.IsPositiveType φ,
      ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
        (π : ContRepresentation ℂ G V),
        Continuous π → π.IsUnitary → (∫ x, φ x • (π x).adjoint ∂haarProb G).IsPositive,
      ∀ (n : ℕ) (π : ContRepresentation ℂ G (EuclideanSpace ℂ (Fin n))),
        Continuous π → π.IsUnitary → (∫ x, φ x • (π x).adjoint ∂haarProb G).IsPositive,
      IsBochnerPositiveFamily models (fun i ↦ (models i).fourierOp φ)].TFAE := by
  tfae_have 1 → 2 := fun hφ V _ _ _ π hπ hu ↦
    isPositive_integral_smul_adjoint_of_isPositiveType hφ hπ hu
  tfae_have 2 → 3 := fun hall n π hπ hu ↦ by
    let V : Type u := EuclideanSpace ℂ (ULift.{u} (Fin n))
    let uEquiv : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] V :=
      (EuclideanSpace.basisFun (Fin n) ℂ).equiv
        (EuclideanSpace.basisFun (ULift.{u} (Fin n)) ℂ) Equiv.ulift.symm
    let πV : ContRepresentation ℂ G V :=
      ContinuousLinearEquiv.congr uEquiv.toContinuousLinearEquiv π
    have hπV : Continuous πV := ContinuousLinearEquiv.continuous_congr _ hπ
    have huV : πV.IsUnitary := hu.congr uEquiv
    have hposV := hall V πV hπV huV
    have hconj : ∫ x, φ x • (π x).adjoint ∂haarProb G =
        uEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
          (∫ x, φ x • (πV x).adjoint ∂haarProb G) ∘L
          uEquiv.toContinuousLinearEquiv.toContinuousLinearMap := by
      let L : (V →L[ℂ] V) →L[ℂ] (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
        (ContinuousLinearMap.compL ℂ _ _ _
          uEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
          ((ContinuousLinearMap.compL ℂ _ _ _).flip
            uEquiv.toContinuousLinearEquiv.toContinuousLinearMap)
      have hintV : Integrable (fun x : G ↦ φ x • (πV x).adjoint) (haarProb G) :=
        integrable_continuousMap G ⟨_, (φ.continuous.smul (hπV.comp continuous_inv)).congr
          fun x ↦ congrArg (φ x • ·) (huV.adjoint_eq_inv x).symm⟩
      change _ = L (∫ x, φ x • (πV x).adjoint ∂haarProb G)
      rw [← L.integral_comp_comm hintV]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ContinuousLinearMap.ext fun w ↦ ?_)
      change (φ x • (π x).adjoint) w = uEquiv.symm ((φ x • (πV x).adjoint) (uEquiv w))
      rw [smul_apply, smul_apply, map_smul, hu.adjoint_eq_inv, huV.adjoint_eq_inv]
      simp [πV]
    rw [hconj, ← ContinuousLinearMap.isPositive_toLinearMap_iff]
    change (uEquiv.symm.toLinearMap ∘ₗ (∫ x, φ x • (πV x).adjoint ∂haarProb G).toLinearMap ∘ₗ
      uEquiv.symm.symm.toLinearMap).IsPositive
    rwa [LinearMap.isPositive_linearIsometryEquiv_conj_iff,
      ContinuousLinearMap.isPositive_toLinearMap_iff]
  tfae_have 3 → 4 := fun heuc ↦
    isBochnerPositiveFamily_fourierOp_of_forall_isPositive h fun i ↦ by
      rw [IrrepModel.fourierOp_def]
      exact heuc (models i).dim (models i).rep (models i).continuous_rep (models i).isUnitary
  tfae_have 4 → 1 := fun hB ↦ by
    rw [← bochnerSynthesis_fourierOp_eq_of_isBochnerPositiveFamily h hB]
    exact isPositiveType_bochnerSynthesis hB
  tfae_finish

/-- Equivalence `(a) ↔ (b)` of the noncommutative Bochner–Godement theorem across general
finite-dimensional inner product spaces. -/
theorem isPositiveType_iff_isPositive_integral (φ : C(G, ℂ)) :
    Group.IsPositiveType φ ↔
      ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
        (π : ContRepresentation ℂ G V),
        Continuous π → π.IsUnitary → (∫ x, φ x • (π x).adjoint ∂haarProb G).IsPositive :=
  (isPositiveType_tfae (isIrrepSkeleton_model ℂ G) φ).out 1 2

/-- Equivalence `(a) ↔ (b)` of the noncommutative Bochner–Godement theorem on standard Euclidean
carriers `EuclideanSpace ℂ (Fin n)`. -/
theorem isPositiveType_iff_isPositive_integral_euclidean (φ : C(G, ℂ)) :
    Group.IsPositiveType φ ↔
      ∀ (n : ℕ) (π : ContRepresentation ℂ G (EuclideanSpace ℂ (Fin n))),
        Continuous π → π.IsUnitary → (∫ x, φ x • (π x).adjoint ∂haarProb G).IsPositive :=
  (isPositiveType_tfae (isIrrepSkeleton_model ℂ G) φ).out 1 3

/-- **Noncommutative Bochner–Godement Theorem (`↔` form):** `φ : C(G, ℂ)` is of positive type iff
its operator-valued Fourier family over `models` is Bochner trace-summable positive. -/
theorem isPositiveType_iff_isBochnerPositiveFamily {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) (φ : C(G, ℂ)) :
    Group.IsPositiveType φ ↔
      IsBochnerPositiveFamily models (fun i ↦ (models i).fourierOp φ) :=
  (isPositiveType_tfae h φ).out 1 4

/-- **Uniform reconstruction in `C(G, ℂ)` (`HasSum` form)** for any continuous function of positive
type. -/
theorem hasSum_bochnerTerm_fourierOp {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) {φ : C(G, ℂ)} (hφ : Group.IsPositiveType φ) :
    HasSum (fun i : ι ↦ bochnerTerm (models i) ((models i).fourierOp φ)) φ := by
  have hB := (isPositiveType_iff_isBochnerPositiveFamily h φ).mp hφ
  simpa only [bochnerSynthesis_fourierOp_eq_of_isBochnerPositiveFamily h hB] using
    hasSum_bochnerTerm hB

/-- **Uniform reconstruction (`bochnerSynthesis = φ`)** for any continuous function of positive
type. -/
theorem bochnerSynthesis_fourierOp_eq {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) {φ : C(G, ℂ)} (hφ : Group.IsPositiveType φ) :
    bochnerSynthesis models (fun i ↦ (models i).fourierOp φ) = φ :=
  bochnerSynthesis_fourierOp_eq_of_isBochnerPositiveFamily h
    ((isPositiveType_iff_isBochnerPositiveFamily h φ).mp hφ)

/-- **Identity-evaluation trace formula** `φ 1 = ∑' i, d_i * tr(fourierOp φ)` for continuous
positive-type `φ`. -/
theorem apply_one_eq_tsum_trace_fourierOp {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) {φ : C(G, ℂ)} (hφ : Group.IsPositiveType φ) :
    φ 1 = ∑' i : ι, ((models i).dim : ℂ) *
      LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (models i).dim))
        ((models i).fourierOp φ).toLinearMap := by
  have hB := (isPositiveType_iff_isBochnerPositiveFamily h φ).mp hφ
  have heval := bochnerSynthesis_apply hB 1
  rw [bochnerSynthesis_fourierOp_eq h hφ] at heval
  refine heval.trans (tsum_congr fun i ↦ ?_)
  rw [map_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]

/-- Real-part trace identity `(φ 1).re = ∑' i, d_i * (tr(fourierOp φ)).re` for continuous
positive-type `φ`. -/
theorem re_apply_one_eq_tsum_re_trace_fourierOp {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) {φ : C(G, ℂ)} (hφ : Group.IsPositiveType φ) :
    (φ 1).re = ∑' i : ι, ((models i).dim : ℝ) *
      (LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (models i).dim))
        ((models i).fourierOp φ).toLinearMap).re := by
  have hpt : HasSum (fun i : ι ↦ bochnerTerm (models i) ((models i).fourierOp φ) 1) (φ 1) :=
    (hasSum_bochnerTerm_fourierOp h hφ).mapL (ContinuousMap.evalCLM ℂ 1)
  have hre : HasSum (fun i : ι ↦ (bochnerTerm (models i) ((models i).fourierOp φ) 1).re)
      (φ 1).re := hpt.mapL Complex.reCLM
  rw [← hre.tsum_eq]
  refine tsum_congr fun i ↦ ?_
  rw [bochnerTerm_apply, map_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
    ← Complex.ofReal_natCast, Complex.re_ofReal_mul]

end BochnerGodementTheorem

end TauCeti

end
