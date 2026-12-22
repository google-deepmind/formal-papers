module

public import PaperLib.Analysis.ParabolicCauchyRegularity.DivergenceSystem
public import PaperLib.Analysis.ParabolicCauchyRegularity.SchauderEstimate

import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Slab Coefficient Regularity and Zero-Dimensional Parabolic Regularity

Foundational regularity infrastructure for regular solutions $(u, y)$ of admissible coupled
divergence-form parabolic–ODE systems on $[0, T)$:
1. The degenerate dimension-zero case (`d = 0`), where `EuclideanSpace ℝ (Fin 0)` is a singleton
   and the weak parabolic equation forces $u(t) = u_0$ on $[0, T)$.
2. Weighted seminorm triangle bounds, trajectory Lipschitzness of $y$ on every compact subinterval
   $[0, T_1] \subset [0, T)$, and parabolic $C^{1/2, 1/4}$ Hölder bounds for the divergence-form
   diffusion coefficients $a_{ij}(x, t) = A(y(t), x)_{ij}$ and drift
   $b_j(x, t) = \sum_i \partial_{x_i} A(y(t), x)_{ij}$ with uniform parabolicity on
   $\mathbb{R}^d \times [0, T_1]$.

## Main declarations

- `TauCeti.PDE.parabolic_interior_moment_and_gradient_regularity_dim_zero`: full statement of
  `parabolic_interior_moment_and_gradient_regularity` in dimension `d = 0`.
- `TauCeti.PDE.weightedSpaceLNorm_add_le`, `TauCeti.PDE.weightedSpaceLNorm_neg`,
  `TauCeti.PDE.abs_weightedSpaceLNorm_sub_le`: triangle bounds for `weightedSpaceLNorm`.
- `TauCeti.PDE.IsRegularParabolicODESolutionOn.exists_lipschitz_ode_on_Icc`: uniform Lipschitz
  bound on the ODE curve $y$ on every closed subinterval $[0, T_1] \subset [0, T)$.
- `TauCeti.PDE.IsRegularParabolicODESolutionOn.exists_parabolic_holder_coeffs_on_slab`:
  parabolic `HolderSpace (1 / 2)` realizations of $a_{ij}$ and $b_j$ with uniform parabolicity on
  $\mathbb{R}^d \times [0, T_1]$.
-/

@[expose] public section

namespace TauCeti.PDE

open Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal InnerProductSpace NNReal
  Topology

/-! ### 1. Zero-Dimensional Case (`d = 0`) -/

section DimZero

private lemma eq_zero_of_dim_zero (v : EuclideanSpace ℝ (Fin 0)) : v = 0 :=
  Subsingleton.elim v 0

private lemma volume_univ_dim_zero :
    volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
  rw [volume_euclideanSpace_eq_dirac]; simp

private lemma integral_dim_zero (f : EuclideanSpace ℝ (Fin 0) → ℝ) :
    ∫ v, f v = f 0 := by
  have hconst : f = fun _ ↦ f 0 := funext fun v ↦ congrArg f (eq_zero_of_dim_zero v)
  rw [hconst, integral_const, smul_eq_mul, Measure.real_def, volume_univ_dim_zero,
    ENNReal.toReal_one, one_mul]

private lemma gradient_dim_zero (f : EuclideanSpace ℝ (Fin 0) → ℝ)
    (v : EuclideanSpace ℝ (Fin 0)) : gradient f v = 0 :=
  eq_zero_of_dim_zero _

private lemma wholeSpaceWeakGradient_dim_zero (f : EuclideanSpace ℝ (Fin 0) → ℝ)
    (v : EuclideanSpace ℝ (Fin 0)) : wholeSpaceWeakGradient f v = 0 :=
  eq_zero_of_dim_zero _

private lemma pointwiseDiv_dim_zero
    (F : EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0))
    (v : EuclideanSpace ℝ (Fin 0)) : pointwiseDiv F v = 0 := by
  have hF : DifferentiableAt ℝ F v := by
    have hconst : F = fun _ ↦ 0 := funext fun w ↦ eq_zero_of_dim_zero (F w)
    rw [hconst]; exact differentiableAt_const 0
  rw [pointwiseDiv_eq_sum hF]; simp

private lemma dim_zero_u_eq_u0 {m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin 0) → Matrix (Fin 0) (Fin 0) ℝ}
    {B : (EuclideanSpace ℝ (Fin 0) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {u₀ : EuclideanSpace ℝ (Fin 0) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
    {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin 0) → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y) :
    ∀ t ∈ Set.Ico 0 T, u t = u₀ := by
  have hcont_oo : ContinuousOn (fun t ↦ u t 0) (Set.Ioo 0 T) := by
    intro t₀ ht₀
    have hlim := hsol.tendsto_parabolicInitialSpaceNorm_interior ht₀
    have hle : ∀ t ∈ Set.Ioo 0 T, |u t 0 - u t₀ 0| ≤ parabolicInitialSpaceNorm (u t - u t₀) := by
      intro t ht
      have h1 : MemWeightedSpaceL 1 (u t - u t₀) :=
        (hsol.2.2.2.2.2.2.2.1 t ht).1.1.sub (hsol.2.2.2.2.2.2.2.1 t₀ ht₀).1.1
      have habs := abs_integral_le_weightedSpaceLNorm_one h1
      rw [integral_dim_zero] at habs
      exact habs.trans (le_add_of_nonneg_right ENNReal.toReal_nonneg)
    refine (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_).mono_left nhdsWithin_le_nhds
    filter_upwards [isOpen_Ioo.mem_nhds ht₀, hlim.eventually (Metric.ball_mem_nhds 0 hε)] with
      t ht hball
    rw [Real.dist_eq]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (parabolicInitialSpaceNorm_nonneg _)] at hball
    exact (hle t ht).trans_lt hball
  have hlim_zero : Tendsto (fun t ↦ u t 0) (𝓝[>] 0) (𝓝 (u₀ 0)) := by
    have hlim := hsol.tendsto_weightedSpaceLNorm_zero hinit.1.1
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [Ioo_mem_nhdsGT hsol.1, hlim.eventually (Metric.ball_mem_nhds 0 hε)] with
      t ht hball
    have h1 : MemWeightedSpaceL 1 (u t - u₀) := (hsol.2.2.2.2.2.2.2.1 t ht).1.1.sub hinit.1.1
    have habs := abs_integral_le_weightedSpaceLNorm_one h1
    rw [integral_dim_zero] at habs
    rw [Real.dist_eq]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (weightedSpaceLNorm_nonneg 1 _)] at hball
    exact (show |u t 0 - u₀ 0| ≤ _ from habs).trans_lt hball
  have hweak_zero : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ u t 0) (fun _ ↦ (0 : ℝ)) 1 := by
    rw [TauCeti.hasWeakLineDerivOn_iff (Ω := ⟨Set.Ioo 0 T, isOpen_Ioo⟩)
      (hcont_oo.locallyIntegrableOn measurableSet_Ioo) (locallyIntegrableOn_const (0 : ℝ))]
    intro φ hφ hφc hφs
    let ψ : ℝ × EuclideanSpace ℝ (Fin 0) → ℝ := fun p ↦ φ p.1
    have hsub : tsupport ψ ⊆ tsupport φ ×ˢ Set.univ :=
      closure_minimal (fun p hp ↦ ⟨subset_tsupport φ hp, trivial⟩)
        ((isClosed_tsupport φ).prod isClosed_univ)
    have hψ : IsSpacetimeTestFunctionOn T ψ :=
      ⟨hφ.comp contDiff_fst,
        IsCompact.of_isClosed_subset (hφc.prod isCompact_univ) (isClosed_tsupport ψ) hsub,
        fun p hp ↦ ⟨hφs (hsub hp).1, trivial⟩⟩
    have hweak := (hsol.2.2.2.2.2.2.2.2.2.2.2 ψ hψ).2.2
    have hgrad_zero : ∀ t, ∫ v, inner ℝ (gradient (fun w ↦ ψ (t, w)) v)
        ((A (y t) v).toEuclideanLin (wholeSpaceWeakGradient (u t) v)) = 0 := fun t ↦ by
      simp [gradient_dim_zero]
    simp_rw [hgrad_zero, integral_zero, add_zero, neg_eq_zero, integral_dim_zero] at hweak
    simp only [smul_eq_mul, mul_zero, integral_zero, neg_zero]
    have hline : ∀ t, lineDeriv ℝ φ t 1 = deriv φ t := fun t ↦ by
      rw [(hφ.differentiable (by simp) t).lineDeriv_eq_fderiv, fderiv_apply_one_eq_deriv]
    have heq : (∫ t, lineDeriv ℝ φ t 1 * u t 0) = ∫ t in Set.Ioo 0 T, u t 0 * deriv φ t := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioo 0 T) fun t ht ↦ ?_]
      · refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
        rw [hline t, mul_comm]
      · have hnot : t ∉ tsupport φ := fun hm ↦ ht (hφs hm)
        have h0 : φ =ᶠ[𝓝 t] 0 := Filter.mem_of_superset
          ((isClosed_tsupport φ).isOpen_compl.mem_nhds hnot)
          fun _ hs ↦ image_eq_zero_of_notMem_tsupport hs
        rw [hline t, h0.deriv_eq]; simp
    rw [heq]; exact hweak
  obtain ⟨c, hc⟩ := hweak_zero.exists_ae_eq_const
  have hconst_oo : ∀ t ∈ Set.Ioo 0 T, u t 0 = c := by
    have hopen : IsOpen {t ∈ Set.Ioo 0 T | u t 0 ≠ c} := by
      have hne : ContinuousOn (fun t ↦ u t 0 - c) (Set.Ioo 0 T) := hcont_oo.sub continuousOn_const
      have hpre := hne.isOpen_inter_preimage isOpen_Ioo
        (isClosed_singleton (x := (0 : ℝ))).isOpen_compl
      convert hpre using 1
      ext t; simp [sub_eq_zero]
    have hzero : volume {t ∈ Set.Ioo 0 T | u t 0 ≠ c} = 0 := by
      have hrestrict := (ae_restrict_iff' measurableSet_Ioo).mp hc
      rw [ae_iff] at hrestrict
      convert hrestrict using 2
      ext t; simp [and_assoc]
    have hempty : {t ∈ Set.Ioo 0 T | u t 0 ≠ c} = ∅ :=
      (hopen.measure_eq_zero_iff volume).mp hzero
    intro t ht
    by_contra hne
    exact Set.notMem_empty t (hempty ▸ ⟨ht, hne⟩)
  have hc_eq : c = u₀ 0 := by
    have hlim_c : Tendsto (fun t ↦ u t 0) (𝓝[>] 0) (𝓝 c) :=
      tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT hsol.1)
        fun t ht ↦ (hconst_oo t ht).symm)
    exact tendsto_nhds_unique hlim_c hlim_zero
  intro t ht
  ext v
  rw [eq_zero_of_dim_zero v]
  rcases eq_or_lt_of_le ht.1 with rfl | hpos
  · rw [hsol.2.2.1]
  · rw [hconst_oo t ⟨hpos, ht.2⟩, hc_eq]

/-- Full statement of `parabolic_interior_moment_and_gradient_regularity` in dimension `d = 0`. -/
theorem parabolic_interior_moment_and_gradient_regularity_dim_zero {m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin 0) → Matrix (Fin 0) (Fin 0) ℝ}
    {B : (EuclideanSpace ℝ (Fin 0) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {u₀ : EuclideanSpace ℝ (Fin 0) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
    {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin 0) → ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y) :
    (∀ t ∈ Set.Ico 0 T,
      (∫ v, u t v = ∫ v, u₀ v) ∧ eLpNorm (u t) 2 volume ≤ eLpNorm u₀ 2 volume) ∧
    (∀ γ : ℝ, 0 ≤ γ → MemWeightedSpaceL γ u₀ →
      (∀ t ∈ Set.Ico 0 T, MemWeightedSpaceL γ (u t)) ∧
      Filter.Tendsto (fun t ↦ weightedSpaceLENorm γ (u t - u₀)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds 0) ∧
      ∀ χ : ℝ → EuclideanSpace ℝ (Fin 0) → ℝ, IsTemperedMomentWeightOn A y T γ χ →
        ContinuousOn (fun t ↦ ∫ v, χ t v * u t v) (Set.Ico 0 T) ∧
        ∀ t ∈ Set.Ioo 0 T,
          Integrable (fun v ↦ deriv (fun s ↦ χ s v) t * u t v) volume ∧
          Integrable (fun v ↦ inner ℝ (gradient (χ t) v)
            ((A (y t) v).toEuclideanLin (wholeSpaceWeakGradient (u t) v))) volume ∧
          Integrable (fun v ↦ pointwiseDiv
            (fun w ↦ (A (y t) w).toEuclideanLin (gradient (χ t) w)) v * u t v) volume ∧
          HasDerivAt (fun s ↦ ∫ v, χ s v * u s v)
            ((∫ v, deriv (fun s ↦ χ s v) t * u t v) -
              ∫ v, inner ℝ (gradient (χ t) v)
                ((A (y t) v).toEuclideanLin (wholeSpaceWeakGradient (u t) v))) t ∧
          HasDerivAt (fun s ↦ ∫ v, χ s v * u s v)
            ((∫ v, deriv (fun s ↦ χ s v) t * u t v) +
              ∫ v, pointwiseDiv (fun w ↦ (A (y t) w).toEuclideanLin (gradient (χ t) w)) v *
                u t v) t) ∧
    (∀ γ : ℝ, 0 ≤ γ →
      MemLp (fun v ↦ japaneseBracket v ^ (γ / 2) • wholeSpaceWeakGradient u₀ v) 2 volume →
      (∀ t ∈ Set.Ico 0 T,
        MemLp (fun v ↦ japaneseBracket v ^ (γ / 2) • wholeSpaceWeakGradient (u t) v) 2
          volume) ∧
      ∀ K ⊆ U, IsCompact K → ∃ C_K ≥ 0, ∀ t ∈ Set.Ico 0 T,
        (∀ s ∈ Set.Icc 0 t, y s ∈ K) →
        ∫ v, japaneseBracket v ^ γ * ‖wholeSpaceWeakGradient (u t) v‖ ^ 2 ≤
          Real.exp (C_K * t) *
            ∫ v, japaneseBracket v ^ γ * ‖wholeSpaceWeakGradient u₀ v‖ ^ 2) := by
  have hu_eq := dim_zero_u_eq_u0 hinit hsol
  refine ⟨fun t ht ↦ by rw [hu_eq t ht]; exact ⟨rfl, le_rfl⟩, ?_, ?_⟩
  · intro γ _ hu₀_γ
    refine ⟨fun t ht ↦ by rw [hu_eq t ht]; exact hu₀_γ, ?_, fun χ hχ ↦ ?_⟩
    · refine tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT hsol.1)
        fun t ht ↦ ?_)
      rw [hu_eq t ⟨ht.1.le, ht.2⟩, sub_self, weightedSpaceLENorm_apply]
      simp
    · refine ⟨?_, fun t ht ↦ ?_⟩
      · have hcont : ContinuousOn (fun t ↦ χ t 0 * u₀ 0) (Set.Ico 0 T) :=
          (hχ.2.2.1 0).mul continuousOn_const
        refine hcont.congr fun t ht ↦ ?_
        rw [integral_dim_zero, hu_eq t ht]
      · have hderiv_eq : HasDerivAt (fun s ↦ χ s 0 * u₀ 0)
            (deriv (fun s ↦ χ s 0) t * u₀ 0) t :=
          (hχ.2.2.2.1 t ht 0).hasDerivAt.mul_const (u₀ 0)
        have hev : (fun s ↦ ∫ v, χ s v * u s v) =ᶠ[𝓝 t] fun s ↦ χ s 0 * u₀ 0 :=
          Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ by
            rw [integral_dim_zero, hu_eq s ⟨hs.1.le, hs.2⟩]
        have hd : HasDerivAt (fun s ↦ ∫ v, χ s v * u s v)
            (deriv (fun s ↦ χ s 0) t * u₀ 0) t := hderiv_eq.congr_of_eventuallyEq hev
        have hfin : IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ (Fin 0))) :=
          ⟨by rw [volume_univ_dim_zero]; exact ENNReal.one_lt_top⟩
        have hint_const : ∀ f : EuclideanSpace ℝ (Fin 0) → ℝ, Integrable f volume := fun f ↦ by
          have hc : f = fun _ ↦ f 0 := funext fun v ↦ congrArg f (eq_zero_of_dim_zero v)
          rw [hc]; exact integrable_const (f 0)
        refine ⟨hint_const _, hint_const _, hint_const _, ?_, ?_⟩
        · simpa [integral_dim_zero, gradient_dim_zero, hu_eq t ⟨ht.1.le, ht.2⟩] using hd
        · have hrhs : (∫ v, deriv (fun s ↦ χ s v) t * u t v) +
              ∫ v, pointwiseDiv (fun w ↦ (A (y t) w).toEuclideanLin (gradient (χ t) w)) v *
                u t v = deriv (fun s ↦ χ s 0) t * u₀ 0 := by
            rw [integral_dim_zero, integral_dim_zero, pointwiseDiv_dim_zero,
              hu_eq t ⟨ht.1.le, ht.2⟩, zero_mul, add_zero]
          rwa [hrhs]
  · intro γ _ _
    refine ⟨fun t _ ↦ ?_, fun K _ _ ↦ ⟨0, le_rfl, fun t _ _ ↦ ?_⟩⟩
    · simp_rw [wholeSpaceWeakGradient_dim_zero, smul_zero]; exact MemLp.zero
    · simp_rw [wholeSpaceWeakGradient_dim_zero, norm_zero, sq, mul_zero, integral_zero]; simp

end DimZero

/-! ### 2. Weighted Seminorm Bounds, ODE Lipschitzness, and Parabolic Hölder Coefficients -/

section TrajectoryAndCoefficients

variable {d m : ℕ}

/-- Triangle inequality for `weightedSpaceLNorm` on `MemWeightedSpaceL`. -/
theorem weightedSpaceLNorm_add_le {γ : ℝ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemWeightedSpaceL γ f) (hg : MemWeightedSpaceL γ g) :
    weightedSpaceLNorm γ (f + g) ≤ weightedSpaceLNorm γ f + weightedSpaceLNorm γ g := by
  have h1 := eLpNorm_add_le (f := fun v ↦ japaneseBracket v ^ γ * f v)
    (g := fun v ↦ japaneseBracket v ^ γ * g v) (μ := volume) (p := 1) le_rfl
  have h2 := eLpNorm_add_le (f := f) (g := g) (μ := volume) (p := 2) one_le_two
  have he : weightedSpaceLENorm γ (f + g) ≤
      weightedSpaceLENorm γ f + weightedSpaceLENorm γ g := by
    rw [weightedSpaceLENorm_apply, weightedSpaceLENorm_apply, weightedSpaceLENorm_apply,
      show (fun v ↦ japaneseBracket v ^ γ * (f + g) v) =
        (fun v ↦ japaneseBracket v ^ γ * f v) + fun v ↦ japaneseBracket v ^ γ * g v
        from funext fun _ ↦ mul_add _ _ _]
    calc _ ≤ (eLpNorm (fun v ↦ japaneseBracket v ^ γ * f v) 1 volume +
              eLpNorm (fun v ↦ japaneseBracket v ^ γ * g v) 1 volume) +
            (eLpNorm f 2 volume + eLpNorm g 2 volume) := add_le_add h1 h2
      _ = _ := by ac_rfl
  have hf_fin := hf.weightedSpaceLENorm_lt_top.ne
  have hg_fin := hg.weightedSpaceLENorm_lt_top.ne
  rw [(hf.add hg).weightedSpaceLNorm_eq_toReal, hf.weightedSpaceLNorm_eq_toReal,
    hg.weightedSpaceLNorm_eq_toReal, ← ENNReal.toReal_add hf_fin hg_fin]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf_fin, hg_fin⟩) he

/-- Negation invariance for `weightedSpaceLNorm`. -/
lemma weightedSpaceLNorm_neg {γ : ℝ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    weightedSpaceLNorm γ (-f) = weightedSpaceLNorm γ f := by
  rw [weightedSpaceLNorm_apply, weightedSpaceLNorm_apply, lpNorm, lpNorm, lpNorm, lpNorm,
    show (fun v ↦ japaneseBracket v ^ γ * (-f) v) =
      -(fun v ↦ japaneseBracket v ^ γ * f v) from funext fun _ ↦ mul_neg _ _,
    eLpNorm_neg, eLpNorm_neg]

/-- Reverse triangle inequality for `weightedSpaceLNorm` on `MemWeightedSpaceL`. -/
theorem abs_weightedSpaceLNorm_sub_le {γ : ℝ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemWeightedSpaceL γ f) (hg : MemWeightedSpaceL γ g) :
    |weightedSpaceLNorm γ f - weightedSpaceLNorm γ g| ≤ weightedSpaceLNorm γ (f - g) := by
  rw [abs_sub_le_iff]
  constructor
  · have h := weightedSpaceLNorm_add_le (hf.sub hg) hg
    simpa only [sub_add_cancel] using sub_le_iff_le_add.mpr h
  · have h := weightedSpaceLNorm_add_le (hg.sub hf) hf
    have hneg : weightedSpaceLNorm γ (g - f) = weightedSpaceLNorm γ (f - g) := by
      rw [← neg_sub, weightedSpaceLNorm_neg]
    rw [sub_add_cancel, hneg] at h
    linarith

private lemma norm_sub_le_of_deriv_le_on_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {T₁ M : ℝ}
    (hcont : ContinuousOn f (Set.Icc 0 T₁))
    (hdiff : ∀ t ∈ Set.Ioo 0 T₁, DifferentiableAt ℝ f t ∧ ‖deriv f t‖ ≤ M) :
    ∀ s ∈ Set.Icc 0 T₁, ∀ t ∈ Set.Icc 0 T₁, ‖f s - f t‖ ≤ M * |s - t| := by
  have hinner : ∀ a b, 0 < a → a ≤ b → b < T₁ → ‖f b - f a‖ ≤ M * (b - a) := fun a b ha hab hb ↦ by
    have hsub : Set.Icc a b ⊆ Set.Ioo 0 T₁ := fun r hr ↦ ⟨ha.trans_le hr.1, hr.2.trans_lt hb⟩
    have h := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := f) (s := Set.Icc a b) (C := M)
      (fun r hr ↦ (hdiff r (hsub hr)).1) (fun r hr ↦ (hdiff r (hsub hr)).2)
      (convex_Icc a b) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using h
  have hle : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T₁ → ‖f b - f a‖ ≤ M * (b - a) := by
    intro a b ha hab hb
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · let seq : ℕ → ℝ × ℝ := fun n ↦
        (a + (b - a) / (4 * ((n : ℝ) + 1)), b - (b - a) / (4 * ((n : ℝ) + 1)))
      have hseq_pos : ∀ n, 0 < (seq n).1 := fun n ↦ by dsimp [seq]; positivity
      have hseq_le : ∀ n, (seq n).1 ≤ (seq n).2 := fun n ↦ by
        dsimp [seq]
        have h1 : (4 : ℝ) * ((n : ℝ) + 1) ≥ 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have h2 : (b - a) / (4 * ((n : ℝ) + 1)) ≤ (b - a) / 4 :=
          div_le_div_of_nonneg_left (sub_nonneg.mpr hab) (by norm_num) h1
        linarith
      have hseq_lt : ∀ n, (seq n).2 < T₁ := fun n ↦ by
        dsimp [seq]
        have hd : 0 < (b - a) / (4 * ((n : ℝ) + 1)) := by positivity
        linarith
      have hdiv0 : Tendsto (fun n : ℕ ↦ (b - a) / (4 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
        have hrew : (fun n : ℕ ↦ (b - a) / (4 * ((n : ℝ) + 1))) =
            fun n : ℕ ↦ ((b - a) / 4) / ((n : ℝ) + 1) := by
          ext n; rw [div_mul_eq_div_div]
        rw [hrew]
        exact tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have ha_lim : Tendsto (fun n ↦ (seq n).1) atTop (𝓝[Set.Icc 0 T₁] a) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨by simpa using tendsto_const_nhds.add hdiv0, Eventually.of_forall fun n ↦
          ⟨(hseq_pos n).le, (hseq_le n).trans (hseq_lt n).le⟩⟩
      have hb_lim : Tendsto (fun n ↦ (seq n).2) atTop (𝓝[Set.Icc 0 T₁] b) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨by simpa using tendsto_const_nhds.sub hdiv0, Eventually.of_forall fun n ↦
          ⟨(hseq_pos n).le.trans (hseq_le n), (hseq_lt n).le⟩⟩
      have hlhs : Tendsto (fun n ↦ ‖f (seq n).2 - f (seq n).1‖) atTop (𝓝 ‖f b - f a‖) :=
        (((hcont b ⟨ha.trans hab, hb⟩).tendsto.comp hb_lim).sub
          ((hcont a ⟨ha, hab.trans hb⟩).tendsto.comp ha_lim)).norm
      have hrhs : Tendsto (fun n ↦ M * ((seq n).2 - (seq n).1)) atTop (𝓝 (M * (b - a))) :=
        tendsto_const_nhds.mul ((hb_lim.mono_right nhdsWithin_le_nhds).sub
          (ha_lim.mono_right nhdsWithin_le_nhds))
      exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun n ↦
        hinner (seq n).1 (seq n).2 (hseq_pos n) (hseq_le n) (hseq_lt n))
  intro s hs t ht
  rcases le_total s t with hst | hts
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact hle s t hs.1 hst ht.2
  · rw [abs_of_nonneg (sub_nonneg.mpr hts)]
    exact hle t s ht.1 hts hs.2

/-- Uniform Lipschitz bound on the ODE curve `y` on any closed subinterval `[0, T₁] ⊂ [0, T)`. -/
theorem IsRegularParabolicODESolutionOn.exists_lipschitz_ode_on_Icc
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
    {T T₁ : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y)
    (hT₁_pos : 0 < T₁) (hT₁_lt : T₁ < T) :
    ∃ M_y ≥ 0,
      (∀ t ∈ Set.Ioo 0 T₁, ‖deriv y t‖ ≤ M_y) ∧
      ∀ s ∈ Set.Icc 0 T₁, ∀ t ∈ Set.Icc 0 T₁, ‖y s - y t‖ ≤ M_y * |s - t| := by
  have hsub_co : Set.Icc 0 T₁ ⊆ Set.Ico 0 T := fun t ht ↦ ⟨ht.1, ht.2.trans_lt hT₁_lt⟩
  have hcont_y : ContinuousOn y (Set.Icc 0 T₁) := hsol.continuousOn_ode.mono hsub_co
  set K_y : Set (EuclideanSpace ℝ (Fin m)) := y '' Set.Icc 0 T₁
  have hKy_comp : IsCompact K_y := isCompact_Icc.image_of_continuousOn hcont_y
  have hKy_sub : K_y ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩; exact hsol.2.2.2.1 t (hsub_co ht)
  have hu_mem : ∀ t ∈ Set.Icc 0 T₁, MemWeightedSpaceL 1 (u t) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · rw [hsol.2.2.1]; exact hinit.1.1
    · exact (hsol.2.2.2.2.2.2.2.1 t ⟨hpos, ht.2.trans_lt hT₁_lt⟩).1.1
  have hcont_unorm : ContinuousOn (fun t ↦ weightedSpaceLNorm 1 (u t)) (Set.Icc 0 T₁) := by
    intro t₀ ht₀
    rcases eq_or_lt_of_le ht₀.1 with rfl | hpos
    · have hlim := hsol.tendsto_weightedSpaceLNorm_zero hinit.1.1
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      have hev : ∀ᶠ t in 𝓝[Set.Icc 0 T₁] (0 : ℝ),
          weightedSpaceLNorm 1 (u t - u₀) < ε := by
        have hIcc : Set.Icc (0 : ℝ) T₁ = insert 0 (Set.Ioc 0 T₁) := by
          ext x
          simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_Ioc]
          constructor
          · rintro ⟨hx0, hxT⟩
            rcases eq_or_lt_of_le hx0 with rfl | hpos'
            · exact Or.inl rfl
            · exact Or.inr ⟨hpos', hxT⟩
          · rintro (rfl | ⟨hpos', hxT⟩)
            · exact ⟨le_rfl, hT₁_pos.le⟩
            · exact ⟨hpos'.le, hxT⟩
        rw [hIcc, nhdsWithin_insert, eventually_sup]
        refine ⟨?_, ?_⟩
        · have h0 : weightedSpaceLNorm 1 (u 0 - u₀) = 0 := by
            rw [hsol.2.2.1, sub_self, weightedSpaceLNorm_apply, lpNorm, lpNorm]
            simp
          change weightedSpaceLNorm 1 (u 0 - u₀) < ε
          rw [h0]; exact hε
        · have hsub' : Set.Ioc (0 : ℝ) T₁ ⊆ Set.Ioi 0 := fun _ hx ↦ hx.1
          filter_upwards [nhdsWithin_mono 0 hsub' (hlim.eventually (Metric.ball_mem_nhds 0 hε))]
            with t ht
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (weightedSpaceLNorm_nonneg 1 _)] at ht
          exact ht
      filter_upwards [self_mem_nhdsWithin, hev] with t ht hlt
      rw [Real.dist_eq, hsol.2.2.1]
      exact (abs_weightedSpaceLNorm_sub_le (hu_mem t ht) hinit.1.1).trans_lt hlt
    · have ht₀_oo : t₀ ∈ Set.Ioo 0 T := ⟨hpos, ht₀.2.trans_lt hT₁_lt⟩
      have hlim := hsol.tendsto_parabolicInitialSpaceNorm_interior ht₀_oo
      refine (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_).mono_left nhdsWithin_le_nhds
      filter_upwards [isOpen_Ioo.mem_nhds ht₀_oo,
        hlim.eventually (Metric.ball_mem_nhds 0 hε)] with t ht hball
      rw [Real.dist_eq]
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (parabolicInitialSpaceNorm_nonneg _)] at hball
      have hle := abs_weightedSpaceLNorm_sub_le (hsol.2.2.2.2.2.2.2.1 t ht).1.1
        (hsol.2.2.2.2.2.2.2.1 t₀ ht₀_oo).1.1
      exact hle.trans_lt ((le_add_of_nonneg_right ENNReal.toReal_nonneg).trans_lt hball)
  obtain ⟨t_max, -, ht_max⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr hT₁_pos.le) hcont_unorm
  set M_u : ℝ := weightedSpaceLNorm 1 (u t_max)
  have hMu_nn : 0 ≤ M_u := weightedSpaceLNorm_nonneg 1 _
  have hu_bdd : ∀ t ∈ Set.Icc 0 T₁, weightedSpaceLNorm 1 (u t) ≤ M_u := fun t ht ↦ ht_max ht
  obtain ⟨L, hL_nn, hLipB⟩ := hsys.2.2.2.2 K_y hKy_sub hKy_comp M_u hMu_nn
  obtain ⟨R_K, hRK⟩ := hKy_comp.isBounded.subset_closedBall y₀
  have hRK_nn : 0 ≤ max R_K 0 := le_max_right _ _
  set M_y : ℝ := ‖B u₀ y₀‖ + L * (2 * M_u + max R_K 0)
  have hMy_nn : 0 ≤ M_y := by positivity
  have hdy : ∀ t ∈ Set.Ioo 0 T₁, ‖deriv y t‖ ≤ M_y := fun t ht ↦ by
    have ht_cc : t ∈ Set.Icc 0 T₁ := ⟨ht.1.le, ht.2.le⟩
    have ht_oo : t ∈ Set.Ioo 0 T := ⟨ht.1, ht.2.trans hT₁_lt⟩
    rw [hsol.2.2.2.2.2.2.1 t ht_oo]
    have h0_cc : (0 : ℝ) ∈ Set.Icc 0 T₁ := ⟨le_rfl, hT₁_pos.le⟩
    have hy0_K : y₀ ∈ K_y := ⟨0, h0_cc, hsol.2.1⟩
    have hyt_K : y t ∈ K_y := ⟨t, ht_cc, rfl⟩
    have hu0_le : weightedSpaceLNorm 1 u₀ ≤ M_u := by
      simpa [hsol.2.2.1] using hu_bdd 0 h0_cc
    have hsub_u : weightedSpaceLNorm 1 (u t - u₀) ≤ 2 * M_u := by
      have h1 := weightedSpaceLNorm_add_le (hu_mem t ht_cc) hinit.1.1.neg
      rw [weightedSpaceLNorm_neg] at h1
      simpa [sub_eq_add_neg] using h1.trans (by linarith [hu_bdd t ht_cc, hu0_le])
    have hsub_y : ‖y t - y₀‖ ≤ max R_K 0 := by
      have hm := hRK hyt_K
      rw [Metric.mem_closedBall, dist_eq_norm] at hm
      exact hm.trans (le_max_left _ _)
    have hdiff := hLipB (u t) u₀ (hu_mem t ht_cc) hinit.1.1 (hu_bdd t ht_cc) hu0_le
      (y t) hyt_K y₀ hy0_K
    have htri : ‖B (u t) (y t)‖ ≤ ‖B u₀ y₀‖ + ‖B (u t) (y t) - B u₀ y₀‖ := by
      simpa [sub_add_cancel] using norm_add_le (B u₀ y₀) (B (u t) (y t) - B u₀ y₀)
    calc ‖B (u t) (y t)‖
        ≤ ‖B u₀ y₀‖ + L * (weightedSpaceLNorm 1 (u t - u₀) + ‖y t - y₀‖) := by linarith
      _ ≤ ‖B u₀ y₀‖ + L * (2 * M_u + max R_K 0) := by gcongr
  refine ⟨M_y, hMy_nn, hdy, norm_sub_le_of_deriv_le_on_Icc hcont_y fun t ht ↦ ?_⟩
  exact ⟨(hsol.2.2.2.2.1.differentiableOn one_ne_zero t ⟨ht.1, ht.2.trans hT₁_lt⟩).differentiableAt
    (isOpen_Ioo.mem_nhds ⟨ht.1, ht.2.trans hT₁_lt⟩), hdy t ht⟩

/-- Parabolic Hölder space constructor at exponent `α = 1 / 2` from uniform sup, spatial Lipschitz,
and temporal square-root bounds on a closed slab `ℝ^d × [0, T₁]`. -/
private noncomputable def holderSpaceHalfOfSlabBounds {T₁ : ℝ}
    (F : TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁ → ℝ)
    {M L_x L_t : ℝ} (hLx : 0 ≤ L_x)
    (hbound : ∀ p, |F p| ≤ M)
    (hspace : ∀ x₁ x₂ (t : Set.Icc 0 T₁),
      |F (TauCeti.ParabolicSpaceTime.slabMk x₁ t) - F (TauCeti.ParabolicSpaceTime.slabMk x₂ t)| ≤
        L_x * dist x₁ x₂)
    (htime : ∀ x (t₁ t₂ : Set.Icc 0 T₁),
      |F (TauCeti.ParabolicSpaceTime.slabMk x t₁) - F (TauCeti.ParabolicSpaceTime.slabMk x t₂)| ≤
        L_t * Real.sqrt |(t₁ : ℝ) - t₂|) :
    TauCeti.HolderSpace (1 / 2 : ℝ≥0)
      (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ := by
  let α₀ : ℝ≥0 := 1 / 2
  let K : ℝ≥0 := ⟨max (max L_x L_t) (2 * M), by positivity⟩
  have hHolder : HolderWith K α₀ F := by
    refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun p _ q _ ↦ ?_)
    rw [Real.dist_eq]
    have hK_nn : (0 : ℝ) ≤ K := K.coe_nonneg
    have hdist_eq : dist p q =
        dist (p : TauCeti.ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space
          (q : TauCeti.ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space +
        Real.sqrt |(p : TauCeti.ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).time -
          (q : TauCeti.ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).time| := by
      rw [Subtype.dist_eq, TauCeti.ParabolicSpaceTime.dist_eq]
    have hdist_nn : 0 ≤ dist p q := dist_nonneg
    have hpow : dist p q ^ (α₀ : ℝ) = Real.sqrt (dist p q) := by
      have hα₀_coe : (α₀ : ℝ) = 1 / 2 := by simp [α₀]
      rw [hα₀_coe, Real.sqrt_eq_rpow]
    rw [hpow]
    rcases le_total (dist p q) 1 with hd1 | hd1
    · have h1 : |F p - F q| ≤ max L_x L_t * dist p q := by
        have hp := TauCeti.ParabolicSpaceTime.slabMk_space_slabTime p
        have hq := TauCeti.ParabolicSpaceTime.slabMk_space_slabTime q
        let mid := TauCeti.ParabolicSpaceTime.slabMk
          (q : TauCeti.ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space
          (TauCeti.ParabolicSpaceTime.slabTime p)
        have hsp := hspace (p : TauCeti.ParabolicSpaceTime _).space
          (q : TauCeti.ParabolicSpaceTime _).space (TauCeti.ParabolicSpaceTime.slabTime p)
        have htm := htime (q : TauCeti.ParabolicSpaceTime _).space
          (TauCeti.ParabolicSpaceTime.slabTime p) (TauCeti.ParabolicSpaceTime.slabTime q)
        rw [hp] at hsp; rw [hq] at htm
        have htri : |F p - F q| ≤ |F p - F mid| + |F mid - F q| := by
          simpa [sub_add_sub_cancel] using abs_add_le (F p - F mid) (F mid - F q)
        have hL1 : L_x ≤ max L_x L_t := le_max_left _ _
        have hL2 : L_t ≤ max L_x L_t := le_max_right _ _
        calc |F p - F q|
            ≤ L_x * dist (p : TauCeti.ParabolicSpaceTime _).space
                (q : TauCeti.ParabolicSpaceTime _).space +
              L_t * Real.sqrt |(p : TauCeti.ParabolicSpaceTime _).time -
                (q : TauCeti.ParabolicSpaceTime _).time| := by
              simpa [TauCeti.ParabolicSpaceTime.coe_slabTime] using htri.trans (add_le_add hsp htm)
          _ ≤ max L_x L_t * dist (p : TauCeti.ParabolicSpaceTime _).space
                (q : TauCeti.ParabolicSpaceTime _).space +
              max L_x L_t * Real.sqrt |(p : TauCeti.ParabolicSpaceTime _).time -
                (q : TauCeti.ParabolicSpaceTime _).time| :=
              add_le_add (mul_le_mul_of_nonneg_right hL1 dist_nonneg)
                (mul_le_mul_of_nonneg_right hL2 (Real.sqrt_nonneg _))
          _ = max L_x L_t * dist p q := by rw [← mul_add, hdist_eq]
      have hsq : dist p q ≤ Real.sqrt (dist p q) := by
        rw [Real.le_sqrt hdist_nn hdist_nn]; nlinarith
      calc |F p - F q|
          ≤ max L_x L_t * dist p q := h1
        _ ≤ (K : ℝ) * dist p q := mul_le_mul_of_nonneg_right (le_max_left _ _) hdist_nn
        _ ≤ (K : ℝ) * Real.sqrt (dist p q) := mul_le_mul_of_nonneg_left hsq hK_nn
    · have h2 : |F p - F q| ≤ 2 * M := by
        calc |F p - F q| ≤ |F p| + |F q| := abs_sub _ _
          _ ≤ M + M := add_le_add (hbound p) (hbound q)
          _ = 2 * M := by ring
      have hsq : 1 ≤ Real.sqrt (dist p q) := by
        rw [Real.one_le_sqrt]; exact hd1
      calc |F p - F q| ≤ 2 * M := h2
        _ ≤ (K : ℝ) := le_max_right _ _
        _ ≤ (K : ℝ) * Real.sqrt (dist p q) := le_mul_of_one_le_right hK_nn hsq
  have hα₀_pos : (0 : ℝ≥0) < α₀ := by
    rw [← NNReal.coe_lt_coe]; simp [α₀]
  have hcont : Continuous F := hHolder.continuous hα₀_pos
  let bcf : BoundedContinuousFunction
      (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨F, hcont⟩ (2 * M) fun p q ↦ by
      rw [ContinuousMap.coe_mk, Real.dist_eq]
      calc |F p - F q| ≤ |F p| + |F q| := abs_sub _ _
        _ ≤ M + M := add_le_add (hbound p) (hbound q)
        _ = 2 * M := by ring
  exact TauCeti.HolderSpace.ofBoundedContinuousFunction bcf
    (show MemHolder α₀ (bcf : _ → ℝ) from hHolder.memHolder)

private lemma holderSpaceHalfOfSlabBounds_apply {T₁ : ℝ}
    (F : TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁ → ℝ)
    {M L_x L_t : ℝ} (hLx : 0 ≤ L_x)
    (hbound : ∀ p, |F p| ≤ M)
    (hspace : ∀ x₁ x₂ (t : Set.Icc 0 T₁),
      |F (TauCeti.ParabolicSpaceTime.slabMk x₁ t) - F (TauCeti.ParabolicSpaceTime.slabMk x₂ t)| ≤
        L_x * dist x₁ x₂)
    (htime : ∀ x (t₁ t₂ : Set.Icc 0 T₁),
      |F (TauCeti.ParabolicSpaceTime.slabMk x t₁) - F (TauCeti.ParabolicSpaceTime.slabMk x t₂)| ≤
        L_t * Real.sqrt |(t₁ : ℝ) - t₂|)
    (p : TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) :
    holderSpaceHalfOfSlabBounds F hLx hbound hspace htime p = F p :=
  TauCeti.HolderSpace.ofBoundedContinuousFunction_apply _ _ p

/-- Elementary 1D Landau–Kolmogorov derivative interpolation: a `C²` function `g : ℝ → ℝ` with
`|g| ≤ A₀` and `|g''| ≤ A₂` satisfies `|g'(0)| ≤ 2 * √(2 * A₀ * A₂)`. -/
private lemma abs_deriv_zero_le_of_bound_and_second_deriv {g : ℝ → ℝ} {A₀ A₂ : ℝ}
    (hA₀ : 0 ≤ A₀) (hA₂ : 0 ≤ A₂) (hg : ContDiff ℝ 2 g)
    (h0 : ∀ r, |g r| ≤ A₀) (h2 : ∀ r, |deriv (deriv g) r| ≤ A₂) :
    |deriv g 0| ≤ 2 * Real.sqrt (2 * A₀ * A₂) := by
  have hg1 : Differentiable ℝ g := hg.differentiable two_ne_zero
  have hgd1 : Differentiable ℝ (deriv g) := by
    have heq : deriv g = fun x ↦ fderiv ℝ g x 1 := funext fun x ↦ fderiv_apply_one_eq_deriv.symm
    rw [heq]
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp
      (hg.fderiv_right (m := 1) (by norm_num))).differentiable one_ne_zero
  have hstep : ∀ h > 0, |deriv g 0| ≤ 2 * A₀ / h + A₂ * h := fun h hh ↦ by
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope g hh
      hg1.continuous.continuousOn fun x _ ↦ (hg1 x).differentiableWithinAt
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv g) (s := Set.Icc 0 ξ)
      (C := A₂) (fun x _ ↦ hgd1 x) (fun x _ ↦ by simpa [Real.norm_eq_abs] using h2 x)
      (convex_Icc 0 ξ) ⟨le_rfl, hξ.1.le⟩ ⟨hξ.1.le, le_rfl⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_pos hξ.1] at hmvt
    have hslope_le : |deriv g ξ| ≤ 2 * A₀ / h := by
      rw [hslope, sub_zero, abs_div, abs_of_pos hh]
      exact div_le_div_of_nonneg_right
        ((abs_sub (g h) (g 0)).trans (by linarith [h0 h, h0 0])) hh.le
    have htri : |deriv g 0| ≤ |deriv g ξ| + |deriv g ξ - deriv g 0| := by
      have := abs_sub (deriv g ξ) (deriv g ξ - deriv g 0)
      simpa [sub_sub_cancel] using this
    have hξh : A₂ * ξ ≤ A₂ * h := mul_le_mul_of_nonneg_left hξ.2.le hA₂
    linarith
  by_cases hprod : 2 * A₀ * A₂ = 0
  · rw [hprod, Real.sqrt_zero, mul_zero]
    rcases mul_eq_zero.mp hprod with hA0' | rfl
    · have hA00 : A₀ = 0 := by linarith
      have hg0 : g = 0 := funext fun r ↦ by
        have := h0 r; rw [hA00] at this; exact abs_nonpos_iff.mp this
      rw [hg0]; simp
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hh := hstep ((2 * A₀ + 1) / ε) (by positivity)
      rw [zero_mul, add_zero] at hh
      rw [zero_add]
      have hdiv : 2 * A₀ / ((2 * A₀ + 1) / ε) ≤ ε := by
        rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
      exact hh.trans hdiv
  · have hA2_pos : 0 < A₂ := by
      by_contra hle
      have hA2_0 : A₂ = 0 := le_antisymm (not_lt.mp hle) hA₂
      exact hprod (by rw [hA2_0, mul_zero])
    have hA0_pos : 0 < A₀ := by
      by_contra hle
      have hA0_0 : A₀ = 0 := le_antisymm (not_lt.mp hle) hA₀
      exact hprod (by rw [hA0_0]; ring)
    let h := Real.sqrt (2 * A₀ / A₂)
    have hh_pos : 0 < h := Real.sqrt_pos.mpr (by positivity)
    have hh_eq : 2 * A₀ / h + A₂ * h = 2 * Real.sqrt (2 * A₀ * A₂) := by
      have h1 : A₂ * h = Real.sqrt (2 * A₀ * A₂) := by
        calc A₂ * h = Real.sqrt (A₂ ^ 2) * Real.sqrt (2 * A₀ / A₂) := by rw [Real.sqrt_sq hA₂]
          _ = Real.sqrt (A₂ ^ 2 * (2 * A₀ / A₂)) := (Real.sqrt_mul (sq_nonneg A₂) _).symm
          _ = Real.sqrt (2 * A₀ * A₂) := by congr 1; field_simp
      have h2 : 2 * A₀ / h = Real.sqrt (2 * A₀ * A₂) := by
        rw [div_eq_iff hh_pos.ne', ← Real.sqrt_mul (by positivity)]
        have : 2 * A₀ * A₂ * (2 * A₀ / A₂) = (2 * A₀) ^ 2 := by field_simp
        rw [this, Real.sqrt_sq (by positivity)]
      linarith
    exact (hstep h hh_pos).trans_eq hh_eq

private lemma norm_fderiv_fderiv_le_iteratedFDeriv_two {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x : E) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ ‖iteratedFDeriv ℝ 2 f x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  have heq : fderiv ℝ (fderiv ℝ f) x v w = iteratedFDeriv ℝ 2 f x ![v, w] := by
    rw [iteratedFDeriv_two_apply]; rfl
  rw [heq]
  calc ‖iteratedFDeriv ℝ 2 f x ![v, w]‖
      ≤ ‖iteratedFDeriv ℝ 2 f x‖ * ∏ i : Fin 2, ‖(![v, w] : Fin 2 → E) i‖ :=
        (iteratedFDeriv ℝ 2 f x).le_opNorm ![v, w]
    _ = ‖iteratedFDeriv ℝ 2 f x‖ * ‖v‖ * ‖w‖ := by
        simp [Fin.prod_univ_two, mul_assoc]

private lemma abs_comp_curve_sub_le_on_Icc
    {U : Set (EuclideanSpace ℝ (Fin m))} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {T₁ C_f M_y : ℝ}
    (hU : IsOpen U) (hCf : 0 ≤ C_f)
    (hf : ContDiffOn ℝ ∞ f U)
    (hy_cont : ContinuousOn y (Set.Icc 0 T₁))
    (hy_mem : ∀ s ∈ Set.Icc 0 T₁, y s ∈ U)
    (hy_diff : ∀ s ∈ Set.Ioo 0 T₁, DifferentiableAt ℝ y s ∧ ‖deriv y s‖ ≤ M_y)
    (hdf : ∀ s ∈ Set.Ioo 0 T₁, ‖fderiv ℝ f (y s)‖ ≤ C_f) :
    ∀ t₁ ∈ Set.Icc 0 T₁, ∀ t₂ ∈ Set.Icc 0 T₁, |f (y t₁) - f (y t₂)| ≤ C_f * M_y * |t₁ - t₂| := by
  have hcont_t : ContinuousOn (fun s ↦ f (y s)) (Set.Icc 0 T₁) :=
    hf.continuousOn.comp hy_cont hy_mem
  have hdiff_t : ∀ s ∈ Set.Ioo 0 T₁,
      DifferentiableAt ℝ (fun r ↦ f (y r)) s ∧ ‖deriv (fun r ↦ f (y r)) s‖ ≤ C_f * M_y :=
    fun s hs ↦ by
      have hf_diff : DifferentiableAt ℝ f (y s) :=
        (hf.differentiableOn (by simp) (y s) (hy_mem s ⟨hs.1.le, hs.2.le⟩)).differentiableAt
          (hU.mem_nhds (hy_mem s ⟨hs.1.le, hs.2.le⟩))
      have hd : HasDerivAt (fun r ↦ f (y r)) (fderiv ℝ f (y s) (deriv y s)) s :=
        hf_diff.hasFDerivAt.comp_hasDerivAt s (hy_diff s hs).1.hasDerivAt
      refine ⟨hd.differentiableAt, ?_⟩
      rw [hd.deriv]
      exact ((fderiv ℝ f (y s)).le_opNorm (deriv y s)).trans
        (mul_le_mul (hdf s hs) (hy_diff s hs).2 (norm_nonneg _) hCf)
  intro t₁ ht₁ t₂ ht₂
  simpa [Real.norm_eq_abs] using norm_sub_le_of_deriv_le_on_Icc hcont_t hdiff_t t₁ ht₁ t₂ ht₂

private lemma abs_matrix_entry_le_of_isSymm_quadratic
    {M : Matrix (Fin d) (Fin d) ℝ} {Lam : ℝ} (hsym : M.IsSymm)
    (hquad : ∀ ξ : EuclideanSpace ℝ (Fin d),
      0 ≤ inner ℝ ξ (M.toEuclideanLin ξ) ∧ inner ℝ ξ (M.toEuclideanLin ξ) ≤ Lam * ‖ξ‖ ^ 2)
    (i j : Fin d) : |M i j| ≤ Lam := by
  let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
  have hinner : M i j = inner ℝ ei (M.toEuclideanLin ej) := by
    simp [ei, ej, PiLp.inner_apply, Matrix.toLpLin_apply]
  rw [hinner]
  have hnorm_e : ∀ k : Fin d, ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := fun k ↦ by
    simp [PiLp.norm_single]
  have h1 := (hquad (ei + ej)).2
  have h2 := (hquad (ei - ej)).2
  have h3 := (hquad (ei + ej)).1
  have h4 := (hquad (ei - ej)).1
  have hsym_ij : inner ℝ ej (M.toEuclideanLin ei) = inner ℝ ei (M.toEuclideanLin ej) := by
    simp [ei, ej, PiLp.inner_apply, Matrix.toLpLin_apply,
      show M j i = M i j from congrFun (congrFun hsym i) j]
  have hexp1 : inner ℝ (ei + ej) (M.toEuclideanLin (ei + ej)) =
      inner ℝ ei (M.toEuclideanLin ei) + inner ℝ ej (M.toEuclideanLin ej) +
      2 * inner ℝ ei (M.toEuclideanLin ej) := by
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hsym_ij]; ring
  have hexp2 : inner ℝ (ei - ej) (M.toEuclideanLin (ei - ej)) =
      inner ℝ ei (M.toEuclideanLin ei) + inner ℝ ej (M.toEuclideanLin ej) -
      2 * inner ℝ ei (M.toEuclideanLin ej) := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsym_ij]; ring
  have hpar : ‖ei + ej‖ ^ 2 + ‖ei - ej‖ ^ 2 = 4 := by
    have := parallelogram_law_with_norm ℝ ei ej
    rw [hnorm_e i, hnorm_e j] at this; linarith
  have hii := (hquad ei).2
  have hjj := (hquad ej).2
  rw [hnorm_e i] at hii; rw [hnorm_e j] at hjj
  rw [abs_le]; constructor <;> nlinarith

private lemma abs_fderiv_apply_sub_le_of_iteratedFDeriv_two
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {C₂ : ℝ}
    (hf : ContDiff ℝ ∞ f) (h2 : ∀ w, ‖iteratedFDeriv ℝ 2 f w‖ ≤ C₂)
    (x₁ x₂ e : EuclideanSpace ℝ (Fin d)) (he : ‖e‖ = 1) :
    |fderiv ℝ f x₁ e - fderiv ℝ f x₂ e| ≤ C₂ * dist x₁ x₂ := by
  have hcd1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by simp)
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
    (f := fderiv ℝ f) (s := Set.univ) (C := C₂) (x := x₂) (y := x₁)
    (fun w _ ↦ hcd1.differentiable one_ne_zero w)
    (fun w _ ↦ (norm_fderiv_fderiv_le_iteratedFDeriv_two _ w).trans (h2 w))
    convex_univ trivial trivial
  have happ := (fderiv ℝ f x₁ - fderiv ℝ f x₂).le_opNorm e
  rw [sub_apply, Real.norm_eq_abs, he, mul_one] at happ
  rw [dist_eq_norm]
  exact happ.trans hmvt

private lemma abs_fderiv_sub_apply_le_of_iteratedFDeriv_two
    {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ} {A₀ C₂ : ℝ}
    (hA₀ : 0 ≤ A₀) (hC₂ : 0 ≤ C₂)
    (hf₁ : ContDiff ℝ ∞ f₁) (hf₂ : ContDiff ℝ ∞ f₂)
    (hdiff : ∀ w, |f₁ w - f₂ w| ≤ A₀)
    (h2₁ : ∀ w, ‖iteratedFDeriv ℝ 2 f₁ w‖ ≤ C₂)
    (h2₂ : ∀ w, ‖iteratedFDeriv ℝ 2 f₂ w‖ ≤ C₂)
    (x e : EuclideanSpace ℝ (Fin d)) (he : ‖e‖ = 1) :
    |fderiv ℝ f₁ x e - fderiv ℝ f₂ x e| ≤ 4 * Real.sqrt (A₀ * C₂) := by
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun r ↦ x + r • e
  let g : ℝ → ℝ := fun r ↦ f₁ (γ r) - f₂ (γ r)
  have hγ_cd : ContDiff ℝ ∞ γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hg_cd : ContDiff ℝ 2 g := ((hf₁.comp hγ_cd).sub (hf₂.comp hγ_cd)).of_le (by simp)
  have hγ_d : ∀ r, HasDerivAt γ e r := fun r ↦ by
    have h := ((hasDerivAt_id r).smul_const e).const_add x
    rwa [one_smul] at h
  have hdg : ∀ r, deriv g r = fderiv ℝ f₁ (γ r) e - fderiv ℝ f₂ (γ r) e := fun r ↦ by
    have hd1 := ((hf₁.differentiable (by simp) (γ r)).hasFDerivAt.comp_hasDerivAt r (hγ_d r))
    have hd2 := ((hf₂.differentiable (by simp) (γ r)).hasFDerivAt.comp_hasDerivAt r (hγ_d r))
    exact (hd1.fun_sub hd2).deriv
  have hdir2 : ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ ∞ f →
      (∀ w, ‖iteratedFDeriv ℝ 2 f w‖ ≤ C₂) → ∀ r,
      HasDerivAt (fun s ↦ fderiv ℝ f (γ s) e) (fderiv ℝ (fderiv ℝ f) (γ r) e e) r ∧
      |fderiv ℝ (fderiv ℝ f) (γ r) e e| ≤ C₂ := fun f hf h2 r ↦ by
    have hfd := ((hf.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
      (γ r)).hasFDerivAt.comp_hasDerivAt r (hγ_d r)
    refine ⟨(ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp_hasDerivAt r hfd, ?_⟩
    rw [← Real.norm_eq_abs]
    calc ‖fderiv ℝ (fderiv ℝ f) (γ r) e e‖
        ≤ ‖fderiv ℝ (fderiv ℝ f) (γ r) e‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖fderiv ℝ (fderiv ℝ f) (γ r)‖ * ‖e‖ * ‖e‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ C₂ := by
          rw [he, mul_one, mul_one]
          exact (norm_fderiv_fderiv_le_iteratedFDeriv_two _ _).trans (h2 _)
  have hd2g : ∀ r, |deriv (deriv g) r| ≤ 2 * C₂ := fun r ↦ by
    rw [show deriv g = fun s ↦ fderiv ℝ f₁ (γ s) e - fderiv ℝ f₂ (γ s) e from funext hdg]
    obtain ⟨hd1, hb1⟩ := hdir2 f₁ hf₁ h2₁ r
    obtain ⟨hd2, hb2⟩ := hdir2 f₂ hf₂ h2₂ r
    rw [(hd1.fun_sub hd2).deriv]
    exact (abs_sub _ _).trans (by linarith)
  have hlk := abs_deriv_zero_le_of_bound_and_second_deriv (A₀ := A₀) (A₂ := 2 * C₂)
    hA₀ (by positivity) hg_cd (fun r ↦ hdiff (γ r)) hd2g
  have hdg0 : deriv g 0 = fderiv ℝ f₁ x e - fderiv ℝ f₂ x e := by simpa [γ] using hdg 0
  rw [hdg0] at hlk
  have hsq : 2 * Real.sqrt (2 * A₀ * (2 * C₂)) = 4 * Real.sqrt (A₀ * C₂) := by
    have hrew : 2 * A₀ * (2 * C₂) = (2 : ℝ) ^ 2 * (A₀ * C₂) := by ring
    rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]; ring
  exact hlk.trans_eq hsq

private lemma drift_sum_slab_bounds {T₁ C_A M_y : ℝ}
    (F : Set.Icc 0 T₁ → EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (hCA_nn : 0 ≤ C_A) (hMy_nn : 0 ≤ M_y)
    (hcd : ∀ t i, ContDiff ℝ ∞ (fun w ↦ F t w i))
    (hf1 : ∀ t i w, ‖fderiv ℝ (fun w ↦ F t w i) w‖ ≤ C_A)
    (hf2 : ∀ t i w, ‖iteratedFDeriv ℝ 2 (fun w ↦ F t w i) w‖ ≤ C_A)
    (htime : ∀ t₁ t₂ w i, |F t₁ w i - F t₂ w i| ≤ C_A * M_y * |(t₁ : ℝ) - t₂|) :
    (∀ (t : Set.Icc 0 T₁) x,
      |∑ i : Fin d, fderiv ℝ (fun w ↦ F t w i) x (EuclideanSpace.single i 1)| ≤ (d : ℝ) * C_A) ∧
    (∀ x₁ x₂ (t : Set.Icc 0 T₁),
      |(∑ i : Fin d, fderiv ℝ (fun w ↦ F t w i) x₁ (EuclideanSpace.single i 1)) -
        (∑ i : Fin d, fderiv ℝ (fun w ↦ F t w i) x₂ (EuclideanSpace.single i 1))| ≤
        (d : ℝ) * C_A * dist x₁ x₂) ∧
    (∀ x (t₁ t₂ : Set.Icc 0 T₁),
      |(∑ i : Fin d, fderiv ℝ (fun w ↦ F t₁ w i) x (EuclideanSpace.single i 1)) -
        (∑ i : Fin d, fderiv ℝ (fun w ↦ F t₂ w i) x (EuclideanSpace.single i 1))| ≤
        (d : ℝ) * (4 * C_A * Real.sqrt M_y) * Real.sqrt |(t₁ : ℝ) - t₂|) := by
  refine ⟨fun t x ↦ ?_, fun x₁ x₂ t ↦ ?_, fun x t₁ t₂ ↦ ?_⟩
  · calc |∑ i : Fin d, fderiv ℝ (fun w ↦ F t w i) x (EuclideanSpace.single i 1)|
        ≤ ∑ i : Fin d, ‖fderiv ℝ (fun w ↦ F t w i) x (EuclideanSpace.single i 1)‖ :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, C_A := Finset.sum_le_sum fun i _ ↦ by
          calc ‖fderiv ℝ (fun w ↦ F t w i) x (EuclideanSpace.single i 1)‖
              ≤ ‖fderiv ℝ (fun w ↦ F t w i) x‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ C_A * 1 := by
                rw [PiLp.norm_single, norm_one]
                exact mul_le_mul_of_nonneg_right (hf1 t i x) zero_le_one
            _ = C_A := mul_one _
      _ = (d : ℝ) * C_A := by simp
  · rw [← Finset.sum_sub_distrib]
    calc |∑ i : Fin d, (fderiv ℝ (fun w ↦ F t w i) x₁ (EuclideanSpace.single i 1) -
          fderiv ℝ (fun w ↦ F t w i) x₂ (EuclideanSpace.single i 1))|
        ≤ ∑ i : Fin d, |fderiv ℝ (fun w ↦ F t w i) x₁ (EuclideanSpace.single i 1) -
          fderiv ℝ (fun w ↦ F t w i) x₂ (EuclideanSpace.single i 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, C_A * dist x₁ x₂ := Finset.sum_le_sum fun i _ ↦
          abs_fderiv_apply_sub_le_of_iteratedFDeriv_two (hcd t i) (hf2 t i) x₁ x₂ _
            (by simp [PiLp.norm_single])
      _ = (d : ℝ) * C_A * dist x₁ x₂ := by simp [mul_assoc]
  · rw [← Finset.sum_sub_distrib]
    calc |∑ i : Fin d, (fderiv ℝ (fun w ↦ F t₁ w i) x (EuclideanSpace.single i 1) -
          fderiv ℝ (fun w ↦ F t₂ w i) x (EuclideanSpace.single i 1))|
        ≤ ∑ i : Fin d, |fderiv ℝ (fun w ↦ F t₁ w i) x (EuclideanSpace.single i 1) -
          fderiv ℝ (fun w ↦ F t₂ w i) x (EuclideanSpace.single i 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, 4 * C_A * Real.sqrt M_y * Real.sqrt |(t₁ : ℝ) - t₂| :=
          Finset.sum_le_sum fun i _ ↦ by
            have hlk := abs_fderiv_sub_apply_le_of_iteratedFDeriv_two
              (A₀ := C_A * M_y * |(t₁ : ℝ) - t₂|) (C₂ := C_A)
              (by positivity) hCA_nn (hcd t₁ i) (hcd t₂ i)
              (fun w ↦ htime t₁ t₂ w i) (hf2 t₁ i) (hf2 t₂ i) x
              (EuclideanSpace.single i 1) (by simp [PiLp.norm_single])
            have hsq : 4 * Real.sqrt (C_A * M_y * |(t₁ : ℝ) - t₂| * C_A) =
                4 * C_A * Real.sqrt M_y * Real.sqrt |(t₁ : ℝ) - t₂| := by
              have hrew : C_A * M_y * |(t₁ : ℝ) - t₂| * C_A =
                  C_A ^ 2 * (M_y * |(t₁ : ℝ) - t₂|) := by ring
              rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hCA_nn, Real.sqrt_mul hMy_nn]
              ring
            exact hlk.trans_eq hsq
      _ = (d : ℝ) * (4 * C_A * Real.sqrt M_y) * Real.sqrt |(t₁ : ℝ) - t₂| := by
          simp [mul_assoc]

/-- Parabolic `HolderSpace (1 / 2)` coefficients `a_{ij}(x, t) = A(y(t), x)_{ij}` and
`b_j(x, t) = ∑_i ∂_{x_i} A(y(t), x)_{ij}` on `[0, T₁] ⊂ [0, T)`, together with uniform
parabolicity `(lam, Lam)` and uniform time-Lipschitz constant for `A(y(t), x)`. -/
theorem IsRegularParabolicODESolutionOn.exists_parabolic_holder_coeffs_on_slab
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
    {T T₁ : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y)
    (hT₁_pos : 0 < T₁) (hT₁_lt : T₁ < T) :
    ∃ (lam Lam C_A M_y : ℝ)
      (a : Fin d → Fin d →
        TauCeti.HolderSpace (1 / 2 : ℝ≥0)
          (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ)
      (b : Fin d →
        TauCeti.HolderSpace (1 / 2 : ℝ≥0)
          (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ),
      0 < lam ∧ lam ≤ Lam ∧ 0 ≤ C_A ∧ 0 ≤ M_y ∧
      TauCeti.ParabolicC2HolderSpace.IsUniformlyParabolic a lam Lam ∧
      (∀ i j (p : TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁),
        a i j p = A (y (TauCeti.ParabolicSpaceTime.slabTime p : ℝ))
          (p : TauCeti.ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space i j) ∧
      (∀ j (p : TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁),
        b j p = ∑ i : Fin d,
          fderiv ℝ (fun w ↦ A (y (TauCeti.ParabolicSpaceTime.slabTime p : ℝ)) w i j)
            (p : TauCeti.ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space
            (EuclideanSpace.single i 1)) ∧
      (∀ t₁ ∈ Set.Icc 0 T₁, ∀ t₂ ∈ Set.Icc 0 T₁, ∀ x i j,
        |A (y t₁) x i j - A (y t₂) x i j| ≤ C_A * M_y * |t₁ - t₂|) := by
  have hsub_co : Set.Icc 0 T₁ ⊆ Set.Ico 0 T := fun t ht ↦ ⟨ht.1, ht.2.trans_lt hT₁_lt⟩
  have hcont_y : ContinuousOn y (Set.Icc 0 T₁) := hsol.continuousOn_ode.mono hsub_co
  set K_y : Set (EuclideanSpace ℝ (Fin m)) := y '' Set.Icc 0 T₁
  have hKy_comp : IsCompact K_y := isCompact_Icc.image_of_continuousOn hcont_y
  have hKy_sub : K_y ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩; exact hsol.2.2.2.1 t (hsub_co ht)
  obtain ⟨M_y, hMy_nn, hdy, _⟩ :=
    hsol.exists_lipschitz_ode_on_Icc hsys hinit hT₁_pos hT₁_lt
  obtain ⟨lam, Lam, hlam_pos, hlam_le, hellip⟩ := hsys.2.2.1.2.2.1 K_y hKy_sub hKy_comp
  obtain ⟨C_A, hCA_nn, hCA⟩ := hsys.2.2.1.2.2.2 K_y hKy_sub hKy_comp
  have hA_space_cd : ∀ t ∈ Set.Icc 0 T₁, ∀ i j, ContDiff ℝ ∞ (fun w ↦ A (y t) w i j) := by
    intro t ht i j
    have hcomp : ContDiffOn ℝ ∞ (fun w ↦ A (y t) w i j) Set.univ :=
      (hsys.2.2.1.2.1 i j).comp
        (((contDiff_const (c := y t)).prodMk contDiff_id).contDiffOn (s := Set.univ))
        (fun w _ ↦ ⟨hsol.2.2.2.1 t (hsub_co ht), trivial⟩)
    exact contDiffOn_univ.mp hcomp
  have hA_param_cd : ∀ x i j, ContDiffOn ℝ ∞ (fun z ↦ A z x i j) U := fun x i j ↦
    (hsys.2.2.1.2.1 i j).comp (contDiff_id.prodMk (contDiff_const (c := x))).contDiffOn
      fun z hz ↦ ⟨hz, trivial⟩
  have hA_time_lip : ∀ t₁ ∈ Set.Icc 0 T₁, ∀ t₂ ∈ Set.Icc 0 T₁, ∀ x i j,
      |A (y t₁) x i j - A (y t₂) x i j| ≤ C_A * M_y * |t₁ - t₂| := fun t₁ ht₁ t₂ ht₂ x i j ↦
    abs_comp_curve_sub_le_on_Icc hsys.1 hCA_nn (hA_param_cd x i j) hcont_y
      (fun s hs ↦ hsol.2.2.2.1 s (hsub_co hs))
      (fun s hs ↦
        ⟨(hsol.2.2.2.2.1.differentiableOn one_ne_zero s ⟨hs.1, hs.2.trans hT₁_lt⟩).differentiableAt
          (isOpen_Ioo.mem_nhds ⟨hs.1, hs.2.trans hT₁_lt⟩), hdy s hs⟩)
      (fun s hs ↦ (hCA i j (y s) ⟨s, ⟨hs.1.le, hs.2.le⟩, rfl⟩ x).2.1) t₁ ht₁ t₂ ht₂
  have hA_entry_le : ∀ t ∈ Set.Icc 0 T₁, ∀ x i j, |A (y t) x i j| ≤ Lam := fun t ht x i j ↦
    abs_matrix_entry_le_of_isSymm_quadratic (hsys.2.2.1.isSymm (hsol.2.2.2.1 t (hsub_co ht)) x)
      (fun ξ ↦ ⟨(mul_nonneg hlam_pos.le (sq_nonneg _)).trans (hellip (y t) ⟨t, ht, rfl⟩ x ξ).1,
        (hellip (y t) ⟨t, ht, rfl⟩ x ξ).2⟩) i j
  let a : Fin d → Fin d →
      TauCeti.HolderSpace (1 / 2 : ℝ≥0)
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ :=
    fun i j ↦ holderSpaceHalfOfSlabBounds
      (fun p ↦ A (y (TauCeti.ParabolicSpaceTime.slabTime p : ℝ))
        (p : TauCeti.ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space i j)
      hCA_nn
      (fun p ↦ hA_entry_le _ (TauCeti.ParabolicSpaceTime.slabTime p).property _ i j)
      (fun x₁ x₂ t ↦ by
        simp only [TauCeti.ParabolicSpaceTime.space_slabMk,
          TauCeti.ParabolicSpaceTime.slabTime_slabMk]
        have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
          (f := fun w ↦ A (y (t : ℝ)) w i j) (s := Set.univ) (C := C_A) (x := x₂) (y := x₁)
          (fun w _ ↦ ((hA_space_cd t t.property i j).differentiable (by simp) w))
          (fun w _ ↦ (hCA i j (y (t : ℝ)) ⟨t, t.property, rfl⟩ w).1)
          convex_univ trivial trivial
        rw [Real.norm_eq_abs, ← dist_eq_norm] at hmvt
        exact hmvt)
      (fun x t₁ t₂ ↦ by
        simp only [TauCeti.ParabolicSpaceTime.space_slabMk,
          TauCeti.ParabolicSpaceTime.slabTime_slabMk]
        have hdt : |(t₁ : ℝ) - t₂| ≤ T₁ := by
          rw [abs_le]; constructor <;> linarith [t₁.property.1, t₁.property.2, t₂.property.1,
              t₂.property.2]
        have hsq : |(t₁ : ℝ) - t₂| ≤ Real.sqrt T₁ * Real.sqrt |(t₁ : ℝ) - t₂| := by
          calc |(t₁ : ℝ) - t₂| = Real.sqrt |(t₁ : ℝ) - t₂| * Real.sqrt |(t₁ : ℝ) - t₂| :=
                (Real.mul_self_sqrt (abs_nonneg _)).symm
            _ ≤ Real.sqrt T₁ * Real.sqrt |(t₁ : ℝ) - t₂| :=
                mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hdt) (Real.sqrt_nonneg _)
        calc |A (y t₁) x i j - A (y t₂) x i j|
            ≤ C_A * M_y * |(t₁ : ℝ) - t₂| := hA_time_lip t₁ t₁.property t₂ t₂.property x i j
          _ ≤ C_A * M_y * (Real.sqrt T₁ * Real.sqrt |(t₁ : ℝ) - t₂|) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = C_A * M_y * Real.sqrt T₁ * Real.sqrt |(t₁ : ℝ) - t₂| := by ring)
  have hb_bounds := fun j ↦ drift_sum_slab_bounds
    (fun (t : Set.Icc 0 T₁) w i ↦ A (y (t : ℝ)) w i j) hCA_nn hMy_nn
    (fun t i ↦ hA_space_cd t t.property i j)
    (fun t i w ↦ (hCA i j (y (t : ℝ)) ⟨t, t.property, rfl⟩ w).1)
    (fun t i w ↦ (hCA i j (y (t : ℝ)) ⟨t, t.property, rfl⟩ w).2.2)
    (fun t₁ t₂ w i ↦ hA_time_lip t₁ t₁.property t₂ t₂.property w i j)
  let b : Fin d →
      TauCeti.HolderSpace (1 / 2 : ℝ≥0)
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ :=
    fun j ↦ holderSpaceHalfOfSlabBounds
      (fun p ↦ ∑ i : Fin d,
        fderiv ℝ (fun w ↦ A (y (TauCeti.ParabolicSpaceTime.slabTime p : ℝ)) w i j)
          (p : TauCeti.ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space
          (EuclideanSpace.single i 1))
      (by positivity : 0 ≤ (d : ℝ) * C_A)
      (fun p ↦ (hb_bounds j).1 _ _)
      (fun x₁ x₂ t ↦ by
        simp only [TauCeti.ParabolicSpaceTime.space_slabMk,
          TauCeti.ParabolicSpaceTime.slabTime_slabMk]
        exact (hb_bounds j).2.1 x₁ x₂ t)
      (fun x t₁ t₂ ↦ by
        simp only [TauCeti.ParabolicSpaceTime.space_slabMk,
          TauCeti.ParabolicSpaceTime.slabTime_slabMk]
        exact (hb_bounds j).2.2 x t₁ t₂)
  have ha_apply : ∀ i j
      (p : TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁),
      a i j p = A (y (TauCeti.ParabolicSpaceTime.slabTime p : ℝ))
        (p : TauCeti.ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space i j :=
    fun i j p ↦ holderSpaceHalfOfSlabBounds_apply _ _ _ _ _ p
  have hb_apply : ∀ j
      (p : TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁),
      b j p = ∑ i : Fin d,
        fderiv ℝ (fun w ↦ A (y (TauCeti.ParabolicSpaceTime.slabTime p : ℝ)) w i j)
          (p : TauCeti.ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space
          (EuclideanSpace.single i 1) :=
    fun j p ↦ holderSpaceHalfOfSlabBounds_apply _ _ _ _ _ p
  refine ⟨lam, Lam, C_A, M_y, a, b, hlam_pos, hlam_le, hCA_nn, hMy_nn, ?_,
    ha_apply, hb_apply, hA_time_lip⟩
  rw [TauCeti.ParabolicC2HolderSpace.isUniformlyParabolic_iff]
  refine ⟨hlam_pos, fun p ξ ↦ ?_⟩
  have hquad_eq : (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ =
      inner ℝ ξ ((A (y (TauCeti.ParabolicSpaceTime.slabTime p : ℝ))
        (p : TauCeti.ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space).toEuclideanLin ξ) := by
    simp [Matrix.toQuadraticForm'_apply, PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, ha_apply, mul_comm]
  rw [hquad_eq]
  exact hellip (y _) ⟨_, (TauCeti.ParabolicSpaceTime.slabTime p).property, rfl⟩ _ ξ

end TrajectoryAndCoefficients

end TauCeti.PDE
