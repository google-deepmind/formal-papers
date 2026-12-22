module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Pettis

/-!
# Hilbert-Space Rademacher Differentiability and Bochner FTC for Lipschitz Curves

Reusable infinite-dimensional calculus for Lipschitz curves taking values in an arbitrary complete
real inner product space `H` (without finite-dimensionality or separability assumptions on `H`),
proved under standard Lean axioms:

1. **Hilbert-space Rademacher theorem on intervals**
   (`LipschitzOnWith.ae_differentiableAt_of_mem_Ioo_hilbert`,
   `LipschitzWith.ae_differentiableAt_hilbert`): every `K`-Lipschitz curve `γ : ℝ → H` on
   `Set.Icc a b` is Fréchet/line differentiable almost everywhere on `Set.Ioo a b` with
   `‖deriv γ t‖ ≤ K`, proved via separable closed-span reduction, countable Hilbert-basis
   coordinate differentiation, Bessel's inequality in `ℓ²`, Pettis measurability
   (`TauCeti.aestronglyMeasurable_iff_forall_inner`), scalar absolute-continuity integration, and
   the Banach-space Lebesgue differentiation theorem
   (`IntervalIntegrable.ae_hasDerivAt_integral`).
2. **Bochner integrability and Fundamental Theorem of Calculus**
   (`LipschitzOnWith.intervalIntegrable_deriv_hilbert`,
   `LipschitzOnWith.integral_deriv_eq_sub_hilbert`): for any curve `γ : ℝ → H` that is
   `K`-Lipschitz on `Set.uIcc a b`, `deriv γ` is Bochner interval-integrable on `a..b` and
   `∫ t in a..b, deriv γ t = γ b - γ a`.
3. **Locally Lipschitz rays and scalar-majorized derivative bounds**
   (`InnerProductSpace.ae_differentiableAt_of_locally_lipschitzOn_Ioi`,
   `InnerProductSpace.norm_deriv_le_of_norm_sub_le_abs_sub_mul`): almost-everywhere
   differentiability on `Set.Ioi t₀` via countable exhaustion by compact subintervals, and a
   pointwise norm bound `‖deriv γ t‖ ≤ |φ'| * M` in any real seminormed space under majorization
   `‖γ s - γ t‖ ≤ |φ s - φ t| * M` on `Set.Ioi t₀`.
4. **Infinite-dimensional `ℓ²(ℕ, ℝ)` witnesses**
   (`InnerProductSpace.lipschitzOnWith_one_sin_single_l2`,
   `InnerProductSpace.integral_deriv_sin_single_l2`,
   `InnerProductSpace.lipschitzOnWith_one_abs_single_l2`,
   `InnerProductSpace.ae_differentiableAt_abs_single_l2`,
   `InnerProductSpace.not_differentiableAt_zero_abs_single_l2`): positive Bochner FTC witness and
   pointwise non-differentiability sharpness witness on `lp (fun _ : ℕ ↦ ℝ) 2`.

## Main declarations

- `LipschitzOnWith.ae_differentiableAt_of_mem_Ioo_hilbert`
- `LipschitzWith.ae_differentiableAt_hilbert`
- `LipschitzOnWith.intervalIntegrable_deriv_hilbert`
- `LipschitzOnWith.integral_deriv_eq_sub_hilbert`
- `InnerProductSpace.ae_differentiableAt_of_locally_lipschitzOn_Ioi`
- `InnerProductSpace.norm_deriv_le_of_norm_sub_le_abs_sub_mul`
- `InnerProductSpace.lipschitzOnWith_one_sin_single_l2`
- `InnerProductSpace.integral_deriv_sin_single_l2`
- `InnerProductSpace.lipschitzOnWith_one_abs_single_l2`
- `InnerProductSpace.ae_differentiableAt_abs_single_l2`
- `InnerProductSpace.not_differentiableAt_zero_abs_single_l2`

## References

* Szilárd Csaba László, *On the strong convergence of the trajectories of a Tikhonov regularized
  second order dynamical system with asymptotically vanishing damping*, arXiv:2202.08980 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Submodule TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Hilbert-Space Rademacher Theorem and Bochner FTC on Intervals -/

section HilbertInterval

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma countable_of_orthonormal_separable
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [SeparableSpace V]
    {ι : Type*} {e : ι → V} (he : Orthonormal ℝ e) :
    Countable ι := by
  obtain ⟨s, hsc, hsd⟩ := exists_countable_dense V
  have hnonempty : ∀ i : ι, (Metric.ball (e i) (1 / 2) ∩ s).Nonempty := fun i ↦
    hsd.inter_open_nonempty (Metric.ball (e i) (1 / 2)) Metric.isOpen_ball
      ⟨e i, Metric.mem_ball_self (by norm_num)⟩
  choose f hf using hnonempty
  let g : ι → s := fun i ↦ ⟨f i, (hf i).2⟩
  have hg_inj : Function.Injective g := by
    intro i j hij
    by_contra hne
    have hfeq : f i = f j := congrArg Subtype.val hij
    have hdist_lt : dist (e i) (e j) < 1 := by
      calc dist (e i) (e j)
          ≤ dist (e i) (f i) + dist (f i) (e j) := dist_triangle _ _ _
        _ = dist (f i) (e i) + dist (f j) (e j) := by rw [dist_comm (e i), hfeq]
        _ < 1 / 2 + 1 / 2 :=
            add_lt_add (Metric.mem_ball.mp (hf i).1) (Metric.mem_ball.mp (hf j).1)
        _ = 1 := by norm_num
    have hdist_sq : dist (e i) (e j) ^ 2 = 2 := by
      rw [dist_eq_norm, norm_sub_sq_real, he.norm_eq_one i, he.norm_eq_one j, he.inner_eq_zero hne]
      norm_num
    have hsq_lt : dist (e i) (e j) ^ 2 < 1 ^ 2 :=
      sq_lt_sq' (by linarith [dist_nonneg (x := e i) (y := e j)]) hdist_lt
    linarith
  have : Countable s := hsc.to_subtype
  exact hg_inj.countable

private lemma sum_norm_deriv_sq_le_of_lipschitzWith
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type*} {e : ι → V} (he : Orthonormal ℝ e)
    {K : ℝ≥0} {γ : ℝ → V} (hγ : LipschitzWith K γ) {t : ℝ}
    (hd : ∀ i : ι, DifferentiableAt ℝ (fun s ↦ ⟪e i, γ s⟫_ℝ) t) (F : Finset ι) :
    ∑ i ∈ F, ‖deriv (fun s ↦ ⟪e i, γ s⟫_ℝ) t‖ ^ 2 ≤ (K : ℝ) ^ 2 := by
  let c : ι → ℝ → ℝ := fun i s ↦ ⟪e i, γ s⟫_ℝ
  have hslope_tendsto : ∀ i : ι,
      Tendsto (fun h : ℝ ↦ ‖h⁻¹ • (c i (t + h) - c i t)‖ ^ 2)
        (𝓝[≠] 0) (𝓝 (‖deriv (c i) t‖ ^ 2)) := by
    intro i
    have h1 := hasDerivAt_iff_tendsto_slope_zero.mp (hd i).hasDerivAt
    exact (continuous_pow 2).continuousAt.tendsto.comp
      (continuous_norm.continuousAt.tendsto.comp h1)
  have hsum_tendsto :
      Tendsto (fun h : ℝ ↦ ∑ i ∈ F, ‖h⁻¹ • (c i (t + h) - c i t)‖ ^ 2)
        (𝓝[≠] 0) (𝓝 (∑ i ∈ F, ‖deriv (c i) t‖ ^ 2)) := by
    classical
    refine Finset.induction_on F (by simp) fun i s his ih ↦ ?_
    simpa only [Finset.sum_insert his] using (hslope_tendsto i).add ih
  refine le_of_tendsto hsum_tendsto ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh0 : h ≠ 0 := Set.mem_compl_singleton_iff.mp hh
  have heq : ∀ i : ι, h⁻¹ • (c i (t + h) - c i t) = ⟪e i, h⁻¹ • (γ (t + h) - γ t)⟫_ℝ := by
    intro i
    simp only [c, smul_eq_mul, inner_smul_right, inner_sub_right]
  simp_rw [heq]
  refine (he.sum_inner_products_le (x := h⁻¹ • (γ (t + h) - γ t))).trans ?_
  have hnorm : ‖h⁻¹ • (γ (t + h) - γ t)‖ ≤ K := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, ← dist_eq_norm]
    have hdist : dist (γ (t + h)) (γ t) ≤ K * |h| := by
      simpa [Real.dist_eq] using hγ.dist_le_mul (t + h) t
    calc |h|⁻¹ * dist (γ (t + h)) (γ t)
        ≤ |h|⁻¹ * (K * |h|) := by gcongr
      _ = K := by
          have habs : |h| ≠ 0 := abs_ne_zero.mpr hh0
          field_simp
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

private lemma aestronglyMeasurable_of_forall_basis_inner
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [SeparableSpace V]
    {ι : Type*} (e : HilbertBasis ι ℝ V) {v : ℝ → V}
    (hv : ∀ i : ι, AEStronglyMeasurable (fun t ↦ ⟪e i, v t⟫_ℝ) volume) :
    AEStronglyMeasurable v volume := by
  have hspan : ∀ u ∈ Submodule.span ℝ (Set.range e),
      AEStronglyMeasurable (fun t ↦ ⟪u, v t⟫_ℝ) volume := by
    intro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨i, rfl⟩
      exact hv i
    · simp only [inner_zero_left]
      exact aestronglyMeasurable_const
    · intro x y _ _ hx hy
      simpa only [inner_add_left] using hx.fun_add hy
    · intro r x _ hx
      simpa only [real_inner_smul_left] using hx.const_mul r
  refine (TauCeti.aestronglyMeasurable_iff_forall_inner (𝕜 := ℝ)).mpr fun w ↦ ?_
  have hw_cl : w ∈ closure (Submodule.span ℝ (Set.range e) : Set V) := by
    rw [← Submodule.topologicalClosure_coe, e.dense_span]
    trivial
  obtain ⟨u, hu_mem, hu_tendsto⟩ := mem_closure_iff_seq_limit.mp hw_cl
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ hspan (u n) (hu_mem n)) ?_
  exact Eventually.of_forall fun t ↦
    (continuous_id.inner continuous_const).continuousAt.tendsto.comp hu_tendsto

private lemma exists_intervalIntegrable_hasDerivAt_of_lipschitzOnWith_Icc
    {K : ℝ≥0} {γ : ℝ → H} {a b : ℝ} (hab : a < b) (hγ : LipschitzOnWith K γ (Set.Icc a b)) :
    ∃ v : ℝ → H,
      (∀ p q : ℝ, IntervalIntegrable v MeasureTheory.volume p q) ∧
      (∀ t : ℝ, ‖v t‖ ≤ K) ∧
      (∀ t ∈ Set.Icc a b, ∫ τ in a..t, v τ = γ t - γ a) ∧
      (∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.Ioo a b → HasDerivAt γ (v t) t) := by
  let V : Submodule ℝ H := (Submodule.span ℝ (γ '' Set.Icc a b)).topologicalClosure
  have hV_closed : IsClosed (V : Set H) :=
    (Submodule.span ℝ (γ '' Set.Icc a b)).isClosed_topologicalClosure
  have : CompleteSpace V := hV_closed.completeSpace_coe
  have hV_sep : SeparableSpace V := by
    have h1 : IsSeparable (γ '' Set.Icc a b) :=
      (isCompact_Icc.image_of_continuousOn hγ.continuousOn).isSeparable
    have h2 : IsSeparable (V : Set H) := by
      rw [Submodule.topologicalClosure_coe]
      exact (h1.span (R := ℝ)).closure
    exact h2.separableSpace
  have hmem_V : ∀ s ∈ Set.Icc a b, γ s ∈ V := fun s hs ↦
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨s, hs, rfl⟩)
  let γ_V : ℝ → V :=
    fun t ↦ ⟨γ (Set.projIcc a b hab.le t), hmem_V _ (Set.projIcc a b hab.le t).property⟩
  have hγ_V_eq : ∀ t ∈ Set.Icc a b, (γ_V t : H) = γ t := by
    intro t ht
    simp only [γ_V, Set.projIcc_of_mem hab.le ht]
  have hγ_V_lip : LipschitzWith K γ_V := by
    refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
    change dist (γ (Set.projIcc a b hab.le s)) (γ (Set.projIcc a b hab.le t)) ≤ K * dist s t
    calc dist (γ (Set.projIcc a b hab.le s)) (γ (Set.projIcc a b hab.le t))
        ≤ K * dist (Set.projIcc a b hab.le s : ℝ) (Set.projIcc a b hab.le t : ℝ) :=
          hγ.dist_le_mul _ (Set.projIcc a b hab.le s).property _ (Set.projIcc a b hab.le t).property
      _ = K * dist (Set.projIcc a b hab.le s) (Set.projIcc a b hab.le t) := rfl
      _ ≤ K * (1 * dist s t) := by
          gcongr
          exact (LipschitzWith.projIcc hab.le).dist_le_mul s t
      _ = K * dist s t := by ring
  obtain ⟨ι, e, -⟩ := exists_hilbertBasis ℝ V
  have : Countable ι := countable_of_orthonormal_separable e.orthonormal
  let c : ι → ℝ → ℝ := fun i t ↦ ⟪e i, γ_V t⟫_ℝ
  have hc_lip : ∀ i : ι, LipschitzWith K (c i) := by
    intro i
    refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
    rw [Real.dist_eq, ← inner_sub_right]
    calc |⟪e i, γ_V s - γ_V t⟫_ℝ|
        ≤ ‖e i‖ * ‖γ_V s - γ_V t‖ := abs_real_inner_le_norm _ _
      _ = 1 * dist (γ_V s) (γ_V t) := by rw [e.orthonormal.norm_eq_one i, dist_eq_norm]
      _ ≤ 1 * (K * dist s t) := by gcongr; exact hγ_V_lip.dist_le_mul s t
      _ = K * dist s t := one_mul _
  have hae_coord : ∀ᵐ t ∂MeasureTheory.volume, ∀ i : ι, DifferentiableAt ℝ (c i) t :=
    ae_all_iff.mpr fun i ↦ (hc_lip i).ae_differentiableAt_real
  have hmem_lp : ∀ t : ℝ, (∀ i : ι, DifferentiableAt ℝ (c i) t) →
      ∃ h : Memℓp (fun i ↦ deriv (c i) t) 2,
        ‖(⟨fun i ↦ deriv (c i) t, h⟩ : lp (fun _ : ι ↦ ℝ) 2)‖ ≤ K := by
    intro t hd
    have hsum : ∀ F : Finset ι,
        ∑ i ∈ F, ‖deriv (c i) t‖ ^ (2 : ℝ≥0∞).toReal ≤ (K : ℝ) ^ (2 : ℝ≥0∞).toReal := by
      intro F
      have h2 : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
      simp_rw [h2, Real.rpow_natCast]
      exact sum_norm_deriv_sq_le_of_lipschitzWith e.orthonormal hγ_V_lip hd F
    have hlp : Memℓp (fun i ↦ deriv (c i) t) 2 := memℓp_gen' hsum
    exact ⟨hlp, lp.norm_le_of_forall_sum_le (by norm_num) K.coe_nonneg hsum⟩
  classical
  let v_V : ℝ → V := fun t ↦
    if h : ∃ hlp : Memℓp (fun i ↦ deriv (c i) t) 2,
        ‖(⟨fun i ↦ deriv (c i) t, hlp⟩ : lp (fun _ : ι ↦ ℝ) 2)‖ ≤ K then
      e.repr.symm ⟨fun i ↦ deriv (c i) t, h.choose⟩
    else 0
  have hv_V_norm : ∀ t : ℝ, ‖v_V t‖ ≤ K := by
    intro t
    dsimp only [v_V]
    split_ifs with h
    · rw [LinearIsometryEquiv.norm_map]
      exact h.choose_spec
    · simp
  have hv_V_inner_ae : ∀ i : ι, (fun t ↦ ⟪e i, v_V t⟫_ℝ) =ᵐ[MeasureTheory.volume] deriv (c i) := by
    intro i
    filter_upwards [hae_coord] with t ht
    have hex := hmem_lp t ht
    simp only [v_V, hex, ↓reduceDIte, ← e.repr_apply_apply,
      LinearIsometryEquiv.apply_symm_apply, lp.coe_mk]
  have hv_V_meas : AEStronglyMeasurable v_V MeasureTheory.volume :=
    aestronglyMeasurable_of_forall_basis_inner e fun i ↦
      (aestronglyMeasurable_deriv (c i) MeasureTheory.volume).congr (hv_V_inner_ae i).symm
  have hv_V_int : ∀ p q : ℝ, IntervalIntegrable v_V MeasureTheory.volume p q := by
    intro p q
    rw [intervalIntegrable_iff]
    have hlt : MeasureTheory.volume (Set.uIoc p q) < ⊤ :=
      lt_of_le_of_lt (measure_mono Set.uIoc_subset_uIcc) isCompact_uIcc.measure_lt_top
    refine Integrable.mono' (g := fun _ ↦ (K : ℝ))
      (integrableOn_const (hs := hlt.ne)) hv_V_meas.restrict ?_
    exact Eventually.of_forall hv_V_norm
  have hv_V_ftc : ∀ t : ℝ, ∫ τ in a..t, v_V τ = γ_V t - γ_V a := by
    intro t
    apply e.repr.injective
    ext i
    rw [e.repr_apply_apply, e.repr_apply_apply]
    have hcomm := (innerSL ℝ (e i)).intervalIntegral_comp_comm (hv_V_int a t)
    dsimp only [Function.comp_def, innerSL_apply_apply] at hcomm
    rw [← hcomm]
    have hcongr : ∫ τ in a..t, ⟪e i, v_V τ⟫_ℝ = ∫ τ in a..t, deriv (c i) τ := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hv_V_inner_ae i] with τ hτ _
      exact hτ
    rw [hcongr,
      (hc_lip i).lipschitzOnWith.absolutelyContinuousOnInterval.integral_deriv_eq_sub,
      inner_sub_right]
  let v : ℝ → H := fun t ↦ V.subtypeL (v_V t)
  have hv_int : ∀ p q : ℝ, IntervalIntegrable v MeasureTheory.volume p q := fun p q ↦
    ⟨V.subtypeL.integrable_comp (hv_V_int p q).1, V.subtypeL.integrable_comp (hv_V_int p q).2⟩
  have hv_norm : ∀ t : ℝ, ‖v t‖ ≤ K := fun t ↦ hv_V_norm t
  have hv_ftc : ∀ t ∈ Set.Icc a b, ∫ τ in a..t, v τ = γ t - γ a := by
    intro t ht
    have hcomm := V.subtypeL.intervalIntegral_comp_comm (hv_V_int a t)
    rw [hcomm, hv_V_ftc t, map_sub]
    change (γ_V t : H) - (γ_V a : H) = γ t - γ a
    rw [hγ_V_eq t ht, hγ_V_eq a ⟨le_rfl, hab.le⟩]
  have hv_deriv : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.Ioo a b → HasDerivAt γ (v t) t := by
    filter_upwards [(hv_int a b).ae_hasDerivAt_integral] with t ht hmem
    have hmem_uIcc : t ∈ Set.uIcc a b := by
      rw [Set.uIcc_of_le hab.le]
      exact Set.Ioo_subset_Icc_self hmem
    have ha_uIcc : a ∈ Set.uIcc a b := Set.left_mem_uIcc
    have h1 : HasDerivAt (fun s ↦ (∫ τ in a..s, v τ) + γ a) (v t) t := by
      simpa using (ht hmem_uIcc a ha_uIcc).add_const (γ a)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with s hs
    rw [hv_ftc s (Set.Ioo_subset_Icc_self hs), sub_add_cancel]
  exact ⟨v, hv_int, hv_norm, hv_ftc, hv_deriv⟩

/-- **Hilbert-space Rademacher theorem on compact intervals**: a `K`-Lipschitz curve `γ : ℝ → H` on
`Set.Icc a b` into an arbitrary complete real inner product space `H` is differentiable almost
everywhere on `Set.Ioo a b` with derivative norm bounded by `K`. -/
theorem LipschitzOnWith.ae_differentiableAt_of_mem_Ioo_hilbert
    {K : NNReal} {γ : ℝ → H} {a b : ℝ} (hγ : LipschitzOnWith K γ (Set.Icc a b)) :
    ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.Ioo a b →
      DifferentiableAt ℝ γ t ∧ ‖deriv γ t‖ ≤ K := by
  by_cases hab : a < b
  · obtain ⟨v, _, hv_norm, _, hv_deriv⟩ :=
      exists_intervalIntegrable_hasDerivAt_of_lipschitzOnWith_Icc hab hγ
    filter_upwards [hv_deriv] with t ht hmem
    have hdt := ht hmem
    exact ⟨hdt.differentiableAt, hdt.deriv.symm ▸ hv_norm t⟩
  · exact Eventually.of_forall fun t ht ↦ (hab (lt_trans ht.1 ht.2)).elim

/-- **Hilbert-space Rademacher theorem for globally Lipschitz curves**: a globally `K`-Lipschitz
curve `γ : ℝ → H` into an arbitrary complete real inner product space `H` is differentiable almost
everywhere on `ℝ` with `‖deriv γ t‖ ≤ K`. -/
theorem LipschitzWith.ae_differentiableAt_hilbert
    {K : NNReal} {γ : ℝ → H} (hγ : LipschitzWith K γ) :
    ∀ᵐ t ∂MeasureTheory.volume, DifferentiableAt ℝ γ t ∧ ‖deriv γ t‖ ≤ K := by
  have hn : ∀ n : ℕ, ∀ᵐ t ∂MeasureTheory.volume,
      t ∈ Set.Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ) → DifferentiableAt ℝ γ t ∧ ‖deriv γ t‖ ≤ K :=
    fun n ↦ LipschitzOnWith.ae_differentiableAt_of_mem_Ioo_hilbert
      (hγ.lipschitzOnWith (s := Set.Icc (-(n + 1 : ℝ)) (n + 1 : ℝ)))
  filter_upwards [ae_all_iff.mpr hn] with t ht
  obtain ⟨n, hn_gt⟩ := exists_nat_gt |t|
  have hmem : t ∈ Set.Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ) := by
    rw [abs_lt] at hn_gt
    exact ⟨by linarith, by linarith⟩
  exact ht n hmem

/-- For any `K`-Lipschitz curve `γ : ℝ → H` on `Set.uIcc a b` into a complete real inner product
space `H`, `deriv γ` is Bochner interval-integrable on `a..b`. -/
private theorem LipschitzOnWith.intervalIntegrable_deriv_hilbert
    {K : NNReal} {γ : ℝ → H} {a b : ℝ} (hγ : LipschitzOnWith K γ (Set.uIcc a b)) :
    IntervalIntegrable (deriv γ) MeasureTheory.volume a b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this (Set.uIcc_comm b a ▸ hγ) (le_of_not_ge hab)).symm
  rw [Set.uIcc_of_le hab] at hγ
  rcases hab.eq_or_lt with rfl | hab_lt
  · exact IntervalIntegrable.refl
  · obtain ⟨v, hv_int, _, _, hv_deriv⟩ :=
      exists_intervalIntegrable_hasDerivAt_of_lipschitzOnWith_Icc hab_lt hγ
    have hne_b : ∀ᵐ t ∂MeasureTheory.volume, t ≠ b := by
      simp [ae_iff, measure_singleton]
    refine (hv_int a b).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr ?_)
    filter_upwards [hv_deriv, hne_b] with t ht htb hmem
    rw [Set.uIoc_of_le hab] at hmem
    exact (ht ⟨hmem.1, lt_of_le_of_ne hmem.2 htb⟩).deriv.symm

/-- **Bochner Fundamental Theorem of Calculus for Hilbert-space Lipschitz curves**: if `γ : ℝ → H`
is `K`-Lipschitz on `Set.uIcc a b` with values in a complete real inner product space `H`, then
`∫ t in a..b, deriv γ t = γ b - γ a`. -/
private theorem LipschitzOnWith.integral_deriv_eq_sub_hilbert
    {K : NNReal} {γ : ℝ → H} {a b : ℝ} (hγ : LipschitzOnWith K γ (Set.uIcc a b)) :
    ∫ t in a..b, deriv γ t = γ b - γ a := by
  wlog hab : a ≤ b generalizing a b
  · rw [intervalIntegral.integral_symm, this (Set.uIcc_comm b a ▸ hγ) (le_of_not_ge hab), neg_sub]
  rw [Set.uIcc_of_le hab] at hγ
  rcases hab.eq_or_lt with rfl | hab_lt
  · simp
  · obtain ⟨v, _, _, hv_ftc, hv_deriv⟩ :=
      exists_intervalIntegrable_hasDerivAt_of_lipschitzOnWith_Icc hab_lt hγ
    have hne_b : ∀ᵐ t ∂MeasureTheory.volume, t ≠ b := by
      simp [ae_iff, measure_singleton]
    have hcongr : ∫ t in a..b, deriv γ t = ∫ t in a..b, v t := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hv_deriv, hne_b] with t ht htb hmem
      rw [Set.uIoc_of_le hab] at hmem
      exact (ht ⟨hmem.1, lt_of_le_of_ne hmem.2 htb⟩).deriv
    rw [hcongr, hv_ftc b ⟨hab, le_rfl⟩]

end HilbertInterval

/-! ### Local-Lipschitz Rays and Scalar-Majorized Derivative Bounds -/

namespace InnerProductSpace

section LocallyLipschitzRay

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- If `γ : ℝ → H` into a complete real inner product space `H` is Lipschitz on every compact
subinterval `Set.Icc a b` strictly inside `Set.Ioi t₀`, then `γ` is differentiable almost everywhere
on `Set.Ioi t₀`. -/
theorem ae_differentiableAt_of_locally_lipschitzOn_Ioi
    {γ : ℝ → H} {t₀ : ℝ}
    (hγ : ∀ a b : ℝ, t₀ < a → a ≤ b → ∃ K : NNReal, LipschitzOnWith K γ (Set.Icc a b)) :
    ∀ᵐ t ∂MeasureTheory.volume, t₀ < t → DifferentiableAt ℝ γ t := by
  have hn : ∀ n : ℕ, ∀ᵐ t ∂MeasureTheory.volume,
      t ∈ Set.Ioo (t₀ + 1 / (n + 1 : ℝ)) (t₀ + (n + 1 : ℝ)) → DifferentiableAt ℝ γ t := by
    intro n
    have ha : t₀ < t₀ + 1 / (n + 1 : ℝ) := by
      have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      linarith
    have hab : t₀ + 1 / (n + 1 : ℝ) ≤ t₀ + (n + 1 : ℝ) := by
      have h1 : 1 / (n + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith
    obtain ⟨K, hK⟩ := hγ _ _ ha hab
    filter_upwards [hK.ae_differentiableAt_of_mem_Ioo_hilbert] with t ht hmem
    exact (ht hmem).1
  filter_upwards [ae_all_iff.mpr hn] with t ht ht₀
  obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt (sub_pos.mpr ht₀)
  obtain ⟨n₂, hn₂⟩ := exists_nat_gt (t - t₀)
  let n := max n₁ n₂
  have hleft : t₀ + 1 / (n + 1 : ℝ) < t := by
    have hle : 1 / (n + 1 : ℝ) ≤ 1 / (n₁ + 1 : ℝ) := by
      gcongr
      exact le_max_left n₁ n₂
    linarith
  have hright : t < t₀ + (n + 1 : ℝ) := by
    have hle : (n₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right n₁ n₂
    linarith
  exact ht n ⟨hleft, hright⟩

end LocallyLipschitzRay

section PointwiseDerivBound

/-- Pointwise derivative norm bound in any real seminormed space under scalar majorization on an
open ray: if `t₀ < t`, `γ` is differentiable at `t`, `HasDerivAt φ φ' t`, `0 ≤ M`, and
`‖γ s - γ t‖ ≤ |φ s - φ t| * M` for all `s > t₀`, then `‖deriv γ t‖ ≤ |φ'| * M`. -/
theorem norm_deriv_le_of_norm_sub_le_abs_sub_mul
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} {φ : ℝ → ℝ} {φ' M t₀ t : ℝ}
    (ht : t₀ < t) (hd : DifferentiableAt ℝ γ t) (hφ : HasDerivAt φ φ' t) (hM : 0 ≤ M)
    (hbound : ∀ s, t₀ < s → ‖γ s - γ t‖ ≤ |φ s - φ t| * M) :
    ‖deriv γ t‖ ≤ |φ'| * M := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let ε : ℝ := δ / (M + 1)
  have hε : 0 < ε := div_pos hδ (by linarith)
  have hφ_lip : ∀ᶠ s in 𝓝 t, |φ s - φ t| ≤ (|φ'| + ε) * ‖s - t‖ := by
    filter_upwards [hφ.hasFDerivAt.isLittleO.bound hε] with s hs
    rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Real.norm_eq_abs] at hs
    calc |φ s - φ t|
        = |(φ s - φ t - (s - t) * φ') + (s - t) * φ'| := by ring_nf
      _ ≤ |φ s - φ t - (s - t) * φ'| + |(s - t) * φ'| := abs_add_le _ _
      _ ≤ ε * ‖s - t‖ + |φ'| * ‖s - t‖ := by
          rw [abs_mul, ← Real.norm_eq_abs (s - t), mul_comm ‖s - t‖ |φ'|]
          gcongr
      _ = (|φ'| + ε) * ‖s - t‖ := by ring
  have hev : ∀ᶠ s in 𝓝 t,
      t₀ < s ∧ |φ s - φ t| ≤ (|φ'| + ε) * ‖s - t‖ ∧
        ‖γ s - γ t - (fderiv ℝ γ t) (s - t)‖ ≤ ε * ‖s - t‖ := by
    filter_upwards [Ioi_mem_nhds ht, hφ_lip, hd.hasFDerivAt.isLittleO.bound hε] with s h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨r, hr, hr_ball⟩ := Metric.eventually_nhds_iff.mp hev
  let s : ℝ := t + r / 2
  have hs_dist : dist s t < r := by
    rw [Real.dist_eq, show s - t = r / 2 by ring, abs_of_pos (half_pos hr)]
    linarith
  obtain ⟨hs_gt, hs_φ, hs_fd⟩ := hr_ball hs_dist
  have hst_eq : s - t = r / 2 := by ring
  have hst_norm : ‖s - t‖ = r / 2 := by
    rw [Real.norm_eq_abs, hst_eq, abs_of_pos (half_pos hr)]
  have hfd_apply : (fderiv ℝ γ t) (s - t) = (r / 2) • deriv γ t := by
    change (fderiv ℝ γ t) (s - t) = (r / 2) • (fderiv ℝ γ t) 1
    rw [hst_eq, ← ContinuousLinearMap.map_smul, smul_eq_mul, mul_one]
  have hmul : (r / 2) * ‖deriv γ t‖ ≤ ((|φ'| + ε) * M + ε) * (r / 2) := by
    calc (r / 2) * ‖deriv γ t‖
        = ‖(r / 2) • deriv γ t‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
      _ = ‖(fderiv ℝ γ t) (s - t)‖ := by rw [hfd_apply]
      _ ≤ ‖γ s - γ t‖ + ‖γ s - γ t - (fderiv ℝ γ t) (s - t)‖ := norm_le_insert _ _
      _ ≤ |φ s - φ t| * M + ε * ‖s - t‖ := add_le_add (hbound s hs_gt) hs_fd
      _ ≤ ((|φ'| + ε) * ‖s - t‖) * M + ε * ‖s - t‖ :=
          add_le_add (mul_le_mul_of_nonneg_right hs_φ hM) le_rfl
      _ = ((|φ'| + ε) * M + ε) * (r / 2) := by rw [hst_norm]; ring
  have hle : ‖deriv γ t‖ ≤ (|φ'| + ε) * M + ε :=
    le_of_mul_le_mul_right (by linarith) (half_pos hr)
  have hε_eq : ε * (M + 1) = δ := div_mul_cancel₀ δ (by linarith)
  linarith

end PointwiseDerivBound

/-! ### Non-Vacuity and Sharpness Witnesses on Infinite-Dimensional `ℓ²(ℕ, ℝ)` -/

section Witnesses

/-- Positive infinite-dimensional Hilbert-space witness: the curve
`t ↦ Real.sin t • lp.single 2 (0 : ℕ) (1 : ℝ)` in `lp (fun _ : ℕ ↦ ℝ) 2` is `1`-Lipschitz on every
interval `Set.uIcc a b`. -/
theorem lipschitzOnWith_one_sin_single_l2 (a b : ℝ) :
    LipschitzOnWith 1
      (fun t : ℝ ↦ (Real.sin t • lp.single 2 (0 : ℕ) (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2))
      (Set.uIcc a b) := by
  refine (LipschitzWith.of_dist_le_mul fun s t ↦ ?_).lipschitzOnWith
  rw [NNReal.coe_one, one_mul, dist_eq_norm, ← sub_smul, norm_smul,
    lp.norm_single (by norm_num), norm_one, mul_one, ← dist_eq_norm]
  simpa using Real.lipschitzWith_sin.dist_le_mul s t

/-- Explicit Bochner Fundamental Theorem of Calculus identity on infinite-dimensional
`lp (fun _ : ℕ ↦ ℝ) 2` for `t ↦ Real.sin t • lp.single 2 (0 : ℕ) (1 : ℝ)`. -/
theorem integral_deriv_sin_single_l2 (a b : ℝ) :
    ∫ t in a..b,
        deriv (fun s : ℝ ↦ (Real.sin s • lp.single 2 (0 : ℕ) (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)) t =
      (Real.sin b - Real.sin a) • (lp.single 2 (0 : ℕ) (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) := by
  rw [(lipschitzOnWith_one_sin_single_l2 a b).integral_deriv_eq_sub_hilbert, sub_smul]

/-- Sharpness witness on infinite-dimensional `lp (fun _ : ℕ ↦ ℝ) 2`: the curve
`t ↦ |t| • lp.single 2 (0 : ℕ) (1 : ℝ)` is `1`-Lipschitz on `Set.Icc (-1) 1`. -/
theorem lipschitzOnWith_one_abs_single_l2 :
    LipschitzOnWith 1
      (fun t : ℝ ↦ (|t| • lp.single 2 (0 : ℕ) (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2))
      (Set.Icc (-1) 1) := by
  refine (LipschitzWith.of_dist_le_mul fun s t ↦ ?_).lipschitzOnWith
  rw [NNReal.coe_one, one_mul, dist_eq_norm, ← sub_smul, norm_smul,
    lp.norm_single (by norm_num), norm_one, mul_one, Real.norm_eq_abs, Real.dist_eq]
  exact abs_abs_sub_abs_le_abs_sub s t

/-- By the Hilbert-space Rademacher theorem, `t ↦ |t| • lp.single 2 (0 : ℕ) (1 : ℝ)` in
`lp (fun _ : ℕ ↦ ℝ) 2` is differentiable almost everywhere on `Set.Ioo (-1) 1` with derivative norm
at most `1`. -/
theorem ae_differentiableAt_abs_single_l2 :
    ∀ᵐ t : ℝ ∂MeasureTheory.volume, t ∈ Set.Ioo (-1) 1 →
      DifferentiableAt ℝ
        (fun s : ℝ ↦ (|s| • lp.single 2 (0 : ℕ) (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)) t ∧
        ‖deriv (fun s : ℝ ↦ (|s| • lp.single 2 (0 : ℕ) (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)) t‖ ≤ 1 := by
  simpa using lipschitzOnWith_one_abs_single_l2.ae_differentiableAt_of_mem_Ioo_hilbert

/-- Sharpness of the almost-everywhere conclusion in
`LipschitzOnWith.ae_differentiableAt_of_mem_Ioo_hilbert`: although
`t ↦ |t| • lp.single 2 (0 : ℕ) (1 : ℝ)` is `1`-Lipschitz on `Set.Icc (-1) 1`, it fails to be
differentiable at `0 ∈ Set.Ioo (-1) 1`. -/
theorem not_differentiableAt_zero_abs_single_l2 :
    ¬ DifferentiableAt ℝ
      (fun t : ℝ ↦ (|t| • lp.single 2 (0 : ℕ) (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)) 0 := by
  intro hd
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 (0 : ℕ) (1 : ℝ)
  have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ innerSL ℝ e₀ (|t| • e₀)) 0 :=
    (innerSL ℝ e₀).differentiableAt.comp 0 hd
  have heq : (fun t : ℝ ↦ innerSL ℝ e₀ (|t| • e₀)) = abs := by
    ext t
    simp [e₀, innerSL_apply_apply]
  rw [heq] at hcomp
  exact not_differentiableAt_abs_zero hcomp

end Witnesses

end InnerProductSpace
