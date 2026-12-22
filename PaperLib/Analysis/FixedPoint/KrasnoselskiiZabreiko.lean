module

public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# Krasnosel'skii--Zabreiko Asymptotically Linear Fixed-Point Theorem

This module proves the Krasnosel'skii--Zabreiko fixed-point theorem for asymptotically linear
completely continuous operators on real Banach spaces under standard Lean axioms. If `F : E → E` is
continuous, maps bounded sets to relatively compact sets, and is asymptotically linear with respect
to a bounded linear operator `A : E →L[ℝ] E` in the sense that `‖F y - A y‖ / ‖y‖ → 0` along
`Bornology.cobounded E`, then `A` is necessarily a compact linear operator, and if `1` is not an
eigenvalue of `A`, then `F` admits a fixed point.

## Main declarations

- `FixedPoint.tendsto_norm_sub_div_norm_cobounded_iff`,
  `FixedPoint.exists_norm_sub_le_of_tendsto_cobounded`: characterization of cobounded asymptotic
  linearity `‖F y - A y‖ / ‖y‖ → 0` in terms of uniform `ε`-bounds outside closed balls.
- `FixedPoint.isCompactOperator_of_isCompact_closure_image_of_tendsto_sub_linear`: compactness of
  any bounded linear asymptotic derivative `A` of an operator mapping bounded sets to relatively
  compact sets.
- `FixedPoint.exists_fixedPoint_krasnoselskiiZabreiko`,
  `FixedPoint.exists_fixedPoint_krasnoselskiiZabreiko_of_forall`: the Krasnosel'skii--Zabreiko
  fixed-point theorem on real Banach spaces, proved via the Fredholm alternative
  (`IsCompactOperator.hasEigenvalue_or_mem_resolventSet`) and Schauder's fixed-point theorem
  (`TauCeti.schauderFixedPoint_closedConvex_continuousOn`).
- `FixedPoint.exists_witness_krasnoselskiiZabreiko`,
  `FixedPoint.exists_counterexample_krasnoselskiiZabreiko_eigenvalue_one`: positive realization and
  sharpness counterexample showing that `1` not being an eigenvalue of `A` cannot be omitted.

## References

* Alberto Cabada, Nikolay D. Dimitrov, Jagan Mohan Jonnalagadda, *Green's Functions and
  Existence of Solutions of Nonlinear Fractional Implicit Difference Equations with Dirichlet
  Boundary Conditions*, arXiv:2212.08851 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace FixedPoint

section KrasnoselskiiZabreiko

open Filter Metric Topology

/-- Cobounded decay `‖F y - A y‖ / ‖y‖ → 0` along `Bornology.cobounded E` holds if and only if
for every `ε > 0` there exists `R > 0` such that `‖F y - A y‖ ≤ ε * ‖y‖` whenever `R ≤ ‖y‖`. -/
theorem tendsto_norm_sub_div_norm_cobounded_iff {E : Type*} [SeminormedAddCommGroup E]
    {F A : E → E} :
    Filter.Tendsto (fun y : E ↦ ‖F y - A y‖ / ‖y‖) (Bornology.cobounded E) (𝓝 0) ↔
      ∀ ε > 0, ∃ R > 0, ∀ y : E, R ≤ ‖y‖ → ‖F y - A y‖ ≤ ε * ‖y‖ := by
  rw [Filter.hasBasis_cobounded_norm.tendsto_iff Metric.nhds_basis_ball]
  constructor
  · intro h ε hε
    obtain ⟨R₀, -, hR₀⟩ := h ε hε
    refine ⟨max R₀ 1, by positivity, fun y hy ↦ ?_⟩
    have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le (by positivity) hy
    have hball : dist (‖F y - A y‖ / ‖y‖) 0 < ε := hR₀ y ((le_max_left R₀ 1).trans hy)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) hy_pos.le)] at hball
    exact ((div_lt_iff₀ hy_pos).mp hball).le
  · intro h ε hε
    obtain ⟨R, hR_pos, hR⟩ := h (ε / 2) (half_pos hε)
    refine ⟨R, trivial, fun y hy ↦ ?_⟩
    have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le hR_pos hy
    have hdiv : ‖F y - A y‖ / ‖y‖ ≤ ε / 2 := (div_le_iff₀ hy_pos).mpr (hR y hy)
    rw [mem_ball_zero_iff, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hy_pos.le)]
    exact hdiv.trans_lt (half_lt_self hε)

/-- Quantitative extraction of a radius `R > 0` with `‖F y - A y‖ ≤ ε * ‖y‖` for `R ≤ ‖y‖` from
cobounded asymptotic linearity `‖F y - A y‖ / ‖y‖ → 0`. -/
lemma exists_norm_sub_le_of_tendsto_cobounded {E : Type*} [SeminormedAddCommGroup E]
    {F A : E → E}
    (hFA : Filter.Tendsto (fun y : E ↦ ‖F y - A y‖ / ‖y‖) (Bornology.cobounded E) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R > 0, ∀ y : E, R ≤ ‖y‖ → ‖F y - A y‖ ≤ ε * ‖y‖ :=
  tendsto_norm_sub_div_norm_cobounded_iff.mp hFA ε hε

/-- On a real Banach space `E`, if `F : E → E` maps bounded sets to sets with compact closure
and `A : E →L[ℝ] E` satisfies `‖F y - A y‖ / ‖y‖ → 0` along `Bornology.cobounded E`, then `A` is a
compact linear operator. -/
theorem isCompactOperator_of_isCompact_closure_image_of_tendsto_sub_linear
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} (hF_comp : ∀ s, Bornology.IsBounded s → IsCompact (closure (F '' s)))
    {A : E →L[ℝ] E}
    (hFA : Filter.Tendsto (fun y : E ↦ ‖F y - A y‖ / ‖y‖) (Bornology.cobounded E) (𝓝 0)) :
    IsCompactOperator (A : E → E) := by
  rcases subsingleton_or_nontrivial E with hSub | hNontriv
  · have hA0 : (A : E → E) = 0 := funext fun x ↦ Subsingleton.elim (A x) 0
    rw [hA0]
    exact isCompactOperator_zero
  · have htb : TotallyBounded (A '' Metric.sphere (0 : E) 1) := by
      rw [Metric.totallyBounded_iff]
      intro ε hε
      obtain ⟨R₀, hR₀_pos, hR₀⟩ := exists_norm_sub_le_of_tendsto_cobounded hFA (half_pos hε)
      set R : ℝ := max R₀ 1
      have hR_pos : 0 < R := by positivity
      have hS_comp : IsCompact ((fun z : E ↦ R⁻¹ • z) '' closure (F '' closedBall (0 : E) R)) :=
        (hF_comp _ isBounded_closedBall).image (continuous_const.smul continuous_id)
      obtain ⟨t, ht_fin, ht_cov⟩ :=
        Metric.totallyBounded_iff.mp hS_comp.totallyBounded (ε / 2) (half_pos hε)
      refine ⟨t, ht_fin, ?_⟩
      rintro _ ⟨x, hx_sph, rfl⟩
      have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx_sph
      have hRx_norm : ‖R • x‖ = R := by
        rw [norm_smul, Real.norm_of_nonneg hR_pos.le, hx_norm, mul_one]
      have hRx_mem : R⁻¹ • F (R • x) ∈
          (fun z : E ↦ R⁻¹ • z) '' closure (F '' closedBall (0 : E) R) :=
        ⟨F (R • x), subset_closure ⟨R • x, mem_closedBall_zero_iff.mpr hRx_norm.le, rfl⟩, rfl⟩
      obtain ⟨y, hy_mem, hy_ball⟩ := Set.mem_iUnion₂.mp (ht_cov hRx_mem)
      refine Set.mem_iUnion₂.mpr ⟨y, hy_mem, ?_⟩
      have hdiff : dist (A x) (R⁻¹ • F (R • x)) ≤ ε / 2 := by
        rw [dist_eq_norm]
        have hAx : A x = R⁻¹ • A (R • x) := by
          rw [map_smul, inv_smul_smul₀ hR_pos.ne']
        calc ‖A x - R⁻¹ • F (R • x)‖
            = ‖R⁻¹ • (A (R • x) - F (R • x))‖ := by rw [hAx, ← smul_sub]
          _ = R⁻¹ * ‖F (R • x) - A (R • x)‖ := by
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), norm_sub_rev]
          _ ≤ R⁻¹ * ((ε / 2) * ‖R • x‖) :=
              mul_le_mul_of_nonneg_left
                (hR₀ (R • x) (hRx_norm.symm ▸ le_max_left R₀ 1)) (inv_nonneg.mpr hR_pos.le)
          _ = ε / 2 := by
              rw [hRx_norm, mul_left_comm, inv_mul_cancel₀ hR_pos.ne', mul_one]
      exact mem_ball.mpr ((dist_triangle _ _ _).trans_lt
        (add_lt_add_of_le_of_lt hdiff (mem_ball.mp hy_ball) |>.trans_eq (add_halves ε)))
    have hK₀ : IsCompact (closure (A '' Metric.sphere (0 : E) 1)) :=
      htb.closure.isCompact_of_isClosed isClosed_closure
    let K : Set E := (fun p : ℝ × E ↦ p.1 • p.2) ''
      (Set.Icc (0 : ℝ) 1 ×ˢ closure (A '' Metric.sphere (0 : E) 1))
    have hK_comp : IsCompact K :=
      (isCompact_Icc.prod hK₀).image (continuous_fst.smul continuous_snd)
    have hA_sub : (A : E →ₗ[ℝ] E) '' closedBall (0 : E) 1 ⊆ K := by
      rintro _ ⟨x, hx_ball, rfl⟩
      rcases eq_or_ne x 0 with rfl | hx_ne
      · obtain ⟨e, he⟩ := exists_ne (0 : E)
        have he_pos : 0 < ‖e‖ := norm_pos_iff.mpr he
        have hu_sph : ‖e‖⁻¹ • e ∈ Metric.sphere (0 : E) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr he_pos.le),
            inv_mul_cancel₀ he_pos.ne']
        refine ⟨(0, A (‖e‖⁻¹ • e)), ⟨⟨le_rfl, zero_le_one⟩, subset_closure ⟨_, hu_sph, rfl⟩⟩, ?_⟩
        change (0 : ℝ) • A (‖e‖⁻¹ • e) = A 0
        rw [zero_smul, map_zero]
      · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
        have hu_sph : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
            inv_mul_cancel₀ hx_pos.ne']
        refine ⟨(‖x‖, A (‖x‖⁻¹ • x)),
          ⟨⟨hx_pos.le, mem_closedBall_zero_iff.mp hx_ball⟩, subset_closure ⟨_, hu_sph, rfl⟩⟩, ?_⟩
        change ‖x‖ • A (‖x‖⁻¹ • x) = A x
        rw [← map_smul, smul_inv_smul₀ hx_pos.ne']
    exact (isCompactOperator_iff_image_closedBall_subset_compact (A : E →ₗ[ℝ] E) zero_lt_one).mpr
      ⟨K, hK_comp, hA_sub⟩

/-- Krasnosel'skii--Zabreiko fixed-point theorem: on a real Banach space `E`, let `F : E → E` be
continuous and map bounded sets to sets with compact closure. Suppose `A : E →L[ℝ] E` is a bounded
linear operator such that `1` is not an eigenvalue of `A` and `‖F y - A y‖ / ‖y‖ → 0` along
`Bornology.cobounded E`. Then `F` admits a fixed point in `E`. -/
theorem exists_fixedPoint_krasnoselskiiZabreiko
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} (hF_cont : Continuous F)
    (hF_comp : ∀ s, Bornology.IsBounded s → IsCompact (closure (F '' s)))
    {A : E →L[ℝ] E} (hA_eig : ¬ Module.End.HasEigenvalue (A : Module.End ℝ E) (1 : ℝ))
    (hFA : Filter.Tendsto (fun y : E ↦ ‖F y - A y‖ / ‖y‖) (Bornology.cobounded E) (𝓝 0)) :
    ∃ y : E, Function.IsFixedPt F y := by
  have hA_comp : IsCompactOperator (A : E → E) :=
    isCompactOperator_of_isCompact_closure_image_of_tendsto_sub_linear hF_comp hFA
  have hres : (1 : ℝ) ∈ resolventSet ℝ A :=
    (hA_comp.hasEigenvalue_or_mem_resolventSet one_ne_zero).resolve_left hA_eig
  have hu : IsUnit (1 - A : E →L[ℝ] E) := by
    simpa only [map_one] using spectrum.mem_resolventSet_iff.mp hres
  let u : (E →L[ℝ] E)ˣ := hu.unit
  have hu_eq : (u : E →L[ℝ] E) = 1 - A := hu.unit_spec
  let B : E →L[ℝ] E := (↑u⁻¹ : E →L[ℝ] E)
  have hmul_B : (1 - A) * B = 1 := by
    simp only [B, ← hu_eq, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  let T : E → E := fun y ↦ B (F y - A y)
  have hT_fix : ∀ y : E, Function.IsFixedPt T y → Function.IsFixedPt F y := by
    intro y hy
    have h1 : (1 - A) (T y) = (1 - A) y := congrArg (⇑(1 - A : E →L[ℝ] E)) hy
    have h2 : (1 - A) (T y) = F y - A y := by
      change ((1 - A) * B) (F y - A y) = F y - A y
      rw [hmul_B, one_apply_eq_self]
    rw [h2, sub_apply, one_apply_eq_self] at h1
    exact sub_left_inj.mp h1
  have hT_comp : ∀ s : Set E, Bornology.IsBounded s → IsCompact (closure (T '' s)) := by
    intro s hs
    have hK₁ : IsCompact (B '' closure (F '' s)) := (hF_comp s hs).image B.continuous
    have hBA_comp : IsCompactOperator ((B.comp A : E →L[ℝ] E) : E → E) :=
      hA_comp.clm_comp B
    have hK₂ : IsCompact (closure (((B.comp A : E →L[ℝ] E) : E →ₗ[ℝ] E) '' s)) :=
      hBA_comp.isCompact_closure_image_of_bounded hs
    have hK_sub : IsCompact ((fun p : E × E ↦ p.1 - p.2) ''
        ((B '' closure (F '' s)) ×ˢ closure (((B.comp A : E →L[ℝ] E) : E →ₗ[ℝ] E) '' s))) :=
      (hK₁.prod hK₂).image (continuous_fst.sub continuous_snd)
    refine hK_sub.closure_of_subset ?_
    rintro _ ⟨y, hy_mem, rfl⟩
    refine ⟨(B (F y), B (A y)),
      ⟨⟨F y, subset_closure ⟨y, hy_mem, rfl⟩, rfl⟩, subset_closure ⟨y, hy_mem, rfl⟩⟩, ?_⟩
    simp only [T, map_sub]
  obtain ⟨R₀, hR₀_pos, hR₀⟩ :=
    exists_norm_sub_le_of_tendsto_cobounded hFA (by positivity : 0 < (2 * (‖B‖ + 1))⁻¹)
  have hT_outer : ∀ y : E, R₀ ≤ ‖y‖ → ‖T y‖ ≤ 2⁻¹ * ‖y‖ := by
    intro y hy
    have hcoef : ‖B‖ * (2 * (‖B‖ + 1))⁻¹ ≤ 2⁻¹ := by
      rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    calc ‖T y‖ = ‖B (F y - A y)‖ := rfl
      _ ≤ ‖B‖ * ‖F y - A y‖ := B.le_opNorm _
      _ ≤ ‖B‖ * ((2 * (‖B‖ + 1))⁻¹ * ‖y‖) :=
          mul_le_mul_of_nonneg_left (hR₀ y hy) (norm_nonneg B)
      _ = (‖B‖ * (2 * (‖B‖ + 1))⁻¹) * ‖y‖ := (mul_assoc _ _ _).symm
      _ ≤ 2⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_right hcoef (norm_nonneg y)
  obtain ⟨C, hC⟩ := (hT_comp (closedBall (0 : E) R₀) isBounded_closedBall).isBounded.exists_norm_le
  set R : ℝ := max R₀ (max C 0)
  have hR_pos : 0 < R := lt_of_lt_of_le hR₀_pos (le_max_left R₀ (max C 0))
  have hMaps : Set.MapsTo T (closedBall (0 : E) R) (closedBall (0 : E) R) := by
    intro y hy
    rw [mem_closedBall_zero_iff] at hy ⊢
    rcases le_or_gt ‖y‖ R₀ with hy_le | hy_gt
    · exact (hC (T y) (subset_closure ⟨y, mem_closedBall_zero_iff.mpr hy_le, rfl⟩)).trans
        ((le_max_left C 0).trans (le_max_right R₀ (max C 0)))
    · exact (hT_outer y hy_gt.le).trans
        ((mul_le_of_le_one_left (norm_nonneg y) (by norm_num)).trans hy)
  obtain ⟨y, -, hy_fix⟩ := TauCeti.schauderFixedPoint_closedConvex_continuousOn
    isClosed_closedBall (convex_closedBall (0 : E) R) ⟨0, mem_closedBall_self hR_pos.le⟩
    (B.continuous.comp (hF_cont.sub A.continuous)).continuousOn hMaps
    (hT_comp (closedBall (0 : E) R) isBounded_closedBall)
  exact ⟨y, hT_fix y hy_fix⟩

/-- Quantified `ε`-`R` formulation of the Krasnosel'skii--Zabreiko fixed-point theorem: if `F` is
continuous, maps bounded sets to sets with compact closure, `1` is not an eigenvalue of
`A : E →L[ℝ] E`, and for every `ε > 0` there exists `R > 0` such that `‖F y - A y‖ ≤ ε * ‖y‖`
whenever `R ≤ ‖y‖`, then `F` admits a fixed point in `E`. -/
theorem exists_fixedPoint_krasnoselskiiZabreiko_of_forall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} (hF_cont : Continuous F)
    (hF_comp : ∀ s, Bornology.IsBounded s → IsCompact (closure (F '' s)))
    {A : E →L[ℝ] E} (hA_eig : ¬ Module.End.HasEigenvalue (A : Module.End ℝ E) (1 : ℝ))
    (hFA : ∀ ε > 0, ∃ R > 0, ∀ y : E, R ≤ ‖y‖ → ‖F y - A y‖ ≤ ε * ‖y‖) :
    ∃ y : E, Function.IsFixedPt F y :=
  exists_fixedPoint_krasnoselskiiZabreiko hF_cont hF_comp hA_eig
    (tendsto_norm_sub_div_norm_cobounded_iff.mpr hFA)

section Witnesses

private lemma isCompact_closure_image_of_isBounded_real {f : ℝ → ℝ} (hf : Continuous f)
    {s : Set ℝ} (hs : Bornology.IsBounded s) :
    IsCompact (closure (f '' s)) := by
  obtain ⟨R, hR⟩ := hs.exists_norm_le
  have himg : IsCompact (f '' closedBall (0 : ℝ) R) := (isCompact_closedBall 0 R).image hf
  exact himg.closure_of_subset
    (Set.image_mono fun x hx ↦ mem_closedBall_zero_iff.mpr (hR x hx))

private lemma tendsto_cobounded_of_norm_sub_le_one {F A : ℝ → ℝ}
    (hbd : ∀ y : ℝ, ‖F y - A y‖ ≤ 1) :
    Filter.Tendsto (fun y : ℝ ↦ ‖F y - A y‖ / ‖y‖) (Bornology.cobounded ℝ) (𝓝 0) := by
  rw [tendsto_norm_sub_div_norm_cobounded_iff]
  intro ε hε
  refine ⟨ε⁻¹, inv_pos.mpr hε, fun y hy ↦ ?_⟩
  have h1 : 1 ≤ ε * ‖y‖ := by
    calc (1 : ℝ) = ε * ε⁻¹ := (mul_inv_cancel₀ hε.ne').symm
      _ ≤ ε * ‖y‖ := mul_le_mul_of_nonneg_left hy hε.le
  exact (hbd y).trans h1

/-- Non-vacuity witness on `ℝ`: the nonlinear asymptotically linear map `F y = (1 / 2) * y + sin y`
and nontrivial linear operator `A y = (1 / 2) * y` satisfy every hypothesis of
`exists_fixedPoint_krasnoselskiiZabreiko` with `F ≠ A` and `A ≠ 0`, and `F` admits a fixed point. -/
theorem exists_witness_krasnoselskiiZabreiko :
    ∃ (F : ℝ → ℝ) (A : ℝ →L[ℝ] ℝ),
      (∃ y : ℝ, F y ≠ A y) ∧
        A ≠ 0 ∧
        Continuous F ∧
        (∀ s : Set ℝ, Bornology.IsBounded s → IsCompact (closure (F '' s))) ∧
        ¬ Module.End.HasEigenvalue (A : Module.End ℝ ℝ) (1 : ℝ) ∧
        Filter.Tendsto (fun y : ℝ ↦ ‖F y - A y‖ / ‖y‖) (Bornology.cobounded ℝ) (𝓝 0) ∧
        ∃ y : ℝ, Function.IsFixedPt F y := by
  let F : ℝ → ℝ := fun y ↦ (1 / 2 : ℝ) * y + Real.sin y
  let A : ℝ →L[ℝ] ℝ := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hF_cont : Continuous F := (continuous_const.mul continuous_id).add Real.continuous_sin
  have hF_comp : ∀ s : Set ℝ, Bornology.IsBounded s → IsCompact (closure (F '' s)) :=
    fun s hs ↦ isCompact_closure_image_of_isBounded_real hF_cont hs
  have hA_eig : ¬ Module.End.HasEigenvalue (A : Module.End ℝ ℝ) (1 : ℝ) := by
    intro heig
    obtain ⟨v, hv_vec⟩ := heig.exists_hasEigenvector
    have hv_eq : (1 / 2 : ℝ) * v = v := by
      simpa [A, smul_eq_mul] using Module.End.mem_eigenspace_iff.mp hv_vec.1
    exact hv_vec.2 (by linarith)
  have hFA : Filter.Tendsto (fun y : ℝ ↦ ‖F y - A y‖ / ‖y‖) (Bornology.cobounded ℝ) (𝓝 0) :=
    tendsto_cobounded_of_norm_sub_le_one fun y ↦ by
      have hsub : F y - A y = Real.sin y := by
        simp [F, A, smul_eq_mul]
      rw [hsub, Real.norm_eq_abs]
      exact Real.abs_sin_le_one y
  refine ⟨F, A, ⟨Real.pi / 2, ?_⟩, ?_, hF_cont, hF_comp, hA_eig, hFA,
    exists_fixedPoint_krasnoselskiiZabreiko hF_cont hF_comp hA_eig hFA⟩
  · simp [F, A, Real.sin_pi_div_two]
  · intro h0
    have h1 := DFunLike.congr_fun h0 (1 : ℝ)
    simp [A] at h1

/-- Sharpness counterexample on `ℝ`: the translation `F y = y + 1` with asymptotic linear part
`A = id` satisfies continuity, compact closure on bounded sets, and cobounded asymptotic linearity,
yet `1` is an eigenvalue of `A` and `F` has no fixed point. -/
theorem exists_counterexample_krasnoselskiiZabreiko_eigenvalue_one :
    ∃ (F : ℝ → ℝ) (A : ℝ →L[ℝ] ℝ),
      Continuous F ∧
        (∀ s : Set ℝ, Bornology.IsBounded s → IsCompact (closure (F '' s))) ∧
        Filter.Tendsto (fun y : ℝ ↦ ‖F y - A y‖ / ‖y‖) (Bornology.cobounded ℝ) (𝓝 0) ∧
        Module.End.HasEigenvalue (A : Module.End ℝ ℝ) (1 : ℝ) ∧
        ¬ ∃ y : ℝ, Function.IsFixedPt F y := by
  let F : ℝ → ℝ := fun y ↦ y + 1
  let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  have hF_cont : Continuous F := continuous_id.add continuous_const
  have hF_comp : ∀ s : Set ℝ, Bornology.IsBounded s → IsCompact (closure (F '' s)) :=
    fun s hs ↦ isCompact_closure_image_of_isBounded_real hF_cont hs
  have hFA : Filter.Tendsto (fun y : ℝ ↦ ‖F y - A y‖ / ‖y‖) (Bornology.cobounded ℝ) (𝓝 0) :=
    tendsto_cobounded_of_norm_sub_le_one fun y ↦ by
      have hsub : F y - A y = 1 := by simp [F, A]
      rw [hsub, norm_one]
  have hA_eig : Module.End.HasEigenvalue (A : Module.End ℝ ℝ) (1 : ℝ) :=
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨by simp [A], one_ne_zero⟩
  refine ⟨F, A, hF_cont, hF_comp, hFA, hA_eig, ?_⟩
  rintro ⟨y, hy⟩
  have hEq : y + 1 = y := hy
  linarith

end Witnesses

end KrasnoselskiiZabreiko

end FixedPoint
