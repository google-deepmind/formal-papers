module

public import PaperLib.MeasureTheory.Function.BochnerDuality
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic

/-!
# Weak-$*$ Closedness of $L^\infty(\mu; Y)$ in $L^1(\mu; X^*)^*$

This module establishes the weak-$*$ closedness of $L^\infty(\mu; Y)$ embedded into the dual
space $L^1(\mu; X^*)^*$ for a reflexive submodule $Y \le X$ over a finite measure space
$(\Omega, \Sigma, \mu)$ (Pakhrou, *Math. Nachr.* **281**(3) (2008), Proposition 3.1):

* **Canonical evaluation embedding (`MeasureTheory.Lp.toBochnerDual`)**:
  For a submodule $Y \le X$ of a real normed space $X$, integration against the evaluation
  pairing defines a contractive linear operator
  $J : L^\infty(\mu; Y) \to_L L^1(\mu; X^*)^*$ with $\lVert J \rVert \le 1$.
* **Range characterization and weak-$*$ closedness
  (`MeasureTheory.Lp.range_toBochnerDual_eq_range_precomp`,
  `MeasureTheory.Lp.isClosed_weakStar_range_of_isReflexive`)**:
  When $Y$ is reflexive and $\mu$ is finite, the restriction operator
  $R : L^1(\mu; X^*) \to_L L^1(\mu; Y^*)$ is surjective via norm-preserving Hahn–Banach lifts
  of simple functions, identifying the range of $J$ with the weak-$*$ closed annihilator
  $(\ker R)^\perp$ in `WeakDual ℝ (Lp (StrongDual ℝ X) 1 μ)`.

## Main declarations

* `MeasureTheory.Lp.toBochnerDual`
* `MeasureTheory.Lp.toBochnerDual_apply`
* `MeasureTheory.Lp.norm_toBochnerDual_le`
* `MeasureTheory.Lp.range_toBochnerDual_eq_range_precomp`
* `MeasureTheory.Lp.isClosed_weakStar_range_of_isReflexive`

## References

* Syamantak Das, Tanmoy Paul, *A study on various generalizations of Generalized centers
  $\bm{(GC)}$ in Banach spaces*, arXiv:2311.15818 (2023) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter Function Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory.Lp

section Helpers

private lemma exists_nat_strongRec_seq {α : Type*} (P : ∀ n : ℕ, (Fin n → α) → α → Prop)
    (hstep : ∀ (n : ℕ) (prev : Fin n → α),
      (∀ i : Fin n, P i.val (fun j : Fin i.val ↦ prev ⟨j.val, lt_trans j.isLt i.isLt⟩) (prev i)) →
      ∃ a : α, P n prev a) :
    ∃ u : ℕ → α, ∀ n : ℕ, P n (fun i : Fin n ↦ u i.val) (u n) := by
  classical
  let a₀ : α := Classical.choose (hstep 0 Fin.elim0 fun i ↦ Fin.elim0 i)
  let u : ℕ → α := Nat.strongRec fun n ih ↦
    if h : ∀ i : Fin n,
        P i.val (fun j : Fin i.val ↦ ih j.val (lt_trans j.isLt i.isLt)) (ih i.val i.isLt) then
      Classical.choose (hstep n (fun i : Fin n ↦ ih i.val i.isLt) h)
    else a₀
  refine ⟨u, fun n ↦ Nat.strong_induction_on n fun n ih ↦ ?_⟩
  have hp : ∀ i : Fin n, P i.val (fun j : Fin i.val ↦ u j.val) (u i.val) := fun i ↦ ih i.val i.isLt
  have heq : u n = Classical.choose (hstep n (fun i : Fin n ↦ u i.val) hp) := by
    unfold u; rw [Nat.strongRec_eq]; exact dite_eq_left hp
  rw [heq]; exact Classical.choose_spec (hstep n (fun i : Fin n ↦ u i.val) hp)

private lemma dist_eq_norm_sub {Z : Type*} [NormedAddCommGroup Z] (x y : Z) :
    dist x y = ‖x - y‖ := by
  rw [SeminormedAddGroup.dist_eq, neg_add_eq_sub, norm_sub_rev]

private lemma integrable_norm_lp {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] (g : Lp E 1 μ) : Integrable (fun ω ↦ ‖g ω‖) μ :=
  (memLp_one_iff_integrable.mp (Lp.memLp g)).norm

private lemma lp_one_norm_eq_integral {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] (g : Lp E 1 μ) : ‖g‖ = ∫ ω, ‖g ω‖ ∂μ := by
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable g),
    integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable g)]

private lemma exists_lift_simpleFunc_precomp {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (Y : Submodule ℝ X)
    (s : Lp.simpleFunc (StrongDual ℝ ↥Y) 1 μ) :
    ∃ u : Lp (StrongDual ℝ X) 1 μ,
      ((ContinuousLinearMap.precomp ℝ Y.subtypeL :
        StrongDual ℝ X →L[ℝ] StrongDual ℝ ↥Y).compLpL 1 μ) u = (s : Lp (StrongDual ℝ ↥Y) 1 μ) ∧
      ‖u‖ = ‖(s : Lp (StrongDual ℝ ↥Y) 1 μ)‖ := by
  classical
  let res : StrongDual ℝ X →L[ℝ] StrongDual ℝ ↥Y := ContinuousLinearMap.precomp ℝ Y.subtypeL
  let extY : StrongDual ℝ ↥Y → StrongDual ℝ X := fun yStar ↦
    if hy : yStar = 0 then 0 else Classical.choose (exists_extension_norm_eq Y yStar)
  have hext_eq : ∀ (yStar : StrongDual ℝ ↥Y) (y : ↥Y), extY yStar (y : X) = yStar y :=
    fun yStar y ↦ by
      dsimp [extY]; split_ifs with hy
      · simp [hy]
      · exact (Classical.choose_spec (exists_extension_norm_eq Y yStar)).1 y
  have hext_norm : ∀ yStar : StrongDual ℝ ↥Y, ‖extY yStar‖ = ‖yStar‖ := fun yStar ↦ by
    dsimp [extY]; split_ifs with hy
    · simp [hy]
    · exact (Classical.choose_spec (exists_extension_norm_eq Y yStar)).2
  let s₀ : SimpleFunc Ω (StrongDual ℝ ↥Y) := Lp.simpleFunc.toSimpleFunc s
  let s_lift : SimpleFunc Ω (StrongDual ℝ X) := s₀.map extY
  have hs₀_ae : (s₀ : Ω → StrongDual ℝ ↥Y) =ᵐ[μ] (s : Lp (StrongDual ℝ ↥Y) 1 μ) :=
    Lp.simpleFunc.toSimpleFunc_eq_toFun s
  have h_mem : MemLp (s_lift : Ω → StrongDual ℝ X) 1 μ := by
    rw [memLp_one_iff_integrable]
    refine (integrable_norm_lp (s : Lp (StrongDual ℝ ↥Y) 1 μ)).mono'
      s_lift.stronglyMeasurable.aestronglyMeasurable ?_
    filter_upwards [hs₀_ae] with ω hω
    simp [s_lift, hext_norm, hω]
  let u : Lp (StrongDual ℝ X) 1 μ := h_mem.toLp s_lift
  have hu_ae : (u : Ω → StrongDual ℝ X) =ᵐ[μ] s_lift := MemLp.coeFn_toLp _
  refine ⟨u, Lp.ext ?_, ?_⟩
  · filter_upwards [ContinuousLinearMap.coeFn_compLpL res u, hu_ae, hs₀_ae] with ω h1 h2 h3
    rw [h1, h2, ← h3]; ext y; simp [res, s_lift, hext_eq]
  · rw [lp_one_norm_eq_integral, lp_one_norm_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hu_ae, hs₀_ae] with ω h1 h2
    simp [h1, h2, s_lift, hext_norm]

private lemma surjective_of_dense_approx_lift {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (R : E₁ →L[ℝ] E₂)
    (hex_ap : ∀ (target : E₂) (r : ℝ), 0 < r →
      ∃ u : E₁, ‖target - R u‖ ≤ r ∧ ‖u‖ ≤ ‖target‖ + r) :
    Function.Surjective R := by
  intro h
  obtain ⟨u_seq, hu_spec⟩ := exists_nat_strongRec_seq
    (fun (n : ℕ) (prev : Fin n → E₁) (cur : E₁) ↦
      ‖(h - ∑ i : Fin n, R (prev i)) - R cur‖ ≤ (2⁻¹ : ℝ) ^ (n + 1) ∧
      ‖cur‖ ≤ ‖h - ∑ i : Fin n, R (prev i)‖ + (2⁻¹ : ℝ) ^ (n + 1))
    fun n prev _ ↦ hex_ap (h - ∑ i : Fin n, R (prev i)) ((2⁻¹ : ℝ) ^ (n + 1)) (by positivity)
  have hu_tail : ∀ n, ‖h - ∑ i ∈ Finset.range n, R (u_seq i)‖ ≤
      if n = 0 then ‖h‖ else (2⁻¹ : ℝ) ^ n := fun n ↦ by
    cases n with
    | zero => simp
    | succ m =>
      have h_eq : ∑ i ∈ Finset.range (m + 1), R (u_seq i) =
          (∑ i : Fin m, R (u_seq i.val)) + R (u_seq m) := by
        rw [Finset.sum_range_succ, Finset.sum_range]
      have h1 := (hu_spec m).1
      rw [h_eq, ← sub_sub]
      simpa using h1
  have hu_norm_le : ∀ n, ‖u_seq n‖ ≤
      (if n = 0 then ‖h‖ else (2⁻¹ : ℝ) ^ n) + (2⁻¹ : ℝ) ^ (n + 1) := fun n ↦ by
    have h1 := (hu_spec n).2
    dsimp only at h1
    rw [← Finset.sum_range (fun i ↦ R (u_seq i))] at h1
    exact h1.trans (add_le_add (hu_tail n) le_rfl)
  have h_summ_norm : Summable (fun n ↦ ‖u_seq n‖) := by
    have h_geom : Summable (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n + (2⁻¹ : ℝ) ^ (n + 1)) :=
      (summable_geometric_of_lt_one (by positivity) (by norm_num)).add
        ((summable_geometric_of_lt_one (by positivity) (by norm_num)).comp_injective
          (add_left_injective 1))
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (h_geom.comp_injective (add_left_injective 1))
    simpa using hu_norm_le (n + 1)
  have h_summ : Summable u_seq := h_summ_norm.of_norm
  refine ⟨∑' n, u_seq n, ?_⟩
  have hR_lim : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, R (u_seq n)) atTop
      (𝓝 (R (∑' n, u_seq n))) := by
    have h_sum_eq : ∀ N, ∑ n ∈ Finset.range N, R (u_seq n) = R (∑ n ∈ Finset.range N, u_seq n) :=
      fun N ↦ (map_sum R _ _).symm
    simp_rw [h_sum_eq]
    exact (R.continuous.tendsto _).comp h_summ.hasSum.tendsto_sum_nat
  have hh_lim : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, R (u_seq n)) atTop (𝓝 h) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine (tendsto_add_atTop_iff_nat 1).mp ?_
    have h_zero : Tendsto (fun N ↦ (2⁻¹ : ℝ) ^ (N + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_zero
      (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
    rw [norm_sub_rev]
    have h1 := hu_tail (N + 1)
    rw [ite_eq_right (Nat.succ_ne_zero N)] at h1
    exact h1
  exact tendsto_nhds_unique hR_lim hh_lim

private lemma surjective_precomp_compLpL_one {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (Y : Submodule ℝ X) :
    Function.Surjective ((ContinuousLinearMap.precomp ℝ Y.subtypeL :
      StrongDual ℝ X →L[ℝ] StrongDual ℝ ↥Y).compLpL 1 μ) := by
  let R : Lp (StrongDual ℝ X) 1 μ →L[ℝ] Lp (StrongDual ℝ ↥Y) 1 μ :=
    (ContinuousLinearMap.precomp ℝ Y.subtypeL :
      StrongDual ℝ X →L[ℝ] StrongDual ℝ ↥Y).compLpL 1 μ
  refine surjective_of_dense_approx_lift R fun target r hr ↦ ?_
  obtain ⟨s, hs⟩ :=
    Metric.denseRange_iff.mp (Lp.simpleFunc.denseRange ENNReal.one_ne_top) target r hr
  obtain ⟨u, hRu, hu_norm⟩ := exists_lift_simpleFunc_precomp Y s
  rw [dist_eq_norm_sub] at hs
  refine ⟨u, hRu ▸ hs.le, ?_⟩
  have h_tri : ‖(s : Lp (StrongDual ℝ ↥Y) 1 μ)‖ ≤
      ‖target‖ + ‖target - (s : Lp (StrongDual ℝ ↥Y) 1 μ)‖ := by
    simpa only [add_sub_cancel, norm_sub_rev] using
      norm_add_le target ((s : Lp (StrongDual ℝ ↥Y) 1 μ) - target)
  linarith

end Helpers

/-! ### 1. Weak-$*$ Closedness of $L^\infty(\mu; Y)$ in $L^1(\mu; X^*)^*$ -/

section WeakStarClosedSubmodule

/-- Canonical evaluation pairing embedding `Lp Y ⊤ μ` into `StrongDual ℝ (Lp (StrongDual ℝ X) 1 μ)`
for a submodule `Y : Submodule ℝ X`, sending `g` to `f ↦ ∫ ω, f ω (g ω : X) ∂μ`. -/
def toBochnerDual {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (Y : Submodule ℝ X) :
    Lp Y ⊤ μ →L[ℝ] StrongDual ℝ (Lp (StrongDual ℝ X) 1 μ) :=
  bochnerDualPairing
    ((ContinuousLinearMap.apply ℝ ℝ : X →L[ℝ] StrongDual ℝ X →L[ℝ] ℝ).comp Y.subtypeL)

/-- Evaluation formula for `toBochnerDual`. -/
@[simp]
theorem toBochnerDual_apply {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (Y : Submodule ℝ X)
    (g : Lp Y ⊤ μ) (f : Lp (StrongDual ℝ X) 1 μ) :
    toBochnerDual Y g f = ∫ ω, f ω (g ω : X) ∂μ := by
  rw [toBochnerDual, bochnerDualPairing_apply]; rfl

/-- The evaluation operator `toBochnerDual Y` has operator norm at most `1`. -/
theorem norm_toBochnerDual_le {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (Y : Submodule ℝ X) :
    ‖toBochnerDual (μ := μ) Y‖ ≤ 1 := by
  refine (norm_bochnerDualPairing_le _).trans ?_
  have happ : ‖(ContinuousLinearMap.apply ℝ ℝ : X →L[ℝ] StrongDual ℝ X →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦
        (f.le_opNorm x).trans_eq (by ring)
  calc ‖(ContinuousLinearMap.apply ℝ ℝ : X →L[ℝ] StrongDual ℝ X →L[ℝ] ℝ).comp Y.subtypeL‖
    _ ≤ ‖(ContinuousLinearMap.apply ℝ ℝ : X →L[ℝ] StrongDual ℝ X →L[ℝ] ℝ)‖ * ‖Y.subtypeL‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * 1 := mul_le_mul happ (Submodule.norm_subtypeL_le Y) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- When `Y : Submodule ℝ X` is reflexive, the range of `toBochnerDual Y` coincides with the
range of the dual transpose of the restriction map
`Lp (StrongDual ℝ X) 1 μ →L[ℝ] Lp (StrongDual ℝ Y) 1 μ`. -/
theorem range_toBochnerDual_eq_range_precomp {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup X] [NormedSpace ℝ X] (Y : Submodule ℝ X)
    (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ ↥Y)) :
    Set.range (toBochnerDual (μ := μ) Y) =
      Set.range (ContinuousLinearMap.precomp ℝ ((ContinuousLinearMap.precomp ℝ Y.subtypeL :
        StrongDual ℝ X →L[ℝ] StrongDual ℝ ↥Y).compLpL 1 μ) :
        StrongDual ℝ (Lp (StrongDual ℝ ↥Y) 1 μ) →L[ℝ]
          StrongDual ℝ (Lp (StrongDual ℝ X) 1 μ)) := by
  have : CompleteSpace ↥Y := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hY
  let res : StrongDual ℝ X →L[ℝ] StrongDual ℝ ↥Y := ContinuousLinearMap.precomp ℝ Y.subtypeL
  let R : Lp (StrongDual ℝ X) 1 μ →L[ℝ] Lp (StrongDual ℝ ↥Y) 1 μ := res.compLpL 1 μ
  ext Φ; constructor
  · rintro ⟨g, rfl⟩
    let G : Lp (StrongDual ℝ (StrongDual ℝ ↥Y)) ⊤ μ :=
      (NormedSpace.inclusionInDoubleDualLi ℝ (E := ↥Y)).toContinuousLinearMap.compLpL ⊤ μ g
    let Ψ : StrongDual ℝ (Lp (StrongDual ℝ ↥Y) 1 μ) :=
      bochnerDualPairing (ContinuousLinearMap.id ℝ (StrongDual ℝ (StrongDual ℝ ↥Y))) G
    refine ⟨Ψ, ?_⟩
    ext f
    simp only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, Ψ, bochnerDualPairing_apply,
      ContinuousLinearMap.id_apply, toBochnerDual_apply]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousLinearMap.coeFn_compLpL
        (NormedSpace.inclusionInDoubleDualLi ℝ (E := ↥Y)).toContinuousLinearMap g,
      ContinuousLinearMap.coeFn_compLpL res f] with ω hGω hRfω
    rw [hGω, hRfω]; rfl
  · rintro ⟨Ψ, rfl⟩
    have hYStar : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ ↥Y)) :=
      TauCeti.surjective_inclusionInDoubleDual_strongDual hY
    obtain ⟨G, hG⟩ := exists_bochnerDual_eq_of_isReflexive hYStar Ψ
    let e : ↥Y ≃ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ ↥Y) :=
      LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi ℝ (E := ↥Y)) hY
    let g : Lp ↥Y ⊤ μ := e.symm.toContinuousLinearEquiv.toContinuousLinearMap.compLpL ⊤ μ G
    refine ⟨g, ?_⟩
    ext f
    simp only [toBochnerDual_apply, ContinuousLinearMap.precomp_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply]
    rw [hG (R f)]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousLinearMap.coeFn_compLpL
        e.symm.toContinuousLinearEquiv.toContinuousLinearMap G,
      ContinuousLinearMap.coeFn_compLpL res f] with ω hgω hRfω
    rw [hgω, hRfω]
    have he_id : (NormedSpace.inclusionInDoubleDualLi ℝ (E := ↥Y))
        (e.symm.toContinuousLinearEquiv.toContinuousLinearMap (G ω)) = G ω :=
      e.apply_symm_apply (G ω)
    have h1 := congrArg (fun L : StrongDual ℝ (StrongDual ℝ ↥Y) ↦ L ((f ω).comp Y.subtypeL)) he_id
    simpa [NormedSpace.inclusionInDoubleDualLi, res] using h1

/-- **Weak-$*$ closedness of $L^\infty(\mu; Y)$ in $L^1(\mu; X^*)^*$** (Pakhrou 2008,
Proposition 3.1): for a finite measure space `(Ω, Σ, μ)` and a reflexive submodule
`Y : Submodule ℝ X`, the image of `Lp Y ⊤ μ` under `toBochnerDual Y` is weak-$*$ closed in
`WeakDual ℝ (Lp (StrongDual ℝ X) 1 μ)`. -/
theorem isClosed_weakStar_range_of_isReflexive {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup X] [NormedSpace ℝ X] (Y : Submodule ℝ X)
    (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ ↥Y)) :
    IsClosed (WeakDual.toStrongDual ⁻¹' Set.range (toBochnerDual (μ := μ) Y)) := by
  let res : StrongDual ℝ X →L[ℝ] StrongDual ℝ ↥Y := ContinuousLinearMap.precomp ℝ Y.subtypeL
  let R : Lp (StrongDual ℝ X) 1 μ →L[ℝ] Lp (StrongDual ℝ ↥Y) 1 μ := res.compLpL 1 μ
  have hR_surj : Function.Surjective R := surjective_precomp_compLpL_one Y
  have hR_open : IsOpenMap R := R.isOpenMap hR_surj
  have h_ann : Set.range (ContinuousLinearMap.precomp ℝ R :
      StrongDual ℝ (Lp (StrongDual ℝ ↥Y) 1 μ) →L[ℝ]
        StrongDual ℝ (Lp (StrongDual ℝ X) 1 μ)) =
      {Φ : StrongDual ℝ (Lp (StrongDual ℝ X) 1 μ) | ∀ f, R f = 0 → Φ f = 0} := by
    ext Φ; constructor
    · rintro ⟨Ψ, rfl⟩ f hf
      simp [hf]
    · intro hker
      let Ψ₀ : Lp (StrongDual ℝ ↥Y) 1 μ →ₗ[ℝ] ℝ :=
        { toFun := fun y ↦ Φ (hR_surj y).choose
          map_add' := fun y₁ y₂ ↦ by
            have h1 := hker ((hR_surj (y₁ + y₂)).choose -
              ((hR_surj y₁).choose + (hR_surj y₂).choose)) (by
              rw [map_sub, map_add, (hR_surj (y₁ + y₂)).choose_spec,
                (hR_surj y₁).choose_spec, (hR_surj y₂).choose_spec, sub_self])
            rwa [map_sub, map_add, sub_eq_zero] at h1
          map_smul' := fun c y ↦ by
            rw [RingHom.id_apply]
            have h1 := hker ((hR_surj (c • y)).choose - c • (hR_surj y).choose) (by
              rw [map_sub, map_smul, (hR_surj (c • y)).choose_spec,
                (hR_surj y).choose_spec, sub_self])
            rwa [map_sub, map_smul, sub_eq_zero] at h1 }
      have hΨ₀_apply : ∀ f : Lp (StrongDual ℝ X) 1 μ, Ψ₀ (R f) = Φ f := fun f ↦ by
        have h1 := hker ((hR_surj (R f)).choose - f) (by
          rw [map_sub, (hR_surj (R f)).choose_spec, sub_self])
        rwa [map_sub, sub_eq_zero] at h1
      have h_open_nhds : R '' Metric.ball (0 : Lp (StrongDual ℝ X) 1 μ) 1 ∈
          𝓝 (0 : Lp (StrongDual ℝ ↥Y) 1 μ) :=
        (hR_open _ Metric.isOpen_ball).mem_nhds ⟨0, Metric.mem_ball_self zero_lt_one, map_zero R⟩
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp h_open_nhds
      let C : ℝ := (‖Φ‖ + 1) / (r / 2)
      let Ψ : StrongDual ℝ (Lp (StrongDual ℝ ↥Y) 1 μ) :=
        LinearMap.mkContinuous Ψ₀ C fun y ↦ by
          rw [Real.norm_eq_abs]
          by_cases hy0 : y = 0
          · simp [hy0]
          · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
            let s : ℝ := (r / 2) / ‖y‖
            have hs_pos : 0 < s := div_pos (half_pos hr_pos) hy_pos
            have hy_scaled : s • y ∈ Metric.ball (0 : Lp (StrongDual ℝ ↥Y) 1 μ) r := by
              rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs_pos.le]
              dsimp [s]; rw [div_mul_cancel₀ _ hy_pos.ne']; exact half_lt_self hr_pos
            obtain ⟨f, hf_ball, hf_eq⟩ := hr_sub hy_scaled
            have hf_norm : ‖f‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hf_ball
            have hs_val : s * |Ψ₀ y| ≤ ‖Φ‖ + 1 := by
              have h1 : s * |Ψ₀ y| = |Ψ₀ (R f)| := by
                rw [hf_eq, map_smul, smul_eq_mul, abs_mul, abs_of_pos hs_pos]
              rw [h1, hΨ₀_apply]
              calc |Φ f| ≤ ‖Φ‖ * ‖f‖ := Φ.le_opNorm f
                _ ≤ (‖Φ‖ + 1) * 1 :=
                    mul_le_mul (by linarith) hf_norm.le (norm_nonneg f) (by positivity)
                _ = ‖Φ‖ + 1 := mul_one _
            rw [← mul_le_mul_iff_of_pos_left hs_pos]
            calc s * |Ψ₀ y| ≤ ‖Φ‖ + 1 := hs_val
              _ = s * (C * ‖y‖) := by
                  dsimp [s, C]; field_simp [hy_pos.ne', (half_pos hr_pos).ne']
      refine ⟨Ψ, ?_⟩
      ext f; exact hΨ₀_apply f
  rw [range_toBochnerDual_eq_range_precomp Y hY, h_ann]
  have h_set_eq : (WeakDual.toStrongDual ⁻¹'
      {Φ : StrongDual ℝ (Lp (StrongDual ℝ X) 1 μ) | ∀ f, R f = 0 → Φ f = 0}) =
      ⋂ (f : Lp (StrongDual ℝ X) 1 μ) (_ : R f = 0),
        {φ : WeakDual ℝ (Lp (StrongDual ℝ X) 1 μ) | φ f = 0} := by
    ext φ; simp
  rw [h_set_eq]
  exact isClosed_iInter fun f ↦ isClosed_iInter fun _ ↦
    isClosed_eq (WeakDual.continuous_eval continuous_id f) continuous_const

end WeakStarClosedSubmodule

end MeasureTheory.Lp

end
