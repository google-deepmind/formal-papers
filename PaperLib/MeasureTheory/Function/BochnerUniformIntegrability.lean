module

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.UniformIntegrable

import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian

/-!
# Necessity of Boundedness and Uniform Integrability in Bochner $L^1$

This module establishes the necessity direction of Dunford's relative weak compactness theorem
for Bochner $L^1(\mu; E)$ on a measure space $(\Omega, \Sigma, \mu)$ and a real normed
space $E$ (Diestel–Uhl, *Vector Measures*, Theorem IV.2.1):

* **Boundedness and uniform integrability of relatively weakly compact sets
  (`MeasureTheory.Lp.isBounded_and_uniformIntegrable_of_isCompact_closure_toWeakSpace`)**:
  Every subset $K \subseteq L^1(\mu; E)$ whose weak closure in `WeakSpace ℝ (Lp E 1 μ)` is
  compact is norm-bounded in $L^1(\mu; E)$, and the family of function representatives
  $\{f \in K\}$ is uniformly integrable with respect to $\mu$. The proof combines the
  Eberlein–Šmulian theorem with a Rosenthal sliding-hump construction producing a continuous
  linear functional on $L^1(\mu; E)$ that separates a weakly null subsequence from zero.

## Main declarations

* `MeasureTheory.Lp.isBounded_and_uniformIntegrable_of_isCompact_closure_toWeakSpace`

## References

* Syamantak Das, Tanmoy Paul, *A study on various generalizations of Generalized centers
  $\bm{(GC)}$ in Banach spaces*, arXiv:2311.15818 (2023) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter Function Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory.Lp

section WeakCompactToUI

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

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

private lemma tendsto_dual_of_tendsto_toWeakSpace {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {u : ℕ → Z} {z : Z}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ Z (u n)) atTop (𝓝 (toWeakSpace ℝ Z z)))
    (Λ : StrongDual ℝ Z) :
    Tendsto (fun n ↦ Λ (u n)) atTop (𝓝 (Λ z)) :=
  ((WeakDual.continuous_eval (NormedSpace.inclusionInDoubleDualWeak ℝ Z).continuous Λ).tendsto
    (toWeakSpace ℝ Z z)).comp hu

private lemma tendsto_dual_zero_of_tendsto_toWeakSpace_zero {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {u : ℕ → Z}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ Z (u n)) atTop (𝓝 0))
    (Λ : StrongDual ℝ Z) :
    Tendsto (fun n ↦ Λ (u n)) atTop (𝓝 0) := by
  have h1 := tendsto_dual_of_tendsto_toWeakSpace ((map_zero (toWeakSpace ℝ Z)).symm ▸ hu) Λ
  rwa [map_zero] at h1

omit [NormedSpace ℝ E] in
private lemma integrable_norm_lp (g : Lp E 1 μ) : Integrable (fun ω ↦ ‖g ω‖) μ :=
  (memLp_one_iff_integrable.mp (Lp.memLp g)).norm

omit [NormedSpace ℝ E] in
private lemma lp_one_norm_eq_integral (g : Lp E 1 μ) : ‖g‖ = ∫ ω, ‖g ω‖ ∂μ := by
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable g),
    integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable g)]

omit [NormedSpace ℝ E] in
private lemma lp_one_eLpNorm_restrict_eq (g : Lp E 1 μ) (A : Set Ω) :
    eLpNorm (g : Ω → E) 1 (μ.restrict A) = ENNReal.ofReal (∫ ω in A, ‖g ω‖ ∂μ) := by
  have h_lt : eLpNorm (g : Ω → E) 1 (μ.restrict A) < ∞ :=
    (Lp.memLp g).eLpNorm_lt_top.trans_le'
      (eLpNorm_mono_measure _ (Measure.restrict_le_self (s := A)))
  rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable g).restrict] at h_lt ⊢
  rw [integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable g).restrict,
    ENNReal.ofReal_toReal h_lt.ne]

private lemma aestronglyMeasurable_dual_apply {φ : Ω → StrongDual ℝ E}
    (hφ : AEStronglyMeasurable φ μ) {g : Ω → E} (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun ω ↦ φ ω (g ω)) μ :=
  (ContinuousLinearMap.apply ℝ ℝ).flip.isBoundedBilinearMap.continuous.comp_aestronglyMeasurable
    (hφ.prodMk hg)

private lemma integrable_dual_apply_of_bound {φ : Ω → StrongDual ℝ E}
    (hφ : AEStronglyMeasurable φ μ) {C : ℝ} (hφ_norm : ∀ᵐ ω ∂μ, ‖φ ω‖ ≤ C)
    (g : Lp E 1 μ) :
    Integrable (fun ω ↦ φ ω (g ω)) μ := by
  refine ((integrable_norm_lp g).const_mul C).mono'
    (aestronglyMeasurable_dual_apply hφ (Lp.aestronglyMeasurable g)) ?_
  filter_upwards [hφ_norm] with ω hω
  exact ((φ ω).le_opNorm (g ω)).trans (mul_le_mul_of_nonneg_right hω (norm_nonneg _))

private def dualIntegralFunctional {φ : Ω → StrongDual ℝ E}
    (hφ : AEStronglyMeasurable φ μ) {C : ℝ} (_hC : 0 ≤ C)
    (hφ_norm : ∀ᵐ ω ∂μ, ‖φ ω‖ ≤ C) : StrongDual ℝ (Lp E 1 μ) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ∫ ω, φ ω (g ω) ∂μ
      map_add' := fun f g ↦ by
        have h_ae : (fun ω ↦ φ ω ((f + g) ω)) =ᵐ[μ] fun ω ↦ φ ω (f ω) + φ ω (g ω) := by
          filter_upwards [Lp.coeFn_add f g] with ω hω; rw [hω, Pi.add_apply, map_add]
        rw [integral_congr_ae h_ae,
          integral_add (integrable_dual_apply_of_bound hφ hφ_norm f)
            (integrable_dual_apply_of_bound hφ hφ_norm g)]
      map_smul' := fun c f ↦ by
        have h_ae : (fun ω ↦ φ ω ((c • f) ω)) =ᵐ[μ] fun ω ↦ c • φ ω (f ω) := by
          filter_upwards [Lp.coeFn_smul c f] with ω hω; rw [hω, Pi.smul_apply, map_smul]
        rw [integral_congr_ae h_ae, integral_smul, RingHom.id_apply] }
    C fun g ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Real.norm_eq_abs, lp_one_norm_eq_integral, ← integral_const_mul]
      refine abs_integral_le_integral_abs.trans
        (integral_mono_ae (integrable_dual_apply_of_bound hφ hφ_norm g).norm
          ((integrable_norm_lp g).const_mul C) ?_)
      filter_upwards [hφ_norm] with ω hω
      exact ((φ ω).le_opNorm (g ω)).trans (mul_le_mul_of_nonneg_right hω (norm_nonneg _))

private lemma dualIntegralFunctional_apply {φ : Ω → StrongDual ℝ E}
    (hφ : AEStronglyMeasurable φ μ) {C : ℝ} (hC : 0 ≤ C)
    (hφ_norm : ∀ᵐ ω ∂μ, ‖φ ω‖ ≤ C) (g : Lp E 1 μ) :
    dualIntegralFunctional hφ hC hφ_norm g = ∫ ω, φ ω (g ω) ∂μ := by
  rw [dualIntegralFunctional, LinearMap.mkContinuous_apply]; rfl

private lemma integral_restrict_simpleFunc_dual (ψ : SimpleFunc Ω (StrongDual ℝ E))
    {A : Set Ω} (hA : MeasurableSet A) (g : Lp E 1 μ) :
    ∫ ω, (ψ.restrict A) ω (g ω) ∂μ = ∫ ω in A, ψ ω (g ω) ∂μ := by
  rw [← integral_indicator hA]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  simp only [SimpleFunc.restrict_apply _ hA, Set.indicator]
  split_ifs <;> simp

private def dualNormingVector (v : E) : StrongDual ℝ E :=
  if hv : ‖v‖ = 0 then 0 else Classical.choose (exists_dual_vector ℝ v hv)

private lemma norm_dualNormingVector_le (v : E) : ‖dualNormingVector v‖ ≤ 1 := by
  unfold dualNormingVector; split_ifs with hv
  · simp
  · exact (Classical.choose_spec (exists_dual_vector ℝ v hv)).1.le

private lemma dualNormingVector_apply (v : E) : dualNormingVector v v = ‖v‖ := by
  unfold dualNormingVector; split_ifs with hv
  · simp [hv]
  · exact (Classical.choose_spec (exists_dual_vector ℝ v hv)).2

private lemma exists_simpleFunc_dual_setIntegral_gt
    (g : Lp E 1 μ) {A : Set Ω} (hA : MeasurableSet A) {r : ℝ}
    (hr : r < ∫ ω in A, ‖g ω‖ ∂μ) :
    ∃ φ : SimpleFunc Ω (StrongDual ℝ E),
      (∀ ω, ω ∉ A → φ ω = 0) ∧ (∀ ω, ‖φ ω‖ ≤ 1) ∧ r < ∫ ω, φ ω (g ω) ∂μ := by
  let δ : ℝ := (∫ ω in A, ‖g ω‖ ∂μ - r) / 2
  have hδ_pos : 0 < δ := half_pos (sub_pos.mpr hr)
  obtain ⟨s, hs_dist⟩ :=
    Metric.denseRange_iff.mp (Lp.simpleFunc.denseRange ENNReal.one_ne_top) g δ hδ_pos
  let s₀ : SimpleFunc Ω E := Lp.simpleFunc.toSimpleFunc s
  have hs₀_ae : (s₀ : Ω → E) =ᵐ[μ] (s : Lp E 1 μ) := Lp.simpleFunc.toSimpleFunc_eq_toFun s
  have hs₀_int : Integrable (fun ω ↦ ‖s₀ ω‖) μ :=
    (integrable_norm_lp (s : Lp E 1 μ)).congr (hs₀_ae.symm.mono fun _ h ↦ by simp [h])
  have hdiff_int : Integrable (fun ω ↦ ‖g ω - s₀ ω‖) μ :=
    (integrable_norm_lp (g - (s : Lp E 1 μ))).congr
      ((Lp.coeFn_sub g (s : Lp E 1 μ)).mp
        (hs₀_ae.mono fun _ hs hsub ↦ by dsimp only; rw [hsub, hs]; rfl))
  have hdiff_lt : ∫ ω in A, ‖g ω - s₀ ω‖ ∂μ < δ := by
    have h2 : ∫ ω, ‖g ω - s₀ ω‖ ∂μ = ‖g - (s : Lp E 1 μ)‖ := by
      rw [lp_one_norm_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub g (s : Lp E 1 μ), hs₀_ae] with ω hsub hs
      rw [hsub, hs, Pi.sub_apply]
    rw [SeminormedAddGroup.dist_eq, neg_add_eq_sub, norm_sub_rev] at hs_dist
    exact (setIntegral_le_integral hdiff_int (Eventually.of_forall fun _ ↦ norm_nonneg _)).trans_lt
      (h2 ▸ hs_dist)
  let ψ : SimpleFunc Ω (StrongDual ℝ E) := s₀.map dualNormingVector
  let φ : SimpleFunc Ω (StrongDual ℝ E) := ψ.restrict A
  have hφ_norm : ∀ ω, ‖φ ω‖ ≤ 1 := fun ω ↦ by
    simp only [φ, ψ, SimpleFunc.restrict_apply _ hA, SimpleFunc.map_apply, Set.indicator]
    split_ifs
    · exact norm_dualNormingVector_le _
    · simp
  refine ⟨φ, fun ω hω ↦ by simp [φ, SimpleFunc.restrict_apply _ hA, hω], hφ_norm, ?_⟩
  rw [integral_restrict_simpleFunc_dual ψ hA g]
  have h_int_pair : Integrable (fun ω ↦ ψ ω (g ω)) (μ.restrict A) :=
    (integrable_dual_apply_of_bound ψ.stronglyMeasurable.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ norm_dualNormingVector_le (s₀ ω)) g).integrableOn
  have h_norm_s₀ : ∫ ω in A, ‖g ω‖ ∂μ ≤ ∫ ω in A, ‖s₀ ω‖ ∂μ + ∫ ω in A, ‖g ω - s₀ ω‖ ∂μ := by
    rw [← integral_add hs₀_int.integrableOn hdiff_int.integrableOn]
    refine setIntegral_mono_on (integrable_norm_lp g).integrableOn
      (hs₀_int.add hdiff_int).integrableOn hA fun ω _ ↦ ?_
    simpa only [add_sub_cancel] using norm_add_le (s₀ ω) (g ω - s₀ ω)
  have h_step : ∫ ω in A, ‖s₀ ω‖ ∂μ ≤
      ∫ ω in A, ψ ω (g ω) ∂μ + ∫ ω in A, ‖g ω - s₀ ω‖ ∂μ := by
    rw [← integral_add h_int_pair hdiff_int.integrableOn]
    refine setIntegral_mono_on hs₀_int.integrableOn
      (h_int_pair.add hdiff_int.integrableOn) hA fun ω _ ↦ ?_
    have h1 : ψ ω (s₀ ω) = ψ ω (g ω) + ψ ω (s₀ ω - g ω) := by rw [← map_add, add_sub_cancel]
    simp only [ψ, SimpleFunc.map_apply, dualNormingVector_apply] at h1
    have h2 : dualNormingVector (s₀ ω) (s₀ ω - g ω) ≤ ‖g ω - s₀ ω‖ :=
      (Real.le_norm_self _).trans (((dualNormingVector (s₀ ω)).le_opNorm _).trans
        ((mul_le_mul_of_nonneg_right (norm_dualNormingVector_le _) (norm_nonneg _)).trans_eq
          (by rw [one_mul, norm_sub_rev])))
    dsimp [ψ]; linarith
  dsimp [δ] at hdiff_lt; linarith

private lemma disjoint_support_summable_and_norm_le
    {A : ℕ → Set Ω} (hA_disj : Pairwise (Disjoint on A))
    (φ : ℕ → SimpleFunc Ω (StrongDual ℝ E))
    (hφ_supp : ∀ n ω, ω ∉ A n → φ n ω = 0)
    (hφ_norm : ∀ n ω, ‖φ n ω‖ ≤ 1) (ω : Ω) :
    Summable (fun n ↦ φ n ω) ∧ ‖∑' n, φ n ω‖ ≤ 1 := by
  classical
  by_cases h : ∃ n, ω ∈ A n
  · obtain ⟨n₀, hn₀⟩ := h
    have huniq : ∀ n, n ≠ n₀ → φ n ω = 0 := fun n hne ↦
      hφ_supp n ω fun hn ↦ Set.disjoint_left.mp (hA_disj hne) hn hn₀
    refine ⟨summable_of_ne_finset_zero (s := {n₀}) fun n hn ↦
      huniq n (by simpa using hn), ?_⟩
    rw [tsum_eq_single n₀ huniq]; exact hφ_norm n₀ ω
  · push Not at h
    have hzero : ∀ n, φ n ω = 0 := fun n ↦ hφ_supp n ω (h n)
    refine ⟨summable_of_ne_finset_zero (s := ∅) fun n _ ↦ hzero n, by simp [hzero]⟩

private lemma geom_tail_sum_le {η : ℝ} (hη : 0 < η) (m : ℕ) :
    Summable (fun j : {j : ℕ // m < j} ↦ (η / 12) * (2⁻¹ : ℝ) ^ j.val) ∧
    ∑' j : {j : ℕ // m < j}, (η / 12) * (2⁻¹ : ℝ) ^ j.val ≤ η / 12 := by
  have hs0 : Summable (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  have hgeom : ∑' n : ℕ, (2⁻¹ : ℝ) ^ n = 2 := by
    rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]; norm_num
  have hgeom1 : ∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1) = 1 := by
    simp_rw [pow_succ', tsum_mul_left, hgeom]; norm_num
  refine ⟨(hs0.mul_left (η / 12)).comp_injective Subtype.val_injective, ?_⟩
  let emb : {j : ℕ // m < j} ↪ ℕ :=
    ⟨fun j ↦ j.val - 1, fun j₁ j₂ h ↦ Subtype.ext <| by
      have := j₁.property; have := j₂.property; dsimp at h; omega⟩
  have h_eq : ∀ j : {j : ℕ // m < j}, (2⁻¹ : ℝ) ^ j.val = (2⁻¹ : ℝ) ^ (emb j + 1) := fun j ↦ by
    have hj : m < j.val := j.property; congr 1; change j.val = (j.val - 1) + 1; omega
  have hs2 : Summable (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1)) :=
    hs0.comp_injective (add_left_injective 1)
  calc ∑' j : {j : ℕ // m < j}, (η / 12) * (2⁻¹ : ℝ) ^ j.val
    _ = (η / 12) * ∑' j : {j : ℕ // m < j}, (2⁻¹ : ℝ) ^ (emb j + 1) := by
        rw [tsum_mul_left]; congr 1; exact tsum_congr h_eq
    _ ≤ (η / 12) * ∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1) :=
        mul_le_mul_of_nonneg_left
          (Summable.tsum_le_tsum_of_inj emb emb.injective (fun _ _ ↦ by positivity)
            (fun _ ↦ le_rfl) (hs2.comp_injective emb.injective) hs2) (by positivity)
    _ = η / 12 := by rw [hgeom1, mul_one]

omit [NormedSpace ℝ E] in
private lemma exists_setIntegral_norm_lt_of_lp (h : Lp E 1 μ) {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ S : Set Ω, MeasurableSet S → μ S ≤ δ →
      ∫ ω in S, ‖h ω‖ ∂μ < r := by
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    (Lp.memLp h).eLpNorm_indicator_le le_rfl ENNReal.one_ne_top
      (ENNReal.ofReal_pos.mpr (half_pos hr))
  refine ⟨δ, hδ_pos, fun S hS hμS ↦ ?_⟩
  have h1 := hδ S hS.nullMeasurableSet hμS
  rw [eLpNorm_one_eq_lintegral_eNorm ((Lp.aestronglyMeasurable h).indicator hS)] at h1
  have h2 : ∫ ω, ‖S.indicator (h : Ω → E) ω‖ ∂μ ≤ r / 2 := by
    rw [integral_norm_eq_lintegral_eNorm ((Lp.aestronglyMeasurable h).indicator hS)]
    have h_ne : (∫⁻ ω, ‖S.indicator (h : Ω → E) ω‖ₑ ∂μ) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
    exact (ENNReal.ofReal_le_ofReal_iff (half_pos hr).le).mp
      ((ENNReal.ofReal_toReal h_ne).symm ▸ h1)
  have h_eq : ∫ ω, ‖S.indicator (h : Ω → E) ω‖ ∂μ = ∫ ω in S, ‖h ω‖ ∂μ := by
    rw [← integral_indicator hS]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ S <;> simp [hω])
  linarith

private abbrev SlidingHumpCand (g : ℕ → Lp E 1 μ) (E_seq : ℕ → Set Ω) (η : ℝ) : Type _ :=
  Σ k : ℕ, {φ : SimpleFunc Ω (StrongDual ℝ E) //
    (∀ ω, ω ∉ E_seq k → φ ω = 0) ∧ (∀ ω, ‖φ ω‖ ≤ 1) ∧
    5 * η / 6 < ∫ ω, φ ω (g k ω) ∂μ}

private lemma not_unifIntegrable_of_tendsto_weak_zero_and_setIntegral_gt
    {g : ℕ → Lp E 1 μ}
    (hg_weak : Tendsto (fun k ↦ toWeakSpace ℝ (Lp E 1 μ) (g k)) atTop (𝓝 0))
    {E_seq : ℕ → Set Ω} (hE_meas : ∀ k, MeasurableSet (E_seq k))
    (hE_tendsto : Tendsto (fun k ↦ μ (E_seq k)) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) (hgt : ∀ k, η < ∫ ω in E_seq k, ‖g k ω‖ ∂μ) : False := by
  have h_eval_sf : ∀ (ψ : SimpleFunc Ω (StrongDual ℝ E)) (hψ_norm : ∀ ω, ‖ψ ω‖ ≤ 1),
      Tendsto (fun k ↦ ∫ ω, ψ ω (g k ω) ∂μ) atTop (𝓝 0) := fun ψ hψ_norm ↦ by
    let Λ : StrongDual ℝ (Lp E 1 μ) :=
      dualIntegralFunctional (μ := μ) ψ.stronglyMeasurable.aestronglyMeasurable zero_le_one
        (Eventually.of_forall hψ_norm)
    simpa [Λ, dualIntegralFunctional_apply] using
      tendsto_dual_zero_of_tendsto_toWeakSpace_zero hg_weak Λ
  obtain ⟨seq, hseq_spec⟩ := exists_nat_strongRec_seq
    (fun (m : ℕ) (prev : Fin m → SlidingHumpCand g E_seq η) (cur : SlidingHumpCand g E_seq η) ↦
      (∀ i : Fin m, (prev i).1 < cur.1) ∧
      (∀ i : Fin m, ∫ ω in E_seq cur.1, ‖g (prev i).1 ω‖ ∂μ < η / (12 * (2 : ℝ) ^ m)) ∧
      (∀ i : Fin m, |∫ ω, (prev i).2.val ω (g cur.1 ω) ∂μ| < η / (12 * (2 : ℝ) ^ m)))
    fun m prev _ ↦ by
      have hr_pos : 0 < η / (12 * (2 : ℝ) ^ m) := div_pos hη (by positivity)
      have h1 : ∀ᶠ k in atTop, ∀ i : Fin m, (prev i).1 < k :=
        eventually_all.mpr fun i ↦ eventually_gt_atTop (prev i).1
      have h2 : ∀ᶠ k in atTop, ∀ i : Fin m,
          ∫ ω in E_seq k, ‖g (prev i).1 ω‖ ∂μ < η / (12 * (2 : ℝ) ^ m) :=
        eventually_all.mpr fun i ↦ by
          obtain ⟨δ, hδ_pos, hδ⟩ := exists_setIntegral_norm_lt_of_lp (g (prev i).1) hr_pos
          exact (hE_tendsto.eventually (ge_mem_nhds hδ_pos)).mono fun k hk ↦
            hδ (E_seq k) (hE_meas k) hk
      have h3 : ∀ᶠ k in atTop, ∀ i : Fin m,
          |∫ ω, (prev i).2.val ω (g k ω) ∂μ| < η / (12 * (2 : ℝ) ^ m) :=
        eventually_all.mpr fun i ↦ by
          obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
            (h_eval_sf (prev i).2.val (prev i).2.property.2.1) _ hr_pos
          exact eventually_atTop.mpr ⟨N, fun k hk ↦ by simpa [Real.dist_eq] using hN k hk⟩
      obtain ⟨k, hk1, hk2, hk3⟩ := (h1.and (h2.and h3)).exists
      obtain ⟨φ, hφs, hφn, hφg⟩ :=
        exists_simpleFunc_dual_setIntegral_gt (g k) (hE_meas k)
          (r := 5 * η / 6) (by linarith [hgt k])
      exact ⟨⟨k, ⟨φ, hφs, hφn, hφg⟩⟩, hk1, hk2, hk3⟩
  let k : ℕ → ℕ := fun m ↦ (seq m).1
  let φ : ℕ → SimpleFunc Ω (StrongDual ℝ E) := fun m ↦ (seq m).2.val
  have hk_mono : StrictMono k :=
    strictMono_nat_of_lt_succ fun n ↦ (hseq_spec (n + 1)).1 ⟨n, Nat.lt_succ_self n⟩
  let A : ℕ → Set Ω := fun m ↦ E_seq (k m) \ ⋃ j > m, E_seq (k j)
  have hA_meas : ∀ m, MeasurableSet (A m) := fun m ↦
    (hE_meas (k m)).diff (MeasurableSet.biUnion (Set.to_countable _) fun j _ ↦ hE_meas (k j))
  have hA_disj : Pairwise (Disjoint on A) := by
    intro i j hij; rcases lt_or_gt_of_ne hij with hlt | hgt'
    · rw [Function.onFun, Set.disjoint_left]
      exact fun _ hωi hωj ↦ hωi.2 (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hlt, hωj.1⟩⟩)
    · rw [Function.onFun, Set.disjoint_left]
      exact fun _ hωi hωj ↦ hωj.2 (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hgt', hωi.1⟩⟩)
  let φ_res : ℕ → SimpleFunc Ω (StrongDual ℝ E) := fun m ↦ (φ m).restrict (A m)
  have hφ_res_supp : ∀ m ω, ω ∉ A m → φ_res m ω = 0 := fun m ω hω ↦ by
    simp [φ_res, SimpleFunc.restrict_apply _ (hA_meas m), hω]
  have hφ_res_norm : ∀ m ω, ‖φ_res m ω‖ ≤ 1 := fun m ω ↦ by
    simp only [φ_res, SimpleFunc.restrict_apply _ (hA_meas m), Set.indicator]
    split_ifs
    · exact (seq m).2.property.2.1 ω
    · simp
  have h_res_abs_le : ∀ (i : ℕ) (h : Lp E 1 μ),
      |∫ ω, φ_res i ω (h ω) ∂μ| ≤ ∫ ω in E_seq (k i), ‖h ω‖ ∂μ := fun i h ↦ by
    rw [integral_restrict_simpleFunc_dual (φ i) (hA_meas i) h]
    have h_int_pair := integrable_dual_apply_of_bound (φ i).stronglyMeasurable.aestronglyMeasurable
      (Eventually.of_forall ((seq i).2.property.2.1)) h
    calc |∫ ω in A i, φ i ω (h ω) ∂μ|
      _ ≤ ∫ ω in A i, ‖φ i ω (h ω)‖ ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ ω in A i, ‖h ω‖ ∂μ := by
          refine setIntegral_mono_on h_int_pair.norm.integrableOn
            (integrable_norm_lp h).integrableOn (hA_meas i) fun ω _ ↦ ?_
          exact ((φ i ω).le_opNorm _).trans
            ((mul_le_mul_of_nonneg_right ((seq i).2.property.2.1 ω)
              (norm_nonneg _)).trans_eq (one_mul _))
      _ ≤ ∫ ω in E_seq (k i), ‖h ω‖ ∂μ :=
          setIntegral_mono_set (integrable_norm_lp h).integrableOn
            (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun _ hω ↦ hω.1)
  have h_tail_term : ∀ m (j : {j : ℕ // m < j}),
      ∫ ω in E_seq (k j.val), ‖g (k m) ω‖ ∂μ ≤ (η / 12) * (2⁻¹ : ℝ) ^ j.val := fun m j ↦
    ((hseq_spec j.val).2.1 ⟨m, j.property⟩).le.trans_eq (by
      rw [inv_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc])
  have h_tail_bound : ∀ m,
      ∑' j : {j : ℕ // m < j}, ∫ ω in E_seq (k j.val), ‖g (k m) ω‖ ∂μ ≤ η / 12 := fun m ↦
    (Summable.tsum_le_tsum (h_tail_term m)
      (Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (h_tail_term m) (geom_tail_sum_le hη m).1)
      (geom_tail_sum_le hη m).1).trans (geom_tail_sum_le hη m).2
  have h_diag_term : ∀ m, 3 * η / 4 ≤ ∫ ω, φ_res m ω (g (k m) ω) ∂μ := fun m ↦ by
    have h_int_pair := integrable_dual_apply_of_bound (φ m).stronglyMeasurable.aestronglyMeasurable
      (Eventually.of_forall ((seq m).2.property.2.1)) (g (k m))
    have h1 : ∫ ω, φ m ω (g (k m) ω) ∂μ = ∫ ω in E_seq (k m), φ m ω (g (k m) ω) ∂μ := by
      rw [← integral_indicator (hE_meas (k m))]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      by_cases hω : ω ∈ E_seq (k m)
      · simp [hω]
      · simp [φ, hω, (seq m).2.property.1 ω hω]
    have h_diff_eq : ∫ ω, φ m ω (g (k m) ω) ∂μ - ∫ ω, φ_res m ω (g (k m) ω) ∂μ =
        ∫ ω in E_seq (k m) \ A m, φ m ω (g (k m) ω) ∂μ := by
      rw [h1, integral_restrict_simpleFunc_dual (φ m) (hA_meas m) (g (k m)),
        ← setIntegral_sdiff (hA_meas m) h_int_pair.integrableOn (fun _ hω ↦ hω.1)]
    have h_sub : E_seq (k m) \ A m ⊆ ⋃ j : {j : ℕ // m < j}, E_seq (k j.val) := fun ω hω ↦ by
      have hmem : ω ∈ ⋃ j > m, E_seq (k j) := by by_contra hnot; exact hω.2 ⟨hω.1, hnot⟩
      rcases Set.mem_iUnion₂.mp hmem with ⟨j, hjm, hωj⟩
      exact Set.mem_iUnion.mpr ⟨⟨j, hjm⟩, hωj⟩
    have h_iUnion_le : ∫ ω in ⋃ j : {j : ℕ // m < j}, E_seq (k j.val), ‖g (k m) ω‖ ∂μ ≤
        ∑' j : {j : ℕ // m < j}, ∫ ω in E_seq (k j.val), ‖g (k m) ω‖ ∂μ := by
      have h_each : ∀ j : {j : ℕ // m < j},
          ∫⁻ ω in E_seq (k j.val), ‖g (k m) ω‖ₑ ∂μ =
            ENNReal.ofReal (∫ ω in E_seq (k j.val), ‖g (k m) ω‖ ∂μ) := fun j ↦ by
        rw [← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (g (k m))).restrict,
          lp_one_eLpNorm_restrict_eq]
      have h_summ := Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (h_tail_term m) (geom_tail_sum_le hη m).1
      have h_ofReal_le :
          ENNReal.ofReal (∫ ω in ⋃ j : {j : ℕ // m < j}, E_seq (k j.val), ‖g (k m) ω‖ ∂μ) ≤
            ENNReal.ofReal (∑' j : {j : ℕ // m < j}, ∫ ω in E_seq (k j.val), ‖g (k m) ω‖ ∂μ) := by
        rw [← lp_one_eLpNorm_restrict_eq,
          eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (g (k m))).restrict,
          ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) h_summ]
        simp_rw [← h_each]; exact lintegral_iUnion_le _ _
      exact (ENNReal.ofReal_le_ofReal_iff
        (tsum_nonneg fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)).mp h_ofReal_le
    have h_diff_le : |∫ ω, φ m ω (g (k m) ω) ∂μ - ∫ ω, φ_res m ω (g (k m) ω) ∂μ| ≤ η / 12 := by
      rw [h_diff_eq]
      calc |∫ ω in E_seq (k m) \ A m, φ m ω (g (k m) ω) ∂μ|
        _ ≤ ∫ ω in E_seq (k m) \ A m, ‖φ m ω (g (k m) ω)‖ ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ ω in E_seq (k m) \ A m, ‖g (k m) ω‖ ∂μ := by
            refine setIntegral_mono_on h_int_pair.norm.integrableOn
              (integrable_norm_lp (g (k m))).integrableOn
              ((hE_meas (k m)).diff (hA_meas m)) fun ω _ ↦ ?_
            exact ((φ m ω).le_opNorm _).trans
              ((mul_le_mul_of_nonneg_right ((seq m).2.property.2.1 ω) (norm_nonneg _)).trans_eq
                (one_mul _))
        _ ≤ ∫ ω in ⋃ j : {j : ℕ // m < j}, E_seq (k j.val), ‖g (k m) ω‖ ∂μ :=
            setIntegral_mono_set (integrable_norm_lp (g (k m))).integrableOn
              (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall h_sub)
        _ ≤ ∑' j : {j : ℕ // m < j}, ∫ ω in E_seq (k j.val), ‖g (k m) ω‖ ∂μ := h_iUnion_le
        _ ≤ η / 12 := h_tail_bound m
    have h_main := (seq m).2.property.2.2
    linarith [(abs_sub_le_iff.mp h_diff_le).1]
  obtain ⟨m_seq, hm_spec⟩ := exists_nat_strongRec_seq
    (fun (r : ℕ) (prev : Fin r → ℕ) (m : ℕ) ↦
      (∀ s : Fin r, prev s < m) ∧
      (∀ s : Fin r, |∫ ω, φ_res (prev s) ω (g (k m) ω) ∂μ| < η / (12 * (2 : ℝ) ^ r)))
    fun r prev _ ↦ by
      have hr_pos : 0 < η / (12 * (2 : ℝ) ^ r) := div_pos hη (by positivity)
      have h1 : ∀ᶠ m in atTop, ∀ s : Fin r, prev s < m :=
        eventually_all.mpr fun s ↦ eventually_gt_atTop (prev s)
      have h2 : ∀ᶠ m in atTop, ∀ s : Fin r,
          |∫ ω, φ_res (prev s) ω (g (k m) ω) ∂μ| < η / (12 * (2 : ℝ) ^ r) :=
        eventually_all.mpr fun s ↦ by
          obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
            ((h_eval_sf (φ_res (prev s)) (hφ_res_norm (prev s))).comp hk_mono.tendsto_atTop)
            _ hr_pos
          exact eventually_atTop.mpr ⟨N, fun m hm ↦ by simpa [Real.dist_eq] using hN m hm⟩
      obtain ⟨m, hm1, hm2⟩ := (h1.and h2).exists
      exact ⟨m, hm1, hm2⟩
  have hm_mono : StrictMono m_seq :=
    strictMono_nat_of_lt_succ fun r ↦ (hm_spec (r + 1)).1 ⟨r, Nat.lt_succ_self r⟩
  have hA_sub_disj : Pairwise (Disjoint on fun r ↦ A (m_seq r)) := fun r₁ r₂ hne ↦
    hA_disj (hm_mono.injective.ne hne)
  let Φ : Ω → StrongDual ℝ E := fun ω ↦ ∑' r, φ_res (m_seq r) ω
  have hΦ_meas : StronglyMeasurable Φ :=
    stronglyMeasurable_of_tendsto atTop
      (fun N ↦ Finset.stronglyMeasurable_sum _ fun r _ ↦ (φ_res (m_seq r)).stronglyMeasurable)
      (tendsto_pi_nhds.mpr fun ω ↦ by
        simpa only [Finset.sum_apply] using
          (disjoint_support_summable_and_norm_le hA_sub_disj (fun r ↦ φ_res (m_seq r))
            (fun r ω hω ↦ hφ_res_supp (m_seq r) ω hω)
            (fun r ω ↦ hφ_res_norm (m_seq r) ω) ω).1.hasSum.tendsto_sum_nat)
  have hΦ_norm : ∀ ω, ‖Φ ω‖ ≤ 1 := fun ω ↦
    (disjoint_support_summable_and_norm_le hA_sub_disj (fun r ↦ φ_res (m_seq r))
      (fun r ω hω ↦ hφ_res_supp (m_seq r) ω hω)
      (fun r ω ↦ hφ_res_norm (m_seq r) ω) ω).2
  let Λ : StrongDual ℝ (Lp E 1 μ) :=
    dualIntegralFunctional (μ := μ) hΦ_meas.aestronglyMeasurable zero_le_one
      (Eventually.of_forall hΦ_norm)
  have hΛ_tendsto : Tendsto (fun r ↦ Λ (g (k (m_seq r)))) atTop (𝓝 0) :=
    (tendsto_dual_zero_of_tendsto_toWeakSpace_zero hg_weak Λ).comp
      (hk_mono.comp hm_mono).tendsto_atTop
  have hΛ_ge : ∀ r, η / 2 ≤ Λ (g (k (m_seq r))) := fun r ↦ by
    let h := g (k (m_seq r))
    have h_ptwise : ∀ ω, Φ ω (h ω) = ∑' s, φ_res (m_seq s) ω (h ω) := fun ω ↦
      (ContinuousLinearMap.apply ℝ ℝ (h ω)).map_tsum
        (disjoint_support_summable_and_norm_le hA_sub_disj (fun s ↦ φ_res (m_seq s))
          (fun s ω hω ↦ hφ_res_supp (m_seq s) ω hω)
          (fun s ω ↦ hφ_res_norm (m_seq s) ω) ω).1
    have h_meas_s : ∀ s, AEStronglyMeasurable (fun ω ↦ φ_res (m_seq s) ω (h ω)) μ := fun s ↦
      aestronglyMeasurable_dual_apply (φ_res (m_seq s)).stronglyMeasurable.aestronglyMeasurable
        (Lp.aestronglyMeasurable h)
    have h_sum_ne_top : (∑' s, ∫⁻ ω, ‖φ_res (m_seq s) ω (h ω)‖ₑ ∂μ) ≠ ∞ := by
      have h_enorm : ∀ s ω,
          ‖φ_res (m_seq s) ω (h ω)‖ₑ ≤ (A (m_seq s)).indicator (fun ω ↦ ‖h ω‖ₑ) ω := fun s ω ↦ by
        by_cases hω : ω ∈ A (m_seq s)
        · simp only [hω, Set.indicator_of_mem]
          exact ((φ_res (m_seq s) ω).le_opENorm (h ω)).trans
            ((mul_le_mul_left (by
              rw [← ofReal_norm, ← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (hφ_res_norm (m_seq s) ω)) _).trans_eq (one_mul _))
        · simp [hω, hφ_res_supp (m_seq s) ω hω]
      have h_le : ∑' s, ∫⁻ ω, ‖φ_res (m_seq s) ω (h ω)‖ₑ ∂μ ≤ ∫⁻ ω, ‖h ω‖ₑ ∂μ := by
        calc ∑' s, ∫⁻ ω, ‖φ_res (m_seq s) ω (h ω)‖ₑ ∂μ
          _ ≤ ∑' s, ∫⁻ ω, (A (m_seq s)).indicator (fun ω ↦ ‖h ω‖ₑ) ω ∂μ :=
              tsum_le_tsum fun s ↦ lintegral_mono (h_enorm s)
          _ = ∫⁻ ω, ∑' s, (A (m_seq s)).indicator (fun ω ↦ ‖h ω‖ₑ) ω ∂μ :=
              (lintegral_tsum fun s ↦
                ((Lp.memLp h).aestronglyMeasurable.eNorm.indicator (hA_meas (m_seq s)))).symm
          _ ≤ ∫⁻ ω, ‖h ω‖ₑ ∂μ := lintegral_mono fun ω ↦ by
              classical
              by_cases hex : ∃ s, ω ∈ A (m_seq s)
              · obtain ⟨s₀, hs₀⟩ := hex
                rw [tsum_eq_single s₀ (fun s hs ↦ Set.indicator_of_notMem
                    (fun hn ↦ Set.disjoint_left.mp (hA_sub_disj hs) hn hs₀) _),
                  Set.indicator_of_mem hs₀]
              · push Not at hex; simp [hex]
      exact ne_top_of_le_ne_top (by
        rw [← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable h)]
        exact Lp.eLpNorm_ne_top h) h_le
    have hΛ_eq : Λ h = ∑' s, ∫ ω, φ_res (m_seq s) ω (h ω) ∂μ := by
      rw [dualIntegralFunctional_apply]; simp_rw [h_ptwise]
      exact integral_tsum h_meas_s h_sum_ne_top
    let emb : ℕ ↪ {j : ℕ // m_seq r < j} :=
      ⟨fun s ↦ ⟨m_seq (s + (r + 1)), hm_mono (by omega)⟩, fun _ _ h_eq ↦ by
        have := hm_mono.injective (congrArg Subtype.val h_eq); omega⟩
    have h_all := Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (h_tail_term (m_seq r)) (geom_tail_sum_le hη (m_seq r)).1
    have h_tail_s : Summable (fun s : ℕ ↦ ∫ ω, φ_res (m_seq (s + (r + 1))) ω (h ω) ∂μ) :=
      Summable.of_norm_bounded (h_all.comp_injective emb.injective) fun s ↦ by
        rw [Real.norm_eq_abs]; exact h_res_abs_le (m_seq (s + (r + 1))) h
    have h_summable : Summable (fun s ↦ ∫ ω, φ_res (m_seq s) ω (h ω) ∂μ) :=
      (summable_nat_add_iff (r + 1)).mp h_tail_s
    rw [hΛ_eq, ← h_summable.sum_add_tsum_nat_add (r + 1), Finset.sum_range_succ]
    have h_low : -(η / 12) ≤ ∑ s ∈ Finset.range r, ∫ ω, φ_res (m_seq s) ω (h ω) ∂μ := by
      have h_abs_sum : |∑ s ∈ Finset.range r, ∫ ω, φ_res (m_seq s) ω (h ω) ∂μ| ≤ η / 12 := by
        calc |∑ s ∈ Finset.range r, ∫ ω, φ_res (m_seq s) ω (h ω) ∂μ|
          _ ≤ ∑ s ∈ Finset.range r, |∫ ω, φ_res (m_seq s) ω (h ω) ∂μ| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ s ∈ Finset.range r, (η / (12 * (2 : ℝ) ^ r)) :=
              Finset.sum_le_sum fun s hs ↦ ((hm_spec r).2 ⟨s, Finset.mem_range.mp hs⟩).le
          _ = (η / 12) * ((r : ℝ) / (2 : ℝ) ^ r) := by simp; ring
          _ ≤ (η / 12) * 1 := mul_le_mul_of_nonneg_left
              ((div_le_one (by positivity)).mpr
                (by exact_mod_cast (Nat.lt_two_pow_self (n := r)).le))
              (by positivity)
          _ = η / 12 := mul_one _
      exact (abs_le.mp h_abs_sum).1
    have h_high : -(η / 12) ≤ ∑' s : ℕ, ∫ ω, φ_res (m_seq (s + (r + 1))) ω (h ω) ∂μ := by
      have h_norm_le : |∑' s : ℕ, ∫ ω, φ_res (m_seq (s + (r + 1))) ω (h ω) ∂μ| ≤ η / 12 := by
        calc |∑' s : ℕ, ∫ ω, φ_res (m_seq (s + (r + 1))) ω (h ω) ∂μ|
          _ ≤ ∑' s : ℕ, |∫ ω, φ_res (m_seq (s + (r + 1))) ω (h ω) ∂μ| := by
              simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm h_tail_s.norm
          _ ≤ ∑' j : {j : ℕ // m_seq r < j}, ∫ ω in E_seq (k j.val), ‖h ω‖ ∂μ :=
              Summable.tsum_le_tsum_of_inj emb emb.injective
                (fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
                (fun s ↦ h_res_abs_le (m_seq (s + (r + 1))) h)
                (by simpa [Real.norm_eq_abs] using h_tail_s.norm) h_all
          _ ≤ η / 12 := h_tail_bound (m_seq r)
      exact (abs_le.mp h_norm_le).1
    linarith [h_diag_term (m_seq r)]
  linarith [ge_of_tendsto' hΛ_tendsto hΛ_ge]

/-- If a subset `K : Set (Lp E 1 μ)` on a measure space has compact closure in the weak
topology `WeakSpace ℝ (Lp E 1 μ)`, then `K` is norm-bounded and the family of underlying
functions `fun f : K ↦ (f.1 : Ω → E)` is uniformly integrable. -/
theorem isBounded_and_uniformIntegrable_of_isCompact_closure_toWeakSpace
    {K : Set (Lp E 1 μ)} (hK : IsCompact (closure (toWeakSpace ℝ (Lp E 1 μ) '' K))) :
    Bornology.IsBounded K ∧ UniformIntegrable (fun f : K ↦ (f.val : Ω → E)) 1 μ := by
  have hK_bdd : Bornology.IsBounded K :=
    hK.isBounded_toWeakSpace_preimage.subset fun f hf ↦
      subset_closure (s := toWeakSpace ℝ (Lp E 1 μ) '' K) ⟨f, hf, rfl⟩
  refine ⟨hK_bdd, ?_, ?_⟩
  · rw [MeasureTheory.unifIntegrable_iff']
    intro ε hε
    by_cases hε_top : ε = ∞
    · exact ⟨1, zero_lt_one, fun _ _ _ _ ↦ hε_top ▸ le_top⟩
    have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
    by_contra! H
    choose f_seq E_seq hE_meas hE_le hE_gt using
      fun n : ℕ ↦ H (ENNReal.ofReal (1 / (n + 1 : ℝ))) (ENNReal.ofReal_pos.mpr (by positivity))
    obtain ⟨f₀, σ, hσ_mono, hσ_tendsto⟩ :=
      TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hK fun n ↦ (f_seq n).property
    let g : ℕ → Lp E 1 μ := fun n ↦ (f_seq (σ n)).val - f₀
    have hg_weak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp E 1 μ) (g n)) atTop (𝓝 0) := by
      have h_sub : (fun n ↦ toWeakSpace ℝ (Lp E 1 μ) (g n)) =
          fun n ↦ toWeakSpace ℝ (Lp E 1 μ) (f_seq (σ n)).val - toWeakSpace ℝ (Lp E 1 μ) f₀ :=
        funext fun n ↦ map_sub _ _ _
      rw [h_sub]
      have h_sub_t := hσ_tendsto.sub (tendsto_const_nhds (x := toWeakSpace ℝ (Lp E 1 μ) f₀))
      rwa [sub_self] at h_sub_t
    have hE_sub_tendsto : Tendsto (fun n ↦ μ (E_seq (σ n))) atTop (𝓝 0) := by
      have h_ub : Tendsto (fun n ↦ ENNReal.ofReal (1 / ((σ n : ℝ) + 1))) atTop (𝓝 0) := by
        have h1 := (ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat).comp
          hσ_mono.tendsto_atTop
        exact ENNReal.ofReal_zero ▸ h1
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_ub
        (fun _ ↦ bot_le) (fun n ↦ hE_le (σ n))
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := exists_setIntegral_norm_lt_of_lp f₀ (half_pos hε_pos)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hE_sub_tendsto.eventually (ge_mem_nhds hδ₀_pos))
    refine not_unifIntegrable_of_tendsto_weak_zero_and_setIntegral_gt
      (g := fun n ↦ g (n + N₀)) (hg_weak.comp (tendsto_add_atTop_nat N₀))
      (fun n ↦ hE_meas (σ (n + N₀))) (hE_sub_tendsto.comp (tendsto_add_atTop_nat N₀))
      (half_pos hε_pos) fun n ↦ ?_
    have h_gt_n : ε.toReal < ∫ ω in E_seq (σ (n + N₀)), ‖(f_seq (σ (n + N₀))).val ω‖ ∂μ := by
      have h1 := hE_gt (σ (n + N₀))
      rw [lp_one_eLpNorm_restrict_eq, ← ENNReal.ofReal_toReal hε_top] at h1
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε_pos.le).mp h1
    have h_f₀_le : ∫ ω in E_seq (σ (n + N₀)), ‖f₀ ω‖ ∂μ < ε.toReal / 2 :=
      hδ₀ (E_seq (σ (n + N₀))) (hE_meas _) (hN₀ (n + N₀) (Nat.le_add_left N₀ n))
    have h_tri : ∫ ω in E_seq (σ (n + N₀)), ‖(f_seq (σ (n + N₀))).val ω‖ ∂μ ≤
        ∫ ω in E_seq (σ (n + N₀)), ‖g (n + N₀) ω‖ ∂μ +
        ∫ ω in E_seq (σ (n + N₀)), ‖f₀ ω‖ ∂μ := by
      rw [← integral_add (integrable_norm_lp (g (n + N₀))).integrableOn
        (integrable_norm_lp f₀).integrableOn]
      refine setIntegral_mono_ae (integrable_norm_lp _).integrableOn
        ((integrable_norm_lp (g (n + N₀))).add (integrable_norm_lp f₀)).integrableOn ?_
      filter_upwards [Lp.coeFn_sub (f_seq (σ (n + N₀))).val f₀] with ω hω
      have h1 : (f_seq (σ (n + N₀))).val ω =
          ((f_seq (σ (n + N₀))).val - f₀) ω + f₀ ω := by
        rw [hω, Pi.sub_apply, sub_add_cancel]
      exact h1 ▸ norm_add_le _ _
    linarith
  · obtain ⟨R, hR⟩ := hK_bdd.subset_closedBall (0 : Lp E 1 μ)
    let M : ℝ≥0 := ⟨max R 0, le_max_right R 0⟩
    refine (iSup_le fun f ↦ ?_).trans_lt (ENNReal.coe_lt_top (r := M))
    have hf_le : ‖f.val‖ ≤ max R 0 := by
      have h1 := hR f.property; rw [Metric.mem_closedBall, dist_zero_right] at h1
      exact h1.trans (le_max_left R 0)
    calc eLpNorm (f.val : Ω → E) 1 μ = ENNReal.ofReal ‖f.val‖ := by
          rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f.val)]
      _ ≤ ENNReal.ofReal (max R 0) := ENNReal.ofReal_le_ofReal hf_le
      _ = M := ENNReal.ofReal_coe_nnreal (p := M)

end WeakCompactToUI

end MeasureTheory.Lp

end
