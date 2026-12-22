/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Control.MaximumPrinciple.BoltyanskiCone

import Mathlib.Analysis.Convex.Continuous

/-!
# Nonsmooth Convex Abstract Maximum Principle

Conical optimality conditions for constrained and unconstrained optimization problems with nonsmooth
convex objective functions on finite-dimensional real inner product spaces:

1. **Abstract Maximum Principle**:
   - State-local form (`Optimization.abstract_maximum_principle`): for a local minimizer `y` of a
     convex objective `f : E → ℝ` on `R ∩ K` with Boltyanski approximating cones `R_cone` and
     `K_cone`, produces multipliers `(ψ, lam₀) ≠ (0, 0)` with `0 ≤ lam₀`,
     `0 ≤ ⟪ψ, v⟫ + lam₀ * σ_{∂f(y)}(v)` on `R_cone`, and `⟪ψ, w⟫ ≤ 0` on `K_cone`.
   - Minimax / dual-sign form (`Optimization.abstract_maximum_principle_minimax`): dual-sign
     multipliers `(ψ, lam₀) ≠ (0, 0)` (`lam₀ ≤ 0`) with an attaining subgradient `p ∈ ∂f(y)`
     satisfying `⟪ψ + lam₀ • p, v⟫ ≤ 0` for each `v ∈ R_cone`.
   - Metric-space local-reachable-set form
     (`Optimization.abstract_maximum_principle_of_metricSpace`): multiplier rule for local
     minimizers `u_star` of `f ∘ y_map` subject to `y_map u ∈ K` on metric balls
     `Metric.ball u_star ε₀`.
   - Unconstrained specialization (`Optimization.abstract_maximum_principle_unconstrained`): when
     `K = Set.univ`, the multiplier normalizes to `ψ = 0, lam₀ > 0`, giving `0 ≤ σ_{∂f(y)}(v)`
     and `∃ p ∈ ∂f(y), 0 ≤ ⟪p, v⟫` for every `v ∈ R_cone`.
2. **Concrete witnesses**: nonsmooth `ℝ²` kink witness
   (`Optimization.abstract_maximum_principle_nonsmooth_witness`), abnormal multiplier witness
   (`Optimization.abstract_maximum_principle_abnormal_witness`), and local metric-ball reachability
   witness (`Optimization.abstract_maximum_principle_local_reachable_witness`).

## Main declarations

* `Optimization.abstract_maximum_principle`, `Optimization.abstract_maximum_principle_minimax`,
  `Optimization.abstract_maximum_principle_of_metricSpace`,
  `Optimization.abstract_maximum_principle_unconstrained`.
* `Optimization.abstract_maximum_principle_nonsmooth_witness`,
  `Optimization.abstract_maximum_principle_abnormal_witness`,
  `Optimization.abstract_maximum_principle_local_reachable_witness`.

## References

* Cristina Cipriani, Alessandro Scagliotti, Tobias Wöhrer, *A minimax optimal control approach
  for robust neural ODEs*, arXiv:2310.17584 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators RealInnerProductSpace

namespace Optimization

/-! ### Private coordinate and little-o helpers -/

section PrivateHelpers

private lemma isLittleO_nhdsWithin_of_forall_pos_amp {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {C : Set E} {g : E → F}
    (h : ∀ ε > 0, ∃ r > 0, ∀ c ∈ C ∩ Metric.ball (0 : E) r, ‖g c‖ ≤ ε * ‖c‖) :
    g =o[𝓝[C] 0] (fun c ↦ ‖c‖) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε; obtain ⟨r, hr, hbound⟩ := h ε hε
  rw [Metric.nhdsWithin_basis_ball.eventually_iff]
  refine ⟨r, hr, fun c ⟨hc_ball, hcC⟩ ↦ ?_⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg c)]; exact hbound c ⟨hcC, hc_ball⟩

private def projC_amp (m : ℕ) : EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun c := WithLp.toLp 2 (fun i : Fin m ↦ c i.castSucc)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def projR_amp (m : ℕ) : EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] ℝ where
  toFun c := c (Fin.last m)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma projC_amp_apply {m : ℕ} (c : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin m) :
    (projC_amp m c).ofLp i = c.ofLp i.castSucc := rfl

private lemma projR_amp_apply {m : ℕ} (c : EuclideanSpace ℝ (Fin (m + 1))) :
    projR_amp m c = c.ofLp (Fin.last m) := rfl

private lemma projC_amp_snoc {m : ℕ} (c : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    projC_amp m (WithLp.toLp 2 (Fin.snoc c.ofLp r)) = c := by ext i; rw [projC_amp_apply]; simp

private lemma projR_amp_snoc {m : ℕ} (c : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    projR_amp m (WithLp.toLp 2 (Fin.snoc c.ofLp r)) = r := by rw [projR_amp_apply]; simp

private lemma norm_sq_eq_projC_amp_add_projR_amp {m : ℕ} (c : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖c‖ ^ 2 = ‖projC_amp m c‖ ^ 2 + (projR_amp m c) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp [projC_amp_apply, projR_amp_apply, Real.norm_eq_abs, sq_abs]

private lemma norm_projC_amp_le {m : ℕ} (c : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖projC_amp m c‖ ≤ ‖c‖ := by
  have hsq : ‖projC_amp m c‖ ^ 2 ≤ ‖c‖ ^ 2 := by
    rw [norm_sq_eq_projC_amp_add_projR_amp]; linarith [sq_nonneg (projR_amp m c)]
  nlinarith [norm_nonneg (projC_amp m c), norm_nonneg c]

private lemma norm_prodLp_le_add_amp {E : Type*} [NormedAddCommGroup E] (z : WithLp 2 (E × ℝ)) :
    ‖z‖ ≤ ‖z.fst‖ + |z.snd| := by
  have hsq : ‖z‖ ^ 2 ≤ (‖z.fst‖ + |z.snd|) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs]
    nlinarith [norm_nonneg z.fst, abs_nonneg z.snd]
  nlinarith [norm_nonneg z, norm_nonneg z.fst, abs_nonneg z.snd]

end PrivateHelpers

/-! ### Abstract Maximum Principle -/

section AbstractMaximumPrinciple

private lemma convexOn_add_norm_sq_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (y : E) :
    ConvexOn ℝ Set.univ (fun z : E ↦ f z + ‖z - y‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ z _ a b ha hb hab ↦ ?_⟩
  have hf_le := hf.2 (Set.mem_univ x) (Set.mem_univ z) ha hb hab
  simp only [smul_eq_mul] at hf_le ⊢
  have hvec : (a • x + b • z) - y = a • (x - y) + b • (z - y) := by
    calc (a • x + b • z) - y
        = (a • x + b • z) - (1 : ℝ) • y := by simp
      _ = (a • x + b • z) - (a + b) • y := by rw [hab]
      _ = a • (x - y) + b • (z - y) := by module
  have hnorm_le : ‖(a • x + b • z) - y‖ ≤ a * ‖x - y‖ + b * ‖z - y‖ := by
    rw [hvec]
    calc ‖a • (x - y) + b • (z - y)‖ ≤ ‖a • (x - y)‖ + ‖b • (z - y)‖ := norm_add_le _ _
      _ = a * ‖x - y‖ + b * ‖z - y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq1 : ‖(a • x + b • z) - y‖ ^ 2 ≤ (a * ‖x - y‖ + b * ‖z - y‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg ((a • x + b • z) - y)]) hnorm_le
  have hsq2 : (a * ‖x - y‖ + b * ‖z - y‖) ^ 2 ≤ a * ‖x - y‖ ^ 2 + b * ‖z - y‖ ^ 2 := by
    have hdiff : (a * ‖x - y‖ ^ 2 + b * ‖z - y‖ ^ 2) - (a * ‖x - y‖ + b * ‖z - y‖) ^ 2 =
        a * b * (‖x - y‖ - ‖z - y‖) ^ 2 := by
      rw [← one_mul (a * ‖x - y‖ ^ 2 + b * ‖z - y‖ ^ 2), ← hab]; ring
    nlinarith [mul_nonneg ha hb, sq_nonneg (‖x - y‖ - ‖z - y‖)]
  linarith

private lemma subdifferential_add_norm_sq_sub_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (y : E) :
    TauCeti.subdifferential (innerₗ E) (fun z : E ↦ ((f z + ‖z - y‖ ^ 2 : ℝ) : EReal)) y =
      TauCeti.subdifferential (innerₗ E) (fun z : E ↦ (f z : EReal)) y := by
  ext p
  simp only [TauCeti.mem_subdifferential_coe_iff, innerₗ_apply_apply, sub_self, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  constructor
  · intro hp z
    have hsec : ∀ t : ℝ, 0 < t →
        inner ℝ (z - y) p ≤ (f (y + t • (z - y)) - f y) / t + t * ‖z - y‖ ^ 2 := fun t ht ↦ by
      have h1 := hp (y + t • (z - y))
      rw [add_sub_cancel_left, real_inner_smul_left, norm_smul, Real.norm_of_nonneg ht.le,
        mul_pow] at h1
      rw [← sub_le_iff_le_add, le_div_iff₀ ht]; nlinarith
    have hlim := TauCeti.tendsto_rightDirDerivOn hf (Set.mem_univ y) (u := z - y)
      ⟨1, zero_lt_one, Set.mem_univ _, Set.mem_univ _⟩
    have ht_id : Tendsto (fun t : ℝ ↦ t * ‖z - y‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (continuous_id.tendsto 0 |>.mono_left nhdsWithin_le_nhds).mul_const (‖z - y‖ ^ 2)
    have hsum : Tendsto (fun t : ℝ ↦ (f (y + t • (z - y)) - f y) / t + t * ‖z - y‖ ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (TauCeti.rightDirDerivOn f Set.univ y (z - y))) := by
      simpa using hlim.add ht_id
    have hle_dir : inner ℝ (z - y) p ≤ TauCeti.rightDirDerivOn f Set.univ y (z - y) :=
      ge_of_tendsto hsum (eventually_nhdsWithin_iff.2
        (Eventually.of_forall fun t (ht : t ∈ Set.Ioi 0) ↦ hsec t (Set.mem_Ioi.1 ht)))
    have hdir_le := TauCeti.rightDirDerivOn_le_secant hf (x := y) (u := z - y)
      ⟨1, zero_lt_one, Set.mem_univ _⟩ zero_lt_one (Set.mem_univ (z - y))
    simp only [one_smul, add_sub_cancel, div_one] at hdir_le; linarith
  · intro hp z; nlinarith [hp z, sq_nonneg ‖z - y‖]

private lemma isBoltyanskiCone_downward_epigraph {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} {y : E} {K_cone : Set E}
    (hK : IsBoltyanskiCone K y K_cone) (r_val : ℝ) :
    IsBoltyanskiCone
      {z : WithLp 2 (E × ℝ) | z.fst ∈ K ∧ z.snd ≤ r_val}
      (WithLp.toLp 2 (y, r_val))
      {z : WithLp 2 (E × ℝ) | z.fst ∈ K_cone ∧ ∃ ν : ℝ, 0 ≤ ν ∧ z.snd = -ν} := by
  obtain ⟨hyK, m, C, L, δ, F, hm_pos, hC_ne, hC_conv, hC_cone, rfl, hδ_pos, hF_cont, hF_mem,
    hF_o⟩ := hK
  let C_tilde : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    {c | projC_amp m c ∈ C ∧ 0 ≤ projR_amp m c}
  have hC_tilde_ne : C_tilde.Nonempty := ⟨0, ⟨hC_cone.zero_mem hC_ne, le_rfl⟩⟩
  have hC_tilde_cone : IsCone C_tilde := fun c ⟨hcC, hcR⟩ t ht ↦
    ⟨hC_cone _ hcC t ht, mul_nonneg ht hcR⟩
  have hC_tilde_conv : Convex ℝ C_tilde := fun c₁ ⟨hc₁C, hc₁R⟩ c₂ ⟨hc₂C, hc₂R⟩ a b ha hb hab ↦
    ⟨hC_conv hc₁C hc₂C ha hb hab, by simp only [map_add, map_smul, smul_eq_mul]; nlinarith⟩
  let L_tilde : EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] WithLp 2 (E × ℝ) :=
    { toFun := fun c ↦ WithLp.toLp 2 (L (projC_amp m c), -projR_amp m c)
      map_add' := fun _ _ ↦ by apply WithLp.ofLp_injective; ext <;> simp [map_add]; ring
      map_smul' := fun _ _ ↦ by apply WithLp.ofLp_injective; ext <;> simp [map_smul] }
  have hL_image : {z : WithLp 2 (E × ℝ) | z.fst ∈ L '' C ∧ ∃ ν : ℝ, 0 ≤ ν ∧ z.snd = -ν} =
      L_tilde '' C_tilde := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_image, C_tilde, L_tilde]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨c, hcC, hzc⟩, ν, hν, hzs⟩
      exact ⟨WithLp.toLp 2 (Fin.snoc c.ofLp ν), ⟨by rwa [projC_amp_snoc], by rwa [projR_amp_snoc]⟩,
        by apply WithLp.ofLp_injective; ext <;> simp [projC_amp_snoc, projR_amp_snoc, hzc, hzs]⟩
    · rintro ⟨c, ⟨hcC, hcR⟩, rfl⟩; exact ⟨⟨projC_amp m c, hcC, rfl⟩, projR_amp m c, hcR, rfl⟩
  let F_tilde : EuclideanSpace ℝ (Fin (m + 1)) → WithLp 2 (E × ℝ) :=
    fun c ↦ WithLp.toLp 2 (F (projC_amp m c), r_val - projR_amp m c)
  have hmaps : Set.MapsTo (projC_amp m) (C_tilde ∩ Metric.ball 0 δ) (C ∩ Metric.ball 0 δ) := by
    rintro c ⟨⟨hcC, _⟩, hc_ball⟩; rw [Metric.mem_ball, dist_zero_right] at hc_ball
    refine ⟨hcC, ?_⟩; rw [Metric.mem_ball, dist_zero_right]
    exact (norm_projC_amp_le c).trans_lt hc_ball
  have hF_tilde_cont : ContinuousOn F_tilde (C_tilde ∩ Metric.ball 0 δ) := by
    have h1 : ContinuousOn (fun c ↦ F (projC_amp m c)) (C_tilde ∩ Metric.ball 0 δ) :=
      hF_cont.comp (projC_amp m).continuous_of_finiteDimensional.continuousOn hmaps
    have h2 : ContinuousOn (fun c ↦ r_val - projR_amp m c) (C_tilde ∩ Metric.ball 0 δ) :=
      continuousOn_const.sub (projR_amp m).continuous_of_finiteDimensional.continuousOn
    exact (WithLp.prod_continuous_toLp 2 E ℝ).continuousOn.comp (h1.prodMk h2)
      (Set.mapsTo_image _ _)
  have hF_tilde_mem : ∀ c ∈ C_tilde ∩ Metric.ball 0 δ,
      F_tilde c ∈ {z : WithLp 2 (E × ℝ) | z.fst ∈ K ∧ z.snd ≤ r_val} := fun c hc ↦
    ⟨hF_mem _ (hmaps hc), by simp only [F_tilde, WithLp.toLp_snd]; linarith [hc.1.2]⟩
  refine ⟨⟨hyK, le_rfl⟩, m + 1, C_tilde, L_tilde, δ, F_tilde, Nat.succ_pos m, hC_tilde_ne,
    hC_tilde_conv, hC_tilde_cone, hL_image, hδ_pos, hF_tilde_cont, hF_tilde_mem,
    isLittleO_nhdsWithin_of_forall_pos_amp fun ε hε ↦ ?_⟩
  obtain ⟨r, hr_pos, hr_bound⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.1
    (Asymptotics.isLittleO_iff.1 hF_o hε)
  refine ⟨r, hr_pos, fun c_tilde ⟨⟨hcC, _⟩, hc_ball⟩ ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hc_ball
  set c := projC_amp m c_tilde
  have hc_le : ‖c‖ ≤ ‖c_tilde‖ := norm_projC_amp_le c_tilde
  have hc_ball' : c ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r := by
    rw [Metric.mem_ball, dist_zero_right]; exact hc_le.trans_lt hc_ball
  have hbd_c : ‖F c - (y + L c)‖ ≤ ε * ‖c‖ := by
    have hb := hr_bound ⟨hc_ball', hcC⟩
    rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg c)] at hb
  set Δ := F_tilde c_tilde - (WithLp.toLp 2 (y, r_val) + L_tilde c_tilde)
  have hΔ_snd : Δ.snd = 0 := by
    change (r_val - projR_amp m c_tilde) - (r_val + -projR_amp m c_tilde) = 0; ring
  have hnorm := norm_prodLp_le_add_amp Δ
  rw [show Δ.fst = F c - (y + L c) from rfl, hΔ_snd, abs_zero, add_zero] at hnorm
  exact (hnorm.trans hbd_c).trans (mul_le_mul_of_nonneg_left hc_le hε.le)

private lemma exists_mem_subdifferential_inner_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (y v : E) :
    ∃ p ∈ TauCeti.subdifferential (innerₗ E) (fun x ↦ (f x : EReal)) y,
      supportFun (TauCeti.subdifferential (innerₗ E) (fun x ↦ (f x : EReal)) y) v =
        inner ℝ p v := by
  set Sub := TauCeti.subdifferential (innerₗ E) (fun x ↦ (f x : EReal)) y
  have hSub_ne : Sub.Nonempty := nonempty_subdifferential_innerₗ_of_finiteDimensional hf y
  have hSub_comp : IsCompact Sub := isCompact_subdifferential_innerₗ hf y
  obtain ⟨_, ⟨p, hp, rfl⟩, hp_max⟩ := (hSub_comp.image
    ((continuous_id (X := E)).inner continuous_const)).exists_isMaxOn
    (hSub_ne.image (fun q : E ↦ inner ℝ q v)) continuousOn_id
  refine ⟨p, hp, ?_⟩
  rw [supportFun_def]
  exact le_antisymm (csSup_le (hSub_ne.image _) fun _ hq ↦ hp_max hq)
    (le_csSup (bddAbove_inner_of_isCompact hSub_comp v) ⟨p, hp, rfl⟩)

/-- **Abstract Maximum Principle (state-local form)**: in a finite-dimensional real inner product
space `E`, if `f : E → ℝ` is convex, `y ∈ R ∩ K` minimizes `f` on `R ∩ K ∩ Metric.ball y r₀`
(`0 < r₀`), and `R_cone`, `K_cone` are Boltyanski approximating cones at `y` to `R` and `K`, then
there exist `ψ : E` and `lam₀ : ℝ` with `ψ ≠ 0 ∨ lam₀ ≠ 0`, `0 ≤ lam₀`,
`0 ≤ inner ℝ ψ v + lam₀ * supportFun (∂f(y)) v` for all `v ∈ R_cone`, and `inner ℝ ψ w ≤ 0` for
all `w ∈ K_cone`. -/
theorem abstract_maximum_principle {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {R K : Set E} {y : E} (hyR : y ∈ R) (hyK : y ∈ K)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hmin : ∀ z ∈ R ∩ K ∩ Metric.ball y r₀, f y ≤ f z)
    {R_cone K_cone : Set E} (hR : IsBoltyanskiCone R y R_cone)
    (hK : IsBoltyanskiCone K y K_cone) :
    ∃ (ψ : E) (lam₀ : ℝ),
      (ψ ≠ 0 ∨ lam₀ ≠ 0) ∧
      0 ≤ lam₀ ∧
      (∀ v ∈ R_cone, 0 ≤ inner ℝ ψ v + lam₀ *
        supportFun (TauCeti.subdifferential (innerₗ E) (fun x ↦ (f x : EReal)) y) v) ∧
      (∀ w ∈ K_cone, inner ℝ ψ w ≤ 0) := by
  let f_hat : E → ℝ := fun z ↦ f z + ‖z - y‖ ^ 2
  have hf_hat_conv : ConvexOn ℝ Set.univ f_hat := convexOn_add_norm_sq_sub hf y
  have hsub_eq :
      TauCeti.subdifferential (innerₗ E) (fun z : E ↦ (f_hat z : EReal)) y =
        TauCeti.subdifferential (innerₗ E) (fun z : E ↦ (f z : EReal)) y :=
    subdifferential_add_norm_sq_sub_eq hf y
  have hf_hat_y : f_hat y = f y := by simp [f_hat]
  have hR_epi : IsBoltyanskiCone (epigraphOn f_hat R) (WithLp.toLp 2 (y, f y))
      (epigraphBoltyanskiCone f y R_cone) := by
    have h := isBoltyanskiCone_epigraphOn hf_hat_conv hR; rw [hf_hat_y] at h
    have hcone_eq : epigraphBoltyanskiCone f_hat y R_cone = epigraphBoltyanskiCone f y R_cone := by
      ext z; simp only [mem_epigraphBoltyanskiCone_iff, hsub_eq]
    rwa [hcone_eq] at h
  let K_epi : Set (WithLp 2 (E × ℝ)) := {z | z.fst ∈ K ∧ z.snd ≤ f y}
  let K_epi_cone : Set (WithLp 2 (E × ℝ)) :=
    {z | z.fst ∈ K_cone ∧ ∃ ν : ℝ, 0 ≤ ν ∧ z.snd = -ν}
  have hK_epi : IsBoltyanskiCone K_epi (WithLp.toLp 2 (y, f y)) K_epi_cone :=
    isBoltyanskiCone_downward_epigraph hK (f y)
  have hnot_sub : ¬ ∃ S : Submodule ℝ (WithLp 2 (E × ℝ)),
      (S : Set (WithLp 2 (E × ℝ))) = K_epi_cone := by
    rintro ⟨S, hS⟩
    set z₀ : WithLp 2 (E × ℝ) := WithLp.toLp 2 ((0 : E), (-1 : ℝ))
    have hz₀_S : z₀ ∈ S := by rw [← SetLike.mem_coe, hS]; exact ⟨hK.zero_mem, 1, zero_le_one, rfl⟩
    have hneg_mem : (-1 : ℝ) • z₀ ∈ (S : Set (WithLp 2 (E × ℝ))) := S.smul_mem (-1 : ℝ) hz₀_S
    rw [hS] at hneg_mem; obtain ⟨_, ν, hν, h1⟩ := hneg_mem
    simp only [z₀, WithLp.smul_snd, WithLp.toLp_snd, smul_eq_mul, neg_mul, one_mul, neg_neg] at h1
    linarith
  have hsep : ∃ r₁ > 0, K_epi ∩ epigraphOn f_hat R ∩
      Metric.ball (WithLp.toLp 2 (y, f y)) r₁ = {WithLp.toLp 2 (y, f y)} := by
    refine ⟨r₀, hr₀, ?_⟩
    ext z; simp only [Set.mem_inter_iff, K_epi, mem_epigraphOn_iff, Metric.mem_ball, dist_eq_norm,
      Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨⟨hzK, hzs_le⟩, hzR, hfh_le⟩, hz_ball⟩
      have hfst_ball : z.fst ∈ Metric.ball y r₀ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsq : ‖z.fst - y‖ ^ 2 ≤ ‖z - WithLp.toLp 2 (y, f y)‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]; simp only [WithLp.sub_fst, WithLp.toLp_fst]
          linarith [sq_nonneg ‖(z - WithLp.toLp 2 (y, f y)).snd‖]
        exact (by nlinarith [norm_nonneg (z.fst - y), norm_nonneg (z - WithLp.toLp 2 (y, f y))] :
          ‖z.fst - y‖ ≤ ‖z - WithLp.toLp 2 (y, f y)‖).trans_lt hz_ball
      have hfy_le : f y ≤ f z.fst := hmin z.fst ⟨⟨hzR, hzK⟩, hfst_ball⟩
      have hfh_eq : f_hat z.fst = f z.fst + ‖z.fst - y‖ ^ 2 := rfl
      have hnorm_sq : ‖z.fst - y‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      have hfst_eq : z.fst = y := sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm_sq))
      have hf_eq : f z.fst = f y := by rw [hfst_eq]
      have hsnd_eq : z.snd = f y := by linarith
      apply WithLp.ofLp_injective; ext <;> simp [hfst_eq, hsnd_eq]
    · rintro rfl; refine ⟨⟨⟨hyK, le_rfl⟩, hyR, by simp [f_hat]⟩, ?_⟩; simpa using hr₀
  obtain ⟨Ψ, hΨ_ne, hΨ_K, hΨ_R⟩ :=
    exists_hyperplane_sep_boltyanskiCones hK_epi hR_epi hsep (Or.inl hnot_sub)
  refine ⟨Ψ.fst, Ψ.snd, ?_, ?_, fun v hv ↦ ?_, fun w hw ↦ ?_⟩
  · by_contra! h0; apply hΨ_ne; apply WithLp.ofLp_injective; ext <;> simp [h0.1, h0.2]
  · have hmem : WithLp.toLp 2 ((0 : E), (-1 : ℝ)) ∈ K_epi_cone :=
      ⟨hK.zero_mem, 1, zero_le_one, rfl⟩
    have hle := hΨ_K _ hmem; rw [WithLp.prod_inner_apply] at hle
    simp only [WithLp.ofLp_fst, inner_zero_right, WithLp.ofLp_snd, zero_add] at hle
    change inner ℝ Ψ.snd (-1 : ℝ) ≤ 0 at hle; rw [real_inner_comm] at hle; simpa using hle
  · set s := supportFun (TauCeti.subdifferential (innerₗ E) (fun x ↦ (f x : EReal)) y) v
    have hmem : WithLp.toLp 2 (v, s) ∈ epigraphBoltyanskiCone f y R_cone :=
      ⟨hv, 0, le_rfl, (add_zero s).symm⟩
    have hle := hΨ_R _ hmem; rw [WithLp.prod_inner_apply] at hle
    simp only [WithLp.ofLp_fst, WithLp.ofLp_snd] at hle
    change 0 ≤ inner ℝ Ψ.fst v + s * Ψ.snd at hle; linarith
  · have hmem : WithLp.toLp 2 (w, (0 : ℝ)) ∈ K_epi_cone := ⟨hw, 0, le_rfl, neg_zero.symm⟩
    have hle := hΨ_K _ hmem; rw [WithLp.prod_inner_apply] at hle; simpa using hle

/-- **Abstract Maximum Principle (minimax / dual-sign form)**: produces `(ψ, lam₀) ≠ (0, 0)` with
`lam₀ ≤ 0`, `0 ≤ inner ℝ ψ w` on `K_cone`, `inner ℝ ψ v + lam₀ * supportFun (∂f(y)) v ≤ 0` on
`R_cone`, and an attaining subgradient `p ∈ ∂f(y)` with `inner ℝ (ψ + lam₀ • p) v ≤ 0` for each
`v ∈ R_cone`. -/
theorem abstract_maximum_principle_minimax {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {R K : Set E} {y : E} (hyR : y ∈ R) (hyK : y ∈ K)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hmin : ∀ z ∈ R ∩ K ∩ Metric.ball y r₀, f y ≤ f z)
    {R_cone K_cone : Set E} (hR : IsBoltyanskiCone R y R_cone)
    (hK : IsBoltyanskiCone K y K_cone) :
    ∃ (ψ : E) (lam₀ : ℝ),
      (ψ ≠ 0 ∨ lam₀ ≠ 0) ∧
      lam₀ ≤ 0 ∧
      (∀ w ∈ K_cone, 0 ≤ inner ℝ ψ w) ∧
      (∀ v ∈ R_cone, inner ℝ ψ v + lam₀ *
        supportFun (TauCeti.subdifferential (innerₗ E) (fun x ↦ (f x : EReal)) y) v ≤ 0) ∧
      (∀ v ∈ R_cone, ∃ p ∈ TauCeti.subdifferential (innerₗ E) (fun x ↦ (f x : EReal)) y,
        inner ℝ (ψ + lam₀ • p) v ≤ 0) := by
  obtain ⟨ψ₁, lam₁, hne, hlam₁, hR₁, hK₁⟩ :=
    abstract_maximum_principle hf hyR hyK hr₀ hmin hR hK
  refine ⟨-ψ₁, -lam₁, ?_, neg_nonpos.2 hlam₁, fun w hw ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · rcases hne with h | h
    · exact Or.inl (neg_ne_zero.2 h)
    · exact Or.inr (neg_ne_zero.2 h)
  · rw [inner_neg_left]; linarith [hK₁ w hw]
  · rw [inner_neg_left]; linarith [hR₁ v hv]
  · obtain ⟨p, hp, hsup_eq⟩ := exists_mem_subdifferential_inner_eq hf y v
    refine ⟨p, hp, ?_⟩
    rw [inner_add_left, real_inner_smul_left, ← hsup_eq, inner_neg_left]; linarith [hR₁ v hv]

/-- **Abstract Maximum Principle (metric-space local-reachable-set form)**: if `(U, d)` is a metric
space, `u_star ∈ U` satisfies `y_map u_star ∈ K` and `f (y_map u_star) ≤ f (y_map u)` for all
`u ∈ Metric.ball u_star ε₀` (`0 < ε₀`) with `y_map u ∈ K`, and `R_cone`, `K_cone` are Boltyanski
approximating cones at `y_map u_star` to `y_map '' Metric.ball u_star ε₀` and `K`, then the
Abstract Maximum Principle multiplier conditions hold. -/
theorem abstract_maximum_principle_of_metricSpace {E U : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MetricSpace U] {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {y_map : U → E} {K : Set E} {u_star : U}
    (hyK : y_map u_star ∈ K) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hmin : ∀ u ∈ Metric.ball u_star ε₀, y_map u ∈ K → f (y_map u_star) ≤ f (y_map u))
    {R_cone K_cone : Set E}
    (hR : IsBoltyanskiCone (y_map '' Metric.ball u_star ε₀) (y_map u_star) R_cone)
    (hK : IsBoltyanskiCone K (y_map u_star) K_cone) :
    ∃ (ψ : E) (lam₀ : ℝ),
      (ψ ≠ 0 ∨ lam₀ ≠ 0) ∧
      0 ≤ lam₀ ∧
      (∀ v ∈ R_cone, 0 ≤ inner ℝ ψ v + lam₀ *
        supportFun (TauCeti.subdifferential (innerₗ E) (fun x ↦ (f x : EReal))
          (y_map u_star)) v) ∧
      (∀ w ∈ K_cone, inner ℝ ψ w ≤ 0) :=
  abstract_maximum_principle hf (R := y_map '' Metric.ball u_star ε₀)
    ⟨u_star, Metric.mem_ball_self hε₀, rfl⟩ hyK zero_lt_one
    (by rintro z ⟨⟨⟨u, hu_ball, rfl⟩, hyuK⟩, _⟩; exact hmin u hu_ball hyuK) hR hK

/-- **Abstract Maximum Principle (unconstrained specialization `K = Set.univ`)**: when `y ∈ R` is
a local minimizer of convex `f : E → ℝ` on `R ∩ Metric.ball y r₀` (`0 < r₀`) and `R_cone` is a
Boltyanski approximating cone at `y` to `R`, the multiplier normalizes to `lam₀ > 0, ψ = 0`,
yielding `0 ≤ supportFun (∂f(y)) v` and `∃ p ∈ ∂f(y), 0 ≤ inner ℝ p v` for every `v ∈ R_cone`. -/
theorem abstract_maximum_principle_unconstrained {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {R : Set E} {y : E} (hyR : y ∈ R)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hmin : ∀ z ∈ R ∩ Metric.ball y r₀, f y ≤ f z)
    {R_cone : Set E} (hR : IsBoltyanskiCone R y R_cone) :
    (∀ v ∈ R_cone, 0 ≤ supportFun
      (TauCeti.subdifferential (innerₗ E) (fun x ↦ (f x : EReal)) y) v) ∧
    (∀ v ∈ R_cone, ∃ p ∈ TauCeti.subdifferential (innerₗ E) (fun x ↦ (f x : EReal)) y,
      0 ≤ inner ℝ p v) := by
  obtain ⟨ψ, lam₀, hne, hlam₀, hR_ineq, hK_ineq⟩ := abstract_maximum_principle hf hyR
    (Set.mem_univ y) hr₀ (fun z ⟨⟨hzR, _⟩, hz_ball⟩ ↦ hmin z ⟨hzR, hz_ball⟩)
    hR (isBoltyanskiCone_univ y)
  have hψ0 : ψ = 0 := by
    have hself := hK_ineq ψ (Set.mem_univ ψ)
    rw [real_inner_self_eq_norm_sq] at hself
    exact norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg ψ]) (norm_nonneg ψ))
  have hlam_pos : 0 < lam₀ := by
    rcases hne with h | h
    · exact absurd hψ0 h
    · exact lt_of_le_of_ne hlam₀ (Ne.symm h)
  have hsup : ∀ v ∈ R_cone, 0 ≤ supportFun
      (TauCeti.subdifferential (innerₗ E) (fun x ↦ (f x : EReal)) y) v := fun v hv ↦ by
    have hv_ineq := hR_ineq v hv
    rw [hψ0, inner_zero_left, zero_add] at hv_ineq
    exact nonneg_of_mul_nonneg_right hv_ineq hlam_pos
  refine ⟨hsup, fun v hv ↦ ?_⟩
  obtain ⟨p, hp, hsup_eq⟩ := exists_mem_subdifferential_inner_eq hf y v
  exact ⟨p, hp, hsup_eq ▸ hsup v hv⟩

end AbstractMaximumPrinciple

/-! ### Concrete witnesses -/

section Witnesses

private lemma inner_euclidean2 (x y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [mul_comm]

private lemma continuous_euclidean2_mk {X : Type*} [TopologicalSpace X] {f₀ f₁ : X → ℝ}
    (h₀ : Continuous f₀) (h₁ : Continuous f₁) :
    Continuous (fun c : X ↦ WithLp.toLp 2 ![f₀ c, f₁ c]) := by
  have heq : (fun c : X ↦ WithLp.toLp 2 ![f₀ c, f₁ c]) =
      fun c ↦ f₀ c • WithLp.toLp 2 ![(1 : ℝ), 0] + f₁ c • WithLp.toLp 2 ![(0 : ℝ), 1] := by
    ext c i; fin_cases i <;> simp
  rw [heq]; exact (h₀.smul continuous_const).add (h₁.smul continuous_const)

private lemma isBoltyanskiCone_halfplane_2d (a b : ℝ) :
    let E := EuclideanSpace ℝ (Fin 2)
    IsBoltyanskiCone {x : E | a * x 0 + b * x 1 ≤ 0} 0 {x : E | a * x 0 + b * x 1 ≤ 0} := by
  intro E
  let C : Set E := {x | a * x 0 + b * x 1 ≤ 0}
  have h0 : (0 : E) ∈ C := by dsimp only [C, Set.mem_ofPred_eq]; simp
  refine ⟨h0, ⟨2, C, LinearMap.id, 1, id, by norm_num, ⟨0, h0⟩,
    (fun x hx z hz u v hu hv _ ↦ ?_), (fun x hx t ht ↦ ?_),
    (by ext x; dsimp only [C]; simp), zero_lt_one, continuousOn_id, fun c hc ↦ hc.1, by simp⟩⟩
  · dsimp only [C, Set.mem_ofPred_eq] at hx hz ⊢
    have hcomb : a * (u * x 0 + v * z 0) + b * (u * x 1 + v * z 1) =
        u * (a * x 0 + b * x 1) + v * (a * z 0 + b * z 1) := by ring
    change a * (u * x 0 + v * z 0) + b * (u * x 1 + v * z 1) ≤ 0; rw [hcomb]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hu hx) (mul_nonpos_of_nonneg_of_nonpos hv hz)
  · dsimp only [C, Set.mem_ofPred_eq] at hx ⊢
    have hcomb : a * (t * x 0) + b * (t * x 1) = t * (a * x 0 + b * x 1) := by ring
    change a * (t * x 0) + b * (t * x 1) ≤ 0; rw [hcomb]
    exact mul_nonpos_of_nonneg_of_nonpos ht hx

private lemma isBoltyanskiCone_parabola_2d (s : ℝ) (hs : s ≠ 0) :
    let E := EuclideanSpace ℝ (Fin 2)
    IsBoltyanskiCone {x : E | x 0 ^ 2 ≤ s * x 1} 0 {v : E | 0 ≤ s * v 1} := by
  intro E
  let C : Set E := {v | 0 ≤ s * v 1}
  let F : E → E := fun c ↦ WithLp.toLp 2 ![c 0, c 1 + (1 / s) * c 0 ^ 2]
  have hC0 : (0 : E) ∈ C := by dsimp only [C, Set.mem_ofPred_eq]; simp
  have hC_conv : Convex ℝ C := fun x hx z hz a b _ _ _ ↦ by
    dsimp only [C, Set.mem_ofPred_eq] at hx hz ⊢; change 0 ≤ s * (a * x 1 + b * z 1); nlinarith
  have hC_cone : IsCone C := fun x hx t ht ↦ by
    dsimp only [C, Set.mem_ofPred_eq] at hx ⊢; change 0 ≤ s * (t * x 1); nlinarith
  have hF_cont : Continuous F := continuous_euclidean2_mk
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).add
      ((continuous_const (X := E) (y := (1 / s : ℝ))).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).pow 2)))
  refine ⟨by dsimp only [Set.mem_ofPred_eq]; simp, ⟨2, C, LinearMap.id, 1, F, by norm_num,
    ⟨0, hC0⟩, hC_conv, hC_cone, by ext x; dsimp only [C]; simp, zero_lt_one, hF_cont.continuousOn,
    fun c hc ↦ ?_, isLittleO_nhdsWithin_of_forall_pos_amp fun ε hε ↦
      ⟨min (ε * |s|) 1, lt_min (mul_pos hε (abs_pos.2 hs)) zero_lt_one, fun c hc ↦ ?_⟩⟩⟩
  · have hcC : 0 ≤ s * c 1 := hc.1
    dsimp only [F, Set.mem_ofPred_eq]; change c 0 ^ 2 ≤ s * (c 1 + (1 / s) * c 0 ^ 2)
    have hmul : s * (c 1 + (1 / s) * c 0 ^ 2) = s * c 1 + c 0 ^ 2 := by field_simp [hs]
    linarith
  · rw [Set.mem_inter_iff, Metric.mem_ball, dist_zero_right] at hc
    have hdiff : F c - (0 + (LinearMap.id : E →ₗ[ℝ] E) c) =
        WithLp.toLp 2 ![0, (1 / s) * c 0 ^ 2] := by
      ext i; fin_cases i
      · change (F c - (0 + (LinearMap.id : E →ₗ[ℝ] E) c)) 0 = 0
        rw [PiLp.sub_apply, PiLp.add_apply]; change c 0 - (0 + c 0) = 0; ring
      · change (F c - (0 + (LinearMap.id : E →ₗ[ℝ] E) c)) 1 = (1 / s) * c 0 ^ 2
        rw [PiLp.sub_apply, PiLp.add_apply]
        change (c 1 + (1 / s) * c 0 ^ 2) - (0 + c 1) = (1 / s) * c 0 ^ 2; ring
    rw [hdiff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Matrix.cons_val_one, Real.norm_eq_abs, abs_mul, one_div, abs_inv, abs_sq, zero_add,
      Real.sqrt_sq (mul_nonneg (inv_nonneg.2 (abs_nonneg s)) (sq_nonneg (c 0)))]
    have hc0 : |c 0| ≤ ‖c‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le c 0
    have hs_abs : 0 < |s| := abs_pos.2 hs
    have hsq : |s|⁻¹ * c 0 ^ 2 ≤ |s|⁻¹ * ((ε * |s|) * ‖c‖) := by
      rw [← sq_abs, sq]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul hc0 hc0 (abs_nonneg _) (norm_nonneg c)).trans
        (mul_le_mul_of_nonneg_right (hc.2.le.trans (min_le_left _ _)) (norm_nonneg c)))
        (inv_nonneg.2 hs_abs.le)
    exact hsq.trans_eq (by field_simp [hs_abs.ne'])

/-- **Nonsmooth convex Abstract Maximum Principle witness on `EuclideanSpace ℝ (Fin 2)`**:
for `R = {(x₁, x₂) | x₁² ≤ x₂}`, `K = {(x₁, x₂) | x₂ ≤ x₁ / 2}`, and `f(x₁, x₂) = |x₁| + x₂`,
`y = 0` minimizes `f` on `R ∩ K`, `R_cone = ℝ × [0, ∞)`, `K_cone = K`, and the Abstract Maximum
Principle holds with normal multiplier `(ψ, lam₀) = ((-1, 2), 1)`. -/
theorem abstract_maximum_principle_nonsmooth_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let R : Set E := {x | x 0 ^ 2 ≤ x 1}
    let K : Set E := {x | x 1 ≤ (1 / 2 : ℝ) * x 0}
    let f : E → ℝ := fun x ↦ |x 0| + x 1
    let R_cone : Set E := {v | 0 ≤ v 1}
    let K_cone : Set E := K
    let ψ : E := WithLp.toLp 2 ![-1, 2]
    let lam₀ : ℝ := 1
    ConvexOn ℝ Set.univ f ∧
      (0 : E) ∈ R ∩ K ∧
      (∀ z ∈ R ∩ K ∩ Metric.ball (0 : E) 1, f 0 ≤ f z) ∧
      IsBoltyanskiCone R 0 R_cone ∧
      IsBoltyanskiCone K 0 K_cone ∧
      (ψ ≠ 0 ∨ lam₀ ≠ 0) ∧
      0 ≤ lam₀ ∧
      (∀ v ∈ R_cone, 0 ≤ inner ℝ ψ v + lam₀ *
        supportFun (TauCeti.subdifferential (innerₗ E) (fun x ↦ (f x : EReal)) 0) v) ∧
      (∀ w ∈ K_cone, inner ℝ ψ w ≤ 0) := by
  intro E R K f R_cone K_cone ψ lam₀
  have hf_conv : ConvexOn ℝ Set.univ f := ⟨convex_univ, fun x _ z _ a b ha hb _ ↦ by
    change |a * x 0 + b * z 0| + (a * x 1 + b * z 1) ≤ a * (|x 0| + x 1) + b * (|z 0| + z 1)
    have habs : |a * x 0 + b * z 0| ≤ |a * x 0| + |b * z 0| := abs_add_le _ _
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at habs; linarith⟩
  have h0_mem : (0 : E) ∈ R ∩ K := ⟨by simp [R], by simp [K]⟩
  have hmin : ∀ z ∈ R ∩ K ∩ Metric.ball (0 : E) 1, f 0 ≤ f z := fun z ⟨⟨hzR, _⟩, _⟩ ↦ by
    dsimp only [R, f, Set.mem_ofPred_eq] at hzR ⊢; simp only [PiLp.zero_apply, abs_zero, add_zero]
    exact add_nonneg (abs_nonneg (z 0)) (le_trans (sq_nonneg (z 0)) hzR)
  have hR_cone : IsBoltyanskiCone R 0 R_cone := by
    simpa [R, R_cone] using isBoltyanskiCone_parabola_2d 1 one_ne_zero
  have hK_cone : IsBoltyanskiCone K 0 K_cone := by
    convert isBoltyanskiCone_halfplane_2d (-(1 / 2 : ℝ)) 1 using 2 <;>
      (ext x; dsimp only [K, K_cone, Set.mem_ofPred_eq]; constructor <;> intro hx <;> linarith)
  have hSub_comp : IsCompact (TauCeti.subdifferential (innerₗ E) (fun x ↦ (f x : EReal)) 0) :=
    isCompact_subdifferential_innerₗ hf_conv 0
  refine ⟨hf_conv, h0_mem, hmin, hR_cone, hK_cone, Or.inr one_ne_zero, zero_le_one,
    fun v hv ↦ ?_, fun w hw ↦ ?_⟩
  · dsimp only [R_cone, Set.mem_ofPred_eq] at hv
    set s : ℝ := if 0 ≤ v 0 then 1 else -1
    set p : E := WithLp.toLp 2 ![s, 1]
    have hp_mem : p ∈ TauCeti.subdifferential (innerₗ E) (fun x ↦ (f x : EReal)) 0 := by
      rw [TauCeti.mem_subdifferential_coe_iff]; intro z
      rw [innerₗ_apply_apply, inner_euclidean2]; dsimp only [f, p]
      simp only [sub_zero, PiLp.zero_apply, abs_zero, add_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one]
      have hs_abs : |s| ≤ 1 := by by_cases h0 : 0 ≤ v 0 <;> simp [s, h0]
      have hmul : z 0 * s ≤ |z 0| :=
        (le_abs_self _).trans (by rw [abs_mul]; nlinarith [abs_nonneg (z 0)])
      linarith
    have hsup_ge : |v 0| + v 1 ≤
        supportFun (TauCeti.subdifferential (innerₗ E) (fun x ↦ (f x : EReal)) 0) v := by
      have hle := le_supportFun hSub_comp hp_mem v
      rw [inner_euclidean2] at hle; dsimp only [p] at hle
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at hle
      have hsv : s * v 0 = |v 0| := by
        by_cases h0 : 0 ≤ v 0
        · simp [s, h0, abs_of_nonneg h0]
        · simp [s, h0, abs_of_neg (not_le.1 h0)]
      linarith
    rw [inner_euclidean2]; dsimp only [ψ, lam₀]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith [le_abs_self (v 0)]
  · dsimp only [K_cone, K, Set.mem_ofPred_eq] at hw
    rw [inner_euclidean2]; dsimp only [ψ]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith

/-- **Abnormal multiplier witness (`lam₀ = 0`) on `EuclideanSpace ℝ (Fin 2)`**:
for `R = {(x₁, x₂) | x₁² ≤ x₂}`, `K = {(x₁, x₂) | x₂ ≤ -x₁²}`, and `f(x₁, x₂) = x₁`, every
valid Abstract Maximum Principle multiplier `(ψ, lam₀)` at `y = 0` must have `lam₀ = 0`, and
`(ψ, lam₀) = ((0, 1), 0)` satisfies the theorem. -/
theorem abstract_maximum_principle_abnormal_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let R : Set E := {x | x 0 ^ 2 ≤ x 1}
    let K : Set E := {x | x 1 ≤ -(x 0 ^ 2)}
    let f : E → ℝ := fun x ↦ x 0
    let R_cone : Set E := {v | 0 ≤ v 1}
    let K_cone : Set E := {w | w 1 ≤ 0}
    let ψ : E := WithLp.toLp 2 ![0, 1]
    ConvexOn ℝ Set.univ f ∧
      IsBoltyanskiCone R 0 R_cone ∧
      IsBoltyanskiCone K 0 K_cone ∧
      (ψ ≠ 0 ∨ (0 : ℝ) ≠ 0) ∧
      (∀ v ∈ R_cone, 0 ≤ inner ℝ ψ v + (0 : ℝ) *
        supportFun (TauCeti.subdifferential (innerₗ E) (fun x ↦ (f x : EReal)) 0) v) ∧
      (∀ w ∈ K_cone, inner ℝ ψ w ≤ 0) ∧
      (∀ (ψ' : E) (lam₀ : ℝ), 0 ≤ lam₀ →
        (∀ v ∈ R_cone, 0 ≤ inner ℝ ψ' v + lam₀ *
          supportFun (TauCeti.subdifferential (innerₗ E) (fun x ↦ (f x : EReal)) 0) v) →
        (∀ w ∈ K_cone, inner ℝ ψ' w ≤ 0) →
        lam₀ = 0 ∧ ψ' 0 = 0 ∧ 0 ≤ ψ' 1) := by
  intro E R K f R_cone K_cone ψ
  have hf_conv : ConvexOn ℝ Set.univ f :=
    ⟨convex_univ, fun x _ z _ a b _ _ _ ↦ by change a * x 0 + b * z 0 ≤ a * x 0 + b * z 0; rfl⟩
  have hR_cone : IsBoltyanskiCone R 0 R_cone := by
    simpa [R, R_cone] using isBoltyanskiCone_parabola_2d 1 one_ne_zero
  have hK_cone : IsBoltyanskiCone K 0 K_cone := by
    convert isBoltyanskiCone_parabola_2d (-1) (by norm_num) using 2 <;>
      (ext x; dsimp only [K, K_cone, Set.mem_ofPred_eq]; constructor <;> intro hx <;> linarith)
  have hψ_ne : ψ ≠ 0 := fun h0 ↦ by have h1 := congrArg (fun x : E ↦ x 1) h0; simp [ψ] at h1
  refine ⟨hf_conv, hR_cone, hK_cone, Or.inl hψ_ne, fun v hv ↦ ?_, fun w hw ↦ ?_,
    fun ψ' lam₀ hlam₀ hR' hK' ↦ ?_⟩
  · dsimp only [R_cone, Set.mem_ofPred_eq] at hv; rw [inner_euclidean2]; simp [ψ, hv]
  · dsimp only [K_cone, Set.mem_ofPred_eq] at hw; rw [inner_euclidean2]; simp [ψ, hw]
  · have h1 := hK' (WithLp.toLp 2 ![(1 : ℝ), 0]) (by simp [K_cone])
    have h2 := hK' (WithLp.toLp 2 ![(-1 : ℝ), 0]) (by simp [K_cone])
    have h3 := hK' (WithLp.toLp 2 ![(0 : ℝ), -1]) (by simp [K_cone])
    rw [inner_euclidean2] at h1 h2 h3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero,
      zero_add, mul_neg] at h1 h2 h3
    have hψ'0 : ψ' 0 = 0 := by linarith
    have hψ'1 : 0 ≤ ψ' 1 := by linarith
    set e_neg : E := WithLp.toLp 2 ![-1, 0]
    have hSub_ne : (TauCeti.subdifferential (innerₗ E) (fun x ↦ (f x : EReal)) 0).Nonempty :=
      nonempty_subdifferential_innerₗ_of_finiteDimensional hf_conv 0
    have hSub_comp : IsCompact (TauCeti.subdifferential (innerₗ E) (fun x ↦ (f x : EReal)) 0) :=
      isCompact_subdifferential_innerₗ hf_conv 0
    have hsup_le : supportFun (TauCeti.subdifferential (innerₗ E) (fun x ↦ (f x : EReal)) 0)
        e_neg ≤ -1 := by
      rw [supportFun_le_iff hSub_ne hSub_comp (x := e_neg) (b := -1)]
      intro p hp; rw [TauCeti.mem_subdifferential_coe_iff] at hp
      have hpz := hp e_neg; rw [innerₗ_apply_apply, sub_zero, real_inner_comm] at hpz
      have hfz : f e_neg = -1 := by simp [f, e_neg]
      have hf0 : f 0 = 0 := by simp [f]
      linarith
    have h4 := hR' e_neg (by simp [R_cone, e_neg])
    have hinner_neg : inner ℝ ψ' e_neg = 0 := by rw [inner_euclidean2]; simp [e_neg, hψ'0]
    rw [hinner_neg, zero_add] at h4
    have hmul : lam₀ *
        supportFun (TauCeti.subdifferential (innerₗ E) (fun x ↦ (f x : EReal)) 0) e_neg ≤
        lam₀ * (-1) := mul_le_mul_of_nonneg_left hsup_le hlam₀
    exact ⟨le_antisymm (by linarith) hlam₀, hψ'0, hψ'1⟩

/-- **Local metric-ball reachable-set witness**: for `U = ℝ`,
`y_map u = (u / (1 + u⁴), u² (1 - u²) / (1 + u⁶))`, `K = ℝ × (-∞, 0]`, and `f(x₁, x₂) = x₁`,
`u = 0` is NOT a state-space local minimizer on `(Set.range y_map) ∩ K` (as `u → -∞`,
`y_map u → 0` inside `K` with `f(y_map u) < 0`), yet `u_star = 0` IS a metric-ball local
minimizer on `Metric.ball (0 : ℝ) 1` with `IsBoltyanskiCone (y_map '' Metric.ball 0 1) 0 (ℝ × {0})`
and Abstract Maximum Principle multiplier `(ψ, lam₀) = ((0, 1), 0)`. -/
theorem abstract_maximum_principle_local_reachable_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let y_map : ℝ → E := fun u ↦
      WithLp.toLp 2 ![u / (1 + u ^ 4), u ^ 2 * (1 - u ^ 2) / (1 + u ^ 6)]
    let K : Set E := {x | x 1 ≤ 0}
    let f : E → ℝ := fun x ↦ x 0
    let R_cone : Set E := {v | v 1 = 0}
    let K_cone : Set E := K
    (∀ r > 0, ∃ u : ℝ, y_map u ∈ K ∧ y_map u ∈ Metric.ball (0 : E) r ∧ f (y_map u) < f 0) ∧
      (∀ u ∈ Metric.ball (0 : ℝ) 1, y_map u ∈ K → f (y_map 0) ≤ f (y_map u)) ∧
      IsBoltyanskiCone (y_map '' Metric.ball (0 : ℝ) 1) (y_map 0) R_cone ∧
      IsBoltyanskiCone K (y_map 0) K_cone := by
  intro E y_map K f R_cone K_cone
  have hy0 : y_map 0 = 0 := by ext i; fin_cases i <;> simp [y_map]
  have hp4 : ∀ u : ℝ, 0 < 1 + u ^ 4 := fun u ↦ by nlinarith [sq_nonneg (u ^ 2)]
  have hp6 : ∀ u : ℝ, 0 < 1 + u ^ 6 := fun u ↦ by nlinarith [sq_nonneg (u ^ 3)]
  refine ⟨fun r hr ↦ ?_, fun u hu huK ↦ ?_, ?_, ?_⟩
  · set u : ℝ := -max 2 (3 / r)
    have hu_neg_le : max 2 (3 / r) ≤ -u := by simp [u]
    have hu_ge2 : (2 : ℝ) ≤ -u := (le_max_left _ _).trans hu_neg_le
    have hu_ger : 3 / r ≤ -u := (le_max_right _ _).trans hu_neg_le
    have hu_neg : u < 0 := by linarith
    have hu_sq : 4 ≤ u ^ 2 := by nlinarith
    have hden4 : (0 : ℝ) < 1 + u ^ 4 := hp4 u
    have hden6 : (0 : ℝ) < 1 + u ^ 6 := hp6 u
    refine ⟨u, ?_, ?_, ?_⟩
    · simp only [K, y_map, Set.mem_ofPred_eq, Matrix.cons_val_one]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg u) (by linarith)) hden6.le
    · rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [y_map, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      have hcoord0 : |u / (1 + u ^ 4)| ≤ 1 / (-u) := by
        rw [abs_div, abs_of_pos hden4, abs_of_neg hu_neg, div_le_div_iff₀ hden4 (by linarith)]
        have h1 : (-u) ^ 2 ≤ (-u) ^ 4 := by nlinarith
        have h2 : (-u) ^ 4 = u ^ 4 := by ring
        nlinarith
      have hcoord1 : |u ^ 2 * (1 - u ^ 2) / (1 + u ^ 6)| ≤ 1 / (-u) := by
        rw [abs_div, abs_of_pos hden6, abs_mul, abs_sq, abs_of_neg (by linarith : 1 - u ^ 2 < 0),
          div_le_div_iff₀ hden6 (by linarith)]
        have h3 : (-u) ^ 3 ≤ (-u) ^ 5 := by nlinarith
        have h4 : (-u) ^ 6 = u ^ 6 := by ring
        have h5 : (-u) ^ 5 = -(u ^ 5) := by ring
        nlinarith
      have hinv_r : 1 / (-u) ≤ r / 3 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        have hmul := mul_le_mul_of_nonneg_right hu_ger hr.le
        rw [div_mul_cancel₀ _ hr.ne'] at hmul; linarith
      have ha : (u / (1 + u ^ 4)) ^ 2 ≤ (r / 3) ^ 2 := by
        rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (u / (1 + u ^ 4))]) (hcoord0.trans hinv_r)
      have hb : (u ^ 2 * (1 - u ^ 2) / (1 + u ^ 6)) ^ 2 ≤ (r / 3) ^ 2 := by
        rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (u ^ 2 * (1 - u ^ 2) / (1 + u ^ 6))])
          (hcoord1.trans hinv_r)
      calc √((u / (1 + u ^ 4)) ^ 2 + (u ^ 2 * (1 - u ^ 2) / (1 + u ^ 6)) ^ 2)
          ≤ √((r / 3) ^ 2 + (r / 3) ^ 2) := Real.sqrt_le_sqrt (by linarith)
        _ < r := (Real.sqrt_lt' hr).2 (by nlinarith [sq_pos_of_pos hr])
    · simp only [f, y_map, Matrix.cons_val_zero, PiLp.zero_apply]
      exact div_neg_of_neg_of_pos hu_neg hden4
  · rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hu
    simp only [K, y_map, Set.mem_ofPred_eq, Matrix.cons_val_one] at huK
    have hu_sq_lt : u ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
    have hden6 : (0 : ℝ) < 1 + u ^ 6 := hp6 u
    have hnum_le : u ^ 2 * (1 - u ^ 2) ≤ 0 := (div_nonpos_iff.1 huK).elim
      (fun h ↦ absurd hden6 h.2.not_gt) (fun h ↦ h.1)
    have hu0 : u = 0 := by
      by_contra hne
      have hpos : 0 < u ^ 2 * (1 - u ^ 2) := mul_pos (sq_pos_of_ne_zero hne) (by linarith)
      linarith
    simp [hu0]
  · let L : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] E :=
      { toFun := fun c ↦ WithLp.toLp 2 ![c 0, 0]
        map_add' := fun c₁ c₂ ↦ by
          ext i; fin_cases i
          · change (WithLp.toLp 2 ![(c₁ + c₂) 0, 0]) 0 =
              (WithLp.toLp 2 ![c₁ 0, 0] + WithLp.toLp 2 ![c₂ 0, 0]) 0
            rw [PiLp.add_apply]; rfl
          · change (WithLp.toLp 2 ![(c₁ + c₂) 0, 0]) 1 =
              (WithLp.toLp 2 ![c₁ 0, 0] + WithLp.toLp 2 ![c₂ 0, 0]) 1
            rw [PiLp.add_apply]; simp
        map_smul' := fun r c ↦ by
          ext i; fin_cases i
          · change (WithLp.toLp 2 ![(r • c) 0, 0]) 0 =
              ((RingHom.id ℝ) r • WithLp.toLp 2 ![c 0, 0]) 0
            rw [PiLp.smul_apply]; rfl
          · change (WithLp.toLp 2 ![(r • c) 0, 0]) 1 =
              ((RingHom.id ℝ) r • WithLp.toLp 2 ![c 0, 0]) 1
            rw [PiLp.smul_apply]; simp }
    have hL_img : R_cone = L '' Set.univ := by
      ext v; simp only [R_cone, Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and, L]
      refine ⟨fun hv ↦ ⟨WithLp.toLp 2 ![v 0], by
        apply WithLp.ofLp_injective; ext i; fin_cases i <;> simp [hv]⟩,
        fun ⟨c, hc⟩ ↦ by simp [← hc]⟩
    let V : EuclideanSpace ℝ (Fin 1) → ℝ := fun c ↦ c 0
    have hV_cont : Continuous V := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
    have hy_map_cont : Continuous y_map := continuous_euclidean2_mk
      (continuous_id.div (continuous_const.add (continuous_id.pow 4)) (fun u ↦ (hp4 u).ne'))
      (((continuous_id.pow 2).mul (continuous_const.sub (continuous_id.pow 2))).div
        (continuous_const.add (continuous_id.pow 6)) (fun u ↦ (hp6 u).ne'))
    rw [hL_img]
    refine isBoltyanskiCone_image_ball_of_variation zero_lt_one zero_lt_one Set.univ_nonempty
      convex_univ (fun _ _ _ _ ↦ Set.mem_univ _) L zero_lt_one rfl
      hV_cont.continuousAt (hy_map_cont.comp hV_cont).continuousOn
      (isLittleO_nhdsWithin_of_forall_pos_amp fun ε hε ↦ ⟨min (ε / 2) 1,
        lt_min (half_pos hε) zero_lt_one, fun c ⟨_, hc_ball⟩ ↦ ?_⟩)
    rw [Metric.mem_ball, dist_zero_right] at hc_ball
    set s : ℝ := c 0
    have hs_norm : |s| = ‖c‖ := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
      change |c 0| = √(‖c 0‖ ^ 2); rw [Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
    have hs_le_one : |s| ≤ 1 := by rw [hs_norm]; exact hc_ball.le.trans (min_le_right _ _)
    have hs_sq_le : s ^ 2 ≤ 1 := by obtain ⟨hlo, hhi⟩ := abs_le.1 hs_le_one; nlinarith
    have hs_sq_nn : 0 ≤ s ^ 2 := sq_nonneg s
    have hden4 : (0 : ℝ) < 1 + s ^ 4 := hp4 s
    have hden6 : (0 : ℝ) < 1 + s ^ 6 := hp6 s
    have hdiff : y_map (V c) - (y_map 0 + L c) =
        WithLp.toLp 2 ![-(s ^ 5) / (1 + s ^ 4), s ^ 2 * (1 - s ^ 2) / (1 + s ^ 6)] := by
      ext i; fin_cases i
      · change (y_map (V c) - (y_map 0 + L c)) 0 = -(s ^ 5) / (1 + s ^ 4)
        rw [PiLp.sub_apply, PiLp.add_apply]; simp only [y_map, V, L, Matrix.cons_val_zero]
        change s / (1 + s ^ 4) - (0 / (1 + 0 ^ 4) + s) = -(s ^ 5) / (1 + s ^ 4)
        field_simp [hden4.ne']; ring
      · change (y_map (V c) - (y_map 0 + L c)) 1 = s ^ 2 * (1 - s ^ 2) / (1 + s ^ 6)
        rw [PiLp.sub_apply, PiLp.add_apply]; simp only [y_map, V, L, Matrix.cons_val_one]
        change s ^ 2 * (1 - s ^ 2) / (1 + s ^ 6) - (0 ^ 2 * (1 - 0 ^ 2) / (1 + 0 ^ 6) + 0) =
          s ^ 2 * (1 - s ^ 2) / (1 + s ^ 6)
        ring
    have h1 : |-(s ^ 5) / (1 + s ^ 4)| ≤ s ^ 2 := by
      rw [abs_div, abs_neg, abs_of_pos hden4, abs_pow, ← sq_abs]
      have hpow : |s| ^ 5 ≤ |s| ^ 2 := by
        have h3 : |s| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg s) hs_le_one
        nlinarith [sq_nonneg |s|]
      exact (div_le_self (pow_nonneg (abs_nonneg s) 5) (by linarith [sq_nonneg (s ^ 2)])).trans hpow
    have h2 : |s ^ 2 * (1 - s ^ 2) / (1 + s ^ 6)| ≤ s ^ 2 := by
      rw [abs_div, abs_of_pos hden6, abs_mul, abs_sq]
      have habs1 : |1 - s ^ 2| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      have hmul : s ^ 2 * |1 - s ^ 2| ≤ s ^ 2 := by
        simpa using mul_le_mul_of_nonneg_left habs1 hs_sq_nn
      exact (div_le_self (mul_nonneg hs_sq_nn (abs_nonneg _))
        (by nlinarith [sq_nonneg (s ^ 3)])).trans hmul
    rw [hdiff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    have ha : (-(s ^ 5) / (1 + s ^ 4)) ^ 2 ≤ (s ^ 2) ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (-(s ^ 5) / (1 + s ^ 4))]) h1
    have hb : (s ^ 2 * (1 - s ^ 2) / (1 + s ^ 6)) ^ 2 ≤ (s ^ 2) ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (s ^ 2 * (1 - s ^ 2) / (1 + s ^ 6))]) h2
    have hsqrt_le : √((-(s ^ 5) / (1 + s ^ 4)) ^ 2 +
        (s ^ 2 * (1 - s ^ 2) / (1 + s ^ 6)) ^ 2) ≤ 2 * s ^ 2 := by
      calc √((-(s ^ 5) / (1 + s ^ 4)) ^ 2 + (s ^ 2 * (1 - s ^ 2) / (1 + s ^ 6)) ^ 2)
          ≤ √((2 * s ^ 2) ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (s ^ 2)])
        _ = 2 * s ^ 2 := Real.sqrt_sq (by positivity)
    have h2c : 2 * s ^ 2 ≤ ε * ‖c‖ := by
      rw [← sq_abs, hs_norm, sq]
      calc 2 * (‖c‖ * ‖c‖)
          ≤ 2 * ((ε / 2) * ‖c‖) := by
            gcongr
            exact hc_ball.le.trans (min_le_left _ _)
        _ = ε * ‖c‖ := by ring
    exact hsqrt_le.trans h2c
  · rw [hy0]; change IsBoltyanskiCone K 0 K
    convert isBoltyanskiCone_halfplane_2d 0 1 using 2 <;>
      (ext x; dsimp only [K, Set.mem_ofPred_eq]; simp)

end Witnesses

end Optimization

end
