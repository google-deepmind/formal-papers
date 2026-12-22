/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
public import PaperLib.Optimization.VariationalAnalysis.InnerTangentCone
public import PaperLib.Optimization.VariationalAnalysis.WeakStarCone

import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Banach-Space Clarke Tangent Cones, Normal Cones, Calculus, and Hiriart-Urruty Rule

Banach- and seminormed-space Clarke variational geometry and nonsmooth calculus:

1. **Dual polar cones and bipolar theorem**: `dualPolarCone`, cone and weak-* closure properties,
   and bipolar characterization `mem_of_forall_mem_dualPolarCone_nonpos` for closed convex cones.
2. **Distance Clarke tangent cones and dual Clarke normal cones**: `distClarkeTangentCone` (guarded
   against Mathlib's totalized `Metric.infDist _ ∅ = 0`), inclusions into `innerTangentCone` and
   `posTangentConeAt`, convex equality, joint USC of `clarkeDirDeriv`, convex tangent LSC, and
   `dualClarkeNormalCone` with weak-* closedness and convex exactness.
3. **Banach-space Clarke calculus, exact penalization, and Hiriart-Urruty rule**: weak-* compactness
   of `clarkeSubdiff`, local Lipschitz combinators, shifted-norm subdifferential, sum and finite
   supremum (`Finset.sup'`) rules, exact penalization Fermat rule, interior constraint drop, and
   Hiriart-Urruty's intersection rule under Clarke Slater CQ.
4. **Concrete witnesses**: positive/negative witnesses on `Set.Ici 0`, non-vacuity for
   `clarkeSubdiff_sup'_subset` on `x ↦ max x (-2 * x)`, and failure without Slater CQ on `x ^ 2`.

## Main declarations

- `PaperLib.VariationalAnalysis.dualPolarCone`,
  `PaperLib.VariationalAnalysis.weakStarClosure_dualPolarCone`,
  `PaperLib.VariationalAnalysis.mem_of_forall_mem_dualPolarCone_nonpos`.
- `PaperLib.VariationalAnalysis.distClarkeTangentCone`,
  `PaperLib.VariationalAnalysis.convex_distClarkeTangentCone`,
  `PaperLib.VariationalAnalysis.isClosed_distClarkeTangentCone`,
  `PaperLib.VariationalAnalysis.distClarkeTangentCone_subset_innerTangentCone`,
  `PaperLib.VariationalAnalysis.distClarkeTangentCone_subset_posTangentConeAt`,
  `PaperLib.VariationalAnalysis.distClarkeTangentCone_eq_posTangentConeAt_of_convex`,
  `PaperLib.VariationalAnalysis.IsLocallyLipschitzWithAt.eventually_toReal_clarkeDirDeriv_lt`,
  `PaperLib.VariationalAnalysis.IsLocallyLipschitzAt.eventually_clarkeDirDeriv_lt`,
  `PaperLib.VariationalAnalysis.eventually_exists_mem_distClarkeTangentCone_lt_of_convex`,
  and (in `PaperLib.VariationalAnalysis`)
  `eventually_exists_distClarkeTangentCone_clarkeDirDeriv_lt_of_convex`,
  `PaperLib.VariationalAnalysis.dualClarkeNormalCone`,
  `PaperLib.VariationalAnalysis.isClosed_preimage_toStrongDual_dualClarkeNormalCone`,
  `PaperLib.VariationalAnalysis.mem_dualClarkeNormalCone_iff_of_convex`.
- `PaperLib.VariationalAnalysis.isCompact_toWeakDual_clarkeSubdiff`,
  `PaperLib.VariationalAnalysis.isClosed_preimage_toStrongDual_clarkeSubdiff`,
  `PaperLib.VariationalAnalysis.weakStarClosure_clarkeSubdiff`,
  `PaperLib.VariationalAnalysis.clarkeSubdiff_norm_sub_self`,
  `PaperLib.VariationalAnalysis.clarkeSubdiff_smul_norm_sub_self`,
  `PaperLib.VariationalAnalysis.clarkeSubdiff_add_subset`,
  `PaperLib.VariationalAnalysis.clarkeSubdiff_finset_sum_subset`,
  `PaperLib.VariationalAnalysis.clarkeSubdiff_sup'_subset`,
  `PaperLib.VariationalAnalysis.zero_mem_clarkeSubdiff_add_dualClarkeNormalCone_of_isLocalMinOn`,
  `PaperLib.VariationalAnalysis.dualClarkeNormalCone_inter_le_zero_eq_of_lt`,
  `PaperLib.VariationalAnalysis.dualClarkeNormalCone_inter_le_zero_subset`.
- `PaperLib.VariationalAnalysis.one_mem_distClarkeTangentCone_Ici_zero`,
  `PaperLib.VariationalAnalysis.neg_one_notMem_distClarkeTangentCone_Ici_zero`,
  `PaperLib.VariationalAnalysis.distClarkeTangentCone_Ici_zero`,
  `PaperLib.VariationalAnalysis.neg_id_mem_dualClarkeNormalCone_Ici_zero`,
  `PaperLib.VariationalAnalysis.id_notMem_dualClarkeNormalCone_Ici_zero`,
  `PaperLib.VariationalAnalysis.clarkeSubdiff_max_linear_zero`,
  `PaperLib.VariationalAnalysis.exists_weights_clarkeSubdiff_max_linear_zero`,
  `PaperLib.VariationalAnalysis.not_exists_slater_sq_zero`,
  `PaperLib.VariationalAnalysis.not_dualClarkeNormalCone_inter_sq_le_zero_subset`.

## References

* Ta Quang Son, Nguyen Van Tuyen, Ching-Feng Wen, *Optimality conditions for approximate Pareto
  solutions of a nonsmooth vector optimization problem with an infinite number of constraints*,
  arXiv:1808.10100 (2018) (source licensed under CC BY 4.0).
-/

open Filter Set VariationalAnalysis
open scoped Topology NNReal Pointwise

namespace PaperLib.VariationalAnalysis

private lemma limsup_comp_le_of_tendsto {α β : Type*} {l : Filter α} {l' : Filter β} {Φ : α → β}
    (hΦ : Tendsto Φ l l') (g : β → EReal) :
    Filter.limsup (fun x ↦ g (Φ x)) l ≤ Filter.limsup g l' := by
  rw [Filter.limsup_eq, Filter.limsup_eq]; exact sInf_le_sInf fun _ ha ↦ hΦ.eventually ha

private lemma ereal_le_limsup_of_eventually_le {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {a : EReal} (h : ∀ᶠ x in l, a ≤ u x) : a ≤ Filter.limsup u l := by
  refine le_of_eq_of_le (Filter.limsup_const (f := l) a).symm ?_
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hb ↦ (h.and hb).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

private lemma ereal_limsup_le_of_eventually_le {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {b : EReal} (h : ∀ᶠ x in l, u x ≤ b) : Filter.limsup u l ≤ b := by
  refine le_of_le_of_eq ?_ (Filter.limsup_const (f := l) b)
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hc ↦ (h.and hc).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

private lemma limsup_slice_le_clarkeDirDeriv {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → ℝ) (x v : E) :
    Filter.limsup (fun t : ℝ ↦ (((f (x + t • v) - f x) / t : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) ≤
      clarkeDirDeriv f x v := by
  rw [clarkeDirDeriv_def]
  exact limsup_comp_le_of_tendsto (tendsto_const_nhds.prodMk tendsto_id)
    (fun p : E × ℝ ↦ (((f (p.1 + p.2 • v) - f p.1) / p.2 : ℝ) : EReal))

private lemma isLocallyLipschitzWithAt_infDist {E : Type*} [SeminormedAddCommGroup E]
    (S : Set E) (x : E) : IsLocallyLipschitzWithAt 1 (fun z : E ↦ Metric.infDist z S) x :=
  (isLocallyLipschitzWithAt_iff).2 ⟨zero_le_one, Set.univ, univ_mem, fun y _ z _ ↦ by
    simpa [one_mul, dist_eq_norm, Real.dist_eq] using
      (Metric.lipschitz_infDist_pt S).dist_le_mul y z⟩

private lemma clarkeDirDeriv_congr_nhds {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (hfg : f =ᶠ[𝓝 x] g) (v : E) :
    clarkeDirDeriv f x v = clarkeDirDeriv g x v := by
  have h1 : ∀ᶠ p : E × ℝ in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ), f p.1 = g p.1 := tendsto_fst.eventually hfg
  have hcont : Continuous (fun p : E × ℝ ↦ p.1 + p.2 • v) :=
    continuous_fst.add (continuous_snd.smul continuous_const)
  have htend : Tendsto (fun p : E × ℝ ↦ p.1 + p.2 • v) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have hlim : Tendsto (fun p : E × ℝ ↦ p.1 + p.2 • v) (𝓝 (x, (0 : ℝ))) (𝓝 x) := by
      simpa using hcont.tendsto (x, (0 : ℝ))
    exact hlim.mono_left (by rw [nhds_prod_eq]; exact prod_mono_right _ nhdsWithin_le_nhds)
  rw [clarkeDirDeriv_def, clarkeDirDeriv_def]
  exact Filter.limsup_congr <| (h1.and (htend.eventually hfg)).mono fun p ⟨hp1, hp2⟩ ↦ by
    rw [hp1, hp2]

end PaperLib.VariationalAnalysis

public section

namespace PaperLib.VariationalAnalysis

/-! ### Section 1: Dual Polar Cone and Bipolar Theorem -/

section DualPolarCone

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The dual polar cone `A° = {ξ ∈ E^* | ∀ x ∈ A, ξ x ≤ 0}` of a set `A : Set E`. -/
@[expose] def dualPolarCone (A : Set E) : Set (StrongDual ℝ E) := {ξ | ∀ x ∈ A, ξ x ≤ 0}

/-- Definitional unfolding of `PaperLib.VariationalAnalysis.dualPolarCone`. -/
theorem dualPolarCone_def (A : Set E) :
    dualPolarCone A = {ξ : StrongDual ℝ E | ∀ x ∈ A, ξ x ≤ 0} := rfl

/-- Membership characterization for `PaperLib.VariationalAnalysis.dualPolarCone`. -/
@[grind =] theorem mem_dualPolarCone_iff {A : Set E} {ξ : StrongDual ℝ E} :
    ξ ∈ dualPolarCone A ↔ ∀ x ∈ A, ξ x ≤ 0 := Iff.rfl

/-- The zero functional belongs to `dualPolarCone A`. -/
theorem zero_mem_dualPolarCone (A : Set E) : (0 : StrongDual ℝ E) ∈ dualPolarCone A :=
  fun _ _ ↦ le_rfl

/-- `dualPolarCone A` is closed under addition. -/
theorem add_mem_dualPolarCone {A : Set E} {ξ₁ ξ₂ : StrongDual ℝ E}
    (h₁ : ξ₁ ∈ dualPolarCone A) (h₂ : ξ₂ ∈ dualPolarCone A) : ξ₁ + ξ₂ ∈ dualPolarCone A :=
  fun x hx ↦ add_nonpos (h₁ x hx) (h₂ x hx)

/-- `dualPolarCone A` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_dualPolarCone {A : Set E} {c : ℝ} {ξ : StrongDual ℝ E}
    (hc : 0 ≤ c) (hξ : ξ ∈ dualPolarCone A) : c • ξ ∈ dualPolarCone A :=
  fun x hx ↦ mul_nonpos_of_nonneg_of_nonpos hc (hξ x hx)

/-- `dualPolarCone A` is convex. -/
theorem convex_dualPolarCone (A : Set E) : Convex ℝ (dualPolarCone A) :=
  fun _ h₁ _ h₂ _ _ ha hb _ ↦
    add_mem_dualPolarCone (smul_mem_dualPolarCone ha h₁) (smul_mem_dualPolarCone hb h₂)

/-- The preimage of `dualPolarCone A` in `WeakDual ℝ E` is weak-* closed. -/
theorem isClosed_preimage_toStrongDual_dualPolarCone (A : Set E) :
    IsClosed ((WeakDual.toStrongDual (𝕜 := ℝ) (E := E)) ⁻¹' dualPolarCone A) := by
  have heq : (WeakDual.toStrongDual (𝕜 := ℝ) (E := E)) ⁻¹' dualPolarCone A =
      ⋂ x ∈ A, {η : WeakDual ℝ E | η x ≤ 0} := by
    ext η; simp [mem_dualPolarCone_iff, WeakDual.toStrongDual_apply]
  rw [heq]
  exact isClosed_biInter fun x _ ↦
    isClosed_Iic.preimage (WeakDual.continuous_eval continuous_id x)

/-- `dualPolarCone A` is norm-closed in `StrongDual ℝ E`. -/
theorem isClosed_dualPolarCone (A : Set E) : IsClosed (dualPolarCone A) :=
  (isClosed_preimage_toStrongDual_dualPolarCone A).preimage NormedSpace.Dual.toWeakDual_continuous

/-- `dualPolarCone A` equals its weak-* closure. -/
theorem weakStarClosure_dualPolarCone (A : Set E) :
    weakStarClosure (dualPolarCone A) = dualPolarCone A :=
  weakStarClosure_eq_self_of_isClosed (isClosed_preimage_toStrongDual_dualPolarCone A)

/-- `dualPolarCone` is antitone with respect to set inclusion. -/
theorem dualPolarCone_anti {A B : Set E} (hAB : A ⊆ B) : dualPolarCone B ⊆ dualPolarCone A :=
  fun _ hξ x hx ↦ hξ x (hAB hx)

/-- Taking the closure of `A` does not change `dualPolarCone A`. -/
theorem dualPolarCone_closure (A : Set E) : dualPolarCone (closure A) = dualPolarCone A :=
  Subset.antisymm (dualPolarCone_anti subset_closure) fun ξ hξ _ hx ↦
    closure_minimal hξ (isClosed_Iic.preimage ξ.continuous) hx

/-- **Bipolar theorem for closed convex cones**: if `K` is a closed convex cone containing `0`,
and `ξ v ≤ 0` for every `ξ ∈ dualPolarCone K`, then `v ∈ K`. -/
theorem mem_of_forall_mem_dualPolarCone_nonpos {K : Set E} (h0 : (0 : E) ∈ K)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hK_cone : ∀ c : ℝ, 0 ≤ c → ∀ w ∈ K, c • w ∈ K) {v : E}
    (hv : ∀ ξ ∈ dualPolarCone K, ξ v ≤ 0) : v ∈ K := by
  by_contra hv_notMem
  obtain ⟨ξ, u, hK_lt, hv_gt⟩ := geometric_hahn_banach_closed_point hK_conv hK_closed hv_notMem
  have hu_pos : 0 < u := by simpa using hK_lt 0 h0
  have hξ_polar : ξ ∈ dualPolarCone K := fun w hw ↦ by
    by_contra hpos; push Not at hpos
    have hlt := hK_lt ((u / ξ w) • w) (hK_cone (u / ξ w) (div_nonneg hu_pos.le hpos.le) w hw)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at hlt; exact lt_irrefl u hlt
  linarith [hv ξ hξ_polar]

end DualPolarCone

/-! ### Section 2: Distance Clarke Tangent Cone and Dual Clarke Normal Cone -/

section DistClarkeTangentCone

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The distance-based Clarke tangent cone `T_C(S, x)`: directions `v` with `x ∈ closure S` and
`(infDist · S)°(x; v) = 0`. Guards against Mathlib's totalized `Metric.infDist _ ∅ = 0`. -/
@[expose] def distClarkeTangentCone (S : Set E) (x : E) : Set E :=
  {v : E | x ∈ closure S ∧ clarkeDirDeriv (fun y : E ↦ Metric.infDist y S) x v = 0}

/-- Definitional unfolding of `PaperLib.VariationalAnalysis.distClarkeTangentCone`. -/
theorem distClarkeTangentCone_def (S : Set E) (x : E) :
    distClarkeTangentCone S x =
      {v : E | x ∈ closure S ∧ clarkeDirDeriv (fun y : E ↦ Metric.infDist y S) x v = 0} := rfl

/-- Membership characterization for `PaperLib.VariationalAnalysis.distClarkeTangentCone`. -/
@[simp, grind =] theorem mem_distClarkeTangentCone_iff {S : Set E} {x v : E} :
    v ∈ distClarkeTangentCone S x ↔
      x ∈ closure S ∧ clarkeDirDeriv (fun y : E ↦ Metric.infDist y S) x v = 0 := Iff.rfl

/-- Any element of `distClarkeTangentCone S x` forces `x ∈ closure S`. -/
theorem mem_closure_of_mem_distClarkeTangentCone {S : Set E} {x v : E}
    (hv : v ∈ distClarkeTangentCone S x) : x ∈ closure S := hv.1

/-- The distance Clarke tangent cone to the empty set is empty. -/
theorem distClarkeTangentCone_empty (x : E) : distClarkeTangentCone (∅ : Set E) x = ∅ := by
  ext v; simp

/-- Outside `closure S`, `distClarkeTangentCone S x` is empty. -/
theorem distClarkeTangentCone_of_notMem_closure {S : Set E} {x : E} (hx : x ∉ closure S) :
    distClarkeTangentCone S x = ∅ := by ext v; simp [hx]

/-- Zero belongs to `distClarkeTangentCone S x` if and only if `x ∈ closure S`. -/
theorem zero_mem_distClarkeTangentCone_iff {S : Set E} {x : E} :
    (0 : E) ∈ distClarkeTangentCone S x ↔ x ∈ closure S := by simp [clarkeDirDeriv_zero_right]

/-- Replacing `S` by `closure S` does not change `distClarkeTangentCone S x`. -/
theorem distClarkeTangentCone_closure (S : Set E) (x : E) :
    distClarkeTangentCone (closure S) x = distClarkeTangentCone S x := by
  ext v; simp [Metric.infDist_closure]

/-- At `x ∈ closure S`, `(infDist · S)°(x; v) ≥ 0` in every direction `v`. -/
theorem nonneg_clarkeDirDeriv_infDist_of_mem_closure {S : Set E} {x : E}
    (hx : x ∈ closure S) (v : E) :
    0 ≤ clarkeDirDeriv (fun y : E ↦ Metric.infDist y S) x v := by
  refine le_trans ?_ (limsup_slice_le_clarkeDirDeriv (fun y : E ↦ Metric.infDist y S) x v)
  refine ereal_le_limsup_of_eventually_le ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  rw [Metric.infDist_zero_of_mem_closure hx, sub_zero, EReal.coe_nonneg]
  exact div_nonneg Metric.infDist_nonneg ht.le

/-- At `x ∈ closure S`, `v ∈ distClarkeTangentCone S x` iff `(infDist · S)°(x; v) ≤ 0`. -/
theorem mem_distClarkeTangentCone_iff_le_zero {S : Set E} {x : E} (hx : x ∈ closure S) {v : E} :
    v ∈ distClarkeTangentCone S x ↔
      clarkeDirDeriv (fun y : E ↦ Metric.infDist y S) x v ≤ 0 := by
  rw [mem_distClarkeTangentCone_iff, and_iff_right hx]
  exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (nonneg_clarkeDirDeriv_infDist_of_mem_closure hx v)⟩

/-- `distClarkeTangentCone S x` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_distClarkeTangentCone {S : Set E} {x v : E} {c : ℝ} (hc : 0 ≤ c)
    (hv : v ∈ distClarkeTangentCone S x) : c • v ∈ distClarkeTangentCone S x := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rw [zero_smul]; exact zero_mem_distClarkeTangentCone_iff.2 hv.1
  · exact ⟨hv.1, by rw [clarkeDirDeriv_smul_right_of_pos _ x v hc_pos, hv.2, mul_zero]⟩

/-- `distClarkeTangentCone S x` is closed under addition. -/
theorem add_mem_distClarkeTangentCone {S : Set E} {x u v : E}
    (hu : u ∈ distClarkeTangentCone S x) (hv : v ∈ distClarkeTangentCone S x) :
    u + v ∈ distClarkeTangentCone S x := by
  rw [mem_distClarkeTangentCone_iff_le_zero hu.1]
  calc clarkeDirDeriv (fun y : E ↦ Metric.infDist y S) x (u + v)
      ≤ clarkeDirDeriv (fun y : E ↦ Metric.infDist y S) x u +
          clarkeDirDeriv (fun y : E ↦ Metric.infDist y S) x v :=
        (isLocallyLipschitzWithAt_infDist S x).clarkeDirDeriv_add_le u v
    _ = 0 := by rw [hu.2, hv.2, add_zero]

/-- `distClarkeTangentCone S x` is convex. -/
theorem convex_distClarkeTangentCone (S : Set E) (x : E) :
    Convex ℝ (distClarkeTangentCone S x) :=
  fun _ hu _ hv _ _ ha hb _ ↦
    add_mem_distClarkeTangentCone (smul_mem_distClarkeTangentCone ha hu)
      (smul_mem_distClarkeTangentCone hb hv)

/-- `distClarkeTangentCone S x` is closed in `E`. -/
theorem isClosed_distClarkeTangentCone (S : Set E) (x : E) :
    IsClosed (distClarkeTangentCone S x) := by
  by_cases hx : x ∈ closure S
  · let h : E → ℝ := fun v ↦ (clarkeDirDeriv (fun y : E ↦ Metric.infDist y S) x v).toReal
    have hcont : Continuous h := (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ by
      simpa [Real.dist_eq, dist_eq_norm] using
        (isLocallyLipschitzWithAt_infDist S x).abs_toReal_clarkeDirDeriv_sub_le a b).continuous
    have heq : distClarkeTangentCone S x = h ⁻¹' {(0 : ℝ)} := by
      ext v; rw [mem_distClarkeTangentCone_iff, and_iff_right hx, mem_preimage, mem_singleton_iff]
      have hcoe := (isLocallyLipschitzWithAt_infDist S x).coe_toReal_clarkeDirDeriv v
      exact ⟨fun h0 ↦ by dsimp [h]; rw [h0, EReal.toReal_zero],
        fun h0 ↦ by dsimp [h] at h0; rw [← hcoe, h0, EReal.coe_zero]⟩
    exact heq ▸ isClosed_singleton.preimage hcont
  · rw [distClarkeTangentCone_of_notMem_closure hx]; exact isClosed_empty

/-- Every distance Clarke tangent vector belongs to the inner (adjacent) tangent cone. -/
theorem distClarkeTangentCone_subset_innerTangentCone (S : Set E) (x : E) :
    distClarkeTangentCone S x ⊆ innerTangentCone S x := by
  intro v ⟨hx, hv⟩
  refine (mem_innerTangentCone_iff).2 ⟨hx, Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩
  have hlt : Filter.limsup
      (fun t : ℝ ↦ (((Metric.infDist (x + t • v) S - Metric.infDist x S) / t : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) < (ε : EReal) := by
    refine (limsup_slice_le_clarkeDirDeriv (fun y : E ↦ Metric.infDist y S) x v).trans_lt ?_
    rw [hv]; exact EReal.coe_pos.2 hε
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), eventually_lt_of_limsup_lt hlt]
    with t ht ht_lt
  have ht_pos : 0 < t := ht
  rw [Metric.infDist_zero_of_mem_closure hx, sub_zero, EReal.coe_lt_coe_iff] at ht_lt
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg Metric.infDist_nonneg ht_pos.le)]

/-- Every distance Clarke tangent vector belongs to Mathlib's positive tangent cone
`posTangentConeAt S x`. -/
theorem distClarkeTangentCone_subset_posTangentConeAt (S : Set E) (x : E) :
    distClarkeTangentCone S x ⊆ posTangentConeAt S x :=
  (distClarkeTangentCone_subset_innerTangentCone S x).trans
    (innerTangentCone_subset_posTangentConeAt S x)

/-- For a convex set `S` and `x, y ∈ S`, the chord `y - x` belongs to `distClarkeTangentCone S x`.
-/
theorem sub_mem_distClarkeTangentCone_of_convex {S : Set E} (hS : Convex ℝ S)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) : y - x ∈ distClarkeTangentCone S x := by
  rw [mem_distClarkeTangentCone_iff_le_zero (subset_closure hx)]
  have hbound : ∀ δ > (0 : ℝ),
      clarkeDirDeriv (fun z : E ↦ Metric.infDist z S) x (y - x) ≤ ((2 * δ : ℝ) : EReal) := by
    intro δ hδ; rw [clarkeDirDeriv_def]; refine ereal_limsup_le_of_eventually_le ?_
    filter_upwards [prod_mem_prod (Metric.ball_mem_nhds x hδ) (Ioo_mem_nhdsGT zero_lt_one)]
      with p ⟨hp_ball, ht0, ht1⟩
    have hzx : ‖p.1 - x‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hp_ball
    obtain ⟨s, hs, hds⟩ := (Metric.infDist_lt_iff ⟨x, hx⟩).1
      (lt_add_of_pos_right (Metric.infDist p.1 S) (mul_pos ht0 hδ))
    have hs' : (1 - p.2) • s + p.2 • y ∈ S :=
      hS hs hy (sub_nonneg.2 ht1.le) ht0.le (sub_add_cancel 1 p.2)
    have hdiff : (p.1 + p.2 • (y - x)) - ((1 - p.2) • s + p.2 • y) =
        (1 - p.2) • (p.1 - s) + p.2 • (p.1 - x) := by module
    have hinf_le : Metric.infDist (p.1 + p.2 • (y - x)) S ≤
        (1 - p.2) * dist p.1 s + p.2 * ‖p.1 - x‖ := by
      refine (Metric.infDist_le_dist_of_mem hs').trans ?_
      rw [dist_eq_norm, hdiff]; refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht1.le),
        Real.norm_of_nonneg ht0.le, dist_eq_norm]
    have h1 : (1 - p.2) * dist p.1 s ≤ Metric.infDist p.1 S + p.2 * δ := by
      calc (1 - p.2) * dist p.1 s
          ≤ (1 - p.2) * (Metric.infDist p.1 S + p.2 * δ) :=
            mul_le_mul_of_nonneg_left hds.le (sub_nonneg.2 ht1.le)
        _ = (1 - p.2) * Metric.infDist p.1 S + (1 - p.2) * (p.2 * δ) := by ring
        _ ≤ Metric.infDist p.1 S + p.2 * δ :=
          add_le_add (mul_le_of_le_one_left Metric.infDist_nonneg (sub_le_self 1 ht0.le))
            (mul_le_of_le_one_left (mul_nonneg ht0.le hδ.le) (sub_le_self 1 ht0.le))
    have h2 : p.2 * ‖p.1 - x‖ ≤ p.2 * δ := mul_le_mul_of_nonneg_left hzx.le ht0.le
    rw [EReal.coe_le_coe_iff, div_le_iff₀ ht0]; linarith
  rw [← (isLocallyLipschitzWithAt_infDist S x).coe_toReal_clarkeDirDeriv (y - x), EReal.coe_nonpos]
  exact le_of_forall_pos_le_add fun ε hε ↦ by
    have h := hbound (ε / 2) (half_pos hε)
    rw [show 2 * (ε / 2) = ε by ring,
      ← (isLocallyLipschitzWithAt_infDist S x).coe_toReal_clarkeDirDeriv (y - x),
      EReal.coe_le_coe_iff] at h
    linarith

/-- For a convex set `S` and `x ∈ S`, `distClarkeTangentCone S x = posTangentConeAt S x`. -/
theorem distClarkeTangentCone_eq_posTangentConeAt_of_convex {S : Set E} (hS : Convex ℝ S)
    {x : E} (hx : x ∈ S) : distClarkeTangentCone S x = posTangentConeAt S x := by
  refine Subset.antisymm (distClarkeTangentCone_subset_posTangentConeAt S x) ?_
  rw [posTangentConeAt_eq_closure_cone_of_convex hS hx]
  refine closure_minimal ?_ (isClosed_distClarkeTangentCone S x)
  rintro _ ⟨t, ht, y, hy, rfl⟩
  exact smul_mem_distClarkeTangentCone ht (sub_mem_distClarkeTangentCone_of_convex hS hx hy)

/-- Joint upper semicontinuity of `(x, d) ↦ (clarkeDirDeriv G x d).toReal` under local
`K`-Lipschitz continuity of `G` at `xBar`. -/
theorem IsLocallyLipschitzWithAt.eventually_toReal_clarkeDirDeriv_lt {K : ℝ} {G : E → ℝ}
    {xBar d₀ : E} {a : ℝ} (hG : IsLocallyLipschitzWithAt K G xBar)
    (hlt : (clarkeDirDeriv G xBar d₀).toReal < a) :
    ∀ᶠ p : E × E in 𝓝 (xBar, d₀), (clarkeDirDeriv G p.1 p.2).toReal < a := by
  rcases (isLocallyLipschitzWithAt_iff).1 hG with ⟨hK, U, hU, hlip⟩
  set r : ℝ := (clarkeDirDeriv G xBar d₀).toReal
  let ε : ℝ := (a - r) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hlt_ereal : clarkeDirDeriv G xBar d₀ < ((r + ε : ℝ) : EReal) := by
    rw [← hG.coe_toReal_clarkeDirDeriv d₀, EReal.coe_lt_coe_iff]; dsimp [r]; linarith
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1
    (eventually_lt_of_limsup_lt (by simpa [clarkeDirDeriv_def] using hlt_ereal))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hP
  rw [nhds_prod_eq]
  filter_upwards [prod_mem_prod (Filter.inter_mem (interior_mem_nhds.2 hU)
      (Metric.ball_mem_nhds xBar (half_pos hδ)))
      (Metric.ball_mem_nhds d₀ (div_pos hε (by positivity : 0 < K + 1)))]
    with ⟨x, d⟩ ⟨⟨hxU, hx_ball⟩, hd_ball⟩
  have hx_lip : IsLocallyLipschitzWithAt K G x :=
    (isLocallyLipschitzWithAt_iff).2 ⟨hK, U, mem_interior_iff_mem_nhds.1 hxU, hlip⟩
  have hsub : Metric.ball x (δ / 2) ⊆ Metric.ball xBar δ := fun y hy ↦ by
    rw [Metric.mem_ball] at hy hx_ball ⊢
    exact (dist_triangle y x xBar).trans_lt ((add_lt_add hy hx_ball).trans_eq (add_halves δ))
  have hdir_le : clarkeDirDeriv G x d₀ ≤ ((r + ε : ℝ) : EReal) := by
    rw [clarkeDirDeriv_def]; refine ereal_limsup_le_of_eventually_le ?_
    filter_upwards [prod_mem_prod (Metric.ball_mem_nhds x (half_pos hδ)) hQ] with q ⟨hq1, hq2⟩
    exact (hPQ (hball (hsub hq1)) hq2).le
  have hd₀_le : (clarkeDirDeriv G x d₀).toReal ≤ r + ε := by
    rwa [← hx_lip.coe_toReal_clarkeDirDeriv d₀, EReal.coe_le_coe_iff] at hdir_le
  have hdiff := (le_abs_self _).trans (hx_lip.abs_toReal_clarkeDirDeriv_sub_le d d₀)
  have hd_dist : ‖d - d₀‖ < ε / (K + 1) := by simpa [Metric.mem_ball, dist_eq_norm] using hd_ball
  have hK_bd : K * ‖d - d₀‖ ≤ ε := (mul_le_mul_of_nonneg_left hd_dist.le hK).trans
    (by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith)
  have ha_eq : r + 3 * ε = a := by dsimp [ε]; ring
  linarith

/-- Joint upper semicontinuity of `clarkeDirDeriv` in `EReal` under `IsLocallyLipschitzAt`. -/
theorem IsLocallyLipschitzAt.eventually_clarkeDirDeriv_lt {G : E → ℝ} {xBar d₀ : E} {a : ℝ}
    (hG : IsLocallyLipschitzAt G xBar) (hlt : clarkeDirDeriv G xBar d₀ < (a : EReal)) :
    ∀ᶠ p : E × E in 𝓝 (xBar, d₀), clarkeDirDeriv G p.1 p.2 < (a : EReal) := by
  obtain ⟨K, hK⟩ := hG
  rcases (isLocallyLipschitzWithAt_iff).1 hK with ⟨hK_nn, U, hU, hlip⟩
  have hlt_real : (clarkeDirDeriv G xBar d₀).toReal < a := by
    rwa [← hK.coe_toReal_clarkeDirDeriv d₀, EReal.coe_lt_coe_iff] at hlt
  have h2 : ∀ᶠ p : E × E in 𝓝 (xBar, d₀), p.1 ∈ interior U := by
    rw [nhds_prod_eq]; exact tendsto_fst.eventually (interior_mem_nhds.2 hU)
  filter_upwards [IsLocallyLipschitzWithAt.eventually_toReal_clarkeDirDeriv_lt hK hlt_real, h2]
    with p hp1 hp2
  have hp_lip : IsLocallyLipschitzWithAt K G p.1 :=
    (isLocallyLipschitzWithAt_iff).2 ⟨hK_nn, U, mem_interior_iff_mem_nhds.1 hp2, hlip⟩
  rwa [← hp_lip.coe_toReal_clarkeDirDeriv p.2, EReal.coe_lt_coe_iff]

/-- Convex lower semicontinuity of strict descent directions in `distClarkeTangentCone Ω`:
if `Ω` is convex, `xBar ∈ Ω`, `G` is locally Lipschitz at `xBar`,
`dBar ∈ distClarkeTangentCone Ω xBar`, and `G°(xBar; dBar) < 0`, then there exists `y ∈ Ω`
such that `y - x ∈ distClarkeTangentCone Ω x` and `G°(x; y - x) < 0` on a `𝓝[Ω] xBar`-nhd. -/
theorem eventually_exists_mem_distClarkeTangentCone_lt_of_convex {Ω : Set E} (hΩ : Convex ℝ Ω)
    {xBar : E} (hxBar : xBar ∈ Ω) {G : E → ℝ} (hG : IsLocallyLipschitzAt G xBar)
    {dBar : E} (hdBar : dBar ∈ distClarkeTangentCone Ω xBar)
    (hlt : clarkeDirDeriv G xBar dBar < 0) :
    ∃ y ∈ Ω, ∀ᶠ x in 𝓝[Ω] xBar,
      y - x ∈ distClarkeTangentCone Ω x ∧ clarkeDirDeriv G x (y - x) < 0 := by
  have hev := IsLocallyLipschitzAt.eventually_clarkeDirDeriv_lt hG (a := 0) (by simpa using hlt)
  rw [nhds_prod_eq] at hev
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1 hev
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.1 hP
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.1 hQ
  have hcl : dBar ∈ closure {v | ∃ t : ℝ, 0 ≤ t ∧ ∃ y ∈ Ω, v = t • (y - xBar)} := by
    rw [distClarkeTangentCone_eq_posTangentConeAt_of_convex hΩ hxBar,
      posTangentConeAt_eq_closure_cone_of_convex hΩ hxBar] at hdBar
    exact hdBar
  obtain ⟨d', ⟨t, ht_nn, y, hyΩ, rfl⟩, hd'_ball⟩ := Metric.mem_closure_iff.1 hcl r₂ hr₂
  have hd'_mem : t • (y - xBar) ∈ Metric.ball dBar r₂ :=
    Metric.mem_ball.2 (dist_comm dBar _ ▸ hd'_ball)
  have ht_pos : 0 < t := by
    refine lt_of_le_of_ne ht_nn ?_
    rintro rfl
    have h0 := hPQ (hball₁ (Metric.mem_ball_self hr₁))
      (hball₂ (by rwa [zero_smul] at hd'_mem))
    dsimp only at h0; rw [clarkeDirDeriv_zero_right] at h0; exact lt_irrefl 0 h0
  refine ⟨y, hyΩ, ?_⟩
  have hcont : Continuous (fun x : E ↦ t • (y - x)) :=
    continuous_const.smul (continuous_const.sub continuous_id)
  have hnhds : ∀ᶠ x in 𝓝 xBar, t • (y - x) ∈ Metric.ball dBar r₂ :=
    (hcont.tendsto xBar).eventually (Metric.isOpen_ball.mem_nhds hd'_mem)
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Filter.inter_mem (Metric.ball_mem_nhds xBar hr₁) hnhds)]
    with x hxΩ ⟨hx_ball, htx_ball⟩
  refine ⟨sub_mem_distClarkeTangentCone_of_convex hΩ hxΩ hyΩ, ?_⟩
  have hlt_t := hPQ (hball₁ hx_ball) (hball₂ htx_ball)
  rw [clarkeDirDeriv_smul_right_of_pos G x (y - x) ht_pos] at hlt_t
  by_contra hnot; push Not at hnot
  exact not_lt_of_ge (mul_nonneg (EReal.coe_nonneg.2 ht_pos.le) hnot) (by simpa using hlt_t)

/-- Corollary of `eventually_exists_mem_distClarkeTangentCone_lt_of_convex`: near `xBar` in `Ω`,
there exists a tangent descent direction `d ∈ distClarkeTangentCone Ω x` with `G°(x; d) < 0`. -/
theorem eventually_exists_distClarkeTangentCone_clarkeDirDeriv_lt_of_convex {Ω : Set E}
    (hΩ : Convex ℝ Ω) {xBar : E} (hxBar : xBar ∈ Ω) {G : E → ℝ} (hG : IsLocallyLipschitzAt G xBar)
    {dBar : E} (hdBar : dBar ∈ distClarkeTangentCone Ω xBar)
    (hlt : clarkeDirDeriv G xBar dBar < 0) :
    ∀ᶠ x in 𝓝[Ω] xBar, ∃ d ∈ distClarkeTangentCone Ω x, clarkeDirDeriv G x d < 0 :=
  let ⟨y, _, hy⟩ := eventually_exists_mem_distClarkeTangentCone_lt_of_convex hΩ hxBar hG hdBar hlt
  hy.mono fun _ h ↦ ⟨y - _, h⟩

/-- The dual Clarke normal cone `N_C(S, x) = {ξ ∈ E^* | x ∈ closure S ∧ ξ ∈ (T_C(S, x))°}`. -/
@[expose] def dualClarkeNormalCone (S : Set E) (x : E) : Set (StrongDual ℝ E) :=
  {ξ | x ∈ closure S ∧ ξ ∈ dualPolarCone (distClarkeTangentCone S x)}

/-- Definitional unfolding of `PaperLib.VariationalAnalysis.dualClarkeNormalCone`. -/
theorem dualClarkeNormalCone_def (S : Set E) (x : E) :
    dualClarkeNormalCone S x =
      {ξ | x ∈ closure S ∧ ξ ∈ dualPolarCone (distClarkeTangentCone S x)} := rfl

/-- Membership characterization for `PaperLib.VariationalAnalysis.dualClarkeNormalCone`. -/
@[simp, grind =] theorem mem_dualClarkeNormalCone_iff {S : Set E} {x : E} {ξ : StrongDual ℝ E} :
    ξ ∈ dualClarkeNormalCone S x ↔
      x ∈ closure S ∧ ξ ∈ dualPolarCone (distClarkeTangentCone S x) := Iff.rfl

/-- Outside `closure S`, `dualClarkeNormalCone S x` is empty. -/
theorem dualClarkeNormalCone_of_notMem_closure {S : Set E} {x : E} (hx : x ∉ closure S) :
    dualClarkeNormalCone S x = ∅ := by ext ξ; simp [hx]

/-- Zero belongs to `dualClarkeNormalCone S x` if and only if `x ∈ closure S`. -/
theorem zero_mem_dualClarkeNormalCone_iff {S : Set E} {x : E} :
    (0 : StrongDual ℝ E) ∈ dualClarkeNormalCone S x ↔ x ∈ closure S := by
  simp [mem_dualPolarCone_iff]

/-- `dualClarkeNormalCone S x` is closed under addition. -/
theorem add_mem_dualClarkeNormalCone {S : Set E} {x : E} {ξ₁ ξ₂ : StrongDual ℝ E}
    (h₁ : ξ₁ ∈ dualClarkeNormalCone S x) (h₂ : ξ₂ ∈ dualClarkeNormalCone S x) :
    ξ₁ + ξ₂ ∈ dualClarkeNormalCone S x := ⟨h₁.1, add_mem_dualPolarCone h₁.2 h₂.2⟩

/-- `dualClarkeNormalCone S x` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_dualClarkeNormalCone {S : Set E} {x : E} {c : ℝ} {ξ : StrongDual ℝ E}
    (hc : 0 ≤ c) (hξ : ξ ∈ dualClarkeNormalCone S x) : c • ξ ∈ dualClarkeNormalCone S x :=
  ⟨hξ.1, smul_mem_dualPolarCone hc hξ.2⟩

/-- `dualClarkeNormalCone S x` is convex. -/
theorem convex_dualClarkeNormalCone (S : Set E) (x : E) :
    Convex ℝ (dualClarkeNormalCone S x) :=
  fun _ h₁ _ h₂ _ _ ha hb _ ↦
    add_mem_dualClarkeNormalCone (smul_mem_dualClarkeNormalCone ha h₁)
      (smul_mem_dualClarkeNormalCone hb h₂)

/-- The preimage of `dualClarkeNormalCone S x` in `WeakDual ℝ E` is weak-* closed. -/
theorem isClosed_preimage_toStrongDual_dualClarkeNormalCone (S : Set E) (x : E) :
    IsClosed ((WeakDual.toStrongDual (𝕜 := ℝ) (E := E)) ⁻¹' dualClarkeNormalCone S x) := by
  by_cases hx : x ∈ closure S
  · have heq : dualClarkeNormalCone S x = dualPolarCone (distClarkeTangentCone S x) := by
      ext ξ; simp [hx]
    rw [heq]; exact isClosed_preimage_toStrongDual_dualPolarCone (distClarkeTangentCone S x)
  · rw [dualClarkeNormalCone_of_notMem_closure hx, preimage_empty]; exact isClosed_empty

/-- `dualClarkeNormalCone S x` is norm-closed in `StrongDual ℝ E`. -/
theorem isClosed_dualClarkeNormalCone (S : Set E) (x : E) :
    IsClosed (dualClarkeNormalCone S x) :=
  (isClosed_preimage_toStrongDual_dualClarkeNormalCone S x).preimage
    NormedSpace.Dual.toWeakDual_continuous

/-- Replacing `S` by `closure S` does not change `dualClarkeNormalCone S x`. -/
theorem dualClarkeNormalCone_closure (S : Set E) (x : E) :
    dualClarkeNormalCone (closure S) x = dualClarkeNormalCone S x := by
  ext ξ; simp [distClarkeTangentCone_closure]

/-- At `x ∈ closure S`, `dualClarkeNormalCone S x = dualPolarCone (distClarkeTangentCone S x)`. -/
theorem dualClarkeNormalCone_eq_dualPolarCone_of_mem_closure {S : Set E} {x : E}
    (hx : x ∈ closure S) :
    dualClarkeNormalCone S x = dualPolarCone (distClarkeTangentCone S x) := by ext ξ; simp [hx]

/-- For a convex set `S` and `x ∈ S`, `ξ ∈ dualClarkeNormalCone S x` iff `ξ (y - x) ≤ 0` for all
`y ∈ S`. -/
theorem mem_dualClarkeNormalCone_iff_of_convex {S : Set E} (hS : Convex ℝ S) {x : E}
    (hx : x ∈ S) {ξ : StrongDual ℝ E} :
    ξ ∈ dualClarkeNormalCone S x ↔ ∀ y ∈ S, ξ (y - x) ≤ 0 := by
  rw [mem_dualClarkeNormalCone_iff, and_iff_right (subset_closure hx), mem_dualPolarCone_iff]
  refine ⟨fun h y hy ↦ h (y - x) (sub_mem_distClarkeTangentCone_of_convex hS hx hy),
    fun h v hv ↦ ?_⟩
  rw [distClarkeTangentCone_eq_posTangentConeAt_of_convex hS hx,
    posTangentConeAt_eq_closure_cone_of_convex hS hx] at hv
  refine (closure_minimal ?_ (isClosed_Iic.preimage ξ.continuous)) hv
  rintro _ ⟨t, ht, y, hy, rfl⟩
  change ξ (t • (y - x)) ≤ 0
  rw [map_smul, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos ht (h y hy)

end DistClarkeTangentCone

/-! ### Section 3: Banach-Space Clarke Calculus, Exact Penalization, and Hiriart-Urruty Rule -/

section SeminormedLip

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Scalar multiplication preserves `IsLocallyLipschitzAt`. -/
theorem isLocallyLipschitzAt_smul {f : E → ℝ} {x : E} (hf : IsLocallyLipschitzAt f x)
    (c : ℝ) : IsLocallyLipschitzAt (c • f) x := by
  obtain ⟨K, hK⟩ := hf
  rcases (isLocallyLipschitzWithAt_iff).1 hK with ⟨hK_nn, U, hU, hlip⟩
  refine (isLocallyLipschitzAt_iff).2 ⟨|c| * K, (isLocallyLipschitzWithAt_iff).2
    ⟨mul_nonneg (abs_nonneg c) hK_nn, U, hU, fun y hy z hz ↦ ?_⟩⟩
  change |c * f y - c * f z| ≤ |c| * K * ‖y - z‖
  rw [← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hlip y hy z hz) (abs_nonneg c)

/-- Difference of two locally Lipschitz functions at `x` is locally Lipschitz at `x`. -/
theorem isLocallyLipschitzAt_sub {f g : E → ℝ} {x : E} (hf : IsLocallyLipschitzAt f x)
    (hg : IsLocallyLipschitzAt g x) : IsLocallyLipschitzAt (f - g) x := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

/-- Finite sums of locally Lipschitz functions at `x` are locally Lipschitz at `x`. -/
theorem isLocallyLipschitzAt_finset_sum {ι : Type*} {s : Finset ι} {f : ι → E → ℝ} {x : E}
    (hf : ∀ i ∈ s, IsLocallyLipschitzAt (f i) x) :
    IsLocallyLipschitzAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact (isLocallyLipschitzAt_iff).2 ⟨0, (isLocallyLipschitzWithAt_iff).2
      ⟨le_rfl, Set.univ, univ_mem, fun y _ z _ ↦ by simp⟩⟩
  | @insert a s ha ih =>
    have hsum : (fun y ↦ ∑ i ∈ insert a s, f i y) = f a + fun y ↦ ∑ i ∈ s, f i y := by
      ext y; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Finite nonempty suprema of locally Lipschitz functions at `x` are locally Lipschitz at `x`. -/
theorem isLocallyLipschitzAt_finset_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {φ : ι → E → ℝ} {x : E} (hφ : ∀ i ∈ s, IsLocallyLipschitzAt (φ i) x) :
    IsLocallyLipschitzAt (fun y ↦ s.sup' hs fun i ↦ φ i y) x := by
  classical
  have hmem : ∀ i : ι, ∃ K : ℝ, 0 ≤ K ∧ ∃ U ∈ 𝓝 x,
      i ∈ s → ∀ y ∈ U, ∀ z ∈ U, |φ i y - φ i z| ≤ K * ‖y - z‖ := fun i ↦ by
    by_cases hi : i ∈ s
    · obtain ⟨K, hK⟩ := hφ i hi
      rcases (isLocallyLipschitzWithAt_iff).1 hK with ⟨hK_nn, U, hU, hlip⟩
      exact ⟨K, hK_nn, U, hU, fun _ ↦ hlip⟩
    · exact ⟨0, le_rfl, Set.univ, univ_mem, fun h ↦ absurd h hi⟩
  choose K hK_nn U hU hlip using hmem
  refine (isLocallyLipschitzAt_iff).2 ⟨s.sup' hs K, (isLocallyLipschitzWithAt_iff).2
    ⟨le_trans (hK_nn hs.choose) (Finset.le_sup' K hs.choose_spec),
      ⋂ i ∈ s, U i, (Filter.biInter_mem s.finite_toSet).2 fun i _ ↦ hU i, fun y hy z hz ↦ ?_⟩⟩
  have hone : ∀ u v : E, u ∈ ⋂ i ∈ s, U i → v ∈ ⋂ i ∈ s, U i →
      (s.sup' hs fun i ↦ φ i u) - (s.sup' hs fun i ↦ φ i v) ≤ (s.sup' hs K) * ‖u - v‖ :=
    fun u v hu hv ↦ by
      rw [sub_le_iff_le_add]; refine Finset.sup'_le hs _ fun i hi ↦ ?_
      have hi_bd := hlip i hi u ((mem_iInter₂.1 hu) i hi) v ((mem_iInter₂.1 hv) i hi)
      have hK_le := mul_le_mul_of_nonneg_right (Finset.le_sup' K hi) (norm_nonneg (u - v))
      have hφ_le := Finset.le_sup' (fun j ↦ φ j v) hi
      linarith [(le_abs_self _).trans hi_bd]
  exact abs_sub_le_iff.2 ⟨hone y z hy hz, norm_sub_rev y z ▸ hone z y hz hy⟩

private lemma isLocallyLipschitzWithAt_norm_sub (x₀ : E) :
    IsLocallyLipschitzWithAt 1 (fun y : E ↦ ‖y - x₀‖) x₀ :=
  (isLocallyLipschitzWithAt_iff).2 ⟨zero_le_one, Set.univ, univ_mem, fun y _ z _ ↦ by
    rw [one_mul, show y - z = (y - x₀) - (z - x₀) by abel]; exact abs_norm_sub_norm_le _ _⟩

end SeminormedLip

section BanachClarkeCalculus

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The preimage of `clarkeSubdiff f x` in `WeakDual ℝ E` is always weak-* closed. -/
theorem isClosed_preimage_toStrongDual_clarkeSubdiff (f : E → ℝ) (x : E) :
    IsClosed ((WeakDual.toStrongDual (𝕜 := ℝ) (E := E)) ⁻¹' clarkeSubdiff f x) := by
  have heq : (WeakDual.toStrongDual (𝕜 := ℝ) (E := E)) ⁻¹' clarkeSubdiff f x =
      ⋂ v : E, {ξ : WeakDual ℝ E | (ξ v : EReal) ≤ clarkeDirDeriv f x v} := by
    ext ξ; simp [mem_clarkeSubdiff_iff, WeakDual.toStrongDual_apply]
  rw [heq]
  exact isClosed_iInter fun v ↦
    isClosed_le (continuous_coe_real_ereal.comp (WeakDual.continuous_eval continuous_id v))
      continuous_const

/-- Under `IsLocallyLipschitzWithAt K f x`, the weak-* image of `clarkeSubdiff f x` is compact
in `WeakDual ℝ E`. -/
theorem isCompact_toWeakDual_clarkeSubdiff {K : ℝ} {f : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzWithAt K f x) :
    IsCompact (StrongDual.toWeakDual '' clarkeSubdiff f x) := by
  have heq : StrongDual.toWeakDual '' clarkeSubdiff f x =
      WeakDual.toStrongDual (𝕜 := ℝ) (E := E) ⁻¹' clarkeSubdiff f x := by
    ext η; exact ⟨fun ⟨_, hξ, h⟩ ↦ h ▸ hξ, fun h ↦ ⟨WeakDual.toStrongDual η, h, rfl⟩⟩
  rw [heq]
  refine (WeakDual.isCompact_closedBall (𝕜 := ℝ) (E := E) 0 K).of_isClosed_subset
    (isClosed_preimage_toStrongDual_clarkeSubdiff f x) fun η hη ↦ ?_
  simpa [Metric.mem_closedBall, dist_zero_right] using
    hf.norm_le_of_mem_clarkeSubdiff (ξ := WeakDual.toStrongDual η) hη

/-- `clarkeSubdiff f x` equals its weak-* closure. -/
theorem weakStarClosure_clarkeSubdiff (f : E → ℝ) (x : E) :
    weakStarClosure (clarkeSubdiff f x) = clarkeSubdiff f x :=
  weakStarClosure_eq_self_of_isClosed (isClosed_preimage_toStrongDual_clarkeSubdiff f x)

private lemma clarkeDirDeriv_norm_sub_self {x₀ v : E} :
    clarkeDirDeriv (fun y : E ↦ ‖y - x₀‖) x₀ v = (‖v‖ : EReal) := by
  refine le_antisymm
    (by simpa [one_mul] using (isLocallyLipschitzWithAt_norm_sub x₀).clarkeDirDeriv_le_mul_norm v)
    ((ereal_le_limsup_of_eventually_le ?_).trans
      (limsup_slice_le_clarkeDirDeriv (fun y : E ↦ ‖y - x₀‖) x₀ v))
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t (ht0 : 0 < t)
  rw [sub_self, norm_zero, sub_zero, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le,
    mul_div_cancel_left₀ ‖v‖ ht0.ne']

/-- The Clarke generalized gradient of `y ↦ ‖y - x₀‖` at `x₀` is the closed dual unit ball. -/
theorem clarkeSubdiff_norm_sub_self (x₀ : E) :
    clarkeSubdiff (fun y : E ↦ ‖y - x₀‖) x₀ = Metric.closedBall 0 1 := by
  ext ξ
  simp only [mem_clarkeSubdiff_iff, Metric.mem_closedBall, dist_zero_right,
    clarkeDirDeriv_norm_sub_self, EReal.coe_le_coe_iff]
  refine ⟨fun h ↦ ξ.opNorm_le_bound zero_le_one fun v ↦ ?_, fun h v ↦
    ((Real.le_norm_self _).trans (ξ.le_opNorm v)).trans
      ((mul_le_mul_of_nonneg_right h (norm_nonneg v)).trans_eq (one_mul _))⟩
  rw [Real.norm_eq_abs, abs_le]
  have hneg := h (-v); rw [ξ.map_neg, norm_neg] at hneg
  exact ⟨by linarith, by simpa using h v⟩

/-- For `c ≥ 0`, the Clarke generalized gradient of `y ↦ c * ‖y - x₀‖` at `x₀` is
`Metric.closedBall 0 c`. -/
theorem clarkeSubdiff_smul_norm_sub_self {c : ℝ} (hc : 0 ≤ c) (x₀ : E) :
    clarkeSubdiff (fun y : E ↦ c * ‖y - x₀‖) x₀ = Metric.closedBall 0 c := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp only [zero_mul]; change clarkeSubdiff (0 : E → ℝ) x₀ = Metric.closedBall 0 0
    rw [clarkeSubdiff_zero]; ext ξ
    simp only [Set.mem_singleton_iff, Metric.mem_closedBall, dist_zero_right]
    exact ⟨fun h ↦ by simp [h], fun h ↦ ContinuousLinearMap.ext fun v ↦
      norm_le_zero_iff.1 ((ξ.le_opNorm v).trans (mul_nonpos_of_nonpos_of_nonneg h (norm_nonneg v)))⟩
  · change clarkeSubdiff (c • fun y : E ↦ ‖y - x₀‖) x₀ = Metric.closedBall 0 c
    rw [clarkeSubdiff_smul (isLocallyLipschitzWithAt_norm_sub x₀).isLocallyLipschitzAt c,
      clarkeSubdiff_norm_sub_self x₀]
    ext ξ; rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc_pos.ne', Metric.mem_closedBall,
      Metric.mem_closedBall, dist_zero_right, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hc_pos.le), inv_mul_le_iff₀ hc_pos, mul_one]

/-- Banach-space Clarke sum rule: if `f` and `g` are locally Lipschitz at `x`, then
`clarkeSubdiff (f + g) x ⊆ clarkeSubdiff f x + clarkeSubdiff g x`. -/
theorem clarkeSubdiff_add_subset {f g : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzAt f x) (hg : IsLocallyLipschitzAt g x) :
    clarkeSubdiff (f + g) x ⊆ clarkeSubdiff f x + clarkeSubdiff g x := by
  obtain ⟨Kf, hKf⟩ := hf; obtain ⟨Kg, hKg⟩ := hg
  have hconv : Convex ℝ (clarkeSubdiff f x + clarkeSubdiff g x) :=
    (convex_clarkeSubdiff f x).add (convex_clarkeSubdiff g x)
  have hpre_closed : IsClosed ((WeakDual.toStrongDual (𝕜 := ℝ) (E := E)) ⁻¹'
      (clarkeSubdiff f x + clarkeSubdiff g x)) := by
    have hcomp : IsCompact ((StrongDual.toWeakDual '' clarkeSubdiff f x) +
        (StrongDual.toWeakDual '' clarkeSubdiff g x)) := by
      have himg : (StrongDual.toWeakDual '' clarkeSubdiff f x) +
            (StrongDual.toWeakDual '' clarkeSubdiff g x) =
          (fun p : WeakDual ℝ E × WeakDual ℝ E ↦ p.1 + p.2) ''
            ((StrongDual.toWeakDual '' clarkeSubdiff f x) ×ˢ
              (StrongDual.toWeakDual '' clarkeSubdiff g x)) := by ext z; simp [Set.mem_add]
      rw [himg]; exact ((isCompact_toWeakDual_clarkeSubdiff hKf).prod
        (isCompact_toWeakDual_clarkeSubdiff hKg)).image continuous_add
    have heq : (WeakDual.toStrongDual (𝕜 := ℝ) (E := E)) ⁻¹'
        (clarkeSubdiff f x + clarkeSubdiff g x) =
        (StrongDual.toWeakDual '' clarkeSubdiff f x) +
          (StrongDual.toWeakDual '' clarkeSubdiff g x) := by
      ext η; rw [mem_preimage, Set.mem_add, Set.mem_add]
      refine ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨StrongDual.toWeakDual a, ⟨a, ha, rfl⟩,
          StrongDual.toWeakDual b, ⟨b, hb, rfl⟩, by
            rw [← map_add, h, WeakDual.toWeakDual_toStrongDual]⟩,
        fun ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, h⟩ ↦ ⟨a, ha, b, hb,
          StrongDual.toWeakDual.injective (by simpa [map_add] using h)⟩⟩
    exact heq ▸ hcomp.isClosed
  intro ξ hξ; by_contra hnot
  rw [← weakStarClosure_eq_self_of_isClosed hpre_closed] at hnot
  obtain ⟨v, u, hlt, hu_lt⟩ := exists_weakStar_sep_of_notMem_weakStarClosure hconv hnot
  rw [weakStarClosure_eq_self_of_isClosed hpre_closed] at hlt
  obtain ⟨η₁, hη₁, heq₁⟩ := hKf.exists_mem_clarkeSubdiff_apply_eq v
  obtain ⟨η₂, hη₂, heq₂⟩ := hKg.exists_mem_clarkeSubdiff_apply_eq v
  have h12 : η₁ v + η₂ v < u := hlt (η₁ + η₂) (Set.add_mem_add hη₁ hη₂)
  have hξ_le : (ξ v : EReal) ≤ clarkeDirDeriv f x v + clarkeDirDeriv g x v :=
    ((mem_clarkeSubdiff_iff).1 hξ v).trans (clarkeDirDeriv_add_le (.inl hKf.isLocallyLipschitzAt) v)
  rw [← heq₁, ← heq₂, ← EReal.coe_add, EReal.coe_le_coe_iff] at hξ_le
  linarith

/-- Finite-sum Clarke subdifferential inclusion: if each `f i` (`i ∈ s`) is locally Lipschitz at
`x`, any `ξ ∈ clarkeSubdiff (fun y ↦ ∑ i ∈ s, f i y) x` decomposes as `∑ i ∈ s, z i` with
`z i ∈ clarkeSubdiff (f i) x`. -/
theorem clarkeSubdiff_finset_sum_subset {ι : Type*} {s : Finset ι} {f : ι → E → ℝ} {x : E}
    (hf : ∀ i ∈ s, IsLocallyLipschitzAt (f i) x) {ξ : StrongDual ℝ E}
    (hξ : ξ ∈ clarkeSubdiff (fun y ↦ ∑ i ∈ s, f i y) x) :
    ∃ z : ι → StrongDual ℝ E, (∀ i ∈ s, z i ∈ clarkeSubdiff (f i) x) ∧ ξ = ∑ i ∈ s, z i := by
  classical
  induction s using Finset.induction_on generalizing ξ with
  | empty =>
    have h0 : ξ = 0 := by
      rwa [show (fun y : E ↦ ∑ i ∈ (∅ : Finset ι), f i y) = 0 from rfl,
        clarkeSubdiff_zero, Set.mem_singleton_iff] at hξ
    exact ⟨fun _ ↦ 0, fun _ hi ↦ absurd hi (Finset.notMem_empty _), by simpa using h0⟩
  | @insert a s ha ih =>
    have hfun : (fun y ↦ ∑ i ∈ insert a s, f i y) = f a + fun y ↦ ∑ i ∈ s, f i y := by
      ext y; exact Finset.sum_insert ha
    rw [hfun] at hξ
    have hs_lip : ∀ i ∈ s, IsLocallyLipschitzAt (f i) x :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨z₀, hz₀, ξ', hξ', hsum⟩ := Set.mem_add.1 <|
      clarkeSubdiff_add_subset (hf a (Finset.mem_insert_self a s))
        (isLocallyLipschitzAt_finset_sum hs_lip) hξ
    obtain ⟨z', hz', rfl⟩ := ih hs_lip hξ'
    refine ⟨fun i ↦ if i = a then z₀ else z' i, fun i hi ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.1 hi with rfl | his
      · simpa using hz₀
      · have hne : i ≠ a := fun h ↦ ha (h ▸ his); simpa [hne] using hz' i his
    · rw [Finset.sum_insert ha, show (if a = a then z₀ else z' a) = z₀ from by simp, ← hsum]
      exact congrArg (z₀ + ·) (Finset.sum_congr rfl fun i hi ↦ by
        simp [show i ≠ a from fun h ↦ ha (h ▸ hi)])

private lemma clarkeDirDeriv_sup'_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {φ : ι → E → ℝ} {x : E} (hφ : ∀ i ∈ s, IsLocallyLipschitzAt (φ i) x) (v : E) :
    (clarkeDirDeriv (fun y ↦ s.sup' hs fun i ↦ φ i y) x v).toReal ≤
      (s.filter fun i ↦ φ i x = s.sup' hs fun j ↦ φ j x).sup'
        (let ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_sup' hs (fun j ↦ φ j x)
         ⟨i₀, Finset.mem_filter.2 ⟨hi₀, heq.symm⟩⟩)
        fun i ↦ (clarkeDirDeriv (φ i) x v).toReal := by
  classical
  let M : E → ℝ := fun y ↦ s.sup' hs fun i ↦ φ i y
  let I₀ : Finset ι := s.filter fun i ↦ φ i x = M x
  obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ := Finset.exists_mem_eq_sup' hs (fun j ↦ φ j x)
  have hI₀ : I₀.Nonempty := ⟨i₀, Finset.mem_filter.2 ⟨hi₀_mem, hi₀_eq.symm⟩⟩
  let m : ℝ := I₀.sup' hI₀ fun i ↦ (clarkeDirDeriv (φ i) x v).toReal
  obtain ⟨KM, hKM⟩ := isLocallyLipschitzAt_finset_sup' hs hφ
  have hcont_lt : ∀ i ∈ s, i ∉ I₀ → ∀ᶠ z in 𝓝 x, φ i z < φ i₀ z := fun i his hiI₀ ↦ by
    have hlt_x : φ i x < φ i₀ x := lt_of_le_of_ne
      ((Finset.le_sup' (fun j ↦ φ j x) his).trans_eq hi₀_eq)
      (fun h ↦ hiI₀ (Finset.mem_filter.2 ⟨his, h.trans hi₀_eq.symm⟩))
    exact (hφ i his).continuousAt.eventually_lt (hφ i₀ hi₀_mem).continuousAt hlt_x
  have hev_active : ∀ᶠ z in 𝓝 x, ∃ i ∈ I₀, M z = φ i z := by
    have hall : ∀ᶠ z in 𝓝 x, ∀ i ∈ s, i ∉ I₀ → φ i z < φ i₀ z :=
      (Filter.eventually_all_finset s).2 fun i hi ↦ by
        by_cases hiI₀ : i ∈ I₀
        · exact Eventually.of_forall fun _ h ↦ absurd hiI₀ h
        · exact (hcont_lt i hi hiI₀).mono fun _ hz _ ↦ hz
    filter_upwards [hall] with z hz
    obtain ⟨j, hjs, hj_eq⟩ := Finset.exists_mem_eq_sup' hs (fun i ↦ φ i z)
    refine ⟨j, Finset.mem_filter.2 ⟨hjs, ?_⟩, hj_eq⟩
    by_contra hj_not
    have hlt := hz j hjs (fun h ↦ hj_not (Finset.mem_filter.1 h).2)
    have hj_le : φ i₀ z ≤ M z := Finset.le_sup' (fun i ↦ φ i z) hi₀_mem
    change M z = φ j z at hj_eq; linarith
  have hcont_shear : Tendsto (fun p : E × ℝ ↦ p.1 + p.2 • v)
      (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have hcont : Continuous (fun p : E × ℝ ↦ p.1 + p.2 • v) :=
      continuous_fst.add (continuous_snd.smul continuous_const)
    have h0 : Tendsto (fun p : E × ℝ ↦ p.1 + p.2 • v) (𝓝 (x, (0 : ℝ))) (𝓝 x) := by
      simpa using hcont.tendsto (x, (0 : ℝ))
    exact h0.mono_left (by rw [nhds_prod_eq]; exact prod_mono_right _ nhdsWithin_le_nhds)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hq_ev : ∀ᶠ p : E × ℝ in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ),
      ∀ i ∈ I₀, (φ i (p.1 + p.2 • v) - φ i p.1) / p.2 < m + ε :=
    (Filter.eventually_all_finset I₀).2 fun i hi ↦ by
      obtain ⟨Ki, hKi⟩ := hφ i (Finset.mem_filter.1 hi).1
      have hlt_i : clarkeDirDeriv (φ i) x v < ((m + ε : ℝ) : EReal) := by
        rw [← hKi.coe_toReal_clarkeDirDeriv v, EReal.coe_lt_coe_iff]
        exact lt_add_of_le_of_pos (Finset.le_sup' (fun j ↦ (clarkeDirDeriv (φ j) x v).toReal) hi)
          hε
      exact (eventually_lt_of_limsup_lt (by simpa [clarkeDirDeriv_def] using hlt_i)).mono
        fun _ hp ↦ EReal.coe_lt_coe_iff.1 hp
  have hbd : clarkeDirDeriv M x v ≤ ((m + ε : ℝ) : EReal) := by
    rw [clarkeDirDeriv_def]; refine ereal_limsup_le_of_eventually_le ?_
    filter_upwards [hcont_shear.eventually hev_active, hq_ev,
      prod_mem_prod univ_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))]
      with p ⟨i, hiI₀, hMi⟩ hqi hp_pos
    have hMi_le : φ i p.1 ≤ M p.1 :=
      Finset.le_sup' (fun j ↦ φ j p.1) (Finset.mem_filter.1 hiI₀).1
    exact EReal.coe_le_coe_iff.2
      ((div_le_div_of_nonneg_right (by linarith) hp_pos.2.le).trans (hqi i hiI₀).le)
  rwa [← hKM.coe_toReal_clarkeDirDeriv v, EReal.coe_le_coe_iff] at hbd

/-- **Finite-supremum Clarke subdifferential rule**: if `s : Finset ι` is nonempty and each
`φ i` (`i ∈ s`) is locally Lipschitz at `x`, any element of
`clarkeSubdiff (fun y ↦ s.sup' hs (φ · y)) x` is a convex combination of
`z i ∈ clarkeSubdiff (φ i) x` supported on active indices. -/
theorem clarkeSubdiff_sup'_subset {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {φ : ι → E → ℝ} {x : E} (hφ : ∀ i ∈ s, IsLocallyLipschitzAt (φ i) x) {ξ : StrongDual ℝ E}
    (hξ : ξ ∈ clarkeSubdiff (fun y ↦ s.sup' hs fun i ↦ φ i y) x) :
    ∃ (w : ι → ℝ) (z : ι → StrongDual ℝ E),
      (∀ i ∈ s, 0 ≤ w i) ∧ ∑ i ∈ s, w i = 1 ∧
      (∀ i ∈ s, w i * (φ i x - s.sup' hs (fun j ↦ φ j x)) = 0) ∧
      (∀ i ∈ s, z i ∈ clarkeSubdiff (φ i) x) ∧ ξ = ∑ i ∈ s, w i • z i := by
  classical
  let M : E → ℝ := fun y ↦ s.sup' hs fun i ↦ φ i y
  let I₀ : Finset ι := s.filter fun i ↦ φ i x = M x
  obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ := Finset.exists_mem_eq_sup' hs (fun j ↦ φ j x)
  have hI₀ : I₀.Nonempty := ⟨i₀, Finset.mem_filter.2 ⟨hi₀_mem, hi₀_eq.symm⟩⟩
  let Δ : Set (I₀ → ℝ) :=
    (Set.univ.pi fun _ : I₀ ↦ Set.Icc (0 : ℝ) 1) ∩ {w : I₀ → ℝ | ∑ i : I₀, w i = 1}
  let K_str : Set (StrongDual ℝ E) := {η | ∃ (w : I₀ → ℝ) (z : I₀ → StrongDual ℝ E),
    w ∈ Δ ∧ (∀ i : I₀, z i ∈ clarkeSubdiff (φ i.val) x) ∧ η = ∑ i : I₀, w i • z i}
  have hK_conv : Convex ℝ K_str := by
    rintro _ ⟨w₁, z₁, hw₁, hz₁, rfl⟩ _ ⟨w₂, z₂, hw₂, hz₂, rfl⟩ a b ha hb hab
    let w : I₀ → ℝ := fun i ↦ a * w₁ i + b * w₂ i
    have hw_mem : w ∈ Δ := ⟨fun i _ ↦ ⟨add_nonneg (mul_nonneg ha (hw₁.1 i trivial).1)
        (mul_nonneg hb (hw₂.1 i trivial).1), by
      have h1 := (hw₁.1 i trivial).2; have h2 := (hw₂.1 i trivial).2; nlinarith⟩,
      by change ∑ i : I₀, (a * w₁ i + b * w₂ i) = 1
         rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
         have h1 : ∑ i : I₀, w₁ i = 1 := hw₁.2
         have h2 : ∑ i : I₀, w₂ i = 1 := hw₂.2
         rw [h1, h2, mul_one, mul_one, hab]⟩
    have hz_ex : ∀ i : I₀, ∃ zi ∈ clarkeSubdiff (φ i.val) x,
        w i • zi = (a * w₁ i) • z₁ i + (b * w₂ i) • z₂ i := fun i ↦ by
      rcases eq_or_lt_of_le (hw_mem.1 i trivial).1 with hwi0 | hwi_pos
      · have h1 : a * w₁ i = 0 := by
          have := mul_nonneg ha (hw₁.1 i trivial).1; have := mul_nonneg hb (hw₂.1 i trivial).1
          dsimp [w] at hwi0; linarith
        have h2 : b * w₂ i = 0 := by
          have := mul_nonneg ha (hw₁.1 i trivial).1; have := mul_nonneg hb (hw₂.1 i trivial).1
          dsimp [w] at hwi0; linarith
        exact ⟨z₁ i, hz₁ i, by rw [← hwi0, zero_smul, h1, h2, zero_smul, zero_smul, add_zero]⟩
      · refine ⟨((a * w₁ i) / w i) • z₁ i + ((b * w₂ i) / w i) • z₂ i,
          convex_clarkeSubdiff (φ i.val) x (hz₁ i) (hz₂ i)
            (div_nonneg (mul_nonneg ha (hw₁.1 i trivial).1) hwi_pos.le)
            (div_nonneg (mul_nonneg hb (hw₂.1 i trivial).1) hwi_pos.le)
            (by dsimp [w] at *; rw [← add_div, div_self hwi_pos.ne']), ?_⟩
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hwi_pos.ne',
          mul_div_cancel₀ _ hwi_pos.ne']
    choose z hz_mem hz_eq using hz_ex
    refine ⟨w, z, hw_mem, hz_mem, ?_⟩
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, smul_smul, hz_eq i]
  have hK_closed : IsClosed ((WeakDual.toStrongDual (𝕜 := ℝ) (E := E)) ⁻¹' K_str) := by
    let W : I₀ → Set (WeakDual ℝ E) := fun i ↦ StrongDual.toWeakDual '' clarkeSubdiff (φ i.val) x
    have hW_comp : ∀ i : I₀, IsCompact (W i) := fun i ↦
      let ⟨_, hKi⟩ :=
          hφ i.val (Finset.mem_filter.1 i.property).1; isCompact_toWeakDual_clarkeSubdiff hKi
    have hΔ_comp : IsCompact Δ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
      (isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const)
    let Φ : (I₀ → ℝ) × (I₀ → WeakDual ℝ E) → WeakDual ℝ E := fun p ↦ ∑ i : I₀, p.1 i • p.2 i
    have himg_comp : IsCompact (Φ '' (Δ ×ˢ Set.univ.pi W)) :=
      (hΔ_comp.prod (isCompact_univ_pi hW_comp)).image <| continuous_finsetSum _ fun i _ ↦
        ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)
    have heq : (WeakDual.toStrongDual (𝕜 := ℝ) (E := E)) ⁻¹' K_str = Φ '' (Δ ×ˢ Set.univ.pi W) := by
      ext η
      refine ⟨fun ⟨w, z, hw, hz, hsum⟩ ↦ ⟨(w, fun i ↦ StrongDual.toWeakDual (z i)),
          ⟨hw, fun i _ ↦ ⟨z i, hz i, rfl⟩⟩, ?_⟩, fun ⟨⟨w, z⟩, ⟨hw, hz⟩, hsum⟩ ↦ ?_⟩
      · have heval := congrArg StrongDual.toWeakDual hsum
        rw [WeakDual.toWeakDual_toStrongDual, map_sum] at heval; dsimp [Φ]; rw [heval]
        exact Finset.sum_congr rfl fun i _ ↦ (map_smul _ _ _).symm
      · refine ⟨w, fun i ↦ WeakDual.toStrongDual (z i), hw, fun i ↦ ?_, ?_⟩
        · obtain ⟨ηi, hηi, hηi_eq⟩ := hz i trivial
          dsimp only at hηi_eq ⊢; rwa [← hηi_eq, StrongDual.toStrongDual_toWeakDual]
        · apply StrongDual.toWeakDual.injective; rw [WeakDual.toWeakDual_toStrongDual, map_sum]
          dsimp [Φ] at hsum; rw [← hsum]
          exact Finset.sum_congr rfl fun i _ ↦ by
            dsimp only; rw [map_smul, WeakDual.toWeakDual_toStrongDual]
    exact heq ▸ himg_comp.isClosed
  have hξ_mem : ξ ∈ K_str := by
    by_contra hnot; rw [← weakStarClosure_eq_self_of_isClosed hK_closed] at hnot
    obtain ⟨v, u, hlt, hu_lt⟩ := exists_weakStar_sep_of_notMem_weakStarClosure hK_conv hnot
    rw [weakStarClosure_eq_self_of_isClosed hK_closed] at hlt
    choose zDef hzDef using fun j : I₀ ↦ (hφ j.val
        (Finset.mem_filter.1 j.property).1).nonempty_clarkeSubdiff
    have hi_lt : ∀ i : I₀, (clarkeDirDeriv (φ i.val) x v).toReal < u := fun i ↦ by
      obtain ⟨_, hKi⟩ := hφ i.val (Finset.mem_filter.1 i.property).1
      obtain ⟨η, hη, heq⟩ := hKi.exists_mem_clarkeSubdiff_apply_eq v
      let w : I₀ → ℝ := fun j ↦ if j = i then 1 else 0
      let z : I₀ → StrongDual ℝ E := fun j ↦ if j = i then η else zDef j
      have hsep := hlt η ⟨w, z, ⟨fun j _ ↦ by dsimp [w]; split_ifs <;> norm_num,
        by dsimp [w]; simp⟩, fun j ↦ by dsimp [z]; split_ifs with h; exacts [h ▸ hη, hzDef j],
        by simp_rw [show ∀ j : I₀, w j • z j = if j = i then η else 0 from
          fun j ↦ by dsimp [w, z]; split_ifs <;> simp]; simp⟩
      rw [← heq, EReal.toReal_coe]; exact hsep
    have hsup_lt : (I₀.sup' hI₀ fun i ↦ (clarkeDirDeriv (φ i) x v).toReal) < u :=
      (Finset.sup'_lt_iff hI₀).2 fun i hi ↦ hi_lt ⟨i, hi⟩
    obtain ⟨_, hKM⟩ := isLocallyLipschitzAt_finset_sup' hs hφ
    have hξ_le : ξ v ≤ (clarkeDirDeriv M x v).toReal := by
      have hv := (mem_clarkeSubdiff_iff).1 hξ v
      rwa [← hKM.coe_toReal_clarkeDirDeriv v, EReal.coe_le_coe_iff] at hv
    linarith [clarkeDirDeriv_sup'_le hs hφ v]
  obtain ⟨w₀, z₀, hw₀, hz₀, hsum₀⟩ := hξ_mem
  choose zFallback hzFallback using fun i : ι ↦ show ∃ ζ : StrongDual ℝ E,
      i ∈ s → ζ ∈ clarkeSubdiff (φ i) x by
    by_cases hi : i ∈ s
    · obtain ⟨ζ, hζ⟩ := (hφ i hi).nonempty_clarkeSubdiff; exact ⟨ζ, fun _ ↦ hζ⟩
    · exact ⟨0, fun h ↦ absurd h hi⟩
  let w : ι → ℝ := fun i ↦ if hi : i ∈ I₀ then w₀ ⟨i, hi⟩ else 0
  let z : ι → StrongDual ℝ E := fun i ↦ if hi : i ∈ I₀ then z₀ ⟨i, hi⟩ else zFallback i
  refine ⟨w, z, fun i _ ↦ ?_, ?_, fun i _ ↦ ?_, fun i his ↦ ?_, ?_⟩
  · dsimp [w]; split_ifs with hi; exacts [(hw₀.1 ⟨i, hi⟩ trivial).1, le_rfl]
  · calc ∑ i ∈ s, w i = ∑ i ∈ I₀, w i := (Finset.sum_subset (Finset.filter_subset _ s)
          fun i _ hi ↦ dite_eq_right (fun h ↦ absurd h hi)).symm
      _ = ∑ i : I₀, w₀ i := by
          rw [← Finset.sum_coe_sort I₀]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [w, i.property]
      _ = 1 := hw₀.2
  · dsimp [w]; split_ifs with hi
    · rw [(Finset.mem_filter.1 hi).2, sub_self, mul_zero]
    · rw [zero_mul]
  · dsimp [z]; split_ifs with hi; exacts [hz₀ ⟨i, hi⟩, hzFallback i his]
  · rw [hsum₀]
    calc ∑ i : I₀, w₀ i • z₀ i = ∑ i ∈ I₀, w i • z i := by
          rw [← Finset.sum_coe_sort I₀]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [w, z, i.property]
      _ = ∑ i ∈ s, w i • z i := Finset.sum_subset (Finset.filter_subset _ s)
          fun i _ hi ↦ by dsimp [w]; rw [dite_eq_right (fun h ↦ absurd h hi), zero_smul]

/-- **Constrained nonsmooth Fermat optimality via exact distance penalization**: if `x ∈ S`,
`f : E → ℝ` is locally Lipschitz at `x`, and `IsLocalMinOn f S x`, then
`0 ∈ clarkeSubdiff f x + dualClarkeNormalCone S x`. -/
theorem zero_mem_clarkeSubdiff_add_dualClarkeNormalCone_of_isLocalMinOn {S : Set E} {f : E → ℝ}
    {x : E} (hx : x ∈ S) (hf : IsLocallyLipschitzAt f x) (hmin : IsLocalMinOn f S x) :
    (0 : StrongDual ℝ E) ∈ clarkeSubdiff f x + dualClarkeNormalCone S x := by
  obtain ⟨K, hK0, U, hU, hlip⟩ :=
    (isLocallyLipschitzAt_iff).1 hf |>.imp fun K hK ↦ (isLocallyLipschitzWithAt_iff).1 hK
  have hmin_nhds : ∀ᶠ y in 𝓝 x, y ∈ S → f x ≤ f y := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin; exact hmin
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hU hmin_nhds)
  have hψ_min : IsLocalMin (f + K • (fun y : E ↦ Metric.infDist y S)) x := by
    rw [IsLocalMin, IsMinFilter]
    refine Filter.mem_of_superset (Metric.ball_mem_nhds x (div_pos hr (by norm_num : (0 : ℝ) < 3)))
      fun y hy ↦ ?_
    have hy_norm : dist y x < r / 3 := Metric.mem_ball.1 hy
    change f x + K * Metric.infDist x S ≤ f y + K * Metric.infDist y S
    rw [Metric.infDist_zero_of_mem hx, mul_zero, add_zero]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ : ℝ := min (r / 3) (ε / (K + 1))
    obtain ⟨s, hs, hds⟩ := (Metric.infDist_lt_iff ⟨x, hx⟩).1
      (lt_add_of_pos_right (Metric.infDist y S) (lt_min (by positivity) (by positivity) : 0 < δ))
    have hs_ball : s ∈ Metric.ball x r := by
      rw [Metric.mem_ball]; have h1 := dist_triangle s y x; rw [dist_comm s y] at h1
      linarith [Metric.infDist_le_dist_of_mem (x := y) hx, min_le_left (r / 3) (ε / (K + 1))]
    have hy_ball : y ∈ Metric.ball x r := Metric.ball_subset_ball (by linarith : r / 3 ≤ r) hy
    have hfx_le_fs : f x ≤ f s := (hball hs_ball).2 hs
    have hfy_diff : f s - f y ≤ K * dist y s := by
      rw [dist_comm, dist_eq_norm]
      exact (le_abs_self _).trans (hlip s (hball hs_ball).1 y (hball hy_ball).1)
    have hKδ : K * δ ≤ ε := (mul_le_mul_of_nonneg_left (min_le_right _ _) hK0).trans
      (by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith)
    nlinarith
  have hdist_lip : IsLocallyLipschitzAt (fun y : E ↦ Metric.infDist y S) x :=
    (isLocallyLipschitzWithAt_infDist S x).isLocallyLipschitzAt
  have hsub := clarkeSubdiff_add_subset hf (isLocallyLipschitzAt_smul hdist_lip K)
    (zero_mem_clarkeSubdiff_of_isLocalMin hψ_min)
  rw [clarkeSubdiff_smul hdist_lip K] at hsub
  obtain ⟨ξ, hξ, _, ⟨η, hη, rfl⟩, hsum⟩ := Set.mem_add.1 hsub
  refine Set.mem_add.2 ⟨ξ, hξ, K • η, smul_mem_dualClarkeNormalCone hK0
    ⟨subset_closure hx, fun v hv ↦ ?_⟩, hsum⟩
  have hv0 := (mem_clarkeSubdiff_iff).1 hη v; rwa [hv.2, EReal.coe_nonpos] at hv0

/-- When `x ∈ Ω`, `G x < 0`, and `G` is continuous at `x`, the dual Clarke normal cone of
`Ω ∩ {y | G y ≤ 0}` at `x` equals `dualClarkeNormalCone Ω x`. -/
theorem dualClarkeNormalCone_inter_le_zero_eq_of_lt {Ω : Set E} {G : E → ℝ} {x : E}
    (hx : x ∈ Ω) (hxG : G x < 0) (hG : ContinuousAt G x) :
    dualClarkeNormalCone (Ω ∩ {y : E | G y ≤ 0}) x = dualClarkeNormalCone Ω x := by
  set S : Set E := Ω ∩ {y : E | G y ≤ 0}
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    ((hG.eventually (gt_mem_nhds hxG)).mono fun _ hy ↦ hy.le)
  have hxS : x ∈ S := ⟨hx, hxG.le⟩
  have hnhds_eq : (fun y : E ↦ Metric.infDist y S) =ᶠ[𝓝 x] (fun y : E ↦ Metric.infDist y Ω) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds x (div_pos hr (by norm_num : (0 : ℝ) < 3)))
      fun y hy ↦ by
      have hy_dist : dist y x < r / 3 := Metric.mem_ball.1 hy
      refine le_antisymm ?_ (Metric.infDist_le_infDist_of_subset inter_subset_left ⟨x, hxS⟩)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨z, hzΩ, hdz⟩ := (Metric.infDist_lt_iff ⟨x, hx⟩).1
        (lt_add_of_pos_right (Metric.infDist y Ω)
          (lt_min hε (div_pos hr (by norm_num : (0 : ℝ) < 3))))
      have hz_ball : z ∈ Metric.ball x r := by
        rw [Metric.mem_ball]; have h1 := dist_triangle z y x; rw [dist_comm z y] at h1
        linarith [Metric.infDist_le_dist_of_mem (x := y) hx, min_le_right ε (r / 3)]
      have h_le : Metric.infDist y S ≤ dist y z :=
        Metric.infDist_le_dist_of_mem ⟨hzΩ, hball hz_ball⟩
      linarith [min_le_left ε (r / 3)]
  have htan : distClarkeTangentCone S x = distClarkeTangentCone Ω x := by
    ext v; simp only [mem_distClarkeTangentCone_iff, subset_closure hxS, subset_closure hx,
      true_and, clarkeDirDeriv_congr_nhds hnhds_eq v]
  ext ξ
  change (x ∈ closure S ∧ ξ ∈ dualPolarCone (distClarkeTangentCone S x)) ↔
    (x ∈ closure Ω ∧ ξ ∈ dualPolarCone (distClarkeTangentCone Ω x))
  simp only [subset_closure hxS, subset_closure hx, true_and, htan]

private lemma distClarkeTangentCone_inter_subset_of_lt {Ω : Set E} {G : E → ℝ} {x : E}
    (hx : x ∈ Ω) (hxG : G x = 0) (hG : IsLocallyLipschitzAt G x) {w : E}
    (hwΩ : w ∈ distClarkeTangentCone Ω x) (hwG : clarkeDirDeriv G x w < 0) :
    w ∈ distClarkeTangentCone (Ω ∩ {y : E | G y ≤ 0}) x := by
  set S : Set E := Ω ∩ {y : E | G y ≤ 0}
  have hxS : x ∈ S := ⟨hx, hxG.le⟩
  rw [mem_distClarkeTangentCone_iff_le_zero (subset_closure hxS)]
  obtain ⟨KG, hKG⟩ := hG; rcases (isLocallyLipschitzWithAt_iff).1 hKG with ⟨hKG_nn, U, hU, hGlip⟩
  have hr : (clarkeDirDeriv G x w).toReal < 0 := by
    rwa [← hKG.coe_toReal_clarkeDirDeriv w, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hwG
  set c : ℝ := -(clarkeDirDeriv G x w).toReal / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have hwG_lt : clarkeDirDeriv G x w < ((-c : ℝ) : EReal) := by
    rw [← hKG.coe_toReal_clarkeDirDeriv w, EReal.coe_lt_coe_iff]; dsimp [c]; linarith
  obtain ⟨P₁, hP₁, Q₁, hQ₁, hPQ₁⟩ := Filter.eventually_prod_iff.1
    (eventually_lt_of_limsup_lt (by simpa [clarkeDirDeriv_def] using hwG_lt))
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.1 hP₁
  obtain ⟨r₃, hr₃, hball₃⟩ := Metric.mem_nhds_iff.1 hU
  rw [← (isLocallyLipschitzWithAt_infDist S x).coe_toReal_clarkeDirDeriv w, EReal.coe_nonpos]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ : ℝ := min (ε / 2) (c / (2 * (KG + 1)))
  have hδ : 0 < δ := lt_min (half_pos hε) (div_pos hc (by positivity))
  have hwΩ_lt : clarkeDirDeriv (fun y : E ↦ Metric.infDist y Ω) x w < (δ : EReal) := by
    rw [hwΩ.2]; exact EReal.coe_pos.2 hδ
  obtain ⟨P₂, hP₂, Q₂, hQ₂, hPQ₂⟩ := Filter.eventually_prod_iff.1
    (eventually_lt_of_limsup_lt (by simpa [clarkeDirDeriv_def] using hwΩ_lt))
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.1 hP₂
  let r₀ : ℝ := min r₁ (min r₂ r₃)
  have hr₀ : 0 < r₀ := lt_min hr₁ (lt_min hr₂ hr₃)
  have hQ := hQ₁.and (hQ₂.and (nhdsWithin_le_nhds (Iio_mem_nhds (div_pos hr₀ (by positivity :
    0 < 6 * (‖w‖ + δ + ε / 2 + 1))))))
  have hdir_le : clarkeDirDeriv (fun y : E ↦ Metric.infDist y S) x w ≤ (ε : EReal) := by
    rw [clarkeDirDeriv_def]; refine ereal_limsup_le_of_eventually_le ?_
    filter_upwards [prod_mem_prod (Metric.ball_mem_nhds x (div_pos hr₀ (by norm_num : (0 : ℝ) < 6)))
      hQ, prod_mem_prod univ_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))]
      with p ⟨hy_ball, ht1, ht2, ht_small⟩ ⟨_, (hp2_pos : 0 < p.2)⟩
    have hy_dist : dist p.1 x < r₀ / 6 := Metric.mem_ball.1 hy_ball
    have h_prod : p.2 * (‖w‖ + δ + ε / 2 + 1) < r₀ / 6 := by
      rw [← lt_div_iff₀ (by positivity : 0 < ‖w‖ + δ + ε / 2 + 1)]
      exact ht_small.trans_eq (div_div r₀ 6 _).symm
    have ht_w : p.2 * ‖w‖ < r₀ / 6 :=
      (mul_le_mul_of_nonneg_left (by linarith) hp2_pos.le).trans_lt h_prod
    have h_eps_t : p.2 * (ε / 2) < r₀ / 6 :=
      (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg w]) hp2_pos.le).trans_lt h_prod
    have h_delta_t : p.2 * δ < r₀ / 6 :=
      (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg w]) hp2_pos.le).trans_lt h_prod
    obtain ⟨z, hzS, hdz⟩ := (Metric.infDist_lt_iff ⟨x, hxS⟩).1
      (lt_add_of_pos_right (Metric.infDist p.1 S) (mul_pos hp2_pos (half_pos hε)))
    have hz_dist : dist z x < r₀ / 2 := by
      have htri := dist_triangle z p.1 x; rw [dist_comm z p.1] at htri
      linarith [Metric.infDist_le_dist_of_mem (x := p.1) hxS]
    have hG_step := EReal.coe_lt_coe_iff.1 (hPQ₁ (hball₁ (Metric.ball_subset_ball
      (by linarith [min_le_left r₁ (min r₂ r₃)]) hz_dist)) ht1)
    have hΩ_step := EReal.coe_lt_coe_iff.1 (hPQ₂ (hball₂ (Metric.ball_subset_ball
      (by linarith [min_le_right r₁ (min r₂ r₃), min_le_left r₂ r₃]) hz_dist)) ht2)
    rw [Metric.infDist_zero_of_mem hzS.1, sub_zero] at hΩ_step
    obtain ⟨z', hz'Ω, hdz'⟩ := (Metric.infDist_lt_iff ⟨x, hx⟩).1
      ((div_lt_iff₀ hp2_pos).1 hΩ_step)
    have hzw_dist : dist (z + p.2 • w) x < 2 * r₀ / 3 := by
      rw [dist_eq_norm, show z + p.2 • w - x = (z - x) + p.2 • w by abel]
      have h1 : ‖z - x‖ < r₀ / 2 := by simpa [dist_eq_norm] using hz_dist
      have h2 : ‖p.2 • w‖ = p.2 * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg hp2_pos.le]
      exact (norm_add_le _ _).trans_lt (by linarith)
    have hr₃_le : r₀ ≤ r₃ := (min_le_right _ _).trans (min_le_right _ _)
    have hz'_dist : dist z' x < r₀ := by
      have htri := dist_triangle z' (z + p.2 • w) x
      rw [dist_comm z' (z + p.2 • w)] at htri
      linarith [mul_comm δ p.2]
    have hGz'_le : G z' ≤ 0 := by
      have hlip_z : |G z' - G (z + p.2 • w)| ≤ KG * ‖z' - (z + p.2 • w)‖ :=
        hGlip z' (hball₃ (Metric.ball_subset_ball hr₃_le hz'_dist))
          (z + p.2 • w) (hball₃ (Metric.ball_subset_ball (by linarith) hzw_dist))
      have h1 : G z' - G (z + p.2 • w) ≤ KG * (δ * p.2) := by
        refine (le_abs_self _).trans (hlip_z.trans ?_)
        rw [← dist_eq_norm']; exact mul_le_mul_of_nonneg_left hdz'.le hKG_nn
      have hKGδ : KG * δ ≤ c / 2 := (mul_le_mul_of_nonneg_left (min_le_right _ _) hKG_nn).trans
        (by calc KG * (c / (2 * (KG + 1))) ≤ (KG + 1) * (c / (2 * (KG + 1))) := by gcongr; linarith
            _ = c / 2 := by field_simp)
      have hG_lt : G (z + p.2 • w) < G z - c * p.2 := by
        linarith [(div_lt_iff₀ hp2_pos).1 hG_step]
      have hGz_le : G z ≤ 0 := hzS.2
      nlinarith
    have hS_zw : Metric.infDist (z + p.2 • w) S < δ * p.2 :=
      (Metric.infDist_le_dist_of_mem (s := S) ⟨hz'Ω, hGz'_le⟩).trans_lt hdz'
    have hS_yw : Metric.infDist (p.1 + p.2 • w) S ≤
        dist p.1 z + Metric.infDist (z + p.2 • w) S := by
      have htri := Metric.infDist_le_infDist_add_dist
        (x := p.1 + p.2 • w) (y := z + p.2 • w) (s := S)
      have hdeq : dist (p.1 + p.2 • w) (z + p.2 • w) = dist p.1 z := by
        simp [dist_eq_norm]
      linarith [hdeq]
    rw [EReal.coe_le_coe_iff, div_le_iff₀ hp2_pos]
    linarith [mul_le_mul_of_nonneg_right (min_le_left (ε / 2) (c / (2 * (KG + 1)))) hp2_pos.le,
      mul_comm δ p.2]
  rw [← (isLocallyLipschitzWithAt_infDist S x).coe_toReal_clarkeDirDeriv w,
    EReal.coe_le_coe_iff] at hdir_le
  linarith

/-- **Hiriart-Urruty intersection rule** under Clarke Slater constraint qualification:
if `x ∈ Ω`, `G x ≤ 0`, `G` is locally Lipschitz at `x`, and there exists
`dBar ∈ distClarkeTangentCone Ω x` with `clarkeDirDeriv G x dBar < 0`, then
`dualClarkeNormalCone (Ω ∩ {y | G y ≤ 0}) x ⊆ dualClarkeNormalCone Ω x + ℝ_+ * ∂_C G(x)`. -/
theorem dualClarkeNormalCone_inter_le_zero_subset {Ω : Set E} {G : E → ℝ} {x : E}
    (hx : x ∈ Ω) (hxG : G x ≤ 0) (hG : IsLocallyLipschitzAt G x)
    (hCQ : ∃ dBar ∈ distClarkeTangentCone Ω x, clarkeDirDeriv G x dBar < 0) :
    dualClarkeNormalCone (Ω ∩ {y : E | G y ≤ 0}) x ⊆
      dualClarkeNormalCone Ω x +
        {ζ : StrongDual ℝ E | ∃ r : ℝ, 0 ≤ r ∧ ∃ η ∈ clarkeSubdiff G x, r • η = ζ} := by
  let S : Set E := Ω ∩ {y : E | G y ≤ 0}
  let N : Set (StrongDual ℝ E) := dualClarkeNormalCone Ω x
  let C : Set (StrongDual ℝ E) :=
    {ζ : StrongDual ℝ E | ∃ r : ℝ, 0 ≤ r ∧ ∃ η ∈ clarkeSubdiff G x, r • η = ζ}
  rcases lt_or_eq_of_le hxG with hx_lt | hx_eq
  · rw [dualClarkeNormalCone_inter_le_zero_eq_of_lt hx hx_lt hG.continuousAt]
    intro ξ hξ; obtain ⟨η₀, hη₀⟩ := hG.nonempty_clarkeSubdiff
    exact Set.mem_add.2 ⟨ξ, hξ, 0, ⟨0, le_rfl, η₀, hη₀, zero_smul ℝ η₀⟩, add_zero ξ⟩
  · obtain ⟨KG, hKG⟩ := hG; obtain ⟨dBar, hdBar_tan, hdBar_lt⟩ := hCQ
    have htan_sub : distClarkeTangentCone Ω x ∩ {v : E | clarkeDirDeriv G x v ≤ 0} ⊆
        distClarkeTangentCone S x := by
      intro v ⟨hvΩ, hvG⟩
      have hseq : ∀ n : ℕ, v + ((1 : ℝ) / ((n : ℝ) + 1)) • dBar ∈ distClarkeTangentCone S x :=
        fun n ↦ by
          have ht : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          refine distClarkeTangentCone_inter_subset_of_lt hx hx_eq hKG.isLocallyLipschitzAt
            (add_mem_distClarkeTangentCone hvΩ (smul_mem_distClarkeTangentCone ht.le hdBar_tan)) ?_
          have hsum := hKG.clarkeDirDeriv_add_le v ((1 / ((n : ℝ) + 1)) • dBar)
          rw [clarkeDirDeriv_smul_right_of_pos G x dBar ht] at hsum
          have hlt_r : (clarkeDirDeriv G x dBar).toReal < 0 := by
            rwa [← hKG.coe_toReal_clarkeDirDeriv dBar, ← EReal.coe_zero,
              EReal.coe_lt_coe_iff] at hdBar_lt
          have hprod : (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : EReal) * clarkeDirDeriv G x dBar < 0 := by
            rw [← hKG.coe_toReal_clarkeDirDeriv dBar, ← EReal.coe_mul, ← EReal.coe_zero,
              EReal.coe_lt_coe_iff]
            exact mul_neg_of_pos_of_neg ht hlt_r
          exact hsum.trans_lt ((add_le_add hvG le_rfl).trans_lt (by simpa using hprod))
      have htend : Tendsto (fun n : ℕ ↦ v + ((1 : ℝ) / ((n : ℝ) + 1)) • dBar) atTop
          (𝓝 (v + (0 : ℝ) • dBar)) :=
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.smul_const dBar)
      rw [zero_smul, add_zero] at htend
      exact (isClosed_distClarkeTangentCone S x).mem_of_tendsto htend (Eventually.of_forall hseq)
    have hC_conv : Convex ℝ C := by
      rintro _ ⟨r₁, hr₁, η₁, hη₁, rfl⟩ _ ⟨r₂, hr₂, η₂, hη₂, rfl⟩ a b ha hb hab
      rcases eq_or_lt_of_le (add_nonneg (mul_nonneg ha hr₁) (mul_nonneg hb hr₂)) with hr0 | hr_pos
      · have h1 : a * r₁ = 0 := by linarith [mul_nonneg ha hr₁, mul_nonneg hb hr₂]
        have h2 : b * r₂ = 0 := by linarith [mul_nonneg ha hr₁, mul_nonneg hb hr₂]
        exact ⟨0, le_rfl, η₁, hη₁, by rw [zero_smul, smul_smul, smul_smul, h1, h2,
          zero_smul, zero_smul, add_zero]⟩
      · let r : ℝ := a * r₁ + b * r₂
        refine ⟨r, hr_pos.le, ((a * r₁) / r) • η₁ + ((b * r₂) / r) • η₂,
          convex_clarkeSubdiff G x hη₁ hη₂ (div_nonneg (mul_nonneg ha hr₁) hr_pos.le)
            (div_nonneg (mul_nonneg hb hr₂) hr_pos.le) (by dsimp [r]; field_simp [hr_pos.ne']), ?_⟩
        rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
          mul_div_cancel₀ _ hr_pos.ne', mul_div_cancel₀ _ hr_pos.ne']
    have hNC_conv : Convex ℝ (N + C) := (convex_dualClarkeNormalCone Ω x).add hC_conv
    have hNC_closed : IsClosed ((WeakDual.toStrongDual (𝕜 := ℝ) (E := E)) ⁻¹' (N + C)) := by
      let WN : Set (WeakDual ℝ E) := WeakDual.toStrongDual ⁻¹' N
      let WC : Set (WeakDual ℝ E) := WeakDual.toStrongDual ⁻¹' C
      have hWN_cl : IsClosed WN := isClosed_preimage_toStrongDual_dualClarkeNormalCone Ω x
      have heq_pre : (WeakDual.toStrongDual (𝕜 := ℝ) (E := E)) ⁻¹' (N + C) = WN + WC := by
        ext φ
        refine ⟨fun ⟨ν, hν, ζ, hζ, hsum⟩ ↦ ⟨StrongDual.toWeakDual ν,
              by simpa [WN, WeakDual.toWeakDual_toStrongDual] using hν, StrongDual.toWeakDual ζ,
              by simpa [WC, WeakDual.toWeakDual_toStrongDual] using hζ,
              WeakDual.toStrongDual.injective (by simpa [map_add] using hsum)⟩,
          fun ⟨ν, hν, ζ, hζ, hsum⟩ ↦ ⟨WeakDual.toStrongDual ν, hν, WeakDual.toStrongDual ζ, hζ,
            by rw [← hsum, map_add]⟩⟩
      rw [heq_pre, ← closure_subset_iff_isClosed]; intro φ₀ hφ₀
      let U : Set (WeakDual ℝ E) := {φ : WeakDual ℝ E | φ₀ dBar - 1 < φ dBar}
      let H : Set (WeakDual ℝ E) := {φ : WeakDual ℝ E | φ₀ dBar - 1 ≤ φ dBar}
      have hφ₀_UH : φ₀ ∈ closure ((WN + WC) ∩ H) := mem_closure_iff_nhds.2 fun V hV ↦ by
        obtain ⟨y, hyVU, hyW⟩ := mem_closure_iff_nhds.1 hφ₀ (V ∩ U)
          (Filter.inter_mem hV
            ((isOpen_Ioi.preimage (WeakDual.continuous_eval continuous_id dBar)).mem_nhds
              (show φ₀ dBar - 1 < φ₀ dBar by linarith)))
        exact ⟨y, hyVU.1, hyW, show φ₀ dBar - 1 ≤ y dBar from le_of_lt hyVU.2⟩
      set δ : ℝ := -(clarkeDirDeriv G x dBar).toReal
      have hδ : 0 < δ := by
        have hlt_r : (clarkeDirDeriv G x dBar).toReal < 0 := by
          rwa [← hKG.coe_toReal_clarkeDirDeriv dBar, ← EReal.coe_zero,
            EReal.coe_lt_coe_iff] at hdBar_lt
        dsimp [δ]; linarith
      let R : ℝ := max 0 ((1 - φ₀ dBar) / δ)
      let KR : Set (WeakDual ℝ E) := (fun p : ℝ × WeakDual ℝ E ↦ p.1 • p.2) ''
        (Set.Icc 0 R ×ˢ (StrongDual.toWeakDual '' clarkeSubdiff G x))
      have hWKR_cl : IsClosed ((WN + KR) ∩ H) :=
        (hWN_cl.add_right_of_isCompact ((isCompact_Icc.prod
          (isCompact_toWeakDual_clarkeSubdiff hKG)).image continuous_smul)).inter
          (isClosed_Ici.preimage (WeakDual.continuous_eval continuous_id dBar))
      have heq_inter : (WN + WC) ∩ H = (WN + KR) ∩ H := by
        refine Subset.antisymm (fun φ ⟨⟨ν, hν, ζ, hζ, hsum⟩, hH⟩ ↦ ⟨?_, hH⟩)
          (fun φ ⟨⟨ν, hν, ζ, hζ, hsum⟩, hH⟩ ↦ ⟨⟨ν, hν, ζ, ?_, hsum⟩, hH⟩)
        · obtain ⟨r, hr0, η, hη, hrη⟩ := hζ
          have hν_le : ν dBar ≤ 0 := (mem_dualClarkeNormalCone_iff.1 hν).2 dBar hdBar_tan
          have hη_le : η dBar ≤ -δ := by
            have := ((mem_clarkeSubdiff_iff.1 hη dBar).trans_eq
              (hKG.coe_toReal_clarkeDirDeriv dBar).symm)
            rw [EReal.coe_le_coe_iff] at this; dsimp [δ]; linarith
          have hζ_eq : ζ = r • StrongDual.toWeakDual η := WeakDual.toStrongDual.injective
            (by rw [map_smul, StrongDual.toStrongDual_toWeakDual, hrη])
          have hφ_bd : φ₀ dBar - 1 ≤ ν dBar + r * η dBar := by
            have h1 : φ₀ dBar - 1 ≤ φ dBar := hH
            rw [← hsum, hζ_eq] at h1; exact h1
          have h_rη : r * η dBar ≤ r * (-δ) := mul_le_mul_of_nonneg_left hη_le hr0
          have hr_le : r ≤ R := le_max_of_le_right ((le_div_iff₀ hδ).2 (by linarith))
          exact ⟨ν, hν, ζ, ⟨(r, StrongDual.toWeakDual η), ⟨⟨hr0, hr_le⟩, η, hη, rfl⟩,
            hζ_eq.symm⟩, hsum⟩
        · obtain ⟨⟨r, η⟩, ⟨⟨hr0, _⟩, η', hη', rfl⟩, rfl⟩ := hζ
          exact ⟨r, hr0, η', hη', by rw [map_smul, StrongDual.toStrongDual_toWeakDual]⟩
      rw [heq_inter, hWKR_cl.closure_eq] at hφ₀_UH
      exact (Set.inter_subset_left.trans (Set.add_subset_add Subset.rfl (by
        rintro _ ⟨⟨r, η⟩, ⟨⟨hr0, _⟩, η', hη', rfl⟩, rfl⟩
        exact ⟨r, hr0, η', hη', by rw [map_smul, StrongDual.toStrongDual_toWeakDual]⟩))) hφ₀_UH
    intro ζ hζ; by_contra hnot
    rw [← weakStarClosure_eq_self_of_isClosed hNC_closed] at hnot
    obtain ⟨v, u, hlt, hu_lt⟩ := exists_weakStar_sep_of_notMem_weakStarClosure hNC_conv hnot
    rw [weakStarClosure_eq_self_of_isClosed hNC_closed] at hlt
    have h0_N : (0 : StrongDual ℝ E) ∈ N := zero_mem_dualClarkeNormalCone_iff.2 (subset_closure hx)
    have h0_C : (0 : StrongDual ℝ E) ∈ C :=
      let ⟨η₀, hη₀⟩ := hKG.nonempty_clarkeSubdiff; ⟨0, le_rfl, η₀, hη₀, zero_smul ℝ η₀⟩
    have hu_pos : 0 < u := by simpa using hlt 0 (by simpa using Set.add_mem_add h0_N h0_C)
    have hv_tan : v ∈ distClarkeTangentCone Ω x := by
      refine mem_of_forall_mem_dualPolarCone_nonpos
        (zero_mem_distClarkeTangentCone_iff.2 (subset_closure hx))
        (isClosed_distClarkeTangentCone Ω x) (convex_distClarkeTangentCone Ω x)
        (fun c hc w hw ↦ smul_mem_distClarkeTangentCone hc hw) fun ν hν ↦ ?_
      by_contra hpos; push Not at hpos
      have hstrict := hlt ((u / ν v) • ν + 0) (Set.add_mem_add
        (smul_mem_dualClarkeNormalCone (div_nonneg hu_pos.le hpos.le) ⟨subset_closure hx, hν⟩)
        h0_C)
      rw [add_zero, smul_apply, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at hstrict
      exact lt_irrefl u hstrict
    have hv_G : clarkeDirDeriv G x v ≤ 0 := by
      obtain ⟨η₀, hη₀, heq⟩ := hKG.exists_mem_clarkeSubdiff_apply_eq v
      rw [← heq, EReal.coe_nonpos]
      by_contra hpos; push Not at hpos
      have hstrict := hlt (0 + (u / η₀ v) • η₀) (Set.add_mem_add h0_N
        ⟨u / η₀ v, div_nonneg hu_pos.le hpos.le, η₀, hη₀, rfl⟩)
      rw [zero_add, smul_apply, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at hstrict
      exact lt_irrefl u hstrict
    linarith [(mem_dualClarkeNormalCone_iff.1 hζ).2 v (htan_sub ⟨hv_tan, hv_G⟩)]

end BanachClarkeCalculus

/-! ### Section 4: Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive tangent witness on `Set.Ici (0 : ℝ)` at `0`. -/
theorem one_mem_distClarkeTangentCone_Ici_zero :
    (1 : ℝ) ∈ distClarkeTangentCone (Set.Ici (0 : ℝ)) 0 := by
  simpa using sub_mem_distClarkeTangentCone_of_convex (convex_Ici (0 : ℝ))
    (Set.mem_Ici.2 le_rfl : (0 : ℝ) ∈ Set.Ici 0) (by norm_num : (1 : ℝ) ∈ Set.Ici 0)

/-- Negative tangent witness on `Set.Ici (0 : ℝ)` at `0`. -/
theorem neg_one_notMem_distClarkeTangentCone_Ici_zero :
    (-1 : ℝ) ∉ distClarkeTangentCone (Set.Ici (0 : ℝ)) 0 := by
  intro hmem
  rw [distClarkeTangentCone_eq_posTangentConeAt_of_convex (convex_Ici (0 : ℝ))
      (Set.mem_Ici.2 le_rfl),
    posTangentConeAt_eq_closure_cone_of_convex (convex_Ici (0 : ℝ))
      (Set.mem_Ici.2 le_rfl)] at hmem
  have hsub : {v : ℝ | ∃ t : ℝ, 0 ≤ t ∧ ∃ y ∈ Set.Ici (0 : ℝ), v = t • (y - 0)} ⊆
      Set.Ici (0 : ℝ) := by
    rintro _ ⟨t, ht, y, hy, rfl⟩; exact mul_nonneg ht (by simpa using hy)
  have hle := closure_minimal hsub isClosed_Ici hmem; norm_num at hle

/-- Exact distance Clarke tangent cone of `Set.Ici (0 : ℝ)` at `0`. -/
theorem distClarkeTangentCone_Ici_zero :
    distClarkeTangentCone (Set.Ici (0 : ℝ)) 0 = Set.Ici 0 := by
  ext v
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · rw [distClarkeTangentCone_eq_posTangentConeAt_of_convex (convex_Ici (0 : ℝ))
        (Set.mem_Ici.2 le_rfl),
      posTangentConeAt_eq_closure_cone_of_convex (convex_Ici (0 : ℝ))
        (Set.mem_Ici.2 le_rfl)] at hv
    refine closure_minimal ?_ isClosed_Ici hv
    rintro _ ⟨t, ht, y, hy, rfl⟩; exact mul_nonneg ht (by simpa using hy)
  · simpa [sub_zero, smul_eq_mul, mul_one] using
      smul_mem_distClarkeTangentCone hv one_mem_distClarkeTangentCone_Ici_zero

/-- Positive normal witness on `Set.Ici (0 : ℝ)` at `0`: `-id ∈ dualClarkeNormalCone (Set.Ici 0) 0`.
-/
theorem neg_id_mem_dualClarkeNormalCone_Ici_zero :
    (-ContinuousLinearMap.id ℝ ℝ) ∈ dualClarkeNormalCone (Set.Ici (0 : ℝ)) 0 := by
  rw [mem_dualClarkeNormalCone_iff_of_convex (convex_Ici (0 : ℝ)) (Set.mem_Ici.2 le_rfl)]
  intro y hy; simpa using hy

/-- Negative normal witness on `Set.Ici (0 : ℝ)` at `0`: `id ∉ dualClarkeNormalCone (Set.Ici 0) 0`.
-/
theorem id_notMem_dualClarkeNormalCone_Ici_zero :
    ContinuousLinearMap.id ℝ ℝ ∉ dualClarkeNormalCone (Set.Ici (0 : ℝ)) 0 := by
  intro hmem
  rw [mem_dualClarkeNormalCone_iff_of_convex (convex_Ici (0 : ℝ)) (Set.mem_Ici.2 le_rfl)] at hmem
  have h1 := hmem 1 (by norm_num : (1 : ℝ) ∈ Set.Ici 0); norm_num at h1

private lemma isLocallyLipschitzAt_linear_mul (c x₀ : ℝ) :
    IsLocallyLipschitzAt (fun x : ℝ ↦ c * x) x₀ :=
  (isLocallyLipschitzAt_iff).2 ⟨|c|, (isLocallyLipschitzWithAt_iff).2
    ⟨abs_nonneg c, Set.univ, univ_mem, fun y _ z _ ↦ by
      rw [← mul_sub, abs_mul, Real.norm_eq_abs]⟩⟩

private lemma clarkeDirDeriv_max_linear_zero (v : ℝ) :
    clarkeDirDeriv (fun x : ℝ ↦ max x (-2 * x)) 0 v = ((max v (-2 * v) : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · rw [clarkeDirDeriv_def]; refine ereal_limsup_le_of_eventually_le ?_
    filter_upwards [prod_mem_prod univ_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))]
      with p ⟨_, (hp_pos : 0 < p.2)⟩
    have h1 : max (p.1 + p.2 * v) (-2 * (p.1 + p.2 * v)) ≤
        max p.1 (-2 * p.1) + p.2 * max v (-2 * v) :=
      max_le (by linarith [le_max_left p.1 (-2 * p.1),
          mul_le_mul_of_nonneg_left (le_max_left v (-2 * v)) hp_pos.le])
        (by linarith [le_max_right p.1 (-2 * p.1),
          mul_le_mul_of_nonneg_left (le_max_right v (-2 * v)) hp_pos.le])
    rw [EReal.coe_le_coe_iff, div_le_iff₀ hp_pos, smul_eq_mul]; linarith
  · refine (ereal_le_limsup_of_eventually_le ?_).trans
      (limsup_slice_le_clarkeDirDeriv (fun x : ℝ ↦ max x (-2 * x)) 0 v)
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t (ht0 : 0 < t)
    have hmax : max (t * v) (-2 * (t * v)) = t * max v (-2 * v) := by
      rw [show (-2 : ℝ) * (t * v) = t * (-2 * v) by ring, ← mul_max_of_nonneg _ _ ht0.le]
    simp only [zero_add, smul_eq_mul, mul_zero, max_self, sub_zero, hmax,
      mul_div_cancel_left₀ _ ht0.ne']; exact le_rfl

/-- Exact Clarke subdifferential of `x ↦ max x (-2 * x)` at `0`:
`clarkeSubdiff (fun x : ℝ ↦ max x (-2 * x)) 0 = {ξ : ℝ →L[ℝ] ℝ | ξ 1 ∈ Set.Icc (-2) 1}`. -/
theorem clarkeSubdiff_max_linear_zero :
    clarkeSubdiff (fun x : ℝ ↦ max x (-2 * x)) 0 =
      {ξ : ℝ →L[ℝ] ℝ | ξ 1 ∈ Set.Icc (-2) 1} := by
  ext ξ; rw [mem_clarkeSubdiff_iff, Set.mem_ofPred_eq, mem_Icc]
  refine ⟨fun h ↦ ?_, fun ⟨hlo, hhi⟩ v ↦ ?_⟩
  · have h1 := h 1; have hm1 := h (-1)
    rw [clarkeDirDeriv_max_linear_zero, EReal.coe_le_coe_iff] at h1 hm1
    rw [ξ.map_neg] at hm1; norm_num at h1 hm1; exact ⟨by linarith, h1⟩
  · rw [clarkeDirDeriv_max_linear_zero, EReal.coe_le_coe_iff,
      show ξ v = v * ξ 1 by simpa [smul_eq_mul] using ξ.map_smul v (1 : ℝ)]
    rcases le_or_gt 0 v with hv | hv
    · exact ((mul_le_mul_of_nonneg_left hhi hv).trans_eq (mul_one v)).trans (le_max_left _ _)
    · exact ((mul_le_mul_of_nonpos_left hlo hv.le).trans_eq (by ring)).trans (le_max_right _ _)

/-- Active convex-combination decomposition of `-(1 / 2) • id` in
`clarkeSubdiff (fun x ↦ max x (-2 * x)) 0` via `clarkeSubdiff_sup'_subset`. -/
theorem exists_weights_clarkeSubdiff_max_linear_zero :
    let φ : Fin 2 → ℝ → ℝ := fun i x ↦ if i = 0 then x else -2 * x
    (-(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) ∈
        clarkeSubdiff (fun x ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ φ i x) 0 ∧
      ∃ (w : Fin 2 → ℝ) (z : Fin 2 → StrongDual ℝ ℝ),
        (∀ i ∈ Finset.univ, 0 ≤ w i) ∧ ∑ i ∈ Finset.univ, w i = 1 ∧
        (∀ i ∈ Finset.univ, w i * (φ i 0 -
          Finset.univ.sup' Finset.univ_nonempty fun j ↦ φ j 0) = 0) ∧
        (∀ i ∈ Finset.univ, z i ∈ clarkeSubdiff (φ i) 0) ∧
        -(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ = ∑ i ∈ Finset.univ, w i • z i := by
  let φ : Fin 2 → ℝ → ℝ := fun i x ↦ if i = 0 then x else -2 * x
  have hsup_eq : (fun x : ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ φ i x) =
      fun x : ℝ ↦ max x (-2 * x) := by
    ext x
    exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> simp [φ])
      (max_le (by simp [φ]) (by simp [φ]))
  have hmem : -(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ ∈
      clarkeSubdiff (fun x ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ φ i x) 0 := by
    rw [hsup_eq, clarkeSubdiff_max_linear_zero]
    simp only [Set.mem_ofPred_eq, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, mul_one, mem_Icc]
    norm_num
  have hφ_lip : ∀ i ∈ (Finset.univ : Finset (Fin 2)), IsLocallyLipschitzAt (φ i) 0 := fun i _ ↦ by
    fin_cases i
    · simpa [φ] using isLocallyLipschitzAt_linear_mul 1 0
    · simpa [φ] using isLocallyLipschitzAt_linear_mul (-2) 0
  exact ⟨hmem, clarkeSubdiff_sup'_subset Finset.univ_nonempty hφ_lip hmem⟩

private lemma hasStrictFDerivAt_sq_zero :
    HasStrictFDerivAt (fun x : ℝ ↦ x ^ 2) (0 : ℝ →L[ℝ] ℝ) 0 := by
  convert (hasStrictDerivAt_pow 2 (0 : ℝ)).hasStrictFDerivAt using 1
  exact ContinuousLinearMap.ext fun v ↦ by simp

/-- On `Ω = Set.univ` with `G x = x ^ 2` at `0`, Clarke's Slater condition fails. -/
theorem not_exists_slater_sq_zero :
    ¬ ∃ dBar ∈ distClarkeTangentCone (Set.univ : Set ℝ) 0,
      clarkeDirDeriv (fun x : ℝ ↦ x ^ 2) 0 dBar < 0 := by
  rintro ⟨dBar, _, hlt⟩; rw [hasStrictFDerivAt_sq_zero.clarkeDirDeriv_eq dBar] at hlt; simp at hlt

/-- On `Ω = Set.univ` with `G x = x ^ 2` at `0`, `ContinuousLinearMap.id ℝ ℝ` lies in
`dualClarkeNormalCone (Set.univ ∩ {y | y ^ 2 ≤ 0}) 0`. -/
theorem id_mem_dualClarkeNormalCone_univ_inter_sq_le_zero :
    ContinuousLinearMap.id ℝ ℝ ∈
      dualClarkeNormalCone ((Set.univ : Set ℝ) ∩ {y : ℝ | y ^ 2 ≤ 0}) 0 := by
  have heq : (Set.univ : Set ℝ) ∩ {y : ℝ | y ^ 2 ≤ 0} = {0} := by ext y; simp [sq_nonpos_iff]
  rw [heq, mem_dualClarkeNormalCone_iff_of_convex (convex_singleton 0) (mem_singleton 0)]
  intro y hy; simp [mem_singleton_iff.1 hy]

/-- On `Ω = Set.univ` with `G x = x ^ 2` at `0`, `ContinuousLinearMap.id ℝ ℝ` does not lie in
`dualClarkeNormalCone Set.univ 0 + ℝ_+ * clarkeSubdiff (· ^ 2) 0`. -/
theorem id_notMem_dualClarkeNormalCone_univ_add_clarkeSubdiff_sq_zero :
    ContinuousLinearMap.id ℝ ℝ ∉
      dualClarkeNormalCone (Set.univ : Set ℝ) 0 +
        {ζ : StrongDual ℝ ℝ |
          ∃ r : ℝ, 0 ≤ r ∧ ∃ η ∈ clarkeSubdiff (fun x : ℝ ↦ x ^ 2) 0, r • η = ζ} := by
  have hN : dualClarkeNormalCone (Set.univ : Set ℝ) 0 = {0} := by
    ext ξ; rw [mem_dualClarkeNormalCone_iff_of_convex convex_univ (mem_univ 0), mem_singleton_iff]
    refine ⟨fun h ↦ ContinuousLinearMap.ext fun v ↦ ?_, fun h y _ ↦ by simp [h]⟩
    have h1 := h 1 (mem_univ 1); have hm1 := h (-1) (mem_univ (-1))
    simp only [sub_zero, ξ.map_neg] at h1 hm1
    rw [show v = v • (1 : ℝ) by simp, ξ.map_smul, smul_eq_mul]
    have hξ1 : ξ 1 = 0 := by linarith
    simp [hξ1]
  rw [hN, hasStrictFDerivAt_sq_zero.clarkeSubdiff_eq_singleton]
  rintro ⟨ν, hν, ζ, ⟨r, _, η, hη, rfl⟩, hsum⟩
  rw [mem_singleton_iff] at hν hη; subst hν; subst hη
  simp only [smul_zero, add_zero] at hsum
  have h1 := DFunLike.congr_fun hsum 1; simp at h1

/-- Sharpness witness: without Clarke's Slater constraint qualification, the Hiriart-Urruty
inclusion `dualClarkeNormalCone_inter_le_zero_subset` fails for `Ω = Set.univ`, `G x = x ^ 2`,
at `0`. -/
theorem not_dualClarkeNormalCone_inter_sq_le_zero_subset :
    ¬ (dualClarkeNormalCone ((Set.univ : Set ℝ) ∩ {y : ℝ | y ^ 2 ≤ 0}) 0 ⊆
        dualClarkeNormalCone (Set.univ : Set ℝ) 0 +
          {ζ : StrongDual ℝ ℝ |
            ∃ r : ℝ, 0 ≤ r ∧ ∃ η ∈ clarkeSubdiff (fun x : ℝ ↦ x ^ 2) 0, r • η = ζ}) :=
  fun hsub ↦ id_notMem_dualClarkeNormalCone_univ_add_clarkeSubdiff_sq_zero
    (hsub id_mem_dualClarkeNormalCone_univ_inter_sq_le_zero)

end Witnesses

end PaperLib.VariationalAnalysis
