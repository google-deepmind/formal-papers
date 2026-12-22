/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.DirectionalDerivative
public import PaperLib.Optimization.Minimax.CompactDanskinSubdiff
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.UniformSpace.Dini

/-!
# Support Functions, Convex Taylor Expansion, and Componentwise Max Subdifferentials

First-order nonsmooth convex analysis tools on real inner product spaces supporting Boltyanski
tangent-cone approximations:

1. **Support functions**: `Optimization.supportFun` of a subset `K` in a real inner product space,
   with `@[simp, grind =]` evaluation at `0` and singletons, upper-bound characterizations,
   nonnegative homogeneity, subadditivity, global Lipschitz continuity on compact sets, and
   convexity.
2. **Subdifferential transport, compactness, and differentiable singletons**: isometric
   correspondence between `TauCeti.subdifferential (innerₗ E)` and
   `TauCeti.subdifferential (topDualPairing ℝ E).flip` via `InnerProductSpace.toDual`,
   nonemptiness at continuity points, compactness of `∂f(x)` in finite dimensions, singleton
   collapse `∂f(x) = {(toDual ℝ E).symm D}` at Fréchet differentiability points, and the
   Moreau–Rockafellar identity `supportFun (∂f(x)) v = rightDirDeriv f x v`.
3. **First-order convex Taylor expansion**: uniform directional secant convergence on the unit
   sphere via Dini's theorem, yielding `f (x + h) - f x - supportFun (∂f(x)) h = o(‖h‖)` as
   `h → 0` in finite dimensions.
4. **Separable-sum and componentwise finite-maximum subdifferentials**: coordinatewise
   subdifferential inclusion `Optimization.subdifferential_piLp_sum_subset` for finite sums on
   `PiLp 2`, active-index convex-combination decomposition
   `Optimization.subdifferential_finsetSup_pi_subset` for `z ↦ sup_j f j (z j)` via compact
   Danskin calculus, plus Euclidean `ℝ²` positive and non-differentiable kink witnesses.

## Main declarations

* `Optimization.supportFun`, `Optimization.supportFun_def`, `Optimization.supportFun_zero`,
  `Optimization.supportFun_singleton`, `Optimization.bddAbove_inner_of_isCompact`,
  `Optimization.le_supportFun`, `Optimization.supportFun_le_iff`,
  `Optimization.supportFun_smul_of_nonneg`, `Optimization.supportFun_add_le`,
  `Optimization.abs_supportFun_sub_le`, `Optimization.convexOn_supportFun`,
  `Optimization.continuous_supportFun`.
* `Optimization.mem_subdifferential_innerₗ_iff_toDual`,
  `Optimization.nonempty_subdifferential_innerₗ_of_convexOn`,
  `Optimization.nonempty_subdifferential_innerₗ_of_finiteDimensional`,
  `Optimization.isCompact_subdifferential_innerₗ`,
  `Optimization.subdifferential_innerₗ_eq_singleton_of_hasFDerivAt`,
  `Optimization.supportFun_subdifferential_eq_rightDirDeriv`,
  `Optimization.supportFun_subdifferential_eq_rightDirDeriv_of_finiteDimensional`.
* `Optimization.hasLittleO_sub_supportFun_subdifferential`.
* `Optimization.subdifferential_piLp_sum_subset`,
  `Optimization.subdifferential_finsetSup_pi_subset`.
* `Optimization.supportFun_abs_subdifferential_witness`,
  `Optimization.not_hasFDerivAt_abs_zero_witness`.

## References

* Cristina Cipriani, Alessandro Scagliotti, Tobias Wöhrer, *A minimax optimal control approach
  for robust neural ODEs*, arXiv:2310.17584 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators RealInnerProductSpace

namespace Optimization

/-! ### Support functions on real inner product spaces -/

section SupportFunction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The support function `x ↦ sSup ((fun p ↦ inner ℝ p x) '' K)` of a set `K` in a real inner
product space `E`. -/
noncomputable def supportFun (K : Set E) (x : E) : ℝ :=
  sSup ((fun p : E ↦ inner ℝ p x) '' K)

/-- Definitional unfolding of `Optimization.supportFun`. -/
theorem supportFun_def (K : Set E) (x : E) :
    supportFun K x = sSup ((fun p : E ↦ inner ℝ p x) '' K) := rfl

/-- Evaluating `Optimization.supportFun` of a nonempty set `K` at `0` yields `0`. -/
@[simp, grind =]
theorem supportFun_zero (K : Set E) (hK : K.Nonempty) : supportFun K 0 = 0 := by
  obtain ⟨p₀, hp₀⟩ := hK
  have himg : (fun p : E ↦ inner ℝ p (0 : E)) '' K = {(0 : ℝ)} := by
    ext r
    simp only [Set.mem_image, inner_zero_right, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨p₀, hp₀, hr.symm⟩⟩
  rw [supportFun_def, himg, csSup_singleton]

/-- Evaluating `Optimization.supportFun` on a singleton `{p}` yields `inner ℝ p x`. -/
@[simp, grind =]
theorem supportFun_singleton (p x : E) : supportFun {p} x = inner ℝ p x := by
  rw [supportFun_def, Set.image_singleton, csSup_singleton]

/-- For a compact set `K ⊆ E` and `x : E`, `{inner ℝ p x | p ∈ K}` is bounded above. -/
theorem bddAbove_inner_of_isCompact {K : Set E} (hK : IsCompact K) (x : E) :
    BddAbove ((fun p : E ↦ inner ℝ p x) '' K) :=
  (hK.image (continuous_id.inner continuous_const)).bddAbove

/-- Every `p ∈ K` in a compact set `K` satisfies `inner ℝ p x ≤ supportFun K x`. -/
theorem le_supportFun {K : Set E} (hK : IsCompact K) {p : E} (hp : p ∈ K) (x : E) :
    inner ℝ p x ≤ supportFun K x :=
  le_csSup (bddAbove_inner_of_isCompact hK x) ⟨p, hp, rfl⟩

/-- Upper-bound equivalence for `Optimization.supportFun` on a nonempty compact set `K`. -/
theorem supportFun_le_iff {K : Set E} (hK : K.Nonempty) (hKc : IsCompact K) {x : E} {b : ℝ} :
    supportFun K x ≤ b ↔ ∀ p ∈ K, inner ℝ p x ≤ b := by
  refine ⟨fun h p hp ↦ (le_supportFun hKc hp x).trans h, fun h ↦ csSup_le (hK.image _) ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact h p hp

/-- Nonnegative positive homogeneity of `Optimization.supportFun`: for `0 ≤ r` and nonempty `K`
with `BddAbove ((fun p ↦ inner ℝ p x) '' K)`, `supportFun K (r • x) = r * supportFun K x`. -/
theorem supportFun_smul_of_nonneg {K : Set E} (hK : K.Nonempty) {x : E}
    (hKb : BddAbove ((fun p : E ↦ inner ℝ p x) '' K)) {r : ℝ} (hr : 0 ≤ r) :
    supportFun K (r • x) = r * supportFun K x := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [supportFun_zero K hK]
  · refine le_antisymm ?_ ?_
    · refine csSup_le (hK.image _) ?_
      rintro _ ⟨p, hp, rfl⟩
      dsimp only
      rw [real_inner_smul_right]
      exact mul_le_mul_of_nonneg_left (le_csSup hKb ⟨p, hp, rfl⟩) hr_pos.le
    · rw [← le_div_iff₀' hr_pos]
      refine csSup_le (hK.image _) ?_
      rintro _ ⟨p, hp, rfl⟩
      have hbdd_rx : BddAbove ((fun q : E ↦ inner ℝ q (r • x)) '' K) := by
        obtain ⟨M, hM⟩ := hKb
        refine ⟨r * M, ?_⟩
        rintro _ ⟨q, hq, rfl⟩
        dsimp only
        rw [real_inner_smul_right]
        exact mul_le_mul_of_nonneg_left (hM ⟨q, hq, rfl⟩) hr_pos.le
      have hle := le_csSup hbdd_rx ⟨p, hp, rfl⟩
      dsimp only at hle ⊢
      rw [real_inner_smul_right] at hle
      exact (le_div_iff₀' hr_pos).2 hle

/-- Subadditivity of `Optimization.supportFun` for a nonempty compact set `K`. -/
theorem supportFun_add_le {K : Set E} (hK : K.Nonempty) (hKc : IsCompact K) (x y : E) :
    supportFun K (x + y) ≤ supportFun K x + supportFun K y := by
  refine (supportFun_le_iff hK hKc).2 fun p hp ↦ ?_
  rw [inner_add_right]
  exact add_le_add (le_supportFun hKc hp x) (le_supportFun hKc hp y)

/-- Global Lipschitz bound for `Optimization.supportFun` on a nonempty compact set `K` bounded in
norm by `M`: `|supportFun K x - supportFun K y| ≤ M * ‖x - y‖`. -/
theorem abs_supportFun_sub_le {K : Set E} (hK : K.Nonempty) (hKc : IsCompact K) {M : ℝ}
    (hM : ∀ p ∈ K, ‖p‖ ≤ M) (x y : E) :
    |supportFun K x - supportFun K y| ≤ M * ‖x - y‖ := by
  have hnorm_bound (z : E) : supportFun K z ≤ M * ‖z‖ := by
    refine (supportFun_le_iff hK hKc).2 fun p hp ↦ ?_
    calc inner ℝ p z ≤ |inner ℝ p z| := le_abs_self _
      _ ≤ ‖p‖ * ‖z‖ := abs_real_inner_le_norm p z
      _ ≤ M * ‖z‖ := mul_le_mul_of_nonneg_right (hM p hp) (norm_nonneg z)
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · have hadd : supportFun K x ≤ supportFun K y + supportFun K (x - y) := by
      simpa [add_sub_cancel] using supportFun_add_le hK hKc y (x - y)
    linarith [hnorm_bound (x - y)]
  · have hadd : supportFun K y ≤ supportFun K x + supportFun K (y - x) := by
      simpa [add_sub_cancel] using supportFun_add_le hK hKc x (y - x)
    have hle := hnorm_bound (y - x)
    rw [norm_sub_rev] at hle
    linarith

/-- Global convexity of `Optimization.supportFun K` for any nonempty compact set `K`. -/
theorem convexOn_supportFun {K : Set E} (hK : K.Nonempty) (hKc : IsCompact K) :
    ConvexOn ℝ Set.univ (supportFun K) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  calc supportFun K (a • x + b • y)
      ≤ supportFun K (a • x) + supportFun K (b • y) := supportFun_add_le hK hKc _ _
    _ = a * supportFun K x + b * supportFun K y := by
        rw [supportFun_smul_of_nonneg hK (bddAbove_inner_of_isCompact hKc x) ha,
          supportFun_smul_of_nonneg hK (bddAbove_inner_of_isCompact hKc y) hb]
    _ = a • supportFun K x + b • supportFun K y := by simp only [smul_eq_mul]

/-- Continuity of `Optimization.supportFun K` for any nonempty compact set `K`. -/
theorem continuous_supportFun {K : Set E} (hK : K.Nonempty) (hKc : IsCompact K) :
    Continuous (supportFun K) := by
  obtain ⟨M, hM⟩ := hKc.isBounded.exists_norm_le
  refine Metric.continuous_iff.2 fun x ε hε ↦ ?_
  have hM_pos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  refine ⟨ε / max M 1, div_pos hε hM_pos, fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy
  rw [Real.dist_eq]
  calc |supportFun K y - supportFun K x|
      ≤ max M 1 * ‖y - x‖ :=
        abs_supportFun_sub_le hK hKc (fun p hp ↦ (hM p hp).trans (le_max_left M 1)) y x
    _ < max M 1 * (ε / max M 1) := mul_lt_mul_of_pos_left hy hM_pos
    _ = ε := mul_div_cancel₀ ε hM_pos.ne'

end SupportFunction

/-! ### Subdifferential transport, compactness, and max-formula -/

section SubdifferentialTransport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Isometric transport between `TauCeti.subdifferential (innerₗ E)` and
`TauCeti.subdifferential (topDualPairing ℝ E).flip` via `InnerProductSpace.toDual`. -/
theorem mem_subdifferential_innerₗ_iff_toDual [CompleteSpace E] {g : E → EReal} {x p : E} :
    p ∈ TauCeti.subdifferential (innerₗ E) g x ↔
      InnerProductSpace.toDual ℝ E p ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip g x := by
  simp [TauCeti.mem_subdifferential_iff, LinearMap.flip_apply, topDualPairing_apply,
    InnerProductSpace.toDual_apply_apply, innerₗ_apply_apply, real_inner_comm]

/-- Nonemptiness of the inner-product subdifferential of a globally convex function at a point of
continuity in a real Hilbert space. -/
theorem nonempty_subdifferential_innerₗ_of_convexOn [CompleteSpace E] {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {x : E} (hcont : ContinuousAt f x) :
    (TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x).Nonempty := by
  obtain ⟨ℓ, hℓ⟩ := TauCeti.nonempty_subdifferential_ite (S := Set.univ) hf
    (by simp : x ∈ interior (Set.univ : Set E)) hcont
  refine ⟨(InnerProductSpace.toDual ℝ E).symm ℓ, mem_subdifferential_innerₗ_iff_toDual.2 ?_⟩
  simpa using hℓ

/-- Nonemptiness of the inner-product subdifferential of a globally convex function in finite
dimensions. -/
theorem nonempty_subdifferential_innerₗ_of_finiteDimensional [FiniteDimensional ℝ E] {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (x : E) :
    (TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x).Nonempty :=
  nonempty_subdifferential_innerₗ_of_convexOn hf hf.locallyLipschitz.continuous.continuousAt

/-- In finite dimensions, the inner-product subdifferential `∂f(x)` of a globally convex function
`f : E → ℝ` is compact. -/
theorem isCompact_subdifferential_innerₗ [FiniteDimensional ℝ E] {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (x : E) :
    IsCompact (TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x) := by
  have hcl : IsClosed (TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x) := by
    have heq : TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x =
        ⋂ y : E, {p : E | f x + inner ℝ p (y - x) ≤ f y} := by
      ext p
      simp only [TauCeti.mem_subdifferential_coe_iff, innerₗ_apply_apply, real_inner_comm,
        Set.mem_iInter, Set.mem_ofPred_eq]
    rw [heq]
    exact isClosed_iInter fun y ↦
      isClosed_le (continuous_const.add (continuous_id.inner continuous_const)) continuous_const
  obtain ⟨M, hM⟩ := (isCompact_closedBall x 1).bddAbove_image
    hf.locallyLipschitz.continuous.continuousOn
  have hbdd : Bornology.IsBounded
      (TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : E)]
    refine ⟨max (M - f x) 0, fun p hp ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hp0 : p = 0
    · rw [hp0, norm_zero]
      exact le_max_right _ _
    · have hp_pos : 0 < ‖p‖ := norm_pos_iff.2 hp0
      set y : E := x + (1 / ‖p‖) • p
      have hy_ball : y ∈ Metric.closedBall x 1 := by
        rw [Metric.mem_closedBall, dist_eq_norm, show y - x = (1 / ‖p‖) • p by simp [y],
          norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_cancel₀ hp_pos.ne']
      have hfy_le : f y ≤ M := hM ⟨y, hy_ball, rfl⟩
      have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ E) f).1 hp y
      rw [show y - x = (1 / ‖p‖) • p by simp [y], innerₗ_apply_apply, real_inner_smul_left,
        real_inner_self_eq_norm_sq] at hsub
      have hnorm : (1 / ‖p‖) * ‖p‖ ^ 2 = ‖p‖ := by field_simp [hp_pos.ne']
      rw [hnorm] at hsub
      exact le_trans (by linarith) (le_max_left (M - f x) 0)
  exact Metric.isCompact_of_isClosed_isBounded hcl hbdd

/-- At any point `x` where a globally convex function `f : E → ℝ` in a real Hilbert space has
Fréchet derivative `D`, its inner-product subdifferential `∂f(x)` is the singleton
`{(InnerProductSpace.toDual ℝ E).symm D}`. -/
theorem subdifferential_innerₗ_eq_singleton_of_hasFDerivAt [CompleteSpace E] {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {x : E} {D : StrongDual ℝ E} (hD : HasFDerivAt f D x) :
    TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x =
      {(InnerProductSpace.toDual ℝ E).symm D} := by
  set g₀ : E := (InnerProductSpace.toDual ℝ E).symm D
  have hg₀_inner : ∀ v : E, inner ℝ g₀ v = D v := fun v ↦
    InnerProductSpace.toDual_symm_apply
  ext p
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hp
    rw [TauCeti.mem_subdifferential_coe_iff] at hp
    have hle : ∀ v : E, inner ℝ p v ≤ D v := fun v ↦ by
      have hsec : ∀ t : ℝ, 0 < t → inner ℝ p v ≤ (f (x + t • v) - f x) / t := fun t ht ↦ by
        have hpt := hp (x + t • v)
        rw [innerₗ_apply_apply, add_sub_cancel_left, real_inner_smul_left] at hpt
        rw [real_inner_comm]
        exact (le_div_iff₀' ht).2 (by linarith)
      have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      have hD' : HasFDerivAt f D (x + (0 : ℝ) • v) := by simpa using hD
      have hd : HasDerivAt (f ∘ fun t : ℝ ↦ x + t • v) (D v) 0 := by
        simpa using (hD'.comp (0 : ℝ) hline.hasFDerivAt).hasDerivAt
      have ht_nhds : Tendsto (id : ℝ → ℝ) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) :=
        nhdsWithin_mono _ fun _ ht ↦ ne_of_gt ht
      have hlim : Tendsto (fun t : ℝ ↦ (f (x + t • v) - f x) / t) (𝓝[>] (0 : ℝ)) (𝓝 (D v)) := by
        simpa [Function.comp_apply, slope, vsub_eq_sub, sub_zero, div_eq_inv_mul] using
          hd.tendsto_slope_zero.comp ht_nhds
      exact ge_of_tendsto hlim (eventually_nhdsWithin_iff.2
        (Eventually.of_forall fun t ht ↦ hsec t (Set.mem_Ioi.1 ht)))
    have h1 := hle (p - g₀)
    rw [map_sub, ← hg₀_inner p, ← hg₀_inner g₀, inner_sub_right, real_inner_comm g₀ p] at h1
    have hsq : ‖p - g₀‖ ^ 2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_comm g₀ p]
      linarith
    exact sub_eq_zero.1 (norm_eq_zero.1
      (le_antisymm (by nlinarith [norm_nonneg (p - g₀)]) (norm_nonneg _)))
  · rintro rfl
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro z
    rw [innerₗ_apply_apply, real_inner_comm, hg₀_inner (z - x)]
    have hdir := TauCeti.rightDirDerivOn_le_secant hf (x := x) (u := z - x)
      ⟨1, zero_lt_one, Set.mem_univ _⟩ zero_lt_one (Set.mem_univ (z - x))
    simp only [one_smul, add_sub_cancel, div_one] at hdir
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • (z - x)) (z - x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (z - x)).const_add x
    have hD' : HasFDerivAt f D (x + (0 : ℝ) • (z - x)) := by simpa using hD
    have hd : HasDerivAt (f ∘ fun t : ℝ ↦ x + t • (z - x)) (D (z - x)) 0 := by
      simpa using (hD'.comp (0 : ℝ) hline.hasFDerivAt).hasDerivAt
    have hlim_dir := TauCeti.tendsto_rightDirDerivOn hf (Set.mem_univ x) (u := z - x)
      ⟨1, zero_lt_one, Set.mem_univ _, Set.mem_univ _⟩
    have ht_nhds : Tendsto (id : ℝ → ℝ) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) :=
      nhdsWithin_mono _ fun _ ht ↦ ne_of_gt ht
    have hlim_fd : Tendsto (fun t : ℝ ↦ (f (x + t • (z - x)) - f x) / t) (𝓝[>] (0 : ℝ))
        (𝓝 (D (z - x))) := by
      simpa [Function.comp_apply, slope, vsub_eq_sub, sub_zero, div_eq_inv_mul] using
        hd.tendsto_slope_zero.comp ht_nhds
    have heq_fd : TauCeti.rightDirDerivOn f Set.univ x (z - x) = D (z - x) :=
      tendsto_nhds_unique hlim_dir hlim_fd
    linarith

/-- **Moreau–Rockafellar support-function formula**: for globally convex `f : E → ℝ` continuous at
`x` in a real Hilbert space, `supportFun (∂f(x)) v = TauCeti.rightDirDeriv f x v`. -/
theorem supportFun_subdifferential_eq_rightDirDeriv [CompleteSpace E] {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {x : E} (hcont : ContinuousAt f x) (v : E) :
    supportFun (TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x) v =
      TauCeti.rightDirDeriv f x v := by
  have hmax := TauCeti.isGreatest_eval_subdifferential_coe hf hcont v
  have himg : ((fun p : E ↦ inner ℝ p v) ''
      TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x) =
      ((fun ℓ : StrongDual ℝ E ↦ ℓ v) ''
        TauCeti.subdifferential (topDualPairing ℝ E).flip (fun z ↦ (f z : EReal)) x) := by
    ext r
    simp only [Set.mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨InnerProductSpace.toDual ℝ E p, mem_subdifferential_innerₗ_iff_toDual.1 hp,
        InnerProductSpace.toDual_apply_apply⟩
    · rintro ⟨ℓ, hℓ, rfl⟩
      refine ⟨(InnerProductSpace.toDual ℝ E).symm ℓ, ?_, InnerProductSpace.toDual_symm_apply⟩
      rw [mem_subdifferential_innerₗ_iff_toDual, LinearIsometryEquiv.apply_symm_apply]
      exact hℓ
  rw [supportFun_def, himg]
  exact hmax.csSup_eq

/-- Finite-dimensional specialization of `supportFun_subdifferential_eq_rightDirDeriv`. -/
theorem supportFun_subdifferential_eq_rightDirDeriv_of_finiteDimensional [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (x v : E) :
    supportFun (TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x) v =
      TauCeti.rightDirDeriv f x v :=
  supportFun_subdifferential_eq_rightDirDeriv hf hf.locallyLipschitz.continuous.continuousAt v

end SubdifferentialTransport

/-! ### First-order convex Taylor expansion -/

section ConvexTaylor

/-- **First-order convex Taylor expansion**: in a finite-dimensional real inner product space `E`,
for any globally convex `f : E → ℝ` and base point `x : E`,
`f (x + h) - f x - supportFun (∂f(x)) h = o(‖h‖)` as `h → 0`. -/
theorem hasLittleO_sub_supportFun_subdifferential {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (x : E) :
    (fun h : E ↦ f (x + h) - f x -
      supportFun (TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x) h)
      =o[𝓝 (0 : E)] (fun h : E ↦ ‖h‖) := by
  set K := TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x
  have hf_cont : Continuous f := hf.locallyLipschitz.continuous
  have hK_ne : K.Nonempty := nonempty_subdifferential_innerₗ_of_finiteDimensional hf x
  have hK_comp : IsCompact K := isCompact_subdifferential_innerₗ hf x
  let F : ℕ → E → ℝ := fun n u ↦
    (f (x + ((1 : ℝ) / ((n : ℝ) + 1)) • u) - f x) / ((1 : ℝ) / ((n : ℝ) + 1))
  have hF_cont : ∀ n : ℕ, ContinuousOn (F n) (Metric.sphere (0 : E) 1) := fun n ↦
    ((hf_cont.comp (continuous_const.add (continuous_const.smul continuous_id))).sub
      continuous_const).div_const _ |>.continuousOn
  have hF_anti : ∀ u ∈ Metric.sphere (0 : E) 1, Antitone (F · u) := fun u _ m n hmn ↦ by
    have hm_pos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have hn_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hmn_le : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
      gcongr
    exact TauCeti.secant_mono_forward hf (Set.mem_univ x) hn_pos hmn_le (Set.mem_univ _)
  have hdir_cont : ContinuousOn (TauCeti.rightDirDeriv f x) (Metric.sphere (0 : E) 1) := by
    have hc : Continuous (TauCeti.rightDirDeriv f x) := by
      rw [show TauCeti.rightDirDeriv f x = TauCeti.rightDirDerivOn f Set.univ x from
        funext fun v ↦ (TauCeti.rightDirDerivOn_univ f x v).symm]
      exact TauCeti.continuous_rightDirDerivOn hf (by simp) hf_cont.continuousAt
    exact hc.continuousOn
  have h_tendsto : ∀ u ∈ Metric.sphere (0 : E) 1,
      Tendsto (F · u) atTop (𝓝 (TauCeti.rightDirDeriv f x u)) := fun u _ ↦ by
    have hlim := TauCeti.tendsto_rightDirDerivOn hf (Set.mem_univ x) (u := u)
      ⟨1, zero_lt_one, Set.mem_univ _, Set.mem_univ _⟩
    rw [TauCeti.rightDirDerivOn_univ] at hlim
    have ht_nhds : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        (Eventually.of_forall fun n ↦ Set.mem_Ioi.2 (by positivity))
    exact (hlim.comp ht_nhds).congr' (Eventually.of_forall fun _ ↦ rfl)
  have hunif : TendstoUniformlyOn F (TauCeti.rightDirDeriv f x) atTop (Metric.sphere (0 : E) 1) :=
    Antitone.tendstoUniformlyOn_of_forall_tendsto (isCompact_sphere (0 : E) 1)
      hF_cont hF_anti hdir_cont h_tendsto
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendstoUniformlyOn_iff.1 hunif ε hε).exists
  set δ : ℝ := 1 / ((N : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : E) hδ_pos] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg h)]
  by_cases hh0 : h = 0
  · simp [hh0, supportFun_zero K hK_ne]
  · have ht_pos : 0 < ‖h‖ := norm_pos_iff.2 hh0
    set t : ℝ := ‖h‖
    set u : E := t⁻¹ • h
    have hu_sphere : u ∈ Metric.sphere (0 : E) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 ht_pos.le), inv_mul_cancel₀ ht_pos.ne']
    have htu : t • u = h := smul_inv_smul₀ ht_pos.ne' h
    have hsec_lo : TauCeti.rightDirDeriv f x u ≤ (f (x + t • u) - f x) / t := by
      simpa only [TauCeti.rightDirDerivOn_univ] using
        TauCeti.rightDirDerivOn_le_secant hf ⟨1, zero_lt_one, Set.mem_univ _⟩
          ht_pos (Set.mem_univ _)
    have hsec_hi : (f (x + t • u) - f x) / t ≤ F N u :=
      TauCeti.secant_mono_forward hf (Set.mem_univ x) ht_pos hh.le (Set.mem_univ _)
    have hFN_lt : F N u < TauCeti.rightDirDeriv f x u + ε := by
      have hdist := hN u hu_sphere
      rw [Real.dist_eq, abs_sub_lt_iff] at hdist
      linarith
    have hq_abs : |(f (x + t • u) - f x) / t - TauCeti.rightDirDeriv f x u| ≤ ε :=
      abs_le.2 ⟨by linarith, by linarith⟩
    have hsup_h : supportFun K h = t * TauCeti.rightDirDeriv f x u := by
      rw [← htu, supportFun_smul_of_nonneg hK_ne (bddAbove_inner_of_isCompact hK_comp u) ht_pos.le,
        supportFun_subdifferential_eq_rightDirDeriv_of_finiteDimensional hf x u]
    have hrem : f (x + h) - f x - supportFun K h =
        t * ((f (x + t • u) - f x) / t - TauCeti.rightDirDeriv f x u) := by
      rw [htu, hsup_h]
      field_simp [ht_pos.ne']
    rw [hrem, abs_mul, abs_of_pos ht_pos, mul_comm ε t]
    exact mul_le_mul_of_nonneg_left hq_abs ht_pos.le

end ConvexTaylor

/-! ### Separable-sum and componentwise finite-maximum subdifferential rules -/

section ComponentwiseMax

/-- **Separable-sum subdifferential rule on `PiLp 2`**: every subgradient `Q` of a coordinatewise
separable sum `X ↦ ∑ i, Φ i (X i)` at `X₀` satisfies `Q i ∈ ∂(Φ i)(X₀ i)` for every `i`. -/
theorem subdifferential_piLp_sum_subset {M : ℕ} {H : Fin M → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    (Φ : ∀ i, H i → ℝ) (X₀ Q : PiLp 2 H)
    (hQ : Q ∈ TauCeti.subdifferential (innerₗ (PiLp 2 H))
      (fun X ↦ ((∑ i : Fin M, Φ i (X i) : ℝ) : EReal)) X₀) (i : Fin M) :
    Q i ∈ TauCeti.subdifferential (innerₗ (H i)) (fun y ↦ (Φ i y : EReal)) (X₀ i) := by
  classical
  rw [TauCeti.mem_subdifferential_coe_iff] at hQ ⊢
  intro y
  let Z : PiLp 2 H := WithLp.toLp 2 (Function.update X₀.ofLp i y)
  have hZ := hQ Z
  rw [innerₗ_apply_apply, PiLp.inner_apply] at hZ
  have hinner : ∑ k : Fin M, inner ℝ ((Z - X₀).ofLp k) (Q.ofLp k) =
      inner ℝ (y - X₀ i) (Q i) := by
    refine (Finset.sum_eq_single i (fun k _ hki ↦ ?_)
      (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans ?_
    · have hZk : (Z - X₀).ofLp k = 0 := by simp [Z, Function.update_of_ne hki]
      rw [hZk, inner_zero_left]
    · have hZi : (Z - X₀).ofLp i = y - X₀ i := by simp [Z]
      rw [hZi]
  have hsum : (∑ k : Fin M, Φ k (Z k)) - (∑ k : Fin M, Φ k (X₀ k)) = Φ i y - Φ i (X₀ i) := by
    rw [← Finset.sum_sub_distrib]
    have hsingle : (∑ k : Fin M, (Φ k (Z k) - Φ k (X₀ k))) = Φ i (Z i) - Φ i (X₀ i) :=
      Finset.sum_eq_single i (fun k _ hki ↦ by simp [Z, Function.update_of_ne hki])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)
    have hZi : Z i = y := by simp [Z]
    rwa [hZi] at hsingle
  rw [hinner] at hZ
  rw [innerₗ_apply_apply]
  linarith

private lemma mem_subdifferential_piLp_comp_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N : ℕ} (j : Fin N) (f : E → ℝ)
    (ξ u : PiLp 2 (fun _ : Fin N ↦ E)) :
    u ∈ TauCeti.subdifferential (innerₗ (PiLp 2 (fun _ : Fin N ↦ E)))
        (fun z ↦ (f (z j) : EReal)) ξ ↔
      u j ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (f y : EReal)) (ξ j) ∧
        ∀ k : Fin N, k ≠ j → u k = 0 := by
  classical
  rw [TauCeti.mem_subdifferential_coe_iff, TauCeti.mem_subdifferential_coe_iff]
  constructor
  · intro h
    refine ⟨fun y ↦ ?_, fun k hkj ↦ ?_⟩
    · let z : PiLp 2 (fun _ : Fin N ↦ E) := WithLp.toLp 2 (Function.update ξ.ofLp j y)
      have hz := h z
      rw [innerₗ_apply_apply, PiLp.inner_apply] at hz
      have hsum : ∑ k : Fin N, inner ℝ ((z - ξ).ofLp k) (u.ofLp k) =
          inner ℝ (y - ξ j) (u j) := by
        refine (Finset.sum_eq_single j (fun k _ hkj ↦ ?_) (by simp)).trans ?_
        · have hzk : (z - ξ).ofLp k = 0 := by
            simp [z, Function.update_of_ne hkj]
          rw [hzk, inner_zero_left]
        · have hzj : (z - ξ).ofLp j = y - ξ j := by
            simp [z]
          rw [hzj]
      have hfzj : z j = y := by simp [z]
      rw [hsum, hfzj] at hz
      rw [innerₗ_apply_apply]
      exact hz
    · let z : PiLp 2 (fun _ : Fin N ↦ E) := WithLp.toLp 2 (Function.update ξ.ofLp k (ξ k + u k))
      have hz := h z
      rw [innerₗ_apply_apply, PiLp.inner_apply] at hz
      have hsum : ∑ m : Fin N, inner ℝ ((z - ξ).ofLp m) (u.ofLp m) =
          inner ℝ (u k) (u k) := by
        refine (Finset.sum_eq_single k (fun m _ hmk ↦ ?_) (by simp)).trans ?_
        · have hzm : (z - ξ).ofLp m = 0 := by
            simp [z, Function.update_of_ne hmk]
          rw [hzm, inner_zero_left]
        · have hzk : (z - ξ).ofLp k = u k := by
            simp [z]
          rw [hzk]
      have hfzj : z j = ξ j := by simp [z, Function.update_of_ne hkj.symm]
      rw [hsum, hfzj, real_inner_self_eq_norm_sq] at hz
      exact norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg (u k)]) (norm_nonneg (u k)))
  · rintro ⟨hu_j, hu_zero⟩ z
    rw [innerₗ_apply_apply, PiLp.inner_apply]
    have hsum : ∑ k : Fin N, inner ℝ ((z - ξ).ofLp k) (u.ofLp k) =
        inner ℝ (z j - ξ j) (u j) := by
      refine (Finset.sum_eq_single j (fun k _ hkj ↦ ?_) (by simp)).trans rfl
      rw [hu_zero k hkj, inner_zero_right]
    rw [hsum]
    simpa only [innerₗ_apply_apply] using hu_j (z j)

/-- **Componentwise finite-maximum subdifferential rule**: on `PiLp 2 (fun _ : Fin N ↦ E)` with
`N ≠ 0` and globally convex coordinate functions `f j : E → ℝ`, every subgradient `g` of
`z ↦ sup_j f j (z j)` at `ξ` decomposes coordinatewise as `g j = γ j • p j` for convex weights
`γ : Fin N → ℝ` supported on the active coordinates attaining the maximum and subgradients
`p j ∈ ∂(f j)(ξ j)`. -/
theorem subdifferential_finsetSup_pi_subset {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {N : ℕ} [NeZero N]
    {f : Fin N → E → ℝ} (hf : ∀ j, ConvexOn ℝ Set.univ (f j))
    {ξ g : PiLp 2 (fun _ : Fin N ↦ E)}
    (hg : g ∈ TauCeti.subdifferential (innerₗ (PiLp 2 (fun _ : Fin N ↦ E)))
      (fun z ↦ ((Finset.univ.sup' Finset.univ_nonempty (fun j ↦ f j (z j)) : ℝ) : EReal))
      ξ) :
    ∃ (γ : Fin N → ℝ) (p : Fin N → E),
      (∀ j, 0 ≤ γ j) ∧
      (∑ j, γ j = 1) ∧
      (∀ j, f j (ξ j) < Finset.univ.sup' Finset.univ_nonempty (fun k ↦ f k (ξ k)) →
        γ j = 0) ∧
      (∀ j, p j ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (f j y : EReal)) (ξ j)) ∧
      (∀ j, g j = γ j • p j) := by
  classical
  let : TopologicalSpace (Fin N) := ⊥
  have : DiscreteTopology (Fin N) := ⟨rfl⟩
  let H := PiLp 2 (fun _ : Fin N ↦ E)
  let Φ : Fin N → H → ℝ := fun j z ↦ f j (z j)
  have hsup_eq (z : H) : supEnvelope (Set.univ : Set (Fin N)) Φ z =
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ f j (z j)) := by
    rw [supEnvelope_def, Set.image_univ]
    refine le_antisymm (csSup_le (Set.range_nonempty _) ?_)
      ((Finset.sup'_le_iff Finset.univ_nonempty _).2 fun j _ ↦
        le_csSup (Set.Finite.bddAbove (Set.finite_range _)) ⟨j, rfl⟩)
    rintro _ ⟨j, rfl⟩
    exact Finset.le_sup' (fun k ↦ f k (z k)) (Finset.mem_univ j)
  have hconv_Φ : ∀ j ∈ (Set.univ : Set (Fin N)), ConvexOn ℝ Set.univ (Φ j) := fun j _ ↦ by
    let proj_j : H →ₗ[ℝ] E :=
      { toFun := fun z ↦ z j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact (hf j).comp_linearMap proj_j
  have hcont_Φ : ∀ z : H, ContinuousOn (fun j : Fin N ↦ Φ j z) Set.univ := fun z ↦
    continuous_of_discreteTopology.continuousOn
  have hdanskin := subdifferential_innerₗ_supEnvelope_eq_convexHull
    (⟨0, Set.mem_univ 0⟩ : (Set.univ : Set (Fin N)).Nonempty) isCompact_univ hconv_Φ hcont_Φ ξ
  have hg_hull : g ∈ convexHull ℝ (⋃ j ∈ activeSupSet (Set.univ : Set (Fin N)) Φ ξ,
      TauCeti.subdifferential (innerₗ H) (fun z ↦ (Φ j z : EReal)) ξ) := by
    have hfn : (fun z ↦ (supEnvelope (Set.univ : Set (Fin N)) Φ z : EReal)) =
        fun z ↦ ((Finset.univ.sup' Finset.univ_nonempty (fun j ↦ f j (z j)) : ℝ) : EReal) :=
      funext fun z ↦ congrArg ((↑) : ℝ → EReal) (hsup_eq z)
    rw [← hdanskin, hfn]
    exact hg
  let T : Set H := {w : H | ∃ (γ : Fin N → ℝ) (p : Fin N → E),
    (∀ j, 0 ≤ γ j) ∧
    (∑ j, γ j = 1) ∧
    (∀ j, f j (ξ j) < Finset.univ.sup' Finset.univ_nonempty (fun k ↦ f k (ξ k)) → γ j = 0) ∧
    (∀ j, p j ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (f j y : EReal)) (ξ j)) ∧
    (∀ j, w j = γ j • p j)}
  have hUT : (⋃ j ∈ activeSupSet (Set.univ : Set (Fin N)) Φ ξ,
      TauCeti.subdifferential (innerₗ H) (fun z ↦ (Φ j z : EReal)) ξ) ⊆ T := by
    intro w hw
    obtain ⟨j₀, hj₀A, hwj₀⟩ := Set.mem_iUnion₂.1 hw
    rw [mem_activeSupSet_iff, hsup_eq] at hj₀A
    obtain ⟨hw_j₀, hw_zero⟩ := (mem_subdifferential_piLp_comp_iff j₀ (f j₀) ξ w).1 hwj₀
    choose q hq using fun j ↦ nonempty_subdifferential_innerₗ_of_finiteDimensional (hf j) (ξ j)
    refine ⟨fun j ↦ if j = j₀ then 1 else 0, fun j ↦ if j = j₀ then w j₀ else q j,
      fun j ↦ ?_, ?_, fun j hj_lt ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · dsimp only; split_ifs <;> norm_num
    · simp
    · have hj_ne : j ≠ j₀ := fun h ↦ by subst h; exact hj_lt.ne hj₀A.2
      simp [hj_ne]
    · dsimp only; split_ifs with h
      · subst h; exact hw_j₀
      · exact hq j
    · dsimp only; by_cases h : j = j₀
      · subst h; simp
      · simp [h, hw_zero j h]
  have hT_conv : Convex ℝ T := by
    rintro w₁ hw₁ w₂ hw₂ a b ha hb hab
    obtain ⟨γ₁, p₁, hγ₁_nn, hγ₁_sum, hγ₁_inact, hp₁, hw₁_eq⟩ := hw₁
    obtain ⟨γ₂, p₂, hγ₂_nn, hγ₂_sum, hγ₂_inact, hp₂, hw₂_eq⟩ := hw₂
    set γ : Fin N → ℝ := fun j ↦ a * γ₁ j + b * γ₂ j
    set p : Fin N → E := fun j ↦
      if γ j = 0 then p₁ j else (a * γ₁ j / γ j) • p₁ j + (b * γ₂ j / γ j) • p₂ j
    have hγ_nn : ∀ j, 0 ≤ γ j := fun j ↦
      add_nonneg (mul_nonneg ha (hγ₁_nn j)) (mul_nonneg hb (hγ₂_nn j))
    refine ⟨γ, p, hγ_nn, ?_, fun j hj_lt ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · simp only [γ, Finset.sum_add_distrib, ← Finset.mul_sum, hγ₁_sum, hγ₂_sum, mul_one, hab]
    · simp [γ, hγ₁_inact j hj_lt, hγ₂_inact j hj_lt]
    · by_cases hγ0 : γ j = 0
      · simp [p, hγ0, hp₁ j]
      · have hγ_pos : 0 < γ j := lt_of_le_of_ne (hγ_nn j) (Ne.symm hγ0)
        simp only [p, hγ0, ↓reduceIte]
        refine TauCeti.convex_subdifferential (innerₗ E) (fun y ↦ (f j y : EReal)) (ξ j)
          (hp₁ j) (hp₂ j) (div_nonneg (mul_nonneg ha (hγ₁_nn j)) hγ_pos.le)
          (div_nonneg (mul_nonneg hb (hγ₂_nn j)) hγ_pos.le) ?_
        rw [← add_div]
        exact div_self hγ_pos.ne'
    · change a • w₁ j + b • w₂ j = γ j • p j
      rw [hw₁_eq j, hw₂_eq j, smul_smul, smul_smul]
      by_cases hγ0 : γ j = 0
      · have ha1 : a * γ₁ j = 0 := by
          nlinarith [mul_nonneg ha (hγ₁_nn j), mul_nonneg hb (hγ₂_nn j)]
        have hb2 : b * γ₂ j = 0 := by
          nlinarith [mul_nonneg ha (hγ₁_nn j), mul_nonneg hb (hγ₂_nn j)]
        simp [p, hγ0, ha1, hb2]
      · simp only [p, hγ0, ↓reduceIte, smul_add, smul_smul, mul_div_cancel₀ _ hγ0]
  exact convexHull_min hUT hT_conv hg_hull

end ComponentwiseMax

/-! ### Domain-authentic positive and negative kink witnesses -/

section Witnesses

/-- **Positive convex Taylor and support-function witness on `EuclideanSpace ℝ (Fin 2)`**:
for the globally convex nonsmooth function `f x = |x 0|` at `0`, `∂f(0) = [-1, 1] × {0}`,
`supportFun (∂f(0)) h = |h 0| = rightDirDeriv f 0 h`, and the convex Taylor remainder
`f (0 + h) - f 0 - supportFun (∂f(0)) h` vanishes identically. -/
theorem supportFun_abs_subdifferential_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ |x 0|
    let K := TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun z ↦ (f z : EReal)) 0
    ConvexOn ℝ Set.univ f ∧
      K = (fun t : ℝ ↦ WithLp.toLp 2 ![t, 0]) '' Set.Icc (-1) 1 ∧
      (∀ h : EuclideanSpace ℝ (Fin 2), supportFun K h = |h 0|) ∧
      (∀ h : EuclideanSpace ℝ (Fin 2), TauCeti.rightDirDeriv f 0 h = |h 0|) ∧
      (∀ h : EuclideanSpace ℝ (Fin 2), f (0 + h) - f 0 - supportFun K h = 0) := by
  intro f K
  have hf_conv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    simp only [f, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc |a * x 0 + b * y 0|
        ≤ |a * x 0| + |b * y 0| := abs_add_le _ _
      _ = a * |x 0| + b * |y 0| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hK_eq : K = (fun t : ℝ ↦ WithLp.toLp 2 ![t, 0]) '' Set.Icc (-1) 1 := by
    ext p
    simp only [K, TauCeti.mem_subdifferential_coe_iff, innerₗ_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, Set.mem_image,
      Set.mem_Icc]
    constructor
    · intro hp
      refine ⟨p 0, ⟨?_, ?_⟩, ?_⟩
      · have h1 := hp (WithLp.toLp 2 ![-1, 0])
        simp [f] at h1
        linarith
      · have h2 := hp (WithLp.toLp 2 ![1, 0])
        simp [f] at h2
        linarith
      · have h3 := hp (WithLp.toLp 2 ![0, p 1])
        simp [f] at h3
        have hp1 : p 1 = 0 := by nlinarith [sq_nonneg (p 1)]
        ext i
        fin_cases i
        · simp
        · simp [hp1]
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩ y
      have htabs : |t| ≤ 1 := abs_le.2 ⟨ht1, ht2⟩
      have hmul : y 0 * t ≤ |y 0| :=
        (le_abs_self _).trans (by rw [abs_mul]; nlinarith [abs_nonneg (y 0)])
      simpa [f, mul_comm] using hmul
  have hsup (h : EuclideanSpace ℝ (Fin 2)) : supportFun K h = |h 0| := by
    have hK_ne : K.Nonempty := ⟨0, hK_eq ▸ ⟨0, by norm_num, by ext i; fin_cases i <;> simp⟩⟩
    have hK_comp : IsCompact K := isCompact_subdifferential_innerₗ hf_conv 0
    refine le_antisymm ((supportFun_le_iff hK_ne hK_comp).2 fun p hp ↦ ?_) ?_
    · rw [hK_eq] at hp
      obtain ⟨t, ⟨ht1, ht2⟩, rfl⟩ := hp
      have htabs : |t| ≤ 1 := abs_le.2 ⟨ht1, ht2⟩
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp only [star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero]
      exact (le_abs_self _).trans (by rw [abs_mul]; nlinarith [abs_nonneg (h 0)])
    · by_cases hh0 : 0 ≤ h 0
      · have hp1 : WithLp.toLp 2 ![(1 : ℝ), 0] ∈ K := hK_eq ▸ ⟨1, by norm_num, rfl⟩
        have hle := le_supportFun hK_comp hp1 h
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at hle
        simpa [abs_of_nonneg hh0] using hle
      · have hp1 : WithLp.toLp 2 ![(-1 : ℝ), 0] ∈ K := hK_eq ▸ ⟨-1, by norm_num, rfl⟩
        have hle := le_supportFun hK_comp hp1 h
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at hle
        simpa [abs_of_neg (not_le.1 hh0)] using hle
  have hdir (h : EuclideanSpace ℝ (Fin 2)) : TauCeti.rightDirDeriv f 0 h = |h 0| := by
    rw [← supportFun_subdifferential_eq_rightDirDeriv_of_finiteDimensional hf_conv 0 h]
    exact hsup h
  refine ⟨hf_conv, hK_eq, hsup, hdir, fun h ↦ ?_⟩
  simp [f, hsup h]

/-- **Negative non-differentiable kink witness on `EuclideanSpace ℝ (Fin 2)`**: while
`f x = |x 0|` admits the exact nonsmooth convex Taylor expansion via `supportFun (∂f(0))`, it has
no Fréchet derivative at `0` (`∀ L, ¬ HasFDerivAt f L 0` and `¬ DifferentiableAt ℝ f 0`). -/
theorem not_hasFDerivAt_abs_zero_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ |x 0|
    (∀ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ, ¬ HasFDerivAt f L 0) ∧
      ¬ DifferentiableAt ℝ f 0 := by
  intro f
  have hnot : ∀ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ, ¬ HasFDerivAt f L 0 := by
    intro L hL
    have ho := Asymptotics.isLittleO_iff.1 hL.isLittleO (by norm_num : (0 : ℝ) < 1 / 2)
    obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.1 ho
    set t : ℝ := r / 2
    have ht_pos : 0 < t := half_pos hr_pos
    have ht_lt : t < r := half_lt_self hr_pos
    set e : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have he_norm : ‖e‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [e, Fin.sum_univ_two]
    have hpos_mem : dist (t • e) 0 < r := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le, he_norm, mul_one]
      exact ht_lt
    have hneg_mem : dist ((-t) • e) 0 < r := by
      rw [dist_zero_right, norm_smul, norm_neg, Real.norm_of_nonneg ht_pos.le, he_norm, mul_one]
      exact ht_lt
    have he0 : e 0 = 1 := rfl
    have h1 := hr hpos_mem
    have h2 := hr hneg_mem
    simp only [f, PiLp.smul_apply, he0, smul_eq_mul, mul_one, PiLp.zero_apply, abs_zero, sub_zero,
      map_smul, neg_mul, sub_neg_eq_add, Real.norm_eq_abs, norm_smul, norm_neg,
      Real.norm_of_nonneg ht_pos.le, he_norm, mul_one, abs_of_pos ht_pos, abs_neg] at h1 h2
    have htri : |2 * t| ≤ |t - t * L e| + |t + t * L e| := by
      have hid : 2 * t = (t - t * L e) + (t + t * L e) := by ring
      rw [hid]
      exact abs_add_le _ _
    rw [abs_of_pos (by linarith)] at htri
    linarith
  exact ⟨hnot, fun ⟨L, hL⟩ ↦ hnot L hL⟩

end Witnesses

end Optimization

end
