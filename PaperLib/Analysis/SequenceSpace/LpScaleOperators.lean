/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fredholm.Inessential
public import PaperLib.Analysis.SequenceSpace.LpScale
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Weak Continuity, Sparsity Lower Semicontinuity, and Strict Singularity on $\ell_p$ Scales

This module establishes the weak-topology, sequential-compactness, sparsity-semicontinuity, and
operator-ideal properties of canonical inclusions along the scale of sequence spaces $\ell_p$:

1. **Weak$^*$-to-weak continuity, coordinatewise limits, and sequential compactness**:
   for a discrete index type $\iota$ and $1 < a < \infty$, every continuous linear functional on
   $\ell_a(\iota, \mathbb{K})$ restricts along $\ell_1(\iota, \mathbb{K}) \hookrightarrow
   \ell_a(\iota, \mathbb{K})$ to evaluation against a sequence in $C_0(\iota, \mathbb{K})$ under
   $\ell_1(\iota, \mathbb{K}) \simeq C_0(\iota, \mathbb{K})^*$
   (`lp.exists_c0_apply_scaleInclusionCLM_eq`), making the inclusion weak$^*$-to-weak continuous
   (`lp.continuous_toWeakSpace_scaleInclusionCLM_of_weakDual`,
   `lp.tendsto_toWeakSpace_scaleInclusionCLM_of_tendsto_weakStar`). Coordinatewise convergence
   follows from weak$^*$ convergence in $\ell_1$ (`lp.tendsto_coord_of_tendsto_weakStar_one`) and
   from weak convergence in $\ell_a$ (`lp.tendsto_coord_weak_of_tendsto_toWeakSpace`,
   `lp.tendsto_apply_of_tendsto_toWeakSpace`). On countable index sets, $C_0(\iota, \beta)$ is
   separable when $\beta$ is (`lp.separableSpace_c0_of_countable`), yielding weak$^*$ sequential
   compactness of norm-bounded sequences in $\ell_1(\iota, \mathbb{K})$
   (`lp.exists_subseq_weakStar_tendsto_of_norm_le`), alongside weak sequential compactness of
   norm-bounded sequences in $\ell_a(\iota, \mathbb{K})$ for $1 < a < \infty$ on arbitrary index
   sets (`lp.exists_subseq_toWeakSpace_tendsto_of_norm_le`).
2. **Weak lower semicontinuity of the counting gauge $\|\cdot\|_0$**:
   if a sequence in $\ell_0(\iota, E)$ with uniformly bounded support cardinality converges to $u_0$
   coordinatewise weakly (`lp.memℓp_zero_of_tendsto_coord_weak`,
   `lp.norm_zero_le_liminf_of_tendsto_coord_weak`), coordinatewise in norm
   (`lp.memℓp_zero_of_tendsto_coord`, `lp.norm_zero_le_liminf_of_tendsto_coord`), or weakly after
   canonical inclusion into $\ell_a(\iota, E)$ (`lp.memℓp_zero_of_tendsto_toWeakSpace_inclusion`,
   `lp.norm_zero_le_liminf_of_tendsto_toWeakSpace_inclusion`), then $u_0 \in \ell_0(\iota, E)$ and
   $\|u_0\|_0 \le \liminf_{n \to \infty} \|u^{(n)}\|_0$.
3. **Goldberg--Thorp strict singularity and Hilbert-space compactness equivalence**:
   on $\mathbb{N}$, the canonical inclusion $\ell_r(\mathbb{N}, \mathbb{K}) \hookrightarrow
   \ell_a(\mathbb{N}, \mathbb{K})$ is never compact for $1 \le r \le a < \infty$
   (`lp.not_isCompactOperator_scaleInclusionCLM`), yet is strictly singular whenever $1 \le r < a <
   \infty$ (`lp.isStrictlySingular_scaleInclusionCLM`). By contrast, for bounded operators between
   Hilbert spaces, strict singularity is equivalent to compactness
   (`ContinuousLinearMap.isStrictlySingular_iff_isCompactOperator`).

## Main declarations

* **Weak$^*$-to-weak continuity and sequential compactness**:
  `lp.exists_c0_apply_scaleInclusionCLM_eq`,
  `lp.continuous_toWeakSpace_scaleInclusionCLM_of_weakDual`,
  `lp.tendsto_toWeakSpace_scaleInclusionCLM_of_tendsto_weakStar`,
  `lp.tendsto_coord_of_tendsto_weakStar_one`, `lp.tendsto_coord_weak_of_tendsto_toWeakSpace`,
  `lp.tendsto_apply_of_tendsto_toWeakSpace`, `lp.separableSpace_c0_of_countable`,
  `lp.exists_subseq_weakStar_tendsto_of_norm_le`,
  `lp.exists_subseq_toWeakSpace_tendsto_of_norm_le`.
* **Weak lower semicontinuity of `‖·‖_0`**:
  `lp.memℓp_zero_of_tendsto_coord_weak`, `lp.norm_zero_le_liminf_of_tendsto_coord_weak`,
  `lp.memℓp_zero_of_tendsto_coord`, `lp.norm_zero_le_liminf_of_tendsto_coord`,
  `lp.memℓp_zero_of_tendsto_toWeakSpace_inclusion`,
  `lp.norm_zero_le_liminf_of_tendsto_toWeakSpace_inclusion`.
* **Strict singularity vs. compactness**:
  `lp.not_isCompactOperator_scaleInclusionCLM`, `lp.isStrictlySingular_scaleInclusionCLM`,
  `ContinuousLinearMap.isStrictlySingular_iff_isCompactOperator`.

## References

* Robert Plato, Bernd Hofmann, *Sparse variational regularization with oversmoothing penalty
  term in the scale of sequence spaces **, arXiv:2510.16821 (2026) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped ENNReal NNReal ZeroAtInfty InnerProductSpace

namespace lp

/-! ### 1. Weak$^*$-to-weak continuity, coordinatewise limits, and sequential compactness -/

section WeakStarToWeak

private lemma tendsto_cofinite_of_memℓp {ι F : Type*} [NormedAddCommGroup F]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞) {f : ι → F} (hf : Memℓp f p) :
    Tendsto f cofinite (𝓝 0) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  refine ((hf.summable hp_pos).tendsto_cofinite_zero.eventually
    (gt_mem_nhds (Real.rpow_pos_of_pos hε p.toReal))).mono fun i hi ↦ ?_
  by_contra hle
  exact not_lt_of_ge (Real.rpow_le_rpow hε.le (not_lt.mp hle) hp_pos.le) hi

variable {𝕜 ι α : Type*} [RCLike 𝕜] [TopologicalSpace ι] [DiscreteTopology ι]

/-- For a discrete index type `ι` and `1 < a < ∞`, every continuous linear functional `φ` on
`lp (fun _ : ι ↦ 𝕜) a` is represented along the canonical inclusion from `lp (fun _ : ι ↦ 𝕜) 1` by
pairing against an element `w : C₀(ι, 𝕜)` via `ZeroAtInftyContinuousMap.dualEquiv`. -/
theorem exists_c0_apply_scaleInclusionCLM_eq {a : ℝ≥0∞} [Fact (1 ≤ a)] (ha1 : 1 < a)
    (ha_top : a ≠ ∞) (φ : StrongDual 𝕜 (lp (fun _ : ι ↦ 𝕜) a)) :
    ∃ w : C₀(ι, 𝕜), ∀ u : lp (fun _ : ι ↦ 𝕜) 1,
      φ (scaleInclusionCLM 𝕜 (fun _ : ι ↦ 𝕜) Fact.out u) =
        ZeroAtInftyContinuousMap.dualEquiv 𝕜 ι u w := by
  have : Fact (1 ≤ a.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ a⟩
  have ha'0 : a.conjExponent ≠ 0 := ENNReal.HolderConjugate.ne_zero _ a
  have ha'_top : a.conjExponent ≠ ∞ :=
    ((ENNReal.HolderConjugate.lt_top_iff_one_lt _ a).2 ha1).ne
  let z : lp (fun _ : ι ↦ 𝕜) a.conjExponent := (lp.dualEquiv 𝕜 ι a.conjExponent a ha_top).symm φ
  let w : C₀(ι, 𝕜) :=
    ZeroAtInftyContinuousMap.mkOfDiscrete z (tendsto_cofinite_of_memℓp ha'0 ha'_top z.memℓp)
  refine ⟨w, fun u ↦ ?_⟩
  let v : lp (fun _ : ι ↦ 𝕜) a := scaleInclusionCLM 𝕜 (fun _ : ι ↦ 𝕜) Fact.out u
  have hv_coord : ∀ i, v i = u i := fun i ↦ by simp [v]
  have hφv : φ v = lp.dualEquiv 𝕜 ι a.conjExponent a ha_top z v := by simp [z]
  rw [hφv, lp.dualEquiv_apply, ZeroAtInftyContinuousMap.dualEquiv_apply]
  refine tsum_congr fun i ↦ ?_
  have hw_coord : w i = z i := by simp [w]
  rw [hv_coord i, hw_coord, mul_comm]

/-- For a discrete index type `ι` and `1 < a < ∞`, composing the inverse `c₀* ≃ ℓ₁` identification
with the canonical inclusion `ℓ₁(ι, 𝕜) → ℓₐ(ι, 𝕜)` is continuous from the weak$^*$ topology on
`WeakDual 𝕜 C₀(ι, 𝕜)` to the weak topology `WeakSpace 𝕜 (lp (fun _ : ι ↦ 𝕜) a)`. -/
theorem continuous_toWeakSpace_scaleInclusionCLM_of_weakDual {a : ℝ≥0∞} [Fact (1 ≤ a)]
    (ha1 : 1 < a) (ha_top : a ≠ ∞) :
    Continuous fun f : WeakDual 𝕜 C₀(ι, 𝕜) ↦
      toWeakSpace 𝕜 (lp (fun _ : ι ↦ 𝕜) a)
        (scaleInclusionCLM 𝕜 (fun _ : ι ↦ 𝕜) Fact.out
          ((ZeroAtInftyContinuousMap.dualEquiv 𝕜 ι).symm (WeakDual.toStrongDual f))) := by
  refine WeakBilin.continuous_of_continuous_eval _ fun φ ↦ ?_
  obtain ⟨w, hw⟩ := exists_c0_apply_scaleInclusionCLM_eq ha1 ha_top φ
  refine (WeakDual.continuous_eval continuous_id w).congr fun f ↦ ?_
  change f w = φ (scaleInclusionCLM 𝕜 (fun _ : ι ↦ 𝕜) Fact.out
    ((ZeroAtInftyContinuousMap.dualEquiv 𝕜 ι).symm (WeakDual.toStrongDual f)))
  rw [hw]
  simp only [LinearIsometryEquiv.apply_symm_apply, WeakDual.toStrongDual_apply]

/-- Weak$^*$ convergence in `ℓ₁(ι, 𝕜)` (under `ZeroAtInftyContinuousMap.dualEquiv`) implies weak
convergence of the canonical images in `ℓₐ(ι, 𝕜)` for `1 < a < ∞`. -/
theorem tendsto_toWeakSpace_scaleInclusionCLM_of_tendsto_weakStar {a : ℝ≥0∞} [Fact (1 ≤ a)]
    (ha1 : 1 < a) (ha_top : a ≠ ∞) {l : Filter α}
    {u : α → lp (fun _ : ι ↦ 𝕜) 1} {u₀ : lp (fun _ : ι ↦ 𝕜) 1}
    (hu : Tendsto (fun n ↦ StrongDual.toWeakDual (ZeroAtInftyContinuousMap.dualEquiv 𝕜 ι (u n)))
      l (𝓝 (StrongDual.toWeakDual (ZeroAtInftyContinuousMap.dualEquiv 𝕜 ι u₀)))) :
    Tendsto
      (fun n ↦ toWeakSpace 𝕜 (lp (fun _ : ι ↦ 𝕜) a)
        (scaleInclusionCLM 𝕜 (fun _ : ι ↦ 𝕜) Fact.out (u n)))
      l
      (𝓝 (toWeakSpace 𝕜 (lp (fun _ : ι ↦ 𝕜) a)
        (scaleInclusionCLM 𝕜 (fun _ : ι ↦ 𝕜) Fact.out u₀))) := by
  have hcont :=
    (continuous_toWeakSpace_scaleInclusionCLM_of_weakDual (𝕜 := 𝕜) (ι := ι) ha1 ha_top).tendsto
      (StrongDual.toWeakDual (ZeroAtInftyContinuousMap.dualEquiv 𝕜 ι u₀))
  simpa only [Function.comp_def, StrongDual.toStrongDual_toWeakDual,
    LinearIsometryEquiv.symm_apply_apply] using hcont.comp hu

/-- Weak$^*$ convergence in `ℓ₁(ι, 𝕜)` (under `ZeroAtInftyContinuousMap.dualEquiv`) implies
coordinatewise norm convergence at every index `i : ι`. -/
theorem tendsto_coord_of_tendsto_weakStar_one {l : Filter α}
    {u : α → lp (fun _ : ι ↦ 𝕜) 1} {u₀ : lp (fun _ : ι ↦ 𝕜) 1}
    (hu : Tendsto (fun n ↦ StrongDual.toWeakDual (ZeroAtInftyContinuousMap.dualEquiv 𝕜 ι (u n)))
      l (𝓝 (StrongDual.toWeakDual (ZeroAtInftyContinuousMap.dualEquiv 𝕜 ι u₀))))
    (i : ι) :
    Tendsto (fun n ↦ u n i) l (𝓝 (u₀ i)) := by
  classical
  have heval :=
    (WeakDual.continuous_eval continuous_id (ZeroAtInftyContinuousMap.single i (1 : 𝕜)))
      |>.tendsto (StrongDual.toWeakDual (ZeroAtInftyContinuousMap.dualEquiv 𝕜 ι u₀))
  have hcomp := heval.comp hu
  simpa only [Function.comp_def, id_eq, StrongDual.toWeakDual_apply,
    ZeroAtInftyContinuousMap.dualEquiv_apply_single, mul_one] using hcomp

end WeakStarToWeak

section CoordWeak

variable {𝕜 ι α : Type*} [NormedField 𝕜] {a : ℝ≥0∞} [Fact (1 ≤ a)]

/-- Weak convergence in `lp E a` (`1 ≤ a`) implies coordinatewise weak convergence in `E i` at
every index `i : ι`. -/
theorem tendsto_coord_weak_of_tendsto_toWeakSpace {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] {l : Filter α}
    {u : α → lp E a} {u₀ : lp E a}
    (hu : Tendsto (fun n ↦ toWeakSpace 𝕜 (lp E a) (u n)) l (𝓝 (toWeakSpace 𝕜 (lp E a) u₀)))
    (i : ι) :
    Tendsto (fun n ↦ toWeakSpace 𝕜 (E i) (u n i)) l (𝓝 (toWeakSpace 𝕜 (E i) (u₀ i))) :=
  ((WeakSpace.map (lp.evalCLM 𝕜 E a i)).continuous.tendsto (toWeakSpace 𝕜 (lp E a) u₀)).comp hu

/-- Weak convergence in scalar `lp (fun _ : ι ↦ 𝕜) a` (`1 ≤ a`) implies coordinatewise norm
convergence in `𝕜` at every index `i : ι`. -/
theorem tendsto_apply_of_tendsto_toWeakSpace {l : Filter α}
    {u : α → lp (fun _ : ι ↦ 𝕜) a} {u₀ : lp (fun _ : ι ↦ 𝕜) a}
    (hu : Tendsto (fun n ↦ toWeakSpace 𝕜 (lp (fun _ : ι ↦ 𝕜) a) (u n)) l
      (𝓝 (toWeakSpace 𝕜 (lp (fun _ : ι ↦ 𝕜) a) u₀)))
    (i : ι) :
    Tendsto (fun n ↦ u n i) l (𝓝 (u₀ i)) :=
  ((LinearMap.IsWeak.continuous_eval
    (WeakBilin.pairing (topDualPairing 𝕜 (lp (fun _ : ι ↦ 𝕜) a)).flip)
    (lp.evalCLM 𝕜 (fun _ : ι ↦ 𝕜) a i)).tendsto _).comp hu

end CoordWeak

section SeqCompact

/-- On a countable discrete index type `ι`, `C₀(ι, β)` is separable whenever `β` is separable. -/
theorem separableSpace_c0_of_countable {ι β : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    [Countable ι] [SeminormedAddCommGroup β] [TopologicalSpace.SeparableSpace β] :
    TopologicalSpace.SeparableSpace C₀(ι, β) := by
  classical
  set S : Set C₀(ι, β) := ⋃ i, Set.range (ZeroAtInftyContinuousMap.singleCLM ℕ i)
  have hS : TopologicalSpace.IsSeparable S :=
    .iUnion fun i ↦
      TopologicalSpace.isSeparable_range (ZeroAtInftyContinuousMap.singleCLM ℕ i).continuous
  rw [← TopologicalSpace.isSeparable_univ_iff]
  refine (hS.span (R := ℕ)).closure.mono fun f _ ↦
    mem_closure_of_tendsto (ZeroAtInftyContinuousMap.hasSum_single f)
      (Eventually.of_forall fun s ↦ ?_)
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.subset_span
      (Set.mem_iUnion.2 ⟨i, f i, ZeroAtInftyContinuousMap.singleCLM_apply i (f i)⟩)

/-- On a countable discrete index type `ι`, every norm-bounded sequence in `ℓ₁(ι, 𝕜)` admits a
subsequence converging in the weak$^*$ topology induced by `ZeroAtInftyContinuousMap.dualEquiv`,
with limit satisfying the same norm bound. -/
theorem exists_subseq_weakStar_tendsto_of_norm_le {𝕜 ι : Type*} [RCLike 𝕜]
    [TopologicalSpace ι] [DiscreteTopology ι] [Countable ι]
    {u : ℕ → lp (fun _ : ι ↦ 𝕜) 1} {R : ℝ} (hu : ∀ n, ‖u n‖ ≤ R) :
    ∃ (u₀ : lp (fun _ : ι ↦ 𝕜) 1) (φ : ℕ → ℕ),
      ‖u₀‖ ≤ R ∧ StrictMono φ ∧
      Tendsto (fun n ↦ StrongDual.toWeakDual (ZeroAtInftyContinuousMap.dualEquiv 𝕜 ι (u (φ n))))
        atTop (𝓝 (StrongDual.toWeakDual (ZeroAtInftyContinuousMap.dualEquiv 𝕜 ι u₀))) := by
  have : TopologicalSpace.SeparableSpace C₀(ι, 𝕜) := separableSpace_c0_of_countable
  let D := ZeroAtInftyContinuousMap.dualEquiv 𝕜 ι
  have hmem (n : ℕ) :
      StrongDual.toWeakDual (D (u n)) ∈ WeakDual.toStrongDual ⁻¹' closedBall 0 R := by
    rw [Set.mem_preimage, StrongDual.toStrongDual_toWeakDual, Metric.mem_closedBall,
      ← D.map_zero, D.isometry.dist_eq, dist_zero_right]
    exact hu n
  obtain ⟨f₀, hf₀, φ, hφ, hlim⟩ :=
    (WeakDual.isSeqCompact_closedBall 𝕜 C₀(ι, 𝕜) 0 R) hmem
  let u₀ : lp (fun _ : ι ↦ 𝕜) 1 := D.symm (WeakDual.toStrongDual f₀)
  have hu₀_norm : ‖u₀‖ ≤ R := by
    have hf₀' : dist (WeakDual.toStrongDual f₀) 0 ≤ R := Metric.mem_closedBall.mp hf₀
    rwa [← D.symm.isometry.dist_eq, D.symm.map_zero, dist_zero_right] at hf₀'
  have hDu₀ : StrongDual.toWeakDual (D u₀) = f₀ := by
    simp only [u₀, D, LinearIsometryEquiv.apply_symm_apply, WeakDual.toWeakDual_toStrongDual]
  exact ⟨u₀, φ, hu₀_norm, hφ, hDu₀.symm ▸ hlim⟩

/-- For `1 < a < ∞`, every norm-bounded sequence in `ℓₐ(ι, 𝕜)` admits a weakly convergent
subsequence with limit satisfying the same norm bound. -/
theorem exists_subseq_toWeakSpace_tendsto_of_norm_le {𝕜 ι : Type*} [RCLike 𝕜]
    {a : ℝ≥0∞} [Fact (1 ≤ a)] (ha1 : 1 < a) (ha_top : a ≠ ∞)
    {u : ℕ → lp (fun _ : ι ↦ 𝕜) a} {R : ℝ} (hu : ∀ n, ‖u n‖ ≤ R) :
    ∃ (u₀ : lp (fun _ : ι ↦ 𝕜) a) (φ : ℕ → ℕ),
      ‖u₀‖ ≤ R ∧ StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace 𝕜 (lp (fun _ : ι ↦ 𝕜) a) (u (φ n)))
        atTop (𝓝 (toWeakSpace 𝕜 (lp (fun _ : ι ↦ 𝕜) a) u₀)) := by
  have hrefl := lp.surjective_inclusionInDoubleDual (𝕜 := 𝕜) (ι := ι) ha1 ha_top
  have hK := TauCeti.isCompact_toWeakSpace_closedBall hrefl (0 : lp (fun _ : ι ↦ 𝕜) a) R
  have hseq := TauCeti.isSeqCompact_toWeakSpace_of_isCompact hK
  have hmem (n : ℕ) :
      toWeakSpace 𝕜 (lp (fun _ : ι ↦ 𝕜) a) (u n) ∈
        toWeakSpace 𝕜 (lp (fun _ : ι ↦ 𝕜) a) '' closedBall 0 R :=
    ⟨u n, by simpa only [mem_closedBall, dist_zero_right] using hu n, rfl⟩
  obtain ⟨_, ⟨u₀, hu₀_ball, rfl⟩, φ, hφ, hlim⟩ := hseq hmem
  exact ⟨u₀, φ, by simpa only [mem_closedBall, dist_zero_right] using hu₀_ball, hφ, hlim⟩

end SeqCompact

/-! ### 2. Weak lower semicontinuity of `‖·‖_0` -/

section SparsityLSC

private lemma card_le_norm_zero_eventually {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] {u : ℕ → lp E 0} {u₀ : ∀ i, E i}
    (hne : ∀ i, u₀ i ≠ 0 → ∀ᶠ n in atTop, u n i ≠ 0)
    {F : Finset ι} (hF : ∀ i ∈ F, u₀ i ≠ 0) :
    ∀ᶠ n in atTop, (F.card : ℝ) ≤ ‖u n‖ := by
  have hev : ∀ᶠ n in atTop, ∀ i ∈ F, u n i ≠ 0 :=
    (Filter.eventually_all_finset F).mpr fun i hi ↦ hne i (hF i hi)
  refine hev.mono fun n hn ↦ ?_
  rw [lp.norm_eq_card_dsupport (u n)]
  exact_mod_cast Finset.card_le_card fun i hi ↦
    (lp.memℓp (u n)).finite_dsupport.mem_toFinset.mpr (hn i hi)

private lemma memℓp_zero_of_eventually_ne_zero {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] {u : ℕ → lp E 0} {u₀ : ∀ i, E i}
    (hne : ∀ i, u₀ i ≠ 0 → ∀ᶠ n in atTop, u n i ≠ 0)
    (hbdd : BddAbove (Set.range fun n ↦ ‖u n‖)) :
    Memℓp u₀ 0 := by
  obtain ⟨R, hR⟩ := hbdd
  refine memℓp_zero ?_
  by_contra hinf
  have hinf' : {i : ι | u₀ i ≠ 0}.Infinite := hinf
  obtain ⟨F, hF_sub, hF_card⟩ := hinf'.exists_subset_card_eq (Nat.floor (max R 0) + 1)
  have hev := card_le_norm_zero_eventually hne fun i hi ↦ hF_sub hi
  obtain ⟨n, hn⟩ := hev.exists
  have hleR : (F.card : ℝ) ≤ max R 0 := (hn.trans (hR ⟨n, rfl⟩)).trans (le_max_left R 0)
  have hlt : max R 0 < (Nat.floor (max R 0) : ℝ) + 1 := Nat.lt_floor_add_one (max R 0)
  rw [hF_card, Nat.cast_add, Nat.cast_one] at hleR
  linarith

private lemma norm_zero_le_liminf_of_eventually_ne_zero {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] {u : ℕ → lp E 0} {u₀ : ∀ i, E i}
    (hne : ∀ i, u₀ i ≠ 0 → ∀ᶠ n in atTop, u n i ≠ 0)
    (hbdd : BddAbove (Set.range fun n ↦ ‖u n‖)) (hu₀ : Memℓp u₀ 0) :
    ‖(⟨u₀, hu₀⟩ : lp E 0)‖ ≤ Filter.liminf (fun n ↦ ‖u n‖) atTop := by
  obtain ⟨R, hR⟩ := hbdd
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ ‖u n‖) :=
    ⟨R, fun a ha ↦ let ⟨n, hn⟩ := (Filter.eventually_map.mp ha).exists; hn.trans (hR ⟨n, rfl⟩)⟩
  have hev : ∀ᶠ n in atTop, ‖(⟨u₀, hu₀⟩ : lp E 0)‖ ≤ ‖u n‖ := by
    rw [lp.norm_eq_card_dsupport ⟨u₀, hu₀⟩]
    exact card_le_norm_zero_eventually hne fun i hi ↦ hu₀.finite_dsupport.mem_toFinset.mp hi
  exact Filter.le_liminf_of_le hcobdd hev

private lemma eventually_ne_zero_of_tendsto_weak {𝕜 ι : Type*} {E : ι → Type*} [RCLike 𝕜]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    {u : ℕ → lp E 0} {u₀ : ∀ i, E i}
    (hconv : ∀ i, Tendsto (fun n ↦ toWeakSpace 𝕜 (E i) (u n i)) atTop
      (𝓝 (toWeakSpace 𝕜 (E i) (u₀ i)))) :
    ∀ i, u₀ i ≠ 0 → ∀ᶠ n in atTop, u n i ≠ 0 := by
  intro i hi
  obtain ⟨φ, -, hφ⟩ := exists_dual_vector 𝕜 (u₀ i) (norm_ne_zero_iff.mpr hi)
  have hφ_ne : φ (u₀ i) ≠ 0 := by
    rw [hφ]; exact RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hi)
  have htend : Tendsto (fun n ↦ φ (u n i)) atTop (𝓝 (φ (u₀ i))) :=
    ((LinearMap.IsWeak.continuous_eval
      (WeakBilin.pairing (topDualPairing 𝕜 (E i)).flip) φ).tendsto _).comp (hconv i)
  exact (htend.eventually_ne hφ_ne).mono fun n hn hzero ↦ hn (by rw [hzero, map_zero])

/-- If a sequence `u` in `lp E 0` with uniformly bounded `‖·‖_0` gauge converges coordinatewise
weakly to `u₀`, then `u₀` has finite support (`Memℓp u₀ 0`). -/
theorem memℓp_zero_of_tendsto_coord_weak {𝕜 ι : Type*} {E : ι → Type*} [RCLike 𝕜]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    {u : ℕ → lp E 0} {u₀ : ∀ i, E i}
    (hconv : ∀ i, Tendsto (fun n ↦ toWeakSpace 𝕜 (E i) (u n i)) atTop
      (𝓝 (toWeakSpace 𝕜 (E i) (u₀ i))))
    (hbdd : BddAbove (Set.range fun n ↦ ‖u n‖)) :
    Memℓp u₀ 0 :=
  memℓp_zero_of_eventually_ne_zero (eventually_ne_zero_of_tendsto_weak hconv) hbdd

/-- Coordinatewise weak lower semicontinuity of `‖·‖_0`: if `u` in `lp E 0` has uniformly bounded
`‖·‖_0` gauge and converges coordinatewise weakly to `u₀`, then
`‖u₀‖_0 ≤ liminf_{n → ∞} ‖u n‖_0`. -/
theorem norm_zero_le_liminf_of_tendsto_coord_weak {𝕜 ι : Type*} {E : ι → Type*} [RCLike 𝕜]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    {u : ℕ → lp E 0} {u₀ : ∀ i, E i}
    (hconv : ∀ i, Tendsto (fun n ↦ toWeakSpace 𝕜 (E i) (u n i)) atTop
      (𝓝 (toWeakSpace 𝕜 (E i) (u₀ i))))
    (hbdd : BddAbove (Set.range fun n ↦ ‖u n‖)) :
    ‖(⟨u₀, memℓp_zero_of_tendsto_coord_weak hconv hbdd⟩ : lp E 0)‖ ≤
      Filter.liminf (fun n ↦ ‖u n‖) atTop :=
  norm_zero_le_liminf_of_eventually_ne_zero (eventually_ne_zero_of_tendsto_weak hconv) hbdd _

/-- If a sequence `u` in `lp E 0` with uniformly bounded `‖·‖_0` gauge converges coordinatewise in
norm to `u₀`, then `u₀` has finite support (`Memℓp u₀ 0`). -/
theorem memℓp_zero_of_tendsto_coord {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] {u : ℕ → lp E 0} {u₀ : ∀ i, E i}
    (hconv : ∀ i, Tendsto (fun n ↦ u n i) atTop (𝓝 (u₀ i)))
    (hbdd : BddAbove (Set.range fun n ↦ ‖u n‖)) :
    Memℓp u₀ 0 :=
  memℓp_zero_of_eventually_ne_zero (fun i hi ↦ (hconv i).eventually_ne hi) hbdd

/-- Coordinatewise norm lower semicontinuity of `‖·‖_0`: if `u` in `lp E 0` has uniformly bounded
`‖·‖_0` gauge and converges coordinatewise in norm to `u₀`, then
`‖u₀‖_0 ≤ liminf_{n → ∞} ‖u n‖_0`. -/
theorem norm_zero_le_liminf_of_tendsto_coord {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] {u : ℕ → lp E 0} {u₀ : ∀ i, E i}
    (hconv : ∀ i, Tendsto (fun n ↦ u n i) atTop (𝓝 (u₀ i)))
    (hbdd : BddAbove (Set.range fun n ↦ ‖u n‖)) :
    ‖(⟨u₀, memℓp_zero_of_tendsto_coord hconv hbdd⟩ : lp E 0)‖ ≤
      Filter.liminf (fun n ↦ ‖u n‖) atTop :=
  norm_zero_le_liminf_of_eventually_ne_zero (fun i hi ↦ (hconv i).eventually_ne hi) hbdd _

private lemma tendsto_coord_weak_of_inclusion {𝕜 ι : Type*} {E : ι → Type*} [RCLike 𝕜]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    {a : ℝ≥0∞} [Fact (1 ≤ a)] {u : ℕ → lp E 0} {u₀ : lp E a}
    (hconv : Tendsto (fun n ↦ toWeakSpace 𝕜 (lp E a)
      (inclusion (zero_le : (0 : ℝ≥0∞) ≤ a) (u n))) atTop (𝓝 (toWeakSpace 𝕜 (lp E a) u₀))) :
    ∀ i, Tendsto (fun n ↦ toWeakSpace 𝕜 (E i) (u n i)) atTop (𝓝 (toWeakSpace 𝕜 (E i) (u₀ i))) :=
  fun i ↦ (tendsto_coord_weak_of_tendsto_toWeakSpace hconv i).congr fun n ↦ by
    have hc : (inclusion (zero_le : (0 : ℝ≥0∞) ≤ a) (u n)) i = u n i := by simp
    rw [hc]

/-- If a sequence `u` in `lp E 0` with uniformly bounded `‖·‖_0` gauge converges weakly in `lp E a`
(`1 ≤ a`) to `u₀` along the canonical inclusion `lp E 0 → lp E a`, then `Memℓp u₀ 0`. -/
theorem memℓp_zero_of_tendsto_toWeakSpace_inclusion {𝕜 ι : Type*} {E : ι → Type*} [RCLike 𝕜]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    {a : ℝ≥0∞} [Fact (1 ≤ a)] {u : ℕ → lp E 0} {u₀ : lp E a}
    (hconv : Tendsto (fun n ↦ toWeakSpace 𝕜 (lp E a)
      (inclusion (zero_le : (0 : ℝ≥0∞) ≤ a) (u n))) atTop (𝓝 (toWeakSpace 𝕜 (lp E a) u₀)))
    (hbdd : BddAbove (Set.range fun n ↦ ‖u n‖)) :
    Memℓp u₀ 0 :=
  memℓp_zero_of_tendsto_coord_weak (tendsto_coord_weak_of_inclusion hconv) hbdd

/-- Weak lower semicontinuity of `‖·‖_0` along `lp E 0 → lp E a` (`1 ≤ a`): if `u` in `lp E 0` has
uniformly bounded `‖·‖_0` gauge and its canonical images converge weakly in `lp E a` to `u₀`, then
`‖u₀‖_0 ≤ liminf_{n → ∞} ‖u n‖_0`. -/
theorem norm_zero_le_liminf_of_tendsto_toWeakSpace_inclusion {𝕜 ι : Type*} {E : ι → Type*}
    [RCLike 𝕜] [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    {a : ℝ≥0∞} [Fact (1 ≤ a)] {u : ℕ → lp E 0} {u₀ : lp E a}
    (hconv : Tendsto (fun n ↦ toWeakSpace 𝕜 (lp E a)
      (inclusion (zero_le : (0 : ℝ≥0∞) ≤ a) (u n))) atTop (𝓝 (toWeakSpace 𝕜 (lp E a) u₀)))
    (hbdd : BddAbove (Set.range fun n ↦ ‖u n‖)) :
    ‖(⟨u₀, memℓp_zero_of_tendsto_toWeakSpace_inclusion hconv hbdd⟩ : lp E 0)‖ ≤
      Filter.liminf (fun n ↦ ‖u n‖) atTop :=
  norm_zero_le_liminf_of_tendsto_coord_weak (tendsto_coord_weak_of_inclusion hconv) hbdd

end SparsityLSC

/-! ### 3. Goldberg--Thorp strict singularity on $\ell_p(\mathbb{N}, \mathbb{K})$ -/

section StrictlySingularLp

variable {𝕜 : Type*} [RCLike 𝕜]

/-- For `1 ≤ r ≤ a < ∞`, the canonical inclusion `ℓ_r(ℕ, 𝕜) →L[𝕜] ℓ_a(ℕ, 𝕜)` is not a compact
operator. -/
theorem not_isCompactOperator_scaleInclusionCLM {r a : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ a)]
    (hra : r ≤ a) (ha : a ≠ ∞) :
    ¬ IsCompactOperator (scaleInclusionCLM 𝕜 (fun _ : ℕ ↦ 𝕜) hra) := by
  intro hcomp
  let T := scaleInclusionCLM 𝕜 (fun _ : ℕ ↦ 𝕜) hra
  let e : ℕ → lp (fun _ : ℕ ↦ 𝕜) r := fun n ↦ lp.single r n (1 : 𝕜)
  have hr_pos : 0 < r := zero_lt_one.trans_le Fact.out
  have ha0 : a ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ a)).ne'
  have ha_pos : 0 < a.toReal := ENNReal.toReal_pos ha0 ha
  have he_norm : ∀ n, ‖e n‖ ≤ 1 := fun n ↦ by
    simp only [e, lp.norm_single hr_pos, norm_one, le_rfl]
  obtain ⟨m, n, hmn, hdist⟩ := hcomp.exists_dist_lt_of_norm_le he_norm zero_lt_one
  rw [dist_eq_norm, ← map_sub] at hdist
  have h1 : ‖T (e m - e n)‖ ^ a.toReal ≤ 1 :=
    (Real.rpow_le_rpow (norm_nonneg _) hdist.le ha_pos.le).trans_eq (Real.one_rpow _)
  have h2 : (2 : ℝ) ≤ ‖T (e m - e n)‖ ^ a.toReal := by
    have hsum := lp.sum_rpow_le_norm_rpow ha_pos (T (e m - e n)) ({m, n} : Finset ℕ)
    rw [Finset.sum_pair hmn.ne] at hsum
    have hcm : T (e m - e n) m = 1 := by
      have hc : T (e m - e n) m = (e m - e n) m := by simp [T]
      rw [hc]; simp [e, lp.single_apply, hmn.ne]
    have hcn : T (e m - e n) n = -1 := by
      have hc : T (e m - e n) n = (e m - e n) n := by simp [T]
      rw [hc]; simp [e, lp.single_apply, hmn.ne']
    rw [hcm, hcn, norm_one, _root_.norm_neg, norm_one, Real.one_rpow] at hsum
    linarith
  linarith

private lemma exists_mem_infinite_vanishing_prefix {r : ℝ≥0∞} [Fact (1 ≤ r)]
    {M : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) r)} (hM_inf : ¬ Module.Finite 𝕜 M) (N : ℕ) :
    ∃ u ∈ M, ‖u‖ = 1 ∧ ∀ j < N, u j = 0 := by
  let P : M →ₗ[𝕜] (Fin N → 𝕜) :=
    { toFun := fun x j ↦ (x : lp (fun _ : ℕ ↦ 𝕜) r) j.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker_ne : LinearMap.ker P ≠ ⊥ := fun hbot ↦
    hM_inf (Module.Finite.equiv (LinearEquiv.ofInjective P (LinearMap.ker_eq_bot.mp hbot)).symm)
  obtain ⟨x, hx_ker, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hx_pos : 0 < ‖(x : lp (fun _ : ℕ ↦ 𝕜) r)‖ :=
    norm_pos_iff.mpr fun h ↦ hx_ne (Subtype.ext h)
  let u : lp (fun _ : ℕ ↦ 𝕜) r := ((‖(x : lp (fun _ : ℕ ↦ 𝕜) r)‖⁻¹ : ℝ) : 𝕜) • x.val
  refine ⟨u, M.smul_mem _ x.property,
    by simp [u, norm_smul, inv_mul_cancel₀ hx_pos.ne'], fun j hj ↦ ?_⟩
  have hPj : (x : lp (fun _ : ℕ ↦ 𝕜) r) j = 0 := congrFun (LinearMap.mem_ker.mp hx_ker) ⟨j, hj⟩
  simp only [u, FunLike.coe_smul, Pi.smul_apply, hPj, smul_zero]

private lemma exists_lp_tail_cutoff {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ ∞)
    (u : lp (fun _ : ℕ ↦ 𝕜) r) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, N < K ∧ ‖u - ∑ i ∈ Finset.range K, lp.single r i (u i)‖ ≤ ε := by
  have hlim : Tendsto (fun K ↦ ∑ i ∈ Finset.range K, lp.single r i (u i)) atTop (𝓝 u) :=
    (lp.hasSum_single hr u).tendsto_sum_nat
  have hd : Tendsto (fun K ↦ dist u (∑ i ∈ Finset.range K, lp.single r i (u i))) atTop (𝓝 0) := by
    simpa only [dist_self] using (tendsto_const_nhds (x := u)).dist hlim
  have hev : ∀ᶠ K in atTop, ‖u - ∑ i ∈ Finset.range K, lp.single r i (u i)‖ < ε := by
    simpa only [dist_eq_norm] using hd.eventually (gt_mem_nhds hε)
  obtain ⟨K, hNK, hKε⟩ := ((eventually_gt_atTop N).and hev).exists
  exact ⟨K, hNK, hKε.le⟩

private lemma norm_rpow_add_of_disjoint {E : ℕ → Type*} [∀ i, NormedAddCommGroup (E i)]
    {p : ℝ≥0∞} (hp : 0 < p.toReal) {u v : lp E p} (hdisj : ∀ i, u i = 0 ∨ v i = 0) :
    ‖u + v‖ ^ p.toReal = ‖u‖ ^ p.toReal + ‖v‖ ^ p.toReal := by
  refine (lp.hasSum_norm hp (u + v)).unique ?_
  refine ((lp.hasSum_norm hp u).add (lp.hasSum_norm hp v)).congr_fun fun i ↦ ?_
  rw [FunLike.coe_add, Pi.add_apply]
  rcases hdisj i with hu | hv
  · rw [hu, zero_add, _root_.norm_zero, Real.zero_rpow hp.ne', zero_add]
  · rw [hv, add_zero, _root_.norm_zero, Real.zero_rpow hp.ne', add_zero]

private lemma norm_rpow_sum_disjoint_blocks {E : ℕ → Type*} [∀ i, NormedAddCommGroup (E i)]
    {p : ℝ≥0∞} (hp : 0 < p.toReal) {N : ℕ → ℕ} (hN : Monotone N)
    {w : ℕ → lp E p} (hsupp : ∀ k i, (i < N k ∨ N (k + 1) ≤ i) → w k i = 0) (m : ℕ) :
    ‖∑ k ∈ Finset.range m, w k‖ ^ p.toReal =
      ∑ k ∈ Finset.range m, ‖w k‖ ^ p.toReal := by
  induction m with
  | zero => simp [Real.zero_rpow hp.ne']
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
    refine norm_rpow_add_of_disjoint hp fun i ↦ ?_
    by_cases hi : i < N m
    · exact Or.inr (hsupp m i (Or.inl hi))
    · refine Or.inl ?_
      rw [FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun k hk ↦ hsupp k i (Or.inr ?_)
      exact (hN (Finset.mem_range.mp hk)).trans (not_lt.mp hi)

/-- **Goldberg--Thorp theorem**: for `1 ≤ r < a < ∞`, the canonical inclusion
`ℓ_r(ℕ, 𝕜) →L[𝕜] ℓ_a(ℕ, 𝕜)` is strictly singular. -/
theorem isStrictlySingular_scaleInclusionCLM {r a : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ a)]
    (hra : r < a) (ha : a ≠ ∞) :
    (scaleInclusionCLM 𝕜 (fun _ : ℕ ↦ 𝕜) hra.le).IsStrictlySingular := by
  rw [ContinuousLinearMap.isStrictlySingular_iff]
  intro M _ hM_inf ⟨c, hc, hbd⟩
  let T := scaleInclusionCLM 𝕜 (fun _ : ℕ ↦ 𝕜) hra.le
  have hr_top : r ≠ ∞ := hra.ne_top
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  have ha0 : a ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ a)).ne'
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
  have ha_pos : 0 < a.toReal := ENNReal.toReal_pos ha0 ha
  have hr_lt_ha : r.toReal < a.toReal := (ENNReal.toReal_lt_toReal hr_top ha).mpr hra
  let trunc (K : ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) r) : lp (fun _ : ℕ ↦ 𝕜) r :=
    ∑ i ∈ Finset.range K, lp.single r i (x i)
  have hstep : ∀ (k N : ℕ), ∃ p : lp (fun _ : ℕ ↦ 𝕜) r × ℕ,
      p.1 ∈ M ∧ ‖p.1‖ = 1 ∧ (∀ j < N, p.1 j = 0) ∧ N < p.2 ∧
      ‖p.1 - trunc p.2 p.1‖ ≤ (1 / 2 : ℝ) ^ (k + 3) := fun k N ↦ by
    obtain ⟨u, huM, hu1, huvan⟩ := exists_mem_infinite_vanishing_prefix hM_inf N
    obtain ⟨K, hNK, htail⟩ :=
      exists_lp_tail_cutoff hr_top u N (ε := (1 / 2 : ℝ) ^ (k + 3)) (by positivity)
    exact ⟨(u, K), huM, hu1, huvan, hNK, htail⟩
  let Nseq : ℕ → ℕ := fun k ↦ Nat.recOn k 0 fun j Nj ↦ (Classical.choose (hstep j Nj)).2
  let u : ℕ → lp (fun _ : ℕ ↦ 𝕜) r := fun k ↦ (Classical.choose (hstep k (Nseq k))).1
  have hu_spec (k : ℕ) := Classical.choose_spec (hstep k (Nseq k))
  have hN_mono : Monotone Nseq :=
    (strictMono_nat_of_lt_succ fun k ↦ (hu_spec k).2.2.2.1).monotone
  let v : ℕ → lp (fun _ : ℕ ↦ 𝕜) r := fun k ↦ trunc (Nseq (k + 1)) (u k)
  have hv_supp : ∀ k i, (i < Nseq k ∨ Nseq (k + 1) ≤ i) → v k i = 0 := by
    intro k i hi
    simp only [v, trunc, FunLike.coe_sum, Finset.sum_apply, lp.coeFn_single, Finset.sum_pi_single]
    rcases hi with hlt | hge
    · split_ifs with hmem
      · exact (hu_spec k).2.2.1 i hlt
      · rfl
    · exact ite_eq_right (fun hmem ↦ not_lt_of_ge hge (Finset.mem_range.mp hmem))
  have hv_norm_ge (k : ℕ) : (1 / 2 : ℝ) ≤ ‖v k‖ := by
    have herr : ‖u k - v k‖ ≤ 1 / 8 := ((hu_spec k).2.2.2.2).trans <|
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_add_left 3 k)).trans_eq
        (by norm_num)
    have htri : ‖u k‖ ≤ ‖v k‖ + ‖u k - v k‖ := by
      simpa only [add_sub_cancel] using norm_add_le (v k) (u k - v k)
    linarith [(hu_spec k).2.1]
  have hv_norm_le (k : ℕ) : ‖v k‖ ≤ 1 := by
    have h1 : ‖v k‖ ^ r.toReal ≤ 1 := by
      rw [lp.norm_sum_single hr_pos (u k) (Finset.range (Nseq (k + 1)))]
      exact (lp.sum_rpow_le_norm_rpow hr_pos (u k) _).trans_eq
        (by rw [(hu_spec k).2.1, Real.one_rpow])
    by_contra hgt
    linarith [show (1 : ℝ) < ‖v k‖ ^ r.toReal by
      simpa only [Real.one_rpow] using Real.rpow_lt_rpow zero_le_one (not_le.mp hgt) hr_pos]
  let w : ℕ → lp (fun _ : ℕ ↦ 𝕜) a := fun k ↦ T (v k)
  have hw_supp : ∀ k i, (i < Nseq k ∨ Nseq (k + 1) ≤ i) → w k i = 0 := fun k i hi ↦ by
    have hc : w k i = v k i := by simp [w, T]
    rw [hc, hv_supp k i hi]
  have hw_norm_le (k : ℕ) : ‖w k‖ ≤ 1 :=
    (lp.norm_le_norm_of_exponent_le hr0 hra.le fun i ↦ by simp [w, T]).trans (hv_norm_le k)
  have hmain_ineq (m : ℕ) :
      c * ((1 / 2 : ℝ) * (m : ℝ) ^ (1 / r.toReal) - 1 / 4) ≤
        (m : ℝ) ^ (1 / a.toReal) + 1 / 4 := by
    let U : lp (fun _ : ℕ ↦ 𝕜) r := ∑ k ∈ Finset.range m, u k
    let V : lp (fun _ : ℕ ↦ 𝕜) r := ∑ k ∈ Finset.range m, v k
    have herr : ‖U - V‖ ≤ 1 / 4 := by
      rw [show U - V = ∑ k ∈ Finset.range m, (u k - v k) by simp [U, V, Finset.sum_sub_distrib]]
      calc ‖∑ k ∈ Finset.range m, (u k - v k)‖
          ≤ ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ (k + 3) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ (hu_spec k).2.2.2.2)
        _ = (1 / 8 : ℝ) * ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ (1 / 8 : ℝ) * 2 := by
            gcongr; rw [geom_sum_eq (by norm_num)]
            linarith [show 0 ≤ (1 / 2 : ℝ) ^ m by positivity,
              show ((1 / 2 : ℝ) ^ m - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ m by ring]
        _ = 1 / 4 := by norm_num
    have hV_lb : (1 / 2 : ℝ) * (m : ℝ) ^ (1 / r.toReal) ≤ ‖V‖ := by
      have hVr : ((1 / 2 : ℝ) * (m : ℝ) ^ (1 / r.toReal)) ^ r.toReal ≤ ‖V‖ ^ r.toReal := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (Nat.cast_nonneg m),
          one_div_mul_cancel hr_pos.ne', Real.rpow_one,
          norm_rpow_sum_disjoint_blocks hr_pos hN_mono hv_supp m, mul_comm]
        simpa using Finset.sum_le_sum fun k (_ : k ∈ Finset.range m) ↦
          Real.rpow_le_rpow (by positivity) (hv_norm_ge k) hr_pos.le
      have hle := Real.rpow_le_rpow (by positivity) hVr (one_div_pos.mpr hr_pos).le
      rwa [← Real.rpow_mul (by positivity), ← Real.rpow_mul (norm_nonneg V),
        mul_one_div_cancel hr_pos.ne', Real.rpow_one, Real.rpow_one] at hle
    have hTV_ub : ‖T V‖ ≤ (m : ℝ) ^ (1 / a.toReal) := by
      have hWa : ‖T V‖ ^ a.toReal ≤ ((m : ℝ) ^ (1 / a.toReal)) ^ a.toReal := by
        rw [map_sum T v (Finset.range m), norm_rpow_sum_disjoint_blocks ha_pos hN_mono hw_supp m,
          ← Real.rpow_mul (Nat.cast_nonneg m), one_div_mul_cancel ha_pos.ne', Real.rpow_one]
        exact (Finset.sum_le_sum fun k (_ : k ∈ Finset.range m) ↦
          (Real.rpow_le_rpow (norm_nonneg _) (hw_norm_le k) ha_pos.le).trans_eq
            (Real.one_rpow _)).trans_eq (by simp)
      have hle := Real.rpow_le_rpow (by positivity) hWa (one_div_pos.mpr ha_pos).le
      rwa [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (by positivity),
        mul_one_div_cancel ha_pos.ne', Real.rpow_one, Real.rpow_one] at hle
    have hU_lb : ‖V‖ - ‖U - V‖ ≤ ‖U‖ := by
      have htri := norm_add_le U (V - U); rw [add_sub_cancel, norm_sub_rev] at htri; linarith
    have hTU_ub : ‖T U‖ ≤ ‖T V‖ + ‖U - V‖ := by
      have h1 : ‖T U‖ ≤ ‖T V‖ + ‖T (U - V)‖ := by
        simpa only [← map_add, add_sub_cancel] using norm_add_le (T V) (T (U - V))
      linarith [lp.norm_le_norm_of_exponent_le hr0 hra.le (f := U - V) (g := T (U - V))
        fun i ↦ by simp [T]]
    have hcU : c * ‖U‖ ≤ ‖T U‖ := hbd ⟨U, M.sum_mem fun k _ ↦ (hu_spec k).1⟩
    nlinarith
  let δ : ℝ := 1 / r.toReal - 1 / a.toReal
  have hδ_pos : 0 < δ := sub_pos.mpr (one_div_lt_one_div_of_lt hr_pos hr_lt_ha)
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (max 1 ((4 / c + 2) ^ (1 / δ)))
  have hm1 : (1 : ℝ) < (m : ℝ) := (le_max_left _ _).trans_lt hm_gt
  have hm_a_ge1 : 1 ≤ (m : ℝ) ^ (1 / a.toReal) :=
    Real.one_le_rpow hm1.le (one_div_pos.mpr ha_pos).le
  have hm_delta : 4 / c + 2 < (m : ℝ) ^ δ := by
    have hlt := Real.rpow_lt_rpow (by positivity)
      ((le_max_right 1 ((4 / c + 2) ^ (1 / δ))).trans_lt hm_gt) hδ_pos
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ_pos.ne', Real.rpow_one] at hlt
  have hbig : (4 / c + 2) * (m : ℝ) ^ (1 / a.toReal) < (m : ℝ) ^ (1 / r.toReal) := by
    rw [show (m : ℝ) ^ (1 / r.toReal) = (m : ℝ) ^ δ * (m : ℝ) ^ (1 / a.toReal) by
      rw [← Real.rpow_add (zero_lt_one.trans hm1)]; congr 1; simp [δ]]
    exact mul_lt_mul_of_pos_right hm_delta (zero_lt_one.trans_le hm_a_ge1)
  have hlt2 : (2 + c) * (m : ℝ) ^ (1 / a.toReal) < (c / 2) * (m : ℝ) ^ (1 / r.toReal) := by
    rw [← show (c / 2) * ((4 / c + 2) * (m : ℝ) ^ (1 / a.toReal)) =
      (2 + c) * (m : ℝ) ^ (1 / a.toReal) by field_simp; ring]
    exact mul_lt_mul_of_pos_left hbig (half_pos hc)
  nlinarith [hmain_ineq m]

end StrictlySingularLp

end lp

/-! ### 4. Hilbert-space equivalence between strict singularity and compactness -/

namespace ContinuousLinearMap

section HilbertStrictlySingular

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y]

private lemma exists_unit_mem_orthogonal_lt_norm_apply {T : X →L[𝕜] Y} {δ : ℝ} (hδ : 0 < δ)
    (hdist : ∀ K : X →L[𝕜] Y, IsCompactOperator K → δ < ‖T - K‖)
    (F : Submodule 𝕜 X) [FiniteDimensional 𝕜 F] :
    ∃ u ∈ Fᗮ, ‖u‖ = 1 ∧ δ < ‖T u‖ := by
  let P : X →L[𝕜] X := F.starProjection
  let Q : X →L[𝕜] X := Fᗮ.starProjection
  have hP_fin : (P : X →ₗ[𝕜] X).HasFiniteRange := by
    rw [LinearMap.hasFiniteRange_iff_range, show LinearMap.range (P : X →ₗ[𝕜] X) = F from
      F.range_starProjection]
    exact Submodule.FG.of_finite
  have hTP_comp : IsCompactOperator (T.comp P) :=
    (hP_fin.comp_left (T : X →ₗ[𝕜] Y)).isCompactOperator
  have hsub_eq : T - T.comp P = T.comp Q := by
    ext x; simp only [sub_apply, comp_apply]
    have hsum : T (P x) + T (Q x) = T x := by
      dsimp only [P, Q]; rw [← map_add, F.starProjection_add_starProjection_orthogonal]
    exact sub_eq_of_eq_add' hsum.symm
  have hnorm_gt : δ < ‖T.comp Q‖ := hsub_eq ▸ hdist (T.comp P) hTP_comp
  have hex : ∃ x : X, δ * ‖x‖ < ‖(T.comp Q) x‖ := by
    by_contra! hle; exact not_le_of_gt hnorm_gt ((T.comp Q).opNorm_le_bound hδ.le hle)
  obtain ⟨x, hx⟩ := hex
  have hQx_le : ‖Q x‖ ≤ ‖x‖ := by
    have hsq : ‖x‖ ^ 2 = ‖P x‖ ^ 2 + ‖Q x‖ ^ 2 := F.norm_sq_eq_add_norm_sq_starProjection x
    exact (sq_le_sq₀ (norm_nonneg (Q x)) (norm_nonneg x)).mp (by linarith [sq_nonneg ‖P x‖])
  have hQx_gt : δ * ‖Q x‖ < ‖T (Q x)‖ := (mul_le_mul_of_nonneg_left hQx_le hδ.le).trans_lt hx
  have hQx_pos : 0 < ‖Q x‖ := by
    by_contra hnp
    simp only [norm_le_zero_iff.mp (not_lt.mp hnp), norm_zero, mul_zero, map_zero] at hQx_gt
    exact lt_irrefl 0 hQx_gt
  let u : X := ((‖Q x‖⁻¹ : ℝ) : 𝕜) • Q x
  refine ⟨u, Fᗮ.smul_mem _ (Fᗮ.starProjection_apply_mem x),
    by simp [u, norm_smul, inv_mul_cancel₀ hQx_pos.ne'], ?_⟩
  rw [show T u = ((‖Q x‖⁻¹ : ℝ) : 𝕜) • T (Q x) from map_smul T _ _,
    norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hQx_pos)]
  exact (lt_inv_mul_iff₀' hQx_pos).mpr hQx_gt

private lemma norm_sum_sq_of_pairwise_inner_eq_zero {Z : Type*} [NormedAddCommGroup Z]
    [InnerProductSpace 𝕜 Z] {ι : Type*} (s : Finset ι) (w : ι → Z)
    (hortho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪w i, w j⟫_𝕜 = 0) :
    ‖∑ i ∈ s, w i‖ ^ 2 = ∑ i ∈ s, ‖w i‖ ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hinner : ⟪w a, ∑ j ∈ t, w j⟫_𝕜 = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun j hj ↦ hortho a (Finset.mem_insert_self a t) j
        (Finset.mem_insert_of_mem hj) (fun h ↦ ha (h ▸ hj))
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hinner, ← sq, ← sq,
      ih fun i hi j hj hij ↦
        hortho i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij]

/-- For bounded linear operators between Hilbert spaces over `𝕜` (`[RCLike 𝕜]`), strict singularity
is equivalent to compactness. -/
theorem isStrictlySingular_iff_isCompactOperator [CompleteSpace X] [CompleteSpace Y]
    (T : X →L[𝕜] Y) :
    T.IsStrictlySingular ↔ IsCompactOperator T := by
  refine ⟨fun hT ↦ ?_, IsCompactOperator.isStrictlySingular⟩
  by_contra hnot_comp
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
    isClosed_setOfPred_isCompactOperator.isOpen_compl T hnot_comp
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hdist : ∀ K : X →L[𝕜] Y, IsCompactOperator K → δ < ‖T - K‖ := fun K hK ↦ by
    by_contra hle
    refine hball ?_ hK
    rw [mem_ball, dist_comm, dist_eq_norm]
    exact (not_lt.mp hle).trans_lt (half_lt_self hε)
  let StepData (n : ℕ) :=
    { u : Fin n → X //
      (∀ i : Fin n, ‖u i‖ = 1 ∧ δ < ‖T (u i)‖) ∧
      (∀ i j : Fin n, i < j → ⟪u i, u j⟫_𝕜 = 0 ∧ ⟪T (u i), T (u j)⟫_𝕜 = 0) }
  have hinit : StepData 0 := ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  have hnext : ∀ n (d : StepData n),
      ∃ d' : StepData (n + 1), ∀ i : Fin n, d'.val i.castSucc = d.val i := by
    intro n ⟨u, hu_norm, hu_ortho⟩
    let S : Set X := Set.range u ∪ Set.range (fun i : Fin n ↦ T.adjoint (T (u i)))
    let F : Submodule 𝕜 X := Submodule.span 𝕜 S
    have : FiniteDimensional 𝕜 F :=
      FiniteDimensional.span_of_finite 𝕜 ((Set.finite_range u).union (Set.finite_range _))
    obtain ⟨un, hun_orth, hun1, hTun⟩ := exists_unit_mem_orthogonal_lt_norm_apply hδ hdist F
    let u' : Fin (n + 1) → X := Fin.snoc u un
    refine ⟨⟨u', fun i ↦ ?_, fun i j hij ↦ ?_⟩, fun i ↦ by simp [u']⟩
    · exact Fin.lastCases (by simpa only [u', Fin.snoc_last] using ⟨hun1, hTun⟩)
        (fun k ↦ by simpa only [u', Fin.snoc_castSucc] using hu_norm k) i
    · refine Fin.lastCases (fun hlt ↦ absurd hlt (not_lt_of_ge (Fin.le_last j)))
        (fun m hm ↦ ?_) i hij
      refine Fin.lastCases (fun _ ↦ ?_) (fun k hmk ↦ ?_) j hm
      · simp only [u', Fin.snoc_castSucc, Fin.snoc_last]
        refine ⟨(F.mem_orthogonal un).mp hun_orth (u m)
          (Submodule.subset_span (Or.inl ⟨m, rfl⟩)), ?_⟩
        rw [← ContinuousLinearMap.adjoint_inner_left]
        exact (F.mem_orthogonal un).mp hun_orth (T.adjoint (T (u m)))
          (Submodule.subset_span (Or.inr ⟨m, rfl⟩))
      · simpa only [u', Fin.snoc_castSucc] using
          hu_ortho m k (Fin.castSucc_lt_castSucc_iff.mp hmk)
  let seq : ∀ n : ℕ, StepData n := fun n ↦
    Nat.recOn n hinit fun k prev ↦ Classical.choose (hnext k prev)
  have hseq_ext : ∀ n (i : Fin n), (seq (n + 1)).val i.castSucc = (seq n).val i :=
    fun n i ↦ Classical.choose_spec (hnext n (seq n)) i
  let u : ℕ → X := fun k ↦ (seq (k + 1)).val (Fin.last k)
  have hu_agree : ∀ n (i : Fin n), (seq n).val i = u i.val := fun n ↦ by
    induction n with
    | zero => exact fun i ↦ i.elim0
    | succ n ih => exact fun i ↦ Fin.lastCases rfl (fun j ↦ by rw [hseq_ext n j, ih j]; rfl) i
  have hu_norm : ∀ k, ‖u k‖ = 1 := fun k ↦ ((seq (k + 1)).property.1 (Fin.last k)).1
  have hu_T : ∀ k, δ < ‖T (u k)‖ := fun k ↦ ((seq (k + 1)).property.1 (Fin.last k)).2
  have hu_lt : ∀ i j, i < j → ⟪u i, u j⟫_𝕜 = 0 ∧ ⟪T (u i), T (u j)⟫_𝕜 = 0 := fun i j hij ↦ by
    have hpair :=
      (seq (j + 1)).property.2 ⟨i, Nat.lt_succ_of_lt hij⟩ (Fin.last j) (Fin.lt_def.mpr hij)
    rwa [hu_agree (j + 1) ⟨i, Nat.lt_succ_of_lt hij⟩, hu_agree (j + 1) (Fin.last j)] at hpair
  have hu_ortho : Pairwise fun i j ↦ ⟪u i, u j⟫_𝕜 = 0 := fun i j hij ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact (hu_lt i j hlt).1
    · exact absurd rfl hij
    · exact inner_eq_zero_symm.mp (hu_lt j i hgt).1
  have hTu_ortho : Pairwise fun i j ↦ ⟪T (u i), T (u j)⟫_𝕜 = 0 := fun i j hij ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact (hu_lt i j hlt).2
    · exact absurd rfl hij
    · exact inner_eq_zero_symm.mp (hu_lt j i hgt).2
  let M : Submodule 𝕜 X := Submodule.span 𝕜 (Set.range u)
  have hM_inf : ¬ Module.Finite 𝕜 M := fun _ ↦
    Infinite.not_finite
      (LinearIndependent.of_comp M.subtype
        (Orthonormal.linearIndependent ⟨hu_norm, hu_ortho⟩)
          (v := fun k : ℕ ↦ (⟨u k, Submodule.subset_span ⟨k, rfl⟩⟩ : M))).finite
  refine (isStrictlySingular_iff_forall_submodule T).mp hT M hM_inf ⟨δ, hδ, fun ⟨z, hz⟩ ↦ ?_⟩
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hz
  change δ * ‖∑ i ∈ c.support, c i • u i‖ ≤ ‖T (∑ i ∈ c.support, c i • u i)‖
  have hnorm_dom : ‖∑ i ∈ c.support, c i • u i‖ ^ 2 = ∑ i ∈ c.support, ‖c i‖ ^ 2 := by
    rw [norm_sum_sq_of_pairwise_inner_eq_zero c.support (fun i ↦ c i • u i) fun i _ j _ hij ↦ by
      rw [inner_smul_left, inner_smul_right, hu_ortho hij, mul_zero, mul_zero]]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, hu_norm i, mul_one]
  have hnorm_cod : ‖T (∑ i ∈ c.support, c i • u i)‖ ^ 2 =
      ∑ i ∈ c.support, ‖c i‖ ^ 2 * ‖T (u i)‖ ^ 2 := by
    rw [map_sum, show (∑ i ∈ c.support, T (c i • u i)) = ∑ i ∈ c.support, c i • T (u i) from
      Finset.sum_congr rfl fun i _ ↦ map_smul T (c i) (u i)]
    rw [norm_sum_sq_of_pairwise_inner_eq_zero c.support (fun i ↦ c i • T (u i))
      fun i _ j _ hij ↦ by
        rw [inner_smul_left, inner_smul_right, hTu_ortho hij, mul_zero, mul_zero]]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, mul_pow]
  refine (sq_le_sq₀ (mul_nonneg hδ.le (norm_nonneg _)) (norm_nonneg _)).mp ?_
  rw [mul_pow, hnorm_dom, hnorm_cod, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [mul_comm (δ ^ 2) (‖c i‖ ^ 2)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le (hu_T i).le 2) (sq_nonneg ‖c i‖)

end HilbertStrictlySingular

end ContinuousLinearMap
