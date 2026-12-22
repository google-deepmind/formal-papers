/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.UniformSpace.Premetric
public import Mathlib.Topology.Separation.CompletelyRegular

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.UniformSpace.OfCompactT2
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# Fine Uniformities, $P$-Embedded Subspaces, and Dieudonné Completeness

This module develops the universal (fine) uniformity `TopologicalSpace.fineUniformSpace` on a
topological space $X$, Engelking's pseudometric base theorem characterizing entourages in the fine
uniformity via continuous pseudometrics, $P$-embedded subspaces `TopologicalSpace.IsPEmbedded`
with Hausdorff--Bing exact extension, McShane-style bounded extension, positive unbounded
continuous extension, and Shapiro's characterization via the restricted fine uniformity, and
Dieudonné complete spaces `TopologicalSpace.IsDieudonneComplete` with their permanence properties
and concrete positive and negative witnesses. All results are proved unconditionally under
standard Lean axioms.

## Main definitions

* `TopologicalSpace.fineUniformSpace`: the universal (fine) uniformity on a topological space $X$.
* `TopologicalSpace.pseudoMetricSpaceOfIsPseudometric`: `PseudoMetricSpace X` induced by a
  `QuasiUniformity.IsPseudometric` distance function.
* `TopologicalSpace.IsPEmbedded`: $P$-embedded subspaces of a topological space $X$.
* `TopologicalSpace.IsDieudonneComplete`: topological spaces admitting a compatible complete
  uniformity.

## Main results

* `TopologicalSpace.le_toTopologicalSpace_fineUniformSpace`,
  `TopologicalSpace.fineUniformSpace_le_of_le`, `TopologicalSpace.fineUniformSpace_le_of_eq`,
  `TopologicalSpace.fineUniformSpace_toTopologicalSpace_eq`,
  `TopologicalSpace.uniformContinuous_fineUniformSpace_iff_continuous`: compatibility on completely
  regular spaces and universal property of `fineUniformSpace`.
* `TopologicalSpace.isContinuousPremetric_iff_le_pseudoMetricSpaceOfIsPseudometric`,
  `TopologicalSpace.mem_uniformity_fineUniformSpace_iff_exists_continuous_pseudometric`,
  `TopologicalSpace.exists_continuous_pseudometric_of_seq`: pseudometric bridge, Engelking's
  pseudometric base theorem, and countable-sequence pseudometric domination.
* `TopologicalSpace.exists_pseudometric_extension_of_le`,
  `TopologicalSpace.exists_bounded_pseudometric_extension_of_comap_eq`,
  `TopologicalSpace.exists_continuous_nonneg_extension_of_comap_eq`,
  `TopologicalSpace.isPEmbedded_iff_comap_fineUniformSpace_eq`: Hausdorff--Bing dominated
  extension, bounded/positive continuous extension, and Shapiro's characterization of $P$-embedded
  subspaces.
* `TopologicalSpace.IsDieudonneComplete.completelyRegularSpace`,
  `TopologicalSpace.isDieudonneComplete_iff_fineUniformSpace`,
  `TopologicalSpace.isDieudonneComplete_iff_completeSpace_fineUniformSpace`,
  `TopologicalSpace.IsDieudonneComplete.of_completeSpace`,
  `TopologicalSpace.IsDieudonneComplete.of_compactSpace`,
  `TopologicalSpace.IsDieudonneComplete.of_isClosedEmbedding`,
  `TopologicalSpace.instIsDieudonneCompletePi`, `TopologicalSpace.instIsDieudonneCompleteProd`,
  `Homeomorph.isDieudonneComplete_iff`, `TopologicalSpace.isDieudonneComplete_sum_iff`:
  fine-uniformity characterization and permanence properties of Dieudonné completeness.
* `TopologicalSpace.isDieudonneComplete_real`,
  `TopologicalSpace.isDieudonneComplete_nat_arrow_real`,
  `TopologicalSpace.isDieudonneComplete_indiscrete_bool`,
  `TopologicalSpace.not_isDieudonneComplete_sierpinskiBool`,
  `TopologicalSpace.not_isPEmbedded_Ioo_zero_one`: concrete positive and negative witnesses.

## References

* J. Dieudonné, *Sur les espaces uniformes complets*, Ann. Sci. École Norm. Sup. (3) **56** (1939),
  277–291, `doi:10.24033/asens.879`.
* R. Engelking, *General Topology*, 2nd ed., Heldermann Verlag, 1989, ISBN 3-88538-006-4.
* J. R. Isbell, *Uniform Spaces*, Mathematical Surveys 12, American Mathematical Society, 1964,
  `doi:10.1090/surv/012`.
* Ol'ga V. Sipacheva, Mikhail G. Tkachenko, *The completeness of free Boolean topological
  groups*, arXiv:2507.12289 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology Uniformity SetRel

universe u v

namespace TopologicalSpace

/-! ### 1. Fine / Universal Uniformity and Pseudometric Base -/

section FineUniformSpace

private lemma isPseudometric_mk {X : Type*} {d : X → X → ℝ} (hnn : ∀ x y, 0 ≤ d x y)
    (hself : ∀ x, d x x = 0) (hsym : ∀ x y, d x y = d y x)
    (htri : ∀ x y z, d x z ≤ d x y + d y z) : QuasiUniformity.IsPseudometric d := by
  rw [QuasiUniformity.isPseudometric_iff, QuasiUniformity.isQuasiPseudometric_iff,
    QuasiUniformity.isPremetric_iff]
  exact ⟨⟨⟨hnn, hself⟩, htri⟩, hsym⟩

private lemma ps_nn {X : Type*} {d : X → X → ℝ} (hd : QuasiUniformity.IsPseudometric d)
    (x y : X) : 0 ≤ d x y := hd.isQuasiPseudometric.isPremetric.nonneg x y

private lemma ps_self {X : Type*} {d : X → X → ℝ} (hd : QuasiUniformity.IsPseudometric d)
    (x : X) : d x x = 0 := hd.isQuasiPseudometric.isPremetric.self x

private lemma ps_tri {X : Type*} {d : X → X → ℝ} (hd : QuasiUniformity.IsPseudometric d)
    (x y z : X) : d x z ≤ d x y + d y z := hd.isQuasiPseudometric.triangle x y z

private lemma isPseudometric_min_const {X : Type*} {d : X → X → ℝ}
    (hd : QuasiUniformity.IsPseudometric d) {M : ℝ} (hM : 0 ≤ M) :
    QuasiUniformity.IsPseudometric (fun x y ↦ min M (d x y)) :=
  isPseudometric_mk (fun x y ↦ le_min hM (ps_nn hd x y)) (fun x ↦ by simp [ps_self hd x, hM])
    (fun x y ↦ by rw [hd.symm x y]) fun x y z ↦ by
      rcases le_total M (d x y) with hxy | hxy
      · rw [min_eq_left hxy]; have := le_min hM (ps_nn hd y z); linarith [min_le_left M (d x z)]
      · rcases le_total M (d y z) with hyz | hyz
        · rw [min_eq_left hyz]; have := le_min hM (ps_nn hd x y); linarith [min_le_left M (d x z)]
        · rw [min_eq_right hxy, min_eq_right hyz]; exact (min_le_right _ _).trans (ps_tri hd x y z)

/-- The universal (fine) uniformity `fineUniformSpace X` on a topological space $(X, \tau)$,
defined as the infimum in the `UniformSpace X` lattice (i.e., the finest uniformity) over all
uniformities whose induced topology is at least as coarse as $\tau$. -/
@[expose, instance_reducible]
noncomputable def fineUniformSpace (X : Type u) [t : TopologicalSpace X] : UniformSpace X :=
  ⨅ (u : UniformSpace X) (_ : t ≤ u.toTopologicalSpace), u

/-- Definitional unfolding of `fineUniformSpace`. -/
lemma fineUniformSpace_def (X : Type u) [t : TopologicalSpace X] :
    fineUniformSpace X = ⨅ (u : UniformSpace X) (_ : t ≤ u.toTopologicalSpace), u := rfl

/-- The topology induced by `fineUniformSpace X` is at least as coarse as the ambient topology
$\tau$. -/
theorem le_toTopologicalSpace_fineUniformSpace (X : Type u) [t : TopologicalSpace X] :
    t ≤ (fineUniformSpace X).toTopologicalSpace := by
  rw [fineUniformSpace_def, UniformSpace.toTopologicalSpace_iInf]
  exact le_iInf fun u ↦ by rw [UniformSpace.toTopologicalSpace_iInf]; exact le_iInf fun hu ↦ hu

/-- Any uniformity whose induced topology is coarser than $\tau$ is coarser than
`fineUniformSpace X`. -/
theorem fineUniformSpace_le_of_le {X : Type u} [t : TopologicalSpace X] (u : UniformSpace X)
    (hu : t ≤ u.toTopologicalSpace) : fineUniformSpace X ≤ u := iInf₂_le u hu

/-- Any uniformity compatible with $\tau$ is coarser than `fineUniformSpace X`. -/
theorem fineUniformSpace_le_of_eq {X : Type u} [t : TopologicalSpace X] (u : UniformSpace X)
    (hu : u.toTopologicalSpace = t) : fineUniformSpace X ≤ u := fineUniformSpace_le_of_le u hu.ge

/-- On any completely regular space $X$, `fineUniformSpace X` induces the original topology. -/
@[simp]
theorem fineUniformSpace_toTopologicalSpace_eq (X : Type u) [t : TopologicalSpace X]
    [CompletelyRegularSpace X] : (fineUniformSpace X).toTopologicalSpace = t := by
  obtain ⟨u, hu⟩ := CompletelyRegularSpace.exists_uniformSpace (X := X)
  exact le_antisymm
    ((UniformSpace.toTopologicalSpace_mono (fineUniformSpace_le_of_eq u hu)).trans_eq hu)
    (le_toTopologicalSpace_fineUniformSpace X)

/-- Universal property of the fine uniformity: a map $f : X \to Y$ into a uniform space $Y$ is
uniformly continuous with respect to `fineUniformSpace X` iff it is continuous. -/
theorem uniformContinuous_fineUniformSpace_iff_continuous {X : Type u} {Y : Type v}
    [tX : TopologicalSpace X] [uY : UniformSpace Y] {f : X → Y} :
    @UniformContinuous X Y (fineUniformSpace X) uY f ↔ Continuous f := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · have hcont := @UniformContinuous.continuous X Y (fineUniformSpace X) uY f hf
    rw [continuous_iff_le_induced] at hcont ⊢
    exact (le_toTopologicalSpace_fineUniformSpace X).trans hcont
  · rw [uniformContinuous_iff_le_comap]
    exact fineUniformSpace_le_of_le (uY.comap f)
      (UniformSpace.toTopologicalSpace_comap ▸ continuous_iff_le_induced.mp hf)

/-- The `PseudoMetricSpace X` structure whose distance function is a given pseudometric $\varrho$.
-/
@[expose, instance_reducible]
noncomputable def pseudoMetricSpaceOfIsPseudometric {X : Type u} {ϱ : X → X → ℝ}
    (hϱ : QuasiUniformity.IsPseudometric ϱ) : PseudoMetricSpace X where
  dist := ϱ
  dist_self := hϱ.isQuasiPseudometric.isPremetric.self
  dist_comm := hϱ.symm
  dist_triangle := hϱ.isQuasiPseudometric.triangle

/-- The distance function of `pseudoMetricSpaceOfIsPseudometric hϱ` is $\varrho$. -/
@[simp]
lemma dist_pseudoMetricSpaceOfIsPseudometric {X : Type u} {ϱ : X → X → ℝ}
    (hϱ : QuasiUniformity.IsPseudometric ϱ) (x y : X) :
    @dist X (pseudoMetricSpaceOfIsPseudometric hϱ).toDist x y = ϱ x y := rfl

/-- A pseudometric $\varrho$ on $(X, \tau)$ is jointly continuous iff $\tau$ is finer than the
topology induced by `pseudoMetricSpaceOfIsPseudometric hϱ`. -/
theorem isContinuousPremetric_iff_le_pseudoMetricSpaceOfIsPseudometric {X : Type u}
    [t : TopologicalSpace X] {ϱ : X → X → ℝ} (hϱ : QuasiUniformity.IsPseudometric ϱ) :
    QuasiUniformity.IsContinuousPremetric ϱ ↔
      t ≤ (pseudoMetricSpaceOfIsPseudometric hϱ).toUniformSpace.toTopologicalSpace := by
  let P : PseudoMetricSpace X := pseudoMetricSpaceOfIsPseudometric hϱ
  have hball : ∀ x ε, @Metric.ball X P x ε = QuasiUniformity.forwardOpenBall ϱ x ε := fun x ε ↦ by
    ext y; simp [Metric.mem_ball, QuasiUniformity.mem_forwardOpenBall, P, hϱ.symm]
  rw [hϱ.isContinuousPremetric_iff_hasOpenBalls]
  refine ⟨fun hopen s hs ↦ (@isOpen_iff_forall_mem_open X t s).mpr fun x hx ↦ ?_,
    fun hle ↦ QuasiUniformity.hasOpenBalls_iff.mpr fun x ε _ ↦ ?_⟩
  · obtain ⟨ε, hε, hsub⟩ := (@Metric.isOpen_iff X P s).mp hs x hx
    exact ⟨QuasiUniformity.forwardOpenBall ϱ x ε, hball x ε ▸ hsub,
      QuasiUniformity.hasOpenBalls_iff.mp hopen x ε hε,
      by simpa [QuasiUniformity.mem_forwardOpenBall, ps_self hϱ x] using hε⟩
  · rw [← hball]; exact hle _ (@Metric.isOpen_ball X P x ε)

/-- Engelking's pseudometric base theorem: a subset $U \subseteq X \times X$ is an entourage in
`fineUniformSpace X` iff it contains $\{ (x, y) \mid \varrho(x, y) < 1 \}$ for some continuous
pseudometric $\varrho$ on $X$. -/
theorem mem_uniformity_fineUniformSpace_iff_exists_continuous_pseudometric {X : Type u}
    [t : TopologicalSpace X] {U : Set (X × X)} :
    U ∈ 𝓤[fineUniformSpace X] ↔
      ∃ ϱ : X → X → ℝ, QuasiUniformity.IsPseudometric ϱ ∧
        QuasiUniformity.IsContinuousPremetric ϱ ∧ {p : X × X | ϱ p.1 p.2 < 1} ⊆ U := by
  constructor
  · intro hU
    let S : Set (UniformSpace X) := {u : UniformSpace X | t ≤ u.toTopologicalSpace}
    have hdir : DirectedOn (fun u₁ u₂ : UniformSpace X ↦ 𝓤[u₁] ≥ 𝓤[u₂]) S := fun u₁ hu₁ u₂ hu₂ ↦
      ⟨u₁ ⊓ u₂, show t ≤ (u₁ ⊓ u₂).toTopologicalSpace from le_inf hu₁ hu₂,
        show 𝓤[u₁ ⊓ u₂] ≤ 𝓤[u₁] from inf_le_left, show 𝓤[u₁ ⊓ u₂] ≤ 𝓤[u₂] from inf_le_right⟩
    have hU' : U ∈ ⨅ u ∈ S, 𝓤[u] := by
      rw [fineUniformSpace_def, iInf_uniformity] at hU; simp_rw [iInf_uniformity] at hU; exact hU
    obtain ⟨u, hu, hUu⟩ := (mem_biInf_of_directed hdir
      ⟨⊤, show t ≤ (⊤ : UniformSpace X).toTopologicalSpace from le_top⟩).mp hU'
    have hstep : ∀ W : SetRel X X, W ∈ 𝓤[u] →
        {V : SetRel X X // V ∈ 𝓤[u] ∧ SetRel.IsSymm V ∧ V ○ V ⊆ W} := fun W hW ↦ by
      classical
      have hex : ∃ V ∈ 𝓤[u], SetRel.IsSymm V ∧ V ○ V ⊆ W :=
        let ⟨V, hVu, hVs, hVV⟩ := @comp_symm_of_uniformity X u W hW
        ⟨V, hVu, ⟨fun _ _ h ↦ hVs h⟩, hVV⟩
      exact ⟨hex.choose, hex.choose_spec⟩
    obtain ⟨V0, hV0u, hV0symm, hV0sub⟩ := @symm_of_uniformity X u U hUu
    let Vseq : ℕ → {V : SetRel X X // V ∈ 𝓤[u] ∧ SetRel.IsSymm V} := Nat.rec ⟨V0, hV0u, hV0symm⟩
      fun _ p ↦ let q := hstep p.val p.property.1; ⟨q.val, q.property.1, q.property.2.1⟩
    have hV_comp : ∀ n : ℕ, (Vseq (n + 1)).val ○ (Vseq (n + 1)).val ⊆ (Vseq n).val := fun n ↦
      (hstep (Vseq n).val (Vseq n).property.1).property.2.2
    have hV_anti : Antitone (fun n : ℕ ↦ (Vseq n).val) := antitone_nat_of_succ_le fun n ↦
      have := @isRefl_of_mem_uniformity X u (Vseq (n + 1)).val (Vseq (n + 1)).property.1
      SetRel.left_subset_comp.trans (hV_comp n)
    let F : Filter (X × X) := ⨅ n : ℕ, 𝓟 (Vseq n).val
    have hF_basis : F.HasAntitoneBasis (fun n : ℕ ↦ (Vseq n).val) :=
      Filter.HasAntitoneBasis.iInf_principal hV_anti
    let u' : UniformSpace X := UniformSpace.ofCore
      { uniformity := F
        refl := le_iInf fun n ↦ principal_mono.mpr
          (SetRel.id_subset_iff.mpr ⟨fun x ↦ @refl_mem_uniformity X u x (Vseq n).val
              (Vseq n).property.1⟩)
        symm := le_iInf fun n ↦ le_principal_iff.mpr <| by
          have := (Vseq n).property.2; rw [Filter.mem_map, hF_basis.mem_iff]
          exact ⟨n, fun _ hxy ↦ SetRel.symm (Vseq n).val hxy⟩
        comp := le_iInf fun n ↦ le_principal_iff.mpr <|
          Filter.mem_of_superset (Filter.mem_lift' (hF_basis.mem (n + 1))) (hV_comp n) }
    have htu' : t ≤ u'.toTopologicalSpace := hu.trans (UniformSpace.toTopologicalSpace_mono
      (show 𝓤[u] ≤ F from le_iInf fun n ↦ le_principal_iff.mpr (Vseq n).property.1))
    obtain ⟨P, hPu'⟩ := @UniformSpace.metrizable_uniformity X u' hF_basis.isCountablyGenerated
    obtain ⟨ε, hε, hεsub⟩ := (@Metric.uniformity_basis_dist X P).mem_iff.mp
      (show (Vseq 0).val ∈ 𝓤[P.toUniformSpace] from hPu' ▸ hF_basis.mem 0)
    let ϱ : X → X → ℝ := fun x y ↦ (1 / ε) * @dist X P.toDist x y
    have hϱ_ps : QuasiUniformity.IsPseudometric ϱ := isPseudometric_mk
      (fun _ _ ↦ mul_nonneg (by positivity) (@dist_nonneg X P _ _)) (fun x ↦ by simp [ϱ])
      (fun x y ↦ by simp [ϱ, @dist_comm X P x y]) fun x y z ↦
        (mul_le_mul_of_nonneg_left (@dist_triangle X P x y z) (by positivity)).trans_eq
          (mul_add _ _ _)
    refine ⟨ϱ, hϱ_ps, ?_, fun ⟨x, y⟩ hxy ↦ hV0sub (hεsub ?_)⟩
    · rw [hϱ_ps.isContinuousPremetric_iff_hasOpenBalls, QuasiUniformity.hasOpenBalls_iff]
      intro x r _
      have heq : QuasiUniformity.forwardOpenBall ϱ x r = @Metric.ball X P x (ε * r) := by
        ext y; simp only [QuasiUniformity.mem_forwardOpenBall, @Metric.mem_ball X P, ϱ,
          one_div, inv_mul_lt_iff₀ hε, @dist_comm X P x y]
      exact heq ▸ htu' _ (hPu' ▸ @Metric.isOpen_ball X P x (ε * r))
    · simp only [Set.mem_ofPred_eq, ϱ, one_div, inv_mul_lt_iff₀ hε, mul_one] at hxy; exact hxy
  · rintro ⟨ϱ, hϱ_ps, hϱ_cont, hsub⟩
    let P : PseudoMetricSpace X := pseudoMetricSpaceOfIsPseudometric hϱ_ps
    have hle_u := fineUniformSpace_le_of_le P.toUniformSpace
      ((isContinuousPremetric_iff_le_pseudoMetricSpaceOfIsPseudometric hϱ_ps).mp hϱ_cont)
    exact Filter.mem_of_superset (hle_u (by simpa [P] using
      (@Metric.uniformity_basis_dist X P).mem_of_mem (i := (1 : ℝ)) zero_lt_one)) hsub

/-- Countable-sequence pseudometric domination: any sequence $(d_n)_{n \in \mathbb{N}}$ of
continuous pseudometrics on $X$ is dominated by a single continuous pseudometric
$\varrho(x, y) = \sum_{n=0}^\infty 2^{-(n+1)} \min(1, d_n(x, y))$. -/
theorem exists_continuous_pseudometric_of_seq {X : Type u} [TopologicalSpace X]
    {d : ℕ → X → X → ℝ} (hd_ps : ∀ n, QuasiUniformity.IsPseudometric (d n))
    (hd_cont : ∀ n, QuasiUniformity.IsContinuousPremetric (d n)) :
    ∃ ϱ : X → X → ℝ, QuasiUniformity.IsPseudometric ϱ ∧
      QuasiUniformity.IsContinuousPremetric ϱ ∧
      ∀ n x y, ϱ x y < (1 / 2 : ℝ) ^ (n + 1) → d n x y < 1 := by
  let f : ℕ → X × X → ℝ := fun n p ↦ (1 / 2 : ℝ) ^ (n + 1) * min 1 (d n p.1 p.2)
  have hf_nn : ∀ n p, 0 ≤ f n p := fun n p ↦
    mul_nonneg (by positivity) (le_min zero_le_one (ps_nn (hd_ps n) p.1 p.2))
  have hf_bd : ∀ n p, ‖f n p‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := fun n p ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn n p)]
    exact mul_le_of_le_one_right (by positivity) (min_le_left 1 _)
  have hsum_geom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) := by
    simpa [pow_succ'] using summable_geometric_two.mul_left (1 / 2 : ℝ)
  have hf_sum : ∀ x y : X, Summable (fun n ↦ f n (x, y)) := fun x y ↦
    hsum_geom.of_nonneg_of_le (fun n ↦ hf_nn n (x, y)) fun n ↦ by
      simpa [Real.norm_eq_abs, abs_of_nonneg (hf_nn n (x, y))] using hf_bd n (x, y)
  let ϱ : X → X → ℝ := fun x y ↦ ∑' n : ℕ, f n (x, y)
  have hϱ_ps : QuasiUniformity.IsPseudometric ϱ := isPseudometric_mk
    (fun x y ↦ tsum_nonneg fun n ↦ hf_nn n (x, y)) (fun x ↦ by simp [ϱ, f, ps_self (hd_ps _) x])
    (fun x y ↦ by simp only [ϱ, f]; congr 1; ext n; rw [(hd_ps n).symm x y]) fun x y z ↦ by
      have hle : ∀ n : ℕ, f n (x, z) ≤ f n (x, y) + f n (y, z) := fun n ↦ by
        dsimp only [f]; rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (isPseudometric_min_const (hd_ps n) zero_le_one).isQuasiPseudometric.triangle x y z
      exact ((hf_sum x z).tsum_le_tsum hle ((hf_sum x y).add (hf_sum y z))).trans_eq
        ((hf_sum x y).tsum_add (hf_sum y z))
  have hϱ_cont : QuasiUniformity.IsContinuousPremetric ϱ :=
    QuasiUniformity.isContinuousPremetric_iff.mpr <| continuous_tsum (fun n ↦ continuous_const.mul
      (continuous_const.min (QuasiUniformity.isContinuousPremetric_iff.mp (hd_cont n))))
      hsum_geom hf_bd
  refine ⟨ϱ, hϱ_ps, hϱ_cont, fun n x y hlt ↦ ?_⟩
  have hmin : (1 / 2 : ℝ) ^ (n + 1) * min 1 (d n x y) < (1 / 2 : ℝ) ^ (n + 1) * 1 := by
    simpa [f] using ((hf_sum x y).le_tsum n fun k _ ↦ hf_nn k (x, y)).trans_lt hlt
  exact (min_lt_iff.mp (lt_of_mul_lt_mul_left hmin (by positivity))).resolve_left (lt_irrefl 1)

end FineUniformSpace

/-! ### 2. $P$-Embedded Subspaces and Shapiro's Theorem -/

section PEmbedded

/-- A subset $Y \subseteq X$ of a topological space $X$ is *$P$-embedded* in $X$ if every
continuous pseudometric $\varrho$ on $Y$ (with the subspace topology) extends to a continuous
pseudometric $\varrho_X$ on $X$. -/
@[expose]
def IsPEmbedded {X : Type u} [TopologicalSpace X] (Y : Set X) : Prop :=
  ∀ ϱ : Y → Y → ℝ, QuasiUniformity.IsPseudometric ϱ → QuasiUniformity.IsContinuousPremetric ϱ →
    ∃ ϱX : X → X → ℝ, QuasiUniformity.IsPseudometric ϱX ∧
      QuasiUniformity.IsContinuousPremetric ϱX ∧ ∀ a b : Y, ϱX a b = ϱ a b

/-- Definitional unfolding of `IsPEmbedded`. -/
lemma isPEmbedded_def {X : Type u} [TopologicalSpace X] (Y : Set X) :
    IsPEmbedded Y =
      (∀ ϱ : Y → Y → ℝ, QuasiUniformity.IsPseudometric ϱ →
        QuasiUniformity.IsContinuousPremetric ϱ →
        ∃ ϱX : X → X → ℝ, QuasiUniformity.IsPseudometric ϱX ∧
          QuasiUniformity.IsContinuousPremetric ϱX ∧ ∀ a b : Y, ϱX a b = ϱ a b) := rfl

/-- Characterization of `IsPEmbedded`. -/
lemma isPEmbedded_iff {X : Type u} [TopologicalSpace X] {Y : Set X} :
    IsPEmbedded Y ↔
      ∀ ϱ : Y → Y → ℝ, QuasiUniformity.IsPseudometric ϱ →
        QuasiUniformity.IsContinuousPremetric ϱ →
        ∃ ϱX : X → X → ℝ, QuasiUniformity.IsPseudometric ϱX ∧
          QuasiUniformity.IsContinuousPremetric ϱX ∧ ∀ a b : Y, ϱX a b = ϱ a b := Iff.rfl

private lemma isPseudometric_zero {X : Type*} :
    QuasiUniformity.IsPseudometric (fun _ _ : X ↦ (0 : ℝ)) :=
  isPseudometric_mk (fun _ _ ↦ le_rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ by norm_num)

private lemma isContinuousPremetric_zero {X : Type*} [TopologicalSpace X] :
    QuasiUniformity.IsContinuousPremetric (fun _ _ : X ↦ (0 : ℝ)) :=
  QuasiUniformity.isContinuousPremetric_iff.mpr continuous_const

private lemma isPseudometric_const_mul {X : Type u} {d : X → X → ℝ}
    (hd : QuasiUniformity.IsPseudometric d) {c : ℝ} (hc : 0 ≤ c) :
    QuasiUniformity.IsPseudometric (fun x y ↦ c * d x y) :=
  isPseudometric_mk (fun x y ↦ mul_nonneg hc (ps_nn hd x y)) (fun x ↦ by simp [ps_self hd x])
    (fun x y ↦ by rw [hd.symm x y]) fun x y z ↦
      (mul_le_mul_of_nonneg_left (ps_tri hd x y z) hc).trans_eq (mul_add _ _ _)

private lemma isContinuousPremetric_const_mul {X : Type u} [TopologicalSpace X] {d : X → X → ℝ}
    (hd : QuasiUniformity.IsContinuousPremetric d) (c : ℝ) :
    QuasiUniformity.IsContinuousPremetric (fun x y ↦ c * d x y) :=
  QuasiUniformity.isContinuousPremetric_iff.mpr
    (continuous_const.mul (QuasiUniformity.isContinuousPremetric_iff.mp hd))

private lemma isContinuousPremetric_min_const {X : Type u} [TopologicalSpace X] {d : X → X → ℝ}
    (hd : QuasiUniformity.IsContinuousPremetric d) (M : ℝ) :
    QuasiUniformity.IsContinuousPremetric (fun x y ↦ min M (d x y)) :=
  QuasiUniformity.isContinuousPremetric_iff.mpr
    (continuous_const.min (QuasiUniformity.isContinuousPremetric_iff.mp hd))

private lemma isPseudometric_abs_sub {X : Type u} (f : X → ℝ) :
    QuasiUniformity.IsPseudometric (fun x y ↦ |f x - f y|) :=
  isPseudometric_mk (fun _ _ ↦ abs_nonneg _) (fun _ ↦ by simp)
    (fun _ _ ↦ abs_sub_comm _ _) (fun _ _ _ ↦ abs_sub_le _ _ _)

private lemma isContinuousPremetric_abs_sub {X : Type u} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) : QuasiUniformity.IsContinuousPremetric (fun x y ↦ |f x - f y|) :=
  QuasiUniformity.isContinuousPremetric_iff.mpr
    ((hf.comp continuous_fst).sub (hf.comp continuous_snd)).abs

private lemma isPseudometric_cutoff {X : Type*} {d : X → X → ℝ} {φ : X → ℝ}
    (hd : QuasiUniformity.IsPseudometric d) (hφ : ∀ x, 0 ≤ φ x) :
    QuasiUniformity.IsPseudometric (fun x₁ x₂ ↦ min (φ x₁ + φ x₂) (d x₁ x₂ + |φ x₁ - φ x₂|)) := by
  have hdm' : QuasiUniformity.IsPseudometric (fun x y ↦ d x y + |φ x - φ y|) :=
    isPseudometric_mk (fun x y ↦ add_nonneg (ps_nn hd x y) (abs_nonneg _))
      (fun x ↦ by simp [ps_self hd x]) (fun x y ↦ by rw [hd.symm x y, abs_sub_comm])
      fun x y z ↦ by linarith [ps_tri hd x y z, abs_sub_le (φ x) (φ y) (φ z)]
  refine isPseudometric_mk (fun x₁ x₂ ↦ le_min (add_nonneg (hφ x₁) (hφ x₂)) (ps_nn hdm' x₁ x₂))
    (fun x ↦ le_antisymm ((min_le_right _ _).trans_eq (ps_self hdm' x))
      (le_min (add_nonneg (hφ x) (hφ x)) (ps_nn hdm' x x)))
    (fun x₁ x₂ ↦ by simp only [add_comm (φ x₁) (φ x₂), hdm'.symm x₁ x₂]) fun x₁ x₂ x₃ ↦ ?_
  have hle_r : φ x₃ ≤ φ x₂ + (d x₂ x₃ + |φ x₂ - φ x₃|) := by
    linarith [ps_nn hd x₂ x₃, neg_le_abs (φ x₂ - φ x₃)]
  have hle_l : φ x₁ ≤ φ x₂ + (d x₁ x₂ + |φ x₁ - φ x₂|) := by
    linarith [ps_nn hd x₁ x₂, le_abs_self (φ x₁ - φ x₂)]
  rcases le_total (φ x₁ + φ x₂) (d x₁ x₂ + |φ x₁ - φ x₂|) with h12 | h12 <;>
    rcases le_total (φ x₂ + φ x₃) (d x₂ x₃ + |φ x₂ - φ x₃|) with h23 | h23
  · rw [min_eq_left h12, min_eq_left h23]; exact (min_le_left _ _).trans (by linarith [hφ x₂])
  · rw [min_eq_left h12, min_eq_right h23]; exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_right h12, min_eq_left h23]; exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_right h12, min_eq_right h23]; exact (min_le_right _ _).trans (ps_tri hdm' x₁ x₂ x₃)

private lemma isContinuousPremetric_cutoff {X : Type*} [TopologicalSpace X] {d : X → X → ℝ}
    {φ : X → ℝ} (hd : QuasiUniformity.IsContinuousPremetric d) (hφ : Continuous φ) :
    QuasiUniformity.IsContinuousPremetric
      (fun x₁ x₂ ↦ min (φ x₁ + φ x₂) (d x₁ x₂ + |φ x₁ - φ x₂|)) :=
  QuasiUniformity.isContinuousPremetric_iff.mpr <|
    ((hφ.comp continuous_fst).add (hφ.comp continuous_snd)).min
      ((QuasiUniformity.isContinuousPremetric_iff.mp hd).add
        (QuasiUniformity.isContinuousPremetric_iff.mp (isContinuousPremetric_abs_sub hφ)))

/-- Hausdorff--Bing exact extension theorem: if a pseudometric $\varrho$ on a nonempty subset
$Y \subseteq X$ is dominated on $Y \times Y$ by a continuous pseudometric $\sigma$ on $X$, then
$\varrho$ extends to a continuous pseudometric $\varrho_X \le \sigma$ on $X$. -/
theorem exists_pseudometric_extension_of_le {X : Type u} [TopologicalSpace X]
    {Y : Set X} (hY : Y.Nonempty) {ϱ : Y → Y → ℝ} (hϱ : QuasiUniformity.IsPseudometric ϱ)
    {σ : X → X → ℝ} (hσ : QuasiUniformity.IsPseudometric σ)
    (hσ_cont : QuasiUniformity.IsContinuousPremetric σ) (hdom : ∀ a b : Y, ϱ a b ≤ σ a b) :
    ∃ ϱX : X → X → ℝ, QuasiUniformity.IsPseudometric ϱX ∧
      QuasiUniformity.IsContinuousPremetric ϱX ∧
      (∀ x₁ x₂ : X, ϱX x₁ x₂ ≤ σ x₁ x₂) ∧ (∀ a b : Y, ϱX a b = ϱ a b) := by
  have : Nonempty Y := hY.to_subtype
  let I : X → X → ℝ := fun x₁ x₂ ↦ ⨅ p : Y × Y, σ x₁ p.1 + ϱ p.1 p.2 + σ p.2 x₂
  have hI_nn : ∀ x₁ x₂ (p : Y × Y), 0 ≤ σ x₁ p.1 + ϱ p.1 p.2 + σ p.2 x₂ := fun _ _ _ ↦
    add_nonneg (add_nonneg (ps_nn hσ _ _) (ps_nn hϱ _ _)) (ps_nn hσ _ _)
  have hI_bdd : ∀ x₁ x₂, BddBelow (Set.range fun p : Y × Y ↦ σ x₁ p.1 + ϱ p.1 p.2 + σ p.2 x₂) :=
    fun x₁ x₂ ↦ ⟨0, Set.forall_mem_range.mpr (hI_nn x₁ x₂)⟩
  let ϱX : X → X → ℝ := fun x₁ x₂ ↦ min (σ x₁ x₂) (I x₁ x₂)
  have hI_symm : ∀ x₁ x₂, I x₁ x₂ = I x₂ x₁ := fun x₁ x₂ ↦ le_antisymm
    (le_ciInf fun p ↦ (ciInf_le (hI_bdd x₁ x₂) (p.2, p.1)).trans_eq
      (by rw [hσ.symm x₁ p.2, hϱ.symm p.2 p.1, hσ.symm p.1 x₂]; ring))
    (le_ciInf fun p ↦ (ciInf_le (hI_bdd x₂ x₁) (p.2, p.1)).trans_eq
      (by rw [hσ.symm x₂ p.2, hϱ.symm p.2 p.1, hσ.symm p.1 x₁]; ring))
  have hI_tri_l : ∀ x₁ x₂ x₃, I x₁ x₃ ≤ σ x₁ x₂ + I x₂ x₃ := fun x₁ x₂ x₃ ↦
    sub_le_iff_le_add'.mp <| le_ciInf fun q ↦ sub_le_iff_le_add'.mpr <|
      (ciInf_le (hI_bdd x₁ x₃) q).trans (by linarith [ps_tri hσ x₁ x₂ q.1])
  have hI_tri_r : ∀ x₁ x₂ x₃, I x₁ x₃ ≤ I x₁ x₂ + σ x₂ x₃ := fun x₁ x₂ x₃ ↦
    sub_le_iff_le_add.mp <| le_ciInf fun p ↦ sub_le_iff_le_add.mpr <|
      (ciInf_le (hI_bdd x₁ x₃) p).trans (by linarith [ps_tri hσ p.2 x₂ x₃])
  have hI_tri_b : ∀ x₁ x₂ x₃, I x₁ x₃ ≤ I x₁ x₂ + I x₂ x₃ := fun x₁ x₂ x₃ ↦ by
    suffices h : I x₁ x₃ - I x₂ x₃ ≤ I x₁ x₂ by linarith
    refine le_ciInf fun p ↦ ?_
    suffices h2 : I x₁ x₃ - (σ x₁ p.1 + ϱ p.1 p.2 + σ p.2 x₂) ≤ I x₂ x₃ by linarith
    exact le_ciInf fun q ↦ sub_le_iff_le_add'.mpr <| (ciInf_le (hI_bdd x₁ x₃) (p.1, q.2)).trans
      (by linarith [ps_tri hϱ p.1 p.2 q.2, ps_tri hϱ p.2 q.1 q.2, ps_tri hσ p.2 x₂ q.1,
        hdom p.2 q.1])
  have hϱX_ps : QuasiUniformity.IsPseudometric ϱX := isPseudometric_mk
    (fun x₁ x₂ ↦ le_min (ps_nn hσ x₁ x₂) (le_ciInf (hI_nn x₁ x₂)))
    (fun x ↦ le_antisymm ((min_le_left _ _).trans_eq (ps_self hσ x))
      (le_min (ps_nn hσ x x) (le_ciInf (hI_nn x x))))
    (fun x₁ x₂ ↦ by simp only [ϱX, hσ.symm x₁ x₂, hI_symm x₁ x₂]) fun x₁ x₂ x₃ ↦ by
      rcases le_total (σ x₁ x₂) (I x₁ x₂) with h12 | h12 <;>
        rcases le_total (σ x₂ x₃) (I x₂ x₃) with h23 | h23
      · simp only [ϱX, min_eq_left h12, min_eq_left h23]
        exact (min_le_left _ _).trans (ps_tri hσ x₁ x₂ x₃)
      · simp only [ϱX, min_eq_left h12, min_eq_right h23]
        exact (min_le_right _ _).trans (hI_tri_l x₁ x₂ x₃)
      · simp only [ϱX, min_eq_right h12, min_eq_left h23]
        exact (min_le_right _ _).trans (hI_tri_r x₁ x₂ x₃)
      · simp only [ϱX, min_eq_right h12, min_eq_right h23]
        exact (min_le_right _ _).trans (hI_tri_b x₁ x₂ x₃)
  have hϱX_cont : QuasiUniformity.IsContinuousPremetric ϱX := by
    rw [hϱX_ps.isContinuousPremetric_iff_hasOpenBalls, QuasiUniformity.hasOpenBalls_iff]
    intro x₀ ε _; rw [isOpen_iff_forall_mem_open]; intro y hy
    have hδ : 0 < ε - ϱX x₀ y := sub_pos.mpr (QuasiUniformity.mem_forwardOpenBall.mp hy)
    refine ⟨QuasiUniformity.forwardOpenBall σ y (ε - ϱX x₀ y), fun z hz ↦ ?_,
      QuasiUniformity.hasOpenBalls_iff.mp (hσ.isContinuousPremetric_iff_hasOpenBalls.mp hσ_cont)
        y (ε - ϱX x₀ y) hδ, by simp [QuasiUniformity.mem_forwardOpenBall, ps_self hσ y, hδ]⟩
    rw [QuasiUniformity.mem_forwardOpenBall] at hz ⊢
    linarith [min_le_left (σ y z) (I y z), ps_tri hϱX_ps x₀ y z]
  refine ⟨ϱX, hϱX_ps, hϱX_cont, fun _ _ ↦ min_le_left _ _, fun a b ↦ le_antisymm
    ((min_le_right _ _).trans ((ciInf_le (hI_bdd a b) (a, b)).trans_eq (by simp [ps_self hσ])))
    (le_min (hdom a b) (le_ciInf fun p ↦ by
      linarith [ps_tri hϱ a p.1 b, ps_tri hϱ p.1 p.2 b, hdom a p.1, hdom p.2 b]))⟩

/-- Bounded continuous pseudometric extension under equality of restricted and subspace fine
uniformities (Shapiro's bounded step). -/
theorem exists_bounded_pseudometric_extension_of_comap_eq {X : Type u} [TopologicalSpace X]
    {Y : Set X} (hcomap : (fineUniformSpace X).comap (Subtype.val : Y → X) = fineUniformSpace Y)
    {ϱ : Y → Y → ℝ} (hϱ : QuasiUniformity.IsPseudometric ϱ)
    (hϱ_cont : QuasiUniformity.IsContinuousPremetric ϱ)
    {M : ℝ} (hM : 0 < M) (hbd : ∀ a b : Y, ϱ a b ≤ M) :
    ∃ ϱX : X → X → ℝ, QuasiUniformity.IsPseudometric ϱX ∧
      QuasiUniformity.IsContinuousPremetric ϱX ∧
      (∀ x₁ x₂ : X, ϱX x₁ x₂ ≤ M) ∧ (∀ a b : Y, ϱX a b = ϱ a b) := by
  rcases Y.eq_empty_or_nonempty with rfl | hY
  · exact ⟨fun _ _ ↦ 0, isPseudometric_zero, isContinuousPremetric_zero,
      fun _ _ ↦ hM.le, fun a ↦ a.property.elim⟩
  · have hstep : ∀ k : ℕ, ∃ dk : X → X → ℝ, QuasiUniformity.IsPseudometric dk ∧
        QuasiUniformity.IsContinuousPremetric dk ∧
        ∀ a b : Y, dk a b < 1 → ϱ a b < M * (1 / 2 : ℝ) ^ (k + 1) := fun k ↦ by
      let c : ℝ := 1 / (M * (1 / 2 : ℝ) ^ (k + 1))
      have hmem : {p : Y × Y | ϱ p.1 p.2 < M * (1 / 2 : ℝ) ^ (k + 1)} ∈
          𝓤[(fineUniformSpace X).comap (Subtype.val : Y → X)] := by
        rw [hcomap]
        refine mem_uniformity_fineUniformSpace_iff_exists_continuous_pseudometric.mpr
          ⟨fun a b ↦ c * ϱ a b, isPseudometric_const_mul hϱ (by positivity),
            isContinuousPremetric_const_mul hϱ_cont c, fun ⟨a, b⟩ hab ↦ ?_⟩
        rw [Set.mem_ofPred_eq] at hab ⊢; dsimp only [c] at hab
        rwa [one_div, inv_mul_lt_iff₀ (by positivity : (0 : ℝ) < M * (1 / 2 : ℝ) ^ (k + 1)),
          mul_one] at hab
      rw [uniformity_comap, Filter.mem_comap] at hmem
      obtain ⟨V, hVx, hVsub⟩ := hmem
      obtain ⟨dk, hdk_ps, hdk_cont, hdk_sub⟩ :=
        mem_uniformity_fineUniformSpace_iff_exists_continuous_pseudometric.mp hVx
      exact ⟨dk, hdk_ps, hdk_cont, fun a b hab ↦
        hVsub (show (a, b) ∈ Prod.map Subtype.val Subtype.val ⁻¹' V from hdk_sub hab)⟩
    classical
    choose dk hdk_ps hdk_cont hdk_imp using hstep
    obtain ⟨ϱseq, hseq_ps, hseq_cont, hseq_imp⟩ :=
      exists_continuous_pseudometric_of_seq hdk_ps hdk_cont
    let σ : X → X → ℝ := fun x₁ x₂ ↦ (2 * M) * ϱseq x₁ x₂
    have hσ_ps := isPseudometric_const_mul hseq_ps (by positivity : 0 ≤ 2 * M)
    have hdom : ∀ a b : Y, ϱ a b ≤ σ a b := fun a b ↦ by
      by_cases hall : ∀ k : ℕ, dk k a b < 1
      · have htend : Tendsto (fun k : ℕ ↦ M * (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 0) := by
          simpa only [Function.comp_def, mul_zero] using
            ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
              (by norm_num : (1 / 2 : ℝ) < 1)).const_mul M).comp (tendsto_add_atTop_nat 1)
        exact (le_of_tendsto_of_tendsto' tendsto_const_nhds htend
          fun k ↦ (hdk_imp k a b (hall k)).le).trans (ps_nn hσ_ps a b)
      · push Not at hall
        let k₀ : ℕ := Nat.find hall
        have hlt_k₀ : (1 / 2 : ℝ) ^ (k₀ + 1) ≤ ϱseq a b := by
          by_contra hlt; push Not at hlt
          exact not_lt_of_ge (Nat.find_spec hall) (hseq_imp k₀ a b hlt)
        have hσ_ge : M * (1 / 2 : ℝ) ^ k₀ ≤ σ a b := by
          have heq : (2 * M) * (1 / 2 : ℝ) ^ (k₀ + 1) = M * (1 / 2 : ℝ) ^ k₀ := by
            rw [pow_succ]; ring
          exact heq ▸ mul_le_mul_of_nonneg_left hlt_k₀ (by positivity)
        by_cases hk0 : k₀ = 0
        · simp only [hk0, pow_zero, mul_one] at hσ_ge; exact (hbd a b).trans hσ_ge
        · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk0
          have hm : dk m a b < 1 :=
            not_le.mp (Nat.find_min hall ((Nat.lt_succ_self m).trans_eq hm_eq.symm))
          rw [hm_eq] at hσ_ge; exact ((hdk_imp m a b hm).le).trans hσ_ge
    obtain ⟨ϱX, hϱX_ps, hϱX_cont, _, hϱX_eq⟩ := exists_pseudometric_extension_of_le hY hϱ hσ_ps
      (isContinuousPremetric_const_mul hseq_cont (2 * M)) hdom
    refine ⟨fun x₁ x₂ ↦ min M (ϱX x₁ x₂), isPseudometric_min_const hϱX_ps hM.le,
      isContinuousPremetric_min_const hϱX_cont M, fun _ _ ↦ min_le_left _ _, fun a b ↦ ?_⟩
    dsimp only; rw [hϱX_eq a b, min_eq_right (hbd a b)]

private lemma continuous_of_le_pseudometric_add {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    {d : X → X → ℝ} (hd_self : ∀ x, d x x = 0) (hd_rc : ∀ x₀, Continuous (fun x ↦ d x₀ x))
    {g : X → ℝ} (hg : Continuous g)
    (hlip : ∀ x₁ x₂, |f x₁ - f x₂| ≤ d x₁ x₂ + |g x₁ - g x₂|) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  have hd0 : Tendsto (fun x ↦ d x₀ x) (𝓝 x₀) (𝓝 0) := by
    simpa [hd_self x₀] using ((hd_rc x₀).continuousAt (x := x₀)).tendsto
  have hg0 : Tendsto (fun x ↦ |g x₀ - g x|) (𝓝 x₀) (𝓝 0) := by
    simpa using (((continuous_const (y := g x₀)).sub hg).abs.continuousAt (x := x₀)).tendsto
  rw [Metric.continuousAt_iff']; intro ε hε
  filter_upwards [(hd0.add hg0) (by simpa using Iio_mem_nhds hε)] with x hx
  rw [Real.dist_eq, abs_sub_comm]; exact (hlip x₀ x).trans_lt hx

/-- Continuous extension of nonnegative real-valued functions under equality of restricted and
subspace fine uniformities. -/
theorem exists_continuous_nonneg_extension_of_comap_eq {X : Type u} [TopologicalSpace X]
    {Y : Set X} (hcomap : (fineUniformSpace X).comap (Subtype.val : Y → X) = fineUniformSpace Y)
    {r : Y → ℝ} (hr_cont : Continuous r) (hr_nonneg : ∀ y : Y, 0 ≤ r y) :
    ∃ R : X → ℝ, Continuous R ∧ (∀ x : X, 0 ≤ R x) ∧ ∀ y : Y, R y = r y := by
  rcases Y.eq_empty_or_nonempty with rfl | hY
  · exact ⟨fun _ ↦ 0, continuous_const, fun _ ↦ le_rfl, fun y ↦ y.property.elim⟩
  · have : Nonempty Y := hY.to_subtype
    let w : Y → ℝ := fun y ↦ r y / (1 + r y)
    have hw_nn : ∀ y : Y, 0 ≤ w y := fun y ↦ div_nonneg (hr_nonneg y) (by linarith [hr_nonneg y])
    have hw_lt1 : ∀ y : Y, w y < 1 := fun y ↦
      (div_lt_one (by linarith [hr_nonneg y])).mpr (by linarith [hr_nonneg y])
    obtain ⟨Dw, hDw_ps, hDw_cont, _, hDw_eq⟩ :=
      exists_bounded_pseudometric_extension_of_comap_eq hcomap (isPseudometric_abs_sub w)
        (isContinuousPremetric_abs_sub
          (hr_cont.div (continuous_const.add hr_cont) fun y ↦ by linarith [hr_nonneg y]))
        zero_lt_one fun a b ↦
          abs_le.mpr ⟨by linarith [hw_nn a, hw_lt1 b], by linarith [hw_nn b, hw_lt1 a]⟩
    let f : X → ℝ := fun x ↦ ⨅ y : Y, (w y + Dw x y)
    have hf_bdd : ∀ x : X, BddBelow (Set.range fun y : Y ↦ w y + Dw x y) := fun x ↦
      ⟨0, Set.forall_mem_range.mpr fun y ↦ add_nonneg (hw_nn y) (ps_nn hDw_ps x y)⟩
    have hf_cont : Continuous f := continuous_of_le_pseudometric_add (ps_self hDw_ps)
      (hDw_cont.isSeparatelyContinuousPremetric.2) (continuous_const (y := (0 : ℝ)))
      fun x₁ x₂ ↦ by
        have hle : ∀ u v : X, f u - f v ≤ Dw u v := fun u v ↦ by
          suffices h : f u - Dw u v ≤ f v by linarith
          exact le_ciInf fun y ↦ sub_le_iff_le_add.mpr <|
            (ciInf_le (hf_bdd u) y).trans (by linarith [ps_tri hDw_ps u v y])
        simpa using abs_sub_le_iff.mpr ⟨hle x₁ x₂, (hle x₂ x₁).trans_eq (hDw_ps.symm x₂ x₁)⟩
    let W₀ : X → ℝ := fun x ↦ min 1 (f x)
    have hW₀_nn : ∀ x : X, 0 ≤ W₀ x := fun x ↦
      le_min zero_le_one (le_ciInf fun y ↦ add_nonneg (hw_nn y) (ps_nn hDw_ps x y))
    have hW₀_eq : ∀ a : Y, W₀ a = w a := fun a ↦ by
      have hfa : f a = w a := le_antisymm
        ((ciInf_le (hf_bdd a) a).trans_eq (by simp [ps_self hDw_ps]))
        (le_ciInf fun y ↦ by linarith [(le_abs_self (w a - w y)).trans_eq (hDw_eq a y).symm])
      simp only [W₀, hfa, min_eq_right (hw_lt1 a).le]
    obtain ⟨Dr, hDr_ps, hDr_cont, _, hDr_eq⟩ := exists_bounded_pseudometric_extension_of_comap_eq
      hcomap (isPseudometric_min_const (isPseudometric_abs_sub r) zero_le_one)
      (isContinuousPremetric_min_const (isContinuousPremetric_abs_sub hr_cont) 1)
      zero_lt_one (fun _ _ ↦ min_le_left _ _)
    let g : X → ℝ := fun x ↦ ⨅ y : Y, (Dr x y + |W₀ x - w y|)
    have hg_bdd : ∀ x : X, BddBelow (Set.range fun y : Y ↦ Dr x y + |W₀ x - w y|) := fun x ↦
      ⟨0, Set.forall_mem_range.mpr fun y ↦ add_nonneg (ps_nn hDr_ps x y) (abs_nonneg _)⟩
    have hg_cont : Continuous g := continuous_of_le_pseudometric_add (ps_self hDr_ps)
      (hDr_cont.isSeparatelyContinuousPremetric.2) (continuous_const.min hf_cont) fun x₁ x₂ ↦ by
        have hle : ∀ u v : X, g u - g v ≤ Dr u v + |W₀ u - W₀ v| := fun u v ↦ by
          suffices h : g u - (Dr u v + |W₀ u - W₀ v|) ≤ g v by linarith
          exact le_ciInf fun y ↦ sub_le_iff_le_add.mpr <| (ciInf_le (hg_bdd u) y).trans
            (by linarith [ps_tri hDr_ps u v y, abs_sub_le (W₀ u) (W₀ v) (w y)])
        exact abs_sub_le_iff.mpr ⟨hle x₁ x₂,
          (hle x₂ x₁).trans_eq (by rw [hDr_ps.symm x₂ x₁, abs_sub_comm (W₀ x₂) (W₀ x₁)])⟩
    have hg_nn : ∀ x : X, 0 ≤ g x := fun x ↦
      le_ciInf fun y ↦ add_nonneg (ps_nn hDr_ps x y) (abs_nonneg _)
    have hg_zero : ∀ a : Y, g a = 0 := fun a ↦ le_antisymm
      ((ciInf_le (hg_bdd a) a).trans_eq (by simp [ps_self hDr_ps, hW₀_eq a])) (hg_nn a)
    have hg_pos : ∀ x : X, W₀ x = 1 → 0 < g x := fun x hx1 ↦ by
      by_contra hng
      have hgx : g x = 0 := le_antisymm (not_lt.mp hng) (hg_nn x)
      obtain ⟨y₁, hy₁⟩ := (ciInf_lt_iff (hg_bdd x)).mp (by linarith [hgx] : g x < 1 / 4)
      let c : ℝ := 1 - (r y₁ + 1) / (1 + (r y₁ + 1))
      have hc : 0 < c := sub_pos.mpr ((div_lt_one (by linarith [hr_nonneg y₁])).mpr (by linarith))
      obtain ⟨y₂, hy₂⟩ := (ciInf_lt_iff (hg_bdd x)).mp
        (by linarith [hgx, lt_min (by norm_num : (0 : ℝ) < 1 / 4) hc] : g x < min (1 / 4 : ℝ) c)
      have hDr12 : min 1 |r y₁ - r y₂| < 1 / 2 := by
        have htri := ps_tri hDr_ps y₁ x y₂; rw [hDr_ps.symm y₁ x, hDr_eq y₁ y₂] at htri
        linarith [abs_nonneg (W₀ x - w y₁), abs_nonneg (W₀ x - w y₂), min_le_left (1 / 4 : ℝ) c]
      have hr2_lt : r y₂ < r y₁ + 1 := by
        linarith [(abs_lt.mp ((min_lt_iff.mp hDr12).resolve_left (by norm_num))).1]
      have hw2_lt : w y₂ < (r y₁ + 1) / (1 + (r y₁ + 1)) := by
        rw [div_lt_div_iff₀ (by linarith [hr_nonneg y₂]) (by linarith [hr_nonneg y₁])]; nlinarith
      have h1_w2 : c < |W₀ x - w y₂| := by
        rw [hx1, abs_of_pos (sub_pos.mpr (hw_lt1 y₂))]; linarith
      linarith [ps_nn hDr_ps x y₂, min_le_right (1 / 4 : ℝ) c]
    let W : X → ℝ := fun x ↦ W₀ x / (1 + g x)
    have hW_lt1 : ∀ x : X, W x < 1 := fun x ↦ (div_lt_one (by linarith [hg_nn x])).mpr <| by
      rcases (min_le_left (1 : ℝ) (f x)).eq_or_lt with hx1 | _
      · linarith [hg_pos x hx1]
      · linarith [hg_nn x]
    have hW_cont : Continuous W :=
      (continuous_const.min hf_cont).div (continuous_const.add hg_cont) fun x ↦ by
        linarith [hg_nn x]
    refine ⟨fun x ↦ W x / (1 - W x),
      hW_cont.div (continuous_const.sub hW_cont) fun x ↦ (sub_pos.mpr (hW_lt1 x)).ne',
      fun x ↦ div_nonneg (div_nonneg (hW₀_nn x) (by linarith [hg_nn x]))
        (sub_pos.mpr (hW_lt1 x)).le, fun a ↦ ?_⟩
    have hWa : W a = w a := by simp [W, hW₀_eq a, hg_zero a]
    have hpos : 0 < 1 + r a := by linarith [hr_nonneg a]
    simp only [hWa, w]; field_simp [hpos.ne']; ring

private lemma exists_pseudometric_domination_of_comap_eq {X : Type u} [TopologicalSpace X]
    {Y : Set X} (hY : Y.Nonempty)
    (hcomap : (fineUniformSpace X).comap (Subtype.val : Y → X) = fineUniformSpace Y)
    {ϱ : Y → Y → ℝ} (hϱ_ps : QuasiUniformity.IsPseudometric ϱ)
    (hϱ_cont : QuasiUniformity.IsContinuousPremetric ϱ) :
    ∃ σ : X → X → ℝ, QuasiUniformity.IsPseudometric σ ∧
      QuasiUniformity.IsContinuousPremetric σ ∧ ∀ a b : Y, ϱ a b ≤ σ a b := by
  -- Step 1: Extend the base-point radial distance R and each bounded dyadic truncation dm.
  obtain ⟨y₀, hy₀⟩ := hY; let y₀Y : Y := ⟨y₀, hy₀⟩
  obtain ⟨R, hR_cont, _, hR_eq⟩ := exists_continuous_nonneg_extension_of_comap_eq hcomap
    (hϱ_cont.isSeparatelyContinuousPremetric.1 y₀Y) (fun y ↦ ps_nn hϱ_ps y y₀Y)
  have hdm : ∀ m : ℕ, ∃ dm : X → X → ℝ, QuasiUniformity.IsPseudometric dm ∧
      QuasiUniformity.IsContinuousPremetric dm ∧ (∀ x₁ x₂ : X, dm x₁ x₂ ≤ 1) ∧
      ∀ a b : Y, dm a b = min 1 ((1 / 2 : ℝ) ^ m * ϱ a b) := fun m ↦
    exists_bounded_pseudometric_extension_of_comap_eq hcomap
      (isPseudometric_min_const (isPseudometric_const_mul hϱ_ps (by positivity)) zero_le_one)
      (isContinuousPremetric_min_const (isContinuousPremetric_const_mul hϱ_cont _) 1)
      zero_lt_one (fun _ _ ↦ min_le_left _ _)
  classical
  choose dm hdm_ps hdm_cont _ hdm_eq using hdm
  -- Step 2: Construct cutoff pseudometrics δ m vanishing on {R ≤ c m}.
  let c : ℕ → ℝ := fun m ↦ (2 : ℝ) ^ m / 8
  let φ : ℕ → X → ℝ := fun m x ↦ max 0 (min 1 ((R x - c m) / c m))
  have hφ_cont : ∀ m, Continuous (φ m) := fun m ↦
    continuous_const.max (continuous_const.min ((hR_cont.sub continuous_const).div_const _))
  have hφ_nn : ∀ m x, 0 ≤ φ m x := fun _ _ ↦ le_max_left _ _
  have hφ_zero : ∀ m x, R x ≤ c m → φ m x = 0 := fun m x hx ↦ max_eq_left
    (min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (by positivity)))
  have hφ_one : ∀ m x, 2 * c m ≤ R x → φ m x = 1 := fun m x hx ↦ by
    have hge : 1 ≤ (R x - c m) / c m := (one_le_div (by positivity)).mpr (by linarith)
    simp only [φ, min_eq_left hge, max_eq_right zero_le_one]
  let δ : ℕ → X → X → ℝ := fun m x₁ x₂ ↦ min (φ m x₁ + φ m x₂) (dm m x₁ x₂ + |φ m x₁ - φ m x₂|)
  have hδ_ps : ∀ m, QuasiUniformity.IsPseudometric (δ m) :=
    fun m ↦ isPseudometric_cutoff (hdm_ps m) (hφ_nn m)
  have hδ_zero : ∀ m x₁ x₂, R x₁ ≤ c m → R x₂ ≤ c m → δ m x₁ x₂ = 0 := fun m x₁ x₂ h1 h2 ↦
    le_antisymm ((min_le_left _ _).trans_eq (by rw [hφ_zero m x₁ h1, hφ_zero m x₂ h2, add_zero]))
      (ps_nn (hδ_ps m) x₁ x₂)
  have hc_mono : Monotone c := fun _ _ hmn ↦
    div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hmn) (by norm_num)
  have hsumm : ∀ x₁ x₂ : X, Summable (fun n : ℕ ↦ (2 : ℝ) ^ (n + 2) * δ (n + 1) x₁ x₂) :=
    fun x₁ x₂ ↦ by
      obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (max (R x₁) (R x₂) * 8) (by norm_num : (1 : ℝ) < 2)
      refine summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦ ?_
      have hcN : max (R x₁) (R x₂) ≤ c (N + 1) := by
        have : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (N + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ N)
        dsimp only [c]; linarith
      have hcn := hcN.trans (hc_mono (Nat.succ_le_succ (not_lt.mp (Finset.mem_range.not.mp hn))))
      rw [hδ_zero (n + 1) x₁ x₂ ((le_max_left _ _).trans hcn) ((le_max_right _ _).trans hcn),
        mul_zero]
  -- Step 3: Form the locally finite sum σ and prove it is a continuous pseudometric.
  let σ : X → X → ℝ := fun x₁ x₂ ↦ 2 * dm 0 x₁ x₂ + ∑' n : ℕ, (2 : ℝ) ^ (n + 2) * δ (n + 1) x₁ x₂
  have hσ_ps : QuasiUniformity.IsPseudometric σ := isPseudometric_mk
    (fun x₁ x₂ ↦ add_nonneg (mul_nonneg zero_le_two (ps_nn (hdm_ps 0) x₁ x₂))
      (tsum_nonneg fun n ↦ mul_nonneg (by positivity) (ps_nn (hδ_ps (n + 1)) x₁ x₂)))
    (fun x ↦ by simp [σ, ps_self (hdm_ps 0) x, ps_self (hδ_ps _) x])
    (fun x₁ x₂ ↦ by
      simp only [σ, (hdm_ps 0).symm x₁ x₂]; congr 2; ext n; rw [(hδ_ps (n + 1)).symm x₁ x₂])
    fun x₁ x₂ x₃ ↦ by
      have htri_sum := ((hsumm x₁ x₃).tsum_le_tsum (fun n ↦ by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left
          (ps_tri (hδ_ps (n + 1)) x₁ x₂ x₃) (by positivity))
        ((hsumm x₁ x₂).add (hsumm x₂ x₃))).trans_eq ((hsumm x₁ x₂).tsum_add (hsumm x₂ x₃))
      linarith [ps_tri (hdm_ps 0) x₁ x₂ x₃]
  have hσ_cont : QuasiUniformity.IsContinuousPremetric σ := by
    rw [QuasiUniformity.isContinuousPremetric_iff, continuous_iff_continuousAt]; rintro ⟨x₁, x₂⟩
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((max (R x₁) (R x₂) + 1) * 8)
      (by norm_num : (1 : ℝ) < 2)
    let U : Set (X × X) := {p : X × X | R p.1 < c (N + 1) ∧ R p.2 < c (N + 1)}
    have hU_mem : (x₁, x₂) ∈ U := by
      have : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (N + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ N)
      dsimp only [U, c]
      constructor <;> linarith [le_max_left (R x₁) (R x₂), le_max_right (R x₁) (R x₂)]
    have heq_on : ∀ p ∈ U, σ p.1 p.2 = 2 * dm 0 p.1 p.2 +
        ∑ n ∈ Finset.range N, (2 : ℝ) ^ (n + 2) * δ (n + 1) p.1 p.2 := fun p hp ↦ by
      dsimp only [σ]; rw [tsum_eq_sum (s := Finset.range N)]
      intro n hn; have hcn := hc_mono (Nat.succ_le_succ (not_lt.mp (Finset.mem_range.not.mp hn)))
      rw [hδ_zero (n + 1) p.1 p.2 (hp.1.le.trans hcn) (hp.2.le.trans hcn), mul_zero]
    have hfin : Continuous fun p : X × X ↦ 2 * dm 0 p.1 p.2 +
        ∑ n ∈ Finset.range N, (2 : ℝ) ^ (n + 2) * δ (n + 1) p.1 p.2 :=
      (continuous_const.mul (QuasiUniformity.isContinuousPremetric_iff.mp (hdm_cont 0))).add
        (continuous_finsetSum _ fun n _ ↦ continuous_const.mul
          (QuasiUniformity.isContinuousPremetric_iff.mp
            (isContinuousPremetric_cutoff (hdm_cont _) (hφ_cont _))))
    exact hfin.continuousAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (((isOpen_Iio.preimage (hR_cont.comp continuous_fst)).inter
        (isOpen_Iio.preimage (hR_cont.comp continuous_snd))).mem_nhds hU_mem) heq_on)
  -- Step 4: Verify σ dominates ϱ on Y × Y.
  refine ⟨σ, hσ_ps, hσ_cont, fun a b ↦ ?_⟩
  by_cases hle2 : ϱ a b ≤ 2
  · have htsum_nn : 0 ≤ ∑' n : ℕ, (2 : ℝ) ^ (n + 2) * δ (n + 1) a b :=
      tsum_nonneg fun n ↦ mul_nonneg (by positivity) (ps_nn (hδ_ps (n + 1)) a b)
    have hdm0 : ϱ a b ≤ 2 * dm 0 a b := by
      rw [hdm_eq 0 a b]; simp only [pow_zero, one_div, one_mul]
      rcases le_total 1 (ϱ a b) with h1 | h1
      · rw [min_eq_left h1]; linarith
      · rw [min_eq_right h1]; linarith [ps_nn hϱ_ps a b]
    linarith
  · push Not at hle2
    have hex_pow : ∃ k : ℕ, ϱ a b ≤ (2 : ℝ) ^ (k + 2) :=
      let ⟨k, hk⟩ := pow_unbounded_of_one_lt (ϱ a b) (by norm_num : (1 : ℝ) < 2)
      ⟨k, hk.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩
    let n : ℕ := Nat.find hex_pow
    have hn_lower : (2 : ℝ) ^ (n + 1) < ϱ a b := by
      by_cases hn0 : n = 0
      · rw [hn0]; simpa using hle2
      · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hn0
        rw [hm_eq]
        exact not_le.mp (Nat.find_min hex_pow ((Nat.lt_succ_self m).trans_eq hm_eq.symm))
    have hdm_ge : 1 ≤ dm (n + 1) a b := by
      rw [hdm_eq (n + 1) a b]; refine le_min le_rfl ?_
      calc (1 : ℝ) = (1 / 2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) := by rw [← mul_pow]; norm_num
        _ ≤ (1 / 2 : ℝ) ^ (n + 1) * ϱ a b := mul_le_mul_of_nonneg_left hn_lower.le (by positivity)
    have hR_max : 2 * c (n + 1) ≤ max (R a) (R b) := by
      have htri : ϱ a b ≤ R a + R b := by
        rw [hR_eq a, hR_eq b]
        exact (ps_tri hϱ_ps a y₀Y b).trans_eq (by rw [hϱ_ps.symm y₀Y b])
      have hpow_c : 2 * c (n + 1) ≤ (2 : ℝ) ^ n := by
        dsimp only [c]; rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
      have hhalf : (2 : ℝ) ^ n < max (R a) (R b) := by
        have : 2 * (2 : ℝ) ^ n = (2 : ℝ) ^ (n + 1) := by rw [pow_succ, mul_comm]
        linarith [le_max_left (R a) (R b), le_max_right (R a) (R b)]
      exact hpow_c.trans hhalf.le
    have hφ_ge : 1 ≤ φ (n + 1) a + φ (n + 1) b := by
      rcases le_max_iff.mp hR_max with ha | hb
      · linarith [hφ_one (n + 1) a ha, hφ_nn (n + 1) b]
      · linarith [hφ_one (n + 1) b hb, hφ_nn (n + 1) a]
    have hδ_ge : 1 ≤ δ (n + 1) a b :=
      le_min hφ_ge (by linarith [abs_nonneg (φ (n + 1) a - φ (n + 1) b)])
    have htsum_ge : (2 : ℝ) ^ (n + 2) * δ (n + 1) a b ≤
        ∑' k : ℕ, (2 : ℝ) ^ (k + 2) * δ (k + 1) a b :=
      (hsumm a b).le_tsum n fun k _ ↦ mul_nonneg (by positivity) (ps_nn (hδ_ps (k + 1)) a b)
    exact (Nat.find_spec hex_pow).trans ((le_mul_of_one_le_right (by positivity) hδ_ge).trans
      (htsum_ge.trans (by linarith [mul_nonneg zero_le_two (ps_nn (hdm_ps 0) a b)])))

/-- Shapiro's theorem (1966): a subset $Y \subseteq X$ is $P$-embedded in $X$ iff the restriction of
`fineUniformSpace X` to $Y$ coincides with `fineUniformSpace Y`. -/
theorem isPEmbedded_iff_comap_fineUniformSpace_eq {X : Type u} [TopologicalSpace X] (Y : Set X) :
    IsPEmbedded Y ↔ (fineUniformSpace X).comap (Subtype.val : Y → X) = fineUniformSpace Y := by
  constructor
  · intro hY; refine le_antisymm ?_ ?_
    · rw [UniformSpace.le_def]; intro U hU
      obtain ⟨ϱ, hϱ_ps, hϱ_cont, hsub⟩ :=
        mem_uniformity_fineUniformSpace_iff_exists_continuous_pseudometric.mp hU
      obtain ⟨ϱX, hϱX_ps, hϱX_cont, hϱX_eq⟩ := hY ϱ hϱ_ps hϱ_cont
      rw [uniformity_comap, Filter.mem_comap]
      refine ⟨{q : X × X | ϱX q.1 q.2 < 1},
        mem_uniformity_fineUniformSpace_iff_exists_continuous_pseudometric.mpr
          ⟨ϱX, hϱX_ps, hϱX_cont, Subset.rfl⟩,
        fun ⟨a, b⟩ hab ↦ hsub (by simpa [Set.mem_ofPred_eq, hϱX_eq a b] using hab)⟩
    · rw [← @uniformContinuous_iff_le_comap Y X (fineUniformSpace Y) (fineUniformSpace X)
          Subtype.val,
        @uniformContinuous_fineUniformSpace_iff_continuous Y X _ (fineUniformSpace X) Subtype.val]
      exact continuous_iff_le_induced.mpr (induced_mono (le_toTopologicalSpace_fineUniformSpace X))
  · intro hcomap; rw [isPEmbedded_iff]; intro ϱ hϱ_ps hϱ_cont
    rcases Y.eq_empty_or_nonempty with rfl | hY
    · exact ⟨fun _ _ ↦ 0, isPseudometric_zero, isContinuousPremetric_zero, fun a ↦ a.property.elim⟩
    · obtain ⟨σ, hσ_ps, hσ_cont, hdom⟩ :=
        exists_pseudometric_domination_of_comap_eq hY hcomap hϱ_ps hϱ_cont
      obtain ⟨ϱX, hϱX_ps, hϱX_cont, _, hϱX_eq⟩ :=
        exists_pseudometric_extension_of_le hY hϱ_ps hσ_ps hσ_cont hdom
      exact ⟨ϱX, hϱX_ps, hϱX_cont, hϱX_eq⟩

end PEmbedded

/-! ### 3. Dieudonné Completeness, Permanence, and Concrete Witnesses -/

section DieudonneComplete

/-- A topological space $(X, \tau)$ is *Dieudonné complete* if it admits a complete uniform
structure compatible with $\tau$. -/
@[mk_iff]
class IsDieudonneComplete (X : Type u) [t : TopologicalSpace X] : Prop where
  /-- There exists a complete uniform space structure on $X$ whose induced topology is $\tau$. -/
  exists_complete_uniformSpace :
    ∃ u : UniformSpace X, u.toTopologicalSpace = t ∧ @CompleteSpace X u

/-- Every Dieudonné complete space is completely regular. -/
theorem IsDieudonneComplete.completelyRegularSpace {X : Type u} [TopologicalSpace X]
    [IsDieudonneComplete X] : CompletelyRegularSpace X := by
  obtain ⟨u, hu, _⟩ := IsDieudonneComplete.exists_complete_uniformSpace (X := X)
  exact CompletelyRegularSpace.of_exists_uniformSpace ⟨u, hu⟩

/-- A topological space $X$ is Dieudonné complete iff $X$ is completely regular and
`fineUniformSpace X` is complete. -/
theorem isDieudonneComplete_iff_fineUniformSpace (X : Type u) [t : TopologicalSpace X] :
    IsDieudonneComplete X ↔
      CompletelyRegularSpace X ∧ @CompleteSpace X (fineUniformSpace X) := by
  refine ⟨fun h ↦ ⟨h.completelyRegularSpace, ?_⟩, fun ⟨_, hcomp⟩ ↦
    ⟨⟨fineUniformSpace X, fineUniformSpace_toTopologicalSpace_eq X, hcomp⟩⟩⟩
  have : CompletelyRegularSpace X := h.completelyRegularSpace
  obtain ⟨u, hu, hcomp_u⟩ := h.exists_complete_uniformSpace
  refine @CompleteSpace.mk X (fineUniformSpace X) fun {f} hf ↦ ?_
  obtain ⟨x, hx⟩ := @CompleteSpace.complete X u hcomp_u f
    ⟨hf.1, hf.2.trans (fineUniformSpace_le_of_eq u hu)⟩
  have hnhds : @nhds X (fineUniformSpace X).toTopologicalSpace x =
      @nhds X u.toTopologicalSpace x := by rw [fineUniformSpace_toTopologicalSpace_eq X, hu]
  exact ⟨x, hx.trans_eq hnhds.symm⟩

/-- On a completely regular space $X$, Dieudonné completeness is equivalent to completeness of
`fineUniformSpace X`. -/
theorem isDieudonneComplete_iff_completeSpace_fineUniformSpace (X : Type u) [TopologicalSpace X]
    [CompletelyRegularSpace X] :
    IsDieudonneComplete X ↔ @CompleteSpace X (fineUniformSpace X) :=
  (isDieudonneComplete_iff_fineUniformSpace X).trans (and_iff_right inferInstance)

/-- Every complete uniform space is Dieudonné complete with respect to its induced topology. -/
theorem IsDieudonneComplete.of_completeSpace {X : Type u} [u : UniformSpace X] [CompleteSpace X] :
    IsDieudonneComplete X := ⟨⟨u, rfl, inferInstance⟩⟩

/-- Every compact $R_1$ (in particular compact Hausdorff, compact regular, or compact completely
regular) space is Dieudonné complete. -/
theorem IsDieudonneComplete.of_compactSpace {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [R1Space X] : IsDieudonneComplete X :=
  let u : UniformSpace X := uniformSpaceOfCompactR1
  ⟨⟨u, rfl, @complete_of_compact X u _⟩⟩

/-- Dieudonné completeness is inherited by closed subspaces (more generally, along closed
embeddings). -/
theorem IsDieudonneComplete.of_isClosedEmbedding {X : Type u} {Y : Type v}
    [tX : TopologicalSpace X] [tY : TopologicalSpace Y] [IsDieudonneComplete Y]
    {f : X → Y} (hf : Topology.IsClosedEmbedding f) : IsDieudonneComplete X := by
  obtain ⟨uY, huY, hcompY⟩ := IsDieudonneComplete.exists_complete_uniformSpace (X := Y)
  let uX : UniformSpace X := uY.comap f
  have hcompX : @CompleteSpace X uX := by
    rw [@completeSpace_iff_isComplete_range X Y uX uY f ⟨rfl⟩]
    exact @IsClosed.isComplete Y uY hcompY (Set.range f) (huY ▸ hf.isClosed_range)
  exact ⟨⟨uX, by rw [UniformSpace.toTopologicalSpace_comap, huY, hf.isInducing.eq_induced],
    hcompX⟩⟩

/-- Arbitrary products of Dieudonné complete spaces are Dieudonné complete. -/
instance instIsDieudonneCompletePi {ι : Type*} {X : ι → Type u}
    [t : ∀ i, TopologicalSpace (X i)] [hd : ∀ i, IsDieudonneComplete (X i)] :
    IsDieudonneComplete (∀ i, X i) := by
  have hex : ∀ i : ι, ∃ u : UniformSpace (X i),
      u.toTopologicalSpace = t i ∧ @CompleteSpace (X i) u :=
    fun i ↦ (hd i).exists_complete_uniformSpace
  choose u hu hcomp using hex
  refine ⟨⟨@Pi.uniformSpace ι X u, ?_, @Pi.complete ι X u hcomp⟩⟩
  change @Pi.topologicalSpace ι X (fun i ↦ (u i).toTopologicalSpace) = Pi.topologicalSpace
  rw [funext hu]

/-- Binary products of Dieudonné complete spaces are Dieudonné complete. -/
instance instIsDieudonneCompleteProd {X : Type u} {Y : Type v} [tX : TopologicalSpace X]
    [tY : TopologicalSpace Y] [IsDieudonneComplete X] [IsDieudonneComplete Y] :
    IsDieudonneComplete (X × Y) := by
  obtain ⟨uX, huX, hcX⟩ := IsDieudonneComplete.exists_complete_uniformSpace (X := X)
  obtain ⟨uY, huY, hcY⟩ := IsDieudonneComplete.exists_complete_uniformSpace (X := Y)
  exact ⟨⟨@instUniformSpaceProd X Y uX uY, by rw [toTopologicalSpace_prod, huX, huY],
    @CompleteSpace.prod X Y uX uY hcX hcY⟩⟩

/-- Dieudonné completeness is invariant under homeomorphisms. -/
theorem _root_.Homeomorph.isDieudonneComplete_iff {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    IsDieudonneComplete X ↔ IsDieudonneComplete Y :=
  ⟨fun _ ↦ IsDieudonneComplete.of_isClosedEmbedding e.symm.isClosedEmbedding,
    fun _ ↦ IsDieudonneComplete.of_isClosedEmbedding e.isClosedEmbedding⟩

/-- A topological disjoint union $X \oplus Y$ is Dieudonné complete iff both $X$ and $Y$ are
Dieudonné complete. -/
theorem isDieudonneComplete_sum_iff {X : Type u} {Y : Type v} [tX : TopologicalSpace X]
    [tY : TopologicalSpace Y] :
    IsDieudonneComplete (X ⊕ Y) ↔ IsDieudonneComplete X ∧ IsDieudonneComplete Y := by
  refine ⟨fun hsum ↦ ⟨@IsDieudonneComplete.of_isClosedEmbedding X (X ⊕ Y) tX _ hsum Sum.inl
      Topology.IsClosedEmbedding.inl,
    @IsDieudonneComplete.of_isClosedEmbedding Y (X ⊕ Y) tY _ hsum Sum.inr
      Topology.IsClosedEmbedding.inr⟩, fun ⟨hX, hY⟩ ↦ ?_⟩
  obtain ⟨uX, huX, hcX⟩ := @IsDieudonneComplete.exists_complete_uniformSpace X tX hX
  obtain ⟨uY, huY, hcY⟩ := @IsDieudonneComplete.exists_complete_uniformSpace Y tY hY
  refine ⟨⟨@Sum.instUniformSpace X Y uX uY, ?_, @CompleteSpace.sum X Y uX uY hcX hcY⟩⟩
  change @instTopologicalSpaceSum X Y uX.toTopologicalSpace uY.toTopologicalSpace =
    @instTopologicalSpaceSum X Y tX tY
  rw [huX, huY]

end DieudonneComplete

/-! ### 4. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness: $\mathbb{R}$ with its Euclidean topology is Dieudonné
complete. -/
theorem isDieudonneComplete_real : IsDieudonneComplete ℝ := IsDieudonneComplete.of_completeSpace

/-- Positive `[Nontrivial]` witness: $\mathbb{R}^{\mathbb{N}}$ with the product topology is
Dieudonné complete. -/
theorem isDieudonneComplete_nat_arrow_real : IsDieudonneComplete (ℕ → ℝ) :=
  @instIsDieudonneCompletePi ℕ (fun _ ↦ ℝ) _ fun _ ↦ isDieudonneComplete_real

/-- Positive `[Nontrivial]` witness: `Bool` equipped with the indiscrete topology `⊤` is
Dieudonné complete (witnessed by `(⊤ : UniformSpace Bool)`). -/
theorem isDieudonneComplete_indiscrete_bool : @IsDieudonneComplete Bool ⊤ :=
  @IsDieudonneComplete.mk Bool ⊤ ⟨(⊤ : UniformSpace Bool), rfl,
    @CompleteSpace.mk Bool (⊤ : UniformSpace Bool)
      fun {_} _ ↦ ⟨true, by rw [nhds_top]; exact le_top⟩⟩

private lemma isOpen_sierpinskiBool_imp {s : Set Bool}
    (hs : @IsOpen Bool (TopologicalSpace.generateFrom {{true}}) s) : false ∈ s → true ∈ s := by
  induction hs with
  | basic u hu =>
    rw [Set.mem_singleton_iff.mp hu]; intro hf; exact False.elim (Bool.false_ne_true hf)
  | univ => intro _; exact Set.mem_univ true
  | inter _ _ _ _ ih1 ih2 => intro ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | sUnion S _ ih => rintro ⟨u, huS, hfu⟩; exact ⟨u, huS, ih u huS hfu⟩

/-- Negative `[Nontrivial]` witness: `Bool` equipped with the Sierpiński topology
`TopologicalSpace.generateFrom {{true}}` is not completely regular and hence not Dieudonné
complete. -/
theorem not_isDieudonneComplete_sierpinskiBool :
    ¬ @IsDieudonneComplete Bool (TopologicalSpace.generateFrom {{true}}) := by
  let τ : TopologicalSpace Bool := TopologicalSpace.generateFrom {{true}}
  intro h
  have hcr : @CompletelyRegularSpace Bool τ :=
    @IsDieudonneComplete.completelyRegularSpace Bool τ h
  have hclosed : @IsClosed Bool τ ({false} : Set Bool) := by
    rw [← @isOpen_compl_iff Bool {false} τ,
      show ({false} : Set Bool)ᶜ = {true} by ext b; cases b <;> simp]
    exact TopologicalSpace.isOpen_generateFrom_of_mem (Set.mem_singleton _)
  obtain ⟨f, hf_cont, hf_true, hf_false⟩ :=
    @CompletelyRegularSpace.completely_regular Bool τ hcr true {false} hclosed (by simp)
  have hpre : @IsOpen Bool τ (f ⁻¹' Set.Ioi (⟨1 / 2, by norm_num⟩ : unitInterval)) :=
    isOpen_Ioi.preimage hf_cont
  have htrue_mem := isOpen_sierpinskiBool_imp hpre (by
    have h1 : f false = 1 := hf_false rfl
    simp only [Set.mem_preimage, Set.mem_Ioi, h1]; exact show (1 / 2 : ℝ) < 1 by norm_num)
  simp only [Set.mem_preimage, Set.mem_Ioi, hf_true] at htrue_mem
  exact not_lt_of_ge (by norm_num : (0 : ℝ) ≤ 1 / 2) htrue_mem

/-- Negative `[Nontrivial]` witness: the open unit interval $(0, 1) \subset \mathbb{R}$ is not
$P$-embedded in $\mathbb{R}$, as witnessed by the continuous pseudometric
$(a, b) \mapsto |a^{-1} - b^{-1}|$. -/
theorem not_isPEmbedded_Ioo_zero_one : ¬ IsPEmbedded (Set.Ioo (0 : ℝ) 1) := by
  intro hP
  let Y : Set ℝ := Set.Ioo (0 : ℝ) 1
  let invY : Y → ℝ := fun a ↦ (a : ℝ)⁻¹
  let ϱ : Y → Y → ℝ := fun a b ↦ |invY a - invY b|
  obtain ⟨ϱX, hϱX_ps, hϱX_cont, hϱX_eq⟩ := hP ϱ (isPseudometric_abs_sub invY)
    (isContinuousPremetric_abs_sub (continuous_subtypeVal.inv₀ fun a ↦ ne_of_gt a.property.1))
  let b₀ : Y := ⟨1 / 2, by norm_num, by norm_num⟩
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp
    (hϱX_cont.isSeparatelyContinuousPremetric.1 b₀).continuousAt 1 zero_lt_one
  let C : ℝ := ϱX 0 b₀ + 3
  have hC_pos : 0 < C := by linarith [ps_nn hϱX_ps 0 b₀]
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (lt_min zero_lt_one hδ) (one_div_pos.mpr hC_pos))
  have hx₀_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  let a : Y :=
    ⟨1 / ((n : ℝ) + 1), hx₀_pos, hn.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hclose := hδ_ball (show dist (a : ℝ) 0 < δ by
    change dist (1 / ((n : ℝ) + 1)) 0 < δ; rw [Real.dist_0_eq_abs, abs_of_pos hx₀_pos]
    exact hn.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  rw [Real.dist_eq, abs_lt] at hclose
  have hinv_gt : C < (a : ℝ)⁻¹ :=
    (lt_inv_comm₀ hx₀_pos hC_pos).mp (by simpa [a, one_div] using hn.trans_le (min_le_right _ _))
  have hge : (a : ℝ)⁻¹ - 2 ≤ ϱX a b₀ := by
    rw [hϱX_eq a b₀]; simp only [ϱ, invY, b₀]; norm_num; linarith [le_abs_self ((a : ℝ)⁻¹ - 2)]
  linarith

end Witnesses

end TopologicalSpace
