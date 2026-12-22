module

public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Analysis.LocallyConvex.OpenMapping.DeWilde
public import PaperLib.Analysis.LocallyConvex.OpenMapping.Webbed
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.RCLike.Lemmas
import TauCeti.Analysis.Convex.Topology
import TauCeti.Analysis.LocallyConvex.WithSeminorms

/-!
# Strict De Wilde Webs, Permanence, and W. Robertson's Localization Theorem

This module defines strict absolutely convex De Wilde webs (`LocallyConvex.StrictWeb`) and
strictly webbed topological vector spaces (`LocallyConvex.StrictlyWebbedSpace`), establishes
permanence under complete countably seminormed (Fréchet and Banach) spaces, closed subspaces,
continuous linear surjections, and countable unions of continuous linear images, proves topological
compatibility of strict strands, and proves W. Robertson's localization theorem for linear maps
with closed graph from first-countable Baire spaces into strictly webbed spaces.

## Main declarations

- `LocallyConvex.StrictWeb`, `LocallyConvex.StrictWeb.strand`,
  `LocallyConvex.StrictWeb.strand_apply`, `LocallyConvex.StrictWeb.strand_succ_subset`,
  `LocallyConvex.StrictlyWebbedSpace`, `LocallyConvex.strictlyWebbedSpace_iff`,
  `LocallyConvex.StrictlyWebbedSpace.webbedSpace`: strict completing webs and strictly webbed
  spaces.
- `LocallyConvex.StrictWeb.ofCountableSeminorms`,
  `LocallyConvex.StrictWeb.ofCountableSeminorms_sets`,
  `LocallyConvex.StrictlyWebbedSpace.of_complete_firstCountable_polynormable`,
  `LocallyConvex.StrictlyWebbedSpace.of_isFrechetSpace`,
  `LocallyConvex.StrictlyWebbedSpace.of_normed_complete`: strict webs on Fréchet and Banach spaces.
- `LocallyConvex.StrictWeb.comapSubmodule`, `LocallyConvex.StrictWeb.comapSubmodule_sets`,
  `LocallyConvex.StrictlyWebbedSpace.submodule_of_isClosed`,
  `LocallyConvex.StrictWeb.mapSurjective`, `LocallyConvex.StrictWeb.mapSurjective_sets`,
  `LocallyConvex.StrictlyWebbedSpace.of_continuous_surjective`,
  `LocallyConvex.StrictWeb.ofCountableUnion`, `LocallyConvex.StrictWeb.ofCountableUnion_sets`,
  `LocallyConvex.StrictlyWebbedSpace.of_iUnion_range_eq_univ`: permanence of strict webs.
- `LocallyConvex.StrictWeb.exists_smul_strand_subset_nhds`,
  `LocallyConvex.StrictWeb.exists_strand_preimage_mem_nhds`,
  `LocallyConvex.StrictWeb.exists_strand_image_subset_smul`: topological compatibility and
  W. Robertson's localization theorem.
- `LocallyConvex.strictlyWebbedSpace_euclideanSpace_fin_two`,
  `LocallyConvex.not_strictlyWebbedSpace_finestLocallyConvex_lp_two`: nontrivial positive and
  negative witnesses.

## References

* Thomas E. Gilsdorf, *Inductive limits of quasi locally Baire spaces*, arXiv:2105.06358 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Function Set Topology
open scoped ComplexOrder Pointwise

namespace LocallyConvex

section InternalHelpers

private lemma closure_mem_nhds_zero_of_absConvex_not_isMeagre
    {𝕜 F : Type*} [RCLike 𝕜] [AddCommGroup F] [Module 𝕜 F] [Module ℝ F]
    [IsScalarTower ℝ 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul 𝕜 F] {A : Set F}
    (hA_abs : AbsConvex 𝕜 A) (hA_nm : ¬ IsMeagre A) :
    closure A ∈ 𝓝 (0 : F) := by
  have : ContinuousSMul ℝ F := IsScalarTower.continuousSMul 𝕜
  have hne : (interior (closure A)).Nonempty := ne_empty_iff_nonempty.mp fun h ↦
    hA_nm (isMeagre_iff_countable_union_isNowhereDense.mpr
      ⟨{A}, by simp [IsNowhereDense, h], countable_singleton A, by simp⟩)
  exact mem_interior_iff_mem_nhds.mp
    (((hA_abs.2.lift ℝ).closure.zero_mem_interior_iff_interior_nonempty
      fun _ hx ↦ by simpa using hA_abs.1.closure.smul_mem (a := (-1 : 𝕜)) (by simp) hx).mpr hne)

private lemma exists_nonmeagre_strand
    {𝕜 F E : Type*} [SeminormedRing 𝕜] [PartialOrder 𝕜]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [BaireSpace F]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    (W : CompletingWeb 𝕜 E) (T : F →ₗ[𝕜] E) :
    ∃ s : ℕ → ℕ, ∀ k : ℕ, ¬ IsMeagre (T ⁻¹' W.strand s k) := by
  classical
  have h0_ex : ∃ n₀ : ℕ, ¬ IsMeagre (T ⁻¹' W.sets 0 (fun _ ↦ n₀)) := by
    by_contra! hall
    have : Nonempty F := ⟨0⟩
    refine not_isMeagre_of_isOpen (isOpen_univ (X := F)) univ_nonempty ?_
    have hcov : (⋃ n₀ : ℕ, T ⁻¹' W.sets 0 (fun _ ↦ n₀)) = univ := by
      rw [← preimage_iUnion, W.iUnion_zero, preimage_univ]
    exact hcov ▸ isMeagre_iUnion hall
  have hstep : ∀ (k : ℕ) (t : Fin (k + 1) → ℕ), ¬ IsMeagre (T ⁻¹' W.sets k t) →
      ∃ n : ℕ, ¬ IsMeagre (T ⁻¹' W.sets (k + 1) (Fin.snoc t n)) := fun k t hnm ↦ by
    by_contra! hall
    rw [← W.iUnion_succ, preimage_iUnion] at hnm
    exact hnm (isMeagre_iUnion hall)
  let build : ∀ k : ℕ, {t : Fin (k + 1) → ℕ // ¬ IsMeagre (T ⁻¹' W.sets k t)} :=
    Nat.rec ⟨fun _ ↦ h0_ex.choose, h0_ex.choose_spec⟩ fun k prev ↦
      ⟨Fin.snoc prev.val (hstep k prev.val prev.property).choose,
          (hstep k prev.val prev.property).choose_spec⟩
  let s : ℕ → ℕ := fun k ↦ (build k).val (Fin.last k)
  have hbuild_eq : ∀ (k : ℕ) (i : Fin (k + 1)), (build k).val i = s i := fun k ↦ by
    induction k with
    | zero => intro i; fin_cases i; rfl
    | succ k ih =>
      refine Fin.lastCases rfl fun j ↦ ?_
      change Fin.snoc (α := fun _ ↦ ℕ) (build k).val _ j.castSucc = s j
      rw [Fin.snoc_castSucc, ih j]
  refine ⟨s, fun k ↦ ?_⟩
  have hfun : (fun i : Fin (k + 1) ↦ s i) = (build k).val := funext fun i ↦ (hbuild_eq k i).symm
  rw [W.strand_apply, hfun]; exact (build k).property

private lemma absConvex_linear_preimage {𝕜 E F : Type*} [SeminormedRing 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    {s : Set F} (hs : AbsConvex 𝕜 s) (f : E →ₗ[𝕜] F) : AbsConvex 𝕜 (f ⁻¹' s) :=
  ⟨hs.1.mulActionHom_preimage f.toMulActionHom, hs.2.linear_preimage f⟩

private lemma sum_half_pow_succ_le_one (N : ℕ) :
    ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ (j + 1) ≤ 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hgeom : ∑ j ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ (j + 1) =
        1 - (1 / 2 : ℝ) ^ (N + 1) := by
      clear ih
      induction N with
      | zero => norm_num
      | succ k ihk =>
        rw [Finset.sum_range_succ, ihk, pow_succ]
        ring
    rw [hgeom]
    have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (N + 1) := by positivity
    linarith

end InternalHelpers

section Definitions

/-- A *strict absolutely convex De Wilde web* on a topological module $E$ over $\mathbb{K}$ is an
absolutely convex completing web such that along every strand $W_k(s) = C_{s(0), \dots, s(k)}$
there exist positive weights $\lambda_k > 0$ for which every series $\sum_{j=0}^\infty \alpha_{m+j}
y_{m+j}$ with $y_k \in W_k(s)$ and $\|\alpha_k\| \le \lambda_k$ converges in $E$ to a limit
belonging to $W_m(s)$ for every $m \in \mathbb{N}$. -/
structure StrictWeb (𝕜 E : Type*) [SeminormedRing 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] extends CompletingWeb 𝕜 E where
  /-- Strict tail-sum membership along every strand with positive scaling weights `lam k > 0`. -/
  exists_pos_strict_summable : ∀ s : ℕ → ℕ, ∃ lam : ℕ → ℝ, (∀ k, 0 < lam k) ∧
    ∀ (y : ℕ → E) (α : ℕ → 𝕜),
      (∀ k, y k ∈ sets k (fun i ↦ s i)) → (∀ k, ‖α k‖ ≤ lam k) →
        ∀ m : ℕ, ∃ v ∈ sets m (fun i ↦ s i),
          HasSum (fun j : ℕ ↦ α (m + j) • y (m + j)) v

section StrictWebStrand
variable {𝕜 E : Type*} [SeminormedRing 𝕜] [PartialOrder 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- The $k$-th *strand* set $W_k(s) = C_{s(0), \dots, s(k)}$ of a strict web along an index
sequence $s \colon \mathbb{N} \to \mathbb{N}$. -/
def StrictWeb.strand (W : StrictWeb 𝕜 E) (s : ℕ → ℕ) (k : ℕ) : Set E :=
  W.toCompletingWeb.strand s k

/-- Evaluation of the $k$-th strand set `W.strand s k`. -/
@[simp, grind =] theorem StrictWeb.strand_apply (W : StrictWeb 𝕜 E) (s : ℕ → ℕ) (k : ℕ) :
    W.strand s k = W.sets k (fun i ↦ s i) := by
  exact id rfl

/-- Successive sets along any strand of a strict web are nested: $W_{k+1}(s) \subseteq W_k(s)$. -/
theorem StrictWeb.strand_succ_subset (W : StrictWeb 𝕜 E) (s : ℕ → ℕ) (k : ℕ) :
    W.strand s (k + 1) ⊆ W.strand s k :=
  W.toCompletingWeb.strand_succ_subset s k

end StrictWebStrand

/-- A topological module $E$ over $\mathbb{K}$ is *strictly webbed* if it admits a strict
absolutely convex web. -/
class StrictlyWebbedSpace (𝕜 E : Type*) [SeminormedRing 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] : Prop where
  /-- Existence of a strict absolutely convex web on `E`. -/
  nonempty_strictWeb : Nonempty (StrictWeb 𝕜 E)

/-- Characterization of `StrictlyWebbedSpace 𝕜 E` via nonemptiness of `StrictWeb 𝕜 E`. -/
theorem strictlyWebbedSpace_iff (𝕜 E : Type*) [SeminormedRing 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] :
    StrictlyWebbedSpace 𝕜 E ↔ Nonempty (StrictWeb 𝕜 E) :=
  ⟨fun h ↦ h.nonempty_strictWeb, fun h ↦ ⟨h⟩⟩

/-- Every strictly webbed space is webbed. -/
theorem StrictlyWebbedSpace.webbedSpace {𝕜 E : Type*} [SeminormedRing 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [h : StrictlyWebbedSpace 𝕜 E] :
    WebbedSpace 𝕜 E :=
  let ⟨W⟩ := h.nonempty_strictWeb
  ⟨⟨W.toCompletingWeb⟩⟩

end Definitions

section StrictWebPermanence

section CountableSeminorms
variable {𝕜 E : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
  [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E]

/-- Explicit strict web on a complete space whose topology is generated by a countable family of
seminorms. -/
noncomputable def StrictWeb.ofCountableSeminorms
    {p : ℕ → Seminorm 𝕜 E} (hp : WithSeminorms p) : StrictWeb 𝕜 E where
  toCompletingWeb := CompletingWeb.ofCountableSeminorms hp
  exists_pos_strict_summable s := by
    refine ⟨fun k ↦ (1 / 2 : ℝ) ^ (k + 1), fun k ↦ by positivity, fun y α hy hα m ↦ ?_⟩
    have hsum : Summable (fun j : ℕ ↦ α (m + j) • y (m + j)) := by
      refine hp.summable_of_summable_seminorm fun q ↦ ?_
      rw [← summable_nat_add_iff q]
      have hmaj : Summable (fun j : ℕ ↦ ((s q : ℝ) + 1) * (1 / 2 : ℝ) ^ j) :=
        summable_geometric_two.mul_left _
      refine Summable.of_nonneg_of_le (fun j ↦ apply_nonneg (p q) _) (fun j ↦ ?_) hmaj
      have hq_lt : q < m + (j + q) + 1 := by omega
      have hy_mem : p q (y (m + (j + q))) ≤ (s q : ℝ) + 1 := by
        have h1 := mem_iInter.mp (hy (m + (j + q))) ⟨q, hq_lt⟩
        simpa [CompletingWeb.ofCountableSeminorms_sets, Seminorm.mem_closedBall_zero] using h1
      have hα_le : ‖α (m + (j + q))‖ ≤ (1 / 2 : ℝ) ^ j := by
        refine (hα (m + (j + q))).trans ?_
        exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      rw [map_smul_eq_mul, mul_comm ((s q : ℝ) + 1)]
      exact mul_le_mul hα_le hy_mem (apply_nonneg _ _) (by positivity)
    obtain ⟨v, hv⟩ := hsum
    refine ⟨v, ?_, hv⟩
    rw [CompletingWeb.ofCountableSeminorms_sets]
    refine mem_iInter.mpr fun r ↦ ?_
    have hcl : IsClosed ((p r).closedBall 0 ((s r : ℝ) + 1)) := by
      have heq : (p r).closedBall 0 ((s r : ℝ) + 1) = {x : E | p r x ≤ (s r : ℝ) + 1} := by
        ext x; simp
      rw [heq]
      exact isClosed_le (hp.continuous_seminorm r) continuous_const
    refine hcl.mem_of_tendsto hv.tendsto_sum_nat (Eventually.of_forall fun N ↦ ?_)
    rw [Seminorm.mem_closedBall_zero]
    have hsum_le : p r (∑ j ∈ Finset.range N, α (m + j) • y (m + j)) ≤
        ∑ j ∈ Finset.range N, p r (α (m + j) • y (m + j)) := by
      induction N with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        exact (map_add_le_add (p r) _ _).trans (add_le_add ih le_rfl)
    calc p r (∑ j ∈ Finset.range N, α (m + j) • y (m + j))
        ≤ ∑ j ∈ Finset.range N, p r (α (m + j) • y (m + j)) := hsum_le
      _ = ∑ j ∈ Finset.range N, ‖α (m + j)‖ * p r (y (m + j)) := by
          simp_rw [map_smul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ (j + 1) * ((s r : ℝ) + 1) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hr_lt : (r : ℕ) < m + j + 1 := by omega
          have hy_r : p r (y (m + j)) ≤ (s r : ℝ) + 1 := by
            have h1 := mem_iInter.mp (hy (m + j)) ⟨r, hr_lt⟩
            simpa [CompletingWeb.ofCountableSeminorms_sets, Seminorm.mem_closedBall_zero] using h1
          have hα_r : ‖α (m + j)‖ ≤ (1 / 2 : ℝ) ^ (j + 1) :=
            (hα (m + j)).trans (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega))
          exact mul_le_mul hα_r hy_r (apply_nonneg _ _) (by positivity)
      _ = (∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ (j + 1)) * ((s r : ℝ) + 1) := by
          rw [← Finset.sum_mul]
      _ ≤ 1 * ((s r : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (sum_half_pow_succ_le_one N) (by positivity)
      _ = (s r : ℝ) + 1 := one_mul _

/-- Web sets of `StrictWeb.ofCountableSeminorms hp`. -/
@[simp, grind =] theorem StrictWeb.ofCountableSeminorms_sets
    {p : ℕ → Seminorm 𝕜 E} (hp : WithSeminorms p) (k : ℕ) (t : Fin (k + 1) → ℕ) :
    (StrictWeb.ofCountableSeminorms hp).sets k t =
      ⋂ j : Fin (k + 1), (p j).closedBall 0 ((t j : ℝ) + 1) := by
  exact id rfl

/-- Every complete first-countable $\mathbb{K}$-polynormable topological vector space over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is strictly webbed. -/
theorem StrictlyWebbedSpace.of_complete_firstCountable_polynormable
    [FirstCountableTopology E] [PolynormableSpace 𝕜 E] : StrictlyWebbedSpace 𝕜 E := by
  obtain ⟨u, hu_basis, -⟩ := IsTopologicalAddGroup.exists_antitone_basis_nhds_zero E
  choose sr hsr_pos hsr_sub using fun n ↦
    (PolynormableSpace.withSeminorms 𝕜 E).hasBasis_zero_ball.mem_iff.mp
      (hu_basis.mem_of_mem trivial)
  let q : ℕ → Seminorm 𝕜 E := fun n ↦ (sr n).2⁻¹.toNNReal • ((sr n).1.sup Subtype.val)
  refine ⟨⟨StrictWeb.ofCountableSeminorms (SeminormFamily.withSeminorms_of_hasBasis q
    ⟨fun U ↦ ⟨fun hU ↦ ?_, fun ⟨V, hV, hVU⟩ ↦ mem_of_superset (SeminormFamily.basisSets_mem_nhds q
      (fun _ ↦ (Seminorm.continuous_finsetSup fun t _ ↦ t.property).const_smul _) V hV) hVU⟩⟩)⟩⟩
  obtain ⟨n, hnU⟩ := hu_basis.mem_iff.mp hU
  refine ⟨(q n).ball 0 1, SeminormFamily.basisSets_singleton_mem q n one_pos, ?_⟩
  rw [Seminorm.ball_smul _ (Real.toNNReal_pos.mpr (inv_pos.mpr (hsr_pos n))),
    Real.coe_toNNReal _ (inv_nonneg.mpr (hsr_pos n).le), one_div, inv_inv]
  exact (hsr_sub n).trans hnU

end CountableSeminorms

/-- Every Fréchet space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is strictly webbed. -/
theorem StrictlyWebbedSpace.of_isFrechetSpace {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [UniformSpace E] [h : IsFrechetSpace 𝕜 E] : StrictlyWebbedSpace 𝕜 E := by
  have := h.isUniformAddGroup
  have := h.firstCountableTopology
  have := h.completeSpace
  exact StrictlyWebbedSpace.of_complete_firstCountable_polynormable

/-- Every Banach space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is strictly webbed. -/
theorem StrictlyWebbedSpace.of_normed_complete {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] :
    StrictlyWebbedSpace 𝕜 E := by
  let _ : Module ℝ E := Module.compHom E (algebraMap ℝ 𝕜)
  have _ : IsScalarTower ℝ 𝕜 E := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have _ : IsFrechetSpace 𝕜 E := IsFrechetSpace.of_normed
  exact StrictlyWebbedSpace.of_isFrechetSpace

section SubmoduleAndSurjection
variable {𝕜 E G : Type*} [SeminormedRing 𝕜] [PartialOrder 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]

/-- Restriction of a strict web to a closed $\mathbb{K}$-linear subspace $H \le E$. -/
def StrictWeb.comapSubmodule (W : StrictWeb 𝕜 E) (H : Submodule 𝕜 E)
    (hH : IsClosed (H : Set E)) : StrictWeb 𝕜 H where
  toCompletingWeb := W.toCompletingWeb.comapSubmodule H hH
  exists_pos_strict_summable s := by
    obtain ⟨lam, hlam_pos, hlam_strict⟩ := W.exists_pos_strict_summable s
    refine ⟨lam, hlam_pos, fun y α hy hα m ↦ ?_⟩
    obtain ⟨v, hv_mem, hv_sum⟩ := hlam_strict (fun k ↦ (y k : E)) α hy hα m
    have hvH : v ∈ H := hH.mem_of_tendsto hv_sum.tendsto_sum_nat
      (Eventually.of_forall fun n ↦ H.sum_mem fun j _ ↦ H.smul_mem (α (m + j)) (y (m + j)).property)
    exact ⟨⟨v, hvH⟩, hv_mem, (Topology.IsInducing.hasSum_iff (g := H.subtype)
      Topology.IsInducing.subtypeVal (fun j ↦ α (m + j) • y (m + j)) ⟨v, hvH⟩).mp hv_sum⟩

/-- Web sets of `W.comapSubmodule H hH`. -/
@[simp, grind =] theorem StrictWeb.comapSubmodule_sets (W : StrictWeb 𝕜 E) (H : Submodule 𝕜 E)
    (hH : IsClosed (H : Set E)) (k : ℕ) (t : Fin (k + 1) → ℕ) :
    (W.comapSubmodule H hH).sets k t = H.subtype ⁻¹' W.sets k t := by
  exact id rfl

/-- Every closed $\mathbb{K}$-linear subspace of a strictly webbed space is strictly webbed. -/
theorem StrictlyWebbedSpace.submodule_of_isClosed [StrictlyWebbedSpace 𝕜 E]
    (H : Submodule 𝕜 E) (hH : IsClosed (H : Set E)) : StrictlyWebbedSpace 𝕜 H :=
  let ⟨W⟩ := StrictlyWebbedSpace.nonempty_strictWeb (𝕜 := 𝕜) (E := E)
  ⟨⟨W.comapSubmodule H hH⟩⟩

/-- Pushforward of a strict web along a continuous $\mathbb{K}$-linear surjection. -/
def StrictWeb.mapSurjective (W : StrictWeb 𝕜 E) (T : E →ₗ[𝕜] G)
    (hT_cont : Continuous T) (hT_surj : Surjective T) : StrictWeb 𝕜 G where
  toCompletingWeb := W.toCompletingWeb.mapSurjective T hT_cont hT_surj
  exists_pos_strict_summable s := by
    obtain ⟨lam, hlam_pos, hlam_strict⟩ := W.exists_pos_strict_summable s
    refine ⟨lam, hlam_pos, fun y α hy hα m ↦ ?_⟩
    choose x hx hTx using hy
    obtain ⟨v, hv_mem, hv_sum⟩ := hlam_strict x α hx hα m
    have hmap : HasSum (fun j ↦ T (α (m + j) • x (m + j))) (T v) := hv_sum.map T hT_cont
    have heq : (fun j ↦ T (α (m + j) • x (m + j))) = fun j ↦ α (m + j) • y (m + j) :=
      funext fun j ↦ (T.map_smul (α (m + j)) (x (m + j))).trans (congr_arg _ (hTx (m + j)))
    exact ⟨T v, mem_image_of_mem T hv_mem, heq ▸ hmap⟩

/-- Web sets of `W.mapSurjective T hT_cont hT_surj`. -/
@[simp, grind =] theorem StrictWeb.mapSurjective_sets (W : StrictWeb 𝕜 E) (T : E →ₗ[𝕜] G)
    (hT_cont : Continuous T) (hT_surj : Surjective T) (k : ℕ) (t : Fin (k + 1) → ℕ) :
    (W.mapSurjective T hT_cont hT_surj).sets k t = T '' W.sets k t := by
  exact id rfl

/-- Every topological module receiving a continuous $\mathbb{K}$-linear surjection from a strictly
webbed space is strictly webbed (W. Robertson, 1972, Thm. 29). -/
theorem StrictlyWebbedSpace.of_continuous_surjective [StrictlyWebbedSpace 𝕜 E]
    (T : E →ₗ[𝕜] G) (hT_cont : Continuous T) (hT_surj : Surjective T) :
    StrictlyWebbedSpace 𝕜 G :=
  let ⟨W⟩ := StrictlyWebbedSpace.nonempty_strictWeb (𝕜 := 𝕜) (E := E)
  ⟨⟨W.mapSurjective T hT_cont hT_surj⟩⟩

end SubmoduleAndSurjection

section CountableUnion
variable {𝕜 L : Type*} {E : ℕ → Type*} [NormedField 𝕜] [PartialOrder 𝕜]
  [AddCommGroup L] [Module 𝕜 L] [TopologicalSpace L]
  [∀ m, AddCommGroup (E m)] [∀ m, Module 𝕜 (E m)] [∀ m, TopologicalSpace (E m)]

/-- Strict web on a space covered by countably many continuous linear images of strictly webbed
spaces. Every strand lies inside the image of a single constituent space `E m`. -/
noncomputable def StrictWeb.ofCountableUnion
    (W : ∀ m, StrictWeb 𝕜 (E m)) (ι : ∀ m, E m →L[𝕜] L)
    (hcov : (⋃ m : ℕ, Set.range (ι m)) = univ) :
    StrictWeb 𝕜 L where
  toCompletingWeb := CompletingWeb.ofCountableUnion (fun m ↦ (W m).toCompletingWeb) ι hcov
  exists_pos_strict_summable s := by
    let p := Nat.unpair (s 0)
    let s' : ℕ → ℕ := fun j ↦ if j = 0 then p.2 else s j
    obtain ⟨lam, hlam_pos, hlam_strict⟩ := (W p.1).exists_pos_strict_summable s'
    refine ⟨lam, hlam_pos, fun y α hy hα m ↦ ?_⟩
    have htupl : ∀ k : ℕ,
        (Fin.cases p.2 (fun j : Fin k ↦ s j.succ) : Fin (k + 1) → ℕ) =
          fun i : Fin (k + 1) ↦ s' i := fun k ↦ by
      ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
    have hy' : ∀ k : ℕ, y k ∈ ι p.1 '' (W p.1).sets k (fun i ↦ s' i) := fun k ↦
      htupl k ▸ hy k
    choose z hz hiz using hy'
    obtain ⟨v, hv_mem, hv_sum⟩ := hlam_strict z α hz hα m
    have hmap : HasSum (fun j ↦ ι p.1 (α (m + j) • z (m + j))) (ι p.1 v) :=
      hv_sum.map (ι p.1) (ι p.1).continuous
    have heq : (fun j ↦ ι p.1 (α (m + j) • z (m + j))) = fun j ↦ α (m + j) • y (m + j) :=
      funext fun j ↦ ((ι p.1).map_smul _ _).trans (congr_arg _ (hiz (m + j)))
    refine ⟨ι p.1 v, ?_, heq ▸ hmap⟩
    change ι p.1 v ∈ ι p.1 '' (W p.1).sets m (Fin.cases p.2 (fun j : Fin m ↦ s j.succ))
    rw [htupl m]
    exact mem_image_of_mem (ι p.1) hv_mem

/-- Web sets of `StrictWeb.ofCountableUnion W ι hcov`. -/
@[simp, grind =] theorem StrictWeb.ofCountableUnion_sets
    (W : ∀ m, StrictWeb 𝕜 (E m)) (ι : ∀ m, E m →L[𝕜] L)
    (hcov : (⋃ m : ℕ, Set.range (ι m)) = univ) (k : ℕ) (t : Fin (k + 1) → ℕ) :
    (StrictWeb.ofCountableUnion W ι hcov).sets k t =
      ι (Nat.unpair (t 0)).1 ''
        (W (Nat.unpair (t 0)).1).sets k
          (Fin.cases (Nat.unpair (t 0)).2 (fun j : Fin k ↦ t j.succ)) := by
  exact id rfl

/-- Any topological module covered by a countable family of continuous $\mathbb{K}$-linear images
of strictly webbed spaces is strictly webbed. -/
theorem StrictlyWebbedSpace.of_iUnion_range_eq_univ [∀ m, StrictlyWebbedSpace 𝕜 (E m)]
    (ι : ∀ m, E m →L[𝕜] L) (hcov : (⋃ m : ℕ, Set.range (ι m)) = univ) :
    StrictlyWebbedSpace 𝕜 L := by
  have hex : ∀ m, ∃ W : StrictWeb 𝕜 (E m), True := fun m ↦
    let ⟨W⟩ := StrictlyWebbedSpace.nonempty_strictWeb (𝕜 := 𝕜) (E := E m); ⟨W, trivial⟩
  choose W _ using hex
  exact ⟨⟨StrictWeb.ofCountableUnion W ι hcov⟩⟩

end CountableUnion

end StrictWebPermanence

section CompatibilityAndLocalization

/-- Topological compatibility of a strict web: along any strand $W_k(s)$ whose sets contain $0$,
for every neighborhood $V$ of $0$ there exists $K \in \mathbb{N}$ such that $\lambda_k W_k(s)
\subseteq V$ for all $k \ge K$, where $\lambda_k > 0$ are the strict weights of the strand. -/
theorem StrictWeb.exists_smul_strand_subset_nhds
    {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] (W : StrictWeb 𝕜 E)
    {s : ℕ → ℕ} {lam : ℕ → ℝ}
    (hstrict : ∀ (y : ℕ → E) (α : ℕ → 𝕜),
      (∀ k, y k ∈ W.sets k (fun i ↦ s i)) → (∀ k, ‖α k‖ ≤ lam k) →
        ∀ m : ℕ, ∃ v ∈ W.sets m (fun i ↦ s i),
          HasSum (fun j : ℕ ↦ α (m + j) • y (m + j)) v)
    (hlam_pos : ∀ k, 0 < lam k) (hzero : ∀ k, (0 : E) ∈ W.strand s k)
    {V : Set E} (hV : V ∈ 𝓝 (0 : E)) :
    ∃ K : ℕ, ∀ k ≥ K, (lam k : 𝕜) • W.strand s k ⊆ V := by
  by_contra! hbad
  have hex : ∀ k : ℕ, ∃ y ∈ W.strand s k,
      ¬ (lam k : 𝕜) • W.strand s k ⊆ V → (lam k : 𝕜) • y ∉ V := fun k ↦ by
    by_cases hk : ¬ (lam k : 𝕜) • W.strand s k ⊆ V
    · obtain ⟨_, ⟨u, hu, rfl⟩, hw⟩ := not_subset.mp hk; exact ⟨u, hu, fun _ ↦ hw⟩
    · exact ⟨0, hzero k, fun h ↦ absurd h hk⟩
  choose y hy_mem hy_out using hex
  obtain ⟨v, _, hv⟩ := hstrict y (fun k ↦ (lam k : 𝕜)) hy_mem (fun k ↦ by
    rw [RCLike.norm_ofReal, abs_of_pos (hlam_pos k)]) 0
  have hv0 : HasSum (fun k ↦ (lam k : 𝕜) • y k) v := by simpa using hv
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hv0.summable.tendsto_atTop_zero.eventually_mem hV)
  obtain ⟨k, hkK, hk_bad⟩ := hbad K
  exact hy_out k hk_bad (hK k hkK)

/-- **W. Robertson's Localization Theorem (neighborhood form)**: for every $\mathbb{K}$-linear
map $T \colon F \to E$ with closed graph from a first-countable Baire topological vector space $F$
into a space $E$ equipped with a strict web $\mathcal{W}$, there exists a strand $s$ of
$\mathcal{W}$ such that $T^{-1}(W_k(s))$ is a neighborhood of $0$ in $F$ for every
$k \in \mathbb{N}$. -/
theorem StrictWeb.exists_strand_preimage_mem_nhds
    {𝕜 F E : Type*} [RCLike 𝕜]
    [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F]
    [FirstCountableTopology F] [BaireSpace F]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    (W : StrictWeb 𝕜 E) (T : F →ₗ[𝕜] E)
    (hT_closed : IsClosed (T.graph : Set (F × E))) :
    ∃ s : ℕ → ℕ, ∀ k : ℕ, T ⁻¹' W.strand s k ∈ 𝓝 (0 : F) := by
  classical
  obtain ⟨s, hs_nm⟩ := exists_nonmeagre_strand W.toCompletingWeb T
  let A : ℕ → Set F := fun k ↦ T ⁻¹' W.strand s k
  have hA_abs : ∀ k, AbsConvex 𝕜 (A k) := fun k ↦ by
    simpa [A, W.strand_apply] using absConvex_linear_preimage (W.absConvex k (fun i ↦ s i)) T
  have hW_zero : ∀ k, (0 : E) ∈ W.sets k (fun i ↦ s i) := fun k ↦ by
    obtain ⟨x, hx⟩ : (A k).Nonempty := ne_empty_iff_nonempty.mp fun h ↦ by
      have h' : T ⁻¹' W.toCompletingWeb.strand s k = ∅ := h
      exact hs_nm k (h' ▸ IsMeagre.empty)
    exact (W.absConvex k _).1.zero_mem ⟨T x, (W.strand_apply s k) ▸ hx⟩
  obtain ⟨lam, hlam_pos, hlam_strict⟩ := W.exists_pos_strict_summable s
  obtain ⟨B, hB_basis, -⟩ := IsTopologicalAddGroup.exists_antitone_basis_nhds_zero F
  let M : ℕ → Set F := fun k ↦ (lam k : 𝕜) • A k
  have hclM_nhds : ∀ k, closure (M k) ∈ 𝓝 (0 : F) := fun k ↦ by
    have hlam_ne : (lam k : 𝕜) ≠ 0 := by exact_mod_cast (hlam_pos k).ne'
    exact mem_of_superset ((set_smul_mem_nhds_zero_iff hlam_ne).mpr
      (closure_mem_nhds_zero_of_absConvex_not_isMeagre (hA_abs k) (hs_nm k)))
      ((Homeomorph.smulOfNeZero (lam k : 𝕜) hlam_ne).image_closure (A k)).subset
  refine ⟨s, fun K ↦ mem_of_superset (hclM_nhds K) fun x hx ↦ ?_⟩
  have hstep_choice : ∀ (j : ℕ) (r : F), r ∈ closure (M (K + j)) →
      ∃ u ∈ A (K + j), r - (lam (K + j) : 𝕜) • u ∈ closure (M (K + j + 1)) ∩ B j :=
    fun j r hr ↦ by
      have hW_nhds : (fun z ↦ r - z) ⁻¹' (closure (M (K + j + 1)) ∩ B j) ∈ 𝓝 r :=
        (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds
          (by simpa using inter_mem (hclM_nhds (K + j + 1)) (hB_basis.mem_of_mem trivial))
      obtain ⟨_, hw_in, u, huA, rfl⟩ := mem_closure_iff_nhds.mp hr _ hW_nhds
      exact ⟨u, huA, hw_in⟩
  let stepRec : ∀ j : ℕ, {r : F // r ∈ closure (M (K + j))} :=
    Nat.rec ⟨x, by simpa using hx⟩ fun j prev ↦
      ⟨prev.val - (lam (K + j) : 𝕜) • (hstep_choice j prev.val prev.property).choose,
       (hstep_choice j prev.val prev.property).choose_spec.2.1⟩
  let useq : ℕ → F := fun j ↦ (hstep_choice j (stepRec j).val (stepRec j).property).choose
  have huseq_A : ∀ j, useq j ∈ A (K + j) :=
    fun j ↦ (hstep_choice j (stepRec j).val (stepRec j).property).choose_spec.1
  have htele : ∀ n : ℕ, x - ∑ j ∈ Finset.range n, (lam (K + j) : 𝕜) • useq j = (stepRec n).val :=
    Nat.rec (by simp [stepRec]) fun n ih ↦ by rw [Finset.sum_range_succ, ← sub_sub, ih]
  have hconv_F : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, (lam (K + j) : 𝕜) • useq j)
      atTop (𝓝 x) := by
    have hdiff : Tendsto (fun j ↦ x - ∑ i ∈ Finset.range (j + 1), (lam (K + i) : 𝕜) • useq i)
        atTop (𝓝 0) := by
      simp_rw [htele]
      exact hB_basis.toHasBasis.tendsto_right_iff.mpr fun i _ ↦ eventually_atTop.mpr
        ⟨i, fun j hj ↦ hB_basis.antitone hj
          (hstep_choice j (stepRec j).val (stepRec j).property).choose_spec.2.2⟩
    have h1 : Tendsto (fun j ↦ x - (x - ∑ i ∈ Finset.range (j + 1), (lam (K + i) : 𝕜) • useq i))
        atTop (𝓝 (x - 0)) := tendsto_const_nhds.sub hdiff
    simp only [sub_sub_cancel, sub_zero] at h1
    exact (tendsto_add_atTop_iff_nat 1).mp h1
  let yfull : ℕ → E := fun k ↦ if K ≤ k then T (useq (k - K)) else 0
  let αfull : ℕ → 𝕜 := fun k ↦ if K ≤ k then (lam k : 𝕜) else 0
  have hyfull_mem : ∀ k, yfull k ∈ W.sets k (fun i ↦ s i) := fun k ↦ by
    by_cases hk : K ≤ k
    · simp only [yfull, hk, ↓reduceIte]
      have h1 : T (useq (k - K)) ∈ W.sets (K + (k - K)) (fun i ↦ s i) :=
        (W.strand_apply s (K + (k - K))) ▸ huseq_A (k - K)
      have hidx : K + (k - K) = k := by omega
      rwa [hidx] at h1
    · simp [yfull, hk, hW_zero k]
  have hαfull_le : ∀ k, ‖αfull k‖ ≤ lam k := fun k ↦ by
    by_cases hk : K ≤ k
    · simp only [αfull, hk, ↓reduceIte, RCLike.norm_ofReal, abs_of_pos (hlam_pos k), le_rfl]
    · simp [αfull, hk, (hlam_pos k).le]
  obtain ⟨y, hy_mem, hy_sum⟩ := hlam_strict yfull αfull hyfull_mem hαfull_le K
  have hy_conv : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, (lam (K + j) : 𝕜) • T (useq j))
      atTop (𝓝 y) := by
    refine hy_sum.tendsto_sum_nat.congr fun n ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hk : K ≤ K + j := Nat.le_add_right K j
    simp only [αfull, yfull, hk, ↓reduceIte, Nat.add_sub_cancel_left]
  have hxy : (x, y) ∈ (T.graph : Set (F × E)) :=
    hT_closed.mem_of_tendsto (hconv_F.prodMk_nhds hy_conv) (Eventually.of_forall fun n ↦ by
      rw [SetLike.mem_coe, LinearMap.mem_graph_iff]
      dsimp only
      rw [map_sum]
      exact (Finset.sum_congr rfl fun j _ ↦ T.map_smul (lam (K + j) : 𝕜) (useq j)).symm)
  rw [SetLike.mem_coe, LinearMap.mem_graph_iff] at hxy
  change T x ∈ W.strand s K
  rw [← hxy, W.strand_apply]
  exact hy_mem

/-- **W. Robertson's Localization Theorem (bounded-set form, 1972, Cor. 1)**: for every
$\mathbb{K}$-linear map $T \colon F \to E$ with closed graph from a first-countable Baire
topological vector space $F$ into a space $E$ equipped with a strict web $\mathcal{W}$, and every
von Neumann bounded subset $A \subseteq F$, there exist a strand $s$ of $\mathcal{W}$ and positive
scalars $\alpha_k > 0$ such that $T(A) \subseteq \alpha_k W_k(s)$ for all $k \in \mathbb{N}$. -/
theorem StrictWeb.exists_strand_image_subset_smul
    {𝕜 F E : Type*} [RCLike 𝕜]
    [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F]
    [FirstCountableTopology F] [BaireSpace F]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    (W : StrictWeb 𝕜 E) (T : F →ₗ[𝕜] E)
    (hT_closed : IsClosed (T.graph : Set (F × E)))
    {A : Set F} (hA : IsVonNBounded 𝕜 A) :
    ∃ (s : ℕ → ℕ) (α : ℕ → ℝ), (∀ k, 0 < α k) ∧
      ∀ k : ℕ, T '' A ⊆ (α k : 𝕜) • W.strand s k := by
  obtain ⟨s, hs⟩ := W.exists_strand_preimage_mem_nhds T hT_closed
  have hex : ∀ k : ℕ, ∃ r : ℝ, 0 < r ∧ A ⊆ (r : 𝕜) • (T ⁻¹' W.strand s k) := fun k ↦ by
    obtain ⟨r, hr_pos, hr⟩ := (hA (hs k)).exists_pos
    refine ⟨r, hr_pos, hr (r : 𝕜) ?_⟩
    rw [RCLike.norm_ofReal, abs_of_pos hr_pos]
  choose α hα_pos hα_sub using hex
  refine ⟨s, α, hα_pos, fun k y hy ↦ ?_⟩
  obtain ⟨x, hxA, rfl⟩ := hy
  obtain ⟨u, hu, hxu⟩ := hα_sub k hxA
  refine ⟨T u, hu, ?_⟩
  dsimp only at hxu ⊢
  rw [← T.map_smul, hxu]

end CompatibilityAndLocalization

section Witnesses

/-- Nontrivial positive witness: `EuclideanSpace ℝ (Fin 2)` is strictly webbed. -/
theorem strictlyWebbedSpace_euclideanSpace_fin_two :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      StrictlyWebbedSpace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨inferInstance, StrictlyWebbedSpace.of_normed_complete⟩

/-- Nontrivial negative witness: `ℓ²(ℕ; ℝ)` with its finest locally convex topology is not
strictly webbed. -/
theorem not_strictlyWebbedSpace_finestLocallyConvex_lp_two :
    ¬ @StrictlyWebbedSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) _ _ _ _
      (TauCeti.finestLocallyConvexTopology (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  intro h
  exact not_webbedSpace_finestLocallyConvex_lp_two
    (@StrictlyWebbedSpace.webbedSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) _ _ _ _
      (TauCeti.finestLocallyConvexTopology (lp (fun _ : ℕ ↦ ℝ) 2)) h)

end Witnesses

end LocallyConvex
