/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Dimension.CoverDegree

import PaperLib.Topology.Dimension.EuclideanDimension

/-!
# Mesh Size, $\varepsilon$-Embeddings, and Gromov Width Dimension

Mesh size of finite set families on pseudometric spaces, $\varepsilon$-embeddings, and Gromov's
$\varepsilon$-width dimension $\mathrm{Widim}_\varepsilon(X, d)$, together with Lebesgue-number and
mesh-size comparisons against `TopologicalSpace.coverDeg` and small-scale convergence to Lebesgue
covering dimension `TopologicalSpace.coveringDim`. All definitions and theorems are proved under
standard Lean axioms.

## Main definitions

- `PaperLib.Metric.coverMesh`: mesh size of a finite family of subsets of a pseudometric space.
- `PaperLib.Metric.IsEpsFiberMap`: predicate for continuous or arbitrary maps whose fibers have
  pointwise distance strictly below $\varepsilon$.
- `PaperLib.Metric.widthDim`: Gromov's $\varepsilon$-width dimension
  $\mathrm{Widim}_\varepsilon(X, d)$.

## Main results

- `PaperLib.Metric.coverMesh_nonneg`, `PaperLib.Metric.coverMesh_empty`,
  `PaperLib.Metric.diam_le_coverMesh`, `PaperLib.Metric.coverMesh_le_iff`,
  `PaperLib.Metric.coverMesh_lt_iff`, `PaperLib.Metric.dist_lt_of_mem_coverMesh_lt`,
  `PaperLib.Metric.coverMesh_mono_refinement`, `PaperLib.Metric.exists_finset_openCover_mesh_lt`:
  diameter characterizations, refinement monotonicity, and small-mesh finite open covers.
- `PaperLib.Metric.IsEpsFiberMap.diam_preimage_lt`, `PaperLib.Metric.widthDim_le_iff`,
  `PaperLib.Metric.widthDim_antitone`, `PaperLib.Metric.widthDim_le_of_continuous_dist_lt`:
  fiber diameter bounds, attainment on compact pseudometric spaces, scale antitonicity, and
  metric comparison.
- `PaperLib.Metric.coverDeg_le_widthDim_of_lebesgue`,
  `PaperLib.Metric.widthDim_le_coverDeg_of_coverMesh_lt`,
  `PaperLib.Metric.widthDim_le_of_hasCoveringDimLE`, `PaperLib.Metric.widthDim_eq_zero_of_diam_lt`,
  `PaperLib.Metric.widthDim_eq_zero_of_discreteTopology`: Lebesgue-number lower bound and
  mesh-size upper bound against `TopologicalSpace.coverDeg`.
- `PaperLib.Metric.eventually_widthDim_le_iff_hasCoveringDimLE`,
  `PaperLib.Metric.eventually_widthDim_eq_of_coveringDim_eq`,
  `PaperLib.Metric.tendsto_widthDim_nhds_of_coveringDim_eq`,
  `PaperLib.Metric.tendsto_widthDim_atTop_of_coveringDim_eq_top`,
  `PaperLib.Metric.iSup_widthDim_eq_coveringDim`: small-scale limit and supremum identities with
  `TopologicalSpace.coveringDim`.
- `PaperLib.Metric.widthDim_twoPointReal_half`, `PaperLib.Metric.widthDim_unitInterval_half`,
  `PaperLib.Metric.widthDim_unitInterval_two`, `PaperLib.Metric.eventually_widthDim_unitCube_pi`:
  exact values on $\{0, 1\} \subseteq \mathbb{R}$, `unitInterval`, and $[0, 1]^k$.

## References

- M. Gromov, "Filling Riemannian manifolds", *J. Differential Geom.* **18** (1983), 1–147,
  doi:10.4310/jdg/1214509283.
- M. Gromov, J. Lafontaine, and P. Pansu, *Metric Structures for Riemannian and Non-Riemannian
  Spaces*, Modern Birkhäuser Classics, Birkhäuser, Boston, 2007,
  doi:10.1007/978-0-8176-4583-0.
- R. Engelking, *Theory of Dimensions, Finite and Infinite*, Sigma Series in Pure Mathematics 10,
  Heldermann Verlag, Lemgo, 1995, ISBN 3-88538-010-2.
- W. Hurewicz and H. Wallman, *Dimension Theory*, Princeton Mathematical Series 4, Princeton
  University Press, Princeton, NJ, 1941, doi:10.1515/9781400875665.
* Sebastián Donoso, Lei Jin, Alejandro Maass, Yixiao Qiao, *Directional mean dimension and
  continuum-wise expansive $\mathbb{Z}^k$-actions*, arXiv:2108.06308 (2021) (source licensed
  under CC BY 4.0).
-/

open Function Set Filter Metric Topology TopologicalSpace

namespace PaperLib.Metric

public section

/-! ### Section 1: Mesh Size of Finite Covers -/

section CoverMesh

variable {X : Type*} [PseudoMetricSpace X]

/-- The *mesh* $\mathrm{mesh}(\mathcal{U}, d) = \sup(\{0\} \cup \{\mathrm{diam}(U) \mid U \in
\mathcal{U}\})$ of a finite collection $\mathcal{U}$. -/
@[expose] noncomputable def coverMesh (𝒰 : Finset (Set X)) : ℝ :=
  sSup (insert (0 : ℝ) (Set.range fun U : 𝒰 ↦ diam U.val))

/-- Definitional characterization of `PaperLib.Metric.coverMesh`. -/
theorem coverMesh_def (𝒰 : Finset (Set X)) :
    coverMesh 𝒰 = sSup (insert (0 : ℝ) (Set.range fun U : 𝒰 ↦ diam U.val)) := rfl

private lemma finite_coverMesh_set (𝒰 : Finset (Set X)) :
    (insert (0 : ℝ) (Set.range fun U : 𝒰 ↦ diam U.val)).Finite :=
  (Set.finite_range _).insert 0

/-- The mesh of any finite collection is nonnegative. -/
theorem coverMesh_nonneg (𝒰 : Finset (Set X)) : 0 ≤ coverMesh 𝒰 :=
  le_csSup (finite_coverMesh_set 𝒰).bddAbove (mem_insert 0 _)

/-- The mesh of the empty collection is `0`. -/
@[simp, grind =] theorem coverMesh_empty : coverMesh (∅ : Finset (Set X)) = 0 := by
  have heq : insert (0 : ℝ) (Set.range fun U : (∅ : Finset (Set X)) ↦ diam U.val) = {0} := by
    ext r
    simp
  rw [coverMesh, heq, csSup_singleton]

/-- Every member of $\mathcal{U}$ has diameter at most `coverMesh 𝒰`. -/
theorem diam_le_coverMesh {𝒰 : Finset (Set X)} {U : Set X} (hU : U ∈ 𝒰) :
    diam U ≤ coverMesh 𝒰 :=
  le_csSup (finite_coverMesh_set 𝒰).bddAbove (mem_insert_of_mem 0 ⟨⟨U, hU⟩, rfl⟩)

/-- For $0 \le r$, `coverMesh 𝒰 ≤ r` iff every $U \in \mathcal{U}$ has diameter at most $r$. -/
theorem coverMesh_le_iff {𝒰 : Finset (Set X)} {r : ℝ} (hr : 0 ≤ r) :
    coverMesh 𝒰 ≤ r ↔ ∀ U ∈ 𝒰, diam U ≤ r :=
  ⟨fun h _ hU ↦ (diam_le_coverMesh hU).trans h, fun h ↦ csSup_le (insert_nonempty _ _) fun _ hx ↦
    hx.elim (fun h0 ↦ h0 ▸ hr) fun ⟨U, hU⟩ ↦ hU ▸ h U.val U.property⟩

/-- For $0 < r$, `coverMesh 𝒰 < r` iff every $U \in \mathcal{U}$ has diameter $< r$. -/
theorem coverMesh_lt_iff {𝒰 : Finset (Set X)} {r : ℝ} (hr : 0 < r) :
    coverMesh 𝒰 < r ↔ ∀ U ∈ 𝒰, diam U < r := by
  refine ⟨fun h U hU ↦ (diam_le_coverMesh hU).trans_lt h, fun h ↦ ?_⟩
  let S : Finset ℝ := (finite_coverMesh_set 𝒰).toFinset
  have hSne : S.Nonempty := ⟨0, (finite_coverMesh_set 𝒰).mem_toFinset.mpr (mem_insert 0 _)⟩
  obtain ⟨m, hmS, hm_max⟩ := S.exists_max_image id hSne
  have hsup : coverMesh 𝒰 ≤ m := csSup_le (insert_nonempty _ _) fun x hx ↦
    hm_max x ((finite_coverMesh_set 𝒰).mem_toFinset.mpr hx)
  rcases (finite_coverMesh_set 𝒰).mem_toFinset.mp hmS with rfl | ⟨U, rfl⟩
  · exact hsup.trans_lt hr
  · exact hsup.trans_lt (h U.val U.property)

/-- Bounded members $U \in \mathcal{U}$ satisfy $\mathrm{dist}(x, y) < r$ whenever
`coverMesh 𝒰 < r`. -/
theorem dist_lt_of_mem_coverMesh_lt {𝒰 : Finset (Set X)} {U : Set X} (hU : U ∈ 𝒰)
    (hUbdd : Bornology.IsBounded U) {r : ℝ} (hmesh : coverMesh 𝒰 < r) {x y : X}
    (hx : x ∈ U) (hy : y ∈ U) : dist x y < r :=
  (dist_le_diam_of_mem hUbdd hx hy).trans_lt ((diam_le_coverMesh hU).trans_lt hmesh)

/-- Refinement monotonicity of `PaperLib.Metric.coverMesh` for bounded coarse families. -/
theorem coverMesh_mono_refinement {𝒱 𝒰 : Finset (Set X)} (href : Refines 𝒱 𝒰)
    (h𝒰bdd : ∀ U ∈ 𝒰, Bornology.IsBounded U) : coverMesh 𝒱 ≤ coverMesh 𝒰 :=
  (coverMesh_le_iff (coverMesh_nonneg 𝒰)).mpr fun V hV ↦
    let ⟨U, hU, hVU⟩ := href V hV
    (diam_mono hVU (h𝒰bdd U hU)).trans (diam_le_coverMesh hU)

/-- Every compact pseudometric space admits a finite open cover of mesh $< \varepsilon$ for any
$\varepsilon > 0$. -/
theorem exists_finset_openCover_mesh_lt [CompactSpace X] {ε : ℝ} (hε : 0 < ε) :
    ∃ 𝒰 : Finset (Set X), (∀ U ∈ 𝒰, IsOpen U) ∧ (⋃ U ∈ 𝒰, U) = univ ∧ coverMesh 𝒰 < ε := by
  classical
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : X ↦ ball x (ε / 3))
    (fun _ ↦ isOpen_ball) (fun x _ ↦ mem_iUnion.mpr ⟨x, mem_ball_self (by positivity)⟩)
  refine ⟨t.image fun x ↦ ball x (ε / 3),
    fun U hU ↦ by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hU; exact isOpen_ball,
    eq_univ_of_forall fun x ↦ by
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (ht (mem_univ x))
      exact mem_iUnion₂.mpr ⟨ball y (ε / 3), Finset.mem_image_of_mem _ hy, hxy⟩,
    (coverMesh_lt_iff hε).mpr fun U hU ↦ by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hU
      exact (diam_ball (by positivity : (0 : ℝ) ≤ ε / 3)).trans_lt (by linarith)⟩

end CoverMesh

/-! ### Section 2: $\varepsilon$-Embeddings and Width Dimension -/

section EpsEmbeddingAndWidim

/-- A map $f : X \to Y$ is an *$\varepsilon$-embedding* if $f(x) = f(x') \implies
\mathrm{dist}(x, x') < \varepsilon$. -/
@[expose] def IsEpsFiberMap {X Y : Type*} [PseudoMetricSpace X] (ε : ℝ) (f : X → Y) : Prop :=
  ∀ x x' : X, f x = f x' → dist x x' < ε

/-- Definitional characterization of `PaperLib.Metric.IsEpsFiberMap`. -/
theorem isEpsFiberMap_def {X Y : Type*} [PseudoMetricSpace X] (ε : ℝ) (f : X → Y) :
    IsEpsFiberMap ε f = (∀ x x' : X, f x = f x' → dist x x' < ε) := rfl

/-- Pointwise fiber-distance characterization of `PaperLib.Metric.IsEpsFiberMap`. -/
theorem isEpsFiberMap_iff {X Y : Type*} [PseudoMetricSpace X] {ε : ℝ} {f : X → Y} :
    IsEpsFiberMap ε f ↔ ∀ x x' : X, f x = f x' → dist x x' < ε := Iff.rfl

/-- Monotonicity of `PaperLib.Metric.IsEpsFiberMap` in $\varepsilon$. -/
theorem IsEpsFiberMap.mono {X Y : Type*} [PseudoMetricSpace X] {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂)
    {f : X → Y} (hf : IsEpsFiberMap ε₁ f) : IsEpsFiberMap ε₂ f :=
  fun x x' hfx ↦ (hf x x' hfx).trans_le h

/-- If $g \circ f$ is an $\varepsilon$-embedding, then so is $f$. -/
theorem IsEpsFiberMap.of_comp {X Y Z : Type*} [PseudoMetricSpace X] {ε : ℝ}
    {f : X → Y} {g : Y → Z} (h : IsEpsFiberMap ε (g ∘ f)) : IsEpsFiberMap ε f :=
  fun x x' hfx ↦ h x x' (congrArg g hfx)

/-- Every injective map on a metric space is an $\varepsilon$-embedding for $\varepsilon > 0$. -/
theorem IsEpsFiberMap.of_injective {X Y : Type*} [MetricSpace X] {ε : ℝ} (hε : 0 < ε)
    {f : X → Y} (hf : Injective f) : IsEpsFiberMap ε f :=
  fun x x' hfx ↦ by rw [hf hfx, dist_self]; exact hε

/-- Every fiber of a continuous $\varepsilon$-embedding from a compact pseudometric space into a
$T_1$ space has diameter $< \varepsilon$. -/
theorem IsEpsFiberMap.diam_preimage_lt {X Y : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T1Space Y] {ε : ℝ} (hε : 0 < ε) {f : X → Y} (hf_cont : Continuous f)
    (hf_eps : IsEpsFiberMap ε f) (y : Y) : diam (f ⁻¹' {y}) < ε := by
  rcases (f ⁻¹' {y}).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, diam_empty]; exact hε
  · have hcomp : IsCompact (f ⁻¹' {y}) := (isClosed_singleton.preimage hf_cont).isCompact
    obtain ⟨⟨x₀, x₁⟩, ⟨hx₀, hx₁⟩, hmax⟩ :=
      (hcomp.prod hcomp).exists_isMaxOn (hne.prod hne) continuous_dist.continuousOn
    exact (diam_le_of_forall_dist_le dist_nonneg fun a ha b hb ↦
      isMaxOn_iff.mp hmax (a, b) ⟨ha, hb⟩).trans_lt (hf_eps x₀ x₁ (hx₀.trans hx₁.symm))

/-- Gromov's $\varepsilon$-width dimension $\mathrm{Widim}_\varepsilon(X, d)$. -/
@[expose] noncomputable def widthDim (X : Type*) [PseudoMetricSpace X] (ε : ℝ) : ℕ :=
  sInf {l : ℕ | ∃ (K : Type) (_ : MetricSpace K) (_ : CompactSpace K),
    HasCoveringDimLE K l ∧ ∃ f : X → K, Continuous f ∧ IsEpsFiberMap ε f}

/-- Definitional characterization of `PaperLib.Metric.widthDim`. -/
theorem widthDim_def (X : Type*) [PseudoMetricSpace X] (ε : ℝ) :
    widthDim X ε = sInf {l : ℕ | ∃ (K : Type) (_ : MetricSpace K) (_ : CompactSpace K),
      HasCoveringDimLE K l ∧ ∃ f : X → K, Continuous f ∧ IsEpsFiberMap ε f} := rfl

/-- The width dimension of an empty pseudometric space is `0`. -/
@[simp, grind =] theorem widthDim_of_isEmpty (X : Type*) [PseudoMetricSpace X] [IsEmpty X]
    (ε : ℝ) : widthDim X ε = 0 :=
  Nat.eq_zero_of_le_zero <| Nat.sInf_le ⟨Empty, inferInstance, inferInstance,
    hasCoveringDimLT_of_isEmpty Empty 1, ‹IsEmpty X›.elim, continuous_of_discreteTopology,
    fun x ↦ ‹IsEmpty X›.elim x⟩

private lemma isEpsFiberMap_of_isCoverCompatible_mesh_lt {X P : Type*} [PseudoMetricSpace X]
    [TopologicalSpace P] {𝒰 : Finset (Set X)} (h𝒰bdd : ∀ U ∈ 𝒰, Bornology.IsBounded U)
    {ε : ℝ} (hmesh : coverMesh 𝒰 < ε) {f : X → P} (hcomp : IsCoverCompatible 𝒰 f) :
    IsEpsFiberMap ε f := fun x x' hfx ↦ by
  obtain ⟨β, _, hβc, hβref⟩ := hcomp
  obtain ⟨V, hV, hfxV⟩ := mem_iUnion₂.mp (hβc ▸ mem_univ (f x))
  obtain ⟨U, hU, hVU⟩ := hβref V hV
  exact dist_lt_of_mem_coverMesh_lt hU (h𝒰bdd U hU) hmesh (hVU hfxV)
    (hVU (show f x' ∈ V from hfx ▸ hfxV))

private lemma widthDim_set_nonempty {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {ε : ℝ} (hε : 0 < ε) :
    {l : ℕ | ∃ (K : Type) (_ : MetricSpace K) (_ : CompactSpace K),
      HasCoveringDimLE K l ∧ ∃ f : X → K, Continuous f ∧ IsEpsFiberMap ε f}.Nonempty := by
  obtain ⟨𝒰, h𝒰o, h𝒰c, hmesh⟩ := exists_finset_openCover_mesh_lt (X := X) hε
  obtain ⟨K, hKM, hKC, hKdim, f, hf_cont, hf_comp⟩ :=
    (coverDeg_le_iff_exists_compactMetric_isCoverCompatible h𝒰o h𝒰c).mp le_rfl
  exact ⟨coverDeg 𝒰, K, hKM, hKC, hKdim, f, hf_cont,
    isEpsFiberMap_of_isCoverCompatible_mesh_lt
      (fun _ _ ↦ isCompact_univ.isBounded.subset (subset_univ _)) hmesh hf_comp⟩

private lemma exists_lebesgue_number_of_finset {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {𝒰 : Finset (Set X)} (h𝒰o : ∀ U ∈ 𝒰, IsOpen U) (h𝒰c : (⋃ U ∈ 𝒰, U) = univ) :
    ∃ lam > 0, ∀ x : X, ∃ U ∈ 𝒰, ball x lam ⊆ U := by
  obtain ⟨lam, hlam, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun U : 𝒰 ↦ h𝒰o U.val U.property) fun x _ ↦ by
      obtain ⟨U, hU, hxU⟩ := mem_iUnion₂.mp (h𝒰c ▸ mem_univ x)
      exact mem_iUnion.mpr ⟨⟨U, hU⟩, hxU⟩
  exact ⟨lam, hlam, fun x ↦ let ⟨U, hU⟩ := hleb x (mem_univ x); ⟨U.val, U.property, hU⟩⟩

/-- For compact $X$ and $\varepsilon > 0$, `widthDim X ε ≤ l` iff $X$ admits a continuous
$\varepsilon$-embedding into a compact metric space of covering dimension at most $l$. -/
theorem widthDim_le_iff {X : Type*} [PseudoMetricSpace X] [CompactSpace X] {ε : ℝ} (hε : 0 < ε)
    {l : ℕ} :
    widthDim X ε ≤ l ↔
      ∃ (K : Type) (_ : MetricSpace K) (_ : CompactSpace K),
        HasCoveringDimLE K l ∧ ∃ f : X → K, Continuous f ∧ IsEpsFiberMap ε f :=
  ⟨fun h ↦ let ⟨K, hKM, hKC, hKdim, f, hf_cont, hf_eps⟩ :=
      Nat.sInf_mem (widthDim_set_nonempty (X := X) hε)
    ⟨K, hKM, hKC, hKdim.mono h, f, hf_cont, hf_eps⟩, fun h ↦ Nat.sInf_le h⟩

/-- `PaperLib.Metric.widthDim X` is antitone on $(0, \infty)$ for compact $X$. -/
theorem widthDim_antitone {X : Type*} [PseudoMetricSpace X] [CompactSpace X] {ε₁ ε₂ : ℝ}
    (hε₁ : 0 < ε₁) (h : ε₁ ≤ ε₂) : widthDim X ε₂ ≤ widthDim X ε₁ := by
  obtain ⟨K, hKM, hKC, hKdim, f, hf_cont, hf_eps⟩ := (widthDim_le_iff (X := X) hε₁).mp le_rfl
  exact (widthDim_le_iff (X := X) (hε₁.trans_le h)).mpr
    ⟨K, hKM, hKC, hKdim, f, hf_cont, hf_eps.mono h⟩

/-- Metric comparison for `PaperLib.Metric.widthDim`. -/
theorem widthDim_le_of_continuous_dist_lt {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [CompactSpace Y] {ε δ : ℝ} (hδ : 0 < δ) {g : X → Y} (hg : Continuous g)
    (hdist : ∀ x x' : X, dist (g x) (g x') < δ → dist x x' < ε) : widthDim X ε ≤ widthDim Y δ := by
  obtain ⟨K, hKM, hKC, hKdim, f, hf_cont, hf_eps⟩ := (widthDim_le_iff (X := Y) hδ).mp le_rfl
  exact Nat.sInf_le ⟨K, hKM, hKC, hKdim, f ∘ g, hf_cont.comp hg,
    fun x x' hfg ↦ hdist x x' (hf_eps (g x) (g x') hfg)⟩

/-- **Lebesgue-number lower bound on `widthDim`**: $\mathcal{D}(\mathcal{U}) \le
\mathrm{Widim}_\lambda(X, d)$ for any Lebesgue number $\lambda > 0$ of $\mathcal{U}$. -/
theorem coverDeg_le_widthDim_of_lebesgue {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {𝒰 : Finset (Set X)} (h𝒰o : ∀ U ∈ 𝒰, IsOpen U) (h𝒰c : (⋃ U ∈ 𝒰, U) = univ)
    {lam : ℝ} (hlam : 0 < lam) (hleb : ∀ x : X, ∃ U ∈ 𝒰, ball x lam ⊆ U) :
    coverDeg 𝒰 ≤ widthDim X lam := by
  rcases isEmpty_or_nonempty X with hEmpty | hNe
  · simp
  · obtain ⟨x₀⟩ := hNe
    obtain ⟨U₀, hU₀, -⟩ := mem_iUnion₂.mp (h𝒰c ▸ mem_univ x₀)
    obtain ⟨K, hKM, hKC, hKdim, f, hf_cont, hf_eps⟩ := (widthDim_le_iff (X := X) hlam).mp le_rfl
    have hcomp : IsCoverCompatible 𝒰 f :=
      (isCoverCompatible_iff_forall_preimage_subset h𝒰o hf_cont).mpr fun p ↦ by
        rcases (f ⁻¹' {p}).eq_empty_or_nonempty with hemp | ⟨x₁, hx₁⟩
        · exact ⟨U₀, hU₀, hemp ▸ empty_subset _⟩
        · obtain ⟨U, hU, hball⟩ := hleb x₁
          exact ⟨U, hU, fun x hx ↦ hball (mem_ball.mpr (hf_eps x x₁ (hx.trans hx₁.symm)))⟩
    exact (coverDeg_le_iff_exists_compactMetric_isCoverCompatible h𝒰o h𝒰c).mpr
      ⟨K, hKM, hKC, hKdim, f, hf_cont, hcomp⟩

/-- **Mesh-size upper bound on `widthDim`**: $\mathrm{Widim}_\varepsilon(X, d) \le
\mathcal{D}(\mathcal{U})$ whenever `coverMesh 𝒰 < ε`. -/
theorem widthDim_le_coverDeg_of_coverMesh_lt {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {𝒰 : Finset (Set X)} (h𝒰o : ∀ U ∈ 𝒰, IsOpen U) (h𝒰c : (⋃ U ∈ 𝒰, U) = univ)
    {ε : ℝ} (hε : 0 < ε) (hmesh : coverMesh 𝒰 < ε) : widthDim X ε ≤ coverDeg 𝒰 := by
  obtain ⟨K, hKM, hKC, hKdim, f, hf_cont, hf_comp⟩ :=
    (coverDeg_le_iff_exists_compactMetric_isCoverCompatible h𝒰o h𝒰c).mp le_rfl
  exact (widthDim_le_iff (X := X) hε).mpr ⟨K, hKM, hKC, hKdim, f, hf_cont,
    isEpsFiberMap_of_isCoverCompatible_mesh_lt
      (fun _ _ ↦ isCompact_univ.isBounded.subset (subset_univ _)) hmesh hf_comp⟩

/-- If compact $X$ satisfies `HasCoveringDimLE X l`, then `widthDim X ε ≤ l`
for $\varepsilon > 0$. -/
theorem widthDim_le_of_hasCoveringDimLE {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {l : ℕ} (hdim : HasCoveringDimLE X l) {ε : ℝ} (hε : 0 < ε) : widthDim X ε ≤ l := by
  obtain ⟨𝒰, h𝒰o, h𝒰c, hmesh⟩ := exists_finset_openCover_mesh_lt (X := X) hε
  exact (widthDim_le_coverDeg_of_coverMesh_lt h𝒰o h𝒰c hε hmesh).trans
    (coverDeg_le_of_hasCoveringDimLE hdim h𝒰o h𝒰c)

/-- If every pair of points in $X$ lies at distance $< \varepsilon$, then `widthDim X ε = 0`. -/
theorem widthDim_eq_zero_of_diam_lt {X : Type*} [PseudoMetricSpace X] {ε : ℝ}
    (h : ∀ x y : X, dist x y < ε) : widthDim X ε = 0 :=
  Nat.eq_zero_of_le_zero <| Nat.sInf_le ⟨PUnit, inferInstance, inferInstance,
    hasCoveringDimLE_zero_of_subsingleton PUnit, fun _ ↦ PUnit.unit, continuous_const,
    fun x y _ ↦ h x y⟩

/-- Every compact discrete pseudometric space has `widthDim X ε = 0` for all $\varepsilon > 0$. -/
theorem widthDim_eq_zero_of_discreteTopology (X : Type*) [PseudoMetricSpace X] [CompactSpace X]
    [DiscreteTopology X] {ε : ℝ} (hε : 0 < ε) : widthDim X ε = 0 :=
  Nat.eq_zero_of_le_zero (widthDim_le_of_hasCoveringDimLE
    (hasCoveringDimLE_zero_of_discreteTopology X) hε)

private lemma eventually_coverDeg_le_widthDim {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {𝒰 : Finset (Set X)} (h𝒰o : ∀ U ∈ 𝒰, IsOpen U) (h𝒰c : (⋃ U ∈ 𝒰, U) = univ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), coverDeg 𝒰 ≤ widthDim X ε := by
  obtain ⟨lam, hlam, hleb⟩ := exists_lebesgue_number_of_finset h𝒰o h𝒰c
  exact Filter.eventually_of_mem (Ioo_mem_nhdsGT hlam) fun ε ⟨hε_pos, hε_lt⟩ ↦
    coverDeg_le_widthDim_of_lebesgue h𝒰o h𝒰c hε_pos fun x ↦
      let ⟨U, hU, hball⟩ := hleb x
      ⟨U, hU, (ball_subset_ball hε_lt.le).trans hball⟩

private lemma eventually_succ_le_widthDim_of_not_hasCoveringDimLE {X : Type*}
    [PseudoMetricSpace X] [CompactSpace X] {m : ℕ} (hm : ¬ HasCoveringDimLE X m) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), m + 1 ≤ widthDim X ε := by
  rw [hasCoveringDimLE_iff_forall_coverDeg_le] at hm
  push Not at hm
  obtain ⟨𝒰, h𝒰o, h𝒰c, hgt⟩ := hm
  exact (eventually_coverDeg_le_widthDim h𝒰o h𝒰c).mono fun _ h ↦ hgt.trans_le h

/-- **Small-scale characterization of covering dimension**: `HasCoveringDimLE X n` holds iff
`PaperLib.Metric.widthDim X ε ≤ n` eventually as $\varepsilon \to 0^+$. -/
theorem eventually_widthDim_le_iff_hasCoveringDimLE {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] {n : ℕ} :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), widthDim X ε ≤ n) ↔ HasCoveringDimLE X n := by
  refine ⟨fun hev ↦ hasCoveringDimLE_iff_forall_coverDeg_le.mpr fun 𝒰 h𝒰o h𝒰c ↦ ?_,
    fun hdim ↦ Filter.eventually_of_mem self_mem_nhdsWithin fun _ hε ↦
      widthDim_le_of_hasCoveringDimLE hdim hε⟩
  obtain ⟨_, hε_le, hcov⟩ := (hev.and (eventually_coverDeg_le_widthDim h𝒰o h𝒰c)).exists
  exact hcov.trans hε_le

/-- If `coveringDim X = n`, then `widthDim X ε = n` eventually as $\varepsilon \to 0^+$. -/
theorem eventually_widthDim_eq_of_coveringDim_eq {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {n : ℕ} (hdim : coveringDim X = n) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), widthDim X ε = n := by
  have hle : HasCoveringDimLE X n := coveringDim_le_iff.mp hdim.le
  rcases n with _ | m
  · exact Filter.eventually_of_mem self_mem_nhdsWithin fun _ hε ↦
      Nat.eq_zero_of_le_zero (widthDim_le_of_hasCoveringDimLE hle hε)
  · have hnot : ¬ HasCoveringDimLE X m := fun hm ↦ by
      have : coveringDim X ≤ m := coveringDim_le_iff.mpr hm
      rw [hdim] at this
      have hm' : m + 1 ≤ m := by exact_mod_cast this
      omega
    have hlower := eventually_succ_le_widthDim_of_not_hasCoveringDimLE hnot
    have hupper : ∀ᶠ ε in 𝓝[>] (0 : ℝ), widthDim X ε ≤ m + 1 :=
      Filter.eventually_of_mem self_mem_nhdsWithin fun _ hε ↦
        widthDim_le_of_hasCoveringDimLE hle hε
    exact (hlower.and hupper).mono fun _ ⟨hl, hu⟩ ↦ le_antisymm hu hl

/-- When `coveringDim X = n`, `PaperLib.Metric.widthDim X ε` converges to $n$
as $\varepsilon \to 0^+$. -/
theorem tendsto_widthDim_nhds_of_coveringDim_eq {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {n : ℕ} (hdim : coveringDim X = n) : Tendsto (fun ε ↦ widthDim X ε) (𝓝[>] (0 : ℝ)) (𝓝 n) :=
  tendsto_const_nhds.congr' ((eventually_widthDim_eq_of_coveringDim_eq hdim).mono fun _ h ↦ h.symm)

/-- When `coveringDim X = ⊤`, `PaperLib.Metric.widthDim X ε` diverges to $+\infty$
as $\varepsilon \to 0^+$. -/
theorem tendsto_widthDim_atTop_of_coveringDim_eq_top {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] (htop : coveringDim X = ⊤) :
    Tendsto (fun ε ↦ widthDim X ε) (𝓝[>] (0 : ℝ)) atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  rcases b with _ | m
  · exact Filter.Eventually.of_forall fun _ ↦ Nat.zero_le _
  · have hnot : ¬ HasCoveringDimLE X m := fun hm ↦
      coveringDim_eq_top_iff.mp htop hm.hasFiniteCoveringDim
    exact eventually_succ_le_widthDim_of_not_hasCoveringDimLE hnot

/-- **Exact supremum identity** $\sup_{\varepsilon > 0} \mathrm{Widim}_\varepsilon(X, d) = \dim(X)$
in `WithBot ℕ∞` for every nonempty compact pseudometric space $X$. -/
theorem iSup_widthDim_eq_coveringDim (X : Type*) [PseudoMetricSpace X] [CompactSpace X]
    [Nonempty X] :
    (⨆ ε : Ioi (0 : ℝ), ((widthDim X ε.val : ℕ) : WithBot ℕ∞)) = coveringDim X := by
  rcases hd : coveringDim X with _ | _ | n
  · exact absurd (coveringDim_eq_bot_iff.mp hd) (not_isEmpty_of_nonempty X)
  · refine eq_top_iff.mpr (le_of_forall_lt fun a ha ↦ ?_)
    rcases a with _ | _ | m
    · exact bot_lt_iff_ne_bot.mpr (ne_of_gt <| lt_of_lt_of_le (by simp)
        (le_iSup (fun ε : Ioi (0 : ℝ) ↦ ((widthDim X ε.val : ℕ) : WithBot ℕ∞)) ⟨1, zero_lt_one⟩))
    · exact False.elim (lt_irrefl _ ha)
    · obtain ⟨ε, hε_ge, hε_pos⟩ :=
        ((Filter.tendsto_atTop.mp (tendsto_widthDim_atTop_of_coveringDim_eq_top hd) (m + 1)).and
          self_mem_nhdsWithin).exists
      have hlt : ((m : ℕ) : WithBot ℕ∞) < ((widthDim X ε : ℕ) : WithBot ℕ∞) := by
        exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hε_ge
      exact hlt.trans_le (le_iSup (fun δ : Ioi (0 : ℝ) ↦ ((widthDim X δ.val : ℕ) : WithBot ℕ∞))
        ⟨ε, hε_pos⟩)
  · have hdn : coveringDim X = (n : WithBot ℕ∞) := hd
    change (⨆ ε : Ioi (0 : ℝ), ((widthDim X ε.val : ℕ) : WithBot ℕ∞)) = (n : WithBot ℕ∞)
    refine le_antisymm (iSup_le fun ε ↦ ?_) ?_
    · exact_mod_cast widthDim_le_of_hasCoveringDimLE (coveringDim_le_iff.mp hdn.le) ε.property
    · obtain ⟨ε, hε_eq, hε_pos⟩ :=
        ((eventually_widthDim_eq_of_coveringDim_eq hdn).and self_mem_nhdsWithin).exists
      rw [← hε_eq]
      exact le_iSup (fun δ : Ioi (0 : ℝ) ↦ ((widthDim X δ.val : ℕ) : WithBot ℕ∞)) ⟨ε, hε_pos⟩

end EpsEmbeddingAndWidim

/-! ### Section 3: Exact Evaluations on Concrete Spaces -/

section ConcreteEvaluations

/-- Zero-dimensional width-dimension evaluation on $\{0, 1\} \subseteq \mathbb{R}$. -/
theorem widthDim_twoPointReal_half : widthDim ({(0 : ℝ), 1} : Set ℝ) (1 / 2) = 0 := by
  have : CompactSpace ({(0 : ℝ), 1} : Set ℝ) :=
    isCompact_iff_compactSpace.mp ((finite_singleton (1 : ℝ)).insert 0).isCompact
  have : Finite ({(0 : ℝ), 1} : Set ℝ) := ((finite_singleton (1 : ℝ)).insert 0).to_subtype
  have : DiscreteTopology ({(0 : ℝ), 1} : Set ℝ) := Finite.instDiscreteTopology
  exact widthDim_eq_zero_of_discreteTopology _ (by norm_num)

private lemma hasCoveringDimLE_unitInterval_one : HasCoveringDimLE unitInterval 1 := by
  let e : unitInterval ≃ₜ Icc (0 : Fin 1 → ℝ) 1 :=
    { toFun := fun x ↦ ⟨fun _ ↦ x.val, fun _ ↦ x.property.1, fun _ ↦ x.property.2⟩
      invFun := fun y ↦ ⟨y.val 0, y.property.1 0, y.property.2 0⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun y ↦ Subtype.ext (funext fun i ↦ by fin_cases i; rfl)
      continuous_toFun := (continuous_pi fun _ ↦ continuous_subtypeVal).subtype_mk _
      continuous_invFun := ((continuous_apply 0).comp continuous_subtypeVal).subtype_mk _ }
  exact (e.hasCoveringDimLE 1).mpr (hasCoveringDimLE_unitCube_pi 1)

/-- Nontrivial width-dimension evaluation on `unitInterval`:
`PaperLib.Metric.widthDim unitInterval (1 / 2) = 1`. -/
theorem widthDim_unitInterval_half : widthDim unitInterval (1 / 2) = 1 := by
  refine le_antisymm
    (widthDim_le_of_hasCoveringDimLE hasCoveringDimLE_unitInterval_one (by norm_num)) ?_
  by_contra hlt
  have h0 : widthDim unitInterval (1 / 2) ≤ 0 := by omega
  obtain ⟨K, _, _, hKdim, f, hf_cont, hf_eps⟩ :=
    (widthDim_le_iff (X := unitInterval) (by norm_num)).mp h0
  have hrange_dim : HasCoveringDimLE (Set.range f) 0 :=
    (isCompact_range hf_cont).isClosed.hasCoveringDimLE hKdim
  have : PreconnectedSpace (Set.range f) := isPreconnected_iff_preconnectedSpace.mp
    (by simpa [← image_univ] using isPreconnected_univ.image f hf_cont.continuousOn)
  have hne : f 0 ≠ f 1 := fun heq ↦ by
    have hd : dist (0 : unitInterval) 1 < 1 / 2 := hf_eps 0 1 heq
    rw [Subtype.dist_eq, Real.dist_eq] at hd
    change |(0 : ℝ) - 1| < 1 / 2 at hd
    norm_num at hd
  have : Nontrivial (Set.range f) :=
    ⟨⟨⟨f 0, mem_range_self 0⟩, ⟨f 1, mem_range_self 1⟩, fun h ↦ hne (congr_arg Subtype.val h)⟩⟩
  exact not_hasCoveringDimLE_zero_of_preconnectedSpace hrange_dim

/-- Scale-dependence evaluation on `unitInterval`: `PaperLib.Metric.widthDim unitInterval 2 = 0`. -/
theorem widthDim_unitInterval_two : widthDim unitInterval 2 = 0 :=
  widthDim_eq_zero_of_diam_lt fun x y ↦ by
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    have hx := x.property
    have hy := y.property
    exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

/-- Exact asymptotic width-dimension evaluation on every $k$-dimensional unit cube $[0, 1]^k$. -/
theorem eventually_widthDim_unitCube_pi (k : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), widthDim (Icc (0 : Fin k → ℝ) 1) ε = k := by
  have : CompactSpace (Icc (0 : Fin k → ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact eventually_widthDim_eq_of_coveringDim_eq (coveringDim_unitCube_pi k)

end ConcreteEvaluations

end

end PaperLib.Metric
