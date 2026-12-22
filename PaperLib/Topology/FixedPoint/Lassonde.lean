module

public import PaperLib.Analysis.Normed.BestApproximation
public import PaperLib.Topology.FixedPoint.FanGlicksberg
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm

import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Lassonde's Kakutani-Factorizable Fixed-Point Theorem and Seminorm Metric Projections

This module develops two complementary components of set-valued fixed-point and approximation
theory:

1. **Correspondence composition, product upper hemicontinuity, and Lassonde's fixed-point
   theorems** (Lassonde, *J. Math. Anal. Appl.* 152 (1990), 46–60): defines the set-valued
   composition `correspondenceComp`, proves associativity, monotonicity, nonemptiness, compact-fiber
   preservation, and upper hemicontinuity preservation under composition and binary products with
   compact values (via Wallace's generalized tube lemma), establishes Lassonde's coupled two-stage,
   two-factor composite, and finite-cycle fixed-point theorems in Hausdorff locally convex real
   topological vector spaces alongside their finite-dimensional real normed specializations, and
   provides a parabolic-arc sharpness witness whose composite values fail to be convex.
2. **Seminorm metric projections on finite-dimensional real normed spaces** (Deutsch–Pollul–Singer,
   *Duke Math. J.* 40 (1973), 355–370): defines `Seminorm.projSet`, proves convexity of
   `p.projSet A z` for every convex `A : Set E` and arbitrary `p : Seminorm ℝ E`, bridges
   `(normSeminorm ℝ E).projSet` unconditionally to `NormedSpace.metricProjSet`, establishes
   norm-equivalence coercivity of definite seminorms in finite dimensions, proves closedness,
   compactness, nonemptiness, and global upper hemicontinuity of `p.projSet K` for compact
   `K : Set E`, and constructs an explicit multivalued planar $\ell^1$ metric projection onto the
   unit simplex segment in `Fin 2 → ℝ`.

## Main declarations

- `correspondenceComp`, `correspondenceComp_assoc`, `Set.Nonempty.correspondenceComp`,
  `IsCompact.correspondenceComp`, `UpperHemicontinuousOn.correspondenceComp`,
  `UpperHemicontinuous.correspondenceComp`: set-valued correspondence composition and its
  compactness and upper hemicontinuity permanence properties.
- `UpperHemicontinuousOn.prod_of_isCompact`, `UpperHemicontinuous.prod_of_isCompact`: binary
  Cartesian product preservation of upper hemicontinuity for compact-valued correspondences.
- `exists_coupled_kakutani_fixedPt_of_locallyConvexSpace`, `exists_coupled_kakutani_fixedPt`,
  `exists_fixedPt_correspondenceComp_of_locallyConvexSpace`, `exists_fixedPt_correspondenceComp`,
  `exists_chain_kakutani_fixedPt_of_locallyConvexSpace`, `exists_chain_kakutani_fixedPt`:
  Lassonde's coupled two-stage, two-factor, and finite-cycle fixed-point theorems.
- `not_convex_correspondenceComp_parabolicArc`, `exists_fixedPt_correspondenceComp_parabolicArc`:
  parabolic-arc sharpness witness for non-convex Kakutani-factorizable correspondences.
- `Seminorm.projSet`, `Seminorm.convex_projSet`, `Seminorm.eq_of_mem_projSet_of_mem`,
  `Seminorm.projSet_eq_singleton_of_mem`, `Seminorm.projSet_normSeminorm_eq_metricProjSet`:
  seminorm metric projection sets, convexity, definiteness uniqueness on the target set, and
  unconditional bridge to `NormedSpace.metricProjSet`.
- `Seminorm.exists_pos_mul_norm_le_of_eq_zero_imp`, `Seminorm.isClosed_projSet_of_isClosed`,
  `Seminorm.isCompact_projSet_of_isCompact`, `Seminorm.nonempty_projSet_of_isCompact`,
  `Seminorm.upperHemicontinuous_projSet_of_isCompact`,
  `Seminorm.upperHemicontinuousOn_projSet_of_isCompact`: finite-dimensional coercivity and
  Deutsch–Pollul–Singer topological regularity of seminorm metric projections.
- `Seminorm.l1PlanarSeminorm`, `Seminorm.projSet_l1PlanarSeminorm_zero_eq`,
  `Seminorm.fst_mem_projSet_l1PlanarSeminorm_zero`,
  `Seminorm.snd_mem_projSet_l1PlanarSeminorm_zero`,
  `Seminorm.nontrivial_projSet_l1PlanarSeminorm_zero`: multivalued planar $\ell^1$ projection
  witness onto the simplex segment in `Fin 2 → ℝ`.

## References

* Carlos Calderón, John Cotrina, *Remarks on projected solutions for generalized Nash games*,
  arXiv:2307.13171 (2023) (source licensed under CC0 1.0).
-/

public section

open Filter Set Topology

/-! ### 1. Composition and Binary Products of Upper Hemicontinuous Correspondences -/

section CorrespondenceComposition

/-- Composition $(G \circ F)(x) := \bigcup_{y \in F(x)} G(y)$ of two set-valued correspondences
$F : X \to \mathcal{P}(Y)$ and $G : Y \to \mathcal{P}(Z)$. -/
@[expose] def correspondenceComp {X Y Z : Type*} (G : Y → Set Z) (F : X → Set Y) (x : X) : Set Z :=
  ⋃ y ∈ F x, G y

/-- Definitional unfolding of `correspondenceComp`. -/
lemma correspondenceComp_def {X Y Z : Type*} (G : Y → Set Z) (F : X → Set Y) (x : X) :
    correspondenceComp G F x = ⋃ y ∈ F x, G y :=
  rfl

/-- Membership characterization for `correspondenceComp`: $z \in (G \circ F)(x)$ holds if and only
if there exists $y \in F(x)$ with $z \in G(y)$. -/
@[simp, grind =]
lemma mem_correspondenceComp_iff {X Y Z : Type*} {G : Y → Set Z} {F : X → Set Y}
    {x : X} {z : Z} :
    z ∈ correspondenceComp G F x ↔ ∃ y ∈ F x, z ∈ G y := by
  simp [correspondenceComp]

/-- Associativity of set-valued correspondence composition:
$H \circ (G \circ F) = (H \circ G) \circ F$. -/
lemma correspondenceComp_assoc {W X Y Z : Type*} (H : Y → Set Z) (G : X → Set Y)
    (F : W → Set X) :
    correspondenceComp H (correspondenceComp G F) =
      correspondenceComp (correspondenceComp H G) F := by
  ext w z
  simp only [mem_correspondenceComp_iff]
  exact ⟨fun ⟨y, ⟨x, hx, hy⟩, hz⟩ ↦ ⟨x, hx, y, hy, hz⟩,
    fun ⟨x, hx, y, hy, hz⟩ ↦ ⟨y, ⟨x, hx, hy⟩, hz⟩⟩

/-- Left monotonicity of `correspondenceComp`: if $G_1(y) \subseteq G_2(y)$ for every $y \in F(x)$,
then $(G_1 \circ F)(x) \subseteq (G_2 \circ F)(x)$. -/
lemma correspondenceComp_mono_left {X Y Z : Type*} {G₁ G₂ : Y → Set Z} {F : X → Set Y} {x : X}
    (hG : ∀ y ∈ F x, G₁ y ⊆ G₂ y) :
    correspondenceComp G₁ F x ⊆ correspondenceComp G₂ F x :=
  fun _ hz ↦
    let ⟨y, hy, hzG⟩ := mem_correspondenceComp_iff.mp hz
    mem_correspondenceComp_iff.mpr ⟨y, hy, hG y hy hzG⟩

/-- Right monotonicity of `correspondenceComp`: if $F_1(x) \subseteq F_2(x)$, then
$(G \circ F_1)(x) \subseteq (G \circ F_2)(x)$. -/
lemma correspondenceComp_mono_right {X Y Z : Type*} (G : Y → Set Z) {F₁ F₂ : X → Set Y} {x : X}
    (hF : F₁ x ⊆ F₂ x) :
    correspondenceComp G F₁ x ⊆ correspondenceComp G F₂ x :=
  fun _ hz ↦
    let ⟨y, hy, hzG⟩ := mem_correspondenceComp_iff.mp hz
    mem_correspondenceComp_iff.mpr ⟨y, hF hy, hzG⟩

/-- Joint monotonicity of `correspondenceComp` in both correspondence arguments. -/
lemma correspondenceComp_mono {X Y Z : Type*} {G₁ G₂ : Y → Set Z} {F₁ F₂ : X → Set Y} {x : X}
    (hG : ∀ y ∈ F₂ x, G₁ y ⊆ G₂ y) (hF : F₁ x ⊆ F₂ x) :
    correspondenceComp G₁ F₁ x ⊆ correspondenceComp G₂ F₂ x :=
  (correspondenceComp_mono_right G₁ hF).trans (correspondenceComp_mono_left hG)

/-- Target containment of `correspondenceComp`: if $F(x) \subseteq t$ and $G(y) \subseteq u$ for
every $y \in t$, then $(G \circ F)(x) \subseteq u$. -/
lemma correspondenceComp_subset {X Y Z : Type*} {G : Y → Set Z} {F : X → Set Y}
    {t : Set Y} {u : Set Z} {x : X} (hF : F x ⊆ t) (hG : ∀ y ∈ t, G y ⊆ u) :
    correspondenceComp G F x ⊆ u :=
  fun _ hz ↦
    let ⟨y, hy, hzG⟩ := mem_correspondenceComp_iff.mp hz
    hG y (hF hy) hzG

/-- Preservation of nonemptiness under `correspondenceComp`: if $F(x)$ is nonempty and $G(y)$ is
nonempty for every $y \in F(x)$, then $(G \circ F)(x)$ is nonempty. -/
lemma Set.Nonempty.correspondenceComp {X Y Z : Type*} {G : Y → Set Z} {F : X → Set Y} {x : X}
    (hF : (F x).Nonempty) (hG : ∀ y ∈ F x, (G y).Nonempty) :
    (correspondenceComp G F x).Nonempty := by
  rcases hF with ⟨y, hy⟩
  rcases hG y hy with ⟨z, hz⟩
  exact ⟨z, mem_correspondenceComp_iff.mpr ⟨y, hy, hz⟩⟩

/-- Compactness of composite correspondence fibers: if $F(x) \subseteq Y$ is compact,
$G : Y \to \mathcal{P}(Z)$ satisfies `UpperHemicontinuousOn` on $F(x)$, and $G(y) \subseteq Z$ is
compact for every $y \in F(x)$, then $(G \circ F)(x)$ is compact in $Z$. -/
theorem IsCompact.correspondenceComp {X Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {G : Y → Set Z} {F : X → Set Y} {x : X} (hF : IsCompact (F x))
    (hG_uhc : UpperHemicontinuousOn G (F x)) (hG_cpt : ∀ y ∈ F x, IsCompact (G y)) :
    IsCompact (correspondenceComp G F x) := by
  rw [isCompact_iff_finite_subcover]
  intro ι U hUo hcov
  classical
  have hsub_y : ∀ y : F x, ∃ J : Finset ι, ∃ V : Set Y,
      IsOpen V ∧ (y : Y) ∈ V ∧ ∀ y' ∈ F x, y' ∈ V → G y' ⊆ ⋃ i ∈ J, U i := by
    rintro ⟨y, hy⟩
    have hGy : G y ⊆ ⋃ i, U i :=
      fun z hz ↦ hcov (mem_correspondenceComp_iff.mpr ⟨y, hy, hz⟩)
    obtain ⟨J, hJ⟩ := isCompact_iff_finite_subcover.mp (hG_cpt y hy) U hUo hGy
    obtain ⟨V, hVo, hyV, hVsub⟩ := (upperHemicontinuousOn_iff_exists_open.mp hG_uhc)
      y hy (⋃ i ∈ J, U i) (isOpen_biUnion fun i _ ↦ hUo i) hJ
    exact ⟨J, V, hVo, hyV, hVsub⟩
  choose J V hVo hyV hVsub using hsub_y
  have hFcov : F x ⊆ ⋃ y : F x, V y := fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hyV ⟨y, hy⟩⟩
  obtain ⟨A, hAcov⟩ := isCompact_iff_finite_subcover.mp hF V hVo hFcov
  refine ⟨A.biUnion J, fun z hz ↦ ?_⟩
  rcases mem_correspondenceComp_iff.mp hz with ⟨y', hy'F, hzG⟩
  rcases Set.mem_iUnion₂.mp (hAcov hy'F) with ⟨y₀, hy₀A, hy'V⟩
  rcases Set.mem_iUnion₂.mp (hVsub y₀ y' hy'F hy'V hzG) with ⟨i, hiJ, hzU⟩
  exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_biUnion.mpr ⟨y₀, hy₀A, hiJ⟩, hzU⟩

/-- Preservation of `UpperHemicontinuousOn` under `correspondenceComp`: if $F$ is upper
hemicontinuous on $s \subseteq X$ with $F(x) \subseteq t \subseteq Y$ for every $x \in s$, and $G$
is upper hemicontinuous on $t$, then $G \circ F$ is upper hemicontinuous on $s$. -/
theorem UpperHemicontinuousOn.correspondenceComp {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {s : Set X} {t : Set Y} {G : Y → Set Z}
    {F : X → Set Y} (hG : UpperHemicontinuousOn G t) (hF : UpperHemicontinuousOn F s)
    (hFt : ∀ x ∈ s, F x ⊆ t) :
    UpperHemicontinuousOn (correspondenceComp G F) s := by
  rw [upperHemicontinuousOn_iff_exists_open]
  intro x hx U hUo hGFU
  let idx := {y : Y // y ∈ t ∧ G y ⊆ U}
  have hexV : ∀ y : idx, ∃ V : Set Y, IsOpen V ∧ y.val ∈ V ∧ ∀ y' ∈ t, y' ∈ V → G y' ⊆ U :=
    fun y ↦ (upperHemicontinuousOn_iff_exists_open.mp hG) y.val y.property.1 U hUo y.property.2
  choose V hVo hyV hVsub using hexV
  have hFW : F x ⊆ ⋃ y : idx, V y := fun y hyF ↦ by
    have hyt : y ∈ t := hFt x hx hyF
    have hGyU : G y ⊆ U :=
      fun z hz ↦ hGFU (mem_correspondenceComp_iff.mpr ⟨y, hyF, hz⟩)
    exact Set.mem_iUnion.mpr ⟨⟨y, hyt, hGyU⟩, hyV ⟨y, hyt, hGyU⟩⟩
  obtain ⟨O, hOo, hxO, hFO⟩ :=
    (upperHemicontinuousOn_iff_exists_open.mp hF) x hx (⋃ y : idx, V y) (isOpen_iUnion hVo) hFW
  refine ⟨O, hOo, hxO, fun x' hx's hx'O z hz ↦ ?_⟩
  rcases mem_correspondenceComp_iff.mp hz with ⟨y', hy'F, hzG⟩
  rcases Set.mem_iUnion.mp (hFO x' hx's hx'O hy'F) with ⟨y₀, hy'V⟩
  exact hVsub y₀ y' (hFt x' hx's hy'F) hy'V hzG

/-- Global preservation of `UpperHemicontinuous` under `correspondenceComp`. -/
theorem UpperHemicontinuous.correspondenceComp {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {G : Y → Set Z} {F : X → Set Y}
    (hG : UpperHemicontinuous G) (hF : UpperHemicontinuous F) :
    UpperHemicontinuous (correspondenceComp G F) := by
  rw [← upperHemicontinuousOn_univ_iff] at hG hF ⊢
  exact hG.correspondenceComp hF fun _ _ ↦ Set.subset_univ _

/-- Binary Cartesian product preservation of `UpperHemicontinuousOn` for compact-valued
correspondences (via Wallace's generalized tube lemma): if $F_1 : X \to \mathcal{P}(Y_1)$ and
$F_2 : X \to \mathcal{P}(Y_2)$ are upper hemicontinuous on $s \subseteq X$ and have compact values
$F_1(x)$ and $F_2(x)$ for every $x \in s$, then $x \mapsto F_1(x) \times F_2(x)$ is upper
hemicontinuous on $s$. -/
theorem UpperHemicontinuousOn.prod_of_isCompact {X Y₁ Y₂ : Type*} [TopologicalSpace X]
    [TopologicalSpace Y₁] [TopologicalSpace Y₂] {s : Set X} {F₁ : X → Set Y₁} {F₂ : X → Set Y₂}
    (hF₁ : UpperHemicontinuousOn F₁ s) (hF₂ : UpperHemicontinuousOn F₂ s)
    (hcpt₁ : ∀ x ∈ s, IsCompact (F₁ x)) (hcpt₂ : ∀ x ∈ s, IsCompact (F₂ x)) :
    UpperHemicontinuousOn (fun x ↦ F₁ x ×ˢ F₂ x) s := by
  rw [upperHemicontinuousOn_iff_forall_isOpen]
  intro x hx W hWo hsub
  obtain ⟨U₁, U₂, hU₁o, hU₂o, hF₁U₁, hF₂U₂, hprod⟩ :=
    generalized_tube_lemma (hcpt₁ x hx) (hcpt₂ x hx) hWo hsub
  exact ((hF₁.forall_isOpen x hx U₁ hU₁o hF₁U₁).and
    (hF₂.forall_isOpen x hx U₂ hU₂o hF₂U₂)).mono fun _ ⟨h₁, h₂⟩ ↦ (Set.prod_mono h₁ h₂).trans hprod

/-- Global binary Cartesian product preservation of `UpperHemicontinuous` for compact-valued
correspondences. -/
theorem UpperHemicontinuous.prod_of_isCompact {X Y₁ Y₂ : Type*} [TopologicalSpace X]
    [TopologicalSpace Y₁] [TopologicalSpace Y₂] {F₁ : X → Set Y₁} {F₂ : X → Set Y₂}
    (hF₁ : UpperHemicontinuous F₁) (hF₂ : UpperHemicontinuous F₂)
    (hcpt₁ : ∀ x, IsCompact (F₁ x)) (hcpt₂ : ∀ x, IsCompact (F₂ x)) :
    UpperHemicontinuous (fun x ↦ F₁ x ×ˢ F₂ x) := by
  rw [← upperHemicontinuousOn_univ_iff] at hF₁ hF₂ ⊢
  exact hF₁.prod_of_isCompact hF₂ (fun x _ ↦ hcpt₁ x) (fun x _ ↦ hcpt₂ x)

end CorrespondenceComposition

/-! ### 2. Lassonde's Coupled, Two-Factor, and Finite-Cycle Fixed-Point Theorems -/

section LassondeFixedPoint

private lemma hasClosedGraphOn_coupledProd {E₁ E₂ : Type*} [TopologicalSpace E₁] [T2Space E₁]
    [TopologicalSpace E₂] [T2Space E₂] {C : Set E₁} {D : Set E₂} {R : E₂ → Set E₁}
    {M : E₁ × E₂ → Set E₂} (hC_cpt : IsCompact C) (hD_cpt : IsCompact D)
    (hR_uhc : UpperHemicontinuousOn R D) (hR_closed : ∀ y ∈ D, IsClosed (R y))
    (hR_sub : ∀ y ∈ D, R y ⊆ C) (hM_uhc : UpperHemicontinuousOn M (C ×ˢ D))
    (hM_closed : ∀ p ∈ C ×ˢ D, IsClosed (M p)) (hM_sub : ∀ p ∈ C ×ˢ D, M p ⊆ D) :
    HasClosedGraphOn (C ×ˢ D) (fun p : E₁ × E₂ ↦ R p.2 ×ˢ M p) := by
  have hR_snd : UpperHemicontinuousOn (fun p : E₁ × E₂ ↦ R p.2) (C ×ˢ D) :=
    hR_uhc.comp continuous_snd.continuousOn (fun _ hp ↦ hp.2)
  have hR_cpt : ∀ p ∈ C ×ˢ D, IsCompact (R p.2) :=
    fun p hp ↦ hC_cpt.of_isClosed_subset (hR_closed p.2 hp.2) (hR_sub p.2 hp.2)
  have hM_cpt : ∀ p ∈ C ×ˢ D, IsCompact (M p) :=
    fun p hp ↦ hD_cpt.of_isClosed_subset (hM_closed p hp) (hM_sub p hp)
  have hΦ_uhc : UpperHemicontinuousOn (fun p : E₁ × E₂ ↦ R p.2 ×ˢ M p) (C ×ˢ D) :=
    hR_snd.prod_of_isCompact hM_uhc hR_cpt hM_cpt
  exact (hasClosedGraphOn_iff_upperHemicontinuousOn (hC_cpt.prod hD_cpt)
    (fun p hp ↦ Set.prod_mono (hR_sub p.2 hp.2) (hM_sub p hp))).mpr
    ⟨hΦ_uhc, fun p hp ↦ (hR_closed p.2 hp.2).prod (hM_closed p hp)⟩

private lemma hasClosedGraphOn_chainShift {m : ℕ} {E : Fin (m + 1) → Type*}
    [∀ i, TopologicalSpace (E i)] [∀ i, T2Space (E i)] {C : ∀ i, Set (E i)}
    {T : ∀ i, E i → Set (E (i + 1))} (hC_cpt : ∀ i, IsCompact (C i))
    (hT_uhc : ∀ i, UpperHemicontinuousOn (T i) (C i))
    (hT_closed : ∀ i, ∀ u ∈ C i, IsClosed (T i u))
    (hT_sub : ∀ i, ∀ u ∈ C i, T i u ⊆ C (i + 1)) :
    HasClosedGraphOn (Set.univ.pi C)
      (fun x : ∀ i, E i ↦ {y : ∀ i, E i | ∀ i, y (i + 1) ∈ T i (x i)}) := by
  let K : Set (∀ i, E i) := Set.univ.pi C
  have hΓ_closed : ∀ i : Fin (m + 1),
      IsClosed {q : C i × C (i + 1) | (q.2 : E (i + 1)) ∈ T i (q.1 : E i)} := fun i ↦
    isClosed_subspace_graph_of_upperHemicontinuousOn_of_isCompact (hT_uhc i)
      fun u hu ↦ (hC_cpt (i + 1)).of_isClosed_subset (hT_closed i u hu) (hT_sub i u hu)
  have heq : correspondenceSubspaceGraph K
      (fun x : ∀ i, E i ↦ {y : ∀ i, E i | ∀ i, y (i + 1) ∈ T i (x i)}) =
      ⋂ i : Fin (m + 1),
        (fun p : K × K ↦
          ((⟨p.1.val i, p.1.property i trivial⟩ : C i),
            (⟨p.2.val (i + 1), p.2.property (i + 1) trivial⟩ : C (i + 1)))) ⁻¹'
          {q : C i × C (i + 1) | (q.2 : E (i + 1)) ∈ T i (q.1 : E i)} := by
    ext p
    simp [K]
  rw [hasClosedGraphOn_iff, heq]
  refine isClosed_iInter fun i ↦ (hΓ_closed i).preimage ?_
  exact (((continuous_apply i).comp (continuous_subtypeVal.comp continuous_fst)).subtype_mk
    _).prodMk (((continuous_apply (i + 1)).comp
      (continuous_subtypeVal.comp continuous_snd)).subtype_mk _)

private lemma chainShift_nonempty {m : ℕ} {E : Fin (m + 1) → Type*} {C : ∀ i, Set (E i)}
    {T : ∀ i, E i → Set (E (i + 1))} (hT_ne : ∀ i, ∀ u ∈ C i, (T i u).Nonempty)
    {x : ∀ i, E i} (hx : x ∈ Set.univ.pi C) :
    ({y : ∀ i, E i | ∀ i, y (i + 1) ∈ T i (x i)}).Nonempty := by
  choose w hw using fun i ↦ hT_ne i (x i) (hx i trivial)
  refine ⟨Equiv.piCongrLeft E (Equiv.addRight (1 : Fin (m + 1))) w, fun i ↦ ?_⟩
  have heq : Equiv.piCongrLeft E (Equiv.addRight (1 : Fin (m + 1))) w (i + 1) = w i :=
    Equiv.piCongrLeft_apply_apply E (Equiv.addRight (1 : Fin (m + 1))) w i
  rw [heq]
  exact hw i

private lemma chainShift_subset {m : ℕ} {E : Fin (m + 1) → Type*} {C : ∀ i, Set (E i)}
    {T : ∀ i, E i → Set (E (i + 1))} (hT_sub : ∀ i, ∀ u ∈ C i, T i u ⊆ C (i + 1))
    {x : ∀ i, E i} (hx : x ∈ Set.univ.pi C) :
    {y : ∀ i, E i | ∀ i, y (i + 1) ∈ T i (x i)} ⊆ Set.univ.pi C := by
  intro y hy j _
  have hmem := hT_sub (j - 1) (x (j - 1)) (hx (j - 1) trivial) (hy (j - 1))
  rwa [sub_add_cancel] at hmem

/-- **Lassonde's Coupled Two-Stage Fixed-Point Theorem** (locally convex form): let $E_1$ and $E_2$
be Hausdorff locally convex real topological vector spaces, let $C \subseteq E_1$ and
$D \subseteq E_2$ be nonempty, compact, and convex over $\mathbb{R}$, let
$R : E_2 \to \mathcal{P}(E_1)$ be upper hemicontinuous on $D$ with closed, nonempty, convex values
contained in $C$, and let $M : E_1 \times E_2 \to \mathcal{P}(E_2)$ be upper hemicontinuous on
$C \times D$ with closed, nonempty, convex values contained in $D$. Then there exist $x \in C$ and
$y \in D$ such that $x \in R(y)$ and $y \in M(x, y)$. -/
theorem exists_coupled_kakutani_fixedPt_of_locallyConvexSpace {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [TopologicalSpace E₁] [IsTopologicalAddGroup E₁]
    [ContinuousSMul ℝ E₁] [LocallyConvexSpace ℝ E₁] [T2Space E₁]
    [AddCommGroup E₂] [Module ℝ E₂] [TopologicalSpace E₂] [IsTopologicalAddGroup E₂]
    [ContinuousSMul ℝ E₂] [LocallyConvexSpace ℝ E₂] [T2Space E₂]
    {C : Set E₁} {D : Set E₂} {R : E₂ → Set E₁} {M : E₁ × E₂ → Set E₂}
    (hC_ne : C.Nonempty) (hC_cpt : IsCompact C) (hC_conv : Convex ℝ C)
    (hD_ne : D.Nonempty) (hD_cpt : IsCompact D) (hD_conv : Convex ℝ D)
    (hR_uhc : UpperHemicontinuousOn R D) (hR_closed : ∀ y ∈ D, IsClosed (R y))
    (hR_ne : ∀ y ∈ D, (R y).Nonempty) (hR_conv : ∀ y ∈ D, Convex ℝ (R y))
    (hR_sub : ∀ y ∈ D, R y ⊆ C)
    (hM_uhc : UpperHemicontinuousOn M (C ×ˢ D))
    (hM_closed : ∀ p ∈ C ×ˢ D, IsClosed (M p))
    (hM_ne : ∀ p ∈ C ×ˢ D, (M p).Nonempty)
    (hM_conv : ∀ p ∈ C ×ˢ D, Convex ℝ (M p))
    (hM_sub : ∀ p ∈ C ×ˢ D, M p ⊆ D) :
    ∃ x ∈ C, ∃ y ∈ D, x ∈ R y ∧ y ∈ M (x, y) := by
  obtain ⟨⟨x, y⟩, hfp⟩ := exists_isKakutaniFixedPtOn_of_locallyConvexSpace
    (hC_ne.prod hD_ne) (hC_cpt.prod hD_cpt) (hC_conv.prod hD_conv)
    (hasClosedGraphOn_coupledProd hC_cpt hD_cpt hR_uhc hR_closed hR_sub hM_uhc hM_closed hM_sub)
    (fun p hp ↦ (hR_ne p.2 hp.2).prod (hM_ne p hp))
    (fun p hp ↦ (hR_conv p.2 hp.2).prod (hM_conv p hp))
    (fun p hp ↦ Set.prod_mono (hR_sub p.2 hp.2) (hM_sub p hp))
  exact ⟨x, hfp.mem.1, y, hfp.mem.2, hfp.mem_apply.1, hfp.mem_apply.2⟩

/-- **Lassonde's Coupled Two-Stage Fixed-Point Theorem** (finite-dimensional real normed space
form): let $E_1$ and $E_2$ be finite-dimensional real normed spaces, let $C \subseteq E_1$ and
$D \subseteq E_2$ be nonempty, compact, and convex over $\mathbb{R}$, let
$R : E_2 \to \mathcal{P}(E_1)$ be upper hemicontinuous on $D$ with closed, nonempty, convex values
contained in $C$, and let $M : E_1 \times E_2 \to \mathcal{P}(E_2)$ be upper hemicontinuous on
$C \times D$ with closed, nonempty, convex values contained in $D$. Then there exist $x \in C$ and
$y \in D$ such that $x \in R(y)$ and $y \in M(x, y)$. -/
theorem exists_coupled_kakutani_fixedPt {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {C : Set E₁} {D : Set E₂} {R : E₂ → Set E₁} {M : E₁ × E₂ → Set E₂}
    (hC_ne : C.Nonempty) (hC_cpt : IsCompact C) (hC_conv : Convex ℝ C)
    (hD_ne : D.Nonempty) (hD_cpt : IsCompact D) (hD_conv : Convex ℝ D)
    (hR_uhc : UpperHemicontinuousOn R D) (hR_closed : ∀ y ∈ D, IsClosed (R y))
    (hR_ne : ∀ y ∈ D, (R y).Nonempty) (hR_conv : ∀ y ∈ D, Convex ℝ (R y))
    (hR_sub : ∀ y ∈ D, R y ⊆ C)
    (hM_uhc : UpperHemicontinuousOn M (C ×ˢ D))
    (hM_closed : ∀ p ∈ C ×ˢ D, IsClosed (M p))
    (hM_ne : ∀ p ∈ C ×ˢ D, (M p).Nonempty)
    (hM_conv : ∀ p ∈ C ×ˢ D, Convex ℝ (M p))
    (hM_sub : ∀ p ∈ C ×ˢ D, M p ⊆ D) :
    ∃ x ∈ C, ∃ y ∈ D, x ∈ R y ∧ y ∈ M (x, y) := by
  obtain ⟨⟨x, y⟩, hfp⟩ := exists_isKakutaniFixedPtOn_of_isCompact_of_convex
    (hC_ne.prod hD_ne) (hC_cpt.prod hD_cpt) (hC_conv.prod hD_conv)
    (hasClosedGraphOn_coupledProd hC_cpt hD_cpt hR_uhc hR_closed hR_sub hM_uhc hM_closed hM_sub)
    (fun p hp ↦ (hR_ne p.2 hp.2).prod (hM_ne p hp))
    (fun p hp ↦ (hR_conv p.2 hp.2).prod (hM_conv p hp))
    (fun p hp ↦ Set.prod_mono (hR_sub p.2 hp.2) (hM_sub p hp))
  exact ⟨x, hfp.mem.1, y, hfp.mem.2, hfp.mem_apply.1, hfp.mem_apply.2⟩

/-- **Lassonde's Two-Factor Fixed-Point Theorem** (locally convex form): for nonempty compact
convex subsets $C \subseteq E_1$ and $D \subseteq E_2$ of Hausdorff locally convex real topological
vector spaces, if $F : E_1 \to \mathcal{P}(E_2)$ is upper hemicontinuous on $C$ with closed,
nonempty, convex values contained in $D$ and $G : E_2 \to \mathcal{P}(E_1)$ is upper hemicontinuous
on $D$ with closed, nonempty, convex values contained in $C$, then there exists $x \in C$ with
$x \in (G \circ F)(x)$. -/
theorem exists_fixedPt_correspondenceComp_of_locallyConvexSpace {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [TopologicalSpace E₁] [IsTopologicalAddGroup E₁]
    [ContinuousSMul ℝ E₁] [LocallyConvexSpace ℝ E₁] [T2Space E₁]
    [AddCommGroup E₂] [Module ℝ E₂] [TopologicalSpace E₂] [IsTopologicalAddGroup E₂]
    [ContinuousSMul ℝ E₂] [LocallyConvexSpace ℝ E₂] [T2Space E₂]
    {C : Set E₁} {D : Set E₂} {F : E₁ → Set E₂} {G : E₂ → Set E₁}
    (hC_ne : C.Nonempty) (hC_cpt : IsCompact C) (hC_conv : Convex ℝ C)
    (hD_ne : D.Nonempty) (hD_cpt : IsCompact D) (hD_conv : Convex ℝ D)
    (hF_uhc : UpperHemicontinuousOn F C) (hF_closed : ∀ x ∈ C, IsClosed (F x))
    (hF_ne : ∀ x ∈ C, (F x).Nonempty) (hF_conv : ∀ x ∈ C, Convex ℝ (F x))
    (hF_sub : ∀ x ∈ C, F x ⊆ D)
    (hG_uhc : UpperHemicontinuousOn G D) (hG_closed : ∀ y ∈ D, IsClosed (G y))
    (hG_ne : ∀ y ∈ D, (G y).Nonempty) (hG_conv : ∀ y ∈ D, Convex ℝ (G y))
    (hG_sub : ∀ y ∈ D, G y ⊆ C) :
    ∃ x ∈ C, x ∈ correspondenceComp G F x := by
  obtain ⟨x, hxC, y, _, hxG, hyF⟩ := exists_coupled_kakutani_fixedPt_of_locallyConvexSpace
    hC_ne hC_cpt hC_conv hD_ne hD_cpt hD_conv
    hG_uhc hG_closed hG_ne hG_conv hG_sub
    (hF_uhc.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1))
    (fun p hp ↦ hF_closed p.1 hp.1) (fun p hp ↦ hF_ne p.1 hp.1)
    (fun p hp ↦ hF_conv p.1 hp.1) (fun p hp ↦ hF_sub p.1 hp.1)
  exact ⟨x, hxC, mem_correspondenceComp_iff.mpr ⟨y, hyF, hxG⟩⟩

/-- **Lassonde's Two-Factor Fixed-Point Theorem** (finite-dimensional real normed space form): for
nonempty compact convex subsets $C \subseteq E_1$ and $D \subseteq E_2$ of finite-dimensional real
normed spaces, if $F : E_1 \to \mathcal{P}(E_2)$ is upper hemicontinuous on $C$ with closed,
nonempty, convex values contained in $D$ and $G : E_2 \to \mathcal{P}(E_1)$ is upper hemicontinuous
on $D$ with closed, nonempty, convex values contained in $C$, then there exists $x \in C$ with
$x \in (G \circ F)(x)$. -/
theorem exists_fixedPt_correspondenceComp {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {C : Set E₁} {D : Set E₂} {F : E₁ → Set E₂} {G : E₂ → Set E₁}
    (hC_ne : C.Nonempty) (hC_cpt : IsCompact C) (hC_conv : Convex ℝ C)
    (hD_ne : D.Nonempty) (hD_cpt : IsCompact D) (hD_conv : Convex ℝ D)
    (hF_uhc : UpperHemicontinuousOn F C) (hF_closed : ∀ x ∈ C, IsClosed (F x))
    (hF_ne : ∀ x ∈ C, (F x).Nonempty) (hF_conv : ∀ x ∈ C, Convex ℝ (F x))
    (hF_sub : ∀ x ∈ C, F x ⊆ D)
    (hG_uhc : UpperHemicontinuousOn G D) (hG_closed : ∀ y ∈ D, IsClosed (G y))
    (hG_ne : ∀ y ∈ D, (G y).Nonempty) (hG_conv : ∀ y ∈ D, Convex ℝ (G y))
    (hG_sub : ∀ y ∈ D, G y ⊆ C) :
    ∃ x ∈ C, x ∈ correspondenceComp G F x := by
  obtain ⟨x, hxC, y, _, hxG, hyF⟩ := exists_coupled_kakutani_fixedPt
    hC_ne hC_cpt hC_conv hD_ne hD_cpt hD_conv
    hG_uhc hG_closed hG_ne hG_conv hG_sub
    (hF_uhc.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1))
    (fun p hp ↦ hF_closed p.1 hp.1) (fun p hp ↦ hF_ne p.1 hp.1)
    (fun p hp ↦ hF_conv p.1 hp.1) (fun p hp ↦ hF_sub p.1 hp.1)
  exact ⟨x, hxC, mem_correspondenceComp_iff.mpr ⟨y, hyF, hxG⟩⟩

/-- **Lassonde's Finite-Cycle Fixed-Point Theorem** (locally convex form): let $m \in \mathbb{N}$,
let $(E_i)_{i \in \mathrm{Fin}(m + 1)}$ be a family of Hausdorff locally convex real topological
vector spaces, let $C_i \subseteq E_i$ be nonempty, compact, and convex over $\mathbb{R}$ for every
$i$, and let $T_i : E_i \to \mathcal{P}(E_{i+1})$ be upper hemicontinuous on $C_i$ with closed,
nonempty, convex values contained in $C_{i+1}$ (with index addition modulo $m + 1$). Then there
exists $x : \forall i,\, E_i$ such that $x_i \in C_i$ and $x_{i+1} \in T_i(x_i)$ for every $i$. -/
theorem exists_chain_kakutani_fixedPt_of_locallyConvexSpace {m : ℕ}
    {E : Fin (m + 1) → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, TopologicalSpace (E i)]
    [∀ i, IsTopologicalAddGroup (E i)] [∀ i, ContinuousSMul ℝ (E i)]
    [∀ i, LocallyConvexSpace ℝ (E i)] [∀ i, T2Space (E i)]
    {C : ∀ i, Set (E i)} {T : ∀ i, E i → Set (E (i + 1))}
    (hC_ne : ∀ i, (C i).Nonempty) (hC_cpt : ∀ i, IsCompact (C i))
    (hC_conv : ∀ i, Convex ℝ (C i))
    (hT_uhc : ∀ i, UpperHemicontinuousOn (T i) (C i))
    (hT_closed : ∀ i, ∀ u ∈ C i, IsClosed (T i u))
    (hT_ne : ∀ i, ∀ u ∈ C i, (T i u).Nonempty)
    (hT_conv : ∀ i, ∀ u ∈ C i, Convex ℝ (T i u))
    (hT_sub : ∀ i, ∀ u ∈ C i, T i u ⊆ C (i + 1)) :
    ∃ x : ∀ i, E i, (∀ i, x i ∈ C i) ∧ ∀ i, x (i + 1) ∈ T i (x i) := by
  obtain ⟨xStar, hfp⟩ := exists_isKakutaniFixedPtOn_of_locallyConvexSpace
    (Set.univ_pi_nonempty_iff.mpr hC_ne) (isCompact_univ_pi hC_cpt)
    (convex_pi fun i _ ↦ hC_conv i)
    (hasClosedGraphOn_chainShift hC_cpt hT_uhc hT_closed hT_sub)
    (fun _ hx ↦ chainShift_nonempty hT_ne hx)
    (fun x hx y₁ hy₁ y₂ hy₂ a b ha hb hab i ↦
      hT_conv i (x i) (hx i trivial) (hy₁ i) (hy₂ i) ha hb hab)
    (fun _ hx ↦ chainShift_subset hT_sub hx)
  exact ⟨xStar, fun i ↦ hfp.mem i trivial, hfp.mem_apply⟩

/-- **Lassonde's Finite-Cycle Fixed-Point Theorem** (finite-dimensional real normed space form):
for a cycle $(E_i)_{i \in \mathrm{Fin}(m + 1)}$ of finite-dimensional real normed spaces, nonempty
compact convex subsets $C_i \subseteq E_i$, and correspondences
$T_i : E_i \to \mathcal{P}(E_{i+1})$ that are upper hemicontinuous on $C_i$ with closed, nonempty,
convex values contained in $C_{i+1}$, there exists $x : \forall i,\, E_i$ such that $x_i \in C_i$
and $x_{i+1} \in T_i(x_i)$ for every $i$. -/
theorem exists_chain_kakutani_fixedPt {m : ℕ} {E : Fin (m + 1) → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    {C : ∀ i, Set (E i)} {T : ∀ i, E i → Set (E (i + 1))}
    (hC_ne : ∀ i, (C i).Nonempty) (hC_cpt : ∀ i, IsCompact (C i))
    (hC_conv : ∀ i, Convex ℝ (C i))
    (hT_uhc : ∀ i, UpperHemicontinuousOn (T i) (C i))
    (hT_closed : ∀ i, ∀ u ∈ C i, IsClosed (T i u))
    (hT_ne : ∀ i, ∀ u ∈ C i, (T i u).Nonempty)
    (hT_conv : ∀ i, ∀ u ∈ C i, Convex ℝ (T i u))
    (hT_sub : ∀ i, ∀ u ∈ C i, T i u ⊆ C (i + 1)) :
    ∃ x : ∀ i, E i, (∀ i, x i ∈ C i) ∧ ∀ i, x (i + 1) ∈ T i (x i) := by
  obtain ⟨xStar, hfp⟩ := exists_isKakutaniFixedPtOn_of_isCompact_of_convex
    (Set.univ_pi_nonempty_iff.mpr hC_ne) (isCompact_univ_pi hC_cpt)
    (convex_pi fun i _ ↦ hC_conv i)
    (hasClosedGraphOn_chainShift hC_cpt hT_uhc hT_closed hT_sub)
    (fun _ hx ↦ chainShift_nonempty hT_ne hx)
    (fun x hx y₁ hy₁ y₂ hy₂ a b ha hb hab i ↦
      hT_conv i (x i) (hx i trivial) (hy₁ i) (hy₂ i) ha hb hab)
    (fun _ hx ↦ chainShift_subset hT_sub hx)
  exact ⟨xStar, fun i ↦ hfp.mem i trivial, hfp.mem_apply⟩

/-- Sharpness witness for Lassonde's fixed-point theorem: for
$F : \mathbb{R} \times \mathbb{R} \to \mathcal{P}(\mathbb{R})$ given by $F(p) = [-1, 1]$ and
$G : \mathbb{R} \to \mathcal{P}(\mathbb{R} \times \mathbb{R})$ given by $G(t) = \{(t, t^2)\}$, the
composite value $(G \circ F)(0, 0)$ is the parabolic arc $\{(t, t^2) \mid t \in [-1, 1]\}$, which
fails to be convex over $\mathbb{R}$ because $(-1, 1)$ and $(1, 1)$ belong to it while their
midpoint $(0, 1)$ does not. -/
theorem not_convex_correspondenceComp_parabolicArc :
    ¬ Convex ℝ
      (correspondenceComp (fun t : ℝ ↦ {(t, t ^ 2)})
        (fun _ : ℝ × ℝ ↦ Set.Icc (-1 : ℝ) 1) (0, 0)) := by
  intro hconv
  have hmem_neg : ((-1 : ℝ), (1 : ℝ)) ∈
      correspondenceComp (fun t : ℝ ↦ {(t, t ^ 2)})
        (fun _ : ℝ × ℝ ↦ Set.Icc (-1 : ℝ) 1) (0, 0) :=
    mem_correspondenceComp_iff.mpr ⟨-1, by norm_num, by norm_num⟩
  have hmem_pos : ((1 : ℝ), (1 : ℝ)) ∈
      correspondenceComp (fun t : ℝ ↦ {(t, t ^ 2)})
        (fun _ : ℝ × ℝ ↦ Set.Icc (-1 : ℝ) 1) (0, 0) :=
    mem_correspondenceComp_iff.mpr ⟨1, by norm_num, by norm_num⟩
  have hmid := hconv hmem_neg hmem_pos (a := 1 / 2) (b := 1 / 2)
    (by positivity) (by positivity) (by norm_num)
  rcases mem_correspondenceComp_iff.mp hmid with ⟨t, _, ht⟩
  rw [Set.mem_singleton_iff, Prod.ext_iff] at ht
  rcases ht with ⟨ht1, ht2⟩
  norm_num [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] at ht1 ht2
  nlinarith

/-- On $C = [-1, 1] \times [0, 1] \subseteq \mathbb{R}^2$ and $D = [-1, 1] \subseteq \mathbb{R}$,
the correspondences $F(p) = [-1, 1]$ and $G(t) = \{(t, t^2)\}$ satisfy all hypotheses of
`exists_fixedPt_correspondenceComp` and hence admit a composite fixed point in $C$, even though
`not_convex_correspondenceComp_parabolicArc` shows that $(G \circ F)(0, 0)$ is not convex. -/
theorem exists_fixedPt_correspondenceComp_parabolicArc :
    let C : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
    let D : Set ℝ := Set.Icc (-1 : ℝ) 1
    let F : ℝ × ℝ → Set ℝ := fun _ ↦ Set.Icc (-1 : ℝ) 1
    let G : ℝ → Set (ℝ × ℝ) := fun t ↦ {(t, t ^ 2)}
    UpperHemicontinuousOn F C ∧ (∀ x ∈ C, IsClosed (F x)) ∧ (∀ x ∈ C, (F x).Nonempty) ∧
      (∀ x ∈ C, Convex ℝ (F x)) ∧ (∀ x ∈ C, F x ⊆ D) ∧
      UpperHemicontinuousOn G D ∧ (∀ t ∈ D, IsClosed (G t)) ∧ (∀ t ∈ D, (G t).Nonempty) ∧
      (∀ t ∈ D, Convex ℝ (G t)) ∧ (∀ t ∈ D, G t ⊆ C) ∧
      (∃ x ∈ C, x ∈ correspondenceComp G F x) := by
  intro C D F G
  have hC_ne : C.Nonempty :=
    (Set.nonempty_Icc.mpr (by norm_num)).prod (Set.nonempty_Icc.mpr (by norm_num))
  have hC_cpt : IsCompact C := isCompact_Icc.prod isCompact_Icc
  have hC_conv : Convex ℝ C := (convex_Icc (-1) 1).prod (convex_Icc 0 1)
  have hD_ne : D.Nonempty := Set.nonempty_Icc.mpr (by norm_num)
  have hD_cpt : IsCompact D := isCompact_Icc
  have hD_conv : Convex ℝ D := convex_Icc (-1) 1
  have hF_uhc : UpperHemicontinuousOn F C := UpperHemicontinuousOn.const
  have hF_closed : ∀ x ∈ C, IsClosed (F x) := fun _ _ ↦ isClosed_Icc
  have hF_ne : ∀ x ∈ C, (F x).Nonempty := fun _ _ ↦ hD_ne
  have hF_conv : ∀ x ∈ C, Convex ℝ (F x) := fun _ _ ↦ hD_conv
  have hF_sub : ∀ x ∈ C, F x ⊆ D := fun _ _ ↦ Subset.rfl
  have hG_uhc : UpperHemicontinuousOn G D :=
    (continuous_id.prodMk (continuous_pow 2)).continuousOn.upperHemicontinuousOn
  have hG_closed : ∀ t ∈ D, IsClosed (G t) := fun _ _ ↦ isClosed_singleton
  have hG_ne : ∀ t ∈ D, (G t).Nonempty := fun t _ ↦ Set.singleton_nonempty (t, t ^ 2)
  have hG_conv : ∀ t ∈ D, Convex ℝ (G t) := fun t _ ↦ convex_singleton (t, t ^ 2)
  have hG_sub : ∀ t ∈ D, G t ⊆ C := fun t ht ↦ by
    rw [Set.singleton_subset_iff]
    exact ⟨ht, sq_nonneg t, by nlinarith [ht.1, ht.2]⟩
  exact ⟨hF_uhc, hF_closed, hF_ne, hF_conv, hF_sub, hG_uhc, hG_closed, hG_ne, hG_conv, hG_sub,
    exists_fixedPt_correspondenceComp hC_ne hC_cpt hC_conv hD_ne hD_cpt hD_conv
      hF_uhc hF_closed hF_ne hF_conv hF_sub hG_uhc hG_closed hG_ne hG_conv hG_sub⟩

end LassondeFixedPoint

/-! ### 3. Seminorm Metric Projections on Finite-Dimensional Real Normed Spaces -/

namespace Seminorm

section AlgebraicAndConvexity

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The **seminorm metric projection set** $P_{p, A}(z) := \{w \in A \mid \forall x \in A,\,
p(z - w) \le p(z - x)\}$ of a point $z \in E$ onto a subset $A \subseteq E$ with respect to a real
seminorm $p : \mathrm{Seminorm}\;\mathbb{R}\;E$. -/
@[expose] def projSet (p : Seminorm ℝ E) (A : Set E) (z : E) : Set E :=
  {w ∈ A | ∀ x ∈ A, p (z - w) ≤ p (z - x)}

/-- Definitional unfolding of `Seminorm.projSet`. -/
lemma projSet_def (p : Seminorm ℝ E) (A : Set E) (z : E) :
    p.projSet A z = {w ∈ A | ∀ x ∈ A, p (z - w) ≤ p (z - x)} :=
  rfl

/-- Membership characterization for `Seminorm.projSet`. -/
@[simp, grind =]
lemma mem_projSet_iff {p : Seminorm ℝ E} {A : Set E} {z w : E} :
    w ∈ p.projSet A z ↔ w ∈ A ∧ ∀ x ∈ A, p (z - w) ≤ p (z - x) :=
  Iff.rfl

/-- Every element of `p.projSet A z` belongs to `A`. -/
lemma projSet_subset (p : Seminorm ℝ E) (A : Set E) (z : E) :
    p.projSet A z ⊆ A :=
  fun _ hw ↦ hw.1

/-- At any point $z \in A$, $z$ belongs to `p.projSet A z`. -/
lemma self_mem_projSet (p : Seminorm ℝ E) {A : Set E} {z : E} (hz : z ∈ A) :
    z ∈ p.projSet A z :=
  ⟨hz, fun x _ ↦ by rw [sub_self, map_zero]; exact apply_nonneg p (z - x)⟩

/-- The seminorm metric projection set onto the empty set is empty. -/
@[simp, grind =]
lemma projSet_empty (p : Seminorm ℝ E) (z : E) :
    p.projSet ∅ z = ∅ := by
  ext
  simp

/-- For any real seminorm $p$ on $E$ and any convex subset $A \subseteq E$, the projection set
`p.projSet A z` is convex over $\mathbb{R}$ for every $z \in E$. -/
theorem convex_projSet (p : Seminorm ℝ E) {A : Set E} (hA : Convex ℝ A) (z : E) :
    Convex ℝ (p.projSet A z) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  rw [mem_projSet_iff] at hw₁ hw₂ ⊢
  refine ⟨hA hw₁.1 hw₂.1 ha hb hab, fun x hx ↦ ?_⟩
  have hdecomp : z - (a • w₁ + b • w₂) = a • (z - w₁) + b • (z - w₂) := by
    calc
      z - (a • w₁ + b • w₂) = (a + b) • z - (a • w₁ + b • w₂) := by rw [hab, one_smul]
      _ = a • (z - w₁) + b • (z - w₂) := by
        rw [add_smul, smul_sub, smul_sub]
        abel
  calc
    p (z - (a • w₁ + b • w₂)) = p (a • (z - w₁) + b • (z - w₂)) := by rw [hdecomp]
    _ ≤ p (a • (z - w₁)) + p (b • (z - w₂)) := map_add_le_add p _ _
    _ = a * p (z - w₁) + b * p (z - w₂) := by
      rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * p (z - x) + b * p (z - x) := by
      gcongr
      · exact hw₁.2 x hx
      · exact hw₂.2 x hx
    _ = p (z - x) := by rw [← add_mul, hab, one_mul]

/-- If $p$ is definite ($p(v) = 0 \implies v = 0$) and $z \in A$, then $z$ is the unique element of
`p.projSet A z`. -/
theorem eq_of_mem_projSet_of_mem {p : Seminorm ℝ E} {A : Set E} {z w : E}
    (hz : z ∈ A) (hw : w ∈ p.projSet A z) (hp : ∀ v, p v = 0 → v = 0) :
    w = z := by
  have hle : p (z - w) ≤ 0 := by
    simpa only [sub_self, map_zero] using hw.2 z hz
  have h0 : p (z - w) = 0 := le_antisymm hle (apply_nonneg p (z - w))
  exact (sub_eq_zero.mp (hp (z - w) h0)).symm

/-- If $p$ is definite ($p(v) = 0 \implies v = 0$) and $z \in A$, then `p.projSet A z = {z}`. -/
theorem projSet_eq_singleton_of_mem {p : Seminorm ℝ E} {A : Set E} {z : E}
    (hz : z ∈ A) (hp : ∀ v, p v = 0 → v = 0) :
    p.projSet A z = {z} := by
  ext w
  refine ⟨fun hw ↦ Set.mem_singleton_iff.mpr (eq_of_mem_projSet_of_mem hz hw hp), ?_⟩
  rintro rfl
  exact p.self_mem_projSet hz

end AlgebraicAndConvexity

section NormBridge

/-- Unconditional bridge to `NormedSpace.metricProjSet`: on any real seminormed space $E$,
`(normSeminorm ℝ E).projSet A z = NormedSpace.metricProjSet A z` for every subset $A \subseteq E$
(both empty and nonempty) and every $z \in E$. -/
theorem projSet_normSeminorm_eq_metricProjSet {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (A : Set E) (z : E) :
    (normSeminorm ℝ E).projSet A z = NormedSpace.metricProjSet A z := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · rw [projSet_empty, NormedSpace.metricProjSet_empty]
  · ext w
    rw [mem_projSet_iff, NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le hne]
    simp only [coe_normSeminorm]

end NormBridge

section FiniteDimensionalRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Norm-equivalence lower bound for a definite seminorm on a finite-dimensional real normed space:
if $p(x) = 0 \implies x = 0$ for all $x \in E$, then there exists $c > 0$ such that
$c \|x\| \le p(x)$ for every $x \in E$. -/
theorem exists_pos_mul_norm_le_of_eq_zero_imp (p : Seminorm ℝ E)
    (hp : ∀ x, p x = 0 → x = 0) :
    ∃ c > 0, ∀ x : E, c * ‖x‖ ≤ p x := by
  rcases subsingleton_or_nontrivial E with hsub | _
  · refine ⟨1, one_pos, fun x ↦ ?_⟩
    rw [Subsingleton.elim x 0, norm_zero, mul_zero, map_zero]
  · have hS_cpt : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere 0 1
    have hS_ne : (Metric.sphere (0 : E) 1).Nonempty :=
      NormedSpace.sphere_nonempty.mpr zero_le_one
    obtain ⟨x₀, hx₀S, hx₀_min⟩ :=
      hS_cpt.exists_isMinOn hS_ne p.continuous_of_finiteDimensional.continuousOn
    have hx₀_pos : 0 < p x₀ := lt_of_le_of_ne (apply_nonneg p x₀) fun h0 ↦ by
      have hx0 : x₀ = 0 := hp x₀ h0.symm
      simpa [hx0] using mem_sphere_zero_iff_norm.mp hx₀S
    refine ⟨p x₀, hx₀_pos, fun x ↦ ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hmem : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
      have hmin : p x₀ ≤ ‖x‖⁻¹ * p x := by
        simpa [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le)] using
          hx₀_min hmem
      calc
        p x₀ * ‖x‖ ≤ (‖x‖⁻¹ * p x) * ‖x‖ := by gcongr
        _ = p x * (‖x‖⁻¹ * ‖x‖) := by ring
        _ = p x := by rw [inv_mul_cancel₀ hx_pos.ne', mul_one]

/-- Deutsch–Pollul–Singer closed-fiber property: on a finite-dimensional real normed space $E$, if
$K \subseteq E$ is closed, then `p.projSet K z` is closed in $E$ for every $z \in E$. -/
theorem isClosed_projSet_of_isClosed (p : Seminorm ℝ E) {K : Set E} (hK : IsClosed K) (z : E) :
    IsClosed (p.projSet K z) := by
  have heq : p.projSet K z = K ∩ ⋂ x ∈ K, {w : E | p (z - w) ≤ p (z - x)} := by
    ext w
    simp [mem_projSet_iff]
  rw [heq]
  exact hK.inter (isClosed_biInter fun x _ ↦ isClosed_le
    (p.continuous_of_finiteDimensional.comp (continuous_const.sub continuous_id))
    continuous_const)

/-- Deutsch–Pollul–Singer compact-fiber property: on a finite-dimensional real normed space $E$, if
$K \subseteq E$ is compact, then `p.projSet K z` is compact in $E$ for every $z \in E$. -/
theorem isCompact_projSet_of_isCompact (p : Seminorm ℝ E) {K : Set E} (hK : IsCompact K) (z : E) :
    IsCompact (p.projSet K z) :=
  hK.of_isClosed_subset (p.isClosed_projSet_of_isClosed hK.isClosed z) (p.projSet_subset K z)

/-- Deutsch–Pollul–Singer nonemptiness property: on a finite-dimensional real normed space $E$, if
$K \subseteq E$ is nonempty and compact, then `p.projSet K z` is nonempty for every $z \in E$. -/
theorem nonempty_projSet_of_isCompact (p : Seminorm ℝ E) {K : Set E} (hne : K.Nonempty)
    (hK : IsCompact K) (z : E) :
    (p.projSet K z).Nonempty := by
  have hcont : ContinuousOn (fun x : E ↦ p (z - x)) K :=
    (p.continuous_of_finiteDimensional.comp (continuous_const.sub continuous_id)).continuousOn
  obtain ⟨w, hwK, hw_min⟩ := hK.exists_isMinOn hne hcont
  exact ⟨w, mem_projSet_iff.mpr ⟨hwK, fun x hx ↦ hw_min hx⟩⟩

/-- **Deutsch–Pollul–Singer Upper Hemicontinuity Theorem**: on a finite-dimensional real normed
space $E$, for every seminorm $p$ on $E$ and every compact subset $K \subseteq E$, the seminorm
metric projection correspondence `p.projSet K` is globally upper hemicontinuous on $E$. -/
theorem upperHemicontinuous_projSet_of_isCompact (p : Seminorm ℝ E) {K : Set E}
    (hK : IsCompact K) :
    UpperHemicontinuous (p.projSet K) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let Γ : Set (E × K) := {q : E × K | (q.2 : E) ∈ p.projSet K q.1}
  have hΓ_eq : Γ = ⋂ x ∈ K, {q : E × K | p (q.1 - (q.2 : E)) ≤ p (q.1 - x)} := by
    ext ⟨z, ⟨w, hwK⟩⟩
    simp [Γ, mem_projSet_iff]
  have hΓ_closed : IsClosed Γ := by
    rw [hΓ_eq]
    refine isClosed_biInter fun x _ ↦ isClosed_le ?_ ?_
    · exact p.continuous_of_finiteDimensional.comp
        (continuous_fst.sub (continuous_subtypeVal.comp continuous_snd))
    · exact p.continuous_of_finiteDimensional.comp (continuous_fst.sub continuous_const)
  rw [upperHemicontinuous_iff_isOpen_preimage_Iic]
  intro U hUo
  rw [← isClosed_compl_iff]
  have hbad_eq : ((p.projSet K) ⁻¹' Set.Iic U)ᶜ =
      Prod.fst '' (Γ ∩ {q : E × K | (q.2 : E) ∉ U}) := by
    ext z
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_Iic, Set.not_subset, Set.mem_image,
      Prod.exists, Subtype.exists]
    refine ⟨fun ⟨w, hwP, hwU⟩ ↦ ⟨z, w, hwP.1, ⟨hwP, hwU⟩, rfl⟩, ?_⟩
    rintro ⟨_, w, _, ⟨hwP, hwU⟩, rfl⟩
    exact ⟨w, hwP, hwU⟩
  rw [hbad_eq]
  exact isClosedMap_fst_of_compactSpace _
    (hΓ_closed.inter (hUo.isClosed_compl.preimage (continuous_subtypeVal.comp continuous_snd)))

/-- Restriction of `upperHemicontinuous_projSet_of_isCompact` to any subset $s \subseteq E$. -/
theorem upperHemicontinuousOn_projSet_of_isCompact (p : Seminorm ℝ E) {K s : Set E}
    (hK : IsCompact K) :
    UpperHemicontinuousOn (p.projSet K) s :=
  (p.upperHemicontinuous_projSet_of_isCompact hK).upperHemicontinuousOn s

end FiniteDimensionalRegularity

section PlanarL1MultivaluedWitness

/-- The planar $\ell^1$ seminorm $p_1(x) = |x_0| + |x_1|$ on `Fin 2 → ℝ`. -/
@[expose] def l1PlanarSeminorm : Seminorm ℝ (Fin 2 → ℝ) :=
  Seminorm.of (fun x : Fin 2 → ℝ ↦ |x 0| + |x 1|)
    (fun x y ↦ by
      simp only [Pi.add_apply]
      linarith [abs_add_le (x 0) (y 0), abs_add_le (x 1) (y 1)])
    (fun a x ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, Real.norm_eq_abs, mul_add])

/-- Definitional coercion formula for `Seminorm.l1PlanarSeminorm`. -/
lemma l1PlanarSeminorm_def :
    ⇑l1PlanarSeminorm = fun x : Fin 2 → ℝ ↦ |x 0| + |x 1| :=
  rfl

/-- Pointwise evaluation formula for `Seminorm.l1PlanarSeminorm`. -/
@[simp, grind =]
lemma l1PlanarSeminorm_apply (x : Fin 2 → ℝ) :
    l1PlanarSeminorm x = |x 0| + |x 1| :=
  rfl

/-- Under `l1PlanarSeminorm`, the metric projection of `0 : Fin 2 → ℝ` onto the unit simplex
segment `{x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 = 1}` equals the entire segment. -/
theorem projSet_l1PlanarSeminorm_zero_eq :
    l1PlanarSeminorm.projSet {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 = 1} 0 =
      {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 = 1} := by
  refine Subset.antisymm (l1PlanarSeminorm.projSet_subset _ 0) fun w hw ↦ ?_
  rw [mem_projSet_iff]
  refine ⟨hw, fun x hx ↦ ?_⟩
  have hw_eval : l1PlanarSeminorm (0 - w) = 1 := by
    simp only [zero_sub, l1PlanarSeminorm_apply, Pi.neg_apply, abs_neg, abs_of_nonneg hw.1,
      abs_of_nonneg hw.2.1, hw.2.2]
  have hx_eval : l1PlanarSeminorm (0 - x) = 1 := by
    simp only [zero_sub, l1PlanarSeminorm_apply, Pi.neg_apply, abs_neg, abs_of_nonneg hx.1,
      abs_of_nonneg hx.2.1, hx.2.2]
  rw [hw_eval, hx_eval]

/-- The first standard basis vector `![1, 0]` belongs to the `l1PlanarSeminorm` metric projection
of `0` onto the unit simplex segment. -/
theorem fst_mem_projSet_l1PlanarSeminorm_zero :
    ![(1 : ℝ), 0] ∈
      l1PlanarSeminorm.projSet {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 = 1} 0 := by
  rw [projSet_l1PlanarSeminorm_zero_eq]
  simp

/-- The second standard basis vector `![0, 1]` belongs to the `l1PlanarSeminorm` metric projection
of `0` onto the unit simplex segment. -/
theorem snd_mem_projSet_l1PlanarSeminorm_zero :
    ![(0 : ℝ), 1] ∈
      l1PlanarSeminorm.projSet {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 = 1} 0 := by
  rw [projSet_l1PlanarSeminorm_zero_eq]
  simp

/-- Genuine multivaluedness of `Seminorm.projSet`: the `l1PlanarSeminorm` metric projection of `0`
onto the unit simplex segment contains at least two distinct elements (`![1, 0]` and `![0, 1]`). -/
theorem nontrivial_projSet_l1PlanarSeminorm_zero :
    (l1PlanarSeminorm.projSet
      {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 = 1} 0).Nontrivial := by
  refine ⟨![(1 : ℝ), 0], fst_mem_projSet_l1PlanarSeminorm_zero,
    ![(0 : ℝ), 1], snd_mem_projSet_l1PlanarSeminorm_zero, fun h ↦ ?_⟩
  have h0 : (![(1 : ℝ), 0] : Fin 2 → ℝ) 0 = (![(0 : ℝ), 1] : Fin 2 → ℝ) 0 := congrFun h 0
  norm_num at h0

end PlanarL1MultivaluedWitness

end Seminorm
