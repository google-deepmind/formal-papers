module

public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Closed-Graph Correspondences, Berge Regularity, and Kakutani's Fixed-Point Theorem

This module develops closed-graph set-valued correspondences, Berge parametric maximizer
regularity, and Kakutani's fixed-point theorem in finite-dimensional real normed spaces:

- Restricted correspondence graphs (`GameTheory.correspondenceGraph`) and subspace closed-graph
  regularity (`GameTheory.HasClosedGraphOn`), equivalence with ambient closedness on closed
  domains and codomains (`GameTheory.hasClosedGraphOn_iff_isClosed_correspondenceGraph`), and
  closure under arbitrary products (`GameTheory.HasClosedGraphOn.pi`), binary products
  (`GameTheory.HasClosedGraphOn.prod`), and continuous precomposition
  (`GameTheory.HasClosedGraphOn.comp_continuousOn`).
- Parametric maximizer correspondences (`GameTheory.argmaxOn`) and Berge regularity properties:
  closed-graph regularity under joint continuity (`GameTheory.hasClosedGraphOn_argmaxOn`),
  nonemptiness (`GameTheory.nonempty_argmaxOn`), compactness (`GameTheory.isCompact_argmaxOn`),
  and convexity under quasiconcavity (`GameTheory.convex_argmaxOn`).
- Kakutani's fixed-point theorem in both intersected-value form
  (`GameTheory.kakutani_fixed_point_inter`) and self-correspondence form
  (`GameTheory.kakutani_fixed_point`), proved via tent-function partitions of unity, Brouwer's
  fixed-point theorem (`TauCeti.brouwerFixedPoint_compactConvex`), and Carathéodory convex-hull
  parametrization.
- Nontrivial separation and non-vacuity witnesses on $[-1, 1] \subseteq \mathbb{R}$ demonstrating
  the necessity of convex values (`GameTheory.exists_closedGraph_nonconvex_no_fixed_point`), the
  necessity of a closed graph (`GameTheory.exists_convex_not_closedGraph_no_fixed_point`), and
  genuinely set-valued applicability (`GameTheory.exists_setValued_kakutani_fixed_point`).

## Main declarations

- `GameTheory.correspondenceGraph`, `GameTheory.HasClosedGraphOn`: restricted correspondence
  graphs and closed-graph regularity in product subspace topology.
- `GameTheory.hasClosedGraphOn_iff_isClosed_correspondenceGraph`,
  `GameTheory.HasClosedGraphOn.pi`, `GameTheory.HasClosedGraphOn.prod`,
  `GameTheory.HasClosedGraphOn.comp_continuousOn`: ambient closedness characterization and
  structural closure operations for closed-graph correspondences.
- `GameTheory.argmaxOn`, `GameTheory.hasClosedGraphOn_argmaxOn`,
  `GameTheory.nonempty_argmaxOn`, `GameTheory.isCompact_argmaxOn`,
  `GameTheory.convex_argmaxOn`: parametric maximizer correspondence and Berge regularity lemmas.
- `GameTheory.kakutani_fixed_point_inter`, `GameTheory.kakutani_fixed_point`: Kakutani's
  fixed-point theorem on nonempty compact convex subsets of finite-dimensional real normed spaces.
- `GameTheory.nonconvexStepCorrespondence`, `GameTheory.openGraphStepCorrespondence`,
  `GameTheory.affineIntervalCorrespondence`, `GameTheory.thickSignCorrespondence`,
  `GameTheory.exists_closedGraph_nonconvex_no_fixed_point`,
  `GameTheory.exists_convex_not_closedGraph_no_fixed_point`,
  `GameTheory.exists_setValued_kakutani_fixed_point`: sharpness and non-vacuity witnesses on
  $[-1, 1]$.

## References

* Vladimir I. Danilov, Alexander V. Karzanov, *Stable and metastable contract networks*,
  arXiv:2202.13089 (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Function Metric Set Topology

namespace GameTheory

/-! ### Correspondences and closed graphs -/

section CorrespondenceGraph

/-- The graph of a correspondence $F : E \to \mathcal{P}(E')$ restricted to domain $X \subseteq E$
and codomain $Y \subseteq E'$, consisting of all pairs $(x, y) \in X \times Y$ with $y \in F(x)$. -/
def correspondenceGraph {E E' : Type*} (X : Set E) (Y : Set E') (F : E → Set E') : Set (E × E') :=
  {p : E × E' | p.1 ∈ X ∧ p.2 ∈ Y ∧ p.2 ∈ F p.1}

/-- Definitional equality for `correspondenceGraph`. -/
lemma correspondenceGraph_def {E E' : Type*} (X : Set E) (Y : Set E') (F : E → Set E') :
    correspondenceGraph X Y F = {p : E × E' | p.1 ∈ X ∧ p.2 ∈ Y ∧ p.2 ∈ F p.1} :=
  rfl

/-- Membership characterization for `correspondenceGraph`. -/
@[simp, grind =]
lemma mem_correspondenceGraph_iff {E E' : Type*} {X : Set E} {Y : Set E'} {F : E → Set E'}
    {p : E × E'} :
    p ∈ correspondenceGraph X Y F ↔ p.1 ∈ X ∧ p.2 ∈ Y ∧ p.2 ∈ F p.1 :=
  Iff.rfl

/-- A correspondence $F : E \to \mathcal{P}(E')$ has a closed graph on $X \times Y$ if the set of
pairs $(x, y) \in X \times Y$ satisfying $y \in F(x)$ is closed in the product subspace topology
on $X \times Y$. -/
def HasClosedGraphOn {E E' : Type*} [TopologicalSpace E] [TopologicalSpace E']
    (X : Set E) (Y : Set E') (F : E → Set E') : Prop :=
  IsClosed {p : ↥X × ↥Y | (p.2 : E') ∈ F (p.1 : E)}

/-- Definitional equality for `HasClosedGraphOn`. -/
lemma hasClosedGraphOn_def {E E' : Type*} [TopologicalSpace E] [TopologicalSpace E']
    (X : Set E) (Y : Set E') (F : E → Set E') :
    HasClosedGraphOn X Y F = IsClosed {p : ↥X × ↥Y | (p.2 : E') ∈ F (p.1 : E)} :=
  rfl

/-- Unfolding equivalence characterizing `HasClosedGraphOn`. -/
@[simp, grind =]
lemma hasClosedGraphOn_iff {E E' : Type*} [TopologicalSpace E] [TopologicalSpace E']
    {X : Set E} {Y : Set E'} {F : E → Set E'} :
    HasClosedGraphOn X Y F ↔ IsClosed {p : ↥X × ↥Y | (p.2 : E') ∈ F (p.1 : E)} :=
  Iff.rfl

/-- When both $X \subseteq E$ and $Y \subseteq E'$ are closed in the ambient spaces, closedness of
the graph of $F$ in the subspace topology on $X \times Y$ is equivalent to ambient closedness of
`correspondenceGraph X Y F` in $E \times E'$. -/
theorem hasClosedGraphOn_iff_isClosed_correspondenceGraph {E E' : Type*}
    [TopologicalSpace E] [TopologicalSpace E'] {X : Set E} {Y : Set E'} {F : E → Set E'}
    (hX : IsClosed X) (hY : IsClosed Y) :
    HasClosedGraphOn X Y F ↔ IsClosed (correspondenceGraph X Y F) := by
  have hemb : IsClosedEmbedding (Prod.map ((↑) : ↥X → E) ((↑) : ↥Y → E')) :=
    hX.isClosedEmbedding_subtypeVal.prodMap hY.isClosedEmbedding_subtypeVal
  have himg : Prod.map ((↑) : ↥X → E) ((↑) : ↥Y → E') ''
      {p : ↥X × ↥Y | (p.2 : E') ∈ F (p.1 : E)} = correspondenceGraph X Y F := by
    ext ⟨x, y⟩
    simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists, Subtype.exists, Prod.map_apply,
      Prod.mk.injEq, mem_correspondenceGraph_iff]
    constructor
    · rintro ⟨a, ha, b, hb, habF, rfl, rfl⟩
      exact ⟨ha, hb, habF⟩
    · rintro ⟨hx, hy, hxyF⟩
      exact ⟨x, hx, y, hy, hxyF, rfl, rfl⟩
  rw [hasClosedGraphOn_iff, ← himg]
  exact hemb.isClosed_iff_image_isClosed

/-- Indexed product of correspondences with closed graphs over a common domain $X$ has a closed
graph into the product space $\prod_i Y_i$. -/
theorem HasClosedGraphOn.pi {ι : Type*} {E : Type*} {Y_ty : ι → Type*}
    [TopologicalSpace E] [∀ i, TopologicalSpace (Y_ty i)] {X : Set E}
    {Y : ∀ i, Set (Y_ty i)} {F : ∀ i, E → Set (Y_ty i)}
    (h : ∀ i, HasClosedGraphOn X (Y i) (F i)) :
    HasClosedGraphOn X (Set.pi Set.univ Y) (fun x ↦ Set.pi Set.univ (fun i ↦ F i x)) := by
  rw [hasClosedGraphOn_iff]
  have heq : {p : ↥X × ↥(Set.pi Set.univ Y) |
      (p.2 : ∀ i, Y_ty i) ∈ Set.pi Set.univ (fun i ↦ F i (p.1 : E))} =
      ⋂ i : ι, (fun p : ↥X × ↥(Set.pi Set.univ Y) ↦
        (p.1, (⟨p.2.val i, p.2.property i (Set.mem_univ i)⟩ : ↥(Y i)))) ⁻¹'
          {q : ↥X × ↥(Y i) | (q.2 : Y_ty i) ∈ F i (q.1 : E)} := by
    ext p
    simp
  rw [heq]
  exact isClosed_iInter fun i ↦ (h i).preimage
    (continuous_fst.prodMk
      (((continuous_apply i).comp (continuous_subtypeVal.comp continuous_snd)).subtype_mk
        fun (p : ↥X × ↥(Set.pi Set.univ Y)) ↦ p.2.property i (Set.mem_univ i)))

/-- Cartesian product of two correspondences with closed graphs over a common domain $X$ has a
closed graph into $Y_1 \times Y_2$. -/
theorem HasClosedGraphOn.prod {E E₁' E₂' : Type*}
    [TopologicalSpace E] [TopologicalSpace E₁'] [TopologicalSpace E₂']
    {X : Set E} {Y₁ : Set E₁'} {Y₂ : Set E₂'} {F₁ : E → Set E₁'} {F₂ : E → Set E₂'}
    (h₁ : HasClosedGraphOn X Y₁ F₁) (h₂ : HasClosedGraphOn X Y₂ F₂) :
    HasClosedGraphOn X (Y₁ ×ˢ Y₂) (fun x ↦ F₁ x ×ˢ F₂ x) := by
  rw [hasClosedGraphOn_iff]
  have heq : {p : ↥X × ↥(Y₁ ×ˢ Y₂) | (p.2 : E₁' × E₂') ∈ F₁ (p.1 : E) ×ˢ F₂ (p.1 : E)} =
      ((fun p : ↥X × ↥(Y₁ ×ˢ Y₂) ↦ (p.1, (⟨p.2.val.1, p.2.property.1⟩ : ↥Y₁))) ⁻¹'
        {q : ↥X × ↥Y₁ | (q.2 : E₁') ∈ F₁ (q.1 : E)}) ∩
      ((fun p : ↥X × ↥(Y₁ ×ˢ Y₂) ↦ (p.1, (⟨p.2.val.2, p.2.property.2⟩ : ↥Y₂))) ⁻¹'
        {q : ↥X × ↥Y₂ | (q.2 : E₂') ∈ F₂ (q.1 : E)}) := by
    ext p
    simp
  rw [heq]
  exact (h₁.preimage (by fun_prop)).inter (h₂.preimage (by fun_prop))

/-- Precomposing a closed-graph correspondence $F$ on $X \times Y$ with a map $g : E_0 \to E$
that is continuous on $X_0$ and maps $X_0$ into $X$ yields a closed-graph correspondence on
$X_0 \times Y$. -/
theorem HasClosedGraphOn.comp_continuousOn {E₀ E E' : Type*}
    [TopologicalSpace E₀] [TopologicalSpace E] [TopologicalSpace E']
    {X₀ : Set E₀} {X : Set E} {Y : Set E'} {F : E → Set E'} {g : E₀ → E}
    (hF : HasClosedGraphOn X Y F) (hg : ContinuousOn g X₀) (hmaps : Set.MapsTo g X₀ X) :
    HasClosedGraphOn X₀ Y (F ∘ g) :=
  hF.preimage ((hg.mapsToRestrict hmaps).prodMap continuous_id)

end CorrespondenceGraph

/-! ### Berge parametric maximizer regularity -/

section BergeArgmax

/-- Parametric maximizer correspondence assigning to each parameter $x \in E$ the set of points
$y \in Y$ maximizing $z \mapsto f(x, z)$ over $Y$. -/
def argmaxOn {E E' : Type*} (Y : Set E') (f : E → E' → ℝ) (x : E) : Set E' :=
  {y ∈ Y | ∀ z ∈ Y, f x z ≤ f x y}

/-- Definitional equality for `argmaxOn`. -/
lemma argmaxOn_def {E E' : Type*} (Y : Set E') (f : E → E' → ℝ) (x : E) :
    argmaxOn Y f x = {y ∈ Y | ∀ z ∈ Y, f x z ≤ f x y} :=
  rfl

/-- Membership characterization for `argmaxOn`. -/
@[simp, grind =]
lemma mem_argmaxOn_iff {E E' : Type*} {Y : Set E'} {f : E → E' → ℝ} {x : E} {y : E'} :
    y ∈ argmaxOn Y f x ↔ y ∈ Y ∧ ∀ z ∈ Y, f x z ≤ f x y :=
  Iff.rfl

/-- Every maximizer in `argmaxOn Y f x` belongs to the feasible set $Y$. -/
lemma argmaxOn_subset {E E' : Type*} {Y : Set E'} {f : E → E' → ℝ} {x : E} :
    argmaxOn Y f x ⊆ Y :=
  fun _ hy ↦ hy.1

/-- **Berge closed-graph lemma** for constant feasible sets: if $(x, y) \mapsto f(x, y)$ is jointly
continuous on $X \times Y$, then the maximizer correspondence `argmaxOn Y f` has a closed graph on
$X \times Y$. -/
theorem hasClosedGraphOn_argmaxOn {E E' : Type*} [TopologicalSpace E] [TopologicalSpace E']
    {X : Set E} {Y : Set E'} {f : E → E' → ℝ}
    (hcont : ContinuousOn (Function.uncurry f) (X ×ˢ Y)) :
    HasClosedGraphOn X Y (argmaxOn Y f) := by
  rw [hasClosedGraphOn_iff]
  have hrest : Continuous ((X ×ˢ Y).domRestrict (Function.uncurry f)) :=
    continuousOn_iff_continuous_domRestrict.mp hcont
  have heq : {p : ↥X × ↥Y | (p.2 : E') ∈ argmaxOn Y f (p.1 : E)} =
      ⋂ z : ↥Y, {p : ↥X × ↥Y | f p.1.val z.val ≤ f p.1.val p.2.val} := by
    ext p
    simp
  rw [heq]
  refine isClosed_iInter fun z ↦ isClosed_le ?_ ?_
  · exact hrest.comp (((continuous_subtypeVal.comp continuous_fst).prodMk
      continuous_const).subtype_mk fun p ↦ ⟨p.1.property, z.property⟩)
  · exact hrest.comp (((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd)).subtype_mk fun p ↦ ⟨p.1.property, p.2.property⟩)

/-- Extreme-value nonemptiness of `argmaxOn`: a continuous objective $y \mapsto f(x, y)$ on a
nonempty compact set $Y$ attains its maximum on $Y$. -/
theorem nonempty_argmaxOn {E E' : Type*} [TopologicalSpace E']
    {Y : Set E'} {f : E → E' → ℝ} {x : E}
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y) (hcont : ContinuousOn (f x) Y) :
    (argmaxOn Y f x).Nonempty := by
  obtain ⟨y, hy, hmax⟩ := hY_comp.exists_isMaxOn hY_ne hcont
  exact ⟨y, hy, isMaxOn_iff.mp hmax⟩

/-- Compactness of `argmaxOn`: if $Y$ is compact and $y \mapsto f(x, y)$ is continuous on $Y$,
then `argmaxOn Y f x` is compact. -/
theorem isCompact_argmaxOn {E E' : Type*} [TopologicalSpace E']
    {Y : Set E'} {f : E → E' → ℝ} {x : E}
    (hY_comp : IsCompact Y) (hcont : ContinuousOn (f x) Y) :
    IsCompact (argmaxOn Y f x) := by
  have : CompactSpace ↥Y := isCompact_iff_compactSpace.mp hY_comp
  have hrest : Continuous (Y.domRestrict (f x)) :=
    continuousOn_iff_continuous_domRestrict.mp hcont
  have hclosed : IsClosed (⋂ z : ↥Y, {y : ↥Y | f x z.val ≤ f x y.val}) :=
    isClosed_iInter fun z ↦ isClosed_le continuous_const hrest
  have himg : ((↑) : ↥Y → E') '' (⋂ z : ↥Y, {y : ↥Y | f x z.val ≤ f x y.val}) = argmaxOn Y f x := by
    ext y
    simp only [Set.mem_image, Set.mem_iInter, Set.mem_ofPred_eq, Subtype.exists, Subtype.forall,
      exists_and_right, exists_eq_right, exists_prop, mem_argmaxOn_iff]
  rw [← himg]
  exact hclosed.isCompact.image continuous_subtypeVal

/-- Convexity of `argmaxOn`: if $y \mapsto f(x, y)$ is quasiconcave on $Y$, then the maximizer set
`argmaxOn Y f x` is convex. -/
theorem convex_argmaxOn {E E' : Type*} [AddCommMonoid E'] [SMul ℝ E']
    {Y : Set E'} {f : E → E' → ℝ} {x : E}
    (hqc : QuasiconcaveOn ℝ Y (f x)) :
    Convex ℝ (argmaxOn Y f x) := by
  have heq : argmaxOn Y f x = Y ∩ ⋂ z ∈ Y, {y ∈ Y | f x z ≤ f x y} := by
    ext y
    simp only [mem_argmaxOn_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hy, h⟩ ↦ ⟨hy, fun z hz ↦ ⟨hy, h z hz⟩⟩,
      fun ⟨hy, h⟩ ↦ ⟨hy, fun z hz ↦ (h z hz).2⟩⟩
  rw [heq]
  exact hqc.convex.inter (convex_iInter₂ fun z _ ↦ hqc (f x z))

end BergeArgmax

/-! ### Kakutani's fixed-point theorem -/

section KakutaniFixedPoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Approximate fixed-point and Carathéodory convex-combination lemma for Kakutani's theorem:
for every $\delta > 0$, a correspondence $F$ on a nonempty compact convex set $K \subseteq E$ with
$(F(x) \cap K) \ne \emptyset$ admits a point $x \in K$ expressible as a convex combination of
$m = \dim_{\mathbb{R}} E + 1$ points $y_j \in F(z_j) \cap K$ with $d(x, z_j) \le \delta$. -/
private lemma exists_approx_kakutani_combo {K : Set E} {F : E → Set E}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hF_ne : ∀ x ∈ K, (F x ∩ K).Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (x : ↥K) (lam : Fin (Module.finrank ℝ E + 1) → ℝ)
      (z y : Fin (Module.finrank ℝ E + 1) → ↥K),
      (∀ j, lam j ∈ Set.Icc (0 : ℝ) 1) ∧
      (∑ j, lam j = 1) ∧
      (∀ j, dist x.val (z j).val ≤ δ) ∧
      (∀ j, (y j).val ∈ F (z j).val) ∧
      x.val = ∑ j, lam j • (y j).val := by
  classical
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK_comp
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover
    (fun z : ↥K ↦ ((↑) : ↥K → E) ⁻¹' Metric.ball z.val δ)
    (fun z ↦ Metric.isOpen_ball.preimage continuous_subtypeVal)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hδ⟩)
  choose w hw using fun z : ↥K ↦ hF_ne z.val z.property
  let φ (z x : ↥K) : ℝ := max 0 (δ - dist x.val z.val)
  have hφ_cont (z : ↥K) : Continuous (φ z) := by fun_prop
  have hφ_nonneg (z x : ↥K) : 0 ≤ φ z x := le_max_left _ _
  have hsum_pos (x : ↥K) : 0 < ∑ z ∈ S, φ z x := by
    obtain ⟨z, hzS, hxz⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ x))
    exact Finset.sum_pos' (fun z' _ ↦ hφ_nonneg z' x)
      ⟨z, hzS, lt_max_of_lt_right (sub_pos.mpr hxz)⟩
  let θ (z x : ↥K) : ℝ := φ z x / ∑ z' ∈ S, φ z' x
  have hθ_cont (z : ↥K) : Continuous (θ z) :=
    (hφ_cont z).div (continuous_finsetSum S fun z' _ ↦ hφ_cont z') fun x ↦ (hsum_pos x).ne'
  have hθ_nonneg (z x : ↥K) : 0 ≤ θ z x := div_nonneg (hφ_nonneg z x) (hsum_pos x).le
  have hθ_sum (x : ↥K) : ∑ z ∈ S, θ z x = 1 := by
    simp only [θ, ← Finset.sum_div]
    exact div_self (hsum_pos x).ne'
  let g_val (x : ↥K) : E := ∑ z ∈ S, θ z x • w z
  have hg_cont : Continuous g_val :=
    continuous_finsetSum S fun z _ ↦ (hθ_cont z).smul continuous_const
  have hg_mem (x : ↥K) : g_val x ∈ K :=
    hK_conv.sum_mem (fun z _ ↦ hθ_nonneg z x) (hθ_sum x) fun z _ ↦ (hw z).2
  let g : C(↥K, ↥K) := ⟨fun x ↦ ⟨g_val x, hg_mem x⟩, hg_cont.subtype_mk hg_mem⟩
  obtain ⟨x, hx_fix⟩ := TauCeti.brouwerFixedPoint_compactConvex hK_comp hK_conv hK_ne g
  have hx_eq : x.val = ∑ z ∈ S, θ z x • w z := (congrArg Subtype.val hx_fix).symm
  let A : Set E := {u : E | ∃ z : ↥K, dist x.val z.val ≤ δ ∧ u ∈ F z.val ∩ K}
  have hx_hull : x.val ∈ convexHull ℝ A := by
    let S' : Finset ↥K := S.filter fun z ↦ 0 < θ z x
    have hsum_S' : ∑ z ∈ S', θ z x = 1 := by
      rw [← hθ_sum x]
      refine Finset.sum_subset (Finset.filter_subset _ S) fun z hzS hzS' ↦ ?_
      have hle : θ z x ≤ 0 := not_lt.mp fun hpos ↦ hzS' (Finset.mem_filter.mpr ⟨hzS, hpos⟩)
      exact le_antisymm hle (hθ_nonneg z x)
    have hval_S' : x.val = ∑ z ∈ S', θ z x • w z := by
      rw [hx_eq]
      refine (Finset.sum_subset (Finset.filter_subset _ S) fun z hzS hzS' ↦ ?_).symm
      have hle : θ z x ≤ 0 := not_lt.mp fun hpos ↦ hzS' (Finset.mem_filter.mpr ⟨hzS, hpos⟩)
      rw [le_antisymm hle (hθ_nonneg z x), zero_smul]
    rw [hval_S']
    refine (convex_convexHull ℝ A).sum_mem (fun z _ ↦ hθ_nonneg z x) hsum_S' fun z hzS' ↦ ?_
    have hpos : 0 < θ z x := (Finset.mem_filter.mp hzS').2
    have hφ_pos : 0 < φ z x := by
      by_contra hnp
      have hzero : φ z x = 0 := le_antisymm (not_lt.mp hnp) (hφ_nonneg z x)
      exact hpos.ne' (by simp [θ, hzero])
    have hdist : dist x.val z.val ≤ δ := by
      by_contra hgt
      have hzero : φ z x = 0 := max_eq_left (by linarith [not_le.mp hgt])
      exact hφ_pos.ne' hzero
    exact subset_convexHull ℝ A ⟨z, hdist, hw z⟩
  set m := Module.finrank ℝ E + 1
  obtain ⟨ι, instι, u, wc, huA, hu_aff, hwc₀, hwc₁, hx_span⟩ :=
    eq_pos_convex_span_of_mem_convexHull hx_hull
  obtain ⟨i₀⟩ : Nonempty ι := by
    by_contra hne
    simp [not_nonempty_iff.mp hne] at hwc₁
  have hcard : Fintype.card ι ≤ Fintype.card (Fin m) := by
    rw [Fintype.card_fin]
    exact hu_aff.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  choose z₀ hz₀_dist hu_mem using fun i : ι ↦ huA (Set.mem_range_self i)
  let y₀ (i : ι) : ↥K := ⟨u i, (hu_mem i).2⟩
  have hwc_le (i : ι) : wc i ≤ 1 :=
    hwc₁ ▸ Finset.single_le_sum (fun j _ ↦ (hwc₀ j).le) (Finset.mem_univ i)
  refine ⟨x, extend emb wc 0, extend emb z₀ (fun _ ↦ z₀ i₀), extend emb y₀ (fun _ ↦ y₀ i₀),
    fun j ↦ ?_, ?_, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
  · by_cases hj : ∃ i, emb i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [emb.injective.extend_apply]
      exact ⟨(hwc₀ i).le, hwc_le i⟩
    · rw [extend_apply' _ _ _ hj]
      exact ⟨le_rfl, zero_le_one⟩
  · rw [← hwc₁]
    exact (Fintype.sum_of_injective emb emb.injective wc (extend emb wc 0)
      (fun j hj ↦ extend_apply' wc (0 : Fin m → ℝ) j hj)
      fun i ↦ (emb.injective.extend_apply wc 0 i).symm).symm
  · by_cases hj : ∃ i, emb i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [emb.injective.extend_apply]
      exact hz₀_dist i
    · rw [extend_apply' _ _ _ hj]
      exact hz₀_dist i₀
  · by_cases hj : ∃ i, emb i = j
    · obtain ⟨i, rfl⟩ := hj
      simp only [emb.injective.extend_apply]
      exact (hu_mem i).1
    · simp only [extend_apply' _ _ _ hj]
      exact (hu_mem i₀).1
  · rw [← hx_span]
    exact Fintype.sum_of_injective emb emb.injective (fun i ↦ wc i • u i)
      (fun j ↦ extend emb wc 0 j • (extend emb y₀ (fun _ ↦ y₀ i₀) j).val)
      (fun j hj ↦ by simp only [extend_apply' wc (0 : Fin m → ℝ) j hj, Pi.zero_apply, zero_smul])
      fun i ↦ by simp only [emb.injective.extend_apply, y₀]

/-- **Kakutani's fixed-point theorem** (intersected-value form): let $K$ be a nonempty compact
convex subset of a finite-dimensional real normed space $E$, and let $F : E \to \mathcal{P}(E)$
have a closed graph on $K \times K$ such that $F(x) \cap K$ is nonempty and convex for every
$x \in K$. Then $F$ admits a fixed point $x \in K$ with $x \in F(x)$. -/
theorem kakutani_fixed_point_inter {K : Set E} {F : E → Set E}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hF_ne : ∀ x ∈ K, (F x ∩ K).Nonempty) (hF_conv : ∀ x ∈ K, Convex ℝ (F x ∩ K))
    (hF_closed : HasClosedGraphOn K K F) :
    ∃ x ∈ K, x ∈ F x := by
  set m := Module.finrank ℝ E + 1
  choose x lam z y hlam_mem hlam_sum hz_dist hy_mem hx_eq using fun n : ℕ ↦
    exists_approx_kakutani_combo hK_ne hK_comp hK_conv hF_ne
      (δ := 1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  let C_prod : Set (E × (Fin m → ℝ) × (Fin m → E)) :=
    K ×ˢ (Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1) ×ˢ (Set.univ.pi fun _ ↦ K)
  have hC_comp : IsCompact C_prod :=
    hK_comp.prod ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ hK_comp))
  obtain ⟨⟨x_lim, lam_lim, y_lim⟩, ⟨hx_lim_K, hlam_lim_Icc, hy_lim_K⟩, ψ, hψ, hlim⟩ :=
    hC_comp.tendsto_subseq (x := fun n ↦ ((x n).val, lam n, fun j ↦ (y n j).val)) fun n ↦
      ⟨(x n).property, fun j _ ↦ hlam_mem n j, fun j _ ↦ (y n j).property⟩
  have hx_tendsto : Tendsto (fun n ↦ (x (ψ n)).val) atTop (𝓝 x_lim) :=
    (continuous_fst.tendsto _).comp hlim
  have hy_tendsto (j : Fin m) : Tendsto (fun n ↦ (y (ψ n) j).val) atTop (𝓝 (y_lim j)) :=
    (((continuous_apply j).comp (continuous_snd.comp continuous_snd)).tendsto _).comp hlim
  have hz_tendsto (j : Fin m) : Tendsto (fun n ↦ (z (ψ n) j).val) atTop (𝓝 x_lim) := by
    have hzero : Tendsto (fun n ↦ 1 / ((ψ n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop
    exact hx_tendsto.congr_dist (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ hz_dist (ψ n) j) hzero)
  have hgraph_closed : IsClosed (correspondenceGraph K K F) :=
    (hasClosedGraphOn_iff_isClosed_correspondenceGraph hK_comp.isClosed hK_comp.isClosed).mp
      hF_closed
  have hy_lim_F (j : Fin m) : y_lim j ∈ F x_lim := by
    have hmem : (x_lim, y_lim j) ∈ correspondenceGraph K K F :=
      hgraph_closed.mem_of_tendsto ((hz_tendsto j).prodMk_nhds (hy_tendsto j))
        (Eventually.of_forall fun n ↦ ⟨(z (ψ n) j).property, (y (ψ n) j).property, hy_mem (ψ n) j⟩)
    exact hmem.2.2
  have hs_lam_cont : Continuous (fun p : E × (Fin m → ℝ) × (Fin m → E) ↦ ∑ j, p.2.1 j) :=
    continuous_finsetSum Finset.univ fun j _ ↦
      (continuous_apply j).comp (continuous_fst.comp continuous_snd)
  have hlam_lim_sum : ∑ j, lam_lim j = 1 :=
    tendsto_nhds_unique ((hs_lam_cont.tendsto (x_lim, lam_lim, y_lim)).comp hlim)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ (hlam_sum (ψ n)).symm))
  have hs_smul_cont :
      Continuous (fun p : E × (Fin m → ℝ) × (Fin m → E) ↦ ∑ j, p.2.1 j • p.2.2 j) :=
    continuous_finsetSum Finset.univ fun j _ ↦
      ((continuous_apply j).comp (continuous_fst.comp continuous_snd)).smul
        ((continuous_apply j).comp (continuous_snd.comp continuous_snd))
  have hx_lim_eq : x_lim = ∑ j, lam_lim j • y_lim j :=
    tendsto_nhds_unique hx_tendsto
      (((hs_smul_cont.tendsto (x_lim, lam_lim, y_lim)).comp hlim).congr'
        (Eventually.of_forall fun n ↦ (hx_eq (ψ n)).symm))
  have hsum_in_inter : ∑ j, lam_lim j • y_lim j ∈ F x_lim ∩ K :=
    (hF_conv x_lim hx_lim_K).sum_mem (fun j _ ↦ (hlam_lim_Icc j (Set.mem_univ j)).1)
      hlam_lim_sum fun j _ ↦ ⟨hy_lim_F j, hy_lim_K j (Set.mem_univ j)⟩
  exact ⟨x_lim, hx_lim_K, hx_lim_eq.symm ▸ hsum_in_inter.1⟩

/-- **Kakutani's fixed-point theorem**: let $K$ be a nonempty compact convex subset of a
finite-dimensional real normed space $E$, and let $F : E \to \mathcal{P}(E)$ map each $x \in K$
to a nonempty convex subset $F(x) \subseteq K$ with a closed graph on $K \times K$. Then $F$ has
a fixed point $x \in K$ satisfying $x \in F(x)$. -/
theorem kakutani_fixed_point {K : Set E} {F : E → Set E}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hF_sub : ∀ x ∈ K, F x ⊆ K) (hF_ne : ∀ x ∈ K, (F x).Nonempty)
    (hF_conv : ∀ x ∈ K, Convex ℝ (F x)) (hF_closed : HasClosedGraphOn K K F) :
    ∃ x ∈ K, x ∈ F x :=
  kakutani_fixed_point_inter hK_ne hK_comp hK_conv
    (fun x hx ↦ (Set.inter_eq_left.mpr (hF_sub x hx)).symm ▸ hF_ne x hx)
    (fun x hx ↦ (Set.inter_eq_left.mpr (hF_sub x hx)).symm ▸ hF_conv x hx)
    hF_closed

end KakutaniFixedPoint

/-! ### Sharpness and separation witnesses on $[-1, 1]$ -/

section SeparationWitnesses

/-- Step correspondence on $\mathbb{R}$ mapping $x < 0$ to $\{1\}$, $x > 0$ to $\{-1\}$, and
$0$ to the two-point non-convex set $\{-1, 1\}$. -/
noncomputable def nonconvexStepCorrespondence (x : ℝ) : Set ℝ :=
  if x < 0 then {1} else if 0 < x then {-1} else {-1, 1}

/-- Definitional equality for `nonconvexStepCorrespondence`. -/
lemma nonconvexStepCorrespondence_def (x : ℝ) :
    nonconvexStepCorrespondence x = if x < 0 then {1} else if 0 < x then {-1} else {-1, 1} :=
  rfl

/-- Membership characterization for `nonconvexStepCorrespondence`. -/
@[simp, grind =]
lemma mem_nonconvexStepCorrespondence_iff {x y : ℝ} :
    y ∈ nonconvexStepCorrespondence x ↔
      (x < 0 ∧ y = 1) ∨ (0 < x ∧ y = -1) ∨ (x = 0 ∧ (y = -1 ∨ y = 1)) := by
  rw [nonconvexStepCorrespondence_def]
  split_ifs with hlt hgt
  · simp [hlt, not_lt.mpr hlt.le, hlt.ne]
  · simp [hlt, hgt, hgt.ne']
  · have hx0 : x = 0 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
    simp [hx0]

/-- `nonconvexStepCorrespondence` has a closed graph on $[-1, 1] \times [-1, 1]$. -/
theorem hasClosedGraphOn_nonconvexStepCorrespondence :
    HasClosedGraphOn (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1) nonconvexStepCorrespondence := by
  rw [hasClosedGraphOn_iff]
  have heq : {p : ↥(Set.Icc (-1 : ℝ) 1) × ↥(Set.Icc (-1 : ℝ) 1) |
      (p.2 : ℝ) ∈ nonconvexStepCorrespondence (p.1 : ℝ)} =
      ({p | (p.1 : ℝ) ≤ 0} ∩ {p | (p.2 : ℝ) = 1}) ∪
        ({p | 0 ≤ (p.1 : ℝ)} ∩ {p | (p.2 : ℝ) = -1}) := by
    ext p
    simp only [mem_nonconvexStepCorrespondence_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    rcases lt_trichotomy (p.1 : ℝ) 0 with hlt | heq0 | hgt
    · simp [hlt, hlt.le, not_lt.mpr hlt.le, not_le.mpr hlt, hlt.ne]
    · simp [heq0, Or.comm]
    · simp [hgt, hgt.le, not_lt.mpr hgt.le, not_le.mpr hgt, hgt.ne']
  rw [heq]
  exact ((isClosed_le (by fun_prop) continuous_const).inter
    (isClosed_eq (by fun_prop) continuous_const)).union
    ((isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_eq (by fun_prop) continuous_const))

/-- Every value of `nonconvexStepCorrespondence` is contained in $[-1, 1]$. -/
theorem nonconvexStepCorrespondence_subset_Icc (x : ℝ) :
    nonconvexStepCorrespondence x ⊆ Set.Icc (-1 : ℝ) 1 := by
  intro y hy
  rw [mem_nonconvexStepCorrespondence_iff] at hy
  rcases hy with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ <;> norm_num

/-- Every value of `nonconvexStepCorrespondence` is nonempty. -/
theorem nonempty_nonconvexStepCorrespondence (x : ℝ) :
    (nonconvexStepCorrespondence x).Nonempty := by
  rw [nonconvexStepCorrespondence_def]
  split_ifs <;> simp

/-- Every value of `nonconvexStepCorrespondence` is compact. -/
theorem isCompact_nonconvexStepCorrespondence (x : ℝ) :
    IsCompact (nonconvexStepCorrespondence x) := by
  rw [nonconvexStepCorrespondence_def]
  split_ifs
  · exact isCompact_singleton
  · exact isCompact_singleton
  · exact isCompact_singleton.insert (-1)

/-- The value of `nonconvexStepCorrespondence` at $0$ is not convex. -/
theorem not_convex_nonconvexStepCorrespondence_zero :
    ¬ Convex ℝ (nonconvexStepCorrespondence 0) := by
  intro hconv
  have hm1 : (-1 : ℝ) ∈ nonconvexStepCorrespondence 0 := by simp
  have hp1 : (1 : ℝ) ∈ nonconvexStepCorrespondence 0 := by simp
  have hmid : (1 / 2 : ℝ) • (-1 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) ∈ nonconvexStepCorrespondence 0 :=
    hconv hm1 hp1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at hmid

/-- `nonconvexStepCorrespondence x` is convex if and only if $x \ne 0$. -/
theorem convex_nonconvexStepCorrespondence_iff {x : ℝ} :
    Convex ℝ (nonconvexStepCorrespondence x) ↔ x ≠ 0 := by
  constructor
  · rintro hconv rfl
    exact not_convex_nonconvexStepCorrespondence_zero hconv
  · intro hx
    rw [nonconvexStepCorrespondence_def]
    split_ifs with hlt hgt
    · exact convex_singleton 1
    · exact convex_singleton (-1)
    · exact absurd (le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)) hx

/-- `nonconvexStepCorrespondence` has no fixed point on $[-1, 1]$. -/
theorem not_exists_fixedPoint_nonconvexStepCorrespondence :
    ¬ ∃ x ∈ Set.Icc (-1 : ℝ) 1, x ∈ nonconvexStepCorrespondence x := by
  rintro ⟨x, -, hx⟩
  rw [mem_nonconvexStepCorrespondence_iff] at hx
  rcases hx with ⟨hlt, rfl⟩ | ⟨hgt, rfl⟩ | ⟨rfl, h0⟩ <;> norm_num at *

/-- **Necessity of convex values in Kakutani's theorem**: on $[-1, 1]$, there exists a
self-correspondence with nonempty compact values and a closed graph that fails convexity at an
interior point and has no fixed point. -/
theorem exists_closedGraph_nonconvex_no_fixed_point :
    ∃ F : ℝ → Set ℝ,
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, F x ⊆ Set.Icc (-1 : ℝ) 1) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, (F x).Nonempty) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, IsCompact (F x)) ∧
      HasClosedGraphOn (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1) F ∧
      (∃ x ∈ Set.Icc (-1 : ℝ) 1, ¬ Convex ℝ (F x)) ∧
      ¬ ∃ x ∈ Set.Icc (-1 : ℝ) 1, x ∈ F x :=
  ⟨nonconvexStepCorrespondence, fun x _ ↦ nonconvexStepCorrespondence_subset_Icc x,
    fun x _ ↦ nonempty_nonconvexStepCorrespondence x,
    fun x _ ↦ isCompact_nonconvexStepCorrespondence x,
    hasClosedGraphOn_nonconvexStepCorrespondence,
    ⟨0, by norm_num, not_convex_nonconvexStepCorrespondence_zero⟩,
    not_exists_fixedPoint_nonconvexStepCorrespondence⟩

/-- Discontinuous convex-valued step correspondence on $\mathbb{R}$ mapping $x \le 0$ to $\{1\}$
and $x > 0$ to $\{-1\}$. -/
noncomputable def openGraphStepCorrespondence (x : ℝ) : Set ℝ :=
  if x ≤ 0 then {1} else {-1}

/-- Definitional equality for `openGraphStepCorrespondence`. -/
lemma openGraphStepCorrespondence_def (x : ℝ) :
    openGraphStepCorrespondence x = if x ≤ 0 then {1} else {-1} :=
  rfl

/-- Membership characterization for `openGraphStepCorrespondence`. -/
@[simp, grind =]
lemma mem_openGraphStepCorrespondence_iff {x y : ℝ} :
    y ∈ openGraphStepCorrespondence x ↔ (x ≤ 0 ∧ y = 1) ∨ (0 < x ∧ y = -1) := by
  rw [openGraphStepCorrespondence_def]
  split_ifs with hle
  · simp [hle, not_lt.mpr hle]
  · simp [hle, not_le.mp hle]

/-- Every value of `openGraphStepCorrespondence` is contained in $[-1, 1]$. -/
theorem openGraphStepCorrespondence_subset_Icc (x : ℝ) :
    openGraphStepCorrespondence x ⊆ Set.Icc (-1 : ℝ) 1 := by
  intro y hy
  rw [mem_openGraphStepCorrespondence_iff] at hy
  rcases hy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num

/-- Every value of `openGraphStepCorrespondence` is nonempty. -/
theorem nonempty_openGraphStepCorrespondence (x : ℝ) :
    (openGraphStepCorrespondence x).Nonempty := by
  rw [openGraphStepCorrespondence_def]
  split_ifs <;> simp

/-- Every value of `openGraphStepCorrespondence` is compact. -/
theorem isCompact_openGraphStepCorrespondence (x : ℝ) :
    IsCompact (openGraphStepCorrespondence x) := by
  rw [openGraphStepCorrespondence_def]
  split_ifs <;> exact isCompact_singleton

/-- Every value of `openGraphStepCorrespondence` is convex. -/
theorem convex_openGraphStepCorrespondence (x : ℝ) :
    Convex ℝ (openGraphStepCorrespondence x) := by
  rw [openGraphStepCorrespondence_def]
  split_ifs <;> exact convex_singleton _

/-- `openGraphStepCorrespondence` fails to have a closed graph on $[-1, 1] \times [-1, 1]$. -/
theorem not_hasClosedGraphOn_openGraphStepCorrespondence :
    ¬ HasClosedGraphOn (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1) openGraphStepCorrespondence := by
  intro hclosed
  have hamb : IsClosed (correspondenceGraph (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1)
      openGraphStepCorrespondence) :=
    (hasClosedGraphOn_iff_isClosed_correspondenceGraph isClosed_Icc isClosed_Icc).mp hclosed
  have hlim : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1), (-1 : ℝ))) atTop (𝓝 (0, -1)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.prodMk_nhds tendsto_const_nhds
  have hmem : ((0 : ℝ), (-1 : ℝ)) ∈ correspondenceGraph (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1)
      openGraphStepCorrespondence := by
    refine hamb.mem_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    rw [mem_correspondenceGraph_iff, mem_openGraphStepCorrespondence_iff]
    exact ⟨⟨by linarith, hle1⟩, by norm_num, Or.inr ⟨hpos, rfl⟩⟩
  norm_num at hmem

/-- `openGraphStepCorrespondence` has no fixed point on $[-1, 1]$. -/
theorem not_exists_fixedPoint_openGraphStepCorrespondence :
    ¬ ∃ x ∈ Set.Icc (-1 : ℝ) 1, x ∈ openGraphStepCorrespondence x := by
  rintro ⟨x, -, hx⟩
  rw [mem_openGraphStepCorrespondence_iff] at hx
  rcases hx with ⟨hle, rfl⟩ | ⟨hgt, rfl⟩ <;> linarith

/-- **Necessity of a closed graph in Kakutani's theorem**: on $[-1, 1]$, there exists a
self-correspondence with nonempty compact convex values whose graph is not closed and which has no
fixed point. -/
theorem exists_convex_not_closedGraph_no_fixed_point :
    ∃ F : ℝ → Set ℝ,
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, F x ⊆ Set.Icc (-1 : ℝ) 1) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, (F x).Nonempty) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, IsCompact (F x)) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, Convex ℝ (F x)) ∧
      ¬ HasClosedGraphOn (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1) F ∧
      ¬ ∃ x ∈ Set.Icc (-1 : ℝ) 1, x ∈ F x :=
  ⟨openGraphStepCorrespondence, fun x _ ↦ openGraphStepCorrespondence_subset_Icc x,
    fun x _ ↦ nonempty_openGraphStepCorrespondence x,
    fun x _ ↦ isCompact_openGraphStepCorrespondence x,
    fun x _ ↦ convex_openGraphStepCorrespondence x,
    not_hasClosedGraphOn_openGraphStepCorrespondence,
    not_exists_fixedPoint_openGraphStepCorrespondence⟩

/-- Affine interval correspondence on $\mathbb{R}$ mapping $x$ to $[(x - 1)/2, (x + 1)/2]$. -/
noncomputable def affineIntervalCorrespondence (x : ℝ) : Set ℝ :=
  Set.Icc ((x - 1) / 2) ((x + 1) / 2)

/-- Definitional equality for `affineIntervalCorrespondence`. -/
lemma affineIntervalCorrespondence_def (x : ℝ) :
    affineIntervalCorrespondence x = Set.Icc ((x - 1) / 2) ((x + 1) / 2) :=
  rfl

/-- Membership characterization for `affineIntervalCorrespondence`. -/
@[simp, grind =]
lemma mem_affineIntervalCorrespondence_iff {x y : ℝ} :
    y ∈ affineIntervalCorrespondence x ↔ (x - 1) / 2 ≤ y ∧ y ≤ (x + 1) / 2 :=
  Iff.rfl

/-- For every $x \in [-1, 1]$, `affineIntervalCorrespondence x` is contained in $[-1, 1]$. -/
theorem affineIntervalCorrespondence_subset_Icc {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    affineIntervalCorrespondence x ⊆ Set.Icc (-1 : ℝ) 1 := by
  intro y hy
  rw [mem_affineIntervalCorrespondence_iff] at hy
  exact ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩

/-- Every value of `affineIntervalCorrespondence` is nonempty. -/
theorem nonempty_affineIntervalCorrespondence (x : ℝ) :
    (affineIntervalCorrespondence x).Nonempty := by
  rw [affineIntervalCorrespondence_def, Set.nonempty_Icc]
  linarith

/-- Every value of `affineIntervalCorrespondence` is compact. -/
theorem isCompact_affineIntervalCorrespondence (x : ℝ) :
    IsCompact (affineIntervalCorrespondence x) := by
  rw [affineIntervalCorrespondence_def]
  exact isCompact_Icc

/-- Every value of `affineIntervalCorrespondence` is convex. -/
theorem convex_affineIntervalCorrespondence (x : ℝ) :
    Convex ℝ (affineIntervalCorrespondence x) := by
  rw [affineIntervalCorrespondence_def]
  exact convex_Icc _ _

/-- Every value of `affineIntervalCorrespondence` contains at least two distinct points. -/
theorem multivalued_affineIntervalCorrespondence (x : ℝ) :
    ∃ y₁ ∈ affineIntervalCorrespondence x, ∃ y₂ ∈ affineIntervalCorrespondence x, y₁ ≠ y₂ :=
  ⟨(x - 1) / 2, ⟨le_rfl, by linarith⟩, (x + 1) / 2, ⟨by linarith, le_rfl⟩, by linarith⟩

/-- `affineIntervalCorrespondence` has a closed graph on $[-1, 1] \times [-1, 1]$. -/
theorem hasClosedGraphOn_affineIntervalCorrespondence :
    HasClosedGraphOn (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1) affineIntervalCorrespondence := by
  rw [hasClosedGraphOn_iff]
  have heq : {p : ↥(Set.Icc (-1 : ℝ) 1) × ↥(Set.Icc (-1 : ℝ) 1) |
      (p.2 : ℝ) ∈ affineIntervalCorrespondence (p.1 : ℝ)} =
      {p | ((p.1 : ℝ) - 1) / 2 ≤ (p.2 : ℝ)} ∩ {p | (p.2 : ℝ) ≤ ((p.1 : ℝ) + 1) / 2} := by
    ext p
    simp only [mem_affineIntervalCorrespondence_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [heq]
  exact (isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))

/-- At $x = 0$, `affineIntervalCorrespondence` evaluates to $[-1/2, 1/2]$. -/
theorem affineIntervalCorrespondence_zero :
    affineIntervalCorrespondence 0 = Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
  rw [affineIntervalCorrespondence_def]
  norm_num

/-- $0$ belongs to `affineIntervalCorrespondence 0` $= [-1/2, 1/2]$. -/
theorem zero_mem_affineIntervalCorrespondence_zero :
    (0 : ℝ) ∈ affineIntervalCorrespondence 0 := by
  rw [affineIntervalCorrespondence_zero]
  norm_num

/-- Convexified sign correspondence on $\mathbb{R}$ mapping $x < 0$ to $\{1\}$, $x > 0$ to
$\{-1\}$, and $0$ to the full interval $[-1, 1]$. -/
noncomputable def thickSignCorrespondence (x : ℝ) : Set ℝ :=
  if x < 0 then {1} else if 0 < x then {-1} else Set.Icc (-1 : ℝ) 1

/-- Definitional equality for `thickSignCorrespondence`. -/
lemma thickSignCorrespondence_def (x : ℝ) :
    thickSignCorrespondence x =
      if x < 0 then {1} else if 0 < x then {-1} else Set.Icc (-1 : ℝ) 1 :=
  rfl

/-- Membership characterization for `thickSignCorrespondence`. -/
@[simp, grind =]
lemma mem_thickSignCorrespondence_iff {x y : ℝ} :
    y ∈ thickSignCorrespondence x ↔
      (x < 0 ∧ y = 1) ∨ (0 < x ∧ y = -1) ∨ (x = 0 ∧ y ∈ Set.Icc (-1 : ℝ) 1) := by
  rw [thickSignCorrespondence_def]
  split_ifs with hlt hgt
  · simp [hlt, not_lt.mpr hlt.le, hlt.ne]
  · simp [hlt, hgt, hgt.ne']
  · have hx0 : x = 0 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
    simp [hx0]

/-- `thickSignCorrespondence` has a closed graph on $[-1, 1] \times [-1, 1]$. -/
theorem hasClosedGraphOn_thickSignCorrespondence :
    HasClosedGraphOn (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1) thickSignCorrespondence := by
  rw [hasClosedGraphOn_iff]
  have heq : {p : ↥(Set.Icc (-1 : ℝ) 1) × ↥(Set.Icc (-1 : ℝ) 1) |
      (p.2 : ℝ) ∈ thickSignCorrespondence (p.1 : ℝ)} =
      (({p | (p.1 : ℝ) ≤ 0} ∩ {p | (p.2 : ℝ) = 1}) ∪
        ({p | 0 ≤ (p.1 : ℝ)} ∩ {p | (p.2 : ℝ) = -1})) ∪
        {p | (p.1 : ℝ) = 0} := by
    ext p
    simp only [mem_thickSignCorrespondence_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    rcases lt_trichotomy (p.1 : ℝ) 0 with hlt | heq0 | hgt
    · simp [hlt, hlt.le, not_lt.mpr hlt.le, not_le.mpr hlt, hlt.ne]
    · simp [heq0, p.2.property]
    · simp [hgt, hgt.le, not_lt.mpr hgt.le, not_le.mpr hgt, hgt.ne']
  rw [heq]
  exact (((isClosed_le (by fun_prop) continuous_const).inter
    (isClosed_eq (by fun_prop) continuous_const)).union
    ((isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_eq (by fun_prop) continuous_const))).union
    (isClosed_eq (by fun_prop) continuous_const)

/-- **Genuinely set-valued positive Kakutani witness**: on $[-1, 1]$, `thickSignCorrespondence`
satisfies all hypotheses of `kakutani_fixed_point`, takes a non-singleton value at $0$, and
possesses a fixed point in $[-1, 1]$. -/
theorem exists_setValued_kakutani_fixed_point :
    ∃ F : ℝ → Set ℝ,
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, F x ⊆ Set.Icc (-1 : ℝ) 1) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, (F x).Nonempty) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, IsCompact (F x)) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, Convex ℝ (F x)) ∧
      HasClosedGraphOn (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1) F ∧
      (∃ x ∈ Set.Icc (-1 : ℝ) 1, ∃ y₁ ∈ F x, ∃ y₂ ∈ F x, y₁ ≠ y₂) ∧
      (∃ x ∈ Set.Icc (-1 : ℝ) 1, x ∈ F x) := by
  have hsub : ∀ x ∈ Set.Icc (-1 : ℝ) 1, thickSignCorrespondence x ⊆ Set.Icc (-1 : ℝ) 1 := by
    intro x _ y hy
    rw [mem_thickSignCorrespondence_iff] at hy
    rcases hy with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, hyIcc⟩
    · norm_num
    · norm_num
    · exact hyIcc
  have hne : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (thickSignCorrespondence x).Nonempty := by
    intro x _
    rw [thickSignCorrespondence_def]
    split_ifs
    · exact Set.singleton_nonempty 1
    · exact Set.singleton_nonempty (-1)
    · exact Set.nonempty_Icc.mpr (by norm_num)
  have hcomp : ∀ x ∈ Set.Icc (-1 : ℝ) 1, IsCompact (thickSignCorrespondence x) := by
    intro x _
    rw [thickSignCorrespondence_def]
    split_ifs
    · exact isCompact_singleton
    · exact isCompact_singleton
    · exact isCompact_Icc
  have hconv : ∀ x ∈ Set.Icc (-1 : ℝ) 1, Convex ℝ (thickSignCorrespondence x) := by
    intro x _
    rw [thickSignCorrespondence_def]
    split_ifs
    · exact convex_singleton 1
    · exact convex_singleton (-1)
    · exact convex_Icc (-1) 1
  refine ⟨thickSignCorrespondence, hsub, hne, hcomp, hconv,
    hasClosedGraphOn_thickSignCorrespondence,
    ⟨0, by norm_num, -1, by simp, 1, by simp, by norm_num⟩,
    kakutani_fixed_point (Set.nonempty_Icc.mpr (by norm_num)) isCompact_Icc (convex_Icc (-1) 1)
      hsub hne hconv hasClosedGraphOn_thickSignCorrespondence⟩

end SeparationWitnesses

end GameTheory
