module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Separation.Hausdorff

import Mathlib.Analysis.Complex.Norm
import TauCeti.Topology.Separation.OpenEmbedding

/-!
# Locally Hausdorff Topological Spaces and the Line with Two Origins

This module defines locally Hausdorff topological spaces (`TopologicalSpace.IsLocallyHausdorff`),
establishes their $T_1$ point separation via `TauCeti.Topology.Separation.OpenEmbedding` and their
permanence under Hausdorff separation, topological embeddings, subspaces, homeomorphisms, binary
products, disjoint unions, and open Hausdorff covers, proves the indiscrete obstruction on
nontrivial sets, and constructs the line with two origins (`TopologicalSpace.LineWithTwoOrigins`) as
a canonical nontrivial locally Hausdorff ($T_1$) space that fails to be Hausdorff ($T_2$).

## Main declarations

- `TopologicalSpace.IsLocallyHausdorff`, `TopologicalSpace.isLocallyHausdorff_iff`:
  mixin class asserting that every point of a topological space belongs to an open subset that is
  Hausdorff (`T2Space`) in the subspace topology.
- `TopologicalSpace.IsLocallyHausdorff.t1Space`,
  `TopologicalSpace.instIsLocallyHausdorffOfT2Space`,
  `TopologicalSpace.isLocallyHausdorff_of_t2Space`:
  $T_1$ point separation of locally Hausdorff spaces and local Hausdorffness of Hausdorff spaces.
- `TopologicalSpace.IsLocallyHausdorff.of_isEmbedding`,
  `TopologicalSpace.instIsLocallyHausdorffSubtype`,
  `TopologicalSpace.IsLocallyHausdorff.of_subspace`,
  `Homeomorph.isLocallyHausdorff_iff`:
  pullback along topological embeddings, subspace inheritance, and homeomorphism invariance.
- `TopologicalSpace.instIsLocallyHausdorffProd`,
  `TopologicalSpace.instIsLocallyHausdorffSigma`,
  `TopologicalSpace.isLocallyHausdorff_of_iUnion_isOpen`:
  preservation under binary products, indexed disjoint unions, and open Hausdorff covers.
- `TopologicalSpace.not_isLocallyHausdorff_top`,
  `TopologicalSpace.exists_nontrivial_isLocallyHausdorff`,
  `TopologicalSpace.exists_nontrivial_not_isLocallyHausdorff`:
  indiscrete obstruction on nontrivial carriers and positive/negative nontrivial witnesses.
- `TopologicalSpace.lineWithTwoOriginsSetoid`,
  `TopologicalSpace.LineWithTwoOrigins`,
  `TopologicalSpace.LineWithTwoOrigins.chart`,
  `TopologicalSpace.LineWithTwoOrigins.origin`,
  `TopologicalSpace.LineWithTwoOrigins.isOpenEmbedding_chart`,
  `TopologicalSpace.LineWithTwoOrigins.iUnion_range_chart`,
  `TopologicalSpace.LineWithTwoOrigins.not_t2Space`,
  `TopologicalSpace.exists_isLocallyHausdorff_not_t2Space`:
  the line with two origins as a locally Hausdorff, $T_1$, non-Hausdorff space.
-/

public section

namespace TopologicalSpace

open Set Topology

section Basic

/-- A topological space $X$ is *locally Hausdorff* if every point $x \in X$ belongs to an open
subset $U \subseteq X$ that is Hausdorff (`T2Space U`) in the subspace topology. -/
class IsLocallyHausdorff (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every point of $X$ belongs to an open subset of $X$ that is Hausdorff in the subspace
  topology. -/
  exists_isOpen_t2Space : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ T2Space U

/-- Unfolding characterization of `TopologicalSpace.IsLocallyHausdorff`. -/
@[grind =]
theorem isLocallyHausdorff_iff (X : Type*) [TopologicalSpace X] :
    IsLocallyHausdorff X ↔ ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ T2Space U :=
  ⟨fun h ↦ h.exists_isOpen_t2Space, fun h ↦ ⟨h⟩⟩

/-- Every Hausdorff (`T2Space`) topological space is locally Hausdorff. -/
instance instIsLocallyHausdorffOfT2Space (X : Type*) [TopologicalSpace X] [T2Space X] :
    IsLocallyHausdorff X where
  exists_isOpen_t2Space x := ⟨Set.univ, isOpen_univ, Set.mem_univ x, inferInstance⟩

/-- Every Hausdorff (`T2Space`) topological space is locally Hausdorff. -/
theorem isLocallyHausdorff_of_t2Space (X : Type*) [TopologicalSpace X] [T2Space X] :
    IsLocallyHausdorff X :=
  inferInstance

/-- Every locally Hausdorff topological space is a $T_1$-space. -/
theorem IsLocallyHausdorff.t1Space (X : Type*) [TopologicalSpace X] [hX : IsLocallyHausdorff X] :
    T1Space X := by
  refine t1Space_iff_exists_open.mpr fun x q hxq ↦ ?_
  obtain ⟨U, hUo, hxU, _⟩ := hX.exists_isOpen_t2Space x
  exact hUo.isOpenEmbedding_subtypeVal.exists_isOpen_mem_notMem (x := ⟨x, hxU⟩) hxq.symm

/-- Local Hausdorffness pulls back along any topological embedding $f : X \to Y$. -/
theorem IsLocallyHausdorff.of_isEmbedding {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [hY : IsLocallyHausdorff Y] {f : X → Y} (hf : IsEmbedding f) :
    IsLocallyHausdorff X where
  exists_isOpen_t2Space x := by
    rcases hY.exists_isOpen_t2Space (f x) with ⟨U, hUo, hfxU, _⟩
    refine ⟨f ⁻¹' U, hUo.preimage hf.continuous, hfxU, ?_⟩
    let g : (f ⁻¹' U : Set X) → U := fun y ↦ ⟨f y.val, y.property⟩
    have hg_cont : Continuous g :=
      (hf.continuous.comp continuous_subtypeVal).subtype_mk fun y ↦ y.property
    have hg_inj : Function.Injective g := fun a b hab ↦
      Subtype.ext (hf.injective (congrArg Subtype.val hab))
    exact T2Space.of_injective_continuous hg_inj hg_cont

/-- Every subspace of a locally Hausdorff topological space is locally Hausdorff. -/
instance instIsLocallyHausdorffSubtype {X : Type*} [TopologicalSpace X] [IsLocallyHausdorff X]
    (V : Set X) : IsLocallyHausdorff V :=
  IsLocallyHausdorff.of_isEmbedding IsEmbedding.subtypeVal

/-- Every subset $V \subseteq X$ of a locally Hausdorff topological space is locally Hausdorff in
the subspace topology. -/
theorem IsLocallyHausdorff.of_subspace {X : Type*} [TopologicalSpace X]
    [IsLocallyHausdorff X] (V : Set X) : IsLocallyHausdorff V :=
  inferInstance

end Basic

end TopologicalSpace

/-- Local Hausdorffness is invariant under homeomorphisms $X \simeq_t Y$. -/
theorem Homeomorph.isLocallyHausdorff_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : TopologicalSpace.IsLocallyHausdorff X ↔ TopologicalSpace.IsLocallyHausdorff Y :=
  ⟨fun hX ↦ @TopologicalSpace.IsLocallyHausdorff.of_isEmbedding Y X _ _ hX _ e.symm.isEmbedding,
    fun hY ↦ @TopologicalSpace.IsLocallyHausdorff.of_isEmbedding X Y _ _ hY _ e.isEmbedding⟩

namespace TopologicalSpace

open Set Topology

section Constructions

/-- The binary product of two locally Hausdorff topological spaces is locally Hausdorff. -/
instance instIsLocallyHausdorffProd {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [hX : IsLocallyHausdorff X] [hY : IsLocallyHausdorff Y] :
    IsLocallyHausdorff (X × Y) where
  exists_isOpen_t2Space p := by
    rcases hX.exists_isOpen_t2Space p.1 with ⟨U, hUo, hpU, _⟩
    rcases hY.exists_isOpen_t2Space p.2 with ⟨V, hVo, hpV, _⟩
    exact ⟨U ×ˢ V, hUo.prod hVo, ⟨hpU, hpV⟩, (Homeomorph.Set.prod U V).isEmbedding.t2Space⟩

/-- An indexed disjoint union $\bigsqcup_i X_i$ of locally Hausdorff topological spaces is locally
Hausdorff. -/
instance instIsLocallyHausdorffSigma {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    [hX : ∀ i, IsLocallyHausdorff (X i)] :
    IsLocallyHausdorff (Σ i, X i) where
  exists_isOpen_t2Space
    | ⟨i, x⟩ => by
      rcases (hX i).exists_isOpen_t2Space x with ⟨U, hUo, hxU, _⟩
      have hEmb : IsOpenEmbedding ((Sigma.mk i : X i → Σ j, X j) ∘ (Subtype.val : U → X i)) :=
        IsOpenEmbedding.sigmaMk.comp hUo.isOpenEmbedding_subtypeVal
      refine ⟨Sigma.mk i '' U, IsOpenEmbedding.sigmaMk.isOpenMap U hUo, mem_image_of_mem _ hxU, ?_⟩
      have hRange : Set.range ((Sigma.mk i : X i → Σ j, X j) ∘ (Subtype.val : U → X i)) =
          Sigma.mk i '' U := by
        rw [Set.range_comp, Subtype.range_coe]
      exact hRange ▸ hEmb.isEmbedding.toHomeomorph.symm.isEmbedding.t2Space

/-- A topological space covered by an indexed family of open Hausdorff subspaces is locally
Hausdorff. -/
theorem isLocallyHausdorff_of_iUnion_isOpen {X : Type*} [TopologicalSpace X] {ι : Type*}
    {U : ι → Set X} (hopen : ∀ i, IsOpen (U i)) (ht2 : ∀ i, T2Space (U i))
    (hcov : ⋃ i, U i = Set.univ) : IsLocallyHausdorff X where
  exists_isOpen_t2Space x := by
    have hx : x ∈ ⋃ i, U i := hcov.symm ▸ Set.mem_univ x
    rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
    exact ⟨U i, hopen i, hxi, ht2 i⟩

end Constructions

section IndiscreteObstruction

/-- No nontrivial set equipped with the indiscrete topology `⊤` is locally Hausdorff. -/
theorem not_isLocallyHausdorff_top (X : Type*) [Nontrivial X] :
    ¬ @IsLocallyHausdorff X ⊤ := by
  let _ : TopologicalSpace X := ⊤
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  rintro ⟨h⟩
  rcases h x with ⟨U, hUopen, hxU, hUt2⟩
  have hU_univ : U = Set.univ := by
    have htop : IsOpen[⊤] U := hUopen
    rw [TopologicalSpace.isOpen_top_iff] at htop
    exact htop.resolve_left fun h0 ↦ by rw [h0] at hxU; exact hxU
  have hyU : y ∈ U := by rw [hU_univ]; exact Set.mem_univ y
  let a : U := ⟨x, hxU⟩
  let b : U := ⟨y, hyU⟩
  have hab : a ≠ b := fun h_eq ↦ hxy (congrArg Subtype.val h_eq)
  rcases hUt2.t2 hab with ⟨V₁, V₂, hV₁, _, haV₁, hbV₂, hdisj⟩
  rcases isOpen_induced_iff.mp hV₁ with ⟨W₁, hW₁, rfl⟩
  have hW₁_top : IsOpen[⊤] W₁ := hW₁
  rw [TopologicalSpace.isOpen_top_iff] at hW₁_top
  rcases hW₁_top with rfl | rfl
  · exact haV₁
  · exact Set.disjoint_left.mp hdisj (Set.mem_univ b) hbV₂

/-- Non-vacuity witness: $\mathbb{C}$ equipped with its Euclidean topology is a nontrivial locally
Hausdorff topological space. -/
theorem exists_nontrivial_isLocallyHausdorff :
    ∃ (X : Type) (t : TopologicalSpace X), Nontrivial X ∧ @IsLocallyHausdorff X t :=
  ⟨ℂ, inferInstance, inferInstance, inferInstance⟩

/-- Non-tautology witness: $\mathbb{C}$ equipped with the indiscrete topology `⊤` is a nontrivial
topological space that is not locally Hausdorff. -/
theorem exists_nontrivial_not_isLocallyHausdorff :
    ∃ (X : Type) (t : TopologicalSpace X), Nontrivial X ∧ ¬ @IsLocallyHausdorff X t :=
  ⟨ℂ, ⊤, inferInstance, not_isLocallyHausdorff_top ℂ⟩

end IndiscreteObstruction

section LineWithTwoOrigins

/-- The equivalence relation on $\mathbb{R} \times \mathrm{Bool}$ identifying $(x, b_1)$ and
$(x', b_2)$ whenever $x = x'$ and either $x \neq 0$ or $b_1 = b_2$. -/
@[expose, instance_reducible] def lineWithTwoOriginsSetoid : Setoid (ℝ × Bool) where
  r p q := p.1 = q.1 ∧ (p.1 ≠ 0 ∨ p.2 = q.2)
  iseqv := {
    refl p := ⟨rfl, Or.inr rfl⟩
    symm := by
      rintro ⟨x, b₁⟩ ⟨y, b₂⟩ ⟨hxy, h⟩
      refine ⟨hxy.symm, ?_⟩
      rcases h with hne | hb
      · exact Or.inl (hxy ▸ hne)
      · exact Or.inr hb.symm
    trans := by
      rintro ⟨x, b₁⟩ ⟨y, b₂⟩ ⟨z, b₃⟩ ⟨hxy, h₁⟩ ⟨hyz, h₂⟩
      refine ⟨hxy.trans hyz, ?_⟩
      rcases h₁ with hne | hb₁₂
      · exact Or.inl hne
      · rcases h₂ with hne | hb₂₃
        · exact Or.inl (hxy.symm ▸ hne)
        · exact Or.inr (hb₁₂.trans hb₂₃)
  }

/-- Explicit equational definition of the relation of `lineWithTwoOriginsSetoid`. -/
lemma lineWithTwoOriginsSetoid_rel_def (p q : ℝ × Bool) :
    lineWithTwoOriginsSetoid.r p q = (p.1 = q.1 ∧ (p.1 ≠ 0 ∨ p.2 = q.2)) := by
  rfl

/-- Equivalence characterization of the relation of `lineWithTwoOriginsSetoid`. -/
@[grind =]
lemma lineWithTwoOriginsSetoid_rel {p q : ℝ × Bool} :
    lineWithTwoOriginsSetoid.r p q ↔ p.1 = q.1 ∧ (p.1 ≠ 0 ∨ p.2 = q.2) := by
  rfl

/-- The *line with two origins* $(\mathbb{R} \times \{0, 1\}) / {\sim}$, obtained by gluing two
copies of the Euclidean line $\mathbb{R}$ along $\mathbb{R} \setminus \{0\}$ and endowed with the
quotient topology. -/
abbrev LineWithTwoOrigins : Type :=
  Quotient lineWithTwoOriginsSetoid

namespace LineWithTwoOrigins

/-- Canonical quotient map $\pi : \mathbb{R} \times \mathrm{Bool} \to L$ onto the line with two
origins. -/
def mk (p : ℝ × Bool) : LineWithTwoOrigins :=
  Quotient.mk lineWithTwoOriginsSetoid p

/-- Explicit equational unfolding of `LineWithTwoOrigins.mk`. -/
lemma mk_def (p : ℝ × Bool) : mk p = Quotient.mk lineWithTwoOriginsSetoid p := by
  rfl

/-- Two pairs in $\mathbb{R} \times \mathrm{Bool}$ have equal images under
`LineWithTwoOrigins.mk` iff they share their real coordinate and either that coordinate is nonzero
or their branch tags agree. -/
@[grind =]
lemma mk_eq_mk_iff {p q : ℝ × Bool} :
    mk p = mk q ↔ p.1 = q.1 ∧ (p.1 ≠ 0 ∨ p.2 = q.2) :=
  Quotient.eq

/-- The quotient map `LineWithTwoOrigins.mk` is continuous. -/
theorem continuous_mk : Continuous mk :=
  continuous_quotient_mk'

/-- The $b$-th chart inclusion $\iota_b : \mathbb{R} \to L$ sending $x$ to $\pi(x, b)$. -/
def chart (b : Bool) (x : ℝ) : LineWithTwoOrigins :=
  mk (x, b)

/-- Explicit equational unfolding of `LineWithTwoOrigins.chart`. -/
lemma chart_def (b : Bool) (x : ℝ) : chart b x = mk (x, b) := by
  rfl

/-- The $b$-th origin $o_b := \iota_b(0) = \pi(0, b)$ in `LineWithTwoOrigins`. -/
def origin (b : Bool) : LineWithTwoOrigins :=
  chart b 0

/-- Explicit equational unfolding of `LineWithTwoOrigins.origin`. -/
lemma origin_def (b : Bool) : origin b = chart b 0 := by
  rfl

/-- Evaluating the $b$-th chart at $0$ yields the $b$-th origin `origin b`. -/
@[simp, grind =]
lemma chart_zero (b : Bool) : chart b 0 = origin b := by
  rfl

/-- Away from $0 \in \mathbb{R}$, the two chart inclusions `chart false` and `chart true` agree. -/
theorem chart_eq_of_ne_zero {x : ℝ} (hx : x ≠ 0) (b₁ b₂ : Bool) :
    chart b₁ x = chart b₂ x :=
  mk_eq_mk_iff.mpr ⟨rfl, Or.inl hx⟩

/-- The two origins `origin false` and `origin true` of `LineWithTwoOrigins` are distinct. -/
@[simp]
theorem origin_false_ne_origin_true : origin false ≠ origin true := by
  intro h
  rw [origin_def, origin_def, chart_def, chart_def] at h
  have hrel := mk_eq_mk_iff.mp h
  simp at hrel

/-- The continuous coordinate projection $p : L \to \mathbb{R}$ induced by $(x, b) \mapsto x$. -/
def proj : LineWithTwoOrigins → ℝ :=
  Quotient.lift (s := lineWithTwoOriginsSetoid) Prod.fst fun _ _ h ↦ h.1

/-- Explicit equational unfolding of `LineWithTwoOrigins.proj`. -/
lemma proj_def : proj = Quotient.lift (s := lineWithTwoOriginsSetoid) Prod.fst fun _ _ h ↦ h.1 := by
  rfl

/-- The coordinate projection `proj` sends `mk p` to `p.1`. -/
@[simp, grind =]
lemma proj_mk (p : ℝ × Bool) : proj (mk p) = p.1 := by
  rfl

/-- The coordinate projection `proj` is a left inverse to every chart inclusion `chart b`. -/
@[simp, grind =]
lemma proj_chart (b : Bool) (x : ℝ) : proj (chart b x) = x := by
  rfl

/-- Both origins `origin b` project to $0 \in \mathbb{R}$ under `proj`. -/
@[simp, grind =]
lemma proj_origin (b : Bool) : proj (origin b) = 0 := by
  rfl

/-- The coordinate projection `LineWithTwoOrigins.proj` onto $\mathbb{R}$ is continuous. -/
theorem continuous_proj : Continuous proj :=
  continuous_fst.quotient_lift (s := lineWithTwoOriginsSetoid) fun _ _ h ↦ h.1

/-- Each chart map `chart b : ℝ → LineWithTwoOrigins` is continuous. -/
theorem continuous_chart (b : Bool) : Continuous (chart b) :=
  continuous_mk.comp (continuous_id.prodMk continuous_const)

/-- Each chart map `chart b : ℝ → LineWithTwoOrigins` is injective. -/
theorem chart_injective (b : Bool) : Function.Injective (chart b) :=
  fun _ _ hxy ↦ by simpa using congrArg proj hxy

private lemma preimage_mk_image_chart (b : Bool) (W : Set ℝ) :
    mk ⁻¹' (chart b '' W) =
      W ×ˢ {b} ∪ (W \ {0}) ×ˢ ({!b} : Set Bool) := by
  ext ⟨x, b'⟩
  simp only [Set.mem_preimage, Set.mem_image, chart_def, mk_eq_mk_iff, Set.mem_union,
    Set.mem_prod, Set.mem_singleton_iff, mem_sdiff]
  constructor
  · rintro ⟨y, hyW, hxy, hne | hbb'⟩
    · subst hxy
      by_cases hb : b' = b
      · exact Or.inl ⟨hyW, hb⟩
      · refine Or.inr ⟨⟨hyW, hne⟩, ?_⟩
        cases b <;> cases b' <;> simp_all
    · subst hxy
      exact Or.inl ⟨hyW, hbb'.symm⟩
  · rintro (⟨hxW, rfl⟩ | ⟨⟨hxW, hx0⟩, _⟩)
    · exact ⟨x, hxW, rfl, Or.inr rfl⟩
    · exact ⟨x, hxW, rfl, Or.inl hx0⟩

/-- Each chart inclusion `chart b : ℝ → LineWithTwoOrigins` is an open map. -/
theorem isOpenMap_chart (b : Bool) : IsOpenMap (chart b) := by
  intro W hW
  rw [(isQuotientMap_quotient_mk' (s := lineWithTwoOriginsSetoid)).isOpen_preimage.symm]
  change IsOpen (mk ⁻¹' (chart b '' W))
  rw [preimage_mk_image_chart]
  exact (hW.prod (isOpen_discrete {b})).union
    ((hW.sdiff isClosed_singleton).prod (isOpen_discrete {!b}))

/-- Each chart inclusion `chart b : ℝ → LineWithTwoOrigins` is a topological open embedding. -/
theorem isOpenEmbedding_chart (b : Bool) : IsOpenEmbedding (chart b) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_chart b) (chart_injective b) (isOpenMap_chart b)

/-- The image of each chart `chart b` is an open subset of `LineWithTwoOrigins`. -/
theorem isOpen_range_chart (b : Bool) : IsOpen (Set.range (chart b)) :=
  (isOpenEmbedding_chart b).isOpen_range

/-- The two open chart images `Set.range (chart false)` and `Set.range (chart true)` cover
`LineWithTwoOrigins`. -/
theorem iUnion_range_chart : (⋃ b : Bool, Set.range (chart b)) = Set.univ := by
  ext q
  simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
  exact Quotient.inductionOn q fun ⟨x, b⟩ ↦ ⟨b, x, rfl⟩

/-- The line with two origins is nontrivial. -/
instance instNontrivial : Nontrivial LineWithTwoOrigins :=
  ⟨⟨origin false, origin true, origin_false_ne_origin_true⟩⟩

/-- The line with two origins is locally Hausdorff. -/
instance instIsLocallyHausdorff : IsLocallyHausdorff LineWithTwoOrigins :=
  isLocallyHausdorff_of_iUnion_isOpen isOpen_range_chart
    (fun b ↦ (isOpenEmbedding_chart b).isEmbedding.toHomeomorph.symm.isEmbedding.t2Space)
    iUnion_range_chart

/-- The line with two origins is a $T_1$-space. -/
instance instT1Space : T1Space LineWithTwoOrigins :=
  IsLocallyHausdorff.t1Space LineWithTwoOrigins

/-- The line with two origins is not a Hausdorff (`T2Space`) topological space, because every pair
of open neighborhoods of `origin false` and `origin true` meets along positive real coordinates. -/
theorem not_t2Space : ¬ T2Space LineWithTwoOrigins := by
  intro _
  rcases t2_separation origin_false_ne_origin_true with ⟨V₀, V₁, hV₀, hV₁, ho₀, ho₁, hdisj⟩
  have hW : IsOpen (chart false ⁻¹' V₀ ∩ chart true ⁻¹' V₁) :=
    (hV₀.preimage (continuous_chart false)).inter (hV₁.preimage (continuous_chart true))
  have h0 : (0 : ℝ) ∈ chart false ⁻¹' V₀ ∩ chart true ⁻¹' V₁ := ⟨ho₀, ho₁⟩
  rcases Metric.isOpen_iff.mp hW 0 h0 with ⟨ε, hε, hball⟩
  have ht_pos : 0 < ε / 2 := half_pos hε
  have ht_mem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    linarith
  obtain ⟨ht₀, ht₁⟩ := hball ht_mem
  have heq : chart false (ε / 2) = chart true (ε / 2) :=
    chart_eq_of_ne_zero ht_pos.ne' false true
  exact Set.disjoint_left.mp hdisj ht₀ (heq ▸ ht₁)

end LineWithTwoOrigins

/-- There exists a nontrivial locally Hausdorff (and hence $T_1$) topological space that is not
Hausdorff (`T2Space`), witnessed by `LineWithTwoOrigins`. -/
theorem exists_isLocallyHausdorff_not_t2Space :
    ∃ (X : Type) (t : TopologicalSpace X),
      Nontrivial X ∧ @IsLocallyHausdorff X t ∧ @T1Space X t ∧ ¬ @T2Space X t :=
  ⟨LineWithTwoOrigins, inferInstance, inferInstance, inferInstance, inferInstance,
    LineWithTwoOrigins.not_t2Space⟩

end LineWithTwoOrigins

end TopologicalSpace
