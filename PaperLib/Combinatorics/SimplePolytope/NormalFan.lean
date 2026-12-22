module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Extreme
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Normal Fans and Nerve Rigidity of Simple $H$-Polytopes

This module develops the convex-geometric theory of facet $H$-polytopes in $\mathbb{R}^n$,
vertex representations of faces, completeness of outer normal fans, and normal-fan nerve rigidity
for compact simple facet $H$-polytopes.

## Main declarations

- `GeomHPolytope`: pure-data facet $H$-polytope `(normal, bound)` in `Fin n → ℝ`, with `carrier`,
  `facet`, `faceSet`, `strictInterior`, `activeFacets`, `geomNerve`, `vertices`, and `rescale`.
- `GeomHPolytope.normalCone`, `GeomHPolytope.inNormalCone`, `GeomHPolytope.HasCompleteNormalFan`,
  `GeomHPolytope.IsCompactSimpleHPolytope`: outer normal cones, complete normal fans, and compact
  simple facet $H$-polytopes.
- `GeomHPolytope.IsCompactSimpleHPolytope.faceSet_eq_convexHull_vertices`,
  `GeomHPolytope.IsCompactSimpleHPolytope.carrier_eq_convexHull_vertices`,
  `GeomHPolytope.IsCompactSimpleHPolytope.faceSet_eq_singleton`,
  `GeomHPolytope.IsCompactSimpleHPolytope.isMaxOn_sum_normal`,
  `GeomHPolytope.IsCompactSimpleHPolytope.hasCompleteVertexNormalFan`,
  `GeomHPolytope.IsCompactSimpleHPolytope.hasCompleteNormalFan`: vertex representation, unique
  vertex maximizers, and completeness of the normal fan of any compact simple $H$-polytope.
- `GeomHPolytope.geomNerve_eq_of_hasCompleteNormalFan_of_eq_normal`,
  `GeomHPolytope.geomNerve_eq_of_hasCompleteNormalFan`,
  `GeomHPolytope.nonempty_faceSet_iff_of_hasCompleteNormalFan`,
  `GeomHPolytope.IsCompactSimpleHPolytope.geomNerve_eq_of_normal_proportional`: nerve rigidity
  from equal or positively proportional outer normals, complete normal fan, and nerve containment.
-/

public section

open scoped Matrix

/-! ### 1. Geometric facet $H$-polytopes -/

/-- A geometric facet $H$-polytope in $\mathbb{R}^n$ with facet labels `F`, given by outer
normals `normal f : Fin n → ℝ` and upper bounds `bound f : ℝ`. -/
@[ext]
structure GeomHPolytope (F : Type*) (n : ℕ) where
  /-- Outer normal vector assigned to each facet label. -/
  normal : F → (Fin n → ℝ)
  /-- Upper half-space bound assigned to each facet label. -/
  bound : F → ℝ

namespace GeomHPolytope

section Basic

variable {F : Type*} {n : ℕ}

/-- The closed convex polyhedron $\{x \in \mathbb{R}^n \mid \forall f,\, \langle v_f, x \rangle
\le b_f\}$ cut out by the half-spaces of `P`. -/
def carrier (P : GeomHPolytope F n) : Set (Fin n → ℝ) :=
  {x | ∀ f : F, P.normal f ⬝ᵥ x ≤ P.bound f}

lemma carrier_def (P : GeomHPolytope F n) :
    P.carrier = {x | ∀ f : F, P.normal f ⬝ᵥ x ≤ P.bound f} := by rfl

@[simp, grind =]
lemma mem_carrier_iff {P : GeomHPolytope F n} {x : Fin n → ℝ} :
    x ∈ P.carrier ↔ ∀ f : F, P.normal f ⬝ᵥ x ≤ P.bound f := Iff.rfl

/-- The facet slice $\{x \in P \mid \langle v_f, x \rangle = b_f\}$ corresponding to `f : F`. -/
def facet (P : GeomHPolytope F n) (f : F) : Set (Fin n → ℝ) :=
  {x ∈ P.carrier | P.normal f ⬝ᵥ x = P.bound f}

lemma facet_def (P : GeomHPolytope F n) (f : F) :
    P.facet f = {x ∈ P.carrier | P.normal f ⬝ᵥ x = P.bound f} := by rfl

@[simp, grind =]
lemma mem_facet_iff {P : GeomHPolytope F n} {f : F} {x : Fin n → ℝ} :
    x ∈ P.facet f ↔ x ∈ P.carrier ∧ P.normal f ⬝ᵥ x = P.bound f := Iff.rfl

/-- The face intersection $P_\sigma = \{x \in P \mid \forall f \in \sigma,\, \langle v_f, x
\rangle = b_f\}$ determined by a finite facet collection `σ : Finset F`. -/
def faceSet (P : GeomHPolytope F n) (σ : Finset F) : Set (Fin n → ℝ) :=
  {x ∈ P.carrier | ∀ f ∈ σ, P.normal f ⬝ᵥ x = P.bound f}

lemma faceSet_def (P : GeomHPolytope F n) (σ : Finset F) :
    P.faceSet σ = {x ∈ P.carrier | ∀ f ∈ σ, P.normal f ⬝ᵥ x = P.bound f} := by rfl

@[simp, grind =]
lemma mem_faceSet_iff {P : GeomHPolytope F n} {σ : Finset F} {x : Fin n → ℝ} :
    x ∈ P.faceSet σ ↔ x ∈ P.carrier ∧ ∀ f ∈ σ, P.normal f ⬝ᵥ x = P.bound f := Iff.rfl

@[simp]
lemma faceSet_empty (P : GeomHPolytope F n) : P.faceSet ∅ = P.carrier := by
  ext x; simp

@[simp]
lemma faceSet_singleton (P : GeomHPolytope F n) (f : F) : P.faceSet {f} = P.facet f := by
  ext x; simp

lemma faceSet_subset_carrier (P : GeomHPolytope F n) (σ : Finset F) :
    P.faceSet σ ⊆ P.carrier := fun _ hx ↦ hx.1

lemma faceSet_anti (P : GeomHPolytope F n) {σ τ : Finset F} (hστ : σ ⊆ τ) :
    P.faceSet τ ⊆ P.faceSet σ :=
  fun _ hx ↦ ⟨hx.1, fun f hf ↦ hx.2 f (hστ hf)⟩

lemma faceSet_eq_iInter_facet (P : GeomHPolytope F n) {σ : Finset F} (hσ : σ.Nonempty) :
    P.faceSet σ = ⋂ f ∈ σ, P.facet f := by
  ext x
  simp only [mem_faceSet_iff, Set.mem_iInter, mem_facet_iff]
  obtain ⟨f₀, hf₀⟩ := hσ
  exact ⟨fun ⟨hx, h⟩ f hf ↦ ⟨hx, h f hf⟩, fun h ↦ ⟨(h f₀ hf₀).1, fun f hf ↦ (h f hf).2⟩⟩

lemma convex_carrier (P : GeomHPolytope F n) : Convex ℝ P.carrier := by
  intro x hx y hy a b ha hb hab f
  have h1 := mul_le_mul_of_nonneg_left (hx f) ha
  have h2 := mul_le_mul_of_nonneg_left (hy f) hb
  have hdot :
      P.normal f ⬝ᵥ (a • x + b • y) = a * (P.normal f ⬝ᵥ x) + b * (P.normal f ⬝ᵥ y) := by
    simp [dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
  rw [hdot]
  calc
    a * (P.normal f ⬝ᵥ x) + b * (P.normal f ⬝ᵥ y) ≤ a * P.bound f + b * P.bound f :=
      add_le_add h1 h2
    _ = P.bound f := by rw [← add_mul, hab, one_mul]

lemma convex_faceSet (P : GeomHPolytope F n) (σ : Finset F) : Convex ℝ (P.faceSet σ) := by
  intro x hx y hy a b ha hb hab
  refine ⟨P.convex_carrier hx.1 hy.1 ha hb hab, fun f hf ↦ ?_⟩
  have hdot :
      P.normal f ⬝ᵥ (a • x + b • y) = a * (P.normal f ⬝ᵥ x) + b * (P.normal f ⬝ᵥ y) := by
    simp [dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
  rw [hdot, hx.2 f hf, hy.2 f hf, ← add_mul, hab, one_mul]

private lemma continuous_dotProduct (v : Fin n → ℝ) :
    Continuous (fun x : Fin n → ℝ ↦ v ⬝ᵥ x) := by
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ v ⬝ᵥ x
      map_add' := fun x y ↦ dotProduct_add v x y
      map_smul' := fun a x ↦ by simp [dotProduct_smul] }
  exact L.continuous_of_finiteDimensional

lemma isClosed_carrier (P : GeomHPolytope F n) : IsClosed P.carrier := by
  have h : P.carrier = ⋂ f : F, {x : Fin n → ℝ | P.normal f ⬝ᵥ x ≤ P.bound f} := by
    ext x; simp
  rw [h]
  exact isClosed_iInter fun f ↦ isClosed_le (continuous_dotProduct (P.normal f)) continuous_const

lemma isClosed_faceSet (P : GeomHPolytope F n) (σ : Finset F) : IsClosed (P.faceSet σ) := by
  have h :
      P.faceSet σ = P.carrier ∩ ⋂ f ∈ σ, {x : Fin n → ℝ | P.normal f ⬝ᵥ x = P.bound f} := by
    ext x; simp
  rw [h]
  exact P.isClosed_carrier.inter
    (isClosed_biInter fun f _ ↦ isClosed_eq (continuous_dotProduct (P.normal f)) continuous_const)

/-- The strict interior $\{x \in \mathbb{R}^n \mid \forall f,\, \langle v_f, x \rangle < b_f\}$
defined by strict inequalities on all facets. -/
def strictInterior (P : GeomHPolytope F n) : Set (Fin n → ℝ) :=
  {x | ∀ f : F, P.normal f ⬝ᵥ x < P.bound f}

lemma strictInterior_def (P : GeomHPolytope F n) :
    P.strictInterior = {x | ∀ f : F, P.normal f ⬝ᵥ x < P.bound f} := by rfl

@[simp, grind =]
lemma mem_strictInterior_iff {P : GeomHPolytope F n} {x : Fin n → ℝ} :
    x ∈ P.strictInterior ↔ ∀ f : F, P.normal f ⬝ᵥ x < P.bound f := Iff.rfl

lemma strictInterior_subset_carrier (P : GeomHPolytope F n) : P.strictInterior ⊆ P.carrier :=
  fun _ hx f ↦ (hx f).le

lemma strictInterior_eq_interior [Finite F] (P : GeomHPolytope F n)
    (hne : ∀ f : F, P.normal f ≠ 0) : P.strictInterior = interior P.carrier := by
  refine subset_antisymm ?_ ?_
  · refine interior_maximal P.strictInterior_subset_carrier ?_
    have h : P.strictInterior = ⋂ f : F, {x : Fin n → ℝ | P.normal f ⬝ᵥ x < P.bound f} := by
      ext x; simp
    rw [h]
    exact isOpen_iInter_of_finite fun f ↦
      isOpen_lt (continuous_dotProduct (P.normal f)) continuous_const
  · intro x hx f
    have hxP : x ∈ P.carrier := interior_subset hx
    refine (hxP f).lt_of_ne fun heq ↦ ?_
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
    obtain ⟨δ, hδ, hball⟩ := hx
    have hnorm : 0 < ‖P.normal f‖ := norm_pos_iff.mpr (hne f)
    have hdot_pos : 0 < P.normal f ⬝ᵥ P.normal f := by
      have hne0 : ∃ i, P.normal f i ≠ 0 := Function.ne_iff.mp (hne f)
      obtain ⟨i₀, hi₀⟩ := hne0
      exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (P.normal f i))
        ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
    set t : ℝ := δ / (2 * ‖P.normal f‖)
    have ht : 0 < t := div_pos hδ (by positivity)
    have hxball : x + t • P.normal f ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg ht.le]
      have hcalc : t * ‖P.normal f‖ = δ / 2 := by
        dsimp only [t]
        field_simp
      linarith
    have hmem : x + t • P.normal f ∈ P.carrier := hball hxball
    have hle := hmem f
    have hdot : P.normal f ⬝ᵥ (x + t • P.normal f) =
        P.normal f ⬝ᵥ x + t * (P.normal f ⬝ᵥ P.normal f) := by
      simp [dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
    rw [hdot, heq] at hle
    linarith [mul_pos ht hdot_pos]

/-- Positive rescaling of each facet inequality by `(λ f) > 0`. -/
def rescale (P : GeomHPolytope F n) (lam : F → ℝ) : GeomHPolytope F n where
  normal f := lam f • P.normal f
  bound f := lam f * P.bound f

lemma rescale_def (P : GeomHPolytope F n) (lam : F → ℝ) :
    P.rescale lam = ⟨fun f ↦ lam f • P.normal f, fun f ↦ lam f * P.bound f⟩ := by rfl

@[simp, grind =]
lemma rescale_normal (P : GeomHPolytope F n) (lam : F → ℝ) (f : F) :
    (P.rescale lam).normal f = lam f • P.normal f := by rfl

@[simp, grind =]
lemma rescale_bound (P : GeomHPolytope F n) (lam : F → ℝ) (f : F) :
    (P.rescale lam).bound f = lam f * P.bound f := by rfl

lemma rescale_carrier_eq {P : GeomHPolytope F n} {lam : F → ℝ} (hlam : ∀ f, 0 < lam f) :
    (P.rescale lam).carrier = P.carrier := by
  ext x
  simp only [mem_carrier_iff, rescale_normal, rescale_bound]
  refine forall_congr' fun f ↦ ?_
  have hdot : (lam f • P.normal f) ⬝ᵥ x = lam f * (P.normal f ⬝ᵥ x) := by
    simp [dotProduct, Finset.mul_sum, mul_assoc]
  rw [hdot, mul_le_mul_iff_right₀ (hlam f)]

lemma rescale_faceSet_eq {P : GeomHPolytope F n} {lam : F → ℝ} (hlam : ∀ f, 0 < lam f)
    (σ : Finset F) : (P.rescale lam).faceSet σ = P.faceSet σ := by
  ext x
  simp only [mem_faceSet_iff, rescale_carrier_eq hlam, rescale_normal, rescale_bound]
  refine and_congr_right fun _ ↦ forall₂_congr fun f _ ↦ ?_
  have hdot : (lam f • P.normal f) ⬝ᵥ x = lam f * (P.normal f ⬝ᵥ x) := by
    simp [dotProduct, Finset.mul_sum, mul_assoc]
  rw [hdot, mul_right_inj' (hlam f).ne']

section FiniteFacets

variable [Fintype F]

/-- The finset of facet labels whose inequality holds with equality at `x`. -/
noncomputable def activeFacets (P : GeomHPolytope F n) (x : Fin n → ℝ) : Finset F :=
  @Finset.filter F (fun f ↦ P.normal f ⬝ᵥ x = P.bound f) (Classical.decPred _) Finset.univ

lemma activeFacets_def (P : GeomHPolytope F n) (x : Fin n → ℝ) :
    P.activeFacets x =
      @Finset.filter F (fun f ↦ P.normal f ⬝ᵥ x = P.bound f) (Classical.decPred _) Finset.univ :=
  by rfl

@[simp, grind =]
lemma mem_activeFacets_iff {P : GeomHPolytope F n} {x : Fin n → ℝ} {f : F} :
    f ∈ P.activeFacets x ↔ P.normal f ⬝ᵥ x = P.bound f := by
  simp [activeFacets]

lemma subset_activeFacets_iff_mem_faceSet {P : GeomHPolytope F n} {σ : Finset F}
    {x : Fin n → ℝ} (hx : x ∈ P.carrier) : σ ⊆ P.activeFacets x ↔ x ∈ P.faceSet σ := by
  simp [Finset.subset_iff, hx]

@[simp]
lemma activeFacets_rescale {P : GeomHPolytope F n} {lam : F → ℝ} (hlam : ∀ f, 0 < lam f)
    (x : Fin n → ℝ) : (P.rescale lam).activeFacets x = P.activeFacets x := by
  ext f
  simp only [mem_activeFacets_iff, rescale_normal, rescale_bound]
  have hdot : (lam f • P.normal f) ⬝ᵥ x = lam f * (P.normal f ⬝ᵥ x) := by
    simp [dotProduct, Finset.mul_sum, mul_assoc]
  rw [hdot, mul_right_inj' (hlam f).ne']

/-- The geometric facet nerve consisting of all facet collections `σ` with nonempty
intersection `P.faceSet σ`. -/
noncomputable def geomNerve (P : GeomHPolytope F n) : Finset (Finset F) :=
  @Finset.filter (Finset F) (fun σ ↦ (P.faceSet σ).Nonempty) (Classical.decPred _) Finset.univ

lemma geomNerve_def (P : GeomHPolytope F n) :
    P.geomNerve =
      @Finset.filter (Finset F) (fun σ ↦ (P.faceSet σ).Nonempty) (Classical.decPred _)
        Finset.univ := by rfl

@[simp, grind =]
lemma mem_geomNerve_iff {P : GeomHPolytope F n} {σ : Finset F} :
    σ ∈ P.geomNerve ↔ (P.faceSet σ).Nonempty := by
  simp [geomNerve]

/-- The set of vertices of `P`: points in `P.carrier` lying on exactly `n` facets. -/
def vertices (P : GeomHPolytope F n) : Set (Fin n → ℝ) :=
  {w ∈ P.carrier | (P.activeFacets w).card = n}

lemma vertices_def (P : GeomHPolytope F n) :
    P.vertices = {w ∈ P.carrier | (P.activeFacets w).card = n} := by rfl

@[simp, grind =]
lemma mem_vertices_iff {P : GeomHPolytope F n} {w : Fin n → ℝ} :
    w ∈ P.vertices ↔ w ∈ P.carrier ∧ (P.activeFacets w).card = n := Iff.rfl

@[simp]
lemma rescale_vertices_eq {P : GeomHPolytope F n} {lam : F → ℝ} (hlam : ∀ f, 0 < lam f) :
    (P.rescale lam).vertices = P.vertices := by
  ext w
  simp [rescale_carrier_eq hlam, activeFacets_rescale hlam]

end FiniteFacets

end Basic

/-! ### 2. Normal cones, complete normal fans, and compact simple $H$-polytopes -/

section NormalFan

variable {F : Type*} {n : ℕ}

/-- The outer normal cone of `P` at face `σ` as a Mathlib `PointedCone`. -/
def normalCone (P : GeomHPolytope F n) (σ : Finset F) : PointedCone ℝ (Fin n → ℝ) :=
  PointedCone.hull ℝ (P.normal '' (σ : Set F))

/-- Membership of `c` in the conical hull of `{P.normal f | f ∈ σ}`. -/
def inNormalCone (P : GeomHPolytope F n) (σ : Finset F) (c : Fin n → ℝ) : Prop :=
  ∃ μ : F → ℝ, (∀ f ∈ σ, 0 ≤ μ f) ∧ c = ∑ f ∈ σ, μ f • P.normal f

lemma inNormalCone_def (P : GeomHPolytope F n) (σ : Finset F) (c : Fin n → ℝ) :
    P.inNormalCone σ c =
      (∃ μ : F → ℝ, (∀ f ∈ σ, 0 ≤ μ f) ∧ c = ∑ f ∈ σ, μ f • P.normal f) := by rfl

@[simp, grind =]
lemma inNormalCone_iff {P : GeomHPolytope F n} {σ : Finset F} {c : Fin n → ℝ} :
    P.inNormalCone σ c ↔ ∃ μ : F → ℝ, (∀ f ∈ σ, 0 ≤ μ f) ∧ c = ∑ f ∈ σ, μ f • P.normal f :=
  Iff.rfl

lemma inNormalCone_iff_mem_normalCone (P : GeomHPolytope F n) (σ : Finset F) (c : Fin n → ℝ) :
    P.inNormalCone σ c ↔ c ∈ P.normalCone σ := by
  classical
  constructor
  · rintro ⟨μ, hμ, rfl⟩
    refine Submodule.sum_mem _ fun f hf ↦ ?_
    exact PointedCone.smul_mem _ (hμ f hf)
      (PointedCone.subset_hull ⟨f, hf, rfl⟩)
  · intro hc
    rw [normalCone, PointedCone.mem_hull_set] at hc
    obtain ⟨g, hsupp, hg0, rfl⟩ := hc
    have hchoose : ∀ y ∈ g.support, ∃ f ∈ σ, P.normal f = y := fun y hy ↦ by
      obtain ⟨f, hf, hfy⟩ := hsupp hy
      exact ⟨f, hf, hfy⟩
    choose f_of hf_mem hf_eq using hchoose
    let μ : F → ℝ :=
      fun f ↦ ∑ y ∈ g.support.attach, if f_of y.val y.property = f then g y.val else 0
    refine ⟨μ, fun f _ ↦ Finset.sum_nonneg fun y _ ↦ ?_, ?_⟩
    · split_ifs
      · exact hg0 y.val
      · exact le_rfl
    have hsum1 : (∑ f ∈ σ, μ f • P.normal f) =
        ∑ y ∈ g.support.attach, g y.val • P.normal (f_of y.val y.property) := by
      simp only [μ, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp [ite_smul, hf_mem y.val y.property]
    rw [hsum1, Finsupp.sum]
    rw [← Finset.sum_attach (s := g.support) (f := fun y ↦ g y • y)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hf_eq y.val y.property]

/-- `P` has a complete normal fan if every vector `c : Fin n → ℝ` lies in the outer normal
cone of some nonempty face `P.faceSet σ`. -/
def HasCompleteNormalFan (P : GeomHPolytope F n) : Prop :=
  ∀ c : Fin n → ℝ, ∃ σ : Finset F, (P.faceSet σ).Nonempty ∧ P.inNormalCone σ c

lemma hasCompleteNormalFan_def (P : GeomHPolytope F n) :
    P.HasCompleteNormalFan =
      (∀ c : Fin n → ℝ, ∃ σ : Finset F, (P.faceSet σ).Nonempty ∧ P.inNormalCone σ c) := by rfl

@[simp, grind =]
lemma hasCompleteNormalFan_iff {P : GeomHPolytope F n} :
    P.HasCompleteNormalFan ↔
      ∀ c : Fin n → ℝ, ∃ σ : Finset F, (P.faceSet σ).Nonempty ∧ P.inNormalCone σ c := Iff.rfl

lemma HasCompleteNormalFan.rescale {P : GeomHPolytope F n} (hP : P.HasCompleteNormalFan)
    {lam : F → ℝ} (hlam : ∀ f, 0 < lam f) : (P.rescale lam).HasCompleteNormalFan := by
  intro c
  obtain ⟨σ, hσ, μ, hμ, rfl⟩ := hP c
  refine ⟨σ, (P.rescale_faceSet_eq hlam σ).symm ▸ hσ, fun f ↦ μ f / lam f,
    fun f hf ↦ div_nonneg (hμ f hf) (hlam f).le, ?_⟩
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [rescale_normal, smul_smul, div_mul_cancel₀ _ (hlam f).ne']

/-- A facet $H$-polytope `P` on a finite facet set `F` is *compact simple* if `P.carrier` is
bounded, `P.strictInterior` is nonempty, every facet inequality is irredundant, and the active
normals at every nonempty face are linearly independent in `ℝⁿ`. -/
structure IsCompactSimpleHPolytope [Fintype F] (P : GeomHPolytope F n) : Prop where
  /-- The carrier polyhedron is bounded (hence compact). -/
  isBounded : Bornology.IsBounded P.carrier
  /-- The strict interior `{x | ∀ f, v_f ⬝ x < b_f}` is nonempty. -/
  interior_nonempty : P.strictInterior.Nonempty
  /-- Every facet `f` is uniquely active at some point of `P.carrier`. -/
  irredundant : ∀ f : F, ∃ x ∈ P.carrier, P.activeFacets x = {f}
  /-- For every nonempty face `P_σ`, the outer normals `{v_f | f ∈ σ}` are linearly independent. -/
  geomSimple : ∀ σ : Finset F, (P.faceSet σ).Nonempty →
    LinearIndependent ℝ (fun f : σ ↦ P.normal f.val)

lemma isCompactSimpleHPolytope_iff [Fintype F] {P : GeomHPolytope F n} :
    P.IsCompactSimpleHPolytope ↔
      Bornology.IsBounded P.carrier ∧
      P.strictInterior.Nonempty ∧
      (∀ f : F, ∃ x ∈ P.carrier, P.activeFacets x = {f}) ∧
      (∀ σ : Finset F, (P.faceSet σ).Nonempty → LinearIndependent ℝ (fun f : σ ↦ P.normal f.val)) :=
  ⟨fun h ↦ ⟨h.isBounded, h.interior_nonempty, h.irredundant, h.geomSimple⟩,
   fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

namespace IsCompactSimpleHPolytope

variable [Fintype F] {P : GeomHPolytope F n}

lemma rescale (hP : P.IsCompactSimpleHPolytope) {lam : F → ℝ} (hlam : ∀ f, 0 < lam f) :
    (P.rescale lam).IsCompactSimpleHPolytope := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [rescale_carrier_eq hlam] using hP.isBounded
  · obtain ⟨x, hx⟩ := hP.interior_nonempty
    refine ⟨x, fun f ↦ ?_⟩
    have hdot : (lam f • P.normal f) ⬝ᵥ x = lam f * (P.normal f ⬝ᵥ x) := by
      simp [dotProduct, Finset.mul_sum, mul_assoc]
    simpa [rescale_normal, rescale_bound, hdot] using mul_lt_mul_of_pos_left (hx f) (hlam f)
  · intro f
    obtain ⟨x, hxP, hact⟩ := hP.irredundant f
    exact ⟨x, (rescale_carrier_eq hlam).symm ▸ hxP, by simpa [activeFacets_rescale hlam] using hact⟩
  · intro σ hσ
    rw [rescale_faceSet_eq hlam] at hσ
    have hli := hP.geomSimple σ hσ
    have hunit : ∀ f : σ, IsUnit (lam f.val) := fun f ↦ (hlam f.val).ne'.isUnit
    exact hli.units_smul (fun f ↦ (hunit f).unit)

lemma isCompact (hP : P.IsCompactSimpleHPolytope) : IsCompact P.carrier :=
  Metric.isCompact_of_isClosed_isBounded P.isClosed_carrier hP.isBounded

lemma isCompact_faceSet (hP : P.IsCompactSimpleHPolytope) (σ : Finset F) :
    IsCompact (P.faceSet σ) :=
  hP.isCompact.of_isClosed_subset (P.isClosed_faceSet σ) (P.faceSet_subset_carrier σ)

lemma nonempty (hP : P.IsCompactSimpleHPolytope) : P.carrier.Nonempty :=
  let ⟨x, hx⟩ := hP.interior_nonempty
  ⟨x, P.strictInterior_subset_carrier hx⟩

lemma normal_ne_zero (hP : P.IsCompactSimpleHPolytope) (f : F) : P.normal f ≠ 0 := by
  obtain ⟨x, hxP, hact⟩ := hP.irredundant f
  have hne : (P.faceSet {f}).Nonempty :=
    ⟨x, hxP, fun g hg ↦ by
      rw [Finset.mem_singleton.mp hg, ← mem_activeFacets_iff, hact]
      exact Finset.mem_singleton_self f⟩
  have hli := hP.geomSimple {f} hne
  exact hli.ne_zero ⟨f, Finset.mem_singleton_self f⟩

lemma strictInterior_eq_interior (hP : P.IsCompactSimpleHPolytope) :
    P.strictInterior = interior P.carrier :=
  P.strictInterior_eq_interior hP.normal_ne_zero

lemma card_le_of_nonempty_faceSet (hP : P.IsCompactSimpleHPolytope) {σ : Finset F}
    (hσ : (P.faceSet σ).Nonempty) : σ.card ≤ n := by
  have hli := hP.geomSimple σ hσ
  simpa [Module.finrank_fin_fun] using hli.fintype_card_le_finrank

lemma mem_vertices_of_card_eq (hP : P.IsCompactSimpleHPolytope) {σ : Finset F}
    {w : Fin n → ℝ} (hw : w ∈ P.faceSet σ) (hcard : σ.card = n) :
    w ∈ P.vertices ∧ P.activeFacets w = σ := by
  have hsub : σ ⊆ P.activeFacets w := (subset_activeFacets_iff_mem_faceSet hw.1).mpr hw
  have hle : (P.activeFacets w).card ≤ n :=
    hP.card_le_of_nonempty_faceSet
      ⟨w, (subset_activeFacets_iff_mem_faceSet hw.1).mp Finset.Subset.rfl⟩
  have heq : P.activeFacets w = σ :=
    (Finset.eq_of_subset_of_card_le hsub (hle.trans hcard.symm.le)).symm
  exact ⟨⟨hw.1, by rw [heq, hcard]⟩, heq⟩

omit [Fintype F] in
private lemma span_eq_top_of_card_eq {σ : Finset F}
    (hli : LinearIndependent ℝ (fun f : σ ↦ P.normal f.val))
    (hcard : σ.card = n) : Submodule.span ℝ (Set.range fun f : σ ↦ P.normal f.val) = ⊤ := by
  have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range fun f : σ ↦ P.normal f.val)) =
      Module.finrank ℝ (Fin n → ℝ) := by
    rw [finrank_span_eq_card hli, Fintype.card_coe, hcard, Module.finrank_fin_fun]
  exact Submodule.eq_top_of_finrank_eq hfin

/-- A full-rank nonempty face `P.faceSet σ` (`σ.card = n`) consists of a unique vertex. -/
theorem faceSet_eq_singleton (hP : P.IsCompactSimpleHPolytope) {σ : Finset F}
    (hσ : (P.faceSet σ).Nonempty) (hcard : σ.card = n) :
    ∃ w ∈ P.vertices, P.faceSet σ = {w} ∧ P.activeFacets w = σ := by
  obtain ⟨w, hw⟩ := hσ
  obtain ⟨hwv, hact⟩ := hP.mem_vertices_of_card_eq hw hcard
  refine ⟨w, hwv, Set.Subset.antisymm (fun y hy ↦ ?_) (Set.singleton_subset_iff.mpr hw), hact⟩
  have hli := hP.geomSimple σ ⟨w, hw⟩
  have hspan : Submodule.span ℝ (Set.range fun f : σ ↦ P.normal f.val) = ⊤ :=
    span_eq_top_of_card_eq hli hcard
  have hdiff : ∀ z : Fin n → ℝ, z ⬝ᵥ (y - w) = 0 := fun z ↦ by
    have hz : z ∈ Submodule.span ℝ (Set.range fun f : σ ↦ P.normal f.val) := by
      rw [hspan]; exact Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨f, rfl⟩ := hu
      simp only [dotProduct_sub]
      rw [hy.2 f.val f.property, hw.2 f.val f.property, sub_self]
    | zero => simp
    | add u v _ _ hu hv => rw [add_dotProduct, hu, hv, add_zero]
    | smul a u _ hu => rw [smul_dotProduct, hu, smul_eq_mul, mul_zero]
  have hzero : (y - w) ⬝ᵥ (y - w) = 0 := hdiff (y - w)
  have hyw : y - w = 0 := by
    ext i
    have hle : (y - w) i * (y - w) i ≤ 0 := by
      rw [← hzero]
      exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg ((y - w) j)) (Finset.mem_univ i)
    exact mul_self_eq_zero.mp (le_antisymm hle (mul_self_nonneg _))
  exact Set.mem_singleton_iff.mpr (sub_eq_zero.mp hyw)

omit [Fintype F] in
private lemma exists_ne_zero_dotProduct_eq_zero {P : GeomHPolytope F n}
    (σ : Finset F) (hcard : σ.card < n) :
    ∃ z : Fin n → ℝ, z ≠ 0 ∧ ∀ f ∈ σ, P.normal f ⬝ᵥ z = 0 := by
  let L : (Fin n → ℝ) →ₗ[ℝ] (σ → ℝ) :=
    { toFun := fun z f ↦ P.normal f.val ⬝ᵥ z
      map_add' := fun x y ↦ by ext f; simp [dotProduct_add]
      map_smul' := fun a x ↦ by ext f; simp [dotProduct_smul] }
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    have h1 := L.finrank_range_add_finrank_ker
    rw [hbot, finrank_bot, add_zero] at h1
    have h2 : Module.finrank ℝ (LinearMap.range L) ≤ Module.finrank ℝ (σ → ℝ) :=
      Submodule.finrank_le (LinearMap.range L)
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_fin] at h1 h2
    omega
  obtain ⟨z, hzker, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨z, hz0, fun f hf ↦ ?_⟩
  have := congr_fun (LinearMap.mem_ker.mp hzker) ⟨f, hf⟩
  simpa [L] using this

private lemma convexHull_vertices_faceSet_aux (hP : P.IsCompactSimpleHPolytope) :
    ∀ k : ℕ, ∀ σ : Finset F, (P.faceSet σ).Nonempty → n - σ.card = k →
      P.faceSet σ = convexHull ℝ (P.vertices ∩ P.faceSet σ) := by
  classical
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro σ hσ hk
    have hle : σ.card ≤ n := hP.card_le_of_nonempty_faceSet hσ
    rcases eq_or_lt_of_le hle with hcard | hlt
    · obtain ⟨w, hwv, hfw, _⟩ := hP.faceSet_eq_singleton hσ hcard
      rw [hfw]
      have hinter : P.vertices ∩ {w} = {w} :=
        Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hwv)
      rw [hinter, convexHull_singleton]
    · refine Set.Subset.antisymm (fun x hx ↦ ?_) ?_
      · by_cases hact : P.activeFacets x = σ
        · obtain ⟨z, hz0, hzdot⟩ := exists_ne_zero_dotProduct_eq_zero (P := P) σ hlt
          let S : Set ℝ := {t : ℝ | x + t • z ∈ P.faceSet σ}
          have hS0 : (0 : ℝ) ∈ S := by
            change x + (0 : ℝ) • z ∈ P.faceSet σ
            rwa [zero_smul, add_zero]
          have hSclosed : IsClosed S :=
            (P.isClosed_faceSet σ).preimage
              (continuous_const.add (continuous_id.smul continuous_const))
          have hSbdd : Bornology.IsBounded S := by
            obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hP.isBounded
            rw [Metric.isBounded_iff_subset_closedBall 0]
            refine ⟨(R + ‖x‖) / ‖z‖, fun t ht ↦ ?_⟩
            have hxt : ‖x + t • z‖ ≤ R := by
              simpa [Metric.mem_closedBall, dist_zero_right] using
                hR (P.faceSet_subset_carrier σ ht)
            have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
            rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, le_div_iff₀ hzpos]
            calc
              |t| * ‖z‖ = ‖t • z‖ := (norm_smul t z).symm
              _ = ‖(x + t • z) - x‖ := by simp
              _ ≤ ‖x + t • z‖ + ‖x‖ := norm_sub_le _ _
              _ ≤ R + ‖x‖ := by gcongr
          have hScomp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hSclosed hSbdd
          obtain ⟨tMax, htMaxS, hmax⟩ := hScomp.exists_isMaxOn ⟨0, hS0⟩ continuousOn_id
          obtain ⟨tMin, htMinS, hmin⟩ := hScomp.exists_isMinOn ⟨0, hS0⟩ continuousOn_id
          have hslack : ∀ f ∉ σ, P.normal f ⬝ᵥ x < P.bound f := fun f hf ↦
            (hx.1 f).lt_of_ne fun heq ↦ hf (hact ▸ mem_activeFacets_iff.mpr heq)
          have exists_step :
              ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| ≤ δ → x + t • z ∈ P.faceSet σ := by
            by_cases hc : (Finset.univ \ σ).Nonempty
            · set M := ∑ f : F, |P.normal f ⬝ᵥ z| + 1
              have hsum_nonneg : 0 ≤ ∑ f : F, |P.normal f ⬝ᵥ z| :=
                Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
              have hM : 0 < M := by dsimp only [M]; linarith
              set m := Finset.inf' (Finset.univ \ σ) hc fun f ↦ P.bound f - P.normal f ⬝ᵥ x
              have hm : 0 < m := (Finset.lt_inf'_iff hc).mpr fun f hf ↦
                sub_pos.mpr (hslack f (Finset.mem_sdiff.mp hf).2)
              refine ⟨m / M, div_pos hm hM, fun t ht ↦ ⟨fun f ↦ ?_, fun f hf ↦ ?_⟩⟩
              · by_cases hfσ : f ∈ σ
                · rw [dotProduct_add, dotProduct_smul, hzdot f hfσ, smul_eq_mul, mul_zero,
                    add_zero]
                  exact (hx.2 f hfσ).le
                · have hfm : m ≤ P.bound f - P.normal f ⬝ᵥ x :=
                    Finset.inf'_le _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ f, hfσ⟩)
                  have hfM : |P.normal f ⬝ᵥ z| ≤ M := by
                    have h1 : |P.normal f ⬝ᵥ z| ≤ ∑ g : F, |P.normal g ⬝ᵥ z| :=
                      Finset.single_le_sum (f := fun g ↦ |P.normal g ⬝ᵥ z|)
                        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ f)
                    linarith
                  have hprod : |t * (P.normal f ⬝ᵥ z)| ≤ m := by
                    rw [abs_mul]
                    calc
                      |t| * |P.normal f ⬝ᵥ z| ≤ (m / M) * M :=
                        mul_le_mul ht hfM (abs_nonneg _) (div_nonneg hm.le hM.le)
                      _ = m := div_mul_cancel₀ _ hM.ne'
                  rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
                  linarith [le_abs_self (t * (P.normal f ⬝ᵥ z))]
              · rw [dotProduct_add, dotProduct_smul, hzdot f hf, smul_eq_mul, mul_zero, add_zero,
                  hx.2 f hf]
            · rw [Finset.not_nonempty_iff_eq_empty] at hc
              refine ⟨1, one_pos, fun t _ ↦ ⟨fun f ↦ ?_, fun f hf ↦ ?_⟩⟩
              · have hfσ : f ∈ σ := by
                  by_contra hn
                  have hmem : f ∈ Finset.univ \ σ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ f, hn⟩
                  rw [hc] at hmem
                  exact Finset.notMem_empty f hmem
                rw [dotProduct_add, dotProduct_smul, hzdot f hfσ, smul_eq_mul, mul_zero, add_zero]
                exact (hx.2 f hfσ).le
              · rw [dotProduct_add, dotProduct_smul, hzdot f hf, smul_eq_mul, mul_zero, add_zero,
                  hx.2 f hf]
          obtain ⟨δ, hδ, hδmem⟩ := exists_step
          have htMax_pos : 0 < tMax := hδ.trans_le (hmax (hδmem δ (by simp [abs_of_pos hδ])))
          have htMin_neg : tMin < 0 := by
            have hle_min : tMin ≤ -δ := hmin (hδmem (-δ) (by simp [abs_of_pos hδ]))
            linarith
          have hstrict_sub : ∀ (y : Fin n → ℝ) (hy : y ∈ P.faceSet σ),
              (∃ f ∉ σ, P.normal f ⬝ᵥ y = P.bound f) →
              y ∈ convexHull ℝ (P.vertices ∩ P.faceSet σ) := by
            rintro y hy ⟨f₀, hf₀, hf₀eq⟩
            have hsuby : insert f₀ σ ⊆ P.activeFacets y := by
              intro g hg
              rcases Finset.mem_insert.mp hg with rfl | hgσ
              · exact mem_activeFacets_iff.mpr hf₀eq
              · exact mem_activeFacets_iff.mpr (hy.2 g hgσ)
            have hlt_k : n - (P.activeFacets y).card < k := by
              have hcard_ins : σ.card + 1 ≤ (P.activeFacets y).card := by
                rw [← Finset.card_insert_of_notMem hf₀]
                exact Finset.card_le_card hsuby
              omega
            have hyeq := ih (n - (P.activeFacets y).card) hlt_k (P.activeFacets y)
              ⟨y, (subset_activeFacets_iff_mem_faceSet hy.1).mp Finset.Subset.rfl⟩ rfl
            have hyface : y ∈ P.faceSet (P.activeFacets y) :=
              (subset_activeFacets_iff_mem_faceSet hy.1).mp Finset.Subset.rfl
            rw [hyeq] at hyface
            exact convexHull_mono (Set.inter_subset_inter_right _
              (P.faceSet_anti ((subset_activeFacets_iff_mem_faceSet hy.1).mpr hy))) hyface
          have exists_new_facet : ∀ (y : Fin n → ℝ) (hy : y ∈ P.faceSet σ) (sgn : ℝ),
              sgn ≠ 0 → (∀ ε > 0, ¬ y + (sgn * ε) • z ∈ P.faceSet σ) →
              ∃ f ∉ σ, P.normal f ⬝ᵥ y = P.bound f := by
            intro y hy sgn _ hnot
            by_contra! hno
            have hslacky : ∀ f ∉ σ, P.normal f ⬝ᵥ y < P.bound f :=
              fun f hf ↦ (hy.1 f).lt_of_ne (hno f hf)
            have hmem_eps : ∃ ε : ℝ, 0 < ε ∧ y + (sgn * ε) • z ∈ P.faceSet σ := by
              by_cases hc : (Finset.univ \ σ).Nonempty
              · set M := |sgn| * (∑ f : F, |P.normal f ⬝ᵥ z|) + 1
                have hsum_nonneg : 0 ≤ ∑ f : F, |P.normal f ⬝ᵥ z| :=
                  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
                have hM : 0 < M := by dsimp only [M]; nlinarith [abs_nonneg sgn]
                set m := Finset.inf' (Finset.univ \ σ) hc fun f ↦ P.bound f - P.normal f ⬝ᵥ y
                have hm : 0 < m := (Finset.lt_inf'_iff hc).mpr fun f hf ↦
                  sub_pos.mpr (hslacky f (Finset.mem_sdiff.mp hf).2)
                refine ⟨m / M, div_pos hm hM, ⟨fun f ↦ ?_, fun f hf ↦ ?_⟩⟩
                · by_cases hfσ : f ∈ σ
                  · rw [dotProduct_add, dotProduct_smul, hzdot f hfσ, smul_eq_mul, mul_zero,
                      add_zero]
                    exact (hy.2 f hfσ).le
                  · have hfm : m ≤ P.bound f - P.normal f ⬝ᵥ y :=
                      Finset.inf'_le _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ f, hfσ⟩)
                    have hfM : |sgn| * |P.normal f ⬝ᵥ z| ≤ M := by
                      have h1 : |P.normal f ⬝ᵥ z| ≤ ∑ g : F, |P.normal g ⬝ᵥ z| :=
                        Finset.single_le_sum (f := fun g ↦ |P.normal g ⬝ᵥ z|)
                          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ f)
                      nlinarith [abs_nonneg sgn]
                    have hprod : |(sgn * (m / M)) * (P.normal f ⬝ᵥ z)| ≤ m := by
                      rw [abs_mul, abs_mul, abs_of_pos (div_pos hm hM), mul_assoc, mul_comm (m / M),
                        ← mul_assoc]
                      calc
                        |sgn| * |P.normal f ⬝ᵥ z| * (m / M) ≤ M * (m / M) :=
                          mul_le_mul_of_nonneg_right hfM (div_nonneg hm.le hM.le)
                        _ = m := mul_div_cancel₀ _ hM.ne'
                    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
                    linarith [le_abs_self ((sgn * (m / M)) * (P.normal f ⬝ᵥ z))]
                · rw [dotProduct_add, dotProduct_smul, hzdot f hf, smul_eq_mul, mul_zero, add_zero,
                    hy.2 f hf]
              · rw [Finset.not_nonempty_iff_eq_empty] at hc
                refine ⟨1, one_pos, ⟨fun f ↦ ?_, fun f hf ↦ ?_⟩⟩
                · have hfσ : f ∈ σ := by
                    by_contra hn
                    have hmem : f ∈ Finset.univ \ σ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ f, hn⟩
                    rw [hc] at hmem
                    exact Finset.notMem_empty f hmem
                  rw [dotProduct_add, dotProduct_smul, hzdot f hfσ, smul_eq_mul, mul_zero, add_zero]
                  exact (hy.2 f hfσ).le
                · rw [dotProduct_add, dotProduct_smul, hzdot f hf, smul_eq_mul, mul_zero, add_zero,
                    hy.2 f hf]
            obtain ⟨ε, hε, hmemε⟩ := hmem_eps
            exact hnot ε hε hmemε
          have hyMax_mem : x + tMax • z ∈ convexHull ℝ (P.vertices ∩ P.faceSet σ) := by
            refine hstrict_sub (x + tMax • z) htMaxS (exists_new_facet _ htMaxS 1 one_ne_zero
              fun ε hε hmem ↦ ?_)
            have hadd : (x + tMax • z) + (1 * ε) • z = x + (tMax + ε) • z := by
              rw [one_mul, add_assoc, ← add_smul]
            rw [hadd] at hmem
            have : tMax + ε ≤ tMax := hmax hmem
            linarith
          have hyMin_mem : x + tMin • z ∈ convexHull ℝ (P.vertices ∩ P.faceSet σ) := by
            refine hstrict_sub (x + tMin • z) htMinS (exists_new_facet _ htMinS (-1) (by norm_num)
              fun ε hε hmem ↦ ?_)
            have hadd : (x + tMin • z) + ((-1) * ε) • z = x + (tMin - ε) • z := by
              rw [neg_one_mul, add_assoc, ← add_smul, ← sub_eq_add_neg]
            rw [hadd] at hmem
            have : tMin ≤ tMin - ε := hmin hmem
            linarith
          have hx_comb : x ∈ segment ℝ (x + tMin • z) (x + tMax • z) := by
            have hden : tMax - tMin ≠ 0 := by linarith
            refine ⟨tMax / (tMax - tMin), (-tMin) / (tMax - tMin),
              div_nonneg htMax_pos.le (by linarith), div_nonneg (by linarith) (by linarith),
              by field_simp; ring, ?_⟩
            calc
              (tMax / (tMax - tMin)) • (x + tMin • z) +
                  ((-tMin) / (tMax - tMin)) • (x + tMax • z)
                  = (tMax / (tMax - tMin) + (-tMin) / (tMax - tMin)) • x +
                    (tMax / (tMax - tMin) * tMin + (-tMin) / (tMax - tMin) * tMax) • z := by
                simp only [smul_add, smul_smul, add_smul]
                abel
              _ = x := by
                have h1 : tMax / (tMax - tMin) + (-tMin) / (tMax - tMin) = 1 := by
                  field_simp; ring
                have h2 : tMax / (tMax - tMin) * tMin + (-tMin) / (tMax - tMin) * tMax = 0 := by
                  field_simp; ring
                rw [h1, h2, one_smul, zero_smul, add_zero]
          exact (convex_convexHull ℝ _).segment_subset hyMin_mem hyMax_mem hx_comb
        · have hsub : σ ⊂ P.activeFacets x :=
            ssubset_iff_subset_ne.mpr ⟨(subset_activeFacets_iff_mem_faceSet hx.1).mpr hx,
              Ne.symm hact⟩
          have hlt_k : n - (P.activeFacets x).card < k := by
            have := Finset.card_lt_card hsub
            omega
          have heq := ih (n - (P.activeFacets x).card) hlt_k (P.activeFacets x)
            ⟨x, (subset_activeFacets_iff_mem_faceSet hx.1).mp Finset.Subset.rfl⟩ rfl
          have hxface : x ∈ P.faceSet (P.activeFacets x) :=
            (subset_activeFacets_iff_mem_faceSet hx.1).mp Finset.Subset.rfl
          rw [heq] at hxface
          exact convexHull_mono (Set.inter_subset_inter_right _
            (P.faceSet_anti ((subset_activeFacets_iff_mem_faceSet hx.1).mpr hx))) hxface
      · exact (P.convex_faceSet σ).convexHull_subset_iff.mpr Set.inter_subset_right

/-- **Vertex representation of faces**: every nonempty face `P.faceSet σ` equals the convex
hull of the vertices contained in it. -/
theorem faceSet_eq_convexHull_vertices (hP : P.IsCompactSimpleHPolytope) {σ : Finset F}
    (hσ : (P.faceSet σ).Nonempty) :
    P.faceSet σ = convexHull ℝ (P.vertices ∩ P.faceSet σ) :=
  convexHull_vertices_faceSet_aux hP (n - σ.card) σ hσ rfl

theorem carrier_eq_convexHull_vertices (hP : P.IsCompactSimpleHPolytope) :
    P.carrier = convexHull ℝ P.vertices := by
  have h := hP.faceSet_eq_convexHull_vertices (σ := ∅) (by simpa using hP.nonempty)
  have hinter : P.vertices ∩ P.carrier = P.vertices :=
    Set.inter_eq_left.mpr fun _ hw ↦ hw.1
  simpa [hinter] using h

theorem exists_vertex_superset (hP : P.IsCompactSimpleHPolytope) {σ : Finset F}
    (hσ : (P.faceSet σ).Nonempty) :
    ∃ w ∈ P.vertices, w ∈ P.faceSet σ ∧ σ ⊆ P.activeFacets w := by
  have hconv := hP.faceSet_eq_convexHull_vertices hσ
  have hne : (P.vertices ∩ P.faceSet σ).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, convexHull_empty] at hconv
    obtain ⟨x, hx⟩ := hσ
    rw [hconv] at hx
    exact hx
  obtain ⟨w, hwv, hwf⟩ := hne
  exact ⟨w, hwv, hwf, (subset_activeFacets_iff_mem_faceSet hwf.1).mpr hwf⟩

theorem vertices_nonempty (hP : P.IsCompactSimpleHPolytope) : P.vertices.Nonempty := by
  obtain ⟨w, hwv, _⟩ := hP.exists_vertex_superset (σ := ∅) (by simpa using hP.nonempty)
  exact ⟨w, hwv⟩

/-- Unique maximization of `c_σ = ∑ f ∈ σ, P.normal f` at the vertex `w` of `P.faceSet σ`. -/
theorem isMaxOn_sum_normal (hP : P.IsCompactSimpleHPolytope) {σ : Finset F}
    (hσ : (P.faceSet σ).Nonempty) (hcard : σ.card = n) :
    ∃ w ∈ P.vertices, P.faceSet σ = {w} ∧
      (∀ y ∈ P.carrier, (∑ f ∈ σ, P.normal f) ⬝ᵥ y ≤ (∑ f ∈ σ, P.normal f) ⬝ᵥ w) ∧
      ∀ y ∈ P.carrier, (∑ f ∈ σ, P.normal f) ⬝ᵥ y = (∑ f ∈ σ, P.normal f) ⬝ᵥ w → y = w := by
  obtain ⟨w, hwv, hfw, _⟩ := hP.faceSet_eq_singleton hσ hcard
  have hwface : w ∈ P.faceSet σ := hfw ▸ Set.mem_singleton w
  refine ⟨w, hwv, hfw, fun y hy ↦ ?_, fun y hy heq ↦ ?_⟩
  · simp only [sum_dotProduct]
    refine Finset.sum_le_sum fun f hf ↦ ?_
    rw [hwface.2 f hf]
    exact hy f
  · have hsum0 : ∑ f ∈ σ, (P.bound f - P.normal f ⬝ᵥ y) = 0 := by
      simp only [Finset.sum_sub_distrib]
      have h1 : ∑ f ∈ σ, P.bound f = ∑ f ∈ σ, P.normal f ⬝ᵥ w :=
        Finset.sum_congr rfl fun f hf ↦ (hwface.2 f hf).symm
      rw [h1, ← sum_dotProduct, ← sum_dotProduct, heq, sub_self]
    have hnonneg : ∀ f ∈ σ, 0 ≤ P.bound f - P.normal f ⬝ᵥ y := fun f _ ↦ sub_nonneg.mpr (hy f)
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0
    have hyface : y ∈ P.faceSet σ :=
      ⟨hy, fun f hf ↦ by linarith [hzero f hf]⟩
    rw [hfw] at hyface
    exact Set.mem_singleton_iff.mp hyface

theorem finite_vertices (hP : P.IsCompactSimpleHPolytope) : P.vertices.Finite := by
  let S : Type _ := {σ : Finset F // (P.faceSet σ).Nonempty ∧ σ.card = n}
  refine (Set.finite_range (fun σ : S ↦
    (hP.faceSet_eq_singleton σ.property.1 σ.property.2).choose)).subset ?_
  intro w hw
  have hσ : (P.faceSet (P.activeFacets w)).Nonempty :=
    ⟨w, (subset_activeFacets_iff_mem_faceSet hw.1).mp Finset.Subset.rfl⟩
  refine ⟨⟨P.activeFacets w, hσ, hw.2⟩, ?_⟩
  have hmem : w ∈ P.faceSet (P.activeFacets w) :=
    (subset_activeFacets_iff_mem_faceSet hw.1).mp Finset.Subset.rfl
  rw [(hP.faceSet_eq_singleton hσ hw.2).choose_spec.2.1] at hmem
  exact (Set.mem_singleton_iff.mp hmem).symm

/-- For a nonempty face `P.faceSet σ` of cardinality `n`, construct dual basis vectors `u f`
satisfying `P.normal g ⬝ᵥ u f = if g = f then 1 else 0` for `f, g ∈ σ`. -/
lemma exists_dual_vectors_of_card_eq [DecidableEq F] (hP : P.IsCompactSimpleHPolytope)
    {σ : Finset F} (hσ : (P.faceSet σ).Nonempty) (hcard : σ.card = n) :
    ∃ u : σ → (Fin n → ℝ), ∀ f g : σ, P.normal g.val ⬝ᵥ u f = if g = f then 1 else 0 := by
  have hli := hP.geomSimple σ hσ
  let b : Module.Basis σ ℝ (Fin n → ℝ) :=
    Module.Basis.mk hli (span_eq_top_of_card_eq hli hcard).ge
  let u : σ → (Fin n → ℝ) := fun f i ↦ b.coord f (Pi.single i 1)
  refine ⟨u, fun f g ↦ ?_⟩
  have hdot : ∀ x : Fin n → ℝ, x ⬝ᵥ u f = b.coord f x := fun x ↦ by
    have hx : x = ∑ i : Fin n, x i • Pi.single i 1 := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx, map_sum]
    simp [u, dotProduct, smul_eq_mul]
  rw [hdot (P.normal g.val)]
  have hbg : P.normal g.val = b g := by simp [b]
  rw [hbg, b.coord_apply, b.repr_self, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

/-- Completeness of the normal fan of any compact simple facet $H$-polytope: every `c : Fin n → ℝ`
lies in the outer normal cone of the active facets `P.activeFacets w` at some vertex `w`. -/
theorem hasCompleteVertexNormalFan (hP : P.IsCompactSimpleHPolytope) (c : Fin n → ℝ) :
    ∃ w ∈ P.vertices, P.inNormalCone (P.activeFacets w) c := by
  classical
  have hcont : ContinuousOn (fun x : Fin n → ℝ ↦ c ⬝ᵥ x) P.carrier :=
    (continuous_dotProduct c).continuousOn
  obtain ⟨x₀, hx₀P, hx₀max⟩ := hP.isCompact.exists_isMaxOn hP.nonempty hcont
  have hx₀conv : x₀ ∈ convexHull ℝ P.vertices := by
    rw [← hP.carrier_eq_convexHull_vertices]; exact hx₀P
  rw [mem_convexHull_iff_exists_fintype] at hx₀conv
  obtain ⟨ι, _, μ, wfn, hμ0, hμ1, hwf, hsum⟩ := hx₀conv
  have hle_max : ∀ i : ι, c ⬝ᵥ wfn i ≤ c ⬝ᵥ x₀ := fun i ↦ hx₀max (hwf i).1
  have hpos_i : ∃ i₀ : ι, 0 < μ i₀ ∧ c ⬝ᵥ wfn i₀ = c ⬝ᵥ x₀ := by
    by_contra! hall
    have hlt_or_zero : ∀ i : ι, μ i * (c ⬝ᵥ wfn i) ≤ μ i * (c ⬝ᵥ x₀) := fun i ↦
      mul_le_mul_of_nonneg_left (hle_max i) (hμ0 i)
    have hex_lt : ∃ i : ι, μ i * (c ⬝ᵥ wfn i) < μ i * (c ⬝ᵥ x₀) := by
      by_contra! hge
      have heq_all : ∀ i : ι, μ i * (c ⬝ᵥ wfn i) = μ i * (c ⬝ᵥ x₀) :=
        fun i ↦ le_antisymm (hlt_or_zero i) (hge i)
      have hne_zero : ∃ i : ι, μ i ≠ 0 := by
        by_contra! hz
        simp [hz] at hμ1
      obtain ⟨i, hi⟩ := hne_zero
      have hpos : 0 < μ i := (hμ0 i).lt_of_ne (Ne.symm hi)
      exact (hle_max i).lt_of_ne (hall i hpos) |>.ne (mul_left_cancel₀ hi (heq_all i))
    have hsum_lt : ∑ i : ι, μ i * (c ⬝ᵥ wfn i) < ∑ i : ι, μ i * (c ⬝ᵥ x₀) :=
      Finset.sum_lt_sum (fun i _ ↦ hlt_or_zero i)
        (let ⟨i, hi⟩ := hex_lt; ⟨i, Finset.mem_univ i, hi⟩)
    have hdot_eq : c ⬝ᵥ x₀ = ∑ i : ι, μ i * (c ⬝ᵥ wfn i) := by
      rw [← hsum, dotProduct_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [dotProduct_smul, smul_eq_mul]
    rw [← Finset.sum_mul, hμ1, one_mul, ← hdot_eq] at hsum_lt
    exact lt_irrefl _ hsum_lt
  obtain ⟨i₀, _, hi₀eq⟩ := hpos_i
  set w := wfn i₀
  have hwv : w ∈ P.vertices := hwf i₀
  have hwmax : ∀ y ∈ P.carrier, c ⬝ᵥ y ≤ c ⬝ᵥ w := fun y hy ↦ by
    rw [hi₀eq]; exact hx₀max hy
  set σ := P.activeFacets w
  have hσne : (P.faceSet σ).Nonempty :=
    ⟨w, (subset_activeFacets_iff_mem_faceSet hwv.1).mp Finset.Subset.rfl⟩
  have hσcard : σ.card = n := hwv.2
  have hli := hP.geomSimple σ hσne
  let b : Module.Basis σ ℝ (Fin n → ℝ) :=
    Module.Basis.mk hli (span_eq_top_of_card_eq hli hσcard).ge
  obtain ⟨u, hu⟩ := hP.exists_dual_vectors_of_card_eq hσne hσcard
  refine ⟨w, hwv, fun f ↦ if hf : f ∈ σ then b.repr c ⟨f, hf⟩ else 0, fun f hf ↦ ?_, ?_⟩
  · have hfσ : f ∈ σ := hf
    simp only [dite_eq_left hfσ]
    by_contra! hneg
    have hslack : ∀ g ∉ σ, P.normal g ⬝ᵥ w < P.bound g := fun g hg ↦
      (hwv.1 g).lt_of_ne fun heq ↦ hg (mem_activeFacets_iff.mpr heq)
    set uf := u ⟨f, hfσ⟩
    have hstep : ∃ t : ℝ, 0 < t ∧ w - t • uf ∈ P.carrier := by
      by_cases hc : (Finset.univ \ σ).Nonempty
      · set M := ∑ g : F, |P.normal g ⬝ᵥ uf| + 1
        have hsum_nonneg : 0 ≤ ∑ g : F, |P.normal g ⬝ᵥ uf| :=
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        have hM : 0 < M := by dsimp only [M]; linarith
        set m := Finset.inf' (Finset.univ \ σ) hc fun g ↦ P.bound g - P.normal g ⬝ᵥ w
        have hm : 0 < m := (Finset.lt_inf'_iff hc).mpr fun g hg ↦
          sub_pos.mpr (hslack g (Finset.mem_sdiff.mp hg).2)
        refine ⟨m / M, div_pos hm hM, fun g ↦ ?_⟩
        by_cases hgσ : g ∈ σ
        · rw [dotProduct_sub, dotProduct_smul, hu ⟨f, hfσ⟩ ⟨g, hgσ⟩, smul_eq_mul]
          have hgw : P.normal g ⬝ᵥ w = P.bound g := mem_activeFacets_iff.mp hgσ
          rw [hgw]
          split_ifs with hgf
          · linarith [div_pos hm hM]
          · linarith
        · have hgm : m ≤ P.bound g - P.normal g ⬝ᵥ w :=
            Finset.inf'_le _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ g, hgσ⟩)
          have hgM : |P.normal g ⬝ᵥ uf| ≤ M := by
            have h1 : |P.normal g ⬝ᵥ uf| ≤ ∑ h : F, |P.normal h ⬝ᵥ uf| :=
              Finset.single_le_sum (f := fun h ↦ |P.normal h ⬝ᵥ uf|)
                (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ g)
            linarith
          have hprod : |(m / M) * (P.normal g ⬝ᵥ uf)| ≤ m := by
            rw [abs_mul, abs_of_pos (div_pos hm hM)]
            calc
              (m / M) * |P.normal g ⬝ᵥ uf| ≤ (m / M) * M :=
                mul_le_mul_of_nonneg_left hgM (div_nonneg hm.le hM.le)
              _ = m := div_mul_cancel₀ _ hM.ne'
          rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
          linarith [neg_abs_le ((m / M) * (P.normal g ⬝ᵥ uf))]
      · rw [Finset.not_nonempty_iff_eq_empty] at hc
        refine ⟨1, one_pos, fun g ↦ ?_⟩
        have hgσ : g ∈ σ := by
          by_contra hn
          have hmem : g ∈ Finset.univ \ σ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ g, hn⟩
          rw [hc] at hmem
          exact Finset.notMem_empty g hmem
        rw [dotProduct_sub, dotProduct_smul, hu ⟨f, hfσ⟩ ⟨g, hgσ⟩, smul_eq_mul]
        have hgw : P.normal g ⬝ᵥ w = P.bound g := mem_activeFacets_iff.mp hgσ
        rw [hgw]
        split_ifs <;> linarith
    obtain ⟨t, ht, hwt⟩ := hstep
    have hmax_t : c ⬝ᵥ (w - t • uf) ≤ c ⬝ᵥ w := hwmax _ hwt
    have hc_repr : c = ∑ g : σ, b.repr c g • P.normal g.val := by
      have := (b.sum_repr c).symm
      simpa [b] using this
    have hc_dot : c ⬝ᵥ uf = b.repr c ⟨f, hfσ⟩ := by
      conv_lhs => rw [hc_repr, sum_dotProduct]
      simp only [uf, smul_dotProduct, smul_eq_mul, hu ⟨f, hfσ⟩]
      simp
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hc_dot] at hmax_t
    linarith [mul_pos ht (neg_pos.mpr hneg)]
  · have hc_repr : c = ∑ g : σ, b.repr c g • P.normal g.val := by
      have := (b.sum_repr c).symm
      simpa [b] using this
    conv_lhs => rw [hc_repr]
    change (∑ g : σ, b.repr c g • P.normal g.val) =
      ∑ f ∈ σ, (if hf : f ∈ σ then b.repr c ⟨f, hf⟩ else 0) • P.normal f
    rw [← Finset.sum_coe_sort σ
      (fun g ↦ (if hg : g ∈ σ then b.repr c ⟨g, hg⟩ else 0) • P.normal g)]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    simp [g.property]

/-- **Completeness of the normal fan of a compact simple facet $H$-polytope**. -/
theorem hasCompleteNormalFan (hP : P.IsCompactSimpleHPolytope) : P.HasCompleteNormalFan := by
  intro c
  obtain ⟨w, hwv, hc⟩ := hP.hasCompleteVertexNormalFan c
  exact ⟨P.activeFacets w, ⟨w, (subset_activeFacets_iff_mem_faceSet hwv.1).mp Finset.Subset.rfl⟩,
    hc⟩

end IsCompactSimpleHPolytope

end NormalFan

/-! ### 3. Normal-fan nerve rigidity -/

section NerveRigidity

variable {F : Type*} {n : ℕ}

/-- **Nerve rigidity (equal normals)**: if `P` has a complete normal fan, `Q` is compact simple
with the same outer normals `Q.normal = P.normal`, and every nonempty face of `P` yields a
nonempty face of `Q`, then `P` and `Q` have the exact same geometric facet nerve. -/
theorem geomNerve_eq_of_hasCompleteNormalFan_of_eq_normal [Fintype F]
    {P Q : GeomHPolytope F n} (hnorm : Q.normal = P.normal)
    (hP : P.HasCompleteNormalFan) (hQ : Q.IsCompactSimpleHPolytope)
    (hsub : ∀ σ : Finset F, (P.faceSet σ).Nonempty → (Q.faceSet σ).Nonempty) :
    P.geomNerve = Q.geomNerve := by
  classical
  ext τ
  simp only [mem_geomNerve_iff]
  refine ⟨hsub τ, fun hτQ ↦ ?_⟩
  obtain ⟨u, huv, huτ, hτsub⟩ := hQ.exists_vertex_superset hτQ
  set σ₀ := Q.activeFacets u
  have hσ₀ne : (Q.faceSet σ₀).Nonempty :=
    ⟨u, (subset_activeFacets_iff_mem_faceSet huv.1).mp Finset.Subset.rfl⟩
  obtain ⟨w₀, _, hw₀face, hw₀max, hw₀uniq⟩ := hQ.isMaxOn_sum_normal hσ₀ne huv.2
  have hu_eq_w₀ : u = w₀ := by
    have huface : u ∈ Q.faceSet σ₀ :=
      (subset_activeFacets_iff_mem_faceSet huv.1).mp Finset.Subset.rfl
    rw [hw₀face] at huface
    exact Set.mem_singleton_iff.mp huface
  subst hu_eq_w₀
  set c := ∑ f ∈ σ₀, Q.normal f
  obtain ⟨σ, hσP, μ, hμ, hcμ⟩ := hP c
  have hσQ : (Q.faceSet σ).Nonempty := hsub σ hσP
  obtain ⟨y₀, hy₀⟩ := hσQ
  have hy₀_max : ∀ y ∈ Q.carrier, c ⬝ᵥ y ≤ c ⬝ᵥ y₀ := fun y hy ↦ by
    have hcQ : c = ∑ f ∈ σ, μ f • Q.normal f := by simpa [hnorm] using hcμ
    rw [hcQ, sum_dotProduct, sum_dotProduct]
    refine Finset.sum_le_sum fun f hf ↦ ?_
    simp only [smul_dotProduct, smul_eq_mul]
    rw [hy₀.2 f hf]
    exact mul_le_mul_of_nonneg_left (hy f) (hμ f hf)
  have hy₀_eq : y₀ = u := hw₀uniq y₀ hy₀.1 (le_antisymm (hw₀max y₀ hy₀.1) (hy₀_max u huv.1))
  have hσsub : σ ⊆ σ₀ := by
    rw [hy₀_eq] at hy₀
    exact (subset_activeFacets_iff_mem_faceSet hy₀.1).mpr hy₀
  have hli := hQ.geomSimple σ₀ hσ₀ne
  have hc_diff : ∑ f : σ₀, ((if f.val ∈ σ then μ f.val else 0) - 1) • Q.normal f.val = 0 := by
    have hsum1 : ∑ f : σ₀, (if f.val ∈ σ then μ f.val else 0) • Q.normal f.val = c := by
      have h1 := Finset.sum_coe_sort σ₀ (fun f ↦ (if f ∈ σ then μ f else 0) • Q.normal f)
      rw [h1]
      simp only [ite_smul, zero_smul]
      rw [← Finset.sum_filter]
      have hf_eq : σ₀.filter (· ∈ σ) = σ := by
        ext f; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hσsub h, h⟩⟩
      rw [hf_eq]
      simpa [hnorm] using hcμ.symm
    have hsum2 : ∑ f : σ₀, (1 : ℝ) • Q.normal f.val = c := by
      simpa [c] using Finset.sum_coe_sort σ₀ Q.normal
    simp only [sub_smul, Finset.sum_sub_distrib, hsum1, hsum2, sub_self]
  have hcoeff := linearIndependent_iff'.mp hli Finset.univ
    (fun f ↦ (if f.val ∈ σ then μ f.val else 0) - 1) (by simpa using hc_diff)
  have hσ₀_eq : σ₀ = σ := by
    refine Finset.Subset.antisymm (fun f hf ↦ ?_) hσsub
    have h0 := hcoeff ⟨f, hf⟩ (Finset.mem_univ _)
    by_contra hfn
    simp [hfn] at h0
  rw [← hσ₀_eq] at hσP
  obtain ⟨x, hx⟩ := hσP
  exact ⟨x, P.faceSet_anti hτsub hx⟩

/-- **Nerve rigidity (positively proportional normals)**: if `P` has a complete normal fan, `Q`
is compact simple, `Q.normal f = lam f • P.normal f` with `lam f > 0`, and `P.geomNerve ⊆
Q.geomNerve`, then `P.geomNerve = Q.geomNerve`. -/
theorem geomNerve_eq_of_hasCompleteNormalFan [Fintype F]
    {P Q : GeomHPolytope F n} {lam : F → ℝ} (hlam : ∀ f, 0 < lam f)
    (hnorm : ∀ f, Q.normal f = lam f • P.normal f)
    (hP : P.HasCompleteNormalFan) (hQ : Q.IsCompactSimpleHPolytope)
    (hsub : ∀ σ : Finset F, (P.faceSet σ).Nonempty → (Q.faceSet σ).Nonempty) :
    P.geomNerve = Q.geomNerve := by
  let Q' : GeomHPolytope F n := Q.rescale (fun f ↦ (lam f)⁻¹)
  have hlam' : ∀ f, 0 < (lam f)⁻¹ := fun f ↦ inv_pos.mpr (hlam f)
  have hnorm' : Q'.normal = P.normal := by
    ext f i
    simp [Q', hnorm f, ← mul_assoc, inv_mul_cancel₀ (hlam f).ne']
  have hQ' : Q'.IsCompactSimpleHPolytope := hQ.rescale hlam'
  have hsub' : ∀ σ, (P.faceSet σ).Nonempty → (Q'.faceSet σ).Nonempty := fun σ hσ ↦ by
    rw [Q.rescale_faceSet_eq hlam' σ]
    exact hsub σ hσ
  have heq := geomNerve_eq_of_hasCompleteNormalFan_of_eq_normal hnorm' hP hQ' hsub'
  ext σ
  have hmem : σ ∈ Q'.geomNerve ↔ σ ∈ Q.geomNerve := by
    simp [mem_geomNerve_iff, Q', Q.rescale_faceSet_eq hlam' σ]
  rw [← hmem, heq]

/-- Face-intersection equivalence from nerve rigidity. -/
theorem nonempty_faceSet_iff_of_hasCompleteNormalFan [Fintype F]
    {P Q : GeomHPolytope F n} {lam : F → ℝ} (hlam : ∀ f, 0 < lam f)
    (hnorm : ∀ f, Q.normal f = lam f • P.normal f)
    (hP : P.HasCompleteNormalFan) (hQ : Q.IsCompactSimpleHPolytope)
    (hsub : ∀ σ : Finset F, (P.faceSet σ).Nonempty → (Q.faceSet σ).Nonempty)
    (σ : Finset F) : (P.faceSet σ).Nonempty ↔ (Q.faceSet σ).Nonempty := by
  have heq := geomNerve_eq_of_hasCompleteNormalFan hlam hnorm hP hQ hsub
  simp only [← mem_geomNerve_iff, heq]

/-- Nerve rigidity when both `P` and `Q` are compact simple facet $H$-polytopes with positively
proportional outer normals. -/
theorem IsCompactSimpleHPolytope.geomNerve_eq_of_normal_proportional [Fintype F]
    {P Q : GeomHPolytope F n} {lam : F → ℝ} (hlam : ∀ f, 0 < lam f)
    (hnorm : ∀ f, Q.normal f = lam f • P.normal f)
    (hP : P.IsCompactSimpleHPolytope) (hQ : Q.IsCompactSimpleHPolytope)
    (hsub : ∀ σ : Finset F, (P.faceSet σ).Nonempty → (Q.faceSet σ).Nonempty) :
    P.geomNerve = Q.geomNerve :=
  geomNerve_eq_of_hasCompleteNormalFan hlam hnorm hP.hasCompleteNormalFan hQ hsub

end NerveRigidity

end GeomHPolytope

