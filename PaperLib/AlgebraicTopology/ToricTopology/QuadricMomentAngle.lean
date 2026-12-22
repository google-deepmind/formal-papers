module

public import PaperLib.Combinatorics.SimplePolytope.NormalFan
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Circle

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.MulAction

/-!
# Quadric Moment-Angle Spaces, Actions, Orbit Homeomorphisms, and Vertex Slack Coordinates

Given a geometric facet $H$-polytope $P$ in $\mathbb{R}^n$ with facet index set $F$, this module
defines the facet slack map, the quadric complex and real moment-angle spaces
$\mathcal{Z}_P \subseteq \mathbb{C}^F$ and $\mathbb{R}\mathcal{Z}_P \subseteq \mathbb{R}^F$,
their coordinatewise $(S^1)^F$- and $(\mathbb{Z}^\times)^F$-actions and stabilizers, compactness,
orbit projections and orbit-space homeomorphisms onto `P.carrier`, canonical real section and
real-locus inclusion, and open vertex stars with vertex-centered affine slack coordinates.

## Main declarations

- `GeomHPolytope.slack`, `GeomHPolytope.injective_slack`, `GeomHPolytope.isClosedEmbedding_slack`,
  `GeomHPolytope.isClosedEmbedding_slackOnCarrier`: affine facet-slack map and embeddings.
- `GeomHPolytope.quadricComplexMomentAngleSet`, `GeomHPolytope.QuadricComplexMomentAngle`,
  `GeomHPolytope.quadricRealMomentAngleSet`, `GeomHPolytope.QuadricRealMomentAngle`:
  quadric complex and real moment-angle carriers with coordinatewise actions, compactness, and
  stabilizer formulas.
- `GeomHPolytope.complexOrbitProj`, `GeomHPolytope.complexOrbitHomeomorph`,
  `GeomHPolytope.realOrbitProj`, `GeomHPolytope.realOrbitHomeomorph`,
  `GeomHPolytope.canonicalSection`, `GeomHPolytope.realToComplexQuadric`:
  orbit projections, orbit-space homeomorphisms onto `P.carrier`, canonical real section, and
  real-to-complex inclusion.
- `GeomHPolytope.vertexOpen`, `GeomHPolytope.vertexActiveEquiv`,
  `GeomHPolytope.vertexInactiveEquiv`, `GeomHPolytope.vertexSlackHomeomorph`,
  `GeomHPolytope.vertexSlackExpr`, `GeomHPolytope.contDiff_vertexSlackExpr`:
  open vertex stars and vertex-centered affine slack coordinates.

## References

* Nikolai Erokhovets, Elena Erokhovets, *On uniqueness of the equivariant smooth structure on a
  real moment-angle manifold*, arXiv:2503.00446 (2025) (source licensed under CC BY 4.0).
-/

public section

open Set Topology
open scoped Matrix ContDiff

namespace GeomHPolytope

/-! ### 1. Facet slack map and affine embedding -/

section Slack

variable {F : Type*} {n : ℕ}

/-- The affine facet slack $b_f - \langle v_f, x \rangle$ of `x` on facet `f`. -/
def slack (P : GeomHPolytope F n) (x : Fin n → ℝ) (f : F) : ℝ :=
  P.bound f - P.normal f ⬝ᵥ x

/-- Definitional unfolding of `GeomHPolytope.slack`. -/
lemma slack_def (P : GeomHPolytope F n) (x : Fin n → ℝ) (f : F) :
    P.slack x f = P.bound f - P.normal f ⬝ᵥ x := by rfl

@[simp, grind =]
lemma slack_apply (P : GeomHPolytope F n) (x : Fin n → ℝ) (f : F) :
    P.slack x f = P.bound f - P.normal f ⬝ᵥ x := by rfl

@[grind =]
lemma slack_rescale (P : GeomHPolytope F n) (lam : F → ℝ) (x : Fin n → ℝ) (f : F) :
    (P.rescale lam).slack x f = lam f * P.slack x f := by
  have hdot : (lam f • P.normal f) ⬝ᵥ x = lam f * (P.normal f ⬝ᵥ x) := by
    simp [dotProduct, Finset.mul_sum, mul_assoc]
  simp only [slack_apply, rescale_bound, rescale_normal, hdot, mul_sub]

/-- A point lies in `P.carrier` if and only if all of its facet slacks are nonnegative. -/
theorem slack_nonneg_iff_mem_carrier {P : GeomHPolytope F n} {x : Fin n → ℝ} :
    (∀ f : F, 0 ≤ P.slack x f) ↔ x ∈ P.carrier := by
  simp [slack_apply, sub_nonneg]

/-- For `x ∈ P.carrier`, the facet slack at `f` vanishes iff `x ∈ P.facet f`. -/
theorem slack_eq_zero_iff_mem_facet {P : GeomHPolytope F n} {x : Fin n → ℝ}
    (hx : x ∈ P.carrier) {f : F} : P.slack x f = 0 ↔ x ∈ P.facet f := by
  rw [slack_apply, sub_eq_zero, mem_facet_iff]
  exact ⟨fun h ↦ ⟨hx, h.symm⟩, fun h ↦ h.2.symm⟩

/-- For `x ∈ P.carrier`, the facet slack at `f` is strictly positive iff `x ∉ P.facet f`. -/
theorem slack_pos_iff_notMem_facet {P : GeomHPolytope F n} {x : Fin n → ℝ}
    (hx : x ∈ P.carrier) {f : F} : 0 < P.slack x f ↔ x ∉ P.facet f := by
  rw [← slack_eq_zero_iff_mem_facet hx]
  have hnn : 0 ≤ P.slack x f := slack_nonneg_iff_mem_carrier.mpr hx f
  exact ⟨fun h ↦ h.ne', fun h ↦ lt_of_le_of_ne hnn (Ne.symm h)⟩

/-- The facet slack at `f` vanishes iff `f ∈ P.activeFacets x`. -/
theorem slack_eq_zero_iff_mem_activeFacets [Fintype F] {P : GeomHPolytope F n} {x : Fin n → ℝ}
    {f : F} : P.slack x f = 0 ↔ f ∈ P.activeFacets x := by
  rw [slack_apply, sub_eq_zero, mem_activeFacets_iff, eq_comm]

/-- For `x ∈ P.carrier`, the facet slack at `f` is strictly positive iff `f ∉ P.activeFacets x`. -/
theorem slack_pos_iff_notMem_activeFacets [Fintype F] {P : GeomHPolytope F n} {x : Fin n → ℝ}
    (hx : x ∈ P.carrier) {f : F} : 0 < P.slack x f ↔ f ∉ P.activeFacets x := by
  rw [← slack_eq_zero_iff_mem_activeFacets]
  have hnn : 0 ≤ P.slack x f := slack_nonneg_iff_mem_carrier.mpr hx f
  exact ⟨fun h ↦ h.ne', fun h ↦ lt_of_le_of_ne hnn (Ne.symm h)⟩

/-- Coordinate continuity of `P.slack` for any facet `f`. -/
theorem continuous_slack_coord (P : GeomHPolytope F n) (f : F) :
    Continuous (fun x : Fin n → ℝ ↦ P.slack x f) := by
  have hdot : Continuous (fun x : Fin n → ℝ ↦ P.normal f ⬝ᵥ x) := by
    let L : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ P.normal f ⬝ᵥ x
        map_add' := fun x y ↦ dotProduct_add _ x y
        map_smul' := fun a x ↦ by simp [dotProduct_smul] }
    exact L.continuous_of_finiteDimensional
  exact continuous_const.sub hdot

/-- The facet slack map `P.slack : (Fin n → ℝ) → (F → ℝ)` is continuous. -/
theorem continuous_slack (P : GeomHPolytope F n) : Continuous P.slack :=
  continuous_pi fun f ↦ P.continuous_slack_coord f

private def slackLinearMap (P : GeomHPolytope F n) : (Fin n → ℝ) →ₗ[ℝ] (F → ℝ) where
  toFun x f := -(P.normal f ⬝ᵥ x)
  map_add' x y := by ext f; simp only [dotProduct_add, Pi.add_apply]; ring
  map_smul' a x := by ext f; simp [dotProduct_smul, mul_neg]

private lemma slack_eq_bound_add_linear (P : GeomHPolytope F n) (x : Fin n → ℝ) :
    P.slack x = P.bound + P.slackLinearMap x := by
  ext f; simp [slack_apply, slackLinearMap, sub_eq_add_neg]

/-- For a compact simple $H$-polytope, the facet slack map `P.slack` is injective. -/
theorem injective_slack [Fintype F] {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope) :
    Function.Injective P.slack := by
  obtain ⟨w, hwv⟩ := hP.vertices_nonempty
  obtain ⟨hwP, hwcard⟩ := mem_vertices_iff.mp hwv
  set σ := P.activeFacets w
  have hσne : (P.faceSet σ).Nonempty :=
    ⟨w, (subset_activeFacets_iff_mem_faceSet hwP).mp Finset.Subset.rfl⟩
  have hli := hP.geomSimple σ hσne
  have hspan : Submodule.span ℝ (Set.range fun f : σ ↦ P.normal f.val) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hli, Fintype.card_coe, hwcard, Module.finrank_fin_fun]
  intro x y hxy
  have hdot : ∀ z : Fin n → ℝ, z ⬝ᵥ (x - y) = 0 := fun z ↦ by
    have hz : z ∈ Submodule.span ℝ (Set.range fun f : σ ↦ P.normal f.val) := by
      rw [hspan]; exact Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨f, rfl⟩ := hu
      have hf := congr_fun hxy f.val
      simp only [slack_apply, sub_right_inj] at hf
      rw [dotProduct_sub, hf, sub_self]
    | zero => simp
    | add u v _ _ hu hv => rw [add_dotProduct, hu, hv, add_zero]
    | smul a u _ hu => rw [smul_dotProduct, hu, smul_eq_mul, mul_zero]
  have hself : (x - y) ⬝ᵥ (x - y) = 0 := hdot (x - y)
  have hsub : x - y = 0 := by
    ext i
    have hle : (x - y) i * (x - y) i ≤ 0 := by
      rw [← hself]
      exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg ((x - y) j)) (Finset.mem_univ i)
    exact mul_self_eq_zero.mp (le_antisymm hle (mul_self_nonneg _))
  exact sub_eq_zero.mp hsub

/-- On a compact simple $H$-polytope, `P.slack` is a closed topological embedding
`(Fin n → ℝ) → (F → ℝ)`. -/
theorem isClosedEmbedding_slack [Fintype F] {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) : IsClosedEmbedding P.slack := by
  have hinj_lin : Function.Injective P.slackLinearMap := by
    intro x y hxy
    apply injective_slack hP
    rw [slack_eq_bound_add_linear, slack_eq_bound_add_linear, hxy]
  have hrange_closed : IsClosed (Set.range P.slackLinearMap) := by
    have : FiniteDimensional ℝ (LinearMap.range P.slackLinearMap) :=
      LinearMap.finiteDimensional_range P.slackLinearMap
    exact Submodule.isClosed_of_finiteDimensional (LinearMap.range P.slackLinearMap)
  let e : (Fin n → ℝ) ≃L[ℝ] LinearMap.range P.slackLinearMap :=
    (LinearEquiv.ofInjective P.slackLinearMap hinj_lin).toContinuousLinearEquiv
  have hlin_emb : IsClosedEmbedding P.slackLinearMap := by
    have hsub : IsClosedEmbedding (Subtype.val : LinearMap.range P.slackLinearMap → (F → ℝ)) :=
      hrange_closed.isClosedEmbedding_subtypeVal
    have hcomp_lin : (Subtype.val ∘ ⇑e.toHomeomorph) = ⇑P.slackLinearMap := by ext x f; rfl
    rw [← hcomp_lin]
    exact hsub.comp e.toHomeomorph.isClosedEmbedding
  have htrans : IsClosedEmbedding (fun y : F → ℝ ↦ P.bound + y) :=
    (Homeomorph.addLeft P.bound).isClosedEmbedding
  have hcomp : P.slack = (fun y : F → ℝ ↦ P.bound + y) ∘ P.slackLinearMap := by
    ext x f; exact congr_fun (slack_eq_bound_add_linear P x) f
  rw [hcomp]
  exact htrans.comp hlin_emb

/-- On a compact simple $H$-polytope, the restriction of `P.slack` to `P.carrier` is a closed
embedding `P.carrier → (F → ℝ)`. -/
theorem isClosedEmbedding_slackOnCarrier [Fintype F] {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) :
    IsClosedEmbedding (fun x : P.carrier ↦ P.slack x.val) := by
  have : CompactSpace P.carrier := isCompact_iff_compactSpace.mp hP.isCompact
  exact (P.continuous_slack.comp continuous_subtypeVal).isClosedEmbedding
    (fun x y hxy ↦ Subtype.ext (injective_slack hP hxy))

end Slack

/-! ### 2. Quadric complex and real moment-angle spaces, actions, and orbit projections -/

section QuadricCarriers

variable {F : Type*} {n : ℕ}

/-- The quadric complex moment-angle subset
$\{z \in \mathbb{C}^F \mid \exists x \in P,\, \forall f,\, \|z_f\|^2 = \mathrm{slack}_P(x)_f\}$. -/
def quadricComplexMomentAngleSet (P : GeomHPolytope F n) : Set (F → ℂ) :=
  {z | ∃ x ∈ P.carrier, ∀ f : F, ‖z f‖ ^ 2 = P.slack x f}

/-- Definitional unfolding of `GeomHPolytope.quadricComplexMomentAngleSet`. -/
lemma quadricComplexMomentAngleSet_def (P : GeomHPolytope F n) :
    P.quadricComplexMomentAngleSet =
      {z | ∃ x ∈ P.carrier, ∀ f : F, ‖z f‖ ^ 2 = P.slack x f} := by rfl

@[simp, grind =]
lemma mem_quadricComplexMomentAngleSet_iff {P : GeomHPolytope F n} {z : F → ℂ} :
    z ∈ P.quadricComplexMomentAngleSet ↔
      ∃ x ∈ P.carrier, ∀ f : F, ‖z f‖ ^ 2 = P.slack x f := by rfl

/-- The quadric complex moment-angle space $\mathcal{Z}_P \subseteq \mathbb{C}^F$. -/
@[expose] def QuadricComplexMomentAngle (P : GeomHPolytope F n) : Type _ :=
  ↥P.quadricComplexMomentAngleSet

/-- The quadric real moment-angle subset
$\{u \in \mathbb{R}^F \mid \exists x \in P,\, \forall f,\, u_f^2 = \mathrm{slack}_P(x)_f\}$. -/
def quadricRealMomentAngleSet (P : GeomHPolytope F n) : Set (F → ℝ) :=
  {u | ∃ x ∈ P.carrier, ∀ f : F, (u f) ^ 2 = P.slack x f}

/-- Definitional unfolding of `GeomHPolytope.quadricRealMomentAngleSet`. -/
lemma quadricRealMomentAngleSet_def (P : GeomHPolytope F n) :
    P.quadricRealMomentAngleSet =
      {u | ∃ x ∈ P.carrier, ∀ f : F, (u f) ^ 2 = P.slack x f} := by rfl

@[simp, grind =]
lemma mem_quadricRealMomentAngleSet_iff {P : GeomHPolytope F n} {u : F → ℝ} :
    u ∈ P.quadricRealMomentAngleSet ↔
      ∃ x ∈ P.carrier, ∀ f : F, (u f) ^ 2 = P.slack x f := by rfl

/-- The quadric real moment-angle space $\mathbb{R}\mathcal{Z}_P \subseteq \mathbb{R}^F$. -/
@[expose] def QuadricRealMomentAngle (P : GeomHPolytope F n) : Type _ :=
  ↥P.quadricRealMomentAngleSet

instance instTopologicalSpaceQuadricComplex (P : GeomHPolytope F n) :
    TopologicalSpace P.QuadricComplexMomentAngle :=
  inferInstanceAs (TopologicalSpace ↥P.quadricComplexMomentAngleSet)

instance instTopologicalSpaceQuadricReal (P : GeomHPolytope F n) :
    TopologicalSpace P.QuadricRealMomentAngle :=
  inferInstanceAs (TopologicalSpace ↥P.quadricRealMomentAngleSet)

instance instT2SpaceQuadricComplex (P : GeomHPolytope F n) :
    T2Space P.QuadricComplexMomentAngle :=
  inferInstanceAs (T2Space ↥P.quadricComplexMomentAngleSet)

instance instT2SpaceQuadricReal (P : GeomHPolytope F n) :
    T2Space P.QuadricRealMomentAngle :=
  inferInstanceAs (T2Space ↥P.quadricRealMomentAngleSet)

instance instCoeOutQuadricComplex (P : GeomHPolytope F n) :
    CoeOut P.QuadricComplexMomentAngle (F → ℂ) :=
  ⟨Subtype.val⟩

instance instCoeOutQuadricReal (P : GeomHPolytope F n) :
    CoeOut P.QuadricRealMomentAngle (F → ℝ) :=
  ⟨Subtype.val⟩

@[ext]
lemma QuadricComplexMomentAngle.ext {P : GeomHPolytope F n}
    {z w : P.QuadricComplexMomentAngle} (h : (z : F → ℂ) = (w : F → ℂ)) : z = w :=
  Subtype.ext h

@[ext]
lemma QuadricRealMomentAngle.ext {P : GeomHPolytope F n}
    {u v : P.QuadricRealMomentAngle} (h : (u : F → ℝ) = (v : F → ℝ)) : u = v :=
  Subtype.ext h

/-- The underlying coordinate function `P.QuadricComplexMomentAngle → (F → ℂ)` is continuous. -/
theorem continuous_quadricComplex_val (P : GeomHPolytope F n) :
    Continuous (Subtype.val : P.QuadricComplexMomentAngle → (F → ℂ)) :=
  continuous_subtypeVal

/-- The underlying coordinate function `P.QuadricRealMomentAngle → (F → ℝ)` is continuous. -/
theorem continuous_quadricReal_val (P : GeomHPolytope F n) :
    Continuous (Subtype.val : P.QuadricRealMomentAngle → (F → ℝ)) :=
  continuous_subtypeVal

/-- Coordinatewise $(S^1)^F$-action on `P.QuadricComplexMomentAngle`. -/
instance instSMulCircleQuadricComplex (P : GeomHPolytope F n) :
    SMul (F → Circle) P.QuadricComplexMomentAngle where
  smul t z := ⟨fun f ↦ (t f : ℂ) * z.val f, by
    obtain ⟨x, hx, hzx⟩ := mem_quadricComplexMomentAngleSet_iff.mp z.property
    refine mem_quadricComplexMomentAngleSet_iff.mpr ⟨x, hx, fun f ↦ ?_⟩
    rw [norm_mul, Circle.norm_coe, one_mul, hzx f]⟩

@[simp, grind =]
lemma smul_quadricComplex_val {P : GeomHPolytope F n}
    (t : F → Circle) (z : P.QuadricComplexMomentAngle) (f : F) :
    ((t • z : P.QuadricComplexMomentAngle) : F → ℂ) f = (t f : ℂ) * (z : F → ℂ) f := by rfl

instance instMulActionCircleQuadricComplex (P : GeomHPolytope F n) :
    MulAction (F → Circle) P.QuadricComplexMomentAngle where
  one_smul z := by ext f; simp
  mul_smul t₁ t₂ z := by ext f; simp [mul_assoc]

instance instContinuousSMulCircleQuadricComplex (P : GeomHPolytope F n) :
    ContinuousSMul (F → Circle) P.QuadricComplexMomentAngle where
  continuous_smul := by
    refine Continuous.subtype_mk (continuous_pi fun f ↦ ?_) _
    exact (continuous_subtypeVal.comp ((continuous_apply f).comp continuous_fst)).mul
      ((continuous_apply f).comp (continuous_subtypeVal.comp continuous_snd))

/-- Stabilizer characterization for the $(S^1)^F$-action on `P.QuadricComplexMomentAngle`. -/
theorem mem_stabilizer_quadricComplex_iff {P : GeomHPolytope F n}
    {z : P.QuadricComplexMomentAngle} {t : F → Circle} :
    t ∈ MulAction.stabilizer (F → Circle) z ↔ ∀ f : F, (z : F → ℂ) f ≠ 0 → t f = 1 := by
  rw [MulAction.mem_stabilizer_iff]
  constructor
  · intro h f hzf
    have hf : (t f : ℂ) * (z : F → ℂ) f = (z : F → ℂ) f :=
      congr_fun (congrArg Subtype.val h) f
    have h1 : (t f : ℂ) = 1 := mul_right_cancel₀ hzf (by simpa using hf)
    exact Subtype.ext h1
  · intro h
    ext f
    by_cases hzf : (z : F → ℂ) f = 0
    · simp [hzf]
    · simp [h f hzf]

/-- Coordinatewise $(\mathbb{Z}^\times)^F$-action on `P.QuadricRealMomentAngle`. -/
instance instSMulIntUnitsQuadricReal (P : GeomHPolytope F n) :
    SMul (F → ℤˣ) P.QuadricRealMomentAngle where
  smul ε u := ⟨fun f ↦ ((ε f : ℤ) : ℝ) * u.val f, by
    obtain ⟨x, hx, hux⟩ := mem_quadricRealMomentAngleSet_iff.mp u.property
    refine mem_quadricRealMomentAngleSet_iff.mpr ⟨x, hx, fun f ↦ ?_⟩
    rw [mul_pow]
    rcases Int.units_eq_one_or (ε f) with h1 | hm1
    · simp [h1, hux f]
    · simp [hm1, hux f]⟩

@[simp, grind =]
lemma smul_quadricReal_val {P : GeomHPolytope F n}
    (ε : F → ℤˣ) (u : P.QuadricRealMomentAngle) (f : F) :
    ((ε • u : P.QuadricRealMomentAngle) : F → ℝ) f =
      ((ε f : ℤ) : ℝ) * (u : F → ℝ) f := by rfl

instance instMulActionIntUnitsQuadricReal (P : GeomHPolytope F n) :
    MulAction (F → ℤˣ) P.QuadricRealMomentAngle where
  one_smul u := by ext f; simp
  mul_smul ε₁ ε₂ u := by ext f; simp [mul_assoc]

instance instContinuousSMulIntUnitsQuadricReal (P : GeomHPolytope F n) :
    ContinuousSMul (F → ℤˣ) P.QuadricRealMomentAngle where
  continuous_smul := by
    refine Continuous.subtype_mk (continuous_pi fun f ↦ ?_) _
    have hε : Continuous (fun p : (F → ℤˣ) × P.QuadricRealMomentAngle ↦ ((p.1 f : ℤ) : ℝ)) :=
      (continuous_of_discreteTopology (f := fun ε : ℤˣ ↦ ((ε : ℤ) : ℝ))).comp
        ((continuous_apply f).comp continuous_fst)
    exact hε.mul ((continuous_apply f).comp (continuous_subtypeVal.comp continuous_snd))

/-- Stabilizer characterization for the $(\mathbb{Z}^\times)^F$-action on
`P.QuadricRealMomentAngle`. -/
theorem mem_stabilizer_quadricReal_iff {P : GeomHPolytope F n}
    {u : P.QuadricRealMomentAngle} {ε : F → ℤˣ} :
    ε ∈ MulAction.stabilizer (F → ℤˣ) u ↔ ∀ f : F, (u : F → ℝ) f ≠ 0 → ε f = 1 := by
  rw [MulAction.mem_stabilizer_iff]
  constructor
  · intro h f huf
    have hf : ((ε f : ℤ) : ℝ) * (u : F → ℝ) f = (u : F → ℝ) f :=
      congr_fun (congrArg Subtype.val h) f
    have h1 : ((ε f : ℤ) : ℝ) = 1 := mul_right_cancel₀ huf (by simpa using hf)
    have h1z : (ε f : ℤ) = 1 := Int.cast_injective (α := ℝ) (by simpa using h1)
    exact Units.ext h1z
  · intro h
    ext f
    by_cases huf : (u : F → ℝ) f = 0
    · simp [huf]
    · simp [h f huf]

/-- The canonical nonnegative real section $x \mapsto (\sqrt{\mathrm{slack}_P(x)_f})_f$. -/
noncomputable def canonicalSection (P : GeomHPolytope F n) (x : P.carrier) :
    P.QuadricRealMomentAngle :=
  ⟨fun f ↦ Real.sqrt (P.slack x.val f),
    mem_quadricRealMomentAngleSet_iff.mpr
      ⟨x.val, x.property, fun f ↦ Real.sq_sqrt (slack_nonneg_iff_mem_carrier.mpr x.property f)⟩⟩

@[simp, grind =]
lemma canonicalSection_val (P : GeomHPolytope F n) (x : P.carrier) (f : F) :
    (P.canonicalSection x : F → ℝ) f = Real.sqrt (P.slack x.val f) := by rfl

theorem continuous_canonicalSection (P : GeomHPolytope F n) :
    Continuous P.canonicalSection :=
  Continuous.subtype_mk (continuous_pi fun f ↦
    Real.continuous_sqrt.comp ((P.continuous_slack_coord f).comp continuous_subtypeVal)) _

/-- Inclusion of the real quadric moment-angle space into the complex one. -/
def realToComplexQuadric (P : GeomHPolytope F n) (u : P.QuadricRealMomentAngle) :
    P.QuadricComplexMomentAngle :=
  ⟨fun f ↦ (u.val f : ℂ), by
    obtain ⟨x, hx, hux⟩ := mem_quadricRealMomentAngleSet_iff.mp u.property
    refine mem_quadricComplexMomentAngleSet_iff.mpr ⟨x, hx, fun f ↦ ?_⟩
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, hux f]⟩

@[simp, grind =]
lemma realToComplexQuadric_val (P : GeomHPolytope F n) (u : P.QuadricRealMomentAngle) (f : F) :
    (P.realToComplexQuadric u : F → ℂ) f = ((u : F → ℝ) f : ℂ) := by rfl

theorem continuous_realToComplexQuadric (P : GeomHPolytope F n) :
    Continuous P.realToComplexQuadric :=
  Continuous.subtype_mk (continuous_pi fun f ↦
    Complex.continuous_ofReal.comp ((continuous_apply f).comp continuous_subtypeVal)) _

/-- The image of `realToComplexQuadric` is the real-coordinate locus `{z | ∀ f, (z f).im = 0}`. -/
theorem range_realToComplexQuadric (P : GeomHPolytope F n) :
    Set.range P.realToComplexQuadric =
      {z : P.QuadricComplexMomentAngle | ∀ f : F, ((z : F → ℂ) f).im = 0} := by
  ext z
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, rfl⟩ f; simp
  · intro hz
    let u : P.QuadricRealMomentAngle := ⟨fun f ↦ ((z : F → ℂ) f).re, by
      obtain ⟨x, hx, hzx⟩ := mem_quadricComplexMomentAngleSet_iff.mp z.property
      refine mem_quadricRealMomentAngleSet_iff.mpr ⟨x, hx, fun f ↦ ?_⟩
      have hre : (((z : F → ℂ) f).re : ℂ) = (z : F → ℂ) f :=
        Complex.ext rfl (by simp [hz f])
      have hnorm : ‖(z : F → ℂ) f‖ = |((z : F → ℂ) f).re| := by
        calc ‖(z : F → ℂ) f‖ = ‖(((z : F → ℂ) f).re : ℂ)‖ := by rw [hre]
          _ = |((z : F → ℂ) f).re| := by rw [Complex.norm_real, Real.norm_eq_abs]
      rw [← hzx f, hnorm, sq_abs]⟩
    refine ⟨u, QuadricComplexMomentAngle.ext (funext fun f ↦ ?_)⟩
    rw [realToComplexQuadric_val]
    exact Complex.ext rfl (by simp [hz f])

theorem injective_realToComplexQuadric (P : GeomHPolytope F n) :
    Function.Injective P.realToComplexQuadric := by
  intro u v huv
  ext f
  exact Complex.ofReal_injective (congr_fun (congrArg Subtype.val huv) f)

section CompactSimpleCarriers

variable [Fintype F] {P : GeomHPolytope F n}

/-- Compactness of `P.quadricComplexMomentAngleSet` for a compact simple $H$-polytope. -/
theorem isCompact_quadricComplexMomentAngleSet (hP : P.IsCompactSimpleHPolytope) :
    IsCompact P.quadricComplexMomentAngleSet := by
  have hsq_cont : Continuous (fun z : F → ℂ ↦ fun f : F ↦ ‖z f‖ ^ 2) :=
    continuous_pi fun f ↦ (continuous_norm.comp (continuous_apply f)).pow 2
  have himg_compact : IsCompact (P.slack '' P.carrier) :=
    hP.isCompact.image P.continuous_slack
  have hclosed : IsClosed P.quadricComplexMomentAngleSet := by
    have hpre : P.quadricComplexMomentAngleSet =
        (fun z : F → ℂ ↦ fun f : F ↦ ‖z f‖ ^ 2) ⁻¹' (P.slack '' P.carrier) := by
      ext z
      simp only [mem_quadricComplexMomentAngleSet_iff, Set.mem_preimage, Set.mem_image]
      exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, funext fun f ↦ (h f).symm⟩,
        fun ⟨x, hx, h⟩ ↦ ⟨x, hx, fun f ↦ (congr_fun h f).symm⟩⟩
    rw [hpre]
    exact himg_compact.isClosed.preimage hsq_cont
  have hbdd : Bornology.IsBounded P.quadricComplexMomentAngleSet := by
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp himg_compact.isBounded
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨Real.sqrt (max R 0), fun z hz ↦ ?_⟩
    obtain ⟨x, hx, hzx⟩ := mem_quadricComplexMomentAngleSet_iff.mp hz
    have hxR : ‖P.slack x‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro f
    have hf : ‖z f‖ ^ 2 ≤ max R 0 := by
      calc ‖z f‖ ^ 2 = P.slack x f := hzx f
        _ ≤ |P.slack x f| := le_abs_self _
        _ = ‖P.slack x f‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖P.slack x‖ := norm_le_pi_norm (P.slack x) f
        _ ≤ R := hxR
        _ ≤ max R 0 := le_max_left _ _
    exact Real.le_sqrt_of_sq_le hf
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

/-- Compactness of `P.quadricRealMomentAngleSet` for a compact simple $H$-polytope. -/
theorem isCompact_quadricRealMomentAngleSet (hP : P.IsCompactSimpleHPolytope) :
    IsCompact P.quadricRealMomentAngleSet := by
  have hsq_cont : Continuous (fun u : F → ℝ ↦ fun f : F ↦ (u f) ^ 2) :=
    continuous_pi fun f ↦ (continuous_apply f).pow 2
  have himg_compact : IsCompact (P.slack '' P.carrier) :=
    hP.isCompact.image P.continuous_slack
  have hclosed : IsClosed P.quadricRealMomentAngleSet := by
    have hpre : P.quadricRealMomentAngleSet =
        (fun u : F → ℝ ↦ fun f : F ↦ (u f) ^ 2) ⁻¹' (P.slack '' P.carrier) := by
      ext u
      simp only [mem_quadricRealMomentAngleSet_iff, Set.mem_preimage, Set.mem_image]
      exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, funext fun f ↦ (h f).symm⟩,
        fun ⟨x, hx, h⟩ ↦ ⟨x, hx, fun f ↦ (congr_fun h f).symm⟩⟩
    rw [hpre]
    exact himg_compact.isClosed.preimage hsq_cont
  have hbdd : Bornology.IsBounded P.quadricRealMomentAngleSet := by
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp himg_compact.isBounded
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨Real.sqrt (max R 0), fun u hu ↦ ?_⟩
    obtain ⟨x, hx, hux⟩ := mem_quadricRealMomentAngleSet_iff.mp hu
    have hxR : ‖P.slack x‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro f
    have hf : ‖u f‖ ^ 2 ≤ max R 0 := by
      rw [Real.norm_eq_abs, sq_abs]
      calc (u f) ^ 2 = P.slack x f := hux f
        _ ≤ |P.slack x f| := le_abs_self _
        _ = ‖P.slack x f‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖P.slack x‖ := norm_le_pi_norm (P.slack x) f
        _ ≤ R := hxR
        _ ≤ max R 0 := le_max_left _ _
    exact Real.le_sqrt_of_sq_le hf
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

instance instCompactSpaceQuadricComplex (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] :
    CompactSpace P.QuadricComplexMomentAngle :=
  isCompact_iff_compactSpace.mp (isCompact_quadricComplexMomentAngleSet hP.out)

instance instCompactSpaceQuadricReal (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] :
    CompactSpace P.QuadricRealMomentAngle :=
  isCompact_iff_compactSpace.mp (isCompact_quadricRealMomentAngleSet hP.out)

/-- The canonical orbit projection $\mathcal{Z}_P \to P$ assigning to `z` the unique `x ∈ P`
with `P.slack x f = ‖z f‖ ^ 2`. -/
noncomputable def complexOrbitProj (P : GeomHPolytope F n) (_hP : P.IsCompactSimpleHPolytope)
    (z : P.QuadricComplexMomentAngle) : P.carrier :=
  ⟨(mem_quadricComplexMomentAngleSet_iff.mp z.property).choose,
   (mem_quadricComplexMomentAngleSet_iff.mp z.property).choose_spec.1⟩

@[grind =]
theorem slack_complexOrbitProj (hP : P.IsCompactSimpleHPolytope)
    (z : P.QuadricComplexMomentAngle) (f : F) :
    P.slack (P.complexOrbitProj hP z).val f = ‖(z : F → ℂ) f‖ ^ 2 :=
  ((mem_quadricComplexMomentAngleSet_iff.mp z.property).choose_spec.2 f).symm

/-- Uniqueness characterization of `complexOrbitProj`. -/
theorem complexOrbitProj_eq_iff (hP : P.IsCompactSimpleHPolytope)
    {z : P.QuadricComplexMomentAngle} {x : P.carrier} :
    P.complexOrbitProj hP z = x ↔ ∀ f : F, ‖(z : F → ℂ) f‖ ^ 2 = P.slack x.val f := by
  constructor
  · rintro rfl f; exact (slack_complexOrbitProj hP z f).symm
  · intro h
    refine Subtype.ext (injective_slack hP (funext fun f ↦ ?_))
    rw [slack_complexOrbitProj hP z f, h f]

theorem continuous_complexOrbitProj (hP : P.IsCompactSimpleHPolytope) :
    Continuous (P.complexOrbitProj hP) := by
  rw [(isClosedEmbedding_slackOnCarrier hP).isInducing.continuous_iff]
  have heq : (fun x : P.carrier ↦ P.slack x.val) ∘ P.complexOrbitProj hP =
      fun z : P.QuadricComplexMomentAngle ↦ fun f : F ↦ ‖(z : F → ℂ) f‖ ^ 2 := by
    ext z f; exact slack_complexOrbitProj hP z f
  rw [heq]
  exact continuous_pi fun f ↦
    (continuous_norm.comp ((continuous_apply f).comp continuous_subtypeVal)).pow 2

@[simp, grind =]
theorem complexOrbitProj_smul (hP : P.IsCompactSimpleHPolytope)
    (t : F → Circle) (z : P.QuadricComplexMomentAngle) :
    P.complexOrbitProj hP (t • z) = P.complexOrbitProj hP z := by
  rw [complexOrbitProj_eq_iff]
  intro f
  rw [smul_quadricComplex_val, norm_mul, Circle.norm_coe, one_mul, slack_complexOrbitProj]

/-- The canonical orbit projection $\mathbb{R}\mathcal{Z}_P \to P$ assigning to `u` the unique
`x ∈ P` with `P.slack x f = (u f) ^ 2`. -/
noncomputable def realOrbitProj (P : GeomHPolytope F n) (_hP : P.IsCompactSimpleHPolytope)
    (u : P.QuadricRealMomentAngle) : P.carrier :=
  ⟨(mem_quadricRealMomentAngleSet_iff.mp u.property).choose,
   (mem_quadricRealMomentAngleSet_iff.mp u.property).choose_spec.1⟩

@[grind =]
theorem slack_realOrbitProj (hP : P.IsCompactSimpleHPolytope)
    (u : P.QuadricRealMomentAngle) (f : F) :
    P.slack (P.realOrbitProj hP u).val f = ((u : F → ℝ) f) ^ 2 :=
  ((mem_quadricRealMomentAngleSet_iff.mp u.property).choose_spec.2 f).symm

/-- Uniqueness characterization of `realOrbitProj`. -/
theorem realOrbitProj_eq_iff (hP : P.IsCompactSimpleHPolytope)
    {u : P.QuadricRealMomentAngle} {x : P.carrier} :
    P.realOrbitProj hP u = x ↔ ∀ f : F, ((u : F → ℝ) f) ^ 2 = P.slack x.val f := by
  constructor
  · rintro rfl f; exact (slack_realOrbitProj hP u f).symm
  · intro h
    refine Subtype.ext (injective_slack hP (funext fun f ↦ ?_))
    rw [slack_realOrbitProj hP u f, h f]

theorem continuous_realOrbitProj (hP : P.IsCompactSimpleHPolytope) :
    Continuous (P.realOrbitProj hP) := by
  rw [(isClosedEmbedding_slackOnCarrier hP).isInducing.continuous_iff]
  have heq : (fun x : P.carrier ↦ P.slack x.val) ∘ P.realOrbitProj hP =
      fun u : P.QuadricRealMomentAngle ↦ fun f : F ↦ ((u : F → ℝ) f) ^ 2 := by
    ext u f; exact slack_realOrbitProj hP u f
  rw [heq]
  exact continuous_pi fun f ↦ ((continuous_apply f).comp continuous_subtypeVal).pow 2

@[simp, grind =]
theorem realOrbitProj_smul (hP : P.IsCompactSimpleHPolytope)
    (ε : F → ℤˣ) (u : P.QuadricRealMomentAngle) :
    P.realOrbitProj hP (ε • u) = P.realOrbitProj hP u := by
  rw [realOrbitProj_eq_iff]
  intro f
  rw [smul_quadricReal_val, mul_pow, slack_realOrbitProj]
  rcases Int.units_eq_one_or (ε f) with h1 | hm1
  · simp [h1]
  · simp [hm1]

@[simp, grind =]
theorem realOrbitProj_canonicalSection (hP : P.IsCompactSimpleHPolytope) (x : P.carrier) :
    P.realOrbitProj hP (P.canonicalSection x) = x := by
  rw [realOrbitProj_eq_iff]
  intro f
  exact Real.sq_sqrt (slack_nonneg_iff_mem_carrier.mpr x.property f)

@[simp, grind =]
theorem complexOrbitProj_realToComplexQuadric (hP : P.IsCompactSimpleHPolytope)
    (u : P.QuadricRealMomentAngle) :
    P.complexOrbitProj hP (P.realToComplexQuadric u) = P.realOrbitProj hP u := by
  rw [complexOrbitProj_eq_iff]
  intro f
  rw [realToComplexQuadric_val, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    slack_realOrbitProj]

theorem surjective_complexOrbitProj (hP : P.IsCompactSimpleHPolytope) :
    Function.Surjective (P.complexOrbitProj hP) := fun x ↦
  ⟨P.realToComplexQuadric (P.canonicalSection x), by simp⟩

theorem surjective_realOrbitProj (hP : P.IsCompactSimpleHPolytope) :
    Function.Surjective (P.realOrbitProj hP) := fun x ↦
  ⟨P.canonicalSection x, realOrbitProj_canonicalSection hP x⟩

/-- Fibers of `complexOrbitProj` coincide with $(S^1)^F$-orbits. -/
theorem complexOrbitProj_eq_iff_orbitRel (hP : P.IsCompactSimpleHPolytope)
    {z w : P.QuadricComplexMomentAngle} :
    P.complexOrbitProj hP z = P.complexOrbitProj hP w ↔
      MulAction.orbitRel (F → Circle) P.QuadricComplexMomentAngle z w := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  refine ⟨fun h ↦ ?_, fun ⟨t, ht⟩ ↦ ht ▸ complexOrbitProj_smul hP t w⟩
  have hnorm : ∀ f : F, ‖(z : F → ℂ) f‖ = ‖(w : F → ℂ) f‖ := fun f ↦ by
    have hsq : ‖(z : F → ℂ) f‖ ^ 2 = ‖(w : F → ℂ) f‖ ^ 2 := by
      rw [← slack_complexOrbitProj hP z f, ← slack_complexOrbitProj hP w f, h]
    nlinarith [norm_nonneg ((z : F → ℂ) f), norm_nonneg ((w : F → ℂ) f)]
  have hcoord : ∀ f : F, ∃ u : Circle, (u : ℂ) * (w : F → ℂ) f = (z : F → ℂ) f := fun f ↦ by
    by_cases hw0 : (w : F → ℂ) f = 0
    · have hz0 : (z : F → ℂ) f = 0 := norm_eq_zero.mp (by simpa [hw0] using hnorm f)
      exact ⟨1, by simp [hw0, hz0]⟩
    · refine ⟨⟨(z : F → ℂ) f / (w : F → ℂ) f, ?_⟩, div_mul_cancel₀ _ hw0⟩
      change (z : F → ℂ) f / (w : F → ℂ) f ∈ Metric.sphere (0 : ℂ) 1
      rw [Metric.mem_sphere, dist_zero_right, norm_div, hnorm f]
      exact div_self (norm_ne_zero_iff.mpr hw0)
  choose t ht using hcoord
  exact ⟨t, QuadricComplexMomentAngle.ext (funext ht)⟩

/-- Fibers of `realOrbitProj` coincide with $(\mathbb{Z}^\times)^F$-orbits. -/
theorem realOrbitProj_eq_iff_orbitRel (hP : P.IsCompactSimpleHPolytope)
    {u v : P.QuadricRealMomentAngle} :
    P.realOrbitProj hP u = P.realOrbitProj hP v ↔
      MulAction.orbitRel (F → ℤˣ) P.QuadricRealMomentAngle u v := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  refine ⟨fun h ↦ ?_, fun ⟨ε, hε⟩ ↦ hε ▸ realOrbitProj_smul hP ε v⟩
  have hcoord : ∀ f : F, ∃ s : ℤˣ, ((s : ℤ) : ℝ) * (v : F → ℝ) f = (u : F → ℝ) f := fun f ↦ by
    have hsq : ((u : F → ℝ) f) ^ 2 = ((v : F → ℝ) f) ^ 2 := by
      rw [← slack_realOrbitProj hP u f, ← slack_realOrbitProj hP v f, h]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | hneg
    · exact ⟨1, by simp [heq]⟩
    · exact ⟨-1, by simp [hneg]⟩
  choose ε hε using hcoord
  exact ⟨ε, QuadricRealMomentAngle.ext (funext hε)⟩

/-- Orbit-space homeomorphism $\mathcal{Z}_P / (S^1)^F \simeq_{\mathrm{t}} P$. -/
noncomputable def complexOrbitHomeomorph (P : GeomHPolytope F n)
    (hP : P.IsCompactSimpleHPolytope) :
    MulAction.orbitRel.Quotient (F → Circle) P.QuadricComplexMomentAngle ≃ₜ P.carrier where
  toFun := Quotient.lift (P.complexOrbitProj hP) fun _ _ h ↦
    (complexOrbitProj_eq_iff_orbitRel hP).mpr h
  invFun x := Quotient.mk'' (P.realToComplexQuadric (P.canonicalSection x))
  left_inv q := Quotient.inductionOn q fun z ↦ Quotient.sound' <|
    (complexOrbitProj_eq_iff_orbitRel hP).mp (by simp)
  right_inv x := by simp
  continuous_toFun := continuous_quot_lift _ (continuous_complexOrbitProj hP)
  continuous_invFun := continuous_quot_mk.comp
    (P.continuous_realToComplexQuadric.comp P.continuous_canonicalSection)

@[simp, grind =]
lemma complexOrbitHomeomorph_mk (hP : P.IsCompactSimpleHPolytope)
    (z : P.QuadricComplexMomentAngle) :
    P.complexOrbitHomeomorph hP (Quotient.mk'' z) = P.complexOrbitProj hP z := by rfl

@[simp, grind =]
lemma complexOrbitHomeomorph_symm_apply (hP : P.IsCompactSimpleHPolytope) (x : P.carrier) :
    (P.complexOrbitHomeomorph hP).symm x =
      Quotient.mk'' (P.realToComplexQuadric (P.canonicalSection x)) := by rfl

/-- Orbit-space homeomorphism $\mathbb{R}\mathcal{Z}_P / (\mathbb{Z}^\times)^F \simeq_{\mathrm{t}}
P$. -/
noncomputable def realOrbitHomeomorph (P : GeomHPolytope F n)
    (hP : P.IsCompactSimpleHPolytope) :
    MulAction.orbitRel.Quotient (F → ℤˣ) P.QuadricRealMomentAngle ≃ₜ P.carrier where
  toFun := Quotient.lift (P.realOrbitProj hP) fun _ _ h ↦
    (realOrbitProj_eq_iff_orbitRel hP).mpr h
  invFun x := Quotient.mk'' (P.canonicalSection x)
  left_inv q := Quotient.inductionOn q fun u ↦ Quotient.sound' <|
    (realOrbitProj_eq_iff_orbitRel hP).mp (by simp)
  right_inv x := by simp
  continuous_toFun := continuous_quot_lift _ (continuous_realOrbitProj hP)
  continuous_invFun := continuous_quot_mk.comp P.continuous_canonicalSection

@[simp, grind =]
lemma realOrbitHomeomorph_mk (hP : P.IsCompactSimpleHPolytope)
    (u : P.QuadricRealMomentAngle) :
    P.realOrbitHomeomorph hP (Quotient.mk'' u) = P.realOrbitProj hP u := by rfl

@[simp, grind =]
lemma realOrbitHomeomorph_symm_apply (hP : P.IsCompactSimpleHPolytope) (x : P.carrier) :
    (P.realOrbitHomeomorph hP).symm x = Quotient.mk'' (P.canonicalSection x) := by rfl

end CompactSimpleCarriers

end QuadricCarriers

/-! ### 3. Vertex open stars and vertex affine slack coordinates -/

section VertexCoordinates

variable {F : Type*} [Fintype F] {n : ℕ}

/-- The open star of a vertex `v` in `P.carrier`: points whose slack on every facet outside
`P.activeFacets v` is strictly positive. -/
def vertexOpen (P : GeomHPolytope F n) (v : Fin n → ℝ) : Set P.carrier :=
  {x : P.carrier | ∀ f : F, f ∉ P.activeFacets v → 0 < P.slack x.val f}

/-- Definitional unfolding of `GeomHPolytope.vertexOpen`. -/
lemma vertexOpen_def (P : GeomHPolytope F n) (v : Fin n → ℝ) :
    P.vertexOpen v = {x : P.carrier | ∀ f : F, f ∉ P.activeFacets v → 0 < P.slack x.val f} := by rfl

@[simp, grind =]
lemma mem_vertexOpen_iff {P : GeomHPolytope F n} {v : Fin n → ℝ} {x : P.carrier} :
    x ∈ P.vertexOpen v ↔ ∀ f : F, f ∉ P.activeFacets v → 0 < P.slack x.val f := by rfl

/-- Equivalently, `x ∈ P.vertexOpen v` iff `P.activeFacets x.1 ⊆ P.activeFacets v`. -/
theorem mem_vertexOpen_iff_activeFacets_subset {P : GeomHPolytope F n} {v : Fin n → ℝ}
    {x : P.carrier} : x ∈ P.vertexOpen v ↔ P.activeFacets x.val ⊆ P.activeFacets v := by
  simp only [mem_vertexOpen_iff, slack_pos_iff_notMem_activeFacets x.property, Finset.subset_iff]
  exact ⟨fun h f hf ↦ by by_contra hfv; exact h f hfv hf, fun h f hfv hfx ↦ hfv (h hfx)⟩

/-- Every vertex open star `P.vertexOpen v` is open in `P.carrier`. -/
theorem isOpen_vertexOpen (P : GeomHPolytope F n) (v : Fin n → ℝ) :
    IsOpen (P.vertexOpen v) := by
  have h : P.vertexOpen v = ⋂ f : {f : F // f ∉ P.activeFacets v},
      {x : P.carrier | 0 < P.slack x.val f.val} := by
    ext x; simp [mem_vertexOpen_iff]
  rw [h]
  exact isOpen_iInter_of_finite fun f ↦
    isOpen_lt continuous_const ((P.continuous_slack_coord f.val).comp continuous_subtypeVal)

/-- Every point of a compact simple $H$-polytope lies in `P.vertexOpen v` for some vertex `v`. -/
theorem exists_vertex_mem_vertexOpen {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope)
    (x : P.carrier) : ∃ v ∈ P.vertices, x ∈ P.vertexOpen v := by
  have hσ : (P.faceSet (P.activeFacets x.val)).Nonempty :=
    ⟨x.val, (subset_activeFacets_iff_mem_faceSet x.property).mp Finset.Subset.rfl⟩
  obtain ⟨v, hv, _, hsub⟩ := hP.exists_vertex_superset hσ
  exact ⟨v, hv, mem_vertexOpen_iff_activeFacets_subset.mpr hsub⟩

/-- A fixed enumeration `Fin n ≃ P.activeFacets v` for a vertex `v ∈ P.vertices`. -/
noncomputable def vertexActiveEquiv (P : GeomHPolytope F n) {v : Fin n → ℝ}
    (hv : v ∈ P.vertices) : Fin n ≃ P.activeFacets v :=
  (Finset.equivFinOfCardEq (mem_vertices_iff.mp hv).2).symm

/-- A fixed enumeration `Fin (Fintype.card F - n) ≃ (P.activeFacets v)ᶜ` for `v ∈ P.vertices`. -/
noncomputable def vertexInactiveEquiv (P : GeomHPolytope F n) {v : Fin n → ℝ}
    (hv : v ∈ P.vertices) :
    Fin (Fintype.card F - n) ≃ {f : F // f ∉ P.activeFacets v} := by
  classical
  have hcard : Fintype.card {f : F // f ∉ P.activeFacets v} = Fintype.card F - n := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, (mem_vertices_iff.mp hv).2]
  exact (Fintype.equivFinOfCardEq hcard).symm

/-- Splitting equivalence `(Fin n ⊕ Fin (card F - n)) ≃ F` at a vertex `v ∈ P.vertices`. -/
noncomputable def vertexFacetSplitEquiv (P : GeomHPolytope F n) {v : Fin n → ℝ}
    (hv : v ∈ P.vertices) : (Fin n ⊕ Fin (Fintype.card F - n)) ≃ F := by
  classical
  exact (Equiv.sumCongr (P.vertexActiveEquiv hv) (P.vertexInactiveEquiv hv)).trans
    (Equiv.sumCompl (· ∈ P.activeFacets v))

@[simp, grind =]
lemma vertexFacetSplitEquiv_inl (P : GeomHPolytope F n) {v : Fin n → ℝ}
    (hv : v ∈ P.vertices) (s : Fin n) :
    P.vertexFacetSplitEquiv hv (Sum.inl s) = (P.vertexActiveEquiv hv s).val := by
  classical
  simp [vertexFacetSplitEquiv]

@[simp, grind =]
lemma vertexFacetSplitEquiv_inr (P : GeomHPolytope F n) {v : Fin n → ℝ}
    (hv : v ∈ P.vertices) (k : Fin (Fintype.card F - n)) :
    P.vertexFacetSplitEquiv hv (Sum.inr k) = (P.vertexInactiveEquiv hv k).val := by
  classical
  simp [vertexFacetSplitEquiv]

/-- For a compact simple $H$-polytope, `n ≤ Fintype.card F`. -/
theorem dim_le_card_facets {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope) :
    n ≤ Fintype.card F := by
  obtain ⟨v, hv⟩ := hP.vertices_nonempty
  calc n = (P.activeFacets v).card := (mem_vertices_iff.mp hv).2.symm
    _ ≤ Fintype.card F := Finset.card_le_univ _

private noncomputable def vertexSlackLinearEquiv {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) {v : Fin n → ℝ} (hv : v ∈ P.vertices) :
    (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) := by
  obtain ⟨hvP, hvcard⟩ := mem_vertices_iff.mp hv
  let e := P.vertexActiveEquiv hv
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun x s ↦ -(P.normal (e s).val ⬝ᵥ x)
      map_add' := fun x y ↦ by ext s; simp only [dotProduct_add, Pi.add_apply]; ring
      map_smul' := fun a x ↦ by ext s; simp [dotProduct_smul, mul_neg] }
  have hinj : Function.Injective L := by
    have hσne : (P.faceSet (P.activeFacets v)).Nonempty :=
      ⟨v, (subset_activeFacets_iff_mem_faceSet hvP).mp Finset.Subset.rfl⟩
    have hli := hP.geomSimple (P.activeFacets v) hσne
    have hspan : Submodule.span ℝ (Set.range fun f : P.activeFacets v ↦ P.normal f.val) = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [finrank_span_eq_card hli, Fintype.card_coe, hvcard, Module.finrank_fin_fun]
    intro x y hxy
    have hdot : ∀ z : Fin n → ℝ, z ⬝ᵥ (x - y) = 0 := fun z ↦ by
      have hz : z ∈ Submodule.span ℝ (Set.range fun f : P.activeFacets v ↦ P.normal f.val) := by
        rw [hspan]; exact Submodule.mem_top
      induction hz using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨f, rfl⟩ := hu
        have hf := congr_fun hxy (e.symm f)
        simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Equiv.apply_symm_apply, neg_inj] at hf
        rw [dotProduct_sub, hf, sub_self]
      | zero => simp
      | add u w _ _ hu hw => rw [add_dotProduct, hu, hw, add_zero]
      | smul a u _ hu => rw [smul_dotProduct, hu, smul_eq_mul, mul_zero]
    have hself : (x - y) ⬝ᵥ (x - y) = 0 := hdot (x - y)
    have hsub : x - y = 0 := by
      ext i
      have hle : (x - y) i * (x - y) i ≤ 0 := by
        rw [← hself]
        exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg ((x - y) j)) (Finset.mem_univ i)
      exact mul_self_eq_zero.mp (le_antisymm hle (mul_self_nonneg _))
    exact sub_eq_zero.mp hsub
  exact (LinearEquiv.ofInjectiveEndo L hinj).toContinuousLinearEquiv

private lemma vertexSlackLinearEquiv_apply {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (x : Fin n → ℝ) (s : Fin n) :
    vertexSlackLinearEquiv hP hv x s = -(P.normal (P.vertexActiveEquiv hv s).val ⬝ᵥ x) := by rfl

/-- The affine homeomorphism `x ↦ (s ↦ P.slack x (e_v s))` sending vertex `v` to `0`. -/
noncomputable def vertexSlackHomeomorph (P : GeomHPolytope F n)
    (hP : P.IsCompactSimpleHPolytope) {v : Fin n → ℝ} (hv : v ∈ P.vertices) :
    (Fin n → ℝ) ≃ₜ (Fin n → ℝ) :=
  (vertexSlackLinearEquiv hP hv).toHomeomorph.trans
    (Homeomorph.addLeft (fun s : Fin n ↦ P.bound (P.vertexActiveEquiv hv s).val))

@[simp, grind =]
lemma vertexSlackHomeomorph_apply {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) {v : Fin n → ℝ}
    (hv : v ∈ P.vertices) (x : Fin n → ℝ) (s : Fin n) :
    P.vertexSlackHomeomorph hP hv x s = P.slack x (P.vertexActiveEquiv hv s).val := by
  simp [vertexSlackHomeomorph, vertexSlackLinearEquiv_apply, slack_apply, sub_eq_add_neg]

private lemma vertexSlackHomeomorph_symm_eq {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) {v : Fin n → ℝ}
    (hv : v ∈ P.vertices) (y : Fin n → ℝ) :
    (P.vertexSlackHomeomorph hP hv).symm y =
      (vertexSlackLinearEquiv hP hv).symm
        (y - fun s : Fin n ↦ P.bound (P.vertexActiveEquiv hv s).val) := by
  rw [Homeomorph.symm_apply_eq]
  ext s
  simp [vertexSlackHomeomorph]

@[grind =]
lemma slack_vertexSlackHomeomorph_symm_active {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) (y : Fin n → ℝ) (s : Fin n) :
    P.slack ((P.vertexSlackHomeomorph hP hv).symm y) (P.vertexActiveEquiv hv s).val = y s := by
  have := congr_fun ((P.vertexSlackHomeomorph hP hv).apply_symm_apply y) s
  simpa [vertexSlackHomeomorph_apply] using this

/-- The affine slack expression for facet `f` as a function of the active slacks at vertex `v`. -/
noncomputable def vertexSlackExpr (P : GeomHPolytope F n) (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) (f : F) (y : Fin n → ℝ) : ℝ :=
  P.slack ((P.vertexSlackHomeomorph hP hv).symm y) f

lemma vertexSlackExpr_def {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope) {v : Fin n → ℝ}
    (hv : v ∈ P.vertices) (f : F) (y : Fin n → ℝ) :
    P.vertexSlackExpr hP hv f y = P.slack ((P.vertexSlackHomeomorph hP hv).symm y) f := by rfl

lemma vertexSlackExpr_slack {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) (f : F) (x : Fin n → ℝ) :
    P.vertexSlackExpr hP hv f (fun s ↦ P.slack x (P.vertexActiveEquiv hv s).val) = P.slack x f := by
  have h : (fun s ↦ P.slack x (P.vertexActiveEquiv hv s).val) =
      P.vertexSlackHomeomorph hP hv x := by
    ext s; simp
  rw [vertexSlackExpr_def, h, Homeomorph.symm_apply_apply]

lemma contDiff_vertexSlackHomeomorph_symm {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) :
    ContDiff ℝ ∞ (P.vertexSlackHomeomorph hP hv).symm := by
  have heq : (P.vertexSlackHomeomorph hP hv).symm = fun y : Fin n → ℝ ↦
      (vertexSlackLinearEquiv hP hv).symm
        (y - fun s : Fin n ↦ P.bound (P.vertexActiveEquiv hv s).val) :=
    funext (vertexSlackHomeomorph_symm_eq hP hv)
  rw [heq]
  exact (vertexSlackLinearEquiv hP hv).symm.contDiff.comp (contDiff_id.sub contDiff_const)

/-- For every facet `f`, `P.vertexSlackExpr hP hv f` is $C^\infty$ (in fact affine-linear). -/
theorem contDiff_vertexSlackExpr {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) (f : F) :
    ContDiff ℝ ∞ (P.vertexSlackExpr hP hv f) := by
  let Lf : (Fin n → ℝ) →L[ℝ] ℝ :=
    ({ toFun := fun x ↦ P.normal f ⬝ᵥ x
       map_add' := fun x y ↦ dotProduct_add _ x y
       map_smul' := fun a x ↦ by simp [dotProduct_smul] } :
      (Fin n → ℝ) →ₗ[ℝ] ℝ).toContinuousLinearMap
  have hslack : ContDiff ℝ ∞ (fun x : Fin n → ℝ ↦ P.slack x f) :=
    contDiff_const.sub Lf.contDiff
  exact hslack.comp (contDiff_vertexSlackHomeomorph_symm hP hv)

/-- For any `y : Fin n → ℝ` with nonnegative coordinates and nonnegative inactive slack expressions,
the reconstructed point `(vertexSlackHomeomorph hP hv).symm y` lies in `P.carrier`. -/
lemma vertexSlackHomeomorph_symm_mem_carrier {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    {y : Fin n → ℝ} (hy_nn : ∀ s : Fin n, 0 ≤ y s)
    (hy_inact : ∀ k : Fin (Fintype.card F - n),
      0 ≤ P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val y) :
    (P.vertexSlackHomeomorph hP hv).symm y ∈ P.carrier := by
  rw [← slack_nonneg_iff_mem_carrier]
  intro f
  by_cases hf : f ∈ P.activeFacets v
  · let s := (P.vertexActiveEquiv hv).symm ⟨f, hf⟩
    have hs : (P.vertexActiveEquiv hv s).val = f := by simp [s]
    rw [← hs, slack_vertexSlackHomeomorph_symm_active]
    exact hy_nn s
  · let k := (P.vertexInactiveEquiv hv).symm ⟨f, hf⟩
    have hk : (P.vertexInactiveEquiv hv k).val = f := by simp [k]
    rw [← hk]
    exact hy_inact k

end VertexCoordinates

end GeomHPolytope
