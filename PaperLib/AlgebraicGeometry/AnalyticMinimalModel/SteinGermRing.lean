module

public import PaperLib.AlgebraicGeometry.Analytification.HolomorphicSpace
public import TauCeti.Analysis.Complex.PolynomialHull.Basic

import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Noetherian

/-!
# Holomorphic Hulls, Stein Manifolds, and Subset Germ Section Rings

This module develops uniform function-family hulls (`AlgebraicGeometry.uniformHolomorphicHull`),
bridges global holomorphic hulls on $\mathbb{C}^n$ with polynomial hulls
(`TauCeti.polynomialHull`), defines Stein complex manifolds (`AlgebraicGeometry.IsSteinManifold`)
together with positive Stein witnesses ($\mathbb{C}^n$ and open polydiscs) and negative geometric
obstructions (compact connected complex manifolds and the Hartogs--Kontinuitätssatz punctured plane
$\mathbb{C}^2 \setminus \{0\}$), and constructs filtered colimit germ section rings
$\mathcal{O}_X(K)$ along arbitrary subsets $K \subseteq X$ (`TopCat.Presheaf.subsetSectionRing`),
establishing their singleton stalk isomorphism, open-subspace restriction isomorphism, and
Noetherianity at points of boundaryless complex manifolds.

## Main declarations

* `AlgebraicGeometry.uniformHolomorphicHull`: the uniform hull of a subset `K : Set X` with respect
  to a family `F : Set (X → ℂ)` of complex-valued functions.
* `AlgebraicGeometry.globalHolomorphicFunctions`: the family of global holomorphic
  (`MDifferentiable`) functions `M → ℂ` on a complex charted space `M`.
* `AlgebraicGeometry.uniformHolomorphicHull_mvPolynomial_eq_polynomialHull`: identification of the
  uniform hull with respect to multivariate polynomials on `ι → ℂ` with `TauCeti.polynomialHull`.
* `AlgebraicGeometry.IsSteinManifold`: Stein complex manifold predicate requiring `T2Space`,
  `SecondCountableTopology`, holomorphic convexity, global holomorphic point separation, and local
  holomorphic immersions into `ℂⁿ`.
* `AlgebraicGeometry.isSteinManifold_pi_complex`,
  `AlgebraicGeometry.isSteinManifold_openBall_pi_complex`: Steinness of `ℂⁿ` and of open polydiscs
  in `ℂⁿ`.
* `AlgebraicGeometry.not_isSteinManifold_of_compactSpace`,
  `AlgebraicGeometry.not_isSteinManifold_puncturedComplexPlane2`: non-Steinness of nontrivial
  compact preconnected complex manifolds and of `ℂ² \ {0}`.
* `TopCat.Presheaf.SubsetOpenNhds`, `TopCat.Presheaf.subsetSectionRing`: the poset of open
  neighborhoods of a subset `K : Set X` and the filtered colimit commutative ring of sections near
  `K`, with germ maps `TopCat.Presheaf.subsetSectionGerm` and contravariant restriction morphisms
  `TopCat.Presheaf.subsetSectionMap`.
* `TopCat.Presheaf.subsetSectionRingSingletonIso`,
  `TopCat.Presheaf.subsetSectionRingRestrictIso`: canonical ring isomorphisms identifying
  `F.subsetSectionRing {x}` with the stalk `F.stalk x` and identifying subset section rings of an
  open-subspace restriction with subset section rings along the ambient image.
* `AlgebraicGeometry.isNoetherianRing_subsetSectionRing_singleton`: Noetherianity of singleton
  subset section rings on finite-dimensional boundaryless complex manifolds.
-/

@[expose] public section

open CategoryTheory Limits TopologicalSpace Opposite Set Filter
open scoped ContDiff Manifold Topology

namespace AlgebraicGeometry

/-! ### 1. Uniform function-family hulls and polynomial hull bridges -/

section UniformHull

/-- The uniform hull of a subset `K : Set X` with respect to a family `F : Set (X → ℂ)` of
complex-valued functions, consisting of all `x : X` such that every upper bound `M : ℝ` for `‖f ·‖`
on `K` (`f ∈ F`) also bounds `‖f x‖`. -/
def uniformHolomorphicHull {X : Type*} (F : Set (X → ℂ)) (K : Set X) : Set X :=
  {x : X | ∀ f ∈ F, ∀ M : ℝ, (∀ y ∈ K, ‖f y‖ ≤ M) → ‖f x‖ ≤ M}

/-- Definitional unfolding of `AlgebraicGeometry.uniformHolomorphicHull`. -/
theorem uniformHolomorphicHull_def {X : Type*} (F : Set (X → ℂ)) (K : Set X) :
    uniformHolomorphicHull F K = {x : X | ∀ f ∈ F, ∀ M : ℝ, (∀ y ∈ K, ‖f y‖ ≤ M) → ‖f x‖ ≤ M} := rfl

/-- Membership characterization of `AlgebraicGeometry.uniformHolomorphicHull`. -/
@[grind =] theorem mem_uniformHolomorphicHull_iff {X : Type*} {F : Set (X → ℂ)}
    {K : Set X} {x : X} :
    x ∈ uniformHolomorphicHull F K ↔ ∀ f ∈ F, ∀ M : ℝ, (∀ y ∈ K, ‖f y‖ ≤ M) → ‖f x‖ ≤ M := Iff.rfl

/-- Every subset `K` is contained in its uniform hull `uniformHolomorphicHull F K`. -/
theorem subset_uniformHolomorphicHull {X : Type*} (F : Set (X → ℂ)) (K : Set X) :
    K ⊆ uniformHolomorphicHull F K := fun _ hx _ _ _ hM ↦ hM _ hx

/-- `uniformHolomorphicHull F` is monotone in the subset `K`. -/
theorem uniformHolomorphicHull_mono {X : Type*} {F : Set (X → ℂ)} {K₁ K₂ : Set X} (hK : K₁ ⊆ K₂) :
    uniformHolomorphicHull F K₁ ⊆ uniformHolomorphicHull F K₂ :=
  fun _ hx f hf M hM ↦ hx f hf M fun y hy ↦ hM y (hK hy)

/-- `uniformHolomorphicHull` is antitone in the function family `F`: enlarging `F` shrinks the
hull. -/
theorem uniformHolomorphicHull_anti {X : Type*} {F₁ F₂ : Set (X → ℂ)} (hF : F₁ ⊆ F₂) (K : Set X) :
    uniformHolomorphicHull F₂ K ⊆ uniformHolomorphicHull F₁ K :=
  fun _ hx f hf M hM ↦ hx f (hF hf) M hM

/-- Forming the uniform hull with respect to a fixed family `F` is idempotent. -/
@[simp]
theorem uniformHolomorphicHull_idem {X : Type*} (F : Set (X → ℂ)) (K : Set X) :
    uniformHolomorphicHull F (uniformHolomorphicHull F K) = uniformHolomorphicHull F K :=
  Subset.antisymm (fun _ hx f hf M hM ↦ hx f hf M fun _ hy ↦ hy f hf M hM)
    (subset_uniformHolomorphicHull F _)

/-- When every function in `F` is continuous on a topological space `X`, the uniform hull
`uniformHolomorphicHull F K` is closed in `X`. -/
theorem isClosed_uniformHolomorphicHull {X : Type*} [TopologicalSpace X] {F : Set (X → ℂ)}
    (hF : ∀ f ∈ F, Continuous f) (K : Set X) : IsClosed (uniformHolomorphicHull F K) := by
  have heq : uniformHolomorphicHull F K =
      ⋂ (f ∈ F) (M : ℝ) (_ : ∀ y ∈ K, ‖f y‖ ≤ M), {x : X | ‖f x‖ ≤ M} := by
    ext x; simp [mem_uniformHolomorphicHull_iff]
  rw [heq]
  exact isClosed_biInter fun f hf ↦ isClosed_iInter fun M ↦ isClosed_iInter fun _ ↦
    isClosed_le (hF f hf).norm continuous_const

/-- If `F` contains a function uniformly bounded below in norm by a positive constant `c > 0`, then
the uniform hull of the empty set is empty. -/
theorem uniformHolomorphicHull_empty_eq_empty {X : Type*} {F : Set (X → ℂ)}
    (hF : ∃ f ∈ F, ∃ c : ℝ, 0 < c ∧ ∀ x : X, c ≤ ‖f x‖) : uniformHolomorphicHull F ∅ = ∅ := by
  rcases hF with ⟨f, hf, c, hc, hfc⟩
  refine eq_empty_of_forall_notMem fun x hx ↦ ?_
  linarith [hx f hf 0 (by simp), hfc x]

end UniformHull

section GlobalHolomorphic

/-- The family of global holomorphic (`MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ)`) complex-valued functions on a
charted space `M` modelled on a complex normed space `E`. -/
def globalHolomorphicFunctions (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] : Set (M → ℂ) :=
  {f : M → ℂ | MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) f}

/-- Definitional unfolding of `AlgebraicGeometry.globalHolomorphicFunctions`. -/
theorem globalHolomorphicFunctions_def (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] :
    globalHolomorphicFunctions E M = {f : M → ℂ | MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) f} := rfl

/-- Membership characterization of `AlgebraicGeometry.globalHolomorphicFunctions`. -/
@[simp, grind =] theorem mem_globalHolomorphicFunctions_iff {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] {f : M → ℂ} :
    f ∈ globalHolomorphicFunctions E M ↔ MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) f := Iff.rfl

private lemma mdifferentiable_opens_subtype_val {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M] (U : Opens M) :
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) (Subtype.val : U → M) :=
  (contMDiff_subtypeVal (n := (1 : ℕ∞ω))).mdifferentiable one_ne_zero

/-- On a finite-dimensional boundaryless complex manifold `M`, a function `f : M → ℂ` belongs to
`globalHolomorphicFunctions E M` if and only if its restriction to `⊤ : Opens M` arises from a
global section of `holomorphicLocallyRingedSpace E M`. -/
theorem mem_globalHolomorphicFunctions_iff_exists_section {E M : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M] {f : M → ℂ} :
    f ∈ globalHolomorphicFunctions E M ↔
      ∃ s : (holomorphicLocallyRingedSpace E M).presheaf.obj (op ⊤),
        ∀ x : M, s ⟨x, trivial⟩ = f x := by
  rw [mem_globalHolomorphicFunctions_iff]
  refine ⟨fun hf ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
  · have hf_top : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) (fun u : (⊤ : Opens M) ↦ f u.val) :=
      hf.comp (mdifferentiable_opens_subtype_val (⊤ : Opens M))
    obtain ⟨s, hs⟩ :=
      (exists_section_holomorphicLocallyRingedSpace_iff_mdifferentiable (⊤ : Opens M) _).mpr hf_top
    exact ⟨s, fun x ↦ congr_fun hs ⟨x, trivial⟩⟩
  · have hsec := mdifferentiable_section_holomorphicLocallyRingedSpace (⊤ : Opens M) s
    let topHomeo : M → (⊤ : Opens M) := fun x ↦ ⟨x, trivial⟩
    have htop : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ topHomeo :=
      (ContMDiff.subtypeVal_comp_iff (⊤ : Opens M) topHomeo).mp contMDiff_id
    have heq : f = s ∘ topHomeo := funext fun x ↦ (hs x).symm
    exact heq ▸ hsec.comp (htop.mdifferentiable (by simp))

/-- Over any index type `ι`, the uniform hull of `K : Set (ι → ℂ)` with respect to the family of
multivariate polynomial evaluations coincides with `TauCeti.polynomialHull K`. -/
theorem uniformHolomorphicHull_mvPolynomial_eq_polynomialHull {ι : Type*} (K : Set (ι → ℂ)) :
    uniformHolomorphicHull
        (Set.range fun p : MvPolynomial ι ℂ ↦ fun z : ι → ℂ ↦ MvPolynomial.eval z p) K =
      TauCeti.polynomialHull K := by
  ext z
  simp only [mem_uniformHolomorphicHull_iff, TauCeti.mem_polynomialHull_iff, Set.mem_range,
    forall_exists_index, forall_apply_eq_imp_iff]

/-- Over any finite index type `ι`, every multivariate polynomial evaluation map `z ↦ eval z p`
belongs to `globalHolomorphicFunctions (ι → ℂ) (ι → ℂ)`. -/
theorem mvPolynomial_eval_mem_globalHolomorphicFunctions {ι : Type*} [Fintype ι]
    (p : MvPolynomial ι ℂ) :
    (fun z : ι → ℂ ↦ MvPolynomial.eval z p) ∈ globalHolomorphicFunctions (ι → ℂ) (ι → ℂ) := by
  rw [mem_globalHolomorphicFunctions_iff]
  suffices hdiff : Differentiable ℂ (fun z : ι → ℂ ↦ MvPolynomial.eval z p) from
    hdiff.mdifferentiable
  induction p using MvPolynomial.induction_on with
  | C a => exact (funext fun _ ↦ MvPolynomial.eval_C a : _ = fun _ ↦ a) ▸ differentiable_const a
  | add p q hp hq =>
    exact (funext fun _ ↦ map_add _ _ _ : _ = (fun z ↦ MvPolynomial.eval z p) + _) ▸ hp.add hq
  | mul_X p i hp =>
    have hproj : Differentiable ℂ (fun z : ι → ℂ ↦ z i) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i).differentiable
    have heq : (fun z : ι → ℂ ↦ MvPolynomial.eval z (p * MvPolynomial.X i)) =
        (fun z ↦ MvPolynomial.eval z p) * (fun z ↦ z i) :=
      funext fun _ ↦ MvPolynomial.eval_mul.trans (by rw [MvPolynomial.eval_X]; rfl)
    exact heq ▸ hp.mul hproj

/-- Over any finite index type `ι`, the global holomorphic hull of `K : Set (ι → ℂ)` is contained in
`TauCeti.polynomialHull K`. -/
theorem uniformHolomorphicHull_globalHolomorphic_subset_polynomialHull {ι : Type*} [Fintype ι]
    (K : Set (ι → ℂ)) :
    uniformHolomorphicHull (globalHolomorphicFunctions (ι → ℂ) (ι → ℂ)) K ⊆
      TauCeti.polynomialHull K := by
  rw [← uniformHolomorphicHull_mvPolynomial_eq_polynomialHull]
  exact uniformHolomorphicHull_anti (by rintro _ ⟨p, rfl⟩; exact
    mvPolynomial_eval_mem_globalHolomorphicFunctions p) K

end GlobalHolomorphic

/-! ### 2. Stein complex manifolds, positive examples, and Hartogs non-Steinness -/

section SteinManifold

/-- A complex charted space `M` modelled on a complex normed space `E` is a *Stein manifold* if `M`
is Hausdorff and second countable, holomorphically convex (the global holomorphic hull of every
compact set is compact), global holomorphic functions separate points of `M`, and every point of `M`
admits global holomorphic coordinates with injective differential into some `ℂⁿ`. -/
class IsSteinManifold (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] : Prop where
  /-- A Stein manifold is Hausdorff. -/
  t2 : T2Space M
  /-- A Stein manifold has a second-countable topology. -/
  secondCountable : SecondCountableTopology M
  /-- Holomorphic convexity: the global holomorphic hull of every compact subset is compact. -/
  isCompact_uniformHolomorphicHull :
    ∀ K : Set M, IsCompact K → IsCompact (uniformHolomorphicHull (globalHolomorphicFunctions E M) K)
  /-- Global holomorphic functions separate distinct points of `M`. -/
  separatesPoints : (globalHolomorphicFunctions E M).SeparatesPoints
  /-- Local immersive coordinates by global holomorphic functions at every point `x : M`. -/
  exists_immersive_coords :
    ∀ x : M, ∃ (n : ℕ) (Φ : M → (Fin n → ℂ)),
      MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) Φ ∧
        Function.Injective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) Φ x)

/-- Characterization of `AlgebraicGeometry.IsSteinManifold` unpacking its five defining axioms. -/
theorem isSteinManifold_iff (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] :
    IsSteinManifold E M ↔
      T2Space M ∧ SecondCountableTopology M ∧
        (∀ K : Set M, IsCompact K →
          IsCompact (uniformHolomorphicHull (globalHolomorphicFunctions E M) K)) ∧
        (globalHolomorphicFunctions E M).SeparatesPoints ∧
        (∀ x : M, ∃ (n : ℕ) (Φ : M → (Fin n → ℂ)),
          MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) Φ ∧
            Function.Injective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) Φ x)) :=
  ⟨fun h ↦ ⟨h.t2, h.secondCountable, h.isCompact_uniformHolomorphicHull, h.separatesPoints,
      h.exists_immersive_coords⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

private lemma globalHolomorphicFunctions_all_continuous {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M] :
    ∀ f ∈ globalHolomorphicFunctions E M, Continuous f :=
  fun _ hf ↦ hf.continuous

private lemma mfderiv_opens_subtype_val_injective {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (U : Opens E) (x : U) :
    Function.Injective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (Subtype.val : U → E) x) := by
  have hf' : HasMFDerivAt 𝓘(ℂ, E) 𝓘(ℂ, E) (Subtype.val : U → E) x
      (((tangentSpaceCastModel 𝓘(ℂ, E) x.val).symm : E →L[ℂ] TangentSpace 𝓘(ℂ, E) x.val) ∘L
        (tangentSpaceCastModel 𝓘(ℂ, E) x : TangentSpace 𝓘(ℂ, E) x →L[ℂ] E)) := by
    refine ⟨continuous_subtypeVal.continuousAt, ?_⟩
    have hlin : ((tangentSpaceCastModel 𝓘(ℂ, E) x.val : TangentSpace 𝓘(ℂ, E) x.val →L[ℂ] E) ∘L
        (((tangentSpaceCastModel 𝓘(ℂ, E) x.val).symm : E →L[ℂ] TangentSpace 𝓘(ℂ, E) x.val) ∘L
          (tangentSpaceCastModel 𝓘(ℂ, E) x : TangentSpace 𝓘(ℂ, E) x →L[ℂ] E)) ∘L
        ((tangentSpaceCastModel 𝓘(ℂ, E) x).symm : E →L[ℂ] TangentSpace 𝓘(ℂ, E) x)) =
        ContinuousLinearMap.id ℂ E := by ext v; simp
    rw [hlin, modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ]
    have h0 : chartAt E x.val = OpenPartialHomeomorph.refl E := chartAt_self_eq
    have h1 := (Opens.chartAt_subtypeVal_symm_eventuallyEq (H := E) U (x := x)).symm
    have h2 : extChartAt 𝓘(ℂ, E) x x = chartAt E x.val x.val := by
        simp [extChartAt, Opens.chartAt_eq]
    have heq :
        writtenInExtChartAt 𝓘(ℂ, E) 𝓘(ℂ, E) x (Subtype.val : U → E) =ᶠ[𝓝 (extChartAt 𝓘(ℂ, E) x x)]
          (id : E → E) := by
      rw [h2]
      exact h1.trans (Filter.EventuallyEq.of_eq (funext fun y ↦ by rw [h0]; rfl))
    exact (hasFDerivAt_id (extChartAt 𝓘(ℂ, E) x x)).congr_of_eventuallyEq heq
  rw [hf'.mfderiv]
  exact (tangentSpaceCastModel 𝓘(ℂ, E) x.val).symm.injective.comp
    (tangentSpaceCastModel 𝓘(ℂ, E) x).injective

/-- Complex affine space `ℂⁿ` (`Fin n → ℂ`) is a Stein manifold for every `n : ℕ`. -/
theorem isSteinManifold_pi_complex (n : ℕ) : IsSteinManifold (Fin n → ℂ) (Fin n → ℂ) where
  t2 := inferInstance
  secondCountable := inferInstance
  isCompact_uniformHolomorphicHull K hK := by
    obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : Fin n → ℂ)
    have hclosed : IsClosed
        (uniformHolomorphicHull (globalHolomorphicFunctions (Fin n → ℂ) (Fin n → ℂ)) K) :=
      isClosed_uniformHolomorphicHull globalHolomorphicFunctions_all_continuous K
    refine (isCompact_closedBall (0 : Fin n → ℂ) R).of_isClosed_subset hclosed ?_
    exact (uniformHolomorphicHull_globalHolomorphic_subset_polynomialHull K).trans
      ((TauCeti.polynomialHull.monotone hKR).trans
        (TauCeti.isPolynomiallyConvex_iff.mp (TauCeti.isPolynomiallyConvex_closedBall 0 R)))
  separatesPoints x y hxy := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    exact ⟨fun z ↦ z i,
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).mdifferentiable, hi⟩
  exists_immersive_coords x :=
    ⟨n, id, mdifferentiable_id, by rw [mfderiv_id]; exact Function.injective_id⟩

/-- Every open polydisc `Metric.ball z₀ r` (`r > 0`) in `ℂⁿ` (`Fin n → ℂ`, equipped with the sup
norm and canonical `Opens.instChartedSpace` structure) is a Stein manifold. -/
theorem isSteinManifold_openBall_pi_complex (n : ℕ) (z₀ : Fin n → ℂ) {r : ℝ} (hr : 0 < r) :
    IsSteinManifold (Fin n → ℂ) (⟨Metric.ball z₀ r, Metric.isOpen_ball⟩ : Opens (Fin n → ℂ)) := by
  let B : Opens (Fin n → ℂ) := ⟨Metric.ball z₀ r, Metric.isOpen_ball⟩
  refine
    { t2 := inferInstance
      secondCountable := inferInstance
      isCompact_uniformHolomorphicHull := fun K hK ↦ ?_
      separatesPoints := fun x y hxy ↦ ?_
      exists_immersive_coords := fun x ↦ ?_ }
  · rcases K.eq_empty_or_nonempty with rfl | hKne
    · have hemp : uniformHolomorphicHull (globalHolomorphicFunctions (Fin n → ℂ) B) ∅ = ∅ :=
        uniformHolomorphicHull_empty_eq_empty
          ⟨fun _ ↦ (r : ℂ), mdifferentiable_const, r, hr, fun _ ↦ by
            rw [Complex.norm_real, Real.norm_of_nonneg hr.le]⟩
      rw [hemp]
      exact isCompact_empty
    · have hcont : Continuous (fun u : B ↦ dist u.val z₀) :=
        continuous_subtypeVal.dist continuous_const
      obtain ⟨u₀, _, hu₀max⟩ := hK.exists_isMaxOn hKne hcont.continuousOn
      let ρ : ℝ := dist u₀.val z₀
      have hρ_lt : ρ < r := Metric.mem_ball.mp u₀.property
      let Cset : Set B := Subtype.val ⁻¹' Metric.closedBall z₀ ρ
      have hC_im : Subtype.val '' Cset = Metric.closedBall z₀ ρ := by
        ext z
        simp only [Cset, mem_image, mem_preimage]
        exact ⟨by rintro ⟨_, hu, rfl⟩; exact hu,
          fun hz ↦ ⟨⟨z, Metric.closedBall_subset_ball hρ_lt hz⟩, hz, rfl⟩⟩
      have hC_compact : IsCompact Cset := by
        rw [B.isOpenEmbedding'.isInducing.isCompact_iff, hC_im]
        exact isCompact_closedBall z₀ ρ
      have hclosed :
          IsClosed (uniformHolomorphicHull (globalHolomorphicFunctions (Fin n → ℂ) B) K) :=
        isClosed_uniformHolomorphicHull globalHolomorphicFunctions_all_continuous K
      refine hC_compact.of_isClosed_subset hclosed fun u hu ↦ ?_
      change u.val ∈ Metric.closedBall z₀ ρ
      rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg dist_nonneg]
      intro i
      let fi : B → ℂ := fun w ↦ w.val i - z₀ i
      have hfi : fi ∈ globalHolomorphicFunctions (Fin n → ℂ) B := by
        have hproj : MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) (fun z : Fin n → ℂ ↦ z i - z₀ i) :=
          (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).differentiable).sub_const
            (z₀ i)).mdifferentiable
        exact hproj.comp (mdifferentiable_opens_subtype_val B)
      exact hu fi hfi ρ fun y hy ↦
        (norm_le_pi_norm (y.val - z₀) i).trans ((dist_eq_norm y.val z₀).symm.trans_le (hu₀max hy))
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp (Subtype.coe_ne_coe.mpr hxy)
    exact ⟨fun w ↦ w.val i,
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).mdifferentiable).comp
        (mdifferentiable_opens_subtype_val B), hi⟩
  · exact ⟨n, Subtype.val, mdifferentiable_opens_subtype_val B,
      mfderiv_opens_subtype_val_injective B x⟩

/-- No nontrivial compact preconnected boundaryless complex manifold is Stein: every global
holomorphic function is constant by the maximum modulus principle, violating point separation. -/
theorem not_isSteinManifold_of_compactSpace {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
    [CompactSpace M] [PreconnectedSpace M] [Nontrivial M] : ¬ IsSteinManifold E M := by
  intro hStein
  obtain ⟨x, y, hxy⟩ := exists_pair_ne M
  obtain ⟨f, hf, hfxy⟩ := hStein.separatesPoints hxy
  obtain ⟨c, rfl⟩ := hf.exists_eq_const_of_compactSpace
  exact hfxy rfl

/-- The punctured complex plane `ℂ² \ {0}` viewed as an open submanifold of `Fin 2 → ℂ`. -/
def puncturedComplexPlane2 : Opens (Fin 2 → ℂ) := ⟨{0}ᶜ, isClosed_singleton.isOpen_compl⟩

/-- Definitional unfolding of `AlgebraicGeometry.puncturedComplexPlane2`. -/
theorem puncturedComplexPlane2_def :
    puncturedComplexPlane2 = ⟨{0}ᶜ, isClosed_singleton.isOpen_compl⟩ := rfl

/-- Membership characterization of `AlgebraicGeometry.puncturedComplexPlane2`. -/
@[simp, grind =]
theorem mem_puncturedComplexPlane2_iff {z : Fin 2 → ℂ} : z ∈ puncturedComplexPlane2 ↔ z ≠ 0 :=
  mem_compl_singleton_iff

/-- `ℂ² \ {0}` has at least two distinct points. -/
instance instNontrivialPuncturedComplexPlane2 : Nontrivial puncturedComplexPlane2 := by
  refine ⟨⟨![1, 0], ?_⟩, ⟨![2, 0], ?_⟩, ?_⟩
  · intro h0; have hval := congr_fun h0 0; norm_num at hval
  · intro h0; have hval := congr_fun h0 0; norm_num at hval
  · intro heq; have hval := congr_fun (congrArg Subtype.val heq) 0; norm_num at hval

/-- **Hartogs / Kontinuitätssatz non-Steinness of `ℂ² \ {0}`**: the punctured complex plane
`puncturedComplexPlane2` is not a Stein manifold because the global holomorphic hull of the compact
unit sphere `{u | ‖u.1‖ = 1}` contains `![t, 0]` for all `t ∈ (0, 1]` and hence is not compact in
`ℂ² \ {0}`. -/
theorem not_isSteinManifold_puncturedComplexPlane2 :
    ¬ IsSteinManifold (Fin 2 → ℂ) puncturedComplexPlane2 := by
  intro hStein
  let K : Set puncturedComplexPlane2 := {u | ‖u.val‖ = 1}
  have hK_im : Subtype.val '' K = Metric.sphere (0 : Fin 2 → ℂ) 1 := by
    ext z
    simp only [K, mem_image, Metric.mem_sphere, dist_zero_right]
    refine ⟨by rintro ⟨_, hu, rfl⟩; exact hu, fun hz ↦ ?_⟩
    have hne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; norm_num at hz
    exact ⟨⟨z, hne⟩, hz, rfl⟩
  have hK : IsCompact K := by
    rw [puncturedComplexPlane2.isOpenEmbedding'.isInducing.isCompact_iff, hK_im]
    exact isCompact_sphere 0 1
  let H := uniformHolomorphicHull (globalHolomorphicFunctions (Fin 2 → ℂ) puncturedComplexPlane2) K
  have hH : IsCompact H := hStein.isCompact_uniformHolomorphicHull K hK
  have hpt_mem : ∀ (t : ℝ), 0 < t → ∀ (w : ℂ), ![(t : ℂ), w] ∈ puncturedComplexPlane2 := by
    intro t ht0 w h0
    have hval : (![(t : ℂ), w] : Fin 2 → ℂ) 0 = 0 := congr_fun h0 0
    simp only [Matrix.cons_val_zero, Complex.ofReal_eq_zero] at hval
    linarith
  have hslice : ∀ (t : ℝ) (ht0 : 0 < t), t ≤ 1 →
      (⟨![(t : ℂ), 0], hpt_mem t ht0 0⟩ : puncturedComplexPlane2) ∈ H := by
    intro t ht0 ht1 f hf M hM
    let γ : ℂ → puncturedComplexPlane2 := fun w ↦ ⟨![(t : ℂ), w], hpt_mem t ht0 w⟩
    have hγ_smooth : ContMDiff 𝓘(ℂ) 𝓘(ℂ, Fin 2 → ℂ) ∞ γ := by
      have hγ_val : Differentiable ℂ (Subtype.val ∘ γ) := by
        rw [differentiable_pi]
        intro i; fin_cases i
        · exact differentiable_const (t : ℂ)
        · exact differentiable_id
      exact (ContMDiff.subtypeVal_comp_iff puncturedComplexPlane2 γ).mp
        ((TauCeti.contMDiff_iff_mdifferentiable (by simp)).mpr hγ_val.mdifferentiable)
    have hfg : Differentiable ℂ (f ∘ γ) :=
      (hf.comp (hγ_smooth.mdifferentiable (by simp))).differentiable
    refine Complex.norm_le_of_forall_mem_frontier_norm_le
      (U := Metric.ball (0 : ℂ) 1) Metric.isBounded_ball hfg.diffContOnCl (fun w hw ↦ ?_)
      (subset_closure (Metric.mem_ball_self zero_lt_one))
    rw [frontier_ball (0 : ℂ) one_ne_zero, Metric.mem_sphere, dist_zero_right] at hw
    refine hM (γ w) (le_antisymm ?_ ?_)
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i; fin_cases i
      · simpa [γ, Complex.norm_real, Real.norm_of_nonneg ht0.le] using ht1
      · simpa [γ] using hw.le
    · calc
        (1 : ℝ) = ‖(![(t : ℂ), w] : Fin 2 → ℂ) 1‖ := by simpa using hw.symm
        _ ≤ ‖(![(t : ℂ), w] : Fin 2 → ℂ)‖ := norm_le_pi_norm (![(t : ℂ), w] : Fin 2 → ℂ) 1
  have hclosed : IsClosed (Subtype.val '' H) := (hH.image continuous_subtypeVal).isClosed
  let seq : ℕ → Fin 2 → ℂ := fun k ↦ ![((1 / (k + 1 : ℝ) : ℝ) : ℂ), 0]
  have hmem : ∀ k : ℕ, seq k ∈ Subtype.val '' H := fun k ↦
    ⟨_, hslice (1 / (k + 1 : ℝ)) (by positivity)
      (div_le_one_of_le₀ (by linarith) (by positivity)), rfl⟩
  have htend : Tendsto seq atTop (𝓝 (0 : Fin 2 → ℂ)) := by
    rw [tendsto_pi_nhds]
    intro i; fin_cases i
    · change Tendsto (fun k : ℕ ↦ (((1 / (k + 1 : ℝ) : ℝ) : ℂ))) atTop (𝓝 (0 : ℂ))
      exact (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    · exact tendsto_const_nhds
  rcases hclosed.mem_of_tendsto htend (Eventually.of_forall hmem) with ⟨u, -, hu0⟩
  exact u.property hu0

end SteinManifold

end AlgebraicGeometry

/-! ### 3. Filtered colimit germ section rings along subsets -/

namespace TopCat.Presheaf

section SubsetSectionRing

universe u

variable {X : TopCat.{u}}

/-- The poset of open neighborhoods `U : Opens X` containing a subset `K : Set X`. Its opposite
category `(SubsetOpenNhds K)ᵒᵖ` is filtered and indexes the germ section ring along `K`. -/
def SubsetOpenNhds (K : Set X) : Type u := {U : Opens X // K ⊆ (U : Set X)}

namespace SubsetOpenNhds

variable {K : Set X}

/-- The underlying open set of an open neighborhood of `K`. -/
def opens (U : SubsetOpenNhds K) : Opens X := U.val

/-- Definitional unfolding of `TopCat.Presheaf.SubsetOpenNhds.opens`. -/
theorem opens_def (U : SubsetOpenNhds K) : U.opens = U.val := rfl

/-- Inclusion `K ⊆ U.opens` for `U : SubsetOpenNhds K`. -/
theorem subset_opens (U : SubsetOpenNhds K) : K ⊆ (U.opens : Set X) := U.property

/-- Construct an element of `SubsetOpenNhds K` from `U : Opens X` and `hKU : K ⊆ U`. -/
def mk (U : Opens X) (hKU : K ⊆ (U : Set X)) : SubsetOpenNhds K := ⟨U, hKU⟩

/-- Definitional unfolding of `TopCat.Presheaf.SubsetOpenNhds.mk`. -/
theorem mk_def (U : Opens X) (hKU : K ⊆ (U : Set X)) : mk U hKU = ⟨U, hKU⟩ := rfl

/-- The underlying open set of `SubsetOpenNhds.mk U h` is `U`. -/
@[simp, grind =] theorem opens_mk (U : Opens X) (h : K ⊆ (U : Set X)) : (mk U h).opens = U := rfl

/-- Partial order on `SubsetOpenNhds K` induced by inclusion of open subsets. -/
instance instPartialOrder : PartialOrder (SubsetOpenNhds K) :=
  PartialOrder.lift opens fun _ _ ↦ Subtype.ext

/-- Order comparison in `SubsetOpenNhds K` reduces to comparison of underlying open sets. -/
@[simp, grind =] theorem le_iff {U V : SubsetOpenNhds K} : U ≤ V ↔ U.opens ≤ V.opens := Iff.rfl

/-- Lattice structure on `SubsetOpenNhds K` given by intersection and union of open subsets. -/
instance instLattice : Lattice (SubsetOpenNhds K) where
  inf U V := mk (U.opens ⊓ V.opens) (Set.subset_inter U.subset_opens V.subset_opens)
  le_inf _ _ _ := Set.subset_inter
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  sup U V := mk (U.opens ⊔ V.opens) (fun _ hx ↦ Or.inl (U.subset_opens hx))
  sup_le _ _ _ := Set.union_subset
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right

/-- Top element `⊤ : Opens X` in `SubsetOpenNhds K`. -/
instance instOrderTop : OrderTop (SubsetOpenNhds K) where
  top := mk ⊤ (Set.subset_univ K)
  le_top _ := Set.subset_univ _

/-- `SubsetOpenNhds K` is inhabited by `⊤`. -/
instance instInhabited : Inhabited (SubsetOpenNhds K) := ⟨⊤⟩

/-- The opposite category `(SubsetOpenNhds K)ᵒᵖ` is nonempty. -/
instance instNonemptyOp : Nonempty (SubsetOpenNhds K)ᵒᵖ := ⟨op ⊤⟩

/-- The opposite category `(SubsetOpenNhds K)ᵒᵖ` is filtered via finite intersections of open
neighborhoods of `K`. -/
instance instIsFilteredOp : IsFiltered (SubsetOpenNhds K)ᵒᵖ where
  cocone_objs U V :=
    ⟨op (unop U ⊓ unop V), (homOfLE inf_le_left).op, (homOfLE inf_le_right).op, True.intro⟩
  cocone_maps _ V _ _ := ⟨V, 𝟙 V, Subsingleton.elim _ _⟩
  nonempty := inferInstance

/-- The order-preserving inclusion functor `SubsetOpenNhds K ⥤ Opens X`. -/
def inclusion (K : Set X) : SubsetOpenNhds K ⥤ Opens X where
  obj U := U.opens
  map f := homOfLE f.le

/-- Definitional unfolding of `TopCat.Presheaf.SubsetOpenNhds.inclusion`. -/
theorem inclusion_def (K : Set X) :
    inclusion K = { obj := fun U ↦ U.opens, map := fun f ↦ homOfLE f.le } := rfl

/-- On objects, `SubsetOpenNhds.inclusion K` sends `U` to `U.opens`. -/
@[simp, grind =] theorem inclusion_obj (U : SubsetOpenNhds K) : (inclusion K).obj U = U.opens := rfl

/-- On morphisms, `SubsetOpenNhds.inclusion K` sends `f : U ⟶ V` to `homOfLE f.le`. -/
@[simp, grind =] theorem inclusion_map {U V : SubsetOpenNhds K} (f : U ⟶ V) :
    (inclusion K).map f = homOfLE f.le := rfl

end SubsetOpenNhds

/-- The ring of germs of sections of a presheaf of commutative rings `F` along a subset `K : Set X`,
defined as the filtered colimit $\varinjlim_{U \supseteq K} F(U)$ over `(SubsetOpenNhds K)ᵒᵖ`. -/
noncomputable def subsetSectionRing (F : X.Presheaf CommRingCat.{u}) (K : Set X) :
    CommRingCat.{u} := colimit ((SubsetOpenNhds.inclusion K).op ⋙ F)

/-- Definitional unfolding of `TopCat.Presheaf.subsetSectionRing`. -/
theorem subsetSectionRing_def (F : X.Presheaf CommRingCat.{u}) (K : Set X) :
    F.subsetSectionRing K = colimit ((SubsetOpenNhds.inclusion K).op ⋙ F) := rfl

/-- The canonical germ homomorphism from sections over an open neighborhood `U ⊇ K` to
`F.subsetSectionRing K`. -/
noncomputable def subsetSectionGerm (F : X.Presheaf CommRingCat.{u}) (K : Set X)
    (U : Opens X) (hKU : K ⊆ (U : Set X)) :
    F.obj (op U) ⟶ F.subsetSectionRing K :=
  colimit.ι ((SubsetOpenNhds.inclusion K).op ⋙ F) (op (SubsetOpenNhds.mk U hKU))

/-- Definitional unfolding of `TopCat.Presheaf.subsetSectionGerm`. -/
theorem subsetSectionGerm_def (F : X.Presheaf CommRingCat.{u}) (K : Set X)
    (U : Opens X) (hKU : K ⊆ (U : Set X)) :
    F.subsetSectionGerm K U hKU =
      colimit.ι ((SubsetOpenNhds.inclusion K).op ⋙ F) (op (SubsetOpenNhds.mk U hKU)) := rfl

/-- Compatibility of `subsetSectionGerm` with restriction along `i : V ⟶ U` (`K ⊆ V ⊆ U`). -/
@[reassoc (attr := simp)]
theorem subsetSectionGerm_res (F : X.Presheaf CommRingCat.{u}) (K : Set X)
    {U V : Opens X} (i : V ⟶ U) (hKV : K ⊆ (V : Set X)) :
    F.map i.op ≫ F.subsetSectionGerm K V hKV = F.subsetSectionGerm K U (hKV.trans i.le) :=
  colimit.w ((SubsetOpenNhds.inclusion K).op ⋙ F)
    (homOfLE i.le : SubsetOpenNhds.mk V hKV ⟶ SubsetOpenNhds.mk U (hKV.trans i.le)).op

/-- Elementwise compatibility of `subsetSectionGerm` with restriction along `i : V ⟶ U`. -/
@[simp]
theorem subsetSectionGerm_res_apply (F : X.Presheaf CommRingCat.{u}) (K : Set X)
    {U V : Opens X} (i : V ⟶ U) (hKV : K ⊆ (V : Set X)) (s : F.obj (op U)) :
    F.subsetSectionGerm K V hKV (F.map i.op s) = F.subsetSectionGerm K U (hKV.trans i.le) s := by
  rw [← ConcreteCategory.comp_apply, subsetSectionGerm_res]

/-- Morphisms out of `F.subsetSectionRing K` are uniquely determined by their compositions with
`subsetSectionGerm` on all open neighborhoods of `K`. -/
@[ext]
theorem subsetSectionRing_hom_ext (F : X.Presheaf CommRingCat.{u}) {K : Set X}
    {R : CommRingCat.{u}} {f₁ f₂ : F.subsetSectionRing K ⟶ R}
    (h : ∀ (U : Opens X) (hKU : K ⊆ (U : Set X)),
      F.subsetSectionGerm K U hKU ≫ f₁ = F.subsetSectionGerm K U hKU ≫ f₂) :
    f₁ = f₂ :=
  colimit.hom_ext fun U ↦ by induction U with | op U => exact h U.opens U.subset_opens

/-- Every element of the filtered colimit `F.subsetSectionRing K` is represented by a section over
some open neighborhood `U` of `K`. -/
theorem exists_subsetSectionGerm_eq (F : X.Presheaf CommRingCat.{u}) (K : Set X)
    (g : F.subsetSectionRing K) :
    ∃ (U : Opens X) (hKU : K ⊆ (U : Set X)) (s : F.obj (op U)),
      F.subsetSectionGerm K U hKU s = g := by
  obtain ⟨j, s, hs⟩ := Types.jointly_surjective.{u, u} _
    (isColimitOfPreserves (forget CommRingCat.{u})
      (colimit.isColimit ((SubsetOpenNhds.inclusion K).op ⋙ F))) g
  induction j with | op U => exact ⟨U.opens, U.subset_opens, s, hs⟩

/-- Contravariant restriction homomorphism `F.subsetSectionRing K₂ ⟶ F.subsetSectionRing K₁`
induced by an inclusion of subsets `K₁ ⊆ K₂`. -/
noncomputable def subsetSectionMap (F : X.Presheaf CommRingCat.{u}) {K₁ K₂ : Set X}
    (hK₁₂ : K₁ ⊆ K₂) : F.subsetSectionRing K₂ ⟶ F.subsetSectionRing K₁ :=
  colimit.desc ((SubsetOpenNhds.inclusion K₂).op ⋙ F)
    { pt := F.subsetSectionRing K₁
      ι :=
        { app := fun U ↦ F.subsetSectionGerm K₁ (unop U).opens (hK₁₂.trans (unop U).subset_opens)
          naturality := fun U V i ↦ by
            change F.map (homOfLE i.unop.le).op ≫
                F.subsetSectionGerm K₁ (unop V).opens (hK₁₂.trans (unop V).subset_opens) =
              F.subsetSectionGerm K₁ (unop U).opens (hK₁₂.trans (unop U).subset_opens) ≫ 𝟙 _
            rw [Category.comp_id]
            exact F.subsetSectionGerm_res K₁ (homOfLE i.unop.le)
              (hK₁₂.trans (unop V).subset_opens) } }

/-- Definitional characterization of `subsetSectionMap` on section germs. -/
@[reassoc (attr := simp)]
theorem subsetSectionGerm_subsetSectionMap (F : X.Presheaf CommRingCat.{u}) {K₁ K₂ : Set X}
    (hK₁₂ : K₁ ⊆ K₂) (U : Opens X) (hK₂U : K₂ ⊆ (U : Set X)) :
    F.subsetSectionGerm K₂ U hK₂U ≫ F.subsetSectionMap hK₁₂ =
      F.subsetSectionGerm K₁ U (hK₁₂.trans hK₂U) :=
  colimit.ι_desc (F := (SubsetOpenNhds.inclusion K₂).op ⋙ F) _ (op (SubsetOpenNhds.mk U hK₂U))

/-- Elementwise action of `subsetSectionMap hK₁₂` on a section germ over `U ⊇ K₂`. -/
@[simp]
theorem subsetSectionGerm_subsetSectionMap_apply (F : X.Presheaf CommRingCat.{u}) {K₁ K₂ : Set X}
    (hK₁₂ : K₁ ⊆ K₂) (U : Opens X) (hK₂U : K₂ ⊆ (U : Set X)) (s : F.obj (op U)) :
    F.subsetSectionMap hK₁₂ (F.subsetSectionGerm K₂ U hK₂U s) =
      F.subsetSectionGerm K₁ U (hK₁₂.trans hK₂U) s := by
  rw [← ConcreteCategory.comp_apply, subsetSectionGerm_subsetSectionMap]

/-- The subset restriction morphism along the reflexive inclusion `K ⊆ K` is the identity. -/
@[simp]
theorem subsetSectionMap_refl (F : X.Presheaf CommRingCat.{u}) (K : Set X) :
    F.subsetSectionMap (Set.Subset.rfl : K ⊆ K) = 𝟙 (F.subsetSectionRing K) := by
  apply F.subsetSectionRing_hom_ext; intro U hKU
  rw [subsetSectionGerm_subsetSectionMap, Category.comp_id]

/-- Contravariant functoriality of `subsetSectionMap` under composition of subset inclusions. -/
@[reassoc (attr := simp)]
theorem subsetSectionMap_comp (F : X.Presheaf CommRingCat.{u}) {K₁ K₂ K₃ : Set X}
    (h₁₂ : K₁ ⊆ K₂) (h₂₃ : K₂ ⊆ K₃) :
    F.subsetSectionMap h₂₃ ≫ F.subsetSectionMap h₁₂ = F.subsetSectionMap (h₁₂.trans h₂₃) := by
  apply F.subsetSectionRing_hom_ext; intro U hK₃U
  rw [← Category.assoc, subsetSectionGerm_subsetSectionMap, subsetSectionGerm_subsetSectionMap,
    subsetSectionGerm_subsetSectionMap]

/-- Forward homomorphism `F.subsetSectionRing {x} ⟶ F.stalk x` sending a germ near `{x}` to its
stalk germ at `x`. -/
noncomputable def subsetSectionRingSingletonHom (F : X.Presheaf CommRingCat.{u}) (x : X) :
    F.subsetSectionRing {x} ⟶ F.stalk x :=
  colimit.desc ((SubsetOpenNhds.inclusion {x}).op ⋙ F)
    { pt := F.stalk x
      ι :=
        { app := fun U ↦ F.germ (unop U).opens x (Set.singleton_subset_iff.mp (unop U).subset_opens)
          naturality := fun U V i ↦ by
            change F.map (homOfLE i.unop.le).op ≫
                F.germ (unop V).opens x (Set.singleton_subset_iff.mp (unop V).subset_opens) =
              F.germ (unop U).opens x (Set.singleton_subset_iff.mp (unop U).subset_opens) ≫ 𝟙 _
            rw [Category.comp_id]
            exact F.germ_res (homOfLE i.unop.le) x
              (Set.singleton_subset_iff.mp (unop V).subset_opens) } }

/-- Inverse homomorphism `F.stalk x ⟶ F.subsetSectionRing {x}` sending a stalk germ at `x` to the
corresponding germ near `{x}`. -/
noncomputable def subsetSectionRingSingletonInv (F : X.Presheaf CommRingCat.{u}) (x : X) :
    F.stalk x ⟶ F.subsetSectionRing {x} :=
  colimit.desc ((OpenNhds.inclusion x).op ⋙ F)
    { pt := F.subsetSectionRing {x}
      ι :=
        { app := fun U ↦
            F.subsetSectionGerm {x} ((OpenNhds.inclusion x).obj (unop U))
              (Set.singleton_subset_iff.mpr (unop U).property)
          naturality := fun U V i ↦ by
            change F.map ((OpenNhds.inclusion x).map i.unop).op ≫
                F.subsetSectionGerm {x} ((OpenNhds.inclusion x).obj (unop V))
                  (Set.singleton_subset_iff.mpr (unop V).property) =
              F.subsetSectionGerm {x} ((OpenNhds.inclusion x).obj (unop U))
                (Set.singleton_subset_iff.mpr (unop U).property) ≫ 𝟙 _
            rw [Category.comp_id]
            exact F.subsetSectionGerm_res {x} ((OpenNhds.inclusion x).map i.unop)
              (Set.singleton_subset_iff.mpr (unop V).property) } }

@[reassoc]
private lemma subsetSectionGerm_subsetSectionRingSingletonHom
    (F : X.Presheaf CommRingCat.{u}) (x : X) (U : Opens X) (hU : {x} ⊆ (U : Set X)) :
    F.subsetSectionGerm {x} U hU ≫ F.subsetSectionRingSingletonHom x =
      F.germ U x (Set.singleton_subset_iff.mp hU) :=
  colimit.ι_desc (F := (SubsetOpenNhds.inclusion {x}).op ⋙ F) _ (op (SubsetOpenNhds.mk U hU))

@[reassoc]
private lemma germ_subsetSectionRingSingletonInv
    (F : X.Presheaf CommRingCat.{u}) (x : X) (U : Opens X) (hxU : x ∈ U) :
    F.germ U x hxU ≫ F.subsetSectionRingSingletonInv x =
      F.subsetSectionGerm {x} U (Set.singleton_subset_iff.mpr hxU) :=
  colimit.ι_desc (F := (OpenNhds.inclusion x).op ⋙ F) _ (op (⟨U, hxU⟩ : OpenNhds x))

/-- Canonical isomorphism identifying the germ section ring along a singleton `{x}` with the stalk
`F.stalk x`. -/
noncomputable def subsetSectionRingSingletonIso (F : X.Presheaf CommRingCat.{u}) (x : X) :
    F.subsetSectionRing {x} ≅ F.stalk x where
  hom := F.subsetSectionRingSingletonHom x
  inv := F.subsetSectionRingSingletonInv x
  hom_inv_id := by
    apply F.subsetSectionRing_hom_ext; intro U hU
    rw [Category.comp_id, subsetSectionGerm_subsetSectionRingSingletonHom_assoc,
      germ_subsetSectionRingSingletonInv]
  inv_hom_id := by
    apply F.stalk_hom_ext; intro U hxU
    rw [Category.comp_id, germ_subsetSectionRingSingletonInv_assoc,
      subsetSectionGerm_subsetSectionRingSingletonHom]

/-- `subsetSectionRingSingletonIso` intertwines `subsetSectionGerm {x}` with `germ`. -/
@[reassoc (attr := simp)]
theorem subsetSectionGerm_subsetSectionRingSingletonIso_hom
    (F : X.Presheaf CommRingCat.{u}) (x : X) (U : Opens X) (hU : {x} ⊆ (U : Set X)) :
    F.subsetSectionGerm {x} U hU ≫ (F.subsetSectionRingSingletonIso x).hom =
      F.germ U x (Set.singleton_subset_iff.mp hU) :=
  F.subsetSectionGerm_subsetSectionRingSingletonHom x U hU

/-- Elementwise action of `(F.subsetSectionRingSingletonIso x).hom` on a germ near `{x}`. -/
@[simp]
theorem subsetSectionRingSingletonIso_hom_apply
    (F : X.Presheaf CommRingCat.{u}) (x : X) (U : Opens X) (hU : {x} ⊆ (U : Set X))
    (s : F.obj (op U)) :
    (F.subsetSectionRingSingletonIso x).hom (F.subsetSectionGerm {x} U hU s) =
      F.germ U x (Set.singleton_subset_iff.mp hU) s := by
  rw [← ConcreteCategory.comp_apply, subsetSectionGerm_subsetSectionRingSingletonIso_hom]

/-- The inverse of `subsetSectionRingSingletonIso` intertwines `germ` with
`subsetSectionGerm {x}`. -/
@[reassoc (attr := simp)]
theorem germ_subsetSectionRingSingletonIso_inv
    (F : X.Presheaf CommRingCat.{u}) (x : X) (U : Opens X) (hxU : x ∈ U) :
    F.germ U x hxU ≫ (F.subsetSectionRingSingletonIso x).inv =
      F.subsetSectionGerm {x} U (Set.singleton_subset_iff.mpr hxU) :=
  F.germ_subsetSectionRingSingletonInv x U hxU

/-- Elementwise action of `(F.subsetSectionRingSingletonIso x).inv` on a stalk germ at `x`. -/
@[simp]
theorem subsetSectionRingSingletonIso_inv_apply
    (F : X.Presheaf CommRingCat.{u}) (x : X) (U : Opens X) (hxU : x ∈ U) (s : F.obj (op U)) :
    (F.subsetSectionRingSingletonIso x).inv (F.germ U x hxU s) =
      F.subsetSectionGerm {x} U (Set.singleton_subset_iff.mpr hxU) s := by
  rw [← ConcreteCategory.comp_apply, germ_subsetSectionRingSingletonIso_inv]

/-- Forward homomorphism from the subset section ring of an open-subspace restriction
`W.isOpenEmbedding.isOpenMap.functor.op ⋙ F` along `K : Set W` to the ambient subset section ring
along `Subtype.val '' K`. -/
noncomputable def subsetSectionRingRestrictHom (F : X.Presheaf CommRingCat.{u})
    (W : Opens X) (K : Set W) :
    subsetSectionRing (X := (Opens.toTopCat X).obj W)
      (W.isOpenEmbedding.isOpenMap.functor.op ⋙ F) K ⟶
      F.subsetSectionRing (Subtype.val '' K) :=
  let FW : ((Opens.toTopCat X).obj W).Presheaf CommRingCat.{u} :=
    W.isOpenEmbedding.isOpenMap.functor.op ⋙ F
  let KW : Set ((Opens.toTopCat X).obj W) := K
  colimit.desc ((SubsetOpenNhds.inclusion KW).op ⋙ FW)
    { pt := F.subsetSectionRing (Subtype.val '' K)
      ι :=
        { app := fun U ↦ F.subsetSectionGerm (Subtype.val '' K)
            (W.isOpenEmbedding.isOpenMap.functor.obj (unop U).opens)
            (Set.image_mono (unop U).subset_opens)
          naturality := fun U V i ↦ by
            change F.map (W.isOpenEmbedding.isOpenMap.functor.map (homOfLE i.unop.le)).op ≫
                F.subsetSectionGerm (Subtype.val '' K)
                  (W.isOpenEmbedding.isOpenMap.functor.obj (unop V).opens)
                  (Set.image_mono (unop V).subset_opens) =
              F.subsetSectionGerm (Subtype.val '' K)
                (W.isOpenEmbedding.isOpenMap.functor.obj (unop U).opens)
                (Set.image_mono (unop U).subset_opens) ≫ 𝟙 _
            rw [Category.comp_id]
            exact F.subsetSectionGerm_res (Subtype.val '' K)
              (W.isOpenEmbedding.isOpenMap.functor.map (homOfLE i.unop.le))
              (Set.image_mono (unop V).subset_opens) } }

/-- Inverse homomorphism from the ambient subset section ring along `Subtype.val '' K` to the subset
section ring of the open-subspace restriction `W.isOpenEmbedding.isOpenMap.functor.op ⋙ F` along
`K : Set W`. -/
noncomputable def subsetSectionRingRestrictInv (F : X.Presheaf CommRingCat.{u})
    (W : Opens X) (K : Set W) :
    F.subsetSectionRing (Subtype.val '' K) ⟶
      subsetSectionRing (X := (Opens.toTopCat X).obj W)
        (W.isOpenEmbedding.isOpenMap.functor.op ⋙ F) K :=
  let FW : ((Opens.toTopCat X).obj W).Presheaf CommRingCat.{u} :=
    W.isOpenEmbedding.isOpenMap.functor.op ⋙ F
  let KW : Set ((Opens.toTopCat X).obj W) := K
  colimit.desc ((SubsetOpenNhds.inclusion (Subtype.val '' K)).op ⋙ F)
    { pt := FW.subsetSectionRing KW
      ι :=
        { app := fun V ↦
            let V_W : Opens ((Opens.toTopCat X).obj W) :=
              (Opens.map W.inclusion').obj (unop V).opens
            have hKV : KW ⊆ (V_W : Set ((Opens.toTopCat X).obj W)) :=
              Set.image_subset_iff.mp (unop V).subset_opens
            have hle : W.isOpenEmbedding.isOpenMap.functor.obj V_W ≤ (unop V).opens :=
              (W.isOpenEmbedding.isOpenMap.adjunction.counit.app (unop V).opens).le
            F.map (homOfLE hle).op ≫ FW.subsetSectionGerm KW V_W hKV
          naturality := fun V₁ V₂ j ↦ by
            let V₁_W : Opens ((Opens.toTopCat X).obj W) :=
              (Opens.map W.inclusion').obj (unop V₁).opens
            let V₂_W : Opens ((Opens.toTopCat X).obj W) :=
              (Opens.map W.inclusion').obj (unop V₂).opens
            have hKV₁ : KW ⊆ (V₁_W : Set ((Opens.toTopCat X).obj W)) :=
              Set.image_subset_iff.mp (unop V₁).subset_opens
            have hKV₂ : KW ⊆ (V₂_W : Set ((Opens.toTopCat X).obj W)) :=
              Set.image_subset_iff.mp (unop V₂).subset_opens
            have hle₁ : W.isOpenEmbedding.isOpenMap.functor.obj V₁_W ≤ (unop V₁).opens :=
              (W.isOpenEmbedding.isOpenMap.adjunction.counit.app (unop V₁).opens).le
            have hle₂ : W.isOpenEmbedding.isOpenMap.functor.obj V₂_W ≤ (unop V₂).opens :=
              (W.isOpenEmbedding.isOpenMap.adjunction.counit.app (unop V₂).opens).le
            change F.map (homOfLE j.unop.le).op ≫
                (F.map (homOfLE hle₂).op ≫ FW.subsetSectionGerm KW V₂_W hKV₂) =
              (F.map (homOfLE hle₁).op ≫ FW.subsetSectionGerm KW V₁_W hKV₁) ≫ 𝟙 _
            rw [Category.comp_id]
            have hjW : V₂_W ≤ V₁_W := ((Opens.map W.inclusion').map (homOfLE j.unop.le)).le
            have hres : F.map (W.isOpenEmbedding.isOpenMap.functor.map (homOfLE hjW)).op ≫
                FW.subsetSectionGerm KW V₂_W hKV₂ = FW.subsetSectionGerm KW V₁_W hKV₁ :=
              FW.subsetSectionGerm_res KW (homOfLE hjW) hKV₂
            have hmapeq : F.map (homOfLE j.unop.le).op ≫ F.map (homOfLE hle₂).op =
                F.map (homOfLE hle₁).op ≫
                  F.map (W.isOpenEmbedding.isOpenMap.functor.map (homOfLE hjW)).op := by
              rw [← F.map_comp, ← F.map_comp]
              exact congrArg F.map (Subsingleton.elim _ _)
            rw [← Category.assoc, hmapeq, Category.assoc, hres] } }

private lemma subsetSectionGerm_subsetSectionRingRestrictHom
    (F : X.Presheaf CommRingCat.{u}) (W : Opens X) (K : Set W)
    (U : Opens ((Opens.toTopCat X).obj W)) (hKU : K ⊆ (U : Set ((Opens.toTopCat X).obj W))) :
    CategoryStruct.comp
        (subsetSectionGerm (X := (Opens.toTopCat X).obj W)
          (W.isOpenEmbedding.isOpenMap.functor.op ⋙ F) K U hKU)
        (F.subsetSectionRingRestrictHom W K) =
      F.subsetSectionGerm (Subtype.val '' K)
        (W.isOpenEmbedding.isOpenMap.functor.obj U) (Set.image_mono hKU) :=
  let FW : ((Opens.toTopCat X).obj W).Presheaf CommRingCat.{u} :=
    W.isOpenEmbedding.isOpenMap.functor.op ⋙ F
  let KW : Set ((Opens.toTopCat X).obj W) := K
  colimit.ι_desc (F := (SubsetOpenNhds.inclusion KW).op ⋙ FW) _
    (op (SubsetOpenNhds.mk (X := (Opens.toTopCat X).obj W) U hKU))

private lemma subsetSectionGerm_subsetSectionRingRestrictInv
    (F : X.Presheaf CommRingCat.{u}) (W : Opens X) (K : Set W)
    (V : Opens X) (hKV : Subtype.val '' K ⊆ (V : Set X)) :
    F.subsetSectionGerm (Subtype.val '' K) V hKV ≫ F.subsetSectionRingRestrictInv W K =
      CategoryStruct.comp
        (F.map (homOfLE (W.isOpenEmbedding.isOpenMap.adjunction.counit.app V).le).op)
        (subsetSectionGerm (X := (Opens.toTopCat X).obj W)
          (W.isOpenEmbedding.isOpenMap.functor.op ⋙ F) K
          ((Opens.map W.inclusion').obj V) (Set.image_subset_iff.mp hKV)) :=
  colimit.ι_desc (F := (SubsetOpenNhds.inclusion (Subtype.val '' K)).op ⋙ F) _
    (op (SubsetOpenNhds.mk V hKV))

/-- Canonical isomorphism identifying the subset section ring of an open-subspace restriction
`W.isOpenEmbedding.isOpenMap.functor.op ⋙ F` along `K : Set W` with the ambient subset section ring
along `Subtype.val '' K`. -/
noncomputable def subsetSectionRingRestrictIso (F : X.Presheaf CommRingCat.{u})
    (W : Opens X) (K : Set W) :
    subsetSectionRing (X := (Opens.toTopCat X).obj W)
      (W.isOpenEmbedding.isOpenMap.functor.op ⋙ F) K ≅
      F.subsetSectionRing (Subtype.val '' K) where
  hom := F.subsetSectionRingRestrictHom W K
  inv := F.subsetSectionRingRestrictInv W K
  hom_inv_id := by
    let FW : ((Opens.toTopCat X).obj W).Presheaf CommRingCat.{u} :=
      W.isOpenEmbedding.isOpenMap.functor.op ⋙ F
    let KW : Set ((Opens.toTopCat X).obj W) := K
    apply FW.subsetSectionRing_hom_ext (K := KW); intro U hKU
    let gU := FW.subsetSectionGerm KW U hKU
    have hstep1 : (gU ≫ F.subsetSectionRingRestrictHom W K) ≫ F.subsetSectionRingRestrictInv W K =
        F.subsetSectionGerm (Subtype.val '' K)
          (W.isOpenEmbedding.isOpenMap.functor.obj U) (Set.image_mono hKU) ≫
          F.subsetSectionRingRestrictInv W K :=
      congrArg (· ≫ F.subsetSectionRingRestrictInv W K)
        (F.subsetSectionGerm_subsetSectionRingRestrictHom W K U hKU)
    have hstep2 := F.subsetSectionGerm_subsetSectionRingRestrictInv W K
      (W.isOpenEmbedding.isOpenMap.functor.obj U) (Set.image_mono hKU)
    let U' : Opens ((Opens.toTopCat X).obj W) :=
      (Opens.map W.inclusion').obj (W.isOpenEmbedding.isOpenMap.functor.obj U)
    have hKV : KW ⊆ (U' : Set ((Opens.toTopCat X).obj W)) :=
      Set.image_subset_iff.mp (Set.image_mono hKU)
    have hle : W.isOpenEmbedding.isOpenMap.functor.obj U' ≤
        W.isOpenEmbedding.isOpenMap.functor.obj U :=
      (W.isOpenEmbedding.isOpenMap.adjunction.counit.app _).le
    have hU' : U' = U := Opens.map_functor_eq U
    have hres : FW.map (homOfLE hU'.le).op ≫ FW.subsetSectionGerm KW U' hKV =
        FW.subsetSectionGerm KW U (hKV.trans hU'.le) :=
      FW.subsetSectionGerm_res KW (homOfLE hU'.le) hKV
    have hmapeq : (homOfLE hle).op =
        (W.isOpenEmbedding.isOpenMap.functor.map (homOfLE hU'.le)).op := Subsingleton.elim _ _
    have hstep3 : CategoryStruct.comp (F.map (homOfLE hle).op)
        (FW.subsetSectionGerm KW U' hKV) = gU := by
      change F.map (homOfLE hle).op ≫ FW.subsetSectionGerm KW U' hKV = FW.subsetSectionGerm KW U hKU
      rw [hmapeq]; exact hres.trans (by congr! 1)
    exact (Category.assoc gU _ _).symm.trans
      ((hstep1.trans (hstep2.trans hstep3)).trans (Category.comp_id gU).symm)
  inv_hom_id := by
    let FW : ((Opens.toTopCat X).obj W).Presheaf CommRingCat.{u} :=
      W.isOpenEmbedding.isOpenMap.functor.op ⋙ F
    let KW : Set ((Opens.toTopCat X).obj W) := K
    apply F.subsetSectionRing_hom_ext; intro V hKV
    let gV := F.subsetSectionGerm (Subtype.val '' K) V hKV
    let V_W : Opens ((Opens.toTopCat X).obj W) := (Opens.map W.inclusion').obj V
    have hKV' : KW ⊆ (V_W : Set ((Opens.toTopCat X).obj W)) := Set.image_subset_iff.mp hKV
    have hle : W.isOpenEmbedding.isOpenMap.functor.obj V_W ≤ V :=
      (W.isOpenEmbedding.isOpenMap.adjunction.counit.app V).le
    have hstep1 : (gV ≫ F.subsetSectionRingRestrictInv W K) ≫ F.subsetSectionRingRestrictHom W K =
        (F.map (homOfLE hle).op ≫ FW.subsetSectionGerm KW V_W hKV') ≫
          F.subsetSectionRingRestrictHom W K :=
      congrArg (· ≫ F.subsetSectionRingRestrictHom W K)
        (F.subsetSectionGerm_subsetSectionRingRestrictInv W K V hKV)
    have hstep2 : (F.map (homOfLE hle).op ≫ FW.subsetSectionGerm KW V_W hKV') ≫
        F.subsetSectionRingRestrictHom W K =
        F.map (homOfLE hle).op ≫
          F.subsetSectionGerm (Subtype.val '' K)
            (W.isOpenEmbedding.isOpenMap.functor.obj V_W) (Set.image_mono hKV') :=
      (Category.assoc _ _ _).trans
        (congrArg (F.map (homOfLE hle).op ≫ ·)
          (F.subsetSectionGerm_subsetSectionRingRestrictHom W K V_W hKV'))
    have hstep3 : F.map (homOfLE hle).op ≫
        F.subsetSectionGerm (Subtype.val '' K)
          (W.isOpenEmbedding.isOpenMap.functor.obj V_W) (Set.image_mono hKV') = gV :=
      F.subsetSectionGerm_res (Subtype.val '' K) (homOfLE hle) (Set.image_mono hKV')
    exact (Category.assoc gV _ _).symm.trans
      ((hstep1.trans (hstep2.trans hstep3)).trans (Category.comp_id gV).symm)

/-- Forward germ compatibility for `subsetSectionRingRestrictIso`. -/
@[reassoc (attr := simp)]
theorem subsetSectionGerm_subsetSectionRingRestrictIso_hom
    (F : X.Presheaf CommRingCat.{u}) (W : Opens X) (K : Set W)
    (U : Opens ((Opens.toTopCat X).obj W)) (hKU : K ⊆ (U : Set ((Opens.toTopCat X).obj W))) :
    CategoryStruct.comp
        (subsetSectionGerm (X := (Opens.toTopCat X).obj W)
          (W.isOpenEmbedding.isOpenMap.functor.op ⋙ F) K U hKU)
        (F.subsetSectionRingRestrictIso W K).hom =
      F.subsetSectionGerm (Subtype.val '' K)
        (W.isOpenEmbedding.isOpenMap.functor.obj U) (Set.image_mono hKU) :=
  F.subsetSectionGerm_subsetSectionRingRestrictHom W K U hKU

/-- Inverse germ compatibility for `subsetSectionRingRestrictIso`. -/
@[reassoc (attr := simp)]
theorem subsetSectionGerm_subsetSectionRingRestrictIso_inv
    (F : X.Presheaf CommRingCat.{u}) (W : Opens X) (K : Set W)
    (V : Opens X) (hKV : Subtype.val '' K ⊆ (V : Set X)) :
    F.subsetSectionGerm (Subtype.val '' K) V hKV ≫
      (F.subsetSectionRingRestrictIso W K).inv =
      CategoryStruct.comp
        (F.map (homOfLE (W.isOpenEmbedding.isOpenMap.adjunction.counit.app V).le).op)
        (subsetSectionGerm (X := (Opens.toTopCat X).obj W)
          (W.isOpenEmbedding.isOpenMap.functor.op ⋙ F) K
          ((Opens.map W.inclusion').obj V) (Set.image_subset_iff.mp hKV)) :=
  F.subsetSectionGerm_subsetSectionRingRestrictInv W K V hKV

end SubsetSectionRing

end TopCat.Presheaf

namespace AlgebraicGeometry

/-- On any finite-dimensional boundaryless complex manifold `M`, the singleton subset germ section
ring `(holomorphicLocallyRingedSpace E M).presheaf.subsetSectionRing {x}` at `x : M` is a Noetherian
ring. -/
theorem isNoetherianRing_subsetSectionRing_singleton {E M : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M] (x : M) :
    IsNoetherianRing ((holomorphicLocallyRingedSpace E M).presheaf.subsetSectionRing {x}) := by
  have : IsNoetherianRing ((holomorphicLocallyRingedSpace E M).presheaf.stalk x) :=
    TauCeti.holomorphicStructureSheaf.smoothStalkIsNoetherianRing (I := 𝓘(ℂ, E)) x
  exact isNoetherianRing_of_ringEquiv _
    ((holomorphicLocallyRingedSpace E M).presheaf.subsetSectionRingSingletonIso
      x).symm.commRingCatIsoToRingEquiv

end AlgebraicGeometry
