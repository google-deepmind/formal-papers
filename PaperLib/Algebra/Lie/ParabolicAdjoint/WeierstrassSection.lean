/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Operations
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Affine Weierstrass Sections and Submersion Criteria for Polynomial Invariants

This module develops the general theory of affine Weierstrass sections for polynomial invariant
subalgebras `FixedPoints.subalgebra K (MvPolynomial σ K) G`, together with the complex submersion
criterion establishing both the Weierstrass section property and polynomiality of the invariant
ring from a local submersion into the union of `G`-orbits through an affine slice `e + ι(V)`.

## Main declarations

* **Affine translate restriction and Weierstrass sections**:
  `MvPolynomial.affineRestrictionHom`, `MvPolynomial.affineRestrictionHom_def`,
  `MvPolynomial.affineRestrictionHom_X`, `MvPolynomial.eval_affineRestrictionHom`,
  `MvPolynomial.constantCoeff_affineRestrictionHom`, `MvPolynomial.invariantRestrictionHom`,
  `MvPolynomial.invariantRestrictionHom_def`, `MvPolynomial.invariantRestrictionHom_apply`,
  `MvPolynomial.eval_invariantRestrictionHom`, `MvPolynomial.IsWeierstrassSection`,
  `MvPolynomial.isWeierstrassSection_def`, `MvPolynomial.isWeierstrassSection_iff`,
  `MvPolynomial.IsWeierstrassSection.algEquiv`, `MvPolynomial.IsWeierstrassSection.algEquiv_def`,
  `MvPolynomial.IsWeierstrassSection.algEquiv_apply`,
  `MvPolynomial.IsWeierstrassSection.algEquiv_symm_apply`,
  `MvPolynomial.IsWeierstrassSection.affineRestrictionHom_algEquiv_symm`,
  `MvPolynomial.IsWeierstrassSection.invariantRestrictionHom_algEquiv_symm`.
* **Invariant nilfibre and orbit intersection**:
  `MvPolynomial.invariantNilfibre`, `MvPolynomial.invariantNilfibre_def`,
  `MvPolynomial.mem_invariantNilfibre_iff`, `MvPolynomial.zero_mem_invariantNilfibre`,
  `MvPolynomial.eval_smul_eq_of_mem_fixedPoints`, `MvPolynomial.smul_mem_invariantNilfibre_iff`,
  `MvPolynomial.IsWeierstrassSection.add_mem_invariantNilfibre_iff`,
  `MvPolynomial.IsWeierstrassSection.orbit_inter_invariantNilfibre`.
* **Neighborhood vanishing and complex submersion criterion**:
  `MvPolynomial.eq_zero_of_forall_eval_eq_zero_on_mem_nhds`,
  `MvPolynomial.image_mem_nhds_of_hasStrictFDerivAt_surjective`,
  `MvPolynomial.injective_invariantRestrictionHom_of_submersion`,
  `MvPolynomial.isWeierstrassSection_of_gen_and_submersion`,
  `MvPolynomial.bijective_aeval_of_gen_and_submersion`.

## References

* Yasmine Fittouhi, Anthony Joseph, *The composition tableau and reconstruction of the canonical
  Weierstrass section for parabolic adjoint action in type A*, arXiv:2211.06851 (2022) (source
  licensed under CC0 1.0).
-/

public section

namespace MvPolynomial

/-! ### Section 1: Affine Translate Restriction, Weierstrass Sections, and Nilfibre -/

section AffineRestriction

variable {σ τ K : Type*} [CommRing K] [Fintype τ]

/-- Restriction of polynomials in `MvPolynomial σ K` along the affine translate
`v ↦ e + ι v` from `τ → K` into `σ → K`. -/
@[expose] noncomputable def affineRestrictionHom (e : σ → K) (ι : (τ → K) →ₗ[K] (σ → K)) :
    MvPolynomial σ K →ₐ[K] MvPolynomial τ K :=
  let := Classical.decEq τ
  MvPolynomial.aeval fun s ↦ C (e s) + ∑ t : τ, C (ι (Pi.single t 1) s) * X t

/-- Explicit definition of `MvPolynomial.affineRestrictionHom`. -/
theorem affineRestrictionHom_def (e : σ → K) (ι : (τ → K) →ₗ[K] (σ → K)) :
    affineRestrictionHom e ι =
      let := Classical.decEq τ
      MvPolynomial.aeval fun s ↦ C (e s) + ∑ t : τ, C (ι (Pi.single t 1) s) * X t :=
  rfl

/-- Evaluation of `affineRestrictionHom e ι` on a coordinate indeterminate `X s`. -/
@[simp]
theorem affineRestrictionHom_X [DecidableEq τ] (e : σ → K) (ι : (τ → K) →ₗ[K] (σ → K)) (s : σ) :
    affineRestrictionHom e ι (X s) = C (e s) + ∑ t : τ, C (ι (Pi.single t 1) s) * X t := by
  rw [affineRestrictionHom_def, aeval_X]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hsingle : @Pi.single τ (fun _ ↦ K) _ (Classical.decEq τ) t 1 = Pi.single t 1 := by
    ext u
    by_cases hu : u = t <;> simp [hu]
  rw [hsingle]

/-- Evaluating `affineRestrictionHom e ι p` at `v : τ → K` agrees with evaluating `p` at
the affine translate `e + ι v`. -/
@[simp]
theorem eval_affineRestrictionHom (e : σ → K) (ι : (τ → K) →ₗ[K] (σ → K))
    (v : τ → K) (p : MvPolynomial σ K) :
    MvPolynomial.eval v (affineRestrictionHom e ι p) = MvPolynomial.eval (e + ι v) p := by
  classical
  have hhom :
      (MvPolynomial.aeval v).comp (affineRestrictionHom e ι) =
        MvPolynomial.aeval (R := K) (e + ι v) := by
    refine MvPolynomial.algHom_ext fun s ↦ ?_
    have hv : ∑ t : τ, v t • Pi.single t (1 : K) = v := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hι : (∑ t : τ, v t * ι (Pi.single t 1) s) = ι v s := by
      conv_rhs => rw [← hv]
      rw [map_sum]
      simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [AlgHom.coe_comp, Function.comp_apply, affineRestrictionHom_X, aeval_X, map_add,
      map_sum, map_mul, aeval_C, Algebra.algebraMap_self, RingHom.id_apply, Pi.add_apply]
    congr 1
    rw [← hι]
    refine Finset.sum_congr rfl fun t _ ↦ mul_comm _ _
  have happ := DFunLike.congr_fun hhom p
  simpa only [AlgHom.coe_comp, Function.comp_apply, aeval_eq_eval] using happ

/-- The constant term of `affineRestrictionHom e ι p` is the value of `p` at the basepoint `e`. -/
@[simp]
theorem constantCoeff_affineRestrictionHom (e : σ → K) (ι : (τ → K) →ₗ[K] (σ → K))
    (p : MvPolynomial σ K) :
    MvPolynomial.constantCoeff (affineRestrictionHom e ι p) = MvPolynomial.eval e p := by
  rw [← MvPolynomial.eval_zero, eval_affineRestrictionHom, map_zero, add_zero]

end AffineRestriction

section WeierstrassSection

variable {σ τ K : Type*} [CommRing K] [Fintype τ]
variable (G : Type*) [Monoid G] [MulSemiringAction G (MvPolynomial σ K)]
  [SMulCommClass G K (MvPolynomial σ K)]

/-- Restriction of `G`-invariant polynomials along the affine translate `v ↦ e + ι v`. -/
@[expose] noncomputable def invariantRestrictionHom (e : σ → K) (ι : (τ → K) →ₗ[K] (σ → K)) :
    FixedPoints.subalgebra K (MvPolynomial σ K) G →ₐ[K] MvPolynomial τ K :=
  (affineRestrictionHom e ι).comp (FixedPoints.subalgebra K (MvPolynomial σ K) G).val

/-- Explicit definition of `MvPolynomial.invariantRestrictionHom`. -/
theorem invariantRestrictionHom_def (e : σ → K) (ι : (τ → K) →ₗ[K] (σ → K)) :
    invariantRestrictionHom G e ι =
      (affineRestrictionHom e ι).comp (FixedPoints.subalgebra K (MvPolynomial σ K) G).val :=
  rfl

@[simp]
theorem invariantRestrictionHom_apply (e : σ → K) (ι : (τ → K) →ₗ[K] (σ → K))
    (f : FixedPoints.subalgebra K (MvPolynomial σ K) G) :
    invariantRestrictionHom G e ι f = affineRestrictionHom e ι (f : MvPolynomial σ K) :=
  rfl

/-- Evaluating `invariantRestrictionHom G e ι f` at `v` equals evaluating `f` at `e + ι v`. -/
theorem eval_invariantRestrictionHom (e : σ → K) (ι : (τ → K) →ₗ[K] (σ → K))
    (v : τ → K) (f : FixedPoints.subalgebra K (MvPolynomial σ K) G) :
    MvPolynomial.eval v (invariantRestrictionHom G e ι f) =
      MvPolynomial.eval (e + ι v) (f : MvPolynomial σ K) := by
  rw [invariantRestrictionHom_apply, eval_affineRestrictionHom]

/-- An affine translate `e + ι(τ → K)` is a *Weierstrass section* for the `G`-invariant
subalgebra of `MvPolynomial σ K` when restriction `invariantRestrictionHom G e ι` is bijective. -/
@[expose] def IsWeierstrassSection (e : σ → K) (ι : (τ → K) →ₗ[K] (σ → K)) : Prop :=
  Function.Bijective (invariantRestrictionHom G e ι)

/-- Explicit definition of `MvPolynomial.IsWeierstrassSection`. -/
theorem isWeierstrassSection_def (e : σ → K) (ι : (τ → K) →ₗ[K] (σ → K)) :
    IsWeierstrassSection G e ι = Function.Bijective (invariantRestrictionHom G e ι) :=
  rfl

/-- Characterization of `MvPolynomial.IsWeierstrassSection` by bijectivity of invariant
restriction. -/
theorem isWeierstrassSection_iff (e : σ → K) (ι : (τ → K) →ₗ[K] (σ → K)) :
    IsWeierstrassSection G e ι ↔ Function.Bijective (invariantRestrictionHom G e ι) :=
  Iff.rfl

variable {G}

/-- The `K`-algebra isomorphism between `G`-invariants and `MvPolynomial τ K` induced by a
Weierstrass section. -/
@[expose] noncomputable def IsWeierstrassSection.algEquiv {e : σ → K} {ι : (τ → K) →ₗ[K] (σ → K)}
    (h : IsWeierstrassSection G e ι) :
    FixedPoints.subalgebra K (MvPolynomial σ K) G ≃ₐ[K] MvPolynomial τ K :=
  AlgEquiv.ofBijective (invariantRestrictionHom G e ι) h

/-- Explicit definition of `MvPolynomial.IsWeierstrassSection.algEquiv`. -/
theorem IsWeierstrassSection.algEquiv_def {e : σ → K} {ι : (τ → K) →ₗ[K] (σ → K)}
    (h : IsWeierstrassSection G e ι) :
    h.algEquiv = AlgEquiv.ofBijective (invariantRestrictionHom G e ι) h :=
  rfl

@[simp]
theorem IsWeierstrassSection.algEquiv_apply {e : σ → K} {ι : (τ → K) →ₗ[K] (σ → K)}
    (h : IsWeierstrassSection G e ι) (f : FixedPoints.subalgebra K (MvPolynomial σ K) G) :
    h.algEquiv f = affineRestrictionHom e ι (f : MvPolynomial σ K) :=
  rfl

@[simp]
theorem IsWeierstrassSection.algEquiv_symm_apply {e : σ → K} {ι : (τ → K) →ₗ[K] (σ → K)}
    (h : IsWeierstrassSection G e ι) (f : FixedPoints.subalgebra K (MvPolynomial σ K) G) :
    h.algEquiv.symm (affineRestrictionHom e ι (f : MvPolynomial σ K)) = f :=
  h.algEquiv.symm_apply_apply f

@[simp]
theorem IsWeierstrassSection.affineRestrictionHom_algEquiv_symm {e : σ → K}
    {ι : (τ → K) →ₗ[K] (σ → K)} (h : IsWeierstrassSection G e ι) (q : MvPolynomial τ K) :
    affineRestrictionHom e ι (h.algEquiv.symm q : MvPolynomial σ K) = q :=
  h.algEquiv.apply_symm_apply q

/-- Applying `invariantRestrictionHom` to `h.algEquiv.symm q` recovers `q`. -/
theorem IsWeierstrassSection.invariantRestrictionHom_algEquiv_symm {e : σ → K}
    {ι : (τ → K) →ₗ[K] (σ → K)} (h : IsWeierstrassSection G e ι) (q : MvPolynomial τ K) :
    invariantRestrictionHom G e ι (h.algEquiv.symm q) = q :=
  h.algEquiv.apply_symm_apply q

end WeierstrassSection

section Nilfibre

variable {σ K : Type*} [CommRing K]

section MonoidAction

variable (G : Type*) [Monoid G] [MulSemiringAction G (MvPolynomial σ K)]
  [SMulCommClass G K (MvPolynomial σ K)]

/-- The invariant nilfibre: the common zero locus in `σ → K` of all `G`-invariant polynomials
with zero constant term. -/
@[expose] def invariantNilfibre : Set (σ → K) :=
  {x | ∀ f ∈ FixedPoints.subalgebra K (MvPolynomial σ K) G,
    MvPolynomial.constantCoeff f = 0 → MvPolynomial.eval x f = 0}

/-- Explicit definition of `MvPolynomial.invariantNilfibre`. -/
theorem invariantNilfibre_def :
    invariantNilfibre (σ := σ) (K := K) G =
      {x | ∀ f ∈ FixedPoints.subalgebra K (MvPolynomial σ K) G,
        MvPolynomial.constantCoeff f = 0 → MvPolynomial.eval x f = 0} :=
  rfl

variable {G}

theorem mem_invariantNilfibre_iff {x : σ → K} :
    x ∈ invariantNilfibre G ↔
      ∀ f ∈ FixedPoints.subalgebra K (MvPolynomial σ K) G,
        MvPolynomial.constantCoeff f = 0 → MvPolynomial.eval x f = 0 :=
  Iff.rfl

/-- The origin `0 : σ → K` always lies in `invariantNilfibre G`. -/
theorem zero_mem_invariantNilfibre : (0 : σ → K) ∈ invariantNilfibre G := by
  rw [mem_invariantNilfibre_iff]
  intro f _ hf0
  rw [MvPolynomial.eval_zero, hf0]

end MonoidAction

section GroupAction

variable {G : Type*} [Group G] [MulSemiringAction G (MvPolynomial σ K)]
  [SMulCommClass G K (MvPolynomial σ K)] [MulAction G (σ → K)]

/-- Every `G`-invariant polynomial takes constant values along `G`-orbits under a compatible
action on `σ → K`. -/
theorem eval_smul_eq_of_mem_fixedPoints
    (hcompat : ∀ (g : G) (x : σ → K) (f : MvPolynomial σ K),
      MvPolynomial.eval x (g • f) = MvPolynomial.eval (g⁻¹ • x) f)
    {f : MvPolynomial σ K} (hf : f ∈ FixedPoints.subalgebra K (MvPolynomial σ K) G)
    (g : G) (x : σ → K) :
    MvPolynomial.eval (g • x) f = MvPolynomial.eval x f := by
  have hfix : g • f = f := (FixedPoints.mem_subalgebra.mp hf) g
  calc
    MvPolynomial.eval (g • x) f = MvPolynomial.eval (g • x) (g • f) := by rw [hfix]
    _ = MvPolynomial.eval (g⁻¹ • (g • x)) f := hcompat g (g • x) f
    _ = MvPolynomial.eval x f := by rw [inv_smul_smul]

/-- Under a compatible group action, `invariantNilfibre G` is `G`-invariant. -/
theorem smul_mem_invariantNilfibre_iff
    (hcompat : ∀ (g : G) (x : σ → K) (f : MvPolynomial σ K),
      MvPolynomial.eval x (g • f) = MvPolynomial.eval (g⁻¹ • x) f)
    (g : G) (x : σ → K) :
    g • x ∈ invariantNilfibre G ↔ x ∈ invariantNilfibre G := by
  simp only [mem_invariantNilfibre_iff]
  constructor
  · intro hx f hf hf0
    rw [← eval_smul_eq_of_mem_fixedPoints hcompat hf g x]
    exact hx f hf hf0
  · intro hx f hf hf0
    rw [eval_smul_eq_of_mem_fixedPoints hcompat hf g x]
    exact hx f hf hf0

end GroupAction

section WeierstrassNilfibre

variable {τ : Type*} [Fintype τ]

/-- A Weierstrass section rooted at a point `e` of the invariant nilfibre meets the nilfibre
uniquely at `v = 0`. -/
theorem IsWeierstrassSection.add_mem_invariantNilfibre_iff
    {G : Type*} [Monoid G] [MulSemiringAction G (MvPolynomial σ K)]
    [SMulCommClass G K (MvPolynomial σ K)]
    {e : σ → K} {ι : (τ → K) →ₗ[K] (σ → K)}
    (h : IsWeierstrassSection G e ι) (he : e ∈ invariantNilfibre G) (v : τ → K) :
    e + ι v ∈ invariantNilfibre G ↔ v = 0 := by
  constructor
  · intro hv
    ext t
    obtain ⟨f, hf⟩ := h.2 (X t)
    have hf₀_mem :
        (f : MvPolynomial σ K) - C (MvPolynomial.constantCoeff (f : MvPolynomial σ K)) ∈
          FixedPoints.subalgebra K (MvPolynomial σ K) G :=
      sub_mem f.property (Subalgebra.algebraMap_mem _ _)
    have hf₀_cc :
        MvPolynomial.constantCoeff
          ((f : MvPolynomial σ K) - C (MvPolynomial.constantCoeff (f : MvPolynomial σ K))) = 0 := by
      simp
    have he_val : MvPolynomial.eval e (f : MvPolynomial σ K) = 0 := by
      rw [← constantCoeff_affineRestrictionHom e ι, ← invariantRestrictionHom_apply G e ι f, hf,
        constantCoeff_X]
    have hcc : MvPolynomial.constantCoeff (f : MvPolynomial σ K) = 0 := by
      have h0 := (mem_invariantNilfibre_iff.mp he) _ hf₀_mem hf₀_cc
      simp only [map_sub, eval_C, he_val, zero_sub, neg_eq_zero] at h0
      exact h0
    have hfv : MvPolynomial.eval (e + ι v) (f : MvPolynomial σ K) = 0 :=
      (mem_invariantNilfibre_iff.mp hv) (f : MvPolynomial σ K) f.property hcc
    have hvt : MvPolynomial.eval v (X t : MvPolynomial τ K) = 0 := by
      rw [← hf, eval_invariantRestrictionHom, hfv]
    simpa only [eval_X, Pi.zero_apply] using hvt
  · rintro rfl
    simpa only [map_zero, add_zero] using he

/-- Under a compatible group action, the intersection of the `G`-saturation of a Weierstrass
section rooted at `e ∈ invariantNilfibre G` with `invariantNilfibre G` equals the single orbit
`MulAction.orbit G e`. -/
theorem IsWeierstrassSection.orbit_inter_invariantNilfibre
    {G : Type*} [Group G] [MulSemiringAction G (MvPolynomial σ K)]
    [SMulCommClass G K (MvPolynomial σ K)] [MulAction G (σ → K)]
    {e : σ → K} {ι : (τ → K) →ₗ[K] (σ → K)}
    (h : IsWeierstrassSection G e ι)
    (hcompat : ∀ (g : G) (x : σ → K) (f : MvPolynomial σ K),
      MvPolynomial.eval x (g • f) = MvPolynomial.eval (g⁻¹ • x) f)
    (he : e ∈ invariantNilfibre G) :
    {y : σ → K | ∃ g : G, ∃ v : τ → K, y = g • (e + ι v)} ∩ invariantNilfibre G =
      MulAction.orbit G e := by
  ext y
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨g, v, rfl⟩, hy⟩
    have hv : e + ι v ∈ invariantNilfibre G :=
      (smul_mem_invariantNilfibre_iff hcompat g (e + ι v)).mp hy
    have hv0 : v = 0 := (h.add_mem_invariantNilfibre_iff he v).mp hv
    exact ⟨g, by simp [hv0]⟩
  · rintro ⟨g, rfl⟩
    refine ⟨⟨g, 0, by simp⟩, (smul_mem_invariantNilfibre_iff hcompat g e).mpr he⟩

end WeierstrassNilfibre

end Nilfibre

/-! ### Section 2: Polynomial Vanishing on Neighborhoods and Complex Submersion Criterion -/

section ComplexSubmersion

/-- A complex multivariate polynomial that vanishes on a neighborhood of a point in `σ → ℂ`
is identically zero. -/
theorem eq_zero_of_forall_eval_eq_zero_on_mem_nhds {σ : Type*}
    {f : MvPolynomial σ ℂ} {x₀ : σ → ℂ} {s : Set (σ → ℂ)}
    (hs : s ∈ nhds x₀) (hf : ∀ x ∈ s, MvPolynomial.eval x f = 0) :
    f = 0 := by
  rw [nhds_pi, Filter.mem_pi'] at hs
  obtain ⟨I, t, ht, hts⟩ := hs
  refine MvPolynomial.funext_set t (fun i ↦ infinite_of_mem_nhds (x₀ i) (ht i)) fun x hx ↦ ?_
  rw [map_zero]
  exact hf x (hts fun i _ ↦ hx i trivial)

/-- A map between finite-dimensional complex normed spaces that is strictly Fréchet
differentiable at `a` with surjective derivative sends every neighborhood of `a` to a
neighborhood of `Φ a`. -/
theorem image_mem_nhds_of_hasStrictFDerivAt_surjective
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Φ : E → F} {L : E →L[ℂ] F} {a : E}
    (hΦ : HasStrictFDerivAt Φ L a) (hL : Function.Surjective L)
    {s : Set E} (hs : s ∈ nhds a) :
    Φ '' s ∈ nhds (Φ a) := by
  have := FiniteDimensional.completeSpace ℂ E
  have := FiniteDimensional.completeSpace ℂ F
  have hrange : LinearMap.range (L : E →ₗ[ℂ] F) = ⊤ := LinearMap.range_eq_top.mpr hL
  have hmap : Filter.map Φ (nhds a) = nhds (Φ a) := hΦ.map_nhds_eq_of_surj hrange
  rw [← hmap, Filter.mem_map]
  exact Filter.mem_of_superset hs (Set.subset_preimage_image Φ s)

end ComplexSubmersion

/-! ### Section 3: General Weierstrass Section and Polynomiality Criterion over `ℂ` -/

section WeierstrassCriterion

private theorem bijective_comp_aeval_of_gen
    {σ τ G : Type*} [Fintype τ] [Monoid G] [MulSemiringAction G (MvPolynomial σ ℂ)]
    [SMulCommClass G ℂ (MvPolynomial σ ℂ)]
    {e : σ → ℂ} {ι : (τ → ℂ) →ₗ[ℂ] (σ → ℂ)}
    {gen : τ → FixedPoints.subalgebra ℂ (MvPolynomial σ ℂ) G} {ε : τ → ℂˣ}
    (hgen : ∀ t, invariantRestrictionHom G e ι (gen t) = C (ε t : ℂ) * X t) :
    Function.Bijective
      ((invariantRestrictionHom G e ι : FixedPoints.subalgebra ℂ (MvPolynomial σ ℂ) G →
          MvPolynomial τ ℂ) ∘ MvPolynomial.aeval (R := ℂ) gen) := by
  let S : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial τ ℂ :=
    MvPolynomial.aeval fun t ↦ C ((ε t : ℂ)⁻¹) * X t
  have hleft : S.comp ((invariantRestrictionHom G e ι).comp (MvPolynomial.aeval gen)) =
      AlgHom.id ℂ (MvPolynomial τ ℂ) := by
    refine MvPolynomial.algHom_ext fun t ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.id_apply, aeval_X, hgen, map_mul]
    dsimp only [S]
    rw [aeval_C, aeval_X, ← mul_assoc, MvPolynomial.algebraMap_eq, ← C_mul,
      mul_inv_cancel₀ (ε t).ne_zero, C_1, one_mul]
  have hright : ((invariantRestrictionHom G e ι).comp (MvPolynomial.aeval gen)).comp S =
      AlgHom.id ℂ (MvPolynomial τ ℂ) := by
    refine MvPolynomial.algHom_ext fun t ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.id_apply]
    dsimp only [S]
    rw [aeval_X, map_mul, map_mul, aeval_C, aeval_X, AlgHom.commutes, hgen, ← mul_assoc,
      MvPolynomial.algebraMap_eq, ← C_mul, inv_mul_cancel₀ (ε t).ne_zero, C_1, one_mul]
  exact Function.bijective_iff_has_inverse.mpr
    ⟨S, fun p ↦ DFunLike.congr_fun hleft p, fun p ↦ DFunLike.congr_fun hright p⟩

variable {σ τ G E : Type*} [Finite σ] [Fintype τ]
variable [Group G] [MulSemiringAction G (MvPolynomial σ ℂ)]
  [SMulCommClass G ℂ (MvPolynomial σ ℂ)] [MulAction G (σ → ℂ)]
variable [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- If a strictly differentiable map `Φ : E → (σ → ℂ)` with surjective derivative at `a` maps a
neighborhood `s` of `a` into the `G`-saturation of the affine slice `e + ι(τ → ℂ)`, then the
invariant restriction `invariantRestrictionHom G e ι` is injective. -/
theorem injective_invariantRestrictionHom_of_submersion
    {e : σ → ℂ} {ι : (τ → ℂ) →ₗ[ℂ] (σ → ℂ)}
    {Φ : E → (σ → ℂ)} {L : E →L[ℂ] (σ → ℂ)} {a : E} {s : Set E}
    (hcompat : ∀ (g : G) (x : σ → ℂ) (f : MvPolynomial σ ℂ),
      MvPolynomial.eval x (g • f) = MvPolynomial.eval (g⁻¹ • x) f)
    (hs : s ∈ nhds a) (hΦ : HasStrictFDerivAt Φ L a) (hL : Function.Surjective L)
    (horb : ∀ u ∈ s, ∃ g : G, ∃ v : τ → ℂ, Φ u = g • (e + ι v)) :
    Function.Injective (invariantRestrictionHom G e ι) := by
  let _ : Fintype σ := Fintype.ofFinite σ
  rw [injective_iff_map_eq_zero]
  intro f hf
  apply Subtype.ext
  have hnhds : Φ '' s ∈ nhds (Φ a) :=
    image_mem_nhds_of_hasStrictFDerivAt_surjective hΦ hL hs
  refine eq_zero_of_forall_eval_eq_zero_on_mem_nhds hnhds ?_
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨g, v, hgu⟩ := horb u hu
  rw [hgu, eval_smul_eq_of_mem_fixedPoints hcompat f.property g (e + ι v),
    ← eval_invariantRestrictionHom G e ι v f, hf, map_zero]

/-- **General Weierstrass section criterion over `ℂ`**: given `G`-invariant polynomials
restricting to nonzero scalar multiples of the slice coordinates `X t` together with a local
submersion `Φ : E → (σ → ℂ)` into the `G`-saturation of `e + ι(τ → ℂ)`, the affine slice
`e + ι(τ → ℂ)` is a Weierstrass section. -/
theorem isWeierstrassSection_of_gen_and_submersion
    {e : σ → ℂ} {ι : (τ → ℂ) →ₗ[ℂ] (σ → ℂ)}
    {gen : τ → FixedPoints.subalgebra ℂ (MvPolynomial σ ℂ) G} {ε : τ → ℂˣ}
    {Φ : E → (σ → ℂ)} {L : E →L[ℂ] (σ → ℂ)} {a : E} {s : Set E}
    (hcompat : ∀ (g : G) (x : σ → ℂ) (f : MvPolynomial σ ℂ),
      MvPolynomial.eval x (g • f) = MvPolynomial.eval (g⁻¹ • x) f)
    (hgen : ∀ t, invariantRestrictionHom G e ι (gen t) = C (ε t : ℂ) * X t)
    (hs : s ∈ nhds a) (hΦ : HasStrictFDerivAt Φ L a) (hL : Function.Surjective L)
    (horb : ∀ u ∈ s, ∃ g : G, ∃ v : τ → ℂ, Φ u = g • (e + ι v)) :
    IsWeierstrassSection G e ι := by
  refine ⟨injective_invariantRestrictionHom_of_submersion hcompat hs hΦ hL horb, ?_⟩
  exact (bijective_comp_aeval_of_gen hgen).2.of_comp

/-- **Polynomiality criterion for `G`-invariants over `ℂ`**: under the hypotheses of the
Weierstrass section criterion, the `ℂ`-algebra homomorphism `MvPolynomial.aeval gen` from
`MvPolynomial τ ℂ` onto `FixedPoints.subalgebra ℂ (MvPolynomial σ ℂ) G` is bijective. -/
theorem bijective_aeval_of_gen_and_submersion
    {e : σ → ℂ} {ι : (τ → ℂ) →ₗ[ℂ] (σ → ℂ)}
    {gen : τ → FixedPoints.subalgebra ℂ (MvPolynomial σ ℂ) G} {ε : τ → ℂˣ}
    {Φ : E → (σ → ℂ)} {L : E →L[ℂ] (σ → ℂ)} {a : E} {s : Set E}
    (hcompat : ∀ (g : G) (x : σ → ℂ) (f : MvPolynomial σ ℂ),
      MvPolynomial.eval x (g • f) = MvPolynomial.eval (g⁻¹ • x) f)
    (hgen : ∀ t, invariantRestrictionHom G e ι (gen t) = C (ε t : ℂ) * X t)
    (hs : s ∈ nhds a) (hΦ : HasStrictFDerivAt Φ L a) (hL : Function.Surjective L)
    (horb : ∀ u ∈ s, ∃ g : G, ∃ v : τ → ℂ, Φ u = g • (e + ι v)) :
    Function.Bijective
      (MvPolynomial.aeval gen :
        MvPolynomial τ ℂ →ₐ[ℂ] FixedPoints.subalgebra ℂ (MvPolynomial σ ℂ) G) := by
  have hbij := bijective_comp_aeval_of_gen hgen
  have hinjR := injective_invariantRestrictionHom_of_submersion hcompat hs hΦ hL horb
  refine ⟨hbij.1.of_comp, fun f ↦ ?_⟩
  obtain ⟨q, hq⟩ := hbij.2 (invariantRestrictionHom G e ι f)
  exact ⟨q, hinjR hq⟩

end WeierstrassCriterion

end MvPolynomial
