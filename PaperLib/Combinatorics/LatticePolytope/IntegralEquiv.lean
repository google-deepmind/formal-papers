/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.LatticePolytope.Ehrhart
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.RingTheory.Polynomial.HilbertPoly

import PaperLib.NumberTheory.MultipleZeta.PosetIntegral
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Projection
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Integral Equivalence, Ehrhart Polynomials, Order Polynomials, and Normalized Volume

This module develops intrinsic integral equivalence for lattice polytopes and convex subsets of
$\mathbb{R}^\iota$, together with the canonical Ehrhart polynomial, Stanley's order polynomial,
normalized volume, and the exact geometric bridge to Lebesgue volume for order polytopes, under
standard Lean axioms.

## Main declarations

- `PaperLib.LatticePolytope.IsIntegralEquiv`, `PaperLib.LatticePolytope.IntegrallyEquivalent`:
  integral equivalence between subsets $P \subseteq \mathbb{R}^\iota$ and
  $Q \subseteq \mathbb{R}^\kappa$ via an affine map restricting to bijections $P \to Q$ and
  $(\mathbb{Z}^\iota \cap \mathrm{aff}(P)) \to (\mathbb{Z}^\kappa \cap \mathrm{aff}(Q))$.
- `PaperLib.LatticePolytope.injOn_affineSpan_of_convex_injOn`,
  `PaperLib.LatticePolytope.IsIntegralEquiv.symm`,
  `PaperLib.LatticePolytope.IntegrallyEquivalent.symm`,
  `PaperLib.LatticePolytope.IsIntegralEquiv.affineDim_eq`: injectivity extension from convex sets
  to their affine spans, symmetry of integral equivalence for convex sets, and affine-dimension
  invariance.
- `PaperLib.LatticePolytope.isIntegralEquiv_of_affine_retract`,
  `PaperLib.LatticePolytope.isIntegralEquiv_of_int_translation`,
  `PaperLib.LatticePolytope.isIntegralEquiv_of_isUnimodularAffineEquiv`: ergonomic constructors
  from mutual affine retracts, integer translations, and unimodular affine equivalences.
- `PaperLib.LatticePolytope.IsIntegralEquiv.ehrCount_eq`,
  `PaperLib.LatticePolytope.IsIntegralEquiv.ehrhartSeries_eq`,
  `PaperLib.LatticePolytope.IsIntegralEquiv.hStarPoly_eq`,
  `PaperLib.LatticePolytope.IsIntegralEquiv.hasEhrhartRationalSeries_iff`: Ehrhart invariance under
  integral equivalence for nonempty convex sets whose affine span contains a lattice point.
- `PaperLib.LatticePolytope.ehrhartPoly`, `PaperLib.LatticePolytope.natDegree_ehrhartPoly_le`,
  `PaperLib.LatticePolytope.eval_ehrhartPoly`, `PaperLib.LatticePolytope.ehrhartPoly_unique`,
  `PaperLib.LatticePolytope.IsIntegralEquiv.ehrhartPoly_eq`: the canonical Ehrhart polynomial
  reconstructed from $h^*(P; t)$ in the binomial basis, its uniqueness, and its
  integral-equivalence invariance.
- `PaperLib.Order.orderPolyVal`, `PaperLib.Order.orderPoly`, `PaperLib.Order.orderPoly_eval_nat`,
  `PaperLib.LatticePolytope.ehrhartPoly_orderPolytope`,
  `PaperLib.LatticePolytope.eval_ehrhartPoly_orderPolytope`: Stanley's order polynomial
  $\Omega_P(t)$ and its shift identity $L_{\mathcal{O}(P)}(t) = \Omega_P(t + 1)$.
- `PaperLib.LatticePolytope.ehrhartNormalizedVolume`,
  `PaperLib.LatticePolytope.ehrhartNormalizedVolume_eq_factorial_mul_coeff`,
  `PaperLib.LatticePolytope.IsIntegralEquiv.ehrhartNormalizedVolume_eq`,
  `PaperLib.LatticePolytope.ehrhartNormalizedVolume_orderPolytope`,
  `PaperLib.LatticePolytope.factorial_mul_volume_orderPolytope`: Ehrhart normalized volume
  $h^*(P; 1)$, leading Ehrhart coefficient identity, integral-equivalence invariance,
  identification with `Order.linearExtensionCount P` on order polytopes, and the geometric Lebesgue
  volume formula $|P|!\,\mathrm{vol}(\mathcal{O}(P)) = e(P)$.

## References

- R. P. Stanley, *Two poset polytopes*, Discrete & Computational Geometry **1** (1986), 9--23,
  doi:10.1007/BF02187680.
- M. Beck and S. Robins, *Computing the Continuous Discretely*, 2nd ed., Springer, 2015,
  doi:10.1007/978-1-4939-2969-6.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge University Press, 1997,
  doi:10.1017/CBO9780511805967.
- B. Grünbaum, *Convex Polytopes*, 2nd ed., Springer, 2003, doi:10.1007/978-1-4613-0019-9.
- G. Ewald, *Combinatorial Convexity and Algebraic Geometry*, Springer, 1996,
  doi:10.1007/978-1-4612-4044-0.
* Dylan Heuer, Sara Solhjem, Jessica Striker, *On nu Faces of Partial Alternating Sign Matrix
  Polytopes*, arXiv:2403.02204 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise Polynomial
open LatticePolytope
open Order (orderPolytope mem_orderPolytope convex_orderPolytope
  orderPolytopeLatticeCount_eq_card_orderHom
  orderPolytopeLatticeCount_eq_sum_jordanHolderSet_choose
  jordanHolderSet mem_jordanHolderSet naturalLabeling isNaturalLabeling_naturalLabeling
  isNaturalLabeling_refl_fin_two orderPolytopeHStarPoly_eq_posetEulerianPoly posetEulerianPoly_def
  linearExtensionCount linearExtensionCount_eq_natCard linearExtensionCount_eq_card
  linearExtensionCount_eq_factorial_iff linearExtensionCount_of_linearOrder
  linearExtensionCount_fin_two_prod)

namespace PaperLib

namespace LatticePolytope

/-! ### Integral equivalence -/

section IntegralEquiv

/-- An affine map $f : \mathbb{R}^\iota \to \mathbb{R}^\kappa$ is an integral equivalence between
$P \subseteq \mathbb{R}^\iota$ and $Q \subseteq \mathbb{R}^\kappa$ if it maps $P$ bijectively onto
$Q$ and restricts to a bijection between the lattice points in $\mathrm{aff}(P)$ and the lattice
points in $\mathrm{aff}(Q)$. -/
@[expose] def IsIntegralEquiv {ι κ : Type*} (f : (ι → ℝ) →ᵃ[ℝ] (κ → ℝ))
    (P : Set (ι → ℝ)) (Q : Set (κ → ℝ)) : Prop :=
  Set.BijOn f P Q ∧
    Set.BijOn f (Set.range (intCast (ι := ι)) ∩ (affineSpan ℝ P : Set (ι → ℝ)))
      (Set.range (intCast (ι := κ)) ∩ (affineSpan ℝ Q : Set (κ → ℝ)))

/-- Definitional characterization of `PaperLib.LatticePolytope.IsIntegralEquiv`. -/
theorem isIntegralEquiv_def {ι κ : Type*} (f : (ι → ℝ) →ᵃ[ℝ] (κ → ℝ))
    (P : Set (ι → ℝ)) (Q : Set (κ → ℝ)) :
    IsIntegralEquiv f P Q =
      (Set.BijOn f P Q ∧
        Set.BijOn f (Set.range (intCast (ι := ι)) ∩ (affineSpan ℝ P : Set (ι → ℝ)))
          (Set.range (intCast (ι := κ)) ∩ (affineSpan ℝ Q : Set (κ → ℝ)))) := rfl

/-- Equivalence characterization of `PaperLib.LatticePolytope.IsIntegralEquiv`. -/
@[grind =] lemma isIntegralEquiv_iff {ι κ : Type*} {f : (ι → ℝ) →ᵃ[ℝ] (κ → ℝ)}
    {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)} :
    IsIntegralEquiv f P Q ↔
      Set.BijOn f P Q ∧
        Set.BijOn f (Set.range (intCast (ι := ι)) ∩ (affineSpan ℝ P : Set (ι → ℝ)))
          (Set.range (intCast (ι := κ)) ∩ (affineSpan ℝ Q : Set (κ → ℝ))) := Iff.rfl

/-- Two subsets $P \subseteq \mathbb{R}^\iota$ and $Q \subseteq \mathbb{R}^\kappa$ are integrally
equivalent if there exists an affine map witnessing `PaperLib.LatticePolytope.IsIntegralEquiv`. -/
@[expose] def IntegrallyEquivalent {ι κ : Type*} (P : Set (ι → ℝ)) (Q : Set (κ → ℝ)) : Prop :=
  ∃ f : (ι → ℝ) →ᵃ[ℝ] (κ → ℝ), IsIntegralEquiv f P Q

/-- Definitional characterization of `PaperLib.LatticePolytope.IntegrallyEquivalent`. -/
theorem integrallyEquivalent_def {ι κ : Type*} (P : Set (ι → ℝ)) (Q : Set (κ → ℝ)) :
    IntegrallyEquivalent P Q = ∃ f : (ι → ℝ) →ᵃ[ℝ] (κ → ℝ), IsIntegralEquiv f P Q := rfl

/-- Equivalence characterization of `PaperLib.LatticePolytope.IntegrallyEquivalent`. -/
@[grind =] lemma integrallyEquivalent_iff {ι κ : Type*}
    {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)} :
    IntegrallyEquivalent P Q ↔ ∃ f : (ι → ℝ) →ᵃ[ℝ] (κ → ℝ), IsIntegralEquiv f P Q := Iff.rfl

/-- The identity affine map is an integral equivalence from any set $P$ to itself. -/
theorem IsIntegralEquiv.refl {ι : Type*} (P : Set (ι → ℝ)) :
    IsIntegralEquiv (AffineMap.id ℝ (ι → ℝ)) P P :=
  ⟨Set.bijOn_id P, Set.bijOn_id _⟩

/-- Integral equivalence is closed under composition of affine maps. -/
theorem IsIntegralEquiv.comp {ι κ μ : Type*} {f : (ι → ℝ) →ᵃ[ℝ] (κ → ℝ)}
    {g : (κ → ℝ) →ᵃ[ℝ] (μ → ℝ)} {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)} {R : Set (μ → ℝ)}
    (hg : IsIntegralEquiv g Q R) (hf : IsIntegralEquiv f P Q) :
    IsIntegralEquiv (g.comp f) P R :=
  ⟨hg.1.comp hf.1, hg.2.comp hf.2⟩

/-- `PaperLib.LatticePolytope.IntegrallyEquivalent` is reflexive. -/
theorem IntegrallyEquivalent.refl {ι : Type*} (P : Set (ι → ℝ)) :
    IntegrallyEquivalent P P :=
  ⟨AffineMap.id ℝ (ι → ℝ), IsIntegralEquiv.refl P⟩

/-- `PaperLib.LatticePolytope.IntegrallyEquivalent` is transitive. -/
theorem IntegrallyEquivalent.trans {ι κ μ : Type*} {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)}
    {R : Set (μ → ℝ)} (hPQ : IntegrallyEquivalent P Q) (hQR : IntegrallyEquivalent Q R) :
    IntegrallyEquivalent P R := by
  rcases hPQ with ⟨f, hf⟩
  rcases hQR with ⟨g, hg⟩
  exact ⟨g.comp f, hg.comp hf⟩

private lemma exists_pos_smul_eq_sub_of_mem_vectorSpan {ι : Type*} {P : Set (ι → ℝ)}
    (hconv : Convex ℝ P) {v : ι → ℝ} (hv : v ∈ vectorSpan ℝ P) :
    v = 0 ∨ ∃ r : ℝ, 0 < r ∧ ∃ x ∈ P, ∃ y ∈ P, v = r • (x - y) := by
  rw [vectorSpan_def] at hv
  induction hv using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨x, hx, y, hy, rfl⟩
    exact Or.inr ⟨1, zero_lt_one, x, hx, y, hy, by simp⟩
  | zero => exact Or.inl rfl
  | add u₁ u₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with rfl | ⟨r₁, hr₁, x₁, hx₁, y₁, hy₁, rfl⟩
    · simpa using ih₂
    · rcases ih₂ with rfl | ⟨r₂, hr₂, x₂, hx₂, y₂, hy₂, rfl⟩
      · exact Or.inr ⟨r₁, hr₁, x₁, hx₁, y₁, hy₁, by simp⟩
      · have hsum : 0 < r₁ + r₂ := add_pos hr₁ hr₂
        let t₁ : ℝ := r₁ / (r₁ + r₂)
        let t₂ : ℝ := r₂ / (r₁ + r₂)
        have ht₁ : 0 ≤ t₁ := div_nonneg hr₁.le hsum.le
        have ht₂ : 0 ≤ t₂ := div_nonneg hr₂.le hsum.le
        have ht : t₁ + t₂ = 1 := by
          dsimp only [t₁, t₂]
          rw [← add_div, div_self hsum.ne']
        refine Or.inr ⟨r₁ + r₂, hsum, t₁ • x₁ + t₂ • x₂, hconv hx₁ hx₂ ht₁ ht₂ ht,
          t₁ • y₁ + t₂ • y₂, hconv hy₁ hy₂ ht₁ ht₂ ht, ?_⟩
        funext i
        dsimp only [t₁, t₂, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [hsum.ne']
        ring
  | smul c u _ ih =>
    rcases ih with rfl | ⟨r, hr, x, hx, y, hy, rfl⟩
    · exact Or.inl (smul_zero c)
    · rcases lt_trichotomy c 0 with hc | rfl | hc
      · refine Or.inr ⟨(-c) * r, mul_pos (neg_pos.mpr hc) hr, y, hy, x, hx, ?_⟩
        funext i
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
      · exact Or.inl (zero_smul ℝ _)
      · refine Or.inr ⟨c * r, mul_pos hc hr, x, hx, y, hy, ?_⟩
        rw [smul_smul]

private lemma linear_eq_zero_of_convex_injOn {ι κ : Type*} {f : (ι → ℝ) →ᵃ[ℝ] (κ → ℝ)}
    {P : Set (ι → ℝ)} (hconv : Convex ℝ P) (hinj : Set.InjOn f P)
    {v : ι → ℝ} (hv : v ∈ vectorSpan ℝ P) (hfv : f.linear v = 0) : v = 0 := by
  rcases exists_pos_smul_eq_sub_of_mem_vectorSpan hconv hv with rfl | ⟨r, hr, x, hx, y, hy, rfl⟩
  · rfl
  · rw [map_smul, smul_eq_zero] at hfv
    have hsub : f.linear (x - y) = 0 := hfv.resolve_left hr.ne'
    have hfx : f x - f y = 0 := by
      have h := f.linear_apply_vsub x y
      simp only [vsub_eq_sub] at h ⊢
      exact h.symm.trans hsub
    have hxy : x = y := hinj hx hy (sub_eq_zero.mp hfx)
    rw [hxy, sub_self, smul_zero]

/-- If an affine map $f$ is injective on a convex set $P \subseteq \mathbb{R}^\iota$, then $f$ is
injective on the entire affine span $\mathrm{aff}(P)$. -/
theorem injOn_affineSpan_of_convex_injOn {ι κ : Type*} {f : (ι → ℝ) →ᵃ[ℝ] (κ → ℝ)}
    {P : Set (ι → ℝ)} (hconv : Convex ℝ P) (hinj : Set.InjOn f P) :
    Set.InjOn f (affineSpan ℝ P : Set (ι → ℝ)) := by
  intro x hx y hy hxy
  have hmem : x - y ∈ vectorSpan ℝ P := by
    have h := AffineSubspace.vsub_mem_direction hx hy
    simpa only [direction_affineSpan, vsub_eq_sub] using h
  have hlin : f.linear (x - y) = 0 := by
    have h := f.linear_apply_vsub x y
    simp only [vsub_eq_sub] at h
    rw [h, hxy, sub_self]
  exact sub_eq_zero.mp (linear_eq_zero_of_convex_injOn hconv hinj hmem hlin)

private lemma affineSpan_image_eq_of_bijOn {ι κ : Type*} {f : (ι → ℝ) →ᵃ[ℝ] (κ → ℝ)}
    {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)} (hf : Set.BijOn f P Q) :
    f '' (affineSpan ℝ P : Set (ι → ℝ)) = (affineSpan ℝ Q : Set (κ → ℝ)) := by
  have himg : f '' P = Q := hf.image_eq
  have hmap := AffineSubspace.map_span f P
  rw [himg] at hmap
  exact congrArg SetLike.coe hmap

private lemma map_vectorSpan_eq_of_bijOn {ι κ : Type*} {f : (ι → ℝ) →ᵃ[ℝ] (κ → ℝ)}
    {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)} (hf : Set.BijOn f P Q) :
    Submodule.map f.linear (vectorSpan ℝ P) = vectorSpan ℝ Q := by
  rw [← hf.image_eq, AffineMap.map_vectorSpan]

private lemma exists_affine_leftInv_on_affineSpan {ι κ : Type*} {f : (ι → ℝ) →ᵃ[ℝ] (κ → ℝ)}
    {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)} (hconv : Convex ℝ P) (hf : Set.BijOn f P Q) :
    ∃ g : (κ → ℝ) →ᵃ[ℝ] (ι → ℝ),
      (∀ x ∈ (affineSpan ℝ P : Set (ι → ℝ)), g (f x) = x) ∧
        (∀ y ∈ (affineSpan ℝ Q : Set (κ → ℝ)),
          f (g y) = y ∧ g y ∈ (affineSpan ℝ P : Set (ι → ℝ))) := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · have hQ : Q = ∅ := by simpa using hf.image_eq.symm
    subst hQ
    exact ⟨AffineMap.const ℝ (κ → ℝ) (0 : ι → ℝ), fun _ hx ↦ by simp at hx,
      fun _ hy ↦ by simp at hy⟩
  · let V : Submodule ℝ (ι → ℝ) := vectorSpan ℝ P
    let W : Submodule ℝ (κ → ℝ) := vectorSpan ℝ Q
    have hVW : Submodule.map f.linear V = W := map_vectorSpan_eq_of_bijOn hf
    let phi : V →ₗ[ℝ] W :=
      { toFun := fun v ↦ ⟨f.linear v.val, hVW ▸ Submodule.mem_map_of_mem v.property⟩
        map_add' := fun u v ↦ Subtype.ext (map_add f.linear u.val v.val)
        map_smul' := fun r v ↦ Subtype.ext (map_smul f.linear r v.val) }
    have hphi_inj : Function.Injective phi := fun u v huv ↦ by
      apply Subtype.ext
      have hsub : f.linear (u.val - v.val) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact congrArg Subtype.val huv
      exact sub_eq_zero.mp (linear_eq_zero_of_convex_injOn hconv hf.injOn
          (V.sub_mem u.property v.property) hsub)
    have hphi_surj : Function.Surjective phi := fun w ↦ by
      have hw : w.val ∈ Submodule.map f.linear V := hVW.symm ▸ w.property
      rcases Submodule.mem_map.mp hw with ⟨v, hv, hfv⟩
      exact ⟨⟨v, hv⟩, Subtype.ext hfv⟩
    let e : V ≃ₗ[ℝ] W := LinearEquiv.ofBijective phi ⟨hphi_inj, hphi_surj⟩
    obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
    let L : (κ → ℝ) →ₗ[ℝ] (ι → ℝ) :=
      (V.subtype.comp e.symm.toLinearMap).comp (W.projectionOnto W' hW')
    have hL_apply : ∀ w : W, L w.val = (e.symm w).val := fun w ↦ by
      simp only [L, LinearMap.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_toLinearMap]
      rw [Submodule.projectionOnto_apply_left]
    have hL_lin : ∀ v : ι → ℝ, v ∈ V → L (f.linear v) = v := fun v hv ↦ by
      have hmem : f.linear v ∈ W := hVW ▸ Submodule.mem_map_of_mem hv
      have h1 := hL_apply ⟨f.linear v, hmem⟩
      have h2 : e ⟨v, hv⟩ = ⟨f.linear v, hmem⟩ := rfl
      rw [← h2, LinearEquiv.symm_apply_apply] at h1
      exact h1
    let g : (κ → ℝ) →ᵃ[ℝ] (ι → ℝ) :=
      { toFun := fun y ↦ L (y - f x₀) + x₀
        linear := L
        map_vadd' := fun p v ↦ by
          simp only [vadd_eq_add]
          rw [show (v + p) - f x₀ = v + (p - f x₀) by abel, map_add]
          abel }
    have hleft : ∀ x ∈ (affineSpan ℝ P : Set (ι → ℝ)), g (f x) = x := by
      intro x hx
      have hv : x - x₀ ∈ V := by
        have h := AffineSubspace.vsub_mem_direction hx (subset_affineSpan ℝ P hx₀)
        simpa only [direction_affineSpan, vsub_eq_sub] using h
      have hsub : f x - f x₀ = f.linear (x - x₀) := by
        simpa only [vsub_eq_sub] using (f.linear_apply_vsub x x₀).symm
      change L (f x - f x₀) + x₀ = x
      rw [hsub, hL_lin _ hv, sub_add_cancel]
    refine ⟨g, hleft, fun y hy ↦ ?_⟩
    have hy' : y ∈ f '' (affineSpan ℝ P : Set (ι → ℝ)) := by
      rwa [affineSpan_image_eq_of_bijOn hf]
    rcases hy' with ⟨x, hx, rfl⟩
    rw [hleft x hx]
    exact ⟨rfl, hx⟩

/-- Symmetry of `PaperLib.LatticePolytope.IsIntegralEquiv` for convex sets: if $P$ is convex and
$f$ is an integral equivalence from $P$ to $Q$, then there exists an affine map
$g : \mathbb{R}^\kappa \to \mathbb{R}^\iota$ that is an integral equivalence from $Q$ to $P$ and
satisfies $g(f(x)) = x$ on $\mathrm{aff}(P)$ and $f(g(y)) = y$ on $\mathrm{aff}(Q)$. -/
theorem IsIntegralEquiv.symm {ι κ : Type*} {f : (ι → ℝ) →ᵃ[ℝ] (κ → ℝ)}
    {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)} (hconv : Convex ℝ P) (hf : IsIntegralEquiv f P Q) :
    ∃ g : (κ → ℝ) →ᵃ[ℝ] (ι → ℝ),
      IsIntegralEquiv g Q P ∧
        (∀ x ∈ (affineSpan ℝ P : Set (ι → ℝ)), g (f x) = x) ∧
        (∀ y ∈ (affineSpan ℝ Q : Set (κ → ℝ)), f (g y) = y) := by
  obtain ⟨g, hgf, hfg⟩ := exists_affine_leftInv_on_affineSpan hconv hf.1
  have hQ_bij : Set.BijOn g Q P := by
    refine ⟨fun y hy ↦ ?_, fun y₁ hy₁ y₂ hy₂ h ↦ ?_, fun x hx ↦ ?_⟩
    · rcases hf.1.surjOn hy with ⟨x, hx, rfl⟩
      rwa [hgf x (subset_affineSpan ℝ P hx)]
    · have h1 := (hfg y₁ (subset_affineSpan ℝ Q hy₁)).1
      have h2 := (hfg y₂ (subset_affineSpan ℝ Q hy₂)).1
      rw [← h1, ← h2, h]
    · exact ⟨f x, hf.1.mapsTo hx, hgf x (subset_affineSpan ℝ P hx)⟩
  have hlat_bij : Set.BijOn g (Set.range (intCast (ι := κ)) ∩ (affineSpan ℝ Q : Set (κ → ℝ)))
      (Set.range (intCast (ι := ι)) ∩ (affineSpan ℝ P : Set (ι → ℝ))) := by
    refine ⟨fun y hy ↦ ?_, fun y₁ hy₁ y₂ hy₂ h ↦ ?_, fun x hx ↦ ?_⟩
    · rcases hf.2.surjOn hy with ⟨x, hx, rfl⟩
      rwa [hgf x hx.2]
    · have h1 := (hfg y₁ hy₁.2).1
      have h2 := (hfg y₂ hy₂.2).1
      rw [← h1, ← h2, h]
    · exact ⟨f x, hf.2.mapsTo hx, hgf x hx.2⟩
  exact ⟨g, ⟨hQ_bij, hlat_bij⟩, hgf, fun y hy ↦ (hfg y hy).1⟩

/-- Symmetry of `PaperLib.LatticePolytope.IntegrallyEquivalent` for convex sets. -/
theorem IntegrallyEquivalent.symm {ι κ : Type*} {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)}
    (hconv : Convex ℝ P) (h : IntegrallyEquivalent P Q) : IntegrallyEquivalent Q P := by
  rcases h with ⟨f, hf⟩
  obtain ⟨g, hg, _, _⟩ := hf.symm hconv
  exact ⟨g, hg⟩

/-- Integral equivalence preserves affine dimension on convex sets. -/
theorem IsIntegralEquiv.affineDim_eq {ι κ : Type*} {f : (ι → ℝ) →ᵃ[ℝ] (κ → ℝ)}
    {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)} (hconv : Convex ℝ P) (hf : IsIntegralEquiv f P Q) :
    affineDim P = affineDim Q := by
  have hmap : Submodule.map f.linear (vectorSpan ℝ P) = vectorSpan ℝ Q :=
    map_vectorSpan_eq_of_bijOn hf.1
  let phi : (vectorSpan ℝ P) →ₗ[ℝ] (κ → ℝ) := f.linear.comp (vectorSpan ℝ P).subtype
  have hphi_inj : Function.Injective phi := fun u v huv ↦ by
    apply Subtype.ext
    have hsub : f.linear (u.val - v.val) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact huv
    exact sub_eq_zero.mp
      (linear_eq_zero_of_convex_injOn hconv hf.1.injOn
          ((vectorSpan ℝ P).sub_mem u.property v.property) hsub)
  have hrange : LinearMap.range phi = vectorSpan ℝ Q := by
    rw [← hmap]
    ext w
    simp only [phi, LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype,
      Submodule.mem_map, Subtype.exists, exists_prop]
  rw [affineDim_def, affineDim_def, ← hrange]
  exact (LinearMap.finrank_range_of_inj hphi_inj).symm

/-- Mutual affine retracts between subsets $P$ and $Q$ that preserve integer lattice points in the
respective affine spans define an integral equivalence. -/
theorem isIntegralEquiv_of_affine_retract {ι κ : Type*}
    {f : (ι → ℝ) →ᵃ[ℝ] (κ → ℝ)} {g : (κ → ℝ) →ᵃ[ℝ] (ι → ℝ)}
    {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)}
    (hPQ : ∀ x ∈ P, f x ∈ Q ∧ g (f x) = x)
    (hQP : ∀ y ∈ Q, g y ∈ P ∧ f (g y) = y)
    (hf_lat : ∀ z : ι → ℤ, intCast z ∈ (affineSpan ℝ P : Set (ι → ℝ)) →
      ∃ w : κ → ℤ, f (intCast z) = intCast w)
    (hg_lat : ∀ w : κ → ℤ, intCast w ∈ (affineSpan ℝ Q : Set (κ → ℝ)) →
      ∃ z : ι → ℤ, g (intCast w) = intCast z) :
    IsIntegralEquiv f P Q := by
  have hbijP : Set.BijOn f P Q :=
    ⟨fun x hx ↦ (hPQ x hx).1,
     fun x₁ hx₁ x₂ hx₂ h ↦ by rw [← (hPQ x₁ hx₁).2, ← (hPQ x₂ hx₂).2, h],
     fun y hy ↦ ⟨g y, (hQP y hy).1, (hQP y hy).2⟩⟩
  have hgf_aff : Set.EqOn (g.comp f) (AffineMap.id ℝ (ι → ℝ)) (affineSpan ℝ P : Set (ι → ℝ)) :=
    AffineMap.eqOn_affineSpan fun x hx ↦ (hPQ x hx).2
  have hfg_aff : Set.EqOn (f.comp g) (AffineMap.id ℝ (κ → ℝ)) (affineSpan ℝ Q : Set (κ → ℝ)) :=
    AffineMap.eqOn_affineSpan fun y hy ↦ (hQP y hy).2
  have hf_aff_img : f '' (affineSpan ℝ P : Set (ι → ℝ)) = (affineSpan ℝ Q : Set (κ → ℝ)) :=
    affineSpan_image_eq_of_bijOn hbijP
  have hg_aff_img : g '' (affineSpan ℝ Q : Set (κ → ℝ)) = (affineSpan ℝ P : Set (ι → ℝ)) := by
    have hbijQ : Set.BijOn g Q P :=
      ⟨fun y hy ↦ (hQP y hy).1,
       fun y₁ hy₁ y₂ hy₂ h ↦ by rw [← (hQP y₁ hy₁).2, ← (hQP y₂ hy₂).2, h],
       fun x hx ↦ ⟨f x, (hPQ x hx).1, (hPQ x hx).2⟩⟩
    exact affineSpan_image_eq_of_bijOn hbijQ
  refine ⟨hbijP, ⟨?_, ?_, ?_⟩⟩
  · rintro x ⟨⟨z, rfl⟩, hx⟩
    obtain ⟨w, hw⟩ := hf_lat z hx
    refine ⟨⟨w, hw.symm⟩, ?_⟩
    rw [← hf_aff_img]
    exact ⟨intCast z, hx, rfl⟩
  · intro x₁ hx₁ x₂ hx₂ h
    have h1 : g (f x₁) = x₁ := hgf_aff hx₁.2
    have h2 : g (f x₂) = x₂ := hgf_aff hx₂.2
    rw [← h1, ← h2, h]
  · rintro y ⟨⟨w, rfl⟩, hy⟩
    obtain ⟨z, hz⟩ := hg_lat w hy
    have hgy_aff : g (intCast w) ∈ (affineSpan ℝ P : Set (ι → ℝ)) := by
      rw [← hg_aff_img]
      exact ⟨intCast w, hy, rfl⟩
    exact ⟨g (intCast w), ⟨⟨z, hz.symm⟩, hgy_aff⟩, hfg_aff hy⟩

/-- Every unimodular affine equivalence $f : \mathbb{R}^\iota \simeq_{\mathrm{aff}}
\mathbb{R}^\kappa$ induces an integral equivalence from any subset $P$ to $f(P)$. -/
theorem isIntegralEquiv_of_isUnimodularAffineEquiv {ι κ : Type*} {f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ)}
    (hf : IsUnimodularAffineEquiv f) (P : Set (ι → ℝ)) :
    IsIntegralEquiv f.toAffineMap P (f '' P) := by
  have hbijP : Set.BijOn f.toAffineMap P (f '' P) := f.injective.injOn.bijOn_image
  have haff : f.toAffineMap '' (affineSpan ℝ P : Set (ι → ℝ)) =
      (affineSpan ℝ (f '' P) : Set (κ → ℝ)) :=
    affineSpan_image_eq_of_bijOn hbijP
  refine ⟨hbijP, ⟨?_, f.injective.injOn, ?_⟩⟩
  · rintro x ⟨⟨z, rfl⟩, hx⟩
    obtain ⟨w, hw⟩ := hf.1 z
    refine ⟨⟨w, hw.symm⟩, ?_⟩
    rw [← haff]; exact ⟨intCast z, hx, rfl⟩
  · rintro y ⟨⟨w, rfl⟩, hy⟩
    rw [← haff] at hy
    rcases hy with ⟨x, hx, hfx⟩
    obtain ⟨z, hz⟩ := hf.2 w
    have hx_eq : x = intCast z := by
      have h1 : f x = intCast w := hfx
      rw [← hz, ← h1, AffineEquiv.symm_apply_apply]
    exact ⟨x, ⟨⟨z, hx_eq.symm⟩, hx⟩, hfx⟩

/-- Translation by an integer vector $v \in \mathbb{Z}^\iota$ is an integral equivalence from $P$
to the translated set $P + \mathrm{intCast}(v)$. -/
theorem isIntegralEquiv_of_int_translation {ι : Type*} (v : ι → ℤ) (P : Set (ι → ℝ)) :
    IsIntegralEquiv (AffineEquiv.constVAdd ℝ (ι → ℝ) (intCast v)).toAffineMap P
      ((fun x ↦ x + intCast v) '' P) := by
  let f : (ι → ℝ) ≃ᵃ[ℝ] (ι → ℝ) := AffineEquiv.constVAdd ℝ (ι → ℝ) (intCast v)
  have hf_unim : IsUnimodularAffineEquiv f :=
    ⟨fun z ↦ ⟨z + v, by simp only [f, AffineEquiv.constVAdd_apply, vadd_eq_add, intCast_add,
        add_comm]⟩,
     fun w ↦ ⟨w - v, by
        rw [intCast_sub]
        simp only [f, AffineEquiv.constVAdd_symm, AffineEquiv.constVAdd_apply, vadd_eq_add,
          sub_eq_add_neg, add_comm]⟩⟩
  have himg : (f '' P) = (fun x ↦ x + intCast v) '' P := by
    ext y; simp [f, add_comm]
  rw [← himg]
  exact isIntegralEquiv_of_isUnimodularAffineEquiv hf_unim P

private lemma affineMap_apply_eq_linear_add {ι κ : Type*} (f : (ι → ℝ) →ᵃ[ℝ] (κ → ℝ))
    (x : ι → ℝ) : f x = f.linear x + f 0 := by
  have h := f.linear_apply_vsub x 0
  simp only [vsub_eq_sub, sub_zero] at h
  exact sub_eq_iff_eq_add.mp h.symm

private lemma affine_dilation_mem_affineSpan {ι : Type*} {P : Set (ι → ℝ)} {q : ℕ}
    (hq : 1 ≤ q) {x : ι → ℝ} (hx : x ∈ (affineSpan ℝ P : Set (ι → ℝ)))
    {x₀ : ι → ℝ} (hx₀ : x₀ ∈ (affineSpan ℝ P : Set (ι → ℝ))) :
    (q : ℝ) • x - ((q - 1 : ℕ) : ℝ) • x₀ ∈ (affineSpan ℝ P : Set (ι → ℝ)) := by
  have hcast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub hq, Nat.cast_one]
  have hv : x - x₀ ∈ (affineSpan ℝ P).direction := by
    simpa only [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hx hx₀
  have hmem : ((q : ℝ) • (x - x₀)) +ᵥ x₀ ∈ affineSpan ℝ P :=
    AffineSubspace.vadd_mem_of_mem_direction ((affineSpan ℝ P).direction.smul_mem (q : ℝ) hv) hx₀
  have heq : ((q : ℝ) • (x - x₀)) +ᵥ x₀ = (q : ℝ) • x - ((q - 1 : ℕ) : ℝ) • x₀ := by
    rw [vadd_eq_add, hcast, smul_sub, sub_smul, one_smul]
    abel
  rwa [heq] at hmem

private lemma affineMap_dilation_eq {ι κ : Type*} (f : (ι → ℝ) →ᵃ[ℝ] (κ → ℝ))
    {q : ℕ} (hq : 1 ≤ q) (x x₀ : ι → ℝ) :
    f.linear ((q : ℝ) • x) + (q : ℝ) • f 0 =
      f ((q : ℝ) • x - ((q - 1 : ℕ) : ℝ) • x₀) + ((q - 1 : ℕ) : ℝ) • f x₀ := by
  have hcast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub hq, Nat.cast_one]
  rw [affineMap_apply_eq_linear_add f ((q : ℝ) • x - ((q - 1 : ℕ) : ℝ) • x₀),
    affineMap_apply_eq_linear_add f x₀, map_sub, map_smul, map_smul, smul_add, hcast,
    sub_smul, one_smul]
  rw [sub_smul, one_smul]
  abel

private lemma exists_intCast_dilation_of_isIntegralEquiv {ι κ : Type*}
    {f : (ι → ℝ) →ᵃ[ℝ] (κ → ℝ)} {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)}
    {q : ℕ} (hq : 1 ≤ q) {z₀ : ι → ℤ} {w₀ : κ → ℤ}
    (hz₀ : intCast z₀ ∈ (affineSpan ℝ P : Set (ι → ℝ))) (hw₀ : intCast w₀ = f (intCast z₀))
    (hf : IsIntegralEquiv f P Q) {z : ι → ℤ} (hz : z ∈ latticeSet P q) :
    ∃ w : κ → ℤ, intCast w = f.linear (intCast z) + (q : ℝ) • f 0 := by
  rcases hz with ⟨x, hx, hqx⟩
  have hqx' : (q : ℝ) • x = intCast z := hqx
  have hshift_aff : intCast (z - (q - 1) • z₀) ∈ (affineSpan ℝ P : Set (ι → ℝ)) := by
    rw [intCast_sub, intCast_smul_nat, ← hqx']
    exact affine_dilation_mem_affineSpan hq (subset_affineSpan ℝ P hx) hz₀
  rcases (hf.2.mapsTo ⟨⟨z - (q - 1) • z₀, rfl⟩, hshift_aff⟩).1 with ⟨w₁, hw₁⟩
  refine ⟨w₁ + (q - 1) • w₀, ?_⟩
  rw [intCast_add, intCast_smul_nat, hw₁, hw₀, intCast_sub, intCast_smul_nat, ← hqx']
  exact (affineMap_dilation_eq f hq x (intCast z₀)).symm

/-- Integral equivalence preserves the Ehrhart lattice-point count $\mathrm{ehr}_P(q)$ for every
nonempty convex set $P$ whose affine span contains at least one integer lattice point. -/
theorem IsIntegralEquiv.ehrCount_eq {ι κ : Type*} {f : (ι → ℝ) →ᵃ[ℝ] (κ → ℝ)}
    {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)}
    (hconv : Convex ℝ P) (hne : P.Nonempty)
    (hlat : ∃ z₀ : ι → ℤ, intCast z₀ ∈ (affineSpan ℝ P : Set (ι → ℝ)))
    (hf : IsIntegralEquiv f P Q) (q : ℕ) :
    ehrCount P q = ehrCount Q q := by
  have hQne : Q.Nonempty := let ⟨x, hx⟩ := hne; ⟨f x, hf.1.mapsTo hx⟩
  rcases Nat.eq_zero_or_pos q with rfl | hqpos
  · rw [ehrCount_zero hne, ehrCount_zero hQne]
  · obtain ⟨g, hg, hgf, hfg⟩ := hf.symm hconv
    rcases hlat with ⟨z₀, hz₀⟩
    have hf_z₀ := hf.2.mapsTo ⟨⟨z₀, rfl⟩, hz₀⟩
    rcases hf_z₀.1 with ⟨w₀, hw₀⟩
    have hw₀_aff : intCast w₀ ∈ (affineSpan ℝ Q : Set (κ → ℝ)) := hw₀ ▸ hf_z₀.2
    have hgw₀ : intCast z₀ = g (intCast w₀) := by rw [hw₀, hgf _ hz₀]
    have hmap : ∀ z ∈ latticeSet P q,
        ∃ w : κ → ℤ, intCast w = f.linear (intCast z) + (q : ℝ) • f 0 :=
      fun _ hz ↦ exists_intCast_dilation_of_isIntegralEquiv hqpos hz₀ hw₀ hf hz
    have hinv : ∀ w ∈ latticeSet Q q,
        ∃ z : ι → ℤ, intCast z = g.linear (intCast w) + (q : ℝ) • g 0 :=
      fun _ hw ↦ exists_intCast_dilation_of_isIntegralEquiv hqpos hw₀_aff hgw₀ hg hw
    let toQ : latticeSet P q → latticeSet Q q := fun z ↦
      ⟨(hmap z.val z.property).choose, by
        rcases z.property with ⟨x, hx, hqx⟩
        refine ⟨f x, hf.1.mapsTo hx, ?_⟩
        change (q : ℝ) • f x = intCast (hmap z.val z.property).choose
        rw [(hmap z.val z.property).choose_spec, affineMap_apply_eq_linear_add f x, smul_add, ←
            map_smul]
        exact congrArg (fun u ↦ f.linear u + (q : ℝ) • f 0) hqx⟩
    let toP : latticeSet Q q → latticeSet P q := fun w ↦
      ⟨(hinv w.val w.property).choose, by
        rcases w.property with ⟨y, hy, hqy⟩
        refine ⟨g y, hg.1.mapsTo hy, ?_⟩
        change (q : ℝ) • g y = intCast (hinv w.val w.property).choose
        rw [(hinv w.val w.property).choose_spec, affineMap_apply_eq_linear_add g y, smul_add, ←
            map_smul]
        exact congrArg (fun u ↦ g.linear u + (q : ℝ) • g 0) hqy⟩
    have heq : latticeSet P q ≃ latticeSet Q q :=
      { toFun := toQ, invFun := toP
        left_inv := fun z ↦ by
          apply Subtype.ext; apply intCast_injective
          rcases z.property with ⟨x, hx, hqx⟩
          have hqx' : (q : ℝ) • x = intCast z.val := hqx
          have h1 : intCast (toQ z).val = (q : ℝ) • f x := by
            change intCast (hmap z.val z.property).choose = (q : ℝ) • f x
            rw [(hmap z.val z.property).choose_spec, ← hqx', affineMap_apply_eq_linear_add f x,
              smul_add, map_smul]
          change intCast (hinv (toQ z).val (toQ z).property).choose = intCast z.val
          rw [(hinv (toQ z).val (toQ z).property).choose_spec, h1, map_smul, ← smul_add,
            ← affineMap_apply_eq_linear_add g (f x), hgf x (subset_affineSpan ℝ P hx), hqx']
        right_inv := fun w ↦ by
          apply Subtype.ext; apply intCast_injective
          rcases w.property with ⟨y, hy, hqy⟩
          have hqy' : (q : ℝ) • y = intCast w.val := hqy
          have h1 : intCast (toP w).val = (q : ℝ) • g y := by
            change intCast (hinv w.val w.property).choose = (q : ℝ) • g y
            rw [(hinv w.val w.property).choose_spec, ← hqy', affineMap_apply_eq_linear_add g y,
              smul_add, map_smul]
          change intCast (hmap (toP w).val (toP w).property).choose = intCast w.val
          rw [(hmap (toP w).val (toP w).property).choose_spec, h1, map_smul, ← smul_add,
            ← affineMap_apply_eq_linear_add f (g y), hfg y (subset_affineSpan ℝ Q hy), hqy'] }
    rw [ehrCount_def, ehrCount_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
      Nat.card_congr heq]

/-- Integral equivalence preserves the formal Ehrhart power series $\mathrm{Ehr}_P(X)$. -/
theorem IsIntegralEquiv.ehrhartSeries_eq {ι κ : Type*} {f : (ι → ℝ) →ᵃ[ℝ] (κ → ℝ)}
    {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)}
    (hconv : Convex ℝ P) (hne : P.Nonempty)
    (hlat : ∃ z₀ : ι → ℤ, intCast z₀ ∈ (affineSpan ℝ P : Set (ι → ℝ)))
    (hf : IsIntegralEquiv f P Q) :
    ehrhartSeries P = ehrhartSeries Q := by
  ext q
  rw [coeff_ehrhartSeries, coeff_ehrhartSeries, hf.ehrCount_eq hconv hne hlat q]

/-- Integral equivalence preserves the intrinsic $h^*$-polynomial $h^*(P; X)$. -/
theorem IsIntegralEquiv.hStarPoly_eq {ι κ : Type*} {f : (ι → ℝ) →ᵃ[ℝ] (κ → ℝ)}
    {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)}
    (hconv : Convex ℝ P) (hne : P.Nonempty)
    (hlat : ∃ z₀ : ι → ℤ, intCast z₀ ∈ (affineSpan ℝ P : Set (ι → ℝ)))
    (hf : IsIntegralEquiv f P Q) :
    hStarPoly P = hStarPoly Q := by
  rw [hStarPoly_def, hStarPoly_def, hf.affineDim_eq hconv, hStarPolyAt_def, hStarPolyAt_def,
    hf.ehrhartSeries_eq hconv hne hlat]

/-- Integral equivalence preserves `LatticePolytope.HasEhrhartRationalSeries`. -/
theorem IsIntegralEquiv.hasEhrhartRationalSeries_iff {ι κ : Type*} {f : (ι → ℝ) →ᵃ[ℝ] (κ → ℝ)}
    {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)}
    (hconv : Convex ℝ P) (hne : P.Nonempty)
    (hlat : ∃ z₀ : ι → ℤ, intCast z₀ ∈ (affineSpan ℝ P : Set (ι → ℝ)))
    (hf : IsIntegralEquiv f P Q) :
    HasEhrhartRationalSeries P ↔ HasEhrhartRationalSeries Q := by
  rw [_root_.LatticePolytope.hasEhrhartRationalSeries_iff,
    _root_.LatticePolytope.hasEhrhartRationalSeries_iff,
    hf.affineDim_eq hconv, hf.ehrhartSeries_eq hconv hne hlat, hf.hStarPoly_eq hconv hne hlat]

end IntegralEquiv

/-! ### Ehrhart polynomial, order polynomial, and normalized volume -/

section EhrhartAndOrderPoly

/-- The canonical Ehrhart polynomial of $P \subseteq \mathbb{R}^\iota$, reconstructed from its
intrinsic $h^*$-polynomial in the binomial basis `Polynomial.preHilbertPoly`. -/
@[expose] noncomputable def ehrhartPoly {ι : Type*} (P : Set (ι → ℝ)) : ℝ[X] :=
  ∑ j ∈ Finset.range (affineDim P + 1),
    Polynomial.C ((hStarPoly P).coeff j) * Polynomial.preHilbertPoly ℝ (affineDim P) j

/-- Definitional characterization of `PaperLib.LatticePolytope.ehrhartPoly`. -/
theorem ehrhartPoly_def {ι : Type*} (P : Set (ι → ℝ)) :
    ehrhartPoly P =
      ∑ j ∈ Finset.range (affineDim P + 1),
        Polynomial.C ((hStarPoly P).coeff j) * Polynomial.preHilbertPoly ℝ (affineDim P) j := rfl

/-- The natural degree of `PaperLib.LatticePolytope.ehrhartPoly P` is at most
$\dim_{\mathrm{aff}}(P)$. -/
theorem natDegree_ehrhartPoly_le {ι : Type*} (P : Set (ι → ℝ)) :
    (ehrhartPoly P).natDegree ≤ affineDim P := by
  rw [ehrhartPoly_def]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    (Polynomial.natDegree_preHilbertPoly ℝ (affineDim P) j).le

private lemma ehrCount_eq_sum_hStar_choose' {ι : Type*} {P : Set (ι → ℝ)}
    (hP : HasEhrhartRationalSeries P) (q : ℕ) :
    (ehrCount P q : ℝ) =
      ∑ j ∈ Finset.range (affineDim P + 1),
        (hStarPoly P).coeff j * ((q + affineDim P - j).choose (affineDim P) : ℝ) := by
  set d := affineDim P
  set h := hStarPoly P
  have hcoe : (h : PowerSeries ℝ) =
      ∑ j ∈ Finset.range (d + 1), PowerSeries.C (h.coeff j) * PowerSeries.X ^ j := by
    ext k; rw [Polynomial.coeff_coe, map_sum]
    by_cases hk : k < d + 1
    · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk.symm])
        (fun hmem ↦ absurd (Finset.mem_range.mpr hk) hmem)]; simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (natDegree_hStarPoly_le P) (by omega))]
      exact (Finset.sum_eq_zero fun j hj ↦ by
        have := Finset.mem_range.mp hj; simp [show k ≠ j by omega]).symm
  have hmul : ehrhartSeries P =
      (h : PowerSeries ℝ) * (PowerSeries.invOneSubPow ℝ (d + 1)).val := by
    calc
      ehrhartSeries P = ((PowerSeries.invOneSubPow ℝ (d + 1)).val *
          (1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1)) * ehrhartSeries P := by
        rw [← PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℝ (d + 1), Units.val_inv, one_mul]
      _ = (h : PowerSeries ℝ) * (PowerSeries.invOneSubPow ℝ (d + 1)).val := by
        rw [mul_assoc, hP, mul_comm]
  have hq := congrArg (PowerSeries.coeff q) hmul
  rw [coeff_ehrhartSeries, hcoe, Finset.sum_mul, map_sum] at hq
  rw [hq]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  split_ifs with hjq
  · rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk,
      show d + (q - j) = q + d - j by omega]
  · simp [Nat.choose_eq_zero_of_lt (show q + d - j < d by omega)]

/-- For any set $P \subseteq \mathbb{R}^\iota$ with a rational Ehrhart series, evaluating
`PaperLib.LatticePolytope.ehrhartPoly P` at $q \in \mathbb{N}$ yields $\mathrm{ehr}_P(q)$. -/
theorem eval_ehrhartPoly {ι : Type*} {P : Set (ι → ℝ)}
    (hP : HasEhrhartRationalSeries P) (q : ℕ) :
    (ehrhartPoly P).eval (q : ℝ) = (ehrCount P q : ℝ) := by
  rw [ehrhartPoly_def, Polynomial.eval_finsetSum, ehrCount_eq_sum_hStar_choose' hP q]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ affineDim P := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.preHilbertPoly_eq_choose_add_sub ℝ (affineDim P) (hjd.trans (Nat.le_add_left _ _))]

/-- Uniqueness of the Ehrhart polynomial: any real polynomial agreeing with $\mathrm{ehr}_P(q)$
at all natural numbers $q \in \mathbb{N}$ equals `PaperLib.LatticePolytope.ehrhartPoly P`. -/
theorem ehrhartPoly_unique {ι : Type*} {P : Set (ι → ℝ)}
    (hP : HasEhrhartRationalSeries P) {p : ℝ[X]}
    (hp : ∀ q : ℕ, p.eval (q : ℝ) = (ehrCount P q : ℝ)) :
    p = ehrhartPoly P := by
  refine Polynomial.eq_of_infinite_eval_eq p (ehrhartPoly P) ?_
  refine (Set.infinite_range_of_injective Nat.cast_injective).mono ?_
  rintro _ ⟨q, rfl⟩
  exact (hp q).trans (eval_ehrhartPoly hP q).symm

/-- Integral equivalence preserves `PaperLib.LatticePolytope.ehrhartPoly`. -/
theorem IsIntegralEquiv.ehrhartPoly_eq {ι κ : Type*} {f : (ι → ℝ) →ᵃ[ℝ] (κ → ℝ)}
    {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)}
    (hconv : Convex ℝ P) (hne : P.Nonempty)
    (hlat : ∃ z₀ : ι → ℤ, intCast z₀ ∈ (affineSpan ℝ P : Set (ι → ℝ)))
    (hf : IsIntegralEquiv f P Q) :
    ehrhartPoly P = ehrhartPoly Q := by
  rw [ehrhartPoly_def, ehrhartPoly_def, hf.affineDim_eq hconv, hf.hStarPoly_eq hconv hne hlat]

end EhrhartAndOrderPoly

end LatticePolytope

namespace Order

/-- The order-polynomial evaluation count $\omega_P(t) = |\mathrm{Hom}_{\le}(P, \mathrm{Fin}\, t)|$
of a preorder $P$. -/
@[expose] noncomputable def orderPolyVal (P : Type*) [Preorder P] (t : ℕ) : ℕ :=
  Nat.card (P →o Fin t)

/-- Definitional characterization of `PaperLib.Order.orderPolyVal`. -/
theorem orderPolyVal_def (P : Type*) [Preorder P] (t : ℕ) :
    orderPolyVal P t = Nat.card (P →o Fin t) := rfl

/-- Evaluation formula for `PaperLib.Order.orderPolyVal`. -/
@[simp, grind =] lemma orderPolyVal_apply (P : Type*) [Preorder P] (t : ℕ) :
    orderPolyVal P t = Nat.card (P →o Fin t) := rfl

/-- Stanley's order polynomial $\Omega_P(X) \in \mathbb{R}[X]$ of a type $P$ equipped with $\le$,
defined as the shifted Ehrhart polynomial $L_{\mathcal{O}(P)}(X - 1)$. -/
@[expose] noncomputable def orderPoly (P : Type*) [LE P] : ℝ[X] :=
  (LatticePolytope.ehrhartPoly (orderPolytope P)).comp (Polynomial.X - 1)

/-- Definitional characterization of `PaperLib.Order.orderPoly`. -/
theorem orderPoly_def (P : Type*) [LE P] :
    orderPoly P =
      (LatticePolytope.ehrhartPoly (orderPolytope P)).comp (Polynomial.X - 1) := rfl

/-- For every finite partial order $P$ and every positive integer $t \ge 1$, evaluating Stanley's
order polynomial `PaperLib.Order.orderPoly P` at $t$ yields `PaperLib.Order.orderPolyVal P t`. -/
theorem orderPoly_eval_nat (P : Type*) [PartialOrder P] [Finite P]
    (t : ℕ) (ht : 1 ≤ t) :
    (orderPoly P).eval (t : ℝ) = (orderPolyVal P t : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rw [orderPoly_def, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_one, Nat.cast_succ, add_sub_cancel_right,
    LatticePolytope.eval_ehrhartPoly (hasEhrhartRationalSeries_orderPolytope P) k,
    ehrCount_orderPolytope, orderPolytopeLatticeCount_eq_card_orderHom,
    orderPolyVal_def]

end Order

namespace LatticePolytope

section EhrhartAndOrderPoly

/-- Shift identity between the Ehrhart polynomial of $\mathcal{O}(P)$ and Stanley's order
polynomial $\Omega_P$: $L_{\mathcal{O}(P)}(X) = \Omega_P(X + 1)$. -/
theorem ehrhartPoly_orderPolytope (P : Type*) [LE P] :
    ehrhartPoly (orderPolytope P) = (Order.orderPoly P).comp (Polynomial.X + 1) := by
  rw [Order.orderPoly_def, Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.X_comp,
    Polynomial.one_comp, add_sub_cancel_right, Polynomial.comp_X]

/-- Pointwise evaluation shift: for every $t \in \mathbb{N}$,
$L_{\mathcal{O}(P)}(t) = \Omega_P(t + 1)$. -/
theorem eval_ehrhartPoly_orderPolytope (P : Type*) [LE P] (t : ℕ) :
    (ehrhartPoly (orderPolytope P)).eval (t : ℝ) =
      (Order.orderPoly P).eval ((t : ℝ) + 1) := by
  rw [ehrhartPoly_orderPolytope P, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]

/-- The Ehrhart-theoretic normalized volume of $P \subseteq \mathbb{R}^\iota$, defined as
$h^*(P; 1)$. -/
@[expose] noncomputable def ehrhartNormalizedVolume {ι : Type*} (P : Set (ι → ℝ)) : ℝ :=
  (hStarPoly P).eval 1

/-- Definitional characterization of `PaperLib.LatticePolytope.ehrhartNormalizedVolume`. -/
theorem ehrhartNormalizedVolume_def {ι : Type*} (P : Set (ι → ℝ)) :
    ehrhartNormalizedVolume P = (hStarPoly P).eval 1 := rfl

/-- The Ehrhart normalized volume $h^*(P; 1)$ equals $d!\,[X^d] L_P(X)$, where
$d = \dim_{\mathrm{aff}}(P)$. -/
theorem ehrhartNormalizedVolume_eq_factorial_mul_coeff {ι : Type*} (P : Set (ι → ℝ)) :
    ehrhartNormalizedVolume P =
      ((affineDim P).factorial : ℝ) * (ehrhartPoly P).coeff (affineDim P) := by
  set d := affineDim P
  have hdeg : (hStarPoly P).natDegree ≤ d := natDegree_hStarPoly_le P
  have heval : (hStarPoly P).eval 1 = ∑ j ∈ Finset.range (d + 1), (hStarPoly P).coeff j := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) 1]
    simp
  have hcoeff : (ehrhartPoly P).coeff d =
      ∑ j ∈ Finset.range (d + 1), (hStarPoly P).coeff j * (d.factorial : ℝ)⁻¹ := by
    rw [ehrhartPoly_def, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_preHilbertPoly_self]
  have hd_ne : (d.factorial : ℝ) ≠ 0 := by positivity
  rw [ehrhartNormalizedVolume_def, heval, hcoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  field_simp [hd_ne]

/-- Integral equivalence preserves `PaperLib.LatticePolytope.ehrhartNormalizedVolume`. -/
theorem IsIntegralEquiv.ehrhartNormalizedVolume_eq {ι κ : Type*} {f : (ι → ℝ) →ᵃ[ℝ] (κ → ℝ)}
    {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)}
    (hconv : Convex ℝ P) (hne : P.Nonempty)
    (hlat : ∃ z₀ : ι → ℤ, intCast z₀ ∈ (affineSpan ℝ P : Set (ι → ℝ)))
    (hf : IsIntegralEquiv f P Q) :
    ehrhartNormalizedVolume P = ehrhartNormalizedVolume Q := by
  rw [ehrhartNormalizedVolume_def, ehrhartNormalizedVolume_def, hf.hStarPoly_eq hconv hne hlat]

private def jordanHolderEquivLinearExtension (P : Type*) [PartialOrder P] [Fintype P]
    (ω : P ≃ Fin (Fintype.card P)) :
    jordanHolderSet P ω ≃ {e : Fin (Fintype.card P) ≃ P // e.IsLinearExtension} where
  toFun σ :=
    ⟨σ.val.trans ω.symm, by
      rw [Equiv.isLinearExtension_iff_strictMono_symm]
      intro i j hij
      exact mem_jordanHolderSet.mp σ.property hij⟩
  invFun e :=
    ⟨e.val.trans ω, mem_jordanHolderSet.mpr fun i j hij ↦ by
      have h := e.property.symm_lt_of_lt hij
      simpa using h⟩
  left_inv σ := by ext i; simp
  right_inv e := by ext i; simp

/-- The Ehrhart normalized volume of the order polytope $\mathcal{O}(P)$ of a finite partial order
$P$ equals the number of linear extensions $e(P)$. -/
theorem ehrhartNormalizedVolume_orderPolytope (P : Type*) [PartialOrder P] [Finite P] :
    ehrhartNormalizedVolume (orderPolytope P) = (linearExtensionCount P : ℝ) := by
  have := Fintype.ofFinite P
  rw [ehrhartNormalizedVolume_def, hStarPoly_orderPolytope,
    orderPolytopeHStarPoly_eq_posetEulerianPoly (isNaturalLabeling_naturalLabeling P),
    posetEulerianPoly_def, Polynomial.eval_finsetSum]
  have hsum : ∑ σ ∈ jordanHolderSet P (naturalLabeling P),
      (Polynomial.X ^ σ.descentCount : ℝ[X]).eval 1 =
      ((jordanHolderSet P (naturalLabeling P)).card : ℝ) := by
    simp
  rw [hsum, linearExtensionCount_eq_natCard,
    ← Nat.card_congr (jordanHolderEquivLinearExtension P (naturalLabeling P)),
    Nat.card_eq_fintype_card, Fintype.card_coe]

end EhrhartAndOrderPoly

/-! ### Geometric Lebesgue volume bridge for order polytopes -/

section LebesgueVolume

open MeasureTheory Set

private def openSimplex {P : Type*} {n : ℕ} (e : Fin n ≃ P) : Set (P → ℝ) :=
  {x | (∀ p, 0 < x p ∧ x p < 1) ∧ ∀ i j : Fin n, i < j → x (e i) < x (e j)}

private lemma openSimplex_subset_orderPolytope {P : Type*} [PartialOrder P] {n : ℕ}
    {e : Fin n ≃ P} (he : e.IsLinearExtension) :
    openSimplex e ⊆ orderPolytope P := by
  intro x hx
  refine ⟨fun p ↦ ⟨(hx.1 p).1.le, (hx.1 p).2.le⟩, fun p q hpq ↦ ?_⟩
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · exact le_rfl
  · have hidx : e.symm p < e.symm q := he.symm_lt_of_lt hlt
    have hlt' := hx.2 (e.symm p) (e.symm q) hidx
    simpa only [Equiv.apply_symm_apply] using hlt'.le

private lemma measurableSet_openSimplex {P : Type*} [Finite P] {n : ℕ} (e : Fin n ≃ P) :
    MeasurableSet (openSimplex e) := by
  have heq : openSimplex e =
      (⋂ p : P, {x : P → ℝ | x p ∈ Set.Ioo (0 : ℝ) 1}) ∩
        ⋂ i : Fin n, ⋂ j : Fin n, {x : P → ℝ | i < j → x (e i) < x (e j)} := by
    ext x
    simp only [openSimplex, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_Ioo]
  rw [heq]
  refine MeasurableSet.inter
    (MeasurableSet.iInter fun p ↦ measurableSet_Ioo.preimage (measurable_pi_apply p))
    (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_)
  by_cases hij : i < j
  · simp only [hij, forall_const]
    exact (isOpen_lt (continuous_apply (e i)) (continuous_apply (e j))).measurableSet
  · simp only [hij, IsEmpty.forall_iff, ofPred_true, MeasurableSet.univ]

private lemma disjoint_openSimplex {P : Type*} {n : ℕ} {e₁ e₂ : Fin n ≃ P} (hne : e₁ ≠ e₂) :
    Disjoint (openSimplex e₁) (openSimplex e₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hmono₁ : StrictMono (x ∘ e₁) := fun i j hij ↦ hx₁.2 i j hij
  have hmono₂ : StrictMono (x ∘ e₂) := fun i j hij ↦ hx₂.2 i j hij
  have hstrict : StrictMono (e₂.trans e₁.symm) := fun i j hij ↦ by
    have hlt : (x ∘ e₂) i < (x ∘ e₂) j := hmono₂ hij
    by_contra hge
    have hle : (e₂.trans e₁.symm) j ≤ (e₂.trans e₁.symm) i := not_lt.mp hge
    have hxe : (x ∘ e₁) ((e₂.trans e₁.symm) j) ≤ (x ∘ e₁) ((e₂.trans e₁.symm) i) :=
      hmono₁.monotone hle
    simp only [Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply] at hxe
    exact not_lt_of_ge hxe hlt
  let hord : Fin n ≃o Fin n :=
    (e₂.trans e₁.symm).toOrderIso hstrict.monotone (by
      intro a b hab
      by_contra hlt
      have hba := hstrict (lt_of_not_ge hlt)
      simp only [Equiv.apply_symm_apply] at hba
      exact not_lt_of_ge hab hba)
  have hsub : hord = OrderIso.refl (Fin n) := Subsingleton.elim _ _
  refine hne (Equiv.ext fun i ↦ ?_)
  have hi : hord i = i := congrArg (fun f : Fin n ≃o Fin n ↦ f i) hsub
  have hi' : e₁.symm (e₂ i) = i := hi
  exact e₁.eq_symm_apply.mp hi'.symm

private lemma measure_coord_eq_const_zero {P : Type*} [Fintype P] (p : P) (c : ℝ) :
    volume {x : P → ℝ | x p = c} = 0 := by
  classical
  let s : Set (P → ℝ) := {x : P → ℝ | x p = c}
  let v : P → ℝ := Pi.single (M := fun _ : P ↦ ℝ) p c
  have hv_self : v p = c := Pi.single_eq_same (M := fun _ : P ↦ ℝ) p c
  have hpre : (fun x : P → ℝ ↦ x + (-v)) ⁻¹' {x : P → ℝ | x p = 0} = s := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, Pi.add_apply, Pi.neg_apply, hv_self, s]
    exact sub_eq_zero
  let proj : (P → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ : P ↦ ℝ) p
  have hsub : {x : P → ℝ | x p = 0} = (LinearMap.ker proj : Set (P → ℝ)) := by
    ext x; rfl
  have hzero : volume {x : P → ℝ | x p = 0} = 0 := by
    rw [hsub]
    refine Measure.addHaar_submodule volume (LinearMap.ker proj) fun htop ↦ ?_
    have hmem : (Pi.single p (1 : ℝ) : P → ℝ) ∈ LinearMap.ker proj :=
      htop.symm ▸ Submodule.mem_top
    simp only [LinearMap.mem_ker, proj, LinearMap.proj_apply, Pi.single_eq_same,
      one_ne_zero] at hmem
  change volume s = 0
  rw [← hpre, measure_preimage_add_right]
  exact hzero

private lemma orderPolytope_ae_eq_iUnion_openSimplex (P : Type*) [PartialOrder P] [Fintype P] :
    orderPolytope P =ᵐ[volume]
      ⋃ e : {e : Fin (Fintype.card P) ≃ P // e.IsLinearExtension}, openSimplex e.val := by
  classical
  let U : Set (P → ℝ) :=
    ⋃ e : {e : Fin (Fintype.card P) ≃ P // e.IsLinearExtension}, openSimplex e.val
  have hU_sub : U ⊆ orderPolytope P :=
    Set.iUnion_subset fun e ↦ openSimplex_subset_orderPolytope e.property
  let B : Set (P → ℝ) :=
    (⋃ p : P, {x : P → ℝ | x p = 0}) ∪ (⋃ p : P, {x : P → ℝ | x p = 1}) ∪
      ⋃ p : P, ⋃ q : {q : P // p ≠ q}, {x : P → ℝ | x p = x q.val}
  have hB_zero : volume B = 0 := by
    refine measure_union_null (measure_union_null ?_ ?_) ?_
    · exact measure_iUnion_null fun p ↦ measure_coord_eq_const_zero p 0
    · exact measure_iUnion_null fun p ↦ measure_coord_eq_const_zero p 1
    · exact measure_iUnion_null fun p ↦ measure_iUnion_null fun q ↦
        MultipleZeta.measure_diag_eq_zero q.property
  have hdiff : orderPolytope P \ U ⊆ B := by
    intro x ⟨hxP, hxU⟩
    by_contra hxB
    have h0 : ∀ p, x p ≠ 0 := fun p h ↦ hxB (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨p, h⟩)))
    have h1 : ∀ p, x p ≠ 1 := fun p h ↦ hxB (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨p, h⟩)))
    have hdiag : ∀ p q, p ≠ q → x p ≠ x q := fun p q hpq h ↦
      hxB (Or.inr (Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨⟨q, hpq⟩, h⟩⟩))
    have hinj : Function.Injective x := fun p q hpq ↦ by by_contra hne; exact hdiag p q hne hpq
    let S : Finset ℝ := Finset.univ.image x
    have hScard : S.card = Fintype.card P := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    let emb : Fin (Fintype.card P) ↪o ℝ := S.orderEmbOfFin hScard
    have hx_mem : ∀ p : P, ∃ i : Fin (Fintype.card P), emb i = x p := fun p ↦ by
      rw [← Set.mem_range, Finset.range_orderEmbOfFin S hScard]
      exact Finset.mem_image_of_mem x (Finset.mem_univ p)
    have hemb_mem : ∀ i : Fin (Fintype.card P), ∃ p : P, x p = emb i := fun i ↦ by
      rcases Finset.mem_image.mp (Finset.orderEmbOfFin_mem S hScard i) with ⟨p, _, hp⟩
      exact ⟨p, hp⟩
    let e : Fin (Fintype.card P) ≃ P :=
      { toFun := fun i ↦ (hemb_mem i).choose, invFun := fun p ↦ (hx_mem p).choose
        left_inv := fun i ↦ emb.injective ((hx_mem _).choose_spec.trans (hemb_mem i).choose_spec)
        right_inv := fun p ↦ hinj ((hemb_mem _).choose_spec.trans (hx_mem p).choose_spec) }
    have hxe : ∀ i : Fin (Fintype.card P), x (e i) = emb i := fun i ↦ (hemb_mem i).choose_spec
    have he_lin : e.IsLinearExtension := fun i j hij ↦
      emb.le_iff_le.mp (by rw [← hxe i, ← hxe j]; exact hxP.2 hij)
    have hx_open : x ∈ openSimplex e :=
      ⟨fun p ↦ ⟨lt_of_le_of_ne (hxP.1 p).1 (h0 p).symm, lt_of_le_of_ne (hxP.1 p).2 (h1 p)⟩,
        fun i j hij ↦ by rw [hxe i, hxe j]; exact emb.strictMono hij⟩
    exact hxU (Set.mem_iUnion.mpr ⟨⟨e, he_lin⟩, hx_open⟩)
  exact ae_eq_set.mpr ⟨measure_mono_null hdiff hB_zero,
    measure_mono_null (sdiff_eq_empty.mpr hU_sub ▸ Set.Subset.rfl) measure_empty⟩

private lemma volume_openSimplex_eq_std {P : Type*} [Fintype P] {n : ℕ} (e : Fin n ≃ P) :
    volume (openSimplex e) = volume (openSimplex (Equiv.refl (Fin n))) := by
  let em : (Fin n → ℝ) ≃ᵐ (P → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : P ↦ ℝ) e
  have hmp : MeasurePreserving em volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : P ↦ ℝ) e
  have hem : ∀ (t : Fin n → ℝ) (i : Fin n), em t (e i) = t i :=
    Equiv.piCongrLeft_apply_apply (fun _ : P ↦ ℝ) e
  have hpre : em ⁻¹' openSimplex e = openSimplex (Equiv.refl (Fin n)) := by
    ext t
    simp only [mem_preimage, openSimplex, mem_ofPred_eq, Equiv.refl_apply]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ hem t i ▸ h1 (e i), fun i j hij ↦ ?_⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun p ↦ ?_, fun i j hij ↦ ?_⟩⟩
    · simpa only [hem] using h2 i j hij
    · obtain ⟨i, rfl⟩ := e.surjective p
      simpa only [hem] using h1 i
    · simpa only [hem] using h2 i j hij
  rw [← hpre, hmp.measure_preimage_emb em.measurableEmbedding]

private lemma volume_orderPolytope_eq_mul_std (P : Type*) [PartialOrder P] [Fintype P] :
    volume (orderPolytope P) =
      (linearExtensionCount P : ENNReal) *
        volume (openSimplex (Equiv.refl (Fin (Fintype.card P)))) := by
  classical
  set n := Fintype.card P
  have hvol_union : volume (orderPolytope P) =
      ∑ e : {e : Fin n ≃ P // e.IsLinearExtension}, volume (openSimplex e.val) := by
    rw [measure_congr (orderPolytope_ae_eq_iUnion_openSimplex P), measure_iUnion]
    · exact tsum_fintype _
    · exact fun _ _ hne ↦ disjoint_openSimplex (fun h ↦ hne (Subtype.ext h))
    · exact fun e ↦ measurableSet_openSimplex e.val
  rw [hvol_union]
  simp_rw [fun e : {e : Fin n ≃ P // e.IsLinearExtension} ↦ volume_openSimplex_eq_std e.val]
  rw [Finset.sum_const, Finset.card_univ, ← linearExtensionCount_eq_card, nsmul_eq_mul]

private lemma volume_stdOpenSimplex (n : ℕ) :
    (n.factorial : ℝ) * (volume (openSimplex (Equiv.refl (Fin n)))).toReal = 1 := by
  classical
  let po : PartialOrder (Fin n) :=
    { le := Eq, lt := fun _ _ ↦ False, le_refl := fun _ ↦ rfl, le_trans := fun _ _ _ ↦ Eq.trans
      lt_iff_le_not_ge := fun _ _ ↦ ⟨False.elim, fun ⟨h, hn⟩ ↦ hn h.symm⟩
      le_antisymm := fun _ _ h _ ↦ h }
  have hcube : @orderPolytope (Fin n) po.toLE =
      Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) := by
    ext x
    simp only [mem_orderPolytope, Set.mem_univ_pi, Set.mem_Icc]
    exact ⟨fun h i ↦ h.1 i, fun h ↦ ⟨h, fun _ _ hij ↦ hij ▸ le_rfl⟩⟩
  have hvol_cube : volume (@orderPolytope (Fin n) po.toLE) = 1 := by
    rw [hcube, volume_pi_pi]; simp
  have hle_cnt : @linearExtensionCount (Fin n) po.toPreorder _ = n.factorial := by
    rw [@linearExtensionCount_eq_factorial_iff (Fin n) po.toPreorder _ |>.mpr
      (fun _ _ h ↦ h), Nat.card_eq_fintype_card, Fintype.card_fin]
  have hvol := @volume_orderPolytope_eq_mul_std (Fin n) po _
  rw [hvol_cube, hle_cnt] at hvol
  have hstd_eq : volume (openSimplex (Equiv.refl (Fin (Fintype.card (Fin n))))) =
      volume (openSimplex (Equiv.refl (Fin n))) := by
    let e : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
    have hset : openSimplex (Equiv.refl (Fin (Fintype.card (Fin n)))) = openSimplex e := by
      ext x
      simp only [openSimplex, mem_ofPred_eq, Equiv.refl_apply]
      refine and_congr_right fun _ ↦ ⟨fun h i j hij ↦ h _ _ hij, fun h i j hij ↦ ?_⟩
      have h1 := h (e.symm i) (e.symm j) hij
      simpa only [Equiv.apply_symm_apply] using h1
    rw [hset]
    exact volume_openSimplex_eq_std e
  rw [hstd_eq] at hvol
  have htoReal := congrArg ENNReal.toReal hvol.symm
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one] at htoReal
  exact htoReal

/-- Geometric Lebesgue volume formula for order polytopes: for every finite partial order $P$,
$|P|!\,\mathrm{vol}(\mathcal{O}(P)) = e(P)$. -/
theorem factorial_mul_volume_orderPolytope (P : Type*) [PartialOrder P] [Fintype P] :
    ((Fintype.card P).factorial : ℝ) * (volume (orderPolytope P)).toReal =
      (linearExtensionCount P : ℝ) := by
  rw [volume_orderPolytope_eq_mul_std P, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    mul_left_comm, volume_stdOpenSimplex, mul_one]

end LebesgueVolume

/-! ### Concrete nontrivial witnesses -/

section Witnesses

/-- Concrete witness on the 2-element chain `Fin 2`: the Ehrhart normalized volume of its order
polytope equals $1$. -/
theorem ehrhartNormalizedVolume_orderPolytope_fin_two :
    ehrhartNormalizedVolume (orderPolytope (Fin 2)) = 1 := by
  rw [ehrhartNormalizedVolume_orderPolytope, linearExtensionCount_of_linearOrder,
    Nat.cast_one]

/-- Concrete witness on the 1-element chain `Fin 1`: the Ehrhart polynomial of its order polytope
$[0, 1]$ equals $X + 1$. -/
theorem ehrhartPoly_orderPolytope_fin_one :
    ehrhartPoly (orderPolytope (Fin 1)) = Polynomial.X + 1 := by
  refine (ehrhartPoly_unique (hasEhrhartRationalSeries_orderPolytope (Fin 1)) fun q ↦ ?_).symm
  rw [ehrCount_orderPolytope, orderPolytopeLatticeCount_eq_card_orderHom]
  have heq : (Fin 1 →o Fin (q + 1)) ≃ Fin (q + 1) :=
    { toFun := fun f ↦ f 0
      invFun := fun y ↦ ⟨fun _ ↦ y, fun _ _ _ ↦ le_rfl⟩
      left_inv := fun f ↦ DFunLike.ext _ _ fun i ↦ by rw [Fin.eq_zero i]; rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_fin]
  simp

/-- Concrete witness on the 2-element chain `Fin 2`: the Ehrhart polynomial of its 2-dimensional
order polytope $\{(x_0, x_1) \in [0, 1]^2 : x_0 \le x_1\}$ equals
$\frac{1}{2}(X + 1)(X + 2)$. -/
theorem ehrhartPoly_orderPolytope_fin_two :
    ehrhartPoly (orderPolytope (Fin 2)) =
      Polynomial.C (1 / 2 : ℝ) * (Polynomial.X + 1) * (Polynomial.X + 2) := by
  refine (ehrhartPoly_unique (hasEhrhartRationalSeries_orderPolytope (Fin 2)) fun q ↦ ?_).symm
  rw [ehrCount_orderPolytope, orderPolytopeLatticeCount_eq_sum_jordanHolderSet_choose
    isNaturalLabeling_refl_fin_two]
  have hjh : jordanHolderSet (Fin 2) (Equiv.refl (Fin 2)) = {1} := by
    ext σ; rw [mem_jordanHolderSet, Finset.mem_singleton]
    refine ⟨fun hσ ↦ Equiv.ext fun i ↦ ?_, fun h ↦ by subst h; exact fun _ _ hij ↦ hij⟩
    have hlt : (σ.symm 0 : ℕ) < (σ.symm 1 : ℕ) :=
      Fin.lt_def.mp (hσ (show (0 : Fin 2) < 1 by decide))
    have h0lt := (σ.symm 0).isLt; have h1lt := (σ.symm 1).isLt
    fin_cases i
    · exact ((Equiv.symm_apply_eq σ).mp (Fin.ext (by omega) : σ.symm 0 = 0)).symm
    · exact ((Equiv.symm_apply_eq σ).mp (Fin.ext (by omega) : σ.symm 1 = 1)).symm
  have hdiv : 2 ∣ (q + 2) * (q + 1) := by
    rcases Nat.even_or_odd q with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
    · exact ⟨(2 * k + 3) * (k + 1), by ring⟩
  rw [hjh, Finset.sum_singleton, show (1 : Equiv.Perm (Fin 2)).descentCount = 0 by decide,
    Nat.sub_zero, Nat.choose_two_right, show q + 2 - 1 = q + 1 by omega,
    Nat.cast_div hdiv (by norm_num : (2 : ℝ) ≠ 0)]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_ofNat]
  push_cast; ring

/-- Concrete witness on the diamond poset `Bool × Bool`: it has exactly $2$ linear extensions. -/
theorem linearExtensionCount_bool_prod_bool :
    linearExtensionCount (Bool × Bool) = 2 := by
  let e : Bool ≃o Fin 2 :=
    { toFun := fun b ↦ bif b then 1 else 0
      invFun := fun i ↦ i = 1
      left_inv := fun b ↦ by cases b <;> decide
      right_inv := fun i ↦ by fin_cases i <;> decide
      map_rel_iff' := fun {a b} ↦ by cases a <;> cases b <;> decide }
  let e2 : Bool × Bool ≃o Fin 2 × Fin 2 :=
    { toFun := fun p ↦ (e p.1, e p.2)
      invFun := fun p ↦ (e.symm p.1, e.symm p.2)
      left_inv := fun p ↦ Prod.ext (e.symm_apply_apply p.1) (e.symm_apply_apply p.2)
      right_inv := fun p ↦ Prod.ext (e.apply_symm_apply p.1) (e.apply_symm_apply p.2)
      map_rel_iff' := fun {a b} ↦
        ⟨fun h ↦ ⟨e.le_iff_le.mp h.1, e.le_iff_le.mp h.2⟩,
         fun h ↦ ⟨e.le_iff_le.mpr h.1, e.le_iff_le.mpr h.2⟩⟩ }
  rw [e2.linearExtensionCount_eq]
  exact linearExtensionCount_fin_two_prod

/-- Concrete witness on the diamond poset `Bool × Bool`: the Ehrhart normalized volume of its
order polytope equals $2$. -/
theorem ehrhartNormalizedVolume_orderPolytope_bool_prod_bool :
    ehrhartNormalizedVolume (orderPolytope (Bool × Bool)) = 2 := by
  rw [ehrhartNormalizedVolume_orderPolytope, linearExtensionCount_bool_prod_bool, Nat.cast_ofNat]

/-- Positive non-vacuity witness for `PaperLib.LatticePolytope.IntegrallyEquivalent`: the order
polytope of `Fin 2` is integrally equivalent to its translate by $(1, 1)$. -/
theorem integrallyEquivalent_orderPolytope_fin_two_translate :
    IntegrallyEquivalent (orderPolytope (Fin 2))
      ((fun x ↦ x + intCast (fun _ : Fin 2 ↦ (1 : ℤ))) '' orderPolytope (Fin 2)) :=
  ⟨_, isIntegralEquiv_of_int_translation (fun _ : Fin 2 ↦ (1 : ℤ)) (orderPolytope (Fin 2))⟩

/-- Negative non-tautology witness for `PaperLib.LatticePolytope.IntegrallyEquivalent`: the order
polytopes of `Fin 2` and `Bool × Bool` are not integrally equivalent because their affine dimensions
differ ($2 \ne 4$). -/
theorem not_integrallyEquivalent_orderPolytope_fin_two_bool_prod_bool :
    ¬ IntegrallyEquivalent (orderPolytope (Fin 2)) (orderPolytope (Bool × Bool)) := by
  rintro ⟨f, hf⟩
  have hdim := hf.affineDim_eq (convex_orderPolytope (Fin 2))
  rw [affineDim_orderPolytope, affineDim_orderPolytope] at hdim
  norm_num at hdim

end Witnesses

end LatticePolytope

end PaperLib
