/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.AlgebraicGeometry.Toric.PolygonCurveBertini.ToricCurve
public import PaperLib.AlgebraicGeometry.Toric.NormalSeparated
public import Mathlib.AlgebraicGeometry.ValuativeCriterion

import Mathlib.RingTheory.Valuation.ValuationRing
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.Geometry.Convex.Cone.Alternative
import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Separation
import TauCeti.Geometry.Toric.Algebraic.FaceLocalization

/-!
# Properness of Complete Toric Varieties and Closed Subschemes

This module establishes the valuative criterion of properness and properness for complete toric
varieties `X_Φ` of arbitrary lattice dimension and their closed subschemes, together with general
algebraic building blocks over an arbitrary commutative base ring `k`:

1. **Dense-torus coordinate and quotient equivalences (`monoidAlgebraBotEquiv`,
   `monoidAlgebraBotQuotEquiv`, `botChartQuotEquiv`)**: over an arbitrary commutative ring `k` and
   integral lattice `i : N →+ V`, the monoid algebra of the dual semigroup of `⊥` is canonically
   `k`-isomorphic to `AddMonoidAlgebra k (N →+ ℤ)`, inducing quotient equivalences for arbitrary
   ideals and specializing to `chartQuotRing Φ f ⟨⊥, hbot⟩`.
2. **Valuation-ring lifting on complete fans (`exists_cone_monoidAlgebra_factor_valuationRing`)**:
   over an arbitrary commutative ring `k`, any valuation-ring fraction-field point of a complete
   fan `Φ` landing minimally on a cone `ρ` extends along a face inclusion `ρ ≤ σ` in `Φ`.
3. **Properness of complete toric varieties and closed subschemes**:
   `valuativeCriterion_existence_completeFan`, `valuativeCriterion_completeFan`,
   `isProper_completeFan`, `valuativeCriterion_comp_of_isClosedImmersion`,
   `isProper_subscheme_completeFan`, and `valuativeCriterion_subscheme_completeFan`.
4. **Toric curve corollary (`valuativeCriterion_toricCurve`)**: every closed toric curve
   `(toricCurveIdealSheaf Φ hne f).subscheme` inside a complete planar toric surface `X_Φ`
   satisfies the valuative criterion of properness over `Spec ℂ`.

## Main definitions
- `PaperLib.AlgebraicGeometry.monoidAlgebraBotEquiv`: `k`-algebra equivalence
  `MonoidAlgebra k (Multiplicative (dualSemigroup hi ⊥)) ≃ₐ[k] AddMonoidAlgebra k (N →+ ℤ)`.
- `PaperLib.AlgebraicGeometry.monoidAlgebraBotQuotEquiv`: `k`-algebra quotient equivalence for an
  arbitrary ideal `I : Ideal (AddMonoidAlgebra k (N →+ ℤ))`.
- `PaperLib.AlgebraicGeometry.botChartQuotEquiv`: `ℂ`-algebra equivalence
  `chartQuotRing Φ f ⟨⊥, hbot⟩ ≃ₐ[ℂ] (AddMonoidAlgebra ℂ (Fin 2 → ℤ) ⧸ Ideal.span {f})`.

## Main results
- `PaperLib.AlgebraicGeometry.exists_cone_monoidAlgebra_factor_valuationRing`: valuation-ring
  lifting theorem for complete fans over an arbitrary commutative ring `k`.
- `PaperLib.AlgebraicGeometry.valuativeCriterion_completeFan`,
  `PaperLib.AlgebraicGeometry.isProper_completeFan`: valuative criterion and properness of complete
  toric varieties `Φ.algebraicRealizationStructureMap` in arbitrary lattice dimension.
- `PaperLib.AlgebraicGeometry.valuativeCriterion_comp_of_isClosedImmersion`: stability of
  `ValuativeCriterion` under precomposition with a closed immersion over an arbitrary base scheme.
- `PaperLib.AlgebraicGeometry.isProper_subscheme_completeFan`,
  `PaperLib.AlgebraicGeometry.valuativeCriterion_subscheme_completeFan`: properness and valuative
  criterion for arbitrary closed subschemes of complete toric varieties.
- `PaperLib.AlgebraicGeometry.valuativeCriterion_toricCurve`: `ValuativeCriterion` for
  `(toricCurveIdealSheaf Φ hne f).subscheme ↘ Spec ℂ` whenever `Φ` is complete.

## References
* D. A. Cox, J. B. Little, and H. K. Schenck, *Toric Varieties*, Graduate Studies in Mathematics
  **124**, AMS, 2011, Theorems 3.1.19 and 3.4.6, Section 10.5.
* W. Fulton, *Introduction to Toric Varieties*, Annals of Mathematics Studies **131**, Princeton
  University Press, 1993, Section 2.4.
* Stacks Project, Tag `0BX5`.
-/

public section

open AlgebraicGeometry CategoryTheory Multiplicative TauCeti.Toric
open scoped Pointwise

namespace PaperLib.AlgebraicGeometry

/-! ### 1. Dense-Torus Coordinate and Quotient Equivalences -/

section DenseTorusEquiv

/-- Canonical `k`-algebra equivalence identifying the monoid algebra on `dualSemigroup hi ⊥` with
the Laurent polynomial ring `AddMonoidAlgebra k (N →+ ℤ)` over an arbitrary commutative ring `k`
and integral lattice `i : N →+ V`. -/
noncomputable def monoidAlgebraBotEquiv (k : Type*) [CommRing k]
    {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
    (hi : IsIntegralLattice i) :
    MonoidAlgebra k (Multiplicative (dualSemigroup hi (⊥ : PointedCone ℝ V))) ≃ₐ[k]
      AddMonoidAlgebra k (N →+ ℤ) :=
  (AddMonoidAlgebra.toMultiplicativeAlgEquiv k k
    (dualSemigroup hi (⊥ : PointedCone ℝ V))).symm.trans
    (AddMonoidAlgebra.domCongr k k (denseTorusDualEquiv hi))

/-- Evaluating `monoidAlgebraBotEquiv` on a single monomial. -/
@[simp] theorem monoidAlgebraBotEquiv_single (k : Type*) [CommRing k]
    {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
    (hi : IsIntegralLattice i) (m : dualSemigroup hi (⊥ : PointedCone ℝ V)) (a : k) :
    monoidAlgebraBotEquiv k hi (MonoidAlgebra.single (ofAdd m) a) =
      AddMonoidAlgebra.single (m : N →+ ℤ) a := by
  rw [monoidAlgebraBotEquiv, AlgEquiv.trans_apply,
    (AddMonoidAlgebra.toMultiplicativeAlgEquiv k k
      (dualSemigroup hi (⊥ : PointedCone ℝ V))).symm_apply_eq.2
      (AddMonoidAlgebra.toMultiplicativeAlgEquiv_single m a).symm,
    AddMonoidAlgebra.domCongr_single, denseTorusDualEquiv_apply]

/-- Canonical `k`-algebra equivalence between the quotient of the monoid algebra on
`dualSemigroup hi ⊥` by the contracted ideal `I.comap (monoidAlgebraBotEquiv k hi)` and
`AddMonoidAlgebra k (N →+ ℤ) ⧸ I`. -/
noncomputable def monoidAlgebraBotQuotEquiv (k : Type*) [CommRing k]
    {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
    (hi : IsIntegralLattice i) (I : Ideal (AddMonoidAlgebra k (N →+ ℤ))) :
    (MonoidAlgebra k (Multiplicative (dualSemigroup hi (⊥ : PointedCone ℝ V))) ⧸
      I.comap (monoidAlgebraBotEquiv k hi).toAlgHom.toRingHom) ≃ₐ[k]
      (AddMonoidAlgebra k (N →+ ℤ) ⧸ I) :=
  Ideal.quotientEquivAlg _ _ (monoidAlgebraBotEquiv k hi)
    (Ideal.map_comap_of_surjective _ (monoidAlgebraBotEquiv k hi).surjective _).symm

/-- The chart quotient ring on `⊥` is `ℂ`-isomorphic to `ℂ[ℤ²] ⧸ (f)`. -/
noncomputable def botChartQuotEquiv
    (Φ : Fan ((Int.castAddHom ℝ).compLeft (Fin 2)))
    (hbot_mem : (⊥ : PointedCone ℝ (Fin 2 → ℝ)) ∈ Φ.cones)
    (f : AddMonoidAlgebra ℂ (Fin 2 → ℤ)) :
    chartQuotRing Φ f ⟨⊥, hbot_mem⟩ ≃ₐ[ℂ]
      (AddMonoidAlgebra ℂ (Fin 2 → ℤ) ⧸ Ideal.span {f}) := by
  let σbot : Φ.cones := ⟨⊥, hbot_mem⟩
  have hface_id : faceToLaurentAlgHom Φ.lattice (Φ.isToricCone σbot.property).salient.bot_isFaceOf =
      (laurentToBotCoordRing Φ.lattice).symm.toAlgHom := by
    apply AlgHom.ext
    intro x
    induction x using MonoidAlgebra.induction_on with
    | of g =>
      rw [MonoidAlgebra.of_apply, ← ofAdd_toAdd g, faceToLaurentAlgHom_single]
      symm
      change (laurentToBotCoordRing Φ.lattice).symm (MonoidAlgebra.single (ofAdd g.toAdd) 1) = _
      rw [(laurentToBotCoordRing Φ.lattice).symm_apply_eq, laurentToBotCoordRing_single,
        planarCharEquiv.apply_symm_apply]
      congr 2; apply Subtype.ext
      change (g.toAdd : (Fin 2 → ℤ) →+ ℤ) =
        ((denseTorusDualEquiv Φ.lattice).symm (g.toAdd : (Fin 2 → ℤ) →+ ℤ) : _)
      rw [← denseTorusDualEquiv_apply Φ.lattice, ← denseTorusDualEquiv_apply Φ.lattice,
        (denseTorusDualEquiv Φ.lattice).apply_symm_apply]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | smul r a ha => rw [map_smul, map_smul, ha]
  refine (Ideal.quotientEquivAlgOfEq ℂ (by
    rw [hface_id]
    ext x
    rfl)).trans
    (Ideal.quotientEquivAlg _ _ (laurentToBotCoordRing Φ.lattice).symm
      (Ideal.map_comap_of_surjective _ (laurentToBotCoordRing Φ.lattice).symm.surjective _).symm)

end DenseTorusEquiv

/-! ### 2. Valuation-Ring Lifting for Complete Toric Fans -/

section CompleteFanValuation

private lemma exists_mem_dualSemigroup_apply_lt_zero {N : Type} {V : Type*}
    [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
    (hi : IsIntegralLattice i) {σ : PointedCone ℝ V} (hσ : IsLatticeRational i σ)
    {n₀ : N} (hn₀ : i n₀ ∉ σ) :
    ∃ μ ∈ dualSemigroup hi σ, μ n₀ < 0 := by
  classical
  have := hi.free; have := hi.finite
  obtain ⟨s, rfl⟩ := isLatticeRational_iff.mp hσ
  obtain ⟨x, μ, hsum, hμ, hpos⟩ :=
    TauCeti.exists_nat_sum_nsmul_eq_zero_and_forall_coeff_add_dual_pos
      (Option.elim · (-n₀) (fun a : s ↦ (a : N)))
  have hμs : ∀ a ∈ s, 0 ≤ μ a := fun a ha ↦ by simpa using hμ (some ⟨a, ha⟩)
  have hx0 : x none = 0 := by
    by_contra hne
    have hp : (0 : ℝ) < (x none : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
    have h1 : x none • n₀ = ∑ a : s, x (some a) • (a : N) := by
      simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, smul_neg] at hsum
      exact neg_add_eq_zero.mp hsum
    have heq : (x none : ℝ) • i n₀ = ∑ a : s, (x (some a) : ℝ) • i (a : N) := by
      simpa only [Nat.cast_smul_eq_nsmul, map_nsmul, map_sum] using congrArg i h1
    have hmem : (x none : ℝ) • i n₀ ∈ PointedCone.hull ℝ (i '' (s : Set N)) := by
      rw [heq]
      exact Submodule.sum_mem _ fun a _ ↦ PointedCone.smul_mem _ (Nat.cast_nonneg _)
        (PointedCone.subset_hull (Set.mem_image_of_mem i a.property))
    exact hn₀ ((PointedCone.smul_mem_iff _ hp).mp hmem)
  refine ⟨μ, (mem_dualSemigroup_hull_image hi s μ).mpr hμs, ?_⟩
  have hp : 0 < -μ n₀ := by simpa [hx0] using hpos none
  omega

private lemma exists_cone_of_isComplete_forall_combination_mem
    {N : Type} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
    {Φ : Fan i} (hΦ : Φ.IsComplete) (ρ : Φ.cones)
    [Fintype {σ : Φ.cones // ρ.val ≤ σ.val}]
    (P : ∀ σ : Φ.cones, ρ.val ≤ σ.val → dualSemigroup Φ.lattice σ.val → Prop)
    (hP_perp : ∀ (σ : Φ.cones) (hρσ : ρ.val ≤ σ.val)
      (m : dualSemigroup Φ.lattice σ.val), ¬ P σ hρσ m →
        (m : N →+ ℤ) ∈ conePerpSubgroup Φ.lattice ρ.val)
    (hP_no_comb : ∀ (mS : ∀ s : {σ : Φ.cones // ρ.val ≤ σ.val},
        dualSemigroup Φ.lattice s.val.val),
      (∀ s, ¬ P s.val s.property (mS s)) →
      ∀ c : {σ : Φ.cones // ρ.val ≤ σ.val} → ℕ,
        ∑ s, c s • (mS s : N →+ ℤ) = 0 → c = 0) :
    ∃ (σ : Φ.cones) (hρσ : ρ.val ≤ σ.val),
      ∀ m : dualSemigroup Φ.lattice σ.val, P σ hρσ m := by
  classical
  by_contra! hbad
  let S := {σ : Φ.cones // ρ.val ≤ σ.val}
  choose mS hmS using fun s : S ↦ hbad s.val s.property
  have hm_perp : ∀ s : S, (mS s : N →+ ℤ) ∈ conePerpSubgroup Φ.lattice ρ.val :=
    fun s ↦ hP_perp s.val s.property (mS s) (hmS s)
  obtain ⟨sρ, hsρ⟩ := isLatticeRational_iff.mp (Φ.isToricCone ρ.property).rational
  let n₀ : N := ∑ a ∈ sρ, a
  have hn₀_mem : i n₀ ∈ ρ.val := by
    rw [hsρ]; change i (∑ a ∈ sρ, a) ∈ PointedCone.hull ℝ (i '' (sρ : Set N)); rw [map_sum]
    exact Submodule.sum_mem _ fun a ha ↦ PointedCone.subset_hull (Set.mem_image_of_mem i ha)
  have hn₀_le : ∀ σ' : Φ.cones, i n₀ ∈ σ'.val → ρ.val ≤ σ'.val := by
    intro σ' hn₀'
    have hface : (ρ.val ⊓ σ'.val).IsFaceOf ρ.val := Φ.inf_isFaceOf_left ρ.property σ'.property
    have hsum_mem : ∑ a : sρ, (1 : ℝ) • i (a : N) ∈ ρ.val ⊓ σ'.val := by
      have heq : ∑ a : sρ, (1 : ℝ) • i (a : N) = i n₀ := by
        simpa [n₀, map_sum] using Finset.sum_attach sρ fun a ↦ i a
      exact heq ▸ ⟨hn₀_mem, hn₀'⟩
    rw [hsρ, PointedCone.hull, Submodule.span_le]; rintro _ ⟨a, ha, rfl⟩
    exact (hface.mem_of_sum_smul_mem
      (fun b : sρ ↦ hsρ ▸ PointedCone.subset_hull (Set.mem_image_of_mem i b.property))
      (fun _ ↦ zero_le_one) hsum_mem ⟨a, ha⟩ zero_lt_one).2
  have := Φ.lattice.free
  have := Φ.lattice.finite
  let B := Module.Free.chooseBasis ℤ N
  let ιB := Module.Free.ChooseBasisIndex ℤ N
  let _ : Fintype ιB := Fintype.ofFinite ιB
  let A : S → (ιB → ℤ) := fun s b ↦ (mS s : N →+ ℤ) (B b)
  obtain ⟨x, φ, hsum, _, hpos⟩ :=
    TauCeti.exists_nat_sum_nsmul_eq_zero_and_forall_coeff_add_dual_pos A
  have hx_zero : x = 0 := by
    refine hP_no_comb mS hmS x ?_
    ext n
    have hsum_b : ∀ b : ιB, ∑ s : S, (x s : ℤ) * (mS s : N →+ ℤ) (B b) = 0 := fun b ↦ by
      simpa [A, nsmul_eq_mul] using congrFun hsum b
    have hlin (s : S) :
        (mS s : N →+ ℤ) n = ∑ b : ιB, B.repr n b * (mS s : N →+ ℤ) (B b) := by
      have hn : ∑ b : ιB, B.repr n b • B b = n := by simp
      conv_lhs => rw [← hn, map_sum]
      simp_rw [map_zsmul, zsmul_eq_mul, Int.cast_id]
    have h0 : (∑ s : S, x s • (mS s : N →+ ℤ)) n =
        ∑ s : S, (x s : ℤ) * (mS s : N →+ ℤ) n := by simp
    rw [h0, AddMonoidHom.zero_apply]
    simp_rw [hlin, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      ∑ b : ιB, ∑ s : S, (x s : ℤ) * (B.repr n b * (mS s : N →+ ℤ) (B b))
          = ∑ b : ιB, B.repr n b * ∑ s : S, (x s : ℤ) * (mS s : N →+ ℤ) (B b) := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ ↦ ?_; ring
      _ = 0 := by simp [hsum_b]
  let z : N := -∑ b : ιB, φ (Pi.single b 1) • B b
  have hz_neg : ∀ s : S, (mS s : N →+ ℤ) z < 0 := by
    intro s
    have hxs : x s = 0 := congrFun hx_zero s
    have hp := hpos s; rw [hxs, Nat.cast_zero, zero_add] at hp
    have hφA : φ (A s) = -(mS s : N →+ ℤ) z := by
      have hexp : A s = ∑ b : ιB, ((mS s : N →+ ℤ) (B b)) • Pi.single b (1 : ℤ) := by
        ext b; simp [A, Pi.single_apply]
      have hmz : -(mS s : N →+ ℤ) z =
          ∑ b : ιB, (mS s : N →+ ℤ) (B b) * φ (Pi.single b 1) := by
        simp [z, map_sum, map_zsmul, mul_comm]
      rw [hexp, map_sum, hmz]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [map_zsmul, smul_eq_mul]
    omega
  let Bad := {σ' : Φ.cones // ¬ ρ.val ≤ σ'.val}
  have : Fintype Bad := Fintype.ofFinite Bad
  choose μB hμB_mem hμB_neg using fun b : Bad ↦
    exists_mem_dualSemigroup_apply_lt_zero Φ.lattice (Φ.isToricCone b.val.property).rational
      (fun hn ↦ b.property (hn₀_le b.val hn))
  let M : ℕ := ∑ b : Bad, ((μB b z).natAbs + 1)
  obtain ⟨σ, hσ_mem, hp_σ⟩ := Φ.isComplete_iff.1 hΦ (i (M • n₀ + z))
  have hρσ : ρ.val ≤ σ := by
    by_contra hnot
    let b : Bad := ⟨⟨σ, hσ_mem⟩, hnot⟩
    have hle_M : (μB b z).natAbs + 1 ≤ M :=
      Finset.single_le_sum (f := fun b' : Bad ↦ (μB b' z).natAbs + 1)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ b)
    have hval_nonneg := (mem_dualSemigroup Φ.lattice (μB b)).mp (hμB_mem b) hp_σ
    rw [Φ.lattice.realCharacter_apply] at hval_nonneg
    have hint_nonneg : 0 ≤ (μB b) (M • n₀ + z) := by exact_mod_cast hval_nonneg
    rw [map_add, map_nsmul, nsmul_eq_mul] at hint_nonneg
    have h1 : μB b n₀ ≤ -1 := by have := hμB_neg b; omega
    have h2 : μB b z ≤ (μB b z).natAbs := Int.le_natAbs
    have h3 : (M : ℤ) * μB b n₀ ≤ -(M : ℤ) := by
      have : (0 : ℤ) ≤ M := Nat.cast_nonneg M; nlinarith
    omega
  let s₀ : S := ⟨⟨σ, hσ_mem⟩, hρσ⟩
  have hval_nonneg := (mem_dualSemigroup Φ.lattice (mS s₀ : N →+ ℤ)).mp (mS s₀).property hp_σ
  rw [Φ.lattice.realCharacter_apply] at hval_nonneg
  have hint_nonneg : 0 ≤ (mS s₀ : N →+ ℤ) (M • n₀ + z) := by exact_mod_cast hval_nonneg
  have hm_n0 : (mS s₀ : N →+ ℤ) n₀ = 0 := by
    have hr := (mem_conePerpSubgroup_iff.mp (hm_perp s₀)) (i n₀) hn₀_mem
    rw [Φ.lattice.realCharacter_apply] at hr; exact_mod_cast hr
  rw [map_add, map_nsmul, nsmul_eq_mul, hm_n0, mul_zero, zero_add] at hint_nonneg
  exact (hz_neg s₀).not_ge hint_nonneg

/-- **Algebraic valuation-ring lifting for complete toric fans**: over an arbitrary commutative
base ring `k` and valuation ring `R` with fraction field `K`, any `k`-algebra homomorphism
`φK : k[(ρ^∨ ∩ M)] →ₐ[k] K` whose nonvanishing characters are units on `ρ` lifts along some face
inclusion `ρ ≤ σ` in the complete fan `Φ` to a `k`-algebra homomorphism `ψR : k[(σ^∨ ∩ M)] →ₐ[k] R`.
-/
theorem exists_cone_monoidAlgebra_factor_valuationRing
    {k R K : Type*} [CommRing k] [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] [ValuationRing R]
    [Algebra k R] [Algebra k K]
    {N : Type} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
    {Φ : Fan i} (hΦ : Φ.IsComplete) (ρ : Φ.cones)
    (φK : MonoidAlgebra k (Multiplicative (dualSemigroup Φ.lattice ρ.val)) →ₐ[k] K)
    (hφK_perp : ∀ m : dualSemigroup Φ.lattice ρ.val,
      φK (MonoidAlgebra.single (ofAdd m) 1) ≠ 0 →
        (m : N →+ ℤ) ∈ conePerpSubgroup Φ.lattice ρ.val) :
    ∃ (σ : Φ.cones) (hρσ : ρ.val ≤ σ.val)
      (ψR : MonoidAlgebra k (Multiplicative (dualSemigroup Φ.lattice σ.val)) →ₐ[k] R),
      ∀ m : dualSemigroup Φ.lattice σ.val,
        algebraMap R K (ψR (MonoidAlgebra.single (ofAdd m) 1)) =
          φK (MonoidAlgebra.single (ofAdd ⟨(m : N →+ ℤ),
            dualSemigroup_anti Φ.lattice hρσ m.property⟩) 1) := by
  classical
  let _ : Fintype Φ.cones := Fintype.ofFinite Φ.cones
  let P : ∀ σ : Φ.cones, ρ.val ≤ σ.val → dualSemigroup Φ.lattice σ.val → Prop :=
    fun σ hρσ m ↦
      φK (MonoidAlgebra.single (ofAdd ⟨(m : N →+ ℤ),
        dualSemigroup_anti Φ.lattice hρσ m.property⟩) 1) ∈ Set.range (algebraMap R K)
  have hP_perp : ∀ (σ : Φ.cones) (hρσ : ρ.val ≤ σ.val)
      (m : dualSemigroup Φ.lattice σ.val), ¬ P σ hρσ m →
        (m : N →+ ℤ) ∈ conePerpSubgroup Φ.lattice ρ.val :=
    fun σ hρσ m hnot ↦ hφK_perp ⟨(m : N →+ ℤ), dualSemigroup_anti Φ.lattice hρσ m.property⟩
      fun h0 ↦ hnot ⟨0, by simp [h0]⟩
  let Idx := {σ : Φ.cones // ρ.val ≤ σ.val}
  let _ : Fintype Idx := Fintype.ofFinite Idx
  have hP_no_comb : ∀ (mS : ∀ s : Idx, dualSemigroup Φ.lattice s.val.val),
      (∀ s, ¬ P s.val s.property (mS s)) →
      ∀ c : Idx → ℕ, ∑ s, c s • (mS s : N →+ ℤ) = 0 → c = 0 := by
    intro mS hmS c hcomb; by_contra hc_ne
    have hex : ∃ s₀ : Idx, 0 < c s₀ := by
      by_contra! hall; exact hc_ne (funext fun s ↦ Nat.eq_zero_of_le_zero (hall s))
    obtain ⟨s₀, hs₀⟩ := hex
    let u : Idx → K := fun s ↦ φK (MonoidAlgebra.single (ofAdd ⟨(mS s : N →+ ℤ),
      dualSemigroup_anti Φ.lattice s.property (mS s).property⟩) 1)
    have hu_notMem : ∀ s : Idx, u s ∉ Set.range (algebraMap R K) := hmS
    have hu_inv_mem : ∀ s : Idx, ∃ r : R, algebraMap R K r = (u s)⁻¹ ∧ ¬ IsUnit r := by
      intro s
      obtain ⟨a, b, hb, hub⟩ := IsFractionRing.div_surjective (A := R) (u s)
      have hb0 : algebraMap R K b ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
      have ha0 : algebraMap R K a ≠ 0 := fun h0 ↦ hu_notMem s ⟨0, by simp [← hub, h0]⟩
      obtain ⟨r, har | hbr⟩ := ValuationRing.cond a b
      · have hr_eq : algebraMap R K r = (u s)⁻¹ := by
          have hmul : algebraMap R K a * algebraMap R K r = algebraMap R K b := by
            rw [← map_mul, har]
          rw [← hub, inv_div]; exact (eq_div_iff ha0).mpr (by rw [mul_comm, hmul])
        refine ⟨r, hr_eq, fun ⟨ur, hur⟩ ↦ hu_notMem s ⟨↑ur⁻¹, ?_⟩⟩
        have hmul : algebraMap R K (↑ur * ↑ur⁻¹) = 1 := by simp
        rw [map_mul, hur, hr_eq] at hmul
        exact (inv_eq_of_mul_eq_one_right hmul).symm.trans (inv_inv (u s))
      · exfalso; refine hu_notMem s ⟨r, ?_⟩
        have hmul : algebraMap R K b * algebraMap R K r = algebraMap R K a := by
          rw [← map_mul, hbr]
        rw [← hub]; exact (eq_div_iff hb0).mpr (by rw [mul_comm, hmul])
    choose rS hrS_eq hrS_nonunit using hu_inv_mem
    have hprod_u : ∏ s : Idx, u s ^ c s = 1 := by
      have hsingle_prod : (∏ s : Idx,
          (MonoidAlgebra.single (ofAdd (⟨(mS s : N →+ ℤ),
            dualSemigroup_anti Φ.lattice s.property
                (mS s).property⟩ : dualSemigroup Φ.lattice ρ.val))
              (1 : k)) ^ c s) = 1 := by
        have hpow : ∀ s : Idx,
            (MonoidAlgebra.single (ofAdd (⟨(mS s : N →+ ℤ),
              dualSemigroup_anti Φ.lattice s.property
                  (mS s).property⟩ : dualSemigroup Φ.lattice ρ.val))
                (1 : k)) ^ c s =
            MonoidAlgebra.single (ofAdd (c s • (⟨(mS s : N →+ ℤ),
              dualSemigroup_anti Φ.lattice s.property (mS s).property⟩ :
                dualSemigroup Φ.lattice ρ.val))) 1 :=
          fun s ↦ by rw [MonoidAlgebra.single_pow, one_pow, ofAdd_nsmul]
        simp_rw [hpow, MonoidAlgebra.prod_single, Finset.prod_const_one, ← ofAdd_sum]
        have hsum0 : (∑ s : Idx, c s • (⟨(mS s : N →+ ℤ),
            dualSemigroup_anti Φ.lattice s.property (mS s).property⟩ :
              dualSemigroup Φ.lattice ρ.val)) = 0 := by
          apply Subtype.ext
          simpa using hcomb
        rw [hsum0, ofAdd_zero]
        rfl
      have hmp := map_prod φK (fun s : Idx ↦
        (MonoidAlgebra.single (ofAdd (⟨(mS s : N →+ ℤ),
          dualSemigroup_anti Φ.lattice s.property (mS s).property⟩ : dualSemigroup Φ.lattice ρ.val))
            (1 : k)) ^ c s) Finset.univ
      simpa only [map_pow, hsingle_prod, map_one] using hmp.symm
    have hu_ne : ∀ s : Idx, u s ≠ 0 := fun s h0 ↦ hu_notMem s ⟨0, by simp [h0]⟩
    have hone_K : algebraMap R K (∏ s, rS s ^ c s) = 1 := by
      rw [map_prod]; simp_rw [map_pow, hrS_eq]
      calc
        ∏ s : Idx, (u s)⁻¹ ^ c s = (∏ s : Idx, u s ^ c s)⁻¹ := by
          rw [← Finset.prod_inv_distrib]; simp_rw [inv_pow]
        _ = 1 := by rw [hprod_u, inv_one]
    have hone_R : ∏ s : Idx, rS s ^ c s = 1 :=
      FaithfulSMul.algebraMap_injective R K (by simpa using hone_K)
    have hunit_prod : IsUnit (∏ s : Idx, rS s ^ c s) := by rw [hone_R]; exact isUnit_one
    have hunit_pow : IsUnit (rS s₀ ^ c s₀) := IsUnit.prod_univ_iff.mp hunit_prod s₀
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hs₀.ne'
    rw [hk, pow_succ'] at hunit_pow
    exact hrS_nonunit s₀ (isUnit_of_mul_isUnit_left hunit_pow)
  obtain ⟨σ, hρσ, hσ_memR⟩ :=
    exists_cone_of_isComplete_forall_combination_mem hΦ ρ P hP_perp hP_no_comb
  have hinj : Function.Injective (algebraMap R K) := FaithfulSMul.algebraMap_injective R K
  choose gFun hgFun using fun m : dualSemigroup Φ.lattice σ.val ↦
    (hσ_memR m : ∃ r : R, algebraMap R K r =
      φK (MonoidAlgebra.single
          (ofAdd ⟨(m : N →+ ℤ), dualSemigroup_anti Φ.lattice hρσ m.property⟩) 1))
  let gMon : Multiplicative (dualSemigroup Φ.lattice σ.val) →* R :=
    { toFun u := gFun (toAdd u)
      map_one' := hinj <| by
        rw [hgFun (toAdd 1), toAdd_one]
        have h1 : (MonoidAlgebra.single (ofAdd (0 : dualSemigroup Φ.lattice ρ.val)) (1 : k) :
            MonoidAlgebra k (Multiplicative (dualSemigroup Φ.lattice ρ.val))) = 1 := rfl
        rw [show (⟨((0 : dualSemigroup Φ.lattice σ.val) : N →+ ℤ),
            dualSemigroup_anti Φ.lattice hρσ (0 : dualSemigroup Φ.lattice σ.val).property⟩ :
            dualSemigroup Φ.lattice ρ.val) = 0 from rfl, h1, map_one, map_one]
      map_mul' u v := hinj <| by
        rw [(algebraMap R K).map_mul, toAdd_mul, hgFun (toAdd u + toAdd v), hgFun (toAdd u),
          hgFun (toAdd v), ← map_mul φK, MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add]
        congr 3 }
  let ψR : MonoidAlgebra k (Multiplicative (dualSemigroup Φ.lattice σ.val)) →ₐ[k] R :=
    MonoidAlgebra.lift k R (Multiplicative (dualSemigroup Φ.lattice σ.val)) gMon
  refine ⟨σ, hρσ, ψR, fun m ↦ ?_⟩
  simp only [ψR, MonoidAlgebra.lift_single, one_smul, gMon, MonoidHom.coe_mk, OneHom.coe_mk,
    toAdd_ofAdd]
  exact hgFun m

end CompleteFanValuation

/-! ### 3. Properness of Complete Toric Varieties and Closed Subschemes -/

section Properness

universe u

private lemma spec_factors_through_openImmersion_of_closedPoint_mem
    {A : Type u} [CommRing A] [IsLocalRing A] {U X : Scheme.{u}}
    (j : U ⟶ X) [IsOpenImmersion j] (g : Spec (CommRingCat.of A) ⟶ X)
    (hpt : g (IsLocalRing.closedPoint A) ∈ Set.range j) :
    ∃ b : Spec (CommRingCat.of A) ⟶ U, b ≫ j = g := by
  refine ⟨IsOpenImmersion.lift j g ?_, IsOpenImmersion.lift_fac j g _⟩
  rintro _ ⟨p, rfl⟩
  exact ((IsLocalRing.specializes_closedPoint p).map g.continuous).mem_open
    j.isOpenEmbedding.isOpen_range hpt

/-- **Existence part of the valuative criterion for complete toric varieties**: for any complete
fan `Φ` in an integral lattice `i : N →+ V`, every valuative commutative square over
`Φ.algebraicRealizationStructureMap : X_Φ ⟶ Spec ℂ` admits a lift. -/
theorem valuativeCriterion_existence_completeFan
    {N : Type} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
    {Φ : Fan i} (hΦ : Φ.IsComplete) :
    ValuativeCriterion.Existence Φ.algebraicRealizationStructureMap := by
  classical
  intro S
  let spRK : Spec (CommRingCat.of S.K) ⟶ Spec (CommRingCat.of S.R) :=
    Spec.map (CommRingCat.ofHom (algebraMap S.R S.K))
  let ptK : Spec (CommRingCat.of S.K) := IsLocalRing.closedPoint S.K
  obtain ⟨σ₀, xσ₀, hxσ₀⟩ := Φ.exists_affineToricChartι_apply_eq (S.i₁ ptK)
  let _ : Fintype Φ.cones := Fintype.ofFinite Φ.cones
  let FactorCones : Set Φ.cones :=
    {ρ : Φ.cones | S.i₁ ptK ∈ Set.range (Φ.affineToricChartι ρ)}
  obtain ⟨ρ, hρ_mem, hρ_min⟩ :=
    FactorCones.toFinset.exists_min_image (fun ρ' : Φ.cones ↦ (Set.Iic ρ').toFinset.card)
      (Set.toFinset_nonempty.mpr ⟨σ₀, ⟨xσ₀, hxσ₀⟩⟩)
  rw [Set.mem_toFinset] at hρ_mem
  obtain ⟨bρ, hbρ⟩ := spec_factors_through_openImmersion_of_closedPoint_mem
    (Φ.affineToricChartι ρ) S.i₁ hρ_mem
  obtain ⟨φK_cat, rfl⟩ := Spec.map_surjective bρ
  let φR_cat : CommRingCat.of ℂ ⟶ CommRingCat.of S.R := Spec.preimage S.i₂
  let _ : Algebra ℂ S.R := φR_cat.hom.toAlgebra
  let _ : Algebra ℂ S.K := ((algebraMap S.R S.K).comp φR_cat.hom).toAlgebra
  have _ : IsScalarTower ℂ S.R S.K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hi₂_eq : S.i₂ = Spec.map (CommRingCat.ofHom (algebraMap ℂ S.R)) :=
    (Spec.map_preimage S.i₂).symm
  have hφK_alg (z : ℂ) : φK_cat.hom (algebraMap ℂ _ z) = algebraMap ℂ S.K z := by
    have h1 : Spec.map φK_cat ≫
        (Φ.affineToricChartι ρ ≫ Φ.algebraicRealizationStructureMap) =
        spRK ≫ S.i₂ := by
      rw [← Category.assoc, hbρ, S.commSq.w]
    rw [Φ.affineToricChartι_comp_algebraicRealizationStructureMap ρ, hi₂_eq,
      ← Spec.map_comp, ← Spec.map_comp] at h1
    exact congrArg (fun φ : CommRingCat.of ℂ ⟶ CommRingCat.of S.K ↦ φ.hom z)
      (Spec.map_injective h1)
  let φK : affineCoordinateRing Φ.lattice ρ.val →ₐ[ℂ] S.K :=
    { toRingHom := φK_cat.hom, commutes' := hφK_alg }
  have hφK_perp : ∀ m : dualSemigroup Φ.lattice ρ.val,
      φK (MonoidAlgebra.single (ofAdd m) 1) ≠ 0 →
        (m : N →+ ℤ) ∈ conePerpSubgroup Φ.lattice ρ.val := by
    intro m hm_ne
    have hface_m := PointedCone.isFaceOf_inf_ker ((mem_dualSemigroup Φ.lattice m).mp m.property)
    let ρ' : Φ.cones := ⟨_, Φ.mem_of_isFaceOf ρ.property hface_m⟩
    have hpt_basic : (Spec.map φK_cat) ptK ∈
        Set.range (faceAffineToricSchemeMap Φ.lattice hface_m) := by
      rw [range_faceAffineToricSchemeMap Φ.lattice (Φ.isToricCone ρ.property).fg m]
      let ptK' : PrimeSpectrum S.K := ptK
      change MonoidAlgebra.single (ofAdd m) (1 : ℂ) ∉ ((Spec.map φK_cat) ptK).asIdeal
      rw [Spec.map_apply]
      change MonoidAlgebra.single (ofAdd m) (1 : ℂ) ∉ (PrimeSpectrum.comap φK ptK').asIdeal
      rw [PrimeSpectrum.comap_asIdeal,
        (Ideal.eq_bot_or_top ptK'.asIdeal).resolve_right ptK'.isPrime.ne_top]
      exact fun hmem_id ↦ hm_ne (Ideal.mem_bot.mp hmem_id)
    have hρ'_fac : ρ' ∈ FactorCones := by
      obtain ⟨z, hz⟩ := hpt_basic
      exact ⟨z, by rw [← hbρ, Scheme.Hom.comp_apply, ← hz, ← Scheme.Hom.comp_apply,
        Fan.faceAffineToricSchemeMap_comp_affineToricChartι (τ := ρ') hface_m]⟩
    have hsub_iic : (Set.Iic ρ').toFinset ⊆ (Set.Iic ρ).toFinset := fun κ hκ ↦ by
      rw [Set.mem_toFinset] at hκ ⊢; exact hκ.trans hface_m.le
    have heq_iic := Finset.eq_of_subset_of_card_le hsub_iic
      (hρ_min ρ' (Set.mem_toFinset.mpr hρ'_fac))
    have hρ_in : ρ ∈ (Set.Iic ρ').toFinset := by
      rw [heq_iic, Set.mem_toFinset]; exact Set.mem_Iic.mpr le_rfl
    rw [Set.mem_toFinset] at hρ_in
    have hρ_eq : ρ.val = ρ'.val := le_antisymm hρ_in hface_m.le
    exact mem_conePerpSubgroup_iff.mpr fun x hx ↦
      LinearMap.mem_ker.mp ((hρ_eq ▸ hx : x ∈ ρ'.val).2)
  obtain ⟨σ, hρσ, ψR, hψR⟩ :=
    exists_cone_monoidAlgebra_factor_valuationRing (k := ℂ) (R := S.R) hΦ ρ φK hφK_perp
  have hψR_comp : (algebraMap S.R S.K).comp ψR.toRingHom =
      φK.toRingHom.comp
        (faceAffineCoordinateRingMap Φ.lattice
            (Φ.isFaceOf_of_le σ.property ρ.property hρσ)).toRingHom := by
    apply MonoidAlgebra.ringHom_ext
    · intro z
      rw [RingHom.comp_apply, RingHom.comp_apply]
      change algebraMap S.R S.K (ψR (MonoidAlgebra.single 1 z)) =
        φK ((faceAffineCoordinateRingMap Φ.lattice (Φ.isFaceOf_of_le σ.property ρ.property hρσ))
          (MonoidAlgebra.single 1 z))
      have h1 : (MonoidAlgebra.single 1 z : affineCoordinateRing Φ.lattice σ.val) =
          algebraMap ℂ _ z := by
        simp [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def]
      rw [h1, ψR.commutes, ← IsScalarTower.algebraMap_apply ℂ S.R S.K,
        (faceAffineCoordinateRingMap Φ.lattice
            (Φ.isFaceOf_of_le σ.property ρ.property hρσ)).commutes,
        φK.commutes]
    · intro u
      obtain ⟨m, rfl⟩ := ofAdd.surjective u
      rw [RingHom.comp_apply, RingHom.comp_apply]
      change algebraMap S.R S.K (ψR (MonoidAlgebra.single (ofAdd m) 1)) =
        φK (faceAffineCoordinateRingMap Φ.lattice (Φ.isFaceOf_of_le σ.property ρ.property hρσ)
          (MonoidAlgebra.single (ofAdd m) 1))
      rw [faceAffineCoordinateRingMap_single]
      exact hψR m
  refine ⟨⟨Spec.map (CommRingCat.ofHom ψR.toRingHom) ≫ Φ.affineToricChartι σ, ?_, ?_⟩⟩
  · have htop : spRK ≫ Spec.map (CommRingCat.ofHom ψR.toRingHom) =
        Spec.map φK_cat ≫
          faceAffineToricSchemeMap Φ.lattice (Φ.isFaceOf_of_le σ.property ρ.property hρσ) := by
      rw [faceAffineToricSchemeMap_def, ← Spec.map_comp, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp, hψR_comp, CommRingCat.ofHom_comp]
      rfl
    rw [← Category.assoc, htop, Category.assoc,
      Fan.faceAffineToricSchemeMap_comp_affineToricChartι, hbρ]
  · rw [Category.assoc, Φ.affineToricChartι_comp_algebraicRealizationStructureMap σ,
      ← Spec.map_comp, hi₂_eq]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro z
    exact ψR.commutes z

/-- **Valuative criterion of properness for complete toric varieties**: every valuative
commutative square over `Φ.algebraicRealizationStructureMap` has a unique lift. -/
theorem valuativeCriterion_completeFan
    {N : Type} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
    {Φ : Fan i} (hΦ : Φ.IsComplete) :
    ValuativeCriterion Φ.algebraicRealizationStructureMap :=
  ValuativeCriterion.iff.mpr
    ⟨valuativeCriterion_existence_completeFan hΦ,
      IsSeparated.valuativeCriterion Φ.algebraicRealizationStructureMap⟩

/-- **Properness of complete toric varieties**: for any complete fan `Φ` in an integral lattice
`i : N →+ V`, the toric variety `Φ.algebraicRealization` is proper over `Spec ℂ`. -/
theorem isProper_completeFan
    {N : Type} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
    {Φ : Fan i} (hΦ : Φ.IsComplete) :
    IsProper Φ.algebraicRealizationStructureMap :=
  IsProper.of_valuativeCriterion Φ.algebraicRealizationStructureMap
    (valuativeCriterion_completeFan hΦ)

/-- **Closed-immersion stability of the valuative criterion**: if `i : Z ⟶ X` is a closed
immersion and `f : X ⟶ Y` is a separated morphism over an arbitrary base scheme `Y` satisfying
`ValuativeCriterion f`, then `i ≫ f` also satisfies `ValuativeCriterion`. -/
theorem valuativeCriterion_comp_of_isClosedImmersion {X Y Z : Scheme.{u}}
    (i : Z ⟶ X) (f : X ⟶ Y) [IsClosedImmersion i] [IsSeparated f]
    (hf : ValuativeCriterion f) :
    ValuativeCriterion (i ≫ f) := by
  have _ : IsSeparated (i ≫ f) := inferInstance
  refine ValuativeCriterion.iff.mpr ⟨fun S ↦ ?_, IsSeparated.valuativeCriterion (i ≫ f)⟩
  let S' : ValuativeCommSq f :=
    { R := S.R, K := S.K, i₁ := S.i₁ ≫ i, i₂ := S.i₂
      commSq := ⟨by rw [Category.assoc, S.commSq.w]⟩ }
  let l := (hf S').some.default
  have hker_sp : (Spec.map (CommRingCat.ofHom (algebraMap S.R S.K))).ker = ⊥ := by
    rw [Scheme.Hom.ker_Spec_map]
    have hinj : RingHom.ker (algebraMap S.R S.K) = ⊥ := by
      ext x
      simp
    rw [CommRingCat.hom_ofHom, hinj, Ideal.map_bot]
    ext U s
    rw [Scheme.IdealSheafData.ideal_bot]
    simp
  have hker_le : i.ker ≤ l.l.ker := by
    have h1 : i.ker ≤ S'.i₁.ker := by
      rw [← Scheme.IdealSheafData.map_bot, Scheme.Hom.ker_comp]
      exact Scheme.IdealSheafData.map_mono i bot_le
    have h2 : (Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ l.l).ker = l.l.ker := by
      rw [Scheme.Hom.ker_comp, hker_sp, Scheme.IdealSheafData.map_bot]
    rwa [← l.fac_left, h2] at h1
  refine ⟨⟨IsClosedImmersion.lift i l.l hker_le, ?_, ?_⟩⟩
  · exact (cancel_mono i).mp (by rw [Category.assoc, IsClosedImmersion.lift_fac, l.fac_left])
  · rw [← Category.assoc, IsClosedImmersion.lift_fac, l.fac_right]

/-- Every closed subscheme `I.subscheme` of a complete toric variety `X_Φ` is proper over `Spec ℂ`.
-/
theorem isProper_subscheme_completeFan
    {N : Type} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
    {Φ : Fan i} (hΦ : Φ.IsComplete) (I : Φ.algebraicRealization.IdealSheafData) :
    let _ := Φ.algebraicRealization_over
    IsProper (I.subscheme ↘ Spec (.of ℂ)) := by
  have _ : IsProper Φ.algebraicRealizationStructureMap := isProper_completeFan hΦ
  change IsProper (I.subschemeι ≫ Φ.algebraicRealizationStructureMap)
  infer_instance

/-- Every closed subscheme `I.subscheme` of a complete toric variety `X_Φ` satisfies the valuative
criterion of properness over `Spec ℂ`. -/
theorem valuativeCriterion_subscheme_completeFan
    {N : Type} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
    {Φ : Fan i} (hΦ : Φ.IsComplete) (I : Φ.algebraicRealization.IdealSheafData) :
    let _ := Φ.algebraicRealization_over
    ValuativeCriterion (I.subscheme ↘ Spec (.of ℂ)) :=
  valuativeCriterion_comp_of_isClosedImmersion I.subschemeι Φ.algebraicRealizationStructureMap
    (valuativeCriterion_completeFan hΦ)

/-- Any closed toric curve `(toricCurveIdealSheaf Φ hne f).subscheme` in a complete planar toric
surface `X_Φ` satisfies the valuative criterion of properness over `Spec ℂ`. -/
theorem valuativeCriterion_toricCurve
    (Φ : Fan ((Int.castAddHom ℝ).compLeft (Fin 2)))
    (hΦ : Φ.IsComplete) (hne : Nonempty Φ.cones)
    (f : AddMonoidAlgebra ℂ (Fin 2 → ℤ)) :
    let _ := Φ.algebraicRealization_over
    ValuativeCriterion ((toricCurveIdealSheaf Φ hne f).subscheme ↘ Spec (.of ℂ)) :=
  valuativeCriterion_subscheme_completeFan hΦ (toricCurveIdealSheaf Φ hne f)

end Properness

end PaperLib.AlgebraicGeometry
