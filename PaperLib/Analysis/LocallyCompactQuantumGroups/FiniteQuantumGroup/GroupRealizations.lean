module

public import PaperLib.Analysis.LocallyCompactQuantumGroups.CompactHaar.Examples
public import PaperLib.Analysis.LocallyCompactQuantumGroups.CompactHaar.Representation
public import PaperLib.Analysis.LocallyCompactQuantumGroups.FiniteQuantumGroup.GroupFunction
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Basic
public import TauCeti.Algebra.MonoidAlgebra.SubgroupCharSum

import TauCeti.Algebra.HopfAlgebra.Antipode
import TauCeti.Algebra.HopfAlgebra.Star

/-!
# Group $C^*$-Hopf Algebras $\mathbb{C}[G]$, Finite Quantum Group Duals, and Pontryagin Duality

Following Van Daele, Woronowicz, Kawada--Itô, and Franz--Skalski, this module constructs the
cocommutative group $C^*$-Hopf algebra $\mathbb{C}[G]$ (`MonoidAlgebra ℂ G`), the finite-dual
$C^*$-Hopf algebra $\widehat{A}$ (`CStarHopfAlgebra.Dual A`) of any finite-dimensional complex
$C^*$-Hopf algebra $A$, and the Pontryagin--Fourier duality isomorphism $\widehat{C(G)} \cong
\mathbb{C}[G]$:

1. **Cocommutative group $C^*$-Hopf algebra $\mathbb{C}[G]$ (`MonoidAlgebra ℂ G`)**: induces the
   reduced $C^*$-norm on `MonoidAlgebra ℂ G` along the faithful Haar GNS left regular
   representation `MonoidAlgebra.groupLeftRegularRep`, upgrades finite-group algebras to
   `CStarHopfAlgebra (MonoidAlgebra ℂ G)`, evaluates the Van Daele Haar state and Haar projection,
   establishes $*$-projection, group-like projection, and centrality-iff-normality properties of
   `TauCeti.groupAlgebraSubgroupAverage`, bridges weak-$*$ states `MonoidAlgebra.posDefFunctional`
   to `Group.IsPositiveType`, and proves Kawada--Itô's dual subgroup theorem that every group-like
   projection in $\mathbb{C}[G]$ equals `TauCeti.groupAlgebraSubgroupAverage ℂ H` for a unique
   subgroup $H \le G$ (`MonoidAlgebra.isGroupLikeProj_monoidAlgebra_iff`).
2. **Finite-dual $C^*$-Hopf algebra (`CStarHopfAlgebra.Dual A`) and Pontryagin duality**: wraps
   `TauCeti.ConvolutionDual ℂ A` as a one-field structure avoiding Mathlib's antipode-free
   `LinearMap.intrinsicStar`, equips $\widehat{A}$ with the Hopf-dual involution
   $\varphi^*(a) = \overline{\varphi(S(a^*))}$, $*$-coalgebra compatibility, faithful dual Haar
   state $\widehat{\pi}(\varphi) = \varphi(\eta_A)$ (`dualHaarFunctional`), and GNS-induced
   `CStarHopfAlgebra (CStarHopfAlgebra.Dual A)`, evaluates $\pi_{\widehat{A}}$ and
   $\eta_{\widehat{A}}$, and establishes the canonical $*$-algebra and coalgebra isomorphism
   `CStarHopfAlgebra.dualGroupFunctionAlgebraStarAlgEquiv: Dual (GroupFunctionAlgebra G) ≃⋆ₐ[ℂ]
   MonoidAlgebra ℂ G`.

## Main declarations

* `MonoidAlgebra.groupLeftRegularRep`, `MonoidAlgebra.instCStarHopfAlgebraMonoidAlgebra`,
  `MonoidAlgebra.groupLeftRegularRep_le_iff`, `CStarHopfAlgebra.haarState_monoidAlgebra_apply`,
  `CStarHopfAlgebra.haarProjection_monoidAlgebra`.
* `MonoidAlgebra.isStarProjection_groupAlgebraSubgroupAverage`,
  `MonoidAlgebra.isGroupLikeProj_groupAlgebraSubgroupAverage`,
  `MonoidAlgebra.groupAlgebraSubgroupAverage_inj`,
  `MonoidAlgebra.groupAlgebraSubgroupAverage_bot`,
  `MonoidAlgebra.groupAlgebraSubgroupAverage_eq_one_iff`,
  `MonoidAlgebra.groupAlgebraSubgroupAverage_top`,
  `MonoidAlgebra.groupAlgebraSubgroupAverage_mem_center_iff_normal`.
* `MonoidAlgebra.posDefFunctional`, `MonoidAlgebra.posDefFunctionalEquiv`,
  `MonoidAlgebra.isPositive_posDefFunctional_iff`,
  `MonoidAlgebra.posDefFunctional_mem_stateSpace_iff`,
  `MonoidAlgebra.markovSlice_posDefFunctional_single`, `MonoidAlgebra.posDefFunctional_conv`,
  `MonoidAlgebra.posDefFunctional_convPow`, `MonoidAlgebra.rieszDensity_posDefFunctional`,
  `MonoidAlgebra.isGroupLikeProj_monoidAlgebra_iff`.
* `CStarHopfAlgebra.Dual`, `CStarHopfAlgebra.Dual.dualHaarFunctional`,
  `CStarHopfAlgebra.Dual.isHaarState_dualHaarFunctional`,
  `CStarHopfAlgebra.Dual.instCStarHopfAlgebra`, `CStarHopfAlgebra.haarState_dual_apply`,
  `CStarHopfAlgebra.haarProjection_dual_apply`,
  `CStarHopfAlgebra.dualGroupFunctionAlgebraStarAlgEquiv`,
  `CStarHopfAlgebra.counit_dualGroupFunctionAlgebraStarAlgEquiv`,
  `CStarHopfAlgebra.comul_dualGroupFunctionAlgebraStarAlgEquiv`.

## Source correspondence

- Timmermann, *An Invitation to Quantum Groups and Duality* (2008), §1.4; Bekka--de la
  Harpe--Valette, *Kazhdan's Property (T)* (2008), App. C (`GroupRealizations.tex`,


 ).

## References

* J. P. McCarthy, *The Ergodic Theorem for Random Walks on Finite Quantum Groups*,
  arXiv:2004.01234 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Coalgebra HopfAlgebra WithConv
open scoped CStarAlgebra ComplexOrder InnerProductSpace TensorProduct

/-! ### 1. The Cocommutative Group $C^*$-Hopf Algebra $\mathbb{C}[G]$ (`MonoidAlgebra ℂ G`) -/

section InjectiveStarHomOrderHelper
private lemma injective_starAlgHom_nonneg_iff {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {f : A →⋆ₐ[ℂ] B} (hf : Function.Injective f) (x : A) :
    0 ≤ f x ↔ 0 ≤ x := by
  refine ⟨fun hfx ↦ ?_, fun hx ↦ ?_⟩
  · have hx_sa : IsSelfAdjoint x := hf <| by rw [map_star, hfx.isSelfAdjoint.star_eq]
    let r : A := CFC.sqrt x⁻
    have hr_sa : IsSelfAdjoint r := (CFC.sqrt_nonneg x⁻).isSelfAdjoint
    have hrr : r * r = x⁻ := CFC.sqrt_mul_sqrt_self x⁻ (CFC.negPart_nonneg x)
    obtain ⟨w, hw⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hfx
    have hprod : x⁻ * x * x⁻ = -(star (r * r * r) * (r * r * r)) := by
      have hdecomp : x = x⁺ - x⁻ := (CFC.posPart_sub_negPart x hx_sa).symm
      calc x⁻ * x * x⁻ = x⁻ * (x⁺ - x⁻) * x⁻ := by conv_lhs => arg 1; arg 2; rw [hdecomp]
        _ = (x⁻ * x⁺ - x⁻ * x⁻) * x⁻ := by rw [mul_sub]
        _ = -(x⁻ * x⁻ * x⁻) := by rw [CFC.negPart_mul_posPart, zero_sub, neg_mul]
        _ = -(star (r * r * r) * (r * r * r)) := by
            rw [← hrr, star_mul, star_mul, hr_sa.star_eq]; noncomm_ring
    have hnn1 : 0 ≤ f (x⁻ * x * x⁻) := by
      have h1 : f (x⁻ * x * x⁻) = star (w * f x⁻) * (w * f x⁻) := by
        rw [map_mul, map_mul, hw, star_mul, ← map_star f x⁻,
          (CFC.negPart_nonneg x).isSelfAdjoint.star_eq]; noncomm_ring
      rw [h1]; exact star_mul_self_nonneg _
    have hnn2 : 0 ≤ f (star (r * r * r) * (r * r * r)) := by
      rw [map_mul, map_star]; exact star_mul_self_nonneg _
    rw [hprod, map_neg, neg_nonneg] at hnn1
    have hr3 : r * r * r = 0 := star_mul_self_eq_zero.mp <|
      hf ((le_antisymm hnn1 hnn2).trans (map_zero f).symm)
    have hx_neg : x⁻ = 0 := star_mul_self_eq_zero.mp <| by
      rw [(CFC.negPart_nonneg x).isSelfAdjoint.star_eq, ← hrr]
      calc (r * r) * (r * r) = (r * r * r) * r := by noncomm_ring
        _ = 0 := by rw [hr3, zero_mul]
    calc (0 : A) ≤ x⁺ := CFC.posPart_nonneg x
      _ = x⁺ - x⁻ := by rw [hx_neg, sub_zero]
      _ = x := CFC.posPart_sub_negPart x hx_sa
  · obtain ⟨c, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
    rw [map_mul, map_star]; exact star_mul_self_nonneg _
end InjectiveStarHomOrderHelper

namespace MonoidAlgebra

open scoped MonoidAlgebra

section GroupLeftRegularRep
variable (G : Type*) [Group G]

/-- The **faithful GNS left regular $*$-representation**
$\lambda_G \colon \mathbb{C}[G] \to \mathcal{B}(\mathcal{H}_{\pi_G})$ associated with the tracial
Haar state `MonoidAlgebra.haarState G`. -/
def groupLeftRegularRep :
    MonoidAlgebra ℂ G →⋆ₐ[ℂ]
      ((MonoidAlgebra.haarState G).HilbertGNS →L[ℂ] (MonoidAlgebra.haarState G).HilbertGNS) :=
  (MonoidAlgebra.haarState G).haarRepresentation
    (MonoidAlgebra.isHaarState_haarState G).isRightInvariantIntegral

/-- Definitional unfolding of `MonoidAlgebra.groupLeftRegularRep`. -/
theorem groupLeftRegularRep_def :
    groupLeftRegularRep G =
      (MonoidAlgebra.haarState G).haarRepresentation
        (MonoidAlgebra.isHaarState_haarState G).isRightInvariantIntegral := rfl

/-- Injectivity of `MonoidAlgebra.groupLeftRegularRep G` on $\mathbb{C}[G]$. -/
theorem groupLeftRegularRep_injective : Function.Injective (groupLeftRegularRep G) :=
  (MonoidAlgebra.isHaarState_haarState G).haarRepresentation_injective

/-- Reduced operator `NormedRing` structure on `MonoidAlgebra ℂ G` induced by
`groupLeftRegularRep G`. -/
scoped instance instNormedRingMonoidAlgebra : NormedRing (MonoidAlgebra ℂ G) :=
  NormedRing.induced (MonoidAlgebra ℂ G)
    ((MonoidAlgebra.haarState G).HilbertGNS →L[ℂ] (MonoidAlgebra.haarState G).HilbertGNS)
    (groupLeftRegularRep G).toRingHom (groupLeftRegularRep_injective G)

theorem norm_monoidAlgebra_def (a : MonoidAlgebra ℂ G) :
    ‖a‖ = ‖groupLeftRegularRep G a‖ := rfl

/-- Induced `NormedAlgebra ℂ` structure on `MonoidAlgebra ℂ G`. -/
scoped instance instNormedAlgebraMonoidAlgebra : NormedAlgebra ℂ (MonoidAlgebra ℂ G) :=
  NormedAlgebra.induced ℂ (MonoidAlgebra ℂ G)
    ((MonoidAlgebra.haarState G).HilbertGNS →L[ℂ] (MonoidAlgebra.haarState G).HilbertGNS)
    (groupLeftRegularRep G).toAlgHom

/-- Induced `CStarRing` identity $\|a^* a\| = \|a\|^2$ on `MonoidAlgebra ℂ G`. -/
scoped instance instCStarRingMonoidAlgebra : CStarRing (MonoidAlgebra ℂ G) where
  norm_mul_self_le a := by
    let H := (MonoidAlgebra.haarState G).HilbertGNS
    change ‖(groupLeftRegularRep G a : H →L[ℂ] H)‖ * ‖(groupLeftRegularRep G a : H →L[ℂ] H)‖ ≤
      ‖(groupLeftRegularRep G (star a * a) : H →L[ℂ] H)‖
    rw [map_mul, map_star]
    exact CStarRing.norm_mul_self_le (x := (groupLeftRegularRep G a : H →L[ℂ] H))

end GroupLeftRegularRep

section FiniteGroupCStarHopf
variable (G : Type*) [Group G] [Finite G]

/-- Finite-dimensionality of `MonoidAlgebra ℂ G` over $\mathbb{C}$ for a finite group $G$. -/
scoped instance instFiniteDimensionalMonoidAlgebra : FiniteDimensional ℂ (MonoidAlgebra ℂ G) :=
  Module.Finite.of_basis (MonoidAlgebra.basis G ℂ)

/-- Completeness of `MonoidAlgebra ℂ G` for a finite group $G$. -/
scoped instance instCompleteSpaceMonoidAlgebra : CompleteSpace (MonoidAlgebra ℂ G) :=
  FiniteDimensional.completeSpace ℂ (MonoidAlgebra ℂ G)

/-- Canonical `CStarAlgebra` structure on `MonoidAlgebra ℂ G` for a finite group $G$. -/
scoped instance instCStarAlgebraMonoidAlgebra : CStarAlgebra (MonoidAlgebra ℂ G) where

/-- Spectral partial order on `MonoidAlgebra ℂ G` for a finite group $G$. -/
scoped instance instPartialOrderMonoidAlgebra : PartialOrder (MonoidAlgebra ℂ G) :=
  CStarAlgebra.spectralOrder (MonoidAlgebra ℂ G)

/-- `StarOrderedRing` structure on `MonoidAlgebra ℂ G` for a finite group $G$. -/
scoped instance instStarOrderedRingMonoidAlgebra : StarOrderedRing (MonoidAlgebra ℂ G) :=
  CStarAlgebra.spectralOrderedRing (MonoidAlgebra ℂ G)

/-- **Cocommutative finite-group $C^*$-Hopf algebra instance** on `MonoidAlgebra ℂ G`. -/
scoped instance instCStarHopfAlgebraMonoidAlgebra : CStarHopfAlgebra (MonoidAlgebra ℂ G) where

variable {G}

/-- Order reflection of `groupLeftRegularRep G`: $0 \le \lambda_G(a) \iff 0 \le a$. -/
@[simp, grind =]
theorem groupLeftRegularRep_nonneg_iff (a : MonoidAlgebra ℂ G) :
    0 ≤ groupLeftRegularRep G a ↔ 0 ≤ a :=
  injective_starAlgHom_nonneg_iff (groupLeftRegularRep_injective G) a

/-- Order embedding identity $\lambda_G(a) \le \lambda_G(b) \iff a \le b$ on $\mathbb{C}[G]$. -/
@[simp, grind =]
theorem groupLeftRegularRep_le_iff (a b : MonoidAlgebra ℂ G) :
    groupLeftRegularRep G a ≤ groupLeftRegularRep G b ↔ a ≤ b := by
  rw [← sub_nonneg, ← map_sub, groupLeftRegularRep_nonneg_iff, sub_nonneg]

end FiniteGroupCStarHopf
end MonoidAlgebra

section MonoidAlgebraEvaluations
open scoped MonoidAlgebra

section HaarEval
variable {G : Type*} [Group G] [Finite G]

/-- **Haar state evaluation on $\mathbb{C}[G]$**: the Van Daele Haar state on `MonoidAlgebra ℂ G`
extracts the identity coefficient `a.coeff 1`. -/
@[simp, grind =]
theorem CStarHopfAlgebra.haarState_monoidAlgebra_apply (a : MonoidAlgebra ℂ G) :
    CStarHopfAlgebra.haarState (MonoidAlgebra ℂ G) a = a.coeff 1 := by
  let π₀ : WeakDual ℂ (MonoidAlgebra ℂ G) :=
    StrongDual.toWeakDual (MonoidAlgebra.haarState G).toLinearMap.toContinuousLinearMap
  have h1 : π₀ 1 = 1 := (MonoidAlgebra.isHaarState_haarState G).map_one
  have hL : (WeakDual.toStrongDual π₀ : MonoidAlgebra ℂ G →ₗ[ℂ] ℂ).IsLeftInvariantIntegral :=
    (MonoidAlgebra.isHaarState_haarState G).isLeftInvariantIntegral
  have heq := CStarHopfAlgebra.eq_haarState_of_isLeftInvariantIntegral h1 hL
  exact (DFunLike.congr_fun heq a).symm.trans (MonoidAlgebra.haarState_apply G a)

end HaarEval

namespace MonoidAlgebra

section CoeffSumHelper
private lemma coeff_finset_sum {G ι : Type*} (s : Finset ι) (f : ι → MonoidAlgebra ℂ G) (g : G) :
    (∑ i ∈ s, f i).coeff g = ∑ i ∈ s, (f i).coeff g := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, coeff_add, add_apply, ih]
end CoeffSumHelper

section SubgroupProjections
variable {G : Type*} [Group G]

private lemma card_subgroup_ne_zero (H : Subgroup G) [Finite H] : (Nat.card H : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Nat.card_pos.ne'

private lemma groupAlgebraSubgroupAverage_eq_inv (H : Subgroup G) [Fintype H] :
    TauCeti.groupAlgebraSubgroupAverage ℂ H =
      (Nat.card H : ℂ)⁻¹ • TauCeti.subgroupCharSum 1 H := by
  rw [TauCeti.groupAlgebraSubgroupAverage_eq_ringInverse_natCard_smul_subgroupCharSum,
    Ring.inverse_eq_inv]

/-- Every normalized subgroup average `TauCeti.groupAlgebraSubgroupAverage ℂ H` is a
$*$-projection in `MonoidAlgebra ℂ G`. -/
theorem isStarProjection_groupAlgebraSubgroupAverage (H : Subgroup G) [Fintype H] :
    IsStarProjection (TauCeti.groupAlgebraSubgroupAverage ℂ H) := by
  refine ⟨TauCeti.isIdempotentElem_groupAlgebraSubgroupAverage ℂ H, ?_⟩
  rw [IsSelfAdjoint, groupAlgebraSubgroupAverage_eq_inv,
    TauCeti.subgroupCharSum_def, star_smul, star_inv₀, Complex.star_def, map_natCast, star_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv H) _ _ fun h ↦ ?_
  simp [MonoidAlgebra.of_apply, star_single_group]

/-- Injectivity of `TauCeti.groupAlgebraSubgroupAverage ℂ` on finite subgroups. -/
@[simp, grind =]
theorem groupAlgebraSubgroupAverage_inj {H K : Subgroup G} [hH : Fintype H] [hK : Fintype K] :
    TauCeti.groupAlgebraSubgroupAverage ℂ H = TauCeti.groupAlgebraSubgroupAverage ℂ K ↔
      H = K := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rw [Subsingleton.elim hH hK]⟩
  ext g
  refine ⟨fun hgH ↦ by_contra fun hgK ↦ ?_, fun hgK ↦ by_contra fun hgH ↦ ?_⟩
  · have hc := congrArg (fun x ↦ x.coeff g) h
    rw [TauCeti.groupAlgebraSubgroupAverage_coeff, TauCeti.groupAlgebraSubgroupAverage_coeff,
      ite_eq_left hgH, ite_eq_right hgK, Ring.inverse_eq_inv] at hc
    exact inv_ne_zero (card_subgroup_ne_zero H) hc
  · have hc := congrArg (fun x ↦ x.coeff g) h
    rw [TauCeti.groupAlgebraSubgroupAverage_coeff, TauCeti.groupAlgebraSubgroupAverage_coeff,
      ite_eq_right hgH, ite_eq_left hgK, Ring.inverse_eq_inv] at hc
    exact inv_ne_zero (card_subgroup_ne_zero K) hc.symm

/-- On the trivial subgroup $\perp$, `TauCeti.groupAlgebraSubgroupAverage ℂ ⊥ = 1`. -/
@[simp, grind =]
theorem groupAlgebraSubgroupAverage_bot [Fintype (⊥ : Subgroup G)] :
    TauCeti.groupAlgebraSubgroupAverage ℂ (⊥ : Subgroup G) = (1 : MonoidAlgebra ℂ G) := by
  have hcard : Nat.card (⊥ : Subgroup G) = 1 :=
    Nat.card_eq_one_iff_exists.mpr ⟨1, fun x ↦ Subtype.ext (Subgroup.mem_bot.mp x.property)⟩
  rw [groupAlgebraSubgroupAverage_eq_inv,
    TauCeti.subgroupCharSum_eq_one (1 : G →* ℂ) ⊥ rfl, hcard, Nat.cast_one, inv_one, one_smul]

@[simp, grind =]
theorem groupAlgebraSubgroupAverage_eq_one_iff (H : Subgroup G) [Fintype H] :
    TauCeti.groupAlgebraSubgroupAverage ℂ H = 1 ↔ H = ⊥ := by
  have : Fintype (⊥ : Subgroup G) := Fintype.ofFinite _
  rw [← groupAlgebraSubgroupAverage_bot (G := G), groupAlgebraSubgroupAverage_inj]

/-- **Normal-subgroup centrality characterization**: `TauCeti.groupAlgebraSubgroupAverage ℂ H`
lies in the center of $\mathbb{C}[G]$ if and only if $H$ is a normal subgroup of $G$. -/
theorem groupAlgebraSubgroupAverage_mem_center_iff_normal (H : Subgroup G) [Fintype H] :
    TauCeti.groupAlgebraSubgroupAverage ℂ H ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ G) ↔
      H.Normal := by
  classical
  refine ⟨fun hc ↦ ⟨fun h hh g ↦ ?_⟩, fun hN ↦ Subalgebra.mem_center_iff.mpr fun a ↦ ?_⟩
  · have hcomm := Subalgebra.mem_center_iff.mp hc (single g (1 : ℂ))
    have hconj : single g (1 : ℂ) * TauCeti.groupAlgebraSubgroupAverage ℂ H *
        single g⁻¹ (1 : ℂ) = TauCeti.groupAlgebraSubgroupAverage ℂ H := by
      rw [hcomm, mul_assoc, single_mul_single, one_mul, mul_inv_cancel, ← one_def, mul_one]
    have hcoeff : (single g (1 : ℂ) * TauCeti.groupAlgebraSubgroupAverage ℂ H *
        single g⁻¹ (1 : ℂ)).coeff (g * h * g⁻¹) = (Nat.card H : ℂ)⁻¹ := by
      rw [groupAlgebraSubgroupAverage_eq_inv,
        TauCeti.subgroupCharSum_def, mul_smul_comm, smul_mul_assoc, Finset.mul_sum,
        Finset.sum_mul, coeff_smul_apply, coeff_finset_sum, smul_eq_mul]
      rw [Finset.sum_eq_single (⟨h, hh⟩ : H)]
      · simp [MonoidAlgebra.of_apply, single_mul_single]
      · intro x _ hxh
        have hxne : (x : G) ≠ h := fun h' ↦ hxh (Subtype.ext h')
        simp only [MonoidHom.one_apply, one_smul, MonoidAlgebra.of_apply, single_mul_single,
          one_mul, coeff_single]
        exact Finsupp.single_eq_of_ne
          (fun hc' ↦ hxne (mul_left_cancel (mul_right_cancel hc')).symm)
      · intro hh_not; exact False.elim (hh_not (Finset.mem_univ _))
    rw [hconj, TauCeti.groupAlgebraSubgroupAverage_coeff] at hcoeff
    by_contra hnot
    rw [ite_eq_right hnot] at hcoeff
    exact inv_ne_zero (card_subgroup_ne_zero H) hcoeff.symm
  · induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [mul_add, add_mul, hx, hy]
    | single g c =>
        have h1 : TauCeti.groupAlgebraSubgroupAverage ℂ H * single g (1 : ℂ) =
            single g (1 : ℂ) * TauCeti.groupAlgebraSubgroupAverage ℂ H := by
          rw [groupAlgebraSubgroupAverage_eq_inv,
            TauCeti.subgroupCharSum_def, smul_mul_assoc, mul_smul_comm, Finset.sum_mul,
            Finset.mul_sum]
          congr 1
          let e : H ≃ H :=
            { toFun := fun x ↦ ⟨g⁻¹ * (x : G) * g, by
                simpa [mul_assoc] using hN.conj_mem _ x.property g⁻¹⟩
              invFun := fun y ↦ ⟨g * (y : G) * g⁻¹, hN.conj_mem _ y.property g⟩
              left_inv := fun x ↦ Subtype.ext (by group)
              right_inv := fun y ↦ Subtype.ext (by group) }
          refine Fintype.sum_equiv e _ _ fun x ↦ ?_
          simp only [MonoidHom.one_apply, one_smul, MonoidAlgebra.of_apply, single_mul_single,
            mul_one, e, Equiv.coe_fn_mk]
          congr 1; group
        have hsingle : single g c = c • single g (1 : ℂ) := by simp
        rw [hsingle, mul_smul_comm, smul_mul_assoc, h1]

end SubgroupProjections

section FiniteGroupSubgroupProjections
variable {G : Type*} [Group G] [Finite G]

/-- **Every normalized subgroup average `TauCeti.groupAlgebraSubgroupAverage ℂ H` is a
group-like $*$-projection in $\mathbb{C}[G]$**. -/
theorem isGroupLikeProj_groupAlgebraSubgroupAverage (H : Subgroup G) [Fintype H] :
    CStarHopfAlgebra.IsGroupLikeProj (TauCeti.groupAlgebraSubgroupAverage ℂ H) := by
  refine ⟨isStarProjection_groupAlgebraSubgroupAverage H,
    TauCeti.groupAlgebraSubgroupAverage_ne_zero ℂ H (IsUnit.mk0 _ (card_subgroup_ne_zero H)), ?_⟩
  conv_lhs =>
    arg 1; arg 2
    rw [groupAlgebraSubgroupAverage_eq_inv, TauCeti.subgroupCharSum_def]
  rw [map_smul, map_sum, smul_mul_assoc, Finset.sum_mul]
  have hterm : ∀ x : H,
      Coalgebra.comul (R := ℂ) ((1 : G →* ℂ) (x : G) • MonoidAlgebra.of ℂ G (x : G)) *
        (1 ⊗ₜ[ℂ] TauCeti.groupAlgebraSubgroupAverage ℂ H) =
        ((1 : G →* ℂ) (x : G) • MonoidAlgebra.of ℂ G (x : G)) ⊗ₜ[ℂ]
          TauCeti.groupAlgebraSubgroupAverage ℂ H := fun x ↦ by
    simp only [MonoidHom.one_apply, one_smul, MonoidAlgebra.of_apply]
    rw [MonoidAlgebra.comul_single, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
      TensorProduct.map_tmul, lsingle_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      TauCeti.single_mul_groupAlgebraSubgroupAverage ℂ H x]
  rw [Finset.sum_congr rfl fun x _ ↦ hterm x, ← TensorProduct.sum_tmul, TensorProduct.smul_tmul',
    ← TauCeti.subgroupCharSum_def, ← groupAlgebraSubgroupAverage_eq_inv]

/-- On the full subgroup $\top$, `TauCeti.groupAlgebraSubgroupAverage ℂ ⊤` equals
`haarProjection (MonoidAlgebra ℂ G)`. -/
@[simp, grind =]
theorem groupAlgebraSubgroupAverage_top [Fintype (⊤ : Subgroup G)] :
    TauCeti.groupAlgebraSubgroupAverage ℂ (⊤ : Subgroup G) =
      CStarHopfAlgebra.haarProjection (MonoidAlgebra ℂ G) := by
  symm
  refine (CStarHopfAlgebra.existsUnique_haarProjection (A := MonoidAlgebra ℂ G)).unique
    ⟨CStarHopfAlgebra.isStarProjection_haarProjection,
      fun a ↦ ⟨CStarHopfAlgebra.mul_haarProjection a, CStarHopfAlgebra.haarProjection_mul a⟩,
      CStarHopfAlgebra.counit_haarProjection⟩
    ⟨isStarProjection_groupAlgebraSubgroupAverage ⊤, fun a ↦ ?_,
      (isGroupLikeProj_groupAlgebraSubgroupAverage ⊤).counit_eq_one⟩
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
      exact ⟨by rw [add_mul, map_add, add_smul, hx.1, hy.1],
        by rw [mul_add, map_add, add_smul, hx.2, hy.2]⟩
  | single g c =>
      have hcounit : Coalgebra.counit (R := ℂ) (single g c : MonoidAlgebra ℂ G) = c := by simp
      have hsingle : single g c = c • single g (1 : ℂ) := by simp
      rw [hcounit, hsingle, smul_mul_assoc, mul_smul_comm,
        TauCeti.single_mul_groupAlgebraSubgroupAverage ℂ ⊤ ⟨g, Subgroup.mem_top g⟩,
        TauCeti.groupAlgebraSubgroupAverage_mul_single ℂ ⊤ ⟨g, Subgroup.mem_top g⟩]
      exact ⟨rfl, rfl⟩

end FiniteGroupSubgroupProjections

section HaarProjectionFormula
variable {G : Type*} [Group G] [Fintype G]

/-- **Haar projection of $\mathbb{C}[G]$**: the Haar projection of `MonoidAlgebra ℂ G` is the
uniform group average $|G|^{-1} \sum_{g \in G} \delta^g$. -/
theorem _root_.CStarHopfAlgebra.haarProjection_monoidAlgebra :
    CStarHopfAlgebra.haarProjection (MonoidAlgebra ℂ G) =
      (Fintype.card G : ℂ)⁻¹ • ∑ g : G, single g (1 : ℂ) := by
  have : Fintype (⊤ : Subgroup G) := Fintype.ofFinite _
  have hcard : Nat.card (⊤ : Subgroup G) = Fintype.card G := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_congr (Equiv.Set.univ G)
  rw [← groupAlgebraSubgroupAverage_top, groupAlgebraSubgroupAverage_eq_inv,
    TauCeti.subgroupCharSum_eq_sum_of_eq_top (1 : G →* ℂ) ⊤ rfl, hcard]
  simp [MonoidAlgebra.of_apply]

end HaarProjectionFormula

/-! ### 2. Positive-Definite Functionals and Dual Kawada--Itô Classification on $\mathbb{C}[G]$ -/

section PosDefFunctionals
variable {G : Type*} [Group G] [Finite G]

/-- The weak-$*$ linear functional $\omega_u \in \mathrm{WeakDual}\ \mathbb{C}\ \mathbb{C}[G]$
associated with a function $u \colon G \to \mathbb{C}$, sending $\sum_g c_g \delta^g$ to
$\sum_g c_g u(g)$. -/
def posDefFunctional (u : G → ℂ) : WeakDual ℂ (MonoidAlgebra ℂ G) :=
  StrongDual.toWeakDual (groupLinear u).toContinuousLinearMap

/-- Definitional unfolding of `MonoidAlgebra.posDefFunctional`. -/
theorem posDefFunctional_def (u : G → ℂ) :
    posDefFunctional u = StrongDual.toWeakDual (groupLinear u).toContinuousLinearMap := rfl

@[simp, grind =]
theorem posDefFunctional_apply_eq_groupLinear (u : G → ℂ) (a : MonoidAlgebra ℂ G) :
    posDefFunctional u a = groupLinear u a := rfl

@[grind =]
theorem posDefFunctional_single (u : G → ℂ) (g : G) (c : ℂ) :
    posDefFunctional u (single g c) = c * u g :=
  groupLinear_single u g c

@[grind =]
theorem posDefFunctional_one (u : G → ℂ) : posDefFunctional u 1 = u 1 :=
  groupLinear_one u

variable (G) in
/-- Canonical $\mathbb{C}$-linear isomorphism $(G \to \mathbb{C}) \simeq_{\mathbb{C}}
\mathrm{WeakDual}\ \mathbb{C}\ \mathbb{C}[G]$ pairing functions on $G$ with functionals on
$\mathbb{C}[G]$. -/
def posDefFunctionalEquiv : (G → ℂ) ≃ₗ[ℂ] WeakDual ℂ (MonoidAlgebra ℂ G) :=
  (groupLinearEquiv G).trans
    ((LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := MonoidAlgebra ℂ G) (F' := ℂ)).trans
      (StrongDual.toWeakDual (𝕜 := ℂ) (E := MonoidAlgebra ℂ G)))

@[simp, grind =]
theorem posDefFunctionalEquiv_apply (u : G → ℂ) :
    posDefFunctionalEquiv G u = posDefFunctional u := rfl

@[simp, grind =]
theorem posDefFunctionalEquiv_symm_apply (φ : WeakDual ℂ (MonoidAlgebra ℂ G)) (g : G) :
    (posDefFunctionalEquiv G).symm φ g = φ (single g 1) := rfl

theorem posDefFunctional_basis_eval (φ : WeakDual ℂ (MonoidAlgebra ℂ G)) :
    posDefFunctional (fun g ↦ φ (single g 1)) = φ :=
  (posDefFunctionalEquiv G).apply_symm_apply φ

theorem posDefFunctional_injective : Function.Injective (posDefFunctional (G := G)) :=
  (posDefFunctionalEquiv G).injective

/-- **Positivity bridge**: `posDefFunctional u` is positive on the $C^*$-algebra $\mathbb{C}[G]$ if
and only if $u$ is of positive type (`Group.IsPositiveType u`). -/
theorem isPositive_posDefFunctional_iff (u : G → ℂ) :
    (posDefFunctional u).IsPositive ↔ Group.IsPositiveType u := by
  rw [← isPositiveFunctional_groupLinear_iff, isPositiveFunctional_iff_nonneg,
    WeakDual.isPositive_iff]
  refine ⟨fun h b ↦ h (star b * b) (star_mul_self_nonneg b), fun h a ha ↦ ?_⟩
  obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
  exact h b

/-- **State-space bridge**: `posDefFunctional u` belongs to `TauCeti.stateSpace (MonoidAlgebra ℂ G)`
if and only if `Group.IsPositiveType u` and $u(1) = 1$. -/
theorem posDefFunctional_mem_stateSpace_iff (u : G → ℂ) :
    posDefFunctional u ∈ TauCeti.stateSpace (MonoidAlgebra ℂ G) ↔
      Group.IsPositiveType u ∧ u 1 = 1 := by
  rw [TauCeti.mem_stateSpace_iff_map_one, ← WeakDual.isPositive_iff,
    isPositive_posDefFunctional_iff, posDefFunctional_one]

/-- **Markov slice of `posDefFunctional u` on basis elements**:
$T_{\omega_u}(c \delta^g) = (c u(g)) \delta^g$. -/
@[simp, grind =]
theorem markovSlice_posDefFunctional_single (u : G → ℂ) (g : G) (c : ℂ) :
    CStarHopfAlgebra.markovSlice (posDefFunctional u) (single g c) = single g (c * u g) := by
  have hsingle : single g c = c • single g (1 : ℂ) := by simp
  rw [hsingle, map_smul, CStarHopfAlgebra.markovSlice_apply_eq_lid, MonoidAlgebra.comul_single,
    Bialgebra.comul_one, Algebra.TensorProduct.one_def, TensorProduct.map_tmul, lsingle_apply,
    LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
  change c • (posDefFunctional u (single g 1) • single g (1 : ℂ)) = _
  rw [posDefFunctional_single, one_mul, smul_smul, smul_single, smul_eq_mul, mul_one]

/-- The counit state on $\mathbb{C}[G]$ corresponds to the constant function $1 \colon G \to
\mathbb{C}$. -/
theorem counitState_eq_posDefFunctional_one :
    CStarHopfAlgebra.counitState (MonoidAlgebra ℂ G) = posDefFunctional 1 := by
  apply (posDefFunctionalEquiv G).symm.injective; ext g; simp

/-- **Convolution--pointwise multiplication bridge**: $\omega_u \star \omega_v = \omega_{u \cdot
v}$. -/
@[simp, grind =]
theorem posDefFunctional_conv (u v : G → ℂ) :
    (posDefFunctional u).conv (posDefFunctional v) = posDefFunctional (u * v) := by
  apply (posDefFunctionalEquiv G).symm.injective; ext g
  simp only [posDefFunctionalEquiv_symm_apply, WeakDual.conv_apply_eq_markovSlice,
    markovSlice_posDefFunctional_single, posDefFunctional_single, one_mul, Pi.mul_apply]

/-- **Iterated convolution power bridge**: $\omega_u^{\star k} = \omega_{u^k}$ for every
$k \in \mathbb{N}$. -/
@[simp, grind =]
theorem posDefFunctional_convPow (u : G → ℂ) (k : ℕ) :
    (posDefFunctional u).convPow k = posDefFunctional (u ^ k) := by
  induction k with
  | zero => rw [WeakDual.convPow_zero, pow_zero, counitState_eq_posDefFunctional_one]
  | succ k ih => rw [WeakDual.convPow_succ, ih, posDefFunctional_conv, pow_succ']

/-- Antipode pullback of `posDefFunctional u` corresponds to $g \mapsto u(g^{-1})$. -/
@[simp, grind =]
theorem posDefFunctional_antipodePullback (u : G → ℂ) :
    (posDefFunctional u).antipodePullback = posDefFunctional (fun g ↦ u g⁻¹) := by
  apply (posDefFunctionalEquiv G).symm.injective; ext g
  simp [MonoidAlgebra.antipode_single]

/-- **Kawada--Itô dual subgroup characterization on $\mathbb{C}[G]$**: an element
$p \in \mathbb{C}[G]$ is a group-like $*$-projection if and only if
$p = e_H$ (`TauCeti.groupAlgebraSubgroupAverage ℂ H`) for a (unique) subgroup $H \le G$. -/
theorem isGroupLikeProj_monoidAlgebra_iff {p : MonoidAlgebra ℂ G} :
    CStarHopfAlgebra.IsGroupLikeProj p ↔
      ∃ (H : Subgroup G) (_ : Fintype H), p = TauCeti.groupAlgebraSubgroupAverage ℂ H := by
  classical
  refine ⟨fun hp ↦ ?_, fun ⟨H, _, hH⟩ ↦ hH ▸ isGroupLikeProj_groupAlgebraSubgroupAverage H⟩
  let φ := hp.idempotentState
  let u : G → ℂ := (posDefFunctionalEquiv G).symm φ
  have hφu : posDefFunctional u = φ := (posDefFunctionalEquiv G).apply_symm_apply φ
  obtain ⟨hu, hu1⟩ := (posDefFunctional_mem_stateSpace_iff u).mp
    (hφu ▸ hp.idempotentState_mem_stateSpace)
  have hu_idem : u * u = u := posDefFunctional_injective <| by
    rw [← posDefFunctional_conv, hφu, hp.conv_idempotentState]
  have hu_dichot (g : G) : u g = 0 ∨ u g = 1 := by
    have hmul : u g * (u g - 1) = 0 := by
      rw [mul_sub, mul_one, ← Pi.mul_apply, hu_idem, sub_self]
    exact (mul_eq_zero.mp hmul).imp id sub_eq_zero.mp
  let H : Subgroup G :=
    { carrier := {g : G | u g = 1}
      one_mem' := hu1
      mul_mem' := fun {x y} hx hy ↦
        (hu.map_mul_right_of_map_eq_one (hy.trans hu1.symm) x).trans hx
      inv_mem' := fun {x} hx ↦ by
        change u x⁻¹ = 1; rw [hu.map_inv_eq_star, show u x = 1 from hx, star_one] }
  have : Fintype H := Fintype.ofFinite H
  have hH_gl : CStarHopfAlgebra.IsGroupLikeProj (TauCeti.groupAlgebraSubgroupAverage ℂ H) :=
    isGroupLikeProj_groupAlgebraSubgroupAverage H
  have hstate_eq : hp.idempotentState = hH_gl.idempotentState := by
    apply (posDefFunctionalEquiv G).symm.injective; ext g
    change u g = hH_gl.idempotentState (single g 1)
    rw [hH_gl.idempotentState_apply, CStarHopfAlgebra.haarState_monoidAlgebra_apply,
      TauCeti.groupAlgebraSubgroupAverage_coeff, ite_eq_left H.one_mem, Ring.inverse_eq_inv,
      inv_inv]
    by_cases hg : g ∈ H
    · rw [show u g = 1 from hg, TauCeti.single_mul_groupAlgebraSubgroupAverage ℂ H ⟨g, hg⟩,
        CStarHopfAlgebra.haarState_monoidAlgebra_apply,
        TauCeti.groupAlgebraSubgroupAverage_coeff, ite_eq_left H.one_mem, Ring.inverse_eq_inv,
        mul_inv_cancel₀ (card_subgroup_ne_zero H)]
    · rw [show u g = 0 from (hu_dichot g).resolve_right hg,
        CStarHopfAlgebra.haarState_monoidAlgebra_apply]
      have hcoeff0 :
          (single g (1 : ℂ) * TauCeti.groupAlgebraSubgroupAverage ℂ H).coeff 1 = 0 := by
        rw [groupAlgebraSubgroupAverage_eq_inv,
          TauCeti.subgroupCharSum_def, mul_smul_comm, Finset.mul_sum, coeff_smul_apply,
          coeff_finset_sum, smul_eq_mul]
        have hsum0 : (∑ x : H,
            (single g (1 : ℂ) * ((1 : G →* ℂ) (x : G) • MonoidAlgebra.of ℂ G (x : G))).coeff 1) =
              0 :=
          Finset.sum_eq_zero fun x _ ↦ by
            simp only [MonoidHom.one_apply, one_smul, MonoidAlgebra.of_apply, single_mul_single,
              one_mul, coeff_single]
            exact Finsupp.single_eq_of_ne (fun hc ↦ hg <| by
              simp [eq_inv_of_mul_eq_one_left hc.symm])
        rw [hsum0, mul_zero]
      rw [hcoeff0, mul_zero]
  have hbij :=
    (CStarHopfAlgebra.idempotentStateEquivGroupLikeProj (MonoidAlgebra ℂ G)).symm.injective
      (a₁ := ⟨p, hp⟩) (a₂ := ⟨TauCeti.groupAlgebraSubgroupAverage ℂ H, hH_gl⟩)
      (Subtype.ext hstate_eq)
  exact ⟨H, inferInstance, congrArg Subtype.val hbij⟩

end PosDefFunctionals

section PosDefRieszFormula
variable {G : Type*} [Group G] [Fintype G]

/-- **Riesz density of `posDefFunctional u`** on $\mathbb{C}[G]$:
$f_{\omega_u} = \sum_{g \in G} u(g^{-1}) \delta^g$. -/
theorem rieszDensity_posDefFunctional (u : G → ℂ) :
    (posDefFunctional u).rieszDensity = ∑ g : G, single g (u g⁻¹) := by
  rw [WeakDual.rieszDensity_eq_iff]
  intro a
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul, map_add, map_add, hx, hy]
  | single x c =>
      rw [CStarHopfAlgebra.haarState_monoidAlgebra_apply, Finset.mul_sum, coeff_finset_sum,
        posDefFunctional_single, Finset.sum_eq_single x⁻¹]
      · rw [single_mul_single, mul_inv_cancel, coeff_single, Finsupp.single_eq_same, inv_inv]
      · intro g _ hgx
        rw [single_mul_single, coeff_single,
          Finsupp.single_eq_of_ne (fun hc ↦ hgx (eq_inv_of_mul_eq_one_right hc.symm))]
      · intro hx; exact False.elim (hx (Finset.mem_univ x⁻¹))

end PosDefRieszFormula
end MonoidAlgebra
end MonoidAlgebraEvaluations

/-! ### 3. The Dual Finite Quantum Group (`CStarHopfAlgebra.Dual A`) and Pontryagin Duality -/

namespace CStarHopfAlgebra

/-- The **finite-dual $C^*$-Hopf algebra** $\widehat{A}$ of a complex $C^*$-Hopf algebra $A$,
wrapped around `TauCeti.ConvolutionDual ℂ A` so that the Hopf-dual involution
$\varphi^*(a) = \overline{\varphi(S(a^*))}$ does not collide with Mathlib's antipode-free
`LinearMap.intrinsicStar`. -/
structure Dual (A : Type*) [CStarHopfAlgebra A] where
  /-- Wrap a convolution-dual element in `CStarHopfAlgebra.Dual A`. -/
  ofConvDual ::
  /-- Underlying element of `TauCeti.ConvolutionDual ℂ A`. -/
  toConvDual : TauCeti.ConvolutionDual ℂ A

namespace Dual

section AlgebraicHopf
variable {A : Type*} [CStarHopfAlgebra A]

/-- Injectivity of `CStarHopfAlgebra.Dual.toConvDual`. -/
theorem toConvDual_injective : Function.Injective (toConvDual (A := A)) :=
  fun φ ψ h ↦ by cases φ; cases ψ; cases h; rfl

/-- Function-like coercion evaluating elements of `CStarHopfAlgebra.Dual A` on $A$. -/
instance instFunLike : FunLike (Dual A) A ℂ where
  coe φ := φ.toConvDual.ofConv
  coe_injective _ _ h :=
    toConvDual_injective (WithConv.ofConv_injective (LinearMap.ext (congrFun h)))

@[ext]
theorem ext {φ ψ : Dual A} (h : ∀ a : A, φ a = ψ a) : φ = ψ := DFunLike.ext φ ψ h

/-- Underlying $\mathbb{C}$-linear functional of an element of `CStarHopfAlgebra.Dual A`. -/
def toLinearMap (φ : Dual A) : A →ₗ[ℂ] ℂ := φ.toConvDual.ofConv

@[simp, grind =] theorem toLinearMap_apply (φ : Dual A) (a : A) : φ.toLinearMap a = φ a := rfl

@[simp, grind =] theorem ofConvDual_apply (φ : TauCeti.ConvolutionDual ℂ A) (a : A) :
    (ofConvDual φ : Dual A) a = φ.ofConv a := rfl

/-- Convolution ring structure on `CStarHopfAlgebra.Dual A`. -/
instance instRing : Ring (Dual A) where
  zero := ⟨0⟩; one := ⟨1⟩; add φ ψ := ⟨φ.toConvDual + ψ.toConvDual⟩
  neg φ := ⟨-φ.toConvDual⟩; sub φ ψ := ⟨φ.toConvDual - ψ.toConvDual⟩
  mul φ ψ := ⟨φ.toConvDual * ψ.toConvDual⟩
  nsmul n φ := ⟨n • φ.toConvDual⟩; zsmul n φ := ⟨n • φ.toConvDual⟩
  npow n φ := ⟨φ.toConvDual ^ n⟩; natCast n := ⟨n⟩; intCast n := ⟨n⟩
  add_assoc _ _ _ := toConvDual_injective (add_assoc _ _ _)
  zero_add _ := toConvDual_injective (zero_add _)
  add_zero _ := toConvDual_injective (add_zero _)
  add_comm _ _ := toConvDual_injective (add_comm _ _)
  nsmul_zero _ := toConvDual_injective (zero_smul ℕ _)
  nsmul_succ _ _ := toConvDual_injective (succ_nsmul _ _)
  zsmul_zero' _ := toConvDual_injective (zero_smul ℤ _)
  zsmul_succ' _ _ := toConvDual_injective (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := toConvDual_injective (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := toConvDual_injective (neg_add_cancel _)
  sub_eq_add_neg _ _ := toConvDual_injective (sub_eq_add_neg _ _)
  mul_assoc _ _ _ := toConvDual_injective (mul_assoc _ _ _)
  one_mul _ := toConvDual_injective (one_mul _)
  mul_one _ := toConvDual_injective (mul_one _)
  zero_mul _ := toConvDual_injective (zero_mul _)
  mul_zero _ := toConvDual_injective (mul_zero _)
  left_distrib _ _ _ := toConvDual_injective (mul_add _ _ _)
  right_distrib _ _ _ := toConvDual_injective (add_mul _ _ _)
  npow_zero _ := toConvDual_injective (pow_zero _)
  npow_succ _ _ := toConvDual_injective (pow_succ _ _)
  natCast_zero := toConvDual_injective Nat.cast_zero
  natCast_succ _ := toConvDual_injective (Nat.cast_succ _)
  intCast_ofNat _ := toConvDual_injective (Int.cast_natCast _)
  intCast_negSucc _ := toConvDual_injective (Int.cast_negSucc _)

/-- Complex convolution algebra structure on `CStarHopfAlgebra.Dual A`. -/
instance instAlgebra : Algebra ℂ (Dual A) where
  smul c φ := ⟨c • φ.toConvDual⟩
  algebraMap :=
    { toFun := fun c ↦ ⟨algebraMap ℂ (TauCeti.ConvolutionDual ℂ A) c⟩,
      map_one' := toConvDual_injective (map_one (algebraMap ℂ (TauCeti.ConvolutionDual ℂ A))),
      map_mul' := fun x y ↦
        toConvDual_injective (map_mul (algebraMap ℂ (TauCeti.ConvolutionDual ℂ A)) x y),
      map_zero' := toConvDual_injective (map_zero (algebraMap ℂ (TauCeti.ConvolutionDual ℂ A))),
      map_add' := fun x y ↦
        toConvDual_injective (map_add (algebraMap ℂ (TauCeti.ConvolutionDual ℂ A)) x y) }
  commutes' c φ := toConvDual_injective (Algebra.commutes c φ.toConvDual)
  smul_def' c φ := toConvDual_injective (Algebra.smul_def c φ.toConvDual)

@[simp, grind =] theorem zero_apply (a : A) : (0 : Dual A) a = 0 := rfl

@[simp, grind =] theorem one_apply (a : A) : (1 : Dual A) a = Coalgebra.counit (R := ℂ) a := rfl

@[simp, grind =] theorem add_apply (φ ψ : Dual A) (a : A) : (φ + ψ) a = φ a + ψ a := rfl

@[simp, grind =] theorem sub_apply (φ ψ : Dual A) (a : A) : (φ - ψ) a = φ a - ψ a := rfl

@[simp, grind =] theorem neg_apply (φ : Dual A) (a : A) : (-φ) a = -φ a := rfl

@[simp, grind =] theorem smul_apply (c : ℂ) (φ : Dual A) (a : A) : (c • φ) a = c * φ a := rfl

@[simp, grind =]
theorem sum_apply {ι : Type*} (s : Finset ι) (F : ι → Dual A) (a : A) :
    (∑ i ∈ s, F i) a = ∑ i ∈ s, F i a := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, ih]

/-- Convolution evaluation formula $(\varphi \cdot \psi)(a) = \sum_i \varphi(a_{(1),i})
\psi(a_{(2),i})$. -/
theorem mul_apply_repr (φ ψ : Dual A) {a : A} {ι : Type*} (r : Coalgebra.Repr ℂ a ι) :
    (φ * ψ) a = ∑ i ∈ r.index, φ (r.left i) * ψ (r.right i) :=
  r.convMul_apply φ.toConvDual ψ.toConvDual

variable (A) in
/-- Canonical $\mathbb{C}$-algebra isomorphism `TauCeti.ConvolutionDual ℂ A ≃ₐ[ℂ] Dual A`. -/
def convDualAlgEquiv : TauCeti.ConvolutionDual ℂ A ≃ₐ[ℂ] Dual A where
  toFun := ofConvDual
  invFun := toConvDual
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (A) in
/-- Canonical $\mathbb{C}$-linear isomorphism `(A →ₗ[ℂ] ℂ) ≃ₗ[ℂ] Dual A`. -/
def ofLinearMapEquiv : (A →ₗ[ℂ] ℂ) ≃ₗ[ℂ] Dual A :=
  (WithConv.linearEquiv ℂ (Module.Dual ℂ A)).symm.trans (convDualAlgEquiv A).toLinearEquiv

@[simp, grind =] theorem ofLinearMapEquiv_apply (f : A →ₗ[ℂ] ℂ) (a : A) :
    ofLinearMapEquiv A f a = f a := rfl

@[simp, grind =] theorem ofLinearMapEquiv_symm_apply (φ : Dual A) :
    (ofLinearMapEquiv A).symm φ = φ.toLinearMap := rfl

/-- Hopf-dual $*$-ring structure $\varphi^*(a) = \overline{\varphi(S(a^*))}$ on `Dual A`. -/
instance instStarRing : StarRing (Dual A) where
  star φ := ofLinearMapEquiv A
    { toFun := fun a ↦ star (φ (HopfAlgebra.antipode ℂ (star a)))
      map_add' := fun x y ↦ by
        rw [star_add, map_add, ← φ.toLinearMap_apply, φ.toLinearMap.map_add,
          φ.toLinearMap_apply, φ.toLinearMap_apply, star_add]
      map_smul' := fun c x ↦ by
        rw [star_smul, map_smul, ← φ.toLinearMap_apply, φ.toLinearMap.map_smul,
          φ.toLinearMap_apply, star_smul, star_star, RingHom.id_apply] }
  star_involutive φ := ext fun a ↦ by
    change star (star (φ (HopfAlgebra.antipode ℂ (star (HopfAlgebra.antipode ℂ (star a)))))) = φ a
    rw [star_star, TauCeti.HopfAlgebra.antipode_star_antipode_star]
  star_add _ _ := ext fun _ ↦ star_add _ _
  star_mul φ ψ := ext fun a ↦ by
    let r := ℛ ℂ a
    have hS : Coalgebra.comul (R := ℂ) (HopfAlgebra.antipode ℂ (star a)) =
        ∑ i ∈ r.index, HopfAlgebra.antipode ℂ (star (r.right i)) ⊗ₜ[ℂ]
          HopfAlgebra.antipode ℂ (star (r.left i)) := by
      rw [TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply,
        TauCeti.StarCoalgebra.comul_star, ← r.eq, star_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [TensorProduct.star_tmul, TensorProduct.comm_tmul, TensorProduct.map_tmul]
    let rS : Coalgebra.Repr ℂ (HopfAlgebra.antipode ℂ (star a)) _ :=
      ⟨r.index, fun i ↦ HopfAlgebra.antipode ℂ (star (r.right i)),
        fun i ↦ HopfAlgebra.antipode ℂ (star (r.left i)), hS.symm⟩
    change star ((φ * ψ) (HopfAlgebra.antipode ℂ (star a))) = _
    rw [mul_apply_repr φ ψ rS, mul_apply_repr _ _ r, star_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ star_mul _ _

/-- Conjugate-linear `StarModule ℂ` structure on `CStarHopfAlgebra.Dual A`. -/
instance instStarModule : StarModule ℂ (Dual A) where
  star_smul c φ := ext fun a ↦ by
    change star (c * φ (HopfAlgebra.antipode ℂ (star a))) =
      star c * star (φ (HopfAlgebra.antipode ℂ (star a)))
    rw [star_mul, mul_comm]

@[simp, grind =]
theorem star_apply (φ : Dual A) (a : A) :
    (star φ) a = star (φ (HopfAlgebra.antipode ℂ (star a))) := rfl

section FiniteDimHopf
variable [FiniteDimensional ℂ A]

/-- Finite-dimensionality of `CStarHopfAlgebra.Dual A` over $\mathbb{C}$. -/
instance instFiniteDimensional : FiniteDimensional ℂ (Dual A) :=
  Module.Finite.equiv (ofLinearMapEquiv A)

variable (A) in
/-- Canonical pairing isomorphism `Dual A ⊗[ℂ] Dual A ≃ₗ[ℂ] Module.Dual ℂ (A ⊗[ℂ] A)`. -/
def dualEvalTensor : Dual A ⊗[ℂ] Dual A ≃ₗ[ℂ] Module.Dual ℂ (A ⊗[ℂ] A) :=
  (TensorProduct.congr (convDualAlgEquiv A).symm.toLinearEquiv
    (convDualAlgEquiv A).symm.toLinearEquiv).trans
    (TauCeti.ConvolutionDual.dualDistribEquiv ℂ A)

@[simp, grind =]
theorem dualEvalTensor_tmul (φ ψ : Dual A) (x y : A) :
    dualEvalTensor A (φ ⊗ₜ[ℂ] ψ) (x ⊗ₜ[ℂ] y) = φ x * ψ y :=
  TauCeti.ConvolutionDual.dualDistribEquiv_tmul_apply ℂ A φ.toConvDual ψ.toConvDual x y

/-- Coalgebra structure on `CStarHopfAlgebra.Dual A` transported from `TauCeti.ConvolutionDual`. -/
instance instCoalgebra : Coalgebra ℂ (Dual A) where
  comul := TensorProduct.map (convDualAlgEquiv A).toLinearMap (convDualAlgEquiv A).toLinearMap ∘ₗ
    Coalgebra.comul (R := ℂ) ∘ₗ (convDualAlgEquiv A).symm.toLinearMap
  counit := Coalgebra.counit (R := ℂ) ∘ₗ (convDualAlgEquiv A).symm.toLinearMap
  coassoc := by
    let e := (convDualAlgEquiv A).toLinearEquiv
    have h1 : (TensorProduct.map e.toLinearMap e.toLinearMap ∘ₗ Coalgebra.comul (R := ℂ) ∘ₗ
        e.symm.toLinearMap).rTensor (Dual A) ∘ₗ TensorProduct.map e.toLinearMap e.toLinearMap =
        TensorProduct.map (TensorProduct.map e.toLinearMap e.toLinearMap) e.toLinearMap ∘ₗ
          (Coalgebra.comul (R := ℂ)).rTensor _ :=
      TensorProduct.ext' fun _ _ ↦ by simp [e]
    have h2 : (TensorProduct.map e.toLinearMap e.toLinearMap ∘ₗ Coalgebra.comul (R := ℂ) ∘ₗ
        e.symm.toLinearMap).lTensor (Dual A) ∘ₗ TensorProduct.map e.toLinearMap e.toLinearMap =
        TensorProduct.map e.toLinearMap (TensorProduct.map e.toLinearMap e.toLinearMap) ∘ₗ
          (Coalgebra.comul (R := ℂ)).lTensor _ :=
      TensorProduct.ext' fun _ _ ↦ by simp [e]
    have hassoc : (TensorProduct.assoc ℂ (Dual A) (Dual A) (Dual A)).toLinearMap ∘ₗ
        TensorProduct.map (TensorProduct.map e.toLinearMap e.toLinearMap) e.toLinearMap =
        TensorProduct.map e.toLinearMap (TensorProduct.map e.toLinearMap e.toLinearMap) ∘ₗ
          (TensorProduct.assoc ℂ _ _ _).toLinearMap :=
      TensorProduct.ext_threefold fun _ _ _ ↦ rfl
    ext φ; simp only [LinearMap.comp_apply]
    calc (TensorProduct.assoc ℂ (Dual A) (Dual A) (Dual A)).toLinearMap
            (((TensorProduct.map e.toLinearMap e.toLinearMap ∘ₗ Coalgebra.comul (R := ℂ) ∘ₗ
              e.symm.toLinearMap).rTensor (Dual A) ∘ₗ
              TensorProduct.map e.toLinearMap e.toLinearMap) (Coalgebra.comul (e.symm φ)))
        = TensorProduct.map e.toLinearMap (TensorProduct.map e.toLinearMap e.toLinearMap)
            (TensorProduct.assoc ℂ _ _ _ ((Coalgebra.comul (R := ℂ)).rTensor _
              (Coalgebra.comul (e.symm φ)))) := by
          rw [h1, ← LinearMap.comp_apply, ← LinearMap.comp_assoc, hassoc]; rfl
      _ = ((TensorProduct.map e.toLinearMap e.toLinearMap ∘ₗ Coalgebra.comul (R := ℂ) ∘ₗ
            e.symm.toLinearMap).lTensor (Dual A) ∘ₗ
            TensorProduct.map e.toLinearMap e.toLinearMap) (Coalgebra.comul (e.symm φ)) := by
          rw [Coalgebra.coassoc_apply (R := ℂ) (a := e.symm φ)]
          exact (LinearMap.congr_fun h2 _).symm
  rTensor_counit_comp_comul := by
    let e := (convDualAlgEquiv A).toLinearEquiv
    have hr : (Coalgebra.counit (R := ℂ) ∘ₗ e.symm.toLinearMap).rTensor (Dual A) ∘ₗ
        TensorProduct.map e.toLinearMap e.toLinearMap =
        TensorProduct.map LinearMap.id e.toLinearMap ∘ₗ (Coalgebra.counit (R := ℂ)).rTensor _ :=
      TensorProduct.ext' fun x y ↦ by
        simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.rTensor_tmul,
          LinearMap.id_apply]
        rfl
    ext φ
    have h0 := LinearMap.congr_fun hr (Coalgebra.comul (R := ℂ) (e.symm φ))
    simp only [LinearMap.comp_apply, Coalgebra.rTensor_counit_comul, TensorProduct.map_tmul,
      LinearMap.id_apply] at h0
    exact h0.trans (by simp [e])
  lTensor_counit_comp_comul := by
    let e := (convDualAlgEquiv A).toLinearEquiv
    have hl : (Coalgebra.counit (R := ℂ) ∘ₗ e.symm.toLinearMap).lTensor (Dual A) ∘ₗ
        TensorProduct.map e.toLinearMap e.toLinearMap =
        TensorProduct.map e.toLinearMap LinearMap.id ∘ₗ (Coalgebra.counit (R := ℂ)).lTensor _ :=
      TensorProduct.ext' fun x y ↦ by
        simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.lTensor_tmul,
          LinearMap.id_apply]
        rfl
    ext φ
    have h0 := LinearMap.congr_fun hl (Coalgebra.comul (R := ℂ) (e.symm φ))
    simp only [LinearMap.comp_apply, Coalgebra.lTensor_counit_comul, TensorProduct.map_tmul,
      LinearMap.id_apply] at h0
    exact h0.trans (by simp [e])

@[simp, grind =]
theorem counit_apply (φ : Dual A) : Coalgebra.counit (R := ℂ) φ = φ 1 := rfl

@[simp, grind =]
theorem dualEvalTensor_comul (φ : Dual A) (x y : A) :
    dualEvalTensor A (Coalgebra.comul (R := ℂ) φ) (x ⊗ₜ[ℂ] y) = φ (x * y) := by
  have hcongr : (TensorProduct.congr (convDualAlgEquiv A).symm.toLinearEquiv
      (convDualAlgEquiv A).symm.toLinearEquiv) (Coalgebra.comul (R := ℂ) φ) =
      Coalgebra.comul (R := ℂ) φ.toConvDual := by
    have hcomp : (TensorProduct.congr (convDualAlgEquiv A).symm.toLinearEquiv
        (convDualAlgEquiv A).symm.toLinearEquiv).toLinearMap ∘ₗ
        TensorProduct.map (convDualAlgEquiv A).toLinearMap (convDualAlgEquiv A).toLinearMap =
        LinearMap.id := TensorProduct.ext' fun _ _ ↦ rfl
    exact LinearMap.congr_fun hcomp (Coalgebra.comul (R := ℂ) φ.toConvDual)
  change TauCeti.ConvolutionDual.dualDistribEquiv ℂ A
    ((TensorProduct.congr (convDualAlgEquiv A).symm.toLinearEquiv
      (convDualAlgEquiv A).symm.toLinearEquiv) (Coalgebra.comul (R := ℂ) φ)) (x ⊗ₜ[ℂ] y) =
    φ (x * y)
  rw [hcongr, TauCeti.ConvolutionDual.dualDistribEquiv_comul_apply ℂ A]; rfl

private lemma dualEvalTensor_mul (u v : Dual A ⊗[ℂ] Dual A) {a : A} {ι : Type*}
    (ra : Coalgebra.Repr ℂ a ι) {b : A} {κ : Type*} (rb : Coalgebra.Repr ℂ b κ) :
    dualEvalTensor A (u * v) (a ⊗ₜ[ℂ] b) =
      ∑ i ∈ ra.index, ∑ j ∈ rb.index,
        dualEvalTensor A u (ra.left i ⊗ₜ[ℂ] rb.left j) *
          dualEvalTensor A v (ra.right i ⊗ₜ[ℂ] rb.right j) := by
  induction u using TensorProduct.inductionOn with
  | add u₁ u₂ ih₁ ih₂ =>
      simp only [add_mul, map_add, LinearMap.add_apply, ih₁, ih₂, ← Finset.sum_add_distrib]
  | tmul φ₁ φ₂ =>
    induction v using TensorProduct.inductionOn with
    | add v₁ v₂ jh₁ jh₂ =>
        simp only [mul_add, map_add, LinearMap.add_apply, jh₁, jh₂, ← Finset.sum_add_distrib]
    | tmul ψ₁ ψ₂ =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, dualEvalTensor_tmul,
          mul_apply_repr φ₁ ψ₁ ra, mul_apply_repr φ₂ ψ₂ rb, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [dualEvalTensor_tmul, dualEvalTensor_tmul]; ring

/-- Bialgebra structure on `CStarHopfAlgebra.Dual A`. -/
instance instBialgebra : Bialgebra ℂ (Dual A) :=
  Bialgebra.mk' ℂ (Dual A) (by rw [counit_apply, one_apply, Bialgebra.counit_one])
    (fun {φ ψ} ↦ by
      have h1 : Coalgebra.comul (R := ℂ) (1 : A) =
          ∑ _i ∈ ({()} : Finset Unit), (1 : A) ⊗ₜ[ℂ] 1 := by
        simp [Algebra.TensorProduct.one_def]
      rw [counit_apply, counit_apply, counit_apply,
        mul_apply_repr φ ψ ⟨{()}, fun _ ↦ 1, fun _ ↦ 1, h1.symm⟩, Finset.sum_singleton])
    (by
      apply (dualEvalTensor A).injective
      refine TensorProduct.ext' fun x y ↦ ?_
      rw [dualEvalTensor_comul, Algebra.TensorProduct.one_def, dualEvalTensor_tmul,
        one_apply, one_apply, Bialgebra.counit_mul]; rfl)
    (fun {φ ψ} ↦ by
      apply (dualEvalTensor A).injective
      refine TensorProduct.ext' fun x y ↦ ?_
      let rx := ℛ ℂ x; let ry := ℛ ℂ y
      have hxy : Coalgebra.comul (R := ℂ) (x * y) =
          ∑ p ∈ rx.index ×ˢ ry.index,
            (rx.left p.1 * ry.left p.2) ⊗ₜ[ℂ] (rx.right p.1 * ry.right p.2) := by
        rw [Bialgebra.comul_mul, ← rx.eq, ← ry.eq, Finset.sum_mul, Finset.sum_product]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ Algebra.TensorProduct.tmul_mul_tmul _ _ _ _
      rw [dualEvalTensor_comul, dualEvalTensor_mul _ _ rx ry,
        mul_apply_repr φ ψ ⟨rx.index ×ˢ ry.index, fun p ↦ rx.left p.1 * ry.left p.2,
          fun p ↦ rx.right p.1 * ry.right p.2, hxy.symm⟩, Finset.sum_product]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [dualEvalTensor_comul, dualEvalTensor_comul])

/-- Hopf algebra structure on `CStarHopfAlgebra.Dual A` with antipode $(\widehat{S}\varphi)(a) =
\varphi(S(a))$. -/
instance instHopfAlgebra : HopfAlgebra ℂ (Dual A) where
  __ := instBialgebra
  antipode := (convDualAlgEquiv A).toLinearMap ∘ₗ
    HopfAlgebra.antipode ℂ (A := TauCeti.ConvolutionDual ℂ A) ∘ₗ
      (convDualAlgEquiv A).symm.toLinearMap
  mul_antipode_rTensor_comul := by
    let e := convDualAlgEquiv A
    let S₀ := HopfAlgebra.antipode ℂ (A := TauCeti.ConvolutionDual ℂ A)
    have hmul : LinearMap.mul' ℂ (Dual A) ∘ₗ TensorProduct.map e.toLinearMap e.toLinearMap =
        e.toLinearMap ∘ₗ LinearMap.mul' ℂ _ :=
      TensorProduct.ext' fun u v ↦ (map_mul e u v).symm
    have hr : (e.toLinearMap ∘ₗ S₀ ∘ₗ e.symm.toLinearMap).rTensor (Dual A) ∘ₗ
        TensorProduct.map e.toLinearMap e.toLinearMap =
        TensorProduct.map e.toLinearMap e.toLinearMap ∘ₗ S₀.rTensor _ :=
      TensorProduct.ext' fun _ _ ↦ rfl
    ext φ a
    have h1 := LinearMap.congr_fun hr (Coalgebra.comul (R := ℂ) (e.symm φ))
    have h2 := LinearMap.congr_fun hmul (S₀.rTensor _ (Coalgebra.comul (R := ℂ) (e.symm φ)))
    have h3 : (LinearMap.mul' ℂ (Dual A) ∘ₗ
        (e.toLinearMap ∘ₗ S₀ ∘ₗ e.symm.toLinearMap).rTensor (Dual A) ∘ₗ
        Coalgebra.comul (R := ℂ)) φ =
        (Algebra.linearMap ℂ (Dual A) ∘ₗ Coalgebra.counit (R := ℂ)) φ := by
      change LinearMap.mul' ℂ (Dual A) (((e.toLinearMap ∘ₗ S₀ ∘ₗ e.symm.toLinearMap).rTensor
        (Dual A) ∘ₗ TensorProduct.map e.toLinearMap e.toLinearMap)
        (Coalgebra.comul (R := ℂ) (e.symm φ))) = _
      rw [h1]
      change (LinearMap.mul' ℂ (Dual A) ∘ₗ TensorProduct.map e.toLinearMap e.toLinearMap)
        (S₀.rTensor _ (Coalgebra.comul (R := ℂ) (e.symm φ))) = _
      rw [h2, LinearMap.comp_apply, HopfAlgebra.mul_antipode_rTensor_comul_apply]
      exact e.commutes (Coalgebra.counit (R := ℂ) (e.symm φ))
    exact congrArg (· a) h3
  mul_antipode_lTensor_comul := by
    let e := convDualAlgEquiv A
    let S₀ := HopfAlgebra.antipode ℂ (A := TauCeti.ConvolutionDual ℂ A)
    have hmul : LinearMap.mul' ℂ (Dual A) ∘ₗ TensorProduct.map e.toLinearMap e.toLinearMap =
        e.toLinearMap ∘ₗ LinearMap.mul' ℂ _ :=
      TensorProduct.ext' fun u v ↦ (map_mul e u v).symm
    have hl : (e.toLinearMap ∘ₗ S₀ ∘ₗ e.symm.toLinearMap).lTensor (Dual A) ∘ₗ
        TensorProduct.map e.toLinearMap e.toLinearMap =
        TensorProduct.map e.toLinearMap e.toLinearMap ∘ₗ S₀.lTensor _ :=
      TensorProduct.ext' fun _ _ ↦ rfl
    ext φ a
    have h1 := LinearMap.congr_fun hl (Coalgebra.comul (R := ℂ) (e.symm φ))
    have h2 := LinearMap.congr_fun hmul (S₀.lTensor _ (Coalgebra.comul (R := ℂ) (e.symm φ)))
    have h3 : (LinearMap.mul' ℂ (Dual A) ∘ₗ
        (e.toLinearMap ∘ₗ S₀ ∘ₗ e.symm.toLinearMap).lTensor (Dual A) ∘ₗ
        Coalgebra.comul (R := ℂ)) φ =
        (Algebra.linearMap ℂ (Dual A) ∘ₗ Coalgebra.counit (R := ℂ)) φ := by
      change LinearMap.mul' ℂ (Dual A) (((e.toLinearMap ∘ₗ S₀ ∘ₗ e.symm.toLinearMap).lTensor
        (Dual A) ∘ₗ TensorProduct.map e.toLinearMap e.toLinearMap)
        (Coalgebra.comul (R := ℂ) (e.symm φ))) = _
      rw [h1]
      change (LinearMap.mul' ℂ (Dual A) ∘ₗ TensorProduct.map e.toLinearMap e.toLinearMap)
        (S₀.lTensor _ (Coalgebra.comul (R := ℂ) (e.symm φ))) = _
      rw [h2, LinearMap.comp_apply, HopfAlgebra.mul_antipode_lTensor_comul_apply]
      exact e.commutes (Coalgebra.counit (R := ℂ) (e.symm φ))
    exact congrArg (· a) h3

@[simp, grind =]
theorem antipode_apply (φ : Dual A) (a : A) :
    (HopfAlgebra.antipode ℂ φ) a = φ (HopfAlgebra.antipode ℂ a) :=
  TauCeti.ConvolutionDual.antipode_apply ℂ A φ.toConvDual a

private lemma dualEvalTensor_star (w : Dual A ⊗[ℂ] Dual A) (x y : A) :
    dualEvalTensor A (star w) (x ⊗ₜ[ℂ] y) =
      star (dualEvalTensor A w
        (HopfAlgebra.antipode ℂ (star x) ⊗ₜ[ℂ] HopfAlgebra.antipode ℂ (star y))) := by
  induction w using TensorProduct.inductionOn with
  | add w₁ w₂ ih₁ ih₂ =>
      rw [star_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ih₁, ih₂, star_add]
  | tmul φ ψ =>
      rw [TensorProduct.star_tmul, dualEvalTensor_tmul, dualEvalTensor_tmul,
        star_apply, star_apply, star_mul, mul_comm]

/-- $*$-coalgebra compatibility $\Delta(\varphi^*) = \Delta(\varphi)^*$ on `Dual A`. -/
instance instStarCoalgebra : TauCeti.StarCoalgebra ℂ (Dual A) where
  comul_star φ := by
    apply (dualEvalTensor A).injective
    refine TensorProduct.ext' fun x y ↦ ?_
    rw [dualEvalTensor_comul, dualEvalTensor_star, dualEvalTensor_comul, star_apply,
      star_mul, HopfAlgebra.antipode_mul_antidistrib]

private def toWeakDual (φ : Dual A) : WeakDual ℂ A :=
  StrongDual.toWeakDual φ.toLinearMap.toContinuousLinearMap

private lemma toWeakDual_apply (φ : Dual A) (a : A) : toWeakDual φ a = φ a := rfl

private lemma toWeakDual_mul (φ ψ : Dual A) :
    toWeakDual (φ * ψ) = (toWeakDual φ).conv (toWeakDual ψ) :=
  DFunLike.ext _ _ fun a ↦ (mul_apply_repr φ ψ (ℛ ℂ a)).trans
    ((toWeakDual φ).conv_apply_repr (toWeakDual ψ) (ℛ ℂ a)).symm

end FiniteDimHopf
end AlgebraicHopf

section DualCStarHopf
variable (A : Type*) [CStarHopfAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [FiniteDimensional ℂ A]

private lemma rieszDensity_toWeakDual_star (φ : Dual A) :
    (toWeakDual (star φ)).rieszDensity =
      HopfAlgebra.antipode ℂ (star (toWeakDual φ).rieszDensity) := by
  rw [WeakDual.rieszDensity_eq_iff]
  intro a
  have h1 : haarState A (a * HopfAlgebra.antipode ℂ (star (toWeakDual φ).rieszDensity)) =
      haarState A (star (toWeakDual φ).rieszDensity * HopfAlgebra.antipode ℂ a) := by
    rw [← haarState_antipode (a * _), HopfAlgebra.antipode_mul_antidistrib, antipode_antipode]
  have h2 : star (toWeakDual φ).rieszDensity * HopfAlgebra.antipode ℂ a =
      star (HopfAlgebra.antipode ℂ (star a) * (toWeakDual φ).rieszDensity) := by
    rw [star_mul, antipode_star, star_star]
  rw [h1, h2, isPositive_haarState.map_star, haarState_mul_rieszDensity, toWeakDual_apply,
    toWeakDual_apply, star_apply]

/-- The **dual Haar positive functional** $\widehat{\pi}(\varphi) = \varphi(\eta_A)$ on
`CStarHopfAlgebra.Dual A`, evaluating functionals at `haarProjection A`. -/
def dualHaarFunctional : TauCeti.StarPositiveFunctional (Dual A) where
  toLinearMap :=
    { toFun := fun φ ↦ φ (haarProjection A)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  square_nonneg φ := by
    let f := (toWeakDual φ).rieszDensity
    have hconv : (star φ * φ) (haarProjection A) =
        haarState A (haarProjection A *
          densityConv (HopfAlgebra.antipode ℂ (star f)) f) := by
      rw [← toWeakDual_apply (star φ * φ), toWeakDual_mul, ← haarState_mul_rieszDensity,
        WeakDual.rieszDensity_conv, rieszDensity_toWeakDual_star]
    have hcounit : Coalgebra.counit (R := ℂ) (densityConv (HopfAlgebra.antipode ℂ (star f)) f) =
        haarState A (star f * f) := by
      let rf := ℛ ℂ f
      have hrf : ∑ i ∈ rf.index, Coalgebra.counit (R := ℂ) (rf.right i) • rf.left i = f := by
        simpa only [map_sum, TensorProduct.rid_tmul, one_smul] using
          congrArg (TensorProduct.rid ℂ A) (Coalgebra.sum_tmul_counit_eq rf)
      rw [densityConv_apply_repr _ rf, map_sum]
      calc ∑ i ∈ rf.index, Coalgebra.counit (R := ℂ)
              (haarState A (HopfAlgebra.antipode ℂ (rf.left i) *
                HopfAlgebra.antipode ℂ (star f)) • rf.right i)
          = ∑ i ∈ rf.index,
              haarState A (HopfAlgebra.antipode ℂ (rf.left i) *
                HopfAlgebra.antipode ℂ (star f)) *
                Coalgebra.counit (R := ℂ) (rf.right i) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
        _ = haarState A (HopfAlgebra.antipode ℂ
              (∑ i ∈ rf.index, Coalgebra.counit (R := ℂ) (rf.right i) • rf.left i) *
              HopfAlgebra.antipode ℂ (star f)) := by
            rw [map_sum, Finset.sum_mul, map_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [map_smul, smul_mul_assoc, map_smul, smul_eq_mul, mul_comm]
        _ = haarState A (star f * f) := by
            rw [hrf, ← HopfAlgebra.antipode_mul_antidistrib, haarState_antipode]
    change 0 ≤ (star φ * φ) (haarProjection A)
    rw [hconv, haarProjection_mul, map_smul, smul_eq_mul, hcounit]
    exact mul_nonneg (isPositive_haarState _ (star_mul_self_nonneg f))
      haarState_haarProjection_pos.le

@[simp, grind =]
theorem dualHaarFunctional_apply (φ : Dual A) :
    dualHaarFunctional A φ = φ (haarProjection A) := rfl

private lemma lid_rTensor_dualHaarFunctional (w : Dual A ⊗[ℂ] Dual A) (a : A) :
    (TensorProduct.lid ℂ (Dual A) ((dualHaarFunctional A).toLinearMap.rTensor (Dual A) w)) a =
      dualEvalTensor A w (haarProjection A ⊗ₜ[ℂ] a) := by
  induction w using TensorProduct.inductionOn with
  | add w₁ w₂ ih₁ ih₂ => rw [map_add, map_add, add_apply, map_add, LinearMap.add_apply, ih₁, ih₂]
  | tmul φ ψ =>
      rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, smul_apply, dualEvalTensor_tmul]; rfl

private lemma rid_lTensor_dualHaarFunctional (w : Dual A ⊗[ℂ] Dual A) (a : A) :
    (TensorProduct.rid ℂ (Dual A) ((dualHaarFunctional A).toLinearMap.lTensor (Dual A) w)) a =
      dualEvalTensor A w (a ⊗ₜ[ℂ] haarProjection A) := by
  induction w using TensorProduct.inductionOn with
  | add w₁ w₂ ih₁ ih₂ => rw [map_add, map_add, add_apply, map_add, LinearMap.add_apply, ih₁, ih₂]
  | tmul φ ψ =>
      rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, smul_apply, dualEvalTensor_tmul,
        mul_comm]; rfl

/-- `dualHaarFunctional A` is a Woronowicz Haar state on `CStarHopfAlgebra.Dual A`. -/
theorem isHaarState_dualHaarFunctional : (dualHaarFunctional A).IsHaarState := by
  refine ⟨by rw [dualHaarFunctional_apply, one_apply, counit_haarProjection],
    LinearMap.isTwoSidedInvariantIntegral_iff.mpr
      ⟨LinearMap.isLeftInvariantIntegral_iff.mpr fun φ ↦ ext fun a ↦ ?_,
       LinearMap.isRightInvariantIntegral_iff.mpr fun φ ↦ ext fun a ↦ ?_⟩⟩
  · rw [rid_lTensor_dualHaarFunctional, dualEvalTensor_comul, mul_haarProjection,
      ← φ.toLinearMap_apply, φ.toLinearMap.map_smul, φ.toLinearMap_apply, smul_eq_mul,
      smul_apply, one_apply, mul_comm]; rfl
  · rw [lid_rTensor_dualHaarFunctional, dualEvalTensor_comul, haarProjection_mul,
      ← φ.toLinearMap_apply, φ.toLinearMap.map_smul, φ.toLinearMap_apply, smul_eq_mul,
      smul_apply, one_apply, mul_comm]; rfl

/-- Faithful GNS left regular $*$-representation of `CStarHopfAlgebra.Dual A`. -/
def dualLeftRegularRep :
    Dual A →⋆ₐ[ℂ] ((dualHaarFunctional A).HilbertGNS →L[ℂ] (dualHaarFunctional A).HilbertGNS) :=
  (dualHaarFunctional A).haarRepresentation
    (isHaarState_dualHaarFunctional A).isRightInvariantIntegral

theorem dualLeftRegularRep_injective : Function.Injective (dualLeftRegularRep A) :=
  (isHaarState_dualHaarFunctional A).haarRepresentation_injective

/-- Induced `NormedRing` structure on `CStarHopfAlgebra.Dual A`. -/
instance instNormedRing : NormedRing (Dual A) :=
  NormedRing.induced (Dual A)
    ((dualHaarFunctional A).HilbertGNS →L[ℂ] (dualHaarFunctional A).HilbertGNS)
    (dualLeftRegularRep A).toRingHom (dualLeftRegularRep_injective A)

/-- Induced `NormedAlgebra ℂ` structure on `CStarHopfAlgebra.Dual A`. -/
instance instNormedAlgebra : NormedAlgebra ℂ (Dual A) :=
  NormedAlgebra.induced ℂ (Dual A)
    ((dualHaarFunctional A).HilbertGNS →L[ℂ] (dualHaarFunctional A).HilbertGNS)
    (dualLeftRegularRep A).toAlgHom

/-- Induced `CStarRing` identity on `CStarHopfAlgebra.Dual A`. -/
instance instCStarRing : CStarRing (Dual A) where
  norm_mul_self_le φ := by
    let H := (dualHaarFunctional A).HilbertGNS
    change ‖(dualLeftRegularRep A φ : H →L[ℂ] H)‖ * ‖(dualLeftRegularRep A φ : H →L[ℂ] H)‖ ≤
      ‖(dualLeftRegularRep A (star φ * φ) : H →L[ℂ] H)‖
    rw [map_mul, map_star]
    exact CStarRing.norm_mul_self_le (x := (dualLeftRegularRep A φ : H →L[ℂ] H))

/-- Completeness of `CStarHopfAlgebra.Dual A`. -/
instance instCompleteSpace : CompleteSpace (Dual A) :=
  FiniteDimensional.completeSpace ℂ (Dual A)

/-- Canonical `CStarAlgebra` structure on `CStarHopfAlgebra.Dual A`. -/
instance instCStarAlgebra : CStarAlgebra (Dual A) where

/-- Spectral partial order on `CStarHopfAlgebra.Dual A`. -/
instance instPartialOrder : PartialOrder (Dual A) :=
  CStarAlgebra.spectralOrder (Dual A)

/-- `StarOrderedRing` structure on `CStarHopfAlgebra.Dual A`. -/
instance instStarOrderedRing : StarOrderedRing (Dual A) :=
  CStarAlgebra.spectralOrderedRing (Dual A)

/-- **Dual finite quantum group $C^*$-Hopf algebra instance** on `CStarHopfAlgebra.Dual A`. -/
instance instCStarHopfAlgebra : CStarHopfAlgebra (Dual A) where

end DualCStarHopf
end Dual

section DualEvaluations
variable {A : Type*} [CStarHopfAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [FiniteDimensional ℂ A]

/-- **Haar state evaluation on $\widehat{A}$**: $\pi_{\widehat{A}}(\varphi) = \varphi(\eta_A)$. -/
@[simp, grind =]
theorem haarState_dual_apply (φ : Dual A) : haarState (Dual A) φ = φ (haarProjection A) := by
  let π₀ : WeakDual ℂ (Dual A) :=
    StrongDual.toWeakDual (Dual.dualHaarFunctional A).toLinearMap.toContinuousLinearMap
  have h1 : π₀ 1 = 1 := (Dual.isHaarState_dualHaarFunctional A).map_one
  have hL : (WeakDual.toStrongDual π₀ : Dual A →ₗ[ℂ] ℂ).IsLeftInvariantIntegral :=
    (Dual.isHaarState_dualHaarFunctional A).isLeftInvariantIntegral
  have heq := eq_haarState_of_isLeftInvariantIntegral h1 hL
  exact (DFunLike.congr_fun heq φ).symm

/-- **Haar projection evaluation on $\widehat{A}$**: the Haar projection of `Dual A` is the
functional `haarState A`. -/
@[simp, grind =]
theorem haarProjection_dual_apply (a : A) : haarProjection (Dual A) a = haarState A a := by
  let ηDual : Dual A := Dual.ofLinearMapEquiv A (WeakDual.toStrongDual (haarState A) : A →ₗ[ℂ] ℂ)
  have hη_apply (x : A) : ηDual x = haarState A x := rfl
  have hη_weak : Dual.toWeakDual ηDual = haarState A := DFunLike.ext _ _ hη_apply
  have hstar : IsSelfAdjoint ηDual := Dual.ext fun x ↦ by
    rw [Dual.star_apply, hη_apply, hη_apply, haarState_antipode, isPositive_haarState.map_star,
      star_star]
  have hleft (φ : Dual A) : φ * ηDual = Coalgebra.counit (R := ℂ) φ • ηDual := Dual.ext fun x ↦ by
    rw [← Dual.toWeakDual_apply (φ * ηDual), Dual.toWeakDual_mul, hη_weak,
      WeakDual.conv_apply_eq_markovSlice]
    have hinv := apply_markovSlice_of_isLeftInvariantIntegral (Dual.toWeakDual φ)
      isLeftInvariantIntegral_haarState x
    exact hinv
  have hright (φ : Dual A) : ηDual * φ = Coalgebra.counit (R := ℂ) φ • ηDual := Dual.ext fun x ↦ by
    rw [← Dual.toWeakDual_apply (ηDual * φ), Dual.toWeakDual_mul, hη_weak,
      WeakDual.conv_apply_eq_markovSlice, markovSlice_haarState, map_smul, smul_eq_mul,
      Dual.toWeakDual_apply, Dual.smul_apply, Dual.counit_apply, hη_apply, mul_comm]
  have hidem : IsIdempotentElem ηDual := by
    rw [IsIdempotentElem, hleft ηDual, Dual.counit_apply, hη_apply, haarState_one, one_smul]
  have heq : haarProjection (Dual A) = ηDual :=
    (existsUnique_haarProjection (A := Dual A)).unique
      ⟨isStarProjection_haarProjection,
        fun φ ↦ ⟨mul_haarProjection φ, haarProjection_mul φ⟩, counit_haarProjection⟩
      ⟨⟨hidem, hstar⟩, fun φ ↦ ⟨hleft φ, hright φ⟩,
        by rw [Dual.counit_apply, hη_apply, haarState_one]⟩
  exact (DFunLike.congr_fun heq a).trans (hη_apply a)

end DualEvaluations

/-! #### Pontryagin--Fourier Group Duality $\widehat{C(G)} \cong \mathbb{C}[G]$ -/

section PontryaginGroupDuality
open scoped MonoidAlgebra

private lemma coeff_sum_single_univ {G : Type*} [Fintype G] (c : G → ℂ) (g : G) :
    (∑ x : G, MonoidAlgebra.single x (c x)).coeff g = c g := by
  have hsum : ∀ (u : Finset G),
      (∑ x ∈ u, MonoidAlgebra.single x (c x)).coeff g =
        ∑ x ∈ u, (MonoidAlgebra.single x (c x)).coeff g := fun u ↦ by
    classical
    induction u using Finset.induction with
    | empty => rfl
    | insert x u hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx, MonoidAlgebra.coeff_add,
          add_apply, ih]
  rw [hsum, Finset.sum_eq_single g]
  · rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  · intro x _ hxg; rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hxg.symm]
  · intro hg; exact False.elim (hg (Finset.mem_univ g))

variable (G : Type*) [Group G] [Fintype G]

/-- **Pontryagin--Fourier $*$-algebra isomorphism** identifying the finite dual
`CStarHopfAlgebra.Dual (GroupFunctionAlgebra G)` of $C(G)$ with the group $C^*$-Hopf algebra
`MonoidAlgebra ℂ G` via $\varphi \mapsto \sum_{g \in G} \varphi(\delta_g)\,\delta^g$. -/
def dualGroupFunctionAlgebraStarAlgEquiv :
    Dual (GroupFunctionAlgebra G) ≃⋆ₐ[ℂ] MonoidAlgebra ℂ G where
  toFun φ := ∑ g : G, MonoidAlgebra.single g (φ (GroupFunctionAlgebra.delta g))
  invFun a := Dual.ofLinearMapEquiv (GroupFunctionAlgebra G)
    { toFun := fun f ↦ ∑ g : G, a.coeff g * f g
      map_add' := fun _ _ ↦ by simp only [GroupFunctionAlgebra.add_apply, mul_add,
        Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp only [GroupFunctionAlgebra.smul_apply, RingHom.id_apply,
        ← Finset.mul_sum, smul_eq_mul, mul_left_comm] }
  left_inv φ := Dual.ext fun f ↦ by
    rw [Dual.ofLinearMapEquiv_apply]
    change (∑ g : G, (∑ x : G, MonoidAlgebra.single x (φ (GroupFunctionAlgebra.delta x))).coeff g *
      f g) = φ f
    simp_rw [coeff_sum_single_univ]
    conv_rhs => rw [← GroupFunctionAlgebra.sum_smul_delta f]
    rw [← φ.toLinearMap_apply, map_sum]
    exact Finset.sum_congr rfl fun g _ ↦ by
      rw [φ.toLinearMap.map_smul, φ.toLinearMap_apply, smul_eq_mul, mul_comm]
  right_inv a := by
    apply MonoidAlgebra.coeff_injective; ext g
    rw [coeff_sum_single_univ, Dual.ofLinearMapEquiv_apply]
    change (∑ y : G, a.coeff y * GroupFunctionAlgebra.delta g y) = a.coeff g
    rw [Finset.sum_eq_single g]
    · simp
    · intro y _ hyg; simp [GroupFunctionAlgebra.delta_of_ne hyg]
    · intro hg; exact False.elim (hg (Finset.mem_univ g))
  map_mul' φ ψ := by
    apply MonoidAlgebra.coeff_injective; ext s
    rw [coeff_sum_single_univ]
    have hlhs : (φ * ψ) (GroupFunctionAlgebra.delta s) =
        ∑ t : G, φ (GroupFunctionAlgebra.delta (s * t⁻¹)) * ψ (GroupFunctionAlgebra.delta t) :=
      Dual.mul_apply_repr φ ψ ⟨Finset.univ, fun t ↦ GroupFunctionAlgebra.delta (s * t⁻¹),
        fun t ↦ GroupFunctionAlgebra.delta t, (GroupFunctionAlgebra.comul_delta s).symm⟩
    have hrhs : ((∑ x : G, MonoidAlgebra.single x (φ (GroupFunctionAlgebra.delta x))) *
        (∑ y : G, MonoidAlgebra.single y (ψ (GroupFunctionAlgebra.delta y)))).coeff s =
        ∑ t : G, φ (GroupFunctionAlgebra.delta (s * t⁻¹)) * ψ (GroupFunctionAlgebra.delta t) := by
      have hsum_coeff (F : G → MonoidAlgebra ℂ G) :
          (∑ i : G, F i).coeff s = ∑ i : G, (F i).coeff s := by
        classical
        have h : ∀ u : Finset G, (∑ i ∈ u, F i).coeff s = ∑ i ∈ u, (F i).coeff s := fun u ↦ by
          induction u using Finset.induction with
          | empty => rfl
          | insert i u hi ih =>
              rw [Finset.sum_insert hi, Finset.sum_insert hi, MonoidAlgebra.coeff_add,
                add_apply, ih]
        exact h Finset.univ
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, MonoidAlgebra.single_mul_single]
      rw [hsum_coeff]
      simp_rw [hsum_coeff]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.sum_eq_single (s * t⁻¹)]
      · rw [inv_mul_cancel_right, MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      · intro x _ hx
        rw [MonoidAlgebra.coeff_single,
          Finsupp.single_eq_of_ne (fun hc ↦ hx (eq_mul_inv_of_mul_eq hc.symm))]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    exact hlhs.trans hrhs.symm
  map_add' _ _ := by simp only [Dual.add_apply, MonoidAlgebra.single_add, Finset.sum_add_distrib]
  map_smul' c φ := by
    simp only [Dual.smul_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun g _ ↦ by rw [← smul_eq_mul, MonoidAlgebra.smul_single]
  map_star' φ := by
    simp only [Dual.star_apply, GroupFunctionAlgebra.star_delta,
      GroupFunctionAlgebra.antipode_delta, star_sum, MonoidAlgebra.star_single_group]
    refine (Equiv.sum_comp (Equiv.inv G)
      (fun g ↦ MonoidAlgebra.single g (star (φ (GroupFunctionAlgebra.delta g⁻¹))))).symm.trans ?_
    exact Finset.sum_congr rfl fun g _ ↦ by simp

@[simp, grind =]
theorem dualGroupFunctionAlgebraStarAlgEquiv_apply (φ : Dual (GroupFunctionAlgebra G)) :
    dualGroupFunctionAlgebraStarAlgEquiv G φ =
      ∑ g : G, MonoidAlgebra.single g (φ (GroupFunctionAlgebra.delta g)) := rfl

@[simp, grind =]
theorem dualGroupFunctionAlgebraStarAlgEquiv_symm_apply (a : MonoidAlgebra ℂ G)
    (f : GroupFunctionAlgebra G) :
    (dualGroupFunctionAlgebraStarAlgEquiv G).symm a f = ∑ g : G, a.coeff g * f g := rfl

/-- `dualGroupFunctionAlgebraStarAlgEquiv G` intertwines the counits of $\widehat{C(G)}$ and
$\mathbb{C}[G]$. -/
@[grind =]
theorem counit_dualGroupFunctionAlgebraStarAlgEquiv (φ : Dual (GroupFunctionAlgebra G)) :
    Coalgebra.counit (R := ℂ) (dualGroupFunctionAlgebraStarAlgEquiv G φ) =
      Coalgebra.counit (R := ℂ) φ := by
  rw [dualGroupFunctionAlgebraStarAlgEquiv_apply, map_sum, Dual.counit_apply,
    ← GroupFunctionAlgebra.sum_delta, ← φ.toLinearMap_apply, map_sum]
  exact Finset.sum_congr rfl fun g _ ↦ by simp

/-- `dualGroupFunctionAlgebraStarAlgEquiv G` intertwines the comultiplications of $\widehat{C(G)}$
and $\mathbb{C}[G]$. -/
theorem comul_dualGroupFunctionAlgebraStarAlgEquiv (φ : Dual (GroupFunctionAlgebra G)) :
    Coalgebra.comul (R := ℂ) (dualGroupFunctionAlgebraStarAlgEquiv G φ) =
      TensorProduct.map (dualGroupFunctionAlgebraStarAlgEquiv G).toAlgEquiv.toLinearMap
        (dualGroupFunctionAlgebraStarAlgEquiv G).toAlgEquiv.toLinearMap
        (Coalgebra.comul (R := ℂ) φ) := by
  let Φ := (dualGroupFunctionAlgebraStarAlgEquiv G).toAlgEquiv
  have hinj : Function.Injective (TensorProduct.map Φ.symm.toLinearMap Φ.symm.toLinearMap) :=
    (TensorProduct.congr Φ.symm.toLinearEquiv Φ.symm.toLinearEquiv).injective
  apply hinj
  have hcomp : TensorProduct.map Φ.symm.toLinearMap Φ.symm.toLinearMap ∘ₗ
      TensorProduct.map Φ.toLinearMap Φ.toLinearMap = LinearMap.id := by
    rw [← TensorProduct.map_comp, show Φ.symm.toLinearMap ∘ₗ Φ.toLinearMap = LinearMap.id from
      LinearMap.ext Φ.symm_apply_apply, TensorProduct.map_id]
  have hcomp_apply : (TensorProduct.map Φ.symm.toLinearMap Φ.symm.toLinearMap)
      ((TensorProduct.map Φ.toLinearMap Φ.toLinearMap) (Coalgebra.comul (R := ℂ) φ)) =
      Coalgebra.comul (R := ℂ) φ := by
    rw [← LinearMap.comp_apply, hcomp, LinearMap.id_apply]
  change (TensorProduct.map Φ.symm.toLinearMap Φ.symm.toLinearMap)
      (Coalgebra.comul (R := ℂ) (dualGroupFunctionAlgebraStarAlgEquiv G φ)) =
    (TensorProduct.map Φ.symm.toLinearMap Φ.symm.toLinearMap)
      ((TensorProduct.map Φ.toLinearMap Φ.toLinearMap) (Coalgebra.comul (R := ℂ) φ))
  rw [hcomp_apply]
  apply (Dual.dualEvalTensor (GroupFunctionAlgebra G)).injective
  refine TensorProduct.ext' fun f₁ f₂ ↦ ?_
  rw [Dual.dualEvalTensor_comul, dualGroupFunctionAlgebraStarAlgEquiv_apply, map_sum]
  conv_rhs => rw [← GroupFunctionAlgebra.sum_smul_delta (f₁ * f₂)]
  rw [← φ.toLinearMap_apply, map_sum]
  simp only [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hsingle_eval (x : G) (f : GroupFunctionAlgebra G) :
      Φ.symm (MonoidAlgebra.single x (1 : ℂ)) f = f x := by
    change ∑ y : G, (MonoidAlgebra.single x (1 : ℂ)).coeff y * f y = f x
    rw [Finset.sum_eq_single x]
    · rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_same, one_mul]
    · intro y _ hyx; rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hyx, zero_mul]
    · intro hx; exact False.elim (hx (Finset.mem_univ x))
  have hcomul_single : Coalgebra.comul (R := ℂ)
      (MonoidAlgebra.single g (φ (GroupFunctionAlgebra.delta g))) =
      φ (GroupFunctionAlgebra.delta g) •
        (MonoidAlgebra.single g (1 : ℂ) ⊗ₜ[ℂ] MonoidAlgebra.single g (1 : ℂ)) := by
    rw [show MonoidAlgebra.single g (φ (GroupFunctionAlgebra.delta g)) =
      φ (GroupFunctionAlgebra.delta g) • MonoidAlgebra.single g (1 : ℂ) from by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one],
      map_smul, MonoidAlgebra.comul_single, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
      TensorProduct.map_tmul, MonoidAlgebra.lsingle_apply]
  rw [hcomul_single, map_smul, map_smul, LinearMap.smul_apply, TensorProduct.map_tmul]
  change φ (GroupFunctionAlgebra.delta g) *
      (Dual.dualEvalTensor (GroupFunctionAlgebra G))
        (Φ.symm (MonoidAlgebra.single g 1) ⊗ₜ[ℂ] Φ.symm (MonoidAlgebra.single g 1))
        (f₁ ⊗ₜ[ℂ] f₂) = _
  rw [Dual.dualEvalTensor_tmul, hsingle_eval, hsingle_eval, ← GroupFunctionAlgebra.mul_apply,
    φ.toLinearMap.map_smul, φ.toLinearMap_apply, smul_eq_mul, mul_comm]

end PontryaginGroupDuality
end CStarHopfAlgebra

end
end
