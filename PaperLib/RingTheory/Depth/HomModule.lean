module

public import PaperLib.RingTheory.Depth.Exact
public import TauCeti.RingTheory.CohenMacaulay.Ring
public import TauCeti.RingTheory.CohenMacaulay.TrivSqZeroExt
public import TauCeti.RingTheory.MvPolynomial.Ideal

import Mathlib.RingTheory.Regular.Flat
import TauCeti.Algebra.Module.SpanRank
import TauCeti.RingTheory.Depth.Finite
import TauCeti.RingTheory.MvPolynomial.RegularSequence
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay

/-!
# Depth of Homomorphism Modules, Dimension-Three Sharpness, and Trivial Square-Zero Extensions

This module establishes the unconditional threshold-`2` depth bound for modules of linear maps
together with its three-dimensional syzygy sharpness counterexample, and determines the exact depth
and Cohen–Macaulay characterization of trivial square-zero extensions, building on
`PaperLib.RingTheory.Depth.Exact`, `TauCeti.RingTheory.Depth.Basic`, and
`TauCeti.RingTheory.CohenMacaulay.Ring`:

- **Unconditional homomorphism depth bound**: over any commutative ring `R` and `R`-modules `N`,
  `L`, `M`, `min 2 (N.depth M) ≤ N.depth (L →ₗ[R] M)`, specialized to `Ideal.depth`,
  `IsLocalRing.depth`, and `Module.Dual R L` across universes.
- **Dimension-three sharpness**: for a field `K`, `Localization.AtPrime (idealOfVars (Fin 3) K)`
  is a `3`-dimensional regular local ring of depth `3`, whereas the dual of `varsCokerFinThree K`
  has depth `2 < 3`.
- **Trivial square-zero extensions**: over a Noetherian local ring `R` and finite `R`-module `M`,
  `depth (TrivSqZeroExt R M) = depth R ⊓ depth M`, and `TrivSqZeroExt R M` is Cohen–Macaulay iff
  `R` is Cohen–Macaulay and `ringKrullDim R ≤ depth M`.

## Main declarations

- `ModuleCat.one_le_depth_linearMap_of_one_le`, `ModuleCat.two_le_depth_linearMap_of_two_le`,
  `ModuleCat.min_two_depth_le_depth_linearMap`, `ModuleCat.min_two_depth_le_depth_dual`,
  `Ideal.one_le_depth_linearMap_of_one_le`, `Ideal.min_two_depth_le_depth_linearMap`,
  `Ideal.min_two_depth_le_depth_dual`, `IsLocalRing.one_le_depth_linearMap_of_one_le`,
  `IsLocalRing.min_two_depth_le_depth_linearMap`, `IsLocalRing.min_two_depth_le_depth_dual`.
- `MvPolynomial.isRegularLocalRing_localization_idealOfVars_fin_three`,
  `MvPolynomial.depth_localization_idealOfVars_fin_three`,
  `MvPolynomial.ringKrullDim_localization_idealOfVars_fin_three`,
  `MvPolynomial.varsInclusionFinThree`, `MvPolynomial.varsCokerFinThree`,
  `MvPolynomial.finite_varsCokerFinThree`, `MvPolynomial.depth_dual_varsCokerFinThree`,
  and rational sharpness specializations (`_rat`).
- `TrivSqZeroExt.depth_eq_depth_restrictScalars`, `TrivSqZeroExt.depth_self_eq_inf`,
  `TrivSqZeroExt.isCohenMacaulay_self_iff`, `TrivSqZeroExt.isCohenMacaulay_self_iff_or`,
  `TrivSqZeroExt.isCohenMacaulay_ring_iff`, `TrivSqZeroExt.isCohenMacaulay_ring_iff_or`,
  and `[Nontrivial]` positive/negative Cohen–Macaulay witnesses in dimensions `0` and `3`.
-/

public section

universe u v w

open CategoryTheory IsLocalRing Pointwise

/-! ### Unconditional depth bound for homomorphism modules -/

namespace ModuleCat

section HomBound

variable {R : Type u} [CommRing R] [Small.{v} R]

private lemma one_le_depth_iff_subsingleton_linearMap (N M : ModuleCat.{v} R) :
    1 ≤ N.depth M ↔ Subsingleton (N →ₗ[R] M) := by
  rw [Order.one_le_iff_ne_zero, Ne, depth_eq_zero_iff_nontrivial_linearMap,
    not_nontrivial_iff_subsingleton]

/-- Over an arbitrary commutative ring `R` and arbitrary `R`-modules `N`, `L`, `M`, if
`1 ≤ N.depth M`, then `1 ≤ N.depth (L →ₗ[R] M)`. -/
theorem one_le_depth_linearMap_of_one_le (N : ModuleCat.{v} R) (L M : Type v)
    [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
    (h : 1 ≤ N.depth (ModuleCat.of R M)) :
    1 ≤ N.depth (ModuleCat.of R (L →ₗ[R] M)) := by
  rw [one_le_depth_iff_subsingleton_linearMap] at h ⊢
  refine subsingleton_of_forall_eq 0 fun Φ ↦ LinearMap.ext fun n ↦ LinearMap.ext fun x ↦ ?_
  have hx : (LinearMap.applyₗ x).comp Φ = 0 := Subsingleton.elim _ _
  simpa using LinearMap.congr_fun hx n

private noncomputable def finsuppShrinkHomEquivPi (X M : Type v) [AddCommGroup M] [Module R M] :
    ((X →₀ Shrink.{v} R) →ₗ[R] M) ≃ₗ[R] (X → M) where
  toFun φ x := φ (Finsupp.single x ((Shrink.linearEquiv R R).symm 1))
  invFun ψ := Finsupp.lsum R fun x ↦ (Shrink.linearEquiv R R).toLinearMap.smulRight (ψ x)
  left_inv φ := by
    refine Finsupp.lhom_ext' fun x ↦ LinearMap.ext fun r ↦ ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.lsum_single,
      LinearMap.smulRight_apply, LinearEquiv.coe_toLinearMap]
    have hr : r = (Shrink.linearEquiv R R r) • (Shrink.linearEquiv R R).symm 1 :=
      (Shrink.linearEquiv R R).injective (by simp)
    conv_rhs => rw [hr]
    rw [← Finsupp.smul_single, map_smul]
  right_inv ψ := by ext x; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def finsuppShrinkSurj (X : Type v) [AddCommGroup X] [Module R X] :
    (X →₀ Shrink.{v} R) →ₗ[R] X :=
  Finsupp.lsum R fun x ↦ (Shrink.linearEquiv R R).toLinearMap.smulRight x

private lemma finsuppShrinkSurj_surjective (X : Type v) [AddCommGroup X] [Module R X] :
    Function.Surjective (finsuppShrinkSurj (R := R) X) := fun x ↦
  ⟨Finsupp.single x ((Shrink.linearEquiv R R).symm 1), by simp [finsuppShrinkSurj]⟩

/-- Over an arbitrary commutative ring `R` and arbitrary `R`-modules `N`, `L`, `M`, if
`2 ≤ N.depth M`, then `2 ≤ N.depth (L →ₗ[R] M)`. -/
theorem two_le_depth_linearMap_of_two_le (N : ModuleCat.{v} R) (L M : Type v)
    [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
    (h : 2 ≤ N.depth (ModuleCat.of R M)) :
    2 ≤ N.depth (ModuleCat.of R (L →ₗ[R] M)) := by
  let p := finsuppShrinkSurj (R := R) L
  have hp := finsuppShrinkSurj_surjective (R := R) L
  let K := LinearMap.ker p
  let q := finsuppShrinkSurj (R := R) K
  have hq := finsuppShrinkSurj_surjective (R := R) K
  let u : (K →₀ Shrink.{v} R) →ₗ[R] (L →₀ Shrink.{v} R) := K.subtype ∘ₗ q
  let pStar : (L →ₗ[R] M) →ₗ[R] ((L →₀ Shrink.{v} R) →ₗ[R] M) :=
    { toFun f := f.comp p, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let uStar : ((L →₀ Shrink.{v} R) →ₗ[R] M) →ₗ[R] ((K →₀ Shrink.{v} R) →ₗ[R] M) :=
    { toFun g := g.comp u, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have hpInj : Function.Injective pStar := fun f₁ f₂ hf ↦
    LinearMap.ext fun x ↦ by obtain ⟨y, rfl⟩ := hp x; exact LinearMap.congr_fun hf y
  have hexact : Function.Exact pStar uStar := fun g ↦ by
    refine ⟨fun hg ↦ ?_, fun ⟨f, hf⟩ ↦ ?_⟩
    · have hker : K ≤ LinearMap.ker g := fun z hz ↦ by
        obtain ⟨w, hw⟩ := hq ⟨z, hz⟩
        have hgw : g (q w).val = 0 := LinearMap.congr_fun hg w
        change q w = ⟨z, hz⟩ at hw
        rw [hw] at hgw; exact hgw
      refine ⟨K.liftQ g hker ∘ₗ (p.quotKerEquivOfSurjective hp).symm.toLinearMap,
        LinearMap.ext fun y ↦ ?_⟩
      have hsymm : (p.quotKerEquivOfSurjective hp).symm (p y) = Submodule.Quotient.mk y :=
        (p.quotKerEquivOfSurjective hp).injective (by simp)
      change K.liftQ g hker ((p.quotKerEquivOfSurjective hp).symm (p y)) = g y
      rw [hsymm, Submodule.liftQ_apply]
    · subst hf
      refine LinearMap.ext fun w ↦ ?_
      change f (p (q w).val) = 0
      rw [LinearMap.mem_ker.1 (q w).property, map_zero]
  let C := LinearMap.range uStar
  let S : ShortComplex (ModuleCat.{v} R) :=
    ShortComplex.moduleCatMk pStar uStar.rangeRestrict
      (LinearMap.ext fun f ↦ Subtype.ext ((hexact (pStar f)).2 ⟨f, rfl⟩))
  have hS : S.ShortExact :=
    { exact := (S.moduleCat_exact_iff_ker_sub_range).2 fun g hg ↦
        (hexact g).1 (congrArg Subtype.val hg)
      mono_f := (ModuleCat.mono_iff_injective _).2 hpInj
      epi_g := (ModuleCat.epi_iff_surjective _).2 uStar.surjective_rangeRestrict }
  have hF₀ : 2 ≤ N.depth (ModuleCat.of R ((L →₀ Shrink.{v} R) →ₗ[R] M)) := by
    rw [depth_eq_of_linearEquiv (LinearEquiv.refl R N) (finsuppShrinkHomEquivPi L M),
      depth_pi_right]
    exact le_iInf fun _ ↦ h
  have hF₁ : 1 ≤ N.depth (ModuleCat.of R ((K →₀ Shrink.{v} R) →ₗ[R] M)) := by
    rw [depth_eq_of_linearEquiv (LinearEquiv.refl R N) (finsuppShrinkHomEquivPi K M),
      depth_pi_right]
    exact le_iInf fun _ ↦ one_le_two.trans h
  have hC : 1 ≤ N.depth (ModuleCat.of R C) := by
    rw [one_le_depth_iff_subsingleton_linearMap] at hF₁ ⊢
    refine subsingleton_of_forall_eq 0 fun φ ↦ LinearMap.ext fun n ↦ Subtype.ext ?_
    have h0 : C.subtype.comp φ = 0 := Subsingleton.elim _ _
    simpa only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.zero_apply,
      ZeroMemClass.coe_zero] using LinearMap.congr_fun h0 n
  refine le_trans ?_ (depth_min_snd_trd_add_one_le_fst_right N S hS)
  exact le_inf hF₀ (one_add_one_eq_two (R := ℕ∞) ▸ add_le_add hC le_rfl)

/-- **Unconditional depth bound for homomorphism modules.** Over an arbitrary commutative ring `R`
and arbitrary `R`-modules `N`, `L`, `M` (with no locality, Noetherian, or finiteness assumptions),
`min 2 (N.depth M) ≤ N.depth (L →ₗ[R] M)`. -/
theorem min_two_depth_le_depth_linearMap (N : ModuleCat.{v} R) (L M : Type v)
    [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M] :
    min 2 (N.depth (ModuleCat.of R M)) ≤ N.depth (ModuleCat.of R (L →ₗ[R] M)) := by
  rcases le_or_gt 2 (N.depth (ModuleCat.of R M)) with h2 | hlt2
  · rw [min_eq_left h2]; exact two_le_depth_linearMap_of_two_le N L M h2
  · rcases eq_or_ne (N.depth (ModuleCat.of R M)) 0 with h0 | hne0
    · simp [h0]
    · have h1 : N.depth (ModuleCat.of R M) = 1 := by
        cases hd : N.depth (ModuleCat.of R M) with
        | top => exact absurd le_top (hd ▸ hlt2).not_ge
        | coe k => rw [hd] at hlt2 hne0; norm_cast at hlt2 hne0 ⊢; omega
      rw [h1, min_eq_right one_le_two]
      exact one_le_depth_linearMap_of_one_le N L M (h1 ▸ le_rfl)

end HomBound

/-- Over an arbitrary commutative ring `R`, `min 2 (N.depth R) ≤ N.depth (Module.Dual R L)` for
every `R`-module `N` and `L` in the ring's universe. -/
theorem min_two_depth_le_depth_dual {R : Type u} [CommRing R] (N : ModuleCat.{u} R) (L : Type u)
    [AddCommGroup L] [Module R L] :
    min 2 (N.depth (ModuleCat.of R R)) ≤ N.depth (ModuleCat.of R (Module.Dual R L)) :=
  min_two_depth_le_depth_linearMap N L R

end ModuleCat

namespace Ideal

section HomBound

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- Unconditional ideal-grade bound `1 ≤ I.depth M → 1 ≤ I.depth (L →ₗ[R] M)` across arbitrary
module universes. -/
theorem one_le_depth_linearMap_of_one_le {L : Type w} {M : Type v}
    [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
    [Small.{v} R] [Small.{max w v} R]
    (h : 1 ≤ Ideal.depth.{v, u} I (ModuleCat.of R M)) :
    1 ≤ Ideal.depth.{max w v, u} I (ModuleCat.of R (L →ₗ[R] M)) := by
  let eL : ULift.{v} L ≃ₗ[R] L := ULift.moduleEquiv
  let eM : ULift.{w} M ≃ₗ[R] M := ULift.moduleEquiv
  rw [← Ideal.depth_eq_of_linearEquiv (M := ULift.{v} L →ₗ[R] ULift.{w} M) (M' := L →ₗ[R] M) I
    (eL.arrowCongr eM)]
  rw [← Ideal.depth_eq_of_linearEquiv (M := ULift.{w} M) (M' := M) I eM] at h
  exact ModuleCat.one_le_depth_linearMap_of_one_le _ _ _ h

/-- Unconditional ideal-grade bound `min 2 (I.depth M) ≤ I.depth (L →ₗ[R] M)` over any commutative
ring and across arbitrary module universes. -/
theorem min_two_depth_le_depth_linearMap {L : Type w} {M : Type v}
    [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
    [Small.{v} R] [Small.{max w v} R] :
    min 2 (Ideal.depth.{v, u} I (ModuleCat.of R M)) ≤
      Ideal.depth.{max w v, u} I (ModuleCat.of R (L →ₗ[R] M)) := by
  let eL : ULift.{v} L ≃ₗ[R] L := ULift.moduleEquiv
  let eM : ULift.{w} M ≃ₗ[R] M := ULift.moduleEquiv
  rw [← Ideal.depth_eq_of_linearEquiv (M := ULift.{w} M) (M' := M) I eM,
    ← Ideal.depth_eq_of_linearEquiv (M := ULift.{v} L →ₗ[R] ULift.{w} M) (M' := L →ₗ[R] M) I
      (eL.arrowCongr eM)]
  exact ModuleCat.min_two_depth_le_depth_linearMap _ _ _

/-- Unconditional ideal-grade bound `min 2 (I.depth R) ≤ I.depth (Module.Dual R L)` for dual
modules across arbitrary universes. -/
theorem min_two_depth_le_depth_dual {L : Type w} [AddCommGroup L] [Module R L]
    [Small.{max w u} R] :
    min 2 (Ideal.depth.{u, u} I (ModuleCat.of R R)) ≤
      Ideal.depth.{max w u, u} I (ModuleCat.of R (Module.Dual R L)) :=
  min_two_depth_le_depth_linearMap (L := L) (M := R) I

end HomBound

end Ideal

namespace IsLocalRing

section HomBound

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- Unconditional local-ring depth bound `1 ≤ depth M → 1 ≤ depth (L →ₗ[R] M)` with no Noetherian
or finiteness assumptions. -/
theorem one_le_depth_linearMap_of_one_le {L : Type w} {M : Type v}
    [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
    [Small.{v} R] [Small.{max w v} R]
    (h : 1 ≤ IsLocalRing.depth.{v, u} (ModuleCat.of R M)) :
    1 ≤ IsLocalRing.depth.{max w v, u} (ModuleCat.of R (L →ₗ[R] M)) :=
  Ideal.one_le_depth_linearMap_of_one_le (maximalIdeal R) (L := L) (M := M) h

/-- Unconditional local-ring depth bound `min 2 (depth M) ≤ depth (L →ₗ[R] M)` with no Noetherian
or finiteness assumptions. -/
theorem min_two_depth_le_depth_linearMap {L : Type w} {M : Type v}
    [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
    [Small.{v} R] [Small.{max w v} R] :
    min 2 (IsLocalRing.depth.{v, u} (ModuleCat.of R M)) ≤
      IsLocalRing.depth.{max w v, u} (ModuleCat.of R (L →ₗ[R] M)) :=
  Ideal.min_two_depth_le_depth_linearMap (maximalIdeal R) (L := L) (M := M)

/-- Unconditional local-ring depth bound `min 2 (depth R) ≤ depth (Module.Dual R L)` for dual
modules with no Noetherian or finiteness assumptions. -/
theorem min_two_depth_le_depth_dual {L : Type w} [AddCommGroup L] [Module R L]
    [Small.{max w u} R] :
    min 2 (IsLocalRing.depth.{u, u} (ModuleCat.of R R)) ≤
      IsLocalRing.depth.{max w u, u} (ModuleCat.of R (Module.Dual R L)) :=
  Ideal.min_two_depth_le_depth_dual (maximalIdeal R) (L := L)

end HomBound

end IsLocalRing

/-! ### Dimension-three syzygy sharpness witness -/

section SyzygyHelper

private lemma depth_dual_coker_fin_three_of_span_maximalIdeal {R₃ : Type u} [CommRing R₃]
    [IsLocalRing R₃] (x : Fin 3 → R₃) (hspan : Ideal.span (Set.range x) = maximalIdeal R₃)
    (hdepthR : IsLocalRing.depth (ModuleCat.of R₃ R₃) = 3) :
    IsLocalRing.depth (ModuleCat.of R₃ (Module.Dual R₃
      ((Fin 3 → R₃) ⧸ LinearMap.range (LinearMap.toSpanSingleton R₃ _ x)))) = 2 := by
  let ι := LinearMap.toSpanSingleton R₃ (Fin 3 → R₃) x
  let π : (Fin 3 → R₃) →ₗ[R₃] R₃ := Fintype.linearCombination R₃ x
  have hπ_apply (a : Fin 3 → R₃) : π a = ∑ i : Fin 3, a i * x i := by
    simp [π, Fintype.linearCombination_apply]
  let eDual : Module.Dual R₃ ((Fin 3 → R₃) ⧸ LinearMap.range ι) ≃ₗ[R₃] LinearMap.ker π :=
    { toFun φ := ⟨fun i ↦ φ (Submodule.Quotient.mk (Pi.single i 1)), by
        rw [LinearMap.mem_ker, hπ_apply]
        have hx : ∑ i : Fin 3, x i • (Pi.single i (1 : R₃) : Fin 3 → R₃) = ι 1 := by
          ext j; simp [Finset.sum_apply, Pi.single_apply, ι]
        calc ∑ i : Fin 3, φ (Submodule.Quotient.mk (Pi.single i 1)) * x i
            = ∑ i : Fin 3, x i • φ (Submodule.Quotient.mk (Pi.single i 1)) :=
              Finset.sum_congr rfl fun i _ ↦ by rw [smul_eq_mul, mul_comm]
          _ = φ ((LinearMap.range ι).mkQ (∑ i : Fin 3, x i • Pi.single i 1)) := by
              rw [map_sum, map_sum]; simp
          _ = 0 := by
              rw [hx, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2
                (LinearMap.mem_range_self ι 1), map_zero]⟩
      invFun a := (LinearMap.range ι).liftQ (Fintype.linearCombination R₃ a.val) (by
        rintro _ ⟨r, rfl⟩
        rw [LinearMap.mem_ker, Fintype.linearCombination_apply]
        have ha0 : ∑ i : Fin 3, a.val i * x i = 0 :=
          (hπ_apply a.val).symm.trans (LinearMap.mem_ker.1 a.property)
        calc ∑ i : Fin 3, ι r i • a.val i
            = r * ∑ i : Fin 3, a.val i * x i := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ by simp [ι, smul_eq_mul]; ring
          _ = 0 := by rw [ha0, mul_zero])
      left_inv φ := by
        refine Submodule.linearMap_qext _ (LinearMap.ext fun v ↦ ?_)
        have hv : v = ∑ i : Fin 3, v i • Pi.single i 1 := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hv]
        simp [Fintype.linearCombination_apply, map_sum, map_smul, smul_eq_mul]
      right_inv a := by ext j; simp [Fintype.linearCombination_apply, Pi.single_apply]
      map_add' _ _ := by ext; rfl
      map_smul' _ _ := by ext; rfl }
  have hdepthRes : IsLocalRing.depth (ModuleCat.of R₃ (R₃ ⧸ maximalIdeal R₃)) = 0 := by
    rw [IsLocalRing.depth_eq_zero_iff_nontrivial_linearMap]
    exact ⟨LinearMap.id, 0, fun h ↦
      one_ne_zero (α := R₃ ⧸ maximalIdeal R₃) (by simpa using LinearMap.congr_fun h 1)⟩
  have hdepthMax : IsLocalRing.depth (ModuleCat.of R₃ (maximalIdeal R₃)) = 1 := by
    have h := IsLocalRing.depth_fst_eq_succ_of_lt_of_exact
      (maximalIdeal R₃).subtype (maximalIdeal R₃).mkQ
      (LinearMap.exact_subtype_mkQ (maximalIdeal R₃))
      (maximalIdeal R₃).injective_subtype (maximalIdeal R₃).mkQ_surjective
      (by rw [hdepthRes, hdepthR]; decide)
    simpa [hdepthRes] using h
  have hrange : LinearMap.range π = maximalIdeal R₃ :=
    (Fintype.range_linearCombination R₃ x).trans hspan
  let qπ : (Fin 3 → R₃) →ₗ[R₃] maximalIdeal R₃ :=
    (LinearEquiv.ofEq _ _ hrange).toLinearMap ∘ₗ π.rangeRestrict
  have hqπ_surj : Function.Surjective qπ :=
    (LinearEquiv.ofEq _ _ hrange).surjective.comp π.surjective_rangeRestrict
  have hexactπ : Function.Exact (LinearMap.ker π).subtype qπ := fun v ↦ by
    refine ⟨fun hv ↦ ⟨⟨v, congrArg Subtype.val hv⟩, rfl⟩, fun ⟨w, hw⟩ ↦ ?_⟩
    subst hw; ext; exact w.property
  have hdepthFree : IsLocalRing.depth (ModuleCat.of R₃ (Fin 3 → R₃)) = 3 := by
    rw [IsLocalRing.depth_pi, hdepthR, iInf_const]
  rw [IsLocalRing.depth_eq_of_linearEquiv eDual]
  have hker := IsLocalRing.depth_fst_eq_succ_of_lt_of_exact
    (LinearMap.ker π).subtype qπ hexactπ (LinearMap.ker π).injective_subtype hqπ_surj
    (by rw [hdepthMax, hdepthFree]; decide)
  rwa [hdepthMax] at hker

end SyzygyHelper

namespace MvPolynomial

section DimThreeSharpness

variable (K : Type u) [Field K]

private theorem idealOfVars_eq_ofList_fin_three :
    idealOfVars (Fin 3) K = Ideal.ofList ([(0 : Fin 3), 1, 2].map (X (R := K))) := by
  change Ideal.span (Set.range (X : Fin 3 → MvPolynomial (Fin 3) K)) = _
  congr 1; ext f
  simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false, Set.mem_range,
    Set.mem_ofPred_eq]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, by fin_cases i <;> simp, hi⟩, fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩⟩

/-- Over any field `K`, the localization of `K[X₀, X₁, X₂]` at `idealOfVars (Fin 3) K` has depth
`3` over itself. -/
theorem depth_localization_idealOfVars_fin_three :
    IsLocalRing.depth (ModuleCat.of (Localization.AtPrime (idealOfVars (Fin 3) K))
      (Localization.AtPrime (idealOfVars (Fin 3) K))) = 3 := by
  let vars : List (MvPolynomial (Fin 3) K) := [(0 : Fin 3), 1, 2].map X
  have hnodup : ([(0 : Fin 3), 1, 2] : List (Fin 3)).Nodup := by decide
  have hregP : RingTheory.Sequence.IsRegular (MvPolynomial (Fin 3) K) vars :=
    isRegular_map_X _ hnodup
  have hmem : ∀ f ∈ vars, f ∈ idealOfVars (Fin 3) K := by
    rw [idealOfVars_eq_ofList_fin_three K]; exact fun _ hf ↦ Ideal.subset_span hf
  let rs : List (Localization.AtPrime (idealOfVars (Fin 3) K)) :=
    vars.map (algebraMap (MvPolynomial (Fin 3) K) (Localization.AtPrime (idealOfVars (Fin 3) K)))
  have hreg : RingTheory.Sequence.IsRegular (Localization.AtPrime (idealOfVars (Fin 3) K)) rs :=
    hregP.toIsWeaklyRegular.isRegular_of_isLocalization_of_mem
      (Localization.AtPrime (idealOfVars (Fin 3) K)) (idealOfVars (Fin 3) K) hmem
  have hspan : Ideal.ofList rs = maximalIdeal (Localization.AtPrime (idealOfVars (Fin 3) K)) := by
    rw [← Ideal.map_ofList, ← idealOfVars_eq_ofList_fin_three K,
      Localization.AtPrime.map_eq_maximalIdeal]
  have hsmul : Ideal.ofList rs •
      (⊤ : Submodule (Localization.AtPrime (idealOfVars (Fin 3) K))
        (Localization.AtPrime (idealOfVars (Fin 3) K))) =
      maximalIdeal (Localization.AtPrime (idealOfVars (Fin 3) K)) := by
    rw [hspan, Ideal.smul_eq_mul, Ideal.mul_top]
  have hq0 : IsLocalRing.depth (ModuleCat.of (Localization.AtPrime (idealOfVars (Fin 3) K))
      (Localization.AtPrime (idealOfVars (Fin 3) K) ⧸
        Ideal.ofList rs • (⊤ : Submodule (Localization.AtPrime (idealOfVars (Fin 3) K))
          (Localization.AtPrime (idealOfVars (Fin 3) K))))) = 0 := by
    rw [IsLocalRing.depth_eq_of_linearEquiv (Submodule.quotEquivOfEq _ _ hsmul),
      IsLocalRing.depth_eq_zero_iff_nontrivial_linearMap]
    exact ⟨LinearMap.id, 0, fun h ↦
      one_ne_zero (α := Localization.AtPrime (idealOfVars (Fin 3) K) ⧸
        maximalIdeal (Localization.AtPrime (idealOfVars (Fin 3) K)))
        (by simpa using LinearMap.congr_fun h 1)⟩
  have hadd := IsLocalRing.depth_add_length_eq_depth_of_isRegular rs hreg
  rw [hq0, zero_add] at hadd
  simpa [rs, vars] using hadd.symm

/-- Over any field `K`, the localization of `K[X₀, X₁, X₂]` at `idealOfVars (Fin 3) K` is a
regular local ring. -/
scoped instance isRegularLocalRing_localization_idealOfVars_fin_three :
    IsRegularLocalRing (Localization.AtPrime (idealOfVars (Fin 3) K)) := by
  let rs : List (Localization.AtPrime (idealOfVars (Fin 3) K)) :=
    ([(0 : Fin 3), 1, 2].map (X (R := K))).map
      (algebraMap (MvPolynomial (Fin 3) K) (Localization.AtPrime (idealOfVars (Fin 3) K)))
  have hspan : Ideal.ofList rs = maximalIdeal (Localization.AtPrime (idealOfVars (Fin 3) K)) := by
    rw [← Ideal.map_ofList, ← idealOfVars_eq_ofList_fin_three K,
      Localization.AtPrime.map_eq_maximalIdeal]
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  have hgen : (maximalIdeal (Localization.AtPrime (idealOfVars (Fin 3) K))).spanFinrank ≤ 3 := by
    rw [← hspan]
    exact (Submodule.spanFinrank_span_list_le_length
      (R := Localization.AtPrime (idealOfVars (Fin 3) K)) rs).trans (by simp [rs])
  have hdim : (3 : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime (idealOfVars (Fin 3) K)) :=
    (WithBot.coe_le_coe.2 (depth_localization_idealOfVars_fin_three K).ge).trans
      (IsLocalRing.depth_le_supportDim.trans_eq (Module.supportDim_self_eq_ringKrullDim _))
  exact (WithBot.coe_le_coe.2 (Nat.cast_le.2 hgen)).trans hdim

/-- Over any field `K`, the localization of `K[X₀, X₁, X₂]` at `idealOfVars (Fin 3) K` has Krull
dimension `3`. -/
theorem ringKrullDim_localization_idealOfVars_fin_three :
    ringKrullDim (Localization.AtPrime (idealOfVars (Fin 3) K)) = 3 := by
  rw [← TauCeti.IsRegularLocalRing.depth_eq_ringKrullDim,
    depth_localization_idealOfVars_fin_three K]
  rfl

/-- The `R₃`-linear inclusion `R₃ →ₗ[R₃] (Fin 3 → R₃)` over
`R₃ = Localization.AtPrime (idealOfVars (Fin 3) K)` sending `1` to `(X₀, X₁, X₂)`. -/
@[expose]
noncomputable def varsInclusionFinThree :
    Localization.AtPrime (idealOfVars (Fin 3) K) →ₗ[Localization.AtPrime (idealOfVars (Fin 3) K)]
      (Fin 3 → Localization.AtPrime (idealOfVars (Fin 3) K)) :=
  LinearMap.toSpanSingleton _ _ fun i ↦
    algebraMap (MvPolynomial (Fin 3) K) (Localization.AtPrime (idealOfVars (Fin 3) K)) (X i)

/-- Unfolds `MvPolynomial.varsInclusionFinThree`. -/
theorem varsInclusionFinThree_def :
    varsInclusionFinThree K = LinearMap.toSpanSingleton _ _ fun i ↦
      algebraMap (MvPolynomial (Fin 3) K) (Localization.AtPrime (idealOfVars (Fin 3) K)) (X i) :=
  rfl

/-- Coordinatewise evaluation of `MvPolynomial.varsInclusionFinThree`. -/
@[simp, grind =]
theorem varsInclusionFinThree_apply
    (r : Localization.AtPrime (idealOfVars (Fin 3) K)) (i : Fin 3) :
    varsInclusionFinThree K r i =
      r * algebraMap (MvPolynomial (Fin 3) K)
        (Localization.AtPrime (idealOfVars (Fin 3) K)) (X i) :=
  rfl

/-- Evaluating `MvPolynomial.varsInclusionFinThree` at `1` yields the images of the three
indeterminates in `Localization.AtPrime (idealOfVars (Fin 3) K)`. -/
@[simp]
theorem varsInclusionFinThree_one :
    varsInclusionFinThree K 1 = fun i ↦
      algebraMap (MvPolynomial (Fin 3) K)
        (Localization.AtPrime (idealOfVars (Fin 3) K)) (X i) := by
  ext i; simp

/-- The finitely generated cokernel `(Fin 3 → R₃) ⧸ LinearMap.range (varsInclusionFinThree K)` over
`R₃ = Localization.AtPrime (idealOfVars (Fin 3) K)`. -/
abbrev varsCokerFinThree : Type u :=
  (Fin 3 → Localization.AtPrime (idealOfVars (Fin 3) K)) ⧸
    LinearMap.range (varsInclusionFinThree K)

/-- The cokernel `MvPolynomial.varsCokerFinThree K` is a finitely generated module over
`Localization.AtPrime (idealOfVars (Fin 3) K)`. -/
theorem finite_varsCokerFinThree :
    Module.Finite (Localization.AtPrime (idealOfVars (Fin 3) K)) (varsCokerFinThree K) :=
  inferInstance

/-- **Dimension-three sharpness of the `Hom` depth bound.** Over
`R₃ = Localization.AtPrime (idealOfVars (Fin 3) K)`, the dual of the finitely generated cokernel
`varsCokerFinThree K` has depth `2` (strictly less than `depth R₃ = 3`). -/
theorem depth_dual_varsCokerFinThree :
    IsLocalRing.depth (ModuleCat.of (Localization.AtPrime (idealOfVars (Fin 3) K))
      (Module.Dual (Localization.AtPrime (idealOfVars (Fin 3) K)) (varsCokerFinThree K))) = 2 := by
  refine depth_dual_coker_fin_three_of_span_maximalIdeal
    (fun i ↦ algebraMap (MvPolynomial (Fin 3) K)
      (Localization.AtPrime (idealOfVars (Fin 3) K)) (X i)) ?_
    (depth_localization_idealOfVars_fin_three K)
  let f := algebraMap (MvPolynomial (Fin 3) K) (Localization.AtPrime (idealOfVars (Fin 3) K))
  calc Ideal.span (Set.range fun i : Fin 3 ↦ f (X i))
      = Ideal.map f (idealOfVars (Fin 3) K) := by
        change _ = Ideal.map f (Ideal.span (Set.range (X : Fin 3 → MvPolynomial (Fin 3) K)))
        rw [Ideal.map_span, ← Set.range_comp]; rfl
    _ = maximalIdeal _ := Localization.AtPrime.map_eq_maximalIdeal

/-- Rational specialization: `R₃ = Localization.AtPrime (idealOfVars (Fin 3) ℚ)` has self-depth
`3`. -/
theorem depth_localization_idealOfVars_fin_three_rat :
    IsLocalRing.depth (ModuleCat.of (Localization.AtPrime (idealOfVars (Fin 3) ℚ))
      (Localization.AtPrime (idealOfVars (Fin 3) ℚ))) = 3 :=
  depth_localization_idealOfVars_fin_three ℚ

/-- Rational specialization: over `R₃ = Localization.AtPrime (idealOfVars (Fin 3) ℚ)`, the dual of
the finitely generated cokernel `varsCokerFinThree ℚ` has depth `2`. -/
theorem depth_dual_varsCokerFinThree_rat :
    IsLocalRing.depth (ModuleCat.of (Localization.AtPrime (idealOfVars (Fin 3) ℚ))
      (Module.Dual (Localization.AtPrime (idealOfVars (Fin 3) ℚ)) (varsCokerFinThree ℚ))) = 2 :=
  depth_dual_varsCokerFinThree ℚ

/-- Sharpness witness at threshold `2`: over `R₃ = Localization.AtPrime (idealOfVars (Fin 3) ℚ)`,
`depth (Module.Dual R₃ (varsCokerFinThree ℚ)) < depth R₃` (`2 < 3`). -/
theorem depth_dual_varsCokerFinThree_lt_depth_self_rat :
    IsLocalRing.depth (ModuleCat.of (Localization.AtPrime (idealOfVars (Fin 3) ℚ))
      (Module.Dual (Localization.AtPrime (idealOfVars (Fin 3) ℚ)) (varsCokerFinThree ℚ))) <
      IsLocalRing.depth (ModuleCat.of (Localization.AtPrime (idealOfVars (Fin 3) ℚ))
        (Localization.AtPrime (idealOfVars (Fin 3) ℚ))) := by
  rw [depth_dual_varsCokerFinThree_rat, depth_localization_idealOfVars_fin_three_rat]; decide

end DimThreeSharpness

end MvPolynomial

/-! ### Exact depth and Cohen–Macaulay criterion for trivial square-zero extensions -/

namespace TrivSqZeroExt

section DepthAndCohenMacaulay

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  {M : Type v} [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
  [Module.Finite R M]

/-- **Depth invariance under restriction of scalars for `TrivSqZeroExt R M`.** Let `R` be a
Noetherian local ring, `M` a finitely generated `R`-module, and `W` a finitely generated module
over `TrivSqZeroExt R M`. Then `W` has the same depth over `TrivSqZeroExt R M` as over `R`. -/
theorem depth_eq_depth_restrictScalars {W : Type w} [AddCommGroup W] [Module R W]
    [Module (TrivSqZeroExt R M) W] [IsScalarTower R (TrivSqZeroExt R M) W]
    [Module.Finite (TrivSqZeroExt R M) W] [Small.{w} R] [Small.{w} (TrivSqZeroExt R M)] :
    IsLocalRing.depth.{w, max u v} (ModuleCat.of (TrivSqZeroExt R M) W) =
      IsLocalRing.depth.{w, u} (ModuleCat.of R W) := by
  let S := TrivSqZeroExt R M
  have hle : (maximalIdeal S).primeCompl ≤ IsUnit.submonoid S :=
    fun _ hu ↦ notMem_maximalIdeal.1 hu
  have hsurj : Function.Surjective (algebraMap S (Localization.AtPrime (maximalIdeal S))) := by
    intro z
    obtain ⟨s, rfl⟩ := (IsLocalization.atUnits S (maximalIdeal S).primeCompl
      (S := Localization.AtPrime (maximalIdeal S)) hle).surjective z
    exact ⟨s, by simp⟩
  have : Module.Finite (Localization.AtPrime (maximalIdeal S))
      (LocalizedModule (maximalIdeal S).primeCompl W) :=
    .of_isLocalizedModule (maximalIdeal S).primeCompl
      (LocalizedModule.mkLinearMap (maximalIdeal S).primeCompl W)
  have : Small.{max w (max u v)} S := small_max.{w} S
  have : Small.{max w (max u v)} (Localization.AtPrime (maximalIdeal S)) := small_max.{w} _
  rw [IsLocalRing.depth_eq_iInf_localization_maximal (R := R) (S := S) (N := W)]
  have hiInf : (⨅ 𝔫 : MaximalSpectrum S,
      IsLocalRing.depth (ModuleCat.of (Localization.AtPrime 𝔫.asIdeal)
        (LocalizedModule 𝔫.asIdeal.primeCompl W))) =
      IsLocalRing.depth (ModuleCat.of (Localization.AtPrime (maximalIdeal S))
        (LocalizedModule (maximalIdeal S).primeCompl W)) := by
    let mS : MaximalSpectrum S := ⟨maximalIdeal S, maximalIdeal.isMaximal S⟩
    refine le_antisymm (iInf_le _ mS) (le_iInf fun 𝔫 ↦ ?_)
    obtain rfl : 𝔫 = mS := MaximalSpectrum.ext (IsLocalRing.eq_maximalIdeal 𝔫.isMaximal)
    exact le_rfl
  have : IsLocalization (maximalIdeal S).primeCompl S := IsLocalization.self hle
  have : IsLocalizedModule (maximalIdeal S).primeCompl (LinearMap.id : W →ₗ[S] W) :=
    isLocalizedModule_id (maximalIdeal S).primeCompl W S
  rw [hiInf, ← IsLocalRing.depth_eq_depth_of_surjective (R := S) hsurj,
    ← IsLocalRing.depth_eq_of_linearEquiv (R := S)
      (M := W) (M' := LocalizedModule (maximalIdeal S).primeCompl W)
      (IsLocalizedModule.iso (maximalIdeal S).primeCompl (LinearMap.id : W →ₗ[S] W)).symm]

variable [Small.{v} R]

/-- **Exact self-depth of `TrivSqZeroExt R M`.** Over a Noetherian local ring `R` and a finitely
generated `R`-module `M`, the self-depth of `TrivSqZeroExt R M` equals `depth R ⊓ depth M`. -/
theorem depth_self_eq_inf :
    IsLocalRing.depth (ModuleCat.of (TrivSqZeroExt R M) (TrivSqZeroExt R M)) =
      IsLocalRing.depth.{u, u} (ModuleCat.of R R) ⊓
        IsLocalRing.depth.{v, u} (ModuleCat.of R M) := by
  have : Small.{max v u} R := small_max.{v} R
  rw [depth_eq_depth_restrictScalars (R := R) (M := M) (W := TrivSqZeroExt R M)]
  let eProd : TrivSqZeroExt R M ≃ₗ[R] ULift.{v} R × ULift.{u} M :=
    { toFun x := (ULift.up x.fst, ULift.up x.snd), invFun p := inl p.1.down + inr p.2.down,
      left_inv x := by ext <;> simp, right_inv p := by ext <;> simp,
      map_add' _ _ := by ext <;> rfl, map_smul' _ _ := by ext <;> rfl }
  rw [IsLocalRing.depth_eq_of_linearEquiv (M := TrivSqZeroExt R M)
      (M' := ULift.{v} R × ULift.{u} M) eProd, IsLocalRing.depth_prod,
    IsLocalRing.depth_eq_of_linearEquiv (M := ULift.{v} R) (M' := R) ULift.moduleEquiv,
    IsLocalRing.depth_eq_of_linearEquiv (M := ULift.{u} M) (M' := M) ULift.moduleEquiv]

/-- **Cohen–Macaulay criterion for `TrivSqZeroExt R M`.** Over a Noetherian local ring `R` and a
finitely generated `R`-module `M`, the trivial square-zero extension `TrivSqZeroExt R M` is
Cohen–Macaulay over itself if and only if `R` is Cohen–Macaulay over itself and
`ringKrullDim R ≤ depth M`. -/
theorem isCohenMacaulay_self_iff :
    Module.IsCohenMacaulay (TrivSqZeroExt R M) (TrivSqZeroExt R M) ↔
      Module.IsCohenMacaulay R R ∧
        ringKrullDim R ≤ (IsLocalRing.depth.{v, u} (ModuleCat.of R M) : WithBot ℕ∞) := by
  rw [Module.isCohenMacaulay_iff_supportDim_le_depth,
    Module.isCohenMacaulay_iff_supportDim_le_depth,
    Module.supportDim_self_eq_ringKrullDim, Module.supportDim_self_eq_ringKrullDim,
    ringKrullDim_eq, depth_self_eq_inf]
  have hinf : ((IsLocalRing.depth.{u, u} (ModuleCat.of R R) ⊓
      IsLocalRing.depth.{v, u} (ModuleCat.of R M) : ℕ∞) : WithBot ℕ∞) =
      (IsLocalRing.depth.{u, u} (ModuleCat.of R R) : WithBot ℕ∞) ⊓
        (IsLocalRing.depth.{v, u} (ModuleCat.of R M) : WithBot ℕ∞) :=
    WithBot.coe_mono.map_inf _ _
  rw [hinf, le_inf_iff]

/-- Equivalent maximal-Cohen–Macaulay form of `TrivSqZeroExt.isCohenMacaulay_self_iff`:
`TrivSqZeroExt R M` is Cohen–Macaulay over itself if and only if `R` is Cohen–Macaulay and either
`M` is subsingleton or `M` is Cohen–Macaulay with `depth M = supportDim R M = ringKrullDim R`. -/
theorem isCohenMacaulay_self_iff_or :
    Module.IsCohenMacaulay (TrivSqZeroExt R M) (TrivSqZeroExt R M) ↔
      Module.IsCohenMacaulay R R ∧
        (Subsingleton M ∨
          Module.IsCohenMacaulay R M ∧ Module.supportDim R M = ringKrullDim R) := by
  rw [isCohenMacaulay_self_iff]
  refine and_congr_right' ?_
  rcases subsingleton_or_nontrivial M with hsub | hnt
  · rw [IsLocalRing.depth_eq_top_of_subsingleton]; exact iff_of_true le_top (Or.inl hsub)
  · rw [or_iff_right (not_subsingleton M), Module.isCohenMacaulay_iff_depth_eq]
    refine ⟨fun hle ↦ ?_, fun ⟨hcm, hsupp⟩ ↦ (hcm.trans hsupp).ge⟩
    have hsup := IsLocalRing.depth_le_supportDim (R := R) (M := M)
    have hkrull := Module.supportDim_le_ringKrullDim R M
    exact ⟨le_antisymm hsup (hkrull.trans hle), le_antisymm hkrull (hle.trans hsup)⟩

/-- Ring-level Cohen–Macaulay criterion (`TauCeti.Ring.IsCohenMacaulay`) for `TrivSqZeroExt R M`
over a Noetherian local ring `R`. -/
theorem isCohenMacaulay_ring_iff :
    TauCeti.Ring.IsCohenMacaulay (TrivSqZeroExt R M) ↔
      TauCeti.Ring.IsCohenMacaulay R ∧
        ringKrullDim R ≤ (IsLocalRing.depth.{v, u} (ModuleCat.of R M) : WithBot ℕ∞) := by
  simp only [TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing, isCohenMacaulay_self_iff]

/-- Maximal-Cohen–Macaulay dichotomy for `TauCeti.Ring.IsCohenMacaulay (TrivSqZeroExt R M)` over a
Noetherian local ring `R`. -/
theorem isCohenMacaulay_ring_iff_or :
    TauCeti.Ring.IsCohenMacaulay (TrivSqZeroExt R M) ↔
      TauCeti.Ring.IsCohenMacaulay R ∧
        (Subsingleton M ∨
          Module.IsCohenMacaulay R M ∧ Module.supportDim R M = ringKrullDim R) := by
  simp only [TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing, isCohenMacaulay_self_iff_or]

end DepthAndCohenMacaulay

section Witnesses

open scoped MvPolynomial

/-- Positive `[Nontrivial]` witness in dimension `0`: `TrivSqZeroExt ℚ (Fin 2 → ℚ)` is
Cohen–Macaulay over itself. -/
theorem isCohenMacaulay_self_rat_fin_two :
    Module.IsCohenMacaulay (TrivSqZeroExt ℚ (Fin 2 → ℚ)) (TrivSqZeroExt ℚ (Fin 2 → ℚ)) := by
  rw [isCohenMacaulay_self_iff, ringKrullDim_eq_zero_of_field ℚ]
  exact ⟨Module.isCohenMacaulay_of_krullDimLE_zero, WithBot.coe_le_coe.2 zero_le⟩

/-- Positive `[Nontrivial]` witness in dimension `0`: `TrivSqZeroExt ℚ (Fin 2 → ℚ)` is a
Cohen–Macaulay ring. -/
theorem isCohenMacaulay_ring_rat_fin_two :
    TauCeti.Ring.IsCohenMacaulay (TrivSqZeroExt ℚ (Fin 2 → ℚ)) :=
  TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.2 isCohenMacaulay_self_rat_fin_two

/-- Positive `[Nontrivial]` witness in dimension `3`: the dual numbers over
`Localization.AtPrime (MvPolynomial.idealOfVars (Fin 3) ℚ)` are Cohen–Macaulay over themselves. -/
theorem isCohenMacaulay_self_localization_idealOfVars_fin_three_rat :
    Module.IsCohenMacaulay
      (TrivSqZeroExt (Localization.AtPrime (MvPolynomial.idealOfVars (Fin 3) ℚ))
        (Localization.AtPrime (MvPolynomial.idealOfVars (Fin 3) ℚ)))
      (TrivSqZeroExt (Localization.AtPrime (MvPolynomial.idealOfVars (Fin 3) ℚ))
        (Localization.AtPrime (MvPolynomial.idealOfVars (Fin 3) ℚ))) :=
  isCohenMacaulay_self_iff_or.2 ⟨TauCeti.IsRegularLocalRing.isCohenMacaulay,
    Or.inr ⟨TauCeti.IsRegularLocalRing.isCohenMacaulay, Module.supportDim_self_eq_ringKrullDim _⟩⟩

/-- Positive `[Nontrivial]` witness in dimension `3`: `TrivSqZeroExt R₃ R₃` over
`R₃ = Localization.AtPrime (MvPolynomial.idealOfVars (Fin 3) ℚ)` is a Cohen–Macaulay ring. -/
theorem isCohenMacaulay_ring_localization_idealOfVars_fin_three_rat :
    TauCeti.Ring.IsCohenMacaulay
      (TrivSqZeroExt (Localization.AtPrime (MvPolynomial.idealOfVars (Fin 3) ℚ))
        (Localization.AtPrime (MvPolynomial.idealOfVars (Fin 3) ℚ))) :=
  TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.2
    isCohenMacaulay_self_localization_idealOfVars_fin_three_rat

/-- Negative `[Nontrivial]` witness in dimension `3`: extending
`R₃ = Localization.AtPrime (MvPolynomial.idealOfVars (Fin 3) ℚ)` by `R₃ ⧸ maximalIdeal R₃` breaks
Cohen–Macaulayness (`depth = 0 < 3 = dim`). -/
theorem not_isCohenMacaulay_self_quotient_maximalIdeal_fin_three_rat :
    ¬ Module.IsCohenMacaulay
      (TrivSqZeroExt (Localization.AtPrime (MvPolynomial.idealOfVars (Fin 3) ℚ))
        (Localization.AtPrime (MvPolynomial.idealOfVars (Fin 3) ℚ) ⧸
          maximalIdeal (Localization.AtPrime (MvPolynomial.idealOfVars (Fin 3) ℚ))))
      (TrivSqZeroExt (Localization.AtPrime (MvPolynomial.idealOfVars (Fin 3) ℚ))
        (Localization.AtPrime (MvPolynomial.idealOfVars (Fin 3) ℚ) ⧸
          maximalIdeal (Localization.AtPrime (MvPolynomial.idealOfVars (Fin 3) ℚ)))) := by
  refine not_isCohenMacaulay (IsLocalRing.depth_eq_zero_iff_nontrivial_linearMap.2
    ⟨LinearMap.id, 0, fun h ↦ one_ne_zero
      (α := Localization.AtPrime (MvPolynomial.idealOfVars (Fin 3) ℚ) ⧸
        maximalIdeal (Localization.AtPrime (MvPolynomial.idealOfVars (Fin 3) ℚ)))
      (by simpa using LinearMap.congr_fun h 1)⟩) ?_
  rw [MvPolynomial.ringKrullDim_localization_idealOfVars_fin_three ℚ]; decide

/-- Negative `[Nontrivial]` ring-level witness: `TrivSqZeroExt R₃ (R₃ ⧸ maximalIdeal R₃)` over
`R₃ = Localization.AtPrime (MvPolynomial.idealOfVars (Fin 3) ℚ)` is not a Cohen–Macaulay ring. -/
theorem not_isCohenMacaulay_ring_quotient_maximalIdeal_fin_three_rat :
    ¬ TauCeti.Ring.IsCohenMacaulay
      (TrivSqZeroExt (Localization.AtPrime (MvPolynomial.idealOfVars (Fin 3) ℚ))
        (Localization.AtPrime (MvPolynomial.idealOfVars (Fin 3) ℚ) ⧸
          maximalIdeal (Localization.AtPrime (MvPolynomial.idealOfVars (Fin 3) ℚ)))) :=
  mt TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.1
    not_isCohenMacaulay_self_quotient_maximalIdeal_fin_three_rat

end Witnesses

end TrivSqZeroExt

end
