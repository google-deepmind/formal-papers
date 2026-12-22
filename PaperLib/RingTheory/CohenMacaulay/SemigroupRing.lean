module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import TauCeti.RingTheory.CohenMacaulay.Ring

import PaperLib.RingTheory.CohenMacaulay.Permanence.Flat
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.Algebra.Group.Submonoid.GroupCompletion
import TauCeti.RingTheory.CohenMacaulay.Flat
import TauCeti.RingTheory.CohenMacaulay.RegularSequence
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Integral

/-!
# Cohen–Macaulay Simplicial Affine Semigroup Rings

Establishes finite-free Cohen–Macaulay permanence over multivariate polynomial rings and
Goto–Suzuki–Watanabe's necessary condition for simplicial affine semigroup rings `k[S]` to be
Cohen–Macaulay (`TauCeti.Ring.IsCohenMacaulay`), together with concrete Cohen–Macaulay and
non-Cohen–Macaulay witnesses.

## Main declarations

* `CommRing.isCohenMacaulay_mvPolynomial_of_field`,
  `CommRing.isCohenMacaulay_of_finite_free`,
  `CommRing.isCohenMacaulay_of_finite_free_mvPolynomial`,
  `AddMonoidAlgebra.isCohenMacaulay_of_moduleFinite_free`: multivariate polynomial rings over a
  field and finite-free algebras over a Cohen–Macaulay base are Cohen–Macaulay.
* `AffineAddMonoid.castIntHom`, `AddMonoidAlgebra.simplicialAlgHom`: canonical lattice
  embedding `(Fin p → ℕ) →+ (Fin p → ℤ)` and simplicial subalgebra homomorphism
  `MvPolynomial (Fin p) k →ₐ[k] AddMonoidAlgebra k M`.
* `AddMonoidAlgebra.ringKrullDim_eq_of_simplicial`: a simplicial affine semigroup ring in `ℕᵖ`
  has Krull dimension `p`.
* `AddMonoidAlgebra.mem_mrange_grothendieckOf_of_isCohenMacaulay`,
  `AddMonoidAlgebra.mem_of_mem_add_of_isCohenMacaulay`: Goto–Suzuki–Watanabe necessity for
  Cohen–Macaulay simplicial affine semigroup rings.
* `AddMonoidAlgebra.isCohenMacaulay_top_fin`, `AddMonoidAlgebra.isCohenMacaulay_top_fin_two`,
  `AffineAddMonoid.veroneseQuadricSubmonoid`,
  `AddMonoidAlgebra.isCohenMacaulay_veroneseQuadricSubmonoid`,
  `AffineAddMonoid.quarticSubmonoid`, `AddMonoidAlgebra.not_isCohenMacaulay_quarticSubmonoid`:
  concrete Cohen–Macaulay witnesses and Macaulay's non-Cohen–Macaulay quartic curve semigroup.

## References

* I. García-Marco, R. Tapia-Ramos, A. Vigneron-Tenorio, *A note on strong affine semigroups*,
  arXiv:2606.28420 (2026) (source licensed under CC BY 4.0).
-/

public section

universe u v

/-! ### 1. Finite-free Cohen–Macaulay permanence -/

namespace CommRing

open TensorProduct

open scoped TensorProduct

/-- The multivariate polynomial ring `MvPolynomial (Fin p) k` over a field `k` is
Cohen–Macaulay. -/
theorem isCohenMacaulay_mvPolynomial_of_field (k : Type u) [Field k] (p : ℕ) :
    TauCeti.Ring.IsCohenMacaulay (MvPolynomial (Fin p) k) := by
  have : Ring.KrullDimLE 0 k := Ring.krullDimLE_iff.mpr (by simp)
  have hCMk : TauCeti.Ring.IsCohenMacaulay k := TauCeti.Ring.IsCohenMacaulay.of_krullDimLE_zero
  exact TauCeti.Ring.isCohenMacaulay_iff_forall_localization.mpr fun q _ ↦
    MvPolynomial.isCohenMacaulay_localization_atPrime hCMk.isCohenMacaulay_localization q

/-- A module-finite, free algebra over a Cohen–Macaulay commutative ring is Cohen–Macaulay. -/
theorem isCohenMacaulay_of_finite_free {R : Type u} {B : Type v}
    [CommRing R] [TauCeti.Ring.IsCohenMacaulay R] [CommRing B] [Algebra R B]
    [Module.Finite R B] [Module.Free R B] : TauCeti.Ring.IsCohenMacaulay B := by
  have : IsNoetherianRing B := IsNoetherianRing.of_finite R B
  have : Module.Flat R B := Module.Flat.of_free
  have hM : Module.IsGloballyCohenMacaulay R R :=
    Module.isGloballyCohenMacaulay_self_iff.mpr inferInstance
  have hfib : ∀ (q : Ideal R) [q.IsPrime], TauCeti.Ring.IsCohenMacaulay (q.Fiber B) := by
    intro q _
    have : Module.Finite q.ResidueField (q.Fiber B) := inferInstance
    have : IsNoetherianRing (q.Fiber B) := IsNoetherianRing.of_finite q.ResidueField (q.Fiber B)
    have : Algebra.IsIntegral q.ResidueField (q.Fiber B) :=
      Algebra.IsIntegral.of_finite q.ResidueField (q.Fiber B)
    have hdim : ringKrullDim (q.Fiber B) ≤ 0 := by
      simpa [ringKrullDim_eq_zero_of_field] using
        TauCeti.ringKrullDim_le_of_isIntegral (R := q.ResidueField) (S := q.Fiber B)
    have : Ring.KrullDimLE 0 (q.Fiber B) := Ring.krullDimLE_iff.mpr hdim
    exact TauCeti.Ring.IsCohenMacaulay.of_krullDimLE_zero
  have hBM : Module.IsGloballyCohenMacaulay B (B ⊗[R] R) :=
    hM.tensorProduct_of_flat hfib
  exact Module.isGloballyCohenMacaulay_self_iff.mp <|
    ((AlgebraTensorModule.rid R B B).isGloballyCohenMacaulay_iff).mp hBM

/-- A commutative ring `B` that is finite and free as a module over `MvPolynomial (Fin p) k`
via a ring homomorphism `f : MvPolynomial (Fin p) k →+* B` is Cohen–Macaulay. -/
theorem isCohenMacaulay_of_finite_free_mvPolynomial {k : Type u} {B : Type v}
    [Field k] [CommRing B] {p : ℕ} (f : MvPolynomial (Fin p) k →+* B)
    (hfin : let _ := f.toAlgebra; Module.Finite (MvPolynomial (Fin p) k) B)
    (hfree : let _ := f.toAlgebra; Module.Free (MvPolynomial (Fin p) k) B) :
    TauCeti.Ring.IsCohenMacaulay B := by
  let _ := f.toAlgebra
  have : TauCeti.Ring.IsCohenMacaulay (MvPolynomial (Fin p) k) :=
    isCohenMacaulay_mvPolynomial_of_field k p
  exact isCohenMacaulay_of_finite_free (R := MvPolynomial (Fin p) k) (B := B)

end CommRing

/-! ### 2. Simplicial subalgebra map and lattice embedding -/

namespace AffineAddMonoid

/-- The coordinatewise inclusion `(Fin p → ℕ) →+ (Fin p → ℤ)`. -/
@[expose] def castIntHom (p : ℕ) : (Fin p → ℕ) →+ (Fin p → ℤ) where
  toFun x i := (x i : ℤ)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Definitional expansion of `AffineAddMonoid.castIntHom`. -/
theorem castIntHom_def (p : ℕ) :
    castIntHom p =
      { toFun := fun x i ↦ (x i : ℤ), map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :=
  rfl

/-- Evaluating `AffineAddMonoid.castIntHom` on a vector `x` at coordinate `i` casts `x i` to `ℤ`.
-/
@[simp]
theorem castIntHom_apply (p : ℕ) (x : Fin p → ℕ) (i : Fin p) :
    castIntHom p x i = (x i : ℤ) :=
  rfl

private lemma castIntHom_injective (p : ℕ) : Function.Injective (castIntHom p) := by
  intro x y hxy
  ext i
  exact Int.natCast_inj.mp (congr_fun hxy i)

end AffineAddMonoid

namespace AddMonoidAlgebra

open Algebra IsLocalRing RingTheory.Sequence Pointwise

/-- The canonical `k`-algebra homomorphism `MvPolynomial (Fin p) k →ₐ[k] AddMonoidAlgebra k M`
sending `MvPolynomial.X i` to `single (e i) 1`. -/
@[expose] noncomputable def simplicialAlgHom (k : Type u) [CommSemiring k] {M : Type v}
    [AddCommMonoid M] {p : ℕ} (e : Fin p → M) :
    MvPolynomial (Fin p) k →ₐ[k] AddMonoidAlgebra k M :=
  MvPolynomial.aeval fun i ↦ single (e i) (1 : k)

/-- Definitional expansion of `AddMonoidAlgebra.simplicialAlgHom`. -/
theorem simplicialAlgHom_def (k : Type u) [CommSemiring k] {M : Type v}
    [AddCommMonoid M] {p : ℕ} (e : Fin p → M) :
    simplicialAlgHom k e = MvPolynomial.aeval fun i ↦ single (e i) (1 : k) :=
  rfl

/-- `AddMonoidAlgebra.simplicialAlgHom` sends `MvPolynomial.X i` to `single (e i) 1`. -/
@[simp]
theorem simplicialAlgHom_X (k : Type u) [CommSemiring k] {M : Type v}
    [AddCommMonoid M] {p : ℕ} (e : Fin p → M) (i : Fin p) :
    simplicialAlgHom k e (MvPolynomial.X i) = single (e i) (1 : k) := by
  rw [simplicialAlgHom_def, MvPolynomial.aeval_X]

private lemma prod_single_one {k : Type u} [CommSemiring k] {M : Type v} [AddCommMonoid M]
    {ι : Type*} (s : Finset ι) (g : ι → M) :
    (∏ i ∈ s, single (g i) (1 : k)) = single (∑ i ∈ s, g i) (1 : k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [one_def]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, single_mul_single, one_mul]

/-- `AddMonoidAlgebra.simplicialAlgHom` maps `MvPolynomial.monomial d c` to the monomial
`single (∑ i, d i • e i) c`. -/
theorem simplicialAlgHom_monomial (k : Type u) [CommSemiring k] {M : Type v}
    [AddCommMonoid M] {p : ℕ} (e : Fin p → M) (d : Fin p →₀ ℕ) (c : k) :
    simplicialAlgHom k e (MvPolynomial.monomial d c) =
      single (∑ i : Fin p, d i • e i) c := by
  classical
  rw [simplicialAlgHom_def, MvPolynomial.aeval_monomial]
  have hprod : (d.prod fun i k_1 ↦ (single (e i) (1 : k)) ^ k_1) =
      single (∑ i : Fin p, d i • e i) (1 : k) := by
    rw [Finsupp.prod]
    have hpow (i : Fin p) : (single (e i) (1 : k)) ^ d i = single (d i • e i) (1 : k) := by
      rw [single_pow, one_pow]
    calc ∏ i ∈ d.support, (single (e i) (1 : k)) ^ d i
        = ∏ i : Fin p, (single (e i) (1 : k)) ^ d i := by
          refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
          rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
      _ = ∏ i : Fin p, single (d i • e i) (1 : k) := by simp_rw [hpow]
      _ = single (∑ i : Fin p, d i • e i) (1 : k) := prod_single_one _ _
  rw [hprod, ← Algebra.smul_def, smul_single, smul_eq_mul, mul_one]

/-- If `AddMonoidAlgebra k M` is finite and free over `MvPolynomial (Fin p) k` via
`AddMonoidAlgebra.simplicialAlgHom k e`, then `AddMonoidAlgebra k M` is Cohen–Macaulay. -/
theorem isCohenMacaulay_of_moduleFinite_free {k : Type u} {M : Type v}
    [Field k] [AddCommMonoid M] {p : ℕ} (e : Fin p → M)
    (hfin : let _ := (simplicialAlgHom k e).toRingHom.toAlgebra
      Module.Finite (MvPolynomial (Fin p) k) (AddMonoidAlgebra k M))
    (hfree : let _ := (simplicialAlgHom k e).toRingHom.toAlgebra
      Module.Free (MvPolynomial (Fin p) k) (AddMonoidAlgebra k M)) :
    TauCeti.Ring.IsCohenMacaulay (AddMonoidAlgebra k M) :=
  CommRing.isCohenMacaulay_of_finite_free_mvPolynomial (simplicialAlgHom k e).toRingHom hfin hfree

/-! ### 3. Pointed augmentation, Krull dimension, and Goto–Suzuki–Watanabe necessity -/

private lemma add_eq_zero_iff_of_subsingleton {M : Type*} [AddCommMonoid M]
    [Subsingleton (AddUnits M)] {a b : M} : a + b = 0 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by rw [ha, hb, add_zero]⟩
  have hua : IsAddUnit a := ⟨⟨a, b, h, add_comm a b ▸ h⟩, rfl⟩
  obtain ⟨u, rfl⟩ := hua
  have hu : u = 0 := Subsingleton.elim u 0
  have ha : (u : M) = 0 := by simp [hu]
  exact ⟨ha, by simpa [ha] using h⟩

private noncomputable def pointedAugmentation (k : Type u) [CommSemiring k] (M : Type v)
    [AddCommMonoid M] [Subsingleton (AddUnits M)] : AddMonoidAlgebra k M →ₐ[k] k where
  toFun f := f.coeff 0
  map_one' := by simp [one_def]
  map_mul' f g := by
    classical
    rw [coeff_mul, Finsupp.sum]
    simp_rw [Finsupp.sum, add_eq_zero_iff_of_subsingleton]
    by_cases hf : (0 : M) ∈ f.coeff.support
    · rw [Finset.sum_eq_single (0 : M)
        (fun a _ ha0 ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha0]) (fun h ↦ absurd hf h)]
      by_cases hg : (0 : M) ∈ g.coeff.support
      · rw [Finset.sum_eq_single (0 : M) (fun b _ hb0 ↦ by simp [hb0]) (fun h ↦ absurd hg h)]
        simp
      · rw [Finsupp.notMem_support_iff.mp hg, mul_zero]
        exact Finset.sum_eq_zero fun b hb ↦ by
          have hb0 : b ≠ 0 := fun h ↦ hg (h ▸ hb)
          simp [hb0]
    · rw [Finsupp.notMem_support_iff.mp hf, zero_mul]
      exact Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun _ _ ↦ by
        have ha0 : a ≠ 0 := fun h ↦ hf (h ▸ ha)
        simp [ha0]
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := by
    classical
    change ((algebraMap k (AddMonoidAlgebra k M)) c).coeff 0 = c
    rw [Algebra.algebraMap_eq_smul_one, one_def, smul_single, smul_eq_mul, mul_one,
      coeff_single, Finsupp.single_eq_same]

private lemma pointedAugmentation_apply {k : Type u} [CommSemiring k] {M : Type v}
    [AddCommMonoid M] [Subsingleton (AddUnits M)] (f : AddMonoidAlgebra k M) :
    pointedAugmentation k M f = f.coeff 0 :=
  rfl

private noncomputable def pointedMaximalIdeal (k : Type u) [CommSemiring k] (M : Type v)
    [AddCommMonoid M] [Subsingleton (AddUnits M)] : Ideal (AddMonoidAlgebra k M) :=
  RingHom.ker (pointedAugmentation k M).toRingHom

private lemma mem_pointedMaximalIdeal_iff {k : Type u} [CommSemiring k] {M : Type v}
    [AddCommMonoid M] [Subsingleton (AddUnits M)] {f : AddMonoidAlgebra k M} :
    f ∈ pointedMaximalIdeal k M ↔ f.coeff 0 = 0 :=
  Iff.rfl

private lemma isMaximal_pointedMaximalIdeal (k : Type u) [Field k] (M : Type v)
    [AddCommMonoid M] [Subsingleton (AddUnits M)] :
    (pointedMaximalIdeal k M).IsMaximal := by
  refine RingHom.ker_isMaximal_of_surjective (pointedAugmentation k M).toRingHom fun c ↦ ?_
  refine ⟨single 0 c, ?_⟩
  classical
  simp [pointedAugmentation_apply]

private lemma subsingleton_addUnits_submonoid_pi_nat {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) :
    Subsingleton (AddUnits S) := by
  refine ⟨fun u v ↦ ?_⟩
  have hzero (w : AddUnits S) : w = 0 := by
    ext i
    have hadd : (w.val : Fin p → ℕ) i + ((-w : AddUnits S).val : Fin p → ℕ) i = 0 := by
      simpa only [AddSubmonoid.coe_add, Pi.add_apply, ZeroMemClass.coe_zero, Pi.zero_apply] using
        congr_fun (congr_arg Subtype.val w.add_neg) i
    exact (Nat.add_eq_zero_iff.mp hadd).1
  rw [hzero u, hzero v]

private lemma twoUniqueSums_submonoid_pi_nat {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) :
    TwoUniqueSums S := by
  let f : S →+ (Fin p →₀ ℕ) :=
    (Finsupp.addEquivFunOnFinite.symm.toAddMonoidHom).comp S.subtype
  have hf : Function.Injective f :=
    Finsupp.addEquivFunOnFinite.symm.injective.comp S.subtype_injective
  exact TwoUniqueSums.of_injective_addHom f.toAddHom hf inferInstance

private lemma isDomain_submonoid_pi_nat {k : Type u} [Field k] {p : ℕ}
    (S : AddSubmonoid (Fin p → ℕ)) : IsDomain (AddMonoidAlgebra k S) := by
  let _ : TwoUniqueSums S := twoUniqueSums_submonoid_pi_nat S
  infer_instance

private lemma simplicialAlgHom_injective {k : Type u} [Field k] {p : ℕ}
    (S : AddSubmonoid (Fin p → ℕ)) (e : Fin p → S)
    (h_indep : LinearIndependent ℚ (fun i (j : Fin p) ↦ ((e i : Fin p → ℕ) j : ℚ))) :
    Function.Injective (simplicialAlgHom k e) := by
  classical
  let φ : (Fin p →₀ ℕ) → S := fun d ↦ ∑ i : Fin p, d i • e i
  have hφ : Function.Injective φ := by
    intro d₁ d₂ h12
    have hrat : ∑ i : Fin p, ((d₁ i : ℚ) - d₂ i) • (fun j ↦ ((e i : Fin p → ℕ) j : ℚ)) = 0 := by
      ext j
      have hj := congr_fun (congr_arg Subtype.val h12) j
      have hjQ : (∑ i : Fin p, (d₁ i : ℚ) * ((e i : Fin p → ℕ) j : ℚ)) =
          ∑ i : Fin p, (d₂ i : ℚ) * ((e i : Fin p → ℕ) j : ℚ) := by
        exact_mod_cast (by simpa [φ] using hj)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul,
        Finset.sum_sub_distrib]
      linarith
    have hzero := (Fintype.linearIndependent_iff.mp h_indep) (fun i ↦ (d₁ i : ℚ) - d₂ i) hrat
    ext i
    have hi := sub_eq_zero.mp (hzero i)
    exact_mod_cast hi
  rw [injective_iff_map_eq_zero]
  intro P hP
  ext d₀
  have hsum : simplicialAlgHom k e (∑ d ∈ P.support, MvPolynomial.monomial d (P.coeff d)) = 0 := by
    rw [← P.as_sum, hP]
  have hcoeff := congr_arg (fun f : AddMonoidAlgebra k S ↦ f.coeff (φ d₀)) hsum
  have hmap : simplicialAlgHom k e (∑ d ∈ P.support, MvPolynomial.monomial d (P.coeff d)) =
      ∑ d ∈ P.support, simplicialAlgHom k e (MvPolynomial.monomial d (P.coeff d)) :=
    map_sum (simplicialAlgHom k e) _ _
  rw [hmap, coeff_sum, FunLike.coe_sum, Finset.sum_apply,
    AddMonoidAlgebra.coeff_zero, zero_apply] at hcoeff
  simp only [simplicialAlgHom_monomial, coeff_single, Finsupp.single_apply] at hcoeff
  by_cases hd₀ : d₀ ∈ P.support
  · rw [Finset.sum_eq_single d₀
      (fun d _ hd ↦ ite_eq_right_iff.mpr fun heq ↦ absurd (hφ heq.symm) hd)
      (fun h ↦ absurd hd₀ h)] at hcoeff
    rw [ite_eq_left rfl] at hcoeff
    simpa using hcoeff
  · exact (not_not.mp (MvPolynomial.mem_support_iff.not.mp hd₀)).trans (by simp)

private lemma exists_coeffs_of_mem_closure {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)}
    (e : Fin p → S) {x : S} (hx : x ∈ AddSubmonoid.closure (Set.range e)) :
    ∃ m : Fin p → ℕ, x = ∑ i : Fin p, m i • e i := by
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    refine ⟨Pi.single i 1, ?_⟩
    classical
    simp
  | zero =>
    exact ⟨0, by simp⟩
  | add x y _ _ hx' hy' =>
    obtain ⟨mx, rfl⟩ := hx'
    obtain ⟨my, rfl⟩ := hy'
    refine ⟨mx + my, ?_⟩
    simp [add_smul, Finset.sum_add_distrib]

private lemma simplicialAlgHom_isIntegral {k : Type u} [Field k] {p : ℕ}
    (S : AddSubmonoid (Fin p → ℕ)) (e : Fin p → S)
    (h_span : ∀ s : S, ∃ N : ℕ, 0 < N ∧ N • s ∈ AddSubmonoid.closure (Set.range e)) :
    (simplicialAlgHom k e).toRingHom.IsIntegral := by
  intro y
  induction y using induction_linear with
  | zero => exact RingHom.isIntegralElem_zero _
  | add y z hy hz => exact hy.add _ hz
  | single s c =>
    have hc : (simplicialAlgHom k e).toRingHom.IsIntegralElem (single (0 : S) c) := by
      have hC : simplicialAlgHom k e (MvPolynomial.C c) = single 0 c := by
        rw [simplicialAlgHom_def, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
          one_def, smul_single, smul_eq_mul, mul_one]
      rw [← hC]
      exact RingHom.isIntegralElem_map _
    have hs : (simplicialAlgHom k e).toRingHom.IsIntegralElem (single s (1 : k)) := by
      obtain ⟨N, hN, hNs⟩ := h_span s
      obtain ⟨m, hm⟩ := exists_coeffs_of_mem_closure e hNs
      let d : Fin p →₀ ℕ := Finsupp.onFinset Finset.univ m (fun _ _ ↦ Finset.mem_univ _)
      have hmon : simplicialAlgHom k e (MvPolynomial.monomial d (1 : k)) =
          single s (1 : k) ^ N := by
        rw [simplicialAlgHom_monomial, single_pow, one_pow, hm]
        simp [d]
      refine ⟨Polynomial.X ^ N - Polynomial.C (MvPolynomial.monomial d (1 : k)),
        Polynomial.monic_X_pow_sub_C _ hN.ne', ?_⟩
      simp [hmon]
    have hsplit : single s c = single 0 c * single s (1 : k) := by
      rw [single_mul_single, zero_add, mul_one]
    rw [hsplit]
    exact hc.mul _ hs

/-- The Krull dimension of a simplicial affine semigroup ring `AddMonoidAlgebra k S` generated
within `Fin p → ℕ` by `p` `ℚ`-linearly independent rays equals `p`. -/
theorem ringKrullDim_eq_of_simplicial {k : Type u} [Field k] {p : ℕ}
    (S : AddSubmonoid (Fin p → ℕ)) (e : Fin p → S)
    (h_indep : LinearIndependent ℚ (fun i (j : Fin p) ↦ ((e i : Fin p → ℕ) j : ℚ)))
    (h_span : ∀ s : S, ∃ N : ℕ, 0 < N ∧ N • s ∈ AddSubmonoid.closure (Set.range e)) :
    ringKrullDim (AddMonoidAlgebra k S) = p := by
  have hinj := simplicialAlgHom_injective (k := k) S e h_indep
  have hint := simplicialAlgHom_isIntegral (k := k) S e h_span
  have h := TauCeti.ringKrullDim_eq_of_injective_of_isIntegral_mvPolynomial
    (k := k) (simplicialAlgHom k e).toRingHom hinj hint
  simpa using h

private lemma isSMulRegular_quot_of_simplicial_isCohenMacaulay {k : Type u} [Field k] {p : ℕ}
    (S : AddSubmonoid (Fin p → ℕ)) (hS : S.FG) (e : Fin p → S)
    (h_indep : LinearIndependent ℚ (fun i (j : Fin p) ↦ ((e i : Fin p → ℕ) j : ℚ)))
    (h_span : ∀ s : S, ∃ N : ℕ, 0 < N ∧ N • s ∈ AddSubmonoid.closure (Set.range e))
    (hCM : TauCeti.Ring.IsCohenMacaulay (AddMonoidAlgebra k S))
    {i j : Fin p} (hij : i ≠ j) :
    let _ : Subsingleton (AddUnits S) := subsingleton_addUnits_submonoid_pi_nat S
    let 𝔪 := pointedMaximalIdeal k S
    let _ := (isMaximal_pointedMaximalIdeal k S).isPrime
    let L := Localization.AtPrime 𝔪
    let xᵢ := algebraMap (AddMonoidAlgebra k S) L (single (e i) (1 : k))
    let xⱼ := algebraMap (AddMonoidAlgebra k S) L (single (e j) (1 : k))
    IsSMulRegular (QuotSMulTop xᵢ L) xⱼ := by
  classical
  let _ : Subsingleton (AddUnits S) := subsingleton_addUnits_submonoid_pi_nat S
  let _ : IsDomain (AddMonoidAlgebra k S) := isDomain_submonoid_pi_nat S
  have : AddMonoid.FG S := hS
  have : Algebra.FiniteType k (AddMonoidAlgebra k S) := finiteType_of_fg k S
  let 𝔪 := pointedMaximalIdeal k S
  have hmax : 𝔪.IsMaximal := isMaximal_pointedMaximalIdeal k S
  have : 𝔪.IsPrime := hmax.isPrime
  let L := Localization.AtPrime 𝔪
  have : IsNoetherianRing L := IsLocalization.isNoetherianRing 𝔪.primeCompl L inferInstance
  have hdimS : ringKrullDim (AddMonoidAlgebra k S) = p :=
    ringKrullDim_eq_of_simplicial S e h_indep h_span
  have hdimL : ringKrullDim L = p := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height 𝔪 L,
      TauCeti.height_eq_ringKrullDim_of_isMaximal k 𝔪, hdimS]
  have hCM_L : Module.IsCohenMacaulay L L := hCM.isCohenMacaulay_localization 𝔪
  let restIdx : List (Fin p) := ((Finset.univ.erase i).erase j).toList
  let φ := algebraMap (AddMonoidAlgebra k S) L
  let xᵢ := φ (single (e i) (1 : k))
  let xⱼ := φ (single (e j) (1 : k))
  let rs : List L := xᵢ :: xⱼ :: restIdx.map fun r ↦ φ (single (e r) (1 : k))
  have he_ne_zero (r : Fin p) : e r ≠ 0 := by
    intro h0
    have hvec : (fun j : Fin p ↦ ((e r : Fin p → ℕ) j : ℚ)) = 0 := by
      ext j
      simp [h0]
    exact h_indep.ne_zero r hvec
  have hrs_mem (r : Fin p) : φ (single (e r) (1 : k)) ∈ maximalIdeal L := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    refine Ideal.mem_map_of_mem _ ?_
    rw [mem_pointedMaximalIdeal_iff, coeff_single, Finsupp.single_eq_of_ne (he_ne_zero r).symm]
  have hrs : ∀ x ∈ rs, x ∈ maximalIdeal L := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hrs_mem i
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hrs_mem j
      · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
        exact hrs_mem r
  have hrad : maximalIdeal L ≤ (Ideal.ofList rs ⊔ Module.annihilator L L).radical := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
    intro f hf
    rw [mem_pointedMaximalIdeal_iff] at hf
    have hmem_of_ne {s : S} (hs0 : s ≠ 0) :
        φ (single s (1 : k)) ∈ (Ideal.ofList rs).radical := by
      obtain ⟨N, hN, hNs⟩ := h_span s
      obtain ⟨m, hm⟩ := exists_coeffs_of_mem_closure e hNs
      have hNs0 : N • s ≠ 0 := by
        intro hzero
        apply hs0
        ext t
        have ht : N * (s : Fin p → ℕ) t = 0 := by
          simpa using congr_fun (congr_arg Subtype.val hzero) t
        exact (Nat.mul_eq_zero.mp ht).resolve_left hN.ne'
      have hm_ex : ∃ r : Fin p, 0 < m r := by
        by_contra hnone
        push Not at hnone
        have hm0 : ∀ r, m r = 0 := fun r ↦ Nat.eq_zero_of_le_zero (hnone r)
        apply hNs0
        rw [hm]
        simp only [hm0, zero_smul, Finset.sum_const_zero]
      obtain ⟨r, hr⟩ := hm_ex
      let s' : S := (m r - 1) • e r + ∑ t ∈ Finset.univ.erase r, m t • e t
      have hdecomp : N • s = e r + s' := by
        have hr1 : 1 ≤ m r := hr
        rw [hm, ← Finset.add_sum_erase Finset.univ (fun t ↦ m t • e t) (Finset.mem_univ r)]
        conv_lhs => rw [← Nat.sub_add_cancel hr1, add_smul, one_smul]
        dsimp only [s']
        abel
      have hpow :
          (φ (single s (1 : k))) ^ N = φ (single (e r) (1 : k)) * φ (single s' (1 : k)) := by
        have hsm : single (e r + s') (1 : k) = single (e r) (1 : k) * single s' (1 : k) := by
          rw [single_mul_single, mul_one]
        rw [← map_pow, single_pow, one_pow, hdecomp, hsm, map_mul]
      have hmem_rs : φ (single (e r) (1 : k)) ∈ Ideal.ofList rs := by
        apply Ideal.subset_span
        by_cases hri : r = i
        · subst hri; simp [rs, xᵢ]
        · by_cases hrj : r = j
          · subst hrj; simp [rs, xⱼ]
          · refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
            refine List.mem_map.mpr ⟨r, ?_, rfl⟩
            exact Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hrj, Finset.mem_erase.mpr
              ⟨hri, Finset.mem_univ r⟩⟩)
      refine ⟨N, ?_⟩
      rw [hpow]
      exact Ideal.mul_mem_right _ _ hmem_rs
    have hrad_f : φ f ∈ (Ideal.ofList rs).radical := by
      have hf_eq : φ f = ∑ s ∈ f.coeff.support, φ (single s (f.coeff s)) := by
        rw [← map_sum]
        congr 1
        exact (AddMonoidAlgebra.sum_coeff_single f).symm
      rw [hf_eq]
      refine Ideal.sum_mem _ fun s hs ↦ ?_
      have hs0 : s ≠ 0 := by
        intro h0
        subst h0
        exact Finsupp.mem_support_iff.mp hs hf
      have hsplit : single s (f.coeff s) = algebraMap k (AddMonoidAlgebra k S) (f.coeff s) *
          single s (1 : k) := by
        rw [Algebra.algebraMap_eq_smul_one, one_def, smul_single, smul_eq_mul, mul_one,
          single_mul_single, zero_add, mul_one]
      rw [hsplit, map_mul]
      exact Ideal.mul_mem_left _ _ (hmem_of_ne hs0)
    exact Ideal.mem_comap.mpr (Ideal.radical_mono le_sup_left hrad_f)
  have hlen_nat : rs.length = p := by
    have hij' : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    have hi' : i ∈ (Finset.univ : Finset (Fin p)) := Finset.mem_univ i
    have hcard : ((Finset.univ.erase i).erase j).card + 2 = p := by
      rw [Finset.card_erase_of_mem hij', Finset.card_erase_of_mem hi', Finset.card_fin]
      have hp2 : 2 ≤ p := by
        have hlt : 1 < Fintype.card (Fin p) := Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩
        rw [Fintype.card_fin] at hlt
        omega
      omega
    simp only [rs, restIdx, List.length_cons, List.length_map, Finset.length_toList]
    omega
  have hlen : (rs.length : WithBot ℕ∞) = Module.supportDim L L := by
    rw [hlen_nat, Module.supportDim_self_eq_ringKrullDim, hdimL]
  have hreg : IsRegular L rs := hCM_L.isRegular_of_le_radical hrs hrad hlen
  exact ((isRegular_cons_iff (QuotSMulTop xᵢ L) xⱼ _).mp
    ((isRegular_cons_iff L xᵢ _).mp hreg).2).1

/-- **Goto–Suzuki–Watanabe (1976, Theorem 2.6, Grothendieck-group form).** Let `S ≤ (Fin p → ℕ)`
be a finitely generated simplicial submonoid spanned over `ℚ≥0` by `ℚ`-linearly independent
elements `e : Fin p → S`. If `AddMonoidAlgebra k S` is Cohen–Macaulay over a field `k`, then for
every `i ≠ j` and every `z : Algebra.GrothendieckAddGroup S` with `z + of (e i)` and
`z + of (e j)` in the image of `S`, already `z` lies in the image of `S`. -/
theorem mem_mrange_grothendieckOf_of_isCohenMacaulay {k : Type u} [Field k] {p : ℕ}
    (S : AddSubmonoid (Fin p → ℕ)) (hS : S.FG) (e : Fin p → S)
    (h_indep : LinearIndependent ℚ (fun i (j : Fin p) ↦ ((e i : Fin p → ℕ) j : ℚ)))
    (h_span : ∀ s : S, ∃ N : ℕ, 0 < N ∧ N • s ∈ AddSubmonoid.closure (Set.range e))
    (hCM : TauCeti.Ring.IsCohenMacaulay (AddMonoidAlgebra k S))
    {i j : Fin p} (hij : i ≠ j) (z : Algebra.GrothendieckAddGroup S)
    (hzi : z + Algebra.GrothendieckAddGroup.of (e i) ∈
      AddMonoidHom.mrange (Algebra.GrothendieckAddGroup.of (M := S)))
    (hzj : z + Algebra.GrothendieckAddGroup.of (e j) ∈
      AddMonoidHom.mrange (Algebra.GrothendieckAddGroup.of (M := S))) :
    z ∈ AddMonoidHom.mrange (Algebra.GrothendieckAddGroup.of (M := S)) := by
  classical
  let _ : Subsingleton (AddUnits S) := subsingleton_addUnits_submonoid_pi_nat S
  let _ : IsDomain (AddMonoidAlgebra k S) := isDomain_submonoid_pi_nat S
  obtain ⟨sᵢ, hsᵢ⟩ := hzi
  obtain ⟨sⱼ, hsⱼ⟩ := hzj
  have heq_S : e i + sⱼ = e j + sᵢ := by
    apply Algebra.GrothendieckAddGroup.of_injective (M := S)
    rw [map_add, map_add, hsᵢ, hsⱼ]
    abel
  let 𝔪 := pointedMaximalIdeal k S
  have hmax : 𝔪.IsMaximal := isMaximal_pointedMaximalIdeal k S
  have : 𝔪.IsPrime := hmax.isPrime
  let L := Localization.AtPrime 𝔪
  let φ := algebraMap (AddMonoidAlgebra k S) L
  have hreg := isSMulRegular_quot_of_simplicial_isCohenMacaulay S hS e h_indep h_span hCM hij
  let xᵢ := φ (single (e i) (1 : k))
  let xⱼ := φ (single (e j) (1 : k))
  have hmul : single (e i) (1 : k) * single sⱼ (1 : k) =
      single (e j) (1 : k) * single sᵢ (1 : k) := by
    rw [single_mul_single, single_mul_single, one_mul, heq_S]
  have hsmul_zero :
      xⱼ • (Submodule.Quotient.mk (φ (single sᵢ (1 : k))) : QuotSMulTop xᵢ L) = 0 := by
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨φ (single sⱼ (1 : k)), Submodule.mem_top, ?_⟩
    rw [smul_eq_mul, smul_eq_mul, ← map_mul, hmul, map_mul]
  have hmem_span : φ (single sᵢ (1 : k)) ∈ (xᵢ • (⊤ : Submodule L L)) := by
    have hq0 : (Submodule.Quotient.mk (φ (single sᵢ (1 : k))) : QuotSMulTop xᵢ L) = 0 :=
      hreg (hsmul_zero.trans (smul_zero xⱼ).symm)
    rw [Submodule.Quotient.mk_eq_zero] at hq0
    exact hq0
  rw [Submodule.mem_smul_pointwise_iff_exists] at hmem_span
  obtain ⟨w, _, hw⟩ := hmem_span
  obtain ⟨⟨f, u⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔪.primeCompl w
  have hu_notMem : u.val ∉ 𝔪 := u.property
  have hloc_eq : φ (u.val * single sᵢ (1 : k)) = φ (single (e i) (1 : k) * f) := by
    calc φ (u.val * single sᵢ (1 : k))
        = φ u.val * φ (single sᵢ (1 : k)) := map_mul _ _ _
      _ = φ u.val * (xᵢ * IsLocalization.mk' L f u) := by rw [← hw, smul_eq_mul]
      _ = xᵢ * (φ u.val * IsLocalization.mk' L f u) := by ring
      _ = xᵢ * φ f := by rw [IsLocalization.mul_mk'_eq_mk'_of_mul,
          IsLocalization.mk'_mul_cancel_left]
      _ = φ (single (e i) (1 : k) * f) := (map_mul _ _ _).symm
  have hring_eq : u.val * single sᵢ (1 : k) = single (e i) (1 : k) * f :=
    IsLocalization.injective L (𝔪.primeCompl_le_nonZeroDivisors) hloc_eq
  have hcoeff_lhs : (u.val * single sᵢ (1 : k)).coeff sᵢ = u.val.coeff 0 := by
    rw [coeff_mul_single_eq_coeff_mul (0 : S) (fun m _ ↦ by simp), mul_one]
  have hu0 : u.val.coeff 0 ≠ 0 := by
    intro h0
    exact hu_notMem (mem_pointedMaximalIdeal_iff.mpr h0)
  have hcoeff_rhs : (single (e i) (1 : k) * f).coeff sᵢ ≠ 0 := by
    rw [← hring_eq, hcoeff_lhs]
    exact hu0
  have hex_s : ∃ s : S, e i + s = sᵢ := by
    by_contra hnone
    push Not at hnone
    exact hcoeff_rhs (coeff_single_mul_of_forall_add_ne (1 : k) f hnone)
  obtain ⟨s, hs⟩ := hex_s
  refine ⟨s, ?_⟩
  have hsum : Algebra.GrothendieckAddGroup.of (e i) + Algebra.GrothendieckAddGroup.of s =
      z + Algebra.GrothendieckAddGroup.of (e i) := by
    rw [← map_add, hs, hsᵢ]
  rw [add_comm (Algebra.GrothendieckAddGroup.of (e i)) _] at hsum
  exact add_right_cancel hsum

private lemma grothendieck_mk_eq_sub {S : Type*} [AddCommMonoid S] (a b : (⊤ : AddSubmonoid S)) :
    AddLocalization.mk a.val b =
      Algebra.GrothendieckAddGroup.of a.val - Algebra.GrothendieckAddGroup.of b.val := by
  change AddLocalization.mk a.val b = AddLocalization.mk a.val 0 - AddLocalization.mk b.val 0
  rw [Algebra.GrothendieckAddGroup.mk_sub_mk]
  simp only [ZeroMemClass.coe_zero, add_zero, zero_add]

/-- **Goto–Suzuki–Watanabe (1976, Theorem 2.6, lattice form).** Let `S ≤ (Fin p → ℕ)` be a
finitely generated simplicial submonoid spanned over `ℚ≥0` by `ℚ`-linearly independent elements
`e : Fin p → S`. If `AddMonoidAlgebra k S` is Cohen–Macaulay over a field `k`, then for every
`i ≠ j` and every `z ∈ AddSubgroup.closure (castIntHom p '' (S : Set (Fin p → ℕ)))` with
`z + castIntHom p (e i).1 ∈ castIntHom p '' S` and `z + castIntHom p (e j).1 ∈ castIntHom p '' S`,
already `z ∈ castIntHom p '' S`. -/
theorem mem_of_mem_add_of_isCohenMacaulay {k : Type u} [Field k] {p : ℕ}
    (S : AddSubmonoid (Fin p → ℕ)) (hS : S.FG) (e : Fin p → S)
    (h_indep : LinearIndependent ℚ (fun i (j : Fin p) ↦ ((e i : Fin p → ℕ) j : ℚ)))
    (h_span : ∀ s : S, ∃ N : ℕ, 0 < N ∧ N • s ∈ AddSubmonoid.closure (Set.range e))
    (hCM : TauCeti.Ring.IsCohenMacaulay (AddMonoidAlgebra k S))
    {i j : Fin p} (hij : i ≠ j) (z : Fin p → ℤ)
    (hz : z ∈ AddSubgroup.closure (AffineAddMonoid.castIntHom p '' (S : Set (Fin p → ℕ))))
    (hzi : z + AffineAddMonoid.castIntHom p (e i).val ∈
      AffineAddMonoid.castIntHom p '' (S : Set (Fin p → ℕ)))
    (hzj : z + AffineAddMonoid.castIntHom p (e j).val ∈
      AffineAddMonoid.castIntHom p '' (S : Set (Fin p → ℕ))) :
    z ∈ AffineAddMonoid.castIntHom p '' (S : Set (Fin p → ℕ)) := by
  let ι : S →+ (Fin p → ℤ) := (AffineAddMonoid.castIntHom p).comp S.subtype
  have hι : Function.Injective ι :=
    (AffineAddMonoid.castIntHom_injective p).comp S.subtype_injective
  let L : Algebra.GrothendieckAddGroup S →+ (Fin p → ℤ) := Algebra.GrothendieckAddGroup.lift ι
  have hL_of (s : S) : L (Algebra.GrothendieckAddGroup.of s) = AffineAddMonoid.castIntHom p s.val :=
    DFunLike.congr_fun
      ((Algebra.GrothendieckAddGroup.lift (M := S) (G := Fin p → ℤ)).symm_apply_apply ι) s
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    cases x using AddLocalization.ind with | _ ab =>
    rcases ab with ⟨a, b⟩
    have hmk := grothendieck_mk_eq_sub ⟨a, trivial⟩ b
    have h0 : L (Algebra.GrothendieckAddGroup.of a) -
        L (Algebra.GrothendieckAddGroup.of b.val) = 0 := by
      simpa [hmk, map_sub] using hx
    have hab : ι a = ι b.val := by
      change AffineAddMonoid.castIntHom p a.val = AffineAddMonoid.castIntHom p b.val.val
      rw [← hL_of a, ← hL_of b.val]
      exact sub_eq_zero.mp h0
    have heq := hι hab
    rw [hmk, heq, sub_self]
  have hrange : L.range =
      AddSubgroup.closure (AffineAddMonoid.castIntHom p '' (S : Set (Fin p → ℕ))) := by
    refine le_antisymm ?_ ((AddSubgroup.closure_le L.range).mpr ?_)
    · rintro _ ⟨x, rfl⟩
      cases x using AddLocalization.ind with | _ ab =>
      rcases ab with ⟨a, b⟩
      rw [grothendieck_mk_eq_sub ⟨a, trivial⟩ b, map_sub, hL_of, hL_of]
      exact AddSubgroup.sub_mem _
        (AddSubgroup.subset_closure ⟨a.val, a.property, rfl⟩)
        (AddSubgroup.subset_closure ⟨b.val.val, b.val.property, rfl⟩)
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨Algebra.GrothendieckAddGroup.of ⟨s, hs⟩, hL_of ⟨s, hs⟩⟩
  obtain ⟨z₀, hz₀⟩ := hrange.symm.le hz
  obtain ⟨a, ha, hai⟩ := hzi
  obtain ⟨b, hb, hbj⟩ := hzj
  have hz₀i : z₀ + Algebra.GrothendieckAddGroup.of (e i) ∈
      AddMonoidHom.mrange (Algebra.GrothendieckAddGroup.of (M := S)) := by
    refine ⟨⟨a, ha⟩, hL_inj ?_⟩
    rw [hL_of, map_add, hL_of, hz₀, hai]
  have hz₀j : z₀ + Algebra.GrothendieckAddGroup.of (e j) ∈
      AddMonoidHom.mrange (Algebra.GrothendieckAddGroup.of (M := S)) := by
    refine ⟨⟨b, hb⟩, hL_inj ?_⟩
    rw [hL_of, map_add, hL_of, hz₀, hbj]
  obtain ⟨s, hs⟩ :=
    mem_mrange_grothendieckOf_of_isCohenMacaulay S hS e h_indep h_span hCM hij z₀ hz₀i hz₀j
  refine ⟨s.val, s.property, ?_⟩
  rw [← hz₀, ← hs, hL_of]

end AddMonoidAlgebra

/-! ### 4. Concrete Cohen–Macaulay witnesses and Macaulay's quartic sharpness example -/

namespace AffineAddMonoid

/-- The second Veronese submonoid `⟨(2, 0), (1, 1), (0, 2)⟩ ⊆ ℕ²`. -/
@[expose] def veroneseQuadricSubmonoid : AddSubmonoid (Fin 2 → ℕ) :=
  AddSubmonoid.closure {![2, 0], ![1, 1], ![0, 2]}

/-- Definitional expansion of `AffineAddMonoid.veroneseQuadricSubmonoid`. -/
theorem veroneseQuadricSubmonoid_def :
    veroneseQuadricSubmonoid = AddSubmonoid.closure {![2, 0], ![1, 1], ![0, 2]} :=
  rfl

/-- Macaulay's non-Cohen–Macaulay quartic curve submonoid `⟨(4, 0), (3, 1), (1, 3), (0, 4)⟩ ⊆ ℕ²`.
-/
@[expose] def quarticSubmonoid : AddSubmonoid (Fin 2 → ℕ) :=
  AddSubmonoid.closure {![4, 0], ![3, 1], ![1, 3], ![0, 4]}

/-- Definitional expansion of `AffineAddMonoid.quarticSubmonoid`. -/
theorem quarticSubmonoid_def :
    quarticSubmonoid = AddSubmonoid.closure {![4, 0], ![3, 1], ![1, 3], ![0, 4]} :=
  rfl

/-- `AffineAddMonoid.quarticSubmonoid` is finitely generated. -/
theorem quarticSubmonoid_fg : quarticSubmonoid.FG := by
  classical
  let S : Finset quarticSubmonoid :=
    {⟨![4, 0], AddSubmonoid.subset_closure (by simp)⟩,
     ⟨![3, 1], AddSubmonoid.subset_closure (by simp)⟩,
     ⟨![1, 3], AddSubmonoid.subset_closure (by simp)⟩,
     ⟨![0, 4], AddSubmonoid.subset_closure (by simp)⟩}
  refine AddMonoid.isAddFG_iff.mpr ⟨S, eq_top_iff.mpr fun x _ ↦ ?_⟩
  obtain ⟨v, hv⟩ := x
  induction hv using AddSubmonoid.closure_induction with
  | mem g hg =>
    rcases Set.mem_insert_iff.mp hg with rfl | hg
    · exact AddSubmonoid.subset_closure (by simp [S])
    · rcases Set.mem_insert_iff.mp hg with rfl | hg
      · exact AddSubmonoid.subset_closure (by simp [S])
      · rcases Set.mem_insert_iff.mp hg with rfl | hg
        · exact AddSubmonoid.subset_closure (by simp [S])
        · obtain rfl := Set.mem_singleton_iff.mp hg
          exact AddSubmonoid.subset_closure (by simp [S])
  | zero => exact AddSubmonoid.zero_mem _
  | add a b ha hb iha ihb =>
    exact AddSubmonoid.add_mem _ (iha trivial) (ihb trivial)

end AffineAddMonoid

namespace AddMonoidAlgebra

/-- The full monoid algebra `AddMonoidAlgebra k (⊤ : AddSubmonoid (Fin p → ℕ))` over any field
`k` is Cohen–Macaulay. -/
theorem isCohenMacaulay_top_fin (k : Type u) [Field k] (p : ℕ) :
    Nontrivial (AddMonoidAlgebra k (⊤ : AddSubmonoid (Fin p → ℕ))) ∧
      TauCeti.Ring.IsCohenMacaulay (AddMonoidAlgebra k (⊤ : AddSubmonoid (Fin p → ℕ))) := by
  let _ : IsDomain (AddMonoidAlgebra k (⊤ : AddSubmonoid (Fin p → ℕ))) :=
    isDomain_submonoid_pi_nat ⊤
  refine ⟨inferInstance, ?_⟩
  let eMon : (⊤ : AddSubmonoid (Fin p → ℕ)) ≃+ (Fin p →₀ ℕ) :=
    AddSubmonoid.topEquiv.trans Finsupp.addEquivFunOnFinite.symm
  let eRing : AddMonoidAlgebra k (⊤ : AddSubmonoid (Fin p → ℕ)) ≃+* MvPolynomial (Fin p) k :=
    mapDomainRingEquiv k eMon
  exact (RingEquiv.isCohenMacaulay_iff eRing).mpr
    (CommRing.isCohenMacaulay_mvPolynomial_of_field k p)

/-- Concrete two-dimensional Cohen–Macaulay witness
`AddMonoidAlgebra k (⊤ : AddSubmonoid (Fin 2 → ℕ))`. -/
theorem isCohenMacaulay_top_fin_two (k : Type u) [Field k] :
    Nontrivial (AddMonoidAlgebra k (⊤ : AddSubmonoid (Fin 2 → ℕ))) ∧
      TauCeti.Ring.IsCohenMacaulay (AddMonoidAlgebra k (⊤ : AddSubmonoid (Fin 2 → ℕ))) :=
  isCohenMacaulay_top_fin k 2

private lemma mem_veroneseQuadricSubmonoid_iff (x : Fin 2 → ℕ) :
    x ∈ AffineAddMonoid.veroneseQuadricSubmonoid ↔ (x 0 + x 1) % 2 = 0 := by
  constructor
  · intro hx
    induction hx using AddSubmonoid.closure_induction with
    | mem g hg =>
      rcases Set.mem_insert_iff.mp hg with rfl | hg
      · decide
      · rcases Set.mem_insert_iff.mp hg with rfl | hg
        · decide
        · obtain rfl := Set.mem_singleton_iff.mp hg
          decide
    | zero => simp
    | add a b _ _ ha hb =>
      simp only [Pi.add_apply]
      omega
  · intro hx
    have hpar : (x 0 % 2 = 0 ∧ x 1 % 2 = 0) ∨ (x 0 % 2 = 1 ∧ x 1 % 2 = 1) := by omega
    rcases hpar with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have hdecomp : x = (x 0 / 2) • ![2, 0] + (x 1 / 2) • ![0, 2] := by
        ext i; fin_cases i <;> simp <;> omega
      rw [hdecomp]
      exact AddSubmonoid.add_mem _
        (AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (by simp)) _)
        (AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (by simp)) _)
    · have hdecomp : x = (x 0 / 2) • ![2, 0] + (x 1 / 2) • ![0, 2] + ![1, 1] := by
        ext i; fin_cases i <;> simp <;> omega
      rw [hdecomp]
      exact AddSubmonoid.add_mem _
        (AddSubmonoid.add_mem _
          (AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (by simp)) _)
          (AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (by simp)) _))
        (AddSubmonoid.subset_closure (by simp))

/-- The second Veronese semigroup ring `k[x^2, xy, y^2]` is finite-free over
`MvPolynomial (Fin 2) k` and hence Cohen–Macaulay. -/
theorem isCohenMacaulay_veroneseQuadricSubmonoid (k : Type u) [Field k] :
    Nontrivial (AddMonoidAlgebra k AffineAddMonoid.veroneseQuadricSubmonoid) ∧
      TauCeti.Ring.IsCohenMacaulay
        (AddMonoidAlgebra k AffineAddMonoid.veroneseQuadricSubmonoid) := by
  classical
  let S := AffineAddMonoid.veroneseQuadricSubmonoid
  let _ : IsDomain (AddMonoidAlgebra k S) := isDomain_submonoid_pi_nat S
  refine ⟨inferInstance, ?_⟩
  let e : Fin 2 → S := ![⟨![2, 0], AddSubmonoid.subset_closure (by simp)⟩,
    ⟨![0, 2], AddSubmonoid.subset_closure (by simp)⟩]
  let g := simplicialAlgHom k e
  let _ := g.toRingHom.toAlgebra
  let δ : S := ⟨![1, 1], AddSubmonoid.subset_closure (by simp)⟩
  let v : Fin 2 → AddMonoidAlgebra k S := ![1, single δ (1 : k)]
  have hsmul (P : MvPolynomial (Fin 2) k) (f : AddMonoidAlgebra k S) : P • f = g P * f := rfl
  have hmon (d : Fin 2 →₀ ℕ) (r : k) : g (MvPolynomial.monomial d r) =
      single ⟨![2 * d 0, 2 * d 1], (mem_veroneseQuadricSubmonoid_iff _).mpr (by simp)⟩ r := by
    rw [simplicialAlgHom_monomial]
    congr 1
    ext i
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [e, Fin.sum_univ_two] <;> ring
  have hli : LinearIndependent (MvPolynomial (Fin 2) k) v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    ext d
    have hsum : g (c 0) + g (c 1) * single δ (1 : k) = 0 := by
      simpa [v, Fin.sum_univ_two, hsmul] using hc
    let tgt : S := ⟨![2 * d 0 + a.val, 2 * d 1 + a.val],
      (mem_veroneseQuadricSubmonoid_iff _).mpr (by dsimp; omega)⟩
    have hc0_sum : g (c 0) =
        ∑ d' ∈ (c 0).support, g (MvPolynomial.monomial d' ((c 0).coeff d')) := by
      rw [← map_sum, ← (c 0).as_sum]
    have hc1_sum : g (c 1) =
        ∑ d' ∈ (c 1).support, g (MvPolynomial.monomial d' ((c 1).coeff d')) := by
      rw [← map_sum, ← (c 1).as_sum]
    have h0 : (g (c 0)).coeff tgt = if a = 0 then (c 0).coeff d else 0 := by
      rw [hc0_sum, coeff_sum, FunLike.coe_sum, Finset.sum_apply]
      have hterm (d' : Fin 2 →₀ ℕ) :
          (g (MvPolynomial.monomial d' ((c 0).coeff d'))).coeff tgt =
            if d' = d ∧ a = 0 then (c 0).coeff d' else 0 := by
        rw [hmon, coeff_single, Finsupp.single_apply]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso
          have hx0 := congr_fun (congr_arg Subtype.val h1) 0
          have hx1 := congr_fun (congr_arg Subtype.val h1) 1
          dsimp only [tgt] at hx0 hx1
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one] at hx0 hx1
          rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
          · apply h2
            refine ⟨?_, rfl⟩
            ext i
            rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp at hx0 hx1 ⊢ <;> omega
          · simp at hx0
            omega
        · exfalso
          apply h1
          dsimp only [tgt]
          rw [h2.1, h2.2]
          ext i
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp
        · rfl
      simp_rw [hterm]
      rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
      · simp only [and_true, ↓reduceIte]
        rw [Finset.sum_ite_eq']
        split_ifs with hd
        · rfl
        · exact (not_not.mp (MvPolynomial.mem_support_iff.not.mp hd)).symm
      · simp
    have h1 :
        (g (c 1) * single δ (1 : k)).coeff tgt = if a = 1 then (c 1).coeff d else 0 := by
      rw [hc1_sum, Finset.sum_mul, coeff_sum, FunLike.coe_sum, Finset.sum_apply]
      have hterm (d' : Fin 2 →₀ ℕ) :
          (g (MvPolynomial.monomial d' ((c 1).coeff d')) * single δ (1 : k)).coeff tgt =
            if d' = d ∧ a = 1 then (c 1).coeff d' else 0 := by
        rw [hmon, single_mul_single, mul_one, coeff_single, Finsupp.single_apply]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso
          have hx0 := congr_fun (congr_arg Subtype.val h1) 0
          have hx1 := congr_fun (congr_arg Subtype.val h1) 1
          dsimp only [tgt, δ] at hx0 hx1
          simp only [AddSubmonoid.coe_add, Pi.add_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one] at hx0 hx1
          rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
          · simp at hx0
            omega
          · apply h2
            refine ⟨?_, rfl⟩
            ext i
            rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp at hx0 hx1 ⊢ <;> omega
        · exfalso
          apply h1
          dsimp only [tgt, δ]
          rw [h2.1, h2.2]
          ext i
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp
        · rfl
      simp_rw [hterm]
      rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
      · simp
      · simp only [and_true, ↓reduceIte]
        rw [Finset.sum_ite_eq']
        split_ifs with hd
        · rfl
        · exact (not_not.mp (MvPolynomial.mem_support_iff.not.mp hd)).symm
    have hc_tgt := congr_arg (fun f : AddMonoidAlgebra k S ↦ f.coeff tgt) hsum
    rw [coeff_add, add_apply, AddMonoidAlgebra.coeff_zero, zero_apply,
      h0, h1] at hc_tgt
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;> simpa using hc_tgt
  have hsp : ⊤ ≤ Submodule.span (MvPolynomial (Fin 2) k) (Set.range v) := by
    have hall : ∀ y : AddMonoidAlgebra k S,
        y ∈ Submodule.span (MvPolynomial (Fin 2) k) (Set.range v) := by
      intro y
      induction y using induction_linear with
      | zero => exact Submodule.zero_mem _
      | add y z hy hz => exact Submodule.add_mem _ hy hz
      | single s r =>
        have hs := (mem_veroneseQuadricSubmonoid_iff s.val).mp s.property
        have hpar :
            (s.val 0 % 2 = 0 ∧ s.val 1 % 2 = 0) ∨ (s.val 0 % 2 = 1 ∧ s.val 1 % 2 = 1) := by omega
        let d : Fin 2 →₀ ℕ := Finsupp.onFinset Finset.univ ![s.val 0 / 2, s.val 1 / 2]
          (fun _ _ ↦ Finset.mem_univ _)
        have hd0 : d 0 = s.val 0 / 2 := rfl
        have hd1 : d 1 = s.val 1 / 2 := rfl
        rcases hpar with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · have heq : s = ⟨![2 * d 0, 2 * d 1],
              (mem_veroneseQuadricSubmonoid_iff _).mpr (by simp)⟩ := by
            ext i
            rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
              simp [hd0, hd1] <;> omega
          have hsingle : single s r = MvPolynomial.monomial d r • v 0 := by
            rw [hsmul, hmon]
            simp [v, heq]
          rw [hsingle]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
        · have heq : s = ⟨![2 * d 0, 2 * d 1],
              (mem_veroneseQuadricSubmonoid_iff _).mpr (by simp)⟩ + δ := by
            ext i
            rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
              simp [hd0, hd1, δ] <;> omega
          have hsingle : single s r = MvPolynomial.monomial d r • v 1 := by
            rw [hsmul, hmon, heq]
            simp [v, AddMonoidAlgebra.single_mul_single]
          rw [hsingle]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
    exact fun y _ ↦ hall y
  let b : Module.Basis (Fin 2) (MvPolynomial (Fin 2) k) (AddMonoidAlgebra k S) :=
    Module.Basis.mk hli hsp
  have hfin : Module.Finite (MvPolynomial (Fin 2) k) (AddMonoidAlgebra k S) :=
    Module.Finite.of_basis b
  have hfree : Module.Free (MvPolynomial (Fin 2) k) (AddMonoidAlgebra k S) :=
    Module.Free.of_basis b
  exact isCohenMacaulay_of_moduleFinite_free e hfin hfree

private lemma quarticSubmonoid_dichotomy {x : Fin 2 → ℕ}
    (hx : x ∈ AffineAddMonoid.quarticSubmonoid) :
    x = 0 ∨ x = ![4, 0] ∨ x = ![3, 1] ∨ x = ![1, 3] ∨ x = ![0, 4] ∨ 8 ≤ x 0 + x 1 := by
  induction hx using AddSubmonoid.closure_induction with
  | mem g hg =>
    rcases Set.mem_insert_iff.mp hg with rfl | hg
    · right; left; rfl
    · rcases Set.mem_insert_iff.mp hg with rfl | hg
      · right; right; left; rfl
      · rcases Set.mem_insert_iff.mp hg with rfl | hg
        · right; right; right; left; rfl
        · obtain rfl := Set.mem_singleton_iff.mp hg
          right; right; right; right; left; rfl
  | zero => left; rfl
  | add a b _ _ ha hb =>
    have hsum_ge {y : Fin 2 → ℕ}
        (hy : y = 0 ∨ y = ![4, 0] ∨ y = ![3, 1] ∨ y = ![1, 3] ∨ y = ![0, 4] ∨ 8 ≤ y 0 + y 1)
        (hy0 : y ≠ 0) : 4 ≤ y 0 + y 1 := by
      rcases hy with rfl | rfl | rfl | rfl | rfl | h8
      · exact absurd rfl hy0
      · decide
      · decide
      · decide
      · decide
      · omega
    by_cases ha0 : a = 0
    · simpa [ha0] using hb
    · by_cases hb0 : b = 0
      · simpa [hb0] using ha
      · have h4a := hsum_ge ha ha0
        have h4b := hsum_ge hb hb0
        right; right; right; right; right
        simp only [Pi.add_apply]
        omega

/-- Macaulay's quartic curve semigroup ring `AddMonoidAlgebra k quarticSubmonoid` is nontrivial
and not Cohen–Macaulay over any field `k`. -/
theorem not_isCohenMacaulay_quarticSubmonoid (k : Type u) [Field k] :
    Nontrivial (AddMonoidAlgebra k AffineAddMonoid.quarticSubmonoid) ∧
      ¬ TauCeti.Ring.IsCohenMacaulay (AddMonoidAlgebra k AffineAddMonoid.quarticSubmonoid) := by
  let S := AffineAddMonoid.quarticSubmonoid
  let _ : IsDomain (AddMonoidAlgebra k S) := isDomain_submonoid_pi_nat S
  refine ⟨inferInstance, fun hCM ↦ ?_⟩
  let e : Fin 2 → S :=
    ![⟨![4, 0], AddSubmonoid.subset_closure (by simp)⟩,
      ⟨![0, 4], AddSubmonoid.subset_closure (by simp)⟩]
  have h_indep : LinearIndependent ℚ (fun i (j : Fin 2) ↦ ((e i : Fin 2 → ℕ) j : ℚ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congr_fun hc 0
    have h1 := congr_fun hc 1
    norm_num [e, Fin.sum_univ_two] at h0 h1
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> linarith
  have h_span : ∀ s : S, ∃ N : ℕ, 0 < N ∧ N • s ∈ AddSubmonoid.closure (Set.range e) := by
    intro s
    refine ⟨4, by decide, ?_⟩
    have h4 : ∀ x ∈ S, ∃ m₀ m₁ : ℕ, 4 • x = m₀ • (e 0).val + m₁ • (e 1).val := by
      intro x hx
      induction hx using AddSubmonoid.closure_induction with
      | mem g hg =>
        rcases Set.mem_insert_iff.mp hg with rfl | hg
        · exact ⟨4, 0, by ext i; fin_cases i <;> decide⟩
        · rcases Set.mem_insert_iff.mp hg with rfl | hg
          · exact ⟨3, 1, by ext i; fin_cases i <;> decide⟩
          · rcases Set.mem_insert_iff.mp hg with rfl | hg
            · exact ⟨1, 3, by ext i; fin_cases i <;> decide⟩
            · obtain rfl := Set.mem_singleton_iff.mp hg
              exact ⟨0, 4, by ext i; fin_cases i <;> decide⟩
      | zero => exact ⟨0, 0, by simp⟩
      | add a b _ _ ha hb =>
        obtain ⟨a₀, a₁, ha'⟩ := ha
        obtain ⟨b₀, b₁, hb'⟩ := hb
        refine ⟨a₀ + b₀, a₁ + b₁, ?_⟩
        rw [smul_add, ha', hb', add_smul, add_smul]
        abel
    obtain ⟨m₀, m₁, hm⟩ := h4 s.val s.property
    have hs_eq : 4 • s = m₀ • e 0 + m₁ • e 1 := Subtype.ext hm
    rw [hs_eq]
    exact AddSubmonoid.add_mem _
      (AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (s := Set.range e) ⟨0, rfl⟩) _)
      (AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (s := Set.range e) ⟨1, rfl⟩) _)
  let z : Fin 2 → ℤ := ![2, 2]
  have h22 : z ∈ AffineAddMonoid.castIntHom 2 '' (S : Set (Fin 2 → ℕ)) := by
    refine mem_of_mem_add_of_isCohenMacaulay S AffineAddMonoid.quarticSubmonoid_fg e
      h_indep h_span hCM (i := 0) (j := 1) (by decide) z ?_ ?_ ?_
    · have hz_eq : z = AffineAddMonoid.castIntHom 2 ![3, 1] +
          AffineAddMonoid.castIntHom 2 ![3, 1] - AffineAddMonoid.castIntHom 2 ![4, 0] := by
        ext i; fin_cases i <;> decide
      rw [hz_eq]
      exact AddSubgroup.sub_mem _
        (AddSubgroup.add_mem _
          (AddSubgroup.subset_closure ⟨![3, 1], AddSubmonoid.subset_closure (by simp), rfl⟩)
          (AddSubgroup.subset_closure ⟨![3, 1], AddSubmonoid.subset_closure (by simp), rfl⟩))
        (AddSubgroup.subset_closure ⟨![4, 0], AddSubmonoid.subset_closure (by simp), rfl⟩)
    · refine ⟨![3, 1] + ![3, 1],
        AddSubmonoid.add_mem _ (AddSubmonoid.subset_closure (by simp))
          (AddSubmonoid.subset_closure (by simp)), ?_⟩
      ext i; fin_cases i <;> simp [z, e]
    · refine ⟨![1, 3] + ![1, 3],
        AddSubmonoid.add_mem _ (AddSubmonoid.subset_closure (by simp))
          (AddSubmonoid.subset_closure (by simp)), ?_⟩
      ext i; fin_cases i <;> simp [z, e]
  obtain ⟨x, hxS, hx_eq⟩ := h22
  have hx0 : x 0 = 2 := by
    have hi : (x 0 : ℤ) = 2 := by simpa [z] using congr_fun hx_eq 0
    omega
  have hx1 : x 1 = 2 := by
    have hi : (x 1 : ℤ) = 2 := by simpa [z] using congr_fun hx_eq 1
    omega
  have hx22 : x = ![2, 2] := by
    ext i; fin_cases i <;> simp [hx0, hx1]
  have hdic := quarticSubmonoid_dichotomy hxS
  rw [hx22] at hdic
  rcases hdic with h | h | h | h | h | h
  · exact absurd (congr_fun h 0) (by decide)
  · exact absurd (congr_fun h 0) (by decide)
  · exact absurd (congr_fun h 0) (by decide)
  · exact absurd (congr_fun h 0) (by decide)
  · exact absurd (congr_fun h 0) (by decide)
  · simp at h

end AddMonoidAlgebra
