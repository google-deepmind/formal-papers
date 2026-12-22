module

public import PaperLib.RingTheory.HochschildCohomology.Cohomology
public import Mathlib.RingTheory.Derivation.Basic
public import TauCeti.RingTheory.Derivation.Bimodule

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Low-Degree Hochschild Cohomology and Ground-Ring Cohomology

This module identifies degree-zero Hochschild cohomology `HH⁰(Λ)` with the center of `Λ`,
degree-one cocycles and cohomology `HH¹(Λ)` with bimodule and outer derivations (and `Derivation
R Λ Λ` when `Λ` is commutative), and proves that `HH^*(R) ≃ₐ[R] R` for any commutative ground
ring `R`.

## Main definitions

* `RingTheory.HochschildCohomology.centerEquivKerZero`,
  `RingTheory.HochschildCohomology.centerEquivDegZero`,
  `RingTheory.HochschildCohomology.centerEquivGradingZero`,
  `RingTheory.HochschildCohomology.centerAlgEquivGradeZero`: degree-zero center identifications.
* `RingTheory.HochschildCohomology.kerOneEquivBimoduleDerivation`,
  `RingTheory.HochschildCohomology.commEquivDegZero`,
  `RingTheory.HochschildCohomology.derivationEquivDegOne`: degree-one derivation and commutative
  identifications.
* `RingTheory.hochschildCohomologyDegSelfZero`, `RingTheory.hochschildCohomologySelfAlgEquiv`:
  cohomology of the ground ring `R`.

## Main results

* `RingTheory.hochschildCoboundaryDeg_ofSubsingleton_bimoduleDerivation`,
  `RingTheory.HochschildCohomology.mem_coboundariesDeg_one_iff`: cocycle and coboundary
  characterizations in degree `1`.
* `RingTheory.hochschildCoboundaryDeg_zero_eq_zero`,
  `RingTheory.hochschildCoboundariesDeg_one_eq_bot`: vanishing in degrees `0` and `1` for
  commutative algebras.
* `RingTheory.subsingleton_hochschildCohomologyDeg_self_succ`: vanishing of positive-degree
  Hochschild cohomology of the ground ring `R`.

## References

* Kai Wang, Guodong Zhou, *A Symmetric Counterexample to the Snashall--Solberg Conjecture*,
  arXiv:2608.17706 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace RingTheory

open DirectSum

section BimoduleDerivationCocycle

variable {R Λ : Type*} [CommRing R] [Ring Λ] [Algebra R Λ]

/-- Every `TauCeti.BimoduleDerivation R Λ Λ` defines a degree-one Hochschild cocycle. -/
theorem hochschildCoboundaryDeg_ofSubsingleton_bimoduleDerivation
    (D : TauCeti.BimoduleDerivation R Λ Λ) :
    hochschildCoboundaryDeg R Λ 1 (HochschildCochain.ofSubsingleton R Λ (D : Λ →ₗ[R] Λ)) = 0 :=
  (hochschildCoboundaryDeg_ofSubsingleton_eq_zero_iff _).2 fun x y ↦ by
    simpa only [TauCeti.BimoduleDerivation.coe_toLinearMap, smul_eq_mul, op_smul_eq_mul] using
      D.leibniz x y


end BimoduleDerivationCocycle

section LowDegree

namespace HochschildCohomology

variable {R Λ : Type*} [CommRing R] [Ring Λ] [Algebra R Λ]

/-! ### Degree-0 center and degree-1 derivations -/

variable (R Λ)

/-- Degree-zero Hochschild cocycles are canonically isomorphic to the center of `Λ`. -/
def centerEquivKerZero :
    Subalgebra.center R Λ ≃ₗ[R] LinearMap.ker (hochschildCoboundaryDeg R Λ 0) where
  toFun x := ⟨HochschildCochain.constOfIsEmpty R Λ x.val,
    (hochschildCoboundaryDeg_constOfIsEmpty_eq_zero_iff x.val).mpr x.property⟩
  invFun f := ⟨(HochschildCochain.constOfIsEmpty R Λ).symm f.val,
    (hochschildCoboundaryDeg_constOfIsEmpty_eq_zero_iff _).mp <| by
      rw [(HochschildCochain.constOfIsEmpty R Λ).apply_symm_apply f.val]
      exact f.property⟩
  left_inv x := Subtype.ext (by simp)
  right_inv f := Subtype.ext ((HochschildCochain.constOfIsEmpty R Λ).apply_symm_apply f.val)
  map_add' _ _ := Subtype.ext (by simp)
  map_smul' _ _ := Subtype.ext (by simp)

@[simp]
theorem centerEquivKerZero_coe (x : Subalgebra.center R Λ) :
    ((centerEquivKerZero R Λ x : LinearMap.ker (hochschildCoboundaryDeg R Λ 0)) :
      HochschildCochain R Λ 0) = HochschildCochain.constOfIsEmpty R Λ x.val := by
  rfl

@[simp]
theorem centerEquivKerZero_symm_coe (f : LinearMap.ker (hochschildCoboundaryDeg R Λ 0)) :
    (((centerEquivKerZero R Λ).symm f : Subalgebra.center R Λ) : Λ) =
      (f : HochschildCochain R Λ 0) 0 :=
  HochschildCochain.constOfIsEmpty_symm_apply R Λ f.val

/-- `HH^0(Λ)` is `R`-linearly isomorphic to the center `Subalgebra.center R Λ`. -/
def centerEquivDegZero : Subalgebra.center R Λ ≃ₗ[R] HochschildCohomologyDeg R Λ 0 :=
  (centerEquivKerZero R Λ).trans (Submodule.quotEquivOfEqBot _ (by simp)).symm

@[simp]
theorem centerEquivDegZero_apply (x : Subalgebra.center R Λ) :
    centerEquivDegZero R Λ x = Submodule.Quotient.mk (centerEquivKerZero R Λ x) := by
  rfl

/-- The degree-zero graded piece of `HochschildCohomology R Λ` is `R`-linearly isomorphic to
`Subalgebra.center R Λ`. -/
noncomputable def centerEquivGradingZero :
    Subalgebra.center R Λ ≃ₗ[R] hochschildCohomologyGrading R Λ 0 :=
  (centerEquivDegZero R Λ).trans (gradingEquivDeg R Λ 0).symm

@[simp]
theorem centerEquivGradingZero_val (x : Subalgebra.center R Λ) :
    (centerEquivGradingZero R Λ x : HochschildCohomology R Λ) =
      mkDeg 0 (HochschildCochain.constOfIsEmpty R Λ x.val)
        ((hochschildCoboundaryDeg_constOfIsEmpty_eq_zero_iff x.val).mpr x.property) := by
  rw [centerEquivGradingZero, LinearEquiv.trans_apply, centerEquivDegZero_apply]
  exact congrArg Subtype.val (gradingEquivDeg_symm_mk 0 _ _)

/-- The degree-zero subalgebra of `HochschildCohomology R Λ` is isomorphic as an `R`-algebra to
the center `Subalgebra.center R Λ`. -/
noncomputable def centerAlgEquivGradeZero :
    Subalgebra.center R Λ ≃ₐ[R]
      SetLike.GradeZero.subalgebra (hochschildCohomologyGrading R Λ) where
  toFun x := ⟨(centerEquivGradingZero R Λ x).val, (centerEquivGradingZero R Λ x).property⟩
  invFun y := (centerEquivGradingZero R Λ).symm ⟨y.val, y.property⟩
  left_inv x := (centerEquivGradingZero R Λ).left_inv x
  right_inv y := Subtype.ext <| congrArg Subtype.val <|
    (centerEquivGradingZero R Λ).right_inv ⟨y.val, y.property⟩
  map_mul' x y := by
    apply Subtype.ext
    change (centerEquivGradingZero R Λ (x * y) : HochschildCohomology R Λ) =
      (centerEquivGradingZero R Λ x : HochschildCohomology R Λ) *
        (centerEquivGradingZero R Λ y : HochschildCohomology R Λ)
    rw [centerEquivGradingZero_val, centerEquivGradingZero_val, centerEquivGradingZero_val,
      ← mkDeg_cupProduct]
    congr 1
    apply HochschildCochain.ext_apply; intro a
    rw [HochschildCochain.cupProduct_apply]
    simp
  map_add' x y := Subtype.ext (congrArg Subtype.val ((centerEquivGradingZero R Λ).map_add x y))
  map_smul' r x := Subtype.ext (congrArg Subtype.val ((centerEquivGradingZero R Λ).map_smul r x))

@[simp]
theorem centerAlgEquivGradeZero_coe (x : Subalgebra.center R Λ) :
    ((centerAlgEquivGradeZero R Λ x :
        SetLike.GradeZero.subalgebra (hochschildCohomologyGrading R Λ)) :
      HochschildCohomology R Λ) =
      mkDeg 0 (HochschildCochain.constOfIsEmpty R Λ x.val)
        ((hochschildCoboundaryDeg_constOfIsEmpty_eq_zero_iff x.val).mpr x.property) := by
  exact centerEquivGradingZero_val R Λ x

/-- Bijection between degree-one Hochschild cocycles and `TauCeti.BimoduleDerivation R Λ Λ`. -/
def kerOneEquivBimoduleDerivation :
    LinearMap.ker (hochschildCoboundaryDeg R Λ 1) ≃ TauCeti.BimoduleDerivation R Λ Λ where
  toFun f :=
    let φ := (HochschildCochain.ofSubsingleton R Λ).symm f.val
    have hleib : ∀ x y : Λ, φ (x * y) = x * φ y + φ x * y :=
      (hochschildCoboundaryDeg_ofSubsingleton_eq_zero_iff φ).mp <| by
        have hf : hochschildCoboundaryDeg R Λ 1 f.val = 0 := f.property
        rwa [(HochschildCochain.ofSubsingleton R Λ).apply_symm_apply f.val]
    have h1 : φ 1 = φ 1 + φ 1 := by simpa using hleib 1 1
    { toLinearMap := φ
      map_one_eq_zero' := left_eq_add.mp h1
      leibniz' := fun x y ↦ by simpa only [smul_eq_mul, op_smul_eq_mul] using hleib x y }
  invFun D := ⟨HochschildCochain.ofSubsingleton R Λ (D : Λ →ₗ[R] Λ),
    hochschildCoboundaryDeg_ofSubsingleton_bimoduleDerivation D⟩
  left_inv f := Subtype.ext (by simp)
  right_inv D := by ext x; simp

@[simp]
theorem kerOneEquivBimoduleDerivation_apply
    (f : LinearMap.ker (hochschildCoboundaryDeg R Λ 1)) (x : Λ) :
    kerOneEquivBimoduleDerivation R Λ f x = (f : HochschildCochain R Λ 1) (fun _ ↦ x) :=
  HochschildCochain.ofSubsingleton_symm_apply R Λ f.val x

@[simp]
theorem kerOneEquivBimoduleDerivation_symm_coe (D : TauCeti.BimoduleDerivation R Λ Λ) :
    (((kerOneEquivBimoduleDerivation R Λ).symm D :
        LinearMap.ker (hochschildCoboundaryDeg R Λ 1)) : HochschildCochain R Λ 1) =
      HochschildCochain.ofSubsingleton R Λ (D : Λ →ₗ[R] Λ) := by
  rfl

variable {R Λ}

/-- A degree-one cochain is a coboundary iff it is an inner derivation `a ↦ x * a - a * x`. -/
theorem mem_coboundariesDeg_one_iff (f : HochschildCochain R Λ 1) :
    f ∈ hochschildCoboundariesDeg R Λ 1 ↔
      ∃ x : Λ, ∀ a : Λ, f (fun _ ↦ a) = x * a - a * x := by
  rw [mem_hochschildCoboundariesDeg_succ]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨(HochschildCochain.constOfIsEmpty R Λ).symm g, fun a ↦ ?_⟩,
    fun ⟨x, hx⟩ ↦ ⟨HochschildCochain.constOfIsEmpty R Λ x, ?_⟩⟩
  · have hg0 := (HochschildCochain.constOfIsEmpty R Λ).apply_symm_apply g
    have ha := DFunLike.congr_fun hg (fun _ ↦ a)
    rw [← hg0, hochschildCoboundaryDeg_constOfIsEmpty] at ha
    exact ha.symm
  · apply HochschildCochain.ext_apply; intro a
    rw [hochschildCoboundaryDeg_constOfIsEmpty]
    have ha : a = fun _ ↦ a 0 := funext fun i ↦ congrArg a (Fin.eq_zero i)
    rw [ha, hx (a 0)]

end HochschildCohomology

end LowDegree

section Commutative

variable {R Λ : Type*} [CommRing R] [CommRing Λ] [Algebra R Λ]

/-- For a commutative `R`-algebra `Λ`, the degree-zero coboundary vanishes identically. -/
theorem hochschildCoboundaryDeg_zero_eq_zero : hochschildCoboundaryDeg R Λ 0 = 0 := by
  apply LinearMap.ext; intro f
  apply HochschildCochain.ext_apply; intro a
  have hf := (HochschildCochain.constOfIsEmpty R Λ).apply_symm_apply f
  rw [← hf, hochschildCoboundaryDeg_constOfIsEmpty, mul_comm, sub_self,
    LinearMap.zero_apply, HochschildCochain.zero_apply]

/-- For a commutative `R`-algebra `Λ`, there are no nonzero degree-one coboundaries. -/
theorem hochschildCoboundariesDeg_one_eq_bot : hochschildCoboundariesDeg R Λ 1 = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  obtain ⟨g, rfl⟩ := (mem_hochschildCoboundariesDeg_succ).mp hf
  rw [hochschildCoboundaryDeg_zero_eq_zero, LinearMap.zero_apply, Submodule.mem_bot]

variable (R Λ)

/-- For a commutative `R`-algebra `Λ`, `HH^0(Λ)` is `R`-linearly isomorphic to `Λ`. -/
def HochschildCohomology.commEquivDegZero : Λ ≃ₗ[R] HochschildCohomologyDeg R Λ 0 :=
  ((Subalgebra.topEquiv.symm.trans
      (Subalgebra.equivOfEq _ _ (Subalgebra.center_eq_top (R := R) (A := Λ)).symm)).toLinearEquiv
    ).trans (HochschildCohomology.centerEquivDegZero R Λ)

/-- For a commutative `R`-algebra `Λ`, `HH^1(Λ)` is `R`-linearly isomorphic to
`Derivation R Λ Λ`. -/
def HochschildCohomology.derivationEquivDegOne :
    Derivation R Λ Λ ≃ₗ[R] HochschildCohomologyDeg R Λ 1 :=
  let toKer : Derivation R Λ Λ ≃ₗ[R] LinearMap.ker (hochschildCoboundaryDeg R Λ 1) :=
    { toFun := fun D ↦ ⟨HochschildCochain.ofSubsingleton R Λ (D : Λ →ₗ[R] Λ),
        (hochschildCoboundaryDeg_ofSubsingleton_eq_zero_iff (D : Λ →ₗ[R] Λ)).mpr fun x y ↦ by
          simp [smul_eq_mul, mul_comm]⟩
      invFun := fun f ↦
        let φ := (HochschildCochain.ofSubsingleton R Λ).symm f.val
        have hleib : ∀ x y : Λ, φ (x * y) = x * φ y + φ x * y :=
          (hochschildCoboundaryDeg_ofSubsingleton_eq_zero_iff φ).mp <| by
            have hf : hochschildCoboundaryDeg R Λ 1 f.val = 0 := f.property
            rwa [(HochschildCochain.ofSubsingleton R Λ).apply_symm_apply f.val]
        have h1 : φ 1 = φ 1 + φ 1 := by simpa using hleib 1 1
        { toLinearMap := φ
          map_one_eq_zero' := left_eq_add.mp h1
          leibniz' := fun x y ↦ by simpa [smul_eq_mul, mul_comm] using hleib x y }
      left_inv := fun D ↦ by ext x; simp
      right_inv := fun f ↦ Subtype.ext (by simp)
      map_add' := fun _ _ ↦ Subtype.ext (by simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
  toKer.trans (Submodule.quotEquivOfEqBot _ (by
    rw [hochschildCoboundariesDeg_one_eq_bot, Submodule.comap_bot, Submodule.ker_subtype])).symm

end Commutative

section GroundRingCheck

private theorem alternating_sum_neg_one_pow (n : ℕ) :
    (-1 : ℤ) ^ (n + 1) + (∑ j : Fin n, (-1 : ℤ) ^ (n - (j : ℕ))) + 1 =
      if Even n then 0 else 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last, Nat.add_sub_self_left, pow_one]
    have hsum :
        (∑ j : Fin n, (-1 : ℤ) ^ (n + 1 - (j.castSucc : ℕ))) =
          -∑ j : Fin n, (-1 : ℤ) ^ (n - (j : ℕ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fin.val_castSucc, Nat.sub_add_comm j.isLt.le, pow_succ, mul_neg_one]
    rw [hsum, pow_succ (-1 : ℤ) (n + 1), mul_neg_one]
    split_ifs at ih with hn <;> simp_all [Nat.even_add_one]; omega

private theorem hochschildCoboundaryDeg_self_apply_one (R : Type*) [CommRing R] (n : ℕ)
    (f : HochschildCochain R R n) :
    hochschildCoboundaryDeg R R n f (fun _ ↦ 1) =
      (if Even n then (0 : ℤ) else 1) • f (fun _ ↦ 1) := by
  let ones : Fin (n + 1) → R := fun _ ↦ 1
  rw [hochschildCoboundaryDeg_apply]
  have htail : Fin.tail ones = fun _ : Fin n ↦ (1 : R) := funext fun _ ↦ rfl
  have hinit : Fin.init ones = fun _ : Fin n ↦ (1 : R) := funext fun _ ↦ rfl
  have h1 : ones 0 * f (Fin.tail ones) = f (fun _ ↦ 1) := by rw [htail]; simp [ones]
  have h2 : ∀ j : Fin n, f (Fin.contractNth j.castSucc (· * ·) ones) = f (fun _ ↦ 1) :=
    fun j ↦ congrArg f (funext fun k ↦ by
      rcases lt_trichotomy (k : ℕ) j with h | h | h
      · rw [Fin.contractNth_apply_of_lt j.castSucc (· * ·) ones k (by simpa using h)]
      · rw [Fin.contractNth_apply_of_eq j.castSucc (· * ·) ones k (by simpa using h)]; simp [ones]
      · rw [Fin.contractNth_apply_of_gt j.castSucc (· * ·) ones k (by simpa using h)])
  have h3 : f (Fin.init ones) * ones (Fin.last n) = f (fun _ ↦ 1) := by rw [hinit]; simp [ones]
  change (-1 : ℤ) ^ (n + 1) • (ones 0 * f (Fin.tail ones)) +
      (∑ j : Fin n, (-1 : ℤ) ^ (n - (j : ℕ)) •
        f (Fin.contractNth j.castSucc (· * ·) ones)) +
      f (Fin.init ones) * ones (Fin.last n) = _
  simp only [h1, h2, h3, ← Finset.sum_smul]
  nth_rw 3 [← one_smul ℤ (f fun _ ↦ 1)]
  rw [← add_smul, ← add_smul, alternating_sum_neg_one_pow]

/-- Over the ground ring `R` itself, every even-degree Hochschild coboundary vanishes. -/
theorem hochschildCoboundaryDeg_self_even (R : Type*) [CommRing R] (k : ℕ) :
    hochschildCoboundaryDeg R R (2 * k) = 0 := by
  apply LinearMap.ext; intro f
  apply HochschildCochain.toMultilinearMap_injective
  apply MultilinearMap.ext_ring
  simpa [Even.mul_right] using hochschildCoboundaryDeg_self_apply_one R (2 * k) f

private theorem hochschildCoboundaryDeg_self_odd_apply_eq (R : Type*) [CommRing R] {n : ℕ}
    (hn : Odd n) (f : HochschildCochain R R n) :
    hochschildCoboundaryDeg R R n f (fun _ ↦ 1) = f (fun _ ↦ 1) := by
  have hnot : ¬Even n := Nat.not_even_iff_odd.mpr hn
  simpa [hnot] using hochschildCoboundaryDeg_self_apply_one R n f

/-- Over the ground ring `R` itself, the odd-degree Hochschild coboundary preserves the value on
`(1, …, 1)`. -/
theorem hochschildCoboundaryDeg_self_odd_apply (R : Type*) [CommRing R] (k : ℕ)
    (f : HochschildCochain R R (2 * k + 1)) :
    hochschildCoboundaryDeg R R (2 * k + 1) f (fun _ ↦ 1) = f (fun _ ↦ 1) :=
  hochschildCoboundaryDeg_self_odd_apply_eq R ⟨k, rfl⟩ f

/-- For the ground ring `R`, `HH^0(R) ≃ₗ[R] R`. -/
def hochschildCohomologyDegSelfZero (R : Type*) [CommRing R] :
    R ≃ₗ[R] HochschildCohomologyDeg R R 0 :=
  HochschildCohomology.commEquivDegZero R R

/-- For the ground ring `R`, all positive-degree Hochschild cohomology modules vanish. -/
theorem subsingleton_hochschildCohomologyDeg_self_succ (R : Type*) [CommRing R] (n : ℕ) :
    Subsingleton (HochschildCohomologyDeg R R (n + 1)) := by
  refine ⟨fun x y ↦ ?_⟩
  suffices hzero : ∀ z : HochschildCohomologyDeg R R (n + 1), z = 0 from
    (hzero x).trans (hzero y).symm
  intro z
  induction z using Submodule.Quotient.induction_on with
  | H f =>
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
      mem_hochschildCoboundariesDeg_succ]
    rcases Nat.even_or_odd (n + 1) with ⟨k, hk⟩ | hn_odd
    · have hkpos : ∃ m : ℕ, n = 2 * m + 1 := ⟨k - 1, by omega⟩
      obtain ⟨m, rfl⟩ := hkpos
      let g : HochschildCochain R R (2 * m + 1) :=
        ⟨MultilinearMap.mkPiRing R (Fin (2 * m + 1)) (f.val (fun _ ↦ 1))⟩
      refine ⟨g, ?_⟩
      apply HochschildCochain.toMultilinearMap_injective
      apply MultilinearMap.ext_ring
      change hochschildCoboundaryDeg R R (2 * m + 1) g (fun _ ↦ 1) = f.val (fun _ ↦ 1)
      rw [hochschildCoboundaryDeg_self_odd_apply]; simp [g]
    · have hf1 : f.val (fun _ ↦ 1) = 0 := by
        have hval := DFunLike.congr_fun f.property (fun _ ↦ 1)
        rwa [hochschildCoboundaryDeg_self_odd_apply_eq R hn_odd f.val,
          HochschildCochain.zero_apply] at hval
      have hf0 : f.val = 0 := by
        apply HochschildCochain.toMultilinearMap_injective
        apply MultilinearMap.ext_ring; simpa using hf1
      exact ⟨0, by rw [map_zero, hf0]⟩

/-- The Hochschild cohomology algebra of the ground ring `R` is canonically isomorphic to `R`. -/
noncomputable def hochschildCohomologySelfAlgEquiv (R : Type*) [CommRing R] :
    R ≃ₐ[R] HochschildCohomology R R := by
  classical
  refine AlgEquiv.ofBijective (Algebra.ofId R (HochschildCohomology R R)) ⟨fun r s h ↦ ?_, ?_⟩
  · have hdiff :
        HochschildCohomology.mkDeg 0 (HochschildCochain.constOfIsEmpty R R (r - s))
          (by rw [hochschildCoboundaryDeg_zero_eq_zero, LinearMap.zero_apply]) = 0 := by
      have hrs : (algebraMap R (HochschildCohomology R R) r) =
          algebraMap R (HochschildCohomology R R) s := h
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← sub_eq_zero,
        ← sub_smul, ← HochschildCohomology.mkDeg_one,
        ← HochschildCohomology.mkDeg_smul] at hrs
      simpa [HochschildCochain.one_def, ← map_smul, smul_eq_mul] using hrs
    rw [HochschildCohomology.mkDeg_zero_eq_zero_iff] at hdiff
    simpa [sub_eq_zero] using DFunLike.congr_fun hdiff 0
  · intro x
    have hx : x = ∑ p ∈ (decompose (hochschildCohomologyGrading R R) x).support,
        (decompose (hochschildCohomologyGrading R R) x p : HochschildCohomology R R) :=
      (sum_support_decompose (hochschildCohomologyGrading R R) x).symm
    have hzero_ne : ∀ p : ℤ, p ≠ 0 →
        (decompose (hochschildCohomologyGrading R R) x p : HochschildCohomology R R) = 0 := by
      intro p hp
      have hmem := (decompose (hochschildCohomologyGrading R R) x p).property
      cases p with
      | negSucc k => exact HochschildCohomology.eq_zero_of_mem_grading_negSucc k hmem
      | ofNat n =>
        cases n with
        | zero => exact absurd rfl hp
        | succ m =>
          have hmem' : (decompose (hochschildCohomologyGrading R R) x (Int.ofNat (m + 1)) :
              HochschildCohomology R R) ∈ hochschildCohomologyGrading R R ((m + 1 : ℕ) : ℤ) :=
            by simp
          obtain ⟨f, hf, hfx⟩ := HochschildCohomology.exists_mkDeg_of_mem_grading (m + 1) hmem'
          have hdeg : HochschildCohomology.gradingEquivDeg R R (m + 1) ⟨_, hmem'⟩ = 0 :=
            (subsingleton_hochschildCohomologyDeg_self_succ R m).elim _ _
          have hf0 : Submodule.Quotient.mk ⟨f, hf⟩ = (0 : HochschildCohomologyDeg R R (m + 1)) := by
            rw [← HochschildCohomology.gradingEquivDeg_mkDeg (m + 1) f hf]
            convert hdeg using 2; exact Subtype.ext hfx
          rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype] at hf0
          rw [← hfx, HochschildCohomology.mkDeg_eq_zero_iff]; exact hf0
    have hx0 :
        x = (decompose (hochschildCohomologyGrading R R) x 0 : HochschildCohomology R R) := by
      by_cases hmem : (0 : ℤ) ∈ (decompose (hochschildCohomologyGrading R R) x).support
      · conv_lhs => rw [hx]
        exact Finset.sum_eq_single_of_mem 0 hmem fun p _ hp ↦ hzero_ne p hp
      · have hzero_x : x = 0 := by
          conv_lhs => rw [hx]
          exact Finset.sum_eq_zero fun p hp ↦ hzero_ne p (fun hp0 ↦ hmem (hp0 ▸ hp))
        rw [hzero_x, decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero]
    obtain ⟨f, hf, hfx⟩ := HochschildCohomology.exists_mkDeg_of_mem_grading 0
      (decompose (hochschildCohomologyGrading R R) x 0).property
    refine ⟨f 0, ?_⟩
    rw [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, ← HochschildCohomology.mkDeg_one,
      ← HochschildCohomology.mkDeg_smul, hx0, ← hfx]
    congr 1; ext a; simp [HochschildCochain.one_def, smul_eq_mul, Subsingleton.elim a 0]

end GroundRingCheck

end RingTheory
