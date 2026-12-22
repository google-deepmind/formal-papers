module

public import PaperLib.Algebra.Superalgebra.Basic
public import PaperLib.Algebra.Superalgebra.Supercommutative
public import PaperLib.Algebra.Superalgebra.Supercommutator
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Exterior Superalgebras, Odd Interior Contractions, and Low-Rank Grassmann Models

This module develops the canonical supercommutative `R`-superalgebra structure on the exterior
algebra `ExteriorAlgebra R M` of any `R`-module `M` over an arbitrary commutative ring `R` (without
assuming `2` is invertible in `R`), realizes dual linear functionals as odd interior-contraction
superderivations satisfying canonical anticommutation relations with left exterior multiplication,
identifies the canonical body ideal with the kernel of the augmentation homomorphism to establish
the reduced body ring isomorphism `(ExteriorAlgebra R M ⧸ bodyIdeal _) ≃ₐ[R] R`, and constructs
low-rank Grassmann and supermatrix witnesses.

## Main declarations

- `Superalgebra.instIsSuperCommutativeExteriorAlgebra`: Koszul supercommutativity of
  `ExteriorAlgebra R M` equipped with `CliffordAlgebra.evenOdd (0 : QuadraticForm R M)` over any
  commutative ring `R`.
- `Superalgebra.parityInvolution_exteriorAlgebra`,
  `Superalgebra.parityInvolutionAlgEquiv_exteriorAlgebra_apply`: agreement of the superspace parity
  involution on `ExteriorAlgebra R M` with the canonical grade involution
  `CliffordAlgebra.involute`.
- `Superalgebra.isSuperderivation_contractLeft`,
  `Superalgebra.eq_contractLeft_of_isSuperderivation`,
  `Superalgebra.existsUnique_isSuperderivation_apply_ι`: characterization of interior contraction
  `CliffordAlgebra.contractLeft φ` as the unique parity-`1` superderivation sending
  `ExteriorAlgebra.ι R m` to `algebraMap R _ (φ m)`.
- `Superalgebra.contractLeft_comp_self`, `Superalgebra.supercommutator_contractLeft_self`,
  `Superalgebra.isHomogeneous_one_mulLeft_ι`,
  `Superalgebra.supercommutator_mulLeft_ι_contractLeft`: square-zero property of interior
  contractions and canonical anticommutation `[ε_m, ι_φ]_s = φ m • id`.
- `Superalgebra.exteriorAugmentation`, `Superalgebra.bodyIdeal_exteriorAlgebra_eq_ker`,
  `Superalgebra.exteriorBodyQuotientAlgEquiv`: the augmentation `R`-algebra homomorphism
  `ExteriorAlgebra R M →ₐ[R] R`, equality of its kernel with `bodyIdeal`, and the canonical
  `R`-algebra equivalence `(ExteriorAlgebra R M ⧸ bodyIdeal _) ≃ₐ[R] R`.
- `Superalgebra.dualGrassmannGen`, `Superalgebra.dualGrassmannDeriv`,
  `Superalgebra.evenOddIdeal_exteriorAlgebra_self_eq_bot`: rank-one dual Grassmann model
  `ExteriorAlgebra R R` with vanishing soul ideal.
- `Superalgebra.grassmannTheta0`, `Superalgebra.grassmannTheta1`, `Superalgebra.grassmannTheta01`,
  `Superalgebra.grassmannTheta01Even`, `Superalgebra.evenOddIdeal_exteriorAlgebra_prod_ne_bot`:
  rank-two Grassmann model `ExteriorAlgebra R (R × R)` exhibiting a nonzero nilpotent even soul
  element over any nontrivial commutative ring `R`.
- `Superalgebra.exists_gradedAlgebra_not_isSuperCommutative`: packaged existential witness of a
  `ZMod 2`-graded `R`-superalgebra on `(R × R) →ₗ[R] (R × R)` that is not supercommutative.

## References

* Christian Ferko, Alessandro Sfondrini, Liam Smith, Gabriele Tartaglino-Mazzucchelli, *Root-$T
  \overline{T}$ Deformations in Two-Dimensional Quantum Field Theories*, arXiv:2206.10515 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Superalgebra

/-! ### Supercommutativity and parity involution of exterior algebras -/

section ExteriorGrading

/-- Over any commutative ring `R` and `R`-module `M`, the exterior algebra `ExteriorAlgebra R M`
equipped with its canonical `ZMod 2`-grading `CliffordAlgebra.evenOdd (0 : QuadraticForm R M)` is
supercommutative. -/
instance instIsSuperCommutativeExteriorAlgebra (R M : Type*) [CommRing R] [AddCommGroup M]
    [Module R M] :
    IsSuperCommutative (CliffordAlgebra.evenOdd (0 : QuadraticForm R M)) where
  mul_comm_koszul i j a b ha hb := by
    have hgen : ∀ (m : M) (c : ExteriorAlgebra R M),
        c ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) j →
        ExteriorAlgebra.ι R m * c = koszulSign 1 j • (c * ExteriorAlgebra.ι R m) := by
      intro m c hc
      rw [ExteriorAlgebra.ι_mul_eq_involute_mul,
        CliffordAlgebra.involute_eq_uzpow_smul_of_mem_evenOdd hc, koszulSign_def, one_mul]
      rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ j) with h | h <;> simp [h]
    induction a, ha using CliffordAlgebra.evenOdd_induction with
    | range_ι_pow v hv =>
      rcases eq_zero_or_eq_one i with rfl | rfl
      · obtain ⟨r, rfl⟩ := CliffordAlgebra.exists_algebraMap_of_mem_range_ι_pow_zero hv
        rw [Algebra.commutes, koszulSign_zero_left, one_smul]
      · obtain ⟨m, rfl⟩ := CliffordAlgebra.exists_ι_of_mem_range_ι_pow_one hv
        exact hgen m b hb
    | add x y _ _ ihx ihy =>
      rw [add_mul, ihx, ihy, mul_add, smul_add]
    | ι_mul_ι_mul m₁ m₂ x _ ih =>
      change (ExteriorAlgebra.ι R m₁ * ExteriorAlgebra.ι R m₂ * x) * b =
        koszulSign i j • (b * (ExteriorAlgebra.ι R m₁ * ExteriorAlgebra.ι R m₂ * x))
      calc
        (ExteriorAlgebra.ι R m₁ * ExteriorAlgebra.ι R m₂ * x) * b
          = (ExteriorAlgebra.ι R m₁ * ExteriorAlgebra.ι R m₂) * (koszulSign i j • (b * x)) := by
            rw [mul_assoc, ih]
        _ = koszulSign i j • (ExteriorAlgebra.ι R m₁ * (ExteriorAlgebra.ι R m₂ * b) * x) := by
            rcases Int.units_eq_one_or (koszulSign i j) with h | h <;> simp [h, mul_assoc]
        _ = (koszulSign i j * koszulSign 1 j) •
              ((ExteriorAlgebra.ι R m₁ * b) * ExteriorAlgebra.ι R m₂ * x) := by
            rw [hgen m₂ b hb]
            rcases Int.units_eq_one_or (koszulSign i j) with h1 | h1 <;>
              rcases Int.units_eq_one_or (koszulSign 1 j) with h2 | h2 <;>
                simp [h1, h2, mul_assoc]
        _ = koszulSign i j • (b * (ExteriorAlgebra.ι R m₁ * ExteriorAlgebra.ι R m₂ * x)) := by
            rw [hgen m₁ b hb]
            rcases Int.units_eq_one_or (koszulSign i j) with h1 | h1 <;>
              rcases Int.units_eq_one_or (koszulSign 1 j) with h2 | h2 <;>
                simp [h1, h2, mul_assoc]

/-- The superspace parity involution on `ExteriorAlgebra R M` coincides with the canonical grade
involution `CliffordAlgebra.involute`. -/
theorem parityInvolution_exteriorAlgebra (R M : Type*) [CommRing R] [AddCommGroup M]
    [Module R M] :
    parityInvolution (CliffordAlgebra.evenOdd (0 : QuadraticForm R M)) =
      (CliffordAlgebra.involute (Q := (0 : QuadraticForm R M))).toLinearMap :=
  linearMap_ext (CliffordAlgebra.evenOdd (0 : QuadraticForm R M))
    (fun x hx ↦ by
      rw [parityInvolution_of_mem_zero _ hx, AlgHom.toLinearMap_apply,
        CliffordAlgebra.involute_eq_of_mem_even hx])
    (fun x hx ↦ by
      rw [parityInvolution_of_mem_one _ hx, AlgHom.toLinearMap_apply,
        CliffordAlgebra.involute_eq_of_mem_odd hx])

/-- Pointwise agreement of `parityInvolutionAlgEquiv` on `ExteriorAlgebra R M` with
`CliffordAlgebra.involute`. -/
theorem parityInvolutionAlgEquiv_exteriorAlgebra_apply {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (x : ExteriorAlgebra R M) :
    parityInvolutionAlgEquiv (CliffordAlgebra.evenOdd (0 : QuadraticForm R M)) x =
      CliffordAlgebra.involute (Q := (0 : QuadraticForm R M)) x := by
  rw [parityInvolutionAlgEquiv_apply, parityInvolution_exteriorAlgebra]
  rfl

end ExteriorGrading

/-! ### Interior contractions as odd superderivations and canonical anticommutation -/

section InteriorContraction
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Left interior contraction `CliffordAlgebra.contractLeft φ` along any dual functional
`φ : Module.Dual R M` is an odd superderivation of parity `1` on `ExteriorAlgebra R M`. -/
theorem isSuperderivation_contractLeft (φ : Module.Dual R M) :
    IsSuperderivation (CliffordAlgebra.evenOdd (0 : QuadraticForm R M)) 1
      (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) φ) := by
  rw [isSuperderivation_iff]
  refine ⟨LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦
    CliffordAlgebra.contractLeft_mem_evenOdd φ hx, fun i a ha b ↦ ?_⟩
  rw [CliffordAlgebra.contractLeft_mul, CliffordAlgebra.involute_eq_uzpow_smul_of_mem_evenOdd ha,
    koszulSign_def, one_mul]
  rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ i) with h | h <;> simp [h]

/-- Uniqueness of interior contraction: any odd superderivation `D` of parity `1` on
`ExteriorAlgebra R M` sending `ExteriorAlgebra.ι R m` to `algebraMap R _ (φ m)` for every `m : M`
equals `CliffordAlgebra.contractLeft φ`. -/
theorem eq_contractLeft_of_isSuperderivation {φ : Module.Dual R M}
    {D : ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M}
    (hD : IsSuperderivation (CliffordAlgebra.evenOdd (0 : QuadraticForm R M)) 1 D)
    (hι : ∀ m : M, D (ExteriorAlgebra.ι R m) = algebraMap R (ExteriorAlgebra R M) (φ m)) :
    D = CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) φ := by
  rw [← sub_eq_zero]
  have hsub : IsSuperderivation (CliffordAlgebra.evenOdd (0 : QuadraticForm R M)) 1
      (D - CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) φ) :=
    hD.sub (isSuperderivation_contractLeft φ)
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.zero_apply]
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => exact hsub.map_algebraMap r
  | add x y ihx ihy => rw [map_add, ihx, ihy, add_zero]
  | ι_mul x m ih =>
    have hιm : (D - CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) φ)
        (ExteriorAlgebra.ι R m) = 0 := by
      rw [LinearMap.sub_apply, hι m, CliffordAlgebra.contractLeft_ι, sub_self]
    rw [hsub.leibniz (CliffordAlgebra.ι_mem_evenOdd_one _ m) x]
    change (D - CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) φ)
        (ExteriorAlgebra.ι R m) * x + _ = 0
    rw [hιm, ih, zero_mul, mul_zero, smul_zero, add_zero]

/-- For every dual linear functional `φ : Module.Dual R M`, there exists a unique odd
superderivation `D` of parity `1` on `ExteriorAlgebra R M` satisfying
`D (ExteriorAlgebra.ι R m) = algebraMap R _ (φ m)` for all `m : M`. -/
theorem existsUnique_isSuperderivation_apply_ι (φ : Module.Dual R M) :
    ∃! D : ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M,
      IsSuperderivation (CliffordAlgebra.evenOdd (0 : QuadraticForm R M)) 1 D ∧
        ∀ m : M, D (ExteriorAlgebra.ι R m) = algebraMap R (ExteriorAlgebra R M) (φ m) :=
  ⟨CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) φ,
    ⟨isSuperderivation_contractLeft φ,
      fun m ↦ CliffordAlgebra.contractLeft_ι (0 : QuadraticForm R M) φ m⟩,
    fun _ ⟨hD, hι⟩ ↦ eq_contractLeft_of_isSuperderivation hD hι⟩

/-- Interior contraction `CliffordAlgebra.contractLeft φ` on `ExteriorAlgebra R M` is square-zero
under linear-map composition. -/
theorem contractLeft_comp_self (φ : Module.Dual R M) :
    (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) φ).comp
      (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) φ) = 0 :=
  LinearMap.ext (CliffordAlgebra.contractLeft_contractLeft φ)

/-- The odd self-supercommutator `[ι_φ, ι_φ]_s` of interior contraction along `φ` vanishes. -/
@[grind =]
theorem supercommutator_contractLeft_self (φ : Module.Dual R M) :
    supercommutator 1 1 (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) φ)
      (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) φ) = 0 :=
  supercommutator_one_self_eq_zero_of_sq_zero (CliffordAlgebra.contractLeft_contractLeft φ)

/-- Interior contraction `CliffordAlgebra.contractLeft φ` is square-zero in the endomorphism ring
of `ExteriorAlgebra R M`. -/
@[simp, grind =]
theorem contractLeft_mul_self (φ : Module.Dual R M) :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) φ *
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) φ = 0 :=
  contractLeft_comp_self φ

/-- Left exterior multiplication by `ExteriorAlgebra.ι R m` is an odd (degree-`1`) homogeneous
`R`-linear endomorphism of `ExteriorAlgebra R M`. -/
theorem isHomogeneous_one_mulLeft_ι (m : M) :
    LinearMap.IsHomogeneous (LinearMap.mulLeft R (ExteriorAlgebra.ι R m))
      (CliffordAlgebra.evenOdd (0 : QuadraticForm R M))
      (CliffordAlgebra.evenOdd (0 : QuadraticForm R M)) 1 :=
  LinearMap.isHomogeneous_def.mpr fun i _ hx ↦ by
    rw [LinearMap.mulLeft_apply, add_comm i 1]
    exact SetLike.mul_mem_graded (CliffordAlgebra.ι_mem_evenOdd_one _ m) hx

/-- Canonical anticommutation relation `[ε_m, ι_φ]_s = φ m • id` between left exterior
multiplication by `ExteriorAlgebra.ι R m` and interior contraction along `φ`. -/
@[grind =]
theorem supercommutator_mulLeft_ι_contractLeft (m : M) (φ : Module.Dual R M) :
    supercommutator 1 1 (LinearMap.mulLeft R (ExteriorAlgebra.ι R m))
      (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) φ) =
        φ m • LinearMap.id :=
  LinearMap.ext fun x ↦ by
    rw [supercommutator_linearMap_apply, koszulSign_one_one, Units.neg_smul, one_smul,
      sub_neg_eq_add, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply,
      CliffordAlgebra.contractLeft_ι_mul, add_sub_cancel, LinearMap.smul_apply, LinearMap.id_apply]

/-- Expanded canonical anticommutation identity `ε_m * ι_φ + ι_φ * ε_m = φ m • id` in the
endomorphism ring of `ExteriorAlgebra R M`. -/
@[simp, grind =]
theorem mulLeft_ι_mul_contractLeft_add_contractLeft_mul_mulLeft_ι (m : M)
    (φ : Module.Dual R M) :
    LinearMap.mulLeft R (ExteriorAlgebra.ι R m) *
        CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) φ +
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) φ *
        LinearMap.mulLeft R (ExteriorAlgebra.ι R m) =
      φ m • LinearMap.id := by
  rw [← supercommutator_one_one, supercommutator_mulLeft_ι_contractLeft]

end InteriorContraction

/-! ### Augmentation homomorphism and canonical body ring isomorphism -/

section AugmentationAndBodyRing

/-- The canonical augmentation `R`-algebra homomorphism `ExteriorAlgebra R M →ₐ[R] R` uniquely
determined by annihilating all linear generators `ExteriorAlgebra.ι R m`. -/
def exteriorAugmentation (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    ExteriorAlgebra R M →ₐ[R] R :=
  ExteriorAlgebra.lift R ⟨0, fun _ ↦ mul_zero 0⟩

/-- Definitional unfolding of `exteriorAugmentation R M`. -/
theorem exteriorAugmentation_def (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    exteriorAugmentation R M = ExteriorAlgebra.lift R ⟨0, fun _ ↦ mul_zero 0⟩ := rfl

/-- The augmentation homomorphism annihilates every linear generator `ExteriorAlgebra.ι R m`. -/
@[simp, grind =]
theorem exteriorAugmentation_ι {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (m : M) :
    exteriorAugmentation R M (ExteriorAlgebra.ι R m) = 0 := by
  rw [exteriorAugmentation_def, ExteriorAlgebra.lift_ι_apply, LinearMap.zero_apply]

/-- The augmentation homomorphism `exteriorAugmentation R M` is surjective, retracted by
`algebraMap R (ExteriorAlgebra R M)`. -/
theorem exteriorAugmentation_surjective (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    Function.Surjective (exteriorAugmentation R M) := fun r ↦
  ⟨algebraMap R (ExteriorAlgebra R M) r, AlgHom.commutes (exteriorAugmentation R M) r⟩

/-- Universal uniqueness of `exteriorAugmentation R M`: any `R`-algebra homomorphism
`ExteriorAlgebra R M →ₐ[R] R` vanishing on `ExteriorAlgebra.ι R m` for all `m : M` coincides with
`exteriorAugmentation R M`. -/
theorem eq_exteriorAugmentation_of_apply_ι_eq_zero {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {f : ExteriorAlgebra R M →ₐ[R] R}
    (hf : ∀ m : M, f (ExteriorAlgebra.ι R m) = 0) :
    f = exteriorAugmentation R M :=
  ExteriorAlgebra.hom_ext <| LinearMap.ext fun m ↦ by
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hf m, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, exteriorAugmentation_ι]

/-- On `ExteriorAlgebra R M`, the canonical body ideal `bodyIdeal` coincides with the kernel of
the augmentation `R`-algebra homomorphism `exteriorAugmentation R M`. -/
theorem bodyIdeal_exteriorAlgebra_eq_ker {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] :
    bodyIdeal (CliffordAlgebra.evenOdd (0 : QuadraticForm R M)) =
      RingHom.ker (exteriorAugmentation R M).toRingHom := by
  apply le_antisymm
  · rw [bodyIdeal_le_iff]
    intro x hx
    change exteriorAugmentation R M x = 0
    induction x, hx using CliffordAlgebra.odd_induction with
    | ι m => exact exteriorAugmentation_ι m
    | add x y _ _ ihx ihy => rw [map_add, ihx, ihy, add_zero]
    | ι_mul_ι_mul m₁ m₂ x _ ih => rw [map_mul, ih, mul_zero]
  · have hsub : ∀ x : ExteriorAlgebra R M,
        x - algebraMap R (ExteriorAlgebra R M) (exteriorAugmentation R M x) ∈
          bodyIdeal (CliffordAlgebra.evenOdd (0 : QuadraticForm R M)) := by
      intro x
      induction x using CliffordAlgebra.induction with
      | algebraMap r =>
        have hr : exteriorAugmentation R M (algebraMap R (ExteriorAlgebra R M) r) = r :=
          AlgHom.commutes (exteriorAugmentation R M) r
        change algebraMap R (ExteriorAlgebra R M) r -
          algebraMap R (ExteriorAlgebra R M)
            (exteriorAugmentation R M (algebraMap R (ExteriorAlgebra R M) r)) ∈ _
        rw [hr, sub_self]
        exact zero_mem _
      | ι m =>
        change ExteriorAlgebra.ι R m -
          algebraMap R (ExteriorAlgebra R M) (exteriorAugmentation R M (ExteriorAlgebra.ι R m)) ∈ _
        rw [exteriorAugmentation_ι, map_zero, sub_zero]
        exact mem_bodyIdeal_of_mem_one (CliffordAlgebra.ι_mem_evenOdd_one _ m)
      | mul x y ihx ihy =>
        have hdecomp : x * y -
            algebraMap R (ExteriorAlgebra R M) (exteriorAugmentation R M (x * y)) =
            (x - algebraMap R _ (exteriorAugmentation R M x)) * y +
              algebraMap R _ (exteriorAugmentation R M x) *
                (y - algebraMap R _ (exteriorAugmentation R M y)) := by
          rw [map_mul, map_mul, sub_mul, mul_sub]
          abel
        rw [hdecomp]
        exact add_mem (mul_mem_bodyIdeal_right ihx y) ((bodyIdeal _).mul_mem_left _ ihy)
      | add x y ihx ihy =>
        have hdecomp : x + y -
            algebraMap R (ExteriorAlgebra R M) (exteriorAugmentation R M (x + y)) =
            (x - algebraMap R _ (exteriorAugmentation R M x)) +
              (y - algebraMap R _ (exteriorAugmentation R M y)) := by
          rw [map_add, map_add]
          abel
        rw [hdecomp]
        exact add_mem ihx ihy
    intro x hx
    change exteriorAugmentation R M x = 0 at hx
    simpa only [hx, map_zero, sub_zero] using hsub x

/-- Canonical `R`-algebra isomorphism `(ExteriorAlgebra R M ⧸ bodyIdeal _) ≃ₐ[R] R` between the
reduced body ring of `ExteriorAlgebra R M` and the base ring `R`. -/
noncomputable def exteriorBodyQuotientAlgEquiv (R M : Type*) [CommRing R] [AddCommGroup M]
    [Module R M] :
    (ExteriorAlgebra R M ⧸ bodyIdeal (CliffordAlgebra.evenOdd (0 : QuadraticForm R M))) ≃ₐ[R] R :=
  AlgEquiv.ofAlgHom
    (Ideal.Quotient.liftₐ (bodyIdeal (CliffordAlgebra.evenOdd (0 : QuadraticForm R M)))
      (exteriorAugmentation R M) fun _ hx ↦ by
        rw [bodyIdeal_exteriorAlgebra_eq_ker] at hx
        exact hx)
    ((Ideal.Quotient.mkₐ R (bodyIdeal (CliffordAlgebra.evenOdd (0 : QuadraticForm R M)))).comp
      (Algebra.ofId R (ExteriorAlgebra R M)))
    (AlgHom.ext fun r ↦ by
      have hr : exteriorAugmentation R M (algebraMap R (ExteriorAlgebra R M) r) = r :=
        AlgHom.commutes (exteriorAugmentation R M) r
      exact hr)
    (AlgHom.ext fun q ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      change Ideal.Quotient.mk _ (algebraMap R _ (exteriorAugmentation R M x)) =
        Ideal.Quotient.mk _ x
      symm
      rw [Ideal.Quotient.eq, bodyIdeal_exteriorAlgebra_eq_ker, RingHom.mem_ker]
      change exteriorAugmentation R M (x - algebraMap R _ (exteriorAugmentation R M x)) = 0
      have hr : exteriorAugmentation R M
          (algebraMap R (ExteriorAlgebra R M) (exteriorAugmentation R M x)) =
          exteriorAugmentation R M x :=
        AlgHom.commutes (exteriorAugmentation R M) (exteriorAugmentation R M x)
      rw [map_sub, hr, sub_self])

/-- Definitional unfolding of `exteriorBodyQuotientAlgEquiv R M`. -/
theorem exteriorBodyQuotientAlgEquiv_def (R M : Type*) [CommRing R] [AddCommGroup M]
    [Module R M] :
    exteriorBodyQuotientAlgEquiv R M =
      AlgEquiv.ofAlgHom
        (Ideal.Quotient.liftₐ (bodyIdeal (CliffordAlgebra.evenOdd (0 : QuadraticForm R M)))
          (exteriorAugmentation R M) fun _ hx ↦ by
            rw [bodyIdeal_exteriorAlgebra_eq_ker] at hx
            exact hx)
        ((Ideal.Quotient.mkₐ R
          (bodyIdeal (CliffordAlgebra.evenOdd (0 : QuadraticForm R M)))).comp
          (Algebra.ofId R (ExteriorAlgebra R M)))
        (AlgHom.ext fun r ↦ by
          have hr : exteriorAugmentation R M (algebraMap R (ExteriorAlgebra R M) r) = r :=
            AlgHom.commutes (exteriorAugmentation R M) r
          exact hr)
        (AlgHom.ext fun q ↦ by
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
          change Ideal.Quotient.mk _ (algebraMap R _ (exteriorAugmentation R M x)) =
            Ideal.Quotient.mk _ x
          symm
          rw [Ideal.Quotient.eq, bodyIdeal_exteriorAlgebra_eq_ker, RingHom.mem_ker]
          change exteriorAugmentation R M (x - algebraMap R _ (exteriorAugmentation R M x)) = 0
          have hr : exteriorAugmentation R M
              (algebraMap R (ExteriorAlgebra R M) (exteriorAugmentation R M x)) =
              exteriorAugmentation R M x :=
            AlgHom.commutes (exteriorAugmentation R M) (exteriorAugmentation R M x)
          rw [map_sub, hr, sub_self]) := rfl

/-- Evaluation of `exteriorBodyQuotientAlgEquiv R M` on a quotient coset `mk x` equals
`exteriorAugmentation R M x`. -/
@[simp, grind =]
theorem exteriorBodyQuotientAlgEquiv_mk {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (x : ExteriorAlgebra R M) :
    exteriorBodyQuotientAlgEquiv R M
      (Ideal.Quotient.mk (bodyIdeal (CliffordAlgebra.evenOdd (0 : QuadraticForm R M))) x) =
      exteriorAugmentation R M x := rfl

/-- The inverse of `exteriorBodyQuotientAlgEquiv R M` sends `r : R` to the coset of
`algebraMap R (ExteriorAlgebra R M) r`. -/
@[simp, grind =]
theorem exteriorBodyQuotientAlgEquiv_symm_apply {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (r : R) :
    (exteriorBodyQuotientAlgEquiv R M).symm r =
      Ideal.Quotient.mk (bodyIdeal (CliffordAlgebra.evenOdd (0 : QuadraticForm R M)))
        (algebraMap R (ExteriorAlgebra R M) r) := rfl

end AugmentationAndBodyRing

/-! ### Low-rank Grassmann models and non-supercommutative supermatrix witness -/

section GrassmannRankOne
variable (R : Type*) [CommRing R]

/-- The canonical odd generator `ξ = ExteriorAlgebra.ι R 1` of the rank-one dual Grassmann
superalgebra `ExteriorAlgebra R R`. -/
def dualGrassmannGen : ExteriorAlgebra R R :=
  ExteriorAlgebra.ι R (1 : R)

/-- Definitional unfolding of `dualGrassmannGen R`. -/
theorem dualGrassmannGen_def : dualGrassmannGen R = ExteriorAlgebra.ι R (1 : R) := rfl

/-- The odd interior-contraction superderivation `∂_ξ` on `ExteriorAlgebra R R` contracting along
`LinearMap.id : R →ₗ[R] R`. -/
def dualGrassmannDeriv : ExteriorAlgebra R R →ₗ[R] ExteriorAlgebra R R :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R R)) LinearMap.id

/-- Definitional unfolding of `dualGrassmannDeriv R`. -/
theorem dualGrassmannDeriv_def :
    dualGrassmannDeriv R =
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R R)) LinearMap.id := rfl

/-- The generator `dualGrassmannGen R` has odd parity `1` in `ExteriorAlgebra R R`. -/
theorem dualGrassmannGen_mem_one :
    dualGrassmannGen R ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R R) 1 :=
  CliffordAlgebra.ι_mem_evenOdd_one _ (1 : R)

/-- The odd generator `dualGrassmannGen R` squares to `0`. -/
@[simp, grind =]
theorem dualGrassmannGen_sq : dualGrassmannGen R ^ 2 = 0 := by
  rw [sq, dualGrassmannGen_def, ExteriorAlgebra.ι_sq_zero]

/-- `dualGrassmannDeriv R` is an odd superderivation of parity `1` on `ExteriorAlgebra R R`. -/
theorem isSuperderivation_dualGrassmannDeriv :
    IsSuperderivation (CliffordAlgebra.evenOdd (0 : QuadraticForm R R)) 1
      (dualGrassmannDeriv R) := by
  rw [dualGrassmannDeriv_def]
  exact isSuperderivation_contractLeft (R := R) (M := R) LinearMap.id

/-- The odd superderivation `dualGrassmannDeriv R` sends `dualGrassmannGen R` to `1`. -/
@[simp, grind =]
theorem dualGrassmannDeriv_gen : dualGrassmannDeriv R (dualGrassmannGen R) = 1 := by
  rw [dualGrassmannDeriv_def, dualGrassmannGen_def,
    CliffordAlgebra.contractLeft_ι (0 : QuadraticForm R R), LinearMap.id_apply, map_one]

/-- Over any nontrivial commutative ring `R`, the odd generator `dualGrassmannGen R` of
`ExteriorAlgebra R R` is nonzero. -/
theorem dualGrassmannGen_ne_zero [Nontrivial R] : dualGrassmannGen R ≠ 0 := fun h ↦ by
  have h1 : dualGrassmannDeriv R (dualGrassmannGen R) = 0 := by rw [h, map_zero]
  rw [dualGrassmannDeriv_gen] at h1
  exact one_ne_zero h1

/-- Over any nontrivial commutative ring `R`, the odd superderivation `dualGrassmannDeriv R` on
`ExteriorAlgebra R R` is nonzero. -/
theorem dualGrassmannDeriv_ne_zero [Nontrivial R] : dualGrassmannDeriv R ≠ 0 := fun h ↦ by
  have h1 : dualGrassmannDeriv R (dualGrassmannGen R) = 0 := by rw [h, LinearMap.zero_apply]
  rw [dualGrassmannDeriv_gen] at h1
  exact one_ne_zero h1

/-- In the rank-one dual Grassmann superalgebra `ExteriorAlgebra R R`, the product of the odd
submodule with itself vanishes (`𝒜 1 * 𝒜 1 = ⊥`). -/
theorem odd_mul_odd_exteriorAlgebra_self_eq_bot :
    CliffordAlgebra.evenOdd (0 : QuadraticForm R R) 1 *
      CliffordAlgebra.evenOdd (0 : QuadraticForm R R) 1 = ⊥ := by
  rw [Submodule.eq_bot_iff]
  have hι_mul_ι : ∀ a b : R, ExteriorAlgebra.ι R a * ExteriorAlgebra.ι R b = 0 := by
    intro a b
    have ha : ExteriorAlgebra.ι R a = a • ExteriorAlgebra.ι R (1 : R) := by
      rw [← LinearMap.map_smul, smul_eq_mul, mul_one]
    have hb : ExteriorAlgebra.ι R b = b • ExteriorAlgebra.ι R (1 : R) := by
      rw [← LinearMap.map_smul, smul_eq_mul, mul_one]
    rw [ha, hb, smul_mul_assoc, mul_smul_comm, ExteriorAlgebra.ι_sq_zero, smul_zero, smul_zero]
  have hodd_mul_odd : ∀ x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R R) 1,
      ∀ y ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R R) 1, x * y = 0 := by
    intro x hx
    induction x, hx using CliffordAlgebra.odd_induction with
    | ι a =>
      intro y hy
      induction y, hy using CliffordAlgebra.odd_induction with
      | ι b => exact hι_mul_ι a b
      | add u v _ _ ihu ihv => rw [mul_add, ihu, ihv, add_zero]
      | ι_mul_ι_mul m₁ m₂ u _ _ =>
        change ExteriorAlgebra.ι R a * (ExteriorAlgebra.ι R m₁ * ExteriorAlgebra.ι R m₂ * u) = 0
        rw [hι_mul_ι m₁ m₂, zero_mul, mul_zero]
    | add u v _ _ ihu ihv =>
      intro y hy
      rw [add_mul, ihu y hy, ihv y hy, add_zero]
    | ι_mul_ι_mul m₁ m₂ u _ _ =>
      intro y _
      change (ExteriorAlgebra.ι R m₁ * ExteriorAlgebra.ι R m₂ * u) * y = 0
      rw [hι_mul_ι m₁ m₂, zero_mul, zero_mul]
  intro z hz
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro x hx y hy
    exact hodd_mul_odd x hx y hy
  · intro u v hu hv
    rw [hu, hv, add_zero]

/-- In the rank-one dual Grassmann superalgebra `ExteriorAlgebra R R`, the soul ideal
`evenOddIdeal` vanishes. -/
@[simp, grind =]
theorem evenOddIdeal_exteriorAlgebra_self_eq_bot :
    evenOddIdeal (CliffordAlgebra.evenOdd (0 : QuadraticForm R R)) = ⊥ :=
  evenOddIdeal_eq_bot_of_odd_mul_odd_eq_bot _ (odd_mul_odd_exteriorAlgebra_self_eq_bot R)

end GrassmannRankOne

section GrassmannRankTwo
variable (R : Type*) [CommRing R]

/-- The first odd coordinate generator `θ₀ = ExteriorAlgebra.ι R (1, 0)` of the rank-two Grassmann
superalgebra `ExteriorAlgebra R (R × R)`. -/
def grassmannTheta0 : ExteriorAlgebra R (R × R) :=
  ExteriorAlgebra.ι R ((1 : R), (0 : R))

/-- Definitional unfolding of `grassmannTheta0 R`. -/
theorem grassmannTheta0_def : grassmannTheta0 R = ExteriorAlgebra.ι R ((1 : R), (0 : R)) := rfl

/-- The second odd coordinate generator `θ₁ = ExteriorAlgebra.ι R (0, 1)` of the rank-two Grassmann
superalgebra `ExteriorAlgebra R (R × R)`. -/
def grassmannTheta1 : ExteriorAlgebra R (R × R) :=
  ExteriorAlgebra.ι R ((0 : R), (1 : R))

/-- Definitional unfolding of `grassmannTheta1 R`. -/
theorem grassmannTheta1_def : grassmannTheta1 R = ExteriorAlgebra.ι R ((0 : R), (1 : R)) := rfl

/-- The even top-degree soul element `θ₀ * θ₁` in the rank-two Grassmann superalgebra
`ExteriorAlgebra R (R × R)`. -/
def grassmannTheta01 : ExteriorAlgebra R (R × R) :=
  grassmannTheta0 R * grassmannTheta1 R

/-- Definitional unfolding of `grassmannTheta01 R` as `grassmannTheta0 R * grassmannTheta1 R`. -/
theorem grassmannTheta01_def : grassmannTheta01 R = grassmannTheta0 R * grassmannTheta1 R := rfl

/-- The generator `grassmannTheta0 R` has odd parity `1`. -/
theorem grassmannTheta0_mem_one :
    grassmannTheta0 R ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (R × R)) 1 :=
  CliffordAlgebra.ι_mem_evenOdd_one _ _

/-- The generator `grassmannTheta1 R` has odd parity `1`. -/
theorem grassmannTheta1_mem_one :
    grassmannTheta1 R ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (R × R)) 1 :=
  CliffordAlgebra.ι_mem_evenOdd_one _ _

/-- The odd generator `grassmannTheta0 R` squares to `0`. -/
@[simp, grind =]
theorem grassmannTheta0_sq : grassmannTheta0 R ^ 2 = 0 := by
  rw [sq, grassmannTheta0_def, ExteriorAlgebra.ι_sq_zero]

/-- The odd generator `grassmannTheta1 R` squares to `0`. -/
@[simp, grind =]
theorem grassmannTheta1_sq : grassmannTheta1 R ^ 2 = 0 := by
  rw [sq, grassmannTheta1_def, ExteriorAlgebra.ι_sq_zero]

/-- Anticommutation `θ₀ * θ₁ = -(θ₁ * θ₀)` of the two odd generators in
`ExteriorAlgebra R (R × R)`. -/
theorem grassmannTheta0_mul_grassmannTheta1_eq_neg :
    grassmannTheta0 R * grassmannTheta1 R = -(grassmannTheta1 R * grassmannTheta0 R) :=
  odd_mul_odd_comm (grassmannTheta0_mem_one R) (grassmannTheta1_mem_one R)

/-- The top-degree soul element `grassmannTheta01 R` squares to `0`. -/
@[simp, grind =]
theorem grassmannTheta01_sq : grassmannTheta01 R ^ 2 = 0 := by
  calc
    grassmannTheta01 R ^ 2
      = grassmannTheta0 R * (grassmannTheta1 R * grassmannTheta0 R) * grassmannTheta1 R := by
        rw [grassmannTheta01_def, sq, ← mul_assoc, mul_assoc (grassmannTheta0 R)]
    _ = grassmannTheta0 R * -(grassmannTheta0 R * grassmannTheta1 R) * grassmannTheta1 R := by
        rw [odd_mul_odd_comm (grassmannTheta1_mem_one R) (grassmannTheta0_mem_one R)]
    _ = -((grassmannTheta0 R ^ 2) * (grassmannTheta1 R ^ 2)) := by
        simp [sq, mul_assoc]
    _ = 0 := by rw [grassmannTheta0_sq, zero_mul, neg_zero]

/-- The even element `grassmannTheta01 R` is nilpotent in `ExteriorAlgebra R (R × R)` over any
commutative ring `R`. -/
theorem isNilpotent_grassmannTheta01 : IsNilpotent (grassmannTheta01 R) :=
  ⟨2, grassmannTheta01_sq R⟩

/-- The product `grassmannTheta01 R = θ₀ * θ₁` lies in the even submodule of
`ExteriorAlgebra R (R × R)`. -/
theorem grassmannTheta01_mem_zero :
    grassmannTheta01 R ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (R × R)) 0 :=
  odd_mul_odd_mem_zero (grassmannTheta0_mem_one R) (grassmannTheta1_mem_one R)

/-- The product `grassmannTheta01 R = θ₀ * θ₁` lies in the canonical body ideal of
`ExteriorAlgebra R (R × R)`. -/
theorem grassmannTheta01_mem_bodyIdeal :
    grassmannTheta01 R ∈ bodyIdeal (CliffordAlgebra.evenOdd (0 : QuadraticForm R (R × R))) := by
  rw [grassmannTheta01_def]
  exact (bodyIdeal _).mul_mem_left _ (mem_bodyIdeal_of_mem_one (grassmannTheta1_mem_one R))

/-- `grassmannTheta01 R` bundled as an element of the even subalgebra
`↥(CliffordAlgebra.evenOdd (0 : QuadraticForm R (R × R)) 0)`. -/
def grassmannTheta01Even :
    ↥(CliffordAlgebra.evenOdd (0 : QuadraticForm R (R × R)) 0) :=
  ⟨grassmannTheta01 R, grassmannTheta01_mem_zero R⟩

/-- Definitional unfolding of `grassmannTheta01Even R`. -/
theorem grassmannTheta01Even_def :
    grassmannTheta01Even R = ⟨grassmannTheta01 R, grassmannTheta01_mem_zero R⟩ := rfl

/-- Coercing `grassmannTheta01Even R` back to `ExteriorAlgebra R (R × R)` yields
`grassmannTheta01 R`. -/
@[simp, grind =]
theorem coe_grassmannTheta01Even :
    (grassmannTheta01Even R : ExteriorAlgebra R (R × R)) = grassmannTheta01 R := rfl

/-- `grassmannTheta01Even R` belongs to the soul ideal `evenOddIdeal` of
`ExteriorAlgebra R (R × R)`. -/
theorem grassmannTheta01Even_mem_evenOddIdeal :
    grassmannTheta01Even R ∈
      evenOddIdeal (CliffordAlgebra.evenOdd (0 : QuadraticForm R (R × R))) :=
  mem_evenOddIdeal_iff.mpr (grassmannTheta01_mem_bodyIdeal R)

/-- Interior contraction along `LinearMap.fst R R R` maps `θ₀ * θ₁` to `θ₁`. -/
theorem contractLeft_fst_grassmannTheta01 :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (R × R))) (LinearMap.fst R R R)
      (grassmannTheta01 R) = grassmannTheta1 R := by
  rw [grassmannTheta01_def, grassmannTheta0_def, grassmannTheta1_def,
    CliffordAlgebra.contractLeft_ι_mul,
    CliffordAlgebra.contractLeft_ι (0 : QuadraticForm R (R × R)), LinearMap.fst_apply,
    LinearMap.fst_apply, one_smul, map_zero, mul_zero, sub_zero]

/-- Interior contraction along `LinearMap.snd R R R` maps `θ₁` to `1`. -/
theorem contractLeft_snd_grassmannTheta1 :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (R × R))) (LinearMap.snd R R R)
      (grassmannTheta1 R) = 1 := by
  rw [grassmannTheta1_def, CliffordAlgebra.contractLeft_ι (0 : QuadraticForm R (R × R)),
    LinearMap.snd_apply, map_one]

/-- Over any nontrivial commutative ring `R`, the even soul element `grassmannTheta01 R = θ₀ * θ₁`
in `ExteriorAlgebra R (R × R)` is nonzero. -/
theorem grassmannTheta01_ne_zero [Nontrivial R] : grassmannTheta01 R ≠ 0 := fun h ↦ by
  have h1 :
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (R × R))) (LinearMap.snd R R R)
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (R × R))) (LinearMap.fst R R R)
          (grassmannTheta01 R)) = 0 := by
    rw [h, map_zero, map_zero]
  rw [contractLeft_fst_grassmannTheta01, contractLeft_snd_grassmannTheta1] at h1
  exact one_ne_zero h1

/-- Over any nontrivial commutative ring `R`, `grassmannTheta01Even R` is a nonzero element of the
even subalgebra of `ExteriorAlgebra R (R × R)`. -/
theorem grassmannTheta01Even_ne_zero [Nontrivial R] : grassmannTheta01Even R ≠ 0 := fun h ↦
  grassmannTheta01_ne_zero R (by simpa using congrArg Subtype.val h)

/-- Over any nontrivial commutative ring `R`, the soul ideal `evenOddIdeal` of the rank-two
Grassmann superalgebra `ExteriorAlgebra R (R × R)` is nontrivial (`≠ ⊥`). -/
theorem evenOddIdeal_exteriorAlgebra_prod_ne_bot [Nontrivial R] :
    evenOddIdeal (CliffordAlgebra.evenOdd (0 : QuadraticForm R (R × R))) ≠ ⊥ := fun h ↦ by
  have hmem := grassmannTheta01Even_mem_evenOddIdeal R
  rw [h, Submodule.mem_bot] at hmem
  exact grassmannTheta01Even_ne_zero R hmem

end GrassmannRankTwo

/-- Over any nontrivial commutative ring `R`, the endomorphism algebra `(R × R) →ₗ[R] (R × R)`
admits an `R`-superalgebra grading (`GradedAlgebra`) that is not supercommutative. -/
theorem exists_gradedAlgebra_not_isSuperCommutative (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ (𝒜 : ZMod 2 → Submodule R ((R × R) →ₗ[R] (R × R))),
      Nonempty (GradedAlgebra 𝒜) ∧ ¬ IsSuperCommutative 𝒜 :=
  ⟨LinearMap.homogeneousSubmodule (R := R) (S := R)
      (prodGrading R R R) (prodGrading R R R),
    ⟨inferInstance⟩,
    not_isSuperCommutative_end_prodGrading R⟩

end Superalgebra
