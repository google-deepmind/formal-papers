module

public import PaperLib.Algebra.PolynomialIdentity.MinimalDegree
public import PaperLib.Algebra.PolynomialIdentity.Rowen
public import PaperLib.RingTheory.OreLocalization.CentralSubmonoid

import PaperLib.RepresentationTheory.Algebra.Burnside
import PaperLib.Algebra.PolynomialIdentity.JacobsonPrime
import PaperLib.RingTheory.Noetherian.ArtinTate
import PaperLib.RingTheory.OreLocalization.HeightOnePrime
import PaperLib.RingTheory.OreLocalization.NormalElement
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.TensorProduct.Nontrivial
import TauCeti.Algebra.Matrix.BaseChange
import TauCeti.Algebra.Subalgebra.Center.Basic
import TauCeti.Algebra.Subalgebra.Center.DividedCommutator

/-!
# Posner's Theorem, PI-Degree Base-Change Invariance, and Simple Modules

Constructs the Posner quotient of a prime ring and proves Posner's theorem, base-change
invariance of `Algebra.piDegree`, and affine prime `PI` simple-module bounds and attainment.

## References

* Sanu Bera, Sugata Mandal, Soumendu Nandy, *Quantum Heisenberg Enveloping Algebra*,
  arXiv:2402.03793 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped nonZeroDivisors TensorProduct

namespace IsPrimeRing

section PosnerQuotient

variable (A : Type*) [Ring A] [IsPrimeRing A]

/-- The multiplicative submonoid $Z(A) \setminus \{0\}$ of nonzero central elements of a prime
ring `A`. -/
def centerNonZero : Submonoid A where
  carrier := { z : A | z ∈ Subring.center A ∧ z ≠ 0 }
  one_mem' := ⟨Subring.one_mem _, one_ne_zero⟩
  mul_mem' {_ y} hx hy := ⟨Subring.mul_mem _ hx.1 hy.1, fun h0 ↦
    hy.2 ((mem_nonZeroDivisors_iff.mp
      (mem_nonZeroDivisors_of_mem_center_of_ne_zero hx.1 hx.2)).1 y h0)⟩

/-- Definitional characterization of the underlying set of `IsPrimeRing.centerNonZero`. -/
theorem coe_centerNonZero :
    (centerNonZero A : Set A) = { z : A | z ∈ Subring.center A ∧ z ≠ 0 } := by
  rfl

/-- Definitional expansion of `IsPrimeRing.centerNonZero` via its carrier. -/
theorem centerNonZero_def :
    (centerNonZero A).carrier = { z : A | z ∈ Subring.center A ∧ z ≠ 0 } := by
  rfl

@[simp, grind =]
theorem mem_centerNonZero_iff {z : A} :
    z ∈ centerNonZero A ↔ z ∈ Subring.center A ∧ z ≠ 0 := by
  exact Iff.rfl

/-- `IsPrimeRing.centerNonZero A` is a central submonoid of `A`. -/
theorem isCentralSubmonoid_centerNonZero :
    OreLocalization.IsCentralSubmonoid (centerNonZero A) :=
  OreLocalization.isCentralSubmonoid_iff.mpr fun _ hz ↦
    Submonoid.mem_center_iff.mpr (Subring.mem_center_iff.mp hz.1)

/-- Every element of `IsPrimeRing.centerNonZero A` is a two-sided non-zero-divisor in `A`. -/
theorem isRegularSubmonoid_centerNonZero :
    OreLocalization.IsRegularSubmonoid (centerNonZero A) :=
  fun _ hz ↦ mem_nonZeroDivisors_of_mem_center_of_ne_zero hz.1 hz.2

/-- Zero does not belong to `IsPrimeRing.centerNonZero A`. -/
theorem zero_notMem_centerNonZero : (0 : A) ∉ centerNonZero A :=
  fun h ↦ h.2 rfl

/-- Canonical `OreLocalization.OreSet` instance on `IsPrimeRing.centerNonZero A`. -/
instance instOreSetCenterNonZero : OreLocalization.OreSet (centerNonZero A) :=
  (isCentralSubmonoid_centerNonZero A).oreSet

/-- The **Posner quotient** $Q(A) = A[(Z(A) \setminus \{0\})^{-1}]$ of a prime ring `A`, formed by
central Ore localization at `IsPrimeRing.centerNonZero A`. -/
abbrev PosnerQuotient : Type _ :=
  OreLocalization (centerNonZero A) A

/-- The Posner quotient of a prime ring is again a prime ring. -/
instance instIsPrimeRingPosnerQuotient : IsPrimeRing (PosnerQuotient A) :=
  OreLocalization.isPrimeRing_of_isCentralSubmonoid
    (isCentralSubmonoid_centerNonZero A) (isRegularSubmonoid_centerNonZero A)

/-- The canonical localization map `A →+* PosnerQuotient A` is injective. -/
theorem numeratorRingHom_centerNonZero_injective :
    Function.Injective (OreLocalization.numeratorRingHom (S := centerNonZero A) (R := A)) :=
  OreLocalization.numeratorHom_inj (isRegularSubmonoid_centerNonZero A).le_nonZeroDivisorsLeft

/-- An Ore fraction `r /ₒ s` in `PosnerQuotient A` lies in `Subring.center (PosnerQuotient A)` if
and only if `r ∈ Subring.center A`. -/
@[grind =]
theorem oreDiv_mem_center_posnerQuotient_iff (r : A) (s : centerNonZero A) :
    (r /ₒ s : PosnerQuotient A) ∈ Subring.center (PosnerQuotient A) ↔ r ∈ Subring.center A :=
  OreLocalization.oreDiv_mem_center_iff (isCentralSubmonoid_centerNonZero A)
    (isRegularSubmonoid_centerNonZero A) r s

/-- An Ore fraction `r /ₒ s` in `PosnerQuotient A` is nonzero if and only if `r ≠ 0`. -/
@[grind =]
theorem oreDiv_ne_zero_posnerQuotient_iff (r : A) (s : centerNonZero A) :
    (r /ₒ s : PosnerQuotient A) ≠ 0 ↔ r ≠ 0 :=
  OreLocalization.oreDiv_ne_zero_iff_of_isRegularSubmonoid
    (isRegularSubmonoid_centerNonZero A) r s

end PosnerQuotient

/-! ### 2. Posner's Theorem and Central Simple Structure -/

section PosnerTheorem

universe u

/-- For any prime `PI`-ring `A`, the Posner quotient `PosnerQuotient A` is a simple ring. -/
theorem isSimpleRing_posnerQuotient {A : Type u} [Ring A] [IsPrimeRing A] [Algebra.IsPI ℤ A] :
    IsSimpleRing (PosnerQuotient A) :=
  OreLocalization.isSimpleRing_of_exists_mem (zero_notMem_centerNonZero A) fun _ hI ↦
    let ⟨z, hzc, hzne, hzI⟩ := exists_mem_center_ne_zero_mem_of_isPI hI
    ⟨z, ⟨hzc, hzne⟩, hzI⟩

/-- For any prime `PI`-ring `A`, the center of `PosnerQuotient A` is a field. -/
theorem isField_center_posnerQuotient {A : Type u} [Ring A] [IsPrimeRing A] [Algebra.IsPI ℤ A] :
    IsField (Subring.center (PosnerQuotient A)) :=
  have : IsSimpleRing (PosnerQuotient A) := isSimpleRing_posnerQuotient
  IsSimpleRing.isField_center (PosnerQuotient A)

private noncomputable def centerToPosnerCenterHom (A : Type*) [Ring A] [IsPrimeRing A] :
    Subring.center A →+* Subring.center (PosnerQuotient A) :=
  (OreLocalization.numeratorRingHom.comp (Subring.center A).subtype).codRestrict _
    fun z ↦ OreLocalization.numeratorRingHom_mem_center z.property

@[instance_reducible]
private noncomputable def centerAlgebraPosnerCenter (A : Type*) [Ring A] [IsPrimeRing A] :
    Algebra (Subring.center A) (Subring.center (PosnerQuotient A)) :=
  (centerToPosnerCenterHom A).toAlgebra

private lemma isFractionRing_center_posnerQuotient (A : Type*) [Ring A] [IsPrimeRing A] :
    @IsFractionRing (Subring.center A) _ (Subring.center (PosnerQuotient A)) _
      (centerAlgebraPosnerCenter A) := by
  let _ := centerAlgebraPosnerCenter A
  refine ⟨fun s ↦ ?_, fun ⟨x, hx⟩ ↦ ?_, fun h ↦ ⟨1, ?_⟩⟩
  · let s' : centerNonZero A := ⟨s.val.val, s.val.property,
      fun h0 ↦ mem_nonZeroDivisors_iff_ne_zero.mp s.property (Subtype.ext h0)⟩
    exact ⟨⟨centerToPosnerCenterHom A s.val, ⟨(1 : A) /ₒ s', OreLocalization.one_oreDiv_mem_center
      (isCentralSubmonoid_centerNonZero A) s'⟩, Subtype.ext
      ((OreLocalization.numeratorRingHom_coe_mul_oreDiv 1 s').trans (map_one _)), Subtype.ext
      ((OreLocalization.oreDiv_mul_numeratorRingHom_coe (isCentralSubmonoid_centerNonZero A) 1
        s').trans (map_one _))⟩, rfl⟩
  · induction x using OreLocalization.ind with | _ r s =>
    have hs := (mem_centerNonZero_iff A).mp s.property
    exact ⟨⟨⟨r, (oreDiv_mem_center_posnerQuotient_iff A r s).mp hx⟩, ⟨⟨s.val, hs.1⟩,
      mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hs.2 (congrArg Subtype.val h0)⟩⟩,
      Subtype.ext <| OreLocalization.oreDiv_mul_numeratorRingHom_coe
        (isCentralSubmonoid_centerNonZero A) r s⟩
  · simpa using Subtype.ext (numeratorRingHom_centerNonZero_injective A (congrArg Subtype.val h))

/-- Canonical ring isomorphism identifying the center `Subring.center (PosnerQuotient A)` with
`FractionRing (Subring.center A)` for any prime ring `A`. -/
noncomputable def centerPosnerQuotientRingEquivFractionRing (A : Type*) [Ring A] [IsPrimeRing A] :
    Subring.center (PosnerQuotient A) ≃+* FractionRing (Subring.center A) :=
  let _ := centerAlgebraPosnerCenter A; have := isFractionRing_center_posnerQuotient A
  (IsLocalization.algEquiv (nonZeroDivisors (Subring.center A))
    (Subring.center (PosnerQuotient A)) (FractionRing (Subring.center A))).toRingEquiv

/-- Evaluating `IsPrimeRing.centerPosnerQuotientRingEquivFractionRing` on a central Ore
fraction `r /ₒ s` sends it to `algebraMap r / algebraMap s`. -/
theorem centerPosnerQuotientRingEquivFractionRing_apply_oreDiv {A : Type*} [Ring A]
    [IsPrimeRing A] (r : Subring.center A) (s : centerNonZero A) :
    centerPosnerQuotientRingEquivFractionRing A
        ⟨r.val /ₒ s, (oreDiv_mem_center_posnerQuotient_iff A r.val s).mpr r.property⟩ =
      algebraMap (Subring.center A) (FractionRing (Subring.center A)) r /
        algebraMap (Subring.center A) (FractionRing (Subring.center A))
          ⟨s.val, ((mem_centerNonZero_iff A).mp s.property).1⟩ := by
  let Z := Subring.center A; let _ := centerAlgebraPosnerCenter A
  have := isFractionRing_center_posnerQuotient A; have hs := (mem_centerNonZero_iff A).mp s.property
  have hcomm (z : Z) : centerPosnerQuotientRingEquivFractionRing A
      (centerToPosnerCenterHom A z) = algebraMap Z (FractionRing Z) z :=
    (IsLocalization.algEquiv (nonZeroDivisors Z) _ (FractionRing Z)).commutes z
  refine eq_div_of_mul_eq (fun h0 ↦ hs.2 <| congrArg Subtype.val
    (IsFractionRing.injective Z (FractionRing Z) (h0.trans (map_zero _).symm))) ?_
  rw [← hcomm ⟨s.val, hs.1⟩, ← hcomm r, ← map_mul]
  exact congrArg (centerPosnerQuotientRingEquivFractionRing A) <| Subtype.ext
    (OreLocalization.oreDiv_mul_numeratorRingHom_coe (isCentralSubmonoid_centerNonZero A) r.val s)

/-- Applying `(IsPrimeRing.centerPosnerQuotientRingEquivFractionRing A).symm` to
`algebraMap z` produces `⟨OreLocalization.numeratorRingHom z.1, _⟩`. -/
@[simp]
theorem centerPosnerQuotientRingEquivFractionRing_symm_algebraMap {A : Type*} [Ring A]
    [IsPrimeRing A] (z : Subring.center A) :
    (centerPosnerQuotientRingEquivFractionRing A).symm
        (algebraMap (Subring.center A) (FractionRing (Subring.center A)) z) =
      ⟨OreLocalization.numeratorRingHom z.val, OreLocalization.numeratorRingHom_mem_center
          z.property⟩ := by
  let _ := centerAlgebraPosnerCenter A; have := isFractionRing_center_posnerQuotient A
  exact (centerPosnerQuotientRingEquivFractionRing A).injective <| by
    rw [RingEquiv.apply_symm_apply]; exact ((IsLocalization.algEquiv
      (nonZeroDivisors (Subring.center A)) _ (FractionRing (Subring.center A))).commutes z).symm

private lemma list_prod_ofFn_center_mul {M : Type*} [Monoid M] :
    ∀ (n : ℕ) (z : Fin n → M) (_ : ∀ i, z i ∈ Submonoid.center M) (a : Fin n → M),
      (List.ofFn fun i : Fin n ↦ z i * a i).prod = (List.ofFn z).prod * (List.ofFn a).prod
  | 0, _, _, _ => by simp
  | n + 1, z, hz, a => by
    simp only [List.ofFn_succ, List.prod_cons,
      list_prod_ofFn_center_mul n (fun i ↦ z i.succ) (fun i ↦ hz i.succ) (fun i ↦ a i.succ)]
    rw [mul_assoc (z 0), ← mul_assoc (a 0), ((Submonoid.list_prod_mem (Submonoid.center M)
      fun _ hx ↦ by obtain ⟨i, _, rfl⟩ := List.mem_ofFn.mp hx; exact hz i.succ).comm (a 0)).symm,
      mul_assoc, mul_assoc]

private lemma satisfiesPoly_posnerQuotient_of_multilinear_over {R A : Type*} [CommRing R]
    [Ring A] [IsPrimeRing A] [Algebra R A] {d : ℕ} {c : Equiv.Perm (Fin d) → R}
    (hsat : Algebra.SatisfiesPoly R A (FreeAlgebra.multilinearPoly R c)) :
    Algebra.SatisfiesPoly R (PosnerQuotient A) (FreeAlgebra.multilinearPoly R c) := fun v ↦ by
  have hq : ∀ i : Fin d, ∃ (r : A) (s : centerNonZero A), v i = r /ₒ s := fun i ↦ by
    induction v i using OreLocalization.ind with | _ r s => exact ⟨r, s, rfl⟩
  choose r s hrs using hq
  let zSub : Fin d → Subring.center (PosnerQuotient A) := fun i ↦ ⟨(1 : A) /ₒ s i,
    OreLocalization.one_oreDiv_mem_center (isCentralSubmonoid_centerNonZero A) (s i)⟩
  let zC : PosnerQuotient A := (∏ i : Fin d, zSub i : Subring.center (PosnerQuotient A))
  have hterm (σ : Equiv.Perm (Fin d)) : c σ • (List.ofFn fun i ↦ v (σ i)).prod =
      zC * OreLocalization.numeratorRingHom (c σ • (List.ofFn fun i ↦ r (σ i)).prod) := by
    have hv (i : Fin d) : v i = (zSub i : PosnerQuotient A) *
        OreLocalization.numeratorRingHom (r i) := by
      rw [hrs i, OreLocalization.oreDiv_eq_inv_mul_numeratorRingHom]; rfl
    have hz_prod : (List.ofFn fun i ↦ (zSub (σ i) : PosnerQuotient A)).prod = zC := by
      rw [show (List.ofFn fun i ↦ (zSub (σ i) : PosnerQuotient A)) =
          (List.ofFn fun i ↦ zSub (σ i)).map (Subring.center (PosnerQuotient A)).subtype by
            rw [List.map_ofFn]; rfl, ← map_list_prod, List.prod_ofFn]
      exact congrArg Subtype.val (Equiv.prod_comp σ zSub)
    have hlist : (List.ofFn fun i ↦ v (σ i)).prod =
        zC * OreLocalization.numeratorRingHom ((List.ofFn fun i ↦ r (σ i)).prod) := by
      simp_rw [hv]; rw [list_prod_ofFn_center_mul d (fun i ↦ (zSub (σ i) : PosnerQuotient A))
        (fun i ↦ Submonoid.mem_center_iff.mpr (Subring.mem_center_iff.mp (zSub (σ i)).property)),
        hz_prod, map_list_prod, List.map_ofFn]; rfl
    rw [hlist, ← Algebra.mul_smul_comm]
    congr 1; rw [Algebra.smul_def, Algebra.smul_def, map_mul]; rfl
  rw [FreeAlgebra.lift_multilinearPoly]; simp_rw [hterm, ← Finset.mul_sum, ← map_sum]
  have hr := hsat r; rw [FreeAlgebra.lift_multilinearPoly] at hr; rw [hr, map_zero, mul_zero]

/-- Any multilinear polynomial over `ℤ` satisfied by a prime ring `A` is also satisfied by
`IsPrimeRing.PosnerQuotient A`. -/
theorem satisfiesPoly_posnerQuotient_of_multilinear {A : Type*} [Ring A] [IsPrimeRing A]
    {d : ℕ} {c : Equiv.Perm (Fin d) → ℤ}
    (hsat : Algebra.SatisfiesPoly ℤ A (FreeAlgebra.multilinearPoly ℤ c)) :
    Algebra.SatisfiesPoly ℤ (PosnerQuotient A) (FreeAlgebra.multilinearPoly ℤ c) :=
  satisfiesPoly_posnerQuotient_of_multilinear_over hsat

private lemma exists_multilinear_minPIDegree (A : Type*) [Ring A]
    (hA : 1 ≤ Algebra.minPIDegree A) :
    ∃ c : Equiv.Perm (Fin (Algebra.minPIDegree A)) → ℤ,
      c 1 = 1 ∧ Algebra.SatisfiesPoly ℤ A (FreeAlgebra.multilinearPoly ℤ c) := by
  obtain ⟨_, _, f, hf_m, hf_d, hsat⟩ :=
    Algebra.mem_monicPIDegreeSet_iff.mp (Algebra.minPIDegree_mem_of_one_le hA)
  obtain ⟨w₀, hw₀_len, hw₀_one⟩ := FreeAlgebra.isMonic_iff.mp hf_m
  obtain ⟨⟨c, hc1, hsat_c⟩, _, _⟩ := Algebra.exists_multilinear_satisfiesPoly_of_satisfiesPoly
    hf_d.le le_rfl (hw₀_len.trans hf_d) (hw₀_one ▸ isUnit_one) hsat; exact ⟨c, hc1, hsat_c⟩

private lemma satisfiesPoly_multilinear_comp {R S A : Type*} [CommRing R] [CommRing S]
    [Ring A] [Algebra R A] [Algebra S A] (φ : R →+* S)
    (hφ : ∀ r : R, algebraMap S A (φ r) = algebraMap R A r) {d : ℕ} {c : Equiv.Perm (Fin d) → R}
    (hsat : Algebra.SatisfiesPoly R A (FreeAlgebra.multilinearPoly R c)) :
    Algebra.SatisfiesPoly S A (FreeAlgebra.multilinearPoly S (φ ∘ c)) := fun v ↦ by
  simpa only [FreeAlgebra.lift_multilinearPoly, Function.comp_apply, Algebra.smul_def, hφ]
    using hsat v

/-- `Algebra.minPIDegree` is invariant under passing to the Posner quotient of a prime ring. -/
theorem minPIDegree_posnerQuotient {A : Type*} [Ring A] [IsPrimeRing A] :
    Algebra.minPIDegree (PosnerQuotient A) = Algebra.minPIDegree A := by
  have hinj := Algebra.minPIDegree_and_piDegree_le_of_injective
    (OreLocalization.numeratorRingHom (S := centerNonZero A) (R := A))
    (numeratorRingHom_centerNonZero_injective A)
  by_cases hA : 1 ≤ Algebra.minPIDegree A
  · obtain ⟨c, hc1, hsat_c⟩ := exists_multilinear_minPIDegree A hA
    have hsatQ' : @Algebra.SatisfiesPoly ℤ (Fin (Algebra.minPIDegree A)) (PosnerQuotient A) _ _
        (Ring.toIntAlgebra (PosnerQuotient A)) (FreeAlgebra.multilinearPoly ℤ c) :=
      Subsingleton.elim (Ring.toIntAlgebra (PosnerQuotient A)) _ ▸
        satisfiesPoly_posnerQuotient_of_multilinear hsat_c
    have hQ_le := Algebra.minPIDegree_le_of_satisfiesPoly hA (FreeAlgebra.isMonic_multilinearPoly
      hc1) (FreeAlgebra.totalDegree_multilinearPoly_of_one hc1) hsatQ'
    exact le_antisymm hQ_le.2 (hinj hQ_le.1).2.1
  · have hQ0 : Algebra.minPIDegree (PosnerQuotient A) = 0 := by
      by_contra hne; have hA1 := (hinj (Nat.pos_of_ne_zero hne)).1; omega
    omega

/-- `Algebra.piDegree` is invariant under passing to the Posner quotient of a prime ring. -/
theorem piDegree_posnerQuotient {A : Type*} [Ring A] [IsPrimeRing A] :
    Algebra.piDegree (PosnerQuotient A) = Algebra.piDegree A := by
  rw [Algebra.piDegree_def, Algebra.piDegree_def, minPIDegree_posnerQuotient]

end PosnerTheorem

end IsPrimeRing

namespace IsSimpleRing

private lemma minPIDegree_eq_two_mul_deg (Z S : Type*) [Field Z] [Ring S] [IsSimpleRing S]
    [Algebra Z S] [Algebra.IsCentral Z S] [FiniteDimensional Z S] :
    Algebra.minPIDegree S = 2 * TauCeti.Algebra.deg Z S := by
  have ht : 1 ≤ TauCeti.Algebra.deg Z S := TauCeti.Algebra.deg_pos Z S
  obtain ⟨eSplit⟩ :=
    IsSimpleRing.nonempty_algEquiv_matrix_baseChange_of_isSepClosed Z (AlgebraicClosure Z) S
  have : Module.Flat Z (AlgebraicClosure Z) := Module.Flat.of_free
  have hmat := Matrix.minPIDegree_eq_two_mul (AlgebraicClosure Z) ht
  obtain ⟨hS1, hS_le⟩ := Algebra.minPIDegree_and_piDegree_le_of_injective
    (eSplit.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom)
    (eSplit.injective.comp (Algebra.TensorProduct.includeRight_injective
      (algebraMap Z (AlgebraicClosure Z)).injective)) (by rw [hmat]; omega)
  obtain ⟨c, hc1, hsat_c⟩ := IsPrimeRing.exists_multilinear_minPIDegree S hS1
  have hsat_split := eSplit.satisfiesPoly_iff.mp ((IsPrimeRing.satisfiesPoly_multilinear_comp
    (Int.castRingHom Z) (fun _ ↦ by simp) hsat_c).baseChange_algebra_of_multilinear
    (AlgebraicClosure Z)).1
  refine le_antisymm (hmat ▸ hS_le.1)
    (not_lt.mp fun hlt ↦ (one_ne_zero : (1 : AlgebraicClosure Z) ≠ 0) ?_)
  simpa only [Function.comp_apply, hc1, map_one] using
    Matrix.multilinear_eq_zero_imp_coeff_eq_zero hS1 hlt
      (c := algebraMap Z (AlgebraicClosure Z) ∘ (Int.castRingHom Z ∘ c))
      (fun M ↦ by simpa [FreeAlgebra.lift_multilinearPoly] using hsat_split M) 1

/-- For every finite-dimensional central simple `Z`-algebra `S`,
`Algebra.piDegree S = TauCeti.Algebra.deg Z S`. -/
theorem piDegree_eq_deg (Z S : Type*) [Field Z] [Ring S] [IsSimpleRing S] [Algebra Z S]
    [Algebra.IsCentral Z S] [FiniteDimensional Z S] :
    Algebra.piDegree S = TauCeti.Algebra.deg Z S := by
  rw [Algebra.piDegree_def, minPIDegree_eq_two_mul_deg Z S, Nat.mul_div_right _ (by omega)]

end IsSimpleRing

namespace IsPrimeRing

section PosnerTheoremCont

universe u

private lemma mapRingHom_intCast_ne_zero (K : Type*) {X : Type*} [CommRing K] [Nontrivial K]
    {f : FreeAlgebra ℤ X} {w : FreeMonoid X} (hw : IsUnit (FreeAlgebra.wordCoeff f w)) :
    FreeAlgebra.mapRingHom (Int.castRingHom K) f ≠ 0 := fun h0 ↦
  (hw.map (Int.castRingHom K)).ne_zero <| by
    rw [← FreeAlgebra.wordCoeff_mapRingHom, h0, FreeAlgebra.wordCoeff_zero]

private lemma totalDegree_mapRingHom_le {R S X : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (f : FreeAlgebra R X) :
    (FreeAlgebra.mapRingHom φ f).totalDegree ≤ f.totalDegree :=
  FreeAlgebra.totalDegree_le_iff.mpr fun _ hw ↦ FreeAlgebra.length_le_totalDegree fun h0 ↦
    hw <| by rw [FreeAlgebra.wordCoeff_mapRingHom, h0, map_zero]

private lemma satisfiesPoly_mapRingHom_intCast (K : Type*) {X A : Type*} [CommRing K]
    [Ring A] [Algebra K A] {f : FreeAlgebra ℤ X}
    (hsat : @Algebra.SatisfiesPoly ℤ X A _ _ (Ring.toIntAlgebra A) f) :
    Algebra.SatisfiesPoly K A (FreeAlgebra.mapRingHom (Int.castRingHom K) f) := fun v ↦ by
  rw [FreeAlgebra.lift_mapRingHom_intCast]; exact hsat v

private lemma eq_zero_of_nsmul_pow_sum_eq_zero {M : Type*} [AddCommGroup M]
    (htf : ∀ (k : ℕ) (z : M), k ≠ 0 → k • z = 0 → z = 0) : ∀ (D : ℕ) (a : ℕ → M),
      (∀ m : ℕ, ∑ r ∈ Finset.range (D + 1), (m ^ r) • a r = 0) → ∀ r ≤ D, a r = 0
  | 0, _, h, _, hr => by cases Nat.le_zero.mp hr; simpa using h 1
  | D + 1, a, h, r, hr => by
    have hstep (m : ℕ) :
        ∑ r ∈ Finset.range (D + 1), (m ^ r) • ((2 ^ (D + 1) - 2 ^ r) • a r) = 0 := by
      have h1 := h (2 * m); have h2 := congrArg ((2 ^ (D + 1)) • ·) (h m)
      rw [smul_zero, Finset.smul_sum] at h2; rw [Finset.sum_range_succ] at h1 h2
      have hsub := congrArg₂ (· - ·) h2 h1
      rw [sub_zero, mul_pow, ← mul_smul, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib] at hsub
      refine (Finset.sum_congr rfl fun r hr' ↦ ?_).trans hsub
      have hle : 2 ^ r ≤ 2 ^ (D + 1) :=
        Nat.pow_le_pow_right (by omega) (by rw [Finset.mem_range] at hr'; omega)
      rw [mul_pow, ← mul_smul, ← mul_smul,
        show 2 ^ (D + 1) * m ^ r = m ^ r * (2 ^ (D + 1) - 2 ^ r) + 2 ^ r * m ^ r by
          rw [mul_comm (2 ^ r), ← mul_add, Nat.sub_add_cancel hle, mul_comm],
        add_nsmul, add_sub_cancel_right]
    have hlow (k : ℕ) (hk : k ≤ D) : a k = 0 := htf (2 ^ (D + 1) - 2 ^ k) (a k)
      (by have := Nat.pow_lt_pow_right (a := 2) (by omega) (by omega : k < D + 1); omega)
      (eq_zero_of_nsmul_pow_sum_eq_zero htf D _ hstep k hk)
    rcases eq_or_lt_of_le hr with rfl | hlt
    · have h1 := h 1; rw [Finset.sum_range_succ, Finset.sum_eq_zero fun k hk ↦ by
        rw [hlow k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), smul_zero]] at h1; simpa using h1
    · exact hlow r (Nat.lt_succ_iff.mp hlt)

private noncomputable def homPart (k : ℕ) {d : ℕ} (f : FreeAlgebra ℤ (Fin d)) :
    FreeAlgebra ℤ (Fin d) :=
  ∑ w ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.support.filter (·.toList.length = k),
    FreeAlgebra.wordCoeff f w • (w.toList.map (FreeAlgebra.ι ℤ)).prod

private lemma wordCoeff_zsmul {X : Type*} (z : ℤ) (f : FreeAlgebra ℤ X) (w : FreeMonoid X) :
    FreeAlgebra.wordCoeff (z • f) w = z * FreeAlgebra.wordCoeff f w := by
  rw [FreeAlgebra.wordCoeff_def, map_zsmul, MonoidAlgebra.coeff_smul, smul_apply,
    smul_eq_mul, ← FreeAlgebra.wordCoeff_def]

private lemma wordCoeff_homPart (k : ℕ) {d : ℕ} (f : FreeAlgebra ℤ (Fin d))
    (w : FreeMonoid (Fin d)) : FreeAlgebra.wordCoeff (homPart k f) w =
      if w.toList.length = k then FreeAlgebra.wordCoeff f w else 0 := by
  classical
  let _ : DecidableEq (FreeMonoid (Fin d)) := FreeMonoid.toListEquiv.decidableEq
  rw [homPart, FreeAlgebra.wordCoeff_sum]
  have hterm (u : FreeMonoid (Fin d)) : FreeAlgebra.wordCoeff
      (FreeAlgebra.wordCoeff f u • (u.toList.map (FreeAlgebra.ι ℤ)).prod) w =
      if u = w then FreeAlgebra.wordCoeff f u else 0 := by
    rw [wordCoeff_zsmul, FreeAlgebra.wordCoeff_list_prod_map_ι, mul_ite, mul_one, mul_zero]
    by_cases huw : u = w
    · subst huw; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (FreeMonoid.ext h.symm) huw,
        ite_eq_right_iff.mpr fun h ↦ absurd h huw]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_filter, Finsupp.mem_support_iff,
    ← FreeAlgebra.wordCoeff_def]
  by_cases hw : FreeAlgebra.wordCoeff f w = 0 <;> by_cases hk : w.toList.length = k <;>
    simp [hw, hk]

private lemma exists_inj_algHom_matrix_of_isPI (k : Type*) {A : Type u} [Field k] [Ring A]
    [IsPrimeRing A] [Algebra k A] [Algebra.IsPI k A] :
    ∃ (t : ℕ) (Z : Type u) (_ : Field Z) (_ : Algebra k Z)
      (ψ : A →ₐ[k] Matrix (Fin t) (Fin t) Z),
      1 ≤ t ∧ (Algebra.IsPI ℤ A → Algebra.minPIDegree A = 2 * t) ∧ Function.Injective ψ := by
  let Q := PosnerQuotient A; let ZQ := Subring.center Q
  have : IsSimpleRing Q := OreLocalization.isSimpleRing_of_exists_mem
    (zero_notMem_centerNonZero A) fun _ hI ↦
    let ⟨z, hzc, hzne, hzI⟩ := exists_mem_center_ne_zero_mem_of_isPI_field k hI
    ⟨z, ⟨hzc, hzne⟩, hzI⟩
  let _ : Field ZQ := (IsSimpleRing.isField_center Q).toField
  obtain ⟨f, hf_ne, hsat_f⟩ := Algebra.isPI_iff_exists_ne_zero.mp ‹Algebra.IsPI k A›
  obtain ⟨⟨c, hc1, hsat_c⟩, _, _⟩ :=
    Algebra.exists_multilinear_satisfiesPoly_of_ne_zero hf_ne le_rfl hsat_f
  let φkZQ : k →+* ZQ := (algebraMap k Q).codRestrict ZQ fun x ↦
    Subring.mem_center_iff.mpr fun q ↦ (Algebra.commutes x q).symm
  let _ : Algebra k ZQ := φkZQ.toAlgebra
  obtain ⟨_, ht, _, _, ⟨eSplit⟩⟩ := IsSimpleRing.finiteDimensional_center_of_satisfiesPoly
    (FreeAlgebra.isMonic_multilinearPoly (by simp [hc1] : (φkZQ ∘ c) 1 = 1)).ne_zero le_rfl
    (satisfiesPoly_multilinear_comp φkZQ (fun _ ↦ rfl)
      (satisfiesPoly_posnerQuotient_of_multilinear_over hsat_c))
  let t := TauCeti.Algebra.deg ZQ Q; let Z := AlgebraicClosure ZQ
  have : Module.Flat ZQ Z := Module.Flat.of_free
  let ψ0 : A →+* Matrix (Fin t) (Fin t) Z :=
    (eSplit.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom).comp
      OreLocalization.numeratorRingHom
  have hcomm (c : k) : ψ0 (algebraMap k A c) = algebraMap k (Matrix (Fin t) (Fin t) Z) c := by
    change eSplit (Algebra.TensorProduct.includeRight (R := ZQ) (A := Z) (B := Q)
      (algebraMap ZQ Q (φkZQ c))) = _
    rw [(Algebra.TensorProduct.includeRight (R := ZQ) (A := Z) (B := Q)).commutes,
      IsScalarTower.algebraMap_apply ZQ Z (Z ⊗[ZQ] Q), eSplit.commutes]
    exact (IsScalarTower.algebraMap_apply k Z (Matrix (Fin t) (Fin t) Z) c).symm
  have _ : Algebra.IsCentral ZQ Q := ⟨fun x hx ↦ ⟨⟨x, Subring.mem_center_iff.mpr fun g ↦
    Subalgebra.mem_center_iff.mp hx g⟩, rfl⟩⟩
  refine ⟨t, Z, inferInstance, inferInstance, { ψ0 with commutes' := hcomm }, ht,
    fun _ ↦ minPIDegree_posnerQuotient.symm.trans (IsSimpleRing.minPIDegree_eq_two_mul_deg ZQ Q),
    (eSplit.injective.comp (Algebra.TensorProduct.includeRight_injective
      (RingHom.injective (algebraMap ZQ Z)))).comp (numeratorRingHom_centerNonZero_injective A)⟩

private lemma one_le_minPIDegree_of_isPI_field (K : Type*) {A : Type u} [Field K] [Ring A]
    [IsPrimeRing A] [Algebra K A] [Algebra.IsPI K A] : 1 ≤ Algebra.minPIDegree A := by
  obtain ⟨_, Z, _, _, ψ, ht, _, hψ⟩ := exists_inj_algHom_matrix_of_isPI K (A := A)
  exact (Algebra.minPIDegree_and_piDegree_le_of_injective ψ.toRingHom hψ
    (by rw [Matrix.minPIDegree_eq_two_mul _ ht]; omega)).1

private lemma one_le_minPIDegree_of_isPI {A : Type u} [Ring A] [IsPrimeRing A]
    [Algebra.IsPI ℤ A] : 1 ≤ Algebra.minPIDegree A := by
  classical
  obtain ⟨p, _⟩ := CharP.exists (Subring.center A)
  rcases CharP.char_is_prime_or_zero (Subring.center A) p with hp_prime | rfl
  · have : Fact p.Prime := ⟨hp_prime⟩
    let φp : ZMod p →+* Subring.center A := ZMod.castHom dvd_rfl (Subring.center A)
    let _ : Algebra (ZMod p) A := ((Subring.center A).subtype.comp φp).toAlgebra' fun c x ↦
      (Subring.mem_center_iff.mp (φp c).property x).symm
    obtain ⟨_, ⟨w, hw⟩, hsat⟩ := (inferInstance : Algebra.IsPI ℤ A).exists_satisfiesPoly
    have _ : Algebra.IsPI (ZMod p) A := Algebra.IsPI.of_satisfiesPoly
      ⟨w, by rw [FreeAlgebra.wordCoeff_mapRingHom]; exact hw.map _⟩
      (satisfiesPoly_mapRingHom_intCast (ZMod p) (Subsingleton.elim (Ring.toIntAlgebra A) _ ▸ hsat))
    exact one_le_minPIDegree_of_isPI_field (ZMod p)
  · have : CharZero (Subring.center A) := CharP.charP_to_charZero (Subring.center A)
    have htf (k : ℕ) (z : A) (hk : k ≠ 0) (hkz : k • z = 0) : z = 0 :=
      (mem_nonZeroDivisors_iff.mp (mem_nonZeroDivisors_of_mem_center_of_ne_zero
        (k : Subring.center A).property fun h0 ↦ hk (Nat.cast_eq_zero.mp (Subtype.ext h0 :
        (k : Subring.center A) = 0)))).1 z (nsmul_eq_mul k z ▸ hkz)
    obtain ⟨d, f, ⟨w₀, hw₀⟩, hsat⟩ :=
      Algebra.isPI_iff_exists_fin.mp (inferInstance : Algebra.IsPI ℤ A)
    let D := f.totalDegree
    have hdecomp : f = ∑ k ∈ Finset.range (D + 1), homPart k f := by
      apply FreeAlgebra.ext; intro w; rw [FreeAlgebra.wordCoeff_sum]; simp_rw [wordCoeff_homPart]
      by_cases hfw : FreeAlgebra.wordCoeff f w = 0
      · simp [hfw]
      · rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr
          (Nat.lt_succ_of_le (FreeAlgebra.length_le_totalDegree hfw))) h]
    have hhom_list : ∀ (m : ℕ) (v : Fin d → A) (l : List (Fin d)),
        FreeAlgebra.lift ℤ (fun i ↦ (m : ℤ) • v i) ((l.map (FreeAlgebra.ι ℤ)).prod) =
          (m ^ l.length) • FreeAlgebra.lift ℤ v ((l.map (FreeAlgebra.ι ℤ)).prod) := fun m v l ↦ by
      induction l with
      | nil => simp
      | cons a as ih =>
        let P := FreeAlgebra.lift ℤ v ((as.map (FreeAlgebra.ι ℤ)).prod)
        rw [List.map_cons, List.prod_cons, map_mul, map_mul, ih, FreeAlgebra.lift_ι_apply,
          FreeAlgebra.lift_ι_apply, List.length_cons, pow_succ', zsmul_eq_mul, nsmul_eq_mul,
          nsmul_eq_mul, Int.cast_natCast, mul_assoc, ← mul_assoc (v a),
          ← (Nat.cast_commute (m ^ as.length) (v a)).eq]
        simp only [Nat.cast_mul, mul_assoc]
    have hhom (k m : ℕ) (v : Fin d → A) : FreeAlgebra.lift ℤ (fun i ↦ (m : ℤ) • v i)
        (homPart k f) = (m ^ k) • FreeAlgebra.lift ℤ v (homPart k f) := by
      rw [homPart, map_sum, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      rw [map_zsmul, map_zsmul, hhom_list, (Finset.mem_filter.mp hw).2, smul_comm]
    have hsat_hom (k : ℕ) (hk : k ≤ D) : Algebra.SatisfiesPoly ℤ A (homPart k f) := fun v ↦
      eq_zero_of_nsmul_pow_sum_eq_zero htf D (fun r ↦ FreeAlgebra.lift ℤ v (homPart r f))
        (fun m ↦ by have hev := hsat (fun i ↦ (m : ℤ) • v i); rw [hdecomp, map_sum] at hev
                    simpa only [hhom _ m v] using hev) k hk
    let k₀ := w₀.toList.length; let u₀ := FreeAlgebra.wordCoeff f w₀
    have hu₀_sq : u₀ * u₀ = 1 := by rcases Int.isUnit_iff.mp hw₀ with h | h <;> simp [u₀, h]
    let g := u₀ • homPart k₀ f
    have hwc_g (w) : FreeAlgebra.wordCoeff g w =
        if w.toList.length = k₀ then u₀ * FreeAlgebra.wordCoeff f w else 0 := by
      dsimp only [g]; rw [wordCoeff_zsmul, wordCoeff_homPart, mul_ite, mul_zero]
    have hw₀_g : FreeAlgebra.wordCoeff g w₀ = 1 := by
      rw [hwc_g, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hu₀_sq]
    have hdeg_g : g.totalDegree = k₀ := le_antisymm (FreeAlgebra.totalDegree_le_iff.mpr
      fun w hw ↦ by rw [hwc_g] at hw; split_ifs at hw with h; exacts [h.le, absurd rfl hw])
      (FreeAlgebra.length_le_totalDegree (hw₀_g ▸ one_ne_zero))
    have hsat_g : Algebra.SatisfiesPoly ℤ A g :=
      (hsat_hom k₀ (FreeAlgebra.length_le_totalDegree hw₀.ne_zero)).smul u₀
    have hk₀_pos : 1 ≤ k₀ := Nat.pos_of_ne_zero fun hk₀_eq ↦ by
      have hw₀1 : w₀ = 1 := FreeMonoid.ext (List.eq_nil_of_length_eq_zero hk₀_eq)
      have hg0 : homPart 0 f = u₀ • 1 := by
        rw [homPart, Finset.sum_eq_single_of_mem 1 (Finset.mem_filter.mpr
          ⟨Finsupp.mem_support_iff.mpr (hw₀1 ▸ hw₀.ne_zero), by simp⟩) fun w hw hne ↦ absurd
          (FreeMonoid.ext (List.eq_nil_of_length_eq_zero (Finset.mem_filter.mp hw).2)) hne,
          FreeMonoid.toList_one, List.map_nil, List.prod_nil, ← hw₀1]
      have hg1 : g = 1 := by dsimp only [g]; rw [hk₀_eq, hg0, smul_smul, hu₀_sq, one_smul]
      have h10 := hsat_g (fun _ ↦ 0); rw [hg1, map_one] at h10; exact one_ne_zero h10
    exact (Algebra.minPIDegree_le_of_satisfiesPoly hk₀_pos
      (FreeAlgebra.isMonic_iff.mpr ⟨w₀, hdeg_g.symm, hw₀_g⟩) hdeg_g hsat_g).1

/-- **Posner's Theorem**: for any prime `PI`-ring `A`, the Posner quotient `Q = PosnerQuotient A`
is a finite-dimensional central simple algebra over its center field `ZQ = Subring.center Q`, with
`1 ≤ Algebra.piDegree A`, `Algebra.minPIDegree A = 2 * Algebra.piDegree A`,
`TauCeti.Algebra.deg ZQ Q = Algebra.piDegree A`, and
`Module.finrank ZQ Q = Algebra.piDegree A ^ 2`. -/
theorem posner_theorem {A : Type u} [Ring A] [IsPrimeRing A] [Algebra.IsPI ℤ A] :
    let Q := PosnerQuotient A
    let ZQ := Subring.center Q
    let _ : Field ZQ := isField_center_posnerQuotient.toField
    Algebra.IsCentral ZQ Q ∧ FiniteDimensional ZQ Q ∧ 1 ≤ Algebra.piDegree A ∧
      Algebra.minPIDegree A = 2 * Algebra.piDegree A ∧
      TauCeti.Algebra.deg ZQ Q = Algebra.piDegree A ∧
      Module.finrank ZQ Q = Algebra.piDegree A ^ 2 := by
  intro Q ZQ _; have : IsSimpleRing Q := isSimpleRing_posnerQuotient
  have hZQ_cent : Algebra.IsCentral ZQ Q := ⟨fun x hx ↦ ⟨⟨x, Subring.mem_center_iff.mpr fun g ↦
    Subalgebra.mem_center_iff.mp hx g⟩, rfl⟩⟩
  obtain ⟨c, hc1, hsat_c⟩ := exists_multilinear_minPIDegree A one_le_minPIDegree_of_isPI
  obtain ⟨hfin, hdeg_pos, hrank, _, _⟩ := IsSimpleRing.finiteDimensional_center_of_satisfiesPoly
    (FreeAlgebra.isMonic_multilinearPoly (by simp [hc1] : (Int.castRingHom ZQ ∘ c) 1 = 1)).ne_zero
    le_rfl (satisfiesPoly_multilinear_comp (Int.castRingHom ZQ) (fun _ ↦ by simp)
      (satisfiesPoly_posnerQuotient_of_multilinear hsat_c))
  have hminA : Algebra.minPIDegree A = 2 * TauCeti.Algebra.deg ZQ Q :=
    minPIDegree_posnerQuotient.symm.trans (IsSimpleRing.minPIDegree_eq_two_mul_deg ZQ Q)
  have hpiA : Algebra.piDegree A = TauCeti.Algebra.deg ZQ Q := by
    rw [Algebra.piDegree_def, hminA, Nat.mul_div_right _ (by omega)]
  exact ⟨hZQ_cent, hfin, hpiA ▸ hdeg_pos, by rw [hminA, hpiA], hpiA.symm, by rw [hrank, hpiA]⟩

/-- For a prime `K`-algebra `A` over a field `K`, `A` is `PI` over `ℤ` if and only if `A` is `PI`
over `K`. -/
theorem isPI_int_iff_isPI_field (K : Type*) {A : Type u} [Field K] [Ring A] [IsPrimeRing A]
    [Algebra K A] : Algebra.IsPI ℤ A ↔ Algebra.IsPI K A := by
  refine ⟨fun hZ ↦ ?_, fun _ ↦ ?_⟩
  · obtain ⟨_, ⟨w, hw⟩, hsat⟩ := hZ.exists_satisfiesPoly
    exact Algebra.IsPI.of_satisfiesPoly
      ⟨w, by rw [FreeAlgebra.wordCoeff_mapRingHom]; exact hw.map _⟩
      (satisfiesPoly_mapRingHom_intCast K (Subsingleton.elim (Ring.toIntAlgebra A) _ ▸ hsat))
  · obtain ⟨_, _, _, hf_m, _, hsat⟩ := Algebra.mem_monicPIDegreeSet_iff.mp
      (Algebra.minPIDegree_mem_of_one_le (one_le_minPIDegree_of_isPI_field K (A := A)))
    exact Algebra.IsPI.of_satisfiesPoly_fin hf_m.hasUnitWordCoeff hsat

end PosnerTheoremCont

section BaseChange

universe u

/-- `Algebra.minPIDegree` of a prime `PI`-algebra over a field is invariant under arbitrary field
extensions of the base field. -/
theorem minPIDegree_baseChange (k L : Type*) {A : Type u} [Field k] [Field L] [Algebra k L]
    [Ring A] [IsPrimeRing A] [Algebra k A] [Algebra.IsPI ℤ A] :
    Algebra.minPIDegree (L ⊗[k] A) = Algebra.minPIDegree A := by
  have _ : Algebra.IsPI k A := (isPI_int_iff_isPI_field k).mp inferInstance
  obtain ⟨t, Z, _, _, ψ, ht, hminA, hψ⟩ := exists_inj_algHom_matrix_of_isPI k (A := A)
  have : Module.Flat k L := Module.Flat.of_free
  let ψL := Algebra.TensorProduct.map (AlgHom.id k L) ψ
  have hψL : Function.Injective ψL := by
    change Function.Injective ψL.toLinearMap
    rw [show ψL.toLinearMap = ψ.toLinearMap.lTensor L from TensorProduct.ext' fun _ _ ↦ rfl]
    exact Module.Flat.lTensor_preserves_injective_linearMap ψ.toLinearMap hψ
  let eCoeff := TauCeti.Algebra.matrixCoeffBaseChangeAlgEquiv k L (Fin t) Z
  have : Nontrivial (L ⊗[k] Z) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain k L Z
      (RingHom.injective (algebraMap k L)) (RingHom.injective (algebraMap k Z))
  have hmat := Matrix.minPIDegree_eq_two_mul (L ⊗[k] Z) ht
  obtain ⟨hLA1, hLA_le⟩ := Algebra.minPIDegree_and_piDegree_le_of_injective
    (eCoeff.toRingHom.comp ψL.toRingHom) (eCoeff.injective.comp hψL) (by rw [hmat]; omega)
  have : Module.Flat k A := Module.Flat.of_free
  have hA_le := Algebra.minPIDegree_and_piDegree_le_of_injective
    (Algebra.TensorProduct.includeRight : A →ₐ[k] L ⊗[k] A).toRingHom
    (Algebra.TensorProduct.includeRight_injective (RingHom.injective (algebraMap k L))) hLA1
  exact le_antisymm (hLA_le.1.trans (by rw [hmat]; exact (hminA inferInstance).symm.le)) hA_le.2.1

/-- `Algebra.piDegree` of a prime `PI`-algebra over a field is invariant under arbitrary field
extensions of the base field. -/
theorem piDegree_baseChange (k L : Type*) {A : Type u} [Field k] [Field L] [Algebra k L]
    [Ring A] [IsPrimeRing A] [Algebra k A] [Algebra.IsPI ℤ A] :
    Algebra.piDegree (L ⊗[k] A) = Algebra.piDegree A := by
  rw [Algebra.piDegree_def, Algebra.piDegree_def, minPIDegree_baseChange]

end BaseChange

end IsPrimeRing

/-! ### 4. Simple Modules over Affine Prime PI-Algebras -/

section SimpleModules

private lemma isSimpleModule_quotient_annihilator {A V : Type*} [Ring A] [AddCommGroup V]
    [Module A V] [IsSimpleModule A V] :
    let _ := (Module.isTorsionBySet_annihilator A V).module
    IsSimpleModule (A ⧸ Module.annihilator A V) V := by
  let I := Module.annihilator A V; let _ := (Module.isTorsionBySet_annihilator A V).module
  have : Nontrivial V := IsSimpleModule.nontrivial A V
  have : Nontrivial (Submodule (A ⧸ I) V) := ⟨⟨⊥, ⊤, bot_ne_top⟩⟩
  refine (isSimpleModule_iff (A ⧸ I) V).mpr ⟨fun W ↦ ?_⟩
  let W' : Submodule A V :=
    { W with smul_mem' := fun a _ hx ↦ W.smul_mem (Ideal.Quotient.mk I a) hx }
  exact (eq_bot_or_eq_top W').elim
    (fun h ↦ Or.inl (Submodule.ext fun x ↦ SetLike.ext_iff.mp h x))
    (fun h ↦ Or.inr (Submodule.ext fun x ↦ SetLike.ext_iff.mp h x))

private lemma faithfulSMul_quotient_annihilator {A V : Type*} [Ring A] [AddCommGroup V]
    [Module A V] :
    let _ := (Module.isTorsionBySet_annihilator A V).module
    FaithfulSMul (A ⧸ Module.annihilator A V) V := by
  let _ := (Module.isTorsionBySet_annihilator A V).module
  refine ⟨fun {b₁ b₂} h ↦ ?_⟩
  obtain ⟨a₁, rfl⟩ := Ideal.Quotient.mk_surjective b₁
  obtain ⟨a₂, rfl⟩ := Ideal.Quotient.mk_surjective b₂
  exact Ideal.Quotient.eq.mpr (Module.mem_annihilator.mpr fun v ↦ by
    rw [sub_smul, show a₁ • v = a₂ • v from h v, sub_self])

private lemma algebra_finiteType_mulOpposite {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    [Algebra.FiniteType k A] : Algebra.FiniteType k Aᵐᵒᵖ := by
  classical
  obtain ⟨s, hs⟩ := ‹Algebra.FiniteType k A›.out
  refine ⟨⟨s.image MulOpposite.op, eq_top_iff.mpr fun x _ ↦ ?_⟩⟩
  simpa using Algebra.adjoin_induction (p := fun y _ ↦ MulOpposite.op y ∈ Algebra.adjoin k
      ((s.image MulOpposite.op : Finset Aᵐᵒᵖ) : Set Aᵐᵒᵖ))
    (fun _ ha ↦ Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha)))
    (Subalgebra.algebraMap_mem _)
    (fun a b _ _ ha hb ↦ MulOpposite.op_add a b ▸ add_mem ha hb)
    (fun a b _ _ ha hb ↦ MulOpposite.op_mul a b ▸ mul_mem hb ha)
    (show x.unop ∈ Algebra.adjoin k (s : Set A) by rw [hs]; trivial)

private lemma algebra_isPI_mulOpposite (k : Type*) {A : Type*} [Field k] [Ring A] [IsPrimeRing A]
    [Algebra k A] [Algebra.IsPI k A] : Algebra.IsPI k Aᵐᵒᵖ := by
  have hZ : Algebra.IsPI ℤ A := (IsPrimeRing.isPI_int_iff_isPI_field k).mpr inferInstance
  obtain ⟨f, ⟨w, hw⟩, hsat⟩ := hZ.exists_satisfiesPoly
  let fop := (FreeAlgebra.reverseOpEquiv ℤ ℕ f).unop
  have hsat_op : @Algebra.SatisfiesPoly ℤ ℕ Aᵐᵒᵖ _ _
      (@MulOpposite.instAlgebra ℤ A _ _ (Ring.toIntAlgebra A)) fop :=
    (@Algebra.satisfiesPoly_mulOpposite_iff ℤ ℕ A _ _ (Ring.toIntAlgebra A) fop).mpr
      (by simpa [fop, FreeAlgebra.unop_reverseOpEquiv_unop_reverseOpEquiv] using hsat)
  have hZop : Algebra.IsPI ℤ Aᵐᵒᵖ := Algebra.IsPI.of_satisfiesPoly
    ⟨FreeMonoid.ofList w.toList.reverse,
      by rw [FreeAlgebra.wordCoeff_unop_reverseOpEquiv]; exact hw⟩ fun v ↦ by convert hsat_op v
  have _ : IsPrimeRing Aᵐᵒᵖ := isPrimeRing_mulOpposite_iff.mpr inferInstance
  exact (IsPrimeRing.isPI_int_iff_isPI_field k).mp hZop

private lemma list_prod_ofFn_smul {R A : Type*} [CommRing R] [Ring A] [Algebra R A] :
    ∀ (n : ℕ) (f : Fin n → R) (g : Fin n → A),
      (List.ofFn fun i : Fin n ↦ f i • g i).prod = (∏ i : Fin n, f i) • (List.ofFn g).prod
  | 0, _, _ => by simp
  | n + 1, f, g => by
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, Fin.prod_univ_succ,
      list_prod_ofFn_smul n _ _, smul_mul_assoc, Algebra.mul_smul_comm, ← mul_smul]

private lemma formanekEval_smul_left {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (n : ℕ) (c : R) (X : A) (Y : Fin n → A) :
    Algebra.formanekEval n (c • X) Y = c ^ (n ^ 2 - n) • Algebra.formanekEval n X Y := by
  simp only [Algebra.formanekEval_def, Algebra.formanekPolyEval_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun e he ↦ ?_
  have hdeg : ∑ i : Fin (n + 1), e i = n ^ 2 - n := by
    rw [← Finsupp.degree_eq_sum]; by_contra hne
    exact MvPolynomial.mem_support_iff.mp he
      ((MvPolynomial.isHomogeneous_formanekCommPoly n).coeff_eq_zero hne)
  rw [Algebra.formanekMonomialEval_def, Algebra.formanekMonomialEval_def, smul_pow,
    show (fun i : Fin n ↦ Algebra.cyclicShift k Y i * (c • X) ^ e i.succ) =
      fun i : Fin n ↦ c ^ e i.succ • (Algebra.cyclicShift k Y i * X ^ e i.succ) from
      funext fun i ↦ by rw [smul_pow, Algebra.mul_smul_comm], list_prod_ofFn_smul,
    smul_mul_assoc, Algebra.mul_smul_comm, ← mul_smul, Finset.prod_pow_eq_pow_sum,
    ← pow_add, ← Fin.sum_univ_succ, hdeg, smul_comm]

private lemma one_oreDiv_powers_eq {A : Type*} [Ring A] {w : A}
    [OreLocalization.OreSet (Submonoid.powers w)] (t : Submonoid.powers w) :
    let sW : Submonoid.powers w := ⟨w, 1, pow_one w⟩
    (1 : A) /ₒ t = ((1 : A) /ₒ sW) ^ t.property.choose := by
  intro sW
  rw [← OreLocalization.coe_inv_numeratorUnit, ← OreLocalization.coe_inv_numeratorUnit,
    show OreLocalization.numeratorUnit t =
        (OreLocalization.numeratorUnit sW) ^ t.property.choose from
      Units.ext ((congrArg OreLocalization.numeratorRingHom t.property.choose_spec.symm).trans
        (map_pow _ _ _)), ← inv_pow, Units.val_pow_eq_pow_val]

end SimpleModules

namespace IsSimpleModule

universe u

/-- Every simple left module `V` over an affine prime `PI`-algebra `A` over an algebraically
closed field `k` is finite-dimensional over `k` with
`1 ≤ Module.finrank k V ≤ Algebra.piDegree A`, surjective action map
`Algebra.lsmul k k V : A →ₐ[k] Module.End k V`, and matrix quotient `(A ⧸ Module.annihilator A V)`
`≃ₐ[k] Matrix (Fin (Module.finrank k V)) (Fin (Module.finrank k V)) k`. -/
theorem finrank_le_piDegree_of_isPrimeRing_of_finiteType (k : Type*) {A : Type u} {V : Type*}
    [Field k] [IsAlgClosed k] [Ring A] [IsPrimeRing A] [Algebra k A]
    [Algebra.FiniteType k A] [Algebra.IsPI k A]
    [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V] [IsSimpleModule A V] :
    FiniteDimensional k V ∧ 1 ≤ Module.finrank k V ∧ Module.finrank k V ≤ Algebra.piDegree A ∧
      Function.Surjective (Algebra.lsmul k k V : A →ₐ[k] Module.End k V) ∧
      Nonempty ((A ⧸ Module.annihilator A V) ≃ₐ[k]
        Matrix (Fin (Module.finrank k V)) (Fin (Module.finrank k V)) k) := by
  let I := Module.annihilator A V; let B := A ⧸ I
  have htor := Module.isTorsionBySet_annihilator A V
  let _ : Module B V := htor.module; have _ : IsScalarTower k B V := htor.isScalarTower
  have _ : IsSimpleModule B V := isSimpleModule_quotient_annihilator
  have _ : FaithfulSMul B V := faithfulSMul_quotient_annihilator
  have _ : Algebra.IsPI ℤ A := (IsPrimeRing.isPI_int_iff_isPI_field k).mpr inferInstance
  have hA1 : 1 ≤ Algebra.minPIDegree A := IsPrimeRing.one_le_minPIDegree_of_isPI
  obtain ⟨_, k₀, f₀, hf₀_m, hf₀_d, hsat₀⟩ :=
    Algebra.mem_monicPIDegreeSet_iff.mp (Algebra.minPIDegree_mem_of_one_le hA1)
  obtain ⟨w₀, _, hw₀_one⟩ := FreeAlgebra.isMonic_iff.mp hf₀_m
  have hsat_B0 : @Algebra.SatisfiesPoly ℤ (Fin k₀) B _ _ (Ring.toIntAlgebra B) f₀ :=
    hsat₀.of_surjective { toRingHom := Ideal.Quotient.mk I, commutes' := fun _ ↦ rfl }
      Ideal.Quotient.mk_surjective
  have hw₀_u : IsUnit (FreeAlgebra.wordCoeff f₀ w₀) := hw₀_one ▸ isUnit_one
  obtain ⟨_, _, _, _, _, _, _⟩ :=
    Algebra.finrank_end_op_and_algEquiv_matrix_of_satisfiesPoly (K := k) (A := B) (M := V)
      (IsPrimeRing.mapRingHom_intCast_ne_zero k hw₀_u)
      ((IsPrimeRing.totalDegree_mapRingHom_le _ _).trans hf₀_d.le)
      (IsPrimeRing.satisfiesPoly_mapRingHom_intCast k hsat_B0)
  let ZB := Subring.center B; let _ : Field ZB := (IsSimpleRing.isField_center B).toField
  obtain ⟨hfin_ZB, _, _, _, _⟩ := IsSimpleRing.finiteDimensional_center_of_satisfiesPoly
    (IsPrimeRing.mapRingHom_intCast_ne_zero ZB hw₀_u) le_rfl
    (IsPrimeRing.satisfiesPoly_mapRingHom_intCast ZB hsat_B0)
  have _ : Algebra.FiniteType k B :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective
  let _ : Algebra k ZB := ((algebraMap k B).codRestrict ZB fun c ↦
    Subring.mem_center_iff.mpr fun b ↦ (Algebra.commutes c b).symm).toAlgebra
  let eZ : Subalgebra.center k B ≃ₐ[k] ZB :=
    { toFun := fun z ↦ ⟨z.val, Subring.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp z.property)⟩
      invFun := fun z ↦ ⟨z.val, Subalgebra.mem_center_iff.mpr
          (Subring.mem_center_iff.mp z.property)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun r z ↦ Subtype.ext (Algebra.smul_def r z.val) }
  have _ : Module.Finite (Subalgebra.center k B) B :=
    let ⟨s, hs⟩ := hfin_ZB.fg_top
    ⟨⟨s, top_unique fun b _ ↦ Submodule.span_induction
      (p := fun y _ ↦ y ∈ Submodule.span (Subalgebra.center k B) (s : Set B))
      (fun _ hy ↦ Submodule.subset_span hy) (Submodule.zero_mem _)
      (fun _ _ _ _ ↦ Submodule.add_mem _) (fun c _ _ hy ↦ Submodule.smul_mem _ (eZ.symm c) hy)
      (hs ▸ Submodule.mem_top)⟩⟩
  have _ : Module.Finite k ZB :=
    have _ : Algebra.FiniteType k ZB :=
      (PaperLib.Algebra.FiniteType.center_of_moduleFinite k B).equiv eZ
    finite_of_finite_type_of_isJacobsonRing k ZB
  have _ : Module.Finite k (Subalgebra.center k B) := Module.Finite.equiv eZ.symm.toLinearEquiv
  have _ : FiniteDimensional k B := Module.Finite.trans (Subalgebra.center k B) B
  have _ : Nontrivial V := IsSimpleModule.nontrivial A V
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hfin_V : FiniteDimensional k V := Module.Finite.of_surjective
    ({ toFun := (· • v₀), map_add' := fun a b ↦ add_smul a b v₀,
       map_smul' := fun c b ↦ smul_assoc c b v₀ } : B →ₗ[k] V)
    fun v ↦ Submodule.mem_span_singleton.mp
      (by rw [IsSimpleModule.span_singleton_eq_top B hv₀]; trivial)
  have hsurj_B : Function.Surjective (Algebra.lsmul k k V : B →ₐ[k] Module.End k V) :=
    IsSimpleModule.lsmul_surjective_of_isAlgClosed k
  have hsurj_A : Function.Surjective (Algebra.lsmul k k V : A →ₐ[k] Module.End k V) := by
    rw [show (Algebra.lsmul k k V : A →ₐ[k] Module.End k V) =
        (Algebra.lsmul k k V : B →ₐ[k] Module.End k V).comp (Ideal.Quotient.mkₐ k I) from
      AlgHom.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl]
    exact hsurj_B.comp Ideal.Quotient.mk_surjective
  have hker : RingHom.ker
      ((Algebra.lsmul k k V : A →ₐ[k] Module.End k V) : A →+* Module.End k V) = I :=
    Ideal.ext fun a ↦ by simp [RingHom.mem_ker, Module.mem_annihilator, I, LinearMap.ext_iff]
  let eMat := ((Ideal.quotientEquivAlgOfEq k hker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective hsurj_A)).trans
    (LinearMap.toMatrixAlgEquiv (Module.finBasis k V))
  have hdim_pos : 1 ≤ Module.finrank k V := Module.finrank_pos
  exact ⟨hfin_V, hdim_pos, by
    rw [← Matrix.piDegree_eq k hdim_pos, ← eMat.toRingEquiv.piDegree_eq]
    exact (Algebra.minPIDegree_and_piDegree_le_of_surjective
      (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective hA1).2.2, hsurj_A, ⟨eMat⟩⟩

/-- Right-module version of `IsSimpleModule.finrank_le_piDegree_of_isPrimeRing_of_finiteType`. -/
theorem finrank_le_piDegree_mulOpposite_of_isPrimeRing_of_finiteType (k : Type*) {A : Type u}
    {V : Type*} [Field k] [IsAlgClosed k] [Ring A] [IsPrimeRing A] [Algebra k A]
    [Algebra.FiniteType k A] [Algebra.IsPI k A]
    [AddCommGroup V] [Module k V] [Module Aᵐᵒᵖ V] [IsScalarTower k Aᵐᵒᵖ V]
    [IsSimpleModule Aᵐᵒᵖ V] :
    FiniteDimensional k V ∧ 1 ≤ Module.finrank k V ∧ Module.finrank k V ≤ Algebra.piDegree A ∧
      Function.Surjective (Algebra.lsmul k k V : Aᵐᵒᵖ →ₐ[k] Module.End k V) ∧
      Nonempty ((Aᵐᵒᵖ ⧸ Module.annihilator Aᵐᵒᵖ V) ≃ₐ[k]
        Matrix (Fin (Module.finrank k V)) (Fin (Module.finrank k V)) k) := by
  have _ : IsPrimeRing Aᵐᵒᵖ := isPrimeRing_mulOpposite_iff.mpr inferInstance
  have _ : Algebra.FiniteType k Aᵐᵒᵖ := algebra_finiteType_mulOpposite
  have _ : Algebra.IsPI k Aᵐᵒᵖ := algebra_isPI_mulOpposite k
  simpa [Algebra.piDegree_mulOpposite] using
    finrank_le_piDegree_of_isPrimeRing_of_finiteType k (A := Aᵐᵒᵖ) (V := V)

end IsSimpleModule

namespace IsPrimeRing

universe u

/-- For every affine prime `PI`-algebra `A` over an algebraically closed field `k`, there exists
a finite-dimensional simple left `A`-module `V` of `k`-dimension equal to `Algebra.piDegree A`. -/
theorem exists_isSimpleModule_finrank_eq_piDegree (k : Type*) {A : Type u} [Field k]
    [IsAlgClosed k] [Ring A] [IsPrimeRing A] [Algebra k A] [Algebra.FiniteType k A]
    [Algebra.IsPI k A] :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module k V) (_ : Module A V)
      (_ : IsScalarTower k A V),
      FiniteDimensional k V ∧ IsSimpleModule A V ∧ Module.finrank k V = Algebra.piDegree A := by
  have _ : Algebra.IsPI ℤ A := (isPI_int_iff_isPI_field k).mpr inferInstance
  let Q := PosnerQuotient A; let ZQ := Subring.center Q
  have : IsSimpleRing Q := isSimpleRing_posnerQuotient
  let _ : Field ZQ := isField_center_posnerQuotient.toField
  obtain ⟨_, _, _, hminA, hdegA, _⟩ := posner_theorem (A := A)
  let n := Algebra.piDegree A
  obtain ⟨X₀, Y₀, hXY₀⟩ := IsSimpleRing.exists_formanekEval_ne_zero ZQ Q hdegA
  induction X₀ using OreLocalization.ind with | _ rX sX =>
  have hY : ∀ i : Fin n, ∃ (r : A) (s : centerNonZero A), Y₀ i = r /ₒ s := fun i ↦ by
    induction Y₀ i using OreLocalization.ind with | _ r s => exact ⟨r, s, rfl⟩
  choose rY sY hrY using hY
  let toZQ (s : centerNonZero A) : ZQ := ⟨OreLocalization.numeratorRingHom (s : A),
    OreLocalization.numeratorRingHom_mem_center ((mem_centerNonZero_iff A).mp s.property).1⟩
  have htoZQ0 (s : centerNonZero A) : toZQ s ≠ 0 :=
      fun h0 ↦ ((mem_centerNonZero_iff A).mp s.property).2
    (numeratorRingHom_centerNonZero_injective A ((congrArg Subtype.val h0).trans
      (map_zero (OreLocalization.numeratorRingHom (S := centerNonZero A) (R := A))).symm))
  let zX := toZQ sX; let zY : Fin n → ZQ := fun i ↦ toZQ (sY i)
  let w : A := Algebra.formanekEval n rX rY
  have hw_num : OreLocalization.numeratorRingHom (S := centerNonZero A) w =
      ((∏ i : Fin n, zY i) * zX ^ (n ^ 2 - n)) • Algebra.formanekEval n (rX /ₒ sX) Y₀ := by
    have hzx : zX • (rX /ₒ sX) = OreLocalization.numeratorRingHom rX :=
      (Algebra.smul_def _ _).trans (OreLocalization.numeratorRingHom_coe_mul_oreDiv rX sX)
    have hzy (i : Fin n) : zY i • Y₀ i = OreLocalization.numeratorRingHom (rY i) :=
      (Algebra.smul_def _ _).trans (hrY i ▸ OreLocalization.numeratorRingHom_coe_mul_oreDiv _ _)
    calc OreLocalization.numeratorRingHom (S := centerNonZero A) w
        = Algebra.formanekEval n (zX • (rX /ₒ sX)) (fun i ↦ zY i • Y₀ i) := by
          rw [RingHom.map_formanekEval, hzx, funext hzy]; rfl
      _ = (∏ i : Fin n, zY i) • Algebra.formanekEval n (zX • (rX /ₒ sX)) Y₀ := by
          simpa [Algebra.formanekMultilinearMap_apply] using
            (Algebra.formanekMultilinearMap ZQ n (zX • (rX /ₒ sX))).map_smul_univ zY Y₀
      _ = _ := by rw [formanekEval_smul_left, ← mul_smul]
  have hw0 : w ≠ 0 := fun hw ↦ by
    rw [hw, map_zero] at hw_num
    exact (smul_eq_zero.mp hw_num.symm).elim (mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ htoZQ0 (sY i)) (pow_ne_zero _ (htoZQ0 sX))) hXY₀
  have hw_cent : w ∈ Subring.center A := (oreDiv_mem_center_posnerQuotient_iff A w 1).mp <| by
    change OreLocalization.numeratorRingHom (S := centerNonZero A) w ∈ Subring.center Q
    rw [hw_num, Algebra.smul_def]
    exact Subring.mul_mem _ ((∏ i : Fin n, zY i) * zX ^ (n ^ 2 - n)).property
      (IsSimpleRing.formanekEval_mem_center hdegA _ _)
  let S := Submonoid.powers w
  let _ : OreLocalization.OreSet S := OreLocalization.oreSetPowersSubringCenter ⟨w, hw_cent⟩
  have hS_le : S ≤ centerNonZero A :=
    Submonoid.powers_le.mpr ((mem_centerNonZero_iff A).mpr ⟨hw_cent, hw0⟩)
  have hS_cent : OreLocalization.IsCentralSubmonoid S := OreLocalization.isCentralSubmonoid_iff.mpr
    fun _ hx ↦ Submonoid.mem_center_iff.mpr
      (Subring.mem_center_iff.mp ((mem_centerNonZero_iff A).mp (hS_le hx)).1)
  let B := OreLocalization S A
  have _ : IsPrimeRing B := OreLocalization.isPrimeRing_of_isCentralSubmonoid hS_cent
    fun _ hx ↦ isRegularSubmonoid_centerNonZero A (hS_le hx)
  let sW : S := ⟨w, 1, pow_one w⟩
  let ιB : A →ₐ[k] B :=
    { toRingHom := OreLocalization.numeratorRingHom (S := S), commutes' := fun _ ↦ rfl }
  have hb_eq (r : A) (u : S) : r /ₒ u = ιB r * ((1 : A) /ₒ sW) ^ u.property.choose := by
    rw [OreLocalization.oreDiv_eq_inv_mul_numeratorRingHom, OreLocalization.coe_inv_numeratorUnit,
      one_oreDiv_powers_eq u]
    exact (Subring.mem_center_iff.mp (Subring.pow_mem _
      (OreLocalization.one_oreDiv_mem_center hS_cent sW) _) _).symm
  have _ : Algebra.FiniteType k B := by
    classical
    obtain ⟨s, hs⟩ := ‹Algebra.FiniteType k A›.out
    refine ⟨⟨insert ((1 : A) /ₒ sW) (s.image ιB), eq_top_iff.mpr fun b _ ↦ ?_⟩⟩
    induction b using OreLocalization.ind with | _ r u =>
    rw [hb_eq r u]
    exact mul_mem (Algebra.adjoin_mono (Set.image_subset_iff.mpr fun _ ha ↦ Finset.mem_coe.mpr
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha)))
      (show ιB r ∈ Algebra.adjoin k (ιB '' (s : Set A)) from by
        rw [← AlgHom.map_adjoin, hs]; exact ⟨r, trivial, rfl⟩))
      (pow_mem (Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))) _)
  have hQ1 : 1 ≤ Algebra.minPIDegree Q := by
    rw [minPIDegree_posnerQuotient, hminA]
    exact Nat.mul_pos (by omega) (by rw [← hdegA]; exact TauCeti.Algebra.deg_pos ZQ Q)
  obtain ⟨hB1, _, hpiB_le⟩ := Algebra.minPIDegree_and_piDegree_le_of_injective _
    (OreLocalization.submonoidLeRingHom_injective hS_le fun u a b hab ↦ sub_eq_zero.mp
      ((mem_nonZeroDivisors_iff.mp (isRegularSubmonoid_centerNonZero A u.property)).1 (a - b)
        (by rw [mul_sub, hab, sub_self]))) hQ1
  obtain ⟨_, _, _, hfB_m, _, hsatB⟩ :=
    Algebra.mem_monicPIDegreeSet_iff.mp (Algebra.minPIDegree_mem_of_one_le hB1)
  have _ : Algebra.IsPI k B := (isPI_int_iff_isPI_field k).mp
    (@Algebra.IsPI.of_satisfiesPoly_fin ℤ B _ _ (Ring.toIntAlgebra B) _ _
      hfB_m.hasUnitWordCoeff hsatB)
  obtain ⟨M, hM_max, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal B) bot_ne_top
  let V := B ⧸ M
  have _ : IsSimpleModule B V := isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hM_max)
  obtain ⟨hfinV, hdim1, hdim_leB, hsurj_B, ⟨eBV⟩⟩ :=
    IsSimpleModule.finrank_le_piDegree_of_isPrimeRing_of_finiteType k (A := B) (V := V)
  let t := Module.finrank k V
  let π : B →ₐ[k] Matrix (Fin t) (Fin t) k :=
    eBV.toAlgHom.comp (Ideal.Quotient.mkₐ k (Module.annihilator B V))
  have _ : Nontrivial (Matrix (Fin t) (Fin t) k) :=
    have : Nonempty (Fin t) := ⟨⟨0, hdim1⟩⟩; inferInstance
  have hπw_ne : π (ιB w) ≠ 0 := ((OreLocalization.numeratorUnit sW).isUnit.map π).ne_zero
  have hπw_eq : π (ιB w) = Algebra.formanekEval n (π (ιB rX)) (fun i ↦ π (ιB (rY i))) :=
    (π.toRingHom.comp ιB.toRingHom).map_formanekEval n rX rY
  have ht_eq : t = n := by_contra fun hne ↦ hπw_ne <| hπw_eq.trans <|
    Matrix.formanekEval_eq_zero_of_lt (lt_of_le_of_ne (hdim_leB.trans
      ((show Algebra.piDegree Q = n from piDegree_posnerQuotient) ▸ hpiB_le)) hne) _ _
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : k, π (ιB w) = c₀ • 1 := by
    let eM := Matrix.reindexAlgEquiv k k (Fin.castOrderIso ht_eq).toEquiv
    obtain ⟨c₀, hc₀⟩ := Matrix.exists_formanekEval_eq_smul_one
      (eM (π (ιB rX))) (fun i ↦ eM (π (ιB (rY i))))
    exact ⟨c₀, eM.injective <| by
      rw [map_smul, map_one, ← hc₀, hπw_eq]
      exact eM.toRingHom.map_formanekEval n (π (ιB rX)) (fun i ↦ π (ιB (rY i)))⟩
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ hπw_ne (by rw [hc₀, h0, zero_smul])
  have hw_act (v : V) : ιB w • v = c₀ • v := by
    have hker : Ideal.Quotient.mk (Module.annihilator B V) (ιB w) =
        Ideal.Quotient.mk (Module.annihilator B V) (algebraMap k B c₀) :=
      eBV.injective (by change π _ = π _; rw [hc₀, π.commutes, Algebra.algebraMap_eq_smul_one])
    simpa [sub_smul, algebraMap_smul, sub_eq_zero] using
      Module.mem_annihilator.mp (Ideal.Quotient.eq.mp hker) v
  have hinv_act (v : V) : ((1 : A) /ₒ sW) • v = c₀⁻¹ • v := by
    have h1 : c₀ • (((1 : A) /ₒ sW) • v) = v := by
      rw [← hw_act, ← mul_smul]
      exact (congrArg (· • v) ((OreLocalization.numeratorRingHom_coe_mul_oreDiv
        (1 : A) sW).trans (map_one _))).trans (one_smul _ _)
    rw [← one_smul k (((1 : A) /ₒ sW) • v), ← inv_mul_cancel₀ hc₀_ne, ← smul_smul, h1]
  let instAV : Module A V := Module.compHom V ιB.toRingHom
  let _ : SMul A V := instAV.toSMul; let _ : Module A V := instAV
  have instTower : IsScalarTower k A V := ⟨fun c a v ↦ by
    change ιB (c • a) • v = c • (ιB a • v); rw [map_smul, smul_assoc]⟩
  have hpow : ∀ (k₀ : ℕ) (x : V), (((1 : A) /ₒ sW) ^ k₀) • x = (c₀⁻¹ ^ k₀) • x := fun k₀ ↦ by
    induction k₀ with
    | zero => intro x; simp
    | succ k₀ ih => intro x; rw [pow_succ, mul_smul, hinv_act, ih, smul_smul, pow_succ]
  have hsurj_A : Function.Surjective (Algebra.lsmul k k V : A →ₐ[k] Module.End k V) := by
    intro f; obtain ⟨b, rfl⟩ := hsurj_B f
    induction b using OreLocalization.ind with | _ r u =>
    refine ⟨(c₀⁻¹ ^ u.property.choose) • r, LinearMap.ext fun v ↦ ?_⟩
    change ιB ((c₀⁻¹ ^ u.property.choose) • r) • v = (r /ₒ u) • v
    rw [hb_eq r u, mul_smul, hpow, map_smul, smul_comm, smul_assoc]
  have _ : Nontrivial V := IsSimpleModule.nontrivial B V
  exact ⟨V, inferInstance, inferInstance, instAV, instTower, hfinV,
    PaperLib.isSimpleModule_of_lsmul_surjective hsurj_A, ht_eq⟩

/-- Right-module version of `IsPrimeRing.exists_isSimpleModule_finrank_eq_piDegree`. -/
theorem exists_isSimpleRightModule_finrank_eq_piDegree (k : Type*) {A : Type u} [Field k]
    [IsAlgClosed k] [Ring A] [IsPrimeRing A] [Algebra k A] [Algebra.FiniteType k A]
    [Algebra.IsPI k A] :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module k V) (_ : Module Aᵐᵒᵖ V)
      (_ : IsScalarTower k Aᵐᵒᵖ V),
      FiniteDimensional k V ∧ IsSimpleModule Aᵐᵒᵖ V ∧
        Module.finrank k V = Algebra.piDegree A := by
  have _ : IsPrimeRing Aᵐᵒᵖ := isPrimeRing_mulOpposite_iff.mpr inferInstance
  have _ : Algebra.FiniteType k Aᵐᵒᵖ := algebra_finiteType_mulOpposite
  have _ : Algebra.IsPI k Aᵐᵒᵖ := algebra_isPI_mulOpposite k
  simpa [Algebra.piDegree_mulOpposite] using
    exists_isSimpleModule_finrank_eq_piDegree k (A := Aᵐᵒᵖ)

end IsPrimeRing
