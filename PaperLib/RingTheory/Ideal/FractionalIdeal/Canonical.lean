module

public import Mathlib.RingTheory.FractionalIdeal.Operations
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.RingTheory.CohenMacaulay.Ring
public import TauCeti.RingTheory.IwanagaGorenstein
public import TauCeti.RingTheory.Length

import PaperLib.RingTheory.Depth.Grade
import PaperLib.RingTheory.Gorenstein.ColonDuality
import PaperLib.RingTheory.Gorenstein.IwanagaGorenstein
import PaperLib.RingTheory.Ideal.FractionalIdeal.Divisorial

/-!
# Regular Fractional Ideals, Colon Duality, Canonical Ideals, and Jäger's Theorem

Over an arbitrary commutative ring $R$ with total ring of fractions $Q = (R^0)^{-1} R$, this module
develops regular fractional ideals (`PaperLib.FractionalIdeal.IsRegular`), colon fractional ideals
(`PaperLib.FractionalIdeal.colon`) with `PaperLib.FractionalIdeal.colonLinearEquivHom`, canonical
fractional ideals (`PaperLib.FractionalIdeal.IsCanonical`), uniform principal-scaling length,
Jäger's socle-length-one criterion and length duality, unit uniqueness, Gorenstein equivalence, and
concrete witnesses.

## Main declarations

- `PaperLib.FractionalIdeal.IsRegular`, `PaperLib.FractionalIdeal.colonSubmodule`,
  `PaperLib.FractionalIdeal.colon`, `PaperLib.FractionalIdeal.colonLinearEquivHom`,
  `PaperLib.FractionalIdeal.IsCanonical`: regular, colon, and canonical fractional ideals with
  natural `Hom`-identification.
- `PaperLib.FractionalIdeal.exists_mem_maximalIdeal_nonZeroDivisors_of_isCohenMacaulay`,
  `PaperLib.FractionalIdeal.IsRegular.isFiniteLength_quotient_of_le`,
  `PaperLib.FractionalIdeal.length_quotient_smul_eq`,
  `PaperLib.FractionalIdeal.isCanonical_iff_length_colon_maximalIdeal_eq_one`,
  `PaperLib.FractionalIdeal.IsCanonical.length_colon_eq`,
  `PaperLib.FractionalIdeal.IsCanonical.exists_unit_mul_eq`,
  `PaperLib.FractionalIdeal.isCanonical_one_iff_isIwanagaGorenstein`,
  `PaperLib.FractionalIdeal.isCanonical_one_powerSeries_rat`,
  `PaperLib.FractionalIdeal.colon_maximalIdeal_ne_one_powerSeries_rat`,
  `PaperLib.FractionalIdeal.exists_isRegular_not_isCanonical_mvPolynomial`: finite length, Jäger's
  theorem, unit uniqueness, Gorenstein equivalence, and concrete witnesses.
-/

public section

open scoped nonZeroDivisors

namespace PaperLib.FractionalIdeal

open _root_.FractionalIdeal

section ColonSubmodule

variable {R : Type*} [CommRing R] {Q : Type*} [CommRing Q] [Algebra R Q]

/-- The colon `R`-submodule `(J :_Q I) = {x ∈ Q | ∀ y ∈ I, x * y ∈ J}` of `R`-submodules `J, I`. -/
@[expose] def colonSubmodule (J I : Submodule R Q) : Submodule R Q where
  carrier := {x : Q | ∀ y ∈ I, x * y ∈ J}
  add_mem' hx hy y hyI := by rw [add_mul]; exact J.add_mem (hx y hyI) (hy y hyI)
  zero_mem' y _ := by rw [zero_mul]; exact J.zero_mem
  smul_mem' r x hx y hyI := by rw [smul_mul_assoc]; exact J.smul_mem r (hx y hyI)

theorem colonSubmodule_def (J I : Submodule R Q) :
    (colonSubmodule J I : Set Q) = {x : Q | ∀ y ∈ I, x * y ∈ J} := rfl

@[grind =] theorem mem_colonSubmodule_iff {J I : Submodule R Q} {x : Q} :
    x ∈ colonSubmodule J I ↔ ∀ y ∈ I, x * y ∈ J := Iff.rfl

/-- A fractional ideal `I` of `R` in `Q` is *regular* if it contains a non-zero-divisor of `Q`. -/
@[expose] def IsRegular (I : FractionalIdeal R⁰ Q) : Prop := ∃ x ∈ (I : Submodule R Q), x ∈ Q⁰

theorem isRegular_def {I : FractionalIdeal R⁰ Q} :
    IsRegular I ↔ ∃ x ∈ (I : Submodule R Q), x ∈ Q⁰ := Iff.rfl

/-- Monotonicity of regularity under inclusion. -/
theorem IsRegular.mono {I J : FractionalIdeal R⁰ Q} (hI : IsRegular I) (h : I ≤ J) :
    IsRegular J :=
  let ⟨x, hxI, hx0⟩ := hI; ⟨x, h hxI, hx0⟩

/-- The product of two regular fractional ideals is regular. -/
theorem IsRegular.mul {I J : FractionalIdeal R⁰ Q} (hI : IsRegular I) (hJ : IsRegular J) :
    IsRegular (I * J) :=
  let ⟨x, hxI, hx0⟩ := hI; let ⟨y, hyJ, hy0⟩ := hJ; ⟨x * y, mul_mem_mul hxI hyJ, mul_mem hx0 hy0⟩

/-- A fractional ideal `J` is *canonical* if it is regular and `(J :_Q (J :_Q I)) = I` for all
regular fractional ideals `I`. -/
@[expose] def IsCanonical (J : FractionalIdeal R⁰ Q) : Prop :=
  IsRegular J ∧ ∀ I : FractionalIdeal R⁰ Q, IsRegular I →
    colonSubmodule (J : Submodule R Q) (colonSubmodule (J : Submodule R Q) (I : Submodule R Q)) =
      (I : Submodule R Q)

theorem isCanonical_def {J : FractionalIdeal R⁰ Q} :
    IsCanonical J ↔ IsRegular J ∧ ∀ I : FractionalIdeal R⁰ Q, IsRegular I →
      colonSubmodule (J : Submodule R Q) (colonSubmodule (J : Submodule R Q) (I : Submodule R Q)) =
        (I : Submodule R Q) := Iff.rfl

/-- Every canonical fractional ideal is regular. -/
theorem IsCanonical.isRegular {J : FractionalIdeal R⁰ Q} (hJ : IsCanonical J) : IsRegular J := hJ.1

private noncomputable def lenFrac (A B : FractionalIdeal R⁰ Q) : ℕ∞ :=
  Module.length R (↥(B : Submodule R Q) ⧸ (A : Submodule R Q).comap (B : Submodule R Q).subtype)

private lemma length_quotient_chain {A B C : Submodule R Q} (hAB : A ≤ B) (hBC : B ≤ C) :
    Module.length R (↥C ⧸ A.comap C.subtype) =
      Module.length R (↥B ⧸ A.comap B.subtype) + Module.length R (↥C ⧸ B.comap C.subtype) := by
  have hfil := TauCeti.length_quotient_eq_length_quotient_comap_subtype_add
    (M := ↥C) (P := A.comap C.subtype) (N := B.comap C.subtype) (Submodule.comap_mono hAB)
  let eB : ↥(B.comap C.subtype) ≃ₗ[R] ↥B :=
    { toFun := fun x ↦ ⟨x.val.val, x.property⟩, invFun :=
        fun x ↦ ⟨⟨x.val, hBC x.property⟩, x.property⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have eQ := Submodule.Quotient.equiv ((A.comap C.subtype).comap (B.comap C.subtype).subtype)
    (A.comap B.subtype) eB <| by
      ext ⟨x, hx⟩
      refine ⟨fun ⟨a, ha, hax⟩ ↦ ?_, fun hxA ↦ ⟨⟨⟨x, hBC hx⟩, hx⟩, hxA, rfl⟩⟩
      have hv : a.val.val = x := congrArg Subtype.val hax
      exact hv ▸ ha
  rwa [eQ.length_eq] at hfil

private lemma lenFrac_chain {A B C : FractionalIdeal R⁰ Q} (hAB : A ≤ B) (hBC : B ≤ C) :
    lenFrac A C = lenFrac A B + lenFrac B C := length_quotient_chain hAB hBC

private lemma eq_of_lenFrac_eq_zero {A B : FractionalIdeal R⁰ Q} (hle : A ≤ B)
    (h0 : lenFrac A B = 0) : A = B := by
  let p := (A : Submodule R Q).comap (B : Submodule R Q).subtype
  have : Subsingleton (↥(B : Submodule R Q) ⧸ p) := Module.length_eq_zero_iff.mp h0
  exact le_antisymm hle fun x hxB ↦ (Submodule.Quotient.mk_eq_zero p).mp
    (Subsingleton.elim (Submodule.Quotient.mk (⟨x, hxB⟩ : ↥(B : Submodule R Q))) 0)

private lemma lenFrac_eq_zero_of_ge {A B : FractionalIdeal R⁰ Q} (h : B ≤ A) : lenFrac A B = 0 :=
  Module.length_eq_zero_iff.mpr
    (Submodule.Quotient.subsingleton_iff.mpr (eq_top_iff.mpr fun x _ ↦ h x.property))

private lemma isSimpleModule_quotient_of_covBy {A B : Submodule R Q} (hcov : A ⋖ B) :
    IsSimpleModule R (↥B ⧸ A.comap B.subtype) := by
  have hcov' : A.comap B.subtype ⋖ ⊤ := by
    refine ⟨lt_top_iff_ne_top.mpr fun htop ↦ hcov.ne (le_antisymm hcov.le fun x hx ↦
      show (⟨x, hx⟩ : ↥B) ∈ A.comap B.subtype by rw [htop]; trivial), fun N h1 h2 ↦ ?_⟩
    have h1' : A < N.map B.subtype := lt_of_le_of_ne
      (fun x hxA ↦ ⟨⟨x, hcov.le hxA⟩, h1.le hxA, rfl⟩)
      (fun heq ↦ h1.ne (le_antisymm h1.le fun x hxN ↦
        show x.val ∈ A by rw [heq]; exact ⟨x, hxN, rfl⟩))
    exact hcov.2 h1' (lt_of_le_of_ne (fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.property) fun heq ↦
      h2.ne (eq_top_iff.mpr fun x _ ↦ by
        obtain ⟨y, hyN, hyx⟩ : x.val ∈ N.map B.subtype := by rw [heq]; exact x.property
        exact Subtype.ext hyx ▸ hyN))
  exact (Submodule.Quotient.equiv _ _ (Submodule.topEquiv (R := R) (M := ↥B))
    (by ext x; simp)).isSimpleModule_iff.mp
    ((covBy_iff_quot_is_simple (le_top : A.comap B.subtype ≤ ⊤)).mp hcov')

end ColonSubmodule

section RegularAndColon

variable {R : Type*} [CommRing R] {Q : Type*} [CommRing Q] [Algebra R Q] [IsFractionRing R Q]

/-- A fractional ideal in `Q` is regular if and only if it contains a unit of `Q`. -/
theorem isRegular_iff_exists_isUnit {I : FractionalIdeal R⁰ Q} :
    IsRegular I ↔ ∃ x ∈ I, IsUnit x := by
  simp only [isRegular_def, mem_coeToSubmodule, IsFractionRing.nonZeroDivisors_eq_isUnit R Q,
    IsUnit.mem_submonoid_iff]

/-- `I : FractionalIdeal R⁰ Q` is regular iff `algebraMap R Q r ∈ I` for some `r ∈ R⁰`. -/
theorem isRegular_iff_exists_mem_nonZeroDivisors_base {I : FractionalIdeal R⁰ Q} :
    IsRegular I ↔ ∃ r ∈ R⁰, algebraMap R Q r ∈ I := by
  rw [isRegular_iff_exists_isUnit]
  refine ⟨fun ⟨x, hxI, hxu⟩ ↦ ?_, fun ⟨r, hr, hrI⟩ ↦
    ⟨algebraMap R Q r, hrI, IsLocalization.map_units Q ⟨r, hr⟩⟩⟩
  obtain ⟨⟨a, s⟩, hsx⟩ := IsLocalization.surj R⁰ x
  have haI : algebraMap R Q a ∈ I := by
    simpa only [mem_coeToSubmodule, Algebra.smul_def, mul_comm, hsx] using
      (I : Submodule R Q).smul_mem (s : R) hxI
  have hau : IsUnit (algebraMap R Q a) := hsx ▸ hxu.mul (IsLocalization.map_units Q s)
  refine ⟨a, mem_nonZeroDivisors_iff_right.mpr fun b hba ↦ IsFractionRing.injective R Q ?_, haI⟩
  rw [map_zero]; exact hau.mul_left_eq_zero.mp (by rw [← map_mul, hba, map_zero])

/-- The unit fractional ideal `1` is regular. -/
theorem isRegular_one : IsRegular (1 : FractionalIdeal R⁰ Q) :=
  isRegular_iff_exists_isUnit.mpr ⟨1, one_mem_one R⁰, isUnit_one⟩

/-- Over a nontrivial ring, the zero fractional ideal is not regular. -/
theorem not_isRegular_zero [Nontrivial R] : ¬ IsRegular (0 : FractionalIdeal R⁰ Q) := by
  rw [isRegular_iff_exists_isUnit]; rintro ⟨x, hx0, hxu⟩
  have : Nontrivial Q := (IsFractionRing.injective R Q).nontrivial
  exact not_isUnit_zero (((mem_zero_iff R⁰).mp hx0) ▸ hxu)

/-- An integral ideal `a` of `R` is regular as a fractional ideal if and only if `a` meets `R⁰`. -/
theorem isRegular_coeIdeal_iff (a : Ideal R) :
    IsRegular (a : FractionalIdeal R⁰ Q) ↔ ∃ r ∈ R⁰, r ∈ a := by
  rw [isRegular_iff_exists_mem_nonZeroDivisors_base]
  refine exists_congr fun r ↦ and_congr_right fun _ ↦ ?_
  rw [mem_coeIdeal]
  exact ⟨fun ⟨s, hsa, hsr⟩ ↦ IsFractionRing.injective R Q hsr ▸ hsa, fun hr ↦ ⟨r, hr, rfl⟩⟩

private lemma eq_of_coeIdeal_or_eq_top [IsLocalRing R] {K : FractionalIdeal R⁰ Q}
    (h1 : (IsLocalRing.maximalIdeal R : FractionalIdeal R⁰ Q) ≤ K) (h2 : K ≤ 1) :
    K = 1 ∨ K = (IsLocalRing.maximalIdeal R : FractionalIdeal R⁰ Q) := by
  obtain ⟨a, rfl⟩ := le_one_iff_exists_coeIdeal.mp h2
  by_cases hatop : a = ⊤
  · exact Or.inl (by rw [hatop, coeIdeal_top])
  · exact Or.inr (congrArg _ ((IsLocalRing.maximalIdeal.isMaximal R).eq_of_le hatop
      ((coeIdeal_le_coeIdeal Q).mp h1)).symm)

/-- A principal fractional ideal `spanSingleton R⁰ x` is regular if and only if `x ∈ Q⁰`. -/
theorem isRegular_spanSingleton_iff {x : Q} : IsRegular (spanSingleton R⁰ x) ↔ x ∈ Q⁰ := by
  rw [isRegular_iff_exists_isUnit, IsFractionRing.nonZeroDivisors_eq_isUnit R Q,
    IsUnit.mem_submonoid_iff]
  refine ⟨fun ⟨y, hy, hyu⟩ ↦ ?_, fun hx ↦ ⟨x, mem_spanSingleton_self R⁰ x, hx⟩⟩
  obtain ⟨r, rfl⟩ := (mem_spanSingleton R⁰).mp hy
  exact isUnit_of_mul_isUnit_right (Algebra.smul_def r x ▸ hyu)

/-- Scaling a regular fractional ideal by a unit of `Q` yields a regular fractional ideal. -/
theorem IsRegular.spanSingleton_mul {I : FractionalIdeal R⁰ Q} (hI : IsRegular I) (u : Qˣ) :
    IsRegular (spanSingleton R⁰ (u : Q) * I) :=
  (isRegular_spanSingleton_iff.mpr
    (by rw [IsFractionRing.nonZeroDivisors_eq_isUnit R Q]; exact u.isUnit)).mul hI

private lemma mem_spanSingleton_unit_mul_iff {I : FractionalIdeal R⁰ Q} (u : Qˣ) {x : Q} :
    x ∈ spanSingleton R⁰ (u : Q) * I ↔ (↑u⁻¹ : Q) * x ∈ I := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ by
    simpa [← mul_assoc] using mul_mem_mul (mem_spanSingleton_self R⁰ (u : Q)) hx⟩
  have hx' : x ∈ (spanSingleton R⁰ (u : Q) : Submodule R Q) * (I : Submodule R Q) := by
    rwa [← coeToSubmodule_mul]
  rw [coeToSubmodule_spanSingleton, Submodule.span_singleton_mul,
    Submodule.mem_smul_pointwise_iff_exists] at hx'
  obtain ⟨y, hyI, rfl⟩ := hx'; simpa [smul_eq_mul, ← mul_assoc] using hyI

/-- If `I` is a regular fractional ideal, then the colon submodule `(J :_Q I)` is fractional. -/
theorem isFractional_colonSubmodule {J I : FractionalIdeal R⁰ Q} (hI : IsRegular I) :
    IsFractional R⁰ (colonSubmodule (J : Submodule R Q) (I : Submodule R Q)) := by
  obtain ⟨r, hr, hrI⟩ := isRegular_iff_exists_mem_nonZeroDivisors_base.mp hI
  obtain ⟨d, hd, hJ⟩ := J.isFractional
  refine ⟨d * r, mul_mem hd hr, fun x hx ↦ ?_⟩
  convert hJ _ (hx _ hrI) using 1; simp only [Algebra.smul_def, map_mul]; ring

/-- The colon fractional ideal `colon J I hI = (J :_Q I)` for `I` regular. -/
@[expose] def colon (J I : FractionalIdeal R⁰ Q) (hI : IsRegular I) : FractionalIdeal R⁰ Q :=
  ⟨colonSubmodule (J : Submodule R Q) (I : Submodule R Q), isFractional_colonSubmodule hI⟩

theorem colon_def (J I : FractionalIdeal R⁰ Q) (hI : IsRegular I) :
    colon J I hI = ⟨colonSubmodule (J : Submodule R Q) (I : Submodule R Q),
      isFractional_colonSubmodule hI⟩ := rfl

@[simp, grind =] theorem coe_colon (J I : FractionalIdeal R⁰ Q) (hI : IsRegular I) :
    (colon J I hI : Submodule R Q) = colonSubmodule (J : Submodule R Q) (I : Submodule R Q) := rfl

@[grind =] theorem mem_colon_iff {J I : FractionalIdeal R⁰ Q} {hI : IsRegular I} {x : Q} :
    x ∈ colon J I hI ↔ ∀ y ∈ I, x * y ∈ J := Iff.rfl

private lemma colon_congr (J₁ J₂ I₁ I₂ : FractionalIdeal R⁰ Q) (hI₁ : IsRegular I₁)
    (hI₂ : IsRegular I₂) (hJ : J₁ = J₂) (hI : I₁ = I₂) :
    colon J₁ I₁ hI₁ = colon J₂ I₂ hI₂ := by subst hJ; subst hI; rfl

/-- The colon of two regular fractional ideals is regular. -/
theorem IsRegular.colon {J I : FractionalIdeal R⁰ Q} (hJ : IsRegular J) (hI : IsRegular I) :
    IsRegular (colon J I hI) := by
  rw [isRegular_iff_exists_mem_nonZeroDivisors_base]
  obtain ⟨r, hr, hrJ⟩ := isRegular_iff_exists_mem_nonZeroDivisors_base.mp hJ
  obtain ⟨d, hd, hIfrac⟩ := I.isFractional
  refine ⟨d * r, mul_mem hd hr, fun y hyI ↦ ?_⟩
  obtain ⟨s, hs⟩ := hIfrac y hyI
  have hmul : algebraMap R Q (d * r) * y = s • algebraMap R Q r := by
    rw [Algebra.smul_def, hs, Algebra.smul_def, map_mul]; ring
  exact hmul ▸ (J : Submodule R Q).smul_mem s hrJ

/-- Taking the colon by `1` leaves every fractional ideal unchanged. -/
@[simp] theorem colon_one (J : FractionalIdeal R⁰ Q) : colon J 1 isRegular_one = J := by
  ext x; refine ⟨fun h ↦ by simpa using h 1 (one_mem_one R⁰), fun hx y hy ↦ ?_⟩
  obtain ⟨r, rfl⟩ := (mem_one_iff R⁰).mp hy
  rw [mul_comm, ← Algebra.smul_def]; exact (J : Submodule R Q).smul_mem r hx

/-- Evaluation inequality `(J : I) * I ≤ J` for a regular fractional ideal `I`. -/
theorem mul_colon_le (J I : FractionalIdeal R⁰ Q) (hI : IsRegular I) : colon J I hI * I ≤ J := by
  rw [← coeToSubmodule_le_coeToSubmodule, coeToSubmodule_mul, Submodule.mul_le]
  exact fun _ hx _ hy ↦ hx _ hy

/-- Residuation adjunction `K ≤ colon J I hI ↔ K * I ≤ J` for a regular fractional ideal `I`. -/
theorem le_colon_iff {K J I : FractionalIdeal R⁰ Q} (hI : IsRegular I) :
    K ≤ colon J I hI ↔ K * I ≤ J :=
  ⟨fun h ↦ (mul_le_mul_of_nonneg_right h bot_le).trans (mul_colon_le J I hI),
   fun h _ hx _ hy ↦ h (mul_mem_mul hx hy)⟩

/-- The unit fractional ideal `1` is contained in `colon J J hJ`. -/
theorem one_le_colon_self {J : FractionalIdeal R⁰ Q} (hJ : IsRegular J) : 1 ≤ colon J J hJ :=
  (le_colon_iff hJ).mpr (by rw [one_mul])

/-- Submultiplicativity of colon composition: `(K : J) * (J : I) ≤ (K : I)`. -/
theorem colon_mul_colon_le {K J I : FractionalIdeal R⁰ Q} (hJ : IsRegular J) (hI : IsRegular I) :
    colon K J hJ * colon J I hI ≤ colon K I hI := by
  rw [le_colon_iff hI, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (mul_colon_le J I hI) bot_le).trans (mul_colon_le K J hJ)

/-- Double-colon inclusion `I ≤ colon J (colon J I hI) _` for regular fractional ideals `J, I`. -/
theorem le_colon_colon (J I : FractionalIdeal R⁰ Q) (hJ : IsRegular J) (hI : IsRegular I) :
    I ≤ colon J (colon J I hI) (hJ.colon hI) := by
  rw [le_colon_iff (hJ.colon hI), mul_comm]; exact mul_colon_le J I hI

/-- Contravariance of `colon J I` in the denominator `I`. -/
theorem colon_antitone_right (J : FractionalIdeal R⁰ Q) {I₁ I₂ : FractionalIdeal R⁰ Q}
    (hI₁ : IsRegular I₁) (hI₂ : IsRegular I₂) (h : I₁ ≤ I₂) :
    colon J I₂ hI₂ ≤ colon J I₁ hI₁ := fun _ hx y hy ↦ hx y (h hy)

/-- Covariance of `colon J I` in the numerator `J`. -/
theorem colon_mono_left {J₁ J₂ : FractionalIdeal R⁰ Q} (h : J₁ ≤ J₂) (I : FractionalIdeal R⁰ Q)
    (hI : IsRegular I) : colon J₁ I hI ≤ colon J₂ I hI := fun _ hx y hy ↦ h (hx y hy)

/-- Triple-colon stability `J : (J : (J : I)) = J : I` for regular fractional ideals `J, I`. -/
theorem colon_colon_colon (J I : FractionalIdeal R⁰ Q) (hJ : IsRegular J) (hI : IsRegular I) :
    colon J (colon J (colon J I hI) (hJ.colon hI)) (hJ.colon (hJ.colon hI)) = colon J I hI :=
  le_antisymm (colon_antitone_right J hI (hJ.colon (hJ.colon hI)) (le_colon_colon J I hJ hI))
    (le_colon_colon J (colon J I hI) hJ (hJ.colon hI))

/-- Currying identity `J : (I₁ * I₂) = (J : I₁) : I₂` for regular fractional ideals `I₁, I₂`. -/
theorem colon_mul (J I₁ I₂ : FractionalIdeal R⁰ Q) (hI₁ : IsRegular I₁) (hI₂ : IsRegular I₂) :
    colon J (I₁ * I₂) (hI₁.mul hI₂) = colon (colon J I₁ hI₁) I₂ hI₂ := by
  refine le_antisymm ?_ ?_
  · rw [le_colon_iff hI₂, le_colon_iff hI₁, mul_assoc, mul_comm I₂ I₁]
    exact mul_colon_le J (I₁ * I₂) (hI₁.mul hI₂)
  · rw [le_colon_iff (hI₁.mul hI₂), mul_comm I₁ I₂, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (mul_colon_le _ I₂ hI₂) bot_le).trans (mul_colon_le J I₁ hI₁)

/-- Scaling the denominator of a colon fractional ideal by a unit of `Q`. -/
theorem colon_spanSingleton_mul (J I : FractionalIdeal R⁰ Q) (hI : IsRegular I) (u : Qˣ) :
    colon J (spanSingleton R⁰ (u : Q) * I) (hI.spanSingleton_mul u) =
      spanSingleton R⁰ (↑u⁻¹ : Q) * colon J I hI := by
  ext x; rw [mem_colon_iff, mem_spanSingleton_unit_mul_iff u⁻¹, inv_inv, mem_colon_iff]
  refine ⟨fun hx y hyI ↦ ?_, fun hx z hz ↦ ?_⟩
  · have h := hx ((u : Q) * y) (mul_mem_mul (mem_spanSingleton_self R⁰ (u : Q)) hyI)
    rwa [mul_left_comm, ← mul_assoc] at h
  · have h := hx ((↑u⁻¹ : Q) * z) ((mem_spanSingleton_unit_mul_iff u).mp hz)
    have heq : (u : Q) * x * ((↑u⁻¹ : Q) * z) = x * z := by
      calc (u : Q) * x * ((↑u⁻¹ : Q) * z) = ((u : Q) * (↑u⁻¹ : Q)) * (x * z) := by ring
        _ = x * z := by simp
    rwa [heq] at h

/-- Scaling the numerator of a colon fractional ideal by a unit of `Q`. -/
theorem spanSingleton_mul_colon (J I : FractionalIdeal R⁰ Q) (hI : IsRegular I) (u : Qˣ) :
    colon (spanSingleton R⁰ (u : Q) * J) I hI = spanSingleton R⁰ (u : Q) * colon J I hI := by
  ext x; rw [mem_colon_iff, mem_spanSingleton_unit_mul_iff u, mem_colon_iff]
  exact forall₂_congr fun _ _ ↦ by rw [mem_spanSingleton_unit_mul_iff u, mul_assoc]

/-- **Natural `Hom`-identification of colon fractional ideals**: for fractional ideals `J, I` of
`R` in `Q` with `I` regular, multiplication induces `(J :_Q I) ≃ₗ[R] (I →ₗ[R] J)`. -/
@[expose] noncomputable def colonLinearEquivHom (J I : FractionalIdeal R⁰ Q) (hI : IsRegular I) :
    (colon J I hI : Submodule R Q) ≃ₗ[R] (I →ₗ[R] J) :=
  LinearEquiv.ofBijective
    ({ toFun := fun x ↦
        { toFun := fun y ↦ ⟨(x : Q) * (y : Q), x.property y.val y.property⟩
          map_add' := fun _ _ ↦ Subtype.ext (mul_add _ _ _)
          map_smul' := fun c y ↦ Subtype.ext (by
            change (x : Q) * (c • (y : Q)) = c • ((x : Q) * (y : Q)); rw [mul_smul_comm]) }
       map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (add_mul _ _ _)
       map_smul' := fun c x ↦ LinearMap.ext fun y ↦ Subtype.ext (by
         change (c • (x : Q)) * (y : Q) = c • ((x : Q) * (y : Q)); rw [smul_mul_assoc]) } :
      (colon J I hI : Submodule R Q) →ₗ[R] (I →ₗ[R] J))
    (by
      refine ⟨fun x₁ x₂ h ↦ Subtype.ext ?_, fun φ ↦ ?_⟩
      · obtain ⟨u, huI, hu⟩ := isRegular_iff_exists_isUnit.mp hI
        exact hu.mul_right_cancel (congrArg (fun f : I →ₗ[R] J ↦ (f ⟨u, huI⟩ : Q)) h)
      · obtain ⟨r, hr, hrI⟩ := isRegular_iff_exists_mem_nonZeroDivisors_base.mp hI
        let ur : Qˣ := (IsLocalization.map_units Q ⟨r, hr⟩).unit
        let x : Q := (↑ur⁻¹ : Q) * (φ ⟨algebraMap R Q r, hrI⟩ : Q)
        have hxy : ∀ y : I, x * (y : Q) = (φ y : Q) := fun y ↦ by
          obtain ⟨⟨a, s⟩, hsy⟩ := IsLocalization.surj R⁰ (y : Q)
          let yS : (I : Submodule R Q) := y; let rS : (I : Submodule R Q) := ⟨algebraMap R Q r, hrI⟩
          have heqI : r • (s : R) • yS = a • rS := Subtype.ext <| by
            simp only [SetLike.val_smul, Algebra.smul_def]; rw [← hsy]; ring
          have hφeq := congrArg (fun z : J ↦ (z : Q)) (congrArg φ heqI)
          simp only [map_smul, SetLike.val_smul, Algebra.smul_def] at hφeq
          have hcancel : algebraMap R Q r * (φ y : Q) =
              (y : Q) * (φ ⟨algebraMap R Q r, hrI⟩ : Q) :=
            (IsLocalization.map_units Q s).mul_left_cancel <| by
              calc algebraMap R Q s * (algebraMap R Q r * (φ y : Q))
                  = algebraMap R Q a * (φ ⟨algebraMap R Q r, hrI⟩ : Q) := by rw [← hφeq]; ring
                _ = algebraMap R Q s * ((y : Q) * (φ ⟨algebraMap R Q r, hrI⟩ : Q)) := by
                    rw [← hsy]; ring
          calc x * (y : Q)
              = (↑ur⁻¹ : Q) * ((y : Q) * (φ ⟨algebraMap R Q r, hrI⟩ : Q)) := by dsimp [x]; ring
            _ = (↑ur⁻¹ : Q) * ((ur : Q) * (φ y : Q)) := by rw [← hcancel]; rfl
            _ = (φ y : Q) := by rw [← mul_assoc, Units.inv_mul, one_mul]
        exact ⟨⟨x, fun y hy ↦ (hxy ⟨y, hy⟩).symm ▸ (φ ⟨y, hy⟩).property⟩,
          LinearMap.ext fun y ↦ Subtype.ext (hxy y)⟩)

@[grind =] theorem colonLinearEquivHom_apply (J I : FractionalIdeal R⁰ Q) (hI : IsRegular I)
    (x : (colon J I hI : Submodule R Q)) (y : I) :
    (colonLinearEquivHom J I hI x y : Q) = (x : Q) * (y : Q) := rfl

@[grind =] theorem colonLinearEquivHom_symm_mul (J I : FractionalIdeal R⁰ Q)
    (hI : IsRegular I) (φ : I →ₗ[R] J) (y : I) :
    ((colonLinearEquivHom J I hI).symm φ : Q) * (y : Q) = (φ y : Q) := by
  simpa only [colonLinearEquivHom_apply] using
    congrArg (fun f : I →ₗ[R] J ↦ (f y : Q)) ((colonLinearEquivHom J I hI).apply_symm_apply φ)

/-- Double-colon reflexivity `J : (J : I) = I` for canonical `J` and regular `I`. -/
theorem IsCanonical.colon_colon {J I : FractionalIdeal R⁰ Q} (hJ : IsCanonical J)
    (hI : IsRegular I) : colon J (colon J I hI) (hJ.isRegular.colon hI) = I :=
  coeToSubmodule_injective (hJ.2 I hI)

/-- Every canonical fractional ideal `J` has trivial multiplicator ideal `J : J = 1`. -/
theorem IsCanonical.colon_self {J : FractionalIdeal R⁰ Q} (hJ : IsCanonical J) :
    colon J J hJ.isRegular = 1 := by
  simpa only [colon_one] using hJ.colon_colon (I := 1) isRegular_one

/-- Scaling a canonical fractional ideal by a unit of `Q` preserves canonicity. -/
theorem IsCanonical.spanSingleton_mul {J : FractionalIdeal R⁰ Q} (hJ : IsCanonical J) (u : Qˣ) :
    IsCanonical (spanSingleton R⁰ (u : Q) * J) := by
  refine ⟨hJ.isRegular.spanSingleton_mul u, fun I hI ↦ congrArg coeToSubmodule (show
    colon (spanSingleton R⁰ (u : Q) * J) (colon (spanSingleton R⁰ (u : Q) * J) I hI)
      ((hJ.isRegular.spanSingleton_mul u).colon hI) = I from ?_)⟩
  have hreg := (hJ.isRegular.colon hI).spanSingleton_mul u
  rw [colon_congr _ _ _ _ ((hJ.isRegular.spanSingleton_mul u).colon hI) hreg rfl
    (spanSingleton_mul_colon J I hI u), spanSingleton_mul_colon _ _ hreg,
    colon_spanSingleton_mul _ _ (hJ.isRegular.colon hI), ← mul_assoc, ← map_mul, Units.mul_inv,
    map_one, one_mul, hJ.colon_colon hI]

/-- Scaling by a unit of `Q` preserves and reflects canonicity of fractional ideals. -/
theorem isCanonical_spanSingleton_mul_iff {J : FractionalIdeal R⁰ Q} (u : Qˣ) :
    IsCanonical (spanSingleton R⁰ (u : Q) * J) ↔ IsCanonical J :=
  ⟨fun h ↦ by simpa [← mul_assoc, ← map_mul] using h.spanSingleton_mul u⁻¹,
   fun h ↦ h.spanSingleton_mul u⟩

end RegularAndColon

section FiniteLengthAndJager

private lemma eq_of_add_eq_add_of_le {a b c d : ℕ∞} (hac : a ≤ c) (hbd : b ≤ d) (hc : c ≠ ⊤)
    (hd : d ≠ ⊤) (hsum : a + b = c + d) : a = c := by
  obtain ⟨na, rfl⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top hc hac)
  obtain ⟨nb, rfl⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top hd hbd)
  obtain ⟨nc, rfl⟩ := ENat.ne_top_iff_exists.mp hc
  obtain ⟨nd, rfl⟩ := ENat.ne_top_iff_exists.mp hd
  have := Nat.cast_le.mp hac; have := Nat.cast_le.mp hbd
  have : na + nb = nc + nd := by exact_mod_cast hsum
  exact congrArg Nat.cast (by omega)

private lemma eq_of_add_right_eq {a b m : ℕ∞} (ha : a ≠ ⊤) (hm : m ≠ ⊤) (hsum : a + m = b + m) :
    a = b := by
  obtain ⟨na, rfl⟩ := ENat.ne_top_iff_exists.mp ha
  obtain ⟨nm, rfl⟩ := ENat.ne_top_iff_exists.mp hm
  have hb : b ≠ ⊤ := fun htop ↦ by
    rw [htop, top_add] at hsum; exact ENat.natCast_ne_top (na + nm) (by exact_mod_cast hsum)
  obtain ⟨nb, rfl⟩ := ENat.ne_top_iff_exists.mp hb
  have : na + nm = nb + nm := by exact_mod_cast hsum
  exact congrArg Nat.cast (by omega)

variable {R : Type*} [CommRing R] {Q : Type*} [CommRing Q] [Algebra R Q] [IsFractionRing R Q]

/-- Over a 1-dimensional Noetherian Cohen–Macaulay local ring `R`, `𝔪` meets `R⁰`. -/
theorem exists_mem_maximalIdeal_nonZeroDivisors_of_isCohenMacaulay [IsLocalRing R]
    [TauCeti.Ring.IsCohenMacaulay R] (hdim : ringKrullDim R = 1) :
    ∃ x ∈ IsLocalRing.maximalIdeal R, x ∈ R⁰ := by
  have hCM : Module.IsCohenMacaulay R R :=
    TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mp inferInstance
  have hdepth : (IsLocalRing.depth (ModuleCat.of R R) : WithBot ℕ∞) = 1 := by
    rw [hCM.depth_eq, Module.supportDim_self_eq_ringKrullDim, hdim]
  have h1 : (1 : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of R R) :=
    WithBot.coe_le_coe.mp (show (1 : WithBot ℕ∞) ≤ _ by rw [hdepth])
  obtain ⟨x, hxm, hreg⟩ :=
    ((IsLocalRing.maximalIdeal R).one_le_depth_iff_exists_isSMulRegular (ModuleCat.of R R)).mp h1
  exact ⟨x, hxm, mem_nonZeroDivisors_iff_right.mpr fun y hy ↦ hreg (by simpa [mul_comm] using hy)⟩

/-- Over a 1-dimensional Noetherian Cohen–Macaulay local ring `R`, `𝔪` is regular in `Q`. -/
theorem isRegular_maximalIdeal_of_isCohenMacaulay [IsLocalRing R] [TauCeti.Ring.IsCohenMacaulay R]
    (hdim : ringKrullDim R = 1) :
    IsRegular (IsLocalRing.maximalIdeal R : FractionalIdeal R⁰ Q) :=
  let ⟨x, hxm, hx0⟩ := exists_mem_maximalIdeal_nonZeroDivisors_of_isCohenMacaulay hdim
  (isRegular_coeIdeal_iff _).mpr ⟨x, hx0, hxm⟩

private lemma exists_nonZeroDivisor_smul_le {I I' : FractionalIdeal R⁰ Q} (hI : IsRegular I) :
    ∃ r ∈ R⁰, ∀ y ∈ I', r • y ∈ I := by
  obtain ⟨a, ha0, haI⟩ := isRegular_iff_exists_mem_nonZeroDivisors_base.mp hI
  obtain ⟨d, hd0, hI'frac⟩ := I'.isFractional
  refine ⟨a * d, mul_mem ha0 hd0, fun y hyI' ↦ ?_⟩
  obtain ⟨s, hs⟩ := hI'frac y hyI'
  have hmul : (a * d) • y = s • algebraMap R Q a := by
    rw [mul_smul, ← hs, Algebra.smul_def, Algebra.smul_def, mul_comm]
  exact hmul ▸ (I : Submodule R Q).smul_mem s haI

/-- Over a Noetherian ring `R` of Krull dimension at most `1`, the quotient `I' ⧸ I` of any
inclusion `I ≤ I'` of fractional ideals with `I` regular has finite length. -/
theorem IsRegular.isFiniteLength_quotient_of_le [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
    {I I' : FractionalIdeal R⁰ Q} (hI : IsRegular I) (hle : I ≤ I') :
    IsFiniteLength R
      (↥(I' : Submodule R Q) ⧸ (I : Submodule R Q).comap (I' : Submodule R Q).subtype) := by
  have : FaithfulSMul R Q :=
    ⟨fun h ↦ IsFractionRing.injective R Q (by simpa [Algebra.smul_def] using h 1)⟩
  have : Module.Finite R I'.num := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian I'.num)
  have : Module.Finite R (I' : Submodule R Q) :=
    Module.Finite.equiv (_root_.FractionalIdeal.equivNumOfIsLocalization I').symm
  obtain ⟨r, hr0, hrI⟩ := exists_nonZeroDivisor_smul_le (I := I) (I' := I') hI
  have hmap : ((I : Submodule R Q).comap (I' : Submodule R Q).subtype).map
      (I' : Submodule R Q).subtype = (I : Submodule R Q) :=
    Submodule.map_comap_eq_self (by rwa [Submodule.range_subtype])
  refine TauCeti.isFiniteLength_of_nonZeroDivisor_mem_annihilator ?_ hr0
  rw [Module.mem_annihilator]; intro x; obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  have hry : r • y.val ∈ (I : Submodule R Q) := hrI y.val y.property
  rw [← hmap] at hry; obtain ⟨z, hz, hzy⟩ := hry
  exact (Subtype.ext hzy : z = r • y) ▸ hz

private lemma smul_submodule_eq_spanSingleton_mul (A : FractionalIdeal R⁰ Q) (r : R) :
    (A : Submodule R Q).map (LinearMap.lsmul R Q r) =
      ((spanSingleton R⁰ (algebraMap R Q r) * A : FractionalIdeal R⁰ Q) : Submodule R Q) := by
  ext x; rw [Submodule.mem_map, coeToSubmodule_mul, coeToSubmodule_spanSingleton,
    Submodule.span_singleton_mul, Submodule.mem_smul_pointwise_iff_exists]
  simp only [LinearMap.lsmul_apply, smul_eq_mul, Algebra.smul_def, mem_coeToSubmodule]

private lemma length_quotient_smul_eq_of_le [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
    {A B : FractionalIdeal R⁰ Q} (hA : IsRegular A) (hle : A ≤ B) {r : R} (hr : r ∈ R⁰) :
    Module.length R
        (↥(A : Submodule R Q) ⧸ LinearMap.range (LinearMap.lsmul R ↥(A : Submodule R Q) r)) =
      Module.length R
        (↥(B : Submodule R Q) ⧸ LinearMap.range (LinearMap.lsmul R ↥(B : Submodule R Q) r)) := by
  let φ : Q →ₗ[R] Q := LinearMap.lsmul R Q r
  have hφinj : Function.Injective φ := fun x y hxy ↦
    (IsLocalization.map_units Q ⟨r, hr⟩).mul_left_cancel (by simpa [φ, Algebra.smul_def] using hxy)
  let rA : Submodule R Q := (A : Submodule R Q).map φ
  let rB : Submodule R Q := (B : Submodule R Q).map φ
  have hrA : rA ≤ (A : Submodule R Q) :=
    fun _ ⟨a, ha, ha'⟩ ↦ ha' ▸ (A : Submodule R Q).smul_mem r ha
  have hrB : rB ≤ (B : Submodule R Q) :=
    fun _ ⟨b, hb, hb'⟩ ↦ hb' ▸ (B : Submodule R Q).smul_mem r hb
  have hmap : Module.length R (↥rB ⧸ rA.comap rB.subtype) = lenFrac A B := by
    let eB := Submodule.equivMapOfInjective φ hφinj (B : Submodule R Q)
    exact (Submodule.Quotient.equiv _ _ eB (by
      ext ⟨y, hy⟩; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, eB, rA]
      exact ⟨fun ⟨a, haA, hay⟩ ↦ ⟨a.val, haA, congrArg Subtype.val hay⟩,
        fun ⟨a, haA, hay⟩ ↦ ⟨⟨a, hle haA⟩, haA, Subtype.ext hay⟩⟩)).length_eq.symm
  have hAfin : Module.length R (↥(A : Submodule R Q) ⧸ rA.comap (A : Submodule R Q).subtype) ≠ ⊤ :=
    let ur : Qˣ := (IsLocalization.map_units Q ⟨r, hr⟩).unit
    let rAf : FractionalIdeal R⁰ Q := spanSingleton R⁰ (ur : Q) * A
    have hrAf_eq : (rAf : Submodule R Q) = rA := (smul_submodule_eq_spanSingleton_mul A r).symm
    (Submodule.quotEquivOfEq _ _ (congrArg (Submodule.comap (A : Submodule R Q).subtype)
      hrAf_eq)).length_eq ▸ Module.length_ne_top_iff.mpr
      ((hA.spanSingleton_mul ur).isFiniteLength_quotient_of_le fun _ hx ↦ hrA (hrAf_eq ▸ hx))
  have heq := eq_of_add_right_eq hAfin
    (Module.length_ne_top_iff.mpr (hA.isFiniteLength_quotient_of_le hle))
    ((length_quotient_chain hrA hle).symm.trans ((length_quotient_chain
      (Submodule.map_mono (f := φ) hle) hrB).trans (by rw [hmap, add_comm]; rfl)))
  exact (Submodule.quotEquivOfEq _ _ (TauCeti.comap_subtype_map_lsmul (A : Submodule R Q)
    r)).length_eq.symm.trans (heq.trans (Submodule.quotEquivOfEq _ _
    (TauCeti.comap_subtype_map_lsmul (B : Submodule R Q) r)).length_eq)

/-- **Uniform principal-scaling length**: over a Noetherian ring `R` of Krull dimension at most
`1`, any two regular fractional ideals `A, B` and any `r ∈ R⁰` satisfy
`ℓ_R(A / r A) = ℓ_R(B / r B)`. -/
theorem length_quotient_smul_eq [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
    {A B : FractionalIdeal R⁰ Q} (hA : IsRegular A) (hB : IsRegular B) {r : R} (hr : r ∈ R⁰) :
    Module.length R
        (↥(A : Submodule R Q) ⧸ LinearMap.range (LinearMap.lsmul R ↥(A : Submodule R Q) r)) =
      Module.length R
        (↥(B : Submodule R Q) ⧸ LinearMap.range (LinearMap.lsmul R ↥(B : Submodule R Q) r)) :=
  (length_quotient_smul_eq_of_le hA le_sup_left hr).trans
    (length_quotient_smul_eq_of_le hB le_sup_right hr).symm

private lemma length_colon_le_of_covBy [IsLocalRing R]
    {J I I' : FractionalIdeal R⁰ Q} (hI : IsRegular I) (hI' : IsRegular I')
    (hM : IsRegular (IsLocalRing.maximalIdeal R : FractionalIdeal R⁰ Q))
    (hcov : (I : Submodule R Q) ⋖ (I' : Submodule R Q)) :
    lenFrac (colon J I' hI') (colon J I hI) ≤
      lenFrac J (colon J (IsLocalRing.maximalIdeal R : FractionalIdeal R⁰ Q) hM) := by
  let p := (I : Submodule R Q).comap (I' : Submodule R Q).subtype
  obtain ⟨z, hzI', hzI⟩ := exists_mem_notMem_of_lt hcov.lt
  let qz : ↥(I' : Submodule R Q) ⧸ p := Submodule.Quotient.mk ⟨z, hzI'⟩
  have hqz_ne : qz ≠ 0 := fun h0 ↦ hzI ((Submodule.Quotient.mk_eq_zero p).mp h0)
  let ψ : R →ₗ[R] (↥(I' : Submodule R Q) ⧸ p) := LinearMap.toSpanSingleton R _ qz
  have hsimple := isSimpleModule_quotient_of_covBy hcov
  have hψ_surj : Function.Surjective ψ := LinearMap.range_eq_top.mp <|
    (IsSimpleOrder.eq_bot_or_eq_top (LinearMap.range ψ)).resolve_left fun hbot ↦ hqz_ne <| by
      have : qz ∈ LinearMap.range ψ := ⟨1, by simp [ψ]⟩; rwa [hbot] at this
  have hker_eq : LinearMap.ker ψ = IsLocalRing.maximalIdeal R :=
    IsLocalRing.eq_maximalIdeal <| Ideal.isMaximal_def.mpr <| isSimpleModule_iff_isCoatom.mp <|
      (LinearMap.quotKerEquivOfSurjective ψ hψ_surj).isSimpleModule_iff.mpr hsimple
  have hm_z : ∀ m ∈ IsLocalRing.maximalIdeal R, algebraMap R Q m * z ∈ I := fun m hm ↦ by
    have h0 : ψ m = 0 := by rwa [← LinearMap.mem_ker, hker_eq]
    have h1 : (Submodule.Quotient.mk (m • (⟨z, hzI'⟩ : ↥(I' : Submodule R Q))) :
        ↥(I' : Submodule R Q) ⧸ p) = 0 := by rw [Submodule.Quotient.mk_smul]; simpa [ψ, qz] using h0
    simpa only [p, Submodule.mem_comap, Submodule.coe_subtype, SetLike.val_smul,
      mem_coeToSubmodule, Algebra.smul_def] using (Submodule.Quotient.mk_eq_zero p).mp h1
  have hI'_eq : ∀ y ∈ I', ∃ r : R, y - algebraMap R Q r * z ∈ I := fun y hyI' ↦ by
    obtain ⟨r, hr⟩ := hψ_surj (Submodule.Quotient.mk ⟨y, hyI'⟩)
    have h0 : (Submodule.Quotient.mk (⟨y, hyI'⟩ - r • (⟨z, hzI'⟩ : ↥(I' : Submodule R Q))) :
        ↥(I' : Submodule R Q) ⧸ p) = 0 := by
      rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, sub_eq_zero]; exact hr.symm
    exact ⟨r, by simpa only [p, Submodule.mem_comap, Submodule.coe_subtype,
      AddSubgroupClass.coe_sub, SetLike.val_smul, mem_coeToSubmodule, Algebra.smul_def] using
      (Submodule.Quotient.mk_eq_zero p).mp h0⟩
  let Jm : Submodule R Q :=
    (colon J (IsLocalRing.maximalIdeal R : FractionalIdeal R⁰ Q) hM : Submodule R Q)
  let qJm : Submodule R ↥Jm := (J : Submodule R Q).comap Jm.subtype
  let f : ↥(colon J I hI : Submodule R Q) →ₗ[R] (↥Jm ⧸ qJm) := qJm.mkQ.comp
    ({ toFun := fun x ↦ ⟨(x : Q) * z, fun y hy ↦ by
         obtain ⟨m, hm, rfl⟩ := (mem_coeIdeal R⁰).mp hy
         rw [mul_assoc, mul_comm z]; exact x.property _ (hm_z m hm)⟩
       map_add' := fun _ _ ↦ Subtype.ext (add_mul _ _ _)
       map_smul' := fun c x ↦ Subtype.ext (by
         change (c • (x : Q)) * z = c • ((x : Q) * z); rw [smul_mul_assoc]) } :
      ↥(colon J I hI : Submodule R Q) →ₗ[R] ↥Jm)
  have hker_f : LinearMap.ker f =
      (colon J I' hI' : Submodule R Q).comap (colon J I hI : Submodule R Q).subtype := by
    ext ⟨x, hx⟩
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, mem_coeToSubmodule,
      mem_colon_iff, f, qJm, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨fun hxz y hyI' ↦ ?_, fun hx' ↦ hx' z hzI'⟩
    obtain ⟨r, hry⟩ := hI'_eq y hyI'
    have h2 : x * (algebraMap R Q r * z) ∈ J := by
      simpa [Algebra.smul_def, mul_left_comm] using (J : Submodule R Q).smul_mem r hxz
    simpa [mul_sub] using (J : Submodule R Q).add_mem (hx _ hry) h2
  exact Module.length_le_of_injective (Submodule.liftQ _ f hker_f.ge) <|
    LinearMap.ker_eq_bot.mp (by rw [Submodule.ker_liftQ, hker_f, Submodule.mkQ_map_self])

private lemma length_colon_le_of_length_le_one [IsLocalRing R] [IsNoetherianRing R]
    [Ring.KrullDimLE 1 R] {J : FractionalIdeal R⁰ Q}
    (hM : IsRegular (IsLocalRing.maximalIdeal R : FractionalIdeal R⁰ Q))
    (hmu : lenFrac J (colon J (IsLocalRing.maximalIdeal R : FractionalIdeal R⁰ Q) hM) ≤ 1)
    {I I' : FractionalIdeal R⁰ Q} (hI : IsRegular I) (hI' : IsRegular I') (hle : I ≤ I') :
    lenFrac (colon J I' hI') (colon J I hI) ≤ lenFrac I I' := by
  have hfin := hI.isFiniteLength_quotient_of_le hle
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (Module.length_ne_top_iff.mpr hfin)
  induction n generalizing I I' with
  | zero =>
    have heq : I = I' := eq_of_lenFrac_eq_zero hle (by simpa [lenFrac] using hn.symm)
    subst heq; rw [lenFrac_eq_zero_of_ge le_rfl]; exact bot_le
  | succ k ih =>
    let p := (I : Submodule R Q).comap (I' : Submodule R Q).subtype
    obtain ⟨s, hs0, hst⟩ := isFiniteLength_iff_exists_compositionSeries.mp hfin
    have hlen_s : s.length = k + 1 :=
      Nat.cast_injective ((Module.length_compositionSeries s hs0 hst).trans hn.symm)
    let kIdx : Fin s.length := ⟨k, by omega⟩
    let prevIdx : Fin (s.length + 1) := kIdx.castSucc
    have hcov_s : s prevIdx ⋖ ⊤ :=
      (show s kIdx.succ = ⊤ by
        rw [show kIdx.succ = Fin.last s.length from Fin.ext hlen_s.symm]; exact hst) ▸ s.step kIdx
    let Ksub : Submodule R Q := ((s prevIdx).comap p.mkQ).map (I' : Submodule R Q).subtype
    have hI_le_K : (I : Submodule R Q) ≤ Ksub := fun x hxI ↦ ⟨⟨x, hle hxI⟩, by
      change (Submodule.Quotient.mk (⟨x, hle hxI⟩ : ↥(I' : Submodule R Q)) :
        ↥(I' : Submodule R Q) ⧸ p) ∈ s prevIdx
      rw [(Submodule.Quotient.mk_eq_zero p).mpr hxI]; exact (s prevIdx).zero_mem, rfl⟩
    have hK_le_I' : Ksub ≤ (I' : Submodule R Q) := fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.property
    let K : FractionalIdeal R⁰ Q := ⟨Ksub, isFractional_of_le hK_le_I'⟩
    have hK_reg : IsRegular K := hI.mono hI_le_K
    have hcov_K : (K : Submodule R Q) ⋖ (I' : Submodule R Q) := by
      refine ⟨lt_of_le_of_ne hK_le_I' fun heq ↦ hcov_s.ne (eq_top_iff.mpr fun q _ ↦ ?_),
        fun L hKL hLI' ↦ ?_⟩
      · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        obtain ⟨y, hy, hyx⟩ : x.val ∈ (K : Submodule R Q) := by rw [heq]; exact x.property
        exact Subtype.ext hyx ▸ hy
      · let Lq : Submodule R (↥(I' : Submodule R Q) ⧸ p) :=
          (L.comap (I' : Submodule R Q).subtype).map p.mkQ
        have hs_lt : s prevIdx < Lq := lt_of_le_of_ne
          (fun q hq ↦ by obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
                         exact ⟨x, hKL.le ⟨x, hq, rfl⟩, rfl⟩)
          (fun heq ↦ hKL.ne (le_antisymm hKL.le fun x hxL ↦
            ⟨⟨x, hLI'.le hxL⟩, heq ▸ ⟨⟨x, hLI'.le hxL⟩, hxL, rfl⟩, rfl⟩))
        refine hcov_s.2 hs_lt (lt_top_iff_ne_top.mpr fun htop ↦ hLI'.ne <|
          le_antisymm hLI'.le fun x hxI' ↦ ?_)
        obtain ⟨y, hyL, hyx⟩ : (Submodule.Quotient.mk ⟨x, hxI'⟩ :
            ↥(I' : Submodule R Q) ⧸ p) ∈ Lq := by rw [htop]; trivial
        have h0 : (Submodule.Quotient.mk (⟨x, hxI'⟩ - y) : ↥(I' : Submodule R Q) ⧸ p) = 0 := by
          rw [Submodule.Quotient.mk_sub, sub_eq_zero]; exact hyx.symm
        simpa using L.add_mem hyL (hKL.le (hI_le_K ((Submodule.Quotient.mk_eq_zero p).mp h0)))
    have hstep_len : lenFrac K I' = 1 :=
      Module.length_eq_one_iff.mpr (isSimpleModule_quotient_of_covBy hcov_K)
    have hfil_I := lenFrac_chain (A := I) (B := K) (C := I') hI_le_K hK_le_I'
    have hK_len : (k : ℕ∞) = lenFrac I K :=
      eq_of_add_right_eq (m := 1) (ENat.natCast_ne_top k) ENat.one_ne_top
        (by change ↑(k + 1) = lenFrac I K + 1; rw [← hstep_len, ← hfil_I]; exact hn)
    rw [lenFrac_chain (colon_antitone_right J hK_reg hI' hK_le_I')
      (colon_antitone_right J hI hK_reg hI_le_K), hfil_I, add_comm]
    exact add_le_add
      (ih hI hK_reg hI_le_K (hI.isFiniteLength_quotient_of_le (I' := K) hI_le_K) hK_len)
      (hstep_len.symm ▸ (length_colon_le_of_covBy hK_reg hI' hM hcov_K).trans hmu)

private lemma length_colon_eq_of_length_le_one [IsLocalRing R] [IsNoetherianRing R]
    [Ring.KrullDimLE 1 R] {J : FractionalIdeal R⁰ Q} (hJ : IsRegular J)
    (hM : IsRegular (IsLocalRing.maximalIdeal R : FractionalIdeal R⁰ Q))
    (hmu : lenFrac J (colon J (IsLocalRing.maximalIdeal R : FractionalIdeal R⁰ Q) hM) ≤ 1)
    {I I' : FractionalIdeal R⁰ Q} (hI : IsRegular I) (hI' : IsRegular I') (hle : I ≤ I') :
    lenFrac (colon J I' hI') (colon J I hI) = lenFrac I I' := by
  obtain ⟨r, hr0, hrI⟩ := exists_nonZeroDivisor_smul_le (I := I) (I' := I') hI
  let ur : Qˣ := (IsLocalization.map_units Q ⟨r, hr0⟩).unit
  let rI' : FractionalIdeal R⁰ Q := spanSingleton R⁰ (ur : Q) * I'
  have hrI'_reg : IsRegular rI' := hI'.spanSingleton_mul ur
  have hrI'_le_I : rI' ≤ I := fun x hx ↦ by
    have hmul := hrI ((↑ur⁻¹ : Q) * x) ((mem_spanSingleton_unit_mul_iff ur).mp hx)
    have heq : r • ((↑ur⁻¹ : Q) * x) = x := by
      rw [Algebra.smul_def]; change (ur : Q) * ((↑ur⁻¹ : Q) * x) = x; simp [← mul_assoc]
    rwa [heq] at hmul
  have hI'_smul : lenFrac rI' I' = Module.length R
      (↥(I' : Submodule R Q) ⧸ LinearMap.range (LinearMap.lsmul R ↥(I' : Submodule R Q) r)) :=
    (Submodule.quotEquivOfEq _ _ (by
      rw [show (rI' : Submodule R Q) = (I' : Submodule R Q).map (LinearMap.lsmul R Q r) from
        (smul_submodule_eq_spanSingleton_mul I' r).symm]
      exact TauCeti.comap_subtype_map_lsmul _ r)).length_eq
  have hJ'_smul : lenFrac (colon J I' hI') (colon J rI' hrI'_reg) =
      Module.length R (↥(colon J I' hI' : Submodule R Q) ⧸
        LinearMap.range (LinearMap.lsmul R ↥(colon J I' hI' : Submodule R Q) r)) := by
    have hcol_eq := colon_spanSingleton_mul J I' hI' ur
    let e : ↥(colon J rI' hrI'_reg : Submodule R Q) ≃ₗ[R]
        ↥(colon J I' hI' : Submodule R Q) :=
      { toFun := fun x ↦ ⟨(ur : Q) * (x : Q), by
          have hx : (x : Q) ∈ spanSingleton R⁰ (↑ur⁻¹ : Q) * colon J I' hI' := hcol_eq ▸ x.property
          change (ur : Q) * (x : Q) ∈ colon J I' hI'
          simpa only [inv_inv] using (mem_spanSingleton_unit_mul_iff ur⁻¹).mp hx⟩
        invFun := fun y ↦ ⟨(↑ur⁻¹ : Q) * (y : Q), by
          change (↑ur⁻¹ : Q) * (y : Q) ∈ colon J rI' hrI'_reg
          rw [hcol_eq, mem_spanSingleton_unit_mul_iff ur⁻¹, inv_inv, ← mul_assoc, Units.mul_inv,
            one_mul]; exact y.property⟩
        left_inv := fun _ ↦ Subtype.ext (by simp [← mul_assoc])
        right_inv := fun _ ↦ Subtype.ext (by simp [← mul_assoc])
        map_add' := fun _ _ ↦ Subtype.ext (mul_add _ _ _)
        map_smul' := fun c x ↦ Subtype.ext (by
          change (ur : Q) * (c • (x : Q)) = c • ((ur : Q) * (x : Q)); rw [mul_smul_comm]) }
    exact (Submodule.Quotient.equiv _ _ e (by
      ext y; exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨⟨x.val, hx⟩, Subtype.ext
          ((Algebra.smul_def r x.val).trans (congrArg Subtype.val hxy))⟩,
        fun ⟨z, hzy⟩ ↦ ⟨⟨z.val, (colon_antitone_right J hrI'_reg hI'
            (hrI'_le_I.trans hle)) z.property⟩,
          z.property, Subtype.ext ((Algebra.smul_def r z.val).symm.trans
              (congrArg Subtype.val hzy))⟩⟩)
      ).length_eq
  exact eq_of_add_eq_add_of_le (length_colon_le_of_length_le_one hM hmu hI hI' hle)
    (length_colon_le_of_length_le_one hM hmu hrI'_reg hI hrI'_le_I)
    (Module.length_ne_top_iff.mpr (hI.isFiniteLength_quotient_of_le hle))
    (Module.length_ne_top_iff.mpr (hrI'_reg.isFiniteLength_quotient_of_le hrI'_le_I)) (by
      rw [← lenFrac_chain (colon_antitone_right J hI hI' hle)
          (colon_antitone_right J hrI'_reg hI hrI'_le_I), hJ'_smul,
        length_quotient_smul_eq (hJ.colon hI') hI' hr0, ← hI'_smul, lenFrac_chain hrI'_le_I hle,
        add_comm])

/-- **Jäger's socle-length-one criterion**: over a one-dimensional Noetherian Cohen–Macaulay local
ring `(R, 𝔪)`, a regular fractional ideal `J` is canonical if and only if
`ℓ_R((J :_Q 𝔪) / J) = 1`. -/
theorem isCanonical_iff_length_colon_maximalIdeal_eq_one [IsLocalRing R]
    [TauCeti.Ring.IsCohenMacaulay R] (hdim : ringKrullDim R = 1)
    {J : FractionalIdeal R⁰ Q} (hJ : IsRegular J)
    (hM : IsRegular (IsLocalRing.maximalIdeal R : FractionalIdeal R⁰ Q)) :
    IsCanonical J ↔
      Module.length R (↥(colon J (IsLocalRing.maximalIdeal R : FractionalIdeal R⁰ Q) hM :
          Submodule R Q) ⧸ (J : Submodule R Q).comap
          (colon J (IsLocalRing.maximalIdeal R : FractionalIdeal R⁰ Q) hM :
            Submodule R Q).subtype) = 1 := by
  have : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr hdim.le
  set mF : FractionalIdeal R⁰ Q := (IsLocalRing.maximalIdeal R : FractionalIdeal R⁰ Q)
  have hJ_le : J ≤ colon J mF hM := by
    simpa only [colon_one] using colon_antitone_right J hM isRegular_one (coeIdeal_le_one : mF ≤ 1)
  refine ⟨fun hcan ↦ ?_, fun hlen1 ↦ ⟨hJ, fun I hI ↦ ?_⟩⟩
  · have hne : J ≠ colon J mF hM := fun heq ↦ by
      have hcc := hcan.colon_colon hM
      rw [colon_congr J J _ _ (hJ.colon hM) hJ rfl heq.symm, hcan.colon_self] at hcc
      exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (eq_top_iff.mpr
        ((coeIdeal_le_coeIdeal Q).mp
          (show ((⊤ : Ideal R) : FractionalIdeal R⁰ Q) ≤ _ by rw [coeIdeal_top, hcc])))
    refine Module.length_eq_one_iff.mpr (isSimpleModule_quotient_of_covBy
      ⟨lt_of_le_of_ne hJ_le (fun h ↦ hne (coeToSubmodule_injective h)), fun L hJL hLm ↦ ?_⟩)
    let Lf : FractionalIdeal R⁰ Q := ⟨L, isFractional_of_le hLm.le⟩
    have hLf_reg : IsRegular Lf := hJ.mono hJL.le
    rcases eq_of_coeIdeal_or_eq_top
      (by simpa only [hcan.colon_colon hM] using
            colon_antitone_right J hLf_reg (hJ.colon hM) hLm.le)
      (by simpa only [hcan.colon_self] using colon_antitone_right J hJ hLf_reg hJL.le)
      with hJLf | hJLf
    · exact hJL.ne (congrArg coeToSubmodule ((hcan.colon_colon hLf_reg).symm.trans
        ((colon_congr J J _ 1 (hJ.colon hLf_reg) isRegular_one rfl hJLf).trans (colon_one J)))).symm
    · exact hLm.ne (congrArg coeToSubmodule ((hcan.colon_colon hLf_reg).symm.trans
        (colon_congr J J _ mF (hJ.colon hLf_reg) hM rfl hJLf)))
  · have hduality := length_colon_eq_of_length_le_one hJ hM hlen1.le hI (hJ.colon (hJ.colon hI))
      (le_colon_colon J I hJ hI)
    exact (congrArg coeToSubmodule (eq_of_lenFrac_eq_zero (le_colon_colon J I hJ hI)
      (hduality.symm.trans (lenFrac_eq_zero_of_ge (colon_colon_colon J I hJ hI).ge)))).symm

/-- **Jäger's length duality**: over a 1-dimensional Noetherian Cohen–Macaulay local ring `R`,
canonical `J` satisfies `ℓ_R((J : I) / (J : I')) = ℓ_R(I' / I)` for regular `I ≤ I'`. -/
theorem IsCanonical.length_colon_eq [IsLocalRing R] [TauCeti.Ring.IsCohenMacaulay R]
    (hdim : ringKrullDim R = 1) {J : FractionalIdeal R⁰ Q} (hJ : IsCanonical J)
    {I I' : FractionalIdeal R⁰ Q} (hI : IsRegular I) (hI' : IsRegular I') (hle : I ≤ I') :
    Module.length R (↥(colon J I hI : Submodule R Q) ⧸
        (colon J I' hI' : Submodule R Q).comap (colon J I hI : Submodule R Q).subtype) =
      Module.length R
        (↥(I' : Submodule R Q) ⧸ (I : Submodule R Q).comap (I' : Submodule R Q).subtype) := by
  have : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr hdim.le
  have hM := isRegular_maximalIdeal_of_isCohenMacaulay (Q := Q) hdim
  exact length_colon_eq_of_length_le_one hJ.isRegular hM
    ((isCanonical_iff_length_colon_maximalIdeal_eq_one hdim hJ.isRegular hM).mp hJ).le hI hI' hle

/-- **Unit uniqueness of canonical fractional ideals**: over a 1-dimensional Noetherian
Cohen–Macaulay local ring `R`, any two canonical fractional ideals satisfy `J₂ = u J₁`. -/
theorem IsCanonical.exists_unit_mul_eq [IsLocalRing R] [TauCeti.Ring.IsCohenMacaulay R]
    (hdim : ringKrullDim R = 1) {J₁ J₂ : FractionalIdeal R⁰ Q}
    (hJ₁ : IsCanonical J₁) (hJ₂ : IsCanonical J₂) :
    ∃ u : Qˣ, J₂ = spanSingleton R⁰ (u : Q) * J₁ := by
  set A : FractionalIdeal R⁰ Q := colon J₂ J₁ hJ₁.isRegular
  set B : FractionalIdeal R⁰ Q := colon J₁ J₂ hJ₂.isRegular
  have hA : IsRegular A := hJ₂.isRegular.colon hJ₁.isRegular
  have hB : IsRegular B := hJ₁.isRegular.colon hJ₂.isRegular
  have hAB_le : A * B ≤ 1 :=
    (colon_mul_colon_le hJ₁.isRegular hJ₂.isRegular).trans hJ₂.colon_self.le
  obtain ⟨c, hc⟩ := le_one_iff_exists_coeIdeal.mp hAB_le
  have hc_top : c = ⊤ := by
    by_contra hct
    have hM := isRegular_maximalIdeal_of_isCohenMacaulay (Q := Q) hdim
    have hAB_le_m : A * B ≤ (IsLocalRing.maximalIdeal R : FractionalIdeal R⁰ Q) :=
      hc ▸ (coeIdeal_le_coeIdeal Q).mpr (IsLocalRing.le_maximalIdeal hct)
    have hcol_le : colon J₂ (IsLocalRing.maximalIdeal R : FractionalIdeal R⁰ Q) hM ≤ J₂ := by
      have hle' := colon_antitone_right J₂ (hA.mul hB) hM hAB_le_m
      rwa [colon_mul J₂ A B hA hB,
        colon_congr (colon J₂ A hA) J₁ B B hB hB (hJ₂.colon_colon hJ₁.isRegular) rfl,
        hJ₁.colon_colon hJ₂.isRegular] at hle'
    exact zero_ne_one ((lenFrac_eq_zero_of_ge hcol_le).symm.trans
      ((isCanonical_iff_length_colon_maximalIdeal_eq_one hdim hJ₂.isRegular hM).mp hJ₂))
  have hAB_eq : A * B = 1 := by rw [← hc, hc_top, coeIdeal_top]
  have hex : ∃ a ∈ A, ∃ b ∈ B, ∃ r : R, IsUnit r ∧ algebraMap R Q r = a * b := by
    by_contra hnone; push Not at hnone
    have hle_m : A * B ≤ (IsLocalRing.maximalIdeal R : FractionalIdeal R⁰ Q) := by
      rw [← coeToSubmodule_le_coeToSubmodule, coeToSubmodule_mul]
      exact Submodule.mul_le.mpr fun a ha b hb ↦ by
        obtain ⟨r, hr⟩ := (mem_one_iff R⁰).mp (hAB_le (mul_mem_mul ha hb))
        exact hr ▸ mem_coeIdeal_of_mem R⁰ (by
          by_contra hrm; exact hnone a ha b hb r (IsLocalRing.notMem_maximalIdeal.mp hrm) hr)
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (eq_top_iff.mpr
      ((coeIdeal_le_coeIdeal Q).mp
        (show ((⊤ : Ideal R) : FractionalIdeal R⁰ Q) ≤ _ by rwa [coeIdeal_top, ← hAB_eq])))
  obtain ⟨a, haA, b, hbB, r, hru, hrab⟩ := hex
  obtain ⟨u, rfl⟩ := isUnit_of_mul_isUnit_left (hrab ▸ hru.map (algebraMap R Q))
  obtain ⟨ur, rfl⟩ := hru
  refine ⟨u, le_antisymm ?_ ((le_colon_iff hJ₁.isRegular).mp (spanSingleton_le_iff_mem.mpr haA))⟩
  intro y hyJ₂; rw [mem_spanSingleton_unit_mul_iff u]
  have heq : (↑ur⁻¹ : R) • (b * y) = (↑u⁻¹ : Q) * y := by
    rw [Algebra.smul_def]; apply u.isUnit.mul_left_cancel
    calc (u : Q) * (algebraMap R Q (↑ur⁻¹ : R) * (b * y))
        = algebraMap R Q (↑ur⁻¹ : R) * (((u : Q) * b) * y) := by ring
      _ = (algebraMap R Q (↑ur⁻¹ : R) * algebraMap R Q (ur : R)) * y := by rw [← hrab]; ring
      _ = (u : Q) * ((↑u⁻¹ : Q) * y) := by
          rw [← map_mul, Units.inv_mul, map_one, ← mul_assoc, Units.mul_inv]
  exact heq ▸ (J₁ : Submodule R Q).smul_mem (↑ur⁻¹ : R) (hbB y hyJ₂)

/-- **Gorenstein equivalence**: over a 1-dimensional Noetherian Cohen–Macaulay local ring `R`,
`IsCanonical (1 : FractionalIdeal R⁰ Q) ↔ TauCeti.IsIwanagaGorenstein R`. -/
theorem isCanonical_one_iff_isIwanagaGorenstein [IsLocalRing R] [TauCeti.Ring.IsCohenMacaulay R]
    (hdim : ringKrullDim R = 1) :
    IsCanonical (1 : FractionalIdeal R⁰ Q) ↔ TauCeti.IsIwanagaGorenstein R := by
  have : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr hdim.le
  obtain ⟨x, hxm, hx0⟩ := exists_mem_maximalIdeal_nonZeroDivisors_of_isCohenMacaulay hdim
  have hx_reg : IsSMulRegular R x := fun a b hab ↦ sub_eq_zero.mp <|
    (mem_nonZeroDivisors_iff_left.mp hx0) (a - b) (by simpa [mul_sub] using sub_eq_zero.mpr hab)
  have hM : IsRegular (IsLocalRing.maximalIdeal R : FractionalIdeal R⁰ Q) :=
    (isRegular_coeIdeal_iff (IsLocalRing.maximalIdeal R)).mpr ⟨x, hx0, hxm⟩
  have : Nontrivial (R ⧸ Ideal.span ({x} : Set R)) :=
    Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ (IsLocalRing.maximalIdeal.isMaximal R).ne_top
      (eq_top_iff.mpr (htop ▸ (Ideal.span_singleton_le_iff_mem _).mpr hxm))
  have : IsLocalRing (R ⧸ Ideal.span ({x} : Set R)) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have : IsArtinian R (R ⧸ Ideal.span ({x} : Set R)) :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp
      (TauCeti.isFiniteLength_quotient_of_nonZeroDivisor_mem _ (Ideal.subset_span rfl) hx0)).2
  have : IsArtinianRing (R ⧸ Ideal.span ({x} : Set R)) := isArtinian_of_tower R inferInstance
  let ux : Qˣ := (IsLocalization.map_units Q ⟨x, hx0⟩).unit
  have hux_cancel (y : Q) : (ux : Q) * y * (↑ux⁻¹ : Q) = y := by
    rw [mul_right_comm, Units.mul_inv, one_mul]
  let f : ↥((Ideal.span ({x} : Set R)).colon (IsLocalRing.maximalIdeal R)) →ₗ[R]
      ↥(colon (1 : FractionalIdeal R⁰ Q)
        (IsLocalRing.maximalIdeal R : FractionalIdeal R⁰ Q) hM : Submodule R Q) :=
    { toFun := fun r ↦ ⟨algebraMap R Q r.val * (↑ux⁻¹ : Q), fun y hy ↦ by
        obtain ⟨m, hm, rfl⟩ := (mem_coeIdeal R⁰).mp hy
        obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp
          (by simpa [smul_eq_mul] using (Submodule.mem_colon.mp r.property) m hm)
        refine (mem_one_iff R⁰).mpr ⟨a, (hux_cancel _).symm.trans ?_⟩
        change algebraMap R Q x * algebraMap R Q a * (↑ux⁻¹ : Q) = _
        rw [← map_mul, ← ha, map_mul]; ring⟩
      map_add' := fun a b ↦ Subtype.ext (by
        change algebraMap R Q (a.val + b.val) * (↑ux⁻¹ : Q) =
          algebraMap R Q a.val * (↑ux⁻¹ : Q) + algebraMap R Q b.val * (↑ux⁻¹ : Q)
        rw [map_add, add_mul])
      map_smul' := fun c r ↦ Subtype.ext (by
        simp only [SetLike.val_smul, smul_eq_mul, RingHom.id_apply, Algebra.smul_def, map_mul,
          mul_assoc]) }
  have hf_bij : Function.Bijective f := by
    refine ⟨fun r₁ r₂ h ↦ Subtype.ext (IsFractionRing.injective R Q
        (ux⁻¹.isUnit.mul_right_cancel (congrArg Subtype.val h))), fun q ↦ ?_⟩
    obtain ⟨r, hr⟩ := (mem_one_iff R⁰).mp (q.property _ (mem_coeIdeal_of_mem R⁰ hxm))
    refine ⟨⟨r, Submodule.mem_colon.mpr fun m hm ↦ ?_⟩, Subtype.ext ?_⟩
    · obtain ⟨a, ha⟩ := (mem_one_iff R⁰).mp (q.property _ (mem_coeIdeal_of_mem R⁰ hm))
      refine Ideal.mem_span_singleton.mpr ⟨a, IsFractionRing.injective R Q ?_⟩
      calc algebraMap R Q (r * m) = ((q : Q) * algebraMap R Q x) * algebraMap R Q m := by
            rw [map_mul, hr]
        _ = algebraMap R Q x * ((q : Q) * algebraMap R Q m) := by ring
        _ = algebraMap R Q (x * a) := by rw [← ha, map_mul]
    · change algebraMap R Q r * (↑ux⁻¹ : Q) = (q : Q)
      rw [hr]; change (q : Q) * (ux : Q) * (↑ux⁻¹ : Q) = (q : Q); simp [mul_assoc]
  have eQ := Submodule.Quotient.equiv
    (Submodule.comap ((Ideal.span ({x} : Set R)).colon (IsLocalRing.maximalIdeal R)).subtype
      (Ideal.span ({x} : Set R)))
    ((1 : FractionalIdeal R⁰ Q).coeToSubmodule.comap
      (colon (1 : FractionalIdeal R⁰ Q)
        (IsLocalRing.maximalIdeal R : FractionalIdeal R⁰ Q) hM : Submodule R Q).subtype)
    (LinearEquiv.ofBijective f hf_bij) (by
      ext q; refine ⟨?_, fun hq ↦ ?_⟩
      · rintro ⟨r, hr, hrq⟩; obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hr
        rw [Submodule.coe_subtype] at ha
        rw [Submodule.mem_comap, Submodule.coe_subtype, mem_coeToSubmodule, mem_one_iff]
        refine ⟨a, ?_⟩; rw [← congrArg Subtype.val hrq]
        change algebraMap R Q a = algebraMap R Q r.val * (↑ux⁻¹ : Q)
        rw [ha, map_mul]; exact (hux_cancel _).symm
      · obtain ⟨a, ha⟩ := (mem_one_iff R⁰).mp hq; rw [Submodule.coe_subtype] at ha
        refine ⟨⟨x * a, Ideal.le_colon (Ideal.mem_span_singleton.mpr ⟨a, rfl⟩)⟩,
          Ideal.mem_span_singleton.mpr ⟨a, rfl⟩, Subtype.ext ?_⟩
        change algebraMap R Q (x * a) * (↑ux⁻¹ : Q) = (q : Q)
        rw [map_mul, ← ha]; exact hux_cancel _)
  rw [isCanonical_iff_length_colon_maximalIdeal_eq_one hdim isRegular_one hM, ← eQ.length_eq,
    Module.length_eq_one_iff,
    TauCeti.isIwanagaGorenstein_iff_quotient_span_singleton hxm hx_reg,
    TauCeti.isIwanagaGorenstein_iff_injective_self,
    ← IsLocalRing.isGorensteinArtin_iff_injective,
    IsLocalRing.isGorensteinArtin_quotient_iff_covBy_colon_maximalIdeal,
    covBy_iff_quot_is_simple Ideal.le_colon]

end FiniteLengthAndJager

section Witnesses

private lemma isRegular_and_isCanonical_powerSeries_rat_aux :
    IsRegular (IsLocalRing.maximalIdeal (PowerSeries ℚ) :
      FractionalIdeal (PowerSeries ℚ)⁰ (FractionRing (PowerSeries ℚ))) ∧
    IsCanonical (1 : FractionalIdeal (PowerSeries ℚ)⁰ (FractionRing (PowerSeries ℚ))) := by
  have : TauCeti.IsIwanagaGorenstein (PowerSeries ℚ) :=
    TauCeti.IsIwanagaGorenstein.of_isPrincipalIdealRing (PowerSeries ℚ)
  have : TauCeti.Ring.IsCohenMacaulay (PowerSeries ℚ) :=
    TauCeti.IsIwanagaGorenstein.isCohenMacaulay
  have hdim := IsDiscreteValuationRing.ringKrullDim_eq_one (PowerSeries ℚ)
  exact ⟨isRegular_maximalIdeal_of_isCohenMacaulay hdim,
    (isCanonical_one_iff_isIwanagaGorenstein hdim).mpr inferInstance⟩

/-- Over the DVR `PowerSeries ℚ`, the maximal ideal is regular in `FractionRing (PowerSeries ℚ)`. -/
theorem isRegular_maximalIdeal_powerSeries_rat :
    IsRegular (IsLocalRing.maximalIdeal (PowerSeries ℚ) :
      FractionalIdeal (PowerSeries ℚ)⁰ (FractionRing (PowerSeries ℚ))) :=
  isRegular_and_isCanonical_powerSeries_rat_aux.1

/-- Over the DVR `PowerSeries ℚ`, `1` is canonical in `FractionRing (PowerSeries ℚ)`. -/
theorem isCanonical_one_powerSeries_rat :
    IsCanonical (1 : FractionalIdeal (PowerSeries ℚ)⁰ (FractionRing (PowerSeries ℚ))) :=
  isRegular_and_isCanonical_powerSeries_rat_aux.2

/-- Over `PowerSeries ℚ`, the colon of `1` by the maximal ideal is strictly larger than `1`. -/
theorem colon_maximalIdeal_ne_one_powerSeries_rat :
    colon (1 : FractionalIdeal (PowerSeries ℚ)⁰ (FractionRing (PowerSeries ℚ)))
      (IsLocalRing.maximalIdeal (PowerSeries ℚ) :
        FractionalIdeal (PowerSeries ℚ)⁰ (FractionRing (PowerSeries ℚ)))
      isRegular_maximalIdeal_powerSeries_rat ≠ 1 := fun heq ↦ by
  have hcc := isCanonical_one_powerSeries_rat.colon_colon isRegular_maximalIdeal_powerSeries_rat
  rw [colon_congr 1 1 _ 1 (isRegular_one.colon isRegular_maximalIdeal_powerSeries_rat)
    isRegular_one rfl heq, colon_one] at hcc
  exact (IsLocalRing.maximalIdeal.isMaximal (PowerSeries ℚ)).ne_top
    ((Ideal.one_eq_top (R := PowerSeries ℚ)) ▸ coeIdeal_eq_one.mp hcc.symm)

/-- Over `PowerSeries ℚ`, the zero fractional ideal is not canonical. -/
theorem not_isCanonical_zero_powerSeries_rat :
    ¬ IsCanonical (0 : FractionalIdeal (PowerSeries ℚ)⁰ (FractionRing (PowerSeries ℚ))) :=
  fun h ↦ not_isRegular_zero h.isRegular

/-- Sharpness witness over `ℚ[X_0, X_1]`: `1` is regular yet not canonical. -/
theorem exists_isRegular_not_isCanonical_mvPolynomial :
    ∃ J : FractionalIdeal (MvPolynomial (Fin 2) ℚ)⁰ (FractionRing (MvPolynomial (Fin 2) ℚ)),
      IsRegular J ∧ ¬ IsCanonical J := by
  set R := MvPolynomial (Fin 2) ℚ; set K := FractionRing R
  refine ⟨1, isRegular_one, fun hcan ↦ ?_⟩
  set I : FractionalIdeal R⁰ K := (mvPolyOriginIdeal : FractionalIdeal R⁰ K)
  have hI0 : I ≠ 0 := coeIdeal_ne_zero.mpr mvPolyOriginIdeal_ne_bot
  have hI_reg : IsRegular I := (isRegular_coeIdeal_iff _).mpr
    ⟨MvPolynomial.X 0, mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero 0),
      mvPolyOriginIdeal_def ▸ Ideal.subset_span (Set.mem_insert _ _)⟩
  have hcol_one : colon (1 : FractionalIdeal R⁰ K) I hI_reg = 1 :=
    (by ext x; rw [mem_colon_iff, mem_inv_iff hI0] :
      colon (1 : FractionalIdeal R⁰ K) I hI_reg = I⁻¹).trans inv_coeIdeal_mvPolyOriginIdeal
  have hcc := hcan.colon_colon hI_reg
  rw [colon_congr 1 1 _ 1 (isRegular_one.colon hI_reg) isRegular_one rfl hcol_one, colon_one] at hcc
  exact mvPolyOriginIdeal_ne_top
    ((Ideal.one_eq_top (R := R)) ▸ coeIdeal_eq_one.mp (by dsimp [I] at hcc; exact hcc.symm))

end Witnesses

end PaperLib.FractionalIdeal
