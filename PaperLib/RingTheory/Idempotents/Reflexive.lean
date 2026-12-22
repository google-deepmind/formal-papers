module

public import PaperLib.LinearAlgebra.Matrix.TriangularSubring
public import PaperLib.RingTheory.Idempotents.CentralBoolean
public import PaperLib.RingTheory.QuasiFrobenius.Annihilator

/-!
# Reflexive and Idempotent Reflexive Left Ideals and Semirings

We formalize Mason's (1981) reflexive left ideals and reflexive semirings together with the
Kim–Baek (2005) and Kwak–Lee (2012) theory of idempotent reflexive left ideals and left, right,
and two-sided idempotent reflexive semirings and rings:

1. **Reflexive and idempotent reflexive left ideals (`Ideal.IsReflexive`,
   `Ideal.IsIdempotentReflexive`)**: unital single-product simplifications
   (`Ideal.isReflexive_iff_mul_mem`, `Ideal.isIdempotentReflexive_iff_mul_mem`), Mason's
   left-ideal product criteria (`Ideal.isReflexive_iff_mul_le`,
   `Ideal.isIdempotentReflexive_iff_mul_span_le`), intersection closure, and semiprime ideal
   implication `Ideal.instIsReflexiveOfIsTwoSidedSemiprime`.
2. **Reflexive and left/right/two-sided idempotent reflexive semirings (`Ring.IsReflexive`,
   `Ring.IsRightIdempotentReflexive`, `Ring.IsLeftIdempotentReflexive`,
   `Ring.IsIdempotentReflexive`)**: zero-ideal bridges (`Ideal.isReflexive_bot_iff`,
   `Ideal.isIdempotentReflexive_bot_iff`), `Ring.leftAnnihilator` / `Ring.rightAnnihilator`
   characterizations, hierarchy instances from `Ring.IsReversible`, `IsSemiprimeRing`, and
   `Ring.IsIdempotentCentral` (with `Ring.isIdempotentReflexive_of_isSemicommutative`), quotient
   criteria (`Ring.isReflexive_quotient_iff`,
   `Ring.isRightIdempotentReflexive_quotient_iff_of_lifts`), opposite-ring duality exchanging left
   and right idempotent reflexivity, `RingEquiv` invariance, and binary/indexed product closure.
3. **Constant-diagonal triangular matrix subrings and `[Nontrivial]` separation witnesses**:
   explicit classification of idempotents in `Matrix.constDiagUpperTriangularSubring n R` over any
   abelian ring `R` (`Matrix.isIdempotentElem_constDiagUpperTriangularSubring_iff`), abelianity
   of `D_n(R)` and `V_n(R)` (`Matrix.instIsIdempotentCentralConstDiagUpperTriangularSubring`,
   `Matrix.instIsIdempotentCentralUpperToeplitzSubring`), Kim's (2005, Example 5) witness
   `Matrix.constDiagUpperTriangularSubring 3 ℤ` separating semicommutative/abelian/idempotent
   reflexive rings from reflexive rings, `Matrix (Fin 2) (Fin 2) ℚ` separating semiprime/reflexive
   rings from abelian rings, and `Matrix.upperTriangularSubring (Fin 2) ℤ` refuting both left and
   right idempotent reflexivity.

## Main declarations

* `Ideal.IsReflexive`, `Ideal.isReflexive_def`, `Ideal.isReflexive_iff`,
  `Ideal.isReflexive_iff_mul_mem`, `Ideal.isReflexive_iff_mul_le`,
  `Ideal.IsIdempotentReflexive`, `Ideal.isIdempotentReflexive_def`,
  `Ideal.isIdempotentReflexive_iff`, `Ideal.isIdempotentReflexive_iff_mul_mem`,
  `Ideal.isIdempotentReflexive_iff_mul_span_le`.
* `Ring.IsReflexive`, `Ring.isReflexive_def`, `Ring.isReflexive_iff`,
  `Ring.isReflexive_iff_mul_eq_zero`, `Ideal.isReflexive_bot_iff`,
  `Ring.IsRightIdempotentReflexive`, `Ring.isRightIdempotentReflexive_def`,
  `Ring.isRightIdempotentReflexive_iff`, `Ring.isRightIdempotentReflexive_iff_mul_eq_zero`,
  `Ideal.isIdempotentReflexive_bot_iff`, `Ring.IsLeftIdempotentReflexive`,
  `Ring.isLeftIdempotentReflexive_def`, `Ring.isLeftIdempotentReflexive_iff`,
  `Ring.isLeftIdempotentReflexive_iff_mul_eq_zero`, `Ring.IsIdempotentReflexive`,
  `Ring.isIdempotentReflexive_def`, `Ring.isIdempotentReflexive_iff`,
  `Ring.isIdempotentReflexive_iff_forall_iff`.
* `Ring.mem_leftAnnihilator_span_singleton`, `Ring.mem_rightAnnihilator_span_singleton`,
  `Ring.isReflexive_iff_leftAnnihilator_span_singleton`,
  `Ring.isReflexive_iff_rightAnnihilator_span_singleton`,
  `Ring.isReflexive_iff_ideal_mul_eq_bot`,
  `Ring.isRightIdempotentReflexive_iff_leftAnnihilator`,
  `Ring.isRightIdempotentReflexive_iff_rightAnnihilator`,
  `Ring.isLeftIdempotentReflexive_iff_leftAnnihilator`,
  `Ring.isLeftIdempotentReflexive_iff_rightAnnihilator`,
  `Ring.isIdempotentReflexive_iff_leftAnnihilator`.
* `Ideal.instIsIdempotentReflexiveOfIsReflexive`, `Ideal.instIsReflexiveOfIsTwoSidedSemiprime`,
  `Ring.instIsIdempotentReflexiveOfIsReflexive`, `Ring.instIsReflexiveOfIsReversible`,
  `Ring.instIsReflexiveOfIsSemiprime`, `Ring.instIsIdempotentReflexiveOfIsIdempotentCentral`,
  `Ring.isIdempotentReflexive_of_isSemicommutative`, `Ring.isReflexive_quotient_iff`,
  `Ring.isRightIdempotentReflexive_quotient_iff_of_lifts`, `MulOpposite.isReflexive_iff`,
  `MulOpposite.isLeftIdempotentReflexive_iff`, `MulOpposite.isRightIdempotentReflexive_iff`,
  `MulOpposite.isIdempotentReflexive_iff`.
* `Matrix.isIdempotentElem_constDiagUpperTriangularSubring_iff`,
  `Matrix.isIdempotentElem_constDiagUpperTriangularSubring_iff_diag_zero`,
  `Matrix.instIsIdempotentCentralConstDiagUpperTriangularSubring`,
  `Matrix.isIdempotentCentral_constDiagUpperTriangularSubring_iff`,
  `Matrix.instIsIdempotentCentralUpperToeplitzSubring`,
  `Matrix.isSemicommutative_constDiagUpperTriangularSubring_three`,
  `Matrix.not_isReflexive_constDiagUpperTriangularSubring_three_int`,
  `Matrix.isIdempotentReflexive_and_not_isReflexive_constDiag_three_int`,
  `Matrix.isReflexive_and_not_isIdempotentCentral_fin_two_rat`,
  `Matrix.not_isRightIdempotentReflexive_upperTriangularSubring_two_int`,
  `Matrix.not_isLeftIdempotentReflexive_upperTriangularSubring_two_int`,
  `Matrix.not_isIdempotentReflexive_upperTriangularSubring_two_int`.

## References

* Mohamed Louzari, *Skew polynomial rings over idempotent reflexive and abelian rings*,
  arXiv:1503.03461 (2015) (source licensed under CC0 1.0).
-/

@[expose] public section

/-! ### 1. Reflexive and Idempotent Reflexive Left Ideals -/

namespace Ideal
section SemiringIdeals
variable {R : Type*} [Semiring R]

/-- A left ideal `I` of a unital semiring `R` is *reflexive* (Mason, 1981) if for all `a, b : R`,
`(∀ x : R, a * x * b ∈ I)` implies `∀ x : R, b * x * a ∈ I`. -/
class IsReflexive (I : Ideal R) : Prop where
  /-- Sandwich symmetry modulo `I`: `(∀ x, a * x * b ∈ I) → ∀ x, b * x * a ∈ I`. -/
  mul_mem_of_forall_mul_mem : ∀ ⦃a b : R⦄, (∀ x : R, a * x * b ∈ I) → ∀ x : R, b * x * a ∈ I

/-- Unfolding characterization of `Ideal.IsReflexive`. -/
@[grind =] theorem isReflexive_iff {I : Ideal R} :
    I.IsReflexive ↔ ∀ ⦃a b : R⦄, (∀ x : R, a * x * b ∈ I) → ∀ x : R, b * x * a ∈ I :=
  ⟨fun h ↦ h.mul_mem_of_forall_mul_mem, fun h ↦ ⟨h⟩⟩

/-- Propositional equality unfolding `Ideal.IsReflexive`. -/
theorem isReflexive_def (I : Ideal R) :
    I.IsReflexive = (∀ ⦃a b : R⦄, (∀ x : R, a * x * b ∈ I) → ∀ x : R, b * x * a ∈ I) :=
  propext isReflexive_iff

/-- For a reflexive left ideal `I`, `∀ x, a * x * b ∈ I` and `∀ x, b * x * a ∈ I` are equivalent. -/
theorem IsReflexive.forall_mul_mem_iff {I : Ideal R} [I.IsReflexive] {a b : R} :
    (∀ x : R, a * x * b ∈ I) ↔ ∀ x : R, b * x * a ∈ I :=
  ⟨fun h ↦ IsReflexive.mul_mem_of_forall_mul_mem h,
   fun h ↦ IsReflexive.mul_mem_of_forall_mul_mem h⟩

/-- If `I` is a reflexive left ideal and `∀ x, a * x * b ∈ I`, then `b * a ∈ I`. -/
theorem IsReflexive.mul_mem {I : Ideal R} [I.IsReflexive] {a b : R}
    (h : ∀ x : R, a * x * b ∈ I) : b * a ∈ I := by
  simpa only [mul_one] using IsReflexive.mul_mem_of_forall_mul_mem h 1

/-- Unital left-ideal simplification of `Ideal.IsReflexive`: `I` is reflexive iff
`(∀ x : R, a * x * b ∈ I) → b * a ∈ I` for all `a, b : R`. -/
theorem isReflexive_iff_mul_mem {I : Ideal R} :
    I.IsReflexive ↔ ∀ a b : R, (∀ x : R, a * x * b ∈ I) → b * a ∈ I :=
  ⟨fun h _ _ hab ↦ @IsReflexive.mul_mem R _ I h _ _ hab,
   fun h ↦ ⟨fun {a b} hab y ↦ by
     simpa only [mul_assoc] using h (y * a) b fun x ↦ by
       rw [mul_assoc, mul_assoc]; exact I.mul_mem_left y (by simpa only [mul_assoc] using hab x)⟩⟩

/-- Mason's left-ideal product criterion: a left ideal `K` is reflexive iff `I * J ≤ K → J * I ≤ K`
for all left ideals `I, J : Ideal R`. -/
theorem isReflexive_iff_mul_le {K : Ideal R} :
    K.IsReflexive ↔ ∀ I J : Ideal R, I * J ≤ K → J * I ≤ K := by
  rw [isReflexive_iff_mul_mem]
  refine ⟨fun hK I J hIJ ↦ Ideal.mul_le.mpr fun b hb a ha ↦
      hK a b fun x ↦ by
        rw [mul_assoc]; exact hIJ (Ideal.mul_mem_mul ha (J.mul_mem_left x hb)),
    fun h a b hab ↦ ?_⟩
  have hle : Ideal.span {a} * Ideal.span {b} ≤ K := Ideal.mul_le.mpr fun u hu v hv ↦ by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hu
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hv
    have heq : r * a * (s * b) = r * (a * s * b) := by simp only [mul_assoc]
    exact heq ▸ K.mul_mem_left r (hab s)
  exact h _ _ hle (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self b)
    (Ideal.mem_span_singleton_self a))

/-- The top left ideal `⊤` is reflexive. -/
instance instIsReflexiveTop : (⊤ : Ideal R).IsReflexive :=
  ⟨fun _ _ _ _ ↦ Submodule.mem_top⟩

/-- Binary intersections of reflexive left ideals are reflexive. -/
instance instIsReflexiveInf (I J : Ideal R) [I.IsReflexive] [J.IsReflexive] :
    (I ⊓ J).IsReflexive :=
  ⟨fun {_ _} hab x ↦ ⟨IsReflexive.mul_mem_of_forall_mul_mem (fun y ↦ (hab y).1) x,
    IsReflexive.mul_mem_of_forall_mul_mem (fun y ↦ (hab y).2) x⟩⟩

/-- Arbitrary infima `sInf S` of reflexive left ideals are reflexive. -/
theorem isReflexive_sInf {S : Set (Ideal R)} (hS : ∀ I ∈ S, I.IsReflexive) :
    (sInf S).IsReflexive :=
  ⟨fun {_ _} hab x ↦ Submodule.mem_sInf.mpr fun I hI ↦
    @(hS I hI).mul_mem_of_forall_mul_mem _ _ (fun y ↦ Submodule.mem_sInf.mp (hab y) I hI) x⟩

/-- Indexed infima `⨅ i, I i` of reflexive left ideals are reflexive. -/
theorem isReflexive_iInf {ι : Sort*} {I : ι → Ideal R} (hI : ∀ i, (I i).IsReflexive) :
    (⨅ i, I i).IsReflexive :=
  isReflexive_sInf (Set.forall_mem_range.mpr hI)

/-- A left ideal `I` of a unital semiring `R` is *idempotent reflexive* (Kim–Baek, 2005) if for
every `a : R` and every idempotent `e : R`, `(∀ x : R, a * x * e ∈ I)` implies
`∀ x : R, e * x * a ∈ I`. -/
class IsIdempotentReflexive (I : Ideal R) : Prop where
  /-- Sandwich reflection against idempotents on the right:
  `IsIdempotentElem e → (∀ x, a * x * e ∈ I) → ∀ x, e * x * a ∈ I`. -/
  mul_mem_of_isIdempotentElem :
    ∀ ⦃a e : R⦄, IsIdempotentElem e → (∀ x : R, a * x * e ∈ I) → ∀ x : R, e * x * a ∈ I

/-- Unfolding characterization of `Ideal.IsIdempotentReflexive`. -/
@[grind =] theorem isIdempotentReflexive_iff {I : Ideal R} :
    I.IsIdempotentReflexive ↔
      ∀ ⦃a e : R⦄, IsIdempotentElem e → (∀ x : R, a * x * e ∈ I) → ∀ x : R, e * x * a ∈ I :=
  ⟨fun h ↦ h.mul_mem_of_isIdempotentElem, fun h ↦ ⟨h⟩⟩

/-- Propositional equality unfolding `Ideal.IsIdempotentReflexive`. -/
theorem isIdempotentReflexive_def (I : Ideal R) :
    I.IsIdempotentReflexive =
      (∀ ⦃a e : R⦄, IsIdempotentElem e → (∀ x : R, a * x * e ∈ I) → ∀ x : R, e * x * a ∈ I) :=
  propext isIdempotentReflexive_iff

/-- If `I` is idempotent reflexive, `e` is idempotent, and `∀ x, a * x * e ∈ I`, then
`e * a ∈ I`. -/
theorem IsIdempotentReflexive.mul_mem {I : Ideal R} [I.IsIdempotentReflexive] {a e : R}
    (he : IsIdempotentElem e) (h : ∀ x : R, a * x * e ∈ I) : e * a ∈ I := by
  simpa only [mul_one] using IsIdempotentReflexive.mul_mem_of_isIdempotentElem he h 1

/-- Unital left-ideal simplification of `Ideal.IsIdempotentReflexive`: `I` is idempotent reflexive
iff `IsIdempotentElem e → (∀ x : R, a * x * e ∈ I) → e * a ∈ I` for all `a, e : R`. -/
theorem isIdempotentReflexive_iff_mul_mem {I : Ideal R} :
    I.IsIdempotentReflexive ↔
      ∀ a e : R, IsIdempotentElem e → (∀ x : R, a * x * e ∈ I) → e * a ∈ I :=
  ⟨fun h _ _ he hae ↦ @IsIdempotentReflexive.mul_mem R _ I h _ _ he hae,
   fun h ↦ ⟨fun {a e} he hae y ↦ by
     simpa only [mul_assoc] using h (y * a) e he fun x ↦ by
       rw [mul_assoc, mul_assoc]
       exact I.mul_mem_left y (by simpa only [mul_assoc] using hae x)⟩⟩

/-- Left-ideal product characterization of `Ideal.IsIdempotentReflexive`: `K` is idempotent
reflexive iff `J * Ideal.span {e} ≤ K → Ideal.span {e} * J ≤ K` for every left ideal `J` and
every idempotent `e : R`. -/
theorem isIdempotentReflexive_iff_mul_span_le {K : Ideal R} :
    K.IsIdempotentReflexive ↔
      ∀ (J : Ideal R) (e : R), IsIdempotentElem e →
        J * Ideal.span {e} ≤ K → Ideal.span {e} * J ≤ K := by
  rw [isIdempotentReflexive_iff_mul_mem]
  refine ⟨fun hK J e he hJe ↦ Ideal.mul_le.mpr fun u hu a ha ↦ ?_, fun h a e he hae ↦ ?_⟩
  · obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hu
    rw [mul_assoc]
    refine K.mul_mem_left r (hK a e he fun x ↦ ?_)
    rw [mul_assoc]
    exact hJe (Ideal.mul_mem_mul ha (Ideal.mul_mem_left _ x (Ideal.mem_span_singleton_self e)))
  · have hle : Ideal.span {a} * Ideal.span {e} ≤ K := Ideal.mul_le.mpr fun u hu v hv ↦ by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hu
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hv
      have heq : r * a * (s * e) = r * (a * s * e) := by simp only [mul_assoc]
      exact heq ▸ K.mul_mem_left r (hae s)
    exact h _ e he hle (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self e)
      (Ideal.mem_span_singleton_self a))

/-- The top left ideal `⊤` is idempotent reflexive. -/
instance instIsIdempotentReflexiveTop : (⊤ : Ideal R).IsIdempotentReflexive :=
  ⟨fun _ _ _ _ _ ↦ Submodule.mem_top⟩

/-- Binary intersections of idempotent reflexive left ideals are idempotent reflexive. -/
instance instIsIdempotentReflexiveInf (I J : Ideal R) [I.IsIdempotentReflexive]
    [J.IsIdempotentReflexive] : (I ⊓ J).IsIdempotentReflexive :=
  ⟨fun {_ _} he hae x ↦
    ⟨IsIdempotentReflexive.mul_mem_of_isIdempotentElem he (fun y ↦ (hae y).1) x,
     IsIdempotentReflexive.mul_mem_of_isIdempotentElem he (fun y ↦ (hae y).2) x⟩⟩

/-- Arbitrary infima `sInf S` of idempotent reflexive left ideals are idempotent reflexive. -/
theorem isIdempotentReflexive_sInf {S : Set (Ideal R)}
    (hS : ∀ I ∈ S, I.IsIdempotentReflexive) : (sInf S).IsIdempotentReflexive :=
  ⟨fun {_ _} he hae x ↦ Submodule.mem_sInf.mpr fun I hI ↦
    @(hS I hI).mul_mem_of_isIdempotentElem _ _ he
      (fun y ↦ Submodule.mem_sInf.mp (hae y) I hI) x⟩

/-- Indexed infima `⨅ i, I i` of idempotent reflexive left ideals are idempotent reflexive. -/
theorem isIdempotentReflexive_iInf {ι : Sort*} {I : ι → Ideal R}
    (hI : ∀ i, (I i).IsIdempotentReflexive) : (⨅ i, I i).IsIdempotentReflexive :=
  isIdempotentReflexive_sInf (Set.forall_mem_range.mpr hI)

/-- Every reflexive left ideal is idempotent reflexive. -/
instance instIsIdempotentReflexiveOfIsReflexive (I : Ideal R) [I.IsReflexive] :
    I.IsIdempotentReflexive :=
  ⟨fun {_ _} _ hae ↦ IsReflexive.mul_mem_of_forall_mul_mem hae⟩

/-- Every two-sided semiprime ideal of a unital semiring is reflexive. -/
instance instIsReflexiveOfIsTwoSidedSemiprime (I : Ideal R) [hI : I.IsTwoSidedSemiprime] :
    I.IsReflexive :=
  ⟨fun {a b} hab y ↦ (Ideal.isTwoSidedSemiprime_iff_forall_mul_mem.mp hI).2 (b * y * a) fun z ↦ by
    have heq : b * y * a * z * (b * y * a) = (b * y) * (a * z * b) * (y * a) := by
      simp only [mul_assoc]
    exact heq ▸ I.mul_mem_right (y * a) (I.mul_mem_left (b * y) (hab z))⟩

end SemiringIdeals
end Ideal

/-! ### 2. Reflexive and Left, Right, and Two-Sided Idempotent Reflexive Semirings -/

namespace Ring
section SemiringDefs
variable (R : Type*) [Semiring R]

/-- A unital semiring `R` is *reflexive* (Mason, 1981) if for all `a, b : R`,
`(∀ x : R, a * x * b = 0)` implies `∀ x : R, b * x * a = 0`. -/
class IsReflexive : Prop where
  /-- Zero-sandwich symmetry: `(∀ x, a * x * b = 0) → ∀ x, b * x * a = 0`. -/
  mul_eq_zero_of_forall_mul_eq_zero : ∀ ⦃a b : R⦄, (∀ x : R, a * x * b = 0) → ∀ x : R, b * x * a = 0

/-- A unital semiring `R` is *right idempotent reflexive* (Kwak–Lee, 2012) if for every `a : R`
and every idempotent `e : R`, `(∀ x : R, a * x * e = 0)` implies `∀ x : R, e * x * a = 0`. -/
class IsRightIdempotentReflexive : Prop where
  /-- Zero-sandwich reflection with an idempotent on the right:
  `IsIdempotentElem e → (∀ x, a * x * e = 0) → ∀ x, e * x * a = 0`. -/
  mul_eq_zero_of_forall_mul_idempotent_eq_zero :
    ∀ ⦃a e : R⦄, IsIdempotentElem e → (∀ x : R, a * x * e = 0) → ∀ x : R, e * x * a = 0

/-- A unital semiring `R` is *left idempotent reflexive* (Kwak–Lee, 2012) if for every `a : R`
and every idempotent `e : R`, `(∀ x : R, e * x * a = 0)` implies `∀ x : R, a * x * e = 0`. -/
class IsLeftIdempotentReflexive : Prop where
  /-- Zero-sandwich reflection with an idempotent on the left:
  `IsIdempotentElem e → (∀ x, e * x * a = 0) → ∀ x, a * x * e = 0`. -/
  mul_idempotent_eq_zero_of_forall_mul_eq_zero :
    ∀ ⦃a e : R⦄, IsIdempotentElem e → (∀ x : R, e * x * a = 0) → ∀ x : R, a * x * e = 0

/-- A unital semiring `R` is *idempotent reflexive* (Kim–Baek, 2005; Kwak–Lee, 2012) if it is
both left and right idempotent reflexive (`a R e = 0 ↔ e R a = 0` for every `e² = e`). -/
class IsIdempotentReflexive : Prop extends Ring.IsLeftIdempotentReflexive R,
    Ring.IsRightIdempotentReflexive R

end SemiringDefs

section SemiringAPI
variable {R : Type*} [Semiring R]

/-- Unfolding characterization of `Ring.IsReflexive`. -/
@[grind =] theorem isReflexive_iff :
    Ring.IsReflexive R ↔ ∀ ⦃a b : R⦄, (∀ x : R, a * x * b = 0) → ∀ x : R, b * x * a = 0 :=
  ⟨fun h ↦ h.mul_eq_zero_of_forall_mul_eq_zero, fun h ↦ ⟨h⟩⟩

variable (R) in
/-- Propositional equality unfolding `Ring.IsReflexive`. -/
theorem isReflexive_def :
    Ring.IsReflexive R = (∀ ⦃a b : R⦄, (∀ x : R, a * x * b = 0) → ∀ x : R, b * x * a = 0) :=
  propext isReflexive_iff

/-- In a reflexive semiring, `∀ x, a * x * b = 0` and `∀ x, b * x * a = 0` are equivalent. -/
theorem IsReflexive.forall_mul_eq_zero_iff [Ring.IsReflexive R] {a b : R} :
    (∀ x : R, a * x * b = 0) ↔ ∀ x : R, b * x * a = 0 :=
  ⟨fun h ↦ IsReflexive.mul_eq_zero_of_forall_mul_eq_zero h,
   fun h ↦ IsReflexive.mul_eq_zero_of_forall_mul_eq_zero h⟩

/-- In a reflexive semiring, `∀ x, a * x * b = 0` implies `b * a = 0`. -/
theorem IsReflexive.mul_eq_zero [Ring.IsReflexive R] {a b : R}
    (h : ∀ x : R, a * x * b = 0) : b * a = 0 := by
  simpa only [mul_one] using IsReflexive.mul_eq_zero_of_forall_mul_eq_zero h 1

/-- Unital simplification of `Ring.IsReflexive`: `R` is reflexive iff
`(∀ x : R, a * x * b = 0) → b * a = 0` for all `a, b : R`. -/
theorem isReflexive_iff_mul_eq_zero :
    Ring.IsReflexive R ↔ ∀ a b : R, (∀ x : R, a * x * b = 0) → b * a = 0 :=
  ⟨fun h _ _ hab ↦ @IsReflexive.mul_eq_zero R _ h _ _ hab,
   fun h ↦ ⟨fun {a b} hab y ↦ by
     simpa only [mul_assoc] using h (y * a) b fun x ↦ by
       rw [mul_assoc, mul_assoc, ← mul_assoc a x b, hab x, mul_zero]⟩⟩

/-- The zero left ideal `(⊥ : Ideal R)` is reflexive if and only if `R` is a reflexive semiring. -/
@[simp, grind =] theorem _root_.Ideal.isReflexive_bot_iff :
    (⊥ : Ideal R).IsReflexive ↔ Ring.IsReflexive R := by
  simp only [Ideal.isReflexive_iff, Ring.isReflexive_iff, Ideal.mem_bot]

/-- In a reflexive semiring `R`, the zero left ideal `(⊥ : Ideal R)` is reflexive. -/
instance _root_.Ideal.instIsReflexiveBot [Ring.IsReflexive R] : (⊥ : Ideal R).IsReflexive :=
  Ideal.isReflexive_bot_iff.mpr inferInstance

/-- Unfolding characterization of `Ring.IsRightIdempotentReflexive`. -/
@[grind =] theorem isRightIdempotentReflexive_iff :
    Ring.IsRightIdempotentReflexive R ↔
      ∀ ⦃a e : R⦄, IsIdempotentElem e → (∀ x : R, a * x * e = 0) → ∀ x : R, e * x * a = 0 :=
  ⟨fun h ↦ h.mul_eq_zero_of_forall_mul_idempotent_eq_zero, fun h ↦ ⟨h⟩⟩

variable (R) in
/-- Propositional equality unfolding `Ring.IsRightIdempotentReflexive`. -/
theorem isRightIdempotentReflexive_def :
    Ring.IsRightIdempotentReflexive R =
      (∀ ⦃a e : R⦄, IsIdempotentElem e → (∀ x : R, a * x * e = 0) → ∀ x : R, e * x * a = 0) :=
  propext isRightIdempotentReflexive_iff

/-- In a right idempotent reflexive semiring, `IsIdempotentElem e` and `∀ x, a * x * e = 0` imply
`e * a = 0`. -/
theorem IsRightIdempotentReflexive.mul_eq_zero [Ring.IsRightIdempotentReflexive R] {a e : R}
    (he : IsIdempotentElem e) (h : ∀ x : R, a * x * e = 0) : e * a = 0 := by
  simpa only [mul_one] using
    IsRightIdempotentReflexive.mul_eq_zero_of_forall_mul_idempotent_eq_zero he h 1

/-- Unital simplification of `Ring.IsRightIdempotentReflexive`: `R` is right idempotent reflexive
iff `IsIdempotentElem e → (∀ x : R, a * x * e = 0) → e * a = 0` for all `a, e : R`. -/
theorem isRightIdempotentReflexive_iff_mul_eq_zero :
    Ring.IsRightIdempotentReflexive R ↔
      ∀ a e : R, IsIdempotentElem e → (∀ x : R, a * x * e = 0) → e * a = 0 :=
  ⟨fun h _ _ he hae ↦ @IsRightIdempotentReflexive.mul_eq_zero R _ h _ _ he hae,
   fun h ↦ ⟨fun {a e} he hae y ↦ by
     simpa only [mul_assoc] using h (y * a) e he fun x ↦ by
       rw [mul_assoc, mul_assoc, ← mul_assoc a x e, hae x, mul_zero]⟩⟩

/-- The zero left ideal `(⊥ : Ideal R)` is idempotent reflexive if and only if `R` is right
idempotent reflexive. -/
@[simp, grind =] theorem _root_.Ideal.isIdempotentReflexive_bot_iff :
    (⊥ : Ideal R).IsIdempotentReflexive ↔ Ring.IsRightIdempotentReflexive R := by
  simp only [Ideal.isIdempotentReflexive_iff, Ring.isRightIdempotentReflexive_iff, Ideal.mem_bot]

/-- In a right idempotent reflexive semiring `R`, `(⊥ : Ideal R)` is idempotent reflexive. -/
instance _root_.Ideal.instIsIdempotentReflexiveBot [Ring.IsRightIdempotentReflexive R] :
    (⊥ : Ideal R).IsIdempotentReflexive :=
  Ideal.isIdempotentReflexive_bot_iff.mpr inferInstance

/-- Unfolding characterization of `Ring.IsLeftIdempotentReflexive`. -/
@[grind =] theorem isLeftIdempotentReflexive_iff :
    Ring.IsLeftIdempotentReflexive R ↔
      ∀ ⦃a e : R⦄, IsIdempotentElem e → (∀ x : R, e * x * a = 0) → ∀ x : R, a * x * e = 0 :=
  ⟨fun h ↦ h.mul_idempotent_eq_zero_of_forall_mul_eq_zero, fun h ↦ ⟨h⟩⟩

variable (R) in
/-- Propositional equality unfolding `Ring.IsLeftIdempotentReflexive`. -/
theorem isLeftIdempotentReflexive_def :
    Ring.IsLeftIdempotentReflexive R =
      (∀ ⦃a e : R⦄, IsIdempotentElem e → (∀ x : R, e * x * a = 0) → ∀ x : R, a * x * e = 0) :=
  propext isLeftIdempotentReflexive_iff

/-- In a left idempotent reflexive semiring, `IsIdempotentElem e` and `∀ x, e * x * a = 0` imply
`a * e = 0`. -/
theorem IsLeftIdempotentReflexive.mul_idempotent_eq_zero [Ring.IsLeftIdempotentReflexive R]
    {a e : R} (he : IsIdempotentElem e) (h : ∀ x : R, e * x * a = 0) : a * e = 0 := by
  simpa only [mul_one] using
    IsLeftIdempotentReflexive.mul_idempotent_eq_zero_of_forall_mul_eq_zero he h 1

/-- Unital simplification of `Ring.IsLeftIdempotentReflexive`: `R` is left idempotent reflexive
iff `IsIdempotentElem e → (∀ x : R, e * x * a = 0) → a * e = 0` for all `a, e : R`. -/
theorem isLeftIdempotentReflexive_iff_mul_eq_zero :
    Ring.IsLeftIdempotentReflexive R ↔
      ∀ a e : R, IsIdempotentElem e → (∀ x : R, e * x * a = 0) → a * e = 0 :=
  ⟨fun h _ _ he hea ↦ @IsLeftIdempotentReflexive.mul_idempotent_eq_zero R _ h _ _ he hea,
   fun h ↦ ⟨fun {a e} he hea y ↦ h (a * y) e he fun x ↦ by
     rw [← mul_assoc, hea x, zero_mul]⟩⟩

/-- Conjunction characterization of `Ring.IsIdempotentReflexive`. -/
@[grind =] theorem isIdempotentReflexive_iff :
    Ring.IsIdempotentReflexive R ↔
      Ring.IsLeftIdempotentReflexive R ∧ Ring.IsRightIdempotentReflexive R :=
  ⟨fun h ↦ ⟨h.toIsLeftIdempotentReflexive, h.toIsRightIdempotentReflexive⟩,
   fun ⟨hl, hr⟩ ↦ @IsIdempotentReflexive.mk R _ hl hr⟩

variable (R) in
/-- Propositional equality unfolding `Ring.IsIdempotentReflexive`. -/
theorem isIdempotentReflexive_def :
    Ring.IsIdempotentReflexive R =
      (Ring.IsLeftIdempotentReflexive R ∧ Ring.IsRightIdempotentReflexive R) :=
  propext isIdempotentReflexive_iff

/-- Symmetric zero-sandwich equivalence characterizing `Ring.IsIdempotentReflexive`. -/
theorem isIdempotentReflexive_iff_forall_iff :
    Ring.IsIdempotentReflexive R ↔
      ∀ a e : R, IsIdempotentElem e →
        ((∀ x : R, a * x * e = 0) ↔ (∀ x : R, e * x * a = 0)) := by
  rw [isIdempotentReflexive_iff, isLeftIdempotentReflexive_iff, isRightIdempotentReflexive_iff]
  exact ⟨fun ⟨hl, hr⟩ a e he ↦ ⟨fun hae ↦ hr he hae, fun hea ↦ hl he hea⟩,
    fun h ↦ ⟨fun {a e} he hea ↦ (h a e he).mpr hea, fun {a e} he hae ↦ (h a e he).mp hae⟩⟩

/-- In an idempotent reflexive semiring, `∀ x, a * x * e = 0` and `∀ x, e * x * a = 0` are
equivalent for every idempotent `e : R`. -/
theorem IsIdempotentReflexive.forall_mul_idempotent_eq_zero_iff [Ring.IsIdempotentReflexive R]
    {a e : R} (he : IsIdempotentElem e) :
    (∀ x : R, a * x * e = 0) ↔ ∀ x : R, e * x * a = 0 :=
  isIdempotentReflexive_iff_forall_iff.mp inferInstance a e he

/-! ### 3. Annihilator Characterizations, Hierarchy Implications, Quotients, and Permanence -/

/-- `a` lies in `Ring.leftAnnihilator (Ideal.span {b})` iff `∀ x : R, a * x * b = 0`. -/
@[grind =] theorem mem_leftAnnihilator_span_singleton {a b : R} :
    a ∈ Ring.leftAnnihilator ((Ideal.span {b} : Ideal R) : Set R) ↔ ∀ x : R, a * x * b = 0 := by
  rw [Ring.mem_leftAnnihilator]
  refine ⟨fun h x ↦ by
      rw [mul_assoc]; exact h (x * b) (Ideal.mul_mem_left _ x (Ideal.mem_span_singleton_self b)),
    fun h s hs ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton'.mp hs
  rw [← mul_assoc, h x]

/-- `b` lies in `Ring.rightAnnihilator (Submodule.span Rᵐᵒᵖ {a})` iff `∀ x : R, a * x * b = 0`. -/
@[grind =] theorem mem_rightAnnihilator_span_singleton {a b : R} :
    b ∈ Ring.rightAnnihilator ((Submodule.span Rᵐᵒᵖ ({a} : Set R) : Submodule Rᵐᵒᵖ R) : Set R) ↔
      ∀ x : R, a * x * b = 0 := by
  rw [Ring.mem_rightAnnihilator]
  refine ⟨fun h x ↦ h (a * x)
      (MulOpposite.smul_eq_mul_unop (MulOpposite.op x) a ▸
        Submodule.smul_mem _ (MulOpposite.op x) (Submodule.subset_span (Set.mem_singleton a))),
    fun h s hs ↦ ?_⟩
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hs
  rw [MulOpposite.smul_eq_mul_unop, h r.unop]

/-- Left-annihilator characterization of `Ring.IsReflexive`: `a ∈ ℓ_R(R b) → b ∈ ℓ_R(R a)`. -/
theorem isReflexive_iff_leftAnnihilator_span_singleton :
    Ring.IsReflexive R ↔
      ∀ a b : R, a ∈ Ring.leftAnnihilator ((Ideal.span {b} : Ideal R) : Set R) →
        b ∈ Ring.leftAnnihilator ((Ideal.span {a} : Ideal R) : Set R) := by
  simp only [isReflexive_iff, mem_leftAnnihilator_span_singleton]

/-- Right-annihilator characterization of `Ring.IsReflexive`: `b ∈ r_R(a R) → a ∈ r_R(b R)`. -/
theorem isReflexive_iff_rightAnnihilator_span_singleton :
    Ring.IsReflexive R ↔
      ∀ a b : R,
        b ∈ Ring.rightAnnihilator
            ((Submodule.span Rᵐᵒᵖ ({a} : Set R) : Submodule Rᵐᵒᵖ R) : Set R) →
          a ∈ Ring.rightAnnihilator
              ((Submodule.span Rᵐᵒᵖ ({b} : Set R) : Submodule Rᵐᵒᵖ R) : Set R) := by
  simp only [isReflexive_iff, mem_rightAnnihilator_span_singleton]

/-- Mason's left-ideal product characterization of reflexive semirings: `I * J = ⊥ → J * I = ⊥`
for all left ideals `I, J : Ideal R`. -/
theorem isReflexive_iff_ideal_mul_eq_bot :
    Ring.IsReflexive R ↔ ∀ I J : Ideal R, I * J = ⊥ → J * I = ⊥ := by
  simp only [← Ideal.isReflexive_bot_iff, Ideal.isReflexive_iff_mul_le, le_bot_iff]

/-- Left-annihilator characterization of `Ring.IsRightIdempotentReflexive`:
`a ∈ ℓ_R(R e) → e ∈ ℓ_R(R a)` for every idempotent `e : R`. -/
theorem isRightIdempotentReflexive_iff_leftAnnihilator :
    Ring.IsRightIdempotentReflexive R ↔
      ∀ a e : R, IsIdempotentElem e →
        a ∈ Ring.leftAnnihilator ((Ideal.span {e} : Ideal R) : Set R) →
          e ∈ Ring.leftAnnihilator ((Ideal.span {a} : Ideal R) : Set R) := by
  simp only [isRightIdempotentReflexive_iff, mem_leftAnnihilator_span_singleton]

/-- Right-annihilator characterization of `Ring.IsRightIdempotentReflexive`:
`e ∈ r_R(a R) → a ∈ r_R(e R)` for every idempotent `e : R`. -/
theorem isRightIdempotentReflexive_iff_rightAnnihilator :
    Ring.IsRightIdempotentReflexive R ↔
      ∀ a e : R, IsIdempotentElem e →
        e ∈ Ring.rightAnnihilator
            ((Submodule.span Rᵐᵒᵖ ({a} : Set R) : Submodule Rᵐᵒᵖ R) : Set R) →
          a ∈ Ring.rightAnnihilator
              ((Submodule.span Rᵐᵒᵖ ({e} : Set R) : Submodule Rᵐᵒᵖ R) : Set R) := by
  simp only [isRightIdempotentReflexive_iff, mem_rightAnnihilator_span_singleton]

/-- Left-annihilator characterization of `Ring.IsLeftIdempotentReflexive`:
`e ∈ ℓ_R(R a) → a ∈ ℓ_R(R e)` for every idempotent `e : R`. -/
theorem isLeftIdempotentReflexive_iff_leftAnnihilator :
    Ring.IsLeftIdempotentReflexive R ↔
      ∀ a e : R, IsIdempotentElem e →
        e ∈ Ring.leftAnnihilator ((Ideal.span {a} : Ideal R) : Set R) →
          a ∈ Ring.leftAnnihilator ((Ideal.span {e} : Ideal R) : Set R) := by
  simp only [isLeftIdempotentReflexive_iff, mem_leftAnnihilator_span_singleton]

/-- Right-annihilator characterization of `Ring.IsLeftIdempotentReflexive`:
`a ∈ r_R(e R) → e ∈ r_R(a R)` for every idempotent `e : R`. -/
theorem isLeftIdempotentReflexive_iff_rightAnnihilator :
    Ring.IsLeftIdempotentReflexive R ↔
      ∀ a e : R, IsIdempotentElem e →
        a ∈ Ring.rightAnnihilator
            ((Submodule.span Rᵐᵒᵖ ({e} : Set R) : Submodule Rᵐᵒᵖ R) : Set R) →
          e ∈ Ring.rightAnnihilator
              ((Submodule.span Rᵐᵒᵖ ({a} : Set R) : Submodule Rᵐᵒᵖ R) : Set R) := by
  simp only [isLeftIdempotentReflexive_iff, mem_rightAnnihilator_span_singleton]

/-- Left-annihilator equivalence characterizing `Ring.IsIdempotentReflexive`:
`a ∈ ℓ_R(R e) ↔ e ∈ ℓ_R(R a)` for every idempotent `e : R`. -/
theorem isIdempotentReflexive_iff_leftAnnihilator :
    Ring.IsIdempotentReflexive R ↔
      ∀ a e : R, IsIdempotentElem e →
        (a ∈ Ring.leftAnnihilator ((Ideal.span {e} : Ideal R) : Set R) ↔
          e ∈ Ring.leftAnnihilator ((Ideal.span {a} : Ideal R) : Set R)) := by
  simp only [isIdempotentReflexive_iff_forall_iff, mem_leftAnnihilator_span_singleton]

/-- Every reflexive semiring is idempotent reflexive. -/
instance instIsIdempotentReflexiveOfIsReflexive [Ring.IsReflexive R] :
    Ring.IsIdempotentReflexive R where
  mul_idempotent_eq_zero_of_forall_mul_eq_zero {_ _} _ hea :=
    IsReflexive.mul_eq_zero_of_forall_mul_eq_zero hea
  mul_eq_zero_of_forall_mul_idempotent_eq_zero {_ _} _ hae :=
    IsReflexive.mul_eq_zero_of_forall_mul_eq_zero hae

/-- Every reversible semiring (`a * b = 0 → b * a = 0`) is reflexive. -/
instance instIsReflexiveOfIsReversible [Ring.IsReversible R] : Ring.IsReflexive R where
  mul_eq_zero_of_forall_mul_eq_zero {a b} hab y := by
    have hab0 : a * b = 0 := by simpa only [mul_one] using hab 1
    exact Ring.IsReversible.mul_zero_comm (by rw [← mul_assoc, hab0, zero_mul])

/-- Every abelian (`Ring.IsIdempotentCentral`) semiring is idempotent reflexive. -/
instance instIsIdempotentReflexiveOfIsIdempotentCentral [Ring.IsIdempotentCentral R] :
    Ring.IsIdempotentReflexive R where
  mul_idempotent_eq_zero_of_forall_mul_eq_zero {a e} he hea x := by
    have hea0 : e * a = 0 := by simpa only [mul_one] using hea 1
    have hae0 : a * e = 0 :=
      (Ring.IsIdempotentCentral.commute_of_isIdempotentElem he a).symm.eq.trans hea0
    rw [mul_assoc, ← (Ring.IsIdempotentCentral.commute_of_isIdempotentElem he x).eq,
      ← mul_assoc, hae0, zero_mul]
  mul_eq_zero_of_forall_mul_idempotent_eq_zero {a e} he hae x := by
    have hae0 : a * e = 0 := by simpa only [mul_one] using hae 1
    have hea0 : e * a = 0 :=
      (Ring.IsIdempotentCentral.commute_of_isIdempotentElem he a).eq.trans hae0
    rw [(Ring.IsIdempotentCentral.commute_of_isIdempotentElem he x).eq, mul_assoc, hea0, mul_zero]

end SemiringAPI

section RingHierarchyAndQuotient
variable {R : Type*} [Ring R]

/-- Every semiprime ring (`IsSemiprimeRing R`) is reflexive: if `∀ x, a * x * b = 0`, then
`(b * y * a) * z * (b * y * a) = b * y * (a * z * b) * y * a = 0` for all `z`. -/
instance instIsReflexiveOfIsSemiprime [h : IsSemiprimeRing R] : Ring.IsReflexive R where
  mul_eq_zero_of_forall_mul_eq_zero {a b} hab y :=
    isSemiprimeRing_iff_forall_mul_mul_eq_zero.mp h (b * y * a) fun z ↦ by
      calc (b * y * a) * z * (b * y * a) = b * y * (a * z * b) * y * a := by simp only [mul_assoc]
        _ = 0 := by rw [hab z, mul_zero, zero_mul, zero_mul]

variable (R) in
/-- Every semicommutative ring is abelian and therefore idempotent reflexive. -/
theorem isIdempotentReflexive_of_isSemicommutative [Ring.IsSemicommutative R] :
    Ring.IsIdempotentReflexive R :=
  inferInstance

/-- **Quotient Criterion for Reflexive Two-Sided Ideals**: for any two-sided ideal `I` of a ring
`R`, the quotient ring `R ⧸ I` is reflexive if and only if `I` is a reflexive ideal of `R`. -/
theorem isReflexive_quotient_iff {I : Ideal R} [I.IsTwoSided] :
    Ring.IsReflexive (R ⧸ I) ↔ I.IsReflexive := by
  let π : R →+* R ⧸ I := Ideal.Quotient.mk I
  refine ⟨fun h ↦ ⟨fun {a b} hab y ↦ (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp ?_⟩,
    fun hI ↦ ⟨fun {qa qb} hqaqb qy ↦ ?_⟩⟩
  · have h0 : ∀ q : R ⧸ I, π a * q * π b = 0 := by
      intro q; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact (by simp only [← map_mul] : π a * π x * π b = π (a * x * b)).trans
        ((Ideal.Quotient.eq_zero_iff_mem (I := I)).mpr (hab x))
    simpa only [map_mul] using h.mul_eq_zero_of_forall_mul_eq_zero h0 (π y)
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective qa
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective qb
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective qy
    have hab : ∀ x : R, a * x * b ∈ I := fun x ↦
      (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp (by simpa only [map_mul] using hqaqb (π x))
    exact (by simp only [← map_mul] : π b * π y * π a = π (b * y * a)).trans
      ((Ideal.Quotient.eq_zero_iff_mem (I := I)).mpr (hI.mul_mem_of_forall_mul_mem hab y))

/-- The quotient `R ⧸ I` of a ring `R` by a reflexive two-sided ideal `I` is a reflexive ring. -/
instance _root_.Ideal.Quotient.instIsReflexive (I : Ideal R) [I.IsTwoSided] [I.IsReflexive] :
    Ring.IsReflexive (R ⧸ I) :=
  isReflexive_quotient_iff.mpr inferInstance

/-- If the quotient ring `R ⧸ I` by a two-sided ideal `I` is right idempotent reflexive, then `I`
is an idempotent reflexive ideal of `R`. -/
theorem _root_.Ideal.isIdempotentReflexive_of_isRightIdempotentReflexive_quotient
    {I : Ideal R} [I.IsTwoSided] (h : Ring.IsRightIdempotentReflexive (R ⧸ I)) :
    I.IsIdempotentReflexive := by
  let π : R →+* R ⧸ I := Ideal.Quotient.mk I
  refine ⟨fun {a e} he hae y ↦ (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp ?_⟩
  have h0 : ∀ q : R ⧸ I, π a * q * π e = 0 := by
    intro q; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact (by simp only [← map_mul] : π a * π x * π e = π (a * x * e)).trans
      ((Ideal.Quotient.eq_zero_iff_mem (I := I)).mpr (hae x))
  simpa only [map_mul] using
    h.mul_eq_zero_of_forall_mul_idempotent_eq_zero (he.map π) h0 (π y)

/-- Under idempotent lifting modulo a two-sided ideal `I` (Kim–Baek, 2005, Proposition 2.6),
`R ⧸ I` is right idempotent reflexive if and only if `I` is an idempotent reflexive ideal of `R`. -/
theorem isRightIdempotentReflexive_quotient_iff_of_lifts {I : Ideal R} [I.IsTwoSided]
    (hlift : ∀ q : R ⧸ I, IsIdempotentElem q → ∃ e : R, IsIdempotentElem e ∧
      Ideal.Quotient.mk I e = q) :
    Ring.IsRightIdempotentReflexive (R ⧸ I) ↔ I.IsIdempotentReflexive := by
  let π : R →+* R ⧸ I := Ideal.Quotient.mk I
  refine ⟨Ideal.isIdempotentReflexive_of_isRightIdempotentReflexive_quotient,
    fun hI ↦ ⟨fun {qa qe} hqe hqae qy ↦ ?_⟩⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective qa
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective qy
  obtain ⟨e, he, rfl⟩ := hlift qe hqe
  have hae : ∀ x : R, a * x * e ∈ I := fun x ↦
    (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp (by simpa only [map_mul] using hqae (π x))
  exact (by simp only [← map_mul] : π e * π y * π a = π (e * y * a)).trans
    ((Ideal.Quotient.eq_zero_iff_mem (I := I)).mpr (hI.mul_mem_of_isIdempotentElem he hae y))

end RingHierarchyAndQuotient

section Permanence
variable {R S : Type*} [Semiring R] [Semiring S]

/-- Opposite semirings of reflexive semirings are reflexive. -/
instance instIsReflexiveMulOpposite [Ring.IsReflexive R] : Ring.IsReflexive Rᵐᵒᵖ where
  mul_eq_zero_of_forall_mul_eq_zero {a b} hab y :=
    MulOpposite.unop_injective <| by
      simpa only [MulOpposite.unop_mul, MulOpposite.unop_zero, MulOpposite.unop_op, mul_assoc] using
        IsReflexive.mul_eq_zero_of_forall_mul_eq_zero (a := b.unop) (b := a.unop)
          (fun x ↦ by
            simpa only [MulOpposite.unop_mul, MulOpposite.unop_zero, MulOpposite.unop_op,
              mul_assoc] using congrArg MulOpposite.unop (hab (MulOpposite.op x))) y.unop

/-- `Rᵐᵒᵖ` is reflexive if and only if `R` is reflexive. -/
@[simp] theorem _root_.MulOpposite.isReflexive_iff :
    Ring.IsReflexive Rᵐᵒᵖ ↔ Ring.IsReflexive R :=
  ⟨fun h ↦ ⟨fun {a b} hab y ↦ by
    simpa only [MulOpposite.unop_mul, MulOpposite.unop_zero, MulOpposite.unop_op, mul_assoc] using
      congrArg MulOpposite.unop
        (h.mul_eq_zero_of_forall_mul_eq_zero (a := MulOpposite.op b) (b := MulOpposite.op a)
          (fun x ↦ MulOpposite.unop_injective <| by
            simpa only [MulOpposite.unop_mul, MulOpposite.unop_zero, MulOpposite.unop_op,
              mul_assoc] using hab x.unop) (MulOpposite.op y))⟩,
   fun _ ↦ inferInstance⟩

/-- If `R` is right idempotent reflexive, then `Rᵐᵒᵖ` is left idempotent reflexive. -/
instance instIsLeftIdempotentReflexiveMulOpposite [Ring.IsRightIdempotentReflexive R] :
    Ring.IsLeftIdempotentReflexive Rᵐᵒᵖ where
  mul_idempotent_eq_zero_of_forall_mul_eq_zero {a e} he hea y :=
    MulOpposite.unop_injective <| by
      simpa only [MulOpposite.unop_mul, MulOpposite.unop_zero, MulOpposite.unop_op, mul_assoc] using
        IsRightIdempotentReflexive.mul_eq_zero_of_forall_mul_idempotent_eq_zero
          (a := a.unop) (e := e.unop) (congrArg MulOpposite.unop he.eq)
          (fun x ↦ by
            simpa only [MulOpposite.unop_mul, MulOpposite.unop_zero, MulOpposite.unop_op,
              mul_assoc] using congrArg MulOpposite.unop (hea (MulOpposite.op x))) y.unop

/-- Opposite-ring duality: `Rᵐᵒᵖ` is left idempotent reflexive iff `R` is right idempotent
reflexive. -/
@[simp] theorem _root_.MulOpposite.isLeftIdempotentReflexive_iff :
    Ring.IsLeftIdempotentReflexive Rᵐᵒᵖ ↔ Ring.IsRightIdempotentReflexive R :=
  ⟨fun h ↦ ⟨fun {a e} he hae y ↦ by
    simpa only [MulOpposite.unop_mul, MulOpposite.unop_zero, MulOpposite.unop_op, mul_assoc] using
      congrArg MulOpposite.unop
        (h.mul_idempotent_eq_zero_of_forall_mul_eq_zero
          (a := MulOpposite.op a) (e := MulOpposite.op e) he.op
          (fun x ↦ MulOpposite.unop_injective <| by
            simpa only [MulOpposite.unop_mul, MulOpposite.unop_zero, MulOpposite.unop_op,
              mul_assoc] using hae x.unop) (MulOpposite.op y))⟩,
   fun _ ↦ inferInstance⟩

/-- If `R` is left idempotent reflexive, then `Rᵐᵒᵖ` is right idempotent reflexive. -/
instance instIsRightIdempotentReflexiveMulOpposite [Ring.IsLeftIdempotentReflexive R] :
    Ring.IsRightIdempotentReflexive Rᵐᵒᵖ where
  mul_eq_zero_of_forall_mul_idempotent_eq_zero {a e} he hae y :=
    MulOpposite.unop_injective <| by
      simpa only [MulOpposite.unop_mul, MulOpposite.unop_zero, MulOpposite.unop_op, mul_assoc] using
        IsLeftIdempotentReflexive.mul_idempotent_eq_zero_of_forall_mul_eq_zero
          (a := a.unop) (e := e.unop) (congrArg MulOpposite.unop he.eq)
          (fun x ↦ by
            simpa only [MulOpposite.unop_mul, MulOpposite.unop_zero, MulOpposite.unop_op,
              mul_assoc] using congrArg MulOpposite.unop (hae (MulOpposite.op x))) y.unop

/-- Opposite-ring duality: `Rᵐᵒᵖ` is right idempotent reflexive iff `R` is left idempotent
reflexive. -/
@[simp] theorem _root_.MulOpposite.isRightIdempotentReflexive_iff :
    Ring.IsRightIdempotentReflexive Rᵐᵒᵖ ↔ Ring.IsLeftIdempotentReflexive R :=
  ⟨fun h ↦ ⟨fun {a e} he hea y ↦ by
    simpa only [MulOpposite.unop_mul, MulOpposite.unop_zero, MulOpposite.unop_op, mul_assoc] using
      congrArg MulOpposite.unop
        (h.mul_eq_zero_of_forall_mul_idempotent_eq_zero
          (a := MulOpposite.op a) (e := MulOpposite.op e) he.op
          (fun x ↦ MulOpposite.unop_injective <| by
            simpa only [MulOpposite.unop_mul, MulOpposite.unop_zero, MulOpposite.unop_op,
              mul_assoc] using hea x.unop) (MulOpposite.op y))⟩,
   fun _ ↦ inferInstance⟩

/-- Opposite semirings of idempotent reflexive semirings are idempotent reflexive. -/
instance instIsIdempotentReflexiveMulOpposite [Ring.IsIdempotentReflexive R] :
    Ring.IsIdempotentReflexive Rᵐᵒᵖ where

/-- `Rᵐᵒᵖ` is idempotent reflexive if and only if `R` is idempotent reflexive. -/
@[simp] theorem _root_.MulOpposite.isIdempotentReflexive_iff :
    Ring.IsIdempotentReflexive Rᵐᵒᵖ ↔ Ring.IsIdempotentReflexive R := by
  rw [Ring.isIdempotentReflexive_iff, Ring.isIdempotentReflexive_iff,
    MulOpposite.isLeftIdempotentReflexive_iff, MulOpposite.isRightIdempotentReflexive_iff,
    and_comm]

private theorem isReflexive_of_ringEquiv (σ : R ≃+* S) (hS : Ring.IsReflexive S) :
    Ring.IsReflexive R :=
  ⟨fun {a b} hab y ↦ (map_eq_zero_iff σ σ.injective).mp <| by
    simpa only [map_mul] using hS.mul_eq_zero_of_forall_mul_eq_zero (a := σ a) (b := σ b)
      (fun z ↦ by
        rw [← σ.apply_symm_apply z, ← map_mul, ← map_mul, hab (σ.symm z), map_zero])
      (σ y)⟩

private theorem isRightIdempotentReflexive_of_ringEquiv (σ : R ≃+* S)
    (hS : Ring.IsRightIdempotentReflexive S) : Ring.IsRightIdempotentReflexive R :=
  ⟨fun {a e} he hae y ↦ (map_eq_zero_iff σ σ.injective).mp <| by
    simpa only [map_mul] using
      hS.mul_eq_zero_of_forall_mul_idempotent_eq_zero (a := σ a) (e := σ e) (he.map σ)
        (fun z ↦ by
          rw [← σ.apply_symm_apply z, ← map_mul, ← map_mul, hae (σ.symm z), map_zero])
        (σ y)⟩

private theorem isLeftIdempotentReflexive_of_ringEquiv (σ : R ≃+* S)
    (hS : Ring.IsLeftIdempotentReflexive S) : Ring.IsLeftIdempotentReflexive R :=
  ⟨fun {a e} he hea y ↦ (map_eq_zero_iff σ σ.injective).mp <| by
    simpa only [map_mul] using
      hS.mul_idempotent_eq_zero_of_forall_mul_eq_zero (a := σ a) (e := σ e) (he.map σ)
        (fun z ↦ by
          rw [← σ.apply_symm_apply z, ← map_mul, ← map_mul, hea (σ.symm z), map_zero])
        (σ y)⟩

/-- Ring isomorphisms preserve and reflect `Ring.IsReflexive`. -/
theorem _root_.RingEquiv.isReflexive_iff (σ : R ≃+* S) :
    Ring.IsReflexive R ↔ Ring.IsReflexive S :=
  ⟨isReflexive_of_ringEquiv σ.symm, isReflexive_of_ringEquiv σ⟩

/-- Ring isomorphisms preserve and reflect `Ring.IsRightIdempotentReflexive`. -/
theorem _root_.RingEquiv.isRightIdempotentReflexive_iff (σ : R ≃+* S) :
    Ring.IsRightIdempotentReflexive R ↔ Ring.IsRightIdempotentReflexive S :=
  ⟨isRightIdempotentReflexive_of_ringEquiv σ.symm, isRightIdempotentReflexive_of_ringEquiv σ⟩

/-- Ring isomorphisms preserve and reflect `Ring.IsLeftIdempotentReflexive`. -/
theorem _root_.RingEquiv.isLeftIdempotentReflexive_iff (σ : R ≃+* S) :
    Ring.IsLeftIdempotentReflexive R ↔ Ring.IsLeftIdempotentReflexive S :=
  ⟨isLeftIdempotentReflexive_of_ringEquiv σ.symm, isLeftIdempotentReflexive_of_ringEquiv σ⟩

/-- Ring isomorphisms preserve and reflect `Ring.IsIdempotentReflexive`. -/
theorem _root_.RingEquiv.isIdempotentReflexive_iff (σ : R ≃+* S) :
    Ring.IsIdempotentReflexive R ↔ Ring.IsIdempotentReflexive S := by
  rw [Ring.isIdempotentReflexive_iff, Ring.isIdempotentReflexive_iff,
    σ.isLeftIdempotentReflexive_iff, σ.isRightIdempotentReflexive_iff]

/-- Binary products of reflexive semirings are reflexive. -/
instance instIsReflexiveProd [Ring.IsReflexive R] [Ring.IsReflexive S] :
    Ring.IsReflexive (R × S) :=
  ⟨fun {_ _} hab y ↦ Prod.ext
    (IsReflexive.mul_eq_zero_of_forall_mul_eq_zero (fun x ↦ congrArg Prod.fst (hab (x, 0))) y.1)
    (IsReflexive.mul_eq_zero_of_forall_mul_eq_zero (fun x ↦ congrArg Prod.snd (hab (0, x))) y.2)⟩

/-- `R × S` is reflexive if and only if both `R` and `S` are reflexive. -/
@[simp, grind =] theorem _root_.Prod.isReflexive_iff :
    Ring.IsReflexive (R × S) ↔ Ring.IsReflexive R ∧ Ring.IsReflexive S :=
  ⟨fun h ↦
    ⟨⟨fun {a b} hab y ↦ congrArg Prod.fst <|
        h.mul_eq_zero_of_forall_mul_eq_zero (a := (a, 0)) (b := (b, 0))
          (fun z ↦ Prod.ext (hab z.1) (by simp)) (y, 0)⟩,
     ⟨fun {a b} hab y ↦ congrArg Prod.snd <|
        h.mul_eq_zero_of_forall_mul_eq_zero (a := (0, a)) (b := (0, b))
          (fun z ↦ Prod.ext (by simp) (hab z.2)) (0, y)⟩⟩,
   fun ⟨_, _⟩ ↦ inferInstance⟩

/-- Binary products of right idempotent reflexive semirings are right idempotent reflexive. -/
instance instIsRightIdempotentReflexiveProd [Ring.IsRightIdempotentReflexive R]
    [Ring.IsRightIdempotentReflexive S] : Ring.IsRightIdempotentReflexive (R × S) :=
  ⟨fun {_ _} he hae y ↦ Prod.ext
    (IsRightIdempotentReflexive.mul_eq_zero_of_forall_mul_idempotent_eq_zero
      (congrArg Prod.fst he.eq) (fun x ↦ congrArg Prod.fst (hae (x, 0))) y.1)
    (IsRightIdempotentReflexive.mul_eq_zero_of_forall_mul_idempotent_eq_zero
      (congrArg Prod.snd he.eq) (fun x ↦ congrArg Prod.snd (hae (0, x))) y.2)⟩

/-- `R × S` is right idempotent reflexive iff both `R` and `S` are right idempotent reflexive. -/
@[simp, grind =] theorem _root_.Prod.isRightIdempotentReflexive_iff :
    Ring.IsRightIdempotentReflexive (R × S) ↔
      Ring.IsRightIdempotentReflexive R ∧ Ring.IsRightIdempotentReflexive S :=
  ⟨fun h ↦
    ⟨⟨fun {a e} he hae y ↦ congrArg Prod.fst <|
        h.mul_eq_zero_of_forall_mul_idempotent_eq_zero (a := (a, 0)) (e := (e, 0))
          (Prod.ext he.eq (zero_mul 0)) (fun z ↦ Prod.ext (hae z.1) (by simp)) (y, 0)⟩,
     ⟨fun {a e} he hae y ↦ congrArg Prod.snd <|
        h.mul_eq_zero_of_forall_mul_idempotent_eq_zero (a := (0, a)) (e := (0, e))
          (Prod.ext (zero_mul 0) he.eq) (fun z ↦ Prod.ext (by simp) (hae z.2)) (0, y)⟩⟩,
   fun ⟨_, _⟩ ↦ inferInstance⟩

/-- Binary products of left idempotent reflexive semirings are left idempotent reflexive. -/
instance instIsLeftIdempotentReflexiveProd [Ring.IsLeftIdempotentReflexive R]
    [Ring.IsLeftIdempotentReflexive S] : Ring.IsLeftIdempotentReflexive (R × S) :=
  ⟨fun {_ _} he hea y ↦ Prod.ext
    (IsLeftIdempotentReflexive.mul_idempotent_eq_zero_of_forall_mul_eq_zero
      (congrArg Prod.fst he.eq) (fun x ↦ congrArg Prod.fst (hea (x, 0))) y.1)
    (IsLeftIdempotentReflexive.mul_idempotent_eq_zero_of_forall_mul_eq_zero
      (congrArg Prod.snd he.eq) (fun x ↦ congrArg Prod.snd (hea (0, x))) y.2)⟩

/-- `R × S` is left idempotent reflexive iff both `R` and `S` are left idempotent reflexive. -/
@[simp, grind =] theorem _root_.Prod.isLeftIdempotentReflexive_iff :
    Ring.IsLeftIdempotentReflexive (R × S) ↔
      Ring.IsLeftIdempotentReflexive R ∧ Ring.IsLeftIdempotentReflexive S :=
  ⟨fun h ↦
    ⟨⟨fun {a e} he hea y ↦ congrArg Prod.fst <|
        h.mul_idempotent_eq_zero_of_forall_mul_eq_zero (a := (a, 0)) (e := (e, 0))
          (Prod.ext he.eq (zero_mul 0)) (fun z ↦ Prod.ext (hea z.1) (by simp)) (y, 0)⟩,
     ⟨fun {a e} he hea y ↦ congrArg Prod.snd <|
        h.mul_idempotent_eq_zero_of_forall_mul_eq_zero (a := (0, a)) (e := (0, e))
          (Prod.ext (zero_mul 0) he.eq) (fun z ↦ Prod.ext (by simp) (hea z.2)) (0, y)⟩⟩,
   fun ⟨_, _⟩ ↦ inferInstance⟩

/-- Binary products of idempotent reflexive semirings are idempotent reflexive. -/
instance instIsIdempotentReflexiveProd [Ring.IsIdempotentReflexive R]
    [Ring.IsIdempotentReflexive S] : Ring.IsIdempotentReflexive (R × S) where

/-- `R × S` is idempotent reflexive iff both `R` and `S` are idempotent reflexive. -/
@[simp, grind =] theorem _root_.Prod.isIdempotentReflexive_iff :
    Ring.IsIdempotentReflexive (R × S) ↔
      Ring.IsIdempotentReflexive R ∧ Ring.IsIdempotentReflexive S := by
  rw [Ring.isIdempotentReflexive_iff, Ring.isIdempotentReflexive_iff,
    Ring.isIdempotentReflexive_iff, Prod.isLeftIdempotentReflexive_iff,
    Prod.isRightIdempotentReflexive_iff]
  tauto

/-- Arbitrary indexed products of reflexive semirings are reflexive. -/
instance instIsReflexivePi {ι : Type*} {A : ι → Type*} [∀ i, Semiring (A i)]
    [∀ i, Ring.IsReflexive (A i)] : Ring.IsReflexive (∀ i, A i) :=
  ⟨fun {_ _} hab y ↦ by
    classical
    refine funext fun i ↦ IsReflexive.mul_eq_zero_of_forall_mul_eq_zero (fun x ↦ ?_) (y i)
    simpa only [Pi.mul_apply, Pi.single_eq_same, Pi.zero_apply] using
      congrFun (hab (Pi.single i x)) i⟩

/-- `∀ i, A i` is reflexive if and only if every factor `A i` is reflexive. -/
@[simp] theorem _root_.Pi.isReflexive_iff {ι : Type*} {A : ι → Type*} [∀ i, Semiring (A i)] :
    Ring.IsReflexive (∀ i, A i) ↔ ∀ i, Ring.IsReflexive (A i) := by
  classical
  refine ⟨fun h i ↦ ⟨fun {a b} hab y ↦ ?_⟩, fun _ ↦ inferInstance⟩
  have h0 : ∀ z : ∀ j, A j, Pi.single i a * z * Pi.single i b = 0 := fun z ↦ funext fun j ↦ by
    by_cases hj : j = i
    · subst hj; simpa only [Pi.mul_apply, Pi.single_eq_same, Pi.zero_apply] using hab (z j)
    · simp only [Pi.mul_apply, Pi.single_eq_of_ne hj, zero_mul, mul_zero, Pi.zero_apply]
  simpa only [Pi.mul_apply, Pi.single_eq_same, Pi.zero_apply] using
    congrFun (h.mul_eq_zero_of_forall_mul_eq_zero h0 (Pi.single i y)) i

/-- Arbitrary indexed products of right idempotent reflexive semirings are right idempotent
reflexive. -/
instance instIsRightIdempotentReflexivePi {ι : Type*} {A : ι → Type*} [∀ i, Semiring (A i)]
    [∀ i, Ring.IsRightIdempotentReflexive (A i)] :
    Ring.IsRightIdempotentReflexive (∀ i, A i) :=
  ⟨fun {_ _} he hae y ↦ by
    classical
    refine funext fun i ↦ IsRightIdempotentReflexive.mul_eq_zero_of_forall_mul_idempotent_eq_zero
      (Pi.isIdempotentElem_iff.mp he i) (fun x ↦ ?_) (y i)
    simpa only [Pi.mul_apply, Pi.single_eq_same, Pi.zero_apply] using
      congrFun (hae (Pi.single i x)) i⟩

/-- `∀ i, A i` is right idempotent reflexive iff every factor `A i` is right idempotent
reflexive. -/
@[simp] theorem _root_.Pi.isRightIdempotentReflexive_iff {ι : Type*} {A : ι → Type*}
    [∀ i, Semiring (A i)] :
    Ring.IsRightIdempotentReflexive (∀ i, A i) ↔
      ∀ i, Ring.IsRightIdempotentReflexive (A i) := by
  classical
  refine ⟨fun h i ↦ ⟨fun {a e} he hae y ↦ ?_⟩, fun _ ↦ inferInstance⟩
  have he' : IsIdempotentElem (Pi.single i e : ∀ j, A j) := Pi.isIdempotentElem_iff.mpr fun j ↦ by
    by_cases hj : j = i
    · subst hj; simpa only [Pi.single_eq_same] using he
    · simp only [Pi.single_eq_of_ne hj]; exact IsIdempotentElem.zero
  have h0 : ∀ z : ∀ j, A j, Pi.single i a * z * Pi.single i e = 0 := fun z ↦ funext fun j ↦ by
    by_cases hj : j = i
    · subst hj; simpa only [Pi.mul_apply, Pi.single_eq_same, Pi.zero_apply] using hae (z j)
    · simp only [Pi.mul_apply, Pi.single_eq_of_ne hj, zero_mul, mul_zero, Pi.zero_apply]
  simpa only [Pi.mul_apply, Pi.single_eq_same, Pi.zero_apply] using
    congrFun (h.mul_eq_zero_of_forall_mul_idempotent_eq_zero he' h0 (Pi.single i y)) i

/-- Arbitrary indexed products of left idempotent reflexive semirings are left idempotent
reflexive. -/
instance instIsLeftIdempotentReflexivePi {ι : Type*} {A : ι → Type*} [∀ i, Semiring (A i)]
    [∀ i, Ring.IsLeftIdempotentReflexive (A i)] :
    Ring.IsLeftIdempotentReflexive (∀ i, A i) :=
  ⟨fun {_ _} he hea y ↦ by
    classical
    refine funext fun i ↦ IsLeftIdempotentReflexive.mul_idempotent_eq_zero_of_forall_mul_eq_zero
      (Pi.isIdempotentElem_iff.mp he i) (fun x ↦ ?_) (y i)
    simpa only [Pi.mul_apply, Pi.single_eq_same, Pi.zero_apply] using
      congrFun (hea (Pi.single i x)) i⟩

/-- `∀ i, A i` is left idempotent reflexive iff every factor `A i` is left idempotent
reflexive. -/
@[simp] theorem _root_.Pi.isLeftIdempotentReflexive_iff {ι : Type*} {A : ι → Type*}
    [∀ i, Semiring (A i)] :
    Ring.IsLeftIdempotentReflexive (∀ i, A i) ↔
      ∀ i, Ring.IsLeftIdempotentReflexive (A i) := by
  classical
  refine ⟨fun h i ↦ ⟨fun {a e} he hea y ↦ ?_⟩, fun _ ↦ inferInstance⟩
  have he' : IsIdempotentElem (Pi.single i e : ∀ j, A j) := Pi.isIdempotentElem_iff.mpr fun j ↦ by
    by_cases hj : j = i
    · subst hj; simpa only [Pi.single_eq_same] using he
    · simp only [Pi.single_eq_of_ne hj]; exact IsIdempotentElem.zero
  have h0 : ∀ z : ∀ j, A j, Pi.single i e * z * Pi.single i a = 0 := fun z ↦ funext fun j ↦ by
    by_cases hj : j = i
    · subst hj; simpa only [Pi.mul_apply, Pi.single_eq_same, Pi.zero_apply] using hea (z j)
    · simp only [Pi.mul_apply, Pi.single_eq_of_ne hj, zero_mul, mul_zero, Pi.zero_apply]
  simpa only [Pi.mul_apply, Pi.single_eq_same, Pi.zero_apply] using
    congrFun (h.mul_idempotent_eq_zero_of_forall_mul_eq_zero he' h0 (Pi.single i y)) i

/-- Arbitrary indexed products of idempotent reflexive semirings are idempotent reflexive. -/
instance instIsIdempotentReflexivePi {ι : Type*} {A : ι → Type*} [∀ i, Semiring (A i)]
    [∀ i, Ring.IsIdempotentReflexive (A i)] : Ring.IsIdempotentReflexive (∀ i, A i) where

/-- `∀ i, A i` is idempotent reflexive iff every factor `A i` is idempotent reflexive. -/
@[simp] theorem _root_.Pi.isIdempotentReflexive_iff {ι : Type*} {A : ι → Type*}
    [∀ i, Semiring (A i)] :
    Ring.IsIdempotentReflexive (∀ i, A i) ↔ ∀ i, Ring.IsIdempotentReflexive (A i) := by
  simp only [Ring.isIdempotentReflexive_iff, Pi.isLeftIdempotentReflexive_iff,
    Pi.isRightIdempotentReflexive_iff, forall_and]

end Permanence
end Ring

/-! ### 4. Constant-Diagonal Triangular Subrings and Concrete Separation Witnesses -/

namespace Matrix
section ConstDiagAbelian

private theorem eq_zero_of_isIdempotentElem_add_nilpotent {A : Type*} [Ring A] {D N : A}
    (hD : IsIdempotentElem D) (hcomm : Commute D N) (hDN : IsIdempotentElem (D + N))
    {m : ℕ} (hNm : N ^ m = 0) : N = 0 := by
  let U : A := 1 - (D + D)
  have hUU : U * U = 1 := by
    have h2D : (D + D) * (D + D) = (D + D) + (D + D) := by
      rw [add_mul, mul_add, hD.eq]
    change (1 - (D + D)) * (1 - (D + D)) = 1
    rw [sub_mul, one_mul, mul_sub, mul_one, h2D]; abel
  have hUN : U * N = N * N := by
    have hexp : D + (D * N + D * N) + N * N = D + N := by
      calc D + (D * N + D * N) + N * N
          = D * D + D * N + N * D + N * N := by rw [hD.eq, hcomm.symm.eq]; abel
        _ = (D + N) * (D + N) := by rw [add_mul, mul_add, mul_add]; abel
        _ = D + N := hDN.eq
    calc (1 - (D + D)) * N = N - (D * N + D * N) := by rw [sub_mul, one_mul, add_mul]
      _ = (D + (D * N + D * N) + N * N) - D - (D * N + D * N) := by rw [hexp]; abel
      _ = N * N := by abel
  have hstep : N = U * (N * N) := by
    calc N = 1 * N := (one_mul N).symm
      _ = (U * U) * N := by rw [hUU]
      _ = U * (U * N) := mul_assoc U U N
      _ = U * (N * N) := by rw [hUN]
  have hind : ∀ k : ℕ, N = U ^ k * N ^ (k + 1) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      calc N = U ^ k * N ^ (k + 1) := ih
        _ = U ^ k * (N * N ^ k) := by rw [pow_succ']
        _ = U ^ k * ((U * (N * N)) * N ^ k) := by nth_rw 1 [hstep]
        _ = (U ^ k * U) * (N * (N * N ^ k)) := by simp only [mul_assoc]
        _ = U ^ (k + 1) * N ^ (k + 2) := by rw [← pow_succ, ← pow_succ', ← pow_succ']
  rw [hind m, pow_succ, hNm, zero_mul, mul_zero]

private theorem commute_diagonal_const_of_isIdempotentCentral {n : ℕ} {R : Type*} [Ring R]
    [Ring.IsIdempotentCentral R] {e : R} (he : IsIdempotentElem e)
    (X : Matrix (Fin n) (Fin n) R) :
    Commute (Matrix.diagonal fun _ : Fin n ↦ e) X :=
  Matrix.ext fun i j ↦ by
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    exact (Ring.IsIdempotentCentral.commute_of_isIdempotentElem he (X i j)).eq

/-- Over any abelian ring `R`, an element `M` of `Matrix.constDiagUpperTriangularSubring n R` is
idempotent if and only if `M` is a constant scalar matrix `Matrix.diagonal (fun _ ↦ e)` for some
idempotent `e : R`. -/
theorem isIdempotentElem_constDiagUpperTriangularSubring_iff {n : ℕ} {R : Type*} [Ring R]
    [Ring.IsIdempotentCentral R] {M : Matrix.constDiagUpperTriangularSubring n R} :
    IsIdempotentElem M ↔
      ∃ e : R, IsIdempotentElem e ∧
        (M : Matrix (Fin n) (Fin n) R) = Matrix.diagonal fun _ : Fin n ↦ e := by
  refine ⟨fun hM ↦ ?_, fun ⟨e, he, hMeq⟩ ↦ Subtype.ext <| by
    change M.val * M.val = M.val
    rw [hMeq, Matrix.diagonal_mul_diagonal]; simp only [he.eq]⟩
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨0, IsIdempotentElem.zero, Matrix.ext fun i ↦ Fin.elim0 i⟩
  · obtain ⟨hM_up, hM_diag⟩ := Matrix.mem_constDiagUpperTriangularSubring.mp M.property
    let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    let e : R := M.val i₀ i₀
    have hMsq : M.val * M.val = M.val := congrArg Subtype.val hM.eq
    have he : IsIdempotentElem e := by
      change M.val i₀ i₀ * M.val i₀ i₀ = M.val i₀ i₀
      rw [← Matrix.mul_apply_diag_of_isUpperTriangular hM_up hM_up i₀, hMsq]
    let D : Matrix (Fin n) (Fin n) R := Matrix.diagonal fun _ ↦ e
    let N : Matrix (Fin n) (Fin n) R := M.val - D
    have hD : IsIdempotentElem D := by
      change Matrix.diagonal (fun _ : Fin n ↦ e) * Matrix.diagonal (fun _ ↦ e) = _
      rw [Matrix.diagonal_mul_diagonal]; simp only [he.eq]; rfl
    have hDN_eq : D + N = M.val := add_sub_cancel D M.val
    have hN_strict : N.IsStrictlyUpperTriangular :=
      Matrix.isStrictlyUpperTriangular_iff_isUpperTriangular_and_diag.mpr
        ⟨hM_up.sub (Matrix.blockTriangular_diagonal _), fun i ↦ by
          change M.val i i - Matrix.diagonal (fun _ : Fin n ↦ e) i i = 0
          rw [hM_diag i i₀, Matrix.diagonal_apply_eq, sub_self]⟩
    have hNn : N ^ n = 0 := by
      simpa only [Fintype.card_fin] using
        Matrix.pow_card_eq_zero_of_apply_eq_zero_of_le (M := N) fun _ _ h ↦ hN_strict h
    have hN0 : N = 0 := eq_zero_of_isIdempotentElem_add_nilpotent hD
      (commute_diagonal_const_of_isIdempotentCentral he N)
      (hDN_eq.symm ▸ hMsq : IsIdempotentElem (D + N)) hNn
    exact ⟨e, he, sub_eq_zero.mp hN0⟩

/-- When `n ≠ 0` (`[NeZero n]`) and `R` is abelian, an element `M` of
`Matrix.constDiagUpperTriangularSubring n R` is idempotent iff `M.1 0 0` is idempotent in `R` and
`M.1 = Matrix.diagonal (fun _ ↦ M.1 0 0)`. -/
theorem isIdempotentElem_constDiagUpperTriangularSubring_iff_diag_zero {n : ℕ} [NeZero n]
    {R : Type*} [Ring R] [Ring.IsIdempotentCentral R]
    {M : Matrix.constDiagUpperTriangularSubring n R} :
    IsIdempotentElem M ↔
      IsIdempotentElem (M.val 0 0) ∧
        (M : Matrix (Fin n) (Fin n) R) = Matrix.diagonal fun _ : Fin n ↦ M.val 0 0 := by
  rw [isIdempotentElem_constDiagUpperTriangularSubring_iff]
  refine ⟨fun ⟨e, he, hMeq⟩ ↦ ?_, fun ⟨he, hMeq⟩ ↦ ⟨M.val 0 0, he, hMeq⟩⟩
  have he0 : M.val 0 0 = e := by rw [hMeq, Matrix.diagonal_apply_eq]
  exact ⟨he0 ▸ he, he0 ▸ hMeq⟩

/-- **Abelianity of Constant-Diagonal Upper-Triangular Matrix Subrings**: for every `n : ℕ` and
every abelian ring `R`, `Matrix.constDiagUpperTriangularSubring n R` is abelian (and hence
idempotent reflexive). -/
instance instIsIdempotentCentralConstDiagUpperTriangularSubring {n : ℕ} {R : Type*} [Ring R]
    [Ring.IsIdempotentCentral R] :
    Ring.IsIdempotentCentral (Matrix.constDiagUpperTriangularSubring n R) where
  mem_center_of_isIdempotentElem {M} hM := by
    obtain ⟨e, he, hMeq⟩ := isIdempotentElem_constDiagUpperTriangularSubring_iff.mp hM
    refine Subsemiring.mem_center_iff.mpr fun X ↦ Subtype.ext ?_
    change X.val * M.val = M.val * X.val
    rw [hMeq]
    exact (commute_diagonal_const_of_isIdempotentCentral he X.val).symm.eq

/-- For `n ≠ 0` (`[NeZero n]`), `Matrix.constDiagUpperTriangularSubring n R` is abelian if and only
if `R` is abelian. -/
theorem isIdempotentCentral_constDiagUpperTriangularSubring_iff {n : ℕ} [NeZero n] {R : Type*}
    [Ring R] :
    Ring.IsIdempotentCentral (Matrix.constDiagUpperTriangularSubring n R) ↔
      Ring.IsIdempotentCentral R := by
  refine ⟨fun h ↦ ⟨fun {e} he ↦ Subsemiring.mem_center_iff.mpr fun r ↦ ?_⟩,
    fun _ ↦ inferInstance⟩
  let De : Matrix.constDiagUpperTriangularSubring n R :=
    ⟨Matrix.diagonal fun _ ↦ e, Matrix.diagonal_const_mem_constDiagUpperTriangularSubring e⟩
  let Dr : Matrix.constDiagUpperTriangularSubring n R :=
    ⟨Matrix.diagonal fun _ ↦ r, Matrix.diagonal_const_mem_constDiagUpperTriangularSubring r⟩
  have hDe : IsIdempotentElem De := Subtype.ext <| by
    change Matrix.diagonal (fun _ : Fin n ↦ e) * Matrix.diagonal (fun _ ↦ e) =
      Matrix.diagonal (fun _ : Fin n ↦ e)
    rw [Matrix.diagonal_mul_diagonal]; simp only [he.eq]
  have hcomm := congrFun (congrFun (congrArg Subtype.val
    (Subsemiring.mem_center_iff.mp (h.mem_center_of_isIdempotentElem hDe) Dr)) 0) 0
  simpa only [Subring.coe_mul, De, Dr, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]
    using hcomm

/-- For every `n : ℕ` and every abelian ring `R`, the upper-Toeplitz subring
`Matrix.upperToeplitzSubring n R` is abelian (and hence idempotent reflexive). -/
instance instIsIdempotentCentralUpperToeplitzSubring {n : ℕ} {R : Type*} [Ring R]
    [Ring.IsIdempotentCentral R] :
    Ring.IsIdempotentCentral (Matrix.upperToeplitzSubring n R) where
  mem_center_of_isIdempotentElem {M} hM := by
    let ι := Subring.inclusion (Matrix.upperToeplitzSubring_le_constDiagUpperTriangularSubring
      (n := n) (R := R))
    have hM' : IsIdempotentElem (ι M) := hM.map ι
    refine Subsemiring.mem_center_iff.mpr fun X ↦ Subtype.ext ?_
    change (ι X * ι M).val = (ι M * ι X).val
    exact congrArg Subtype.val
      (Subsemiring.mem_center_iff.mp
        (Ring.IsIdempotentCentral.mem_center_of_isIdempotentElem hM') (ι X))

end ConstDiagAbelian

section SeparationWitnesses

private theorem single_one_mul_mul_single_one {m S : Type*} [Fintype m] [DecidableEq m]
    [Semiring S] (p q r s : m) (X : Matrix m m S) :
    Matrix.single p q (1 : S) * X * Matrix.single r s 1 = Matrix.single p s (X q r) := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single r]
  · rw [Matrix.mul_apply, Finset.sum_eq_single q]
    · by_cases hpi : p = i <;> by_cases hsj : s = j <;> simp [hpi, hsj]
    · intro l _ hlq; simp [hlq.symm]
    · intro hq; exact False.elim (hq (Finset.mem_univ q))
  · intro k _ hkr; simp [hkr.symm]
  · intro hr; exact False.elim (hr (Finset.mem_univ r))

private theorem mul_three_strictlyUpper_fin_three {R : Type*} [NonUnitalNonAssocSemiring R]
    {A B C : Matrix (Fin 3) (Fin 3) R} (hA : A.IsStrictlyUpperTriangular)
    (hB : B.IsStrictlyUpperTriangular) (hC : C.IsStrictlyUpperTriangular) :
    A * B * C = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hkj : k < j
  · rw [Matrix.mul_apply]
    suffices h0 : ∑ l : Fin 3, A i l * B l k = 0 by rw [h0, zero_mul]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hil : i < l
    · have hkl : k ≤ l := by
        have hj := j.isLt
        have h1 : i.val < l.val := hil; have h2 : k.val < j.val := hkj
        exact Fin.le_iff_val_le_val.mpr (by omega)
      rw [hB hkl, mul_zero]
    · rw [hA (not_lt.mp hil), zero_mul]
  · rw [hC (not_lt.mp hkj), mul_zero]

private theorem eq_zero_of_mul_eq_zero_left_constDiag_three {R : Type*} [CommRing R] [IsDomain R]
    {A B : Matrix.constDiagUpperTriangularSubring 3 R} (hAB : A * B = 0) (hB0 : B.val 0 0 ≠ 0) :
    A = 0 := by
  obtain ⟨hA_up, hA_diag⟩ := Matrix.mem_constDiagUpperTriangularSubring.mp A.property
  obtain ⟨hB_up, hB_diag⟩ := Matrix.mem_constDiagUpperTriangularSubring.mp B.property
  have hmul (i j : Fin 3) : ∑ k : Fin 3, A.val i k * B.val k j = 0 := by
    simpa only [Subring.coe_mul, Subring.coe_zero, Matrix.mul_apply, Matrix.zero_apply] using
      congrFun (congrFun (congrArg Subtype.val hAB) i) j
  have hB11 : B.val 1 1 = B.val 0 0 := hB_diag 1 0
  have hB22 : B.val 2 2 = B.val 0 0 := hB_diag 2 0
  have hB10 : B.val 1 0 = 0 := hB_up (by decide : (0 : Fin 3) < 1)
  have hB20 : B.val 2 0 = 0 := hB_up (by decide : (0 : Fin 3) < 2)
  have hB21 : B.val 2 1 = 0 := hB_up (by decide : (1 : Fin 3) < 2)
  have hA10 : A.val 1 0 = 0 := hA_up (by decide : (0 : Fin 3) < 1)
  have hA20 : A.val 2 0 = 0 := hA_up (by decide : (0 : Fin 3) < 2)
  have hA21 : A.val 2 1 = 0 := hA_up (by decide : (1 : Fin 3) < 2)
  have hA00 : A.val 0 0 = 0 := by
    have h00 := hmul 0 0
    rw [Fin.sum_univ_three, hB10, hB20, mul_zero, mul_zero, add_zero, add_zero] at h00
    exact (mul_eq_zero.mp h00).resolve_right hB0
  have hA11 : A.val 1 1 = 0 := (hA_diag 1 0).trans hA00
  have hA22 : A.val 2 2 = 0 := (hA_diag 2 0).trans hA00
  have hA01 : A.val 0 1 = 0 := by
    have h01 := hmul 0 1
    rw [Fin.sum_univ_three, hA00, zero_mul, zero_add, hB21, mul_zero, add_zero, hB11] at h01
    exact (mul_eq_zero.mp h01).resolve_right hB0
  have hA12 : A.val 1 2 = 0 := by
    have h12 := hmul 1 2
    rw [Fin.sum_univ_three, hA10, hA11, zero_mul, zero_mul, add_zero, zero_add, hB22] at h12
    exact (mul_eq_zero.mp h12).resolve_right hB0
  have hA02 : A.val 0 2 = 0 := by
    have h02 := hmul 0 2
    rw [Fin.sum_univ_three, hA00, hA01, zero_mul, zero_mul, add_zero, zero_add, hB22] at h02
    exact (mul_eq_zero.mp h02).resolve_right hB0
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hA00, hA01, hA02, hA10, hA11, hA12, hA20, hA21, hA22]

private theorem eq_zero_of_mul_eq_zero_right_constDiag_three {R : Type*} [CommRing R] [IsDomain R]
    {A B : Matrix.constDiagUpperTriangularSubring 3 R} (hAB : A * B = 0) (hA0 : A.val 0 0 ≠ 0) :
    B = 0 := by
  obtain ⟨hA_up, hA_diag⟩ := Matrix.mem_constDiagUpperTriangularSubring.mp A.property
  obtain ⟨hB_up, hB_diag⟩ := Matrix.mem_constDiagUpperTriangularSubring.mp B.property
  have hmul (i j : Fin 3) : ∑ k : Fin 3, A.val i k * B.val k j = 0 := by
    simpa only [Subring.coe_mul, Subring.coe_zero, Matrix.mul_apply, Matrix.zero_apply] using
      congrFun (congrFun (congrArg Subtype.val hAB) i) j
  have hA11 : A.val 1 1 = A.val 0 0 := hA_diag 1 0
  have hA22 : A.val 2 2 = A.val 0 0 := hA_diag 2 0
  have hB10 : B.val 1 0 = 0 := hB_up (by decide : (0 : Fin 3) < 1)
  have hB20 : B.val 2 0 = 0 := hB_up (by decide : (0 : Fin 3) < 2)
  have hB21 : B.val 2 1 = 0 := hB_up (by decide : (1 : Fin 3) < 2)
  have hA10 : A.val 1 0 = 0 := hA_up (by decide : (0 : Fin 3) < 1)
  have hB00 : B.val 0 0 = 0 := by
    have h00 := hmul 0 0
    rw [Fin.sum_univ_three, hB10, hB20, mul_zero, mul_zero, add_zero, add_zero] at h00
    exact (mul_eq_zero.mp h00).resolve_left hA0
  have hB11 : B.val 1 1 = 0 := (hB_diag 1 0).trans hB00
  have hB22 : B.val 2 2 = 0 := (hB_diag 2 0).trans hB00
  have hB01 : B.val 0 1 = 0 := by
    have h01 := hmul 0 1
    rw [Fin.sum_univ_three, hB11, hB21, mul_zero, mul_zero, add_zero, add_zero] at h01
    exact (mul_eq_zero.mp h01).resolve_left hA0
  have hB12 : B.val 1 2 = 0 := by
    have h12 := hmul 1 2
    rw [Fin.sum_univ_three, hA10, zero_mul, zero_add, hB22, mul_zero, add_zero, hA11] at h12
    exact (mul_eq_zero.mp h12).resolve_left hA0
  have hB02 : B.val 0 2 = 0 := by
    have h02 := hmul 0 2
    rw [Fin.sum_univ_three, hB12, hB22, mul_zero, mul_zero, add_zero, add_zero] at h02
    exact (mul_eq_zero.mp h02).resolve_left hA0
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hB00, hB01, hB02, hB10, hB11, hB12, hB20, hB21, hB22]

/-- Over any commutative domain `R`, the `3 × 3` constant-diagonal upper-triangular subring
`Matrix.constDiagUpperTriangularSubring 3 R` is semicommutative (Kim, 2005, Example 5). -/
theorem isSemicommutative_constDiagUpperTriangularSubring_three {R : Type*} [CommRing R]
    [IsDomain R] : Ring.IsSemicommutative (Matrix.constDiagUpperTriangularSubring 3 R) where
  mul_zero_insert {A B} hAB X := by
    by_cases hB0 : B.val 0 0 ≠ 0
    · rw [eq_zero_of_mul_eq_zero_left_constDiag_three hAB hB0, zero_mul, zero_mul]
    · push Not at hB0
      by_cases hA0 : A.val 0 0 ≠ 0
      · rw [eq_zero_of_mul_eq_zero_right_constDiag_three hAB hA0, mul_zero]
      · push Not at hA0
        obtain ⟨hA_up, hA_diag⟩ := Matrix.mem_constDiagUpperTriangularSubring.mp A.property
        obtain ⟨hB_up, hB_diag⟩ := Matrix.mem_constDiagUpperTriangularSubring.mp B.property
        obtain ⟨hX_up, hX_diag⟩ := Matrix.mem_constDiagUpperTriangularSubring.mp X.property
        have hAstr : A.val.IsStrictlyUpperTriangular :=
          Matrix.isStrictlyUpperTriangular_iff_isUpperTriangular_and_diag.mpr
            ⟨hA_up, fun i ↦ (hA_diag i 0).trans hA0⟩
        have hBstr : B.val.IsStrictlyUpperTriangular :=
          Matrix.isStrictlyUpperTriangular_iff_isUpperTriangular_and_diag.mpr
            ⟨hB_up, fun i ↦ (hB_diag i 0).trans hB0⟩
        let D : Matrix (Fin 3) (Fin 3) R := Matrix.diagonal fun _ ↦ X.val 0 0
        let S : Matrix (Fin 3) (Fin 3) R := X.val - D
        have hSstr : S.IsStrictlyUpperTriangular :=
          Matrix.isStrictlyUpperTriangular_iff_isUpperTriangular_and_diag.mpr
            ⟨hX_up.sub (Matrix.blockTriangular_diagonal _), fun i ↦ by
              change X.val i i - Matrix.diagonal (fun _ : Fin 3 ↦ X.val 0 0) i i = 0
              rw [hX_diag i 0, Matrix.diagonal_apply_eq, sub_self]⟩
        have hAB_val : A.val * B.val = 0 := congrArg Subtype.val hAB
        have hAD : A.val * D = X.val 0 0 • A.val := by
          ext i j; rw [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, mul_comm]
        refine Subtype.ext ?_
        change A.val * X.val * B.val = 0
        rw [← add_sub_cancel D X.val, mul_add, add_mul, hAD, smul_mul_assoc, hAB_val, smul_zero,
          zero_add, mul_three_strictlyUpper_fin_three hAstr hSstr hBstr]

/-- **Kim's Non-Reflexive Constant-Diagonal Witness** (Kim, 2005, Example 5):
`Matrix.constDiagUpperTriangularSubring 3 ℤ` is not reflexive (`E_{1,2} X E_{0,1} = 0` for all
`X`, whereas `E_{0,1} E_{1,2} = E_{0,2} ≠ 0`). -/
theorem not_isReflexive_constDiagUpperTriangularSubring_three_int :
    ¬ Ring.IsReflexive (Matrix.constDiagUpperTriangularSubring 3 ℤ) := by
  intro hrefl
  let A : Matrix.constDiagUpperTriangularSubring 3 ℤ :=
    ⟨Matrix.single (1 : Fin 3) (2 : Fin 3) 1,
      Matrix.single_mem_constDiagUpperTriangularSubring (by decide : (1 : Fin 3) < 2) 1⟩
  let B : Matrix.constDiagUpperTriangularSubring 3 ℤ :=
    ⟨Matrix.single (0 : Fin 3) (1 : Fin 3) 1,
      Matrix.single_mem_constDiagUpperTriangularSubring (by decide : (0 : Fin 3) < 1) 1⟩
  have hAXB : ∀ X : Matrix.constDiagUpperTriangularSubring 3 ℤ, A * X * B = 0 := fun X ↦
    Subtype.ext <| by
      obtain ⟨hX_up, _⟩ := Matrix.mem_constDiagUpperTriangularSubring.mp X.property
      change Matrix.single (1 : Fin 3) (2 : Fin 3) (1 : ℤ) * X.val *
        Matrix.single (0 : Fin 3) (1 : Fin 3) 1 = 0
      rw [single_one_mul_mul_single_one, hX_up (by decide : (0 : Fin 3) < 2)]
      ext i j; simp
  have hBA := hrefl.mul_eq_zero hAXB
  have h02 : (B * A).val 0 2 = 1 := by
    simp only [Subring.coe_mul, B, A, Matrix.single_mul_single_same, mul_one,
      Matrix.single_apply_same]
  exact one_ne_zero (α := ℤ) (h02.symm.trans (by rw [hBA]; rfl))

/-- Complete separation package on `Matrix.constDiagUpperTriangularSubring 3 ℤ`: it is
`[Nontrivial]`, semicommutative, abelian, and idempotent reflexive, yet not reflexive. -/
theorem isIdempotentReflexive_and_not_isReflexive_constDiag_three_int :
    Nontrivial (Matrix.constDiagUpperTriangularSubring 3 ℤ) ∧
      Ring.IsSemicommutative (Matrix.constDiagUpperTriangularSubring 3 ℤ) ∧
      Ring.IsIdempotentCentral (Matrix.constDiagUpperTriangularSubring 3 ℤ) ∧
      Ring.IsIdempotentReflexive (Matrix.constDiagUpperTriangularSubring 3 ℤ) ∧
      ¬ Ring.IsReflexive (Matrix.constDiagUpperTriangularSubring 3 ℤ) :=
  ⟨inferInstance, isSemicommutative_constDiagUpperTriangularSubring_three, inferInstance,
   inferInstance, not_isReflexive_constDiagUpperTriangularSubring_three_int⟩

/-- `Matrix (Fin 2) (Fin 2) ℚ` is not abelian (`E_{0,0} E_{0,1} = E_{0,1} ≠ 0 = E_{0,1} E_{0,0}`).
-/
private theorem not_isIdempotentCentral_fin_two_rat :
    ¬ Ring.IsIdempotentCentral (Matrix (Fin 2) (Fin 2) ℚ) := by
  intro hab
  let e : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 0 1
  let u : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 1 1
  have he : IsIdempotentElem e := by
    change (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℚ) *
      (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℚ) = _
    rw [Matrix.single_mul_single_same, mul_one]
  have hcomm := congrFun (congrFun
    ((Ring.IsIdempotentCentral.commute_of_isIdempotentElem he u).eq) 0) 1
  have h1 : (e * u) 0 1 = 1 := by simp [e, u, Matrix.mul_apply]
  have h2 : (u * e) 0 1 = 0 := by simp [e, u, Matrix.mul_apply]
  exact one_ne_zero (α := ℚ) (h1.symm.trans (hcomm.trans h2))

/-- `Matrix (Fin 2) (Fin 2) ℚ` is `[Nontrivial]`, semiprime, reflexive, and idempotent reflexive,
yet not abelian (separating `Ring.IsReflexive` from `Ring.IsIdempotentCentral`). -/
theorem isReflexive_and_not_isIdempotentCentral_fin_two_rat :
    Nontrivial (Matrix (Fin 2) (Fin 2) ℚ) ∧
      IsSemiprimeRing (Matrix (Fin 2) (Fin 2) ℚ) ∧
      Ring.IsReflexive (Matrix (Fin 2) (Fin 2) ℚ) ∧
      Ring.IsIdempotentReflexive (Matrix (Fin 2) (Fin 2) ℚ) ∧
      ¬ Ring.IsIdempotentCentral (Matrix (Fin 2) (Fin 2) ℚ) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, not_isIdempotentCentral_fin_two_rat⟩

/-- `Matrix.upperTriangularSubring (Fin 2) ℤ` is not right idempotent reflexive
(`E_{0,1} X E_{0,0} = 0` for all `X ∈ T_2(ℤ)`, while `E_{0,0} E_{0,1} = E_{0,1} ≠ 0`). -/
theorem not_isRightIdempotentReflexive_upperTriangularSubring_two_int :
    ¬ Ring.IsRightIdempotentReflexive (Matrix.upperTriangularSubring (Fin 2) ℤ) := by
  intro hr
  let E₀₀ : Matrix.upperTriangularSubring (Fin 2) ℤ :=
    ⟨Matrix.single (0 : Fin 2) (0 : Fin 2) 1, Matrix.single_mem_upperTriangularSubring le_rfl 1⟩
  let E₀₁ : Matrix.upperTriangularSubring (Fin 2) ℤ :=
    ⟨Matrix.single (0 : Fin 2) (1 : Fin 2) 1,
      Matrix.single_mem_upperTriangularSubring (by decide : (0 : Fin 2) ≤ 1) 1⟩
  have hE₀₀ : IsIdempotentElem E₀₀ := Subtype.ext <| by
    change (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℤ) *
      (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℤ) = _
    rw [Matrix.single_mul_single_same, mul_one]
  have h0 : ∀ X : Matrix.upperTriangularSubring (Fin 2) ℤ, E₀₁ * X * E₀₀ = 0 := fun X ↦
    Subtype.ext <| by
      have hX_up := Matrix.mem_upperTriangularSubring.mp X.property
      change Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℤ) * X.val *
        Matrix.single (0 : Fin 2) (0 : Fin 2) 1 = 0
      rw [single_one_mul_mul_single_one, hX_up (by decide : (0 : Fin 2) < 1)]
      ext i j; simp
  have hmul := hr.mul_eq_zero hE₀₀ h0
  have h01 : (E₀₀ * E₀₁).val 0 1 = 1 := by
    simp only [Subring.coe_mul, E₀₀, E₀₁, Matrix.single_mul_single_same, mul_one,
      Matrix.single_apply_same]
  exact one_ne_zero (α := ℤ) (h01.symm.trans (by rw [hmul]; rfl))

/-- `Matrix.upperTriangularSubring (Fin 2) ℤ` is not left idempotent reflexive
(`E_{1,1} X E_{0,1} = 0` for all `X ∈ T_2(ℤ)`, while `E_{0,1} E_{1,1} = E_{0,1} ≠ 0`). -/
theorem not_isLeftIdempotentReflexive_upperTriangularSubring_two_int :
    ¬ Ring.IsLeftIdempotentReflexive (Matrix.upperTriangularSubring (Fin 2) ℤ) := by
  intro hl
  let E₁₁ : Matrix.upperTriangularSubring (Fin 2) ℤ :=
    ⟨Matrix.single (1 : Fin 2) (1 : Fin 2) 1, Matrix.single_mem_upperTriangularSubring le_rfl 1⟩
  let E₀₁ : Matrix.upperTriangularSubring (Fin 2) ℤ :=
    ⟨Matrix.single (0 : Fin 2) (1 : Fin 2) 1,
      Matrix.single_mem_upperTriangularSubring (by decide : (0 : Fin 2) ≤ 1) 1⟩
  have hE₁₁ : IsIdempotentElem E₁₁ := Subtype.ext <| by
    change (Matrix.single 1 1 1 : Matrix (Fin 2) (Fin 2) ℤ) *
      (Matrix.single 1 1 1 : Matrix (Fin 2) (Fin 2) ℤ) = _
    rw [Matrix.single_mul_single_same, mul_one]
  have h0 : ∀ X : Matrix.upperTriangularSubring (Fin 2) ℤ, E₁₁ * X * E₀₁ = 0 := fun X ↦
    Subtype.ext <| by
      have hX_up := Matrix.mem_upperTriangularSubring.mp X.property
      change Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℤ) * X.val *
        Matrix.single (0 : Fin 2) (1 : Fin 2) 1 = 0
      rw [single_one_mul_mul_single_one, hX_up (by decide : (0 : Fin 2) < 1)]
      ext i j; simp
  have hmul := hl.mul_idempotent_eq_zero hE₁₁ h0
  have h01 : (E₀₁ * E₁₁).val 0 1 = 1 := by
    simp only [Subring.coe_mul, E₀₁, E₁₁, Matrix.single_mul_single_same, mul_one,
      Matrix.single_apply_same]
  exact one_ne_zero (α := ℤ) (h01.symm.trans (by rw [hmul]; rfl))

/-- `Matrix.upperTriangularSubring (Fin 2) ℤ` is `[Nontrivial]` and neither left nor right
idempotent reflexive (hence not idempotent reflexive). -/
theorem not_isIdempotentReflexive_upperTriangularSubring_two_int :
    Nontrivial (Matrix.upperTriangularSubring (Fin 2) ℤ) ∧
      ¬ Ring.IsLeftIdempotentReflexive (Matrix.upperTriangularSubring (Fin 2) ℤ) ∧
      ¬ Ring.IsRightIdempotentReflexive (Matrix.upperTriangularSubring (Fin 2) ℤ) ∧
      ¬ Ring.IsIdempotentReflexive (Matrix.upperTriangularSubring (Fin 2) ℤ) :=
  ⟨inferInstance,
   not_isLeftIdempotentReflexive_upperTriangularSubring_two_int,
   not_isRightIdempotentReflexive_upperTriangularSubring_two_int,
   fun h ↦ not_isRightIdempotentReflexive_upperTriangularSubring_two_int
     h.toIsRightIdempotentReflexive⟩

end SeparationWitnesses
end Matrix
