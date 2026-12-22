module

public import PaperLib.Algebra.QuadraticAlgebra.Structure
public import Mathlib.Algebra.QuadraticAlgebra.Discriminant
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import TauCeti.Algebra.QuadraticAlgebra.AlgEquiv
public import TauCeti.Algebra.QuadraticAlgebra.Trichotomy

import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
import TauCeti.Algebra.QuadraticAlgebra.Star

/-!
# Conjugation Fixed Locus, Automorphism Groups, Galois Theory, and Artin–Schreier Theory

This module develops the characteristic-free conjugation fixed locus, automorphism group
classification, Galois and separability criteria, and characteristic-two Artin–Schreier theory for
`QuadraticAlgebra R a b` (`ω ^ 2 = a + b • ω`):

1. **Conjugation fixed locus**: over any commutative ring `R`,
   `star z = z ↔ b * z.im = 0 ∧ 2 * z.im = 0`; when either `discr a b` or `2` is regular, the
   conjugation fixed subalgebra `starFixedSubalgebra a b` (and `AlgHom.equalizer`) equals `⊥`, and
   `starAlgEquiv = AlgEquiv.refl ↔ b = 0 ∧ (2: R) = 0`.
2. **Automorphism group classification**: over any commutative ring
   `R`, every automorphism is a `changeGeneratorEquiv` (`exists_changeGeneratorEquiv_of_algEquiv`).
   Over an integral domain `R` with `discr a b ≠ 0`, every injective endomorphism — hence every
   automorphism — is the identity or `starAlgEquiv`, giving `autMulEquivIntUnits:
   (QuadraticAlgebra R a b ≃ₐ[R] _) ≃* ℤˣ` and `Nat.card (QuadraticAlgebra R a b ≃ₐ[R] _) = 2`.
   For dual numbers `QuadraticAlgebra R 0 0`, rescaling `ω` gives an injection
   `unitsToAutZero: Rˣ →* Aut_R(QuadraticAlgebra R 0 0)`, upgrading to
   `autZeroMulEquivUnits: Aut_R(QuadraticAlgebra R 0 0) ≃* Rˣ` over any reduced ring `R`.
3. **Galois and separability criteria**: over a field `K` where
   `X ^ 2 - b X - a` has no root, `QuadraticAlgebra K a b` is always normal (`normal_of_fact`),
   and is separable and Galois iff `discr a b ≠ 0`; when `discr a b = 0`, its automorphism group
   is trivial of cardinality `1`.
4. **Artin–Schreier theory in characteristic `2` (
 )**: rescaling `ω ↦ b • ω` gives `algEquivArtinSchreier:
   QuadraticAlgebra K a b ≃ₐ[K] QuadraticAlgebra K (a / b ^ 2) 1` for `b ≠ 0`. In characteristic
   `2`, `QuadraticAlgebra K c 1` is a field iff `∀ t, t ^ 2 + t ≠ c`, splits as `K × K` iff
   `∃ t, t ^ 2 + t = c`, and satisfies `QuadraticAlgebra K c 1 ≃ₐ[K] QuadraticAlgebra K c' 1` iff
   `∃ t, t ^ 2 + t = c + c'`, yielding `isField_iff_artinSchreier_or_not_isSquare`, the separable
   (`b ≠ 0`) vs purely inseparable (`b = 0`) field distinction, and `trichotomy_char_two`.

## Main declarations

- `QuadraticAlgebra.mem_range_algebraMap_iff_im_eq_zero`, `QuadraticAlgebra.star_eq_self_iff`,
  `QuadraticAlgebra.star_eq_self_iff_im_eq_zero`, `QuadraticAlgebra.star_eq_self_iff_mem_range`,
  `QuadraticAlgebra.star_eq_self_iff_im_eq_zero_of_isRegular_two`,
  `QuadraticAlgebra.star_eq_self_iff_mem_range_of_isRegular_two`,
  `QuadraticAlgebra.starAlgEquiv_eq_refl_iff`,
  `QuadraticAlgebra.starAlgEquiv_ne_refl_of_discr_ne_zero`,
  `QuadraticAlgebra.equalizer_starAlgEquiv_id`, `QuadraticAlgebra.starFixedSubalgebra`,
  `QuadraticAlgebra.starFixedSubalgebra_eq_bot_of_isRegular_discr`,
  `QuadraticAlgebra.starFixedSubalgebra_eq_bot_of_isRegular_two`,
  `QuadraticAlgebra.orderOf_starAlgEquiv`.
- `QuadraticAlgebra.exists_changeGeneratorEquiv_of_algEquiv`,
  `QuadraticAlgebra.algHom_eq_id_or_starAlgEquiv_of_injective`,
  `QuadraticAlgebra.algEquiv_eq_refl_or_starAlgEquiv`, `QuadraticAlgebra.autMulEquivIntUnits`,
  `QuadraticAlgebra.natCard_aut_eq_two`, `QuadraticAlgebra.unitsToAutZero`,
  `QuadraticAlgebra.unitsToAutZero_injective`, `QuadraticAlgebra.autZeroMulEquivUnits`.
- `QuadraticAlgebra.algHom_eq_id_or_starAlgEquiv_of_discr_ne_zero`,
  `QuadraticAlgebra.normal_of_fact`, `QuadraticAlgebra.isGalois_of_discr_ne_zero`,
  `QuadraticAlgebra.isSeparable_of_discr_ne_zero`,
  `QuadraticAlgebra.algEquiv_eq_refl_of_discr_eq_zero`,
  `QuadraticAlgebra.natCard_aut_eq_one_of_discr_eq_zero`,
  `QuadraticAlgebra.isGalois_iff_discr_ne_zero`, `QuadraticAlgebra.isSeparable_iff_discr_ne_zero`.
- `QuadraticAlgebra.algEquivArtinSchreier`, `QuadraticAlgebra.artinSchreier_isField_iff`,
  `QuadraticAlgebra.isField_iff_artinSchreier_or_not_isSquare`,
  `QuadraticAlgebra.discr_of_char_two`,
  `QuadraticAlgebra.artinSchreier_nonempty_algEquiv_prod_iff`,
  `QuadraticAlgebra.artinSchreier_dichotomy`,
  `QuadraticAlgebra.isEmpty_artinSchreier_algEquiv_dualNumber`,
  `QuadraticAlgebra.artinSchreier_nonempty_algEquiv_iff`,
  `QuadraticAlgebra.nonempty_algEquiv_prod_iff_of_char_two`,
  `QuadraticAlgebra.nonempty_algEquiv_dualNumber_iff_of_char_two`,
  `QuadraticAlgebra.isSeparable_of_char_two_of_ne_zero`,
  `QuadraticAlgebra.isPurelyInseparable_of_char_two`, `QuadraticAlgebra.trichotomy_char_two`.
- `QuadraticAlgebra.artinSchreier_galois_zmod2_witness`,
  `QuadraticAlgebra.exists_algEquiv_rat_zero_zero_ne_one_ne_star`,
  `QuadraticAlgebra.exists_algEquiv_rat_prod_rat_one_zero_ne_one_ne_star`.
-/

@[expose] public section

namespace QuadraticAlgebra

/-! ### 1. Fixed points and conjugation fixed subalgebra -/

section StarFixed

variable {R : Type*} [CommRing R] {a b : R}

/-- An element `z` of `QuadraticAlgebra R a b` lies in the range of `algebraMap R _` if and only
if its imaginary coordinate vanishes. -/
theorem mem_range_algebraMap_iff_im_eq_zero (z : QuadraticAlgebra R a b) :
    z ∈ Set.range (algebraMap R (QuadraticAlgebra R a b)) ↔ z.im = 0 := by
  refine ⟨?_, fun h ↦ ⟨z.re, by ext <;> simp [h]⟩⟩
  rintro ⟨r, rfl⟩
  simp

/-- An element `z` of `QuadraticAlgebra R a b` is fixed by `star` if and only if both `b * z.im`
and `2 * z.im` vanish. -/
theorem star_eq_self_iff (z : QuadraticAlgebra R a b) :
    star z = z ↔ b * z.im = 0 ∧ 2 * z.im = 0 := by
  rw [QuadraticAlgebra.ext_iff, re_star, im_star, add_eq_left, neg_eq_iff_add_eq_zero, ← two_mul]

/-- When the discriminant `discr a b = b ^ 2 + 4 * a` is regular in `R`, an element `z` is fixed
by `star` if and only if `z.im = 0`. -/
theorem star_eq_self_iff_im_eq_zero (hΔ : IsRegular (discr a b)) (z : QuadraticAlgebra R a b) :
    star z = z ↔ z.im = 0 := by
  rw [star_eq_self_iff]
  refine ⟨fun ⟨hb, h2⟩ ↦ hΔ.left ?_, fun hz ↦ by simp [hz]⟩
  have hmul : discr a b * z.im = 0 := by
    rw [discr_def]
    linear_combination b * hb + (2 * a) * h2
  simpa using hmul

/-- When the discriminant `discr a b` is regular in `R`, the fixed points of `star` are precisely
the scalar elements in `Set.range (algebraMap R _)`. -/
theorem star_eq_self_iff_mem_range (hΔ : IsRegular (discr a b)) (z : QuadraticAlgebra R a b) :
    star z = z ↔ z ∈ Set.range (algebraMap R (QuadraticAlgebra R a b)) := by
  rw [star_eq_self_iff_im_eq_zero hΔ, mem_range_algebraMap_iff_im_eq_zero]

/-- When `2` is regular in `R`, an element of `QuadraticAlgebra R a b` is fixed by conjugation if
and only if its imaginary part vanishes. -/
theorem star_eq_self_iff_im_eq_zero_of_isRegular_two (h2 : IsRegular (2 : R))
    (z : QuadraticAlgebra R a b) :
    star z = z ↔ z.im = 0 := by
  rw [star_eq_self_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h2.left (by simpa using h), fun him ↦ by simp [him]⟩

/-- When `2` is regular in `R`, an element of `QuadraticAlgebra R a b` is fixed by conjugation if
and only if it lies in the image of `algebraMap R _`. -/
theorem star_eq_self_iff_mem_range_of_isRegular_two (h2 : IsRegular (2 : R))
    (z : QuadraticAlgebra R a b) :
    star z = z ↔ z ∈ Set.range (algebraMap R (QuadraticAlgebra R a b)) := by
  rw [star_eq_self_iff_im_eq_zero_of_isRegular_two h2, mem_range_algebraMap_iff_im_eq_zero]

/-- The quadratic involution `starAlgEquiv` equals the identity automorphism if and only if
`b = 0` and `(2 : R) = 0`. -/
theorem starAlgEquiv_eq_refl_iff :
    (starAlgEquiv : QuadraticAlgebra R a b ≃ₐ[R] _) = AlgEquiv.refl ↔ b = 0 ∧ (2 : R) = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hb, h2⟩ ↦ AlgEquiv.ext fun z ↦ ?_⟩
  · have hω : star (ω : QuadraticAlgebra R a b) = ω := congrArg (fun e ↦ e ω) h
    simpa using (star_eq_self_iff (ω : QuadraticAlgebra R a b)).mp hω
  · simp [star_eq_self_iff, hb, h2]

/-- Whenever `discr a b ≠ 0`, the quadratic involution `starAlgEquiv` is not the identity
automorphism. -/
theorem starAlgEquiv_ne_refl_of_discr_ne_zero (hΔ : discr a b ≠ 0) :
    (starAlgEquiv : QuadraticAlgebra R a b ≃ₐ[R] _) ≠ AlgEquiv.refl := by
  intro h
  obtain ⟨hb, h2⟩ := starAlgEquiv_eq_refl_iff.mp h
  apply hΔ
  rw [discr_def]
  linear_combination b * hb + (2 * a) * h2

/-- When `discr a b` is regular in `R`, the equalizer subalgebra of `starAlgEquiv` and the
identity algebra endomorphism is the bottom subalgebra `⊥`. -/
theorem equalizer_starAlgEquiv_id (hΔ : IsRegular (discr a b)) :
    AlgHom.equalizer (starAlgEquiv : QuadraticAlgebra R a b ≃ₐ[R] _).toAlgHom
      (AlgHom.id R _) = ⊥ := by
  ext z
  simp [AlgHom.mem_equalizer, Algebra.mem_bot, star_eq_self_iff_mem_range hΔ]

/-- The `R`-subalgebra of elements of `QuadraticAlgebra R a b` fixed by quadratic conjugation
`star`. -/
def starFixedSubalgebra (a b : R) : Subalgebra R (QuadraticAlgebra R a b) where
  carrier := {z | star z = z}
  mul_mem' {x y} hx hy := by
    change star (x * y) = x * y
    rw [star_mul, hx, hy, mul_comm]
  one_mem' := star_one _
  add_mem' {x y} hx hy := by
    change star (x + y) = x + y
    rw [star_add, hx, hy]
  zero_mem' := star_zero _
  algebraMap_mem' r := by
    change star (algebraMap R (QuadraticAlgebra R a b) r) = algebraMap R _ r
    ext <;> simp

/-- Explicit carrier formula for `QuadraticAlgebra.starFixedSubalgebra`. -/
theorem starFixedSubalgebra_def (a b : R) :
    (starFixedSubalgebra a b : Set (QuadraticAlgebra R a b)) = {z | star z = z} :=
  rfl

/-- Membership in `QuadraticAlgebra.starFixedSubalgebra` is exact conjugation invariance. -/
@[simp, grind =]
theorem mem_starFixedSubalgebra_iff (z : QuadraticAlgebra R a b) :
    z ∈ starFixedSubalgebra a b ↔ star z = z :=
  Iff.rfl

/-- When the discriminant `discr a b` is regular in `R`, the conjugation fixed subalgebra of
`QuadraticAlgebra R a b` coincides with the base subalgebra `⊥`. -/
theorem starFixedSubalgebra_eq_bot_of_isRegular_discr (hd : IsRegular (discr a b)) :
    starFixedSubalgebra a b = ⊥ := by
  ext z
  rw [mem_starFixedSubalgebra_iff, Algebra.mem_bot, star_eq_self_iff_mem_range hd]

/-- When `2` is regular in `R`, the conjugation fixed subalgebra of `QuadraticAlgebra R a b`
coincides with the base subalgebra `⊥`. -/
theorem starFixedSubalgebra_eq_bot_of_isRegular_two (h2 : IsRegular (2 : R)) :
    starFixedSubalgebra a b = ⊥ := by
  ext z
  rw [mem_starFixedSubalgebra_iff, Algebra.mem_bot,
    star_eq_self_iff_mem_range_of_isRegular_two h2]

/-- The quadratic involution `starAlgEquiv` is its own multiplicative inverse in the automorphism
group. -/
@[simp]
theorem starAlgEquiv_inv :
    (starAlgEquiv : QuadraticAlgebra R a b ≃ₐ[R] _)⁻¹ = starAlgEquiv :=
  starAlgEquiv_symm

/-- The square of `starAlgEquiv` in the automorphism group is `1`. -/
@[simp]
theorem starAlgEquiv_sq :
    (starAlgEquiv : QuadraticAlgebra R a b ≃ₐ[R] _) ^ 2 = 1 := by
  rw [sq]
  exact AlgEquiv.ext fun z ↦ by simp

/-- Whenever `discr a b ≠ 0`, `starAlgEquiv` has exact order `2` in the automorphism group
`QuadraticAlgebra R a b ≃ₐ[R] _`. -/
theorem orderOf_starAlgEquiv (hΔ : discr a b ≠ 0) :
    orderOf (starAlgEquiv : QuadraticAlgebra R a b ≃ₐ[R] _) = 2 :=
  orderOf_eq_prime starAlgEquiv_sq (starAlgEquiv_ne_refl_of_discr_ne_zero hΔ)

end StarFixed

/-! ### 2. Characteristic-free automorphism group classification -/

section AutGeneral

variable {R : Type*} [CommRing R] {a b : R}

/-- Over any commutative ring `R`, every `R`-algebra automorphism `f` of `QuadraticAlgebra R a b`
is a change of generator `changeGeneratorEquiv a b u k ha hb` with unit scale `u = (f ω).im` and
translation `k = (f ω).re` satisfying `a = u ^ 2 * a - u * b * k - k ^ 2` and
`b = u * b + 2 * k`. -/
theorem exists_changeGeneratorEquiv_of_algEquiv
    (f : QuadraticAlgebra R a b ≃ₐ[R] QuadraticAlgebra R a b) :
    ∃ (u : Rˣ) (k : R) (ha : a = (u : R) ^ 2 * a - (u : R) * b * k - k ^ 2)
      (hb : b = (u : R) * b + 2 * k),
      (u : R) = (f ω).im ∧ k = (f ω).re ∧ f = changeGeneratorEquiv a b u k ha hb := by
  set u : Rˣ := (isUnit_im_omega_of_algEquiv f).unit
  set k : R := (f ω).re
  have hu : (u : R) = (f ω).im := IsUnit.unit_spec _
  have htr : trace (f ω) = b := trace_algHom_omega f.toAlgHom f.injective
  have hnm : norm (f ω) = -a := norm_algHom_omega f.toAlgHom f.injective
  rw [trace_def] at htr
  rw [norm_def] at hnm
  have hb : b = (u : R) * b + 2 * k := by
    rw [hu]
    linear_combination -htr
  have ha : a = (u : R) ^ 2 * a - (u : R) * b * k - k ^ 2 := by
    rw [hu]
    linear_combination hnm
  refine ⟨u, k, ha, hb, hu, rfl, AlgEquiv.coe_toAlgHom_injective (algHom_ext ?_)⟩
  ext <;> simp [hu, k]

/-- The group homomorphism `Rˣ →* Aut_R(QuadraticAlgebra R 0 0)` rescaling the nilpotent
generator `ω` by a unit `u`, sending `x + y • ω` to `x + (u * y) • ω`. -/
def unitsToAutZero :
    Rˣ →* (QuadraticAlgebra R 0 0 ≃ₐ[R] QuadraticAlgebra R 0 0) where
  toFun u := smulOmegaEquiv u (by simp)
  map_one' := by
    apply AlgEquiv.ext
    intro z
    ext <;> simp
  map_mul' u v := by
    apply AlgEquiv.ext
    intro z
    ext <;> simp [AlgEquiv.mul_apply, mul_assoc]

/-- Definitional formula for `QuadraticAlgebra.unitsToAutZero`. -/
theorem unitsToAutZero_def (u : Rˣ) :
    unitsToAutZero u = smulOmegaEquiv u (by simp) :=
  rfl

/-- Real coordinate of `unitsToAutZero u z`. -/
@[simp, grind =]
theorem unitsToAutZero_apply_re (u : Rˣ) (z : QuadraticAlgebra R 0 0) :
    (unitsToAutZero u z).re = z.re :=
  smulOmegaEquiv_apply_re u (by simp) z

/-- Imaginary coordinate of `unitsToAutZero u z`. -/
@[simp, grind =]
theorem unitsToAutZero_apply_im (u : Rˣ) (z : QuadraticAlgebra R 0 0) :
    (unitsToAutZero u z).im = (u : R) * z.im :=
  smulOmegaEquiv_apply_im u (by simp) z

/-- `unitsToAutZero u` rescales `ω` by `u`. -/
@[simp, grind =]
theorem unitsToAutZero_omega (u : Rˣ) :
    unitsToAutZero u ω = (u : R) • ω :=
  smulOmegaEquiv_omega u (by simp)

/-- Over any commutative ring `R`, the scaling homomorphism `unitsToAutZero` from `Rˣ` into
`Aut_R(QuadraticAlgebra R 0 0)` is injective. -/
theorem unitsToAutZero_injective :
    Function.Injective (unitsToAutZero (R := R)) := by
  intro u v h
  apply Units.ext
  have him := congrArg (fun f : QuadraticAlgebra R 0 0 ≃ₐ[R] _ ↦ (f ω).im) h
  simpa using him

/-- Over any reduced commutative ring `R`, the automorphism group of the dual-number model
`QuadraticAlgebra R 0 0` is canonically isomorphic to `Rˣ` via `f ↦ (f ω).im`. -/
noncomputable def autZeroMulEquivUnits [IsReduced R] :
    (QuadraticAlgebra R 0 0 ≃ₐ[R] QuadraticAlgebra R 0 0) ≃* Rˣ where
  toFun f := (isUnit_im_omega_of_algEquiv f).unit
  invFun := unitsToAutZero
  left_inv f := by
    obtain ⟨u, k, ha, -, hu, hk, hf⟩ := exists_changeGeneratorEquiv_of_algEquiv f
    have hk2 : k ^ 2 = 0 := by linear_combination ha
    have hk0 : k = 0 := eq_zero_of_pow_eq_zero hk2
    apply AlgEquiv.coe_toAlgHom_injective
    apply algHom_ext
    ext <;> simp [← hk, hk0]
  right_inv u := by
    apply Units.ext
    simp
  map_mul' f g := by
    apply Units.ext
    have hgf : (g ω).re = 0 := by
      obtain ⟨_, k, ha, -, _, hk, _⟩ := exists_changeGeneratorEquiv_of_algEquiv g
      have hk2 : k ^ 2 = 0 := by linear_combination ha
      have hk0 : k = 0 := eq_zero_of_pow_eq_zero hk2
      rw [← hk, hk0]
    have hg : g ω = (g ω).im • ω := by
      ext <;> simp [hgf]
    have hcomp : f (g ω) = (g ω).im • f ω := by
      conv_lhs => rw [hg]
      exact map_smul f (g ω).im ω
    simp only [Units.val_mul, IsUnit.unit_spec, AlgEquiv.mul_apply, hcomp, im_smul, smul_eq_mul,
      mul_comm]

/-- Definitional formula for `QuadraticAlgebra.autZeroMulEquivUnits`. -/
theorem autZeroMulEquivUnits_def [IsReduced R]
    (f : QuadraticAlgebra R 0 0 ≃ₐ[R] QuadraticAlgebra R 0 0) :
    autZeroMulEquivUnits f = (isUnit_im_omega_of_algEquiv f).unit :=
  rfl

/-- Evaluation of `QuadraticAlgebra.autZeroMulEquivUnits` as the imaginary part of `f ω`. -/
@[simp, grind =]
theorem autZeroMulEquivUnits_apply [IsReduced R]
    (f : QuadraticAlgebra R 0 0 ≃ₐ[R] QuadraticAlgebra R 0 0) :
    (autZeroMulEquivUnits f : R) = (f ω).im :=
  IsUnit.unit_spec _

/-- Inverse of `QuadraticAlgebra.autZeroMulEquivUnits` is `unitsToAutZero`. -/
@[simp, grind =]
theorem autZeroMulEquivUnits_symm_apply [IsReduced R] (u : Rˣ) :
    (autZeroMulEquivUnits (R := R)).symm u = unitsToAutZero u :=
  rfl

end AutGeneral

section AutDomain

variable {R : Type*} [CommRing R] [IsDomain R] {a b : R}

/-- Over an integral domain `R` with `discr a b ≠ 0` (in arbitrary characteristic), every injective
`R`-algebra endomorphism of `QuadraticAlgebra R a b` is either the identity or `starAlgEquiv`. -/
theorem algHom_eq_id_or_starAlgEquiv_of_injective (hΔ : discr a b ≠ 0)
    (f : QuadraticAlgebra R a b →ₐ[R] QuadraticAlgebra R a b) (hf : Function.Injective f) :
    f = AlgHom.id R _ ∨ f = (starAlgEquiv : QuadraticAlgebra R a b ≃ₐ[R] _).toAlgHom := by
  have hdiscr := discr_eq_im_sq_mul_discr f hf
  have him_sq : (f ω).im ^ 2 = 1 := by
    have hmul : ((f ω).im ^ 2 - 1) * discr a b = 0 := by linear_combination -hdiscr
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hΔ)
  have htr : 2 * (f ω).re + b * (f ω).im = b := by
    simpa [trace_def] using trace_algHom_omega f hf
  have hnm : (f ω).re * (f ω).re + b * (f ω).re * (f ω).im - a * (f ω).im * (f ω).im = -a := by
    simpa [norm_def] using norm_algHom_omega f hf
  by_cases h2 : (2 : R) = 0
  · have hneg : ∀ r : R, -r = r := fun r ↦ neg_eq_iff_add_eq_zero.mpr (by linear_combination r * h2)
    have him : (f ω).im = 1 := by
      rcases sq_eq_one_iff.mp him_sq with h | h
      · exact h
      · rw [h, hneg 1]
    have hre_mul : (f ω).re * ((f ω).re + b) = 0 := by
      rw [him] at hnm
      linear_combination hnm
    rcases mul_eq_zero.mp hre_mul with hre | hre
    · exact .inl (algHom_ext (by ext <;> simp [hre, him]))
    · refine .inr (algHom_ext ?_)
      have hreb : (f ω).re = b := (eq_neg_of_add_eq_zero_left hre).trans (hneg b)
      ext <;> simp [hreb, him, hneg 1]
  · rcases sq_eq_one_iff.mp him_sq with him | him
    · have h2re : 2 * (f ω).re = 0 := by
        rw [him] at htr
        linear_combination htr
      have hre : (f ω).re = 0 := (mul_eq_zero.mp h2re).resolve_left h2
      exact .inl (algHom_ext (by ext <;> simp [hre, him]))
    · have h2reb : 2 * ((f ω).re - b) = 0 := by
        rw [him] at htr
        linear_combination htr
      have hre : (f ω).re = b := sub_eq_zero.mp ((mul_eq_zero.mp h2reb).resolve_left h2)
      exact .inr (algHom_ext (by ext <;> simp [hre, him]))

/-- Over an integral domain `R` with `discr a b ≠ 0` (in arbitrary characteristic), every
`R`-algebra automorphism of `QuadraticAlgebra R a b` is either `AlgEquiv.refl` or
`starAlgEquiv`. -/
theorem algEquiv_eq_refl_or_starAlgEquiv (hΔ : discr a b ≠ 0)
    (f : QuadraticAlgebra R a b ≃ₐ[R] QuadraticAlgebra R a b) :
    f = AlgEquiv.refl ∨ f = starAlgEquiv := by
  rcases algHom_eq_id_or_starAlgEquiv_of_injective hΔ f.toAlgHom f.injective with h | h
  · exact .inl (AlgEquiv.coe_toAlgHom_injective h)
  · exact .inr (AlgEquiv.coe_toAlgHom_injective h)

/-- Over an integral domain `R` with `discr a b ≠ 0`, the explicit group isomorphism
`(QuadraticAlgebra R a b ≃ₐ[R] QuadraticAlgebra R a b) ≃* ℤˣ` sending `AlgEquiv.refl` to `1` and
`starAlgEquiv` to `-1`, with inverse `u ↦ if u = 1 then AlgEquiv.refl else starAlgEquiv`. -/
noncomputable def autMulEquivIntUnits (hΔ : discr a b ≠ 0) :
    (QuadraticAlgebra R a b ≃ₐ[R] QuadraticAlgebra R a b) ≃* ℤˣ where
  toFun f :=
    let _ := Classical.propDecidable (f = AlgEquiv.refl)
    if f = AlgEquiv.refl then 1 else -1
  invFun u := if u = 1 then AlgEquiv.refl else starAlgEquiv
  left_inv f := by
    rcases algEquiv_eq_refl_or_starAlgEquiv hΔ f with rfl | rfl
    · simp
    · simp [starAlgEquiv_ne_refl_of_discr_ne_zero hΔ]
  right_inv u := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    · simp [starAlgEquiv_ne_refl_of_discr_ne_zero hΔ]
  map_mul' f g := by
    have h1 : (1 : QuadraticAlgebra R a b ≃ₐ[R] _) = AlgEquiv.refl := rfl
    have hmul : (starAlgEquiv : QuadraticAlgebra R a b ≃ₐ[R] _) * starAlgEquiv = 1 := by
      rw [← sq, starAlgEquiv_sq]
    have hne := starAlgEquiv_ne_refl_of_discr_ne_zero hΔ
    rcases algEquiv_eq_refl_or_starAlgEquiv hΔ f with rfl | rfl <;>
      rcases algEquiv_eq_refl_or_starAlgEquiv hΔ g with rfl | rfl <;>
      dsimp only <;>
      split_ifs with h <;>
      simp_all [← h1]

/-- Definitional formula for `autMulEquivIntUnits`: `autMulEquivIntUnits hΔ f` is `1` when
`f = AlgEquiv.refl` and `-1` otherwise. -/
theorem autMulEquivIntUnits_def (hΔ : discr a b ≠ 0)
    (f : QuadraticAlgebra R a b ≃ₐ[R] QuadraticAlgebra R a b)
    [Decidable (f = AlgEquiv.refl)] :
    autMulEquivIntUnits hΔ f = if f = AlgEquiv.refl then 1 else -1 := by
  change (let _ := Classical.propDecidable (f = AlgEquiv.refl);
    if f = AlgEquiv.refl then (1 : ℤˣ) else -1) = _
  split_ifs <;> rfl

/-- Explicit inverse formula for `autMulEquivIntUnits`. -/
theorem autMulEquivIntUnits_symm_apply (hΔ : discr a b ≠ 0) (u : ℤˣ) :
    (autMulEquivIntUnits hΔ).symm u = if u = 1 then AlgEquiv.refl else starAlgEquiv :=
  rfl

/-- `autMulEquivIntUnits hΔ` sends the identity automorphism `AlgEquiv.refl` to `1 : ℤˣ`. -/
@[simp]
theorem autMulEquivIntUnits_refl (hΔ : discr a b ≠ 0) :
    autMulEquivIntUnits hΔ AlgEquiv.refl = 1 :=
  map_one (autMulEquivIntUnits hΔ)

/-- `autMulEquivIntUnits hΔ` sends `starAlgEquiv` to `-1 : ℤˣ`. -/
@[simp]
theorem autMulEquivIntUnits_starAlgEquiv (hΔ : discr a b ≠ 0) :
    autMulEquivIntUnits hΔ starAlgEquiv = -1 := by
  classical
  rw [autMulEquivIntUnits_def, ite_eq_right_iff]
  exact fun h ↦ (starAlgEquiv_ne_refl_of_discr_ne_zero hΔ h).elim

/-- The inverse `(autMulEquivIntUnits hΔ).symm` sends `1 : ℤˣ` to `AlgEquiv.refl`. -/
@[simp]
theorem autMulEquivIntUnits_symm_one (hΔ : discr a b ≠ 0) :
    (autMulEquivIntUnits hΔ).symm 1 = AlgEquiv.refl :=
  rfl

/-- The inverse `(autMulEquivIntUnits hΔ).symm` sends `-1 : ℤˣ` to `starAlgEquiv`. -/
@[simp]
theorem autMulEquivIntUnits_symm_neg_one (hΔ : discr a b ≠ 0) :
    (autMulEquivIntUnits hΔ).symm (-1) = starAlgEquiv :=
  rfl

/-- `autMulEquivIntUnits hΔ f = 1` if and only if `f = AlgEquiv.refl`. -/
theorem autMulEquivIntUnits_eq_one_iff (hΔ : discr a b ≠ 0)
    (f : QuadraticAlgebra R a b ≃ₐ[R] QuadraticAlgebra R a b) :
    autMulEquivIntUnits hΔ f = 1 ↔ f = AlgEquiv.refl := by
  rw [← autMulEquivIntUnits_refl hΔ]
  exact (autMulEquivIntUnits hΔ).injective.eq_iff

/-- `autMulEquivIntUnits hΔ f = -1` if and only if `f = starAlgEquiv`. -/
theorem autMulEquivIntUnits_eq_neg_one_iff (hΔ : discr a b ≠ 0)
    (f : QuadraticAlgebra R a b ≃ₐ[R] QuadraticAlgebra R a b) :
    autMulEquivIntUnits hΔ f = -1 ↔ f = starAlgEquiv := by
  rw [← autMulEquivIntUnits_starAlgEquiv hΔ]
  exact (autMulEquivIntUnits hΔ).injective.eq_iff

/-- Over an integral domain `R` with `discr a b ≠ 0`, the automorphism group of
`QuadraticAlgebra R a b` has cardinality `2`. -/
theorem natCard_aut_eq_two (hΔ : discr a b ≠ 0) :
    Nat.card (QuadraticAlgebra R a b ≃ₐ[R] QuadraticAlgebra R a b) = 2 := by
  rw [Nat.card_congr (autMulEquivIntUnits hΔ).toEquiv, Nat.card_eq_fintype_card]
  decide

end AutDomain

/-! ### 3. Galois and separability theory of quadratic field extensions -/

section GaloisField

variable {K : Type*} [Field K] {a b : K} [Fact (∀ r : K, r ^ 2 ≠ a + b * r)]

/-- Over a field `K` where `QuadraticAlgebra K a b` is a field with `discr a b ≠ 0`, every
`K`-algebra endomorphism is either the identity or `starAlgEquiv`. -/
theorem algHom_eq_id_or_starAlgEquiv_of_discr_ne_zero (hΔ : discr a b ≠ 0)
    (f : QuadraticAlgebra K a b →ₐ[K] QuadraticAlgebra K a b) :
    f = AlgHom.id K _ ∨ f = (starAlgEquiv : QuadraticAlgebra K a b ≃ₐ[K] _).toAlgHom :=
  algHom_eq_id_or_starAlgEquiv_of_injective hΔ f f.toRingHom.injective

/-- Every quadratic field extension `QuadraticAlgebra K a b` over `K` is normal, regardless of
characteristic or separability. -/
theorem normal_of_fact : Normal K (QuadraticAlgebra K a b) :=
  Algebra.IsQuadraticExtension.normal K (QuadraticAlgebra K a b)

/-- A quadratic field extension `QuadraticAlgebra K a b` with nonzero discriminant is Galois over
`K`. -/
theorem isGalois_of_discr_ne_zero (hΔ : discr a b ≠ 0) :
    IsGalois K (QuadraticAlgebra K a b) :=
  IsGalois.of_card_aut_eq_finrank K (QuadraticAlgebra K a b)
    (by rw [natCard_aut_eq_two hΔ, finrank_eq_two])

/-- A quadratic field extension `QuadraticAlgebra K a b` with nonzero discriminant is separable over
`K`. -/
theorem isSeparable_of_discr_ne_zero (hΔ : discr a b ≠ 0) :
    Algebra.IsSeparable K (QuadraticAlgebra K a b) :=
  (isGalois_of_discr_ne_zero hΔ).to_isSeparable

/-- When `QuadraticAlgebra K a b` is a field with `discr a b = 0` (the purely inseparable
characteristic-two case), the only `K`-algebra automorphism is `AlgEquiv.refl`. -/
theorem algEquiv_eq_refl_of_discr_eq_zero (hΔ : discr a b = 0)
    (f : QuadraticAlgebra K a b ≃ₐ[K] QuadraticAlgebra K a b) :
    f = AlgEquiv.refl := by
  have h2 : (2 : K) = 0 := by
    by_contra h2ne
    apply Fact.out (p := ∀ r : K, r ^ 2 ≠ a + b * r) (b / 2)
    rw [discr_def] at hΔ
    field_simp
    linear_combination -hΔ
  have hb : b = 0 := by
    have hb2 : b ^ 2 = 0 := by
      rw [discr_def] at hΔ
      linear_combination hΔ - (2 * a) * h2
    exact sq_eq_zero_iff.mp hb2
  have h2qa : (2 : QuadraticAlgebra K a b) = 0 := by ext <;> simp [h2]
  have hbω : (b • ω : QuadraticAlgebra K a b) = 0 := by rw [hb, zero_smul]
  have hsq : (f ω - ω) ^ 2 = 0 := by
    have hfω : f ω ^ 2 = ω ^ 2 := by
      rw [← map_pow, omega_pow_two_eq_add, hbω, add_zero, map_smul, map_one]
    linear_combination hfω + (ω ^ 2 - f ω * ω) * h2qa
  have hω : f ω = ω := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  exact AlgEquiv.coe_toAlgHom_injective (algHom_ext hω)

/-- When `QuadraticAlgebra K a b` is a field with `discr a b = 0`, its automorphism group is
trivial and has cardinality `1`. -/
theorem natCard_aut_eq_one_of_discr_eq_zero (hΔ : discr a b = 0) :
    Nat.card (QuadraticAlgebra K a b ≃ₐ[K] QuadraticAlgebra K a b) = 1 := by
  have : Subsingleton (QuadraticAlgebra K a b ≃ₐ[K] QuadraticAlgebra K a b) :=
    ⟨fun f g ↦ by rw [algEquiv_eq_refl_of_discr_eq_zero hΔ f,
      algEquiv_eq_refl_of_discr_eq_zero hΔ g]⟩
  exact Nat.card_unique

/-- A quadratic field extension `QuadraticAlgebra K a b` is Galois over `K` if and only if
`discr a b ≠ 0`. -/
theorem isGalois_iff_discr_ne_zero :
    IsGalois K (QuadraticAlgebra K a b) ↔ discr a b ≠ 0 := by
  refine ⟨fun hG hΔ ↦ ?_, isGalois_of_discr_ne_zero⟩
  have hcard := @IsGalois.card_aut_eq_finrank K _ (QuadraticAlgebra K a b) _ _ _ hG
  rw [natCard_aut_eq_one_of_discr_eq_zero hΔ, finrank_eq_two] at hcard
  omega

/-- A quadratic field extension `QuadraticAlgebra K a b` is separable over `K` if and only if
`discr a b ≠ 0`. -/
theorem isSeparable_iff_discr_ne_zero :
    Algebra.IsSeparable K (QuadraticAlgebra K a b) ↔ discr a b ≠ 0 := by
  rw [← isGalois_iff_discr_ne_zero, isGalois_iff]
  exact ⟨fun h ↦ ⟨h, normal_of_fact⟩, fun h ↦ h.1⟩

end GaloisField

/-! ### 4. Artin–Schreier normal form and characteristic-two classification -/

section ArtinSchreierGeneral

variable {K : Type*} [Field K]

/-- **Artin–Schreier normal form isomorphism**: over any field `K` with `b ≠ 0`, rescaling the
generator `ω ↦ b • ω` identifies `QuadraticAlgebra K a b` with
`QuadraticAlgebra K (a / b ^ 2) 1`. -/
def algEquivArtinSchreier {a b : K} (hb : b ≠ 0) :
    QuadraticAlgebra K a b ≃ₐ[K] QuadraticAlgebra K (a / b ^ 2) 1 :=
  changeGeneratorEquiv (a / b ^ 2) 1 (Units.mk0 b hb) 0
    (by simp only [Units.val_mk0]; field_simp; ring) (by simp)

/-- Definitional coordinate formula for `algEquivArtinSchreier`: it sends `⟨x, y⟩` to
`⟨x, b * y⟩`. -/
theorem algEquivArtinSchreier_def {a b : K} (hb : b ≠ 0) (z : QuadraticAlgebra K a b) :
    algEquivArtinSchreier hb z = ⟨z.re, b * z.im⟩ := by
  ext <;> simp [algEquivArtinSchreier, mul_comm]

/-- The real coordinate of `algEquivArtinSchreier hb z` equals `z.re`. -/
@[simp, grind =]
theorem algEquivArtinSchreier_apply_re {a b : K} (hb : b ≠ 0) (z : QuadraticAlgebra K a b) :
    (algEquivArtinSchreier hb z).re = z.re := by
  simp [algEquivArtinSchreier_def]

/-- The imaginary coordinate of `algEquivArtinSchreier hb z` equals `b * z.im`. -/
@[simp, grind =]
theorem algEquivArtinSchreier_apply_im {a b : K} (hb : b ≠ 0) (z : QuadraticAlgebra K a b) :
    (algEquivArtinSchreier hb z).im = b * z.im := by
  simp [algEquivArtinSchreier_def]

/-- `algEquivArtinSchreier hb` maps the canonical generator `ω` to `b • ω`. -/
@[simp]
theorem algEquivArtinSchreier_omega {a b : K} (hb : b ≠ 0) :
    algEquivArtinSchreier hb (ω : QuadraticAlgebra K a b) = b • ω := by
  ext <;> simp

/-- The real coordinate of `(algEquivArtinSchreier hb).symm z` equals `z.re`. -/
@[simp, grind =]
theorem algEquivArtinSchreier_symm_apply_re {a b : K} (hb : b ≠ 0)
    (z : QuadraticAlgebra K (a / b ^ 2) 1) :
    ((algEquivArtinSchreier hb).symm z).re = z.re := by
  simpa using (algEquivArtinSchreier_apply_re hb ((algEquivArtinSchreier hb).symm z)).symm

/-- The imaginary coordinate of `(algEquivArtinSchreier hb).symm z` equals `b⁻¹ * z.im`. -/
@[simp, grind =]
theorem algEquivArtinSchreier_symm_apply_im {a b : K} (hb : b ≠ 0)
    (z : QuadraticAlgebra K (a / b ^ 2) 1) :
    ((algEquivArtinSchreier hb).symm z).im = b⁻¹ * z.im := by
  have h := algEquivArtinSchreier_apply_im hb ((algEquivArtinSchreier hb).symm z)
  rw [AlgEquiv.apply_symm_apply] at h
  rw [h, inv_mul_cancel_left₀ hb]

/-- The inverse `(algEquivArtinSchreier hb).symm` maps `ω` to `b⁻¹ • ω`. -/
@[simp]
theorem algEquivArtinSchreier_symm_omega {a b : K} (hb : b ≠ 0) :
    (algEquivArtinSchreier (a := a) hb).symm ω = b⁻¹ • ω := by
  ext <;> simp

/-- `QuadraticAlgebra K c 1` is a field if and only if `t ^ 2 + t ≠ c` for every `t : K`. -/
theorem artinSchreier_isField_iff (c : K) :
    IsField (QuadraticAlgebra K c 1) ↔ ∀ t : K, t ^ 2 + t ≠ c := by
  rw [isField_iff_forall_sq_ne]
  exact ⟨fun h t ht ↦ h (-t) (by linear_combination ht),
    fun h r hr ↦ h (-r) (by linear_combination hr)⟩

/-- Over any field `K` (in particular in characteristic `2`), `QuadraticAlgebra K a b` is a field
if and only if either `b ≠ 0` and `a / b ^ 2` does not lie in the image of `t ↦ t ^ 2 + t`, or
`b = 0` and `a` is not a square in `K`. -/
theorem isField_iff_artinSchreier_or_not_isSquare (a b : K) :
    IsField (QuadraticAlgebra K a b) ↔
      (b ≠ 0 ∧ ∀ t : K, t ^ 2 + t ≠ a / b ^ 2) ∨ (b = 0 ∧ ¬ IsSquare a) := by
  by_cases hb : b = 0
  · subst hb
    simp [isField_iff_not_isSquare]
  · simp only [hb, ne_eq, not_false_eq_true, true_and, false_and, or_false]
    rw [← artinSchreier_isField_iff (a / b ^ 2)]
    exact ⟨fun h ↦ (algEquivArtinSchreier hb).symm.toMulEquiv.isField h,
      fun h ↦ (algEquivArtinSchreier hb).toMulEquiv.isField h⟩

end ArtinSchreierGeneral

/-- In characteristic `2`, the discriminant of `QuadraticAlgebra R a b` equals `b ^ 2`. -/
@[simp]
theorem discr_of_char_two {R : Type*} [CommSemiring R] [CharP R 2] (a b : R) :
    discr a b = b ^ 2 := by
  rw [discr_def]
  have h4 : (4 : R) = 0 := by
    calc
      (4 : R) = 2 * 2 := by norm_num
      _ = 0 := by rw [CharTwo.two_eq_zero, zero_mul]
  rw [h4, zero_mul, add_zero]

section ArtinSchreierCharTwo

variable {K : Type*} [Field K] [CharP K 2]

/-- Over a field `K` of characteristic `2`, `QuadraticAlgebra K c 1` splits as `K × K` if and only
if `c` lies in the image of the Artin–Schreier map `t ↦ t ^ 2 + t`. -/
theorem artinSchreier_nonempty_algEquiv_prod_iff (c : K) :
    Nonempty (QuadraticAlgebra K c 1 ≃ₐ[K] K × K) ↔ ∃ t : K, t ^ 2 + t = c := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨t, ht⟩ ↦ ?_⟩
  · by_contra h
    push Not at h
    have := (e.symm.toMulEquiv.isField ((artinSchreier_isField_iff c).mpr h)).isDomain
    exact false_of_nontrivial_of_product_domain K K
  · refine ⟨algEquivProdOfRoots (t + 1) t (by simp) ?_ ?_⟩
    · rw [CharTwo.neg_eq, ← ht]
      ring
    · have h2t : t + t = 0 := CharTwo.add_self_eq_zero t
      linear_combination -h2t

/-- **Artin–Schreier dichotomy** in characteristic `2`: every Artin–Schreier algebra
`QuadraticAlgebra K c 1` either splits as `K × K` or is a field. -/
theorem artinSchreier_dichotomy (c : K) :
    Nonempty (QuadraticAlgebra K c 1 ≃ₐ[K] K × K) ∨ IsField (QuadraticAlgebra K c 1) := by
  rw [artinSchreier_nonempty_algEquiv_prod_iff, artinSchreier_isField_iff]
  by_cases h : ∃ t : K, t ^ 2 + t = c
  · exact .inl h
  · push Not at h
    exact .inr h

/-- In characteristic `2`, an Artin–Schreier algebra `QuadraticAlgebra K c 1` is never isomorphic
to `DualNumber K`. -/
theorem isEmpty_artinSchreier_algEquiv_dualNumber (c : K) :
    IsEmpty (QuadraticAlgebra K c 1 ≃ₐ[K] DualNumber K) := by
  refine ⟨fun e ↦ ?_⟩
  rcases artinSchreier_dichotomy c with ⟨⟨e'⟩⟩ | hfield
  · exact DualNumber.not_isReduced <|
      isReduced_of_injective (e.symm.trans e') (AlgEquiv.injective _)
  · exact DualNumber.not_isField <| e.symm.toMulEquiv.isField hfield

/-- **Artin–Schreier isomorphism classification** in characteristic `2`:
`QuadraticAlgebra K c 1` and `QuadraticAlgebra K c' 1` are isomorphic as `K`-algebras if and only
if `c + c'` lies in the image of the Artin–Schreier map `t ↦ t ^ 2 + t`. -/
theorem artinSchreier_nonempty_algEquiv_iff (c c' : K) :
    Nonempty (QuadraticAlgebra K c 1 ≃ₐ[K] QuadraticAlgebra K c' 1) ↔
      ∃ t : K, t ^ 2 + t = c + c' := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨t, ht⟩ ↦ ?_⟩
  · have hdiscr := discr_eq_im_sq_mul_discr e.toAlgHom e.injective
    simp only [AlgEquiv.toAlgHom_apply, discr_of_char_two, one_pow, mul_one] at hdiscr
    have him : (e ω).im = 1 := by
      rcases sq_eq_one_iff.mp hdiscr.symm with h | h
      · exact h
      · rw [h, CharTwo.neg_eq]
    have hnm := norm_algHom_omega e.toAlgHom e.injective
    rw [AlgEquiv.toAlgHom_apply, norm_def, him, CharTwo.neg_eq] at hnm
    refine ⟨(e ω).re, ?_⟩
    have hnm' : (e ω).re ^ 2 + (e ω).re + c' = c := by
      rw [← sq, one_mul, mul_one, mul_one, mul_one, CharTwo.sub_eq_add] at hnm
      exact hnm
    exact CharTwo.add_eq_iff_eq_add.mp hnm'
  · refine ⟨changeGeneratorEquiv c' 1 1 t ?_ ?_⟩
    · simp only [Units.val_one, one_pow, one_mul, CharTwo.sub_eq_add]
      have hc' : c' + c' = 0 := CharTwo.add_self_eq_zero c'
      linear_combination -ht - hc'
    · rw [Units.val_one, one_mul, CharTwo.two_eq_zero, zero_mul, add_zero]

/-- In characteristic `2`, `QuadraticAlgebra K a b` splits as `K × K` if and only if `b ≠ 0` and
`a / b ^ 2` lies in the image of `t ↦ t ^ 2 + t`. -/
theorem nonempty_algEquiv_prod_iff_of_char_two (a b : K) :
    Nonempty (QuadraticAlgebra K a b ≃ₐ[K] K × K) ↔
      b ≠ 0 ∧ ∃ t : K, t ^ 2 + t = a / b ^ 2 := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨hb, ht⟩ ↦ ?_⟩
  · by_cases hb : b = 0
    · subst hb
      exact (isEmpty_algEquiv_prod_of_char_two a).elim e
    · refine ⟨hb, (artinSchreier_nonempty_algEquiv_prod_iff (a / b ^ 2)).mp ?_⟩
      exact ⟨(algEquivArtinSchreier hb).symm.trans e⟩
  · obtain ⟨e⟩ := (artinSchreier_nonempty_algEquiv_prod_iff (a / b ^ 2)).mpr ht
    exact ⟨(algEquivArtinSchreier hb).trans e⟩

/-- In characteristic `2`, `QuadraticAlgebra K a b` is isomorphic to `DualNumber K` if and only if
`b = 0` and `a` is a square in `K`. -/
theorem nonempty_algEquiv_dualNumber_iff_of_char_two (a b : K) :
    Nonempty (QuadraticAlgebra K a b ≃ₐ[K] DualNumber K) ↔ b = 0 ∧ IsSquare a := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨hb, ha⟩ ↦ ?_⟩
  · by_cases hb : b = 0
    · subst hb
      refine ⟨rfl, ?_⟩
      by_contra ha
      exact DualNumber.not_isField <|
        e.symm.toMulEquiv.isField (isField_iff_not_isSquare.mpr ha)
    · exact (isEmpty_artinSchreier_algEquiv_dualNumber (a / b ^ 2)).elim
        ((algEquivArtinSchreier hb).symm.trans e)
  · subst hb
    exact nonempty_algEquiv_dualNumber_of_isSquare_of_char_two ha

/-- Over a field `K` of characteristic `2`, any quadratic field extension `QuadraticAlgebra K a b`
with `b ≠ 0` is separable over `K`. -/
theorem isSeparable_of_char_two_of_ne_zero {a b : K} [Fact (∀ r : K, r ^ 2 ≠ a + b * r)]
    (hb : b ≠ 0) : Algebra.IsSeparable K (QuadraticAlgebra K a b) :=
  isSeparable_of_discr_ne_zero (by rw [discr_of_char_two]; exact pow_ne_zero 2 hb)

/-- Over a field `K` of characteristic `2`, `QuadraticAlgebra K a 0` is purely inseparable over `K`
(in particular, when `a` is not a square in `K`, `QuadraticAlgebra K a 0` is a purely inseparable
quadratic field extension of `K`). -/
theorem isPurelyInseparable_of_char_two (a : K) :
    IsPurelyInseparable K (QuadraticAlgebra K a 0) := by
  rw [isPurelyInseparable_iff]
  intro z
  have hz2 : z ^ 2 = algebraMap K (QuadraticAlgebra K a 0) (z.re ^ 2 + a * z.im ^ 2) := by
    ext
    · simp [sq, mul_assoc]
    · simp [sq, mul_comm z.im z.re, CharTwo.add_self_eq_zero]
  set c : K := z.re ^ 2 + a * z.im ^ 2
  set p : Polynomial K := Polynomial.X ^ 2 - Polynomial.C c
  have hp_monic : p.Monic := Polynomial.monic_X_pow_sub_C c two_ne_zero
  have hp_deg : p.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C (n := 2) c
  have hp_aeval : Polynomial.aeval z p = 0 := by simp [p, c, hz2]
  have hint : IsIntegral K z := ⟨p, hp_monic, hp_aeval⟩
  refine ⟨hint, fun hsep ↦ ?_⟩
  have hdvd : minpoly K z ∣ p := minpoly.dvd K z hp_aeval
  have hdeg_le : (minpoly K z).natDegree ≤ 2 :=
    (Polynomial.natDegree_le_of_dvd hdvd hp_monic.ne_zero).trans_eq hp_deg
  have hdeg_pos : 0 < (minpoly K z).natDegree := minpoly.natDegree_pos hint
  rcases Nat.le_succ_iff.mp hdeg_le with hdeg1 | hdeg2
  · exact minpoly.natDegree_eq_one_iff.mp (Nat.le_antisymm hdeg1 hdeg_pos)
  · exfalso
    have heq : p = minpoly K z :=
      Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hp_monic hdvd (by omega)
    have hderiv : p.derivative = 0 := by
      simp [p, CharTwo.add_self_eq_zero]
    rw [IsSeparable, ← heq, Polynomial.Separable, hderiv, isCoprime_zero_right] at hsep
    have hdeg0 : p.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hsep
    omega

/-- **Characteristic-two trichotomy**: over a field `K` of characteristic `2`, every quadratic
algebra `QuadraticAlgebra K a b` is isomorphic to `K × K`, is a field, or is isomorphic to
`DualNumber K`. -/
theorem trichotomy_char_two (a b : K) :
    Nonempty (QuadraticAlgebra K a b ≃ₐ[K] K × K) ∨
      IsField (QuadraticAlgebra K a b) ∨
      Nonempty (QuadraticAlgebra K a b ≃ₐ[K] DualNumber K) := by
  by_cases hb : b = 0
  · subst hb
    by_cases ha : IsSquare a
    · exact .inr (.inr (nonempty_algEquiv_dualNumber_of_isSquare_of_char_two ha))
    · exact .inr (.inl (isField_iff_not_isSquare.mpr ha))
  · rcases artinSchreier_dichotomy (a / b ^ 2) with ⟨⟨e⟩⟩ | hfield
    · exact .inl ⟨(algEquivArtinSchreier hb).trans e⟩
    · exact .inr (.inl ((algEquivArtinSchreier hb).toMulEquiv.isField hfield))

end ArtinSchreierCharTwo

/-! ### 5. Concrete boundary and characteristic-two witnesses -/

section Witnesses

/-- Concrete characteristic-two witness over `ZMod 2`: `X ^ 2 + X + 1` has no root in `ZMod 2`,
and `QuadraticAlgebra (ZMod 2) 1 1` (`𝔽₄`) is a Galois Artin–Schreier field extension with
`Nat.card Gal = 2` and nontrivial `starAlgEquiv`; `QuadraticAlgebra (ZMod 2) 0 1` splits as
`ZMod 2 × ZMod 2` and is not isomorphic to `QuadraticAlgebra (ZMod 2) 1 1`; and
`QuadraticAlgebra (ZMod 2) 0 0` is isomorphic to `DualNumber (ZMod 2)` with trivial conjugation. -/
theorem artinSchreier_galois_zmod2_witness :
    (∀ r : ZMod 2, r ^ 2 ≠ 1 + 1 * r) ∧
      ∀ [Fact (∀ r : ZMod 2, r ^ 2 ≠ 1 + 1 * r)],
        IsField (QuadraticAlgebra (ZMod 2) 1 1) ∧
        IsGalois (ZMod 2) (QuadraticAlgebra (ZMod 2) 1 1) ∧
        Nat.card (QuadraticAlgebra (ZMod 2) 1 1 ≃ₐ[ZMod 2] QuadraticAlgebra (ZMod 2) 1 1) = 2 ∧
        (starAlgEquiv : QuadraticAlgebra (ZMod 2) 1 1 ≃ₐ[ZMod 2] _) ≠ AlgEquiv.refl ∧
        Nonempty (QuadraticAlgebra (ZMod 2) 0 1 ≃ₐ[ZMod 2] ZMod 2 × ZMod 2) ∧
        ¬ Nonempty (QuadraticAlgebra (ZMod 2) 1 1 ≃ₐ[ZMod 2] QuadraticAlgebra (ZMod 2) 0 1) ∧
        Nonempty (QuadraticAlgebra (ZMod 2) 0 0 ≃ₐ[ZMod 2] DualNumber (ZMod 2)) ∧
        (starAlgEquiv : QuadraticAlgebra (ZMod 2) 0 0 ≃ₐ[ZMod 2] _) = AlgEquiv.refl := by
  refine ⟨by decide, ?_⟩
  intro _
  have hΔ : discr (1 : ZMod 2) 1 ≠ 0 := by rw [discr_def]; decide
  refine ⟨?_, isGalois_of_discr_ne_zero hΔ, natCard_aut_eq_two hΔ,
    starAlgEquiv_ne_refl_of_discr_ne_zero hΔ, ?_, ?_, ?_, ?_⟩
  · exact (artinSchreier_isField_iff (1 : ZMod 2)).mpr (by decide)
  · exact (artinSchreier_nonempty_algEquiv_prod_iff (0 : ZMod 2)).mpr ⟨0, by decide⟩
  · rw [artinSchreier_nonempty_algEquiv_iff]
    decide
  · exact (nonempty_algEquiv_dualNumber_iff_of_char_two (0 : ZMod 2) 0).mpr ⟨rfl, ⟨0, by decide⟩⟩
  · exact starAlgEquiv_eq_refl_iff.mpr ⟨rfl, by decide⟩

/-- Over `ℚ`, the zero-discriminant dual-number algebra `QuadraticAlgebra ℚ 0 0` admits an
automorphism distinct from both `1` and `starAlgEquiv` (rescaling `ω` by `2`). -/
theorem exists_algEquiv_rat_zero_zero_ne_one_ne_star :
    ∃ f : QuadraticAlgebra ℚ 0 0 ≃ₐ[ℚ] QuadraticAlgebra ℚ 0 0,
      f ≠ 1 ∧ f ≠ starAlgEquiv := by
  refine ⟨unitsToAutZero (Units.mk0 (2 : ℚ) two_ne_zero), ?_, ?_⟩
  · intro h
    have him := congrArg (fun g : QuadraticAlgebra ℚ 0 0 ≃ₐ[ℚ] _ ↦ (g ω).im) h
    norm_num at him
  · intro h
    have him := congrArg (fun g : QuadraticAlgebra ℚ 0 0 ≃ₐ[ℚ] _ ↦ (g ω).im) h
    norm_num at him

/-- Over the non-domain product ring `ℚ × ℚ`, the algebra `QuadraticAlgebra (ℚ × ℚ) 1 0`
has unit discriminant `4` yet admits an automorphism distinct from `1` and `starAlgEquiv`,
namely rescaling `ω ↦ (1, -1) • ω`. -/
theorem exists_algEquiv_rat_prod_rat_one_zero_ne_one_ne_star :
    ∃ f : QuadraticAlgebra (ℚ × ℚ) 1 0 ≃ₐ[ℚ × ℚ] QuadraticAlgebra (ℚ × ℚ) 1 0,
      f ≠ 1 ∧ f ≠ starAlgEquiv := by
  let u : (ℚ × ℚ)ˣ :=
    { val := (1, -1)
      inv := (1, -1)
      val_inv := by ext <;> norm_num
      inv_val := by ext <;> norm_num }
  refine ⟨smulOmegaEquiv u (by ext <;> norm_num), ?_, ?_⟩
  · intro h
    have him :=
      congrArg (fun g : QuadraticAlgebra (ℚ × ℚ) 1 0 ≃ₐ[ℚ × ℚ] _ ↦ (g ω).im.2) h
    simp only [smulOmegaEquiv_apply_im, im_omega, mul_one, AlgEquiv.one_apply, u] at him
    norm_num at him
  · intro h
    have him :=
      congrArg (fun g : QuadraticAlgebra (ℚ × ℚ) 1 0 ≃ₐ[ℚ × ℚ] _ ↦ (g ω).im.1) h
    simp only [smulOmegaEquiv_apply_im, im_omega, mul_one, starAlgEquiv_apply, im_star, u] at him
    norm_num at him

end Witnesses

end QuadraticAlgebra
