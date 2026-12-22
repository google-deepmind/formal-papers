module

public import PaperLib.NumberTheory.QuadraticOrder.SingularPrime.Defs
public import TauCeti.NumberTheory.NumberField.Global.Orders.IntAddMulOrder

import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.OrderOfConductor
import TauCeti.NumberTheory.NumberField.RingOfIntegers.IntCast
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Norm
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Singular Primes, Multiplier Overorders, and Invertibility Criteria in Quadratic Orders

Construction and arithmetic structure of the singular prime ideal `𝔭_{f, p} = p O_f + f 𝓞 K`
above a prime divisor `p ∣ f` of the conductor of a quadratic order `O_f = ℤ + f 𝓞 K`, its residue
field `O_f ⧸ 𝔭_{f, p} ≃+* ZMod p`, uniqueness above `p`, exact multiplier ring
`(O_f : 𝔭_{f, p}) = O_{f / p}`, non-invertibility, and the equivalence between invertibility and
regularity for nonzero prime ideals of orders in quadratic number fields.

## Main declarations

- **Singular prime ideal & residue field**: `TauCeti.GlobalNumberFields.singularPrime`,
  `NumberFieldOrder.singularPrime_def`, `NumberFieldOrder.neZero_div_of_dvd`,
  `NumberFieldOrder.mem_conductorContraction_intAddMulOrder_iff`,
  `NumberFieldOrder.mem_singularPrime_iff`, `NumberFieldOrder.quotientSingularPrimeEquivZMod`,
  `NumberFieldOrder.quotientSingularPrimeEquivZMod_mk_intCast`,
  `NumberFieldOrder.quotientSingularPrimeEquivZMod_symm_intCast`,
  `NumberFieldOrder.card_quotient_singularPrime`, `NumberFieldOrder.isMaximal_singularPrime`,
  `NumberFieldOrder.singularPrime_ne_bot`, `NumberFieldOrder.isSingularPrime_singularPrime`,
  `NumberFieldOrder.comap_intCastRingHom_singularPrime`,
  `NumberFieldOrder.comap_int_singularPrime`,
  `NumberFieldOrder.conductorContraction_le_of_natCast_mem_isPrime`,
  `NumberFieldOrder.isPrime_and_natCast_mem_iff_eq_singularPrime`.
- **Multiplier overorder & invertibility**: `NumberFieldOrder.mem_coeIdeal_singularPrime_iff`,
  `NumberFieldOrder.coe_coeIdeal_singularPrime`, `NumberFieldOrder.singularPrime_sq_eq`,
  `NumberFieldOrder.singularPrime_sq_ne_span`, `NumberFieldOrder.multiplierRing_singularPrime`,
  `NumberFieldOrder.intAddMulOrder_lt_div_of_dvd`,
  `NumberFieldOrder.not_isProperFractionalIdeal_singularPrime`,
  `NumberFieldOrder.not_isUnit_coeIdeal_singularPrime`,
  `NumberFieldOrder.isRegularPrime_iff_not_dvd_of_natCast_mem`,
  `NumberFieldOrder.isUnit_coeIdeal_iff_isRegularPrime`,
  `NumberFieldOrder.isUnit_coeIdeal_iff_not_dvd_of_natCast_mem`,
  `NumberFieldOrder.isUnit_coeIdeal_iff_not_dvd_index_of_natCast_mem`,
  `NumberFieldOrder.isUnit_coeIdeal_iff_isRegularPrime_of_finrank_eq_two`.
-/

public section
noncomputable section

open NumberField
open scoped nonZeroDivisors

namespace TauCeti.GlobalNumberFields

/-- The ideal `𝔭_{f, p} := p O_f + (𝔣(O_f) ∩ O_f)` of `O_f = ℤ + f 𝓞 K`. -/
def singularPrime (K : Type*) [Field K] [NumberField K] (f p : ℕ) [NeZero f] :
    Ideal (intAddMulOrder K f).toSubalgebra :=
  Ideal.span {(p : (intAddMulOrder K f).toSubalgebra)} ⊔
    (intAddMulOrder K f).conductorContraction

namespace NumberFieldOrder

section SingularPrimeStructure

variable {K : Type*} [Field K] [NumberField K]

/-- Definitional unfolding of `singularPrime`. -/
theorem singularPrime_def (f p : ℕ) [NeZero f] :
    singularPrime K f p =
      Ideal.span {(p : (intAddMulOrder K f).toSubalgebra)} ⊔
        (intAddMulOrder K f).conductorContraction := by rfl

/-- If `f ≠ 0` and `p ∣ f`, then `f / p` is nonzero. -/
theorem neZero_div_of_dvd {f p : ℕ} [NeZero f] (hp : p ∣ f) : NeZero (f / p) :=
  ⟨Nat.div_ne_zero_iff.mpr ⟨fun h0 ↦ NeZero.ne f (by rw [h0, zero_dvd_iff] at hp; exact hp),
    Nat.le_of_dvd (Nat.pos_of_neZero f) hp⟩⟩

/-- In a quadratic field `K`, `x ∈ (intAddMulOrder K f).conductorContraction` iff `x ∈ f 𝓞 K`. -/
theorem mem_conductorContraction_intAddMulOrder_iff (hK : Module.finrank ℚ K = 2)
    {f : ℕ} [NeZero f] {x : (intAddMulOrder K f).toSubalgebra} :
    x ∈ (intAddMulOrder K f).conductorContraction ↔ ∃ y : 𝓞 K, (x : K) = (f : K) * (y : K) := by
  rw [conductorContraction_def, conductor_intAddMulOrder hK f,
    Ideal.mem_map_iff_of_surjective _ (intAddMulOrder K f).toRingOfIntegersEquiv.surjective]
  refine ⟨fun ⟨z, hz, hzx⟩ ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (Ideal.mem_comap.mp hz)
    exact ⟨y, hzx ▸ by simpa using congrArg (algebraMap (𝓞 K) K) hy⟩
  · refine ⟨(intAddMulOrder K f).toRingOfIntegersEquiv.symm x, ?_,
      (intAddMulOrder K f).toRingOfIntegersEquiv.apply_symm_apply x⟩
    exact Ideal.mem_comap.mpr (Ideal.mem_span_singleton.mpr
      ⟨y, RingOfIntegers.coe_injective (by simpa [Subalgebra.coe_val] using hy)⟩)

/-- In a quadratic field `K`, `x ∈ singularPrime K f p` iff `x = p a + f y` (`a ∈ ℤ`, `y ∈ 𝓞 K`). -/
theorem mem_singularPrime_iff (hK : Module.finrank ℚ K = 2) {f p : ℕ} [NeZero f]
    {x : (intAddMulOrder K f).toSubalgebra} :
    x ∈ singularPrime K f p ↔
      ∃ a : ℤ, ∃ y : 𝓞 K, (x : K) = (p : K) * (a : K) + (f : K) * (y : K) := by
  rw [singularPrime, Submodule.mem_sup]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hu
    obtain ⟨a, y₁, hw⟩ := mem_intAddMulOrder.mp w.property
    obtain ⟨y₂, hv'⟩ := (mem_conductorContraction_intAddMulOrder_iff hK).mp hv
    exact ⟨a, (p : 𝓞 K) * y₁ + y₂, by push_cast; rw [hw, hv']; ring⟩
  · rintro ⟨a, y, hxy⟩
    refine ⟨(p : _) * (a : _), Ideal.mem_span_singleton.mpr ⟨a, rfl⟩,
      ⟨(f : K) * (y : K), mem_intAddMulOrder.mpr ⟨0, y, by simp⟩⟩,
      (mem_conductorContraction_intAddMulOrder_iff hK).mpr ⟨y, rfl⟩, Subtype.ext (by simp [hxy])⟩

private def singularPrimeResidueHom {f p : ℕ} [NeZero f] (hp : p ∣ f) :
    (intAddMulOrder K f).toSubalgebra →+* ZMod p :=
  (ZMod.castHom hp (ZMod p)).comp
    ((quotientIntAddMulOrderEquiv K f).toRingHom.comp
      ((Ideal.Quotient.mk _).comp (intAddMulOrder K f).toRingOfIntegersEquiv.symm.toRingHom))

private theorem singularPrimeResidueHom_apply {f p : ℕ} [NeZero f] (hp : p ∣ f)
    {x : (intAddMulOrder K f).toSubalgebra} {a : ℤ} {y : 𝓞 K}
    (hx : (x : K) = a + f * (y : K)) :
    singularPrimeResidueHom hp x = (a : ZMod p) := by
  have hxy : (((intAddMulOrder K f).toRingOfIntegersEquiv.symm x :
      (intAddMulOrder K f).toRingOfIntegers) : 𝓞 K) = a + f * y :=
    RingOfIntegers.coe_injective (by simpa using hx)
  simp only [singularPrimeResidueHom, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, quotientIntAddMulOrderEquiv_mk K hxy, map_intCast]

private theorem singularPrimeResidueHom_surjective {f p : ℕ} [NeZero f] (hp : p ∣ f) :
    Function.Surjective (singularPrimeResidueHom (K := K) hp) := fun z ↦ by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective z
  exact ⟨a, singularPrimeResidueHom_apply hp (y := 0) (by simp)⟩

private theorem ker_singularPrimeResidueHom (hK : Module.finrank ℚ K = 2) {f p : ℕ} [NeZero f]
    (hp : p ∣ f) :
    RingHom.ker (singularPrimeResidueHom (K := K) hp) = singularPrime K f p := by
  ext x
  obtain ⟨a, y, hx⟩ := mem_intAddMulOrder.mp x.property
  rw [RingHom.mem_ker, singularPrimeResidueHom_apply hp hx, ZMod.intCast_zmod_eq_zero_iff_dvd,
    mem_singularPrime_iff hK]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, y, by rw [hc] at hx; push_cast at hx ⊢; exact hx⟩, fun ⟨c, z, hcz⟩ ↦ ?_⟩
  obtain ⟨m, rfl⟩ := hp
  have hdiff : ((a - p * c : ℤ) : K) = (p : K) * (((m : 𝓞 K) * z - (m : 𝓞 K) * y : 𝓞 K) : K) := by
    push_cast at hx hcz ⊢; linear_combination hcz - hx
  have hdvd : (p : ℤ) ∣ a - p * c := (RingOfIntegers.intCast_dvd_intCast (K := K)).mp
    ⟨(m : 𝓞 K) * z - (m : 𝓞 K) * y, RingOfIntegers.coe_injective (by simpa using hdiff)⟩
  exact (dvd_sub_left (dvd_mul_right (p : ℤ) c)).mp hdvd

/-- When `p ∣ f`, `(O_f ⧸ singularPrime K f p) ≃+* ZMod p`. -/
def quotientSingularPrimeEquivZMod (hK : Module.finrank ℚ K = 2)
    {f p : ℕ} [NeZero f] (hp : p ∣ f) :
    ((intAddMulOrder K f).toSubalgebra ⧸ singularPrime K f p) ≃+* ZMod p :=
  (Ideal.quotEquivOfEq (ker_singularPrimeResidueHom hK hp).symm).trans
    (RingHom.quotientKerEquivOfSurjective (singularPrimeResidueHom_surjective hp))

/-- `quotientSingularPrimeEquivZMod` evaluates on rational integer classes as `Int.cast`. -/
theorem quotientSingularPrimeEquivZMod_mk_intCast (hK : Module.finrank ℚ K = 2)
    {f p : ℕ} [NeZero f] (hp : p ∣ f) (a : ℤ) :
    quotientSingularPrimeEquivZMod hK hp
        (Ideal.Quotient.mk (singularPrime K f p) (a : (intAddMulOrder K f).toSubalgebra)) =
      (a : ZMod p) := map_intCast _ a

/-- The inverse of `quotientSingularPrimeEquivZMod` sends `(a : ZMod p)` to the class of `a`. -/
theorem quotientSingularPrimeEquivZMod_symm_intCast (hK : Module.finrank ℚ K = 2)
    {f p : ℕ} [NeZero f] (hp : p ∣ f) (a : ℤ) :
    (quotientSingularPrimeEquivZMod hK hp).symm (a : ZMod p) =
      Ideal.Quotient.mk (singularPrime K f p) (a : (intAddMulOrder K f).toSubalgebra) :=
  map_intCast _ a

/-- When `p ∣ f`, `O_f ⧸ singularPrime K f p` has cardinality `p`. -/
theorem card_quotient_singularPrime (hK : Module.finrank ℚ K = 2)
    {f p : ℕ} [NeZero f] (hp : p ∣ f) :
    Nat.card ((intAddMulOrder K f).toSubalgebra ⧸ singularPrime K f p) = p := by
  rw [Nat.card_congr (quotientSingularPrimeEquivZMod hK hp).toEquiv, Nat.card_zmod]

/-- When `p` is prime and `p ∣ f`, `singularPrime K f p` is a maximal ideal of `O_f`. -/
theorem isMaximal_singularPrime (hK : Module.finrank ℚ K = 2)
    {f p : ℕ} [NeZero f] [Fact p.Prime] (hp : p ∣ f) :
    (singularPrime K f p).IsMaximal := by
  rw [← ker_singularPrimeResidueHom hK hp]
  exact RingHom.ker_isMaximal_of_surjective _ (singularPrimeResidueHom_surjective hp)

/-- For any `f ≠ 0` and `p`, `singularPrime K f p` is nonzero. -/
theorem singularPrime_ne_bot {f p : ℕ} [NeZero f] :
    singularPrime K f p ≠ ⊥ := fun h ↦
  (intAddMulOrder K f).conductorContraction_ne_bot (le_bot_iff.mp (le_sup_right.trans h.le))

/-- When `p` is prime and `p ∣ f`, `singularPrime K f p` is a singular prime ideal of `O_f`. -/
theorem isSingularPrime_singularPrime (hK : Module.finrank ℚ K = 2)
    {f p : ℕ} [NeZero f] [Fact p.Prime] (hp : p ∣ f) :
    (intAddMulOrder K f).IsSingularPrime (singularPrime K f p) :=
  ((intAddMulOrder K f).isSingularPrime_iff).mpr
    ⟨singularPrime_ne_bot, (isMaximal_singularPrime hK hp).isPrime, le_sup_right⟩

/-- When `p ∣ f`, `singularPrime K f p` contracts to `p ℤ` in `ℤ`. -/
@[simp]
theorem comap_intCastRingHom_singularPrime (hK : Module.finrank ℚ K = 2)
    {f p : ℕ} [NeZero f] (hp : p ∣ f) :
    (singularPrime K f p).comap (Int.castRingHom (intAddMulOrder K f).toSubalgebra) =
      Ideal.span {(p : ℤ)} := by
  ext a
  rw [Ideal.mem_comap, ← ker_singularPrimeResidueHom hK hp, RingHom.mem_ker,
    singularPrimeResidueHom_apply hp (a := a) (y := 0) (by simp),
    ZMod.intCast_zmod_eq_zero_iff_dvd, Ideal.mem_span_singleton]

/-- When `p ∣ f`, `singularPrime K f p` contracts along `algebraMap ℤ _` to `p ℤ` in `ℤ`. -/
theorem comap_int_singularPrime (hK : Module.finrank ℚ K = 2)
    {f p : ℕ} [NeZero f] (hp : p ∣ f) :
    (singularPrime K f p).comap (algebraMap ℤ (intAddMulOrder K f).toSubalgebra) =
      Ideal.span {(p : ℤ)} := by
  rw [algebraMap_int_eq, comap_intCastRingHom_singularPrime hK hp]

/-- In a quadratic field `K`, any prime ideal `P` of `O_f` containing `p ∣ f` contains `f 𝓞 K`. -/
theorem conductorContraction_le_of_natCast_mem_isPrime (hK : Module.finrank ℚ K = 2)
    {f p : ℕ} [NeZero f] (hp : p ∣ f)
    {P : Ideal (intAddMulOrder K f).toSubalgebra} [P.IsPrime]
    (hpP : (p : (intAddMulOrder K f).toSubalgebra) ∈ P) :
    (intAddMulOrder K f).conductorContraction ≤ P := by
  let _ : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  obtain ⟨m, hfm⟩ := hp
  intro z hz
  obtain ⟨y, hy⟩ := (mem_conductorContraction_intAddMulOrder_iff hK).mp hz
  have hch : (y : K) ^ 2 = (Algebra.trace ℤ (𝓞 K) y : K) * (y : K) - (Algebra.norm ℤ y : K) := by
    simpa [Algebra.smul_def, ← Algebra.coe_trace_int, ← Algebra.coe_norm_int] using
      Algebra.IsQuadraticExtension.sq_eq_trace_smul_sub_norm ℚ (y : K)
  set wK : K := (m : K) * (Algebra.trace ℤ (𝓞 K) y : K) * (z : K) -
    (p : K) * (m : K) ^ 2 * (Algebra.norm ℤ y : K)
  have hw_mem : wK ∈ (intAddMulOrder K f).toSubalgebra :=
    sub_mem (mul_mem (mul_mem (natCast_mem _ m) (intCast_mem _ _)) z.property)
      (mul_mem (mul_mem (natCast_mem _ p) (pow_mem (natCast_mem _ m) 2)) (intCast_mem _ _))
  have hz_sq : z ^ 2 = (p : (intAddMulOrder K f).toSubalgebra) * ⟨wK, hw_mem⟩ := by
    apply Subtype.ext
    change (z : K) ^ 2 = (p : K) * wK
    simp only [wK, hy, hfm]; push_cast
    linear_combination ((p : K) * (m : K)) ^ 2 * hch
  exact Ideal.IsPrime.mem_of_pow_mem inferInstance 2 (hz_sq ▸ P.mul_mem_right _ hpP)

/-- **Uniqueness of the singular prime above `p ∣ f`**. -/
theorem isPrime_and_natCast_mem_iff_eq_singularPrime (hK : Module.finrank ℚ K = 2)
    {f p : ℕ} [NeZero f] [Fact p.Prime] (hp : p ∣ f)
    {P : Ideal (intAddMulOrder K f).toSubalgebra} :
    P.IsPrime ∧ (p : (intAddMulOrder K f).toSubalgebra) ∈ P ↔ P = singularPrime K f p := by
  refine ⟨fun ⟨hPp, hpP⟩ ↦ ((isMaximal_singularPrime hK hp).eq_of_le hPp.ne_top
    (sup_le ((Ideal.span_singleton_le_iff_mem P).mpr hpP)
      (conductorContraction_le_of_natCast_mem_isPrime hK hp hpP))).symm, ?_⟩
  rintro rfl
  have hle : Ideal.span {(p : (intAddMulOrder K f).toSubalgebra)} ≤ singularPrime K f p :=
    le_sup_left
  exact ⟨(isMaximal_singularPrime hK hp).isPrime, hle (Ideal.mem_span_singleton_self _)⟩

/-- Viewed inside `K`, `z ∈ (singularPrime K f p : FractionalIdeal _ K)` (`p ∣ f`) iff
`z ∈ p O_{f/p}`. -/
theorem mem_coeIdeal_singularPrime_iff (hK : Module.finrank ℚ K = 2) {f p : ℕ} [NeZero f]
    (hp : p ∣ f) {z : K} :
    z ∈ (singularPrime K f p : FractionalIdeal (intAddMulOrder K f).toSubalgebra⁰ K) ↔
      have _ : NeZero (f / p) := neZero_div_of_dvd hp
      ∃ w ∈ (intAddMulOrder K (f / p)).toSubalgebra, z = (p : K) * w := by
  let _ : NeZero (f / p) := neZero_div_of_dvd hp
  have hfp : f = p * (f / p) := (Nat.mul_div_cancel' hp).symm
  rw [FractionalIdeal.mem_coeIdeal]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨a, y, hxy⟩ := (mem_singularPrime_iff hK).mp hx
    refine ⟨(a : K) + ((f / p : ℕ) : K) * (y : K), mem_intAddMulOrder.mpr ⟨a, y, rfl⟩, ?_⟩
    change (x : K) = _
    rw [hxy]; conv_lhs => rw [hfp]
    push_cast; ring
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨a, y, rfl⟩ := mem_intAddMulOrder.mp hw
    set m : ℕ := f / p
    have hfp' : f = p * m := hfp
    have hz_mem : (p : K) * ((a : K) + (m : K) * (y : K)) ∈
        (intAddMulOrder K f).toSubalgebra :=
      mem_intAddMulOrder.mpr ⟨p * a, y, by rw [hfp']; push_cast; ring⟩
    refine ⟨⟨_, hz_mem⟩, (mem_singularPrime_iff hK).mpr ⟨a, y, ?_⟩, rfl⟩
    change (p : K) * ((a : K) + (m : K) * (y : K)) = _
    rw [hfp']; push_cast; ring

/-- Viewed as a subset of `K`, the fractional `O_f`-ideal `singularPrime K f p` (`p ∣ f`) equals
`p O_{f/p}`. -/
theorem coe_coeIdeal_singularPrime (hK : Module.finrank ℚ K = 2) {f p : ℕ} [NeZero f]
    (hp : p ∣ f) :
    ((singularPrime K f p : FractionalIdeal (intAddMulOrder K f).toSubalgebra⁰ K) : Set K) =
      have _ : NeZero (f / p) := neZero_div_of_dvd hp
      {z : K | ∃ w ∈ (intAddMulOrder K (f / p)).toSubalgebra, z = (p : K) * w} :=
  Set.ext fun _ ↦ mem_coeIdeal_singularPrime_iff hK hp

/-- In a quadratic number field `K`, for `p ∣ f`, `𝔭_{f, p} ^ 2 = p 𝔭_{f, p}`. -/
theorem singularPrime_sq_eq (hK : Module.finrank ℚ K = 2) {f p : ℕ} [NeZero f] (hp : p ∣ f) :
    singularPrime K f p ^ 2 =
      Ideal.span {(p : (intAddMulOrder K f).toSubalgebra)} * singularPrime K f p := by
  let R := (intAddMulOrder K f).toSubalgebra
  have hp_mem : (p : R) ∈ singularPrime K f p := (mem_singularPrime_iff hK).mpr ⟨1, 0, by simp⟩
  refine le_antisymm ?_ (sq (singularPrime K f p) ▸
    Ideal.mul_mono_left ((Ideal.span_singleton_le_iff_mem _).mpr hp_mem))
  rw [sq, Ideal.mul_le]
  intro x hx y hy
  obtain ⟨a, y₁, hx'⟩ := (mem_singularPrime_iff hK).mp hx
  obtain ⟨b, y₂, hy'⟩ := (mem_singularPrime_iff hK).mp hy
  obtain ⟨m, hfm⟩ := hp
  set y₃ : 𝓞 K := a • y₂ + b • y₁ + (m : 𝓞 K) * y₁ * y₂
  set zK : K := (p : K) * ((a * b : ℤ) : K) + (f : K) * (y₃ : K)
  have hz_mem : zK ∈ R := mem_intAddMulOrder.mpr ⟨(p : ℤ) * (a * b), y₃, by simp [zK]⟩
  have hxy_eq : x * y = (p : R) * ⟨zK, hz_mem⟩ := by
    apply Subtype.ext
    change (x : K) * (y : K) = (p : K) * zK
    have hy3 : (y₃ : K) = (a : K) * (y₂ : K) + (b : K) * (y₁ : K) + (m : K) * (y₁ : K) * (y₂ : K) :=
      by simp [y₃, zsmul_eq_mul]
    rw [hx', hy', show zK = (p : K) * ((a * b : ℤ) : K) + (f : K) * (y₃ : K) from rfl, hy3]
    conv_lhs => rw [show (f : K) = (p : K) * (m : K) by rw [hfm]; push_cast; ring]
    conv_rhs => rw [show (f : K) = (p : K) * (m : K) by rw [hfm]; push_cast; ring]
    push_cast; ring
  exact hxy_eq ▸ Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _)
    ((mem_singularPrime_iff hK).mpr ⟨a * b, y₃, rfl⟩)

/-- In a quadratic number field `K`, for prime `p ∣ f`, `𝔭_{f, p} ^ 2 ≠ p O_f`. -/
theorem singularPrime_sq_ne_span (hK : Module.finrank ℚ K = 2) {f p : ℕ} [NeZero f]
    [hp_prime : Fact p.Prime] (hp : p ∣ f) :
    singularPrime K f p ^ 2 ≠ Ideal.span {(p : (intAddMulOrder K f).toSubalgebra)} := fun heq ↦ by
  have hp_mem : (p : (intAddMulOrder K f).toSubalgebra) ∈
      Ideal.span {(p : (intAddMulOrder K f).toSubalgebra)} * singularPrime K f p := by
    rw [← singularPrime_sq_eq hK hp, heq]; exact Ideal.mem_span_singleton_self _
  obtain ⟨z, hz, hpz⟩ := Ideal.mem_span_singleton_mul.mp hp_mem
  have hz1 : z = 1 := Subtype.ext <| mul_left_cancel₀
    (Nat.cast_ne_zero.mpr hp_prime.out.ne_zero) (by simpa using congrArg Subtype.val hpz)
  exact (isMaximal_singularPrime hK hp).ne_top ((Ideal.eq_top_iff_one _).mpr (hz1 ▸ hz))

/-- **Exact multiplier ring of a singular prime**: `(O_f : 𝔭_{f,p}) = O_{f/p}` for prime `p ∣ f`. -/
theorem multiplierRing_singularPrime (hK : Module.finrank ℚ K = 2) {f p : ℕ} [NeZero f]
    [hp_prime : Fact p.Prime] (hp : p ∣ f) :
    have _ : NeZero (f / p) := neZero_div_of_dvd hp
    (intAddMulOrder K f).multiplierRing
        (singularPrime K f p : FractionalIdeal (intAddMulOrder K f).toSubalgebra⁰ K) =
      (intAddMulOrder K (f / p)).toSubalgebra.toSubring := by
  let _ : NeZero (f / p) := neZero_div_of_dvd hp
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.out.ne_zero
  ext x
  rw [(intAddMulOrder K f).mem_multiplierRing_iff, Subalgebra.mem_toSubring]
  refine ⟨fun hx ↦ ?_, fun hx y hy ↦ ?_⟩
  · obtain ⟨w, hw, hxp⟩ := (mem_coeIdeal_singularPrime_iff hK hp).mp
      (hx (p : K) ((mem_coeIdeal_singularPrime_iff hK hp).mpr ⟨1, one_mem _, by simp⟩))
    have hxw : x = w := mul_left_cancel₀ hp0 (by rw [mul_comm (p : K) x, hxp])
    exact hxw ▸ hw
  · obtain ⟨w, hw, rfl⟩ := (mem_coeIdeal_singularPrime_iff hK hp).mp hy
    exact (mem_coeIdeal_singularPrime_iff hK hp).mpr ⟨x * w, mul_mem hx hw, by ring⟩

/-- For prime `p ∣ f` in a quadratic number field `K`, `O_f < O_{f/p}`. -/
theorem intAddMulOrder_lt_div_of_dvd (hK : Module.finrank ℚ K = 2) {f p : ℕ} [NeZero f]
    [hp_prime : Fact p.Prime] (hp : p ∣ f) :
    have _ : NeZero (f / p) := neZero_div_of_dvd hp
    (intAddMulOrder K f).toSubalgebra < (intAddMulOrder K (f / p)).toSubalgebra := by
  let _ : NeZero (f / p) := neZero_div_of_dvd hp
  have h1lt : 1 < Module.finrank ℚ K := by omega
  refine lt_of_le_of_ne ((intAddMulOrder_le_intAddMulOrder_iff h1lt).mpr (Nat.div_dvd_of_dvd hp))
    fun heq ↦ ?_
  have hfeq : f = f / p := (intAddMulOrder_inj h1lt).mp (NumberFieldOrder.ext heq)
  have hlt : f / p < f := Nat.div_lt_self (Nat.pos_of_neZero f) hp_prime.out.one_lt
  omega

/-- For prime `p ∣ f` in a quadratic number field `K`, `singularPrime K f p` is not proper. -/
theorem not_isProperFractionalIdeal_singularPrime (hK : Module.finrank ℚ K = 2)
    {f p : ℕ} [NeZero f] [Fact p.Prime] (hp : p ∣ f) :
    ¬ (intAddMulOrder K f).IsProperFractionalIdeal
        (singularPrime K f p : FractionalIdeal (intAddMulOrder K f).toSubalgebra⁰ K) := by
  let _ : NeZero (f / p) := neZero_div_of_dvd hp
  rw [(intAddMulOrder K f).isProperFractionalIdeal_def, multiplierRing_singularPrime hK hp]
  exact fun heq ↦ (intAddMulOrder_lt_div_of_dvd hK hp).ne
    (Subalgebra.ext fun z ↦ (SetLike.ext_iff.mp heq z).symm)

/-- For prime `p ∣ f` in a quadratic number field `K`, `singularPrime K f p` is not invertible. -/
theorem not_isUnit_coeIdeal_singularPrime (hK : Module.finrank ℚ K = 2)
    {f p : ℕ} [NeZero f] [Fact p.Prime] (hp : p ∣ f) :
    ¬ IsUnit (singularPrime K f p : FractionalIdeal (intAddMulOrder K f).toSubalgebra⁰ K) :=
  fun hu ↦ not_isProperFractionalIdeal_singularPrime hK hp
    ((intAddMulOrder K f).isProperFractionalIdeal_of_isUnit hu)

private theorem prime_ideal_ne_bot_of_natCast_mem {R : Type*} [CommRing R] [CharZero R]
    {p : ℕ} [hp : Fact p.Prime] {P : Ideal R} (hpP : (p : R) ∈ P) : P ≠ ⊥ := fun h0 ↦
  hp.out.ne_zero (Nat.cast_eq_zero.mp (Ideal.mem_bot.mp (h0 ▸ hpP)))

/-- For a prime ideal `P` of `O_f` containing a rational prime `p`, `P` is regular iff `¬ p ∣ f`. -/
theorem isRegularPrime_iff_not_dvd_of_natCast_mem (hK : Module.finrank ℚ K = 2)
    {f p : ℕ} [NeZero f] [hp_prime : Fact p.Prime]
    {P : Ideal (intAddMulOrder K f).toSubalgebra} [P.IsPrime]
    (hpP : (p : (intAddMulOrder K f).toSubalgebra) ∈ P) :
    (intAddMulOrder K f).IsRegularPrime P ↔ ¬ p ∣ f := by
  have hP0 : P ≠ ⊥ := prime_ideal_ne_bot_of_natCast_mem hpP
  refine ⟨fun hreg hpf ↦ ?_, fun hnpf ↦ ?_⟩
  · have heq := (isPrime_and_natCast_mem_iff_eq_singularPrime hK hpf).mp ⟨inferInstance, hpP⟩
    exact (intAddMulOrder K f).not_isRegularPrime_and_isSingularPrime _
      ⟨heq ▸ hreg, isSingularPrime_singularPrime hK hpf⟩
  · refine ((intAddMulOrder K f).isRegularPrime_or_isSingularPrime hP0).resolve_right fun hsing ↦ ?_
    have hf_mem : (f : (intAddMulOrder K f).toSubalgebra) ∈ P := by
      have hidx : (intAddMulOrder K f).index = f := by rw [index_intAddMulOrder, hK, pow_one]
      simpa [hidx] using (((intAddMulOrder K f).isSingularPrime_iff).mp hsing).2.2
        (intAddMulOrder K f).natCast_index_mem_conductorContraction
    obtain ⟨q, ⟨hq_prime, hq_comap⟩, -⟩ := (intAddMulOrder K f).existsUnique_prime_int_mem hP0
    have hp_comap : (p : ℤ) ∈ Ideal.span {(q : ℤ)} := by
      rw [← hq_comap]; simpa [Ideal.mem_comap] using hpP
    obtain rfl : q = p := (Nat.prime_dvd_prime_iff_eq hq_prime hp_prime.out).mp
      (Int.natCast_dvd_natCast.mp (Ideal.mem_span_singleton.mp hp_comap))
    have hf_comap : (f : ℤ) ∈ Ideal.span {(q : ℤ)} := by
      rw [← hq_comap]; simpa [Ideal.mem_comap] using hf_mem
    exact hnpf (Int.natCast_dvd_natCast.mp (Ideal.mem_span_singleton.mp hf_comap))

/-- **Invertibility coincides with regularity for nonzero prime ideals of `O_f`**. -/
theorem isUnit_coeIdeal_iff_isRegularPrime (hK : Module.finrank ℚ K = 2)
    {f : ℕ} [NeZero f] {P : Ideal (intAddMulOrder K f).toSubalgebra} (hP0 : P ≠ ⊥) [P.IsPrime] :
    IsUnit (P : FractionalIdeal (intAddMulOrder K f).toSubalgebra⁰ K) ↔
      (intAddMulOrder K f).IsRegularPrime P := by
  refine ⟨fun hu ↦ ((intAddMulOrder K f).isRegularPrime_or_isSingularPrime hP0).resolve_right
    fun hsing ↦ ?_, fun hreg ↦
      (intAddMulOrder K f).isUnit_coeIdeal_of_sup_conductorContraction_eq_top hP0
        (((intAddMulOrder K f).isRegularPrime_iff).mp hreg).2.2⟩
  obtain ⟨p, ⟨hp_prime, hp_comap⟩, -⟩ := (intAddMulOrder K f).existsUnique_prime_int_mem hP0
  let _ : Fact p.Prime := ⟨hp_prime⟩
  have hpP : (p : (intAddMulOrder K f).toSubalgebra) ∈ P := by
    have hmem : (p : ℤ) ∈ P.comap (algebraMap ℤ (intAddMulOrder K f).toSubalgebra) := by
      rw [hp_comap]; exact Ideal.mem_span_singleton_self _
    simpa [Ideal.mem_comap] using hmem
  have hpf : p ∣ f := Classical.byContradiction fun hnpf ↦
    (intAddMulOrder K f).not_isRegularPrime_and_isSingularPrime P
      ⟨(isRegularPrime_iff_not_dvd_of_natCast_mem hK hpP).mpr hnpf, hsing⟩
  exact not_isUnit_coeIdeal_singularPrime hK hpf
    (((isPrime_and_natCast_mem_iff_eq_singularPrime hK hpf).mp ⟨inferInstance, hpP⟩) ▸ hu)

/-- **Invertibility criterion for prime ideals above `p` in `O_f`**. -/
theorem isUnit_coeIdeal_iff_not_dvd_of_natCast_mem (hK : Module.finrank ℚ K = 2)
    {f p : ℕ} [NeZero f] [Fact p.Prime]
    {P : Ideal (intAddMulOrder K f).toSubalgebra} [P.IsPrime]
    (hpP : (p : (intAddMulOrder K f).toSubalgebra) ∈ P) :
    IsUnit (P : FractionalIdeal (intAddMulOrder K f).toSubalgebra⁰ K) ↔ ¬ p ∣ f :=
  (isUnit_coeIdeal_iff_isRegularPrime hK (prime_ideal_ne_bot_of_natCast_mem hpP)).trans
    (isRegularPrime_iff_not_dvd_of_natCast_mem hK hpP)

/-- For any order `O` in a quadratic field `K`, a prime `P` containing `p` is invertible iff
`¬ p ∣ O.index`. -/
theorem isUnit_coeIdeal_iff_not_dvd_index_of_natCast_mem (hK : Module.finrank ℚ K = 2)
    (O : NumberFieldOrder K) {p : ℕ} [Fact p.Prime]
    {P : Ideal O.toSubalgebra} [P.IsPrime] (hpP : (p : O.toSubalgebra) ∈ P) :
    IsUnit (P : FractionalIdeal O.toSubalgebra⁰ K) ↔ ¬ p ∣ O.index := by
  set e : O.toSubalgebra ≃+* (intAddMulOrder K O.index).toSubalgebra :=
    (Subalgebra.equivOfEq _ _
      (congrArg NumberFieldOrder.toSubalgebra (eq_intAddMulOrder_index hK O))).toRingEquiv
  set Q : Ideal (intAddMulOrder K O.index).toSubalgebra := Ideal.map (e : _ →+* _) P
  let _ : Q.IsPrime := Ideal.map_isPrime_of_equiv e
  have hpQ : (p : (intAddMulOrder K O.index).toSubalgebra) ∈ Q :=
    (Ideal.mem_map_iff_of_surjective _ e.surjective).mpr ⟨p, hpP, map_natCast e p⟩
  have hfe : FractionalIdeal.ringEquivOfRingEquiv K K e (P : FractionalIdeal O.toSubalgebra⁰ K) =
      (Q : FractionalIdeal (intAddMulOrder K O.index).toSubalgebra⁰ K) :=
    FractionalIdeal.ringEquivOfRingEquiv_coeIdeal K K e P
  refine ⟨fun h ↦ (isUnit_coeIdeal_iff_not_dvd_of_natCast_mem hK hpQ).mp
      (hfe ▸ h.map (FractionalIdeal.ringEquivOfRingEquiv K K e)), fun hnp ↦ ?_⟩
  have hm := ((isUnit_coeIdeal_iff_not_dvd_of_natCast_mem hK hpQ).mpr hnp).map
    (FractionalIdeal.ringEquivOfRingEquiv K K e).symm
  rwa [← hfe, RingEquiv.symm_apply_apply] at hm

/-- For any order `O` in a quadratic field `K`, a nonzero prime ideal `P` is invertible iff
`O.IsRegularPrime P`. -/
theorem isUnit_coeIdeal_iff_isRegularPrime_of_finrank_eq_two (hK : Module.finrank ℚ K = 2)
    (O : NumberFieldOrder K) {P : Ideal O.toSubalgebra} (hP0 : P ≠ ⊥) [P.IsPrime] :
    IsUnit (P : FractionalIdeal O.toSubalgebra⁰ K) ↔ O.IsRegularPrime P := by
  refine ⟨fun hu ↦ (O.isRegularPrime_or_isSingularPrime hP0).resolve_right fun hsing ↦ ?_,
    fun hreg ↦ O.isUnit_coeIdeal_of_sup_conductorContraction_eq_top hP0
      (O.isRegularPrime_iff.mp hreg).2.2⟩
  obtain ⟨p, ⟨hp_prime, hp_comap⟩, -⟩ := O.existsUnique_prime_int_mem hP0
  let _ : Fact p.Prime := ⟨hp_prime⟩
  have hpP : (p : O.toSubalgebra) ∈ P := by
    have hmem : (p : ℤ) ∈ P.comap (algebraMap ℤ O.toSubalgebra) := by
      rw [hp_comap]; exact Ideal.mem_span_singleton_self _
    simpa [Ideal.mem_comap] using hmem
  have hnpf := (O.isUnit_coeIdeal_iff_not_dvd_index_of_natCast_mem hK hpP).mp hu
  have hf_comap : (O.index : ℤ) ∈ Ideal.span {(p : ℤ)} := by
    rw [← hp_comap]
    simpa [Ideal.mem_comap] using (O.isSingularPrime_iff.mp hsing).2.2
      O.natCast_index_mem_conductorContraction
  exact hnpf (Int.natCast_dvd_natCast.mp (Ideal.mem_span_singleton.mp hf_comap))

end SingularPrimeStructure

end NumberFieldOrder

end TauCeti.GlobalNumberFields
