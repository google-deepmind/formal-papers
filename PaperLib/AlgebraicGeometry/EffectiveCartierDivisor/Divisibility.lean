module

public import PaperLib.AlgebraicGeometry.IdealSheaf.SubschemeLattice
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.FinitePresentation
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Monoid
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Subtraction
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct

import TauCeti.Algebra.Regular.SMul

/-!
# Cancellative Monoid Structure, Colon Ideal Sheaves, and Divisibility of Effective Cartier Divisors

On an arbitrary scheme `X` (with no Noetherian, reducedness, or integrality hypotheses), effective
Cartier divisors are closed subschemes cut out by ideal sheaves `I : X.IdealSheafData` locally
generated on affine opens by regular elements (`Scheme.IdealSheafData.IsEffectiveCartier`). Under
multiplication of ideal sheaves, effective Cartier divisors form a submonoid
`Scheme.IdealSheafData.effectiveCartierSubmonoid X` whose identity is the unit ideal sheaf `⊤` (the
empty closed subscheme). Because local regular equations cancel on affine opens, both
`effectiveCartierSubmonoid X` and each value of the relative divisor functor
`(TauCeti.AlgebraicGeometry.relativeEffectiveCartierSubfunctor f).toFunctor.obj T` are cancellative
commutative monoids, with trivial unit group (`IsUnit D ↔ D = 1`) and antisymmetric divisibility.

Using the upstream quasi-coherent colon ideal sheaf `J.colon I`
(`TauCeti.AlgebraicGeometry.IdealSheaf.Colon`) and effective Cartier subtraction
(`TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Subtraction`), we establish the equivalence
(`List.TFAE` and pairwise `↔` bridges) between ideal containment `J ≤ I`, schematic containment
`J.comap I.subschemeι = ⊥` (equivalently factoring `I.subschemeι` through `J.subschemeι`), exact
colon factorization `I * J.colon I = J`, existence `∃ K, I * K = J`, and unique existence
`∃! K, I * K = J` for an effective Cartier divisor `I` and an arbitrary ideal sheaf `J`. We also
identify divisibility `D₁ ∣ D₂` in `effectiveCartierSubmonoid X` with `D₂ ≤ D₁`, prove that
disjointly supported ideal sheaves satisfy `J ≤ I₁ * I₂ ↔ J ≤ I₁ ∧ J ≤ I₂`, and provide arithmetic
witnesses on `Spec ℤ`.

## Main declarations

* `AlgebraicGeometry.Scheme.IdealSheafData.effectiveCartierSubmonoid`: the submonoid of effective
  Cartier divisors inside `X.IdealSheafData`, equipped with `CancelCommMonoid`, trivial-units
  characterization `isUnit_effectiveCartierSubmonoid_iff`, and
  `dvd_antisymm_effectiveCartierSubmonoid`.
* `TauCeti.AlgebraicGeometry.instCancelCommMonoidRelativeEffectiveCartierObj`: cancellative
  commutative monoid instance on `(relativeEffectiveCartierSubfunctor f).toFunctor.obj T`.
* `AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.divisibility_tfae`: five-way `TFAE`
  characterizing `J ≤ I` via pullback vanishing, colon factorization `I * J.colon I = J`, and
  unique divisibility.
* `AlgebraicGeometry.Scheme.IdealSheafData.dvd_iff_le` and
  `AlgebraicGeometry.Scheme.IdealSheafData.le_mul_iff_of_disjoint_support`: order-divisibility
  duality and intersection formulas for disjoint supports.
* `AlgebraicGeometry.Scheme.IdealSheafData.specIntPrincipalIdealSheaf` and
  `AlgebraicGeometry.Scheme.IdealSheafData.instNontrivialEffectiveCartierSubmonoidSpecInt`:
  nontrivial arithmetic witnesses `(2)`, `(3)`, `(6)`, and `⊥` on `Spec ℤ`.
-/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-! ### Cancellative monoid of effective Cartier divisors -/

section Submonoid

variable {X : Scheme.{u}}

/-- The multiplicative submonoid of `X.IdealSheafData` consisting of ideal sheaves of effective
Cartier divisors on `X`. Its identity `1` is the unit ideal sheaf `⊤` (cutting out the empty closed
subscheme), and multiplication of ideal sheaves represents addition of effective Cartier
divisors. -/
def effectiveCartierSubmonoid (X : Scheme.{u}) : Submonoid X.IdealSheafData where
  carrier := {I | I.IsEffectiveCartier}
  one_mem' := by
    rw [one_eq_top]
    exact isEffectiveCartier_top X
  mul_mem' hI hJ := TauCeti.isEffectiveCartier_mul hI hJ

/-- The carrier set of `effectiveCartierSubmonoid X` is `{I | I.IsEffectiveCartier}`. -/
theorem effectiveCartierSubmonoid_def (X : Scheme.{u}) :
    (effectiveCartierSubmonoid X : Set X.IdealSheafData) = {I | I.IsEffectiveCartier} :=
  (rfl)

/-- An ideal sheaf lies in `effectiveCartierSubmonoid X` if and only if it cuts out an effective
Cartier divisor. -/
@[simp, grind =]
theorem mem_effectiveCartierSubmonoid_iff {I : X.IdealSheafData} :
    I ∈ effectiveCartierSubmonoid X ↔ I.IsEffectiveCartier :=
  Iff.rfl

/-- The identity element of `effectiveCartierSubmonoid X` coerces to the unit ideal sheaf `⊤`. -/
@[simp]
theorem coe_one_effectiveCartierSubmonoid (X : Scheme.{u}) :
    ((1 : effectiveCartierSubmonoid X) : X.IdealSheafData) = ⊤ :=
  (rfl)

/-- Coercion from `effectiveCartierSubmonoid X` to `X.IdealSheafData` preserves multiplication. -/
@[simp]
theorem coe_mul_effectiveCartierSubmonoid (D₁ D₂ : effectiveCartierSubmonoid X) :
    ((D₁ * D₂ : effectiveCartierSubmonoid X) : X.IdealSheafData) =
      (D₁ : X.IdealSheafData) * D₂ :=
  (rfl)

/-- Coercion from `effectiveCartierSubmonoid X` to `X.IdealSheafData` preserves natural-number
powers. -/
@[simp]
theorem coe_pow_effectiveCartierSubmonoid (D : effectiveCartierSubmonoid X) (n : ℕ) :
    ((D ^ n : effectiveCartierSubmonoid X) : X.IdealSheafData) =
      (D : X.IdealSheafData) ^ n :=
  (rfl)

/-- Effective Cartier divisors on an arbitrary scheme `X` form a cancellative commutative monoid
under multiplication of ideal sheaves. -/
instance instCancelCommMonoidEffectiveCartierSubmonoid (X : Scheme.{u}) :
    CancelCommMonoid (effectiveCartierSubmonoid X) where
  mul_left_cancel D _ _ h := Subtype.ext <|
    (mem_effectiveCartierSubmonoid_iff.mp D.property).mul_left_cancel (congrArg Subtype.val h)

/-- A product of ideal sheaves on a scheme equals the unit ideal sheaf `⊤` if and only if both
factors equal `⊤`. -/
@[simp]
theorem mul_eq_top_iff {I J : X.IdealSheafData} : I * J = ⊤ ↔ I = ⊤ ∧ J = ⊤ :=
  ⟨fun h ↦ ⟨top_le_iff.mp (h ▸ fun _ ↦ Ideal.mul_le_left),
    top_le_iff.mp (h ▸ fun _ ↦ Ideal.mul_le_right)⟩,
    fun ⟨hI, hJ⟩ ↦ by rw [hI, hJ, top_mul]⟩

/-- An effective Cartier divisor is a unit in `effectiveCartierSubmonoid X` if and only if it is the
empty divisor `1` (`= ⊤`), expressing the empty-sum law `D₁ + D₂ = 0 ↔ D₁ = 0 ∧ D₂ = 0`. -/
@[simp]
theorem isUnit_effectiveCartierSubmonoid_iff (D : effectiveCartierSubmonoid X) :
    IsUnit D ↔ D = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isUnit_one⟩
  obtain ⟨E, hDE⟩ := h.exists_right_inv
  exact Subtype.ext (mul_eq_top_iff.mp (congrArg Subtype.val hDE)).1

/-- Divisibility in `effectiveCartierSubmonoid X` is antisymmetric on every scheme `X`. -/
theorem dvd_antisymm_effectiveCartierSubmonoid {D₁ D₂ : effectiveCartierSubmonoid X}
    (h₁ : D₁ ∣ D₂) (h₂ : D₂ ∣ D₁) : D₁ = D₂ := by
  obtain ⟨C₁, rfl⟩ := h₁
  obtain ⟨C₂, hC⟩ := h₂
  have hunit : C₁ * C₂ = 1 := mul_left_cancel (a := D₁) (by rw [← mul_assoc, ← hC, mul_one])
  have hC₁ : C₁ = 1 := Subtype.ext (mul_eq_top_iff.mp (congrArg Subtype.val hunit)).1
  rw [hC₁, mul_one]

end Submonoid

/-! ### Schematic containment, disjoint-support products, and the colon ideal sheaf -/

section ColonAndDivisibility

variable {X : Scheme.{u}}

/-- The inverse image of an ideal sheaf `J` along the closed immersion `I.subschemeι` vanishes if
and only if `J ≤ I` (that is, the closed subscheme `V(I)` is scheme-theoretically contained in
`V(J)`). -/
@[simp]
theorem comap_subschemeι_eq_bot_iff {I J : X.IdealSheafData} :
    J.comap I.subschemeι = ⊥ ↔ J ≤ I := by
  rw [← le_bot_iff, ← le_map_iff_comap_le, map_bot, I.ker_subschemeι]

/-- The closed immersion `I.subschemeι` factors through `J.subschemeι` if and only if `J ≤ I`. -/
theorem exists_comp_subschemeι_eq_iff {I J : X.IdealSheafData} :
    (∃ φ : I.subscheme ⟶ J.subscheme, φ ≫ J.subschemeι = I.subschemeι) ↔ J ≤ I :=
  ⟨fun ⟨φ, hφ⟩ ↦ by
    rw [← J.ker_subschemeι, ← I.ker_subschemeι, ← hφ]
    exact φ.le_ker_comp J.subschemeι,
    fun h ↦ ⟨inclusion h, inclusion_subschemeι h⟩⟩

/-- There exists a unique morphism `φ : I.subscheme ⟶ J.subscheme` factoring `I.subschemeι` through
`J.subschemeι` if and only if `J ≤ I`. -/
theorem existsUnique_comp_subschemeι_eq_iff {I J : X.IdealSheafData} :
    (∃! φ : I.subscheme ⟶ J.subscheme, φ ≫ J.subschemeι = I.subschemeι) ↔ J ≤ I :=
  ⟨fun h ↦ exists_comp_subschemeι_eq_iff.mp h.exists,
    fun h ↦ ⟨inclusion h, inclusion_subschemeι h,
      fun _ hφ ↦ (cancel_mono J.subschemeι).mp (hφ.trans (inclusion_subschemeι h).symm)⟩⟩

/-- Vanishing of the restricted ideal sheaf `J.comap I.subschemeι` is equivalent to factoring the
closed immersion `I.subschemeι` through `J.subschemeι`. -/
theorem comap_subschemeι_eq_bot_iff_exists_comp_eq {I J : X.IdealSheafData} :
    J.comap I.subschemeι = ⊥ ↔
      ∃ φ : I.subscheme ⟶ J.subscheme, φ ≫ J.subschemeι = I.subschemeι := by
  rw [comap_subschemeι_eq_bot_iff, exists_comp_subschemeι_eq_iff]

/-- When two ideal sheaves `I₁` and `I₂` have disjoint supports, an ideal sheaf `J` is contained in
their product `I₁ * I₂` if and only if `J ≤ I₁` and `J ≤ I₂`. -/
theorem le_mul_iff_of_disjoint_support {I₁ I₂ J : X.IdealSheafData}
    (h : Disjoint (I₁.support : Set X) (I₂.support : Set X)) :
    J ≤ I₁ * I₂ ↔ J ≤ I₁ ∧ J ≤ I₂ := by
  have hsupp : Disjoint I₁.support I₂.support := by
    rw [disjoint_iff, ← SetLike.coe_injective.eq_iff]
    exact h.eq_bot
  rw [mul_eq_inf_of_disjoint_support hsupp, le_inf_iff]

namespace IsEffectiveCartier

/-- For an effective Cartier divisor `hI : I.IsEffectiveCartier` and an arbitrary ideal sheaf `J`,
forming the colon ideal `(J.ideal U).colon (I.ideal U)` commutes with localization to every affine
basic open `X.affineBasicOpen f`. -/
theorem map_colon_ideal_basicOpen {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)
    (J : X.IdealSheafData) (U : X.affineOpens) (f : Γ(X, U)) :
    ((J.ideal U).colon (I.ideal U)).map (X.presheaf.map (homOfLE <| X.basicOpen_le f).op).hom =
      (J.ideal (X.affineBasicOpen f)).colon (I.ideal (X.affineBasicOpen f)) := by
  rw [← IdealSheafData.ideal_colon J I hI.fg_ideal U,
    ← IdealSheafData.ideal_colon J I hI.fg_ideal (X.affineBasicOpen f)]
  exact (J.colon I).map_ideal_basicOpen U f

/-- Over an affine open `U` on which `I.ideal U = Ideal.span {a}`, a section `r : Γ(X, U)` lies in
`(J.colon I).ideal U` if and only if `r * a ∈ J.ideal U`. -/
theorem mem_ideal_colon_of_eq_span_singleton {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)
    (J : X.IdealSheafData) {U : X.affineOpens} {a : Γ(X, U)}
    (hUa : I.ideal U = Ideal.span {a}) {r : Γ(X, U)} :
    r ∈ (J.colon I).ideal U ↔ r * a ∈ J.ideal U := by
  rw [IdealSheafData.ideal_colon J I hI.fg_ideal, hUa, Ideal.mem_colon_span_singleton]

/-- Exact colon factorization `I * J.colon I = J` holds if and only if `J ≤ I`. -/
theorem mul_colon_eq_self_iff_le {I J : X.IdealSheafData} (hI : I.IsEffectiveCartier) :
    I * J.colon I = J ↔ J ≤ I :=
  ⟨fun h ↦ h ▸ fun _ ↦ Ideal.mul_le_left,
    fun h ↦ (mul_comm _ _).trans (J.eq_colon_mul I hI.locallyPrincipal h).symm⟩

/-- Any cofactor `K` satisfying `I * K = J` is uniquely given by the colon ideal sheaf
`J.colon I`. -/
theorem eq_colon_of_mul_eq {I J K : X.IdealSheafData} (hI : I.IsEffectiveCartier) (h : I * K = J) :
    K = J.colon I := by
  rw [← h, hI.mul_colon_cancel_left]

/-- An arbitrary ideal sheaf `J` is a multiple `I * K` of an effective Cartier divisor `I` if and
only if `J ≤ I`. -/
theorem exists_mul_eq_iff_le {I J : X.IdealSheafData} (hI : I.IsEffectiveCartier) :
    (∃ K : X.IdealSheafData, I * K = J) ↔ J ≤ I :=
  ⟨fun ⟨_, hK⟩ ↦ hK ▸ fun _ ↦ Ideal.mul_le_left,
    fun h ↦ ⟨J.colon I, (mul_comm _ _).trans (J.eq_colon_mul I hI.locallyPrincipal h).symm⟩⟩

/-- An arbitrary ideal sheaf `J` admits a unique factorization `I * K = J` by an effective Cartier
divisor `I` if and only if `J ≤ I`. -/
theorem existsUnique_mul_eq_iff_le {I J : X.IdealSheafData} (hI : I.IsEffectiveCartier) :
    (∃! K : X.IdealSheafData, I * K = J) ↔ J ≤ I :=
  ⟨fun h ↦ hI.exists_mul_eq_iff_le.mp h.exists,
    fun h ↦ ⟨J.colon I, (mul_comm _ _).trans (J.eq_colon_mul I hI.locallyPrincipal h).symm,
      fun _ hK ↦ hI.eq_colon_of_mul_eq hK⟩⟩

/-- **Divisibility and schematic containment for effective Cartier divisors.** For an effective
Cartier divisor `hI : I.IsEffectiveCartier` and an arbitrary ideal sheaf `J` on `X`, the following
are equivalent:
1. `J ≤ I` (ideal containment);
2. `J.comap I.subschemeι = ⊥` (schematic containment `V(I) ⊆ V(J)`);
3. `I * J.colon I = J` (exact colon factorization);
4. `∃ K : X.IdealSheafData, I * K = J` (ideal-sheaf divisibility);
5. `∃! K : X.IdealSheafData, I * K = J` (unique ideal-sheaf divisibility). -/
theorem divisibility_tfae {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)
    (J : X.IdealSheafData) :
    List.TFAE
      [J ≤ I,
       J.comap I.subschemeι = ⊥,
       I * J.colon I = J,
       ∃ K : X.IdealSheafData, I * K = J,
       ∃! K : X.IdealSheafData, I * K = J] := by
  tfae_have 1 ↔ 2 := comap_subschemeι_eq_bot_iff.symm
  tfae_have 1 ↔ 3 := hI.mul_colon_eq_self_iff_le.symm
  tfae_have 1 ↔ 4 := hI.exists_mul_eq_iff_le.symm
  tfae_have 1 ↔ 5 := hI.existsUnique_mul_eq_iff_le.symm
  tfae_finish

end IsEffectiveCartier

/-- In `effectiveCartierSubmonoid X`, `D₁` divides `D₂` if and only if
`(D₂ : X.IdealSheafData) ≤ D₁`
(that is, the closed subscheme of `D₁` is scheme-theoretically contained in that of `D₂`). -/
theorem dvd_iff_le {D₁ D₂ : effectiveCartierSubmonoid X} :
    D₁ ∣ D₂ ↔ (D₂ : X.IdealSheafData) ≤ (D₁ : X.IdealSheafData) :=
  ⟨fun ⟨_, hC⟩ ↦ by
    rw [hC, coe_mul_effectiveCartierSubmonoid]
    exact fun _ ↦ Ideal.mul_le_left,
    fun h ↦
      have hD₁ := mem_effectiveCartierSubmonoid_iff.mp D₁.property
      have hD₂ := mem_effectiveCartierSubmonoid_iff.mp D₂.property
      ⟨⟨D₂.val.colon D₁.val, hD₂.colon hD₁.locallyPrincipal h⟩,
        Subtype.ext <| (D₂.val.eq_colon_mul D₁.val hD₁.locallyPrincipal h).trans
          (mul_comm _ _)⟩⟩

/-- When two effective Cartier divisors `D₁` and `D₂` have disjoint supports, their sum `D₁ * D₂`
divides `E` in `effectiveCartierSubmonoid X` if and only if both `D₁ ∣ E` and `D₂ ∣ E`. -/
theorem mul_dvd_iff_of_disjoint_support {D₁ D₂ E : effectiveCartierSubmonoid X}
    (h : Disjoint ((D₁ : X.IdealSheafData).support : Set X)
      ((D₂ : X.IdealSheafData).support : Set X)) :
    D₁ * D₂ ∣ E ↔ D₁ ∣ E ∧ D₂ ∣ E := by
  rw [dvd_iff_le, dvd_iff_le, dvd_iff_le, coe_mul_effectiveCartierSubmonoid,
    le_mul_iff_of_disjoint_support h]

end ColonAndDivisibility

/-! ### Non-vacuity and arithmetic witnesses on `Spec ℤ` -/

section SpecIntWitnesses

/-- The zero ideal sheaf `⊥` on a scheme `X` cuts out an effective Cartier divisor if and only if
`X` is empty. -/
theorem isEffectiveCartier_bot_iff (X : Scheme.{u}) :
    (⊥ : X.IdealSheafData).IsEffectiveCartier ↔ IsEmpty X := by
  rw [isEffectiveCartier_iff]
  refine ⟨fun h ↦ ⟨fun x ↦ ?_⟩, fun h x ↦ h.elim x⟩
  obtain ⟨U, hxU, a, ha, hUa⟩ := h x
  have ha0 : a = 0 := Ideal.span_singleton_eq_bot.mp hUa.symm
  have h01 : (0 : Γ(X, U)) = 1 := ha <| by
    dsimp only [smul_eq_mul]
    rw [ha0, zero_mul, zero_mul]
  have hstalk : (0 : X.presheaf.stalk x) = 1 := by
    simpa only [map_zero, map_one] using congrArg (X.presheaf.germ U.val x hxU).hom h01
  exact zero_ne_one hstalk

/-- On any nonempty scheme `X`, the zero ideal sheaf `⊥` is not an effective Cartier divisor. -/
theorem not_isEffectiveCartier_bot (X : Scheme.{u}) [Nonempty X] :
    ¬ (⊥ : X.IdealSheafData).IsEffectiveCartier := by
  rw [isEffectiveCartier_bot_iff]
  exact not_isEmpty_of_nonempty X

/-- On `Spec ℤ`, the zero ideal sheaf `⊥` is not an effective Cartier divisor. -/
theorem not_isEffectiveCartier_bot_specInt :
    ¬ (⊥ : (Spec (.of ℤ)).IdealSheafData).IsEffectiveCartier :=
  not_isEffectiveCartier_bot (Spec (.of ℤ))

/-- The principal ideal sheaf `(n) · 𝒪_{Spec ℤ}` on `Spec ℤ` generated by `(n : ℤ)`. -/
noncomputable def specIntPrincipalIdealSheaf (n : ℤ) : (Spec (.of ℤ)).IdealSheafData :=
  ofIdealTop (Ideal.span {(n : Γ(Spec (.of ℤ), ⊤))})

/-- Unfolding equation for `specIntPrincipalIdealSheaf`. -/
theorem specIntPrincipalIdealSheaf_def (n : ℤ) :
    specIntPrincipalIdealSheaf n = ofIdealTop (Ideal.span {(n : Γ(Spec (.of ℤ), ⊤))}) :=
  (rfl)

/-- Every nonzero integer `n ≠ 0` cuts out a principal effective Cartier divisor on `Spec ℤ`. -/
theorem isEffectiveCartier_specIntPrincipalIdealSheaf {n : ℤ} (hn : n ≠ 0) :
    (specIntPrincipalIdealSheaf n).IsEffectiveCartier := by
  let e := (Scheme.ΓSpecIso (.of ℤ)).commRingCatIsoToRingEquiv
  have hreg : IsSMulRegular Γ(Spec (.of ℤ), ⊤) (n : Γ(Spec (.of ℤ), ⊤)) := by
    refine (TauCeti.isSMulRegular_map_iff e (n : Γ(Spec (.of ℤ), ⊤))).mp ?_
    rw [map_intCast]
    exact IsSMulRegular.of_ne_zero hn
  exact isEffectiveCartier_ofIdealTop_span_singleton _ fun U ↦
    (isAffineOpen_top (Spec (.of ℤ))).isSMulRegular_map le_top hreg

/-- Multiplication of principal ideal sheaves on `Spec ℤ` corresponds to integer multiplication. -/
theorem specIntPrincipalIdealSheaf_mul (m n : ℤ) :
    specIntPrincipalIdealSheaf m * specIntPrincipalIdealSheaf n =
      specIntPrincipalIdealSheaf (m * n) := by
  rw [specIntPrincipalIdealSheaf_def, specIntPrincipalIdealSheaf_def,
    specIntPrincipalIdealSheaf_def, ← ofIdealTop_mul, Ideal.span_singleton_mul_span_singleton,
    Int.cast_mul]

private lemma specIntPrincipalIdealSheaf_two_mul_three :
    specIntPrincipalIdealSheaf 2 * specIntPrincipalIdealSheaf 3 =
      specIntPrincipalIdealSheaf 6 := by
  rw [specIntPrincipalIdealSheaf_mul]
  norm_num

/-- On `Spec ℤ`, the principal ideal sheaf `(6)` is contained in `(2)` (witnessing `(2) ∣ (6)`). -/
theorem specIntPrincipalIdealSheaf_six_le_two :
    specIntPrincipalIdealSheaf 6 ≤ specIntPrincipalIdealSheaf 2 := by
  rw [← specIntPrincipalIdealSheaf_two_mul_three]
  exact fun _ ↦ Ideal.mul_le_left

/-- On `Spec ℤ`, the colon of `(6)` by the effective Cartier divisor `(2)` equals `(3)`. -/
theorem colon_specIntPrincipalIdealSheaf_two_six :
    (specIntPrincipalIdealSheaf 6).colon (specIntPrincipalIdealSheaf 2) =
      specIntPrincipalIdealSheaf 3 := by
  have h2 : (specIntPrincipalIdealSheaf 2).IsEffectiveCartier :=
    isEffectiveCartier_specIntPrincipalIdealSheaf (by decide : (2 : ℤ) ≠ 0)
  rw [← specIntPrincipalIdealSheaf_two_mul_three, h2.mul_colon_cancel_left]

/-- On `Spec ℤ`, the principal ideal sheaf `(3)` is not contained in `(2)`. -/
theorem not_specIntPrincipalIdealSheaf_three_le_two :
    ¬ (specIntPrincipalIdealSheaf 3 ≤ specIntPrincipalIdealSheaf 2) := by
  intro h
  have htop : Ideal.span {(3 : Γ(Spec (.of ℤ), ⊤))} ≤ Ideal.span {(2 : Γ(Spec (.of ℤ), ⊤))} := by
    rw [specIntPrincipalIdealSheaf_def, specIntPrincipalIdealSheaf_def,
      ← equivOfIsAffine_symm_apply, ← equivOfIsAffine_symm_apply, map_le_map_iff] at h
    exact h
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (htop (Ideal.mem_span_singleton_self _))
  let f : Γ(Spec (.of ℤ), ⊤) →+* ℤ :=
    (Scheme.ΓSpecIso (.of ℤ)).commRingCatIsoToRingEquiv.toRingHom
  have hkZ : f 3 = f (2 * k) := congrArg f hk
  rw [map_mul, map_ofNat, map_ofNat] at hkZ
  omega

/-- On `Spec ℤ`, the principal effective Cartier divisors `(2)` and `(3)` have disjoint supports. -/
theorem disjoint_support_specIntPrincipalIdealSheaf_two_three :
    Disjoint ((specIntPrincipalIdealSheaf 2).support : Set (Spec (.of ℤ)))
      ((specIntPrincipalIdealSheaf 3).support : Set (Spec (.of ℤ))) := by
  have hsup : specIntPrincipalIdealSheaf 2 ⊔ specIntPrincipalIdealSheaf 3 = ⊤ := by
    ext U : 2
    have h1 : (1 : Γ(Spec (.of ℤ), ⊤)) ∈
        Ideal.span {(2 : Γ(Spec (.of ℤ), ⊤))} ⊔ Ideal.span {(3 : Γ(Spec (.of ℤ), ⊤))} := by
      have hbez : (-1 : Γ(Spec (.of ℤ), ⊤)) * 2 + 1 * 3 = 1 := by norm_num
      rw [← hbez]
      exact add_mem
        (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
        (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
    have htop : Ideal.span {(2 : Γ(Spec (.of ℤ), ⊤))} ⊔
        Ideal.span {(3 : Γ(Spec (.of ℤ), ⊤))} = ⊤ := (Ideal.eq_top_iff_one _).mpr h1
    simp only [specIntPrincipalIdealSheaf_def, ideal_sup, Pi.sup_apply, ofIdealTop_ideal,
      ← Ideal.map_sup, Int.cast_ofNat, htop, Ideal.map_top, ideal_top, Pi.top_apply]
  have hsupp : (specIntPrincipalIdealSheaf 2).support ⊓
      (specIntPrincipalIdealSheaf 3).support = ⊥ := by
    rw [← support_sup, hsup, support_top]
  exact Set.disjoint_iff_inter_eq_empty.mpr (congrArg SetLike.coe hsupp)

/-- On `Spec ℤ`, the intersection of `(2)` and `(3)` equals `(6)`. -/
theorem specIntPrincipalIdealSheaf_two_inf_three :
    specIntPrincipalIdealSheaf 2 ⊓ specIntPrincipalIdealSheaf 3 =
      specIntPrincipalIdealSheaf 6 := by
  have hsupp : Disjoint (specIntPrincipalIdealSheaf 2).support
      (specIntPrincipalIdealSheaf 3).support := by
    rw [disjoint_iff, ← SetLike.coe_injective.eq_iff]
    exact disjoint_support_specIntPrincipalIdealSheaf_two_three.eq_bot
  rw [← mul_eq_inf_of_disjoint_support hsupp,
    specIntPrincipalIdealSheaf_two_mul_three]

/-- The monoid of effective Cartier divisors on `Spec ℤ` is nontrivial, witnessed by the distinct
principal divisors `(3)` and `(2)`. -/
instance instNontrivialEffectiveCartierSubmonoidSpecInt :
    Nontrivial (effectiveCartierSubmonoid (Spec (.of ℤ))) :=
  ⟨⟨specIntPrincipalIdealSheaf 3, isEffectiveCartier_specIntPrincipalIdealSheaf (by decide)⟩,
   ⟨specIntPrincipalIdealSheaf 2, isEffectiveCartier_specIntPrincipalIdealSheaf (by decide)⟩,
   fun h ↦ not_specIntPrincipalIdealSheaf_three_le_two (congrArg Subtype.val h).le⟩

end SpecIntWitnesses

end AlgebraicGeometry.Scheme.IdealSheafData

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.IdealSheafData

/-- Relative effective Cartier divisors on each base change `T ×_S X` form a cancellative
commutative monoid under multiplication of ideal sheaves. -/
noncomputable instance instCancelCommMonoidRelativeEffectiveCartierObj
    {S X : Scheme.{u}} (f : X ⟶ S) (T : (Over S)ᵒᵖ) :
    CancelCommMonoid ((relativeEffectiveCartierSubfunctor f).toFunctor.obj T) where
  mul_left_cancel D _ _ h := Subtype.ext <|
    ((mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp
        D.property).isEffectiveCartier.mul_left_cancel
      (congrArg Subtype.val h)

end TauCeti.AlgebraicGeometry
