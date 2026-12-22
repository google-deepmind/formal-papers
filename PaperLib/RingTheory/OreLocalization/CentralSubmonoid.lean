module

public import PaperLib.RingTheory.Localization.CentralOre
public import PaperLib.RingTheory.OreLocalization.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Laurent

/-!
# Central Submonoid Ore Localization and Commuting Indeterminates

This module develops Ore localization at central multiplicative submonoids over associative monoids
and rings, characterizing the center of a central regular Ore localization, extending common
central denominator clearing (`OreLocalization.exists_polynomial_map_eq_C_mul` from
`PaperLib.RingTheory.Localization.CentralOre`) with scalar-action and zero-divisor equivalences,
establishing the canonical Ore localization isomorphism for Laurent polynomials over arbitrary
rings, and constructing variable-splitting, pushforward, finite-variable support, and
complement-killing retractions on commuting-indeterminate polynomial rings
`AddMonoidAlgebra R (σ →₀ ℕ)`.

## Main declarations

- `OreLocalization.IsCentralSubmonoid`, `OreLocalization.IsCentralSubmonoid.oreSet`,
  `OreLocalization.IsCentralSubmonoid.satisfiesLeftOre`,
  `OreLocalization.IsCentralSubmonoid.satisfiesRightOre`: central submonoid predicate bridging
  `S ≤ Submonoid.center R` to `OreLocalization.oreSetOfLeCenter`, with `[Nontrivial]` witnesses.
- `OreLocalization.numeratorRingHom_mem_center`, `OreLocalization.oreDiv_mem_center`,
  `OreLocalization.ne_zero_iff_of_numeratorRingHom_mul_eq`,
  `OreLocalization.oreDiv_ne_zero_iff_of_isRegularSubmonoid`,
  `OreLocalization.mem_center_of_numeratorRingHom_mul_eq`, `OreLocalization.oreDiv_mem_center_iff`:
  characterization $r /_{\mathrm{o}} s \in Z(S^{-1}R) \iff r \in Z(R)$ for central regular $S$.
- `OreLocalization.exists_polynomial_map_eq_smul`,
  `OreLocalization.polynomial_ne_zero_iff_of_C_mul_eq_map`,
  `OreLocalization.polynomial_ne_zero_iff_of_smul_eq_map`,
  `OreLocalization.polynomial_mul_eq_zero_iff_of_C_mul_eq_map`,
  `OreLocalization.polynomial_mul_eq_zero_iff_of_smul_eq_map`: scalar-action common denominator
  clearing and regular zero-divisor equivalences in $(S^{-1}R)[X]$.
- `Polynomial.isCentralSubmonoid_powers_X`, `Polynomial.oreSetPowersX`,
  `Polynomial.X_pow_mem_nonZeroDivisors`, `Polynomial.isRegularSubmonoid_powers_X`,
  `Polynomial.isLeftOreLocalization_toLaurent`, `LaurentPolynomial.oreLocalizationEquiv`: canonical
  ring isomorphism $(R[X])[\{X^n\}^{-1}] \simeq+* R[T, T^{-1}]$ over any ring $R$.
- `Finsupp.optionAddEquiv`, `AddMonoidAlgebra.finsuppIsEmptyRingEquiv`,
  `AddMonoidAlgebra.finsuppOptionEquivLeft`, `AddMonoidAlgebra.finsuppRenameRingHom`,
  `AddMonoidAlgebra.finsuppKillComplRingHom`, `AddMonoidAlgebra.finsuppVars`,
  `AddMonoidAlgebra.single_one_mem_center`, `MvPolynomial.toAddMonoidAlgebraRingEquiv`: commuting
  indeterminates over noncommutative semirings and rings and bridges to `MvPolynomial`.
-/

@[expose] public section

namespace OreLocalization

section CentralSubmonoidMonoid
variable {R : Type*} [Monoid R]

/-- A multiplicative submonoid $S \subseteq R$ of a monoid $R$ is **central** if $S \le Z(R)$. -/
def IsCentralSubmonoid (S : Submonoid R) : Prop := S ≤ Submonoid.center R

/-- Definitional unfolding of `OreLocalization.IsCentralSubmonoid`. -/
lemma isCentralSubmonoid_def (S : Submonoid R) :
    IsCentralSubmonoid S = (S ≤ Submonoid.center R) := rfl

/-- Characterization of `OreLocalization.IsCentralSubmonoid` via `Submonoid.center`. -/
@[simp, grind =]
lemma isCentralSubmonoid_iff {S : Submonoid R} :
    IsCentralSubmonoid S ↔ S ≤ Submonoid.center R := Iff.rfl

/-- Characterization of `OreLocalization.IsCentralSubmonoid` via `Set.center`. -/
lemma isCentralSubmonoid_iff_subset_center {S : Submonoid R} :
    IsCentralSubmonoid S ↔ (S : Set R) ⊆ Set.center R := by
  rw [isCentralSubmonoid_iff, ← SetLike.coe_subset_coe, Submonoid.coe_center]

/-- Elementwise commutation characterization of `OreLocalization.IsCentralSubmonoid`. -/
lemma isCentralSubmonoid_iff_mul_comm {S : Submonoid R} :
    IsCentralSubmonoid S ↔ ∀ s ∈ S, ∀ r : R, s * r = r * s := by
  rw [isCentralSubmonoid_iff_subset_center]
  exact ⟨fun h s hs r ↦ (Semigroup.mem_center_iff.mp (h hs) r).symm,
    fun h s hs ↦ Semigroup.mem_center_iff.mpr fun r ↦ (h s hs r).symm⟩

namespace IsCentralSubmonoid

/-- Inclusion of a central submonoid into `Submonoid.center R`. -/
lemma le_center {S : Submonoid R} (hS : IsCentralSubmonoid S) : S ≤ Submonoid.center R :=
  isCentralSubmonoid_iff.mp hS

/-- Every element of a central submonoid $S \subseteq R$ commutes with every element of $R$. -/
lemma mul_comm {S : Submonoid R} (hS : IsCentralSubmonoid S) {s : R} (hs : s ∈ S) (r : R) :
    s * r = r * s := isCentralSubmonoid_iff_mul_comm.mp hS s hs r

/-- Right-to-left Ore cancellation identity on a central submonoid. -/
theorem mul_left_eq_of_mul_right_eq {S : Submonoid R} (hS : IsCentralSubmonoid S) {r₁ r₂ s : R}
    (hs : s ∈ S) (h : r₁ * s = r₂ * s) : s * r₁ = s * r₂ := by
  rw [hS.mul_comm hs r₁, h, hS.mul_comm hs r₂]

/-- The powers `Submonoid.powers x` of any central element $x \in R$ form a central submonoid. -/
lemma powers {x : R} (hx : ∀ r : R, x * r = r * x) : IsCentralSubmonoid (Submonoid.powers x) :=
  isCentralSubmonoid_iff.mpr <| Submonoid.powers_le_center_of_mem_center <|
    Submonoid.mem_center_iff.mpr fun r ↦ (hx r).symm

/-- Every submonoid of a commutative monoid is central. -/
lemma of_commMonoid {M : Type*} [CommMonoid M] (S : Submonoid M) : IsCentralSubmonoid S :=
  isCentralSubmonoid_iff_mul_comm.mpr fun s _ r ↦ _root_.mul_comm s r

/-- Constructive left `OreLocalization.OreSet` structure on a central submonoid $S \subseteq R$,
bridged directly to `OreLocalization.oreSetOfLeCenter`. -/
@[instance_reducible]
def oreSet {S : Submonoid R} (hS : IsCentralSubmonoid S) : OreLocalization.OreSet S :=
  OreLocalization.oreSetOfLeCenter hS.le_center

/-- Definitional bridge from `IsCentralSubmonoid.oreSet` to `OreLocalization.oreSetOfLeCenter`. -/
lemma oreSet_def {S : Submonoid R} (hS : IsCentralSubmonoid S) :
    hS.oreSet = OreLocalization.oreSetOfLeCenter hS.le_center := rfl

/-- For `IsCentralSubmonoid.oreSet`, `OreLocalization.oreNum r s` equals `r`. -/
@[simp, grind =] lemma oreSet_oreNum {S : Submonoid R} (hS : IsCentralSubmonoid S) (r : R) (s : S) :
    @OreLocalization.oreNum R _ S hS.oreSet r s = r := rfl

/-- For `IsCentralSubmonoid.oreSet`, `OreLocalization.oreDenom r s` equals `s`. -/
@[simp, grind =]
lemma oreSet_oreDenom {S : Submonoid R} (hS : IsCentralSubmonoid S) (r : R) (s : S) :
    @OreLocalization.oreDenom R _ S hS.oreSet r s = s := rfl

end IsCentralSubmonoid
end CentralSubmonoidMonoid

section CentralSubmonoidRing
variable {R : Type*} [Ring R]

/-- Characterization of `OreLocalization.IsCentralSubmonoid` in a ring via `Subring.center`. -/
lemma isCentralSubmonoid_iff_subset_subringCenter {S : Submonoid R} :
    IsCentralSubmonoid S ↔ (S : Set R) ⊆ (Subring.center R : Set R) := by
  rw [Subring.coe_center, isCentralSubmonoid_iff_subset_center]

/-- Every element of a central submonoid of a ring $R$ belongs to `Subring.center R`. -/
lemma IsCentralSubmonoid.mem_subringCenter {S : Submonoid R} (hS : IsCentralSubmonoid S)
    {s : R} (hs : s ∈ S) : s ∈ Subring.center R :=
  isCentralSubmonoid_iff_subset_subringCenter.mp hS hs

/-- Every central multiplicative submonoid of a ring $R$ satisfies `SatisfiesLeftOre`. -/
theorem IsCentralSubmonoid.satisfiesLeftOre {S : Submonoid R} (hS : IsCentralSubmonoid S) :
    SatisfiesLeftOre S := satisfiesLeftOre_iff.mpr fun r s ↦ ⟨r, s, hS.mul_comm s.property r⟩

/-- Every central multiplicative submonoid of a ring $R$ satisfies `SatisfiesRightOre`. -/
theorem IsCentralSubmonoid.satisfiesRightOre {S : Submonoid R} (hS : IsCentralSubmonoid S) :
    SatisfiesRightOre S :=
        satisfiesRightOre_iff.mpr fun r s ↦ ⟨r, s, (hS.mul_comm s.property r).symm⟩

end CentralSubmonoidRing

/-- Positive non-vacuity witness for `OreLocalization.IsCentralSubmonoid` on $\mathbb{Z}$. -/
theorem exists_isCentralSubmonoid :
    ∃ (S : Submonoid ℤ) (_ : Nontrivial S), IsCentralSubmonoid S :=
  ⟨Submonoid.powers (2 : ℤ), ⟨⟨⟨1, 0, pow_zero 2⟩, ⟨2, 1, pow_one 2⟩, by decide⟩⟩,
    IsCentralSubmonoid.of_commMonoid (Submonoid.powers (2 : ℤ))⟩

/-- Negative non-tautology witness for `OreLocalization.IsCentralSubmonoid` on $M_2(\mathbb{Z})$. -/
theorem exists_not_isCentralSubmonoid :
    ∃ (A : Type) (_ : Ring A) (_ : Nontrivial A) (S : Submonoid A) (_ : Nontrivial S),
      ¬ IsCentralSubmonoid S := by
  obtain ⟨S, hnt, hnot⟩ := exists_not_satisfiesLeftOre_matrix
  exact ⟨Matrix (Fin 2) (Fin 2) ℤ, inferInstance, inferInstance, S, hnt,
    fun hS ↦ hnot hS.satisfiesLeftOre⟩

section CentralOreSemiring
variable {R : Type*} [Semiring R] {S : Submonoid R} [OreLocalization.OreSet S]

/-- Coercion of `(numeratorUnit s)⁻¹` in `OreLocalization S R` equals $1 /_{\mathrm{o}} s$. -/
@[simp, grind =] lemma coe_inv_numeratorUnit (s : S) :
    (((numeratorUnit s)⁻¹ : (OreLocalization S R)ˣ) : OreLocalization S R) = (1 : R) /ₒ s := rfl

/-- Left-multiplying an Ore fraction $r /_{\mathrm{o}} s$ by $\iota(s)$ recovers $\iota(r)$. -/
@[grind =] lemma numeratorRingHom_coe_mul_oreDiv (r : R) (s : S) :
    numeratorRingHom (S := S) (s : R) * (r /ₒ s) = numeratorRingHom (S := S) r :=
  OreLocalization.mul_cancel

/-- Every left Ore fraction satisfies $r /_{\mathrm{o}} s = \iota(s)^{-1} \iota(r)$. -/
theorem oreDiv_eq_inv_mul_numeratorRingHom (r : R) (s : S) :
    (r /ₒ s : OreLocalization S R) = ↑(numeratorUnit s)⁻¹ * numeratorRingHom (S := S) r := by
  rw [coe_inv_numeratorUnit, numeratorRingHom_apply, OreLocalization.one_div_mul, one_mul]

/-- Submonoid scalar multiplication on `(OreLocalization S R)[X]` equals left multiplication by
$\mathrm{C}(\iota(s))$. -/
theorem submonoid_smul_polynomial_eq_C_mul (s : S) (F : Polynomial (OreLocalization S R)) :
    s • F = Polynomial.C (numeratorRingHom (S := S) (s : R)) * F := by
  ext k
  rw [Polynomial.coeff_C_mul, AddMonoidAlgebra.coeff_smul_apply s F k, Submonoid.smul_def,
    ← oreDiv_one_smul, smul_eq_mul, numeratorRingHom_apply]

/-- Scalar-action common central denominator clearing for polynomials over a central Ore
localization. -/
theorem exists_polynomial_map_eq_smul (hS : IsCentralSubmonoid S)
    (F : Polynomial (OreLocalization S R)) :
    ∃ (s : S) (f : Polynomial R), s • F = Polynomial.map (numeratorRingHom (S := S)) f := by
  obtain ⟨s, f, hf⟩ := exists_polynomial_map_eq_C_mul hS.le_center F
  exact ⟨s, f, (submonoid_smul_polynomial_eq_C_mul s F).trans hf⟩

end CentralOreSemiring

section CentralOreRing
variable {R : Type*} [Ring R] {S : Submonoid R} [OreLocalization.OreSet S]

/-- Every central element $c \in Z(R)$ maps under `numeratorRingHom` into $Z(S^{-1}R)$. -/
theorem numeratorRingHom_mem_center {c : R} (hc : c ∈ Subring.center R) :
    numeratorRingHom (S := S) c ∈ Subring.center (OreLocalization S R) := by
  rw [Subring.mem_center_iff]
  refine OreLocalization.ind fun r s ↦ ?_
  rw [numeratorRingHom_apply, mul_div_one,
    oreDiv_mul_char c r 1 s c s (Subring.mem_center_iff.mp hc (s : R)),
    mul_one, Subring.mem_center_iff.mp hc r]

/-- For a central submonoid $S \subseteq R$, every $\iota(s)$ ($s \in S$) lies in $Z(S^{-1}R)$. -/
theorem numeratorRingHom_coe_mem_center (hS : IsCentralSubmonoid S) (s : S) :
    numeratorRingHom (S := S) (s : R) ∈ Subring.center (OreLocalization S R) :=
  numeratorRingHom_mem_center (hS.mem_subringCenter s.property)

/-- For a central submonoid $S \subseteq R$, $\iota(s)$ commutes with every element of $S^{-1}R$. -/
theorem numeratorRingHom_coe_mul_comm (hS : IsCentralSubmonoid S) (s : S)
    (q : OreLocalization S R) :
    numeratorRingHom (S := S) (s : R) * q = q * numeratorRingHom (S := S) (s : R) :=
  (Subring.mem_center_iff.mp (numeratorRingHom_coe_mem_center hS s) q).symm

/-- Right-multiplying $r /_{\mathrm{o}} s$ by $\iota(s)$ recovers $\iota(r)$ when $S$ is central. -/
theorem oreDiv_mul_numeratorRingHom_coe (hS : IsCentralSubmonoid S) (r : R) (s : S) :
    (r /ₒ s) * numeratorRingHom (S := S) (s : R) = numeratorRingHom (S := S) r := by
  rw [← numeratorRingHom_coe_mul_comm hS s, numeratorRingHom_coe_mul_oreDiv]

/-- For a central submonoid $S \subseteq R$, $1 /_{\mathrm{o}} s$ lies in $Z(S^{-1}R)$. -/
theorem one_oreDiv_mem_center (hS : IsCentralSubmonoid S) (s : S) :
    ((1 : R) /ₒ s) ∈ Subring.center (OreLocalization S R) := by
  rw [Subring.mem_center_iff]
  refine OreLocalization.ind fun r t ↦ ?_
  have hst : t * s = s * t := Subtype.ext (hS.mul_comm s.property (t : R)).symm
  rw [OreLocalization.one_div_mul, oreDiv_mul_char r 1 t s r s
      (hS.mul_comm s.property r), mul_one, hst]

/-- Over a central submonoid $S \subseteq R$, $r /_{\mathrm{o}} s = \iota(r) \iota(s)^{-1}$. -/
theorem oreDiv_eq_numeratorRingHom_mul_inv (hS : IsCentralSubmonoid S) (r : R) (s : S) :
    (r /ₒ s : OreLocalization S R) = numeratorRingHom (S := S) r * ↑(numeratorUnit s)⁻¹ := by
  rw [oreDiv_eq_inv_mul_numeratorRingHom, coe_inv_numeratorUnit,
    Subring.mem_center_iff.mp (one_oreDiv_mem_center hS s) (numeratorRingHom (S := S) r)]

/-- Over central $S \subseteq R$, $c /_{\mathrm{o}} s \in Z(S^{-1}R)$ whenever $c \in Z(R)$. -/
theorem oreDiv_mem_center (hS : IsCentralSubmonoid S) {c : R} (hc : c ∈ Subring.center R) (s : S) :
    (c /ₒ s : OreLocalization S R) ∈ Subring.center (OreLocalization S R) := by
  rw [oreDiv_eq_inv_mul_numeratorRingHom, coe_inv_numeratorUnit]
  exact (Subring.center (OreLocalization S R)).mul_mem
    (one_oreDiv_mem_center hS s) (numeratorRingHom_mem_center hc)

private lemma eq_zero_iff_of_numeratorRingHom_mul_eq (hreg : IsRegularSubmonoid S)
    {q : OreLocalization S R} {s : S} {r : R}
    (hsq : numeratorRingHom (S := S) (s : R) * q = numeratorRingHom (S := S) r) :
    q = 0 ↔ r = 0 := by
  have hinj := OreLocalization.numeratorHom_inj (S := S) hreg.le_nonZeroDivisorsLeft
  have hunit : IsUnit (numeratorRingHom (S := S) (s : R)) := ⟨numeratorUnit s, rfl⟩
  rw [← map_eq_zero_iff (numeratorRingHom (S := S)) hinj, ← hsq, hunit.mul_right_eq_zero]

/-- Under a regular submonoid $S \subseteq R$, $\iota(s) q = \iota(r)$ implies
$q \ne 0 \iff r \ne 0$. -/
theorem ne_zero_iff_of_numeratorRingHom_mul_eq (hreg : IsRegularSubmonoid S)
    {q : OreLocalization S R} {s : S} {r : R}
    (hsq : numeratorRingHom (S := S) (s : R) * q = numeratorRingHom (S := S) r) :
    q ≠ 0 ↔ r ≠ 0 := not_congr (eq_zero_iff_of_numeratorRingHom_mul_eq hreg hsq)

/-- Over a regular submonoid $S \subseteq R$, $r /_{\mathrm{o}} s \ne 0 \iff r \ne 0$. -/
theorem oreDiv_ne_zero_iff_of_isRegularSubmonoid (hreg : IsRegularSubmonoid S) (r : R) (s : S) :
    (r /ₒ s : OreLocalization S R) ≠ 0 ↔ r ≠ 0 :=
  ne_zero_iff_of_numeratorRingHom_mul_eq hreg (numeratorRingHom_coe_mul_oreDiv r s)

/-- Over a central regular submonoid $S \subseteq R$, if $q \in Z(S^{-1}R)$ satisfies
$\iota(s) q = \iota(r)$, then $r \in Z(R)$. -/
theorem mem_center_of_numeratorRingHom_mul_eq (hS : IsCentralSubmonoid S)
    (hreg : IsRegularSubmonoid S) {q : OreLocalization S R}
    (hq : q ∈ Subring.center (OreLocalization S R)) {s : S} {r : R}
    (hsq : numeratorRingHom (S := S) (s : R) * q = numeratorRingHom (S := S) r) :
    r ∈ Subring.center R := by
  have hinj := OreLocalization.numeratorHom_inj (S := S) hreg.le_nonZeroDivisorsLeft
  refine Subring.mem_center_iff.mpr fun x ↦ hinj ?_
  calc numeratorRingHom (S := S) (x * r)
      = (numeratorRingHom (S := S) x * numeratorRingHom (S := S) (s : R)) * q := by
          rw [map_mul, ← hsq, ← mul_assoc]
    _ = numeratorRingHom (S := S) (s : R) * (numeratorRingHom (S := S) x * q) := by
          rw [← map_mul, ← hS.mul_comm s.property x, map_mul, mul_assoc]
    _ = (numeratorRingHom (S := S) (s : R) * q) * numeratorRingHom (S := S) x := by
          rw [Subring.mem_center_iff.mp hq (numeratorRingHom (S := S) x), ← mul_assoc]
    _ = numeratorRingHom (S := S) (r * x) := by rw [hsq, ← map_mul]

/-- In a central regular Ore localization, $r /_{\mathrm{o}} s \in Z(S^{-1}R) \iff r \in Z(R)$. -/
@[grind =] theorem oreDiv_mem_center_iff (hS : IsCentralSubmonoid S) (hreg : IsRegularSubmonoid S)
    (r : R) (s : S) :
    (r /ₒ s : OreLocalization S R) ∈ Subring.center (OreLocalization S R) ↔
      r ∈ Subring.center R :=
  ⟨fun h ↦ mem_center_of_numeratorRingHom_mul_eq hS hreg h (numeratorRingHom_coe_mul_oreDiv r s),
    fun hr ↦ oreDiv_mem_center hS hr s⟩

private lemma C_numeratorRingHom_coe_mul_comm (hS : IsCentralSubmonoid S) (s : S)
    (F : Polynomial (OreLocalization S R)) :
    Polynomial.C (numeratorRingHom (S := S) (s : R)) * F =
      F * Polynomial.C (numeratorRingHom (S := S) (s : R)) := by
  ext k
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_mul_C,
    numeratorRingHom_coe_mul_comm hS s (F.coeff k)]

private lemma polynomial_eq_zero_iff_of_C_mul_eq_map (hreg : IsRegularSubmonoid S)
    {F : Polynomial (OreLocalization S R)} {s : S} {f : Polynomial R}
    (hF : Polynomial.C (numeratorRingHom (S := S) (s : R)) * F =
      Polynomial.map (numeratorRingHom (S := S)) f) : F = 0 ↔ f = 0 := by
  have hunit : IsUnit (Polynomial.C (numeratorRingHom (S := S) (s : R))) :=
    (numeratorUnit s).isUnit.map Polynomial.C
  rw [← hunit.mul_right_eq_zero, hF,
    Polynomial.map_eq_zero_iff (OreLocalization.numeratorHom_inj hreg.le_nonZeroDivisorsLeft)]

/-- Under a regular submonoid $S \subseteq R$, $\mathrm{C}(\iota(s)) F = \iota_*(f)$ implies
$F \ne 0 \iff f \ne 0$. -/
theorem polynomial_ne_zero_iff_of_C_mul_eq_map (hreg : IsRegularSubmonoid S)
    {F : Polynomial (OreLocalization S R)} {s : S} {f : Polynomial R}
    (hF : Polynomial.C (numeratorRingHom (S := S) (s : R)) * F =
      Polynomial.map (numeratorRingHom (S := S)) f) : F ≠ 0 ↔ f ≠ 0 :=
  not_congr (polynomial_eq_zero_iff_of_C_mul_eq_map hreg hF)

/-- Under a regular submonoid $S \subseteq R$, $s \cdot F = \iota_*(f)$ implies
$F \ne 0 \iff f \ne 0$. -/
theorem polynomial_ne_zero_iff_of_smul_eq_map (hreg : IsRegularSubmonoid S)
    {F : Polynomial (OreLocalization S R)} {s : S} {f : Polynomial R}
    (hF : s • F = Polynomial.map (numeratorRingHom (S := S)) f) : F ≠ 0 ↔ f ≠ 0 :=
  polynomial_ne_zero_iff_of_C_mul_eq_map hreg
    ((submonoid_smul_polynomial_eq_C_mul s F).symm.trans hF)

private lemma polynomial_C_mul_mul_eq_map_mul (hS : IsCentralSubmonoid S)
    {F G : Polynomial (OreLocalization S R)} {s₁ s₂ : S} {f g : Polynomial R}
    (hF : Polynomial.C (numeratorRingHom (S := S) (s₁ : R)) * F =
      Polynomial.map (numeratorRingHom (S := S)) f)
    (hG : Polynomial.C (numeratorRingHom (S := S) (s₂ : R)) * G =
      Polynomial.map (numeratorRingHom (S := S)) g) :
    Polynomial.C (numeratorRingHom (S := S) ((s₁ * s₂ : S) : R)) * (F * G) =
      Polynomial.map (numeratorRingHom (S := S)) (f * g) := by
  calc Polynomial.C (numeratorRingHom (S := S) ((s₁ * s₂ : S) : R)) * (F * G)
      = Polynomial.C (numeratorRingHom (S := S) (s₁ : R)) *
          ((Polynomial.C (numeratorRingHom (S := S) (s₂ : R)) * F) * G) := by
          rw [Submonoid.coe_mul, map_mul, Polynomial.C_mul, mul_assoc, mul_assoc]
    _ = (Polynomial.C (numeratorRingHom (S := S) (s₁ : R)) * F) *
          (Polynomial.C (numeratorRingHom (S := S) (s₂ : R)) * G) := by
          rw [C_numeratorRingHom_coe_mul_comm hS s₂ F]; simp only [mul_assoc]
    _ = Polynomial.map (numeratorRingHom (S := S)) (f * g) := by rw [hF, hG, Polynomial.map_mul]

/-- Over central regular $S$, $\mathrm{C}(\iota(s_1)) F = \iota_*(f)$ and
$\mathrm{C}(\iota(s_2)) G = \iota_*(g)$ imply $F G = 0 \iff f g = 0$. -/
theorem polynomial_mul_eq_zero_iff_of_C_mul_eq_map (hS : IsCentralSubmonoid S)
    (hreg : IsRegularSubmonoid S) {F G : Polynomial (OreLocalization S R)}
    {s₁ s₂ : S} {f g : Polynomial R}
    (hF : Polynomial.C (numeratorRingHom (S := S) (s₁ : R)) * F =
      Polynomial.map (numeratorRingHom (S := S)) f)
    (hG : Polynomial.C (numeratorRingHom (S := S) (s₂ : R)) * G =
      Polynomial.map (numeratorRingHom (S := S)) g) : F * G = 0 ↔ f * g = 0 :=
  polynomial_eq_zero_iff_of_C_mul_eq_map hreg (polynomial_C_mul_mul_eq_map_mul hS hF hG)

/-- Over central regular $S$, $s_1 \cdot F = \iota_*(f)$ and $s_2 \cdot G = \iota_*(g)$ imply
$F G = 0 \iff f g = 0$. -/
theorem polynomial_mul_eq_zero_iff_of_smul_eq_map (hS : IsCentralSubmonoid S)
    (hreg : IsRegularSubmonoid S) {F G : Polynomial (OreLocalization S R)}
    {s₁ s₂ : S} {f g : Polynomial R}
    (hF : s₁ • F = Polynomial.map (numeratorRingHom (S := S)) f)
    (hG : s₂ • G = Polynomial.map (numeratorRingHom (S := S)) g) : F * G = 0 ↔ f * g = 0 :=
  polynomial_mul_eq_zero_iff_of_C_mul_eq_map hS hreg
    ((submonoid_smul_polynomial_eq_C_mul s₁ F).symm.trans hF)
    ((submonoid_smul_polynomial_eq_C_mul s₂ G).symm.trans hG)

end CentralOreRing
end OreLocalization

section LaurentPolynomialOreLocalization
namespace Polynomial

/-- For any semiring $R$, `Submonoid.powers Polynomial.X` is a central submonoid of $R[X]$. -/
theorem isCentralSubmonoid_powers_X (R : Type*) [Semiring R] :
    OreLocalization.IsCentralSubmonoid (Submonoid.powers (Polynomial.X : Polynomial R)) :=
  OreLocalization.IsCentralSubmonoid.powers fun _ ↦ Polynomial.X_mul

/-- Canonical `OreLocalization.OreSet` structure on `Submonoid.powers Polynomial.X`. -/
@[instance_reducible] noncomputable def oreSetPowersX (R : Type*) [Semiring R] :
    OreLocalization.OreSet (Submonoid.powers (Polynomial.X : Polynomial R)) :=
  (isCentralSubmonoid_powers_X R).oreSet

/-- Over any semiring $R$, every power $X^n \in R[X]$ is a two-sided non-zero-divisor. -/
theorem X_pow_mem_nonZeroDivisors {R : Type*} [Semiring R] (n : ℕ) :
    (Polynomial.X : Polynomial R) ^ n ∈ nonZeroDivisors (Polynomial R) := by
  have hright : ∀ p : Polynomial R, p * Polynomial.X ^ n = 0 → p = 0 := fun p hp ↦ by
    ext d; simp [← Polynomial.coeff_mul_X_pow p n d, hp]
  exact mem_nonZeroDivisors_iff.mpr ⟨fun p hp ↦ hright p (by rwa [← Polynomial.X_pow_mul]), hright⟩

/-- For any ring $R$, `Submonoid.powers Polynomial.X` is a regular submonoid of $R[X]$. -/
theorem isRegularSubmonoid_powers_X (R : Type*) [Ring R] :
    OreLocalization.IsRegularSubmonoid (Submonoid.powers (Polynomial.X : Polynomial R)) := by
  rw [OreLocalization.isRegularSubmonoid_iff]
  rintro _ ⟨n, rfl⟩
  exact X_pow_mem_nonZeroDivisors n

/-- For any ring $R$, `Polynomial.toLaurent` is a left Ore localization at $\{X^n\}$. -/
theorem isLeftOreLocalization_toLaurent (R : Type*) [Ring R] :
    OreLocalization.IsLeftOreLocalization (Submonoid.powers (Polynomial.X : Polynomial R))
      (Polynomial.toLaurent (R := R)) := by
  rw [OreLocalization.isLeftOreLocalization_iff]
  refine ⟨Polynomial.toLaurent_injective, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    rw [Polynomial.toLaurent_X_pow]
    exact LaurentPolynomial.isUnit_T n
  · intro q
    obtain ⟨n, p, hp⟩ := q.exists_T_pow
    exact ⟨p, ⟨Polynomial.X ^ n, pow_mem (Submonoid.mem_powers _) n⟩, by
      rw [Polynomial.toLaurent_X_pow, LaurentPolynomial.T_mul, hp.symm]⟩

end Polynomial

namespace LaurentPolynomial
variable (R : Type*) [Ring R]
  [OreLocalization.OreSet (Submonoid.powers (Polynomial.X : Polynomial R))]

/-- Canonical ring isomorphism $(R[X])[\{X^n\}^{-1}] \simeq+* R[T, T^{-1}]$ over any ring $R$. -/
noncomputable def oreLocalizationEquiv :
    OreLocalization (Submonoid.powers (Polynomial.X : Polynomial R)) (Polynomial R) ≃+*
      LaurentPolynomial R := (Polynomial.isLeftOreLocalization_toLaurent R).ringEquiv

/-- Definitional presentation of `LaurentPolynomial.oreLocalizationEquiv`. -/
lemma oreLocalizationEquiv_def :
    oreLocalizationEquiv R = (Polynomial.isLeftOreLocalization_toLaurent R).ringEquiv := rfl

/-- Evaluating `LaurentPolynomial.oreLocalizationEquiv` at $p /_{\mathrm{o}} X^n$ gives
$p(T) T^{-n}$. -/
@[simp, grind =] lemma oreLocalizationEquiv_oreDiv_X_pow (p : Polynomial R) (n : ℕ)
    (hn : (Polynomial.X : Polynomial R) ^ n ∈ Submonoid.powers (Polynomial.X : Polynomial R)) :
    oreLocalizationEquiv R (p /ₒ ⟨Polynomial.X ^ n, hn⟩) =
      Polynomial.toLaurent p * LaurentPolynomial.T (-(n : ℤ)) := by
  rw [oreLocalizationEquiv_def, OreLocalization.IsLeftOreLocalization.ringEquiv_oreDiv]
  have hunit :
      (((Polynomial.isLeftOreLocalization_toLaurent R).unitMonoidHom
        ⟨Polynomial.X ^ n, hn⟩)⁻¹ : (LaurentPolynomial R)ˣ).val =
      LaurentPolynomial.T (-(n : ℤ)) := by
    apply Units.inv_eq_of_mul_eq_one_right
    rw [OreLocalization.IsLeftOreLocalization.coe_unitMonoidHom, Polynomial.toLaurent_X_pow,
      ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  rw [hunit, LaurentPolynomial.T_mul]

/-- On fractions `p /ₒ 1`, `LaurentPolynomial.oreLocalizationEquiv` agrees with `toLaurent`. -/
@[simp, grind =] lemma oreLocalizationEquiv_oreDiv_one (p : Polynomial R) :
    oreLocalizationEquiv R (p /ₒ 1) = Polynomial.toLaurent p :=
  (Polynomial.isLeftOreLocalization_toLaurent R).ringEquiv_numeratorRingHom p

/-- Evaluating `LaurentPolynomial.oreLocalizationEquiv` on `numeratorRingHom p`. -/
@[grind =] theorem oreLocalizationEquiv_numeratorRingHom (p : Polynomial R) :
    oreLocalizationEquiv R (OreLocalization.numeratorRingHom p) = Polynomial.toLaurent p :=
  oreLocalizationEquiv_oreDiv_one R p

/-- Inverse of `LaurentPolynomial.oreLocalizationEquiv` on `Polynomial.toLaurent p`. -/
@[simp, grind =] lemma oreLocalizationEquiv_symm_toLaurent (p : Polynomial R) :
    (oreLocalizationEquiv R).symm (Polynomial.toLaurent p) =
      OreLocalization.numeratorRingHom p :=
  (Polynomial.isLeftOreLocalization_toLaurent R).ringEquiv_symm_map p

/-- Inverse of `LaurentPolynomial.oreLocalizationEquiv` on `LaurentPolynomial.C r`. -/
@[simp, grind =] lemma oreLocalizationEquiv_symm_C (r : R) :
    (oreLocalizationEquiv R).symm (LaurentPolynomial.C r) =
      OreLocalization.numeratorRingHom (Polynomial.C r) := by
  rw [← Polynomial.toLaurent_C, oreLocalizationEquiv_symm_toLaurent]

/-- Inverse of `LaurentPolynomial.oreLocalizationEquiv` on $p(T) T^{-n}$ recovers
$p /_{\mathrm{o}} X^n$. -/
theorem oreLocalizationEquiv_symm_toLaurent_mul_T_neg (p : Polynomial R) (n : ℕ) :
    (oreLocalizationEquiv R).symm (Polynomial.toLaurent p * LaurentPolynomial.T (-(n : ℤ))) =
      p /ₒ ⟨Polynomial.X ^ n, pow_mem (Submonoid.mem_powers _) n⟩ := by
  apply (oreLocalizationEquiv R).injective
  rw [RingEquiv.apply_symm_apply, oreLocalizationEquiv_oreDiv_X_pow]

/-- Inverse of `LaurentPolynomial.oreLocalizationEquiv` on $T^{-n}$ recovers
$1 /_{\mathrm{o}} X^n$. -/
theorem oreLocalizationEquiv_symm_T_neg (n : ℕ) :
    (oreLocalizationEquiv R).symm (LaurentPolynomial.T (-(n : ℤ))) =
      (1 : Polynomial R) /ₒ ⟨Polynomial.X ^ n, pow_mem (Submonoid.mem_powers _) n⟩ := by
  have h := oreLocalizationEquiv_symm_toLaurent_mul_T_neg R 1 n
  rwa [Polynomial.toLaurent_one, one_mul] at h

end LaurentPolynomial
end LaurentPolynomialOreLocalization

section CommutingIndeterminates
namespace Finsupp

/-- Additive equivalence splitting `(Option α →₀ M)` into `M × (α →₀ M)` at `Option.none`. -/
noncomputable def optionAddEquiv (α M : Type*) [AddZeroClass M] :
    (Option α →₀ M) ≃+ M × (α →₀ M) where
  toEquiv := Finsupp.optionEquiv
  map_add' f g := by ext <;> simp [Finsupp.optionEquiv]

/-- Definitional presentation of `Finsupp.optionAddEquiv`. -/
lemma optionAddEquiv_def (α M : Type*) [AddZeroClass M] :
    (optionAddEquiv α M).toEquiv = Finsupp.optionEquiv := rfl

/-- Evaluation of `Finsupp.optionAddEquiv` splitting `Option α →₀ M` into `(f none, f.some)`. -/
@[simp, grind =] lemma optionAddEquiv_apply {α M : Type*} [AddZeroClass M] (f : Option α →₀ M) :
    optionAddEquiv α M f = (f none, f.some) := rfl

/-- Evaluation of `(Finsupp.optionAddEquiv α M).symm` via `Finsupp.optionElim`. -/
@[simp, grind =] lemma optionAddEquiv_symm_apply {α M : Type*} [AddZeroClass M] (p : M × (α →₀ M)) :
    (optionAddEquiv α M).symm p = p.2.optionElim p.1 := rfl

private lemma mem_range_mapDomain_nat_iff {τ σ : Type*} {i : τ → σ} (hi : Function.Injective i)
    {m : σ →₀ ℕ} :
    m ∈ Set.range (Finsupp.mapDomain i : (τ →₀ ℕ) → (σ →₀ ℕ)) ↔
      (m.support : Set σ) ⊆ Set.range i := by
  refine ⟨?_, fun hm ↦ ⟨m.comapDomain i hi.injOn, Finsupp.mapDomain_comapDomain i hi m hm⟩⟩
  rintro ⟨n, rfl⟩ s hs
  by_contra hns
  apply Finsupp.mem_support_iff.mp hs
  rw [Finsupp.mapDomain, Finsupp.sum_apply]
  exact Finset.sum_eq_zero fun t _ ↦ Finsupp.single_eq_of_ne' fun h ↦ hns ⟨t, h⟩

private lemma add_mem_range_mapDomain_nat_iff {τ σ : Type*} {i : τ → σ} (hi : Function.Injective i)
    (m₁ m₂ : σ →₀ ℕ) :
    m₁ + m₂ ∈ Set.range (Finsupp.mapDomain i : (τ →₀ ℕ) → (σ →₀ ℕ)) ↔
      m₁ ∈ Set.range (Finsupp.mapDomain i) ∧ m₂ ∈ Set.range (Finsupp.mapDomain i) := by
  rw [mem_range_mapDomain_nat_iff hi, mem_range_mapDomain_nat_iff hi,
    mem_range_mapDomain_nat_iff hi]
  refine ⟨fun h ↦ ⟨fun s hs ↦ h ?_, fun s hs ↦ h ?_⟩, fun ⟨h₁, h₂⟩ s hs ↦ ?_⟩
  · rw [Finset.mem_coe, Finsupp.mem_support_iff] at hs ⊢
    exact fun h0 ↦ hs (Nat.eq_zero_of_add_eq_zero_right h0)
  · rw [Finset.mem_coe, Finsupp.mem_support_iff] at hs ⊢
    exact fun h0 ↦ hs (Nat.eq_zero_of_add_eq_zero_left h0)
  · rw [Finset.mem_coe, Finsupp.mem_support_iff, add_apply] at hs
    by_cases h1 : m₁ s = 0
    · rw [h1, zero_add] at hs
      exact h₂ (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hs))
    · exact h₁ (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr h1))

end Finsupp

namespace AddMonoidAlgebra

/-- Canonical ring isomorphism $R[\mathbb{N}^{(\sigma)}] \simeq+* R$ when $\sigma$ is empty. -/
noncomputable def finsuppIsEmptyRingEquiv (R σ : Type*) [Semiring R] [IsEmpty σ] :
    AddMonoidAlgebra R (σ →₀ ℕ) ≃+* R := AddMonoidAlgebra.uniqueRingEquiv (σ →₀ ℕ)

/-- Definitional presentation of `AddMonoidAlgebra.finsuppIsEmptyRingEquiv`. -/
lemma finsuppIsEmptyRingEquiv_def (R σ : Type*) [Semiring R] [IsEmpty σ] :
    finsuppIsEmptyRingEquiv R σ = AddMonoidAlgebra.uniqueRingEquiv (σ →₀ ℕ) := rfl

/-- Evaluation of `AddMonoidAlgebra.finsuppIsEmptyRingEquiv` taking the degree-`0` coefficient. -/
@[simp, grind =] lemma finsuppIsEmptyRingEquiv_apply {R σ : Type*} [Semiring R] [IsEmpty σ]
    (f : AddMonoidAlgebra R (σ →₀ ℕ)) : finsuppIsEmptyRingEquiv R σ f = f.coeff 0 := rfl

/-- Evaluation of `(AddMonoidAlgebra.finsuppIsEmptyRingEquiv R σ).symm` as `single 0 r`. -/
@[simp, grind =] lemma finsuppIsEmptyRingEquiv_symm_apply {R σ : Type*} [Semiring R] [IsEmpty σ]
    (r : R) : (finsuppIsEmptyRingEquiv R σ).symm r = single 0 r :=
  AddMonoidAlgebra.uniqueRingEquiv_symm_apply (σ →₀ ℕ) r

/-- Canonical ring isomorphism $R[\mathbb{N}^{(\mathrm{Option}\,\sigma)}] \simeq+*
(R[\mathbb{N}^{(\sigma)}])[X]$ splitting off `Option.none` as $X$. -/
noncomputable def finsuppOptionEquivLeft (R σ : Type*) [Semiring R] :
    AddMonoidAlgebra R (Option σ →₀ ℕ) ≃+* Polynomial (AddMonoidAlgebra R (σ →₀ ℕ)) :=
  (AddMonoidAlgebra.mapDomainRingEquiv R (Finsupp.optionAddEquiv σ ℕ)).trans
    AddMonoidAlgebra.curryRingEquiv

/-- Definitional presentation of `AddMonoidAlgebra.finsuppOptionEquivLeft`. -/
lemma finsuppOptionEquivLeft_def (R σ : Type*) [Semiring R] :
    finsuppOptionEquivLeft R σ =
      (AddMonoidAlgebra.mapDomainRingEquiv R (Finsupp.optionAddEquiv σ ℕ)).trans
        AddMonoidAlgebra.curryRingEquiv := rfl

/-- Action of `AddMonoidAlgebra.finsuppOptionEquivLeft` on `single m r`. -/
@[simp, grind =]
lemma finsuppOptionEquivLeft_single {R σ : Type*} [Semiring R] (m : Option σ →₀ ℕ) (r : R) :
    finsuppOptionEquivLeft R σ (single m r) = Polynomial.monomial (m none) (single m.some r) := by
  rw [finsuppOptionEquivLeft_def, RingEquiv.trans_apply,
    mapDomainRingEquiv_single, Finsupp.optionAddEquiv_apply, curryRingEquiv_single,
    Polynomial.single_eq_monomial]

/-- Action of `AddMonoidAlgebra.finsuppOptionEquivLeft` on `single 0 r`. -/
theorem finsuppOptionEquivLeft_single_zero {R σ : Type*} [Semiring R] (r : R) :
    finsuppOptionEquivLeft R σ (single 0 r) = Polynomial.C (single 0 r) := by simp

/-- `finsuppOptionEquivLeft` maps the `Option.none` generator to `Polynomial.X`. -/
theorem finsuppOptionEquivLeft_X_none {R σ : Type*} [Semiring R] :
    finsuppOptionEquivLeft R σ (single (Finsupp.single none 1) 1) = Polynomial.X := by
  rw [finsuppOptionEquivLeft_single]
  have hsome : (Finsupp.single (none : Option σ) (1 : ℕ)).some = 0 := by ext s; simp
  rw [Finsupp.single_eq_same, hsome, ← AddMonoidAlgebra.one_def, Polynomial.monomial_one_one_eq_X]

/-- `finsuppOptionEquivLeft` maps an `Option.some s` generator to `Polynomial.C`. -/
theorem finsuppOptionEquivLeft_X_some {R σ : Type*} [Semiring R] (s : σ) :
    finsuppOptionEquivLeft R σ (single (Finsupp.single (some s) 1) 1) =
      Polynomial.C (single (Finsupp.single s 1) 1) := by
  rw [finsuppOptionEquivLeft_single]
  have hnone : (Finsupp.single (some s) (1 : ℕ)) none = 0 := by simp
  have hsome : (Finsupp.single (some s) (1 : ℕ)).some = Finsupp.single s 1 := by ext t; simp
  rw [hnone, hsome, Polynomial.monomial_zero_left]

/-- Action of `(finsuppOptionEquivLeft R σ).symm` on `Polynomial.monomial n (single m r)`. -/
@[simp, grind =] lemma finsuppOptionEquivLeft_symm_monomial_single {R σ : Type*} [Semiring R]
    (n : ℕ) (m : σ →₀ ℕ) (r : R) :
    (finsuppOptionEquivLeft R σ).symm (Polynomial.monomial n (single m r)) =
      single (m.optionElim n) r := by
  apply (finsuppOptionEquivLeft R σ).injective
  rw [RingEquiv.apply_symm_apply, finsuppOptionEquivLeft_single, Finsupp.optionElim_apply_none,
    Finsupp.some_optionElim]

/-- Image of `Polynomial.X` under `(finsuppOptionEquivLeft R σ).symm`. -/
@[simp, grind =] lemma finsuppOptionEquivLeft_symm_X {R σ : Type*} [Semiring R] :
    (finsuppOptionEquivLeft R σ).symm Polynomial.X = single (Finsupp.single none 1) 1 := by
  apply (finsuppOptionEquivLeft R σ).injective
  rw [RingEquiv.apply_symm_apply, finsuppOptionEquivLeft_X_none]

/-- Inverse of `AddMonoidAlgebra.finsuppOptionEquivLeft` on `Polynomial.C (single m r)`. -/
theorem finsuppOptionEquivLeft_symm_C_single {R σ : Type*} [Semiring R] (m : σ →₀ ℕ) (r : R) :
    (finsuppOptionEquivLeft R σ).symm (Polynomial.C (single m r)) =
      single (m.optionElim 0) r := by
  rw [← Polynomial.monomial_zero_left, finsuppOptionEquivLeft_symm_monomial_single]

/-- Functorial ring homomorphism $R[\mathbb{N}^{(\tau)}] \to+* R[\mathbb{N}^{(\sigma)}]$ induced by
$i : \tau \to \sigma$. -/
noncomputable def finsuppRenameRingHom (R : Type*) [Semiring R] {τ σ : Type*} (i : τ → σ) :
    AddMonoidAlgebra R (τ →₀ ℕ) →+* AddMonoidAlgebra R (σ →₀ ℕ) :=
  AddMonoidAlgebra.mapDomainRingHom R (Finsupp.mapDomain.addMonoidHom i)

/-- Definitional presentation of `AddMonoidAlgebra.finsuppRenameRingHom`. -/
lemma finsuppRenameRingHom_def (R : Type*) [Semiring R] {τ σ : Type*} (i : τ → σ) :
    finsuppRenameRingHom R i =
      AddMonoidAlgebra.mapDomainRingHom R (Finsupp.mapDomain.addMonoidHom i) := rfl

/-- Action of `AddMonoidAlgebra.finsuppRenameRingHom` on a single monomial. -/
@[simp, grind =]
lemma finsuppRenameRingHom_single {R τ σ : Type*} [Semiring R] (i : τ → σ) (m : τ →₀ ℕ) (r : R) :
    finsuppRenameRingHom R i (single m r) = single (Finsupp.mapDomain i m) r := by
  simp [finsuppRenameRingHom_def, Finsupp.mapDomain.addMonoidHom]

/-- Renaming variables along `id` yields the identity ring homomorphism on `AddMonoidAlgebra`. -/
@[simp, grind =] lemma finsuppRenameRingHom_id (R σ : Type*) [Semiring R] :
    finsuppRenameRingHom R (id : σ → σ) = RingHom.id (AddMonoidAlgebra R (σ →₀ ℕ)) := by
  refine RingHom.ext fun f ↦ ?_
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp [hp, hq]
  | single m r => simp

/-- Functoriality of `AddMonoidAlgebra.finsuppRenameRingHom` under composition. -/
theorem finsuppRenameRingHom_comp (R : Type*) [Semiring R] {τ σ υ : Type*}
    (j : σ → υ) (i : τ → σ) :
    finsuppRenameRingHom R (j ∘ i) =
      (finsuppRenameRingHom R j).comp (finsuppRenameRingHom R i) := by
  refine RingHom.ext fun f ↦ ?_
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp [hp, hq]
  | single m r =>
    rw [finsuppRenameRingHom_single, RingHom.comp_apply, finsuppRenameRingHom_single,
      finsuppRenameRingHom_single, Finsupp.mapDomain_comp]

/-- When $i : \tau \to \sigma$ is injective, `finsuppRenameRingHom R i` is injective. -/
theorem finsuppRenameRingHom_injective {R τ σ : Type*} [Semiring R] {i : τ → σ}
    (hi : Function.Injective i) : Function.Injective (finsuppRenameRingHom R i) :=
  AddMonoidAlgebra.mapDomain_injective (Finsupp.mapDomain_injective hi)

private lemma comapDomain_single_of_notMem {R M N : Type*} [Semiring R] {f : M → N}
    (hf : Function.Injective f) {n : N} (hn : n ∉ Set.range f) (r : R) :
    AddMonoidAlgebra.comapDomain f hf (single n r) = 0 := by ext m; simp [hn]

/-- Evaluation-at-zero retraction $R[\mathbb{N}^{(\sigma)}] \to+* R[\mathbb{N}^{(\tau)}]$ associated
to an injective map $i : \tau \to \sigma$. -/
noncomputable def finsuppKillComplRingHom (R : Type*) [Semiring R] {τ σ : Type*} {i : τ → σ}
    (hi : Function.Injective i) :
    AddMonoidAlgebra R (σ →₀ ℕ) →+* AddMonoidAlgebra R (τ →₀ ℕ) where
  toFun := AddMonoidAlgebra.comapDomain (Finsupp.mapDomain i) (Finsupp.mapDomain_injective hi)
  map_zero' := comapDomain_zero _ _
  map_add' := comapDomain_add _ _
  map_one' := by
    have h0 : (1 : AddMonoidAlgebra R (σ →₀ ℕ)) = single (Finsupp.mapDomain i 0) 1 := by
      simp [AddMonoidAlgebra.one_def]
    rw [h0, comapDomain_single_map, AddMonoidAlgebra.one_def]
  map_mul' f g := by
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp [comapDomain_zero]
    | add p₁ p₂ hp₁ hp₂ => rw [add_mul, comapDomain_add, hp₁, hp₂, comapDomain_add, add_mul]
    | single m₁ r₁ =>
      induction g using AddMonoidAlgebra.induction_linear with
      | zero => simp [comapDomain_zero]
      | add q₁ q₂ hq₁ hq₂ => rw [mul_add, comapDomain_add, hq₁, hq₂, comapDomain_add, mul_add]
      | single m₂ r₂ =>
        rw [single_mul_single]
        by_cases hm₁ : m₁ ∈ Set.range (Finsupp.mapDomain i : (τ →₀ ℕ) → (σ →₀ ℕ))
        · by_cases hm₂ : m₂ ∈ Set.range (Finsupp.mapDomain i : (τ →₀ ℕ) → (σ →₀ ℕ))
          · rcases hm₁ with ⟨n₁, rfl⟩
            rcases hm₂ with ⟨n₂, rfl⟩
            rw [← Finsupp.mapDomain_add, comapDomain_single_map, comapDomain_single_map,
              comapDomain_single_map, single_mul_single]
          · have hsum : m₁ + m₂ ∉ Set.range (Finsupp.mapDomain i : (τ →₀ ℕ) → (σ →₀ ℕ)) :=
              fun h ↦ hm₂ ((Finsupp.add_mem_range_mapDomain_nat_iff hi m₁ m₂).mp h).2
            rw [comapDomain_single_of_notMem _ hsum, comapDomain_single_of_notMem _ hm₂, mul_zero]
        · have hsum : m₁ + m₂ ∉ Set.range (Finsupp.mapDomain i : (τ →₀ ℕ) → (σ →₀ ℕ)) :=
            fun h ↦ hm₁ ((Finsupp.add_mem_range_mapDomain_nat_iff hi m₁ m₂).mp h).1
          rw [comapDomain_single_of_notMem _ hsum, comapDomain_single_of_notMem _ hm₁, zero_mul]

/-- Underlying function characterization of `AddMonoidAlgebra.finsuppKillComplRingHom`. -/
lemma finsuppKillComplRingHom_def (R : Type*) [Semiring R] {τ σ : Type*} {i : τ → σ}
    (hi : Function.Injective i) :
    (finsuppKillComplRingHom R hi : AddMonoidAlgebra R (σ →₀ ℕ) → AddMonoidAlgebra R (τ →₀ ℕ)) =
      AddMonoidAlgebra.comapDomain (Finsupp.mapDomain i) (Finsupp.mapDomain_injective hi) := rfl

/-- On monomials supported in `Set.range i`, `finsuppKillComplRingHom` recovers `single m r`. -/
@[simp, grind =] lemma finsuppKillComplRingHom_single_mapDomain {R τ σ : Type*} [Semiring R]
    {i : τ → σ} (hi : Function.Injective i) (m : τ →₀ ℕ) (r : R) :
    finsuppKillComplRingHom R hi (single (Finsupp.mapDomain i m) r) = single m r :=
  comapDomain_single_map (Finsupp.mapDomain i) (Finsupp.mapDomain_injective hi) m r

/-- Evaluating `finsuppKillComplRingHom` on a monomial supported in $\mathrm{range}(i)$. -/
theorem finsuppKillComplRingHom_single_of_support_subset {R τ σ : Type*} [Semiring R] {i : τ → σ}
    (hi : Function.Injective i) {m : σ →₀ ℕ} (hm : (m.support : Set σ) ⊆ Set.range i) (r : R) :
    finsuppKillComplRingHom R hi (single m r) = single (m.comapDomain i hi.injOn) r := by
  conv_lhs => rw [← Finsupp.mapDomain_comapDomain i hi m hm]
  exact finsuppKillComplRingHom_single_mapDomain hi _ r

/-- Evaluating `finsuppKillComplRingHom` on a monomial not supported in $\mathrm{range}(i)$. -/
theorem finsuppKillComplRingHom_single_of_not_support_subset {R τ σ : Type*} [Semiring R]
    {i : τ → σ} (hi : Function.Injective i) {m : σ →₀ ℕ}
    (hm : ¬ (m.support : Set σ) ⊆ Set.range i) (r : R) :
    finsuppKillComplRingHom R hi (single m r) = 0 := by
  have hnr : m ∉ Set.range (Finsupp.mapDomain i : (τ →₀ ℕ) → (σ →₀ ℕ)) := by
    rwa [Finsupp.mem_range_mapDomain_nat_iff hi]
  exact comapDomain_single_of_notMem (Finsupp.mapDomain_injective hi) hnr r

/-- Left-inverse identity `finsuppKillComplRingHom R hi (finsuppRenameRingHom R i f) = f`. -/
@[simp, grind =] lemma finsuppKillComplRingHom_finsuppRenameRingHom {R τ σ : Type*} [Semiring R]
    {i : τ → σ} (hi : Function.Injective i) (f : AddMonoidAlgebra R (τ →₀ ℕ)) :
    finsuppKillComplRingHom R hi (finsuppRenameRingHom R i f) = f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | single m r => simp

/-- Ring-homomorphism left-inverse identity $\pi_i \circ i_* = \mathrm{id}_{R[\tau]}$. -/
@[simp, grind =]
theorem finsuppKillComplRingHom_comp_finsuppRenameRingHom (R : Type*) [Semiring R] {τ σ : Type*}
    {i : τ → σ} (hi : Function.Injective i) :
    (finsuppKillComplRingHom R hi).comp (finsuppRenameRingHom R i) =
      RingHom.id (AddMonoidAlgebra R (τ →₀ ℕ)) :=
  RingHom.ext fun f ↦ finsuppKillComplRingHom_finsuppRenameRingHom hi f

/-- Finite set of indeterminates occurring in the support of $f \in R[\mathbb{N}^{(\sigma)}]$. -/
noncomputable def finsuppVars {R σ : Type*} [Semiring R] (f : AddMonoidAlgebra R (σ →₀ ℕ)) :
    Finset σ := by classical exact f.coeff.support.biUnion Finsupp.support

/-- Explicit `Finset.biUnion` presentation of `AddMonoidAlgebra.finsuppVars`. -/
lemma finsuppVars_def {R σ : Type*} [Semiring R] [DecidableEq σ]
    (f : AddMonoidAlgebra R (σ →₀ ℕ)) :
    finsuppVars f = f.coeff.support.biUnion Finsupp.support := by
  change @Finset.biUnion _ _ (Classical.decEq σ) f.coeff.support Finsupp.support = _
  congr!

/-- Membership characterization of `AddMonoidAlgebra.finsuppVars`. -/
@[grind =]
lemma mem_finsuppVars_iff {R σ : Type*} [Semiring R] {f : AddMonoidAlgebra R (σ →₀ ℕ)} {s : σ} :
    s ∈ finsuppVars f ↔ ∃ m ∈ f.coeff.support, s ∈ m.support := by classical simp [finsuppVars_def]

/-- Right-inverse identity $(\iota_s)_*(\pi_{\iota_s}(f)) = f$ for $\mathrm{vars}(f) \subseteq s$.
-/
theorem finsuppRenameRingHom_finsuppKillComplRingHom_of_subset {R σ : Type*} [Semiring R]
    {s : Finset σ} {f : AddMonoidAlgebra R (σ →₀ ℕ)} (hf : finsuppVars f ⊆ s) :
    finsuppRenameRingHom R (Subtype.val : ↥s → σ)
      (finsuppKillComplRingHom R Subtype.val_injective f) = f := by
  refine AddMonoidAlgebra.mapDomain_comapDomain ?_
    (Finsupp.mapDomain_injective Subtype.val_injective)
  intro m hm
  rw [Finsupp.mem_range_mapDomain_nat_iff Subtype.val_injective]
  exact fun x hx ↦ ⟨⟨x, hf (mem_finsuppVars_iff.mpr ⟨m, hm, hx⟩)⟩, rfl⟩

/-- Every $f \in R[\mathbb{N}^{(\sigma)}]$ with $\mathrm{vars}(f) \subseteq s$ lies in the range of
`finsuppRenameRingHom R (Subtype.val : ↥s → σ)`. -/
theorem mem_range_finsuppRenameRingHom_of_finsuppVars_subset {R σ : Type*} [Semiring R]
    {s : Finset σ} {f : AddMonoidAlgebra R (σ →₀ ℕ)} (hf : finsuppVars f ⊆ s) :
    f ∈ Set.range (finsuppRenameRingHom R (Subtype.val : ↥s → σ)) :=
  ⟨finsuppKillComplRingHom R Subtype.val_injective f,
    finsuppRenameRingHom_finsuppKillComplRingHom_of_subset hf⟩

/-- Simultaneous finite-variable lifting for finite families in $R[\mathbb{N}^{(\sigma)}]$. -/
theorem exists_finset_finsuppRenameRingHom_eq_family {R σ ι : Type*} [Semiring R] [Finite ι]
    (F : ι → AddMonoidAlgebra R (σ →₀ ℕ)) :
    ∃ (s : Finset σ) (f : ι → AddMonoidAlgebra R (↥s →₀ ℕ)),
      ∀ j, finsuppRenameRingHom R (Subtype.val : ↥s → σ) (f j) = F j := by
  classical
  cases nonempty_fintype ι
  let s : Finset σ := Finset.univ.biUnion fun j ↦ finsuppVars (F j)
  refine ⟨s, fun j ↦ finsuppKillComplRingHom R Subtype.val_injective (F j), fun j ↦ ?_⟩
  exact finsuppRenameRingHom_finsuppKillComplRingHom_of_subset fun x hx ↦
    Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hx⟩

/-- Simultaneous finite-variable lifting for pairs $F, G \in R[\mathbb{N}^{(\sigma)}]$. -/
theorem exists_finset_finsuppRenameRingHom_eq_pair {R σ : Type*} [Semiring R]
    (F G : AddMonoidAlgebra R (σ →₀ ℕ)) :
    ∃ (s : Finset σ) (f g : AddMonoidAlgebra R (↥s →₀ ℕ)),
      finsuppRenameRingHom R (Subtype.val : ↥s → σ) f = F ∧
        finsuppRenameRingHom R (Subtype.val : ↥s → σ) g = G := by
  obtain ⟨s, f, hf⟩ := exists_finset_finsuppRenameRingHom_eq_family (fun b : Bool ↦ cond b F G)
  exact ⟨s, f true, f false, hf true, hf false⟩

private lemma commute_single_one {R M : Type*} [Semiring R] [AddCommMonoid M] (m : M)
    (f : AddMonoidAlgebra R M) : Commute (single m (1 : R)) f :=
  single_commute (fun m' ↦ add_comm m m') Commute.one_left f

section RingCenter
variable {R : Type*} [Ring R]

/-- Over a ring $R$, every monic monomial `single m 1` belongs to `Subring.center`. -/
theorem single_one_mem_center {M : Type*} [AddCommMonoid M] (m : M) :
    (single m 1 : AddMonoidAlgebra R M) ∈ Subring.center (AddMonoidAlgebra R M) :=
  Subring.mem_center_iff.mpr fun f ↦ (commute_single_one m f).symm

/-- Pushing indeterminates forward along $i : \tau \to \sigma$ maps $Z(R[\tau])$ into
$Z(R[\sigma])$. -/
theorem finsuppRenameRingHom_mem_center {τ σ : Type*} (i : τ → σ)
    {c : AddMonoidAlgebra R (τ →₀ ℕ)}
    (hc : c ∈ Subring.center (AddMonoidAlgebra R (τ →₀ ℕ))) :
    finsuppRenameRingHom R i c ∈ Subring.center (AddMonoidAlgebra R (σ →₀ ℕ)) := by
  rw [Subring.mem_center_iff]
  intro x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => rw [add_mul, mul_add, hp, hq]
  | single m r =>
    have hsingle : (single m r : AddMonoidAlgebra R (σ →₀ ℕ)) = single 0 r * single m 1 := by
      rw [single_mul_single, zero_add, mul_one]
    rw [hsingle]
    have h0 : Commute (single (0 : σ →₀ ℕ) r) (finsuppRenameRingHom R i c) := by
      rw [commute_iff_eq]
      simpa [finsuppRenameRingHom_single] using
        congr_arg (finsuppRenameRingHom R i) (Subring.mem_center_iff.mp hc (single 0 r))
    exact (h0.mul_left (commute_single_one m (finsuppRenameRingHom R i c))).eq

/-- When $i : \tau \to \sigma$ is injective, $i_*(c) \in Z(R[\sigma]) \iff c \in Z(R[\tau])$. -/
@[simp, grind =]
theorem finsuppRenameRingHom_mem_center_iff {τ σ : Type*} {i : τ → σ} (hi : Function.Injective i)
    (c : AddMonoidAlgebra R (τ →₀ ℕ)) :
    finsuppRenameRingHom R i c ∈ Subring.center (AddMonoidAlgebra R (σ →₀ ℕ)) ↔
      c ∈ Subring.center (AddMonoidAlgebra R (τ →₀ ℕ)) := by
  refine ⟨fun hc ↦ ?_, finsuppRenameRingHom_mem_center i⟩
  rw [← SetLike.mem_coe, Subring.coe_center] at hc ⊢
  exact Set.preimage_center_subset (finsuppRenameRingHom_injective hi) hc

end RingCenter
end AddMonoidAlgebra
end CommutingIndeterminates

section CommutativeMvPolynomialBridge

/-- Canonical ring isomorphism `MvPolynomial σ R ≃+* AddMonoidAlgebra R (σ →₀ ℕ)`. -/
noncomputable def MvPolynomial.toAddMonoidAlgebraRingEquiv (R σ : Type*) [CommSemiring R] :
    MvPolynomial σ R ≃+* AddMonoidAlgebra R (σ →₀ ℕ) :=
  RingEquiv.refl (AddMonoidAlgebra R (σ →₀ ℕ))

/-- Definitional presentation of `MvPolynomial.toAddMonoidAlgebraRingEquiv`. -/
lemma MvPolynomial.toAddMonoidAlgebraRingEquiv_def (R σ : Type*) [CommSemiring R] :
    MvPolynomial.toAddMonoidAlgebraRingEquiv R σ =
      RingEquiv.refl (AddMonoidAlgebra R (σ →₀ ℕ)) := rfl

/-- Forward evaluation of `MvPolynomial.toAddMonoidAlgebraRingEquiv`. -/
@[simp, grind =] lemma MvPolynomial.toAddMonoidAlgebraRingEquiv_apply {R σ : Type*}
    [CommSemiring R] (p : MvPolynomial σ R) :
    MvPolynomial.toAddMonoidAlgebraRingEquiv R σ p = p := rfl

/-- Inverse evaluation of `MvPolynomial.toAddMonoidAlgebraRingEquiv`. -/
@[simp, grind =] lemma MvPolynomial.toAddMonoidAlgebraRingEquiv_symm_apply {R σ : Type*}
    [CommSemiring R] (p : AddMonoidAlgebra R (σ →₀ ℕ)) :
    (MvPolynomial.toAddMonoidAlgebraRingEquiv R σ).symm p = p := rfl

namespace AddMonoidAlgebra

/-- Over a commutative semiring $R$, `finsuppRenameRingHom` agrees with `MvPolynomial.rename`. -/
theorem finsuppRenameRingHom_eq_rename {R τ σ : Type*} [CommSemiring R] (i : τ → σ)
    (p : MvPolynomial τ R) : finsuppRenameRingHom R i p = MvPolynomial.rename i p := by
  induction p using MvPolynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | monomial m r => rw [MvPolynomial.rename_monomial]; exact finsuppRenameRingHom_single i m r

/-- Over a commutative semiring $R$, `finsuppKillComplRingHom` agrees with
`MvPolynomial.killCompl`. -/
theorem finsuppKillComplRingHom_eq_killCompl {R τ σ : Type*} [CommSemiring R] {i : τ → σ}
    (hi : Function.Injective i) (p : MvPolynomial σ R) :
    finsuppKillComplRingHom R hi p = MvPolynomial.killCompl hi p := by
  induction p using MvPolynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | monomial m r =>
    by_cases hm : (m.support : Set σ) ⊆ Set.range i
    · rw [MvPolynomial.killCompl_monomial_eq_monomial_comapDomain_of_subset hi r hm]
      exact finsuppKillComplRingHom_single_of_support_subset hi hm r
    · rw [MvPolynomial.killCompl_monomial_eq_zero_of_not_subset hi r hm]
      exact finsuppKillComplRingHom_single_of_not_support_subset hi hm r

/-- Over a commutative semiring $R$, `finsuppOptionEquivLeft` agrees with
`MvPolynomial.optionEquivLeft`. -/
theorem finsuppOptionEquivLeft_eq_optionEquivLeft {R σ : Type*} [CommSemiring R]
    (p : MvPolynomial (Option σ) R) :
    finsuppOptionEquivLeft R σ p = MvPolynomial.optionEquivLeft R σ p := by
  induction p using MvPolynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | monomial m r =>
    rw [MvPolynomial.optionEquivLeft_monomial]; exact finsuppOptionEquivLeft_single m r

end AddMonoidAlgebra
end CommutativeMvPolynomialBridge
