module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.NumberTheory.MulChar.Duality
public import TauCeti.NumberTheory.MulChar.Basic
public import TauCeti.NumberTheory.MulChar.Lemmas
public import TauCeti.NumberTheory.MulChar.Real

import TauCeti.LinearAlgebra.LinearIndependent.MonoidHom

/-!
# Transport, External Products, Parity, and Dedekind Independence of Multiplicative Characters

Foundational Layer 3 theory for multiplicative characters `MulChar M R` from commutative monoids
into commutative monoids with zero and commutative rings, building directly upon
`Mathlib.NumberTheory.MulChar.{Basic,Lemmas,Duality}`,
`TauCeti.NumberTheory.MulChar.{Basic,Lemmas,Real}`, and
`TauCeti.LinearAlgebra.LinearIndependent.MonoidHom`:

1. **Unit-reflecting domain pullback and multiplicative equivalences**:
   pulling back `χ : MulChar N R` along a unit-reflecting monoid homomorphism `f : M →* N`
   (`[IsLocalHom f]`) produces `MulChar.compLocal`, bundled as `MulChar.compLocalMonoidHom`,
   preserving character operations, unit homomorphisms, quadraticity, coefficient post-composition,
   and character order when `Units.map f` is surjective. Along a multiplicative equivalence
   `e : M ≃* N`, covariant transport gives `MulChar.congrMulEquiv : MulChar M R ≃* MulChar N R`.
   The non-unit obstruction witness `MulChar.not_exists_mulChar_comp_intCast_rat` shows that
   unit reflection cannot be omitted (`ℤ → ℚ` at `n = 2`).
2. **External tensor products on binary and finite products of monoids**:
   `MulChar.prod`, `MulChar.prodFst`, and `MulChar.prodSnd` assemble into the computable
   multiplicative equivalence `MulChar.prodMulEquiv : (MulChar M₁ R × MulChar M₂ R) ≃*
   MulChar (M₁ × M₂) R` with order formula `MulChar.orderOf_prod`. Over finite indexed families
   `M : ι → Type*`, `MulChar.pi` and coordinate extraction `MulChar.piEval` assemble into
   `MulChar.piMulEquiv : (∀ i, MulChar (M i) R) ≃* MulChar (∀ i, M i) R`.
3. **Even and odd multiplicative characters and parity structure**:
   over a commutative monoid `M` with `[HasDistribNeg M]`, `MulChar.IsEven` (`χ (-1) = 1`) and
   `MulChar.IsOdd` (`χ (-1) = -1`) satisfy sign-group closure laws, dichotomy over reduced
   commutative rings (`MulChar.isEven_or_isOdd`), disjointness away from characteristic two
   (`MulChar.not_isEven_and_isOdd`, `MulChar.isOdd_iff_not_isEven`), the subgroup
   `MulChar.evenSubgroup M R`, the explicit coset bijection `MulChar.evenEquivOddOfIsOdd`, index
   `2` (`MulChar.index_evenSubgroup_of_isOdd`), and `2 * Nat.card (evenSubgroup M R) =
   Nat.card (MulChar M R)` (`MulChar.two_mul_natCard_evenSubgroup`), together with `[Nontrivial]`
   witnesses on `ZMod 3` and `ZMod 5`.
4. **Dedekind linear independence of multiplicative characters**:
   over an integral domain `R`, distinct multiplicative characters `MulChar M R` are `R`-linearly
   independent both as functions `M → R` (`MulChar.linearIndependent_mulChar`) and on `Mˣ → R`
   (`MulChar.linearIndependent_mulChar_units`), yielding the unit-group cardinality bound
   `MulChar.natCard_mulChar_le_units` (`Nat.card (MulChar M R) ≤ Nat.card Mˣ` without requiring `M`
   to be finite, witnessed on `MulChar ℤ ℤ`), finite-set sum determination
   (`MulChar.finset_eq_of_forall_sum_apply_eq`, `MulChar.finset_eq_of_forall_unit_sum_apply_eq`),
   and unordered pair determination (`MulChar.eq_and_eq_or_eq_and_eq_of_add_eq_add`).

## Main declarations

- `MonoidHom.instIsLocalHomId`, `MulEquiv.instIsLocalHomToMonoidHom`: `IsLocalHom` instances for
  identity monoid homomorphisms and `MulEquiv.toMonoidHom`.
- `MulChar.compLocal`, `MulChar.compLocalMonoidHom`, `MulChar.congrMulEquiv`,
  `MulChar.not_exists_mulChar_comp_intCast_rat`: unit-reflecting domain pullback, multiplicative
  congruence equivalence, order preservation, and sharpness counterexample.
- `MulChar.prod`, `MulChar.prodFst`, `MulChar.prodSnd`, `MulChar.prodMulEquiv`,
  `MulChar.orderOf_prod`, `MulChar.pi`, `MulChar.piEval`, `MulChar.piMulEquiv`: binary and finite
  indexed external tensor products of multiplicative characters.
- `MulChar.IsEven`, `MulChar.IsOdd`, `MulChar.evenSubgroup`, `MulChar.evenEquivOddOfIsOdd`,
  `MulChar.index_evenSubgroup_of_isOdd`, `MulChar.two_mul_natCard_evenSubgroup`,
  `MulChar.isOdd_quadraticChar_zmod_three`, `MulChar.exists_isOdd_and_not_isEven_zmod_three`,
  `MulChar.exists_ne_one_and_isEven_and_not_isOdd_zmod_five`: parity predicates, subgroup, coset
  bijection, index and cardinality formulas, and finite-field witnesses.
- `MulChar.toMonoidHom_injective`, `MulChar.linearIndependent_mulChar`,
  `MulChar.linearIndependent_mulChar_units`, `MulChar.natCard_mulChar_le_units`,
  `MulChar.natCard_mulChar_int_int`, `MulChar.finset_eq_of_forall_sum_apply_eq`,
  `MulChar.finset_eq_of_forall_unit_sum_apply_eq`,
  `MulChar.eq_and_eq_or_eq_and_eq_of_add_eq_add`: Dedekind linear independence, unit-cardinality
  bound, infinite-domain witness, and sum-determination theorems.
-/

public section

namespace MonoidHom

/-- The identity monoid homomorphism on a monoid `M` reflects units. -/
instance instIsLocalHomId {M : Type*} [Monoid M] : IsLocalHom (MonoidHom.id M) where
  map_nonunit _ h := h

end MonoidHom

namespace MulEquiv

/-- The underlying monoid homomorphism `e.toMonoidHom` of a multiplicative equivalence `e : M ≃* N`
reflects units. -/
instance instIsLocalHomToMonoidHom {M N : Type*} [Monoid M] [Monoid N] (e : M ≃* N) :
    IsLocalHom e.toMonoidHom where
  map_nonunit _ h := (MulEquiv.isUnit_map e).mp h

end MulEquiv

namespace MulChar

/-! ### 1. Unit-reflecting domain pullback and multiplicative equivalences -/

section CompLocal

variable {L M N R : Type*} [CommMonoid L] [CommMonoid M] [CommMonoid N] [CommMonoidWithZero R]

/-- Pullback $\chi \circ f$ of a multiplicative character $\chi : N \to R$ along a unit-reflecting
monoid homomorphism $f : M \to^* N$ (`[IsLocalHom f]`). Because $f(x) \in N^\times$ implies
$x \in M^\times$, non-units of $M$ map to non-units of $N$ and hence vanish under $\chi \circ f$. -/
def compLocal (χ : MulChar N R) (f : M →* N) [IsLocalHom f] : MulChar M R where
  toFun x := χ (f x)
  map_one' := by rw [map_one, MulChar.map_one]
  map_mul' x y := by rw [map_mul, map_mul]
  map_nonunit' x hx := χ.map_nonunit (mt (isUnit_map_iff f x).mp hx)

/-- Defining function coercion of `MulChar.compLocal`. -/
theorem compLocal_def (χ : MulChar N R) (f : M →* N) [IsLocalHom f] :
    (χ.compLocal f : M → R) = fun x ↦ χ (f x) := by rfl

/-- Pointwise evaluation of `MulChar.compLocal`: `(χ.compLocal f) x = χ (f x)`. -/
@[simp, grind =]
theorem compLocal_apply (χ : MulChar N R) (f : M →* N) [IsLocalHom f] (x : M) :
    χ.compLocal f x = χ (f x) := by rfl

/-- Pulling back a multiplicative character along `MonoidHom.id M` is the identity. -/
@[simp]
theorem compLocal_id (χ : MulChar M R) : χ.compLocal (MonoidHom.id M) = χ := by
  ext u
  rfl

/-- Contravariant associativity $(\chi \circ (g \circ f)) = (\chi \circ g) \circ f$ of
`MulChar.compLocal` along composable unit-reflecting monoid homomorphisms. -/
theorem compLocal_comp (χ : MulChar N R) (g : M →* N) (f : L →* M)
    [IsLocalHom g] [IsLocalHom f] :
    χ.compLocal (g.comp f) = (χ.compLocal g).compLocal f := by
  ext u
  rfl

/-- Pulling back the trivial multiplicative character along a unit-reflecting homomorphism yields
the trivial character. -/
@[simp]
theorem one_compLocal (f : M →* N) [IsLocalHom f] :
    (1 : MulChar N R).compLocal f = 1 := by
  ext u
  rw [compLocal_apply, one_apply (u.isUnit.map f), one_apply_coe]

/-- `MulChar.compLocal` preserves pointwise products of multiplicative characters. -/
@[simp]
theorem mul_compLocal (χ ψ : MulChar N R) (f : M →* N) [IsLocalHom f] :
    (χ * ψ).compLocal f = χ.compLocal f * ψ.compLocal f := by
  ext u
  simp only [compLocal_apply, mul_apply]

/-- `MulChar.compLocal` commutes with inversion of multiplicative characters. -/
@[simp]
theorem inv_compLocal (χ : MulChar N R) (f : M →* N) [IsLocalHom f] :
    χ⁻¹.compLocal f = (χ.compLocal f)⁻¹ := by
  ext u
  simp only [compLocal_apply, inv_apply_eq_inv]

/-- `MulChar.compLocal` commutes with natural powers of multiplicative characters. -/
@[simp]
theorem pow_compLocal (χ : MulChar N R) (f : M →* N) [IsLocalHom f] (n : ℕ) :
    (χ ^ n).compLocal f = χ.compLocal f ^ n := by
  ext u
  rw [compLocal_apply, pow_apply_coe, ← Units.coe_map f u, pow_apply_coe, Units.coe_map,
    compLocal_apply]

variable (R) in
/-- Bundled monoid homomorphism $\mathrm{MulChar}(N, R) \to^* \mathrm{MulChar}(M, R)$ pulling back
multiplicative characters along a unit-reflecting monoid homomorphism $f : M \to^* N$. -/
noncomputable def compLocalMonoidHom (f : M →* N) [IsLocalHom f] :
    MulChar N R →* MulChar M R where
  toFun χ := χ.compLocal f
  map_one' := one_compLocal f
  map_mul' χ ψ := mul_compLocal χ ψ f

variable (R) in
/-- Defining function coercion of `MulChar.compLocalMonoidHom`. -/
theorem compLocalMonoidHom_def (f : M →* N) [IsLocalHom f] :
    (compLocalMonoidHom R f : MulChar N R → MulChar M R) = fun χ ↦ χ.compLocal f := by rfl

/-- Evaluation of `MulChar.compLocalMonoidHom R f` at `χ` is `χ.compLocal f`. -/
@[simp, grind =]
theorem compLocalMonoidHom_apply (f : M →* N) [IsLocalHom f] (χ : MulChar N R) :
    compLocalMonoidHom R f χ = χ.compLocal f := by rfl

/-- Integer-power compatibility $(\chi^n) \circ f = (\chi \circ f)^n$ for `MulChar.compLocal`. -/
theorem zpow_compLocal (χ : MulChar N R) (f : M →* N) [IsLocalHom f] (n : ℤ) :
    (χ ^ n).compLocal f = χ.compLocal f ^ n :=
  (compLocalMonoidHom R f).map_zpow χ n

/-- Compatibility of `MulChar.compLocal` with restriction to unit groups:
$\mathrm{toUnitHom}(\chi \circ f) = \mathrm{toUnitHom}(\chi) \circ f^\times$. -/
theorem toUnitHom_compLocal (χ : MulChar N R) (f : M →* N) [IsLocalHom f] :
    (χ.compLocal f).toUnitHom = χ.toUnitHom.comp (Units.map f) := by
  ext u
  rfl

/-- When the induced map on units $f^\times : M^\times \to^* N^\times$ is surjective, pullback
along $f$ is injective on multiplicative characters. -/
theorem injective_compLocal_of_units_surjective {f : M →* N} [IsLocalHom f]
    (hf : Function.Surjective (Units.map f)) :
    Function.Injective (compLocalMonoidHom R f) := by
  intro χ ψ h
  ext v
  obtain ⟨u, rfl⟩ := hf v
  exact MulChar.ext_iff.mp h u

/-- When the induced map on units $f^\times : M^\times \to^* N^\times$ is surjective, pullback
along $f$ preserves multiplicative character order. -/
theorem orderOf_compLocal_of_units_surjective {f : M →* N} [IsLocalHom f]
    (hf : Function.Surjective (Units.map f)) (χ : MulChar N R) :
    orderOf (χ.compLocal f) = orderOf χ :=
  orderOf_injective (compLocalMonoidHom R f) (injective_compLocal_of_units_surjective hf) χ

end CompLocal

section CompLocalRing

variable {M N R S : Type*} [CommMonoid M] [CommMonoid N] [CommRing R] [CommRing S]

/-- Pulling back a quadratic multiplicative character along a unit-reflecting monoid homomorphism
produces a quadratic multiplicative character. -/
theorem IsQuadratic.compLocal {χ : MulChar N R} (hχ : χ.IsQuadratic) (f : M →* N) [IsLocalHom f] :
    (χ.compLocal f).IsQuadratic :=
  fun x ↦ hχ (f x)

/-- When the induced map on units $f^\times : M^\times \to^* N^\times$ is surjective, pullback
along a unit-reflecting homomorphism $f$ preserves and reflects quadraticity. -/
theorem isQuadratic_compLocal_iff_of_units_surjective {f : M →* N} [IsLocalHom f]
    (hf : Function.Surjective (Units.map f)) (χ : MulChar N R) :
    (χ.compLocal f).IsQuadratic ↔ χ.IsQuadratic := by
  refine ⟨fun h y ↦ ?_, fun h ↦ h.compLocal f⟩
  by_cases hy : IsUnit y
  · obtain ⟨u, hu⟩ := hf hy.unit
    have hfu : f (u : M) = y := (congrArg Units.val hu).trans hy.unit_spec
    exact hfu ▸ h (u : M)
  · exact Or.inl (χ.map_nonunit hy)

/-- Domain pullback via `MulChar.compLocal` commutes with target post-composition via
`MulChar.ringHomComp`. -/
theorem compLocal_ringHomComp (χ : MulChar N R) (f : M →* N) [IsLocalHom f] (g : R →+* S) :
    (χ.ringHomComp g).compLocal f = (χ.compLocal f).ringHomComp g := by
  ext u
  rfl

end CompLocalRing

section CongrMulEquiv

variable {L M N : Type*} [CommMonoid L] [CommMonoid M] [CommMonoid N]

/-- Covariant multiplicative equivalence $\mathrm{MulChar}(M, R) \simeq^* \mathrm{MulChar}(N, R)$
induced by a multiplicative equivalence $e : M \simeq^* N$, sending $\chi \mapsto \chi \circ e^{-1}$
with inverse $\psi \mapsto \psi \circ e$. -/
def congrMulEquiv (e : M ≃* N) (R : Type*) [CommMonoidWithZero R] :
    MulChar M R ≃* MulChar N R where
  toFun χ := χ.compLocal e.symm.toMonoidHom
  invFun ψ := ψ.compLocal e.toMonoidHom
  left_inv χ := by ext u; simp
  right_inv ψ := by ext v; simp
  map_mul' χ₁ χ₂ := mul_compLocal χ₁ χ₂ e.symm.toMonoidHom

/-- Defining function coercion of `MulChar.congrMulEquiv`. -/
theorem congrMulEquiv_def (e : M ≃* N) (R : Type*) [CommMonoidWithZero R] :
    (congrMulEquiv e R : MulChar M R → MulChar N R) =
      fun χ ↦ χ.compLocal e.symm.toMonoidHom := by rfl

section CongrMulEquivLemmas

variable {R : Type*} [CommMonoidWithZero R]

/-- Pointwise evaluation of `MulChar.congrMulEquiv e R χ` at `y : N` is `χ (e.symm y)`. -/
@[simp, grind =]
theorem congrMulEquiv_apply (e : M ≃* N) (χ : MulChar M R) (y : N) :
    congrMulEquiv e R χ y = χ (e.symm y) := by rfl

/-- Pointwise evaluation of `(MulChar.congrMulEquiv e R).symm ψ` at `x : M` is `ψ (e x)`. -/
@[simp, grind =]
theorem congrMulEquiv_symm_apply (e : M ≃* N) (ψ : MulChar N R) (x : M) :
    (congrMulEquiv e R).symm ψ x = ψ (e x) := by rfl

/-- Transporting multiplicative characters along `MulEquiv.refl M` is the identity equivalence. -/
@[simp]
theorem congrMulEquiv_refl : congrMulEquiv (MulEquiv.refl M) R = MulEquiv.refl (MulChar M R) := by
  ext χ u
  rfl

/-- Covariant functoriality `congrMulEquiv (e₁.trans e₂) R = (congrMulEquiv e₁ R).trans
(congrMulEquiv e₂ R)` along composite multiplicative equivalences. -/
theorem congrMulEquiv_trans (e₁ : L ≃* M) (e₂ : M ≃* N) :
    congrMulEquiv (e₁.trans e₂) R = (congrMulEquiv e₁ R).trans (congrMulEquiv e₂ R) := by
  ext χ w
  rfl

/-- Transport along a multiplicative equivalence preserves character order. -/
theorem orderOf_congrMulEquiv (e : M ≃* N) (χ : MulChar M R) :
    orderOf (congrMulEquiv e R χ) = orderOf χ :=
  (congrMulEquiv e R).orderOf_eq χ

end CongrMulEquivLemmas

/-- Transport along a multiplicative equivalence preserves quadraticity in both directions. -/
@[simp]
theorem isQuadratic_congrMulEquiv_iff {S : Type*} [CommRing S] (e : M ≃* N) (χ : MulChar M S) :
    (congrMulEquiv e S χ).IsQuadratic ↔ χ.IsQuadratic :=
  ⟨fun h x ↦ by simpa using h (e x), fun h y ↦ h (e.symm y)⟩

/-- **Sharpness of `IsLocalHom` for multiplicative character pullback**: precomposing the trivial
character `1 : MulChar ℚ ℚ` with the non-unit-reflecting cast homomorphism `ℤ →+* ℚ` does not
yield a multiplicative character `MulChar ℤ ℚ`, since `2 : ℤ` is a non-unit in `ℤ` whose image
`(2 : ℚ)` is a unit in `ℚ`. -/
theorem not_exists_mulChar_comp_intCast_rat :
    ¬ ∃ χ : MulChar ℤ ℚ, ∀ n : ℤ, χ n = (1 : MulChar ℚ ℚ) (n : ℚ) := by
  rintro ⟨χ, hχ⟩
  have h2not : ¬ IsUnit (2 : ℤ) := by
    rintro ⟨u, hu⟩
    rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num at hu
  have h2unit : IsUnit (2 : ℚ) := isUnit_iff_ne_zero.mpr (by norm_num)
  have h0 : χ 2 = 0 := χ.map_nonunit h2not
  have h1 : χ 2 = 1 := by simpa [one_apply h2unit] using hχ 2
  exact zero_ne_one (h0.symm.trans h1)

end CongrMulEquiv

/-! ### 2. External tensor products on binary and finite products of monoids -/

section Prod

variable {M₁ M₂ R : Type*} [CommMonoid M₁] [CommMonoid M₂] [CommMonoidWithZero R]

/-- External product $\chi_1 \boxtimes \chi_2 : M_1 \times M_2 \to R$ of two multiplicative
characters $\chi_1 : M_1 \to R$ and $\chi_2 : M_2 \to R$, sending $(x_1, x_2) \mapsto
\chi_1(x_1)\,\chi_2(x_2)$. -/
def prod (χ₁ : MulChar M₁ R) (χ₂ : MulChar M₂ R) : MulChar (M₁ × M₂) R where
  toFun x := χ₁ x.1 * χ₂ x.2
  map_one' := by simp only [Prod.fst_one, Prod.snd_one, MulChar.map_one, mul_one]
  map_mul' x y := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
    rw [mul_assoc, ← mul_assoc (χ₁ y.1), mul_comm (χ₁ y.1), mul_assoc, ← mul_assoc]
  map_nonunit' x hx := by
    rw [Prod.isUnit_iff, not_and_or] at hx
    rcases hx with h₁ | h₂
    · rw [χ₁.map_nonunit h₁, zero_mul]
    · rw [χ₂.map_nonunit h₂, mul_zero]

/-- Defining function coercion of `MulChar.prod`. -/
theorem prod_def (χ₁ : MulChar M₁ R) (χ₂ : MulChar M₂ R) :
    (χ₁.prod χ₂ : M₁ × M₂ → R) = fun x ↦ χ₁ x.1 * χ₂ x.2 := by rfl

/-- Pointwise evaluation of `MulChar.prod`: `(χ₁.prod χ₂) x = χ₁ x.1 * χ₂ x.2`. -/
@[simp, grind =]
theorem prod_apply (χ₁ : MulChar M₁ R) (χ₂ : MulChar M₂ R) (x : M₁ × M₂) :
    χ₁.prod χ₂ x = χ₁ x.1 * χ₂ x.2 := by rfl

/-- The external product of two trivial multiplicative characters is trivial. -/
@[simp]
theorem prod_one_one : (1 : MulChar M₁ R).prod (1 : MulChar M₂ R) = 1 := by
  ext u
  obtain ⟨hu₁, hu₂⟩ := Prod.isUnit_iff.mp u.isUnit
  rw [prod_apply, one_apply hu₁, one_apply hu₂, mul_one, one_apply_coe]

/-- Multiplicativity $(\chi_1 \psi_1) \boxtimes (\chi_2 \psi_2) =
(\chi_1 \boxtimes \chi_2)\,(\psi_1 \boxtimes \psi_2)$ of `MulChar.prod`. -/
theorem prod_mul_prod (χ₁ ψ₁ : MulChar M₁ R) (χ₂ ψ₂ : MulChar M₂ R) :
    (χ₁ * ψ₁).prod (χ₂ * ψ₂) = χ₁.prod χ₂ * ψ₁.prod ψ₂ := by
  ext u
  simp only [prod_apply, mul_apply]
  rw [mul_assoc, ← mul_assoc (ψ₁ u.val.1), mul_comm (ψ₁ u.val.1), mul_assoc, ← mul_assoc]

/-- Inversion $(\chi_1 \boxtimes \chi_2)^{-1} = \chi_1^{-1} \boxtimes \chi_2^{-1}$ for
`MulChar.prod`. -/
theorem prod_inv (χ₁ : MulChar M₁ R) (χ₂ : MulChar M₂ R) :
    (χ₁.prod χ₂)⁻¹ = χ₁⁻¹.prod χ₂⁻¹ := by
  apply mul_left_cancel (a := χ₁.prod χ₂)
  rw [mul_inv_cancel, ← prod_mul_prod, mul_inv_cancel, mul_inv_cancel, prod_one_one]

/-- Natural-power compatibility $(\chi_1 \boxtimes \chi_2)^n = \chi_1^n \boxtimes \chi_2^n$ for
`MulChar.prod`. -/
theorem prod_pow (χ₁ : MulChar M₁ R) (χ₂ : MulChar M₂ R) (n : ℕ) :
    (χ₁.prod χ₂) ^ n = (χ₁ ^ n).prod (χ₂ ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_zero, prod_one_one]
  | succ n ih => rw [pow_succ, pow_succ, pow_succ, ih, prod_mul_prod]

/-- Restriction of `MulChar.prod` to `(M₁ × M₂)ˣ` via `MulEquiv.prodUnits`. -/
theorem toUnitHom_prod (χ₁ : MulChar M₁ R) (χ₂ : MulChar M₂ R) :
    (χ₁.prod χ₂).toUnitHom =
      ((χ₁.toUnitHom.comp (MonoidHom.fst M₁ˣ M₂ˣ)) *
        (χ₂.toUnitHom.comp (MonoidHom.snd M₁ˣ M₂ˣ))).comp MulEquiv.prodUnits.toMonoidHom := by
  ext u
  rfl

/-- First-factor projection $\chi \mapsto (a \mapsto \chi(a, 1))$ of a multiplicative character
$\chi : M_1 \times M_2 \to R$. -/
def prodFst (χ : MulChar (M₁ × M₂) R) : MulChar M₁ R where
  toFun a := χ (a, 1)
  map_one' := by rw [← Prod.one_eq_mk, MulChar.map_one]
  map_mul' a b := by
    have h : ((a * b, (1 : M₂)) : M₁ × M₂) = (a, 1) * (b, 1) := by ext <;> simp
    rw [h, map_mul]
  map_nonunit' a ha := χ.map_nonunit (by rw [Prod.isUnit_iff]; exact fun h ↦ ha h.1)

/-- Defining function coercion of `MulChar.prodFst`. -/
theorem prodFst_def (χ : MulChar (M₁ × M₂) R) :
    (χ.prodFst : M₁ → R) = fun a ↦ χ (a, 1) := by rfl

/-- Pointwise evaluation of `MulChar.prodFst`: `χ.prodFst a = χ (a, 1)`. -/
@[simp, grind =]
theorem prodFst_apply (χ : MulChar (M₁ × M₂) R) (a : M₁) :
    χ.prodFst a = χ (a, 1) := by rfl

/-- Second-factor projection $\chi \mapsto (b \mapsto \chi(1, b))$ of a multiplicative character
$\chi : M_1 \times M_2 \to R$. -/
def prodSnd (χ : MulChar (M₁ × M₂) R) : MulChar M₂ R where
  toFun b := χ (1, b)
  map_one' := by rw [← Prod.one_eq_mk, MulChar.map_one]
  map_mul' a b := by
    have h : (((1 : M₁), a * b) : M₁ × M₂) = (1, a) * (1, b) := by ext <;> simp
    rw [h, map_mul]
  map_nonunit' b hb := χ.map_nonunit (by rw [Prod.isUnit_iff]; exact fun h ↦ hb h.2)

/-- Defining function coercion of `MulChar.prodSnd`. -/
theorem prodSnd_def (χ : MulChar (M₁ × M₂) R) :
    (χ.prodSnd : M₂ → R) = fun b ↦ χ (1, b) := by rfl

/-- Pointwise evaluation of `MulChar.prodSnd`: `χ.prodSnd b = χ (1, b)`. -/
@[simp, grind =]
theorem prodSnd_apply (χ : MulChar (M₁ × M₂) R) (b : M₂) :
    χ.prodSnd b = χ (1, b) := by rfl

/-- Every character `χ : MulChar (M₁ × M₂) R` factors as `χ.prodFst.prod χ.prodSnd`. -/
@[simp]
theorem prodFst_prod_prodSnd (χ : MulChar (M₁ × M₂) R) :
    χ.prodFst.prod χ.prodSnd = χ := by
  ext u
  have heq : ((u.val.1, (1 : M₂)) : M₁ × M₂) * (1, u.val.2) = u.val := by ext <;> simp
  rw [prod_apply, prodFst_apply, prodSnd_apply, ← map_mul, heq]

/-- First-factor projection recovers `χ₁` from the external product `χ₁.prod χ₂`. -/
@[simp]
theorem prodFst_prod (χ₁ : MulChar M₁ R) (χ₂ : MulChar M₂ R) :
    (χ₁.prod χ₂).prodFst = χ₁ := by
  ext u
  rw [prodFst_apply, prod_apply, MulChar.map_one, mul_one]

/-- Second-factor projection recovers `χ₂` from the external product `χ₁.prod χ₂`. -/
@[simp]
theorem prodSnd_prod (χ₁ : MulChar M₁ R) (χ₂ : MulChar M₂ R) :
    (χ₁.prod χ₂).prodSnd = χ₂ := by
  ext u
  rw [prodSnd_apply, prod_apply, MulChar.map_one, one_mul]

/-- Computable multiplicative equivalence
$(\mathrm{MulChar}(M_1, R) \times \mathrm{MulChar}(M_2, R)) \simeq^*
\mathrm{MulChar}(M_1 \times M_2, R)$ given by external tensor product `MulChar.prod` and inverse
`(prodFst, prodSnd)`. -/
def prodMulEquiv : (MulChar M₁ R × MulChar M₂ R) ≃* MulChar (M₁ × M₂) R where
  toFun p := p.1.prod p.2
  invFun χ := (χ.prodFst, χ.prodSnd)
  left_inv p := Prod.ext (prodFst_prod p.1 p.2) (prodSnd_prod p.1 p.2)
  right_inv := prodFst_prod_prodSnd
  map_mul' p q := prod_mul_prod p.1 q.1 p.2 q.2

/-- Defining function coercion of `MulChar.prodMulEquiv`. -/
theorem prodMulEquiv_def :
    (prodMulEquiv : MulChar M₁ R × MulChar M₂ R → MulChar (M₁ × M₂) R) =
      fun p ↦ p.1.prod p.2 := by rfl

/-- Evaluation of `MulChar.prodMulEquiv` on a pair `p` is `p.1.prod p.2`. -/
@[simp, grind =]
theorem prodMulEquiv_apply (p : MulChar M₁ R × MulChar M₂ R) :
    prodMulEquiv p = p.1.prod p.2 := by rfl

/-- Evaluation of `MulChar.prodMulEquiv.symm` on `χ` is `(χ.prodFst, χ.prodSnd)`. -/
@[simp, grind =]
theorem prodMulEquiv_symm_apply (χ : MulChar (M₁ × M₂) R) :
    prodMulEquiv.symm χ = (χ.prodFst, χ.prodSnd) := by rfl

/-- The order of an external product character $\chi_1 \boxtimes \chi_2$ equals
$\mathrm{lcm}(\mathrm{orderOf}(\chi_1), \mathrm{orderOf}(\chi_2))$. -/
theorem orderOf_prod (χ₁ : MulChar M₁ R) (χ₂ : MulChar M₂ R) :
    orderOf (χ₁.prod χ₂) = Nat.lcm (orderOf χ₁) (orderOf χ₂) := by
  rw [← prodMulEquiv_apply (χ₁, χ₂), MulEquiv.orderOf_eq, Prod.orderOf]

end Prod

section ProdRingHomComp

variable {M₁ M₂ R S : Type*} [CommMonoid M₁] [CommMonoid M₂] [CommRing R] [CommRing S]

/-- Target ring homomorphism post-composition distributes over `MulChar.prod`. -/
theorem ringHomComp_prod (χ₁ : MulChar M₁ R) (χ₂ : MulChar M₂ R) (f : R →+* S) :
    (χ₁.prod χ₂).ringHomComp f = (χ₁.ringHomComp f).prod (χ₂.ringHomComp f) := by
  ext u
  simp only [ringHomComp_apply, prod_apply, map_mul]

end ProdRingHomComp

section PiEval

variable {ι R : Type*} {M : ι → Type*} [∀ i, CommMonoid (M i)] [CommMonoidWithZero R]

/-- Coordinate component $\Psi_i : M_i \to R$ of a multiplicative character
$\Psi : (\prod_{j \in \iota} M_j) \to R$, defined by evaluating $\Psi$ along the $i$-th coordinate
section $a \mapsto \mathrm{update}(1, i, a)$. -/
noncomputable def piEval (Ψ : MulChar (∀ i, M i) R) (i : ι) : MulChar (M i) R where
  toFun := by
    classical
    exact fun a ↦ Ψ (Function.update 1 i a)
  map_one' := by
    classical
    have h1 : Function.update (1 : ∀ j, M j) i 1 = 1 := by
      ext j; by_cases hj : j = i <;> simp [hj]
    change Ψ (Function.update (1 : ∀ j, M j) i 1) = 1
    rw [h1, MulChar.map_one]
  map_mul' a b := by
    classical
    have hmul : Function.update (1 : ∀ j, M j) i (a * b) =
        Function.update (1 : ∀ j, M j) i a * Function.update (1 : ∀ j, M j) i b := by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    change Ψ (Function.update (1 : ∀ j, M j) i (a * b)) =
      Ψ (Function.update (1 : ∀ j, M j) i a) * Ψ (Function.update (1 : ∀ j, M j) i b)
    rw [hmul, map_mul]
  map_nonunit' a ha := by
    classical
    change Ψ (Function.update (1 : ∀ j, M j) i a) = 0
    refine Ψ.map_nonunit fun hu ↦ ha ?_
    simpa using Pi.isUnit_iff.mp hu i

/-- Defining function coercion of `MulChar.piEval` when `ι` has decidable equality. -/
theorem piEval_def [DecidableEq ι] (Ψ : MulChar (∀ i, M i) R) (i : ι) :
    (piEval Ψ i : M i → R) = fun a ↦ Ψ (Function.update 1 i a) := by
  ext a
  change Ψ (@Function.update ι M (Classical.decEq ι) 1 i a) = Ψ (Function.update 1 i a)
  congr 1
  ext j
  by_cases hj : j = i <;> simp [Function.update, hj]

/-- Pointwise evaluation of `MulChar.piEval`: `piEval Ψ i a = Ψ (Function.update 1 i a)`. -/
@[simp, grind =]
theorem piEval_apply [DecidableEq ι] (Ψ : MulChar (∀ i, M i) R) (i : ι) (a : M i) :
    piEval Ψ i a = Ψ (Function.update 1 i a) :=
  congrFun (piEval_def Ψ i) a

end PiEval

section Pi

variable {ι R : Type*} [Fintype ι] {M : ι → Type*} [∀ i, CommMonoid (M i)]
  [CommMonoidWithZero R]

/-- Finite indexed external product $\bigboxtimes_{i \in \iota} \chi_i : (\prod_{i \in \iota} M_i)
\to R$ of a family of multiplicative characters $\chi_i : M_i \to R$, sending
$x \mapsto \prod_{i \in \iota} \chi_i(x_i)$. -/
def pi (χ : ∀ i, MulChar (M i) R) : MulChar (∀ i, M i) R where
  toFun x := ∏ i, χ i (x i)
  map_one' := by simp only [Pi.one_apply, MulChar.map_one, Finset.prod_const_one]
  map_mul' x y := by simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib]
  map_nonunit' x hx := by
    rw [Pi.isUnit_iff, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    exact Finset.prod_eq_zero (Finset.mem_univ i) ((χ i).map_nonunit hi)

/-- Defining function coercion of `MulChar.pi`. -/
theorem pi_def (χ : ∀ i, MulChar (M i) R) :
    (pi χ : (∀ i, M i) → R) = fun x ↦ ∏ i, χ i (x i) := by rfl

/-- Pointwise evaluation of `MulChar.pi`: `pi χ x = ∏ i, χ i (x i)`. -/
@[simp, grind =]
theorem pi_apply (χ : ∀ i, MulChar (M i) R) (x : ∀ i, M i) :
    pi χ x = ∏ i, χ i (x i) := by rfl

/-- The external product of trivial multiplicative characters is trivial. -/
@[simp]
theorem pi_one : pi (1 : ∀ i, MulChar (M i) R) = 1 := by
  ext u
  rw [pi_apply, one_apply_coe]
  exact Finset.prod_eq_one fun i _ ↦ one_apply (Pi.isUnit_iff.mp u.isUnit i)

/-- Pointwise multiplicativity $\bigboxtimes_i (\chi_i \psi_i) =
(\bigboxtimes_i \chi_i)\,(\bigboxtimes_i \psi_i)$ of `MulChar.pi`. -/
theorem pi_mul (χ ψ : ∀ i, MulChar (M i) R) :
    pi (χ * ψ) = pi χ * pi ψ := by
  ext u
  simp only [pi_apply, Pi.mul_apply, mul_apply, Finset.prod_mul_distrib]

/-- Coordinate extraction recovers `χ i` from the indexed external product `MulChar.pi χ`. -/
@[simp]
theorem piEval_pi (χ : ∀ i, MulChar (M i) R) (i : ι) :
    piEval (pi χ) i = χ i := by
  classical
  ext u
  rw [piEval_apply, pi_apply, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj, MulChar.map_one]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Every multiplicative character on a finite product monoid reconstructs from its coordinates. -/
@[simp]
theorem pi_piEval (Ψ : MulChar (∀ i, M i) R) :
    pi (piEval Ψ) = Ψ := by
  classical
  ext u
  rw [pi_apply]
  have hprod : (∏ i : ι, Function.update (1 : ∀ j, M j) i (u.val i)) = u.val := by
    ext j
    rw [Finset.prod_apply, Finset.prod_eq_single j]
    · simp
    · intro i _ hij
      simp [hij.symm]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  simp_rw [piEval_apply]
  rw [← map_prod, hprod]

/-- Multiplicative equivalence $(\prod_{i \in \iota} \mathrm{MulChar}(M_i, R)) \simeq^*
\mathrm{MulChar}(\prod_{i \in \iota} M_i, R)$ between families of multiplicative characters on a
finite index type and multiplicative characters on the product monoid. -/
noncomputable def piMulEquiv : (∀ i, MulChar (M i) R) ≃* MulChar (∀ i, M i) R where
  toFun := pi
  invFun := piEval
  left_inv χ := funext (piEval_pi χ)
  right_inv := pi_piEval
  map_mul' := pi_mul

/-- Defining function coercion of `MulChar.piMulEquiv`. -/
theorem piMulEquiv_def :
    (piMulEquiv : (∀ i, MulChar (M i) R) → MulChar (∀ i, M i) R) = pi := by rfl

/-- Evaluation of `MulChar.piMulEquiv` on a family `χ` is `MulChar.pi χ`. -/
@[simp, grind =]
theorem piMulEquiv_apply (χ : ∀ i, MulChar (M i) R) :
    piMulEquiv χ = pi χ := by rfl

/-- Evaluation of `MulChar.piMulEquiv.symm` on `Ψ` is `MulChar.piEval Ψ`. -/
@[simp, grind =]
theorem piMulEquiv_symm_apply (Ψ : MulChar (∀ i, M i) R) :
    piMulEquiv.symm Ψ = piEval Ψ := by rfl

end Pi

/-! ### 3. Even and odd multiplicative characters and parity structure -/

section ParityEven

variable {M R : Type*} [CommMonoid M] [HasDistribNeg M] [CommMonoidWithZero R]

/-- A multiplicative character $\chi : M \to R$ on a commutative monoid with distributive negation
is *even* if $\chi(-1) = 1$. -/
def IsEven (χ : MulChar M R) : Prop := χ (-1) = 1

/-- Definitional equality for `MulChar.IsEven`. -/
theorem isEven_def (χ : MulChar M R) : χ.IsEven = (χ (-1) = 1) := by rfl

/-- Characterization of `MulChar.IsEven`: `χ.IsEven ↔ χ (-1) = 1`. -/
@[simp, grind =]
theorem isEven_iff {χ : MulChar M R} : χ.IsEven ↔ χ (-1) = 1 := by rfl

/-- The trivial multiplicative character is even. -/
theorem isEven_one : (1 : MulChar M R).IsEven :=
  one_apply isUnit_one.neg

/-- The product of two even multiplicative characters is even. -/
theorem IsEven.mul {χ ψ : MulChar M R} (hχ : χ.IsEven) (hψ : ψ.IsEven) : (χ * ψ).IsEven := by
  rw [isEven_iff, mul_apply, hχ, hψ, mul_one]

/-- The inverse of an even multiplicative character is even. -/
theorem IsEven.inv {χ : MulChar M R} (hχ : χ.IsEven) : χ⁻¹.IsEven := by
  rw [isEven_iff, inv_apply_eq_inv, hχ, Ring.inverse_one]

/-- Any natural power of an even multiplicative character is even. -/
theorem IsEven.pow {χ : MulChar M R} (hχ : χ.IsEven) (n : ℕ) : (χ ^ n).IsEven := by
  rw [isEven_iff, show (-1 : M) = ((-1 : Mˣ) : M) by simp, pow_apply_coe,
    show ((-1 : Mˣ) : M) = -1 by simp, hχ, one_pow]

/-- Any multiplicative character of odd order is even. -/
theorem IsEven.of_odd_orderOf {χ : MulChar M R} (hodd : Odd (orderOf χ)) : χ.IsEven := by
  rw [isEven_iff, ← hodd.neg_one_pow, map_pow, ← χ.pow_apply' hodd.pos.ne', pow_orderOf_eq_one,
    one_apply isUnit_one.neg]

variable (M R) in
/-- The subgroup of even multiplicative characters in `MulChar M R`. -/
def evenSubgroup : Subgroup (MulChar M R) where
  carrier := {χ | χ.IsEven}
  one_mem' := isEven_one
  mul_mem' hχ hψ := hχ.mul hψ
  inv_mem' hχ := hχ.inv

/-- Membership in `MulChar.evenSubgroup M R` is equivalent to `χ.IsEven`. -/
@[simp, grind =]
theorem mem_evenSubgroup_iff {χ : MulChar M R} : χ ∈ evenSubgroup M R ↔ χ.IsEven := by rfl

end ParityEven

section ParityOdd

variable {M R S : Type*} [CommMonoid M] [HasDistribNeg M] [CommRing R] [CommRing S]

/-- A multiplicative character $\chi : M \to R$ into a commutative ring is *odd* if
$\chi(-1) = -1$. -/
def IsOdd (χ : MulChar M R) : Prop := χ (-1) = -1

/-- Definitional equality for `MulChar.IsOdd`. -/
theorem isOdd_def (χ : MulChar M R) : χ.IsOdd = (χ (-1) = -1) := by rfl

/-- Characterization of `MulChar.IsOdd`: `χ.IsOdd ↔ χ (-1) = -1`. -/
@[simp, grind =]
theorem isOdd_iff {χ : MulChar M R} : χ.IsOdd ↔ χ (-1) = -1 := by rfl

/-- The product of two odd multiplicative characters is even. -/
theorem IsOdd.mul_isOdd {χ ψ : MulChar M R} (hχ : χ.IsOdd) (hψ : ψ.IsOdd) : (χ * ψ).IsEven := by
  rw [isEven_iff, mul_apply, hχ, hψ, neg_one_mul, neg_neg]

/-- The product of an even character and an odd character is odd. -/
theorem IsEven.mul_isOdd {χ ψ : MulChar M R} (hχ : χ.IsEven) (hψ : ψ.IsOdd) : (χ * ψ).IsOdd := by
  rw [isOdd_iff, mul_apply, hχ, hψ, one_mul]

/-- The product of an odd character and an even character is odd. -/
theorem IsOdd.mul_isEven {χ ψ : MulChar M R} (hχ : χ.IsOdd) (hψ : ψ.IsEven) : (χ * ψ).IsOdd := by
  rw [isOdd_iff, mul_apply, hχ, hψ, mul_one]

/-- The inverse of an odd multiplicative character is odd. -/
theorem IsOdd.inv {χ : MulChar M R} (hχ : χ.IsOdd) : χ⁻¹.IsOdd := by
  have hneg : (-1 : R) = ((-1 : Rˣ) : R) := by simp
  rw [isOdd_iff, inv_apply_eq_inv, hχ, hneg, Ring.inverse_unit, inv_neg, inv_one]

/-- An even natural power of an odd multiplicative character is even. -/
theorem IsOdd.pow_even {χ : MulChar M R} (hχ : χ.IsOdd) {n : ℕ} (hn : Even n) : (χ ^ n).IsEven := by
  rw [isEven_iff, show (-1 : M) = ((-1 : Mˣ) : M) by simp, pow_apply_coe,
    show ((-1 : Mˣ) : M) = -1 by simp, hχ, hn.neg_one_pow]

/-- An odd natural power of an odd multiplicative character is odd. -/
theorem IsOdd.pow_odd {χ : MulChar M R} (hχ : χ.IsOdd) {n : ℕ} (hn : Odd n) : (χ ^ n).IsOdd := by
  rw [isOdd_iff, show (-1 : M) = ((-1 : Mˣ) : M) by simp, pow_apply_coe,
    show ((-1 : Mˣ) : M) = -1 by simp, hχ, hn.neg_one_pow]

/-- Post-composition with a ring homomorphism preserves evenness of multiplicative characters. -/
theorem IsEven.ringHomComp {χ : MulChar M R} (hχ : χ.IsEven) (f : R →+* S) :
    (χ.ringHomComp f).IsEven := by
  rw [isEven_iff, ringHomComp_apply, hχ, map_one]

/-- Post-composition with a ring homomorphism preserves oddness of multiplicative characters. -/
theorem IsOdd.ringHomComp {χ : MulChar M R} (hχ : χ.IsOdd) (f : R →+* S) :
    (χ.ringHomComp f).IsOdd := by
  rw [isOdd_iff, ringHomComp_apply, hχ, map_neg, map_one]

/-- When `(2 : R) ≠ 0`, no multiplicative character `χ : MulChar M R` can be simultaneously even
and odd. -/
theorem not_isEven_and_isOdd (h2 : (2 : R) ≠ 0) (χ : MulChar M R) :
    ¬ (χ.IsEven ∧ χ.IsOdd) := by
  rintro ⟨he, ho⟩
  have h1 : (1 : R) = -1 := he.symm.trans ho
  exact h2 (by linear_combination h1)

/-- Explicit coset bijection `{χ : MulChar M R // χ.IsEven} ≃ {χ : MulChar M R // χ.IsOdd}` induced
by left multiplication with a fixed odd character `ψ₀`, when `(2 : R) ≠ 0` so that the even and odd
loci are disjoint (`¬ (χ.IsEven ∧ χ.IsOdd)`). -/
noncomputable def evenEquivOddOfIsOdd (h2 : (2 : R) ≠ 0) {ψ₀ : MulChar M R} (hψ₀ : ψ₀.IsOdd) :
    {χ : MulChar M R // χ.IsEven} ≃ {χ : MulChar M R // χ.IsOdd} where
  toFun χ := ⟨ψ₀ * χ.val, by
    by_cases ho : (ψ₀ * χ.val).IsEven
    · exact False.elim (not_isEven_and_isOdd h2 (ψ₀ * χ.val) ⟨ho, hψ₀.mul_isEven χ.property⟩)
    · exact hψ₀.mul_isEven χ.property⟩
  invFun χ := ⟨ψ₀⁻¹ * χ.val, hψ₀.inv.mul_isOdd χ.property⟩
  left_inv χ := Subtype.ext (inv_mul_cancel_left ψ₀ χ.val)
  right_inv χ := Subtype.ext (mul_inv_cancel_left ψ₀ χ.val)

/-- Defining subtype coercion of `MulChar.evenEquivOddOfIsOdd`. -/
theorem evenEquivOddOfIsOdd_def (h2 : (2 : R) ≠ 0) {ψ₀ : MulChar M R} (hψ₀ : ψ₀.IsOdd)
    (χ : {χ : MulChar M R // χ.IsEven}) :
    evenEquivOddOfIsOdd h2 hψ₀ χ = ⟨ψ₀ * χ.val, hψ₀.mul_isEven χ.property⟩ := by rfl

/-- Underlying character of `MulChar.evenEquivOddOfIsOdd h2 hψ₀ χ` is `ψ₀ * χ.1`. -/
@[simp, grind =]
theorem coe_evenEquivOddOfIsOdd_apply (h2 : (2 : R) ≠ 0) {ψ₀ : MulChar M R} (hψ₀ : ψ₀.IsOdd)
    (χ : {χ : MulChar M R // χ.IsEven}) :
    (evenEquivOddOfIsOdd h2 hψ₀ χ : MulChar M R) = ψ₀ * χ.val := by rfl

/-- Underlying character of `(MulChar.evenEquivOddOfIsOdd h2 hψ₀).symm χ` is `ψ₀⁻¹ * χ.1`. -/
@[simp, grind =]
theorem coe_evenEquivOddOfIsOdd_symm_apply (h2 : (2 : R) ≠ 0) {ψ₀ : MulChar M R} (hψ₀ : ψ₀.IsOdd)
    (χ : {χ : MulChar M R // χ.IsOdd}) :
    ((evenEquivOddOfIsOdd h2 hψ₀).symm χ : MulChar M R) = ψ₀⁻¹ * χ.val := by rfl

end ParityOdd

section ParityDomain

variable {M R : Type*} [CommMonoid M] [HasDistribNeg M] [CommRing R] [NoZeroDivisors R]

/-- Every multiplicative character taking values in a commutative ring without zero divisors is
either even or odd, since $\chi(-1)^2 = \chi(1) = 1$. -/
theorem isEven_or_isOdd (χ : MulChar M R) : χ.IsEven ∨ χ.IsOdd := by
  have hsq : χ (-1) ^ 2 = 1 := by rw [sq, apply_neg_one_mul_self]
  exact sq_eq_one_iff.mp hsq

/-- Over a commutative ring without zero divisors in which `2 ≠ 0`, a multiplicative character is
odd if and only if it is not even. -/
theorem isOdd_iff_not_isEven (h2 : (2 : R) ≠ 0) (χ : MulChar M R) :
    χ.IsOdd ↔ ¬ χ.IsEven :=
  ⟨fun ho he ↦ not_isEven_and_isOdd h2 χ ⟨he, ho⟩,
   fun hne ↦ (isEven_or_isOdd χ).resolve_left hne⟩

/-- Over a commutative ring without zero divisors in which `2 ≠ 0`, whenever an odd character
`ψ₀ : MulChar M R` exists, `evenSubgroup M R` has index `2` in `MulChar M R`. -/
theorem index_evenSubgroup_of_isOdd (h2 : (2 : R) ≠ 0) {ψ₀ : MulChar M R} (hψ₀ : ψ₀.IsOdd) :
    (evenSubgroup M R).index = 2 := by
  refine Subgroup.index_eq_two_iff.mpr ⟨ψ₀, fun χ ↦ ?_⟩
  simp only [Xor, mem_evenSubgroup_iff]
  rcases isEven_or_isOdd χ with hχ | hχ
  · exact Or.inr ⟨hχ, fun h ↦ not_isEven_and_isOdd h2 (χ * ψ₀) ⟨h, hχ.mul_isOdd hψ₀⟩⟩
  · exact Or.inl ⟨hχ.mul_isOdd hψ₀, fun h ↦ not_isEven_and_isOdd h2 χ ⟨h, hχ⟩⟩

end ParityDomain

section ParityCard

variable {M R : Type*} [CommMonoid M] [HasDistribNeg M] [CommRing R] [IsDomain R] [Finite Mˣ]

/-- Over an integral domain `R` with `2 ≠ 0` and a commutative monoid `M` with finite unit group
`Mˣ` (so `MulChar M R` is finite and `Nat.card` is non-degenerate), the existence of an odd
character `ψ₀ : MulChar M R` implies `2 * Nat.card (evenSubgroup M R) = Nat.card (MulChar M R)`. -/
theorem two_mul_natCard_evenSubgroup (h2 : (2 : R) ≠ 0) {ψ₀ : MulChar M R} (hψ₀ : ψ₀.IsOdd) :
    2 * Nat.card (evenSubgroup M R) = Nat.card (MulChar M R) := by
  let _ : Fintype (MulChar M R) := Fintype.ofFinite _
  let _ : Fintype (evenSubgroup M R) := Fintype.ofFinite _
  have hmul : Nat.card (evenSubgroup M R) * (evenSubgroup M R).index = Fintype.card (MulChar M R) :=
    by rw [← Nat.card_eq_fintype_card (α := MulChar M R)]; exact Subgroup.card_mul_index _
  rw [index_evenSubgroup_of_isOdd h2 hψ₀, mul_comm, ← Nat.card_eq_fintype_card] at hmul
  exact hmul

end ParityCard

section ParityWitnesses

/-- The quadratic character on `ZMod 3` valued in `ℤ` is odd, since `-1` is a quadratic non-residue
modulo `3`. -/
theorem isOdd_quadraticChar_zmod_three :
    (quadraticChar (ZMod 3)).IsOdd := by
  have hchar : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  rw [isOdd_iff, quadraticChar_neg_one hchar]
  decide

/-- `[Nontrivial]` witness on `MulChar (ZMod 3) ℤ` of an odd character that is not even. -/
theorem exists_isOdd_and_not_isEven_zmod_three :
    ∃ χ : MulChar (ZMod 3) ℤ, χ.IsOdd ∧ ¬ χ.IsEven :=
  ⟨quadraticChar (ZMod 3), isOdd_quadraticChar_zmod_three,
    fun he ↦ not_isEven_and_isOdd (by norm_num) _ ⟨he, isOdd_quadraticChar_zmod_three⟩⟩

/-- `[Nontrivial]` witness on `MulChar (ZMod 5) ℤ` of a non-principal even character (namely
`quadraticChar (ZMod 5)`, since `-1 = 2^2` modulo `5` while `2` is a non-square) that is not odd. -/
theorem exists_ne_one_and_isEven_and_not_isOdd_zmod_five :
    ∃ χ : MulChar (ZMod 5) ℤ, χ ≠ 1 ∧ χ.IsEven ∧ ¬ χ.IsOdd := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hchar : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have heven : (quadraticChar (ZMod 5)).IsEven := by
    rw [isEven_iff, quadraticChar_neg_one hchar]
    decide
  refine ⟨quadraticChar (ZMod 5), ?_, heven,
    fun ho ↦ not_isEven_and_isOdd (by norm_num) _ ⟨heven, ho⟩⟩
  intro h
  have h2 : quadraticChar (ZMod 5) 2 = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr (by decide)
  have hu : IsUnit (2 : ZMod 5) := isUnit_iff_ne_zero.mpr (by decide)
  have h2' : quadraticChar (ZMod 5) 2 = 1 := by
    rw [h]
    exact one_apply hu
  omega

end ParityWitnesses

/-! ### 4. Dedekind linear independence of multiplicative characters -/

section ToMonoidHom

variable {M R : Type*} [CommMonoid M] [CommMonoidWithZero R]

/-- The coercion `MulChar.toMonoidHom : MulChar M R → (M →* R)` is injective. -/
theorem toMonoidHom_injective :
    Function.Injective (MulChar.toMonoidHom : MulChar M R → (M →* R)) := by
  intro χ ψ h
  ext u
  exact DFunLike.congr_fun h (u : M)

end ToMonoidHom

section Dedekind

variable {M R : Type*} [CommMonoid M] [CommRing R] [IsDomain R]

variable (M R) in
/-- **Dedekind's linear independence of multiplicative characters**: distinct `R`-valued
multiplicative characters on any commutative monoid `M` into an integral domain `R` are `R`-linearly
independent in the function module `M → R`. -/
theorem linearIndependent_mulChar :
    LinearIndependent R (fun χ : MulChar M R ↦ (χ : M → R)) :=
  (linearIndependent_monoidHom M R).comp MulChar.toMonoidHom toMonoidHom_injective

variable (M R) in
/-- **Dedekind's linear independence on unit groups**: distinct `R`-valued multiplicative characters
on any commutative monoid `M` into an integral domain `R` remain `R`-linearly independent upon
restriction to the unit group `Mˣ → R`. -/
theorem linearIndependent_mulChar_units :
    LinearIndependent R (fun χ : MulChar M R ↦ fun u : Mˣ ↦ χ (u : M)) := by
  have hinj : Function.Injective
      (fun χ : MulChar M R ↦ (Units.coeHom R).comp χ.toUnitHom) := by
    intro χ ψ h
    ext u
    exact DFunLike.congr_fun h u
  exact (linearIndependent_monoidHom Mˣ R).comp _ hinj

/-- **Dedekind's unit-group cardinality bound**: when `M` is any commutative monoid with finite unit
group `Mˣ` (even if `M` itself is infinite) and `R` is an integral domain, there are at most
`Nat.card Mˣ` multiplicative characters `M → R`. -/
theorem natCard_mulChar_le_units [Finite Mˣ] :
    Nat.card (MulChar M R) ≤ Nat.card Mˣ := by
  have hinj : Function.Injective
      (fun χ : MulChar M R ↦ (Units.coeHom R).comp χ.toUnitHom) := by
    intro χ ψ h
    ext u
    exact DFunLike.congr_fun h u
  exact (Nat.card_le_card_of_injective _ hinj).trans (TauCeti.natCard_monoidHom_le Mˣ R)

/-- Infinite-domain sharpness witness for `MulChar.natCard_mulChar_le_units`: on the infinite
monoid `ℤ` with `ℤˣ = {1, -1}`, `Nat.card (MulChar ℤ ℤ) = 2`. -/
theorem natCard_mulChar_int_int : Nat.card (MulChar ℤ ℤ) = 2 := by
  have hcard_units : Nat.card ℤˣ = 2 := by simp
  apply le_antisymm
  · exact (natCard_mulChar_le_units (M := ℤ) (R := ℤ)).trans_eq hcard_units
  · let signChar : MulChar ℤ ℤ := MulChar.ofUnitHom (MonoidHom.id ℤˣ)
    have hne : signChar ≠ 1 := by
      intro h
      have hneg : signChar ((-1 : ℤˣ) : ℤ) = (1 : MulChar ℤ ℤ) ((-1 : ℤˣ) : ℤ) := by rw [h]
      rw [MulChar.ofUnitHom_coe, MonoidHom.id_apply, one_apply_coe,
        Units.val_neg, Units.val_one] at hneg
      omega
    let _ : Fintype (MulChar ℤ ℤ) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff.mpr ⟨signChar, 1, hne⟩

/-- Two finite sets of multiplicative characters `M → R` into an integral domain with equal
pointwise sums on `M` coincide. -/
theorem finset_eq_of_forall_sum_apply_eq {s t : Finset (MulChar M R)}
    (h : ∀ x : M, ∑ χ ∈ s, χ x = ∑ χ ∈ t, χ x) : s = t := by
  classical
  have hmap : s.image MulChar.toMonoidHom = t.image MulChar.toMonoidHom := by
    refine MonoidHom.finset_eq_of_forall_sum_apply_eq fun x ↦ ?_
    rw [Finset.sum_image (fun _ _ _ _ h ↦ toMonoidHom_injective h),
      Finset.sum_image (fun _ _ _ _ h ↦ toMonoidHom_injective h)]
    exact h x
  exact Finset.image_injective toMonoidHom_injective hmap

/-- Two finite sets of multiplicative characters `M → R` into an integral domain whose pointwise
sums agree on every unit `u : Mˣ` coincide. -/
theorem finset_eq_of_forall_unit_sum_apply_eq {s t : Finset (MulChar M R)}
    (h : ∀ u : Mˣ, ∑ χ ∈ s, χ (u : M) = ∑ χ ∈ t, χ (u : M)) : s = t := by
  refine finset_eq_of_forall_sum_apply_eq fun x ↦ ?_
  by_cases hx : IsUnit x
  · exact h hx.unit
  · simp only [map_nonunit _ hx, Finset.sum_const_zero]

/-- Over an integral domain `R` with `(2 : R) ≠ 0`, a pointwise equality `χ₁ + χ₂ = ψ₁ + ψ₂` of
multiplicative characters determines the unordered pair `{χ₁, χ₂} = {ψ₁, ψ₂}`. -/
theorem eq_and_eq_or_eq_and_eq_of_add_eq_add {χ₁ χ₂ ψ₁ ψ₂ : MulChar M R}
    (h2 : (2 : R) ≠ 0) (h : ∀ x : M, χ₁ x + χ₂ x = ψ₁ x + ψ₂ x) :
    (χ₁ = ψ₁ ∧ χ₂ = ψ₂) ∨ (χ₁ = ψ₂ ∧ χ₂ = ψ₁) := by
  rcases MonoidHom.eq_and_eq_or_eq_and_eq_of_add_eq_add (a := χ₁.toMonoidHom)
      (b := χ₂.toMonoidHom) (c := ψ₁.toMonoidHom) (d := ψ₂.toMonoidHom) h2 h with
    ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl ⟨toMonoidHom_injective h₁, toMonoidHom_injective h₂⟩
  · exact Or.inr ⟨toMonoidHom_injective h₁, toMonoidHom_injective h₂⟩

end Dedekind

end MulChar
