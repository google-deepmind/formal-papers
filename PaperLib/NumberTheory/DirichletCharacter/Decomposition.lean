module

public import Mathlib.Basic.Complex.Basic
public import TauCeti.NumberTheory.DirichletCharacter.PrimeToPart

import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.Conductor

/-!
# Exact-Divisor Splitting, Chinese Remainder Multiplicativity, and Atkin–Lehner Twists

This module develops the multiplicative decomposition theory of $R$-valued Dirichlet characters
modulo $N \in \mathbb{N}$ over an arbitrary commutative monoid with zero $R$:

1. **Exact-divisor components and equivalence**: for $Q \parallel N$ (`TauCeti.Nat.IsExactDivisor`),
   restricting $\chi$ along the unit embeddings from $(\mathbb{Z}/N\mathbb{Z})^\times \simeq
   (\mathbb{Z}/Q\mathbb{Z})^\times \times (\mathbb{Z}/(N/Q)\mathbb{Z})^\times$ defines
   `DirichletCharacter.exactDivisorFst` and `DirichletCharacter.exactDivisorSnd`, assembling into
   `DirichletCharacter.exactDivisorMulEquiv` and recovering `TauCeti.primeToPart` on primitive
   characters.
2. **Chinese Remainder product and equivalence**: for coprime $m, n \in \mathbb{N}$,
   `DirichletCharacter.chineseRemainderProd` forms $\chi_1 \boxtimes \chi_2$ modulo $mn$, agrees
   with `DirichletCharacter.mul` along $\mathrm{lcm}(m, n) = mn$, evaluates as
   $(a, b) \mapsto \chi_1(a)\,\chi_2(b)$ along `(ZMod.chineseRemainder h).symm` across all residues
   (including non-units), and upgrades to `DirichletCharacter.chineseRemainderMulEquiv`.
3. **Conductor and primitivity factorization**: for $Q \parallel N$, the component conductors equal
   $\gcd(f(\chi), Q)$ and $\gcd(f(\chi), N / Q)$ and multiply to $f(\chi)$, characterizing
   primitivity of $\chi$ and yielding multiplicativity of conductors and primitivity across coprime
   moduli for both `DirichletCharacter.chineseRemainderProd` and `DirichletCharacter.mul`.
4. **Atkin–Lehner partial character involution**: precomposing on units with
   `TauCeti.Nat.IsExactDivisor.unitsInvPart` defines `DirichletCharacter.atkinLehner`, inverting the
   $Q$-component while fixing the $(N/Q)$-component, parity, factoring divisors, conductors, and
   primitivity, with composite-level fixed and non-fixed primitive witnesses at $N = 15$, $Q = 5$.

## Main declarations

- `DirichletCharacter.exactDivisorFst`, `DirichletCharacter.exactDivisorSnd`,
  `DirichletCharacter.exactDivisorMulEquiv`: exact-divisor character components and splitting.
- `DirichletCharacter.chineseRemainderProd`, `DirichletCharacter.chineseRemainderMulEquiv`:
  Chinese Remainder character product and equivalence across coprime moduli.
- `DirichletCharacter.conductor_exactDivisorFst_mul_snd`,
  `DirichletCharacter.conductor_exactDivisorFst`, `DirichletCharacter.conductor_exactDivisorSnd`,
  `DirichletCharacter.isPrimitive_iff_exactDivisor`,
  `DirichletCharacter.conductor_chineseRemainderProd`,
  `DirichletCharacter.isPrimitive_chineseRemainderProd_iff`: conductor and primitivity splitting.
- `DirichletCharacter.atkinLehner`, `DirichletCharacter.conductor_atkinLehner`,
  `DirichletCharacter.factorsThrough_atkinLehner_iff`,
  `DirichletCharacter.isPrimitive_atkinLehner_iff`: Atkin–Lehner character involution.
- `DirichletCharacter.exists_atkinLehner_five_fifteen_eq`,
  `DirichletCharacter.exists_isPrimitive_and_atkinLehner_five_fifteen_eq`,
  `DirichletCharacter.exists_isPrimitive_and_atkinLehner_five_fifteen_ne`: composite-level
  witnesses at $N = 15$, $Q = 5$.

## References

* Arya Chandran, Neha Elizabeth Thomas, K Vishnu Namboothiri, *A Menon-type Identity concerning
  Dirichlet characters and a generalization of the gcd function*, arXiv:2005.12509 (2020)
  (source licensed under CC BY 4.0).
-/

public section

open scoped TauCeti.ExactDivisor

namespace DirichletCharacter

/-! ### Exact-divisor components and multiplicative equivalence -/

section ExactDivisor

variable {R : Type*} [CommMonoidWithZero R] {Q N : ℕ}

/-- For an exact divisor $Q \parallel N$, the $Q$-component $\chi_Q \in \mathcal{X}(R, Q)$ of a
Dirichlet character $\chi$ modulo $N$, defined by restricting $\chi$ on unit groups along the
Chinese Remainder embedding $u \mapsto (\Phi_{N, Q}^\times)^{-1}(u, 1)$. -/
noncomputable def exactDivisorFst (h : Q ∥ N) (χ : DirichletCharacter R N) :
    DirichletCharacter R Q :=
  MulChar.ofUnitHom <| (χ.toUnitHom.comp h.unitsEquivProd.symm.toMonoidHom).comp
    (MonoidHom.inl (ZMod Q)ˣ (ZMod (N / Q))ˣ)

/-- Unfolded unit-homomorphism construction of `DirichletCharacter.exactDivisorFst`. -/
theorem exactDivisorFst_def (h : Q ∥ N) (χ : DirichletCharacter R N) :
    exactDivisorFst h χ = MulChar.ofUnitHom
      ((χ.toUnitHom.comp h.unitsEquivProd.symm.toMonoidHom).comp
        (MonoidHom.inl (ZMod Q)ˣ (ZMod (N / Q))ˣ)) := by rfl

/-- Unit-homomorphism characterization of `DirichletCharacter.exactDivisorFst` via
`MulChar.equivToUnitHom`. -/
@[simp, grind =]
theorem equivToUnitHom_exactDivisorFst (h : Q ∥ N) (χ : DirichletCharacter R N) :
    MulChar.equivToUnitHom (exactDivisorFst h χ) =
      ((MulChar.equivToUnitHom χ).comp h.unitsEquivProd.symm.toMonoidHom).comp
        (MonoidHom.inl (ZMod Q)ˣ (ZMod (N / Q))ˣ) := by
  simp only [exactDivisorFst, MulChar.toUnitHom_eq, MulChar.ofUnitHom_eq, Equiv.apply_symm_apply]

/-- Unit-homomorphism formula for `exactDivisorFst h χ`. -/
@[grind =]
theorem exactDivisorFst_toUnitHom (h : Q ∥ N) (χ : DirichletCharacter R N) :
    (exactDivisorFst h χ).toUnitHom =
      (χ.toUnitHom.comp h.unitsEquivProd.symm.toMonoidHom).comp
        (MonoidHom.inl (ZMod Q)ˣ (ZMod (N / Q))ˣ) :=
  equivToUnitHom_exactDivisorFst h χ

/-- Evaluation of `exactDivisorFst h χ` at a unit modulo $Q$. -/
@[simp, grind =]
theorem exactDivisorFst_apply_unit (h : Q ∥ N) (χ : DirichletCharacter R N) (u : (ZMod Q)ˣ) :
    exactDivisorFst h χ u = χ (h.unitsEquivProd.symm (u, 1) : ZMod N) := by
  rw [← MulChar.coe_toUnitHom, exactDivisorFst_toUnitHom]; rfl

/-- The $Q$-component of the principal Dirichlet character modulo $N$ is principal. -/
@[simp]
theorem exactDivisorFst_one (h : Q ∥ N) : exactDivisorFst h (1 : DirichletCharacter R N) = 1 := by
  ext u; simp only [exactDivisorFst_apply_unit, MulChar.one_apply_coe]

/-- `DirichletCharacter.exactDivisorFst` preserves products of Dirichlet characters. -/
@[simp]
theorem exactDivisorFst_mul (h : Q ∥ N) (χ ψ : DirichletCharacter R N) :
    exactDivisorFst h (χ * ψ) = exactDivisorFst h χ * exactDivisorFst h ψ := by
  ext u; simp only [exactDivisorFst_apply_unit, MulChar.mul_apply]

/-- `DirichletCharacter.exactDivisorFst` preserves inverses of Dirichlet characters. -/
@[simp]
theorem exactDivisorFst_inv (h : Q ∥ N) (χ : DirichletCharacter R N) :
    exactDivisorFst h χ⁻¹ = (exactDivisorFst h χ)⁻¹ := by
  ext u; simp only [exactDivisorFst_apply_unit, MulChar.inv_apply_eq_inv]

/-- For an exact divisor $Q \parallel N$, the complementary $(N / Q)$-component
$\chi_{N/Q} \in \mathcal{X}(R, N / Q)$ of a Dirichlet character $\chi$ modulo $N$, defined by
restricting $\chi$ on unit groups along the Chinese Remainder embedding
$v \mapsto (\Phi_{N, Q}^\times)^{-1}(1, v)$. -/
noncomputable def exactDivisorSnd (h : Q ∥ N) (χ : DirichletCharacter R N) :
    DirichletCharacter R (N / Q) :=
  MulChar.ofUnitHom <| (χ.toUnitHom.comp h.unitsEquivProd.symm.toMonoidHom).comp
    (MonoidHom.inr (ZMod Q)ˣ (ZMod (N / Q))ˣ)

/-- Unfolded unit-homomorphism construction of `DirichletCharacter.exactDivisorSnd`. -/
theorem exactDivisorSnd_def (h : Q ∥ N) (χ : DirichletCharacter R N) :
    exactDivisorSnd h χ = MulChar.ofUnitHom
      ((χ.toUnitHom.comp h.unitsEquivProd.symm.toMonoidHom).comp
        (MonoidHom.inr (ZMod Q)ˣ (ZMod (N / Q))ˣ)) := by rfl

/-- Unit-homomorphism characterization of `DirichletCharacter.exactDivisorSnd` via
`MulChar.equivToUnitHom`. -/
@[simp, grind =]
theorem equivToUnitHom_exactDivisorSnd (h : Q ∥ N) (χ : DirichletCharacter R N) :
    MulChar.equivToUnitHom (exactDivisorSnd h χ) =
      ((MulChar.equivToUnitHom χ).comp h.unitsEquivProd.symm.toMonoidHom).comp
        (MonoidHom.inr (ZMod Q)ˣ (ZMod (N / Q))ˣ) := by
  simp only [exactDivisorSnd, MulChar.toUnitHom_eq, MulChar.ofUnitHom_eq, Equiv.apply_symm_apply]

/-- Unit-homomorphism formula for `exactDivisorSnd h χ`. -/
@[grind =]
theorem exactDivisorSnd_toUnitHom (h : Q ∥ N) (χ : DirichletCharacter R N) :
    (exactDivisorSnd h χ).toUnitHom =
      (χ.toUnitHom.comp h.unitsEquivProd.symm.toMonoidHom).comp
        (MonoidHom.inr (ZMod Q)ˣ (ZMod (N / Q))ˣ) :=
  equivToUnitHom_exactDivisorSnd h χ

/-- Evaluation of `exactDivisorSnd h χ` at a unit modulo $N / Q$. -/
@[simp, grind =]
theorem exactDivisorSnd_apply_unit (h : Q ∥ N) (χ : DirichletCharacter R N) (v : (ZMod (N / Q))ˣ) :
    exactDivisorSnd h χ v = χ (h.unitsEquivProd.symm (1, v) : ZMod N) := by
  rw [← MulChar.coe_toUnitHom, exactDivisorSnd_toUnitHom]; rfl

/-- The $(N / Q)$-component of the principal Dirichlet character modulo $N$ is principal. -/
@[simp]
theorem exactDivisorSnd_one (h : Q ∥ N) : exactDivisorSnd h (1 : DirichletCharacter R N) = 1 := by
  ext v; simp only [exactDivisorSnd_apply_unit, MulChar.one_apply_coe]

/-- `DirichletCharacter.exactDivisorSnd` preserves products of Dirichlet characters. -/
@[simp]
theorem exactDivisorSnd_mul (h : Q ∥ N) (χ ψ : DirichletCharacter R N) :
    exactDivisorSnd h (χ * ψ) = exactDivisorSnd h χ * exactDivisorSnd h ψ := by
  ext v; simp only [exactDivisorSnd_apply_unit, MulChar.mul_apply]

/-- `DirichletCharacter.exactDivisorSnd` preserves inverses of Dirichlet characters. -/
@[simp]
theorem exactDivisorSnd_inv (h : Q ∥ N) (χ : DirichletCharacter R N) :
    exactDivisorSnd h χ⁻¹ = (exactDivisorSnd h χ)⁻¹ := by
  ext v; simp only [exactDivisorSnd_apply_unit, MulChar.inv_apply_eq_inv]

/-- For the maximal prime-power exact divisor $p^{v_p(f(\chi))} \parallel f(\chi)$ of the
conductor of $\chi$, the complementary component of $\chi^\ast$ coincides with
`TauCeti.primeToPart p χ`. -/
theorem exactDivisorSnd_primitiveCharacter_eq_primeToPart (p : ℕ) (χ : DirichletCharacter R N) :
    exactDivisorSnd (TauCeti.Nat.isExactDivisor_primePow (N := χ.conductor) (p := p))
        χ.primitiveCharacter = TauCeti.primeToPart p χ := by
  ext v; rw [exactDivisorSnd_apply_unit, TauCeti.primeToPart_apply_unit]

/-- Extracting the $Q$-component of a character raised from level $Q$ recovers that character. -/
@[simp]
theorem exactDivisorFst_changeLevel_left (h : Q ∥ N) (ψ : DirichletCharacter R Q) :
    exactDivisorFst h (changeLevel h.dvd ψ) = ψ := by
  ext u; rw [exactDivisorFst_apply_unit, ← MulChar.coe_toUnitHom, changeLevel_toUnitHom,
    MonoidHom.comp_apply, ← h.unitsEquivProd_apply_fst, MulEquiv.apply_symm_apply,
    MulChar.coe_toUnitHom]

/-- Extracting the $Q$-component of a character raised from level $N / Q$ yields $1$. -/
@[simp]
theorem exactDivisorFst_changeLevel_right (h : Q ∥ N) (φ : DirichletCharacter R (N / Q)) :
    exactDivisorFst h (changeLevel (Nat.div_dvd_of_dvd h.dvd) φ) = 1 := by
  ext u; rw [exactDivisorFst_apply_unit, ← MulChar.coe_toUnitHom, changeLevel_toUnitHom,
    MonoidHom.comp_apply, ← h.unitsEquivProd_apply_snd, MulEquiv.apply_symm_apply,
    MulChar.coe_toUnitHom, MulChar.one_apply_coe, Units.val_one, map_one]

/-- Extracting the $(N / Q)$-component of a character raised from level $Q$ yields $1$. -/
@[simp]
theorem exactDivisorSnd_changeLevel_left (h : Q ∥ N) (ψ : DirichletCharacter R Q) :
    exactDivisorSnd h (changeLevel h.dvd ψ) = 1 := by
  ext v; rw [exactDivisorSnd_apply_unit, ← MulChar.coe_toUnitHom, changeLevel_toUnitHom,
    MonoidHom.comp_apply, ← h.unitsEquivProd_apply_fst, MulEquiv.apply_symm_apply,
    MulChar.coe_toUnitHom, MulChar.one_apply_coe, Units.val_one, map_one]

/-- Extracting the $(N / Q)$-component of a character raised from level $N / Q$ recovers it. -/
@[simp]
theorem exactDivisorSnd_changeLevel_right (h : Q ∥ N) (φ : DirichletCharacter R (N / Q)) :
    exactDivisorSnd h (changeLevel (Nat.div_dvd_of_dvd h.dvd) φ) = φ := by
  ext v; rw [exactDivisorSnd_apply_unit, ← MulChar.coe_toUnitHom, changeLevel_toUnitHom,
    MonoidHom.comp_apply, ← h.unitsEquivProd_apply_snd, MulEquiv.apply_symm_apply,
    MulChar.coe_toUnitHom]

/-- Extracting the $Q$-component of $\mathrm{Ind}_Q^N(\psi) \cdot \mathrm{Ind}_{N/Q}^N(\varphi)$
recovers $\psi$. -/
theorem exactDivisorFst_changeLevel_mul (h : Q ∥ N) (ψ : DirichletCharacter R Q)
    (φ : DirichletCharacter R (N / Q)) :
    exactDivisorFst h (changeLevel h.dvd ψ * changeLevel (Nat.div_dvd_of_dvd h.dvd) φ) = ψ := by
  simp only [exactDivisorFst_mul, exactDivisorFst_changeLevel_left,
    exactDivisorFst_changeLevel_right, mul_one]

/-- Extracting the complementary $(N / Q)$-component of
$\mathrm{Ind}_Q^N(\psi) \cdot \mathrm{Ind}_{N/Q}^N(\varphi)$ recovers $\varphi$. -/
theorem exactDivisorSnd_changeLevel_mul (h : Q ∥ N) (ψ : DirichletCharacter R Q)
    (φ : DirichletCharacter R (N / Q)) :
    exactDivisorSnd h (changeLevel h.dvd ψ * changeLevel (Nat.div_dvd_of_dvd h.dvd) φ) = φ := by
  simp only [exactDivisorSnd_mul, exactDivisorSnd_changeLevel_left,
    exactDivisorSnd_changeLevel_right, one_mul]

/-- Every Dirichlet character modulo $N$ splits along an exact divisor $Q \parallel N$ as the
product of its level-raised $Q$-component and $(N / Q)$-component. -/
theorem eq_changeLevel_exactDivisorFst_mul_snd (h : Q ∥ N) (χ : DirichletCharacter R N) :
    χ = changeLevel h.dvd (exactDivisorFst h χ) *
      changeLevel (Nat.div_dvd_of_dvd h.dvd) (exactDivisorSnd h χ) := by
  ext u
  have hu := congrArg Units.val (DFunLike.congr_fun (h.eq_mul_comp_unitsMap χ.toUnitHom) u)
  rw [MulChar.mul_apply, ← MulChar.coe_toUnitHom, ← MulChar.coe_toUnitHom,
    ← MulChar.coe_toUnitHom, changeLevel_toUnitHom, changeLevel_toUnitHom,
    exactDivisorFst_toUnitHom, exactDivisorSnd_toUnitHom]
  exact hu

/-- Along an exact divisor $Q \parallel N$, the value of a Dirichlet character at $-1$ factors as
$\chi(-1) = \chi_Q(-1)\,\chi_{N/Q}(-1)$. -/
theorem apply_neg_one_eq_exactDivisorFst_mul_snd (h : Q ∥ N) (χ : DirichletCharacter R N) :
    χ (-1) = exactDivisorFst h χ (-1) * exactDivisorSnd h χ (-1) := by
  conv_lhs => rw [eq_changeLevel_exactDivisorFst_mul_snd h χ]
  rw [MulChar.mul_apply, changeLevel_apply_neg_one, changeLevel_apply_neg_one]

/-- The Chinese Remainder multiplicative equivalence splitting Dirichlet characters modulo $N$
along an exact divisor $Q \parallel N$ into pairs of characters modulo $Q$ and modulo $N / Q$. -/
noncomputable def exactDivisorMulEquiv (h : Q ∥ N) :
    DirichletCharacter R N ≃* DirichletCharacter R Q × DirichletCharacter R (N / Q) where
  toFun χ := (exactDivisorFst h χ, exactDivisorSnd h χ)
  invFun p := changeLevel h.dvd p.1 * changeLevel (Nat.div_dvd_of_dvd h.dvd) p.2
  left_inv χ := (eq_changeLevel_exactDivisorFst_mul_snd h χ).symm
  right_inv p := Prod.ext (exactDivisorFst_changeLevel_mul h p.1 p.2)
    (exactDivisorSnd_changeLevel_mul h p.1 p.2)
  map_mul' χ ψ := Prod.ext (exactDivisorFst_mul h χ ψ) (exactDivisorSnd_mul h χ ψ)

/-- Forward-map description of `DirichletCharacter.exactDivisorMulEquiv`. -/
theorem exactDivisorMulEquiv_def (h : Q ∥ N) :
    (exactDivisorMulEquiv (R := R) h :
        DirichletCharacter R N → DirichletCharacter R Q × DirichletCharacter R (N / Q)) =
      fun χ ↦ (exactDivisorFst h χ, exactDivisorSnd h χ) := by rfl

/-- Evaluation of `exactDivisorMulEquiv` as `(exactDivisorFst h χ, exactDivisorSnd h χ)`. -/
theorem exactDivisorMulEquiv_apply (h : Q ∥ N) (χ : DirichletCharacter R N) :
    exactDivisorMulEquiv h χ = (exactDivisorFst h χ, exactDivisorSnd h χ) := by rfl

/-- First-component projection of `exactDivisorMulEquiv h χ`. -/
@[simp, grind =]
theorem exactDivisorMulEquiv_apply_fst (h : Q ∥ N) (χ : DirichletCharacter R N) :
    (exactDivisorMulEquiv h χ).1 = exactDivisorFst h χ := by rfl

/-- Second-component projection of `exactDivisorMulEquiv h χ`. -/
@[simp, grind =]
theorem exactDivisorMulEquiv_apply_snd (h : Q ∥ N) (χ : DirichletCharacter R N) :
    (exactDivisorMulEquiv h χ).2 = exactDivisorSnd h χ := by rfl

/-- Inverse evaluation of `exactDivisorMulEquiv h` via `changeLevel` multiplication. -/
@[simp, grind =]
theorem exactDivisorMulEquiv_symm_apply (h : Q ∥ N)
    (p : DirichletCharacter R Q × DirichletCharacter R (N / Q)) :
    (exactDivisorMulEquiv (R := R) h).symm p =
      changeLevel h.dvd p.1 * changeLevel (Nat.div_dvd_of_dvd h.dvd) p.2 := by rfl

end ExactDivisor

/-! ### Chinese Remainder product and coprime multiplicative equivalence -/

section ChineseRemainder

variable {R : Type*} [CommMonoidWithZero R] {m n : ℕ}

private theorem chineseRemainder_apply (h : m.Coprime n) (x : ZMod (m * n)) :
    ZMod.chineseRemainder h x =
      (ZMod.castHom (Nat.dvd_mul_right m n) (ZMod m) x,
        ZMod.castHom (Nat.dvd_mul_left n m) (ZMod n) x) :=
  congr($(RingHom.ext_zmod (ZMod.chineseRemainder h : ZMod (m * n) →+* ZMod m × ZMod n)
    ((ZMod.castHom (Nat.dvd_mul_right m n) (ZMod m)).prod
      (ZMod.castHom (Nat.dvd_mul_left n m) (ZMod n)))) x)

private noncomputable def crtUnitsEquiv (h : m.Coprime n) :
    (ZMod (m * n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits

private theorem crtUnitsEquiv_apply_fst (h : m.Coprime n) (w : (ZMod (m * n))ˣ) :
    (crtUnitsEquiv h w).1 = ZMod.unitsMap (Nat.dvd_mul_right m n) w :=
  Units.ext congr(($(chineseRemainder_apply h w)).1)

private theorem crtUnitsEquiv_apply_snd (h : m.Coprime n) (w : (ZMod (m * n))ˣ) :
    (crtUnitsEquiv h w).2 = ZMod.unitsMap (Nat.dvd_mul_left n m) w :=
  Units.ext congr(($(chineseRemainder_apply h w)).2)

/-- For coprime moduli $m, n \in \mathbb{N}$, the Chinese Remainder product
$\chi_1 \boxtimes \chi_2 \in \mathcal{X}(R, mn)$ of Dirichlet characters $\chi_1$ modulo $m$ and
$\chi_2$ modulo $n$, obtained on units via the Chinese Remainder isomorphism
`(ZMod (m * n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ` and equal to the product of their level-raised
characters modulo $mn$ (`chineseRemainderProd_def`). -/
noncomputable def chineseRemainderProd (h : m.Coprime n) (χ₁ : DirichletCharacter R m)
    (χ₂ : DirichletCharacter R n) : DirichletCharacter R (m * n) :=
  MulChar.ofUnitHom <|
    ((χ₁.toUnitHom.comp (MonoidHom.fst (ZMod m)ˣ (ZMod n)ˣ)) *
      (χ₂.toUnitHom.comp (MonoidHom.snd (ZMod m)ˣ (ZMod n)ˣ))).comp
        (crtUnitsEquiv h).toMonoidHom

/-- Level-raising product formula for `DirichletCharacter.chineseRemainderProd`. -/
theorem chineseRemainderProd_def (h : m.Coprime n) (χ₁ : DirichletCharacter R m)
    (χ₂ : DirichletCharacter R n) :
    chineseRemainderProd h χ₁ χ₂ =
      changeLevel (Nat.dvd_mul_right m n) χ₁ * changeLevel (Nat.dvd_mul_left n m) χ₂ := by
  ext w
  rw [chineseRemainderProd, MulChar.ofUnitHom_coe, MonoidHom.comp_apply, MonoidHom.mul_apply,
    MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MonoidHom.coe_fst,
    MonoidHom.coe_snd, crtUnitsEquiv_apply_fst, crtUnitsEquiv_apply_snd, Units.val_mul,
    MulChar.mul_apply, ← MulChar.coe_toUnitHom (changeLevel _ _),
    ← MulChar.coe_toUnitHom (changeLevel _ _), changeLevel_toUnitHom, changeLevel_toUnitHom,
    MonoidHom.comp_apply, MonoidHom.comp_apply]

/-- Transported along $\mathrm{lcm}(m, n) = mn$ for coprime $m$ and $n$, the least-common-multiple
product `χ₁.mul χ₂` coincides with `chineseRemainderProd h χ₁ χ₂`. -/
theorem lcm_eq_mul_rec_mul (h : m.Coprime n) (χ₁ : DirichletCharacter R m)
    (χ₂ : DirichletCharacter R n) :
    h.lcm_eq_mul ▸ χ₁.mul χ₂ = chineseRemainderProd h χ₁ χ₂ := by
  have aux : ∀ (L : ℕ) (hL : L = m * n) (hd₁ : m ∣ L) (hd₂ : n ∣ L),
      hL ▸ (changeLevel hd₁ χ₁ * changeLevel hd₂ χ₂) =
        changeLevel (Nat.dvd_mul_right m n) χ₁ * changeLevel (Nat.dvd_mul_left n m) χ₂ := by
    rintro L rfl hd₁ hd₂; rfl
  rw [chineseRemainderProd_def]
  exact aux (m.lcm n) h.lcm_eq_mul (Nat.dvd_lcm_left m n) (Nat.dvd_lcm_right m n)

/-- On natural-number casts (including non-units), `chineseRemainderProd h χ₁ χ₂` evaluates as the
pointwise product `χ₁ k * χ₂ k`. -/
@[simp, grind =]
theorem chineseRemainderProd_natCast (h : m.Coprime n) (χ₁ : DirichletCharacter R m)
    (χ₂ : DirichletCharacter R n) (k : ℕ) :
    chineseRemainderProd h χ₁ χ₂ k = χ₁ k * χ₂ k := by
  have hrec : ∀ (L : ℕ) (hL : L = m * n) (ψ : DirichletCharacter R L),
      (hL ▸ ψ) (k : ZMod (m * n)) = ψ (k : ZMod L) := by rintro L rfl ψ; rfl
  rw [← lcm_eq_mul_rec_mul h χ₁ χ₂, hrec (m.lcm n) h.lcm_eq_mul (χ₁.mul χ₂), mul_natCast]

/-- On integer casts (including non-units), `chineseRemainderProd h χ₁ χ₂` evaluates as the
pointwise product `χ₁ a * χ₂ a`. -/
@[simp, grind =]
theorem chineseRemainderProd_intCast (h : m.Coprime n) (χ₁ : DirichletCharacter R m)
    (χ₂ : DirichletCharacter R n) (a : ℤ) :
    chineseRemainderProd h χ₁ χ₂ a = χ₁ a * χ₂ a := by
  by_cases ha : IsCoprime a (m * n : ℕ)
  · rw [chineseRemainderProd_def, MulChar.mul_apply,
      changeLevel_eq_cast_of_dvd' χ₁ (Nat.dvd_mul_right m n) ha,
      changeLevel_eq_cast_of_dvd' χ₂ (Nat.dvd_mul_left n m) ha]
  · rw [(chineseRemainderProd h χ₁ χ₂).map_nonunit
      (by rwa [ZMod.isUnit_intCast_iff_isCoprime, isCoprime_comm])]
    have hbad : ¬ IsCoprime a m ∨ ¬ IsCoprime a n := by
      by_contra! hboth; exact ha (by simpa only [Nat.cast_mul] using hboth.1.mul_right hboth.2)
    rcases hbad with hm | hn
    · rw [χ₁.map_nonunit (by rwa [ZMod.isUnit_intCast_iff_isCoprime, isCoprime_comm]), zero_mul]
    · rw [χ₂.map_nonunit (by rwa [ZMod.isUnit_intCast_iff_isCoprime, isCoprime_comm]), mul_zero]

/-- At $-1$, the Chinese Remainder product evaluates as $(\chi_1 \boxtimes \chi_2)(-1) =
\chi_1(-1)\,\chi_2(-1)$. -/
@[simp]
theorem chineseRemainderProd_apply_neg_one (h : m.Coprime n) (χ₁ : DirichletCharacter R m)
    (χ₂ : DirichletCharacter R n) :
    chineseRemainderProd h χ₁ χ₂ (-1) = χ₁ (-1) * χ₂ (-1) := by
  rw [chineseRemainderProd_def, MulChar.mul_apply, changeLevel_apply_neg_one,
    changeLevel_apply_neg_one]

/-- The Chinese Remainder product of the principal characters modulo $m$ and $n$ is principal. -/
@[simp]
theorem chineseRemainderProd_one_one (h : m.Coprime n) :
    chineseRemainderProd h (1 : DirichletCharacter R m) (1 : DirichletCharacter R n) = 1 := by
  simp only [chineseRemainderProd_def, map_one, mul_one]

/-- Left identity specialization of `chineseRemainderProd` at the principal character modulo $m$. -/
theorem chineseRemainderProd_one_left (h : m.Coprime n) (χ₂ : DirichletCharacter R n) :
    chineseRemainderProd h 1 χ₂ = changeLevel (Nat.dvd_mul_left n m) χ₂ := by
  simp only [chineseRemainderProd_def, map_one, one_mul]

/-- Right identity specialization of `chineseRemainderProd` at the principal character. -/
theorem chineseRemainderProd_one_right (h : m.Coprime n) (χ₁ : DirichletCharacter R m) :
    chineseRemainderProd h χ₁ 1 = changeLevel (Nat.dvd_mul_right m n) χ₁ := by
  simp only [chineseRemainderProd_def, map_one, mul_one]

/-- Componentwise multiplicativity of `DirichletCharacter.chineseRemainderProd`. -/
theorem chineseRemainderProd_mul (h : m.Coprime n) (χ₁ ψ₁ : DirichletCharacter R m)
    (χ₂ ψ₂ : DirichletCharacter R n) :
    chineseRemainderProd h (χ₁ * ψ₁) (χ₂ * ψ₂) =
      chineseRemainderProd h χ₁ χ₂ * chineseRemainderProd h ψ₁ ψ₂ := by
  simp only [chineseRemainderProd_def, map_mul, mul_mul_mul_comm]

/-- Componentwise inversion compatibility of `DirichletCharacter.chineseRemainderProd`. -/
theorem chineseRemainderProd_inv (h : m.Coprime n) (χ₁ : DirichletCharacter R m)
    (χ₂ : DirichletCharacter R n) :
    (chineseRemainderProd h χ₁ χ₂)⁻¹ = chineseRemainderProd h χ₁⁻¹ χ₂⁻¹ := by
  rw [chineseRemainderProd_def, chineseRemainderProd_def, map_inv, map_inv, mul_inv]

/-- Evaluating `chineseRemainderProd h χ₁ χ₂` on the inverse Chinese Remainder isomorphism sends
every pair `(a, b) : ZMod m × ZMod n` (including non-units) to `χ₁ a * χ₂ b`. -/
@[simp, grind =]
theorem chineseRemainderProd_chineseRemainder_symm (h : m.Coprime n)
    (χ₁ : DirichletCharacter R m) (χ₂ : DirichletCharacter R n) (a : ZMod m) (b : ZMod n) :
    chineseRemainderProd h χ₁ χ₂ ((ZMod.chineseRemainder h).symm (a, b)) = χ₁ a * χ₂ b := by
  set x : ZMod (m * n) := (ZMod.chineseRemainder h).symm (a, b)
  by_cases hab : IsUnit a ∧ IsUnit b
  · have hx : IsUnit x :=
      ((ZMod.chineseRemainder h).symm : ZMod m × ZMod n →+* ZMod (m * n)).isUnit_map
        (Prod.isUnit_iff.mpr hab)
    have hcrt : crtUnitsEquiv h hx.unit = (hab.1.unit, hab.2.unit) :=
      Prod.ext (Units.ext (by
          change (ZMod.chineseRemainder h (hx.unit : ZMod (m * n))).1 = _
          rw [hx.unit_spec, RingEquiv.apply_symm_apply, IsUnit.unit_spec]))
        (Units.ext (by
          change (ZMod.chineseRemainder h (hx.unit : ZMod (m * n))).2 = _
          rw [hx.unit_spec, RingEquiv.apply_symm_apply, IsUnit.unit_spec]))
    rw [← hx.unit_spec, chineseRemainderProd, MulChar.ofUnitHom_coe, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, hcrt, MonoidHom.mul_apply, MonoidHom.comp_apply,
      MonoidHom.comp_apply, MonoidHom.coe_fst, MonoidHom.coe_snd, Units.val_mul,
      MulChar.coe_toUnitHom, MulChar.coe_toUnitHom, IsUnit.unit_spec, IsUnit.unit_spec]
  · have hnx : ¬ IsUnit x := fun hx ↦ hab <| Prod.isUnit_iff.mp <| by
      simpa only [x, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        RingEquiv.apply_symm_apply] using
        ((ZMod.chineseRemainder h : ZMod (m * n) →+* ZMod m × ZMod n).isUnit_map hx)
    rw [(chineseRemainderProd h χ₁ χ₂).map_nonunit hnx]
    by_cases ha : IsUnit a
    · rw [χ₂.map_nonunit (fun hb ↦ hab ⟨ha, hb⟩), mul_zero]
    · rw [χ₁.map_nonunit ha, zero_mul]

/-- The Chinese Remainder multiplicative equivalence
$\mathcal{X}(R, m) \times \mathcal{X}(R, n) \simeq^\times \mathcal{X}(R, mn)$ for coprime moduli
$m, n \in \mathbb{N}$ (including boundary cases $m = 0$ or $n = 0$). -/
noncomputable def chineseRemainderMulEquiv (h : m.Coprime n) :
    DirichletCharacter R m × DirichletCharacter R n ≃* DirichletCharacter R (m * n) where
  toFun p := chineseRemainderProd h p.1 p.2
  invFun χ :=
    (MulChar.ofUnitHom <| (χ.toUnitHom.comp (crtUnitsEquiv h).symm.toMonoidHom).comp
        (MonoidHom.inl (ZMod m)ˣ (ZMod n)ˣ),
      MulChar.ofUnitHom <| (χ.toUnitHom.comp (crtUnitsEquiv h).symm.toMonoidHom).comp
        (MonoidHom.inr (ZMod m)ˣ (ZMod n)ˣ))
  left_inv p := Prod.ext
    (MulChar.ext fun u ↦ by
      rw [MulChar.ofUnitHom_coe, MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.inl_apply,
        MulEquiv.coe_toMonoidHom, MulChar.coe_toUnitHom]
      exact (chineseRemainderProd_chineseRemainder_symm h p.1 p.2 u 1).trans
        (by rw [p.2.map_one, mul_one]))
    (MulChar.ext fun v ↦ by
      rw [MulChar.ofUnitHom_coe, MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.inr_apply,
        MulEquiv.coe_toMonoidHom, MulChar.coe_toUnitHom]
      exact (chineseRemainderProd_chineseRemainder_symm h p.1 p.2 1 v).trans
        (by rw [p.1.map_one, one_mul]))
  right_inv χ := by
    ext w; dsimp only
    rw [chineseRemainderProd_def, MulChar.mul_apply,
      ← MulChar.coe_toUnitHom (changeLevel _ _), ← MulChar.coe_toUnitHom (changeLevel _ _),
      changeLevel_toUnitHom, changeLevel_toUnitHom, MonoidHom.comp_apply, MonoidHom.comp_apply,
      MulChar.coe_toUnitHom, MulChar.coe_toUnitHom, MulChar.ofUnitHom_coe, MulChar.ofUnitHom_coe,
      MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.inl_apply,
      MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.inr_apply,
      MulEquiv.coe_toMonoidHom, ← crtUnitsEquiv_apply_fst h w, ← crtUnitsEquiv_apply_snd h w,
      MulChar.coe_toUnitHom, MulChar.coe_toUnitHom, ← map_mul, ← Units.val_mul,
      ← map_mul (crtUnitsEquiv h).symm, Prod.mk_mul_mk, mul_one, one_mul, Prod.mk.eta,
      MulEquiv.symm_apply_apply]
  map_mul' p q := chineseRemainderProd_mul h p.1 q.1 p.2 q.2

/-- Forward-map characterization of `DirichletCharacter.chineseRemainderMulEquiv`. -/
theorem chineseRemainderMulEquiv_def (h : m.Coprime n) :
    (chineseRemainderMulEquiv (R := R) h :
        DirichletCharacter R m × DirichletCharacter R n → DirichletCharacter R (m * n)) =
      fun p ↦ chineseRemainderProd h p.1 p.2 := by rfl

/-- Evaluation of `DirichletCharacter.chineseRemainderMulEquiv h` on a character pair. -/
@[simp, grind =]
theorem chineseRemainderMulEquiv_apply (h : m.Coprime n)
    (p : DirichletCharacter R m × DirichletCharacter R n) :
    chineseRemainderMulEquiv h p = chineseRemainderProd h p.1 p.2 := by rfl

/-- Applying `(chineseRemainderMulEquiv h).symm` to `chineseRemainderProd h χ₁ χ₂` recovers
`(χ₁, χ₂)`. -/
@[simp]
theorem chineseRemainderMulEquiv_symm_chineseRemainderProd (h : m.Coprime n)
    (χ₁ : DirichletCharacter R m) (χ₂ : DirichletCharacter R n) :
    (chineseRemainderMulEquiv h).symm (chineseRemainderProd h χ₁ χ₂) = (χ₁, χ₂) :=
  (chineseRemainderMulEquiv h).symm_apply_apply (χ₁, χ₂)

/-- The $m$-component of `chineseRemainderProd h χ₁ χ₂` along the exact divisor $m \parallel mn$
is $\chi_1$. -/
@[simp]
theorem exactDivisorFst_chineseRemainderProd (h : m.Coprime n) (hm : m ∥ m * n)
    (χ₁ : DirichletCharacter R m) (χ₂ : DirichletCharacter R n) :
    exactDivisorFst hm (chineseRemainderProd h χ₁ χ₂) = χ₁ := by
  have hdiv : m * n / m = n := Nat.mul_div_cancel_left n hm.pos
  have hcast : ∀ (k : ℕ) (hk : k = n) (hd : k ∣ m * n) (ψ : DirichletCharacter R n),
      exactDivisorFst hm (changeLevel (Nat.dvd_mul_left n m) ψ) =
        exactDivisorFst hm (changeLevel hd (hk ▸ ψ)) := by rintro k rfl hd ψ; rfl
  rw [chineseRemainderProd_def, exactDivisorFst_mul, exactDivisorFst_changeLevel_left,
    hcast (m * n / m) hdiv (Nat.div_dvd_of_dvd hm.dvd) χ₂, exactDivisorFst_changeLevel_right,
    mul_one]

end ChineseRemainder

/-! ### Conductor and primitivity factorization -/

section ConductorSplitting

variable {R : Type*} [CommMonoidWithZero R]

/-- Along an exact divisor $Q \parallel N$, the conductors of the $Q$-component and the
$(N / Q)$-component multiply to the conductor of $\chi$. -/
theorem conductor_exactDivisorFst_mul_snd {Q N : ℕ} (h : Q ∥ N) (χ : DirichletCharacter R N) :
    (exactDivisorFst h χ).conductor * (exactDivisorSnd h χ).conductor = χ.conductor := by
  rcases eq_or_ne N 0 with rfl | hN
  · obtain rfl := TauCeti.Nat.isExactDivisor_zero_iff.mp h
    rw [conductor_eq_zero_iff_level_eq_zero.mpr (Nat.zero_div 1),
      conductor_eq_zero_iff_level_eq_zero.mpr rfl, mul_zero]
  · have : NeZero N := ⟨hN⟩
    have hcop : (changeLevel h.dvd (exactDivisorFst h χ)).conductor.Coprime
        (changeLevel (Nat.div_dvd_of_dvd h.dvd) (exactDivisorSnd h χ)).conductor := by
      rw [conductor_changeLevel, conductor_changeLevel]
      exact (h.coprime.coprime_dvd_left (exactDivisorFst h χ).conductor_dvd_level).coprime_dvd_right
        (exactDivisorSnd h χ).conductor_dvd_level
    have hmul := conductor_mul_of_coprime hcop
    rw [← eq_changeLevel_exactDivisorFst_mul_snd h χ, conductor_changeLevel,
      conductor_changeLevel] at hmul
    exact hmul.symm

/-- Along $Q \parallel N$, the conductor of $\chi_Q$ equals $\gcd(f(\chi), Q)$. -/
@[simp]
theorem conductor_exactDivisorFst {Q N : ℕ} (h : Q ∥ N) (χ : DirichletCharacter R N) :
    (exactDivisorFst h χ).conductor = Nat.gcd χ.conductor Q := by
  rw [← conductor_exactDivisorFst_mul_snd h χ]
  have hcop : Nat.Coprime (exactDivisorSnd h χ).conductor Q :=
    h.coprime.symm.coprime_dvd_left (exactDivisorSnd h χ).conductor_dvd_level
  rw [mul_comm, hcop.gcd_mul_left_cancel, Nat.gcd_eq_left (exactDivisorFst h χ).conductor_dvd_level]

/-- Along $Q \parallel N$, the conductor of $\chi_{N/Q}$ equals $\gcd(f(\chi), N / Q)$. -/
@[simp]
theorem conductor_exactDivisorSnd {Q N : ℕ} (h : Q ∥ N) (χ : DirichletCharacter R N) :
    (exactDivisorSnd h χ).conductor = Nat.gcd χ.conductor (N / Q) := by
  rw [← conductor_exactDivisorFst_mul_snd h χ]
  have hcop : Nat.Coprime (exactDivisorFst h χ).conductor (N / Q) :=
    h.coprime.coprime_dvd_left (exactDivisorFst h χ).conductor_dvd_level
  rw [hcop.gcd_mul_left_cancel, Nat.gcd_eq_left (exactDivisorSnd h χ).conductor_dvd_level]

/-- Along $Q \parallel N$, the $Q$-component $\chi_Q$ is primitive if and only if
$Q \mid f(\chi)$. -/
@[simp]
theorem isPrimitive_exactDivisorFst_iff {Q N : ℕ} (h : Q ∥ N) (χ : DirichletCharacter R N) :
    (exactDivisorFst h χ).IsPrimitive ↔ Q ∣ χ.conductor := by
  rw [isPrimitive_def, conductor_exactDivisorFst, Nat.gcd_eq_right_iff_dvd]

/-- Along $Q \parallel N$, the $(N / Q)$-component $\chi_{N/Q}$ is primitive if and only if
$N / Q \mid f(\chi)$. -/
@[simp]
theorem isPrimitive_exactDivisorSnd_iff {Q N : ℕ} (h : Q ∥ N) (χ : DirichletCharacter R N) :
    (exactDivisorSnd h χ).IsPrimitive ↔ N / Q ∣ χ.conductor := by
  rw [isPrimitive_def, conductor_exactDivisorSnd, Nat.gcd_eq_right_iff_dvd]

/-- Along an exact divisor $Q \parallel N$, a Dirichlet character $\chi$ modulo $N$ is primitive
if and only if both its $Q$-component and its $(N / Q)$-component are primitive. -/
theorem isPrimitive_iff_exactDivisor {Q N : ℕ} (h : Q ∥ N) (χ : DirichletCharacter R N) :
    χ.IsPrimitive ↔ (exactDivisorFst h χ).IsPrimitive ∧ (exactDivisorSnd h χ).IsPrimitive := by
  refine ⟨fun hχ ↦ ?_, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · rw [isPrimitive_def] at hχ
    exact ⟨(isPrimitive_exactDivisorFst_iff h χ).mpr (by rw [hχ]; exact h.dvd),
      (isPrimitive_exactDivisorSnd_iff h χ).mpr (by rw [hχ]; exact Nat.div_dvd_of_dvd h.dvd)⟩
  · rw [isPrimitive_def] at h₁ h₂ ⊢
    rw [← conductor_exactDivisorFst_mul_snd h χ, h₁, h₂, Nat.mul_div_cancel' h.dvd]

/-- Across coprime moduli, `(chineseRemainderProd h χ₁ χ₂).conductor` factors multiplicatively. -/
@[simp]
theorem conductor_chineseRemainderProd {m n : ℕ} (h : m.Coprime n)
    (χ₁ : DirichletCharacter R m) (χ₂ : DirichletCharacter R n) :
    (chineseRemainderProd h χ₁ χ₂).conductor = χ₁.conductor * χ₂.conductor := by
  rcases eq_or_ne m 0 with rfl | hm0
  · obtain rfl : n = 1 := (Nat.coprime_zero_left n).mp h
    rw [conductor_eq_zero_iff_level_eq_zero.mpr (zero_mul 1),
      conductor_eq_zero_iff_level_eq_zero.mpr rfl, zero_mul]
  rcases eq_or_ne n 0 with rfl | hn0
  · obtain rfl : m = 1 := (Nat.coprime_zero_right m).mp h
    rw [conductor_eq_zero_iff_level_eq_zero.mpr (mul_zero 1),
      conductor_eq_zero_iff_level_eq_zero.mpr rfl, mul_zero]
  have : NeZero (m * n) := ⟨Nat.mul_ne_zero hm0 hn0⟩
  have hcop : (changeLevel (Nat.dvd_mul_right m n) χ₁).conductor.Coprime
      (changeLevel (Nat.dvd_mul_left n m) χ₂).conductor := by
    rw [conductor_changeLevel, conductor_changeLevel]
    exact (h.coprime_dvd_left χ₁.conductor_dvd_level).coprime_dvd_right χ₂.conductor_dvd_level
  rw [chineseRemainderProd_def, conductor_mul_of_coprime hcop, conductor_changeLevel,
    conductor_changeLevel]

/-- Across coprime moduli, the conductor of `χ₁.mul χ₂` equals $f(\chi_1)\,f(\chi_2)$. -/
theorem conductor_mul_of_coprime_level {m n : ℕ} (h : m.Coprime n)
    (χ₁ : DirichletCharacter R m) (χ₂ : DirichletCharacter R n) :
    (χ₁.mul χ₂).conductor = χ₁.conductor * χ₂.conductor := by
  have hrec : ∀ (L : ℕ) (hL : L = m * n) (ψ : DirichletCharacter R L),
      (hL ▸ ψ).conductor = ψ.conductor := by rintro L rfl ψ; rfl
  rw [← hrec (m.lcm n) h.lcm_eq_mul (χ₁.mul χ₂), lcm_eq_mul_rec_mul h χ₁ χ₂,
    conductor_chineseRemainderProd]

/-- Across coprime moduli $m, n \in \mathbb{N}$, the Chinese Remainder product
$\chi_1 \boxtimes \chi_2$ is primitive if and only if both $\chi_1$ and $\chi_2$ are primitive. -/
@[simp]
theorem isPrimitive_chineseRemainderProd_iff {m n : ℕ} (h : m.Coprime n)
    (χ₁ : DirichletCharacter R m) (χ₂ : DirichletCharacter R n) :
    (chineseRemainderProd h χ₁ χ₂).IsPrimitive ↔ χ₁.IsPrimitive ∧ χ₂.IsPrimitive := by
  rcases eq_or_ne m 0 with rfl | hm0
  · obtain rfl : n = 1 := (Nat.coprime_zero_left n).mp h
    exact iff_of_true
      ((isPrimitive_def _).mpr (conductor_eq_zero_iff_level_eq_zero.mpr (zero_mul 1)))
      ⟨(isPrimitive_def _).mpr (conductor_eq_zero_iff_level_eq_zero.mpr rfl),
        level_one χ₂ ▸ isPrimitive_one_level_one⟩
  have hm_exact : m ∥ m * n :=
    ⟨Nat.dvd_mul_right m n, by rwa [Nat.mul_div_cancel_left n (Nat.pos_of_ne_zero hm0)]⟩
  rw [isPrimitive_iff_exactDivisor hm_exact, isPrimitive_exactDivisorFst_iff,
    isPrimitive_exactDivisorSnd_iff, Nat.mul_div_cancel_left n (Nat.pos_of_ne_zero hm0),
    conductor_chineseRemainderProd]
  have hcop₁ : m.Coprime χ₂.conductor := h.coprime_dvd_right χ₂.conductor_dvd_level
  have hcop₂ : n.Coprime χ₁.conductor := h.symm.coprime_dvd_right χ₁.conductor_dvd_level
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · rw [isPrimitive_def, isPrimitive_def]
    exact ⟨Nat.dvd_antisymm χ₁.conductor_dvd_level (hcop₁.dvd_of_dvd_mul_right h₁),
      Nat.dvd_antisymm χ₂.conductor_dvd_level (hcop₂.dvd_of_dvd_mul_left h₂)⟩
  · rw [isPrimitive_def] at h₁ h₂
    exact ⟨by rw [h₁]; exact Nat.dvd_mul_right m χ₂.conductor,
      by rw [h₂]; exact Nat.dvd_mul_left n χ₁.conductor⟩

/-- Across coprime moduli $m, n \in \mathbb{N}$, the least-common-multiple product `χ₁.mul χ₂` is
primitive if and only if both $\chi_1$ and $\chi_2$ are primitive. -/
theorem isPrimitive_mul_iff_of_coprime_level {m n : ℕ} (h : m.Coprime n)
    (χ₁ : DirichletCharacter R m) (χ₂ : DirichletCharacter R n) :
    (χ₁.mul χ₂).IsPrimitive ↔ χ₁.IsPrimitive ∧ χ₂.IsPrimitive := by
  have hrec : ∀ (L : ℕ) (hL : L = m * n) (ψ : DirichletCharacter R L),
      (hL ▸ ψ).IsPrimitive ↔ ψ.IsPrimitive := by rintro L rfl ψ; rfl
  rw [← hrec (m.lcm n) h.lcm_eq_mul (χ₁.mul χ₂), lcm_eq_mul_rec_mul h χ₁ χ₂,
    isPrimitive_chineseRemainderProd_iff]

end ConductorSplitting

/-! ### Atkin–Lehner partial character involution -/

section AtkinLehner

variable {R : Type*} [CommMonoidWithZero R] {Q N : ℕ}

/-- For an exact divisor $Q \parallel N$, the Atkin–Lehner partial character involution
$W_Q^\ast : \mathcal{X}(R, N) \simeq^\times \mathcal{X}(R, N)$, defined by precomposing on unit
groups with the involutive automorphism `h.unitsInvPart` that inverts the residue modulo $Q$ and
fixes the residue modulo $N / Q$. -/
noncomputable def atkinLehner (h : Q ∥ N) :
    DirichletCharacter R N ≃* DirichletCharacter R N where
  toFun χ := MulChar.ofUnitHom (χ.toUnitHom.comp h.unitsInvPart.toMonoidHom)
  invFun χ := MulChar.ofUnitHom (χ.toUnitHom.comp h.unitsInvPart.toMonoidHom)
  left_inv χ := by
    ext u; rw [MulChar.ofUnitHom_coe, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulChar.coe_toUnitHom, MulChar.ofUnitHom_coe, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, MulChar.coe_toUnitHom, h.unitsInvPart_unitsInvPart]
  right_inv χ := by
    ext u; rw [MulChar.ofUnitHom_coe, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulChar.coe_toUnitHom, MulChar.ofUnitHom_coe, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, MulChar.coe_toUnitHom, h.unitsInvPart_unitsInvPart]
  map_mul' χ ψ := by
    ext u; simp only [MulChar.ofUnitHom_coe, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulChar.mul_apply, MulChar.toUnitHom_eq, MulChar.equivToUnitHom_mul_apply, Units.val_mul]

/-- Unfolded unit-homomorphism definition of `DirichletCharacter.atkinLehner`. -/
theorem atkinLehner_def (h : Q ∥ N) (χ : DirichletCharacter R N) :
    atkinLehner h χ = MulChar.ofUnitHom (χ.toUnitHom.comp h.unitsInvPart.toMonoidHom) := by rfl

/-- Unit-homomorphism characterization of `DirichletCharacter.atkinLehner` via
`MulChar.equivToUnitHom`. -/
@[simp, grind =]
theorem equivToUnitHom_atkinLehner (h : Q ∥ N) (χ : DirichletCharacter R N) :
    MulChar.equivToUnitHom (atkinLehner h χ) =
      (MulChar.equivToUnitHom χ).comp h.unitsInvPart.toMonoidHom := by
  simp only [atkinLehner_def, MulChar.toUnitHom_eq, MulChar.ofUnitHom_eq, Equiv.apply_symm_apply]

/-- On unit homomorphisms, `atkinLehner h χ` precomposes `χ.toUnitHom` with `h.unitsInvPart`. -/
@[grind =]
theorem atkinLehner_toUnitHom (h : Q ∥ N) (χ : DirichletCharacter R N) :
    (atkinLehner h χ).toUnitHom = χ.toUnitHom.comp h.unitsInvPart.toMonoidHom :=
  equivToUnitHom_atkinLehner h χ

/-- Evaluation of `atkinLehner h χ` at a unit `u : (ZMod N)ˣ`. -/
@[simp, grind =]
theorem atkinLehner_apply_unit (h : Q ∥ N) (χ : DirichletCharacter R N) (u : (ZMod N)ˣ) :
    atkinLehner h χ u = χ (h.unitsInvPart u : ZMod N) := by
  rw [← MulChar.coe_toUnitHom, atkinLehner_toUnitHom]; rfl

/-- The Atkin–Lehner $Q$-twist equivalence is self-inverse (`symm` equals itself). -/
@[simp]
theorem atkinLehner_symm (h : Q ∥ N) : (atkinLehner (R := R) h).symm = atkinLehner h := by rfl

/-- `atkinLehner h` is an involution on `DirichletCharacter R N`. -/
@[simp]
theorem atkinLehner_atkinLehner (h : Q ∥ N) (χ : DirichletCharacter R N) :
    atkinLehner h (atkinLehner h χ) = χ := (atkinLehner h).left_inv χ

/-- At the trivial exact divisor $1 \parallel N$, `atkinLehner` is the identity. -/
@[simp]
theorem atkinLehner_one_divisor (h : 1 ∥ N) (χ : DirichletCharacter R N) :
    atkinLehner h χ = χ := by
  ext u; rw [atkinLehner_apply_unit, h.unitsInvPart_one, MulEquiv.refl_apply]

/-- At the full exact divisor $N \parallel N$ ($N \ge 1$), `atkinLehner` is character inversion
$\chi \mapsto \chi^{-1}$ (the Fricke twist). -/
@[simp]
theorem atkinLehner_self (h : N ∥ N) (χ : DirichletCharacter R N) : atkinLehner h χ = χ⁻¹ := by
  ext u; rw [atkinLehner_apply_unit, h.unitsInvPart_self, MulEquiv.inv_apply,
    ← MulChar.coe_toUnitHom, map_inv, MulChar.inv_apply_eq_inv, ← MulChar.coe_toUnitHom,
    Ring.inverse_unit]

/-- The $Q$-component of the Atkin–Lehner $Q$-twist is the inverse of the $Q$-component. -/
@[simp]
theorem exactDivisorFst_atkinLehner (h : Q ∥ N) (χ : DirichletCharacter R N) :
    exactDivisorFst h (atkinLehner h χ) = (exactDivisorFst h χ)⁻¹ := by
  ext u
  have hu : h.unitsInvPart (h.unitsEquivProd.symm (u, 1)) = h.unitsEquivProd.symm (u⁻¹, 1) := by
    symm; refine h.eq_unitsInvPart_iff.mpr ⟨?_, ?_⟩
    · rw [← h.unitsEquivProd_apply_fst, ← h.unitsEquivProd_apply_fst,
        MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    · rw [← h.unitsEquivProd_apply_snd, ← h.unitsEquivProd_apply_snd,
        MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  rw [exactDivisorFst_apply_unit, atkinLehner_apply_unit, hu, ← exactDivisorFst_apply_unit,
    ← MulChar.coe_toUnitHom, map_inv, MulChar.inv_apply_eq_inv, ← MulChar.coe_toUnitHom,
    Ring.inverse_unit]

/-- The $(N / Q)$-component of the Atkin–Lehner $Q$-twist equals $\chi_{N/Q}$. -/
@[simp]
theorem exactDivisorSnd_atkinLehner (h : Q ∥ N) (χ : DirichletCharacter R N) :
    exactDivisorSnd h (atkinLehner h χ) = exactDivisorSnd h χ := by
  ext v
  have hv : h.unitsInvPart (h.unitsEquivProd.symm (1, v)) = h.unitsEquivProd.symm (1, v) := by
    symm; refine h.eq_unitsInvPart_iff.mpr ⟨?_, rfl⟩
    rw [← h.unitsEquivProd_apply_fst, MulEquiv.apply_symm_apply, inv_one]
  rw [exactDivisorSnd_apply_unit, atkinLehner_apply_unit, hv, ← exactDivisorSnd_apply_unit]

/-- On a character factored as $\mathrm{Ind}_Q^N(\psi) \cdot \mathrm{Ind}_{N/Q}^N(\varphi)$,
`atkinLehner h` inverts $\psi$ and fixes $\varphi$. -/
theorem atkinLehner_changeLevel_mul (h : Q ∥ N) (ψ : DirichletCharacter R Q)
    (φ : DirichletCharacter R (N / Q)) :
    atkinLehner h (changeLevel h.dvd ψ * changeLevel (Nat.div_dvd_of_dvd h.dvd) φ) =
      changeLevel h.dvd ψ⁻¹ * changeLevel (Nat.div_dvd_of_dvd h.dvd) φ := by
  apply (exactDivisorMulEquiv h).injective
  ext1 <;> simp only [exactDivisorMulEquiv_apply_fst, exactDivisorMulEquiv_apply_snd,
    exactDivisorFst_atkinLehner, exactDivisorSnd_atkinLehner, exactDivisorFst_mul,
    exactDivisorSnd_mul, exactDivisorFst_changeLevel_left, exactDivisorFst_changeLevel_right,
    exactDivisorSnd_changeLevel_left, exactDivisorSnd_changeLevel_right, mul_one, one_mul]

/-- Composing the Atkin–Lehner twist at $Q \parallel N$ ($N \neq 0$) with the twist at the
complementary exact divisor $N / Q \parallel N$ yields global character inversion $\chi^{-1}$. -/
theorem atkinLehner_div_atkinLehner (h : Q ∥ N) (hN : N ≠ 0) (χ : DirichletCharacter R N) :
    atkinLehner (h.div hN) (atkinLehner h χ) = χ⁻¹ := by
  ext u
  have hdiv : N / (N / Q) = Q := Nat.div_div_self h.dvd hN
  have hu' : u⁻¹ = h.unitsInvPart ((h.div hN).unitsInvPart u) := by
    refine h.eq_unitsInvPart_iff.mpr ⟨?_, ?_⟩
    · rw [map_inv, inv_inj]
      have hright := (h.div hN).unitsMap_unitsInvPart_right u
      have hcast : ∀ (K : ℕ) (hK : K = Q) (hd : K ∣ N),
          ZMod.unitsMap hd ((h.div hN).unitsInvPart u) = ZMod.unitsMap hd u →
          ZMod.unitsMap h.dvd ((h.div hN).unitsInvPart u) = ZMod.unitsMap h.dvd u := by
        rintro K rfl hd heq; exact heq
      exact (hcast (N / (N / Q)) hdiv (Nat.div_dvd_of_dvd (h.div hN).dvd) hright).symm
    · rw [map_inv, (h.div hN).unitsMap_unitsInvPart_left]
  rw [atkinLehner_apply_unit, atkinLehner_apply_unit, ← hu', ← MulChar.coe_toUnitHom, map_inv,
    MulChar.inv_apply_eq_inv, ← MulChar.coe_toUnitHom, Ring.inverse_unit]

/-- The Atkin–Lehner $Q$-twist preserves evaluation at $-1$. -/
@[simp]
theorem atkinLehner_apply_neg_one (h : Q ∥ N) (χ : DirichletCharacter R N) :
    atkinLehner h χ (-1) = χ (-1) := by
  have hneg : h.unitsInvPart (-1) = -1 := by
    symm; refine h.eq_unitsInvPart_iff.mpr ⟨Units.ext ?_, rfl⟩
    rw [← map_inv, ZMod.unitsMap_val, ZMod.unitsMap_val]
    have hneg_inv : ((-1 : (ZMod N)ˣ)⁻¹ : (ZMod N)ˣ) = -1 := Units.ext (by simp)
    rw [hneg_inv]
  exact (atkinLehner_apply_unit h χ (-1)).trans (by rw [hneg, Units.val_neg, Units.val_one])

/-- The Atkin–Lehner $Q$-twist preserves the conductor of every Dirichlet character. -/
@[simp]
theorem conductor_atkinLehner (h : Q ∥ N) (χ : DirichletCharacter R N) :
    (atkinLehner h χ).conductor = χ.conductor := by
  rw [← conductor_exactDivisorFst_mul_snd h (atkinLehner h χ), exactDivisorFst_atkinLehner,
    exactDivisorSnd_atkinLehner, conductor_inv, conductor_exactDivisorFst_mul_snd]

/-- A Dirichlet character modulo $N$ factors through $d$ after an Atkin–Lehner $Q$-twist if and
only if it already factors through $d$. -/
@[simp]
theorem factorsThrough_atkinLehner_iff (h : Q ∥ N) (χ : DirichletCharacter R N) {d : ℕ} :
    (atkinLehner h χ).FactorsThrough d ↔ χ.FactorsThrough d := by
  rcases eq_or_ne N 0 with rfl | hN
  · obtain rfl := TauCeti.Nat.isExactDivisor_zero_iff.mp h; rw [atkinLehner_one_divisor]
  · have : NeZero N := ⟨hN⟩
    by_cases hd : d ∣ N
    · rw [← mem_conductorSet_iff, ← mem_conductorSet_iff, mem_conductorSet_iff_conductor_dvd _ hd,
        mem_conductorSet_iff_conductor_dvd _ hd, conductor_atkinLehner]
    · exact iff_of_false (mt FactorsThrough.dvd hd) (mt FactorsThrough.dvd hd)

/-- The Atkin–Lehner $Q$-twist preserves primitivity of Dirichlet characters. -/
@[simp]
theorem isPrimitive_atkinLehner_iff (h : Q ∥ N) (χ : DirichletCharacter R N) :
    (atkinLehner h χ).IsPrimitive ↔ χ.IsPrimitive := by
  rw [isPrimitive_def, isPrimitive_def, conductor_atkinLehner]

end AtkinLehner

section AtkinLehnerParity

variable {S : Type*} [CommRing S] {Q N : ℕ}

/-- The Atkin–Lehner $Q$-twist preserves evenness of Dirichlet characters. -/
@[simp]
theorem even_atkinLehner_iff (h : Q ∥ N) (χ : DirichletCharacter S N) :
    (atkinLehner h χ).Even ↔ χ.Even := by rw [Even, Even, atkinLehner_apply_neg_one]

/-- The Atkin–Lehner $Q$-twist preserves oddness of Dirichlet characters. -/
@[simp]
theorem odd_atkinLehner_iff (h : Q ∥ N) (χ : DirichletCharacter S N) :
    (atkinLehner h χ).Odd ↔ χ.Odd := by rw [Odd, Odd, atkinLehner_apply_neg_one]

end AtkinLehnerParity

/-! ### Composite-level Atkin–Lehner witnesses at $N = 15$, $Q = 5$ -/

section CompositeWitnesses

/-- $5$ is an exact divisor of the composite modulus $15$. -/
theorem isExactDivisor_five_fifteen : 5 ∥ 15 := ⟨by decide, by decide⟩

private def quadCharThreeInt : DirichletCharacter ℤ 3 where
  toFun x := if x = 0 then 0 else if x = 1 then 1 else -1
  map_one' := by decide
  map_mul' := by decide
  map_nonunit' := by decide

private noncomputable def quadCharThree : DirichletCharacter ℂ 3 :=
  quadCharThreeInt.ringHomComp (Int.castRingHom ℂ)

private theorem isPrimitive_quadCharThree : quadCharThree.IsPrimitive := by
  rw [quadCharThree, isPrimitive_ringHomComp_iff _ _ Int.cast_injective, isPrimitive_def]
  simpa only [pow_one] using
    conductor_eq_prime_pow_of_emod_eq_of_apply_ne_apply (p := 3) (k := 1) (by decide)
      quadCharThreeInt (a := 1) (b := 2) isCoprime_one_left ⟨-1, 1, by decide⟩ (by decide)
      (by decide)

private def quadCharFiveInt : DirichletCharacter ℤ 5 where
  toFun x := if x = 0 then 0 else if x = 1 ∨ x = 4 then 1 else -1
  map_one' := by decide
  map_mul' := by decide
  map_nonunit' := by decide

private noncomputable def quadCharFive : DirichletCharacter ℂ 5 :=
  quadCharFiveInt.ringHomComp (Int.castRingHom ℂ)

private theorem isPrimitive_quadCharFive : quadCharFive.IsPrimitive := by
  rw [quadCharFive, isPrimitive_ringHomComp_iff _ _ Int.cast_injective, isPrimitive_def]
  simpa only [pow_one] using
    conductor_eq_prime_pow_of_emod_eq_of_apply_ne_apply (p := 5) (k := 1) (by decide)
      quadCharFiveInt (a := 1) (b := 2) isCoprime_one_left ⟨-2, 1, by decide⟩ (by decide)
      (by decide)

private theorem quadCharFive_inv : quadCharFive⁻¹ = quadCharFive := by
  have hquad : quadCharFiveInt.IsQuadratic := fun x ↦ by fin_cases x <;> decide
  exact (hquad.comp (Int.castRingHom ℂ)).inv

private def logFive : (ZMod 5)ˣ →* Multiplicative (ZMod 4) where
  toFun u := Multiplicative.ofAdd
    (if (u : ZMod 5) = 1 then 0 else if (u : ZMod 5) = 2 then 1
      else if (u : ZMod 5) = 4 then 2 else 3)
  map_one' := by decide
  map_mul' := by decide

private def complexUnitI : ℂˣ := ⟨Complex.I, -Complex.I, by simp, by simp⟩

private def powUnitI : Multiplicative (ZMod 4) →* ℂˣ where
  toFun x := complexUnitI ^ (Multiplicative.toAdd x).val
  map_one' := rfl
  map_mul' x y := by
    have h4 : complexUnitI ^ 4 = 1 := Units.ext (by simp [complexUnitI, pow_succ])
    rw [toAdd_mul, ZMod.val_add]
    conv_rhs =>
      rw [← pow_add, ← Nat.div_add_mod ((Multiplicative.toAdd x).val +
        (Multiplicative.toAdd y).val) 4, pow_add, pow_mul, h4, one_pow, one_mul]

private noncomputable def quarticCharFive : DirichletCharacter ℂ 5 :=
  MulChar.ofUnitHom (powUnitI.comp logFive)

private theorem quarticCharFive_two : quarticCharFive (2 : ZMod 5) = Complex.I := by
  let u₂ : (ZMod 5)ˣ := ZMod.unitOfCoprime 2 (by decide)
  have hu₂ : (u₂ : ZMod 5) = 2 := rfl
  rw [← hu₂, quarticCharFive, MulChar.ofUnitHom_coe, MonoidHom.comp_apply]
  have hlog : logFive u₂ = Multiplicative.ofAdd (1 : ZMod 4) := by decide
  rw [hlog]
  change (complexUnitI ^ (1 : ZMod 4).val : ℂ) = Complex.I
  rw [show (1 : ZMod 4).val = 1 by decide, pow_one]; rfl

private theorem isPrimitive_quarticCharFive : quarticCharFive.IsPrimitive := by
  rw [isPrimitive_def]
  have hc := conductor_eq_prime_pow_of_emod_eq_of_apply_ne_apply (p := 5) (k := 1)
    (by decide) quarticCharFive (a := 1) (b := 2) isCoprime_one_left ⟨-2, 1, by decide⟩
    (by decide) ?_
  · simpa only [pow_one] using hc
  · rw [Int.cast_one, quarticCharFive.map_one]
    change (1 : ℂ) ≠ quarticCharFive (2 : ZMod 5)
    rw [quarticCharFive_two]
    exact fun h ↦ one_ne_zero (α := ℝ) (by simpa using congrArg Complex.re h)

private theorem quarticCharFive_inv_ne : quarticCharFive⁻¹ ≠ quarticCharFive := by
  intro heq
  have hu : IsUnit (2 : ZMod 5) := ⟨ZMod.unitOfCoprime 2 (by decide), rfl⟩
  have hmul : quarticCharFive (2 : ZMod 5) * quarticCharFive⁻¹ (2 : ZMod 5) = 1 := by
    rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hu]
  rw [heq, quarticCharFive_two, Complex.I_mul_I] at hmul
  have htwo : (1 : ℂ) + 1 = 0 := add_eq_zero_iff_eq_neg.mpr hmul.symm
  rw [one_add_one_eq_two] at htwo
  exact two_ne_zero htwo

/-- At composite modulus $N = 15$ and exact divisor $Q = 5 \parallel 15$, there exists a primitive
complex Dirichlet character modulo $15$ fixed by the Atkin–Lehner $5$-twist. -/
theorem exists_isPrimitive_and_atkinLehner_five_fifteen_eq (h5 : 5 ∥ 15) :
    ∃ χ : DirichletCharacter ℂ 15, χ.IsPrimitive ∧ atkinLehner h5 χ = χ := by
  have hcop : (5 : ℕ).Coprime 3 := by decide
  refine ⟨chineseRemainderProd hcop quadCharFive quadCharThree,
    (isPrimitive_chineseRemainderProd_iff hcop quadCharFive quadCharThree).mpr
      ⟨isPrimitive_quadCharFive, isPrimitive_quadCharThree⟩, ?_⟩
  rw [chineseRemainderProd_def, atkinLehner_changeLevel_mul h5 quadCharFive quadCharThree,
    quadCharFive_inv]

/-- At composite modulus $N = 15$ and exact divisor $Q = 5 \parallel 15$, there exists a complex
Dirichlet character modulo $15$ fixed by the Atkin–Lehner $5$-twist. -/
theorem exists_atkinLehner_five_fifteen_eq (h5 : 5 ∥ 15) :
    ∃ χ : DirichletCharacter ℂ 15, atkinLehner h5 χ = χ := by
  obtain ⟨χ, -, hχ⟩ := exists_isPrimitive_and_atkinLehner_five_fifteen_eq h5
  exact ⟨χ, hχ⟩

/-- At composite modulus $N = 15$ and exact divisor $Q = 5 \parallel 15$, there exists a primitive
complex Dirichlet character $\psi$ modulo $15$ satisfying $W_5^\ast(\psi) \neq \psi$. -/
theorem exists_isPrimitive_and_atkinLehner_five_fifteen_ne (h5 : 5 ∥ 15) :
    ∃ ψ : DirichletCharacter ℂ 15, ψ.IsPrimitive ∧ atkinLehner h5 ψ ≠ ψ := by
  have hcop : (5 : ℕ).Coprime 3 := by decide
  refine ⟨chineseRemainderProd hcop quarticCharFive quadCharThree,
    (isPrimitive_chineseRemainderProd_iff hcop quarticCharFive quadCharThree).mpr
      ⟨isPrimitive_quarticCharFive, isPrimitive_quadCharThree⟩, fun heq ↦ ?_⟩
  have hfst := congrArg (exactDivisorFst h5) heq
  rw [exactDivisorFst_atkinLehner,
    exactDivisorFst_chineseRemainderProd hcop h5 quarticCharFive quadCharThree] at hfst
  exact quarticCharFive_inv_ne hfst

end CompositeWitnesses

end DirichletCharacter
