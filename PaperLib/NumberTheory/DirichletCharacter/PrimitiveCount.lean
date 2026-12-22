module

public import PaperLib.NumberTheory.DirichletCharacter.Decomposition
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ArithmeticFunction.Totient
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

import TauCeti.NumberTheory.DirichletCharacter.Dyadic.Basic

/-!
# Conductor Stratification and Möbius Enumeration of Primitive Dirichlet Characters

Every $R$-valued Dirichlet character $\chi$ at a positive modulus $N \ge 1$ (`[NeZero N]`) has a
unique conductor $f(\chi) \mid N$ and arises by level-raising from a unique primitive character
$\chi^\ast$ modulo $f(\chi)$. This module packages that canonical decomposition into a set
bijection over the divisors of $N$ and establishes the enumeration theory of primitive Dirichlet
characters via Möbius inversion and Chinese Remainder multiplicativity:

1. **Primitive character set, count, finite set, and arithmetic function**: defines
   `DirichletCharacter.primitiveSet`, `DirichletCharacter.primitiveCard`,
   `DirichletCharacter.primitiveFinset` (over integral domains), and the integer-valued arithmetic
   function `DirichletCharacter.intPrimitiveCardArithFun` alongside
   `ArithmeticFunction.totient`.
2. **Conductor stratification bijection and divisor-sum identity**: constructs
   `DirichletCharacter.conductorStratificationEquiv` over arbitrary commutative monoids with zero
   for $N \ge 1$, deducing
   $\sum_{d \mid N} \psi_{\mathrm{prim}}(R, d) = \lvert\mathcal{X}(R, N)\rvert$
   over integral domains, $\sum_{d \mid N} \psi_{\mathrm{prim}}(R, d) = \varphi(N)$ when $R$
   contains enough roots of unity of order $\exp((\mathbb{Z}/N\mathbb{Z})^\times)$, and its
   unconditional specialization to $R = \mathbb{C}$.
3. **Möbius formula, coprime multiplicativity, and prime-power closed forms**: proves
   $\Psi_{\mathrm{prim}} \ast \zeta = \varphi$ and $\Psi_{\mathrm{prim}} = \varphi \ast \mu$ in
   `ArithmeticFunction ℤ`, restricts `DirichletCharacter.chineseRemainderMulEquiv` to
   `DirichletCharacter.primitiveChineseRemainderEquiv` to obtain coprime multiplicativity of
   `DirichletCharacter.primitiveCard` over any commutative monoid with zero, and derives the exact
   prime and prime-power formulas $\psi_{\mathrm{prim}}(\mathbb{C}, p) = p - 2$ and
   $\psi_{\mathrm{prim}}(\mathbb{C}, p^k) = \varphi(p^k) - \varphi(p^{k-1}) = p^{k-2}(p - 1)^2$
   for $k \ge 2$.
4. **Existence characterization and composite witnesses**: establishes the equivalence (`iff`s and
   `List.TFAE`) between existence of a primitive complex Dirichlet character modulo $N \ge 1$,
   positivity $\psi_{\mathrm{prim}}(\mathbb{C}, N) > 0$, $N \not\equiv 2 \pmod{4}$, and
   $v_2(N) \neq 1$, together with explicit composite-modulus evaluations at $N = 6, 12, 15$.

## Main declarations

- `ArithmeticFunction.totient`, `ArithmeticFunction.isMultiplicative_totient`: Euler's totient
  function packaged in `ArithmeticFunction ℕ`.
- `DirichletCharacter.primitiveSet`, `DirichletCharacter.primitiveCard`,
  `DirichletCharacter.primitiveFinset`, `DirichletCharacter.intPrimitiveCardArithFun`: primitive
  character subset, cardinality, finite set, and integer arithmetic function.
- `DirichletCharacter.conductorStratificationEquiv`,
  `DirichletCharacter.sum_divisors_primitiveCard`,
  `DirichletCharacter.sum_divisors_primitiveCard_eq_totient`,
  `DirichletCharacter.sum_divisors_primitiveCard_complex`: conductor stratification equivalence
  and divisor-sum identities.
- `DirichletCharacter.intPrimitiveCardArithFun_mul_zeta`,
  `DirichletCharacter.intPrimitiveCardArithFun_eq_totient_mul_moebius`,
  `DirichletCharacter.int_primitiveCard_complex_eq_sum_moebius_mul_totient`,
  `DirichletCharacter.int_primitiveCard_complex_eq_sum_moebius_div_mul_totient`: Dirichlet
  convolution and Möbius inversion formulas.
- `DirichletCharacter.primitiveChineseRemainderEquiv`,
  `DirichletCharacter.primitiveCard_mul_of_coprime`,
  `DirichletCharacter.isMultiplicative_intPrimitiveCardArithFun`,
  `DirichletCharacter.primitiveCard_complex_prime`,
  `DirichletCharacter.primitiveCard_complex_prime_pow`: Chinese Remainder multiplicativity and
  prime-power closed forms.
- `DirichletCharacter.exists_isPrimitive_complex_tfae`,
  `DirichletCharacter.exists_isPrimitive_complex_iff_mod_four_ne_two`,
  `DirichletCharacter.primitiveCard_complex_six`,
  `DirichletCharacter.primitiveCard_complex_twelve`,
  `DirichletCharacter.primitiveCard_complex_fifteen`: congruence characterization of moduli
  admitting primitive complex characters and composite witnesses.

## References

* Arya Chandran, Neha Elizabeth Thomas, K Vishnu Namboothiri, *A Menon-type Identity concerning
  Dirichlet characters and a generalization of the gcd function*, arXiv:2005.12509 (2020)
  (source licensed under CC BY 4.0).
-/

public section



namespace DirichletCharacter

open scoped ArithmeticFunction.Moebius

/-! ### Primitive character subset, count, finite set, and arithmetic function -/

section PrimitiveDefs

/-- The subset $\mathcal{X}_{\mathrm{prim}}(R, N)$ of primitive $R$-valued Dirichlet characters
modulo $N$. -/
def primitiveSet (R : Type*) [CommMonoidWithZero R] (N : ℕ) : Set (DirichletCharacter R N) :=
  {χ | χ.IsPrimitive}

/-- Unfolded set-comprehension definition of `DirichletCharacter.primitiveSet`. -/
theorem primitiveSet_def (R : Type*) [CommMonoidWithZero R] (N : ℕ) :
    primitiveSet R N = {χ : DirichletCharacter R N | χ.IsPrimitive} := by rfl

/-- Membership characterization for `DirichletCharacter.primitiveSet`. -/
@[simp, grind =]
theorem mem_primitiveSet_iff {R : Type*} [CommMonoidWithZero R] {N : ℕ}
    {χ : DirichletCharacter R N} :
    χ ∈ primitiveSet R N ↔ χ.IsPrimitive := by rfl

/-- The cardinality $\psi_{\mathrm{prim}}(R, N) \in \mathbb{N}$ of primitive $R$-valued Dirichlet
characters modulo $N$ (taking value $0$ if infinite). -/
noncomputable def primitiveCard (R : Type*) [CommMonoidWithZero R] (N : ℕ) : ℕ :=
  Nat.card {χ : DirichletCharacter R N // χ.IsPrimitive}

/-- Unfolded `Nat.card` definition of `DirichletCharacter.primitiveCard`. -/
theorem primitiveCard_def (R : Type*) [CommMonoidWithZero R] (N : ℕ) :
    primitiveCard R N = Nat.card {χ : DirichletCharacter R N // χ.IsPrimitive} := by rfl

/-- `primitiveCard R N` agrees with `Nat.card` of `primitiveSet R N`. -/
theorem primitiveCard_eq_natCard_primitiveSet (R : Type*) [CommMonoidWithZero R] (N : ℕ) :
    primitiveCard R N = Nat.card (primitiveSet R N) := by rfl

/-- At level $1$, the unique Dirichlet character $1$ is primitive, so
$\psi_{\mathrm{prim}}(R, 1) = 1$ over every commutative monoid with zero $R$. -/
@[simp]
theorem primitiveCard_one (R : Type*) [CommMonoidWithZero R] : primitiveCard R 1 = 1 := by
  let _ : Unique {χ : DirichletCharacter R 1 // χ.IsPrimitive} :=
    { default := ⟨1, isPrimitive_one_level_one⟩
      uniq := fun ⟨χ, _⟩ ↦ Subtype.ext (level_one χ) }
  rw [primitiveCard_def]
  exact Nat.card_unique

/-- Over any commutative monoid with zero $R$ and odd $m$, no Dirichlet character modulo $2m$ is
primitive, so $\psi_{\mathrm{prim}}(R, 2m) = 0$. -/
theorem primitiveCard_two_mul_of_odd (R : Type*) [CommMonoidWithZero R] {m : ℕ}
    (hm : _root_.Odd m) : primitiveCard R (2 * m) = 0 := by
  have hemp : IsEmpty {χ : DirichletCharacter R (2 * m) // χ.IsPrimitive} :=
    ⟨fun ⟨χ, hχ⟩ ↦ not_isPrimitive_two_mul χ hm hχ⟩
  exact Nat.card_eq_zero.mpr (Or.inl hemp)

/-- At level $2$, no Dirichlet character is primitive over any commutative monoid with zero $R$. -/
@[simp]
theorem primitiveCard_two (R : Type*) [CommMonoidWithZero R] : primitiveCard R 2 = 0 := by
  simpa only [mul_one] using primitiveCard_two_mul_of_odd R (m := 1) odd_one

end PrimitiveDefs

section PrimitiveFinset

/-- Over an integral domain $R$, the finite set of primitive $R$-valued Dirichlet characters
modulo $N$. -/
noncomputable def primitiveFinset (R : Type*) [CommRing R] [IsDomain R] (N : ℕ) :
    Finset (DirichletCharacter R N) := by
  classical exact Finset.univ.filter IsPrimitive

/-- `Finset.filter` characterization of `DirichletCharacter.primitiveFinset`. -/
theorem primitiveFinset_def (R : Type*) [CommRing R] [IsDomain R] (N : ℕ)
    [DecidablePred (IsPrimitive : DirichletCharacter R N → Prop)] :
    primitiveFinset R N = Finset.univ.filter IsPrimitive := by
  ext χ; simp [primitiveFinset]

/-- Membership characterization for `DirichletCharacter.primitiveFinset`. -/
@[simp, grind =]
theorem mem_primitiveFinset_iff {R : Type*} [CommRing R] [IsDomain R] {N : ℕ}
    {χ : DirichletCharacter R N} :
    χ ∈ primitiveFinset R N ↔ χ.IsPrimitive := by
  simp [primitiveFinset]

/-- Coercion of `DirichletCharacter.primitiveFinset R N` to `Set` equals `primitiveSet R N`. -/
@[simp]
theorem coe_primitiveFinset (R : Type*) [CommRing R] [IsDomain R] (N : ℕ) :
    (primitiveFinset R N : Set (DirichletCharacter R N)) = primitiveSet R N := by
  ext χ; simp [primitiveSet]

/-- Over an integral domain $R$, the cardinality of `primitiveFinset R N` equals
`primitiveCard R N`. -/
@[simp]
theorem card_primitiveFinset_eq_primitiveCard (R : Type*) [CommRing R] [IsDomain R] (N : ℕ) :
    (primitiveFinset R N).card = primitiveCard R N := by
  classical
  rw [primitiveFinset_def, primitiveCard_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Over an integral domain $R$, a primitive Dirichlet character modulo $N$ exists if and only if
`0 < primitiveCard R N`. -/
theorem exists_isPrimitive_iff_primitiveCard_pos {R : Type*} [CommRing R] [IsDomain R] {N : ℕ} :
    (∃ χ : DirichletCharacter R N, χ.IsPrimitive) ↔ 0 < primitiveCard R N := by
  have hfin : Finite {χ : DirichletCharacter R N // χ.IsPrimitive} := inferInstance
  rw [primitiveCard_def, Nat.card_pos_iff, nonempty_subtype, and_iff_left hfin]

end PrimitiveFinset

section ArithFun

/-- The integer-valued arithmetic function $\Psi_{\mathrm{prim}} : \mathbb{N} \to \mathbb{Z}$
vanishing at $0$ and mapping $N \ge 1$ to $(\psi_{\mathrm{prim}}(\mathbb{C}, N) : \mathbb{Z})$. -/
noncomputable def intPrimitiveCardArithFun : ArithmeticFunction ℤ where
  toFun N := if N = 0 then 0 else (primitiveCard ℂ N : ℤ)
  map_zero' := rfl

/-- Unfolded `ZeroHom` definition of `DirichletCharacter.intPrimitiveCardArithFun`. -/
theorem intPrimitiveCardArithFun_def :
    intPrimitiveCardArithFun = ⟨fun N ↦ if N = 0 then 0 else (primitiveCard ℂ N : ℤ), rfl⟩ := by
  rfl

/-- At $N = 0$, `intPrimitiveCardArithFun 0 = 0`. -/
theorem intPrimitiveCardArithFun_zero : intPrimitiveCardArithFun 0 = 0 := by rfl

/-- Evaluation of `DirichletCharacter.intPrimitiveCardArithFun` at a nonzero natural number $N$. -/
@[simp, grind =]
theorem intPrimitiveCardArithFun_apply_of_ne_zero {N : ℕ} (hN : N ≠ 0) :
    intPrimitiveCardArithFun N = (primitiveCard ℂ N : ℤ) :=
  ite_eq_right hN

/-- Evaluation of `intPrimitiveCardArithFun` at a positive modulus $N$ (`[NeZero N]`). -/
theorem intPrimitiveCardArithFun_apply_neZero (N : ℕ) [NeZero N] :
    intPrimitiveCardArithFun N = (primitiveCard ℂ N : ℤ) :=
  intPrimitiveCardArithFun_apply_of_ne_zero (NeZero.ne N)

end ArithFun

/-! ### Conductor stratification bijection and divisor-sum identity -/

section ConductorStratification

/-- For $N \ge 1$ (`[NeZero N]`) and any commutative monoid with zero $R$, the conductor
stratification equivalence $\mathcal{X}(R, N) \simeq \bigsqcup_{d \mid N}
\mathcal{X}_{\mathrm{prim}}(R, d)$ sending $\chi \mapsto (f(\chi), \chi^\ast)$ with inverse
$(d, \psi) \mapsto \mathrm{Ind}_d^N(\psi)$. -/
noncomputable def conductorStratificationEquiv (R : Type*) [CommMonoidWithZero R] (N : ℕ)
    [NeZero N] :
    DirichletCharacter R N ≃ Σ d : N.divisors,
      {ψ : DirichletCharacter R d.val // ψ.IsPrimitive} where
  toFun χ := ⟨⟨χ.conductor, Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, NeZero.ne N⟩⟩,
    ⟨χ.primitiveCharacter, χ.primitiveCharacter_isPrimitive⟩⟩
  invFun p := changeLevel (Nat.dvd_of_mem_divisors p.1.property) p.2.val
  left_inv χ := changeLevel_primitiveCharacter χ
  right_inv := fun ⟨⟨d, hd⟩, ⟨ψ, hψ⟩⟩ ↦ by
    have hdvd : d ∣ N := Nat.dvd_of_mem_divisors hd
    have aux : ∀ (c : ℕ) (hc : c ∈ N.divisors) (hdvd' : c ∣ N)
        (φ : DirichletCharacter R c) (hφ : φ.IsPrimitive),
        c = d → changeLevel hdvd' φ = changeLevel hdvd ψ →
        (⟨⟨c, hc⟩, ⟨φ, hφ⟩⟩ :
          Σ d : N.divisors, {ψ : DirichletCharacter R d.val // ψ.IsPrimitive}) =
          ⟨⟨d, hd⟩, ⟨ψ, hψ⟩⟩ := by
      rintro c hc hdvd' φ hφ rfl hlift
      obtain rfl : φ = ψ := changeLevel_injective hdvd hlift
      rfl
    exact aux _ _ _ _ _
      ((conductor_changeLevel ψ hdvd).trans ((isPrimitive_def ψ).mp hψ))
      (changeLevel_primitiveCharacter (changeLevel hdvd ψ))

/-- Forward-map characterization of `DirichletCharacter.conductorStratificationEquiv`. -/
theorem conductorStratificationEquiv_def (R : Type*) [CommMonoidWithZero R] (N : ℕ) [NeZero N] :
    (conductorStratificationEquiv R N :
        DirichletCharacter R N →
          Σ d : N.divisors, {ψ : DirichletCharacter R d.val // ψ.IsPrimitive}) =
      fun χ ↦ ⟨⟨χ.conductor, Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, NeZero.ne N⟩⟩,
        ⟨χ.primitiveCharacter, χ.primitiveCharacter_isPrimitive⟩⟩ := by rfl

/-- Evaluation of `conductorStratificationEquiv R N` at $\chi$. -/
theorem conductorStratificationEquiv_apply {R : Type*} [CommMonoidWithZero R] {N : ℕ} [NeZero N]
    (χ : DirichletCharacter R N) :
    conductorStratificationEquiv R N χ =
      ⟨⟨χ.conductor, Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, NeZero.ne N⟩⟩,
        ⟨χ.primitiveCharacter, χ.primitiveCharacter_isPrimitive⟩⟩ := by rfl

/-- First-component (conductor divisor) projection of `conductorStratificationEquiv R N χ`. -/
@[simp, grind =]
theorem conductorStratificationEquiv_apply_fst {R : Type*} [CommMonoidWithZero R] {N : ℕ}
    [NeZero N] (χ : DirichletCharacter R N) :
    ((conductorStratificationEquiv R N χ).1 : ℕ) = χ.conductor := by rfl

/-- Second-component characterization of `conductorStratificationEquiv R N χ` as the primitive
character inducing $\chi$. -/
theorem conductorStratificationEquiv_apply_snd {R : Type*} [CommMonoidWithZero R] {N : ℕ}
    [NeZero N] (χ : DirichletCharacter R N) :
    conductorStratificationEquiv_apply_fst χ ▸ (conductorStratificationEquiv R N χ).2 =
      (⟨χ.primitiveCharacter, χ.primitiveCharacter_isPrimitive⟩ :
        {ψ : DirichletCharacter R χ.conductor // ψ.IsPrimitive}) := by
  have h : conductorStratificationEquiv_apply_fst χ = rfl := rfl
  rw [h]
  rfl

/-- Inverse evaluation of `conductorStratificationEquiv R N` via
`DirichletCharacter.changeLevel`. -/
@[simp, grind =]
theorem conductorStratificationEquiv_symm_apply {R : Type*} [CommMonoidWithZero R] {N : ℕ}
    [NeZero N] (p : Σ d : N.divisors, {ψ : DirichletCharacter R d.val // ψ.IsPrimitive}) :
    (conductorStratificationEquiv R N).symm p =
      changeLevel (Nat.dvd_of_mem_divisors p.1.property) p.2.val := by rfl

end ConductorStratification

section DivisorSum

/-- Over an integral domain $R$ and $N \ge 1$ (`[NeZero N]`), summing $\psi_{\mathrm{prim}}(R, d)$
over the divisors $d \mid N$ yields `Nat.card (DirichletCharacter R N)`. -/
theorem sum_divisors_primitiveCard (R : Type*) [CommRing R] [IsDomain R] (N : ℕ) [NeZero N] :
    ∑ d ∈ N.divisors, primitiveCard R d = Nat.card (DirichletCharacter R N) := by
  rw [Nat.card_congr (conductorStratificationEquiv R N), Nat.card_sigma, ← Finset.sum_coe_sort]
  rfl

/-- `Fintype.card` form of `DirichletCharacter.sum_divisors_primitiveCard`. -/
theorem sum_divisors_primitiveCard_eq_card (R : Type*) [CommRing R] [IsDomain R] (N : ℕ)
    [NeZero N] :
    ∑ d ∈ N.divisors, primitiveCard R d = Fintype.card (DirichletCharacter R N) := by
  rw [sum_divisors_primitiveCard, Nat.card_eq_fintype_card]

/-- Over an integral domain $R$ containing enough roots of unity of order
$\exp((\mathbb{Z}/N\mathbb{Z})^\times)$ for $N \ge 1$, the divisor sum of primitive character
counts equals Euler's totient $\varphi(N)$. -/
theorem sum_divisors_primitiveCard_eq_totient (R : Type*) [CommRing R] [IsDomain R] (N : ℕ)
    [NeZero N] [HasEnoughRootsOfUnity R (Monoid.exponent (ZMod N)ˣ)] :
    ∑ d ∈ N.divisors, primitiveCard R d = N.totient := by
  rw [sum_divisors_primitiveCard, card_eq_totient_of_hasEnoughRootsOfUnity]

/-- For every $N \ge 1$ (`[NeZero N]`), summing the complex primitive character counts over the
divisors of $N$ yields Euler's totient $\varphi(N)$. -/
theorem sum_divisors_primitiveCard_complex (N : ℕ) [NeZero N] :
    ∑ d ∈ N.divisors, primitiveCard ℂ d = N.totient := by
  have hexp : Monoid.exponent (ZMod N)ˣ ≠ 0 :=
    Monoid.exponent_ne_zero.mpr Monoid.ExponentExists.of_finite
  let : NeZero (Monoid.exponent (ZMod N)ˣ) := ⟨hexp⟩
  let : HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod N)ˣ) :=
    ⟨⟨_, Complex.isPrimitiveRoot_exp _ hexp⟩, rootsOfUnity.isCyclic ℂ _⟩
  exact sum_divisors_primitiveCard_eq_totient ℂ N

end DivisorSum

/-! ### Möbius inversion, coprime multiplicativity, and prime-power closed forms -/

section MoebiusFormula

/-- In `ArithmeticFunction ℤ`, the Dirichlet convolution $\Psi_{\mathrm{prim}} \ast \zeta$ equals
Euler's totient $\varphi$. -/
theorem intPrimitiveCardArithFun_mul_zeta :
    intPrimitiveCardArithFun * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) =
      (ArithmeticFunction.totient : ArithmeticFunction ℤ) := by
  ext N
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · let : NeZero N := ⟨hN⟩
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.totient_apply, ← sum_divisors_primitiveCard_complex N, Nat.cast_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    exact intPrimitiveCardArithFun_apply_of_ne_zero (Nat.pos_of_mem_divisors hd).ne'

/-- Möbius inversion in `ArithmeticFunction ℤ`: $\Psi_{\mathrm{prim}} = \varphi \ast \mu$. -/
theorem intPrimitiveCardArithFun_eq_totient_mul_moebius :
    intPrimitiveCardArithFun = (ArithmeticFunction.totient : ArithmeticFunction ℤ) * μ := by
  calc
    intPrimitiveCardArithFun
      = intPrimitiveCardArithFun * 1 := (mul_one _).symm
    _ = intPrimitiveCardArithFun * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) * μ) := by
        rw [ArithmeticFunction.coe_zeta_mul_moebius]
    _ = (intPrimitiveCardArithFun * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) * μ :=
        (mul_assoc _ _ _).symm
    _ = (ArithmeticFunction.totient : ArithmeticFunction ℤ) * μ := by
        rw [intPrimitiveCardArithFun_mul_zeta]

/-- Commuted Möbius convolution identity $\Psi_{\mathrm{prim}} = \mu \ast \varphi$ in
`ArithmeticFunction ℤ`. -/
theorem intPrimitiveCardArithFun_eq_moebius_mul_totient :
    intPrimitiveCardArithFun = μ * (ArithmeticFunction.totient : ArithmeticFunction ℤ) := by
  rw [intPrimitiveCardArithFun_eq_totient_mul_moebius, mul_comm]

/-- For $N \ge 1$ (`[NeZero N]`), the number of primitive complex Dirichlet characters modulo $N$
is given by $\psi_{\mathrm{prim}}(\mathbb{C}, N) = \sum_{d \mid N} \mu(d)\,\varphi(N / d)$. -/
theorem int_primitiveCard_complex_eq_sum_moebius_mul_totient (N : ℕ) [NeZero N] :
    (primitiveCard ℂ N : ℤ) = ∑ d ∈ N.divisors, μ d * (N / d).totient := by
  have h := congrFun (congrArg DFunLike.coe intPrimitiveCardArithFun_eq_moebius_mul_totient) N
  simp only [intPrimitiveCardArithFun_apply_neZero, ArithmeticFunction.mul_apply,
    ArithmeticFunction.natCoe_apply, ArithmeticFunction.totient_apply] at h
  exact h.trans (Nat.sum_divisorsAntidiagonal fun x y ↦ μ x * (y.totient : ℤ))

/-- Complementary divisor-sum form of Möbius inversion for $N \ge 1$ (`[NeZero N]`):
$\psi_{\mathrm{prim}}(\mathbb{C}, N) = \sum_{d \mid N} \mu(N / d)\,\varphi(d)$. -/
theorem int_primitiveCard_complex_eq_sum_moebius_div_mul_totient (N : ℕ) [NeZero N] :
    (primitiveCard ℂ N : ℤ) = ∑ d ∈ N.divisors, μ (N / d) * d.totient := by
  have h := congrFun (congrArg DFunLike.coe intPrimitiveCardArithFun_eq_moebius_mul_totient) N
  simp only [intPrimitiveCardArithFun_apply_neZero, ArithmeticFunction.mul_apply,
    ArithmeticFunction.natCoe_apply, ArithmeticFunction.totient_apply] at h
  exact h.trans (Nat.sum_divisorsAntidiagonal' fun x y ↦ μ x * (y.totient : ℤ))

end MoebiusFormula

section Multiplicativity

/-- Across coprime moduli $m, n \in \mathbb{N}$ and over any commutative monoid with zero $R$, the
Chinese Remainder equivalence restricts to a bijection
$\mathcal{X}_{\mathrm{prim}}(R, m) \times \mathcal{X}_{\mathrm{prim}}(R, n) \simeq
\mathcal{X}_{\mathrm{prim}}(R, mn)$. -/
noncomputable def primitiveChineseRemainderEquiv {R : Type*} [CommMonoidWithZero R] {m n : ℕ}
    (h : m.Coprime n) :
    {χ₁ : DirichletCharacter R m // χ₁.IsPrimitive} ×
        {χ₂ : DirichletCharacter R n // χ₂.IsPrimitive} ≃
      {χ : DirichletCharacter R (m * n) // χ.IsPrimitive} where
  toFun p := ⟨chineseRemainderProd h p.1.val p.2.val,
    (isPrimitive_chineseRemainderProd_iff h p.1.val p.2.val).mpr ⟨p.1.property, p.2.property⟩⟩
  invFun χ :=
    let hprim : (((chineseRemainderMulEquiv h).symm χ.val).1).IsPrimitive ∧
        (((chineseRemainderMulEquiv h).symm χ.val).2).IsPrimitive :=
      (isPrimitive_chineseRemainderProd_iff h _ _).mp <| by
        rw [← chineseRemainderMulEquiv_apply, MulEquiv.apply_symm_apply]
        exact χ.property
    (⟨((chineseRemainderMulEquiv h).symm χ.val).1, hprim.1⟩,
      ⟨((chineseRemainderMulEquiv h).symm χ.val).2, hprim.2⟩)
  left_inv p := by
    have hsymm := chineseRemainderMulEquiv_symm_chineseRemainderProd h p.1.val p.2.val
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hsymm))
      (Subtype.ext (congrArg Prod.snd hsymm))
  right_inv χ := Subtype.ext <| by
    dsimp only
    rw [← chineseRemainderMulEquiv_apply, MulEquiv.apply_symm_apply]

/-- Forward-map description of `DirichletCharacter.primitiveChineseRemainderEquiv`. -/
theorem primitiveChineseRemainderEquiv_def {R : Type*} [CommMonoidWithZero R] {m n : ℕ}
    (h : m.Coprime n) :
    (primitiveChineseRemainderEquiv (R := R) h :
        {χ₁ : DirichletCharacter R m // χ₁.IsPrimitive} ×
            {χ₂ : DirichletCharacter R n // χ₂.IsPrimitive} →
          {χ : DirichletCharacter R (m * n) // χ.IsPrimitive}) =
      fun p ↦ ⟨chineseRemainderProd h p.1.val p.2.val,
        (isPrimitive_chineseRemainderProd_iff h p.1.val p.2.val).mpr ⟨p.1.property,
          p.2.property⟩⟩ := by rfl

/-- Underlying character of `primitiveChineseRemainderEquiv h p` is `chineseRemainderProd`. -/
@[simp, grind =]
theorem primitiveChineseRemainderEquiv_apply_coe {R : Type*} [CommMonoidWithZero R] {m n : ℕ}
    (h : m.Coprime n)
    (p : {χ₁ : DirichletCharacter R m // χ₁.IsPrimitive} ×
      {χ₂ : DirichletCharacter R n // χ₂.IsPrimitive}) :
    ((primitiveChineseRemainderEquiv h p :
        {χ : DirichletCharacter R (m * n) // χ.IsPrimitive}) :
      DirichletCharacter R (m * n)) = chineseRemainderProd h p.1.val p.2.val := by rfl

/-- First-component underlying character of `(primitiveChineseRemainderEquiv h).symm χ`. -/
@[simp, grind =]
theorem primitiveChineseRemainderEquiv_symm_apply_fst_coe {R : Type*} [CommMonoidWithZero R]
    {m n : ℕ} (h : m.Coprime n)
    (χ : {χ : DirichletCharacter R (m * n) // χ.IsPrimitive}) :
    (((primitiveChineseRemainderEquiv h).symm χ).1 : DirichletCharacter R m) =
      ((chineseRemainderMulEquiv h).symm χ.val).1 := by rfl

/-- Second-component underlying character of `(primitiveChineseRemainderEquiv h).symm χ`. -/
@[simp, grind =]
theorem primitiveChineseRemainderEquiv_symm_apply_snd_coe {R : Type*} [CommMonoidWithZero R]
    {m n : ℕ} (h : m.Coprime n)
    (χ : {χ : DirichletCharacter R (m * n) // χ.IsPrimitive}) :
    (((primitiveChineseRemainderEquiv h).symm χ).2 : DirichletCharacter R n) =
      ((chineseRemainderMulEquiv h).symm χ.val).2 := by rfl

/-- Over any commutative monoid with zero $R$, the primitive Dirichlet character count is
multiplicative across coprime moduli:
$\psi_{\mathrm{prim}}(R, mn) = \psi_{\mathrm{prim}}(R, m)\,\psi_{\mathrm{prim}}(R, n)$. -/
theorem primitiveCard_mul_of_coprime (R : Type*) [CommMonoidWithZero R] {m n : ℕ}
    (h : m.Coprime n) :
    primitiveCard R (m * n) = primitiveCard R m * primitiveCard R n := by
  rw [primitiveCard_def, primitiveCard_def, primitiveCard_def,
    ← Nat.card_congr (primitiveChineseRemainderEquiv (R := R) h), Nat.card_prod]

/-- Specialization of `primitiveCard_mul_of_coprime` to complex Dirichlet characters. -/
theorem primitiveCard_complex_mul_of_coprime {m n : ℕ} (h : m.Coprime n) :
    primitiveCard ℂ (m * n) = primitiveCard ℂ m * primitiveCard ℂ n :=
  primitiveCard_mul_of_coprime ℂ h

/-- `intPrimitiveCardArithFun` is a multiplicative integer-valued arithmetic function. -/
@[arith_mult]
theorem isMultiplicative_intPrimitiveCardArithFun :
    intPrimitiveCardArithFun.IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by rw [intPrimitiveCardArithFun_apply_of_ne_zero one_ne_zero, primitiveCard_one,
      Nat.cast_one], fun {m n} hm hn hmn ↦ ?_⟩
  rw [intPrimitiveCardArithFun_apply_of_ne_zero (mul_ne_zero hm hn),
    intPrimitiveCardArithFun_apply_of_ne_zero hm,
    intPrimitiveCardArithFun_apply_of_ne_zero hn,
    primitiveCard_complex_mul_of_coprime hmn, Nat.cast_mul]

/-- Prime-power factorization product formula for $\psi_{\mathrm{prim}}(\mathbb{C}, N)$ when
$N \neq 0$. -/
theorem primitiveCard_complex_eq_prod_factorization {N : ℕ} (hN : N ≠ 0) :
    primitiveCard ℂ N = N.factorization.prod fun p k ↦ primitiveCard ℂ (p ^ k) :=
  Nat.multiplicative_factorization (primitiveCard ℂ) (@primitiveCard_complex_mul_of_coprime)
    (primitiveCard_one ℂ) hN

end Multiplicativity

section PrimePowers

/-- At modulus $1$, there is a unique (trivial) primitive complex Dirichlet character:
$\psi_{\mathrm{prim}}(\mathbb{C}, 1) = 1$. -/
theorem primitiveCard_complex_one : primitiveCard ℂ 1 = 1 :=
  primitiveCard_one ℂ

/-- At modulus $2$, there are no primitive complex Dirichlet characters:
$\psi_{\mathrm{prim}}(\mathbb{C}, 2) = 0$. -/
theorem primitiveCard_complex_two : primitiveCard ℂ 2 = 0 :=
  primitiveCard_two ℂ

/-- Integer-cast prime-modulus formula: for every prime $p$,
$(\psi_{\mathrm{prim}}(\mathbb{C}, p) : \mathbb{Z}) = p - 2$. -/
theorem int_primitiveCard_complex_prime {p : ℕ} (hp : p.Prime) :
    (primitiveCard ℂ p : ℤ) = (p : ℤ) - 2 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  rw [int_primitiveCard_complex_eq_sum_moebius_mul_totient p, hp.divisors,
    Finset.sum_pair hp.one_lt.ne, ArithmeticFunction.moebius_apply_one,
    ArithmeticFunction.moebius_apply_prime hp, Nat.div_one, Nat.div_self hp.pos,
    Nat.totient_prime hp, Nat.totient_one, Nat.cast_sub hp.one_lt.le]
  ring

/-- For every prime $p$, the number of primitive complex Dirichlet characters modulo $p$ is
$\psi_{\mathrm{prim}}(\mathbb{C}, p) = p - 2$. -/
theorem primitiveCard_complex_prime {p : ℕ} (hp : p.Prime) :
    primitiveCard ℂ p = p - 2 := by
  have h := int_primitiveCard_complex_prime hp
  rw [← Nat.cast_two, ← Nat.cast_sub hp.two_le] at h
  exact Int.ofNat.inj h

/-- Integer-cast prime-power difference formula: for every prime $p$ and $k \ge 2$,
$(\psi_{\mathrm{prim}}(\mathbb{C}, p^k) : \mathbb{Z}) = \varphi(p^k) - \varphi(p^{k-1})$. -/
theorem int_primitiveCard_complex_prime_pow_eq_sub {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    (primitiveCard ℂ (p ^ k) : ℤ) =
      ((p ^ k).totient : ℤ) - ((p ^ (k - 1)).totient : ℤ) := by
  let : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [int_primitiveCard_complex_eq_sum_moebius_mul_totient (p ^ (m + 2)),
    Nat.sum_divisors_prime_pow hp]
  have hsplit : Finset.range (m + 3) = insert 0 (insert 1 (Finset.Ico 2 (m + 3))) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have hvanish : ∑ j ∈ Finset.Ico 2 (m + 3),
      μ (p ^ j) * ((p ^ (m + 2) / p ^ j).totient : ℤ) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
    rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega),
      ite_eq_right (by omega), zero_mul]
  have hdiv1 : p ^ (m + 2) / p = p ^ (m + 1) := by
    rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
  rw [hvanish, add_zero, pow_zero, pow_one, ArithmeticFunction.moebius_apply_one,
    ArithmeticFunction.moebius_apply_prime hp, Nat.div_one, hdiv1]
  simp only [one_mul, neg_one_mul, sub_eq_add_neg]
  rfl

/-- For every prime $p$ and integer $k \ge 2$,
$\psi_{\mathrm{prim}}(\mathbb{C}, p^k) = \varphi(p^k) - \varphi(p^{k-1})$. -/
theorem primitiveCard_complex_prime_pow_eq_sub {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    primitiveCard ℂ (p ^ k) = (p ^ k).totient - (p ^ (k - 1)).totient := by
  have hle : (p ^ (k - 1)).totient ≤ (p ^ k).totient :=
    Nat.le_of_dvd (Nat.totient_pos.mpr (pow_pos hp.pos k))
      (Nat.totient_dvd_of_dvd (pow_dvd_pow p (by omega)))
  have h := int_primitiveCard_complex_prime_pow_eq_sub hp hk
  rw [← Nat.cast_sub hle] at h
  exact Int.ofNat.inj h

/-- Integer-cast closed-form prime-power evaluation: for every prime $p$ and integer $k \ge 2$,
$(\psi_{\mathrm{prim}}(\mathbb{C}, p^k) : \mathbb{Z}) = p^{k-2}(p - 1)^2$. -/
theorem int_primitiveCard_complex_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    (primitiveCard ℂ (p ^ k) : ℤ) = (p : ℤ) ^ (k - 2) * ((p : ℤ) - 1) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [int_primitiveCard_complex_prime_pow_eq_sub hp (by omega)]
  have h1 : m + 2 - 1 = m + 1 := rfl
  have h2 : m + 2 - 2 = m := rfl
  rw [h1, h2, Nat.totient_prime_pow_succ hp (m + 1), Nat.totient_prime_pow_succ hp m]
  push_cast [hp.one_lt.le]
  ring

/-- Closed-form prime-power evaluation: for every prime $p$ and integer $k \ge 2$,
$\psi_{\mathrm{prim}}(\mathbb{C}, p^k) = p^{k-2}(p - 1)^2$. -/
theorem primitiveCard_complex_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    primitiveCard ℂ (p ^ k) = p ^ (k - 2) * (p - 1) ^ 2 := by
  have h := int_primitiveCard_complex_prime_pow hp hk
  rw [← Nat.cast_one, ← Nat.cast_sub hp.one_lt.le, ← Nat.cast_pow, ← Nat.cast_pow,
    ← Nat.cast_mul] at h
  exact Int.ofNat.inj h

/-- For a prime $p$ and any exponent $k \in \mathbb{N}$, $\psi_{\mathrm{prim}}(\mathbb{C}, p^k)$
is positive if and only if $(p, k) \neq (2, 1)$. -/
theorem primitiveCard_complex_prime_pow_pos_iff {p k : ℕ} (hp : p.Prime) :
    0 < primitiveCard ℂ (p ^ k) ↔ ¬ (p = 2 ∧ k = 1) := by
  rcases k with _ | _ | m
  · simp
  · rw [Nat.zero_add, pow_one, primitiveCard_complex_prime hp]
    have hp2 := hp.two_le
    omega
  · rw [primitiveCard_complex_prime_pow hp (by omega)]
    have hp2 := hp.two_le
    have hpos : 0 < p ^ m * (p - 1) ^ 2 :=
      mul_pos (pow_pos hp.pos m) (pow_pos (by omega) 2)
    exact iff_of_true hpos (by omega)

end PrimePowers

/-! ### Characterization of moduli admitting primitive characters and composite witnesses -/

section ExistenceCharacterization

private theorem mod_four_eq_two_iff_factorization_two_eq_one {N : ℕ} (hN : N ≠ 0) :
    N % 4 = 2 ↔ N.factorization 2 = 1 := by
  have hord := Nat.ordProj_mul_ordCompl_eq_self N 2
  have hndvd := Nat.not_dvd_ordCompl Nat.prime_two hN
  generalize hm : ordCompl[2] N = m at hord hndvd
  generalize hv : N.factorization 2 = v at hord
  have hm_mod : m % 2 = 1 := by omega
  rcases v with _ | _ | w
  · simp only [pow_zero, one_mul] at hord
    omega
  · rw [Nat.zero_add, pow_one] at hord
    omega
  · have h4 : N = 4 * (2 ^ w * m) := by
      rw [← hord]
      ring
    omega

/-- At any modulus $N \in \mathbb{N}$, a primitive complex Dirichlet character modulo $N$ exists
if and only if `0 < primitiveCard ℂ N`. -/
theorem exists_isPrimitive_complex_iff_primitiveCard_pos {N : ℕ} :
    (∃ χ : DirichletCharacter ℂ N, χ.IsPrimitive) ↔ 0 < primitiveCard ℂ N :=
  exists_isPrimitive_iff_primitiveCard_pos

/-- For $N \ge 1$ (`[NeZero N]`), $\psi_{\mathrm{prim}}(\mathbb{C}, N) > 0$ if and only if the
$2$-adic valuation $v_2(N)$ is not equal to $1$. -/
theorem primitiveCard_complex_pos_iff_factorization_two_ne_one (N : ℕ) [NeZero N] :
    0 < primitiveCard ℂ N ↔ N.factorization 2 ≠ 1 := by
  rw [primitiveCard_complex_eq_prod_factorization (NeZero.ne N), Finsupp.prod,
    Nat.pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  refine ⟨fun h h2 ↦ ?_, fun h2 p hp ↦ ?_⟩
  · have hmem : 2 ∈ N.factorization.support := Finsupp.mem_support_iff.mpr (by omega)
    have hpos := Nat.pos_of_ne_zero (h 2 hmem)
    rw [h2, primitiveCard_complex_prime_pow_pos_iff Nat.prime_two] at hpos
    exact hpos ⟨rfl, rfl⟩
  · have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    exact ((primitiveCard_complex_prime_pow_pos_iff hp_prime).mpr
      fun ⟨hp2, hk⟩ ↦ h2 (hp2 ▸ hk)).ne'

/-- For $N \ge 1$ (`[NeZero N]`), $\psi_{\mathrm{prim}}(\mathbb{C}, N) > 0$ if and only if
$N \not\equiv 2 \pmod{4}$. -/
theorem primitiveCard_complex_pos_iff_mod_four_ne_two (N : ℕ) [NeZero N] :
    0 < primitiveCard ℂ N ↔ N % 4 ≠ 2 := by
  rw [primitiveCard_complex_pos_iff_factorization_two_ne_one, ne_eq,
    ← mod_four_eq_two_iff_factorization_two_eq_one (NeZero.ne N)]

/-- For $N \ge 1$ (`[NeZero N]`), a primitive complex Dirichlet character modulo $N$ exists if and
only if $N \not\equiv 2 \pmod{4}$. -/
theorem exists_isPrimitive_complex_iff_mod_four_ne_two (N : ℕ) [NeZero N] :
    (∃ χ : DirichletCharacter ℂ N, χ.IsPrimitive) ↔ N % 4 ≠ 2 :=
  exists_isPrimitive_complex_iff_primitiveCard_pos.trans
    (primitiveCard_complex_pos_iff_mod_four_ne_two N)

/-- For $N \ge 1$ (`[NeZero N]`), a primitive complex Dirichlet character modulo $N$ exists if and
only if $v_2(N) \neq 1$. -/
theorem exists_isPrimitive_complex_iff_factorization_two_ne_one (N : ℕ) [NeZero N] :
    (∃ χ : DirichletCharacter ℂ N, χ.IsPrimitive) ↔ N.factorization 2 ≠ 1 :=
  exists_isPrimitive_complex_iff_primitiveCard_pos.trans
    (primitiveCard_complex_pos_iff_factorization_two_ne_one N)

/-- For $N \ge 1$ (`[NeZero N]`), $\psi_{\mathrm{prim}}(\mathbb{C}, N) = 0$ if and only if
$N \equiv 2 \pmod{4}$. -/
theorem primitiveCard_complex_eq_zero_iff_mod_four_eq_two (N : ℕ) [NeZero N] :
    primitiveCard ℂ N = 0 ↔ N % 4 = 2 := by
  rw [← not_iff_not, ← ne_eq, ← Nat.pos_iff_ne_zero]
  exact primitiveCard_complex_pos_iff_mod_four_ne_two N

/-- For $N \ge 1$ (`[NeZero N]`), no primitive complex Dirichlet character modulo $N$ exists if
and only if $N \equiv 2 \pmod{4}$. -/
theorem not_exists_isPrimitive_complex_iff_mod_four_eq_two (N : ℕ) [NeZero N] :
    (¬ ∃ χ : DirichletCharacter ℂ N, χ.IsPrimitive) ↔ N % 4 = 2 := by
  rw [exists_isPrimitive_complex_iff_mod_four_ne_two, Classical.not_not]

/-- Full equivalence (`List.TFAE`) characterizing positive moduli $N \ge 1$ admitting primitive
complex Dirichlet characters. -/
theorem exists_isPrimitive_complex_tfae (N : ℕ) [NeZero N] :
    [∃ χ : DirichletCharacter ℂ N, χ.IsPrimitive,
      0 < primitiveCard ℂ N,
      N % 4 ≠ 2,
      N.factorization 2 ≠ 1].TFAE := by
  tfae_have 1 ↔ 2 := exists_isPrimitive_complex_iff_primitiveCard_pos
  tfae_have 2 ↔ 3 := primitiveCard_complex_pos_iff_mod_four_ne_two N
  tfae_have 2 ↔ 4 := primitiveCard_complex_pos_iff_factorization_two_ne_one N
  tfae_finish

end ExistenceCharacterization

section CompositeWitnesses

/-- At the composite modulus $N = 6 \equiv 2 \pmod{4}$, there are zero primitive complex Dirichlet
characters: $\psi_{\mathrm{prim}}(\mathbb{C}, 6) = 0$. -/
theorem primitiveCard_complex_six : primitiveCard ℂ 6 = 0 :=
  (primitiveCard_complex_eq_zero_iff_mod_four_eq_two 6).mpr rfl

/-- At the composite modulus $N = 6$, no complex Dirichlet character is primitive. -/
theorem not_exists_isPrimitive_complex_six :
    ¬ ∃ χ : DirichletCharacter ℂ 6, χ.IsPrimitive :=
  (not_exists_isPrimitive_complex_iff_mod_four_eq_two 6).mpr rfl

/-- At the composite modulus $N = 12 = 2^2 \cdot 3$, there is exactly one primitive complex
Dirichlet character: $\psi_{\mathrm{prim}}(\mathbb{C}, 12) = 1$. -/
theorem primitiveCard_complex_twelve : primitiveCard ℂ 12 = 1 := by
  have h12 : (12 : ℕ) = 2 ^ 2 * 3 := rfl
  have hcop : (2 ^ 2 : ℕ).Coprime 3 := by decide
  rw [h12, primitiveCard_complex_mul_of_coprime hcop,
    primitiveCard_complex_prime_pow Nat.prime_two (by decide),
    primitiveCard_complex_prime Nat.prime_three]
  decide

/-- At the composite modulus $N = 12$, there exists a primitive complex Dirichlet character. -/
theorem exists_isPrimitive_complex_twelve :
    ∃ χ : DirichletCharacter ℂ 12, χ.IsPrimitive :=
  exists_isPrimitive_complex_iff_primitiveCard_pos.mpr
    (by rw [primitiveCard_complex_twelve]; decide)

/-- At the composite modulus $N = 12$, there also exists an imprimitive complex Dirichlet character
(namely the principal character $1$). -/
theorem exists_not_isPrimitive_complex_twelve :
    ∃ χ : DirichletCharacter ℂ 12, ¬ χ.IsPrimitive :=
  ⟨1, by rw [isPrimitive_def, conductor_one]; decide⟩

/-- At the composite modulus $N = 15 = 3 \cdot 5$, there are $\psi_{\mathrm{prim}}(\mathbb{C}, 15)
= (3 - 2)(5 - 2) = 3$ primitive complex Dirichlet characters. -/
theorem primitiveCard_complex_fifteen : primitiveCard ℂ 15 = 3 := by
  have h15 : (15 : ℕ) = 3 * 5 := rfl
  have hcop : (3 : ℕ).Coprime 5 := by decide
  rw [h15, primitiveCard_complex_mul_of_coprime hcop,
    primitiveCard_complex_prime Nat.prime_three,
    primitiveCard_complex_prime Nat.prime_five]

end CompositeWitnesses

end DirichletCharacter
