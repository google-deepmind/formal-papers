module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.RingTheory.Trace.Basic
public import TauCeti.FieldTheory.Finite.Frobenius

import Mathlib.FieldTheory.Finite.Trace
import TauCeti.FieldTheory.Finite.EulerCriterion
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.FieldTheory.Galois.FixedField

/-!
# The Divisor Lattice of Intermediate Extensions and Relative Hilbert's Theorem 90

This module develops the intermediate-field lattice and relative trace/norm fiber theory of field
extensions over finite fields, building directly on `Mathlib.FieldTheory.Finite.*`,
`TauCeti.FieldTheory.Finite.Frobenius`, `TauCeti.FieldTheory.Finite.FrobeniusFixed`,
`TauCeti.FieldTheory.Finite.EulerCriterion`, and `TauCeti.FieldTheory.Galois.FixedField`:

1. **Frobenius-power intermediate fields (`IntermediateField.frobeniusPow`)**: over any finite base
   field `K` of cardinality `q = Nat.card K` and any field extension `L / K` (not assumed finite),
   `IntermediateField.frobeniusPow K L d` is the intermediate field `{x : L | x ^ q ^ d = x}` fixed
   by the `d`-th iterate of the `q`-power Frobenius, with boundary identifications
   `frobeniusPow K L 0 = ⊤`, `frobeniusPow K L 1 = ⊥`, divisibility monotonicity
   `frobeniusPow_le_of_dvd`, and a concrete separation witness on `GaloisField 2 2` over `ZMod 2`.
2. **Frobenius characterization and degree rigidity
   (`IntermediateField.mem_iff_pow_natCard_pow_finrank`,
   `IntermediateField.le_iff_finrank_dvd`, `IntermediateField.eq_iff_finrank_eq`)**: when `L` is
   finite (without requiring a redundant `[Finite K]` binder when `K` does not appear through
   `frobeniusPow`), every intermediate field `E` of `L / K` equals `frobeniusPow K L [E : K]`,
   inclusion `E₁ ≤ E₂` is equivalent to `[E₁ : K] ∣ [E₂ : K]`, and intermediate fields are uniquely
   determined by their `K`-degrees (`IntermediateField.finrank_injective`).
3. **Divisor-lattice classification, `gcd`/`lcm` degree laws, and linear disjointness
   (`IntermediateField.intermediateFieldEquivDivisors`, `IntermediateField.finrank_inf_eq_gcd`,
   `IntermediateField.finrank_sup_eq_lcm`, `IntermediateField.linearDisjoint_iff_coprime`)**: for
   arbitrary `d : ℕ`, `frobeniusPow K L d = frobeniusPow K L (Nat.gcd d [L : K])` has degree
   `Nat.gcd d [L : K]` and cardinality `q ^ Nat.gcd d [L : K]`; `E ↦ [E : K]` and
   `d ↦ frobeniusPow K L d` define mutually inverse bijections between `IntermediateField K L` and
   `(Module.finrank K L).divisors` intertwining `≤` with divisibility; intersections and composita
   have degrees `gcd` and `lcm`; and `E₁.LinearDisjoint E₂` holds iff
   `Nat.Coprime [E₁ : K] [E₂ : K]`.
4. **Relative trace surjectivity and Frobenius Hilbert's Theorem 90
   (`FiniteField.trace_surjective`, `FiniteField.trace_eq_zero_iff_exists_pow_natCard_sub`,
   `FiniteField.norm_eq_one_iff_exists_units_pow_natCard_sub_one`)**: for any field extension
   `L / K` with `L` finite, `Algebra.trace K L` is surjective with kernel of `K`-dimension
   `[L : K] - 1` and uniform trace fibers of size `q ^ ([L : K] - 1)`; additive Hilbert 90
   identifies `ker(Tr_{L/K})` with the image of `y ↦ y ^ q - y` with fiber cardinality `q` on the
   kernel and `0` outside; and multiplicative Hilbert 90 identifies norm-one elements with
   `(q - 1)`-st powers of units in `Lˣ`, with nonzero norm fibers of size `(q ^ n - 1) / (q - 1)`.

## Main declarations

* `IntermediateField.frobeniusPow`: the `d`-th Frobenius-power intermediate field
  `{x : L | x ^ Nat.card K ^ d = x}` over a finite field `K`.
* `IntermediateField.frobeniusPow_zero`, `IntermediateField.frobeniusPow_one`,
  `IntermediateField.frobeniusPow_le_of_dvd`: boundary evaluations at `0` and `1` and divisibility
  monotonicity.
* `IntermediateField.mem_iff_pow_natCard_pow_finrank`, `IntermediateField.frobeniusPow_finrank`,
  `IntermediateField.le_iff_finrank_dvd`, `IntermediateField.eq_iff_finrank_eq`,
  `IntermediateField.finrank_injective`: Frobenius characterization and degree rigidity of
  intermediate fields when `L` is finite.
* `IntermediateField.frobeniusPow_eq_gcd`, `IntermediateField.finrank_frobeniusPow`,
  `IntermediateField.natCard_frobeniusPow`, `IntermediateField.intermediateFieldEquivDivisors`,
  `IntermediateField.natCard_intermediateField`: general `gcd` degree/cardinality formulas and the
  order-preserving bijection with `(Module.finrank K L).divisors`.
* `IntermediateField.finrank_inf_eq_gcd`, `IntermediateField.finrank_sup_eq_lcm`,
  `IntermediateField.linearDisjoint_iff_coprime`: `gcd`/`lcm` degree laws and coprime-degree
  characterization of linear disjointness.
* `FiniteField.trace_surjective`, `FiniteField.finrank_ker_trace`, `FiniteField.natCard_ker_trace`,
  `FiniteField.natCard_trace_fiber`: surjectivity, kernel dimension, and uniform fiber cardinality
  of `Algebra.trace K L`.
* `FiniteField.trace_eq_zero_iff_exists_pow_natCard_sub`,
  `FiniteField.natCard_pow_natCard_sub_fiber`,
  `FiniteField.norm_eq_one_iff_exists_units_pow_natCard_sub_one`,
  `FiniteField.units_norm_eq_one_iff_exists_pow_natCard_sub_one`,
  `FiniteField.natCard_norm_fiber_of_ne_zero`: Frobenius additive and multiplicative Hilbert's
  Theorem 90 and exact fiber counts.

## References

* Vito Napolitano, Olga Polverino, Paolo Santonastaso, Ferdinando Zullo, *Classifications and
  constructions of minimum size linear sets*, arXiv:2201.02003 (2022) (source licensed under CC
  BY 4.0).
-/

public section

namespace IntermediateField

/-! ### 1. Frobenius-Power Intermediate Fields Over a Finite Base Field -/

section FrobeniusPow

variable (K L : Type*) [Field K] [Finite K] [Field L] [Algebra K L]

/-- Given a finite field `K` of cardinality `q = Nat.card K`, an arbitrary field extension `L / K`,
and a natural number `d`, `IntermediateField.frobeniusPow K L d` is the `d`-th Frobenius-power
intermediate field `{x : L | x ^ q ^ d = x}` fixed by the `d`-th iterate of the `q`-power
Frobenius endomorphism. -/
noncomputable def frobeniusPow (d : ℕ) : IntermediateField K L where
  toSubalgebra :=
    let _ := Fintype.ofFinite K
    TauCeti.FiniteField.frobeniusFixedSubalgebra K L d
  inv_mem' x hx := by
    let _ := Fintype.ofFinite K
    rw [Subalgebra.mem_carrier, TauCeti.FiniteField.mem_frobeniusFixedSubalgebra] at hx ⊢
    rw [inv_pow, hx]

/-- The underlying `K`-subalgebra of `IntermediateField.frobeniusPow K L d` is
`TauCeti.FiniteField.frobeniusFixedSubalgebra K L d`. -/
theorem frobeniusPow_def (d : ℕ) :
    (frobeniusPow K L d).toSubalgebra =
      let _ := Fintype.ofFinite K
      TauCeti.FiniteField.frobeniusFixedSubalgebra K L d := by
  rfl

variable {K L}

/-- Membership in `IntermediateField.frobeniusPow K L d` holds iff `x ^ Nat.card K ^ d = x`. -/
@[simp, grind =]
theorem mem_frobeniusPow {d : ℕ} {x : L} :
    x ∈ frobeniusPow K L d ↔ x ^ Nat.card K ^ d = x := by
  let _ := Fintype.ofFinite K
  change x ∈ TauCeti.FiniteField.frobeniusFixedSubalgebra K L d ↔ _
  rw [TauCeti.FiniteField.mem_frobeniusFixedSubalgebra]

/-- Set-level carrier description of `IntermediateField.frobeniusPow K L d`. -/
theorem coe_frobeniusPow (d : ℕ) :
    (frobeniusPow K L d : Set L) = {x : L | x ^ Nat.card K ^ d = x} := by
  ext x
  exact mem_frobeniusPow

variable (K L)

/-- At `d = 0`, the zeroth Frobenius-power intermediate field `L ^ (q ^ 0)` is the whole ambient
field `⊤`. -/
@[simp]
theorem frobeniusPow_zero : frobeniusPow K L 0 = ⊤ := by
  ext x
  simp

/-- At `d = 1`, the first Frobenius-power intermediate field `L ^ (q ^ 1)` is the base field `⊥`
(the image of `K` in `L`). -/
@[simp]
theorem frobeniusPow_one : frobeniusPow K L 1 = ⊥ := by
  ext x
  rw [mem_frobeniusPow, pow_one, TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap,
    mem_bot]

variable {K L}

private lemma pow_pow_mul_eq_self_of_eq_self {M : Type*} [Monoid M] {x : M} {q d : ℕ}
    (hx : x ^ q ^ d = x) (k : ℕ) :
    x ^ q ^ (d * k) = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, hx]

/-- Divisibility of exponents implies inclusion of Frobenius-power intermediate fields: if
`d₁ ∣ d₂`, then `frobeniusPow K L d₁ ≤ frobeniusPow K L d₂`. -/
theorem frobeniusPow_le_of_dvd {d₁ d₂ : ℕ} (h : d₁ ∣ d₂) :
    frobeniusPow K L d₁ ≤ frobeniusPow K L d₂ := by
  rcases h with ⟨k, rfl⟩
  intro x hx
  rw [mem_frobeniusPow] at hx ⊢
  exact pow_pow_mul_eq_self_of_eq_self hx k

/-- Concrete separation witness over `ZMod 2`: inside `GaloisField 2 2`, the first and second
Frobenius-power intermediate fields `⊥` (of size `2`) and `⊤` (of size `4`) are distinct. -/
theorem frobeniusPow_one_ne_frobeniusPow_two_galoisField :
    frobeniusPow (ZMod 2) (GaloisField 2 2) 1 ≠ frobeniusPow (ZMod 2) (GaloisField 2 2) 2 := by
  intro h
  have hdeg : Module.finrank (ZMod 2) ↥(frobeniusPow (ZMod 2) (GaloisField 2 2) 1) =
      Module.finrank (ZMod 2) ↥(frobeniusPow (ZMod 2) (GaloisField 2 2) 2) :=
    congrArg (fun E : IntermediateField (ZMod 2) (GaloisField 2 2) ↦ Module.finrank (ZMod 2) ↥E) h
  have h2 : frobeniusPow (ZMod 2) (GaloisField 2 2) 2 = ⊤ := by
    ext x
    rw [mem_frobeniusPow, Nat.card_zmod]
    let _ := Fintype.ofFinite (GaloisField 2 2)
    have hc : Fintype.card (GaloisField 2 2) = 2 ^ 2 := by
      rw [← Nat.card_eq_fintype_card]
      exact GaloisField.card 2 2 two_ne_zero
    simp only [mem_top, iff_true, ← hc]
    exact FiniteField.pow_card x
  rw [frobeniusPow_one, h2, IntermediateField.finrank_bot, IntermediateField.finrank_top',
    GaloisField.finrank 2 two_ne_zero] at hdeg
  omega

/-- The lattice of intermediate fields `IntermediateField (ZMod 2) (GaloisField 2 2)` is
nontrivial. -/
instance nontrivial_intermediateField_galoisField_two_two :
    Nontrivial (IntermediateField (ZMod 2) (GaloisField 2 2)) :=
  ⟨⟨frobeniusPow (ZMod 2) (GaloisField 2 2) 1, frobeniusPow (ZMod 2) (GaloisField 2 2) 2,
    frobeniusPow_one_ne_frobeniusPow_two_galoisField⟩⟩

end FrobeniusPow

/-! ### 2. Frobenius Characterization and Degree Rigidity of Intermediate Fields -/

section FrobeniusCharacterization

variable {K L : Type*} [Field K] [Field L] [Finite L] [Algebra K L]

/-- In a field extension `L / K` with `L` finite, an element `x : L` belongs to an intermediate
field `E` if and only if `x ^ (Nat.card K ^ Module.finrank K E) = x`. -/
theorem mem_iff_pow_natCard_pow_finrank (E : IntermediateField K L) (x : L) :
    x ∈ E ↔ x ^ Nat.card K ^ Module.finrank K E = x := by
  have _ : Finite E := Subtype.finite
  have hcard : Nat.card E = Nat.card K ^ Module.finrank K E :=
    Module.natCard_eq_pow_finrank (K := K) (V := E)
  rw [← hcard, TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap (K := E) (L := L)]
  exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.property⟩

/-- Every intermediate field `E` of a field extension `L / K` with `L` finite coincides with the
Frobenius-power intermediate field of exponent `Module.finrank K E`. -/
@[simp]
theorem frobeniusPow_finrank [Finite K] (E : IntermediateField K L) :
    frobeniusPow K L (Module.finrank K E) = E := by
  ext x
  rw [mem_frobeniusPow, ← mem_iff_pow_natCard_pow_finrank]

/-- Inclusion between intermediate fields of a finite field `L` over `K` is equivalent to
divisibility of their degrees over `K`. -/
theorem le_iff_finrank_dvd (E₁ E₂ : IntermediateField K L) :
    E₁ ≤ E₂ ↔ Module.finrank K E₁ ∣ Module.finrank K E₂ := by
  refine ⟨fun h ↦ IntermediateField.finrank_dvd_of_le_right h, fun ⟨k, hk⟩ x hx ↦ ?_⟩
  rw [mem_iff_pow_natCard_pow_finrank] at hx ⊢
  rw [hk]
  exact pow_pow_mul_eq_self_of_eq_self hx k

/-- Two intermediate fields of a finite field `L` over `K` are equal if and only if they have the
same degree over `K`. -/
theorem eq_iff_finrank_eq (E₁ E₂ : IntermediateField K L) :
    E₁ = E₂ ↔ Module.finrank K E₁ = Module.finrank K E₂ := by
  refine ⟨fun h ↦ h ▸ rfl, fun h ↦ le_antisymm ?_ ?_⟩
  · rw [le_iff_finrank_dvd, h]
  · rw [le_iff_finrank_dvd, h]

/-- Degree over `K` is injective on `IntermediateField K L` whenever `L` is finite. -/
theorem finrank_injective :
    Function.Injective (fun E : IntermediateField K L ↦ Module.finrank K E) :=
  fun E₁ E₂ h ↦ (eq_iff_finrank_eq E₁ E₂).mpr h

end FrobeniusCharacterization

/-! ### 3. Divisor-Lattice Classification, `gcd`/`lcm` Degree Laws, and Linear Disjointness -/

section FrobeniusPowGcd

variable {K L : Type*} [Field K] [Finite K] [Field L] [Finite L] [Algebra K L]

private lemma frobeniusPow_eq_fixedField_zpowers (d : ℕ) :
    let _ := Fintype.ofFinite K
    frobeniusPow K L d =
      fixedField (Subgroup.zpowers (FiniteField.frobeniusAlgEquivOfAlgebraic K L ^ d)) := by
  let _ := Fintype.ofFinite K
  ext x
  rw [mem_frobeniusPow, mem_fixedField_zpowers_iff, AlgEquiv.coe_pow,
    FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, Nat.card_eq_fintype_card]

/-- Over finite fields `L / K`, the `d`-th Frobenius-power intermediate field depends on `d` only
through `Nat.gcd d (Module.finrank K L)`. -/
theorem frobeniusPow_eq_gcd (d : ℕ) :
    frobeniusPow K L d = frobeniusPow K L (Nat.gcd d (Module.finrank K L)) := by
  let _ := Fintype.ofFinite K
  rw [frobeniusPow_eq_fixedField_zpowers, frobeniusPow_eq_fixedField_zpowers]
  congr 1
  have hord : orderOf (FiniteField.frobeniusAlgEquivOfAlgebraic K L) = Module.finrank K L :=
    FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic K L
  rw [← zpow_natCast, ← zpow_natCast, Subgroup.zpowers_eq_zpowers_iff', hord]
  norm_cast
  exact (Nat.gcd_eq_left (Nat.gcd_dvd_right d (Module.finrank K L))).symm

/-- For every `d : ℕ`, the degree of `IntermediateField.frobeniusPow K L d` over `K` equals
`Nat.gcd d (Module.finrank K L)`. -/
theorem finrank_frobeniusPow (d : ℕ) :
    Module.finrank K (frobeniusPow K L d) = Nat.gcd d (Module.finrank K L) := by
  let _ := Fintype.ofFinite K
  set σ := FiniteField.frobeniusAlgEquivOfAlgebraic K L
  have hord : orderOf σ = Module.finrank K L :=
    FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic K L
  have hmul := finrank_fixedField_zpowers_mul_orderOf (σ ^ d)
  rw [← frobeniusPow_eq_fixedField_zpowers, orderOf_pow, hord] at hmul
  have hdvd : Nat.gcd (Module.finrank K L) d ∣ Module.finrank K L := Nat.gcd_dvd_left _ _
  have hpos : 0 < Module.finrank K L / Nat.gcd (Module.finrank K L) d :=
    Nat.div_pos (Nat.le_of_dvd Module.finrank_pos hdvd)
      (Nat.gcd_pos_of_pos_left _ Module.finrank_pos)
  have hmul' : Nat.gcd d (Module.finrank K L) *
      (Module.finrank K L / Nat.gcd (Module.finrank K L) d) = Module.finrank K L := by
    rw [Nat.gcd_comm]
    exact Nat.mul_div_cancel' hdvd
  exact Nat.eq_of_mul_eq_mul_right hpos (hmul.trans hmul'.symm)

/-- For every `d : ℕ`, the cardinality of `IntermediateField.frobeniusPow K L d` equals
`Nat.card K ^ Nat.gcd d (Module.finrank K L)`. -/
theorem natCard_frobeniusPow (d : ℕ) :
    Nat.card (frobeniusPow K L d) = Nat.card K ^ Nat.gcd d (Module.finrank K L) := by
  rw [Module.natCard_eq_pow_finrank (K := K), finrank_frobeniusPow]

/-- Whenever `d ∣ Module.finrank K L`, the Frobenius-power intermediate field
`frobeniusPow K L d` has degree `d` over `K`. -/
theorem finrank_frobeniusPow_of_dvd {d : ℕ} (hd : d ∣ Module.finrank K L) :
    Module.finrank K (frobeniusPow K L d) = d := by
  rw [finrank_frobeniusPow, Nat.gcd_eq_left hd]

/-- Whenever `d ∣ Module.finrank K L`, the Frobenius-power intermediate field
`frobeniusPow K L d` has cardinality `Nat.card K ^ d`. -/
theorem natCard_frobeniusPow_of_dvd {d : ℕ} (hd : d ∣ Module.finrank K L) :
    Nat.card (frobeniusPow K L d) = Nat.card K ^ d := by
  rw [natCard_frobeniusPow, Nat.gcd_eq_left hd]

end FrobeniusPowGcd

section DivisorLattice

variable (K L : Type*) [Field K] [Field L] [Finite L] [Algebra K L]

/-- Explicit bijection between the intermediate fields of a field extension `L / K` with `L`
finite and the positive divisors `(Module.finrank K L).divisors`, sending `E` to
`Module.finrank K E` and `d` to `IntermediateField.frobeniusPow K L d`. -/
noncomputable def intermediateFieldEquivDivisors :
    IntermediateField K L ≃ {d : ℕ // d ∈ (Module.finrank K L).divisors} where
  toFun E := ⟨Module.finrank K E,
    Nat.mem_divisors.mpr ⟨⟨Module.finrank E L, (Module.finrank_mul_finrank K E L).symm⟩,
      Module.finrank_pos.ne'⟩⟩
  invFun d :=
    let _ : Finite K := Finite.of_injective _ (algebraMap K L).injective
    frobeniusPow K L d
  left_inv E := by
    let _ : Finite K := Finite.of_injective _ (algebraMap K L).injective
    exact frobeniusPow_finrank E
  right_inv d := by
    let _ : Finite K := Finite.of_injective _ (algebraMap K L).injective
    ext
    exact finrank_frobeniusPow_of_dvd (Nat.dvd_of_mem_divisors d.property)

/-- Definitional characterization of `IntermediateField.intermediateFieldEquivDivisors`. -/
theorem intermediateFieldEquivDivisors_def (E : IntermediateField K L) :
    intermediateFieldEquivDivisors K L E =
      ⟨Module.finrank K E,
        Nat.mem_divisors.mpr ⟨⟨Module.finrank E L, (Module.finrank_mul_finrank K E L).symm⟩,
          Module.finrank_pos.ne'⟩⟩ := by
  rfl

variable {K L}

/-- Forward evaluation of `IntermediateField.intermediateFieldEquivDivisors` yields
`Module.finrank K E`. -/
@[simp, grind =]
theorem coe_intermediateFieldEquivDivisors_apply (E : IntermediateField K L) :
    (intermediateFieldEquivDivisors K L E : ℕ) = Module.finrank K E := by
  rfl

/-- Inverse evaluation of `IntermediateField.intermediateFieldEquivDivisors` yields
`IntermediateField.frobeniusPow K L d`. -/
@[simp, grind =]
theorem intermediateFieldEquivDivisors_symm_apply [Finite K]
    (d : {d : ℕ // d ∈ (Module.finrank K L).divisors}) :
    (intermediateFieldEquivDivisors K L).symm d = frobeniusPow K L d := by
  ext x
  have hmem : x ∈ (intermediateFieldEquivDivisors K L).symm d ↔
      x ^ Nat.card K ^ (d : ℕ) = x := by
    let _ : Finite K := Finite.of_injective _ (algebraMap K L).injective
    exact mem_frobeniusPow
  rw [hmem, mem_frobeniusPow]

/-- `IntermediateField.intermediateFieldEquivDivisors` intertwines subfield inclusion `≤` with
divisibility of degrees. -/
theorem intermediateFieldEquivDivisors_le_iff (E₁ E₂ : IntermediateField K L) :
    E₁ ≤ E₂ ↔
      (intermediateFieldEquivDivisors K L E₁ : ℕ) ∣
        (intermediateFieldEquivDivisors K L E₂ : ℕ) :=
  le_iff_finrank_dvd E₁ E₂

/-- The number of intermediate fields of a field extension `L / K` with `L` finite equals the
number of positive divisors of `Module.finrank K L`. -/
theorem natCard_intermediateField :
    Nat.card (IntermediateField K L) = (Module.finrank K L).divisors.card := by
  rw [Nat.card_congr (intermediateFieldEquivDivisors K L), Nat.card_eq_fintype_card,
    Fintype.card_coe]

/-- In a field extension `L / K` with `L` finite, the degree of the intersection `E₁ ⊓ E₂` over
`K` is the greatest common divisor of `Module.finrank K E₁` and `Module.finrank K E₂`. -/
@[simp]
theorem finrank_inf_eq_gcd (E₁ E₂ : IntermediateField K L) :
    Module.finrank K ↥(E₁ ⊓ E₂) = Nat.gcd (Module.finrank K E₁) (Module.finrank K E₂) := by
  let _ : Finite K := Finite.of_injective _ (algebraMap K L).injective
  have hdvd : Nat.gcd (Module.finrank K E₁) (Module.finrank K E₂) ∣ Module.finrank K L :=
    dvd_trans (Nat.gcd_dvd_left _ _) (Module.finrank_dvd_finrank_right K E₁ L)
  refine Nat.dvd_antisymm ?_ ?_
  · exact Nat.dvd_gcd ((le_iff_finrank_dvd _ _).mp inf_le_left)
      ((le_iff_finrank_dvd _ _).mp inf_le_right)
  · rw [← finrank_frobeniusPow_of_dvd hdvd, ← le_iff_finrank_dvd, le_inf_iff,
      le_iff_finrank_dvd, le_iff_finrank_dvd, finrank_frobeniusPow_of_dvd hdvd]
    exact ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩

/-- In a field extension `L / K` with `L` finite, the degree of the compositum `E₁ ⊔ E₂` over `K`
is the least common multiple of `Module.finrank K E₁` and `Module.finrank K E₂`. -/
@[simp]
theorem finrank_sup_eq_lcm (E₁ E₂ : IntermediateField K L) :
    Module.finrank K ↥(E₁ ⊔ E₂) = Nat.lcm (Module.finrank K E₁) (Module.finrank K E₂) := by
  let _ : Finite K := Finite.of_injective _ (algebraMap K L).injective
  have hdvd : Nat.lcm (Module.finrank K E₁) (Module.finrank K E₂) ∣ Module.finrank K L :=
    Nat.lcm_dvd (Module.finrank_dvd_finrank_right K E₁ L)
      (Module.finrank_dvd_finrank_right K E₂ L)
  refine Nat.dvd_antisymm ?_ ?_
  · rw [← finrank_frobeniusPow_of_dvd hdvd, ← le_iff_finrank_dvd, sup_le_iff,
      le_iff_finrank_dvd, le_iff_finrank_dvd, finrank_frobeniusPow_of_dvd hdvd]
    exact ⟨Nat.dvd_lcm_left _ _, Nat.dvd_lcm_right _ _⟩
  · exact Nat.lcm_dvd ((le_iff_finrank_dvd _ _).mp le_sup_left)
      ((le_iff_finrank_dvd _ _).mp le_sup_right)

/-- Two intermediate fields `E₁, E₂` of a finite field `L` over `K` are linearly disjoint over `K`
if and only if their degrees over `K` are coprime. -/
theorem linearDisjoint_iff_coprime (E₁ E₂ : IntermediateField K L) :
    E₁.LinearDisjoint E₂ ↔ Nat.Coprime (Module.finrank K E₁) (Module.finrank K E₂) := by
  refine ⟨fun h ↦ ?_, fun h ↦ LinearDisjoint.of_finrank_coprime h⟩
  have hsup := h.finrank_sup
  rw [finrank_sup_eq_lcm] at hsup
  have hmul := Nat.gcd_mul_lcm (Module.finrank K E₁) (Module.finrank K E₂)
  rw [hsup] at hmul
  have hpos : 0 < Module.finrank K E₁ * Module.finrank K E₂ :=
    Nat.mul_pos Module.finrank_pos Module.finrank_pos
  exact Nat.eq_of_mul_eq_mul_right hpos (hmul.trans (one_mul _).symm)

end DivisorLattice

end IntermediateField

/-! ### 4. Relative Trace Surjectivity and Frobenius Hilbert's Theorem 90 -/

namespace FiniteField

section RelativeHilbert90

variable {K L : Type*} [Field K] [Field L] [Finite L] [Algebra K L]

/-- In any extension of fields `L / K` with `L` finite, the relative trace `Algebra.trace K L` is
surjective. -/
theorem trace_surjective : Function.Surjective (Algebra.trace K L) :=
  Algebra.trace_surjective K L

/-- In any extension of fields `L / K` with `L` finite, the kernel of `Algebra.trace K L` has
`K`-dimension `Module.finrank K L - 1`. -/
theorem finrank_ker_trace :
    Module.finrank K (LinearMap.ker (Algebra.trace K L)) = Module.finrank K L - 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (Algebra.trace K L)
  rw [LinearMap.range_eq_top.mpr trace_surjective, finrank_top, Module.finrank_self] at h
  omega

/-- In any extension of fields `L / K` with `L` finite, the kernel of `Algebra.trace K L` has
cardinality `Nat.card K ^ (Module.finrank K L - 1)`. -/
theorem natCard_ker_trace :
    Nat.card (LinearMap.ker (Algebra.trace K L)) = Nat.card K ^ (Module.finrank K L - 1) := by
  rw [Module.natCard_eq_pow_finrank (K := K) (V := LinearMap.ker (Algebra.trace K L)),
    finrank_ker_trace]

/-- For every `c : K` in an extension `L / K` with `L` finite, the trace fiber
`{x : L // Algebra.trace K L x = c}` has cardinality `Nat.card K ^ (Module.finrank K L - 1)`. -/
theorem natCard_trace_fiber (c : K) :
    Nat.card {x : L // Algebra.trace K L x = c} = Nat.card K ^ (Module.finrank K L - 1) := by
  obtain ⟨x₀, rfl⟩ := trace_surjective (K := K) (L := L) c
  have heq : {x : L // Algebra.trace K L x = Algebra.trace K L x₀} ≃
      LinearMap.ker (Algebra.trace K L) :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x - x₀, by rw [LinearMap.mem_ker, map_sub, hx, sub_self]⟩
      invFun := fun ⟨z, hz⟩ ↦ ⟨z + x₀, by rw [map_add, LinearMap.mem_ker.mp hz, zero_add]⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (sub_add_cancel x x₀)
      right_inv := fun ⟨z, _⟩ ↦ Subtype.ext (add_sub_cancel_right z x₀) }
  rw [Nat.card_congr heq, natCard_ker_trace]

private noncomputable def frobeniusSubLinearMap : L →ₗ[K] L :=
  let _ : Finite K := Finite.of_injective _ (algebraMap K L).injective
  let _ : Fintype K := Fintype.ofFinite K
  (FiniteField.frobeniusAlgHom K L).toLinearMap - LinearMap.id

private lemma frobeniusSubLinearMap_apply (y : L) :
    frobeniusSubLinearMap (K := K) (L := L) y = y ^ Nat.card K - y := by
  let _ : Finite K := Finite.of_injective _ (algebraMap K L).injective
  let _ : Fintype K := Fintype.ofFinite K
  change FiniteField.frobeniusAlgHom K L y - y = y ^ Nat.card K - y
  rw [FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card]

private lemma trace_pow_natCard_sub_self (y : L) :
    Algebra.trace K L (y ^ Nat.card K - y) = 0 := by
  let _ : Finite K := Finite.of_injective _ (algebraMap K L).injective
  let _ : Fintype L := Fintype.ofFinite L
  apply (algebraMap K L).injective
  rw [map_zero, FiniteField.algebraMap_trace_eq_sum_pow]
  have hstep : ∀ i : ℕ, (y ^ Nat.card K - y) ^ Nat.card K ^ i =
      y ^ Nat.card K ^ (i + 1) - y ^ Nat.card K ^ i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, pow_mul, ih, TauCeti.FiniteField.sub_pow_natCard K L,
        ← pow_mul, ← pow_succ, ← pow_mul, ← pow_succ]
  simp_rw [hstep]
  rw [Finset.sum_range_sub (fun i ↦ y ^ Nat.card K ^ i), pow_zero, pow_one,
    ← Module.natCard_eq_pow_finrank (K := K) (V := L), Nat.card_eq_fintype_card,
    FiniteField.pow_card, sub_self]

private lemma finrank_ker_frobeniusSubLinearMap :
    Module.finrank K (LinearMap.ker (frobeniusSubLinearMap (K := K) (L := L))) = 1 := by
  let _ : Finite K := Finite.of_injective _ (algebraMap K L).injective
  have hker : LinearMap.ker (frobeniusSubLinearMap (K := K) (L := L)) =
      LinearMap.range (Algebra.linearMap K L) := by
    ext y
    rw [LinearMap.mem_ker, frobeniusSubLinearMap_apply, sub_eq_zero,
      TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap, LinearMap.mem_range]
    rfl
  rw [hker, LinearMap.finrank_range_of_inj (algebraMap K L).injective, Module.finrank_self]

private lemma range_frobeniusSubLinearMap_eq_ker_trace :
    LinearMap.range (frobeniusSubLinearMap (K := K) (L := L)) =
      LinearMap.ker (Algebra.trace K L) := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, frobeniusSubLinearMap_apply]
    exact trace_pow_natCard_sub_self y
  · have h := LinearMap.finrank_range_add_finrank_ker (frobeniusSubLinearMap (K := K) (L := L))
    rw [finrank_ker_frobeniusSubLinearMap] at h
    rw [finrank_ker_trace]
    omega

/-- **Additive Hilbert's Theorem 90 for finite fields**: in an extension `L / K` with `L` finite,
`Algebra.trace K L x = 0` if and only if `x = y ^ Nat.card K - y` for some `y : L`. -/
theorem trace_eq_zero_iff_exists_pow_natCard_sub (x : L) :
    Algebra.trace K L x = 0 ↔ ∃ y : L, y ^ Nat.card K - y = x := by
  rw [← LinearMap.mem_ker, ← range_frobeniusSubLinearMap_eq_ker_trace, LinearMap.mem_range]
  simp_rw [frobeniusSubLinearMap_apply]

/-- When `Algebra.trace K L x = 0`, the Frobenius-difference fiber
`{y : L // y ^ Nat.card K - y = x}` is a coset of `K` of cardinality `Nat.card K`. -/
theorem natCard_pow_natCard_sub_fiber_of_trace_eq_zero {x : L}
    (hx : Algebra.trace K L x = 0) :
    Nat.card {y : L // y ^ Nat.card K - y = x} = Nat.card K := by
  obtain ⟨y₀, hy₀⟩ := (trace_eq_zero_iff_exists_pow_natCard_sub x).mp hx
  have heq : {y : L // y ^ Nat.card K - y = x} ≃
      LinearMap.ker (frobeniusSubLinearMap (K := K) (L := L)) :=
    { toFun := fun ⟨y, hy⟩ ↦ ⟨y - y₀, by
        rw [LinearMap.mem_ker, map_sub, frobeniusSubLinearMap_apply,
          frobeniusSubLinearMap_apply, hy, hy₀, sub_self]⟩
      invFun := fun ⟨z, hz⟩ ↦ ⟨z + y₀, by
        have hz' : frobeniusSubLinearMap (K := K) (L := L) (z + y₀) = x := by
          rw [map_add, LinearMap.mem_ker.mp hz, zero_add, frobeniusSubLinearMap_apply, hy₀]
        rwa [frobeniusSubLinearMap_apply] at hz'⟩
      left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (sub_add_cancel y y₀)
      right_inv := fun ⟨z, _⟩ ↦ Subtype.ext (add_sub_cancel_right z y₀) }
  rw [Nat.card_congr heq,
    Module.natCard_eq_pow_finrank (K := K)
      (V := LinearMap.ker (frobeniusSubLinearMap (K := K) (L := L))),
    finrank_ker_frobeniusSubLinearMap, pow_one]

/-- When `Algebra.trace K L x ≠ 0`, the Frobenius-difference fiber
`{y : L // y ^ Nat.card K - y = x}` is empty and has cardinality `0`. -/
theorem natCard_pow_natCard_sub_fiber_of_trace_ne_zero {x : L}
    (hx : Algebra.trace K L x ≠ 0) :
    Nat.card {y : L // y ^ Nat.card K - y = x} = 0 := by
  rw [Nat.card_eq_zero]
  refine Or.inl ⟨fun ⟨y, hy⟩ ↦ hx ?_⟩
  exact (trace_eq_zero_iff_exists_pow_natCard_sub x).mpr ⟨y, hy⟩

/-- Exact cardinality of the Artin–Schreier / Frobenius-difference fiber
`{y : L // y ^ Nat.card K - y = x}`: `Nat.card K` when `Algebra.trace K L x = 0`, and `0`
otherwise. -/
theorem natCard_pow_natCard_sub_fiber (x : L) [Decidable (Algebra.trace K L x = 0)] :
    Nat.card {y : L // y ^ Nat.card K - y = x} =
      if Algebra.trace K L x = 0 then Nat.card K else 0 := by
  split_ifs with hx
  · exact natCard_pow_natCard_sub_fiber_of_trace_eq_zero hx
  · exact natCard_pow_natCard_sub_fiber_of_trace_ne_zero hx

/-- **Multiplicative Hilbert's Theorem 90 for finite fields**: in an extension `L / K` with `L`
finite, `Algebra.norm K x = 1` if and only if `x = (y : L) ^ (Nat.card K - 1)` for some unit
`y : Lˣ`. -/
theorem norm_eq_one_iff_exists_units_pow_natCard_sub_one (x : L) :
    Algebra.norm K x = 1 ↔ ∃ y : Lˣ, (y : L) ^ (Nat.card K - 1) = x := by
  let _ : Finite K := Finite.of_injective _ (algebraMap K L).injective
  by_cases hx0 : x = 0
  · subst hx0
    rw [Algebra.norm_zero]
    refine ⟨fun h ↦ (zero_ne_one h).elim, fun ⟨y, hy⟩ ↦ (pow_ne_zero _ y.ne_zero hy).elim⟩
  · have hdvd : Nat.card K - 1 ∣ Nat.card L - 1 := by
      rw [Module.natCard_eq_pow_finrank (K := K) (V := L)]
      simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (Nat.card K) 1 (Module.finrank K L)
    rw [← (algebraMap K L).injective.eq_iff, map_one, FiniteField.algebraMap_norm_eq_pow,
      ← TauCeti.FiniteField.exists_pow_eq_iff_pow_card_sub_one_div_eq_one hdvd hx0]
    constructor
    · rintro ⟨b, rfl⟩
      have hb0 : b ≠ 0 := by
        rintro rfl
        have hq : Nat.card K - 1 ≠ 0 := Nat.sub_ne_zero_of_lt Finite.one_lt_card
        exact hx0 (zero_pow hq)
      exact ⟨Units.mk0 b hb0, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y, rfl⟩

/-- Unit-group form of multiplicative Hilbert's Theorem 90 for finite fields: a unit `u : Lˣ` lies
in the kernel of `Units.map (Algebra.norm K)` if and only if `u = y ^ (Nat.card K - 1)` for some
`y : Lˣ`. -/
theorem units_norm_eq_one_iff_exists_pow_natCard_sub_one (u : Lˣ) :
    Units.map (Algebra.norm K (S := L)) u = 1 ↔ ∃ y : Lˣ, y ^ (Nat.card K - 1) = u := by
  rw [Units.ext_iff, Units.coe_map, Units.val_one]
  change Algebra.norm K (u : L) = 1 ↔ _
  rw [norm_eq_one_iff_exists_units_pow_natCard_sub_one]
  simp [Units.ext_iff]

/-- For every nonzero `c : K` in an extension `L / K` with `L` finite, the norm fiber
`{x : L // Algebra.norm K x = c}` has cardinality `(Nat.card L - 1) / (Nat.card K - 1)`. -/
theorem natCard_norm_fiber_of_ne_zero {c : K} (hc : c ≠ 0) :
    Nat.card {x : L // Algebra.norm K x = c} = (Nat.card L - 1) / (Nat.card K - 1) := by
  let _ : Finite K := Finite.of_injective _ (algebraMap K L).injective
  obtain ⟨u₀, hu₀⟩ := FiniteField.unitsMap_norm_surjective K L (Units.mk0 c hc)
  have hu₀' : Algebra.norm K (u₀ : L) = c := by
    simpa [Units.ext_iff] using hu₀
  set N : Lˣ →* Kˣ := Units.map (Algebra.norm K (S := L))
  have hmul : Nat.card N.ker * Nat.card N.range = Nat.card Lˣ :=
    Subgroup.card_ker_mul_card_range N
  have hrange : N.range = ⊤ := MonoidHom.range_eq_top.mpr (FiniteField.unitsMap_norm_surjective K L)
  rw [hrange, Subgroup.card_top, Nat.card_units, Nat.card_units] at hmul
  have hpos : 0 < Nat.card K - 1 := Nat.sub_pos_of_lt Finite.one_lt_card
  have hker : Nat.card N.ker = (Nat.card L - 1) / (Nat.card K - 1) := by
    rw [← hmul, Nat.mul_div_cancel _ hpos]
  have heq : {x : L // Algebra.norm K x = c} ≃ N.ker :=
    { toFun := fun ⟨x, hx⟩ ↦
        have hx0 : x ≠ 0 := by rintro rfl; exact hc (by rw [← hx, Algebra.norm_zero])
        ⟨Units.mk0 x hx0 * u₀⁻¹, by
          rw [MonoidHom.mem_ker, map_mul, map_inv]
          ext
          simp [N, hx, hu₀', hc]⟩
      invFun := fun ⟨z, hz⟩ ↦
        ⟨(z : L) * u₀, by
          have hz1 : Algebra.norm K (z : L) = 1 := by
            simpa [N, Units.ext_iff] using MonoidHom.mem_ker.mp hz
          rw [map_mul, hz1, one_mul, hu₀']⟩
      left_inv := fun ⟨x, _⟩ ↦ by
        ext
        simp
      right_inv := fun ⟨z, _⟩ ↦ by
        ext
        simp }
  rw [Nat.card_congr heq, hker]

/-! ### 5. Concrete Non-Vacuity Witnesses on `GaloisField 2 2` over `ZMod 2` -/

/-- Over `ZMod 2`, `GaloisField 2 2` admits a nonzero trace-zero element (which is therefore of the
form `y ^ 2 - y`). -/
theorem exists_trace_eq_zero_ne_zero_galoisField_two_two :
    ∃ x : GaloisField 2 2, x ≠ 0 ∧ Algebra.trace (ZMod 2) (GaloisField 2 2) x = 0 := by
  have hcard : Nat.card (LinearMap.ker (Algebra.trace (ZMod 2) (GaloisField 2 2))) = 2 := by
    rw [natCard_ker_trace, GaloisField.finrank 2 two_ne_zero, Nat.card_zmod]
    rfl
  have _ : Finite (LinearMap.ker (Algebra.trace (ZMod 2) (GaloisField 2 2))) := Subtype.finite
  have _ : Nontrivial (LinearMap.ker (Algebra.trace (ZMod 2) (GaloisField 2 2))) :=
    Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨⟨x, hx⟩, hne⟩ := exists_ne (0 : LinearMap.ker (Algebra.trace (ZMod 2) (GaloisField 2 2)))
  exact ⟨x, fun hx0 ↦ hne (Subtype.ext hx0), LinearMap.mem_ker.mp hx⟩

/-- Over `ZMod 2`, `GaloisField 2 2` admits an element of nonzero trace (so its Frobenius-difference
fiber is empty). -/
theorem exists_trace_ne_zero_galoisField_two_two :
    ∃ x : GaloisField 2 2, Algebra.trace (ZMod 2) (GaloisField 2 2) x ≠ 0 := by
  obtain ⟨x, hx⟩ := trace_surjective (K := ZMod 2) (L := GaloisField 2 2) 1
  exact ⟨x, hx ▸ one_ne_zero⟩

/-- Over `ZMod 2`, `GaloisField 2 2` admits a unit `x ≠ 1` with norm `1` (the `3`rd roots of unity
forming the norm-one kernel of size `(4 - 1) / (2 - 1) = 3`). -/
theorem exists_norm_eq_one_ne_one_galoisField_two_two :
    ∃ x : GaloisField 2 2, x ≠ 1 ∧ Algebra.norm (ZMod 2) x = 1 := by
  have hcard : Nat.card {x : GaloisField 2 2 // Algebra.norm (ZMod 2) x = 1} = 3 := by
    rw [natCard_norm_fiber_of_ne_zero (one_ne_zero : (1 : ZMod 2) ≠ 0),
      GaloisField.card 2 2 two_ne_zero, Nat.card_zmod]
    rfl
  have _ : Finite {x : GaloisField 2 2 // Algebra.norm (ZMod 2) x = 1} := Subtype.finite
  have _ : Nontrivial {x : GaloisField 2 2 // Algebra.norm (ZMod 2) x = 1} :=
    Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨⟨x, hx⟩, hne⟩ := exists_ne
    (⟨1, map_one (Algebra.norm (ZMod 2))⟩ : {x : GaloisField 2 2 // Algebra.norm (ZMod 2) x = 1})
  exact ⟨x, fun hx1 ↦ hne (Subtype.ext hx1), hx⟩

end RelativeHilbert90

end FiniteField
