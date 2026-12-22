module

public import Mathlib.NumberTheory.Padics.LocalField
public import TauCeti.NumberTheory.LocalField.NatCastValuation
public import TauCeti.NumberTheory.LocalField.Quaternion.Examples
public import TauCeti.NumberTheory.NumberField.PowerResidueSymbol.Ideal
public import TauCeti.NumberTheory.QuadraticForm.Global.HilbertSymbol
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Symbol
import TauCeti.NumberTheory.QuadraticForm.Global.Transport.Basic
import TauCeti.NumberTheory.QuadraticForm.Global.Transport.Predicates
import TauCeti.RingTheory.DedekindDomain.AdicValuation.NatCastValuation

/-!
# Dyadic Unramified Hilbert Symbols and Odd-Prime Power-Residue Bridges

This module develops local dyadic congruence laws and global odd-prime quadratic-residue bridges
for the norm-equation Hilbert symbol `TauCeti.hilbertSymbol`:

1. **Ternary conic equivalence and `(5, 5)_F = 1`**: over any field $F$ with $2 \neq 0$,
   $(a, b)_F = 1$ holds if and only if the ternary diagonal conic $a x^2 + b y^2 = z^2$ has a
   nontrivial solution in $F^3$; over any field with $5 \neq 0$, $(5, 5)_F = 1$.
2. **Dyadic local congruence laws**: over any nonarchimedean local field $L$ with $2 \neq 0$,
   every local unit $a \equiv 1 \pmod{4}$ pairs trivially with every local unit $b$
   (`TauCeti.hilbertSymbol_one_add_four_mul_unit_eq_one`), giving mod-$4$ invariance on local units
   (`TauCeti.hilbertSymbol_eq_of_valuation_sub_le_four`) and $(5, b)_L = 1$ on local units. When
   $v_L(2) = 1$ (unramified dyadic place), congruence modulo $8$ implies square-class equivalence
   (`TauCeti.isSquare_mul_inv_of_valuation_sub_le_eight`) and full invariance
   $(a, b)_L = (a', b)_L$ for all $b \in L^\times$; moreover, when the residue field has
   cardinality $2^f$ with $f$ odd, $(-1, -1)_L = -1$
   (`TauCeti.hilbertSymbol_neg_one_neg_one_eq_neg_one_of_unramified_odd_degree`).
3. **Number-field Hilbert symbol and quadratic power-residue symbol bridge**: every
   characteristic-zero ring of integers `𝓞 K` carries `HasEnoughRootsOfUnity (𝓞 K) 2` via `-1`.
   At every odd finite place $v$ of a number field $K$, the localized Hilbert symbol $(a, b)_v$ is
   $1$ when $v(b)$ is even and agrees with the quadratic power-residue symbol
   $(a / \mathfrak{p}_v)_2$ when $v(b)$ is odd, yielding the general parity formula
   $(a, b)_v = (a / \mathfrak{p}_v)_2^{v(b)}$ and the global odd-place product bridge to
   `Ideal.powerResidueSymbolIdeal`.
4. **Inert dyadic place in a number field**: when $(2) \subset \mathcal{O}_K$ is prime, the unique
   dyadic place $v_2$ satisfies mod-$4$ invariance on odd integers, mod-$8$ invariance against all
   $b \in K^\times$, Galois invariance under $\mathrm{Aut}(K / \mathbb{Q})$
   (`TauCeti.hilbertSymbol_unitAtFinitePlace_two_inert_galois`), and $(-1, -1)_{v_2} = -1$ whenever
   $[K : \mathbb{Q}]$ is odd.
5. **Concrete witnesses**: explicit evaluations over $\mathbb{Q}_2$ and $\mathbb{Q}$ witnessing
   $(5, 5)_2 = 1$, $(5, -1)_2 = 1$, $(-1, -1)_{v_2} = -1$, and sharpness of the unit/mod-$8$
   hypotheses via $(1, 2)_2 = 1 \neq -1 = (5, 2)_2$.

## Main declarations

- `TauCeti.hilbertSymbol_eq_one_iff_exists_sq_add_sq_eq_sq`,
  `TauCeti.hilbertSymbol_five_five_eq_one`
- `TauCeti.hilbertSymbol_one_add_four_mul_unit_eq_one`, `TauCeti.hilbertSymbol_five_unit_eq_one`,
  `TauCeti.hilbertSymbol_eq_of_valuation_sub_le_four`,
  `TauCeti.isSquare_mul_inv_of_valuation_sub_le_eight`,
  `TauCeti.hilbertSymbol_eq_of_valuation_sub_le_eight`,
  `TauCeti.hilbertSymbol_neg_one_neg_one_eq_neg_one_of_unramified_odd_degree`
- `NumberField.RingOfIntegers.hasEnoughRootsOfUnity_two`,
  `Ideal.powerResidueSymbol_two_eq_ite`, `Ideal.powerResidueSymbol_two_eq_one_iff`
- `TauCeti.toAdd_normalizedValuation_unitAtFinitePlace_coe`,
  `TauCeti.hilbertSymbol_unitAtFinitePlace_eq_one_of_even_valuation`,
  `TauCeti.hilbertSymbol_unitAtFinitePlace_eq_powerResidueSymbol`,
  `TauCeti.hilbertSymbol_unitAtFinitePlace_eq_powerResidueSymbol_of_odd_multiplicity`,
  `TauCeti.hilbertSymbol_unitAtFinitePlace_eq_powerResidueSymbol_pow_multiplicity`,
  `TauCeti.finprod_odd_hilbertSymbol_eq_powerResidueSymbolIdeal`,
  `TauCeti.finprod_odd_hilbertSymbol_eq_powerResidueSymbolIdeal_mul`
- `TauCeti.valuation_two_eq_one_iff_ne_of_asIdeal_eq_span_two`,
  `TauCeti.hilbertSymbol_unitAtFinitePlace_two_inert_eq_of_congr_four`,
  `TauCeti.hilbertSymbol_unitAtFinitePlace_two_inert_eq_of_congr_eight`,
  `TauCeti.hilbertSymbol_unitAtFinitePlace_two_inert_galois`,
  `TauCeti.hilbertSymbol_unitAtFinitePlace_two_inert_neg_one_neg_one`
- `TauCeti.hilbertSymbol_five_five_padicTwo`, `TauCeti.hilbertSymbol_five_neg_one_padicTwo`,
  `TauCeti.hilbertSymbol_one_two_padicTwo_eq_one`,
  `TauCeti.hilbertSymbol_five_two_padicTwo_eq_neg_one`,
  `TauCeti.hilbertSymbol_one_two_ne_five_two_padicTwo`,
  `TauCeti.hilbertSymbol_rat_two_inert_neg_one_neg_one`

## References

* Christine McMeekin, *On the Asymptotics of a Prime Spin Relation*, arXiv:1807.00892 (2018)
  (source licensed under CC BY 4.0).
-/

public section

open scoped WithZero
open ValuativeRel IsLocalRing IsDedekindDomain NumberField

/-! ### Roots of Unity in Rings of Integers and Quadratic Power-Residue Symbols -/

namespace NumberField.RingOfIntegers

/-- The ring of integers of a characteristic-zero field contains the primitive square root of
unity `-1`, so it satisfies `HasEnoughRootsOfUnity (𝓞 K) 2`. -/
instance hasEnoughRootsOfUnity_two {K : Type*} [Field K] [CharZero K] :
    HasEnoughRootsOfUnity (𝓞 K) 2 where
  prim := ⟨-1, IsPrimitiveRoot.neg_one 0 (by decide)⟩
  cyc := rootsOfUnity.isCyclic _ _

end NumberField.RingOfIntegers

namespace Ideal

section QuadraticPowerResidue

variable {K : Type*} [Field K] [NumberField K]

/-- For a maximal ideal `P` of `𝓞 K` with odd absolute norm and a nonzero residue `x : 𝓞 K ⧸ P`,
the quadratic power-residue symbol `(x / P)_2` equals `1` if `x` is a square and `-1` otherwise. -/
theorem powerResidueSymbol_two_eq_ite {P : Ideal (𝓞 K)} [P.IsMaximal]
    (hP : (Ideal.absNorm P).Coprime 2) {x : 𝓞 K ⧸ P} (hx : x ≠ 0) [Decidable (IsSquare x)] :
    Ideal.powerResidueSymbol P 2 x =
      if IsSquare x then (1 : 𝓞 K) else (-1 : 𝓞 K) := by
  let _ := Ideal.Quotient.field P
  have hPbot : P ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField ‹_› (RingOfIntegers.not_isField K)
  let _ : Finite (𝓞 K ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hPbot
  let _ : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite (𝓞 K ⧸ P)
  have hcard : Fintype.card (𝓞 K ⧸ P) = Ideal.absNorm P := by
    rw [Ideal.absNorm_of_ne_bot hPbot, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  have hchar : ringChar (𝓞 K ⧸ P) ≠ 2 := by
    intro h2
    have hdvd : 2 ∣ Fintype.card (𝓞 K ⧸ P) := by
      have : CharP (𝓞 K ⧸ P) 2 := h2 ▸ ringChar.charP (𝓞 K ⧸ P)
      obtain ⟨n, hcard2⟩ := FiniteField.card (𝓞 K ⧸ P) 2
      rw [hcard2.2]
      exact dvd_pow_self 2 n.property.ne'
    rw [hcard] at hdvd
    exact Nat.not_coprime_of_dvd_of_dvd (by norm_num) hdvd dvd_rfl hP
  have hodd : Odd (Fintype.card (𝓞 K ⧸ P)) := by
    rw [hcard]
    exact Nat.coprime_two_right.mp hP
  have hdiv : (Ideal.absNorm P - 1) / 2 = Fintype.card (𝓞 K ⧸ P) / 2 := by
    rw [hcard]
    obtain ⟨m, hm⟩ := hodd
    omega
  split_ifs with hsq
  · classical
    have heuler := quadraticChar_eq_pow_of_char_ne_two hchar hx
    rw [Ideal.powerResidueSymbol_eq_iff hP (by norm_num), map_one, hdiv]
    rw [(quadraticChar_one_iff_isSquare hx).mpr hsq] at heuler
    by_cases hpow : x ^ (Fintype.card (𝓞 K ⧸ P) / 2) = 1
    · exact hpow.symm
    · rw [ite_eq_right hpow] at heuler
      norm_num at heuler
  · classical
    have heuler := quadraticChar_eq_pow_of_char_ne_two hchar hx
    rw [Ideal.powerResidueSymbol_eq_iff hP (by norm_num), map_neg, map_one, hdiv]
    rw [quadraticChar_neg_one_iff_not_isSquare.mpr hsq] at heuler
    have hne1 : x ^ (Fintype.card (𝓞 K ⧸ P) / 2) ≠ 1 := by
      intro hpow
      rw [ite_eq_left hpow] at heuler
      norm_num at heuler
    have hsq1 : (x ^ (Fintype.card (𝓞 K ⧸ P) / 2)) ^ 2 = 1 := by
      rw [← pow_mul]
      have hexp : Fintype.card (𝓞 K ⧸ P) / 2 * 2 = Fintype.card (𝓞 K ⧸ P) - 1 := by
        obtain ⟨m, hm⟩ := hodd
        omega
      rw [hexp]
      exact FiniteField.pow_card_sub_one_eq_one x hx
    exact (sq_eq_one_iff.mp hsq1).resolve_left hne1 |>.symm

/-- For a maximal ideal `P` of `𝓞 K` with odd absolute norm and a nonzero residue `x : 𝓞 K ⧸ P`,
the quadratic power-residue symbol `(x / P)_2` equals `1` if and only if `x` is a square. -/
theorem powerResidueSymbol_two_eq_one_iff {P : Ideal (𝓞 K)} [P.IsMaximal]
    (hP : (Ideal.absNorm P).Coprime 2) {x : 𝓞 K ⧸ P} (hx : x ≠ 0) :
    Ideal.powerResidueSymbol P 2 x = 1 ↔ IsSquare x := by
  classical
  rw [powerResidueSymbol_two_eq_ite hP hx]
  split_ifs with hsq
  · simp [hsq]
  · simp only [hsq, iff_false]
    intro hneg
    have h2 : (2 : 𝓞 K) = 0 := by
      calc
        (2 : 𝓞 K) = 1 - (-1) := by ring
        _ = 1 - 1 := by rw [hneg]
        _ = 0 := sub_self 1
    exact two_ne_zero h2

end QuadraticPowerResidue

end Ideal

namespace TauCeti

/-! ### Ternary Conic Equivalence and `(5, 5)_F = 1` -/

section FieldGeneric

variable {F : Type*} [Field F]

/-- Over a field with `2 ≠ 0`, the Hilbert symbol `(a, b)_F` equals `1` if and only if the ternary
diagonal conic `a x² + b y² = z²` admits a nontrivial solution `(x, y, z) ≠ (0, 0, 0)` in `F³`. -/
theorem hilbertSymbol_eq_one_iff_exists_sq_add_sq_eq_sq (h2 : (2 : F) ≠ 0) (a b : Fˣ) :
    hilbertSymbol a b = 1 ↔
      ∃ x y z : F, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ (a : F) * x ^ 2 + (b : F) * y ^ 2 = z ^ 2 := by
  have : Invertible (2 : F) := invertibleOfNonzero h2
  rw [hilbertSymbol_eq_one_iff]
  constructor
  · rintro ⟨u, v, huv⟩
    refine ⟨v, 1, u, Or.inr (Or.inl one_ne_zero), ?_⟩
    linear_combination huv
  · rintro ⟨x, y, z, hne, heq⟩
    by_cases hy : y = 0
    · subst hy
      have hx : x ≠ 0 := by
        intro hx0
        subst hx0
        have hz0 : z = 0 := by simpa using heq.symm
        rcases hne with h | h | h <;> contradiction
      have ha_sq : IsSquare a := by
        refine ⟨Units.mk0 (z / x) (fun hzx ↦ ?_), Units.ext ?_⟩
        · have hz0 : z = 0 := (div_eq_zero_iff.mp hzx).resolve_right hx
          have hax : (a : F) * x ^ 2 = 0 := by simpa [hz0] using heq
          exact mul_ne_zero a.ne_zero (pow_ne_zero 2 hx) hax
        · simp only [Units.val_mul, Units.val_mk0]
          field_simp
          linear_combination heq
      exact (hilbertSymbol_eq_one_iff a b).mp (hilbertSymbol_eq_one_of_isSquare_left ha_sq b)
    · refine ⟨z / y, x / y, ?_⟩
      field_simp
      linear_combination heq

/-- Over any field with `5 ≠ 0`, `(5, 5)_F = 1`, witnessed by `5 = 5² - 5 · 2²`. -/
theorem hilbertSymbol_five_five_eq_one (h5 : (5 : F) ≠ 0) :
    hilbertSymbol (Units.mk0 (5 : F) h5) (Units.mk0 (5 : F) h5) = 1 :=
  (hilbertSymbol_eq_one_iff _ _).mpr ⟨5, 2, by norm_num⟩

end FieldGeneric

/-! ### Dyadic Local Hilbert Symbol Laws -/

section DyadicLocal

variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]

/-- Over any nonarchimedean local field `L` with `2 ≠ 0`, a local unit `a ≡ 1 (mod 4)` has
trivial Hilbert symbol `(a, b)_L = 1` against every local unit `b`. -/
theorem hilbertSymbol_one_add_four_mul_unit_eq_one (h2 : (2 : L) ≠ 0) {a b : Lˣ}
    (ha : valuation L (a : L) = 1) (hb : valuation L (b : L) = 1)
    (ha4 : valuation L ((a : L) - 1) ≤ valuation L (4 : L)) :
    hilbertSymbol a b = 1 := by
  have : Invertible (2 : L) := invertibleOfNonzero h2
  have h4 : (4 : L) ≠ 0 := by
    rw [show (4 : L) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  have hc_mem : ((a : L) - 1) / 4 ∈ 𝒪[L] := by
    rw [Valuation.mem_integer_iff, map_div₀]
    exact div_le_one_of_le₀ ha4 zero_le
  let c : 𝒪[L] := ⟨((a : L) - 1) / 4, hc_mem⟩
  have ha_eq : (a : L) = 1 + 4 * (c : L) := by
    dsimp only [c]
    field_simp
    ring
  by_cases hrange : residue 𝒪[L] c ∈ Set.range (fun t : 𝓀[L] ↦ t ^ 2 + t)
  · exact hilbertSymbol_eq_one_of_isSquare_left
      (isSquare_of_eq_one_add_four_mul ha_eq ha hrange) b
  · have hc : ∀ t : 𝓀[L], t ^ 2 + t ≠ residue 𝒪[L] c := fun t ht ↦ hrange ⟨t, ht⟩
    rw [hilbertSymbol_eq_one_iff, ha_eq, exists_eq_sq_sub_one_add_four_mul_mul_sq_iff_even h2 hc]
    have hnb : normalizedValuation L b = 1 := (normalizedValuation_eq_one_iff b).mpr hb
    rw [hnb, toAdd_one]
    exact Even.zero

/-- Over a nonarchimedean local field `L` with `2 ≠ 0`, if `5` is a local unit then `(5, b)_L = 1`
for every local unit `b`. -/
theorem hilbertSymbol_five_unit_eq_one (h2 : (2 : L) ≠ 0) (h5 : (5 : L) ≠ 0)
    (h5v : valuation L (5 : L) = 1) {b : Lˣ} (hb : valuation L (b : L) = 1) :
    hilbertSymbol (Units.mk0 (5 : L) h5) b = 1 :=
  hilbertSymbol_one_add_four_mul_unit_eq_one h2 (by simpa using h5v) hb
    (by rw [Units.val_mk0, show (5 : L) - 1 = 4 by norm_num])

/-- Modulo-`4` invariance of the local Hilbert symbol on local units: if `a, a', b ∈ Lˣ` are local
units and `v(a - a') ≤ v(4)`, then `(a, b)_L = (a', b)_L`. -/
theorem hilbertSymbol_eq_of_valuation_sub_le_four (h2 : (2 : L) ≠ 0) {a a' b : Lˣ}
    (ha : valuation L (a : L) = 1) (ha' : valuation L (a' : L) = 1)
    (hb : valuation L (b : L) = 1) (haa' : valuation L ((a : L) - a') ≤ valuation L (4 : L)) :
    hilbertSymbol a b = hilbertSymbol a' b := by
  have h1 : valuation L ((a * a'⁻¹ : Lˣ) : L) = 1 := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, ha, ha', inv_one, mul_one]
  have h4 : valuation L (((a * a'⁻¹ : Lˣ) : L) - 1) ≤ valuation L (4 : L) := by
    have hsub : ((a * a'⁻¹ : Lˣ) : L) - 1 = ((a : L) - a') / a' := by
      rw [Units.val_mul, Units.val_inv_eq_inv_val]
      field_simp
    rw [hsub, map_div₀, ha', div_one]
    exact haa'
  have hmul : hilbertSymbol (a * a'⁻¹) b = 1 :=
    hilbertSymbol_one_add_four_mul_unit_eq_one h2 h1 hb h4
  calc
    hilbertSymbol a b = hilbertSymbol (a * a'⁻¹ * a') b := by simp
    _ = hilbertSymbol (a * a'⁻¹) b * hilbertSymbol a' b := hilbertSymbol_mul_left h2 b _ _
    _ = hilbertSymbol a' b := by rw [hmul, one_mul]

/-- At an unramified dyadic local field (`v_L(2) = 1`), two elements with `a'` a local unit and
`v(a - a') ≤ v(8)` lie in the same square class: `a * a'⁻¹` is a square in `Lˣ`. -/
theorem isSquare_mul_inv_of_valuation_sub_le_eight (h2 : (2 : L) ≠ 0)
    (he : natCastValuation L 2 h2 = 1) {a a' : Lˣ} (ha' : valuation L (a' : L) = 1)
    (haa' : valuation L ((a : L) - a') ≤ valuation L (8 : L)) :
    IsSquare (a * a'⁻¹) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (R := 𝒪[L])
  have hval2 : valuation L (2 : L) = valuation L (π : L) := by
    have h := valuation_natCast_eq_pow hπ 2 h2
    simpa [he] using h
  have hval8 : valuation L (8 : L) = valuation L ((π : L) ^ 3) := by
    rw [show (8 : L) = 2 ^ 3 by norm_num, map_pow, map_pow, hval2]
  have hmem : a * a'⁻¹ ∈ unitFiltration L (2 * natCastValuation L 2 h2 + 1) := by
    rw [he, show 2 * 1 + 1 = 2 + 1 by norm_num, mem_unitFiltration_succ_valuation 2 _ π hπ]
    have hsub : ((a * a'⁻¹ : Lˣ) : L) - 1 = ((a : L) - a') / a' := by
      rw [Units.val_mul, Units.val_inv_eq_inv_val]
      field_simp
    rw [hsub, map_div₀, ha', div_one, ← hval8]
    exact haa'
  obtain ⟨z, hz⟩ := unitFiltration_le_range_powMonoidHom_two h2 hmem
  exact ⟨z, by simpa [powMonoidHom_apply, sq] using hz.symm⟩

/-- Modulo-`8` invariance of the Hilbert symbol at an unramified dyadic local field (`v_L(2) = 1`):
if `a'` is a local unit and `v(a - a') ≤ v(8)`, then `(a, b)_L = (a', b)_L` for every `b ∈ Lˣ`. -/
theorem hilbertSymbol_eq_of_valuation_sub_le_eight (h2 : (2 : L) ≠ 0)
    (he : natCastValuation L 2 h2 = 1) {a a' : Lˣ} (ha' : valuation L (a' : L) = 1)
    (haa' : valuation L ((a : L) - a') ≤ valuation L (8 : L)) (b : Lˣ) :
    hilbertSymbol a b = hilbertSymbol a' b := by
  have : Invertible (2 : L) := invertibleOfNonzero h2
  have hsq : IsSquare (a * a'⁻¹) := isSquare_mul_inv_of_valuation_sub_le_eight h2 he ha' haa'
  calc
    hilbertSymbol a b = hilbertSymbol (a * a'⁻¹ * a') b := by simp
    _ = hilbertSymbol (a * a'⁻¹) b * hilbertSymbol a' b := hilbertSymbol_mul_left h2 b _ _
    _ = hilbertSymbol a' b := by rw [hilbertSymbol_eq_one_of_isSquare_left hsq b, one_mul]

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
/-- Clearing denominators for `x² + y² + 1 = 0` in a valued field yields integral elements
`a, b, c ∈ 𝒪[L]` with `a² + b² + c² = 0` and at least one equal to `1`. -/
private lemma exists_integral_sq_add_sq_add_sq_eq_zero {x y : L}
    (hxy : x ^ 2 + y ^ 2 + 1 = 0) :
    ∃ a b c : 𝒪[L], a ^ 2 + b ^ 2 + c ^ 2 = 0 ∧ (a = 1 ∨ b = 1 ∨ c = 1) := by
  rcases le_total (valuation L x) (valuation L y) with hxy_le | hyx_le
  · rcases le_total (valuation L y) 1 with hy1 | h1y
    · refine ⟨⟨x, (Valuation.mem_integer_iff _ _).mpr (hxy_le.trans hy1)⟩,
        ⟨y, (Valuation.mem_integer_iff _ _).mpr hy1⟩, 1, Subtype.ext ?_, Or.inr (Or.inr rfl)⟩
      simpa using hxy
    · have hy0 : y ≠ 0 := by
        intro hyz
        simp [hyz] at h1y
      have hx_mem : x / y ∈ 𝒪[L] := by
        rw [Valuation.mem_integer_iff, map_div₀]
        exact div_le_one_of_le₀ hxy_le zero_le
      have h1_mem : 1 / y ∈ 𝒪[L] := by
        rw [Valuation.mem_integer_iff, map_div₀, map_one]
        exact div_le_one_of_le₀ h1y zero_le
      refine ⟨⟨x / y, hx_mem⟩, 1, ⟨1 / y, h1_mem⟩, Subtype.ext ?_, Or.inr (Or.inl rfl)⟩
      simp only [Subring.coe_add, Subring.coe_pow, OneMemClass.coe_one, ZeroMemClass.coe_zero]
      field_simp
      linear_combination hxy
  · rcases le_total (valuation L x) 1 with hx1 | h1x
    · refine ⟨⟨x, (Valuation.mem_integer_iff _ _).mpr hx1⟩,
        ⟨y, (Valuation.mem_integer_iff _ _).mpr (hyx_le.trans hx1)⟩, 1, Subtype.ext ?_,
        Or.inr (Or.inr rfl)⟩
      simpa using hxy
    · have hx0 : x ≠ 0 := by
        intro hxz
        simp [hxz] at h1x
      have hy_mem : y / x ∈ 𝒪[L] := by
        rw [Valuation.mem_integer_iff, map_div₀]
        exact div_le_one_of_le₀ hyx_le zero_le
      have h1_mem : 1 / x ∈ 𝒪[L] := by
        rw [Valuation.mem_integer_iff, map_div₀, map_one]
        exact div_le_one_of_le₀ h1x zero_le
      refine ⟨1, ⟨y / x, hy_mem⟩, ⟨1 / x, h1_mem⟩, Subtype.ext ?_, Or.inl rfl⟩
      simp only [Subring.coe_add, Subring.coe_pow, OneMemClass.coe_one, ZeroMemClass.coe_zero]
      field_simp
      linear_combination hxy

/-- Over an unramified dyadic local field `L` (`v_L(2) = 1`) whose residue field has cardinality
`2 ^ f` with `f` odd, the Hilbert symbol `(-1, -1)_L` equals `-1`. -/
theorem hilbertSymbol_neg_one_neg_one_eq_neg_one_of_unramified_odd_degree (h2 : (2 : L) ≠ 0)
    (he : natCastValuation L 2 h2 = 1) {f : ℕ} (hf : Odd f) (hcard : Nat.card 𝓀[L] = 2 ^ f) :
    hilbertSymbol (-1 : Lˣ) (-1 : Lˣ) = -1 := by
  refine (Int.units_eq_one_or _).resolve_left fun h1 ↦ ?_
  obtain ⟨x, y, hxy⟩ := (hilbertSymbol_eq_one_iff (-1 : Lˣ) (-1 : Lˣ)).mp h1
  have hsum : x ^ 2 + y ^ 2 + 1 = 0 := by
    simp only [Units.val_neg, Units.val_one] at hxy
    linear_combination -hxy
  obtain ⟨a, b, c, habc, hprim⟩ := exists_integral_sq_add_sq_add_sq_eq_zero hsum
  have hspan2 : Ideal.span {(2 : 𝒪[L])} = 𝓂[L] := by
    have h := span_natCast_eq_maximalIdeal_pow L 2 h2
    simpa [he] using h
  have h2_mem : (2 : 𝒪[L]) ∈ 𝓂[L] := hspan2 ▸ Ideal.mem_span_singleton_self (2 : 𝒪[L])
  have h2_res : (2 : 𝓀[L]) = 0 := by
    rw [← map_ofNat (residue 𝒪[L]) 2]
    exact (residue_eq_zero_iff (2 : 𝒪[L])).mpr h2_mem
  have hadd_mem : a + b + c ∈ 𝓂[L] := by
    rw [← residue_eq_zero_iff]
    have hsq0 : (residue 𝒪[L] (a + b + c)) ^ 2 = 0 := by
      have hres : residue 𝒪[L] (a ^ 2 + b ^ 2 + c ^ 2) = 0 := by rw [habc, map_zero]
      simp only [map_add, map_pow] at hres ⊢
      linear_combination hres +
        (residue 𝒪[L] a * residue 𝒪[L] b + residue 𝒪[L] a * residue 𝒪[L] c +
          residue 𝒪[L] b * residue 𝒪[L] c) * h2_res
    exact eq_zero_of_pow_eq_zero hsq0
  rw [← hspan2, Ideal.mem_span_singleton] at hadd_mem
  obtain ⟨w, hw⟩ := hadd_mem
  have hc_eq : c = 2 * w - a - b := by linear_combination hw
  have h2_ne_O : (2 : 𝒪[L]) ≠ 0 := fun h ↦ h2 <| by
    rw [← map_ofNat 𝒪[L].subtype 2, h, map_zero]
  have hmul2 : (2 : 𝒪[L]) * (a ^ 2 + a * b + b ^ 2 + 2 * w ^ 2 - 2 * w * (a + b)) = 0 := by
    linear_combination habc - (c + (2 * w - a - b)) * hc_eq
  have hquad : a ^ 2 + a * b + b ^ 2 + 2 * w ^ 2 - 2 * w * (a + b) = 0 :=
    (mul_eq_zero.mp hmul2).resolve_left h2_ne_O
  have hres_quad : (residue 𝒪[L] a) ^ 2 + residue 𝒪[L] a * residue 𝒪[L] b +
      (residue 𝒪[L] b) ^ 2 = 0 := by
    have hq := congrArg (residue 𝒪[L]) hquad
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_zero, h2_res, zero_mul,
      add_zero, sub_zero] at hq
    exact hq
  have hb_ne : residue 𝒪[L] b ≠ 0 := by
    intro hb0
    have ha0 : residue 𝒪[L] a = 0 := by
      have : (residue 𝒪[L] a) ^ 2 = 0 := by simpa [hb0] using hres_quad
      exact eq_zero_of_pow_eq_zero this
    have hc0 : residue 𝒪[L] c = 0 := by
      have h0 : residue 𝒪[L] (a + b + c) = 0 := by
        rw [hw, map_mul, map_ofNat, h2_res, zero_mul]
      simp only [map_add, ha0, hb0, zero_add] at h0
      exact h0
    rcases hprim with rfl | rfl | rfl
    · simp at ha0
    · simp at hb0
    · simp at hc0
  set t : 𝓀[L] := residue 𝒪[L] a / residue 𝒪[L] b
  have ht_quad : t ^ 2 + t + 1 = 0 := by
    dsimp only [t]
    field_simp [hb_ne]
    linear_combination hres_quad
  have ht0 : t ≠ 0 := by
    intro htz
    simp [htz] at ht_quad
  have ht1 : t ≠ 1 := by
    intro hto
    have : (1 : 𝓀[L]) = 0 := by
      rw [hto] at ht_quad
      linear_combination ht_quad - h2_res
    exact one_ne_zero this
  let u : 𝓀[L]ˣ := Units.mk0 t ht0
  have hu3 : u ^ 3 = 1 := by
    ext
    simp only [u, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
    linear_combination (t - 1) * ht_quad
  have hu1 : u ≠ 1 := fun h ↦ ht1 (congrArg Units.val h)
  have hord : orderOf u = 3 := by
    have hdvd : orderOf u ∣ 3 := orderOf_dvd_of_pow_eq_one hu3
    have hne1 : orderOf u ≠ 1 := fun h ↦ hu1 (orderOf_eq_one_iff.mp h)
    exact (Nat.dvd_prime Nat.prime_three).mp hdvd |>.resolve_left hne1
  have h3dvd : 3 ∣ Nat.card 𝓀[L]ˣ := by
    rw [← hord]
    exact orderOf_dvd_natCard u
  rw [Nat.card_units, hcard] at h3dvd
  obtain ⟨k, rfl⟩ := hf
  obtain ⟨m, hm⟩ := h3dvd
  have h1le : 1 ≤ 2 ^ (2 * k + 1) := Nat.one_le_two_pow
  have h2eq : 2 ^ (2 * k + 1) = 3 * m + 1 := Nat.eq_add_of_sub_eq h1le hm
  have hpow : 2 ^ (2 * k + 1) % 3 = 2 := by
    rw [pow_succ, pow_mul]
    norm_num [Nat.mul_mod, Nat.pow_mod]
  rw [h2eq] at hpow
  omega

end DyadicLocal

/-! ### Number-Field Hilbert Symbol and Quadratic Power-Residue Symbol Bridge -/

/-- Helper converting a `ℤˣ`-valued `finprod` over a finite support to a `Finset.prod` cast into
a commutative ring. -/
private lemma coe_finprod_units_eq_finset_prod {α R : Type*} [CommRing R] {f : α → ℤˣ}
    {s : Finset α} (hs : ∀ x, f x ≠ 1 → x ∈ s) :
    (((∏ᶠ x, f x : ℤˣ) : ℤ) : R) = ∏ x ∈ s, (((f x : ℤˣ) : ℤ) : R) := by
  rw [finprod_eq_prod_of_mulSupport_subset f (fun x hx ↦ hs x hx)]
  simp only [Units.coe_prod, Int.cast_prod]

section NumberFieldOddBridge

open IsDedekindDomain.HeightOneSpectrum

variable {K : Type*} [Field K] [NumberField K]

/-- Rewriting helper for `Ideal.powerResidueSymbol P 2 (Ideal.Quotient.mk P a) ^ multiplicity P I`
along an ideal equality `P = Q`. -/
private lemma powerResidueSymbol_pow_multiplicity_congr {P Q : Ideal (𝓞 K)}
    [P.IsMaximal] [Q.IsMaximal] (h : P = Q) (a : 𝓞 K) (I : Ideal (𝓞 K)) :
    Ideal.powerResidueSymbol P 2 (Ideal.Quotient.mk P a) ^ multiplicity P I =
      Ideal.powerResidueSymbol Q 2 (Ideal.Quotient.mk Q a) ^ multiplicity Q I := by
  subst h
  rfl

/-- For a nonzero integer `b : 𝓞 K`, the additive normalized valuation of its image in `K_v`
equals the ideal multiplicity of `v.asIdeal` in `Ideal.span {b}`. -/
theorem toAdd_normalizedValuation_unitAtFinitePlace_coe (v : HeightOneSpectrum (𝓞 K))
    {b : 𝓞 K} (hb : (b : K) ≠ 0) :
    (TauCeti.normalizedValuation (v.adicCompletion K)
        (v.unitAtFinitePlace (Units.mk0 (b : K) hb))).toAdd =
      (multiplicity v.asIdeal (Ideal.span {b}) : ℤ) := by
  have hbO : b ≠ 0 := fun h ↦ hb (by simp [h])
  have hnorm :
      (TauCeti.normalizedValuation (v.adicCompletion K)
          (v.unitAtFinitePlace (Units.mk0 (b : K) hb)) : ℤᵐ⁰) =
        WithZero.exp (multiplicity v.asIdeal (Ideal.span {b}) : ℤ) := by
    rw [← TauCeti.normalizedValuationWithZero_coe, v.normalizedValuationWithZero_adicCompletion,
      valued_unitAtFinitePlace, Units.val_mk0, show (b : K) = algebraMap (𝓞 K) K b from rfl,
      v.valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity hbO,
      ← WithZero.exp_neg, neg_neg]
  have hexp :
      WithZero.exp (TauCeti.normalizedValuation (v.adicCompletion K)
          (v.unitAtFinitePlace (Units.mk0 (b : K) hb))).toAdd =
        WithZero.exp (multiplicity v.asIdeal (Ideal.span {b}) : ℤ) := by
    rw [WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd]
    exact hnorm
  exact WithZero.exp_injective hexp

/-- At an odd finite place `v` (`v.valuation K 2 = 1`), if `a` is a `v`-adic unit and `b` has
even `v`-adic valuation, then the localized Hilbert symbol `(a, b)_v` equals `1`. -/
theorem hilbertSymbol_unitAtFinitePlace_eq_one_of_even_valuation
    {v : HeightOneSpectrum (𝓞 K)} (h2 : v.valuation K 2 = 1) {a b : Kˣ}
    (ha : v.valuation K a = 1)
    (hb : Even (TauCeti.normalizedValuation (v.adicCompletion K) (v.unitAtFinitePlace b)).toAdd) :
    hilbertSymbol (v.unitAtFinitePlace a) (v.unitAtFinitePlace b) = 1 := by
  obtain ⟨k, hk⟩ := hb
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer (v.adicCompletion K)
  have hϖ_val : (TauCeti.normalizedValuation (v.adicCompletion K) ϖ).toAdd = 1 := by
    rw [(isUniformizer_def ϖ).mp hϖ, toAdd_ofAdd]
  let b' : (v.adicCompletion K)ˣ := v.unitAtFinitePlace b * (ϖ ^ (-k)) ^ 2
  have hb'_norm : TauCeti.normalizedValuation (v.adicCompletion K) b' = 1 := by
    apply Multiplicative.toAdd.injective
    simp only [b', map_mul, map_pow, map_zpow, toAdd_mul, toAdd_pow, toAdd_zpow, hϖ_val, hk,
      toAdd_one]
    ring
  have hb'_valued : Valued.v (b' : v.adicCompletion K) = 1 := by
    have h := v.normalizedValuationWithZero_adicCompletion (K := K) (b' : v.adicCompletion K)
    rw [normalizedValuationWithZero_coe, hb'_norm] at h
    simpa [inv_eq_one] using h.symm
  rw [← hilbertSymbol_mul_sq_right (v.unitAtFinitePlace a) (v.unitAtFinitePlace b) (ϖ ^ (-k))]
  exact hilbertSymbol_eq_one_of_valued_eq_one h2 (by rwa [valued_unitAtFinitePlace]) hb'_valued

/-- At an odd finite place `v` (`v.valuation K 2 = 1`), `Ideal.absNorm v.asIdeal` is coprime to
`2`. -/
private lemma coprime_absNorm_two_of_valuation_two_eq_one {v : HeightOneSpectrum (𝓞 K)}
    (h2 : v.valuation K 2 = 1) : (Ideal.absNorm v.asIdeal).Coprime 2 := by
  have h2notmem : (2 : 𝓞 K) ∉ v.asIdeal := by
    rw [← v.intValuation_eq_one_iff, ← v.valuation_of_algebraMap (K := K)]
    exact_mod_cast h2
  have hchar : ringChar 𝓀[v.adicCompletion K] ≠ 2 := by
    intro hc
    exact h2notmem ((v.ringChar_residueField_adicCompletion_dvd_iff (K := K) (n := 2)).mp
      (hc ▸ dvd_rfl))
  rw [← v.natCard_residueField_adicCompletion_eq_absNorm (K := K)]
  let _ : Fintype 𝓀[v.adicCompletion K] := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  obtain ⟨p, _, n, hp, hcard⟩ := FiniteField.card' 𝓀[v.adicCompletion K]
  have hp_prime : Nat.Prime p := (Nat.irreducible_iff_nat_prime p).mp hp
  have hp2 : p ≠ 2 := by
    rwa [ringChar.eq 𝓀[v.adicCompletion K] p] at hchar
  rw [hcard]
  exact ((Nat.coprime_primes hp_prime Nat.prime_two).mpr hp2).pow_left n

/-- **Local Hilbert symbol and quadratic power-residue symbol bridge.** At an odd finite place
`v` (`v.valuation K 2 = 1`), if `a ∈ 𝓞 K` has `v.valuation K a = 1` and `b ∈ Kˣ` has odd
`v`-adic valuation, then `(a, b)_v = (a / v)_2` in `𝓞 K`. -/
theorem hilbertSymbol_unitAtFinitePlace_eq_powerResidueSymbol
    {v : HeightOneSpectrum (𝓞 K)} (h2 : v.valuation K 2 = 1) {a : 𝓞 K}
    (ha0 : (a : K) ≠ 0) (ha : v.valuation K (a : K) = 1) {b : Kˣ}
    (hb : Odd (TauCeti.normalizedValuation (v.adicCompletion K) (v.unitAtFinitePlace b)).toAdd) :
    (((hilbertSymbol (v.unitAtFinitePlace (Units.mk0 (a : K) ha0))
        (v.unitAtFinitePlace b) : ℤˣ) : ℤ) : 𝓞 K) =
      Ideal.powerResidueSymbol v.asIdeal 2 (Ideal.Quotient.mk v.asIdeal a) := by
  classical
  have h2notmem : (2 : 𝓞 K) ∉ v.asIdeal := by
    rw [← v.intValuation_eq_one_iff, ← v.valuation_of_algebraMap (K := K)]
    exact_mod_cast h2
  have hanotmem : a ∉ v.asIdeal := by
    rw [← v.intValuation_eq_one_iff, ← v.valuation_of_algebraMap (K := K)]
    exact ha
  have h2u : IsUnit (2 : 𝒪[v.adicCompletion K]) :=
    (v.isUnit_natCast_integer_adicCompletion_iff (K := K) 2).mpr h2notmem
  let a_loc : 𝒪[v.adicCompletion K] :=
    ⟨algebraMap (𝓞 K) (v.adicCompletion K) a, v.algebraMap_mem_integer_adicCompletion a⟩
  have ha_loc_unit : IsUnit a_loc := by
    have hequiv := ValuativeRel.isEquiv (ValuativeRel.valuation (v.adicCompletion K))
      (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)
    rw [(Valuation.integer.integers _).isUnit_iff_valuation_eq_one, hequiv.eq_one_iff_eq_one]
    change Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) a) = 1
    rw [IsScalarTower.algebraMap_apply (𝓞 K) K (v.adicCompletion K),
      algebraMap_adicCompletion, Function.comp_apply, Algebra.algebraMap_self_apply,
      valuedAdicCompletion_eq_valuation']
    exact ha
  have hua : Units.map (Subring.subtype 𝒪[v.adicCompletion K] :
      𝒪[v.adicCompletion K] →* v.adicCompletion K) ha_loc_unit.unit =
      v.unitAtFinitePlace (Units.mk0 (a : K) ha0) := by
    ext
    simp [a_loc, IsScalarTower.algebraMap_apply (𝓞 K) K (v.adicCompletion K)]
  rw [← hua, hilbertSymbol_unit_eq_ite_of_odd h2u ha_loc_unit.unit hb]
  have hP : (Ideal.absNorm v.asIdeal).Coprime 2 :=
    coprime_absNorm_two_of_valuation_two_eq_one h2
  have hmk0 : Ideal.Quotient.mk v.asIdeal a ≠ 0 :=
    mt Ideal.Quotient.eq_zero_iff_mem.mp hanotmem
  rw [Ideal.powerResidueSymbol_two_eq_ite hP hmk0]
  have hsq_iff :
      IsSquare (Units.map (residue 𝒪[v.adicCompletion K] :
        𝒪[v.adicCompletion K] →* 𝓀[v.adicCompletion K]) ha_loc_unit.unit) ↔
      IsSquare (Ideal.Quotient.mk v.asIdeal a) := by
    rw [← Units.isSquare_coe_iff]
    simp only [Units.coe_map, MonoidHom.coe_ofClass, IsUnit.unit_spec]
    have heq : residue 𝒪[v.adicCompletion K] a_loc =
        v.residueFieldEquivAdicCompletion (K := K) (Ideal.Quotient.mk v.asIdeal a) :=
      (v.residueFieldEquivAdicCompletion_apply_mk (K := K) a).symm
    rw [heq]
    let e := v.residueFieldEquivAdicCompletion (K := K)
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨e.symm r, e.injective (by simp [e, hr])⟩,
      fun ⟨r, hr⟩ ↦ ⟨e r, by simp [e, ← map_mul, hr]⟩⟩
  by_cases hsq : IsSquare (Ideal.Quotient.mk v.asIdeal a)
  · simp [hsq_iff.mpr hsq, hsq]
  · simp [mt hsq_iff.mp hsq, hsq]

/-- Convenient integral version of `hilbertSymbol_unitAtFinitePlace_eq_powerResidueSymbol` for
`b : 𝓞 K` with odd multiplicity at `v.asIdeal`. -/
theorem hilbertSymbol_unitAtFinitePlace_eq_powerResidueSymbol_of_odd_multiplicity
    {v : HeightOneSpectrum (𝓞 K)} (h2 : v.valuation K 2 = 1) {a b : 𝓞 K}
    (ha0 : (a : K) ≠ 0) (ha : v.valuation K (a : K) = 1)
    (hb0 : (b : K) ≠ 0) (hb : Odd (multiplicity v.asIdeal (Ideal.span {b}))) :
    (((hilbertSymbol (v.unitAtFinitePlace (Units.mk0 (a : K) ha0))
        (v.unitAtFinitePlace (Units.mk0 (b : K) hb0)) : ℤˣ) : ℤ) : 𝓞 K) =
      Ideal.powerResidueSymbol v.asIdeal 2 (Ideal.Quotient.mk v.asIdeal a) := by
  refine hilbertSymbol_unitAtFinitePlace_eq_powerResidueSymbol h2 ha0 ha ?_
  rw [toAdd_normalizedValuation_unitAtFinitePlace_coe v hb0]
  obtain ⟨k, hk⟩ := hb
  exact ⟨k, by rw [hk]; push_cast; ring⟩

/-- General parity formula at an odd finite place `v`: for `a, b ∈ 𝓞 K` with `v.valuation K a = 1`,
`(a, b)_v = (a / v)_2 ^ (multiplicity v.asIdeal (Ideal.span {b}))`. -/
theorem hilbertSymbol_unitAtFinitePlace_eq_powerResidueSymbol_pow_multiplicity
    {v : HeightOneSpectrum (𝓞 K)} (h2 : v.valuation K 2 = 1) {a b : 𝓞 K}
    (ha0 : (a : K) ≠ 0) (ha : v.valuation K (a : K) = 1) (hb0 : (b : K) ≠ 0) :
    (((hilbertSymbol (v.unitAtFinitePlace (Units.mk0 (a : K) ha0))
        (v.unitAtFinitePlace (Units.mk0 (b : K) hb0)) : ℤˣ) : ℤ) : 𝓞 K) =
      Ideal.powerResidueSymbol v.asIdeal 2 (Ideal.Quotient.mk v.asIdeal a) ^
        multiplicity v.asIdeal (Ideal.span {b}) := by
  have hanotmem : a ∉ v.asIdeal := by
    rw [← v.intValuation_eq_one_iff, ← v.valuation_of_algebraMap (K := K)]
    exact ha
  have hmk0 : Ideal.Quotient.mk v.asIdeal a ≠ 0 :=
    mt Ideal.Quotient.eq_zero_iff_mem.mp hanotmem
  have hsq : Ideal.powerResidueSymbol v.asIdeal 2 (Ideal.Quotient.mk v.asIdeal a) ^ 2 = 1 :=
    Ideal.powerResidueSymbol_pow_eq_one hmk0
  rcases Nat.even_or_odd (multiplicity v.asIdeal (Ideal.span {b})) with hev | hodd
  · obtain ⟨m, hm⟩ := hev
    rw [hilbertSymbol_unitAtFinitePlace_eq_one_of_even_valuation h2 (by simpa using ha)
      (by rw [toAdd_normalizedValuation_unitAtFinitePlace_coe v hb0, hm]
          exact ⟨m, by push_cast; ring⟩)]
    rw [hm, ← two_mul, pow_mul, hsq, one_pow]
    simp
  · rw [hilbertSymbol_unitAtFinitePlace_eq_powerResidueSymbol_of_odd_multiplicity
      h2 ha0 ha hb0 hodd]
    obtain ⟨m, hm⟩ := hodd
    rw [hm, pow_succ, pow_mul, hsq, one_pow, one_mul]

/-- The quadratic power-residue symbol at a nonzero ideal `𝔞` factors as the product over distinct
prime factors `P` of `𝔞` of `(a / P)_2 ^ multiplicity P 𝔞`. -/
private lemma powerResidueSymbolIdeal_eq_prod_primeFactors {𝔞 : Ideal (𝓞 K)} (h𝔞 : 𝔞 ≠ ⊥)
    {a : 𝓞 K} :
    Ideal.powerResidueSymbolIdeal 𝔞 2 (Ideal.Quotient.mk 𝔞 a) =
      ∏ v ∈ (UniqueFactorizationMonoid.normalizedFactors 𝔞).toFinset.attach,
        let P := v.val
        have : P.IsMaximal :=
          Ideal.isMaximal_of_mem_normalizedFactors (Multiset.mem_toFinset.mp v.property)
        Ideal.powerResidueSymbol P 2 (Ideal.Quotient.mk P a) ^ multiplicity P 𝔞 := by
  induction 𝔞 using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl h𝔞
  | h₂ 𝔞 hunit =>
    obtain rfl := Ideal.isUnit_iff.mp hunit
    rw [Ideal.powerResidueSymbolIdeal_top]
    simp
  | h₃ 𝔞 P h𝔞0 hPprime ih =>
    have hP0 : P ≠ ⊥ := hPprime.ne_zero
    have hPmax : P.IsMaximal := (Ideal.isPrime_of_prime hPprime).isMaximal hP0
    rw [Ideal.powerResidueSymbolIdeal_mul_right hP0 h𝔞0, ih h𝔞0,
      Ideal.powerResidueSymbolIdeal_of_isMaximal]
    classical
    have hnf : UniqueFactorizationMonoid.normalizedFactors (P * 𝔞) =
        P ::ₘ UniqueFactorizationMonoid.normalizedFactors 𝔞 := by
      rw [UniqueFactorizationMonoid.normalizedFactors_mul hP0 h𝔞0,
        UniqueFactorizationMonoid.normalizedFactors_irreducible hPprime.irreducible,
        normalize_eq, Multiset.singleton_add]
    have hmult (Q : Ideal (𝓞 K)) (hQ : Prime Q) :
        multiplicity Q (P * 𝔞) = (if Q = P then 1 else 0) + multiplicity Q 𝔞 := by
      rw [UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hQ.irreducible,
        UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hQ.irreducible,
        hnf, Multiset.count_cons, normalize_eq]
      split_ifs with hQP <;> omega
    have h_rewrite (I : Ideal (𝓞 K)) :
        (∏ v ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset.attach,
          let Q := v.val
          have : Q.IsMaximal :=
            Ideal.isMaximal_of_mem_normalizedFactors (Multiset.mem_toFinset.mp v.property)
          Ideal.powerResidueSymbol Q 2 (Ideal.Quotient.mk Q a) ^ multiplicity Q I) =
        ∏ Q ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset,
          if hQ : Q.IsMaximal then
            Ideal.powerResidueSymbol Q 2 (Ideal.Quotient.mk Q a) ^ multiplicity Q I
          else 1 := by
      rw [← Finset.prod_attach (UniqueFactorizationMonoid.normalizedFactors I).toFinset
        (fun Q ↦ if hQ : Q.IsMaximal then
          Ideal.powerResidueSymbol Q 2 (Ideal.Quotient.mk Q a) ^ multiplicity Q I else 1)]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      have hQ : v.val.IsMaximal :=
        Ideal.isMaximal_of_mem_normalizedFactors (Multiset.mem_toFinset.mp v.property)
      simp [hQ]
    rw [h_rewrite (P * 𝔞), h_rewrite 𝔞, hnf, Multiset.toFinset_cons]
    by_cases hPmem : P ∈ (UniqueFactorizationMonoid.normalizedFactors 𝔞).toFinset
    · rw [Finset.insert_eq_of_mem hPmem, ← Finset.mul_prod_erase _ _ hPmem,
        ← Finset.mul_prod_erase _ _ hPmem]
      rw [dite_eq_left hPmax, dite_eq_left hPmax]
      have hPm := hmult P hPprime
      simp only [↓reduceIte] at hPm
      rw [hPm, pow_add, pow_one, mul_assoc]
      congr 2
      refine Finset.prod_congr rfl fun Q hQ ↦ ?_
      have hQne : Q ≠ P := (Finset.mem_erase.mp hQ).1
      have hQnf : Q ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞 :=
        Multiset.mem_toFinset.mp (Finset.mem_erase.mp hQ).2
      have hQprime : Prime Q := UniqueFactorizationMonoid.prime_of_normalized_factor Q hQnf
      have hQm := hmult Q hQprime
      simp only [hQne, ↓reduceIte, zero_add] at hQm
      split_ifs <;> simp [hQm]
    · rw [Finset.prod_insert hPmem, dite_eq_left hPmax]
      have hPm := hmult P hPprime
      have hPmult0 : multiplicity P 𝔞 = 0 := by
        rw [UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hPprime.irreducible,
          normalize_eq]
        exact Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hPmem)
      simp only [↓reduceIte, hPmult0, add_zero] at hPm
      rw [hPm, pow_one]
      apply congrArg (Ideal.powerResidueSymbol P 2 (Ideal.Quotient.mk P a) * ·)
      refine Finset.prod_congr rfl fun Q hQ ↦ ?_
      have hQne : Q ≠ P := fun h ↦ hPmem (h ▸ hQ)
      have hQnf : Q ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞 :=
        Multiset.mem_toFinset.mp hQ
      have hQprime : Prime Q := UniqueFactorizationMonoid.prime_of_normalized_factor Q hQnf
      have hQm := hmult Q hQprime
      simp only [hQne, ↓reduceIte, zero_add] at hQm
      split_ifs <;> simp [hQm]

/-- Given an ideal `I` coprime to `(2)`, every prime factor `P` of `I` defines an odd finite place
`v : {v : HeightOneSpectrum (𝓞 K) // v.valuation K 2 = 1}` with `v.1.asIdeal = P`. -/
private lemma exists_odd_place_of_mem_normalizedFactors {I : Ideal (𝓞 K)}
    (h2I : IsCoprime (Ideal.span {(2 : 𝓞 K)}) I) {P : Ideal (𝓞 K)}
    (hP : P ∈ UniqueFactorizationMonoid.normalizedFactors I) :
    ∃ v : {v : HeightOneSpectrum (𝓞 K) // v.valuation K 2 = 1}, v.val.asIdeal = P := by
  have hPprime : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
  let v : HeightOneSpectrum (𝓞 K) := ⟨P, Ideal.isPrime_of_prime hPprime, hPprime.ne_zero⟩
  have hv2 : v.valuation K 2 = 1 := by
    rw [← map_ofNat (algebraMap (𝓞 K) K) 2, v.valuation_of_algebraMap,
      v.intValuation_eq_one_iff]
    intro h2P
    have htop : (⊤ : Ideal (𝓞 K)) ≤ P := by
      rw [← Ideal.isCoprime_iff_sup_eq.mp h2I]
      exact sup_le ((Ideal.span_singleton_le_iff_mem P).mpr h2P)
        (Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP))
    exact v.isPrime.ne_top (top_le_iff.mp htop)
  exact ⟨⟨v, hv2⟩, rfl⟩

/-- The `Finset` of odd finite places dividing an ideal `I` coprime to `(2)`. -/
private noncomputable def oddPlacesOfIdeal {I : Ideal (𝓞 K)}
    (h2I : IsCoprime (Ideal.span {(2 : 𝓞 K)}) I) :
    Finset {v : HeightOneSpectrum (𝓞 K) // v.valuation K 2 = 1} := by
  classical
  exact (UniqueFactorizationMonoid.normalizedFactors I).toFinset.attach.image fun P ↦
    (exists_odd_place_of_mem_normalizedFactors h2I (Multiset.mem_toFinset.mp P.property)).choose

/-- Membership in `oddPlacesOfIdeal` is membership of `v.asIdeal` in `normalizedFactors I`. -/
private lemma mem_oddPlacesOfIdeal_iff {I : Ideal (𝓞 K)}
    (h2I : IsCoprime (Ideal.span {(2 : 𝓞 K)}) I)
    {v : {v : HeightOneSpectrum (𝓞 K) // v.valuation K 2 = 1}} :
    v ∈ oddPlacesOfIdeal h2I ↔ v.val.asIdeal ∈ UniqueFactorizationMonoid.normalizedFactors I := by
  classical
  simp only [oddPlacesOfIdeal, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨P, hP, rfl⟩
    rw [(exists_odd_place_of_mem_normalizedFactors h2I (Multiset.mem_toFinset.mp hP)).choose_spec]
    exact Multiset.mem_toFinset.mp hP
  · intro hv
    refine ⟨v.val.asIdeal, Multiset.mem_toFinset.mpr hv, Subtype.ext (HeightOneSpectrum.ext ?_)⟩
    exact (exists_odd_place_of_mem_normalizedFactors h2I hv).choose_spec

/-- Product of `(x, y)_v` over `oddPlacesOfIdeal h2I` when `y` has valuation `1` on `I`'s factors
(or `x` has valuation `1`): for `a` coprime to `I` and `b ≠ 0`, `∏_{v ∈ S_I} (a, b)_v` rewrites to
the prime-factor product of `(a / P)_2 ^ multiplicity P (b)`. -/
private lemma prod_oddPlacesOfIdeal_hilbertSymbol {I : Ideal (𝓞 K)}
    (h2I : IsCoprime (Ideal.span {(2 : 𝓞 K)}) I) {a b : 𝓞 K}
    (ha0 : (a : K) ≠ 0) (hb0 : (b : K) ≠ 0) (haI : IsCoprime (Ideal.span {a}) I) :
    (∏ v ∈ oddPlacesOfIdeal h2I,
        (((hilbertSymbol (v.val.unitAtFinitePlace (Units.mk0 (a : K) ha0))
          (v.val.unitAtFinitePlace (Units.mk0 (b : K) hb0)) : ℤˣ) : ℤ) : 𝓞 K)) =
      ∏ P ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset.attach,
        let Q := P.val
        have : Q.IsMaximal :=
          Ideal.isMaximal_of_mem_normalizedFactors (Multiset.mem_toFinset.mp P.property)
        Ideal.powerResidueSymbol Q 2 (Ideal.Quotient.mk Q a) ^
          multiplicity Q (Ideal.span {b}) := by
  classical
  dsimp only [oddPlacesOfIdeal]
  rw [Finset.prod_image]
  · refine Finset.prod_congr rfl fun P _ ↦ ?_
    set v :=
      (exists_odd_place_of_mem_normalizedFactors h2I (Multiset.mem_toFinset.mp P.property)).choose
    have hvas : v.val.asIdeal = P.val :=
      (exists_odd_place_of_mem_normalizedFactors h2I
        (Multiset.mem_toFinset.mp P.property)).choose_spec
    have hav : v.val.valuation K (a : K) = 1 := by
      rw [show (a : K) = algebraMap (𝓞 K) K a from rfl, v.val.valuation_of_algebraMap,
        v.val.intValuation_eq_one_iff]
      intro haP
      have htop : (⊤ : Ideal (𝓞 K)) ≤ v.val.asIdeal := by
        rw [← Ideal.isCoprime_iff_sup_eq.mp haI]
        exact sup_le ((Ideal.span_singleton_le_iff_mem v.val.asIdeal).mpr haP)
          (hvas ▸ Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors
            (Multiset.mem_toFinset.mp P.property)))
      exact v.val.isPrime.ne_top (top_le_iff.mp htop)
    rw [hilbertSymbol_unitAtFinitePlace_eq_powerResidueSymbol_pow_multiplicity v.property ha0 hav
      hb0]
    have : P.val.IsMaximal :=
      Ideal.isMaximal_of_mem_normalizedFactors (Multiset.mem_toFinset.mp P.property)
    exact powerResidueSymbol_pow_multiplicity_congr hvas a (Ideal.span {b})
  · intro P _ Q _ hPQ
    dsimp only at hPQ
    apply Subtype.ext
    have h1 := (exists_odd_place_of_mem_normalizedFactors h2I
      (Multiset.mem_toFinset.mp P.property)).choose_spec
    have h2 := (exists_odd_place_of_mem_normalizedFactors h2I
      (Multiset.mem_toFinset.mp Q.property)).choose_spec
    rw [hPQ] at h1
    exact h1.symm.trans h2

/-- **Odd-place Hilbert product for an odd-power principal ideal.** Suppose `Ideal.span {b} = 𝔞 ^ h`
with `h` odd, `𝔞` coprime to `(2)` and `(a)`, and `a` has even multiplicity at every odd finite
place (for instance `a ∈ (𝓞 K)ˣ` or `(a)` is supported only above `2`). Then the product of the
localized Hilbert symbols `(a, b)_v` over all odd finite places `v` equals `(a / 𝔞)_2` in `𝓞 K`. -/
theorem finprod_odd_hilbertSymbol_eq_powerResidueSymbolIdeal
    {a b : 𝓞 K} (ha0 : (a : K) ≠ 0) (hb0 : (b : K) ≠ 0)
    {𝔞 : Ideal (𝓞 K)} {h : ℕ} (hh : Odd h) (hspan : Ideal.span {b} = 𝔞 ^ h)
    (h2𝔞 : IsCoprime (Ideal.span {(2 : 𝓞 K)}) 𝔞)
    (ha𝔞 : IsCoprime (Ideal.span {a}) 𝔞)
    (ha_even : ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K 2 = 1 →
      Even (multiplicity v.asIdeal (Ideal.span {a}))) :
    (((∏ᶠ v : {v : HeightOneSpectrum (𝓞 K) // v.valuation K 2 = 1},
        hilbertSymbol (v.val.unitAtFinitePlace (Units.mk0 (a : K) ha0))
          (v.val.unitAtFinitePlace (Units.mk0 (b : K) hb0)) : ℤˣ) : ℤ) : 𝓞 K) =
      Ideal.powerResidueSymbolIdeal 𝔞 2 (Ideal.Quotient.mk 𝔞 a) := by
  have hbO : b ≠ 0 := fun hb ↦ hb0 (by simp [hb])
  have h𝔞0 : 𝔞 ≠ ⊥ := by
    intro hbot
    rw [hbot, ← Ideal.zero_eq_bot, zero_pow hh.pos.ne', Ideal.zero_eq_bot,
      Ideal.span_singleton_eq_bot] at hspan
    exact hbO hspan
  have hsupp : ∀ v : {v : HeightOneSpectrum (𝓞 K) // v.valuation K 2 = 1},
      hilbertSymbol (v.val.unitAtFinitePlace (Units.mk0 (a : K) ha0))
        (v.val.unitAtFinitePlace (Units.mk0 (b : K) hb0)) ≠ 1 → v ∈ oddPlacesOfIdeal h2𝔞 := by
    intro v hvne
    rw [mem_oddPlacesOfIdeal_iff]
    by_contra hvnotfac
    have hnotdvd : ¬ v.val.asIdeal ∣ 𝔞 := by
      intro hdvd
      have hprime : Prime v.val.asIdeal := Ideal.prime_of_isPrime v.val.ne_bot v.val.isPrime
      obtain ⟨q, hq, hass⟩ :=
        UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd h𝔞0 hprime.irreducible hdvd
      exact hvnotfac (associated_iff_eq.mp hass ▸ hq)
    have hbval : v.val.valuation K (b : K) = 1 := by
      rw [show (b : K) = algebraMap (𝓞 K) K b from rfl, v.val.valuation_of_algebraMap,
        v.val.intValuation_eq_one_iff]
      intro hbP
      have hdvd : v.val.asIdeal ∣ 𝔞 ^ h := by
        rw [← hspan]
        exact Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem v.val.asIdeal).mpr hbP)
      exact hnotdvd ((Ideal.prime_of_isPrime v.val.ne_bot v.val.isPrime).dvd_of_dvd_pow hdvd)
    have : Invertible (2 : v.val.adicCompletion K) := invertibleOfNonzero two_ne_zero
    rw [hilbertSymbol_comm] at hvne
    obtain ⟨m, hm⟩ := ha_even v.val v.property
    exact hvne (hilbertSymbol_unitAtFinitePlace_eq_one_of_even_valuation v.property (by simpa using
      hbval)
      (by rw [toAdd_normalizedValuation_unitAtFinitePlace_coe v.val ha0, hm]
          exact ⟨m, by push_cast; ring⟩))
  rw [coe_finprod_units_eq_finset_prod hsupp,
    prod_oddPlacesOfIdeal_hilbertSymbol h2𝔞 ha0 hb0 ha𝔞,
    powerResidueSymbolIdeal_eq_prod_primeFactors h𝔞0]
  refine Finset.prod_congr rfl fun P _ ↦ ?_
  have hPmem : P.val ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞 :=
    Multiset.mem_toFinset.mp P.property
  have hPprime : Prime P.val := UniqueFactorizationMonoid.prime_of_normalized_factor P.val hPmem
  have hPmax : P.val.IsMaximal := Ideal.isMaximal_of_mem_normalizedFactors hPmem
  have hmult : multiplicity P.val (Ideal.span {b}) = h * multiplicity P.val 𝔞 := by
    rw [hspan,
      UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hPprime.irreducible,
      UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hPprime.irreducible,
      UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul]
  have hsq : Ideal.powerResidueSymbol P.val 2 (Ideal.Quotient.mk P.val a) ^ 2 = 1 := by
    refine Ideal.powerResidueSymbol_pow_eq_one fun h0 ↦ ?_
    have haP : a ∈ P.val := Ideal.Quotient.eq_zero_iff_mem.mp h0
    have htop : (⊤ : Ideal (𝓞 K)) ≤ P.val := by
      rw [← Ideal.isCoprime_iff_sup_eq.mp ha𝔞]
      exact sup_le ((Ideal.span_singleton_le_iff_mem P.val).mpr haP)
        (Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hPmem))
    exact hPmax.ne_top (top_le_iff.mp htop)
  obtain ⟨m, hm⟩ := hh
  dsimp only
  rw [hmult, mul_comm, pow_mul, hm, pow_succ, ← pow_mul, mul_left_comm, pow_mul, hsq,
    one_pow, one_mul]

/-- **Odd-place Hilbert product for coprime odd integers.** For nonzero `a, b ∈ 𝓞 K` coprime to
each other and to `(2)`, the product of localized Hilbert symbols `(a, b)_v` over all odd finite
places `v` equals `(a / (b))_2 · (b / (a))_2` in `𝓞 K`. -/
theorem finprod_odd_hilbertSymbol_eq_powerResidueSymbolIdeal_mul
    {a b : 𝓞 K} (ha0 : (a : K) ≠ 0) (hb0 : (b : K) ≠ 0)
    (hab : IsCoprime (Ideal.span {a}) (Ideal.span {b}))
    (h2a : IsCoprime (Ideal.span {(2 : 𝓞 K)}) (Ideal.span {a}))
    (h2b : IsCoprime (Ideal.span {(2 : 𝓞 K)}) (Ideal.span {b})) :
    (((∏ᶠ v : {v : HeightOneSpectrum (𝓞 K) // v.valuation K 2 = 1},
        hilbertSymbol (v.val.unitAtFinitePlace (Units.mk0 (a : K) ha0))
          (v.val.unitAtFinitePlace (Units.mk0 (b : K) hb0)) : ℤˣ) : ℤ) : 𝓞 K) =
      Ideal.powerResidueSymbolIdeal (Ideal.span {b}) 2 (Ideal.Quotient.mk (Ideal.span {b}) a) *
        Ideal.powerResidueSymbolIdeal (Ideal.span {a}) 2
          (Ideal.Quotient.mk (Ideal.span {a}) b) := by
  classical
  have haO : a ≠ 0 := fun h ↦ ha0 (by simp [h])
  have hbO : b ≠ 0 := fun h ↦ hb0 (by simp [h])
  have hIa0 : Ideal.span {a} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp haO
  have hIb0 : Ideal.span {b} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hbO
  have hdisj : Disjoint (oddPlacesOfIdeal h2b) (oddPlacesOfIdeal h2a) := by
    rw [Finset.disjoint_left]
    intro v hvb hva
    rw [mem_oddPlacesOfIdeal_iff] at hvb hva
    have htop : (⊤ : Ideal (𝓞 K)) ≤ v.val.asIdeal := by
      rw [← Ideal.isCoprime_iff_sup_eq.mp hab]
      exact sup_le (Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hva))
        (Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hvb))
    exact v.val.isPrime.ne_top (top_le_iff.mp htop)
  have hmem_of_not_val_one {x : 𝓞 K} (hx0 : (x : K) ≠ 0)
      (h2x : IsCoprime (Ideal.span {(2 : 𝓞 K)}) (Ideal.span {x}))
      {v : {v : HeightOneSpectrum (𝓞 K) // v.valuation K 2 = 1}}
      (hxv : v.val.valuation K (x : K) ≠ 1) :
      v ∈ oddPlacesOfIdeal h2x := by
    rw [mem_oddPlacesOfIdeal_iff]
    have hxP : x ∈ v.val.asIdeal := by
      rw [show (x : K) = algebraMap (𝓞 K) K x from rfl, v.val.valuation_of_algebraMap,
        ne_eq, v.val.intValuation_eq_one_iff, not_not] at hxv
      exact hxv
    have hxI0 : Ideal.span {x} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (fun h ↦ hx0 (by simp [h]))
    have hprime : Prime v.val.asIdeal := Ideal.prime_of_isPrime v.val.ne_bot v.val.isPrime
    obtain ⟨q, hq, hass⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hxI0
      hprime.irreducible
      (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem v.val.asIdeal).mpr hxP))
    exact associated_iff_eq.mp hass ▸ hq
  have hsupp : ∀ v : {v : HeightOneSpectrum (𝓞 K) // v.valuation K 2 = 1},
      hilbertSymbol (v.val.unitAtFinitePlace (Units.mk0 (a : K) ha0))
        (v.val.unitAtFinitePlace (Units.mk0 (b : K) hb0)) ≠ 1 →
      v ∈ oddPlacesOfIdeal h2b ∪ oddPlacesOfIdeal h2a := by
    intro v hvne
    by_cases hbv : v.val.valuation K (b : K) = 1
    · by_cases hav : v.val.valuation K (a : K) = 1
      · exact absurd (hilbertSymbol_unitAtFinitePlace_eq_one v.property (by simpa using hav)
          (by simpa using hbv)) hvne
      · exact Finset.mem_union_right _ (hmem_of_not_val_one ha0 h2a hav)
    · exact Finset.mem_union_left _ (hmem_of_not_val_one hb0 h2b hbv)
  rw [coe_finprod_units_eq_finset_prod hsupp, Finset.prod_union hdisj,
    prod_oddPlacesOfIdeal_hilbertSymbol h2b ha0 hb0 hab,
    powerResidueSymbolIdeal_eq_prod_primeFactors hIb0,
    powerResidueSymbolIdeal_eq_prod_primeFactors hIa0]
  congr 1
  have hcomm :
      (∏ v ∈ oddPlacesOfIdeal h2a,
        (((hilbertSymbol (v.val.unitAtFinitePlace (Units.mk0 (a : K) ha0))
          (v.val.unitAtFinitePlace (Units.mk0 (b : K) hb0)) : ℤˣ) : ℤ) : 𝓞 K)) =
      ∏ v ∈ oddPlacesOfIdeal h2a,
        (((hilbertSymbol (v.val.unitAtFinitePlace (Units.mk0 (b : K) hb0))
          (v.val.unitAtFinitePlace (Units.mk0 (a : K) ha0)) : ℤˣ) : ℤ) : 𝓞 K) := by
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    have : Invertible (2 : v.val.adicCompletion K) := invertibleOfNonzero two_ne_zero
    rw [hilbertSymbol_comm]
  rw [hcomm, prod_oddPlacesOfIdeal_hilbertSymbol h2a hb0 ha0 hab.symm]

end NumberFieldOddBridge

/-! ### Global Dyadic-Place Specialization When `2` Is Inert -/

section InertTwoGlobal

open IsDedekindDomain.HeightOneSpectrum

variable {K : Type*} [Field K] [NumberField K]

/-- Helper: when `v.asIdeal = Ideal.span {2}`, the normalized valuation of `2` in `K_v` is `1`. -/
private lemma natCastValuation_two_eq_one_of_asIdeal_eq_span_two
    {v : HeightOneSpectrum (𝓞 K)} (hv : v.asIdeal = Ideal.span {(2 : 𝓞 K)}) :
    natCastValuation (v.adicCompletion K) 2 two_ne_zero = 1 := by
  rw [v.natCastValuation_completion_eq_multiplicity_span (K := K) 2 two_ne_zero]
  have h2 : ((2 : ℕ) : 𝓞 K) = (2 : 𝓞 K) := by norm_num
  rw [h2, ← hv]
  have hprime : Prime v.asIdeal := Ideal.prime_of_isPrime v.ne_bot v.isPrime
  rw [UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hprime.irreducible,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hprime.irreducible, normalize_eq,
    Multiset.count_singleton_self]

/-- When `v` is the inert dyadic prime (`v.asIdeal = Ideal.span {2}`), every other finite place `w`
is odd (`w.valuation K 2 = 1`), and conversely. -/
theorem valuation_two_eq_one_iff_ne_of_asIdeal_eq_span_two
    {v : HeightOneSpectrum (𝓞 K)} (hv : v.asIdeal = Ideal.span {(2 : 𝓞 K)})
    (w : HeightOneSpectrum (𝓞 K)) :
    w.valuation K 2 = 1 ↔ w ≠ v := by
  rw [← map_ofNat (algebraMap (𝓞 K) K) 2, w.valuation_of_algebraMap,
    w.intValuation_eq_one_iff]
  constructor
  · intro hnot heq
    subst heq
    exact hnot (hv ▸ Ideal.mem_span_singleton_self (2 : 𝓞 K))
  · intro hne hmem
    have hle : v.asIdeal ≤ w.asIdeal := hv ▸ (Ideal.span_singleton_le_iff_mem w.asIdeal).mpr hmem
    exact hne (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top hle).symm)

/-- Helper: in `v.adicCompletion K`, membership `x - y ∈ Ideal.span {m}` in `𝓞 K` translates to
`ValuativeRel.valuation (v.adicCompletion K) (x - y) ≤ ValuativeRel.valuation ... m`. -/
private lemma valuation_sub_le_natCast_of_sub_mem_span {v : HeightOneSpectrum (𝓞 K)}
    {a a' : 𝓞 K} {m : ℕ} (hcongr : a - a' ∈ Ideal.span {(m : 𝓞 K)}) :
    ValuativeRel.valuation (v.adicCompletion K)
        (algebraMap K (v.adicCompletion K) (a : K) -
          algebraMap K (v.adicCompletion K) (a' : K)) ≤
      ValuativeRel.valuation (v.adicCompletion K) (m : v.adicCompletion K) := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hcongr
  have hsub : algebraMap K (v.adicCompletion K) (a : K) -
      algebraMap K (v.adicCompletion K) (a' : K) =
      (m : v.adicCompletion K) * algebraMap (𝓞 K) (v.adicCompletion K) c := by
    have h1 := congrArg (algebraMap (𝓞 K) (v.adicCompletion K)) hc
    simp only [map_sub, map_mul, map_natCast] at h1
    simpa only [IsScalarTower.algebraMap_apply (𝓞 K) K (v.adicCompletion K)] using h1
  rw [hsub, map_mul]
  have hc_le : ValuativeRel.valuation (v.adicCompletion K)
      (algebraMap (𝓞 K) (v.adicCompletion K) c) ≤ 1 :=
    (Valuation.mem_integer_iff _ _).mp (v.algebraMap_mem_integer_adicCompletion c)
  simpa only [mul_one] using mul_le_mul' le_rfl hc_le

/-- Helper: an integer outside `v.asIdeal` has local valuation `1` in `v.adicCompletion K`. -/
private lemma valuation_unitAtFinitePlace_eq_one_of_notMem {v : HeightOneSpectrum (𝓞 K)}
    {a : 𝓞 K} (ha0 : (a : K) ≠ 0) (ha : a ∉ v.asIdeal) :
    ValuativeRel.valuation (v.adicCompletion K)
        (v.unitAtFinitePlace (Units.mk0 (a : K) ha0) : v.adicCompletion K) = 1 := by
  have hequiv := ValuativeRel.isEquiv (ValuativeRel.valuation (v.adicCompletion K))
    (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)
  rw [hequiv.eq_one_iff_eq_one, valued_unitAtFinitePlace]
  simpa [show (a : K) = algebraMap (𝓞 K) K a from rfl, v.valuation_of_algebraMap,
    v.intValuation_eq_one_iff] using ha

/-- **Modulo-`4` invariance at an inert dyadic place.** When `2` is inert in `K / ℚ`
(`v.asIdeal = Ideal.span {2}`), if `a, a', b ∈ 𝓞 K` are coprime to `2` and `a - a' ∈ (4)`, then
`(a, b)_v = (a', b)_v`. -/
theorem hilbertSymbol_unitAtFinitePlace_two_inert_eq_of_congr_four
    {v : HeightOneSpectrum (𝓞 K)} (hv : v.asIdeal = Ideal.span {(2 : 𝓞 K)})
    {a a' b : 𝓞 K} (ha0 : (a : K) ≠ 0) (ha'0 : (a' : K) ≠ 0) (hb0 : (b : K) ≠ 0)
    (ha : a ∉ Ideal.span {(2 : 𝓞 K)}) (ha' : a' ∉ Ideal.span {(2 : 𝓞 K)})
    (hb : b ∉ Ideal.span {(2 : 𝓞 K)}) (hcongr : a - a' ∈ Ideal.span {(4 : 𝓞 K)}) :
    hilbertSymbol (v.unitAtFinitePlace (Units.mk0 (a : K) ha0))
        (v.unitAtFinitePlace (Units.mk0 (b : K) hb0)) =
      hilbertSymbol (v.unitAtFinitePlace (Units.mk0 (a' : K) ha'0))
        (v.unitAtFinitePlace (Units.mk0 (b : K) hb0)) := by
  refine hilbertSymbol_eq_of_valuation_sub_le_four (L := v.adicCompletion K) two_ne_zero
    (valuation_unitAtFinitePlace_eq_one_of_notMem ha0 (hv ▸ ha))
    (valuation_unitAtFinitePlace_eq_one_of_notMem ha'0 (hv ▸ ha'))
    (valuation_unitAtFinitePlace_eq_one_of_notMem hb0 (hv ▸ hb)) ?_
  simpa using valuation_sub_le_natCast_of_sub_mem_span (v := v) (m := 4) (by simpa using hcongr)

/-- **Modulo-`8` invariance at an inert dyadic place.** When `2` is inert in `K / ℚ`
(`v.asIdeal = Ideal.span {2}`), if `a, a' ∈ 𝓞 K` with `a'` coprime to `2` and `a - a' ∈ (8)`, then
`(a, b)_v = (a', b)_v` for every `b ∈ Kˣ`. -/
theorem hilbertSymbol_unitAtFinitePlace_two_inert_eq_of_congr_eight
    {v : HeightOneSpectrum (𝓞 K)} (hv : v.asIdeal = Ideal.span {(2 : 𝓞 K)})
    {a a' : 𝓞 K} (ha0 : (a : K) ≠ 0) (ha'0 : (a' : K) ≠ 0)
    (ha' : a' ∉ Ideal.span {(2 : 𝓞 K)}) (hcongr : a - a' ∈ Ideal.span {(8 : 𝓞 K)}) (b : Kˣ) :
    hilbertSymbol (v.unitAtFinitePlace (Units.mk0 (a : K) ha0)) (v.unitAtFinitePlace b) =
      hilbertSymbol (v.unitAtFinitePlace (Units.mk0 (a' : K) ha'0)) (v.unitAtFinitePlace b) := by
  have he : natCastValuation (v.adicCompletion K) 2 two_ne_zero = 1 :=
    natCastValuation_two_eq_one_of_asIdeal_eq_span_two hv
  refine hilbertSymbol_eq_of_valuation_sub_le_eight (L := v.adicCompletion K) two_ne_zero he
    (valuation_unitAtFinitePlace_eq_one_of_notMem ha'0 (hv ▸ ha')) ?_ (v.unitAtFinitePlace b)
  simpa using valuation_sub_le_natCast_of_sub_mem_span (v := v) (m := 8) (by simpa using hcongr)

/-- **Galois invariance at an inert dyadic place.** When `2` is inert in `K / ℚ`
(`v.asIdeal = Ideal.span {2}`), every `ℚ`-automorphism `σ : K ≃ₐ[ℚ] K` fixes `v` and therefore
preserves the localized Hilbert symbol: `(σ a, σ b)_v = (a, b)_v`. -/
theorem hilbertSymbol_unitAtFinitePlace_two_inert_galois
    {v : HeightOneSpectrum (𝓞 K)} (hv : v.asIdeal = Ideal.span {(2 : 𝓞 K)})
    (σ : K ≃ₐ[ℚ] K) (a b : Kˣ) :
    hilbertSymbol (v.unitAtFinitePlace (Units.map (σ : K →* K) a))
        (v.unitAtFinitePlace (Units.map (σ : K →* K) b)) =
      hilbertSymbol (v.unitAtFinitePlace a) (v.unitAtFinitePlace b) := by
  have hfix : v.asIdeal = Ideal.map (RingOfIntegers.mapRingEquiv σ.toRingEquiv) v.asIdeal := by
    rw [hv, Ideal.map_span, Set.image_singleton, map_ofNat]
  exact hilbertSymbol_unitAtFinitePlace_of_ringEquiv σ.toRingEquiv hfix a b

/-- **Sign of `(-1, -1)` at an inert dyadic place of an odd-degree number field.** If `2` is inert
in `K / ℚ` (`v.asIdeal = Ideal.span {2}`) and `[K : ℚ]` is odd, then `(-1, -1)_v = -1`. -/
theorem hilbertSymbol_unitAtFinitePlace_two_inert_neg_one_neg_one
    {v : HeightOneSpectrum (𝓞 K)} (hv : v.asIdeal = Ideal.span {(2 : 𝓞 K)})
    (hodd : Odd (Module.finrank ℚ K)) :
    hilbertSymbol (v.unitAtFinitePlace (-1 : Kˣ)) (v.unitAtFinitePlace (-1 : Kˣ)) = -1 := by
  have he : natCastValuation (v.adicCompletion K) 2 two_ne_zero = 1 :=
    natCastValuation_two_eq_one_of_asIdeal_eq_span_two hv
  have hcard : Nat.card 𝓀[v.adicCompletion K] = 2 ^ Module.finrank ℚ K := by
    rw [v.natCard_residueField_adicCompletion_eq_absNorm (K := K), hv]
    have h2 : (2 : 𝓞 K) = ((2 : ℕ) : 𝓞 K) := by norm_num
    rw [h2, Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank]
  have hneg : v.unitAtFinitePlace (-1 : Kˣ) = (-1 : (v.adicCompletion K)ˣ) := by
    ext
    simp
  rw [hneg]
  exact hilbertSymbol_neg_one_neg_one_eq_neg_one_of_unramified_odd_degree
    (L := v.adicCompletion K) two_ne_zero he hodd hcard

end InertTwoGlobal

/-! ### Concrete Witnesses over `ℚ_[2]` and `ℚ` -/

section ConcreteWitnesses

/-- Concrete witness over `ℚ_[2]`: `(5, -1)_2 = 1`. -/
@[simp]
theorem hilbertSymbol_five_neg_one_padicTwo :
    hilbertSymbol (Units.mk0 (5 : ℚ_[2]) (by norm_num)) (-1 : ℚ_[2]ˣ) = 1 := by
  have he : 0 < natCastValuation ℚ_[2] 2 two_ne_zero := by
    rw [Padic.natCastValuation_self 2]
    norm_num
  have h5v : ValuativeRel.valuation ℚ_[2] (5 : ℚ_[2]) = 1 := by
    convert valuation_one_add_four_mul (K := ℚ_[2]) two_ne_zero he 1 using 1
    norm_num
  exact hilbertSymbol_five_unit_eq_one two_ne_zero (by norm_num) h5v (by simp)

/-- Concrete witness over `ℚ_[2]`: `(1, 2)_2 = 1`. -/
theorem hilbertSymbol_one_two_padicTwo_eq_one :
    hilbertSymbol (1 : ℚ_[2]ˣ) (Units.mk0 (2 : ℚ_[2]) two_ne_zero) = 1 :=
  hilbertSymbol_one_left _

/-- Concrete witness over `ℚ_[2]`: `(5, 2)_2 = -1`. -/
@[simp]
theorem hilbertSymbol_five_two_padicTwo_eq_neg_one :
    hilbertSymbol (Units.mk0 (5 : ℚ_[2]) (by norm_num))
      (Units.mk0 (2 : ℚ_[2]) two_ne_zero) = -1 := by
  rw [hilbertSymbol_comm]
  exact hilbertSymbol_two_five_padicTwo

/-- Sharpness witness over `ℚ_[2]`: `5 ≡ 1 (mod 4)`, yet `(1, 2)_2 = 1 ≠ -1 = (5, 2)_2`. Thus
neither the local-unit hypothesis on `b` in `hilbertSymbol_eq_of_valuation_sub_le_four` nor the
modulo-`8` depth in `hilbertSymbol_eq_of_valuation_sub_le_eight` can be weakened. -/
theorem hilbertSymbol_one_two_ne_five_two_padicTwo :
    hilbertSymbol (1 : ℚ_[2]ˣ) (Units.mk0 (2 : ℚ_[2]) two_ne_zero) ≠
      hilbertSymbol (Units.mk0 (5 : ℚ_[2]) (by norm_num))
        (Units.mk0 (2 : ℚ_[2]) two_ne_zero) := by
  rw [hilbertSymbol_one_two_padicTwo_eq_one, hilbertSymbol_five_two_padicTwo_eq_neg_one]
  decide

/-- Active witness of `hilbertSymbol_unitAtFinitePlace_two_inert_neg_one_neg_one` over `ℚ`: at the
unique dyadic prime `v₂` of `𝓞 ℚ`, `(-1, -1)_{v₂} = -1`. -/
theorem hilbertSymbol_rat_two_inert_neg_one_neg_one :
    hilbertSymbol
        (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨2, Nat.prime_two⟩).unitAtFinitePlace
          (-1 : ℚˣ))
        (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨2, Nat.prime_two⟩).unitAtFinitePlace
          (-1 : ℚˣ)) = -1 := by
  let v₂ := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨2, Nat.prime_two⟩
  have hgen : Rat.HeightOneSpectrum.natGenerator v₂ = 2 :=
    congrArg Subtype.val ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply _)
  have hv : v₂.asIdeal = Ideal.span {(2 : 𝓞 ℚ)} := by
    let e : 𝓞 ℚ →+* ℤ := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
    have hmap : v₂.asIdeal.map e = (Ideal.span {(2 : 𝓞 ℚ)}).map e := by
      rw [← Rat.HeightOneSpectrum.span_natGenerator v₂, hgen, Ideal.map_span, Set.image_singleton,
        map_ofNat]
      norm_cast
    have hcomap := congrArg (Ideal.comap e) hmap
    simpa only [Ideal.comap_map_of_bijective e (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).bijective]
      using hcomap
  exact hilbertSymbol_unitAtFinitePlace_two_inert_neg_one_neg_one hv
    (by simp [Module.finrank_self])

end ConcreteWitnesses

end TauCeti
