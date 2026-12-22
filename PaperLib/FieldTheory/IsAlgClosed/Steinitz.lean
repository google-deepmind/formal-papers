module

public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Mathlib.FieldTheory.RatFunc.Basic
public import TauCeti.FieldTheory.IsAlgClosed.Embedding

import Mathlib.RingTheory.Algebraic.Cardinality
import TauCeti.FieldTheory.IsAlgClosed.Automorphism
import TauCeti.FieldTheory.RatFunc.Frobenius
import TauCeti.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Transcendence Degree, Steinitz Classification, and Automorphism Orbits

This module develops the cardinal invariants, bidirectional Steinitz isomorphism classification,
countable non-categoricity witnesses, and automorphism-orbit / fixed-field structure of
algebraically closed fields, building directly on `Mathlib.FieldTheory.IsAlgClosed.Classification`
and `TauCeti.FieldTheory.IsAlgClosed.Automorphism`:

1. **Absolute transcendence degree and exact cardinality formulas**:
   - `Field.absTrdeg K` measures the transcendence degree of a field `K` over its canonical prime
     subring `ZMod (ringChar K)` (`ℤ` in characteristic `0`, `ZMod p` in prime characteristic `p`),
     invariant under algebraic closure (`Field.absTrdeg_algebraicClosure`) and ring equivalences
     (`RingEquiv.lift_absTrdeg_eq`, `RingEquiv.absTrdeg_eq`), and incremented by `1` under
     `RatFunc` (`Field.absTrdeg_ratFunc`).
   - Upgrading Mathlib's upper bound `IsAlgClosed.cardinal_le_max_transcendence_basis` to an exact
     identity, every algebraically closed faithful `R`-algebra `K` satisfies
     `Cardinal.lift #K = max (max (Cardinal.lift #R) (Cardinal.lift (Algebra.trdeg R K))) ℵ₀`
     (`IsAlgClosed.lift_cardinalMk_eq_max`, `IsAlgClosed.cardinalMk_eq_max`). Over the prime
     subring this specializes to `#K = max (Field.absTrdeg K) ℵ₀`
     (`IsAlgClosed.cardinalMk_eq_max_absTrdeg`), yielding the countability criteria
     `#K = ℵ₀ ↔ Field.absTrdeg K ≤ ℵ₀` (`IsAlgClosed.cardinalMk_eq_aleph0_iff`) and
     `Countable K ↔ Field.absTrdeg K ≤ ℵ₀` (`IsAlgClosed.countable_iff_absTrdeg_le_aleph0`), as
     well as `#K = Field.absTrdeg K` whenever `ℵ₀ < #K`
     (`IsAlgClosed.cardinalMk_eq_absTrdeg_of_aleph0_lt`).
2. **Bidirectional Steinitz classification and countable non-categoricity**:
   - Relative Steinitz theorem over a base field `k`: packaging
     `IsAlgClosed.equivOfTranscendenceBasis` as a `k`-algebra isomorphism
     `IsAlgClosed.algEquivOfTranscendenceBasis` sending basis elements `v i ↦ w (e i)`, two
     algebraically closed extensions `Ω` and `Ω'` of `k` are `k`-algebra isomorphic if and only if
     their lifted transcendence degrees over `k` coincide
     (`IsAlgClosed.nonempty_algEquiv_iff_lift_trdeg_eq`,
     `IsAlgClosed.nonempty_algEquiv_iff_trdeg_eq`).
   - Absolute Steinitz theorem: two algebraically closed fields `K` and `L` (of arbitrary,
     possibly countable cardinalities) are ring-isomorphic if and only if `ringChar K = ringChar L`
     and their lifted absolute transcendence degrees coincide
     (`IsAlgClosed.nonempty_ringEquiv_iff_lift_absTrdeg_eq`, `IsAlgClosed.nonempty_ringEquiv_iff`).
   - Bidirectional uncountable categoricity: when `ℵ₀ < #K` (or `ℵ₀ < #L`), `Nonempty (K ≃+* L)`
     holds if and only if `ringChar K = ringChar L` and `Cardinal.lift #K = Cardinal.lift #L`
     (`IsAlgClosed.nonempty_ringEquiv_iff_lift_cardinalMk_eq_of_aleph0_lt`,
     `IsAlgClosed.nonempty_ringEquiv_iff_cardinalMk_eq_of_aleph0_lt`).
   - Failure of countable categoricity in every characteristic: `AlgebraicClosure ℚ` vs
     `AlgebraicClosure (RatFunc ℚ)` in characteristic `0`, and `AlgebraicClosure (ZMod p)` vs
     `AlgebraicClosure (RatFunc (ZMod p))` for prime `p`, both have cardinality `ℵ₀` yet have
     absolute transcendence degrees `0` and `1` and admit no ring isomorphism.
3. **Automorphism transitivity, orbit finiteness, and general fixed fields**:
   - Using `Transcendental.exists_algEquiv_apply_eq` from
     `TauCeti.FieldTheory.IsAlgClosed.Embedding`, `Aut_k(Ω)` acts transitively on the set of
     elements of `Ω` transcendental over `k` (`Transcendental.exists_algEquiv_apply_eq_iff`).
   - Orbit dichotomy: for `x : Ω` algebraic over `k`, the `Aut_k(Ω)`-orbit of `x` equals
     `(minpoly k x).rootSet Ω` of finite size `(minpoly k x).natSepDegree`; for `x` transcendental
     over `k`, the orbit equals `{y : Ω | Transcendental k y}` and is infinite. Consequently, the
     `Aut_k(Ω)`-orbit of `x` is finite if and only if `IsAlgebraic k x`
     (`IsAlgClosed.finite_range_algEquiv_apply_iff_isAlgebraic`).
   - Removing the `[PerfectField k]` hypothesis from `TauCeti.IsAlgClosed.fixedField_top_eq_bot`,
     the elements of `Ω` fixed by all `σ : Ω ≃ₐ[k] Ω` over an arbitrary base field `k` are
     precisely `perfectClosure k Ω` (`IsAlgClosed.forall_algEquiv_apply_eq_iff_mem_perfectClosure`,
     `IsAlgClosed.fixedField_top_eq_perfectClosure`), strictly larger than `⊥` over the imperfect
     function field `RatFunc (ZMod p)` (`RatFunc.perfectClosure_algebraicClosure_ne_bot`).

## Main declarations

- `Field.absTrdeg`: absolute transcendence degree of a field over its prime subring
  `ZMod (ringChar K)`.
- `IsAlgClosed.lift_cardinalMk_eq_max`, `IsAlgClosed.cardinalMk_eq_max`,
  `IsAlgClosed.cardinalMk_eq_max_absTrdeg`, `IsAlgClosed.cardinalMk_eq_aleph0_iff`,
  `IsAlgClosed.countable_iff_absTrdeg_le_aleph0`,
  `IsAlgClosed.cardinalMk_eq_absTrdeg_of_aleph0_lt`: exact relative and absolute cardinal formulas
  for algebraically closed fields.
- `IsAlgClosed.algEquivOfTranscendenceBasis`: explicit `R`-algebra isomorphism between
  algebraically closed `R`-algebras induced by a bijection of transcendence bases.
- `IsAlgClosed.nonempty_algEquiv_iff_lift_trdeg_eq`, `IsAlgClosed.nonempty_algEquiv_iff_trdeg_eq`:
  relative Steinitz classification over a base field `k`.
- `IsAlgClosed.nonempty_ringEquiv_iff_lift_absTrdeg_eq`, `IsAlgClosed.nonempty_ringEquiv_iff`:
  absolute Steinitz classification of algebraically closed fields across all cardinalities.
- `IsAlgClosed.nonempty_ringEquiv_iff_lift_cardinalMk_eq_of_aleph0_lt`,
  `IsAlgClosed.nonempty_ringEquiv_iff_cardinalMk_eq_of_aleph0_lt`: bidirectional uncountable
  categoricity.
- `IsAlgClosure.lift_cardinalMk_eq`, `IsAlgClosure.cardinalMk_eq`,
  `AlgebraicClosure.cardinalMk_eq`: exact cardinality `max #R ℵ₀` of algebraic closures.
- `RingHom.ringChar_eq`, `RingHom.lift_absTrdeg_le`, `RingHom.absTrdeg_le`: monotonicity of
  characteristic and absolute transcendence degree along field homomorphisms.
- `IsAlgClosed.nonempty_algHom_iff_lift_trdeg_le`, `IsAlgClosed.nonempty_algHom_iff_trdeg_le`,
  `IsAlgClosed.nonempty_ringHom_iff_lift_absTrdeg_le`, `IsAlgClosed.nonempty_ringHom_iff`,
  `IsAlgClosed.nonempty_ringHom_or_nonempty_ringHom`,
  `IsAlgClosed.nonempty_ringEquiv_iff_nonempty_ringHom_and`: relative and absolute Steinitz
  embedding theorem, comparability, and Cantor–Schröder–Bernstein for algebraically closed fields.
- `IsAlgClosed.exists_trdeg_eq`, `IsAlgClosed.exists_char_and_absTrdeg_eq`,
  `IsAlgClosed.exists_char_and_cardinalMk_eq`,
  `IsAlgClosed.exists_countable_nonisomorphic_family`: Steinitz existence theorem across all
  characteristics, transcendence degrees, and infinite cardinalities, plus pairwise non-isomorphic
  countable families in every characteristic.
- `AlgebraicClosure.isEmpty_ringEquiv_rat_ratFunc`,
  `AlgebraicClosure.isEmpty_ringEquiv_zmod_ratFunc`: explicit countable non-isomorphic pairs of
  algebraically closed fields in characteristic `0` and prime characteristic `p`.
- `Transcendental.exists_algEquiv_apply_eq_iff`, `Transcendental.range_algEquiv_apply`,
  `Transcendental.infinite_range_algEquiv_apply`,
  `IsAlgebraic.range_algEquiv_apply_eq_rootSet_minpoly`,
  `IsAlgebraic.natCard_range_algEquiv_apply_eq_natSepDegree`,
  `IsAlgClosed.finite_range_algEquiv_apply_iff_isAlgebraic`: transcendental orbits and
  the orbit-finiteness criterion for algebraicity.
- `IsAlgClosed.forall_algEquiv_apply_eq_iff_mem_perfectClosure`,
  `IsAlgClosed.fixedField_top_eq_perfectClosure`,
  `RatFunc.perfectClosure_algebraicClosure_ne_bot`: fixed-field characterization over arbitrary
  (possibly imperfect) base fields and positive-characteristic nontriviality witness.

## References

* Alexey Petukhov, *Countable separation property for associative algebras*, arXiv:2510.25455
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v w

open scoped Cardinal MvPolynomial Polynomial

/-! ### Absolute Transcendence Degree and Prime-Subring Invariance -/

section AbsTrdeg

private lemma zmod_algebraMap_injective_of_field (K : Type u) [Field K] (p : ℕ) [CharP K p] :
    let _ : Algebra (ZMod p) K := ZMod.algebra K p
    Function.Injective (algebraMap (ZMod p) K) := by
  let _ : Algebra (ZMod p) K := ZMod.algebra K p
  rcases CharP.char_is_prime_or_zero K p with hp | rfl
  · have : Fact p.Prime := ⟨hp⟩
    exact RingHom.injective _
  · have : CharZero K := CharP.charP_to_charZero K
    exact Int.cast_injective

/-- The absolute transcendence degree of a field `K`, defined as the transcendence degree of `K`
over its canonical prime subring `ZMod (ringChar K)` (`ℤ` in characteristic `0` and `ZMod p` in
prime characteristic `p`). -/
noncomputable def Field.absTrdeg (K : Type u) [Field K] : Cardinal.{u} :=
  @Algebra.trdeg (ZMod (ringChar K)) K _ _ (ZMod.algebra K (ringChar K))

/-- Definitional equality for `Field.absTrdeg`. -/
lemma Field.absTrdeg_def (K : Type u) [Field K] :
    Field.absTrdeg K = @Algebra.trdeg (ZMod (ringChar K)) K _ _ (ZMod.algebra K (ringChar K)) :=
  rfl

/-- For a field `K` of characteristic `p` (`p = 0` or `p` prime), `Field.absTrdeg K` coincides with
the transcendence degree of `K` over `ZMod p` for `ZMod.algebra K p`. -/
lemma Field.absTrdeg_eq_trdeg_zmod (K : Type u) [Field K] (p : ℕ) [CharP K p] :
    Field.absTrdeg K = @Algebra.trdeg (ZMod p) K _ _ (ZMod.algebra K p) := by
  have hp : ringChar K = p := ringChar.eq K p
  subst hp
  exact congrArg (fun inst ↦ @Algebra.trdeg (ZMod (ringChar K)) K _ _ inst)
    (Subsingleton.elim _ _)

/-- For any `ZMod p`-algebra structure on a field `K` of characteristic `p`, the transcendence
degree `Algebra.trdeg (ZMod p) K` equals `Field.absTrdeg K`. -/
@[simp]
lemma Field.trdeg_zmod_eq_absTrdeg (K : Type u) [Field K] (p : ℕ) [CharP K p]
    [Algebra (ZMod p) K] :
    Algebra.trdeg (ZMod p) K = Field.absTrdeg K := by
  rw [Field.absTrdeg_eq_trdeg_zmod K p]
  exact congrArg (fun inst ↦ @Algebra.trdeg (ZMod p) K _ _ inst) (Subsingleton.elim _ _)

/-- In characteristic zero, the absolute transcendence degree of a field `K` coincides with
`Algebra.trdeg ℤ K`. -/
lemma Field.absTrdeg_eq_trdeg_int (K : Type u) [Field K] [CharZero K] :
    Field.absTrdeg K = Algebra.trdeg ℤ K := by
  rw [Field.absTrdeg_eq_trdeg_zmod K 0]
  exact congrArg (fun inst ↦ @Algebra.trdeg ℤ K _ _ inst) (Subsingleton.elim _ _)

/-- Simp-normal form rewriting `Algebra.trdeg ℤ K` to `Field.absTrdeg K` in characteristic zero. -/
@[simp]
lemma Field.trdeg_int_eq_absTrdeg (K : Type u) [Field K] [CharZero K] :
    Algebra.trdeg ℤ K = Field.absTrdeg K :=
  (Field.absTrdeg_eq_trdeg_int K).symm

/-- In characteristic zero, the absolute transcendence degree of a field `K` coincides with
`Algebra.trdeg ℚ K` over its prime subfield `ℚ`. -/
lemma Field.absTrdeg_eq_trdeg_rat (K : Type u) [Field K] [CharZero K] :
    Field.absTrdeg K = Algebra.trdeg ℚ K := by
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  rw [Field.absTrdeg_eq_trdeg_int, ← TauCeti.trdeg_eq_of_isAlgebraic_base (R := ℤ) (S := ℚ)]

/-- Simp-normal form rewriting `Algebra.trdeg ℚ K` to `Field.absTrdeg K` in characteristic zero. -/
@[simp]
lemma Field.trdeg_rat_eq_absTrdeg (K : Type u) [Field K] [CharZero K] :
    Algebra.trdeg ℚ K = Field.absTrdeg K :=
  (Field.absTrdeg_eq_trdeg_rat K).symm

/-- Any ring isomorphism preserves `ringChar`. -/
theorem RingEquiv.ringChar_eq {R : Type u} {S : Type v} [NonAssocSemiring R] [NonAssocSemiring S]
    (e : R ≃+* S) : ringChar R = ringChar S := by
  have : CharP S (ringChar R) :=
    (e.toRingHom.charP_iff e.injective (ringChar R)).mp (ringChar.charP R)
  exact (ringChar.eq S (ringChar R)).symm

/-- Any ring isomorphism `e : K ≃+* L` of fields preserves absolute transcendence degree up to
universe lift. -/
theorem RingEquiv.lift_absTrdeg_eq {K : Type u} {L : Type v} [Field K] [Field L] (e : K ≃+* L) :
    Cardinal.lift.{v} (Field.absTrdeg K) = Cardinal.lift.{u} (Field.absTrdeg L) := by
  have hK : CharP K (ringChar K) := ringChar.charP K
  have hL : CharP L (ringChar K) :=
    (e.toRingHom.charP_iff_charP (ringChar K)).mp hK
  let _ : Algebra (ZMod (ringChar K)) K := ZMod.algebra K (ringChar K)
  let _ : Algebra (ZMod (ringChar K)) L := ZMod.algebra L (ringChar K)
  let e' : K ≃ₐ[ZMod (ringChar K)] L := AlgEquiv.ofCommutes (e := e) fun r ↦
    RingHom.congr_fun (Subsingleton.elim
      (e.toRingHom.comp (algebraMap (ZMod (ringChar K)) K))
      (algebraMap (ZMod (ringChar K)) L)) r
  rw [Field.absTrdeg_eq_trdeg_zmod K (ringChar K), Field.absTrdeg_eq_trdeg_zmod L (ringChar K)]
  exact e'.lift_trdeg_eq

/-- Any ring isomorphism `e : K ≃+* L` between fields in the same universe preserves
`Field.absTrdeg`. -/
theorem RingEquiv.absTrdeg_eq {K L : Type u} [Field K] [Field L] (e : K ≃+* L) :
    Field.absTrdeg K = Field.absTrdeg L := by
  rw [← (Field.absTrdeg K).lift_id, e.lift_absTrdeg_eq, Cardinal.lift_id]

/-- Passing to `AlgebraicClosure K` preserves absolute transcendence degree. -/
@[simp]
theorem Field.absTrdeg_algebraicClosure (K : Type u) [Field K] :
    Field.absTrdeg (AlgebraicClosure K) = Field.absTrdeg K := by
  have : CharP K (ringChar K) := ringChar.charP K
  have : CharP (AlgebraicClosure K) (ringChar K) := inferInstance
  let _ : Algebra (ZMod (ringChar K)) K := ZMod.algebra K (ringChar K)
  let _ : Algebra (ZMod (ringChar K)) (AlgebraicClosure K) :=
    ZMod.algebra (AlgebraicClosure K) (ringChar K)
  have : IsScalarTower (ZMod (ringChar K)) K (AlgebraicClosure K) := inferInstance
  have hinj : Function.Injective (algebraMap (ZMod (ringChar K)) K) :=
    zmod_algebraMap_injective_of_field K (ringChar K)
  have : Nontrivial (ZMod (ringChar K)) :=
    (algebraMap (ZMod (ringChar K)) K).domain_nontrivial
  have : FaithfulSMul (ZMod (ringChar K)) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  rw [Field.absTrdeg_eq_trdeg_zmod (AlgebraicClosure K) (ringChar K),
    Field.absTrdeg_eq_trdeg_zmod K (ringChar K),
    ← trdeg_add_eq (ZMod (ringChar K)) K (A := AlgebraicClosure K),
    trdeg_eq_zero (R := K) (A := AlgebraicClosure K), add_zero]

/-- Adjoining a single rational-function indeterminate over any field `K` increases `Field.absTrdeg`
by `1`. -/
@[simp]
theorem Field.absTrdeg_ratFunc (K : Type u) [Field K] :
    Field.absTrdeg (RatFunc K) = Field.absTrdeg K + 1 := by
  have : CharP K (ringChar K) := ringChar.charP K
  have : CharP (RatFunc K) (ringChar K) :=
    charP_of_injective_algebraMap (algebraMap K (RatFunc K)).injective (ringChar K)
  let _ : Algebra (ZMod (ringChar K)) K := ZMod.algebra K (ringChar K)
  let _ : Algebra (ZMod (ringChar K)) (RatFunc K) := ZMod.algebra (RatFunc K) (ringChar K)
  have : IsScalarTower (ZMod (ringChar K)) K (RatFunc K) := inferInstance
  have hinj : Function.Injective (algebraMap (ZMod (ringChar K)) K) :=
    zmod_algebraMap_injective_of_field K (ringChar K)
  have : Nontrivial (ZMod (ringChar K)) :=
    (algebraMap (ZMod (ringChar K)) K).domain_nontrivial
  have : FaithfulSMul (ZMod (ringChar K)) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have htr : Algebra.trdeg K (RatFunc K) = 1 := by
    have hbasis : IsTranscendenceBasis K (fun _ : Unit ↦ (RatFunc.X : RatFunc K)) := by
      have : Algebra.IsAlgebraic (Polynomial K) (RatFunc K) :=
        IsLocalization.isAlgebraic (RatFunc K) (nonZeroDivisors (Polynomial K))
      have hcomp := (IsTranscendenceBasis.polynomial Unit K).algebraMap_comp (A := RatFunc K)
      simpa [Function.comp_def] using hcomp
    simpa using hbasis.lift_cardinalMk_eq_trdeg.symm
  rw [Field.absTrdeg_eq_trdeg_zmod (RatFunc K) (ringChar K),
    Field.absTrdeg_eq_trdeg_zmod K (ringChar K),
    ← trdeg_add_eq (ZMod (ringChar K)) K (A := RatFunc K), htr]

/-- The prime field `ℚ` has absolute transcendence degree `0`. -/
@[simp, grind =]
theorem Field.absTrdeg_rat : Field.absTrdeg ℚ = 0 := by
  rw [Field.absTrdeg_eq_trdeg_rat, trdeg_eq_zero]

/-- For every prime `p`, the finite prime field `ZMod p` has absolute transcendence degree `0`. -/
@[simp]
theorem Field.absTrdeg_zmod (p : ℕ) [Fact p.Prime] : Field.absTrdeg (ZMod p) = 0 := by
  have h : @Algebra.trdeg (ZMod p) (ZMod p) _ _ (ZMod.algebra (ZMod p) p) =
      Algebra.trdeg (ZMod p) (ZMod p) :=
    congrArg (fun inst ↦ @Algebra.trdeg (ZMod p) (ZMod p) _ _ inst) (Subsingleton.elim _ _)
  rw [Field.absTrdeg_eq_trdeg_zmod (ZMod p) p, h, trdeg_eq_zero]

end AbsTrdeg

/-! ### Exact Cardinality Formulas for Algebraically Closed Fields -/

namespace IsAlgClosed

section CardinalFormula

/-- Exact universe-polymorphic cardinality formula for an algebraically closed field `K` over a
commutative ring `R` acting faithfully on `K`:
`Cardinal.lift #K = max (max (Cardinal.lift #R) (Cardinal.lift (Algebra.trdeg R K))) ℵ₀`. -/
theorem lift_cardinalMk_eq_max {R : Type u} {K : Type v}
    [CommRing R] [Field K] [Algebra R K] [FaithfulSMul R K] [IsAlgClosed K] :
    Cardinal.lift.{u} #K =
      max (max (Cardinal.lift.{v} #R) (Cardinal.lift.{u} (Algebra.trdeg R K))) ℵ₀ := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R K
  have : Nontrivial R := (algebraMap R K).domain_nontrivial
  have hs_card : #s = Algebra.trdeg R K := hs.cardinalMk_eq_trdeg
  refine le_antisymm ?_ ?_
  · have hle := cardinal_le_max_transcendence_basis (R := R) (K := K) ((↑) : s → K) hs
    rw [hs_card] at hle
    have h1 : Cardinal.lift.{max u v, v} #K =
        Cardinal.lift.{v, max u v} (Cardinal.lift.{u, v} #K) := by
      simp [Cardinal.lift_lift]
    have h2 : max (max (Cardinal.lift.{max v v, u} #R)
        (Cardinal.lift.{max u v, v} (Algebra.trdeg R K))) ℵ₀ =
        Cardinal.lift.{v, max u v}
          (max (max (Cardinal.lift.{v, u} #R) (Cardinal.lift.{u, v} (Algebra.trdeg R K))) ℵ₀) := by
      simp [Cardinal.lift_max, Cardinal.lift_lift]
    rw [h1, h2] at hle
    exact Cardinal.lift_le.mp hle
  · refine max_le (max_le ?_ ?_) ?_
    · exact Cardinal.lift_mk_le_lift_mk_of_injective (FaithfulSMul.algebraMap_injective R K)
    · rw [← hs_card]
      exact Cardinal.lift_le.mpr (Cardinal.mk_le_of_injective Subtype.val_injective)
    · simp

/-- Same-universe exact cardinality formula for an algebraically closed faithful `R`-algebra `K`:
`#K = max (max #R (Algebra.trdeg R K)) ℵ₀`. -/
theorem cardinalMk_eq_max {R K : Type u}
    [CommRing R] [Field K] [Algebra R K] [FaithfulSMul R K] [IsAlgClosed K] :
    #K = max (max #R (Algebra.trdeg R K)) ℵ₀ := by
  simpa using lift_cardinalMk_eq_max (R := R) (K := K)

/-- Exact absolute cardinality formula for any algebraically closed field `K`:
`#K = max (Field.absTrdeg K) ℵ₀`. -/
theorem cardinalMk_eq_max_absTrdeg (K : Type u) [Field K] [IsAlgClosed K] :
    #K = max (Field.absTrdeg K) ℵ₀ := by
  have : CharP K (ringChar K) := ringChar.charP K
  let _ : Algebra (ZMod (ringChar K)) K := ZMod.algebra K (ringChar K)
  have hinj : Function.Injective (algebraMap (ZMod (ringChar K)) K) :=
    zmod_algebraMap_injective_of_field K (ringChar K)
  have : FaithfulSMul (ZMod (ringChar K)) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have hcard : Cardinal.lift.{u} #(ZMod (ringChar K)) ≤ ℵ₀ := by
    rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | hp0
    · have : Fact (ringChar K).Prime := ⟨hp⟩
      simp
    · rw [hp0]
      change Cardinal.lift.{u} #ℤ ≤ ℵ₀
      simp
  have hmax := lift_cardinalMk_eq_max (R := ZMod (ringChar K)) (K := K)
  rw [Cardinal.lift_uzero, Cardinal.lift_uzero,
    ← Field.absTrdeg_eq_trdeg_zmod K (ringChar K)] at hmax
  rw [hmax]
  exact le_antisymm
    (max_le (max_le (hcard.trans (le_max_right _ _)) (le_max_left _ _)) (le_max_right _ _))
    (max_le (le_max_of_le_left (le_max_right _ _)) (le_max_right _ _))

/-- An algebraically closed field `K` has cardinality `ℵ₀` if and only if its absolute
transcendence degree satisfies `Field.absTrdeg K ≤ ℵ₀`. -/
theorem cardinalMk_eq_aleph0_iff {K : Type u} [Field K] [IsAlgClosed K] :
    #K = ℵ₀ ↔ Field.absTrdeg K ≤ ℵ₀ := by
  rw [cardinalMk_eq_max_absTrdeg K, max_eq_right_iff]

/-- An algebraically closed field `K` is countable if and only if `Field.absTrdeg K ≤ ℵ₀`. -/
theorem countable_iff_absTrdeg_le_aleph0 {K : Type u} [Field K] [IsAlgClosed K] :
    Countable K ↔ Field.absTrdeg K ≤ ℵ₀ := by
  rw [← Cardinal.mk_le_aleph0_iff, cardinalMk_eq_max_absTrdeg K, max_le_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, le_rfl⟩⟩

/-- Every uncountable algebraically closed field `K` (`ℵ₀ < #K`) has cardinality equal to its
absolute transcendence degree `Field.absTrdeg K`. -/
theorem cardinalMk_eq_absTrdeg_of_aleph0_lt {K : Type u} [Field K] [IsAlgClosed K]
    (hK : ℵ₀ < #K) : #K = Field.absTrdeg K := by
  have hle : ℵ₀ ≤ Field.absTrdeg K := by
    by_contra! hlt
    rw [cardinalMk_eq_max_absTrdeg K, max_eq_right hlt.le] at hK
    exact lt_irrefl ℵ₀ hK
  rw [cardinalMk_eq_max_absTrdeg K, max_eq_left hle]

end CardinalFormula

/-! ### Full Bidirectional Steinitz Classification -/

section SteinitzClassification

section BasisEquiv

variable {R : Type*} {K : Type v} {L : Type w} [CommRing R] [Field K] [Field L]
  [Algebra R K] [Algebra R L] [IsAlgClosed K] [IsAlgClosed L]
variable {ι : Type*} {κ : Type*} (v : ι → K) (w : κ → L)

/-- Mathlib's `IsAlgClosed.equivOfTranscendenceBasis` commutes with the base-ring `algebraMap`. -/
theorem equivOfTranscendenceBasis_algebraMap (e : ι ≃ κ)
    (hv : IsTranscendenceBasis R v) (hw : IsTranscendenceBasis R w) (r : R) :
    equivOfTranscendenceBasis v w e hv hw (algebraMap R K r) = algebraMap R L r := by
  let _ := isAlgClosure_of_transcendence_basis v hv
  let _ := isAlgClosure_of_transcendence_basis w hw
  have hr : algebraMap R K r =
      algebraMap (Algebra.adjoin R (Set.range v)) K (hv.1.aevalEquiv (MvPolynomial.C r)) := by
    simp
  rw [hr, equivOfTranscendenceBasis, IsAlgClosure.equivOfEquiv_algebraMap]
  simp

/-- Mathlib's `IsAlgClosed.equivOfTranscendenceBasis` maps each transcendence-basis element `v i`
to `w (e i)`. -/
theorem equivOfTranscendenceBasis_apply (e : ι ≃ κ)
    (hv : IsTranscendenceBasis R v) (hw : IsTranscendenceBasis R w) (i : ι) :
    equivOfTranscendenceBasis v w e hv hw (v i) = w (e i) := by
  let _ := isAlgClosure_of_transcendence_basis v hv
  let _ := isAlgClosure_of_transcendence_basis w hw
  have hi : v i =
      algebraMap (Algebra.adjoin R (Set.range v)) K (hv.1.aevalEquiv (MvPolynomial.X i)) := by
    simp
  rw [hi, equivOfTranscendenceBasis, IsAlgClosure.equivOfEquiv_algebraMap]
  simp

/-- Explicit `R`-algebra isomorphism `K ≃ₐ[R] L` between algebraically closed `R`-algebras induced
by a bijection `e : ι ≃ κ` between transcendence bases `v : ι → K` and `w : κ → L` over `R`. -/
noncomputable def algEquivOfTranscendenceBasis (e : ι ≃ κ)
    (hv : IsTranscendenceBasis R v) (hw : IsTranscendenceBasis R w) : K ≃ₐ[R] L :=
  AlgEquiv.ofCommutes (e := equivOfTranscendenceBasis v w e hv hw)
    (equivOfTranscendenceBasis_algebraMap v w e hv hw)

/-- Definitional equality for `IsAlgClosed.algEquivOfTranscendenceBasis`. -/
lemma algEquivOfTranscendenceBasis_def (e : ι ≃ κ)
    (hv : IsTranscendenceBasis R v) (hw : IsTranscendenceBasis R w) :
    algEquivOfTranscendenceBasis v w e hv hw =
      AlgEquiv.ofCommutes (e := equivOfTranscendenceBasis v w e hv hw)
        (equivOfTranscendenceBasis_algebraMap v w e hv hw) :=
  rfl

/-- `IsAlgClosed.algEquivOfTranscendenceBasis` sends each basis generator `v i` to `w (e i)`. -/
@[simp]
lemma algEquivOfTranscendenceBasis_apply (e : ι ≃ κ)
    (hv : IsTranscendenceBasis R v) (hw : IsTranscendenceBasis R w) (i : ι) :
    algEquivOfTranscendenceBasis v w e hv hw (v i) = w (e i) :=
  equivOfTranscendenceBasis_apply v w e hv hw i

/-- The inverse of `IsAlgClosed.algEquivOfTranscendenceBasis` sends each basis generator `w j` to
`v (e.symm j)`. -/
@[simp]
lemma algEquivOfTranscendenceBasis_symm_apply (e : ι ≃ κ)
    (hv : IsTranscendenceBasis R v) (hw : IsTranscendenceBasis R w) (j : κ) :
    (algEquivOfTranscendenceBasis v w e hv hw).symm (w j) = v (e.symm j) := by
  apply (algEquivOfTranscendenceBasis v w e hv hw).injective
  simp

end BasisEquiv

/-- **Relative Steinitz Classification Theorem** (universe-polymorphic): two algebraically closed
field extensions `Ω` and `Ω'` of a base field `k` are isomorphic as `k`-algebras if and only if
their transcendence degrees over `k` coincide up to universe lift. -/
theorem nonempty_algEquiv_iff_lift_trdeg_eq (k : Type u) (Ω : Type v) (Ω' : Type w)
    [Field k] [Field Ω] [Field Ω'] [Algebra k Ω] [Algebra k Ω']
    [IsAlgClosed Ω] [IsAlgClosed Ω'] :
    Nonempty (Ω ≃ₐ[k] Ω') ↔
      Cardinal.lift.{w} (Algebra.trdeg k Ω) = Cardinal.lift.{v} (Algebra.trdeg k Ω') := by
  refine ⟨fun ⟨φ⟩ ↦ φ.lift_trdeg_eq, fun h ↦ ?_⟩
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k Ω
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis k Ω'
  rw [← hs.cardinalMk_eq_trdeg, ← ht.cardinalMk_eq_trdeg] at h
  obtain ⟨e⟩ := Cardinal.lift_mk_eq'.mp h
  exact ⟨algEquivOfTranscendenceBasis _ _ e hs ht⟩

/-- **Relative Steinitz Classification Theorem** (same universe): two algebraically closed field
extensions `Ω` and `Ω'` of a base field `k` in the same universe are `k`-algebra isomorphic if and
only if `Algebra.trdeg k Ω = Algebra.trdeg k Ω'`. -/
theorem nonempty_algEquiv_iff_trdeg_eq (k : Type u) (Ω Ω' : Type v)
    [Field k] [Field Ω] [Field Ω'] [Algebra k Ω] [Algebra k Ω']
    [IsAlgClosed Ω] [IsAlgClosed Ω'] :
    Nonempty (Ω ≃ₐ[k] Ω') ↔ Algebra.trdeg k Ω = Algebra.trdeg k Ω' := by
  simpa using nonempty_algEquiv_iff_lift_trdeg_eq k Ω Ω'

/-- **Absolute Steinitz Classification Theorem** (universe-polymorphic): two algebraically closed
fields `K` and `L` of arbitrary (possibly countable) cardinalities are isomorphic as rings if and
only if they have the same characteristic and equal lifted absolute transcendence degrees. -/
theorem nonempty_ringEquiv_iff_lift_absTrdeg_eq (K : Type u) (L : Type v)
    [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L] :
    Nonempty (K ≃+* L) ↔
      ringChar K = ringChar L ∧
        Cardinal.lift.{v} (Field.absTrdeg K) = Cardinal.lift.{u} (Field.absTrdeg L) := by
  refine ⟨fun ⟨e⟩ ↦ ⟨e.ringChar_eq, e.lift_absTrdeg_eq⟩, fun ⟨hchar, htr⟩ ↦ ?_⟩
  have hK : CharP K (ringChar K) := ringChar.charP K
  have hL : CharP L (ringChar K) := hchar ▸ ringChar.charP L
  let _ : Algebra (ZMod (ringChar K)) K := ZMod.algebra K (ringChar K)
  let _ : Algebra (ZMod (ringChar K)) L := ZMod.algebra L (ringChar K)
  have hinjK : Function.Injective (algebraMap (ZMod (ringChar K)) K) :=
    zmod_algebraMap_injective_of_field K (ringChar K)
  have hinjL : Function.Injective (algebraMap (ZMod (ringChar K)) L) :=
    zmod_algebraMap_injective_of_field L (ringChar K)
  have : Nontrivial (ZMod (ringChar K)) :=
    (algebraMap (ZMod (ringChar K)) K).domain_nontrivial
  have : FaithfulSMul (ZMod (ringChar K)) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinjK
  have : FaithfulSMul (ZMod (ringChar K)) L :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinjL
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis (ZMod (ringChar K)) K
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis (ZMod (ringChar K)) L
  rw [Field.absTrdeg_eq_trdeg_zmod K (ringChar K),
    Field.absTrdeg_eq_trdeg_zmod L (ringChar K),
    ← hs.cardinalMk_eq_trdeg, ← ht.cardinalMk_eq_trdeg] at htr
  obtain ⟨e⟩ := Cardinal.lift_mk_eq'.mp htr
  exact ⟨equivOfTranscendenceBasis _ _ e hs ht⟩

/-- **Absolute Steinitz Classification Theorem** (same universe): two algebraically closed fields
`K` and `L` in the same universe are isomorphic as rings if and only if
`ringChar K = ringChar L` and `Field.absTrdeg K = Field.absTrdeg L`. -/
theorem nonempty_ringEquiv_iff (K L : Type u)
    [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L] :
    Nonempty (K ≃+* L) ↔ ringChar K = ringChar L ∧ Field.absTrdeg K = Field.absTrdeg L := by
  simpa using nonempty_ringEquiv_iff_lift_absTrdeg_eq K L

/-- **Uncountable Categoricity of Algebraically Closed Fields** (universe-polymorphic, left
uncountability hypothesis): if `ℵ₀ < #K`, two algebraically closed fields `K` and `L` are
ring-isomorphic if and only if they have the same characteristic and equal lifted cardinalities. -/
theorem nonempty_ringEquiv_iff_lift_cardinalMk_eq_of_aleph0_lt {K : Type u} {L : Type v}
    [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L] (hK : ℵ₀ < #K) :
    Nonempty (K ≃+* L) ↔
      ringChar K = ringChar L ∧ Cardinal.lift.{v} #K = Cardinal.lift.{u} #L := by
  refine ⟨fun ⟨e⟩ ↦ ⟨e.ringChar_eq, Cardinal.lift_mk_eq'.mpr ⟨e.toEquiv⟩⟩,
    fun ⟨hchar, hcard⟩ ↦ ?_⟩
  have hL : ℵ₀ < #L := by
    rwa [← Cardinal.aleph0_lt_lift.{v, u}, ← hcard, Cardinal.aleph0_lt_lift]
  rw [nonempty_ringEquiv_iff_lift_absTrdeg_eq]
  refine ⟨hchar, ?_⟩
  rw [← cardinalMk_eq_absTrdeg_of_aleph0_lt hK, ← cardinalMk_eq_absTrdeg_of_aleph0_lt hL, hcard]

/-- **Uncountable Categoricity of Algebraically Closed Fields** (universe-polymorphic, right
uncountability hypothesis): if `ℵ₀ < #L`, two algebraically closed fields `K` and `L` are
ring-isomorphic if and only if they have the same characteristic and equal lifted cardinalities. -/
theorem nonempty_ringEquiv_iff_lift_cardinalMk_eq_of_aleph0_lt_right {K : Type u} {L : Type v}
    [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L] (hL : ℵ₀ < #L) :
    Nonempty (K ≃+* L) ↔
      ringChar K = ringChar L ∧ Cardinal.lift.{v} #K = Cardinal.lift.{u} #L := by
  rw [← Equiv.nonempty_congr ⟨RingEquiv.symm, RingEquiv.symm, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    nonempty_ringEquiv_iff_lift_cardinalMk_eq_of_aleph0_lt hL, eq_comm,
    and_congr_right fun _ ↦ eq_comm]

/-- **Uncountable Categoricity of Algebraically Closed Fields** (same universe): when `ℵ₀ < #K`,
`Nonempty (K ≃+* L) ↔ ringChar K = ringChar L ∧ #K = #L`. -/
theorem nonempty_ringEquiv_iff_cardinalMk_eq_of_aleph0_lt {K L : Type u}
    [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L] (hK : ℵ₀ < #K) :
    Nonempty (K ≃+* L) ↔ ringChar K = ringChar L ∧ #K = #L := by
  simpa using nonempty_ringEquiv_iff_lift_cardinalMk_eq_of_aleph0_lt (L := L) hK

end SteinitzClassification

end IsAlgClosed

/-! ### Failure of Countable Categoricity in Characteristic `0` and Prime Characteristic `p` -/

namespace AlgebraicClosure

/-- `AlgebraicClosure ℚ` has absolute transcendence degree `0`. -/
theorem absTrdeg_rat : Field.absTrdeg (AlgebraicClosure ℚ) = 0 := by
  rw [Field.absTrdeg_algebraicClosure, Field.absTrdeg_rat]

/-- `AlgebraicClosure (RatFunc ℚ)` has absolute transcendence degree `1`. -/
theorem absTrdeg_ratFunc_rat : Field.absTrdeg (AlgebraicClosure (RatFunc ℚ)) = 1 := by
  rw [Field.absTrdeg_algebraicClosure, Field.absTrdeg_ratFunc, Field.absTrdeg_rat, zero_add]

/-- `AlgebraicClosure ℚ` is countably infinite (`#(AlgebraicClosure ℚ) = ℵ₀`). -/
@[simp]
theorem cardinalMk_rat : #(AlgebraicClosure ℚ) = ℵ₀ := by
  rw [IsAlgClosed.cardinalMk_eq_aleph0_iff, absTrdeg_rat]
  exact zero_le

/-- `AlgebraicClosure (RatFunc ℚ)` is countably infinite (`#(AlgebraicClosure (RatFunc ℚ)) = ℵ₀`).
-/
@[simp]
theorem cardinalMk_ratFunc_rat : #(AlgebraicClosure (RatFunc ℚ)) = ℵ₀ := by
  rw [IsAlgClosed.cardinalMk_eq_aleph0_iff, absTrdeg_ratFunc_rat]
  exact Cardinal.one_le_aleph0

/-- **Failure of Countable Categoricity in Characteristic Zero**: `AlgebraicClosure ℚ` and
`AlgebraicClosure (RatFunc ℚ)` are both countable algebraically closed fields of characteristic `0`,
yet there is no ring isomorphism between them. -/
theorem isEmpty_ringEquiv_rat_ratFunc :
    IsEmpty (AlgebraicClosure ℚ ≃+* AlgebraicClosure (RatFunc ℚ)) := by
  rw [← not_nonempty_iff, IsAlgClosed.nonempty_ringEquiv_iff, absTrdeg_rat, absTrdeg_ratFunc_rat]
  rintro ⟨_, h01⟩
  exact zero_ne_one h01

/-- For a prime `p`, `AlgebraicClosure (ZMod p)` has absolute transcendence degree `0`. -/
theorem absTrdeg_zmod (p : ℕ) [Fact p.Prime] :
    Field.absTrdeg (AlgebraicClosure (ZMod p)) = 0 := by
  rw [Field.absTrdeg_algebraicClosure, Field.absTrdeg_zmod]

/-- For a prime `p`, `AlgebraicClosure (RatFunc (ZMod p))` has absolute transcendence degree `1`. -/
theorem absTrdeg_ratFunc_zmod (p : ℕ) [Fact p.Prime] :
    Field.absTrdeg (AlgebraicClosure (RatFunc (ZMod p))) = 1 := by
  rw [Field.absTrdeg_algebraicClosure, Field.absTrdeg_ratFunc, Field.absTrdeg_zmod, zero_add]

/-- For a prime `p`, `AlgebraicClosure (ZMod p)` has countable cardinality `ℵ₀`. -/
@[simp]
theorem cardinalMk_zmod (p : ℕ) [Fact p.Prime] : #(AlgebraicClosure (ZMod p)) = ℵ₀ := by
  rw [IsAlgClosed.cardinalMk_eq_aleph0_iff, absTrdeg_zmod]
  exact zero_le

/-- For a prime `p`, `AlgebraicClosure (RatFunc (ZMod p))` has countable cardinality `ℵ₀`. -/
@[simp]
theorem cardinalMk_ratFunc_zmod (p : ℕ) [Fact p.Prime] :
    #(AlgebraicClosure (RatFunc (ZMod p))) = ℵ₀ := by
  rw [IsAlgClosed.cardinalMk_eq_aleph0_iff, absTrdeg_ratFunc_zmod]
  exact Cardinal.one_le_aleph0

/-- **Failure of Countable Categoricity in Prime Characteristic `p`**: `AlgebraicClosure (ZMod p)`
and `AlgebraicClosure (RatFunc (ZMod p))` are both countable algebraically closed fields of
characteristic `p`, yet there is no ring isomorphism between them. -/
theorem isEmpty_ringEquiv_zmod_ratFunc (p : ℕ) [Fact p.Prime] :
    IsEmpty (AlgebraicClosure (ZMod p) ≃+* AlgebraicClosure (RatFunc (ZMod p))) := by
  rw [← not_nonempty_iff, IsAlgClosed.nonempty_ringEquiv_iff, absTrdeg_zmod, absTrdeg_ratFunc_zmod]
  rintro ⟨_, h01⟩
  exact zero_ne_one h01

end AlgebraicClosure

/-! ### Automorphism Transitivity, Orbit Finiteness, and General Fixed Fields -/

section AutomorphismOrbits

variable {k : Type u} {Ω : Type v} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]

/-- Given `x : Ω` transcendental over `k`, an element `y : Ω` lies in the `Aut_k(Ω)`-orbit of `x`
if and only if `y` is transcendental over `k`. -/
theorem Transcendental.exists_algEquiv_apply_eq_iff {x y : Ω} (hx : Transcendental k x) :
    (∃ σ : Ω ≃ₐ[k] Ω, σ x = y) ↔ Transcendental k y := by
  refine ⟨fun ⟨σ, hσ⟩ hy ↦ hx ?_, fun hy ↦ hx.exists_algEquiv_apply_eq hy rfl⟩
  have hx' : IsAlgebraic k (σ.symm y) := hy.algHom σ.symm.toAlgHom
  rwa [← hσ, σ.symm_apply_apply] at hx'

/-- The `Aut_k(Ω)`-orbit of an element `x : Ω` transcendental over `k` is the entire transcendental
locus `{y : Ω | Transcendental k y}`. -/
theorem Transcendental.range_algEquiv_apply {x : Ω} (hx : Transcendental k x) :
    (Set.range fun σ : Ω ≃ₐ[k] Ω ↦ σ x) = {y : Ω | Transcendental k y} := by
  ext y
  exact hx.exists_algEquiv_apply_eq_iff

/-- Every element `x : Ω` transcendental over `k` has an infinite `Aut_k(Ω)`-orbit (witnessed by
the pairwise distinct transcendental powers `x ^ (n + 1)` for `n : ℕ`). -/
theorem Transcendental.infinite_range_algEquiv_apply {x : Ω} (hx : Transcendental k x) :
    (Set.range fun σ : Ω ≃ₐ[k] Ω ↦ σ x).Infinite := by
  have hinj : Function.Injective (fun n : ℕ ↦ x ^ (n + 1)) := by
    intro m n hmn
    by_contra hne
    wlog hlt : m < n generalizing m n
    · exact this hmn.symm (Ne.symm hne) (Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (Ne.symm hne))
    let p : Polynomial k := Polynomial.X ^ (n + 1) - Polynomial.X ^ (m + 1)
    have hp_ne : p ≠ 0 := by
      intro hp0
      have hc := congrArg (fun q : Polynomial k ↦ q.coeff (n + 1)) hp0
      have hmn_ne : m ≠ n := Nat.ne_of_lt hlt
      simp [p, hmn_ne.symm] at hc
    have hp_eval : Polynomial.aeval x p = 0 := by
      simp [p, hmn]
    exact hx ⟨p, hp_ne, hp_eval⟩
  have hmem : ∀ n : ℕ, x ^ (n + 1) ∈ Set.range fun σ : Ω ≃ₐ[k] Ω ↦ σ x := by
    intro n
    rw [hx.range_algEquiv_apply]
    intro halg
    obtain ⟨q, hq_ne, hq_eval⟩ := halg
    let Q : Polynomial k := q.comp (Polynomial.X ^ (n + 1))
    have hQ_eval : Polynomial.aeval x Q = 0 := by
      simpa [Q, Polynomial.aeval_comp] using hq_eval
    have hQ_ne : Q ≠ 0 := by
      intro hQ0
      have hdeg := congrArg Polynomial.natDegree hQ0
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow, Polynomial.natDegree_zero] at hdeg
      by_cases hq_deg : q.natDegree = 0
      · rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg] at hq_eval hq_ne
        rw [Polynomial.aeval_C] at hq_eval
        exact hq_ne (Polynomial.C_eq_zero.mpr ((algebraMap k Ω).injective
          (hq_eval.trans (map_zero _).symm)))
      · exact Nat.mul_ne_zero hq_deg (Nat.succ_ne_zero n) hdeg
    exact hx ⟨Q, hQ_ne, hQ_eval⟩
  exact Set.infinite_of_injective_forall_mem hinj hmem

/-- For an element `x : Ω` algebraic over `k`, the `Aut_k(Ω)`-orbit of `x` equals the root set
`(minpoly k x).rootSet Ω` of its minimal polynomial in `Ω`. -/
theorem IsAlgebraic.range_algEquiv_apply_eq_rootSet_minpoly {x : Ω} (hx : IsAlgebraic k x) :
    (Set.range fun σ : Ω ≃ₐ[k] Ω ↦ σ x) = (minpoly k x).rootSet Ω := by
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨σ, rfl⟩
    rw [Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hx.isIntegral)]
    simp [Polynomial.aeval_algHom_apply, minpoly.aeval]
  · intro hy
    let A := algebraicClosure k Ω
    let x' : A := ⟨x, mem_algebraicClosure_iff.mpr hx⟩
    have hmin : minpoly k x' = minpoly k x :=
      (minpoly.algebraMap_eq (algebraMap A Ω).injective x').symm
    have hy_root : y ∈ (minpoly k x').rootSet Ω := hmin.symm ▸ hy
    rw [← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly Ω x'] at hy_root
    obtain ⟨ψ, rfl⟩ := hy_root
    have hψ_range : ∀ z : A, ψ z ∈ A.toSubalgebra := fun z ↦
      mem_algebraicClosure_iff.mpr ((Algebra.IsAlgebraic.isAlgebraic (R := k) z).algHom ψ)
    let ψA : A →ₐ[k] A := ψ.codRestrict A.toSubalgebra hψ_range
    have hbij : Function.Bijective ψA :=
      (Algebra.IsAlgebraic.algHom_bijective₂ ψA ψA).1
    let f : A ≃ₐ[k] A := AlgEquiv.ofBijective ψA hbij
    obtain ⟨σ, hσ⟩ := f.exists_algEquiv_apply_algebraMap (R := A) (Ω := Ω)
    exact ⟨σ, (hσ x').trans rfl⟩

/-- For an element `x : Ω` algebraic over `k`, the cardinality of its `Aut_k(Ω)`-orbit equals the
separable degree `(minpoly k x).natSepDegree` of its minimal polynomial over `k`. -/
theorem IsAlgebraic.natCard_range_algEquiv_apply_eq_natSepDegree {x : Ω} (hx : IsAlgebraic k x) :
    Nat.card (Set.range fun σ : Ω ≃ₐ[k] Ω ↦ σ x) = (minpoly k x).natSepDegree := by
  classical
  rw [hx.range_algEquiv_apply_eq_rootSet_minpoly,
    Polynomial.natSepDegree_eq_of_isAlgClosed Ω, Polynomial.rootSet_def,
    Finset.coe_sort_coe, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- **Orbit-Finiteness Criterion for Algebraicity**: in an algebraically closed extension `Ω / k`,
the `Aut_k(Ω)`-orbit of `x : Ω` is finite if and only if `x` is algebraic over `k`. -/
theorem IsAlgClosed.finite_range_algEquiv_apply_iff_isAlgebraic {x : Ω} :
    (Set.range fun σ : Ω ≃ₐ[k] Ω ↦ σ x).Finite ↔ IsAlgebraic k x := by
  refine ⟨fun hfin ↦ ?_, fun hx ↦ ?_⟩
  · by_contra htr
    exact (Transcendental.infinite_range_algEquiv_apply htr) hfin
  · rw [hx.range_algEquiv_apply_eq_rootSet_minpoly]
    exact Set.toFinite _

/-- Complementary form of `IsAlgClosed.finite_range_algEquiv_apply_iff_isAlgebraic`: the
`Aut_k(Ω)`-orbit of `x : Ω` is infinite if and only if `x` is transcendental over `k`. -/
theorem IsAlgClosed.infinite_range_algEquiv_apply_iff_transcendental {x : Ω} :
    (Set.range fun σ : Ω ≃ₐ[k] Ω ↦ σ x).Infinite ↔ Transcendental k x := by
  rw [Set.Infinite, IsAlgClosed.finite_range_algEquiv_apply_iff_isAlgebraic]
  rfl

/-- **Fixed-Field Characterization over Arbitrary Base Fields**: an element `x : Ω` of an
algebraically closed extension `Ω / k` is fixed by every `k`-algebra automorphism `σ : Ω ≃ₐ[k] Ω`
if and only if `x` belongs to the relative perfect closure `perfectClosure k Ω`. -/
theorem IsAlgClosed.forall_algEquiv_apply_eq_iff_mem_perfectClosure (x : Ω) :
    (∀ σ : Ω ≃ₐ[k] Ω, σ x = x) ↔ x ∈ perfectClosure k Ω := by
  refine ⟨fun hfix ↦ ?_, fun hx σ ↦ ?_⟩
  · by_cases halg : IsAlgebraic k x
    · rw [mem_perfectClosure_iff_natSepDegree_eq_one,
        ← halg.natCard_range_algEquiv_apply_eq_natSepDegree]
      have hsub : (Set.range fun σ : Ω ≃ₐ[k] Ω ↦ σ x) = {x} := by
        ext y
        simp only [Set.mem_range, Set.mem_singleton_iff]
        exact ⟨fun ⟨σ, hσ⟩ ↦ hσ ▸ hfix σ, fun hy ↦ ⟨AlgEquiv.refl, hy.symm⟩⟩
      rw [hsub, Nat.card_unique]
    · obtain ⟨τ, hτ⟩ := Transcendental.exists_algEquiv_apply_eq_add_one (R := k) halg
      simp [hfix τ] at hτ
  · obtain ⟨n, c, hc⟩ := mem_perfectClosure_iff.mp hx
    let q := ringExpChar k
    have : ExpChar k q := inferInstance
    have : ExpChar Ω q := expChar_of_injective_algebraMap (algebraMap k Ω).injective q
    have hpow : (σ x) ^ q ^ n = x ^ q ^ n := by
      rw [← map_pow, ← hc, σ.commutes]
    exact iterateFrobenius_inj Ω q n hpow

/-- For any base field `k` (without assuming `[PerfectField k]`), the fixed intermediate field of
all `k`-algebra automorphisms of an algebraically closed extension `Ω / k` equals
`perfectClosure k Ω`. -/
theorem IsAlgClosed.fixedField_top_eq_perfectClosure :
    IntermediateField.fixedField (⊤ : Subgroup (Ω ≃ₐ[k] Ω)) = perfectClosure k Ω := by
  ext x
  simpa [IntermediateField.mem_fixedField_iff] using
    IsAlgClosed.forall_algEquiv_apply_eq_iff_mem_perfectClosure (k := k) x

end AutomorphismOrbits

/-! ### Imperfect Base-Field Witness for Fixed-Field Strict Containment -/

section ImperfectWitness

/-- For any prime `p`, the univariate rational function field `RatFunc (ZMod p)` is imperfect. -/
theorem RatFunc.not_perfectField_zmod (p : ℕ) [Fact p.Prime] :
    ¬ PerfectField (RatFunc (ZMod p)) := by
  by_contra
  have hsurj := surjective_frobenius (RatFunc (ZMod p)) p
  have htop : (FiniteField.frobeniusAlgHom (ZMod p) (RatFunc (ZMod p))).fieldRange = ⊤ := by
    rw [eq_top_iff]
    rintro y -
    obtain ⟨x, rfl⟩ := hsurj y
    refine ⟨x, ?_⟩
    simp [FiniteField.frobeniusAlgHom_apply, ZMod.card, frobenius_def]
  have hfin := TauCeti.FiniteField.finrank_fieldRange_frobeniusAlgHom_ratFunc (ZMod p)
  rw [htop, IntermediateField.finrank_top, ZMod.card] at hfin
  exact (Fact.out : p.Prime).ne_one hfin.symm

/-- Over the imperfect rational function field `RatFunc (ZMod p)` (`p` prime), the relative perfect
closure inside `AlgebraicClosure (RatFunc (ZMod p))` strictly exceeds `⊥`. -/
theorem RatFunc.perfectClosure_algebraicClosure_ne_bot (p : ℕ) [Fact p.Prime] :
    perfectClosure (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))) ≠ ⊥ := by
  intro hbot
  exact RatFunc.not_perfectField_zmod p
    (perfectField_of_perfectClosure_eq_bot (RatFunc (ZMod p))
      (AlgebraicClosure (RatFunc (ZMod p))) hbot)

/-- Consequently, the fixed field of `Aut_{RatFunc (ZMod p)}(AlgebraicClosure (RatFunc (ZMod p)))`
is strictly larger than `⊥`, witnessing necessity of `[PerfectField k]` in
`TauCeti.IsAlgClosed.fixedField_top_eq_bot`. -/
theorem IsAlgClosed.fixedField_top_algebraicClosure_ratFunc_zmod_ne_bot (p : ℕ) [Fact p.Prime] :
    IntermediateField.fixedField
      (⊤ : Subgroup (AlgebraicClosure (RatFunc (ZMod p)) ≃ₐ[RatFunc (ZMod p)]
        AlgebraicClosure (RatFunc (ZMod p)))) ≠ ⊥ := by
  rw [IsAlgClosed.fixedField_top_eq_perfectClosure]
  exact RatFunc.perfectClosure_algebraicClosure_ne_bot p

end ImperfectWitness

/-! ### Exact Cardinality of Algebraic Closures -/

section AlgClosureCardinality

/-- Any algebraic closure `K` of an integral domain `R` has cardinality `max #R ℵ₀` up to
universe lift. -/
theorem IsAlgClosure.lift_cardinalMk_eq {R : Type u} {K : Type v} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [Module.IsTorsionFree R K] [IsAlgClosure R K] :
    Cardinal.lift.{u} #K = max (Cardinal.lift.{v} #R) ℵ₀ := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed R
  refine le_antisymm ?_ (max_le
    (Cardinal.lift_mk_le_lift_mk_of_injective (FaithfulSMul.algebraMap_injective R K)) (by simp))
  simpa using Algebra.IsAlgebraic.lift_cardinalMk_le_max R K

/-- Same-universe specialization of `IsAlgClosure.lift_cardinalMk_eq`: any algebraic closure `K` of
an integral domain `R` in the same universe has cardinality `max #R ℵ₀`. -/
theorem IsAlgClosure.cardinalMk_eq {R K : Type u} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [Module.IsTorsionFree R K] [IsAlgClosure R K] :
    #K = max #R ℵ₀ := by
  simpa using IsAlgClosure.lift_cardinalMk_eq (R := R) (K := K)

/-- For any field `K`, `#(AlgebraicClosure K) = max #K ℵ₀`. -/
theorem AlgebraicClosure.cardinalMk_eq (K : Type u) [Field K] :
    #(AlgebraicClosure K) = max #K ℵ₀ :=
  IsAlgClosure.cardinalMk_eq (R := K) (K := AlgebraicClosure K)

end AlgClosureCardinality

/-! ### Steinitz Embedding Theorem, Comparability, and Existence -/

section SteinitzEmbeddingAndExistence

/-- Any ring homomorphism from a field `K` to a field `L` preserves `ringChar`. -/
theorem RingHom.ringChar_eq {K : Type u} {L : Type v} [Field K] [Field L] (f : K →+* L) :
    ringChar K = ringChar L := by
  have : CharP L (ringChar K) := (f.charP_iff f.injective (ringChar K)).mp (ringChar.charP K)
  exact (ringChar.eq L (ringChar K)).symm

/-- Any ring homomorphism `f : K →+* L` of fields is monotone in absolute transcendence degree up
to universe lift. -/
theorem RingHom.lift_absTrdeg_le {K : Type u} {L : Type v} [Field K] [Field L] (f : K →+* L) :
    Cardinal.lift.{v} (Field.absTrdeg K) ≤ Cardinal.lift.{u} (Field.absTrdeg L) := by
  have hK : CharP K (ringChar K) := ringChar.charP K
  have hL : CharP L (ringChar K) := (f.charP_iff f.injective (ringChar K)).mp hK
  let _ : Algebra (ZMod (ringChar K)) K := ZMod.algebra K (ringChar K)
  let _ : Algebra (ZMod (ringChar K)) L := ZMod.algebra L (ringChar K)
  let f' : K →ₐ[ZMod (ringChar K)] L :=
    { toRingHom := f
      commutes' := fun r ↦ RingHom.congr_fun
        (Subsingleton.elim (f.comp (algebraMap (ZMod (ringChar K)) K))
          (algebraMap (ZMod (ringChar K)) L)) r }
  rw [Field.absTrdeg_eq_trdeg_zmod K (ringChar K), Field.absTrdeg_eq_trdeg_zmod L (ringChar K)]
  exact lift_trdeg_le_of_injective f' f'.injective

/-- Same-universe specialization of `RingHom.lift_absTrdeg_le`. -/
theorem RingHom.absTrdeg_le {K L : Type u} [Field K] [Field L] (f : K →+* L) :
    Field.absTrdeg K ≤ Field.absTrdeg L := by
  simpa using f.lift_absTrdeg_le

namespace IsAlgClosed

/-- **Relative Steinitz Embedding Theorem** (universe-polymorphic): over any base field `k`, there
exists a `k`-algebra homomorphism `E →ₐ[k] Ω` into an algebraically closed extension `Ω / k` if and
only if `trdeg k E ≤ trdeg k Ω` up to universe lift. -/
theorem nonempty_algHom_iff_lift_trdeg_le (k : Type u) (E : Type v) (Ω : Type w)
    [Field k] [Field E] [Field Ω] [Algebra k E] [Algebra k Ω] [IsAlgClosed Ω] :
    Nonempty (E →ₐ[k] Ω) ↔
      Cardinal.lift.{w} (Algebra.trdeg k E) ≤ Cardinal.lift.{v} (Algebra.trdeg k Ω) := by
  refine ⟨fun ⟨f⟩ ↦ lift_trdeg_le_of_injective f f.injective, fun hle ↦ ?_⟩
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k E
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis k Ω
  have hcard : Cardinal.lift.{w} #s ≤ Cardinal.lift.{v} #t := by
    simpa [hs.cardinalMk_eq_trdeg, ht.cardinalMk_eq_trdeg] using hle
  obtain ⟨g, hg⟩ := Cardinal.lift_mk_le'.mp hcard
  have hind : AlgebraicIndependent k (fun i : s ↦ ((g i : t) : Ω)) := ht.1.comp g hg
  let S := Algebra.adjoin k (Set.range ((↑) : s → E))
  let φ : S →ₐ[k] Ω :=
    (MvPolynomial.aeval (fun i : s ↦ ((g i : t) : Ω))).comp hs.1.aevalEquiv.symm.toAlgHom
  have hφ_inj : Function.Injective φ :=
    (algebraicIndependent_iff_injective_aeval.mp hind).comp hs.1.aevalEquiv.symm.injective
  let _ : Algebra S Ω := φ.toRingHom.toAlgebra
  have _ : FaithfulSMul S Ω := (faithfulSMul_iff_algebraMap_injective S Ω).mpr hφ_inj
  have _ : Algebra.IsAlgebraic S E := hs.isAlgebraic
  have _ : IsScalarTower k S Ω := .of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  exact ⟨(IsAlgClosed.lift (R := S) (S := E) (M := Ω)).restrictScalars k⟩

/-- **Relative Steinitz Embedding Theorem** (same universe): over a base field `k`, there exists a
`k`-algebra homomorphism `E →ₐ[k] Ω` into an algebraically closed extension `Ω / k` if and only if
`Algebra.trdeg k E ≤ Algebra.trdeg k Ω`. -/
theorem nonempty_algHom_iff_trdeg_le (k : Type u) (E Ω : Type v)
    [Field k] [Field E] [Field Ω] [Algebra k E] [Algebra k Ω] [IsAlgClosed Ω] :
    Nonempty (E →ₐ[k] Ω) ↔ Algebra.trdeg k E ≤ Algebra.trdeg k Ω := by
  simpa using nonempty_algHom_iff_lift_trdeg_le k E Ω

/-- **Absolute Steinitz Embedding Theorem** (universe-polymorphic): there exists a ring homomorphism
`K →+* L` from a field `K` into an algebraically closed field `L` if and only if `K` and `L` have
the same characteristic and `Field.absTrdeg K ≤ Field.absTrdeg L` up to universe lift. -/
theorem nonempty_ringHom_iff_lift_absTrdeg_le (K : Type u) (L : Type v)
    [Field K] [Field L] [IsAlgClosed L] :
    Nonempty (K →+* L) ↔
      ringChar K = ringChar L ∧
        Cardinal.lift.{v} (Field.absTrdeg K) ≤ Cardinal.lift.{u} (Field.absTrdeg L) := by
  refine ⟨fun ⟨f⟩ ↦ ⟨f.ringChar_eq, f.lift_absTrdeg_le⟩, fun ⟨hchar, hle⟩ ↦ ?_⟩
  have hK : CharP K (ringChar K) := ringChar.charP K
  have hL : CharP L (ringChar K) := hchar ▸ ringChar.charP L
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | hp0
  · have : Fact (ringChar K).Prime := ⟨hp⟩
    let _ : Algebra (ZMod (ringChar K)) K := ZMod.algebra K (ringChar K)
    let _ : Algebra (ZMod (ringChar K)) L := ZMod.algebra L (ringChar K)
    rw [Field.absTrdeg_eq_trdeg_zmod K (ringChar K),
      Field.absTrdeg_eq_trdeg_zmod L (ringChar K)] at hle
    obtain ⟨f⟩ := (nonempty_algHom_iff_lift_trdeg_le (ZMod (ringChar K)) K L).mpr hle
    exact ⟨f.toRingHom⟩
  · have : CharP K 0 := hp0 ▸ hK
    have : CharP L 0 := hp0 ▸ hL
    have : CharZero K := CharP.charP_to_charZero K
    have : CharZero L := CharP.charP_to_charZero L
    rw [Field.absTrdeg_eq_trdeg_rat K, Field.absTrdeg_eq_trdeg_rat L] at hle
    obtain ⟨f⟩ := (nonempty_algHom_iff_lift_trdeg_le ℚ K L).mpr hle
    exact ⟨f.toRingHom⟩

/-- **Absolute Steinitz Embedding Theorem** (same universe): there exists a ring homomorphism
`K →+* L` from a field `K` into an algebraically closed field `L` if and only if
`ringChar K = ringChar L` and `Field.absTrdeg K ≤ Field.absTrdeg L`. -/
theorem nonempty_ringHom_iff (K L : Type u) [Field K] [Field L] [IsAlgClosed L] :
    Nonempty (K →+* L) ↔ ringChar K = ringChar L ∧ Field.absTrdeg K ≤ Field.absTrdeg L := by
  simpa using nonempty_ringHom_iff_lift_absTrdeg_le K L

/-- **Embedding Comparability**: between any two algebraically closed fields of the same
characteristic, at least one embeds into the other. -/
theorem nonempty_ringHom_or_nonempty_ringHom {K : Type u} {L : Type v}
    [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L] (hchar : ringChar K = ringChar L) :
    Nonempty (K →+* L) ∨ Nonempty (L →+* K) := by
  rcases le_total (Cardinal.lift.{v} (Field.absTrdeg K)) (Cardinal.lift.{u} (Field.absTrdeg L))
    with h | h
  · exact Or.inl ((nonempty_ringHom_iff_lift_absTrdeg_le K L).mpr ⟨hchar, h⟩)
  · exact Or.inr ((nonempty_ringHom_iff_lift_absTrdeg_le L K).mpr ⟨hchar.symm, h⟩)

/-- **Cantor–Schröder–Bernstein for Algebraically Closed Fields**: two algebraically closed fields
are ring-isomorphic if and only if each admits a ring homomorphism into the other. -/
theorem nonempty_ringEquiv_iff_nonempty_ringHom_and (K : Type u) (L : Type v)
    [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L] :
    Nonempty (K ≃+* L) ↔ Nonempty (K →+* L) ∧ Nonempty (L →+* K) := by
  rw [nonempty_ringEquiv_iff_lift_absTrdeg_eq, nonempty_ringHom_iff_lift_absTrdeg_le,
    nonempty_ringHom_iff_lift_absTrdeg_le]
  exact ⟨fun ⟨hchar, heq⟩ ↦ ⟨⟨hchar, heq.le⟩, ⟨hchar.symm, heq.ge⟩⟩,
    fun ⟨⟨hchar, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨hchar, le_antisymm h1 h2⟩⟩

/-- **Relative Steinitz Existence Theorem**: for every field `F : Type u` and cardinal
`κ : Cardinal.{u}`, there exists an algebraically closed extension `K : Type u` of `F` with
`Algebra.trdeg F K = κ`. -/
theorem exists_trdeg_eq (F : Type u) [Field F] (κ : Cardinal.{u}) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra F K) (_ : IsAlgClosed K),
      Algebra.trdeg F K = κ := by
  let R := MvPolynomial κ.out F
  let E := FractionRing R
  let K := AlgebraicClosure E
  have : Algebra.IsAlgebraic R E := IsLocalization.isAlgebraic E (nonZeroDivisors R)
  have : Algebra.IsAlgebraic R K := .trans R E K
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).mpr
    ((algebraMap E K).injective.comp (IsFractionRing.injective R E))
  have h1 := lift_trdeg_add_eq F R K
  rw [trdeg_eq_zero (R := R) (A := K), Cardinal.lift_zero, add_zero,
    MvPolynomial.trdeg_of_isDomain, Cardinal.mk_out] at h1
  exact ⟨K, inferInstance, inferInstance, inferInstance, by simpa using h1.symm⟩

/-- **Absolute Steinitz Existence Theorem (by transcendence degree)**: for every valid field
characteristic `p` (`p = 0` or `p.Prime`) and cardinal `κ : Cardinal.{u}`, there exists an
algebraically closed field `K : Type u` with `CharP K p` and `Field.absTrdeg K = κ`. -/
theorem exists_char_and_absTrdeg_eq (p : ℕ) (hp : p = 0 ∨ p.Prime) (κ : Cardinal.{u}) :
    ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K),
      CharP K p ∧ Field.absTrdeg K = κ := by
  rcases hp with rfl | hp
  · let R := MvPolynomial κ.out ℚ
    let E := FractionRing R
    let K := AlgebraicClosure E
    have : Algebra.IsAlgebraic R E := IsLocalization.isAlgebraic E (nonZeroDivisors R)
    have : Algebra.IsAlgebraic R K := .trans R E K
    have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).mpr
      ((algebraMap E K).injective.comp (IsFractionRing.injective R E))
    have h1 := lift_trdeg_add_eq ℚ R K
    rw [trdeg_eq_zero (R := R) (A := K), Cardinal.lift_zero, add_zero,
      MvPolynomial.trdeg_of_isDomain, Cardinal.mk_out] at h1
    have h1' : Algebra.trdeg ℚ K = κ := by simpa using h1.symm
    refine ⟨K, inferInstance, inferInstance, inferInstance, ?_⟩
    rwa [Field.trdeg_rat_eq_absTrdeg] at h1'
  · have : Fact p.Prime := ⟨hp⟩
    let R := MvPolynomial κ.out (ZMod p)
    let E := FractionRing R
    let K := AlgebraicClosure E
    have : Algebra.IsAlgebraic R E := IsLocalization.isAlgebraic E (nonZeroDivisors R)
    have : Algebra.IsAlgebraic R K := .trans R E K
    have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).mpr
      ((algebraMap E K).injective.comp (IsFractionRing.injective R E))
    have h1 := lift_trdeg_add_eq (ZMod p) R K
    rw [trdeg_eq_zero (R := R) (A := K), Cardinal.lift_zero, add_zero,
      MvPolynomial.trdeg_of_isDomain, Cardinal.mk_out] at h1
    have h1' : Algebra.trdeg (ZMod p) K = κ := by simpa using h1.symm
    refine ⟨K, inferInstance, inferInstance, inferInstance, ?_⟩
    rwa [Field.trdeg_zmod_eq_absTrdeg] at h1'

/-- **Absolute Steinitz Existence Theorem (by cardinality)**: for every valid field characteristic
`p` (`p = 0` or `p.Prime`) and every infinite cardinal `c : Cardinal.{u}` (`ℵ₀ ≤ c`), there exists
an algebraically closed field `K : Type u` with `CharP K p` and `#K = c`. -/
theorem exists_char_and_cardinalMk_eq (p : ℕ) (hp : p = 0 ∨ p.Prime) {c : Cardinal.{u}}
    (hc : ℵ₀ ≤ c) :
    ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K), CharP K p ∧ #K = c := by
  obtain ⟨K, _, _, hchar, htr⟩ := exists_char_and_absTrdeg_eq p hp (if c = ℵ₀ then 0 else c)
  refine ⟨K, inferInstance, inferInstance, hchar, ?_⟩
  rw [cardinalMk_eq_max_absTrdeg, htr]
  split_ifs with h
  · simp [h]
  · exact max_eq_left hc

/-- **Countable Non-Categoricity Family**: in every valid characteristic `p` (`p = 0` or `p.Prime`),
there exist countably infinite algebraically closed fields `K n` (`n : ℕ`) and `Kinf` of
characteristic `p`, all of cardinality `ℵ₀`, such that `K m` and `K n` are non-isomorphic for
`m ≠ n` and every `K n` is non-isomorphic to `Kinf`. -/
theorem exists_countable_nonisomorphic_family (p : ℕ) (hp : p = 0 ∨ p.Prime) :
    ∃ (K : ℕ → Type u) (_ : ∀ n, Field (K n)) (_ : ∀ n, IsAlgClosed (K n))
      (Kinf : Type u) (_ : Field Kinf) (_ : IsAlgClosed Kinf),
      (∀ n, CharP (K n) p ∧ #(K n) = ℵ₀) ∧
      (CharP Kinf p ∧ #Kinf = ℵ₀) ∧
      (∀ m n, m ≠ n → IsEmpty (K m ≃+* K n)) ∧
      (∀ n, IsEmpty (K n ≃+* Kinf)) := by
  have hfin : ∀ n : ℕ, ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K),
      CharP K p ∧ Field.absTrdeg K = (n : Cardinal.{u}) :=
    fun n ↦ exists_char_and_absTrdeg_eq p hp n
  choose K hKf hKiac hKchar hKtr using hfin
  obtain ⟨Kinf, hInfF, hInfIAC, hInfChar, hInfTr⟩ := exists_char_and_absTrdeg_eq p hp ℵ₀
  refine ⟨K, hKf, hKiac, Kinf, hInfF, hInfIAC,
    fun n ↦ ⟨hKchar n, cardinalMk_eq_aleph0_iff.mpr
      ((hKtr n).le.trans (Cardinal.natCast_lt_aleph0 (n := n)).le)⟩,
    ⟨hInfChar, cardinalMk_eq_aleph0_iff.mpr hInfTr.le⟩,
    fun m n hne ↦ ⟨fun e ↦ ?_⟩, fun n ↦ ⟨fun e ↦ ?_⟩⟩
  · have heq := e.absTrdeg_eq
    rw [hKtr m, hKtr n] at heq
    exact hne (Nat.cast_injective heq)
  · have heq := e.absTrdeg_eq
    rw [hKtr n, hInfTr] at heq
    exact absurd heq (ne_of_lt (Cardinal.natCast_lt_aleph0 (n := n)))

end IsAlgClosed

end SteinitzEmbeddingAndExistence
