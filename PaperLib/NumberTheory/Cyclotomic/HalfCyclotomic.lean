module

public import PaperLib.NumberTheory.Cyclotomic.GaussPeriodPoly
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import Mathlib.Algebra.Polynomial.SpecificDegree
import TauCeti.NumberTheory.Cyclotomic.Adjoin

/-!
# Quadratic Subfield of a Prime Cyclotomic Field and Galois Descent of Half-Cyclotomic Polynomials

For an odd prime $p \ne 2$, a field extension $K/\mathbb{Q}$ that is a level-$p$ cyclotomic
extension (`IsCyclotomicExtension {p} ℚ K`), and a primitive $p$-th root of unity $\zeta \in K$,
this module constructs the quadratic period intermediate field $L =
\mathbb{Q}(\mathscr{R}_p(\zeta)) \subseteq K$ and the Galois-descended monic half-cyclotomic
polynomials $F_+(X), F_-(X) \in L[X]$, establishing their Galois, minimal-polynomial,
irreducibility, reciprocity, and trace theory:

1. **Quadratic period subfield and half-cyclotomic lifts** (`ZMod.quadPeriodField`,
   `ZMod.unitQuadResiduesSubgroup`, `ZMod.halfCyclotomicLiftRes`, `ZMod.halfCyclotomicLiftNonres`):
   defines $L = \mathbb{Q}(\mathscr{R}_p(\zeta))$, the index-$2$ subgroup $R_p \le
   (\mathbb{Z}/p\mathbb{Z})^\times$, and the coefficientwise lifts $F_+, F_- \in L[X]$.
2. **Discriminant, irreducibility, minimal polynomials, and degrees**
   (`ZMod.discr_quadPeriodPoly`, `ZMod.irreducible_quadPeriodPoly_rat`,
   `ZMod.minpoly_quadPeriodRes`, `ZMod.quadPeriodField_eq_adjoin_quadPeriodNonres`,
   `ZMod.quadPeriodField_eq_adjoin_algQuadGaussSum`, `ZMod.finrank_quadPeriodField`,
   `ZMod.finrank_quadPeriodField_top`): proves $\mathrm{discr}(P_p) = \varepsilon_p p = p^*$,
   irreducibility of $P_p$ over $\mathbb{Q}$ and $\mathbb{Z}$, $P_p = \mathrm{minpoly}_{\mathbb{Q}}
   (\mathscr{R}_p(\zeta)) = \mathrm{minpoly}_{\mathbb{Q}}(\mathscr{N}_p(\zeta))$, $L =
   \mathbb{Q}(\mathscr{N}_p(\zeta)) = \mathbb{Q}(g_p(\zeta))$, $[L : \mathbb{Q}] = 2$, and
   $[K : L] = (p - 1)/2$.
3. **Galois stabilizer, group isomorphism, and nonresidue action**
   (`ZMod.mem_fixingSubgroup_quadPeriodField_iff`, `ZMod.quadPeriodFieldGalEquiv`,
   `ZMod.aut_quadPeriodRes_of_mem_quadNonresidues`,
   `ZMod.aut_algQuadGaussSum_of_mem_quadNonresidues`): identifies $\mathrm{Gal}(K/L) \simeq^* R_p$
   and proves nonresidue automorphisms swap $\mathscr{R}_p(\zeta), \mathscr{N}_p(\zeta)$ and negate
   $g_p(\zeta)$.
4. **Galois descent, irreducibility, minimal polynomials, and traces**
   (`ZMod.coeff_halfCyclotomicRes_mem_quadPeriodField`, `ZMod.isIntegral_coeff_halfCyclotomicRes`,
   `ZMod.map_algebraMap_halfCyclotomicLiftRes`, `ZMod.irreducible_halfCyclotomicLiftRes`,
   `ZMod.minpoly_quadPeriodField_pow_of_mem_quadResidues`, `ZMod.trace_quadPeriodField_pow`,
   `ZMod.trace_rat_quadPeriodRes`, `ZMod.trace_rat_algQuadGaussSum`): descends $\Phi_{p, \pm}$ to
   unique irreducible degree-$(p-1)/2$ polynomials $F_\pm \in L[X]$ inheriting factorization
   and reciprocity, identifies $F_\pm$ as minimal polynomials of $\zeta^{\widetilde{c}}$ over $L$,
   and proves $\mathrm{Tr}_{K/L}(\zeta^k) = \mathscr{R}_p(\zeta^k)$,
   $\mathrm{Tr}_{L/\mathbb{Q}}(\mathscr{R}_p(\zeta)) =
   \mathrm{Tr}_{L/\mathbb{Q}}(\mathscr{N}_p(\zeta)) = -1$, and
   $\mathrm{Tr}_{L/\mathbb{Q}}(g_p(\zeta)) = 0$.

## Main declarations

- `ZMod.quadPeriodField`, `ZMod.unitQuadResiduesSubgroup`, `ZMod.halfCyclotomicLiftRes`,
  `ZMod.halfCyclotomicLiftNonres`.
- `ZMod.discr_quadPeriodPoly`, `ZMod.irreducible_quadPeriodPoly_rat`, `ZMod.minpoly_quadPeriodRes`,
  `ZMod.minpoly_quadPeriodNonres`, `ZMod.finrank_quadPeriodField`,
  `ZMod.finrank_quadPeriodField_top`.
- `ZMod.mem_fixingSubgroup_quadPeriodField_iff`, `ZMod.quadPeriodFieldGalEquiv`,
  `ZMod.aut_quadPeriodRes_of_mem_quadNonresidues`,
  `ZMod.aut_algQuadGaussSum_of_mem_quadNonresidues`.
- `ZMod.map_algebraMap_halfCyclotomicLiftRes`, `ZMod.map_algebraMap_halfCyclotomicLiftNonres`,
  `ZMod.irreducible_halfCyclotomicLiftRes`, `ZMod.irreducible_halfCyclotomicLiftNonres`,
  `ZMod.minpoly_quadPeriodField_pow_of_mem_quadResidues`,
  `ZMod.minpoly_quadPeriodField_pow_of_mem_quadNonresidues`.
- `ZMod.trace_quadPeriodField_pow`, `ZMod.trace_rat_quadPeriodRes`,
  `ZMod.trace_rat_quadPeriodNonres`, `ZMod.trace_rat_algQuadGaussSum`.
-/

@[expose] public section

open scoped Polynomial Finset
open Polynomial IntermediateField IsCyclotomicExtension TauCeti.Multiquadratic

namespace IntermediateField
/-- Coefficientwise projection of $f \in E[X]$ onto $L[X]$ for an intermediate field $L/F$ of
$E/F$ (sending any coefficient outside $L$ to $0$). -/
noncomputable def liftPoly {F E : Type*} [Field F] [Field E] [Algebra F E]
    (L : IntermediateField F E) (f : E[X]) : L[X] :=
  let _ := Classical.propDecidable
  ∑ i ∈ f.support, monomial i (if h : f.coeff i ∈ L then ⟨f.coeff i, h⟩ else 0)

/-- Definitional unfolding of `IntermediateField.liftPoly`. -/
theorem liftPoly_def {F E : Type*} [Field F] [Field E] [Algebra F E]
    (L : IntermediateField F E) (f : E[X]) :
    L.liftPoly f =
      let _ := Classical.propDecidable
      ∑ i ∈ f.support, monomial i (if h : f.coeff i ∈ L then ⟨f.coeff i, h⟩ else 0) := rfl

/-- When every coefficient of $f \in E[X]$ belongs to $L$, mapping `L.liftPoly f` along
`algebraMap L E` recovers $f$. -/
theorem map_liftPoly_of_forall_coeff_mem {F E : Type*} [Field F] [Field E] [Algebra F E]
    (L : IntermediateField F E) {f : E[X]} (hf : ∀ i, f.coeff i ∈ L) :
    (L.liftPoly f).map (algebraMap L E) = f := by
  ext i
  rw [coeff_map, liftPoly_def, finsetSum_coeff]
  simp only [coeff_monomial_apply]
  by_cases hsupp : i ∈ f.support
  · simp [hsupp, hf i]
  · simp [hsupp, notMem_support_iff.mp hsupp]

end IntermediateField

namespace ZMod

section SubfieldAndLiftDefs

/-- The **quadratic period intermediate field** $L = \mathbb{Q}(\mathscr{R}_p(\zeta)) \subseteq K$
generated over $\mathbb{Q}$ by `ZMod.quadPeriodRes p ζ`. -/
noncomputable def quadPeriodField (p : ℕ) [NeZero p] {K : Type*} [Field K] [Algebra ℚ K]
    (ζ : K) : IntermediateField ℚ K :=
  IntermediateField.adjoin ℚ {quadPeriodRes p ζ}

/-- Definitional unfolding of `ZMod.quadPeriodField`. -/
theorem quadPeriodField_def (p : ℕ) [NeZero p] {K : Type*} [Field K] [Algebra ℚ K] (ζ : K) :
    quadPeriodField p ζ = IntermediateField.adjoin ℚ {quadPeriodRes p ζ} := rfl

/-- `ZMod.quadPeriodRes p ζ` belongs to `ZMod.quadPeriodField p ζ`. -/
theorem quadPeriodRes_mem_quadPeriodField (p : ℕ) [NeZero p] {K : Type*} [Field K] [Algebra ℚ K]
    (ζ : K) : quadPeriodRes p ζ ∈ quadPeriodField p ζ :=
  IntermediateField.mem_adjoin_simple_self ℚ (quadPeriodRes p ζ)

/-- For $p = 1$, the quadratic period intermediate field collapses to $\perp = \mathbb{Q}$. -/
@[simp, grind =] theorem quadPeriodField_one_left {K : Type*} [Field K] [Algebra ℚ K] (ζ : K) :
    quadPeriodField 1 ζ = ⊥ := by
  have h1 : quadResidues 1 = {0} := by
    ext x
    simp [Subsingleton.elim x 0, Subsingleton.elim (0 : ZMod 1) 1, isQuadResidue_iff, IsSquare.one]
  rw [quadPeriodField_def, quadPeriodRes_def, h1, Finset.sum_singleton, val_zero, pow_zero,
    IntermediateField.adjoin_simple_eq_bot_iff]
  exact one_mem ⊥

/-- The subgroup of unit quadratic residues inside $(\mathbb{Z}/p\mathbb{Z})^\times$. -/
def unitQuadResiduesSubgroup (p : ℕ) : Subgroup (ZMod p)ˣ where
  carrier := {u : (ZMod p)ˣ | ((u : ZMod p)).IsQuadResidue}
  mul_mem' {u v} hu hv := by
    rw [Set.mem_ofPred_eq] at hu hv ⊢; rw [Units.val_mul]; exact hu.mul hv
  one_mem' := by rw [Set.mem_ofPred_eq, Units.val_one]; exact isQuadResidue_one p
  inv_mem' {u} hu := by
    rw [Set.mem_ofPred_eq] at hu ⊢; rw [← inv_coe_unit]; exact hu.inv

/-- Membership characterization for `ZMod.unitQuadResiduesSubgroup`. -/
@[simp, grind =] theorem mem_unitQuadResiduesSubgroup {p : ℕ} {u : (ZMod p)ˣ} :
    u ∈ unitQuadResiduesSubgroup p ↔ ((u : ZMod p)).IsQuadResidue := Iff.rfl

/-- For an odd prime $p \ne 2$, `ZMod.unitQuadResiduesSubgroup p` has order $(p - 1)/2$. -/
theorem natCard_unitQuadResiduesSubgroup {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Nat.card (unitQuadResiduesSubgroup p) = (p - 1) / 2 := by
  rw [← card_quadResidues_prime (p := p) hp2, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr ⟨fun u ↦ ⟨(u.val : ZMod p), mem_quadResidues.mpr u.property⟩,
    fun x ↦ ⟨(mem_quadResidues.mp x.property).isUnit.unit, by
      rw [mem_unitQuadResiduesSubgroup, IsUnit.unit_spec]; exact mem_quadResidues.mp x.property⟩,
    fun u ↦ Subtype.ext (Units.ext (IsUnit.unit_spec u.val.isUnit)),
    fun x ↦ Subtype.ext (IsUnit.unit_spec (mem_quadResidues.mp x.property).isUnit)⟩

/-- For an odd prime $p \ne 2$, `ZMod.unitQuadResiduesSubgroup p` has index $2$ in
$(\mathbb{Z}/p\mathbb{Z})^\times$. -/
theorem index_unitQuadResiduesSubgroup {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (unitQuadResiduesSubgroup p).index = 2 := by
  have hp : p.Prime := Fact.out
  have hmul := (unitQuadResiduesSubgroup p).index_mul_card
  rw [natCard_unitQuadResiduesSubgroup hp2, Nat.card_eq_fintype_card, card_units_eq_totient,
    Nat.totient_prime hp] at hmul
  rcases hp.eq_two_or_odd'.resolve_left hp2 with ⟨k, rfl⟩
  have hk : 0 < k := by have := hp.two_le; omega
  rw [show (2 * k + 1 - 1) / 2 = k by omega, show 2 * k + 1 - 1 = 2 * k by omega] at hmul
  nlinarith

/-- The Galois-descended **residue half-cyclotomic polynomial** $F_+(X) \in L[X]$ over
`ZMod.quadPeriodField p ζ`, lifting `ZMod.halfCyclotomicRes p ζ`. -/
noncomputable def halfCyclotomicLiftRes (p : ℕ) [NeZero p] {K : Type*} [Field K] [Algebra ℚ K]
    (ζ : K) : (quadPeriodField p ζ)[X] :=
  (quadPeriodField p ζ).liftPoly (halfCyclotomicRes p ζ)

/-- The Galois-descended **nonresidue half-cyclotomic polynomial** $F_-(X) \in L[X]$ over
`ZMod.quadPeriodField p ζ`, lifting `ZMod.halfCyclotomicNonres p ζ`. -/
noncomputable def halfCyclotomicLiftNonres (p : ℕ) [NeZero p] {K : Type*} [Field K] [Algebra ℚ K]
    (ζ : K) : (quadPeriodField p ζ)[X] :=
  (quadPeriodField p ζ).liftPoly (halfCyclotomicNonres p ζ)

/-- Definitional unfolding of `ZMod.halfCyclotomicLiftRes`. -/
theorem halfCyclotomicLiftRes_def (p : ℕ) [NeZero p] {K : Type*} [Field K] [Algebra ℚ K]
    (ζ : K) :
    halfCyclotomicLiftRes p ζ = (quadPeriodField p ζ).liftPoly (halfCyclotomicRes p ζ) := rfl

/-- Definitional unfolding of `ZMod.halfCyclotomicLiftNonres`. -/
theorem halfCyclotomicLiftNonres_def (p : ℕ) [NeZero p] {K : Type*} [Field K] [Algebra ℚ K]
    (ζ : K) :
    halfCyclotomicLiftNonres p ζ = (quadPeriodField p ζ).liftPoly (halfCyclotomicNonres p ζ) := rfl

end SubfieldAndLiftDefs

section QuadraticSubfieldAndDegrees

/-- Over any nontrivial commutative ring $R$, for odd $p$, the polynomial discriminant of
`ZMod.quadPeriodPoly p R` equals `oddPrimeDiscriminant p`. -/
theorem discr_quadPeriodPoly {R : Type*} [CommRing R] [Nontrivial R] {p : ℕ} (hp : Odd p) :
    (quadPeriodPoly p R).discr = (oddPrimeDiscriminant p : R) := by
  rw [discr_of_degree_eq_two (degree_quadPeriodPoly p R), coeff_quadPeriodPoly_one,
    coeff_quadPeriodPoly_zero, coeff_quadPeriodPoly_two,
    ← oddPrimeDiscriminant_eq_neg_one_pow_pred_div_two_mul hp]
  obtain ⟨m, hm⟩ := four_dvd_one_sub_oddPrimeDiscriminant hp
  rw [show (1 - oddPrimeDiscriminant p) / 4 = m by omega]
  linear_combination -(by simpa using (congrArg (Int.cast (R := R)) hm).symm :
    4 * (m : R) = 1 - (oddPrimeDiscriminant p : R))

/-- Over any nontrivial commutative ring $R$, for an odd prime $p \ne 2$,
$\mathrm{discr}(P_p) = \left(\frac{-1}{p}\right) p$. -/
theorem discr_quadPeriodPoly_eq_legendreSym {R : Type*} [CommRing R] [Nontrivial R] {p : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) :
    (quadPeriodPoly p R).discr = (legendreSym p (-1) : R) * (p : R) := by
  rw [discr_quadPeriodPoly ((Fact.out : p.Prime).odd_of_ne_two hp2),
    ← legendreSym_neg_one_mul_eq_oddPrimeDiscriminant hp2, Int.cast_mul, Int.cast_natCast]

/-- For any prime $p$, `oddPrimeDiscriminant p` is not a square in $\mathbb{Z}$. -/
theorem not_isSquare_oddPrimeDiscriminant_int {p : ℕ} (hp : p.Prime) :
    ¬ IsSquare (oddPrimeDiscriminant p) :=
  (prime_oddPrimeDiscriminant_iff.mpr hp).not_isSquare

/-- For any odd prime $p \ne 2$, $P_p(X) \in \mathbb{Q}[X]$ is irreducible over $\mathbb{Q}$. -/
theorem irreducible_quadPeriodPoly_rat {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Irreducible (quadPeriodPoly p ℚ) := by
  have hp : p.Prime := Fact.out
  have hodd : Odd p := hp.odd_of_ne_two hp2
  refine irreducible_of_degree_le_three_of_not_isRoot
    (by rw [natDegree_quadPeriodPoly]; decide) fun q hroot ↦ ?_
  have h4 := four_mul_eval_quadPeriodPoly hodd q
  rw [IsRoot.def.mp hroot, mul_zero] at h4
  exact not_isSquare_oddPrimeDiscriminant_int hp
    (Rat.isSquare_intCast_iff.mp ⟨2 * q + 1, by linear_combination h4⟩)

/-- For any odd prime $p \ne 2$, $P_p(X) \in \mathbb{Z}[X]$ is irreducible over $\mathbb{Z}$. -/
theorem irreducible_quadPeriodPoly_int {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Irreducible (quadPeriodPoly p ℤ) := by
  have hp : p.Prime := Fact.out
  have hodd : Odd p := hp.odd_of_ne_two hp2
  rw [(monic_quadPeriodPoly p ℤ).irreducible_iff_roots_eq_zero_of_degree_le_three
    (by rw [natDegree_quadPeriodPoly]) (by rw [natDegree_quadPeriodPoly]; decide),
    roots_eq_zero_iff_not_isRoot (monic_quadPeriodPoly p ℤ).ne_zero]
  intro z hroot
  have h4 := four_mul_eval_quadPeriodPoly hodd z
  rw [IsRoot.def.mp hroot, mul_zero] at h4
  exact not_isSquare_oddPrimeDiscriminant_int hp ⟨2 * z + 1, by linear_combination h4⟩

/-- For an odd prime $p \ne 2$ and a primitive $p$-th root of unity $\zeta$ in any field $K$ over
$\mathbb{Q}$, the minimal polynomial of $\mathscr{R}_p(\zeta)$ over $\mathbb{Q}$ is $P_p(X)$. -/
theorem minpoly_quadPeriodRes {K : Type*} [Field K] [Algebra ℚ K] {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    minpoly ℚ (quadPeriodRes p ζ) = quadPeriodPoly p ℚ :=
  (minpoly.eq_of_irreducible_of_monic (irreducible_quadPeriodPoly_rat hp2)
    (aeval_quadPeriodRes_quadPeriodPoly ℚ hp2 hζ) (monic_quadPeriodPoly p ℚ)).symm

/-- For an odd prime $p \ne 2$ and a primitive $p$-th root of unity $\zeta$ in any field $K$ over
$\mathbb{Q}$, the minimal polynomial of $\mathscr{N}_p(\zeta)$ over $\mathbb{Q}$ is $P_p(X)$. -/
theorem minpoly_quadPeriodNonres {K : Type*} [Field K] [Algebra ℚ K] {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    minpoly ℚ (quadPeriodNonres p ζ) = quadPeriodPoly p ℚ :=
  (minpoly.eq_of_irreducible_of_monic (irreducible_quadPeriodPoly_rat hp2)
    (aeval_quadPeriodNonres_quadPeriodPoly ℚ hp2 hζ) (monic_quadPeriodPoly p ℚ)).symm

/-- For a prime $p$ and primitive $p$-th root $\zeta \in K$, $\mathscr{N}_p(\zeta) \in L$. -/
theorem quadPeriodNonres_mem_quadPeriodField {K : Type*} [Field K] [Algebra ℚ K] {p : ℕ}
    [Fact p.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    quadPeriodNonres p ζ ∈ quadPeriodField p ζ := by
  have heq : quadPeriodNonres p ζ = -1 - quadPeriodRes p ζ := by
    linear_combination quadPeriodRes_add_quadPeriodNonres hζ
  rw [heq]
  exact sub_mem (neg_mem (one_mem _)) (quadPeriodRes_mem_quadPeriodField p ζ)

/-- For a prime $p$ and primitive $p$-th root $\zeta \in K$, $g_p(\zeta) \in L$. -/
theorem algQuadGaussSum_mem_quadPeriodField {K : Type*} [Field K] [Algebra ℚ K] {p : ℕ}
    [Fact p.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    algQuadGaussSum p ζ ∈ quadPeriodField p ζ := by
  rw [algQuadGaussSum_eq_sub]
  exact sub_mem (quadPeriodRes_mem_quadPeriodField p ζ) (quadPeriodNonres_mem_quadPeriodField hζ)

/-- The quadratic period field satisfies $L = \mathbb{Q}(\mathscr{N}_p(\zeta))$. -/
theorem quadPeriodField_eq_adjoin_quadPeriodNonres {K : Type*} [Field K] [Algebra ℚ K] {p : ℕ}
    [Fact p.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    quadPeriodField p ζ = IntermediateField.adjoin ℚ {quadPeriodNonres p ζ} := by
  apply le_antisymm
  · rw [quadPeriodField_def, IntermediateField.adjoin_simple_le_iff]
    have heq : quadPeriodRes p ζ = -1 - quadPeriodNonres p ζ := by
      linear_combination quadPeriodRes_add_quadPeriodNonres hζ
    rw [heq]
    exact sub_mem (neg_mem (one_mem _)) (IntermediateField.mem_adjoin_simple_self ℚ _)
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact quadPeriodNonres_mem_quadPeriodField hζ

/-- The quadratic period field satisfies $L = \mathbb{Q}(g_p(\zeta))$. -/
theorem quadPeriodField_eq_adjoin_algQuadGaussSum {K : Type*} [Field K] [Algebra ℚ K] {p : ℕ}
    [Fact p.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    quadPeriodField p ζ = IntermediateField.adjoin ℚ {algQuadGaussSum p ζ} := by
  have : CharZero K := (RingHom.charZero_iff (algebraMap ℚ K).injective).mp inferInstance
  apply le_antisymm
  · rw [quadPeriodField_def, IntermediateField.adjoin_simple_le_iff]
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    have heq : quadPeriodRes p ζ = (algQuadGaussSum p ζ - 1) / 2 := by
      rw [algQuadGaussSum_eq_sub, eq_div_iff h2]
      linear_combination quadPeriodRes_add_quadPeriodNonres hζ
    rw [heq]
    exact div_mem (sub_mem (IntermediateField.mem_adjoin_simple_self ℚ _) (one_mem _))
      (_root_.natCast_mem _ 2)
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact algQuadGaussSum_mem_quadPeriodField hζ

private lemma finrank_rat_congr {E : Type*} [Field E] {a₁ a₂ : Algebra ℚ E} :
    @Module.finrank ℚ E _ _ a₁.toModule = @Module.finrank ℚ E _ _ a₂.toModule := by
  have h : a₁ = a₂ := Subsingleton.elim _ _; subst h; rfl

/-- For an odd prime $p \ne 2$ and a primitive $p$-th root of unity $\zeta \in K$,
$[L : \mathbb{Q}] = 2$. -/
theorem finrank_quadPeriodField {K : Type*} [Field K] [Algebra ℚ K] {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    Module.finrank ℚ (quadPeriodField p ζ) = 2 := by
  have hR_int : IsIntegral ℚ (quadPeriodRes p ζ) :=
    ⟨quadPeriodPoly p ℚ, monic_quadPeriodPoly p ℚ, aeval_quadPeriodRes_quadPeriodPoly ℚ hp2 hζ⟩
  rw [quadPeriodField_def, IntermediateField.adjoin.finrank hR_int, minpoly_quadPeriodRes hp2 hζ,
    natDegree_quadPeriodPoly]

/-- In a level-$p$ cyclotomic field extension $K/\mathbb{Q}$ ($p \ne 2$ prime),
$[K : L] = (p - 1)/2$. -/
theorem finrank_quadPeriodField_top {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra ℚ K]
    [IsCyclotomicExtension {p} ℚ K] (hp2 : p ≠ 2) {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    Module.finrank (quadPeriodField p ζ) K = (p - 1) / 2 := by
  have hp : p.Prime := Fact.out
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {p} ℚ K
  have hmul := Module.finrank_mul_finrank ℚ (quadPeriodField p ζ) K
  have htot : Module.finrank ℚ K = p - 1 := by
    rw [IsCyclotomicExtension.finrank K (Polynomial.cyclotomic.irreducible_rat hp.pos),
      Nat.totient_prime hp]
  rw [finrank_quadPeriodField hp2 hζ, htot] at hmul
  omega

end QuadraticSubfieldAndDegrees

section GaloisCorrespondence

private lemma cycAut_apply_pow {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra ℚ K]
    [IsCyclotomicExtension {p} ℚ K] (σ : Gal(K/ℚ)) {z : K} (hz : z ^ p = 1) :
    σ z = z ^ ((autEquivPow K (Polynomial.cyclotomic.irreducible_rat (Fact.out : p.Prime).pos) σ :
      (ZMod p)ˣ) : ZMod p).val :=
  autEquivPow_apply_of_pow_eq_one K
    (Polynomial.cyclotomic.irreducible_rat (Fact.out : p.Prime).pos) σ hz

/-- If the cyclotomic character of $\sigma \in \mathrm{Gal}(K/\mathbb{Q})$ lies in $R_p$, then
$\sigma(\mathscr{R}_p(\zeta)) = \mathscr{R}_p(\zeta)$. -/
theorem aut_quadPeriodRes_of_mem_quadResidues {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [Algebra ℚ K] [IsCyclotomicExtension {p} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (σ : Gal(K/ℚ))
    (hσ : ((autEquivPow K (Polynomial.cyclotomic.irreducible_rat (Fact.out : p.Prime).pos) σ :
      (ZMod p)ˣ) : ZMod p) ∈ quadResidues p) :
    σ (quadPeriodRes p ζ) = quadPeriodRes p ζ := by
  have hmap := map_quadPeriodRes σ.toRingHom p ζ
  change σ (quadPeriodRes p ζ) = quadPeriodRes p (σ ζ) at hmap
  rw [hmap, cycAut_apply_pow σ hζ.pow_eq_one, quadPeriodRes_pow_of_mem_quadResidues hζ hσ]

/-- If the cyclotomic character of $\sigma \in \mathrm{Gal}(K/\mathbb{Q})$ lies in $R_p$, then
$\sigma(\mathscr{N}_p(\zeta)) = \mathscr{N}_p(\zeta)$. -/
theorem aut_quadPeriodNonres_of_mem_quadResidues {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [Algebra ℚ K] [IsCyclotomicExtension {p} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (σ : Gal(K/ℚ))
    (hσ : ((autEquivPow K (Polynomial.cyclotomic.irreducible_rat (Fact.out : p.Prime).pos) σ :
      (ZMod p)ˣ) : ZMod p) ∈ quadResidues p) :
    σ (quadPeriodNonres p ζ) = quadPeriodNonres p ζ := by
  have hmap := map_quadPeriodNonres σ.toRingHom p ζ
  change σ (quadPeriodNonres p ζ) = quadPeriodNonres p (σ ζ) at hmap
  rw [hmap, cycAut_apply_pow σ hζ.pow_eq_one, quadPeriodNonres_pow_of_mem_quadResidues hζ hσ]

/-- If the cyclotomic character of $\sigma \in \mathrm{Gal}(K/\mathbb{Q})$ lies in $N_p$, then
$\sigma(\mathscr{R}_p(\zeta)) = \mathscr{N}_p(\zeta)$. -/
theorem aut_quadPeriodRes_of_mem_quadNonresidues {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [Algebra ℚ K] [IsCyclotomicExtension {p} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (σ : Gal(K/ℚ))
    (hσ : ((autEquivPow K (Polynomial.cyclotomic.irreducible_rat (Fact.out : p.Prime).pos) σ :
      (ZMod p)ˣ) : ZMod p) ∈ quadNonresidues p) :
    σ (quadPeriodRes p ζ) = quadPeriodNonres p ζ := by
  have hmap := map_quadPeriodRes σ.toRingHom p ζ
  change σ (quadPeriodRes p ζ) = quadPeriodRes p (σ ζ) at hmap
  rw [hmap, cycAut_apply_pow σ hζ.pow_eq_one, quadPeriodRes_pow_of_mem_quadNonresidues hζ hσ]

/-- If the cyclotomic character of $\sigma \in \mathrm{Gal}(K/\mathbb{Q})$ lies in $N_p$, then
$\sigma(\mathscr{N}_p(\zeta)) = \mathscr{R}_p(\zeta)$. -/
theorem aut_quadPeriodNonres_of_mem_quadNonresidues {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [Algebra ℚ K] [IsCyclotomicExtension {p} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (σ : Gal(K/ℚ))
    (hσ : ((autEquivPow K (Polynomial.cyclotomic.irreducible_rat (Fact.out : p.Prime).pos) σ :
      (ZMod p)ˣ) : ZMod p) ∈ quadNonresidues p) :
    σ (quadPeriodNonres p ζ) = quadPeriodRes p ζ := by
  have hmap := map_quadPeriodNonres σ.toRingHom p ζ
  change σ (quadPeriodNonres p ζ) = quadPeriodNonres p (σ ζ) at hmap
  rw [hmap, cycAut_apply_pow σ hζ.pow_eq_one, quadPeriodNonres_pow_of_mem_quadNonresidues hζ hσ]

/-- If the cyclotomic character of $\sigma \in \mathrm{Gal}(K/\mathbb{Q})$ lies in $N_p$, then
$\sigma(g_p(\zeta)) = -g_p(\zeta)$. -/
theorem aut_algQuadGaussSum_of_mem_quadNonresidues {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [Algebra ℚ K] [IsCyclotomicExtension {p} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (σ : Gal(K/ℚ))
    (hσ : ((autEquivPow K (Polynomial.cyclotomic.irreducible_rat (Fact.out : p.Prime).pos) σ :
      (ZMod p)ˣ) : ZMod p) ∈ quadNonresidues p) :
    σ (algQuadGaussSum p ζ) = -algQuadGaussSum p ζ := by
  rw [algQuadGaussSum_eq_sub, map_sub, aut_quadPeriodRes_of_mem_quadNonresidues hζ σ hσ,
    aut_quadPeriodNonres_of_mem_quadNonresidues hζ σ hσ, neg_sub]

/-- In any characteristic-zero field $K$, for an odd prime $p \ne 2$ and primitive $p$-th root of
unity $\zeta \in K$, $\mathscr{R}_p(\zeta) \ne \mathscr{N}_p(\zeta)$. -/
theorem quadPeriodRes_ne_quadPeriodNonres {K : Type*} [Field K] [CharZero K] {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    quadPeriodRes p ζ ≠ quadPeriodNonres p ζ := by
  intro heq
  have hsq := algQuadGaussSum_sq_eq_oddPrimeDiscriminant hp2 hζ
  rw [algQuadGaussSum_eq_sub, heq, sub_self, zero_pow (by decide), eq_comm, Int.cast_eq_zero] at hsq
  exact oddPrimeDiscriminant_ne_zero.mpr (Fact.out : p.Prime).ne_zero hsq

/-- **Galois stabilizer of the quadratic period subfield**: for an odd prime $p \ne 2$,
$\sigma \in \mathrm{Gal}(K/\mathbb{Q})$ fixes $L = \mathbb{Q}(\mathscr{R}_p(\zeta))$ pointwise if
and only if its cyclotomic unit class lies in $R_p$. -/
theorem mem_fixingSubgroup_quadPeriodField_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [Field K] [Algebra ℚ K] [IsCyclotomicExtension {p} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (σ : Gal(K/ℚ)) :
    σ ∈ (quadPeriodField p ζ).fixingSubgroup ↔
      ((autEquivPow K (Polynomial.cyclotomic.irreducible_rat (Fact.out : p.Prime).pos) σ :
        (ZMod p)ˣ) : ZMod p) ∈ quadResidues p := by
  have : CharZero K := (RingHom.charZero_iff (algebraMap ℚ K).injective).mp inferInstance
  rw [quadPeriodField_def, IntermediateField.mem_fixingSubgroup_iff]
  have hadj : (∀ x ∈ IntermediateField.adjoin ℚ {quadPeriodRes p ζ}, σ x = x) ↔
      σ (quadPeriodRes p ζ) = quadPeriodRes p ζ := by
    simp only [← AlgEquiv.smul_def, IntermediateField.forall_mem_adjoin_smul_eq_self_iff,
      Set.mem_singleton_iff, forall_eq]
  rw [hadj]
  set u : (ZMod p)ˣ :=
    autEquivPow K (Polynomial.cyclotomic.irreducible_rat (Fact.out : p.Prime).pos) σ
  rcases isUnit_iff_isQuadResidue_or_isQuadNonresidue.mp u.isUnit with huR | huN
  · exact ⟨fun _ ↦ mem_quadResidues.mpr huR,
      fun hu ↦ aut_quadPeriodRes_of_mem_quadResidues hζ σ hu⟩
  · refine ⟨fun hfix ↦ ?_, fun hu ↦ (huN.not_isQuadResidue (mem_quadResidues.mp hu)).elim⟩
    have hswap := aut_quadPeriodRes_of_mem_quadNonresidues hζ σ (mem_quadNonresidues.mpr huN)
    exact (quadPeriodRes_ne_quadPeriodNonres hp2 hζ (hfix.symm.trans hswap)).elim

/-- **Group isomorphism $\mathrm{Gal}(K/L) \simeq^* R_p$**: for an odd prime $p \ne 2$, the Galois
group of $K$ over `ZMod.quadPeriodField p ζ` is canonically isomorphic to the index-$2$ subgroup
`ZMod.unitQuadResiduesSubgroup p` of $(\mathbb{Z}/p\mathbb{Z})^\times$. -/
noncomputable def quadPeriodFieldGalEquiv {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [Field K] [Algebra ℚ K] [IsCyclotomicExtension {p} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    Gal(K/quadPeriodField p ζ) ≃* unitQuadResiduesSubgroup p :=
  let χ := autEquivPow K (Polynomial.cyclotomic.irreducible_rat (Fact.out : p.Prime).pos)
  (quadPeriodField p ζ).fixingSubgroupEquiv.symm.trans <|
    (χ.subgroupMap (quadPeriodField p ζ).fixingSubgroup).trans <|
      MulEquiv.subgroupCongr <| by
        ext u
        simp only [χ, Subgroup.mem_map, mem_fixingSubgroup_quadPeriodField_iff hp2 hζ,
          mem_quadResidues, mem_unitQuadResiduesSubgroup]
        exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx,
          fun hu ↦ ⟨χ.symm u, by simpa [χ] using hu, χ.apply_symm_apply u⟩⟩

/-- Definitional unfolding of `ZMod.quadPeriodFieldGalEquiv`. -/
theorem quadPeriodFieldGalEquiv_def {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*} [Field K]
    [Algebra ℚ K] [IsCyclotomicExtension {p} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    quadPeriodFieldGalEquiv hp2 hζ =
      (let χ := autEquivPow K (Polynomial.cyclotomic.irreducible_rat (Fact.out : p.Prime).pos)
      (quadPeriodField p ζ).fixingSubgroupEquiv.symm.trans <|
        (χ.subgroupMap (quadPeriodField p ζ).fixingSubgroup).trans <|
          MulEquiv.subgroupCongr <| by
            ext u
            simp only [χ, Subgroup.mem_map, mem_fixingSubgroup_quadPeriodField_iff hp2 hζ,
              mem_quadResidues, mem_unitQuadResiduesSubgroup]
            exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx,
              fun hu ↦ ⟨χ.symm u, by simpa [χ] using hu, χ.apply_symm_apply u⟩⟩) := by
  rfl

/-- Underlying $(\mathbb{Z}/p\mathbb{Z})^\times$-exponent of an element of
$\mathrm{Gal}(K/\mathbb{Q}(\mathscr{R}_p(\zeta)))$ under `ZMod.quadPeriodFieldGalEquiv`. -/
@[simp, grind =]
theorem coe_quadPeriodFieldGalEquiv_apply {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [Field K] [Algebra ℚ K] [IsCyclotomicExtension {p} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (τ : Gal(K/quadPeriodField p ζ)) :
    (quadPeriodFieldGalEquiv hp2 hζ τ : (ZMod p)ˣ) =
      autEquivPow K (Polynomial.cyclotomic.irreducible_rat (Fact.out : p.Prime).pos)
        ((quadPeriodField p ζ).fixingSubgroupEquiv.symm τ).val := by
  rfl

/-- Action of $\tau \in \mathrm{Gal}(K/L)$ on any $p$-th root of unity $z \in K$ ($z^p = 1$). -/
theorem quadPeriodFieldGalEquiv_apply_pow_eq_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [Field K] [Algebra ℚ K] [IsCyclotomicExtension {p} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (τ : Gal(K/quadPeriodField p ζ)) {z : K} (hz : z ^ p = 1) :
    τ z = z ^ (((quadPeriodFieldGalEquiv hp2 hζ τ : unitQuadResiduesSubgroup p) :
      (ZMod p)ˣ) : ZMod p).val := by
  rw [coe_quadPeriodFieldGalEquiv_apply]
  have h := cycAut_apply_pow ((quadPeriodField p ζ).fixingSubgroupEquiv.symm τ).val hz
  rwa [IntermediateField.coe_fixingSubgroupEquiv_symm_apply] at h

end GaloisCorrespondence

section DescentAndIrreducibility

/-- Every coefficient of $\Phi_{p, +}(\zeta; X)$ is integral over $\mathbb{Z}$. -/
theorem isIntegral_coeff_halfCyclotomicRes {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    {ζ : R} (hζ : IsPrimitiveRoot ζ p) (i : ℕ) :
    IsIntegral ℤ ((halfCyclotomicRes p ζ).coeff i) := by
  have hζ_int : IsIntegral ℤ ζ := hζ.isIntegral (Fact.out : p.Prime).pos
  have hmem : halfCyclotomicRes p ζ ∈ Polynomial.lifts (integralClosure ℤ R).subtype := by
    rw [halfCyclotomicRes_def]
    refine Subsemiring.prod_mem _ fun x _ ↦ ?_
    rw [sub_eq_add_neg, ← C_neg]
    exact Subsemiring.add_mem _ (Polynomial.X_mem_lifts _)
      (Polynomial.C'_mem_lifts ⟨⟨-(ζ ^ x.val), (hζ_int.pow x.val).neg⟩, rfl⟩)
  obtain ⟨c, hc⟩ := (Polynomial.lifts_iff_coeff_lifts _).mp hmem i
  exact hc ▸ c.property

/-- Every coefficient of $\Phi_{p, -}(\zeta; X)$ is integral over $\mathbb{Z}$. -/
theorem isIntegral_coeff_halfCyclotomicNonres {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    {ζ : R} (hζ : IsPrimitiveRoot ζ p) (i : ℕ) :
    IsIntegral ℤ ((halfCyclotomicNonres p ζ).coeff i) := by
  have hζ_int : IsIntegral ℤ ζ := hζ.isIntegral (Fact.out : p.Prime).pos
  have hmem : halfCyclotomicNonres p ζ ∈ Polynomial.lifts (integralClosure ℤ R).subtype := by
    rw [halfCyclotomicNonres_def]
    refine Subsemiring.prod_mem _ fun x _ ↦ ?_
    rw [sub_eq_add_neg, ← C_neg]
    exact Subsemiring.add_mem _ (Polynomial.X_mem_lifts _)
      (Polynomial.C'_mem_lifts ⟨⟨-(ζ ^ x.val), (hζ_int.pow x.val).neg⟩, rfl⟩)
  obtain ⟨c, hc⟩ := (Polynomial.lifts_iff_coeff_lifts _).mp hmem i
  exact hc ▸ c.property

/-- **Galois descent of $\Phi_{p, +}(\zeta; X)$**: every coefficient of `ZMod.halfCyclotomicRes p ζ`
belongs to `ZMod.quadPeriodField p ζ`. -/
theorem coeff_halfCyclotomicRes_mem_quadPeriodField {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [Field K] [Algebra ℚ K] [IsCyclotomicExtension {p} ℚ K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ p) (i : ℕ) :
    (halfCyclotomicRes p ζ).coeff i ∈ quadPeriodField p ζ := by
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {p} ℚ K
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p} ℚ K
  rw [← IsGalois.fixedField_fixingSubgroup (quadPeriodField p ζ),
    IntermediateField.mem_fixedField_iff]
  intro σ hσ
  have huR := (mem_fixingSubgroup_quadPeriodField_iff hp2 hζ σ).mp hσ
  have hmap : (halfCyclotomicRes p ζ).map σ.toRingHom = halfCyclotomicRes p ζ := by
    rw [map_halfCyclotomicRes]
    change halfCyclotomicRes p (σ ζ) = halfCyclotomicRes p ζ
    rw [cycAut_apply_pow σ hζ.pow_eq_one,
      halfCyclotomicRes_pow_of_mem_quadResidues hζ.pow_eq_one huR]
  have hcoeff := congrArg (fun P : K[X] ↦ P.coeff i) hmap
  rwa [coeff_map] at hcoeff

/-- **Galois descent of $\Phi_{p, -}(\zeta; X)$**: every coefficient of
`ZMod.halfCyclotomicNonres p ζ` belongs to `ZMod.quadPeriodField p ζ`. -/
theorem coeff_halfCyclotomicNonres_mem_quadPeriodField {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [Field K] [Algebra ℚ K] [IsCyclotomicExtension {p} ℚ K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ p) (i : ℕ) :
    (halfCyclotomicNonres p ζ).coeff i ∈ quadPeriodField p ζ := by
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {p} ℚ K
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p} ℚ K
  rw [← IsGalois.fixedField_fixingSubgroup (quadPeriodField p ζ),
    IntermediateField.mem_fixedField_iff]
  intro σ hσ
  have huR := (mem_fixingSubgroup_quadPeriodField_iff hp2 hζ σ).mp hσ
  have hmap : (halfCyclotomicNonres p ζ).map σ.toRingHom = halfCyclotomicNonres p ζ := by
    rw [map_halfCyclotomicNonres]
    change halfCyclotomicNonres p (σ ζ) = halfCyclotomicNonres p ζ
    rw [cycAut_apply_pow σ hζ.pow_eq_one,
      halfCyclotomicNonres_pow_of_mem_quadResidues hζ.pow_eq_one huR]
  have hcoeff := congrArg (fun P : K[X] ↦ P.coeff i) hmap
  rwa [coeff_map] at hcoeff

/-- Mapping `ZMod.halfCyclotomicLiftRes p ζ` along $L \hookrightarrow K$ recovers
`ZMod.halfCyclotomicRes p ζ`. -/
@[simp, grind =]
theorem map_algebraMap_halfCyclotomicLiftRes {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [Field K] [Algebra ℚ K] [IsCyclotomicExtension {p} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    (halfCyclotomicLiftRes p ζ).map (algebraMap (quadPeriodField p ζ) K) =
      halfCyclotomicRes p ζ := by
  rw [halfCyclotomicLiftRes_def]
  exact (quadPeriodField p ζ).map_liftPoly_of_forall_coeff_mem
    (coeff_halfCyclotomicRes_mem_quadPeriodField hp2 hζ)

/-- Mapping `ZMod.halfCyclotomicLiftNonres p ζ` along $L \hookrightarrow K$ recovers
`ZMod.halfCyclotomicNonres p ζ`. -/
@[simp, grind =]
theorem map_algebraMap_halfCyclotomicLiftNonres {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [Field K] [Algebra ℚ K] [IsCyclotomicExtension {p} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    (halfCyclotomicLiftNonres p ζ).map (algebraMap (quadPeriodField p ζ) K) =
      halfCyclotomicNonres p ζ := by
  rw [halfCyclotomicLiftNonres_def]
  exact (quadPeriodField p ζ).map_liftPoly_of_forall_coeff_mem
    (coeff_halfCyclotomicNonres_mem_quadPeriodField hp2 hζ)

/-- Uniqueness of the lift $F_+ \in L[X]$ along $L[X] \hookrightarrow K[X]$. -/
theorem eq_halfCyclotomicLiftRes_of_map_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [Field K] [Algebra ℚ K] [IsCyclotomicExtension {p} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    {P : (quadPeriodField p ζ)[X]}
    (hP : P.map (algebraMap (quadPeriodField p ζ) K) = halfCyclotomicRes p ζ) :
    P = halfCyclotomicLiftRes p ζ :=
  Polynomial.map_injective _ (algebraMap (quadPeriodField p ζ) K).injective
    (hP.trans (map_algebraMap_halfCyclotomicLiftRes hp2 hζ).symm)

/-- Uniqueness of the lift $F_- \in L[X]$ along $L[X] \hookrightarrow K[X]$. -/
theorem eq_halfCyclotomicLiftNonres_of_map_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [Field K] [Algebra ℚ K] [IsCyclotomicExtension {p} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    {P : (quadPeriodField p ζ)[X]}
    (hP : P.map (algebraMap (quadPeriodField p ζ) K) = halfCyclotomicNonres p ζ) :
    P = halfCyclotomicLiftNonres p ζ :=
  Polynomial.map_injective _ (algebraMap (quadPeriodField p ζ) K).injective
    (hP.trans (map_algebraMap_halfCyclotomicLiftNonres hp2 hζ).symm)

/-- $F_+ \in L[X]$ is monic. -/
theorem monic_halfCyclotomicLiftRes {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*} [Field K]
    [Algebra ℚ K] [IsCyclotomicExtension {p} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    (halfCyclotomicLiftRes p ζ).Monic :=
  (monic_map_iff (f := algebraMap (quadPeriodField p ζ) K)).mp <|
    (map_algebraMap_halfCyclotomicLiftRes hp2 hζ).symm ▸ monic_halfCyclotomicRes p ζ

/-- $F_- \in L[X]$ is monic. -/
theorem monic_halfCyclotomicLiftNonres {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*} [Field K]
    [Algebra ℚ K] [IsCyclotomicExtension {p} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    (halfCyclotomicLiftNonres p ζ).Monic :=
  (monic_map_iff (f := algebraMap (quadPeriodField p ζ) K)).mp <|
    (map_algebraMap_halfCyclotomicLiftNonres hp2 hζ).symm ▸ monic_halfCyclotomicNonres p ζ

/-- $F_+ \in L[X]$ has `natDegree` equal to $(p - 1)/2$. -/
@[simp, grind =]
theorem natDegree_halfCyclotomicLiftRes {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*} [Field K]
    [Algebra ℚ K] [IsCyclotomicExtension {p} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    (halfCyclotomicLiftRes p ζ).natDegree = (p - 1) / 2 := by
  rw [← (monic_halfCyclotomicLiftRes hp2 hζ).natDegree_map (algebraMap (quadPeriodField p ζ) K),
    map_algebraMap_halfCyclotomicLiftRes hp2 hζ, natDegree_halfCyclotomicRes hp2]

/-- $F_- \in L[X]$ has `natDegree` equal to $(p - 1)/2$. -/
@[simp, grind =]
theorem natDegree_halfCyclotomicLiftNonres {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [Field K] [Algebra ℚ K] [IsCyclotomicExtension {p} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    (halfCyclotomicLiftNonres p ζ).natDegree = (p - 1) / 2 := by
  rw [← (monic_halfCyclotomicLiftNonres hp2 hζ).natDegree_map (algebraMap (quadPeriodField p ζ) K),
    map_algebraMap_halfCyclotomicLiftNonres hp2 hζ, natDegree_halfCyclotomicNonres hp2]

/-- In $L[X]$, $F_+(X)\,F_-(X) = \Phi_p(X)$. -/
theorem halfCyclotomicLiftRes_mul_halfCyclotomicLiftNonres {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [Field K] [Algebra ℚ K] [IsCyclotomicExtension {p} ℚ K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ p) :
    halfCyclotomicLiftRes p ζ * halfCyclotomicLiftNonres p ζ =
      Polynomial.cyclotomic p (quadPeriodField p ζ) := by
  apply Polynomial.map_injective _ (algebraMap (quadPeriodField p ζ) K).injective
  rw [Polynomial.map_mul, map_algebraMap_halfCyclotomicLiftRes hp2 hζ,
    map_algebraMap_halfCyclotomicLiftNonres hp2 hζ, map_cyclotomic,
    cyclotomic_eq_halfCyclotomicRes_mul_halfCyclotomicNonres hζ]

/-- In $L[X]$, $(X - 1)\,F_+(X)\,F_-(X) = X^p - 1$. -/
theorem X_sub_one_mul_halfCyclotomicLiftRes_mul_halfCyclotomicLiftNonres {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) {K : Type*} [Field K] [Algebra ℚ K] [IsCyclotomicExtension {p} ℚ K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ p) :
    (X - 1) * halfCyclotomicLiftRes p ζ * halfCyclotomicLiftNonres p ζ = X ^ p - 1 := by
  rw [mul_assoc, halfCyclotomicLiftRes_mul_halfCyclotomicLiftNonres hp2 hζ, mul_comm,
    cyclotomic_prime_mul_X_sub_one]

private lemma reverse_map_injective {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) (P : R[X]) :
    P.reverse.map f = (P.map f).reverse := by
  rw [reverse, reverse, natDegree_map_eq_of_injective hf, reflect_map]

/-- Self-reciprocity $F_+^{\mathrm{rev}} = F_+$ in $L[X]$ when $p \equiv 1 \pmod 4$. -/
theorem reverse_halfCyclotomicLiftRes_of_mod_four_eq_one {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {K : Type*} [Field K] [Algebra ℚ K] [IsCyclotomicExtension {p} ℚ K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ p) :
    (halfCyclotomicLiftRes p ζ).reverse = halfCyclotomicLiftRes p ζ := by
  have hp2 : p ≠ 2 := by omega
  apply Polynomial.map_injective _ (algebraMap (quadPeriodField p ζ) K).injective
  rw [reverse_map_injective _ (algebraMap (quadPeriodField p ζ) K).injective,
    map_algebraMap_halfCyclotomicLiftRes hp2 hζ,
    reverse_halfCyclotomicRes_of_mod_four_eq_one hp4 hζ.pow_eq_one]

/-- Self-reciprocity $F_-^{\mathrm{rev}} = F_-$ in $L[X]$ when $p \equiv 1 \pmod 4$. -/
theorem reverse_halfCyclotomicLiftNonres_of_mod_four_eq_one {p : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 1) {K : Type*} [Field K] [Algebra ℚ K] [IsCyclotomicExtension {p} ℚ K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ p) :
    (halfCyclotomicLiftNonres p ζ).reverse = halfCyclotomicLiftNonres p ζ := by
  have hp2 : p ≠ 2 := by omega
  apply Polynomial.map_injective _ (algebraMap (quadPeriodField p ζ) K).injective
  rw [reverse_map_injective _ (algebraMap (quadPeriodField p ζ) K).injective,
    map_algebraMap_halfCyclotomicLiftNonres hp2 hζ,
    reverse_halfCyclotomicNonres_of_mod_four_eq_one hp4 hζ.pow_eq_one]

/-- Anti-reciprocity $F_+^{\mathrm{rev}} = -F_-$ in $L[X]$ when $p \equiv 3 \pmod 4$, $p > 3$. -/
theorem reverse_halfCyclotomicLiftRes_of_mod_four_eq_three {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    (hp3 : 3 < p) {K : Type*} [Field K] [Algebra ℚ K] [IsCyclotomicExtension {p} ℚ K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ p) :
    (halfCyclotomicLiftRes p ζ).reverse = -halfCyclotomicLiftNonres p ζ := by
  have hp2 : p ≠ 2 := by omega
  apply Polynomial.map_injective _ (algebraMap (quadPeriodField p ζ) K).injective
  rw [reverse_map_injective _ (algebraMap (quadPeriodField p ζ) K).injective, Polynomial.map_neg,
    map_algebraMap_halfCyclotomicLiftRes hp2 hζ, map_algebraMap_halfCyclotomicLiftNonres hp2 hζ,
    reverse_halfCyclotomicRes_of_mod_four_eq_three hp4 hp3 hζ.pow_eq_one]

/-- Anti-reciprocity $F_-^{\mathrm{rev}} = -F_+$ in $L[X]$ when $p \equiv 3 \pmod 4$, $p > 3$. -/
theorem reverse_halfCyclotomicLiftNonres_of_mod_four_eq_three {p : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) (hp3 : 3 < p) {K : Type*} [Field K] [Algebra ℚ K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    (halfCyclotomicLiftNonres p ζ).reverse = -halfCyclotomicLiftRes p ζ := by
  have hp2 : p ≠ 2 := by omega
  apply Polynomial.map_injective _ (algebraMap (quadPeriodField p ζ) K).injective
  rw [reverse_map_injective _ (algebraMap (quadPeriodField p ζ) K).injective, Polynomial.map_neg,
    map_algebraMap_halfCyclotomicLiftNonres hp2 hζ, map_algebraMap_halfCyclotomicLiftRes hp2 hζ,
    reverse_halfCyclotomicNonres_of_mod_four_eq_three hp4 hp3 hζ.pow_eq_one]

private lemma isScalarTower_rat_intermediateField {K : Type*} [Field K] [a : Algebra ℚ K]
    (L : IntermediateField ℚ K) : IsScalarTower ℚ L K := by
  have : CharZero K := (RingHom.charZero_iff (algebraMap ℚ K).injective).mp inferInstance
  obtain rfl : a = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  exact L.toSubalgebra.isScalarTower_mid

private lemma adjoin_quadPeriodField_pow_eq_top {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [Algebra ℚ K] [IsCyclotomicExtension {p} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ p) {c : ZMod p}
    (hc : IsUnit c) :
    (IntermediateField.adjoin (quadPeriodField p ζ) {ζ ^ c.val} :
      IntermediateField (quadPeriodField p ζ) K) = ⊤ := by
  let L := quadPeriodField p ζ
  have : IsScalarTower ℚ L K := isScalarTower_rat_intermediateField L
  have hζ_mem : ζ ∈ IntermediateField.adjoin L {ζ ^ c.val} := by
    have hmem_pow : (ζ ^ c.val) ^ (c⁻¹).val ∈ IntermediateField.adjoin L {ζ ^ c.val} :=
      pow_mem (IntermediateField.mem_adjoin_simple_self L (ζ ^ c.val)) _
    rwa [pow_val_pow_val_eq hζ.pow_eq_one, mul_inv_cancel₀ hc.ne_zero, val_one p,
      pow_one] at hmem_pow
  apply IntermediateField.restrictScalars_injective ℚ
  rw [IntermediateField.restrictScalars_top, eq_top_iff]
  have hK_top : IntermediateField.adjoin ℚ {ζ} = (⊤ : IntermediateField ℚ K) := by
    rw [hζ.adjoin_singleton_eq_adjoin_nth_roots, eq_top_iff]
    intro x _
    exact Algebra.adjoin_le (fun b hb ↦ IntermediateField.subset_adjoin ℚ _ hb)
      ((IsCyclotomicExtension.iff_singleton p ℚ K).mp inferInstance |>.2 x)
  rwa [← hK_top, IntermediateField.adjoin_simple_le_iff]

/-- For every $c \in R_p$, $F_+(X) \in L[X]$ is the minimal polynomial of $\zeta^{\widetilde{c}}$
over $L = \mathbb{Q}(\mathscr{R}_p(\zeta))$. -/
theorem minpoly_quadPeriodField_pow_of_mem_quadResidues {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [Field K] [Algebra ℚ K] [IsCyclotomicExtension {p} ℚ K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ p) {c : ZMod p} (hc : c ∈ quadResidues p) :
    minpoly (quadPeriodField p ζ) (ζ ^ c.val) = halfCyclotomicLiftRes p ζ := by
  let L := quadPeriodField p ζ
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {p} ℚ K
  have : FiniteDimensional L K := Module.Finite.right ℚ L K
  have hint : IsIntegral L (ζ ^ c.val) := Algebra.IsIntegral.isIntegral _
  have hdeg_min : (minpoly L (ζ ^ c.val)).natDegree = (p - 1) / 2 := by
    rw [← IntermediateField.adjoin.finrank hint,
      adjoin_quadPeriodField_pow_eq_top hζ (mem_quadResidues.mp hc).isUnit,
      IntermediateField.finrank_top', finrank_quadPeriodField_top (p := p) hp2 hζ]
  have haeval : aeval (ζ ^ c.val) (halfCyclotomicLiftRes p ζ) = 0 := by
    rw [aeval_def, ← eval_map, map_algebraMap_halfCyclotomicLiftRes hp2 hζ, halfCyclotomicRes_def,
      eval_prod]
    exact Finset.prod_eq_zero hc (by simp)
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
    (monic_halfCyclotomicLiftRes hp2 hζ) (minpoly.dvd L (ζ ^ c.val) haeval)
    ((natDegree_halfCyclotomicLiftRes hp2 hζ).trans_le hdeg_min.ge)).symm

/-- For every $c \in N_p$, $F_-(X) \in L[X]$ is the minimal polynomial of $\zeta^{\widetilde{c}}$
over $L = \mathbb{Q}(\mathscr{R}_p(\zeta))$. -/
theorem minpoly_quadPeriodField_pow_of_mem_quadNonresidues {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [Field K] [Algebra ℚ K] [IsCyclotomicExtension {p} ℚ K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ p) {c : ZMod p} (hc : c ∈ quadNonresidues p) :
    minpoly (quadPeriodField p ζ) (ζ ^ c.val) = halfCyclotomicLiftNonres p ζ := by
  let L := quadPeriodField p ζ
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {p} ℚ K
  have : FiniteDimensional L K := Module.Finite.right ℚ L K
  have hint : IsIntegral L (ζ ^ c.val) := Algebra.IsIntegral.isIntegral _
  have hdeg_min : (minpoly L (ζ ^ c.val)).natDegree = (p - 1) / 2 := by
    rw [← IntermediateField.adjoin.finrank hint,
      adjoin_quadPeriodField_pow_eq_top hζ (mem_quadNonresidues.mp hc).isUnit,
      IntermediateField.finrank_top', finrank_quadPeriodField_top (p := p) hp2 hζ]
  have haeval : aeval (ζ ^ c.val) (halfCyclotomicLiftNonres p ζ) = 0 := by
    rw [aeval_def, ← eval_map, map_algebraMap_halfCyclotomicLiftNonres hp2 hζ,
      halfCyclotomicNonres_def, eval_prod]
    exact Finset.prod_eq_zero hc (by simp)
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
    (monic_halfCyclotomicLiftNonres hp2 hζ) (minpoly.dvd L (ζ ^ c.val) haeval)
    ((natDegree_halfCyclotomicLiftNonres hp2 hζ).trans_le hdeg_min.ge)).symm

/-- $F_+(X) \in L[X]$ is irreducible over $L = \mathbb{Q}(\mathscr{R}_p(\zeta))$. -/
theorem irreducible_halfCyclotomicLiftRes {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [Field K] [Algebra ℚ K] [IsCyclotomicExtension {p} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    Irreducible (halfCyclotomicLiftRes p ζ) := by
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {p} ℚ K
  have : FiniteDimensional (quadPeriodField p ζ) K := Module.Finite.right ℚ _ K
  rw [← minpoly_quadPeriodField_pow_of_mem_quadResidues hp2 hζ
    (mem_quadResidues.mpr (isQuadResidue_one p))]
  exact minpoly.irreducible (Algebra.IsIntegral.isIntegral _)

/-- $F_-(X) \in L[X]$ is irreducible over $L = \mathbb{Q}(\mathscr{R}_p(\zeta))$. -/
theorem irreducible_halfCyclotomicLiftNonres {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [Field K] [Algebra ℚ K] [IsCyclotomicExtension {p} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    Irreducible (halfCyclotomicLiftNonres p ζ) := by
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {p} ℚ K
  have : FiniteDimensional (quadPeriodField p ζ) K := Module.Finite.right ℚ _ K
  obtain ⟨g, hg⟩ := exists_isQuadNonresidue_prime (p := p) hp2
  rw [← minpoly_quadPeriodField_pow_of_mem_quadNonresidues hp2 hζ (mem_quadNonresidues.mpr hg)]
  exact minpoly.irreducible (Algebra.IsIntegral.isIntegral _)

end DescentAndIrreducibility

section TraceFormulas

/-- **Relative trace $\mathrm{Tr}_{K/L}(\zeta^k) = \mathscr{R}_p(\zeta^k)$ in $K$**: for every odd
prime $p \ne 2$ and every $k \in \mathbb{N}$,
`algebraMap (quadPeriodField p ζ) K (Algebra.trace (quadPeriodField p ζ) K (ζ ^ k)) =
quadPeriodRes p (ζ ^ k)`. -/
theorem algebraMap_trace_quadPeriodField_pow {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [Field K] [Algebra ℚ K] [IsCyclotomicExtension {p} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (k : ℕ) :
    algebraMap (quadPeriodField p ζ) K (Algebra.trace (quadPeriodField p ζ) K (ζ ^ k)) =
      quadPeriodRes p (ζ ^ k) := by
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {p} ℚ K
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p} ℚ K
  have : FiniteDimensional (quadPeriodField p ζ) K := Module.Finite.right ℚ _ K
  have : IsScalarTower ℚ (quadPeriodField p ζ) K := isScalarTower_rat_intermediateField _
  have : IsGalois (quadPeriodField p ζ) K := IsGalois.tower_top_of_isGalois ℚ _ K
  let e := quadPeriodFieldGalEquiv hp2 hζ
  have hzk : (ζ ^ k) ^ p = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  rw [trace_eq_sum_automorphisms, quadPeriodRes_def]
  refine Finset.sum_bij (fun τ _ ↦ (((e τ : unitQuadResiduesSubgroup p) : (ZMod p)ˣ) : ZMod p))
    (fun τ _ ↦ mem_quadResidues.mpr (e τ).property)
    (fun _ _ _ _ h ↦ e.injective (Subtype.ext (Units.ext h))) (fun x hx ↦ ?_)
    (fun τ _ ↦ quadPeriodFieldGalEquiv_apply_pow_eq_one hp2 hζ τ hzk)
  let u : unitQuadResiduesSubgroup p := ⟨(mem_quadResidues.mp hx).isUnit.unit, by
    rw [mem_unitQuadResiduesSubgroup, IsUnit.unit_spec]; exact mem_quadResidues.mp hx⟩
  refine ⟨e.symm u, Finset.mem_univ _, ?_⟩
  rw [e.apply_symm_apply]; exact IsUnit.unit_spec (mem_quadResidues.mp hx).isUnit

/-- Three-branch evaluation of $\mathscr{R}_p(\zeta^k)$ for a primitive $p$-th root of unity
$\zeta$ at an odd prime $p \ne 2$. -/
theorem quadPeriodRes_pow_trichotomy {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {ζ : R} (hζ : IsPrimitiveRoot ζ p) (k : ℕ) :
    quadPeriodRes p (ζ ^ k) =
      if p ∣ k then (((p - 1) / 2 : ℕ) : R)
      else if (k : ZMod p) ∈ quadResidues p then quadPeriodRes p ζ
      else quadPeriodNonres p ζ := by
  rw [← pow_val_natCast_eq_pow hζ.pow_eq_one k]
  split_ifs with hdvd hkR
  · rw [(ZMod.natCast_eq_zero_iff k p).mpr hdvd, val_zero, pow_zero, quadPeriodRes_one,
      card_quadResidues_prime hp2]
  · exact quadPeriodRes_pow_of_mem_quadResidues hζ hkR
  · have hk0 : (k : ZMod p) ≠ 0 := fun h0 ↦ hdvd ((ZMod.natCast_eq_zero_iff k p).mp h0)
    have hkN : (k : ZMod p) ∈ quadNonresidues p := mem_quadNonresidues.mpr <|
      (isUnit_iff_isQuadResidue_or_isQuadNonresidue.mp (isUnit_iff_ne_zero.mpr hk0)).resolve_left
        (fun hR ↦ hkR (mem_quadResidues.mpr hR))
    exact quadPeriodRes_pow_of_mem_quadNonresidues hζ hkN

/-- For every $k \in \mathbb{N}$, $\mathscr{R}_p(\zeta^k) \in L$ and
$\mathrm{Tr}_{K/L}(\zeta^k) = \mathscr{R}_p(\zeta^k)$ in $L$. -/
theorem trace_quadPeriodField_pow {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*} [Field K]
    [Algebra ℚ K] [IsCyclotomicExtension {p} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ p) (k : ℕ) :
    quadPeriodRes p (ζ ^ k) ∈ quadPeriodField p ζ ∧
      (Algebra.trace (quadPeriodField p ζ) K (ζ ^ k) : K) = quadPeriodRes p (ζ ^ k) :=
  ⟨algebraMap_trace_quadPeriodField_pow hp2 hζ k ▸ SetLike.coe_mem _,
    algebraMap_trace_quadPeriodField_pow hp2 hζ k⟩

/-- When $p \mid k$, $\mathrm{Tr}_{K/L}(\zeta^k) = \frac{p - 1}{2}$ in $L$. -/
theorem trace_quadPeriodField_pow_of_dvd {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [Field K] [Algebra ℚ K] [IsCyclotomicExtension {p} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    {k : ℕ} (hk : p ∣ k) :
    Algebra.trace (quadPeriodField p ζ) K (ζ ^ k) = (((p - 1) / 2 : ℕ) : quadPeriodField p ζ) := by
  apply (algebraMap (quadPeriodField p ζ) K).injective
  rw [algebraMap_trace_quadPeriodField_pow hp2 hζ k, quadPeriodRes_pow_trichotomy hp2 hζ k,
    ite_eq_left hk, map_natCast]

/-- When $k \bmod p \in R_p$, $\mathrm{Tr}_{K/L}(\zeta^k) = \mathscr{R}_p(\zeta)$ in $L$. -/
theorem trace_quadPeriodField_pow_of_mem_quadResidues {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [Field K] [Algebra ℚ K] [IsCyclotomicExtension {p} ℚ K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ p) {k : ℕ} (hk : (k : ZMod p) ∈ quadResidues p) :
    Algebra.trace (quadPeriodField p ζ) K (ζ ^ k) =
      ⟨quadPeriodRes p ζ, quadPeriodRes_mem_quadPeriodField p ζ⟩ := by
  have hndvd : ¬ p ∣ k := fun hd ↦
    not_isQuadResidue_zero ((ZMod.natCast_eq_zero_iff k p).mpr hd ▸ mem_quadResidues.mp hk)
  apply (algebraMap (quadPeriodField p ζ) K).injective
  rw [algebraMap_trace_quadPeriodField_pow hp2 hζ k, quadPeriodRes_pow_trichotomy hp2 hζ k,
    ite_eq_right hndvd, ite_eq_left hk]; rfl

/-- When $k \bmod p \in N_p$, $\mathrm{Tr}_{K/L}(\zeta^k) = \mathscr{N}_p(\zeta)$ in $L$. -/
theorem trace_quadPeriodField_pow_of_mem_quadNonresidues {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [Field K] [Algebra ℚ K] [IsCyclotomicExtension {p} ℚ K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ p) {k : ℕ} (hk : (k : ZMod p) ∈ quadNonresidues p) :
    Algebra.trace (quadPeriodField p ζ) K (ζ ^ k) =
      ⟨quadPeriodNonres p ζ, quadPeriodNonres_mem_quadPeriodField hζ⟩ := by
  have hndvd : ¬ p ∣ k := fun hd ↦
    not_isQuadNonresidue_zero ((ZMod.natCast_eq_zero_iff k p).mpr hd ▸ mem_quadNonresidues.mp hk)
  have hnR : (k : ZMod p) ∉ quadResidues p := fun hR ↦
    (mem_quadNonresidues.mp hk).not_isQuadResidue (mem_quadResidues.mp hR)
  apply (algebraMap (quadPeriodField p ζ) K).injective
  rw [algebraMap_trace_quadPeriodField_pow hp2 hζ k, quadPeriodRes_pow_trichotomy hp2 hζ k,
    ite_eq_right hndvd, ite_eq_right hnR]; rfl

private lemma trace_rat_congr {E : Type*} [Field E] {a₁ a₂ : Algebra ℚ E} (x : E) :
    @Algebra.trace ℚ E _ _ a₁ x = @Algebra.trace ℚ E _ _ a₂ x := by
  have h : a₁ = a₂ := Subsingleton.elim _ _; subst h; rfl

/-- $\mathrm{Tr}_{L/\mathbb{Q}}(\mathscr{R}_p(\zeta)) = -1$. -/
theorem trace_rat_quadPeriodRes {K : Type*} [Field K] [Algebra ℚ K] {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    Algebra.trace ℚ (quadPeriodField p ζ)
      ⟨quadPeriodRes p ζ, quadPeriodRes_mem_quadPeriodField p ζ⟩ = -1 := by
  have hR_int : IsIntegral ℚ (quadPeriodRes p ζ) :=
    ⟨quadPeriodPoly p ℚ, monic_quadPeriodPoly p ℚ, aeval_quadPeriodRes_quadPeriodPoly ℚ hp2 hζ⟩
  rw [trace_rat_congr (a₂ := (quadPeriodField p ζ).algebra')]
  have hgen := trace_adjoinSimpleGen hR_int
  rw [minpoly_quadPeriodRes hp2 hζ, nextCoeff, natDegree_quadPeriodPoly, ite_eq_right (by decide),
    coeff_quadPeriodPoly_one] at hgen
  exact hgen

/-- $\mathrm{Tr}_{L/\mathbb{Q}}(\mathscr{N}_p(\zeta)) = -1$. -/
theorem trace_rat_quadPeriodNonres {K : Type*} [Field K] [Algebra ℚ K] {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    Algebra.trace ℚ (quadPeriodField p ζ)
      ⟨quadPeriodNonres p ζ, quadPeriodNonres_mem_quadPeriodField hζ⟩ = -1 := by
  have htr_one : Algebra.trace ℚ (quadPeriodField p ζ) 1 = 2 := by
    have h1 := Algebra.trace_algebraMap (R := ℚ) (S := quadPeriodField p ζ) (1 : ℚ)
    rw [map_one, nsmul_one, finrank_rat_congr (a₂ := (quadPeriodField p ζ).algebra'),
      finrank_quadPeriodField hp2 hζ] at h1
    exact h1.trans (by norm_num)
  have hsum : (⟨quadPeriodRes p ζ, quadPeriodRes_mem_quadPeriodField p ζ⟩ : quadPeriodField p ζ) +
      ⟨quadPeriodNonres p ζ, quadPeriodNonres_mem_quadPeriodField hζ⟩ = -1 :=
    Subtype.ext (quadPeriodRes_add_quadPeriodNonres hζ)
  have htr := congrArg (Algebra.trace ℚ (quadPeriodField p ζ)) hsum
  rw [map_add, map_neg, trace_rat_quadPeriodRes hp2 hζ, htr_one] at htr
  linarith

/-- $\mathrm{Tr}_{L/\mathbb{Q}}(g_p(\zeta)) = 0$. -/
theorem trace_rat_algQuadGaussSum {K : Type*} [Field K] [Algebra ℚ K] {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    Algebra.trace ℚ (quadPeriodField p ζ)
      ⟨algQuadGaussSum p ζ, algQuadGaussSum_mem_quadPeriodField hζ⟩ = 0 := by
  have hdiff : (⟨algQuadGaussSum p ζ, algQuadGaussSum_mem_quadPeriodField hζ⟩ :
      quadPeriodField p ζ) =
      ⟨quadPeriodRes p ζ, quadPeriodRes_mem_quadPeriodField p ζ⟩ -
        ⟨quadPeriodNonres p ζ, quadPeriodNonres_mem_quadPeriodField hζ⟩ :=
    Subtype.ext (algQuadGaussSum_eq_sub ζ)
  rw [hdiff, map_sub, trace_rat_quadPeriodRes hp2 hζ, trace_rat_quadPeriodNonres hp2 hζ, sub_self]

end TraceFormulas

section Witnesses

/-- Concrete `[Nontrivial]` witness on `CyclotomicField 5 ℚ`: its quadratic period subfield has
exact degree $2$ over $\mathbb{Q}$ and relative degree $2$ under `CyclotomicField 5 ℚ`. -/
theorem finrank_quadPeriodField_cyclotomicField_five :
    ∃ ζ : CyclotomicField 5 ℚ, IsPrimitiveRoot ζ 5 ∧
      Module.finrank ℚ (quadPeriodField 5 ζ) = 2 ∧
      Module.finrank (quadPeriodField 5 ζ) (CyclotomicField 5 ℚ) = 2 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : NeZero (5 : ℚ) := ⟨by norm_num⟩
  have : IsCyclotomicExtension {5} ℚ (CyclotomicField 5 ℚ) :=
    CyclotomicField.isCyclotomicExtension 5 ℚ
  let ζ := IsCyclotomicExtension.zeta 5 ℚ (CyclotomicField 5 ℚ)
  have hζ : IsPrimitiveRoot ζ 5 := IsCyclotomicExtension.zeta_spec 5 ℚ (CyclotomicField 5 ℚ)
  exact ⟨ζ, hζ, finrank_quadPeriodField (by decide) hζ,
    finrank_quadPeriodField_top (p := 5) (by decide) hζ⟩

/-- Concrete `[Nontrivial]` witness on `CyclotomicField 7 ℚ`: the descended cubic half-cyclotomic
polynomials $F_+, F_-$ are irreducible of degree $3$, anti-reciprocal, and multiply to $\Phi_7$. -/
theorem irreducible_halfCyclotomicLiftRes_cyclotomicField_seven :
    ∃ ζ : CyclotomicField 7 ℚ, IsPrimitiveRoot ζ 7 ∧
      Irreducible (halfCyclotomicLiftRes 7 ζ) ∧
      (halfCyclotomicLiftRes 7 ζ).natDegree = 3 ∧
      (halfCyclotomicLiftRes 7 ζ).reverse = -halfCyclotomicLiftNonres 7 ζ ∧
      halfCyclotomicLiftRes 7 ζ * halfCyclotomicLiftNonres 7 ζ =
        Polynomial.cyclotomic 7 (quadPeriodField 7 ζ) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : NeZero (7 : ℚ) := ⟨by norm_num⟩
  have : IsCyclotomicExtension {7} ℚ (CyclotomicField 7 ℚ) :=
    CyclotomicField.isCyclotomicExtension 7 ℚ
  let ζ := IsCyclotomicExtension.zeta 7 ℚ (CyclotomicField 7 ℚ)
  have hζ : IsPrimitiveRoot ζ 7 := IsCyclotomicExtension.zeta_spec 7 ℚ (CyclotomicField 7 ℚ)
  exact ⟨ζ, hζ, irreducible_halfCyclotomicLiftRes (p := 7) (by decide) hζ,
    natDegree_halfCyclotomicLiftRes (p := 7) (by decide) hζ,
    reverse_halfCyclotomicLiftRes_of_mod_four_eq_three (p := 7) (by decide) (by decide) hζ,
    halfCyclotomicLiftRes_mul_halfCyclotomicLiftNonres (p := 7) (by decide) hζ⟩

end Witnesses

end ZMod
