module

public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Polynomial.Basic

import PaperLib.RingTheory.Submodule.Prime
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.RingTheory.MvPolynomial.Noetherian

/-!
# Formanek's Faithful-Module Theorem and Eakin--Nagata--Eisenbud Central Descent

Following E. Formanek (1973), a commutative ring $R$ admitting a finitely generated faithful
$R$-module $M$ whose proper scalar quotients $M / a M$ ($a \in R \setminus \{0\}$) are Noetherian
$R$-modules is itself a Noetherian ring, and $M$ is a Noetherian $R$-module. Combining Formanek's
criterion with the ascending chain condition on extended left ideals yields the
Eakin--Nagata--Eisenbud descent theorem (Eakin 1968, Nagata 1968, Eisenbud 1970) for module-finite
associative unital $R$-algebras $S$ over a commutative ring $R$.

This module also provides shared right-$\mathbb{Z}$ and central-scalar instances on $\mathbb{Q}$
(`Rat.instModuleIntOpposite`, `Rat.instIsCentralScalarInt`) together with the non-finiteness and
non-Noetherianity of $\mathbb{Q}$ over $\mathbb{Z}$ (`Rat.not_module_finite_int`,
`Rat.not_isNoetherian_int`), reused across module-theoretic Cohen criteria and asymmetric formal
triangular matrix rings.

## Main declarations

- `Rat.instModuleIntOpposite`, `Rat.instIsCentralScalarInt`, `Rat.not_module_finite_int`,
  `Rat.not_isNoetherian_int`: right $\mathbb{Z}$-module structure, central scalar compatibility,
  and non-finiteness / non-Noetherianity of $\mathbb{Q}$ over $\mathbb{Z}$.
- `Module.HasPrincipalFormanekQuotient`, `Module.hasPrincipalFormanekQuotient_def`,
  `Module.hasPrincipalFormanekQuotient_iff`, `LinearEquiv.hasPrincipalFormanekQuotient_iff`,
  `Module.HasIdealFormanekQuotient`, `Module.hasIdealFormanekQuotient_def`,
  `Module.hasIdealFormanekQuotient_iff`, `LinearEquiv.hasIdealFormanekQuotient_iff`,
  `Module.HasIdealFormanekQuotient.hasPrincipalFormanekQuotient`,
  `Module.hasIdealFormanekQuotient_of_isNoetherian`,
  `Module.hasPrincipalFormanekQuotient_of_isNoetherian`:
  principal and ideal Formanek quotient conditions on an $R$-module $M$.
- `LinearMap.tupleEval`, `LinearMap.tupleEval_def`, `LinearMap.tupleEval_apply`,
  `LinearMap.tupleEval_apply_apply`, `LinearMap.ker_tupleEval_of_span_range_eq_top`,
  `LinearMap.injective_tupleEval_iff_faithfulSMul`,
  `isNoetherianRing_of_isNoetherian_of_faithfulSMul`,
  `Submodule.annihilator_quotient_eq_colon_univ`,
  `Submodule.faithfulSMul_quotient_iff_colon_univ_eq_bot`,
  `Submodule.sSup_colon_univ_eq_bot_of_isChain`,
  `Submodule.exists_maximal_colon_univ_eq_bot`,
  `Submodule.faithfulSMul_quotient_of_maximal_colon_univ_eq_bot`,
  `Submodule.finite_and_faithfulSMul_quotient_of_maximal_colon_univ_eq_bot`,
  `Submodule.colon_univ_ne_bot_of_maximal_colon_univ_eq_bot`,
  `Submodule.exists_ne_zero_smul_top_le_of_maximal_colon_univ_eq_bot`:
  tuple evaluation, colon characterizations, Zorn maximal faithful quotients, and essential scalar
  multiples.
- `Module.isNoetherian_of_hasPrincipalFormanekQuotient`,
  `Module.hasPrincipalFormanekQuotient_iff_isNoetherian`,
  `Module.hasIdealFormanekQuotient_iff_isNoetherian`,
  `Module.hasPrincipalFormanekQuotient_iff_isNoetherianRing`,
  `Module.hasIdealFormanekQuotient_iff_isNoetherianRing`,
  `Module.isNoetherian_iff_isNoetherianRing`, `Module.formanek_tfae`:
  Formanek's four-way equivalence for finitely generated faithful modules over commutative rings.
- `Algebra.isNoetherian_of_isNoetherianRing`,
  `Algebra.isNoetherianRing_quotient_ker_of_isNoetherianRing`,
  `Algebra.isNoetherian_of_isNoetherianRing_mulOpposite`,
  `Algebra.isNoetherianRing_quotient_ker_of_isNoetherianRing_mulOpposite`,
  `Algebra.isNoetherian_iff_of_finite`, `Algebra.isNoetherianRing_iff_left_of_finite`,
  `Algebra.isNoetherianRing_iff_left_of_finite_of_injective`,
  `Algebra.isNoetherianRing_iff_right_of_finite`,
  `Algebra.isNoetherianRing_iff_right_of_finite_of_injective`,
  `Algebra.eakin_nagata_eisenbud_tfae`, `Algebra.eakin_nagata_eisenbud_tfae_of_injective`,
  `Algebra.isNoetherianRing_iff_of_finite`, `Algebra.isNoetherianRing_iff_of_finite_of_injective`:
  Eakin--Nagata--Eisenbud central descent along module-finite associative algebras.
- `Module.hasIdealFormanekQuotient_of_subsingleton`,
  `Module.hasPrincipalFormanekQuotient_of_subsingleton`,
  `Module.hasIdealFormanekQuotient_of_subsingleton_module`,
  `Module.hasPrincipalFormanekQuotient_of_subsingleton_module`,
  `Module.hasIdealFormanekQuotient_punit_mvPolynomial_nat_rat`,
  `Module.hasPrincipalFormanekQuotient_punit_mvPolynomial_nat_rat`,
  `Module.not_faithfulSMul_punit_mvPolynomial_nat_rat`,
  `Rat.smul_top_int_eq_top_of_ne_zero`, `Rat.hasPrincipalFormanekQuotient_int`,
  `Module.hasIdealFormanekQuotient_int_self`, `Module.hasPrincipalFormanekQuotient_int_self`,
  `Module.not_hasPrincipalFormanekQuotient_mvPolynomial_nat_rat`,
  `Module.not_hasIdealFormanekQuotient_mvPolynomial_nat_rat`,
  `Module.exists_nontrivial_hasIdealFormanekQuotient`,
  `Module.exists_nontrivial_not_hasPrincipalFormanekQuotient`:
  boundary sharpness witnesses and nontrivial positive/negative Formanek quotient witnesses.

## References

* Magdalena Jankowska, Lukasz Matysiak, *A polynomial composites and monoid domains as algebraic
  structures and their applications*, arXiv:2105.15145 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped Pointwise

/-! ### Shared `ℚ`-over-`ℤ` bimodule instances and non-finiteness -/

namespace Rat

/-- Right `ℤ`-module structure on `ℚ`, agreeing with left `ℤ`-scalar multiplication. -/
instance instModuleIntOpposite : Module ℤᵐᵒᵖ ℚ where
  smul r q := r.unop • q
  one_smul q := one_smul ℤ q
  mul_smul r s q := by
    change (s.unop * r.unop) • q = r.unop • s.unop • q
    rw [mul_comm, mul_smul]
  smul_zero r := smul_zero r.unop
  smul_add r x y := smul_add r.unop x y
  add_smul r s q := add_smul r.unop s.unop q
  zero_smul q := zero_smul ℤ q

/-- Centrality of the `ℤ`-action on `ℚ`, making `ℚ` a symmetric `(ℤ, ℤ)`-bimodule and compatible
with left/right `ℚ`-actions. -/
instance instIsCentralScalarInt : IsCentralScalar ℤ ℚ where
  op_smul_eq_smul _ _ := rfl

/-- The rational numbers `ℚ` are not finitely generated as a `ℤ`-module: any finitely generated
`ℤ`-submodule of `ℚ` has denominators bounded by the product of the generators' denominators. -/
theorem not_module_finite_int : ¬ Module.Finite ℤ ℚ := by
  intro hfin
  obtain ⟨s, hs⟩ := hfin.fg_top
  set D : ℕ := s.prod fun q ↦ q.den with hD_def
  have hD_ne_zero : D ≠ 0 := by
    rw [hD_def]
    exact Finset.prod_ne_zero_iff.mpr fun q _ ↦ q.den_pos.ne'
  have hmem : ((2 * D : ℕ) : ℚ)⁻¹ ∈ (⊤ : Submodule ℤ ℚ) := Submodule.mem_top
  rw [← hs] at hmem
  have hint : ∀ x ∈ Submodule.span ℤ (s : Set ℚ), ∃ z : ℤ, (D : ℚ) * x = z := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro q hq
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun r ↦ r.den) hq
      refine ⟨q.num * k, ?_⟩
      have hqd : (q.den : ℚ) * q = q.num := by rw [mul_comm, Rat.mul_den_eq_num]
      have hD_eq : (D : ℚ) = (q.den : ℚ) * (k : ℚ) := by rw [hD_def, hk, Nat.cast_mul]
      calc
        (D : ℚ) * q = (k : ℚ) * ((q.den : ℚ) * q) := by rw [hD_eq]; ring
        _ = (k : ℚ) * (q.num : ℚ) := by rw [hqd]
        _ = ((q.num * k : ℤ) : ℚ) := by push_cast; ring
    · exact ⟨0, by simp⟩
    · rintro x y _ _ ⟨zx, hzx⟩ ⟨zy, hzy⟩
      exact ⟨zx + zy, by rw [mul_add, hzx, hzy, Int.cast_add]⟩
    · rintro c x _ ⟨zx, hzx⟩
      refine ⟨c * zx, ?_⟩
      rw [zsmul_eq_mul, ← mul_assoc, mul_comm (D : ℚ) (c : ℚ), mul_assoc, hzx, Int.cast_mul]
  obtain ⟨z, hz⟩ := hint _ hmem
  have htwo_q : 2 * (z : ℚ) = 1 := by
    calc
      2 * (z : ℚ) = 2 * ((D : ℚ) * ((2 * D : ℕ) : ℚ)⁻¹) := by rw [← hz]
      _ = ((2 * D : ℕ) : ℚ) * ((2 * D : ℕ) : ℚ)⁻¹ := by push_cast; ring
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have htwo_int : 2 * z = 1 := by exact_mod_cast htwo_q
  omega

/-- The rational numbers `ℚ` are not a Noetherian `ℤ`-module. -/
theorem not_isNoetherian_int : ¬ IsNoetherian ℤ ℚ :=
  fun _ ↦ not_module_finite_int inferInstance

end Rat

/-! ### Formanek quotient conditions and tuple evaluation -/

section FormanekQuotientDefs

/-- An `R`-module `M` over a commutative ring `R` satisfies the *principal Formanek quotient
condition* if for every nonzero scalar `a ∈ R \ {0}`, the quotient `R`-module `M / a M` is
Noetherian over `R`. -/
def Module.HasPrincipalFormanekQuotient (R M : Type*) [CommRing R] [AddCommGroup M]
    [Module R M] : Prop :=
  ∀ a : R, a ≠ 0 → IsNoetherian R (M ⧸ (a • (⊤ : Submodule R M)))

/-- Definitional unfolding of `Module.HasPrincipalFormanekQuotient`. -/
theorem Module.hasPrincipalFormanekQuotient_def (R M : Type*) [CommRing R] [AddCommGroup M]
    [Module R M] :
    Module.HasPrincipalFormanekQuotient R M ↔
      ∀ a : R, a ≠ 0 → IsNoetherian R (M ⧸ (a • (⊤ : Submodule R M))) :=
  Iff.rfl

/-- Equivalence characterization of `Module.HasPrincipalFormanekQuotient`: `M / a M` is Noetherian
over `R` for every nonzero scalar `a : R`. -/
@[grind =]
theorem Module.hasPrincipalFormanekQuotient_iff {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] :
    Module.HasPrincipalFormanekQuotient R M ↔
      ∀ a : R, a ≠ 0 → IsNoetherian R (M ⧸ (a • (⊤ : Submodule R M))) :=
  Iff.rfl

/-- An `R`-module `M` over a commutative ring `R` satisfies the *ideal Formanek quotient condition*
if for every nonzero ideal `I ⊆ R` (`I ≠ ⊥`), the quotient `R`-module `M / I M` is Noetherian over
`R`. -/
def Module.HasIdealFormanekQuotient (R M : Type*) [CommRing R] [AddCommGroup M]
    [Module R M] : Prop :=
  ∀ I : Ideal R, I ≠ ⊥ → IsNoetherian R (M ⧸ (I • (⊤ : Submodule R M)))

/-- Definitional unfolding of `Module.HasIdealFormanekQuotient`. -/
theorem Module.hasIdealFormanekQuotient_def (R M : Type*) [CommRing R] [AddCommGroup M]
    [Module R M] :
    Module.HasIdealFormanekQuotient R M ↔
      ∀ I : Ideal R, I ≠ ⊥ → IsNoetherian R (M ⧸ (I • (⊤ : Submodule R M))) :=
  Iff.rfl

/-- Equivalence characterization of `Module.HasIdealFormanekQuotient`: `M / I M` is Noetherian over
`R` for every nonzero ideal `I : Ideal R`. -/
@[grind =]
theorem Module.hasIdealFormanekQuotient_iff {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] :
    Module.HasIdealFormanekQuotient R M ↔
      ∀ I : Ideal R, I ≠ ⊥ → IsNoetherian R (M ⧸ (I • (⊤ : Submodule R M))) :=
  Iff.rfl

/-- Transport of `Module.HasPrincipalFormanekQuotient` across an `R`-linear equivalence. -/
theorem LinearEquiv.hasPrincipalFormanekQuotient_iff {R M M' : Type*} [CommRing R]
    [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M'] (e : M ≃ₗ[R] M') :
    Module.HasPrincipalFormanekQuotient R M ↔ Module.HasPrincipalFormanekQuotient R M' := by
  refine ⟨fun h a ha ↦ ?_, fun h a ha ↦ ?_⟩
  · have hmap : (a • (⊤ : Submodule R M)).map (e : M →ₗ[R] M') = a • (⊤ : Submodule R M') := by
      rw [Submodule.map_pointwise_smul, Submodule.map_top, e.range]
    exact (Submodule.Quotient.equiv _ _ e hmap).isNoetherian_iff.mp (h a ha)
  · have hmap : (a • (⊤ : Submodule R M')).map (e.symm : M' →ₗ[R] M) =
        a • (⊤ : Submodule R M) := by
      rw [Submodule.map_pointwise_smul, Submodule.map_top, e.symm.range]
    exact (Submodule.Quotient.equiv _ _ e.symm hmap).isNoetherian_iff.mp (h a ha)

/-- Transport of `Module.HasIdealFormanekQuotient` across an `R`-linear equivalence. -/
theorem LinearEquiv.hasIdealFormanekQuotient_iff {R M M' : Type*} [CommRing R]
    [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M'] (e : M ≃ₗ[R] M') :
    Module.HasIdealFormanekQuotient R M ↔ Module.HasIdealFormanekQuotient R M' := by
  refine ⟨fun h I hI ↦ ?_, fun h I hI ↦ ?_⟩
  · have hmap : (I • (⊤ : Submodule R M)).map (e : M →ₗ[R] M') = I • (⊤ : Submodule R M') := by
      rw [Submodule.map_smul'', Submodule.map_top, e.range]
    exact (Submodule.Quotient.equiv _ _ e hmap).isNoetherian_iff.mp (h I hI)
  · have hmap : (I • (⊤ : Submodule R M')).map (e.symm : M' →ₗ[R] M) =
        I • (⊤ : Submodule R M) := by
      rw [Submodule.map_smul'', Submodule.map_top, e.symm.range]
    exact (Submodule.Quotient.equiv _ _ e.symm hmap).isNoetherian_iff.mp (h I hI)

/-- Every module satisfying the ideal Formanek quotient condition satisfies the principal Formanek
quotient condition, since `(Ideal.span {a}) • ⊤ = a • ⊤` and `Ideal.span {a} ≠ ⊥` for `a ≠ 0`. -/
theorem Module.HasIdealFormanekQuotient.hasPrincipalFormanekQuotient {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (h : Module.HasIdealFormanekQuotient R M) :
    Module.HasPrincipalFormanekQuotient R M := by
  intro a ha
  have hI : IsNoetherian R (M ⧸ ((Ideal.span {a} : Ideal R) • (⊤ : Submodule R M))) :=
    h (Ideal.span {a}) (by simp [ha])
  rwa [Submodule.ideal_span_singleton_smul] at hI

/-- Every Noetherian `R`-module satisfies the ideal Formanek quotient condition. -/
theorem Module.hasIdealFormanekQuotient_of_isNoetherian {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [IsNoetherian R M] :
    Module.HasIdealFormanekQuotient R M :=
  fun I _ ↦ isNoetherian_quotient (I • (⊤ : Submodule R M))

/-- Every Noetherian `R`-module satisfies the principal Formanek quotient condition. -/
theorem Module.hasPrincipalFormanekQuotient_of_isNoetherian {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [IsNoetherian R M] :
    Module.HasPrincipalFormanekQuotient R M :=
  Module.hasIdealFormanekQuotient_of_isNoetherian.hasPrincipalFormanekQuotient

end FormanekQuotientDefs

section TupleEval

/-- For a commutative semiring `R`, an `R`-module `M`, and an indexed family `x : ι → M`, the
*tuple evaluation map* `LinearMap.tupleEval R x : R →ₗ[R] (ι → M)` sends `r ↦ fun i ↦ r • x i`. -/
def LinearMap.tupleEval (R : Type*) {M ι : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] (x : ι → M) : R →ₗ[R] (ι → M) where
  toFun r i := r • x i
  map_add' r s := by ext i; exact add_smul r s (x i)
  map_smul' r s := by ext i; exact mul_smul r s (x i)

/-- Definitional characterization of `LinearMap.tupleEval` on functions. -/
theorem LinearMap.tupleEval_def (R : Type*) {M ι : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] (x : ι → M) :
    ⇑(LinearMap.tupleEval R x) = fun r i ↦ r • x i :=
  rfl

/-- Applying `LinearMap.tupleEval R x` to `r` yields the tuple `fun i ↦ r • x i`. -/
@[simp, grind =]
theorem LinearMap.tupleEval_apply {R M ι : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] (x : ι → M) (r : R) :
    LinearMap.tupleEval R x r = fun i ↦ r • x i :=
  rfl

/-- The `i`-th coordinate of `LinearMap.tupleEval R x r` is `r • x i`. -/
@[simp, grind =]
theorem LinearMap.tupleEval_apply_apply {R M ι : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] (x : ι → M) (r : R) (i : ι) :
    LinearMap.tupleEval R x r i = r • x i :=
  rfl

/-- If an indexed family `x : ι → M` spans `M` over a commutative semiring `R`, then the kernel of
`LinearMap.tupleEval R x` equals `Module.annihilator R M`. -/
theorem LinearMap.ker_tupleEval_of_span_range_eq_top {R M ι : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] {x : ι → M}
    (hx : Submodule.span R (Set.range x) = ⊤) :
    LinearMap.ker (LinearMap.tupleEval R x) = Module.annihilator R M := by
  ext r
  rw [LinearMap.mem_ker, Module.mem_annihilator, funext_iff]
  simp only [LinearMap.tupleEval_apply_apply, Pi.zero_apply]
  refine ⟨fun hr m ↦ ?_, fun hm i ↦ hm (x i)⟩
  have hm : m ∈ Submodule.span R (Set.range x) := hx ▸ Submodule.mem_top
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨i, rfl⟩
    exact hr i
  · exact smul_zero r
  · intro u v _ _ hu hv
    rw [smul_add, hu, hv, add_zero]
  · intro c u _ hu
    rw [smul_comm, hu, smul_zero]

end TupleEval

/-! ### Tuple annihilator embedding and maximal submodules with faithful quotient -/

section FormanekZorn

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- If `x : ι → M` spans `M` over a commutative ring `R`, then `LinearMap.tupleEval R x` is
injective if and only if `M` is a faithful `R`-module. -/
theorem LinearMap.injective_tupleEval_iff_faithfulSMul {ι : Type*} {x : ι → M}
    (hx : Submodule.span R (Set.range x) = ⊤) :
    Function.Injective (LinearMap.tupleEval R x) ↔ FaithfulSMul R M := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_tupleEval_of_span_range_eq_top hx,
    Module.annihilator_eq_bot]

/-- Over a commutative ring `R`, if `M` is a faithful Noetherian `R`-module, then `R` embeds
`R`-linearly into a finite product of copies of `M` via tuple evaluation on a finite generating set,
and hence `R` is a Noetherian ring. -/
theorem isNoetherianRing_of_isNoetherian_of_faithfulSMul [IsNoetherian R M]
    [FaithfulSMul R M] : IsNoetherianRing R := by
  obtain ⟨s, hs⟩ := (inferInstance : Module.Finite R M).fg_top
  let x : s → M := Subtype.val
  have hx : Submodule.span R (Set.range x) = ⊤ := by simpa [x] using hs
  exact isNoetherian_of_injective (LinearMap.tupleEval R x)
    ((LinearMap.injective_tupleEval_iff_faithfulSMul hx).mpr inferInstance)

/-- For any `R`-submodule `N` of an `R`-module `M`, the annihilator of the quotient module `M ⧸ N`
equals the full-module colon ideal `N.colon Set.univ`. -/
theorem Submodule.annihilator_quotient_eq_colon_univ (N : Submodule R M) :
    Module.annihilator R (M ⧸ N) = N.colon Set.univ := by
  ext r
  rw [Module.mem_annihilator, Submodule.mem_colon_univ_iff]
  refine ⟨fun h m ↦ ?_, fun h q ↦ ?_⟩
  · exact (Submodule.Quotient.mk_eq_zero N).mp (h (Submodule.Quotient.mk m))
  · obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective N q
    exact (Submodule.Quotient.mk_eq_zero N).mpr (h m)

/-- For any `R`-submodule `N` of an `R`-module `M` over a commutative ring `R`, the quotient
`M ⧸ N` is a faithful `R`-module if and only if `(N :_R M) = ⊥`. -/
theorem Submodule.faithfulSMul_quotient_iff_colon_univ_eq_bot (N : Submodule R M) :
    FaithfulSMul R (M ⧸ N) ↔ N.colon Set.univ = ⊥ := by
  rw [← Module.annihilator_eq_bot, Submodule.annihilator_quotient_eq_colon_univ]

/-- In a finitely generated `R`-module `M`, the supremum (set-theoretic union) of any nonempty chain
of submodules with zero colon ideal `(N :_R M) = ⊥` again has zero colon ideal. -/
theorem Submodule.sSup_colon_univ_eq_bot_of_isChain [Module.Finite R M]
    {C : Set (Submodule R M)} (hC : IsChain (· ≤ ·) C) (hne : C.Nonempty)
    (hbot : ∀ N ∈ C, N.colon Set.univ = ⊥) :
    (sSup C).colon Set.univ = ⊥ := by
  obtain ⟨s, hs⟩ := (inferInstance : Module.Finite R M).fg_top
  rw [eq_bot_iff]
  intro r hr
  rw [Submodule.mem_colon_univ_iff] at hr
  have hmem : ∀ m : s, ∃ N : C, r • m.val ∈ N.val := by
    intro m
    have hrm : r • m.val ∈ sSup C := hr m.val
    rw [Submodule.mem_sSup_of_directed hne hC.directedOn] at hrm
    obtain ⟨N, hNC, hrmN⟩ := hrm
    exact ⟨⟨N, hNC⟩, hrmN⟩
  classical
  choose g hg using hmem
  have : Nonempty C := hne.to_subtype
  obtain ⟨Nmax, hNmax⟩ := hC.directed.finset_le (s.attach.image g)
  have hrNmax : r ∈ Nmax.val.colon Set.univ := by
    rw [Submodule.mem_colon_univ_iff]
    intro x
    have hx : x ∈ Submodule.span R (s : Set M) := hs ▸ Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro m hm
      have hgm_le : (g ⟨m, hm⟩).val ≤ Nmax.val :=
        hNmax (g ⟨m, hm⟩) (Finset.mem_image_of_mem g (Finset.mem_attach _ ⟨m, hm⟩))
      exact hgm_le (hg ⟨m, hm⟩)
    · rw [smul_zero]
      exact zero_mem _
    · intro u v _ _ hu hv
      rw [smul_add]
      exact add_mem hu hv
    · intro c u _ hu
      rw [smul_comm]
      exact Submodule.smul_mem _ c hu
  rw [hbot Nmax.val Nmax.property] at hrNmax
  exact hrNmax

/-- By Zorn's lemma, every finitely generated faithful `R`-module `M` possesses a submodule `N₀`
maximal among submodules satisfying `N.colon Set.univ = ⊥` (equivalently, `FaithfulSMul R (M ⧸ N)`).
-/
theorem Submodule.exists_maximal_colon_univ_eq_bot [Module.Finite R M] [FaithfulSMul R M] :
    ∃ N₀ : Submodule R M, Maximal (fun N : Submodule R M ↦ N.colon Set.univ = ⊥) N₀ := by
  have hbot0 : (⊥ : Submodule R M).colon Set.univ = ⊥ := by
    rw [← Submodule.annihilator_quotient_eq_colon_univ]
    have e : (M ⧸ (⊥ : Submodule R M)) ≃ₗ[R] M := Submodule.quotEquivOfEqBot _ rfl
    rw [e.annihilator_eq]
    exact Module.annihilator_eq_bot.mpr inferInstance
  obtain ⟨N₀, _, hN₀⟩ := zorn_le_nonempty₀ {N : Submodule R M | N.colon Set.univ = ⊥}
    (fun C hC_sub hC_chain N hNC ↦
      ⟨sSup C, Submodule.sSup_colon_univ_eq_bot_of_isChain hC_chain ⟨N, hNC⟩ hC_sub,
        fun _ ↦ le_sSup⟩)
    ⊥ hbot0
  exact ⟨N₀, hN₀⟩

/-- If `N₀` is maximal among submodules of `M` with `N.colon Set.univ = ⊥`, then `M ⧸ N₀` is a
faithful `R`-module. -/
theorem Submodule.faithfulSMul_quotient_of_maximal_colon_univ_eq_bot {N₀ : Submodule R M}
    (hN₀ : Maximal (fun N : Submodule R M ↦ N.colon Set.univ = ⊥) N₀) :
    FaithfulSMul R (M ⧸ N₀) :=
  (Submodule.faithfulSMul_quotient_iff_colon_univ_eq_bot N₀).mpr hN₀.prop

/-- If `M` is finitely generated over `R` and `N₀` is maximal among submodules with
`N.colon Set.univ = ⊥`, then `M ⧸ N₀` is finitely generated over `R`. -/
theorem Submodule.finite_and_faithfulSMul_quotient_of_maximal_colon_univ_eq_bot
    [Module.Finite R M] {N₀ : Submodule R M}
    (hN₀ : Maximal (fun N : Submodule R M ↦ N.colon Set.univ = ⊥) N₀) :
    Module.Finite R (M ⧸ N₀) ∧ FaithfulSMul R (M ⧸ N₀) :=
  ⟨Module.Finite.of_surjective N₀.mkQ N₀.mkQ_surjective,
    Submodule.faithfulSMul_quotient_of_maximal_colon_univ_eq_bot hN₀⟩

/-- If `N₀` is maximal among submodules of `M` with `N.colon Set.univ = ⊥`, then every nonzero
submodule `K` of `M ⧸ N₀` has nonzero colon ideal `(K :_R (M ⧸ N₀)) ≠ ⊥`. -/
theorem Submodule.colon_univ_ne_bot_of_maximal_colon_univ_eq_bot {N₀ : Submodule R M}
    (hN₀ : Maximal (fun N : Submodule R M ↦ N.colon Set.univ = ⊥) N₀)
    {K : Submodule R (M ⧸ N₀)} (hK : K ≠ ⊥) :
    K.colon Set.univ ≠ ⊥ := by
  have hlt : N₀ < K.comap N₀.mkQ := by
    refine lt_of_le_of_ne (Submodule.le_comap_mkQ N₀ K) fun heq ↦ hK ?_
    have hle : K ≤ LinearMap.range N₀.mkQ := N₀.range_mkQ.symm ▸ le_top
    rw [← Submodule.map_comap_eq_self hle, ← heq, Submodule.mkQ_map_self]
  have hcol_ne : (K.comap N₀.mkQ).colon Set.univ ≠ ⊥ := hN₀.not_prop_of_gt hlt
  rwa [Submodule.colon_univ_comap_mkQ] at hcol_ne

/-- If `N₀` is maximal among submodules of `M` with `N.colon Set.univ = ⊥`, then every nonzero
submodule `K` of `M ⧸ N₀` contains a nonzero scalar multiple `a • ⊤` (`a ≠ 0`) of `M ⧸ N₀`. -/
theorem Submodule.exists_ne_zero_smul_top_le_of_maximal_colon_univ_eq_bot {N₀ : Submodule R M}
    (hN₀ : Maximal (fun N : Submodule R M ↦ N.colon Set.univ = ⊥) N₀)
    {K : Submodule R (M ⧸ N₀)} (hK : K ≠ ⊥) :
    ∃ a : R, a ≠ 0 ∧ a • (⊤ : Submodule R (M ⧸ N₀)) ≤ K := by
  have hcol : K.colon Set.univ ≠ ⊥ :=
    Submodule.colon_univ_ne_bot_of_maximal_colon_univ_eq_bot hN₀ hK
  obtain ⟨a, ha_mem, ha_ne⟩ := (Submodule.ne_bot_iff _).mp hcol
  refine ⟨a, ha_ne, ?_⟩
  rintro _ ⟨q, -, rfl⟩
  exact Submodule.mem_colon_univ_iff.mp ha_mem q

end FormanekZorn

/-! ### Formanek's faithful-module theorem -/

section FormanekTheorem

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Finite R M] [FaithfulSMul R M]

/-- **Formanek's Theorem** (core implication): if `M` is a finitely generated faithful `R`-module
over a commutative ring `R` such that `M / a M` is Noetherian over `R` for every nonzero `a ∈ R`,
then `M` is a Noetherian `R`-module (and `R` is a Noetherian ring). -/
theorem Module.isNoetherian_of_hasPrincipalFormanekQuotient
    (hM : Module.HasPrincipalFormanekQuotient R M) :
    IsNoetherian R M := by
  obtain ⟨N₀, hN₀⟩ := Submodule.exists_maximal_colon_univ_eq_bot (R := R) (M := M)
  have hfaith_bar : FaithfulSMul R (M ⧸ N₀) :=
    Submodule.faithfulSMul_quotient_of_maximal_colon_univ_eq_bot hN₀
  have hfin_bar : Module.Finite R (M ⧸ N₀) :=
    (Submodule.finite_and_faithfulSMul_quotient_of_maximal_colon_univ_eq_bot hN₀).1
  have hnoeth_bar : IsNoetherian R (M ⧸ N₀) := by
    rw [isNoetherian_def]
    intro K
    by_cases hK : K = ⊥
    · rw [hK]
      exact Submodule.fg_bot
    · obtain ⟨a, ha_ne, haK⟩ :=
        Submodule.exists_ne_zero_smul_top_le_of_maximal_colon_univ_eq_bot hN₀ hK
      let A : Submodule R (M ⧸ N₀) := a • (⊤ : Submodule R (M ⧸ N₀))
      have hA_fg : A.FG := by
        have hmap : A = (⊤ : Submodule R (M ⧸ N₀)).map (LinearMap.lsmul R (M ⧸ N₀) a) := rfl
        rw [hmap]
        exact hfin_bar.fg_top.map _
      have hMa : IsNoetherian R (M ⧸ (a • (⊤ : Submodule R M))) := hM a ha_ne
      have hsup_noeth : IsNoetherian R (M ⧸ (N₀ ⊔ a • (⊤ : Submodule R M))) :=
        isNoetherian_of_surjective (Submodule.factor le_sup_right)
          (LinearMap.range_eq_top.mpr (Submodule.factor_surjective le_sup_right))
      have hmap_a : (a • (⊤ : Submodule R M)).map N₀.mkQ = A := by
        rw [Submodule.map_pointwise_smul, Submodule.map_top, Submodule.range_mkQ]
      have e_quot : ((M ⧸ N₀) ⧸ A) ≃ₗ[R] M ⧸ (N₀ ⊔ a • (⊤ : Submodule R M)) :=
        (Submodule.quotEquivOfEq _ _ hmap_a.symm).trans
          (Submodule.quotientQuotientEquivQuotientSup N₀ (a • (⊤ : Submodule R M)))
      have hquot_bar : IsNoetherian R ((M ⧸ N₀) ⧸ A) :=
        e_quot.isNoetherian_iff.mpr hsup_noeth
      have hKA_fg : (K.map A.mkQ).FG := hquot_bar.noetherian (K.map A.mkQ)
      have hker_fg : (K ⊓ LinearMap.ker A.mkQ).FG := by
        rwa [Submodule.ker_mkQ, inf_eq_right.mpr haK]
      exact Submodule.fg_of_fg_map_of_fg_inf_ker A.mkQ hKA_fg hker_fg
  have hR : IsNoetherianRing R :=
    isNoetherianRing_of_isNoetherian_of_faithfulSMul (R := R) (M := M ⧸ N₀)
  exact inferInstance

/-- For a finitely generated faithful `R`-module `M` over a commutative ring `R`, `M` satisfies the
principal Formanek quotient condition if and only if `M` is a Noetherian `R`-module. -/
theorem Module.hasPrincipalFormanekQuotient_iff_isNoetherian :
    Module.HasPrincipalFormanekQuotient R M ↔ IsNoetherian R M :=
  ⟨Module.isNoetherian_of_hasPrincipalFormanekQuotient,
    fun _ ↦ Module.hasPrincipalFormanekQuotient_of_isNoetherian⟩

/-- For a finitely generated faithful `R`-module `M` over a commutative ring `R`, `M` satisfies the
ideal Formanek quotient condition if and only if `M` is a Noetherian `R`-module. -/
theorem Module.hasIdealFormanekQuotient_iff_isNoetherian :
    Module.HasIdealFormanekQuotient R M ↔ IsNoetherian R M :=
  ⟨fun h ↦ Module.isNoetherian_of_hasPrincipalFormanekQuotient h.hasPrincipalFormanekQuotient,
    fun _ ↦ Module.hasIdealFormanekQuotient_of_isNoetherian⟩

/-- For a finitely generated faithful `R`-module `M` over a commutative ring `R`, `M` is a
Noetherian `R`-module if and only if `R` is a Noetherian ring. -/
theorem Module.isNoetherian_iff_isNoetherianRing :
    IsNoetherian R M ↔ IsNoetherianRing R :=
  ⟨fun _ ↦ isNoetherianRing_of_isNoetherian_of_faithfulSMul (R := R) (M := M),
    fun _ ↦ inferInstance⟩

/-- For a finitely generated faithful `R`-module `M` over a commutative ring `R`, `M` satisfies the
principal Formanek quotient condition if and only if `R` is a Noetherian ring. -/
theorem Module.hasPrincipalFormanekQuotient_iff_isNoetherianRing :
    Module.HasPrincipalFormanekQuotient R M ↔ IsNoetherianRing R :=
  Module.hasPrincipalFormanekQuotient_iff_isNoetherian.trans
    Module.isNoetherian_iff_isNoetherianRing

/-- For a finitely generated faithful `R`-module `M` over a commutative ring `R`, `M` satisfies the
ideal Formanek quotient condition if and only if `R` is a Noetherian ring. -/
theorem Module.hasIdealFormanekQuotient_iff_isNoetherianRing :
    Module.HasIdealFormanekQuotient R M ↔ IsNoetherianRing R :=
  Module.hasIdealFormanekQuotient_iff_isNoetherian.trans
    Module.isNoetherian_iff_isNoetherianRing

variable (R M) in
/-- **Formanek's Faithful-Module Theorem** (four-way `List.TFAE` equivalence): for a finitely
generated faithful module `M` over a commutative ring `R`, the principal Formanek quotient
condition, the ideal Formanek quotient condition, Noetherianity of `M` over `R`, and Noetherianity
of the ring `R` are all equivalent. -/
theorem Module.formanek_tfae :
    List.TFAE [Module.HasPrincipalFormanekQuotient R M,
      Module.HasIdealFormanekQuotient R M,
      IsNoetherian R M,
      IsNoetherianRing R] := by
  tfae_have 4 → 3 := fun _ ↦ inferInstance
  tfae_have 3 → 2 := fun _ ↦ Module.hasIdealFormanekQuotient_of_isNoetherian
  tfae_have 2 → 1 := Module.HasIdealFormanekQuotient.hasPrincipalFormanekQuotient
  tfae_have 1 → 4 := fun h ↦ Module.hasPrincipalFormanekQuotient_iff_isNoetherianRing.mp h
  tfae_finish

end FormanekTheorem

/-! ### Eakin--Nagata--Eisenbud central descent along module-finite algebras -/

section EakinNagataEisenbud

private lemma ideal_smul_top_eq_restrictScalars_map {R S : Type*} [CommRing R] [Ring S]
    [Algebra R S] (b : Ideal R) :
    b • (⊤ : Submodule R S) = (Ideal.map (algebraMap R S) b).restrictScalars R := by
  refine le_antisymm ?_ ?_
  · refine Submodule.smul_le.mpr fun r hr s _ ↦ ?_
    rw [Submodule.restrictScalars_mem, Algebra.smul_def, Algebra.commutes]
    exact Submodule.smul_mem _ s (Ideal.mem_map_of_mem (algebraMap R S) hr)
  · intro x hx
    rw [Submodule.restrictScalars_mem] at hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨r, hr, rfl⟩
      rw [← mul_one (algebraMap R S r), ← Algebra.smul_def]
      exact Submodule.smul_mem_smul hr Submodule.mem_top
    · exact zero_mem _
    · exact fun _ _ _ _ ↦ add_mem
    · intro s y _ hy
      refine Submodule.smul_induction_on hy ?_ ?_
      · intro r hr t _
        change s * (r • t) ∈ b • (⊤ : Submodule R S)
        rw [mul_smul_comm]
        exact Submodule.smul_mem_smul hr Submodule.mem_top
      · intro u v hu hv
        change s * (u + v) ∈ b • (⊤ : Submodule R S)
        rw [mul_add]
        exact add_mem hu hv

private lemma ker_algebraMap_eq_annihilator {R S : Type*} [CommRing R] [Ring S] [Algebra R S] :
    RingHom.ker (algebraMap R S) = Module.annihilator R S := by
  ext r
  rw [RingHom.mem_ker, Module.mem_annihilator]
  refine ⟨fun hr s ↦ by rw [Algebra.smul_def, hr, zero_mul], fun h ↦ ?_⟩
  simpa [Algebra.smul_def] using h 1

private lemma faithfulSMul_quotientAnnihilator {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] :
    let _ : Module (R ⧸ Module.annihilator R M) M := Module.quotientAnnihilator
    FaithfulSMul (R ⧸ Module.annihilator R M) M := by
  let _ : Module (R ⧸ Module.annihilator R M) M := Module.quotientAnnihilator
  rw [← Module.annihilator_eq_bot, eq_bot_iff]
  intro q hq
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem, Module.mem_annihilator]
  exact fun m ↦ Module.mem_annihilator.mp hq m

section AssocAlgebra

variable {R S : Type*} [CommRing R] [Ring S] [Algebra R S] [Module.Finite R S]

/-- **Eakin--Nagata--Eisenbud Theorem** (left Noetherian module descent): if `S` is a left
Noetherian associative unital `R`-algebra over a commutative ring `R` and `S` is finitely generated
as an `R`-module, then `S` is a Noetherian `R`-module. -/
theorem Algebra.isNoetherian_of_isNoetherianRing [IsNoetherianRing S] :
    IsNoetherian R S := by
  by_contra hnot
  let G : Set (Ideal S) :=
    {J | ∃ b : Ideal R, J = Ideal.map (algebraMap R S) b ∧
      ¬ IsNoetherian R (S ⧸ J.restrictScalars R)}
  have hbot_mem : (⊥ : Ideal S) ∈ G := by
    refine ⟨⊥, by simp, fun hnoeth ↦ hnot ?_⟩
    exact (Submodule.quotEquivOfEqBot _ rfl).isNoetherian_iff.mp hnoeth
  obtain ⟨J₀, hJ₀G, hJ₀max⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian S S) G ⟨⊥, hbot_mem⟩
  obtain ⟨b₀, rfl, hb₀_not⟩ := hJ₀G
  set J₀R : Submodule R S := (Ideal.map (algebraMap R S) b₀).restrictScalars R
  set M : Type _ := S ⧸ J₀R
  have htor : Module.IsTorsionBySet R M (Module.annihilator R M) :=
    Module.isTorsionBySet_annihilator R M
  let _ : Module (R ⧸ Module.annihilator R M) M := htor.module
  let _ : IsScalarTower R (R ⧸ Module.annihilator R M) M := htor.isScalarTower
  have hM_fin : Module.Finite (R ⧸ Module.annihilator R M) M :=
    Module.Finite.of_restrictScalars_finite R _ M
  have hM_faith : FaithfulSMul (R ⧸ Module.annihilator R M) M :=
    faithfulSMul_quotientAnnihilator
  have hM_ideal : Module.HasIdealFormanekQuotient (R ⧸ Module.annihilator R M) M := by
    intro Ibar hIbar
    set c : Ideal R := Ibar.comap (Ideal.Quotient.mk (Module.annihilator R M))
    have hc_not_le : ¬ c ≤ J₀R.colon Set.univ := by
      intro hle
      apply hIbar
      rw [eq_bot_iff]
      intro q hq
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem,
        Submodule.annihilator_quotient_eq_colon_univ]
      exact hle hq
    obtain ⟨r₀, hr₀c, hr₀_not⟩ := Set.not_subset.mp hc_not_le
    rw [SetLike.mem_coe, Submodule.mem_colon_univ_iff] at hr₀_not
    push Not at hr₀_not
    obtain ⟨s₀, hs₀⟩ := hr₀_not
    have hlt : Ideal.map (algebraMap R S) b₀ < Ideal.map (algebraMap R S) (b₀ ⊔ c) := by
      refine lt_of_le_of_ne (Ideal.map_mono le_sup_left) fun heq ↦ hs₀ ?_
      have hmem : r₀ • s₀ ∈ (b₀ ⊔ c) • (⊤ : Submodule R S) :=
        Submodule.smul_mem_smul (Submodule.mem_sup_right hr₀c) Submodule.mem_top
      rw [ideal_smul_top_eq_restrictScalars_map, ← heq] at hmem
      exact hmem
    have hquot_noeth :
        IsNoetherian R (S ⧸ (Ideal.map (algebraMap R S) (b₀ ⊔ c)).restrictScalars R) := by
      by_contra hnot_bc
      exact hJ₀max (Ideal.map (algebraMap R S) (b₀ ⊔ c)) ⟨b₀ ⊔ c, rfl, hnot_bc⟩ hlt
    have hsup_eq :
        (Ideal.map (algebraMap R S) (b₀ ⊔ c)).restrictScalars R =
          J₀R ⊔ c • (⊤ : Submodule R S) := by
      rw [← ideal_smul_top_eq_restrictScalars_map, Submodule.sup_smul,
        ideal_smul_top_eq_restrictScalars_map]
    have hquot_sup : IsNoetherian R (S ⧸ (J₀R ⊔ c • (⊤ : Submodule R S))) := by
      rwa [← hsup_eq]
    have hmap_mkQ : (c • (⊤ : Submodule R S)).map J₀R.mkQ = c • (⊤ : Submodule R M) := by
      rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
    have eR : (M ⧸ (c • (⊤ : Submodule R M))) ≃ₗ[R] S ⧸ (J₀R ⊔ c • (⊤ : Submodule R S)) :=
      (Submodule.quotEquivOfEq _ _ hmap_mkQ.symm).trans
        (Submodule.quotientQuotientEquivQuotientSup J₀R (c • (⊤ : Submodule R S)))
    have hMc_noeth : IsNoetherian R (M ⧸ (c • (⊤ : Submodule R M))) :=
      eR.isNoetherian_iff.mpr hquot_sup
    have hle_comap : c • (⊤ : Submodule R M) ≤
        (Ibar • (⊤ : Submodule (R ⧸ Module.annihilator R M) M)).comap htor.semilinearMap := by
      refine Submodule.smul_le.mpr fun r hr m _ ↦ ?_
      rw [Submodule.mem_comap]
      change (Ideal.Quotient.mk (Module.annihilator R M) r) • m ∈
        Ibar • (⊤ : Submodule (R ⧸ Module.annihilator R M) M)
      exact Submodule.smul_mem_smul hr Submodule.mem_top
    let f : M ⧸ (c • (⊤ : Submodule R M)) →ₛₗ[Ideal.Quotient.mk (Module.annihilator R M)]
        M ⧸ (Ibar • (⊤ : Submodule (R ⧸ Module.annihilator R M) M)) :=
      Submodule.mapQ _ _ htor.semilinearMap hle_comap
    have hsurj : LinearMap.range f = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro q
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact ⟨Submodule.Quotient.mk m, rfl⟩
    exact isNoetherian_of_surjective f hsurj
  have hM_noeth_bar : IsNoetherian (R ⧸ Module.annihilator R M) M :=
    Module.hasIdealFormanekQuotient_iff_isNoetherian.mp hM_ideal
  have hM_noeth : IsNoetherian R M :=
    (htor.semilinearMap.isNoetherian_iff_of_bijective Function.bijective_id).mpr hM_noeth_bar
  exact hb₀_not hM_noeth

/-- If `S` is a left Noetherian associative unital `R`-algebra finitely generated as an `R`-module,
then `R ⧸ RingHom.ker (algebraMap R S)` is a Noetherian ring. -/
theorem Algebra.isNoetherianRing_quotient_ker_of_isNoetherianRing [IsNoetherianRing S] :
    IsNoetherianRing (R ⧸ RingHom.ker (algebraMap R S)) := by
  have hnoeth_RS : IsNoetherian R S := Algebra.isNoetherian_of_isNoetherianRing (R := R) (S := S)
  have htor : Module.IsTorsionBySet R S (Module.annihilator R S) :=
    Module.isTorsionBySet_annihilator R S
  let _ : Module (R ⧸ Module.annihilator R S) S := htor.module
  have _ : IsNoetherian (R ⧸ Module.annihilator R S) S :=
    (htor.semilinearMap.isNoetherian_iff_of_bijective Function.bijective_id).mp hnoeth_RS
  have _ : FaithfulSMul (R ⧸ Module.annihilator R S) S := faithfulSMul_quotientAnnihilator
  have _ : IsNoetherianRing (R ⧸ Module.annihilator R S) :=
    isNoetherianRing_of_isNoetherian_of_faithfulSMul (R := R ⧸ Module.annihilator R S) (M := S)
  exact isNoetherianRing_of_ringEquiv _
    (Ideal.quotEquivOfEq (ker_algebraMap_eq_annihilator (R := R) (S := S)).symm)

/-- **Eakin--Nagata--Eisenbud Theorem** (right Noetherian module descent): if `S` is a right
Noetherian (`IsNoetherianRing Sᵐᵒᵖ`) associative unital `R`-algebra over a commutative ring `R` and
`S` is finitely generated as an `R`-module, then `S` is a Noetherian `R`-module. -/
theorem Algebra.isNoetherian_of_isNoetherianRing_mulOpposite [IsNoetherianRing Sᵐᵒᵖ] :
    IsNoetherian R S := by
  have _ : Module.Finite R Sᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv R)
  have hnoeth_op : IsNoetherian R Sᵐᵒᵖ :=
    Algebra.isNoetherian_of_isNoetherianRing (R := R) (S := Sᵐᵒᵖ)
  exact (MulOpposite.opLinearEquiv R).isNoetherian_iff.mpr hnoeth_op

/-- If `S` is a right Noetherian (`IsNoetherianRing Sᵐᵒᵖ`) associative unital `R`-algebra finitely
generated as an `R`-module, then `R ⧸ RingHom.ker (algebraMap R S)` is a Noetherian ring. -/
theorem Algebra.isNoetherianRing_quotient_ker_of_isNoetherianRing_mulOpposite
    [IsNoetherianRing Sᵐᵒᵖ] :
    IsNoetherianRing (R ⧸ RingHom.ker (algebraMap R S)) := by
  have _ : Module.Finite R Sᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv R)
  have hker : RingHom.ker (algebraMap R Sᵐᵒᵖ) = RingHom.ker (algebraMap R S) := by
    ext r; simp [RingHom.mem_ker]
  have _ : IsNoetherianRing (R ⧸ RingHom.ker (algebraMap R Sᵐᵒᵖ)) :=
    Algebra.isNoetherianRing_quotient_ker_of_isNoetherianRing (R := R) (S := Sᵐᵒᵖ)
  exact isNoetherianRing_of_ringEquiv _ (Ideal.quotEquivOfEq hker)

/-- When `S` is a left Noetherian module-finite `R`-algebra over a commutative ring `R`, any left
`S`-module `V` (with compatible `R`-module structure) is Noetherian over `R` if and only if `V` is
Noetherian over `S`. -/
theorem Algebra.isNoetherian_iff_of_finite [IsNoetherianRing S]
    {V : Type*} [AddCommGroup V] [Module R V] [Module S V] [IsScalarTower R S V] :
    IsNoetherian R V ↔ IsNoetherian S V := by
  refine ⟨fun hRV ↦ isNoetherian_of_tower R hRV, fun hSV ↦ ?_⟩
  have _ : IsNoetherian R S := Algebra.isNoetherian_of_isNoetherianRing (R := R) (S := S)
  obtain ⟨n, f, hf⟩ := (inferInstance : Module.Finite S V).exists_fin'
  exact isNoetherian_of_surjective (f.restrictScalars R) (LinearMap.range_eq_top.mpr hf)

/-- **Eakin--Nagata--Eisenbud Faithful Descent** (left Noetherian characterization): for a
module-finite faithful `R`-algebra `S` over a commutative ring `R`, `R` is a Noetherian ring if and
only if `S` is left Noetherian. -/
theorem Algebra.isNoetherianRing_iff_left_of_finite [FaithfulSMul R S] :
    IsNoetherianRing R ↔ IsNoetherianRing S := by
  refine ⟨fun _ ↦ IsNoetherianRing.of_finite R S, fun _ ↦ ?_⟩
  have _ : IsNoetherian R S := Algebra.isNoetherian_of_isNoetherianRing (R := R) (S := S)
  exact isNoetherianRing_of_isNoetherian_of_faithfulSMul (R := R) (M := S)

/-- Variant of `Algebra.isNoetherianRing_iff_left_of_finite` phrased via injectivity of
`algebraMap R S`. -/
theorem Algebra.isNoetherianRing_iff_left_of_finite_of_injective
    (hinj : Function.Injective (algebraMap R S)) :
    IsNoetherianRing R ↔ IsNoetherianRing S := by
  have _ : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hinj
  exact Algebra.isNoetherianRing_iff_left_of_finite (R := R) (S := S)

/-- **Eakin--Nagata--Eisenbud Faithful Descent** (right Noetherian characterization): for a
module-finite faithful `R`-algebra `S` over a commutative ring `R`, `R` is a Noetherian ring if and
only if `S` is right Noetherian (`IsNoetherianRing Sᵐᵒᵖ`). -/
theorem Algebra.isNoetherianRing_iff_right_of_finite [FaithfulSMul R S] :
    IsNoetherianRing R ↔ IsNoetherianRing Sᵐᵒᵖ := by
  have _ : Module.Finite R Sᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv R)
  have _ : FaithfulSMul R Sᵐᵒᵖ := by
    rw [faithfulSMul_iff_algebraMap_injective]
    intro r₁ r₂ hr
    exact ((faithfulSMul_iff_algebraMap_injective R S).mp inferInstance)
      (MulOpposite.op_injective hr)
  exact Algebra.isNoetherianRing_iff_left_of_finite (R := R) (S := Sᵐᵒᵖ)

/-- Variant of `Algebra.isNoetherianRing_iff_right_of_finite` phrased via injectivity of
`algebraMap R S`. -/
theorem Algebra.isNoetherianRing_iff_right_of_finite_of_injective
    (hinj : Function.Injective (algebraMap R S)) :
    IsNoetherianRing R ↔ IsNoetherianRing Sᵐᵒᵖ := by
  have _ : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hinj
  exact Algebra.isNoetherianRing_iff_right_of_finite (R := R) (S := S)

variable (R S) in
/-- Three-way `List.TFAE` formulation of faithful Eakin--Nagata--Eisenbud descent: for a
module-finite faithful `R`-algebra `S` over a commutative ring `R`, `R` is Noetherian if and only
if `S` is left Noetherian, if and only if `S` is right Noetherian. -/
theorem Algebra.eakin_nagata_eisenbud_tfae [FaithfulSMul R S] :
    List.TFAE [IsNoetherianRing R, IsNoetherianRing S, IsNoetherianRing Sᵐᵒᵖ] := by
  tfae_have 1 ↔ 2 := Algebra.isNoetherianRing_iff_left_of_finite (R := R) (S := S)
  tfae_have 1 ↔ 3 := Algebra.isNoetherianRing_iff_right_of_finite (R := R) (S := S)
  tfae_finish

/-- Variant of `Algebra.eakin_nagata_eisenbud_tfae` phrased via injectivity of `algebraMap R S`. -/
theorem Algebra.eakin_nagata_eisenbud_tfae_of_injective
    (hinj : Function.Injective (algebraMap R S)) :
    List.TFAE [IsNoetherianRing R, IsNoetherianRing S, IsNoetherianRing Sᵐᵒᵖ] := by
  have _ : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hinj
  exact Algebra.eakin_nagata_eisenbud_tfae R S

end AssocAlgebra

section CommAlgebra

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Finite R S]

/-- Commutative **Eakin--Nagata Theorem**: for a module-finite faithful commutative `R`-algebra `S`,
`S` is a Noetherian ring if and only if `R` is a Noetherian ring. -/
theorem Algebra.isNoetherianRing_iff_of_finite [FaithfulSMul R S] :
    IsNoetherianRing S ↔ IsNoetherianRing R :=
  (Algebra.isNoetherianRing_iff_left_of_finite (R := R) (S := S)).symm

/-- Variant of commutative Eakin--Nagata descent under `Function.Injective (algebraMap R S)`. -/
theorem Algebra.isNoetherianRing_iff_of_finite_of_injective
    (hinj : Function.Injective (algebraMap R S)) :
    IsNoetherianRing S ↔ IsNoetherianRing R :=
  (Algebra.isNoetherianRing_iff_left_of_finite_of_injective (R := R) (S := S) hinj).symm

end CommAlgebra

end EakinNagataEisenbud

/-! ### Boundary sharpness and `[Nontrivial]` witnesses -/

section BoundaryAndWitnesses

/-- Over a subsingleton (zero) ring `R`, the ideal Formanek quotient condition holds vacuously for
every `R`-module `M`. -/
theorem Module.hasIdealFormanekQuotient_of_subsingleton (R M : Type*) [CommRing R] [Subsingleton R]
    [AddCommGroup M] [Module R M] :
    Module.HasIdealFormanekQuotient R M :=
  fun _ _ ↦ inferInstance

/-- Over a subsingleton (zero) ring `R`, the principal Formanek quotient condition holds vacuously
for every `R`-module `M`. -/
theorem Module.hasPrincipalFormanekQuotient_of_subsingleton (R M : Type*) [CommRing R]
    [Subsingleton R] [AddCommGroup M] [Module R M] :
    Module.HasPrincipalFormanekQuotient R M :=
  (Module.hasIdealFormanekQuotient_of_subsingleton R M).hasPrincipalFormanekQuotient

/-- Any subsingleton `R`-module `M` satisfies the ideal Formanek quotient condition over `R`. -/
theorem Module.hasIdealFormanekQuotient_of_subsingleton_module (R M : Type*) [CommRing R]
    [AddCommGroup M] [Module R M] [Subsingleton M] :
    Module.HasIdealFormanekQuotient R M :=
  Module.hasIdealFormanekQuotient_of_isNoetherian

/-- Any subsingleton `R`-module `M` satisfies the principal Formanek quotient condition over `R`. -/
theorem Module.hasPrincipalFormanekQuotient_of_subsingleton_module (R M : Type*) [CommRing R]
    [AddCommGroup M] [Module R M] [Subsingleton M] :
    Module.HasPrincipalFormanekQuotient R M :=
  Module.hasPrincipalFormanekQuotient_of_isNoetherian

/-- Over the non-Noetherian polynomial ring `MvPolynomial ℕ ℚ` (`¬ IsNoetherianRing`), the zero
module `PUnit` is finitely generated and satisfies `Module.HasIdealFormanekQuotient`, witnessing the
necessity of `[FaithfulSMul R M]` in Formanek's theorem. -/
theorem Module.hasIdealFormanekQuotient_punit_mvPolynomial_nat_rat :
    Module.HasIdealFormanekQuotient (MvPolynomial ℕ ℚ) PUnit.{1} :=
  Module.hasIdealFormanekQuotient_of_subsingleton_module (MvPolynomial ℕ ℚ) PUnit.{1}

/-- Over `MvPolynomial ℕ ℚ`, the finitely generated zero module `PUnit` satisfies
`Module.HasPrincipalFormanekQuotient`. -/
theorem Module.hasPrincipalFormanekQuotient_punit_mvPolynomial_nat_rat :
    Module.HasPrincipalFormanekQuotient (MvPolynomial ℕ ℚ) PUnit.{1} :=
  Module.hasPrincipalFormanekQuotient_of_subsingleton_module (MvPolynomial ℕ ℚ) PUnit.{1}

/-- Over `MvPolynomial ℕ ℚ`, the zero module `PUnit` is not faithful (`¬ FaithfulSMul`), while
`MvPolynomial.not_isNoetherianRing` shows `¬ IsNoetherianRing (MvPolynomial ℕ ℚ)`. -/
theorem Module.not_faithfulSMul_punit_mvPolynomial_nat_rat :
    ¬ FaithfulSMul (MvPolynomial ℕ ℚ) PUnit.{1} :=
  fun h ↦ zero_ne_one (h.eq_of_smul_eq_smul fun _ ↦ rfl : (0 : MvPolynomial ℕ ℚ) = 1)

/-- For every nonzero integer `a : ℤ`, scalar multiplication by `a` is surjective on `ℚ`, so
`a • (⊤ : Submodule ℤ ℚ) = ⊤`. -/
theorem Rat.smul_top_int_eq_top_of_ne_zero {a : ℤ} (ha : a ≠ 0) :
    a • (⊤ : Submodule ℤ ℚ) = ⊤ := by
  rw [eq_top_iff]
  intro q _
  rw [Submodule.mem_smul_pointwise_iff_exists]
  refine ⟨q / a, Submodule.mem_top, ?_⟩
  have haq : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  rw [zsmul_eq_mul, mul_div_cancel₀ _ haq]

/-- Over `ℤ`, the faithful (`FaithfulSMul ℤ ℚ`) nontrivial module `ℚ` satisfies
`Module.HasPrincipalFormanekQuotient ℤ ℚ` because `ℚ / a ℚ` is subsingleton for every `a ≠ 0`, yet
`¬ Module.Finite ℤ ℚ` (`Rat.not_module_finite_int`) and `¬ IsNoetherian ℤ ℚ`
(`Rat.not_isNoetherian_int`), witnessing the necessity of `[Module.Finite R M]`. -/
theorem Rat.hasPrincipalFormanekQuotient_int :
    Module.HasPrincipalFormanekQuotient ℤ ℚ := by
  intro a ha
  rw [Rat.smul_top_int_eq_top_of_ne_zero ha]
  have _ : Subsingleton (ℚ ⧸ (⊤ : Submodule ℤ ℚ)) := Submodule.Quotient.subsingleton_iff.mpr rfl
  exact inferInstance

/-- Positive `[Nontrivial]` witness: `ℤ` as a module over itself satisfies
`Module.HasIdealFormanekQuotient ℤ ℤ`. -/
theorem Module.hasIdealFormanekQuotient_int_self :
    Module.HasIdealFormanekQuotient ℤ ℤ :=
  Module.hasIdealFormanekQuotient_of_isNoetherian

/-- Positive `[Nontrivial]` witness: `ℤ` as a module over itself satisfies
`Module.HasPrincipalFormanekQuotient ℤ ℤ`. -/
theorem Module.hasPrincipalFormanekQuotient_int_self :
    Module.HasPrincipalFormanekQuotient ℤ ℤ :=
  Module.hasPrincipalFormanekQuotient_of_isNoetherian

/-- Negative `[Nontrivial]` witness: `MvPolynomial ℕ ℚ` as a module over itself does not satisfy
`Module.HasPrincipalFormanekQuotient`. -/
theorem Module.not_hasPrincipalFormanekQuotient_mvPolynomial_nat_rat :
    ¬ Module.HasPrincipalFormanekQuotient (MvPolynomial ℕ ℚ) (MvPolynomial ℕ ℚ) := by
  rw [Module.hasPrincipalFormanekQuotient_iff_isNoetherianRing]
  exact fun h ↦ not_finite_iff_infinite.mpr inferInstance (MvPolynomial.isNoetherianRing_iff.mp h).2

/-- Negative `[Nontrivial]` witness: `MvPolynomial ℕ ℚ` as a module over itself does not satisfy
`Module.HasIdealFormanekQuotient`. -/
theorem Module.not_hasIdealFormanekQuotient_mvPolynomial_nat_rat :
    ¬ Module.HasIdealFormanekQuotient (MvPolynomial ℕ ℚ) (MvPolynomial ℕ ℚ) := by
  rw [Module.hasIdealFormanekQuotient_iff_isNoetherianRing]
  exact fun h ↦ not_finite_iff_infinite.mpr inferInstance (MvPolynomial.isNoetherianRing_iff.mp h).2

/-- Existential `[Nontrivial]` positive witness for `Module.HasPrincipalFormanekQuotient` and
`Module.HasIdealFormanekQuotient` on `ℤ`. -/
theorem Module.exists_nontrivial_hasIdealFormanekQuotient :
    ∃ (R : Type) (_ : CommRing R) (_ : Nontrivial R),
      Module.HasIdealFormanekQuotient R R ∧ Module.HasPrincipalFormanekQuotient R R :=
  ⟨ℤ, inferInstance, inferInstance, Module.hasIdealFormanekQuotient_int_self,
    Module.hasPrincipalFormanekQuotient_int_self⟩

/-- Existential `[Nontrivial]` negative witness for `Module.HasPrincipalFormanekQuotient` and
`Module.HasIdealFormanekQuotient` on `MvPolynomial ℕ ℚ`. -/
theorem Module.exists_nontrivial_not_hasPrincipalFormanekQuotient :
    ∃ (R : Type) (_ : CommRing R) (_ : Nontrivial R),
      ¬ Module.HasPrincipalFormanekQuotient R R ∧ ¬ Module.HasIdealFormanekQuotient R R :=
  ⟨MvPolynomial ℕ ℚ, inferInstance, inferInstance,
    Module.not_hasPrincipalFormanekQuotient_mvPolynomial_nat_rat,
    Module.not_hasIdealFormanekQuotient_mvPolynomial_nat_rat⟩

end BoundaryAndWitnesses
