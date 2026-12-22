module

public import PaperLib.Algebra.LinearRecurrence.Basic
public import PaperLib.Algebra.LinearRecurrence.GeneratingFunction
public import Mathlib.Algebra.Ring.Periodic

import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Algebraic Closure Properties of C-Finite Sequences

This module establishes the shift-module criteria and quantitative algebraic closure properties of
solutions of homogeneous linear recurrences and C-finite sequences over an arbitrary commutative
ring `R`.

Using Cayley–Hamilton on finitely generated shift-invariant submodules of `ℕ → R` together with
rational generating functions, we prove that C-finite sequences are closed under scalar linear
combinations, pointwise (Hadamard) products, Cauchy convolutions, partial sums, periodic sequences,
and polynomial evaluations, with explicit recurrence-order bounds, and bundle the C-finite
sequences into the commutative `R`-subalgebra `LinearRecurrence.cFiniteSubalgebra R` of `ℕ → R`.

## Main declarations

* `LinearRecurrence.isCFinite_iff_exists_monic_aeval_eq_zero`,
  `LinearRecurrence.isCFinite_iff_exists_isUnit_coeff_zero_mul_mk_eq`: operator and rational
  generating-function characterizations of `LinearRecurrence.IsCFinite`.
* `LinearRecurrence.exists_isSolution_of_mem_span_of_shift_mem`: quantitative Cayley–Hamilton
  construction of a common linear recurrence of order at most `m` on an `m`-generated
  shift-invariant submodule of `ℕ → R`.
* `LinearRecurrence.isCFinite_iff_exists_fg_shift_mem`,
  `LinearRecurrence.isCFinite_iff_fg_span_shift`: shift-invariant finitely generated submodule
  criterion over arbitrary and Noetherian commutative rings.
* `LinearRecurrence.isSolution_ofMonic_mul_smul_add_smul`,
  `LinearRecurrence.isSolution_ofMonic_mul_add`, `LinearRecurrence.exists_isSolution_mul`:
  quantitative closure under linear combinations and Hadamard products.
* `LinearRecurrence.isSolution_ofMonic_mul_cauchy`, `LinearRecurrence.isSolution_partialSum`,
  `LinearRecurrence.isSolution_periodic_iff`, `LinearRecurrence.eq_iff_forall_lt_add_order`:
  Cauchy convolution, partial sums, periodicity, and finite-horizon equality for recurrence
  solutions.
* `LinearRecurrence.cFiniteSubalgebra`, `LinearRecurrence.mem_cFiniteSubalgebra_iff`: the
  `R`-subalgebra of C-finite sequences inside `ℕ → R`, alongside `IsCFinite` closure lemmas.

## Source correspondence

* `thm:cayley-hamilton-shift-module`: `LinearRecurrence.isCFinite_iff_exists_fg_shift_mem`,
  `LinearRecurrence.isCFinite_iff_fg_span_shift`
* `thm:closure-add-hadamard`: `LinearRecurrence.isSolution_ofMonic_mul_smul_add_smul`,
  `LinearRecurrence.isSolution_ofMonic_mul_add`, `LinearRecurrence.exists_isSolution_mul`
* `thm:closure-cauchy-partial-periodic`: `LinearRecurrence.isSolution_ofMonic_mul_cauchy`,
  `LinearRecurrence.isSolution_partialSum`, `LinearRecurrence.isSolution_periodic_iff`,
  `LinearRecurrence.eq_iff_forall_lt_add_order`
* `def:c-finite-subalgebra`: `LinearRecurrence.cFiniteSubalgebra`,
  `LinearRecurrence.mem_cFiniteSubalgebra_iff`

## References

* Shalosh B. Ekhad, Doron Zeilberger, *Automatic Generation of Convolution Identities for
  C-finite sequences*, arXiv:2108.02918 (2021) (source licensed under CC BY 4.0).
-/

public section

open Polynomial
open scoped PowerSeries

namespace LinearRecurrence

section Bridges

variable {R : Type*} [CommRing R]

/-- A sequence `u : ℕ → R` over a commutative ring is C-finite if and only if it is annihilated by
some monic polynomial evaluated at the forward shift operator. -/
theorem isCFinite_iff_exists_monic_aeval_eq_zero (u : ℕ → R) :
    IsCFinite u ↔
      ∃ P : R[X], P.Monic ∧ Polynomial.aeval (LinearMap.funLeft R R Nat.succ) P u = 0 := by
  rw [isCFinite_iff]
  constructor
  · rintro ⟨E, hE⟩
    exact ⟨E.charPoly, E.charPoly_monic, (E.isSolution_iff_aeval_charPoly_apply).mp hE⟩
  · rintro ⟨P, hP, hann⟩
    exact ⟨ofMonic P, (isSolution_ofMonic_iff hP).mpr hann⟩

/-- A sequence `u : ℕ → R` over a commutative ring is C-finite if and only if its generating
function satisfies `(Q : R⟦X⟧) * PowerSeries.mk u = (P : R⟦X⟧)` for some polynomials `P, Q : R[X]`
with `IsUnit (Q.coeff 0)`. -/
theorem isCFinite_iff_exists_isUnit_coeff_zero_mul_mk_eq (u : ℕ → R) :
    IsCFinite u ↔
      ∃ P Q : R[X], IsUnit (Q.coeff 0) ∧ (Q : R⟦X⟧) * PowerSeries.mk u = (P : R⟦X⟧) := by
  rw [isCFinite_iff, exists_isSolution_iff_exists_isUnit_coeff_zero_mul_mk_eq]

/-- A sequence `u : ℕ → R` over a commutative ring is C-finite if and only if its generating
function satisfies `(Q : R⟦X⟧) * PowerSeries.mk u = (P : R⟦X⟧)` for some polynomials `P, Q : R[X]`
with `Q.coeff 0 = 1`. -/
theorem isCFinite_iff_exists_coeff_zero_eq_one_mul_mk_eq (u : ℕ → R) :
    IsCFinite u ↔
      ∃ P Q : R[X], Q.coeff 0 = 1 ∧ (Q : R⟦X⟧) * PowerSeries.mk u = (P : R⟦X⟧) := by
  rw [isCFinite_iff, exists_isSolution_iff_exists_coeff_zero_eq_one_mul_mk_eq]

end Bridges

section ShiftModule

variable {R : Type*} [CommRing R]

/-- If the `R`-span of `m` sequences `w : Fin m → ℕ → R` is closed under the forward shift, then
there exists a single linear recurrence `E` over `R` of order at most `m` solved by every sequence
in `Submodule.span R (Set.range w)`. -/
theorem exists_isSolution_of_mem_span_of_shift_mem {m : ℕ} (w : Fin m → ℕ → R)
    (hshift : ∀ i : Fin m, (fun n ↦ w i (n + 1)) ∈ Submodule.span R (Set.range w)) :
    ∃ E : LinearRecurrence R, E.order ≤ m ∧
      ∀ u ∈ Submodule.span R (Set.range w), E.IsSolution u := by
  by_cases hR : Nontrivial R
  · let S : Module.End R (ℕ → R) := LinearMap.funLeft R R Nat.succ
    let π : (Fin m → R) →ₗ[R] (ℕ → R) :=
      { toFun := fun x ↦ ∑ i : Fin m, x i • w i
        map_add' := fun x y ↦ by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r x ↦ by simp [mul_smul, Finset.smul_sum] }
    have hspan_le : Submodule.span R (Set.range w) ≤ LinearMap.range π := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      refine ⟨(Pi.single i (1 : R) : Fin m → R), ?_⟩
      change ∑ j : Fin m, ((Pi.single i (1 : R) : Fin m → R) j) • w j = w i
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        rw [Pi.single_eq_of_ne hji, zero_smul]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    have hex (i : Fin m) : ∃ c : Fin m → R, π c = S (w i) := hspan_le (hshift i)
    choose A hA using hex
    let L : Module.End R (Fin m → R) :=
      { toFun := fun x j ↦ ∑ i : Fin m, x i * A i j
        map_add' := fun x y ↦ by
          ext j
          simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r x ↦ by
          ext j
          simp [mul_assoc, Finset.mul_sum] }
    have hintertwine (x : Fin m → R) : S (π x) = π (L x) := by
      change S (∑ i : Fin m, x i • w i) = ∑ j : Fin m, (∑ i : Fin m, x i * A i j) • w j
      rw [map_sum]
      simp_rw [map_smul, ← hA]
      change ∑ i : Fin m, x i • (∑ j : Fin m, A i j • w j) =
        ∑ j : Fin m, (∑ i : Fin m, x i * A i j) • w j
      simp_rw [Finset.smul_sum, smul_smul, Finset.sum_smul]
      exact Finset.sum_comm
    have hpow (k : ℕ) (x : Fin m → R) : (S ^ k) (π x) = π ((L ^ k) x) := by
      induction k generalizing x with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, hintertwine, ← mul_apply_eq_comp, ← pow_succ']
    have haeval (P : R[X]) (x : Fin m → R) : aeval S P (π x) = π (aeval L P x) := by
      induction P using Polynomial.induction_on' with
      | add p q hp hq =>
        simp only [map_add, LinearMap.add_apply, hp, hq]
      | monomial k c =>
        simp only [aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply, hpow, map_smul]
    let P : R[X] := L.charpoly
    refine ⟨ofMonic P, ?_, ?_⟩
    · rw [ofMonic_order, LinearMap.charpoly_natDegree, Module.finrank_fin_fun]
    · intro u hu
      obtain ⟨x, rfl⟩ := hspan_le hu
      rw [isSolution_ofMonic_iff (LinearMap.charpoly_monic L), haeval,
        LinearMap.aeval_self_charpoly, LinearMap.zero_apply, map_zero]
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hR
    refine ⟨⟨0, Fin.elim0⟩, Nat.zero_le m, fun u _ n ↦ Subsingleton.elim _ _⟩

/-- **Cayley–Hamilton shift-module criterion (arbitrary commutative ring).** A sequence `u : ℕ → R`
is C-finite if and only if there exists a finitely generated `R`-submodule `M` of `ℕ → R`
containing `u` and invariant under the forward shift `v ↦ (fun n ↦ v (n + 1))`. -/
theorem isCFinite_iff_exists_fg_shift_mem (u : ℕ → R) :
    IsCFinite u ↔
      ∃ M : Submodule R (ℕ → R), M.FG ∧ u ∈ M ∧ ∀ v ∈ M, (fun n ↦ v (n + 1)) ∈ M := by
  constructor
  · intro hu
    obtain ⟨E, hE⟩ := isCFinite_iff u |>.mp hu
    exact ⟨E.solSpace, E.solSpace_fg, (E.is_sol_iff_mem_solSpace u).mp hE,
      fun v hv ↦ shift_mem_solSpace hv 1⟩
  · rintro ⟨M, ⟨s, hs⟩, huM, hM_shift⟩
    let e : Fin s.card ≃ s := s.equivFin.symm
    let w : Fin s.card → ℕ → R := fun i ↦ (e i : ℕ → R)
    have hrange : Set.range w = (s : Set (ℕ → R)) := by
      ext v
      simp only [Set.mem_range, Finset.mem_coe, w]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).property, fun hv ↦ ⟨e.symm ⟨v, hv⟩, by simp⟩⟩
    have hspan : Submodule.span R (Set.range w) = M := by
      rw [hrange, hs]
    have hw_shift (i : Fin s.card) : (fun n ↦ w i (n + 1)) ∈ Submodule.span R (Set.range w) := by
      rw [hspan]
      exact hM_shift (w i) (hs ▸ Submodule.subset_span (e i).property)
    obtain ⟨E, _, hE⟩ := exists_isSolution_of_mem_span_of_shift_mem w hw_shift
    exact (hE u (hspan.symm ▸ huM)).isCFinite

end ShiftModule

section NoetherianShiftModule

variable {R : Type*} [CommRing R] [IsNoetherianRing R]

/-- **Cayley–Hamilton shift-module criterion (Noetherian commutative ring).** Over a Noetherian
commutative ring `R`, a sequence `u : ℕ → R` is C-finite if and only if the `R`-span of all its
forward shifts `k ↦ (fun n ↦ u (n + k))` is finitely generated. -/
theorem isCFinite_iff_fg_span_shift (u : ℕ → R) :
    IsCFinite u ↔
      (Submodule.span R (Set.range fun k : ℕ ↦ fun n : ℕ ↦ u (n + k))).FG := by
  set N : Submodule R (ℕ → R) := Submodule.span R (Set.range fun k : ℕ ↦ fun n : ℕ ↦ u (n + k))
  constructor
  · intro hu
    obtain ⟨E, hE⟩ := (isCFinite_iff u).mp hu
    have hN_le : N ≤ E.solSpace := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, rfl⟩
      exact (E.is_sol_iff_mem_solSpace _).mp (hE.shift k)
    have : Module.Finite R E.solSpace := Module.Finite.of_basis E.basis
    have hfg_comap : (N.comap E.solSpace.subtype).FG := IsNoetherian.noetherian _
    have hmap_eq : Submodule.map E.solSpace.subtype (N.comap E.solSpace.subtype) = N :=
      Submodule.map_comap_eq_self (by simpa only [Submodule.range_subtype] using hN_le)
    exact hmap_eq ▸ hfg_comap.map E.solSpace.subtype
  · intro hfg
    rw [isCFinite_iff_exists_fg_shift_mem]
    refine ⟨N, hfg, ?_, ?_⟩
    · refine Submodule.subset_span ⟨0, ?_⟩
      ext n
      simp
    · let S : Module.End R (ℕ → R) := LinearMap.funLeft R R Nat.succ
      have hcomap : N ≤ N.comap S := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨k, rfl⟩
        change (fun n ↦ u ((n + 1) + k)) ∈ N
        refine Submodule.subset_span ⟨k + 1, ?_⟩
        ext n
        exact congrArg u (by omega)
      exact fun v hv ↦ hcomap hv

end NoetherianShiftModule

section QuantitativeClosure

variable {R : Type*} [CommRing R]

private lemma isSolution_of_subsingleton [Subsingleton R] (E : LinearRecurrence R) (u : ℕ → R) :
    E.IsSolution u :=
  fun _ ↦ Subsingleton.elim _ _

/-- For any linear recurrences `E₁, E₂` over a commutative ring `R`, the recurrence
`ofMonic (E₁.charPoly * E₂.charPoly)` has order at most `E₁.order + E₂.order`. -/
theorem order_ofMonic_charPoly_mul_le (E₁ E₂ : LinearRecurrence R) :
    (ofMonic (E₁.charPoly * E₂.charPoly)).order ≤ E₁.order + E₂.order := by
  rw [ofMonic_order]
  by_cases hR : Nontrivial R
  · rw [E₁.charPoly_monic.natDegree_mul E₂.charPoly_monic,
      natDegree_eq_of_degree_eq_some E₁.charPoly_degree_eq_order,
      natDegree_eq_of_degree_eq_some E₂.charPoly_degree_eq_order]
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hR
    rw [Subsingleton.elim (E₁.charPoly * E₂.charPoly) 0, natDegree_zero]
    exact Nat.zero_le _

/-- Over a nontrivial commutative ring, `ofMonic (E₁.charPoly * E₂.charPoly)` has order equal to
`E₁.order + E₂.order`. -/
theorem order_ofMonic_charPoly_mul [Nontrivial R] (E₁ E₂ : LinearRecurrence R) :
    (ofMonic (E₁.charPoly * E₂.charPoly)).order = E₁.order + E₂.order := by
  rw [ofMonic_order, E₁.charPoly_monic.natDegree_mul E₂.charPoly_monic,
    natDegree_eq_of_degree_eq_some E₁.charPoly_degree_eq_order,
    natDegree_eq_of_degree_eq_some E₂.charPoly_degree_eq_order]

/-- The denominator polynomial of `ofMonic (E₁.charPoly * E₂.charPoly)` equals the product
`E₁.denomPoly * E₂.denomPoly` over every commutative ring. -/
theorem denomPoly_ofMonic_charPoly_mul (E₁ E₂ : LinearRecurrence R) :
    (ofMonic (E₁.charPoly * E₂.charPoly)).denomPoly = E₁.denomPoly * E₂.denomPoly := by
  nontriviality R
  have hmonic : (E₁.charPoly * E₂.charPoly).Monic :=
    E₁.charPoly_monic.mul E₂.charPoly_monic
  have hd₁ : E₁.charPoly.natDegree ≤ E₁.order :=
    (natDegree_eq_of_degree_eq_some E₁.charPoly_degree_eq_order).le
  have hd₂ : E₂.charPoly.natDegree ≤ E₂.order :=
    (natDegree_eq_of_degree_eq_some E₂.charPoly_degree_eq_order).le
  rw [denomPoly_eq_reflect, order_ofMonic_charPoly_mul, charPoly_ofMonic hmonic,
    reflect_mul E₁.charPoly E₂.charPoly hd₁ hd₂, ← denomPoly_eq_reflect, ← denomPoly_eq_reflect]

/-- If `u` solves `E₁` and `v` solves `E₂`, then for any scalars `a, b : R`, the linear combination
`a • u + b • v` solves `ofMonic (E₁.charPoly * E₂.charPoly)`. -/
theorem isSolution_ofMonic_mul_smul_add_smul {E₁ E₂ : LinearRecurrence R} {u v : ℕ → R}
    (hu : E₁.IsSolution u) (hv : E₂.IsSolution v) (a b : R) :
    (ofMonic (E₁.charPoly * E₂.charPoly)).IsSolution (a • u + b • v) := by
  let E := ofMonic (E₁.charPoly * E₂.charPoly)
  have hchar : E.charPoly = E₁.charPoly * E₂.charPoly :=
    charPoly_ofMonic (E₁.charPoly_monic.mul E₂.charPoly_monic)
  have huE : u ∈ E.solSpace :=
    (E.is_sol_iff_mem_solSpace u).mp (hu.of_charPoly_dvd ⟨E₂.charPoly, hchar⟩)
  have hvE : v ∈ E.solSpace :=
    (E.is_sol_iff_mem_solSpace v).mp
      (hv.of_charPoly_dvd ⟨E₁.charPoly, by rw [hchar, mul_comm]⟩)
  exact (E.is_sol_iff_mem_solSpace _).mpr
    (E.solSpace.add_mem (E.solSpace.smul_mem a huE) (E.solSpace.smul_mem b hvE))

/-- If `u` solves `E₁` and `v` solves `E₂`, then `u + v` solves
`ofMonic (E₁.charPoly * E₂.charPoly)`. -/
theorem isSolution_ofMonic_mul_add {E₁ E₂ : LinearRecurrence R} {u v : ℕ → R}
    (hu : E₁.IsSolution u) (hv : E₂.IsSolution v) :
    (ofMonic (E₁.charPoly * E₂.charPoly)).IsSolution (u + v) := by
  simpa only [one_smul] using isSolution_ofMonic_mul_smul_add_smul hu hv 1 1

/-- If `u` solves `E₁` and `v` solves `E₂`, then `u - v` solves
`ofMonic (E₁.charPoly * E₂.charPoly)`. -/
theorem isSolution_ofMonic_mul_sub {E₁ E₂ : LinearRecurrence R} {u v : ℕ → R}
    (hu : E₁.IsSolution u) (hv : E₂.IsSolution v) :
    (ofMonic (E₁.charPoly * E₂.charPoly)).IsSolution (u - v) := by
  simpa only [one_smul, neg_one_smul, ← sub_eq_add_neg] using
    isSolution_ofMonic_mul_smul_add_smul hu hv 1 (-1)

/-- **Quantitative Hadamard product closure.** If `u` solves `E₁` and `v` solves `E₂`, then their
pointwise product `u * v` solves some linear recurrence over `R` of order at most
`E₁.order * E₂.order`. -/
theorem exists_isSolution_mul {E₁ E₂ : LinearRecurrence R} {u v : ℕ → R}
    (hu : E₁.IsSolution u) (hv : E₂.IsSolution v) :
    ∃ E : LinearRecurrence R, E.order ≤ E₁.order * E₂.order ∧ E.IsSolution (u * v) := by
  let w : Fin (E₁.order * E₂.order) → (ℕ → R) := fun k ↦
    (E₁.basis (finProdFinEquiv.symm k).1 : ℕ → R) *
      (E₂.basis (finProdFinEquiv.symm k).2 : ℕ → R)
  have hmul_mem {f g : ℕ → R} (hf : f ∈ E₁.solSpace) (hg : g ∈ E₂.solSpace) :
      f * g ∈ Submodule.span R (Set.range w) := by
    have hf_eq : f = ∑ i : Fin E₁.order,
        (E₁.basis.repr ⟨f, hf⟩ i) • (E₁.basis i : ℕ → R) := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using
        congrArg Subtype.val (E₁.basis.sum_repr ⟨f, hf⟩).symm
    have hg_eq : g = ∑ j : Fin E₂.order,
        (E₂.basis.repr ⟨g, hg⟩ j) • (E₂.basis j : ℕ → R) := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using
        congrArg Subtype.val (E₂.basis.sum_repr ⟨g, hg⟩).symm
    rw [hf_eq, hg_eq, Finset.sum_mul_sum]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
    have hterm : ((E₁.basis.repr ⟨f, hf⟩ i) • (E₁.basis i : ℕ → R)) *
        ((E₂.basis.repr ⟨g, hg⟩ j) • (E₂.basis j : ℕ → R)) =
        (E₁.basis.repr ⟨f, hf⟩ i * E₂.basis.repr ⟨g, hg⟩ j) • w (finProdFinEquiv (i, j)) := by
      ext n
      simp only [w, finProdFinEquiv.symm_apply_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hterm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨finProdFinEquiv (i, j), rfl⟩)
  have hw_shift (k : Fin (E₁.order * E₂.order)) :
      (fun n ↦ w k (n + 1)) ∈ Submodule.span R (Set.range w) := by
    change (fun n ↦ (E₁.basis (finProdFinEquiv.symm k).1 : ℕ → R) (n + 1)) *
      (fun n ↦ (E₂.basis (finProdFinEquiv.symm k).2 : ℕ → R) (n + 1)) ∈
      Submodule.span R (Set.range w)
    exact hmul_mem (shift_mem_solSpace (E₁.basis _).property 1) (shift_mem_solSpace
        (E₂.basis _).property 1)
  obtain ⟨E, hord, hall⟩ := exists_isSolution_of_mem_span_of_shift_mem w hw_shift
  exact ⟨E, hord, hall (u * v)
    (hmul_mem ((E₁.is_sol_iff_mem_solSpace u).mp hu) ((E₂.is_sol_iff_mem_solSpace v).mp hv))⟩

end QuantitativeClosure

section CauchyPartialPeriodic

variable {R : Type*} [CommRing R]

/-- **Cauchy convolution closure.** If `u` solves `E₁` and `v` solves `E₂`, then their Cauchy
product `n ↦ ∑ i ∈ Finset.range (n + 1), u i * v (n - i)` solves
`ofMonic (E₁.charPoly * E₂.charPoly)`. -/
theorem isSolution_ofMonic_mul_cauchy {E₁ E₂ : LinearRecurrence R} {u v : ℕ → R}
    (hu : E₁.IsSolution u) (hv : E₂.IsSolution v) :
    (ofMonic (E₁.charPoly * E₂.charPoly)).IsSolution
      (fun n ↦ ∑ i ∈ Finset.range (n + 1), u i * v (n - i)) := by
  by_cases hR : Nontrivial R
  · let E := ofMonic (E₁.charPoly * E₂.charPoly)
    let w : ℕ → R := fun n ↦ ∑ i ∈ Finset.range (n + 1), u i * v (n - i)
    have hmk : PowerSeries.mk w = PowerSeries.mk u * PowerSeries.mk v := by
      ext n
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
      simp_rw [PowerSeries.coeff_mk]
      exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ u i * v j) n).symm
    have hprod : (E.denomPoly : R⟦X⟧) * PowerSeries.mk w =
        ((E₁.numeratorPoly u * E₂.numeratorPoly v : R[X]) : R⟦X⟧) := by
      rw [denomPoly_ofMonic_charPoly_mul, Polynomial.coe_mul, hmk, mul_mul_mul_comm,
        (E₁.isSolution_iff_coe_denomPoly_mul_mk_eq_coe_numeratorPoly u).mp hu,
        (E₂.isSolution_iff_coe_denomPoly_mul_mk_eq_coe_numeratorPoly v).mp hv, Polynomial.coe_mul]
    have hdeg : (E₁.numeratorPoly u * E₂.numeratorPoly v).degree < E.order := by
      rw [order_ofMonic_charPoly_mul]
      have h₁ := E₁.degree_numeratorPoly_lt u
      have h₂ := E₂.degree_numeratorPoly_lt v
      refine degree_mul_le _ _ |>.trans_lt ?_
      rcases hd₁ : (E₁.numeratorPoly u).degree with _ | m₁
      · exact WithBot.bot_lt_coe _
      · rcases hd₂ : (E₂.numeratorPoly v).degree with _ | m₂
        · exact WithBot.bot_lt_coe _
        · rw [hd₁] at h₁
          rw [hd₂] at h₂
          have hm₁ : m₁ < E₁.order := WithBot.coe_lt_coe.mp h₁
          have hm₂ : m₂ < E₂.order := WithBot.coe_lt_coe.mp h₂
          exact WithBot.coe_lt_coe.mpr (Nat.add_lt_add hm₁ hm₂)
    exact (E.isSolution_iff_exists_degree_lt_coe_denomPoly_mul_mk_eq w).mpr ⟨_, hdeg, hprod⟩
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hR
    exact isSolution_of_subsingleton _ _

/-- **Partial-sum closure.** If `u` solves `E`, then the partial-sum sequence
`n ↦ ∑ i ∈ Finset.range (n + 1), u i` solves `ofMonic ((X - 1) * E.charPoly)`. -/
theorem isSolution_partialSum {E : LinearRecurrence R} {u : ℕ → R} (hu : E.IsSolution u) :
    (ofMonic ((Polynomial.X - 1) * E.charPoly)).IsSolution
      (fun n ↦ ∑ i ∈ Finset.range (n + 1), u i) := by
  have hX1 : (X - 1 : R[X]).Monic := by simpa using monic_X_sub_C (1 : R)
  rw [isSolution_ofMonic_iff (hX1.mul E.charPoly_monic), mul_comm, map_mul, mul_apply_eq_comp]
  have hdiff : aeval (LinearMap.funLeft R R Nat.succ) (X - 1 : R[X])
      (fun n ↦ ∑ i ∈ Finset.range (n + 1), u i) = fun n ↦ u (n + 1) := by
    ext n
    simp only [map_sub, map_one, aeval_X, LinearMap.sub_apply, one_apply_eq_self,
      Pi.sub_apply, LinearMap.funLeft_apply, Finset.sum_range_succ (f := u) (n + 1),
      add_sub_cancel_left]
  rw [hdiff]
  exact (E.isSolution_iff_aeval_charPoly_apply).mp (hu.shift 1)

/-- **Periodicity characterization.** For every positive period `p > 0`, a sequence `u : ℕ → R`
solves `ofMonic (X ^ p - 1)` if and only if `u` is `p`-periodic (`∀ n, u (n + p) = u n`). -/
theorem isSolution_periodic_iff {p : ℕ} (hp : 0 < p) {u : ℕ → R} :
    (ofMonic (Polynomial.X ^ p - 1)).IsSolution u ↔ Function.Periodic u p := by
  have hmonic : (X ^ p - 1 : R[X]).Monic := by
    simpa using monic_X_pow_sub_C (1 : R) hp.ne'
  rw [isSolution_ofMonic_iff hmonic, map_sub, map_pow, map_one, aeval_X, LinearMap.sub_apply,
    one_apply_eq_self, funLeft_succ_pow_apply, sub_eq_zero, funext_iff]
  rfl

/-- **Finite-horizon identity principle.** If `u` solves `E₁` and `v` solves `E₂`, then `u = v` if
and only if `u n = v n` for all `n < E₁.order + E₂.order`. -/
theorem eq_iff_forall_lt_add_order {E₁ E₂ : LinearRecurrence R} {u v : ℕ → R}
    (hu : E₁.IsSolution u) (hv : E₂.IsSolution v) :
    u = v ↔ ∀ n < E₁.order + E₂.order, u n = v n := by
  constructor
  · rintro rfl _ _
    rfl
  · intro h
    let E := ofMonic (E₁.charPoly * E₂.charPoly)
    have hsub : E.IsSolution (u - v) := isSolution_ofMonic_mul_sub hu hv
    have hzero : E.IsSolution 0 := (E.is_sol_iff_mem_solSpace 0).mpr E.solSpace.zero_mem
    have hord : E.order ≤ E₁.order + E₂.order := order_ofMonic_charPoly_mul_le E₁ E₂
    apply sub_eq_zero.mp
    rw [E.eq_iff_eqOn_range_order (u - v) 0 hsub hzero]
    intro n hn
    have hlt : n < E₁.order + E₂.order := (Finset.mem_range.mp hn).trans_le hord
    simp [h n hlt]

end CauchyPartialPeriodic

section CFiniteSubalgebra

variable {R : Type*} [CommRing R]

/-- For every polynomial `P : R[X]`, the polynomial sequence `n ↦ P.eval (n : R)` solves
`ofMonic ((X - 1) ^ (P.natDegree + 1))`. -/
theorem isSolution_eval_poly (P : R[X]) :
    (ofMonic ((Polynomial.X - 1) ^ (P.natDegree + 1))).IsSolution (fun n ↦ P.eval (n : R)) := by
  by_cases hR : Nontrivial R
  · set k := P.natDegree + 1
    let Q : R[X] := (X - 1) ^ k
    have hQ : Q.Monic := by
      have hX1 : (X - 1 : R[X]).Monic := by simpa using monic_X_sub_C (1 : R)
      exact hX1.pow k
    let E := ofMonic Q
    have hchar : E.charPoly = Q := charPoly_ofMonic hQ
    have hk_le : k ≤ E.charPoly.rootMultiplicity 1 := by
      rw [hchar, le_rootMultiplicity_iff hQ.ne_zero, map_one]
    have hdeg : P.degree < E.charPoly.rootMultiplicity 1 := by
      have hlt : P.natDegree < E.charPoly.rootMultiplicity 1 :=
        Nat.lt_of_succ_le hk_le
      exact degree_le_natDegree.trans_lt (Nat.cast_lt.mpr hlt)
    simpa only [one_pow, mul_one] using E.isSolution_eval_mul_pow (θ := 1) hdeg
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hR
    exact isSolution_of_subsingleton _ _

/-- The zero sequence `0 : ℕ → R` is C-finite. -/
theorem IsCFinite.zero : IsCFinite (0 : ℕ → R) :=
  ((LinearRecurrence.is_sol_iff_mem_solSpace ⟨0, Fin.elim0⟩ 0).mpr
    (Submodule.zero_mem _)).isCFinite

/-- Every constant sequence `n ↦ c` over `R` is C-finite. -/
theorem IsCFinite.const (c : R) : IsCFinite (fun _ : ℕ ↦ c) := by
  refine IsSolution.isCFinite (E := ⟨1, ![1]⟩) fun n ↦ ?_
  simp

/-- The constant-one sequence `1 : ℕ → R` is C-finite. -/
theorem IsCFinite.one : IsCFinite (1 : ℕ → R) :=
  IsCFinite.const 1

/-- Pointwise sum of two C-finite sequences is C-finite. -/
theorem IsCFinite.add {u v : ℕ → R} (hu : IsCFinite u) (hv : IsCFinite v) :
    IsCFinite (u + v) := by
  obtain ⟨E₁, h₁⟩ := (isCFinite_iff u).mp hu
  obtain ⟨E₂, h₂⟩ := (isCFinite_iff v).mp hv
  exact (isSolution_ofMonic_mul_add h₁ h₂).isCFinite

/-- Scalar multiple of a C-finite sequence by `a : R` is C-finite. -/
theorem IsCFinite.smul (a : R) {u : ℕ → R} (hu : IsCFinite u) :
    IsCFinite (a • u) := by
  obtain ⟨E, hE⟩ := (isCFinite_iff u).mp hu
  exact ((E.is_sol_iff_mem_solSpace _).mpr
    (E.solSpace.smul_mem a ((E.is_sol_iff_mem_solSpace u).mp hE))).isCFinite

/-- Negation of a C-finite sequence is C-finite. -/
theorem IsCFinite.neg {u : ℕ → R} (hu : IsCFinite u) : IsCFinite (-u) := by
  simpa only [neg_one_smul] using hu.smul (-1)

/-- Pointwise difference of two C-finite sequences is C-finite. -/
theorem IsCFinite.sub {u v : ℕ → R} (hu : IsCFinite u) (hv : IsCFinite v) :
    IsCFinite (u - v) := by
  rw [sub_eq_add_neg]
  exact hu.add hv.neg

/-- Pointwise (Hadamard) product of two C-finite sequences is C-finite. -/
theorem IsCFinite.mul {u v : ℕ → R} (hu : IsCFinite u) (hv : IsCFinite v) :
    IsCFinite (u * v) := by
  obtain ⟨E₁, h₁⟩ := (isCFinite_iff u).mp hu
  obtain ⟨E₂, h₂⟩ := (isCFinite_iff v).mp hv
  obtain ⟨E, _, hE⟩ := exists_isSolution_mul h₁ h₂
  exact hE.isCFinite

/-- Pointwise `k`-th power of a C-finite sequence is C-finite. -/
theorem IsCFinite.pow {u : ℕ → R} (hu : IsCFinite u) (k : ℕ) : IsCFinite (u ^ k) := by
  induction k with
  | zero => exact pow_zero u ▸ IsCFinite.one
  | succ k ih => exact pow_succ u k ▸ ih.mul hu

/-- Cauchy convolution of two C-finite sequences is C-finite. -/
theorem IsCFinite.cauchy {u v : ℕ → R} (hu : IsCFinite u) (hv : IsCFinite v) :
    IsCFinite (fun n ↦ ∑ i ∈ Finset.range (n + 1), u i * v (n - i)) := by
  obtain ⟨E₁, h₁⟩ := (isCFinite_iff u).mp hu
  obtain ⟨E₂, h₂⟩ := (isCFinite_iff v).mp hv
  exact (isSolution_ofMonic_mul_cauchy h₁ h₂).isCFinite

/-- Partial-sum sequence of a C-finite sequence is C-finite. -/
theorem IsCFinite.partialSum {u : ℕ → R} (hu : IsCFinite u) :
    IsCFinite (fun n ↦ ∑ i ∈ Finset.range (n + 1), u i) := by
  obtain ⟨E, hE⟩ := (isCFinite_iff u).mp hu
  exact (isSolution_partialSum hE).isCFinite

/-- Every `p`-periodic sequence with positive period `p > 0` is C-finite. -/
theorem IsCFinite.of_periodic {p : ℕ} (hp : 0 < p) {u : ℕ → R} (hu : Function.Periodic u p) :
    IsCFinite u :=
  ((isSolution_periodic_iff hp).mpr hu).isCFinite

/-- Evaluating any polynomial `P : R[X]` at natural indices `n ↦ P.eval (n : R)` produces a
C-finite sequence. -/
theorem IsCFinite.eval_poly (P : R[X]) : IsCFinite (fun n ↦ P.eval (n : R)) :=
  (isSolution_eval_poly P).isCFinite

end CFiniteSubalgebra

section SubalgebraDef

/-- The commutative `R`-subalgebra of `ℕ → R` consisting of all C-finite sequences under pointwise
(Hadamard) operations. -/
def cFiniteSubalgebra (R : Type*) [CommRing R] : Subalgebra R (ℕ → R) where
  carrier := {u : ℕ → R | IsCFinite u}
  mul_mem' hu hv := hu.mul hv
  one_mem' := IsCFinite.one
  add_mem' hu hv := hu.add hv
  zero_mem' := IsCFinite.zero
  algebraMap_mem' r := IsCFinite.const r

/-- Unfolding equation for `LinearRecurrence.cFiniteSubalgebra`. -/
theorem cFiniteSubalgebra_def (R : Type*) [CommRing R] :
    cFiniteSubalgebra R =
      { carrier := {u : ℕ → R | IsCFinite u}
        mul_mem' := fun hu hv ↦ hu.mul hv
        one_mem' := IsCFinite.one
        add_mem' := fun hu hv ↦ hu.add hv
        zero_mem' := IsCFinite.zero
        algebraMap_mem' := IsCFinite.const } := by
  rfl

/-- A sequence belongs to `cFiniteSubalgebra R` if and only if it is C-finite. -/
@[simp, grind =]
theorem mem_cFiniteSubalgebra_iff {R : Type*} [CommRing R] {u : ℕ → R} :
    u ∈ cFiniteSubalgebra R ↔ IsCFinite u := by
  rfl

end SubalgebraDef

section Witnesses

/-- Positive witness on `ℤ`: the Hadamard product `n ↦ (n : ℤ) * 2 ^ n` belongs to
`cFiniteSubalgebra ℤ`. -/
example : (fun n : ℕ ↦ (n : ℤ) * 2 ^ n) ∈ cFiniteSubalgebra ℤ := by
  have hn : (fun n : ℕ ↦ (n : ℤ)) ∈ cFiniteSubalgebra ℤ := by
    simpa only [eval_X] using mem_cFiniteSubalgebra_iff.mpr (IsCFinite.eval_poly (X : ℤ[X]))
  have h2 : (fun n : ℕ ↦ (2 : ℤ) ^ n) ∈ cFiniteSubalgebra ℤ := by
    rw [mem_cFiniteSubalgebra_iff]
    refine IsSolution.isCFinite (E := ⟨1, ![2]⟩) fun n ↦ ?_
    simp [pow_succ, mul_comm]
  exact (cFiniteSubalgebra ℤ).mul_mem hn h2

/-- Negative witness on `ℤ`: the square-indicator sequence
`n ↦ if Nat.sqrt n * Nat.sqrt n = n then 1 else 0` does not belong to `cFiniteSubalgebra ℤ`. -/
example :
    (fun n : ℕ ↦ if Nat.sqrt n * Nat.sqrt n = n then (1 : ℤ) else 0) ∉
      cFiniteSubalgebra ℤ := by
  rw [mem_cFiniteSubalgebra_iff, isCFinite_iff]
  set u : ℕ → ℤ := fun n ↦ if Nat.sqrt n * Nat.sqrt n = n then 1 else 0
  rintro ⟨E, hu⟩
  let d := E.order
  let N := d * d + d + 1
  have hEq := hu N
  have hNd : N + d = (d + 1) * (d + 1) := by ring
  have hlhs : u (N + d) = 1 := by
    simp only [u, hNd, Nat.sqrt_eq, ↓reduceIte]
  have hrhs : ∑ i : Fin d, E.coeffs i * u (N + i) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    suffices u (N + i) = 0 by rw [this, mul_zero]
    simp only [u, ite_eq_right_iff, one_ne_zero, imp_false]
    intro hsq
    set s := Nat.sqrt (N + i)
    have hlo : d * d < s * s := by
      have : d * d < N + i := by omega
      omega
    have hhi : s * s < (d + 1) * (d + 1) := by
      have hi := i.isLt
      have : N + i < (d + 1) * (d + 1) := by
        calc N + (i : ℕ) = d * d + d + 1 + i := rfl
          _ < d * d + d + 1 + d := by omega
          _ = (d + 1) * (d + 1) := by ring
      omega
    have hds : d + 1 ≤ s := by
      by_contra hle
      have hsle : s ≤ d := by omega
      have hmul : s * s ≤ d * d := Nat.mul_le_mul hsle hsle
      omega
    have hmul : (d + 1) * (d + 1) ≤ s * s := Nat.mul_le_mul hds hds
    omega
  change u (N + d) = ∑ i : Fin d, E.coeffs i * u (N + i) at hEq
  rw [hlhs, hrhs] at hEq
  exact one_ne_zero hEq

end Witnesses

end LinearRecurrence
