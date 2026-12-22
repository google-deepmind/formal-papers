module

public import PaperLib.Computability.ProofComplexity.SumOfSquares.XorExpander
public import PaperLib.Computability.Circuit.MultiOutput
public import PaperLib.Computability.Complexity.PolynomialTime.BinaryNat
public import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import PaperLib.Computability.Complexity.CircuitCompilation
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryDivision
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Parvaresh–Vardy Lossless Vertex Expanders and Explicit Graph Families

This module proves the algebraic lossless bipartite vertex expansion of the
Guruswami–Umans–Vadhan graph built from Parvaresh–Vardy multivariate polynomial codes over finite
fields, the irreducibility of the explicit `3 ^ (k + 1)`-th cyclotomic trinomials
`X ^ (2 * 3 ^ k) + X ^ (3 ^ k) + 1` over binary fields of degree coprime to `6`, and the general
conversion from polynomial-time explicit bipartite graph families to polynomial-size Boolean
neighbor-list circuits, under standard Lean axioms.

Given a finite field `F`, a monic irreducible polynomial `E : F[X]` of degree `n ≥ 2`, and
parameters `h ≥ 2`, `m ≥ 1` with `m * (h - 1) * (n - 1) < |F|`, the Parvaresh–Vardy bipartite graph
has left vertex set `PvLeft F E = {f : F[X] // f.natDegree < n}`, right vertex set
`F × (Fin m → F)`, left degree `|F|`, and `y`-th neighbor of `f` equal to
`(y, f(y), (f^h mod E)(y), …, (f^(h^(m-1)) mod E)(y))`. Algebraic list-decoding shows that every
left subset `W` of size at most `h ^ m` has at least
`(|F| - m * (h - 1) * (n - 1)) * |W|` right neighbors.

## Main definitions

* `PaperLib.ParvareshVardy.trinom`: the cyclotomic trinomial `X ^ (2 * 3 ^ k) + X ^ (3 ^ k) + 1`.
* `PaperLib.ParvareshVardy.PvLeft`, `PaperLib.ParvareshVardy.pvLeftEquiv`: left vertex space of
  polynomials of degree strictly less than `E.natDegree` and its coordinate equivalence.
* `PaperLib.ParvareshVardy.pvPowerRem`, `PaperLib.ParvareshVardy.pvNeighbor`,
  `PaperLib.ParvareshVardy.pvAdj`: iterated `h`-th power remainders, neighbor map, and bipartite
  incidence relation of the Parvaresh–Vardy expander.
* `PaperLib.ParvareshVardy.lsbValue`: little-endian natural-number value of `List Bool`.
* `PaperLib.ParvareshVardy.ExplicitBipartiteFamily`: left-regular bipartite graph family whose
  neighbor function is computable in polynomial time on binary encodings.

## Main results

* `PaperLib.ParvareshVardy.irreducible_trinom`: `trinom F k` is irreducible of degree `2 * 3 ^ k`
  over every finite field `F` of cardinality `2 ^ t` with `Nat.Coprime t 6`.
* `PaperLib.ParvareshVardy.isBipartiteExpander_pvAdj`,
  `PaperLib.ParvareshVardy.isVertexExpander_pvAdj`: `pvAdj E h m` is an
  `(h ^ m, |F|, |F| - m * (h - 1) * (E.natDegree - 1))`-expander.
* `PaperLib.ParvareshVardy.isBipartiteExpander_pullback`: expansion is preserved under pulling back
  along a left injection and a right equivalence.
* `PaperLib.ParvareshVardy.exists_circuit_family_of_polyTime_bits`: fixing a parameter and input
  width of a polynomial-time Boolean predicate yields polynomial-size De Morgan circuits.
* `PaperLib.ParvareshVardy.exists_neighbor_circuit_of_explicit`: every `ExplicitBipartiteFamily`
  admits polynomial-size De Morgan circuits computing the binary neighbor list of a left vertex.

## References

* V. Guruswami, C. Umans, and S. Vadhan, *Unbalanced expanders and randomness extractors from
  Parvaresh–Vardy codes*, Journal of the ACM 56(4):1–34, 2009. doi:10.1145/1538902.1538904.
* F. Parvaresh and A. Vardy, *Correcting errors beyond the Guruswami–Sudan radius in polynomial
  time*, 46th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2005), 285–294, 2005.
  doi:10.1109/SFCS.2005.29.
* J. H. van Lint, *Introduction to Coding Theory*, 3rd ed., Graduate Texts in Mathematics 86,
  Springer, 1999. ISBN 978-3-540-64133-9.
-/

public section

namespace PaperLib.ParvareshVardy

open Polynomial Finset
open PaperLib.ProofComplexity

/-! ### Explicit Irreducible Cyclotomic Trinomials over Binary Fields -/

section IrreducibleTrinomial

/-- The `3 ^ (k + 1)`-th cyclotomic trinomial `X ^ (2 * 3 ^ k) + X ^ (3 ^ k) + 1`. -/
@[expose] noncomputable def trinom (R : Type*) [Semiring R] (k : ℕ) : R[X] :=
  X ^ (2 * 3 ^ k) + X ^ (3 ^ k) + 1

private theorem pow_two_two_mul_three_pow (k : ℕ) :
    ∃ c : ℕ, 2 ^ (2 * 3 ^ k) = 1 + 3 ^ (k + 1) * c ∧ ¬ 3 ∣ c := by
  induction k with
  | zero => exact ⟨1, by norm_num, by decide⟩
  | succ k ih =>
    obtain ⟨c, hc, hndvd⟩ := ih
    refine ⟨c + 3 * (3 ^ k * c ^ 2 + 3 ^ (2 * k) * c ^ 3), ?_, ?_⟩
    · have hexp : 2 * 3 ^ (k + 1) = 2 * 3 ^ k * 3 := by ring
      rw [hexp, pow_mul, hc]
      ring
    · intro hdvd
      have h3 : 3 ∣ 3 * (3 ^ k * c ^ 2 + 3 ^ (2 * k) * c ^ 3) := dvd_mul_right 3 _
      exact hndvd ((Nat.dvd_add_iff_left h3).2 hdvd)

private theorem pow_two_odd_mod_three (m : ℕ) (hm : m % 2 = 1) : 2 ^ m % 3 = 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 2 * j + 1 := ⟨m / 2, by omega⟩
  clear hm
  induction j with
  | zero => rfl
  | succ j ih =>
    have hexp : 2 ^ (2 * (j + 1) + 1) = 4 * 2 ^ (2 * j + 1) := by ring
    rw [hexp, Nat.mul_mod, ih]

private theorem three_pow_mod_two (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

private theorem coprime_two_three_pow (k : ℕ) : Nat.Coprime 2 (3 ^ (k + 1)) :=
  Nat.Coprime.pow_right (k + 1) (by decide)

private theorem orderOf_two_mod_three_pow (k : ℕ) :
    orderOf (ZMod.unitOfCoprime 2 (coprime_two_three_pow k)) = 2 * 3 ^ k := by
  set u := ZMod.unitOfCoprime 2 (coprime_two_three_pow k)
  have hu_pow : ∀ m : ℕ, ((u ^ m : (ZMod (3 ^ (k + 1)))ˣ) : ZMod (3 ^ (k + 1))) =
      ((2 ^ m : ℕ) : ZMod (3 ^ (k + 1))) := fun m ↦ by simp [u]
  apply orderOf_eq_of_pow_and_pow_div_prime
  · apply Units.ext
    rw [hu_pow, Units.val_one]
    obtain ⟨c, hc, -⟩ := pow_two_two_mul_three_pow k
    rw [hc, Nat.cast_add, Nat.cast_one, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
  · intro p hp hdvd
    have hp23 : p = 2 ∨ (p = 3 ∧ 1 ≤ k) := by
      rcases hp.dvd_mul.1 hdvd with h2 | h3
      · have hle := Nat.le_of_dvd (by decide) h2
        have hge := hp.two_le
        exact .inl (by omega)
      · rcases k with _ | k'
        · simp [hp.ne_one] at h3
        · have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1
            (hp.dvd_of_dvd_pow h3)
          exact .inr ⟨hp3, Nat.succ_le_succ (Nat.zero_le k')⟩
    rcases hp23 with rfl | ⟨rfl, hk1⟩
    · intro h1
      have hdiv : 2 * 3 ^ k / 2 = 3 ^ k := Nat.mul_div_cancel_left _ (by decide)
      have h1' : u ^ 3 ^ k = 1 := hdiv ▸ h1
      have hval := congrArg Units.val h1'
      rw [hu_pow, Units.val_one] at hval
      have hge1 : 1 ≤ 2 ^ 3 ^ k := Nat.one_le_pow _ _ (by decide)
      have hsub : ((2 ^ 3 ^ k - 1 : ℕ) : ZMod (3 ^ (k + 1))) = 0 := by
        rw [Nat.cast_sub hge1, hval, Nat.cast_one, sub_self]
      have hdvd3 : 3 ^ (k + 1) ∣ 2 ^ 3 ^ k - 1 := (ZMod.natCast_eq_zero_iff _ _).1 hsub
      have hd3 : 3 ∣ 2 ^ 3 ^ k - 1 := dvd_trans ⟨3 ^ k, by ring⟩ hdvd3
      have hmod0 := Nat.mod_eq_zero_of_dvd hd3
      have hmod := pow_two_odd_mod_three (3 ^ k) (three_pow_mod_two k)
      omega
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      intro h1
      have hdiv : 2 * 3 ^ (k' + 1) / 3 = 2 * 3 ^ k' := by
        have hmul : 2 * 3 ^ (k' + 1) = 3 * (2 * 3 ^ k') := by ring
        rw [hmul]
        exact Nat.mul_div_cancel_left (2 * 3 ^ k') (by decide)
      have h1' : u ^ (2 * 3 ^ k') = 1 := hdiv ▸ h1
      have hval := congrArg Units.val h1'
      rw [hu_pow, Units.val_one] at hval
      obtain ⟨c, hc, hndvd⟩ := pow_two_two_mul_three_pow k'
      have hsub : ((3 ^ (k' + 1) * c : ℕ) : ZMod (3 ^ (k' + 2))) = 0 := by
        have hcast : ((1 + 3 ^ (k' + 1) * c : ℕ) : ZMod (3 ^ (k' + 2))) = 1 := hc ▸ hval
        rw [Nat.cast_add, Nat.cast_one] at hcast
        exact add_left_cancel (hcast.trans (add_zero 1).symm)
      have hdvd' : 3 ^ (k' + 2) ∣ 3 ^ (k' + 1) * c := (ZMod.natCast_eq_zero_iff _ _).1 hsub
      have hpow : 3 ^ (k' + 2) = 3 ^ (k' + 1) * 3 := by ring
      rw [hpow] at hdvd'
      exact hndvd ((Nat.mul_dvd_mul_iff_left (by positivity)).1 hdvd')

private theorem orderOf_two_pow_mod_three_pow {t : ℕ} (hcop : Nat.Coprime t 6) (k : ℕ) :
    orderOf (ZMod.unitOfCoprime (2 ^ t) ((coprime_two_three_pow k).pow_left t)) = 2 * 3 ^ k := by
  have heq : ZMod.unitOfCoprime (2 ^ t) ((coprime_two_three_pow k).pow_left t) =
      ZMod.unitOfCoprime 2 (coprime_two_three_pow k) ^ t := by
    apply Units.ext; simp
  have hcop2 : Nat.Coprime t 2 := Nat.Coprime.coprime_dvd_right (by decide) hcop
  have hcop3 : Nat.Coprime t 3 := Nat.Coprime.coprime_dvd_right (by decide) hcop
  have hcop_ord : Nat.Coprime (2 * 3 ^ k) t := hcop2.symm.mul_left (hcop3.symm.pow_left k)
  rw [heq]
  rw [← orderOf_two_mod_three_pow k] at hcop_ord ⊢
  exact hcop_ord.orderOf_pow

/-- `trinom R k` coincides with the `3 ^ (k + 1)`-th cyclotomic polynomial. -/
theorem cyclotomic_three_pow_eq_trinom (R : Type*) [CommRing R] (k : ℕ) :
    Polynomial.cyclotomic (3 ^ (k + 1)) R = trinom R k := by
  rw [Polynomial.cyclotomic_prime_pow_eq_geom_sum Nat.prime_three, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, trinom]
  ring

/-- `trinom R k` has degree `2 * 3 ^ k` over every nontrivial semiring. -/
theorem natDegree_trinom (R : Type*) [Semiring R] [Nontrivial R] (k : ℕ) :
    (trinom R k).natDegree = 2 * 3 ^ k := by
  have hpos : 0 < 3 ^ k := by positivity
  have hrest : (X ^ 3 ^ k + (1 : R[X])).natDegree < (X ^ (2 * 3 ^ k) : R[X]).natDegree := by
    rw [natDegree_X_pow]
    calc (X ^ 3 ^ k + (1 : R[X])).natDegree
        ≤ max (X ^ 3 ^ k : R[X]).natDegree (1 : R[X]).natDegree := natDegree_add_le _ _
      _ = 3 ^ k := by simp
      _ < 2 * 3 ^ k := by omega
  rw [trinom, add_assoc, natDegree_add_eq_left_of_natDegree_lt hrest, natDegree_X_pow]

/-- `trinom R k` is monic over every semiring. -/
theorem monic_trinom (R : Type*) [Semiring R] (k : ℕ) : (trinom R k).Monic := by
  nontriviality R
  have hpos : 0 < 3 ^ k := by positivity
  rw [trinom, add_assoc]
  apply Monic.add_of_left (monic_X_pow _)
  calc (X ^ 3 ^ k + (1 : R[X])).degree
      ≤ max (X ^ 3 ^ k : R[X]).degree (1 : R[X]).degree := degree_add_le _ _
    _ ≤ (3 ^ k : ℕ) := by simp [degree_X_pow]
    _ < ((2 * 3 ^ k : ℕ) : WithBot ℕ) := by exact_mod_cast (show 3 ^ k < 2 * 3 ^ k by omega)
    _ = (X ^ (2 * 3 ^ k) : R[X]).degree := (degree_X_pow _).symm

/-- `trinom R k` has degree at least `2` over every nontrivial semiring. -/
theorem two_le_natDegree_trinom (R : Type*) [Semiring R] [Nontrivial R] (k : ℕ) :
    2 ≤ (trinom R k).natDegree := by
  rw [natDegree_trinom]
  have : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by decide)
  omega

/-- Over any finite field `F` of cardinality `2 ^ t` with `Nat.Coprime t 6`, the trinomial
`X ^ (2 * 3 ^ k) + X ^ (3 ^ k) + 1` is irreducible for every `k : ℕ`. -/
theorem irreducible_trinom {F : Type*} [Field F] [Fintype F] {t : ℕ}
    (ht : Fintype.card F = 2 ^ t) (hcop : Nat.Coprime t 6) (k : ℕ) :
    Irreducible (trinom F k) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply Polynomial.irreducible_of_dvd_cyclotomic_of_natDegree ht (coprime_two_three_pow k)
  · rw [cyclotomic_three_pow_eq_trinom]
  · rw [natDegree_trinom, orderOf_two_pow_mod_three_pow hcop k]

end IrreducibleTrinomial

/-! ### Algebraic Parvaresh–Vardy Lossless Vertex Expansion -/

section AlgebraicExpansion

/-- Left vertices of the Parvaresh–Vardy bipartite graph: polynomials over `F` of degree strictly
less than `E.natDegree`. -/
@[expose] def PvLeft (F : Type*) [Semiring F] (E : F[X]) : Type _ :=
  { f : F[X] // f.natDegree < E.natDegree }

/-- Coordinate equivalence between `Fin E.natDegree → F` and `PvLeft F E` when
`0 < E.natDegree`. -/
noncomputable def pvLeftEquiv {F : Type*} [Semiring F] {E : F[X]} (hE : 0 < E.natDegree) :
    (Fin E.natDegree → F) ≃ PvLeft F E where
  toFun c := ⟨∑ i : Fin E.natDegree, C (c i) * X ^ i.val, by
    refine (natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    exact ⟨hE, fun i _ ↦ (natDegree_C_mul_X_pow_le (c i) i.val).trans_lt i.isLt⟩⟩
  invFun f i := f.val.coeff i.val
  left_inv c := by
    funext i
    simp only [Polynomial.finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single i
      (fun j _ hne ↦ by have : i.val ≠ j.val := fun h ↦ hne (Fin.ext h.symm); simp [this])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp
  right_inv f := by
    apply Subtype.ext
    ext j
    simp only [Polynomial.finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hj : j < E.natDegree
    · rw [Finset.sum_eq_single ⟨j, hj⟩]
      · simp
      · intro i _ hne
        have hne' : j ≠ i.val := fun h ↦ hne (Fin.ext h.symm)
        simp [hne']
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · rw [Finset.sum_eq_zero]
      · exact (coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le f.property (by omega))).symm
      · intro i _
        have hne' : j ≠ i.val := by have := i.isLt; omega
        simp [hne']

/-- Iterated `h`-th power remainder `f ^ (h ^ i) %ₘ E` used in the Parvaresh–Vardy code. -/
@[expose] noncomputable def pvPowerRem {F : Type*} [CommRing F] (E : F[X]) (h : ℕ)
    (f : F[X]) (i : ℕ) : F[X] :=
  (f ^ (h ^ i)) %ₘ E

/-- Base case `i = 0` for `pvPowerRem`: reduces `f` modulo `E`. -/
@[simp] theorem pvPowerRem_zero {F : Type*} [CommRing F] (E : F[X]) (h : ℕ) (f : F[X]) :
    pvPowerRem E h f 0 = f %ₘ E := by
  simp [pvPowerRem]

/-- Recursive step for `pvPowerRem`: raising to the `h`-th power and reducing modulo a monic `E`. -/
theorem pvPowerRem_succ {F : Type*} [CommRing F] {E : F[X]} (hE : E.Monic) (h : ℕ)
    (f : F[X]) (i : ℕ) :
    pvPowerRem E h f (i + 1) = (pvPowerRem E h f i ^ h) %ₘ E := by
  simp only [pvPowerRem, pow_succ, pow_mul]
  set g := f ^ h ^ i
  apply Polynomial.modByMonic_eq_of_dvd_sub hE
  have h1 : E ∣ g - g %ₘ E :=
    ⟨g /ₘ E, (eq_sub_of_add_eq' (Polynomial.modByMonic_add_div g E)).symm⟩
  exact dvd_trans h1 (sub_dvd_pow_sub_pow g (g %ₘ E) h)

/-- The `y`-th right neighbor of left vertex `f` in the Parvaresh–Vardy bipartite graph:
`(y, fun i ↦ (f ^ (h ^ i) %ₘ E).eval y)`. -/
@[expose] noncomputable def pvNeighbor {F : Type*} [CommRing F] (E : F[X]) (h m : ℕ)
    (f : PvLeft F E) (y : F) : F × (Fin m → F) :=
  (y, fun i ↦ (pvPowerRem E h f.val i.val).eval y)

/-- For every left vertex `f`, the neighbor map `y ↦ pvNeighbor E h m f y` is injective. -/
theorem pvNeighbor_injective {F : Type*} [CommRing F] (E : F[X]) (h m : ℕ) (f : PvLeft F E) :
    Function.Injective (pvNeighbor E h m f) :=
  fun _ _ hxy ↦ congrArg Prod.fst hxy

/-- Bipartite adjacency relation of the Parvaresh–Vardy graph over `F` modulo `E`. -/
@[expose] def pvAdj {F : Type*} [CommRing F] (E : F[X]) (h m : ℕ)
    (f : PvLeft F E) (v : F × (Fin m → F)) : Prop :=
  pvNeighbor E h m f v.1 = v

/-- Decidability of `pvAdj E h m f v` over any commutative ring with decidable equality. -/
noncomputable instance instDecidablePvAdj {F : Type*} [CommRing F] [DecidableEq F] (E : F[X])
    (h m : ℕ) (f : PvLeft F E) (v : F × (Fin m → F)) : Decidable (pvAdj E h m f v) :=
  inferInstanceAs (Decidable (pvNeighbor E h m f v.1 = v))

/-- Adjacency in `pvAdj E h m` holds iff `v` is `pvNeighbor E h m f y` for some `y : F`. -/
theorem pvAdj_iff_exists {F : Type*} [CommRing F] {E : F[X]} {h m : ℕ}
    {f : PvLeft F E} {v : F × (Fin m → F)} :
    pvAdj E h m f v ↔ ∃ y : F, pvNeighbor E h m f y = v :=
  ⟨fun hv ↦ ⟨v.1, hv⟩, fun ⟨y, hy⟩ ↦ by
    change pvNeighbor E h m f v.1 = v
    rwa [← congrArg Prod.fst hy]⟩

private def baseHVal (h m : ℕ) (e : Fin m → Fin h) : ℕ :=
  ∑ i : Fin m, (e i).val * h ^ i.val

private def baseHInv (h m : ℕ) (hh : 0 < h) (k : ℕ) (i : Fin m) : Fin h :=
  ⟨(k / h ^ i.val) % h, Nat.mod_lt _ hh⟩

private theorem baseHVal_succ (h m : ℕ) (e : Fin (m + 1) → Fin h) :
    baseHVal h (m + 1) e = (e 0).val + h * baseHVal h m (fun i ↦ e i.succ) := by
  simp only [baseHVal, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private theorem baseHVal_lt (h : ℕ) (hh : 0 < h) :
    ∀ (m : ℕ) (e : Fin m → Fin h), baseHVal h m e < h ^ m
  | 0, _ => by simp [baseHVal]
  | m + 1, e => by
    rw [baseHVal_succ, pow_succ']
    have h0 := (e 0).isLt
    have h1 : baseHVal h m (fun i ↦ e i.succ) + 1 ≤ h ^ m := baseHVal_lt h hh m _
    have hmul := Nat.mul_le_mul_left h h1
    linarith

private theorem baseHInv_baseHVal (h : ℕ) (hh : 0 < h) :
    ∀ (m : ℕ) (e : Fin m → Fin h), baseHInv h m hh (baseHVal h m e) = e
  | 0, e => funext fun i ↦ i.elim0
  | m + 1, e => by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · apply Fin.ext
      simp [baseHInv, baseHVal_succ, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (e 0).isLt]
    · have hdiv : baseHVal h (m + 1) e / h = baseHVal h m (fun i ↦ e i.succ) := by
        rw [baseHVal_succ, Nat.add_mul_div_left _ _ hh,
          Nat.div_eq_zero_iff.2 (.inr (e 0).isLt), zero_add]
      have hstep : baseHInv h (m + 1) hh (baseHVal h (m + 1) e) j.succ =
          baseHInv h m hh (baseHVal h m (fun i ↦ e i.succ)) j := by
        apply Fin.ext
        simp only [baseHInv, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
      rw [hstep, baseHInv_baseHVal h hh m]

private theorem baseHVal_baseHInv (h : ℕ) (hh : 0 < h) :
    ∀ (m k : ℕ), k < h ^ m → baseHVal h m (baseHInv h m hh k) = k
  | 0, k, hk => by simp [baseHVal] at hk ⊢; omega
  | m + 1, k, hk => by
    rw [baseHVal_succ]
    have hsucc : (fun i : Fin m ↦ baseHInv h (m + 1) hh k i.succ) = baseHInv h m hh (k / h) := by
      funext i
      apply Fin.ext
      simp [baseHInv, pow_succ', Nat.div_div_eq_div_mul]
    have hk' : k / h < h ^ m := Nat.div_lt_of_lt_mul (by rwa [← pow_succ'])
    rw [hsucc, baseHVal_baseHInv h hh m (k / h) hk']
    simp only [baseHInv, Fin.val_zero, pow_zero, Nat.div_one]
    exact Nat.mod_add_div k h

private theorem baseHVal_injective (h m : ℕ) (hh : 0 < h) :
    Function.Injective (baseHVal h m) := fun e₁ e₂ h12 ↦ by
  rw [← baseHInv_baseHVal h hh m e₁, ← baseHInv_baseHVal h hh m e₂, h12]

private theorem eval_ne_zero_of_irreducible {F : Type*} [Field F] {E : F[X]}
    (hE_irr : Irreducible E) (hE_deg : 2 ≤ E.natDegree) (y : F) : E.eval y ≠ 0 := by
  intro hy
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.2 hy
  rcases hE_irr.isUnit_or_isUnit hq with hu | hu
  · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [Polynomial.natDegree_X_sub_C] at hdeg
    exact one_ne_zero hdeg
  · have hdeg : E.natDegree = 1 := by
      rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero y) hu.ne_zero,
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_eq_zero_of_isUnit hu]
    omega

private theorem natDegree_pvPowerRem_le {F : Type*} [Field F] {E : F[X]}
    (hE_mon : E.Monic) (hE_deg : 2 ≤ E.natDegree) (h : ℕ) (f : F[X]) (i : ℕ) :
    (pvPowerRem E h f i).natDegree ≤ E.natDegree - 1 := by
  dsimp [pvPowerRem]
  have hE1 : E ≠ 1 := fun h1 ↦ by rw [h1, natDegree_one] at hE_deg; omega
  have hlt := Polynomial.natDegree_modByMonic_lt (f ^ h ^ i) hE_mon hE1
  omega

private theorem exists_common_pow_div {F : Type*} [Field F] {ι : Type*} (univS : Finset ι)
    (hmem : ∀ e, e ∈ univS) {E : F[X]} (hE_mon : E.Monic) (hE_deg : 2 ≤ E.natDegree)
    {a : ℕ} (ha : 1 ≤ a) (cPoly : ι → F[X])
    (hdeg : ∀ e, (cPoly e).natDegree ≤ a - 1) (hne : ∃ e, cPoly e ≠ 0) :
    ∃ (r : ℕ) (dPoly : ι → F[X]) (e₀ : ι),
      (∀ e, cPoly e = E ^ r * dPoly e) ∧
      (∀ e, (dPoly e).natDegree ≤ a - 1) ∧
      ¬ (E ∣ dPoly e₀) := by
  classical
  have hpow_bound : ∀ (e : ι) (k : ℕ), cPoly e ≠ 0 → E ^ k ∣ cPoly e → k < a := by
    intro e k hce hdvd
    have hle := Polynomial.natDegree_le_of_dvd hdvd hce
    rw [hE_mon.natDegree_pow] at hle
    have hd := hdeg e
    have hk2 : k * 2 ≤ k * E.natDegree := Nat.mul_le_mul_left k hE_deg
    omega
  let valid (e : ι) : Finset ℕ := (Finset.range a).filter fun k ↦ E ^ k ∣ cPoly e
  have hvalid_ne : ∀ e, (valid e).Nonempty := fun e ↦
    ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 ha, by simp⟩⟩
  let mult (e : ι) : ℕ := (valid e).max' (hvalid_ne e)
  have hmult_dvd : ∀ e, E ^ mult e ∣ cPoly e := fun e ↦
    (Finset.mem_filter.1 ((valid e).max'_mem (hvalid_ne e))).2
  have hmult_max : ∀ e, cPoly e ≠ 0 → ¬ (E ^ (mult e + 1) ∣ cPoly e) := by
    intro e hce hdvd
    have hlt : mult e + 1 < a := hpow_bound e (mult e + 1) hce hdvd
    have hle : mult e + 1 ≤ mult e :=
      (valid e).le_max' _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 hlt, hdvd⟩)
    omega
  let nz : Finset ι := univS.filter fun e ↦ cPoly e ≠ 0
  obtain ⟨e₁, he₁⟩ := hne
  have hnz : nz.Nonempty := ⟨e₁, Finset.mem_filter.2 ⟨hmem e₁, he₁⟩⟩
  obtain ⟨e₀, he₀_mem, he₀_min⟩ := nz.exists_min_image mult hnz
  set r := mult e₀
  have hr_dvd : ∀ e, E ^ r ∣ cPoly e := fun e ↦ by
    by_cases hce : cPoly e = 0
    · simp [hce]
    · exact dvd_trans (pow_dvd_pow E (he₀_min e (Finset.mem_filter.2 ⟨hmem e, hce⟩)))
        (hmult_dvd e)
  let dPoly (e : ι) : F[X] := cPoly e /ₘ E ^ r
  have hfac : ∀ e, cPoly e = E ^ r * dPoly e := fun e ↦ by
    have hmod : cPoly e %ₘ E ^ r = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd (hE_mon.pow r)).2 (hr_dvd e)
    have hdiv := Polynomial.modByMonic_add_div (cPoly e) (E ^ r)
    rw [hmod, zero_add] at hdiv
    exact hdiv.symm
  refine ⟨r, dPoly, e₀, hfac, fun e ↦ ?_, fun hdvd ↦ ?_⟩
  · rcases eq_or_ne (dPoly e) 0 with hd0 | hd0
    · simp [hd0]
    · have hc := hdeg e
      rw [hfac e, Polynomial.natDegree_mul (hE_mon.pow r).ne_zero hd0] at hc
      omega
  · apply hmult_max e₀ (Finset.mem_filter.1 he₀_mem).2
    rw [hfac e₀, pow_succ]
    exact mul_dvd_mul_left (E ^ r) hdvd

/-- **Parvaresh–Vardy lossless bipartite expansion**: for any finite field `F`, monic irreducible
`E : F[X]` of degree at least `2`, `h ≥ 2`, and `m ≥ 1` with
`m * (h - 1) * (E.natDegree - 1) < Fintype.card F`, the graph `pvAdj E h m` is an
`(h ^ m, |F|, |F| - m * (h - 1) * (E.natDegree - 1))`-expander. -/
theorem isBipartiteExpander_pvAdj {F : Type*} [Field F] [Fintype F]
    {E : F[X]} (hE_mon : E.Monic) (hE_irr : Irreducible E) (hE_deg : 2 ≤ E.natDegree)
    {h m : ℕ} (hh : 2 ≤ h) (hm : 1 ≤ m)
    (hbound : m * (h - 1) * (E.natDegree - 1) < Fintype.card F) :
    IsBipartiteExpander (pvAdj E h m) (h ^ m) (Fintype.card F)
      ((Fintype.card F - m * (h - 1) * (E.natDegree - 1) : ℕ) : ℝ) := by
  classical
  have _ := hm
  refine ⟨fun f ↦ ?_, fun W hW ↦ ?_⟩
  · have heq : bipartiteNeighbors (pvAdj E h m) f =
        Finset.univ.image (pvNeighbor E h m f) := by
      ext v; simp [pvAdj_iff_exists]
    rw [heq, Finset.card_image_of_injective _ (pvNeighbor_injective E h m f), Finset.card_univ]
  · rcases Nat.eq_zero_or_pos W.card with hW0 | hWpos
    · simp [hW0]
    set a := Fintype.card F - m * (h - 1) * (E.natDegree - 1)
    have ha : 1 ≤ a := by omega
    set S := bipartiteNeighborSet (pvAdj E h m) W
    suffices hnat : a * W.card ≤ S.card by exact_mod_cast hnat
    by_contra hlt
    push Not at hlt
    have hhpos : 0 < h := by omega
    let ExpSet := { e : Fin m → Fin h // baseHVal h m e < W.card }
    have hcard_exp : Fintype.card ExpSet = W.card := by
      have heq : ExpSet ≃ Fin W.card :=
        { toFun := fun e ↦ ⟨baseHVal h m e.val, e.property⟩
          invFun := fun k ↦ ⟨baseHInv h m hhpos k.val, by
            rw [baseHVal_baseHInv h hhpos m k.val (lt_of_lt_of_le k.isLt hW)]
            exact k.isLt⟩
          left_inv := fun e ↦ Subtype.ext (baseHInv_baseHVal h hhpos m e.val)
          right_inv := fun k ↦ Fin.ext
            (baseHVal_baseHInv h hhpos m k.val (lt_of_lt_of_le k.isLt hW)) }
      simpa using Fintype.card_congr heq
    let Idx := Fin a × ExpSet
    let evalBasis (idx : Idx) (v : F × (Fin m → F)) : F :=
      v.1 ^ idx.1.val * ∏ i : Fin m, (v.2 i) ^ (idx.2.val i).val
    let Φ : (Idx → F) →ₗ[F] (S → F) :=
      { toFun := fun c v ↦ ∑ idx : Idx, c idx * evalBasis idx v.val
        map_add' := fun c₁ c₂ ↦ by funext v; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r c ↦ by funext v; simp [mul_assoc, Finset.mul_sum] }
    have hnot_inj : ¬ Function.Injective Φ := by
      intro hinj
      have hfr := LinearMap.finrank_le_finrank_of_injective hinj
      rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin,
        hcard_exp, Fintype.card_coe] at hfr
      omega
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnot_inj
    push Not at hnot_inj
    obtain ⟨c, hc_ker, hc_ne⟩ := hnot_inj
    rw [LinearMap.mem_ker] at hc_ker
    let cPoly (e : ExpSet) : F[X] := ∑ j : Fin a, C (c (j, e)) * X ^ j.val
    have hcPoly_deg : ∀ e, (cPoly e).natDegree ≤ a - 1 := fun e ↦ by
      refine (natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      exact ⟨Nat.zero_le _, fun j _ ↦ (natDegree_C_mul_X_pow_le _ _).trans (by omega)⟩
    have hcPoly_ne : ∃ e, cPoly e ≠ 0 := by
      obtain ⟨⟨j₁, e₁⟩, hne₁⟩ := Function.ne_iff.1 hc_ne
      refine ⟨e₁, fun h0 ↦ hne₁ ?_⟩
      have hcoeff := congrArg (fun p : F[X] ↦ p.coeff j₁.val) h0
      simp only [cPoly, Polynomial.finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero,
        mul_ite, mul_one, mul_zero] at hcoeff
      rw [Finset.sum_eq_single j₁
        (fun j _ hne ↦ by have : j₁.val ≠ j.val := fun h ↦ hne (Fin.ext h.symm); simp [this])
        (fun hm' ↦ absurd (Finset.mem_univ _) hm')] at hcoeff
      simpa using hcoeff
    obtain ⟨r, dPoly, e₀, hfac, hdPoly_deg, hndvd⟩ :=
      exists_common_pow_div Finset.univ Finset.mem_univ hE_mon hE_deg ha cPoly hcPoly_deg hcPoly_ne
    let termPoly (f : PvLeft F E) (e : ExpSet) : F[X] :=
      ∏ i : Fin m, (pvPowerRem E h f.val i.val) ^ (e.val i).val
    let Pf (f : PvLeft F E) : F[X] := ∑ e : ExpSet, dPoly e * termPoly f e
    have hPf_zero : ∀ f ∈ W, Pf f = 0 := by
      intro f hf
      have hdeg_lt : (Pf f).natDegree < Fintype.card F := by
        refine ((natDegree_sum_le _ _).trans ?_).trans_lt
          (show a - 1 + m * (h - 1) * (E.natDegree - 1) < Fintype.card F by omega)
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le _,
          fun e _ ↦ natDegree_mul_le.trans (Nat.add_le_add (hdPoly_deg e) ?_)⟩
        calc (termPoly f e).natDegree
            ≤ ∑ i : Fin m, ((pvPowerRem E h f.val i.val) ^ (e.val i).val).natDegree :=
              Polynomial.natDegree_prod_le _ _
          _ ≤ ∑ _i : Fin m, (h - 1) * (E.natDegree - 1) := by
              refine Finset.sum_le_sum fun i _ ↦ Polynomial.natDegree_pow_le.trans ?_
              have hei : (e.val i).val ≤ h - 1 := by have := (e.val i).isLt; omega
              exact Nat.mul_le_mul hei (natDegree_pvPowerRem_le hE_mon hE_deg h f.val i.val)
          _ = m * (h - 1) * (E.natDegree - 1) := by simp [mul_assoc]
      have heval_zero : ∀ y : F, (Pf f).eval y = 0 := by
        intro y
        have hvS : pvNeighbor E h m f y ∈ S := mem_bipartiteNeighborSet.2 ⟨f, hf, rfl⟩
        have hΦ : (∑ j : Fin a, ∑ e : ExpSet,
            c (j, e) * evalBasis (j, e) (pvNeighbor E h m f y)) = 0 := by
          have h0 : (∑ idx : Fin a × ExpSet,
              c idx * evalBasis idx (pvNeighbor E h m f y)) = 0 :=
            congrFun hc_ker ⟨pvNeighbor E h m f y, hvS⟩
          rwa [Fintype.sum_prod_type] at h0
        have hrewrite :
            (∑ j : Fin a, ∑ e : ExpSet, c (j, e) * evalBasis (j, e) (pvNeighbor E h m f y)) =
              E.eval y ^ r * (Pf f).eval y := by
          have hPf_ev : (Pf f).eval y = ∑ e : ExpSet, (dPoly e).eval y * (termPoly f e).eval y := by
            dsimp only [Pf]; rw [← Polynomial.coe_evalRingHom, map_sum]; simp
          rw [Finset.sum_comm, hPf_ev, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          have hce : (cPoly e).eval y = ∑ j : Fin a, c (j, e) * y ^ j.val := by
            dsimp only [cPoly]; rw [← Polynomial.coe_evalRingHom, map_sum]; simp
          have hte : (termPoly f e).eval y =
              ∏ i : Fin m, ((pvPowerRem E h f.val i.val).eval y) ^ (e.val i).val := by
            simp [termPoly, Polynomial.eval_prod]
          have hfe : (cPoly e).eval y = E.eval y ^ r * (dPoly e).eval y := by
            rw [hfac e, Polynomial.eval_mul, Polynomial.eval_pow]
          calc (∑ j : Fin a, c (j, e) * evalBasis (j, e) (pvNeighbor E h m f y))
              = (∑ j : Fin a, c (j, e) * y ^ j.val) *
                  ∏ i : Fin m, ((pvPowerRem E h f.val i.val).eval y) ^ (e.val i).val := by
                simp only [evalBasis, pvNeighbor, Finset.sum_mul, mul_assoc]
            _ = E.eval y ^ r * ((dPoly e).eval y * (termPoly f e).eval y) := by
                rw [← hce, ← hte, hfe, mul_assoc]
        rw [hrewrite] at hΦ
        exact (mul_eq_zero.1 hΦ).resolve_left
          (pow_ne_zero r (eval_ne_zero_of_irreducible hE_irr hE_deg y))
      by_contra hne0
      have hsub : (Finset.univ : Finset F).val ≤ (Pf f).roots := by
        rw [Multiset.le_iff_count]
        intro y
        rw [Multiset.count_eq_of_nodup Finset.univ.nodup]
        simp only [Finset.mem_val, Finset.mem_univ, ↓reduceIte]
        exact Nat.succ_le_of_lt
          (Multiset.count_pos.2 ((Polynomial.mem_roots hne0).2 (heval_zero y)))
      have hcards : Fintype.card F ≤ (Pf f).natDegree :=
        (Multiset.card_le_card hsub).trans (Polynomial.card_roots' (Pf f))
      omega
    have : Fact (Irreducible E) := ⟨hE_irr⟩
    let R : (AdjoinRoot E)[X] :=
      ∑ e : ExpSet, C (AdjoinRoot.mk E (dPoly e)) * X ^ baseHVal h m e.val
    have hR_ne : R ≠ 0 := by
      intro h0
      have hcoeff := congrArg (fun p : (AdjoinRoot E)[X] ↦ p.coeff (baseHVal h m e₀.val)) h0
      simp only [R, Polynomial.finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero,
        mul_ite, mul_one, mul_zero] at hcoeff
      rw [Finset.sum_eq_single e₀
        (fun e _ hne ↦ by
          have : baseHVal h m e₀.val ≠ baseHVal h m e.val := fun heq ↦
            hne (Subtype.ext (baseHVal_injective h m hhpos heq.symm))
          simp [this])
        (fun hm' ↦ absurd (Finset.mem_univ _) hm')] at hcoeff
      simp only [↓reduceIte] at hcoeff
      exact hndvd (AdjoinRoot.mk_eq_zero.1 hcoeff)
    have hR_deg : R.natDegree < W.card := by
      refine (natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      exact ⟨hWpos, fun e _ ↦ (natDegree_C_mul_X_pow_le _ _).trans_lt e.property⟩
    have hmk_rem : ∀ (f : F[X]) (i : ℕ),
        AdjoinRoot.mk E (pvPowerRem E h f i) = AdjoinRoot.mk E f ^ h ^ i := fun f i ↦ by
      have hmk := congrArg (AdjoinRoot.mk E) (Polynomial.modByMonic_add_div (f ^ h ^ i) E)
      simpa only [pvPowerRem, map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero,
        map_pow] using hmk
    have hR_root : ∀ f ∈ W, R.eval (AdjoinRoot.mk E f.val) = 0 := fun f hf ↦ by
      have h0 := congrArg (AdjoinRoot.mk E) (hPf_zero f hf)
      simp only [Pf, map_zero, map_sum, map_mul] at h0
      have hRev : R.eval (AdjoinRoot.mk E f.val) =
          ∑ e : ExpSet, AdjoinRoot.mk E (dPoly e) * AdjoinRoot.mk E f.val ^ baseHVal h m e.val := by
        dsimp only [R]; rw [← Polynomial.coe_evalRingHom, map_sum]; simp
      rw [hRev, ← h0]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      congr 1
      simp only [termPoly, map_prod, map_pow, hmk_rem, ← pow_mul]
      have hcomm : (∑ x : Fin m, h ^ x.val * (e.val x).val) = baseHVal h m e.val :=
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [← hcomm, Finset.prod_pow_eq_pow_sum]
    have hmk_inj : Function.Injective (fun f : PvLeft F E ↦ AdjoinRoot.mk E f.val) := by
      intro f₁ f₂ h12
      dsimp only at h12
      apply Subtype.ext
      have hdvd : E ∣ f₁.val - f₂.val :=
        AdjoinRoot.mk_eq_zero.1 (by rw [map_sub, h12, sub_self])
      by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd hdvd (sub_ne_zero.2 hne)
      have hlt' :=
        (Polynomial.natDegree_sub_le f₁.val f₂.val).trans_lt (max_lt f₁.property f₂.property)
      omega
    let rootsSet : Finset (AdjoinRoot E) := W.image fun f ↦ AdjoinRoot.mk E f.val
    have hsub : rootsSet.val ≤ R.roots := by
      rw [Multiset.le_iff_count]
      intro α
      rw [Multiset.count_eq_of_nodup rootsSet.nodup]
      by_cases hα : α ∈ rootsSet
      · simp only [Finset.mem_val, hα, ↓reduceIte]
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hα
        exact Nat.succ_le_of_lt
          (Multiset.count_pos.2 ((Polynomial.mem_roots hR_ne).2 (hR_root f hf)))
      · simp [hα]
    have hcard_roots : W.card ≤ R.natDegree :=
      calc W.card = rootsSet.card := (Finset.card_image_of_injective W hmk_inj).symm
        _ ≤ R.roots.card := Multiset.card_le_card hsub
        _ ≤ R.natDegree := Polynomial.card_roots' R
    omega

/-- Bipartite vertex expansion predicate: every left subset of size at most `r` has at least
`c * |S|` right neighbors. -/
@[expose] def IsVertexExpander {U V : Type*} [Fintype V] (adj : U → V → Prop)
    (r : ℕ) (c : ℝ) : Prop :=
  ∀ S : Finset U, S.card ≤ r → c * (S.card : ℝ) ≤ ((bipartiteNeighborSet adj S).card : ℝ)

/-- Compatibility bridge: `pvAdj E h m` satisfies `IsVertexExpander`. -/
theorem isVertexExpander_pvAdj {F : Type*} [Field F] [Fintype F]
    {E : F[X]} {h m : ℕ}
    (hE_mon : E.Monic) (hE_irr : Irreducible E) (hE_deg : 2 ≤ E.natDegree)
    (hh : 2 ≤ h) (hm : 1 ≤ m)
    (hbound : m * (h - 1) * (E.natDegree - 1) < Fintype.card F) :
    IsVertexExpander (pvAdj E h m) (h ^ m)
      ((Fintype.card F - m * (h - 1) * (E.natDegree - 1) : ℕ) : ℝ) := by
  classical
  exact (isBipartiteExpander_pvAdj hE_mon hE_irr hE_deg hh hm hbound).2

/-- Pulling back a bipartite expander along a left injection `ιL` and a right equivalence `eR`
preserves expansion (and allows tightening `r' ≤ r` and `c' ≤ c`). -/
theorem isBipartiteExpander_pullback {U V U' V' : Type*} [Fintype V] [Fintype V']
    {adj : U → V → Prop} {r r' k : ℕ} {c c' : ℝ}
    (hexp : IsBipartiteExpander adj r k c)
    (ιL : U' → U) (hιL : Function.Injective ιL) (eR : V ≃ V')
    (hr : r' ≤ r) (hc : c' ≤ c) :
    IsBipartiteExpander (fun u' v' ↦ adj (ιL u') (eR.symm v')) r' k c' := by
  classical
  refine ⟨fun u' ↦ ?_, fun W' hW' ↦ ?_⟩
  · have heq : bipartiteNeighbors (fun u' v' ↦ adj (ιL u') (eR.symm v')) u' =
        (bipartiteNeighbors adj (ιL u')).image eR := by
      ext v'
      simp only [mem_bipartiteNeighbors, Finset.mem_image]
      exact ⟨fun h ↦ ⟨eR.symm v', h, eR.apply_symm_apply v'⟩,
        fun ⟨v, hv, hvv'⟩ ↦ by subst hvv'; simpa using hv⟩
    rw [heq, Finset.card_image_of_injective _ eR.injective, hexp.1 (ιL u')]
  · have heq : bipartiteNeighborSet (fun u' v' ↦ adj (ιL u') (eR.symm v')) W' =
        (bipartiteNeighborSet adj (W'.image ιL)).image eR := by
      ext v'
      simp only [mem_bipartiteNeighborSet, Finset.mem_image]
      exact ⟨fun ⟨u', hu', hadj⟩ ↦
          ⟨eR.symm v', ⟨ιL u', ⟨u', hu', rfl⟩, hadj⟩, eR.apply_symm_apply v'⟩,
        fun ⟨v, ⟨_, ⟨u', hu', rfl⟩, hadj⟩, hvv'⟩ ↦ by
          subst hvv'; exact ⟨u', hu', by simpa using hadj⟩⟩
    have hcardW : (W'.image ιL).card = W'.card := Finset.card_image_of_injective W' hιL
    rw [heq, Finset.card_image_of_injective _ eR.injective]
    calc c' * (W'.card : ℝ)
        ≤ c * (W'.card : ℝ) := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)
      _ = c * ((W'.image ιL).card : ℝ) := by rw [hcardW]
      _ ≤ ((bipartiteNeighborSet adj (W'.image ιL)).card : ℝ) :=
          hexp.2 _ (hcardW.le.trans (hW'.trans hr))

end AlgebraicExpansion

/-! ### Little-Endian Bit Words and Explicit Bipartite Graph Families -/

section ExplicitFamilies

open _root_.Computability PaperLib.Computability BooleanCircuit

/-- Length-`n` Boolean bit-string. -/
abbrev BitString (n : ℕ) : Type := Fin n → Bool

/-- Canonical LSB-first binary embedding of natural numbers into bit strings. -/
@[expose] def encNat : ℕ ↪ List Bool :=
  ⟨encodeBinaryNat, encodeBinaryNat_injective⟩

/-- Prefix-free binary embedding of triples of natural numbers. -/
@[expose] def encNat3 : ℕ × ℕ × ℕ ↪ List Bool :=
  encPair encNat (encPair encNat encNat)

/-- Low `w` binary bits of `n` in little-endian order. -/
@[expose] def lowBits (w n : ℕ) : List Bool :=
  (List.range w).map n.testBit

/-- Little-endian natural number value of a list of bits (`bit 0` is least significant). -/
@[expose] def lsbValue (word : List Bool) : ℕ :=
  evalBits word

@[simp]
theorem lsbValue_nil : lsbValue [] = 0 := rfl

@[simp]
theorem lsbValue_cons (b : Bool) (l : List Bool) :
    lsbValue (b :: l) = 2 * lsbValue l + b.toNat := by
  cases b <;> simp [lsbValue, evalBits_cons, Nat.add_comm]

/-- `lsbValue l` is strictly less than `2 ^ l.length`. -/
theorem lsbValue_lt_two_pow (l : List Bool) : lsbValue l < 2 ^ l.length :=
  evalBits_lt_two_pow l

/-- The `i`-th binary bit of `lsbValue l` is `l.getD i false`. -/
theorem testBit_lsbValue (l : List Bool) (i : ℕ) :
    (lsbValue l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp
  | cons b l ih =>
    cases i with
    | zero => cases b <;> simp [Nat.testBit_zero]
    | succ i =>
      rw [lsbValue_cons, Nat.testBit_succ]
      have hdiv : (2 * lsbValue l + b.toNat) / 2 = lsbValue l := by
        cases b <;> dsimp [Bool.toNat] <;> omega
      rw [hdiv, ih i]
      simp

/-- Taking the low `w` bits of `n` and decoding recovers `n % 2 ^ w`. -/
theorem lsbValue_lowBits (w n : ℕ) :
    lsbValue (lowBits w n) = n % 2 ^ w := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lsbValue, Nat.testBit_mod_two_pow]
  by_cases hi : i < w
  · simp [lowBits, List.getD_eq_getElem?_getD, hi]
  · have hlen : (lowBits w n).length ≤ i := by simp [lowBits]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]
    simp [hi]

/-- When `n < 2 ^ w`, `lsbValue (lowBits w n) = n`. -/
theorem lsbValue_lowBits_of_lt {w n : ℕ} (hn : n < 2 ^ w) :
    lsbValue (lowBits w n) = n := by
  rw [lsbValue_lowBits, Nat.mod_eq_of_lt hn]

/-- Encoding `lsbValue l` at width `l.length` recovers `l`. -/
theorem lowBits_lsbValue (l : List Bool) :
    lowBits l.length (lsbValue l) = l := by
  refine List.ext_getElem (by simp [lowBits]) fun i _ h₂ ↦ ?_
  have htb := testBit_lsbValue l i
  simp only [lowBits, List.getElem_map, List.getElem_range]
  simpa [List.getD_eq_getElem?_getD, h₂] using htb

/-- `lsbValue` is injective on words of equal length. -/
theorem lsbValue_injective_of_length {l₁ l₂ : List Bool} (hlen : l₁.length = l₂.length)
    (hval : lsbValue l₁ = lsbValue l₂) : l₁ = l₂ := by
  rw [← lowBits_lsbValue l₁, ← lowBits_lsbValue l₂, hlen, hval]

/-- Decoding `n.bits` in little-endian recovers `n`. -/
@[simp]
theorem lsbValue_bits (n : ℕ) : lsbValue n.bits = n := by
  induction n using Nat.binaryRec with
  | zero => simp
  | bit b k ih =>
    by_cases h : b = false ∧ k = 0
    · rcases h with ⟨rfl, rfl⟩; simp
    · rw [Nat.bits_append_bit k b (fun hk ↦ by cases b <;> simp_all), lsbValue_cons, ih]
      cases b <;> simp [Nat.bit]

/-- `lsbValue` is computable in polynomial time from `encBits` to `encNat`. -/
theorem computableInPolyTime_lsbValue :
    MultiTapePolyTime lsbValue encBits encNat :=
  computableInPolyTime_of_multiTape_word computableInPolyTime_normBits fun w ↦ by
    simpa [encNat, encBits, lsbValue] using (normBits_eq_encodeBinaryNat w).symm

/-- A family of left-regular bipartite graphs `{G_n = (U_n, V_n, E_n)}_{n : ℕ}` whose neighbor map
`(n, u, j) ↦ v` is computable in polynomial time on binary encodings. When `n ≤ leftSize n`, the
runtime is polynomial in `log |U_n|`. -/
structure ExplicitBipartiteFamily where
  /-- Number of left vertices `|U_n|` at index `n`. -/
  leftSize : ℕ → ℕ
  /-- Number of right vertices `|V_n|` at index `n`. -/
  rightSize : ℕ → ℕ
  /-- Left degree `d_n` at index `n`. -/
  leftDeg : ℕ → ℕ
  /-- Neighbor function returning the `j`-th right neighbor of left vertex `u` in `G_n`. -/
  neighbor : ℕ → ℕ → ℕ → ℕ
  /-- Every neighbor index lies strictly below `rightSize n`. -/
  neighbor_lt : ∀ n u j, u < leftSize n → j < leftDeg n → neighbor n u j < rightSize n
  /-- For each left vertex `u < leftSize n`, its `leftDeg n` neighbors are pairwise distinct. -/
  neighbor_injOn : ∀ n u, u < leftSize n → Set.InjOn (neighbor n u) { j | j < leftDeg n }
  /-- Polynomial-time computability of `(n, u, j) ↦ neighbor n u j` in binary. -/
  polyTime : MultiTapePolyTime (fun p : ℕ × ℕ × ℕ ↦ neighbor p.1 p.2.1 p.2.2) encNat3 encNat

/-- Typed neighbor map `Fin (G.leftSize n) → Fin (G.leftDeg n) → Fin (G.rightSize n)`. -/
@[expose] def ExplicitBipartiteFamily.neighborFin (G : ExplicitBipartiteFamily) (n : ℕ)
    (u : Fin (G.leftSize n)) (j : Fin (G.leftDeg n)) : Fin (G.rightSize n) :=
  ⟨G.neighbor n u.val j.val, G.neighbor_lt n u.val j.val u.isLt j.isLt⟩

/-- Underlying natural-number index of `G.neighborFin n u j`. -/
@[simp] theorem ExplicitBipartiteFamily.val_neighborFin (G : ExplicitBipartiteFamily) (n : ℕ)
    (u : Fin (G.leftSize n)) (j : Fin (G.leftDeg n)) :
    (G.neighborFin n u j).val = G.neighbor n u.val j.val :=
  rfl

/-- Adjacency relation of the `n`-th graph in an `ExplicitBipartiteFamily`. -/
@[expose] def ExplicitBipartiteFamily.adj (G : ExplicitBipartiteFamily) (n : ℕ)
    (u : Fin (G.leftSize n)) (v : Fin (G.rightSize n)) : Prop :=
  ∃ j : Fin (G.leftDeg n), G.neighborFin n u j = v

/-- Characterization of `G.adj n u v` via edge labels and raw neighbor indices. -/
theorem ExplicitBipartiteFamily.adj_iff (G : ExplicitBipartiteFamily) (n : ℕ)
    (u : Fin (G.leftSize n)) (v : Fin (G.rightSize n)) :
    G.adj n u v ↔ ∃ j : Fin (G.leftDeg n), G.neighbor n u.val j.val = v.val := by
  simp [ExplicitBipartiteFamily.adj, Fin.ext_iff]

/-- Every left vertex of `G.adj n` has exact degree `G.leftDeg n`. -/
theorem ExplicitBipartiteFamily.card_neighbors (G : ExplicitBipartiteFamily) (n : ℕ)
    (u : Fin (G.leftSize n)) :
    (bipartiteNeighbors (G.adj n) u).card = G.leftDeg n := by
  classical
  have hinj : Function.Injective (G.neighborFin n u) := fun j₁ j₂ h ↦
    Fin.ext (G.neighbor_injOn n u.val u.isLt j₁.isLt j₂.isLt (congrArg Fin.val h))
  have heq : bipartiteNeighbors (G.adj n) u = Finset.univ.image (G.neighborFin n u) := by
    ext v; simp [ExplicitBipartiteFamily.adj]
  rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_fin]

private abbrev PvCtrlIn {tm : Turing.FinTM2} (M : MicroCompiled tm) : Type :=
  Fin (microBCtrl M) ⊕ (Fin M.nK × Fin (microBSym M))

private abbrev PvCellIn {tm : Turing.FinTM2} (M : MicroCompiled tm) : Type :=
  Fin (microBCtrl M) ⊕ (Fin 3 × Fin (microBSym M))

private abbrev PvLayerIdx {tm : Turing.FinTM2} (M : MicroCompiled tm) (S : ℕ) : Type :=
  Fin (microBCtrl M) ⊕ (Fin M.nK × Fin S × Fin (microBSym M))

private def pvNextCtrlBitFn {tm : Turing.FinTM2} (M : MicroCompiled tm) (b : Fin (microBCtrl M))
    (w : PvCtrlIn M → Bool) : Bool :=
  let c0 := decodeCtrlBits M.nPC M.nσ (fun i ↦ w (.inl i))
  let top : Fin M.nK → Option (Fin M.C) := fun k ↦ decodeOptFinBits M.C (fun i ↦ w (.inr (k, i)))
  let hs : Option (Fin M.C) :=
    match c0.1 with
    | none => none
    | some pc => match M.prog pc with | .peek k _ _ | .pop k _ _ => top k | _ => none
  match c0.2 with
  | some v0 => let nxt := microStepCtrl M.prog c0.1 v0 hs; encodeCtrlBits M.nPC M.nσ nxt.1 nxt.2 b
  | none => false

private def pvNextCellBitFn {tm : Turing.FinTM2} (M : MicroCompiled tm) (k : Fin M.nK)
    (isZero : Bool) (b : Fin (microBSym M)) (w : PvCellIn M → Bool) : Bool :=
  let c0 := decodeCtrlBits M.nPC M.nσ (fun i ↦ w (.inl i))
  let left := decodeOptFinBits M.C (fun i ↦ w (.inr (0, i)))
  let cur := decodeOptFinBits M.C (fun i ↦ w (.inr (1, i)))
  let right := decodeOptFinBits M.C (fun i ↦ w (.inr (2, i)))
  let nxtSym : Option (Fin M.C) :=
    match c0.1, c0.2 with
    | none, some _ => cur
    | some pc, some v0 =>
      match M.prog pc with
      | .push k' f _ => if k' = k then (if isZero then some (f v0) else left) else cur
      | .pop k' _ _ => if k' = k then right else cur
      | _ => cur
    | _, _ => none
  encodeOptFinBits M.C nxtSym b

private noncomputable def pvCtrlStepCircuit {tm : Turing.FinTM2} (M : MicroCompiled tm)
    (b : Fin (microBCtrl M)) : Circuit (PvCtrlIn M) :=
  dnfCircuit (pvNextCtrlBitFn M b)

private noncomputable def pvCellStepCircuit {tm : Turing.FinTM2} (M : MicroCompiled tm)
    (k : Fin M.nK) (isZero : Bool) (b : Fin (microBSym M)) : Circuit (PvCellIn M) :=
  dnfCircuit (pvNextCellBitFn M k isZero b)

private def pvMaxCellBitGates {tm : Turing.FinTM2} (M : MicroCompiled tm) : ℕ :=
  2 ^ Fintype.card (PvCellIn M) * (2 * Fintype.card (PvCellIn M) + 1)

private lemma size_pvCellStepCircuit_le {tm : Turing.FinTM2} (M : MicroCompiled tm) (k : Fin M.nK)
    (z : Bool) (b : Fin (microBSym M)) :
    (pvCellStepCircuit M k z b).size ≤ pvMaxCellBitGates M := by
  dsimp only [pvCellStepCircuit, pvMaxCellBitGates]
  refine (size_dnfCircuit_le_card_filter (pvNextCellBitFn M k z b)).trans ?_
  refine Nat.mul_le_mul_right _ ?_
  calc (Finset.univ.filter fun a : PvCellIn M → Bool ↦ pvNextCellBitFn M k z b a = true).card
      ≤ (Finset.univ : Finset (PvCellIn M → Bool)).card := Finset.card_le_univ _
    _ = 2 ^ Fintype.card (PvCellIn M) := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool]

private noncomputable def pvCtrlLayerGates {tm : Turing.FinTM2} (M : MicroCompiled tm) : ℕ :=
  ∑ b : Fin (microBCtrl M), (pvCtrlStepCircuit M b).size

private def pvInitNegGates (m : ℕ) : GateArray (Fin m) :=
  ⟨m, fun k ↦ .compl (.input k)⟩

private lemma wireVal_pvInitNegGates_gate (m : ℕ) (x : Fin m → Bool) (i : Fin m) :
    (pvInitNegGates m).wireVal x le_rfl (.gate ⟨i.val, i.isLt⟩) = !(x i) := by
  let C : Circuit (Fin m) := ⟨m, fun k ↦ .compl (.input k), .const false⟩
  change C.gateVal x ⟨i.val, i.isLt⟩ = !(x i)
  rw [C.gateVal_eq]; rfl

private def pvInputBitWire {m : ℕ} (bF bT : Bool) (i : Fin m) :
    Wire (Fin m) (pvInitNegGates m).size :=
  match bF, bT with
  | false, false => .const false
  | true, true => .const true
  | false, true => .input i
  | true, false => .gate ⟨i.val, i.isLt⟩

private lemma wireVal_pvInputBitWire {m : ℕ} (bF bT : Bool) (x : Fin m → Bool) (i : Fin m) :
    (pvInitNegGates m).wireVal x le_rfl (pvInputBitWire bF bT i) = (if x i then bT else bF) := by
  cases bF <;> cases bT
  · rw [pvInputBitWire, GateArray.wireVal_const_bool]; cases x i <;> rfl
  · rw [pvInputBitWire, GateArray.wireVal_input]; cases x i <;> rfl
  · rw [pvInputBitWire, wireVal_pvInitNegGates_gate]; cases x i <;> rfl
  · rw [pvInputBitWire, GateArray.wireVal_const_bool]; cases x i <;> rfl

private def pvInitLayerWires {α β γ : Type} {ea : α → List Bool} {eb : β → List γ} {f : α → β}
    (MV : Turing.TM2ComputableInPolyTime ea eb f) (M : MicroCompiled MV.tm) (m S : ℕ) :
    PvLayerIdx M S → Wire (Fin m) (pvInitNegGates m).size
  | .inl b => .const (encodeCtrlBits M.nPC M.nσ (some M.pcMain) M.vInit b)
  | .inr (k, j, b) =>
    if k = M.eK MV.tm.k₀ then
      if hj : j.val < m then
        pvInputBitWire
          (encodeOptFinBits M.C (some (M.inSym (MV.inputAlphabet.invFun false))) b)
          (encodeOptFinBits M.C (some (M.inSym (MV.inputAlphabet.invFun true))) b) ⟨j.val, hj⟩
      else .const (encodeOptFinBits M.C none b)
    else .const (encodeOptFinBits M.C none b)

private abbrev pvLayerInType {tm : Turing.FinTM2} (M : MicroCompiled tm) (S : ℕ) :
    PvLayerIdx M S → Type
  | .inl _ => PvCtrlIn M
  | .inr _ => PvCellIn M

private noncomputable def pvLayerSubcircuit {tm : Turing.FinTM2} (M : MicroCompiled tm) (S : ℕ) :
    (idx : PvLayerIdx M S) → Circuit (pvLayerInType M S idx)
  | .inl b => pvCtrlStepCircuit M b
  | .inr (k, j, b) => pvCellStepCircuit M k (decide (j.val = 0)) b

private def pvLayerWireMap {tm : Turing.FinTM2} (M : MicroCompiled tm) {m S : ℕ} (hS : 0 < S)
    (G : GateArray (Fin m)) (prev : PvLayerIdx M S → Wire (Fin m) G.size) :
    (idx : PvLayerIdx M S) → pvLayerInType M S idx → Wire (Fin m) G.size
  | .inl _, .inl c => prev (.inl c)
  | .inl _, .inr (k, s) => prev (.inr (k, ⟨0, hS⟩, s))
  | .inr _, .inl c => prev (.inl c)
  | .inr (k, j, _), .inr (r, s) =>
    if r.val = 0 then
      if _ : j.val = 0 then .const (encodeOptFinBits M.C none s)
      else prev (.inr (k, ⟨j.val - 1, by have := j.isLt; omega⟩, s))
    else if r.val = 1 then prev (.inr (k, j, s))
    else
      if hj1 : j.val + 1 < S then prev (.inr (k, ⟨j.val + 1, hj1⟩, s))
      else .const (encodeOptFinBits M.C none s)

private noncomputable def pvStepLayerFamily {tm : Turing.FinTM2} (M : MicroCompiled tm) {m S : ℕ}
    (hS : 0 < S) (G : GateArray (Fin m)) (prev : PvLayerIdx M S → Wire (Fin m) G.size) :
    Σ G' : GateArray (Fin m), PvLayerIdx M S → Wire (Fin m) G'.size :=
  ⟨G.appendFintype (pvLayerSubcircuit M S) (pvLayerWireMap M hS G prev),
   G.appendFintypeOut (pvLayerSubcircuit M S) (pvLayerWireMap M hS G prev)⟩

private noncomputable def pvUnrollLayers {α β γ : Type} {ea : α → List Bool} {eb : β → List γ}
    {f : α → β} (MV : Turing.TM2ComputableInPolyTime ea eb f)
    (M : MicroCompiled MV.tm) (m S : ℕ) (hS : 0 < S) :
    ℕ → Σ G : GateArray (Fin m), PvLayerIdx M S → Wire (Fin m) G.size
  | 0 => ⟨pvInitNegGates m, pvInitLayerWires MV M m S⟩
  | t + 1 => let cur := pvUnrollLayers MV M m S hS t; pvStepLayerFamily M hS cur.1 cur.2

private lemma size_pvStepLayerFamily_le {tm : Turing.FinTM2} (M : MicroCompiled tm) {m S : ℕ}
    (hS : 0 < S) (G : GateArray (Fin m)) (prev : PvLayerIdx M S → Wire (Fin m) G.size) :
    (pvStepLayerFamily M hS G prev).1.size ≤
      G.size + (pvCtrlLayerGates M + M.nK * S * microBSym M * pvMaxCellBitGates M) := by
  dsimp only [pvStepLayerFamily]
  rw [GateArray.size_appendFintype, Fintype.sum_sum_type]
  have hctrl : (∑ b : Fin (microBCtrl M), (pvLayerSubcircuit M S (.inl b)).size) =
      pvCtrlLayerGates M := rfl
  have hcell : (∑ p : Fin M.nK × Fin S × Fin (microBSym M),
      (pvLayerSubcircuit M S (.inr p)).size) ≤
      M.nK * S * microBSym M * pvMaxCellBitGates M := by
    calc _ ≤ ∑ _p : Fin M.nK × Fin S × Fin (microBSym M), pvMaxCellBitGates M :=
          Finset.sum_le_sum fun p _ ↦ size_pvCellStepCircuit_le M p.1 _ p.2.2
      _ = M.nK * S * microBSym M * pvMaxCellBitGates M := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            smul_eq_mul, mul_assoc]
  omega

private lemma size_pvUnrollLayers_le {α β γ : Type} {ea : α → List Bool} {eb : β → List γ}
    {f : α → β} (MV : Turing.TM2ComputableInPolyTime ea eb f)
    (M : MicroCompiled MV.tm) (m S : ℕ) (hS : 0 < S) (t : ℕ) :
    (pvUnrollLayers MV M m S hS t).1.size ≤
      m + t * (pvCtrlLayerGates M + M.nK * S * microBSym M * pvMaxCellBitGates M) := by
  induction t with
  | zero => simp [pvUnrollLayers, pvInitNegGates]
  | succ t ih =>
    dsimp only [pvUnrollLayers]
    have hstep := size_pvStepLayerFamily_le M hS (pvUnrollLayers MV M m S hS t).1
      (pvUnrollLayers MV M m S hS t).2
    rw [Nat.succ_mul]; omega

private lemma wireVal_pvUnrollLayers {α β γ : Type} {ea : α → List Bool} {eb : β → List γ}
    {f : α → β} (MV : Turing.TM2ComputableInPolyTime ea eb f)
    (M : MicroCompiled MV.tm) (m S : ℕ) (hS : 0 < S) (x : Fin m → Bool) :
    let initCfg : MicroCfg (Fin M.nK) (Fin M.nPC) (Fin M.nσ) (Fin M.C) :=
      (some M.pcMain, M.vInit, fun k ↦ if k = M.eK MV.tm.k₀ then
        ((List.ofFn x).map MV.inputAlphabet.invFun).map M.inSym else [])
    ∀ (t : ℕ), m + t ≤ S →
      let cfg := (microStep M.prog)^[t] initCfg
      let cur := pvUnrollLayers MV M m S hS t
      (∀ b : Fin (microBCtrl M),
        cur.1.wireVal x le_rfl (cur.2 (.inl b)) = encodeCtrlBits M.nPC M.nσ cfg.1 cfg.2.1 b) ∧
      (∀ (k : Fin M.nK) (j : Fin S) (b : Fin (microBSym M)),
        cur.1.wireVal x le_rfl (cur.2 (.inr (k, j, b))) =
          encodeOptFinBits M.C (cfg.2.2 k)[j.val]? b) := by
  intro initCfg t hmt
  induction t with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pvUnrollLayers]
    refine ⟨fun b ↦ GateArray.wireVal_const_bool _ _ _ _, fun k j b ↦ ?_⟩
    dsimp only [pvInitLayerWires, initCfg]
    by_cases hk : k = M.eK MV.tm.k₀
    · simp only [hk, ↓reduceIte]
      by_cases hj : j.val < m
      · simp only [hj, ↓reduceDIte, wireVal_pvInputBitWire]
        have hget : (((List.ofFn x).map MV.inputAlphabet.invFun).map M.inSym)[j.val]? =
            some (M.inSym (MV.inputAlphabet.invFun (x ⟨j.val, hj⟩))) := by simp [hj]
        rw [hget]; cases x ⟨j.val, hj⟩ <;> rfl
      · simp only [hj, ↓reduceDIte, GateArray.wireVal_const_bool]
        rw [List.getElem?_eq_none (by simp; omega)]
    · simp [hk]
  | succ t ih =>
    obtain ⟨ihCtrl, ihCell⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    set cfg := (microStep M.prog)^[t] initCfg
    rw [microStep_def]
    have hlen : ∀ k : Fin M.nK, (cfg.2.2 k).length ≤ m + t := fun k ↦ by
      have h0 : (initCfg.2.2 k).length ≤ m := by dsimp only [initCfg]; split_ifs <;> simp
      exact (length_iterate_microStep_le M.prog initCfg t k).trans (by omega)
    dsimp only [pvUnrollLayers, pvStepLayerFamily]
    set cur := pvUnrollLayers MV M m S hS t
    refine ⟨fun b ↦ ?_, fun k j b ↦ ?_⟩
    · rw [GateArray.wireVal_appendFintypeOut]
      dsimp only [pvLayerSubcircuit, pvCtrlStepCircuit, pvLayerWireMap]
      rw [eval_dnfCircuit]; dsimp only [pvNextCtrlBitFn]
      have hc : (fun i ↦ cur.1.wireVal x le_rfl (cur.2 (.inl i))) =
          encodeCtrlBits M.nPC M.nσ cfg.1 cfg.2.1 := funext ihCtrl
      have htop : ∀ k : Fin M.nK, (fun i ↦ cur.1.wireVal x le_rfl (cur.2 (.inr (k, ⟨0, hS⟩, i)))) =
          encodeOptFinBits M.C (cfg.2.2 k).head? := fun k ↦ by
        ext i; rw [ihCell k ⟨0, hS⟩ i, List.head?_eq_getElem?]
      simp only [hc, decodeCtrlBits_encodeCtrlBits, htop, decodeOptFinBits_encodeOptFinBits]
      rw [microReadHead_def]
      cases cfg.1 with | none => rfl | some pc => dsimp only; cases M.prog pc <;> rfl
    · rw [GateArray.wireVal_appendFintypeOut]
      dsimp only [pvLayerSubcircuit, pvCellStepCircuit, pvLayerWireMap]
      rw [eval_dnfCircuit]; dsimp only [pvNextCellBitFn]
      have hc : (fun i ↦ cur.1.wireVal x le_rfl (cur.2 (.inl i))) =
          encodeCtrlBits M.nPC M.nσ cfg.1 cfg.2.1 := funext ihCtrl
      have hleft : (fun s ↦ cur.1.wireVal x le_rfl
          (if _ : j.val = 0 then .const (encodeOptFinBits M.C none s)
           else cur.2 (.inr (k, ⟨j.val - 1, by have := j.isLt; omega⟩, s)))) =
          encodeOptFinBits M.C (if j.val = 0 then none else (cfg.2.2 k)[j.val - 1]?) := by
        ext s; split_ifs with hj0
        · exact GateArray.wireVal_const_bool _ _ _ _
        · exact ihCell k ⟨j.val - 1, by have := j.isLt; omega⟩ s
      have hcur : (fun s ↦ cur.1.wireVal x le_rfl (cur.2 (.inr (k, j, s)))) =
          encodeOptFinBits M.C (cfg.2.2 k)[j.val]? := funext (ihCell k j)
      have hright : (fun s ↦ cur.1.wireVal x le_rfl
          (if hj1 : j.val + 1 < S then cur.2 (.inr (k, ⟨j.val + 1, hj1⟩, s))
           else .const (encodeOptFinBits M.C none s))) =
          encodeOptFinBits M.C (cfg.2.2 k)[j.val + 1]? := by
        ext s; split_ifs with hj1
        · exact ihCell k ⟨j.val + 1, hj1⟩ s
        · rw [GateArray.wireVal_const_bool, List.getElem?_eq_none (by have := hlen k; omega)]
      simp only [Fin.val_zero, Fin.val_one, Fin.isValue, show (2 : Fin 3).val = 2 from rfl,
        ↓reduceIte, Nat.one_ne_zero, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
        hc, decodeCtrlBits_encodeCtrlBits, hleft, hcur, hright, decodeOptFinBits_encodeOptFinBits]
      congr 1; rw [microStepStk_def]
      cases cfg.1 with
      | none => rfl
      | some pc =>
        dsimp only
        cases M.prog pc with
        | push k' f _ =>
          by_cases hkk : k' = k
          · simp only [hkk, ↓reduceIte]
            rcases eq_or_ne j.val 0 with hj0 | hj0
            · simp [hj0]
            · obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero hj0; simp [hj']
          · simp [hkk]
        | pop k' _ _ => by_cases hkk : k' = k <;> simp [hkk]
        | peek _ _ _ | load _ _ | branch _ _ _ | goto _ | halt => rfl

private noncomputable def pvTM2Circuit {α : Type} {ea : α → List Bool} {f : α → Bool}
    (MV : Turing.TM2ComputableInPolyTime ea encodeBool f) (m : ℕ) : Circuit (Fin m) :=
  let M := compileFinTM2 MV.tm
  let T := M.maxDepth * MV.time.eval m
  let S := m + T + 1
  have hS : 0 < S := by omega
  let finLayer := pvUnrollLayers MV M m S hS T
  let outBlock : Circuit (Fin (microBSym M)) :=
    dnfCircuit fun w ↦
      ((decodeOptFinBits M.C w).bind (M.ev MV.tm.k₁)).map MV.outputAlphabet.toFun == some true
  let outWires : Fin (microBSym M) → Wire (Fin m) finLayer.1.size :=
    fun b ↦ finLayer.2 (.inr (M.eK MV.tm.k₁, ⟨0, hS⟩, b))
  (finLayer.1.appendGates outBlock outWires).toCircuit (finLayer.1.appendOut outBlock outWires)

private noncomputable def pvTM2CircuitPoly {α : Type} {ea : α → List Bool} {f : α → Bool}
    (MV : Turing.TM2ComputableInPolyTime ea encodeBool f) : Polynomial ℕ :=
  let M := compileFinTM2 MV.tm
  let tPoly : Polynomial ℕ := Polynomial.C M.maxDepth * MV.time
  let sPoly : Polynomial ℕ := Polynomial.X + tPoly + Polynomial.C 1
  let outBlock : Circuit (Fin (microBSym M)) :=
    dnfCircuit fun w ↦
      ((decodeOptFinBits M.C w).bind (M.ev MV.tm.k₁)).map MV.outputAlphabet.toFun == some true
  Polynomial.X +
    tPoly * (Polynomial.C (pvCtrlLayerGates M) +
      Polynomial.C (M.nK * microBSym M * pvMaxCellBitGates M) * sPoly) +
    Polynomial.C outBlock.size

private lemma size_pvTM2Circuit_le {α : Type} {ea : α → List Bool} {f : α → Bool}
    (MV : Turing.TM2ComputableInPolyTime ea encodeBool f) (m : ℕ) :
    (pvTM2Circuit MV m).size ≤ (pvTM2CircuitPoly MV).eval m := by
  dsimp only [pvTM2Circuit, pvTM2CircuitPoly]
  set M := compileFinTM2 MV.tm; set T := M.maxDepth * MV.time.eval m; set S := m + T + 1
  rw [GateArray.size_toCircuit, GateArray.size_appendGates]
  have hunroll := size_pvUnrollLayers_le MV M m S (by omega) T
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  have hmul : M.nK * S * microBSym M * pvMaxCellBitGates M =
      M.nK * microBSym M * pvMaxCellBitGates M * S := by ring
  rw [hmul] at hunroll
  exact Nat.add_le_add_right hunroll _

private lemma eval_pvTM2Circuit {α : Type} {ea : α → List Bool} {f : α → Bool}
    (MV : Turing.TM2ComputableInPolyTime ea encodeBool f) (m : ℕ) (a : α) (x : Fin m → Bool)
    (hx : List.ofFn x = ea a) :
    (pvTM2Circuit MV m).eval x = f a := by
  dsimp only [pvTM2Circuit]
  set M := compileFinTM2 MV.tm; set T := M.maxDepth * MV.time.eval m; set S := m + T + 1
  have hS : 0 < S := by omega
  rw [GateArray.eval_toCircuit, GateArray.wireVal_appendOut, eval_dnfCircuit]
  have ⟨_, hCell⟩ := wireVal_pvUnrollLayers MV M m S hS x T (by omega)
  have hlen : (ea a).length = m := by rw [← hx, List.length_ofFn]
  have hout' : Turing.TM2OutputsInTime MV.tm ((List.ofFn x).map MV.inputAlphabet.invFun)
      (some ((encodeBool (f a)).map MV.outputAlphabet.invFun)) (MV.time.eval m) := by
    simpa [hx, hlen] using MV.outputsFun a
  have hsim := M.simulate_outputsInTime hout'
  have hwires : (fun b ↦ (pvUnrollLayers MV M m S hS T).1.wireVal x le_rfl
      ((pvUnrollLayers MV M m S hS T).2 (.inr (M.eK MV.tm.k₁, ⟨0, hS⟩, b)))) =
      encodeOptFinBits M.C (((microStep M.prog)^[T]
        (some M.pcMain, M.vInit, fun k ↦ if k = M.eK MV.tm.k₀ then
          ((List.ofFn x).map MV.inputAlphabet.invFun).map M.inSym else [])).2.2
          (M.eK MV.tm.k₁)).head? := by
    ext b; rw [hCell (M.eK MV.tm.k₁) ⟨0, hS⟩ b, List.head?_eq_getElem?]
  rw [hwires, decodeOptFinBits_encodeOptFinBits, hsim.2]
  cases f a <;> simp [encodeBool]

private def pvFrameWireMap (w : ℕ) (r : List Bool)
    (i : Fin (2 * w + 1 + r.length)) : Bool ⊕ Fin w :=
  if hi : i.val < 2 * w then
    if i.val % 2 = 0 then .inl true else .inr ⟨i.val / 2, by omega⟩
  else if i.val = 2 * w then .inl false
  else .inl (r.getD (i.val - (2 * w + 1)) false)

private lemma length_frameBits_eq (w : List Bool) :
    (frameBits w).length = 2 * w.length + 1 := by
  induction w with
  | nil => rfl
  | cons _ w ih => simp only [frameBits_cons, List.length_cons, ih]; omega

private lemma ofFn_pvFrameWireMap (w : ℕ) (r : List Bool) (x : Fin w → Bool) :
    List.ofFn (fun i : Fin (2 * w + 1 + r.length) ↦
      Sum.elim id x (pvFrameWireMap w r i)) = frameBits (List.ofFn x) ++ r := by
  have hlen : (frameBits (List.ofFn x) ++ r).length = 2 * w + 1 + r.length := by
    rw [List.length_append, length_frameBits_eq, List.length_ofFn]
  refine List.ext_getElem (by rw [List.length_ofFn, hlen]) fun i hi1 hi2 ↦ ?_
  have hi : i < 2 * w + 1 + r.length := by simpa using hi1
  rw [List.getElem_ofFn, ← List.getD_eq_getElem _ false hi2,
    show (⟨i, _⟩ : Fin (2 * w + 1 + r.length)) = ⟨i, hi⟩ from rfl]
  clear hi1 hi2
  simp only [pvFrameWireMap]
  by_cases h1 : i < 2 * w
  · simp only [h1, ↓reduceDIte]
    have hdiv : i / 2 < w := by omega
    have hpre : (frameBits (List.ofFn x) ++ r).getD i false =
        ((List.ofFn x).flatMap fun b ↦ [true, b]).getD i false := by
      have hfl : ((List.ofFn x).flatMap fun b ↦ [true, b]).length = 2 * w := by
        rw [length_flatMap_const (m := 2) (fun _ ↦ rfl), List.length_ofFn, mul_comm]
      rw [frameBits, List.append_assoc, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega)]
    rw [hpre]
    rcases Nat.mod_two_eq_zero_or_one i with hm0 | hm1
    · simp only [hm0, ↓reduceIte, Sum.elim_inl, id_eq]
      have := getD_flatMap_const (m := 2) (f := fun b ↦ [true, b]) (fun _ ↦ rfl) (List.ofFn x)
        false (k := i / 2) (j := 0) (by simpa using hdiv) (by decide)
      simpa [show i / 2 * 2 + 0 = i by omega] using this.symm
    · simp only [hm1, one_ne_zero, ↓reduceIte, Sum.elim_inr]
      have := getD_flatMap_const (m := 2) (f := fun b ↦ [true, b]) (fun _ ↦ rfl) (List.ofFn x)
        false (k := i / 2) (j := 1) (by simpa using hdiv) (by decide)
      simpa [show i / 2 * 2 + 1 = i by omega, hdiv] using this.symm
  · simp only [h1, ↓reduceDIte]
    have hfl : ((List.ofFn x).flatMap fun b ↦ [true, b]).length = 2 * w := by
      rw [length_flatMap_const (m := 2) (fun _ ↦ rfl), List.length_ofFn, mul_comm]
    by_cases h2 : i = 2 * w
    · simp only [h2, ↓reduceIte, Sum.elim_inl, id_eq]
      rw [frameBits, List.append_assoc, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega), hfl, Nat.sub_self]; rfl
    · simp only [h2, ↓reduceIte, Sum.elim_inl, id_eq]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [length_frameBits_eq, List.length_ofFn]; omega),
        length_frameBits_eq, List.length_ofFn]

private lemma polynomial_eval_le_const_mul_pow (P : Polynomial ℕ) :
    ∃ C K : ℕ, ∀ m : ℕ, P.eval m ≤ C * (m + 1) ^ K := by
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i, P.natDegree, fun m ↦ ?_⟩
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ Nat.mul_le_mul_left _ ?_
  exact (Nat.pow_le_pow_left (Nat.le_succ m) i).trans
    (Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

/-- Circuit extraction from a polynomial-time Boolean predicate on `encPair encBits encP`: fixing
the parameter `p : π` and input width `w : ℕ` yields a single-output De Morgan circuit of size
polynomial in `w + (encP p).length`. -/
theorem exists_circuit_family_of_polyTime_bits {π : Type} {encP : π ↪ List Bool}
    {f : List Bool × π → Bool}
    (hf : MultiTapePolyTime f (encPair encBits encP) encBool) :
    ∃ C K : ℕ, ∀ (w : ℕ) (p : π),
      ∃ c : Circuit (Fin w),
        c.size ≤ C * (w + (encP p).length + 2) ^ K ∧
        ∀ x : BitString w, c.eval x = f (List.ofFn x, p) := by
  have hbBool : HasCslibEncoding encodeBool encBool := inferInstance
  have hf' : ComputableInPolyTime (encPair encBits encP) encodeBool f := hf.comp hbBool.of_cslib
  rcases computableInPolyTime_iff.mp hf' with ⟨MV⟩
  obtain ⟨C₁, K, hP⟩ := polynomial_eval_le_const_mul_pow (pvTM2CircuitPoly MV)
  refine ⟨C₁ * 2 ^ K, K, fun w p ↦ ?_⟩
  let m := 2 * w + 1 + (encP p).length
  let c : Circuit (Fin w) := (pvTM2Circuit MV m).fixInputs (pvFrameWireMap w (encP p))
  refine ⟨c, ?_, fun x ↦ ?_⟩
  · rw [Circuit.size_fixInputs]
    refine (size_pvTM2Circuit_le MV m).trans ((hP m).trans ?_)
    rw [mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_left C₁ (Nat.pow_le_pow_left (by omega) K)
  · dsimp only [c]
    rw [Circuit.eval_fixInputs]
    convert eval_pvTM2Circuit MV m (List.ofFn x, p)
      (fun i ↦ Sum.elim id x (pvFrameWireMap w (encP p) i))
      (by simpa [encPair_apply, encBits] using ofFn_pvFrameWireMap w (encP p) x) using 1
    congr 1; funext i; cases pvFrameWireMap w (encP p) i <;> rfl

private theorem length_encNat_le (n : ℕ) : (encNat n).length ≤ Nat.clog 2 (n + 1) :=
  length_encodeBinaryNat_le_of_lt_two_pow n (Nat.clog 2 (n + 1))
    (Nat.lt_of_succ_le (Nat.le_pow_clog one_lt_two (n + 1)))

private theorem clog_two_le_self (w : ℕ) : Nat.clog 2 w ≤ w := by
  rcases w with _ | w'
  · simp
  · exact ((Nat.clog_le_iff_le_pow (by decide)).2 (le_of_lt Nat.lt_two_pow_self))

private theorem length_encPair_eq {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (p : α × β) : (encPair encA encB p).length = 2 * (encA p.1).length + 1 + (encB p.2).length := by
  simp only [encPair_apply, List.length_append, length_frameBits_eq]

/-- **Polynomial-size neighbor circuits for explicit bipartite graph families**: every
`G : ExplicitBipartiteFamily` admits uniform constants `C K : ℕ` such that at each index `n`,
there is a multi-output De Morgan circuit on `wU = Nat.clog 2 (G.leftSize n)` inputs with
`G.leftDeg n * wV` outputs (`wV = Nat.clog 2 (G.rightSize n)`) computing all `wV` binary bits of
every neighbor of `u`, of size polynomial in `wU + log(n + 1) + log(d_n + 1) + wV`. -/
theorem exists_neighbor_circuit_of_explicit (G : ExplicitBipartiteFamily) :
    ∃ C K : ℕ, ∀ n : ℕ,
      let wU := Nat.clog 2 (G.leftSize n)
      let wV := Nat.clog 2 (G.rightSize n)
      ∃ c : MultiCircuit (Fin wU) (Fin (G.leftDeg n * wV)),
        c.size ≤ C * G.leftDeg n * wV *
          (wU + Nat.clog 2 (n + 1) + Nat.clog 2 (G.leftDeg n + 1) + wV + 2) ^ K ∧
        ∀ (x : BitString wU) (j : Fin (G.leftDeg n)) (b : Fin wV)
          (k : Fin (G.leftDeg n * wV)),
          k.val = j.val * wV + b.val →
          c.eval x k = (G.neighbor n (lsbValue (List.ofFn x)) j.val).testBit b.val := by
  let pred : List Bool × (ℕ × ℕ × ℕ) → Bool :=
    fun q ↦ (G.neighbor q.2.1 (lsbValue q.1) q.2.2.1).testBit q.2.2.2
  have hpred : MultiTapePolyTime pred (encPair encBits encNat3) encBool := by
    let encInProd := encodeProdList (id : List Bool → List Bool)
      (encodeProdList (encodeBinaryNat : ℕ → List Bool)
        (encodeProdList (encodeBinaryNat : ℕ → List Bool) (encodeBinaryNat : ℕ → List Bool)))
    have hbN : HasCslibEncoding encodeBinaryNat encNat := HasCslibEncoding.of_eq fun _ ↦ rfl
    have hbN2 : HasCslibEncoding (encodeProdList encodeBinaryNat encodeBinaryNat)
        (encPair encNat encNat) := inferInstance
    have hbN3 : HasCslibEncoding
        (encodeProdList encodeBinaryNat (encodeProdList encodeBinaryNat encodeBinaryNat))
        encNat3 := inferInstance
    have hbIn : HasCslibEncoding encInProd (encPair encBits encNat3) := inferInstance
    have hq1 : ComputableInPolyTime encInProd (id : List Bool → List Bool) Prod.fst :=
      computableInPolyTime_fst _ _
    have hq2 := computableInPolyTime_snd (id : List Bool → List Bool)
      (encodeProdList encodeBinaryNat (encodeProdList encodeBinaryNat encodeBinaryNat))
    have hn : ComputableInPolyTime encInProd encodeBinaryNat
        (fun q : List Bool × (ℕ × ℕ × ℕ) ↦ q.2.1) :=
      hq2.comp (computableInPolyTime_fst _ _)
    have hjb := hq2.comp (computableInPolyTime_snd encodeBinaryNat
      (encodeProdList encodeBinaryNat encodeBinaryNat))
    have hj : ComputableInPolyTime encInProd encodeBinaryNat
        (fun q : List Bool × (ℕ × ℕ × ℕ) ↦ q.2.2.1) :=
      hjb.comp (computableInPolyTime_fst _ _)
    have hb : ComputableInPolyTime encInProd encodeBinaryNat
        (fun q : List Bool × (ℕ × ℕ × ℕ) ↦ q.2.2.2) :=
      hjb.comp (computableInPolyTime_snd _ _)
    have hu : ComputableInPolyTime encInProd encodeBinaryNat
        (fun q : List Bool × (ℕ × ℕ × ℕ) ↦ lsbValue q.1) :=
      computableInPolyTime_of_encode_eq (hq1.comp computableInPolyTime_normBits) fun q ↦
        (normBits_eq_encodeBinaryNat q.1).symm
    have hneigh : ComputableInPolyTime encInProd encodeBinaryNat
        (fun q : List Bool × (ℕ × ℕ × ℕ) ↦ G.neighbor q.2.1 (lsbValue q.1) q.2.2.1) :=
      ((hn.prodMk (hu.prodMk hj)).comp hbN3.to_cslib).comp (G.polyTime.comp hbN.of_cslib)
    have hneighBits : ComputableInPolyTime encInProd (id : List Bool → List Bool)
        (fun q : List Bool × (ℕ × ℕ × ℕ) ↦
          encodeBinaryNat (G.neighbor q.2.1 (lsbValue q.1) q.2.2.1)) :=
      computableInPolyTime_of_encode_eq hneigh fun _ ↦ rfl
    have htest : ComputableInPolyTime encInProd encodeBool pred := by
      have hex := (hneighBits.comp (computableInPolyTime_length _)).exists_lt
        ((((computableInPolyTime_snd encInProd unaryUnit).comp
            computableInPolyTime_unary_to_binary).prodMk
          ((computableInPolyTime_fst encInProd unaryUnit).comp hb)).comp
          computableInPolyTime_eq_binNat |>.and
          (((computableInPolyTime_fst encInProd unaryUnit).comp hneighBits).prodMk
            (computableInPolyTime_snd encInProd unaryUnit) |>.comp computableInPolyTime_list_getD))
      refine hex.of_eq fun q ↦ ?_
      dsimp only [pred, Function.comp_apply, id_eq]
      set v := G.neighbor q.2.1 (lsbValue q.1) q.2.2.1
      set b := q.2.2.2
      have htb (i : ℕ) : (encodeBinaryNat v).getD i false = v.testBit i := by
        simpa [lsbValue, evalBits_encodeBinaryNat] using
          (testBit_lsbValue (encodeBinaryNat v) i).symm
      by_cases hlt : b < (encodeBinaryNat v).length
      · rw [Bool.eq_iff_iff, List.any_eq_true]
        constructor
        · rintro ⟨i, -, hcond⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          rw [← hcond.1, ← htb i]; exact hcond.2
        · intro hv
          refine ⟨b, List.mem_range.mpr hlt, ?_⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq, htb b]
          exact ⟨rfl, hv⟩
      · have hvf : v.testBit b = false := by
          apply Nat.testBit_lt_two_pow
          exact (lt_two_pow_length_encodeBinaryNat v).trans_le
            (Nat.pow_le_pow_right (by decide) (not_lt.mp hlt))
        rw [hvf, Bool.eq_false_iff, Ne, List.any_eq_true]
        rintro ⟨i, hi, hcond⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have := List.mem_range.mp hi; omega
    have hbBool : HasCslibEncoding encodeBool encBool := inferInstance
    exact (hbIn.of_cslib.comp htest).comp hbBool.to_cslib
  obtain ⟨C₀, K, hcirc⟩ := exists_circuit_family_of_polyTime_bits hpred
  refine ⟨C₀ * 4 ^ K, K, fun n ↦ ?_⟩
  set wU := Nat.clog 2 (G.leftSize n)
  set wV := Nat.clog 2 (G.rightSize n)
  rcases Nat.eq_zero_or_pos (G.leftDeg n * wV) with hM | hMpos
  · refine ⟨MultiCircuit.ofCircuitFamily fun k : Fin (G.leftDeg n * wV) ↦ Fin.elim0 (hM ▸ k), ?_,
      fun _ _ _ k _ ↦ Fin.elim0 (hM ▸ k)⟩
    rw [MultiCircuit.size_ofCircuitFamily]
    have h0 : ∑ k : Fin (G.leftDeg n * wV), (Fin.elim0 (hM ▸ k) : Circuit (Fin wU)).size = 0 :=
      Finset.sum_eq_zero fun k _ ↦ Fin.elim0 (hM ▸ k)
    rw [h0]; exact Nat.zero_le _
  have hwV_pos : 0 < wV := Nat.pos_of_mul_pos_left hMpos
  let bitC (k : Fin (G.leftDeg n * wV)) : Circuit (Fin wU) :=
    (hcirc wU (n, k.val / wV, k.val % wV)).choose
  let bigC : MultiCircuit (Fin wU) (Fin (G.leftDeg n * wV)) := MultiCircuit.ofCircuitFamily bitC
  refine ⟨bigC, ?_, fun x j b k hk ↦ ?_⟩
  · have hsize_each : ∀ k : Fin (G.leftDeg n * wV), (bitC k).size ≤
        C₀ * 4 ^ K *
          (wU + Nat.clog 2 (n + 1) + Nat.clog 2 (G.leftDeg n + 1) + wV + 2) ^ K := by
      intro k
      have hk0 := (hcirc wU (n, k.val / wV, k.val % wV)).choose_spec.1
      have hj_lt : k.val / wV < G.leftDeg n :=
        Nat.div_lt_of_lt_mul (by linarith [k.isLt])
      have hb_lt : k.val % wV < wV := Nat.mod_lt _ hwV_pos
      have hlen_n := length_encNat_le n
      have hlen_j : (encNat (k.val / wV)).length ≤ Nat.clog 2 (G.leftDeg n + 1) :=
        (length_encNat_le _).trans (Nat.clog_mono_right 2 (by omega))
      have hlen_b : (encNat (k.val % wV)).length ≤ wV :=
        (length_encNat_le _).trans ((Nat.clog_mono_right 2 hb_lt).trans (clog_two_le_self wV))
      have hlenP : (encNat3 (n, k.val / wV, k.val % wV)).length ≤
          2 * Nat.clog 2 (n + 1) + 2 * Nat.clog 2 (G.leftDeg n + 1) + wV + 2 := by
        simp only [encNat3, length_encPair_eq]; omega
      refine hk0.trans ?_
      rw [mul_assoc, ← mul_pow]
      exact Nat.mul_le_mul_left C₀ (Nat.pow_le_pow_left (by omega) K)
    rw [MultiCircuit.size_ofCircuitFamily]
    calc ∑ k : Fin (G.leftDeg n * wV), (bitC k).size
        ≤ ∑ _k : Fin (G.leftDeg n * wV), C₀ * 4 ^ K *
            (wU + Nat.clog 2 (n + 1) + Nat.clog 2 (G.leftDeg n + 1) + wV + 2) ^ K :=
          Finset.sum_le_sum fun k _ ↦ hsize_each k
      _ = C₀ * 4 ^ K * G.leftDeg n * wV *
            (wU + Nat.clog 2 (n + 1) + Nat.clog 2 (G.leftDeg n + 1) + wV + 2) ^ K := by
          simp; ring
  · have hdiv : k.val / wV = j.val := by
      rw [hk, mul_comm j.val wV, Nat.mul_add_div hwV_pos,
        Nat.div_eq_zero_iff.2 (.inr b.isLt), add_zero]
    have hmod : k.val % wV = b.val := by
      rw [hk, mul_comm j.val wV, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
    rw [MultiCircuit.eval_ofCircuitFamily, (hcirc wU (n, k.val / wV, k.val % wV)).choose_spec.2 x]
    dsimp [pred]
    rw [hdiv, hmod]

end ExplicitFamilies

end PaperLib.ParvareshVardy
