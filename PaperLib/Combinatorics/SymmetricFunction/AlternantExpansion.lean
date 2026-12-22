module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Fintype.Pi
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.Algebra.Order.BigOperators.Dominance
public import TauCeti.Analysis.Convex.Majorization
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant

import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Antisymmetric Multivariate Polynomials, Alternant Basis Expansions, and Extremal Exponents

This module develops the algebraic and convex-combinatorial theory of antisymmetric multivariate
polynomials, their unique expansion in the basis of `TauCeti.alternant` determinants, weak and
strict Karamata majorization inequalities, and extremal exponent dominance for powers of the
Vandermonde polynomial and consecutive strictly increasing tuples:

1. **Antisymmetric multivariate polynomials**: `MvPolynomial.IsAntisymmetric` and the submodule
   `MvPolynomial.antisymmetricSubmodule`, algebraic closure properties (addition, negation,
   subtraction, scalar multiplication, ring homomorphisms, multiplication by symmetric
   polynomials, products of antisymmetric polynomials, even and odd powers), antisymmetry of
   `TauCeti.alternant` and odd powers of `MvPolynomial.vandermondePoly`, signed permutation of
   coefficients, vanishing at non-injective exponent vectors over rings without `2`-torsion, and
   nontrivial positive and negative witnesses.
2. **Unique alternant basis expansion**: exact Kronecker delta extraction of `StrictMono`
   coefficients of `TauCeti.alternant`, linear independence / coefficient recovery on finite sets
   of strictly increasing tuples, and unique expansion of any bounded-degree antisymmetric
   polynomial over `strictMonoTuples n B` when `R` has no `2`-torsion.
3. **Weak and strict Karamata majorization inequalities**: convex and strictly convex majorization
   inequalities (`Majorization.sum_convexOn_le_of_antitone_of_prefixSum_le`,
   `Majorization.sum_strictConvexOn_lt_iff_of_antitone_of_prefixSum_le`,
   `TauCeti.Dominates.sum_convexOn_le`, `TauCeti.Dominates.sum_strictConvexOn_lt_iff`) built on
   `TauCeti.mem_of_prefixSum_le_of_sum_eq` and `Convex.robinHood_mem`.
4. **Extremal Vandermonde and consecutive exponents**: unit coefficient of the uniform exponent
   tuple `i ↦ m * i` in `vandermondePoly n R ^ m`, suffix-sum dominance and strict convex /
   quadratic maximization of `i ↦ m * i` over all monotone tuples in the support of
   `vandermondePoly n R ^ m`, and dominance plus strict convex / quadratic minimization of the
   consecutive tuple `i ↦ c + i` among all `StrictMono` tuples of equal sum.

## Main declarations

- `MvPolynomial.IsAntisymmetric`, `MvPolynomial.isAntisymmetric_def`,
  `MvPolynomial.isAntisymmetric_iff`, `MvPolynomial.antisymmetricSubmodule`,
  `MvPolynomial.mem_antisymmetricSubmodule`.
- `MvPolynomial.IsAntisymmetric.zero`, `MvPolynomial.IsAntisymmetric.add`,
  `MvPolynomial.IsAntisymmetric.neg`, `MvPolynomial.IsAntisymmetric.sub`,
  `MvPolynomial.IsAntisymmetric.smul`, `MvPolynomial.IsAntisymmetric.map`,
  `MvPolynomial.IsAntisymmetric.mul_isSymmetric`, `MvPolynomial.IsSymmetric.mul_isAntisymmetric`,
  `MvPolynomial.IsAntisymmetric.mul_isAntisymmetric`, `MvPolynomial.IsAntisymmetric.pow_even`,
  `MvPolynomial.IsAntisymmetric.pow_odd`, `MvPolynomial.IsAntisymmetric.pow_two_mul_add_one`.
- `MvPolynomial.IsAntisymmetric.coeff_comp_perm`,
  `MvPolynomial.IsAntisymmetric.coeff_eq_zero_of_not_injective`,
  `MvPolynomial.IsAntisymmetric.coeff_eq_zero_of_not_injective_charZero`.
- `MvPolynomial.isAntisymmetric_alternant`, `MvPolynomial.coeff_alternant_of_strictMono`,
  `MvPolynomial.coeff_sum_alternant_of_strictMono`.
- `MvPolynomial.strictMonoTuples`, `MvPolynomial.strictMonoTuples_def`,
  `MvPolynomial.mem_strictMonoTuples`,
  `MvPolynomial.IsAntisymmetric.eq_sum_strictMonoTuples_alternant`.
- `MvPolynomial.vandermondePoly`, `MvPolynomial.vandermondePoly_def`,
  `MvPolynomial.vandermondePoly_eq_alternant`, `MvPolynomial.isAntisymmetric_vandermondePoly`,
  `MvPolynomial.isAntisymmetric_vandermondePoly_pow_odd`,
  `MvPolynomial.isAntisymmetric_vandermondePoly_pow_two_mul_add_one`,
  `MvPolynomial.isHomogeneous_vandermondePoly`, `MvPolynomial.isHomogeneous_vandermondePoly_pow`,
  `MvPolynomial.coeff_vandermondePoly_pow_uniform`,
  `MvPolynomial.suffixSum_le_of_mem_support_vandermondePoly_pow`,
  `MvPolynomial.dominates_uniform_of_mem_support_vandermondePoly_pow`,
  `MvPolynomial.sum_strictConvexOn_lt_uniform_iff_of_mem_support_vandermondePoly_pow`,
  `MvPolynomial.sum_sq_le_uniform_of_mem_support_vandermondePoly_pow`,
  `MvPolynomial.sum_sq_eq_uniform_iff_of_mem_support_vandermondePoly_pow`.
- `Majorization.sum_convexOn_le_of_antitone_of_prefixSum_le`,
  `Majorization.sum_strictConvexOn_lt_iff_of_antitone_of_prefixSum_le`,
  `TauCeti.Dominates.sum_convexOn_le`, `TauCeti.Dominates.sum_strictConvexOn_lt_iff`,
  `Majorization.dominates_add_val_of_strictMono_int`,
  `Majorization.dominates_add_val_of_strictMono`,
  `Majorization.sum_strictConvexOn_add_val_lt_iff_of_strictMono`,
  `Majorization.sum_sq_add_val_le_of_strictMono`,
  `Majorization.sum_sq_add_val_eq_iff_of_strictMono`.

## References

* Gabriel Matos, Bruno Mera, José M. Mourão, Paulo D. Mourão, João P. Nunes, *Laughlin States
  Change Under Large Geometry Deformations and Imaginary Time Hamiltonian Dynamics*,
  arXiv:2107.11360 (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset Equiv

private lemma strictConvexOn_sq_univ : StrictConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hdiff : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
    calc
      a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2
          = a * (a + b) * x ^ 2 + b * (a + b) * y ^ 2 - (a * x + b * y) ^ 2 := by
            rw [hab, mul_one, mul_one]
      _ = a * b * (x - y) ^ 2 := by ring
  have hprod : 0 < a * b * (x - y) ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
  linarith

/-! ### 1. Antisymmetric multivariate polynomials -/

namespace MvPolynomial

section Basic

variable {σ τ R S : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  [CommRing R] [CommRing S]

/-- A multivariate polynomial `P : MvPolynomial σ R` on a finite variable set `σ` is
*antisymmetric* if permuting its variables along any permutation `e : Equiv.Perm σ` multiplies `P`
by `Equiv.Perm.sign e`. -/
@[expose] def IsAntisymmetric (P : MvPolynomial σ R) : Prop :=
  ∀ e : Perm σ, rename e P = Perm.sign e • P

/-- Unfolding identity for `MvPolynomial.IsAntisymmetric`. -/
theorem isAntisymmetric_def (P : MvPolynomial σ R) :
    P.IsAntisymmetric = ∀ e : Perm σ, rename e P = Perm.sign e • P :=
  rfl

/-- Logical characterization of `MvPolynomial.IsAntisymmetric`. -/
theorem isAntisymmetric_iff {P : MvPolynomial σ R} :
    P.IsAntisymmetric ↔ ∀ e : Perm σ, rename e P = Perm.sign e • P :=
  Iff.rfl

variable (σ R) in
/-- The `R`-submodule of antisymmetric multivariate polynomials in `MvPolynomial σ R`. -/
@[expose] def antisymmetricSubmodule : Submodule R (MvPolynomial σ R) where
  carrier := Set.ofPred IsAntisymmetric
  zero_mem' e := by simp
  add_mem' ha hb e := by rw [map_add, ha e, hb e, smul_add]
  smul_mem' r a ha e := by rw [map_smul, ha e, smul_comm]

variable (σ R) in
/-- Membership in `MvPolynomial.antisymmetricSubmodule` is `MvPolynomial.IsAntisymmetric`. -/
theorem antisymmetricSubmodule_def :
    (antisymmetricSubmodule σ R : Set (MvPolynomial σ R)) = Set.ofPred IsAntisymmetric :=
  rfl

@[simp, grind =]
theorem mem_antisymmetricSubmodule {P : MvPolynomial σ R} :
    P ∈ antisymmetricSubmodule σ R ↔ P.IsAntisymmetric :=
  Iff.rfl

namespace IsAntisymmetric

variable {P Q : MvPolynomial σ R}

/-- The zero polynomial is antisymmetric. -/
@[simp]
theorem zero : IsAntisymmetric (0 : MvPolynomial σ R) :=
  (antisymmetricSubmodule σ R).zero_mem

/-- Antisymmetric polynomials are closed under addition. -/
theorem add (hP : P.IsAntisymmetric) (hQ : Q.IsAntisymmetric) : (P + Q).IsAntisymmetric :=
  (antisymmetricSubmodule σ R).add_mem hP hQ

/-- Antisymmetric polynomials are closed under negation. -/
theorem neg (hP : P.IsAntisymmetric) : (-P).IsAntisymmetric :=
  (antisymmetricSubmodule σ R).neg_mem hP

/-- Antisymmetric polynomials are closed under subtraction. -/
theorem sub (hP : P.IsAntisymmetric) (hQ : Q.IsAntisymmetric) : (P - Q).IsAntisymmetric :=
  (antisymmetricSubmodule σ R).sub_mem hP hQ

/-- Antisymmetric polynomials are closed under `R`-scalar multiplication. -/
theorem smul (r : R) (hP : P.IsAntisymmetric) : (r • P).IsAntisymmetric :=
  (antisymmetricSubmodule σ R).smul_mem r hP

/-- Antisymmetric polynomials are closed under finite sums. -/
theorem sum {ι : Type*} (s : Finset ι) {f : ι → MvPolynomial σ R}
    (hf : ∀ i ∈ s, (f i).IsAntisymmetric) : (∑ i ∈ s, f i).IsAntisymmetric :=
  (antisymmetricSubmodule σ R).sum_mem hf

/-- Pushing an antisymmetric polynomial forward along a ring homomorphism preserves
antisymmetry. -/
theorem map (hP : P.IsAntisymmetric) (f : R →+* S) : (MvPolynomial.map f P).IsAntisymmetric := by
  intro e
  rw [← map_rename, hP e, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul,
    ← _root_.map_intCast (C : R →+* MvPolynomial σ R),
    ← _root_.map_intCast (C : S →+* MvPolynomial σ S),
    map_mul, map_C, _root_.map_intCast f]

/-- Transporting variables along a bijection preserves antisymmetry. -/
protected theorem rename (hP : P.IsAntisymmetric) (e : σ ≃ τ) : (rename e P).IsAntisymmetric := by
  intro g
  have hconj : (g : τ → τ) ∘ e = e ∘ (e.trans (g.trans e.symm) : Perm σ) := by
    ext x
    simp
  have hsign : Perm.sign (e.trans (g.trans e.symm)) = Perm.sign g := by simp
  rw [rename_rename, hconj, ← rename_rename, hP, hsign, Units.smul_def, Units.smul_def,
    zsmul_eq_mul, zsmul_eq_mul, ← _root_.map_intCast (C : R →+* MvPolynomial σ R),
    ← _root_.map_intCast (C : R →+* MvPolynomial τ R), map_mul, rename_C]

/-- Multiplying an antisymmetric polynomial on the right by a symmetric polynomial yields an
antisymmetric polynomial. -/
theorem mul_isSymmetric (hP : P.IsAntisymmetric) (hQ : Q.IsSymmetric) :
    (P * Q).IsAntisymmetric := by
  intro e
  rw [map_mul, hP e, hQ e, smul_mul_assoc]

/-- The product of two antisymmetric polynomials is symmetric. -/
theorem mul_isAntisymmetric (hP : P.IsAntisymmetric) (hQ : Q.IsAntisymmetric) :
    (P * Q).IsSymmetric := by
  intro e
  rw [map_mul, hP e, hQ e, smul_mul_smul_comm, Int.units_mul_self, one_smul]

/-- Even powers of an antisymmetric polynomial are symmetric. -/
theorem pow_even (hP : P.IsAntisymmetric) {m : ℕ} (hm : Even m) : (P ^ m).IsSymmetric := by
  obtain ⟨k, rfl⟩ := hm
  have hsq : (P ^ 2).IsSymmetric := by
    rw [sq]
    exact hP.mul_isAntisymmetric hP
  intro e
  have hk : P ^ (k + k) = (P ^ 2) ^ k := by rw [← two_mul, pow_mul]
  rw [hk, map_pow, hsq e]

/-- For every `k : ℕ`, the odd power `P ^ (2 * k + 1)` of an antisymmetric polynomial `P` is
antisymmetric. -/
theorem pow_two_mul_add_one (hP : P.IsAntisymmetric) (k : ℕ) :
    (P ^ (2 * k + 1)).IsAntisymmetric := by
  rw [pow_add, pow_one, mul_comm]
  exact hP.mul_isSymmetric (hP.pow_even ⟨k, two_mul k⟩)

/-- Every odd power of an antisymmetric polynomial is antisymmetric. -/
theorem pow_odd (hP : P.IsAntisymmetric) {m : ℕ} (hm : Odd m) : (P ^ m).IsAntisymmetric := by
  obtain ⟨k, rfl⟩ := hm
  exact hP.pow_two_mul_add_one k

end IsAntisymmetric

/-- Multiplying a symmetric polynomial on the left by an antisymmetric polynomial yields an
antisymmetric polynomial. -/
theorem IsSymmetric.mul_isAntisymmetric {P Q : MvPolynomial σ R} (hP : P.IsSymmetric)
    (hQ : Q.IsAntisymmetric) : (P * Q).IsAntisymmetric := by
  rw [mul_comm]
  exact hQ.mul_isSymmetric hP

@[simp]
theorem isAntisymmetric_neg {P : MvPolynomial σ R} :
    (-P).IsAntisymmetric ↔ P.IsAntisymmetric :=
  ⟨fun h ↦ by simpa using h.neg, IsAntisymmetric.neg⟩

@[simp]
theorem isAntisymmetric_rename {P : MvPolynomial σ R} (e : σ ≃ τ) :
    (rename e P).IsAntisymmetric ↔ P.IsAntisymmetric :=
  ⟨fun h ↦ by simpa using h.rename e.symm, fun h ↦ h.rename e⟩

/-! ### Coefficient equivariance and repeated-exponent vanishing -/

namespace IsAntisymmetric

/-- Permuting the exponent finsupp of an antisymmetric polynomial along `e.symm` multiplies its
coefficient by `Equiv.Perm.sign e`. -/
theorem coeff_equivMapDomain_perm {P : MvPolynomial σ R} (hP : P.IsAntisymmetric)
    (d : σ →₀ ℕ) (e : Perm σ) :
    P.coeff (d.equivMapDomain e.symm) = Perm.sign e • P.coeff d := by
  have hren : (rename e.symm P).coeff (d.mapDomain e.symm) = P.coeff d :=
    coeff_rename_mapDomain e.symm e.symm.injective P d
  rw [← Finsupp.equivMapDomain_eq_mapDomain, hP e.symm, Perm.sign_symm,
    Units.smul_def, zsmul_eq_mul, ← _root_.map_intCast (C : R →+* MvPolynomial σ R),
    coeff_C_mul] at hren
  calc
    P.coeff (d.equivMapDomain e.symm)
        = Perm.sign e • (Perm.sign e • P.coeff (d.equivMapDomain e.symm)) := by
          rw [smul_smul, Int.units_mul_self, one_smul]
    _ = Perm.sign e • P.coeff d := by
          congr 1
          rw [Units.smul_def, zsmul_eq_mul, hren]

/-- Permuting an exponent tuple `α : σ → ℕ` multiplies the corresponding coefficient of an
antisymmetric polynomial by `Equiv.Perm.sign e`. -/
theorem coeff_comp_perm {P : MvPolynomial σ R} (hP : P.IsAntisymmetric)
    (α : σ → ℕ) (e : Perm σ) :
    P.coeff (Finsupp.equivFunOnFinite.symm (α ∘ e)) =
      Perm.sign e • P.coeff (Finsupp.equivFunOnFinite.symm α) := by
  have hd : (Finsupp.equivFunOnFinite.symm α).equivMapDomain e.symm =
      Finsupp.equivFunOnFinite.symm (α ∘ e) := by
    ext i
    simp
  rw [← hd]
  exact hP.coeff_equivMapDomain_perm _ e

/-- If two distinct variables carry equal exponents in `d` and `R` has no `2`-torsion, then the
monomial coefficient `P.coeff d` of any antisymmetric polynomial `P` vanishes. -/
theorem coeff_eq_zero_of_eq {P : MvPolynomial σ R} (hP : P.IsAntisymmetric)
    (h2 : ∀ r : R, r + r = 0 → r = 0) {d : σ →₀ ℕ} {i j : σ} (hij : i ≠ j) (hd : d i = d j) :
    P.coeff d = 0 := by
  classical
  have hswap : d.equivMapDomain (Equiv.swap i j).symm = d := by
    ext k
    simp only [Finsupp.equivMapDomain_apply, Equiv.symm_swap]
    rcases eq_or_ne k i with rfl | hki
    · simp [hd]
    rcases eq_or_ne k j with rfl | hkj
    · simp [hd]
    · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
  have hc := hP.coeff_equivMapDomain_perm d (Equiv.swap i j)
  rw [hswap, Perm.sign_swap hij, Units.neg_smul, one_smul] at hc
  exact h2 (P.coeff d) (add_eq_zero_iff_eq_neg.mpr hc)

/-- Over a ring without `2`-torsion, every coefficient of an antisymmetric polynomial at a
non-injective exponent tuple vanishes. -/
theorem coeff_eq_zero_of_not_injective {P : MvPolynomial σ R} (hP : P.IsAntisymmetric)
    (h2 : ∀ r : R, r + r = 0 → r = 0) {α : σ → ℕ} (hα : ¬ Function.Injective α) :
    P.coeff (Finsupp.equivFunOnFinite.symm α) = 0 := by
  simp only [Function.Injective, not_forall] at hα
  obtain ⟨i, j, hij, hne⟩ := hα
  exact hP.coeff_eq_zero_of_eq h2 hne (by simpa using hij)

/-- Over a characteristic-zero ring with no zero divisors, every coefficient of an antisymmetric
polynomial at a non-injective exponent tuple vanishes. -/
theorem coeff_eq_zero_of_not_injective_charZero [NoZeroDivisors R] [CharZero R]
    {P : MvPolynomial σ R} (hP : P.IsAntisymmetric) {α : σ → ℕ}
    (hα : ¬ Function.Injective α) :
    P.coeff (Finsupp.equivFunOnFinite.symm α) = 0 :=
  hP.coeff_eq_zero_of_not_injective
    (fun r hr ↦ by
      rw [← two_mul] at hr
      exact (mul_eq_zero.mp hr).resolve_left two_ne_zero)
    hα

end IsAntisymmetric

end Basic

/-! ### Non-vacuity and non-tautology witnesses for `IsAntisymmetric` -/

/-- Non-vacuity witness: `X 1 - X 0 : MvPolynomial (Fin 2) ℤ` is antisymmetric. -/
theorem isAntisymmetric_X_sub_X_fin_two :
    IsAntisymmetric ((X 1 - X 0 : MvPolynomial (Fin 2) ℤ)) := by
  have hv := TauCeti.alternant_fin_val_eq_vandermonde (R := ℤ) 2
  have hprod : (∏ i : Fin 2, ∏ j ∈ Ioi i, (X j - X i : MvPolynomial (Fin 2) ℤ)) = X 1 - X 0 := by
    rw [Fin.prod_univ_two]
    have h0 : Ioi (0 : Fin 2) = {1} := by decide
    have h1 : Ioi (1 : Fin 2) = ∅ := by decide
    simp [h0, h1]
  rw [← hprod, ← hv, isAntisymmetric_iff]
  intro e
  exact TauCeti.rename_alternant e _

/-- Non-tautology witness: `(1 : MvPolynomial (Fin 2) ℤ)` is not antisymmetric. -/
theorem not_isAntisymmetric_one_fin_two :
    ¬ IsAntisymmetric (1 : MvPolynomial (Fin 2) ℤ) := by
  rw [isAntisymmetric_iff]
  intro h
  have hswap := h (Equiv.swap (0 : Fin 2) 1)
  rw [map_one, Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1), Units.neg_smul, one_smul] at hswap
  have hc := congrArg (fun p : MvPolynomial (Fin 2) ℤ ↦ p.coeff 0) hswap
  simp at hc

end MvPolynomial

/-! ### 2. Alternants, Vandermonde powers, and unique alternant basis expansion -/

namespace MvPolynomial

/-- Every alternant `TauCeti.alternant σ R α` is an antisymmetric multivariate polynomial. -/
@[simp]
theorem isAntisymmetric_alternant {σ : Type*} [Fintype σ] [DecidableEq σ] {R : Type*}
    [CommRing R] (α : σ → ℕ) : (TauCeti.alternant σ R α).IsAntisymmetric := by
  rw [isAntisymmetric_iff]
  intro e
  exact TauCeti.rename_alternant e α

private lemma strictMono_perm_fin_eq_one {n : ℕ} {τ : Perm (Fin n)}
    (hτ : StrictMono (τ : Fin n → Fin n)) : τ = 1 := by
  ext i
  have hcard : ∀ j : Fin n, #(Iio (τ j)) = #(Iio j) := by
    intro j
    have hmap : (Iio j).map τ.toEmbedding = Iio (τ j) := by
      ext k
      simp only [mem_map, Equiv.coe_toEmbedding, mem_Iio]
      refine ⟨fun ⟨a, ha, hak⟩ ↦ hak ▸ hτ ha, fun hk ↦ ⟨τ.symm k, ?_, τ.apply_symm_apply k⟩⟩
      rwa [← hτ.lt_iff_lt, τ.apply_symm_apply]
    rw [← hmap, card_map]
  simpa [Fin.card_Iio] using hcard i

/-- For strictly increasing tuples `α, μ : Fin n → ℕ`, the coefficient of `X ^ μ` in
`TauCeti.alternant (Fin n) R α` is `1` when `α = μ` and `0` otherwise. -/
theorem coeff_alternant_of_strictMono {n : ℕ} {R : Type*} [CommRing R]
    {α μ : Fin n → ℕ} (hα : StrictMono α) (hμ : StrictMono μ) :
    (TauCeti.alternant (Fin n) R α).coeff (Finsupp.equivFunOnFinite.symm μ) =
      if α = μ then 1 else 0 := by
  rw [TauCeti.coeff_alternant]
  split_ifs with hαμ
  · subst hαμ
    rw [sum_eq_single (1 : Perm (Fin n))]
    · simp
    · intro τ hτ hne
      have hcomp : α ∘ τ = α := by simpa using (mem_filter.mp hτ).2
      have hτmono : StrictMono (τ : Fin n → Fin n) := fun i j hij ↦
        hα.lt_iff_lt.mp (by
          have hi := congr_fun hcomp i
          have hj := congr_fun hcomp j
          simp only [Function.comp_apply] at hi hj
          rw [hi, hj]
          exact hα hij)
      exact absurd (strictMono_perm_fin_eq_one hτmono) hne
    · intro hnot
      refine absurd (mem_filter.mpr ⟨mem_univ _, ?_⟩) hnot
      ext i
      simp
  · refine sum_eq_zero fun τ hτ ↦ ?_
    have hcomp : μ ∘ τ = α := by simpa using (mem_filter.mp hτ).2
    have hτmono : StrictMono (τ : Fin n → Fin n) := fun i j hij ↦
      hμ.lt_iff_lt.mp (by
        have hi := congr_fun hcomp i
        have hj := congr_fun hcomp j
        simp only [Function.comp_apply] at hi hj
        rw [hi, hj]
        exact hα hij)
    have h1 := strictMono_perm_fin_eq_one hτmono
    subst h1
    exact absurd (by simpa using hcomp.symm) hαμ

/-- **Linear independence / coefficient extraction in the alternant basis**: for any finite set `S`
of strictly increasing tuples `Fin n → ℕ`, any coefficients `c : (Fin n → ℕ) → R`, and any
strictly increasing tuple `μ : Fin n → ℕ`, the `X ^ μ` coefficient of
`∑ α ∈ S, c α • TauCeti.alternant (Fin n) R α` equals `if μ ∈ S then c μ else 0`. -/
theorem coeff_sum_alternant_of_strictMono {n : ℕ} {R : Type*} [CommRing R]
    {S : Finset (Fin n → ℕ)} (hS : ∀ α ∈ S, StrictMono α) (c : (Fin n → ℕ) → R)
    {μ : Fin n → ℕ} (hμ : StrictMono μ) :
    (∑ α ∈ S, c α • TauCeti.alternant (Fin n) R α).coeff (Finsupp.equivFunOnFinite.symm μ) =
      if μ ∈ S then c μ else 0 := by
  classical
  rw [coeff_sum]
  have hcongr : ∀ α ∈ S,
      (c α • TauCeti.alternant (Fin n) R α).coeff (Finsupp.equivFunOnFinite.symm μ) =
        if α = μ then c α else 0 := by
    intro α hαS
    rw [AddMonoidAlgebra.coeff_smul_apply, coeff_alternant_of_strictMono (hS α hαS) hμ,
      smul_eq_mul]
    split_ifs <;> ring
  rw [sum_congr rfl hcongr]
  simp [sum_ite_eq']

/-- The finite set of strictly increasing tuples `α : Fin n → ℕ` whose entries are all strictly
bounded by `B`. -/
@[expose] def strictMonoTuples (n B : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ range B).filter fun α ↦ ∀ i j : Fin n, i < j → α i < α j

/-- Unfolding identity for `MvPolynomial.strictMonoTuples`. -/
theorem strictMonoTuples_def (n B : ℕ) :
    strictMonoTuples n B =
      (Fintype.piFinset fun _ : Fin n ↦ range B).filter fun α ↦ ∀ i j : Fin n, i < j → α i < α j :=
  rfl

@[simp, grind =]
theorem mem_strictMonoTuples {n B : ℕ} {α : Fin n → ℕ} :
    α ∈ strictMonoTuples n B ↔ (∀ i, α i < B) ∧ StrictMono α := by
  simp [strictMonoTuples_def, Fintype.mem_piFinset, StrictMono]

/-- On `Fin 0`, `strictMonoTuples 0 B` consists solely of the empty tuple. -/
@[simp]
theorem strictMonoTuples_zero_left (B : ℕ) :
    strictMonoTuples 0 B = {Fin.elim0} := by
  ext α
  simp [Subsingleton.elim α Fin.elim0, StrictMono]

/-- When `B < n`, there is no strictly increasing tuple `Fin n → ℕ` bounded strictly by `B`. -/
theorem strictMonoTuples_eq_empty_of_lt {n B : ℕ} (h : B < n) :
    strictMonoTuples n B = ∅ := by
  ext α
  simp only [mem_strictMonoTuples, notMem_empty, iff_false, not_and]
  intro hB hmono
  have hge : ∀ k (hk : k < n), k ≤ α ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hk' : k < n := by omega
      have hlt : α ⟨k, hk'⟩ < α ⟨k + 1, hk⟩ := hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      have hle := ih hk'
      omega
  have hlast := hge (n - 1) (by omega)
  have hBlast := hB ⟨n - 1, by omega⟩
  omega

/-- **Unique alternant basis expansion**: over any commutative ring `R` without `2`-torsion, every
antisymmetric polynomial `P : MvPolynomial (Fin n) R` whose support has all variable degrees `< B`
expands uniquely in the alternant basis indexed by `strictMonoTuples n B`. -/
theorem IsAntisymmetric.eq_sum_strictMonoTuples_alternant {n B : ℕ} {R : Type*} [CommRing R]
    {P : MvPolynomial (Fin n) R} (hP : P.IsAntisymmetric)
    (h2 : ∀ r : R, r + r = 0 → r = 0) (hB : ∀ d ∈ P.support, ∀ i : Fin n, d i < B) :
    P = ∑ α ∈ strictMonoTuples n B,
      P.coeff (Finsupp.equivFunOnFinite.symm α) • TauCeti.alternant (Fin n) R α := by
  set Q : MvPolynomial (Fin n) R :=
    ∑ α ∈ strictMonoTuples n B,
      P.coeff (Finsupp.equivFunOnFinite.symm α) • TauCeti.alternant (Fin n) R α
  have hQ : Q.IsAntisymmetric :=
    IsAntisymmetric.sum _ fun α _ ↦
      (isAntisymmetric_alternant α).smul (P.coeff (Finsupp.equivFunOnFinite.symm α))
  ext d
  let α : Fin n → ℕ := d
  have hd : d = Finsupp.equivFunOnFinite.symm α := by ext i; rfl
  rw [hd]
  by_cases hinj : Function.Injective α
  · let σ : Perm (Fin n) := Tuple.sort α
    let μ : Fin n → ℕ := α ∘ σ
    have hμ : StrictMono μ :=
      (Tuple.monotone_sort α).strictMono_of_injective (hinj.comp σ.injective)
    have hα : α = μ ∘ σ.symm := by ext i; simp [μ]
    rw [hα, hP.coeff_comp_perm μ σ.symm, hQ.coeff_comp_perm μ σ.symm]
    congr 1
    have hQμ : Q.coeff (Finsupp.equivFunOnFinite.symm μ) =
        if μ ∈ strictMonoTuples n B then P.coeff (Finsupp.equivFunOnFinite.symm μ) else 0 :=
      coeff_sum_alternant_of_strictMono
        (fun β hβ ↦ (mem_strictMonoTuples.mp hβ).2)
        (fun β ↦ P.coeff (Finsupp.equivFunOnFinite.symm β)) hμ
    rw [hQμ]
    split_ifs with hmem
    · rfl
    · rw [mem_strictMonoTuples, not_and] at hmem
      by_contra hne
      have hsupp : Finsupp.equivFunOnFinite.symm μ ∈ P.support := mem_support_iff.mpr hne
      exact hmem (fun i ↦ by simpa using hB _ hsupp i) hμ
  · rw [hP.coeff_eq_zero_of_not_injective h2 hinj, hQ.coeff_eq_zero_of_not_injective h2 hinj]

/-- Bound-free alternant basis expansion using `B = P.totalDegree + 1`. -/
theorem IsAntisymmetric.eq_sum_strictMonoTuples_totalDegree {n : ℕ} {R : Type*} [CommRing R]
    {P : MvPolynomial (Fin n) R} (hP : P.IsAntisymmetric)
    (h2 : ∀ r : R, r + r = 0 → r = 0) :
    P = ∑ α ∈ strictMonoTuples n (P.totalDegree + 1),
      P.coeff (Finsupp.equivFunOnFinite.symm α) • TauCeti.alternant (Fin n) R α := by
  refine hP.eq_sum_strictMonoTuples_alternant h2 fun d hd i ↦ ?_
  have hdeg : d.sum (fun _ e ↦ e) ≤ P.totalDegree := le_totalDegree hd
  have hi : d i ≤ d.sum (fun _ e ↦ e) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    exact single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
  omega

/-! ### 3. The Vandermonde polynomial and its powers -/

/-- The `n`-variable Vandermonde polynomial `∏_{i < j} (X j - X i)` in `MvPolynomial (Fin n) R`. -/
@[expose] noncomputable def vandermondePoly (n : ℕ) (R : Type*) [CommRing R] :
    MvPolynomial (Fin n) R :=
  ∏ i : Fin n, ∏ j ∈ Ioi i, (X j - X i)

/-- Unfolding identity for `MvPolynomial.vandermondePoly`. -/
theorem vandermondePoly_def (n : ℕ) (R : Type*) [CommRing R] :
    vandermondePoly n R = ∏ i : Fin n, ∏ j ∈ Ioi i, (X j - X i) :=
  rfl

@[simp, grind =]
theorem vandermondePoly_zero (R : Type*) [CommRing R] :
    vandermondePoly 0 R = 1 := by
  simp [vandermondePoly_def]

@[simp, grind =]
theorem vandermondePoly_one (R : Type*) [CommRing R] :
    vandermondePoly 1 R = 1 := by
  rw [vandermondePoly_def, Fin.prod_univ_one]
  have h : Ioi (0 : Fin 1) = ∅ := by decide
  rw [h, prod_empty]

@[simp, grind =]
theorem map_vandermondePoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    map f (vandermondePoly n R) = vandermondePoly n S := by
  simp [vandermondePoly_def, map_prod]

/-- `vandermondePoly n R` coincides with the standard staircase alternant
`TauCeti.alternant (Fin n) R (fun j ↦ (j : ℕ))`. -/
theorem vandermondePoly_eq_alternant (n : ℕ) (R : Type*) [CommRing R] :
    vandermondePoly n R = TauCeti.alternant (Fin n) R (fun j ↦ (j : ℕ)) :=
  (TauCeti.alternant_fin_val_eq_vandermonde n).symm

/-- The Vandermonde polynomial is antisymmetric. -/
@[simp]
theorem isAntisymmetric_vandermondePoly (n : ℕ) (R : Type*) [CommRing R] :
    (vandermondePoly n R).IsAntisymmetric := by
  rw [vandermondePoly_eq_alternant]
  exact isAntisymmetric_alternant _

/-- For every `k : ℕ`, `(vandermondePoly n R) ^ (2 * k + 1)` is antisymmetric. -/
theorem isAntisymmetric_vandermondePoly_pow_two_mul_add_one (n : ℕ) (R : Type*) [CommRing R]
    (k : ℕ) : (vandermondePoly n R ^ (2 * k + 1)).IsAntisymmetric :=
  (isAntisymmetric_vandermondePoly n R).pow_two_mul_add_one k

/-- Odd powers of the Vandermonde polynomial are antisymmetric. -/
theorem isAntisymmetric_vandermondePoly_pow_odd (n : ℕ) (R : Type*) [CommRing R] {m : ℕ}
    (hm : Odd m) : (vandermondePoly n R ^ m).IsAntisymmetric :=
  (isAntisymmetric_vandermondePoly n R).pow_odd hm

private lemma sum_fin_val_eq_choose_two (n : ℕ) : (∑ j : Fin n, (j : ℕ)) = n.choose 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) n]
  simpa [Nat.choose_two_right] using sum_range_id n

/-- `vandermondePoly n R` is homogeneous of degree `n.choose 2`. -/
theorem isHomogeneous_vandermondePoly (n : ℕ) (R : Type*) [CommRing R] :
    (vandermondePoly n R).IsHomogeneous (n.choose 2) := by
  rw [vandermondePoly_eq_alternant, ← sum_fin_val_eq_choose_two n]
  exact TauCeti.isHomogeneous_alternant _

/-- Every power `vandermondePoly n R ^ m` is homogeneous of degree `m * n.choose 2`. -/
theorem isHomogeneous_vandermondePoly_pow (n m : ℕ) (R : Type*) [CommRing R] :
    (vandermondePoly n R ^ m).IsHomogeneous (m * n.choose 2) := by
  rw [mul_comm]
  exact (isHomogeneous_vandermondePoly n R).pow m

/-- Recursive factorization of `vandermondePoly (n + 1) R` splitting off the last variable
`X (Fin.last n)`. -/
theorem vandermondePoly_succ (n : ℕ) (R : Type*) [CommRing R] :
    vandermondePoly (n + 1) R =
      rename Fin.castSucc (vandermondePoly n R) *
        ∏ i : Fin n, (X (Fin.last n) - X i.castSucc) := by
  rw [vandermondePoly_def, vandermondePoly_def, Fin.prod_univ_castSucc]
  have hlast : Ioi (Fin.last n) = ∅ := by ext j; simp [Fin.le_last]
  rw [hlast, prod_empty, mul_one, map_prod]
  have hsplit : ∀ i : Fin n,
      (∏ j ∈ Ioi i.castSucc, (X j - X i.castSucc : MvPolynomial (Fin (n + 1)) R)) =
        (∏ j ∈ Ioi i, rename Fin.castSucc (X j - X i : MvPolynomial (Fin n) R)) *
          (X (Fin.last n) - X i.castSucc) := by
    intro i
    have hIoi : Ioi i.castSucc =
        insert (Fin.last n) ((Ioi i).map Fin.castSuccEmb) := by
      ext j
      simp only [mem_Ioi, mem_insert, mem_map, Fin.castSuccEmb_apply]
      refine Fin.lastCases ?_ ?_ j
      · simp [Fin.castSucc_lt_last]
      · intro k
        simp
    have hnotmem : Fin.last n ∉ (Ioi i).map Fin.castSuccEmb := by simp
    rw [hIoi, prod_insert hnotmem, prod_map, mul_comm]
    simp [Fin.castSuccEmb_apply]
  simp_rw [hsplit, prod_mul_distrib, map_prod]

end MvPolynomial

/-! ### 4. Weak and strict Karamata majorization inequalities -/

namespace Majorization

open TauCeti

section Karamata

private lemma convex_sublevel_sum_of_convexOn {n : ℕ} {s : Set ℝ} {g : ℝ → ℝ}
    (hg : ConvexOn ℝ s g) (c : ℝ) :
    Convex ℝ {z : Fin n → ℝ | (∀ i, z i ∈ s) ∧ ∑ i, g (z i) ≤ c} := by
  rintro x ⟨hxs, hxc⟩ y ⟨hys, hyc⟩ a b ha hb hab
  refine ⟨fun i ↦ hg.1 (hxs i) (hys i) ha hb hab, ?_⟩
  calc
    ∑ i, g ((a • x + b • y) i)
        ≤ ∑ i, (a * g (x i) + b * g (y i)) :=
          sum_le_sum fun i _ ↦ hg.2 (hxs i) (hys i) ha hb hab
    _ = a * ∑ i, g (x i) + b * ∑ i, g (y i) := by simp [sum_add_distrib, ← mul_sum]
    _ ≤ a * c + b * c := add_le_add (mul_le_mul_of_nonneg_left hxc ha)
          (mul_le_mul_of_nonneg_left hyc hb)
    _ = c := by rw [← add_mul, hab, one_mul]

/-- **Weak Karamata inequality (antitone / prefix-sum form)**: if `g` is convex on `s`, every
entry of `u : Fin n → ℝ` lies in `s`, `d : Fin n → ℝ` is antitone with the same total sum as `u`,
and `prefixSum k d ≤ prefixSum k u` for all `k`, then every entry of `d` lies in `s` and
`∑ i, g (d i) ≤ ∑ i, g (u i)`. -/
theorem sum_convexOn_le_of_antitone_of_prefixSum_le {n : ℕ} {s : Set ℝ} {g : ℝ → ℝ}
    (hg : ConvexOn ℝ s g) {u d : Fin n → ℝ} (hu : ∀ i, u i ∈ s) (hd : Antitone d)
    (hle : ∀ k, prefixSum k d ≤ prefixSum k u) (hsum : ∑ i, d i = ∑ i, u i) :
    (∀ i, d i ∈ s) ∧ ∑ i, g (d i) ≤ ∑ i, g (u i) := by
  let K : Set (Fin n → ℝ) := {z | (∀ i, z i ∈ s) ∧ ∑ i, g (z i) ≤ ∑ i, g (u i)}
  have hKconv : Convex ℝ K := convex_sublevel_sum_of_convexOn hg (∑ i, g (u i))
  have hKrh : ∀ x ∈ K, ∀ (i j : Fin n) (δ : ℝ), 0 ≤ δ → δ ≤ x i - x j →
      robinHood x i j δ ∈ K := by
    intro x hx i j δ hδ hδ'
    refine hKconv.robinHood_mem hx ⟨fun k ↦ hx.1 _, ?_⟩ hδ hδ'
    exact (Equiv.sum_comp (Equiv.swap i j) (g ∘ x)).trans_le hx.2
  exact mem_of_prefixSum_le_of_sum_eq hKrh ⟨hu, le_rfl⟩ hd hle hsum

private lemma exists_strict_robinHood_of_antitone {n : ℕ} {u d : Fin n → ℝ} (hd : Antitone d)
    (hle : ∀ k, prefixSum k d ≤ prefixSum k u) (hsum : ∑ i, d i = ∑ i, u i) (hne : u ≠ d) :
    ∃ (j k : Fin n) (δ : ℝ), j ≠ k ∧ 0 < δ ∧ δ < u j - u k ∧
      ∀ l, prefixSum l d ≤ prefixSum l (robinHood u j k δ) := by
  set D : Finset (Fin n) := univ.filter fun i ↦ u i ≠ d i
  have hDne : D.Nonempty := let ⟨i, hi⟩ := Function.ne_iff.1 hne; ⟨i, by simpa [D] using hi⟩
  set j := D.min' hDne
  have hjD : u j ≠ d j := (mem_filter.1 (D.min'_mem hDne)).2
  have hbelow : ∀ i, i < j → u i = d i := fun i hi ↦ by
    by_contra h
    exact not_le.2 hi (D.min'_le i (by simp [D, h]))
  have hj : d j < u j := by
    have h1 := hle (j + 1)
    rw [prefixSum_succ j.isLt, prefixSum_succ j.isLt,
      prefixSum_congr fun i hi ↦ (hbelow i (Fin.lt_def.2 hi)).symm] at h1
    exact lt_of_le_of_ne (by simpa using h1) hjD.symm
  set P : Finset (Fin n) := univ.filter fun i ↦ j < i ∧ u i < d i
  have hP : P.Nonempty := by
    by_contra hPe
    have hge : ∀ i, d i ≤ u i := fun i ↦ by
      rcases lt_trichotomy i j with h | rfl | h
      · exact (hbelow i h).ge
      · exact hj.le
      · by_contra h'
        exact hPe ⟨i, by simp [P, h, not_le.1 h']⟩
    have hlt_sum : ∑ i, d i < ∑ i, u i := sum_lt_sum (fun i _ ↦ hge i) ⟨j, mem_univ _, hj⟩
    linarith
  set k := P.min' hP
  have hk : j < k ∧ u k < d k := (mem_filter.1 (P.min'_mem hP)).2
  have hmid : ∀ i, j < i → i < k → d i ≤ u i := fun i hji hik ↦ by
    by_contra h
    exact not_le.2 hik (P.min'_le i (by simp [P, hji, not_le.1 h]))
  set δ := min (u j - d j) (d k - u k)
  have hδpos : 0 < δ := lt_min (sub_pos.2 hj) (sub_pos.2 hk.2)
  have hδlt : δ < u j - u k := by
    have hdkj : d k ≤ d j := hd hk.1.le
    have hδle : δ ≤ u j - d j := min_le_left _ _
    linarith [hk.2]
  refine ⟨j, k, δ, hk.1.ne, hδpos, hδlt, fun l ↦ ?_⟩
  rw [prefixSum_robinHood]
  by_cases hkl : (k : ℕ) < l
  · simpa [hkl, (Fin.lt_def.1 hk.1).trans hkl] using hle l
  by_cases hjl : (j : ℕ) < l
  · have hgap : u j - d j ≤ prefixSum l u - prefixSum l d := by
      rw [prefixSum_def, prefixSum_def, ← sum_sub_distrib]
      refine single_le_sum (f := fun i ↦ u i - d i) (fun i hi ↦ ?_) (by simpa using hjl)
      rcases lt_trichotomy i j with h | rfl | h
      · simp [hbelow i h]
      · exact sub_nonneg.2 hj.le
      · exact sub_nonneg.2 (hmid i h (Fin.lt_def.2 (by simp at hi; omega)))
    simp only [hjl, hkl, ite_true, ite_false, add_zero]
    linarith [min_le_left (u j - d j) (d k - u k)]
  · simpa [hjl, hkl] using hle l

private lemma sum_strictConvexOn_robinHood_lt {n : ℕ} {s : Set ℝ} {g : ℝ → ℝ}
    (hg : StrictConvexOn ℝ s g) {u : Fin n → ℝ} (hu : ∀ i, u i ∈ s) {jj kk : Fin n} {δ : ℝ}
    (hjk : jj ≠ kk) (hδ0 : 0 < δ) (hδlt : δ < u jj - u kk) :
    (∀ i, robinHood u jj kk δ i ∈ s) ∧ ∑ i, g (robinHood u jj kk δ i) < ∑ i, g (u i) := by
  have hpos : 0 < u jj - u kk := hδ0.trans hδlt
  have hujk : u jj ≠ u kk := sub_ne_zero.mp hpos.ne'
  set t := δ / (u jj - u kk)
  have ht0 : 0 < t := div_pos hδ0 hpos
  have ht1 : 0 < 1 - t := sub_pos.mpr ((div_lt_one hpos).mpr hδlt)
  have hsum_t : (1 - t) + t = 1 := sub_add_cancel 1 t
  have hrj : robinHood u jj kk δ jj = (1 - t) * u jj + t * u kk := by
    rw [robinHood_apply_left u hjk]
    dsimp [t]; field_simp; ring
  have hrk : robinHood u jj kk δ kk = t * u jj + (1 - t) * u kk := by
    rw [robinHood_apply_right u hjk]
    dsimp [t]; field_simp; ring
  have hrs : ∀ i, robinHood u jj kk δ i ∈ s := by
    intro i
    rcases eq_or_ne i jj with hij | hij
    · subst i; rw [hrj]; exact hg.1 (hu jj) (hu kk) ht1.le ht0.le hsum_t
    rcases eq_or_ne i kk with hik | hik
    · subst i; rw [hrk]; exact hg.1 (hu jj) (hu kk) ht0.le ht1.le (by ring)
    · rw [robinHood_apply_of_ne u hij hik]; exact hu i
  refine ⟨hrs, ?_⟩
  have hlt_j : g (robinHood u jj kk δ jj) < (1 - t) * g (u jj) + t * g (u kk) := by
    rw [hrj]
    simpa [smul_eq_mul] using hg.2 (hu jj) (hu kk) hujk ht1 ht0 hsum_t
  have hlt_k : g (robinHood u jj kk δ kk) < t * g (u jj) + (1 - t) * g (u kk) := by
    rw [hrk]
    simpa [smul_eq_mul] using hg.2 (hu jj) (hu kk) hujk ht0 ht1 (by ring)
  have hsplit : ∀ f : Fin n → ℝ,
      ∑ i, f i = f jj + f kk + ∑ i ∈ (univ.erase jj).erase kk, f i := by
    intro f
    have hkj : kk ∈ univ.erase jj := mem_erase.mpr ⟨hjk.symm, mem_univ kk⟩
    rw [← add_sum_erase univ f (mem_univ jj), ← add_sum_erase (univ.erase jj) f hkj, add_assoc]
  rw [hsplit (fun i ↦ g (robinHood u jj kk δ i)), hsplit (fun i ↦ g (u i))]
  have hrest : ∑ i ∈ (univ.erase jj).erase kk, g (robinHood u jj kk δ i) =
      ∑ i ∈ (univ.erase jj).erase kk, g (u i) := by
    refine sum_congr rfl fun i hi ↦ ?_
    have hik : i ≠ kk := (mem_erase.mp hi).1
    have hij : i ≠ jj := (mem_erase.mp (mem_erase.mp hi).2).1
    rw [robinHood_apply_of_ne u hij hik]
  linarith

/-- **Strict Karamata inequality (antitone / prefix-sum form)**: if `g` is strictly convex on `s`,
every entry of `u : Fin n → ℝ` lies in `s`, `d : Fin n → ℝ` is antitone with the same total sum
as `u`, and `prefixSum k d ≤ prefixSum k u` for all `k`, then
`∑ i, g (d i) < ∑ i, g (u i) ↔ u ≠ d`. -/
theorem sum_strictConvexOn_lt_iff_of_antitone_of_prefixSum_le {n : ℕ} {s : Set ℝ} {g : ℝ → ℝ}
    (hg : StrictConvexOn ℝ s g) {u d : Fin n → ℝ} (hu : ∀ i, u i ∈ s) (hd : Antitone d)
    (hle : ∀ k, prefixSum k d ≤ prefixSum k u) (hsum : ∑ i, d i = ∑ i, u i) :
    ∑ i, g (d i) < ∑ i, g (u i) ↔ u ≠ d := by
  refine ⟨fun hlt heq ↦ by subst heq; exact lt_irrefl _ hlt, fun hne ↦ ?_⟩
  obtain ⟨j, k, δ, hjk, hδ0, hδlt, hle'⟩ := exists_strict_robinHood_of_antitone hd hle hsum hne
  obtain ⟨hrs, hlt_step⟩ := sum_strictConvexOn_robinHood_lt hg hu hjk hδ0 hδlt
  have hweak := sum_convexOn_le_of_antitone_of_prefixSum_le hg.convexOn hrs hd hle'
    (by rw [sum_robinHood, hsum])
  exact hweak.2.trans_lt hlt_step

end Karamata

end Majorization

namespace TauCeti.Dominates

open Majorization

private lemma prefixSum_comp_revPerm_le_of_dominates {n : ℕ} {x y : Fin n → ℝ}
    (hdom : Dominates x y) (k : ℕ) :
    prefixSum k (y ∘ Fin.revPerm) ≤ prefixSum k (x ∘ Fin.revPerm) := by
  rw [dominates_def] at hdom
  rcases le_or_gt n k with hnk | hkn
  · rw [prefixSum_of_le hnk, prefixSum_of_le hnk]
    have hy_sum : ∑ i, (y ∘ Fin.revPerm) i = ∑ i, y i := Equiv.sum_comp Fin.revPerm y
    have hx_sum : ∑ i, (x ∘ Fin.revPerm) i = ∑ i, x i := Equiv.sum_comp Fin.revPerm x
    linarith [hdom.1]
  · have hnk_le : n - k ≤ n := Nat.sub_le n k
    have hsplit : ∀ z : Fin n → ℝ,
        prefixSum (n - k) z + prefixSum k (z ∘ Fin.revPerm) = ∑ i, z i := by
      intro z
      rw [prefixSum_def, prefixSum_def]
      have hrev : (∑ i ∈ univ.filter (fun i : Fin n ↦ i.val < k), z (Fin.revPerm i)) =
          ∑ i ∈ univ.filter (fun i : Fin n ↦ ¬ i.val < n - k), z i := by
        refine sum_bij (fun i _ ↦ Fin.revPerm i) ?_ ?_ ?_ ?_
        · intro i hi
          simp only [mem_filter, mem_univ, true_and, Fin.revPerm_apply, Fin.val_rev] at hi ⊢
          omega
        · intro i₁ _ i₂ _ h
          exact Fin.revPerm.injective h
        · intro j hj
          refine ⟨Fin.revPerm j, ?_, by simp⟩
          simp only [mem_filter, mem_univ, true_and, Fin.revPerm_apply, Fin.val_rev] at hj ⊢
          omega
        · intro _ _
          rfl
      dsimp only [Function.comp_apply]
      rw [hrev, sum_filter_add_sum_filter_not]
    have hpre : prefixSum (n - k) x ≤ prefixSum (n - k) y := by
      rw [prefixSum_eq_sum_castLE hnk_le, prefixSum_eq_sum_castLE hnk_le]
      exact hdom.2 (n - k) hnk_le
    linarith [hsplit x, hsplit y, hdom.1]

/-- **Weak Karamata inequality (`TauCeti.Dominates` / monotone form)**: if `x` dominates `y`,
`y` is monotone nondecreasing, `g` is convex on `s`, and every entry of `x` lies in `s`, then
every entry of `y` lies in `s` and `∑ i, g (y i) ≤ ∑ i, g (x i)`. -/
theorem sum_convexOn_le {n : ℕ} {x y : Fin n → ℝ} (hdom : Dominates x y)
    (hy : Monotone y) {s : Set ℝ} {g : ℝ → ℝ} (hg : ConvexOn ℝ s g) (hx : ∀ i, x i ∈ s) :
    (∀ i, y i ∈ s) ∧ ∑ i, g (y i) ≤ ∑ i, g (x i) := by
  have hd : Antitone (y ∘ Fin.revPerm) := fun i j hij ↦ hy (Fin.rev_le_rev.mpr hij)
  have hsum : ∑ i, (y ∘ Fin.revPerm) i = ∑ i, (x ∘ Fin.revPerm) i := by
    have hy1 : ∑ i, (y ∘ Fin.revPerm) i = ∑ i, y i := Equiv.sum_comp Fin.revPerm y
    have hx1 : ∑ i, (x ∘ Fin.revPerm) i = ∑ i, x i := Equiv.sum_comp Fin.revPerm x
    rw [hy1, hx1, (dominates_def.mp hdom).1]
  have hres := sum_convexOn_le_of_antitone_of_prefixSum_le hg (fun i ↦ hx (Fin.revPerm i)) hd
    (prefixSum_comp_revPerm_le_of_dominates hdom) hsum
  refine ⟨fun i ↦ by simpa using hres.1 (Fin.revPerm i), ?_⟩
  have hsum_y : ∑ i, g ((y ∘ Fin.revPerm) i) = ∑ i, g (y i) :=
    Equiv.sum_comp Fin.revPerm (g ∘ y)
  have hsum_x : ∑ i, g ((x ∘ Fin.revPerm) i) = ∑ i, g (x i) :=
    Equiv.sum_comp Fin.revPerm (g ∘ x)
  have hle_res : ∑ i, g ((y ∘ Fin.revPerm) i) ≤ ∑ i, g ((x ∘ Fin.revPerm) i) := hres.2
  linarith

/-- **Strict Karamata inequality (`TauCeti.Dominates` / monotone form)**: if `x` dominates `y`,
`y` is monotone nondecreasing, `g` is strictly convex on `s`, and every entry of `x` lies in `s`,
then `∑ i, g (y i) < ∑ i, g (x i) ↔ x ≠ y`. -/
theorem sum_strictConvexOn_lt_iff {n : ℕ} {x y : Fin n → ℝ} (hdom : Dominates x y)
    (hy : Monotone y) {s : Set ℝ} {g : ℝ → ℝ} (hg : StrictConvexOn ℝ s g) (hx : ∀ i, x i ∈ s) :
    ∑ i, g (y i) < ∑ i, g (x i) ↔ x ≠ y := by
  have hd : Antitone (y ∘ Fin.revPerm) := fun i j hij ↦ hy (Fin.rev_le_rev.mpr hij)
  have hsum : ∑ i, (y ∘ Fin.revPerm) i = ∑ i, (x ∘ Fin.revPerm) i := by
    have hy1 : ∑ i, (y ∘ Fin.revPerm) i = ∑ i, y i := Equiv.sum_comp Fin.revPerm y
    have hx1 : ∑ i, (x ∘ Fin.revPerm) i = ∑ i, x i := Equiv.sum_comp Fin.revPerm x
    rw [hy1, hx1, (dominates_def.mp hdom).1]
  have hiff : ∑ i, g ((y ∘ Fin.revPerm) i) < ∑ i, g ((x ∘ Fin.revPerm) i) ↔
      (x ∘ Fin.revPerm) ≠ (y ∘ Fin.revPerm) :=
    sum_strictConvexOn_lt_iff_of_antitone_of_prefixSum_le hg (fun i ↦ hx (Fin.revPerm i))
      hd (prefixSum_comp_revPerm_le_of_dominates hdom) hsum
  have hsum_y : ∑ i, g ((y ∘ Fin.revPerm) i) = ∑ i, g (y i) :=
    Equiv.sum_comp Fin.revPerm (g ∘ y)
  have hsum_x : ∑ i, g ((x ∘ Fin.revPerm) i) = ∑ i, g (x i) :=
    Equiv.sum_comp Fin.revPerm (g ∘ x)
  have hne_iff : (x ∘ Fin.revPerm) ≠ (y ∘ Fin.revPerm) ↔ x ≠ y := by
    refine not_congr ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
    ext i
    simpa using congr_fun h (Fin.revPerm i)
  rw [← hsum_y, ← hsum_x, hiff, hne_iff]

/-- Direct implication form of `TauCeti.Dominates.sum_strictConvexOn_lt_iff`. -/
theorem sum_strictConvexOn_lt {n : ℕ} {x y : Fin n → ℝ} (hdom : Dominates x y)
    (hy : Monotone y) {s : Set ℝ} {g : ℝ → ℝ} (hg : StrictConvexOn ℝ s g) (hx : ∀ i, x i ∈ s)
    (hne : x ≠ y) : ∑ i, g (y i) < ∑ i, g (x i) :=
  (hdom.sum_strictConvexOn_lt_iff hy hg hx).mpr hne

end TauCeti.Dominates

/-! ### 5. Extremal uniform exponent in `vandermondePoly n R ^ m` -/

namespace MvPolynomial

private lemma coeff_mul_X_last_sub_of_gt {n : ℕ} {R : Type*} [CommRing R]
    {G : MvPolynomial (Fin (n + 1)) R} {D : ℕ}
    (hG : ∀ x : Fin (n + 1) →₀ ℕ, D < x (Fin.last n) → G.coeff x = 0)
    (i : Fin n) {m : Fin (n + 1) →₀ ℕ} (hm : D < m (Fin.last n)) :
    (G * (X (Fin.last n) - X i.castSucc)).coeff m =
      G.coeff (m - Finsupp.single (Fin.last n) 1) := by
  have hne : i.castSucc ≠ Fin.last n := Fin.castSucc_ne_last i
  rw [mul_sub, AddMonoidAlgebra.coeff_sub_apply, coeff_mul_X', coeff_mul_X']
  have hmem : Fin.last n ∈ m.support := Finsupp.mem_support_iff.mpr (by omega)
  have hright : (if i.castSucc ∈ m.support then G.coeff (m - Finsupp.single i.castSucc 1)
      else 0) = 0 := by
    split_ifs with hi
    · refine hG _ ?_
      simp [hne.symm, hm]
    · rfl
  simp only [hmem, ↓reduceIte, hright, sub_zero]

private lemma coeff_mul_X_last_sub_pow_of_bound {n : ℕ} {R : Type*} [CommRing R]
    {G : MvPolynomial (Fin (n + 1)) R} {D : ℕ}
    (hG : ∀ x : Fin (n + 1) →₀ ℕ, D < x (Fin.last n) → G.coeff x = 0)
    (i : Fin n) (k : ℕ) :
    (∀ x : Fin (n + 1) →₀ ℕ, D + k < x (Fin.last n) →
      (G * (X (Fin.last n) - X i.castSucc) ^ k).coeff x = 0) ∧
    (∀ x : Fin (n + 1) →₀ ℕ, x (Fin.last n) = D + k →
      (G * (X (Fin.last n) - X i.castSucc) ^ k).coeff x =
        G.coeff (x - Finsupp.single (Fin.last n) k)) := by
  induction k with
  | zero =>
    exact ⟨by simpa using hG, fun x _ ↦ by simp⟩
  | succ k ih =>
    have hstep : ∀ x : Fin (n + 1) →₀ ℕ, D + k < x (Fin.last n) →
        (G * (X (Fin.last n) - X i.castSucc) ^ (k + 1)).coeff x =
          (G * (X (Fin.last n) - X i.castSucc) ^ k).coeff
            (x - Finsupp.single (Fin.last n) 1) := by
      intro x hx
      rw [pow_succ, ← mul_assoc]
      exact coeff_mul_X_last_sub_of_gt ih.1 i hx
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [hstep x (by omega)]
      refine ih.1 _ ?_
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    · rw [hstep x (by omega), ih.2 _ (by simp [hx])]
      congr 1
      ext j
      rcases eq_or_ne j (Fin.last n) with rfl | hj
      · simp
        omega
      · simp [hj]

private lemma coeff_mul_prod_X_last_sub_pow_of_bound {n : ℕ} {R : Type*} [CommRing R]
    (s : Finset (Fin n)) (a : Fin n → ℕ) :
    ∀ {G : MvPolynomial (Fin (n + 1)) R} {D : ℕ},
      (∀ x : Fin (n + 1) →₀ ℕ, D < x (Fin.last n) → G.coeff x = 0) →
      (∀ x : Fin (n + 1) →₀ ℕ, D + (∑ i ∈ s, a i) < x (Fin.last n) →
        (G * ∏ i ∈ s, (X (Fin.last n) - X i.castSucc) ^ a i).coeff x = 0) ∧
      (∀ x : Fin (n + 1) →₀ ℕ, x (Fin.last n) = D + ∑ i ∈ s, a i →
        (G * ∏ i ∈ s, (X (Fin.last n) - X i.castSucc) ^ a i).coeff x =
          G.coeff (x - Finsupp.single (Fin.last n) (∑ i ∈ s, a i))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro G D hG
    exact ⟨by simpa using hG, fun x _ ↦ by simp⟩
  | insert i t hit ih =>
    intro G D hG
    have h1 := coeff_mul_X_last_sub_pow_of_bound hG i (a i)
    have h2 := ih (D := D + a i) h1.1
    rw [prod_insert hit, sum_insert hit, ← mul_assoc, ← add_assoc]
    refine ⟨h2.1, fun x hx ↦ ?_⟩
    have hx' : (x - Finsupp.single (Fin.last n) (∑ j ∈ t, a j)) (Fin.last n) = D + a i := by
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, hx]
      omega
    rw [h2.2 x hx, h1.2 _ hx']
    congr 1
    ext j
    rcases eq_or_ne j (Fin.last n) with rfl | hj
    · simp
      omega
    · simp [hj]

/-- Helper lemma extracting the top-degree `X (Fin.last n)` coefficient of a product
`rename Fin.castSucc F * ∏ i : Fin n, (X (Fin.last n) - X i.castSucc) ^ a i`. -/
theorem coeff_rename_castSucc_mul_prod_X_last_sub_pow {n : ℕ} {R : Type*} [CommRing R]
    (F : MvPolynomial (Fin n) R) (a : Fin n → ℕ) (d' : Fin n →₀ ℕ) (d : Fin (n + 1) →₀ ℕ)
    (hd_cast : ∀ i : Fin n, d i.castSucc = d' i) (hd_last : d (Fin.last n) = ∑ i : Fin n, a i) :
    (rename Fin.castSucc F *
      ∏ i : Fin n, (X (Fin.last n) - X i.castSucc : MvPolynomial (Fin (n + 1)) R) ^ a i).coeff d =
      F.coeff d' := by
  have hG0 : ∀ x : Fin (n + 1) →₀ ℕ, 0 < x (Fin.last n) →
      (rename Fin.castSucc F).coeff x = 0 := by
    intro x hx
    refine coeff_rename_eq_zero Fin.castSucc F x fun u hu ↦ ?_
    have h0 : (u.mapDomain Fin.castSucc) (Fin.last n) = 0 := by
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨i, hi⟩
      exact Fin.castSucc_ne_last i hi
    rw [hu] at h0
    omega
  have htop := (coeff_mul_prod_X_last_sub_pow_of_bound univ a hG0).2 d (by omega)
  rw [htop]
  have hmap : d - Finsupp.single (Fin.last n) (∑ i : Fin n, a i) =
      d'.mapDomain Fin.castSucc := by
    ext k
    refine Fin.lastCases ?_ ?_ k
    · have h0 : (d'.mapDomain Fin.castSucc) (Fin.last n) = 0 := by
        apply Finsupp.mapDomain_of_notMem_range
        rintro ⟨i, hi⟩
        exact Fin.castSucc_ne_last i hi
      simp [h0, hd_last]
    · intro i
      have h1 : (d'.mapDomain Fin.castSucc) i.castSucc = d' i :=
        Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n) d' i
      simp [Fin.castSucc_ne_last, hd_cast i, h1]
  rw [hmap]
  exact coeff_rename_mapDomain Fin.castSucc (Fin.castSucc_injective n) F d'

/-- **Uniform-state coefficient of `vandermondePoly n R ^ m`**: the coefficient of the uniform
exponent vector `i ↦ m * (i : ℕ)` in `vandermondePoly n R ^ m` equals `1`. -/
theorem coeff_vandermondePoly_pow_uniform (n m : ℕ) (R : Type*) [CommRing R] :
    (vandermondePoly n R ^ m).coeff
      (Finsupp.equivFunOnFinite.symm (fun i : Fin n ↦ m * (i : ℕ))) = 1 := by
  induction n with
  | zero =>
    have h0 : Finsupp.equivFunOnFinite.symm (fun i : Fin 0 ↦ m * (i : ℕ)) = 0 := by
      ext i
      exact Fin.elim0 i
    rw [vandermondePoly_zero, one_pow, h0, coeff_one]
    simp
  | succ n ih =>
    rw [vandermondePoly_succ, mul_pow, ← map_pow, ← prod_pow]
    have hlast : (Finsupp.equivFunOnFinite.symm (fun i : Fin (n + 1) ↦ m * (i : ℕ))) (Fin.last n) =
        ∑ _i : Fin n, m := by
      simp [mul_comm]
    rw [coeff_rename_castSucc_mul_prod_X_last_sub_pow (vandermondePoly n R ^ m) (fun _ ↦ m)
      (Finsupp.equivFunOnFinite.symm (fun i : Fin n ↦ m * (i : ℕ))) _
      (fun i ↦ by simp) hlast]
    exact ih

private lemma weight_le_of_mem_support_mul {σ R : Type*} [CommRing R] (w : (σ →₀ ℕ) →+ ℕ)
    {P Q : MvPolynomial σ R} {A B : ℕ}
    (hP : ∀ d ∈ P.support, w d ≤ A) (hQ : ∀ d ∈ Q.support, w d ≤ B) :
    ∀ d ∈ (P * Q).support, w d ≤ A + B := by
  classical
  intro d hd
  obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := mem_add.mp (support_mul P Q hd)
  rw [map_add]
  exact add_le_add (hP d₁ hd₁) (hQ d₂ hd₂)

private lemma weight_le_of_mem_support_prod {ι σ R : Type*} [CommRing R] (w : (σ →₀ ℕ) →+ ℕ)
    (s : Finset ι) (P : ι → MvPolynomial σ R) (A : ι → ℕ)
    (hP : ∀ x ∈ s, ∀ d ∈ (P x).support, w d ≤ A x) :
    ∀ d ∈ (∏ x ∈ s, P x).support, w d ≤ ∑ x ∈ s, A x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro d hd
    rw [prod_empty] at hd
    have hd0 : d = 0 := by
      by_contra hne
      rw [mem_support_iff, coeff_one] at hd
      simp [hne] at hd
    subst hd0
    simp
  | insert a t hat ih =>
    intro d hd
    rw [prod_insert hat] at hd
    rw [sum_insert hat]
    exact weight_le_of_mem_support_mul w (hP a (mem_insert_self a t))
      (ih fun x hx ↦ hP x (mem_insert_of_mem hx)) d hd

private lemma weight_le_of_mem_support_pow {σ R : Type*} [CommRing R] (w : (σ →₀ ℕ) →+ ℕ)
    {P : MvPolynomial σ R} {A : ℕ} (hP : ∀ d ∈ P.support, w d ≤ A) (m : ℕ) :
    ∀ d ∈ (P ^ m).support, w d ≤ m * A := by
  classical
  induction m with
  | zero =>
    intro d hd
    rw [pow_zero] at hd
    have hd0 : d = 0 := by
      by_contra hne
      rw [mem_support_iff, coeff_one] at hd
      simp [hne] at hd
    subst hd0
    simp
  | succ m ih =>
    intro d hd
    rw [pow_succ'] at hd
    rw [Nat.succ_mul, add_comm]
    exact weight_le_of_mem_support_mul w hP ih d hd

/-- Every exponent `d` in the support of `vandermondePoly n R ^ m` has total degree
`∑ i, d i = m * n.choose 2`. -/
theorem sum_eq_of_mem_support_vandermondePoly_pow {n m : ℕ} {R : Type*} [CommRing R]
    {d : Fin n →₀ ℕ} (hd : d ∈ (vandermondePoly n R ^ m).support) :
    (∑ i : Fin n, d i) = m * n.choose 2 := by
  have hhom := isHomogeneous_vandermondePoly_pow n m R (mem_support_iff.mp hd)
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hhom

/-- **Suffix-sum bound for `vandermondePoly n R ^ m`**: for every `d` in the support of
`vandermondePoly n R ^ m` and every `r : ℕ`, the suffix sum of `d` from index `r` upward is
at most the suffix sum of the uniform state `i ↦ m * (i : ℕ)`. -/
theorem suffixSum_le_of_mem_support_vandermondePoly_pow {n m : ℕ} {R : Type*} [CommRing R]
    {d : Fin n →₀ ℕ} (hd : d ∈ (vandermondePoly n R ^ m).support) (r : ℕ) :
    (∑ k ∈ univ.filter (fun k : Fin n ↦ r ≤ k.val), d k) ≤
      ∑ k ∈ univ.filter (fun k : Fin n ↦ r ≤ k.val), m * (k : ℕ) := by
  let S_r : Finset (Fin n) := univ.filter fun k : Fin n ↦ r ≤ k.val
  let w : (Fin n →₀ ℕ) →+ ℕ :=
    { toFun := fun f ↦ ∑ k ∈ S_r, f k
      map_zero' := by simp
      map_add' := fun f g ↦ by simp [sum_add_distrib] }
  have hfactor : ∀ (i j : Fin n), i < j →
      ∀ f ∈ (X j - X i : MvPolynomial (Fin n) R).support,
        w f ≤ if r ≤ j.val then 1 else 0 := by
    intro i j hij f hf
    have hsupp : f = Finsupp.single j 1 ∨ f = Finsupp.single i 1 := by
      by_contra hnot
      push Not at hnot
      rw [mem_support_iff, AddMonoidAlgebra.coeff_sub_apply, coeff_X, coeff_X] at hf
      simp [hnot.1, hnot.2] at hf
    split_ifs with hrj
    · rcases hsupp with rfl | rfl <;>
      · dsimp [w]
        calc
          (∑ k ∈ S_r, (Finsupp.single _ 1 : Fin n →₀ ℕ) k)
              ≤ ∑ k : Fin n, (Finsupp.single _ 1 : Fin n →₀ ℕ) k :=
                sum_le_sum_of_subset (filter_subset _ _)
          _ = 1 := by simp
    · have hri : ¬ r ≤ i.val := by omega
      rcases hsupp with rfl | rfl
      · dsimp [w]
        refine Nat.le_zero.mpr (sum_eq_zero fun k hk ↦ ?_)
        have hkj : k ≠ j := fun h ↦ hrj (h ▸ (mem_filter.mp hk).2)
        simp [hkj.symm]
      · dsimp [w]
        refine Nat.le_zero.mpr (sum_eq_zero fun k hk ↦ ?_)
        have hki : k ≠ i := fun h ↦ hri (h ▸ (mem_filter.mp hk).2)
        simp [hki.symm]
  have hvdm : ∀ f ∈ (vandermondePoly n R).support,
      w f ≤ ∑ j ∈ S_r, (j : ℕ) := by
    intro f hf
    rw [vandermondePoly_def] at hf
    have h1 := weight_le_of_mem_support_prod w univ
      (fun i : Fin n ↦ ∏ j ∈ Ioi i, (X j - X i : MvPolynomial (Fin n) R))
      (fun i : Fin n ↦ ∑ j ∈ Ioi i, if r ≤ j.val then 1 else 0)
      (fun i _ g hg ↦ weight_le_of_mem_support_prod w (Ioi i)
        (fun j ↦ (X j - X i : MvPolynomial (Fin n) R))
        (fun j ↦ if r ≤ j.val then 1 else 0)
        (fun j hj h hh ↦ hfactor i j (mem_Ioi.mp hj) h hh) g hg) f hf
    refine h1.trans_eq ?_
    calc
      (∑ i : Fin n, ∑ j ∈ Ioi i, if r ≤ j.val then 1 else 0)
          = ∑ i : Fin n, ∑ j : Fin n, if i < j then (if r ≤ j.val then 1 else 0) else 0 := by
            refine sum_congr rfl fun i _ ↦ ?_
            rw [← sum_filter (p := fun j : Fin n ↦ i < j)]
            congr 1
            ext j
            simp
      _ = ∑ j : Fin n, ∑ i : Fin n, if i < j then (if r ≤ j.val then 1 else 0) else 0 :=
            sum_comm
      _ = ∑ j : Fin n, if r ≤ j.val then (j : ℕ) else 0 := by
            refine sum_congr rfl fun j _ ↦ ?_
            split_ifs with hrj
            · rw [← sum_filter (p := fun i : Fin n ↦ i < j), sum_const, smul_eq_mul, mul_one]
              have hIio : (univ.filter fun i : Fin n ↦ i < j) = Iio j := by ext i; simp
              rw [hIio, Fin.card_Iio]
            · simp
      _ = ∑ j ∈ S_r, (j : ℕ) := by rw [← sum_filter]
  have hpow := weight_le_of_mem_support_pow w hvdm m d hd
  simpa [w, S_r, mul_sum] using hpow

/-- **Uniform-state dominance in `vandermondePoly n R ^ m`**: the uniform tuple
`fun i : Fin n ↦ m * (i : ℕ)` dominates every exponent vector in the support of
`vandermondePoly n R ^ m`. -/
theorem dominates_uniform_of_mem_support_vandermondePoly_pow {n m : ℕ} {R : Type*} [CommRing R]
    {d : Fin n →₀ ℕ} (hd : d ∈ (vandermondePoly n R ^ m).support) :
    TauCeti.Dominates (fun i : Fin n ↦ m * (i : ℕ)) (fun i : Fin n ↦ d i) := by
  have htot_d : (∑ i : Fin n, d i) = m * n.choose 2 :=
    sum_eq_of_mem_support_vandermondePoly_pow hd
  have htot_u : (∑ i : Fin n, m * (i : ℕ)) = m * n.choose 2 := by
    rw [← mul_sum, sum_fin_val_eq_choose_two]
  rw [TauCeti.dominates_def]
  refine ⟨htot_d.trans htot_u.symm, fun k hk ↦ ?_⟩
  have hsuff := suffixSum_le_of_mem_support_vandermondePoly_pow hd k
  have hsplit : ∀ f : Fin n → ℕ,
      (∑ j : Fin k, f (Fin.castLE hk j)) +
        (∑ i ∈ univ.filter (fun i : Fin n ↦ k ≤ i.val), f i) = ∑ i : Fin n, f i := by
    intro f
    rw [← TauCeti.prefixSum_eq_sum_castLE hk f, TauCeti.prefixSum_def]
    have hnot : (univ.filter fun i : Fin n ↦ k ≤ i.val) =
        (univ.filter fun i : Fin n ↦ ¬ i.val < k) := by
      ext i
      simp
    rw [hnot, sum_filter_add_sum_filter_not]
  have h1 := hsplit (fun i ↦ m * (i : ℕ))
  have h2 := hsplit (fun i ↦ d i)
  omega

private lemma cast_dominates_real {n : ℕ} {a b : Fin n → ℕ} (h : TauCeti.Dominates a b) :
    TauCeti.Dominates (fun i ↦ (a i : ℝ)) (fun i ↦ (b i : ℝ)) := by
  rw [TauCeti.dominates_def] at h ⊢
  refine ⟨by exact_mod_cast h.1, fun k hk ↦ by exact_mod_cast h.2 k hk⟩

/-- For any monotone tuple `μ : Fin n → ℕ` in the support of `vandermondePoly n R ^ m` and any
convex function `g` on `s` (containing all `m * i`), `∑ i, g (μ i) ≤ ∑ i, g (m * i)`. -/
theorem sum_convexOn_le_uniform_of_mem_support_vandermondePoly_pow {n m : ℕ} {R : Type*}
    [CommRing R] {μ : Fin n → ℕ} (hμ_mono : Monotone μ)
    (hμ_supp : Finsupp.equivFunOnFinite.symm μ ∈ (vandermondePoly n R ^ m).support)
    {s : Set ℝ} {g : ℝ → ℝ} (hg : ConvexOn ℝ s g) (hs : ∀ i : Fin n, (m * (i : ℕ) : ℝ) ∈ s) :
    ∑ i : Fin n, g (μ i) ≤ ∑ i : Fin n, g (m * (i : ℕ)) := by
  have hdom : TauCeti.Dominates (fun i : Fin n ↦ m * (i : ℕ)) μ := by
    simpa using dominates_uniform_of_mem_support_vandermondePoly_pow hμ_supp
  have hmono_real : Monotone (fun i : Fin n ↦ (μ i : ℝ)) := fun i j hij ↦
    Nat.cast_le.mpr (hμ_mono hij)
  simpa using ((cast_dominates_real hdom).sum_convexOn_le hmono_real hg (by simpa using hs)).2

/-- **Strict convex maximization at the uniform state of `vandermondePoly n R ^ m`**: for any
monotone tuple `μ : Fin n → ℕ` in the support of `vandermondePoly n R ^ m` and any strictly convex
function `g` on `s`, `∑ i, g (μ i) < ∑ i, g (m * i) ↔ μ ≠ fun i ↦ m * (i : ℕ)`. -/
theorem sum_strictConvexOn_lt_uniform_iff_of_mem_support_vandermondePoly_pow {n m : ℕ} {R : Type*}
    [CommRing R] {μ : Fin n → ℕ} (hμ_mono : Monotone μ)
    (hμ_supp : Finsupp.equivFunOnFinite.symm μ ∈ (vandermondePoly n R ^ m).support)
    {s : Set ℝ} {g : ℝ → ℝ} (hg : StrictConvexOn ℝ s g)
    (hs : ∀ i : Fin n, (m * (i : ℕ) : ℝ) ∈ s) :
    (∑ i : Fin n, g (μ i) < ∑ i : Fin n, g (m * (i : ℕ))) ↔ μ ≠ fun i : Fin n ↦ m * (i : ℕ) := by
  have hdom : TauCeti.Dominates (fun i : Fin n ↦ m * (i : ℕ)) μ := by
    simpa using dominates_uniform_of_mem_support_vandermondePoly_pow hμ_supp
  have hmono_real : Monotone (fun i : Fin n ↦ (μ i : ℝ)) := fun i j hij ↦
    Nat.cast_le.mpr (hμ_mono hij)
  have hiff := (cast_dominates_real hdom).sum_strictConvexOn_lt_iff hmono_real hg
    (by simpa using hs)
  have hne : ((fun i : Fin n ↦ ((m * (i : ℕ) : ℕ) : ℝ)) ≠ fun i : Fin n ↦ (μ i : ℝ)) ↔
      μ ≠ fun i : Fin n ↦ m * (i : ℕ) := by
    refine not_congr ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
    ext i
    exact_mod_cast (congr_fun h i).symm
  simpa [Nat.cast_mul] using hiff.trans hne

/-- **Quadratic maximization at the uniform state of `vandermondePoly n R ^ m`**: for every
monotone tuple `μ : Fin n → ℕ` in the support of `vandermondePoly n R ^ m`,
`∑ i, (μ i) ^ 2 ≤ ∑ i, (m * i) ^ 2`. -/
theorem sum_sq_le_uniform_of_mem_support_vandermondePoly_pow {n m : ℕ} {R : Type*} [CommRing R]
    {μ : Fin n → ℕ} (hμ_mono : Monotone μ)
    (hμ_supp : Finsupp.equivFunOnFinite.symm μ ∈ (vandermondePoly n R ^ m).support) :
    ∑ i : Fin n, (μ i) ^ 2 ≤ ∑ i : Fin n, (m * (i : ℕ)) ^ 2 := by
  have hreal := sum_convexOn_le_uniform_of_mem_support_vandermondePoly_pow hμ_mono hμ_supp
    strictConvexOn_sq_univ.convexOn (fun _ ↦ Set.mem_univ _)
  exact_mod_cast hreal

/-- **Strict quadratic rigidity at the uniform state of `vandermondePoly n R ^ m`**: for every
monotone tuple `μ : Fin n → ℕ` in the support of `vandermondePoly n R ^ m`,
`∑ i, (μ i) ^ 2 = ∑ i, (m * i) ^ 2 ↔ μ = fun i ↦ m * (i : ℕ)`. -/
theorem sum_sq_eq_uniform_iff_of_mem_support_vandermondePoly_pow {n m : ℕ} {R : Type*}
    [CommRing R] {μ : Fin n → ℕ} (hμ_mono : Monotone μ)
    (hμ_supp : Finsupp.equivFunOnFinite.symm μ ∈ (vandermondePoly n R ^ m).support) :
    (∑ i : Fin n, (μ i) ^ 2 = ∑ i : Fin n, (m * (i : ℕ)) ^ 2) ↔
      μ = fun i : Fin n ↦ m * (i : ℕ) := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  by_contra hne
  have hlt := (sum_strictConvexOn_lt_uniform_iff_of_mem_support_vandermondePoly_pow
    hμ_mono hμ_supp strictConvexOn_sq_univ (fun _ ↦ Set.mem_univ _)).mpr hne
  have hlt_nat : ∑ i : Fin n, (μ i) ^ 2 < ∑ i : Fin n, (m * (i : ℕ)) ^ 2 := by
    exact_mod_cast hlt
  exact hlt_nat.ne heq

end MvPolynomial

/-! ### 6. Consecutive state dominance for `StrictMono` tuples -/

namespace Majorization

open TauCeti

private lemma monotone_sub_val_of_strictMono_int {n : ℕ} {μ : Fin n → ℤ} (hμ : StrictMono μ) :
    Monotone (fun i : Fin n ↦ μ i - (i : ℤ)) := by
  intro i j hij
  have hstep : ∀ (d : ℕ) (hd : (i : ℕ) + d < n),
      μ i - (i : ℤ) ≤ μ ⟨(i : ℕ) + d, hd⟩ - (((i : ℕ) + d : ℕ) : ℤ) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have hd' : (i : ℕ) + d < n := by omega
      have hle := ih hd'
      have hlt : μ ⟨(i : ℕ) + d, hd'⟩ < μ ⟨(i : ℕ) + (d + 1), hd⟩ :=
        hμ (Fin.mk_lt_mk.mpr (by omega))
      push_cast at hle ⊢
      omega
  have hj := hstep ((j : ℕ) - (i : ℕ)) (by omega)
  have hjeq : (⟨(i : ℕ) + ((j : ℕ) - (i : ℕ)), by omega⟩ : Fin n) = j := by
    ext
    exact Nat.add_sub_of_le hij
  have hnat : (i : ℕ) + ((j : ℕ) - (i : ℕ)) = (j : ℕ) := Nat.add_sub_of_le hij
  simpa [hjeq, hnat] using hj

/-- **Consecutive dominance over `ℤ`**: every strictly increasing integer tuple `μ : Fin n → ℤ`
with `∑ i, μ i = ∑ i, (c + i)` dominates the consecutive tuple `fun i ↦ c + (i : ℤ)`. -/
theorem dominates_add_val_of_strictMono_int {n : ℕ} {μ : Fin n → ℤ} (hμ : StrictMono μ)
    {c : ℤ} (hsum : ∑ i : Fin n, μ i = ∑ i : Fin n, (c + (i : ℤ))) :
    Dominates μ (fun i : Fin n ↦ c + (i : ℤ)) := by
  rw [dominates_def]
  refine ⟨hsum.symm, fun k hk ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    simp
  let b : Fin n → ℤ := fun i ↦ μ i - (i : ℤ)
  have hb_mono : Monotone b := monotone_sub_val_of_strictMono_int hμ
  have hb_sum : ∑ i : Fin n, b i = (n : ℤ) * c := by
    dsimp [b]
    rw [sum_sub_distrib, hsum, sum_add_distrib, add_sub_cancel_right, sum_const, card_fin,
      nsmul_eq_mul]
  let P : Finset (Fin n) := univ.filter fun i : Fin n ↦ i.val < k
  let S : Finset (Fin n) := univ.filter fun i : Fin n ↦ ¬ i.val < k
  have hcardP : #P = k := by
    have hmap : (univ : Finset (Fin k)).map (Fin.castLEEmb hk) = P := by
      ext i
      simp only [P, mem_map, mem_univ, true_and, Fin.castLEEmb_apply, mem_filter]
      exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ j.isLt, fun hi ↦ ⟨⟨i, hi⟩, rfl⟩⟩
    rw [← hmap, card_map, card_fin]
  have hcardS : #S = n - k := by
    have htot := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (p := fun i : Fin n ↦ i.val < k)
    dsimp [P, S] at hcardP ⊢
    rw [card_fin] at htot
    omega
  have hcross : ((n - k : ℕ) : ℤ) * (∑ j ∈ P, b j) ≤ (k : ℤ) * (∑ i ∈ S, b i) := by
    have h1 : ∑ j ∈ P, ∑ i ∈ S, b j ≤ ∑ j ∈ P, ∑ i ∈ S, b i :=
      sum_le_sum fun j hj ↦ sum_le_sum fun i hi ↦ by
        have hjk : j.val < k := (mem_filter.mp hj).2
        have hik : ¬ i.val < k := (mem_filter.mp hi).2
        exact hb_mono (Fin.le_def.mpr (by omega))
    simpa [sum_const, hcardP, hcardS, nsmul_eq_mul, mul_comm, mul_sum, sum_comm (s := P)] using h1
  have hsplit_b : (∑ j ∈ P, b j) + (∑ i ∈ S, b i) = (n : ℤ) * c := by
    simpa [P, S, hb_sum] using
      sum_filter_add_sum_filter_not (univ : Finset (Fin n)) (fun i : Fin n ↦ i.val < k) b
  have hn_pos : (0 : ℤ) < (n : ℤ) := by positivity
  have hnk_cast : ((n - k : ℕ) : ℤ) + (k : ℤ) = (n : ℤ) := by exact_mod_cast Nat.sub_add_cancel hk
  have hn_mul : (n : ℤ) * (∑ j ∈ P, b j) ≤ (n : ℤ) * ((k : ℤ) * c) := by
    calc
      (n : ℤ) * (∑ j ∈ P, b j)
          = ((n - k : ℕ) : ℤ) * (∑ j ∈ P, b j) + (k : ℤ) * (∑ j ∈ P, b j) := by
            rw [← hnk_cast, add_mul]
      _ ≤ (k : ℤ) * (∑ i ∈ S, b i) + (k : ℤ) * (∑ j ∈ P, b j) :=
            add_le_add_left hcross _
      _ = (k : ℤ) * ((∑ j ∈ P, b j) + (∑ i ∈ S, b i)) := by ring
      _ = (n : ℤ) * ((k : ℤ) * c) := by rw [hsplit_b]; ring
  have hPb : ∑ j ∈ P, b j ≤ (k : ℤ) * c := le_of_mul_le_mul_left hn_mul hn_pos
  have hcastP : ∑ j : Fin k, b (Fin.castLE hk j) = ∑ j ∈ P, b j := by
    rw [← prefixSum_eq_sum_castLE hk b, prefixSum_def]
  have hPb' : ∑ j : Fin k, (μ (Fin.castLE hk j) - ((j : ℕ) : ℤ)) ≤ ∑ _j : Fin k, c := by
    simpa [b, sum_const, card_fin, nsmul_eq_mul] using hcastP.trans_le hPb
  rw [sum_sub_distrib] at hPb'
  rw [sum_add_distrib]
  simp only [Fin.val_castLE]
  linarith

/-- **Consecutive dominance over `ℕ`**: every strictly increasing tuple `μ : Fin n → ℕ` with
`∑ i, μ i = ∑ i, (c + i)` dominates the consecutive tuple `fun i ↦ c + (i : ℕ)`. -/
theorem dominates_add_val_of_strictMono {n : ℕ} {μ : Fin n → ℕ} (hμ : StrictMono μ)
    {c : ℕ} (hsum : ∑ i : Fin n, μ i = ∑ i : Fin n, (c + (i : ℕ))) :
    Dominates μ (fun i : Fin n ↦ c + (i : ℕ)) := by
  have hμ_int : StrictMono (fun i : Fin n ↦ (μ i : ℤ)) := fun i j hij ↦
    Int.ofNat_lt.mpr (hμ hij)
  have hsum_int : ∑ i : Fin n, (μ i : ℤ) = ∑ i : Fin n, ((c : ℤ) + (i : ℤ)) := by
    exact_mod_cast hsum
  have hdom_int := dominates_add_val_of_strictMono_int hμ_int hsum_int
  rw [dominates_def] at hdom_int ⊢
  refine ⟨hsum.symm, fun k hk ↦ ?_⟩
  have hk_int := hdom_int.2 k hk
  exact_mod_cast hk_int

/-- **Weak Karamata minimization at the consecutive tuple**: for any strictly increasing tuple
`μ : Fin n → ℕ` with `∑ i, μ i = ∑ i, (c + i)` and any convex function `g` on `s` containing the
values of `μ`, `∑ i, g (c + i) ≤ ∑ i, g (μ i)`. -/
theorem sum_convexOn_add_val_le_of_strictMono {n : ℕ} {μ : Fin n → ℕ} (hμ : StrictMono μ)
    {c : ℕ} (hsum : ∑ i : Fin n, μ i = ∑ i : Fin n, (c + (i : ℕ)))
    {s : Set ℝ} {g : ℝ → ℝ} (hg : ConvexOn ℝ s g) (hμs : ∀ i : Fin n, (μ i : ℝ) ∈ s) :
    ∑ i : Fin n, g (c + (i : ℕ)) ≤ ∑ i : Fin n, g (μ i) := by
  have hdom := dominates_add_val_of_strictMono hμ hsum
  have hdom_real : Dominates (fun i : Fin n ↦ (μ i : ℝ))
      (fun i : Fin n ↦ ((c + (i : ℕ) : ℕ) : ℝ)) := by
    rw [dominates_def] at hdom ⊢
    exact ⟨by exact_mod_cast hdom.1, fun k hk ↦ by exact_mod_cast hdom.2 k hk⟩
  have hmono : Monotone (fun i : Fin n ↦ ((c + (i : ℕ) : ℕ) : ℝ)) := by
    intro i j hij
    dsimp
    exact_mod_cast Nat.add_le_add_left hij c
  simpa [Nat.cast_add] using (hdom_real.sum_convexOn_le hmono hg hμs).2

/-- **Strict Karamata minimization at the consecutive tuple**: for any strictly increasing tuple
`μ : Fin n → ℕ` with `∑ i, μ i = ∑ i, (c + i)` and any strictly convex function `g` on `s`
containing the values of `μ`, `∑ i, g (c + i) < ∑ i, g (μ i) ↔ μ ≠ fun i ↦ c + (i : ℕ)`. -/
theorem sum_strictConvexOn_add_val_lt_iff_of_strictMono {n : ℕ} {μ : Fin n → ℕ}
    (hμ : StrictMono μ) {c : ℕ} (hsum : ∑ i : Fin n, μ i = ∑ i : Fin n, (c + (i : ℕ)))
    {s : Set ℝ} {g : ℝ → ℝ} (hg : StrictConvexOn ℝ s g) (hμs : ∀ i : Fin n, (μ i : ℝ) ∈ s) :
    (∑ i : Fin n, g (c + (i : ℕ)) < ∑ i : Fin n, g (μ i)) ↔ μ ≠ fun i : Fin n ↦ c + (i : ℕ) := by
  have hdom := dominates_add_val_of_strictMono hμ hsum
  have hdom_real : Dominates (fun i : Fin n ↦ (μ i : ℝ))
      (fun i : Fin n ↦ ((c + (i : ℕ) : ℕ) : ℝ)) := by
    rw [dominates_def] at hdom ⊢
    exact ⟨by exact_mod_cast hdom.1, fun k hk ↦ by exact_mod_cast hdom.2 k hk⟩
  have hmono : Monotone (fun i : Fin n ↦ ((c + (i : ℕ) : ℕ) : ℝ)) := by
    intro i j hij
    dsimp
    exact_mod_cast Nat.add_le_add_left hij c
  have hiff := hdom_real.sum_strictConvexOn_lt_iff hmono hg hμs
  have hne : ((fun i : Fin n ↦ (μ i : ℝ)) ≠ fun i : Fin n ↦ ((c + (i : ℕ) : ℕ) : ℝ)) ↔
      μ ≠ fun i : Fin n ↦ c + (i : ℕ) := by
    refine not_congr ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
    ext i
    exact_mod_cast congr_fun h i
  simpa [Nat.cast_add] using hiff.trans hne

/-- **Quadratic minimization at the consecutive tuple**: for every strictly increasing tuple
`μ : Fin n → ℕ` with `∑ i, μ i = ∑ i, (c + i)`, `∑ i, (c + i) ^ 2 ≤ ∑ i, (μ i) ^ 2`. -/
theorem sum_sq_add_val_le_of_strictMono {n : ℕ} {μ : Fin n → ℕ} (hμ : StrictMono μ)
    {c : ℕ} (hsum : ∑ i : Fin n, μ i = ∑ i : Fin n, (c + (i : ℕ))) :
    ∑ i : Fin n, (c + (i : ℕ)) ^ 2 ≤ ∑ i : Fin n, (μ i) ^ 2 := by
  have hreal := sum_convexOn_add_val_le_of_strictMono hμ hsum strictConvexOn_sq_univ.convexOn
    (fun _ ↦ Set.mem_univ _)
  exact_mod_cast hreal

/-- **Strict quadratic rigidity at the consecutive tuple**: for every strictly increasing tuple
`μ : Fin n → ℕ` with `∑ i, μ i = ∑ i, (c + i)`,
`∑ i, (c + i) ^ 2 = ∑ i, (μ i) ^ 2 ↔ μ = fun i ↦ c + (i : ℕ)`. -/
theorem sum_sq_add_val_eq_iff_of_strictMono {n : ℕ} {μ : Fin n → ℕ} (hμ : StrictMono μ)
    {c : ℕ} (hsum : ∑ i : Fin n, μ i = ∑ i : Fin n, (c + (i : ℕ))) :
    (∑ i : Fin n, (c + (i : ℕ)) ^ 2 = ∑ i : Fin n, (μ i) ^ 2) ↔
      μ = fun i : Fin n ↦ c + (i : ℕ) := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  by_contra hne
  have hlt := (sum_strictConvexOn_add_val_lt_iff_of_strictMono hμ hsum strictConvexOn_sq_univ
    (fun _ ↦ Set.mem_univ _)).mpr hne
  have hlt_nat : ∑ i : Fin n, (c + (i : ℕ)) ^ 2 < ∑ i : Fin n, (μ i) ^ 2 := by
    exact_mod_cast hlt
  exact hlt_nat.ne heq

end Majorization
