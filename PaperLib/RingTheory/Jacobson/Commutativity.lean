/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import TauCeti.RingTheory.TwoSidedIdeal.Quotient

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.LittleWedderburn

/-!
# Jacobson's Commutativity Theorem

This module proves Jacobson's Commutativity Theorem (1945) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`): every associative unital ring `R` in which each
element `x` satisfies `x ^ n = x` for some integer `n > 1` (depending on `x`) is commutative.

The argument proceeds in four stages:

1. **Reducedness and central idempotents**: any ring satisfying `∀ x, ∃ n > 1, x ^ n = x` is
   reduced (`Ring.isReduced_of_forall_exists_pow_eq`), and every idempotent in a reduced ring is
   central (`IsIdempotentElem.commute_of_isReduced`).
2. **Division-ring case**: a division ring `D` satisfying the power-reproduction hypothesis has
   prime characteristic `p`. Assuming `a * b ≠ b * a`, the subfield `F = 𝔽_p[a]` is finite of order
   `q = p ^ k`; applying `X ^ q - X = ∏ c : F, (X - C c)` to the `F`-linear inner derivation
   `δ(y) = y * a - a * y` yields a nonzero `c ∈ F` and a nonzero eigenvector `u ∈ D` with
   `u * a = (a + c) * u`. Since `u` has finite multiplicative order, `K = ∑ j < s, F * u ^ j` is a
   finite division subring of `D` containing `a` and `u`, contradicting Wedderburn's Little Theorem
   (`littleWedderburn`).
3. **General ring case**: given `a * b ≠ b * a`, Zorn's lemma produces a two-sided ideal `M`
   maximal among those excluding `c = a * b - b * a`. In the subdirectly irreducible quotient
   `S = R ⧸ M`, every idempotent is central and hence trivial (`0` or `1`), forcing every nonzero
   element to be invertible and reducing to the division-ring case.
4. **Quotient corollaries and witnesses**: the theorem yields commutativity of quotients `R ⧸ A`
   whenever `x ^ n - x ∈ A` for every `x`, together with positive and sharpness witnesses over
   `ZMod 6` and `Matrix (Fin 2) (Fin 2) (ZMod 2)`.

## Main definitions

* `Ring.commRingOfForallExistsPowEq`: non-instance `CommRing R` constructor from Jacobson's
  power-reproduction hypothesis.

## Main results

* `Ring.isReduced_of_forall_exists_pow_eq`: a monoid with zero in which every element satisfies
  `x ^ n = x` for some `n > 1` is reduced.
* `IsIdempotentElem.commute_of_isReduced`: every idempotent in a reduced ring commutes with every
  element of the ring.
* `DivisionRing.mul_comm_of_forall_exists_pow_eq`: Jacobson's Commutativity Theorem for division
  rings.
* `Ring.mul_comm_of_forall_exists_pow_eq`: Jacobson's Commutativity Theorem for associative unital
  rings.
* `Ring.mul_comm_of_pow_eq`: uniform-exponent specialization (`1 < n` and `∀ x, x ^ n = x`).
* `TwoSidedIdeal.quotient_mul_comm_of_forall_exists_pow_eq`,
  `TwoSidedIdeal.quotient_mul_comm_of_pow_sub_mem`: commutativity of two-sided ideal quotients
  satisfying `x ^ n - x ∈ A`.
* `Ring.zmod_six_pow_three_eq`, `Ring.not_forall_exists_pow_eq_matrix_fin_two_zmod_two`:
  concrete positive and sharpness witnesses over `ZMod 6` and `Matrix (Fin 2) (Fin 2) (ZMod 2)`.

## References

* N. Jacobson, *Structure theory for algebraic algebras of bounded degree*, Ann. of Math. **46**
  (1945), 695–707, DOI: 10.2307/1969205.
* N. Jacobson, *Structure of Rings*, AMS Colloquium Publications, Vol. 37, 1956.
* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Springer, 2001, Theorem 12.10,
  DOI: 10.1007/978-1-4419-8616-0.
* M. Brešar, *Introduction to Noncommutative Algebra*, Springer, 2014,
  DOI: 10.1007/978-3-319-08693-4.
* Marat Nasrutdinov, Serge Tronin, *RSA cryptosystem for rings with commuting ideals*,
  arXiv:2206.14775 (2022) (source licensed under CC BY 4.0).

## Tags

Jacobson commutativity theorem, reduced ring, central idempotent, Wedderburn little theorem,
division ring
-/

public section

open scoped Polynomial

section ReducedAndIdempotent

private lemma pow_one_add_mul_sub_one_eq {R : Type*} [Monoid R] {x : R} {n : ℕ}
    (hn : 1 < n) (hx : x ^ n = x) (m : ℕ) :
    x ^ (1 + m * (n - 1)) = x := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : 1 + (m + 1) * (n - 1) = (1 + m * (n - 1)) + (n - 1) := by ring
    have hsplit : (n - 1) + 1 = n := by omega
    rw [hstep, pow_add, ih, ← pow_succ', hsplit, hx]

/-- If every element `x` of a monoid with zero `R` satisfies `x ^ n = x` for some integer
`n > 1`, then `R` is reduced. -/
theorem Ring.isReduced_of_forall_exists_pow_eq {R : Type*} [MonoidWithZero R]
    (h : ∀ x : R, ∃ n : ℕ, 1 < n ∧ x ^ n = x) : IsReduced R where
  eq_zero x hx := by
    rcases hx with ⟨k, hk⟩
    rcases h x with ⟨n, hn, hxn⟩
    have hmul : k ≤ k * (n - 1) := Nat.le_mul_of_pos_right k (by omega)
    have hpow := pow_one_add_mul_sub_one_eq hn hxn k
    have hdecomp : 1 + k * (n - 1) = (1 + k * (n - 1) - k) + k := by omega
    rw [← hpow, hdecomp, pow_add, hk, mul_zero]

/-- In any reduced ring `R`, every idempotent element commutes with every element of `R`. -/
theorem IsIdempotentElem.commute_of_isReduced {R : Type*} [Ring R] [IsReduced R]
    {e : R} (he : IsIdempotentElem e) (r : R) : Commute e r := by
  have he2 : e * e = e := he
  have h1 : (e * r * (1 - e)) ^ 2 = 0 := by
    calc
      (e * r * (1 - e)) ^ 2 = e * r * (1 - e) * (e * r * (1 - e)) := sq _
      _ = e * r * ((1 - e) * e) * r * (1 - e) := by simp only [mul_assoc]
      _ = 0 := by rw [sub_mul, one_mul, he2, sub_self, mul_zero, zero_mul, zero_mul]
  have h2 : ((1 - e) * r * e) ^ 2 = 0 := by
    calc
      ((1 - e) * r * e) ^ 2 = (1 - e) * r * e * ((1 - e) * r * e) := sq _
      _ = (1 - e) * r * (e * (1 - e)) * r * e := by simp only [mul_assoc]
      _ = 0 := by rw [mul_sub, mul_one, he2, sub_self, mul_zero, zero_mul, zero_mul]
  have hz1 : e * r * (1 - e) = 0 := IsReduced.eq_zero _ ⟨2, h1⟩
  have hz2 : (1 - e) * r * e = 0 := IsReduced.eq_zero _ ⟨2, h2⟩
  have he_left : e * r = e * r * e := by
    rw [mul_sub, mul_one, sub_eq_zero] at hz1
    exact hz1
  have he_right : r * e = e * r * e := by
    rw [sub_mul, one_mul, sub_mul, sub_eq_zero] at hz2
    exact hz2
  exact he_left.trans he_right.symm

end ReducedAndIdempotent

section DivisionRingCase

private lemma divisionRing_char_ne_zero {D : Type*} [DivisionRing D]
    (h : ∀ x : D, ∃ n : ℕ, 1 < n ∧ x ^ n = x) : ringChar D ≠ 0 := by
  rcases h (2 : D) with ⟨n, hn, h2n⟩
  by_cases h2 : (2 : D) = 0
  · intro hchar
    have : CharP D 0 := by simpa [hchar] using ringChar.charP D
    have : CharZero D := CharP.charP_to_charZero D
    exact (two_ne_zero : (2 : D) ≠ 0) h2
  · have h2pow : (2 : D) ^ (n - 1) = 1 := by
      have hmul : (2 : D) * (2 : D) ^ (n - 1) = (2 : D) * 1 := by
        rw [← pow_succ', show (n - 1) + 1 = n by omega, h2n, mul_one]
      exact mul_left_cancel₀ h2 hmul
    have hpos : 0 < 2 ^ (n - 1) - 1 := by
      have h1 : 1 ≤ n - 1 := by omega
      have h2le : 2 ≤ 2 ^ (n - 1) := by
        calc
          2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) h1
      omega
    have hcast : ((2 ^ (n - 1) - 1 : ℕ) : D) = 0 := by
      have h1le : 1 ≤ 2 ^ (n - 1) := by omega
      rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, h2pow, sub_self]
    have hdvd : ringChar D ∣ 2 ^ (n - 1) - 1 := (ringChar.spec D _).mp hcast
    intro hchar
    rw [hchar, zero_dvd_iff] at hdvd
    omega

private lemma exists_mem_ne_zero_apply_eq_zero_of_list_prod
    {F : Type*} [CommRing F] {M : Type*} [AddCommGroup M] [Module F M]
    (l : List (Module.End F M)) {v : M} (hv : v ≠ 0) (hprod : l.prod v = 0) :
    ∃ f ∈ l, ∃ u : M, u ≠ 0 ∧ f u = 0 := by
  induction l generalizing v with
  | nil =>
    simp only [List.prod_nil, one_apply_eq_self] at hprod
    exact (hv hprod).elim
  | cons f l ih =>
    rw [List.prod_cons, mul_apply_eq_comp] at hprod
    by_cases hlv : l.prod v = 0
    · obtain ⟨g, hg, u, hu, hgu⟩ := ih hv hlv
      exact ⟨g, List.mem_cons_of_mem f hg, u, hu, hgu⟩
    · exact ⟨f, List.mem_cons_self, l.prod v, hlv, hprod⟩

private lemma finite_range_aeval_of_pow_eq {p : ℕ} [Fact p.Prime] {D : Type*} [Ring D]
    [Algebra (ZMod p) D] {a : D} {n : ℕ} (hn : 1 < n) (ha : a ^ n = a) :
    Finite (Polynomial.aeval (R := ZMod p) a).range := by
  classical
  let g : (ZMod p)[X] := Polynomial.X ^ n - Polynomial.X
  have hg_monic : g.Monic := by
    refine Polynomial.monic_X_pow_sub ?_
    rw [Polynomial.degree_X]
    exact_mod_cast hn
  have hg_deg : g.natDegree = n := Polynomial.natDegree_X_pow_sub_X hn
  have hg_ne_one : g ≠ 1 := by
    intro h1
    have hdeg1 := congrArg Polynomial.natDegree h1
    rw [hg_deg, Polynomial.natDegree_one] at hdeg1
    omega
  have hg_eval : Polynomial.aeval (R := ZMod p) a g = 0 := by
    simp [g, ha]
  let φ : (Fin n → ZMod p) → (Polynomial.aeval (R := ZMod p) a).range :=
    fun c ↦
      ⟨∑ j : Fin n, algebraMap (ZMod p) D (c j) * a ^ (j : ℕ), by
        refine ⟨∑ j : Fin n, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ), ?_⟩
        simp [map_sum]⟩
  refine Finite.of_surjective φ ?_
  rintro ⟨y, ⟨P, rfl⟩⟩
  let r : (ZMod p)[X] := P %ₘ g
  have hr_deg : r.natDegree < n := by
    rw [← hg_deg]
    exact Polynomial.natDegree_modByMonic_lt P hg_monic hg_ne_one
  have hPr : Polynomial.aeval (R := ZMod p) a P = Polynomial.aeval (R := ZMod p) a r := by
    have hdiv := Polynomial.modByMonic_add_div P g
    have hev := congrArg (Polynomial.aeval (R := ZMod p) a) hdiv
    simp only [map_add, map_mul, hg_eval, zero_mul, add_zero] at hev
    exact hev.symm
  refine ⟨fun j ↦ r.coeff j, Subtype.ext ?_⟩
  change ∑ j : Fin n, algebraMap (ZMod p) D (r.coeff j) * a ^ (j : ℕ) =
    Polynomial.aeval (R := ZMod p) a P
  rw [hPr, Polynomial.aeval_eq_sum_range' hr_deg, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Algebra.smul_def]

private lemma polynomial_X_pow_card_sub_X_eq_prod {F : Type*} [Field F] [Fintype F] :
    (Polynomial.X ^ Fintype.card F - Polynomial.X : F[X]) =
      ∏ c : F, (Polynomial.X - Polynomial.C c) := by
  have hmonic : (Polynomial.X ^ Fintype.card F - Polynomial.X : F[X]).Monic := by
    refine Polynomial.monic_X_pow_sub ?_
    rw [Polynomial.degree_X]
    exact_mod_cast Fintype.one_lt_card
  have hroots : (Polynomial.X ^ Fintype.card F - Polynomial.X : F[X]).roots = Finset.univ.val :=
    FiniteField.roots_X_pow_card_sub_X F
  have hcard :
      Multiset.card (Polynomial.X ^ Fintype.card F - Polynomial.X : F[X]).roots =
        (Polynomial.X ^ Fintype.card F - Polynomial.X : F[X]).natDegree := by
    rw [hroots, Polynomial.natDegree_X_pow_sub_X Fintype.one_lt_card]
    rfl
  have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic hcard
  rw [hroots] at hprod
  exact hprod.symm

/-- Given a finite commutative subalgebra `F ⊆ D` of a division ring of prime characteristic `p`
containing `a` and an element `b` not commuting with `a`, the inner derivation `y ↦ y * a - a * y`
has a nonzero eigenvector `u ∈ D` with a nonzero eigenvalue `c ∈ F`, i.e. `u * a = (a + c) * u`. -/
private lemma innerDeriv_exists_eigenvector {p : ℕ} [Fact p.Prime] {D : Type*} [DivisionRing D]
    [CharP D p] [Algebra (ZMod p) D] (F : Subalgebra (ZMod p) D) [Finite F]
    (hF_comm : ∀ x y : F, x * y = y * x) {a b : D} (haF : a ∈ F) (hab : a * b ≠ b * a) :
    ∃ (c : F) (u : D), c ≠ 0 ∧ u ≠ 0 ∧ u * a = (a + (c : D)) * u := by
  classical
  -- Step 1: Equip `F` with its finite-field structure of order `q = p ^ k` and `D` with left
  -- `F`-scalar multiplication.
  let : Fintype F := Fintype.ofFinite F
  let : CommRing F := { (inferInstance : Ring F) with mul_comm := hF_comm }
  let : Field F := Fintype.fieldOfDomain F
  have hcharF : CharP F p := by
    refine ⟨fun m ↦ ?_⟩
    have hcoe : ((m : F) : D) = (m : D) := map_natCast F.val.toRingHom m
    rw [← Subtype.coe_inj, ZeroMemClass.coe_zero, hcoe]
    exact CharP.cast_eq_zero_iff D p m
  set q : ℕ := Fintype.card F with hq_def
  obtain ⟨⟨k, _⟩, _, hq_eq⟩ := @FiniteField.card F _ _ p hcharF
  have hq_pow : q = p ^ k := hq_eq
  let : Module F D := Module.compHom D F.val.toRingHom
  have hF_comm_a : ∀ c : F, (c : D) * a = a * (c : D) := fun c ↦ by
    simpa using congrArg Subtype.val (hF_comm c ⟨a, haF⟩)
  -- Step 2: Construct the commuting `F`-linear maps `Ra`, `La` and prove `δ ^ q = δ` for
  -- `δ = Ra - La` via the Frobenius identity in characteristic `p`.
  let Ra : Module.End F D :=
    { toFun := fun y ↦ y * a
      map_add' := fun x y ↦ add_mul x y a
      map_smul' := fun c y ↦ mul_assoc (c : D) y a }
  let La : Module.End F D :=
    { toFun := fun y ↦ a * y
      map_add' := fun x y ↦ mul_add a x y
      map_smul' := fun c y ↦ by
        change a * ((c : D) * y) = (c : D) * (a * y)
        rw [← mul_assoc, ← hF_comm_a c, mul_assoc] }
  let δ : Module.End F D := Ra - La
  have hRL : Commute Ra La := by
    ext y
    exact mul_assoc a y a
  have hRa_pow : ∀ m : ℕ, ∀ y : D, (Ra ^ m) y = y * a ^ m := by
    intro m
    induction m with
    | zero => intro y; simp
    | succ m ih =>
      intro y
      rw [pow_succ', mul_apply_eq_comp, ih]
      change (y * a ^ m) * a = y * a ^ (m + 1)
      rw [mul_assoc, ← pow_succ]
  have hLa_pow : ∀ m : ℕ, ∀ y : D, (La ^ m) y = a ^ m * y := by
    intro m
    induction m with
    | zero => intro y; simp
    | succ m ih =>
      intro y
      rw [pow_succ', mul_apply_eq_comp, ih]
      change a * (a ^ m * y) = a ^ (m + 1) * y
      rw [← mul_assoc, ← pow_succ']
  have : CharP (Module.End F D) p := by
    refine ⟨fun m ↦ ?_⟩
    constructor
    · intro hm
      have h1 : ((m : Module.End F D) (1 : D)) = 0 := by rw [hm]; rfl
      have hcast : (m : D) = 0 := by
        simpa [natCast_apply_eq_smul, nsmul_eq_mul, mul_one] using h1
      exact (CharP.cast_eq_zero_iff D p m).mp hcast
    · intro hdvd
      ext y
      have hcast : (m : D) = 0 := (CharP.cast_eq_zero_iff D p m).mpr hdvd
      change (m • y : D) = 0
      rw [nsmul_eq_mul, hcast, zero_mul]
  have ha_pow_q : a ^ q = a := by
    simpa [hq_def] using congrArg Subtype.val (FiniteField.pow_card (⟨a, haF⟩ : F))
  have hδ_pow : δ ^ q = δ := by
    rw [hq_pow]
    have hfrob : (Ra - La) ^ p ^ k = Ra ^ p ^ k - La ^ p ^ k :=
      sub_pow_char_pow_of_commute p k hRL
    rw [show δ = Ra - La from rfl, hfrob]
    ext y
    change (Ra ^ p ^ k) y - (La ^ p ^ k) y = Ra y - La y
    rw [hRa_pow, hLa_pow, ← hq_pow, ha_pow_q]
    rfl
  -- Step 3: Factor `δ ^ q - δ = (∏ c ≠ 0, (δ - c)) * δ = 0` and apply it to `δ b ≠ 0`.
  let hsmul_comm : SMulCommClass F F D := ⟨fun x y z ↦ by
    have hxy : (x : D) * (y : D) = (y : D) * (x : D) := by
      simpa using congrArg Subtype.val (hF_comm x y)
    change (x : D) * ((y : D) * z) = (y : D) * ((x : D) * z)
    rw [← mul_assoc, ← mul_assoc, hxy]⟩
  let htower : IsScalarTower F F D := ⟨fun x y z ↦ mul_assoc (x : D) (y : D) z⟩
  let : Algebra F (Module.End F D) :=
    @Module.End.instAlgebra F F D _ _ _ _ _ hsmul_comm _ htower
  let lF : List F := (Finset.univ.erase (0 : F)).toList
  have hlF_poly : (Polynomial.X ^ q - Polynomial.X : F[X]) =
      (lF.map fun c : F ↦ Polynomial.X - Polynomial.C c).prod * Polynomial.X := by
    rw [hq_def, polynomial_X_pow_card_sub_X_eq_prod]
    have hmul := Finset.prod_erase_mul (s := (Finset.univ : Finset F))
      (f := fun c : F ↦ Polynomial.X - Polynomial.C c) (a := 0) (Finset.mem_univ 0)
    simp only [map_zero, sub_zero] at hmul
    rw [← hmul]
    congr 1
    exact (Finset.prod_map_toList (Finset.univ.erase (0 : F))
      (fun c : F ↦ Polynomial.X - Polynomial.C c)).symm
  have hprod_eval :
      (lF.map fun c : F ↦ δ - algebraMap F (Module.End F D) c).prod * δ = 0 := by
    have hpoly := congrArg (Polynomial.aeval (R := F) δ) hlF_poly
    simp only [map_sub, map_pow, Polynomial.aeval_X, map_mul, map_list_prod, List.map_map] at hpoly
    rw [hδ_pow, sub_self] at hpoly
    have hmap :
        (List.map (⇑(Polynomial.aeval (R := F) δ) ∘ fun c : F ↦ Polynomial.X - Polynomial.C c)
          lF) = List.map (fun c : F ↦ δ - algebraMap F (Module.End F D) c) lF := by
      refine List.map_congr_left fun c _ ↦ ?_
      simp
    rw [hmap] at hpoly
    exact hpoly.symm
  have hδb_ne : δ b ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have hprod_δb : (lF.map fun c : F ↦ δ - algebraMap F (Module.End F D) c).prod (δ b) = 0 := by
    rw [← mul_apply_eq_comp, hprod_eval]
    rfl
  obtain ⟨T, hT_mem, u, hu_ne, hu_eig⟩ :=
    exists_mem_ne_zero_apply_eq_zero_of_list_prod
      (lF.map fun c : F ↦ δ - algebraMap F (Module.End F D) c) hδb_ne hprod_δb
  obtain ⟨c, hc_mem, rfl⟩ := List.mem_map.mp hT_mem
  have hc_ne : c ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_toList.mp hc_mem)
  refine ⟨c, u, hc_ne, hu_ne, ?_⟩
  have h0 : u * a - a * u - (c : D) * u = 0 := by
    have halg : algebraMap F (Module.End F D) c u = (c : D) * u := rfl
    change δ u - algebraMap F (Module.End F D) c u = 0 at hu_eig
    rw [halg] at hu_eig
    exact hu_eig
  rw [sub_eq_zero] at h0
  rw [add_mul, ← h0]
  abel

/-- If `F = 𝔽_p[a]` is finite and `u ≠ 0` satisfies `u * a = (a + c) * u` for some `c ∈ F` and
`u ^ s = u` with `s > 1`, then `K = ∑ j < s, F * u ^ j` is a finite subring of `D` containing both
`a` and `u`. -/
private lemma exists_finite_subring_of_mul_eq_add_mul {p : ℕ} [Fact p.Prime] {D : Type*}
    [DivisionRing D] [Algebra (ZMod p) D] {a u : D} {s : ℕ}
    (hFin : Finite (Polynomial.aeval (R := ZMod p) a).range)
    {c : (Polynomial.aeval (R := ZMod p) a).range}
    (hu_ne : u ≠ 0) (hua : u * a = (a + (c : D)) * u) (hs : 1 < s) (hus : u ^ s = u) :
    ∃ K : Subring D, Finite K ∧ a ∈ K ∧ u ∈ K := by
  classical
  let F : Subalgebra (ZMod p) D := (Polynomial.aeval (R := ZMod p) a).range
  have : Finite F := hFin
  have haF : a ∈ F := ⟨Polynomial.X, by simp⟩
  -- Step 1: Show `u ^ j * x ∈ F * u ^ j` for every `x ∈ F` and `j : ℕ`.
  have hu_comm_F : ∀ x : F, ∃ y : F, u * (x : D) = (y : D) * u := by
    rintro ⟨_, ⟨P, rfl⟩⟩
    induction P using Polynomial.induction_on with
    | C r =>
      refine ⟨⟨algebraMap (ZMod p) D r, ⟨Polynomial.C r, by simp⟩⟩, ?_⟩
      simpa using (Algebra.commutes r u).symm
    | add P₁ P₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨y₁, hy₁⟩
      rcases ih₂ with ⟨y₂, hy₂⟩
      refine ⟨y₁ + y₂, ?_⟩
      simp only [map_add, mul_add, Subalgebra.coe_add, add_mul]
      rw [hy₁, hy₂]
    | monomial m r ih =>
      rcases ih with ⟨y, hy⟩
      refine ⟨y * (⟨a, haF⟩ + c), ?_⟩
      have heval_step :
          Polynomial.aeval (R := ZMod p) a (Polynomial.C r * Polynomial.X ^ (m + 1)) =
            Polynomial.aeval (R := ZMod p) a (Polynomial.C r * Polynomial.X ^ m) * a := by
        simp [pow_succ, mul_assoc]
      have hy' : u * Polynomial.aeval (R := ZMod p) a (Polynomial.C r * Polynomial.X ^ m) =
          (y : D) * u := hy
      change u * Polynomial.aeval (R := ZMod p) a (Polynomial.C r * Polynomial.X ^ (m + 1)) =
        ((y : D) * (a + (c : D))) * u
      rw [heval_step, ← mul_assoc, hy', mul_assoc, hua, mul_assoc]
  have hu_pow_comm_F : ∀ j : ℕ, ∀ x : F, ∃ y : F, u ^ j * (x : D) = (y : D) * u ^ j := by
    intro j
    induction j with
    | zero => intro x; exact ⟨x, by simp⟩
    | succ j ih =>
      intro x
      rcases hu_comm_F x with ⟨y₁, hy₁⟩
      rcases ih y₁ with ⟨y₂, hy₂⟩
      refine ⟨y₂, ?_⟩
      rw [pow_succ, mul_assoc, hy₁, ← mul_assoc, hy₂, mul_assoc]
  -- Step 2: Reduce powers of `u` modulo `s - 1` and verify subring closure of `∑ j < s, F * u ^ j`.
  have hu_order : u ^ (s - 1) = 1 := by
    have hmul : u * u ^ (s - 1) = u * 1 := by
      rw [← pow_succ', show (s - 1) + 1 = s by omega, hus, mul_one]
    exact mul_left_cancel₀ hu_ne hmul
  have hu_pow_mod : ∀ m : ℕ, u ^ m = u ^ (m % (s - 1)) := by
    intro m
    have hdiv := (Nat.div_add_mod m (s - 1)).symm
    conv_lhs => rw [hdiv, pow_add, pow_mul, hu_order, one_pow, one_mul]
  let carrier : Set D := {z : D | ∃ f : Fin s → F, z = ∑ j : Fin s, (f j : D) * u ^ (j : ℕ)}
  have hzero_mem : (0 : D) ∈ carrier := ⟨0, by simp⟩
  have hone_mem : (1 : D) ∈ carrier := by
    refine ⟨fun j ↦ if (j : ℕ) = 0 then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro j _ hj
      have hj0 : (j : ℕ) ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
      simp [hj0]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  have hadd_mem : ∀ {x y : D}, x ∈ carrier → y ∈ carrier → x + y ∈ carrier := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    refine ⟨f + g, ?_⟩
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [add_mul]
  have hneg_mem : ∀ {x : D}, x ∈ carrier → -x ∈ carrier := by
    rintro _ ⟨f, rfl⟩
    refine ⟨-f, ?_⟩
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  have hmon_mem : ∀ (x : F) (m : ℕ), (x : D) * u ^ m ∈ carrier := by
    intro x m
    have hlt : m % (s - 1) < s := lt_trans (Nat.mod_lt m (by omega)) (by omega)
    let j₀ : Fin s := ⟨m % (s - 1), hlt⟩
    refine ⟨fun j ↦ if j = j₀ then x else 0, ?_⟩
    rw [Finset.sum_eq_single j₀]
    · simp [j₀, hu_pow_mod m]
    · intro j _ hj
      simp [hj]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  have hsum_mem : ∀ (t : Finset (Fin s)) (g : Fin s → D),
      (∀ i ∈ t, g i ∈ carrier) → (∑ i ∈ t, g i) ∈ carrier := by
    intro t g hg
    induction t using Finset.induction_on with
    | empty => simpa using hzero_mem
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi]
      exact hadd_mem (hg i (Finset.mem_insert_self i t))
        (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))
  have hmul_mem : ∀ {x y : D}, x ∈ carrier → y ∈ carrier → x * y ∈ carrier := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    rw [Finset.sum_mul]
    refine hsum_mem Finset.univ _ fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine hsum_mem Finset.univ _ fun j _ ↦ ?_
    rcases hu_pow_comm_F (i : ℕ) (g j) with ⟨y, hy⟩
    have hterm :
        ((f i : D) * u ^ (i : ℕ)) * ((g j : D) * u ^ (j : ℕ)) =
          ((f i * y : F) : D) * u ^ ((i : ℕ) + (j : ℕ)) := by
      calc
        ((f i : D) * u ^ (i : ℕ)) * ((g j : D) * u ^ (j : ℕ))
            = (f i : D) * ((u ^ (i : ℕ) * (g j : D)) * u ^ (j : ℕ)) := by simp only [mul_assoc]
        _ = (f i : D) * (((y : D) * u ^ (i : ℕ)) * u ^ (j : ℕ)) := by rw [hy]
        _ = ((f i : D) * (y : D)) * (u ^ (i : ℕ) * u ^ (j : ℕ)) := by simp only [mul_assoc]
        _ = ((f i * y : F) : D) * u ^ ((i : ℕ) + (j : ℕ)) := by rw [pow_add]; rfl
    rw [hterm]
    exact hmon_mem (f i * y) ((i : ℕ) + (j : ℕ))
  let K : Subring D :=
    { carrier := carrier
      mul_mem' := hmul_mem
      one_mem' := hone_mem
      add_mem' := hadd_mem
      zero_mem' := hzero_mem
      neg_mem' := hneg_mem }
  have hK_fin : Finite K := by
    let ψ : (Fin s → F) → K := fun f ↦
      ⟨∑ j : Fin s, (f j : D) * u ^ (j : ℕ), ⟨f, rfl⟩⟩
    exact Finite.of_surjective ψ fun ⟨_, ⟨f, rfl⟩⟩ ↦ ⟨f, rfl⟩
  have haK : a ∈ K := by
    change a ∈ carrier
    simpa using hmon_mem ⟨a, haF⟩ 0
  have huK : u ∈ K := by
    change u ∈ carrier
    simpa using hmon_mem 1 1
  exact ⟨K, hK_fin, haK, huK⟩

/-- Jacobson's Commutativity Theorem for division rings: if every element `x` of a division ring
`D` satisfies `x ^ n = x` for some integer `n > 1`, then `D` is commutative. -/
theorem DivisionRing.mul_comm_of_forall_exists_pow_eq {D : Type*} [DivisionRing D]
    (h : ∀ x : D, ∃ n : ℕ, 1 < n ∧ x ^ n = x) (a b : D) : a * b = b * a := by
  classical
  by_contra hab
  -- Step 1: Establish prime characteristic `p = ringChar D`.
  set p : ℕ := ringChar D
  have : NeZero p := ⟨divisionRing_char_ne_zero h⟩
  have : CharP D p := ringChar.charP D
  have : Fact p.Prime := CharP.char_is_prime_of_pos D p
  let : Algebra (ZMod p) D := ZMod.algebra D p
  -- Step 2: Form the finite commutative subalgebra `F = 𝔽_p[a] ⊆ D`.
  rcases h a with ⟨na, hna, hana⟩
  let F : Subalgebra (ZMod p) D := (Polynomial.aeval (R := ZMod p) a).range
  have haF : a ∈ F := ⟨Polynomial.X, by simp⟩
  have hF_fin : Finite F := finite_range_aeval_of_pow_eq hna hana
  have hF_comm : ∀ x y : F, x * y = y * x := by
    rintro ⟨_, ⟨P, rfl⟩⟩ ⟨_, ⟨Q, rfl⟩⟩
    apply Subtype.ext
    change Polynomial.aeval (R := ZMod p) a P * Polynomial.aeval (R := ZMod p) a Q =
      Polynomial.aeval (R := ZMod p) a Q * Polynomial.aeval (R := ZMod p) a P
    rw [← map_mul, mul_comm P Q, map_mul]
  -- Step 3: Extract a nonzero inner-derivation eigenvector `u` with `u * a = (a + c) * u` and
  -- build the finite division subring `K = ∑ j < s, F * u ^ j` containing `a` and `u`.
  obtain ⟨c, u, hc_ne, hu_ne, hua⟩ := innerDeriv_exists_eigenvector F hF_comm haF hab
  rcases h u with ⟨s, hs, hus⟩
  obtain ⟨K, hK_fin, haK, huK⟩ :=
    exists_finite_subring_of_mul_eq_add_mul hF_fin hu_ne hua hs hus
  -- Step 4: Apply Wedderburn's Little Theorem to `K` to obtain `u * a = a * u`, a contradiction.
  let : Fintype K := Fintype.ofFinite K
  let : DivisionRing K := Fintype.divisionRingOfIsDomain K
  let : Field K := littleWedderburn K
  have hua_comm : u * a = a * u := by
    simpa using congrArg Subtype.val (mul_comm (⟨u, huK⟩ : K) (⟨a, haK⟩ : K))
  have hcu_zero : (c : D) * u = 0 := by
    have hsub : (a + (c : D)) * u = a * u := hua.symm.trans hua_comm
    rw [add_mul] at hsub
    exact add_left_cancel (hsub.trans (add_zero _).symm)
  have hcD_ne : (c : D) ≠ 0 := fun h0 ↦ hc_ne (Subtype.ext h0)
  exact (mul_ne_zero hcD_ne hu_ne) hcu_zero

end DivisionRingCase

section GeneralRingCase

private lemma twoSidedIdeal_exists_maximal_notMem {R : Type*} [Ring R] {c : R} (hc : c ≠ 0) :
    ∃ M : TwoSidedIdeal R, Maximal (fun I : TwoSidedIdeal R ↦ c ∉ I) M := by
  let ℱ : Set (TwoSidedIdeal R) := {I : TwoSidedIdeal R | c ∉ I}
  have hbot : (⊥ : TwoSidedIdeal R) ∈ ℱ := by
    simpa [ℱ, TwoSidedIdeal.mem_bot] using hc
  have hchain : ∀ s ⊆ ℱ, IsChain (· ≤ ·) s → ∀ I₀ ∈ s, ∃ ub ∈ ℱ, ∀ I ∈ s, I ≤ ub := by
    intro s hsℱ hs I₀ hI₀
    let U : TwoSidedIdeal R := TwoSidedIdeal.mk' (⋃ I ∈ s, (I : Set R))
      (Set.mem_iUnion₂.mpr ⟨I₀, hI₀, I₀.zero_mem⟩)
      (fun {x y} hx hy ↦ by
        rcases Set.mem_iUnion₂.mp hx with ⟨I₁, hI₁, hx₁⟩
        rcases Set.mem_iUnion₂.mp hy with ⟨I₂, hI₂, hy₂⟩
        rcases hs.total hI₁ hI₂ with h12 | h21
        · exact Set.mem_iUnion₂.mpr ⟨I₂, hI₂, I₂.add_mem (h12 hx₁) hy₂⟩
        · exact Set.mem_iUnion₂.mpr ⟨I₁, hI₁, I₁.add_mem hx₁ (h21 hy₂)⟩)
      (fun {x} hx ↦ by
        rcases Set.mem_iUnion₂.mp hx with ⟨I, hI, hxI⟩
        exact Set.mem_iUnion₂.mpr ⟨I, hI, I.neg_mem hxI⟩)
      (fun {r x} hx ↦ by
        rcases Set.mem_iUnion₂.mp hx with ⟨I, hI, hxI⟩
        exact Set.mem_iUnion₂.mpr ⟨I, hI, I.mul_mem_left r x hxI⟩)
      (fun {x r} hx ↦ by
        rcases Set.mem_iUnion₂.mp hx with ⟨I, hI, hxI⟩
        exact Set.mem_iUnion₂.mpr ⟨I, hI, I.mul_mem_right x r hxI⟩)
    refine ⟨U, ?_, fun I hI x hx ↦
      (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x).mpr (Set.mem_iUnion₂.mpr ⟨I, hI, hx⟩)⟩
    intro hcU
    rcases Set.mem_iUnion₂.mp ((TwoSidedIdeal.mem_mk' _ _ _ _ _ _ c).mp hcU) with ⟨I, hI, hcI⟩
    exact hsℱ hI hcI
  obtain ⟨M, _, hMax⟩ := zorn_le_nonempty₀ ℱ hchain ⊥ hbot
  exact ⟨M, hMax⟩

/-- For a central element `z` of a ring `S`, `{x : S | x * z = 0}` is a two-sided ideal of `S`. -/
private def rightAnnihilatorIdeal {S : Type*} [Ring S] (z : S)
    (hz : ∀ r : S, Commute z r) : TwoSidedIdeal S :=
  TwoSidedIdeal.mk' {x : S | x * z = 0}
    (by simp)
    (fun {x y} hx hy ↦ by
      simp only [Set.mem_ofPred_eq] at hx hy ⊢
      rw [add_mul, hx, hy, add_zero])
    (fun {x} hx ↦ by
      simp only [Set.mem_ofPred_eq] at hx ⊢
      rw [neg_mul, hx, neg_zero])
    (fun {r x} hx ↦ by
      simp only [Set.mem_ofPred_eq] at hx ⊢
      rw [mul_assoc, hx, mul_zero])
    (fun {x r} hx ↦ by
      simp only [Set.mem_ofPred_eq] at hx ⊢
      rw [mul_assoc, (hz r).symm.eq, ← mul_assoc, hx, zero_mul])

private lemma mem_rightAnnihilatorIdeal {S : Type*} [Ring S] {z : S}
    (hz : ∀ r : S, Commute z r) {x : S} :
    x ∈ rightAnnihilatorIdeal z hz ↔ x * z = 0 :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x

/-- In a reduced ring `S` admitting a nonzero element `c` contained in every nonzero two-sided
ideal, every idempotent is `0` or `1`. -/
private lemma isIdempotentElem_eq_zero_or_one_of_subdirectlyIrreducible {S : Type*} [Ring S]
    [IsReduced S] {c : S} (hc : c ≠ 0) (hmem : ∀ J : TwoSidedIdeal S, J ≠ ⊥ → c ∈ J)
    {e : S} (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  have hcomm : ∀ r : S, Commute e r := fun r ↦ he.commute_of_isReduced r
  have hcomm1 : ∀ r : S, Commute (1 - e) r := fun r ↦ (Commute.one_left r).sub_left (hcomm r)
  let I₁ : TwoSidedIdeal S := rightAnnihilatorIdeal (1 - e) hcomm1
  let I₂ : TwoSidedIdeal S := rightAnnihilatorIdeal e hcomm
  have hinf : I₁ ⊓ I₂ = ⊥ := by
    ext x
    rw [TwoSidedIdeal.mem_inf, TwoSidedIdeal.mem_bot,
      mem_rightAnnihilatorIdeal, mem_rightAnnihilatorIdeal]
    constructor
    · rintro ⟨h1, h2⟩
      rw [mul_sub, mul_one, h2, sub_zero] at h1
      exact h1
    · rintro rfl
      simp
  have hor : I₁ = ⊥ ∨ I₂ = ⊥ := by
    by_contra hboth
    push Not at hboth
    have hcin : c ∈ I₁ ⊓ I₂ := ⟨hmem I₁ hboth.1, hmem I₂ hboth.2⟩
    rw [hinf, TwoSidedIdeal.mem_bot] at hcin
    exact hc hcin
  rcases hor with hI₁ | hI₂
  · left
    have heI₁ : e ∈ I₁ := by
      rw [mem_rightAnnihilatorIdeal, mul_sub, mul_one, he.eq, sub_self]
    rwa [hI₁, TwoSidedIdeal.mem_bot] at heI₁
  · right
    have h1eI₂ : 1 - e ∈ I₂ := by
      rw [mem_rightAnnihilatorIdeal, sub_mul, one_mul, he.eq, sub_self]
    rw [hI₂, TwoSidedIdeal.mem_bot, sub_eq_zero] at h1eI₂
    exact h1eI₂.symm

/-- Jacobson's Commutativity Theorem: if every element `x` of an associative unital ring `R`
satisfies `x ^ n = x` for some integer `n > 1`, then `R` is commutative. -/
theorem Ring.mul_comm_of_forall_exists_pow_eq {R : Type*} [Ring R]
    (h : ∀ x : R, ∃ n : ℕ, 1 < n ∧ x ^ n = x) (a b : R) : a * b = b * a := by
  classical
  by_contra hab
  -- Step 1: By Zorn's lemma, choose a two-sided ideal `M` maximal among those excluding
  -- `c = a * b - b * a` and pass to the subdirectly irreducible quotient `S = R ⧸ M`.
  set c : R := a * b - b * a
  have hc_ne : c ≠ 0 := sub_ne_zero.mpr hab
  obtain ⟨M, hM_notMem, hM_max⟩ := twoSidedIdeal_exists_maximal_notMem hc_ne
  let S := R ⧸ M
  let π : R →+* S := TwoSidedIdeal.Quotient.mkRingHom M
  have hπ_apply : ∀ x : R, π x = TwoSidedIdeal.Quotient.mk M x :=
    congrFun (TwoSidedIdeal.Quotient.coe_mkRingHom M)
  have hπ_surj : Function.Surjective π := by
    intro y
    obtain ⟨x, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective M y
    exact ⟨x, hπ_apply x⟩
  have hπ_eq_zero : ∀ x : R, π x = 0 ↔ x ∈ M := fun x ↦ by
    rw [hπ_apply, TwoSidedIdeal.Quotient.eq_zero_iff_mem]
  have hS_pow : ∀ x : S, ∃ n : ℕ, 1 < n ∧ x ^ n = x := by
    intro x
    obtain ⟨r, rfl⟩ := hπ_surj x
    rcases h r with ⟨n, hn, hrn⟩
    exact ⟨n, hn, by rw [← map_pow, hrn]⟩
  have hcS_ne : π c ≠ 0 := fun h0 ↦ hM_notMem ((hπ_eq_zero c).mp h0)
  have : Nontrivial S := ⟨⟨π c, 0, hcS_ne⟩⟩
  have hmem_of_ne_bot : ∀ J : TwoSidedIdeal S, J ≠ ⊥ → π c ∈ J := by
    intro J hJ
    have hM_le : M ≤ J.comap π := by
      intro x hx
      rw [TwoSidedIdeal.mem_comap, (hπ_eq_zero x).mpr hx]
      exact J.zero_mem
    have hne : J.comap π ≠ M := by
      intro heq
      apply hJ
      ext y
      obtain ⟨r, rfl⟩ := hπ_surj y
      rw [TwoSidedIdeal.mem_bot, ← TwoSidedIdeal.mem_comap (f := π), heq]
      exact (hπ_eq_zero r).symm
    by_contra hcJ
    have hc_notMem : c ∉ J.comap π := by
      rwa [TwoSidedIdeal.mem_comap]
    exact hne (le_antisymm (hM_max hc_notMem hM_le) hM_le)
  -- Step 2: Every idempotent in `S` is `0` or `1`, so every nonzero element of `S` is a unit.
  have : IsReduced S := Ring.isReduced_of_forall_exists_pow_eq hS_pow
  have hidemp_eq : ∀ e : S, IsIdempotentElem e → e = 0 ∨ e = 1 := fun _ he ↦
    isIdempotentElem_eq_zero_or_one_of_subdirectlyIrreducible hcS_ne hmem_of_ne_bot he
  have hS_unit_or_zero : ∀ x : S, IsUnit x ∨ x = 0 := by
    intro x
    by_cases hx : x = 0
    · exact Or.inr hx
    · left
      rcases hS_pow x with ⟨n, hn, hxn⟩
      have hidemp : IsIdempotentElem (x ^ (n - 1)) := by
        change x ^ (n - 1) * x ^ (n - 1) = x ^ (n - 1)
        have h1 : x ^ (n - 1) * x ^ (n - 1) = x ^ (n + (n - 2)) := by
          rw [← pow_add]
          congr 1
          omega
        rw [h1, pow_add, hxn, ← pow_succ', show (n - 2) + 1 = n - 1 by omega]
      have hne0 : x ^ (n - 1) ≠ 0 := by
        intro h0
        have hx0 : x = 0 := by
          calc
            x = x ^ n := hxn.symm
            _ = x ^ ((n - 1) + 1) := by congr 1; omega
            _ = x * x ^ (n - 1) := pow_succ' x (n - 1)
            _ = 0 := by rw [h0, mul_zero]
        exact hx hx0
      have hpow1 : x ^ (n - 1) = 1 := (hidemp_eq _ hidemp).resolve_left hne0
      have hl : x * x ^ (n - 2) = 1 := by
        rw [← pow_succ', show (n - 2) + 1 = n - 1 by omega, hpow1]
      have hr : x ^ (n - 2) * x = 1 := by
        rw [← pow_succ, show (n - 2) + 1 = n - 1 by omega, hpow1]
      exact ⟨⟨x, x ^ (n - 2), hl, hr⟩, rfl⟩
  -- Step 3: Conclude by applying the division-ring case to `S`.
  let : DivisionRing S := DivisionRing.ofIsUnitOrEqZero hS_unit_or_zero
  have hcommS : π a * π b = π b * π a :=
    DivisionRing.mul_comm_of_forall_exists_pow_eq hS_pow (π a) (π b)
  apply hcS_ne
  change π (a * b - b * a) = 0
  rw [map_sub, map_mul, map_mul, hcommS, sub_self]

/-- Uniform-exponent specialization of Jacobson's Commutativity Theorem: if there is a fixed
integer `n > 1` such that `x ^ n = x` for every `x : R`, then `R` is commutative. -/
theorem Ring.mul_comm_of_pow_eq {R : Type*} [Ring R] {n : ℕ} (hn : 1 < n)
    (h : ∀ x : R, x ^ n = x) (a b : R) : a * b = b * a :=
  Ring.mul_comm_of_forall_exists_pow_eq (fun x ↦ ⟨n, hn, h x⟩) a b

/-- Non-instance constructor upgrading a ring `R` satisfying Jacobson's power-reproduction
hypothesis to a `CommRing R`. -/
@[instance_reducible]
def Ring.commRingOfForallExistsPowEq (R : Type*) [Ring R]
    (h : ∀ x : R, ∃ n : ℕ, 1 < n ∧ x ^ n = x) : CommRing R :=
  { ‹Ring R› with mul_comm := Ring.mul_comm_of_forall_exists_pow_eq h }

end GeneralRingCase

section QuotientCorollaries

/-- If `A` is a two-sided ideal of a ring `R` such that every `x : R` satisfies `x ^ n - x ∈ A`
for some `n > 1`, then the quotient ring `R ⧸ A` is commutative. -/
theorem TwoSidedIdeal.quotient_mul_comm_of_forall_exists_pow_eq {R : Type*} [Ring R]
    (A : TwoSidedIdeal R) (h : ∀ x : R, ∃ n : ℕ, 1 < n ∧ x ^ n - x ∈ A)
    (u v : R ⧸ A) : u * v = v * u := by
  refine Ring.mul_comm_of_forall_exists_pow_eq (fun q ↦ ?_) u v
  obtain ⟨r, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective A q
  rcases h r with ⟨n, hn, hrn⟩
  refine ⟨n, hn, ?_⟩
  have hmk : TwoSidedIdeal.Quotient.mkRingHom A (r ^ n - r) = 0 := by
    rw [TwoSidedIdeal.Quotient.coe_mkRingHom]
    exact (TwoSidedIdeal.Quotient.eq_zero_iff_mem (I := A)).mpr hrn
  rw [map_sub, map_pow, sub_eq_zero] at hmk
  simpa [TwoSidedIdeal.Quotient.coe_mkRingHom] using hmk

/-- Uniform-exponent quotient form of Jacobson's Commutativity Theorem: if `1 < n` and
`x ^ n - x ∈ A` for every `x : R`, then `R ⧸ A` is commutative. -/
theorem TwoSidedIdeal.quotient_mul_comm_of_pow_sub_mem {R : Type*} [Ring R]
    (A : TwoSidedIdeal R) {n : ℕ} (hn : 1 < n) (h : ∀ x : R, x ^ n - x ∈ A)
    (u v : R ⧸ A) : u * v = v * u :=
  A.quotient_mul_comm_of_forall_exists_pow_eq (fun x ↦ ⟨n, hn, h x⟩) u v

end QuotientCorollaries

section Witnesses

/-- Concrete positive witness for Jacobson's Commutativity Theorem: every element of `ZMod 6`
satisfies `x ^ 3 = x`. -/
theorem Ring.zmod_six_pow_three_eq (x : ZMod 6) : x ^ 3 = x := by
  fin_cases x <;> rfl

/-- Concrete sharpness witness: the finite noncommutative ring `Matrix (Fin 2) (Fin 2) (ZMod 2)`
fails Jacobson's power-reproduction hypothesis because the nonzero matrix unit `E_{0,1}` is
nilpotent of index `2`. -/
theorem Ring.not_forall_exists_pow_eq_matrix_fin_two_zmod_two :
    ¬ ∀ X : Matrix (Fin 2) (Fin 2) (ZMod 2), ∃ n : ℕ, 1 < n ∧ X ^ n = X := by
  intro h
  let E : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 0 1 1
  have hE_ne : E ≠ 0 := by
    intro h0
    have h01 := congrFun (congrFun h0 0) 1
    simp [E] at h01
  have hE_sq : E ^ 2 = 0 := by
    rw [sq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E, Matrix.mul_apply]
  have : IsReduced (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
    Ring.isReduced_of_forall_exists_pow_eq h
  exact hE_ne (IsReduced.eq_zero E ⟨2, hE_sq⟩)

end Witnesses
