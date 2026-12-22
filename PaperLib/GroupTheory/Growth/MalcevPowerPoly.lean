module

public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Basic
public import PaperLib.GroupTheory.Growth.WeightedPoly

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# Tail Malcev Systems and Shifted Power Polynomiality

This module defines the inductive `TailMalcev` and `HallPolyLaw` structures and proves the key
shifted univariate power-polynomiality lemma (`exists_pow_poly_shifted`) used to construct Hall
multiplication polynomials by tail induction.

## References

* P. Hall, *The Edmonton Notes on Nilpotent Groups*, Queen Mary College Mathematics Notes, 1957.
-/

public section

open scoped commutatorElement

namespace PaperLib.GroupTheory.Growth

section HallPolynomiality

private lemma orderedProd_zero {G : Type*} [Group G] {m : ℕ} (gen : Fin m → G) :
    ((List.finRange m).map fun i ↦ gen i ^ (0 : Fin m → ℤ) i).prod = 1 := by
  have hmap : ((List.finRange m).map fun i ↦ gen i ^ (0 : Fin m → ℤ) i) =
      List.replicate m (1 : G) := by
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    simp
  rw [hmap, List.prod_replicate, one_pow]

private lemma orderedProd_succ {G : Type*} [Group G] {m : ℕ} (gen : Fin (m + 1) → G)
    (e : Fin (m + 1) → ℤ) :
    ((List.finRange (m + 1)).map fun i ↦ gen i ^ e i).prod =
      gen 0 ^ e 0 * ((List.finRange m).map fun i ↦ Fin.tail gen i ^ Fin.tail e i).prod := by
  rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
  rfl

private lemma orderedProd_single {G : Type*} [Group G] {m : ℕ} (gen : Fin m → G)
    (j : Fin m) (z : ℤ) :
    ((List.finRange m).map fun i ↦ gen i ^ Function.update (0 : Fin m → ℤ) j z i).prod =
      gen j ^ z := by
  induction m with
  | zero => exact j.elim0
  | succ m ih =>
    rw [orderedProd_succ]
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · have htail : Fin.tail (Function.update (0 : Fin (m + 1) → ℤ) 0 z) = 0 := by
        ext i; simp [Fin.tail]
      rw [htail, orderedProd_zero, mul_one, Function.update_self]
    · have h0 : Function.update (0 : Fin (m + 1) → ℤ) j'.succ z 0 = 0 :=
        Function.update_of_ne (Fin.succ_ne_zero j').symm z 0
      have htail : Fin.tail (Function.update (0 : Fin (m + 1) → ℤ) j'.succ z) =
          Function.update (0 : Fin m → ℤ) j' z := by
        ext i
        by_cases hi : i = j'
        · subst hi; simp [Fin.tail]
        · simp [Fin.tail, Fin.succ_inj, hi]
      rw [h0, zpow_zero, one_mul, htail, ih (Fin.tail gen) j']
      rfl

/-- Abstract tail-subgroup Malcev data on `Fin m` used for the inductive proof of Hall's
polynomiality theorem. -/
structure TailMalcev (G : Type*) [Group G] (m : ℕ) where
  /-- Ordered tail Malcev generators `g_0, ..., g_{m-1}`. -/
  gen : Fin m → G
  /-- Nondecreasing filtration weights `1 ≤ wt i` for the tail generators. -/
  wt : Fin m → ℕ
  wt_pos : ∀ i, 1 ≤ wt i
  wt_mono : Monotone wt
  eval_inj : Function.Injective
    fun e : Fin m → ℤ ↦ ((List.finRange m).map fun i ↦ gen i ^ e i).prod
  mul_closed : ∀ x y : Fin m → ℤ, ∃ z : Fin m → ℤ,
    ((List.finRange m).map fun i ↦ gen i ^ z i).prod =
      ((List.finRange m).map fun i ↦ gen i ^ x i).prod *
        ((List.finRange m).map fun i ↦ gen i ^ y i).prod
  inv_closed : ∀ x : Fin m → ℤ, ∃ z : Fin m → ℤ,
    ((List.finRange m).map fun i ↦ gen i ^ z i).prod =
      (((List.finRange m).map fun i ↦ gen i ^ x i).prod)⁻¹
  tail_mul_closed : ∀ (k : ℕ) (x y z : Fin m → ℤ),
    (∀ i : Fin m, i.val < k → x i = 0) →
    (∀ i : Fin m, i.val < k → y i = 0) →
    ((List.finRange m).map fun i ↦ gen i ^ z i).prod =
      ((List.finRange m).map fun i ↦ gen i ^ x i).prod *
        ((List.finRange m).map fun i ↦ gen i ^ y i).prod →
    ∀ i : Fin m, i.val < k → z i = 0
  tail_inv_closed : ∀ (k : ℕ) (x z : Fin m → ℤ),
    (∀ i : Fin m, i.val < k → x i = 0) →
    ((List.finRange m).map fun i ↦ gen i ^ z i).prod =
      (((List.finRange m).map fun i ↦ gen i ^ x i).prod)⁻¹ →
    ∀ i : Fin m, i.val < k → z i = 0
  comm_support : ∀ i j : Fin m, ∃ c : Fin m → ℤ,
    ((List.finRange m).map fun l ↦ gen l ^ c l).prod = ⁅gen i, gen j⁆ ∧
      ∀ l : Fin m, c l ≠ 0 → wt i + wt j ≤ wt l

/-- Helper: restrict a `TailMalcev G (m + 1)` to its tail `Fin m`. -/
@[expose] def TailMalcev.tail {G : Type*} [Group G] {m : ℕ} (T : TailMalcev G (m + 1)) :
    TailMalcev G m where
  gen := Fin.tail T.gen
  wt := Fin.tail T.wt
  wt_pos := fun i ↦ T.wt_pos i.succ
  wt_mono := fun _ _ h ↦ T.wt_mono (Fin.succ_le_succ_iff.mpr h)
  eval_inj := fun x y hEq ↦ by
    have hcons :
        ((List.finRange (m + 1)).map fun i ↦
            T.gen i ^ (Fin.cons 0 x : Fin (m + 1) → ℤ) i).prod =
          ((List.finRange (m + 1)).map fun i ↦
            T.gen i ^ (Fin.cons 0 y : Fin (m + 1) → ℤ) i).prod := by
      rw [orderedProd_succ, orderedProd_succ]
      simpa using hEq
    have hEq' := T.eval_inj hcons
    funext i
    simpa using congrFun hEq' i.succ
  mul_closed := fun x y ↦ by
    obtain ⟨z, hz⟩ := T.mul_closed (Fin.cons 0 x) (Fin.cons 0 y)
    have hz0 : z 0 = 0 := T.tail_mul_closed 1 (Fin.cons 0 x) (Fin.cons 0 y) z
      (fun i hi ↦ by have : i = 0 := Fin.ext (Nat.lt_one_iff.mp hi); subst this; rfl)
      (fun i hi ↦ by have : i = 0 := Fin.ext (Nat.lt_one_iff.mp hi); subst this; rfl)
      hz 0 Nat.zero_lt_one
    refine ⟨Fin.tail z, ?_⟩
    rw [orderedProd_succ, orderedProd_succ, orderedProd_succ, hz0] at hz
    simpa using hz
  inv_closed := fun x ↦ by
    obtain ⟨z, hz⟩ := T.inv_closed (Fin.cons 0 x)
    have hz0 : z 0 = 0 := T.tail_inv_closed 1 (Fin.cons 0 x) z
      (fun i hi ↦ by have : i = 0 := Fin.ext (Nat.lt_one_iff.mp hi); subst this; rfl)
      hz 0 Nat.zero_lt_one
    refine ⟨Fin.tail z, ?_⟩
    rw [orderedProd_succ, orderedProd_succ, hz0] at hz
    simpa using hz
  tail_mul_closed := fun k x y z hx hy hz i hi ↦ by
    have hEq :
        ((List.finRange (m + 1)).map fun u ↦
            T.gen u ^ (Fin.cons 0 z : Fin (m + 1) → ℤ) u).prod =
          ((List.finRange (m + 1)).map fun u ↦
              T.gen u ^ (Fin.cons 0 x : Fin (m + 1) → ℤ) u).prod *
            ((List.finRange (m + 1)).map fun u ↦
              T.gen u ^ (Fin.cons 0 y : Fin (m + 1) → ℤ) u).prod := by
      rw [orderedProd_succ, orderedProd_succ, orderedProd_succ]
      simpa using hz
    have h0 := T.tail_mul_closed (k + 1) (Fin.cons 0 x) (Fin.cons 0 y) (Fin.cons 0 z)
      (fun u hu ↦ by
        cases u using Fin.cases with
        | zero => rfl
        | succ u' => exact hx u' (by simpa using hu))
      (fun u hu ↦ by
        cases u using Fin.cases with
        | zero => rfl
        | succ u' => exact hy u' (by simpa using hu))
      hEq i.succ (Nat.succ_lt_succ hi)
    simpa using h0
  tail_inv_closed := fun k x z hx hz i hi ↦ by
    have hEq :
        ((List.finRange (m + 1)).map fun u ↦
            T.gen u ^ (Fin.cons 0 z : Fin (m + 1) → ℤ) u).prod =
          (((List.finRange (m + 1)).map fun u ↦
            T.gen u ^ (Fin.cons 0 x : Fin (m + 1) → ℤ) u).prod)⁻¹ := by
      rw [orderedProd_succ, orderedProd_succ]
      simpa using hz
    have h0 := T.tail_inv_closed (k + 1) (Fin.cons 0 x) (Fin.cons 0 z)
      (fun u hu ↦ by
        cases u using Fin.cases with
        | zero => rfl
        | succ u' => exact hx u' (by simpa using hu))
      hEq i.succ (Nat.succ_lt_succ hi)
    simpa using h0
  comm_support := fun i j ↦ by
    obtain ⟨c, hc, hsupp⟩ := T.comm_support i.succ j.succ
    have hc0 : c 0 = 0 := by
      by_contra hne
      have h1 := hsupp 0 hne
      have h2 := T.wt_mono (Fin.zero_le i.succ)
      have h3 := T.wt_pos j.succ
      omega
    refine ⟨Fin.tail c, ?_, fun l hl ↦ hsupp l.succ hl⟩
    rw [orderedProd_succ, hc0, zpow_zero, one_mul] at hc
    exact hc

@[simp] lemma TailMalcev.tail_gen {G : Type*} [Group G] {m : ℕ} (T : TailMalcev G (m + 1)) :
    T.tail.gen = Fin.tail T.gen := rfl

@[simp] lemma TailMalcev.tail_wt {G : Type*} [Group G] {m : ℕ} (T : TailMalcev G (m + 1)) :
    T.tail.wt = Fin.tail T.wt := rfl

/-- Polynomial multiplication structure on a `TailMalcev G m`. -/
structure HallPolyLaw {G : Type*} [Group G] {m : ℕ} (T : TailMalcev G m) where
  /-- Rational multiplication polynomials `P l (x, y)` expressing the `l`-th coordinate of a
  product in Malcev coordinates. -/
  P : Fin m → MvPolynomial (Fin m ⊕ Fin m) ℚ
  wdeg : ∀ l, HasWeightedDeg (Sum.elim T.wt T.wt) (T.wt l) (P l)
  lower_tri : ∀ l : Fin m, ∀ mon ∈ (P l - MvPolynomial.X (Sum.inl l) -
      MvPolynomial.X (Sum.inr l)).support,
    (∀ i : Fin m, 0 < mon (Sum.inl i) → i < l) ∧
    (∀ j : Fin m, 0 < mon (Sum.inr j) → j < l) ∧
    (∃ i : Fin m, 0 < mon (Sum.inl i)) ∧
    (∃ j : Fin m, 0 < mon (Sum.inr j))
  eval_mul : ∀ x y z : Fin m → ℤ,
    ((List.finRange m).map fun i ↦ T.gen i ^ z i).prod =
      ((List.finRange m).map fun i ↦ T.gen i ^ x i).prod *
        ((List.finRange m).map fun i ↦ T.gen i ^ y i).prod →
    ∀ l : Fin m, MvPolynomial.eval (Sum.elim (fun i ↦ (x i : ℚ)) (fun j ↦ (y j : ℚ))) (P l) =
      (z l : ℚ)

/-- Helper: evaluate `Q l := P l - X (inl l) - X (inr l)` when one argument is `0`. -/
lemma HallPolyLaw.Q_eval_zero_right {G : Type*} [Group G] {m : ℕ} {T : TailMalcev G m}
    (H : HallPolyLaw T) (l : Fin m) (x : Fin m → ℚ) :
    MvPolynomial.eval (Sum.elim x 0) (H.P l - MvPolynomial.X (Sum.inl l) -
      MvPolynomial.X (Sum.inr l)) = 0 := by
  classical
  set Q := H.P l - MvPolynomial.X (Sum.inl l) - MvPolynomial.X (Sum.inr l)
  rw [MvPolynomial.as_sum Q, map_sum]
  refine Finset.sum_eq_zero fun mon hmon ↦ ?_
  obtain ⟨_, _, _, j, hj⟩ := H.lower_tri l mon hmon
  rw [MvPolynomial.eval_monomial, Finsupp.prod]
  have h0 : ∏ s ∈ mon.support, Sum.elim x 0 s ^ mon s = 0 :=
    Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp hj))
      (by simp [zero_pow (Nat.pos_iff_ne_zero.mp hj)])
  rw [h0, mul_zero]

lemma HallPolyLaw.Q_eval_zero_left {G : Type*} [Group G] {m : ℕ} {T : TailMalcev G m}
    (H : HallPolyLaw T) (l : Fin m) (y : Fin m → ℚ) :
    MvPolynomial.eval (Sum.elim 0 y) (H.P l - MvPolynomial.X (Sum.inl l) -
      MvPolynomial.X (Sum.inr l)) = 0 := by
  classical
  set Q := H.P l - MvPolynomial.X (Sum.inl l) - MvPolynomial.X (Sum.inr l)
  rw [MvPolynomial.as_sum Q, map_sum]
  refine Finset.sum_eq_zero fun mon hmon ↦ ?_
  obtain ⟨_, _, ⟨i, hi⟩, _⟩ := H.lower_tri l mon hmon
  rw [MvPolynomial.eval_monomial, Finsupp.prod]
  have h0 : ∏ s ∈ mon.support, Sum.elim (0 : Fin m → ℚ) y s ^ mon s = 0 :=
    Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp hi))
      (by simp [zero_pow (Nat.pos_iff_ne_zero.mp hi)])
  rw [h0, mul_zero]

private lemma poly_eq_zero_of_nat_eval (p : Polynomial ℚ)
    (h : ∀ n : ℕ, p.eval (n : ℚ) = 0) : p = 0 := by
  have hmv : p.eval₂ MvPolynomial.C (MvPolynomial.X ()) = (0 : MvPolynomial Unit ℚ) := by
    refine mvPoly_eq_of_nat_eval fun v ↦ ?_
    rw [map_zero, Polynomial.eval₂_eq_sum_range, map_sum]
    have hv := h (v ())
    rw [Polynomial.eval_eq_sum_range] at hv
    simpa using hv
  ext d
  by_cases hd : d < p.natDegree + 1
  · have hc := congrArg (fun q : MvPolynomial Unit ℚ ↦ q.coeff (Finsupp.single () d)) hmv
    rw [Polynomial.eval₂_eq_sum_range, MvPolynomial.coeff_sum] at hc
    simp only [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_X_pow] at hc
    rw [Finset.sum_eq_single d] at hc
    · simpa using hc
    · intro b _ hbd; simp [hbd.symm]
    · intro hnot; exact (hnot (Finset.mem_range.mpr hd)).elim
  · rw [Polynomial.coeff_zero]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private lemma eval_aeval_rat {σ τ : Type*} (f : σ → MvPolynomial τ ℚ) (x : τ → ℚ)
    (p : MvPolynomial σ ℚ) :
    MvPolynomial.eval x (MvPolynomial.aeval f p) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval x (f i)) p := by
  rw [MvPolynomial.map_aeval]
  have hcomp :
      (MvPolynomial.eval x).comp (algebraMap ℚ (MvPolynomial τ ℚ)) = RingHom.id ℚ := by
    ext q
    simp [MvPolynomial.algebraMap_eq]
  rw [hcomp]
  rfl

/-- Helper: if `p` vanishes whenever `v_i = 0` for all `i ∈ S`, then every monomial in `p.support`
uses at least one variable in `S`. -/
lemma exists_var_in_support_of_eval_zero {σ : Type*} [Finite σ] (S : Set σ)
    (p : MvPolynomial σ ℚ)
    (h : ∀ v : σ → ℕ, (∀ i ∈ S, v i = 0) → MvPolynomial.eval (fun i ↦ (v i : ℚ)) p = 0) :
    ∀ mon ∈ p.support, ∃ i ∈ S, 0 < mon i := by
  classical
  let f : σ → MvPolynomial σ ℚ := fun i ↦ if i ∈ S then 0 else MvPolynomial.X i
  have hbind0 : MvPolynomial.aeval f p = 0 := by
    refine mvPoly_eq_of_nat_eval fun v ↦ ?_
    rw [map_zero, eval_aeval_rat]
    let v' : σ → ℕ := fun i ↦ if i ∈ S then 0 else v i
    have hv' : (fun i ↦ MvPolynomial.eval (fun j ↦ (v j : ℚ)) (f i)) =
        (fun i ↦ (v' i : ℚ)) := by
      funext i; dsimp only [f, v']; split_ifs <;> simp
    rw [hv']
    exact h v' fun i hi ↦ ite_eq_left_iff.mpr fun hni ↦ (hni hi).elim
  intro mon hmon
  by_contra hnone
  push Not at hnone
  have hmon_zero : ∀ i ∈ S, mon i = 0 := fun i hi ↦ Nat.eq_zero_of_le_zero (hnone i hi)
  have hcoeff : (MvPolynomial.aeval f p).coeff mon = p.coeff mon := by
    rw [MvPolynomial.as_sum p, map_sum, MvPolynomial.coeff_sum]
    have hterm (m' : σ →₀ ℕ) :
        (MvPolynomial.aeval f (MvPolynomial.monomial m' (p.coeff m'))).coeff mon =
          if mon = m' then p.coeff m' else 0 := by
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
      by_cases hS : ∃ i ∈ S, 0 < m' i
      · obtain ⟨i, hiS, hipos⟩ := hS
        have hne : mon ≠ m' := fun heq ↦ by rw [← heq, hmon_zero i hiS] at hipos; omega
        simp only [hne, ↓reduceIte]
        have hprod0 : (∏ j ∈ m'.support, f j ^ m' j) = 0 :=
          Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp hipos))
            (by simp [f, hiS, zero_pow (Nat.pos_iff_ne_zero.mp hipos)])
        rw [hprod0, mul_zero]; simp
      · push Not at hS
        have heq_m : MvPolynomial.C (p.coeff m') * (∏ j ∈ m'.support, f j ^ m' j) =
            MvPolynomial.monomial m' (p.coeff m') := by
          rw [MvPolynomial.monomial_eq]
          congr 1
          rw [Finsupp.prod]
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hj_not : j ∉ S := fun hjS ↦ by
            have := hS j hjS
            exact Finsupp.mem_support_iff.mp hj (Nat.eq_zero_of_le_zero this)
          simp [f, hj_not]
        rw [heq_m, MvPolynomial.coeff_monomial]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq]
    simp [hmon]
  rw [hbind0, AddMonoidAlgebra.coeff_zero] at hcoeff
  exact MvPolynomial.mem_support_iff.mp hmon hcoeff.symm

/-- Helper: if `p : MvPolynomial σ ℚ` does not depend on variables outside `T`, every monomial in
`p.support` is supported on `T`. -/
lemma support_subset_of_eval_indep {σ : Type*} [Finite σ] (T : Set σ)
    [DecidablePred (· ∈ T)] (p : MvPolynomial σ ℚ)
    (h : ∀ v : σ → ℕ, MvPolynomial.eval (fun i ↦ (v i : ℚ)) p =
      MvPolynomial.eval (fun i ↦ if i ∈ T then (v i : ℚ) else 0) p) :
    ∀ mon ∈ p.support, ∀ i : σ, 0 < mon i → i ∈ T := by
  classical
  let f : σ → MvPolynomial σ ℚ := fun i ↦ if i ∈ T then MvPolynomial.X i else 0
  have hbind : MvPolynomial.aeval f p = p := by
    refine mvPoly_eq_of_nat_eval fun v ↦ ?_
    rw [eval_aeval_rat]
    have hv : (fun i ↦ MvPolynomial.eval (fun j ↦ (v j : ℚ)) (f i)) =
        (fun i ↦ if i ∈ T then (v i : ℚ) else 0) := by
      funext i; dsimp only [f]; split_ifs <;> simp
    rw [hv]
    exact (h v).symm
  intro mon hmon i hi
  by_contra hiT
  have hcoeff : (MvPolynomial.aeval f p).coeff mon = 0 := by
    rw [MvPolynomial.as_sum p, map_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun m' _ ↦ ?_
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
    by_cases hbad : ∃ j, j ∉ T ∧ 0 < m' j
    · obtain ⟨j, hjT, hjpos⟩ := hbad
      have hprod0 : (∏ s ∈ m'.support, f s ^ m' s) = 0 :=
        Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp hjpos))
          (by simp [f, hjT, zero_pow (Nat.pos_iff_ne_zero.mp hjpos)])
      rw [hprod0, mul_zero]; simp
    · push Not at hbad
      have hne : m' ≠ mon := fun heq ↦ by
        have := hbad i hiT; rw [heq] at this; omega
      have heq_m : MvPolynomial.C (p.coeff m') * (∏ s ∈ m'.support, f s ^ m' s) =
          MvPolynomial.monomial m' (p.coeff m') := by
        rw [MvPolynomial.monomial_eq]; congr 1
        rw [Finsupp.prod]
        refine Finset.prod_congr rfl fun s hs ↦ ?_
        have hsT : s ∈ T := by
          by_contra hsnot
          exact Finsupp.mem_support_iff.mp hs (Nat.eq_zero_of_le_zero (hbad s hsnot))
        simp [f, hsT]
      rw [heq_m, MvPolynomial.coeff_monomial]
      simp [hne.symm]
  rw [hbind] at hcoeff
  exact MvPolynomial.mem_support_iff.mp hmon hcoeff

/-- Sublemma 2.1: Given `H : HallPolyLaw T`, `j : Fin m`, and
`u = ((List.finRange m).map fun i ↦ T.gen i ^ v i).prod`
where `v i = 0` for `i < j`, `v j = 1`, and `v l ≠ 0 → T.wt j + w₀ ≤ T.wt l` for `l > j`
(with `1 ≤ w₀ ≤ T.wt j`), the coordinates of `u ^ z` (`z : ℤ`) are univariate rational polynomials
`q l` with `q l = 0` for `l < j`, `q j = X`, and for `l > j`, `q l = 0` if `T.wt l < T.wt j + w₀`
and `(q l).natDegree * T.wt j ≤ T.wt l - w₀`. -/
lemma exists_pow_poly_shifted {G : Type*} [Group G] {m : ℕ} {T : TailMalcev G m}
    (H : HallPolyLaw T) {w₀ : ℕ} (hw₀ : 1 ≤ w₀) (j : Fin m) (hwj : w₀ ≤ T.wt j)
    (v : Fin m → ℤ) (hv_lt : ∀ i < j, v i = 0) (hv_j : v j = 1)
    (hv_gt : ∀ l, j < l → v l ≠ 0 → T.wt j + w₀ ≤ T.wt l) :
    ∃ q : Fin m → Polynomial ℚ,
      (∀ i < j, q i = 0) ∧
      q j = Polynomial.X ∧
      (∀ l, j < l → (T.wt l < T.wt j + w₀ → q l = 0) ∧
        (T.wt j + w₀ ≤ T.wt l → (q l).natDegree * T.wt j ≤ T.wt l - w₀)) ∧
      (∀ (z : ℤ) (e : Fin m → ℤ),
        ((List.finRange m).map fun i ↦ T.gen i ^ e i).prod =
          (((List.finRange m).map fun i ↦ T.gen i ^ v i).prod) ^ z →
        ∀ l : Fin m, (q l).eval (z : ℚ) = (e l : ℚ)) := by
  classical
  set u : G := ((List.finRange m).map fun i ↦ T.gen i ^ v i).prod
  have hu_pow_ex (z : ℤ) :
      ∃ e : Fin m → ℤ, ((List.finRange m).map fun i ↦ T.gen i ^ e i).prod = u ^ z := by
    cases z with
    | ofNat n =>
      induction n with
      | zero => exact ⟨0, by simp⟩
      | succ n ih =>
        obtain ⟨e, he⟩ := ih
        obtain ⟨e', he'⟩ := T.mul_closed e v
        refine ⟨e', ?_⟩
        rw [he', he]
        change u ^ (n : ℤ) * u = u ^ ((n + 1 : ℕ) : ℤ)
        rw [Nat.cast_add, Nat.cast_one, zpow_add, zpow_one]
    | negSucc n =>
      have hpos :
          ∀ k : ℕ, ∃ e : Fin m → ℤ,
            ((List.finRange m).map fun i ↦ T.gen i ^ e i).prod = u ^ k := by
        intro k
        induction k with
        | zero => exact ⟨0, by simp⟩
        | succ k ih =>
          obtain ⟨e, he⟩ := ih
          obtain ⟨e', he'⟩ := T.mul_closed e v
          exact ⟨e', by rw [he', he, pow_succ]⟩
      obtain ⟨e, he⟩ := hpos (n + 1)
      obtain ⟨e', he'⟩ := T.inv_closed e
      exact ⟨e', by rw [he', he, zpow_negSucc]⟩
  choose coordPow hcoordPow using hu_pow_ex
  -- Step 1: Construct `q l` inductively on `l.val` agreeing with `coordPow n l` for all `n : ℕ`.
  have hQ_no_pure_j (l : Fin m) (hl : j < l) :
      ∀ mon ∈ (H.P l - MvPolynomial.X (Sum.inl l) - MvPolynomial.X (Sum.inr l)).support,
        (∃ i, i ≠ j ∧ 0 < mon (Sum.inl i)) ∨ (∃ i, i ≠ j ∧ 0 < mon (Sum.inr i)) := by
    set Q := H.P l - MvPolynomial.X (Sum.inl l) - MvPolynomial.X (Sum.inr l)
    let S : Set (Fin m ⊕ Fin m) :=
      {s | (∃ i, i ≠ j ∧ s = Sum.inl i) ∨ (∃ i, i ≠ j ∧ s = Sum.inr i)}
    have hvan : ∀ w : Fin m ⊕ Fin m → ℕ, (∀ s ∈ S, w s = 0) →
        MvPolynomial.eval (fun s ↦ (w s : ℚ)) Q = 0 := by
      intro w hw
      let x : Fin m → ℤ := Function.update 0 j (w (Sum.inl j) : ℤ)
      let y : Fin m → ℤ := Function.update 0 j (w (Sum.inr j) : ℤ)
      have harg : (fun s : Fin m ⊕ Fin m ↦ (w s : ℚ)) =
          Sum.elim (fun i ↦ (x i : ℚ)) (fun i ↦ (y i : ℚ)) := by
        funext s
        cases s with
        | inl i =>
          by_cases hij : i = j
          · subst hij; simp [x]
          · have h0 := hw (Sum.inl i) (Or.inl ⟨i, hij, rfl⟩)
            simp [x, hij, h0]
        | inr i =>
          by_cases hij : i = j
          · subst hij; simp [y]
          · have h0 := hw (Sum.inr i) (Or.inr ⟨i, hij, rfl⟩)
            simp [y, hij, h0]
      have hmul :
          ((List.finRange m).map fun i ↦
              T.gen i ^ Function.update (0 : Fin m → ℤ) j
                ((w (Sum.inl j) : ℤ) + (w (Sum.inr j) : ℤ)) i).prod =
            ((List.finRange m).map fun i ↦ T.gen i ^ x i).prod *
              ((List.finRange m).map fun i ↦ T.gen i ^ y i).prod := by
        rw [orderedProd_single, orderedProd_single, orderedProd_single, zpow_add]
      have hPl := H.eval_mul x y _ hmul l
      have hlj : l ≠ j := hl.ne'
      simp only [Q, map_sub, MvPolynomial.eval_X, harg, Sum.elim_inl, Sum.elim_inr]
      rw [hPl]
      simp [x, y, hlj]
    intro mon hmon
    obtain ⟨s, hsS, hspos⟩ := exists_var_in_support_of_eval_zero S Q hvan mon hmon
    rcases hsS with ⟨i, hij, rfl⟩ | ⟨i, hij, rfl⟩
    · exact Or.inl ⟨i, hij, hspos⟩
    · exact Or.inr ⟨i, hij, hspos⟩
  -- Build `q` by strong induction on `k ≤ m` (the first `k` coordinates).
  have hbuild : ∀ k ≤ m, ∃ q : Fin m → Polynomial ℚ,
      (∀ l : Fin m, l.val < k → l < j → q l = 0) ∧
      (∀ l : Fin m, l.val < k → l = j → q l = Polynomial.X) ∧
      (∀ l : Fin m, l.val < k → j < l →
        (T.wt l < T.wt j + w₀ → q l = 0) ∧
        (T.wt j + w₀ ≤ T.wt l → (q l).natDegree * T.wt j ≤ T.wt l - w₀)) ∧
      (∀ l : Fin m, l.val < k → ∀ n : ℕ, (q l).eval (n : ℚ) = (coordPow n l : ℚ)) := by
    intro k
    induction k with
    | zero =>
      intro _; exact ⟨fun _ ↦ 0, fun _ h ↦ by omega, fun _ h ↦ by omega,
        fun _ h ↦ by omega, fun _ h ↦ by omega⟩
    | succ k ih =>
      intro hkm
      obtain ⟨q', hlt', heq', hgt', hnat'⟩ := ih (Nat.le_of_succ_le hkm)
      let l₀ : Fin m := ⟨k, hkm⟩
      -- `coordPow (n + 1) l₀ = coordPow n l₀ + v l₀ + Q_{l₀}(coordPow n, v)`.
      have hrec (n : ℕ) : (coordPow (n + 1) l₀ : ℚ) - (coordPow n l₀ : ℚ) =
          (v l₀ : ℚ) + MvPolynomial.eval
            (Sum.elim (fun i ↦ (coordPow n i : ℚ)) (fun i ↦ (v i : ℚ)))
            (H.P l₀ - MvPolynomial.X (Sum.inl l₀) - MvPolynomial.X (Sum.inr l₀)) := by
        have hmul :
            ((List.finRange m).map fun i ↦ T.gen i ^ coordPow (n + 1) i).prod =
              ((List.finRange m).map fun i ↦ T.gen i ^ coordPow n i).prod *
                ((List.finRange m).map fun i ↦ T.gen i ^ v i).prod := by
          rw [hcoordPow, hcoordPow, zpow_add, zpow_one]
        have hP := H.eval_mul (coordPow n) v (coordPow (n + 1)) hmul l₀
        simp only [map_sub, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr]
        rw [hP]
        ring
      -- Substitute `q'` and `v` into `Q_{l₀}` as a univariate polynomial `diffPoly : Polynomial ℚ`.
      set Q := H.P l₀ - MvPolynomial.X (Sum.inl l₀) - MvPolynomial.X (Sum.inr l₀)
      let subQ : Polynomial ℚ :=
        Polynomial.C (v l₀ : ℚ) +
          MvPolynomial.eval₂Hom Polynomial.C
            (Sum.elim q' (fun i ↦ Polynomial.C (v i : ℚ))) Q
      have hsubQ_eval (n : ℕ) :
          subQ.eval (n : ℚ) = (coordPow (n + 1) l₀ : ℚ) - (coordPow n l₀ : ℚ) := by
        rw [hrec n]
        dsimp only [subQ]
        rw [Polynomial.eval_add, Polynomial.eval_C]
        congr 1
        rw [MvPolynomial.as_sum Q, map_sum, ← Polynomial.coe_evalRingHom, map_sum, map_sum]
        refine Finset.sum_congr rfl fun mon hmon ↦ ?_
        obtain ⟨hleft, hright, _, _⟩ := H.lower_tri l₀ mon hmon
        rw [Polynomial.coe_evalRingHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial,
          MvPolynomial.eval_monomial, Polynomial.eval_mul, Polynomial.eval_C]
        congr 1
        rw [Finsupp.prod, Finsupp.prod, ← Polynomial.coe_evalRingHom,
          map_prod (Polynomial.evalRingHom (n : ℚ))]
        refine Finset.prod_congr rfl fun s hs ↦ ?_
        have hspos : 0 < mon s := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hs)
        cases s with
        | inl i =>
          have hil : i < l₀ := hleft i hspos
          simp only [Sum.elim_inl, Polynomial.coe_evalRingHom, Polynomial.eval_pow]
          rw [hnat' i hil n]
        | inr i =>
          simp only [Sum.elim_inr, Polynomial.coe_evalRingHom, Polynomial.eval_pow,
            Polynomial.eval_C]
      -- Antiderivative `r₀` of `subQ` with `r₀(0) = 0`.
      let r₀ : Polynomial ℚ :=
        ∑ d ∈ Finset.range (subQ.natDegree + 1), Polynomial.C (subQ.coeff d) * antiPowPoly d
      have hr₀_eval0 : r₀.eval 0 = 0 := by
        dsimp only [r₀]; rw [← Polynomial.coe_evalRingHom, map_sum]
        exact Finset.sum_eq_zero fun d _ ↦ by simp [antiPowPoly_eval_zero]
      have hr₀_diff (t : ℚ) : r₀.eval (t + 1) - r₀.eval t = subQ.eval t := by
        dsimp only [r₀]
        have h1 : (∑ d ∈ Finset.range (subQ.natDegree + 1),
            Polynomial.C (subQ.coeff d) * antiPowPoly d).eval (t + 1) =
            ∑ d ∈ Finset.range (subQ.natDegree + 1),
              (Polynomial.C (subQ.coeff d) * antiPowPoly d).eval (t + 1) :=
          map_sum (Polynomial.evalRingHom (t + 1)) _ _
        have h2 : (∑ d ∈ Finset.range (subQ.natDegree + 1),
            Polynomial.C (subQ.coeff d) * antiPowPoly d).eval t =
            ∑ d ∈ Finset.range (subQ.natDegree + 1),
              (Polynomial.C (subQ.coeff d) * antiPowPoly d).eval t :=
          map_sum (Polynomial.evalRingHom t) _ _
        rw [h1, h2, ← Finset.sum_sub_distrib]
        conv_rhs => rw [Polynomial.eval_eq_sum_range]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        simp only [Polynomial.eval_mul, Polynomial.eval_C, ← mul_sub, antiPowPoly_eval_succ_sub]
      have hr₀_nat (n : ℕ) : r₀.eval (n : ℚ) = (coordPow n l₀ : ℚ) := by
        induction n with
        | zero =>
          have h0 : coordPow 0 = 0 :=
            T.eval_inj (by dsimp only; rw [hcoordPow, orderedProd_zero]; simp)
          simp [hr₀_eval0, h0]
        | succ n ihn =>
          have hd := hr₀_diff (n : ℚ)
          rw [ihn, hsubQ_eval n] at hd
          push_cast; linarith
      have hr₀_deg (D : ℕ) (hsubD : subQ.natDegree ≤ D) (_hsub0 : subQ ≠ 0) :
          r₀.natDegree ≤ D + 1 := by
        dsimp only [r₀]
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd ↦ ?_
        have hd_le : d ≤ D := by have := Finset.mem_range.mp hd; omega
        exact (Polynomial.natDegree_C_mul_le _ _).trans
          ((antiPowPoly_natDegree_le d).trans (Nat.succ_le_succ hd_le))
      have hr₀_zero (hsub0 : subQ = 0) : r₀ = 0 := by
        refine poly_eq_zero_of_nat_eval r₀ fun n ↦ ?_
        induction n with
        | zero => exact hr₀_eval0
        | succ n ihn =>
          have hd := hr₀_diff (n : ℚ)
          rw [hsub0, Polynomial.eval_zero, ihn, sub_zero] at hd
          push_cast; exact hd
      -- Verify the exact degree/vanishing properties of `r₀` depending on `l₀` vs `j`.
      have hterm_deg (mon : Fin m ⊕ Fin m →₀ ℕ) (hmon : mon ∈ Q.support) :
          let tpoly : Polynomial ℚ :=
            Polynomial.C (Q.coeff mon) *
              (mon.prod fun s e ↦ Sum.elim q' (fun i ↦ Polynomial.C (v i : ℚ)) s ^ e)
          (l₀ < j → tpoly = 0) ∧
          (l₀ = j → tpoly = 0) ∧
          (j < l₀ → (T.wt l₀ < T.wt j + w₀ → tpoly = 0) ∧
            (T.wt j + w₀ ≤ T.wt l₀ →
              tpoly = 0 ∨ tpoly.natDegree * T.wt j + T.wt j ≤ T.wt l₀ - w₀)) := by
        intro tpoly
        obtain ⟨hleft, hright, _, _⟩ := H.lower_tri l₀ mon hmon
        have hwt_mon : monoWeight (Sum.elim T.wt T.wt) mon ≤ T.wt l₀ := by
          have hP_deg := H.wdeg l₀
          have hQ_deg : HasWeightedDeg (Sum.elim T.wt T.wt) (T.wt l₀) Q :=
            hasWeightedDeg_sub (hasWeightedDeg_sub hP_deg (hasWeightedDeg_X _ _))
              (hasWeightedDeg_X _ _)
          exact hQ_deg mon hmon
        -- If any variable `< j` appears in `mon`, `tpoly = 0`!
        have hzero_if_lt : (∃ i < j, 0 < mon (Sum.inl i) ∨ 0 < mon (Sum.inr i)) → tpoly = 0 := by
          rintro ⟨i, hij, hpos | hpos⟩
          · have hil : i < l₀ := hleft i hpos
            have hqi : q' i = 0 := hlt' i hil hij
            have hprod0 :
                (mon.prod fun s e ↦ Sum.elim q' (fun i ↦ Polynomial.C (v i : ℚ)) s ^ e) = 0 := by
              rw [Finsupp.prod]
              exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp hpos))
                (by simp [hqi, zero_pow (Nat.pos_iff_ne_zero.mp hpos)])
            dsimp only [tpoly]; rw [hprod0, mul_zero]
          · have hvi : v i = 0 := hv_lt i hij
            have hprod0 :
                (mon.prod fun s e ↦ Sum.elim q' (fun i ↦ Polynomial.C (v i : ℚ)) s ^ e) = 0 := by
              rw [Finsupp.prod]
              exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp hpos))
                (by simp [hvi, zero_pow (Nat.pos_iff_ne_zero.mp hpos)])
            dsimp only [tpoly]; rw [hprod0, mul_zero]
        refine ⟨fun hl0_lt ↦ ?_, fun hl0_eq ↦ ?_, fun hl0_gt ↦ ?_⟩
        · obtain ⟨_, _, ⟨i, hi⟩, _⟩ := H.lower_tri l₀ mon hmon
          exact hzero_if_lt ⟨i, (hleft i hi).trans hl0_lt, Or.inl hi⟩
        · obtain ⟨_, _, ⟨i, hi⟩, _⟩ := H.lower_tri l₀ mon hmon
          exact hzero_if_lt ⟨i, hl0_eq ▸ hleft i hi, Or.inl hi⟩
        · by_cases hlt_var : ∃ i < j, 0 < mon (Sum.inl i) ∨ 0 < mon (Sum.inr i)
          · have h0 := hzero_if_lt hlt_var
            exact ⟨fun _ ↦ h0, fun _ ↦ Or.inl h0⟩
          · push Not at hlt_var
            -- Also check if any `inr i` with `v i = 0` or `inl i` with `q' i = 0` appears.
            by_cases hzero_fac :
                (∃ i, 0 < mon (Sum.inr i) ∧ v i = 0) ∨ (∃ i, 0 < mon (Sum.inl i) ∧ q' i = 0)
            · have h0 : tpoly = 0 := by
                rcases hzero_fac with ⟨i, hipos, hvi⟩ | ⟨i, hipos, hqi⟩
                · have hprod0 : (mon.prod fun s e ↦
                      Sum.elim q' (fun i ↦ Polynomial.C (v i : ℚ)) s ^ e) = 0 := by
                    rw [Finsupp.prod]
                    exact Finset.prod_eq_zero
                      (Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp hipos))
                      (by simp [hvi, zero_pow (Nat.pos_iff_ne_zero.mp hipos)])
                  dsimp only [tpoly]; rw [hprod0, mul_zero]
                · have hprod0 : (mon.prod fun s e ↦
                      Sum.elim q' (fun i ↦ Polynomial.C (v i : ℚ)) s ^ e) = 0 := by
                    rw [Finsupp.prod]
                    exact Finset.prod_eq_zero
                      (Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp hipos))
                      (by simp [hqi, zero_pow (Nat.pos_iff_ne_zero.mp hipos)])
                  dsimp only [tpoly]; rw [hprod0, mul_zero]
              exact ⟨fun _ ↦ h0, fun _ ↦ Or.inl h0⟩
            · push Not at hzero_fac
              -- Every `s ∈ mon.support` has index `≥ j`, and at least one index is `> j`.
              obtain ⟨i₁, hi₁_ne, hi₁_pos⟩ | ⟨i₁, hi₁_ne, hi₁_pos⟩ :=
                hQ_no_pure_j l₀ hl0_gt mon hmon
              · have hi₁_gt : j < i₁ := lt_of_le_of_ne
                  (by by_contra h; exact Nat.not_lt.mpr (hlt_var i₁ (not_le.mp h)).1 hi₁_pos)
                  hi₁_ne.symm
                have hi₁_lt : i₁ < l₀ := hleft i₁ hi₁_pos
                have hqi₁_ne : q' i₁ ≠ 0 := hzero_fac.2 i₁ hi₁_pos
                have hwi₁ : T.wt j + w₀ ≤ T.wt i₁ := by
                  by_contra hlt_w
                  exact hqi₁_ne ((hgt' i₁ hi₁_lt hi₁_gt).1 (not_le.mp hlt_w))
                -- Since `mon` also has `inr i₂` with `i₂ ≥ j`, `monoWeight mon ≥ wt i₁ + wt j`.
                obtain ⟨_, _, _, ⟨i₂, hi₂_pos⟩⟩ := H.lower_tri l₀ mon hmon
                have hi₂_ge : j ≤ i₂ := by
                  by_contra h; exact Nat.not_lt.mpr (hlt_var i₂ (not_le.mp h)).2 hi₂_pos
                have hwi₂ : T.wt j ≤ T.wt i₂ := T.wt_mono hi₂_ge
                -- Each `inl i` contributes `(q' i).natDegree * T.wt j ≤ T.wt i`,
                -- `inl i₁` saves `w₀`, and `inr i₂` contributes `0` while using weight `≥ T.wt j`!
                have hdeg_s : ∀ s ∈ mon.support,
                    ((Sum.elim q' (fun i ↦ Polynomial.C (v i : ℚ)) s ^ mon s).natDegree) * T.wt j ≤
                      if s = Sum.inl i₁ then mon s * T.wt i₁ - w₀
                      else if s = Sum.inr i₂ then 0
                      else mon s * Sum.elim T.wt T.wt s := by
                  intro s hs
                  have hspos : 0 < mon s := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hs)
                  cases s with
                  | inr i =>
                    have h0 : (Polynomial.C (v i : ℚ) ^ mon (Sum.inr i)).natDegree = 0 := by
                      rw [← Polynomial.C_pow]; exact Polynomial.natDegree_C _
                    simp only [Sum.elim_inr, h0, zero_mul]
                    split_ifs <;> exact Nat.zero_le _
                  | inl i =>
                    have hi_lt : i < l₀ := hleft i hspos
                    have hi_ge : j ≤ i := by
                      by_contra h; exact Nat.not_lt.mpr (hlt_var i (not_le.mp h)).1 hspos
                    have hpow_le : (q' i ^ mon (Sum.inl i)).natDegree * T.wt j ≤
                        mon (Sum.inl i) * ((q' i).natDegree * T.wt j) := by
                      have h1 := Polynomial.natDegree_pow_le (p := q' i) (n := mon (Sum.inl i))
                      calc (q' i ^ mon (Sum.inl i)).natDegree * T.wt j
                          ≤ (mon (Sum.inl i) * (q' i).natDegree) * T.wt j :=
                            Nat.mul_le_mul_right _ h1
                        _ = mon (Sum.inl i) * ((q' i).natDegree * T.wt j) := by ring
                    by_cases his : i = i₁
                    · subst his
                      simp only [Sum.elim_inl, ↓reduceIte]
                      have hq_deg := (hgt' i hi_lt hi₁_gt).2 hwi₁
                      have h1 : mon (Sum.inl i) * ((q' i).natDegree * T.wt j) ≤
                          mon (Sum.inl i) * (T.wt i - w₀) := Nat.mul_le_mul_left _ hq_deg
                      have h2 :
                          mon (Sum.inl i) * (T.wt i - w₀) ≤ mon (Sum.inl i) * T.wt i - w₀ := by
                        rw [Nat.mul_sub_left_distrib]
                        have : w₀ ≤ mon (Sum.inl i) * w₀ := Nat.le_mul_of_pos_left w₀ hspos
                        omega
                      exact hpow_le.trans (h1.trans h2)
                    · simp only [Sum.elim_inl, Sum.inl.injEq, his, ↓reduceIte, reduceCtorEq]
                      by_cases hij : i = j
                      · subst hij
                        rw [heq' i hi_lt rfl, Polynomial.natDegree_X, one_mul] at hpow_le
                        rw [heq' i hi_lt rfl]; exact hpow_le
                      · have hi_gt : j < i := lt_of_le_of_ne hi_ge (Ne.symm hij)
                        have hqi_ne : q' i ≠ 0 := hzero_fac.2 i hspos
                        have hwi : T.wt j + w₀ ≤ T.wt i := by
                          by_contra hlt_w
                          exact hqi_ne ((hgt' i hi_lt hi_gt).1 (not_le.mp hlt_w))
                        have hq_deg : (q' i).natDegree * T.wt j ≤ T.wt i :=
                          ((hgt' i hi_lt hi_gt).2 hwi).trans (Nat.sub_le _ _)
                        exact hpow_le.trans (Nat.mul_le_mul_left _ hq_deg)
                have hs1 : Sum.inl i₁ ∈ mon.support :=
                  Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp hi₁_pos)
                have hs2 : Sum.inr i₂ ∈ mon.support :=
                  Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp hi₂_pos)
                have hne12 : Sum.inl i₁ ≠ Sum.inr i₂ := Sum.inl_ne_inr
                have hsum_bound :
                    (∑ s ∈ mon.support,
                      (if s = Sum.inl i₁ then mon s * T.wt i₁ - w₀
                       else if s = Sum.inr i₂ then 0
                       else mon s * Sum.elim T.wt T.wt s)) + w₀ + T.wt j ≤
                          monoWeight (Sum.elim T.wt T.wt) mon := by
                  have htotal : monoWeight (Sum.elim T.wt T.wt) mon =
                      mon (Sum.inl i₁) * T.wt i₁ + mon (Sum.inr i₂) * T.wt i₂ +
                        ∑ s ∈ (mon.support.erase (Sum.inl i₁)).erase (Sum.inr i₂),
                          mon s * Sum.elim T.wt T.wt s := by
                    simp only [monoWeight_def, Finsupp.sum]
                    rw [← Finset.add_sum_erase _ _ hs1,
                      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne12.symm, hs2⟩)]
                    simp only [Sum.elim_inl, Sum.elim_inr]
                    ring
                  have hlhs : (∑ s ∈ mon.support,
                      (if s = Sum.inl i₁ then mon s * T.wt i₁ - w₀
                       else if s = Sum.inr i₂ then 0
                       else mon s * Sum.elim T.wt T.wt s)) =
                      (mon (Sum.inl i₁) * T.wt i₁ - w₀) + 0 +
                        ∑ s ∈ (mon.support.erase (Sum.inl i₁)).erase (Sum.inr i₂),
                          mon s * Sum.elim T.wt T.wt s := by
                    rw [← Finset.add_sum_erase _ _ hs1,
                      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne12.symm, hs2⟩)]
                    simp only [↓reduceIte, hne12.symm]
                    have hcongr : ∑ s ∈ (mon.support.erase (Sum.inl i₁)).erase (Sum.inr i₂),
                        (if s = Sum.inl i₁ then mon s * T.wt i₁ - w₀
                         else if s = Sum.inr i₂ then 0
                         else mon s * Sum.elim T.wt T.wt s) =
                        ∑ s ∈ (mon.support.erase (Sum.inl i₁)).erase (Sum.inr i₂),
                          mon s * Sum.elim T.wt T.wt s :=
                      Finset.sum_congr rfl fun s hs ↦ by
                        have h2 := (Finset.mem_erase.mp hs).1
                        have h1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
                        simp [h1, h2]
                    rw [hcongr]
                    ring
                  have hge1 : w₀ ≤ mon (Sum.inl i₁) * T.wt i₁ :=
                    (by omega : w₀ ≤ T.wt i₁).trans (Nat.le_mul_of_pos_left _ hi₁_pos)
                  have hge2 : T.wt j ≤ mon (Sum.inr i₂) * T.wt i₂ :=
                    hwi₂.trans (Nat.le_mul_of_pos_left _ hi₂_pos)
                  omega
                have hwl0_ge : T.wt j + w₀ ≤ T.wt l₀ := by omega
                refine ⟨fun hlt_w ↦ (Nat.not_lt.mpr hwl0_ge hlt_w).elim, fun _ ↦ Or.inr ?_⟩
                have htdeg : tpoly.natDegree * T.wt j ≤
                    ∑ s ∈ mon.support,
                      (Sum.elim q' (fun i ↦ Polynomial.C (v i : ℚ)) s ^ mon s).natDegree *
                        T.wt j := by
                  rw [← Finset.sum_mul]
                  refine Nat.mul_le_mul_right _ ?_
                  exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_prod_le _ _)
                have hsum_le := Finset.sum_le_sum hdeg_s
                omega
              · -- Case 2: `inr i₁` with `i₁ > j` and `v i₁ ≠ 0`, so `wt i₁ ≥ wt j + w₀`!
                have hi₁_gt : j < i₁ := lt_of_le_of_ne
                  (by by_contra h; exact Nat.not_lt.mpr (hlt_var i₁ (not_le.mp h)).2 hi₁_pos)
                  hi₁_ne.symm
                have hvi₁_ne : v i₁ ≠ 0 := hzero_fac.1 i₁ hi₁_pos
                have hwi₁ : T.wt j + w₀ ≤ T.wt i₁ := hv_gt i₁ hi₁_gt hvi₁_ne
                have hs1 : Sum.inr i₁ ∈ mon.support :=
                  Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp hi₁_pos)
                have hdeg_s : ∀ s ∈ mon.support,
                    ((Sum.elim q' (fun i ↦ Polynomial.C (v i : ℚ)) s ^ mon s).natDegree) * T.wt j ≤
                      if s = Sum.inr i₁ then 0 else mon s * Sum.elim T.wt T.wt s := by
                  intro s hs
                  have hspos : 0 < mon s := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hs)
                  cases s with
                  | inr i =>
                    have h0 : (Polynomial.C (v i : ℚ) ^ mon (Sum.inr i)).natDegree = 0 := by
                      rw [← Polynomial.C_pow]; exact Polynomial.natDegree_C _
                    simp only [Sum.elim_inr, h0, zero_mul]
                    split_ifs <;> exact Nat.zero_le _
                  | inl i =>
                    simp only [Sum.elim_inl, reduceCtorEq, ↓reduceIte]
                    have hi_lt : i < l₀ := hleft i hspos
                    have hi_ge : j ≤ i := by
                      by_contra h; exact Nat.not_lt.mpr (hlt_var i (not_le.mp h)).1 hspos
                    have hpow_le : (q' i ^ mon (Sum.inl i)).natDegree * T.wt j ≤
                        mon (Sum.inl i) * ((q' i).natDegree * T.wt j) := by
                      have h1 := Polynomial.natDegree_pow_le (p := q' i) (n := mon (Sum.inl i))
                      calc (q' i ^ mon (Sum.inl i)).natDegree * T.wt j
                          ≤ (mon (Sum.inl i) * (q' i).natDegree) * T.wt j :=
                            Nat.mul_le_mul_right _ h1
                        _ = mon (Sum.inl i) * ((q' i).natDegree * T.wt j) := by ring
                    by_cases hij : i = j
                    · subst hij
                      rw [heq' i hi_lt rfl, Polynomial.natDegree_X, one_mul] at hpow_le
                      rw [heq' i hi_lt rfl]; exact hpow_le
                    · have hi_gt : j < i := lt_of_le_of_ne hi_ge (Ne.symm hij)
                      have hqi_ne : q' i ≠ 0 := hzero_fac.2 i hspos
                      have hwi : T.wt j + w₀ ≤ T.wt i := by
                        by_contra hlt_w
                        exact hqi_ne ((hgt' i hi_lt hi_gt).1 (not_le.mp hlt_w))
                      have hq_deg : (q' i).natDegree * T.wt j ≤ T.wt i :=
                        ((hgt' i hi_lt hi_gt).2 hwi).trans (Nat.sub_le _ _)
                      exact hpow_le.trans (Nat.mul_le_mul_left _ hq_deg)
                have hsum_bound :
                    (∑ s ∈ mon.support,
                      (if s = Sum.inr i₁ then 0 else mon s * Sum.elim T.wt T.wt s)) +
                        (T.wt j + w₀) ≤ monoWeight (Sum.elim T.wt T.wt) mon := by
                  have htotal : monoWeight (Sum.elim T.wt T.wt) mon =
                      mon (Sum.inr i₁) * T.wt i₁ +
                        ∑ s ∈ mon.support.erase (Sum.inr i₁), mon s * Sum.elim T.wt T.wt s := by
                    simp only [monoWeight_def, Finsupp.sum]
                    rw [← Finset.add_sum_erase _ _ hs1]
                    simp
                  have hlhs : (∑ s ∈ mon.support,
                      (if s = Sum.inr i₁ then 0 else mon s * Sum.elim T.wt T.wt s)) =
                      ∑ s ∈ mon.support.erase (Sum.inr i₁), mon s * Sum.elim T.wt T.wt s := by
                    rw [← Finset.add_sum_erase _ _ hs1]
                    simp only [↓reduceIte, zero_add]
                    exact Finset.sum_congr rfl fun s hs ↦ by
                      simp [(Finset.mem_erase.mp hs).1]
                  have hge1 : T.wt j + w₀ ≤ mon (Sum.inr i₁) * T.wt i₁ :=
                    hwi₁.trans (Nat.le_mul_of_pos_left _ hi₁_pos)
                  omega
                have hwl0_ge : T.wt j + w₀ ≤ T.wt l₀ := by omega
                refine ⟨fun hlt_w ↦ (Nat.not_lt.mpr hwl0_ge hlt_w).elim, fun _ ↦ Or.inr ?_⟩
                have htdeg : tpoly.natDegree * T.wt j ≤
                    ∑ s ∈ mon.support,
                      (Sum.elim q' (fun i ↦ Polynomial.C (v i : ℚ)) s ^ mon s).natDegree *
                        T.wt j := by
                  rw [← Finset.sum_mul]
                  refine Nat.mul_le_mul_right _ ?_
                  exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_prod_le _ _)
                have hsum_le := Finset.sum_le_sum hdeg_s
                omega
      -- Conclude properties of `r₀` and update `q'`.
      have hsubQ_eq : subQ = Polynomial.C (v l₀ : ℚ) +
          ∑ mon ∈ Q.support, Polynomial.C (Q.coeff mon) *
            (mon.prod fun s e ↦ Sum.elim q' (fun i ↦ Polynomial.C (v i : ℚ)) s ^ e) := by
        dsimp only [subQ]
        congr 1
      let q_next : Fin m → Polynomial ℚ := Function.update q' l₀ r₀
      refine ⟨q_next, ?_, ?_, ?_, ?_⟩
      · intro l hlk hlj
        by_cases hll : l = l₀
        · subst hll
          simp only [q_next, Function.update_self]
          refine hr₀_zero ?_
          rw [hsubQ_eq, hv_lt l₀ hlj, Int.cast_zero, map_zero, zero_add]
          exact Finset.sum_eq_zero fun mon hmon ↦ (hterm_deg mon hmon).1 hlj
        · have hlk' : l.val < k := by
            have : l.val ≠ k := fun h ↦ hll (Fin.ext h); omega
          simp only [q_next, Function.update_of_ne hll]
          exact hlt' l hlk' hlj
      · intro l hlk hlj
        by_cases hll : l = l₀
        · subst hll
          simp only [q_next, Function.update_self]
          have hsub1 : subQ = 1 := by
            rw [hsubQ_eq, hlj, hv_j, Int.cast_one, map_one,
              Finset.sum_eq_zero fun mon hmon ↦ (hterm_deg mon hmon).2.1 hlj, add_zero]
          refine sub_eq_zero.mp (poly_eq_zero_of_nat_eval (r₀ - Polynomial.X) fun n ↦ ?_)
          simp only [Polynomial.eval_sub, Polynomial.eval_X]
          induction n with
          | zero => simp [hr₀_eval0]
          | succ n ihn =>
            have hd := hr₀_diff (n : ℚ)
            rw [hsub1, Polynomial.eval_one] at hd
            push_cast; linarith
        · have hlk' : l.val < k := by
            have : l.val ≠ k := fun h ↦ hll (Fin.ext h); omega
          simp only [q_next, Function.update_of_ne hll]
          exact heq' l hlk' hlj
      · intro l hlk hlj
        by_cases hll : l = l₀
        · subst hll
          simp only [q_next, Function.update_self]
          constructor
          · intro hlt_w
            refine hr₀_zero ?_
            have hv0 : v l₀ = 0 := by
              by_contra hne; exact (Nat.not_lt.mpr (hv_gt l₀ hlj hne)) hlt_w
            rw [hsubQ_eq, hv0, Int.cast_zero, map_zero, zero_add]
            exact Finset.sum_eq_zero fun mon hmon ↦ (hterm_deg mon hmon).2.2 hlj |>.1 hlt_w
          · intro hge_w
            by_cases hsub0 : subQ = 0
            · rw [hr₀_zero hsub0, Polynomial.natDegree_zero, zero_mul]; exact Nat.zero_le _
            · set D : ℕ := (T.wt l₀ - w₀ - T.wt j) / T.wt j
              have hsub_deg : subQ.natDegree ≤ D := by
                rw [hsubQ_eq]
                refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
                · rw [Polynomial.natDegree_C]; exact Nat.zero_le _
                · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun mon hmon ↦ ?_
                  rcases (hterm_deg mon hmon).2.2 hlj |>.2 hge_w with h0 | hdeg
                  · rw [h0, Polynomial.natDegree_zero]; exact Nat.zero_le _
                  · exact (Nat.le_div_iff_mul_le (T.wt_pos j)).mpr (by omega)
              have hr_le := hr₀_deg D hsub_deg hsub0
              have hD_mul : D * T.wt j ≤ T.wt l₀ - w₀ - T.wt j :=
                Nat.div_mul_le_self _ _
              calc r₀.natDegree * T.wt j
                  ≤ (D + 1) * T.wt j := Nat.mul_le_mul_right _ hr_le
                _ = D * T.wt j + T.wt j := by ring
                _ ≤ T.wt l₀ - w₀ := by omega
        · have hlk' : l.val < k := by
            have : l.val ≠ k := fun h ↦ hll (Fin.ext h); omega
          simp only [q_next, Function.update_of_ne hll]
          exact hgt' l hlk' hlj
      · intro l hlk n
        by_cases hll : l = l₀
        · subst hll; simp only [q_next, Function.update_self]; exact hr₀_nat n
        · have hlk' : l.val < k := by
            have : l.val ≠ k := fun h ↦ hll (Fin.ext h); omega
          simp only [q_next, Function.update_of_ne hll]; exact hnat' l hlk' n
  obtain ⟨q, hlt, heq, hgt, hnat⟩ := hbuild m le_rfl
  -- Step 2: Extend agreement from `n : ℕ` to all `z : ℤ`.
  have hq_int (l : Fin m) (z : ℤ) : ∃ a : ℤ, (q l).eval (z : ℚ) = (a : ℚ) :=
    poly_int_of_nat_eval (q l) (fun n ↦ ⟨coordPow n l, hnat l l.isLt n⟩) z
  choose qInt hqInt using hq_int
  have hq_add (z₁ z₂ : ℤ) (l : Fin m) :
      (q l).eval ((z₁ + z₂ : ℤ) : ℚ) =
        MvPolynomial.eval
          (Sum.elim (fun i ↦ (q i).eval (z₁ : ℚ)) (fun i ↦ (q i).eval (z₂ : ℚ))) (H.P l) := by
    let pL : MvPolynomial (Fin 2) ℚ :=
      (q l).eval₂ MvPolynomial.C (MvPolynomial.X 0 + MvPolynomial.X 1)
    let pR : MvPolynomial (Fin 2) ℚ :=
      MvPolynomial.aeval (Sum.elim (fun i ↦ (q i).eval₂ MvPolynomial.C (MvPolynomial.X 0))
        (fun i ↦ (q i).eval₂ MvPolynomial.C (MvPolynomial.X 1))) (H.P l)
    have hp_eq : pL = pR := by
      refine mvPoly_eq_of_nat_eval fun ab ↦ ?_
      have hevL : MvPolynomial.eval (fun i : Fin 2 ↦ (ab i : ℚ)) pL =
          (q l).eval (((ab 0 + ab 1 : ℕ) : ℚ)) := by
        dsimp only [pL]
        rw [Polynomial.eval₂_eq_sum_range, map_sum, Polynomial.eval_eq_sum_range]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        simp
      have hevR : MvPolynomial.eval (fun i : Fin 2 ↦ (ab i : ℚ)) pR =
          MvPolynomial.eval
            (Sum.elim (fun i ↦ (q i).eval (ab 0 : ℚ)) (fun i ↦ (q i).eval (ab 1 : ℚ))) (H.P l) := by
        dsimp only [pR]
        rw [eval_aeval_rat]
        congr 2; funext s
        cases s with
        | inl i =>
          simp only [Sum.elim_inl]
          rw [Polynomial.eval₂_eq_sum_range, map_sum, Polynomial.eval_eq_sum_range]
          exact Finset.sum_congr rfl fun d _ ↦ by simp
        | inr i =>
          simp only [Sum.elim_inr]
          rw [Polynomial.eval₂_eq_sum_range, map_sum, Polynomial.eval_eq_sum_range]
          exact Finset.sum_congr rfl fun d _ ↦ by simp
      rw [hevL, hevR, hnat l l.isLt (ab 0 + ab 1)]
      have hmul :
          ((List.finRange m).map fun i ↦ T.gen i ^ coordPow ((ab 0 + ab 1 : ℕ) : ℤ) i).prod =
            ((List.finRange m).map fun i ↦ T.gen i ^ coordPow (ab 0 : ℤ) i).prod *
              ((List.finRange m).map fun i ↦ T.gen i ^ coordPow (ab 1 : ℤ) i).prod := by
        rw [hcoordPow, hcoordPow, hcoordPow]; push_cast; rw [zpow_add]
      have hPl := H.eval_mul (coordPow (ab 0 : ℤ)) (coordPow (ab 1 : ℤ))
        (coordPow ((ab 0 + ab 1 : ℕ) : ℤ)) hmul l
      rw [← hPl]
      congr 2; funext s
      cases s with
      | inl i => simp [hnat i i.isLt (ab 0)]
      | inr i => simp [hnat i i.isLt (ab 1)]
    have hval := congrArg (MvPolynomial.eval ![((z₁ : ℚ)), ((z₂ : ℚ))]) hp_eq
    have hevL :
        MvPolynomial.eval ![((z₁ : ℚ)), ((z₂ : ℚ))] pL = (q l).eval ((z₁ + z₂ : ℤ) : ℚ) := by
      dsimp only [pL]
      rw [Polynomial.eval₂_eq_sum_range, map_sum, Polynomial.eval_eq_sum_range]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      simp
    have hevR : MvPolynomial.eval ![((z₁ : ℚ)), ((z₂ : ℚ))] pR =
        MvPolynomial.eval
          (Sum.elim (fun i ↦ (q i).eval (z₁ : ℚ)) (fun i ↦ (q i).eval (z₂ : ℚ))) (H.P l) := by
      dsimp only [pR]
      rw [eval_aeval_rat]
      congr 2; funext s
      cases s with
      | inl i =>
        simp only [Sum.elim_inl]
        rw [Polynomial.eval₂_eq_sum_range, map_sum, Polynomial.eval_eq_sum_range]
        exact Finset.sum_congr rfl fun d _ ↦ by simp
      | inr i =>
        simp only [Sum.elim_inr]
        rw [Polynomial.eval₂_eq_sum_range, map_sum, Polynomial.eval_eq_sum_range]
        exact Finset.sum_congr rfl fun d _ ↦ by simp
    rw [hevL, hevR] at hval
    exact hval
  have hqInt_eval (z : ℤ) :
      ((List.finRange m).map fun i ↦ T.gen i ^ qInt i z).prod = u ^ z := by
    cases z with
    | ofNat n =>
      have heq : (fun l ↦ qInt l (n : ℤ)) = coordPow (n : ℤ) := by
        funext l
        have h1 : (qInt l (n : ℤ) : ℚ) = (coordPow (n : ℤ) l : ℚ) := by
          rw [← hqInt l (n : ℤ)]; exact hnat l l.isLt n
        exact Int.cast_injective h1
      change ((List.finRange m).map fun i ↦ T.gen i ^ qInt i (n : ℤ)).prod = u ^ (n : ℤ)
      have hfun : ((List.finRange m).map fun i ↦ T.gen i ^ qInt i (n : ℤ)).prod =
          ((List.finRange m).map fun i ↦ T.gen i ^ coordPow (n : ℤ) i).prod := by
        simp [congrFun heq]
      rw [hfun]; exact hcoordPow (n : ℤ)
    | negSucc n =>
      set k : ℕ := n + 1
      have hpos_eq : (fun l ↦ qInt l (k : ℤ)) = coordPow (k : ℤ) := by
        funext l
        have h1 : (qInt l (k : ℤ) : ℚ) = (coordPow (k : ℤ) l : ℚ) := by
          rw [← hqInt l (k : ℤ)]; exact hnat l l.isLt k
        exact Int.cast_injective h1
      obtain ⟨w, hw⟩ := T.mul_closed (fun l ↦ qInt l (-(k : ℤ))) (fun l ↦ qInt l (k : ℤ))
      have hw0 : w = 0 := by
        funext l
        have hPl := H.eval_mul (fun i ↦ qInt i (-(k : ℤ))) (fun i ↦ qInt i (k : ℤ)) w hw l
        have hadd := hq_add (-(k : ℤ)) (k : ℤ) l
        simp only [neg_add_cancel, Int.cast_zero] at hadd
        have harg : Sum.elim (fun i ↦ (q i).eval ((-(k : ℤ) : ℤ) : ℚ))
            (fun i ↦ (q i).eval (((k : ℤ) : ℤ) : ℚ)) =
            Sum.elim (fun i ↦ (qInt i (-(k : ℤ)) : ℚ)) (fun i ↦ (qInt i (k : ℤ) : ℚ)) := by
          funext s
          cases s with
          | inl i => exact hqInt i (-(k : ℤ))
          | inr i => exact hqInt i (k : ℤ)
        rw [harg, hPl] at hadd
        have h0 : (q l).eval 0 = 0 := by
          have h00 : coordPow 0 = 0 :=
            T.eval_inj (by dsimp only; rw [hcoordPow, orderedProd_zero]; simp)
          simpa [h00] using hnat l l.isLt 0
        rw [h0] at hadd
        exact Int.cast_injective hadd.symm
      have hpos_prod : ((List.finRange m).map fun i ↦ T.gen i ^ qInt i (k : ℤ)).prod =
          ((List.finRange m).map fun i ↦ T.gen i ^ coordPow (k : ℤ) i).prod := by
        simp [congrFun hpos_eq]
      rw [hw0, orderedProd_zero, hpos_prod, hcoordPow] at hw
      have hinv : ((List.finRange m).map fun i ↦ T.gen i ^ qInt i (-(k : ℤ))).prod =
          (u ^ (k : ℤ))⁻¹ :=
        eq_inv_of_mul_eq_one_left hw.symm
      have hneg : Int.negSucc n = -(k : ℤ) := by simp [k, Int.negSucc_eq]
      rw [hneg, hinv, zpow_neg]
  refine ⟨q, fun i hi ↦ hlt i i.isLt hi, heq j j.isLt rfl, fun l hl ↦ hgt l l.isLt hl, ?_⟩
  intro z e he l
  have he_eq : e = fun i ↦ qInt i z := T.eval_inj (he.trans (hqInt_eval z).symm)
  rw [he_eq]
  exact hqInt l z


end HallPolynomiality

end PaperLib.GroupTheory.Growth
