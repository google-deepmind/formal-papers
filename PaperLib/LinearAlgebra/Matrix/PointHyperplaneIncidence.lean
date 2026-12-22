/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Field.ZMod

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-!
# Point--Hyperplane Incidence Matrices and the Prime-Field Rank Formula

This module defines the point--hyperplane orthogonality incidence matrix over arbitrary index
and coefficient semirings, establishes linear independence of bounded-degree monomial evaluations
over prime fields `ZMod p` via the Combinatorial Nullstellensatz, and proves the
Goethals--Delsarte / MacWilliams--Mann / Smith rank formula for the point--hyperplane incidence
matrix over `ZMod p` (`p` prime, `1 ≤ n`) using standard Lean axioms.

## Main declarations

- `Matrix.pointHyperplane`, `Matrix.pointHyperplane_def`, `Matrix.pointHyperplane_apply`,
  `Matrix.pointHyperplane_transpose`, `Matrix.pointHyperplane_zero_left`,
  `Matrix.pointHyperplane_zero_right`, `Matrix.pointHyperplane_smul_row_of_isUnit`:
  the point--hyperplane incidence matrix `(x, y) ↦ [x ⬝ᵥ y = 0]` and its basic symmetries.
- `Matrix.linearIndependent_monomialEval_zmod`: linear independence over `ZMod p` of the
  evaluation functions `x ↦ ∏ i, x i ^ m i` for exponent tuples `m` with `∀ i, m i < p`.
- `Matrix.rank_pointHyperplane_zmod_prime`: the Goethals--Delsarte / MacWilliams--Mann / Smith
  rank theorem `(pointHyperplane (ZMod p) (ZMod p) n).rank = (p + n - 2).choose (n - 1) + 1`
  for every prime `p` and `1 ≤ n`.
- `Matrix.rank_pointHyperplane_zero`: exact rank `1` when `n = 0`, showing necessity of `1 ≤ n`.
- `Matrix.rank_pointHyperplane_zmod_two_one`, `Matrix.rank_pointHyperplane_zmod_two_two`,
  `Matrix.rank_pointHyperplane_zmod_three_two`: concrete rank witnesses over `ZMod 2` and `ZMod 3`.

## References

* Manik Dhar, Zeev Dvir, *Proof of the Kakeya set conjecture over rings of integers modulo
  square-free $N$*, arXiv:2011.11225 (2020) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset Nat

namespace Matrix

/-! ### 1. Point--hyperplane incidence matrices and basic symmetries -/

section PointHyperplaneBasic

/-- The point--hyperplane incidence matrix indexed by `Fin n → A` with entries in `R`, whose
`(x, y)`-entry is `1` if `x ⬝ᵥ y = 0` and `0` otherwise. -/
def pointHyperplane (R A : Type*) [Semiring R] [Semiring A] [DecidableEq A] (n : ℕ) :
    Matrix (Fin n → A) (Fin n → A) R :=
  Matrix.of fun x y ↦ if x ⬝ᵥ y = 0 then 1 else 0

/-- Definitional matrix representation of `Matrix.pointHyperplane`. -/
theorem pointHyperplane_def (R A : Type*) [Semiring R] [Semiring A] [DecidableEq A] (n : ℕ) :
    pointHyperplane R A n = Matrix.of fun x y ↦ if x ⬝ᵥ y = 0 then 1 else 0 := by rfl

/-- Entry formula for `Matrix.pointHyperplane`. -/
@[simp, grind =]
theorem pointHyperplane_apply {R A : Type*} [Semiring R] [Semiring A] [DecidableEq A] {n : ℕ}
    (x y : Fin n → A) :
    pointHyperplane R A n x y = if x ⬝ᵥ y = 0 then 1 else 0 := by rfl

/-- Over a commutative semiring `A`, `Matrix.pointHyperplane R A n` is symmetric. -/
theorem pointHyperplane_transpose {R A : Type*} [Semiring R] [CommSemiring A] [DecidableEq A]
    {n : ℕ} :
    (pointHyperplane R A n)ᵀ = pointHyperplane R A n := by
  ext x y
  simp [dotProduct_comm]

/-- Row `0` of `Matrix.pointHyperplane R A n` consists entirely of `1`s. -/
@[grind =]
theorem pointHyperplane_zero_left {R A : Type*} [Semiring R] [Semiring A] [DecidableEq A]
    {n : ℕ} (y : Fin n → A) :
    pointHyperplane R A n 0 y = 1 := by
  simp

/-- Column `0` of `Matrix.pointHyperplane R A n` consists entirely of `1`s. -/
@[grind =]
theorem pointHyperplane_zero_right {R A : Type*} [Semiring R] [Semiring A] [DecidableEq A]
    {n : ℕ} (x : Fin n → A) :
    pointHyperplane R A n x 0 = 1 := by
  simp

/-- Scaling a row index by a unit `u : Aˣ` preserves the entries of `Matrix.pointHyperplane`. -/
theorem pointHyperplane_smul_row_of_isUnit {R A : Type*} [Semiring R] [Semiring A]
    [DecidableEq A] {n : ℕ} (u : Aˣ) (x y : Fin n → A) :
    pointHyperplane R A n (u • x) y = pointHyperplane R A n x y := by
  simp only [pointHyperplane_apply]
  have hdot : (u • x) ⬝ᵥ y = (u : A) * (x ⬝ᵥ y) := by
    simp only [dotProduct, Pi.smul_apply, Units.smul_def, smul_eq_mul, mul_assoc, Finset.mul_sum]
  simp only [hdot, u.isUnit.mul_right_eq_zero]

end PointHyperplaneBasic

/-! ### 2. Linear independence of bounded-degree monomial evaluations over `ZMod p` -/

section MonomialEvaluation

/-- Over a prime field `ZMod p`, the evaluation maps `x ↦ ∏ i, x i ^ m i` indexed by exponent
tuples `m : Fin n → ℕ` with `∀ i, m i < p` are linearly independent. -/
theorem linearIndependent_monomialEval_zmod (p : ℕ) [Fact p.Prime] (n : ℕ) :
    LinearIndependent (ZMod p)
      (fun (m : {m : Fin n → ℕ // ∀ i, m i < p}) (x : Fin n → ZMod p) ↦ ∏ i, x i ^ (m.val i)) := by
  classical
  rw [linearIndependent_iff']
  intro s c hsum m hm
  let toFinsupp : {m : Fin n → ℕ // ∀ i, m i < p} → (Fin n →₀ ℕ) :=
    fun k ↦ Finsupp.equivFunOnFinite.symm k.val
  have h_inj : Function.Injective toFinsupp :=
    Finsupp.equivFunOnFinite.symm.injective.comp Subtype.val_injective
  let f : MvPolynomial (Fin n) (ZMod p) := ∑ k ∈ s, MvPolynomial.monomial (toFinsupp k) (c k)
  have hf_eval (x : Fin n → ZMod p) : MvPolynomial.eval x f = 0 := by
    have hx := congrArg (fun (F : (Fin n → ZMod p) → ZMod p) ↦ F x) hsum
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx
    have hev : MvPolynomial.eval x f = ∑ k ∈ s, c k * ∏ i : Fin n, x i ^ (k.val i) := by
      simp only [f, map_sum, MvPolynomial.eval_monomial]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      rfl
    rw [hev]
    exact hx
  have hf_coeff (k : {m : Fin n → ℕ // ∀ i, m i < p}) :
      f.coeff (toFinsupp k) = if k ∈ s then c k else 0 := by
    simp only [f, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    have hsum_ite :
        (∑ x ∈ s, if toFinsupp k = toFinsupp x then c x else 0) =
          ∑ x ∈ s, if k = x then c x else 0 :=
      Finset.sum_congr rfl fun x _ ↦ by simp only [h_inj.eq_iff]
    rw [hsum_ite, Finset.sum_ite_eq]
  by_contra hc
  have hfm : f.coeff (toFinsupp m) ≠ 0 := by
    simpa [hf_coeff m, hm] using hc
  have hsupp : f.support.Nonempty := ⟨toFinsupp m, MvPolynomial.mem_support_iff.mpr hfm⟩
  obtain ⟨t, ht_supp, ht_max⟩ := Finset.exists_max_image f.support Finsupp.degree hsupp
  have ht_coeff : f.coeff t ≠ 0 := MvPolynomial.mem_support_iff.mp ht_supp
  have hdeg : f.totalDegree = t.degree := by
    refine le_antisymm ?_ (MvPolynomial.le_totalDegree ht_supp)
    rw [MvPolynomial.totalDegree]
    exact Finset.sup_le fun u hu ↦ ht_max u hu
  have ht_mem_range : ∃ k ∈ s, toFinsupp k = t := by
    by_contra hnone
    push Not at hnone
    apply ht_coeff
    simp only [f, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    exact Finset.sum_eq_zero fun k hk ↦ ite_eq_right (fun htk ↦ absurd htk.symm (hnone k hk))
  obtain ⟨k, _, hkt⟩ := ht_mem_range
  have htS : ∀ i : Fin n, t i < #(Finset.univ : Finset (ZMod p)) := fun i ↦ by
    rw [Finset.card_univ, ZMod.card, ← hkt]
    exact k.property i
  obtain ⟨x, _, hx_ne⟩ := MvPolynomial.combinatorial_nullstellensatz_exists_eval_ne_zero
    f t ht_coeff hdeg (fun _ ↦ Finset.univ) htS
  exact hx_ne (hf_eval x)

end MonomialEvaluation

/-! ### 3. Goethals--Delsarte / MacWilliams--Mann / Smith rank theorem over `ZMod p` -/

section RankPointHyperplane

private lemma card_piAntidiag_univ_fin (n d : ℕ) (hn : 1 ≤ n) :
    (Finset.piAntidiag (Finset.univ : Finset (Fin n)) d).card = (d + n - 1).choose (n - 1) := by
  classical
  rw [← Finset.map_sym_eq_piAntidiag, Finset.card_map]
  have huniv : (Finset.univ : Finset (Fin n)).sym d = Finset.univ := by
    ext s
    simp
  rw [huniv, Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_fin]
  have hle : d ≤ n + d - 1 := by omega
  have hsub : n + d - 1 - d = n - 1 := by omega
  rw [← Nat.choose_symm hle, hsub, add_comm n d]

private lemma dotProduct_pow_pred_eq_sum_piAntidiag (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x y : Fin n → ZMod p) :
    (x ⬝ᵥ y) ^ (p - 1) =
      ∑ m ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) (p - 1),
        ((Nat.multinomial Finset.univ m : ZMod p) * ∏ i, y i ^ m i) * (∏ i, x i ^ m i) := by
  rw [dotProduct, Finset.sum_pow_eq_sum_piAntidiag]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [mul_pow, Finset.prod_mul_distrib]
  ring

private lemma multinomial_zmod_ne_zero (p : ℕ) [Fact p.Prime] {n : ℕ} {m : Fin n → ℕ}
    (hm : ∑ i, m i = p - 1) :
    (Nat.multinomial Finset.univ m : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ Nat.multinomial Finset.univ m :=
    (CharP.cast_eq_zero_iff (ZMod p) p _).mp h0
  have hspec := Nat.multinomial_spec Finset.univ m
  rw [hm] at hspec
  have hdvd_fac : p ∣ (p - 1)! := hdvd.trans ⟨∏ i, (m i)!, by rw [← hspec, mul_comm]⟩
  have hle : p ≤ p - 1 := (Nat.Prime.dvd_factorial Fact.out).mp hdvd_fac
  have hp2 : 2 ≤ p := Nat.Prime.two_le Fact.out
  omega

/-- **Goethals--Delsarte / MacWilliams--Mann / Smith rank theorem**: for any prime `p` and
dimension `1 ≤ n`, the point--hyperplane incidence matrix `pointHyperplane (ZMod p) (ZMod p) n`
over `ZMod p` has rank `Nat.choose (p + n - 2) (n - 1) + 1`. -/
theorem rank_pointHyperplane_zmod_prime (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) :
    (pointHyperplane (ZMod p) (ZMod p) n).rank = (p + n - 2).choose (n - 1) + 1 := by
  classical
  have hp2 : 2 ≤ p := Nat.Prime.two_le Fact.out
  let W := pointHyperplane (ZMod p) (ZMod p) n
  let D : Finset (Fin n → ℕ) := Finset.piAntidiag (Finset.univ : Finset (Fin n)) (p - 1)
  let M : Finset (Fin n → ℕ) := insert 0 D
  let mon : (Fin n → ℕ) → (Fin n → ZMod p) → ZMod p := fun m x ↦ ∏ i, x i ^ m i
  have hzero_notMem : (0 : Fin n → ℕ) ∉ D := by
    intro h0
    have hsum := (Finset.mem_piAntidiag.mp h0).1
    simp only [Pi.zero_apply, Finset.sum_const_zero] at hsum
    omega
  have hM_lt : ∀ m ∈ M, ∀ i : Fin n, m i < p := by
    intro m hm i
    rcases Finset.mem_insert.mp hm with rfl | hmD
    · simp only [Pi.zero_apply]
      omega
    · have hsum : ∑ j : Fin n, m j = p - 1 := (Finset.mem_piAntidiag.mp hmD).1
      have hle : m i ≤ ∑ j : Fin n, m j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)
      omega
  have hD_lt : ∀ m ∈ D, ∀ i : Fin n, m i < p :=
    fun m hmD ↦ hM_lt m (Finset.mem_insert_of_mem hmD)
  have h_li_M : LinearIndependent (ZMod p) (fun m : M ↦ mon m.val) := by
    let emb : M → {m : Fin n → ℕ // ∀ i, m i < p} := fun m ↦ ⟨m.val, hM_lt m.val m.property⟩
    have hemb : Function.Injective emb := fun a b h ↦ Subtype.ext (Subtype.mk.inj h)
    exact (linearIndependent_monomialEval_zmod p n).comp emb hemb
  have h_li_D : LinearIndependent (ZMod p) (fun m : D ↦ mon m.val) := by
    let emb : D → {m : Fin n → ℕ // ∀ i, m i < p} := fun m ↦ ⟨m.val, hD_lt m.val m.property⟩
    have hemb : Function.Injective emb := fun a b h ↦ Subtype.ext (Subtype.mk.inj h)
    exact (linearIndependent_monomialEval_zmod p n).comp emb hemb
  have hM_card : Fintype.card M = (p + n - 2).choose (n - 1) + 1 := by
    rw [Fintype.card_coe, Finset.card_insert_of_notMem hzero_notMem,
      card_piAntidiag_univ_fin n (p - 1) hn]
    have heq : p - 1 + n - 1 = p + n - 2 := by omega
    rw [heq]
  let V : Submodule (ZMod p) ((Fin n → ZMod p) → ZMod p) :=
    Submodule.span (ZMod p) (Set.range fun m : M ↦ mon m.val)
  let C : Submodule (ZMod p) ((Fin n → ZMod p) → ZMod p) :=
    Submodule.span (ZMod p) (Set.range W.col)
  have hfinrank_V : Module.finrank (ZMod p) V = (p + n - 2).choose (n - 1) + 1 := by
    rw [finrank_span_eq_card h_li_M, hM_card]
  let g : (Fin n → ZMod p) → (Fin n → ZMod p) → ZMod p := fun y x ↦ (x ⬝ᵥ y) ^ (p - 1)
  have hcol_eq (y : Fin n → ZMod p) : W.col y = mon 0 - g y := by
    ext x
    simp only [W, Matrix.col_apply, pointHyperplane_apply, Pi.sub_apply, mon, Pi.zero_apply,
      pow_zero, Finset.prod_const_one, g, ZMod.pow_card_sub_one]
    by_cases hxy : x ⬝ᵥ y = 0 <;> simp [hxy]
  have hg_expand (y : Fin n → ZMod p) :
      g y = ∑ m : D, ((Nat.multinomial Finset.univ m.val : ZMod p) * ∏ i,
        y i ^ m.val i) • mon m.val := by
    ext x
    simp only [g, dotProduct_pow_pred_eq_sum_piAntidiag, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, mon]
    exact (Finset.sum_coe_sort D
      (fun m ↦ ((Nat.multinomial Finset.univ m : ZMod p) * ∏ i, y i ^ m i) *
        ∏ i, x i ^ m i)).symm
  have hC_le_V : C ≤ V := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨y, rfl⟩
    rw [hcol_eq y]
    refine Submodule.sub_mem V ?_ ?_
    · exact Submodule.subset_span ⟨⟨0, Finset.mem_insert_self 0 D⟩, rfl⟩
    · rw [hg_expand y]
      refine Submodule.sum_mem V fun m _ ↦ Submodule.smul_mem V _ ?_
      exact Submodule.subset_span ⟨⟨m.val, Finset.mem_insert_of_mem m.property⟩, rfl⟩
  have hmon0_mem_C : mon 0 ∈ C := by
    have h0 : W.col 0 = mon 0 := by
      ext x
      simp [W, mon]
    rw [← h0]
    exact Submodule.subset_span ⟨0, rfl⟩
  have hg_mem_C (y : Fin n → ZMod p) : g y ∈ C := by
    have hgy : g y = mon 0 - W.col y := by
      rw [hcol_eq y, sub_sub_cancel]
    rw [hgy]
    exact Submodule.sub_mem C hmon0_mem_C (Submodule.subset_span ⟨y, rfl⟩)
  let V₀ : Submodule (ZMod p) ((Fin n → ZMod p) → ZMod p) :=
    Submodule.span (ZMod p) (Set.range fun m : D ↦ mon m.val)
  let U₀ : Submodule (ZMod p) ((Fin n → ZMod p) → ZMod p) :=
    Submodule.span (ZMod p) (Set.range g)
  have hU₀_le_C : U₀ ≤ C := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨y, rfl⟩
    exact hg_mem_C y
  have hU₀_le_V₀ : U₀ ≤ V₀ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨y, rfl⟩
    rw [hg_expand y]
    refine Submodule.sum_mem V₀ fun m _ ↦ Submodule.smul_mem V₀ _ ?_
    exact Submodule.subset_span ⟨m, rfl⟩
  have hV₀_le_U₀ : V₀ ≤ U₀ := by
    by_contra hnot
    have hlt : U₀.comap V₀.subtype < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      apply hnot
      intro v hv
      have hmem : (⟨v, hv⟩ : V₀) ∈ U₀.comap V₀.subtype := by
        rw [htop]
        trivial
      exact hmem
    obtain ⟨ψ, hψ_ne, hψ_ker⟩ := Submodule.exists_le_ker_of_lt_top (U₀.comap V₀.subtype) hlt
    let c : D → ZMod p := fun m ↦ ψ ⟨mon m.val, Submodule.subset_span ⟨m, rfl⟩⟩
    have hc_ne : ∃ m₀ : D, c m₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hψ_ne
      ext ⟨v, hv⟩
      simp only [LinearMap.zero_apply]
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨m, rfl⟩ := hx
        exact hall m
      | zero => exact map_zero ψ
      | add x y hx hy ihx ihy =>
        have ihx' : ψ ⟨x, hx⟩ = 0 := ihx
        have ihy' : ψ ⟨y, hy⟩ = 0 := ihy
        change ψ (⟨x, hx⟩ + ⟨y, hy⟩) = 0
        rw [map_add, ihx', ihy', add_zero]
      | smul a x hx ihx =>
        have ihx' : ψ ⟨x, hx⟩ = 0 := ihx
        change ψ (a • ⟨x, hx⟩) = 0
        rw [map_smul, ihx', smul_zero]
    obtain ⟨m₀, hm₀⟩ := hc_ne
    have hψ_eval (y : Fin n → ZMod p) :
        ∑ m : D, (c m * (Nat.multinomial Finset.univ m.val : ZMod p)) * (∏ i, y i ^ m.val i) =
          0 := by
      have hg_sub : (⟨g y, hU₀_le_V₀ (Submodule.subset_span ⟨y, rfl⟩)⟩ : V₀) ∈
          U₀.comap V₀.subtype := Submodule.subset_span ⟨y, rfl⟩
      have hψg : ψ ⟨g y, hU₀_le_V₀ (Submodule.subset_span ⟨y, rfl⟩)⟩ = 0 :=
        LinearMap.mem_ker.mp (hψ_ker hg_sub)
      have hvec : (⟨g y, hU₀_le_V₀ (Submodule.subset_span ⟨y, rfl⟩)⟩ : V₀) =
          ∑ m : D, ((Nat.multinomial Finset.univ m.val : ZMod p) * ∏ i, y i ^ m.val i) •
            (⟨mon m.val, Submodule.subset_span ⟨m, rfl⟩⟩ : V₀) := by
        apply Subtype.ext
        simpa only [Submodule.coe_sum, SetLike.val_smul] using hg_expand y
      rw [hvec, map_sum] at hψg
      simp_rw [map_smul, smul_eq_mul] at hψg
      rw [← hψg]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      change (c m * (Nat.multinomial Finset.univ m.val : ZMod p)) * (∏ i, y i ^ m.val i) =
        ((Nat.multinomial Finset.univ m.val : ZMod p) * ∏ i, y i ^ m.val i) * c m
      ring
    have hcomb : ∑ m : D, (c m * (Nat.multinomial Finset.univ m.val : ZMod p)) • mon m.val = 0 := by
      ext y
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mon] using
        hψ_eval y
    have hcoeff_zero := Fintype.linearIndependent_iff.mp h_li_D
      (fun m ↦ c m * (Nat.multinomial Finset.univ m.val : ZMod p)) hcomb m₀
    have hmult_ne : (Nat.multinomial Finset.univ m₀.val : ZMod p) ≠ 0 :=
      multinomial_zmod_ne_zero p (Finset.mem_piAntidiag.mp m₀.property).1
    exact hm₀ ((mul_eq_zero.mp hcoeff_zero).resolve_right hmult_ne)
  have hV_le_C : V ≤ C := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨m, rfl⟩
    dsimp only
    rcases Finset.mem_insert.mp m.property with hm0 | hmD
    · rw [hm0]
      exact hmon0_mem_C
    · exact hU₀_le_C (hV₀_le_U₀ (Submodule.subset_span ⟨⟨m.val, hmD⟩, rfl⟩))
  have hC_eq_V : C = V := le_antisymm hC_le_V hV_le_C
  rw [← finrank_span_range_col]
  change Module.finrank (ZMod p) C = _
  rw [hC_eq_V, hfinrank_V]

end RankPointHyperplane

/-! ### 4. Concrete rank witnesses and sharpness at dimension zero -/

section Witnesses

/-- In ambient dimension `n = 0`, `Fin 0 → A` is a singleton and `pointHyperplane K A 0` is the
`1 × 1` identity/all-ones matrix of rank `1`, demonstrating that `1 ≤ n` is sharp in
`Matrix.rank_pointHyperplane_zmod_prime` (where the formula evaluates to `2` at `n = 0`). -/
theorem rank_pointHyperplane_zero (K A : Type*) [CommSemiring K] [StrongRankCondition K]
    [Semiring A] [DecidableEq A] :
    (pointHyperplane K A 0).rank = 1 := by
  have hone : pointHyperplane K A 0 = 1 := by
    ext x y
    have hxy : x = y := Subsingleton.elim x y
    simp [Matrix.one_apply, hxy]
  rw [hone, Matrix.rank_one, Fintype.card_unique]

/-- Concrete witness: `(pointHyperplane (ZMod 2) (ZMod 2) 1).rank = 2`. -/
theorem rank_pointHyperplane_zmod_two_one :
    (pointHyperplane (ZMod 2) (ZMod 2) 1).rank = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [rank_pointHyperplane_zmod_prime 2 (by decide)]
  norm_num

/-- Concrete witness: `(pointHyperplane (ZMod 2) (ZMod 2) 2).rank = 3`. -/
theorem rank_pointHyperplane_zmod_two_two :
    (pointHyperplane (ZMod 2) (ZMod 2) 2).rank = 3 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [rank_pointHyperplane_zmod_prime 2 (by decide)]
  norm_num

/-- Concrete witness: `(pointHyperplane (ZMod 3) (ZMod 3) 2).rank = 4`. -/
theorem rank_pointHyperplane_zmod_three_two :
    (pointHyperplane (ZMod 3) (ZMod 3) 2).rank = 4 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [rank_pointHyperplane_zmod_prime 3 (by decide)]
  norm_num

end Witnesses

end Matrix
