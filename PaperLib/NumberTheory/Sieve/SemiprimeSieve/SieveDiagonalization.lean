module

public import PaperLib.NumberTheory.Sieve.SemiprimeSieve.SieveLambdaShift

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum

/-!
# Multidimensional Selberg Sieve Bilinear Diagonalization

This module proves the two-sided signed bilinear diagonalization bounds for Sono's
multidimensional Selberg sieve under standard Lean axioms:

- `PaperLib.SemiprimeSieve.abs_selbergS1QuadForm_sub_diag_le`: two-sided signed $S_1$ quadratic
  form diagonalization with explicit error $C_1 M^2 (B_0 - 1)^{-1} S_W(R)^k$.
- `PaperLib.SemiprimeSieve.abs_selbergS2BilinForm_sub_diag_le`: two-sided signed bilinear $S_2$
  diagonalization with explicit error $C_2 M_1 M_2 (B_0 - 1)^{-1} S_W(R)^{d+2}$.

## References

* Genheng Zhao, *A note on large clusters of $E_2$-numbers*, arXiv:2609.35548 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Finset SemiprimeSieve
open scoped ArithmeticFunction.Moebius

namespace PaperLib.SemiprimeSieve

private lemma ite_of_true {c : Prop} [Decidable c] {α : Sort*} {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

private lemma ite_of_false {c : Prop} [Decidable c] {α : Sort*} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

/-! ### 4. Unified bilinear gcd-matrix diagonalization for signed $S_1$ and $S_2$ -/

private lemma pairwise_coprime_of_squarefree_prod {ι : Type*} [Fintype ι] {v : ι → ℕ}
    (hsq : Squarefree (∏ i, v i)) : Pairwise fun i j ↦ (v i).Coprime (v j) := by
  classical
  intro i j hij
  exact Nat.coprime_of_dvd fun p hp hpi hpj ↦ by
    have hdvd_pair : v i * v j ∣ ∏ l, v l := by
      simpa [Finset.prod_pair hij] using
        Finset.prod_dvd_prod_of_subset ({i, j} : Finset ι) Finset.univ v (Finset.subset_univ _)
    exact hp.not_isUnit (hsq p ((mul_dvd_mul hpi hpj).trans hdvd_pair))

private lemma totient_finset_prod_of_pairwise_coprime {ι : Type*} (s : Finset ι) (v : ι → ℕ)
    (hcop : (s : Set ι).Pairwise fun i j ↦ (v i).Coprime (v j)) :
    (∏ i ∈ s, v i).totient = ∏ i ∈ s, (v i).totient := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hcop_at : (v a).Coprime (∏ i ∈ t, v i) :=
      Nat.Coprime.prod_right fun b hb ↦
        hcop (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hb) (fun h ↦ ha (h ▸ hb))
    rw [Finset.prod_insert ha, Nat.totient_mul hcop_at, Finset.prod_insert ha,
      ih (hcop.mono (Finset.subset_insert a t))]

private lemma prod_dvd_of_pairwise_coprime {ι : Type*} (s : Finset ι) (f : ι → ℕ) {n : ℕ}
    (hcop : (s : Set ι).Pairwise fun i j ↦ (f i).Coprime (f j))
    (hdvd : ∀ i ∈ s, f i ∣ n) : (∏ i ∈ s, f i) ∣ n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact one_dvd n
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have hcop_at : (f a).Coprime (∏ b ∈ t, f b) :=
      Nat.Coprime.prod_right fun b hb ↦
        hcop (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hb) (fun h ↦ ha (h ▸ hb))
    exact hcop_at.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a t))
      (ih (hcop.mono (Finset.subset_insert a t)) fun b hb ↦ hdvd b (Finset.mem_insert_of_mem hb))

private lemma sum_divisors_moebius (q : ℕ) :
    ∑ t ∈ q.divisors, (μ t : ℝ) = if q = 1 then 1 else 0 := by
  have h1 : (∑ t ∈ q.divisors, (μ t : ℝ)) =
      ((μ * ArithmeticFunction.zeta : ArithmeticFunction ℝ) q) := by
    rw [ArithmeticFunction.coe_mul_zeta_apply]; rfl
  rw [h1, ArithmeticFunction.coe_moebius_mul_coe_zeta, ArithmeticFunction.one_apply]

private lemma sum_biUnion_le_sum_of_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) {f : α → ℝ} (hf : ∀ i ∈ s, ∀ x ∈ t i, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ x ∈ t a ∪ s.biUnion t, f x ≤ ∑ x ∈ t a, f x + ∑ x ∈ s.biUnion t, f x := by
      rw [← Finset.sum_union_inter]
      have hinter : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x :=
        Finset.sum_nonneg fun x hx ↦
          hf a (Finset.mem_insert_self a s) x (Finset.mem_inter.mp hx).1
      linarith
    linarith [ih fun i hi x hx ↦ hf i (Finset.mem_insert_of_mem hi) x hx]

private def matRowProd {r : ℕ} (M : Fin r × Fin r → ℕ) (i₁ : Fin r) : ℕ :=
  ∏ i₂ : Fin r, M (i₁, i₂)

private def matColProd {r : ℕ} (M : Fin r × Fin r → ℕ) (i₂ : Fin r) : ℕ :=
  ∏ i₁ : Fin r, M (i₁, i₂)

private def selbergMatFinset (r W R : ℕ) : Finset (Fin r × Fin r → ℕ) :=
  (Fintype.piFinset (fun _ : Fin r × Fin r ↦ Nat.sqfreeCoprimeFinset W R)).filter
    (fun M ↦ Squarefree (∏ p : Fin r × Fin r, M p))

private def matEntryWt {r : ℕ} (diagWt : ℕ → ℝ) (p : Fin r × Fin r) (m : ℕ) : ℝ :=
  if p.1 = p.2 then diagWt m else (μ m : ℝ)

private lemma mem_selbergMatFinset_and_row_col_dvd_iff {r W R : ℕ}
    {v₁ v₂ : Fin r → ℕ} (hv₁ : v₁ ∈ Nat.selbergSupportFinset r W R)
    (hv₂ : v₂ ∈ Nat.selbergSupportFinset r W R) (M : Fin r × Fin r → ℕ) :
    (M ∈ selbergMatFinset r W R ∧
      (∀ i₁, matRowProd M i₁ ∣ v₁ i₁) ∧ (∀ i₂, matColProd M i₂ ∣ v₂ i₂)) ↔
      ∀ p : Fin r × Fin r, M p ∣ Nat.gcd (v₁ p.1) (v₂ p.2) := by
  have hv₁_iff := Nat.mem_selbergSupportFinset_iff.mp hv₁
  have hv₂_iff := Nat.mem_selbergSupportFinset_iff.mp hv₂
  have hv₂_pair : Pairwise fun j₁ j₂ ↦ (v₂ j₁).Coprime (v₂ j₂) :=
    pairwise_coprime_of_squarefree_prod hv₂_iff.2.1
  constructor
  · rintro ⟨_, hrow, hcol⟩ ⟨i₁, i₂⟩
    exact Nat.dvd_gcd
      ((Finset.dvd_prod_of_mem (fun j ↦ M (i₁, j)) (Finset.mem_univ i₂)).trans (hrow i₁))
      ((Finset.dvd_prod_of_mem (fun j ↦ M (j, i₂)) (Finset.mem_univ i₁)).trans (hcol i₂))
  · intro hdvd
    have hrow_dvd : ∀ i₁ : Fin r, matRowProd M i₁ ∣ v₁ i₁ := fun i₁ ↦ by
      unfold matRowProd
      refine prod_dvd_of_pairwise_coprime Finset.univ (fun i₂ ↦ M (i₁, i₂))
        (fun j₁ _ j₂ _ hne ↦ ?_)
        (fun i₂ _ ↦ (hdvd (i₁, i₂)).trans (Nat.gcd_dvd_left _ _))
      exact ((hv₂_pair hne).coprime_dvd_left
        ((hdvd (i₁, j₁)).trans (Nat.gcd_dvd_right _ _))).coprime_dvd_right
        ((hdvd (i₁, j₂)).trans (Nat.gcd_dvd_right _ _))
    have hprod_eq : (∏ p : Fin r × Fin r, M p) = ∏ i₁ : Fin r, matRowProd M i₁ := by
      rw [Fintype.prod_prod_type]; rfl
    have hprod_dvd : (∏ p : Fin r × Fin r, M p) ∣ ∏ i₁ : Fin r, v₁ i₁ := by
      rw [hprod_eq]; exact Finset.prod_dvd_prod_of_dvd _ _ fun i₁ _ ↦ hrow_dvd i₁
    have hM_sq : Squarefree (∏ p : Fin r × Fin r, M p) :=
      hv₁_iff.2.1.squarefree_of_dvd hprod_dvd
    have hM_lt : (∏ p : Fin r × Fin r, M p) < R :=
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hv₁_iff.2.1.ne_zero) hprod_dvd).trans_lt hv₁_iff.1
    have hM_cop : (∏ p : Fin r × Fin r, M p).Coprime W :=
      hv₁_iff.2.2.coprime_dvd_left hprod_dvd
    have hM_mem : M ∈ selbergMatFinset r W R := by
      rw [selbergMatFinset, Finset.mem_filter, Fintype.mem_piFinset]
      exact ⟨fun p ↦ mem_sqfreeCoprimeFinset_of_prod hM_lt hM_sq hM_cop p, hM_sq⟩
    have hM_pair : Pairwise fun p₁ p₂ ↦ (M p₁).Coprime (M p₂) :=
      pairwise_coprime_of_squarefree_prod hM_sq
    have hcol_dvd : ∀ i₂ : Fin r, matColProd M i₂ ∣ v₂ i₂ := fun i₂ ↦ by
      unfold matColProd
      exact prod_dvd_of_pairwise_coprime Finset.univ (fun i₁ ↦ M (i₁, i₂))
        (fun j₁ _ j₂ _ hne ↦ @hM_pair (j₁, i₂) (j₂, i₂) (fun h ↦ hne (congr_arg Prod.fst h)))
        (fun i₁ _ ↦ (hdvd (i₁, i₂)).trans (Nat.gcd_dvd_right _ _))
    exact ⟨hM_mem, hrow_dvd, hcol_dvd⟩

private lemma selbergBilinForm_eq_sum_mat {r W R : ℕ}
    (wt₁ wt₂ : (Fin r → ℕ) → ℝ) (den : ℕ → ℝ) (lcmKer : ℕ → ℕ → ℝ) (diagWt : ℕ → ℝ)
    (hlcm : ∀ {a b : ℕ}, a ∈ Nat.sqfreeCoprimeFinset W R → b ∈ Nat.sqfreeCoprimeFinset W R →
      lcmKer a b = (den a)⁻¹ * (den b)⁻¹ * ∑ u ∈ (Nat.gcd a b).divisors, diagWt u) :
    (∑ v₁ ∈ Nat.selbergSupportFinset r W R,
      ∑ v₂ ∈ Nat.selbergSupportFinset r W R,
        if ∀ i₁ i₂ : Fin r, i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂) then
          wt₁ v₁ * wt₂ v₂ * ∏ i : Fin r, lcmKer (v₁ i) (v₂ i)
        else 0) =
    ∑ M ∈ selbergMatFinset r W R,
      (∏ p : Fin r × Fin r, matEntryWt diagWt p (M p)) *
        (∑ v₁ ∈ Nat.selbergSupportFinset r W R,
          if ∀ i₁, matRowProd M i₁ ∣ v₁ i₁ then wt₁ v₁ / ∏ i, den (v₁ i) else 0) *
        (∑ v₂ ∈ Nat.selbergSupportFinset r W R,
          if ∀ i₂, matColProd M i₂ ∣ v₂ i₂ then wt₂ v₂ / ∏ i, den (v₂ i) else 0) := by
  have hpair : ∀ v₁ ∈ Nat.selbergSupportFinset r W R, ∀ v₂ ∈ Nat.selbergSupportFinset r W R,
      (if ∀ i₁ i₂ : Fin r, i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂) then
        wt₁ v₁ * wt₂ v₂ * ∏ i : Fin r, lcmKer (v₁ i) (v₂ i)
      else 0) =
      ∑ M ∈ selbergMatFinset r W R,
        (∏ p : Fin r × Fin r, matEntryWt diagWt p (M p)) *
          (if ∀ i₁, matRowProd M i₁ ∣ v₁ i₁ then wt₁ v₁ / ∏ i, den (v₁ i) else 0) *
          (if ∀ i₂, matColProd M i₂ ∣ v₂ i₂ then wt₂ v₂ / ∏ i, den (v₂ i) else 0) := by
    intro v₁ hv₁ v₂ hv₂
    have hv₁_iff := Nat.mem_selbergSupportFinset_iff.mp hv₁
    have hv₂_iff := Nat.mem_selbergSupportFinset_iff.mp hv₂
    have hv₁_pi := fun i ↦ mem_sqfreeCoprimeFinset_of_prod hv₁_iff.1 hv₁_iff.2.1 hv₁_iff.2.2 i
    have hv₂_pi := fun i ↦ mem_sqfreeCoprimeFinset_of_prod hv₂_iff.1 hv₂_iff.2.1 hv₂_iff.2.2 i
    have hgcd_ne : ∀ p : Fin r × Fin r, Nat.gcd (v₁ p.1) (v₂ p.2) ≠ 0 := fun p ↦
      Nat.gcd_ne_zero_left (Nat.mem_sqfreeCoprimeFinset_iff.mp (hv₁_pi p.1)).2.2.1.ne_zero
    have hrhs_flt :
        (∑ M ∈ selbergMatFinset r W R,
          (∏ p : Fin r × Fin r, matEntryWt diagWt p (M p)) *
            (if ∀ i₁, matRowProd M i₁ ∣ v₁ i₁ then wt₁ v₁ / ∏ i, den (v₁ i) else 0) *
            (if ∀ i₂, matColProd M i₂ ∣ v₂ i₂ then wt₂ v₂ / ∏ i, den (v₂ i) else 0)) =
        (wt₁ v₁ / ∏ i, den (v₁ i)) * (wt₂ v₂ / ∏ i, den (v₂ i)) *
          ∑ M ∈ Fintype.piFinset (fun p : Fin r × Fin r ↦ (Nat.gcd (v₁ p.1) (v₂ p.2)).divisors),
            ∏ p : Fin r × Fin r, matEntryWt diagWt p (M p) := by
      have hc : ∀ M ∈ selbergMatFinset r W R,
          (∏ p : Fin r × Fin r, matEntryWt diagWt p (M p)) *
            (if ∀ i₁, matRowProd M i₁ ∣ v₁ i₁ then wt₁ v₁ / ∏ i, den (v₁ i) else 0) *
            (if ∀ i₂, matColProd M i₂ ∣ v₂ i₂ then wt₂ v₂ / ∏ i, den (v₂ i) else 0) =
          if (∀ i₁, matRowProd M i₁ ∣ v₁ i₁) ∧ (∀ i₂, matColProd M i₂ ∣ v₂ i₂) then
            ((wt₁ v₁ / ∏ i, den (v₁ i)) * (wt₂ v₂ / ∏ i, den (v₂ i))) *
              ∏ p : Fin r × Fin r, matEntryWt diagWt p (M p)
          else 0 := fun M _ ↦ by
        by_cases h1 : ∀ i₁, matRowProd M i₁ ∣ v₁ i₁ <;>
          by_cases h2 : ∀ i₂, matColProd M i₂ ∣ v₂ i₂ <;> simp [h1, h2]; ring
      rw [Finset.sum_congr rfl hc, ← Finset.sum_filter, ← Finset.mul_sum]
      congr 1
      have hset : (selbergMatFinset r W R).filter
          (fun M ↦ (∀ i₁, matRowProd M i₁ ∣ v₁ i₁) ∧ (∀ i₂, matColProd M i₂ ∣ v₂ i₂)) =
          Fintype.piFinset (fun p : Fin r × Fin r ↦ (Nat.gcd (v₁ p.1) (v₂ p.2)).divisors) := by
        ext M
        rw [Finset.mem_filter, mem_selbergMatFinset_and_row_col_dvd_iff hv₁ hv₂ M,
          Fintype.mem_piFinset]
        exact forall_congr' fun p ↦ (Nat.mem_divisors.trans (and_iff_left (hgcd_ne p))).symm
      rw [hset]
    rw [hrhs_flt,
      ← Finset.prod_univ_sum (t := fun p : Fin r × Fin r ↦ (Nat.gcd (v₁ p.1) (v₂ p.2)).divisors)
          (f := fun (p : Fin r × Fin r) (m : ℕ) ↦ matEntryWt diagWt p m),
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun p : Fin r × Fin r ↦ p.1 = p.2)]
    have hdiag :
        (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r ↦ p.1 = p.2),
          ∑ m ∈ (Nat.gcd (v₁ p.1) (v₂ p.2)).divisors, matEntryWt diagWt p m) =
        ∏ i : Fin r, ∑ u ∈ (Nat.gcd (v₁ i) (v₂ i)).divisors, diagWt u := by
      symm
      exact Finset.prod_nbij' (fun i ↦ (i, i)) Prod.fst
        (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ rfl)
        (fun p hp ↦ Prod.ext rfl (Finset.mem_filter.mp hp).2) (fun _ _ ↦ by simp [matEntryWt])
    have hoff :
        (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r ↦ ¬ p.1 = p.2),
          ∑ m ∈ (Nat.gcd (v₁ p.1) (v₂ p.2)).divisors, matEntryWt diagWt p m) =
        if ∀ i₁ i₂ : Fin r, i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂) then 1 else 0 := by
      have ht : ∀ p ∈ Finset.univ.filter (fun p : Fin r × Fin r ↦ ¬ p.1 = p.2),
          (∑ m ∈ (Nat.gcd (v₁ p.1) (v₂ p.2)).divisors, matEntryWt diagWt p m) =
            if (v₁ p.1).Coprime (v₂ p.2) then 1 else 0 := fun p hp ↦ by
        have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
        simp only [matEntryWt, hne, ↓reduceIte]; exact sum_divisors_moebius _
      rw [Finset.prod_congr rfl ht]
      by_cases hcop : ∀ i₁ i₂ : Fin r, i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂)
      · rw [ite_of_true hcop]
        exact Finset.prod_eq_one fun p hp ↦ ite_of_true (hcop p.1 p.2 (Finset.mem_filter.mp hp).2)
      · rw [ite_of_false hcop]; push Not at hcop
        rcases hcop with ⟨i₁, i₂, hne, hncop⟩
        exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ (i₁, i₂), hne⟩)
          (ite_of_false hncop)
    rw [hdiag, hoff]
    by_cases hcop : ∀ i₁ i₂ : Fin r, i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂)
    · rw [ite_of_true hcop, ite_of_true hcop, mul_one]
      have hlcm_prod : (∏ i : Fin r, lcmKer (v₁ i) (v₂ i)) =
          (∏ i : Fin r, (den (v₁ i))⁻¹) * (∏ i : Fin r, (den (v₂ i))⁻¹) *
            ∏ i : Fin r, ∑ u ∈ (Nat.gcd (v₁ i) (v₂ i)).divisors, diagWt u := by
        rw [Finset.prod_congr rfl (fun i _ ↦ hlcm (hv₁_pi i) (hv₂_pi i)),
          Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      rw [hlcm_prod, div_eq_mul_inv, div_eq_mul_inv, ← Finset.prod_inv_distrib,
        ← Finset.prod_inv_distrib]; ring
    · simp [hcop]
  have hsum1 : ∀ v₁ ∈ Nat.selbergSupportFinset r W R,
      (∑ v₂ ∈ Nat.selbergSupportFinset r W R,
        if ∀ i₁ i₂ : Fin r, i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂) then
          wt₁ v₁ * wt₂ v₂ * ∏ i : Fin r, lcmKer (v₁ i) (v₂ i) else 0) =
      ∑ M ∈ selbergMatFinset r W R,
        (∏ p : Fin r × Fin r, matEntryWt diagWt p (M p)) *
          (if ∀ i₁, matRowProd M i₁ ∣ v₁ i₁ then wt₁ v₁ / ∏ i, den (v₁ i) else 0) *
          (∑ v₂ ∈ Nat.selbergSupportFinset r W R,
            if ∀ i₂, matColProd M i₂ ∣ v₂ i₂ then wt₂ v₂ / ∏ i, den (v₂ i) else 0) := by
    intro v₁ hv₁
    rw [Finset.sum_congr rfl (hpair v₁ hv₁), Finset.sum_comm]
    exact Finset.sum_congr rfl fun M _ ↦ (Finset.mul_sum _ _ _).symm
  rw [Finset.sum_congr rfl hsum1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum]

private def isDiagMat {r : ℕ} (M : Fin r × Fin r → ℕ) : Prop :=
  ∀ p : Fin r × Fin r, p.1 ≠ p.2 → M p = 1

private instance instDecidableIsDiagMat {r : ℕ} (M : Fin r × Fin r → ℕ) :
    Decidable (isDiagMat M) := by
  unfold isDiagMat; infer_instance

private def tupleToDiagMat {r : ℕ} (u : Fin r → ℕ) (p : Fin r × Fin r) : ℕ :=
  if p.1 = p.2 then u p.1 else 1

private lemma tupleToDiagMat_rowProd {r : ℕ} (u : Fin r → ℕ) (i : Fin r) :
    matRowProd (tupleToDiagMat u) i = u i := by
  unfold matRowProd tupleToDiagMat
  rw [Finset.prod_eq_single i (fun j _ hji ↦ ite_of_false hji.symm)
    (fun hi ↦ absurd (Finset.mem_univ i) hi), ite_of_true rfl]

private lemma tupleToDiagMat_colProd {r : ℕ} (u : Fin r → ℕ) (i : Fin r) :
    matColProd (tupleToDiagMat u) i = u i := by
  unfold matColProd tupleToDiagMat
  rw [Finset.prod_eq_single i (fun j _ hji ↦ ite_of_false hji)
    (fun hi ↦ absurd (Finset.mem_univ i) hi), ite_of_true rfl]

private lemma tupleToDiagMat_prod_entryWt {r : ℕ} (diagWt : ℕ → ℝ) (u : Fin r → ℕ) :
    (∏ p : Fin r × Fin r, matEntryWt diagWt p (tupleToDiagMat u p)) =
      ∏ i : Fin r, diagWt (u i) := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun p : Fin r × Fin r ↦ p.1 = p.2)]
  have hoff : (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r ↦ ¬ p.1 = p.2),
      matEntryWt diagWt p (tupleToDiagMat u p)) = 1 :=
    Finset.prod_eq_one fun p hp ↦ by simp [matEntryWt, tupleToDiagMat, (Finset.mem_filter.mp hp).2]
  rw [hoff, mul_one]; symm
  exact Finset.prod_nbij' (fun i ↦ (i, i)) Prod.fst
    (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ rfl)
    (fun p hp ↦ Prod.ext rfl (Finset.mem_filter.mp hp).2)
    (fun _ _ ↦ by simp [matEntryWt, tupleToDiagMat])

private lemma sum_diag_selbergMatFinset {r W R : ℕ} (hR : 1 ≤ R)
    (term : (Fin r × Fin r → ℕ) → ℝ) :
    (∑ M ∈ (selbergMatFinset r W R).filter isDiagMat, term M) =
      ∑ u ∈ (Fintype.piFinset (fun _ : Fin r ↦ Nat.sqfreeCoprimeFinset W R)).filter
        (fun u ↦ Squarefree (∏ i, u i)), term (tupleToDiagMat u) := by
  have hprod_diag : ∀ u : Fin r → ℕ,
      (∏ p : Fin r × Fin r, tupleToDiagMat u p) = ∏ i : Fin r, u i := fun u ↦ by
    rw [Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun i _ ↦ tupleToDiagMat_rowProd u i
  have hleft : ∀ M ∈ (selbergMatFinset r W R).filter isDiagMat,
      tupleToDiagMat (fun i ↦ M (i, i)) = M := by
    intro M hM
    have hdiag := (Finset.mem_filter.mp hM).2
    ext p
    by_cases hp : p.1 = p.2
    · rcases p with ⟨i, j⟩; dsimp at hp; subst hp; simp [tupleToDiagMat]
    · simp [tupleToDiagMat, hp, hdiag p hp]
  refine Finset.sum_nbij' (fun M i ↦ M (i, i)) tupleToDiagMat ?_ ?_ hleft
    (fun u _ ↦ by ext i; simp [tupleToDiagMat]) (fun M hM ↦ by rw [hleft M hM])
  · intro M hM
    have heq := hleft M hM
    rcases Finset.mem_filter.mp (Finset.mem_filter.mp hM).1 with ⟨hM_pi, hM_sq⟩
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    exact ⟨fun i ↦ Fintype.mem_piFinset.mp hM_pi (i, i), by rwa [← hprod_diag, heq]⟩
  · intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hu_pi, hu_sq⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun p ↦ ?_,
      by rwa [hprod_diag]⟩, fun p hp ↦ ite_of_false hp⟩
    by_cases hp : p.1 = p.2
    · rw [tupleToDiagMat, ite_of_true hp]; exact Fintype.mem_piFinset.mp hu_pi p.1
    · rw [tupleToDiagMat, ite_of_false hp]; exact Nat.one_mem_sqfreeCoprimeFinset hR

private lemma card_diag_fin_prod (r : ℕ) :
    (Finset.univ.filter (fun p : Fin r × Fin r ↦ p.1 = p.2)).card = r := by
  refine (Finset.card_nbij' Prod.fst (fun i ↦ (i, i))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    (fun p hp ↦ Prod.ext rfl (Finset.mem_filter.mp hp).2) (fun _ _ ↦ rfl)).trans ?_
  simp

private lemma sum_offDiag_selbergMatFinset_abs_le {r W R : ℕ}
    {term : (Fin r × Fin r → ℕ) → ℝ} {dMaj oMaj : ℕ → ℝ} {K D_bd O_bd E_bd : ℝ}
    (hK : 0 ≤ K) (hD_nn : 0 ≤ D_bd) (hO_one : 1 ≤ O_bd) (hE_nn : 0 ≤ E_bd)
    (hd_nn : ∀ s ∈ Nat.sqfreeCoprimeFinset W R, 0 ≤ dMaj s)
    (ho_nn : ∀ s ∈ Nat.sqfreeCoprimeFinset W R, 0 ≤ oMaj s)
    (hD : ∑ u ∈ Nat.sqfreeCoprimeFinset W R, dMaj u ≤ D_bd)
    (hO : ∑ s ∈ Nat.sqfreeCoprimeFinset W R, oMaj s ≤ O_bd)
    (hE : ∑ s ∈ (Nat.sqfreeCoprimeFinset W R).erase 1, oMaj s ≤ E_bd)
    (hterm : ∀ M ∈ selbergMatFinset r W R,
      |term M| ≤ K * ∏ p : Fin r × Fin r, if p.1 = p.2 then dMaj (M p) else oMaj (M p)) :
    (∑ M ∈ (selbergMatFinset r W R).filter (fun M ↦ ¬ isDiagMat M), |term M|) ≤
      ((r : ℝ) ^ 2) * K * E_bd * D_bd ^ r * O_bd ^ (r * r) := by
  classical
  set S := Nat.sqfreeCoprimeFinset W R
  let maj : (Fin r × Fin r → ℕ) → ℝ :=
    fun M ↦ K * ∏ p : Fin r × Fin r, if p.1 = p.2 then dMaj (M p) else oMaj (M p)
  let boxAt (p₀ : Fin r × Fin r) : Finset (Fin r × Fin r → ℕ) :=
    if p₀.1 ≠ p₀.2 then Fintype.piFinset (fun p ↦ if p = p₀ then S.erase 1 else S) else ∅
  have hsub : (selbergMatFinset r W R).filter (fun M ↦ ¬ isDiagMat M) ⊆
      Finset.univ.biUnion boxAt := by
    intro M hM
    rcases Finset.mem_filter.mp hM with ⟨hM_mem, hnot⟩
    have hM_pi := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hM_mem).1
    unfold isDiagMat at hnot; push Not at hnot
    rcases hnot with ⟨p₀, hp₀_ne, hMp₀⟩
    refine Finset.mem_biUnion.mpr ⟨p₀, Finset.mem_univ p₀, ?_⟩
    dsimp [boxAt]; rw [ite_of_true hp₀_ne, Fintype.mem_piFinset]
    intro p
    by_cases hp : p = p₀
    · subst hp; rw [ite_of_true rfl]; exact Finset.mem_erase.mpr ⟨hMp₀, hM_pi p⟩
    · rw [ite_of_false hp]; exact hM_pi p
  have hmaj_nn : ∀ p₀ ∈ (Finset.univ : Finset (Fin r × Fin r)), ∀ M ∈ boxAt p₀, 0 ≤ maj M := by
    intro p₀ _ M hM
    dsimp [boxAt] at hM
    by_cases hp₀ : p₀.1 ≠ p₀.2
    · rw [ite_of_true hp₀, Fintype.mem_piFinset] at hM
      refine mul_nonneg hK (Finset.prod_nonneg fun p _ ↦ ?_)
      have hMpS : M p ∈ S := by
        have hp_mem := hM p
        by_cases hp : p = p₀
        · subst hp; exact (Finset.mem_erase.mp (by simpa using hp_mem)).2
        · simpa [hp] using hp_mem
      by_cases hdiag : p.1 = p.2
      · rw [ite_of_true hdiag]; exact hd_nn _ hMpS
      · rw [ite_of_false hdiag]; exact ho_nn _ hMpS
    · simp [hp₀] at hM
  have hbox_le : ∀ p₀ ∈ (Finset.univ : Finset (Fin r × Fin r)),
      ∑ M ∈ boxAt p₀, maj M ≤ K * E_bd * D_bd ^ r * O_bd ^ (r * r) := by
    intro p₀ _
    dsimp [boxAt]
    by_cases hp₀ : p₀.1 ≠ p₀.2
    · rw [ite_of_true hp₀]
      dsimp [maj]
      rw [← Finset.mul_sum,
        ← Finset.prod_univ_sum (t := fun p : Fin r × Fin r ↦ if p = p₀ then S.erase 1 else S)
          (f := fun (p : Fin r × Fin r) (m : ℕ) ↦ if p.1 = p.2 then dMaj m else oMaj m),
        ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ p₀)]
      have hp₀_val : (∑ m ∈ (if p₀ = p₀ then S.erase 1 else S),
          if p₀.1 = p₀.2 then dMaj m else oMaj m) = ∑ m ∈ S.erase 1, oMaj m := by simp [hp₀]
      rw [hp₀_val]
      set Rest := (Finset.univ : Finset (Fin r × Fin r)).erase p₀
      rw [← Finset.prod_filter_mul_prod_filter_not Rest (fun p ↦ p.1 = p.2)]
      have hRest_diag :
          (∏ p ∈ Rest.filter (fun p ↦ p.1 = p.2),
            ∑ m ∈ (if p = p₀ then S.erase 1 else S),
              if p.1 = p.2 then dMaj m else oMaj m) = (∑ u ∈ S, dMaj u) ^ r := by
        have hflt : Rest.filter (fun p ↦ p.1 = p.2) =
            Finset.univ.filter (fun p : Fin r × Fin r ↦ p.1 = p.2) := by
          ext p; simp only [Rest, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
            and_true, true_and]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ hp₀ (heq ▸ h), h⟩⟩
        have hc : ∀ p ∈ Finset.univ.filter (fun p : Fin r × Fin r ↦ p.1 = p.2),
            (∑ m ∈ (if p = p₀ then S.erase 1 else S),
              if p.1 = p.2 then dMaj m else oMaj m) = ∑ u ∈ S, dMaj u := fun p hp ↦ by
          have heq : p.1 = p.2 := (Finset.mem_filter.mp hp).2
          have hne_p₀ : p ≠ p₀ := fun h ↦ hp₀ (by rw [← h]; exact heq)
          simp [heq, hne_p₀]
        rw [hflt, Finset.prod_congr rfl hc, Finset.prod_const, card_diag_fin_prod]
      have hRest_off :
          (∏ p ∈ Rest.filter (fun p ↦ ¬ p.1 = p.2),
            ∑ m ∈ (if p = p₀ then S.erase 1 else S),
              if p.1 = p.2 then dMaj m else oMaj m) ≤ O_bd ^ (r * r) := by
        have hc : ∀ p ∈ Rest.filter (fun p ↦ ¬ p.1 = p.2),
            (∑ m ∈ (if p = p₀ then S.erase 1 else S),
              if p.1 = p.2 then dMaj m else oMaj m) = ∑ s ∈ S, oMaj s := fun p hp ↦ by
          have hne1 : p ≠ p₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).1
          have hne2 : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
          simp [hne1, hne2]
        rw [Finset.prod_congr rfl hc, Finset.prod_const]
        exact (pow_le_pow_left₀ (Finset.sum_nonneg ho_nn) hO _).trans
          (pow_le_pow_right₀ hO_one ((Finset.card_le_univ _).trans_eq (by simp)))
      rw [hRest_diag]
      have hD_pow : (∑ u ∈ S, dMaj u) ^ r ≤ D_bd ^ r :=
        pow_le_pow_left₀ (Finset.sum_nonneg hd_nn) hD r
      have hprod_le : (∑ u ∈ S, dMaj u) ^ r *
          (∏ p ∈ Rest.filter (fun p ↦ ¬ p.1 = p.2),
            ∑ m ∈ (if p = p₀ then S.erase 1 else S),
              if p.1 = p.2 then dMaj m else oMaj m) *
          (∑ m ∈ S.erase 1, oMaj m) ≤ D_bd ^ r * O_bd ^ (r * r) * E_bd :=
        mul_le_mul (mul_le_mul hD_pow hRest_off
          (Finset.prod_nonneg fun p hp ↦ Finset.sum_nonneg fun m hm ↦ by
            have hne1 : p ≠ p₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).1
            have hne2 : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
            rw [ite_of_false hne1] at hm; rw [ite_of_false hne2]; exact ho_nn m hm)
          (pow_nonneg hD_nn r)) hE
          (Finset.sum_nonneg fun m hm ↦ ho_nn m (Finset.mem_of_mem_erase hm))
          (mul_nonneg (pow_nonneg hD_nn r) (pow_nonneg (zero_le_one.trans hO_one) _))
      calc K * _ ≤ K * (D_bd ^ r * O_bd ^ (r * r) * E_bd) :=
            mul_le_mul_of_nonneg_left hprod_le hK
        _ = K * E_bd * D_bd ^ r * O_bd ^ (r * r) := by ring
    · rw [ite_of_false hp₀, Finset.sum_empty]
      exact mul_nonneg (mul_nonneg (mul_nonneg hK hE_nn) (pow_nonneg hD_nn r))
        (pow_nonneg (zero_le_one.trans hO_one) _)
  calc ∑ M ∈ (selbergMatFinset r W R).filter (fun M ↦ ¬ isDiagMat M), |term M|
      ≤ ∑ M ∈ (selbergMatFinset r W R).filter (fun M ↦ ¬ isDiagMat M), maj M :=
        Finset.sum_le_sum fun M hM ↦ hterm M (Finset.mem_filter.mp hM).1
    _ ≤ ∑ M ∈ Finset.univ.biUnion boxAt, maj M :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun M hM _ ↦ by
          rcases Finset.mem_biUnion.mp hM with ⟨p₀, hp₀, hMb⟩
          exact hmaj_nn p₀ hp₀ M hMb
    _ ≤ ∑ p₀ : Fin r × Fin r, ∑ M ∈ boxAt p₀, maj M :=
        sum_biUnion_le_sum_of_nonneg Finset.univ boxAt hmaj_nn
    _ ≤ ∑ _p₀ : Fin r × Fin r, (K * E_bd * D_bd ^ r * O_bd ^ (r * r)) := Finset.sum_le_sum hbox_le
    _ = ((r : ℝ) ^ 2) * K * E_bd * D_bd ^ r * O_bd ^ (r * r) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

private lemma mat_row_col_totient_eq {r W R : ℕ} {M : Fin r × Fin r → ℕ}
    (hM : M ∈ selbergMatFinset r W R) :
    (∀ i₁ : Fin r, (matRowProd M i₁).totient = ∏ i₂ : Fin r, (M (i₁, i₂)).totient) ∧
      (∀ i₂ : Fin r, (matColProd M i₂).totient = ∏ i₁ : Fin r, (M (i₁, i₂)).totient) := by
  have hM_pair := pairwise_coprime_of_squarefree_prod (Finset.mem_filter.mp hM).2
  exact ⟨fun i₁ ↦ totient_finset_prod_of_pairwise_coprime Finset.univ (fun i₂ ↦ M (i₁, i₂))
      (fun j₁ _ j₂ _ hne ↦ @hM_pair (i₁, j₁) (i₁, j₂) (fun h ↦ hne (congr_arg Prod.snd h))),
    fun i₂ ↦ totient_finset_prod_of_pairwise_coprime Finset.univ (fun i₁ ↦ M (i₁, i₂))
      (fun j₁ _ j₂ _ hne ↦ @hM_pair (j₁, i₂) (j₂, i₂) (fun h ↦ hne (congr_arg Prod.fst h)))⟩

private lemma mat_row_col_pos {r W R : ℕ} {M : Fin r × Fin r → ℕ}
    (hM : M ∈ selbergMatFinset r W R) :
    (∀ i₁ : Fin r, 1 ≤ matRowProd M i₁) ∧ (∀ i₂ : Fin r, 1 ≤ matColProd M i₂) := by
  have hM_pi := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hM).1
  exact ⟨fun i₁ ↦ Nat.succ_le_of_lt (Finset.prod_pos fun i₂ _ ↦
      (Nat.mem_sqfreeCoprimeFinset_iff.mp (hM_pi (i₁, i₂))).1),
    fun i₂ ↦ Nat.succ_le_of_lt (Finset.prod_pos fun i₁ _ ↦
      (Nat.mem_sqfreeCoprimeFinset_iff.mp (hM_pi (i₁, i₂))).1)⟩

/-- Two-sided signed diagonalization of the $k$-dimensional cross-coprime $S_1$ Selberg quadratic
form under $|y(r)| \le M$. -/
theorem abs_selbergS1QuadForm_sub_diag_le (k : ℕ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ {B₀ W R : ℕ}, 9 ≤ B₀ → 2 ≤ W → 1 ≤ R →
        (∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W) →
        ∀ {y : (Fin k → ℕ) → ℝ} {M : ℝ}, 0 ≤ M →
          (∀ r, y r ≠ 0 → (∏ i, r i) < R ∧ Squarefree (∏ i, r i) ∧ (∏ i, r i).Coprime W) →
          (∀ r, |y r| ≤ M) →
          |(∑ v₁ ∈ Nat.selbergSupportFinset k W R,
              ∑ v₂ ∈ Nat.selbergSupportFinset k W R,
                if ∀ i₁ i₂ : Fin k, i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂) then
                  Nat.selbergTupleLambda W R y v₁ * Nat.selbergTupleLambda W R y v₂ /
                    ∏ i : Fin k, (Nat.lcm (v₁ i) (v₂ i) : ℝ)
                else 0) -
            (∑ u ∈ Fintype.piFinset (fun _ : Fin k ↦ Nat.sqfreeCoprimeFinset W R),
              (y u) ^ 2 / ∏ i : Fin k, ((u i).totient : ℝ))| ≤
            C₁ * M ^ 2 / ((B₀ : ℝ) - 1) * (Nat.sqfreeTotientSum W (R : ℝ)) ^ k := by
  refine ⟨2 * ((k : ℝ) ^ 2 + 1) * (3 : ℝ) ^ (k * k), by positivity,
    fun {B₀ W R} hB₀ _ hR hW_primes {y M} hM hy_supp hy_bd ↦ ?_⟩
  have h2W : 2 ∣ W := hW_primes 2 Nat.prime_two (by omega)
  have hB₀R : (9 : ℝ) ≤ B₀ := by exact_mod_cast hB₀
  let s1Term : (Fin k × Fin k → ℕ) → ℝ := fun Mat ↦
    (∏ p : Fin k × Fin k, matEntryWt (fun u ↦ (u.totient : ℝ)) p (Mat p)) *
      Nat.selbergS1LinearForm W R y (matRowProd Mat) *
      Nat.selbergS1LinearForm W R y (matColProd Mat)
  have hlhs_rw :
      (∑ v₁ ∈ Nat.selbergSupportFinset k W R,
        ∑ v₂ ∈ Nat.selbergSupportFinset k W R,
          if ∀ i₁ i₂ : Fin k, i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂) then
            Nat.selbergTupleLambda W R y v₁ * Nat.selbergTupleLambda W R y v₂ /
              ∏ i : Fin k, (Nat.lcm (v₁ i) (v₂ i) : ℝ)
          else 0) =
      ∑ Mat ∈ selbergMatFinset k W R, s1Term Mat := by
    have hdiv : ∀ v₁ v₂ : Fin k → ℕ,
        Nat.selbergTupleLambda W R y v₁ * Nat.selbergTupleLambda W R y v₂ /
          (∏ i : Fin k, (Nat.lcm (v₁ i) (v₂ i) : ℝ)) =
        Nat.selbergTupleLambda W R y v₁ * Nat.selbergTupleLambda W R y v₂ *
          ∏ i : Fin k, ((Nat.lcm (v₁ i) (v₂ i) : ℝ))⁻¹ := fun _ _ ↦ by
      rw [div_eq_mul_inv, Finset.prod_inv_distrib]
    simp_rw [hdiv]
    rw [selbergBilinForm_eq_sum_mat (r := k) (W := W) (R := R)
      (Nat.selbergTupleLambda W R y) (Nat.selbergTupleLambda W R y)
      (fun n ↦ (n : ℝ)) (fun a b ↦ ((Nat.lcm a b : ℕ) : ℝ)⁻¹) (fun u ↦ (u.totient : ℝ))
      (fun ha hb ↦ Nat.inv_lcm_eq_sum_dvd_gcd
        (Nat.mem_sqfreeCoprimeFinset_iff.mp ha).2.2.1.ne_zero
        (Nat.mem_sqfreeCoprimeFinset_iff.mp hb).2.2.1.ne_zero)]
    refine Finset.sum_congr rfl fun Mat _ ↦ ?_
    dsimp only [s1Term]; rw [Nat.selbergS1LinearForm_def, Nat.selbergS1LinearForm_def]
  rw [hlhs_rw, ← Finset.sum_filter_add_sum_filter_not (selbergMatFinset k W R) isDiagMat]
  have hdiag_eq :
      (∑ Mat ∈ (selbergMatFinset k W R).filter isDiagMat, s1Term Mat) =
        ∑ u ∈ Fintype.piFinset (fun _ : Fin k ↦ Nat.sqfreeCoprimeFinset W R),
          (y u) ^ 2 / ∏ i : Fin k, ((u i).totient : ℝ) := by
    rw [sum_diag_selbergMatFinset hR s1Term]
    have hcongr : ∀ u ∈ (Fintype.piFinset (fun _ : Fin k ↦ Nat.sqfreeCoprimeFinset W R)).filter
        (fun u ↦ Squarefree (∏ i, u i)),
        s1Term (tupleToDiagMat u) = (y u) ^ 2 / ∏ i : Fin k, ((u i).totient : ℝ) := by
      intro u hu
      have hu_pi := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu).1
      dsimp only [s1Term]
      rw [tupleToDiagMat_prod_entryWt,
        show matRowProd (tupleToDiagMat u) = u from funext (tupleToDiagMat_rowProd u),
        show matColProd (tupleToDiagMat u) = u from funext (tupleToDiagMat_colProd u),
        Nat.selbergS1LinearForm_eq hy_supp
          (fun i ↦ (Nat.mem_sqfreeCoprimeFinset_iff.mp (hu_pi i)).1)]
      have hprod_ne : (∏ i : Fin k, ((u i).totient : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr
          (Nat.totient_pos.mpr (Nat.mem_sqfreeCoprimeFinset_iff.mp (hu_pi i)).1).ne'
      have hmu_sq : (∏ i : Fin k, (μ (u i) : ℝ)) ^ 2 = 1 := by
        rw [← Finset.prod_pow]
        exact Finset.prod_eq_one fun i _ ↦ by
          rw [moebius_sq_real_eq_ite,
            ite_of_true (Nat.mem_sqfreeCoprimeFinset_iff.mp (hu_pi i)).2.2.1]
      rw [Finset.prod_div_distrib]
      calc (∏ i : Fin k, ((u i).totient : ℝ)) *
            (((∏ i, (μ (u i) : ℝ)) / ∏ i, ((u i).totient : ℝ)) * y u) *
            (((∏ i, (μ (u i) : ℝ)) / ∏ i, ((u i).totient : ℝ)) * y u)
          = ((∏ i : Fin k, (μ (u i) : ℝ)) ^ 2 * (y u) ^ 2) *
              ((∏ i, ((u i).totient : ℝ)) / (∏ i, ((u i).totient : ℝ)) ^ 2) := by ring
        _ = (y u) ^ 2 / ∏ i : Fin k, ((u i).totient : ℝ) := by
            rw [hmu_sq, one_mul]; field_simp [hprod_ne]
    rw [Finset.sum_congr rfl hcongr]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun u hu hnot ↦ ?_
    have hnsq : ¬ Squarefree (∏ i, u i) := fun hsq ↦ hnot (Finset.mem_filter.mpr ⟨hu, hsq⟩)
    have hy0 : y u = 0 := by by_contra hne; exact hnsq (hy_supp u hne).2.1
    simp [hy0]
  rw [hdiag_eq, add_sub_cancel_left]
  have hterm_bd : ∀ Mat ∈ selbergMatFinset k W R,
      |s1Term Mat| ≤ M ^ 2 * ∏ p : Fin k × Fin k,
        if p.1 = p.2 then ((Mat p).totient : ℝ)⁻¹ else (((Mat p).totient : ℝ)⁻¹) ^ 2 := by
    intro Mat hMat
    obtain ⟨hrow_tot, hcol_tot⟩ := mat_row_col_totient_eq hMat
    obtain ⟨hrow_pos, hcol_pos⟩ := mat_row_col_pos hMat
    dsimp only [s1Term]
    rw [Nat.selbergS1LinearForm_eq hy_supp hrow_pos, Nat.selbergS1LinearForm_eq hy_supp hcol_pos,
      abs_mul, abs_mul, abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod, Finset.abs_prod]
    have hmu_le : ∀ a : Fin k → ℕ, (∏ i : Fin k, |(μ (a i) : ℝ) / ((a i).totient : ℝ)|) ≤
        ∏ i : Fin k, ((a i).totient : ℝ)⁻¹ := fun a ↦
      Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ by
        rw [abs_div, abs_of_nonneg (a := ((a i).totient : ℝ)) (Nat.cast_nonneg _),
          div_eq_mul_inv]
        have hm1 : |(μ (a i) : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        exact (mul_le_mul_of_nonneg_right hm1 (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq
          (one_mul _)
    have hrow_inv : (∏ i₁ : Fin k, ((matRowProd Mat i₁).totient : ℝ)⁻¹) =
        ∏ p : Fin k × Fin k, ((Mat p).totient : ℝ)⁻¹ := by
      simp_rw [hrow_tot, Nat.cast_prod, Finset.prod_inv_distrib]; rw [Fintype.prod_prod_type]
    have hcol_inv : (∏ i₂ : Fin k, ((matColProd Mat i₂).totient : ℝ)⁻¹) =
        ∏ p : Fin k × Fin k, ((Mat p).totient : ℝ)⁻¹ := by
      simp_rw [hcol_tot, Nat.cast_prod, Finset.prod_inv_distrib]; rw [Fintype.prod_prod_type_right]
    have h1 := mul_le_mul (hmu_le (matRowProd Mat)) (hy_bd (matRowProd Mat)) (abs_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _))
    have h2 := mul_le_mul (hmu_le (matColProd Mat)) (hy_bd (matColProd Mat)) (abs_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _))
    rw [hrow_inv] at h1; rw [hcol_inv] at h2
    calc _ ≤ (∏ p : Fin k × Fin k, |matEntryWt (fun u ↦ (u.totient : ℝ)) p (Mat p)|) *
            ((∏ p : Fin k × Fin k, ((Mat p).totient : ℝ)⁻¹) * M) *
            ((∏ p : Fin k × Fin k, ((Mat p).totient : ℝ)⁻¹) * M) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _))
            h2 (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (abs_nonneg _))
            (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
              (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) hM))
      _ = M ^ 2 * ∏ p : Fin k × Fin k,
            |matEntryWt (fun u ↦ (u.totient : ℝ)) p (Mat p)| *
              (((Mat p).totient : ℝ)⁻¹ * ((Mat p).totient : ℝ)⁻¹) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]; ring
      _ ≤ M ^ 2 * ∏ p : Fin k × Fin k,
            if p.1 = p.2 then ((Mat p).totient : ℝ)⁻¹ else (((Mat p).totient : ℝ)⁻¹) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
            fun p _ ↦ ?_) (sq_nonneg M)
          by_cases hp : p.1 = p.2
          · simp only [matEntryWt, hp, ↓reduceIte]
            rw [abs_of_nonneg (a := ((Mat p).totient : ℝ)) (Nat.cast_nonneg _)]
            have htot_ne : ((Mat p).totient : ℝ) ≠ 0 := by
              have hMp := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hMat).1 p
              exact Nat.cast_ne_zero.mpr
                (Nat.totient_pos.mpr (Nat.mem_sqfreeCoprimeFinset_iff.mp hMp).1).ne'
            rw [← mul_assoc, mul_inv_cancel₀ htot_ne, one_mul]
          · simp only [matEntryWt, hp, ↓reduceIte]
            have hm1 : |(μ (Mat p) : ℝ)| ≤ 1 := by
              exact_mod_cast ArithmeticFunction.abs_moebius_le_one
            rw [sq]
            exact (mul_le_mul_of_nonneg_right hm1 (by positivity)).trans_eq (one_mul _)
  have hG_eq : ∑ u ∈ Nat.sqfreeCoprimeFinset W R, ((u.totient : ℝ)⁻¹) =
      Nat.sqfreeTotientSum W (R : ℝ) := by rw [Nat.sqfreeTotientSum_def, Nat.floor_natCast]
  calc |∑ Mat ∈ (selbergMatFinset k W R).filter (fun Mat ↦ ¬ isDiagMat Mat), s1Term Mat|
      ≤ ∑ Mat ∈ (selbergMatFinset k W R).filter (fun Mat ↦ ¬ isDiagMat Mat), |s1Term Mat| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ((k : ℝ) ^ 2) * M ^ 2 * (2 / ((B₀ : ℝ) - 1)) *
          (Nat.sqfreeTotientSum W (R : ℝ)) ^ k * (3 : ℝ) ^ (k * k) :=
        sum_offDiag_selbergMatFinset_abs_le (sq_nonneg M) (Nat.sqfreeTotientSum_nonneg W _)
          (by norm_num) (div_nonneg (by norm_num) (by linarith))
          (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) (fun _ _ ↦ sq_nonneg _)
          hG_eq.le (Nat.sum_sqfreeCoprimeFinset_inv_totient_sq_le h2W)
          (Nat.sum_sqfreeCoprimeFinset_erase_one_inv_totient_sq_le (by omega) hW_primes) hterm_bd
    _ ≤ (2 * ((k : ℝ) ^ 2 + 1) * (3 : ℝ) ^ (k * k)) * M ^ 2 / ((B₀ : ℝ) - 1) *
          (Nat.sqfreeTotientSum W (R : ℝ)) ^ k := by
        have hfac : 0 ≤ 2 * M ^ 2 / ((B₀ : ℝ) - 1) * (Nat.sqfreeTotientSum W (R : ℝ)) ^ k *
            (3 : ℝ) ^ (k * k) := by
          have : 0 < (B₀ : ℝ) - 1 := by linarith
          have := Nat.sqfreeTotientSum_nonneg W (R : ℝ)
          positivity
        have hle := mul_le_mul_of_nonneg_right (show (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 + 1 by linarith) hfac
        calc _ = (k : ℝ) ^ 2 * (2 * M ^ 2 / ((B₀ : ℝ) - 1) *
                  (Nat.sqfreeTotientSum W (R : ℝ)) ^ k * (3 : ℝ) ^ (k * k)) := by ring
          _ ≤ ((k : ℝ) ^ 2 + 1) * (2 * M ^ 2 / ((B₀ : ℝ) - 1) *
                  (Nat.sqfreeTotientSum W (R : ℝ)) ^ k * (3 : ℝ) ^ (k * k)) := hle
          _ = _ := by ring

/-! ### 5. Two-sided diagonal weight comparison for $S_2$ -/

private lemma totientShiftTwo_weight_sub_inv_totient_le {u : ℕ} (hu : Squarefree u)
    (hu2 : u.Coprime 2) :
    (Nat.totientShiftTwo u : ℝ) * (u : ℝ) ^ 2 / (u.totient : ℝ) ^ 4 - (u.totient : ℝ)⁻¹ ≤
      ∑ q ∈ u.divisors.erase 1, (q.totient : ℝ)⁻¹ * (u.totient : ℝ)⁻¹ := by
  have hu_pos : 0 < u := Nat.pos_of_ne_zero hu.ne_zero
  have hu_tot_ne : (u.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hu_pos).ne'
  have hprod_eq :
      (Nat.totientShiftTwo u : ℝ) * (u : ℝ) ^ 2 / (u.totient : ℝ) ^ 4 =
        (u.totient : ℝ)⁻¹ * ∏ p ∈ u.primeFactors,
          (1 + (((p : ℝ) ^ 2 - 3 * (p : ℝ) + 1) / ((p - 1 : ℕ) : ℝ) ^ 3)) := by
    have hu_eq : (u : ℝ) = ∏ p ∈ u.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hu]
    have htot_eq : (u.totient : ℝ) = ∏ p ∈ u.primeFactors, ((p - 1 : ℕ) : ℝ) := by
      rw [totient_eq_prod_primeFactors_of_squarefree hu, Nat.cast_prod]
    have hst_eq : (Nat.totientShiftTwo u : ℝ) = ∏ p ∈ u.primeFactors, ((p - 2 : ℕ) : ℝ) := by
      rw [Nat.totientShiftTwo_def, Nat.cast_prod]
    rw [hst_eq, hu_eq, htot_eq, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib,
      ← Finset.prod_div_distrib, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp3 : 3 ≤ p := by
      have hp2 : p ≠ 2 := fun h ↦ by
        have hdvd := Nat.dvd_of_mem_primeFactors hp
        rw [h] at hdvd
        exact Nat.prime_two.not_dvd_one (hu2.symm.dvd_of_dvd_mul_left (by simpa using hdvd))
      have := hpp.two_le; omega
    have hp1_ne : ((p - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcast2 : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    have hcast1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [hcast2]
    field_simp [hp1_ne]
    rw [hcast1]; ring
  have hprod_le :
      (∏ p ∈ u.primeFactors,
        (1 + (((p : ℝ) ^ 2 - 3 * (p : ℝ) + 1) / ((p - 1 : ℕ) : ℝ) ^ 3))) ≤
      ∏ p ∈ u.primeFactors, (1 + ((p - 1 : ℕ) : ℝ)⁻¹) := by
    refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) fun p hp ↦ ?_
    · have hpp := Nat.prime_of_mem_primeFactors hp
      have hp3 : 3 ≤ p := by
        have hp2 : p ≠ 2 := fun h ↦ by
          have hdvd := Nat.dvd_of_mem_primeFactors hp
          rw [h] at hdvd
          exact Nat.prime_two.not_dvd_one (hu2.symm.dvd_of_dvd_mul_left (by simpa using hdvd))
        have := hpp.two_le; omega
      have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
      have hnum : 0 ≤ (p : ℝ) ^ 2 - 3 * (p : ℝ) + 1 := by nlinarith
      positivity
    · have hpp := Nat.prime_of_mem_primeFactors hp
      have hp3 : 3 ≤ p := by
        have hp2 : p ≠ 2 := fun h ↦ by
          have hdvd := Nat.dvd_of_mem_primeFactors hp
          rw [h] at hdvd
          exact Nat.prime_two.not_dvd_one (hu2.symm.dvd_of_dvd_mul_left (by simpa using hdvd))
        have := hpp.two_le; omega
      have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hcast1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
      have hle : ((p : ℝ) ^ 2 - 3 * (p : ℝ) + 1) / ((p - 1 : ℕ) : ℝ) ^ 3 ≤
          ((p - 1 : ℕ) : ℝ)⁻¹ := by
        rw [div_le_iff₀ (pow_pos hp1_pos 3), inv_mul_eq_div,
          show ((p - 1 : ℕ) : ℝ) ^ 3 / ((p - 1 : ℕ) : ℝ) = ((p - 1 : ℕ) : ℝ) ^ 2 by
            field_simp [hp1_pos.ne']]
        rw [hcast1]; nlinarith
      linarith
  have hprod_div : (∏ p ∈ u.primeFactors, (1 + ((p - 1 : ℕ) : ℝ)⁻¹)) =
      ∑ q ∈ u.divisors, (q.totient : ℝ)⁻¹ := by
    rw [sum_divisors_eq_prod_one_add_of_squarefree (f := fun q ↦ (q.totient : ℝ)⁻¹)
      (by simp) (fun {a b} hab ↦ by rw [Nat.totient_mul hab, Nat.cast_mul, mul_inv]) hu]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [Nat.totient_prime (Nat.prime_of_mem_primeFactors hp)]
  have h1mem : 1 ∈ u.divisors := Nat.one_mem_divisors.mpr hu.ne_zero
  calc (Nat.totientShiftTwo u : ℝ) * (u : ℝ) ^ 2 / (u.totient : ℝ) ^ 4 - (u.totient : ℝ)⁻¹
      = (u.totient : ℝ)⁻¹ *
          ((∏ p ∈ u.primeFactors,
            (1 + (((p : ℝ) ^ 2 - 3 * (p : ℝ) + 1) / ((p - 1 : ℕ) : ℝ) ^ 3))) - 1) := by
        rw [hprod_eq]; ring
    _ ≤ (u.totient : ℝ)⁻¹ * ((∑ q ∈ u.divisors, (q.totient : ℝ)⁻¹) - 1) := by
        rw [← hprod_div]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right hprod_le 1) (by positivity)
    _ = (u.totient : ℝ)⁻¹ * ∑ q ∈ u.divisors.erase 1, (q.totient : ℝ)⁻¹ := by
        rw [← Finset.add_sum_erase u.divisors (fun q ↦ (q.totient : ℝ)⁻¹) h1mem]
        simp
    _ = ∑ q ∈ u.divisors.erase 1, (q.totient : ℝ)⁻¹ * (u.totient : ℝ)⁻¹ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma sum_sqfreeCoprimeFinset_totientShiftTwo_sub_le {B₀ W R : ℕ} (hB₀ : 3 ≤ B₀)
    (hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W) :
    (∑ u ∈ Nat.sqfreeCoprimeFinset W R,
        ((Nat.totientShiftTwo u : ℝ) * (u : ℝ) ^ 2 / (u.totient : ℝ) ^ 4 - (u.totient : ℝ)⁻¹)) ≤
      (2 / ((B₀ : ℝ) - 1)) * Nat.sqfreeTotientSum W (R : ℝ) := by
  have h2W : 2 ∣ W := hW_primes 2 Nat.prime_two (by omega)
  set S := Nat.sqfreeCoprimeFinset W R
  have hinj_le :
      (∑ u ∈ S, ∑ q ∈ u.divisors.erase 1, (q.totient : ℝ)⁻¹ * (u.totient : ℝ)⁻¹) ≤
      ∑ q ∈ S.erase 1, ∑ v ∈ S, ((q.totient : ℝ)⁻¹) ^ 2 * (v.totient : ℝ)⁻¹ := by
    rw [Finset.sum_sigma', ← Finset.sum_product']
    set T := S.sigma (fun u ↦ u.divisors.erase 1)
    let f : (Σ _u : ℕ, ℕ) → ℕ × ℕ := fun p ↦ (p.2, p.1 / p.2)
    have hf_inj : Set.InjOn f (T : Set (Σ _u : ℕ, ℕ)) := by
      rintro ⟨u₁, q₁⟩ h₁ ⟨u₂, q₂⟩ h₂ hfeq
      have hq1 : q₁ ∣ u₁ :=
        (Nat.mem_divisors.mp (Finset.mem_erase.mp (Finset.mem_sigma.mp h₁).2).2).1
      have hq2 : q₂ ∣ u₂ :=
        (Nat.mem_divisors.mp (Finset.mem_erase.mp (Finset.mem_sigma.mp h₂).2).2).1
      have h1 : q₁ = q₂ := congr_arg Prod.fst hfeq
      have h2 : u₁ / q₁ = u₂ / q₂ := congr_arg Prod.snd hfeq
      subst h1
      have hu : u₁ = u₂ := by rw [← Nat.mul_div_cancel' hq1, h2, Nat.mul_div_cancel' hq2]
      subst hu; rfl
    have hf_maps : T.image f ⊆ S.erase 1 ×ˢ S := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨⟨u, q⟩, huq, rfl⟩
      rcases Finset.mem_sigma.mp huq with ⟨huS, hq_er⟩
      rcases Finset.mem_erase.mp hq_er with ⟨hq1, hq_div⟩
      have hui := Nat.mem_sqfreeCoprimeFinset_iff.mp huS
      have hqu : q ∣ u := (Nat.mem_divisors.mp hq_div).1
      have hq_sq : Squarefree q := hui.2.2.1.squarefree_of_dvd hqu
      have hv_dvd : u / q ∣ u := Nat.div_dvd_of_dvd hqu
      have hv_sq : Squarefree (u / q) := hui.2.2.1.squarefree_of_dvd hv_dvd
      refine Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hq1, Nat.mem_sqfreeCoprimeFinset_iff.mpr
        ⟨Nat.pos_of_ne_zero hq_sq.ne_zero, (Nat.le_of_dvd hui.1 hqu).trans hui.2.1,
          hq_sq, hui.2.2.2.coprime_dvd_left hqu⟩⟩,
        Nat.mem_sqfreeCoprimeFinset_iff.mpr
          ⟨Nat.pos_of_ne_zero hv_sq.ne_zero, (Nat.div_le_self u q).trans hui.2.1,
            hv_sq, hui.2.2.2.coprime_dvd_left hv_dvd⟩⟩
    have hsum_eq :
        (∑ p ∈ T, (p.2.totient : ℝ)⁻¹ * (p.1.totient : ℝ)⁻¹) =
        ∑ x ∈ T.image f, ((x.1.totient : ℝ)⁻¹) ^ 2 * (x.2.totient : ℝ)⁻¹ := by
      rw [Finset.sum_image hf_inj]
      refine Finset.sum_congr rfl fun ⟨u, q⟩ huq ↦ ?_
      rcases Finset.mem_sigma.mp huq with ⟨huS, hq_er⟩
      have hui := Nat.mem_sqfreeCoprimeFinset_iff.mp huS
      have hqu : q ∣ u := (Nat.mem_divisors.mp (Finset.mem_erase.mp hq_er).2).1
      have hmul : q * (u / q) = u := Nat.mul_div_cancel' hqu
      have hsq_mul : Squarefree (q * (u / q)) := by rw [hmul]; exact hui.2.2.1
      have hcop : q.Coprime (u / q) := (Nat.squarefree_mul_iff.mp hsq_mul).1
      have htot : u.totient = q.totient * (u / q).totient := by
        conv_lhs => rw [← hmul]
        exact Nat.totient_mul hcop
      dsimp only [f]
      rw [htot, Nat.cast_mul, mul_inv, sq]; ring
    rw [hsum_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hf_maps fun _ _ _ ↦ by positivity
  calc ∑ u ∈ S, ((Nat.totientShiftTwo u : ℝ) * (u : ℝ) ^ 2 / (u.totient : ℝ) ^ 4 -
          (u.totient : ℝ)⁻¹)
      ≤ ∑ u ∈ S, ∑ q ∈ u.divisors.erase 1, (q.totient : ℝ)⁻¹ * (u.totient : ℝ)⁻¹ :=
        Finset.sum_le_sum fun u hu ↦ by
          have hui := Nat.mem_sqfreeCoprimeFinset_iff.mp hu
          exact totientShiftTwo_weight_sub_inv_totient_le hui.2.2.1
            (hui.2.2.2.coprime_dvd_right h2W)
    _ ≤ ∑ q ∈ S.erase 1, ∑ v ∈ S, ((q.totient : ℝ)⁻¹) ^ 2 * (v.totient : ℝ)⁻¹ := hinj_le
    _ = (∑ q ∈ S.erase 1, ((q.totient : ℝ)⁻¹) ^ 2) * (∑ v ∈ S, (v.totient : ℝ)⁻¹) := by
        simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]
    _ = (∑ q ∈ S.erase 1, ((q.totient : ℝ)⁻¹) ^ 2) * Nat.sqfreeTotientSum W (R : ℝ) := by
        rw [Nat.sqfreeTotientSum_def, Nat.floor_natCast]
    _ ≤ (2 / ((B₀ : ℝ) - 1)) * Nat.sqfreeTotientSum W (R : ℝ) :=
        mul_le_mul_of_nonneg_right
          (Nat.sum_sqfreeCoprimeFinset_erase_one_inv_totient_sq_le hB₀ hW_primes)
          (Nat.sqfreeTotientSum_nonneg W _)

private lemma sum_piFinset_erase_oneTuple_inv_totient_sq_le {d B₀ W R : ℕ}
    (hB₀ : 3 ≤ B₀) (h2W : 2 ∣ W) (hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W) :
    (∑ m' ∈ (Fintype.piFinset (fun _ : Fin d ↦ Nat.sqfreeCoprimeFinset W R)).erase (fun _ ↦ 1),
      ∏ i : Fin d, (((m' i).totient : ℝ)⁻¹) ^ 2) ≤
      (2 * (d : ℝ) * (3 : ℝ) ^ d) / ((B₀ : ℝ) - 1) := by
  classical
  set S := Nat.sqfreeCoprimeFinset W R
  let boxAt (i₀ : Fin d) : Finset (Fin d → ℕ) :=
    Fintype.piFinset (fun i ↦ if i = i₀ then S.erase 1 else S)
  have hsub : (Fintype.piFinset (fun _ : Fin d ↦ S)).erase (fun _ ↦ 1) ⊆
      Finset.univ.biUnion boxAt := by
    intro m' hm'
    rcases Finset.mem_erase.mp hm' with ⟨hne, hm_pi⟩
    have hex : ∃ i₀ : Fin d, m' i₀ ≠ 1 := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    refine Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ i₀, Fintype.mem_piFinset.mpr fun i ↦ ?_⟩
    by_cases hi : i = i₀
    · subst hi; rw [ite_of_true rfl]
      exact Finset.mem_erase.mpr ⟨hi₀, Fintype.mem_piFinset.mp hm_pi i⟩
    · rw [ite_of_false hi]; exact Fintype.mem_piFinset.mp hm_pi i
  have hbox_le : ∀ i₀ ∈ (Finset.univ : Finset (Fin d)),
      (∑ m' ∈ boxAt i₀, ∏ i : Fin d, (((m' i).totient : ℝ)⁻¹) ^ 2) ≤
        (2 / ((B₀ : ℝ) - 1)) * (3 : ℝ) ^ d := by
    intro i₀ _
    dsimp [boxAt]
    rw [← Finset.prod_univ_sum (t := fun i : Fin d ↦ if i = i₀ then S.erase 1 else S)
          (f := fun (_ : Fin d) (s : ℕ) ↦ ((s.totient : ℝ)⁻¹) ^ 2),
      ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i₀)]
    simp only [↓reduceIte]
    have hrest : (∏ x ∈ Finset.univ.erase i₀,
        ∑ b ∈ (if x = i₀ then S.erase 1 else S), ((b.totient : ℝ)⁻¹) ^ 2) ≤ (3 : ℝ) ^ d := by
      have hc : ∀ x ∈ (Finset.univ : Finset (Fin d)).erase i₀,
          (∑ b ∈ (if x = i₀ then S.erase 1 else S), ((b.totient : ℝ)⁻¹) ^ 2) =
            ∑ b ∈ S, ((b.totient : ℝ)⁻¹) ^ 2 := fun x hx ↦ by simp [(Finset.mem_erase.mp hx).1]
      rw [Finset.prod_congr rfl hc, Finset.prod_const]
      exact (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Nat.sum_sqfreeCoprimeFinset_inv_totient_sq_le h2W) _).trans
        (pow_le_pow_right₀ (by norm_num) ((Finset.card_le_univ _).trans_eq (by simp)))
    calc (∏ x ∈ Finset.univ.erase i₀, _) * (∑ b ∈ S.erase 1, ((b.totient : ℝ)⁻¹) ^ 2)
        ≤ (3 : ℝ) ^ d * (2 / ((B₀ : ℝ) - 1)) :=
          mul_le_mul hrest
            (Nat.sum_sqfreeCoprimeFinset_erase_one_inv_totient_sq_le (N := R) hB₀ hW_primes)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (pow_nonneg (by norm_num) d)
      _ = (2 / ((B₀ : ℝ) - 1)) * (3 : ℝ) ^ d := mul_comm _ _
  calc ∑ m' ∈ (Fintype.piFinset (fun _ : Fin d ↦ S)).erase (fun _ ↦ 1),
        ∏ i : Fin d, (((m' i).totient : ℝ)⁻¹) ^ 2
      ≤ ∑ m' ∈ Finset.univ.biUnion boxAt, ∏ i : Fin d, (((m' i).totient : ℝ)⁻¹) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
          Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
    _ ≤ ∑ i₀ : Fin d, ∑ m' ∈ boxAt i₀, ∏ i : Fin d, (((m' i).totient : ℝ)⁻¹) ^ 2 :=
        sum_biUnion_le_sum_of_nonneg Finset.univ boxAt
          (fun _ _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
    _ ≤ ∑ _i₀ : Fin d, ((2 / ((B₀ : ℝ) - 1)) * (3 : ℝ) ^ d) := Finset.sum_le_sum hbox_le
    _ = (2 * (d : ℝ) * (3 : ℝ) ^ d) / ((B₀ : ℝ) - 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma abs_sum_insertNth_div_totient_le {d W R : ℕ} {y : (Fin (d + 1) → ℕ) → ℝ} {M : ℝ}
    (_hM : 0 ≤ M) (hy_bd : ∀ r, |y r| ≤ M) (j : Fin (d + 1)) (v : Fin d → ℕ) :
    |∑ r₀ ∈ Nat.sqfreeCoprimeFinset W R, y (j.insertNth r₀ v) / (r₀.totient : ℝ)| ≤
      M * Nat.sqfreeTotientSum W (R : ℝ) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Nat.sqfreeTotientSum_def, Nat.floor_natCast, Finset.mul_sum]
  refine Finset.sum_le_sum fun r₀ _ ↦ ?_
  rw [abs_div, abs_of_nonneg (a := (r₀.totient : ℝ)) (Nat.cast_nonneg _), div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (hy_bd _) (inv_nonneg.mpr (Nat.cast_nonneg _))

private lemma abs_selbergS2LinearForm_le_nonsymm {d W R : ℕ} (h2W : 2 ∣ W)
    {y : (Fin (d + 1) → ℕ) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hy_supp : ∀ r, y r ≠ 0 → (∏ i, r i) < R ∧ Squarefree (∏ i, r i) ∧ (∏ i, r i).Coprime W)
    (hy_bd : ∀ r, |y r| ≤ M) (j : Fin (d + 1)) {a' : Fin d → ℕ} (ha'_pos : ∀ i, 1 ≤ a' i) :
    |Nat.selbergS2LinearForm W R y j a'| ≤
      ((3 : ℝ) ^ d * M * Nat.sqfreeTotientSum W (R : ℝ)) *
        ∏ i : Fin d, (a' i : ℝ) / ((a' i).totient : ℝ) ^ 2 := by
  rw [selbergS2LinearForm_eq_nonsymm hy_supp j ha'_pos, abs_mul, Finset.abs_prod]
  have ha_le : (∏ i : Fin d, |(μ (a' i) : ℝ) * (a' i : ℝ) / ((a' i).totient : ℝ) ^ 2|) ≤
      ∏ i : Fin d, (a' i : ℝ) / ((a' i).totient : ℝ) ^ 2 :=
    Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ by
      rw [abs_div, abs_mul, abs_of_nonneg (a := (a' i : ℝ)) (Nat.cast_nonneg _),
        abs_of_nonneg (a := ((a' i).totient : ℝ) ^ 2) (sq_nonneg _)]
      have hm1 : |(μ (a' i) : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      exact div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_right hm1 (Nat.cast_nonneg _)).trans_eq (one_mul _)) (sq_nonneg _)
  have hm_le :
      |∑ m' ∈ Fintype.piFinset (fun _ : Fin d ↦ Nat.sqfreeCoprimeFinset W R),
        (∏ i : Fin d, (μ (m' i) : ℝ) / ((m' i).totient : ℝ) ^ 2) *
          ∑ r₀ ∈ Nat.sqfreeCoprimeFinset W R,
            y (j.insertNth r₀ (fun i ↦ a' i * m' i)) / (r₀.totient : ℝ)| ≤
      (3 : ℝ) ^ d * M * Nat.sqfreeTotientSum W (R : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have ht : ∀ m' ∈ Fintype.piFinset (fun _ : Fin d ↦ Nat.sqfreeCoprimeFinset W R),
        |(∏ i : Fin d, (μ (m' i) : ℝ) / ((m' i).totient : ℝ) ^ 2) *
          ∑ r₀ ∈ Nat.sqfreeCoprimeFinset W R,
            y (j.insertNth r₀ (fun i ↦ a' i * m' i)) / (r₀.totient : ℝ)| ≤
        (∏ i : Fin d, (((m' i).totient : ℝ)⁻¹) ^ 2) * (M * Nat.sqfreeTotientSum W (R : ℝ)) := by
      intro m' _
      rw [abs_mul, Finset.abs_prod]
      have hp_le : (∏ i : Fin d, |(μ (m' i) : ℝ) / ((m' i).totient : ℝ) ^ 2|) ≤
          ∏ i : Fin d, (((m' i).totient : ℝ)⁻¹) ^ 2 :=
        Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ by
          rw [abs_div, abs_of_nonneg (a := ((m' i).totient : ℝ) ^ 2) (sq_nonneg _),
            inv_pow, div_eq_mul_inv]
          have hm1 : |(μ (m' i) : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          exact (mul_le_mul_of_nonneg_right hm1 (inv_nonneg.mpr (sq_nonneg _))).trans_eq (one_mul _)
      exact mul_le_mul hp_le (abs_sum_insertNth_div_totient_le hM hy_bd j _) (abs_nonneg _)
        (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
    calc _ ≤ ∑ m' ∈ Fintype.piFinset (fun _ : Fin d ↦ Nat.sqfreeCoprimeFinset W R),
              (∏ i : Fin d, (((m' i).totient : ℝ)⁻¹) ^ 2) *
                (M * Nat.sqfreeTotientSum W (R : ℝ)) := Finset.sum_le_sum ht
      _ = (∑ s ∈ Nat.sqfreeCoprimeFinset W R, ((s.totient : ℝ)⁻¹) ^ 2) ^ d *
            (M * Nat.sqfreeTotientSum W (R : ℝ)) := by
          rw [← Finset.sum_mul,
            Finset.sum_prod_piFinset (Nat.sqfreeCoprimeFinset W R)
              (fun (_ : Fin d) (s : ℕ) ↦ ((s.totient : ℝ)⁻¹) ^ 2),
            Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ (3 : ℝ) ^ d * (M * Nat.sqfreeTotientSum W (R : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              (Nat.sum_sqfreeCoprimeFinset_inv_totient_sq_le h2W) d)
            (mul_nonneg hM (Nat.sqfreeTotientSum_nonneg W _))
      _ = (3 : ℝ) ^ d * M * Nat.sqfreeTotientSum W (R : ℝ) := by ring
  calc _ ≤ (∏ i : Fin d, (a' i : ℝ) / ((a' i).totient : ℝ) ^ 2) *
            ((3 : ℝ) ^ d * M * Nat.sqfreeTotientSum W (R : ℝ)) :=
        mul_le_mul ha_le hm_le (abs_nonneg _)
          (Finset.prod_nonneg fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    _ = ((3 : ℝ) ^ d * M * Nat.sqfreeTotientSum W (R : ℝ)) *
          ∏ i : Fin d, (a' i : ℝ) / ((a' i).totient : ℝ) ^ 2 := mul_comm _ _

/-- Two-sided signed bilinear diagonalization of the $d$-dimensional ($d \ge 1$) cross-coprime
$S_2$ Selberg form without symmetry assumptions. -/
theorem abs_selbergS2BilinForm_sub_diag_le {d : ℕ} (hd : 1 ≤ d) :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ {B₀ W R : ℕ}, 9 ≤ B₀ → 2 ≤ W → 1 ≤ R →
        (∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W) →
        ∀ {y₁ y₂ : (Fin (d + 1) → ℕ) → ℝ} {M₁ M₂ : ℝ}, 0 ≤ M₁ → 0 ≤ M₂ →
          (∀ r, y₁ r ≠ 0 → (∏ i, r i) < R ∧ Squarefree (∏ i, r i) ∧ (∏ i, r i).Coprime W) →
          (∀ r, y₂ r ≠ 0 → (∏ i, r i) < R ∧ Squarefree (∏ i, r i) ∧ (∏ i, r i).Coprime W) →
          (∀ r, |y₁ r| ≤ M₁) → (∀ r, |y₂ r| ≤ M₂) →
          ∀ j : Fin (d + 1),
            |(∑ v₁' ∈ Nat.selbergSupportFinset d W R,
                ∑ v₂' ∈ Nat.selbergSupportFinset d W R,
                  if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
                    Nat.selbergTupleLambda W R y₁ (j.insertNth 1 v₁') *
                      Nat.selbergTupleLambda W R y₂ (j.insertNth 1 v₂') /
                      ∏ i : Fin d, ((Nat.lcm (v₁' i) (v₂' i)).totient : ℝ)
                  else 0) -
              (∑ u' ∈ Fintype.piFinset (fun _ : Fin d ↦ Nat.sqfreeCoprimeFinset W R),
                (1 / ∏ i : Fin d, ((u' i).totient : ℝ)) *
                  (∑ r₀ ∈ Nat.sqfreeCoprimeFinset W R,
                    y₁ (j.insertNth r₀ u') / (r₀.totient : ℝ)) *
                  (∑ r₀ ∈ Nat.sqfreeCoprimeFinset W R,
                    y₂ (j.insertNth r₀ u') / (r₀.totient : ℝ)))| ≤
              C₂ * M₁ * M₂ / ((B₀ : ℝ) - 1) * (Nat.sqfreeTotientSum W (R : ℝ)) ^ (d + 2) := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  let C_off : ℝ := 8 * ((d : ℝ) ^ 2) * (36 : ℝ) ^ d * (2 : ℝ) ^ (d * d)
  let C_rem : ℝ := (4 * (d : ℝ) * (3 : ℝ) ^ d + 4 * (d : ℝ) ^ 2 * (9 : ℝ) ^ d) * (4 : ℝ) ^ d
  let C_wt : ℝ := 2 * (d : ℝ) * (4 : ℝ) ^ d
  refine ⟨C_off + C_rem + C_wt, by positivity,
    fun {B₀ W R} hB₀ _ hR hW_primes {y₁ y₂ M₁ M₂} hM₁ hM₂ hy₁_supp hy₂_supp hy₁_bd hy₂_bd j ↦ ?_⟩
  have h2W : 2 ∣ W := hW_primes 2 Nat.prime_two (by omega)
  have hB₀R : (9 : ℝ) ≤ B₀ := by exact_mod_cast hB₀
  set G := Nat.sqfreeTotientSum W (R : ℝ)
  have hG_nn : 0 ≤ G := Nat.sqfreeTotientSum_nonneg W (R : ℝ)
  let s2Term : (Fin d × Fin d → ℕ) → ℝ := fun Mat ↦
    (∏ p : Fin d × Fin d, matEntryWt (fun u ↦ (Nat.totientShiftTwo u : ℝ)) p (Mat p)) *
      Nat.selbergS2LinearForm W R y₁ j (matRowProd Mat) *
      Nat.selbergS2LinearForm W R y₂ j (matColProd Mat)
  have hlhs_rw :
      (∑ v₁' ∈ Nat.selbergSupportFinset d W R,
        ∑ v₂' ∈ Nat.selbergSupportFinset d W R,
          if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
            Nat.selbergTupleLambda W R y₁ (j.insertNth 1 v₁') *
              Nat.selbergTupleLambda W R y₂ (j.insertNth 1 v₂') /
              ∏ i : Fin d, ((Nat.lcm (v₁' i) (v₂' i)).totient : ℝ)
          else 0) =
      ∑ Mat ∈ selbergMatFinset d W R, s2Term Mat := by
    have hdiv : ∀ v₁' v₂' : Fin d → ℕ,
        Nat.selbergTupleLambda W R y₁ (j.insertNth 1 v₁') *
          Nat.selbergTupleLambda W R y₂ (j.insertNth 1 v₂') /
          (∏ i : Fin d, ((Nat.lcm (v₁' i) (v₂' i)).totient : ℝ)) =
        Nat.selbergTupleLambda W R y₁ (j.insertNth 1 v₁') *
          Nat.selbergTupleLambda W R y₂ (j.insertNth 1 v₂') *
          ∏ i : Fin d, (((Nat.lcm (v₁' i) (v₂' i)).totient : ℝ))⁻¹ := fun _ _ ↦ by
      rw [div_eq_mul_inv, Finset.prod_inv_distrib]
    simp_rw [hdiv]
    rw [selbergBilinForm_eq_sum_mat (r := d) (W := W) (R := R)
      (fun v' ↦ Nat.selbergTupleLambda W R y₁ (j.insertNth 1 v'))
      (fun v' ↦ Nat.selbergTupleLambda W R y₂ (j.insertNth 1 v'))
      (fun n ↦ (n.totient : ℝ)) (fun a b ↦ ((Nat.lcm a b).totient : ℝ)⁻¹)
      (fun u ↦ (Nat.totientShiftTwo u : ℝ))
      (fun ha hb ↦ Nat.inv_totient_lcm_eq_sum_dvd_gcd
        (Nat.mem_sqfreeCoprimeFinset_iff.mp ha).2.2.1
        ((Nat.mem_sqfreeCoprimeFinset_iff.mp ha).2.2.2.coprime_dvd_right h2W)
        (Nat.mem_sqfreeCoprimeFinset_iff.mp hb).2.2.1.ne_zero)]
    refine Finset.sum_congr rfl fun Mat _ ↦ ?_
    dsimp only [s2Term]; rw [Nat.selbergS2LinearForm_def, Nat.selbergS2LinearForm_def]
  rw [hlhs_rw, ← Finset.sum_filter_add_sum_filter_not (selbergMatFinset d W R) isDiagMat]
  have hs2_abs : ∀ Mat ∈ selbergMatFinset d W R,
      |s2Term Mat| ≤
        ((9 : ℝ) ^ d * M₁ * M₂ * G ^ 2) *
          ∏ p : Fin d × Fin d,
            if p.1 = p.2 then
              (Nat.totientShiftTwo (Mat p) : ℝ) * (Mat p : ℝ) ^ 2 / ((Mat p).totient : ℝ) ^ 4
            else (Mat p : ℝ) ^ 2 / ((Mat p).totient : ℝ) ^ 4 := by
    intro Mat hMat
    obtain ⟨hrow_tot, hcol_tot⟩ := mat_row_col_totient_eq hMat
    obtain ⟨hrow_pos, hcol_pos⟩ := mat_row_col_pos hMat
    have hrow_eq : (∏ i₁ : Fin d, (matRowProd Mat i₁ : ℝ) / ((matRowProd Mat i₁).totient : ℝ) ^ 2) =
        ∏ p : Fin d × Fin d, (Mat p : ℝ) / ((Mat p).totient : ℝ) ^ 2 := by
      have h1 : ∀ i₁ : Fin d, (matRowProd Mat i₁ : ℝ) / ((matRowProd Mat i₁).totient : ℝ) ^ 2 =
          ∏ i₂ : Fin d, (Mat (i₁, i₂) : ℝ) / ((Mat (i₁, i₂)).totient : ℝ) ^ 2 := fun i₁ ↦ by
        rw [hrow_tot i₁]; unfold matRowProd
        rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_pow, Finset.prod_div_distrib]
      simp_rw [h1]; rw [Fintype.prod_prod_type]
    have hcol_eq : (∏ i₂ : Fin d, (matColProd Mat i₂ : ℝ) / ((matColProd Mat i₂).totient : ℝ) ^ 2) =
        ∏ p : Fin d × Fin d, (Mat p : ℝ) / ((Mat p).totient : ℝ) ^ 2 := by
      have h1 : ∀ i₂ : Fin d, (matColProd Mat i₂ : ℝ) / ((matColProd Mat i₂).totient : ℝ) ^ 2 =
          ∏ i₁ : Fin d, (Mat (i₁, i₂) : ℝ) / ((Mat (i₁, i₂)).totient : ℝ) ^ 2 := fun i₂ ↦ by
        rw [hcol_tot i₂]; unfold matColProd
        rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_pow, Finset.prod_div_distrib]
      simp_rw [h1]; rw [Fintype.prod_prod_type_right]
    have hr := (abs_selbergS2LinearForm_le_nonsymm h2W hM₁ hy₁_supp hy₁_bd j hrow_pos).trans_eq
      (by rw [hrow_eq])
    have hc := (abs_selbergS2LinearForm_le_nonsymm h2W hM₂ hy₂_supp hy₂_bd j hcol_pos).trans_eq
      (by rw [hcol_eq])
    dsimp only [s2Term]
    rw [abs_mul, abs_mul, Finset.abs_prod]
    calc _ ≤ (∏ p : Fin d × Fin d, |matEntryWt (fun u ↦ (Nat.totientShiftTwo u : ℝ)) p (Mat p)|) *
            (((3 : ℝ) ^ d * M₁ * G) *
              ∏ p : Fin d × Fin d, (Mat p : ℝ) / ((Mat p).totient : ℝ) ^ 2) *
            (((3 : ℝ) ^ d * M₂ * G) *
              ∏ p : Fin d × Fin d, (Mat p : ℝ) / ((Mat p).totient : ℝ) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hr (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _))
            hc (abs_nonneg _) (by
              have : 0 ≤ ∏ p : Fin d × Fin d, (Mat p : ℝ) / ((Mat p).totient : ℝ) ^ 2 :=
                Finset.prod_nonneg fun _ _ ↦ by positivity
              exact mul_nonneg (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
                (mul_nonneg (by positivity) this))
      _ = ((9 : ℝ) ^ d * M₁ * M₂ * G ^ 2) *
            ∏ p : Fin d × Fin d,
              |matEntryWt (fun u ↦ (Nat.totientShiftTwo u : ℝ)) p (Mat p)| *
                ((Mat p : ℝ) / ((Mat p).totient : ℝ) ^ 2) *
                ((Mat p : ℝ) / ((Mat p).totient : ℝ) ^ 2) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
            show (9 : ℝ) ^ d = (3 : ℝ) ^ d * (3 : ℝ) ^ d by
              rw [← mul_pow]; norm_num]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
            (fun _ _ ↦ by positivity) fun p _ ↦ ?_) (by positivity)
          by_cases hp : p.1 = p.2
          · simp only [matEntryWt, hp, ↓reduceIte]
            rw [abs_of_nonneg (a := (Nat.totientShiftTwo (Mat p) : ℝ)) (Nat.cast_nonneg _)]
            exact le_of_eq (by ring)
          · simp only [matEntryWt, hp, ↓reduceIte]
            have hm1 : |(μ (Mat p) : ℝ)| ≤ 1 := by
              exact_mod_cast ArithmeticFunction.abs_moebius_le_one
            have hq : ((Mat p : ℝ) / ((Mat p).totient : ℝ) ^ 2) *
                ((Mat p : ℝ) / ((Mat p).totient : ℝ) ^ 2) =
                (Mat p : ℝ) ^ 2 / ((Mat p).totient : ℝ) ^ 4 := by ring
            rw [mul_assoc, hq]
            exact (mul_le_mul_of_nonneg_right hm1 (by positivity)).trans_eq (one_mul _)
  have hoff_bd :
      |∑ Mat ∈ (selbergMatFinset d W R).filter (fun Mat ↦ ¬ isDiagMat Mat), s2Term Mat| ≤
        C_off * M₁ * M₂ / ((B₀ : ℝ) - 1) * G ^ (d + 2) := by
    calc _ ≤ ∑ Mat ∈ (selbergMatFinset d W R).filter (fun Mat ↦ ¬ isDiagMat Mat), |s2Term Mat| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ((d : ℝ) ^ 2) * ((9 : ℝ) ^ d * M₁ * M₂ * G ^ 2) * (8 / ((B₀ : ℝ) - 1)) *
            (4 * G) ^ d * (2 : ℝ) ^ (d * d) :=
          sum_offDiag_selbergMatFinset_abs_le (by positivity) (by positivity) (by norm_num)
            (div_nonneg (by norm_num) (by linarith)) (fun _ _ ↦ by positivity)
            (fun _ _ ↦ by positivity)
            (Nat.sum_sqfreeCoprimeFinset_totientShiftTwo_le h2W)
            (Nat.sum_sqfreeCoprimeFinset_sq_div_totient_pow_four_le hB₀ hW_primes)
            (Nat.sum_sqfreeCoprimeFinset_erase_one_sq_div_totient_pow_four_le hB₀ hW_primes)
            hs2_abs
      _ = C_off * M₁ * M₂ / ((B₀ : ℝ) - 1) * G ^ (d + 2) := by
          dsimp [C_off]; rw [mul_pow, show (36 : ℝ) = 9 * 4 by norm_num, mul_pow]; ring
  set Box_d := Fintype.piFinset (fun _ : Fin d ↦ Nat.sqfreeCoprimeFinset W R)
  set DiagU := Box_d.filter (fun u' ↦ Squarefree (∏ i, u' i))
  let S₁ (u' : Fin d → ℕ) : ℝ :=
    ∑ r₀ ∈ Nat.sqfreeCoprimeFinset W R, y₁ (j.insertNth r₀ u') / (r₀.totient : ℝ)
  let S₂ (u' : Fin d → ℕ) : ℝ :=
    ∑ r₀ ∈ Nat.sqfreeCoprimeFinset W R, y₂ (j.insertNth r₀ u') / (r₀.totient : ℝ)
  let W_diag (u' : Fin d → ℕ) : ℝ :=
    ∏ i : Fin d, (Nat.totientShiftTwo (u' i) : ℝ) * (u' i : ℝ) ^ 2 / ((u' i).totient : ℝ) ^ 4
  have hS₁_bd : ∀ u', |S₁ u'| ≤ M₁ * G := fun u' ↦ abs_sum_insertNth_div_totient_le hM₁ hy₁_bd j u'
  have hS₂_bd : ∀ u', |S₂ u'| ≤ M₂ * G := fun u' ↦ abs_sum_insertNth_div_totient_le hM₂ hy₂_bd j u'
  have hdiag_diff :
      |(∑ Mat ∈ (selbergMatFinset d W R).filter isDiagMat, s2Term Mat) -
        ∑ u' ∈ Box_d, (1 / ∏ i : Fin d, ((u' i).totient : ℝ)) * S₁ u' * S₂ u'| ≤
        (C_rem + C_wt) * M₁ * M₂ / ((B₀ : ℝ) - 1) * G ^ (d + 2) := by
    classical
    rw [sum_diag_selbergMatFinset hR s2Term]
    have hbox_eq_diag :
        (∑ u' ∈ Box_d, (1 / ∏ i : Fin d, ((u' i).totient : ℝ)) * S₁ u' * S₂ u') =
        ∑ u' ∈ DiagU, (1 / ∏ i : Fin d, ((u' i).totient : ℝ)) * S₁ u' * S₂ u' := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun u' hu' hnot ↦ ?_
      have hnsq : ¬ Squarefree (∏ i, u' i) := fun hsq ↦ hnot (Finset.mem_filter.mpr ⟨hu', hsq⟩)
      have hS1_0 : S₁ u' = 0 := Finset.sum_eq_zero fun r₀ _ ↦ by
        have hy0 : y₁ (j.insertNth r₀ u') = 0 := by
          by_contra hne
          have hdvd : (∏ i, u' i) ∣ ∏ l, j.insertNth (α := fun _ ↦ ℕ) r₀ u' l := by
            rw [prod_insertNth]; exact dvd_mul_left _ _
          exact hnsq ((hy₁_supp _ hne).2.1.squarefree_of_dvd hdvd)
        simp [hy0]
      simp [hS1_0]
    rw [hbox_eq_diag, ← Finset.sum_sub_distrib]
    have hsplit : (∑ u' ∈ DiagU,
          (s2Term (tupleToDiagMat u') - (1 / ∏ i : Fin d, ((u' i).totient : ℝ)) * S₁ u' * S₂ u')) =
        (∑ u' ∈ DiagU, (s2Term (tupleToDiagMat u') - W_diag u' * (S₁ u' * S₂ u'))) +
        (∑ u' ∈ DiagU, (W_diag u' - 1 / ∏ i : Fin d, ((u' i).totient : ℝ)) * (S₁ u' * S₂ u')) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u' _ ↦ by ring
    rw [hsplit]
    have hone_mem : (fun _ : Fin d ↦ 1) ∈ Box_d :=
      Fintype.mem_piFinset.mpr fun _ ↦ Nat.one_mem_sqfreeCoprimeFinset hR
    set K_er : ℝ := (2 * (d : ℝ) * (3 : ℝ) ^ d) / ((B₀ : ℝ) - 1)
    have hK_er_nn : 0 ≤ K_er := div_nonneg (by positivity) (by linarith)
    have hpart1 :
        |∑ u' ∈ DiagU, (s2Term (tupleToDiagMat u') - W_diag u' * (S₁ u' * S₂ u'))| ≤
          C_rem * M₁ * M₂ / ((B₀ : ℝ) - 1) * G ^ (d + 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hpt : ∀ u' ∈ DiagU,
          |s2Term (tupleToDiagMat u') - W_diag u' * (S₁ u' * S₂ u')| ≤
            W_diag u' * ((2 * K_er + K_er ^ 2) * M₁ * M₂ * G ^ 2) := by
        intro u' hu'
        have hu'_pi := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu').1
        have hu'_pos : ∀ i, 1 ≤ u' i := fun i ↦ (Nat.mem_sqfreeCoprimeFinset_iff.mp (hu'_pi i)).1
        dsimp only [s2Term]
        rw [tupleToDiagMat_prod_entryWt,
          show matRowProd (tupleToDiagMat u') = u' from funext (tupleToDiagMat_rowProd u'),
          show matColProd (tupleToDiagMat u') = u' from funext (tupleToDiagMat_colProd u'),
          selbergS2LinearForm_eq_nonsymm hy₁_supp j hu'_pos,
          selbergS2LinearForm_eq_nonsymm hy₂_supp j hu'_pos,
          ← Finset.add_sum_erase Box_d _ hone_mem, ← Finset.add_sum_erase Box_d _ hone_mem]
        have h1_eq : (∏ i : Fin d, (μ (1 : ℕ) : ℝ) / ((1 : ℕ).totient : ℝ) ^ 2) *
            (∑ r₀ ∈ Nat.sqfreeCoprimeFinset W R,
              y₁ (j.insertNth r₀ (fun i ↦ u' i * 1)) / (r₀.totient : ℝ)) = S₁ u' := by simp [S₁]
        have h2_eq : (∏ i : Fin d, (μ (1 : ℕ) : ℝ) / ((1 : ℕ).totient : ℝ) ^ 2) *
            (∑ r₀ ∈ Nat.sqfreeCoprimeFinset W R,
              y₂ (j.insertNth r₀ (fun i ↦ u' i * 1)) / (r₀.totient : ℝ)) = S₂ u' := by simp [S₂]
        rw [h1_eq, h2_eq]
        set R₁ := ∑ m' ∈ Box_d.erase (fun _ ↦ 1),
          (∏ i : Fin d, (μ (m' i) : ℝ) / ((m' i).totient : ℝ) ^ 2) *
            ∑ r₀ ∈ Nat.sqfreeCoprimeFinset W R,
              y₁ (j.insertNth r₀ (fun i ↦ u' i * m' i)) / (r₀.totient : ℝ)
        set R₂ := ∑ m' ∈ Box_d.erase (fun _ ↦ 1),
          (∏ i : Fin d, (μ (m' i) : ℝ) / ((m' i).totient : ℝ) ^ 2) *
            ∑ r₀ ∈ Nat.sqfreeCoprimeFinset W R,
              y₂ (j.insertNth r₀ (fun i ↦ u' i * m' i)) / (r₀.totient : ℝ)
        set A := ∏ i : Fin d, (μ (u' i) : ℝ) * (u' i : ℝ) / ((u' i).totient : ℝ) ^ 2
        have hAsq : (∏ i : Fin d, (Nat.totientShiftTwo (u' i) : ℝ)) * A ^ 2 = W_diag u' := by
          dsimp [A, W_diag]
          rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hmu2 : (μ (u' i) : ℝ) ^ 2 = 1 := by
            rw [moebius_sq_real_eq_ite,
              ite_of_true (Nat.mem_sqfreeCoprimeFinset_iff.mp (hu'_pi i)).2.2.1]
          calc (Nat.totientShiftTwo (u' i) : ℝ) *
                ((μ (u' i) : ℝ) * (u' i : ℝ) / ((u' i).totient : ℝ) ^ 2) ^ 2
              = (μ (u' i) : ℝ) ^ 2 *
                  ((Nat.totientShiftTwo (u' i) : ℝ) *
                    (u' i : ℝ) ^ 2 / ((u' i).totient : ℝ) ^ 4) := by
                ring
            _ = _ := by rw [hmu2, one_mul]
        have halg : (∏ i : Fin d, (Nat.totientShiftTwo (u' i) : ℝ)) * (A * (S₁ u' + R₁)) *
              (A * (S₂ u' + R₂)) - W_diag u' * (S₁ u' * S₂ u') =
            W_diag u' * (S₁ u' * R₂ + R₁ * S₂ u' + R₁ * R₂) := by
          rw [← hAsq]; ring
        rw [halg, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity)]
        have hR_bd : ∀ {y : (Fin (d + 1) → ℕ) → ℝ} {M : ℝ}, 0 ≤ M → (∀ r, |y r| ≤ M) →
            |∑ m' ∈ Box_d.erase (fun _ ↦ 1),
              (∏ i : Fin d, (μ (m' i) : ℝ) / ((m' i).totient : ℝ) ^ 2) *
                ∑ r₀ ∈ Nat.sqfreeCoprimeFinset W R,
                  y (j.insertNth r₀ (fun i ↦ u' i * m' i)) / (r₀.totient : ℝ)| ≤
            K_er * M * G := by
          intro y M hM hy_bd
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hrt : ∀ m' ∈ Box_d.erase (fun _ ↦ 1),
              |(∏ i : Fin d, (μ (m' i) : ℝ) / ((m' i).totient : ℝ) ^ 2) *
                ∑ r₀ ∈ Nat.sqfreeCoprimeFinset W R,
                  y (j.insertNth r₀ (fun i ↦ u' i * m' i)) / (r₀.totient : ℝ)| ≤
              (∏ i : Fin d, (((m' i).totient : ℝ)⁻¹) ^ 2) * (M * G) := fun m' _ ↦ by
            rw [abs_mul, Finset.abs_prod]
            refine mul_le_mul (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ by
              rw [abs_div, abs_of_nonneg (a := ((m' i).totient : ℝ) ^ 2) (sq_nonneg _),
            inv_pow, div_eq_mul_inv]
              have hm1 : |(μ (m' i) : ℝ)| ≤ 1 := by
                exact_mod_cast ArithmeticFunction.abs_moebius_le_one
              exact (mul_le_mul_of_nonneg_right hm1 (inv_nonneg.mpr (sq_nonneg _))).trans_eq
                (one_mul _))
              (abs_sum_insertNth_div_totient_le hM hy_bd j _) (abs_nonneg _)
              (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
          calc _ ≤ (∑ m' ∈ Box_d.erase (fun _ ↦ 1),
                ∏ i : Fin d, (((m' i).totient : ℝ)⁻¹) ^ 2) * (M * G) := by
                rw [Finset.sum_mul]; exact Finset.sum_le_sum hrt
            _ ≤ K_er * (M * G) :=
                mul_le_mul_of_nonneg_right
                  (sum_piFinset_erase_oneTuple_inv_totient_sq_le (by omega) h2W hW_primes)
                  (mul_nonneg hM hG_nn)
            _ = K_er * M * G := by ring
        have hR₁_bd : |R₁| ≤ K_er * M₁ * G := hR_bd hM₁ hy₁_bd
        have hR₂_bd : |R₂| ≤ K_er * M₂ * G := hR_bd hM₂ hy₂_bd
        refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ ↦ by positivity)
        have h1 : |S₁ u' * R₂| ≤ K_er * M₁ * M₂ * G ^ 2 := by
          rw [abs_mul]
          calc |S₁ u'| * |R₂| ≤ (M₁ * G) * (K_er * M₂ * G) :=
                mul_le_mul (hS₁_bd u') hR₂_bd (abs_nonneg _) (mul_nonneg hM₁ hG_nn)
            _ = K_er * M₁ * M₂ * G ^ 2 := by ring
        have h2 : |R₁ * S₂ u'| ≤ K_er * M₁ * M₂ * G ^ 2 := by
          rw [abs_mul]
          calc |R₁| * |S₂ u'| ≤ (K_er * M₁ * G) * (M₂ * G) :=
                mul_le_mul hR₁_bd (hS₂_bd u') (abs_nonneg _) (by positivity)
            _ = K_er * M₁ * M₂ * G ^ 2 := by ring
        have h3 : |R₁ * R₂| ≤ K_er ^ 2 * M₁ * M₂ * G ^ 2 := by
          rw [abs_mul]
          calc |R₁| * |R₂| ≤ (K_er * M₁ * G) * (K_er * M₂ * G) :=
                mul_le_mul hR₁_bd hR₂_bd (abs_nonneg _) (by positivity)
            _ = K_er ^ 2 * M₁ * M₂ * G ^ 2 := by ring
        have htri : |S₁ u' * R₂ + R₁ * S₂ u' + R₁ * R₂| ≤
            |S₁ u' * R₂| + |R₁ * S₂ u'| + |R₁ * R₂| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        linarith
      have hK_le : 2 * K_er + K_er ^ 2 ≤
          (4 * (d : ℝ) * (3 : ℝ) ^ d + 4 * (d : ℝ) ^ 2 * (9 : ℝ) ^ d) / ((B₀ : ℝ) - 1) := by
        have hB1 : (1 : ℝ) ≤ (B₀ : ℝ) - 1 := by linarith
        have hBpos : (0 : ℝ) < (B₀ : ℝ) - 1 := by linarith
        have hsq : K_er ^ 2 ≤ (4 * (d : ℝ) ^ 2 * (9 : ℝ) ^ d) / ((B₀ : ℝ) - 1) := by
          have h1 : K_er ^ 2 = (4 * (d : ℝ) ^ 2 * (9 : ℝ) ^ d) / ((B₀ : ℝ) - 1) ^ 2 := by
            dsimp [K_er]; rw [div_pow, show (9 : ℝ) ^ d = ((3 : ℝ) ^ d) ^ 2 by
              rw [← pow_mul, mul_comm, pow_mul]; norm_num]; ring
          rw [h1]
          exact div_le_div_of_nonneg_left (by positivity) hBpos
            (by nlinarith)
        have h2 : 2 * K_er = (4 * (d : ℝ) * (3 : ℝ) ^ d) / ((B₀ : ℝ) - 1) := by
          dsimp [K_er]; ring
        rw [add_div]; linarith
      calc ∑ u' ∈ DiagU, |s2Term (tupleToDiagMat u') - W_diag u' * (S₁ u' * S₂ u')|
          ≤ ∑ u' ∈ DiagU, W_diag u' * ((2 * K_er + K_er ^ 2) * M₁ * M₂ * G ^ 2) :=
            Finset.sum_le_sum hpt
        _ ≤ ∑ u' ∈ Box_d, W_diag u' * ((2 * K_er + K_er ^ 2) * M₁ * M₂ * G ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
              mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
        _ = (∑ u ∈ Nat.sqfreeCoprimeFinset W R,
              (Nat.totientShiftTwo u : ℝ) * (u : ℝ) ^ 2 / (u.totient : ℝ) ^ 4) ^ d *
              ((2 * K_er + K_er ^ 2) * M₁ * M₂ * G ^ 2) := by
            rw [← Finset.sum_mul,
              Finset.sum_prod_piFinset (Nat.sqfreeCoprimeFinset W R)
                (fun (_ : Fin d) (u : ℕ) ↦
                  (Nat.totientShiftTwo u : ℝ) * (u : ℝ) ^ 2 / (u.totient : ℝ) ^ 4),
              Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ (4 * G) ^ d *
              (((4 * (d : ℝ) * (3 : ℝ) ^ d + 4 * (d : ℝ) ^ 2 * (9 : ℝ) ^ d) / ((B₀ : ℝ) - 1)) *
                M₁ * M₂ * G ^ 2) :=
            mul_le_mul
              (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity)
                (Nat.sum_sqfreeCoprimeFinset_totientShiftTwo_le h2W) d)
              (by
                have hfac : 0 ≤ M₁ * M₂ * G ^ 2 := by positivity
                calc (2 * K_er + K_er ^ 2) * M₁ * M₂ * G ^ 2
                    = (2 * K_er + K_er ^ 2) * (M₁ * M₂ * G ^ 2) := by ring
                  _ ≤ _ * (M₁ * M₂ * G ^ 2) := mul_le_mul_of_nonneg_right hK_le hfac
                  _ = _ := by ring)
              (by positivity) (by positivity)
        _ = C_rem * M₁ * M₂ / ((B₀ : ℝ) - 1) * G ^ (d + 2) := by
            dsimp [C_rem]; rw [mul_pow]; ring
    have hpart2 :
        |∑ u' ∈ DiagU, (W_diag u' - 1 / ∏ i : Fin d, ((u' i).totient : ℝ)) * (S₁ u' * S₂ u')| ≤
          C_wt * M₁ * M₂ / ((B₀ : ℝ) - 1) * G ^ (d + 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      set A := ∑ u ∈ Nat.sqfreeCoprimeFinset W R,
        (Nat.totientShiftTwo u : ℝ) * (u : ℝ) ^ 2 / (u.totient : ℝ) ^ 4
      have hA_ge : G ≤ A := by
        rw [show G = ∑ u ∈ Nat.sqfreeCoprimeFinset W R, (u.totient : ℝ)⁻¹ by
          dsimp only [G]; rw [Nat.sqfreeTotientSum_def, Nat.floor_natCast]]
        refine Finset.sum_le_sum fun u hu ↦ ?_
        have hui := Nat.mem_sqfreeCoprimeFinset_iff.mp hu
        exact Nat.inv_totient_le_totientShiftTwo_mul_sq_div_pow_four hui.2.2.1
          (hui.2.2.2.coprime_dvd_right h2W)
      have hA_le : A ≤ 4 * G := Nat.sum_sqfreeCoprimeFinset_totientShiftTwo_le h2W
      have hA_sub : A - G ≤ (2 / ((B₀ : ℝ) - 1)) * G := by
        rw [show A - G = ∑ u ∈ Nat.sqfreeCoprimeFinset W R,
            ((Nat.totientShiftTwo u : ℝ) * (u : ℝ) ^ 2 / (u.totient : ℝ) ^ 4 -
              (u.totient : ℝ)⁻¹) by
          rw [Finset.sum_sub_distrib]; dsimp only [G]
          rw [Nat.sqfreeTotientSum_def, Nat.floor_natCast]]
        exact sum_sqfreeCoprimeFinset_totientShiftTwo_sub_le (by omega) hW_primes
      have hpow_diff : A ^ d - G ^ d ≤ (2 * (d : ℝ) * (4 : ℝ) ^ d / ((B₀ : ℝ) - 1)) * G ^ d := by
        rw [← geom_sum₂_mul, mul_comm]
        have hgeom : ∑ i ∈ Finset.range d, A ^ i * G ^ (d - 1 - i) ≤
            (d : ℝ) * (4 * G) ^ (d - 1) := by
          calc ∑ i ∈ Finset.range d, A ^ i * G ^ (d - 1 - i)
              ≤ ∑ i ∈ Finset.range d, (4 * G) ^ i * (4 * G) ^ (d - 1 - i) :=
                Finset.sum_le_sum fun i _ ↦ mul_le_mul
                  (pow_le_pow_left₀ (hG_nn.trans hA_ge) hA_le i)
                  (pow_le_pow_left₀ hG_nn (by linarith) _) (pow_nonneg hG_nn _) (by positivity)
            _ = ∑ _i ∈ Finset.range d, (4 * G) ^ (d - 1) :=
                Finset.sum_congr rfl fun i hi ↦ by
                  rw [← pow_add,
                    Nat.add_sub_cancel' (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))]
            _ = (d : ℝ) * (4 * G) ^ (d - 1) := by simp
        calc (A - G) * ∑ i ∈ Finset.range d, A ^ i * G ^ (d - 1 - i)
            ≤ ((2 / ((B₀ : ℝ) - 1)) * G) * ((d : ℝ) * (4 * G) ^ (d - 1)) :=
              mul_le_mul hA_sub hgeom
                (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg (hG_nn.trans hA_ge) _)
                  (pow_nonneg hG_nn _))
                (mul_nonneg (div_nonneg (by norm_num) (by linarith)) hG_nn)
          _ = (2 * (d : ℝ) * (4 : ℝ) ^ (d - 1) / ((B₀ : ℝ) - 1)) * G ^ d := by
              have hGd : G ^ d = G * G ^ (d - 1) := by
                conv_lhs => rw [show d = 1 + (d - 1) by omega, pow_add, pow_one]
              rw [mul_pow, hGd]; ring
          _ ≤ (2 * (d : ℝ) * (4 : ℝ) ^ d / ((B₀ : ℝ) - 1)) * G ^ d := by
              have h4 : (4 : ℝ) ^ (d - 1) ≤ (4 : ℝ) ^ d :=
                pow_le_pow_right₀ (by norm_num) (Nat.sub_le d 1)
              have hBpos : (0 : ℝ) < (B₀ : ℝ) - 1 := by linarith
              gcongr
      have hnonneg_wt : ∀ u' ∈ Box_d, 0 ≤ W_diag u' - 1 / ∏ i : Fin d, ((u' i).totient : ℝ) := by
        intro u' hu'
        have hu'_pi := Fintype.mem_piFinset.mp hu'
        rw [sub_nonneg, one_div, ← Finset.prod_inv_distrib]
        exact Finset.prod_le_prod₀ (fun i _ ↦ inv_nonneg.mpr (Nat.cast_nonneg ((u' i).totient)))
          fun i _ ↦ by
          have hui := Nat.mem_sqfreeCoprimeFinset_iff.mp (hu'_pi i)
          exact Nat.inv_totient_le_totientShiftTwo_mul_sq_div_pow_four hui.2.2.1
            (hui.2.2.2.coprime_dvd_right h2W)
      calc ∑ u' ∈ DiagU, |(W_diag u' - 1 / ∏ i : Fin d, ((u' i).totient : ℝ)) * (S₁ u' * S₂ u')|
          ≤ ∑ u' ∈ DiagU, (W_diag u' - 1 / ∏ i : Fin d, ((u' i).totient : ℝ)) *
              (M₁ * M₂ * G ^ 2) := by
            refine Finset.sum_le_sum fun u' hu' ↦ ?_
            rw [abs_mul, abs_of_nonneg (hnonneg_wt u' (Finset.mem_filter.mp hu').1), abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (hnonneg_wt u' (Finset.mem_filter.mp hu').1)
            calc |S₁ u'| * |S₂ u'| ≤ (M₁ * G) * (M₂ * G) :=
                  mul_le_mul (hS₁_bd u') (hS₂_bd u') (abs_nonneg _) (mul_nonneg hM₁ hG_nn)
              _ = M₁ * M₂ * G ^ 2 := by ring
        _ ≤ ∑ u' ∈ Box_d, (W_diag u' - 1 / ∏ i : Fin d, ((u' i).totient : ℝ)) *
              (M₁ * M₂ * G ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u' hu' _ ↦
              mul_nonneg (hnonneg_wt u' hu') (by positivity)
        _ = (A ^ d - G ^ d) * (M₁ * M₂ * G ^ 2) := by
            rw [← Finset.sum_mul, Finset.sum_sub_distrib]
            congr 1; congr 1
            · rw [Finset.sum_prod_piFinset (Nat.sqfreeCoprimeFinset W R)
                (fun (_ : Fin d) (u : ℕ) ↦
                  (Nat.totientShiftTwo u : ℝ) * (u : ℝ) ^ 2 / (u.totient : ℝ) ^ 4),
                Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            · simp_rw [one_div, ← Finset.prod_inv_distrib]
              rw [Finset.sum_prod_piFinset (Nat.sqfreeCoprimeFinset W R)
                (fun (_ : Fin d) (u : ℕ) ↦ (u.totient : ℝ)⁻¹),
                Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              dsimp only [G]; rw [Nat.sqfreeTotientSum_def, Nat.floor_natCast]
        _ ≤ ((2 * (d : ℝ) * (4 : ℝ) ^ d / ((B₀ : ℝ) - 1)) * G ^ d) * (M₁ * M₂ * G ^ 2) :=
            mul_le_mul_of_nonneg_right hpow_diff (by positivity)
        _ = C_wt * M₁ * M₂ / ((B₀ : ℝ) - 1) * G ^ (d + 2) := by dsimp [C_wt]; ring
    exact (abs_add_le _ _).trans ((add_le_add hpart1 hpart2).trans_eq (by ring))
  have htri :
      |(∑ Mat ∈ (selbergMatFinset d W R).filter isDiagMat, s2Term Mat) +
        (∑ Mat ∈ (selbergMatFinset d W R).filter (fun Mat ↦ ¬ isDiagMat Mat), s2Term Mat) -
        ∑ u' ∈ Box_d, (1 / ∏ i : Fin d, ((u' i).totient : ℝ)) * S₁ u' * S₂ u'| ≤
      |(∑ Mat ∈ (selbergMatFinset d W R).filter isDiagMat, s2Term Mat) -
        ∑ u' ∈ Box_d, (1 / ∏ i : Fin d, ((u' i).totient : ℝ)) * S₁ u' * S₂ u'| +
      |∑ Mat ∈ (selbergMatFinset d W R).filter (fun Mat ↦ ¬ isDiagMat Mat), s2Term Mat| := by
    rw [show (∑ Mat ∈ (selbergMatFinset d W R).filter isDiagMat, s2Term Mat) +
        (∑ Mat ∈ (selbergMatFinset d W R).filter (fun Mat ↦ ¬ isDiagMat Mat), s2Term Mat) -
        ∑ u' ∈ Box_d, (1 / ∏ i : Fin d, ((u' i).totient : ℝ)) * S₁ u' * S₂ u' =
      ((∑ Mat ∈ (selbergMatFinset d W R).filter isDiagMat, s2Term Mat) -
        ∑ u' ∈ Box_d, (1 / ∏ i : Fin d, ((u' i).totient : ℝ)) * S₁ u' * S₂ u') +
      (∑ Mat ∈ (selbergMatFinset d W R).filter (fun Mat ↦ ¬ isDiagMat Mat), s2Term Mat) by ring]
    exact abs_add_le _ _
  exact htri.trans ((add_le_add hdiag_diff hoff_bd).trans_eq (by ring))


end PaperLib.SemiprimeSieve
