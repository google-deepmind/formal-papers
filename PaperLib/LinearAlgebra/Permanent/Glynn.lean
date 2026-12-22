/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Glynn's Formula for the Matrix Permanent, Generic Matrix Polynomials, and Fischer Polarization

This module develops Glynn's formula for `Matrix.permanent` over arbitrary commutative rings
(in $2^{n-1}$-cleared form) and fields of characteristic not two, together with the generic
determinant and permanent polynomials `Matrix.detPoly` and `Matrix.permPoly` in
`MvPolynomial (Fin n × Fin n) R` and Fischer's polarization identity.

## Main declarations

* `Matrix.glynnIndexSet`, `Matrix.glynnIndexSet_def`, `Matrix.mem_glynnIndexSet_iff`,
  `Matrix.card_glynnIndexSet`: the Glynn sign-vector index set
  $\mathcal{I}_n = \{\delta \in \{\pm 1\}^n \mid \delta_0 = 1\}$ and its cardinality $2^{n-1}$.
* `Matrix.sum_glynnIndexSet_prod_eq`: characteristic-free character-sum orthogonality over
  `Matrix.glynnIndexSet n` for any `f : Fin n → Fin n`.
* `Matrix.two_pow_mul_permanent_eq_glynn`: $2^{n-1}$-cleared Glynn's formula for `Matrix.permanent`
  over any commutative ring.
* `Matrix.permanent_eq_glynn`, `Matrix.permanent_hadamard_eq_glynn`: Glynn's formula for
  `Matrix.permanent` and its entrywise (Hadamard) product specialization over a field with
  `2 ≠ 0`.
* `Matrix.detPoly`, `Matrix.permPoly`, `Matrix.detPoly_def`, `Matrix.permPoly_def`,
  `Matrix.detPoly_eq_sum_perm`, `Matrix.permPoly_eq_sum_perm`, `Matrix.isHomogeneous_detPoly`,
  `Matrix.isHomogeneous_permPoly`, `Matrix.eval_detPoly`, `Matrix.eval_permPoly`: generic
  determinant and permanent polynomials and their expansion, homogeneity, and evaluation API.
* `Matrix.two_pow_mul_permPoly_eq_glynn`, `Matrix.permPoly_eq_glynn`: Glynn's formula for the
  generic permanent polynomial `Matrix.permPoly`.
* `Matrix.sum_glynnIndexSet_pow_eq`: Fischer's polarization identity over any commutative ring.
* `Matrix.glynn_fin_two_rat_witness`, `Matrix.not_mem_glynnIndexSet_fin_two_neg_one`,
  `Matrix.permanent_fin_two_zmod_two_sharpness`: non-vacuity and characteristic-two sharpness
  witnesses.

## References

* Robin Houston, Adam P. Goucher, Nathaniel Johnston, *A New Formula for the Determinant and
  Bounds on Its Tensor and Waring Ranks*, arXiv:2301.06586 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace Matrix

/-! ### 1. The Glynn index set and character-sum orthogonality -/

/-- The Glynn sign-vector index set $\mathcal{I}_n = \{\delta \in \{\pm 1\}^n \mid \delta_0 = 1\}$
(with the constraint vacuous when $n = 0$). -/
def glynnIndexSet (n : ℕ) : Finset (Fin n → ℤˣ) :=
  Finset.univ.filter fun δ ↦ ∀ h : 0 < n, δ ⟨0, h⟩ = 1

/-- Definitional expansion of `Matrix.glynnIndexSet`. -/
theorem glynnIndexSet_def (n : ℕ) :
    glynnIndexSet n = Finset.univ.filter fun δ ↦ ∀ h : 0 < n, δ ⟨0, h⟩ = 1 :=
  rfl

@[simp, grind =]
theorem mem_glynnIndexSet_iff {n : ℕ} {δ : Fin n → ℤˣ} :
    δ ∈ glynnIndexSet n ↔ ∀ h : 0 < n, δ ⟨0, h⟩ = 1 := by
  simp [glynnIndexSet]

/-- The Glynn index set `Matrix.glynnIndexSet n` has cardinality $2^{n - 1}$ for every
$n \in \mathbb{N}$. -/
theorem card_glynnIndexSet (n : ℕ) : (glynnIndexSet n).card = 2 ^ (n - 1) := by
  cases n with
  | zero =>
    have h : glynnIndexSet 0 = Finset.univ := by
      rw [glynnIndexSet_def]
      exact Finset.filter_true_of_mem fun _ _ h ↦ (Nat.not_lt_zero 0 h).elim
    rw [h, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    simp
  | succ m =>
    have hcard : (glynnIndexSet (m + 1)).card = (Finset.univ : Finset (Fin m → ℤˣ)).card := by
      refine Finset.card_bij (fun δ _ ↦ Fin.tail δ) ?_ ?_ ?_
      · intro _ _
        exact Finset.mem_univ _
      · intro δ₁ hδ₁ δ₂ hδ₂ htail
        funext i
        refine Fin.cases ?_ (fun j ↦ congr_fun htail j) i
        have h1 := (mem_glynnIndexSet_iff.mp hδ₁) (Nat.succ_pos m)
        have h2 := (mem_glynnIndexSet_iff.mp hδ₂) (Nat.succ_pos m)
        exact h1.trans h2.symm
      · intro τ _
        refine ⟨Fin.cons 1 τ, ?_, ?_⟩
        · rw [mem_glynnIndexSet_iff]
          intro _
          rfl
        · funext j
          simp [Fin.tail]
    rw [hcard, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    have hZ : Fintype.card ℤˣ = 2 := by decide
    simp [hZ]

private lemma int_unit_cast_mul_self {R : Type*} [CommRing R] (u : ℤˣ) :
    ((u : ℤ) : R) * ((u : ℤ) : R) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma exists_nonzero_even_fiber_of_not_bijective {n : ℕ} (hn : 1 ≤ n)
    {f : Fin n → Fin n} (hf : ¬ Function.Bijective f) :
    ∃ k₁ : Fin n, k₁ ≠ ⟨0, hn⟩ ∧ Even (Finset.univ.filter fun j : Fin n ↦ f j = k₁).card := by
  classical
  let z0 : Fin n := ⟨0, hn⟩
  let c : Fin n → ℕ := fun k ↦ (Finset.univ.filter fun j : Fin n ↦ f j = k).card
  by_contra h
  push Not at h
  have hodd : ∀ k : Fin n, k ≠ z0 → Odd (c k) := fun k hk ↦ h k hk
  have hsum : ∑ k : Fin n, c k = n := by
    have hpart := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ)
      (t := (Finset.univ : Finset (Fin n))) (fun _ _ ↦ Finset.mem_univ _)
    simpa [c] using hpart.symm
  have hpos : ∀ k : Fin n, k ≠ z0 → 1 ≤ c k := by
    intro k hk
    obtain ⟨m, hm⟩ := hodd k hk
    omega
  have heq_one : ∀ k : Fin n, k ≠ z0 → c k = 1 := by
    intro k₁ hk₁
    by_contra hne
    have hge3 : 3 ≤ c k₁ := by
      obtain ⟨m, hm⟩ := hodd k₁ hk₁
      omega
    have hk₁_mem : k₁ ∈ Finset.univ.erase z0 :=
      Finset.mem_erase.mpr ⟨hk₁, Finset.mem_univ k₁⟩
    have hsplit : ∑ k ∈ Finset.univ.erase z0, c k =
        c k₁ + ∑ k ∈ (Finset.univ.erase z0).erase k₁, c k :=
      (Finset.add_sum_erase _ c hk₁_mem).symm
    have hrest : (n - 1) - 1 ≤ ∑ k ∈ (Finset.univ.erase z0).erase k₁, c k := by
      calc
        (n - 1) - 1 = ((Finset.univ.erase z0).erase k₁).card := by
          simp [Finset.card_erase_of_mem hk₁_mem, Finset.card_erase_of_mem]
        _ = ∑ _k ∈ (Finset.univ.erase z0).erase k₁, 1 := by simp
        _ ≤ ∑ k ∈ (Finset.univ.erase z0).erase k₁, c k := by
          refine Finset.sum_le_sum fun k hk ↦
            hpos k (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))
    have hle : ∑ k ∈ Finset.univ.erase z0, c k ≤ n :=
      (Finset.sum_le_sum_of_subset (Finset.erase_subset z0 Finset.univ)).trans_eq hsum
    have hge2 : 2 ≤ n := by
      by_contra hlt
      have hn1 : n = 1 := by omega
      subst hn1
      exact hk₁ (Subsingleton.elim _ _)
    omega
  have hsum_er_eq : ∑ k ∈ Finset.univ.erase z0, c k = n - 1 := by
    calc
      ∑ k ∈ Finset.univ.erase z0, c k = ∑ _k ∈ Finset.univ.erase z0, 1 := by
        refine Finset.sum_congr rfl fun k hk ↦ heq_one k (Finset.ne_of_mem_erase hk)
      _ = n - 1 := by simp [Finset.card_erase_of_mem]
  have hc0 : c z0 = 1 := by
    have htot : c z0 + ∑ k ∈ Finset.univ.erase z0, c k = n := by
      rw [Finset.add_sum_erase _ c (Finset.mem_univ z0), hsum]
    omega
  have hsurj : Function.Surjective f := by
    intro k
    have hck : 0 < c k := by
      by_cases hk : k = z0
      · subst hk; omega
      · have := heq_one k hk; omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hck
    exact ⟨j, (Finset.mem_filter.mp hj).2⟩
  exact hf ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩

private lemma flip_prod_eq_neg {R : Type*} [CommRing R] {n : ℕ}
    {f : Fin n → Fin n} {k₁ : Fin n}
    (heven : Even (Finset.univ.filter fun j : Fin n ↦ f j = k₁).card)
    (δ : Fin n → ℤˣ) :
    (∏ k : Fin n, ((Function.update δ k₁ (-δ k₁) k : ℤ) : R)) *
        (∏ j : Fin n, ((Function.update δ k₁ (-δ k₁) (f j) : ℤ) : R)) =
      -((∏ k : Fin n, ((δ k : ℤ) : R)) * (∏ j : Fin n, ((δ (f j) : ℤ) : R))) := by
  classical
  let flip : Fin n → ℤˣ := Function.update δ k₁ (-δ k₁)
  have hprod₁ : ∏ k : Fin n, ((flip k : ℤ) : R) = -∏ k : Fin n, ((δ k : ℤ) : R) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₁),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₁)]
    have hrest :
        ∏ k ∈ Finset.univ.erase k₁, ((flip k : ℤ) : R) =
          ∏ k ∈ Finset.univ.erase k₁, ((δ k : ℤ) : R) :=
      Finset.prod_congr rfl fun k hk ↦ by simp [flip, Finset.ne_of_mem_erase hk]
    rw [hrest]
    simp [flip]
  have hprod₂ :
      ∏ j : Fin n, ((flip (f j) : ℤ) : R) = ∏ j : Fin n, ((δ (f j) : ℤ) : R) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n ↦ f j = k₁),
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n ↦ f j = k₁)]
    have hfib :
        ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ f j = k₁), ((flip (f j) : ℤ) : R) =
          ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ f j = k₁), ((δ (f j) : ℤ) : R) := by
      have hneg :
          ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ f j = k₁), ((flip (f j) : ℤ) : R) =
            ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ f j = k₁),
              (-1 : R) * ((δ (f j) : ℤ) : R) :=
        Finset.prod_congr rfl fun j hj ↦ by
          have hfj : f j = k₁ := (Finset.mem_filter.mp hj).2
          rw [hfj]
          simp [flip]
      rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, heven.neg_one_pow, one_mul]
    have hother :
        ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ f j = k₁), ((flip (f j) : ℤ) : R) =
          ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ f j = k₁), ((δ (f j) : ℤ) : R) :=
      Finset.prod_congr rfl fun j hj ↦ by
        simp [flip, (Finset.mem_filter.mp hj).2]
    rw [hfib, hother]
  change (∏ k : Fin n, ((flip k : ℤ) : R)) * (∏ j : Fin n, ((flip (f j) : ℤ) : R)) = _
  rw [hprod₁, hprod₂, neg_mul]

/-- Characteristic-free Glynn character-sum orthogonality over `Matrix.glynnIndexSet n`: for any
`n ≥ 1` and `f : Fin n → Fin n` over any commutative ring `R`, the signed character sum equals
`2 ^ (n - 1)` when `f` is bijective and `0` otherwise. -/
theorem sum_glynnIndexSet_prod_eq {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (f : Fin n → Fin n) :
    ∑ δ ∈ glynnIndexSet n,
        (∏ k : Fin n, ((δ k : ℤ) : R)) * (∏ j : Fin n, ((δ (f j) : ℤ) : R)) =
      if Function.Bijective f then (2 ^ (n - 1) : R) else 0 := by
  classical
  split_ifs with hf
  · have hterm : ∀ δ ∈ glynnIndexSet n,
        (∏ k : Fin n, ((δ k : ℤ) : R)) * (∏ j : Fin n, ((δ (f j) : ℤ) : R)) = 1 := by
      intro δ _
      rw [Fintype.prod_bijective f hf (fun j ↦ ((δ (f j) : ℤ) : R))
        (fun k ↦ ((δ k : ℤ) : R)) (fun _ ↦ rfl), ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun k _ ↦ int_unit_cast_mul_self (δ k)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_glynnIndexSet]
    simp
  · obtain ⟨k₁, hk₁, heven⟩ := exists_nonzero_even_fiber_of_not_bijective hn hf
    let T : (Fin n → ℤˣ) → R := fun δ ↦
      (∏ k : Fin n, ((δ k : ℤ) : R)) * (∏ j : Fin n, ((δ (f j) : ℤ) : R))
    let flip : (Fin n → ℤˣ) → (Fin n → ℤˣ) := fun δ ↦ Function.update δ k₁ (-δ k₁)
    have hflip_invol : ∀ δ, flip (flip δ) = δ := by
      intro δ
      funext k
      by_cases hk : k = k₁
      · subst hk; simp [flip]
      · simp [flip, hk]
    rw [← Finset.sum_filter_add_sum_filter_not (glynnIndexSet n) (fun δ ↦ δ k₁ = 1)]
    have hbij :
        ∑ δ ∈ (glynnIndexSet n).filter (fun δ ↦ ¬ δ k₁ = 1), T δ =
          ∑ δ ∈ (glynnIndexSet n).filter (fun δ ↦ δ k₁ = 1), T (flip δ) := by
      refine (Finset.sum_bij (fun δ _ ↦ flip δ) ?_ ?_ ?_ ?_).symm
      · intro δ hδ
        rcases Finset.mem_filter.mp hδ with ⟨hδI, hδk⟩
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · rw [mem_glynnIndexSet_iff]
          intro hpos
          have hne0 : (⟨0, hpos⟩ : Fin n) ≠ k₁ := fun heq ↦ hk₁ heq.symm
          simpa [flip, hne0] using mem_glynnIndexSet_iff.mp hδI hpos
        · simp [flip, hδk]
      · intro δ₁ _ δ₂ _ heq
        simpa [hflip_invol] using congr_arg flip heq
      · intro δ hδ
        rcases Finset.mem_filter.mp hδ with ⟨hδI, hδk⟩
        have hneg1 : δ k₁ = -1 := by
          rcases Int.units_eq_one_or (δ k₁) with h1 | h1
          · exact (hδk h1).elim
          · exact h1
        refine ⟨flip δ, Finset.mem_filter.mpr ⟨?_, ?_⟩, hflip_invol δ⟩
        · rw [mem_glynnIndexSet_iff]
          intro hpos
          have hne0 : (⟨0, hpos⟩ : Fin n) ≠ k₁ := fun heq ↦ hk₁ heq.symm
          simpa [flip, hne0] using mem_glynnIndexSet_iff.mp hδI hpos
        · simp [flip, hneg1]
      · intro _ _
        rfl
    change ∑ δ ∈ (glynnIndexSet n).filter (fun δ ↦ δ k₁ = 1), T δ +
        ∑ δ ∈ (glynnIndexSet n).filter (fun δ ↦ ¬ δ k₁ = 1), T δ = 0
    rw [hbij, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun δ _ ↦ ?_
    simp only [T, flip, flip_prod_eq_neg heven δ, add_neg_cancel]

/-! ### 2. Glynn's formula for the matrix permanent -/

/-- Characteristic-free ($2^{n-1}$-cleared) Glynn's formula for `Matrix.permanent` over any
commutative ring `R`. -/
theorem two_pow_mul_permanent_eq_glynn {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (M : Matrix (Fin n) (Fin n) R) :
    (2 ^ (n - 1) : R) * M.permanent =
      ∑ δ ∈ glynnIndexSet n,
        (∏ k : Fin n, ((δ k : ℤ) : R)) * ∏ j : Fin n, ∑ i : Fin n, ((δ i : ℤ) : R) * M i j := by
  classical
  have hexpand :
      ∑ δ ∈ glynnIndexSet n,
          (∏ k : Fin n, ((δ k : ℤ) : R)) * ∏ j : Fin n, ∑ i : Fin n, ((δ i : ℤ) : R) * M i j =
        ∑ f : Fin n → Fin n,
          (∑ δ ∈ glynnIndexSet n,
              (∏ k : Fin n, ((δ k : ℤ) : R)) * (∏ j : Fin n, ((δ (f j) : ℤ) : R))) *
            ∏ j : Fin n, M (f j) j := by
    calc
      ∑ δ ∈ glynnIndexSet n,
          (∏ k : Fin n, ((δ k : ℤ) : R)) * ∏ j : Fin n, ∑ i : Fin n, ((δ i : ℤ) : R) * M i j
        = ∑ δ ∈ glynnIndexSet n,
            (∏ k : Fin n, ((δ k : ℤ) : R)) *
              ∑ f : Fin n → Fin n, ∏ j : Fin n, ((δ (f j) : ℤ) : R) * M (f j) j := by
          refine Finset.sum_congr rfl fun δ _ ↦ ?_
          rw [Fintype.prod_sum]
      _ = ∑ δ ∈ glynnIndexSet n, ∑ f : Fin n → Fin n,
            ((∏ k : Fin n, ((δ k : ℤ) : R)) * (∏ j : Fin n, ((δ (f j) : ℤ) : R))) *
              ∏ j : Fin n, M (f j) j := by
          refine Finset.sum_congr rfl fun δ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          rw [Finset.prod_mul_distrib, mul_assoc]
      _ = ∑ f : Fin n → Fin n, ∑ δ ∈ glynnIndexSet n,
            ((∏ k : Fin n, ((δ k : ℤ) : R)) * (∏ j : Fin n, ((δ (f j) : ℤ) : R))) *
              ∏ j : Fin n, M (f j) j := Finset.sum_comm
      _ = ∑ f : Fin n → Fin n,
            (∑ δ ∈ glynnIndexSet n,
                (∏ k : Fin n, ((δ k : ℤ) : R)) * (∏ j : Fin n, ((δ (f j) : ℤ) : R))) *
              ∏ j : Fin n, M (f j) j := by
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          rw [← Finset.sum_mul]
  rw [hexpand]
  have hcollapse :
      ∑ f : Fin n → Fin n,
          (∑ δ ∈ glynnIndexSet n,
              (∏ k : Fin n, ((δ k : ℤ) : R)) * (∏ j : Fin n, ((δ (f j) : ℤ) : R))) *
            ∏ j : Fin n, M (f j) j =
        (2 ^ (n - 1) : R) *
          ∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin n ↦ Function.Bijective f),
            ∏ j : Fin n, M (f j) j := by
    simp_rw [sum_glynnIndexSet_prod_eq hn, ite_mul, zero_mul]
    rw [← Finset.sum_filter, Finset.mul_sum]
  rw [hcollapse]
  congr 1
  rw [Matrix.permanent]
  refine Finset.sum_bij (fun σ _ ↦ (σ : Fin n → Fin n)) ?_ ?_ ?_ ?_
  · intro σ _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩
  · intro σ₁ _ σ₂ _ heq
    exact Equiv.coe_fn_injective heq
  · intro f hf
    exact ⟨Equiv.ofBijective f (Finset.mem_filter.mp hf).2, Finset.mem_univ _, rfl⟩
  · intro _ _
    rfl

/-- Glynn's formula for `Matrix.permanent` over a field `K` of characteristic not equal to `2`. -/
theorem permanent_eq_glynn {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (M : Matrix (Fin n) (Fin n) K) :
    M.permanent =
      ((2 ^ (n - 1) : K))⁻¹ *
        ∑ δ ∈ glynnIndexSet n,
          (∏ k : Fin n, ((δ k : ℤ) : K)) * ∏ j : Fin n, ∑ i : Fin n, ((δ i : ℤ) : K) * M i j := by
  rw [← two_pow_mul_permanent_eq_glynn hn M, inv_mul_cancel_left₀ (pow_ne_zero _ h2)]

/-- Glynn's formula specialized to the entrywise (Hadamard) product of two matrices over a field
`K` with `2 ≠ 0`. -/
theorem permanent_hadamard_eq_glynn {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (H M : Matrix (Fin n) (Fin n) K) :
    (Matrix.of fun i j ↦ H i j * M i j).permanent =
      ((2 ^ (n - 1) : K))⁻¹ *
        ∑ δ ∈ glynnIndexSet n,
          (∏ k : Fin n, ((δ k : ℤ) : K)) *
            ∏ j : Fin n, ∑ i : Fin n, ((δ i : ℤ) : K) * (H i j * M i j) := by
  simpa using permanent_eq_glynn h2 hn (Matrix.of fun i j ↦ H i j * M i j)

/-! ### 3. Generic determinant and permanent polynomials -/

/-- The generic $n \times n$ determinant polynomial $\mathrm{Det}_n \in R[X_{i,j}]$. -/
noncomputable def detPoly (R : Type*) [CommRing R] (n : ℕ) :
    MvPolynomial (Fin n × Fin n) R :=
  Matrix.det (Matrix.of fun i j ↦ MvPolynomial.X (i, j))

/-- The generic $n \times n$ permanent polynomial $\mathrm{Perm}_n \in R[X_{i,j}]$. -/
noncomputable def permPoly (R : Type*) [CommSemiring R] (n : ℕ) :
    MvPolynomial (Fin n × Fin n) R :=
  Matrix.permanent (Matrix.of fun i j ↦ MvPolynomial.X (i, j))

/-- Definitional expansion of `Matrix.detPoly`. -/
theorem detPoly_def (R : Type*) [CommRing R] (n : ℕ) :
    detPoly R n = Matrix.det (Matrix.of fun i j ↦ MvPolynomial.X (i, j)) :=
  rfl

/-- Definitional expansion of `Matrix.permPoly`. -/
theorem permPoly_def (R : Type*) [CommSemiring R] (n : ℕ) :
    permPoly R n = Matrix.permanent (Matrix.of fun i j ↦ MvPolynomial.X (i, j)) :=
  rfl

/-- Permutation expansion of the generic determinant polynomial `Matrix.detPoly`. -/
theorem detPoly_eq_sum_perm (R : Type*) [CommRing R] (n : ℕ) :
    detPoly R n =
      ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : R) • ∏ i : Fin n, MvPolynomial.X (i, σ i) := by
  rw [detPoly, ← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hsmul : ∀ p : MvPolynomial (Fin n × Fin n) R,
      Equiv.Perm.sign σ • p = (Equiv.Perm.sign σ : R) • p := by
    intro p
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  simpa using hsmul _

/-- Permutation expansion of the generic permanent polynomial `Matrix.permPoly`. -/
theorem permPoly_eq_sum_perm (R : Type*) [CommSemiring R] (n : ℕ) :
    permPoly R n = ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, MvPolynomial.X (i, σ i) := by
  rw [permPoly, ← Matrix.permanent_transpose, Matrix.permanent]
  rfl

/-- The generic determinant polynomial `Matrix.detPoly R n` is homogeneous of degree `n`. -/
theorem isHomogeneous_detPoly (R : Type*) [CommRing R] (n : ℕ) :
    (detPoly R n).IsHomogeneous n := by
  rw [detPoly_eq_sum_perm]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ ↦ ?_
  rw [MvPolynomial.smul_eq_C_mul]
  refine MvPolynomial.IsHomogeneous.C_mul ?_ _
  have hprod := MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun i : Fin n ↦ (MvPolynomial.X (i, σ i) : MvPolynomial (Fin n × Fin n) R))
    (fun _ ↦ 1) (fun i _ ↦ MvPolynomial.isHomogeneous_X R (i, σ i))
  simpa using hprod

/-- The generic permanent polynomial `Matrix.permPoly R n` is homogeneous of degree `n`. -/
theorem isHomogeneous_permPoly (R : Type*) [CommSemiring R] (n : ℕ) :
    (permPoly R n).IsHomogeneous n := by
  rw [permPoly_eq_sum_perm]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ ↦ ?_
  have hprod := MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun i : Fin n ↦ (MvPolynomial.X (i, σ i) : MvPolynomial (Fin n × Fin n) R))
    (fun _ ↦ 1) (fun i _ ↦ MvPolynomial.isHomogeneous_X R (i, σ i))
  simpa using hprod

/-- Evaluating `Matrix.detPoly R n` at the entries of a matrix `M` recovers `M.det`. -/
@[simp]
theorem eval_detPoly {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    MvPolynomial.eval (fun p : Fin n × Fin n ↦ M p.1 p.2) (detPoly R n) = M.det := by
  rw [detPoly, RingHom.map_det]
  congr 1
  ext i j
  simp

/-- Evaluating `Matrix.permPoly R n` at the entries of a matrix `M` recovers `M.permanent`. -/
@[simp]
theorem eval_permPoly {R : Type*} [CommSemiring R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    MvPolynomial.eval (fun p : Fin n × Fin n ↦ M p.1 p.2) (permPoly R n) = M.permanent := by
  rw [permPoly, Matrix.permanent, Matrix.permanent, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

/-- Characteristic-free ($2^{n-1}$-cleared) Glynn's formula for the generic permanent polynomial
`Matrix.permPoly R n` over any commutative ring `R`. -/
theorem two_pow_mul_permPoly_eq_glynn (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    MvPolynomial.C (2 ^ (n - 1) : R) * permPoly R n =
      ∑ δ ∈ glynnIndexSet n,
        MvPolynomial.C (∏ k : Fin n, ((δ k : ℤ) : R)) *
          ∏ j : Fin n, ∑ i : Fin n, MvPolynomial.C ((δ i : ℤ) : R) * MvPolynomial.X (i, j) := by
  have h := two_pow_mul_permanent_eq_glynn hn
    (Matrix.of fun i j : Fin n ↦ (MvPolynomial.X (i, j) : MvPolynomial (Fin n × Fin n) R))
  simpa [permPoly, map_pow, map_prod, map_ofNat] using h

/-- Glynn's formula for the generic permanent polynomial `Matrix.permPoly K n` over a field `K`
with `2 ≠ 0`. -/
theorem permPoly_eq_glynn (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    permPoly K n =
      MvPolynomial.C ((2 ^ (n - 1) : K))⁻¹ *
        ∑ δ ∈ glynnIndexSet n,
          MvPolynomial.C (∏ k : Fin n, ((δ k : ℤ) : K)) *
            ∏ j : Fin n, ∑ i : Fin n, MvPolynomial.C ((δ i : ℤ) : K) * MvPolynomial.X (i, j) := by
  rw [← two_pow_mul_permPoly_eq_glynn K hn, ← mul_assoc, ← map_mul,
    inv_mul_cancel₀ (pow_ne_zero _ h2), map_one, one_mul]

/-! ### 4. Fischer's polarization identity -/

/-- Fischer's polarization identity over any commutative ring `R`: for `n ≥ 1` and
`y : Fin n → R`, the Glynn-weighted sum of $n$-th powers of signed linear forms equals
$2^{n-1} n! \prod_{j} y_j$. -/
theorem sum_glynnIndexSet_pow_eq {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (y : Fin n → R) :
    ∑ δ ∈ glynnIndexSet n,
        (∏ k : Fin n, ((δ k : ℤ) : R)) * (∑ j : Fin n, ((δ j : ℤ) : R) * y j) ^ n =
      (2 ^ (n - 1) * n.factorial : R) * ∏ j : Fin n, y j := by
  have h := two_pow_mul_permanent_eq_glynn hn (Matrix.of fun i (_ : Fin n) ↦ y i)
  have hperm : (Matrix.of fun i (_ : Fin n) ↦ y i).permanent =
      (n.factorial : R) * ∏ j : Fin n, y j := by
    rw [Matrix.permanent]
    have hconst : ∀ σ : Equiv.Perm (Fin n),
        ∏ j : Fin n, (Matrix.of fun i (_ : Fin n) ↦ y i) (σ j) j = ∏ j : Fin n, y j := by
      intro σ
      simpa using Equiv.prod_comp σ y
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  have hrhs : ∀ δ : Fin n → ℤˣ,
      (∏ j : Fin n, ∑ i : Fin n,
          ((δ i : ℤ) : R) * (Matrix.of fun i (_ : Fin n) ↦ y i) i j) =
        (∑ j : Fin n, ((δ j : ℤ) : R) * y j) ^ n := by
    intro δ
    simp [Finset.prod_const]
  simp_rw [hrhs] at h
  rw [hperm, ← mul_assoc] at h
  exact h.symm

/-! ### 5. Non-vacuity and characteristic-two sharpness witnesses -/

/-- Positive non-vacuity witness on `Fin 2` over `ℚ`: `glynnIndexSet 2` has cardinality `2` and the
$2 \times 2$ matrix with rows `(1, 2)` and `(3, 4)` has permanent `10`, agreeing with Glynn's
formula. -/
theorem glynn_fin_two_rat_witness :
    let M : Matrix (Fin 2) (Fin 2) ℚ :=
      Matrix.of fun i j ↦
        match i.val, j.val with
        | 0, 0 => 1
        | 0, 1 => 2
        | 1, 0 => 3
        | _, _ => 4
    (glynnIndexSet 2).card = 2 ∧
      M.permanent = 10 ∧
      ((2 ^ (2 - 1) : ℚ))⁻¹ *
        ∑ δ ∈ glynnIndexSet 2,
          (∏ k : Fin 2, ((δ k : ℤ) : ℚ)) *
            ∏ j : Fin 2, ∑ i : Fin 2, ((δ i : ℤ) : ℚ) * M i j = 10 := by
  intro M
  have hperm : M.permanent = 10 := by
    rw [Matrix.permanent,
      show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
      Finset.sum_pair (by decide)]
    simp only [M, Fin.prod_univ_two, Matrix.of_apply, Equiv.Perm.one_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right, Fin.val_zero, Fin.val_one]
    norm_num
  refine ⟨by rw [card_glynnIndexSet]; norm_num, hperm, ?_⟩
  rw [← permanent_eq_glynn (by norm_num : (2 : ℚ) ≠ 0) (by decide : 1 ≤ 2) M, hperm]

/-- Negative membership witness: the all-`-1` sign vector on `Fin 2` is not in
`Matrix.glynnIndexSet 2`. -/
theorem not_mem_glynnIndexSet_fin_two_neg_one :
    (fun _ : Fin 2 ↦ (-1 : ℤˣ)) ∉ glynnIndexSet 2 := by
  rw [mem_glynnIndexSet_iff]
  intro h
  have h0 := h (by decide : 0 < 2)
  exact absurd h0 (by decide)

/-- Characteristic-two sharpness witness: in `ZMod 2`, `2 = 0` while the $2 \times 2$ identity
matrix has permanent `1 ≠ 0`, demonstrating that the hypothesis `(2 : K) ≠ 0` is essential for
dividing by `2 ^ (n - 1)` in `Matrix.permanent_eq_glynn`. -/
theorem permanent_fin_two_zmod_two_sharpness :
    (2 : ZMod 2) = 0 ∧
      (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)).permanent = 1 ∧
      (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)).permanent ≠ 0 := by
  refine ⟨by decide, Matrix.permanent_one, ?_⟩
  rw [Matrix.permanent_one]
  decide

end Matrix
