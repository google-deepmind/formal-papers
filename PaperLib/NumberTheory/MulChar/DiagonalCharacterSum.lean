module

public import PaperLib.NumberTheory.MulChar.MultiJacobi
public import PaperLib.NumberTheory.MulChar.Orthogonality
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.NumberTheory.MulChar.Duality

/-!
# Diagonal Multiplicative Character Sums over Finite Fields

This module builds on canonical multivariable Jacobi sums
(`PaperLib.NumberTheory.MulChar.MultiJacobi`) and multiplicative character orthogonality
(`PaperLib.NumberTheory.MulChar.Orthogonality`) to prove elementary Weil bounds for affine,
homogeneous invariant, and homogeneous twisted diagonal multiplicative character sums over finite
fields:

1. **Affine presentation and uniform Weil bound for multivariable Jacobi sums**:
   `MulChar.multiJacobiSum_snoc_eq_sum` identifies `MulChar.multiJacobiSum (Fin.snoc χ η)` with the
   unconstrained affine convolution $\sum_{v \in F^k} (\prod_i \chi_i(v_i))\,\eta(1 - \sum_i v_i)$,
   `MulChar.multiJacobiSum_snoc_of_eq_one` eliminates any trivial coordinate character, and
   `MulChar.norm_multiJacobiSum_snoc_le` gives
   $\|J(\chi_0, \dots, \chi_{k-1}, \eta)\| \le |F|^{k/2}$ whenever $\eta \ne 1$ (without requiring
   any $\chi_i$ or their product to be nontrivial).
2. **Twisted power-fiber dichotomy**: `MulChar.sum_pow_fiber_eq_zero_or_exists` shows that for every
   $d \ge 1$ and multiplicative character $\psi : F \to \mathbb{C}$, either
   $\sum_{x^d = u} \psi(x) = 0$ for all $u \in F$, or $\psi(x) = \psi_0(x^d)$ for some $\psi_0$
   with $\sum_{x^d = u} \psi(x) = \sum_{\chi \in X_d} (\psi_0 \chi)(u)$ over
   `MulChar.torsionFinset F ℂ d`.
3. **Weil bounds for diagonal character sums**:
   - Affine diagonal expansion and bounds (`MulChar.sum_diagonal_add_const_eq_sum_multiJacobiSum`,
     `MulChar.norm_sum_diagonal_add_const_le`,
     `MulChar.norm_sum_diagonal_add_const_le_pow_sub_one`).
   - Homogeneous diagonal sums invariant on $d$-th powers
     (`MulChar.norm_sum_diagonal_of_pow_eq_one_le`).
   - Homogeneous twisted diagonal sums (`MulChar.norm_sum_diagonal_mul_prod_le`,
     `MulChar.norm_sum_diagonal_mul_prod_le_pow`).

## Main declarations

- `MulChar.multiJacobiSum_snoc_eq_sum`, `MulChar.multiJacobiSum_snoc_of_eq_one`,
  `MulChar.norm_multiJacobiSum_snoc_le`
- `MulChar.sum_pow_fiber_eq_zero_or_exists`
- `MulChar.sum_diagonal_add_const_eq_sum_multiJacobiSum`,
  `MulChar.norm_sum_diagonal_add_const_le`, `MulChar.norm_sum_diagonal_add_const_le_pow_sub_one`
- `MulChar.norm_sum_diagonal_of_pow_eq_one_le`
- `MulChar.norm_sum_diagonal_mul_prod_le`, `MulChar.norm_sum_diagonal_mul_prod_le_pow`

## References

* Dragos Ghioca, Alina Ostafe, Sina Saleh, Igor E. Shparlinski, *On sparsity of representations
  of polynomials as linear combinations of exponential functions*, arXiv:2102.01949 (2021)
  (source licensed under CC BY 4.0).
-/

public section

namespace MulChar

open Finset

/-! ### 1. Affine Presentation and Uniform Weil Bound for Multivariable Jacobi Sums -/

section SnocJacobi

private lemma norm_apply_of_ne_zero {F : Type*} [Field F] [Finite F]
    (χ : MulChar F ℂ) {a : F} (ha : a ≠ 0) : ‖χ a‖ = 1 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hpow : χ a ^ Fintype.card Fˣ = 1 := by
    have h1 : (χ ^ Fintype.card Fˣ) (Units.mk0 a ha) = 1 := by
      rw [χ.pow_card_eq_one, one_apply_coe]
    rwa [pow_apply_coe, Units.val_mk0] at h1
  exact Complex.norm_eq_one_of_pow_eq_one hpow Fintype.card_ne_zero

private def piMulLeft {F : Type*} [Field F] {k : ℕ} (c : Fin k → F) (hc : ∀ i, c i ≠ 0) :
    (Fin k → F) ≃ (Fin k → F) where
  toFun v i := c i * v i
  invFun v i := (c i)⁻¹ * v i
  left_inv v := funext fun i ↦ inv_mul_cancel_left₀ (hc i) (v i)
  right_inv v := funext fun i ↦ mul_inv_cancel_left₀ (hc i) (v i)

private lemma one_le_card_real {F : Type*} [Field F] [Fintype F] :
    (1 : ℝ) ≤ (Fintype.card F : ℝ) := by
  exact_mod_cast Nat.one_le_of_lt Fintype.one_lt_card

private lemma sum_shift_eq_zero {F : Type*} [Field F] [Fintype F]
    {η : MulChar F ℂ} (hη : η ≠ 1) {a : F} (ha : a ≠ 0) (c : F) :
    ∑ y : F, η (c + a * y) = 0 := by
  simpa using ((Equiv.mulLeft₀ a ha).trans (Equiv.addLeft c)).sum_comp η |>.trans
    (MulChar.sum_eq_zero_of_ne_one hη)

/-- Affine presentation of `MulChar.multiJacobiSum (Fin.snoc χ η)` over a finite commutative
ring `A`: eliminating the last coordinate via $x_k = 1 - \sum_{i < k} v_i$ yields
$\sum_{v \in A^k} (\prod_{i < k} \chi_i(v_i)) \, \eta(1 - \sum_{i < k} v_i)$. -/
theorem multiJacobiSum_snoc_eq_sum {A R : Type*} [CommRing A] [Fintype A] [CommRing R] {k : ℕ}
    (χ : Fin k → MulChar A R) (η : MulChar A R) :
    multiJacobiSum (Fin.snoc χ η) =
      ∑ v : Fin k → A, (∏ i, χ i (v i)) * η (1 - ∑ i, v i) := by
  classical
  rw [multiJacobiSum_def, multiJacobiFiber_def]
  refine (Finset.sum_bij (fun (v : Fin k → A) _ ↦ Fin.snoc v (1 - ∑ i, v i))
    (fun v _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [Fin.sum_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last]⟩)
    (fun v₁ _ v₂ _ h ↦ funext fun i ↦ by
      have hi := congrFun h i.castSucc
      simpa [Fin.snoc_castSucc] using hi)
    (fun x hx ↦ ⟨Fin.init x, Finset.mem_univ _, by
      have hsum : ∑ i, x i = 1 := (Finset.mem_filter.mp hx).2
      rw [Fin.sum_univ_castSucc] at hsum
      ext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp only [Fin.snoc_last, Fin.init]
        exact (eq_sub_of_add_eq' hsum).symm
      · simp [Fin.snoc_castSucc, Fin.init]⟩)
    (fun v _ ↦ by
      rw [Fin.prod_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last])).symm

/-- Trivial-coordinate reduction for `MulChar.multiJacobiSum (Fin.snoc χ η)` over a finite
field `F`: if $\eta \ne 1$ and $\chi_{i_0} = 1$, then deleting coordinate $i_0$ negates the sum. -/
theorem multiJacobiSum_snoc_of_eq_one {F : Type*} [Field F] [Fintype F]
    {m : ℕ} {χ : Fin (m + 1) → MulChar F ℂ} {η : MulChar F ℂ}
    (hη : η ≠ 1) {i₀ : Fin (m + 1)} (hχ : χ i₀ = 1) :
    multiJacobiSum (Fin.snoc χ η) = -multiJacobiSum (Fin.snoc (χ ∘ i₀.succAbove) η) := by
  classical
  rw [multiJacobiSum_snoc_eq_sum, multiJacobiSum_snoc_eq_sum, ← sum_neg_distrib]
  let e := Fin.insertNthEquiv (fun _ : Fin (m + 1) ↦ F) i₀
  rw [← e.sum_comp, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun v _ ↦ ?_
  have hterm : ∀ x : F, (∏ i, χ i (e (x, v) i)) * η (1 - ∑ i, e (x, v) i) =
      (∏ j, χ (i₀.succAbove j) (v j)) * ((1 : MulChar F ℂ) x * η ((1 - ∑ j, v j) - x)) := fun x ↦ by
    rw [Fin.prod_univ_succAbove _ i₀, Fin.sum_univ_succAbove _ i₀]
    simp only [e, Fin.insertNthEquiv_apply, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove, hχ, sub_add_eq_sub_sub, sub_right_comm]
    ring
  simp_rw [hterm, ← mul_sum]
  have hinner : ∑ x : F, (1 : MulChar F ℂ) x * η ((1 - ∑ j, v j) - x) =
      -η (1 - ∑ j, v j) := by
    rw [← add_sum_erase _ _ (mem_univ (0 : F)), (1 : MulChar F ℂ).map_zero, zero_mul, zero_add]
    have hrest : ∑ x ∈ univ.erase (0 : F), (1 : MulChar F ℂ) x * η ((1 - ∑ j, v j) - x) =
        ∑ x ∈ univ.erase (0 : F), η ((1 - ∑ j, v j) - x) :=
      sum_congr rfl fun x hx ↦ by rw [one_apply (Ne.isUnit (mem_erase.mp hx).1), one_mul]
    rw [hrest, ← add_eq_zero_iff_eq_neg, add_comm]
    have h0 : ∑ x : F, η ((1 - ∑ j, v j) - x) = 0 := by
      simpa [sub_eq_add_neg] using
        sum_shift_eq_zero hη (neg_ne_zero.mpr one_ne_zero) (1 - ∑ j, v j)
    simpa [sub_zero] using
      (add_sum_erase univ (fun x : F ↦ η ((1 - ∑ j, v j) - x)) (mem_univ 0)).trans h0
  rw [hinner]; simp [Function.comp_apply]

/-- Uniform Weil archimedean upper bound for `MulChar.multiJacobiSum (Fin.snoc χ η)` over a
finite field `F`: whenever $\eta \ne 1$, without requiring any $\chi_i$ or the total product
to be nontrivial, $\|J(\chi_0, \dots, \chi_{k-1}, \eta)\| \le |F|^{k / 2}$. -/
theorem norm_multiJacobiSum_snoc_le {F : Type*} [Field F] [Fintype F]
    {k : ℕ} (χ : Fin k → MulChar F ℂ) {η : MulChar F ℂ} (hη : η ≠ 1) :
    ‖multiJacobiSum (Fin.snoc χ η)‖ ≤ (Fintype.card F : ℝ) ^ ((k : ℝ) / 2) := by
  induction k with
  | zero =>
    rw [multiJacobiSum_one_tuple, norm_one]
    simp
  | succ m ih =>
    by_cases hall : ∀ i : Fin (m + 1), χ i ≠ 1
    · have hnt : ∀ j : Fin (m + 2), (Fin.snoc χ η : Fin (m + 2) → MulChar F ℂ) j ≠ 1 := by
        intro j
        induction j using Fin.lastCases with
        | last => simpa [Fin.snoc_last] using hη
        | cast i => simpa [Fin.snoc_castSucc] using hall i
      have hle := norm_multiJacobiSum_le (Nat.succ_pos (m + 1)) hnt
      simpa [show ((m + 2 : ℕ) : ℝ) - 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring] using hle
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      rw [multiJacobiSum_snoc_of_eq_one hη hi₀, norm_neg]
      exact (ih (χ ∘ i₀.succAbove)).trans
        (Real.rpow_le_rpow_of_exponent_le one_le_card_real (by push_cast; linarith))

end SnocJacobi

/-! ### 2. Twisted Power-Fiber Dichotomy over Finite Fields -/

section TwistedPowerFiber

variable {F : Type*} [Field F] [Fintype F]

private lemma card_sub_one_pos : 0 < Fintype.card F - 1 :=
  Nat.sub_pos_of_lt Fintype.one_lt_card

private lemma bezout_pow_eq {G : Type*} [Group G] {g : G} {n : ℕ}
    (hord : orderOf g = n) (d t : ℕ) : ∃ x : G, x ^ d = g ^ (Nat.gcd d n * t) := by
  set δ := Nat.gcd d n
  have hbez : (δ : ℤ) = (d : ℤ) * Nat.gcdA d n + (n : ℤ) * Nat.gcdB d n := Nat.gcd_eq_gcd_ab d n
  have hgn : g ^ n = 1 := hord ▸ pow_orderOf_eq_one g
  refine ⟨g ^ (Nat.gcdA d n * (t : ℤ)), ?_⟩
  rw [← zpow_natCast g, ← zpow_natCast (g ^ _), ← zpow_mul]
  have hexp : (Nat.gcdA d n * (t : ℤ)) * (d : ℤ) =
      ((δ * t : ℕ) : ℤ) - (n : ℤ) * (Nat.gcdB d n * (t : ℤ)) := by
    push_cast; linear_combination -(t : ℤ) * hbez
  rw [hexp, zpow_sub, zpow_mul, zpow_natCast, zpow_natCast, hgn, one_zpow, inv_one, mul_one]

private lemma exists_generator_mulChar :
    ∃ χ₁ : MulChar F ℂ, orderOf χ₁ = Fintype.card F - 1 ∧
      ∀ χ : MulChar F ℂ, ∃ r < Fintype.card F - 1, χ = χ₁ ^ r := by
  classical
  obtain ⟨χ₁, hord⟩ := MulChar.exists_mulChar_orderOf F dvd_rfl
    (Complex.isPrimitiveRoot_exp _ card_sub_one_pos.ne')
  have _ : NeZero (Fintype.card Fˣ) := ⟨Fintype.card_ne_zero⟩
  have hcard : Nat.card (MulChar F ℂ) = Fintype.card F - 1 := by
    rw [Nat.card_congr (MulChar.equiv_rootsOfUnity F ℂ).toEquiv,
      Complex.card_rootsOfUnity, Fintype.card_units]
  let _ : Fintype (MulChar F ℂ) := Fintype.ofFinite (MulChar F ℂ)
  refine ⟨χ₁, hord, fun χ ↦ ?_⟩
  have hinj : Set.InjOn (fun r ↦ χ₁ ^ r) (range (Fintype.card F - 1)) := fun a ha b hb hab ↦
    pow_injOn_Iio_orderOf (hord.symm ▸ mem_range.mp ha) (hord.symm ▸ mem_range.mp hb) hab
  have hcard_img : ((range (Fintype.card F - 1)).image (fun r ↦ χ₁ ^ r)).card =
      Fintype.card (MulChar F ℂ) := by
    rw [card_image_of_injOn hinj, card_range, ← hcard, Nat.card_eq_fintype_card]
  obtain ⟨r, hr, rfl⟩ := mem_image.mp ((eq_univ_of_card _ hcard_img).symm ▸ mem_univ χ)
  exact ⟨r, mem_range.mp hr, rfl⟩

private lemma orderOf_apply_generator {χ₁ : MulChar F ℂ} (hord : orderOf χ₁ = Fintype.card F - 1)
    {g : Fˣ} (hg : ∀ u : Fˣ, u ∈ Subgroup.zpowers g) : orderOf (χ₁ g) = Fintype.card F - 1 := by
  refine orderOf_eq_of_pow_and_pow_div_prime ?_ (fun p hp hp_dvd h1 ↦ ?_)
  · rw [← pow_apply_coe, ← hord, pow_orderOf_eq_one, one_apply_coe]
  · have hpow : χ₁ ^ ((Fintype.card F - 1) / p) = 1 := by
      rw [MulChar.eq_iff hg]; rwa [pow_apply_coe, one_apply_coe]
    have hdvd : Fintype.card F - 1 ∣ (Fintype.card F - 1) / p := by
      have hdvd' := orderOf_dvd_of_pow_eq_one hpow; rwa [hord] at hdvd'
    exact (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (card_sub_one_pos (F := F)) hp_dvd) hp.pos)
      hdvd).not_gt (Nat.div_lt_self (card_sub_one_pos (F := F)) hp.one_lt)

private lemma card_pow_fiber_eq_sum_torsionFinset [DecidableEq F] {d : ℕ} (hd : 1 ≤ d)
    {u : F} (hu : u ≠ 0) :
    ((univ.filter fun x : F ↦ x ^ d = u).card : ℂ) = ∑ χ ∈ torsionFinset F ℂ d, χ u := by
  classical
  have h1 : (1 : MulChar F ℂ) ∈ torsionFinset F ℂ d := by rw [mem_torsionFinset, one_pow]
  rw [card_filter_pow_eq_one_add_sum_nontrivialTorsionFinset (by omega : 0 < d) u,
    nontrivialTorsionFinset_eq_erase, ← add_sum_erase _ _ h1, one_apply hu.isUnit]

/-- Global twisted power-fiber dichotomy over a finite field `F`: for every `1 ≤ d` and every
multiplicative character `ψ : MulChar F ℂ`, either `∑_{x^d = u} ψ(x) = 0` for all `u : F`, or
there exists `ψ₀ : MulChar F ℂ` with `∀ x : F, ψ x = ψ₀ (x ^ d)` such that
`∑_{x^d = u} ψ(x) = ∑ χ ∈ torsionFinset F ℂ d, (ψ₀ * χ) u` for all `u : F`. -/
theorem sum_pow_fiber_eq_zero_or_exists [DecidableEq F] {d : ℕ} (hd : 1 ≤ d) (ψ : MulChar F ℂ) :
    (∀ u : F, ∑ x ∈ univ.filter (fun x : F ↦ x ^ d = u), ψ x = 0) ∨
      ∃ ψ₀ : MulChar F ℂ, (∀ x : F, ψ x = ψ₀ (x ^ d)) ∧
        ∀ u : F, ∑ x ∈ univ.filter (fun x : F ↦ x ^ d = u), ψ x =
          ∑ χ ∈ torsionFinset F ℂ d, (ψ₀ * χ) u := by
  set n := Fintype.card F - 1
  set δ := Nat.gcd d n
  set m := n / δ
  have hδ_dvd_n : δ ∣ n := Nat.gcd_dvd_right d n
  have hδ_dvd_d : δ ∣ d := Nat.gcd_dvd_left d n
  have hmul : δ * m = n := Nat.mul_div_cancel' hδ_dvd_n
  have hm_pos : 0 < m := by nlinarith [card_sub_one_pos (F := F)]
  obtain ⟨χ₁, hord_χ, hgen_χ⟩ := exists_generator_mulChar (F := F)
  obtain ⟨a, _, ha⟩ := hgen_χ ψ
  by_cases hδa : δ ∣ a
  · right
    obtain ⟨t, rfl⟩ := hδa
    obtain ⟨ψ₀, hψ₀_pow⟩ := bezout_pow_eq hord_χ d t
    rw [← ha] at hψ₀_pow
    have hψ_eq : ∀ x : F, ψ x = ψ₀ (x ^ d) := fun x ↦ by
      rw [← hψ₀_pow, MulChar.pow_apply' ψ₀ (by omega : d ≠ 0), map_pow]
    refine ⟨ψ₀, hψ_eq, fun u ↦ ?_⟩
    by_cases hu : u = 0
    · subst hu
      have hfilt : univ.filter (fun x : F ↦ x ^ d = 0) = {0} := by
        ext x; simp [pow_eq_zero_iff (by omega : d ≠ 0)]
      rw [hfilt, sum_singleton, ψ.map_zero, (sum_eq_zero fun χ _ ↦ (ψ₀ * χ).map_zero).symm]
    · calc ∑ x ∈ univ.filter (fun x : F ↦ x ^ d = u), ψ x
        _ = ∑ _x ∈ univ.filter (fun x : F ↦ x ^ d = u), ψ₀ u :=
              sum_congr rfl fun x hx ↦ by rw [hψ_eq x, (mem_filter.mp hx).2]
        _ = ((univ.filter fun x : F ↦ x ^ d = u).card : ℂ) * ψ₀ u := by
              rw [sum_const, nsmul_eq_mul]
        _ = (∑ χ ∈ torsionFinset F ℂ d, χ u) * ψ₀ u := by
              rw [card_pow_fiber_eq_sum_torsionFinset hd hu]
        _ = ∑ χ ∈ torsionFinset F ℂ d, (ψ₀ * χ) u := by
              rw [sum_mul]; exact sum_congr rfl fun χ _ ↦ by rw [MulChar.mul_apply, mul_comm]
  · left
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hord_g : orderOf g = n := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
    have hord_val : orderOf (χ₁ g) = n := orderOf_apply_generator hord_χ hg
    let k₀ : Fˣ := g ^ m
    have hk₀_pow : (k₀ : F) ^ d = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← pow_mul]
      obtain ⟨q, hq⟩ := hδ_dvd_d
      have h1 : g ^ (m * d) = 1 := by
        rw [← orderOf_dvd_iff_pow_eq_one, hord_g, ← hmul]; exact ⟨q, by rw [hq]; ring⟩
      rw [h1, Units.val_one]
    have hψk₀ : ψ k₀ ≠ 1 := by
      intro h1
      rw [ha, pow_apply_coe, Units.val_pow_eq_pow_val, map_pow, ← pow_mul, mul_comm m a,
        ← orderOf_dvd_iff_pow_eq_one, hord_val, ← hmul] at h1
      exact hδa ((Nat.mul_dvd_mul_iff_right hm_pos).mp h1)
    intro u
    have hinv : ψ k₀ * ∑ x ∈ univ.filter (fun x : F ↦ x ^ d = u), ψ x =
        ∑ x ∈ univ.filter (fun x : F ↦ x ^ d = u), ψ x := by
      rw [mul_sum]
      refine sum_bij (fun x _ ↦ (k₀ : F) * x)
        (fun x hx ↦ mem_filter.mpr ⟨mem_univ _, by
          rw [mul_pow, hk₀_pow, one_mul, (mem_filter.mp hx).2]⟩)
        (fun _ _ _ _ h ↦ mul_left_cancel₀ k₀.ne_zero h)
        (fun y hy ↦ ⟨(k₀⁻¹ : Fˣ) * y, mem_filter.mpr ⟨mem_univ _, by
          rw [mul_pow, Units.val_inv_eq_inv_val, inv_pow, hk₀_pow, inv_one, one_mul,
            (mem_filter.mp hy).2]⟩, by simp⟩)
        (fun x _ ↦ (map_mul ψ (k₀ : F) x).symm)
    exact eq_zero_of_mul_eq_self_left hψk₀ hinv

end TwistedPowerFiber

/-! ### 3. Weil Bounds for Affine, Homogeneous, and Twisted Diagonal Character Sums -/

section DiagonalCharacterSums

variable {F : Type*} [Field F] [Fintype F]

private lemma sum_pi_pow_fiber [DecidableEq F] {k d : ℕ}
    (g : (Fin k → F) → ℂ) (f : Fin k → F → ℂ) :
    ∑ y : Fin k → F, g (fun i ↦ (y i) ^ d) * ∏ i, f i (y i) =
      ∑ u : Fin k → F, g u * ∏ i, ∑ x ∈ univ.filter (fun x : F ↦ x ^ d = u i), f i x := by
  rw [← sum_fiberwise_of_maps_to (g := fun y : Fin k → F ↦ fun i ↦ (y i) ^ d)
    (fun _ _ ↦ mem_univ _)]
  refine sum_congr rfl fun u _ ↦ ?_
  have hset : univ.filter (fun y : Fin k → F ↦ (fun i ↦ (y i) ^ d) = u) =
      Fintype.piFinset (fun i : Fin k ↦ univ.filter fun x : F ↦ x ^ d = u i) := by
    ext y; simp [Fintype.mem_piFinset, funext_iff]
  calc ∑ y ∈ univ.filter (fun y : Fin k → F ↦ (fun i ↦ (y i) ^ d) = u),
          g (fun i ↦ (y i) ^ d) * ∏ i, f i (y i)
    _ = ∑ y ∈ univ.filter (fun y : Fin k → F ↦ (fun i ↦ (y i) ^ d) = u),
          g u * ∏ i, f i (y i) :=
          sum_congr rfl fun y hy ↦ by rw [(mem_filter.mp hy).2]
    _ = g u * ∑ y ∈ Fintype.piFinset (fun i : Fin k ↦ univ.filter fun x : F ↦ x ^ d = u i),
          ∏ i, f i (y i) := by rw [← mul_sum, hset]
    _ = g u * ∏ i, ∑ x ∈ univ.filter (fun x : F ↦ x ^ d = u i), f i x := by
          rw [Finset.prod_univ_sum]

private lemma sum_prod_mul_eta_eq_multiJacobiSum {n : ℕ} (χ : Fin n → MulChar F ℂ)
    (η : MulChar F ℂ) {a : Fin n → F} (ha : ∀ i, a i ≠ 0) {a₀ : F} (ha₀ : a₀ ≠ 0) :
    ∑ u : Fin n → F, (∏ i, χ i (u i)) * η (a₀ + ∑ i, a i * u i) =
      η a₀ * (∏ i, χ i (-a₀ / a i)) * multiJacobiSum (Fin.snoc χ η) := by
  rw [← (piMulLeft (fun i ↦ -a₀ / a i) (fun i ↦ div_ne_zero (neg_ne_zero.mpr ha₀) (ha i))).sum_comp,
    multiJacobiSum_snoc_eq_sum, mul_sum]
  refine sum_congr rfl fun v _ ↦ ?_
  have hlin : a₀ + ∑ i : Fin n, a i * (-a₀ / a i * v i) = a₀ * (1 - ∑ i : Fin n, v i) := by
    have hterm : ∀ i : Fin n, a i * (-a₀ / a i * v i) = -(a₀ * v i) := fun i ↦ by
      have := ha i; field_simp
    simp_rw [hterm, sum_neg_distrib, ← mul_sum]; ring
  simp only [piMulLeft, Equiv.coe_fn_mk, hlin, map_mul, prod_mul_distrib]
  ring

private lemma norm_sum_pi_multiJacobiSum_le {k : ℕ} {η : MulChar F ℂ} (hη : η ≠ 1)
    {a : Fin k → F} (ha : ∀ i, a i ≠ 0) {a₀ : F} (ha₀ : a₀ ≠ 0)
    (S : Finset (MulChar F ℂ)) (ψ : Fin k → MulChar F ℂ) :
    ‖∑ θ : Fin k → S, η a₀ * (∏ i, (ψ i * (θ i : MulChar F ℂ)) (-a₀ / a i)) *
        multiJacobiSum (Fin.snoc (fun i ↦ ψ i * (θ i : MulChar F ℂ)) η)‖ ≤
      (S.card : ℝ) ^ k * (Fintype.card F : ℝ) ^ ((k : ℝ) / 2) := by
  have hterm : ∀ θ : Fin k → S,
      ‖η a₀ * (∏ i, (ψ i * (θ i : MulChar F ℂ)) (-a₀ / a i)) *
          multiJacobiSum (Fin.snoc (fun i ↦ ψ i * (θ i : MulChar F ℂ)) η)‖ ≤
        (Fintype.card F : ℝ) ^ ((k : ℝ) / 2) := fun θ ↦ by
    rw [norm_mul, norm_mul, norm_apply_of_ne_zero η ha₀, one_mul, norm_prod,
      prod_eq_one fun i _ ↦ norm_apply_of_ne_zero _ (div_ne_zero (neg_ne_zero.mpr ha₀) (ha i)),
      one_mul]
    exact norm_multiJacobiSum_snoc_le (fun i ↦ ψ i * (θ i : MulChar F ℂ)) hη
  calc ‖∑ θ : Fin k → S, η a₀ * (∏ i, (ψ i * (θ i : MulChar F ℂ)) (-a₀ / a i)) *
          multiJacobiSum (Fin.snoc (fun i ↦ ψ i * (θ i : MulChar F ℂ)) η)‖
    _ ≤ ∑ _θ : Fin k → S, (Fintype.card F : ℝ) ^ ((k : ℝ) / 2) :=
          (norm_sum_le _ _).trans (sum_le_sum fun θ _ ↦ hterm θ)
    _ = (S.card : ℝ) ^ k * (Fintype.card F : ℝ) ^ ((k : ℝ) / 2) := by
          simp [Fintype.card_coe, Fintype.card_fin]

private lemma sum_subset_prod_mul_eta_eq_zero {n : ℕ} {η : MulChar F ℂ} (hη : η ≠ 1)
    {a : Fin n → F} (ha : ∀ i, a i ≠ 0) (a₀ : F) (f : Fin n → F → ℂ)
    {s : Finset (Fin n)} (hs : s ≠ univ) :
    ∑ u : Fin n → F, (∏ i ∈ s, f i (u i)) * η (a₀ + ∑ i, a i * u i) = 0 := by
  classical
  have hex : ∃ i₀ : Fin n, i₀ ∉ s := by
    by_contra hall; push Not at hall; exact hs (eq_univ_iff_forall.mpr hall)
  obtain ⟨i₀, hi₀⟩ := hex
  let e := Equiv.piSplitAt i₀ (fun _ : Fin n ↦ F)
  rw [← e.symm.sum_comp, Fintype.sum_prod_type_right]
  refine sum_eq_zero fun u' _ ↦ ?_
  have hprod_indep : ∀ y : F, ∏ i ∈ s, f i (e.symm (y, u') i) = ∏ i ∈ s, f i (e.symm (0, u') i) :=
    fun y ↦ prod_congr rfl fun i hi ↦ by
      have hne : i ≠ i₀ := fun h ↦ hi₀ (h ▸ hi)
      simp [e, Equiv.piSplitAt_symm_apply, hne]
  have hsum_split : ∀ y : F, a₀ + ∑ i, a i * e.symm (y, u') i =
      (a₀ + ∑ i ∈ univ.erase i₀, a i * e.symm (0, u') i) + a i₀ * y := fun y ↦ by
    rw [← add_sum_erase _ _ (mem_univ i₀)]
    have hrest : ∑ i ∈ univ.erase i₀, a i * e.symm (y, u') i =
        ∑ i ∈ univ.erase i₀, a i * e.symm (0, u') i :=
      sum_congr rfl fun i hi ↦ by simp [e, Equiv.piSplitAt_symm_apply, (mem_erase.mp hi).1]
    rw [show e.symm (y, u') i₀ = y by simp [e], hrest]; ring
  simp_rw [hprod_indep, hsum_split, ← mul_sum]
  rw [sum_shift_eq_zero hη (ha i₀), mul_zero]

/-- Exact expansion of an affine diagonal character sum over a finite field `F` in terms of
canonical multivariable Jacobi sums over `nontrivialTorsionFinset F ℂ d`. -/
theorem sum_diagonal_add_const_eq_sum_multiJacobiSum {η : MulChar F ℂ} (hη : η ≠ 1)
    {n d : ℕ} (hd : 1 ≤ d) {a : Fin n → F} (ha : ∀ i, a i ≠ 0) {a₀ : F} (ha₀ : a₀ ≠ 0) :
    ∑ x : Fin n → F, η (a₀ + ∑ i, a i * (x i) ^ d) =
      ∑ χ : Fin n → nontrivialTorsionFinset F ℂ d,
        η a₀ * (∏ i, (χ i : MulChar F ℂ) (-a₀ / a i)) *
          multiJacobiSum (Fin.snoc (fun i ↦ (χ i : MulChar F ℂ)) η) := by
  classical
  have hfiber : ∑ x : Fin n → F, η (a₀ + ∑ i, a i * (x i) ^ d) =
      ∑ u : Fin n → F, (∏ i : Fin n, ((univ.filter fun y : F ↦ y ^ d = u i).card : ℂ)) *
        η (a₀ + ∑ i, a i * u i) := by
    have h := sum_pi_pow_fiber (d := d) (fun u : Fin n → F ↦ η (a₀ + ∑ i, a i * u i))
      (fun _ _ ↦ (1 : ℂ))
    simp only [prod_const_one, mul_one, sum_const, nsmul_eq_mul] at h
    rw [h]; exact sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hfiber]
  have hprod_add : ∀ u : Fin n → F,
      (∏ i : Fin n, ((univ.filter fun y : F ↦ y ^ d = u i).card : ℂ)) =
        ∑ s ∈ (univ : Finset (Fin n)).powerset,
          ∏ i ∈ s, ∑ χ ∈ nontrivialTorsionFinset F ℂ d, χ (u i) := fun u ↦ by
    have h1 : ∀ i : Fin n, ((univ.filter fun y : F ↦ y ^ d = u i).card : ℂ) =
        (∑ χ ∈ nontrivialTorsionFinset F ℂ d, χ (u i)) + 1 := fun i ↦ by
      convert (card_filter_pow_eq_one_add_sum_nontrivialTorsionFinset
        (by omega : 0 < d) (u i)).trans (add_comm _ _)
    simp_rw [h1]; rw [Finset.prod_add]
    exact sum_congr rfl fun _ _ ↦ by rw [prod_const_one, mul_one]
  simp_rw [hprod_add, sum_mul]
  rw [sum_comm, ← add_sum_erase _ _ (mem_powerset.mpr (Subset.refl (univ : Finset (Fin n)))),
    show ∑ s ∈ (univ : Finset (Fin n)).powerset.erase univ,
      ∑ u : Fin n → F, (∏ i ∈ s, ∑ χ ∈ nontrivialTorsionFinset F ℂ d, χ (u i)) *
        η (a₀ + ∑ i, a i * u i) = 0 from sum_eq_zero fun s hs ↦
          sum_subset_prod_mul_eta_eq_zero hη ha a₀
            (fun _ y ↦ ∑ χ ∈ nontrivialTorsionFinset F ℂ d, χ y) (mem_erase.mp hs).1,
    add_zero]
  have hexpand : ∀ u : Fin n → F,
      (∏ i : Fin n, ∑ χ ∈ nontrivialTorsionFinset F ℂ d, χ (u i)) =
        ∑ χ : Fin n → nontrivialTorsionFinset F ℂ d, ∏ i : Fin n, (χ i : MulChar F ℂ) (u i) := by
    intro u
    rw [← Fintype.prod_sum
      (fun i (χ : nontrivialTorsionFinset F ℂ d) ↦ (χ : MulChar F ℂ) (u i))]
    exact prod_congr rfl fun i _ ↦ (Finset.sum_coe_sort _ (fun χ : MulChar F ℂ ↦ χ (u i))).symm
  simp_rw [hexpand, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun χ _ ↦
    sum_prod_mul_eta_eq_multiJacobiSum (fun i ↦ (χ i : MulChar F ℂ)) η ha ha₀

/-- Elementary Weil bound for affine diagonal multiplicative character sums over a finite field
`F`: for `η ≠ 1`, `1 ≤ d`, nonzero `a₀` and `a i`,
`‖∑ x : Fin n → F, η (a₀ + ∑ i, a i * (x i) ^ d)‖ ≤ (gcd(d, |F| - 1) - 1) ^ n * |F| ^ (n / 2)`. -/
theorem norm_sum_diagonal_add_const_le {η : MulChar F ℂ} (hη : η ≠ 1) {n d : ℕ} (hd : 1 ≤ d)
    {a : Fin n → F} (ha : ∀ i, a i ≠ 0) {a₀ : F} (ha₀ : a₀ ≠ 0) :
    ‖∑ x : Fin n → F, η (a₀ + ∑ i, a i * (x i) ^ d)‖ ≤
      ((Nat.gcd d (Fintype.card F - 1) - 1 : ℕ) : ℝ) ^ n *
        (Fintype.card F : ℝ) ^ ((n : ℝ) / 2) := by
  rw [sum_diagonal_add_const_eq_sum_multiJacobiSum hη hd ha ha₀]
  have h := norm_sum_pi_multiJacobiSum_le hη ha ha₀ (nontrivialTorsionFinset F ℂ d) (fun _ ↦ 1)
  simpa [card_nontrivialTorsionFinset_complex d] using h

/-- Degree-only Weil bound for affine diagonal multiplicative character sums over a finite field
`F`: for `η ≠ 1`, `1 ≤ d`, nonzero `a₀` and `a i`,
`‖∑ x : Fin n → F, η (a₀ + ∑ i, a i * (x i) ^ d)‖ ≤ (d - 1) ^ n * |F| ^ (n / 2)`. -/
theorem norm_sum_diagonal_add_const_le_pow_sub_one {η : MulChar F ℂ} (hη : η ≠ 1) {n d : ℕ}
    (hd : 1 ≤ d) {a : Fin n → F} (ha : ∀ i, a i ≠ 0) {a₀ : F} (ha₀ : a₀ ≠ 0) :
    ‖∑ x : Fin n → F, η (a₀ + ∑ i, a i * (x i) ^ d)‖ ≤
      ((d - 1 : ℕ) : ℝ) ^ n * (Fintype.card F : ℝ) ^ ((n : ℝ) / 2) := by
  refine (norm_sum_diagonal_add_const_le hη hd ha ha₀).trans ?_
  have hle : Nat.gcd d (Fintype.card F - 1) - 1 ≤ d - 1 :=
    Nat.sub_le_sub_right (Nat.gcd_le_left _ (by omega : 0 < d)) 1
  gcongr

private lemma norm_sum_diagonal_of_pow_eq_one_le_aux {η : MulChar F ℂ} (hη : η ≠ 1)
    {d : ℕ} (hd : 1 ≤ d) (hpow : ∀ x : F, x ≠ 0 → η (x ^ d) = 1) :
    ∀ (k : ℕ) (a : Fin (k + 1) → F), (∀ i, a i ≠ 0) →
      ‖∑ x : Fin (k + 1) → F, η (∑ i, a i * (x i) ^ d)‖ ≤
        (d : ℝ) ^ k * (Fintype.card F - 1 : ℝ) * (Fintype.card F : ℝ) ^ ((k : ℝ) / 2) := by
  classical
  intro k
  induction k with
  | zero =>
    intro a ha
    have h1 : ∑ x : Fin 1 → F, η (∑ i, a i * (x i) ^ d) = ∑ x : F, η (a 0 * x ^ d) := by
      rw [← (Equiv.funUnique (Fin 1) F).symm.sum_comp]; exact sum_congr rfl fun _ _ ↦ by simp
    rw [h1, ← add_sum_erase _ _ (mem_univ (0 : F)), zero_pow (by omega : d ≠ 0), mul_zero,
      η.map_zero, zero_add]
    have hconst : ∑ x ∈ univ.erase (0 : F), η (a 0 * x ^ d) =
        ((univ.erase (0 : F)).card : ℂ) * η (a 0) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun x hx ↦ by rw [map_mul, hpow x (mem_erase.mp hx).1, mul_one]
    rw [hconst, norm_mul, norm_apply_of_ne_zero η (ha 0), mul_one, Complex.norm_natCast,
      card_erase_of_mem (mem_univ 0), card_univ,
      Nat.cast_sub (Nat.one_le_of_lt Fintype.one_lt_card), Nat.cast_one]
    simp
  | succ k ih =>
    intro a ha
    let e := Fin.consEquiv (fun _ : Fin (k + 2) ↦ F)
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have hsplit : ∀ (x₀ : F) (x' : Fin (k + 1) → F),
        η (∑ i, a i * e (x₀, x') i ^ d) =
          η (a 0 * x₀ ^ d + ∑ j : Fin (k + 1), Fin.tail a j * (x' j) ^ d) := fun x₀ x' ↦ by
      rw [Fin.sum_univ_succ]; simp [e, Fin.cons_zero, Fin.cons_succ, Fin.tail]
    simp_rw [hsplit]
    rw [← add_sum_erase _ _ (mem_univ (0 : F))]
    have hzero : ∑ x' : Fin (k + 1) → F,
        η (a 0 * (0 : F) ^ d + ∑ j, Fin.tail a j * (x' j) ^ d) =
        ∑ x' : Fin (k + 1) → F, η (∑ j, Fin.tail a j * (x' j) ^ d) := by
      simp [zero_pow (by omega : d ≠ 0)]
    have hnonzero : ∑ x₀ ∈ univ.erase (0 : F), ∑ x' : Fin (k + 1) → F,
        η (a 0 * x₀ ^ d + ∑ j, Fin.tail a j * (x' j) ^ d) =
        ((univ.erase (0 : F)).card : ℂ) *
          ∑ y : Fin (k + 1) → F, η (a 0 + ∑ j, Fin.tail a j * (y j) ^ d) := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun x₀ hx₀ ↦ ?_
      have hx₀_ne : x₀ ≠ 0 := (mem_erase.mp hx₀).1
      rw [← (piMulLeft (fun _ : Fin (k + 1) ↦ x₀) (fun _ ↦ hx₀_ne)).sum_comp]
      refine sum_congr rfl fun y _ ↦ ?_
      have hfac : a 0 * x₀ ^ d + ∑ j : Fin (k + 1), Fin.tail a j * (x₀ * y j) ^ d =
          x₀ ^ d * (a 0 + ∑ j : Fin (k + 1), Fin.tail a j * (y j) ^ d) := by
        simp_rw [mul_pow, mul_left_comm (Fin.tail a _) (x₀ ^ d), ← mul_sum]; ring
      simp only [piMulLeft, Equiv.coe_fn_mk, hfac, map_mul, hpow x₀ hx₀_ne, one_mul]
    rw [hzero, hnonzero]
    have hcard_erase : ‖((univ.erase (0 : F)).card : ℂ)‖ = (Fintype.card F - 1 : ℝ) := by
      rw [Complex.norm_natCast, card_erase_of_mem (mem_univ 0), card_univ,
        Nat.cast_sub (Nat.one_le_of_lt Fintype.one_lt_card), Nat.cast_one]
    have hq_le : (Fintype.card F : ℝ) ^ ((k : ℝ) / 2) ≤
        (Fintype.card F : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le one_le_card_real (by push_cast; linarith)
    have hcard_nn : (0 : ℝ) ≤ (Fintype.card F - 1 : ℝ) := by linarith [one_le_card_real (F := F)]
    have hpow_le : ((d - 1 : ℕ) : ℝ) ^ (k + 1) ≤ ((d : ℝ) - 1) * (d : ℝ) ^ k := by
      rw [pow_succ', Nat.cast_sub hd, Nat.cast_one]
      have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd1 (by linarith) k) hd1
    have hterm1 := (ih (Fin.tail a) (fun j ↦ ha j.succ)).trans
      (mul_le_mul_of_nonneg_left hq_le (mul_nonneg (by positivity) hcard_nn))
    have haff := norm_sum_diagonal_add_const_le_pow_sub_one hη hd (fun j ↦ ha j.succ) (ha 0)
    have hterm2 : ‖((univ.erase (0 : F)).card : ℂ) *
          ∑ y : Fin (k + 1) → F, η (a 0 + ∑ j, Fin.tail a j * (y j) ^ d)‖ ≤
        ((d : ℝ) - 1) * (d : ℝ) ^ k * (Fintype.card F - 1 : ℝ) *
          (Fintype.card F : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) := by
      rw [norm_mul, hcard_erase]
      exact ((mul_le_mul_of_nonneg_left haff hcard_nn).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hpow_le
          (Real.rpow_nonneg (Nat.cast_nonneg (Fintype.card F)) (((k + 1 : ℕ) : ℝ) / 2)))
        hcard_nn)).trans_eq (by ring)
    exact ((norm_add_le _ _).trans (add_le_add hterm1 hterm2)).trans_eq (by rw [pow_succ']; ring)

/-- Weil bound for a pure homogeneous diagonal character sum when `η` is invariant on nonzero
`d`-th powers (`∀ x ≠ 0, η (x ^ d) = 1`): for `η ≠ 1`, `1 ≤ m`, `2 ≤ d`, and `∀ i, a i ≠ 0`,
`‖∑ x : Fin m → F, η (∑ i, a i * (x i) ^ d)‖ ≤ d ^ (m - 1) * (|F| - 1) * |F| ^ ((m - 1) / 2)`. -/
theorem norm_sum_diagonal_of_pow_eq_one_le {η : MulChar F ℂ} (hη : η ≠ 1)
    {m d : ℕ} (hm : 1 ≤ m) (hd : 2 ≤ d) (hpow : ∀ x : F, x ≠ 0 → η (x ^ d) = 1)
    {a : Fin m → F} (ha : ∀ i, a i ≠ 0) :
    ‖∑ x : Fin m → F, η (∑ i, a i * (x i) ^ d)‖ ≤
      (d : ℝ) ^ (m - 1) * (Fintype.card F - 1 : ℝ) *
        (Fintype.card F : ℝ) ^ (((m : ℝ) - 1) / 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  simpa [Nat.add_sub_cancel] using
    norm_sum_diagonal_of_pow_eq_one_le_aux hη (by omega : 1 ≤ d) hpow k a ha

private lemma norm_sum_affine_diagonal_mul_prod_le {η : MulChar F ℂ} (hη : η ≠ 1)
    {k d : ℕ} (hd : 1 ≤ d) {a : Fin k → F} (ha : ∀ i, a i ≠ 0) {a₀ : F} (ha₀ : a₀ ≠ 0)
    (χ : Fin k → MulChar F ℂ) :
    ‖∑ y : Fin k → F, η (a₀ + ∑ i, a i * (y i) ^ d) * ∏ i, χ i (y i)‖ ≤
      (Nat.gcd d (Fintype.card F - 1) : ℝ) ^ k * (Fintype.card F : ℝ) ^ ((k : ℝ) / 2) := by
  classical
  rw [sum_pi_pow_fiber (d := d) (fun u : Fin k → F ↦ η (a₀ + ∑ i, a i * u i)) (fun i x ↦ χ i x)]
  by_cases hzero : ∃ i₀ : Fin k, ∀ u : F, ∑ x ∈ univ.filter (fun x : F ↦ x ^ d = u), χ i₀ x = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    rw [sum_eq_zero fun u _ ↦ by rw [prod_eq_zero (mem_univ i₀) (hi₀ (u i₀)), mul_zero], norm_zero]
    positivity
  · push Not at hzero
    have hexists : ∀ i : Fin k, ∃ ψ₀ : MulChar F ℂ, ∀ u : F,
        ∑ x ∈ univ.filter (fun x : F ↦ x ^ d = u), χ i x =
          ∑ θ ∈ torsionFinset F ℂ d, (ψ₀ * θ) u := fun i ↦ by
      rcases sum_pow_fiber_eq_zero_or_exists hd (χ i) with h0 | ⟨ψ₀, _, hψ₀⟩
      · obtain ⟨u, hu⟩ := hzero i; exact absurd (h0 u) hu
      · exact ⟨ψ₀, hψ₀⟩
    choose ψ₀ hψ₀ using hexists
    simp_rw [hψ₀]
    have hexpand : ∀ u : Fin k → F,
        (∏ i : Fin k, ∑ θ ∈ torsionFinset F ℂ d, (ψ₀ i * θ) (u i)) =
          ∑ θ : Fin k → torsionFinset F ℂ d,
            ∏ i : Fin k, (ψ₀ i * (θ i : MulChar F ℂ)) (u i) := by
      intro u
      rw [← Fintype.prod_sum
        (fun i (θ : torsionFinset F ℂ d) ↦ (ψ₀ i * (θ : MulChar F ℂ)) (u i))]
      exact prod_congr rfl fun i _ ↦ (Finset.sum_coe_sort _ (fun θ ↦ (ψ₀ i * θ) (u i))).symm
    simp_rw [hexpand, mul_sum]
    rw [sum_comm]
    have heval : ∀ θ : Fin k → torsionFinset F ℂ d,
        ∑ u : Fin k → F, η (a₀ + ∑ i, a i * u i) * ∏ i, (ψ₀ i * (θ i : MulChar F ℂ)) (u i) =
        η a₀ * (∏ i, (ψ₀ i * (θ i : MulChar F ℂ)) (-a₀ / a i)) *
          multiJacobiSum (Fin.snoc (fun i ↦ ψ₀ i * (θ i : MulChar F ℂ)) η) := fun θ ↦ by
      simpa [mul_comm] using
        sum_prod_mul_eta_eq_multiJacobiSum (fun i ↦ ψ₀ i * (θ i : MulChar F ℂ)) η ha ha₀
    simp_rw [heval]
    have hbound := norm_sum_pi_multiJacobiSum_le hη ha ha₀ (torsionFinset F ℂ d) ψ₀
    rwa [card_torsionFinset_complex d] at hbound

/-- Weil bound for a homogeneous twisted diagonal character sum over a finite field `F`: for
`η ≠ 1`, `1 ≤ m`, `1 ≤ d`, nonzero `a i`, and arbitrary multiplicative characters
`χ : Fin m → MulChar F ℂ`, the sum `∑ x, η (∑ i, a i * (x i) ^ d) * ∏ i, χ i (x i)` has norm
at most `gcd(d, |F| - 1) ^ (m - 1) * (|F| - 1) * |F| ^ ((m - 1) / 2)`. -/
theorem norm_sum_diagonal_mul_prod_le {η : MulChar F ℂ} (hη : η ≠ 1) {m d : ℕ} (hm : 1 ≤ m)
    (hd : 1 ≤ d) {a : Fin m → F} (ha : ∀ i, a i ≠ 0) (χ : Fin m → MulChar F ℂ) :
    ‖∑ x : Fin m → F, η (∑ i, a i * (x i) ^ d) * ∏ i, χ i (x i)‖ ≤
      (Nat.gcd d (Fintype.card F - 1) : ℝ) ^ (m - 1) * (Fintype.card F - 1 : ℝ) *
        (Fintype.card F : ℝ) ^ (((m : ℝ) - 1) / 2) := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let e := Fin.consEquiv (fun _ : Fin (k + 1) ↦ F)
  rw [← e.sum_comp, Fintype.sum_prod_type]
  have hsplit : ∀ (x₀ : F) (x' : Fin k → F),
      η (∑ i, a i * e (x₀, x') i ^ d) * ∏ i, χ i (e (x₀, x') i) =
        η (a 0 * x₀ ^ d + ∑ j, Fin.tail a j * (x' j) ^ d) *
          (χ 0 x₀ * ∏ j, Fin.tail χ j (x' j)) := fun x₀ x' ↦ by
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ]; simp [e, Fin.cons_zero, Fin.cons_succ, Fin.tail]
  simp_rw [hsplit]
  rw [← add_sum_erase _ _ (mem_univ (0 : F)),
    show ∑ x' : Fin k → F, η (a 0 * (0 : F) ^ d + ∑ j, Fin.tail a j * (x' j) ^ d) *
      (χ 0 0 * ∏ j, Fin.tail χ j (x' j)) = 0 by simp, zero_add]
  have hfactor : ∑ x₀ ∈ univ.erase (0 : F), ∑ x' : Fin k → F,
      η (a 0 * x₀ ^ d + ∑ j, Fin.tail a j * (x' j) ^ d) *
        (χ 0 x₀ * ∏ j, Fin.tail χ j (x' j)) =
      (∑ x₀ ∈ univ.erase (0 : F), η (x₀ ^ d) * ∏ i : Fin (k + 1), χ i x₀) *
        ∑ y : Fin k → F,
          η (a 0 + ∑ j, Fin.tail a j * (y j) ^ d) * ∏ j, Fin.tail χ j (y j) := by
    rw [sum_mul]
    refine sum_congr rfl fun x₀ hx₀ ↦ ?_
    have hx₀_ne : x₀ ≠ 0 := (mem_erase.mp hx₀).1
    rw [← (piMulLeft (fun _ : Fin k ↦ x₀) (fun _ ↦ hx₀_ne)).sum_comp, mul_sum]
    refine sum_congr rfl fun y _ ↦ ?_
    have hfac : a 0 * x₀ ^ d + ∑ j : Fin k, Fin.tail a j * (x₀ * y j) ^ d =
        x₀ ^ d * (a 0 + ∑ j : Fin k, Fin.tail a j * (y j) ^ d) := by
      simp_rw [mul_pow, mul_left_comm (Fin.tail a _) (x₀ ^ d), ← mul_sum]; ring
    change η (a 0 * x₀ ^ d + ∑ j, Fin.tail a j * (x₀ * y j) ^ d) *
        (χ 0 x₀ * ∏ j, Fin.tail χ j (x₀ * y j)) = _
    rw [hfac, map_mul, Fin.prod_univ_succ]
    simp_rw [map_mul, prod_mul_distrib]
    change η (x₀ ^ d) * η (a 0 + ∑ j, Fin.tail a j * (y j) ^ d) *
        (χ 0 x₀ * ((∏ j, Fin.tail χ j x₀) * ∏ j, Fin.tail χ j (y j))) =
      η (x₀ ^ d) * (χ 0 x₀ * ∏ j, Fin.tail χ j x₀) *
        (η (a 0 + ∑ j, Fin.tail a j * (y j) ^ d) * ∏ j, Fin.tail χ j (y j))
    ring
  rw [hfactor, norm_mul]
  have hfirst : ‖∑ x₀ ∈ univ.erase (0 : F), η (x₀ ^ d) * ∏ i : Fin (k + 1), χ i x₀‖ ≤
      (Fintype.card F - 1 : ℝ) := by
    calc ‖∑ x₀ ∈ univ.erase (0 : F), η (x₀ ^ d) * ∏ i : Fin (k + 1), χ i x₀‖
      _ ≤ ∑ x₀ ∈ univ.erase (0 : F), ‖η (x₀ ^ d) * ∏ i : Fin (k + 1), χ i x₀‖ := norm_sum_le _ _
      _ = ∑ _x₀ ∈ univ.erase (0 : F), (1 : ℝ) := sum_congr rfl fun x₀ hx₀ ↦ by
            have hx₀_ne : x₀ ≠ 0 := (mem_erase.mp hx₀).1
            rw [norm_mul, norm_apply_of_ne_zero η (pow_ne_zero d hx₀_ne), one_mul, norm_prod,
              prod_eq_one fun i _ ↦ norm_apply_of_ne_zero (χ i) hx₀_ne]
      _ = (Fintype.card F - 1 : ℝ) := by
            rw [sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem (mem_univ 0), card_univ,
              Nat.cast_sub (Nat.one_le_of_lt Fintype.one_lt_card), Nat.cast_one]
  have hsecond := norm_sum_affine_diagonal_mul_prod_le hη hd (fun j ↦ ha j.succ) (ha 0) (Fin.tail χ)
  have hmul_le := mul_le_mul hfirst hsecond (norm_nonneg _)
    (by linarith [one_le_card_real (F := F)])
  have hrhs : (Fintype.card F - 1 : ℝ) *
      ((Nat.gcd d (Fintype.card F - 1) : ℝ) ^ k * (Fintype.card F : ℝ) ^ ((k : ℝ) / 2)) =
      (Nat.gcd d (Fintype.card F - 1) : ℝ) ^ (k + 1 - 1) * (Fintype.card F - 1 : ℝ) *
        (Fintype.card F : ℝ) ^ ((((k + 1 : ℕ) : ℝ) - 1) / 2) := by
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]; ring
  exact hmul_le.trans_eq hrhs

/-- Degree-only Weil bound for a homogeneous twisted diagonal character sum over a finite field
`F`: for `η ≠ 1`, `1 ≤ m`, `1 ≤ d`, nonzero `a i`, and arbitrary multiplicative characters
`χ : Fin m → MulChar F ℂ`, the sum `∑ x, η (∑ i, a i * (x i) ^ d) * ∏ i, χ i (x i)` has norm
at most `d ^ (m - 1) * (|F| - 1) * |F| ^ ((m - 1) / 2)`. -/
theorem norm_sum_diagonal_mul_prod_le_pow {η : MulChar F ℂ} (hη : η ≠ 1) {m d : ℕ} (hm : 1 ≤ m)
    (hd : 1 ≤ d) {a : Fin m → F} (ha : ∀ i, a i ≠ 0) (χ : Fin m → MulChar F ℂ) :
    ‖∑ x : Fin m → F, η (∑ i, a i * (x i) ^ d) * ∏ i, χ i (x i)‖ ≤
      (d : ℝ) ^ (m - 1) * (Fintype.card F - 1 : ℝ) *
        (Fintype.card F : ℝ) ^ (((m : ℝ) - 1) / 2) := by
  refine (norm_sum_diagonal_mul_prod_le hη hm hd ha χ).trans ?_
  have hpow_le : (Nat.gcd d (Fintype.card F - 1) : ℝ) ^ (m - 1) ≤ (d : ℝ) ^ (m - 1) := by
    exact_mod_cast Nat.pow_le_pow_left (Nat.gcd_le_left _ (by omega : 0 < d)) (m - 1)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hpow_le (by linarith [one_le_card_real (F := F)]))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end DiagonalCharacterSums

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses over `ZMod 3` and `ZMod 5` -/

section Examples

private lemma exists_quartic_zmodFive :
    ∃ χ : MulChar (ZMod 5) ℂ, orderOf χ = 4 ∧ χ ≠ 1 ∧ χ ^ 2 ≠ 1 ∧ χ ^ 3 ≠ 1 ∧ χ ^ 4 = 1 := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨χ, hord⟩ :=
    MulChar.exists_mulChar_orderOf (ZMod 5) (by rw [ZMod.card 5]) Complex.isPrimitiveRoot_I
  have h1 : χ ≠ 1 := fun h ↦ by rw [h, orderOf_one] at hord; omega
  exact ⟨χ, hord, h1, pow_ne_one_of_lt_orderOf (by decide) (by omega),
    pow_ne_one_of_lt_orderOf (by decide) (by omega), by rw [← hord, pow_orderOf_eq_one]⟩

/-- Exact sharpness witness for `norm_sum_diagonal_add_const_le` and
`norm_sum_diagonal_add_const_le_pow_sub_one` over `ZMod 5` at `n = 2`, `d = 2`:
for a quartic character `η`, `‖∑ x : Fin 2 → ZMod 5, η (1 + x 0 ^ 2 + x 1 ^ 2)‖ = 5`. -/
example : ∃ η : MulChar (ZMod 5) ℂ, η ≠ 1 ∧
    ‖∑ x : Fin 2 → ZMod 5, η (1 + ∑ i, (1 : ZMod 5) * (x i) ^ 2)‖ =
      ((2 - 1 : ℕ) : ℝ) ^ 2 * (Fintype.card (ZMod 5) : ℝ) ^ ((2 : ℝ) / 2) := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨χ, _, h1, h2, _, h4⟩ := exists_quartic_zmodFive
  refine ⟨χ, h1, ?_⟩
  rw [sum_diagonal_add_const_eq_sum_multiJacobiSum h1 (by decide : 1 ≤ 2)
    (fun _ ↦ one_ne_zero) one_ne_zero]
  have hmem : χ ^ 2 ∈ nontrivialTorsionFinset (ZMod 5) ℂ 2 := by
    rw [mem_nontrivialTorsionFinset]; exact ⟨by rw [← pow_mul]; exact h4, h2⟩
  have hcard1 : (nontrivialTorsionFinset (ZMod 5) ℂ 2).card = 1 := by
    rw [card_nontrivialTorsionFinset_complex, ZMod.card 5]; rfl
  have hsing : nontrivialTorsionFinset (ZMod 5) ℂ 2 = {χ ^ 2} := by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
    have hEq : χ ^ 2 = a := mem_singleton.mp (ha ▸ hmem)
    rw [ha, hEq]
  let c₀ : Fin 2 → nontrivialTorsionFinset (ZMod 5) ℂ 2 := fun _ ↦ ⟨χ ^ 2, hmem⟩
  have huniq : ∀ f, f = c₀ := fun f ↦
    funext fun i ↦ Subtype.ext (mem_singleton.mp (hsing ▸ (f i).property))
  have hneg1 : (-1 : ZMod 5) / 1 ≠ 0 := div_ne_zero (neg_ne_zero.mpr one_ne_zero) one_ne_zero
  rw [Fintype.sum_eq_single c₀ (fun f hf ↦ absurd (huniq f) hf), norm_mul, norm_mul,
    norm_apply_of_ne_zero χ one_ne_zero, one_mul, norm_prod,
    prod_eq_one fun _ _ ↦ norm_apply_of_ne_zero _ hneg1, one_mul]
  let ψ : Fin 2 → MulChar (ZMod 5) ℂ := fun _ ↦ χ ^ 2
  let φ : Fin 3 → MulChar (ZMod 5) ℂ := Fin.snoc ψ χ
  have hnt : ∀ j : Fin 3, φ j ≠ 1 := by
    intro j
    induction j using Fin.lastCases with
    | last => dsimp only [φ]; rw [Fin.snoc_last]; exact h1
    | cast i => dsimp only [φ]; rw [Fin.snoc_castSucc]; exact h2
  have hprod_ne : ∏ j : Fin 3, φ j ≠ 1 := by
    rw [Fin.prod_univ_castSucc]
    simp only [φ, ψ, Fin.snoc_last, Fin.snoc_castSucc, Fin.prod_univ_two, ← pow_add, h4, one_mul]
    exact h1
  have hnorm := norm_multiJacobiSum_of_prod_ne_one hnt hprod_ne
  rw [ZMod.card 5] at hnorm
  simpa [c₀, φ, ψ] using hnorm.trans (by norm_num)

/-- Exact sharpness witness for `norm_sum_diagonal_of_pow_eq_one_le` over `ZMod 3` at `m = 1`,
`d = 2`: the quadratic character `η` attains `‖∑ x : Fin 1 → ZMod 3, η (x 0 ^ 2)‖ = 2`. -/
example : ∃ η : MulChar (ZMod 3) ℂ, η ≠ 1 ∧ (∀ x : ZMod 3, x ≠ 0 → η (x ^ 2) = 1) ∧
    ‖∑ x : Fin 1 → ZMod 3, η (∑ i, (1 : ZMod 3) * (x i) ^ 2)‖ =
      (2 : ℝ) ^ (1 - 1) * (Fintype.card (ZMod 3) - 1 : ℝ) *
        (Fintype.card (ZMod 3) : ℝ) ^ (((1 : ℝ) - 1) / 2) := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨η, hord⟩ := MulChar.exists_mulChar_orderOf (R := ℂ) (ZMod 3) (by rw [ZMod.card 3])
    (IsPrimitiveRoot.neg_one 0 two_ne_zero.symm)
  have hη : η ≠ 1 := fun h ↦ by rw [h, orderOf_one] at hord; omega
  have hsq : η ^ 2 = 1 := by rw [← hord, pow_orderOf_eq_one]
  have hpow : ∀ x : ZMod 3, x ≠ 0 → η (x ^ 2) = 1 := fun x hx ↦ by
    rw [map_pow, ← Units.val_mk0 hx, ← pow_apply_coe, hsq, one_apply_coe]
  refine ⟨η, hη, hpow, ?_⟩
  have h1 : ∑ x : Fin 1 → ZMod 3, η (∑ i, (1 : ZMod 3) * (x i) ^ 2) = ∑ x : ZMod 3, η (x ^ 2) := by
    rw [← (Equiv.funUnique (Fin 1) (ZMod 3)).symm.sum_comp]; exact sum_congr rfl fun _ _ ↦ by simp
  rw [h1, ← add_sum_erase _ _ (mem_univ (0 : ZMod 3)), zero_pow two_ne_zero, η.map_zero, zero_add]
  have hsum2 : ∑ x ∈ univ.erase (0 : ZMod 3), η (x ^ 2) = (2 : ℂ) := by
    rw [sum_congr rfl fun x hx ↦ hpow x (mem_erase.mp hx).1, sum_const, nsmul_eq_mul, mul_one,
      card_erase_of_mem (mem_univ 0), card_univ, ZMod.card 3]
    norm_num
  rw [hsum2, ZMod.card 3]; norm_num

/-- Exact sharpness witness for `norm_sum_diagonal_mul_prod_le` and
`norm_sum_diagonal_mul_prod_le_pow` over `ZMod 5` at `m = 2`, `d = 1`: with a quartic character
`χ`, `η = χ`, and `![χ, χ ^ 2]`, the sum attains exact equality `4 * √5`. -/
example : ∃ (η : MulChar (ZMod 5) ℂ) (χ : Fin 2 → MulChar (ZMod 5) ℂ), η ≠ 1 ∧
    ‖∑ x : Fin 2 → ZMod 5, η (∑ i, (1 : ZMod 5) * (x i) ^ 1) * ∏ i, χ i (x i)‖ =
      (1 : ℝ) ^ (2 - 1) * (Fintype.card (ZMod 5) - 1 : ℝ) *
        (Fintype.card (ZMod 5) : ℝ) ^ (((2 : ℝ) - 1) / 2) := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨χ, _, h1, h2, h3, h4⟩ := exists_quartic_zmodFive
  refine ⟨χ, ![χ, χ ^ 2], h1, ?_⟩
  let e := Fin.consEquiv (fun _ : Fin 2 ↦ ZMod 5)
  rw [← e.sum_comp, Fintype.sum_prod_type]
  have hsplit : ∀ (x₀ : ZMod 5) (x' : Fin 1 → ZMod 5),
      χ (∑ i, (1 : ZMod 5) * e (x₀, x') i ^ 1) *
          ∏ i, (![χ, χ ^ 2] : Fin 2 → MulChar (ZMod 5) ℂ) i (e (x₀, x') i) =
        χ (x₀ + x' 0) * (χ x₀ * (χ ^ 2) (x' 0)) := fun x₀ x' ↦ by
    rw [Fin.sum_univ_two, Fin.prod_univ_two]; simp [e]
  simp_rw [hsplit]
  rw [← add_sum_erase _ _ (mem_univ (0 : ZMod 5)),
    show ∑ x' : Fin 1 → ZMod 5, χ (0 + x' 0) * (χ 0 * (χ ^ 2) (x' 0)) = 0 by simp, zero_add]
  have hstep : ∀ x₀ ∈ univ.erase (0 : ZMod 5),
      ∑ x' : Fin 1 → ZMod 5, χ (x₀ + x' 0) * (χ x₀ * (χ ^ 2) (x' 0)) =
        (χ ^ 2) (-1) * jacobiSum (χ ^ 2) χ := fun x₀ hx₀ ↦ by
    have hx₀_ne : x₀ ≠ 0 := (mem_erase.mp hx₀).1
    have hfun : ∑ x' : Fin 1 → ZMod 5, χ (x₀ + x' 0) * (χ x₀ * (χ ^ 2) (x' 0)) =
        ∑ y : ZMod 5, χ (x₀ + y) * (χ x₀ * (χ ^ 2) y) := by
      rw [← (Equiv.funUnique (Fin 1) (ZMod 5)).symm.sum_comp]; exact sum_congr rfl fun _ _ ↦ rfl
    rw [hfun, ← Equiv.sum_comp (Equiv.mulLeft₀ (-x₀) (neg_ne_zero.mpr hx₀_ne)), jacobiSum, mul_sum]
    refine sum_congr rfl fun v _ ↦ ?_
    have h4x₀ : χ x₀ * χ x₀ * (χ ^ 2) x₀ = 1 := by
      have hv : (χ ^ 4) x₀ = 1 := by rw [h4, one_apply hx₀_ne.isUnit]
      rw [pow_apply' χ (by decide)] at hv; rw [pow_apply' χ (by decide)]; linear_combination hv
    have hsum : x₀ + -x₀ * v = x₀ * (1 - v) := by ring
    have hneg : -x₀ * v = x₀ * (-1 * v) := by ring
    change χ (x₀ + -x₀ * v) * (χ x₀ * (χ ^ 2) (-x₀ * v)) = _
    rw [hsum, hneg, map_mul, map_mul, map_mul]
    calc χ x₀ * χ (1 - v) * (χ x₀ * ((χ ^ 2) x₀ * ((χ ^ 2) (-1) * (χ ^ 2) v)))
      _ = (χ x₀ * χ x₀ * (χ ^ 2) x₀) * ((χ ^ 2) (-1) * ((χ ^ 2) v * χ (1 - v))) := by ring
      _ = (χ ^ 2) (-1) * ((χ ^ 2) v * χ (1 - v)) := by rw [h4x₀, one_mul]
  rw [sum_congr rfl hstep, sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ 0), card_univ,
    ZMod.card 5, norm_mul, norm_mul, norm_apply_of_ne_zero (χ ^ 2) (neg_ne_zero.mpr one_ne_zero),
    one_mul]
  have hjac : ‖jacobiSum (χ ^ 2) χ‖ = (5 : ℝ) ^ ((1 : ℝ) / 2) := by
    have hnt : ∀ j : Fin 2, (![χ ^ 2, χ] : Fin 2 → MulChar (ZMod 5) ℂ) j ≠ 1 := fun j ↦ by
      fin_cases j
      · exact h2
      · exact h1
    have hprod_ne : ∏ j : Fin 2, (![χ ^ 2, χ] : Fin 2 → MulChar (ZMod 5) ℂ) j ≠ 1 := by
      simpa [Fin.prod_univ_two, pow_succ, mul_assoc] using h3
    have h1j := norm_multiJacobiSum_of_prod_ne_one hnt hprod_ne
    rw [multiJacobiSum_two, ZMod.card 5] at h1j
    convert h1j using 2
    norm_num
  rw [hjac]; norm_num

end Examples

end MulChar
