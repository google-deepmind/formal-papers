/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.Prime

/-!
# Variable Swaps, Divided Differences, and Cherednik Operators

This module develops variable-swap automorphisms, algebraic divided-difference operators
$\Delta_{ij}$ without division over arbitrary commutative rings, and Cherednik
differential-reflection operators $\xi_i$ together with their degree-preservation and Hecke
relations. For Knop–Sahi cyclic shift intertwiners, pairwise commutativity of $\xi_i$, and
nonsymmetric Jack polynomials, see
`PaperLib.Combinatorics.SymmetricFunction.Jack.CherednikIntertwiners`.

## Main declarations

- `MvPolynomial.swapVar`, `MvPolynomial.adjSwap`, `MvPolynomial.divDiff`: coordinate swaps and
  purely algebraic divided differences $(f - s_{ij} f) / (X_i - X_j)$ over `[CommRing R]`.
- `TauCeti.cherednikOp`, `TauCeti.isHomogeneous_cherednikOp`, `TauCeti.totalDegree_cherednikOp_le`:
  Cherednik operators and degree preservation.
- `TauCeti.cherednikOp_comp_adjSwap`, `TauCeti.cherednikOp_succ_comp_adjSwap`,
  `TauCeti.cherednikOp_comp_swapVar_of_same_side`, `TauCeti.cherednikOp_comp_adjSwap_of_ne`:
  Hecke relations (`eq:Hecke`).

## References

* Tigran Hakobyan, *Dunkl symplectic algebra in generalized Calogero models*, arXiv:2306.17677
  (2023) (source licensed under CC BY 4.0).
-/

public section

namespace MvPolynomial

/-! ### Variable Swaps -/

section SwapVar

variable {σ R : Type*} [CommSemiring R]

/-- The $R$-algebra automorphism of `MvPolynomial σ R` swapping variables `X i` and `X j`. -/
@[expose] noncomputable def swapVar (i j : σ) : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R := by
  classical
  exact renameEquiv R (Equiv.swap i j)

theorem swapVar_def [DecidableEq σ] (i j : σ) :
    swapVar (R := R) i j = renameEquiv R (Equiv.swap i j) := by
  unfold swapVar; congr!

@[simp, grind =]
theorem swapVar_apply [DecidableEq σ] (i j : σ) (f : MvPolynomial σ R) :
    swapVar i j f = rename (Equiv.swap i j) f := by
  rw [swapVar_def]; rfl

@[grind =]
theorem swapVar_X [DecidableEq σ] (i j k : σ) :
    swapVar i j (X k : MvPolynomial σ R) = X (Equiv.swap i j k) := by
  simp

theorem swapVar_X_left (i j : σ) :
    swapVar i j (X i : MvPolynomial σ R) = X j := by
  classical simp

theorem swapVar_X_right (i j : σ) :
    swapVar i j (X j : MvPolynomial σ R) = X i := by
  classical simp

theorem swapVar_X_of_ne {i j k : σ} (hki : k ≠ i) (hkj : k ≠ j) :
    swapVar i j (X k : MvPolynomial σ R) = X k := by
  classical simp [Equiv.swap_apply_of_ne_of_ne hki hkj]

@[simp, grind =]
theorem swapVar_C (i j : σ) (r : R) :
    swapVar i j (C r : MvPolynomial σ R) = C r :=
  AlgEquiv.commutes _ r

@[simp, grind =]
theorem swapVar_self (i : σ) (f : MvPolynomial σ R) :
    swapVar i i f = f := by
  classical simp

theorem swapVar_comm (i j : σ) :
    swapVar (R := R) i j = swapVar j i := by
  classical
  ext k
  simp [Equiv.swap_comm]

@[simp, grind =]
theorem swapVar_swapVar (i j : σ) (f : MvPolynomial σ R) :
    swapVar i j (swapVar i j f) = f := by
  classical
  rw [swapVar_apply, swapVar_apply, rename_rename]
  have h : (Equiv.swap i j ∘ Equiv.swap i j) = id := by ext k; simp
  rw [h, rename_id_apply]

theorem swapVar_symm (i j : σ) :
    (swapVar (R := R) i j).symm = swapVar i j := by
  refine AlgEquiv.ext fun f ↦ ?_
  rw [AlgEquiv.symm_apply_eq, swapVar_swapVar]

theorem isHomogeneous_swapVar {i j : σ} {f : MvPolynomial σ R} {d : ℕ} :
    (swapVar i j f).IsHomogeneous d ↔ f.IsHomogeneous d := by
  classical
  rw [swapVar_apply]
  exact IsHomogeneous.rename_isHomogeneous_iff (Equiv.injective _)

theorem totalDegree_swapVar (i j : σ) (f : MvPolynomial σ R) :
    (swapVar i j f).totalDegree = f.totalDegree := by
  classical
  rw [swapVar_apply]
  exact totalDegree_renameEquiv (Equiv.swap i j) f

theorem coeff_swapVar [DecidableEq σ] (i j : σ) (f : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (swapVar i j f).coeff m = f.coeff (m.mapDomain (Equiv.swap i j)) := by
  rw [swapVar_apply]
  have h := coeff_rename_mapDomain (Equiv.swap i j) (Equiv.injective _) f
    (m.mapDomain (Equiv.swap i j))
  have hcomp : (Equiv.swap i j ∘ Equiv.swap i j) = id := by ext k; simp
  have h1 : (m.mapDomain (Equiv.swap i j)).mapDomain (Equiv.swap i j) = m := by
    rw [← Finsupp.mapDomain_comp, hcomp, Finsupp.mapDomain_id]
  rwa [h1] at h

theorem rename_swapVar {τ : Type*} (e : σ ≃ τ) (i j : σ) (f : MvPolynomial σ R) :
    rename e (swapVar i j f) = swapVar (e i) (e j) (rename e f) := by
  classical
  rw [swapVar_apply, swapVar_apply, rename_rename, rename_rename]
  congr 1
  ext k
  by_cases h1 : k = i
  · subst h1; simp
  · by_cases h2 : k = j
    · subst h2; simp
    · simp [Equiv.swap_apply_of_ne_of_ne h1 h2,
        Equiv.swap_apply_of_ne_of_ne (e.injective.ne h1) (e.injective.ne h2)]

/-- The adjacent transposition $s_i$ on `MvPolynomial (Fin N) R` swapping `X i` and `X (i + 1)`. -/
@[expose] noncomputable def adjSwap {N : ℕ} (i : Fin N) (hi : i.val + 1 < N) :
    MvPolynomial (Fin N) R ≃ₐ[R] MvPolynomial (Fin N) R :=
  swapVar i ⟨i.val + 1, hi⟩

theorem adjSwap_def {N : ℕ} (i : Fin N) (hi : i.val + 1 < N) :
    adjSwap (R := R) i hi = swapVar i ⟨i.val + 1, hi⟩ := rfl

@[simp, grind =]
theorem adjSwap_apply {N : ℕ} (i : Fin N) (hi : i.val + 1 < N) (f : MvPolynomial (Fin N) R) :
    adjSwap i hi f = swapVar i ⟨i.val + 1, hi⟩ f := rfl

@[grind =]
theorem adjSwap_adjSwap {N : ℕ} (i : Fin N) (hi : i.val + 1 < N) (f : MvPolynomial (Fin N) R) :
    adjSwap i hi (adjSwap i hi f) = f :=
  swapVar_swapVar i ⟨i.val + 1, hi⟩ f

theorem adjSwap_symm {N : ℕ} (i : Fin N) (hi : i.val + 1 < N) :
    (adjSwap (R := R) i hi).symm = adjSwap i hi :=
  swapVar_symm i ⟨i.val + 1, hi⟩

end SwapVar

/-! ### Algebraic Divided Differences -/

section DivDiff

variable {σ R : Type*} [CommRing R]

private def geomDiffSum {S : Type*} [CommRing S] (u v : S) (a b : ℕ) : S :=
  if b ≤ a then ∑ r ∈ Finset.range (a - b), u ^ (a - 1 - r) * v ^ (b + r)
  else - ∑ r ∈ Finset.range (b - a), u ^ (a + r) * v ^ (b - 1 - r)

private lemma sub_mul_sum_range_pow {S : Type*} [CommRing S] (u v : S) (n : ℕ) :
    (u - v) * (∑ r ∈ Finset.range n, u ^ (n - 1 - r) * v ^ r) = u ^ n - v ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : (∑ r ∈ Finset.range (n + 1), u ^ (n + 1 - 1 - r) * v ^ r) =
        u ^ n + v * ∑ r ∈ Finset.range n, u ^ (n - 1 - r) * v ^ r := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, mul_one, add_comm]
      refine congrArg (u ^ n + ·) (Finset.sum_congr rfl fun r _ ↦ ?_)
      have hsub : n - (r + 1) = n - 1 - r := by omega
      rw [hsub, pow_succ']; ring
    calc (u - v) * (∑ r ∈ Finset.range (n + 1), u ^ (n + 1 - 1 - r) * v ^ r)
        = (u - v) * u ^ n + v * ((u - v) * ∑ r ∈ Finset.range n, u ^ (n - 1 - r) * v ^ r) := by
          rw [hsplit]; ring
      _ = (u - v) * u ^ n + v * (u ^ n - v ^ n) := by rw [ih]
      _ = u ^ (n + 1) - v ^ (n + 1) := by rw [pow_succ', pow_succ']; ring

private lemma mul_geomDiffSum {S : Type*} [CommRing S] (u v : S) (a b : ℕ) :
    (u - v) * geomDiffSum u v a b = u ^ a * v ^ b - u ^ b * v ^ a := by
  unfold geomDiffSum; split_ifs with hba
  · have hfac : (∑ r ∈ Finset.range (a - b), u ^ (a - 1 - r) * v ^ (b + r)) =
        (u ^ b * v ^ b) * ∑ r ∈ Finset.range (a - b), u ^ (a - b - 1 - r) * v ^ r := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
      have := Finset.mem_range.mp hr
      have hsub : a - 1 - r = a - b - 1 - r + b := by omega
      rw [hsub, pow_add, pow_add]; ring
    calc (u - v) * ∑ r ∈ Finset.range (a - b), u ^ (a - 1 - r) * v ^ (b + r)
        = (u ^ b * v ^ b) *
            ((u - v) * ∑ r ∈ Finset.range (a - b), u ^ (a - b - 1 - r) * v ^ r) := by
          rw [hfac]; ring
      _ = (u ^ b * v ^ b) * (u ^ (a - b) - v ^ (a - b)) := by rw [sub_mul_sum_range_pow]
      _ = u ^ (a - b + b) * v ^ b - u ^ b * v ^ (a - b + b) := by rw [pow_add, pow_add]; ring
      _ = u ^ a * v ^ b - u ^ b * v ^ a := by rw [Nat.sub_add_cancel hba]
  · have hab : a ≤ b := le_of_not_ge hba
    have hfac : (∑ r ∈ Finset.range (b - a), u ^ (a + r) * v ^ (b - 1 - r)) =
        (u ^ a * v ^ a) * ∑ r ∈ Finset.range (b - a), v ^ (b - a - 1 - r) * u ^ r := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
      have := Finset.mem_range.mp hr
      have hsub : b - 1 - r = b - a - 1 - r + a := by omega
      rw [hsub, pow_add, pow_add]; ring
    calc (u - v) * -∑ r ∈ Finset.range (b - a), u ^ (a + r) * v ^ (b - 1 - r)
        = (u ^ a * v ^ a) *
            ((v - u) * ∑ r ∈ Finset.range (b - a), v ^ (b - a - 1 - r) * u ^ r) := by
          rw [hfac]; ring
      _ = (u ^ a * v ^ a) * (v ^ (b - a) - u ^ (b - a)) := by rw [sub_mul_sum_range_pow]
      _ = u ^ a * v ^ (b - a + a) - u ^ (b - a + a) * v ^ a := by rw [pow_add, pow_add]; ring
      _ = u ^ a * v ^ b - u ^ b * v ^ a := by rw [Nat.sub_add_cancel hab]

private noncomputable def stripPair (i j : σ) (m : σ →₀ ℕ) : σ →₀ ℕ := by
  classical
  exact (m.update i 0).update j 0

private lemma eq_stripPair_add {i j : σ} (hij : i ≠ j) (m : σ →₀ ℕ) :
    m = stripPair i j m + Finsupp.single i (m i) + Finsupp.single j (m j) := by
  classical
  ext k
  simp only [stripPair, add_apply, Finsupp.coe_update, Function.update_apply,
    Finsupp.single_apply]
  rcases eq_or_ne k j with rfl | hkj
  · simp [hij.symm]
  · rcases eq_or_ne k i with rfl | hki
    · simp [hkj]
    · simp [hkj, hki]

private lemma monomial_eq_stripPair_mul_pow {i j : σ} (hij : i ≠ j) (m : σ →₀ ℕ) :
    (monomial m (1 : R)) =
      monomial (stripPair i j m) 1 * (X i ^ m i * X j ^ m j) := by
  conv_lhs => rw [eq_stripPair_add hij m]
  rw [monomial_add_single, monomial_add_single, mul_assoc]

private lemma swapVar_monomial_one {i j : σ} (hij : i ≠ j) (m : σ →₀ ℕ) :
    swapVar i j (monomial m (1 : R)) =
      monomial (stripPair i j m) 1 * (X i ^ m j * X j ^ m i) := by
  classical
  rw [monomial_eq_stripPair_mul_pow hij m, map_mul, map_mul, map_pow, map_pow,
    swapVar_X_left, swapVar_X_right, mul_comm (X j ^ m i)]
  have hdom : Finsupp.mapDomain (Equiv.swap i j) (stripPair i j m) = stripPair i j m := by
    ext k; rw [Finsupp.mapDomain_equiv_apply]
    simp only [Equiv.symm_swap, stripPair, Finsupp.coe_update, Function.update_apply]
    rcases eq_or_ne k j with rfl | hkj
    · simp
    · rcases eq_or_ne k i with rfl | hki
      · simp [hkj]
      · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
  have hfix : swapVar i j (monomial (stripPair i j m) (1 : R)) =
      monomial (stripPair i j m) 1 := by
    rw [swapVar_apply, rename_monomial, hdom]
  rw [hfix]

private noncomputable def divDiffMonomial (i j : σ) (m : σ →₀ ℕ) : MvPolynomial σ R := by
  classical
  exact if i = j then 0 else
    monomial (stripPair i j m) 1 * geomDiffSum (X i) (X j) (m i) (m j)

private lemma mul_divDiffMonomial (i j : σ) (m : σ →₀ ℕ) :
    (X i - X j : MvPolynomial σ R) * divDiffMonomial i j m =
      monomial m 1 - swapVar i j (monomial m 1) := by
  classical
  by_cases hij : i = j
  · subst hij; simp [divDiffMonomial]
  · simp only [divDiffMonomial, hij, ↓reduceIte]
    calc (X i - X j : MvPolynomial σ R) *
          (monomial (stripPair i j m) 1 * geomDiffSum (X i) (X j) (m i) (m j))
        = monomial (stripPair i j m) 1 *
            ((X i - X j : MvPolynomial σ R) * geomDiffSum (X i) (X j) (m i) (m j)) := by
          ring
      _ = monomial (stripPair i j m) 1 * (X i ^ m i * X j ^ m j - X i ^ m j * X j ^ m i) := by
          rw [mul_geomDiffSum]
      _ = monomial m 1 - swapVar i j (monomial m 1) := by
          simp only [mul_sub, ← monomial_eq_stripPair_mul_pow hij, ← swapVar_monomial_one hij]

private lemma isHomogeneous_divDiffMonomial (i j : σ) (m : σ →₀ ℕ) :
    (divDiffMonomial (R := R) i j m).IsHomogeneous (Finsupp.degree m - 1) := by
  classical
  by_cases hij : i = j
  · simp [divDiffMonomial, hij, isHomogeneous_zero]
  simp only [divDiffMonomial, hij, ↓reduceIte]
  by_cases heq : m i = m j
  · simp [geomDiffSum, heq, isHomogeneous_zero]
  have hdeg_sum : Finsupp.degree m = Finsupp.degree (stripPair i j m) + m i + m j := by
    have hm := congrArg (Finsupp.weight (1 : σ → ℕ)) (eq_stripPair_add hij m)
    simpa [Finsupp.degree_eq_weight_one, map_add, Finsupp.weight_apply,
      Finsupp.sum_single_index] using hm
  have hgeom : (geomDiffSum (X i : MvPolynomial σ R) (X j) (m i) (m j)).IsHomogeneous
      (m i + m j - 1) := by
    unfold geomDiffSum; split_ifs with hji
    · refine IsHomogeneous.sum _ _ _ fun r hr ↦ ?_
      have := Finset.mem_range.mp hr
      have hadd : 1 * (m i - 1 - r) + 1 * (m j + r) = m i + m j - 1 := by omega
      rw [← hadd]
      exact ((isHomogeneous_X R i).pow _).mul ((isHomogeneous_X R j).pow _)
    · refine IsHomogeneous.neg <| IsHomogeneous.sum _ _ _ fun r hr ↦ ?_
      have := Finset.mem_range.mp hr
      have hadd : 1 * (m i + r) + 1 * (m j - 1 - r) = m i + m j - 1 := by omega
      rw [← hadd]
      exact ((isHomogeneous_X R i).pow _).mul ((isHomogeneous_X R j).pow _)
  have hsub : Finsupp.degree (stripPair i j m) + (m i + m j - 1) = Finsupp.degree m - 1 := by
    omega
  rw [← hsub]
  exact (isHomogeneous_monomial (1 : R) rfl).mul hgeom

/-- The algebraic divided-difference operator $\Delta_{ij}(f) = (f - s_{ij} f)/(X_i - X_j)$
for $i \neq j$ (and $0$ for $i = j$), defined over any commutative ring $R$ without division. -/
noncomputable def divDiff (i j : σ) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R where
  toFun f := (Finsupp.lsum R fun m : σ →₀ ℕ ↦
    LinearMap.toSpanSingleton R (MvPolynomial σ R) (divDiffMonomial i j m)) f.coeff
  map_add' f g := (Finsupp.lsum R fun m : σ →₀ ℕ ↦
    LinearMap.toSpanSingleton R (MvPolynomial σ R) (divDiffMonomial i j m)).map_add f.coeff g.coeff
  map_smul' c f := (Finsupp.lsum R fun m : σ →₀ ℕ ↦
    LinearMap.toSpanSingleton R (MvPolynomial σ R) (divDiffMonomial i j m)).map_smul c f.coeff

private lemma divDiff_monomial_private (i j : σ) (m : σ →₀ ℕ) (r : R) :
    divDiff i j (monomial m r) = r • divDiffMonomial (R := R) i j m :=
  sum_monomial_eq (b := fun m r ↦ r • divDiffMonomial (R := R) i j m) (zero_smul _ _)

theorem divDiff_def (i j : σ) (f : MvPolynomial σ R) :
    divDiff i j f = ∑ m ∈ f.support, f.coeff m • divDiff i j (monomial m 1) := by
  conv_lhs => rw [f.as_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]

/-- Fundamental clearing identity: $(X_i - X_j) \Delta_{ij}(f) = f - s_{ij}(f)$. -/
theorem mul_divDiff (i j : σ) (f : MvPolynomial σ R) :
    (X i - X j) * divDiff i j f = f - swapVar i j f := by
  induction f using MvPolynomial.induction_on' with
  | monomial m r =>
    have hsmul : monomial m r = r • monomial m (1 : R) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    have hswap : swapVar i j (monomial m r) = r • swapVar i j (monomial m (1 : R)) := by
      rw [hsmul, map_smul]
    rw [divDiff_monomial_private, mul_smul_comm, mul_divDiffMonomial, hswap, hsmul, ← smul_sub]
  | add f g hf hg => rw [map_add, mul_add, hf, hg, map_add]; ring

theorem eq_divDiff_of_mul_eq {i j : σ} (hij : i ≠ j) {f g : MvPolynomial σ R}
    (h : (X i - X j) * g = f - swapVar i j f) : g = divDiff i j f :=
  (TauCeti.isRegular_X_sub_X hij).left (h.trans (mul_divDiff i j f).symm)

@[simp, grind =]
theorem divDiff_self (i : σ) : divDiff (R := R) i i = 0 := by
  refine LinearMap.ext fun f ↦ ?_
  induction f using MvPolynomial.induction_on' with
  | monomial m r => simp [divDiff_monomial_private, divDiffMonomial]
  | add f g hf hg => simp [hf, hg]

@[simp, grind =]
theorem divDiff_C (i j : σ) (r : R) : divDiff i j (C r : MvPolynomial σ R) = 0 := by
  by_cases hij : i = j
  · subst hij; simp
  · exact (eq_divDiff_of_mul_eq hij (by simp)).symm

@[simp, grind =]
theorem divDiff_X_left {i j : σ} (hij : i ≠ j) :
    divDiff i j (X i : MvPolynomial σ R) = 1 :=
  (eq_divDiff_of_mul_eq hij (by rw [mul_one, swapVar_X_left])).symm

@[simp, grind =]
theorem divDiff_X_right {i j : σ} (hij : i ≠ j) :
    divDiff i j (X j : MvPolynomial σ R) = -1 :=
  (eq_divDiff_of_mul_eq hij (by rw [swapVar_X_right]; ring)).symm

theorem divDiff_X_of_ne {i j k : σ} (hki : k ≠ i) (hkj : k ≠ j) :
    divDiff i j (X k : MvPolynomial σ R) = 0 := by
  by_cases hij : i = j
  · subst hij; simp
  · exact (eq_divDiff_of_mul_eq hij (by rw [mul_zero, swapVar_X_of_ne hki hkj, sub_self])).symm

theorem divDiff_swap_indices (i j : σ) (f : MvPolynomial σ R) :
    divDiff j i f = - divDiff i j f := by
  by_cases hij : i = j
  · subst hij; simp
  · symm
    refine eq_divDiff_of_mul_eq (Ne.symm hij) ?_
    calc (X j - X i : MvPolynomial σ R) * -divDiff i j f
        = (X i - X j : MvPolynomial σ R) * divDiff i j f := by ring
      _ = f - swapVar i j f := mul_divDiff i j f
      _ = f - swapVar j i f := by rw [swapVar_comm]

theorem divDiff_mul (i j : σ) (f g : MvPolynomial σ R) :
    divDiff i j (f * g) = divDiff i j f * g + swapVar i j f * divDiff i j g := by
  by_cases hij : i = j
  · subst hij; simp
  · symm; refine eq_divDiff_of_mul_eq hij ?_
    calc (X i - X j) * (divDiff i j f * g + swapVar i j f * divDiff i j g)
        = ((X i - X j) * divDiff i j f) * g + swapVar i j f * ((X i - X j) * divDiff i j g) := by
          ring
      _ = (f - swapVar i j f) * g + swapVar i j f * (g - swapVar i j g) := by
          rw [mul_divDiff, mul_divDiff]
      _ = f * g - swapVar i j (f * g) := by rw [map_mul]; ring

theorem divDiff_mul_of_swapVar_eq {i j : σ} {f : MvPolynomial σ R}
    (hf : swapVar i j f = f) (g : MvPolynomial σ R) :
    divDiff i j (f * g) = f * divDiff i j g := by
  by_cases hij : i = j
  · subst hij; simp
  · symm; refine eq_divDiff_of_mul_eq hij ?_
    rw [mul_left_comm, mul_divDiff, map_mul, hf]; ring

@[simp, grind =]
theorem divDiff_swapVar (i j : σ) (f : MvPolynomial σ R) :
    divDiff i j (swapVar i j f) = - divDiff i j f := by
  by_cases hij : i = j
  · subst hij; simp
  · symm; refine eq_divDiff_of_mul_eq hij ?_
    rw [mul_neg, mul_divDiff, swapVar_swapVar]; ring

@[simp, grind =]
theorem swapVar_divDiff (i j : σ) (f : MvPolynomial σ R) :
    swapVar i j (divDiff i j f) = divDiff i j f := by
  by_cases hij : i = j
  · subst hij; simp
  · apply (TauCeti.isRegular_X_sub_X hij).left
    calc (X i - X j) * swapVar i j (divDiff i j f)
        = - (swapVar i j ((X i - X j) * divDiff i j f)) := by
          rw [map_mul, map_sub, swapVar_X_left, swapVar_X_right]; ring
      _ = - swapVar i j (f - swapVar i j f) := by rw [mul_divDiff]
      _ = f - swapVar i j f := by rw [map_sub, swapVar_swapVar]; ring
      _ = (X i - X j) * divDiff i j f := (mul_divDiff i j f).symm

@[simp, grind =]
theorem divDiff_divDiff (i j : σ) (f : MvPolynomial σ R) :
    divDiff i j (divDiff i j f) = 0 := by
  by_cases hij : i = j
  · subst hij; simp
  · symm; refine eq_divDiff_of_mul_eq hij ?_
    rw [mul_zero, swapVar_divDiff, sub_self]

theorem rename_divDiff {τ : Type*} (e : σ ≃ τ) (i j : σ) (f : MvPolynomial σ R) :
    rename e (divDiff i j f) = divDiff (e i) (e j) (rename e f) := by
  by_cases hij : i = j
  · subst hij; simp
  · refine eq_divDiff_of_mul_eq (fun h ↦ hij (e.injective h)) ?_
    calc (X (e i) - X (e j)) * rename e (divDiff i j f)
        = rename e ((X i - X j) * divDiff i j f) := by simp [map_mul, map_sub]
      _ = rename e (f - swapVar i j f) := by rw [mul_divDiff]
      _ = rename e f - swapVar (e i) (e j) (rename e f) := by
          rw [map_sub, rename_swapVar]

theorem swapVar_divDiff_of [DecidableEq σ] (a b i j : σ) (f : MvPolynomial σ R) :
    swapVar a b (divDiff i j f) =
      divDiff (Equiv.swap a b i) (Equiv.swap a b j) (swapVar a b f) := by
  rw [swapVar_apply, swapVar_apply, rename_divDiff]

theorem divDiff_comm_of_disjoint {i j a b : σ} (hia : i ≠ a) (hib : i ≠ b)
    (hja : j ≠ a) (hjb : j ≠ b) (f : MvPolynomial σ R) :
    divDiff i j (divDiff a b f) = divDiff a b (divDiff i j f) := by
  by_cases hij : i = j
  · subst hij; simp
  by_cases hab : a = b
  · subst hab; simp
  apply (TauCeti.isRegular_X_sub_X hij).left
  apply (TauCeti.isRegular_X_sub_X hab).left
  have hfix1 : swapVar i j (X a - X b : MvPolynomial σ R) = X a - X b := by
    rw [map_sub, swapVar_X_of_ne hia.symm hja.symm, swapVar_X_of_ne hib.symm hjb.symm]
  have hfix2 : swapVar a b (X i - X j : MvPolynomial σ R) = X i - X j := by
    rw [map_sub, swapVar_X_of_ne hia hib, swapVar_X_of_ne hja hjb]
  have hswap_comm : swapVar a b (swapVar i j f) = swapVar i j (swapVar a b f) := by
    classical
    rw [swapVar_apply, rename_swapVar, Equiv.swap_apply_of_ne_of_ne hia hib,
      Equiv.swap_apply_of_ne_of_ne hja hjb, ← swapVar_apply]
  calc (X a - X b) * ((X i - X j) * divDiff i j (divDiff a b f))
      = (X a - X b) * (divDiff a b f - swapVar i j (divDiff a b f)) := by rw [mul_divDiff]
    _ = (X a - X b) * divDiff a b f -
          swapVar i j ((X a - X b) * divDiff a b f) := by rw [mul_sub, map_mul, hfix1]
    _ = (f - swapVar a b f) - swapVar i j (f - swapVar a b f) := by rw [mul_divDiff]
    _ = (f - swapVar i j f) - swapVar a b (f - swapVar i j f) := by
          rw [map_sub, map_sub, hswap_comm]; ring
    _ = (X i - X j) * divDiff i j f -
          swapVar a b ((X i - X j) * divDiff i j f) := by rw [mul_divDiff]
    _ = (X i - X j) * (divDiff i j f - swapVar a b (divDiff i j f)) := by
          rw [mul_sub, map_mul, hfix2]
    _ = (X i - X j) * ((X a - X b) * divDiff a b (divDiff i j f)) := by rw [mul_divDiff]
    _ = (X a - X b) * ((X i - X j) * divDiff a b (divDiff i j f)) := by ring

theorem pderiv_divDiff_of_ne {k i j : σ} (hki : k ≠ i) (hkj : k ≠ j) (f : MvPolynomial σ R) :
    pderiv k (divDiff i j f) = divDiff i j (pderiv k f) := by
  by_cases hij : i = j
  · subst hij; rw [divDiff_self, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
  refine eq_divDiff_of_mul_eq hij ?_
  have hp : pderiv k (X i - X j : MvPolynomial σ R) = 0 := by
    rw [map_sub, pderiv_X_of_ne hki.symm, pderiv_X_of_ne hkj.symm, sub_self]
  have hr : swapVar i j (pderiv k f) = pderiv k (swapVar i j f) := by
    classical
    rw [swapVar_apply, ← pderiv_rename (Equiv.injective _),
      Equiv.swap_apply_of_ne_of_ne hki hkj, ← swapVar_apply]
  calc (X i - X j : MvPolynomial σ R) * pderiv k (divDiff i j f)
      = pderiv k ((X i - X j : MvPolynomial σ R) * divDiff i j f) := by
        rw [pderiv_mul, hp, zero_mul, zero_add]
    _ = pderiv k (f - swapVar i j f) := by rw [mul_divDiff]
    _ = pderiv k f - swapVar i j (pderiv k f) := by rw [map_sub, hr]

theorem IsHomogeneous.divDiff_pred {i j : σ} {f : MvPolynomial σ R} {d : ℕ}
    (hf : f.IsHomogeneous d) : (divDiff i j f).IsHomogeneous (d - 1) := by
  rw [f.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
  rw [divDiff_monomial_private]
  have hdeg : Finsupp.degree m = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact hf (mem_support_iff.mp hm)
  simpa [hdeg, smul_eq_C_mul] using
    (isHomogeneous_C (σ := σ) (f.coeff m)).mul (isHomogeneous_divDiffMonomial i j m)

theorem IsHomogeneous.divDiff_zero {i j : σ} {f : MvPolynomial σ R}
    (hf : f.IsHomogeneous 0) : divDiff i j f = 0 := by
  rw [f.as_sum, map_sum]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hdeg : Finsupp.degree m = 0 := by
    rw [Finsupp.degree_eq_weight_one]
    exact hf (mem_support_iff.mp hm)
  have hm0 : m = 0 := by
    ext k
    by_contra hk
    have hkpos : 0 < m k := Nat.pos_of_ne_zero hk
    have hle : m k ≤ Finsupp.degree m := by
      rw [Finsupp.degree]
      exact Finset.single_le_sum (f := m) (fun x _ ↦ Nat.zero_le (m x))
        (Finsupp.mem_support_iff.mpr hk)
    omega
  subst hm0
  rw [monomial_zero', divDiff_C]

theorem IsHomogeneous.X_mul_divDiff {i j k : σ} {f : MvPolynomial σ R} {d : ℕ}
    (hf : f.IsHomogeneous d) : (X k * divDiff i j f).IsHomogeneous d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [hf.divDiff_zero, mul_zero]; exact isHomogeneous_zero σ R 0
  · have hsub : 1 + (d - 1) = d := by omega
    rw [← hsub]
    exact (isHomogeneous_X R k).mul hf.divDiff_pred

theorem totalDegree_divDiff_le (i j : σ) (f : MvPolynomial σ R) :
    (divDiff i j f).totalDegree ≤ f.totalDegree - 1 := by
  conv_lhs => rw [f.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m hm ↦ ?_
  rw [divDiff_monomial_private]
  have hhom : (f.coeff m • divDiffMonomial (R := R) i j m).IsHomogeneous
      (Finsupp.degree m - 1) := by
    simpa [smul_eq_C_mul] using
      (isHomogeneous_C (σ := σ) (f.coeff m)).mul (isHomogeneous_divDiffMonomial i j m)
  have hle : Finsupp.degree m ≤ f.totalDegree :=
    Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s.sum fun _ e ↦ e) hm
  exact hhom.totalDegree_le.trans (Nat.sub_le_sub_right hle 1)

theorem totalDegree_X_mul_divDiff_le (k i j : σ) (f : MvPolynomial σ R) :
    (X k * divDiff i j f).totalDegree ≤ f.totalDegree := by
  by_cases hf0 : f.totalDegree = 0
  · rw [totalDegree_eq_zero_iff_eq_C.mp hf0, divDiff_C, mul_zero, totalDegree_zero]
    exact Nat.zero_le _
  · refine (totalDegree_mul (X k) (divDiff i j f)).trans ?_
    have hdeg := totalDegree_divDiff_le i j f
    have hx : (X k : MvPolynomial σ R).totalDegree ≤ 1 := by
      by_cases hnt : Nontrivial R
      · exact (totalDegree_X k).le
      · rw [not_nontrivial_iff_subsingleton] at hnt
        simp [Subsingleton.elim (X k : MvPolynomial σ R) 0]
    omega

end DivDiff

end MvPolynomial

namespace TauCeti

open Finset MvPolynomial

/-! ### Cherednik Operators -/

section CherednikOp

variable {R : Type*} [CommRing R]

/-- The Cherednik differential-reflection operator $\xi_i$ on `MvPolynomial (Fin N) R`:
$$\xi_i f = x_i \partial_i f - \theta \cdot i \cdot f + \theta \sum_{j < i} x_i \Delta_{ij}(f)
  + \theta \sum_{j > i} x_j \Delta_{ij}(f).$$ -/
@[expose] noncomputable def cherednikOp (N : ℕ) (θ : R) (i : Fin N) :
    MvPolynomial (Fin N) R →ₗ[R] MvPolynomial (Fin N) R where
  toFun f := X i * pderiv i f - C (θ * (i : ℕ)) * f +
    C θ * (∑ j ∈ Iio i, X i * divDiff i j f + ∑ j ∈ Ioi i, X j * divDiff i j f)
  map_add' f g := by
    simp only [map_add, mul_add, sum_add_distrib]
    ring
  map_smul' c f := by
    have hp : pderiv i (c • f) = C c * pderiv i f := by
      rw [smul_eq_C_mul, pderiv_C_mul]
    have hdiv : ∀ j, divDiff i j (c • f) = C c * divDiff i j f := fun j ↦ by
      rw [LinearMap.map_smul, smul_eq_C_mul]
    have hsum1 : ∑ j ∈ Iio i, X i * divDiff i j (c • f) =
        C c * ∑ j ∈ Iio i, X i * divDiff i j f := by
      rw [mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hdiv j, mul_left_comm]
    have hsum2 : ∑ j ∈ Ioi i, X j * divDiff i j (c • f) =
        C c * ∑ j ∈ Ioi i, X j * divDiff i j f := by
      rw [mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hdiv j, mul_left_comm]
    rw [hp, hsum1, hsum2, RingHom.id_apply, smul_eq_C_mul, smul_eq_C_mul]
    ring

theorem cherednikOp_def (N : ℕ) (θ : R) (i : Fin N) (f : MvPolynomial (Fin N) R) :
    cherednikOp N θ i f = X i * pderiv i f - C (θ * (i : ℕ)) * f +
      C θ * (∑ j ∈ Iio i, X i * divDiff i j f + ∑ j ∈ Ioi i, X j * divDiff i j f) :=
  rfl

@[simp, grind =]
theorem cherednikOp_apply (N : ℕ) (θ : R) (i : Fin N) (f : MvPolynomial (Fin N) R) :
    cherednikOp N θ i f = X i * pderiv i f - C (θ * (i : ℕ)) * f +
      C θ * (∑ j ∈ Iio i, X i * divDiff i j f + ∑ j ∈ Ioi i, X j * divDiff i j f) :=
  rfl

private lemma isHomogeneous_X_mul_pderiv {σ : Type*} {f : MvPolynomial σ R} {d : ℕ}
    (hf : f.IsHomogeneous d) (i : σ) : (X i * pderiv i f).IsHomogeneous d := by
  rw [f.as_sum, map_sum, mul_sum]
  refine IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
  rw [X_mul_pderiv_monomial, nsmul_eq_mul, ← C_eq_natCast]
  refine zero_add d ▸ (isHomogeneous_C σ (m i : R)).mul (isHomogeneous_monomial _ ?_)
  rw [Finsupp.degree_eq_weight_one]
  exact hf (mem_support_iff.mp hm)

theorem isHomogeneous_cherednikOp {N : ℕ} {θ : R} {i : Fin N} {f : MvPolynomial (Fin N) R}
    {d : ℕ} (hf : f.IsHomogeneous d) : (cherednikOp N θ i f).IsHomogeneous d := by
  rw [cherednikOp_apply]
  refine ((isHomogeneous_X_mul_pderiv hf i).sub
    (zero_add d ▸ (isHomogeneous_C (Fin N) (θ * (i : ℕ))).mul hf)).add
    (zero_add d ▸ (isHomogeneous_C (Fin N) θ).mul ?_)
  refine (IsHomogeneous.sum _ _ _ fun _ _ ↦ hf.X_mul_divDiff).add
    (IsHomogeneous.sum _ _ _ fun _ _ ↦ hf.X_mul_divDiff)

private lemma totalDegree_X_mul_pderiv_le {σ : Type*} (i : σ) (f : MvPolynomial σ R) :
    (X i * pderiv i f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [f.as_sum, map_sum, mul_sum]
  refine totalDegree_finsetSum_le fun m hm ↦ ?_
  rw [X_mul_pderiv_monomial, nsmul_eq_mul, ← C_eq_natCast]
  have hhom : (C (m i : R) * monomial m (f.coeff m)).IsHomogeneous (Finsupp.degree m) :=
    zero_add (Finsupp.degree m) ▸
      (isHomogeneous_C σ (m i : R)).mul (isHomogeneous_monomial _ rfl)
  exact hhom.totalDegree_le.trans
    (Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s.sum fun _ e ↦ e) hm)

theorem totalDegree_cherednikOp_le {N : ℕ} (θ : R) (i : Fin N) (f : MvPolynomial (Fin N) R) :
    (cherednikOp N θ i f).totalDegree ≤ f.totalDegree := by
  rw [cherednikOp_apply]
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · rw [sub_eq_add_neg]
    refine (totalDegree_add _ _).trans (max_le (totalDegree_X_mul_pderiv_le i f) ?_)
    calc
      (-(C (θ * (i : ℕ)) * f)).totalDegree = (C (-(θ * (i : ℕ))) * f).totalDegree := by
        congr 1; simp [map_neg]
      _ ≤ (C (-(θ * (i : ℕ)))).totalDegree + f.totalDegree := totalDegree_mul _ _
      _ = f.totalDegree := by rw [totalDegree_C, zero_add]
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_add _ _).trans (max_le
      (totalDegree_finsetSum_le fun _ _ ↦ totalDegree_X_mul_divDiff_le _ _ _ _)
      (totalDegree_finsetSum_le fun _ _ ↦ totalDegree_X_mul_divDiff_le _ _ _ _))

private lemma rename_X_mul_pderiv {σ τ : Type*} (e : σ ≃ τ) (i : σ) (f : MvPolynomial σ R) :
    rename e (X i * pderiv i f) = X (e i) * pderiv (e i) (rename e f) := by
  rw [map_mul, rename_X, pderiv_rename e.injective]

private lemma swapVar_X_mul_pderiv {σ : Type*} [DecidableEq σ] (a b k : σ)
    (f : MvPolynomial σ R) :
    swapVar a b (X k * pderiv k f) =
      X (Equiv.swap a b k) * pderiv (Equiv.swap a b k) (swapVar a b f) := by
  rw [swapVar_apply, swapVar_apply, rename_X_mul_pderiv]

private lemma swapVar_X_mul_divDiff {σ : Type*} [DecidableEq σ] (a b k i j : σ)
    (f : MvPolynomial σ R) :
    swapVar a b (X k * divDiff i j f) =
      X (Equiv.swap a b k) * divDiff (Equiv.swap a b i) (Equiv.swap a b j) (swapVar a b f) := by
  rw [map_mul, swapVar_X, swapVar_divDiff_of]

/-- First Hecke relation (`eq:Hecke`): $\xi_i(s_i f) - s_i(\xi_{i+1} f) = \theta f$. -/
theorem cherednikOp_comp_adjSwap {N : ℕ} (θ : R) (i : Fin N) (hi : i.val + 1 < N)
    (f : MvPolynomial (Fin N) R) :
    cherednikOp N θ i (adjSwap i hi f) - adjSwap i hi (cherednikOp N θ ⟨i.val + 1, hi⟩ f) =
      θ • f := by
  let i' : Fin N := ⟨i.val + 1, hi⟩
  have hii' : i < i' := by simp [i', Fin.lt_def]
  have hIio : Iio i' = insert i (Iio i) := by
    ext j; simp only [mem_Iio, mem_insert, Fin.ext_iff, Fin.lt_def, i']; omega
  have hIoi : Ioi i = insert i' (Ioi i') := by
    ext j; simp only [mem_Ioi, mem_insert, Fin.ext_iff, Fin.lt_def, i']; omega
  have hnot_i : i ∉ Iio i := by simp
  have hnot_i' : i' ∉ Ioi i' := by simp
  have hsum_Iio : ∑ j ∈ Iio i, adjSwap i hi (X i' * divDiff i' j f) =
      ∑ j ∈ Iio i, X i * divDiff i j (adjSwap i hi f) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < i := mem_Iio.mp hj
    have hji : j ≠ i := hj_lt.ne
    have hji' : j ≠ i' := (hj_lt.trans hii').ne
    rw [adjSwap_apply, swapVar_X_mul_divDiff]
    simp only [i', Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hji hji', adjSwap_apply]
  have hsum_Ioi : ∑ j ∈ Ioi i', adjSwap i hi (X j * divDiff i' j f) =
      ∑ j ∈ Ioi i', X j * divDiff i j (adjSwap i hi f) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_gt : i' < j := mem_Ioi.mp hj
    have hij : j ≠ i := (hii'.trans hj_gt).ne'
    have hi'j : j ≠ i' := hj_gt.ne'
    rw [adjSwap_apply, swapVar_X_mul_divDiff]
    simp only [i', Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hij hi'j, adjSwap_apply]
  have hderiv : adjSwap i hi (X i' * pderiv i' f) = X i * pderiv i (adjSwap i hi f) := by
    rw [adjSwap_apply, swapVar_X_mul_pderiv]
    simp only [i', Equiv.swap_apply_right, adjSwap_apply]
  have hmid1 : X i' * divDiff i i' (adjSwap i hi f) = - (X i' * divDiff i i' f) := by
    rw [adjSwap_apply, divDiff_swapVar, mul_neg]
  have hmid2 : adjSwap i hi (X i' * divDiff i' i f) = - (X i * divDiff i i' f) := by
    rw [adjSwap_apply, map_mul, swapVar_X_right, divDiff_swap_indices, map_neg, swapVar_divDiff,
      mul_neg]
  have hmul : (X i - X i' : MvPolynomial (Fin N) R) * divDiff i i' f = f - adjSwap i hi f :=
    mul_divDiff i i' f
  have hcast : (C (θ * ((i' : ℕ) : R)) : MvPolynomial (Fin N) R) =
      C (θ * (i : ℕ)) + C θ := by
    simp only [i', Nat.cast_add, Nat.cast_one, mul_add, mul_one, map_add]
  have hadjC : ∀ r : R, adjSwap i hi (C r : MvPolynomial (Fin N) R) = C r :=
    fun r ↦ swapVar_C _ _ r
  simp only [cherednikOp_apply, map_add, map_sub]
  change X i * pderiv i (adjSwap i hi f) - C (θ * (i : ℕ)) * adjSwap i hi f +
        C θ * (∑ j ∈ Iio i, X i * divDiff i j (adjSwap i hi f) +
          ∑ j ∈ Ioi i, X j * divDiff i j (adjSwap i hi f)) -
        (adjSwap i hi (X i' * pderiv i' f) - adjSwap i hi (C (θ * (i' : ℕ)) * f) +
          adjSwap i hi (C θ * (∑ j ∈ Iio i', X i' * divDiff i' j f +
            ∑ j ∈ Ioi i', X j * divDiff i' j f))) = θ • f
  rw [hderiv, map_mul (adjSwap i hi) (C _), hadjC, map_mul (adjSwap i hi) (C θ), hadjC,
    map_add (adjSwap i hi), map_sum (adjSwap i hi), map_sum (adjSwap i hi),
    hIio, sum_insert hnot_i, hIoi, sum_insert hnot_i',
    hsum_Iio, hsum_Ioi, hmid1, hmid2, hcast, smul_eq_C_mul]
  calc X i * pderiv i (adjSwap i hi f) - C (θ * (i : ℕ)) * adjSwap i hi f +
        C θ * (∑ j ∈ Iio i, X i * divDiff i j (adjSwap i hi f) +
          (-(X i' * divDiff i i' f) + ∑ j ∈ Ioi i', X j * divDiff i j (adjSwap i hi f))) -
        (X i * pderiv i (adjSwap i hi f) - (C (θ * (i : ℕ)) + C θ) * adjSwap i hi f +
          C θ * (-(X i * divDiff i i' f) + ∑ j ∈ Iio i, X i * divDiff i j (adjSwap i hi f) +
            ∑ j ∈ Ioi i', X j * divDiff i j (adjSwap i hi f)))
      = C θ * adjSwap i hi f + C θ * ((X i - X i') * divDiff i i' f) := by ring
    _ = C θ * adjSwap i hi f + C θ * (f - adjSwap i hi f) := by rw [hmul]
    _ = C θ * f := by ring

/-- Second Hecke relation (`eq:Hecke`): $\xi_{i+1}(s_i f) - s_i(\xi_i f) = -\theta f$. -/
theorem cherednikOp_succ_comp_adjSwap {N : ℕ} (θ : R) (i : Fin N) (hi : i.val + 1 < N)
    (f : MvPolynomial (Fin N) R) :
    cherednikOp N θ ⟨i.val + 1, hi⟩ (adjSwap i hi f) - adjSwap i hi (cherednikOp N θ i f) =
      -(θ • f) := by
  have h := congrArg (adjSwap i hi) (cherednikOp_comp_adjSwap θ i hi (adjSwap i hi f))
  simp only [map_sub, adjSwap_adjSwap, map_smul] at h
  rw [← h]
  ring

/-- Commutation of $\xi_i$ with swaps $s_{ab}$ whose indices lie on the same side of $i$. -/
theorem cherednikOp_comp_swapVar_of_same_side {N : ℕ} (θ : R) (i a b : Fin N)
    (hside : (a < i ∧ b < i) ∨ (i < a ∧ i < b) ∨ a = b) (f : MvPolynomial (Fin N) R) :
    cherednikOp N θ i (swapVar a b f) = swapVar a b (cherednikOp N θ i f) := by
  rcases eq_or_ne a b with rfl | _
  · simp
  have hia : i ≠ a := by
    rcases hside with ⟨h, _⟩ | ⟨h, _⟩ | rfl <;> [exact h.ne'; exact h.ne; contradiction]
  have hib : i ≠ b := by
    rcases hside with ⟨_, h⟩ | ⟨_, h⟩ | rfl <;> [exact h.ne'; exact h.ne; contradiction]
  have he_i : Equiv.swap a b i = i := Equiv.swap_apply_of_ne_of_ne hia hib
  have hlt_iff : ∀ j : Fin N, Equiv.swap a b j < i ↔ j < i := fun j ↦ by
    rcases hside with ⟨ha, hb⟩ | ⟨ha, hb⟩ | hab
    · by_cases hja : j = a
      · subst hja; simp [ha, hb]
      · by_cases hjb : j = b
        · subst hjb; simp [ha, hb]
        · simp [Equiv.swap_apply_of_ne_of_ne hja hjb]
    · by_cases hja : j = a
      · subst hja; simp [not_lt_of_gt ha, not_lt_of_gt hb]
      · by_cases hjb : j = b
        · subst hjb; simp [not_lt_of_gt ha, not_lt_of_gt hb]
        · simp [Equiv.swap_apply_of_ne_of_ne hja hjb]
    · contradiction
  have hgt_iff : ∀ j : Fin N, i < Equiv.swap a b j ↔ i < j := fun j ↦ by
    rcases hside with ⟨ha, hb⟩ | ⟨ha, hb⟩ | hab
    · by_cases hja : j = a
      · subst hja; simp [not_lt_of_gt ha, not_lt_of_gt hb]
      · by_cases hjb : j = b
        · subst hjb; simp [not_lt_of_gt ha, not_lt_of_gt hb]
        · simp [Equiv.swap_apply_of_ne_of_ne hja hjb]
    · by_cases hja : j = a
      · subst hja; simp [ha, hb]
      · by_cases hjb : j = b
        · subst hjb; simp [ha, hb]
        · simp [Equiv.swap_apply_of_ne_of_ne hja hjb]
    · contradiction
  have hIio : ∑ j ∈ Iio i, X i * divDiff i j (swapVar a b f) =
      swapVar a b (∑ j ∈ Iio i, X i * divDiff i j f) := by
    rw [map_sum]
    refine Finset.sum_equiv (Equiv.swap a b) (fun j ↦ by simp [hlt_iff j]) fun j _ ↦ ?_
    rw [swapVar_X_mul_divDiff, he_i, Equiv.swap_apply_self]
  have hIoi : ∑ j ∈ Ioi i, X j * divDiff i j (swapVar a b f) =
      swapVar a b (∑ j ∈ Ioi i, X j * divDiff i j f) := by
    rw [map_sum]
    refine Finset.sum_equiv (Equiv.swap a b) (fun j ↦ by simp [hgt_iff j]) fun j _ ↦ ?_
    rw [swapVar_X_mul_divDiff, he_i, Equiv.swap_apply_self]
  have hderiv : X i * pderiv i (swapVar a b f) = swapVar a b (X i * pderiv i f) := by
    rw [swapVar_X_mul_pderiv, he_i]
  simp only [cherednikOp_apply, map_add, map_sub]
  rw [hderiv, hIio, hIoi, ← map_add (swapVar a b),
    map_mul (swapVar a b) (C _), map_mul (swapVar a b) (C _), swapVar_C, swapVar_C]

/-- Far Hecke relation (`eq:Hecke`): $\xi_i s_j = s_j \xi_i$ for $j \neq i - 1, i$. -/
theorem cherednikOp_comp_adjSwap_of_ne {N : ℕ} (θ : R) (i j : Fin N) (hj : j.val + 1 < N)
    (hne1 : i ≠ j) (hne2 : i.val ≠ j.val + 1) (f : MvPolynomial (Fin N) R) :
    cherednikOp N θ i (adjSwap j hj f) = adjSwap j hj (cherednikOp N θ i f) := by
  refine cherednikOp_comp_swapVar_of_same_side θ i j ⟨j.val + 1, hj⟩ ?_ f
  have h1 : j.val ≠ i.val := fun h ↦ hne1 (Fin.ext h.symm)
  rcases Nat.lt_or_gt_of_ne h1 with hlt | hgt
  · left; exact ⟨hlt, Nat.lt_of_le_of_ne hlt hne2.symm⟩
  · right; left; exact ⟨hgt, Nat.lt_trans hgt (Nat.lt_succ_self _)⟩

end CherednikOp

end TauCeti
