module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Localization.AtPrime.Basic

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Iterated Derivations and Taylor Local Length Bounds

This module proves the local-length lower bound used in the weighted multiplicity estimate for
Kunrui Yu's theorem:

* `powDeriv`, `iterDeriv`: iterated applications of commuting `k`-derivations on a commutative
  `k`-algebra `R`, satisfying the multivariate Leibniz rule.
* `length_localizedModule_ge_choose`: if `p` is a prime ideal of a `k`-algebra `R` over a field `k`
  of characteristic `0`, `I ≤ p` is an ideal whose elements vanish modulo `p` under all iterated
  derivations of order `≤ T'` along `t` commuting derivations `D₁, …, Dₜ`, and there exist
  `a₁, …, aₜ ∈ p` with non-vanishing Jacobian determinant `det (Dᵢ aⱼ mod p) ≠ 0`, then
  `((T' + t).choose t : ℕ∞) ≤ Module.length R_p (R ⧸ I)_p`.

The proof constructs the truncated Taylor ring homomorphism
`Θ : R →+* MvPolynomial (Fin t) κ ⧸ J_{T'}` (where `κ = FractionRing (R ⧸ p)`), lifts it to a
surjective `R_p`-module map `(R ⧸ I)_p → MvPolynomial (Fin t) κ ⧸ J_{T'}` via Jacobian inversion,
and exhibits an explicit strictly increasing chain of `R_p`-submodules of length `(T' + t).choose t`
indexed by monomials of total degree `≤ T'` in decreasing degree order.
-/

public section

open BigOperators

namespace NumberField.YuPadic

section IteratedDerivations

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]

/-- `n`-fold iterate of a `k`-derivation `D : Derivation k R R` as a `k`-linear map. -/
@[expose] def powDeriv (D : Derivation k R R) : ℕ → (R →ₗ[k] R)
  | 0 => LinearMap.id
  | n + 1 => D.toLinearMap.comp (powDeriv D n)

@[simp]
theorem powDeriv_zero (D : Derivation k R R) (x : R) : powDeriv D 0 x = x := rfl

@[simp]
theorem powDeriv_succ (D : Derivation k R R) (n : ℕ) (x : R) :
    powDeriv D (n + 1) x = D (powDeriv D n x) := rfl

@[simp]
theorem powDeriv_one_apply (D : Derivation k R R) (x : R) : powDeriv D 1 x = D x := rfl

theorem powDeriv_add (D : Derivation k R R) (m n : ℕ) (x : R) :
    powDeriv D (m + n) x = powDeriv D m (powDeriv D n x) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, powDeriv_succ, powDeriv_succ, ih]

theorem powDeriv_comm {D₁ D₂ : Derivation k R R}
    (hcomm : ∀ x, D₁ (D₂ x) = D₂ (D₁ x)) (m n : ℕ) (x : R) :
    powDeriv D₁ m (powDeriv D₂ n x) = powDeriv D₂ n (powDeriv D₁ m x) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [powDeriv_succ, ih]
    clear ih
    induction n generalizing x with
    | zero => simp
    | succ n ih' =>
      rw [powDeriv_succ, powDeriv_succ, ← ih', hcomm]

theorem powDeriv_one_eq_zero (D : Derivation k R R) {n : ℕ} (hn : n ≠ 0) :
    powDeriv D n 1 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  induction m with
  | zero => simp
  | succ m ih => rw [powDeriv_succ, ih (Nat.succ_ne_zero m), map_zero]

/-- Univariate Leibniz rule for `powDeriv D n (x * y)`. -/
theorem powDeriv_mul (D : Derivation k R R) (n : ℕ) (x y : R) :
    powDeriv D n (x * y) =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : R) * powDeriv D j x * powDeriv D (n - j) y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [powDeriv_succ, ih, map_sum]
    have hterm : ∀ j ∈ Finset.range (n + 1),
        D ((n.choose j : R) * powDeriv D j x * powDeriv D (n - j) y) =
          (n.choose j : R) * powDeriv D (j + 1) x * powDeriv D (n - j) y +
          (n.choose j : R) * powDeriv D j x * powDeriv D (n - j + 1) y := by
      intro j _
      have hcast : D (n.choose j : R) = 0 := by
        rw [show (n.choose j : R) = algebraMap k R (n.choose j : k) by simp, D.map_algebraMap]
      rw [D.leibniz, D.leibniz, hcast]
      simp only [powDeriv_succ, smul_eq_mul]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    -- Reindex the first sum by `j + 1` and combine using Pascal's identity.
    have hshift : ∑ j ∈ Finset.range (n + 1),
          (n.choose j : R) * powDeriv D (j + 1) x * powDeriv D (n - j) y =
        ∑ j ∈ Finset.Ico 1 (n + 2),
          (n.choose (j - 1) : R) * powDeriv D j x * powDeriv D (n + 1 - j) y := by
      refine Finset.sum_nbij' (fun j ↦ j + 1) (fun j ↦ j - 1) ?_ ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
      · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
      · intro j _; omega
      · intro j hj; rw [Finset.mem_Ico] at hj; omega
      · intro j hj; rw [Finset.mem_range] at hj
        simp only [Nat.succ_sub_succ, Nat.sub_zero]
    have hsplit1 : ∑ j ∈ Finset.Ico 1 (n + 2),
          (n.choose (j - 1) : R) * powDeriv D j x * powDeriv D (n + 1 - j) y =
        (∑ j ∈ Finset.Ico 1 (n + 1),
          (n.choose (j - 1) : R) * powDeriv D j x * powDeriv D (n + 1 - j) y) +
        powDeriv D (n + 1) x * y := by
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1)]
      simp
    have hsplit2 : ∑ j ∈ Finset.range (n + 1),
          (n.choose j : R) * powDeriv D j x * powDeriv D (n - j + 1) y =
        x * powDeriv D (n + 1) y +
        ∑ j ∈ Finset.Ico 1 (n + 1),
          (n.choose j : R) * powDeriv D j x * powDeriv D (n + 1 - j) y := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n + 1)]
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, powDeriv_zero, Nat.sub_zero]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      rw [show n - j + 1 = n + 1 - j by omega]
    have hrhs : ∑ j ∈ Finset.range (n + 2),
          ((n + 1).choose j : R) * powDeriv D j x * powDeriv D (n + 1 - j) y =
        x * powDeriv D (n + 1) y +
        (∑ j ∈ Finset.Ico 1 (n + 1),
          ((n + 1).choose j : R) * powDeriv D j x * powDeriv D (n + 1 - j) y) +
        powDeriv D (n + 1) x * y := by
      rw [Finset.sum_range_succ, Finset.range_eq_Ico,
        Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n + 1)]
      simp
    rw [hshift, hsplit1, hsplit2, hrhs]
    have hmid : (∑ j ∈ Finset.Ico 1 (n + 1),
          (n.choose (j - 1) : R) * powDeriv D j x * powDeriv D (n + 1 - j) y) +
        (∑ j ∈ Finset.Ico 1 (n + 1),
          (n.choose j : R) * powDeriv D j x * powDeriv D (n + 1 - j) y) =
        ∑ j ∈ Finset.Ico 1 (n + 1),
          ((n + 1).choose j : R) * powDeriv D j x * powDeriv D (n + 1 - j) y := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      rw [Nat.succ_sub_one, Nat.choose_succ_succ, Nat.cast_add]
      ring
    calc ((∑ j ∈ Finset.Ico 1 (n + 1),
              (n.choose (j - 1) : R) * powDeriv D j x * powDeriv D (n + 1 - j) y) +
            powDeriv D (n + 1) x * y) +
          (x * powDeriv D (n + 1) y +
            ∑ j ∈ Finset.Ico 1 (n + 1),
              (n.choose j : R) * powDeriv D j x * powDeriv D (n + 1 - j) y)
        = x * powDeriv D (n + 1) y +
          ((∑ j ∈ Finset.Ico 1 (n + 1),
              (n.choose (j - 1) : R) * powDeriv D j x * powDeriv D (n + 1 - j) y) +
            ∑ j ∈ Finset.Ico 1 (n + 1),
              (n.choose j : R) * powDeriv D j x * powDeriv D (n + 1 - j) y) +
          powDeriv D (n + 1) x * y := by ring
      _ = x * powDeriv D (n + 1) y +
          (∑ j ∈ Finset.Ico 1 (n + 1),
              ((n + 1).choose j : R) * powDeriv D j x * powDeriv D (n + 1 - j) y) +
          powDeriv D (n + 1) x * y := by rw [hmid]

/-- Auxiliary fold for `iterDeriv` along a list of coordinate indices. -/
private def iterDerivAux {t : ℕ} (D : Fin t → Derivation k R R) (α : Fin t → ℕ) :
    List (Fin t) → (R →ₗ[k] R)
  | [] => LinearMap.id
  | i :: l => (powDeriv (D i) (α i)).comp (iterDerivAux D α l)

/-- Multivariate iterated derivation `D^α = D₀^{α₀} ∘ ⋯ ∘ D_{t-1}^{α_{t-1}}`. -/
def iterDeriv {t : ℕ} (D : Fin t → Derivation k R R) (α : Fin t → ℕ) : R →ₗ[k] R :=
  iterDerivAux D α (List.finRange t)

private theorem iterDerivAux_congr {t : ℕ} (D : Fin t → Derivation k R R)
    {α β : Fin t → ℕ} {l : List (Fin t)} (h : ∀ i ∈ l, α i = β i) (x : R) :
    iterDerivAux D α l x = iterDerivAux D β l x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    simp only [iterDerivAux, LinearMap.comp_apply]
    rw [h i (List.mem_cons_self ..), ih fun j hj ↦ h j (List.mem_cons_of_mem _ hj)]

@[simp]
theorem iterDeriv_zero {t : ℕ} (D : Fin t → Derivation k R R) (x : R) :
    iterDeriv D 0 x = x := by
  unfold iterDeriv
  suffices ∀ l : List (Fin t), iterDerivAux D 0 l x = x from this _
  intro l
  induction l with
  | nil => rfl
  | cons i l ih => simp [iterDerivAux, ih]

theorem iterDeriv_single_one {t : ℕ} (D : Fin t → Derivation k R R) (i : Fin t) (x : R) :
    iterDeriv D (Pi.single i 1) x = D i x := by
  unfold iterDeriv
  suffices ∀ l : List (Fin t), l.Nodup →
      iterDerivAux D (Pi.single i 1) l x = if i ∈ l then D i x else x by
    simpa [List.mem_finRange] using this (List.finRange t) (List.nodup_finRange t)
  intro l hl
  induction l with
  | nil => simp [iterDerivAux]
  | cons j l ih =>
    rw [List.nodup_cons] at hl
    simp only [iterDerivAux, LinearMap.comp_apply, ih hl.2, List.mem_cons]
    by_cases hji : j = i
    · subst hji
      simp [hl.1]
    · have h0 : Pi.single (M := fun _ ↦ ℕ) i 1 j = 0 := Pi.single_eq_of_ne hji _
      rw [h0, powDeriv_zero]
      simp [Ne.symm hji]

theorem iterDeriv_one_eq_zero {t : ℕ} (D : Fin t → Derivation k R R)
    {α : Fin t → ℕ} (hα : α ≠ 0) : iterDeriv D α 1 = 0 := by
  have ⟨i₀, hi₀⟩ : ∃ i, α i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hα (funext hall)
  unfold iterDeriv
  suffices ∀ l : List (Fin t), (∃ i ∈ l, α i ≠ 0) → iterDerivAux D α l 1 = 0 from
    this (List.finRange t) ⟨i₀, List.mem_finRange i₀, hi₀⟩
  intro l
  induction l with
  | nil => rintro ⟨_, h, _⟩; cases h
  | cons j l ih =>
    rintro ⟨i, hi, hne⟩
    simp only [iterDerivAux, LinearMap.comp_apply]
    rcases List.mem_cons.mp hi with rfl | hil
    · by_cases hrest : ∃ m ∈ l, α m ≠ 0
      · rw [ih hrest, map_zero]
      · push Not at hrest
        have h1 : iterDerivAux D α l 1 = 1 := by
          rw [iterDerivAux_congr D (β := 0) (fun m hm ↦ hrest m hm)]
          clear hrest ih hne
          induction l with
          | nil => rfl
          | cons a b ihb => simp [iterDerivAux, ihb]
        rw [h1, powDeriv_one_eq_zero _ hne]
    · rw [ih ⟨i, hil, hne⟩, map_zero]

/-- Multivariate Leibniz rule for `iterDerivAux` over a `Nodup` list of coordinates. -/
private theorem iterDerivAux_mul {t : ℕ} (D : Fin t → Derivation k R R)
    (α : Fin t → ℕ) (l : List (Fin t)) (hl : l.Nodup) (x y : R) :
    iterDerivAux D α l (x * y) =
      ∑ β ∈ Fintype.piFinset (fun i : Fin t ↦ if i ∈ l then Finset.range (α i + 1) else {0}),
        (∏ i ∈ l.toFinset, ((α i).choose (β i) : R)) *
          iterDerivAux D β l x * iterDerivAux D (α - β) l y := by
  induction l with
  | nil =>
    have huniq : Fintype.piFinset (fun _ : Fin t ↦ ({0} : Finset ℕ)) = {0} := by
      ext β
      simp only [Fintype.mem_piFinset, Finset.mem_singleton, funext_iff, Pi.zero_apply]
    simp [iterDerivAux, huniq]
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    rcases hl with ⟨hil, hnodup⟩
    simp only [iterDerivAux, LinearMap.comp_apply]
    rw [ih hnodup, map_sum]
    set S_tail : Finset (Fin t → ℕ) :=
      Fintype.piFinset (fun j : Fin t ↦ if j ∈ l then Finset.range (α j + 1) else {0})
    set S_full : Finset (Fin t → ℕ) :=
      Fintype.piFinset (fun j : Fin t ↦ if j ∈ i :: l then Finset.range (α j + 1) else {0})
    have hstep : ∀ β ∈ S_tail,
        powDeriv (D i) (α i)
          ((∏ j ∈ l.toFinset, ((α j).choose (β j) : R)) *
            iterDerivAux D β l x * iterDerivAux D (α - β) l y) =
        ∑ a ∈ Finset.range (α i + 1),
          ((∏ j ∈ (i :: l).toFinset, ((α j).choose (Function.update β i a j) : R)) *
            powDeriv (D i) a (iterDerivAux D (Function.update β i a) l x) *
            powDeriv (D i) ((α - Function.update β i a) i)
              (iterDerivAux D (α - Function.update β i a) l y)) := by
      intro β _
      set C : ℕ := ∏ j ∈ l.toFinset, (α j).choose (β j)
      have hC_cast : (∏ j ∈ l.toFinset, ((α j).choose (β j) : R)) = (C : R) := by
        simp [C]
      have hsmul_C : ∀ z : R, (C : R) * z = (C : k) • z := fun z ↦ by
        simp [Algebra.smul_def]
      rw [hC_cast, mul_assoc, hsmul_C, map_smul, ← hsmul_C, powDeriv_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hi_not : i ∉ l.toFinset := by simpa [List.mem_toFinset] using hil
      have hprod_eq : ∏ j ∈ (i :: l).toFinset, ((α j).choose (Function.update β i a j) : R) =
          ((α i).choose a : R) * (C : R) := by
        rw [List.toFinset_cons, Finset.prod_insert hi_not, Function.update_self, ← hC_cast]
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hne : j ≠ i := fun h ↦ hi_not (h ▸ hj)
        rw [Function.update_of_ne hne]
      have hx_eq : iterDerivAux D (Function.update β i a) l x = iterDerivAux D β l x :=
        iterDerivAux_congr D (fun j hj ↦
          Function.update_of_ne (fun (h : j = i) ↦ hil (h ▸ hj)) a β) x
      have hy_eq : iterDerivAux D (α - Function.update β i a) l y = iterDerivAux D (α - β) l y :=
        iterDerivAux_congr D (fun j hj ↦ by
          have hne : j ≠ i := fun h ↦ hil (h ▸ hj)
          simp [Pi.sub_apply, Function.update_of_ne hne]) y
      have hsub_i : (α - Function.update β i a) i = α i - a := by
        simp [Pi.sub_apply]
      rw [hprod_eq, hx_eq, hy_eq, hsub_i]
      ring
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_product']
    -- Biject `S_tail ×ˢ Finset.range (α i + 1)` with `S_full` via `(β, a) ↦ Function.update β i a`.
    refine Finset.sum_nbij' (fun p ↦ Function.update p.1 i p.2)
      (fun γ ↦ (Function.update γ i 0, γ i)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨β, a⟩ hba
      rw [Finset.mem_product] at hba
      rcases hba with ⟨hβ, ha⟩
      rw [Fintype.mem_piFinset] at hβ ⊢
      intro j
      dsimp only
      by_cases hji : j = i
      · subst hji; simpa using ha
      · have hjmem : j ∈ i :: l ↔ j ∈ l := by simp [hji]
        simp only [Function.update_of_ne hji, hjmem]
        exact hβ j
    · intro γ hγ
      rw [Fintype.mem_piFinset] at hγ
      rw [Finset.mem_product, Fintype.mem_piFinset]
      refine ⟨fun j ↦ ?_, ?_⟩
      · dsimp only
        by_cases hji : j = i
        · subst hji; simp [hil]
        · have hjmem : j ∈ i :: l ↔ j ∈ l := by simp [hji]
          simp only [Function.update_of_ne hji]
          simpa only [hjmem] using hγ j
      · simpa using hγ i
    · rintro ⟨β, a⟩ hba
      rw [Finset.mem_product] at hba
      rcases hba with ⟨hβ, _⟩
      rw [Fintype.mem_piFinset] at hβ
      have hβi : β i = 0 := by simpa [hil] using hβ i
      ext j
      · by_cases hji : j = i
        · subst hji; simp [hβi]
        · simp [Function.update_of_ne hji]
      · simp
    · intro γ _
      ext j
      by_cases hji : j = i
      · subst hji; simp
      · simp [Function.update_of_ne hji]
    · rintro ⟨β, a⟩ _
      dsimp only
      rw [Function.update_self]

/-- Multivariate Leibniz rule for `iterDeriv`. -/
theorem iterDeriv_mul {t : ℕ} (D : Fin t → Derivation k R R)
    (α : Fin t → ℕ) (x y : R) :
    iterDeriv D α (x * y) =
      ∑ β ∈ Fintype.piFinset (fun i : Fin t ↦ Finset.range (α i + 1)),
        (∏ i : Fin t, ((α i).choose (β i) : R)) *
          iterDeriv D β x * iterDeriv D (α - β) y := by
  have h := iterDerivAux_mul D α (List.finRange t) (List.nodup_finRange t) x y
  have hpi : Fintype.piFinset (fun i : Fin t ↦
      if i ∈ List.finRange t then Finset.range (α i + 1) else {0}) =
      Fintype.piFinset (fun i : Fin t ↦ Finset.range (α i + 1)) := by
    congr 1; ext i; simp [List.mem_finRange]
  have hfin : (List.finRange t).toFinset = Finset.univ := by
    ext i; simp
  simpa only [iterDeriv, hpi, hfin] using h

/-- Peeling off the last coordinate of `iterDeriv` on `Fin (t + 1)`. -/
theorem iterDeriv_succ {t : ℕ} (D : Fin (t + 1) → Derivation k R R)
    (α : Fin (t + 1) → ℕ) (x : R) :
    iterDeriv D α x =
      iterDeriv (fun i : Fin t ↦ D i.castSucc) (fun i : Fin t ↦ α i.castSucc)
        (powDeriv (D (Fin.last t)) (α (Fin.last t)) x) := by
  have happend : ∀ (l₁ l₂ : List (Fin (t + 1))) (y : R),
      iterDerivAux D α (l₁ ++ l₂) y = iterDerivAux D α l₁ (iterDerivAux D α l₂ y) := by
    intro l₁ l₂ y
    induction l₁ with
    | nil => rfl
    | cons i l ih => simp only [List.cons_append, iterDerivAux, LinearMap.comp_apply, ih]
  have hmap : ∀ (l : List (Fin t)) (y : R),
      iterDerivAux D α (l.map Fin.castSucc) y =
        iterDerivAux (fun i : Fin t ↦ D i.castSucc) (fun i : Fin t ↦ α i.castSucc) l y := by
    intro l y
    induction l with
    | nil => rfl
    | cons i l ih => simp only [List.map_cons, iterDerivAux, LinearMap.comp_apply, ih]
  have hrange : List.finRange (t + 1) = (List.finRange t).map Fin.castSucc ++ [Fin.last t] := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      by_cases hi : i < t
      · rw [List.getElem_finRange, List.getElem_append_left (by simpa using hi),
          List.getElem_map, List.getElem_finRange]
        rfl
      · have hit : i = t := by simp at h1; omega
        subst hit
        rw [List.getElem_finRange, List.getElem_append_right (by simp)]
        simp [Fin.last]
  unfold iterDeriv
  rw [hrange, happend, hmap]
  rfl

/-- `iterDeriv` commutes with any `k`-algebra homomorphism intertwining the derivations. -/
theorem iterDeriv_map_of_comm {R₁ R₂ : Type*} [CommRing R₁] [Algebra k R₁]
    [CommRing R₂] [Algebra k R₂] (f : R₁ →ₐ[k] R₂)
    {t : ℕ} (D₁ : Fin t → Derivation k R₁ R₁) (D₂ : Fin t → Derivation k R₂ R₂)
    (hcomm : ∀ i x, D₂ i (f x) = f (D₁ i x)) (α : Fin t → ℕ) (x : R₁) :
    iterDeriv D₂ α (f x) = f (iterDeriv D₁ α x) := by
  have hpow : ∀ (i : Fin t) (m : ℕ) (y : R₁),
      powDeriv (D₂ i) m (f y) = f (powDeriv (D₁ i) m y) := by
    intro i m
    induction m with
    | zero => intro y; rfl
    | succ m ih =>
      intro y
      rw [powDeriv_succ, powDeriv_succ, ih, hcomm]
  unfold iterDeriv
  suffices ∀ l : List (Fin t), iterDerivAux D₂ α l (f x) = f (iterDerivAux D₁ α l x) from this _
  intro l
  induction l with
  | nil => rfl
  | cons i l ih => simp only [iterDerivAux, LinearMap.comp_apply, ih, hpow]

/-- If every derivation `D i` preserves an ideal `I`, then `iterDeriv D α` preserves `I`. -/
theorem iterDeriv_mem_of_mapsTo {t : ℕ} (D : Fin t → Derivation k R R)
    (I : Ideal R) (hI : ∀ i, ∀ x ∈ I, D i x ∈ I) (α : Fin t → ℕ) {x : R} (hx : x ∈ I) :
    iterDeriv D α x ∈ I := by
  have hpow : ∀ (i : Fin t) (m : ℕ) {y : R}, y ∈ I → powDeriv (D i) m y ∈ I := by
    intro i m
    induction m with
    | zero => intro y hy; exact hy
    | succ m ih => intro y hy; rw [powDeriv_succ]; exact hI i _ (ih hy)
  unfold iterDeriv
  suffices ∀ l : List (Fin t), iterDerivAux D α l x ∈ I from this _
  intro l
  induction l with
  | nil => exact hx
  | cons i l ih => simp only [iterDerivAux, LinearMap.comp_apply]; exact hpow i (α i) ih

end IteratedDerivations

section TaylorLength

variable {k R : Type*} [Field k] [CharZero k] [CommRing R] [Algebra k R]

/-- Truncated ideal of `MvPolynomial (Fin t) κ`: polynomials whose coefficients vanish on all
exponents of total degree `≤ T'`. -/
private def truncIdeal (κ : Type*) [Field κ] (t T' : ℕ) : Ideal (MvPolynomial (Fin t) κ) where
  carrier := {f | ∀ u : Fin t →₀ ℕ, (∑ i, u i) ≤ T' → f.coeff u = 0}
  zero_mem' := fun _ _ ↦ by simp
  add_mem' := fun hf hg u hu ↦ by simp [hf u hu, hg u hu]
  smul_mem' := fun g f hf u hu ↦ by
    classical
    change (g * f).coeff u = 0
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun vw hvw ↦ ?_
    rw [Finset.mem_antidiagonal] at hvw
    have hw : ∑ i, vw.2 i ≤ T' := by
      have hle : ∑ i, vw.2 i ≤ ∑ i, u i := by
        rw [← hvw]
        exact Finset.sum_le_sum fun i _ ↦ Nat.le_add_left _ _
      exact hle.trans hu
    rw [hf vw.2 hw, mul_zero]

/-- Degree-`d` filtration ideal in `MvPolynomial (Fin t) κ`: polynomials vanishing on all
exponents of total degree `< d`. -/
private def degIdeal (κ : Type*) [Field κ] (t d : ℕ) : Ideal (MvPolynomial (Fin t) κ) where
  carrier := {f | ∀ u : Fin t →₀ ℕ, (∑ i, u i) < d → f.coeff u = 0}
  zero_mem' := fun _ _ ↦ by simp
  add_mem' := fun hf hg u hu ↦ by simp [hf u hu, hg u hu]
  smul_mem' := fun g f hf u hu ↦ by
    classical
    change (g * f).coeff u = 0
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun vw hvw ↦ ?_
    rw [Finset.mem_antidiagonal] at hvw
    have hw : ∑ i, vw.2 i < d := by
      have hle : ∑ i, vw.2 i ≤ ∑ i, u i := by
        rw [← hvw]
        exact Finset.sum_le_sum fun i _ ↦ Nat.le_add_left _ _
      exact lt_of_le_of_lt hle hu
    rw [hf vw.2 hw, mul_zero]

private theorem degIdeal_mul_mem {κ : Type*} [Field κ] {t d₁ d₂ : ℕ}
    {f g : MvPolynomial (Fin t) κ} (hf : f ∈ degIdeal κ t d₁) (hg : g ∈ degIdeal κ t d₂) :
    f * g ∈ degIdeal κ t (d₁ + d₂) := by
  classical
  intro u hu
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun vw hvw ↦ ?_
  rw [Finset.mem_antidiagonal] at hvw
  have hsum : (∑ i, vw.1 i) + (∑ i, vw.2 i) = ∑ i, u i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have := congrArg (fun z : Fin t →₀ ℕ ↦ z i) hvw
    simpa [add_apply] using this
  by_cases h1 : ∑ i, vw.1 i < d₁
  · rw [hf vw.1 h1, zero_mul]
  · have h2 : ∑ i, vw.2 i < d₂ := by omega
    rw [hg vw.2 h2, mul_zero]

private theorem degIdeal_pow_mem {κ : Type*} [Field κ] {t d : ℕ}
    {f : MvPolynomial (Fin t) κ} (hf : f ∈ degIdeal κ t d) (m : ℕ) :
    f ^ m ∈ degIdeal κ t (m * d) := by
  induction m with
  | zero => intro u hu; simp at hu
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact degIdeal_mul_mem ih hf

private theorem eq_zero_of_sum_lt_one {t : ℕ} {u : Fin t →₀ ℕ} (h : (∑ i, u i) < 1) : u = 0 := by
  ext i
  simp only [FunLike.coe_zero, Pi.zero_apply]
  have hle : u i ≤ ∑ j, u j :=
    Finset.single_le_sum (f := fun j ↦ u j) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

private theorem mvCoeff_sub {κ : Type*} [Field κ] {t : ℕ}
    (f g : MvPolynomial (Fin t) κ) (u : Fin t →₀ ℕ) :
    (f - g).coeff u = f.coeff u - g.coeff u :=
  map_sub (MvPolynomial.lcoeff κ u) f g

private theorem mvCoeff_add {κ : Type*} [Field κ] {t : ℕ}
    (f g : MvPolynomial (Fin t) κ) (u : Fin t →₀ ℕ) :
    (f + g).coeff u = f.coeff u + g.coeff u :=
  map_add (MvPolynomial.lcoeff κ u) f g

/-- Finite set of exponent vectors `u : Fin t →₀ ℕ` of total degree `≤ T'`. -/
private noncomputable def boundedExponents (t T' : ℕ) : Finset (Fin t →₀ ℕ) :=
  (Fintype.piFinset (fun _ : Fin t ↦ Finset.range (T' + 1))).map
    ⟨Finsupp.equivFunOnFinite.symm, Finsupp.equivFunOnFinite.symm.injective⟩
  |>.filter fun u ↦ (∑ i, u i) ≤ T'

private theorem mem_boundedExponents {t T' : ℕ} {u : Fin t →₀ ℕ} :
    u ∈ boundedExponents t T' ↔ (∑ i, u i) ≤ T' := by
  unfold boundedExponents
  simp only [Finset.mem_filter, Finset.mem_map, Fintype.mem_piFinset, Finset.mem_range,
    Function.Embedding.coeFn_mk]
  constructor
  · exact fun h ↦ h.2
  · intro hu
    refine ⟨⟨u, fun i ↦ ?_, by ext i; rfl⟩, hu⟩
    have hle : u i ≤ ∑ j, u j :=
      Finset.single_le_sum (f := fun j ↦ u j) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega

/-- Stars-and-bars cardinality of `{ u : Fin t →₀ ℕ | ∑ i, u i ≤ T' }`. -/
private theorem card_boundedExponents (t T' : ℕ) :
    (boundedExponents t T').card = (T' + t).choose t := by
  induction t generalizing T' with
  | zero =>
    have h : boundedExponents 0 T' = {0} := by
      ext u; simp [mem_boundedExponents, Finsupp.ext_iff]
    simp [h]
  | succ t ih =>
    have hpart : (boundedExponents (t + 1) T').card =
        ∑ k ∈ Finset.range (T' + 1), (boundedExponents t (T' - k)).card := by
      let fib : ℕ → Finset (Fin (t + 1) →₀ ℕ) :=
        fun k ↦ (boundedExponents (t + 1) T').filter fun u ↦ u (Fin.last t) = k
      have hbiUnion : boundedExponents (t + 1) T' = (Finset.range (T' + 1)).biUnion fib := by
        ext u
        simp only [fib, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        constructor
        · intro hu
          have hle : u (Fin.last t) ≤ ∑ i, u i :=
            Finset.single_le_sum (f := fun i ↦ u i) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_univ _)
          have hu' := mem_boundedExponents.mp hu
          exact ⟨u (Fin.last t), by omega, hu, rfl⟩
        · rintro ⟨_, _, hu, _⟩; exact hu
      have hdisj : Set.PairwiseDisjoint (Finset.range (T' + 1) : Set ℕ) fib := by
        intro k₁ _ k₂ _ hne
        change Disjoint (fib k₁) (fib k₂)
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        rw [Finset.mem_filter] at hu1 hu2
        exact hne (hu1.2.symm.trans hu2.2)
      rw [hbiUnion, Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      refine Finset.card_nbij'
        (fun u ↦ Finsupp.equivFunOnFinite.symm (fun i : Fin t ↦ u i.castSucc))
        (fun v ↦ Finsupp.equivFunOnFinite.symm
          (Fin.snoc (α := fun _ ↦ ℕ) (fun i : Fin t ↦ v i) k))
        ?_ ?_ ?_ ?_
      · intro u hu
        rw [Finset.mem_coe] at hu ⊢
        simp only [fib, Finset.mem_filter, mem_boundedExponents] at hu ⊢
        have hsum := Fin.sum_univ_castSucc (fun i : Fin (t + 1) ↦ u i)
        have : ∑ i : Fin t, u i.castSucc + k ≤ T' := by rw [← hu.2, ← hsum]; exact hu.1
        change ∑ i : Fin t, u i.castSucc ≤ T' - k
        omega
      · intro v hv
        rw [Finset.mem_coe] at hv ⊢
        simp only [fib, Finset.mem_filter, mem_boundedExponents] at hv ⊢
        have hsum := Fin.sum_univ_castSucc
          (fun i : Fin (t + 1) ↦ Fin.snoc (α := fun _ ↦ ℕ) (fun j : Fin t ↦ v j) k i)
        simp only [Fin.snoc_castSucc, Fin.snoc_last] at hsum
        refine ⟨?_, by change Fin.snoc (α := fun _ ↦ ℕ) (fun j : Fin t ↦ v j) k (Fin.last t) = k
                       simp⟩
        change ∑ i : Fin (t + 1), Fin.snoc (α := fun _ ↦ ℕ) (fun j : Fin t ↦ v j) k i ≤ T'
        rw [hsum]; omega
      · intro u hu
        rw [Finset.mem_coe] at hu
        simp only [fib, Finset.mem_filter] at hu
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · change Fin.snoc (α := fun _ ↦ ℕ) (fun j : Fin t ↦ u j.castSucc) k (Fin.last t) =
            u (Fin.last t)
          simp [hu.2]
        · change Fin.snoc (α := fun _ ↦ ℕ) (fun j : Fin t ↦ u j.castSucc) k j.castSucc =
            u j.castSucc
          simp
      · intro v _
        ext i
        change Fin.snoc (α := fun _ ↦ ℕ) (fun j : Fin t ↦ v j) k i.castSucc = v i
        simp
    rw [hpart]
    simp_rw [ih]
    have hrev : ∑ k ∈ Finset.range (T' + 1), (T' - k + t).choose t =
        ∑ j ∈ Finset.range (T' + 1), (j + t).choose t := by
      refine Finset.sum_nbij' (fun k ↦ T' - k) (fun j ↦ T' - j) ?_ ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
      · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
      · intro k hk; rw [Finset.mem_range] at hk; omega
      · intro j hj; rw [Finset.mem_range] at hj; omega
      · intro k _; rfl
    rw [hrev]
    simpa [add_comm, add_left_comm, add_assoc] using Nat.sum_range_add_choose T' t

/-- Divided Taylor coefficient `π (iterDeriv D α x) / ∏ i, (α i)!` in a field `κ` of
characteristic `0`. -/
private noncomputable def taylorCoeff {κ : Type*} [Field κ] {t : ℕ}
    (D : Fin t → Derivation k R R) (π : R →+* κ) (α : Fin t → ℕ) (x : R) : κ :=
  π (iterDeriv D α x) / ∏ i : Fin t, ((α i).factorial : κ)

omit [CharZero k] in
private theorem taylorCoeff_mul {κ : Type*} [Field κ] [CharZero κ] {t : ℕ}
    (D : Fin t → Derivation k R R) (π : R →+* κ) (u : Fin t →₀ ℕ) (x y : R) :
    taylorCoeff D π u (x * y) =
      ∑ vw ∈ Finset.antidiagonal u, taylorCoeff D π vw.1 x * taylorCoeff D π vw.2 y := by
  classical
  unfold taylorCoeff iterDeriv
  rw [iterDerivAux_mul D u (List.finRange t) (List.nodup_finRange t) x y, map_sum]
  have hpi_eq : Fintype.piFinset
        (fun i : Fin t ↦ if i ∈ List.finRange t then Finset.range (u i + 1) else {0}) =
      Fintype.piFinset (fun i : Fin t ↦ Finset.range (u i + 1)) := by
    simp [List.mem_finRange]
  rw [hpi_eq, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_nbij'
    (fun β ↦ (Finsupp.equivFunOnFinite.symm β, Finsupp.equivFunOnFinite.symm (u - β)))
    (fun vw ↦ (vw.1 : Fin t → ℕ)) ?_ ?_ ?_ ?_ ?_
  · intro β hβ
    rw [Fintype.mem_piFinset] at hβ
    rw [Finset.mem_antidiagonal]
    ext i
    have hi : β i ≤ u i := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hβ i))
    change β i + (u i - β i) = u i
    omega
  · intro vw hvw
    rw [Finset.mem_antidiagonal] at hvw
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    have hi : vw.1 i + vw.2 i = u i := by
      have := congrArg (fun z : Fin t →₀ ℕ ↦ z i) hvw
      simpa [add_apply] using this
    omega
  · intro β _; ext i; rfl
  · intro vw hvw
    rw [Finset.mem_antidiagonal] at hvw
    ext i
    · rfl
    · have hi : vw.1 i + vw.2 i = u i := by
        have := congrArg (fun z : Fin t →₀ ℕ ↦ z i) hvw
        simpa [add_apply] using this
      change u i - vw.1 i = vw.2 i
      omega
  · intro β hβ
    rw [Fintype.mem_piFinset] at hβ
    have htoFinset : (List.finRange t).toFinset = Finset.univ := by
      ext i; simp
    rw [htoFinset, map_mul, map_mul, map_prod, ← div_eq_mul_inv]
    have hratio : (∏ i : Fin t, π ((u i).choose (β i) : R)) /
          (∏ i : Fin t, ((u i).factorial : κ)) =
        1 / ((∏ i : Fin t, ((β i).factorial : κ)) *
          (∏ i : Fin t, ((((u : Fin t → ℕ) - β) i).factorial : κ))) := by
      have hne1 : (∏ i : Fin t, ((u i).factorial : κ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne2 : (∏ i : Fin t, ((β i).factorial : κ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne3 : (∏ i : Fin t, ((((u : Fin t → ℕ) - β) i).factorial : κ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [div_eq_div_iff hne1 (mul_ne_zero hne2 hne3), one_mul, ← Finset.prod_mul_distrib,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi : β i ≤ u i := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hβ i))
      have hnat := Nat.choose_mul_factorial_mul_factorial hi
      have hcast := congrArg (Nat.cast (R := κ)) hnat
      push_cast at hcast
      simpa [map_natCast, Pi.sub_apply, mul_assoc] using hcast
    have hx_eq : iterDerivAux D (Finsupp.equivFunOnFinite.symm β) (List.finRange t) x =
        iterDerivAux D β (List.finRange t) x := rfl
    have hy_eq :
        iterDerivAux D (Finsupp.equivFunOnFinite.symm ((u : Fin t → ℕ) - β)) (List.finRange t) y =
        iterDerivAux D ((u : Fin t → ℕ) - β) (List.finRange t) y := rfl
    have hf1 : (∏ i : Fin t, (((Finsupp.equivFunOnFinite.symm β) i).factorial : κ)) =
        ∏ i : Fin t, ((β i).factorial : κ) := rfl
    have hf2 :
        (∏ i : Fin t, (((Finsupp.equivFunOnFinite.symm ((u : Fin t → ℕ) - β)) i).factorial : κ)) =
        ∏ i : Fin t, ((((u : Fin t → ℕ) - β) i).factorial : κ) := rfl
    rw [hx_eq, hy_eq, hf1, hf2]
    calc (∏ x : Fin t, π ((u x).choose (β x) : R)) *
            π (iterDerivAux D β (List.finRange t) x) *
            π (iterDerivAux D ((u : Fin t → ℕ) - β) (List.finRange t) y) /
            (∏ i : Fin t, ((u i).factorial : κ))
        = ((∏ i : Fin t, π ((u i).choose (β i) : R)) / (∏ i : Fin t, ((u i).factorial : κ))) *
            (π (iterDerivAux D β (List.finRange t) x) *
              π (iterDerivAux D ((u : Fin t → ℕ) - β) (List.finRange t) y)) := by ring
      _ = (1 / ((∏ i : Fin t, ((β i).factorial : κ)) *
              (∏ i : Fin t, ((((u : Fin t → ℕ) - β) i).factorial : κ)))) *
            (π (iterDerivAux D β (List.finRange t) x) *
              π (iterDerivAux D ((u : Fin t → ℕ) - β) (List.finRange t) y)) := by rw [hratio]
      _ = (π (iterDerivAux D β (List.finRange t) x) / (∏ i : Fin t, ((β i).factorial : κ))) *
            (π (iterDerivAux D ((u : Fin t → ℕ) - β) (List.finRange t) y) /
              (∏ i : Fin t, ((((u : Fin t → ℕ) - β) i).factorial : κ))) := by ring

/-- **Taylor local length lower bound**: if `I` (with `p` prime in a `k`-algebra `R` over a
characteristic-`0` field `k`) vanishes modulo `p` under all iterated derivations of order `≤ T'`
along `t` derivations `D`, and `a₁, …, aₜ ∈ p` have non-vanishing Jacobian determinant
modulo `p`, then `Module.length R_p (R ⧸ I)_p ≥ (T' + t).choose t`. -/
theorem length_localizedModule_ge_choose
    (p I : Ideal R) [p.IsPrime]
    {t T' : ℕ} (D : Fin t → Derivation k R R)
    (hvan : ∀ x ∈ I, ∀ α : Fin t → ℕ, (∑ i, α i) ≤ T' → iterDeriv D α x ∈ p)
    (a : Fin t → R) (ha : ∀ j, a j ∈ p)
    (hdet : Matrix.det (fun j i : Fin t ↦ Ideal.Quotient.mk p (D i (a j))) ≠ 0) :
    ((T' + t).choose t : ℕ∞) ≤
      Module.length (Localization.AtPrime p) (LocalizedModule p.primeCompl (R ⧸ I)) := by
  classical
  -- Set up the residue field `κ = FractionRing (R ⧸ p)` and truncated polynomial ring `A`.
  let κ := FractionRing (R ⧸ p)
  have hchar0 : CharZero κ := by
    have hk_inj : Function.Injective (algebraMap k (R ⧸ p)) := (algebraMap k (R ⧸ p)).injective
    have hfrac_inj : Function.Injective (algebraMap (R ⧸ p) κ) :=
      IsFractionRing.injective (R ⧸ p) κ
    have hcomp : Function.Injective ((algebraMap (R ⧸ p) κ).comp (algebraMap k (R ⧸ p))) :=
      hfrac_inj.comp hk_inj
    exact ⟨fun a b hab ↦ Nat.cast_injective (R := k) (hcomp (by simpa [map_natCast] using hab))⟩
  let π : R →+* κ := (algebraMap (R ⧸ p) κ).comp (Ideal.Quotient.mk p)
  have hkerπ : ∀ x : R, π x = 0 ↔ x ∈ p := fun x ↦ by
    simp only [π, RingHom.comp_apply]
    rw [map_eq_zero_iff _ (IsFractionRing.injective (R ⧸ p) κ), Ideal.Quotient.eq_zero_iff_mem]
  let J : Ideal (MvPolynomial (Fin t) κ) := truncIdeal κ t T'
  let A := MvPolynomial (Fin t) κ ⧸ J
  let mkA : MvPolynomial (Fin t) κ →+* A := Ideal.Quotient.mk J
  -- Raw Taylor polynomial of degree `≤ T'`.
  let taylorPoly : R → MvPolynomial (Fin t) κ := fun x ↦
    ∑ u ∈ boundedExponents t T', MvPolynomial.monomial u (taylorCoeff D π u x)
  have htaylor_coeff : ∀ (x : R) (u : Fin t →₀ ℕ), (∑ i, u i) ≤ T' →
      (taylorPoly x).coeff u = taylorCoeff D π u x := by
    intro x u hu
    simp only [taylorPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq]
    simp [mem_boundedExponents.mpr hu]
  -- Truncated Taylor ring homomorphism `Θ : R →+* A`.
  let Θ : R →+* A :=
    { toFun := fun x ↦ mkA (taylorPoly x)
      map_one' := by
        change mkA (taylorPoly 1) = mkA 1
        rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
        intro u hu
        rw [mvCoeff_sub, htaylor_coeff 1 u hu, MvPolynomial.coeff_one]
        by_cases hu0 : u = 0
        · subst hu0
          simp [taylorCoeff, π]
        · have hne : (u : Fin t → ℕ) ≠ 0 := fun h ↦ hu0 (by ext i; exact congrFun h i)
          simp [hu0, taylorCoeff, iterDeriv_one_eq_zero D hne]
      map_mul' := fun x y ↦ by
        change mkA (taylorPoly (x * y)) = mkA (taylorPoly x * taylorPoly y)
        rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
        intro u hu
        rw [mvCoeff_sub, htaylor_coeff (x * y) u hu, MvPolynomial.coeff_mul,
          taylorCoeff_mul D π u x y, sub_eq_zero]
        refine Finset.sum_congr rfl fun vw hvw ↦ ?_
        rw [Finset.mem_antidiagonal] at hvw
        have h1 : ∑ i, vw.1 i ≤ T' := by
          have : ∑ i, vw.1 i ≤ ∑ i, u i := by
            rw [← hvw]; exact Finset.sum_le_sum fun i _ ↦ Nat.le_add_right _ _
          exact this.trans hu
        have h2 : ∑ i, vw.2 i ≤ T' := by
          have : ∑ i, vw.2 i ≤ ∑ i, u i := by
            rw [← hvw]; exact Finset.sum_le_sum fun i _ ↦ Nat.le_add_left _ _
          exact this.trans hu
        rw [htaylor_coeff x vw.1 h1, htaylor_coeff y vw.2 h2]
      map_zero' := by
        change mkA (taylorPoly 0) = mkA 0
        rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
        intro u hu
        simp [htaylor_coeff 0 u hu, taylorCoeff]
      map_add' := fun x y ↦ by
        change mkA (taylorPoly (x + y)) = mkA (taylorPoly x + taylorPoly y)
        rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
        intro u hu
        simp only [mvCoeff_sub, mvCoeff_add,
          htaylor_coeff (x + y) u hu, htaylor_coeff x u hu, htaylor_coeff y u hu, taylorCoeff,
          map_add, add_div, sub_self] }
  -- Every `s ∈ p.primeCompl` maps to a unit in `A` (`π s ≠ 0` plus nilpotent).
  have hunit : ∀ s : p.primeCompl, IsUnit (Θ s) := by
    intro s
    have hs0 : π s ≠ 0 := fun h ↦ s.property ((hkerπ s).mp h)
    have hu : IsUnit (mkA (MvPolynomial.C (π s))) :=
      (IsUnit.mk0 (π s) hs0).map (mkA.comp MvPolynomial.C)
    have hdiff_deg : taylorPoly s - MvPolynomial.C (π s) ∈ degIdeal κ t 1 := by
      intro u hu1
      have hu0 : u = 0 := eq_zero_of_sum_lt_one hu1
      subst hu0
      rw [mvCoeff_sub, htaylor_coeff s 0 (by simp), MvPolynomial.coeff_C]
      simp [taylorCoeff]
    have hnil : IsNilpotent (Θ s - mkA (MvPolynomial.C (π s))) := by
      refine ⟨T' + 1, ?_⟩
      change (mkA (taylorPoly s - MvPolynomial.C (π s))) ^ (T' + 1) = 0
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      intro u hu
      exact degIdeal_pow_mem hdiff_deg (T' + 1) u (by simpa [mul_one] using Nat.lt_succ_of_le hu)
    have hEq : Θ s = (Θ s - mkA (MvPolynomial.C (π s))) + mkA (MvPolynomial.C (π s)) := by ring
    rw [hEq]
    exact hnil.isUnit_add_right_of_commute hu (Commute.all _ _)
  -- Lift `Θ` to `Θ_loc : Localization.AtPrime p →+* A`.
  let Θ_loc : Localization.AtPrime p →+* A := IsLocalization.lift hunit
  have hΘ_loc_alg : ∀ x : R, Θ_loc (algebraMap R (Localization.AtPrime p) x) = Θ x :=
    IsLocalization.lift_eq hunit
  -- `Θ` vanishes on `I`.
  have hΘ_I : ∀ x ∈ I, Θ x = 0 := by
    intro x hx
    change mkA (taylorPoly x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    intro u hu
    rw [htaylor_coeff x u hu]
    simp only [taylorCoeff, (hkerπ _).mpr (hvan x hx u hu), zero_div]
  let Θ_quot : R ⧸ I →+* A := Ideal.Quotient.lift I Θ hΘ_I
  -- Give `A` the `Localization.AtPrime p`-algebra/module structure via `Θ_loc`.
  let _ : Algebra (Localization.AtPrime p) A := Θ_loc.toAlgebra
  -- Build the `Localization.AtPrime p`-linear map `Φ : (R ⧸ I)_p →ₗ[R_p] A`.
  let invUnit : p.primeCompl → A := fun s ↦ (((hunit s).unit⁻¹ : Aˣ) : A)
  have hinvUnit_mul : ∀ s : p.primeCompl, Θ s * invUnit s = 1 := fun s ↦ (hunit s).mul_val_inv
  have hinvUnit_eq : ∀ s : p.primeCompl,
      Θ_loc (IsLocalization.mk' (Localization.AtPrime p) 1 s) = invUnit s := by
    intro s
    have hmul := congrArg Θ_loc (IsLocalization.mk'_spec' (Localization.AtPrime p) 1 s)
    rw [map_mul, hΘ_loc_alg, hΘ_loc_alg, map_one] at hmul
    have h := congrArg (fun z ↦ invUnit s * z) hmul
    rw [mul_one, ← mul_assoc, mul_comm (invUnit s) (Θ s), hinvUnit_mul s, one_mul] at h
    exact h
  have hinvUnit_mul_comp : ∀ s₁ s₂ : p.primeCompl, invUnit (s₁ * s₂) = invUnit s₁ * invUnit s₂ := by
    intro s₁ s₂
    have h1 : Θ (s₁ * s₂) * (invUnit s₁ * invUnit s₂) = 1 := by
      rw [map_mul]
      calc (Θ s₁ * Θ s₂) * (invUnit s₁ * invUnit s₂)
          = (Θ s₁ * invUnit s₁) * (Θ s₂ * invUnit s₂) := by ring
        _ = 1 := by rw [hinvUnit_mul s₁, hinvUnit_mul s₂, mul_one]
    calc invUnit (s₁ * s₂)
        = invUnit (s₁ * s₂) * 1 := (mul_one _).symm
      _ = invUnit (s₁ * s₂) * (Θ (s₁ * s₂) * (invUnit s₁ * invUnit s₂)) := by rw [h1]
      _ = (Θ (s₁ * s₂) * invUnit (s₁ * s₂)) * (invUnit s₁ * invUnit s₂) := by ring
      _ = invUnit s₁ * invUnit s₂ := by rw [← Submonoid.coe_mul, hinvUnit_mul (s₁ * s₂), one_mul]
  let Φ_fun : LocalizedModule p.primeCompl (R ⧸ I) → A := fun w ↦
    w.liftOn (fun q ↦ invUnit q.2 * Θ_quot q.1) (by
      rintro ⟨y₁, s₁⟩ ⟨y₂, s₂⟩ ⟨u, hu⟩
      obtain ⟨x₁, rfl⟩ := Ideal.Quotient.mk_surjective y₁
      obtain ⟨x₂, rfl⟩ := Ideal.Quotient.mk_surjective y₂
      change (u : R) • ((s₂ : R) • Ideal.Quotient.mk I x₁) =
        (u : R) • ((s₁ : R) • Ideal.Quotient.mk I x₂) at hu
      have hmem : (u : R) * ((s₂ : R) * x₁ - (s₁ : R) * x₂) ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        simp only [map_mul, map_sub]
        have hu' : Ideal.Quotient.mk I ((u : R) * ((s₂ : R) * x₁)) =
            Ideal.Quotient.mk I ((u : R) * ((s₁ : R) * x₂)) := by
          simpa [Algebra.smul_def, mul_assoc] using hu
        rw [map_mul, map_mul, map_mul, map_mul] at hu'
        rw [mul_sub, hu', sub_self]
      have h0 := hΘ_I _ hmem
      simp only [map_mul, map_sub] at h0
      have h0' : Θ s₂ * Θ x₁ - Θ s₁ * Θ x₂ = 0 := by
        have h := congrArg (fun z ↦ invUnit u * z) h0
        rw [mul_zero, ← mul_assoc, mul_comm (invUnit u) (Θ u), hinvUnit_mul u, one_mul] at h
        exact h
      have hEq : Θ s₂ * Θ x₁ = Θ s₁ * Θ x₂ := sub_eq_zero.mp h0'
      change invUnit s₁ * Θ x₁ = invUnit s₂ * Θ x₂
      calc invUnit s₁ * Θ x₁
          = invUnit s₁ * ((Θ s₂ * invUnit s₂) * Θ x₁) := by
            rw [hinvUnit_mul s₂, one_mul]
        _ = invUnit s₁ * (invUnit s₂ * (Θ s₂ * Θ x₁)) := by ring
        _ = invUnit s₁ * (invUnit s₂ * (Θ s₁ * Θ x₂)) := by rw [hEq]
        _ = invUnit s₂ * ((Θ s₁ * invUnit s₁) * Θ x₂) := by ring
        _ = invUnit s₂ * Θ x₂ := by rw [hinvUnit_mul s₁, one_mul])
  have hΦ_mk : ∀ (x : R) (s : p.primeCompl),
      Φ_fun (LocalizedModule.mk (Ideal.Quotient.mk I x) s) = invUnit s * Θ x := fun x s ↦ by
    exact LocalizedModule.liftOn_mk _ (Ideal.Quotient.mk I x) s
  let Φ : LocalizedModule p.primeCompl (R ⧸ I) →ₗ[Localization.AtPrime p] A :=
    { toFun := Φ_fun
      map_add' := fun w₁ w₂ ↦ by
        induction w₁ using LocalizedModule.induction_on with
        | h y₁ s₁ =>
          induction w₂ using LocalizedModule.induction_on with
          | h y₂ s₂ =>
            obtain ⟨x₁, rfl⟩ := Ideal.Quotient.mk_surjective y₁
            obtain ⟨x₂, rfl⟩ := Ideal.Quotient.mk_surjective y₂
            rw [LocalizedModule.mk_add_mk]
            have hadd : s₂ • Ideal.Quotient.mk I x₁ + s₁ • Ideal.Quotient.mk I x₂ =
                Ideal.Quotient.mk I ((s₂ : R) * x₁ + (s₁ : R) * x₂) := by
              simp [Submonoid.smul_def, Algebra.smul_def]
            rw [hadd, hΦ_mk, hΦ_mk, hΦ_mk, map_add, map_mul, map_mul, hinvUnit_mul_comp s₁ s₂]
            calc (invUnit s₁ * invUnit s₂) * (Θ s₂ * Θ x₁ + Θ s₁ * Θ x₂)
                = invUnit s₁ * ((Θ s₂ * invUnit s₂) * Θ x₁) +
                    invUnit s₂ * ((Θ s₁ * invUnit s₁) * Θ x₂) := by ring
              _ = invUnit s₁ * Θ x₁ + invUnit s₂ * Θ x₂ := by
                  rw [hinvUnit_mul s₁, hinvUnit_mul s₂, one_mul, one_mul]
      map_smul' := fun z w ↦ by
        obtain ⟨⟨r, t⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl z
        induction w using LocalizedModule.induction_on with
        | h y s =>
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
          change Φ_fun (IsLocalization.mk' (Localization.AtPrime p) r t •
              LocalizedModule.mk (Ideal.Quotient.mk I x) s) =
            Θ_loc (IsLocalization.mk' (Localization.AtPrime p) r t) *
              Φ_fun (LocalizedModule.mk (Ideal.Quotient.mk I x) s)
          rw [← Localization.mk_eq_mk', LocalizedModule.mk_smul_mk]
          have hsmul : r • Ideal.Quotient.mk I x = Ideal.Quotient.mk I (r * x) := by
            simp [Algebra.smul_def]
          rw [hsmul, hΦ_mk, hΦ_mk, map_mul]
          have hmk_eq : Θ_loc (IsLocalization.mk' (Localization.AtPrime p) r t) =
              invUnit t * Θ r := by
            have h1 : IsLocalization.mk' (Localization.AtPrime p) r t =
                IsLocalization.mk' (Localization.AtPrime p) 1 t *
                  algebraMap R (Localization.AtPrime p) r := by
              rw [← IsLocalization.mk'_one (M := p.primeCompl) (Localization.AtPrime p) r,
                ← IsLocalization.mk'_mul, one_mul, mul_one]
            rw [h1, map_mul, hinvUnit_eq t, hΘ_loc_alg r]
          rw [Localization.mk_eq_mk', hmk_eq, hinvUnit_mul_comp t s]
          ring }
  -- Prove `Θ_loc : Localization.AtPrime p →+* A` is surjective by induction on degree filtration.
  have hΘ_loc_surj : Function.Surjective Θ_loc := by
    let S : Subring A := Θ_loc.range
    -- Every constant `c ∈ κ` lifts to an element of `S` modulo `degIdeal 1`.
    have hlift_const : ∀ c : κ, ∃ f : MvPolynomial (Fin t) κ,
        mkA f ∈ S ∧ f - MvPolynomial.C c ∈ degIdeal κ t 1 := by
      intro c
      obtain ⟨q, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := R ⧸ p) c
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective s
      have hy_not : y ∉ p := by
        intro hyp
        have hs0 : s = 0 := by
          rw [← hy, Ideal.Quotient.eq_zero_iff_mem]; exact hyp
        exact (mem_nonZeroDivisors_iff_ne_zero.mp hs) hs0
      set y' : p.primeCompl := ⟨y, hy_not⟩
      set z : Localization.AtPrime p := IsLocalization.mk' (Localization.AtPrime p) x y'
      obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (Θ_loc z)
      refine ⟨f, ⟨z, hf.symm⟩, ?_⟩
      intro u hu1
      have hu0 : u = 0 := eq_zero_of_sum_lt_one hu1
      subst hu0
      simp only [mvCoeff_sub, MvPolynomial.coeff_C, ↓reduceIte, sub_eq_zero]
      have hspec := congrArg Θ_loc (IsLocalization.mk'_spec' (Localization.AtPrime p) x y')
      rw [map_mul, hΘ_loc_alg y, hΘ_loc_alg x, ← hf] at hspec
      change mkA (taylorPoly y * f) = mkA (taylorPoly x) at hspec
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem] at hspec
      have h0 := hspec 0 (by simp)
      rw [mvCoeff_sub, MvPolynomial.coeff_mul, Finsupp.antidiagonal_zero,
        Finset.sum_singleton, htaylor_coeff y 0 (by simp), htaylor_coeff x 0 (by simp),
        sub_eq_zero] at h0
      simp only [taylorCoeff, FunLike.coe_zero, iterDeriv_zero, Pi.zero_apply,
        Nat.factorial_zero, Nat.cast_one, Finset.prod_const_one, div_one] at h0
      have hπy : π y = algebraMap (R ⧸ p) κ s := by simp [π, hy]
      have hπy_ne : π y ≠ 0 := fun h ↦ hy_not ((hkerπ y).mp h)
      have hdiv : (algebraMap (R ⧸ p) κ (Ideal.Quotient.mk p x)) /
          (algebraMap (R ⧸ p) κ s) = π x / π y := by simp [π, hπy]
      rw [hdiv, eq_div_iff hπy_ne, mul_comm]
      exact h0
    -- Handle `T' = 0` directly via `hlift_const`.
    by_cases hT0 : T' = 0
    · intro y
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨f, ⟨z, hz⟩, hfdeg⟩ := hlift_const (g.coeff 0)
      refine ⟨z, ?_⟩
      rw [hz]
      change mkA f = mkA g
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      intro u hu
      have hu0 : u = 0 := eq_zero_of_sum_lt_one (by omega)
      subst hu0
      have h0 := hfdeg 0 (by simp)
      simp only [mvCoeff_sub, MvPolynomial.coeff_C, ↓reduceIte, sub_eq_zero] at h0
      rw [mvCoeff_sub, h0, sub_self]
    have hT1 : 1 ≤ T' := Nat.pos_of_ne_zero hT0
    -- Lift each coordinate `X i` to an element of `S` modulo `degIdeal 2` via Jacobian inversion.
    let M : Matrix (Fin t) (Fin t) κ := fun j i ↦ π (D i (a j))
    have hdetM : M.det ≠ 0 := by
      let M₀ : Matrix (Fin t) (Fin t) (R ⧸ p) := fun j i ↦ Ideal.Quotient.mk p (D i (a j))
      have hmap : M.det = algebraMap (R ⧸ p) κ M₀.det := by
        rw [RingHom.map_det]
        rfl
      rw [hmap]
      exact (map_ne_zero_iff _ (IsFractionRing.injective (R ⧸ p) κ)).mpr hdet
    have hdetUnit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdetM
    let N : Matrix (Fin t) (Fin t) κ := M⁻¹
    have hNM : N * M = 1 := Matrix.nonsing_inv_mul M hdetUnit
    have hlift_X : ∀ i : Fin t, ∃ f : MvPolynomial (Fin t) κ,
        mkA f ∈ S ∧ f ∈ degIdeal κ t 1 ∧ f - MvPolynomial.X i ∈ degIdeal κ t 2 := by
      intro i
      choose cPoly hcS hcDeg using fun j : Fin t ↦ hlift_const (N i j)
      let f : MvPolynomial (Fin t) κ := ∑ j : Fin t, cPoly j * taylorPoly (a j)
      refine ⟨f, ?_, ?_, ?_⟩
      · rw [map_sum]
        refine S.sum_mem fun j _ ↦ ?_
        rw [map_mul]
        exact S.mul_mem (hcS j) ⟨algebraMap R (Localization.AtPrime p) (a j), hΘ_loc_alg (a j)⟩
      · refine (degIdeal κ t 1).sum_mem fun j _ ↦ ?_
        refine (degIdeal κ t 1).mul_mem_left (cPoly j) ?_
        intro u hu1
        have hu0 : u = 0 := eq_zero_of_sum_lt_one hu1
        subst hu0
        rw [htaylor_coeff (a j) 0 (by simp)]
        simp [taylorCoeff, (hkerπ _).mpr (ha j)]
      · intro u hu2
        have hsum_le : ∑ m, u m ≤ 1 := by omega
        by_cases hu0 : u = 0
        · subst hu0
          rw [mvCoeff_sub, MvPolynomial.coeff_X]
          have hne : (0 : Fin t →₀ ℕ) ≠ Finsupp.single i 1 :=
            Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
          simp only [hne, ↓reduceIte, sub_zero, f, MvPolynomial.coeff_sum]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [MvPolynomial.coeff_mul, Finsupp.antidiagonal_zero, Finset.sum_singleton,
            htaylor_coeff (a j) 0 (by simp)]
          simp [taylorCoeff, (hkerπ _).mpr (ha j)]
        · -- `u = Finsupp.single r 1` for a unique `r : Fin t`.
          have hex : ∃ r : Fin t, u = Finsupp.single r 1 := by
            have ⟨r, hr⟩ : ∃ r : Fin t, u r ≠ 0 := by
              by_contra h
              push Not at h
              exact hu0 (Finsupp.ext h)
            refine ⟨r, Finsupp.ext fun m ↦ ?_⟩
            by_cases hmr : m = r
            · subst hmr
              have hle : u m ≤ ∑ j, u j :=
                Finset.single_le_sum (f := fun j ↦ u j) (fun _ _ ↦ Nat.zero_le _)
                  (Finset.mem_univ m)
              rw [Finsupp.single_eq_same]; omega
            · rw [Finsupp.single_eq_of_ne hmr]
              have hpair : u r + u m ≤ ∑ j, u j := by
                have hsub : ({r, m} : Finset (Fin t)) ⊆ Finset.univ := Finset.subset_univ _
                have hle := Finset.sum_le_sum_of_subset (f := fun j ↦ u j) hsub
                rwa [Finset.sum_pair (Ne.symm hmr)] at hle
              omega
          rcases hex with ⟨r, rfl⟩
          rw [mvCoeff_sub, MvPolynomial.coeff_X, sub_eq_zero]
          simp only [f, MvPolynomial.coeff_sum]
          have hterm : ∀ j : Fin t,
              (cPoly j * taylorPoly (a j)).coeff (Finsupp.single r 1) =
                N i j * M j r := by
            intro j
            rw [MvPolynomial.coeff_mul]
            have hanti : Finset.antidiagonal (Finsupp.single r 1) =
                {(0, Finsupp.single r 1), (Finsupp.single r 1, 0)} := by
              ext ⟨v, w⟩
              simp only [Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton,
                Prod.mk.injEq]
              constructor
              · intro hvw
                have hsr : v r + w r = 1 := by
                  have := congrArg (fun z : Fin t →₀ ℕ ↦ z r) hvw
                  simpa using this
                have hother : ∀ m ≠ r, v m = 0 ∧ w m = 0 := fun m hmr ↦ by
                  have := congrArg (fun z : Fin t →₀ ℕ ↦ z m) hvw
                  simpa [Finsupp.single_eq_of_ne hmr] using this
                by_cases hvr : v r = 0
                · left
                  refine ⟨Finsupp.ext fun m ↦ ?_, Finsupp.ext fun m ↦ ?_⟩
                  · by_cases hmr : m = r
                    · subst hmr; simpa using hvr
                    · simpa using (hother m hmr).1
                  · by_cases hmr : m = r
                    · subst hmr; simp; omega
                    · simp [Finsupp.single_eq_of_ne hmr, (hother m hmr).2]
                · right
                  refine ⟨Finsupp.ext fun m ↦ ?_, Finsupp.ext fun m ↦ ?_⟩
                  · by_cases hmr : m = r
                    · subst hmr; simp; omega
                    · simp [Finsupp.single_eq_of_ne hmr, (hother m hmr).1]
                  · by_cases hmr : m = r
                    · subst hmr; simp; omega
                    · simpa using (hother m hmr).2
              · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
            rw [hanti, Finset.sum_pair (by
              intro h
              have := congrArg (fun p : (Fin t →₀ ℕ) × (Fin t →₀ ℕ) ↦ p.1 r) h
              simp at this)]
            have ha0 : (taylorPoly (a j)).coeff 0 = 0 := by
              rw [htaylor_coeff (a j) 0 (by simp)]
              simp [taylorCoeff, (hkerπ _).mpr (ha j)]
            have hc0 : (cPoly j).coeff 0 = N i j := by
              have h0 := hcDeg j 0 (by simp)
              simp only [mvCoeff_sub, MvPolynomial.coeff_C, ↓reduceIte, sub_eq_zero] at h0
              exact h0
            have ha1 : (taylorPoly (a j)).coeff (Finsupp.single r 1) = M j r := by
              rw [htaylor_coeff (a j) (Finsupp.single r 1) (by simpa using hT1)]
              unfold taylorCoeff
              have hcoe : (Finsupp.single r 1 : Fin t → ℕ) = Pi.single r 1 := by
                ext m
                by_cases hmr : m = r
                · subst hmr; simp
                · simp [Finsupp.single_eq_of_ne hmr, Pi.single_eq_of_ne hmr]
              have hprod1 : ∏ m : Fin t, (((Finsupp.single r 1 : Fin t →₀ ℕ) m).factorial : κ) =
                  1 := by
                refine Finset.prod_eq_one fun m _ ↦ ?_
                by_cases hmr : m = r
                · subst hmr; simp
                · simp [Finsupp.single_eq_of_ne hmr]
              rw [hprod1, div_one, hcoe, iterDeriv_single_one]
            rw [ha0, mul_zero, add_zero, hc0, ha1]
          rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
          have hNM_entry := congrFun (congrFun hNM i) r
          simp only [Matrix.mul_apply, Matrix.one_apply] at hNM_entry
          rw [hNM_entry]
          have hiff : i = r ↔ (Finsupp.single r 1 : Fin t →₀ ℕ) = Finsupp.single i 1 := by
            constructor
            · rintro rfl; rfl
            · intro h
              by_contra hne
              have := congrArg (fun z : Fin t →₀ ℕ ↦ z i) h
              simp [Finsupp.single_eq_of_ne hne] at this
          simp [hiff]
    choose xPoly hxS hxDeg1 hxDeg2 using hlift_X
    -- By induction on `k ≤ T' + 1`, every element of `degIdeal (T' + 1 - k)` maps into `S`.
    have hind : ∀ k ≤ T' + 1, ∀ g ∈ degIdeal κ t (T' + 1 - k), mkA g ∈ S := by
      intro k
      induction k with
      | zero =>
        intro _ g hg
        have h0 : mkA g = 0 := by
          rw [Ideal.Quotient.eq_zero_iff_mem]
          intro u hu
          exact hg u (by omega)
        rw [h0]
        exact S.zero_mem
      | succ k ih =>
        intro hk g hg
        set d : ℕ := T' - k
        have hdk : T' + 1 - (k + 1) = d := by omega
        have hdk1 : T' + 1 - k = d + 1 := by omega
        rw [hdk] at hg
        let Sd : Finset (Fin t →₀ ℕ) :=
          (boundedExponents t T').filter fun u ↦ (∑ i, u i) = d
        choose cPoly hcS hcDeg using fun u : Fin t →₀ ℕ ↦ hlift_const (g.coeff u)
        let term : (Fin t →₀ ℕ) → MvPolynomial (Fin t) κ :=
          fun u ↦ cPoly u * ∏ i : Fin t, (xPoly i) ^ (u i)
        have hterm_S : ∀ u, mkA (term u) ∈ S := fun u ↦ by
          simp only [term, map_mul, map_prod, map_pow]
          exact S.mul_mem (hcS u) (S.prod_mem fun i _ ↦ S.pow_mem (hxS i) _)
        have hterm_approx : ∀ u ∈ Sd,
            term u - MvPolynomial.monomial u (g.coeff u) ∈ degIdeal κ t (d + 1) := by
          intro u hu
          have hud : ∑ i, u i = d := (Finset.mem_filter.mp hu).2
          have hprod_diff : ∀ s : Finset (Fin t),
              (∏ i ∈ s, (xPoly i) ^ (u i)) - (∏ i ∈ s, (MvPolynomial.X i) ^ (u i)) ∈
                degIdeal κ t ((∑ i ∈ s, u i) + 1) ∧
              (∏ i ∈ s, (xPoly i) ^ (u i)) ∈ degIdeal κ t (∑ i ∈ s, u i) ∧
              (∏ i ∈ s, (MvPolynomial.X i) ^ (u i)) ∈ degIdeal κ t (∑ i ∈ s, u i) := by
            intro s
            induction s using Finset.induction_on with
            | empty =>
              refine ⟨by simp, ?_, ?_⟩ <;> intro v hv <;> simp at hv
            | @insert i s his ihs =>
              rw [Finset.prod_insert his, Finset.prod_insert his, Finset.sum_insert his]
              have hpow : ∀ m : ℕ,
                  (xPoly i) ^ m - (MvPolynomial.X i) ^ m ∈ degIdeal κ t (m + 1) ∧
                  (xPoly i) ^ m ∈ degIdeal κ t m ∧
                  (MvPolynomial.X i) ^ m ∈ degIdeal κ t m := by
                intro m
                have hX1 : MvPolynomial.X i ∈ degIdeal κ t 1 := by
                  intro v hv1
                  have hv0 : v = 0 := eq_zero_of_sum_lt_one hv1
                  subst hv0
                  rw [MvPolynomial.coeff_X]
                  have hne : (0 : Fin t →₀ ℕ) ≠ Finsupp.single i 1 :=
                    Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
                  simp [hne]
                induction m with
                | zero =>
                  refine ⟨by simp, ?_, ?_⟩ <;> intro v hv <;> simp at hv
                | succ m ihm =>
                  refine ⟨?_, ?_, ?_⟩
                  · have hsplit : (xPoly i) ^ (m + 1) - (MvPolynomial.X i) ^ (m + 1) =
                        (xPoly i - MvPolynomial.X i) * (xPoly i) ^ m +
                        MvPolynomial.X i * ((xPoly i) ^ m - (MvPolynomial.X i) ^ m) := by ring
                    rw [hsplit]
                    refine (degIdeal κ t (m + 2)).add_mem ?_ ?_
                    · simpa [add_comm, add_left_comm, add_assoc] using
                        degIdeal_mul_mem (hxDeg2 i) ihm.2.1
                    · simpa [add_comm, add_left_comm, add_assoc] using
                        degIdeal_mul_mem hX1 ihm.1
                  · rw [pow_succ']
                    simpa [add_comm] using degIdeal_mul_mem (hxDeg1 i) ihm.2.1
                  · rw [pow_succ']
                    simpa [add_comm] using degIdeal_mul_mem hX1 ihm.2.2
              have hpi := hpow (u i)
              refine ⟨?_, ?_, ?_⟩
              · have hsplit : (xPoly i) ^ (u i) * ∏ j ∈ s, (xPoly j) ^ (u j) -
                    (MvPolynomial.X i) ^ (u i) * ∏ j ∈ s, (MvPolynomial.X j) ^ (u j) =
                    ((xPoly i) ^ (u i) - (MvPolynomial.X i) ^ (u i)) *
                      (∏ j ∈ s, (xPoly j) ^ (u j)) +
                    (MvPolynomial.X i) ^ (u i) *
                      ((∏ j ∈ s, (xPoly j) ^ (u j)) - ∏ j ∈ s, (MvPolynomial.X j) ^ (u j)) := by
                  ring
                rw [hsplit]
                refine (degIdeal κ t (u i + (∑ j ∈ s, u j) + 1)).add_mem ?_ ?_
                · simpa [add_assoc, add_comm, add_left_comm] using
                    degIdeal_mul_mem hpi.1 ihs.2.1
                · simpa [add_assoc, add_comm, add_left_comm] using
                    degIdeal_mul_mem hpi.2.2 ihs.1
              · exact degIdeal_mul_mem hpi.2.1 ihs.2.1
              · exact degIdeal_mul_mem hpi.2.2 ihs.2.2
          have hpd := hprod_diff Finset.univ
          rw [hud] at hpd
          have hmon : MvPolynomial.monomial u (g.coeff u) =
              MvPolynomial.C (g.coeff u) * ∏ i : Fin t, (MvPolynomial.X i) ^ (u i) := by
            rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype]
            intro i; simp
          have hsplit : term u - MvPolynomial.monomial u (g.coeff u) =
              (cPoly u - MvPolynomial.C (g.coeff u)) * (∏ i : Fin t, (xPoly i) ^ (u i)) +
              MvPolynomial.C (g.coeff u) *
                ((∏ i : Fin t, (xPoly i) ^ (u i)) - ∏ i : Fin t, (MvPolynomial.X i) ^ (u i)) := by
            simp only [term, hmon]; ring
          rw [hsplit]
          refine (degIdeal κ t (d + 1)).add_mem ?_ ?_
          · simpa [add_comm] using degIdeal_mul_mem (hcDeg u) hpd.2.1
          · exact (degIdeal κ t (d + 1)).mul_mem_left _ hpd.1
        have hrem : g - ∑ u ∈ Sd, term u ∈ degIdeal κ t (d + 1) := by
          have hsplit : g - ∑ u ∈ Sd, term u =
              (g - ∑ u ∈ Sd, MvPolynomial.monomial u (g.coeff u)) -
              ∑ u ∈ Sd, (term u - MvPolynomial.monomial u (g.coeff u)) := by
            rw [Finset.sum_sub_distrib]; ring
          rw [hsplit]
          refine (degIdeal κ t (d + 1)).sub_mem ?_ ((degIdeal κ t (d + 1)).sum_mem hterm_approx)
          intro v hv
          rw [mvCoeff_sub, MvPolynomial.coeff_sum]
          simp_rw [MvPolynomial.coeff_monomial]
          by_cases hvd : ∑ i, v i < d
          · rw [hg v hvd, zero_sub, neg_eq_zero]
            refine Finset.sum_eq_zero fun u hu ↦ ?_
            have hud : ∑ i, u i = d := (Finset.mem_filter.mp hu).2
            split_ifs with huv
            · subst huv; omega
            · rfl
          · have hveq : ∑ i, v i = d := by omega
            have hvSd : v ∈ Sd :=
              Finset.mem_filter.mpr ⟨mem_boundedExponents.mpr (by omega), hveq⟩
            rw [Finset.sum_ite_eq Sd v (fun u ↦ g.coeff u)]
            simp [hvSd]
        have hrem_S : mkA (g - ∑ u ∈ Sd, term u) ∈ S := ih (by omega) _ (hdk1.symm ▸ hrem)
        have hsum_S : mkA (∑ u ∈ Sd, term u) ∈ S := by
          rw [map_sum]; exact S.sum_mem fun u _ ↦ hterm_S u
        have hg_eq : mkA g = mkA (g - ∑ u ∈ Sd, term u) + mkA (∑ u ∈ Sd, term u) := by
          rw [← map_add, sub_add_cancel]
        rw [hg_eq]
        exact S.add_mem hrem_S hsum_S
    intro y
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact hind (T' + 1) (le_refl _) g (fun u hu ↦ by simp at hu)
  -- Surjectivity of `Φ` follows immediately from surjectivity of `Θ_loc`.
  have hΦ_surj : Function.Surjective Φ := by
    intro y
    obtain ⟨z, rfl⟩ := hΘ_loc_surj y
    obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl z
    refine ⟨LocalizedModule.mk (Ideal.Quotient.mk I r) s, ?_⟩
    change invUnit s * Θ r = Θ_loc (IsLocalization.mk' (Localization.AtPrime p) r s)
    have h1 : IsLocalization.mk' (Localization.AtPrime p) r s =
        IsLocalization.mk' (Localization.AtPrime p) 1 s *
          algebraMap R (Localization.AtPrime p) r := by
      rw [← IsLocalization.mk'_one (M := p.primeCompl) (Localization.AtPrime p) r,
        ← IsLocalization.mk'_mul, one_mul, mul_one]
    rw [h1, map_mul, hinvUnit_eq s, hΘ_loc_alg r]
  -- By `Module.length_le_of_surjective`, it suffices to lower-bound `Module.length R_p A`.
  refine le_trans ?_ (Module.length_le_of_surjective Φ hΦ_surj)
  -- Order `boundedExponents t T'` into a `Nodup` list `L` in decreasing order of total degree.
  let layer : ℕ → Finset (Fin t →₀ ℕ) :=
    fun d ↦ (boundedExponents t T').filter fun u ↦ (∑ i, u i) = d
  let L : List (Fin t →₀ ℕ) :=
    ((List.range (T' + 1)).reverse.map fun d ↦ (layer d).toList).flatten
  have hL_mem : ∀ u : Fin t →₀ ℕ, u ∈ L ↔ u ∈ boundedExponents t T' := by
    intro u
    simp only [L, List.mem_flatten, List.mem_map, List.mem_reverse, List.mem_range]
    constructor
    · rintro ⟨_, ⟨d, _, rfl⟩, hu⟩
      exact (Finset.mem_filter.mp (Finset.mem_toList.mp hu)).1
    · intro hu
      have hdeg := mem_boundedExponents.mp hu
      refine ⟨(layer (∑ i, u i)).toList, ⟨∑ i, u i, by omega, rfl⟩, ?_⟩
      exact Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hu, rfl⟩)
  have hL_nodup : L.Nodup := by
    rw [List.nodup_flatten]
    refine ⟨fun l hl ↦ ?_, ?_⟩
    · rcases List.mem_map.mp hl with ⟨d, _, rfl⟩
      exact Finset.nodup_toList _
    · rw [List.pairwise_map]
      refine (List.nodup_range (n := T' + 1)).reverse.imp fun {d₁ d₂} hne ↦ ?_
      rw [List.disjoint_iff_ne]
      intro u hu₁ v hu₂ heq
      subst heq
      simp only [Finset.mem_toList, layer, Finset.mem_filter] at hu₁ hu₂
      exact hne (hu₂.2.symm.trans hu₁.2)
  have hL_len : L.length = (T' + t).choose t := by
    rw [← card_boundedExponents t T']
    have hto : L.toFinset = boundedExponents t T' := by
      ext u; simp [hL_mem]
    rw [← hto, List.toFinset_card_of_nodup hL_nodup]
  -- Decreasing total-degree property: if `u, w ∈ L` and `deg u > deg w`, then `u` precedes `w`
  -- in `L`, so `w ∈ L.take j → u ∈ L.take j`.
  have hL_deg_mono : ∀ (j : ℕ) (u w : Fin t →₀ ℕ),
      u ∈ boundedExponents t T' → w ∈ L.take j → (∑ i, w i) < (∑ i, u i) → u ∈ L.take j := by
    -- Show `L` is pairwise `(fun u w ↦ (∑ i, w i) ≤ (∑ i, u i))`.
    have hpair : L.Pairwise (fun u w ↦ (∑ i, w i) ≤ (∑ i, u i)) := by
      rw [List.pairwise_flatten]
      refine ⟨fun l hl ↦ ?_, ?_⟩
      · rcases List.mem_map.mp hl with ⟨d, _, rfl⟩
        refine List.pairwise_of_forall_mem_list fun u hu w hw ↦ ?_
        simp only [Finset.mem_toList, layer, Finset.mem_filter] at hu hw
        omega
      · rw [List.pairwise_map]
        have hrev_gt : (List.range (T' + 1)).reverse.Pairwise (· > ·) := by
          rw [List.pairwise_reverse]
          exact List.pairwise_lt_range
        refine hrev_gt.imp fun {d₁ d₂} hgt u hu w hw ↦ ?_
        simp only [Finset.mem_toList, layer, Finset.mem_filter] at hu hw
        omega
    intro j u w hu hw hlt
    rw [List.mem_take_iff_getElem] at hw ⊢
    rcases hw with ⟨idx_w, hidx_w, hw_eq⟩
    have hidx_w_lt : idx_w < j := lt_of_lt_of_le hidx_w (min_le_left _ _)
    have hidx_w_len : idx_w < L.length := lt_of_lt_of_le hidx_w (min_le_right _ _)
    obtain ⟨idx_u, hidx_u_len, hu_eq⟩ := List.getElem_of_mem ((hL_mem u).mpr hu)
    have hlt_idx : idx_u < idx_w := by
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · subst heq; rw [hu_eq] at hw_eq; subst hw_eq; omega
      · have hle := (List.pairwise_iff_getElem.mp hpair) idx_w idx_u hidx_w_len hidx_u_len hgt
        rw [hw_eq, hu_eq] at hle
        omega
    exact ⟨idx_u, lt_min (lt_trans hlt_idx hidx_w_lt) hidx_u_len, hu_eq⟩
  -- Build the strictly increasing chain `F : Fin (L.length + 1) → Submodule R_p A`.
  let F : Fin (L.length + 1) → Submodule (Localization.AtPrime p) A := fun j ↦
    { carrier := {x | ∃ f : MvPolynomial (Fin t) κ, mkA f = x ∧
        ∀ u ∈ boundedExponents t T', f.coeff u ≠ 0 → u ∈ L.take j.val}
      zero_mem' := ⟨0, map_zero mkA, fun _ _ h ↦ (h (by simp)).elim⟩
      add_mem' := by
        rintro x y ⟨f, rfl, hf⟩ ⟨g, rfl, hg⟩
        refine ⟨f + g, map_add mkA f g, fun u hu hne ↦ ?_⟩
        rw [mvCoeff_add] at hne
        by_cases h1 : f.coeff u = 0
        · apply hg u hu
          intro h2; exact hne (by simp [h1, h2])
        · exact hf u hu h1
      smul_mem' := by
        rintro z x ⟨f, rfl, hf⟩
        obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (Θ_loc z)
        refine ⟨g * f, ?_, fun u hu hne ↦ ?_⟩
        · change mkA (g * f) = Θ_loc z * mkA f
          rw [map_mul, hg]
        · rw [MvPolynomial.coeff_mul] at hne
          obtain ⟨vw, hvw, hvw_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
          rw [Finset.mem_antidiagonal] at hvw
          have hf_ne : f.coeff vw.2 ≠ 0 := right_ne_zero_of_mul hvw_ne
          have hw_deg : ∑ i, vw.2 i ≤ ∑ i, u i := by
            rw [← hvw]
            exact Finset.sum_le_sum fun i _ ↦ Nat.le_add_left _ _
          have hw_mem : vw.2 ∈ boundedExponents t T' :=
            mem_boundedExponents.mpr (hw_deg.trans (mem_boundedExponents.mp hu))
          have hw_take : vw.2 ∈ L.take j.val := hf vw.2 hw_mem hf_ne
          by_cases hv0 : vw.1 = 0
          · have : vw.2 = u := by simpa [hv0] using hvw
            rwa [← this]
          · have hv_pos : 0 < ∑ i, vw.1 i := by
              have ⟨i, hi⟩ : ∃ i, vw.1 i ≠ 0 := by
                by_contra h; push Not at h; exact hv0 (Finsupp.ext h)
              have hle : vw.1 i ≤ ∑ m, vw.1 m :=
                Finset.single_le_sum (f := fun m ↦ vw.1 m) (fun _ _ ↦ Nat.zero_le _)
                  (Finset.mem_univ i)
              omega
            have hsum_eq : (∑ i, vw.1 i) + (∑ i, vw.2 i) = ∑ i, u i := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have := congrArg (fun z : Fin t →₀ ℕ ↦ z i) hvw
              simpa [add_apply] using this
            exact hL_deg_mono j.val u vw.2 hu hw_take (by omega) }
  -- `F` is strictly monotone, hence yields an `Order.LTSeries` of length `L.length`.
  have hF_strict : StrictMono F := by
    refine Fin.strictMono_iff_lt_succ.mpr fun j ↦ ?_
    refine lt_of_le_of_ne ?_ ?_
    · rintro x ⟨f, rfl, hf⟩
      refine ⟨f, rfl, fun u hu hne ↦ ?_⟩
      exact List.take_subset_take_left L (Nat.le_succ j.val) (hf u hu hne)
    · intro hEq
      let u₀ : Fin t →₀ ℕ := L[j.val]'j.isLt
      have hu₀_mem : u₀ ∈ boundedExponents t T' :=
        (hL_mem u₀).mp (List.getElem_mem j.isLt)
      have hin : mkA (MvPolynomial.monomial u₀ 1) ∈ F j.succ := by
        refine ⟨MvPolynomial.monomial u₀ 1, rfl, fun u _ hne ↦ ?_⟩
        rw [MvPolynomial.coeff_monomial] at hne
        split_ifs at hne with h
        · subst h
          rw [List.mem_take_iff_getElem]
          exact ⟨j.val, lt_min (Nat.lt_succ_self _) j.isLt, rfl⟩
        · exact (hne rfl).elim
      rw [← hEq] at hin
      rcases hin with ⟨f, hf_eq, hf_supp⟩
      have hdiff : f - MvPolynomial.monomial u₀ 1 ∈ J := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hf_eq, sub_self]
      have hcoeff : f.coeff u₀ = 1 := by
        have h0 := hdiff u₀ (mem_boundedExponents.mp hu₀_mem)
        simp only [mvCoeff_sub, MvPolynomial.coeff_monomial, ↓reduceIte, sub_eq_zero] at h0
        exact h0
      have hu₀_take : u₀ ∈ L.take j.val := hf_supp u₀ hu₀_mem (by rw [hcoeff]; exact one_ne_zero)
      rw [List.mem_take_iff_getElem] at hu₀_take
      rcases hu₀_take with ⟨i, hi, hi_eq⟩
      have hi_lt : i < j.val := lt_of_lt_of_le hi (min_le_left _ _)
      have hfin : (⟨i, lt_of_lt_of_le hi (min_le_right _ _)⟩ : Fin L.length) = ⟨j.val, j.isLt⟩ :=
        List.nodup_iff_injective_getElem.mp hL_nodup hi_eq
      have hidx_eq : i = j.val := congrArg Fin.val hfin
      omega
  let s : LTSeries (Submodule (Localization.AtPrime p) A) :=
    { length := L.length
      toFun := F
      step := fun i ↦ hF_strict Fin.castSucc_lt_succ }
  have hle : (L.length : WithBot ℕ∞) ≤ Order.krullDim (Submodule (Localization.AtPrime p) A) :=
    Order.LTSeries.length_le_krullDim s
  rw [← Module.coe_length, hL_len] at hle
  exact_mod_cast hle

end TaylorLength

end NumberField.YuPadic
