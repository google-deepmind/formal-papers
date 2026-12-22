module

public import PaperLib.Algebra.DifferentialGraded.BVMasterEquation.LieActions

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Perm.Fin

/-!
# BV Actions and Classical Master Equation for $L_\infty$ Algebras

Constructs the BV master actions and characterizes the Classical Master Equation (`{S, S} = 0`)
for general $L_\infty$ algebras on `BVAlgebra R ν₀ ν₁`:

1. **Graded symmetric coordinate monomials and coefficient extraction**
   (`DifferentialGraded.bvCoordMonomial`, `DifferentialGraded.koszulPermSign`,
   `DifferentialGraded.IsGradedSymmCoeff`, `DifferentialGraded.bvDerivCoord_bvCoordMonomial`,
   `DifferentialGraded.extract_coeff_sum_bvCoordMonomial`).
2. **$L_\infty$ algebra BV action** (`DifferentialGraded.bvActionLInfinityWeighted`,
   `DifferentialGraded.bvActionLInfinity`,
   `DifferentialGraded.bvBracket_bvActionLInfinityWeighted`,
   `DifferentialGraded.isClassicalMasterEquation_bvActionLInfinity_iff`,
   `DifferentialGraded.isClassicalMasterEquation_bvActionLInfinity_two_iff`): characterizes
   `{S, S} = 0` via the Stasheff quadratic identities, including the explicit `N = 2` DG Lie
   specialization.

## Main declarations

- `DifferentialGraded.bvTupleParity`, `DifferentialGraded.bvCoordMonomial`,
  `DifferentialGraded.koszulPermSign`, `DifferentialGraded.IsGradedSymmCoeff`,
  `DifferentialGraded.IsLInfinityParity`.
- `DifferentialGraded.bvActionLInfinityWeighted`, `DifferentialGraded.bvActionLInfinity`,
  `DifferentialGraded.linfStasheffCoeff`,
  `DifferentialGraded.bvBracket_bvActionLInfinityWeighted`,
  `DifferentialGraded.isClassicalMasterEquation_bvActionLInfinity_iff`,
  `DifferentialGraded.isClassicalMasterEquation_bvActionLInfinity_two_iff`.

## References

* Andrey Losev, Dmitrii Sheptunov, Xin Geng, *On induced L-infinity action of diffeomorphisms on
  Cochains*, arXiv:2406.17922 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators

namespace DifferentialGraded

open TauCeti Superalgebra

/-! ### 1. Coordinate monomials, Koszul permutation signs, and coefficient extraction -/

section LInfinityCoords

variable {R ν₀ ν₁ : Type*} [CommRing R]

/-- Total `ZMod 2`-parity of an `n`-tuple of coordinates in `ν₀ ⊕ ν₁`. -/
def bvTupleParity {n : ℕ} (x : Fin n → ν₀ ⊕ ν₁) : ZMod 2 :=
  ∑ k : Fin n, bvCoordParity (x k)

theorem bvTupleParity_def {n : ℕ} (x : Fin n → ν₀ ⊕ ν₁) :
    bvTupleParity x = ∑ k : Fin n, bvCoordParity (x k) := rfl

@[simp, grind =]
theorem bvTupleParity_zero (x : Fin 0 → ν₀ ⊕ ν₁) : bvTupleParity x = 0 := rfl

@[simp, grind =]
theorem bvTupleParity_succ {n : ℕ} (x : Fin (n + 1) → ν₀ ⊕ ν₁) :
    bvTupleParity x = bvCoordParity (x 0) + bvTupleParity (Fin.tail x) :=
  Fin.sum_univ_succ _

/-- Ordered product `ξ^{x_0} ⋯ ξ^{x_{n-1}}` in `BVAlgebra R ν₀ ν₁`. -/
noncomputable def bvCoordMonomial {n : ℕ} (x : Fin n → ν₀ ⊕ ν₁) : BVAlgebra R ν₀ ν₁ :=
  (List.ofFn fun k ↦ bvCoord (x k)).prod

theorem bvCoordMonomial_def {n : ℕ} (x : Fin n → ν₀ ⊕ ν₁) :
    bvCoordMonomial (R := R) x = (List.ofFn fun k ↦ bvCoord (x k)).prod := rfl

@[simp, grind =]
theorem bvCoordMonomial_zero (x : Fin 0 → ν₀ ⊕ ν₁) :
    bvCoordMonomial (R := R) x = 1 := by
  simp [bvCoordMonomial_def]

@[simp, grind =]
theorem bvCoordMonomial_succ {n : ℕ} (x : Fin (n + 1) → ν₀ ⊕ ν₁) :
    bvCoordMonomial (R := R) x = bvCoord (x 0) * bvCoordMonomial (Fin.tail x) := by
  rw [bvCoordMonomial_def, List.ofFn_succ, List.prod_cons, bvCoordMonomial_def]; rfl

theorem bvCoordMonomial_mem : ∀ {n : ℕ} (x : Fin n → ν₀ ⊕ ν₁),
    bvCoordMonomial (R := R) x ∈ bvGrading R ν₀ ν₁ (bvTupleParity x)
  | 0, _ => by simpa using SetLike.one_mem_graded (bvGrading R ν₀ ν₁)
  | _ + 1, x => by
    rw [bvCoordMonomial_succ, bvTupleParity_succ]
    exact SetLike.mul_mem_graded (bvCoord_mem (x 0)) (bvCoordMonomial_mem (Fin.tail x))

private lemma bvCoordMonomial_cast {n m : ℕ} (h : n = m)
    (x : Fin n → ν₀ ⊕ ν₁) (y : Fin m → ν₀ ⊕ ν₁)
    (hxy : ∀ k : Fin n, x k = y ⟨k.val, h ▸ k.isLt⟩) :
    bvCoordMonomial (R := R) x = bvCoordMonomial y := by
  subst h
  congr 1
  ext k
  exact hxy k

theorem bvCoordMonomial_append : ∀ {r q : ℕ} (z : Fin r → ν₀ ⊕ ν₁) (y : Fin q → ν₀ ⊕ ν₁),
    bvCoordMonomial (R := R) (Fin.append z y) = bvCoordMonomial z * bvCoordMonomial y
  | 0, q, z, y => by
    rw [bvCoordMonomial_zero, one_mul]
    exact bvCoordMonomial_cast (Nat.zero_add q) (Fin.append z y) y fun k ↦ by
      have hk : k = Fin.natAdd 0 ⟨k.val, by omega⟩ := Fin.ext (by simp)
      conv_lhs => rw [hk, Fin.append_right]
  | r + 1, q, z, y => by
    let w : Fin (r + q + 1) → ν₀ ⊕ ν₁ := fun k ↦ Fin.append z y ⟨k.val, by omega⟩
    have hw : bvCoordMonomial (R := R) (Fin.append z y) = bvCoordMonomial w :=
      bvCoordMonomial_cast (by omega) (Fin.append z y) w fun _ ↦ rfl
    have hw0 : w 0 = z 0 := by simp [w, Fin.append, Fin.addCases]
    have hwtl : Fin.tail w = Fin.append (Fin.tail z) y := by
      ext k
      by_cases hk : k.val < r
      · have hk1 : k.val + 1 < r + 1 := by omega
        have hl : (⟨k.succ.val, by omega⟩ : Fin (r + 1 + q)) =
            Fin.castAdd q ⟨k.val + 1, hk1⟩ := rfl
        have hr' : k = Fin.castAdd q ⟨k.val, hk⟩ := rfl
        change Fin.append z y ⟨k.succ.val, by omega⟩ = Fin.append (Fin.tail z) y k
        rw [hl, Fin.append_left]
        conv_rhs => rw [hr', Fin.append_left]
        rfl
      · have hk1 : ¬ (k.val + 1 < r + 1) := by omega
        have hl : (⟨k.succ.val, by omega⟩ : Fin (r + 1 + q)) =
            Fin.natAdd (r + 1) ⟨k.val - r, by omega⟩ := Fin.ext (by simp; omega)
        have hr' : k = Fin.natAdd r ⟨k.val - r, by omega⟩ := Fin.ext (by simp; omega)
        change Fin.append z y ⟨k.succ.val, by omega⟩ = Fin.append (Fin.tail z) y k
        rw [hl, Fin.append_right]
        conv_rhs => rw [hr', Fin.append_right]
    rw [hw, bvCoordMonomial_succ w, hw0, hwtl, bvCoordMonomial_append (Fin.tail z) y,
      bvCoordMonomial_succ z, mul_assoc]

@[simp, grind =]
theorem semiFreeEval_zero_bvCoord (u : ν₀ ⊕ ν₁) :
    semiFreeEval (R := R) (ι₀ := ν₀ ⊕ ν₁) (ι₁ := ν₁ ⊕ ν₀) 0 (bvCoord u) = 0 := by
  cases u with
  | inl i => simp [bvEvenField_def]
  | inr a => simp [bvOddField_def]

@[simp, grind =]
theorem semiFreeEval_zero_bvAnti (u : ν₀ ⊕ ν₁) :
    semiFreeEval (R := R) (ι₀ := ν₀ ⊕ ν₁) (ι₁ := ν₁ ⊕ ν₀) 0 (bvAnti u) = 0 := by
  cases u with
  | inl i => simp [bvEvenAntifield_def]
  | inr a => simp [bvOddAntifield_def]

theorem semiFreeEval_zero_bvCoordMonomial {n : ℕ} (hn : 0 < n) (x : Fin n → ν₀ ⊕ ν₁) :
    semiFreeEval (R := R) (ι₀ := ν₀ ⊕ ν₁) (ι₁ := ν₁ ⊕ ν₀) 0 (bvCoordMonomial x) = 0 := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ _ => rw [bvCoordMonomial_succ, map_mul, semiFreeEval_zero_bvCoord, zero_mul]

@[simp, grind =]
theorem bvDerivAnti_bvCoordMonomial (u : ν₀ ⊕ ν₁) :
    ∀ {n : ℕ} (x : Fin n → ν₀ ⊕ ν₁), bvDerivAnti (R := R) u (bvCoordMonomial x) = 0
  | 0, _ => by
    rw [bvCoordMonomial_zero]
    exact (isSuperderivation_bvDerivAnti u).map_one
  | _ + 1, x => by
    rw [bvCoordMonomial_succ,
      (isSuperderivation_bvDerivAnti u).leibniz (bvCoord_mem (R := R) (x 0)),
      bvDerivAnti_bvCoord, zero_mul, zero_add, bvDerivAnti_bvCoordMonomial u (Fin.tail x),
      mul_zero, smul_zero]

/-- Graded Leibniz expansion of `bvDerivCoord u` on a non-empty coordinate monomial
`bvCoordMonomial x`. -/
theorem bvDerivCoord_bvCoordMonomial (u : ν₀ ⊕ ν₁) :
    ∀ {n : ℕ} (x : Fin (n + 1) → ν₀ ⊕ ν₁),
      bvDerivCoord (R := R) u (bvCoordMonomial x) =
        ∑ k : Fin (n + 1),
          (koszulSign (bvCoordParity u)
            (∑ j : Fin k.val, bvCoordParity (x ⟨j.val, by omega⟩)) : ℤ) •
            (bvDerivCoord u (bvCoord (x k)) * bvCoordMonomial (k.removeNth x))
  | 0, x => by
    have hrem : (0 : Fin 1).removeNth x = Fin.elim0 := funext fun j ↦ Fin.elim0 j
    rw [bvCoordMonomial_succ, show bvCoordMonomial (R := R) (Fin.tail x) = 1 from by simp,
      mul_one, Fin.sum_univ_one, hrem, bvCoordMonomial_zero, mul_one]
    simp
  | n + 1, x => by
    classical
    rw [bvCoordMonomial_succ,
      (isSuperderivation_bvDerivCoord u).leibniz (bvCoord_mem (R := R) (x 0)),
      bvDerivCoord_bvCoordMonomial u (Fin.tail x)]
    conv_rhs => rw [Fin.sum_univ_succ]
    congr 1
    · have hrem : (0 : Fin (n + 2)).removeNth x = Fin.tail x := by ext i; rfl
      have hz : (∑ j : Fin (0 : Fin (n + 2)).val,
          bvCoordParity (x ⟨j.val, by omega⟩)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ Fin.elim0 j
      rw [hrem, hz, koszulSign_zero_right, Units.val_one, one_zsmul]
    · rw [Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hrem : i.succ.removeNth x = Fin.cons (x 0) (i.removeNth (Fin.tail x)) := by
        ext k
        cases k using Fin.cases with
        | zero => rfl
        | succ j =>
          simp only [Fin.removeNth, Fin.cons_succ, Fin.tail, Fin.succAbove]
          by_cases hj : j.castSucc < i
          · have hjs : j.succ.castSucc < i.succ := Fin.succ_lt_succ_iff.mpr hj
            simp only [hjs, hj, ↓reduceIte]; rfl
          · have hjs : ¬ (j.succ.castSucc < i.succ) := fun h ↦ hj (Fin.succ_lt_succ_iff.mp h)
            simp only [hjs, hj, ↓reduceIte]
      rw [hrem, show bvCoordMonomial (R := R) (Fin.cons (x 0) (i.removeNth (Fin.tail x))) =
          bvCoord (x 0) * bvCoordMonomial (i.removeNth (Fin.tail x)) from by
            rw [bvCoordMonomial_succ]; rfl]
      have hsum : (∑ j : Fin i.succ.val, bvCoordParity (x ⟨j.val, by omega⟩)) =
          bvCoordParity (x 0) +
            ∑ j : Fin i.val, bvCoordParity ((Fin.tail x) ⟨j.val, by omega⟩) := by
        exact Fin.sum_univ_succ (fun j : Fin (i.val + 1) ↦ bvCoordParity (x ⟨j.val, by omega⟩))
      have hcomm : bvCoord (R := R) (x 0) * bvDerivCoord u (bvCoord (x i.succ)) =
          bvDerivCoord u (bvCoord (x i.succ)) * bvCoord (x 0) := by
        rcases eq_or_ne (x i.succ) u with h | h <;> simp [h]
      have htail : Fin.tail x i = x i.succ := rfl
      rw [hsum, koszulSign_add_right]
      rcases Int.units_eq_one_or
          (koszulSign (bvCoordParity u) (bvCoordParity (x 0))) with h1 | h1 <;>
        rcases Int.units_eq_one_or (koszulSign (bvCoordParity u)
          (∑ j : Fin i.val, bvCoordParity (Fin.tail x ⟨j.val, by omega⟩))) with h2 | h2
      · simp only [h1, h2, mul_one, Units.val_one, one_smul, htail]
        rw [← mul_assoc, hcomm, mul_assoc]
      · simp only [h1, h2, one_mul, Units.val_neg, Units.val_one, one_smul, neg_zsmul,
          mul_neg, htail]
        rw [← mul_assoc, hcomm, mul_assoc]
      · simp only [h1, h2, mul_one, Units.val_neg, Units.val_one, Units.neg_smul, one_smul,
          neg_zsmul, htail]
        rw [← mul_assoc, hcomm, mul_assoc]
      · simp only [h1, h2, mul_one, Units.val_neg, Units.val_one, Units.neg_smul, one_smul,
          neg_zsmul, mul_neg, neg_neg, htail]
        rw [← mul_assoc, hcomm, mul_assoc]

/-- Koszul sign `∏_{i < j, σ j < σ i} (-1)^{p(σ j) p(σ i)}` of a permutation `σ` acting on
a `ZMod 2`-parity vector `p`. -/
def koszulPermSign {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin n → ZMod 2) : ℤˣ :=
  ∏ i : Fin n, ∏ j : Fin n,
    if i < j ∧ σ j < σ i then koszulSign (p (σ j)) (p (σ i)) else 1

theorem koszulPermSign_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin n → ZMod 2) :
    koszulPermSign σ p = ∏ i : Fin n, ∏ j : Fin n,
      if i < j ∧ σ j < σ i then koszulSign (p (σ j)) (p (σ i)) else 1 := rfl

@[simp, grind =]
theorem koszulPermSign_refl {n : ℕ} (p : Fin n → ZMod 2) :
    koszulPermSign (Equiv.refl (Fin n)) p = 1 := by
  refine Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j _ ↦ ?_
  simp only [Equiv.refl_apply]
  exact ite_eq_right fun h ↦ lt_asymm h.1 h.2

private lemma double_prod_pair_split {n : ℕ} (h : Fin n → Fin n → ℤˣ)
    (hdiag : ∀ i, h i i = 1) :
    (∏ i : Fin n, ∏ j : Fin n, h i j) =
      ∏ i : Fin n, ∏ j : Fin n, if i < j then h i j * h j i else 1 := by
  have hsplit : ∀ i j : Fin n,
      h i j = (if i < j then h i j else 1) * (if j < i then h i j else 1) := fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [hij, hij.not_gt]
    · simp [hdiag i]
    · simp [hij, hij.not_gt]
  have h1 : (∏ i : Fin n, ∏ j : Fin n, h i j) =
      (∏ i : Fin n, ∏ j : Fin n, if i < j then h i j else 1) *
        (∏ i : Fin n, ∏ j : Fin n, if j < i then h i j else 1) := by
    calc
      (∏ i : Fin n, ∏ j : Fin n, h i j) =
          ∏ i : Fin n, ∏ j : Fin n,
            (if i < j then h i j else 1) * (if j < i then h i j else 1) :=
        Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ hsplit i j
      _ = _ := by simp_rw [Finset.prod_mul_distrib]
  rw [h1]
  conv_lhs => rhs; rw [Finset.prod_comm]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hij : i < j <;> simp [hij]

/-- Cocycle multiplication identity `koszulPermSign (σ * τ) p = koszulPermSign σ p *
koszulPermSign τ (p ∘ σ)`. -/
theorem koszulPermSign_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (p : Fin n → ZMod 2) :
    koszulPermSign (σ * τ) p = koszulPermSign σ p * koszulPermSign τ (p ∘ σ) := by
  let f (π : Equiv.Perm (Fin n)) (q : Fin n → ZMod 2) (i j : Fin n) : ℤˣ :=
    if i < j ∧ π j < π i then koszulSign (q (π j)) (q (π i)) else 1
  have hfσ : koszulPermSign σ p = ∏ i : Fin n, ∏ j : Fin n, f σ p (τ i) (τ j) := by
    rw [koszulPermSign_def]
    refine (Fintype.prod_equiv τ (fun i ↦ ∏ j : Fin n, f σ p (τ i) (τ j))
      (fun u ↦ ∏ v : Fin n, f σ p u v) fun i ↦ ?_).symm
    exact Fintype.prod_equiv τ (fun j ↦ f σ p (τ i) (τ j)) (fun v ↦ f σ p (τ i) v) fun _ ↦ rfl
  rw [hfσ, double_prod_pair_split (fun i j ↦ f σ p (τ i) (τ j)) (fun _ ↦ by simp [f]),
    koszulPermSign_def, koszulPermSign_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hij : i < j
  · dsimp only [f]
    rcases lt_trichotomy (τ i) (τ j) with ht | ht | ht
    · rcases lt_trichotomy (σ (τ i)) (σ (τ j)) with hs | hs | hs
      · simp [hij, ht, hs, ht.not_gt, hs.not_gt]
      · exact absurd (σ.injective hs) (ne_of_lt ht)
      · simp [hij, ht, hs, ht.not_gt, hs.not_gt]
    · exact absurd (τ.injective ht) (ne_of_lt hij)
    · rcases lt_trichotomy (σ (τ i)) (σ (τ j)) with hs | hs | hs
      · simp [hij, ht, hs, ht.not_gt, hs.not_gt, koszulSign_comm]
      · exact absurd (σ.injective hs) (ne_of_gt ht)
      · simp [hij, ht, hs, ht.not_gt, hs.not_gt]
  · simp [hij]

theorem koszulPermSign_adjSwap {n : ℕ} (p : Fin n → ZMod 2) (k : ℕ) (hk : k + 1 < n) :
    koszulPermSign (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩) p =
      koszulSign (p ⟨k, by omega⟩) (p ⟨k + 1, hk⟩) := by
  let a : Fin n := ⟨k, by omega⟩
  let b : Fin n := ⟨k + 1, hk⟩
  let s := Equiv.swap a b
  have hav : a.val = k := rfl
  have hbv : b.val = k + 1 := rfl
  have hsingle : ∀ i j : Fin n,
      (if i < j ∧ s j < s i then koszulSign (p (s j)) (p (s i)) else 1) =
        if i = a ∧ j = b then koszulSign (p a) (p b) else 1 := fun i j ↦ by
    by_cases h : i = a ∧ j = b
    · rcases h with ⟨rfl, rfl⟩
      have hab : a < b := by simp [Fin.lt_def, a, b]
      have hsba : s b < s a := by simp [s, Fin.lt_def, a, b]
      simp [hab, s, koszulSign_comm]
    · suffices hnot : ¬ (i < j ∧ s j < s i) by simp [h, hnot]
      rintro ⟨hij, hsji⟩
      apply h
      have hijv : i.val < j.val := Fin.lt_def.mp hij
      have hsjiv : (s j).val < (s i).val := Fin.lt_def.mp hsji
      by_cases hi : i = a <;> by_cases hj : j = b
      · exact ⟨hi, hj⟩
      · have hsj : s j = j := Equiv.swap_apply_of_ne_of_ne
          (by intro hja; rw [hi, hja] at hijv; omega) hj
        rw [hi, show s a = b from Equiv.swap_apply_left a b, hsj] at hsjiv
        rw [hbv] at hsjiv; rw [hi, hav] at hijv
        omega
      · have hsi : s i = i := Equiv.swap_apply_of_ne_of_ne hi
          (by intro hib; rw [hib, hj] at hijv; omega)
        rw [hj, show s b = a from Equiv.swap_apply_right a b, hsi] at hsjiv
        rw [hav] at hsjiv; rw [hj, hbv] at hijv
        omega
      · by_cases hib : i = b
        · have hsj : s j = j := Equiv.swap_apply_of_ne_of_ne
            (by intro hja; rw [hib, hja, hbv, hav] at hijv; omega) hj
          rw [hib, show s b = a from Equiv.swap_apply_right a b, hsj] at hsjiv
          rw [hav] at hsjiv; rw [hib, hbv] at hijv
          omega
        · by_cases hja : j = a
          · have hsi : s i = i := Equiv.swap_apply_of_ne_of_ne hi hib
            rw [hja, show s a = b from Equiv.swap_apply_left a b, hsi] at hsjiv
            rw [hbv] at hsjiv; rw [hja, hav] at hijv
            omega
          · rw [show s i = i from Equiv.swap_apply_of_ne_of_ne hi hib,
              show s j = j from Equiv.swap_apply_of_ne_of_ne hja hj] at hsji
            exact (lt_asymm hij hsji).elim
  rw [koszulPermSign_def]
  refine (Finset.prod_eq_single a (fun i _ hia ↦ Finset.prod_eq_one fun j _ ↦ ?_)
    (fun ha ↦ absurd (Finset.mem_univ a) ha)).trans ?_
  · rw [hsingle i j]; simp [hia]
  · refine (Finset.prod_eq_single b (fun j _ hjb ↦ ?_)
      (fun hb ↦ absurd (Finset.mem_univ b) hb)).trans ?_
    · rw [hsingle a j]; simp [hjb]
    · rw [hsingle a b]; simp [a, b]

private lemma perm_induction_adjSwap {n : ℕ} (P : Equiv.Perm (Fin n) → Prop)
    (hone : P 1) (hmul : ∀ σ τ, P σ → P τ → P (σ * τ))
    (hadj : ∀ (k : ℕ) (hk : k + 1 < n), P (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩)) :
    ∀ σ : Equiv.Perm (Fin n), P σ := by
  have hswapLt : ∀ d (a b : Fin n), a < b → b.val - a.val = d → P (Equiv.swap a b) := by
    intro d
    induction d with
    | zero =>
      intro a b hab hd
      have hlt : a.val < b.val := Fin.lt_def.mp hab
      omega
    | succ d ih =>
      intro a b hab hd
      have hlt : a.val < b.val := Fin.lt_def.mp hab
      by_cases hd0 : d = 0
      · subst hd0
        have hsw : Equiv.swap a b = Equiv.swap ⟨a.val, by omega⟩ ⟨a.val + 1, by omega⟩ := by
          congr 1; exact Fin.ext (by dsimp; omega)
        rw [hsw]; exact hadj a.val (by omega)
      · let m : Fin n := ⟨a.val + d, by omega⟩
        have hmv : m.val = a.val + d := rfl
        have hbm : b = ⟨m.val + 1, by omega⟩ := Fin.ext (by dsimp [m]; omega)
        have ham : a ≠ m := by intro h; have := congrArg Fin.val h; omega
        have hab' : a ≠ b := ne_of_lt hab
        have hmb : m ≠ b := by intro h; have := congrArg Fin.val h; omega
        have heq : Equiv.swap a b = Equiv.swap m b * Equiv.swap a m * Equiv.swap m b := by
          ext i
          dsimp only [Equiv.Perm.mul_apply]
          by_cases hia : i = a
          · rw [hia, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ham hab',
              Equiv.swap_apply_left, Equiv.swap_apply_left]
          · by_cases hib : i = b
            · rw [hib, Equiv.swap_apply_right, Equiv.swap_apply_right,
                Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne ham hab']
            · by_cases him : i = m
              · rw [him, Equiv.swap_apply_of_ne_of_ne ham.symm hmb,
                  Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hab'.symm hmb.symm,
                  Equiv.swap_apply_right]
              · rw [Equiv.swap_apply_of_ne_of_ne hia hib,
                  Equiv.swap_apply_of_ne_of_ne him hib,
                  Equiv.swap_apply_of_ne_of_ne hia him,
                  Equiv.swap_apply_of_ne_of_ne him hib]
        rw [heq]
        have had : P (Equiv.swap m b) := by
          have hsw : Equiv.swap m b = Equiv.swap ⟨m.val, by omega⟩ ⟨m.val + 1, by omega⟩ := by
            congr 1
          rw [hsw]; exact hadj m.val (by omega)
        have hrec : P (Equiv.swap a m) :=
          ih a m (Fin.lt_def.mpr (by omega)) (by omega)
        exact hmul _ _ (hmul _ _ had hrec) had
  intro σ
  refine Equiv.Perm.swap_induction_on σ hone fun {π} a b hab hπ ↦ hmul _ _ ?_ hπ
  rcases lt_trichotomy a b with h | rfl | h
  · exact hswapLt (b.val - a.val) a b h rfl
  · exact absurd rfl hab
  · rw [Equiv.swap_comm]; exact hswapLt (a.val - b.val) b a h rfl

private lemma bvCoordMonomial_adjSwap :
    ∀ {n : ℕ} (x : Fin n → ν₀ ⊕ ν₁) (k : ℕ) (hk : k + 1 < n),
      bvCoordMonomial (R := R) (x ∘ Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩) =
        koszulSign (bvCoordParity (x ⟨k, by omega⟩)) (bvCoordParity (x ⟨k + 1, hk⟩)) •
          bvCoordMonomial x
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | 1, _, _, hk => absurd hk (by omega)
  | n + 2, x, 0, hk => by
    conv_lhs => rw [bvCoordMonomial_succ, bvCoordMonomial_succ]
    conv_rhs => rw [bvCoordMonomial_succ, bvCoordMonomial_succ (Fin.tail x)]
    have h0 : (x ∘ Equiv.swap ⟨0, by omega⟩ ⟨1, hk⟩) 0 = x 1 := by simp
    have h1 : Fin.tail (x ∘ Equiv.swap ⟨0, by omega⟩ ⟨1, hk⟩) 0 = x 0 := by simp [Fin.tail]
    have htl : Fin.tail (Fin.tail (x ∘ Equiv.swap ⟨0, by omega⟩ ⟨1, hk⟩)) =
        Fin.tail (Fin.tail x) := by
      ext i
      simp only [Function.comp_apply, Fin.tail]
      rw [Equiv.swap_apply_of_ne_of_ne] <;> simp [Fin.ext_iff]
    rw [h0, h1, htl, ← mul_assoc, ← mul_assoc,
      IsSuperCommutative.mul_comm_koszul (bvCoord_mem (R := R) (x 1))
        (bvCoord_mem (R := R) (x 0)),
      koszulSign_comm, Units.smul_def, smul_mul_assoc, ← Units.smul_def]; rfl
  | n + 2, x, k + 1, hk => by
    have ih := bvCoordMonomial_adjSwap (Fin.tail x) k (by omega)
    have h0 : (x ∘ Equiv.swap ⟨k + 1, by omega⟩ ⟨k + 2, hk⟩) 0 = x 0 := by
      simp [Equiv.swap_apply_of_ne_of_ne]
    have htl : Fin.tail (x ∘ Equiv.swap ⟨k + 1, by omega⟩ ⟨k + 2, hk⟩) =
        Fin.tail x ∘ Equiv.swap ⟨k, by omega⟩ ⟨k + 1, by omega⟩ := by
      ext i
      simp only [Function.comp_apply, Fin.tail]
      by_cases hi1 : i = ⟨k, by omega⟩
      · subst hi1
        have a1 : (⟨k, by omega⟩ : Fin (n + 1)).succ = ⟨k + 1, by omega⟩ := rfl
        rw [a1, Equiv.swap_apply_left, Equiv.swap_apply_left]; rfl
      · by_cases hi2 : i = ⟨k + 1, by omega⟩
        · subst hi2
          have a1 : (⟨k + 1, by omega⟩ : Fin (n + 1)).succ = ⟨k + 2, hk⟩ := rfl
          rw [a1, Equiv.swap_apply_right, Equiv.swap_apply_right]; rfl
        · have hs1 : i.succ ≠ ⟨k + 1, by omega⟩ := fun h ↦ hi1 (Fin.ext (by
            have := congrArg Fin.val h; simpa using this))
          have hs2 : i.succ ≠ ⟨k + 2, hk⟩ := fun h ↦ hi2 (Fin.ext (by
            have := congrArg Fin.val h; simpa using this))
          rw [Equiv.swap_apply_of_ne_of_ne hs1 hs2, Equiv.swap_apply_of_ne_of_ne hi1 hi2]
    rw [bvCoordMonomial_succ, bvCoordMonomial_succ x, h0, htl, ih, mul_smul_comm]; rfl

/-- Permuting a coordinate monomial by `σ : Equiv.Perm (Fin n)` scales it by
`koszulPermSign σ (bvCoordParity ∘ x)`. -/
theorem bvCoordMonomial_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ν₀ ⊕ ν₁) :
    bvCoordMonomial (R := R) (x ∘ σ) =
      koszulPermSign σ (bvCoordParity ∘ x) • bvCoordMonomial x := by
  refine perm_induction_adjSwap (fun π ↦ ∀ y : Fin n → ν₀ ⊕ ν₁,
      bvCoordMonomial (R := R) (y ∘ π) = koszulPermSign π (bvCoordParity ∘ y) • bvCoordMonomial y)
    (fun _ ↦ by rw [show (1 : Equiv.Perm (Fin n)) = Equiv.refl _ from rfl,
      koszulPermSign_refl, one_smul]; rfl)
    (fun π₁ π₂ h₁ h₂ y ↦ by
      rw [show y ∘ (π₁ * π₂) = (y ∘ π₁) ∘ π₂ from rfl, h₂ (y ∘ π₁), h₁ y, smul_smul,
        koszulPermSign_mul, mul_comm]; rfl)
    (fun k hk y ↦ by
      rw [bvCoordMonomial_adjSwap y k hk, koszulPermSign_adjSwap]; rfl) σ x

/-- Graded symmetry predicate on `n`-ary coefficients `C : (Fin n → ν₀ ⊕ ν₁) → R` with respect to
the `ZMod 2`-parity `bvCoordParity` on `ν₀ ⊕ ν₁`. -/
def IsGradedSymmCoeff {n : ℕ} (C : (Fin n → ν₀ ⊕ ν₁) → R) : Prop :=
  ∀ (x : Fin n → ν₀ ⊕ ν₁) (k : ℕ) (hk : k + 1 < n),
    C (x ∘ Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩) =
      koszulSign (bvCoordParity (x ⟨k, by omega⟩)) (bvCoordParity (x ⟨k + 1, hk⟩)) • C x

theorem isGradedSymmCoeff_def {n : ℕ} (C : (Fin n → ν₀ ⊕ ν₁) → R) :
    IsGradedSymmCoeff C = ∀ (x : Fin n → ν₀ ⊕ ν₁) (k : ℕ) (hk : k + 1 < n),
      C (x ∘ Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩) =
        koszulSign (bvCoordParity (x ⟨k, by omega⟩)) (bvCoordParity (x ⟨k + 1, hk⟩)) • C x := rfl

theorem IsGradedSymmCoeff.comp_perm {n : ℕ} {C : (Fin n → ν₀ ⊕ ν₁) → R}
    (hC : IsGradedSymmCoeff C) (σ : Equiv.Perm (Fin n)) (x : Fin n → ν₀ ⊕ ν₁) :
    C (x ∘ σ) = koszulPermSign σ (bvCoordParity ∘ x) • C x := by
  refine perm_induction_adjSwap (fun π ↦ ∀ y : Fin n → ν₀ ⊕ ν₁,
      C (y ∘ π) = koszulPermSign π (bvCoordParity ∘ y) • C y)
    (fun _ ↦ by rw [show (1 : Equiv.Perm (Fin n)) = Equiv.refl _ from rfl,
      koszulPermSign_refl, one_smul]; rfl)
    (fun π₁ π₂ h₁ h₂ y ↦ by
      rw [show y ∘ (π₁ * π₂) = (y ∘ π₁) ∘ π₂ from rfl, h₂ (y ∘ π₁), h₁ y, smul_smul,
        koszulPermSign_mul, mul_comm]; rfl)
    (fun k hk y ↦ by rw [hC y k hk, koszulPermSign_adjSwap]; rfl) σ x

private lemma IsGradedSymmCoeff.cons {n : ℕ} {C : (Fin (n + 1) → ν₀ ⊕ ν₁) → R}
    (hC : IsGradedSymmCoeff C) (u : ν₀ ⊕ ν₁) :
    IsGradedSymmCoeff (fun x : Fin n → ν₀ ⊕ ν₁ ↦ C (Fin.cons u x)) := by
  intro x k hk
  have hsw : Fin.cons u (x ∘ Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩) =
      Fin.cons u x ∘ Equiv.swap ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩ := by
    ext i
    cases i using Fin.cases with
    | zero => simp [Equiv.swap_apply_of_ne_of_ne]
    | succ j =>
      simp only [Function.comp_apply, Fin.cons_succ]
      by_cases hj1 : j = ⟨k, by omega⟩
      · subst hj1
        have a2 : (⟨k, by omega⟩ : Fin n).succ = ⟨k + 1, by omega⟩ := rfl
        rw [a2, Equiv.swap_apply_left, Equiv.swap_apply_left]; rfl
      · by_cases hj2 : j = ⟨k + 1, hk⟩
        · subst hj2
          have a2 : (⟨k + 1, hk⟩ : Fin n).succ = ⟨k + 2, by omega⟩ := rfl
          rw [a2, Equiv.swap_apply_right, Equiv.swap_apply_right]; rfl
        · have hs1 : j.succ ≠ ⟨k + 1, by omega⟩ := fun h ↦ hj1 (Fin.ext (by
            have := congrArg Fin.val h; simpa using this))
          have hs2 : j.succ ≠ ⟨k + 2, by omega⟩ := fun h ↦ hj2 (Fin.ext (by
            have := congrArg Fin.val h; simpa using this))
          rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2, Equiv.swap_apply_of_ne_of_ne hs1 hs2,
            Fin.cons_succ]
  dsimp only
  rw [hsw]
  exact hC (Fin.cons u x) (k + 1) (by omega)

private lemma insertNth_apply_lt {α : Type*} {n : ℕ} {i j : Fin (n + 1)} (h : j < i)
    (u : α) (x : Fin n → α) :
    (i.insertNth u x : Fin (n + 1) → α) j =
      x ⟨j.val, Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ i.isLt)⟩ := by
  have hlt : (⟨j.val, Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ i.isLt)⟩ : Fin n).castSucc < i :=
    h
  have hj : j = i.succAbove ⟨j.val, Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ i.isLt)⟩ := by
    rw [Fin.succAbove_of_castSucc_lt i _ hlt]; rfl
  conv_lhs => rw [hj]
  exact Fin.insertNth_apply_succAbove (α := fun _ ↦ α) i u x _

private lemma insertNth_apply_gt {α : Type*} {n : ℕ} {i j : Fin (n + 1)} (h : i < j)
    (u : α) (x : Fin n → α) :
    (i.insertNth u x : Fin (n + 1) → α) j = x ⟨j.val - 1, by omega⟩ := by
  have hj : j = i.succAbove ⟨j.val - 1, by omega⟩ := by
    have hle : i ≤ (⟨j.val - 1, by omega⟩ : Fin n).castSucc := by
      rw [Fin.le_def]; dsimp; have := Fin.lt_def.mp h; omega
    rw [Fin.succAbove_of_le_castSucc i _ hle]
    ext; simp only [Fin.val_succ]; have := Fin.lt_def.mp h; omega
  conv_lhs => rw [hj]
  exact Fin.insertNth_apply_succAbove (α := fun _ ↦ α) i u x _

private lemma IsGradedSymmCoeff.insertNth {n : ℕ} {C : (Fin (n + 1) → ν₀ ⊕ ν₁) → R}
    (hC : IsGradedSymmCoeff C) (u : ν₀ ⊕ ν₁) (x' : Fin n → ν₀ ⊕ ν₁) (k : Fin (n + 1)) :
    C (k.insertNth u x') =
      koszulSign (bvCoordParity u)
        (∑ j : Fin k.val, bvCoordParity (x' ⟨j.val, by omega⟩)) • C (Fin.cons u x') := by
  suffices h : ∀ (m : ℕ) (hm : m < n + 1),
      C ((⟨m, hm⟩ : Fin (n + 1)).insertNth u x') =
        koszulSign (bvCoordParity u)
          (∑ j : Fin m, bvCoordParity (x' ⟨j.val, by omega⟩)) • C (Fin.cons u x') from
    h k.val k.isLt
  intro m
  induction m with
  | zero =>
    intro hm
    have h0 : (⟨0, hm⟩ : Fin (n + 1)).insertNth u x' =
        (Fin.cons u x' : Fin (n + 1) → ν₀ ⊕ ν₁) := by
      ext j
      cases j using Fin.cases with
      | zero => exact Fin.insertNth_apply_same (α := fun _ ↦ ν₀ ⊕ ν₁) _ u x'
      | succ j' =>
        rw [insertNth_apply_gt (Fin.lt_def.mpr (Nat.succ_pos _)), Fin.cons_succ]
        congr 1
    rw [h0]; simp
  | succ m ih =>
    intro hm
    have hstep : ((⟨m + 1, hm⟩ : Fin (n + 1)).insertNth u x') =
        ((⟨m, by omega⟩ : Fin (n + 1)).insertNth u x') ∘ Equiv.swap ⟨m, by omega⟩ ⟨m + 1, hm⟩ := by
      ext j
      simp only [Function.comp_apply]
      by_cases h1 : j = ⟨m, by omega⟩
      · rw [h1, Equiv.swap_apply_left,
          insertNth_apply_lt (Fin.lt_def.mpr (Nat.lt_succ_self m)),
          insertNth_apply_gt (Fin.lt_def.mpr (Nat.lt_succ_self m))]
        rfl
      · by_cases h2 : j = ⟨m + 1, hm⟩
        · rw [h2, Equiv.swap_apply_right, Fin.insertNth_apply_same (α := fun _ ↦ ν₀ ⊕ ν₁),
            Fin.insertNth_apply_same (α := fun _ ↦ ν₀ ⊕ ν₁)]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          rcases lt_trichotomy j.val m with hjm | hjm | hjm
          · rw [insertNth_apply_lt (Fin.lt_def.mpr (Nat.lt_succ_of_lt hjm)),
              insertNth_apply_lt (Fin.lt_def.mpr hjm)]
          · exact absurd (Fin.ext hjm) h1
          · have hjm1 : m + 1 < j.val := by
              have : j.val ≠ m + 1 := fun he ↦ h2 (Fin.ext he)
              omega
            rw [insertNth_apply_gt (Fin.lt_def.mpr hjm1),
              insertNth_apply_gt (Fin.lt_def.mpr hjm)]
    rw [hstep, hC _ m hm, Fin.insertNth_apply_same (α := fun _ ↦ ν₀ ⊕ ν₁),
      insertNth_apply_gt (Fin.lt_def.mpr (Nat.lt_succ_self m)), ih (by omega), smul_smul]
    have hsum : (∑ j : Fin (m + 1), bvCoordParity (x' ⟨j.val, by omega⟩)) =
        bvCoordParity (x' ⟨m, by omega⟩) +
          ∑ j : Fin m, bvCoordParity (x' ⟨j.val, by omega⟩) := by
      rw [Fin.sum_univ_castSucc, add_comm]; rfl
    rw [hsum, koszulSign_add_right]
    rfl

theorem bvDerivCoord_sum_gradedSymm {n : ℕ} (u : ν₀ ⊕ ν₁) [Fintype ν₀] [Fintype ν₁]
    {C : (Fin (n + 1) → ν₀ ⊕ ν₁) → R} (hC : IsGradedSymmCoeff C) :
    bvDerivCoord (R := R) u (∑ x : Fin (n + 1) → ν₀ ⊕ ν₁, C x • bvCoordMonomial x) =
      ((n + 1 : ℕ) : R) • ∑ x' : Fin n → ν₀ ⊕ ν₁, C (Fin.cons u x') • bvCoordMonomial x' := by
  classical
  simp_rw [map_sum, map_smul, bvDerivCoord_bvCoordMonomial, Finset.smul_sum]
  rw [Finset.sum_comm]
  have hsingle : ∀ k : Fin (n + 1),
      (∑ x : Fin (n + 1) → ν₀ ⊕ ν₁, C x •
        ((koszulSign (bvCoordParity u)
          (∑ j : Fin k.val, bvCoordParity (x ⟨j.val, by omega⟩)) : ℤ) •
          (bvDerivCoord (R := R) u (bvCoord (x k)) * bvCoordMonomial (k.removeNth x)))) =
      ∑ x' : Fin n → ν₀ ⊕ ν₁, C (Fin.cons u x') • bvCoordMonomial x' := fun k ↦ by
    let e : (Fin n → ν₀ ⊕ ν₁) ⊕ {x : Fin (n + 1) → ν₀ ⊕ ν₁ // x k ≠ u} ≃
        (Fin (n + 1) → ν₀ ⊕ ν₁) :=
      { toFun := Sum.elim (Fin.insertNth (α := fun _ ↦ ν₀ ⊕ ν₁) k u) Subtype.val
        invFun := fun x ↦ if hx : x k = u then Sum.inl (k.removeNth x) else Sum.inr ⟨x, hx⟩
        left_inv := fun s ↦ by
          rcases s with x' | ⟨x, hx⟩
          · dsimp only [Sum.elim_inl]
            split_ifs with h
            · rw [Fin.removeNth_insertNth]
            · exact absurd (Fin.insertNth_apply_same (α := fun _ ↦ ν₀ ⊕ ν₁) k u x') h
          · simp [hx]
        right_inv := fun x ↦ by
          by_cases hx : x k = u
          · simp only [hx, ↓reduceDIte, Sum.elim_inl]
            ext j
            rcases lt_trichotomy j k with hj | rfl | hj
            · rw [insertNth_apply_lt hj]; simp [Fin.removeNth, Fin.succAbove, hj]
            · rw [Fin.insertNth_apply_same (α := fun _ ↦ ν₀ ⊕ ν₁), hx]
            · rw [insertNth_apply_gt hj]
              simp only [Fin.removeNth]
              have hle : k ≤ (⟨j.val - 1, by omega⟩ : Fin n).castSucc := by
                rw [Fin.le_def]; dsimp; have := Fin.lt_def.mp hj; omega
              rw [Fin.succAbove_of_le_castSucc k _ hle]
              congr 1; ext; simp only [Fin.val_succ]; have := Fin.lt_def.mp hj; omega
          · simp [hx] }
    rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_sum_type]
    dsimp only [e, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
    have hkill : ∑ s : {x : Fin (n + 1) → ν₀ ⊕ ν₁ // x k ≠ u}, C s.val •
        ((koszulSign (bvCoordParity u)
          (∑ j : Fin k.val, bvCoordParity (s.val ⟨j.val, by omega⟩)) : ℤ) •
          (bvDerivCoord (R :=
              R) u (bvCoord (s.val k)) * bvCoordMonomial (k.removeNth s.val))) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by simp [s.property]
    rw [hkill, add_zero]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [Fin.removeNth_insertNth, Fin.insertNth_apply_same (α := fun _ ↦ ν₀ ⊕ ν₁),
      bvDerivCoord_bvCoord_self, one_mul, hC.insertNth u x' k]
    have hidx : ∀ j : Fin k.val,
        (Fin.insertNth (α := fun _ ↦ ν₀ ⊕ ν₁) k u x') ⟨j.val, by omega⟩ =
          x' ⟨j.val, by omega⟩ := fun j ↦
      insertNth_apply_lt (i := k) (j := ⟨j.val, by omega⟩) (Fin.lt_def.mpr j.isLt) u x'
    simp_rw [hidx]
    rcases Int.units_eq_one_or (koszulSign (bvCoordParity u)
        (∑ j : Fin k.val, bvCoordParity (x' ⟨j.val, by omega⟩))) with hk | hk <;>
      simp [hk]
  simp_rw [hsingle]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul R,
    Finset.smul_sum]

/-- Iterated coordinate derivative `∂_{ξ^{y_{n-1}}} ∘ ⋯ ∘ ∂_{ξ^{y_0}}`. -/
noncomputable def bvDerivCoordSeq :
    ∀ {n : ℕ}, (Fin n → ν₀ ⊕ ν₁) → BVAlgebra R ν₀ ν₁ →ₗ[R] BVAlgebra R ν₀ ν₁
  | 0, _ => LinearMap.id
  | _ + 1, y => (bvDerivCoordSeq (Fin.tail y)).comp (bvDerivCoord (y 0))

@[simp, grind =]
theorem bvDerivCoordSeq_zero (y : Fin 0 → ν₀ ⊕ ν₁) :
    bvDerivCoordSeq (R := R) y = LinearMap.id := rfl

@[simp, grind =]
theorem bvDerivCoordSeq_succ {n : ℕ} (y : Fin (n + 1) → ν₀ ⊕ ν₁) :
    bvDerivCoordSeq (R := R) y = (bvDerivCoordSeq (Fin.tail y)).comp (bvDerivCoord (y 0)) := rfl

private theorem bvDerivCoordSeq_bvCoordMonomial_of_lt :
    ∀ {n m : ℕ}, m < n → ∀ (y : Fin n → ν₀ ⊕ ν₁) (x : Fin m → ν₀ ⊕ ν₁),
      bvDerivCoordSeq (R := R) y (bvCoordMonomial x) = 0
  | 0, _, hm, _, _ => absurd hm (Nat.not_lt_zero _)
  | _ + 1, 0, _, y, _ => by
    rw [bvDerivCoordSeq_succ, LinearMap.comp_apply, bvCoordMonomial_zero,
      (isSuperderivation_bvDerivCoord (R := R) (y 0)).map_one, map_zero]
  | _ + 1, _ + 1, hm, y, x => by
    rw [bvDerivCoordSeq_succ, LinearMap.comp_apply, bvDerivCoord_bvCoordMonomial, map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hm1 : bvDerivCoord (R := R) (y 0) (bvCoord (x k)) = 0 ∨
        bvDerivCoord (R := R) (y 0) (bvCoord (x k)) = 1 := by
      classical
      rcases eq_or_ne (x k) (y 0) with h | h <;> simp [h]
    rcases hm1 with h0 | h1
    · rw [h0, zero_mul, smul_zero, map_zero]
    · rw [h1, one_mul, map_zsmul,
        bvDerivCoordSeq_bvCoordMonomial_of_lt (Nat.lt_of_succ_lt_succ hm), smul_zero]

private theorem semiFreeEval_bvDerivCoordSeq_bvCoordMonomial_of_gt :
    ∀ {n m : ℕ}, n < m → ∀ (y : Fin n → ν₀ ⊕ ν₁) (x : Fin m → ν₀ ⊕ ν₁),
      semiFreeEval (R := R) (ι₀ := ν₀ ⊕ ν₁) (ι₁ := ν₁ ⊕ ν₀) 0
        (bvDerivCoordSeq y (bvCoordMonomial x)) = 0
  | 0, _, hm, _, x => by
    rw [bvDerivCoordSeq_zero, LinearMap.id_apply]
    exact semiFreeEval_zero_bvCoordMonomial hm x
  | _ + 1, 0, hm, _, _ => absurd hm (Nat.not_lt_zero _)
  | _ + 1, _ + 1, hm, y, x => by
    rw [bvDerivCoordSeq_succ, LinearMap.comp_apply, bvDerivCoord_bvCoordMonomial, map_sum,
      map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hm1 : bvDerivCoord (R := R) (y 0) (bvCoord (x k)) = 0 ∨
        bvDerivCoord (R := R) (y 0) (bvCoord (x k)) = 1 := by
      classical
      rcases eq_or_ne (x k) (y 0) with h | h <;> simp [h]
    rcases hm1 with h0 | h1
    · rw [h0, zero_mul, smul_zero, map_zero, map_zero]
    · rw [h1, one_mul, map_zsmul, map_zsmul,
        semiFreeEval_bvDerivCoordSeq_bvCoordMonomial_of_gt (Nat.lt_of_succ_lt_succ hm), smul_zero]

theorem bvDerivCoordSeq_sum_gradedSymm [Fintype ν₀] [Fintype ν₁] :
    ∀ {n : ℕ} (y : Fin n → ν₀ ⊕ ν₁) {C : (Fin n → ν₀ ⊕ ν₁) → R},
      IsGradedSymmCoeff C →
      bvDerivCoordSeq (R := R) y (∑ x : Fin n → ν₀ ⊕ ν₁, C x • bvCoordMonomial x) =
        (n.factorial : R) • (C y • (1 : BVAlgebra R ν₀ ν₁))
  | 0, y, C, _ => by
    have h0 : Finset.univ = ({Fin.elim0} : Finset (Fin 0 → ν₀ ⊕ ν₁)) := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact funext fun k ↦ Fin.elim0 k
    have hy : y = Fin.elim0 := funext fun k ↦ Fin.elim0 k
    rw [bvDerivCoordSeq_zero, LinearMap.id_apply, h0, Finset.sum_singleton, bvCoordMonomial_zero,
      Nat.factorial_zero, Nat.cast_one, one_smul, hy]
  | n + 1, y, C, hC => by
    have hy : Fin.cons (y 0) (Fin.tail y) = y := Fin.cons_self_tail y
    rw [bvDerivCoordSeq_succ, LinearMap.comp_apply, bvDerivCoord_sum_gradedSymm (y 0) hC,
      map_smul, bvDerivCoordSeq_sum_gradedSymm (Fin.tail y) (hC.cons (y 0)), smul_smul,
      Nat.factorial_succ, Nat.cast_mul, hy]

private lemma sum_bvCoordMonomial_smul_factorial [Fintype ν₀] [Fintype ν₁] (n : ℕ)
    (F : (Fin n → ν₀ ⊕ ν₁) → R) :
    (n.factorial : R) • ∑ x : Fin n → ν₀ ⊕ ν₁, F x • bvCoordMonomial (R := R) x =
      ∑ x : Fin n → ν₀ ⊕ ν₁,
        (∑ σ : Equiv.Perm (Fin n),
          koszulPermSign σ (bvCoordParity ∘ x) • F (x ∘ σ)) • bvCoordMonomial x := by
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      (∑ x : Fin n → ν₀ ⊕ ν₁,
        (koszulPermSign σ (bvCoordParity ∘ x) • F (x ∘ σ)) • bvCoordMonomial (R := R) x) =
      ∑ x : Fin n → ν₀ ⊕ ν₁, F x • bvCoordMonomial x := fun σ ↦ by
    have h1 : ∀ x : Fin n → ν₀ ⊕ ν₁,
        (koszulPermSign σ (bvCoordParity ∘ x) • F (x ∘ σ)) • bvCoordMonomial (R := R) x =
          F (x ∘ σ) • bvCoordMonomial (x ∘ σ) := fun x ↦ by
      rw [bvCoordMonomial_comp_perm σ x]
      rcases Int.units_eq_one_or (koszulPermSign σ (bvCoordParity ∘ x)) with h | h <;> simp [h]
    simp_rw [h1]
    let e : (Fin n → ν₀ ⊕ ν₁) ≃ (Fin n → ν₀ ⊕ ν₁) :=
      { toFun := fun x ↦ x ∘ σ
        invFun := fun x ↦ x ∘ σ.symm
        left_inv := fun x ↦ by ext i; simp
        right_inv := fun x ↦ by ext i; simp }
    exact Fintype.sum_equiv e (fun x ↦ F (x ∘ σ) • bvCoordMonomial (x ∘ σ))
      (fun x ↦ F x • bvCoordMonomial x) (fun _ ↦ rfl)
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, Nat.cast_smul_eq_nsmul]

private lemma isGradedSymmCoeff_symmetrize (n : ℕ)
    (F : (Fin n → ν₀ ⊕ ν₁) → R) :
    IsGradedSymmCoeff (fun x : Fin n → ν₀ ⊕ ν₁ ↦
      ∑ σ : Equiv.Perm (Fin n), koszulPermSign σ (bvCoordParity ∘ x) • F (x ∘ σ)) := by
  intro x k hk
  let s : Equiv.Perm (Fin n) := Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩
  let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) := Equiv.mulLeft s
  change (∑ σ : Equiv.Perm (Fin n), koszulPermSign σ (bvCoordParity ∘ (x ∘ s)) • F ((x ∘ s) ∘ σ)) =
    koszulSign (bvCoordParity (x ⟨k, by omega⟩)) (bvCoordParity (x ⟨k + 1, hk⟩)) •
      ∑ σ : Equiv.Perm (Fin n), koszulPermSign σ (bvCoordParity ∘ x) • F (x ∘ σ)
  rw [← Fintype.sum_equiv e
      (fun σ ↦ koszulPermSign (e σ) (bvCoordParity ∘ (x ∘ s)) • F ((x ∘ s) ∘ e σ))
      (fun σ ↦ koszulPermSign σ (bvCoordParity ∘ (x ∘ s)) • F ((x ∘ s) ∘ σ))
      (fun _ ↦ rfl), Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [e, Equiv.coe_mulLeft]
  have hss : s * s = 1 := Equiv.swap_mul_self (⟨k, by omega⟩ : Fin n) ⟨k + 1, hk⟩
  have hxs : (x ∘ s) ∘ (s * σ) = x ∘ σ := by
    ext i
    change x (s ((s * σ) i)) = x (σ i)
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_self]
  have hmul := koszulPermSign_mul s (s * σ) (bvCoordParity ∘ x)
  rw [← mul_assoc, hss, one_mul] at hmul
  have hsig : koszulPermSign (s * σ) ((bvCoordParity ∘ x) ∘ s) =
      koszulPermSign s (bvCoordParity ∘ x) * koszulPermSign σ (bvCoordParity ∘ x) := by
    rw [hmul, ← mul_assoc, Int.units_mul_self, one_mul]
  have hcomp : bvCoordParity ∘ (x ∘ s) = (bvCoordParity ∘ x) ∘ s := rfl
  rw [hxs, hcomp, hsig, koszulPermSign_adjSwap, ← mul_smul]
  rfl

/-- Over an integral domain of characteristic zero, vanishing of a polynomial in coordinate
monomials implies vanishing of the graded symmetrization of each degree component. -/
theorem extract_coeff_sum_bvCoordMonomial [IsDomain R] [CharZero R] [Fintype ν₀] [Fintype ν₁]
    {M : ℕ} (F : ∀ n : ℕ, (Fin n → ν₀ ⊕ ν₁) → R)
    (h : ∑ n ∈ Finset.range M, ∑ x : Fin n → ν₀ ⊕ ν₁,
      F n x • bvCoordMonomial (R := R) x = 0)
    {n : ℕ} (hn : n < M) (y : Fin n → ν₀ ⊕ ν₁) :
    ∑ σ : Equiv.Perm (Fin n), koszulPermSign σ (bvCoordParity ∘ y) • F n (y ∘ σ) = 0 := by
  let SymF : (Fin n → ν₀ ⊕ ν₁) → R := fun x ↦
    ∑ σ : Equiv.Perm (Fin n), koszulPermSign σ (bvCoordParity ∘ x) • F n (x ∘ σ)
  have h0 := congrArg (fun z ↦ semiFreeEval (R := R) (ι₀ := ν₀ ⊕ ν₁) (ι₁ := ν₁ ⊕ ν₀) 0
    (bvDerivCoordSeq y ((n.factorial : R) • z))) h
  rw [smul_zero, map_zero, map_zero, Finset.smul_sum, map_sum, map_sum] at h0
  have hterm : ∀ m ∈ Finset.range M,
      semiFreeEval (R := R) (ι₀ := ν₀ ⊕ ν₁) (ι₁ := ν₁ ⊕ ν₀) 0
        (bvDerivCoordSeq y ((n.factorial : R) •
          ∑ x : Fin m → ν₀ ⊕ ν₁, F m x • bvCoordMonomial (R := R) x)) =
      if m = n then (n.factorial : R) * SymF y else 0 := fun m _ ↦ by
    by_cases hmn : m = n
    · rw [hmn]
      simp only [↓reduceIte]
      rw [sum_bvCoordMonomial_smul_factorial,
        bvDerivCoordSeq_sum_gradedSymm y (isGradedSymmCoeff_symmetrize n (F n)), map_smul,
        map_smul, map_one, smul_eq_mul, smul_eq_mul, mul_one]
    · simp only [hmn, ↓reduceIte]
      rcases lt_or_gt_of_ne hmn with hlt | hgt
      · have hz : (∑ x : Fin m → ν₀ ⊕ ν₁,
            bvDerivCoordSeq (R := R) y (F m x • bvCoordMonomial x)) = 0 := by
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          rw [map_smul, bvDerivCoordSeq_bvCoordMonomial_of_lt hlt, smul_zero]
        rw [map_smul, map_sum, hz, smul_zero, map_zero]
      · simp_rw [Finset.smul_sum, map_sum, map_smul]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        rw [semiFreeEval_bvDerivCoordSeq_bvCoordMonomial_of_gt hgt, smul_zero, smul_zero]
  simp only [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', Finset.mem_range.mpr hn,
    ↓reduceIte] at h0
  have hfac : (n.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact (mul_eq_zero.mp h0).resolve_left hfac

end LInfinityCoords

/-! ### 2. $L_\infty$ algebra BV action and Stasheff CME characterizations -/

section LInfinityAlgebra

variable {R ν₀ ν₁ : Type*} [CommRing R]

/-- Parity compatibility of an `N`-truncated $L_\infty$ bracket family `m`: `m n x e = 0` unless
`bvTupleParity x + bvCoordParity e + 1 = 0`. -/
def IsLInfinityParity (N : ℕ)
    (m : ∀ n : ℕ, (Fin n → ν₀ ⊕ ν₁) → (ν₀ ⊕ ν₁) → R) : Prop :=
  ∀ n ≤ N, ∀ (x : Fin n → ν₀ ⊕ ν₁) (e : ν₀ ⊕ ν₁),
    bvTupleParity x + bvCoordParity e + 1 ≠ 0 → m n x e = 0

/-- Weighted BV action `S_{L_\infty} = ∑_{n ≤ N} w(n) ∑_{x,e} m_n(x; e) ξ^x ξ_e^*`. -/
noncomputable def bvActionLInfinityWeighted [Fintype ν₀] [Fintype ν₁] (N : ℕ) (w : ℕ → R)
    (m : ∀ n : ℕ, (Fin n → ν₀ ⊕ ν₁) → (ν₀ ⊕ ν₁) → R) : BVAlgebra R ν₀ ν₁ :=
  ∑ n ∈ Finset.range (N + 1), w n •
    ∑ x : Fin n → ν₀ ⊕ ν₁, ∑ e : ν₀ ⊕ ν₁, m n x e • (bvCoordMonomial x * bvAnti e)

theorem bvActionLInfinityWeighted_def [Fintype ν₀] [Fintype ν₁] (N : ℕ) (w : ℕ → R)
    (m : ∀ n : ℕ, (Fin n → ν₀ ⊕ ν₁) → (ν₀ ⊕ ν₁) → R) :
    bvActionLInfinityWeighted (R := R) N w m =
      ∑ n ∈ Finset.range (N + 1), w n •
        ∑ x : Fin n → ν₀ ⊕ ν₁, ∑ e : ν₀ ⊕ ν₁, m n x e • (bvCoordMonomial x * bvAnti e) := rfl

@[simp, grind =]
theorem bvActionLInfinityWeighted_zero [Fintype ν₀] [Fintype ν₁] (N : ℕ) (w : ℕ → R) :
    bvActionLInfinityWeighted (R := R) (ν₀ := ν₀) (ν₁ := ν₁) N w 0 = 0 := by
  simp [bvActionLInfinityWeighted_def]

theorem bvActionLInfinityWeighted_mem_zero [Fintype ν₀] [Fintype ν₁] {N : ℕ} (w : ℕ → R)
    {m : ∀ n : ℕ, (Fin n → ν₀ ⊕ ν₁) → (ν₀ ⊕ ν₁) → R} (hpar : IsLInfinityParity N m) :
    bvActionLInfinityWeighted (R := R) N w m ∈ bvGrading R ν₀ ν₁ 0 := by
  refine Submodule.sum_mem _ fun n hn ↦ Submodule.smul_mem _ _ <|
    Submodule.sum_mem _ fun x _ ↦ Submodule.sum_mem _ fun e _ ↦ ?_
  by_cases hp : bvTupleParity x + bvCoordParity e + 1 = 0
  · refine Submodule.smul_mem _ _ ?_
    have hm := SetLike.mul_mem_graded (bvCoordMonomial_mem (R := R) x) (bvAnti_mem e)
    rwa [← add_assoc, hp] at hm
  · rw [hpar n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) x e hp, zero_smul]
    exact zero_mem _

private lemma bvDerivCoord_bvActionLInfinityWeighted [Fintype ν₀] [Fintype ν₁] (N : ℕ)
    (w : ℕ → R) {m : ∀ n : ℕ, (Fin n → ν₀ ⊕ ν₁) → (ν₀ ⊕ ν₁) → R}
    (hsymm : ∀ n ≤ N, ∀ e, IsGradedSymmCoeff (fun x : Fin n → ν₀ ⊕ ν₁ ↦ m n x e))
    (u : ν₀ ⊕ ν₁) :
    bvDerivCoord (R := R) u (bvActionLInfinityWeighted N w m) =
      ∑ q ∈ Finset.range N, ((q + 1 : ℕ) : R) • w (q + 1) •
        ∑ y : Fin q → ν₀ ⊕ ν₁, ∑ e : ν₀ ⊕ ν₁,
          m (q + 1) (Fin.cons u y) e • (bvCoordMonomial y * bvAnti e) := by
  rw [bvActionLInfinityWeighted_def, map_sum, Finset.sum_range_succ']
  have h0 : bvDerivCoord (R := R) u (w 0 • ∑ x : Fin 0 → ν₀ ⊕ ν₁, ∑ e : ν₀ ⊕ ν₁,
      m 0 x e • (bvCoordMonomial x * bvAnti e)) = 0 := by
    rw [map_smul, map_sum, Finset.sum_eq_zero, smul_zero]
    intro x _; rw [map_sum, Finset.sum_eq_zero]
    intro e _; rw [map_smul, bvCoordMonomial_zero, one_mul, bvDerivCoord_bvAnti, smul_zero]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hqle : q + 1 ≤ N := Nat.succ_le_of_lt (Finset.mem_range.mp hq)
  rw [map_smul, map_sum]
  have hswap : (∑ x : Fin (q + 1) → ν₀ ⊕ ν₁, bvDerivCoord (R := R) u (∑ e : ν₀ ⊕ ν₁,
      m (q + 1) x e • (bvCoordMonomial x * bvAnti e))) =
      ∑ e : ν₀ ⊕ ν₁, (bvDerivCoord (R := R) u
        (∑ x : Fin (q + 1) → ν₀ ⊕ ν₁, m (q + 1) x e • bvCoordMonomial x)) * bvAnti e := by
    simp_rw [map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_smul, map_smul, smul_mul_assoc,
      (isSuperderivation_bvDerivCoord u).leibniz (bvCoordMonomial_mem (R := R) x),
      bvDerivCoord_bvAnti, mul_zero, smul_zero, add_zero]
  have hder : (∑ e : ν₀ ⊕ ν₁, (bvDerivCoord (R := R) u
      (∑ x : Fin (q + 1) → ν₀ ⊕ ν₁, m (q + 1) x e • bvCoordMonomial x)) * bvAnti e) =
      ((q + 1 : ℕ) : R) • ∑ e : ν₀ ⊕ ν₁, ∑ y : Fin q → ν₀ ⊕ ν₁,
        m (q + 1) (Fin.cons u y) e • (bvCoordMonomial y * bvAnti e) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [bvDerivCoord_sum_gradedSymm u (hsymm (q + 1) hqle e), smul_mul_assoc, Finset.sum_mul]
    exact congrArg (((q + 1 : ℕ) : R) • ·)
      (Finset.sum_congr rfl fun y _ ↦ smul_mul_assoc _ _ _)
  rw [hswap, hder, smul_comm (w (q + 1))]
  congr 2
  exact Finset.sum_comm

private lemma bvDerivAnti_bvActionLInfinityWeighted [Fintype ν₀] [Fintype ν₁] {N : ℕ}
    (w : ℕ → R) {m : ∀ n : ℕ, (Fin n → ν₀ ⊕ ν₁) → (ν₀ ⊕ ν₁) → R}
    (hpar : IsLInfinityParity N m) (u : ν₀ ⊕ ν₁) :
    bvDerivAnti (R := R) u (bvActionLInfinityWeighted N w m) =
      koszulSign (bvCoordParity u + 1) (bvCoordParity u + 1) •
        ∑ r ∈ Finset.range (N + 1), w r • ∑ z : Fin r → ν₀ ⊕ ν₁,
          m r z u • bvCoordMonomial z := by
  classical
  rw [bvActionLInfinityWeighted_def, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrle : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hinner : bvDerivAnti (R := R) u
      (∑ z : Fin r → ν₀ ⊕ ν₁, ∑ e : ν₀ ⊕ ν₁,
        m r z e • (bvCoordMonomial (R := R) z * bvAnti e)) =
      koszulSign (bvCoordParity u + 1) (bvCoordParity u + 1) •
        ∑ z : Fin r → ν₀ ⊕ ν₁, m r z u • bvCoordMonomial (R := R) z := by
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [map_sum]
    refine (Finset.sum_eq_single u (fun e _ heu ↦ ?_)
      (fun hu ↦ absurd (Finset.mem_univ u) hu)).trans ?_
    · rw [map_smul, (isSuperderivation_bvDerivAnti u).leibniz (bvCoordMonomial_mem (R := R) z),
        bvDerivAnti_bvCoordMonomial, zero_mul, zero_add, bvDerivAnti_bvAnti_of_ne heu, mul_zero,
        smul_zero, smul_zero]
    · by_cases hp : bvTupleParity z + bvCoordParity u + 1 = 0
      · have hpz : bvTupleParity z = bvCoordParity u + 1 := by
          rcases eq_zero_or_eq_one (bvTupleParity z) with hz | hz <;>
            rcases eq_zero_or_eq_one (bvCoordParity u) with hu | hu <;>
            · rw [hz, hu] at hp ⊢; revert hp; decide
        rw [map_smul, (isSuperderivation_bvDerivAnti u).leibniz (bvCoordMonomial_mem (R := R) z),
          bvDerivAnti_bvCoordMonomial, zero_mul, zero_add, bvDerivAnti_bvAnti_self, mul_one,
          hpz, smul_comm]
      · rw [hpar r hrle z u hp, zero_smul, map_zero, zero_smul, smul_zero]
  rw [map_smul, hinner, smul_comm]

/-- Explicit expansion of `{S_{L_\infty}, S_{L_\infty}}` for a weighted graded-symmetric
parity-compatible $L_\infty$ action. -/
theorem bvBracket_bvActionLInfinityWeighted [Fintype ν₀] [Fintype ν₁] {N : ℕ} (w : ℕ → R)
    {m : ∀ n : ℕ, (Fin n → ν₀ ⊕ ν₁) → (ν₀ ⊕ ν₁) → R}
    (hsymm : ∀ n ≤ N, ∀ e, IsGradedSymmCoeff (fun x : Fin n → ν₀ ⊕ ν₁ ↦ m n x e))
    (hpar : IsLInfinityParity N m) :
    bvBracket (bvActionLInfinityWeighted (R := R) N w m) (bvActionLInfinityWeighted N w m) =
      (-2 : R) • ∑ e : ν₀ ⊕ ν₁, (∑ r ∈ Finset.range (N + 1), ∑ q ∈ Finset.range N,
        ((q + 1 : ℕ) : R) • (w r * w (q + 1)) • ∑ z : Fin r → ν₀ ⊕ ν₁, ∑ y : Fin q → ν₀ ⊕ ν₁,
          (∑ u : ν₀ ⊕ ν₁, m r z u * m (q + 1) (Fin.cons u y) e) •
            bvCoordMonomial (Fin.append z y)) * bvAnti e := by
  have hS := bvActionLInfinityWeighted_mem_zero (R := R) w hpar
  rw [bvBracket_of_mem_zero_left_sum hS]
  have hterm : ∀ u : ν₀ ⊕ ν₁,
      koszulSign (bvCoordParity u) (bvCoordParity u) •
        (bvDerivCoord (R := R) u (bvActionLInfinityWeighted N w m) *
            bvDerivAnti u (bvActionLInfinityWeighted N w m) +
          bvDerivAnti u (bvActionLInfinityWeighted N w m) *
            bvDerivCoord u (bvActionLInfinityWeighted N w m)) =
      (-2 : R) • ∑ e : ν₀ ⊕ ν₁, (∑ r ∈ Finset.range (N + 1), ∑ q ∈ Finset.range N,
        ((q + 1 : ℕ) : R) • (w r * w (q + 1)) • ∑ z : Fin r → ν₀ ⊕ ν₁, ∑ y : Fin q → ν₀ ⊕ ν₁,
          (m r z u * m (q + 1) (Fin.cons u y) e) •
            bvCoordMonomial (Fin.append z y)) * bvAnti e := fun u ↦ by
    have hD0 : bvDerivCoord (R := R) u (bvActionLInfinityWeighted N w m) ∈
        bvGrading R ν₀ ν₁ (bvCoordParity u) := by
      simpa using (isSuperderivation_bvDerivCoord u).map_mem hS
    have hD1 : bvDerivAnti (R := R) u (bvActionLInfinityWeighted N w m) ∈
        bvGrading R ν₀ ν₁ (bvCoordParity u + 1) := by
      simpa using (isSuperderivation_bvDerivAnti u).map_mem hS
    have hcomm : bvDerivAnti (R := R) u (bvActionLInfinityWeighted N w m) *
        bvDerivCoord u (bvActionLInfinityWeighted N w m) =
        bvDerivCoord u (bvActionLInfinityWeighted N w m) *
          bvDerivAnti u (bvActionLInfinityWeighted N w m) := by
      have hk := IsSuperCommutative.mul_comm_koszul hD1 hD0
      have h0 : koszulSign (bvCoordParity u + 1) (bvCoordParity u) = 1 := by
        rcases eq_zero_or_eq_one (bvCoordParity u) with hp | hp <;>
          simp [hp, show (1 + 1 : ZMod 2) = 0 by decide]
      simpa [h0] using hk
    rw [hcomm, ← two_smul R, bvDerivCoord_bvActionLInfinityWeighted N w hsymm u,
      bvDerivAnti_bvActionLInfinityWeighted w hpar u, mul_smul_comm]
    have hsign : ∀ X : BVAlgebra R ν₀ ν₁,
        koszulSign (bvCoordParity u) (bvCoordParity u) •
          ((2 : R) • koszulSign (bvCoordParity u + 1) (bvCoordParity u + 1) • X) =
          (-2 : R) • X := fun X ↦ by
      rcases eq_zero_or_eq_one (bvCoordParity u) with hp | hp <;>
        simp [hp, show (1 + 1 : ZMod 2) = 0 by decide, neg_smul]
    rw [hsign]
    congr 1
    rw [Finset.sum_mul]
    conv_lhs =>
      arg 2; ext q
      rw [smul_mul_assoc, smul_mul_assoc, Finset.mul_sum, Finset.smul_sum, Finset.smul_sum]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext r; arg 2; ext q; rw [mul_smul_comm]
    have hrow : ∀ r ∈ Finset.range (N + 1),
        (∑ q ∈ Finset.range N, ((q + 1 : ℕ) : R) • (w (q + 1) • (w r •
          ((∑ y : Fin q → ν₀ ⊕ ν₁, ∑ e : ν₀ ⊕ ν₁,
            m (q + 1) (Fin.cons u y) e • (bvCoordMonomial (R := R) y * bvAnti e)) *
              ∑ z : Fin r → ν₀ ⊕ ν₁, m r z u • bvCoordMonomial z)))) =
        ∑ e : ν₀ ⊕ ν₁, (∑ q ∈ Finset.range N, ((q + 1 : ℕ) : R) • (w r * w (q + 1)) •
          ∑ z : Fin r → ν₀ ⊕ ν₁, ∑ y : Fin q → ν₀ ⊕ ν₁,
            (m r z u * m (q + 1) (Fin.cons u y) e) •
              bvCoordMonomial (Fin.append z y)) * bvAnti e := fun r hr ↦ by
      have hrle : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hswap1 : ∀ q ∈ Finset.range N,
          ((q + 1 : ℕ) : R) • (w (q + 1) • (w r •
            ((∑ y : Fin q → ν₀ ⊕ ν₁, ∑ e : ν₀ ⊕ ν₁,
              m (q + 1) (Fin.cons u y) e • (bvCoordMonomial (R := R) y * bvAnti e)) *
                ∑ z : Fin r → ν₀ ⊕ ν₁, m r z u • bvCoordMonomial z))) =
          ∑ e : ν₀ ⊕ ν₁, (((q + 1 : ℕ) : R) • (w r * w (q + 1)) •
            ∑ z : Fin r → ν₀ ⊕ ν₁, ∑ y : Fin q → ν₀ ⊕ ν₁,
              (m r z u * m (q + 1) (Fin.cons u y) e) •
                bvCoordMonomial (Fin.append z y)) * bvAnti e := fun q hq ↦ by
        have hqle : q + 1 ≤ N := Nat.succ_le_of_lt (Finset.mem_range.mp hq)
        have hinner : ((∑ y : Fin q → ν₀ ⊕ ν₁, ∑ e : ν₀ ⊕ ν₁,
              m (q + 1) (Fin.cons u y) e • (bvCoordMonomial (R := R) y * bvAnti e)) *
                ∑ z : Fin r → ν₀ ⊕ ν₁, m r z u • bvCoordMonomial z) =
            ∑ e : ν₀ ⊕ ν₁, (∑ z : Fin r → ν₀ ⊕ ν₁, ∑ y : Fin q → ν₀ ⊕ ν₁,
              (m r z u * m (q + 1) (Fin.cons u y) e) •
                bvCoordMonomial (Fin.append z y)) * bvAnti e := by
          rw [Finset.sum_mul]
          conv_lhs => arg 2; ext y; rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          conv_lhs => arg 2; ext y; rw [Finset.mul_sum]
          rw [Finset.sum_comm, Finset.sum_mul]
          refine Finset.sum_congr rfl fun z' _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc,
            mul_comm (m (q + 1) (Fin.cons u y) e)]
          by_cases hpz : bvTupleParity z' + bvCoordParity u + 1 = 0
          · by_cases hpy : bvTupleParity (Fin.cons u y) + bvCoordParity e + 1 = 0
            · have hmz : bvCoordMonomial (R := R) z' ∈
                  bvGrading R ν₀ ν₁ (bvCoordParity u + 1) := by
                have := bvCoordMonomial_mem (R := R) z'
                have hz' : bvTupleParity z' = bvCoordParity u + 1 := by
                  rcases eq_zero_or_eq_one (bvTupleParity z') with hz | hz <;>
                    rcases eq_zero_or_eq_one (bvCoordParity u) with hu | hu <;>
                    · rw [hz, hu] at hpz ⊢; revert hpz; decide
                rwa [hz'] at this
              have hmye : bvCoordMonomial (R := R) y * bvAnti e ∈
                  bvGrading R ν₀ ν₁ (bvCoordParity u) := by
                have := SetLike.mul_mem_graded (bvCoordMonomial_mem (R := R) y) (bvAnti_mem e)
                rw [bvTupleParity_succ, Fin.cons_zero, Fin.tail_cons] at hpy
                have heq : bvTupleParity y + (bvCoordParity e + 1) = bvCoordParity u := by
                  rcases eq_zero_or_eq_one (bvTupleParity y) with hy | hy <;>
                    rcases eq_zero_or_eq_one (bvCoordParity e) with he | he <;>
                    rcases eq_zero_or_eq_one (bvCoordParity u) with hu | hu <;>
                    · rw [hy, he, hu] at hpy ⊢; revert hpy; decide
                rwa [heq] at this
              have hcm := IsSuperCommutative.mul_comm_koszul hmye hmz
              have hk0 : koszulSign (bvCoordParity u) (bvCoordParity u + 1) = 1 := by
                rcases eq_zero_or_eq_one (bvCoordParity u) with hp | hp <;>
                  simp [hp, show (1 + 1 : ZMod 2) = 0 by decide]
              rw [hk0, one_smul] at hcm
              rw [hcm, ← mul_assoc, ← bvCoordMonomial_append]
            · rw [hpar (q + 1) hqle (Fin.cons u y) e hpy, mul_zero, zero_smul, zero_smul]
          · rw [hpar r hrle z' u hpz, zero_mul, zero_smul, zero_smul]
        rw [hinner, smul_smul (w (q + 1)) (w r), mul_comm (w (q + 1)) (w r),
          Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [smul_mul_assoc, smul_mul_assoc]
      rw [Finset.sum_congr rfl hswap1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [← Finset.sum_mul]
    rw [Finset.sum_congr rfl hrow, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← Finset.sum_mul]
  simp_rw [hterm, ← Finset.smul_sum]
  congr 1
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [← Finset.sum_mul]; congr 1
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp_rw [← Finset.smul_sum]; congr 2
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp_rw [← Finset.sum_smul]

end LInfinityAlgebra

section LInfinityField

variable {R ν₀ ν₁ : Type*} [Field R] [CharZero R]

/-- Standard normalized BV action `S_{L_\infty}` with `w(n) = (n!)⁻¹` over a characteristic-zero
field. -/
noncomputable def bvActionLInfinity [Fintype ν₀] [Fintype ν₁] (N : ℕ)
    (m : ∀ n : ℕ, (Fin n → ν₀ ⊕ ν₁) → (ν₀ ⊕ ν₁) → R) : BVAlgebra R ν₀ ν₁ :=
  bvActionLInfinityWeighted N (fun n ↦ (n.factorial : R)⁻¹) m

omit [CharZero R] in
theorem bvActionLInfinity_def [Fintype ν₀] [Fintype ν₁] (N : ℕ)
    (m : ∀ n : ℕ, (Fin n → ν₀ ⊕ ν₁) → (ν₀ ⊕ ν₁) → R) :
    bvActionLInfinity (R := R) N m =
      bvActionLInfinityWeighted N (fun n ↦ (n.factorial : R)⁻¹) m := rfl

omit [CharZero R] in
/-- Arity-`n` Stasheff quadratic expression for an `N`-truncated $L_\infty$ bracket family `m` over
a field `R`:
`∑_{r + q = n} (r! q!)⁻¹ ∑_{σ ∈ Sₙ} ϵ(σ, x) ∑_u m_r((x ∘ σ)|_r; u) m_{q+1}(u, (x ∘ σ)|_q; e)`. -/
noncomputable def linfStasheffCoeff (N : ℕ)
    (m : ∀ k : ℕ, (Fin k → ν₀ ⊕ ν₁) → (ν₀ ⊕ ν₁) → R) [Fintype ν₀] [Fintype ν₁]
    (n : ℕ) (x : Fin n → ν₀ ⊕ ν₁) (e : ν₀ ⊕ ν₁) : R :=
  ∑ r ∈ Finset.range (N + 1), ∑ q ∈ Finset.range N,
    if h : r + q = n then
      ((r.factorial : R) * (q.factorial : R))⁻¹ *
        ∑ σ : Equiv.Perm (Fin n), koszulPermSign σ (bvCoordParity ∘ x) •
          ∑ u : ν₀ ⊕ ν₁,
            m r (fun k : Fin r ↦ x (σ ⟨k.val, by omega⟩)) u *
              m (q + 1) (Fin.cons u (fun k : Fin q ↦ x (σ ⟨r + k.val, by omega⟩))) e
    else 0

private lemma bvDerivAnti_bvBracket_extract [Fintype ν₀] [Fintype ν₁]
    {M : ℕ} (F : (ν₀ ⊕ ν₁) → ∀ n : ℕ, (Fin n → ν₀ ⊕ ν₁) → R)
    (hmem : ∀ e n, n < M → ∀ x : Fin n → ν₀ ⊕ ν₁,
      F e n x ≠ 0 → bvTupleParity x = bvCoordParity e)
    (h : ∑ e : ν₀ ⊕ ν₁, (∑ n ∈ Finset.range M, ∑ x : Fin n → ν₀ ⊕ ν₁,
      F e n x • bvCoordMonomial (R := R) x) * bvAnti e = 0)
    (e : ν₀ ⊕ ν₁) {n : ℕ} (hn : n < M) (y : Fin n → ν₀ ⊕ ν₁) :
    ∑ σ : Equiv.Perm (Fin n), koszulPermSign σ (bvCoordParity ∘ y) • F e n (y ∘ σ) = 0 := by
  classical
  have he := congrArg (bvDerivAnti (R := R) e) h
  rw [map_zero, map_sum] at he
  have hpick : ∀ e' : ν₀ ⊕ ν₁,
      bvDerivAnti (R := R) e ((∑ n ∈ Finset.range M, ∑ x : Fin n → ν₀ ⊕ ν₁,
        F e' n x • bvCoordMonomial (R := R) x) * bvAnti e') =
      if e' = e then ∑ n ∈ Finset.range M, ∑ x : Fin n → ν₀ ⊕ ν₁,
        F e n x • bvCoordMonomial (R := R) x else 0 := fun e' ↦ by
    have hm : (∑ m ∈ Finset.range M, ∑ x : Fin m → ν₀ ⊕ ν₁,
        F e' m x • bvCoordMonomial (R := R) x) ∈ bvGrading R ν₀ ν₁ (bvCoordParity e') :=
      Submodule.sum_mem _ fun m hm ↦ Submodule.sum_mem _ fun x _ ↦ by
        by_cases hz : F e' m x = 0
        · rw [hz, zero_smul]; exact zero_mem _
        · rw [← hmem e' m (Finset.mem_range.mp hm) x hz]
          exact Submodule.smul_mem _ _ (bvCoordMonomial_mem x)
    have hkill : bvDerivAnti (R := R) e (∑ m ∈ Finset.range M, ∑ x : Fin m → ν₀ ⊕ ν₁,
        F e' m x • bvCoordMonomial (R := R) x) = 0 := by
      simp only [map_sum, map_smul, bvDerivAnti_bvCoordMonomial, smul_zero, Finset.sum_const_zero]
    rw [(isSuperderivation_bvDerivAnti e).leibniz hm, hkill, zero_mul, zero_add]
    by_cases hee : e' = e
    · subst hee
      have hk : koszulSign (bvCoordParity e' + 1) (bvCoordParity e') = 1 := by
        rcases eq_zero_or_eq_one (bvCoordParity e') with hp | hp <;>
          simp [hp, show (1 + 1 : ZMod 2) = 0 by decide]
      simp [hk]
    · simp [hee]
  simp_rw [hpick, Finset.sum_ite_eq'] at he
  simp only [Finset.mem_univ, ↓reduceIte] at he
  exact extract_coeff_sum_bvCoordMonomial (F e) he hn y

private lemma bvTupleParity_split {n r q : ℕ} (hrq : r + q = n) (x : Fin n → ν₀ ⊕ ν₁) :
    bvTupleParity (fun k : Fin r ↦ x ⟨k.val, by omega⟩) +
      bvTupleParity (fun k : Fin q ↦ x ⟨r + k.val, by omega⟩) = bvTupleParity x := by
  subst hrq
  have happ : x = Fin.append (fun k : Fin r ↦ x ⟨k.val, by omega⟩)
      (fun k : Fin q ↦ x ⟨r + k.val, by omega⟩) := by
    ext k
    by_cases hk : k.val < r
    · have hk' : k = Fin.castAdd q ⟨k.val, hk⟩ := rfl
      conv_rhs => rw [hk', Fin.append_left]
    · have hk' : k = Fin.natAdd r ⟨k.val - r, by omega⟩ := Fin.ext (by dsimp; omega)
      conv_rhs => rw [hk', Fin.append_right]
      exact congrArg x (Fin.ext (by dsimp; omega))
  conv_rhs => rw [happ]
  let eFin : Fin r ⊕ Fin q ≃ Fin (r + q) := finSumFinEquiv
  let g : Fin r ⊕ Fin q → ZMod 2 := Sum.elim
    (fun k : Fin r ↦ bvCoordParity (x ⟨k.val, by omega⟩))
    (fun k : Fin q ↦ bvCoordParity (x ⟨r + k.val, by omega⟩))
  have heq : ∀ s : Fin r ⊕ Fin q,
      g s = bvCoordParity (Fin.append (fun k : Fin r ↦ x ⟨k.val, by omega⟩)
        (fun k : Fin q ↦ x ⟨r + k.val, by omega⟩) (eFin s)) := fun s ↦ by
    cases s with
    | inl k => simp [g, eFin, Fin.append]
    | inr k =>
      have hidx : eFin (Sum.inr k) = Fin.natAdd r k := Fin.ext (by simp [eFin])
      rw [hidx, Fin.append_right]
      simp [g]
  rw [bvTupleParity_def, bvTupleParity_def, bvTupleParity_def,
    ← Fintype.sum_equiv eFin g _ heq, Fintype.sum_sum_type]
  rfl

/-- **Classical Master Equation for $L_\infty$ algebras**: over a characteristic-zero field,
`bvActionLInfinity N m` satisfies `{S, S} = 0` iff `linfStasheffCoeff N m n x e = 0` for all
`n < 2 * N`, `x : Fin n → ν₀ ⊕ ν₁`, and `e : ν₀ ⊕ ν₁`. -/
theorem isClassicalMasterEquation_bvActionLInfinity_iff [Fintype ν₀] [Fintype ν₁] {N : ℕ}
    {m : ∀ n : ℕ, (Fin n → ν₀ ⊕ ν₁) → (ν₀ ⊕ ν₁) → R}
    (hsymm : ∀ n ≤ N, ∀ e, IsGradedSymmCoeff (fun x : Fin n → ν₀ ⊕ ν₁ ↦ m n x e))
    (hpar : IsLInfinityParity N m) :
    IsClassicalMasterEquation (bvActionLInfinity (R := R) N m) ↔
      ∀ n < 2 * N, ∀ (x : Fin n → ν₀ ⊕ ν₁) (e : ν₀ ⊕ ν₁),
        linfStasheffCoeff N m n x e = 0 := by
  classical
  rw [isClassicalMasterEquation_iff, bvActionLInfinity_def,
    bvBracket_bvActionLInfinityWeighted _ hsymm hpar]
  have h2 : (-2 : R) ≠ 0 := by norm_num
  rw [smul_eq_zero, or_iff_right h2]
  let F : (ν₀ ⊕ ν₁) → ∀ n : ℕ, (Fin n → ν₀ ⊕ ν₁) → R := fun e n x ↦
    ∑ r ∈ Finset.range (N + 1), ∑ q ∈ Finset.range N,
      if h : r + q = n then
        ((r.factorial : R) * (q.factorial : R))⁻¹ *
          ∑ u : ν₀ ⊕ ν₁,
            m r (fun k : Fin r ↦ x ⟨k.val, by omega⟩) u *
              m (q + 1) (Fin.cons u (fun k : Fin q ↦ x ⟨r + k.val, by omega⟩)) e
      else 0
  have hrew : (∑ e : ν₀ ⊕ ν₁, (∑ r ∈ Finset.range (N + 1), ∑ q ∈ Finset.range N,
      ((q + 1 : ℕ) : R) • (((r.factorial : R)⁻¹ * ((q + 1).factorial : R)⁻¹)) •
        ∑ z : Fin r → ν₀ ⊕ ν₁, ∑ y : Fin q → ν₀ ⊕ ν₁,
          (∑ u : ν₀ ⊕ ν₁, m r z u * m (q + 1) (Fin.cons u y) e) •
            bvCoordMonomial (R := R) (Fin.append z y)) * bvAnti e) =
      ∑ e : ν₀ ⊕ ν₁, (∑ n ∈ Finset.range (2 * N), ∑ x : Fin n → ν₀ ⊕ ν₁,
        F e n x • bvCoordMonomial x) * bvAnti e := by
    refine Finset.sum_congr rfl fun e _ ↦ congrArg (· * bvAnti e) ?_
    calc
      (∑ r ∈ Finset.range (N + 1), ∑ q ∈ Finset.range N, _) =
          ∑ r ∈ Finset.range (N + 1), ∑ q ∈ Finset.range N,
            ∑ n ∈ Finset.range (2 * N), if h : r + q = n then
              ∑ x : Fin n → ν₀ ⊕ ν₁,
                (((r.factorial : R) * (q.factorial : R))⁻¹ *
                  ∑ u : ν₀ ⊕ ν₁,
                    m r (fun k : Fin r ↦ x ⟨k.val, by omega⟩) u *
                      m (q + 1) (Fin.cons u (fun k : Fin q ↦ x ⟨r + k.val, by omega⟩)) e) •
                  bvCoordMonomial (R := R) x
            else 0 := by
        refine Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun q hq ↦ ?_
        have hrN := Finset.mem_range.mp hr
        have hqN := Finset.mem_range.mp hq
        have hlt : r + q < 2 * N := by omega
        simp only [Finset.sum_dite_eq, Finset.mem_range.mpr hlt, ↓reduceIte]
        have hfac_eq : ((q + 1 : ℕ) : R) * ((r.factorial : R)⁻¹ * ((q + 1).factorial : R)⁻¹) =
            ((r.factorial : R) * (q.factorial : R))⁻¹ := by
          have hq1 : ((q + 1 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q)
          have hr0 : (r.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
          have hq0 : (q.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
          rw [Nat.factorial_succ, Nat.cast_mul]
          field_simp
        rw [smul_smul, hfac_eq, Finset.smul_sum]
        simp_rw [Finset.smul_sum]
        let eFin : ((Fin r → ν₀ ⊕ ν₁) × (Fin q → ν₀ ⊕ ν₁)) ≃ (Fin (r + q) → ν₀ ⊕ ν₁) :=
          { toFun := fun p ↦ Fin.append p.1 p.2
            invFun := fun x ↦ (fun k ↦ x ⟨k.val, by omega⟩, fun k ↦ x ⟨r + k.val, by omega⟩)
            left_inv := fun ⟨p1, p2⟩ ↦ by
              refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
              · dsimp only
                have hk : (⟨k.val, by omega⟩ : Fin (r + q)) = Fin.castAdd q k := rfl
                rw [hk, Fin.append_left]
              · dsimp only
                have hk : (⟨r + k.val, by omega⟩ : Fin (r + q)) = Fin.natAdd r k := rfl
                rw [hk, Fin.append_right]
            right_inv := fun x ↦ by
              ext k
              dsimp only
              by_cases hk : k.val < r
              · have hk' : k = Fin.castAdd q ⟨k.val, hk⟩ := rfl
                conv_lhs => rw [hk', Fin.append_left]
              · have hk' : k = Fin.natAdd r ⟨k.val - r, by omega⟩ := Fin.ext (by dsimp; omega)
                conv_lhs => rw [hk', Fin.append_right]
                exact congrArg x (Fin.ext (by dsimp; omega)) }
        rw [← Fintype.sum_prod_type']
        refine (Fintype.sum_equiv eFin
          (fun p ↦ ((r.factorial : R) * (q.factorial : R))⁻¹ •
            ((∑ u : ν₀ ⊕ ν₁, m r p.1 u * m (q + 1) (Fin.cons u p.2) e) •
              bvCoordMonomial (R := R) (Fin.append p.1 p.2)))
          (fun x ↦ (((r.factorial : R) * (q.factorial : R))⁻¹ *
            ∑ u : ν₀ ⊕ ν₁,
              m r (fun k : Fin r ↦ x ⟨k.val, by omega⟩) u *
                m (q + 1) (Fin.cons u (fun k : Fin q ↦ x ⟨r + k.val, by omega⟩)) e) •
            bvCoordMonomial (R := R) x) fun p ↦ ?_)
        dsimp only [eFin, Equiv.coe_fn_mk]
        rw [smul_smul]
        congr 2
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hp1 : (fun k : Fin r ↦ Fin.append p.1 p.2 ⟨k.val, by omega⟩) = p.1 := by
          ext k
          have hk : (⟨k.val, by omega⟩ : Fin (r + q)) = Fin.castAdd q k := rfl
          rw [hk, Fin.append_left]
        have hp2 : (fun k : Fin q ↦ Fin.append p.1 p.2 ⟨r + k.val, by omega⟩) = p.2 := by
          ext k
          have hk : (⟨r + k.val, by omega⟩ : Fin (r + q)) = Fin.natAdd r k := rfl
          rw [hk, Fin.append_right]
        rw [hp1, hp2]
      _ = ∑ n ∈ Finset.range (2 * N), ∑ x : Fin n → ν₀ ⊕ ν₁, F e n x • bvCoordMonomial x := by
        conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hpush : ∀ r q,
            (if h : r + q = n then ∑ x : Fin n → ν₀ ⊕ ν₁,
              (((r.factorial : R) * (q.factorial : R))⁻¹ *
                ∑ u : ν₀ ⊕ ν₁,
                  m r (fun k : Fin r ↦ x ⟨k.val, by omega⟩) u *
                    m (q + 1) (Fin.cons u (fun k : Fin q ↦ x ⟨r + k.val, by omega⟩)) e) •
                bvCoordMonomial (R := R) x else 0) =
            ∑ x : Fin n → ν₀ ⊕ ν₁, (if h : r + q = n then
              ((r.factorial : R) * (q.factorial : R))⁻¹ *
                ∑ u : ν₀ ⊕ ν₁,
                  m r (fun k : Fin r ↦ x ⟨k.val, by omega⟩) u *
                    m (q + 1) (Fin.cons u (fun k : Fin q ↦ x ⟨r + k.val, by omega⟩)) e else 0) •
              bvCoordMonomial (R := R) x := fun r q ↦ by split_ifs <;> simp
        simp_rw [hpush]
        conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp_rw [← Finset.sum_smul]
        rfl
  rw [hrew]
  have hsymm_eq : ∀ e n (x : Fin n → ν₀ ⊕ ν₁),
      (∑ σ : Equiv.Perm (Fin n), koszulPermSign σ (bvCoordParity ∘ x) • F e n (x ∘ σ)) =
        linfStasheffCoeff N m n x e := fun e n x ↦ by
    dsimp only [F, linfStasheffCoeff]
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hrq : r + q = n
    · simp only [hrq, ↓reduceDIte]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rcases Int.units_eq_one_or (koszulPermSign σ (bvCoordParity ∘ x)) with hk | hk
      · simp [hk]
      · simp [hk]; ring
    · simp [hrq]
  have hmem : ∀ e n, n < 2 * N → ∀ x : Fin n → ν₀ ⊕ ν₁,
      F e n x ≠ 0 → bvTupleParity x = bvCoordParity e := fun e n _ x hnz ↦ by
    by_contra hne
    apply hnz
    refine Finset.sum_eq_zero fun r hr ↦ Finset.sum_eq_zero fun q hq ↦ ?_
    split_ifs with hrq
    · have hrle : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hqle : q + 1 ≤ N := Nat.succ_le_of_lt (Finset.mem_range.mp hq)
      suffices hs : ∑ u : ν₀ ⊕ ν₁, m r (fun k : Fin r ↦ x ⟨k.val, by omega⟩) u *
          m (q + 1) (Fin.cons u (fun k : Fin q ↦ x ⟨r + k.val, by omega⟩)) e = 0 by
        rw [hs, mul_zero]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      by_cases hp1 : bvTupleParity (fun k : Fin r ↦ x ⟨k.val, by omega⟩) + bvCoordParity u + 1 = 0
      · by_cases hp2 : bvTupleParity
            (Fin.cons u (fun k : Fin q ↦ x ⟨r + k.val, by omega⟩)) + bvCoordParity e + 1 = 0
        · exfalso; apply hne
          rw [bvTupleParity_succ, Fin.cons_zero, Fin.tail_cons] at hp2
          rw [← bvTupleParity_split hrq x]
          have hcheck : ∀ a b c d : ZMod 2, a + c + 1 = 0 → (c + b) + d + 1 = 0 → a + b = d := by
            decide
          exact hcheck _ _ _ _ hp1 hp2
        · rw [hpar (q + 1) hqle _ e hp2, mul_zero]
      · rw [hpar r hrle _ u hp1, zero_mul]
    · rfl
  refine ⟨fun h n hn x e ↦ ?_, fun h ↦ Finset.sum_eq_zero fun e _ ↦ ?_⟩
  · rw [← hsymm_eq e n x]
    exact bvDerivAnti_bvBracket_extract F hmem h e hn x
  · suffices hz : ∑ n ∈ Finset.range (2 * N), ∑ x : Fin n → ν₀ ⊕ ν₁,
        F e n x • bvCoordMonomial (R := R) x = 0 by
      rw [hz, zero_mul]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hfac : (n.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    apply smul_right_injective (BVAlgebra R ν₀ ν₁) hfac
    dsimp only
    rw [smul_zero, sum_bvCoordMonomial_smul_factorial]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [hsymm_eq e n x, h n (Finset.mem_range.mp hn) x e, zero_smul]

/-- Explicit `N = 2` (DG Lie algebra) specialization of `linfStasheffCoeff`: for `m₀ = 0`, the
CME is equivalent to `Q^2 = 0` (`n = 1`), the graded Leibniz rule `[Q, m₂] = 0` (`n = 2`), and
the graded Jacobi identity for `m₂` (`n = 3`). -/
theorem isClassicalMasterEquation_bvActionLInfinity_two_iff [Fintype ν₀] [Fintype ν₁]
    {m : ∀ n : ℕ, (Fin n → ν₀ ⊕ ν₁) → (ν₀ ⊕ ν₁) → R}
    (hm0 : ∀ x e, m 0 x e = 0)
    (hsymm : ∀ n ≤ 2, ∀ e, IsGradedSymmCoeff (fun x : Fin n → ν₀ ⊕ ν₁ ↦ m n x e))
    (hpar : IsLInfinityParity 2 m) :
    IsClassicalMasterEquation (bvActionLInfinity (R := R) 2 m) ↔
      (∀ (x : Fin 1 → ν₀ ⊕ ν₁) (e : ν₀ ⊕ ν₁), linfStasheffCoeff 2 m 1 x e = 0) ∧
      (∀ (x : Fin 2 → ν₀ ⊕ ν₁) (e : ν₀ ⊕ ν₁), linfStasheffCoeff 2 m 2 x e = 0) ∧
      (∀ (x : Fin 3 → ν₀ ⊕ ν₁) (e : ν₀ ⊕ ν₁), linfStasheffCoeff 2 m 3 x e = 0) := by
  rw [isClassicalMasterEquation_bvActionLInfinity_iff hsymm hpar]
  refine ⟨fun h ↦ ⟨h 1 (by decide), h 2 (by decide), h 3 (by decide)⟩,
    fun ⟨h1, h2, h3⟩ n hn x e ↦ ?_⟩
  interval_cases n
  · simp [linfStasheffCoeff, Finset.sum_range_succ, hm0]
  · exact h1 x e
  · exact h2 x e
  · exact h3 x e

end LInfinityField

end DifferentialGraded
