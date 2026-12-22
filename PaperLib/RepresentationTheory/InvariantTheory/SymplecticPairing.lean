/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import PaperLib.RepresentationTheory.InvariantTheory.Symplectic

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Symplectic Multilinear Pairings and Mixed Contragredient–Cogredient Invariants

This module develops the complete-pairing multilinear theory and mixed contragredient–cogredient
First Fundamental Theorem for symplectic groups $\mathrm{Sp}(2m, R)$ over general commutative
rings $R$ and characteristic-zero fields $K$ under standard Lean axioms, and specializes them to
the real symplectic group $\mathrm{Sp}(2m, \mathbb{R})$.

- **Pure cogredient multilinear pairings**: odd-degree vanishing over characteristic-zero rings
  without zero divisors and complete-pairing span classification over characteristic-zero fields.
- **Mixed contragredient–cogredient invariants**: symplectic intertwining
  $J_m (g^{-1})^{\mathsf{T}} = g J_m$, mixed First Fundamental Theorem in strict upper-triangular
  form, mixed symplectic bracket and complete-pairing multilinear span theorem, plus $\mathbb{R}$
  specializations and a two-dimensional sharpness witness separating mixed from pure cogredient
  invariance.

## Main declarations

- `PaperLib.Matrix.symplecticPairingMultilinear`, `PaperLib.Matrix.evenSymplecticPairingSet`,
  `PaperLib.Matrix.multilinearMap_eq_zero_of_odd_of_symplecticGroup_invariant`,
  `PaperLib.Matrix.multilinearMap_mem_span_symplecticPairingMultilinear_iff`,
  `PaperLib.Matrix.multilinearMap_mem_span_evenSymplecticPairingSet_iff`: general pure cogredient
  multilinear pairing theory.
- `PaperLib.Matrix.J_mulVec_symplecticGroup_inv_transpose_mulVec`,
  `PaperLib.Matrix.symplecticGroup_inv_transpose_mulVec`,
  `PaperLib.Matrix.exists_mvPolynomial_mixedSymplectic_lt_iff`,
  `PaperLib.Matrix.mixedSymplecticBracket`, `PaperLib.Matrix.mixedSymplecticPairingMultilinear`,
  `PaperLib.Matrix.mixedSymplecticPairingSet`,
  `PaperLib.Matrix.multilinearMap_eq_zero_of_odd_of_mixedSymplectic_invariant`,
  `PaperLib.Matrix.multilinearMap_mem_span_mixedSymplecticPairingSet_iff`: general mixed
  contragredient–cogredient theory.
- `Matrix.symplecticPairingMultilinear`, `Matrix.evenSymplecticPairingSet`,
  `Matrix.multilinearMap_mem_span_symplecticPairingMultilinear_iff`,
  `Matrix.multilinearMap_mem_span_evenSymplecticPairingSet_iff`,
  `Matrix.exists_mvPolynomial_mixedSymplectic_lt_iff`, `Matrix.mixedSymplecticBracket`,
  `Matrix.mixedSymplecticPairingMultilinear`, `Matrix.mixedSymplecticPairingSet`,
  `Matrix.multilinearMap_mem_span_mixedSymplecticPairingSet_iff`,
  `Matrix.exists_mixedSymplectic_not_cogredient_invariant`: real specializations and sharpness
  witness.

## References

- H. Weyl, *The Classical Groups: Their Invariants and Representations*, Princeton University
  Press, 1946.
- R. Goodman and N. R. Wallach, *Symmetry, Representations, and Invariants*, Graduate Texts in
  Mathematics 255, Springer, 2009. DOI: `10.1007/978-0-387-79852-3`.
- C. Procesi, *Lie Groups: An Approach through Invariants and Representations*, Universitext,
  Springer, 2006. DOI: `10.1007/978-0-387-28929-8`, ISBN: `9780387260402`.
* Edward Pearce-Crump, *Brauer's Group Equivariant Neural Networks*, arXiv:2212.08630 (2022)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped Matrix

namespace PaperLib.Matrix

private abbrev SpIdx (m : ℕ) := Fin m ⊕ Fin m

private abbrev SpSq (R : Type*) (m : ℕ) := Matrix (SpIdx m) (SpIdx m) R

private abbrev SpVec (R : Type*) (m : ℕ) := SpIdx m → R

/-! ### 1. Pure Cogredient Symplectic Multilinear Pairings -/

section CogredientSymplecticPairing

private lemma prod_pair_update {R : Type*} [CommRing R] {α : Type*} {k : ℕ}
    [DecidableEq (Fin (2 * k))] (B : Fin k → α → α → R) (σ : Equiv.Perm (Fin (2 * k)))
    (v : Fin (2 * k) → α) (i : Fin (2 * k)) (w : α) :
    (∏ r : Fin k, B r (Function.update v i w (σ ⟨2 * r.val, by omega⟩))
        (Function.update v i w (σ ⟨2 * r.val + 1, by omega⟩))) =
      (if (σ.symm i).val % 2 = 0
        then B ⟨(σ.symm i).val / 2, by omega⟩ w (v (σ ⟨2 * ((σ.symm i).val / 2) + 1, by omega⟩))
        else B ⟨(σ.symm i).val / 2, by omega⟩ (v (σ ⟨2 * ((σ.symm i).val / 2), by omega⟩)) w) *
      ∏ r ∈ Finset.univ.erase (⟨(σ.symm i).val / 2, by omega⟩ : Fin k),
        B r (v (σ ⟨2 * r.val, by omega⟩)) (v (σ ⟨2 * r.val + 1, by omega⟩)) := by
  let r₀ : Fin k := ⟨(σ.symm i).val / 2, by omega⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r₀)]
  congr 1
  · by_cases hmod : (σ.symm i).val % 2 = 0
    · have h0 : σ ⟨2 * r₀.val, by omega⟩ = i := by
        rw [show (⟨2 * r₀.val, by omega⟩ : Fin (2 * k)) = σ.symm i from
          Fin.ext (by simp [r₀]; omega)]
        simp
      have h1 : σ ⟨2 * r₀.val + 1, by omega⟩ ≠ i := fun h ↦ by
        have hv := congrArg Fin.val (σ.symm_apply_eq.mpr h.symm); simp [r₀] at hv; omega
      simp [hmod, h0, Function.update_of_ne h1, r₀]
    · have h1 : σ ⟨2 * r₀.val + 1, by omega⟩ = i := by
        rw [show (⟨2 * r₀.val + 1, by omega⟩ : Fin (2 * k)) = σ.symm i from
          Fin.ext (by simp [r₀]; omega)]
        simp
      have h0 : σ ⟨2 * r₀.val, by omega⟩ ≠ i := fun h ↦ by
        have hv := congrArg Fin.val (σ.symm_apply_eq.mpr h.symm); simp [r₀] at hv; omega
      simp [hmod, h1, Function.update_of_ne h0, r₀]
  · refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hne : r.val ≠ (σ.symm i).val / 2 := fun h ↦ Finset.ne_of_mem_erase hr (Fin.ext h)
    have h0 : σ ⟨2 * r.val, by omega⟩ ≠ i := fun h ↦
      hne (by have hv := congrArg Fin.val (σ.symm_apply_eq.mpr h.symm); simp at hv; omega)
    have h1 : σ ⟨2 * r.val + 1, by omega⟩ ≠ i := fun h ↦
      hne (by have hv := congrArg Fin.val (σ.symm_apply_eq.mpr h.symm); simp at hv; omega)
    simp [Function.update_of_ne h0, Function.update_of_ne h1]

/-- Complete symplectic-pairing `(2 * k)`-multilinear functional on `(Fin m ⊕ Fin m) → R`
associated to a permutation `σ : Equiv.Perm (Fin (2 * k))`, sending `v` to
`∏ r : Fin k, dotProduct (v (σ (2 * r))) (Matrix.J (Fin m) R *ᵥ v (σ (2 * r + 1)))`. -/
def symplecticPairingMultilinear (R : Type*) [CommRing R] (m k : ℕ)
    (σ : Equiv.Perm (Fin (2 * k))) :
    MultilinearMap (RingHom.id R) (fun _ : Fin (2 * k) ↦ (Fin m ⊕ Fin m) → R) R where
  toFun v := ∏ r : Fin k, dotProduct (v (σ ⟨2 * r.val, by omega⟩))
    (Matrix.J (Fin m) R *ᵥ v (σ ⟨2 * r.val + 1, by omega⟩))
  map_update_add' := fun {_} v i x y ↦ by
    let B : Fin k → SpVec R m → SpVec R m → R := fun _ u w ↦ dotProduct u (Matrix.J (Fin m) R *ᵥ w)
    change (∏ r : Fin k, B r _ _) = (∏ r : Fin k, B r _ _) + (∏ r : Fin k, B r _ _)
    rw [prod_pair_update B, prod_pair_update B, prod_pair_update B]
    split_ifs <;> simp only [B, add_dotProduct, Matrix.mulVec_add, dotProduct_add] <;> ring
  map_update_smul' := fun {_} v i c x ↦ by
    let B : Fin k → SpVec R m → SpVec R m → R := fun _ u w ↦ dotProduct u (Matrix.J (Fin m) R *ᵥ w)
    change (∏ r : Fin k, B r _ _) = c • (∏ r : Fin k, B r _ _)
    rw [prod_pair_update B, prod_pair_update B]
    split_ifs <;>
      simp only [B, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul] <;> ring

/-- Evaluation formula for `PaperLib.Matrix.symplecticPairingMultilinear`. -/
@[simp, grind =]
theorem symplecticPairingMultilinear_apply {R : Type*} [CommRing R] (m k : ℕ)
    (σ : Equiv.Perm (Fin (2 * k))) (v : Fin (2 * k) → (Fin m ⊕ Fin m) → R) :
    symplecticPairingMultilinear R m k σ v =
      ∏ r : Fin k, dotProduct (v (σ ⟨2 * r.val, by omega⟩))
        (Matrix.J (Fin m) R *ᵥ v (σ ⟨2 * r.val + 1, by omega⟩)) := by rfl

/-- The set of complete symplectic-pairing generators in
`MultilinearMap (RingHom.id R) (fun _ : Fin d ↦ (Fin m ⊕ Fin m) → R) R` for arbitrary degree `d`. -/
@[expose]
def evenSymplecticPairingSet (R : Type*) [CommRing R] (m d : ℕ) :
    Set (MultilinearMap (RingHom.id R) (fun _ : Fin d ↦ (Fin m ⊕ Fin m) → R) R) :=
  { T | ∃ (k : ℕ) (h : 2 * k = d) (σ : Equiv.Perm (Fin (2 * k))),
    T = (symplecticPairingMultilinear R m k σ).domDomCongr (finCongr h) }

private lemma dotProduct_J_mulVec_symplectic {R : Type*} [CommRing R] {m : ℕ}
    (g : Matrix.symplecticGroup (Fin m) R) (x y : SpVec R m) :
    dotProduct ((g : SpSq R m) *ᵥ x) (Matrix.J (Fin m) R *ᵥ ((g : SpSq R m) *ᵥ y)) =
      dotProduct x (Matrix.J (Fin m) R *ᵥ y) := by
  calc dotProduct (g.val *ᵥ x) (Matrix.J (Fin m) R *ᵥ (g.val *ᵥ y))
      = dotProduct x (g.valᵀ *ᵥ (Matrix.J (Fin m) R *ᵥ (g.val *ᵥ y))) := by
          rw [Matrix.dotProduct_mulVec x g.valᵀ, Matrix.vecMul_transpose]
    _ = dotProduct x ((g.valᵀ * Matrix.J (Fin m) R * g.val) *ᵥ y) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = dotProduct x (Matrix.J (Fin m) R *ᵥ y) := by rw [SymplecticGroup.mem_iff'.mp g.property]

/-- Every complete symplectic-pairing multilinear functional is `Sp(2m, R)`-invariant. -/
theorem symplecticPairingMultilinear_symplecticGroup_invariant {R : Type*} [CommRing R]
    (m k : ℕ) (σ : Equiv.Perm (Fin (2 * k))) (g : Matrix.symplecticGroup (Fin m) R)
    (v : Fin (2 * k) → (Fin m ⊕ Fin m) → R) :
    symplecticPairingMultilinear R m k σ
        (fun i ↦ (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) *ᵥ v i) =
      symplecticPairingMultilinear R m k σ v := by
  simp only [symplecticPairingMultilinear_apply]
  exact Finset.prod_congr rfl fun _ _ ↦ dotProduct_J_mulVec_symplectic g _ _

/-- When `d` is odd, `PaperLib.Matrix.evenSymplecticPairingSet R m d` is empty. -/
theorem evenSymplecticPairingSet_eq_empty_of_odd (R : Type*) [CommRing R] {m d : ℕ} (hd : Odd d) :
    evenSymplecticPairingSet R m d = ∅ := by
  ext T
  simp only [evenSymplecticPairingSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨k, hk, -⟩; obtain ⟨r, hr⟩ := hd; omega

private def negOneSymplectic (R : Type*) [CommRing R] (m : ℕ) :
    Matrix.symplecticGroup (Fin m) R :=
  ⟨-1, by rw [SymplecticGroup.mem_iff']; simp⟩

/-- **Odd-degree vanishing**: over any characteristic-zero commutative ring `R` without zero
divisors, every `Sp(2m, R)`-invariant `d`-multilinear form on `(Fin m ⊕ Fin m) → R` with `Odd d`
vanishes identically. -/
theorem multilinearMap_eq_zero_of_odd_of_symplecticGroup_invariant
    {R : Type*} [CommRing R] [NoZeroDivisors R] [CharZero R] {m d : ℕ} (hd : Odd d)
    (T : MultilinearMap (RingHom.id R) (fun _ : Fin d ↦ (Fin m ⊕ Fin m) → R) R)
    (hinv : ∀ (g : Matrix.symplecticGroup (Fin m) R) (v : Fin d → (Fin m ⊕ Fin m) → R),
      T (fun i ↦ (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) *ᵥ v i) = T v) :
    T = 0 := by
  ext v
  have h1 := hinv (negOneSymplectic R m) v
  have hvec : (fun i : Fin d ↦ ((negOneSymplectic R m : SpSq R m) *ᵥ v i)) =
      fun i : Fin d ↦ (-1 : R) • v i := by
    ext i a; simp [negOneSymplectic, Matrix.neg_mulVec, Matrix.one_mulVec]
  rw [hvec, MultilinearMap.map_smul_univ, RingHom.id_apply, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, hd.neg_one_pow, neg_one_smul] at h1
  have h2 : (2 : R) * T v = 0 := by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp h1.symm
  rw [zero_apply]
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma multilinearMap_is_symplectic_poly {R : Type*} [CommRing R] {m d : ℕ}
    (T : MultilinearMap (RingHom.id R) (fun _ : Fin d ↦ SpVec R m) R) :
    ∃ P : MvPolynomial (SpIdx m × Fin d) R,
      ∀ X : Matrix (SpIdx m) (Fin d) R,
        T (fun i a ↦ X a i) = MvPolynomial.eval (fun p : SpIdx m × Fin d ↦ X p.1 p.2) P := by
  classical
  refine ⟨∑ f : Fin d → SpIdx m,
      MvPolynomial.C (T fun i ↦ Pi.single (f i) 1) * ∏ i : Fin d, MvPolynomial.X (f i, i),
    fun X ↦ ?_⟩
  calc T (fun i a ↦ X a i)
      = T (fun i ↦ ∑ a : SpIdx m, X a i • Pi.single a (1 : R)) := by
          congr 1; ext i a; simp [Pi.single_apply]
    _ = ∑ f : Fin d → SpIdx m, T (fun i ↦ X (f i) i • Pi.single (f i) (1 : R)) := by
          simpa [Fintype.piFinset_univ] using
            T.map_sum_finset (fun i a ↦ X a i • Pi.single a (1 : R))
              (fun _ : Fin d ↦ (Finset.univ : Finset (SpIdx m)))
    _ = ∑ f : Fin d → SpIdx m, (∏ i : Fin d, X (f i) i) * T (fun i ↦ Pi.single (f i) (1 : R)) :=
        Finset.sum_congr rfl fun _ _ ↦ by
          simp only [MultilinearMap.map_smul_univ, RingHom.id_apply, smul_eq_mul]
    _ = _ := by simp [mul_comm]

private lemma multilinearMap_eq_sum_symplectic_deg_one {K : Type*} [Field K] [CharZero K]
    {m d : ℕ} (T : MultilinearMap (RingHom.id K) (fun _ : Fin d ↦ SpVec K m) K)
    (hinv : ∀ (g : Matrix.symplecticGroup (Fin m) K) (v : Fin d → SpVec K m),
      T (fun i ↦ (g : SpSq K m) *ᵥ v i) = T v) :
    ∃ Q : MvPolynomial (Fin d × Fin d) K,
      ∀ v : Fin d → SpVec K m,
        T v = ∑ β ∈ Q.support with
            (∀ i : Fin d, (∑ j : Fin d, β (i, j)) + (∑ j : Fin d, β (j, i)) = 1),
          Q.coeff β * ∏ p ∈ β.support,
            dotProduct (v p.1) (Matrix.J (Fin m) K *ᵥ v p.2) ^ (β p) := by
  classical
  let F : Matrix (SpIdx m) (Fin d) K → K := fun X ↦ T (fun i a ↦ X a i)
  have hF_inv : ∀ (g : Matrix.symplecticGroup (Fin m) K) (X : Matrix (SpIdx m) (Fin d) K),
      F ((g : SpSq K m) * X) = F X := fun g X ↦ by
    change T (fun i a ↦ ((g : SpSq K m) * X) a i) = T (fun i a ↦ X a i)
    rw [show (fun i a ↦ ((g : SpSq K m) * X) a i) = fun i ↦ (g : SpSq K m) *ᵥ fun a ↦ X a i by
      ext i a; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]]
    exact hinv g _
  obtain ⟨Q, hQ⟩ := (exists_mvPolynomial_symplecticGram_iff m d F).mpr
    ⟨multilinearMap_is_symplectic_poly T, hF_inv⟩
  refine ⟨Q, fun v ↦ ?_⟩
  let ones : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ : Fin d ↦ 1)
  let deg (β : Fin d × Fin d →₀ ℕ) : Fin d →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i ↦ (∑ j : Fin d, β (i, j)) + (∑ j : Fin d, β (j, i)))
  have hpoly : (MvPolynomial.monomial ones (T v) : MvPolynomial (Fin d) K) =
      ∑ β ∈ Q.support, MvPolynomial.monomial (deg β)
        (Q.coeff β * ∏ p ∈ β.support,
          dotProduct (v p.1) (Matrix.J (Fin m) K *ᵥ v p.2) ^ (β p)) := by
    apply MvPolynomial.funext; intro t
    let X : Matrix (SpIdx m) (Fin d) K := Matrix.of fun a i ↦ (t i • v i) a
    have hL : MvPolynomial.eval t (MvPolynomial.monomial ones (T v)) = T (fun i ↦ t i • v i) := by
      rw [MultilinearMap.map_smul_univ, smul_eq_mul, MvPolynomial.eval_monomial, Finsupp.prod,
        Finset.prod_subset (Finset.subset_univ _) (fun i _ hi ↦ by simp [ones] at hi)]
      simp [ones, mul_comm]
    have hR : MvPolynomial.eval t (∑ β ∈ Q.support, MvPolynomial.monomial (deg β)
          (Q.coeff β * ∏ p ∈ β.support,
            dotProduct (v p.1) (Matrix.J (Fin m) K *ᵥ v p.2) ^ (β p))) =
        MvPolynomial.eval (fun p : Fin d × Fin d ↦ (Xᵀ * Matrix.J (Fin m) K * X) p.1 p.2) Q := by
      conv_rhs => rw [MvPolynomial.as_sum Q]
      rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, Finsupp.prod, Finsupp.prod]
      have hsub : ∏ p ∈ β.support, (Xᵀ * Matrix.J (Fin m) K * X) p.1 p.2 ^ (β p) =
          (∏ p ∈ β.support, (t p.1 * t p.2) ^ (β p)) *
            ∏ p ∈ β.support, dotProduct (v p.1) (Matrix.J (Fin m) K *ᵥ v p.2) ^ (β p) := by
        rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun p _ ↦ ?_
        have hentry : (Xᵀ * Matrix.J (Fin m) K * X) p.1 p.2 =
            (t p.1 * t p.2) * dotProduct (v p.1) (Matrix.J (Fin m) K *ᵥ v p.2) := by
          simp only [X, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
            Pi.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hentry, mul_pow]
      have htpow : ∏ i ∈ (deg β).support, t i ^ (deg β i) =
          ∏ p ∈ β.support, (t p.1 * t p.2) ^ (β p) := by
        rw [Finset.prod_subset (Finset.subset_univ _)
            (fun i _ hi ↦ by rw [Finsupp.notMem_support_iff.mp hi, pow_zero]),
          Finset.prod_congr rfl fun i _ ↦ show t i ^ (deg β i) =
              (∏ j : Fin d, t i ^ (β (i, j))) * (∏ j : Fin d, t i ^ (β (j, i))) by
            change t i ^ ((∑ j : Fin d, β (i, j)) + (∑ j : Fin d, β (j, i))) = _
            rw [pow_add, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum],
          Finset.prod_mul_distrib, ← Fintype.prod_prod_type', Finset.prod_comm,
          ← Fintype.prod_prod_type', ← Finset.prod_mul_distrib,
          Finset.prod_congr rfl fun p _ ↦ (mul_pow _ _ _).symm,
          ← Finset.prod_subset (Finset.subset_univ _)
            (fun p _ hp ↦ by rw [Finsupp.notMem_support_iff.mp hp, pow_zero])]
      rw [hsub, htpow]; ring
    rw [hL, hR]; exact hQ X
  have hcoeff := congrArg (fun q : MvPolynomial (Fin d) K ↦ q.coeff ones) hpoly
  simp only [MvPolynomial.coeff_monomial, ↓reduceIte, MvPolynomial.coeff_sum] at hcoeff
  rw [hcoeff, Finset.sum_filter]; refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hiff : deg β = ones ↔
      ∀ i : Fin d, (∑ j : Fin d, β (i, j)) + (∑ j : Fin d, β (j, i)) = 1 := by
    simp [deg, ones, funext_iff]
  by_cases h : deg β = ones
  · simp [h, hiff.mp h]
  · simp [Ne.symm h, mt hiff.mpr h]

private lemma exists_perm_symplecticPairing_of_deg_one {k : ℕ}
    {β : Fin (2 * k) × Fin (2 * k) →₀ ℕ}
    (hdeg : ∀ i : Fin (2 * k),
      (∑ j : Fin (2 * k), β (i, j)) + (∑ j : Fin (2 * k), β (j, i)) = 1) :
    ∃ σ : Equiv.Perm (Fin (2 * k)),
      ∀ {R : Type*} [CommRing R] (m : ℕ) (v : Fin (2 * k) → SpVec R m),
        ∏ p ∈ β.support, dotProduct (v p.1) (Matrix.J (Fin m) R *ᵥ v p.2) ^ (β p) =
          symplecticPairingMultilinear R m k σ v := by
  classical
  have hval1 : ∀ p ∈ β.support, β p = 1 := fun ⟨a, b⟩ hp ↦ by
    have hpos : 1 ≤ β (a, b) := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    have hle : β (a, b) ≤ ∑ j : Fin (2 * k), β (a, j) :=
      Finset.single_le_sum (f := fun j ↦ β (a, j)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ b)
    have h1 := hdeg a; omega
  have hcard : β.support.card = k := by
    have h1 : ∑ i : Fin (2 * k),
        ((∑ j : Fin (2 * k), β (i, j)) + (∑ j : Fin (2 * k), β (j, i))) = 2 * k := by simp [hdeg]
    rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun i j ↦ β (j, i)), ← two_mul,
      ← Fintype.sum_prod_type', ← Finset.sum_subset (Finset.subset_univ β.support)
        (fun p _ hp ↦ Finsupp.notMem_support_iff.mp hp),
      Finset.sum_congr rfl hval1, Finset.sum_const, smul_eq_mul, mul_one] at h1
    omega
  let e : Fin k ≃ β.support := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  let split : Fin k × Fin 2 ≃ Fin (2 * k) :=
    { toFun := fun ⟨r, b⟩ ↦ ⟨2 * r.val + b.val, by omega⟩
      invFun := fun t ↦ (⟨t.val / 2, by omega⟩, ⟨t.val % 2, Nat.mod_lt _ (by omega)⟩)
      left_inv := fun ⟨r, b⟩ ↦ Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega))
      right_inv := fun t ↦ Fin.ext (by simp; omega) }
  let g : β.support × Fin 2 → Fin (2 * k) := fun ⟨p, b⟩ ↦ if b = 0 then p.val.1 else p.val.2
  have hg_surj : Function.Surjective g := fun i ↦ by
    have hcnt : (Finset.univ.filter fun x : β.support × Fin 2 ↦ g x = i).card = 1 := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two, g, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
        Finset.sum_add_distrib]
      rw [Finset.sum_coe_sort β.support (fun p ↦ if p.1 = i then 1 else 0),
        Finset.sum_coe_sort β.support (fun p ↦ if p.2 = i then 1 else 0)]
      have hL : ∑ p ∈ β.support, (if p.1 = i then 1 else 0) = ∑ j : Fin (2 * k), β (i, j) := by
        rw [Finset.sum_congr rfl fun p hp ↦ show (if p.1 = i then 1 else 0) =
            if p.1 = i then β p else 0 by rw [hval1 p hp],
          Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ by
            simp [Finsupp.notMem_support_iff.mp hp], Fintype.sum_prod_type, Finset.sum_comm]; simp
      have hR : ∑ p ∈ β.support, (if p.2 = i then 1 else 0) = ∑ j : Fin (2 * k), β (j, i) := by
        rw [Finset.sum_congr rfl fun p hp ↦ show (if p.2 = i then 1 else 0) =
            if p.2 = i then β p else 0 by rw [hval1 p hp],
          Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ by
            simp [Finsupp.notMem_support_iff.mp hp], Fintype.sum_prod_type_right, Finset.sum_comm]
        simp
      rw [hL, hR, hdeg i]
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hcnt]; omega)
    exact ⟨x, (Finset.mem_filter.mp hx).2⟩
  let eg : β.support × Fin 2 ≃ Fin (2 * k) :=
    Equiv.ofBijective g ((Fintype.bijective_iff_surjective_and_card g).mpr
      ⟨hg_surj, by rw [Fintype.card_prod, Fintype.card_coe, hcard]; simp; ring⟩)
  let σ : Equiv.Perm (Fin (2 * k)) :=
    split.symm.trans ((e.prodCongr (Equiv.refl (Fin 2))).trans eg)
  refine ⟨σ, fun {R} _ m v ↦ ?_⟩
  rw [symplecticPairingMultilinear_apply, ← Finset.prod_coe_sort β.support,
    Finset.prod_congr rfl fun p _ ↦
      show dotProduct (v p.val.1) (Matrix.J (Fin m) R *ᵥ v p.val.2) ^ (β p.val) =
        dotProduct (v p.val.1) (Matrix.J
            (Fin m) R *ᵥ v p.val.2) by rw [hval1 p.val p.property, pow_one],
    ← Fintype.prod_equiv e
      (fun r ↦ dotProduct (v (e r).val.1) (Matrix.J (Fin m) R *ᵥ v (e r).val.2))
      (fun p : β.support ↦ dotProduct (v p.val.1) (Matrix.J (Fin m) R *ᵥ v p.val.2)) (fun _ ↦ rfl)]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [show σ ⟨2 * r.val, by omega⟩ = (e r).val.1 by
      rw [← show split (r, 0) = ⟨2 * r.val, by omega⟩ from Fin.ext (by simp [split])]
      simp [σ, eg, g],
    show σ ⟨2 * r.val + 1, by omega⟩ = (e r).val.2 by
      rw [← show split (r, 1) = ⟨2 * r.val + 1, by omega⟩ from Fin.ext (by simp [split])]
      simp [σ, eg, g]]

/-- **Multilinear pairing theorem for `Sp(2m, K)`**: over any characteristic-zero field `K`, a
`(2 * k)`-multilinear form on `(Fin m ⊕ Fin m) → K` lies in the `K`-linear span of the complete
symplectic-pairing functionals `symplecticPairingMultilinear K m k σ` if and only if it is
invariant under the diagonal action of `Matrix.symplecticGroup (Fin m) K`. -/
theorem multilinearMap_mem_span_symplecticPairingMultilinear_iff
    {K : Type*} [Field K] [CharZero K] (m k : ℕ)
    (T : MultilinearMap (RingHom.id K) (fun _ : Fin (2 * k) ↦ (Fin m ⊕ Fin m) → K) K) :
    T ∈ Submodule.span K (Set.range (symplecticPairingMultilinear K m k)) ↔
      ∀ (g : Matrix.symplecticGroup (Fin m) K) (v : Fin (2 * k) → (Fin m ⊕ Fin m) → K),
        T (fun i ↦ (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) *ᵥ v i) = T v := by
  classical
  refine ⟨fun hT g v ↦ Submodule.span_induction
      (fun _ ⟨σ, h⟩ ↦ h ▸ symplecticPairingMultilinear_symplecticGroup_invariant m k σ g v)
      (by simp) (fun _ _ _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ _ hx ↦ by simp [hx]) hT,
    fun hinv ↦ ?_⟩
  obtain ⟨Q, hQ⟩ := multilinearMap_eq_sum_symplectic_deg_one T hinv
  let S := Q.support.filter fun β ↦
    ∀ i : Fin (2 * k), (∑ j : Fin (2 * k), β (i, j)) + (∑ j : Fin (2 * k), β (j, i)) = 1
  choose σ hσ using fun β : S ↦
    exists_perm_symplecticPairing_of_deg_one (Finset.mem_filter.mp β.property).2
  rw [show T = ∑ β : S, Q.coeff β.val • symplecticPairingMultilinear K m k (σ β) by
    ext v; rw [hQ v, sum_apply, ← Finset.sum_coe_sort S]
    exact Finset.sum_congr rfl fun β _ ↦ by rw [smul_apply, smul_eq_mul, hσ β m v]]
  exact Submodule.sum_mem _ fun β _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ β, rfl⟩)

/-- **Arbitrary-degree pure cogredient multilinear pairing theorem for `Sp(2m, K)`**: over any
characteristic-zero field `K`, for all `m d : ℕ`, a `d`-multilinear form on `(Fin m ⊕ Fin m) → K`
lies in the `K`-linear span of `PaperLib.Matrix.evenSymplecticPairingSet K m d` if and only if it
is invariant under the diagonal action of `Matrix.symplecticGroup (Fin m) K`. -/
theorem multilinearMap_mem_span_evenSymplecticPairingSet_iff
    {K : Type*} [Field K] [CharZero K] (m d : ℕ)
    (T : MultilinearMap (RingHom.id K) (fun _ : Fin d ↦ (Fin m ⊕ Fin m) → K) K) :
    T ∈ Submodule.span K (evenSymplecticPairingSet K m d) ↔
      ∀ (g : Matrix.symplecticGroup (Fin m) K) (v : Fin d → (Fin m ⊕ Fin m) → K),
        T (fun i ↦ (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) *ᵥ v i) = T v := by
  classical
  constructor
  · intro hT g v
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ _ hx ↦ by simp [hx]) hT
    rintro _ ⟨k, rfl, σ, rfl⟩
    simpa using symplecticPairingMultilinear_symplecticGroup_invariant m k σ g v
  · intro hinv
    by_cases hodd : Odd d
    · rw [multilinearMap_eq_zero_of_odd_of_symplecticGroup_invariant hodd T hinv]
      exact zero_mem _
    · obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hodd
      have h2k : 2 * k = d := by omega
      let T' := T.domDomCongr (finCongr h2k).symm
      have hT'_mem : T' ∈ Submodule.span K (Set.range (symplecticPairingMultilinear K m k)) :=
        (multilinearMap_mem_span_symplecticPairingMultilinear_iff m k T').mpr fun g v ↦ by
          simpa [T', Function.comp_def] using hinv g (v ∘ (finCongr h2k).symm)
      rw [show T = T'.domDomCongr (finCongr h2k) by
        ext v; simp only [T', MultilinearMap.domDomCongr_apply]; congr 1]
      refine Submodule.span_induction (fun _ ⟨σ, hσ⟩ ↦ hσ ▸ Submodule.subset_span ⟨k, h2k, σ, rfl⟩)
        (by rw [show (0 : MultilinearMap (RingHom.id _) _ _).domDomCongr (finCongr h2k) = 0 by
              ext; simp]; exact zero_mem _)
        (fun x y _ _ hx hy ↦ by
          rw [show (x + y).domDomCongr (finCongr h2k) =
              x.domDomCongr (finCongr h2k) + y.domDomCongr (finCongr h2k) by ext; simp]
          exact add_mem hx hy)
        (fun c x _ hx ↦ by
          rw [show (c • x).domDomCongr (finCongr h2k) =
              c • x.domDomCongr (finCongr h2k) by ext; simp]
          exact Submodule.smul_mem _ c hx) hT'_mem

end CogredientSymplecticPairing

/-! ### 2. Contragredient–Cogredient Intertwining and Mixed Polynomial Invariants -/

section MixedSymplecticFFT

private lemma J_mulVec_J_mulVec {R : Type*} [CommRing R] {m : ℕ} (u : SpVec R m) :
    Matrix.J (Fin m) R *ᵥ (Matrix.J (Fin m) R *ᵥ u) = -u := by
  rw [Matrix.mulVec_mulVec, Matrix.J_squared, Matrix.neg_mulVec, Matrix.one_mulVec]

private lemma dotProduct_J_mulVec_left_right {R : Type*} [CommRing R] {m : ℕ}
    (x y : SpVec R m) :
    dotProduct (Matrix.J (Fin m) R *ᵥ x) (Matrix.J (Fin m) R *ᵥ y) = dotProduct x y := by
  calc dotProduct (Matrix.J (Fin m) R *ᵥ x) (Matrix.J (Fin m) R *ᵥ y)
      = dotProduct x ((Matrix.J (Fin m) R)ᵀ *ᵥ (Matrix.J (Fin m) R *ᵥ y)) := by
          rw [Matrix.dotProduct_mulVec x (Matrix.J (Fin m) R)ᵀ, Matrix.vecMul_transpose]
    _ = dotProduct x (-(Matrix.J (Fin m) R *ᵥ (Matrix.J (Fin m) R *ᵥ y))) := by
          rw [Matrix.J_transpose, Matrix.neg_mulVec]
    _ = dotProduct x y := by rw [J_mulVec_J_mulVec, neg_neg]

private lemma J_mul_symplecticGroup_inv_transpose {R : Type*} [CommRing R] {m : ℕ}
    (g : Matrix.symplecticGroup (Fin m) R) :
    Matrix.J (Fin m) R * ((g⁻¹ : Matrix.symplecticGroup (Fin m) R) : SpSq R m)ᵀ =
      (g : SpSq R m) * Matrix.J (Fin m) R := by
  have hinv : (g⁻¹ : Matrix.symplecticGroup (Fin m) R).val * g.val = 1 :=
    congrArg Subtype.val (inv_mul_cancel g)
  have htr : g.valᵀ * ((g⁻¹ : Matrix.symplecticGroup (Fin m) R).val)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hinv, Matrix.transpose_one]
  calc Matrix.J (Fin m) R * ((g⁻¹ : Matrix.symplecticGroup (Fin m) R).val)ᵀ
      = (g.val * Matrix.J (Fin m) R * g.valᵀ) *
          ((g⁻¹ : Matrix.symplecticGroup (Fin m) R).val)ᵀ := by
              rw [SymplecticGroup.mem_iff.mp g.property]
    _ = g.val * Matrix.J (Fin m) R * (g.valᵀ * ((g⁻¹ : Matrix.symplecticGroup
        (Fin m) R).val)ᵀ) := by
          simp only [Matrix.mul_assoc]
    _ = g.val * Matrix.J (Fin m) R := by rw [htr, Matrix.mul_one]

/-- Left multiplication by `Matrix.J (Fin m) R` intertwines the contragredient action
`u ↦ ((g⁻¹ : Matrix.symplecticGroup (Fin m) R) : Matrix _ _ R)ᵀ *ᵥ u` with the cogredient
action `w ↦ (g : Matrix _ _ R) *ᵥ w`. -/
theorem J_mulVec_symplecticGroup_inv_transpose_mulVec {R : Type*} [CommRing R] {m : ℕ}
    (g : Matrix.symplecticGroup (Fin m) R) (u : (Fin m ⊕ Fin m) → R) :
    Matrix.J (Fin m) R *ᵥ
        (((g⁻¹ : Matrix.symplecticGroup (Fin m) R) :
          Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R)ᵀ *ᵥ u) =
      (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) *ᵥ (Matrix.J (Fin m) R *ᵥ u) := by
  rw [Matrix.mulVec_mulVec, J_mul_symplecticGroup_inv_transpose, ← Matrix.mulVec_mulVec]

/-- Explicit formula for the contragredient symplectic action in terms of the cogredient action
conjugated by `Matrix.J (Fin m) R`. -/
theorem symplecticGroup_inv_transpose_mulVec {R : Type*} [CommRing R] {m : ℕ}
    (g : Matrix.symplecticGroup (Fin m) R) (u : (Fin m ⊕ Fin m) → R) :
    ((g⁻¹ : Matrix.symplecticGroup (Fin m) R) :
        Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R)ᵀ *ᵥ u =
      -Matrix.J (Fin m) R *ᵥ
        ((g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) *ᵥ (Matrix.J (Fin m) R *ᵥ u)) := by
  rw [Matrix.neg_mulVec, ← J_mulVec_symplecticGroup_inv_transpose_mulVec, J_mulVec_J_mulVec,
    neg_neg]

private lemma inv_transpose_mulVec_neg_J_mulVec {R : Type*} [CommRing R] {m : ℕ}
    (g : Matrix.symplecticGroup (Fin m) R) (w : SpVec R m) :
    ((g⁻¹ : Matrix.symplecticGroup (Fin m) R) : SpSq R m)ᵀ *ᵥ (-Matrix.J (Fin m) R *ᵥ w) =
      -Matrix.J (Fin m) R *ᵥ ((g : SpSq R m) *ᵥ w) := by
  rw [symplecticGroup_inv_transpose_mulVec, Matrix.neg_mulVec, Matrix.neg_mulVec,
    Matrix.mulVec_neg, J_mulVec_J_mulVec, neg_neg, Matrix.neg_mulVec]

private def mixedToPureMatrix {R : Type*} [CommRing R] (m l k : ℕ)
    (Z : Matrix (SpIdx m) (Fin l ⊕ Fin k) R) : Matrix (SpIdx m) (Fin (l + k)) R :=
  Matrix.of fun a s ↦
    match finSumFinEquiv.symm s with
    | Sum.inl i => (Matrix.J (Fin m) R *ᵥ fun b ↦ Z b (Sum.inl i)) a
    | Sum.inr j => Z a (Sum.inr j)

private def pureToMixedMatrix {R : Type*} [CommRing R] (m l k : ℕ)
    (X : Matrix (SpIdx m) (Fin (l + k)) R) : Matrix (SpIdx m) (Fin l ⊕ Fin k) R :=
  Matrix.of fun a c ↦
    match c with
    | Sum.inl i => (-Matrix.J (Fin m) R *ᵥ fun b ↦ X b (finSumFinEquiv (Sum.inl i))) a
    | Sum.inr j => X a (finSumFinEquiv (Sum.inr j))

private lemma pureToMixed_mixedToPure {R : Type*} [CommRing R] {m l k : ℕ}
    (Z : Matrix (SpIdx m) (Fin l ⊕ Fin k) R) :
    pureToMixedMatrix m l k (mixedToPureMatrix m l k Z) = Z := by
  ext a (i | j)
  · simp only [pureToMixedMatrix, mixedToPureMatrix, Matrix.of_apply,
      Equiv.symm_apply_apply, Matrix.neg_mulVec, J_mulVec_J_mulVec, neg_neg]
  · simp [pureToMixedMatrix, mixedToPureMatrix]

private lemma pureToMixedMatrix_symplectic_mul {R : Type*} [CommRing R] {m l k : ℕ}
    (g : Matrix.symplecticGroup (Fin m) R) (X : Matrix (SpIdx m) (Fin (l + k)) R) :
    pureToMixedMatrix m l k ((g : SpSq R m) * X) =
      Matrix.of fun a c ↦
        Sum.elim
          (fun i ↦ (((g⁻¹ : Matrix.symplecticGroup (Fin m) R) : SpSq R m)ᵀ *ᵥ
              fun b ↦ pureToMixedMatrix m l k X b (Sum.inl i)) a)
          (fun j ↦ ((g : SpSq R m) *ᵥ fun b ↦ pureToMixedMatrix m l k X b (Sum.inr j)) a) c := by
  ext a (i | j)
  · simp only [pureToMixedMatrix, Matrix.of_apply, Sum.elim_inl]
    have hcol : (fun b ↦ ((g : SpSq R m) * X) b (finSumFinEquiv (Sum.inl i))) =
        g.val *ᵥ fun b ↦ X b (finSumFinEquiv (Sum.inl i)) := by
      ext b; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have hcol2 : (fun b ↦ (-Matrix.J (Fin m) R *ᵥ
        fun b' ↦ X b' (finSumFinEquiv (Sum.inl i))) b) =
        -Matrix.J (Fin m) R *ᵥ fun b ↦ X b (finSumFinEquiv (Sum.inl i)) := rfl
    rw [hcol, hcol2, inv_transpose_mulVec_neg_J_mulVec]
  · simp [pureToMixedMatrix, Matrix.mul_apply, Matrix.mulVec, dotProduct]

private def pureToMixedEntryPoly {R : Type*} [CommRing R] (m l k : ℕ) :
    SpIdx m × (Fin l ⊕ Fin k) → MvPolynomial (SpIdx m × Fin (l + k)) R
  | (a, Sum.inl i) =>
    -∑ b : SpIdx m,
      MvPolynomial.C (Matrix.J (Fin m) R a b) * MvPolynomial.X (b, finSumFinEquiv (Sum.inl i))
  | (a, Sum.inr j) => MvPolynomial.X (a, finSumFinEquiv (Sum.inr j))

private lemma eval_pureToMixedEntryPoly {R : Type*} [CommRing R] {m l k : ℕ}
    (X : Matrix (SpIdx m) (Fin (l + k)) R) (p : SpIdx m × (Fin l ⊕ Fin k)) :
    MvPolynomial.eval (fun q ↦ X q.1 q.2) (pureToMixedEntryPoly (R := R) m l k p) =
      pureToMixedMatrix m l k X p.1 p.2 := by
  rcases p with ⟨a, i | j⟩
  · simp [pureToMixedEntryPoly, pureToMixedMatrix, Matrix.mulVec, dotProduct]
  · simp [pureToMixedEntryPoly, pureToMixedMatrix]

private def toMixedUpperIdxAux {l k : ℕ} :
    ∀ (c₁ c₂ : Fin l ⊕ Fin k), finSumFinEquiv c₁ < finSumFinEquiv c₂ →
      (Fin l × Fin k) ⊕ { p : Fin l × Fin l // p.1 < p.2 } ⊕ { q : Fin k × Fin k // q.1 < q.2 }
  | Sum.inl i₁, Sum.inr j₂, _ => Sum.inl (i₁, j₂)
  | Sum.inl i₁, Sum.inl i₂, h =>
    Sum.inr <| Sum.inl ⟨(i₁, i₂), by
      have hlt : i₁.val < i₂.val := by
        simpa [finSumFinEquiv_apply_left] using (Fin.lt_def.mp h)
      exact Fin.mk_lt_mk.mpr hlt⟩
  | Sum.inr j₁, Sum.inr j₂, h =>
    Sum.inr <| Sum.inr ⟨(j₁, j₂), by
      have hlt : l + j₁.val < l + j₂.val := by
        simpa [finSumFinEquiv_apply_right] using (Fin.lt_def.mp h)
      exact Fin.mk_lt_mk.mpr (by omega)⟩
  | Sum.inr j₁, Sum.inl i₂, h =>
    False.elim (by
      have hlt : l + j₁.val < i₂.val := by
        simpa [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left] using (Fin.lt_def.mp h)
      omega)

private def toMixedUpperIdx {l k : ℕ}
    (s : { s : Fin (l + k) × Fin (l + k) // s.1 < s.2 }) :
    (Fin l × Fin k) ⊕ { p : Fin l × Fin l // p.1 < p.2 } ⊕ { q : Fin k × Fin k // q.1 < q.2 } :=
  toMixedUpperIdxAux (finSumFinEquiv.symm s.val.1) (finSumFinEquiv.symm s.val.2)
      (by simpa using s.property)

private lemma mixedToPure_symplecticGram_entry {R : Type*} [CommRing R] {m l k : ℕ}
    (Z : Matrix (SpIdx m) (Fin l ⊕ Fin k) R)
    (s : { s : Fin (l + k) × Fin (l + k) // s.1 < s.2 }) :
    ((mixedToPureMatrix m l k Z)ᵀ * Matrix.J (Fin m) R * mixedToPureMatrix m l k Z)
        s.val.1 s.val.2 =
      Sum.elim
        (fun p : Fin l × Fin k ↦
          dotProduct (fun a ↦ Z a (Sum.inl p.1)) (fun a ↦ Z a (Sum.inr p.2)))
        (Sum.elim
          (fun p : { p : Fin l × Fin l // p.1 < p.2 } ↦
            dotProduct (fun a ↦ Z a (Sum.inl p.val.1))
              (Matrix.J (Fin m) R *ᵥ fun a ↦ Z a (Sum.inl p.val.2)))
          (fun q : { q : Fin k × Fin k // q.1 < q.2 } ↦
            dotProduct (fun a ↦ Z a (Sum.inr q.val.1))
              (Matrix.J (Fin m) R *ᵥ fun a ↦ Z a (Sum.inr q.val.2))))
        (toMixedUpperIdx s) := by
  have hgram : ∀ (X : Matrix (SpIdx m) (Fin (l + k)) R) (u v : Fin (l + k)),
      (Xᵀ * Matrix.J (Fin m) R * X) u v =
        dotProduct (fun a ↦ X a u) (Matrix.J (Fin m) R *ᵥ fun b ↦ X b v) := fun X u v ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hgram]
  rcases s with ⟨⟨s₁, s₂⟩, hs⟩
  obtain ⟨c₁, rfl⟩ := finSumFinEquiv.surjective s₁
  obtain ⟨c₂, rfl⟩ := finSumFinEquiv.surjective s₂
  have hidx : toMixedUpperIdx ⟨(finSumFinEquiv c₁, finSumFinEquiv c₂), hs⟩ =
      toMixedUpperIdxAux c₁ c₂ hs := by simp [toMixedUpperIdx]
  rw [hidx]
  rcases c₁ with i₁ | j₁ <;> rcases c₂ with i₂ | j₂
  · simp only [mixedToPureMatrix, Matrix.of_apply, Equiv.symm_apply_apply, toMixedUpperIdxAux,
      Sum.elim_inr, Sum.elim_inl]
    exact dotProduct_J_mulVec_left_right _ _
  · simp only [mixedToPureMatrix, Matrix.of_apply, Equiv.symm_apply_apply, toMixedUpperIdxAux,
      Sum.elim_inl]
    exact dotProduct_J_mulVec_left_right _ _
  · exfalso
    have hlt : (finSumFinEquiv (Sum.inr j₁ : Fin l ⊕ Fin k)).val <
        (finSumFinEquiv (Sum.inl i₂ : Fin l ⊕ Fin k)).val := hs
    rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
      Fin.val_natAdd, Fin.val_castAdd] at hlt
    omega
  · simp [mixedToPureMatrix, toMixedUpperIdxAux]

private def mixedGeneratorPoly {R : Type*} [CommRing R] (m l k : ℕ) :
    (Fin l × Fin k) ⊕ { p : Fin l × Fin l // p.1 < p.2 } ⊕ { q : Fin k × Fin k // q.1 < q.2 } →
      MvPolynomial (SpIdx m × (Fin l ⊕ Fin k)) R :=
  Sum.elim
    (fun p : Fin l × Fin k ↦
      ∑ a : SpIdx m, MvPolynomial.X (a, Sum.inl p.1) * MvPolynomial.X (a, Sum.inr p.2))
    (Sum.elim
      (fun p : { p : Fin l × Fin l // p.1 < p.2 } ↦
        ∑ a : SpIdx m, ∑ b : SpIdx m,
          MvPolynomial.C (Matrix.J (Fin m) R a b) *
            MvPolynomial.X (a, Sum.inl p.val.1) * MvPolynomial.X (b, Sum.inl p.val.2))
      (fun q : { q : Fin k × Fin k // q.1 < q.2 } ↦
        ∑ a : SpIdx m, ∑ b : SpIdx m,
          MvPolynomial.C (Matrix.J (Fin m) R a b) *
            MvPolynomial.X (a, Sum.inr q.val.1) * MvPolynomial.X (b, Sum.inr q.val.2)))

private lemma dotProduct_inv_transpose_mulVec_symplectic {R : Type*} [CommRing R] {m : ℕ}
    (g : Matrix.symplecticGroup (Fin m) R) (u v : SpVec R m) :
    dotProduct (((g⁻¹ : Matrix.symplecticGroup (Fin m) R) : SpSq R m)ᵀ *ᵥ u)
        ((g : SpSq R m) *ᵥ v) = dotProduct u v := by
  have hinv : (g⁻¹ : Matrix.symplecticGroup (Fin m) R).val * g.val = 1 :=
    congrArg Subtype.val (inv_mul_cancel g)
  calc dotProduct (((g⁻¹ : Matrix.symplecticGroup (Fin m) R).val)ᵀ *ᵥ u) (g.val *ᵥ v)
      = dotProduct (g.val *ᵥ v) (((g⁻¹ : Matrix.symplecticGroup (Fin m) R).val)ᵀ *ᵥ u) :=
          dotProduct_comm _ _
    _ = dotProduct (((g⁻¹ : Matrix.symplecticGroup (Fin m) R).val * g.val) *ᵥ v) u := by
          rw [Matrix.dotProduct_mulVec (g.val *ᵥ v) ((g⁻¹ : Matrix.symplecticGroup (Fin m) R).val)ᵀ,
            ← Matrix.mulVec_transpose, Matrix.transpose_transpose, Matrix.mulVec_mulVec]
    _ = dotProduct u v := by rw [hinv, Matrix.one_mulVec, dotProduct_comm]

/-- **Mixed contragredient–cogredient First Fundamental Theorem for `Sp(2m, K)`**: over any
characteristic-zero field `K`, a function `F` on `Matrix (Fin m ⊕ Fin m) (Fin l ⊕ Fin k) K` is a
polynomial function in the entries of `Z` invariant under the mixed action (acting by
`((g⁻¹ : _) : Matrix _ _ K)ᵀ` on `Sum.inl` columns and by `(g : Matrix _ _ K)` on `Sum.inr`
columns) if and only if `F` is a polynomial in the cross dot products, the strict upper-triangular
contragredient symplectic pairings, and the strict upper-triangular cogredient symplectic
pairings. -/
theorem exists_mvPolynomial_mixedSymplectic_lt_iff {K : Type*} [Field K] [CharZero K]
    (m l k : ℕ) (F : Matrix (Fin m ⊕ Fin m) (Fin l ⊕ Fin k) K → K) :
    (∃ Q : MvPolynomial
        ((Fin l × Fin k) ⊕ { p : Fin l × Fin l // p.1 < p.2 } ⊕
          { q : Fin k × Fin k // q.1 < q.2 }) K,
      ∀ Z : Matrix (Fin m ⊕ Fin m) (Fin l ⊕ Fin k) K,
        F Z = MvPolynomial.eval
          (Sum.elim
            (fun p : Fin l × Fin k ↦
              dotProduct (fun a ↦ Z a (Sum.inl p.1)) (fun a ↦ Z a (Sum.inr p.2)))
            (Sum.elim
              (fun p : { p : Fin l × Fin l // p.1 < p.2 } ↦
                dotProduct (fun a ↦ Z a (Sum.inl p.val.1))
                  (Matrix.J (Fin m) K *ᵥ fun a ↦ Z a (Sum.inl p.val.2)))
              (fun q : { q : Fin k × Fin k // q.1 < q.2 } ↦
                dotProduct (fun a ↦ Z a (Sum.inr q.val.1))
                  (Matrix.J (Fin m) K *ᵥ fun a ↦ Z a (Sum.inr q.val.2))))) Q) ↔
    (∃ P : MvPolynomial ((Fin m ⊕ Fin m) × (Fin l ⊕ Fin k)) K,
      ∀ Z : Matrix (Fin m ⊕ Fin m) (Fin l ⊕ Fin k) K,
        F Z = MvPolynomial.eval (fun p ↦ Z p.1 p.2) P) ∧
    (∀ (g : Matrix.symplecticGroup (Fin m) K)
        (Z : Matrix (Fin m ⊕ Fin m) (Fin l ⊕ Fin k) K),
      F (Matrix.of fun a c ↦
        Sum.elim
          (fun i ↦ (((g⁻¹ : Matrix.symplecticGroup (Fin m) K) :
            Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K)ᵀ *ᵥ
              fun b ↦ Z b (Sum.inl i)) a)
          (fun j ↦ ((g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) *ᵥ
              fun b ↦ Z b (Sum.inr j)) a) c) = F Z) := by
  let mixedEval (Z : Matrix (SpIdx m) (Fin l ⊕ Fin k) K) :=
    Sum.elim
      (fun p : Fin l × Fin k ↦
        dotProduct (fun a ↦ Z a (Sum.inl p.1)) (fun a ↦ Z a (Sum.inr p.2)))
      (Sum.elim
        (fun p : { p : Fin l × Fin l // p.1 < p.2 } ↦
          dotProduct (fun a ↦ Z a (Sum.inl p.val.1))
            (Matrix.J (Fin m) K *ᵥ fun a ↦ Z a (Sum.inl p.val.2)))
        (fun q : { q : Fin k × Fin k // q.1 < q.2 } ↦
          dotProduct (fun a ↦ Z a (Sum.inr q.val.1))
            (Matrix.J (Fin m) K *ᵥ fun a ↦ Z a (Sum.inr q.val.2))))
  constructor
  · rintro ⟨Q, hQ⟩
    have heval_gen (Z : Matrix (SpIdx m) (Fin l ⊕ Fin k) K) :
        MvPolynomial.eval (fun p ↦ Z p.1 p.2)
            (MvPolynomial.aeval (mixedGeneratorPoly (R := K) m l k) Q) =
          MvPolynomial.eval (mixedEval Z) Q := by
      have hcomp : (MvPolynomial.aeval (fun p ↦ Z p.1 p.2)).comp
          (MvPolynomial.aeval (mixedGeneratorPoly (R := K) m l k)) =
          MvPolynomial.aeval (mixedEval Z) := by
        apply MvPolynomial.algHom_ext
        rintro (⟨i, j⟩ | ⟨⟨i₁, i₂⟩, hi⟩ | ⟨⟨j₁, j₂⟩, hj⟩)
        · simp [MvPolynomial.aeval_eq_eval, mixedGeneratorPoly, mixedEval, dotProduct]
        all_goals
          simp only [AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
            MvPolynomial.aeval_eq_eval, mixedGeneratorPoly, mixedEval, Sum.elim_inr, Sum.elim_inl,
            map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, dotProduct,
            Matrix.mulVec, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      simpa [MvPolynomial.aeval_eq_eval] using AlgHom.congr_fun hcomp Q
    refine ⟨⟨MvPolynomial.aeval (mixedGeneratorPoly (R := K) m l k) Q,
      fun Z ↦ (hQ Z).trans (heval_gen Z).symm⟩, fun g Z ↦ ?_⟩
    rw [hQ, hQ]
    refine congrArg (fun f ↦ MvPolynomial.eval f Q) (funext ?_)
    rintro (⟨i, j⟩ | ⟨⟨i₁, i₂⟩, hi⟩ | ⟨⟨j₁, j₂⟩, hj⟩)
    · simp only [Sum.elim_inl, Matrix.of_apply]
      exact dotProduct_inv_transpose_mulVec_symplectic g _ _
    · simp only [Sum.elim_inr, Sum.elim_inl, Matrix.of_apply]
      change dotProduct (((g⁻¹ : Matrix.symplecticGroup (Fin m) K).val)ᵀ *ᵥ fun b ↦ Z b
          (Sum.inl i₁))
          (Matrix.J (Fin m) K *ᵥ
            (((g⁻¹ : Matrix.symplecticGroup (Fin m) K).val)ᵀ *ᵥ fun b ↦ Z b (Sum.inl i₂))) = _
      rw [J_mulVec_symplecticGroup_inv_transpose_mulVec]
      exact dotProduct_inv_transpose_mulVec_symplectic g _ _
    · simp only [Sum.elim_inr, Matrix.of_apply]
      exact dotProduct_J_mulVec_symplectic g _ _
  · rintro ⟨⟨P, hP⟩, hinv⟩
    let F_pure : Matrix (SpIdx m) (Fin (l + k)) K → K := fun X ↦ F (pureToMixedMatrix m l k X)
    have hF_pure_poly : ∃ P₀ : MvPolynomial (SpIdx m × Fin (l + k)) K,
        ∀ X : Matrix (SpIdx m) (Fin (l + k)) K,
          F_pure X = MvPolynomial.eval (fun q ↦ X q.1 q.2) P₀ := by
      refine ⟨MvPolynomial.aeval (pureToMixedEntryPoly (R := K) m l k) P, fun X ↦ ?_⟩
      have hcomp : (MvPolynomial.aeval (fun q ↦ X q.1 q.2)).comp
          (MvPolynomial.aeval (pureToMixedEntryPoly (R := K) m l k)) =
          MvPolynomial.aeval (fun p ↦ pureToMixedMatrix m l k X p.1 p.2) := by
        apply MvPolynomial.algHom_ext; intro p
        simpa [MvPolynomial.aeval_eq_eval] using eval_pureToMixedEntryPoly X p
      rw [show F_pure X = MvPolynomial.eval (fun p ↦ pureToMixedMatrix m l k X p.1 p.2) P from
        hP (pureToMixedMatrix m l k X)]
      simpa [MvPolynomial.aeval_eq_eval] using (AlgHom.congr_fun hcomp P).symm
    have hF_pure_inv : ∀ (g : Matrix.symplecticGroup (Fin m) K)
        (X : Matrix (SpIdx m) (Fin (l + k)) K),
        F_pure ((g : SpSq K m) * X) = F_pure X := fun g X ↦ by
      dsimp only [F_pure]
      rw [pureToMixedMatrix_symplectic_mul]
      exact hinv g (pureToMixedMatrix m l k X)
    obtain ⟨Q₀, hQ₀⟩ :=
      (exists_mvPolynomial_symplecticGram_lt_iff m (l + k) F_pure).mpr ⟨hF_pure_poly, hF_pure_inv⟩
    refine ⟨MvPolynomial.rename toMixedUpperIdx Q₀, fun Z ↦ ?_⟩
    have hFZ : F Z = F_pure (mixedToPureMatrix m l k Z) := by
      dsimp only [F_pure]; rw [pureToMixed_mixedToPure]
    rw [hFZ, hQ₀ (mixedToPureMatrix m l k Z), MvPolynomial.eval_rename]
    exact congrArg (fun f ↦ MvPolynomial.eval f Q₀)
      (funext fun s ↦ mixedToPure_symplecticGram_entry Z s)

end MixedSymplecticFFT

/-! ### 3. Mixed Symplectic Bracket and Multilinear Pairings -/

section MixedSymplecticPairing

/-- The mixed contragredient–cogredient symplectic bracket on `(Fin m ⊕ Fin m) → R`, equal to the
dot product `dotProduct x y` when one slot lies in `Fin l` and the other in `Fin k`, and to the
standard symplectic pairing `dotProduct x (Matrix.J (Fin m) R *ᵥ y)` when both slots lie in `Fin l`
or both lie in `Fin k`. -/
@[expose]
def mixedSymplecticBracket {R : Type*} [CommRing R] (m : ℕ) {l k : ℕ} (s₁ : Fin l ⊕ Fin k)
    (x : (Fin m ⊕ Fin m) → R) (s₂ : Fin l ⊕ Fin k) (y : (Fin m ⊕ Fin m) → R) : R :=
  match s₁, s₂ with
  | Sum.inl _, Sum.inr _ => dotProduct x y
  | Sum.inr _, Sum.inl _ => dotProduct x y
  | Sum.inl _, Sum.inl _ => dotProduct x (Matrix.J (Fin m) R *ᵥ y)
  | Sum.inr _, Sum.inr _ => dotProduct x (Matrix.J (Fin m) R *ᵥ y)

/-- Evaluation of `PaperLib.Matrix.mixedSymplecticBracket` on `(Sum.inl i, Sum.inr j)`. -/
@[simp, grind =]
theorem mixedSymplecticBracket_inl_inr {R : Type*} [CommRing R] (m : ℕ) {l k : ℕ} (i : Fin l)
    (x : (Fin m ⊕ Fin m) → R) (j : Fin k) (y : (Fin m ⊕ Fin m) → R) :
    mixedSymplecticBracket m (Sum.inl i) x (Sum.inr j) y = dotProduct x y := by rfl

/-- Evaluation of `PaperLib.Matrix.mixedSymplecticBracket` on `(Sum.inr j, Sum.inl i)`. -/
@[simp, grind =]
theorem mixedSymplecticBracket_inr_inl {R : Type*} [CommRing R] (m : ℕ) {l k : ℕ} (j : Fin k)
    (x : (Fin m ⊕ Fin m) → R) (i : Fin l) (y : (Fin m ⊕ Fin m) → R) :
    mixedSymplecticBracket m (Sum.inr j) x (Sum.inl i) y = dotProduct x y := by rfl

/-- Evaluation of `PaperLib.Matrix.mixedSymplecticBracket` on `(Sum.inl i₁, Sum.inl i₂)`. -/
@[simp, grind =]
theorem mixedSymplecticBracket_inl_inl {R : Type*} [CommRing R] (m : ℕ) {l k : ℕ} (i₁ : Fin l)
    (x : (Fin m ⊕ Fin m) → R) (i₂ : Fin l) (y : (Fin m ⊕ Fin m) → R) :
    mixedSymplecticBracket m (Sum.inl i₁ : Fin l ⊕ Fin k) x
        (Sum.inl i₂ : Fin l ⊕ Fin k) y =
      dotProduct x (Matrix.J (Fin m) R *ᵥ y) := by rfl

/-- Evaluation of `PaperLib.Matrix.mixedSymplecticBracket` on `(Sum.inr j₁, Sum.inr j₂)`. -/
@[simp, grind =]
theorem mixedSymplecticBracket_inr_inr {R : Type*} [CommRing R] (m : ℕ) {l k : ℕ} (j₁ : Fin k)
    (x : (Fin m ⊕ Fin m) → R) (j₂ : Fin k) (y : (Fin m ⊕ Fin m) → R) :
    mixedSymplecticBracket m (Sum.inr j₁ : Fin l ⊕ Fin k) x
        (Sum.inr j₂ : Fin l ⊕ Fin k) y =
      dotProduct x (Matrix.J (Fin m) R *ᵥ y) := by rfl

private lemma mixedSymplecticBracket_add_left {R : Type*} [CommRing R] (m : ℕ) {l k : ℕ}
    (s₁ s₂ : Fin l ⊕ Fin k) (x₁ x₂ y : SpVec R m) :
    mixedSymplecticBracket m s₁ (x₁ + x₂) s₂ y =
      mixedSymplecticBracket m s₁ x₁ s₂ y + mixedSymplecticBracket m s₁ x₂ s₂ y := by
  rcases s₁ with i₁ | j₁ <;> rcases s₂ with i₂ | j₂ <;> simp [add_dotProduct]

private lemma mixedSymplecticBracket_add_right {R : Type*} [CommRing R] (m : ℕ) {l k : ℕ}
    (s₁ s₂ : Fin l ⊕ Fin k) (x y₁ y₂ : SpVec R m) :
    mixedSymplecticBracket m s₁ x s₂ (y₁ + y₂) =
      mixedSymplecticBracket m s₁ x s₂ y₁ + mixedSymplecticBracket m s₁ x s₂ y₂ := by
  rcases s₁ with i₁ | j₁ <;> rcases s₂ with i₂ | j₂ <;>
    simp only [mixedSymplecticBracket_inl_inl, mixedSymplecticBracket_inl_inr,
      mixedSymplecticBracket_inr_inl, mixedSymplecticBracket_inr_inr,
      Matrix.mulVec_add, dotProduct_add]

private lemma mixedSymplecticBracket_smul_left {R : Type*} [CommRing R] (m : ℕ) {l k : ℕ}
    (s₁ s₂ : Fin l ⊕ Fin k) (c : R) (x y : SpVec R m) :
    mixedSymplecticBracket m s₁ (c • x) s₂ y = c * mixedSymplecticBracket m s₁ x s₂ y := by
  rcases s₁ with i₁ | j₁ <;> rcases s₂ with i₂ | j₂ <;> simp [smul_dotProduct, smul_eq_mul]

private lemma mixedSymplecticBracket_smul_right {R : Type*} [CommRing R] (m : ℕ) {l k : ℕ}
    (s₁ s₂ : Fin l ⊕ Fin k) (c : R) (x y : SpVec R m) :
    mixedSymplecticBracket m s₁ x s₂ (c • y) = c * mixedSymplecticBracket m s₁ x s₂ y := by
  rcases s₁ with i₁ | j₁ <;> rcases s₂ with i₂ | j₂ <;>
    simp only [mixedSymplecticBracket_inl_inl, mixedSymplecticBracket_inl_inr,
      mixedSymplecticBracket_inr_inl, mixedSymplecticBracket_inr_inr,
      Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

/-- Mixed contragredient–cogredient complete-pairing multilinear functional on
`Fin l ⊕ Fin k → (Fin m ⊕ Fin m) → R` indexed by `(p : ℕ)`, `h : 2 * p = l + k`, and
`σ : Equiv.Perm (Fin (2 * p))`. -/
def mixedSymplecticPairingMultilinear (R : Type*) [CommRing R] (m l k p : ℕ) (h : 2 * p = l + k)
    (σ : Equiv.Perm (Fin (2 * p))) :
    MultilinearMap (RingHom.id R) (fun _ : Fin l ⊕ Fin k ↦ (Fin m ⊕ Fin m) → R) R :=
  ({ toFun := fun v : Fin (2 * p) → SpVec R m ↦
       ∏ r : Fin p,
         mixedSymplecticBracket m
           ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.val, by omega⟩))
           (v (σ ⟨2 * r.val, by omega⟩))
           ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.val + 1, by omega⟩))
           (v (σ ⟨2 * r.val + 1, by omega⟩))
     map_update_add' := fun {_} v i x y ↦ by
       let B : Fin p → SpVec R m → SpVec R m → R := fun r u w ↦
         mixedSymplecticBracket m
           ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.val, by omega⟩)) u
           ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.val + 1, by omega⟩)) w
       change (∏ r : Fin p, B r _ _) = (∏ r : Fin p, B r _ _) + (∏ r : Fin p, B r _ _)
       rw [prod_pair_update B, prod_pair_update B, prod_pair_update B]
       split_ifs <;>
         simp only [B, mixedSymplecticBracket_add_left, mixedSymplecticBracket_add_right] <;> ring
     map_update_smul' := fun {_} v i c x ↦ by
       let B : Fin p → SpVec R m → SpVec R m → R := fun r u w ↦
         mixedSymplecticBracket m
           ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.val, by omega⟩)) u
           ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.val + 1, by omega⟩)) w
       change (∏ r : Fin p, B r _ _) = c • (∏ r : Fin p, B r _ _)
       rw [prod_pair_update B, prod_pair_update B]
       split_ifs <;>
         simp only [B, mixedSymplecticBracket_smul_left, mixedSymplecticBracket_smul_right,
           smul_eq_mul] <;> ring } :
    MultilinearMap (RingHom.id R) (fun _ : Fin (2 * p) ↦ SpVec R m) R).domDomCongr
      ((finCongr h).trans finSumFinEquiv.symm)

/-- Evaluation formula for `PaperLib.Matrix.mixedSymplecticPairingMultilinear`. -/
@[simp, grind =]
theorem mixedSymplecticPairingMultilinear_apply {R : Type*} [CommRing R] (m l k p : ℕ)
    (h : 2 * p = l + k) (σ : Equiv.Perm (Fin (2 * p)))
    (z : Fin l ⊕ Fin k → (Fin m ⊕ Fin m) → R) :
    mixedSymplecticPairingMultilinear R m l k p h σ z =
      ∏ r : Fin p,
        mixedSymplecticBracket m
          ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.val, by omega⟩))
          (z ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.val, by omega⟩)))
          ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.val + 1, by omega⟩))
          (z ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.val + 1, by omega⟩))) := by rfl

/-- The set of mixed contragredient–cogredient complete-pairing multilinear forms on
`Fin l ⊕ Fin k → (Fin m ⊕ Fin m) → R`. -/
@[expose]
def mixedSymplecticPairingSet (R : Type*) [CommRing R] (m l k : ℕ) :
    Set (MultilinearMap (RingHom.id R) (fun _ : Fin l ⊕ Fin k ↦ (Fin m ⊕ Fin m) → R) R) :=
  { T | ∃ (p : ℕ) (h : 2 * p = l + k) (σ : Equiv.Perm (Fin (2 * p))),
    T = mixedSymplecticPairingMultilinear R m l k p h σ }

/-- Every `PaperLib.Matrix.mixedSymplecticPairingMultilinear` belongs to
`PaperLib.Matrix.mixedSymplecticPairingSet`. -/
@[simp]
theorem mixedSymplecticPairingMultilinear_mem_mixedSymplecticPairingSet {R : Type*} [CommRing R]
    (m l k p : ℕ) (h : 2 * p = l + k) (σ : Equiv.Perm (Fin (2 * p))) :
    mixedSymplecticPairingMultilinear R m l k p h σ ∈ mixedSymplecticPairingSet R m l k :=
  ⟨p, h, σ, rfl⟩

/-- Characterization of membership in `PaperLib.Matrix.mixedSymplecticPairingSet` by pointwise
evaluation. -/
theorem mem_mixedSymplecticPairingSet_iff {R : Type*} [CommRing R] (m l k : ℕ)
    (T : MultilinearMap (RingHom.id R) (fun _ : Fin l ⊕ Fin k ↦ (Fin m ⊕ Fin m) → R) R) :
    T ∈ mixedSymplecticPairingSet R m l k ↔
      ∃ (p : ℕ) (h : 2 * p = l + k) (σ : Equiv.Perm (Fin (2 * p))),
        ∀ z : Fin l ⊕ Fin k → (Fin m ⊕ Fin m) → R,
          T z = ∏ r : Fin p,
            mixedSymplecticBracket m
              ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.val, by omega⟩))
              (z ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.val, by omega⟩)))
              ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.val + 1, by omega⟩))
              (z ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.val + 1, by omega⟩))) :=
  ⟨fun ⟨p, h, σ, hT⟩ ↦ ⟨p, h, σ, fun z ↦ by rw [hT]; rfl⟩,
    fun ⟨p, h, σ, hz⟩ ↦ ⟨p, h, σ, MultilinearMap.ext hz⟩⟩

/-- Invariance of `PaperLib.Matrix.mixedSymplecticBracket` under the mixed contragredient–cogredient
action of `Matrix.symplecticGroup (Fin m) R`. -/
theorem mixedSymplecticBracket_mixedSymplectic_invariant {R : Type*} [CommRing R] (m : ℕ)
    {l k : ℕ} (g : Matrix.symplecticGroup (Fin m) R) (s₁ s₂ : Fin l ⊕ Fin k)
    (z : Fin l ⊕ Fin k → (Fin m ⊕ Fin m) → R) :
    mixedSymplecticBracket m s₁
        (Sum.elim
          (fun i ↦ ((g⁻¹ : Matrix.symplecticGroup (Fin m) R) :
            Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R)ᵀ *ᵥ z (Sum.inl i))
          (fun j ↦ (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) *ᵥ z (Sum.inr j)) s₁)
        s₂
        (Sum.elim
          (fun i ↦ ((g⁻¹ : Matrix.symplecticGroup (Fin m) R) :
            Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R)ᵀ *ᵥ z (Sum.inl i))
          (fun j ↦ (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) *ᵥ z (Sum.inr j)) s₂) =
      mixedSymplecticBracket m s₁ (z s₁) s₂ (z s₂) := by
  rcases s₁ with i₁ | j₁ <;> rcases s₂ with i₂ | j₂
  · simp only [mixedSymplecticBracket_inl_inl, Sum.elim_inl]
    rw [J_mulVec_symplecticGroup_inv_transpose_mulVec]
    exact dotProduct_inv_transpose_mulVec_symplectic g _ _
  · simp only [mixedSymplecticBracket_inl_inr, Sum.elim_inl, Sum.elim_inr]
    exact dotProduct_inv_transpose_mulVec_symplectic g _ _
  · simp only [mixedSymplecticBracket_inr_inl, Sum.elim_inr, Sum.elim_inl]
    rw [dotProduct_comm, dotProduct_inv_transpose_mulVec_symplectic, dotProduct_comm]
  · simp only [mixedSymplecticBracket_inr_inr, Sum.elim_inr]
    exact dotProduct_J_mulVec_symplectic g _ _

/-- Every `PaperLib.Matrix.mixedSymplecticPairingMultilinear` is invariant under the mixed
contragredient–cogredient action of `Matrix.symplecticGroup (Fin m) R`. -/
theorem mixedSymplecticPairingMultilinear_mixedSymplectic_invariant {R : Type*} [CommRing R]
    (m l k p : ℕ) (h : 2 * p = l + k) (σ : Equiv.Perm (Fin (2 * p)))
    (g : Matrix.symplecticGroup (Fin m) R) (z : Fin l ⊕ Fin k → (Fin m ⊕ Fin m) → R) :
    mixedSymplecticPairingMultilinear R m l k p h σ
        (Sum.elim
          (fun i ↦ ((g⁻¹ : Matrix.symplecticGroup (Fin m) R) :
            Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R)ᵀ *ᵥ z (Sum.inl i))
          (fun j ↦ (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) *ᵥ z (Sum.inr j))) =
      mixedSymplecticPairingMultilinear R m l k p h σ z := by
  simp only [mixedSymplecticPairingMultilinear_apply]
  exact Finset.prod_congr rfl fun _ _ ↦ mixedSymplecticBracket_mixedSymplectic_invariant m g _ _ z

/-- When `l + k` is odd, `PaperLib.Matrix.mixedSymplecticPairingSet R m l k` is empty. -/
theorem mixedSymplecticPairingSet_eq_empty_of_odd (R : Type*) [CommRing R] {m l k : ℕ}
    (hodd : Odd (l + k)) :
    mixedSymplecticPairingSet R m l k = ∅ := by
  ext T
  simp only [mixedSymplecticPairingSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨p, hp, -⟩; obtain ⟨r, hr⟩ := hodd; omega

/-- **Odd-degree vanishing for mixed symplectic invariants**: over any characteristic-zero
commutative ring `R` without zero divisors, when `Odd (l + k)`, every multilinear form on
`Fin l ⊕ Fin k → (Fin m ⊕ Fin m) → R` invariant under the mixed contragredient–cogredient action of
`Matrix.symplecticGroup (Fin m) R` vanishes identically. -/
theorem multilinearMap_eq_zero_of_odd_of_mixedSymplectic_invariant
    {R : Type*} [CommRing R] [NoZeroDivisors R] [CharZero R] {m l k : ℕ} (hodd : Odd (l + k))
    (T : MultilinearMap (RingHom.id R) (fun _ : Fin l ⊕ Fin k ↦ (Fin m ⊕ Fin m) → R) R)
    (hinv : ∀ (g : Matrix.symplecticGroup (Fin m) R) (z : Fin l ⊕ Fin k → (Fin m ⊕ Fin m) → R),
      T (Sum.elim
        (fun i ↦ ((g⁻¹ : Matrix.symplecticGroup (Fin m) R) :
          Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R)ᵀ *ᵥ z (Sum.inl i))
        (fun j ↦ (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) *ᵥ z (Sum.inr j))) = T z) :
    T = 0 := by
  ext z
  have hneg_inv : (negOneSymplectic R m)⁻¹ = negOneSymplectic R m := by
    apply inv_eq_of_mul_eq_one_right; ext a b; simp [negOneSymplectic]
  have h1 := hinv (negOneSymplectic R m) z
  have hvec : Sum.elim
      (fun i : Fin l ↦ (((negOneSymplectic R m)⁻¹ : Matrix.symplecticGroup (Fin m) R) :
        SpSq R m)ᵀ *ᵥ z (Sum.inl i))
      (fun j : Fin k ↦ (negOneSymplectic R m : SpSq R m) *ᵥ z (Sum.inr j)) =
      fun s : Fin l ⊕ Fin k ↦ (-1 : R) • z s := by
    rw [hneg_inv]
    ext (i | j) a <;> simp [negOneSymplectic, Matrix.neg_mulVec, Matrix.one_mulVec]
  rw [hvec, MultilinearMap.map_smul_univ, RingHom.id_apply, Finset.prod_const, Finset.card_univ,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hodd.neg_one_pow, neg_one_smul] at h1
  have h2 : (2 : R) * T z = 0 := by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp h1.symm
  rw [zero_apply]
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private def twistLin {R : Type*} [CommRing R] (m l k : ℕ) :
    Fin l ⊕ Fin k → (SpVec R m →ₗ[R] SpVec R m)
  | Sum.inl _ => Matrix.mulVecLin (Matrix.J (Fin m) R)
  | Sum.inr _ => LinearMap.id

private def invTwistLin {R : Type*} [CommRing R] (m l k : ℕ) :
    Fin l ⊕ Fin k → (SpVec R m →ₗ[R] SpVec R m)
  | Sum.inl _ => Matrix.mulVecLin (-Matrix.J (Fin m) R)
  | Sum.inr _ => LinearMap.id

private lemma invTwistLin_twistLin {R : Type*} [CommRing R] {m l k : ℕ} (s : Fin l ⊕ Fin k)
    (x : SpVec R m) : invTwistLin m l k s (twistLin m l k s x) = x := by
  rcases s with _ | _
  · simp [invTwistLin, twistLin, Matrix.J_squared, Matrix.neg_mulVec]
  · rfl

private def mixedPairSign {R : Type*} [Ring R] {l k : ℕ} : Fin l ⊕ Fin k → Fin l ⊕ Fin k → R
  | Sum.inr _, Sum.inl _ => -1
  | _, _ => 1

private lemma dotProduct_twistLin_J_mulVec {R : Type*} [CommRing R] {m l k : ℕ}
    (s₁ s₂ : Fin l ⊕ Fin k) (x y : SpVec R m) :
    dotProduct (twistLin m l k s₁ x) (Matrix.J (Fin m) R *ᵥ twistLin m l k s₂ y) =
      mixedPairSign (R := R) s₁ s₂ * mixedSymplecticBracket m s₁ x s₂ y := by
  rcases s₁ with _ | _ <;> rcases s₂ with _ | _
  · simpa [twistLin, mixedPairSign] using dotProduct_J_mulVec_left_right x (Matrix.J (Fin m) R *ᵥ y)
  · simpa [twistLin, mixedPairSign] using dotProduct_J_mulVec_left_right x y
  · simp [twistLin, mixedPairSign, Matrix.J_squared, Matrix.neg_mulVec]
  · simp [twistLin, mixedPairSign]

/-- **Mixed contragredient–cogredient multilinear pairing theorem for `Sp(2m, K)`**: over any
characteristic-zero field `K`, for all `m l k : ℕ`, a multilinear form `T` on
`Fin l ⊕ Fin k → (Fin m ⊕ Fin m) → K` belongs to
`Submodule.span K (PaperLib.Matrix.mixedSymplecticPairingSet K m l k)` if and only if `T` is
invariant under the mixed contragredient–cogredient action of `Matrix.symplecticGroup (Fin m) K`. -/
theorem multilinearMap_mem_span_mixedSymplecticPairingSet_iff
    {K : Type*} [Field K] [CharZero K] (m l k : ℕ)
    (T : MultilinearMap (RingHom.id K) (fun _ : Fin l ⊕ Fin k ↦ (Fin m ⊕ Fin m) → K) K) :
    T ∈ Submodule.span K (mixedSymplecticPairingSet K m l k) ↔
      ∀ (g : Matrix.symplecticGroup (Fin m) K) (z : Fin l ⊕ Fin k → (Fin m ⊕ Fin m) → K),
        T (Sum.elim
          (fun i ↦ ((g⁻¹ : Matrix.symplecticGroup (Fin m) K) :
            Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K)ᵀ *ᵥ z (Sum.inl i))
          (fun j ↦ (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) *ᵥ z (Sum.inr j))) = T z := by
  classical
  constructor
  · intro hT g z
    refine Submodule.span_induction
      (fun _ ⟨p, h, σ, hM⟩ ↦ hM ▸ mixedSymplecticPairingMultilinear_mixedSymplectic_invariant
        m l k p h σ g z)
      (by simp) (fun _ _ _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ _ hx ↦ by simp [hx]) hT
  · intro hinv
    by_cases hodd : Odd (l + k)
    · rw [multilinearMap_eq_zero_of_odd_of_mixedSymplectic_invariant hodd T hinv]
      exact zero_mem _
    · obtain ⟨p, hp⟩ := Nat.not_odd_iff_even.mp hodd
      have h2p : 2 * p = l + k := by omega
      let e : Fin (2 * p) ≃ Fin l ⊕ Fin k := (finCongr h2p).trans finSumFinEquiv.symm
      let T_pure : MultilinearMap (RingHom.id K) (fun _ : Fin (2 * p) ↦ SpVec K m) K :=
        (T.compLinearMap (invTwistLin m l k)).domDomCongr e.symm
      have hT_pure_inv : ∀ (g : Matrix.symplecticGroup (Fin m) K) (v : Fin (2 * p) → SpVec K m),
          T_pure (fun r ↦ (g : SpSq K m) *ᵥ v r) = T_pure v := fun g v ↦ by
        simp only [T_pure, MultilinearMap.domDomCongr_apply, MultilinearMap.compLinearMap_apply]
        have harg : (fun s : Fin l ⊕ Fin k ↦
            invTwistLin m l k s ((g : SpSq K m) *ᵥ v (e.symm s))) =
            Sum.elim
              (fun i ↦ ((g⁻¹ : Matrix.symplecticGroup (Fin m) K) : SpSq K m)ᵀ *ᵥ
                  invTwistLin m l k (Sum.inl i) (v (e.symm (Sum.inl i))))
              (fun j ↦ (g : SpSq K m) *ᵥ
                  invTwistLin m l k (Sum.inr j) (v (e.symm (Sum.inr j)))) := by
          ext (i | j) a
          · simp only [invTwistLin, Matrix.mulVecLin_apply, Sum.elim_inl]
            exact (congrFun (inv_transpose_mulVec_neg_J_mulVec g (v (e.symm (Sum.inl i)))) a).symm
          · rfl
        rw [harg]; exact hinv g (fun s ↦ invTwistLin m l k s (v (e.symm s)))
      have hT_pure_mem :
          T_pure ∈ Submodule.span K (Set.range (symplecticPairingMultilinear K m p)) :=
        (multilinearMap_mem_span_symplecticPairingMultilinear_iff m p T_pure).mpr hT_pure_inv
      let pull (M : MultilinearMap (RingHom.id K) (fun _ : Fin (2 * p) ↦ SpVec K m) K) :
          MultilinearMap (RingHom.id K) (fun _ : Fin l ⊕ Fin k ↦ SpVec K m) K :=
        (M.domDomCongr e).compLinearMap (twistLin m l k)
      rw [show T = pull T_pure by
        ext z
        simp only [pull, T_pure, MultilinearMap.compLinearMap_apply,
          MultilinearMap.domDomCongr_apply]
        congr 1; ext s; simp [invTwistLin_twistLin]]
      refine Submodule.span_induction ?_
        (by rw [show pull 0 = 0 by ext; simp [pull]]; exact zero_mem _)
        (fun x y _ _ hx hy ↦ by
          rw [show pull (x + y) = pull x + pull y by ext; simp [pull]]; exact add_mem hx hy)
        (fun c x _ hx ↦ by
          rw [show pull (c • x) = c • pull x by ext; simp [pull]]
          exact Submodule.smul_mem _ c hx) hT_pure_mem
      rintro _ ⟨σ, rfl⟩
      let sgn : K :=
        ∏ r : Fin p, mixedPairSign (e (σ ⟨2 * r.val, by omega⟩)) (e (σ ⟨2 * r.val + 1, by omega⟩))
      rw [show pull (symplecticPairingMultilinear K m p σ) =
          sgn • mixedSymplecticPairingMultilinear K m l k p h2p σ by
        ext z
        simp only [pull, MultilinearMap.compLinearMap_apply, MultilinearMap.domDomCongr_apply,
          symplecticPairingMultilinear_apply, smul_apply, smul_eq_mul,
          mixedSymplecticPairingMultilinear_apply]
        simp_rw [dotProduct_twistLin_J_mulVec, Finset.prod_mul_distrib, sgn]; rfl]
      exact Submodule.smul_mem _ sgn (Submodule.subset_span ⟨p, h2p, σ, rfl⟩)

end MixedSymplecticPairing

end PaperLib.Matrix

/-! ### 4. Real Specializations (`Sp(2m, ℝ)`) and Sharpness Witness -/

namespace Matrix

section RealSymplecticPairing

/-- Complete symplectic-pairing `(2 * k)`-multilinear functional on `(Fin m ⊕ Fin m) → ℝ`
associated to a permutation `σ : Equiv.Perm (Fin (2 * k))`, sending `v` to
`∏ r : Fin k, dotProduct (v (σ (2 * r))) (Matrix.J (Fin m) ℝ *ᵥ v (σ (2 * r + 1)))`. -/
@[expose]
def symplecticPairingMultilinear (m k : ℕ) (σ : Equiv.Perm (Fin (2 * k))) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin (2 * k) ↦ (Fin m ⊕ Fin m) → ℝ) ℝ :=
  PaperLib.Matrix.symplecticPairingMultilinear ℝ m k σ

/-- Definitional expansion of `Matrix.symplecticPairingMultilinear`. -/
theorem symplecticPairingMultilinear_def (m k : ℕ) (σ : Equiv.Perm (Fin (2 * k)))
    (v : Fin (2 * k) → (Fin m ⊕ Fin m) → ℝ) :
    symplecticPairingMultilinear m k σ v =
      ∏ r : Fin k, dotProduct (v (σ ⟨2 * r.val, by omega⟩))
        (Matrix.J (Fin m) ℝ *ᵥ v (σ ⟨2 * r.val + 1, by omega⟩)) :=
  PaperLib.Matrix.symplecticPairingMultilinear_apply m k σ v

/-- Evaluation formula for `Matrix.symplecticPairingMultilinear`. -/
@[simp, grind =]
theorem symplecticPairingMultilinear_apply (m k : ℕ) (σ : Equiv.Perm (Fin (2 * k)))
    (v : Fin (2 * k) → (Fin m ⊕ Fin m) → ℝ) :
    symplecticPairingMultilinear m k σ v =
      ∏ r : Fin k, dotProduct (v (σ ⟨2 * r.val, by omega⟩))
        (Matrix.J (Fin m) ℝ *ᵥ v (σ ⟨2 * r.val + 1, by omega⟩)) :=
  PaperLib.Matrix.symplecticPairingMultilinear_apply m k σ v

/-- The set of complete symplectic-pairing generators in
`MultilinearMap (RingHom.id ℝ) (fun _ : Fin d ↦ (Fin m ⊕ Fin m) → ℝ) ℝ` for arbitrary degree `d`. -/
@[expose]
def evenSymplecticPairingSet (m d : ℕ) :
    Set (MultilinearMap (RingHom.id ℝ) (fun _ : Fin d ↦ (Fin m ⊕ Fin m) → ℝ) ℝ) :=
  PaperLib.Matrix.evenSymplecticPairingSet ℝ m d

/-- Definitional expansion of `Matrix.evenSymplecticPairingSet`. -/
theorem evenSymplecticPairingSet_def (m d : ℕ) :
    evenSymplecticPairingSet m d =
      { T | ∃ (k : ℕ) (h : 2 * k = d) (σ : Equiv.Perm (Fin (2 * k))),
        T = (symplecticPairingMultilinear m k σ).domDomCongr (finCongr h) } := by rfl

/-- Every complete symplectic-pairing multilinear functional is `Sp(2m, ℝ)`-invariant. -/
theorem symplecticPairingMultilinear_symplecticGroup_invariant (m k : ℕ)
    (σ : Equiv.Perm (Fin (2 * k))) (g : Matrix.symplecticGroup (Fin m) ℝ)
    (v : Fin (2 * k) → (Fin m ⊕ Fin m) → ℝ) :
    symplecticPairingMultilinear m k σ
        (fun i ↦ (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *ᵥ v i) =
      symplecticPairingMultilinear m k σ v :=
  PaperLib.Matrix.symplecticPairingMultilinear_symplecticGroup_invariant m k σ g v

/-- When `d` is odd, `Matrix.evenSymplecticPairingSet m d` is empty. -/
theorem evenSymplecticPairingSet_eq_empty_of_odd {m d : ℕ} (hd : Odd d) :
    evenSymplecticPairingSet m d = ∅ :=
  PaperLib.Matrix.evenSymplecticPairingSet_eq_empty_of_odd ℝ hd

/-- **Multilinear pairing theorem for `Sp(2m, ℝ)`**: a `(2 * k)`-multilinear form on
`(Fin m ⊕ Fin m) → ℝ` lies in the `ℝ`-linear span of the complete symplectic-pairing functionals
`symplecticPairingMultilinear m k σ` if and only if it is invariant under the diagonal action of
`Matrix.symplecticGroup (Fin m) ℝ`. -/
theorem multilinearMap_mem_span_symplecticPairingMultilinear_iff (m k : ℕ)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin (2 * k) ↦ (Fin m ⊕ Fin m) → ℝ) ℝ) :
    T ∈ Submodule.span ℝ (Set.range (symplecticPairingMultilinear m k)) ↔
      ∀ (g : Matrix.symplecticGroup (Fin m) ℝ) (v : Fin (2 * k) → (Fin m ⊕ Fin m) → ℝ),
        T (fun i ↦ (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *ᵥ v i) = T v :=
  PaperLib.Matrix.multilinearMap_mem_span_symplecticPairingMultilinear_iff m k T

/-- **Arbitrary-degree pure cogredient multilinear pairing theorem for `Sp(2m, ℝ)`**: for all
`m d : ℕ`, a `d`-multilinear form on `(Fin m ⊕ Fin m) → ℝ` lies in the `ℝ`-linear span of
`Matrix.evenSymplecticPairingSet m d` if and only if it is invariant under the diagonal action of
`Matrix.symplecticGroup (Fin m) ℝ`. -/
theorem multilinearMap_mem_span_evenSymplecticPairingSet_iff (m d : ℕ)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin d ↦ (Fin m ⊕ Fin m) → ℝ) ℝ) :
    T ∈ Submodule.span ℝ (evenSymplecticPairingSet m d) ↔
      ∀ (g : Matrix.symplecticGroup (Fin m) ℝ) (v : Fin d → (Fin m ⊕ Fin m) → ℝ),
        T (fun i ↦ (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *ᵥ v i) = T v :=
  PaperLib.Matrix.multilinearMap_mem_span_evenSymplecticPairingSet_iff m d T

/-- Left multiplication by `Matrix.J (Fin m) ℝ` intertwines the contragredient action
`u ↦ ((g⁻¹ : Matrix.symplecticGroup (Fin m) ℝ) : Matrix _ _ ℝ)ᵀ *ᵥ u` with the cogredient
action `w ↦ (g : Matrix _ _ ℝ) *ᵥ w`. -/
theorem J_mulVec_symplecticGroup_inv_transpose_mulVec {m : ℕ}
    (g : Matrix.symplecticGroup (Fin m) ℝ) (u : (Fin m ⊕ Fin m) → ℝ) :
    Matrix.J (Fin m) ℝ *ᵥ
        (((g⁻¹ : Matrix.symplecticGroup (Fin m) ℝ) :
          Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)ᵀ *ᵥ u) =
      (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *ᵥ (Matrix.J (Fin m) ℝ *ᵥ u) :=
  PaperLib.Matrix.J_mulVec_symplecticGroup_inv_transpose_mulVec g u

/-- Explicit formula for the contragredient symplectic action in terms of the cogredient action
conjugated by `Matrix.J (Fin m) ℝ`. -/
theorem symplecticGroup_inv_transpose_mulVec {m : ℕ}
    (g : Matrix.symplecticGroup (Fin m) ℝ) (u : (Fin m ⊕ Fin m) → ℝ) :
    ((g⁻¹ : Matrix.symplecticGroup (Fin m) ℝ) :
        Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)ᵀ *ᵥ u =
      -Matrix.J (Fin m) ℝ *ᵥ
        ((g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *ᵥ (Matrix.J (Fin m) ℝ *ᵥ u)) :=
  PaperLib.Matrix.symplecticGroup_inv_transpose_mulVec g u

/-- **Mixed contragredient–cogredient First Fundamental Theorem for `Sp(2m, ℝ)`**:
a real-valued function `F` on `Matrix (Fin m ⊕ Fin m) (Fin l ⊕ Fin k) ℝ` is a polynomial function
in the entries of `Z` invariant under the mixed action (acting by `((g⁻¹ : _) : Matrix _ _ ℝ)ᵀ` on
`Sum.inl` columns and by `(g : Matrix _ _ ℝ)` on `Sum.inr` columns) if and only if `F` is a
polynomial in the cross Euclidean dot products `Z_col(inl i) ⬝ᵥ Z_col(inr j)`, the strict
upper-triangular contragredient symplectic pairings `Z_col(inl i₁) ⬝ᵥ (J *ᵥ Z_col(inl i₂))`
(`i₁ < i₂`), and the strict upper-triangular cogredient symplectic pairings
`Z_col(inr j₁) ⬝ᵥ (J *ᵥ Z_col(inr j₂))` (`j₁ < j₂`). -/
theorem exists_mvPolynomial_mixedSymplectic_lt_iff (m l k : ℕ)
    (F : Matrix (Fin m ⊕ Fin m) (Fin l ⊕ Fin k) ℝ → ℝ) :
    (∃ Q : MvPolynomial
        ((Fin l × Fin k) ⊕ { p : Fin l × Fin l // p.1 < p.2 } ⊕
          { q : Fin k × Fin k // q.1 < q.2 }) ℝ,
      ∀ Z : Matrix (Fin m ⊕ Fin m) (Fin l ⊕ Fin k) ℝ,
        F Z = MvPolynomial.eval
          (Sum.elim
            (fun p : Fin l × Fin k ↦
              dotProduct (fun a ↦ Z a (Sum.inl p.1)) (fun a ↦ Z a (Sum.inr p.2)))
            (Sum.elim
              (fun p : { p : Fin l × Fin l // p.1 < p.2 } ↦
                dotProduct (fun a ↦ Z a (Sum.inl p.val.1))
                  (Matrix.J (Fin m) ℝ *ᵥ fun a ↦ Z a (Sum.inl p.val.2)))
              (fun q : { q : Fin k × Fin k // q.1 < q.2 } ↦
                dotProduct (fun a ↦ Z a (Sum.inr q.val.1))
                  (Matrix.J (Fin m) ℝ *ᵥ fun a ↦ Z a (Sum.inr q.val.2))))) Q) ↔
    (∃ P : MvPolynomial ((Fin m ⊕ Fin m) × (Fin l ⊕ Fin k)) ℝ,
      ∀ Z : Matrix (Fin m ⊕ Fin m) (Fin l ⊕ Fin k) ℝ,
        F Z = MvPolynomial.eval (fun p ↦ Z p.1 p.2) P) ∧
    (∀ (g : Matrix.symplecticGroup (Fin m) ℝ)
        (Z : Matrix (Fin m ⊕ Fin m) (Fin l ⊕ Fin k) ℝ),
      F (Matrix.of fun a c ↦
        Sum.elim
          (fun i ↦ (((g⁻¹ : Matrix.symplecticGroup (Fin m) ℝ) :
            Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)ᵀ *ᵥ
              fun b ↦ Z b (Sum.inl i)) a)
          (fun j ↦ ((g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *ᵥ
              fun b ↦ Z b (Sum.inr j)) a) c) = F Z) :=
  PaperLib.Matrix.exists_mvPolynomial_mixedSymplectic_lt_iff m l k F

/-- The mixed contragredient–cogredient symplectic bracket on `(Fin m ⊕ Fin m) → ℝ`, equal to the
Euclidean dot product `dotProduct x y` when one slot lies in `Fin l` and the other in `Fin k`, and
to the standard symplectic pairing `dotProduct x (Matrix.J (Fin m) ℝ *ᵥ y)` when both slots lie in
`Fin l` or both lie in `Fin k`. -/
@[expose]
def mixedSymplecticBracket (m : ℕ) {l k : ℕ} (s₁ : Fin l ⊕ Fin k)
    (x : (Fin m ⊕ Fin m) → ℝ) (s₂ : Fin l ⊕ Fin k) (y : (Fin m ⊕ Fin m) → ℝ) : ℝ :=
  PaperLib.Matrix.mixedSymplecticBracket m s₁ x s₂ y

/-- Definitional expansion of `Matrix.mixedSymplecticBracket`. -/
theorem mixedSymplecticBracket_def (m : ℕ) {l k : ℕ} (s₁ : Fin l ⊕ Fin k)
    (x : (Fin m ⊕ Fin m) → ℝ) (s₂ : Fin l ⊕ Fin k) (y : (Fin m ⊕ Fin m) → ℝ) :
    mixedSymplecticBracket m s₁ x s₂ y =
      match s₁, s₂ with
      | Sum.inl _, Sum.inr _ => dotProduct x y
      | Sum.inr _, Sum.inl _ => dotProduct x y
      | Sum.inl _, Sum.inl _ => dotProduct x (Matrix.J (Fin m) ℝ *ᵥ y)
      | Sum.inr _, Sum.inr _ => dotProduct x (Matrix.J (Fin m) ℝ *ᵥ y) := by rfl

/-- Evaluation of `Matrix.mixedSymplecticBracket` on `(Sum.inl i, Sum.inr j)`. -/
@[simp, grind =]
theorem mixedSymplecticBracket_inl_inr (m : ℕ) {l k : ℕ} (i : Fin l)
    (x : (Fin m ⊕ Fin m) → ℝ) (j : Fin k) (y : (Fin m ⊕ Fin m) → ℝ) :
    mixedSymplecticBracket m (Sum.inl i) x (Sum.inr j) y = dotProduct x y := by rfl

/-- Evaluation of `Matrix.mixedSymplecticBracket` on `(Sum.inr j, Sum.inl i)`. -/
@[simp, grind =]
theorem mixedSymplecticBracket_inr_inl (m : ℕ) {l k : ℕ} (j : Fin k)
    (x : (Fin m ⊕ Fin m) → ℝ) (i : Fin l) (y : (Fin m ⊕ Fin m) → ℝ) :
    mixedSymplecticBracket m (Sum.inr j) x (Sum.inl i) y = dotProduct x y := by rfl

/-- Evaluation of `Matrix.mixedSymplecticBracket` on `(Sum.inl i₁, Sum.inl i₂)`. -/
@[simp, grind =]
theorem mixedSymplecticBracket_inl_inl (m : ℕ) {l k : ℕ} (i₁ : Fin l)
    (x : (Fin m ⊕ Fin m) → ℝ) (i₂ : Fin l) (y : (Fin m ⊕ Fin m) → ℝ) :
    mixedSymplecticBracket m (Sum.inl i₁ : Fin l ⊕ Fin k) x
        (Sum.inl i₂ : Fin l ⊕ Fin k) y =
      dotProduct x (Matrix.J (Fin m) ℝ *ᵥ y) := by rfl

/-- Evaluation of `Matrix.mixedSymplecticBracket` on `(Sum.inr j₁, Sum.inr j₂)`. -/
@[simp, grind =]
theorem mixedSymplecticBracket_inr_inr (m : ℕ) {l k : ℕ} (j₁ : Fin k)
    (x : (Fin m ⊕ Fin m) → ℝ) (j₂ : Fin k) (y : (Fin m ⊕ Fin m) → ℝ) :
    mixedSymplecticBracket m (Sum.inr j₁ : Fin l ⊕ Fin k) x
        (Sum.inr j₂ : Fin l ⊕ Fin k) y =
      dotProduct x (Matrix.J (Fin m) ℝ *ᵥ y) := by rfl

/-- Mixed contragredient–cogredient complete-pairing multilinear functional on
`Fin l ⊕ Fin k → (Fin m ⊕ Fin m) → ℝ` indexed by `(p : ℕ)`, `h : 2 * p = l + k`, and
`σ : Equiv.Perm (Fin (2 * p))`. -/
@[expose]
def mixedSymplecticPairingMultilinear (m l k p : ℕ) (h : 2 * p = l + k)
    (σ : Equiv.Perm (Fin (2 * p))) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin l ⊕ Fin k ↦ (Fin m ⊕ Fin m) → ℝ) ℝ :=
  PaperLib.Matrix.mixedSymplecticPairingMultilinear ℝ m l k p h σ

/-- Definitional expansion of `Matrix.mixedSymplecticPairingMultilinear`. -/
theorem mixedSymplecticPairingMultilinear_def (m l k p : ℕ) (h : 2 * p = l + k)
    (σ : Equiv.Perm (Fin (2 * p))) (z : Fin l ⊕ Fin k → (Fin m ⊕ Fin m) → ℝ) :
    mixedSymplecticPairingMultilinear m l k p h σ z =
      ∏ r : Fin p,
        mixedSymplecticBracket m
          ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.val, by omega⟩))
          (z ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.val, by omega⟩)))
          ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.val + 1, by omega⟩))
          (z ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.val + 1, by omega⟩))) :=
  PaperLib.Matrix.mixedSymplecticPairingMultilinear_apply m l k p h σ z

/-- Evaluation formula for `Matrix.mixedSymplecticPairingMultilinear`. -/
@[simp, grind =]
theorem mixedSymplecticPairingMultilinear_apply (m l k p : ℕ) (h : 2 * p = l + k)
    (σ : Equiv.Perm (Fin (2 * p))) (z : Fin l ⊕ Fin k → (Fin m ⊕ Fin m) → ℝ) :
    mixedSymplecticPairingMultilinear m l k p h σ z =
      ∏ r : Fin p,
        mixedSymplecticBracket m
          ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.val, by omega⟩))
          (z ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.val, by omega⟩)))
          ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.val + 1, by omega⟩))
          (z ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.val + 1, by omega⟩))) :=
  PaperLib.Matrix.mixedSymplecticPairingMultilinear_apply m l k p h σ z

/-- The set of mixed contragredient–cogredient complete-pairing multilinear forms on
`Fin l ⊕ Fin k → (Fin m ⊕ Fin m) → ℝ`. -/
@[expose]
def mixedSymplecticPairingSet (m l k : ℕ) :
    Set (MultilinearMap (RingHom.id ℝ) (fun _ : Fin l ⊕ Fin k ↦ (Fin m ⊕ Fin m) → ℝ) ℝ) :=
  PaperLib.Matrix.mixedSymplecticPairingSet ℝ m l k

/-- Definitional expansion of `Matrix.mixedSymplecticPairingSet`. -/
theorem mixedSymplecticPairingSet_def (m l k : ℕ) :
    mixedSymplecticPairingSet m l k =
      { T | ∃ (p : ℕ) (h : 2 * p = l + k) (σ : Equiv.Perm (Fin (2 * p))),
        T = mixedSymplecticPairingMultilinear m l k p h σ } := by rfl

/-- Every `Matrix.mixedSymplecticPairingMultilinear` belongs to
`Matrix.mixedSymplecticPairingSet`. -/
@[simp]
theorem mixedSymplecticPairingMultilinear_mem_mixedSymplecticPairingSet
    (m l k p : ℕ) (h : 2 * p = l + k) (σ : Equiv.Perm (Fin (2 * p))) :
    mixedSymplecticPairingMultilinear m l k p h σ ∈ mixedSymplecticPairingSet m l k :=
  PaperLib.Matrix.mixedSymplecticPairingMultilinear_mem_mixedSymplecticPairingSet m l k p h σ

/-- Characterization of membership in `Matrix.mixedSymplecticPairingSet` by pointwise evaluation. -/
theorem mem_mixedSymplecticPairingSet_iff (m l k : ℕ)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin l ⊕ Fin k ↦ (Fin m ⊕ Fin m) → ℝ) ℝ) :
    T ∈ mixedSymplecticPairingSet m l k ↔
      ∃ (p : ℕ) (h : 2 * p = l + k) (σ : Equiv.Perm (Fin (2 * p))),
        ∀ z : Fin l ⊕ Fin k → (Fin m ⊕ Fin m) → ℝ,
          T z = ∏ r : Fin p,
            mixedSymplecticBracket m
              ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.val, by omega⟩))
              (z ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.val, by omega⟩)))
              ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.val + 1, by omega⟩))
              (z ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.val + 1, by omega⟩))) :=
  PaperLib.Matrix.mem_mixedSymplecticPairingSet_iff m l k T

/-- Invariance of `Matrix.mixedSymplecticBracket` under the mixed contragredient–cogredient action
of `Matrix.symplecticGroup (Fin m) ℝ`. -/
theorem mixedSymplecticBracket_mixedSymplectic_invariant (m : ℕ) {l k : ℕ}
    (g : Matrix.symplecticGroup (Fin m) ℝ) (s₁ s₂ : Fin l ⊕ Fin k)
    (z : Fin l ⊕ Fin k → (Fin m ⊕ Fin m) → ℝ) :
    mixedSymplecticBracket m s₁
        (Sum.elim
          (fun i ↦ ((g⁻¹ : Matrix.symplecticGroup (Fin m) ℝ) :
            Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)ᵀ *ᵥ z (Sum.inl i))
          (fun j ↦ (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *ᵥ z (Sum.inr j)) s₁)
        s₂
        (Sum.elim
          (fun i ↦ ((g⁻¹ : Matrix.symplecticGroup (Fin m) ℝ) :
            Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)ᵀ *ᵥ z (Sum.inl i))
          (fun j ↦ (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *ᵥ z (Sum.inr j)) s₂) =
      mixedSymplecticBracket m s₁ (z s₁) s₂ (z s₂) :=
  PaperLib.Matrix.mixedSymplecticBracket_mixedSymplectic_invariant m g s₁ s₂ z

/-- Every `Matrix.mixedSymplecticPairingMultilinear` is invariant under the mixed
contragredient–cogredient action of `Matrix.symplecticGroup (Fin m) ℝ`. -/
theorem mixedSymplecticPairingMultilinear_mixedSymplectic_invariant
    (m l k p : ℕ) (h : 2 * p = l + k) (σ : Equiv.Perm (Fin (2 * p)))
    (g : Matrix.symplecticGroup (Fin m) ℝ) (z : Fin l ⊕ Fin k → (Fin m ⊕ Fin m) → ℝ) :
    mixedSymplecticPairingMultilinear m l k p h σ
        (Sum.elim
          (fun i ↦ ((g⁻¹ : Matrix.symplecticGroup (Fin m) ℝ) :
            Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)ᵀ *ᵥ z (Sum.inl i))
          (fun j ↦ (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *ᵥ z (Sum.inr j))) =
      mixedSymplecticPairingMultilinear m l k p h σ z :=
  PaperLib.Matrix.mixedSymplecticPairingMultilinear_mixedSymplectic_invariant m l k p h σ g z

/-- When `l + k` is odd, `Matrix.mixedSymplecticPairingSet m l k` is empty. -/
theorem mixedSymplecticPairingSet_eq_empty_of_odd {m l k : ℕ} (hodd : Odd (l + k)) :
    mixedSymplecticPairingSet m l k = ∅ :=
  PaperLib.Matrix.mixedSymplecticPairingSet_eq_empty_of_odd ℝ hodd

/-- **Odd-degree vanishing for mixed symplectic invariants**: when `Odd (l + k)`, every
multilinear form on `Fin l ⊕ Fin k → (Fin m ⊕ Fin m) → ℝ` invariant under the mixed
contragredient–cogredient action of `Matrix.symplecticGroup (Fin m) ℝ` vanishes identically. -/
theorem multilinearMap_eq_zero_of_odd_of_mixedSymplectic_invariant {m l k : ℕ}
    (hodd : Odd (l + k))
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin l ⊕ Fin k ↦ (Fin m ⊕ Fin m) → ℝ) ℝ)
    (hinv : ∀ (g : Matrix.symplecticGroup (Fin m) ℝ) (z : Fin l ⊕ Fin k → (Fin m ⊕ Fin m) → ℝ),
      T (Sum.elim
        (fun i ↦ ((g⁻¹ : Matrix.symplecticGroup (Fin m) ℝ) :
          Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)ᵀ *ᵥ z (Sum.inl i))
        (fun j ↦ (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *ᵥ z (Sum.inr j))) = T z) :
    T = 0 :=
  PaperLib.Matrix.multilinearMap_eq_zero_of_odd_of_mixedSymplectic_invariant hodd T hinv

/-- **Mixed contragredient–cogredient multilinear pairing theorem for `Sp(2m, ℝ)`**:
for all `m l k : ℕ`, a multilinear form `T` on `Fin l ⊕ Fin k → (Fin m ⊕ Fin m) → ℝ` belongs to
`Submodule.span ℝ (mixedSymplecticPairingSet m l k)` if and only if `T` is invariant under the
mixed contragredient–cogredient action of `Matrix.symplecticGroup (Fin m) ℝ`. -/
theorem multilinearMap_mem_span_mixedSymplecticPairingSet_iff (m l k : ℕ)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin l ⊕ Fin k ↦ (Fin m ⊕ Fin m) → ℝ) ℝ) :
    T ∈ Submodule.span ℝ (mixedSymplecticPairingSet m l k) ↔
      ∀ (g : Matrix.symplecticGroup (Fin m) ℝ) (z : Fin l ⊕ Fin k → (Fin m ⊕ Fin m) → ℝ),
        T (Sum.elim
          (fun i ↦ ((g⁻¹ : Matrix.symplecticGroup (Fin m) ℝ) :
            Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)ᵀ *ᵥ z (Sum.inl i))
          (fun j ↦ (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *ᵥ z (Sum.inr j))) = T z :=
  PaperLib.Matrix.multilinearMap_mem_span_mixedSymplecticPairingSet_iff m l k T

/-- **Sharpness witness (mixed vs. pure cogredient symplectic invariance)**: for `m = 1, l = 1,
k = 1`, the Euclidean bilinear pairing `z ↦ dotProduct (z (Sum.inl 0)) (z (Sum.inr 0))` on
`Fin 1 ⊕ Fin 1 → (Fin 1 ⊕ Fin 1) → ℝ` is nonzero and invariant under the mixed
contragredient–cogredient action of `Matrix.symplecticGroup (Fin 1) ℝ`, yet it is not invariant
under the pure cogredient diagonal action `z ↦ fun s ↦ (g : Matrix _ _ ℝ) *ᵥ z s`. -/
theorem exists_mixedSymplectic_not_cogredient_invariant :
    ∃ T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 1 ⊕ Fin 1 ↦ (Fin 1 ⊕ Fin 1) → ℝ) ℝ,
      (∀ z : Fin 1 ⊕ Fin 1 → (Fin 1 ⊕ Fin 1) → ℝ,
        T z = dotProduct (z (Sum.inl 0)) (z (Sum.inr 0))) ∧
      T ≠ 0 ∧
      (∀ (g : Matrix.symplecticGroup (Fin 1) ℝ) (z : Fin 1 ⊕ Fin 1 → (Fin 1 ⊕ Fin 1) → ℝ),
        T (Sum.elim
          (fun i ↦ ((g⁻¹ : Matrix.symplecticGroup (Fin 1) ℝ) :
            Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)ᵀ *ᵥ z (Sum.inl i))
          (fun j ↦ (g : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) *ᵥ z (Sum.inr j))) = T z) ∧
      ¬ (∀ (g : Matrix.symplecticGroup (Fin 1) ℝ) (z : Fin 1 ⊕ Fin 1 → (Fin 1 ⊕ Fin 1) → ℝ),
        T (fun s ↦ (g : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) *ᵥ z s) = T z) := by
  let T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 1 ⊕ Fin 1 ↦ (Fin 1 ⊕ Fin 1) → ℝ) ℝ :=
    mixedSymplecticPairingMultilinear 1 1 1 1 rfl 1
  have hT_eval : ∀ z : Fin 1 ⊕ Fin 1 → (Fin 1 ⊕ Fin 1) → ℝ,
      T z = dotProduct (z (Sum.inl 0)) (z (Sum.inr 0)) := fun z ↦ by
    simp only [T, mixedSymplecticPairingMultilinear_apply, Fin.prod_univ_one, Fin.val_zero,
      mul_zero, zero_add, Equiv.Perm.coe_one, id_eq, Function.comp_apply, finCongr_apply]
    have h0 : finSumFinEquiv.symm (0 : Fin (1 + 1)) = Sum.inl 0 := by decide
    have h1 : finSumFinEquiv.symm (1 : Fin (1 + 1)) = Sum.inr 0 := by decide
    change mixedSymplecticBracket 1 (finSumFinEquiv.symm (0 : Fin (1 + 1)))
        (z (finSumFinEquiv.symm (0 : Fin (1 + 1)))) (finSumFinEquiv.symm (1 : Fin (1 + 1)))
        (z (finSumFinEquiv.symm (1 : Fin (1 + 1)))) = _
    rw [h0, h1, mixedSymplecticBracket_inl_inr]
  have hT_ne : T ≠ 0 := fun h0 ↦ by
    let z₀ : Fin 1 ⊕ Fin 1 → (Fin 1 ⊕ Fin 1) → ℝ := fun _ ↦ Pi.single (Sum.inl 0) 1
    have hev : T z₀ = 0 := by simpa using congrArg (fun M ↦ M z₀) h0
    rw [hT_eval] at hev; simp [z₀] at hev
  have hnot_cog : ¬ ∀ (g : Matrix.symplecticGroup (Fin 1) ℝ)
      (z : Fin 1 ⊕ Fin 1 → (Fin 1 ⊕ Fin 1) → ℝ),
      T (fun s ↦ (g : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) *ᵥ z s) = T z := by
    intro hcog
    let g : Matrix.symplecticGroup (Fin 1) ℝ :=
      ⟨Matrix.fromBlocks ((2 : ℝ) • 1) 0 0 ((2⁻¹ : ℝ) • 1), by
        rw [SymplecticGroup.fromBlocks_mem_iff]; simp⟩
    let z₀ : Fin 1 ⊕ Fin 1 → (Fin 1 ⊕ Fin 1) → ℝ :=
      fun _ ↦ Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ 0)
    have h := hcog g z₀
    rw [hT_eval, hT_eval] at h
    simp [g, z₀, dotProduct, Matrix.mulVec, Fintype.sum_sum_type] at h
    norm_num at h
  exact ⟨T, hT_eval, hT_ne,
    mixedSymplecticPairingMultilinear_mixedSymplectic_invariant 1 1 1 1 rfl 1, hnot_cog⟩

end RealSymplecticPairing

end Matrix
