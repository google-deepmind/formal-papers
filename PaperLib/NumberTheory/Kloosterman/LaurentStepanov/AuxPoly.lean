module

public import PaperLib.NumberTheory.Kloosterman.LaurentStepanov.TracePoly

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import PaperLib.NumberTheory.LegendreSymbol.Stepanov
import TauCeti.FieldTheory.ArtinSchreier.Basic

/-!
# Artin–Schreier Stepanov Auxiliary Polynomials and Non-Vanishing

This module defines the Artin–Schreier Stepanov auxiliary polynomials
$W(X)$ and $\widetilde{W}(X)$ built from `Polynomial.kloostermanTracePoly` and
`Polynomial.shiftedKloostermanTracePoly`, establishes their degree bounds and shift relation, and
proves their non-vanishing over finite fields of prime characteristic $p$ via Artin–Schreier
irreducibility over $E(X, Y)$ and determinant evaluation at $(X, X^Q)$.

## Main declarations

* `Polynomial.artinSchreierAuxPoly`, `Polynomial.artinSchreierAuxPoly_def`,
  `Polynomial.shiftedArtinSchreierAuxPoly`, `Polynomial.shiftedArtinSchreierAuxPoly_def`:
  Artin–Schreier Stepanov auxiliary polynomials with `_def` expansions and additive `@[simp]` APIs.
* `Polynomial.shiftedArtinSchreierAuxPoly_eq_X_pow_mul`,
  `Polynomial.natDegree_artinSchreierAuxPoly_le`: monomial shift relation and degree bound.
* `Polynomial.artinSchreierAuxPoly_ne_zero`, `Polynomial.shiftedArtinSchreierAuxPoly_ne_zero`:
  non-vanishing when $b \neq 0$ and $p(K + 1) < |E|$.
-/

@[expose] public section

namespace Polynomial

/-! ### Artin–Schreier Stepanov auxiliary polynomials and non-vanishing -/
section ArtinSchreierAuxPolyDefs
variable {R : Type*} [CommSemiring R]

/-- Given $p, d, L \in \mathbb{N}$, $a, b \in R$, and polynomial coefficients
$u : \mathrm{Fin}\,L \to \mathrm{Fin}\,p \to R[X]$, the Artin–Schreier Stepanov auxiliary
polynomial is
$W(X) = \sum_{l < L} \sum_{j < p} u_{l, j}(X) H(X)^j X^{(p - 1 - j) p^{d - 1} + l p^d}$. -/
noncomputable def artinSchreierAuxPoly (p d : ℕ) (a b : R) {L : ℕ}
    (u : Fin L → Fin p → R[X]) : R[X] :=
  ∑ l : Fin L, ∑ j : Fin p,
    u l j * kloostermanTracePoly p d a b ^ (j : ℕ) *
      X ^ ((p - 1 - (j : ℕ)) * p ^ (d - 1) + (l : ℕ) * p ^ d)

/-- Defining expansion of `Polynomial.artinSchreierAuxPoly`. -/
theorem artinSchreierAuxPoly_def (p d : ℕ) (a b : R) {L : ℕ} (u : Fin L → Fin p → R[X]) :
    artinSchreierAuxPoly p d a b u = ∑ l : Fin L, ∑ j : Fin p,
      u l j * kloostermanTracePoly p d a b ^ (j : ℕ) *
        X ^ ((p - 1 - (j : ℕ)) * p ^ (d - 1) + (l : ℕ) * p ^ d) := rfl

/-- `Polynomial.artinSchreierAuxPoly` vanishes on zero polynomial coefficients. -/
@[simp, grind =] theorem artinSchreierAuxPoly_zero (p d : ℕ) (a b : R) {L : ℕ} :
    artinSchreierAuxPoly p d a b (0 : Fin L → Fin p → R[X]) = 0 := by
  simp [artinSchreierAuxPoly_def]

/-- Additivity of `Polynomial.artinSchreierAuxPoly` in its polynomial coefficient array. -/
@[simp, grind =] theorem artinSchreierAuxPoly_add (p d : ℕ) (a b : R) {L : ℕ}
    (u₁ u₂ : Fin L → Fin p → R[X]) : artinSchreierAuxPoly p d a b (u₁ + u₂) =
      artinSchreierAuxPoly p d a b u₁ + artinSchreierAuxPoly p d a b u₂ := by
  simp only [artinSchreierAuxPoly_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- The shifted Artin–Schreier Stepanov auxiliary polynomial
$\widetilde{W}(X) = \sum_{l < L} \sum_{j < p} u_{l, j}(X) \widetilde{H}(X)^j
X^{(p - 1 - j + l) p^d}$. -/
noncomputable def shiftedArtinSchreierAuxPoly (p d : ℕ) (a b : R) {L : ℕ}
    (u : Fin L → Fin p → R[X]) : R[X] :=
  ∑ l : Fin L, ∑ j : Fin p,
    u l j * shiftedKloostermanTracePoly p d a b ^ (j : ℕ) *
      X ^ ((p - 1 - (j : ℕ) + (l : ℕ)) * p ^ d)

/-- Defining expansion of `Polynomial.shiftedArtinSchreierAuxPoly`. -/
theorem shiftedArtinSchreierAuxPoly_def (p d : ℕ) (a b : R) {L : ℕ} (u : Fin L → Fin p → R[X]) :
    shiftedArtinSchreierAuxPoly p d a b u = ∑ l : Fin L, ∑ j : Fin p,
      u l j * shiftedKloostermanTracePoly p d a b ^ (j : ℕ) *
        X ^ ((p - 1 - (j : ℕ) + (l : ℕ)) * p ^ d) := rfl

/-- `Polynomial.shiftedArtinSchreierAuxPoly` vanishes on zero polynomial coefficients. -/
@[simp, grind =] theorem shiftedArtinSchreierAuxPoly_zero (p d : ℕ) (a b : R) {L : ℕ} :
    shiftedArtinSchreierAuxPoly p d a b (0 : Fin L → Fin p → R[X]) = 0 := by
  simp [shiftedArtinSchreierAuxPoly_def]

/-- Additivity of `Polynomial.shiftedArtinSchreierAuxPoly` in its polynomial coefficient array. -/
@[simp, grind =] theorem shiftedArtinSchreierAuxPoly_add (p d : ℕ) (a b : R) {L : ℕ}
    (u₁ u₂ : Fin L → Fin p → R[X]) : shiftedArtinSchreierAuxPoly p d a b (u₁ + u₂) =
      shiftedArtinSchreierAuxPoly p d a b u₁ + shiftedArtinSchreierAuxPoly p d a b u₂ := by
  simp only [shiftedArtinSchreierAuxPoly_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- For $p \ge 1$, the shifted auxiliary polynomial equals
$X^{(p - 1)(p^d - p^{d - 1})} W(X)$. -/
theorem shiftedArtinSchreierAuxPoly_eq_X_pow_mul {p : ℕ} (hp : 1 ≤ p) (d : ℕ)
    (a b : R) {L : ℕ} (u : Fin L → Fin p → R[X]) :
    shiftedArtinSchreierAuxPoly p d a b u =
      X ^ ((p - 1) * (p ^ d - p ^ (d - 1))) * artinSchreierAuxPoly p d a b u := by
  rw [shiftedArtinSchreierAuxPoly_def, artinSchreierAuxPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [shiftedKloostermanTracePoly_def, mul_pow, ← pow_mul]
  have hpd : p ^ (d - 1) ≤ p ^ d := Nat.pow_le_pow_right hp (Nat.sub_le d 1)
  have hj : (j : ℕ) ≤ p - 1 := Nat.le_sub_one_of_lt j.isLt
  have hexp : (p ^ d - p ^ (d - 1)) * (j : ℕ) + (p - 1 - (j : ℕ) + (l : ℕ)) * p ^ d =
      (p - 1) * (p ^ d - p ^ (d - 1)) + ((p - 1 - (j : ℕ)) * p ^ (d - 1) + (l : ℕ) * p ^ d) := by
    zify [hpd, hj]; ring
  trans u l j * kloostermanTracePoly p d a b ^ (j : ℕ) *
      (X ^ ((p ^ d - p ^ (d - 1)) * (j : ℕ)) * X ^ ((p - 1 - (j : ℕ) + (l : ℕ)) * p ^ d))
  · ring
  · rw [← pow_add, hexp, pow_add]; ring

/-- When $p \ge 1$ and $\deg u_{l, j} < K$ for all $l, j$,
`Polynomial.artinSchreierAuxPoly p d a b u` has natural degree at most
$(L - 1) p^d + (2 p - 1) p^{d - 1} + K$. -/
theorem natDegree_artinSchreierAuxPoly_le {p : ℕ} (hp : 1 ≤ p) (d : ℕ) (a b : R) {L K : ℕ}
    {u : Fin L → Fin p → R[X]} (hu : ∀ l j, (u l j).natDegree < K) :
    (artinSchreierAuxPoly p d a b u).natDegree ≤
      (L - 1) * p ^ d + (2 * p - 1) * p ^ (d - 1) + K := by
  rw [artinSchreierAuxPoly_def]; refine (natDegree_sum_le _ _).trans ?_; rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun l _ ↦ (natDegree_sum_le _ _).trans ?_⟩; rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun j _ ↦ natDegree_mul_le.trans ?_⟩
  have h1 := natDegree_mul_le (p := u l j) (q := kloostermanTracePoly p d a b ^ (j : ℕ))
  have hu_le := hu l j
  have hH := (natDegree_pow_le (p := kloostermanTracePoly p d a b) (n := j)).trans
    (Nat.mul_le_mul_left _ (natDegree_kloostermanTracePoly_le hp d a b))
  have hX := natDegree_X_pow_le (R := R) ((p - 1 - (j : ℕ)) * p ^ (d - 1) + (l : ℕ) * p ^ d)
  have hl := Nat.mul_le_mul_right (p ^ d) (Nat.le_sub_one_of_lt l.isLt)
  have hj : (j : ℕ) ≤ p - 1 := Nat.le_sub_one_of_lt j.isLt
  have hcomb : (j : ℕ) * (2 * p ^ (d - 1)) + (p - 1 - (j : ℕ)) * p ^ (d - 1) ≤
      (2 * p - 1) * p ^ (d - 1) := by
    rw [show (j : ℕ) * (2 * p ^ (d - 1)) + (p - 1 - (j : ℕ)) * p ^ (d - 1) =
      (2 * (j : ℕ) + (p - 1 - (j : ℕ))) * p ^ (d - 1) by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  omega
end ArtinSchreierAuxPolyDefs
section ArtinSchreierNonVanishing
private lemma natDegree_C_mul_X_sq_add_C_le {R : Type*} [CommSemiring R] (a b : R) :
    (C a * X ^ 2 + C b).natDegree ≤ 2 :=
  (natDegree_add_le _ _).trans (max_le
    ((natDegree_C_mul_le a (X ^ 2)).trans (natDegree_X_pow_le 2)) (by rw [natDegree_C]; omega))

private lemma natDegree_coeff_finset_prod_le {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → (R[X])[X]) {d : ℕ} (hf : ∀ a ∈ s, ∀ m : ℕ, ((f a).coeff m).natDegree ≤ d) :
    ∀ m : ℕ, ((∏ a ∈ s, f a).coeff m).natDegree ≤ s.card * d := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro m; rw [Finset.prod_empty, Finset.card_empty, zero_mul, coeff_one]; split_ifs <;> simp
  | @insert a s has ih =>
    intro m
    rw [Finset.prod_insert has, Finset.card_insert_of_notMem has, add_mul, one_mul, add_comm]
    exact natDegree_coeff_mul_le (hf a (Finset.mem_insert_self a s))
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)) m

private noncomputable def asMulMatrix {R : Type*} [CommRing R] (p : ℕ) (xy deltaXY : R)
    (A : Fin p → R) : Matrix (Fin p) (Fin p) R :=
  Matrix.of fun i k ↦ ∑ j : Fin p,
    ((if (i : ℕ) + (j : ℕ) = (k : ℕ) then xy * A j else 0) +
      (if p ≤ (i : ℕ) + (j : ℕ) ∧ (i : ℕ) + (j : ℕ) - p + 1 = (k : ℕ) then xy * A j else 0) +
      (if p ≤ (i : ℕ) + (j : ℕ) ∧ (i : ℕ) + (j : ℕ) - p = (k : ℕ) then deltaXY * A j else 0))

private lemma map_asMulMatrix {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (p : ℕ)
    (xy deltaXY : R) (A : Fin p → R) :
    (asMulMatrix p xy deltaXY A).map φ = asMulMatrix p (φ xy) (φ deltaXY) (fun j ↦ φ (A j)) := by
  ext i k; simp only [Matrix.map_apply, asMulMatrix, Matrix.of_apply, map_sum, map_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
  · congr 1 <;> split_ifs <;> simp
  · split_ifs <;> simp

private lemma sum_asMulMatrix_mul_pow {S : Type*} [CommRing S] {p : ℕ}
    (xy delta : S) (A : Fin p → S) {z : S} (hz : z ^ p = z + delta) (i : Fin p) :
    ∑ k : Fin p, asMulMatrix p xy (xy * delta) A i k * z ^ (k : ℕ) =
      xy * z ^ (i : ℕ) * ∑ j : Fin p, A j * z ^ (j : ℕ) := by
  have hsingle (m : ℕ) (hm : m < p) (P : Prop) [Decidable P] (hP : P) (c : S) :
      (∑ k : Fin p, (if P ∧ m = (k : ℕ) then c else 0) * z ^ (k : ℕ)) = c * z ^ m := by
    rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp [hP]
    · intro k _ hne; split_ifs with h <;> [exact (hne (Fin.ext h.2.symm)).elim; simp]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  simp only [asMulMatrix, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [add_mul, Finset.sum_add_distrib]
  by_cases hlt : (i : ℕ) + (j : ℕ) < p
  · have h0 (m : ℕ) (c : S) : (∑ k : Fin p, (if p ≤ (i : ℕ) + (j : ℕ) ∧ m = (k : ℕ)
        then c else 0) * z ^ (k : ℕ)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by split_ifs <;> [omega; simp]
    rw [show (∑ k : Fin p, (if (i : ℕ) + (j : ℕ) = (k : ℕ) then xy * A j else 0) * z ^ (k : ℕ)) =
      xy * A j * z ^ ((i : ℕ) + (j : ℕ)) by simpa using hsingle _ hlt True trivial (xy * A j),
      h0, h0, add_zero, add_zero, pow_add]; ring
  · have hge : p ≤ (i : ℕ) + (j : ℕ) := not_lt.mp hlt
    have hk1_lt : (i : ℕ) + (j : ℕ) - p + 1 < p := by have := i.isLt; have := j.isLt; omega
    have hs1 : (∑ k : Fin p,
        (if (i : ℕ) + (j : ℕ) = (k : ℕ) then xy * A j else 0) * z ^ (k : ℕ)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        split_ifs
        · have := k.isLt; omega
        · simp
    rw [hs1, zero_add, hsingle _ hk1_lt _ hge (xy * A j), hsingle _ (by omega) _ hge _, pow_succ,
      show xy * A j * (z ^ ((i : ℕ) + (j : ℕ) - p) * z) +
          xy * delta * A j * z ^ ((i : ℕ) + (j : ℕ) - p) =
        xy * A j * (z ^ ((i : ℕ) + (j : ℕ) - p) * (z + delta)) by ring,
      ← hz, ← pow_add, show (i : ℕ) + (j : ℕ) - p + p = (i : ℕ) + (j : ℕ) by omega, pow_add]; ring

private lemma not_exists_pow_sub_eq_laurent_diff {E : Type*} [Field E] (p : ℕ) [Fact p.Prime]
    {a b : E} (hb : b ≠ 0) (w : RatFunc (RatFunc E)) :
    w ^ p - w ≠
      RatFunc.C (RatFunc.C a * RatFunc.X + RatFunc.C b * RatFunc.X⁻¹) -
        (RatFunc.C (RatFunc.C a) * RatFunc.X + RatFunc.C (RatFunc.C b) * RatFunc.X⁻¹) := by
  set F := RatFunc E; set rY : F := RatFunc.C a * RatFunc.X + RatFunc.C b * RatFunc.X⁻¹
  set aF : F := RatFunc.C a; set bF : F := RatFunc.C b
  have hbF : bF ≠ 0 := by simp [bF, hb]
  intro hw; set P := w.num; set Q := w.denom
  have hQ0 : Q ≠ 0 := RatFunc.denom_ne_zero w
  have hcop : IsCoprime P Q := RatFunc.isCoprime_num_denom w
  have hw_eq : (algebraMap F[X] (RatFunc F) P / algebraMap F[X] (RatFunc F) Q) ^ p -
      algebraMap F[X] (RatFunc F) P / algebraMap F[X] (RatFunc F) Q =
      RatFunc.C rY - (RatFunc.C aF * RatFunc.X + RatFunc.C bF * RatFunc.X⁻¹) := by
    rwa [RatFunc.num_div_denom]
  have hQ_ne : algebraMap F[X] (RatFunc F) Q ≠ 0 := RatFunc.algebraMap_ne_zero hQ0
  have hp_pos : 1 ≤ p := (Fact.out : p.Prime).pos
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hclear_rat :
      (algebraMap F[X] (RatFunc F) P ^ p -
          algebraMap F[X] (RatFunc F) P * algebraMap F[X] (RatFunc F) Q ^ (p - 1)) * RatFunc.X =
      algebraMap F[X] (RatFunc F) Q ^ p *
        (RatFunc.C rY * RatFunc.X - (RatFunc.C aF * RatFunc.X ^ 2 + RatFunc.C bF)) := by
    have hQp_split : algebraMap F[X] (RatFunc F) Q ^ p =
        algebraMap F[X] (RatFunc F) Q * algebraMap F[X] (RatFunc F) Q ^ (p - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hp_pos, pow_succ']
    have hstep := congrArg (fun t : RatFunc F ↦ t * algebraMap F[X] (RatFunc F) Q ^ p * RatFunc.X)
      hw_eq
    rw [sub_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero p hQ_ne),
      show algebraMap F[X] (RatFunc F) P / algebraMap F[X] (RatFunc F) Q *
        algebraMap F[X] (RatFunc F) Q ^ p =
        algebraMap F[X] (RatFunc F) P * algebraMap F[X] (RatFunc F) Q ^ (p - 1) by
          rw [hQp_split, ← mul_assoc, div_mul_cancel₀ _ hQ_ne]] at hstep
    exact hstep.trans (by
      linear_combination -(algebraMap F[X] (RatFunc F) Q ^ p * RatFunc.C bF) *
        inv_mul_cancel₀ (RatFunc.X_ne_zero : (RatFunc.X : RatFunc F) ≠ 0))
  have hpoly : (P ^ p - P * Q ^ (p - 1)) * X = Q ^ p * (C rY * X - (C aF * X ^ 2 + C bF)) :=
    RatFunc.algebraMap_injective F (by simpa only [map_mul, map_sub, map_add, map_pow,
      RatFunc.algebraMap_X, RatFunc.algebraMap_C] using hclear_rat)
  by_cases hQ_eval : Q.eval 0 = 0
  · obtain ⟨Q₁, hQ₁⟩ := X_dvd_iff.mpr (by rwa [← coeff_zero_eq_eval_zero] at hQ_eval)
    have hP_eval : P.eval 0 ≠ 0 := fun hP0 ↦ by
      obtain ⟨u, v, huv⟩ := hcop; have hev := congrArg (eval 0) huv; simp [hP0, hQ_eval] at hev
    have hX2_dvd_rhs : X ^ 2 ∣ Q ^ p * (C rY * X - (C aF * X ^ 2 + C bF)) :=
      dvd_mul_of_dvd_left (by rw [hQ₁, mul_pow]; exact dvd_mul_of_dvd_left (pow_dvd_pow X hp2) _) _
    rw [← hpoly, sq] at hX2_dvd_rhs
    have hev_factor : (P ^ p - P * Q ^ (p - 1)).eval 0 = 0 := by
      rw [← coeff_zero_eq_eval_zero]
      exact X_dvd_iff.mp ((mul_dvd_mul_iff_right X_ne_zero).mp hX2_dvd_rhs)
    simp only [eval_sub, eval_mul, eval_pow, hQ_eval, zero_pow (by omega : p - 1 ≠ 0),
      mul_zero, sub_zero] at hev_factor
    exact pow_ne_zero p hP_eval hev_factor
  · have hev0 := congrArg (eval 0) hpoly
    simp only [eval_mul, eval_sub, eval_add, eval_pow, eval_C, eval_X, mul_zero,
      zero_pow (by decide : 2 ≠ 0), zero_add, zero_sub, mul_neg] at hev0
    exact (mul_ne_zero (pow_ne_zero p hQ_eval) hbF) (neg_eq_zero.mp hev0.symm)

private noncomputable def swapPolyVars {R : Type*} [CommSemiring R] : (R[X])[X] →+* (R[X])[X] :=
  eval₂RingHom (eval₂RingHom (C.comp C) X) (C X)

private lemma coeff_swapPolyVars {R : Type*} [CommSemiring R] (P : (R[X])[X]) (m n : ℕ) :
    ((swapPolyVars P).coeff m).coeff n = (P.coeff n).coeff m := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ => rw [map_add, coeff_add, coeff_add, coeff_add, coeff_add, ih₁, ih₂]
  | monomial k q =>
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ ihq₁ ihq₂ =>
      rw [map_add (monomial k), map_add, coeff_add, coeff_add, coeff_add, coeff_add, ihq₁, ihq₂]
    | monomial r c =>
      have hswap : swapPolyVars (monomial k (monomial r c)) = monomial r (monomial k c) := by
        change eval₂ (eval₂RingHom ((C : R[X] →+* (R[X])[X]).comp C) X) (C X)
          (monomial k (monomial r c)) = _
        rw [eval₂_monomial, coe_eval₂RingHom, eval₂_monomial, RingHom.coe_comp,
          Function.comp_apply, ← C_pow, mul_assoc, mul_comm (X ^ r), ← mul_assoc, ← C_mul,
          C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial]
      rw [hswap, coeff_monomial, coeff_monomial]
      by_cases hm : r = m <;> by_cases hn : k = n <;> simp [hm, hn, coeff_monomial]

private noncomputable def polyXYToRatFunc {E : Type*} [Field E] :
    (E[X])[X] →+* RatFunc (RatFunc E) :=
  (algebraMap (RatFunc E)[X] (RatFunc (RatFunc E))).comp
    ((mapRingHom (algebraMap E[X] (RatFunc E))).comp swapPolyVars)

private lemma polyXYToRatFunc_injective {E : Type*} [Field E] :
    Function.Injective (polyXYToRatFunc (E := E)) :=
  (RatFunc.algebraMap_injective (RatFunc E)).comp
    ((Polynomial.map_injective _ (RatFunc.algebraMap_injective E)).comp fun P₁ P₂ h ↦ by
      ext n m; rw [← coeff_swapPolyVars P₁ m n, ← coeff_swapPolyVars P₂ m n, h])

private lemma det_asMulMatrix_bivariate_ne_zero {E : Type*} [Field E] (p : ℕ) [Fact p.Prime]
    [CharP E p] {a b : E} (hb : b ≠ 0) {A : Fin p → (E[X])[X]} (hA : ∃ j, A j ≠ 0) :
    (asMulMatrix p (C X * X)
      (C X * (C (C a) * X ^ 2 + C (C b)) - X * C (C a * X ^ 2 + C b)) A).det ≠ 0 := by
  set K := RatFunc (RatFunc E); set φ : (E[X])[X] →+* K := polyXYToRatFunc
  set xyP : (E[X])[X] := C X * X
  set deltaXYP : (E[X])[X] := C X * (C (C a) * X ^ 2 + C (C b)) - X * C (C a * X ^ 2 + C b)
  set M := asMulMatrix p xyP deltaXYP A
  intro hdet0
  have hdetK : (M.map φ).det = 0 := by
    simpa only [RingHom.mapMatrix_apply, hdet0, map_zero] using (φ.map_det M).symm
  set rY : RatFunc E := RatFunc.C a * RatFunc.X + RatFunc.C b * RatFunc.X⁻¹
  set deltaK : K :=
    RatFunc.C rY - (RatFunc.C (RatFunc.C a) * RatFunc.X + RatFunc.C (RatFunc.C b) * RatFunc.X⁻¹)
  set xK : K := RatFunc.X; set yK : K := RatFunc.C RatFunc.X
  have hxK : xK ≠ 0 := RatFunc.X_ne_zero
  have hyR : (RatFunc.X : RatFunc E) ≠ 0 := RatFunc.X_ne_zero
  have hyK : yK ≠ 0 := (map_ne_zero_iff RatFunc.C RatFunc.C_injective).mpr hyR
  have hCX : φ (C (X : E[X])) = xK := by
    simp [φ, xK, polyXYToRatFunc, swapPolyVars, RatFunc.algebraMap_X]
  have hX : φ X = yK := by
    simp [φ, yK, polyXYToRatFunc, swapPolyVars, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  have hCC (c : E) : φ (C (C c)) = RatFunc.C (RatFunc.C c) := by
    simp [φ, polyXYToRatFunc, swapPolyVars, RatFunc.algebraMap_C]
  have hxy_map : φ xyP = xK * yK := by dsimp [xyP]; rw [map_mul, hCX, hX]
  have hdelta_map : φ deltaXYP = (xK * yK) * deltaK := by
    have h1 : φ deltaXYP = xK * (RatFunc.C (RatFunc.C a) * yK ^ 2 + RatFunc.C (RatFunc.C b)) -
        yK * (RatFunc.C (RatFunc.C a) * xK ^ 2 + RatFunc.C (RatFunc.C b)) := by
      rw [show deltaXYP = C X * (C (C a) * X ^ 2 + C (C b)) - X * (C (C a) * C X ^ 2 + C (C b)) by
        dsimp [deltaXYP]; simp [map_add, map_mul, map_pow]]
      simp only [map_sub, map_mul, map_add, map_pow, hCX, hX, hCC]
    have hy_rY : yK * RatFunc.C rY =
        RatFunc.C (RatFunc.C a) * yK ^ 2 + RatFunc.C (RatFunc.C b) := by
      dsimp [yK, rY]; rw [← map_mul, mul_add, ← mul_assoc, mul_comm RatFunc.X (RatFunc.C a), sq,
        mul_left_comm RatFunc.X (RatFunc.C b), mul_inv_cancel₀ hyR, mul_one, map_add, map_mul,
        map_mul]; ring
    rw [h1]; dsimp [deltaK]; rw [← hy_rY]
    linear_combination yK * RatFunc.C (RatFunc.C b) * mul_inv_cancel₀ hxK
  have hirr : Irreducible (X ^ p - X - C deltaK : K[X]) :=
    TauCeti.ArtinSchreier.irreducible_X_pow_sub_X_sub_C p
      (not_exists_pow_sub_eq_laurent_diff p hb)
  have hmonic : (X ^ p - X - C deltaK : K[X]).Monic := by
    convert monic_X_pow_sub (p := (X + C deltaK : K[X])) (n := p)
      (by rw [degree_X_add_C]; exact_mod_cast (Fact.out : p.Prime).one_lt) using 1; ring
  have : Fact (Irreducible (X ^ p - X - C deltaK : K[X])) := ⟨hirr⟩
  let L := AdjoinRoot (X ^ p - X - C deltaK : K[X])
  set z : L := AdjoinRoot.root (X ^ p - X - C deltaK : K[X])
  have hz : z ^ p = z + algebraMap K L deltaK := by
    have hev := AdjoinRoot.eval₂_root (X ^ p - X - C deltaK : K[X])
    simp only [eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C] at hev
    change z ^ p - z - algebraMap K L deltaK = 0 at hev; linear_combination hev
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdetK
  have hM_map_L : (M.map φ).map (algebraMap K L) = asMulMatrix p (algebraMap K L (xK * yK))
      (algebraMap K L (xK * yK) * algebraMap K L deltaK) (fun j ↦ algebraMap K L (φ (A j))) := by
    rw [map_asMulMatrix φ, hxy_map, hdelta_map, map_asMulMatrix (algebraMap K L)]
    congr 2; simp only [map_mul]
  have hrow_L (i : Fin p) : ∑ k : Fin p, algebraMap K L ((M.map φ) i k) * z ^ (k : ℕ) =
      algebraMap K L (xK * yK) * z ^ (i : ℕ) *
        ∑ j : Fin p, algebraMap K L (φ (A j)) * z ^ (j : ℕ) := by
    have hentry (k : Fin p) : algebraMap K L ((M.map φ) i k) =
        ((M.map φ).map (algebraMap K L)) i k := rfl
    simp_rw [hentry, hM_map_L]
    exact sum_asMulMatrix_mul_pow (algebraMap K L (xK * yK)) (algebraMap K L deltaK)
      (fun j ↦ algebraMap K L (φ (A j))) hz i
  have hprod_zero : algebraMap K L (xK * yK) *
      (∑ i : Fin p, algebraMap K L (v i) * z ^ (i : ℕ)) *
      (∑ j : Fin p, algebraMap K L (φ (A j)) * z ^ (j : ℕ)) = 0 := by
    calc algebraMap K L (xK * yK) * (∑ i : Fin p, algebraMap K L (v i) * z ^ (i : ℕ)) *
          (∑ j : Fin p, algebraMap K L (φ (A j)) * z ^ (j : ℕ))
        = ∑ i : Fin p, algebraMap K L (v i) *
            ∑ k : Fin p, algebraMap K L ((M.map φ) i k) * z ^ (k : ℕ) := by
          rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [hrow_L i]; ring
      _ = ∑ k : Fin p, (∑ i : Fin p, algebraMap K L (v i * (M.map φ) i k)) * z ^ (k : ℕ) := by
          simp only [Finset.mul_sum, Finset.sum_mul, map_mul, mul_assoc]; exact Finset.sum_comm
      _ = 0 := Finset.sum_eq_zero fun k _ ↦ by
          have hk0 : ∑ i : Fin p, v i * (M.map φ) i k = 0 := congrFun hv_eq k
          rw [← map_sum, hk0, map_zero, zero_mul]
  have hlin_ne_zero {w : Fin p → K} (hw_ne : ∃ i, w i ≠ 0) :
      ∑ i : Fin p, algebraMap K L (w i) * z ^ (i : ℕ) ≠ 0 := by
    set q : K[X] := ∑ i : Fin p, monomial (i : ℕ) (w i)
    have hq_ne : q ≠ 0 := by
      obtain ⟨i₀, hi₀⟩ := hw_ne; intro h0
      have hc := congrArg (fun P ↦ P.coeff (i₀ : ℕ)) h0
      rw [coeff_sum_monomial_fin, coeff_zero] at hc; exact hi₀ (by simpa [i₀.isLt] using hc)
    have hq_deg : q.natDegree < (X ^ p - X - C deltaK : K[X]).natDegree := by
      rw [natDegree_sub_C, natDegree_X_pow_sub_X (Fact.out : p.Prime).one_lt]
      refine (natDegree_sum_le _ _).trans_lt ?_; rw [Finset.fold_max_lt]
      exact ⟨(Fact.out : p.Prime).pos, fun i _ ↦ (natDegree_monomial_le (w i)).trans_lt i.isLt⟩
    have hmk_ne : AdjoinRoot.mk (X ^ p - X - C deltaK : K[X]) q ≠ 0 :=
      AdjoinRoot.mk_ne_zero_of_natDegree_lt hmonic hq_ne hq_deg
    have hmk_eq : AdjoinRoot.mk (X ^ p - X - C deltaK : K[X]) q =
        ∑ i : Fin p, algebraMap K L (w i) * z ^ (i : ℕ) := by
      dsimp [q, z]; rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]; rfl
    rwa [← hmk_eq]
  obtain ⟨j₀, hj₀⟩ := hA
  exact mul_ne_zero
    (mul_ne_zero ((map_ne_zero_iff _ (algebraMap K L).injective).mpr (mul_ne_zero hxK hyK))
      (hlin_ne_zero (Function.ne_iff.mp hv_ne)))
    (hlin_ne_zero ⟨j₀, (map_ne_zero_iff φ polyXYToRatFunc_injective).mpr hj₀⟩) hprod_zero

/-- **Artin–Schreier Stepanov auxiliary polynomial non-vanishing**: over a finite field $E$ of
prime characteristic $p$ and cardinality $|E| = p^d$ ($d \ge 2$), if $b \neq 0$,
$p (K + 1) < |E|$, and the coefficient polynomials $u_{l, j} \in E[X]$ have natural degree strictly
less than $K$ and are not all zero, then `Polynomial.artinSchreierAuxPoly p d a b u ≠ 0`. -/
theorem artinSchreierAuxPoly_ne_zero {E : Type*} [Field E] [Fintype E] (p d : ℕ) [Fact p.Prime]
    [CharP E p] (hcard : Fintype.card E = p ^ d) (hd : 2 ≤ d) {a b : E} (hb : b ≠ 0) {L K : ℕ}
    {u : Fin L → Fin p → E[X]} (hu_ne : ∃ l j, u l j ≠ 0)
    (hu_deg : ∀ l j, (u l j).natDegree < K) (hK : p * (K + 1) < Fintype.card E) :
    artinSchreierAuxPoly p d a b u ≠ 0 := by
  have hp_pos : 1 ≤ p := (Fact.out : p.Prime).pos
  have hK1 : 1 ≤ K := by obtain ⟨l₀, j₀, _⟩ := hu_ne; have := hu_deg l₀ j₀; omega
  set Q := p ^ d; set s := p ^ (d - 1)
  have hQ_eq : Fintype.card E = Q := hcard; rw [hQ_eq] at hK; intro hW0
  set A : Fin p → (E[X])[X] := fun j ↦ ∑ l : Fin L, monomial (l : ℕ) (u l j)
  obtain ⟨l₀, j₀, hne₀⟩ := hu_ne
  have hA_ne : ∃ j, A j ≠ 0 := ⟨j₀, fun h0 ↦ hne₀ <| by
    have hc := congrArg (fun P ↦ P.coeff (l₀ : ℕ)) h0
    rw [coeff_sum_monomial_fin, coeff_zero] at hc; simpa [l₀.isLt] using hc⟩
  set xyP : (E[X])[X] := C X * X
  set deltaXYP : (E[X])[X] := C X * (C (C a) * X ^ 2 + C (C b)) - X * C (C a * X ^ 2 + C b)
  set M := asMulMatrix p xyP deltaXYP A
  have hdet_ne : M.det ≠ 0 := det_asMulMatrix_bivariate_ne_zero p hb hA_ne
  have hentry_deg (i k : Fin p) (m : ℕ) : ((M i k).coeff m).natDegree ≤ K + 1 := by
    have hmon (r n : ℕ) (q : E[X]) (hq : q.natDegree ≤ 2) :
        ((monomial r q).coeff n).natDegree ≤ 2 := by
      rw [coeff_monomial_apply]; split_ifs <;> [exact hq; simp]
    have hA_deg (j : Fin p) (n : ℕ) : ((A j).coeff n).natDegree ≤ K - 1 := by
      dsimp [A]; rw [coeff_sum_monomial_fin]
      split_ifs with hn <;> [exact Nat.le_sub_one_of_lt (hu_deg ⟨n, hn⟩ j); simp]
    have hxy_deg (n : ℕ) : (xyP.coeff n).natDegree ≤ 2 := by
      rw [show xyP = monomial 1 X by dsimp [xyP]; rw [← C_mul_X_pow_eq_monomial, pow_one]]
      exact hmon 1 n X (natDegree_X_le.trans (by omega))
    have hdelta_deg (n : ℕ) : (deltaXYP.coeff n).natDegree ≤ 2 := by
      have hCX (c : E) : (C c * X : E[X]).natDegree ≤ 2 :=
        ((natDegree_C_mul_le c X).trans natDegree_X_le).trans (by omega)
      rw [show deltaXYP = monomial 2 (C a * X) + monomial 0 (C b * X) -
          monomial 1 (C a * X ^ 2 + C b) by
        dsimp [deltaXYP]; simp only [← C_mul_X_pow_eq_monomial, pow_one, C_mul]; ring,
        coeff_sub, coeff_add]
      exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans
        (max_le (hmon 2 n _ (hCX a)) (hmon 0 n _ (hCX b))))
        (hmon 1 n _ (natDegree_C_mul_X_sq_add_C_le a b)))
    dsimp [M, asMulMatrix]; rw [finsetSum_coeff]
    refine (natDegree_sum_le _ _).trans ?_; rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun j _ ↦ ?_⟩
    dsimp only [Function.comp_apply]; rw [coeff_add, coeff_add]
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
    · split_ifs <;> [exact (natDegree_coeff_mul_le hxy_deg (hA_deg j) m).trans (by omega); simp]
    · split_ifs <;> [exact (natDegree_coeff_mul_le hxy_deg (hA_deg j) m).trans (by omega); simp]
    · split_ifs <;> [exact (natDegree_coeff_mul_le hdelta_deg (hA_deg j) m).trans (by omega); simp]
  have hdet_deg (m : ℕ) : (M.det.coeff m).natDegree < Q := by
    rw [Matrix.det_apply, finsetSum_coeff]
    refine ((natDegree_sum_le _ _).trans ?_).trans_lt hK; rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun σ _ ↦ ?_⟩
    have hsign : ((Equiv.Perm.sign σ • ∏ i, M (σ i) i).coeff m).natDegree ≤
        ((∏ i, M (σ i) i).coeff m).natDegree := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    have hprod := natDegree_coeff_finset_prod_le Finset.univ (fun i ↦ M (σ i) i)
      (fun i _ n ↦ hentry_deg (σ i) i n) m
    exact hsign.trans (by simpa [Finset.card_fin] using hprod)
  set evQ : (E[X])[X] →+* E[X] := evalRingHom (X ^ Q)
  set ι : E[X] →+* RatFunc E := algebraMap E[X] (RatFunc E)
  set ψ : (E[X])[X] →+* RatFunc E := ι.comp evQ
  set H := kloostermanTracePoly p d a b; set g : E[X] := C a * X ^ 2 + C b
  have hx_rf : ι X ≠ 0 := RatFunc.algebraMap_ne_zero X_ne_zero
  set z : RatFunc E := ι H / ι (X ^ s)
  set delta_rf : RatFunc E := (ι g ^ Q - ι (X ^ (Q - 1) * g)) / ι X ^ Q
  have hsp_eq_Q : s * p = Q := by
    dsimp [s, Q]; rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
  have hz_eq : z ^ p = z + delta_rf := by
    have hfrob := kloostermanTracePoly_pow_sub_shiftedKloostermanTracePoly p (by omega : 1 ≤ d) a b
    have hQs : Q - s + s = Q := Nat.sub_add_cancel (Nat.pow_le_pow_right hp_pos (Nat.sub_le d 1))
    have hnum : ι H ^ p - ι (X ^ (Q - s) * H) = ι g ^ Q - ι (X ^ (Q - 1) * g) := by
      simpa only [map_sub, map_pow, shiftedKloostermanTracePoly_def, g, H, Q] using congrArg ι hfrob
    dsimp [z, delta_rf]
    rw [div_pow, show ι (X ^ s) ^ p = ι X ^ Q by rw [map_pow, ← pow_mul, hsp_eq_Q],
      show ι H / ι (X ^ s) = ι (X ^ (Q - s) * H) / ι X ^ Q by
        rw [map_mul, map_pow, map_pow, show ι X ^ Q = ι X ^ (Q - s) * ι X ^ s by
          rw [← pow_add, hQs], mul_div_mul_left _ _ (pow_ne_zero _ hx_rf)],
      ← add_div, eq_div_iff (pow_ne_zero Q hx_rf), div_mul_cancel₀ _ (pow_ne_zero Q hx_rf)]
    linear_combination hnum
  have hxy_ev : ψ xyP = ι X * ι X ^ Q := by
    change ι ((C X * X : (E[X])[X]).eval (X ^ Q)) = _
    rw [eval_mul, eval_C, eval_X, map_mul, map_pow]
  have hdelta_ev : ψ deltaXYP = ψ xyP * delta_rf := by
    have hgQ : C a * (X ^ Q : E[X]) ^ 2 + C b = g ^ Q := by
      rw [← hQ_eq, ← FiniteField.Polynomial.expand_card g]
      simp only [g, map_add, map_mul, map_pow, expand_C, expand_X]
    have hXQ : (X : E[X]) ^ Q = X * X ^ (Q - 1) := by
      have h1Q : 1 + (Q - 1) = Q := by have := Nat.one_le_pow d p hp_pos; omega
      conv_lhs => rw [← h1Q, pow_add, pow_one]
    have hev : evQ deltaXYP = X * (g ^ Q - X ^ (Q - 1) * g) := by
      have h1 : evQ deltaXYP = X * (C a * (X ^ Q) ^ 2 + C b) - X ^ Q * g := by
        dsimp [evQ, deltaXYP, g]; simp [eval_sub, eval_mul, eval_add, eval_pow]
      rw [h1, hgQ, hXQ]; ring
    change ι (evQ deltaXYP) = ψ xyP * delta_rf
    rw [hev, hxy_ev, map_mul, map_sub, map_pow]
    dsimp [delta_rf]
    rw [mul_assoc (ι X), mul_div_cancel₀ _ (pow_ne_zero Q hx_rf)]
  have hphi_zero : ∑ j : Fin p, ψ (A j) * z ^ (j : ℕ) = 0 := by
    have hW_rf : ι (artinSchreierAuxPoly p d a b u) =
        ι X ^ ((p - 1) * s) * ∑ j : Fin p, ψ (A j) * z ^ (j : ℕ) := by
      rw [artinSchreierAuxPoly_def, map_sum]; simp_rw [map_sum]
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hAj : ψ (A j) = ∑ l : Fin L, ι (u l j) * ι X ^ ((l : ℕ) * Q) := by
        change ι ((∑ l : Fin L, monomial (l : ℕ) (u l j)).eval (X ^ Q)) = _
        rw [eval_finsetSum, map_sum]; exact Finset.sum_congr rfl fun l _ ↦ by
          rw [eval_monomial, map_mul, map_pow, map_pow, ← pow_mul, mul_comm Q (l : ℕ)]
      rw [hAj, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      dsimp [z, H]
      have hexp_s : (p - 1 - (j : ℕ)) * s + (j : ℕ) * s = (p - 1) * s := by
        rw [← add_mul, Nat.sub_add_cancel (Nat.le_sub_one_of_lt j.isLt)]
      have hxs_cancel : ι X ^ ((p - 1) * s) * (ι H / ι (X ^ s)) ^ (j : ℕ) =
          ι H ^ (j : ℕ) * ι X ^ ((p - 1 - (j : ℕ)) * s) := by
        rw [div_pow, map_pow, ← pow_mul, mul_comm s (j : ℕ), ← hexp_s, pow_add,
          mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hx_rf), mul_comm]
      rw [map_mul, map_mul, map_pow, map_pow, pow_add]
      linear_combination -(ι (u l j) * ι X ^ ((l : ℕ) * Q)) * hxs_cancel
    rw [hW0, map_zero] at hW_rf
    exact (mul_eq_zero.mp hW_rf.symm).resolve_left (pow_ne_zero _ hx_rf)
  have hmulVec_zero : Matrix.mulVec (M.map ψ) (fun k : Fin p ↦ z ^ (k : ℕ)) = 0 := by
    ext i; rw [Pi.zero_apply, Matrix.mulVec, dotProduct]
    rw [show M.map ψ = asMulMatrix p (ψ xyP) (ψ xyP * delta_rf) (fun j ↦ ψ (A j)) by
      rw [map_asMulMatrix, hdelta_ev],
      sum_asMulMatrix_mul_pow (ψ xyP) delta_rf (fun j ↦ ψ (A j)) hz_eq i, hphi_zero, mul_zero]
  have hv0 : (fun k : Fin p ↦ z ^ (k : ℕ)) ⟨0, hp_pos⟩ ∈ nonZeroDivisors (RatFunc E) := by simp
  have hdet_rf_zero : ψ M.det = 0 := by
    simpa only [RingHom.mapMatrix_apply] using (ψ.map_det M).trans
      (Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hmulVec_zero hv0)
  have hev_det_zero : M.det.eval (X ^ Q) = 0 :=
    RatFunc.algebraMap_injective E (by rw [map_zero]; exact hdet_rf_zero)
  exact hdet_ne (eq_of_eval_X_pow_eq hdet_deg
    (fun _ ↦ by rw [coeff_zero, natDegree_zero]; positivity) (by simpa using hev_det_zero))

/-- Non-vanishing of `Polynomial.shiftedArtinSchreierAuxPoly`: under the same hypotheses as
`Polynomial.artinSchreierAuxPoly_ne_zero`, the shifted auxiliary polynomial is also nonzero. -/
theorem shiftedArtinSchreierAuxPoly_ne_zero {E : Type*} [Field E] [Fintype E] (p d : ℕ)
    [Fact p.Prime] [CharP E p] (hcard : Fintype.card E = p ^ d) (hd : 2 ≤ d) {a b : E}
    (hb : b ≠ 0) {L K : ℕ} {u : Fin L → Fin p → E[X]} (hu_ne : ∃ l j, u l j ≠ 0)
    (hu_deg : ∀ l j, (u l j).natDegree < K) (hK : p * (K + 1) < Fintype.card E) :
    shiftedArtinSchreierAuxPoly p d a b u ≠ 0 :=
  shiftedArtinSchreierAuxPoly_eq_X_pow_mul (Fact.out : p.Prime).pos d a b u ▸
    mul_ne_zero (pow_ne_zero _ X_ne_zero)
      (artinSchreierAuxPoly_ne_zero p d hcard hd hb hu_ne hu_deg hK)
end ArtinSchreierNonVanishing

end Polynomial
