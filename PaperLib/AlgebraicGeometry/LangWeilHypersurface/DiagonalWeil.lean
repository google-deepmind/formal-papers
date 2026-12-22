module

public import PaperLib.NumberTheory.MulChar.MultiJacobi
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import PaperLib.NumberTheory.GaussSum.TraceExponentialSum
import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality

/-!
# Multi-Character Jacobi Sums and Weil's Diagonal Hypersurface Formulas

Multi-character Jacobi sums, diagonal multivariate polynomials, Gauss-sum factorizations and exact
Weil norms over finite fields, power-residue character expansions, and Weil's diagonal hypersurface
point-counting formulas and square-root error bounds.

## Main declarations

- `MulChar.multiJacobiSum`, `MulChar.multiJacobiSumZero`, `MvPolynomial.diagonalPoly`.
- `MulChar.gaussSum_prod_mul_multiJacobiSum`, `MulChar.norm_multiJacobiSum`,
  `MulChar.norm_multiJacobiSum_le`, `MulChar.card_mul_multiJacobiSumZero_eq_prod_gaussSum`,
  `MulChar.norm_multiJacobiSumZero`.
- `MulChar.nontrivialPowEqOneFinset`, `MulChar.one_add_sum_nontrivialPowEqOneFinset`,
  `MulChar.diagonalCharTuples`, `MulChar.card_diagonal_eq_const_ne_zero`,
  `MulChar.card_diagonal_eq_zero`, `MulChar.abs_card_diagonal_eq_const_sub_pow_le`,
  `MulChar.abs_card_diagonal_eq_zero_sub_pow_le`.

## References

* Victor Y. Wang, *Prime Hasse principles via Diophantine second moments*, arXiv:2304.08674
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace MulChar

variable {R R' : Type*} [CommRing R] [Fintype R] [CommRing R']

private lemma multiJacobiSum_eq_sum_ite [DecidableEq R] {m : ℕ} (χ : Fin m → MulChar R R') :
    multiJacobiSum χ = ∑ x : Fin m → R, if ∑ i, x i = 1 then ∏ i, χ i (x i) else 0 := by
  rw [multiJacobiSum_def, multiJacobiFiber_def, sum_filter]

/-- At `m = 0` in a nontrivial finite commutative ring `R`, `multiJacobiSum χ = 0`. -/
@[simp, grind =]
lemma multiJacobiSum_zero [Nontrivial R] (χ : Fin 0 → MulChar R R') : multiJacobiSum χ = 0 := by
  classical rw [multiJacobiSum_def, multiJacobiFiber_def]; simp

/-- At `m = 1`, `multiJacobiSum χ = 1`. -/
@[grind =]
lemma multiJacobiSum_one (χ : Fin 1 → MulChar R R') : multiJacobiSum χ = 1 := by
  classical
  rw [multiJacobiSum_eq_sum_ite, ← Equiv.sum_comp (Equiv.funUnique (Fin 1) R).symm]
  simp [MulChar.map_one]

/-- For `m = 2`, `multiJacobiSum ![χ₀, χ₁]` agrees with Mathlib's `jacobiSum χ₀ χ₁`. -/
@[simp, grind =]
theorem multiJacobiSum_two_eq_jacobiSum {S : Type*} [CommRing S] (χ₀ χ₁ : MulChar R S) :
    multiJacobiSum ![χ₀, χ₁] = jacobiSum χ₀ χ₁ := by
  classical
  rw [multiJacobiSum_def, multiJacobiFiber_def, jacobiSum]
  refine sum_bij (fun x _ ↦ x 0) (fun _ _ ↦ mem_univ _) (fun x₁ hx₁ x₂ hx₂ h0 ↦ ?_)
    (fun a _ ↦ ⟨![a, 1 - a], mem_filter.mpr ⟨mem_univ _, by rw [Fin.sum_univ_two]; simp⟩, rfl⟩)
    (fun x hx ↦ ?_)
  · have h1 := (mem_filter.mp hx₁).2; have h2 := (mem_filter.mp hx₂).2
    rw [Fin.sum_univ_two] at h1 h2
    ext i; fin_cases i <;> [exact h0; (dsimp; linear_combination h1 - h2 - h0)]
  · have h1 := (mem_filter.mp hx).2; rw [Fin.sum_univ_two] at h1
    rw [Fin.prod_univ_two, show x 1 = 1 - x 0 by linear_combination h1]; rfl

/-- Compatibility of `multiJacobiSum` with ring homomorphisms on the target ring. -/
@[simp, grind =]
theorem ringHom_map_multiJacobiSum {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    {m : ℕ} (χ : Fin m → MulChar R S) :
    f (multiJacobiSum χ) = multiJacobiSum (fun i ↦ (χ i).ringHomComp f) := by
  classical
  rw [multiJacobiSum_def, multiJacobiFiber_def, multiJacobiSum_def, multiJacobiFiber_def, map_sum]
  exact sum_congr rfl fun _ _ ↦ by rw [map_prod]; rfl

private lemma sum_hyperplane_ite_comp_perm [DecidableEq R] {m : ℕ} (χ : Fin m → MulChar R R')
    (σ : Equiv.Perm (Fin m)) (c : R) :
    (∑ x : Fin m → R, if ∑ i, x i = c then ∏ i, (χ ∘ σ) i (x i) else 0) =
      ∑ x : Fin m → R, if ∑ i, x i = c then ∏ i, χ i (x i) else 0 := by
  refine Fintype.sum_equiv (Equiv.piCongrLeft' (fun _ ↦ R) σ) _ _ fun x ↦ ?_
  rw [show ∑ i, Equiv.piCongrLeft' (fun _ ↦ R) σ x i = ∑ i, x i by
      simpa [Equiv.piCongrLeft'_apply] using Equiv.sum_comp σ.symm x,
    ← Equiv.prod_comp σ (fun i ↦ χ i (Equiv.piCongrLeft' (fun _ ↦ R) σ x i))]
  simp [Equiv.piCongrLeft'_apply]

/-- Permutation invariance of `multiJacobiSum` under `Equiv.Perm (Fin m)`. -/
theorem multiJacobiSum_comp_perm {m : ℕ} (χ : Fin m → MulChar R R') (σ : Equiv.Perm (Fin m)) :
    multiJacobiSum (χ ∘ σ) = multiJacobiSum χ := by
  classical
  rw [multiJacobiSum_eq_sum_ite, multiJacobiSum_eq_sum_ite]
  exact sum_hyperplane_ite_comp_perm χ σ 1

/-- The zero-hyperplane multi-character Jacobi sum `J₀(χ₀, ..., χ_{m-1})` over `∑ i, x i = 0`. -/
noncomputable def multiJacobiSumZero {m : ℕ} (χ : Fin m → MulChar R R') : R' := by
  classical exact ∑ x ∈ {x : Fin m → R | ∑ i, x i = 0}, ∏ i, χ i (x i)

/-- Unfolding formula for the zero-hyperplane multi-character Jacobi sum `multiJacobiSumZero`. -/
lemma multiJacobiSumZero_def [DecidableEq R] {m : ℕ} (χ : Fin m → MulChar R R') :
    multiJacobiSumZero χ = ∑ x ∈ {x : Fin m → R | ∑ i, x i = 0}, ∏ i, χ i (x i) := by
  unfold multiJacobiSumZero; congr 1; ext x; simp

private lemma multiJacobiSumZero_eq_sum_ite [DecidableEq R] {m : ℕ} (χ : Fin m → MulChar R R') :
    multiJacobiSumZero χ = ∑ x : Fin m → R, if ∑ i, x i = 0 then ∏ i, χ i (x i) else 0 := by
  rw [multiJacobiSumZero_def, sum_filter]

/-- At `m = 0`, `multiJacobiSumZero χ = 1`. -/
@[simp, grind =]
lemma multiJacobiSumZero_zero (χ : Fin 0 → MulChar R R') : multiJacobiSumZero χ = 1 := by
  classical rw [multiJacobiSumZero_eq_sum_ite]; simp

/-- At `m = 1` in a nontrivial finite commutative ring `R`, `multiJacobiSumZero χ = 0`. -/
@[simp, grind =]
lemma multiJacobiSumZero_one [Nontrivial R] (χ : Fin 1 → MulChar R R') :
    multiJacobiSumZero χ = 0 := by
  classical
  rw [multiJacobiSumZero_eq_sum_ite, ← Equiv.sum_comp (Equiv.funUnique (Fin 1) R).symm]; simp

/-- Compatibility of `multiJacobiSumZero` with ring homomorphisms on the target ring. -/
@[simp, grind =]
theorem ringHom_map_multiJacobiSumZero {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    {m : ℕ} (χ : Fin m → MulChar R S) :
    f (multiJacobiSumZero χ) = multiJacobiSumZero (fun i ↦ (χ i).ringHomComp f) := by
  classical
  rw [multiJacobiSumZero_def, multiJacobiSumZero_def, map_sum]
  exact sum_congr rfl fun _ _ ↦ by rw [map_prod]; rfl

/-- Permutation invariance of `multiJacobiSumZero` under `Equiv.Perm (Fin m)`. -/
theorem multiJacobiSumZero_comp_perm {m : ℕ} (χ : Fin m → MulChar R R') (σ : Equiv.Perm (Fin m)) :
    multiJacobiSumZero (χ ∘ σ) = multiJacobiSumZero χ := by
  classical
  rw [multiJacobiSumZero_eq_sum_ite, multiJacobiSumZero_eq_sum_ite]
  exact sum_hyperplane_ite_comp_perm χ σ 0

end MulChar

namespace MvPolynomial

/-- The diagonal multivariate polynomial `∑ i : Fin m, C (c i) * X i ^ d i`. -/
noncomputable def diagonalPoly {R : Type*} [CommSemiring R] {m : ℕ} (c : Fin m → R)
    (d : Fin m → ℕ) : MvPolynomial (Fin m) R := ∑ i : Fin m, C (c i) * X i ^ d i

/-- Unfolding formula for the diagonal polynomial `MvPolynomial.diagonalPoly`. -/
lemma diagonalPoly_def {R : Type*} [CommSemiring R] {m : ℕ} (c : Fin m → R) (d : Fin m → ℕ) :
    diagonalPoly c d = ∑ i : Fin m, C (c i) * X i ^ d i := rfl

/-- Pointwise evaluation of `MvPolynomial.diagonalPoly`. -/
@[simp, grind =]
lemma eval_diagonalPoly {R : Type*} [CommSemiring R] {m : ℕ} (c : Fin m → R) (d : Fin m → ℕ)
    (x : Fin m → R) : eval x (diagonalPoly c d) = ∑ i, c i * x i ^ d i := by simp [diagonalPoly_def]

/-- Algebra evaluation of `MvPolynomial.diagonalPoly`. -/
@[simp, grind =]
lemma aeval_diagonalPoly {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] {m : ℕ}
    (c : Fin m → R) (d : Fin m → ℕ) (x : Fin m → A) :
    aeval x (diagonalPoly c d) = ∑ i, algebraMap R A (c i) * x i ^ d i := by simp [diagonalPoly_def]

/-- Coefficient ring homomorphism action on `MvPolynomial.diagonalPoly`. -/
@[simp, grind =]
lemma map_diagonalPoly {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) {m : ℕ}
    (c : Fin m → R) (d : Fin m → ℕ) :
    map f (diagonalPoly c d) = diagonalPoly (fun i ↦ f (c i)) d := by simp [diagonalPoly_def]

/-- When every exponent `d i` equals `d₀`, `diagonalPoly c d` is homogeneous of degree `d₀`. -/
theorem isHomogeneous_diagonalPoly_of_forall_eq {R : Type*} [CommSemiring R] {m d₀ : ℕ}
    (c : Fin m → R) {d : Fin m → ℕ} (hd : ∀ i, d i = d₀) :
    (diagonalPoly c d).IsHomogeneous d₀ :=
  IsHomogeneous.sum _ _ _ fun i _ ↦ hd i ▸ isHomogeneous_C_mul_X_pow (c i) i d₀

end MvPolynomial

namespace MulChar

section GaussFactorization

private lemma prod_apply_of_isUnit {M S : Type*} [CommMonoid M] [CommMonoidWithZero S] {ι : Type*}
    (s : Finset ι) (χ : ι → MulChar M S) {a : M} (ha : IsUnit a) :
    (∏ i ∈ s, χ i) a = ∏ i ∈ s, χ i a := by
  classical
  induction s using Finset.induction with
  | empty => rw [prod_empty, prod_empty, one_apply ha]
  | insert i s hi ih => rw [prod_insert hi, mul_apply, ih, prod_insert hi]

private lemma prod_apply_of_nonempty {M S : Type*} [CommMonoid M] [CommMonoidWithZero S] {ι : Type*}
    {s : Finset ι} (hs : s.Nonempty) (χ : ι → MulChar M S) (a : M) :
    (∏ i ∈ s, χ i) a = ∏ i ∈ s, χ i a := by
  by_cases ha : IsUnit a
  · exact prod_apply_of_isUnit s χ ha
  · obtain ⟨i₀, hi₀⟩ := hs
    rw [map_nonunit _ ha]; exact (prod_eq_zero hi₀ (map_nonunit (χ i₀) ha)).symm

private lemma addChar_map_sum {A M : Type*} [AddCommMonoid A] [CommMonoid M] {ι : Type*}
    (ψ : AddChar A M) (s : Finset ι) (f : ι → A) : ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [sum_empty, prod_empty, AddChar.map_zero_eq_one]
  | insert i s hi ih => rw [sum_insert hi, AddChar.map_add_eq_mul, ih, prod_insert hi]

private lemma exists_primAddChar (F : Type*) [Field F] [Finite F] :
    ∃ ψ : AddChar F ℂ, ψ.IsPrimitive := by
  obtain ⟨p, _⟩ := CharP.exists F; have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  exact ⟨FiniteField.traceAddChar p F, FiniteField.isPrimitive_traceAddChar p F⟩

private lemma norm_apply_eq_one {F : Type*} [Field F] [Finite F] (χ : MulChar F ℂ)
    {x : F} (hx : x ≠ 0) : ‖χ x‖ = 1 := by
  classical
  cases nonempty_fintype F
  exact Complex.norm_eq_one_of_pow_eq_one (n := Fintype.card Fˣ)
    (by rw [show x = (Units.mk0 x hx : F) from rfl, ← χ.pow_apply_coe, χ.pow_card_eq_one,
      one_apply_coe]) Fintype.card_ne_zero

private lemma sum_hyperplane_mul_of_ne_zero {F S : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CommRing S] {m : ℕ} (χ : Fin m → MulChar F S) {s : F} (hs : s ≠ 0) :
    (∑ x : Fin m → F, if ∑ i, x i = s then ∏ i, χ i (x i) else 0) =
      (∏ i, χ i s) * multiJacobiSum χ := by
  rw [multiJacobiSum_eq_sum_ite, mul_sum,
    ← (Equiv.piCongrRight fun _ : Fin m ↦ Equiv.mulLeft₀ s hs).sum_comp]
  refine sum_congr rfl fun z _ ↦ ?_
  have hzsum : (∑ i : Fin m, s * z i = s) ↔ ∑ i, z i = 1 := by
    rw [← mul_sum]
    exact ⟨fun h ↦ mul_left_cancel₀ hs (h.trans (mul_one s).symm), fun h ↦ by rw [h, mul_one]⟩
  change (if ∑ i, s * z i = s then ∏ i, χ i (s * z i) else 0) = _
  by_cases hz1 : ∑ i, z i = 1
  · rw [ite_eq_left (hzsum.mpr hz1), ite_eq_left hz1, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ ↦ map_mul (χ i) s (z i)
  · rw [ite_eq_right (mt hzsum.mp hz1), ite_eq_right hz1, mul_zero]

variable {F R' : Type*} [Field F] [Fintype F]

/-- If `∏ i, χ i ≠ 1`, then `multiJacobiSumZero χ = 0` over an integral domain `R'`. -/
theorem multiJacobiSumZero_eq_zero_of_prod_ne_one [CommRing R'] [IsDomain R'] {m : ℕ}
    {χ : Fin m → MulChar F R'} (hprod : ∏ i, χ i ≠ 1) : multiJacobiSumZero χ = 0 := by
  classical
  obtain ⟨u, hu⟩ := ne_one_iff.mp hprod
  refine eq_zero_of_mul_eq_self_left hu ?_
  rw [multiJacobiSumZero_eq_sum_ite, mul_sum]
  let e : (Fin m → F) ≃ (Fin m → F) := Equiv.piCongrRight fun _ ↦ Equiv.mulLeft₀ (u : F) u.ne_zero
  conv_rhs => rw [← e.sum_comp]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [show (∑ i, e x i = 0) ↔ ∑ i, x i = 0 by
    rw [show ∑ i, e x i = (u : F) * ∑ i, x i by simp [e, mul_sum], mul_eq_zero,
      or_iff_right u.ne_zero]]
  split_ifs
  · rw [prod_apply_of_isUnit univ χ u.isUnit, ← prod_mul_distrib]
    exact prod_congr rfl fun _ _ ↦ by simp [e, map_mul]
  · rw [mul_zero]

/-- Convolution recurrence for `multiJacobiSum (Fin.snoc χ_init χ_last)` (`∏ i, χ_init i ≠ 1`). -/
theorem multiJacobiSum_snoc [CommRing R'] [IsDomain R'] {m : ℕ} (hm : 1 ≤ m)
    {χ_init : Fin m → MulChar F R'} (hprod : ∏ i, χ_init i ≠ 1) (χ_last : MulChar F R') :
    multiJacobiSum (Fin.snoc χ_init χ_last) =
      multiJacobiSum χ_init * jacobiSum (∏ i, χ_init i) χ_last := by
  classical
  let χ' : Fin (m + 1) → MulChar F R' := Fin.snoc χ_init χ_last
  change multiJacobiSum χ' = multiJacobiSum χ_init * jacobiSum (∏ i, χ_init i) χ_last
  rw [multiJacobiSum_eq_sum_ite, ← (Fin.snocEquiv fun _ : Fin (m + 1) ↦ F).sum_comp,
    Fintype.sum_prod_type]
  have hne : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, mem_univ _⟩
  simp_rw [show ∀ a : F, (∑ y : Fin m → F,
      if ∑ i : Fin (m + 1), (Fin.snocEquiv fun _ : Fin (m + 1) ↦ F) (a, y) i = 1 then
        ∏ i : Fin (m + 1), χ' i ((Fin.snocEquiv fun _ : Fin (m + 1) ↦ F) (a, y) i) else 0) =
      multiJacobiSum χ_init * ((∏ i, χ_init i) (1 - a) * χ_last a) from fun a ↦ by
    simp_rw [show ∀ y : Fin m → F,
        (if ∑ i : Fin (m + 1), (Fin.snocEquiv fun _ : Fin (m + 1) ↦ F) (a, y) i = 1 then
          ∏ i : Fin (m + 1), χ' i ((Fin.snocEquiv fun _ : Fin (m + 1) ↦ F) (a, y) i) else 0) =
        (if ∑ i : Fin m, y i = 1 - a then ∏ i : Fin m, χ_init i (y i) else 0) * χ_last a from
      fun y ↦ by
        rw [show (∑ i : Fin (m + 1), (Fin.snocEquiv fun _ : Fin (m + 1) ↦ F) (a, y) i = 1) ↔
            ∑ i : Fin m, y i = 1 - a by
          rw [Fin.snocEquiv_apply, Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc,
            Fin.snoc_last]; exact ⟨eq_sub_of_add_eq, fun h ↦ by linear_combination h⟩,
          Fin.snocEquiv_apply, Fin.prod_univ_castSucc]
        simp only [χ', Fin.snoc_castSucc, Fin.snoc_last]; split_ifs <;> simp, ← sum_mul]
    by_cases hs0 : 1 - a = 0
    · rw [hs0, ← multiJacobiSumZero_eq_sum_ite, multiJacobiSumZero_eq_zero_of_prod_ne_one hprod,
        prod_apply_of_nonempty hne χ_init 0,
        prod_eq_zero (mem_univ ⟨0, hm⟩) (χ_init ⟨0, hm⟩).map_zero, zero_mul, mul_zero]
    · rw [sum_hyperplane_mul_of_ne_zero χ_init hs0, prod_apply_of_nonempty hne χ_init (1 - a)]
      ring, ← mul_sum, jacobiSum_comm (∏ i, χ_init i) χ_last, jacobiSum, mul_comm (χ_last _)]

/-- Exact Weil archimedean norm of `multiJacobiSum χ` (`1 ≤ m`, `∀ i, χ i ≠ 1`, `∏ i, χ i ≠ 1`). -/
theorem norm_multiJacobiSum {m : ℕ} (hm : 1 ≤ m) {χ : Fin m → MulChar F ℂ}
    (hχ : ∀ i, χ i ≠ 1) (hprod : ∏ i, χ i ≠ 1) :
    ‖multiJacobiSum χ‖ = Real.sqrt (Fintype.card F) ^ (m - 1) := by
  obtain ⟨ψ, hψ⟩ := exists_primAddChar F
  have hid := congrArg norm (gaussSum_prod_mul_multiJacobiSum hprod ψ)
  rw [norm_mul, norm_prod, TauCeti.norm_gaussSum hprod hψ,
    prod_congr rfl fun i _ ↦ TauCeti.norm_gaussSum (hχ i) hψ, prod_const, card_fin] at hid
  apply mul_left_cancel₀ (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Fintype.card_pos (α := F))))
  rw [hid, ← pow_succ', Nat.sub_add_cancel hm]

/-- Real-power (`rpow`) form of Weil's archimedean norm of `multiJacobiSum`. -/
theorem norm_multiJacobiSum_eq_rpow {m : ℕ} (hm : 1 ≤ m) {χ : Fin m → MulChar F ℂ}
    (hχ : ∀ i, χ i ≠ 1) (hprod : ∏ i, χ i ≠ 1) :
    ‖multiJacobiSum χ‖ = (Fintype.card F : ℝ) ^ (((m : ℝ) - 1) / 2) := by
  rw [norm_multiJacobiSum hm hχ hprod, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_sub hm, Nat.cast_one]; ring_nf

/-- Zero-hyperplane reduction of `multiJacobiSumZero χ` to `Fin.tail χ` when `∏ i, χ i = 1`. -/
theorem multiJacobiSumZero_eq_card_sub_one_mul [CommRing R'] {m : ℕ} (hm : 1 ≤ m)
    {χ : Fin (m + 1) → MulChar F R'} (hprod : ∏ i, χ i = 1) :
    multiJacobiSumZero χ =
      ((Fintype.card F : R') - 1) * χ 0 (-1) * multiJacobiSum (Fin.tail χ) := by
  classical
  have hne : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, mem_univ _⟩
  have htail_eq : ∏ i : Fin m, Fin.tail χ i = (χ 0)⁻¹ := eq_inv_of_mul_eq_one_right
    (by simpa [Fin.tail] using (Fin.prod_univ_succ χ).symm.trans hprod)
  rw [multiJacobiSumZero_eq_sum_ite, ← (Fin.consEquiv fun _ : Fin (m + 1) ↦ F).sum_comp,
    Fintype.sum_prod_type]
  simp_rw [show ∀ a : F, (∑ y : Fin m → F,
      if ∑ i : Fin (m + 1), (Fin.consEquiv fun _ : Fin (m + 1) ↦ F) (a, y) i = 0 then
        ∏ i : Fin (m + 1), χ i ((Fin.consEquiv fun _ : Fin (m + 1) ↦ F) (a, y) i) else 0) =
      if a = 0 then 0 else χ 0 (-1) * multiJacobiSum (Fin.tail χ) from fun a ↦ by
    by_cases ha0 : a = 0
    · subst ha0; rw [ite_eq_left rfl]; refine sum_eq_zero fun y _ ↦ ?_
      split_ifs
      · rw [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, (χ 0).map_zero, zero_mul]
      · rfl
    · rw [ite_eq_right ha0]
      simp_rw [show ∀ y : Fin m → F,
          (if ∑ i : Fin (m + 1), (Fin.consEquiv fun _ : Fin (m + 1) ↦ F) (a, y) i = 0 then
            ∏ i : Fin (m + 1), χ i ((Fin.consEquiv fun _ : Fin (m + 1) ↦ F) (a, y) i) else 0) =
          χ 0 a * (if ∑ i : Fin m, y i = -a then ∏ i : Fin m, Fin.tail χ i (y i) else 0) from
        fun y ↦ by
          rw [show (∑ i : Fin (m + 1), (Fin.consEquiv fun _ : Fin (m + 1) ↦ F) (a, y) i = 0) ↔
              ∑ i : Fin m, y i = -a by
            rw [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]
            exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩,
            Fin.consEquiv_apply, Fin.prod_univ_succ]; split_ifs <;> simp [Fin.tail],
        ← mul_sum, sum_hyperplane_mul_of_ne_zero (Fin.tail χ) (neg_ne_zero.mpr ha0),
        ← prod_apply_of_nonempty hne (Fin.tail χ) (-a), htail_eq, ← mul_assoc, MulChar.inv_apply',
        ← map_mul, show a * (-a)⁻¹ = (-1 : F) by field_simp]]
  rw [← add_sum_erase univ _ (mem_univ (0 : F)), ite_eq_left rfl, zero_add,
    sum_congr rfl (fun _ ha ↦ ite_eq_right (mem_erase.mp ha).1), sum_const,
    card_erase_of_mem (mem_univ 0), card_univ, nsmul_eq_mul, Nat.cast_sub Fintype.card_pos,
    Nat.cast_one, mul_assoc]

/-- Zero-hyperplane Gauss-sum product formula for `multiJacobiSumZero χ` (`∏ i, χ i = 1`). -/
theorem card_mul_multiJacobiSumZero_eq_prod_gaussSum {m : ℕ} (hm : 2 ≤ m)
    {χ : Fin m → MulChar F ℂ} (hχ : ∀ i, χ i ≠ 1) (hprod : ∏ i, χ i = 1)
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) :
    (Fintype.card F : ℂ) * multiJacobiSumZero χ =
      ((Fintype.card F : ℂ) - 1) * ∏ i, gaussSum (χ i) ψ := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [multiJacobiSumZero_eq_card_sub_one_mul (by omega : 1 ≤ k + 1) hprod]
  have htail_eq : ∏ i : Fin (k + 1), Fin.tail χ i = (χ 0)⁻¹ := eq_inv_of_mul_eq_one_right
    (by simpa [Fin.tail] using (Fin.prod_univ_succ χ).symm.trans hprod)
  have hgt := htail_eq ▸ gaussSum_prod_mul_multiJacobiSum
    (htail_eq ▸ inv_ne_one.mpr (hχ 0)) ψ
  rw [Fin.prod_univ_succ]
  change (Fintype.card F : ℂ) * (((Fintype.card F : ℂ) - 1) * (χ 0) (-1) *
    multiJacobiSum (Fin.tail χ)) = ((Fintype.card F : ℂ) - 1) *
      (gaussSum (χ 0) ψ * ∏ i : Fin (k + 1), gaussSum (Fin.tail χ i) ψ)
  rw [← hgt, ← mul_assoc (gaussSum (χ 0) ψ), ← mul_gaussSum_inv_eq_gaussSum (χ 0)⁻¹,
    MulChar.inv_apply', inv_neg, inv_one, mul_left_comm (gaussSum (χ 0) ψ),
    gaussSum_mul_gaussSum_eq_card (hχ 0) hψ]; ring

/-- Exact Weil archimedean norm of `multiJacobiSumZero χ` (`2 ≤ m`, `∏ i, χ i = 1`). -/
theorem norm_multiJacobiSumZero {m : ℕ} (hm : 2 ≤ m) {χ : Fin m → MulChar F ℂ}
    (hχ : ∀ i, χ i ≠ 1) (hprod : ∏ i, χ i = 1) :
    ‖multiJacobiSumZero χ‖ =
      ((Fintype.card F : ℝ) - 1) * Real.sqrt (Fintype.card F) ^ (m - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [multiJacobiSumZero_eq_card_sub_one_mul (by omega : 1 ≤ k + 1) hprod, norm_mul, norm_mul]
  have hcard_ge : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [show ‖((Fintype.card F : ℂ) - 1)‖ = (Fintype.card F : ℝ) - 1 by
      rw [show ((Fintype.card F : ℂ) - 1) = (((Fintype.card F : ℝ) - 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hcard_ge)],
    norm_apply_eq_one _ (neg_ne_zero.mpr one_ne_zero), mul_one,
    norm_multiJacobiSum (by omega : 1 ≤ k + 1) (χ := Fin.tail χ) (fun i ↦ hχ i.succ)
      (eq_inv_of_mul_eq_one_right (by simpa [Fin.tail] using
        (Fin.prod_univ_succ χ).symm.trans hprod) ▸ inv_ne_one.mpr (hχ 0))]; simp

end GaussFactorization

section PowerResidueFinsets

/-- Finite `Fintype` structure on `MulChar F ℂ` over a finite field `F`. -/
noncomputable scoped instance instFintypeMulCharComplex (F : Type*) [Field F] [Fintype F] :
    Fintype (MulChar F ℂ) := Fintype.ofFinite _

/-- Nontrivial power-residue characters `{χ : MulChar F ℂ | χ ^ d = 1 ∧ χ ≠ 1}` of `F`. -/
noncomputable def nontrivialPowEqOneFinset (F : Type*) [Field F] [Fintype F] (d : ℕ) :
    Finset (MulChar F ℂ) := by classical exact {χ : MulChar F ℂ | χ ^ d = 1 ∧ χ ≠ 1}

/-- Unfolding formula for `nontrivialPowEqOneFinset F d` as a finite set of characters. -/
lemma nontrivialPowEqOneFinset_def (F : Type*) [Field F] [Fintype F] (d : ℕ) :
    nontrivialPowEqOneFinset F d = (Set.toFinite {χ : MulChar F ℂ | χ ^ d = 1 ∧ χ ≠ 1}).toFinset :=
  by unfold nontrivialPowEqOneFinset; classical ext χ; simp

/-- Membership characterization for `nontrivialPowEqOneFinset F d`. -/
@[simp, grind =]
lemma mem_nontrivialPowEqOneFinset_iff {F : Type*} [Field F] [Fintype F] {d : ℕ}
    {χ : MulChar F ℂ} : χ ∈ nontrivialPowEqOneFinset F d ↔ χ ^ d = 1 ∧ χ ≠ 1 := by
  unfold nontrivialPowEqOneFinset; classical simp

/-- Exact cardinality `(nontrivialPowEqOneFinset F d).card = Nat.gcd d (Fintype.card F - 1) - 1`. -/
theorem card_nontrivialPowEqOneFinset (F : Type*) [Field F] [Fintype F] (d : ℕ) :
    (nontrivialPowEqOneFinset F d).card = Nat.gcd d (Fintype.card F - 1) - 1 := by
  classical
  have : NeZero (Monoid.exponent Fˣ) := ⟨(Monoid.exponent_pos_of_exists (Fintype.card Fˣ)
    Fintype.card_pos fun _ ↦ pow_card_eq_one).ne'⟩
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent Fˣ) := hasEnoughRootsOfUnity_complex _
  let H := (subgroupOrderIsoSubgroupMulChar F ℂ (powMonoidHom d : Fˣ →* Fˣ).range).ofDual
  have hmem_H : ∀ χ : MulChar F ℂ, χ ∈ H ↔ χ ^ d = 1 := fun χ ↦ by
    simp [H, powMonoidHom_apply, ← pow_apply_coe, MulChar.ext_iff]
  let sFull : Finset (MulChar F ℂ) := {χ : MulChar F ℂ | χ ^ d = 1}
  rw [show nontrivialPowEqOneFinset F d = sFull.erase 1 by ext χ; simp [sFull, mem_erase, and_comm],
    card_erase_of_mem (by simp [sFull]), show sFull.card = Nat.card H from
      (Fintype.card_of_subtype sFull fun χ ↦ by simp [sFull, hmem_H]).symm.trans
        Nat.card_eq_fintype_card.symm, card_subgroupOrderIsoSubgroupMulChar,
    show Nat.card (Fˣ ⧸ (powMonoidHom d : Fˣ →* Fˣ).range) = _ from
      IsCyclic.index_powMonoidHom_range (G := Fˣ) d,
    Nat.card_eq_fintype_card, Fintype.card_units (α := F), Nat.gcd_comm]

/-- Degree upper bound `(nontrivialPowEqOneFinset F d).card ≤ d - 1` for `0 < d`. -/
theorem card_nontrivialPowEqOneFinset_le (F : Type*) [Field F] [Fintype F] {d : ℕ} (hd : 0 < d) :
    (nontrivialPowEqOneFinset F d).card ≤ d - 1 :=
  (card_nontrivialPowEqOneFinset F d).le.trans <|
    Nat.sub_le_sub_right (Nat.le_of_dvd hd (Nat.gcd_dvd_left _ _)) 1

/-- Nontrivial power-residue character tuples on `Fin (n + 1)` with trivial product character. -/
noncomputable def diagonalCharTuples (F : Type*) [Field F] [Fintype F] {n : ℕ}
    (d : Fin (n + 1) → ℕ) : Finset (Fin (n + 1) → MulChar F ℂ) := by
  classical exact {χ ∈ Fintype.piFinset (fun i ↦ nontrivialPowEqOneFinset F (d i)) | ∏ i, χ i = 1}

/-- Unfolding formula for `diagonalCharTuples F d` as a finite set of character tuples. -/
lemma diagonalCharTuples_def (F : Type*) [Field F] [Fintype F] {n : ℕ} (d : Fin (n + 1) → ℕ) :
    diagonalCharTuples F d = (Set.toFinite {χ : Fin (n + 1) → MulChar F ℂ |
      (∀ i, χ i ∈ nontrivialPowEqOneFinset F (d i)) ∧ ∏ i, χ i = 1}).toFinset := by
  unfold diagonalCharTuples; classical ext χ; simp [Fintype.mem_piFinset]

/-- Membership characterization for `diagonalCharTuples F d`. -/
@[simp, grind =]
lemma mem_diagonalCharTuples_iff {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {d : Fin (n + 1) → ℕ} {χ : Fin (n + 1) → MulChar F ℂ} :
    χ ∈ diagonalCharTuples F d ↔
      (∀ i, χ i ∈ nontrivialPowEqOneFinset F (d i)) ∧ ∏ i, χ i = 1 := by
  unfold diagonalCharTuples; classical simp [Fintype.mem_piFinset]

/-- Projection bound on `(diagonalCharTuples F d).card` via `Fin.init`. -/
theorem card_diagonalCharTuples_le_prod_gcd (F : Type*) [Field F] [Fintype F] {n : ℕ}
    (d : Fin (n + 1) → ℕ) : (diagonalCharTuples F d).card ≤
      ∏ i : Fin n, (Nat.gcd (d i.castSucc) (Fintype.card F - 1) - 1) := by
  classical
  refine (card_le_card_of_injOn (fun χ ↦ Fin.init χ)
    (fun _ hχ ↦ Fintype.mem_piFinset.mpr fun i ↦ (mem_diagonalCharTuples_iff.mp hχ).1 i.castSucc)
    fun χ₁ hχ₁ χ₂ hχ₂ hinit ↦ ?_).trans_eq <| Fintype.card_piFinset _ |>.trans
      (prod_congr rfl fun i _ ↦ card_nontrivialPowEqOneFinset F (d i.castSucc))
  dsimp only at hinit; rw [mem_coe, mem_diagonalCharTuples_iff] at hχ₁ hχ₂
  have hlast : ∀ χ : Fin (n + 1) → MulChar F ℂ, ∏ i, χ i = 1 →
      χ (Fin.last n) = (∏ i, Fin.init χ i)⁻¹ := fun χ hp ↦ eq_inv_of_mul_eq_one_right
    (by simpa [Fin.init] using (Fin.prod_univ_castSucc χ).symm.trans hp)
  rw [← Fin.snoc_init_self χ₁, ← Fin.snoc_init_self χ₂, hlast χ₁ hχ₁.2, hlast χ₂ hχ₂.2, hinit]

/-- Degree upper bound on `(diagonalCharTuples F d).card` when `0 < d i.castSucc` for all `i`. -/
theorem card_diagonalCharTuples_le_prod_sub_one (F : Type*) [Field F] [Fintype F] {n : ℕ}
    {d : Fin (n + 1) → ℕ} (hd : ∀ i : Fin n, 0 < d i.castSucc) :
    (diagonalCharTuples F d).card ≤ ∏ i : Fin n, (d i.castSucc - 1) :=
  (card_diagonalCharTuples_le_prod_gcd F d).trans <| Finset.prod_le_prod fun i _ ↦
    Nat.sub_le_sub_right (Nat.le_of_dvd (hd i) (Nat.gcd_dvd_left _ _)) 1

/-- Inclusion-exclusion identity for `(diagonalCharTuples F (fun _ ↦ d₀)).card` (`1 ≤ d₀`). -/
theorem gcd_mul_card_diagonalCharTuples_const (F : Type*) [Field F] [Fintype F] (n : ℕ)
    {d₀ : ℕ} (hd₀ : 1 ≤ d₀) :
    let e := Nat.gcd d₀ (Fintype.card F - 1)
    (e : ℤ) * ((diagonalCharTuples F (fun _ : Fin (n + 1) ↦ d₀)).card : ℤ) +
      (-1 : ℤ) ^ n * ((e : ℤ) - 1) = ((e : ℤ) - 1) ^ (n + 1) := by
  classical
  set e := Nat.gcd d₀ (Fintype.card F - 1)
  have he_pos : 1 ≤ e := Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (by omega))
  induction n with
  | zero =>
    rw [show diagonalCharTuples F (fun _ : Fin 1 ↦ d₀) = ∅ from eq_empty_iff_forall_notMem.mpr
      fun χ hχ ↦ (mem_nontrivialPowEqOneFinset_iff.mp ((mem_diagonalCharTuples_iff.mp hχ).1 0)).2
        (Fin.prod_univ_one χ ▸ (mem_diagonalCharTuples_iff.mp hχ).2), card_empty]; simp
  | succ k ih =>
    let P_prev := Fintype.piFinset (fun _ : Fin (k + 1) ↦ nontrivialPowEqOneFinset F d₀)
    have hbij : (diagonalCharTuples F (fun _ : Fin (k + 2) ↦ d₀)).card =
        (P_prev \ diagonalCharTuples F (fun _ : Fin (k + 1) ↦ d₀)).card :=
      (card_bij (fun η _ ↦ Fin.snoc η (∏ i : Fin (k + 1), η i)⁻¹)
        (fun η hη ↦ by
          rw [mem_sdiff, Fintype.mem_piFinset, mem_diagonalCharTuples_iff] at hη
          refine mem_diagonalCharTuples_iff.mpr ⟨fun j ↦ Fin.lastCases ?_ (fun i ↦ by
            rw [Fin.snoc_castSucc]; exact hη.1 i) j, by rw [Fin.prod_univ_castSucc]; simp⟩
          rw [Fin.snoc_last, mem_nontrivialPowEqOneFinset_iff]
          refine ⟨?_, inv_ne_one.mpr fun hp ↦ hη.2 ⟨hη.1, hp⟩⟩
          rw [inv_pow, ← Finset.prod_pow, prod_congr rfl fun i _ ↦
            (mem_nontrivialPowEqOneFinset_iff.mp (hη.1 i)).1, prod_const_one, inv_one])
        (fun _ _ _ _ hsnoc ↦ funext fun i ↦ by simpa using congrFun hsnoc i.castSucc)
        (fun χ hχ ↦ by
          rw [mem_diagonalCharTuples_iff] at hχ
          have hlast : χ (Fin.last (k + 1)) = (∏ i : Fin (k + 1), Fin.init χ i)⁻¹ :=
            eq_inv_of_mul_eq_one_right
              (by simpa [Fin.init] using (Fin.prod_univ_castSucc χ).symm.trans hχ.2)
          exact ⟨Fin.init χ, mem_sdiff.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ hχ.1 i.castSucc,
            fun hm ↦ (mem_nontrivialPowEqOneFinset_iff.mp (hχ.1 (Fin.last (k + 1)))).2
              (by rw [(mem_diagonalCharTuples_iff.mp hm).2, inv_one] at hlast; exact hlast)⟩,
            by rw [← hlast, Fin.snoc_init_self]⟩)).symm
    have hsum : ((diagonalCharTuples F (fun _ : Fin (k + 2) ↦ d₀)).card : ℤ) +
        ((diagonalCharTuples F (fun _ : Fin (k + 1) ↦ d₀)).card : ℤ) = ((e : ℤ) - 1) ^ (k + 1) := by
      rw [hbij, ← Nat.cast_add, card_sdiff_add_card_eq_card
        (fun _ hη ↦ Fintype.mem_piFinset.mpr (mem_diagonalCharTuples_iff.mp hη).1),
        Fintype.card_piFinset, prod_const, card_fin, Nat.cast_pow,
        card_nontrivialPowEqOneFinset F d₀, Nat.cast_sub he_pos, Nat.cast_one]
    rw [eq_sub_of_add_eq hsum]; linear_combination -ih

/-- Exact cardinality `(e - 1) * (e - 2)` of `diagonalCharTuples` for ternary uniform degree. -/
theorem card_diagonalCharTuples_three_const (F : Type*) [Field F] [Fintype F] {d₀ : ℕ}
    (hd₀ : 1 ≤ d₀) : (diagonalCharTuples F (fun _ : Fin 3 ↦ d₀)).card =
      (Nat.gcd d₀ (Fintype.card F - 1) - 1) * (Nat.gcd d₀ (Fintype.card F - 1) - 2) := by
  set e := Nat.gcd d₀ (Fintype.card F - 1)
  have he_pos : 1 ≤ e := Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (by omega))
  have hid := gcd_mul_card_diagonalCharTuples_const F 2 hd₀; dsimp only at hid
  rcases eq_or_lt_of_le he_pos with he1 | he2
  · rw [show (e : ℤ) - 1 = 0 by omega] at hid
    simp only [mul_zero, add_zero, zero_pow (by decide : 3 ≠ 0)] at hid
    rw [show (diagonalCharTuples F (fun _ : Fin 3 ↦ d₀)).card = 0 by
      exact_mod_cast (mul_eq_zero.mp hid).resolve_left (by omega), ← he1]
  · exact_mod_cast mul_left_cancel₀ (by omega : (e : ℤ) ≠ 0)
      (show (e : ℤ) * ((diagonalCharTuples F (fun _ : Fin 3 ↦ d₀)).card : ℤ) =
          (e : ℤ) * (((e - 1) * (e - 2) : ℕ) : ℤ) by
        rw [Nat.cast_mul, Nat.cast_sub he_pos, Nat.cast_sub he2]; push_cast; linear_combination hid)

end PowerResidueFinsets

section WeilDiagonalFormulas

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Power-residue character indicator identity for `{x : F // x ^ d = u}` (`0 < d`). -/
theorem one_add_sum_nontrivialPowEqOneFinset {d : ℕ} (hd : 0 < d) (u : F) :
    (Fintype.card {x : F // x ^ d = u} : ℂ) = 1 + ∑ χ ∈ nontrivialPowEqOneFinset F d, χ u := by
  classical
  by_cases hu0 : u = 0
  · subst hu0
    have : Unique {x : F // x ^ d = 0} := ⟨⟨0, zero_pow hd.ne'⟩, fun ⟨_, hx⟩ ↦
      Subtype.ext ((pow_eq_zero_iff hd.ne').mp hx)⟩
    rw [sum_eq_zero fun χ _ ↦ χ.map_zero, add_zero, Fintype.card_unique, Nat.cast_one]
  · let u₀ : Fˣ := Units.mk0 u hu0
    let sFull : Finset (MulChar F ℂ) := {χ : MulChar F ℂ | χ ^ d = 1}
    rw [show (1 : ℂ) + ∑ χ ∈ nontrivialPowEqOneFinset F d, χ u = ∑ χ ∈ sFull, χ u by
      rw [show sFull = insert (1 : MulChar F ℂ) (nontrivialPowEqOneFinset F d) by
          ext χ; simp only [sFull, mem_filter, mem_univ, true_and, mem_insert,
            mem_nontrivialPowEqOneFinset_iff]
          exact ⟨fun h ↦ by by_cases h1 : χ = 1 <;> simp [h, h1],
            fun h ↦ h.elim (fun h1 ↦ by rw [h1, one_pow]) And.left⟩,
        sum_insert (by simp), MulChar.one_apply (Ne.isUnit hu0)]]
    let P : Subgroup Fˣ := (powMonoidHom d : Fˣ →* Fˣ).range
    let Q := Fˣ ⧸ P
    have : NeZero (Monoid.exponent Q) := ⟨(Monoid.exponent_pos_of_exists (Nat.card Q) Nat.card_pos
      fun _ ↦ pow_card_eq_one').ne'⟩
    have : HasEnoughRootsOfUnity ℂ (Monoid.exponent Q) := hasEnoughRootsOfUnity_complex _
    let mkQ : Fˣ →* Q := QuotientGroup.mk' P
    have hbij_sum : ∑ χ ∈ sFull, χ u = ∑ φ : Q →* ℂˣ, (φ (mkQ u₀) : ℂ) :=
      (sum_bij (fun φ _ ↦ ofUnitHom (φ.comp mkQ)) (fun φ _ ↦ by
          simp only [sFull, mem_filter, mem_univ, true_and]; ext x
          rw [pow_apply_coe, one_apply_coe, ofUnitHom_coe, ← Units.val_pow_eq_pow_val, ← map_pow,
            MonoidHom.comp_apply, show mkQ (x ^ d) = 1 from (QuotientGroup.eq_one_iff _).mpr
              ⟨x, rfl⟩, map_one, Units.val_one])
        (fun _ _ _ _ h ↦ MonoidHom.ext fun q ↦ by
          obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective P q
          have hx := congrArg (· (x : F)) h; simp only [ofUnitHom_coe, MonoidHom.comp_apply] at hx
          exact Units.ext hx)
        (fun χ hχ ↦ by
          simp only [sFull, mem_filter, mem_univ, true_and] at hχ
          refine ⟨QuotientGroup.lift P χ.toUnitHom fun _ ⟨x, hx⟩ ↦ hx ▸ by
            rw [MonoidHom.mem_ker, powMonoidHom_apply, map_pow, Units.ext_iff,
              Units.val_pow_eq_pow_val, coe_toUnitHom, ← pow_apply_coe, hχ, one_apply_coe,
              Units.val_one], mem_univ _, ext fun x ↦ ?_⟩
          rw [ofUnitHom_coe, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
            QuotientGroup.lift_mk', coe_toUnitHom])
        (fun φ _ ↦ by
          change ((φ (mkQ u₀) : ℂˣ) : ℂ) = ofUnitHom (φ.comp mkQ) (u₀ : F)
          rw [ofUnitHom_coe, MonoidHom.comp_apply])).symm
    have horth := CommGroup.sum_monoidHom_apply_eq_ite (G := Q) (M := ℂ) (mkQ u₀)
    rw [Subsingleton.elim (instFintypeMonoidHomUnits : Fintype (Q →* ℂˣ)) _, ← hbij_sum] at horth
    rw [horth]
    by_cases hmem : mkQ u₀ = 1
    · obtain ⟨v, hv⟩ := (QuotientGroup.eq_one_iff u₀).mp hmem
      have hv_eq : (v : F) ^ d = u := by
        simpa [powMonoidHom_apply, Units.val_pow_eq_pow_val, u₀] using congrArg Units.val hv
      have hcard_sol : Fintype.card {x : F // x ^ d = u} =
          Nat.card (powMonoidHom d : Fˣ →* Fˣ).ker :=
        (Fintype.card_congr ⟨fun ⟨x, hx⟩ ↦
            have hx0 : x ≠ 0 := by rintro rfl; exact hu0 (hx.symm.trans (zero_pow hd.ne'))
            ⟨Units.mk0 x hx0 * v⁻¹, by rw [MonoidHom.mem_ker, powMonoidHom_apply, mul_pow,
              inv_pow, show Units.mk0 x hx0 ^ d = v ^ d by
                ext; simp [Units.val_pow_eq_pow_val, hx, hv_eq], mul_inv_cancel]⟩,
          fun ⟨z, hz⟩ ↦ ⟨((z * v : Fˣ) : F), by rw [← Units.val_pow_eq_pow_val, mul_pow,
            show z ^ d = 1 from hz, one_mul, Units.val_pow_eq_pow_val, hv_eq]⟩,
          fun ⟨_, _⟩ ↦ by ext; simp, fun ⟨_, _⟩ ↦ by ext; simp⟩).trans Nat.card_eq_fintype_card.symm
      rw [ite_eq_left hmem, show Nat.card Q = P.index from rfl, IsCyclic.index_powMonoidHom_range,
        hcard_sol, IsCyclic.card_powMonoidHom_ker]
    · rw [ite_eq_right hmem]
      have : IsEmpty {x : F // x ^ d = u} := ⟨fun ⟨x, hx⟩ ↦ hmem <|
        (QuotientGroup.eq_one_iff u₀).mpr ⟨Units.mk0 x (by
          rintro rfl; exact hu0 (hx.symm.trans (zero_pow hd.ne'))),
          Units.ext (by simpa [Units.val_pow_eq_pow_val, u₀] using hx)⟩⟩
      rw [Fintype.card_eq_zero, Nat.cast_zero]

private lemma card_hyperplane_fin {M : ℕ} (hM : 1 ≤ M) (b : F) :
    ({v : Fin M → F | ∑ i, v i = b} : Finset (Fin M → F)).card = Fintype.card F ^ (M - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  rw [Nat.add_sub_cancel, show Fintype.card F ^ k = (univ : Finset (Fin k → F)).card by simp]
  refine card_bij (fun v _ ↦ Fin.tail v) (fun _ _ ↦ mem_univ _) (fun v₁ hv₁ v₂ hv₂ htail ↦ ?_)
    (fun w _ ↦ ⟨Fin.cons (b - ∑ j : Fin k, w j) w,
      mem_filter.mpr ⟨mem_univ _, by rw [Fin.sum_univ_succ, Fin.cons_zero]; simp⟩,
      Fin.tail_cons _ _⟩)
  have h₁ := (mem_filter.mp hv₁).2; have h₂ := (mem_filter.mp hv₂).2
  rw [Fin.sum_univ_succ] at h₁ h₂
  have hs : ∑ i : Fin k, v₁ i.succ = ∑ i : Fin k, v₂ i.succ :=
    sum_congr rfl fun i _ ↦ congrFun htail i
  ext i; exact Fin.cases (by linear_combination h₁ - h₂ - hs) (fun j ↦ congrFun htail j) i

private lemma sum_hyperplane_prod_subset_eq_zero {M : ℕ} {S : Finset (Fin M)} {i₀ j₀ : Fin M}
    (hi₀ : i₀ ∉ S) (hj₀ : j₀ ∈ S) (b : F) {g : Fin M → F → ℂ} (hgj₀ : ∑ a : F, g j₀ a = 0) :
    ∑ v ∈ {v : Fin M → F | ∑ i, v i = b}, ∏ i ∈ S, g i (v i) = 0 := by
  obtain ⟨ψ, hψ⟩ := exists_primAddChar F
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := F)) :
    (Fintype.card F : ℂ) ≠ 0)
  rw [mul_zero, sum_filter, mul_sum, show (∑ v : Fin M → F,
      (Fintype.card F : ℂ) * (if ∑ i, v i = b then ∏ i ∈ S, g i (v i) else 0)) =
      ∑ v : Fin M → F, ∑ t : F, ψ (t * (∑ i, v i - b)) * ∏ i ∈ S, g i (v i) from
    sum_congr rfl fun v _ ↦ by
      rw [← sum_mul, AddChar.sum_mulShift (∑ i, v i - b) hψ]
      by_cases hv : ∑ i, v i = b
      · rw [ite_eq_left hv, ite_eq_left (sub_eq_zero.mpr hv)]
      · rw [ite_eq_right hv, ite_eq_right (mt sub_eq_zero.mp hv), Nat.cast_zero, zero_mul,
          mul_zero], sum_comm]
  refine sum_eq_zero fun t _ ↦ ?_
  simp_rw [show ∀ v : Fin M → F, ψ (t * (∑ i, v i - b)) * ∏ i ∈ S, g i (v i) =
      ψ (-(t * b)) * ∏ i : Fin M, (ψ (t * v i) * if i ∈ S then g i (v i) else 1) from fun v ↦ by
    rw [mul_sub, sub_eq_add_neg, ψ.map_add_eq_mul, mul_sum, addChar_map_sum, prod_mul_distrib,
      prod_ite_mem, univ_inter]; ring]
  rw [← mul_sum, ← Fintype.prod_sum (fun i a ↦ ψ (t * a) * if i ∈ S then g i a else 1)]
  by_cases ht0 : t = 0
  · subst ht0; exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ j₀) (by simpa [hj₀] using hgj₀))
  · exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i₀)
      (by simpa [hi₀, mul_comm t] using AddChar.sum_eq_zero_of_ne_one (hψ ht0)))

private lemma card_diagonal_hyperplane_expand {M : ℕ} (hM : 1 ≤ M) {c : Fin M → F}
    (hc : ∀ i, c i ≠ 0) {d : Fin M → ℕ} (hd : ∀ i, 0 < d i) (b : F) :
    (Fintype.card {x : Fin M → F //
        MvPolynomial.eval x (MvPolynomial.diagonalPoly c d) = b} : ℂ) =
      (Fintype.card F : ℂ) ^ (M - 1) +
        ∑ χ ∈ Fintype.piFinset (fun i ↦ nontrivialPowEqOneFinset F (d i)),
          (∏ i, χ i (c i)⁻¹) * ∑ v ∈ {v : Fin M → F | ∑ i, v i = b}, ∏ i, χ i (v i) := by
  rw [show (Fintype.card {x : Fin M → F //
        MvPolynomial.eval x (MvPolynomial.diagonalPoly c d) = b} : ℂ) =
      ∑ v ∈ {v : Fin M → F | ∑ i, v i = b},
        ∏ i : Fin M, (1 + ∑ χ ∈ nontrivialPowEqOneFinset F (d i), χ ((c i)⁻¹ * v i)) by
    simp_rw [show ∀ v : Fin M → F,
        ∏ i : Fin M, (1 + ∑ χ ∈ nontrivialPowEqOneFinset F (d i), χ ((c i)⁻¹ * v i)) =
          ((({x : Fin M → F | ∀ i, c i * x i ^ d i = v i} : Finset (Fin M → F)).card : ℕ) : ℂ) from
      fun v ↦ by
        simp_rw [show ∀ i : Fin M, 1 + ∑ χ ∈ nontrivialPowEqOneFinset F (d i), χ ((c i)⁻¹ * v i) =
            (Fintype.card {y : F // c i * y ^ d i = v i} : ℂ) from fun i ↦ by
          rw [← one_add_sum_nontrivialPowEqOneFinset (hd i) ((c i)⁻¹ * v i)]
          exact congrArg Nat.cast <| Fintype.card_congr <| Equiv.subtypeEquivRight fun y ↦
            ⟨fun hy ↦ by rw [hy, ← mul_assoc, mul_inv_cancel₀ (hc i), one_mul],
             fun hy ↦ by rw [← hy, ← mul_assoc, inv_mul_cancel₀ (hc i), one_mul]⟩,
          ← Nat.cast_prod, ← Fintype.card_pi, ← Fintype.card_coe]
        exact congrArg Nat.cast (Fintype.card_congr ⟨fun f ↦ ⟨fun i ↦ (f i).val,
          mem_filter.mpr ⟨mem_univ _, fun i ↦ (f i).property⟩⟩, fun ⟨x, hx⟩ i ↦
            ⟨x i, (mem_filter.mp hx).2 i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩), ← Nat.cast_sum]
    congr 1; rw [Fintype.card_subtype, card_eq_sum_card_fiberwise
      (f := fun x : Fin M → F ↦ fun i ↦ c i * x i ^ d i) (t := {v : Fin M → F | ∑ i, v i = b})
      fun x hx ↦ mem_coe.mpr <| mem_filter.mpr
        ⟨mem_univ _, by simpa [MvPolynomial.eval_diagonalPoly] using (mem_filter.mp hx).2⟩]
    refine sum_congr rfl fun v hv ↦ congrArg card ?_
    ext x; simp only [mem_filter, mem_univ, true_and, MvPolynomial.eval_diagonalPoly, funext_iff]
    exact ⟨And.right, fun h ↦ ⟨(sum_congr rfl fun i _ ↦ h i).trans (mem_filter.mp hv).2, h⟩⟩]
  simp_rw [show ∀ v : Fin M → F,
      (∏ i : Fin M, (1 + ∑ χ ∈ nontrivialPowEqOneFinset F (d i), χ ((c i)⁻¹ * v i))) =
        ∑ S : Finset (Fin M), ∏ i ∈ S, ∑ χ ∈ nontrivialPowEqOneFinset F (d i), χ ((c i)⁻¹ * v i)
      from fun _ ↦ by rw [Finset.prod_one_add, powerset_univ]]
  have hempty_ne : (∅ : Finset (Fin M)) ≠ univ :=
    fun h ↦ notMem_empty (⟨0, hM⟩ : Fin M) (h.symm ▸ mem_univ _)
  rw [sum_comm, ← add_sum_erase univ _ (mem_univ (∅ : Finset (Fin M))),
    ← add_sum_erase (univ.erase (∅ : Finset (Fin M))) _
      (mem_erase.mpr ⟨hempty_ne.symm, mem_univ univ⟩),
    show ∑ S ∈ (univ.erase (∅ : Finset (Fin M))).erase univ,
        (∑ v ∈ {v : Fin M → F | ∑ i, v i = b},
          ∏ i ∈ S, ∑ χ ∈ nontrivialPowEqOneFinset F (d i), χ ((c i)⁻¹ * v i)) = 0 from
      sum_eq_zero fun S hS ↦ by
        rw [mem_erase, mem_erase] at hS
        obtain ⟨j₀, hj₀⟩ := ne_empty_iff_nonempty.mp hS.2.1
        obtain ⟨i₀, _, hi₀⟩ := not_subset.mp
          (fun hsub : univ ⊆ S ↦ hS.1 (Subset.antisymm (subset_univ S) hsub))
        refine sum_hyperplane_prod_subset_eq_zero
          (g := fun i a ↦ ∑ χ ∈ nontrivialPowEqOneFinset F (d i), χ ((c i)⁻¹ * a)) hi₀ hj₀ b ?_
        rw [sum_comm]; exact sum_eq_zero fun χ hχ ↦ by
          simp_rw [map_mul, ← mul_sum,
            χ.sum_eq_zero_of_ne_one (mem_nontrivialPowEqOneFinset_iff.mp hχ).2, mul_zero],
    show (∑ v ∈ {v : Fin M → F | ∑ i, v i = b},
        ∏ i ∈ (univ : Finset (Fin M)),
          ∑ χ ∈ nontrivialPowEqOneFinset F (d i), χ ((c i)⁻¹ * v i)) =
      ∑ χ ∈ Fintype.piFinset (fun i ↦ nontrivialPowEqOneFinset F (d i)),
        (∏ i, χ i (c i)⁻¹) * ∑ v ∈ {v : Fin M → F | ∑ i, v i = b}, ∏ i, χ i (v i) by
      simp_rw [show ∀ v : Fin M → F, (∏ i ∈ (univ : Finset (Fin M)),
          ∑ χ ∈ nontrivialPowEqOneFinset F (d i), χ ((c i)⁻¹ * v i)) =
          ∑ χ ∈ Fintype.piFinset (fun i ↦ nontrivialPowEqOneFinset F (d i)),
            (∏ i, χ i (c i)⁻¹) * (∏ i, χ i (v i)) from fun v ↦ by
        rw [Finset.prod_univ_sum]; exact sum_congr rfl fun χ _ ↦ by
          rw [← prod_mul_distrib]; exact prod_congr rfl fun i _ ↦ map_mul (χ i) (c i)⁻¹ (v i)]
      rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ (mul_sum _ _ _).symm,
    show (∑ v ∈ {v : Fin M → F | ∑ i, v i = b}, ∏ i ∈ (∅ : Finset (Fin M)),
        ∑ χ ∈ nontrivialPowEqOneFinset F (d i), χ ((c i)⁻¹ * v i)) =
      (Fintype.card F : ℂ) ^ (M - 1) by simp [card_hyperplane_fin hM b], add_zero]

/-- Weil's exact point-counting formula for an inhomogeneous affine diagonal hypersurface. -/
theorem card_diagonal_eq_const_ne_zero {m : ℕ} (hm : 1 ≤ m) {c : Fin m → F} (hc : ∀ i, c i ≠ 0)
    {d : Fin m → ℕ} (hd : ∀ i, 0 < d i) {b : F} (hb : b ≠ 0) :
    (Fintype.card {x : Fin m → F //
        MvPolynomial.eval x (MvPolynomial.diagonalPoly c d) = b} : ℂ) =
      (Fintype.card F : ℂ) ^ (m - 1) +
        ∑ χ ∈ Fintype.piFinset (fun i ↦ nontrivialPowEqOneFinset F (d i)),
          (∏ i, χ i (b * (c i)⁻¹)) * multiJacobiSum χ := by
  rw [card_diagonal_hyperplane_expand hm hc hd b]; congr 1; refine sum_congr rfl fun χ _ ↦ ?_
  rw [sum_filter, sum_hyperplane_mul_of_ne_zero χ hb, ← mul_assoc, ← prod_mul_distrib]
  exact congrArg (· * multiJacobiSum χ) (prod_congr rfl fun i _ ↦ by rw [← map_mul, mul_comm])

/-- Sharp gcd-form Weil error bound for an inhomogeneous affine diagonal hypersurface (`b ≠ 0`). -/
theorem abs_card_diagonal_eq_const_sub_pow_le_gcd {m : ℕ} (hm : 1 ≤ m) {c : Fin m → F}
    (hc : ∀ i, c i ≠ 0) {d : Fin m → ℕ} (hd : ∀ i, 0 < d i) {b : F} (hb : b ≠ 0) :
    |(Fintype.card {x : Fin m → F // MvPolynomial.eval x (MvPolynomial.diagonalPoly c d) = b} : ℝ) -
        (Fintype.card F : ℝ) ^ (m - 1)| ≤
      (∏ i : Fin m, ((Nat.gcd (d i) (Fintype.card F - 1) - 1 : ℕ) : ℝ)) *
        Real.sqrt (Fintype.card F) ^ (m - 1) := by
  have hnorm := congrArg norm (show (((Fintype.card {x : Fin m → F //
        MvPolynomial.eval x (MvPolynomial.diagonalPoly c d) = b} : ℝ) -
      (Fintype.card F : ℝ) ^ (m - 1) : ℝ) : ℂ) =
      ∑ χ ∈ Fintype.piFinset (fun i ↦ nontrivialPowEqOneFinset F (d i)),
        (∏ i, χ i (b * (c i)⁻¹)) * multiJacobiSum χ by
    push_cast; linear_combination card_diagonal_eq_const_ne_zero hm hc hd hb)
  rw [Complex.norm_real, Real.norm_eq_abs] at hnorm; rw [hnorm]
  refine (norm_sum_le _ _).trans <|
    (sum_le_sum (g := fun _ ↦ Real.sqrt (Fintype.card F) ^ (m - 1)) fun χ hχ ↦ ?_).trans_eq ?_
  · rw [Fintype.mem_piFinset] at hχ
    rw [norm_mul, norm_prod, prod_congr rfl fun i _ ↦
      norm_apply_eq_one (χ i) (mul_ne_zero hb (inv_ne_zero (hc i))), prod_const_one, one_mul]
    exact norm_multiJacobiSum_le_sqrt hm fun i ↦ (mem_nontrivialPowEqOneFinset_iff.mp (hχ i)).2
  · rw [sum_const, nsmul_eq_mul, Fintype.card_piFinset, Nat.cast_prod]
    congr 1; exact prod_congr rfl fun i _ ↦ by rw [card_nontrivialPowEqOneFinset]

/-- Degree-form Weil error bound for an inhomogeneous affine diagonal hypersurface (`b ≠ 0`). -/
theorem abs_card_diagonal_eq_const_sub_pow_le {m : ℕ} (hm : 1 ≤ m) {c : Fin m → F}
    (hc : ∀ i, c i ≠ 0) {d : Fin m → ℕ} (hd : ∀ i, 0 < d i) {b : F} (hb : b ≠ 0) :
    |(Fintype.card {x : Fin m → F // MvPolynomial.eval x (MvPolynomial.diagonalPoly c d) = b} : ℝ) -
        (Fintype.card F : ℝ) ^ (m - 1)| ≤
      (∏ i : Fin m, ((d i - 1 : ℕ) : ℝ)) * Real.sqrt (Fintype.card F) ^ (m - 1) := by
  refine (abs_card_diagonal_eq_const_sub_pow_le_gcd hm hc hd hb).trans ?_
  have : (∏ i : Fin m, ((Nat.gcd (d i) (Fintype.card F - 1) - 1 : ℕ) : ℝ)) ≤
      ∏ i : Fin m, ((d i - 1 : ℕ) : ℝ) := by
    rw [← Nat.cast_prod, ← Nat.cast_prod]; exact_mod_cast Finset.prod_le_prod fun i _ ↦
      Nat.sub_le_sub_right (Nat.le_of_dvd (hd i) (Nat.gcd_dvd_left _ _)) 1
  gcongr

/-- Weil's exact point-counting formula for a homogeneous diagonal cone (`b = 0`). -/
theorem card_diagonal_eq_zero {n : ℕ} (hn : 1 ≤ n) {c : Fin (n + 1) → F} (hc : ∀ i, c i ≠ 0)
    {d : Fin (n + 1) → ℕ} (hd : ∀ i, 0 < d i) :
    (Fintype.card {x : Fin (n + 1) → F //
        MvPolynomial.eval x (MvPolynomial.diagonalPoly c d) = 0} : ℂ) =
      (Fintype.card F : ℂ) ^ n +
        ∑ χ ∈ diagonalCharTuples F d, (∏ i, χ i (c i)⁻¹) * multiJacobiSumZero χ := by
  rw [card_diagonal_hyperplane_expand (by omega : 1 ≤ n + 1) hc hd 0, Nat.add_sub_cancel]
  congr 1; simp_rw [← multiJacobiSumZero_def]; symm
  exact sum_subset (fun _ hχ ↦ Fintype.mem_piFinset.mpr (mem_diagonalCharTuples_iff.mp hχ).1)
    fun χ hχ hnot ↦ by
      rw [multiJacobiSumZero_eq_zero_of_prod_ne_one
        (fun hp ↦ hnot (mem_diagonalCharTuples_iff.mpr ⟨Fintype.mem_piFinset.mp hχ, hp⟩)), mul_zero]

/-- Sharp Weil error bound for a homogeneous diagonal cone (`b = 0`) via `diagonalCharTuples`. -/
theorem abs_card_diagonal_eq_zero_sub_pow_le_card_tuples {n : ℕ} (hn : 1 ≤ n) {c : Fin (n + 1) → F}
    (hc : ∀ i, c i ≠ 0) {d : Fin (n + 1) → ℕ} (hd : ∀ i, 0 < d i) :
    |(Fintype.card {x : Fin (n + 1) → F //
          MvPolynomial.eval x (MvPolynomial.diagonalPoly c d) = 0} : ℝ) -
        (Fintype.card F : ℝ) ^ n| ≤
      ((Fintype.card F : ℝ) - 1) * ((diagonalCharTuples F d).card : ℝ) *
        Real.sqrt (Fintype.card F) ^ (n - 1) := by
  have hnorm := congrArg norm (show (((Fintype.card {x : Fin (n + 1) → F //
        MvPolynomial.eval x (MvPolynomial.diagonalPoly c d) = 0} : ℝ) -
      (Fintype.card F : ℝ) ^ n : ℝ) : ℂ) =
      ∑ χ ∈ diagonalCharTuples F d, (∏ i, χ i (c i)⁻¹) * multiJacobiSumZero χ by
    push_cast; linear_combination card_diagonal_eq_zero hn hc hd)
  rw [Complex.norm_real, Real.norm_eq_abs] at hnorm; rw [hnorm]
  refine (norm_sum_le _ _).trans <| Eq.le ?_
  trans ∑ _χ ∈ diagonalCharTuples F d,
      ((Fintype.card F : ℝ) - 1) * Real.sqrt (Fintype.card F) ^ (n - 1)
  · refine sum_congr rfl fun χ hχ ↦ ?_
    rw [mem_diagonalCharTuples_iff] at hχ
    rw [norm_mul, norm_prod, prod_congr rfl fun i _ ↦ norm_apply_eq_one (χ i) (inv_ne_zero (hc i)),
      prod_const_one, one_mul, norm_multiJacobiSumZero (by omega : 2 ≤ n + 1)
        (fun i ↦ (mem_nontrivialPowEqOneFinset_iff.mp (hχ.1 i)).2) hχ.2,
      show n + 1 - 2 = n - 1 by omega]
  · rw [sum_const, nsmul_eq_mul]; ring

/-- Explicit degree-product Weil error bound for a homogeneous diagonal cone (`b = 0`). -/
theorem abs_card_diagonal_eq_zero_sub_pow_le {n : ℕ} (hn : 1 ≤ n) {c : Fin (n + 1) → F}
    (hc : ∀ i, c i ≠ 0) {d : Fin (n + 1) → ℕ} (hd : ∀ i, 0 < d i) :
    |(Fintype.card {x : Fin (n + 1) → F //
          MvPolynomial.eval x (MvPolynomial.diagonalPoly c d) = 0} : ℝ) -
        (Fintype.card F : ℝ) ^ n| ≤
      ((Fintype.card F : ℝ) - 1) * (∏ i : Fin n, ((d i.castSucc - 1 : ℕ) : ℝ)) *
        Real.sqrt (Fintype.card F) ^ (n - 1) := by
  refine (abs_card_diagonal_eq_zero_sub_pow_le_card_tuples hn hc hd).trans ?_
  have : 0 ≤ (Fintype.card F : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos)
  have : ((diagonalCharTuples F d).card : ℝ) ≤ ∏ i : Fin n, ((d i.castSucc - 1 : ℕ) : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast card_diagonalCharTuples_le_prod_sub_one F (fun i ↦ hd i.castSucc)
  gcongr

/-- Sharp Hasse–Weil cone error bound for ternary uniform-degree diagonal cones (`1 ≤ d₀`). -/
theorem abs_card_diagonal_three_const_eq_zero_sub_sq_le {c : Fin 3 → F} (hc : ∀ i, c i ≠ 0)
    {d₀ : ℕ} (hd₀ : 1 ≤ d₀) :
    |(Fintype.card {x : Fin 3 → F // MvPolynomial.eval x
        (MvPolynomial.diagonalPoly c (fun _ ↦ d₀)) = 0} : ℝ) - (Fintype.card F : ℝ) ^ 2| ≤
      ((Fintype.card F : ℝ) - 1) * (((d₀ - 1) * (d₀ - 2) : ℕ) : ℝ) *
        Real.sqrt (Fintype.card F) := by
  have hbase := abs_card_diagonal_eq_zero_sub_pow_le_card_tuples (n := 2) (by decide) hc
    (d := fun _ ↦ d₀) (fun _ ↦ hd₀)
  simp only [Nat.reduceSub, pow_one] at hbase; refine hbase.trans ?_
  have : 0 ≤ (Fintype.card F : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos)
  have hle : Nat.gcd d₀ (Fintype.card F - 1) ≤ d₀ := Nat.le_of_dvd hd₀ (Nat.gcd_dvd_left _ _)
  have : ((diagonalCharTuples F (fun _ : Fin 3 ↦ d₀)).card : ℝ) ≤
      (((d₀ - 1) * (d₀ - 2) : ℕ) : ℝ) := by
    rw [card_diagonalCharTuples_three_const F hd₀]
    exact_mod_cast Nat.mul_le_mul (Nat.sub_le_sub_right hle 1) (Nat.sub_le_sub_right hle 2)
  gcongr

end WeilDiagonalFormulas

end MulChar

example :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩; let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    (MulChar.diagonalCharTuples (ZMod 5) (fun _ : Fin 3 ↦ 4)).card = 6 ∧
    (MulChar.nontrivialPowEqOneFinset (ZMod 3) 3).card = 0 ∧
    (∃ χ : Fin 3 → MulChar (ZMod 5) ℂ,
      (∀ i, χ i ≠ 1) ∧ (∏ i, χ i ≠ 1) ∧ ‖MulChar.multiJacobiSum χ‖ = 5) ∧
    (∃ χ₀ : Fin 4 → MulChar (ZMod 5) ℂ, χ₀ ∈ MulChar.diagonalCharTuples (ZMod 5) (fun _ ↦ 4) ∧
      ‖MulChar.multiJacobiSumZero χ₀‖ = 20) ∧
    |(Fintype.card {x : Fin 3 → ZMod 5 // MvPolynomial.eval x
        (MvPolynomial.diagonalPoly (fun _ ↦ (1 : ZMod 5)) (fun _ ↦ 4)) = 0} : ℝ) - 25| ≤
      24 * Real.sqrt 5 := by
  intro _ _
  obtain ⟨ψ, hord⟩ :=
    MulChar.exists_mulChar_orderOf (ZMod 5) (by rw [ZMod.card 5]) Complex.isPrimitiveRoot_I
  have h1 : ψ ≠ 1 := fun h ↦ by rw [h, orderOf_one] at hord; omega
  have h3 : ψ ^ 3 ≠ 1 := pow_ne_one_of_lt_orderOf (by decide) (by omega)
  have h4 : ψ ^ 4 = 1 := hord ▸ pow_orderOf_eq_one ψ
  refine ⟨by
      rw [MulChar.card_diagonalCharTuples_three_const (ZMod 5) (by decide), ZMod.card 5]; decide,
    by rw [MulChar.card_nontrivialPowEqOneFinset (ZMod 3) 3, ZMod.card 3]; decide,
    ⟨fun _ ↦ ψ, fun _ ↦ h1, by simpa [prod_const] using h3, ?_⟩,
    ⟨fun _ ↦ ψ, MulChar.mem_diagonalCharTuples_iff.mpr
      ⟨fun _ ↦ MulChar.mem_nontrivialPowEqOneFinset_iff.mpr ⟨h4, h1⟩, by simpa [prod_const]⟩, ?_⟩,
    ?_⟩
  · simpa [ZMod.card 5, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 5)] using
      MulChar.norm_multiJacobiSum (m := 3) (by decide) (fun _ ↦ h1) (by simpa [prod_const])
  · have hn := MulChar.norm_multiJacobiSumZero (m := 4) (by decide) (fun _ ↦ h1)
      (by simpa [prod_const] using h4)
    rw [ZMod.card 5, Nat.cast_ofNat, show 4 - 2 = 2 from rfl,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 5)] at hn; linarith
  · have hb := MulChar.abs_card_diagonal_three_const_eq_zero_sub_sq_le (F := ZMod 5)
      (c := fun _ ↦ (1 : ZMod 5)) (fun _ ↦ one_ne_zero) (d₀ := 4) (by decide)
    rw [ZMod.card 5] at hb; norm_num at hb ⊢; exact hb
