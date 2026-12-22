module

public import PaperLib.KnotTheory.SeifertMatrix.ArfInvariant
public import PaperLib.KnotTheory.SeifertMatrix.ConwayCoeff
public import PaperLib.KnotTheory.SeifertMatrix.IntersectionForm

/-!
# The Levine–Robertello Arf Invariant Formula, Modulo-`8` Determinant Criterion, and Concordance

This module establishes the quadratic Laurent basis over the Conway subring, the Levine–Robertello
determinant and Conway-coefficient formulas for `seifertArfInvariant`, vanishing on metabolic and
algebraically slice knot Seifert matrices, invariance under algebraic concordance, and concrete
genus-one concordance witnesses (`3₁`, `4₁`, `6₁`, and `V_{4₁} ⊕ V_{4₁}`), building on
`PaperLib.KnotTheory.SeifertMatrix.ArfInvariant`,
`PaperLib.KnotTheory.SeifertMatrix.ConwayCoeff`, and
`PaperLib.KnotTheory.SeifertMatrix.IntersectionForm`:

1. **Free quadratic basis of Laurent polynomials over the Conway subring**: over any commutative
   ring `R`, `{1, T}` is linearly independent and spanning over `R[T + T⁻¹]`, giving a unique
   representation `f(T + T⁻¹) + g(T + T⁻¹) * T = h` for every `h ∈ R[T;T⁻¹]` and the exact
   divisibility criterion `p(T + T⁻¹) ∈ ⟨(T + T⁻¹) ^ k⟩ ↔ ∀ i < k, p.coeff i = 0`.
2. **Levine–Robertello determinant and Conway-coefficient theorem**: for every integral knot
   Seifert matrix `V` (`(V - Vᵀ).det = 1`), the modulo-`8` Alexander congruences
   `Δ_V(-1) ≡ 1 ± 4 * Arf(V) [ZMOD 8]`, characterizations of `Arf(V) = 0, 1` via `Δ_V(-1)` and
   `knotDeterminant V ≡ ±1, ±3 [ZMOD 8]`, and
   `seifertArfInvariant V = (cassonConwayCoeff V : ZMod 2) = (V.conwayPolynomial.coeff 2 : ZMod 2)`.
3. **Slice vanishing, concordance invariance, and genus-one witnesses**: vanishing on metabolic
   and algebraically slice knot Seifert matrices, invariance under algebraic concordance, values on
   `3₁`, `4₁`, and `6₁`, and the amphicheiral order-`2` witness `V_{4₁} ⊕ V_{4₁}`.

## Main declarations

* `LaurentPolynomial.eval₂_T_add_T_inv_add_mul_T_eq_zero_iff`,
  `LaurentPolynomial.existsUnique_eval₂_T_add_T_inv_add_mul_T`,
  `LaurentPolynomial.eval₂_T_add_T_inv_mem_span_pow_iff`,
  `LaurentPolynomial.eval₂_T_add_T_inv_mem_span_cube_iff`: free rank-`2` representation of
  `R[T;T⁻¹]` over `R[T + T⁻¹]` and ideal-membership criteria for `(T + T⁻¹) ^ k`.
* `TauCeti.KnotTheory.eval₂_neg_one_alexander_modEq_eight_arf`,
  `TauCeti.KnotTheory.seifertArfInvariant_eq_zero_iff_modEq_eight`,
  `TauCeti.KnotTheory.seifertArfInvariant_eq_one_iff_modEq_eight`,
  `TauCeti.KnotTheory.seifertArfInvariant_eq_zero_iff_knotDeterminant_modEq_eight`,
  `TauCeti.KnotTheory.seifertArfInvariant_eq_one_iff_knotDeterminant_modEq_eight`,
  `TauCeti.KnotTheory.seifertArfInvariant_eq_cassonConwayCoeff`,
  `TauCeti.KnotTheory.seifertArfInvariant_eq_coeff_two_conwayPolynomial`: the Levine–Robertello
  modulo-`8` determinant, knot-determinant, and Casson–Conway formulas.
* `TauCeti.KnotTheory.IsMetabolicSeifertMatrix.seifertArfInvariant_eq_zero`,
  `TauCeti.KnotTheory.IntegralSquareMatrix.IsAlgebraicallySlice.seifertArfInvariant_eq_zero`,
  `TauCeti.KnotTheory.IntegralSquareMatrix.AlgebraicallyConcordant.seifertArfInvariant_eq`,
  `TauCeti.KnotTheory.isAlgebraicallySlice_orthogonalSum_figureEightSeifertMatrix`: slice
  obstruction, algebraic concordance invariance, and genus-one witnesses.

## References

* Roger Casals, *A binary invariant of matrix mutation*, arXiv:2311.03601 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Matrix LaurentPolynomial
open scoped Polynomial

/-! ### Free quadratic basis of Laurent polynomials over the Conway subring -/

namespace LaurentPolynomial

section FreeQuadraticBasis

variable {R : Type*} [CommRing R]

private lemma exists_eval₂_T_add_T_inv_eq_T_nat :
    ∀ n : ℕ, (∃ f g : R[X],
      Polynomial.eval₂ C (T 1 + T (-1) : R[T;T⁻¹]) f +
        Polynomial.eval₂ C (T 1 + T (-1) : R[T;T⁻¹]) g * T 1 = T (n : ℤ)) ∧
      (∃ f g : R[X],
        Polynomial.eval₂ C (T 1 + T (-1) : R[T;T⁻¹]) f +
          Polynomial.eval₂ C (T 1 + T (-1) : R[T;T⁻¹]) g * T 1 = T (-(n : ℤ)))
  | 0 => ⟨⟨1, 0, by simp⟩, ⟨1, 0, by simp⟩⟩
  | 1 => ⟨⟨0, 1, by simp⟩, ⟨Polynomial.X, -1, by simp⟩⟩
  | n + 2 => by
      obtain ⟨⟨f1, g1, hpos1⟩, ⟨fn1, gn1, hneg1⟩⟩ := exists_eval₂_T_add_T_inv_eq_T_nat (n + 1)
      obtain ⟨⟨f0, g0, hpos0⟩, ⟨fn0, gn0, hneg0⟩⟩ := exists_eval₂_T_add_T_inv_eq_T_nat n
      refine ⟨⟨Polynomial.X * f1 - f0, Polynomial.X * g1 - g0, ?_⟩,
        ⟨Polynomial.X * fn1 - fn0, Polynomial.X * gn1 - gn0, ?_⟩⟩
      · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_X]
        have hT : (T 1 + T (-1) : R[T;T⁻¹]) * T ((n + 1 : ℕ) : ℤ) - T (n : ℤ) =
            T ((n + 2 : ℕ) : ℤ) := by
          rw [add_mul, ← T_add, ← T_add, (by omega : (1 : ℤ) + (n + 1 : ℕ) = (n + 2 : ℕ)),
            (by omega : (-1 : ℤ) + (n + 1 : ℕ) = n), add_sub_cancel_right]
        linear_combination (T 1 + T (-1) : R[T;T⁻¹]) * hpos1 - hpos0 + hT
      · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_X]
        have hT : (T 1 + T (-1) : R[T;T⁻¹]) * T (-((n + 1 : ℕ) : ℤ)) - T (-(n : ℤ)) =
            T (-((n + 2 : ℕ) : ℤ)) := by
          rw [add_mul, ← T_add, ← T_add, (by omega : (1 : ℤ) + -((n + 1 : ℕ) : ℤ) = -(n : ℤ)),
            (by omega : (-1 : ℤ) + -((n + 1 : ℕ) : ℤ) = -((n + 2 : ℕ) : ℤ))]; abel
        linear_combination (T 1 + T (-1) : R[T;T⁻¹]) * hneg1 - hneg0 + hT

private lemma coeff_eval₂_T_add_T_inv_of_gt (p : R[X]) (k : ℤ) (hk : (p.natDegree : ℤ) < k) :
    (Polynomial.eval₂ C (T 1 + T (-1) : R[T;T⁻¹]) p).coeff k = 0 := by
  classical
  have hu : (T 1 + T (-1) : R[T;T⁻¹]) = T 1 + C 1 * T (-1) + C 0 := by simp
  rw [hu, Polynomial.eval₂_eq_sum_range, AddMonoidAlgebra.coeff_sum, sum_apply]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hle : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_C_mul, coeff_pow_T_add_C_mul_T_neg_add_C_of_le 1 0 i k (by omega)]
  simp [show k ≠ (i : ℤ) by omega]

/-- **Linear independence of `{1, T}` over `R[T + T⁻¹]`**: for any commutative ring `R` and
polynomials `f, g ∈ R[X]`, `f(T + T⁻¹) + g(T + T⁻¹) * T = 0` holds in `R[T;T⁻¹]` if and only if
`f = 0` and `g = 0`. -/
theorem eval₂_T_add_T_inv_add_mul_T_eq_zero_iff (f g : R[X]) :
    Polynomial.eval₂ C (T 1 + T (-1) : R[T;T⁻¹]) f +
      Polynomial.eval₂ C (T 1 + T (-1) : R[T;T⁻¹]) g * T 1 = 0 ↔ f = 0 ∧ g = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hf, hg⟩ ↦ by simp [hf, hg]⟩
  by_contra hnot
  have hu : (T 1 + T (-1) : R[T;T⁻¹]) = T 1 + C 1 * T (-1) + C 0 := by simp
  by_cases hfg : g = 0
  · subst hfg; simp only [Polynomial.eval₂_zero, zero_mul, add_zero] at h
    exact hnot ⟨eval₂_C_T_add_C_mul_T_neg_add_C_injective 1 0 (by simpa [← hu] using h), rfl⟩
  · by_cases hdfg : f.natDegree ≤ g.natDegree
    · have hc := congrArg (fun p : R[T;T⁻¹] ↦ p.coeff ((g.natDegree : ℤ) + 1)) h
      simp only [AddMonoidAlgebra.coeff_add, add_apply, AddMonoidAlgebra.coeff_zero,
        zero_apply] at hc
      rw [coeff_mul_T, add_sub_cancel_right] at hc
      have hf_zero :
          (Polynomial.eval₂ C (T 1 + T (-1) : R[T;T⁻¹]) f).coeff ((g.natDegree : ℤ) + 1) = 0 :=
        coeff_eval₂_T_add_T_inv_of_gt f _ (by omega)
      have hg_lead :
          (Polynomial.eval₂ C (T 1 + T (-1) : R[T;T⁻¹]) g).coeff g.natDegree = g.leadingCoeff := by
        simpa [← hu] using coeff_eval₂_T_add_C_mul_T_neg_add_C g 1 0
      rw [hf_zero, zero_add, hg_lead] at hc
      exact hfg (Polynomial.leadingCoeff_eq_zero.mp hc)
    · have hf_ne : f ≠ 0 := fun hf0 ↦ by simp [hf0] at hdfg
      have hinv := congrArg (invert (R := R)) h
      have hcomp : (invert (R := R)).toRingHom.comp C = C := by ext r; simp
      have hinv_eval (q : R[X]) :
          invert (Polynomial.eval₂ C (T 1 + T (-1) : R[T;T⁻¹]) q) =
            Polynomial.eval₂ C (T 1 + T (-1) : R[T;T⁻¹]) q := by
        have hm := Polynomial.hom_eval₂ q C (invert (R := R)).toRingHom (T 1 + T (-1) : R[T;T⁻¹])
        rw [hcomp] at hm
        simpa [add_comm] using hm
      simp only [map_add, map_mul, map_zero, invert_T, hinv_eval] at hinv
      have hc := congrArg (fun p : R[T;T⁻¹] ↦ p.coeff (f.natDegree : ℤ)) hinv
      simp only [AddMonoidAlgebra.coeff_add, add_apply, AddMonoidAlgebra.coeff_zero,
        zero_apply] at hc
      rw [coeff_mul_T, sub_neg_eq_add] at hc
      have hg_zero :
          (Polynomial.eval₂ C (T 1 + T (-1) : R[T;T⁻¹]) g).coeff ((f.natDegree : ℤ) + 1) = 0 :=
        coeff_eval₂_T_add_T_inv_of_gt g _ (by omega)
      have hf_lead :
          (Polynomial.eval₂ C (T 1 + T (-1) : R[T;T⁻¹]) f).coeff f.natDegree = f.leadingCoeff := by
        simpa [← hu] using coeff_eval₂_T_add_C_mul_T_neg_add_C f 1 0
      rw [hg_zero, add_zero, hf_lead] at hc
      exact hf_ne (Polynomial.leadingCoeff_eq_zero.mp hc)

/-- **Free quadratic representation of Laurent polynomials over `R[T + T⁻¹]`**: every Laurent
polynomial `h ∈ R[T;T⁻¹]` over a commutative ring `R` admits a unique pair `(f, g) ∈ R[X] × R[X]`
satisfying `f(T + T⁻¹) + g(T + T⁻¹) * T = h`. -/
theorem existsUnique_eval₂_T_add_T_inv_add_mul_T (h : R[T;T⁻¹]) :
    ∃! fg : R[X] × R[X],
      Polynomial.eval₂ C (T 1 + T (-1) : R[T;T⁻¹]) fg.1 +
        Polynomial.eval₂ C (T 1 + T (-1) : R[T;T⁻¹]) fg.2 * T 1 = h := by
  suffices hex : ∃ fg : R[X] × R[X],
      Polynomial.eval₂ C (T 1 + T (-1) : R[T;T⁻¹]) fg.1 +
        Polynomial.eval₂ C (T 1 + T (-1) : R[T;T⁻¹]) fg.2 * T 1 = h by
    obtain ⟨fg, hfg⟩ := hex
    refine ⟨fg, hfg, fun fg' hfg' ↦ ?_⟩
    dsimp only at hfg'
    have hdiff : Polynomial.eval₂ C (T 1 + T (-1) : R[T;T⁻¹]) (fg'.1 - fg.1) +
        Polynomial.eval₂ C (T 1 + T (-1) : R[T;T⁻¹]) (fg'.2 - fg.2) * T 1 = 0 := by
      simp only [Polynomial.eval₂_sub]
      linear_combination hfg' - hfg
    obtain ⟨h1, h2⟩ := (eval₂_T_add_T_inv_add_mul_T_eq_zero_iff _ _).mp hdiff
    exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
  induction h using LaurentPolynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
      obtain ⟨⟨f₁, g₁⟩, h₁⟩ := hp₁; obtain ⟨⟨f₂, g₂⟩, h₂⟩ := hp₂
      exact ⟨(f₁ + f₂, g₁ + g₂), by simp only [Polynomial.eval₂_add]; linear_combination h₁ + h₂⟩
  | C_mul_T n r =>
      obtain ⟨f, g, hfg⟩ : ∃ f g : R[X], Polynomial.eval₂ C (T 1 + T (-1) : R[T;T⁻¹]) f +
          Polynomial.eval₂ C (T 1 + T (-1) : R[T;T⁻¹]) g * T 1 = T n := by
        rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
        · exact (exists_eval₂_T_add_T_inv_eq_T_nat m).1
        · exact (exists_eval₂_T_add_T_inv_eq_T_nat m).2
      refine ⟨(Polynomial.C r * f, Polynomial.C r * g), ?_⟩
      simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C]; linear_combination C r * hfg

/-- **Power-ideal divisibility criterion in `R[T;T⁻¹]`**: for any commutative ring `R`, polynomial
`p ∈ R[X]`, and `k : ℕ`, `p(T + T⁻¹)` belongs to the principal ideal `⟨(T + T⁻¹) ^ k⟩` in
`R[T;T⁻¹]` if and only if `∀ i < k, p.coeff i = 0`. -/
theorem eval₂_T_add_T_inv_mem_span_pow_iff (p : R[X]) (k : ℕ) :
    Polynomial.eval₂ C (T 1 + T (-1) : R[T;T⁻¹]) p ∈
        Ideal.span {(T 1 + T (-1) : R[T;T⁻¹]) ^ k} ↔
      ∀ i < k, p.coeff i = 0 := by
  rw [Ideal.mem_span_singleton]
  refine ⟨fun ⟨h, hh⟩ ↦ ?_, fun hp ↦ ?_⟩
  · obtain ⟨⟨f, g⟩, hfg, -⟩ := existsUnique_eval₂_T_add_T_inv_add_mul_T h
    dsimp only at hfg
    have heq : Polynomial.eval₂ C (T 1 + T (-1) : R[T;T⁻¹]) (p - Polynomial.X ^ k * f) +
        Polynomial.eval₂ C (T 1 + T (-1) : R[T;T⁻¹]) (-(Polynomial.X ^ k * g)) * T 1 = 0 := by
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_neg, Polynomial.eval₂_mul,
        Polynomial.eval₂_X_pow]
      linear_combination hh - (T 1 + T (-1) : R[T;T⁻¹]) ^ k * hfg
    obtain ⟨hpf, -⟩ := (eval₂_T_add_T_inv_add_mul_T_eq_zero_iff _ _).mp heq
    have hp_eq : p = Polynomial.X ^ k * f := sub_eq_zero.mp hpf
    intro i hi
    rw [hp_eq, Polynomial.coeff_X_pow_mul']
    simp [Nat.not_le.mpr hi]
  · obtain ⟨f, rfl⟩ := Polynomial.X_pow_dvd_iff.mpr hp
    exact ⟨Polynomial.eval₂ C (T 1 + T (-1) : R[T;T⁻¹]) f,
      by simp [Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]⟩

/-- **Cubic Conway-ideal divisibility criterion**: for any commutative ring `R` and `p ∈ R[X]`,
`p(T + T⁻¹) ∈ ⟨(T + T⁻¹) ^ 3⟩` in `R[T;T⁻¹]` if and only if
`p.coeff 0 = 0 ∧ p.coeff 1 = 0 ∧ p.coeff 2 = 0`. -/
theorem eval₂_T_add_T_inv_mem_span_cube_iff (p : R[X]) :
    Polynomial.eval₂ C (T 1 + T (-1) : R[T;T⁻¹]) p ∈
        Ideal.span {(T 1 + T (-1) : R[T;T⁻¹]) ^ 3} ↔
      p.coeff 0 = 0 ∧ p.coeff 1 = 0 ∧ p.coeff 2 = 0 := by
  rw [eval₂_T_add_T_inv_mem_span_pow_iff]
  refine ⟨fun h ↦ ⟨h 0 (by omega), h 1 (by omega), h 2 (by omega)⟩, fun ⟨h0, h1, h2⟩ i hi ↦ ?_⟩
  rcases i with _ | _ | _ | i <;> [exact h0; exact h1; exact h2; omega]

end FreeQuadraticBasis

/-- Modulo-`2` specialization of `eval₂_T_add_T_inv_mem_span_cube_iff`: for `p ∈ (ZMod 2)[X]`,
`p(T + T⁻¹) ∈ ⟨(T + T⁻¹) ^ 3⟩` in `(ZMod 2)[T;T⁻¹]` if and only if
`p.coeff 0 = 0 ∧ p.coeff 1 = 0 ∧ p.coeff 2 = 0`. -/
theorem eval₂_T_add_T_inv_mem_span_cube_zmod_two_iff (p : (ZMod 2)[X]) :
    Polynomial.eval₂ C (T 1 + T (-1) : (ZMod 2)[T;T⁻¹]) p ∈
        Ideal.span {(T 1 + T (-1) : (ZMod 2)[T;T⁻¹]) ^ 3} ↔
      p.coeff 0 = 0 ∧ p.coeff 1 = 0 ∧ p.coeff 2 = 0 :=
  eval₂_T_add_T_inv_mem_span_cube_iff p

end LaurentPolynomial

namespace TauCeti.KnotTheory

/-! ### Levine–Robertello determinant and Conway-coefficient theorem -/

section LevineRobertello

private lemma submatrix_finTwoProdFinSumEquiv_J (m : ℕ) :
    (Matrix.J (Fin (m + 1)) ℤ).submatrix (LinearMap.BilinForm.finTwoProdFinSumEquiv m)
        (LinearMap.BilinForm.finTwoProdFinSumEquiv m) =
      Matrix.fromBlocks (Matrix.of ![![0, -1], ![1, 0]]) 0 0 (Matrix.J (Fin m) ℤ) := by
  have h0 : LinearMap.BilinForm.finTwoProdFinSumEquiv m (.inl 0) = .inl 0 := rfl
  have h1 : LinearMap.BilinForm.finTwoProdFinSumEquiv m (.inl 1) = .inr 0 := rfl
  have hl (a : Fin m) : LinearMap.BilinForm.finTwoProdFinSumEquiv m (.inr (.inl a)) = .inl a.succ :=
    rfl
  have hr (a : Fin m) : LinearMap.BilinForm.finTwoProdFinSumEquiv m (.inr (.inr a)) = .inr a.succ :=
    rfl
  ext (i | (a | a)) (j | (b | b))
  · fin_cases i <;> fin_cases j <;> simp [h0, h1, Matrix.J]
  · fin_cases i <;> simp [h0, h1, hl, Matrix.J, fun x : Fin m ↦ (Fin.succ_ne_zero x).symm]
  · fin_cases i <;> simp [h0, h1, hr, Matrix.J, fun x : Fin m ↦ (Fin.succ_ne_zero x).symm]
  · fin_cases j <;> simp [h0, h1, hl, Matrix.J, Fin.succ_ne_zero]
  · simp [hl, Matrix.J]
  · simp [hl, hr, Matrix.J, Matrix.one_apply, Fin.succ_inj]
  · fin_cases j <;> simp [h0, h1, hr, Matrix.J, Fin.succ_ne_zero]
  · simp [hl, hr, Matrix.J, Matrix.one_apply, Fin.succ_inj]
  · simp [hr, Matrix.J]

private lemma prod_add_four_zmod8 {α : Type*} [DecidableEq α] (s : Finset α)
    (f g : α → ZMod 8) :
    ∏ x ∈ s, (f x + 4 * g x) =
      (∏ x ∈ s, f x) + 4 * ∑ i ∈ s, g i * ∏ x ∈ s.erase i, f x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
      have h16 : (16 : ZMod 8) = 0 := by decide
      rw [Finset.prod_cons, Finset.prod_cons, Finset.sum_cons, Finset.erase_cons, ih]
      have herase : ∑ x ∈ s, g x * ∏ y ∈ (Finset.cons a s ha).erase x, f y =
          f a * ∑ x ∈ s, g x * ∏ y ∈ s.erase x, f y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hxa : x ≠ a := fun h ↦ ha (h ▸ hx)
        have heq : (Finset.cons a s ha).erase x = insert a (s.erase x) := by
          ext y; simp only [Finset.mem_erase, Finset.mem_cons, Finset.mem_insert]
          exact ⟨fun ⟨hyx, hya⟩ ↦ hya.elim Or.inl fun hys ↦ Or.inr ⟨hyx, hys⟩,
            fun h ↦ h.elim (fun hya ↦ ⟨hya ▸ hxa.symm, Or.inl hya⟩)
              fun ⟨hyx, hys⟩ ↦ ⟨hyx, Or.inr hys⟩⟩
        rw [heq, Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]; ring
      rw [herase]
      calc (f a + 4 * g a) * ((∏ x ∈ s, f x) + 4 * ∑ i ∈ s, g i * ∏ x ∈ s.erase i, f x)
          = f a * (∏ x ∈ s, f x) +
              4 * (g a * (∏ x ∈ s, f x) + f a * ∑ x ∈ s, g x * ∏ y ∈ s.erase x, f y) +
              16 * (g a * ∑ i ∈ s, g i * ∏ x ∈ s.erase i, f x) := by ring
        _ = _ := by rw [h16]; ring

private lemma det_add_four_mul_symm_zmod8 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M L : Matrix ι ι (ZMod 8)} (hM : Mᵀ = M) (hL : Lᵀ = L)
    (hdiag : ∀ i, (4 : ZMod 8) * L i i = 0) :
    (M + (4 : ZMod 8) • L).det = M.det := by
  have heps : ∀ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ZMod 8) * 4 = 4 := fun σ ↦ by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> decide
  have hterm : ∀ σ : Equiv.Perm ι,
      Equiv.Perm.sign σ • (∏ i : ι, (M + (4 : ZMod 8) • L) (σ i) i) =
        Equiv.Perm.sign σ • (∏ i : ι, M (σ i) i) +
          ∑ i : ι, (4 : ZMod 8) * L (σ i) i * ∏ j ∈ Finset.univ.erase i, M (σ j) j := fun σ ↦ by
    have hpr : (∏ i : ι, (M + (4 : ZMod 8) • L) (σ i) i) =
        ∏ i : ι, (M (σ i) i + 4 * L (σ i) i) := rfl
    rw [hpr, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul,
      prod_add_four_zmod8, mul_add, ← mul_assoc, heps, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by ring)
  have hsum : (M + (4 : ZMod 8) • L).det = M.det +
      ∑ p : Equiv.Perm ι × ι,
        (4 : ZMod 8) * L (p.1 p.2) p.2 * ∏ j ∈ Finset.univ.erase p.2, M (p.1 j) j := by
    rw [Matrix.det_apply, Matrix.det_apply, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ ↦ hterm σ
  suffices hzero : ∑ p : Equiv.Perm ι × ι,
      (4 : ZMod 8) * L (p.1 p.2) p.2 * ∏ j ∈ Finset.univ.erase p.2, M (p.1 j) j = 0 by
    rw [hsum, hzero, add_zero]
  refine Finset.sum_ninvolution (fun p : Equiv.Perm ι × ι ↦ (p.1⁻¹, p.1 p.2)) ?_ ?_ ?_ ?_
  · rintro ⟨σ, i⟩
    have hLsym : L (σ⁻¹ (σ i)) (σ i) = L (σ i) i := by
      simpa [transpose_apply] using congrFun (congrFun hL (σ i)) i
    have hprod : ∏ j ∈ Finset.univ.erase (σ i), M (σ⁻¹ j) j =
        ∏ k ∈ Finset.univ.erase i, M (σ k) k := by
      refine Finset.prod_bij (fun j _ ↦ σ⁻¹ j) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
        exact fun h ↦ hj (by simpa using congrArg σ h)
      · intro a _ b _ h; exact σ⁻¹.injective h
      · intro k hk
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
        exact ⟨σ k, Finset.mem_erase.mpr ⟨σ.injective.ne hk, Finset.mem_univ _⟩, by simp⟩
      · intro j _; simpa [transpose_apply] using congrFun (congrFun hM j) (σ⁻¹ j)
    simp only; rw [hLsym, hprod]
    have h8 : (8 : ZMod 8) = 0 := by decide
    calc (4 : ZMod 8) * L (σ i) i * (∏ k ∈ Finset.univ.erase i, M (σ k) k) +
          4 * L (σ i) i * ∏ k ∈ Finset.univ.erase i, M (σ k) k
        = 8 * (L (σ i) i * ∏ k ∈ Finset.univ.erase i, M (σ k) k) := by ring
      _ = 0 := by rw [h8, zero_mul]
  · rintro ⟨σ, i⟩ hne heq; exact hne (by simp only; rw [(Prod.mk.inj heq).2, hdiag, zero_mul])
  · intro _; exact Finset.mem_univ _
  · rintro ⟨σ, i⟩; ext <;> simp

private def symS8 (a b d : ZMod 8) : Matrix (Fin 2) (Fin 2) (ZMod 8) :=
  Matrix.of ![![2 * a, 2 * b - 1], ![2 * b - 1, 2 * d]]

private def invSymS8 (a b d : ZMod 8) : Matrix (Fin 2) (Fin 2) (ZMod 8) :=
  (4 * a * d - 1) • Matrix.of ![![2 * d, 1 - 2 * b], ![1 - 2 * b, 2 * a]]

private def swapFin2Z8 : Matrix (Fin 2) (Fin 2) (ZMod 8) := Matrix.of ![![0, 1], ![1, 0]]

private lemma odd_zmod8_sq (b : ZMod 8) : (2 * b - 1) ^ 2 = 1 := by revert b; decide

private lemma det_symS8 (a b d : ZMod 8) : (symS8 a b d).det = 4 * a * d - 1 := by
  rw [Matrix.det_fin_two]
  simp only [symS8, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
  calc 2 * a * (2 * d) - (2 * b - 1) * (2 * b - 1) = 4 * a * d - (2 * b - 1) ^ 2 := by ring
    _ = 4 * a * d - 1 := by rw [odd_zmod8_sq]

private lemma invSymS8_mul (a b d : ZMod 8) : invSymS8 a b d * symS8 a b d = 1 := by
  have hsq : (4 * a * d - 1) ^ 2 = 1 := by revert a d; decide
  have h2b := odd_zmod8_sq b
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [invSymS8, symS8, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
      Fin.zero_eq_one_iff, Nat.succ_ne_self, not_false_eq_true, one_ne_zero]
  · linear_combination (4 * a * d - 1) * (-h2b) + hsq
  · ring
  · ring
  · linear_combination (4 * a * d - 1) * (-h2b) + hsq

private lemma four_smul_invSymS8 (a b d : ZMod 8) :
    (4 : ZMod 8) • invSymS8 a b d = (4 : ZMod 8) • swapFin2Z8 := by
  have h8 : (8 : ZMod 8) = 0 := by decide
  have h16 : (16 : ZMod 8) = 0 := by decide
  have hm4 : (-4 : ZMod 8) = 4 := by decide
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [invSymS8, swapFin2Z8, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.smul_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_zero, mul_one]
  · linear_combination ((4 * a * d - 1) * d) * h8
  · linear_combination hm4 + b * h8 + (a * d * (1 - 2 * b)) * h16
  · linear_combination hm4 + b * h8 + (a * d * (1 - 2 * b)) * h16
  · linear_combination ((4 * a * d - 1) * a) * h8

private lemma det_add_transpose_block_zmod8 {n : ℕ}
    {A : Matrix (Fin 2) (Fin 2) ℤ} {B : Matrix (Fin 2) (Fin n) ℤ} {U : Matrix (Fin n) (Fin n) ℤ}
    (hA : A - Aᵀ = Matrix.of ![![0, -1], ![1, 0]]) :
    (((Matrix.fromBlocks A B Bᵀ U + (Matrix.fromBlocks A B Bᵀ U)ᵀ).det : ℤ) : ZMod 8) =
      (4 * (A 0 0 : ZMod 8) * (A 1 1 : ZMod 8) - 1) * (((U + Uᵀ).det : ℤ) : ZMod 8) := by
  have ha01 : A 0 1 - A 1 0 = -1 := by simpa using congrFun (congrFun hA 0) 1
  have h01 : A 0 1 + A 1 0 = 2 * A 1 0 - 1 := by linarith
  have h10 : A 1 0 + A 0 1 = 2 * A 1 0 - 1 := by linarith
  have hA8 : ((A + Aᵀ).map (Int.castRingHom (ZMod 8))) = symS8 (A 0 0) (A 1 0) (A 1 1) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [symS8, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.map_apply, Matrix.add_apply,
        Matrix.transpose_apply, Int.coe_castRingHom, Int.cast_add, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    · ring
    · simpa using congrArg (Int.castRingHom (ZMod 8)) h01
    · simpa using congrArg (Int.castRingHom (ZMod 8)) h10
    · ring
  let B8 : Matrix (Fin 2) (Fin n) (ZMod 8) := B.map (Int.castRingHom (ZMod 8))
  let U8 : Matrix (Fin n) (Fin n) (ZMod 8) := (U + Uᵀ).map (Int.castRingHom (ZMod 8))
  let T : Matrix (Fin 2) (Fin 2) (ZMod 8) := invSymS8 (A 0 0) (A 1 0) (A 1 1)
  let S : Matrix (Fin 2) (Fin 2) (ZMod 8) := symS8 (A 0 0) (A 1 0) (A 1 1)
  let L' : Matrix (Fin n) (Fin n) (ZMod 8) := B8ᵀ * swapFin2Z8 * B8
  have hmap : ((Matrix.fromBlocks A B Bᵀ U + (Matrix.fromBlocks A B Bᵀ U)ᵀ).map
      (Int.castRingHom (ZMod 8))) =
      Matrix.fromBlocks S ((2 : ZMod 8) • B8) ((2 : ZMod 8) • B8ᵀ) U8 := by
    have hfb : Matrix.fromBlocks A B Bᵀ U + (Matrix.fromBlocks A B Bᵀ U)ᵀ =
        Matrix.fromBlocks (A + Aᵀ) (B + B) (Bᵀ + Bᵀ) (U + Uᵀ) := by
      simp [fromBlocks_transpose, fromBlocks_add]
    rw [hfb]; ext (i | i) (j | j)
    · exact congrFun (congrFun hA8 i) j
    · simp [B8, two_mul]
    · simp [B8, two_mul]
    · rfl
  let Q : Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) (ZMod 8) :=
    Matrix.fromBlocks 1 0 ((6 : ZMod 8) • (B8ᵀ * T)) 1
  have hQdet : Q.det = 1 := by simp [Q]
  have hQmul : Q * Matrix.fromBlocks S ((2 : ZMod 8) • B8) ((2 : ZMod 8) • B8ᵀ) U8 =
      Matrix.fromBlocks S ((2 : ZMod 8) • B8) 0 (U8 + (4 : ZMod 8) • L') := by
    simp only [Q, fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, add_zero]
    have h62 : (6 : ZMod 8) + 2 = 0 := by decide
    have hbl : (6 : ZMod 8) • (B8ᵀ * T) * S + (2 : ZMod 8) • B8ᵀ = 0 := by
      rw [Matrix.smul_mul, Matrix.mul_assoc, invSymS8_mul, Matrix.mul_one, ← add_smul, h62,
        zero_smul]
    have hbr : (6 : ZMod 8) • (B8ᵀ * T) * ((2 : ZMod 8) • B8) + U8 = U8 + (4 : ZMod 8) • L' := by
      have h12 : (12 : ZMod 8) = 4 := by decide
      have hprod : (6 : ZMod 8) • (B8ᵀ * T) * ((2 : ZMod 8) • B8) =
          B8ᵀ * ((4 : ZMod 8) • T) * B8 := by
        ext i j; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
        calc 2 * (6 * (B8ᵀ * T * B8) i j) = (12 : ZMod 8) * (B8ᵀ * T * B8) i j := by ring
          _ = 4 * (B8ᵀ * T * B8) i j := by rw [h12]
      rw [hprod, four_smul_invSymS8, Matrix.mul_smul, Matrix.smul_mul, add_comm]
    rw [hbl, hbr]
  have hU8symm : U8ᵀ = U8 := by ext i j; simp [U8, add_comm]
  have hL'symm : L'ᵀ = L' := by
    have hJ : swapFin2Z8ᵀ = swapFin2Z8 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    calc L'ᵀ = B8ᵀ * (swapFin2Z8ᵀ * B8) := by simp [L', Matrix.transpose_mul, Matrix.mul_assoc]
      _ = L' := by rw [hJ, ← Matrix.mul_assoc]
  have hL'diag : ∀ i, (4 : ZMod 8) * L' i i = 0 := fun i ↦ by
    have h8 : (8 : ZMod 8) = 0 := by decide
    have hentry : L' i i = B8 1 i * B8 0 i + B8 0 i * B8 1 i := by
      simp [L', swapFin2Z8, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hentry]
    calc (4 : ZMod 8) * (B8 1 i * B8 0 i + B8 0 i * B8 1 i) = 8 * (B8 0 i * B8 1 i) := by ring
      _ = 0 := by rw [h8, zero_mul]
  have hdetQ := congrArg Matrix.det hQmul
  rw [Matrix.det_mul, hQdet, one_mul, Matrix.det_fromBlocks_zero₂₁,
    det_add_four_mul_symm_zmod8 hU8symm hL'symm hL'diag, det_symS8] at hdetQ
  have hcast {K : Type} [Fintype K] [DecidableEq K] (M : Matrix K K ℤ) :
      ((M.det : ℤ) : ZMod 8) = (M.map (Int.castRingHom (ZMod 8))).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, Int.coe_castRingHom]
  rw [hcast (Matrix.fromBlocks A B Bᵀ U + (Matrix.fromBlocks A B Bᵀ U)ᵀ), hmap, hdetQ,
    hcast (U + Uᵀ)]

private lemma seifertArfInvariant_plane_of_sub_transpose {A : Matrix (Fin 2) (Fin 2) ℤ}
    (hA : A - Aᵀ = Matrix.of ![![0, -1], ![1, 0]]) :
    seifertArfInvariant A = (A 0 0 : ZMod 2) * (A 1 1 : ZMod 2) := by
  have h01 : (A 0 1 : ZMod 2) + (A 1 0 : ZMod 2) = 1 := by
    have hsub : ∀ u v : ZMod 2, u - v = u + v := by decide
    have h := congrArg (Int.castRingHom (ZMod 2)) (congrFun (congrFun hA 0) 1)
    simpa [hsub] using h
  have hc2 : ∀ c : ZMod 2, c * c = c := by decide
  have hquad : ∀ x : Fin 2 → ZMod 2,
      seifertModTwoQuad A x = x 0 * (A 0 0 : ZMod 2) + x 1 * (A 1 1 : ZMod 2) + x 0 * x 1 := by
    intro x
    simp only [seifertModTwoQuad_def, Fin.sum_univ_two, Fin.isValue]
    calc x 0 * (A 0 0 : ZMod 2) * x 0 + x 0 * (A 0 1 : ZMod 2) * x 1 +
          (x 1 * (A 1 0 : ZMod 2) * x 0 + x 1 * (A 1 1 : ZMod 2) * x 1)
        = (x 0 * x 0) * (A 0 0 : ZMod 2) + (x 1 * x 1) * (A 1 1 : ZMod 2) +
            x 0 * x 1 * ((A 0 1 : ZMod 2) + (A 1 0 : ZMod 2)) := by ring
      _ = x 0 * (A 0 0 : ZMod 2) + x 1 * (A 1 1 : ZMod 2) + x 0 * x 1 := by
            rw [hc2, hc2, h01, mul_one]
  have hgauss : seifertArfGaussSum A =
      (-1 : ℤ) ^ ((A 0 0 : ZMod 2) * (A 1 1 : ZMod 2)).val * 2 := by
    rw [seifertArfGaussSum_def]
    simp_rw [hquad]
    have heq := (finTwoArrowEquiv (ZMod 2)).sum_comp fun p : ZMod 2 × ZMod 2 ↦
      (-1 : ℤ) ^ (p.1 * (A 0 0 : ZMod 2) + p.2 * (A 1 1 : ZMod 2) + p.1 * p.2).val
    change (∑ x : Fin 2 → ZMod 2,
      (-1 : ℤ) ^ (x 0 * (A 0 0 : ZMod 2) + x 1 * (A 1 1 : ZMod 2) + x 0 * x 1).val) = _ at heq
    rw [heq, sum_plane_arf_gauss, mul_comm]
  exact seifertArfInvariant_eq_of_gaussSum_eq (by decide) hgauss

private lemma four_mul_int_eq_four_mul_zmod2_val (x : ℤ) :
    (4 : ZMod 8) * (x : ZMod 8) = 4 * ((x : ZMod 2).val : ZMod 8) := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have h8 : (8 : ZMod 8) = 0 := by decide
  rcases Int.even_or_odd x with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm2 : ((m + m : ℤ) : ZMod 2) = 0 := by
      push_cast; linear_combination (m : ZMod 2) * h2
    rw [hm2, ZMod.val_zero, Nat.cast_zero, mul_zero]; push_cast
    linear_combination (m : ZMod 8) * h8
  · have hm2 : ((2 * m + 1 : ℤ) : ZMod 2) = 1 := by push_cast; rw [h2, zero_mul, zero_add]
    rw [hm2, ZMod.val_one, Nat.cast_one, mul_one]; push_cast
    linear_combination (m : ZMod 8) * h8

private lemma one_add_four_val_mul (x y : ZMod 2) :
    (1 + 4 * (x.val : ZMod 8)) * (1 + 4 * (y.val : ZMod 8)) =
      1 + 4 * ((x + y).val : ZMod 8) := by revert x y; decide

private lemma det_add_transpose_block_zmod8_gen {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix (Fin 2) (Fin 2) ℤ} {B : Matrix (Fin 2) κ ℤ} {U : Matrix κ κ ℤ}
    (hA : A - Aᵀ = Matrix.of ![![0, -1], ![1, 0]]) :
    (((Matrix.fromBlocks A B Bᵀ U + (Matrix.fromBlocks A B Bᵀ U)ᵀ).det : ℤ) : ZMod 8) =
      (4 * (A 0 0 : ZMod 8) * (A 1 1 : ZMod 8) - 1) * (((U + Uᵀ).det : ℤ) : ZMod 8) := by
  let e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  let E : Fin 2 ⊕ Fin (Fintype.card κ) ≃ Fin 2 ⊕ κ := Equiv.sumCongr (Equiv.refl _) e
  have hsub : (Matrix.fromBlocks A B Bᵀ U + (Matrix.fromBlocks A B Bᵀ U)ᵀ).submatrix E E =
      Matrix.fromBlocks A (B.submatrix id e) (B.submatrix id e)ᵀ (U.submatrix e e) +
        (Matrix.fromBlocks A (B.submatrix id e) (B.submatrix id e)ᵀ (U.submatrix e e))ᵀ := by
    ext (i | x) (j | y) <;> simp [E]
  have hsubU : (U.submatrix e e + (U.submatrix e e)ᵀ) = (U + Uᵀ).submatrix e e := rfl
  rw [← det_submatrix_equiv_self E (Matrix.fromBlocks A B Bᵀ U + _), hsub,
    det_add_transpose_block_zmod8 hA, hsubU, det_submatrix_equiv_self]

private lemma det_add_transpose_zmod8_of_eq_J :
    ∀ g : ℕ, ∀ W : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, W - Wᵀ = Matrix.J (Fin g) ℤ →
      (((-1 : ℤ) ^ g * (W + Wᵀ).det : ℤ) : ZMod 8) =
        1 + 4 * ((seifertArfInvariant W).val : ZMod 8)
  | 0, W, _ => by simp
  | g + 1, W, hW => by
      let e := LinearMap.BilinForm.finTwoProdFinSumEquiv g
      let W' := W.submatrix e e
      have hW'_int : W' - W'ᵀ =
          Matrix.fromBlocks (Matrix.of ![![0, -1], ![1, 0]]) 0 0 (Matrix.J (Fin g) ℤ) := by
        rw [← seifertIntersection_def, show W' = W.submatrix _ _ from rfl,
          seifertIntersection_submatrix, seifertIntersection_def, hW,
          submatrix_finTwoProdFinSumEquiv_J]
      let A := W'.toBlocks₁₁; let B := W'.toBlocks₁₂; let U := W'.toBlocks₂₂
      have h11 : A - Aᵀ = Matrix.of ![![0, -1], ![1, 0]] := by
        ext i j; exact congrFun (congrFun hW'_int (Sum.inl i)) (Sum.inl j)
      have h21 : W'.toBlocks₂₁ = Bᵀ := by
        ext x i
        have h := congrFun (congrFun hW'_int (Sum.inl i)) (Sum.inr x)
        change W' (Sum.inl i) (Sum.inr x) - W' (Sum.inr x) (Sum.inl i) = 0 at h
        change W' (Sum.inr x) (Sum.inl i) = W' (Sum.inl i) (Sum.inr x); linarith
      have hU_J : U - Uᵀ = Matrix.J (Fin g) ℤ := by
        ext x y; exact congrFun (congrFun hW'_int (Sum.inr x)) (Sum.inr y)
      have hW'_eq : W' = Matrix.fromBlocks A B Bᵀ U := by
        have hfb := W'.fromBlocks_toBlocks.symm; rwa [h21] at hfb
      have hdet_sym : (W' + W'ᵀ).det = (W + Wᵀ).det := by
        have hs : W' + W'ᵀ = (W + Wᵀ).submatrix e e := rfl
        rw [hs, det_submatrix_equiv_self]
      have harfW : seifertArfInvariant W = seifertArfInvariant A + seifertArfInvariant U := by
        have hAodd : ((A - Aᵀ).det : ZMod 2) ≠ 0 := by rw [h11, Matrix.det_fin_two]; decide
        have hUodd : ((U - Uᵀ).det : ZMod 2) ≠ 0 := by rw [hU_J, Matrix.det_J]; decide
        rw [← seifertArfInvariant_submatrix_equiv e W,
          show W.submatrix e e = W' from rfl,
          hW'_eq, seifertArfInvariant_fromBlocks_symm B hAodd hUodd]
      have harfA : seifertArfInvariant A = (A 0 0 : ZMod 2) * (A 1 1 : ZMod 2) :=
        seifertArfInvariant_plane_of_sub_transpose h11
      have h4A : 1 - (4 : ZMod 8) * (A 0 0 : ZMod 8) * (A 1 1 : ZMod 8) =
          1 + 4 * ((seifertArfInvariant A).val : ZMod 8) := by
        have h8 : (-4 : ZMod 8) = 4 := by decide
        have hcast : ((A 0 0 * A 1 1 : ℤ) : ZMod 2) = seifertArfInvariant A := by
          rw [harfA, Int.cast_mul]
        calc 1 - (4 : ZMod 8) * (A 0 0 : ZMod 8) * (A 1 1 : ZMod 8)
            = 1 + (-4 : ZMod 8) * ((A 0 0 * A 1 1 : ℤ) : ZMod 8) := by push_cast; ring
          _ = 1 + 4 * (((A 0 0 * A 1 1 : ℤ) : ZMod 2).val : ZMod 8) := by
                rw [h8, four_mul_int_eq_four_mul_zmod2_val]
          _ = 1 + 4 * ((seifertArfInvariant A).val : ZMod 8) := by rw [hcast]
      have hrec := det_add_transpose_zmod8_of_eq_J g U hU_J
      have hblk := det_add_transpose_block_zmod8_gen (B := B) (U := U) h11
      rw [← hW'_eq, hdet_sym] at hblk
      calc (((-1 : ℤ) ^ (g + 1) * (W + Wᵀ).det : ℤ) : ZMod 8)
          = -((-1 : ZMod 8) ^ g * (((W + Wᵀ).det : ℤ) : ZMod 8)) := by push_cast; ring
        _ = (1 - 4 * (A 0 0 : ZMod 8) * (A 1 1 : ZMod 8)) *
              (((-1 : ℤ) ^ g * (U + Uᵀ).det : ℤ) : ZMod 8) := by rw [hblk]; push_cast; ring
        _ = (1 + 4 * ((seifertArfInvariant A).val : ZMod 8)) *
              (1 + 4 * ((seifertArfInvariant U).val : ZMod 8)) := by rw [h4A, hrec]
        _ = 1 + 4 * ((seifertArfInvariant W).val : ZMod 8) := by rw [harfW, one_add_four_val_mul]

/-- **Levine–Robertello modulo-`8` determinant theorem**: for every integer square matrix `V` with
`(V - Vᵀ).det = 1`, `Δ_V(-1) ≡ 1 + 4 * (seifertArfInvariant V).val [ZMOD 8]`. -/
theorem eval₂_neg_one_alexander_modEq_eight_arf {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℤ} (hV : (V - Vᵀ).det = 1) :
    eval₂ (RingHom.id ℤ) (-1 : ℤˣ) (alexander V) ≡
      1 + 4 * ((seifertArfInvariant V).val : ℤ) [ZMOD 8] := by
  obtain ⟨g, e, P, hP, hPJ⟩ :=
    (isKnotSeifertMatrix_iff.mpr hV).exists_congr_seifertIntersection_eq_J
  have hPsq : P.det ^ 2 = 1 := by rcases Int.isUnit_eq_one_or hP with h | h <;> simp [h]
  let W := P * V.submatrix e e * Pᵀ
  have hW_J : W - Wᵀ = Matrix.J (Fin g) ℤ := by
    rwa [← seifertIntersection_def, seifertIntersection_congr, seifertIntersection_submatrix]
  have halex : alexander W = alexander V := by
    rw [alexander_congruence_of_det_sq_eq_one _ hPsq, Matrix.alexander_submatrix_equiv_self]
  have harf : seifertArfInvariant W = seifertArfInvariant V := by
    rw [seifertArfInvariant_congr hP, seifertArfInvariant_submatrix_equiv]
  have heval : eval₂ (RingHom.id ℤ) (-1 : ℤˣ) (alexander W) = (-1 : ℤ) ^ g * (W + Wᵀ).det := by
    rw [eval₂_neg_one_alexander_eq_det, Fintype.card_sum, Fintype.card_fin]
    have hdiv : (g + g) / 2 + (g + g) = g + 2 * g := by omega
    have hpow : (-1 : ℤ) ^ (g + 2 * g) = (-1 : ℤ) ^ g := by rw [pow_add, pow_mul]; norm_num
    rw [hdiv, hpow]
  rw [← halex, ← harf, heval]
  refine (ZMod.intCast_eq_intCast_iff _ _ 8).mp ?_
  rw [det_add_transpose_zmod8_of_eq_J g W hW_J]; push_cast; rfl

/-- Subtraction-sign form of the Levine–Robertello modulo-`8` congruence: for `(V - Vᵀ).det = 1`,
`Δ_V(-1) ≡ 1 - 4 * (seifertArfInvariant V).val [ZMOD 8]`. -/
theorem eval₂_neg_one_alexander_modEq_eight_arf_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℤ} (hV : (V - Vᵀ).det = 1) :
    eval₂ (RingHom.id ℤ) (-1 : ℤˣ) (alexander V) ≡
      1 - 4 * ((seifertArfInvariant V).val : ℤ) [ZMOD 8] := by
  refine (eval₂_neg_one_alexander_modEq_eight_arf hV).trans
    ((ZMod.intCast_eq_intCast_iff _ _ 8).mp ?_)
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (seifertArfInvariant V) with h | h <;>
    rw [h] <;> decide

/-- Characterization of `seifertArfInvariant V = 0` via `Δ_V(-1) ≡ 1 [ZMOD 8]`. -/
theorem seifertArfInvariant_eq_zero_iff_modEq_eight {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℤ} (hV : (V - Vᵀ).det = 1) :
    seifertArfInvariant V = 0 ↔
      eval₂ (RingHom.id ℤ) (-1 : ℤˣ) (alexander V) ≡ 1 [ZMOD 8] := by
  have hmod := eval₂_neg_one_alexander_modEq_eight_arf hV
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (seifertArfInvariant V) with h | h <;>
    rw [h] at hmod ⊢
  · simp only [ZMod.val_zero, CharP.cast_eq_zero, mul_zero, add_zero] at hmod
    exact ⟨fun _ ↦ hmod, fun _ ↦ rfl⟩
  · simp only [ZMod.val_one, Nat.cast_one, mul_one, (by norm_num : (1 : ℤ) + 4 = 5)] at hmod
    exact ⟨fun h0 ↦ absurd h0 one_ne_zero, fun h1 ↦ absurd (hmod.symm.trans h1) (by decide)⟩

/-- Characterization of `seifertArfInvariant V = 1` via `Δ_V(-1) ≡ 5 [ZMOD 8]`. -/
theorem seifertArfInvariant_eq_one_iff_modEq_eight {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℤ} (hV : (V - Vᵀ).det = 1) :
    seifertArfInvariant V = 1 ↔
      eval₂ (RingHom.id ℤ) (-1 : ℤˣ) (alexander V) ≡ 5 [ZMOD 8] := by
  have hmod := eval₂_neg_one_alexander_modEq_eight_arf hV
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (seifertArfInvariant V) with h | h <;>
    rw [h] at hmod ⊢
  · simp only [ZMod.val_zero, CharP.cast_eq_zero, mul_zero, add_zero] at hmod
    exact ⟨fun h1 ↦ absurd h1 zero_ne_one, fun h5 ↦ absurd (hmod.symm.trans h5) (by decide)⟩
  · simp only [ZMod.val_one, Nat.cast_one, mul_one, (by norm_num : (1 : ℤ) + 4 = 5)] at hmod
    exact ⟨fun _ ↦ hmod, fun _ ↦ rfl⟩

private lemma natAbs_modEq_eight_or_neg_iff (d r : ℤ) :
    ((d.natAbs : ℤ) ≡ r [ZMOD 8] ∨ (d.natAbs : ℤ) ≡ -r [ZMOD 8]) ↔
      (d ≡ r [ZMOD 8] ∨ d ≡ -r [ZMOD 8]) := by
  rcases Int.natAbs_eq d with hd | hd
  · rw [← hd]
  · have hneg : (d.natAbs : ℤ) = -d := by omega
    rw [hneg]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr (by simpa using h1.neg))
        (fun h2 ↦ Or.inl (by simpa using h2.neg)),
      fun h ↦ h.elim (fun h1 ↦ Or.inr h1.neg) (fun h2 ↦ Or.inl (by simpa using h2.neg))⟩

/-- Characterization of `seifertArfInvariant V = 0` via the knot determinant modulo `8`: for every
integer knot Seifert matrix (`(V - Vᵀ).det = 1`), `seifertArfInvariant V = 0` if and only if
`knotDeterminant V ≡ ±1 (mod 8)`. -/
theorem seifertArfInvariant_eq_zero_iff_knotDeterminant_modEq_eight
    {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Matrix ι ι ℤ} (hV : (V - Vᵀ).det = 1) :
    seifertArfInvariant V = 0 ↔
      (knotDeterminant V : ℤ) ≡ 1 [ZMOD 8] ∨ (knotDeterminant V : ℤ) ≡ -1 [ZMOD 8] := by
  rw [knotDeterminant_def, natAbs_modEq_eight_or_neg_iff,
    seifertArfInvariant_eq_zero_iff_modEq_eight hV]
  have hmod := eval₂_neg_one_alexander_modEq_eight_arf hV
  refine ⟨Or.inl, fun h ↦ h.elim id fun hm1 ↦ ?_⟩
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (seifertArfInvariant V) with h0 | h1
  · rw [h0] at hmod
    simp only [ZMod.val_zero, CharP.cast_eq_zero, mul_zero, add_zero] at hmod
    exact hmod
  · rw [h1] at hmod
    simp only [ZMod.val_one, Nat.cast_one, mul_one, (by norm_num : (1 : ℤ) + 4 = 5)] at hmod
    exact absurd (hmod.symm.trans hm1) (by decide)

/-- Characterization of `seifertArfInvariant V = 1` via the knot determinant modulo `8`: for every
integer knot Seifert matrix (`(V - Vᵀ).det = 1`), `seifertArfInvariant V = 1` if and only if
`knotDeterminant V ≡ ±3 (mod 8)`. -/
theorem seifertArfInvariant_eq_one_iff_knotDeterminant_modEq_eight
    {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Matrix ι ι ℤ} (hV : (V - Vᵀ).det = 1) :
    seifertArfInvariant V = 1 ↔
      (knotDeterminant V : ℤ) ≡ 3 [ZMOD 8] ∨ (knotDeterminant V : ℤ) ≡ -3 [ZMOD 8] := by
  rw [knotDeterminant_def, natAbs_modEq_eight_or_neg_iff,
    seifertArfInvariant_eq_one_iff_modEq_eight hV]
  have hmod := eval₂_neg_one_alexander_modEq_eight_arf hV
  refine ⟨fun h5 ↦ Or.inr (h5.trans (by decide : (5 : ℤ) ≡ -3 [ZMOD 8])), fun h ↦ ?_⟩
  rcases h with h3 | hm3
  · rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (seifertArfInvariant V) with h0 | h1
    · rw [h0] at hmod
      simp only [ZMod.val_zero, CharP.cast_eq_zero, mul_zero, add_zero] at hmod
      exact absurd (hmod.symm.trans h3) (by decide)
    · rw [h1] at hmod
      simp only [ZMod.val_one, Nat.cast_one, mul_one, (by norm_num : (1 : ℤ) + 4 = 5)] at hmod
      exact absurd (hmod.symm.trans h3) (by decide)
  · exact hm3.trans (by decide : (-3 : ℤ) ≡ 5 [ZMOD 8])

/-- Modulo-`8` relation between `Δ_V(-1)` and the quadratic Conway coefficient `c₂(V)`. -/
theorem eval₂_neg_one_alexander_modEq_eight_conway {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℤ} (hV : (V - Vᵀ).det = 1) :
    eval₂ (RingHom.id ℤ) (-1 : ℤˣ) (alexander V) ≡
      1 + 4 * ((V.conwayPolynomial.coeff 2 : ZMod 2).val : ℤ) [ZMOD 8] := by
  have h8 : eval₂ (RingHom.id ℤ) (-1 : ℤˣ) (alexander V) ≡
      1 - 4 * cassonConwayCoeff V [ZMOD 8] :=
    (eval₂_neg_one_alexander_modEq_sixteen V hV).of_dvd (by norm_num)
  refine h8.trans ((ZMod.intCast_eq_intCast_iff _ _ 8).mp ?_)
  have hm4 : (-4 : ZMod 8) = 4 := by decide
  rw [cassonConwayCoeff_def]; push_cast
  calc (1 : ZMod 8) - 4 * (V.conwayPolynomial.coeff 2 : ZMod 8)
      = 1 + (-4 : ZMod 8) * (V.conwayPolynomial.coeff 2 : ZMod 8) := by ring
    _ = 1 + 4 * ((V.conwayPolynomial.coeff 2 : ZMod 2).val : ZMod 8) := by
          rw [hm4, four_mul_int_eq_four_mul_zmod2_val]

/-- **Kauffman–Conway–Robertello coefficient formula for the Arf invariant**: for every integer
square matrix `V` with `(V - Vᵀ).det = 1`,
`seifertArfInvariant V = (V.conwayPolynomial.coeff 2 : ZMod 2)`. -/
theorem seifertArfInvariant_eq_coeff_two_conwayPolynomial {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℤ} (hV : (V - Vᵀ).det = 1) :
    seifertArfInvariant V = (V.conwayPolynomial.coeff 2 : ZMod 2) := by
  have hmod := (eval₂_neg_one_alexander_modEq_eight_arf hV).symm.trans
    (eval₂_neg_one_alexander_modEq_eight_conway hV)
  have hz8 : (1 : ZMod 8) + 4 * ((seifertArfInvariant V).val : ZMod 8) =
      1 + 4 * (((V.conwayPolynomial.coeff 2 : ZMod 2).val : ℤ) : ZMod 8) := by
    simpa using (ZMod.intCast_eq_intCast_iff _ _ 8).mpr hmod
  have hinj : ∀ a b : ZMod 2,
      (1 : ZMod 8) + 4 * (a.val : ZMod 8) = 1 + 4 * ((b.val : ℤ) : ZMod 8) → a = b := by decide
  exact hinj _ _ hz8

/-- **Casson–Conway reduction formula for the Arf invariant**: for every integer knot Seifert
matrix `V` (`(V - Vᵀ).det = 1`), `seifertArfInvariant V` equals the modulo-`2` reduction of the
Casson–Conway invariant `cassonConwayCoeff V`. -/
theorem seifertArfInvariant_eq_cassonConwayCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℤ} (hV : (V - Vᵀ).det = 1) :
    seifertArfInvariant V = ((cassonConwayCoeff V : ℤ) : ZMod 2) := by
  rw [cassonConwayCoeff_def, seifertArfInvariant_eq_coeff_two_conwayPolynomial hV]

end LevineRobertello

/-! ### Concordance invariance, slice obstruction, and concrete `Fin 2` witnesses -/

section ConcordanceAndWitnesses

/-- **Metabolic vanishing of the Arf invariant**: every metabolic integer Seifert matrix with
unimodular intersection form `IsUnit (V - Vᵀ).det` satisfies `seifertArfInvariant V = 0`. -/
theorem IsMetabolicSeifertMatrix.seifertArfInvariant_eq_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] {V : Matrix ι ι ℤ} (hmet : IsMetabolicSeifertMatrix V)
    (hdet : IsUnit (V - Vᵀ).det) : seifertArfInvariant V = 0 :=
  (seifertArfInvariant_eq_zero_iff_modEq_eight
    ((isUnit_det_seifertIntersection_iff V).mp hdet)).mpr
    (hmet.eval₂_neg_one_alexander_modEq_eight hdet)

/-- **Algebraic sliceness obstruction**: every algebraically slice integral square matrix `X` with
`IsUnit (X.2 - X.2ᵀ).det` satisfies `seifertArfInvariant X.2 = 0`. -/
theorem IntegralSquareMatrix.IsAlgebraicallySlice.seifertArfInvariant_eq_zero
    {X : IntegralSquareMatrix} (hX : IntegralSquareMatrix.IsAlgebraicallySlice X)
    (hdet : IsUnit (X.2 - X.2ᵀ).det) : seifertArfInvariant X.2 = 0 :=
  (seifertArfInvariant_eq_zero_iff_modEq_eight
    ((isUnit_det_seifertIntersection_iff X.2).mp hdet)).mpr
    (hX.eval₂_neg_one_alexander_modEq_eight hdet)

/-- **Algebraic concordance invariance of `seifertArfInvariant`**: if `X` and `Y` are algebraically
concordant integral square matrices with unimodular intersection forms `IsUnit (X.2 - X.2ᵀ).det`
and `IsUnit (Y.2 - Y.2ᵀ).det`, then `seifertArfInvariant X.2 = seifertArfInvariant Y.2`. -/
theorem IntegralSquareMatrix.AlgebraicallyConcordant.seifertArfInvariant_eq
    {X Y : IntegralSquareMatrix} (hXY : IntegralSquareMatrix.AlgebraicallyConcordant X Y)
    (hX : IsUnit (X.2 - X.2ᵀ).det) (hY : IsUnit (Y.2 - Y.2ᵀ).det) :
    seifertArfInvariant X.2 = seifertArfInvariant Y.2 := by
  rcases X with ⟨m, V⟩
  rcases Y with ⟨n, W⟩
  dsimp only at hX hY ⊢
  have hVKnot : TauCeti.KnotTheory.IsKnotSeifertMatrix V :=
    (isKnotSeifertMatrix_int_iff_isUnit V).mpr hX
  have hWKnot : TauCeti.KnotTheory.IsKnotSeifertMatrix W :=
    (isKnotSeifertMatrix_int_iff_isUnit W).mpr hY
  have hslice : IntegralSquareMatrix.IsAlgebraicallySlice
      (IntegralSquareMatrix.orthogonalSum ⟨m, V⟩ (IntegralSquareMatrix.neg ⟨n, W⟩)) :=
    (IntegralSquareMatrix.algebraicallyConcordant_iff _ _).mp hXY
  have hSumKnot : TauCeti.KnotTheory.IsKnotSeifertMatrix
      ((Matrix.fromBlocks V 0 0 (-W)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) :=
    (hVKnot.fromBlocks_zero hWKnot.neg).submatrix_equiv finSumFinEquiv.symm
  have hdetSum : IsUnit ((IntegralSquareMatrix.orthogonalSum ⟨m, V⟩
      (IntegralSquareMatrix.neg ⟨n, W⟩)).2 -
      (IntegralSquareMatrix.orthogonalSum ⟨m, V⟩ (IntegralSquareMatrix.neg ⟨n, W⟩)).2ᵀ).det := by
    rw [IntegralSquareMatrix.neg_mk, IntegralSquareMatrix.orthogonalSum_mk]
    exact (isKnotSeifertMatrix_int_iff_isUnit _).mp hSumKnot
  have hzero := hslice.seifertArfInvariant_eq_zero hdetSum
  have hVodd : ((V - Vᵀ).det : ZMod 2) ≠ 0 := by
    rw [TauCeti.KnotTheory.isKnotSeifertMatrix_iff.mp hVKnot]; decide
  have hWodd : ((-W - (-W)ᵀ).det : ZMod 2) ≠ 0 := by
    rw [TauCeti.KnotTheory.isKnotSeifertMatrix_iff.mp hWKnot.neg]; decide
  rw [IntegralSquareMatrix.neg_mk, IntegralSquareMatrix.orthogonalSum_mk] at hzero
  dsimp only at hzero
  rw [seifertArfInvariant_submatrix_equiv, seifertArfInvariant_fromBlocks_zero hVodd hWodd,
    seifertArfInvariant_neg] at hzero
  have h2 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
  exact h2 _ _ hzero

/-- The right-handed trefoil Seifert matrix (`3₁`) has Arf invariant `1`. -/
@[simp, grind =]
theorem seifertArfInvariant_trefoilSeifertMatrix :
    seifertArfInvariant trefoilSeifertMatrix = 1 := by
  rw [seifertArfInvariant_eq_cassonConwayCoeff det_sub_transpose_trefoilSeifertMatrix,
    cassonConwayCoeff_trefoilSeifertMatrix]; rfl

/-- The figure-eight Seifert matrix (`4₁`) has Arf invariant `1`. -/
@[simp, grind =]
theorem seifertArfInvariant_figureEightSeifertMatrix :
    seifertArfInvariant figureEightSeifertMatrix = 1 := by
  rw [seifertArfInvariant_eq_cassonConwayCoeff det_sub_transpose_figureEightSeifertMatrix,
    cassonConwayCoeff_figureEightSeifertMatrix]; decide

/-- The stevedore Seifert matrix (`6₁`) has Arf invariant `0`. -/
@[simp, grind =]
theorem seifertArfInvariant_stevedoreSeifertMatrix :
    seifertArfInvariant stevedoreSeifertMatrix = 0 :=
  isMetabolicSeifertMatrix_stevedoreSeifertMatrix.seifertArfInvariant_eq_zero
    (det_sub_transpose_stevedoreSeifertMatrix ▸ isUnit_one)

/-- Explicit unimodular amphicheiral congruence `P * V_{4₁} * Pᵀ = -V_{4₁}` for the figure-eight
knot Seifert matrix via `P = Matrix.of ![![0, 1], ![1, 1]]` (`det P = -1`). -/
theorem congr_figureEightSeifertMatrix_eq_neg :
    let P : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, 1], ![1, 1]]
    IsUnit P.det ∧ P * figureEightSeifertMatrix * Pᵀ = -figureEightSeifertMatrix := by
  refine ⟨by rw [Matrix.det_fin_two]; norm_num, ?_⟩
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.neg_apply,
    figureEightSeifertMatrix_apply]
  fin_cases i <;> fin_cases j <;> norm_num

/-- Amphicheiral S-equivalence witness: `figureEightSeifertMatrix` is S-equivalent to its own
entrywise negation `-figureEightSeifertMatrix`. -/
theorem sEquivalent_figureEightSeifertMatrix_neg :
    IntegralSquareMatrix.SEquivalent ⟨2, figureEightSeifertMatrix⟩
      (IntegralSquareMatrix.neg ⟨2, figureEightSeifertMatrix⟩) := by
  obtain ⟨hP, hcong⟩ := congr_figureEightSeifertMatrix_eq_neg
  simpa only [IntegralSquareMatrix.neg_mk, hcong] using
    IntegralSquareMatrix.sEquivalent_congr figureEightSeifertMatrix
      (Matrix.of ![![0, 1], ![1, 1]]) hP

/-- Explicit `4 × 4` metabolicity witness for `V_{4₁} ⊕ V_{4₁}` (`fromBlocks V_{4₁} 0 0 V_{4₁}`). -/
theorem isMetabolicSeifertMatrix_fromBlocks_figureEightSeifertMatrix :
    IsMetabolicSeifertMatrix
      (Matrix.fromBlocks figureEightSeifertMatrix 0 0 figureEightSeifertMatrix) := by
  obtain ⟨hP, hcong⟩ := congr_figureEightSeifertMatrix_eq_neg
  let P₂ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, 1], ![1, 1]]
  let Q : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ := Matrix.fromBlocks 1 0 0 P₂
  have hQ : IsUnit Q.det := by rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]; exact hP
  have hQmul : Q * Matrix.fromBlocks figureEightSeifertMatrix 0 0 figureEightSeifertMatrix * Qᵀ =
      Matrix.fromBlocks figureEightSeifertMatrix 0 0 (-figureEightSeifertMatrix) := by
    simp only [Q, fromBlocks_transpose, transpose_one, transpose_zero, fromBlocks_multiply,
      Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    exact congrArg (Matrix.fromBlocks figureEightSeifertMatrix 0 0) hcong
  exact (isMetabolicSeifertMatrix_congr_iff hQ _).mp
    (hQmul ▸ isMetabolicSeifertMatrix_fromBlocks_neg_self figureEightSeifertMatrix)

/-- **Order-`2` algebraic concordance witness**: the figure-eight Seifert matrix
`⟨2, figureEightSeifertMatrix⟩` is not algebraically slice (`seifertArfInvariant = 1 ≠ 0`), yet its
orthogonal double `V_{4₁} ⊕ V_{4₁}` is algebraically slice. -/
theorem isAlgebraicallySlice_orthogonalSum_figureEightSeifertMatrix :
    ¬ IntegralSquareMatrix.IsAlgebraicallySlice ⟨2, figureEightSeifertMatrix⟩ ∧
      IntegralSquareMatrix.IsAlgebraicallySlice
        (IntegralSquareMatrix.orthogonalSum
          ⟨2, figureEightSeifertMatrix⟩ ⟨2, figureEightSeifertMatrix⟩) := by
  refine ⟨fun hslice ↦ ?_, ?_⟩
  · have hdet : IsUnit (figureEightSeifertMatrix - figureEightSeifertMatrixᵀ).det :=
      det_sub_transpose_figureEightSeifertMatrix ▸ isUnit_one
    have h0 := hslice.seifertArfInvariant_eq_zero hdet
    rw [seifertArfInvariant_figureEightSeifertMatrix] at h0
    exact one_ne_zero h0
  · rw [IntegralSquareMatrix.orthogonalSum_mk]
    exact ((isMetabolicSeifertMatrix_fromBlocks_figureEightSeifertMatrix).submatrix_equiv
      finSumFinEquiv.symm).isAlgebraicallySlice

end ConcordanceAndWitnesses

end TauCeti.KnotTheory
