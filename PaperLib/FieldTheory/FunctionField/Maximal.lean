module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.FunctionFieldZeta
public import PaperLib.NumberTheory.FunctionField.ZetaSeries
public import Mathlib.FieldTheory.Finite.GaloisField
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Finrank
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Automorphism

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.BombieriWeilCurve
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.CurveRiemannHypothesis
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.CurveZetaEuler
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Genus
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.PointPlace
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.WorkedExamples
import TauCeti.FieldTheory.FunctionField.Place.ConstantField
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv
import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc

/-!
# Maximal Function Fields over Finite Fields

This module develops the foundational theory of maximal algebraic function fields over finite
constant fields:

1. **Maximal function fields and Hasse--Weil bounds** (`FunctionField.IsMaximal`,
   `FunctionField.rationalPlaceCard_le_hasseWeil`,
   `FunctionField.genus_eq_zero_or_isSquare_natCard_of_isMaximal`,
   `FunctionField.isMaximal_of_genus_eq_zero`, `FunctionField.isMaximal_ratFunc`): defining
   maximality as attainment of the Hasse--Weil upper bound
   $N(F) = |k| + 1 + 2 g(F) \sqrt{|k|}$, proving the Hasse--Weil upper and lower rational-place
   bounds, the arithmetic dichotomy that positive-genus maximal function fields exist only over
   finite fields of square cardinality, and unconditional maximality in genus zero (in particular
   for `RatFunc k`).
2. **$L$-polynomial characterization and class number**
   (`FunctionField.isMaximal_iff_zetaPolynomial_eq`, `FunctionField.classNumber_of_isMaximal`):
   proving via the Weil trace formula and the Riemann hypothesis for function fields that over a
   finite exact constant field of cardinality $q^2$, a function field is maximal if and only if its
   $L$-polynomial equals $(1 + q X)^{2 g(F)}$, in which case its divisor class number equals
   $(q + 1)^{2 g(F)}$.
3. **Elliptic rational-place dictionary and genus-one maximal witness**
   (`FunctionField.rationalPlaceCard_weierstrassCurve`,
   `FunctionField.isMaximal_curveX3SubX_of_natCard_eq_nine`,
   `FunctionField.isMaximal_curveX3SubX_galoisField`): identifying the rational place count of an
   elliptic Weierstrass curve over a finite field with its projective point count and verifying that
   $y^2 = x^3 - x$ over $\mathbb{F}_9$ is a genus-one maximal function field with $16$ rational
   places.

## Main declarations

- `FunctionField.IsMaximal`, `FunctionField.isMaximal_def`, `FunctionField.isMaximal_iff`,
  `FunctionField.isMaximal_iff_of_algEquiv`, `FunctionField.isMaximal_iff_of_natCard_eq_sq`,
  `FunctionField.rationalPlaceCard_le_hasseWeil`, `FunctionField.hasseWeil_le_rationalPlaceCard`,
  `FunctionField.rationalPlaceCard_le_of_natCard_eq_sq`,
  `FunctionField.genus_eq_zero_or_isSquare_natCard_of_isMaximal`.
- `FunctionField.zetaPolynomial_eq_one_of_genus_eq_zero`,
  `FunctionField.coeff_one_zetaPolynomial_eq_rationalPlaceCard_sub`,
  `FunctionField.rationalPlaceCard_eq_of_genus_eq_zero`, `FunctionField.isMaximal_of_genus_eq_zero`,
  `FunctionField.rationalPlaceCard_ratFunc`, `FunctionField.isMaximal_ratFunc`.
- `FunctionField.isMaximal_iff_zetaPolynomial_eq`, `FunctionField.classNumber_of_isMaximal`,
  `FunctionField.rationalPlaceCard_weierstrassCurve`,
  `FunctionField.isMaximal_curveX3SubX_of_natCard_eq_nine`,
  `FunctionField.isMaximal_curveX3SubX_galoisField`.

## References

* Xubin Hu, Liming Ma, *The automorphism groups of a maximal function field with the second
  largest genus and its algebraic geometry codes*, arXiv:2511.21292 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open scoped Polynomial

/-! ### 1. Maximal Function Fields, Hasse--Weil Bounds, and Genus Zero -/

namespace FunctionField

/-- An algebraic function field `F / k` over a finite field `k` is **maximal** if its number of
rational places `TauCeti.rationalPlaceCard hF` attains the Hasse--Weil upper bound
$|k| + 1 + 2 g(F) \sqrt{|k|}$. -/
def IsMaximal {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) : Prop :=
  let _ : Finite k := inferInstance
  (TauCeti.rationalPlaceCard hF : ℝ) =
    (Nat.card k : ℝ) + 1 + 2 * (TauCeti.genus k F : ℝ) * Real.sqrt (Nat.card k)

section DefsAndBounds

variable {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]

/-- Definitional unfolding of `FunctionField.IsMaximal`. -/
theorem isMaximal_def (hF : TauCeti.IsFunctionField k F) :
    IsMaximal hF =
      ((TauCeti.rationalPlaceCard hF : ℝ) =
        (Nat.card k : ℝ) + 1 + 2 * (TauCeti.genus k F : ℝ) * Real.sqrt (Nat.card k)) := by
  rfl

/-- Characterization of `FunctionField.IsMaximal`. -/
@[simp, grind =]
theorem isMaximal_iff (hF : TauCeti.IsFunctionField k F) :
    IsMaximal hF ↔
      (TauCeti.rationalPlaceCard hF : ℝ) =
        (Nat.card k : ℝ) + 1 + 2 * (TauCeti.genus k F : ℝ) * Real.sqrt (Nat.card k) := by
  rfl

/-- Maximality is invariant under `k`-algebra isomorphisms of function fields. -/
theorem isMaximal_iff_of_algEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂] [Algebra k F₁]
    [Algebra k F₂] (hF₁ : TauCeti.IsFunctionField k F₁) (hF₂ : TauCeti.IsFunctionField k F₂)
    (e : F₁ ≃ₐ[k] F₂) : IsMaximal hF₁ ↔ IsMaximal hF₂ := by
  have hcomm :
      ∀ c : k, e.toRingEquiv (algebraMap k F₁ c) = algebraMap k F₂ ((RingEquiv.refl k) c) :=
    fun c ↦ e.commutes c
  have hcard : TauCeti.rationalPlaceCard hF₁ = TauCeti.rationalPlaceCard hF₂ := by
    let φ := TauCeti.Place.equivOfRingEquiv (RingEquiv.refl k) e.toRingEquiv hcomm
    have hbij : {P : TauCeti.Place k F₁ | P.degree = 1} ≃
        {Q : TauCeti.Place k F₂ | Q.degree = 1} :=
      { toFun := fun P ↦ ⟨φ P.val, by
          change (TauCeti.Place.equivOfRingEquiv
            (RingEquiv.refl k) e.toRingEquiv hcomm P.val).degree = 1
          rw [TauCeti.Place.degree_equivOfRingEquiv, P.property]⟩
        invFun := fun Q ↦ ⟨φ.symm Q.val, by
          have hdeg := TauCeti.Place.degree_equivOfRingEquiv
            (RingEquiv.refl k) e.toRingEquiv hcomm (φ.symm Q.val)
          change (φ (φ.symm Q.val)).degree = (φ.symm Q.val).degree at hdeg
          rw [φ.apply_symm_apply] at hdeg
          exact hdeg.symm.trans Q.property⟩
        left_inv := fun P ↦ Subtype.ext (φ.symm_apply_apply P.val)
        right_inv := fun Q ↦ Subtype.ext (φ.apply_symm_apply Q.val) }
    rw [TauCeti.rationalPlaceCard_def, TauCeti.rationalPlaceCard_def,
      ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr hbij
  have hgen : TauCeti.genus k F₁ = TauCeti.genus k F₂ :=
    (TauCeti.genus_eq_of_ringEquiv (RingEquiv.refl k) e.toRingEquiv hcomm).symm
  rw [isMaximal_iff, isMaximal_iff, hcard, hgen]

/-- Over a finite field `k` of square cardinality `Nat.card k = q ^ 2`, `IsMaximal hF` holds if
and only if `TauCeti.rationalPlaceCard hF = q ^ 2 + 1 + 2 * q * TauCeti.genus k F`. -/
theorem isMaximal_iff_of_natCard_eq_sq (hF : TauCeti.IsFunctionField k F) {q : ℕ}
    (hq : Nat.card k = q ^ 2) :
    IsMaximal hF ↔ TauCeti.rationalPlaceCard hF = q ^ 2 + 1 + 2 * q * TauCeti.genus k F := by
  rw [isMaximal_iff, hq, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg q)]
  have hcast :
      ((q : ℝ) ^ 2 + 1 + 2 * (TauCeti.genus k F : ℝ) * (q : ℝ)) =
        ((q ^ 2 + 1 + 2 * q * TauCeti.genus k F : ℕ) : ℝ) := by
    push_cast; ring
  rw [hcast, Nat.cast_inj]

/-- **Hasse--Weil upper bound**: for an algebraic function field `F / k` with finite exact constant
field `k`, the number of rational places is at most $|k| + 1 + 2 g(F) \sqrt{|k|}$. -/
theorem rationalPlaceCard_le_hasseWeil (hF : TauCeti.IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) :
    (TauCeti.rationalPlaceCard hF : ℝ) ≤
      (Nat.card k : ℝ) + 1 + 2 * (TauCeti.genus k F : ℝ) * Real.sqrt (Nat.card k) := by
  linarith [(abs_le.mp (TauCeti.abs_rationalPlaceCount_sub_le_two_mul_genus_mul_sqrt hF hex)).2]

/-- **Hasse--Weil lower bound**: for an algebraic function field `F / k` with finite exact constant
field `k`, the number of rational places is at least $|k| + 1 - 2 g(F) \sqrt{|k|}$. -/
theorem hasseWeil_le_rationalPlaceCard (hF : TauCeti.IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) :
    (Nat.card k : ℝ) + 1 - 2 * (TauCeti.genus k F : ℝ) * Real.sqrt (Nat.card k) ≤
      (TauCeti.rationalPlaceCard hF : ℝ) := by
  linarith [(abs_le.mp (TauCeti.abs_rationalPlaceCount_sub_le_two_mul_genus_mul_sqrt hF hex)).1]

/-- Over a finite exact constant field of cardinality `q ^ 2`, the number of rational places
satisfies `TauCeti.rationalPlaceCard hF ≤ q ^ 2 + 1 + 2 * q * TauCeti.genus k F`. -/
theorem rationalPlaceCard_le_of_natCard_eq_sq (hF : TauCeti.IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {q : ℕ} (hq : Nat.card k = q ^ 2) :
    TauCeti.rationalPlaceCard hF ≤ q ^ 2 + 1 + 2 * q * TauCeti.genus k F := by
  have hle := rationalPlaceCard_le_hasseWeil hF hex
  rw [hq, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg q)] at hle
  have hcast :
      ((q : ℝ) ^ 2 + 1 + 2 * (TauCeti.genus k F : ℝ) * (q : ℝ)) =
        ((q ^ 2 + 1 + 2 * q * TauCeti.genus k F : ℕ) : ℝ) := by
    push_cast; ring
  exact Nat.cast_le.mp (hle.trans_eq hcast)

/-- **Square-cardinality necessity for positive-genus maximal function fields**: if `F / k` is
maximal, then either `TauCeti.genus k F = 0` or `Nat.card k` is a square in `ℕ`. -/
theorem genus_eq_zero_or_isSquare_natCard_of_isMaximal {hF : TauCeti.IsFunctionField k F}
    (hmax : IsMaximal hF) : TauCeti.genus k F = 0 ∨ IsSquare (Nat.card k) := by
  rcases eq_or_ne (TauCeti.genus k F) 0 with hg | hg
  · exact Or.inl hg
  · right
    rw [isMaximal_iff] at hmax
    set N := TauCeti.rationalPlaceCard hF
    set Q := Nat.card k
    set g := TauCeti.genus k F
    have hnonneg : (0 : ℝ) ≤ 2 * (g : ℝ) * Real.sqrt Q := by positivity
    have hleR : ((Q + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by push_cast; linarith
    have hle : Q + 1 ≤ N := Nat.cast_le.mp hleR
    set M := N - (Q + 1)
    have hM_real : (M : ℝ) = 2 * (g : ℝ) * Real.sqrt Q := by
      rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
      linarith
    have hsq_real : ((M ^ 2 : ℕ) : ℝ) = (((2 * g) ^ 2 * Q : ℕ) : ℝ) := by
      push_cast
      calc
        (M : ℝ) ^ 2 = (2 * (g : ℝ) * Real.sqrt Q) ^ 2 := by rw [hM_real]
        _ = (2 * (g : ℝ)) ^ 2 * (Real.sqrt Q) ^ 2 := by ring
        _ = (2 * (g : ℝ)) ^ 2 * (Q : ℝ) := by rw [Real.sq_sqrt (Nat.cast_nonneg Q)]
    have hsq_nat : M ^ 2 = (2 * g) ^ 2 * Q := Nat.cast_inj.mp hsq_real
    have hdvd : 2 * g ∣ M := (Nat.pow_dvd_pow_iff two_ne_zero).mp ⟨Q, hsq_nat⟩
    obtain ⟨q, hM⟩ := hdvd
    rw [hM, mul_pow] at hsq_nat
    have hpos : 0 < (2 * g) ^ 2 := by positivity
    have hQ : Q = q ^ 2 := (Nat.eq_of_mul_eq_mul_left hpos hsq_nat).symm
    exact ⟨q, by rw [hQ, sq]⟩

end DefsAndBounds

section GenusZeroAndRatFunc

/-- Any function field `F / k` of genus zero has $L$-polynomial `TauCeti.zetaPolynomial k F = 1`. -/
theorem zetaPolynomial_eq_one_of_genus_eq_zero {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) (hg : TauCeti.genus k F = 0) :
    TauCeti.zetaPolynomial k F = 1 := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)
  rcases eq_or_ne n 0 with rfl | hn
  · rw [TauCeti.coeff_zero_zetaPolynomial hF, AddMonoidAlgebra.coeff_one_zero]
  · rw [TauCeti.coeff_zetaPolynomial_of_gt k F (by omega),
      Polynomial.coeff_one, ite_eq_right_iff.mpr (by omega)]

/-- Over a finite exact constant field `k`, the linear coefficient of `TauCeti.zetaPolynomial k F`
equals `(TauCeti.rationalPlaceCard hF : ℤ) - ((Nat.card k : ℤ) + 1)`. -/
theorem coeff_one_zetaPolynomial_eq_rationalPlaceCard_sub {k F : Type*} [Field k] [Finite k]
    [Field F] [Algebra k F] (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    (TauCeti.zetaPolynomial k F).coeff 1 =
      (TauCeti.rationalPlaceCard hF : ℤ) - ((Nat.card k : ℤ) + 1) := by
  rw [TauCeti.coeff_one_zetaPolynomial hF (TauCeti.exists_divisor_degree_eq_one hF hex),
    TauCeti.effectiveDivisorCount_one_eq_rationalPlaceCount hF, TauCeti.rationalPlaceCount_def,
    TauCeti.rationalPlaceCard_def, Nat.card_coe_set_eq]

/-- Every genus-zero algebraic function field over a finite exact constant field `k` has exactly
`Nat.card k + 1` rational places. -/
theorem rationalPlaceCard_eq_of_genus_eq_zero {k F : Type*} [Field k] [Finite k] [Field F]
    [Algebra k F] (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hg : TauCeti.genus k F = 0) :
    TauCeti.rationalPlaceCard hF = Nat.card k + 1 := by
  have hcoeff := coeff_one_zetaPolynomial_eq_rationalPlaceCard_sub hF hex
  have hone : (1 : ℤ[X]).coeff 1 = 0 := by
    rw [Polynomial.coeff_one, ite_eq_right_iff.mpr (by omega)]
  rw [zetaPolynomial_eq_one_of_genus_eq_zero hF hg, hone] at hcoeff
  omega

/-- Every genus-zero algebraic function field over a finite exact constant field `k` is maximal. -/
theorem isMaximal_of_genus_eq_zero {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hg : TauCeti.genus k F = 0) : IsMaximal hF := by
  rw [isMaximal_iff, rationalPlaceCard_eq_of_genus_eq_zero hF hex hg, hg]
  push_cast
  ring

/-- Over any finite field `k`, the rational function field `RatFunc k` has `Nat.card k + 1`
rational places. -/
@[simp]
theorem rationalPlaceCard_ratFunc (k : Type*) [Field k] [Finite k] :
    TauCeti.rationalPlaceCard (TauCeti.IsFunctionField.ratFunc k) = Nat.card k + 1 :=
  rationalPlaceCard_eq_of_genus_eq_zero (TauCeti.IsFunctionField.ratFunc k)
    TauCeti.isIntegrallyClosedIn_ratFunc (TauCeti.genus_ratFunc k)

/-- Over any finite field `k`, the rational function field `RatFunc k` is maximal. -/
theorem isMaximal_ratFunc (k : Type*) [Field k] [Finite k] :
    IsMaximal (TauCeti.IsFunctionField.ratFunc k) :=
  isMaximal_of_genus_eq_zero (TauCeti.IsFunctionField.ratFunc k)
    TauCeti.isIntegrallyClosedIn_ratFunc (TauCeti.genus_ratFunc k)

end GenusZeroAndRatFunc

/-! ### 3. $L$-Polynomial Characterization and Class Number of Maximal Function Fields -/

section ZetaCharacterization

private lemma coeff_zero_one_add_C_mul_X_pow {R : Type*} [CommSemiring R] (c : R) (m : ℕ) :
    ((1 + Polynomial.C c * Polynomial.X) ^ m).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_X, mul_zero, add_zero, one_pow]

private lemma coeff_one_one_add_C_mul_X_pow {R : Type*} [CommSemiring R] (c : R) (m : ℕ) :
    ((1 + Polynomial.C c * Polynomial.X) ^ m).coeff 1 = m * c := by
  have hone : (1 : R[X]).coeff 1 = 0 := by
    rw [Polynomial.coeff_one, ite_eq_right_iff.mpr (by omega)]
  induction m with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, hone]
  | succ m ih =>
    rw [pow_succ, Polynomial.mul_coeff_one, ih, coeff_zero_one_add_C_mul_X_pow]
    have hc0 : (1 + Polynomial.C c * Polynomial.X).coeff 0 = 1 := by simp
    have hc1 : (1 + Polynomial.C c * Polynomial.X).coeff 1 = c := by simp [hone]
    rw [hc0, hc1, Nat.cast_succ]
    ring

private lemma coeff_zero_multiset_prod_one_sub {R : Multiset ℂ} :
    ((R.map fun α ↦ 1 - Polynomial.C α * Polynomial.X).prod).coeff 0 = 1 := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons α s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.eval_mul, ← Polynomial.coeff_zero_eq_eval_zero (p := (Multiset.map _ s).prod), ih]
    simp

private lemma coeff_one_multiset_prod_one_sub (R : Multiset ℂ) :
    ((R.map fun α ↦ 1 - Polynomial.C α * Polynomial.X).prod).coeff 1 = -R.sum := by
  have hone : (1 : ℂ[X]).coeff 1 = 0 := by
    rw [Polynomial.coeff_one, ite_eq_right_iff.mpr (by omega)]
  induction R using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, Multiset.sum_zero, neg_zero, hone]
  | cons α s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, Polynomial.mul_coeff_one,
      coeff_zero_multiset_prod_one_sub, ih]
    have hc0 : (1 - Polynomial.C α * Polynomial.X).coeff 0 = 1 := by simp
    have hc1 : (1 - Polynomial.C α * Polynomial.X).coeff 1 = -α := by simp [hone]
    rw [hc0, hc1]
    ring

private lemma multiset_all_zero_of_nonneg_of_sum_eq_zero {s : Multiset ℝ}
    (hnn : ∀ x ∈ s, 0 ≤ x) (hsum : s.sum = 0) : ∀ x ∈ s, x = 0 := by
  induction s using Multiset.induction_on with
  | empty => intro _ h; exact False.elim (Multiset.notMem_zero _ h)
  | cons a t ih =>
    rw [Multiset.sum_cons] at hsum
    have ha_nn : 0 ≤ a := hnn a (Multiset.mem_cons_self a t)
    have ht_nn : ∀ y ∈ t, 0 ≤ y := fun y hy ↦ hnn y (Multiset.mem_cons_of_mem hy)
    have htsum_nn : 0 ≤ t.sum := Multiset.sum_nonneg ht_nn
    have ha0 : a = 0 := by linarith
    have ht0 : t.sum = 0 := by linarith
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hxt
    · exact ha0
    · exact ih ht_nn ht0 x hxt

private lemma eq_neg_of_norm_eq_of_re_eq_neg {α : ℂ} {r : ℝ}
    (hnorm : ‖α‖ = r) (hre : α.re = -r) : α = -(r : ℂ) := by
  have hsq : α.re ^ 2 + α.im ^ 2 = r ^ 2 := by
    have h1 : Complex.normSq α = r ^ 2 := by rw [Complex.normSq_eq_norm_sq, hnorm]
    rw [Complex.normSq_apply] at h1
    nlinarith
  have him0 : α.im = 0 := sq_eq_zero_iff.mp (by rw [hre] at hsq; linarith)
  apply Complex.ext
  · simpa using hre
  · simpa using him0

/-- **$L$-polynomial characterization of maximal function fields**: over a finite exact constant
field `k` of square cardinality `Nat.card k = q ^ 2`, an algebraic function field `F / k` is
maximal if and only if
`TauCeti.zetaPolynomial k F = (1 + Polynomial.C (q : ℤ) * Polynomial.X) ^ (2 * TauCeti.genus k F)`.
-/
theorem isMaximal_iff_zetaPolynomial_eq {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {q : ℕ}
    (hq : Nat.card k = q ^ 2) :
    IsMaximal hF ↔
      TauCeti.zetaPolynomial k F =
        (1 + Polynomial.C (q : ℤ) * Polynomial.X) ^ (2 * TauCeti.genus k F) := by
  constructor
  · intro hmax
    have hN : TauCeti.rationalPlaceCard hF = q ^ 2 + 1 + 2 * q * TauCeti.genus k F :=
      (isMaximal_iff_of_natCard_eq_sq hF hq).mp hmax
    obtain ⟨R, hRcard, hRne, hRprod, -⟩ :=
      TauCeti.exists_reciprocalRoots_and_trace_formula hF hex
    have hnorm : ∀ α ∈ R, ‖α‖ = (q : ℝ) := fun α hα ↦ by
      rw [TauCeti.norm_eq_sqrt_of_mem_reciprocalRoots hF hex hRprod hα (hRne α hα), hq,
        Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg q)]
    have hcoeffC :
        (((TauCeti.zetaPolynomial k F).map (Int.castRingHom ℂ)).coeff 1) =
          (2 * (q : ℂ) * (TauCeti.genus k F : ℂ)) := by
      rw [Polynomial.coeff_map, coeff_one_zetaPolynomial_eq_rationalPlaceCard_sub hF hex, hN, hq]
      simp only [eq_intCast]
      push_cast
      ring
    have hsum_eq : R.sum = -(2 * (q : ℂ) * (TauCeti.genus k F : ℂ)) := by
      have h1 := congrArg (fun P : ℂ[X] ↦ P.coeff 1) hRprod
      rw [hcoeffC, coeff_one_multiset_prod_one_sub] at h1
      rw [← neg_eq_iff_eq_neg]
      exact h1.symm
    have hsum_re : (R.map fun α : ℂ ↦ (q : ℝ) + α.re).sum = 0 := by
      have hre : (R.map Complex.re).sum = R.sum.re :=
        (map_multiset_sum Complex.reAddGroupHom R).symm
      rw [Multiset.sum_map_add, Multiset.map_const', Multiset.sum_replicate,
        nsmul_eq_mul, hRcard, hre, hsum_eq]
      simp [mul_assoc, mul_comm]
    have hnonneg : ∀ x ∈ R.map (fun α : ℂ ↦ (q : ℝ) + α.re), 0 ≤ x := by
      intro x hx
      obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hx
      have habs : -α.re ≤ ‖α‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm α)
      linarith [hnorm α hα]
    have hall_zero := multiset_all_zero_of_nonneg_of_sum_eq_zero hnonneg hsum_re
    have hall_eq : ∀ α ∈ R, α = -(q : ℂ) := fun α hα ↦ by
      have h0 : (q : ℝ) + α.re = 0 := hall_zero _ (Multiset.mem_map_of_mem _ hα)
      exact eq_neg_of_norm_eq_of_re_eq_neg (hnorm α hα) (by linarith)
    have hRrep : R = Multiset.replicate (2 * TauCeti.genus k F) (-(q : ℂ)) :=
      Multiset.eq_replicate.mpr ⟨hRcard, hall_eq⟩
    apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
    rw [hRprod, hRrep, Multiset.map_replicate, Multiset.prod_replicate]
    simp [sub_neg_eq_add]
  · intro hzeta
    rw [isMaximal_iff_of_natCard_eq_sq hF hq]
    have h1 := coeff_one_zetaPolynomial_eq_rationalPlaceCard_sub hF hex
    rw [hzeta, coeff_one_one_add_C_mul_X_pow, hq] at h1
    have h1' : (TauCeti.rationalPlaceCard hF : ℤ) =
        ((q ^ 2 + 1 + 2 * q * TauCeti.genus k F : ℕ) : ℤ) := by
      push_cast at h1 ⊢
      linarith
    exact Int.ofNat.inj h1'

/-- **Class number of a maximal function field**: if `F / k` is maximal over a finite exact
constant field `k` of cardinality `q ^ 2`, then `TauCeti.Divisor.classNumber hF` equals
`(q + 1) ^ (2 * TauCeti.genus k F)`. -/
theorem classNumber_of_isMaximal {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {q : ℕ}
    (hq : Nat.card k = q ^ 2) (hmax : IsMaximal hF) :
    TauCeti.Divisor.classNumber hF = (q + 1) ^ (2 * TauCeti.genus k F) := by
  have hzeta := (isMaximal_iff_zetaPolynomial_eq hF hex hq).mp hmax
  have heval := TauCeti.eval_one_zetaPolynomial hF (TauCeti.exists_divisor_degree_eq_one hF hex)
  rw [hzeta, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, mul_one, add_comm] at heval
  exact_mod_cast heval.symm

end ZetaCharacterization

/-! ### 4. Elliptic Rational-Place Dictionary and Genus-One Maximal Witness -/

section EllipticWitness

/-- For an elliptic Weierstrass curve `W` over a finite field `k`, the rational place count of its
function field coincides with `W.pointCount`. -/
theorem rationalPlaceCard_weierstrassCurve {k : Type*} [Field k] [Finite k]
    (W : WeierstrassCurve k) [W.IsElliptic] :
    TauCeti.rationalPlaceCard W.toAffine.isFunctionField = W.pointCount := by
  have hEll : W.toAffine.IsElliptic := inferInstanceAs W.IsElliptic
  rw [TauCeti.rationalPlaceCard_def, ← Nat.card_coe_set_eq, W.pointCount_eq_card_point]
  exact Nat.card_congr W.toAffine.pointEquivDegreeOnePlace.symm

/-- Over any field `K` of cardinality `9` over `ZMod 3`, the supersingular elliptic curve
`y ^ 2 = x ^ 3 - x` (`TauCeti.CurveX3SubX.curve K`) has genus `1`, `16` rational places, and is
maximal. -/
theorem isMaximal_curveX3SubX_of_natCard_eq_nine (K : Type*) [Field K] [Finite K]
    [Algebra (ZMod 3) K] (hK : Nat.card K = 9) :
    TauCeti.genus K (TauCeti.CurveX3SubX.curve K).toAffine.FunctionField = 1 ∧
      TauCeti.rationalPlaceCard (TauCeti.CurveX3SubX.curve K).toAffine.isFunctionField = 16 ∧
      IsMaximal (TauCeti.CurveX3SubX.curve K).toAffine.isFunctionField := by
  have hchar : CharP K 3 := charP_of_injective_algebraMap (algebraMap (ZMod 3) K).injective 3
  have : NeZero (2 : K) := ⟨fun h2 ↦ by
    have hdiv : 3 ∣ 2 := (CharP.cast_eq_zero_iff K 3 2).mp (by exact_mod_cast h2)
    omega⟩
  have hEll : (TauCeti.CurveX3SubX.curve K).toAffine.IsElliptic :=
    inferInstanceAs (TauCeti.CurveX3SubX.curve K).IsElliptic
  have hbc : (TauCeti.CurveX3SubX.curve (ZMod 3)).baseChange K = TauCeti.CurveX3SubX.curve K :=
    TauCeti.CurveX3SubX.map_curve (algebraMap (ZMod 3) K)
  have htr := TauCeti.WorkedExamples.frobeniusTrace_baseChange_curveX3SubX K hK
  rw [hbc, WeierstrassCurve.frobeniusTrace_def, hK] at htr
  have hpts : (TauCeti.CurveX3SubX.curve K).pointCount = 16 := by omega
  have hrat :
      TauCeti.rationalPlaceCard (TauCeti.CurveX3SubX.curve K).toAffine.isFunctionField = 16 :=
    (rationalPlaceCard_weierstrassCurve (TauCeti.CurveX3SubX.curve K)).trans hpts
  have hgen : TauCeti.genus K (TauCeti.CurveX3SubX.curve K).toAffine.FunctionField = 1 :=
    (TauCeti.CurveX3SubX.curve K).toAffine.genus_functionField
  refine ⟨hgen, hrat, ?_⟩
  rw [isMaximal_iff_of_natCard_eq_sq _ (hK.trans (by norm_num : 9 = 3 ^ 2)), hrat, hgen]
  norm_num

/-- Concrete genus-one maximal function field witness over `GaloisField 3 2`. -/
theorem isMaximal_curveX3SubX_galoisField :
    ∃ hF : TauCeti.IsFunctionField (GaloisField 3 2)
        (TauCeti.CurveX3SubX.curve (GaloisField 3 2)).toAffine.FunctionField,
      TauCeti.genus (GaloisField 3 2)
          (TauCeti.CurveX3SubX.curve (GaloisField 3 2)).toAffine.FunctionField = 1 ∧
        TauCeti.rationalPlaceCard hF = 16 ∧ IsMaximal hF := by
  obtain ⟨hg, hrat, hmax⟩ := isMaximal_curveX3SubX_of_natCard_eq_nine (GaloisField 3 2)
    (GaloisField.card 3 2 two_ne_zero)
  exact ⟨_, hg, hrat, hmax⟩

end EllipticWitness

end FunctionField
