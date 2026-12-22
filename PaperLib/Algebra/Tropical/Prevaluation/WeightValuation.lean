module

public import PaperLib.Algebra.Tropical.Prevaluation.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Valuation.Basic

/-!
# Tropical Quasivaluations, Tropical Valuations, Initial Forms, and Weight Valuations

This module extends module prevaluations to `k`-algebra quasivaluations and tropical valuations,
establishes the canonical equivalence with additive ring valuations over `MinTropical (WithTop Γ)`,
and proves multiplicativity of finite-weight polynomial valuations via tropical initial forms:

1. **Algebra Quasivaluations and Tropical Valuations**:
   `TropicalQuasivaluation k A O` and `TropicalValuation k A O` extend `TropicalPrevaluation` to
   `k`-algebras with supermultiplicativity and exact multiplicativity, respectively, and
   `TropicalValuation.equivAddValuation` identifies `MinTropical (WithTop Γ)`-valued tropical
   valuations with `AddValuation A (WithTop Γ)` vanishing on `k \ {0}`.
2. **Polynomial Weight Prevaluations and Tropical Initial Forms**:
   `MvPolynomial.tropMonomialEval`, `MvPolynomial.weightPrevaluation`,
   `MvPolynomial.weightQuasivaluation`, and `MvPolynomial.tropInitialForm` define monomial
   evaluation, weight prevaluations/quasivaluations, and initial forms on `MvPolynomial σ k`.
3. **Multiplicativity of Finite-Weight Polynomial Valuations**:
   Over `MinTropical (WithTop Γ)`, `MvPolynomial.tropInitialForm_ne_zero_of_ne_zero`,
   `MvPolynomial.coeff_mul_eq_coeff_tropInitialForm_mul`, `MvPolynomial.weightPrevaluation_mul`,
   and `MvPolynomial.weightValuation` establish multiplicativity of finite-weight polynomial
   valuations.

## Main declarations

* `TropicalQuasivaluation`, `TropicalQuasivaluation.tpow_le_map_pow`
* `TropicalValuation`, `TropicalValuation.map_prod`, `TropicalValuation.equivAddValuation`
* `MvPolynomial.tropMonomialEval`, `MvPolynomial.tropMonomialEval_trop_coe`
* `MvPolynomial.weightPrevaluation`, `MvPolynomial.weightQuasivaluation`,
  `MvPolynomial.tropInitialForm`, `MvPolynomial.mem_support_tropInitialForm_iff`
* `MvPolynomial.tropInitialForm_ne_zero_of_ne_zero`,
  `MvPolynomial.coeff_mul_eq_coeff_tropInitialForm_mul`,
  `MvPolynomial.weightPrevaluation_mul`, `MvPolynomial.weightValuation`
-/

@[expose] public section

/-! ### Algebra Quasivaluations and Tropical Valuations -/

/-- A *tropical quasivaluation* on a `k`-algebra `A` into an `IdempotentSemiring O` is a module
prevaluation satisfying `v 1 = 1` and `v f * v g ≤ v (f * g)`. -/
structure TropicalQuasivaluation (k A O : Type*) [Field k] [Ring A] [Algebra k A]
    [IdempotentSemiring O] extends TropicalPrevaluation k A O where
  /-- Normalization at the multiplicative identity: `v 1 = 1`. -/
  map_one' : toFun 1 = 1
  /-- Supermultiplicativity: `v f * v g ≤ v (f * g)`. -/
  mul_le_map_mul' : ∀ f g : A, toFun f * toFun g ≤ toFun (f * g)

/-- A *tropical valuation* on a `k`-algebra `A` into an `IdempotentSemiring O` is a tropical
quasivaluation satisfying exact multiplicativity `v (f * g) = v f * v g`. -/
structure TropicalValuation (k A O : Type*) [Field k] [Ring A] [Algebra k A]
    [IdempotentSemiring O] extends TropicalQuasivaluation k A O where
  /-- Exact multiplicativity: `v (f * g) = v f * v g`. -/
  map_mul' : ∀ f g : A, toFun (f * g) = toFun f * toFun g
  mul_le_map_mul' := fun f g ↦ (map_mul' f g).symm.le

namespace TropicalQuasivaluation

variable {k A O : Type*} [Field k] [Ring A] [Algebra k A] [IdempotentSemiring O]

/-- `FunLike` instance coercing a `TropicalQuasivaluation k A O` to `A → O`. -/
instance instFunLike : FunLike (TropicalQuasivaluation k A O) A O where
  coe v := v.toFun
  coe_injective v₁ v₂ h := by
    cases v₁; cases v₂; congr; exact TropicalPrevaluation.ext (congrFun h)

/-- Coercing a `TropicalQuasivaluation` to a `TropicalPrevaluation` preserves evaluation. -/
@[simp] theorem toTropicalPrevaluation_apply (v : TropicalQuasivaluation k A O) (f : A) :
    v.toTropicalPrevaluation f = v f := rfl

/-- Two tropical quasivaluations are equal if they agree pointwise. -/
@[ext]
theorem ext {v₁ v₂ : TropicalQuasivaluation k A O} (h : ∀ f : A, v₁ f = v₂ f) : v₁ = v₂ :=
  DFunLike.ext v₁ v₂ h

/-- A tropical quasivaluation maps `0` to `0` (`∞` in the `min`-convention). -/
@[simp, grind =] theorem map_zero (v : TropicalQuasivaluation k A O) : v 0 = 0 := v.map_zero'

/-- A tropical quasivaluation maps `1` to `1`. -/
@[simp, grind =] theorem map_one (v : TropicalQuasivaluation k A O) : v 1 = 1 := v.map_one'

/-- Supermultiplicativity `v f * v g ≤ v (f * g)`. -/
theorem mul_le_map_mul (v : TropicalQuasivaluation k A O) (f g : A) : v f * v g ≤ v (f * g) :=
  v.mul_le_map_mul' f g

/-- Nonzero scalar invariance `c ≠ 0 → v (c • f) = v f`. -/
@[simp, grind =]
theorem map_smul_of_ne_zero (v : TropicalQuasivaluation k A O) {c : k} (hc : c ≠ 0) (f : A) :
    v (c • f) = v f := v.map_smul_ne_zero' hc f

/-- Negation invariance `v (-f) = v f`. -/
@[simp, grind =]
theorem map_neg (v : TropicalQuasivaluation k A O) (f : A) : v (-f) = v f :=
  v.toTropicalPrevaluation.map_neg f

/-- Nonzero base-field scalars map to `1` in `O`. -/
@[simp]
theorem map_algebraMap_of_ne_zero (v : TropicalQuasivaluation k A O) {c : k} (hc : c ≠ 0) :
    v (algebraMap k A c) = 1 := by
  rw [Algebra.algebraMap_eq_smul_one, v.map_smul_of_ne_zero hc, v.map_one]

/-- Power supermultiplicativity `tpow (v f) n ≤ v (f ^ n)`. -/
theorem tpow_le_map_pow (v : TropicalQuasivaluation k A O) (f : A) (n : ℕ) :
    IdempotentSemiring.tpow (v f) n ≤ v (f ^ n) := by
  induction n with
  | zero => rw [IdempotentSemiring.tpow_zero, pow_zero, v.map_one]
  | succ n ih =>
    rw [IdempotentSemiring.tpow_succ, pow_succ]
    exact (IdempotentSemiring.mul_mono_left ih (v f)).trans (v.mul_le_map_mul (f ^ n) f)

end TropicalQuasivaluation

namespace TropicalValuation

section Algebra

variable {k A O : Type*} [Field k] [Ring A] [Algebra k A] [IdempotentSemiring O]

/-- `FunLike` instance coercing a `TropicalValuation k A O` to `A → O`. -/
instance instFunLike : FunLike (TropicalValuation k A O) A O where
  coe v := v.toFun
  coe_injective v₁ v₂ h := by
    cases v₁; cases v₂; congr; exact TropicalQuasivaluation.ext (congrFun h)

/-- Coercing a `TropicalValuation` to a `TropicalQuasivaluation` preserves evaluation. -/
@[simp] theorem toTropicalQuasivaluation_apply (v : TropicalValuation k A O) (f : A) :
    v.toTropicalQuasivaluation f = v f := rfl

/-- Coercing a `TropicalValuation` to a `TropicalPrevaluation` preserves evaluation. -/
@[simp] theorem toTropicalPrevaluation_apply (v : TropicalValuation k A O) (f : A) :
    v.toTropicalPrevaluation f = v f := rfl

/-- Two tropical valuations are equal if they agree pointwise. -/
@[ext]
theorem ext {v₁ v₂ : TropicalValuation k A O} (h : ∀ f : A, v₁ f = v₂ f) : v₁ = v₂ :=
  DFunLike.ext v₁ v₂ h

/-- A tropical valuation maps `0` to `0` (`∞` in the `min`-convention). -/
@[simp, grind =] theorem map_zero (v : TropicalValuation k A O) : v 0 = 0 := v.map_zero'

/-- A tropical valuation maps `1` to `1`. -/
@[simp, grind =] theorem map_one (v : TropicalValuation k A O) : v 1 = 1 := v.map_one'

/-- Exact multiplicativity `v (f * g) = v f * v g`. -/
@[simp, grind =] theorem map_mul (v : TropicalValuation k A O) (f g : A) :
    v (f * g) = v f * v g := v.map_mul' f g

/-- Tropical subadditivity `v f + v g ≤ v (f + g)`. -/
theorem add_le_map_add (v : TropicalValuation k A O) (f g : A) : v f + v g ≤ v (f + g) :=
  v.add_le_map_add' f g

/-- Nonzero scalar invariance `c ≠ 0 → v (c • f) = v f`. -/
@[simp, grind =]
theorem map_smul_of_ne_zero (v : TropicalValuation k A O) {c : k} (hc : c ≠ 0) (f : A) :
    v (c • f) = v f := v.map_smul_ne_zero' hc f

/-- Negation invariance `v (-f) = v f`. -/
@[simp, grind =]
theorem map_neg (v : TropicalValuation k A O) (f : A) : v (-f) = v f :=
  v.toTropicalPrevaluation.map_neg f

/-- Nonzero base-field scalars map to `1` in `O`. -/
@[simp]
theorem map_algebraMap_of_ne_zero (v : TropicalValuation k A O) {c : k} (hc : c ≠ 0) :
    v (algebraMap k A c) = 1 := v.toTropicalQuasivaluation.map_algebraMap_of_ne_zero hc

/-- Multiplicativity of `v` on natural powers `v (f ^ n) = v f ^ n`. -/
@[simp, grind =]
theorem map_pow (v : TropicalValuation k A O) (f : A) (n : ℕ) : v (f ^ n) = v f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, v.map_one]
  | succ n ih => rw [pow_succ, pow_succ, v.map_mul, ih]

/-- Multiplicativity of `v` over finite products in a commutative `k`-algebra. -/
@[simp]
theorem map_prod {B : Type*} [CommRing B] [Algebra k B] (v : TropicalValuation k B O)
    {ι : Type*} (s : Finset ι) (f : ι → B) : v (∏ i ∈ s, f i) = ∏ i ∈ s, v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, v.map_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, v.map_mul, ih]

end Algebra

section AddValuationEquiv

variable {k A Γ : Type*} [Field k] [Ring A] [Algebra k A]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- **Canonical equivalence between `MinTropical (WithTop Γ)`-valued `k`-algebra tropical
valuations and additive ring valuations vanishing on `k \ {0}`**. -/
def equivAddValuation :
    TropicalValuation k A (MinTropical (WithTop Γ)) ≃
      {μ : AddValuation A (WithTop Γ) // ∀ c : k, c ≠ 0 → μ (algebraMap k A c) = 0} where
  toFun v :=
    ⟨AddValuation.of (fun a ↦ MinTropical.untrop (v a))
        (by rw [v.map_zero]; rfl)
        (by rw [v.map_one]; rfl)
        (fun x y ↦ by
          rw [← MinTropical.untrop_add]
          exact MinTropical.untrop_le_iff.mpr (v.add_le_map_add x y))
        (fun x y ↦ by rw [v.map_mul, MinTropical.untrop_mul]),
      fun c hc ↦ by
        rw [AddValuation.of_apply, v.map_algebraMap_of_ne_zero hc]
        rfl⟩
  invFun μ :=
    { toFun := fun a ↦ MinTropical.trop (μ.val a)
      map_zero' := by rw [μ.val.map_zero]; rfl
      add_le_map_add' := fun x y ↦ by
        rw [← MinTropical.untrop_le_iff, MinTropical.untrop_add, MinTropical.untrop_trop,
          MinTropical.untrop_trop, MinTropical.untrop_trop]
        exact μ.val.map_add x y
      map_smul_ne_zero' := fun {c} hc f ↦ by
        apply MinTropical.untrop_injective
        rw [MinTropical.untrop_trop, MinTropical.untrop_trop, Algebra.smul_def, μ.val.map_mul,
          μ.property c hc, zero_add]
      map_one' := by rw [μ.val.map_one]; rfl
      map_mul' := fun x y ↦ by
        apply MinTropical.untrop_injective
        rw [MinTropical.untrop_trop, MinTropical.untrop_mul, MinTropical.untrop_trop,
          MinTropical.untrop_trop, μ.val.map_mul] }
  left_inv v := by
    ext a
    exact MinTropical.trop_untrop (v a)
  right_inv μ := by
    ext a
    exact AddValuation.of_apply _

/-- Forward evaluation formula for `TropicalValuation.equivAddValuation`. -/
@[simp, grind =]
theorem equivAddValuation_apply_coe (v : TropicalValuation k A (MinTropical (WithTop Γ)))
    (a : A) : (equivAddValuation v).val a = MinTropical.untrop (v a) :=
  AddValuation.of_apply _

/-- Inverse evaluation formula for `TropicalValuation.equivAddValuation`. -/
@[simp, grind =]
theorem equivAddValuation_symm_apply
    (μ : {μ : AddValuation A (WithTop Γ) // ∀ c : k, c ≠ 0 → μ (algebraMap k A c) = 0})
    (a : A) : equivAddValuation.symm μ a = MinTropical.trop (μ.val a) := by
  rfl

end AddValuationEquiv

end TropicalValuation

/-! ### Polynomial Weight Prevaluations, Initial Forms, and Weight Valuations -/

namespace MvPolynomial

section MonomialEval

/-- *Tropical monomial evaluation* `∏_{s ∈ supp(m)} w(s)^{m(s)}` of `w : σ → O` at `m : σ →₀ ℕ`. -/
def tropMonomialEval {σ O : Type*} [CommSemiring O] (w : σ → O) (m : σ →₀ ℕ) : O :=
  m.prod (fun s e ↦ w s ^ e)

/-- Explicit defining formula for `MvPolynomial.tropMonomialEval`. -/
theorem tropMonomialEval_def {σ O : Type*} [CommSemiring O] (w : σ → O) (m : σ →₀ ℕ) :
    tropMonomialEval w m = m.prod (fun s e ↦ w s ^ e) := rfl

/-- Tropical monomial evaluation at the zero exponent equals `1`. -/
@[simp, grind =] theorem tropMonomialEval_zero {σ O : Type*} [CommSemiring O] (w : σ → O) :
    tropMonomialEval w 0 = 1 := Finsupp.prod_zero_index

/-- Tropical monomial evaluation converts exponent addition into multiplication in `O`. -/
@[simp, grind =]
theorem tropMonomialEval_add {σ O : Type*} [CommSemiring O] (w : σ → O) (m₁ m₂ : σ →₀ ℕ) :
    tropMonomialEval w (m₁ + m₂) = tropMonomialEval w m₁ * tropMonomialEval w m₂ :=
  Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)

/-- Tropical monomial evaluation at a single-variable exponent `Finsupp.single s e` equals
`w s ^ e`. -/
@[simp, grind =]
theorem tropMonomialEval_single {σ O : Type*} [CommSemiring O] (w : σ → O) (s : σ) (e : ℕ) :
    tropMonomialEval w (Finsupp.single s e) = w s ^ e :=
  Finsupp.prod_single_index (pow_zero _)

/-- Pointwise evaluation of `MvPolynomial.tropMonomialEval` into a function semiring `α → O`. -/
@[simp]
theorem tropMonomialEval_pi_apply {σ α O : Type*} [CommSemiring O] (w : σ → α → O)
    (m : σ →₀ ℕ) (a : α) :
    tropMonomialEval w m a = tropMonomialEval (fun s ↦ w s a) m := by
  simp only [tropMonomialEval, Finsupp.prod, Finset.prod_apply, Pi.pow_apply]

/-- For finite weights `γ : σ → Γ`, `tropMonomialEval` computes `trop (⟨γ, m⟩ : WithTop Γ)`. -/
theorem tropMonomialEval_trop_coe {σ Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] (γ : σ → Γ) (m : σ →₀ ℕ) :
    tropMonomialEval (fun s ↦ MinTropical.trop (γ s : WithTop Γ)) m =
      MinTropical.trop ((m.sum (fun s e ↦ e • γ s) : Γ) : WithTop Γ) := by
  induction m using Finsupp.induction_linear with
  | zero => rw [tropMonomialEval_zero, Finsupp.sum_zero_index, WithTop.coe_zero]; rfl
  | add m₁ m₂ ih₁ ih₂ =>
    rw [tropMonomialEval_add, ih₁, ih₂,
      Finsupp.sum_add_index' (h := fun s e ↦ e • γ s) (fun s ↦ zero_smul ℕ (γ s))
        (fun s b₁ b₂ ↦ add_smul b₁ b₂ (γ s)),
      WithTop.coe_add, MinTropical.trop_add]
  | single s e =>
    rw [tropMonomialEval_single, Finsupp.sum_single_index (zero_smul ℕ (γ s))]
    apply MinTropical.untrop_injective
    rw [MinTropical.untrop_pow, MinTropical.untrop_trop, MinTropical.untrop_trop,
      WithTop.coe_nsmul]

end MonomialEval

section WeightPrevaluation

variable {σ O : Type*} [IdempotentSemiring O]

/-- The *polynomial weight prevaluation* on `MvPolynomial σ k` induced by `w : σ → O`, mapping `p`
to `IdempotentSemiring.tsum p.support (tropMonomialEval w)`. -/
def weightPrevaluation (k : Type*) [Field k] (w : σ → O) :
    TropicalPrevaluation k (MvPolynomial σ k) O where
  toFun p := IdempotentSemiring.tsum p.support (tropMonomialEval w)
  map_zero' := by rw [support_zero, IdempotentSemiring.tsum_empty]
  add_le_map_add' p q := by
    classical
    exact (IdempotentSemiring.tsum_union p.support q.support (tropMonomialEval w)).symm.trans_le
      (IdempotentSemiring.tsum_anti_subset support_add (tropMonomialEval w))
  map_smul_ne_zero' {c} hc p := by
    have hsupp : (c • p).support = p.support := by
      ext m; simp [hc]
    rw [hsupp]

/-- Evaluation formula for `weightPrevaluation k w p`. -/
@[grind =]
theorem weightPrevaluation_apply (k : Type*) [Field k] (w : σ → O) (p : MvPolynomial σ k) :
    weightPrevaluation k w p = IdempotentSemiring.tsum p.support (tropMonomialEval w) := rfl

/-- On a nonzero monomial `monomial m c`, `weightPrevaluation k w` evaluates to
`tropMonomialEval w m`. -/
@[simp]
theorem weightPrevaluation_monomial_of_ne_zero (k : Type*) [Field k] (w : σ → O)
    (m : σ →₀ ℕ) {c : k} (hc : c ≠ 0) :
    weightPrevaluation k w (monomial m c) = tropMonomialEval w m := by
  classical
  rw [weightPrevaluation_apply, support_monomial, ite_eq_right hc,
    IdempotentSemiring.tsum_singleton]

/-- On an indeterminate `X s`, `weightPrevaluation k w` evaluates to `w s`. -/
@[simp]
theorem weightPrevaluation_X (k : Type*) [Field k] (w : σ → O) (s : σ) :
    weightPrevaluation k w (X s) = w s := by
  rw [X, weightPrevaluation_monomial_of_ne_zero k w _ one_ne_zero, tropMonomialEval_single,
    pow_one]

/-- Bundled *polynomial weight quasivaluation* extending `weightPrevaluation k w`. -/
def weightQuasivaluation (k : Type*) [Field k] (w : σ → O) :
    TropicalQuasivaluation k (MvPolynomial σ k) O where
  toTropicalPrevaluation := weightPrevaluation k w
  map_one' := by
    change weightPrevaluation k w (monomial 0 (1 : k)) = 1
    rw [weightPrevaluation_monomial_of_ne_zero k w 0 one_ne_zero, tropMonomialEval_zero]
  mul_le_map_mul' p q := by
    classical
    rw [TropicalPrevaluation.toFun_eq_coe, weightPrevaluation_apply, weightPrevaluation_apply,
      weightPrevaluation_apply, IdempotentSemiring.le_tsum_iff]
    intro m hm
    have hcoeff : (p * q).coeff m ≠ 0 := mem_support_iff.mp hm
    rw [coeff_mul] at hcoeff
    obtain ⟨⟨a, b⟩, hab_mem, hab_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
    rw [← Finset.mem_antidiagonal.mp hab_mem, tropMonomialEval_add]
    exact IdempotentSemiring.mul_le_mul_of_le
      (IdempotentSemiring.tsum_le_of_mem (mem_support_iff.mpr (left_ne_zero_of_mul hab_ne)))
      (IdempotentSemiring.tsum_le_of_mem (mem_support_iff.mpr (right_ne_zero_of_mul hab_ne)))

/-- Evaluation of `MvPolynomial.weightQuasivaluation` agrees with
`MvPolynomial.weightPrevaluation`. -/
@[simp]
theorem weightQuasivaluation_apply (k : Type*) [Field k] (w : σ → O) (p : MvPolynomial σ k) :
    weightQuasivaluation k w p = weightPrevaluation k w p := rfl

/-- The *tropical initial form* `in_w(p)` retaining those monomials `m ∈ p.support` satisfying
`tropMonomialEval w m = weightPrevaluation k w p`. -/
noncomputable def tropInitialForm {k : Type*} [Field k] (w : σ → O)
    (p : MvPolynomial σ k) : MvPolynomial σ k :=
  ∑ m ∈ p.support,
    @ite _ (tropMonomialEval w m = weightPrevaluation k w p) (Classical.propDecidable _)
      (monomial m (p.coeff m)) 0

/-- Explicit finite-sum formula for `MvPolynomial.tropInitialForm`. -/
theorem tropInitialForm_def {k : Type*} [Field k] (w : σ → O) (p : MvPolynomial σ k) :
    tropInitialForm w p =
      ∑ m ∈ p.support,
        @ite _ (tropMonomialEval w m = weightPrevaluation k w p) (Classical.propDecidable _)
          (monomial m (p.coeff m)) 0 := rfl

/-- At any `m` achieving `weightPrevaluation k w p`, `(tropInitialForm w p).coeff m = p.coeff m`. -/
theorem coeff_tropInitialForm_of_eq {k : Type*} [Field k] (w : σ → O)
    (p : MvPolynomial σ k) {m : σ →₀ ℕ} (hm : tropMonomialEval w m = weightPrevaluation k w p) :
    (tropInitialForm w p).coeff m = p.coeff m := by
  classical
  rw [tropInitialForm_def, coeff_sum]
  by_cases hmem : m ∈ p.support
  · rw [Finset.sum_eq_single m]
    · simp only [hm, ↓reduceIte, coeff_monomial]
    · intro n _ hnm
      split_ifs
      · simp only [coeff_monomial, ite_eq_right hnm.symm]
      · rfl
    · intro hnot; exact absurd hmem hnot
  · rw [notMem_support_iff.mp hmem]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hnm : n ≠ m := fun h ↦ hmem (h ▸ hn)
    split_ifs
    · simp only [coeff_monomial, ite_eq_right hnm.symm]
    · rfl

/-- At any `m` not achieving `weightPrevaluation k w p`, `(tropInitialForm w p).coeff m = 0`. -/
theorem coeff_tropInitialForm_of_ne {k : Type*} [Field k] (w : σ → O)
    (p : MvPolynomial σ k) {m : σ →₀ ℕ} (hm : tropMonomialEval w m ≠ weightPrevaluation k w p) :
    (tropInitialForm w p).coeff m = 0 := by
  classical
  rw [tropInitialForm_def, coeff_sum]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  by_cases hnm : n = m
  · subst hnm; simp only [hm, ↓reduceIte]; rfl
  · split_ifs
    · simp only [coeff_monomial, ite_eq_right (Ne.symm hnm)]
    · rfl

/-- Support characterization of `tropInitialForm w p`. -/
@[grind =]
theorem mem_support_tropInitialForm_iff {k : Type*} [Field k] (w : σ → O)
    (p : MvPolynomial σ k) {m : σ →₀ ℕ} :
    m ∈ (tropInitialForm w p).support ↔
      m ∈ p.support ∧ tropMonomialEval w m = weightPrevaluation k w p := by
  rw [mem_support_iff, mem_support_iff]
  by_cases hm : tropMonomialEval w m = weightPrevaluation k w p
  · rw [coeff_tropInitialForm_of_eq w p hm]; exact ⟨fun h ↦ ⟨h, hm⟩, fun h ↦ h.1⟩
  · rw [coeff_tropInitialForm_of_ne w p hm]
    exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h.2 hm⟩

/-- The tropical initial form of the zero polynomial is zero. -/
@[simp]
theorem tropInitialForm_zero {k : Type*} [Field k] (w : σ → O) :
    tropInitialForm w (0 : MvPolynomial σ k) = 0 := by
  ext m
  by_cases hm : tropMonomialEval w m = weightPrevaluation k w 0
  · rw [coeff_tropInitialForm_of_eq w 0 hm]
  · rw [coeff_tropInitialForm_of_ne w 0 hm]; rfl

end WeightPrevaluation

/-! ### Multiplicativity of Finite-Weight Polynomial Valuations Over `MinTropical (WithTop Γ)` -/

section WeightValuation

variable {k σ Γ : Type*} [Field k] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

private theorem exists_mem_eq_tsum_of_nonempty {α P : Type*} [IdempotentSemiring P]
    [Std.IsLinearOrder P] {s : Finset α} (hs : s.Nonempty) (f : α → P) :
    ∃ a ∈ s, IdempotentSemiring.tsum s f = f a := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, Finset.mem_singleton_self a, IdempotentSemiring.tsum_singleton a f⟩
  | cons a t hat ht ih =>
    obtain ⟨b, hbt, hb⟩ := ih
    rw [Finset.cons_eq_insert, IdempotentSemiring.tsum_insert, hb]
    rcases Std.IsLinearOrder.le_total (f a) (f b) with hab | hba
    · exact ⟨a, Finset.mem_insert_self a t, IdempotentSemiring.add_eq_left hab⟩
    · exact ⟨b, Finset.mem_insert_of_mem hbt, IdempotentSemiring.add_eq_right hba⟩

/-- For finite weights `γ : σ → Γ` and `p ≠ 0`, `tropInitialForm` is nonzero. -/
theorem tropInitialForm_ne_zero_of_ne_zero (γ : σ → Γ) {p : MvPolynomial σ k} (hp : p ≠ 0) :
    tropInitialForm (fun s ↦ MinTropical.trop (γ s : WithTop Γ)) p ≠ 0 := by
  set wγ : σ → MinTropical (WithTop Γ) := fun s ↦ MinTropical.trop (γ s : WithTop Γ)
  obtain ⟨m₀, hm₀_mem, hm₀_eq⟩ :=
    exists_mem_eq_tsum_of_nonempty (support_nonempty.mpr hp) (tropMonomialEval wγ)
  exact support_nonempty.mp ⟨m₀, (mem_support_tropInitialForm_iff wγ p).mpr ⟨hm₀_mem, hm₀_eq.symm⟩⟩

/-- **Initial-form product coefficient identity**: for `γ : σ → Γ`, `wγ s = trop (γ s)`, and
`p, q ≠ 0`, every exponent `m` of minimal product weight satisfies
`(p * q).coeff m = (tropInitialForm wγ p * tropInitialForm wγ q).coeff m`. -/
theorem coeff_mul_eq_coeff_tropInitialForm_mul (γ : σ → Γ) {p q : MvPolynomial σ k}
    (hp : p ≠ 0) (hq : q ≠ 0) {m : σ →₀ ℕ}
    (hm : tropMonomialEval (fun s ↦ MinTropical.trop (γ s : WithTop Γ)) m =
      weightPrevaluation k (fun s ↦ MinTropical.trop (γ s : WithTop Γ)) p *
        weightPrevaluation k (fun s ↦ MinTropical.trop (γ s : WithTop Γ)) q) :
    (p * q).coeff m =
      (tropInitialForm (fun s ↦ MinTropical.trop (γ s : WithTop Γ)) p *
        tropInitialForm (fun s ↦ MinTropical.trop (γ s : WithTop Γ)) q).coeff m := by
  classical
  set wγ : σ → MinTropical (WithTop Γ) := fun s ↦ MinTropical.trop (γ s : WithTop Γ)
  obtain ⟨mp, _, hmp_eq⟩ :=
    exists_mem_eq_tsum_of_nonempty (support_nonempty.mpr hp) (tropMonomialEval wγ)
  obtain ⟨mq, _, hmq_eq⟩ :=
    exists_mem_eq_tsum_of_nonempty (support_nonempty.mpr hq) (tropMonomialEval wγ)
  set gp : Γ := mp.sum (fun s e ↦ e • γ s)
  set gq : Γ := mq.sum (fun s e ↦ e • γ s)
  have hrp : weightPrevaluation k wγ p = MinTropical.trop (gp : WithTop Γ) := by
    rw [weightPrevaluation_apply, hmp_eq, tropMonomialEval_trop_coe]
  have hrq : weightPrevaluation k wγ q = MinTropical.trop (gq : WithTop Γ) := by
    rw [weightPrevaluation_apply, hmq_eq, tropMonomialEval_trop_coe]
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun ab hab ↦ ?_
  rcases eq_or_ne (p.coeff ab.1) 0 with ha0 | ha_ne
  · rw [ha0, zero_mul]
    by_cases h_eq : tropMonomialEval wγ ab.1 = weightPrevaluation k wγ p
    · rw [coeff_tropInitialForm_of_eq wγ p h_eq, ha0, zero_mul]
    · rw [coeff_tropInitialForm_of_ne wγ p h_eq, zero_mul]
  · rcases eq_or_ne (q.coeff ab.2) 0 with hb0 | hb_ne
    · rw [hb0, mul_zero]
      by_cases h_eq : tropMonomialEval wγ ab.2 = weightPrevaluation k wγ q
      · rw [coeff_tropInitialForm_of_eq wγ q h_eq, hb0, mul_zero]
      · rw [coeff_tropInitialForm_of_ne wγ q h_eq, mul_zero]
    · have ha_le : weightPrevaluation k wγ p ≤ tropMonomialEval wγ ab.1 :=
        IdempotentSemiring.tsum_le_of_mem (mem_support_iff.mpr ha_ne)
      have hb_le : weightPrevaluation k wγ q ≤ tropMonomialEval wγ ab.2 :=
        IdempotentSemiring.tsum_le_of_mem (mem_support_iff.mpr hb_ne)
      set ga : Γ := ab.1.sum (fun s e ↦ e • γ s)
      set gb : Γ := ab.2.sum (fun s e ↦ e • γ s)
      have ha_ev : tropMonomialEval wγ ab.1 = MinTropical.trop (ga : WithTop Γ) :=
        tropMonomialEval_trop_coe γ ab.1
      have hb_ev : tropMonomialEval wγ ab.2 = MinTropical.trop (gb : WithTop Γ) :=
        tropMonomialEval_trop_coe γ ab.2
      have hga : gp ≤ ga := by rw [hrp, ha_ev] at ha_le; exact WithTop.coe_le_coe.mp ha_le
      have hgb : gq ≤ gb := by rw [hrq, hb_ev] at hb_le; exact WithTop.coe_le_coe.mp hb_le
      have hsum_eq : ga + gb = gp + gq := by
        have hm' : tropMonomialEval wγ ab.1 * tropMonomialEval wγ ab.2 =
            weightPrevaluation k wγ p * weightPrevaluation k wγ q := by
          rw [← tropMonomialEval_add, Finset.mem_antidiagonal.mp hab, hm]
        rw [ha_ev, hb_ev, hrp, hrq, ← MinTropical.trop_add, ← MinTropical.trop_add,
          ← WithTop.coe_add, ← WithTop.coe_add] at hm'
        exact WithTop.coe_inj.mp (MinTropical.trop_injective hm')
      have hga_eq : ga = gp := by
        refine le_antisymm ?_ hga
        by_contra hlt; rw [not_le] at hlt
        exact (lt_of_lt_of_le (add_lt_add_left hlt gq)
          (add_le_add_right hgb ga)).ne' hsum_eq
      have hgb_eq : gb = gq := add_left_cancel (hsum_eq.trans (hga_eq ▸ rfl))
      rw [coeff_tropInitialForm_of_eq wγ p (by rw [ha_ev, hrp, hga_eq]),
        coeff_tropInitialForm_of_eq wγ q (by rw [hb_ev, hrq, hgb_eq])]

variable (k) in
/-- **Multiplicativity of finite-weight polynomial prevaluations** on `MvPolynomial σ k`. -/
theorem weightPrevaluation_mul (γ : σ → Γ) (p q : MvPolynomial σ k) :
    weightPrevaluation k (fun s ↦ MinTropical.trop (γ s : WithTop Γ)) (p * q) =
      weightPrevaluation k (fun s ↦ MinTropical.trop (γ s : WithTop Γ)) p *
        weightPrevaluation k (fun s ↦ MinTropical.trop (γ s : WithTop Γ)) q := by
  classical
  set wγ : σ → MinTropical (WithTop Γ) := fun s ↦ MinTropical.trop (γ s : WithTop Γ)
  rcases eq_or_ne p 0 with rfl | hp
  · rw [zero_mul, TropicalPrevaluation.map_zero, zero_mul]
  rcases eq_or_ne q 0 with rfl | hq
  · rw [mul_zero, TropicalPrevaluation.map_zero, mul_zero]
  refine le_antisymm ?_ ((weightQuasivaluation k wγ).mul_le_map_mul p q)
  obtain ⟨m, hm_in⟩ := support_nonempty.mpr
    (mul_ne_zero (tropInitialForm_ne_zero_of_ne_zero γ hp)
      (tropInitialForm_ne_zero_of_ne_zero γ hq))
  have hm_coeff : (tropInitialForm wγ p * tropInitialForm wγ q).coeff m ≠ 0 :=
    mem_support_iff.mp hm_in
  have hm_wt : tropMonomialEval wγ m = weightPrevaluation k wγ p * weightPrevaluation k wγ q := by
    rw [coeff_mul] at hm_coeff
    obtain ⟨⟨a, b⟩, hab_mem, hab_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm_coeff
    rw [← Finset.mem_antidiagonal.mp hab_mem, tropMonomialEval_add,
      (mem_support_tropInitialForm_iff wγ p).mp
        (mem_support_iff.mpr (left_ne_zero_of_mul hab_ne)) |>.2,
      (mem_support_tropInitialForm_iff wγ q).mp
        (mem_support_iff.mpr (right_ne_zero_of_mul hab_ne)) |>.2]
  have hpq_coeff : (p * q).coeff m ≠ 0 := by
    rwa [coeff_mul_eq_coeff_tropInitialForm_mul γ hp hq hm_wt]
  rw [← hm_wt, weightPrevaluation_apply]
  exact IdempotentSemiring.tsum_le_of_mem (mem_support_iff.mpr hpq_coeff)

variable (k) in
/-- Bundled multiplicative *polynomial weight tropical valuation* on `MvPolynomial σ k`. -/
def weightValuation (γ : σ → Γ) :
    TropicalValuation k (MvPolynomial σ k) (MinTropical (WithTop Γ)) where
  toTropicalQuasivaluation :=
    weightQuasivaluation k (fun s ↦ MinTropical.trop (γ s : WithTop Γ))
  map_mul' := weightPrevaluation_mul k γ

variable (k) in
/-- Evaluation of `MvPolynomial.weightValuation` agrees with `MvPolynomial.weightPrevaluation`. -/
theorem weightValuation_def (γ : σ → Γ) (p : MvPolynomial σ k) :
    weightValuation k γ p =
      weightPrevaluation k (fun s ↦ MinTropical.trop (γ s : WithTop Γ)) p := rfl

variable (k) in
/-- Evaluation formula for `weightValuation k γ p`. -/
@[grind =]
theorem weightValuation_apply (γ : σ → Γ) (p : MvPolynomial σ k) :
    weightValuation k γ p =
      IdempotentSemiring.tsum p.support
        (tropMonomialEval (fun s ↦ MinTropical.trop (γ s : WithTop Γ))) := rfl

variable (k) in
/-- On an indeterminate `X s`, `weightValuation k γ` evaluates to `MinTropical.trop (γ s)`. -/
@[simp]
theorem weightValuation_X (γ : σ → Γ) (s : σ) :
    weightValuation k γ (X s) = MinTropical.trop (γ s : WithTop Γ) :=
  weightPrevaluation_X k (fun s ↦ MinTropical.trop (γ s : WithTop Γ)) s

end WeightValuation

end MvPolynomial
