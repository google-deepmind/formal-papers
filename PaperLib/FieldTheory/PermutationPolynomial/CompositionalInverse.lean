module

public import PaperLib.FieldTheory.Finite.LinearizedPolynomial
public import PaperLib.FieldTheory.Finite.PermutationPolynomial

/-!
# Compositional Inverses of Permutation Polynomials

This module develops the theory of compositional inverses of univariate permutation polynomials over
general semirings, finite semirings, and finite fields, together with iterated polynomial
composition and $q$-linearized inversion:

1. **Pointwise compositional inverses (`FiniteField.IsCompositionalInverse`)**: the relation
   $\forall x \in R,\, g(f(x)) = x$ over any semiring $R$, and over any finite semiring $R$ the
   deduction that both $f$ and $g$ are permutation polynomials together with left–right symmetry
   `IsCompositionalInverse f g ↔ IsCompositionalInverse g f`.
2. **Modular characterizations and canonical reduced inverse (`Polynomial.IsPermutation.compInv`)**:
   equivalence of `IsCompositionalInverse f g` over a finite field $K$ ($|K| = q$) with
   $(g \circ f) \bmod (X^q - X) = X$ and with $(X^q - X) \mid (g \circ f - X)$; construction of the
   canonical reduced compositional inverse `hf.compInv` of natural degree $< |K|$ by lifting
   `hf.toEquiv.symm` across `FiniteField.quotientXPowCardSubXAlgEquiv`; two-sided evaluation,
   uniqueness modulo $X^{|K|} - X$, involutivity of `compInv`, and concrete positive and negative
   witnesses over `ZMod 5`.
3. **Iterated composition and $q$-linearized compositional inverses (`Polynomial.iterComp`)**:
   recursive $k$-fold composition $f^{\langle k \rangle}$, compatibility with functional iteration,
   closure of `IsPermutation` and `IsQLinearized`, and proof that every $q$-linearized permutation
   polynomial over a finite commutative ring/semiring (with Frobenius-additive $q$-th powers)
   admits a $q$-linearized two-sided compositional inverse given by
   `iterComp f (orderOf hf.toEquiv - 1)`.

## Main declarations

- `FiniteField.IsCompositionalInverse`, `FiniteField.IsCompositionalInverse.isPermutation_left`,
  `FiniteField.IsCompositionalInverse.isPermutation_right`,
  `FiniteField.IsCompositionalInverse.symm`, `FiniteField.isCompositionalInverse_comm`:
  compositional inverse predicate, finite-carrier permutation closure, and symmetry.
- `FiniteField.isCompositionalInverse_iff_modByMonic_eq_X`,
  `FiniteField.isCompositionalInverse_iff_X_pow_card_sub_X_dvd`: congruence and divisibility
  characterizations modulo $X^{|K|} - X$.
- `Polynomial.IsPermutation.compInv`, `Polynomial.IsPermutation.natDegree_compInv_lt`,
  `Polynomial.IsPermutation.eval_compInv`, `Polynomial.IsPermutation.eval_compInv_right`,
  `Polynomial.IsPermutation.isCompositionalInverse_compInv`,
  `Polynomial.IsPermutation.isPermutation_compInv`,
  `Polynomial.IsPermutation.modByMonic_eq_compInv_of_isCompositionalInverse`,
  `Polynomial.IsPermutation.eq_compInv_of_isCompositionalInverse_of_natDegree_lt`,
  `Polynomial.IsPermutation.compInv_compInv`: canonical reduced compositional inverse over a finite
  field, degree bound, uniqueness, and involutivity.
- `Polynomial.iterComp`, `Polynomial.eval_iterComp`, `Polynomial.IsPermutation.iterComp`,
  `Polynomial.IsQLinearized.iterComp`,
  `Polynomial.IsQLinearized.exists_isQLinearized_compositionalInverse`,
  `Polynomial.IsQLinearized.exists_isQLinearized_natCard_compositionalInverse`: iterated polynomial
  composition and $q$-linearized compositional inversion via finite-group order.
- `FiniteField.isCompositionalInverse_X_pow_three_zmod_five`,
  `FiniteField.not_exists_isCompositionalInverse_X_sq_zmod_five`: concrete positive and negative
  witnesses on `ZMod 5`.

## References

* Sartaj Ul Hasan, Ramandeep Kaur, *Some new classes of permutation polynomials and their
  compositional inverses*, arXiv:2407.12688 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Polynomial

/-! ### 1. Pointwise Compositional Inverses and Finite-Carrier Symmetry -/

namespace FiniteField

section Semiring

variable {R : Type*} [Semiring R]

/-- A polynomial $g \in R[X]$ over a semiring $R$ is a *compositional inverse* of $f \in R[X]$ if
$g(f(x)) = x$ for every $x \in R$. -/
def IsCompositionalInverse (f g : R[X]) : Prop :=
  ∀ x : R, g.eval (f.eval x) = x

/-- Definitional unfolding of `FiniteField.IsCompositionalInverse`. -/
theorem isCompositionalInverse_def (f g : R[X]) :
    IsCompositionalInverse f g = ∀ x : R, g.eval (f.eval x) = x :=
  rfl

/-- Pointwise equivalence characterization of `FiniteField.IsCompositionalInverse`. -/
@[simp, grind =]
theorem isCompositionalInverse_iff {f g : R[X]} :
    IsCompositionalInverse f g ↔ ∀ x : R, g.eval (f.eval x) = x :=
  Iff.rfl

/-- Over any semiring $R$, the indeterminate $X \in R[X]$ is its own compositional inverse. -/
theorem isCompositionalInverse_X : IsCompositionalInverse (X : R[X]) X := fun x ↦ by
  simp

end Semiring

section FiniteSemiring

variable {R : Type*} [Semiring R] [Finite R]

/-- Over a finite semiring $R$, if $g$ is a compositional inverse of $f$, then $f$ is a permutation
polynomial of $R$. -/
theorem IsCompositionalInverse.isPermutation_left {f g : R[X]}
    (h : IsCompositionalInverse f g) : f.IsPermutation :=
  Polynomial.isPermutation_iff_injective.mpr
    (Function.LeftInverse.injective (g := fun y : R ↦ g.eval y) (f := fun x : R ↦ f.eval x) h)

/-- Over a finite semiring $R$, if $g$ is a compositional inverse of $f$, then $g$ is a permutation
polynomial of $R$. -/
theorem IsCompositionalInverse.isPermutation_right {f g : R[X]}
    (h : IsCompositionalInverse f g) : g.IsPermutation :=
  Polynomial.isPermutation_iff_surjective.mpr
    (Function.RightInverse.surjective (g := fun x : R ↦ f.eval x) (f := fun y : R ↦ g.eval y) h)

/-- Over a finite semiring $R$, compositional inversion is symmetric: if $g(f(x)) = x$ for all
$x \in R$, then $f(g(y)) = y$ for all $y \in R$. -/
theorem IsCompositionalInverse.symm {f g : R[X]}
    (h : IsCompositionalInverse f g) : IsCompositionalInverse g f := fun y ↦ by
  obtain ⟨x, rfl⟩ := h.isPermutation_left.2 y
  rw [h x]

/-- Symmetry equivalence for `FiniteField.IsCompositionalInverse` over a finite semiring $R$. -/
theorem isCompositionalInverse_comm {f g : R[X]} :
    IsCompositionalInverse f g ↔ IsCompositionalInverse g f :=
  ⟨IsCompositionalInverse.symm, IsCompositionalInverse.symm⟩

end FiniteSemiring

/-! ### 2. Modular Characterizations Over Finite Fields -/

section FiniteFieldMod

variable {K : Type*} [Field K] [Finite K]

private lemma monic_X_pow_natCard_sub_X : (X ^ Nat.card K - X : K[X]).Monic :=
  monic_X_pow_sub (by simp [Finite.one_lt_card])

private lemma modByMonic_X_pow_natCard_sub_X_eq_self {P : K[X]}
    (hdeg : P.natDegree < Nat.card K) :
    P %ₘ (X ^ Nat.card K - X) = P := by
  by_cases hP : P = 0
  · subst hP
    exact zero_modByMonic _
  · refine (modByMonic_eq_self_iff monic_X_pow_natCard_sub_X).mpr ?_
    rw [degree_eq_natDegree hP, degree_X_pow_sub_X (Finite.one_lt_card (α := K))]
    exact_mod_cast hdeg

/-- Over a finite field $K$, $g \in K[X]$ is a compositional inverse of $f \in K[X]$ if and only if
the monic Euclidean remainder $(g \circ f) \bmod (X^{|K|} - X)$ equals $X$. -/
theorem isCompositionalInverse_iff_modByMonic_eq_X {f g : K[X]} :
    IsCompositionalInverse f g ↔ (g.comp f) %ₘ (X ^ Nat.card K - X) = X := by
  let _ : Fintype K := Fintype.ofFinite K
  have hX : (X : K[X]) %ₘ (X ^ Fintype.card K - X) = X := by
    rw [← Nat.card_eq_fintype_card]
    exact modByMonic_X_pow_natCard_sub_X_eq_self
      (by rw [natDegree_X]; exact Finite.one_lt_card (α := K))
  calc IsCompositionalInverse f g
      ↔ ∀ x : K, (g.comp f).eval x = (X : K[X]).eval x := by
          simp [IsCompositionalInverse]
    _ ↔ (g.comp f) %ₘ (X ^ Fintype.card K - X) = (X : K[X]) %ₘ (X ^ Fintype.card K - X) :=
          eval_eq_iff_modByMonic_eq
    _ ↔ (g.comp f) %ₘ (X ^ Nat.card K - X) = X := by
          rw [hX, Nat.card_eq_fintype_card]

/-- Over a finite field $K$, $g \in K[X]$ is a compositional inverse of $f \in K[X]$ if and only if
$X^{|K|} - X$ divides $g \circ f - X$ in $K[X]$. -/
theorem isCompositionalInverse_iff_X_pow_card_sub_X_dvd {f g : K[X]} :
    IsCompositionalInverse f g ↔ (X ^ Nat.card K - X) ∣ g.comp f - X := by
  let _ : Fintype K := Fintype.ofFinite K
  calc IsCompositionalInverse f g
      ↔ ∀ x : K, (g.comp f).eval x = (X : K[X]).eval x := by
          simp [IsCompositionalInverse]
    _ ↔ (X ^ Fintype.card K - X : K[X]) ∣ g.comp f - X :=
          eval_eq_iff_X_pow_card_sub_X_dvd
    _ ↔ (X ^ Nat.card K - X) ∣ g.comp f - X := by
          rw [Nat.card_eq_fintype_card]

end FiniteFieldMod

end FiniteField

/-! ### 3. Canonical Reduced Compositional Inverse Over Finite Fields -/

namespace Polynomial

section CompInv

variable {K : Type*} [Field K] [Finite K]

private lemma monic_X_pow_natCard_sub_X' : (X ^ Nat.card K - X : K[X]).Monic :=
  monic_X_pow_sub (by simp [Finite.one_lt_card])

private lemma X_pow_natCard_sub_X_ne_one' : (X ^ Nat.card K - X : K[X]) ≠ 1 := by
  intro h
  have hdeg := congrArg natDegree h
  have hq : 1 < Nat.card K := Finite.one_lt_card
  rw [natDegree_X_pow_sub_X hq, natDegree_one] at hdeg
  omega

/-- The canonical reduced compositional inverse $f^{(-1)} \in K[X]$ of natural degree $< |K|$ of a
permutation polynomial $f \in K[X]$ over a finite field $K$, constructed by lifting
`hf.toEquiv.symm` across `FiniteField.quotientXPowCardSubXAlgEquiv K` and reducing modulo
$X^{|K|} - X$. -/
noncomputable def IsPermutation.compInv {f : K[X]} (hf : f.IsPermutation) : K[X] :=
  let _ : Fintype K := Fintype.ofFinite K
  ((FiniteField.quotientXPowCardSubXAlgEquiv K).symm hf.toEquiv.symm).out %ₘ
    (X ^ Nat.card K - X)

/-- Definitional unfolding of `Polynomial.IsPermutation.compInv`. -/
theorem IsPermutation.compInv_def {f : K[X]} (hf : f.IsPermutation) :
    hf.compInv =
      (let _ : Fintype K := Fintype.ofFinite K
       ((FiniteField.quotientXPowCardSubXAlgEquiv K).symm hf.toEquiv.symm).out %ₘ
         (X ^ Nat.card K - X)) :=
  rfl

/-- The canonical reduced compositional inverse `hf.compInv` has natural degree strictly less than
$|K|$. -/
theorem IsPermutation.natDegree_compInv_lt {f : K[X]} (hf : f.IsPermutation) :
    hf.compInv.natDegree < Nat.card K := by
  rw [compInv_def]
  exact (natDegree_modByMonic_lt _ monic_X_pow_natCard_sub_X'
    X_pow_natCard_sub_X_ne_one').trans_eq
      (natDegree_X_pow_sub_X (Finite.one_lt_card (α := K)))

/-- Evaluating `hf.compInv` at $y \in K$ coincides with applying the inverse bijection
`hf.toEquiv.symm` to $y$. -/
theorem IsPermutation.eval_compInv_eq_toEquiv_symm {f : K[X]} (hf : f.IsPermutation) (y : K) :
    hf.compInv.eval y = hf.toEquiv.symm y := by
  let _ : Fintype K := Fintype.ofFinite K
  set q := (FiniteField.quotientXPowCardSubXAlgEquiv K).symm hf.toEquiv.symm
  have hdiv := congrArg (eval y) (modByMonic_add_div q.out (X ^ Nat.card K - X))
  have hvan : (X ^ Nat.card K - X : K[X]).eval y = 0 := by
    rw [Nat.card_eq_fintype_card]
    simp [FiniteField.pow_card]
  rw [eval_add, eval_mul, hvan, zero_mul, add_zero] at hdiv
  have hout : hf.compInv.eval y = q.out.eval y := by
    rw [compInv_def]
    exact hdiv
  rw [hout, ← FiniteField.quotientXPowCardSubXAlgEquiv_apply_mk q.out y, Ideal.Quotient.mk_out,
    AlgEquiv.apply_symm_apply]

/-- Left-inverse evaluation identity: `hf.compInv.eval (f.eval x) = x` for every $x \in K$. -/
@[simp]
theorem IsPermutation.eval_compInv {f : K[X]} (hf : f.IsPermutation) (x : K) :
    hf.compInv.eval (f.eval x) = x := by
  rw [hf.eval_compInv_eq_toEquiv_symm, hf.toEquiv_symm_eval]

/-- Right-inverse evaluation identity: `f.eval (hf.compInv.eval y) = y` for every $y \in K$. -/
@[simp]
theorem IsPermutation.eval_compInv_right {f : K[X]} (hf : f.IsPermutation) (y : K) :
    f.eval (hf.compInv.eval y) = y := by
  rw [hf.eval_compInv_eq_toEquiv_symm, hf.eval_toEquiv_symm]

/-- `hf.compInv` is a compositional inverse of $f$ over $K$. -/
theorem IsPermutation.isCompositionalInverse_compInv {f : K[X]} (hf : f.IsPermutation) :
    FiniteField.IsCompositionalInverse f hf.compInv :=
  hf.eval_compInv

/-- $f$ is a compositional inverse of `hf.compInv` over $K$. -/
theorem IsPermutation.isCompositionalInverse_compInv_left {f : K[X]} (hf : f.IsPermutation) :
    FiniteField.IsCompositionalInverse hf.compInv f :=
  hf.eval_compInv_right

/-- `hf.compInv` is itself a permutation polynomial of $K$. -/
theorem IsPermutation.isPermutation_compInv {f : K[X]} (hf : f.IsPermutation) :
    hf.compInv.IsPermutation :=
  hf.isCompositionalInverse_compInv.isPermutation_right

/-- Every compositional inverse $g \in K[X]$ of $f$ reduces modulo $X^{|K|} - X$ to `hf.compInv`. -/
theorem IsPermutation.modByMonic_eq_compInv_of_isCompositionalInverse {f g : K[X]}
    (hf : f.IsPermutation) (hfg : FiniteField.IsCompositionalInverse f g) :
    g %ₘ (X ^ Nat.card K - X) = hf.compInv := by
  let _ : Fintype K := Fintype.ofFinite K
  have heval : ∀ y : K, g.eval y = hf.compInv.eval y := fun y ↦ by
    conv_lhs => rw [← hf.eval_compInv_right y]
    exact hfg (hf.compInv.eval y)
  have hmod := FiniteField.eval_eq_iff_modByMonic_eq.mp heval
  rw [← Nat.card_eq_fintype_card] at hmod
  refine hmod.trans ?_
  by_cases h0 : hf.compInv = 0
  · rw [h0, zero_modByMonic]
  · refine (modByMonic_eq_self_iff monic_X_pow_natCard_sub_X').mpr ?_
    rw [degree_eq_natDegree h0, degree_X_pow_sub_X Finite.one_lt_card]
    exact_mod_cast hf.natDegree_compInv_lt

/-- Uniqueness of the reduced compositional inverse: if $g \in K[X]$ is a compositional inverse of
$f$ with $\mathrm{natDegree}(g) < |K|$, then $g = \text{hf.compInv}$. -/
theorem IsPermutation.eq_compInv_of_isCompositionalInverse_of_natDegree_lt {f g : K[X]}
    (hf : f.IsPermutation) (hfg : FiniteField.IsCompositionalInverse f g)
    (hdeg : g.natDegree < Nat.card K) :
    g = hf.compInv := by
  rw [← hf.modByMonic_eq_compInv_of_isCompositionalInverse hfg]
  symm
  by_cases hg0 : g = 0
  · subst hg0
    exact zero_modByMonic _
  · refine (modByMonic_eq_self_iff monic_X_pow_natCard_sub_X').mpr ?_
    rw [degree_eq_natDegree hg0, degree_X_pow_sub_X Finite.one_lt_card]
    exact_mod_cast hdeg

/-- Involutivity of `compInv` modulo $X^{|K|} - X$: the canonical reduced compositional inverse of
`hf.compInv` equals $f \bmod (X^{|K|} - X)$. -/
@[simp]
theorem IsPermutation.compInv_compInv {f : K[X]} (hf : f.IsPermutation) :
    hf.isPermutation_compInv.compInv = f %ₘ (X ^ Nat.card K - X) :=
  (hf.isPermutation_compInv.modByMonic_eq_compInv_of_isCompositionalInverse
    hf.isCompositionalInverse_compInv_left).symm

/-- If $\mathrm{natDegree}(f) < |K|$, taking `compInv` twice recovers $f$ on the nose. -/
theorem IsPermutation.compInv_compInv_eq_self {f : K[X]} (hf : f.IsPermutation)
    (hdeg : f.natDegree < Nat.card K) :
    hf.isPermutation_compInv.compInv = f :=
  (hf.isPermutation_compInv.eq_compInv_of_isCompositionalInverse_of_natDegree_lt
    hf.isCompositionalInverse_compInv_left hdeg).symm

end CompInv

/-! ### 4. Iterated Polynomial Composition and $q$-Linearized Inversion -/

section IterCompSemiring

variable {R : Type*} [Semiring R]

/-- The $k$-fold iterated polynomial composition $f^{\langle k \rangle} \in R[X]$, defined by
`iterComp f 0 = X` and `iterComp f (k + 1) = f.comp (iterComp f k)`. -/
noncomputable def iterComp (f : R[X]) : ℕ → R[X]
  | 0 => X
  | k + 1 => f.comp (iterComp f k)

@[simp]
theorem iterComp_zero (f : R[X]) : iterComp f 0 = X :=
  rfl

@[simp]
theorem iterComp_succ (f : R[X]) (k : ℕ) : iterComp f (k + 1) = f.comp (iterComp f k) :=
  rfl

/-- At $k = 1$, `iterComp f 1` equals $f$. -/
theorem iterComp_one (f : R[X]) : iterComp f 1 = f :=
  comp_X

end IterCompSemiring

section IterCompCommSemiring

variable {R : Type*} [CommSemiring R]

/-- Evaluating `iterComp f k` at $x \in R$ equals the $k$-fold functional iterate of
$y \mapsto f(y)$ applied to $x$. -/
@[simp]
theorem eval_iterComp (f : R[X]) (k : ℕ) (x : R) :
    (iterComp f k).eval x = (fun y : R ↦ f.eval y)^[k] x := by
  induction k with
  | zero => simp
  | succ k ih => rw [iterComp_succ, eval_comp, ih, Function.iterate_succ_apply']

/-- Over a commutative semiring $R$, every compositional iterate of a permutation polynomial is a
permutation polynomial. -/
@[simp]
theorem IsPermutation.iterComp {f : R[X]} (hf : f.IsPermutation) (k : ℕ) :
    (Polynomial.iterComp f k).IsPermutation := by
  induction k with
  | zero => exact isPermutation_X
  | succ k ih => exact hf.comp ih

private lemma isQLinearized_comp_of_pow_add {q : ℕ} (hq0 : q ≠ 0)
    (hadd : ∀ P Q : R[X], (P + Q) ^ q = P ^ q + Q ^ q) {f g : R[X]}
    (hf : f.IsQLinearized q) (hg : g.IsQLinearized q) :
    (f.comp g).IsQLinearized q := by
  let φ : R[X] →+ R[X] :=
    { toFun := fun P ↦ P ^ q
      map_zero' := zero_pow hq0
      map_add' := hadd }
  have hpow_q : ∀ {P : R[X]}, P.IsQLinearized q → (P ^ q).IsQLinearized q := by
    intro P hP
    have hP_eq : φ P = ∑ m ∈ P.support, φ (C (P.coeff m) * X ^ m) := by
      conv_lhs => rw [as_sum_support_C_mul_X_pow P]
      exact map_sum φ _ _
    change φ P ∈ qLinearizedSubmodule R q
    rw [hP_eq]
    refine Submodule.sum_mem (qLinearizedSubmodule R q) fun m hm ↦ ?_
    obtain ⟨j, rfl⟩ := hP m (mem_support_iff.mp hm)
    change ((C (P.coeff (q ^ j)) * X ^ q ^ j) ^ q).IsQLinearized q
    rw [mul_pow, ← C_pow, ← pow_mul, ← pow_succ]
    exact IsQLinearized.C_mul_X_pow q (j + 1) _
  have hpow_qi : ∀ (i : ℕ) {P : R[X]}, P.IsQLinearized q → (P ^ q ^ i).IsQLinearized q := by
    intro i
    induction i with
    | zero => intro P hP; simpa using hP
    | succ i ih =>
      intro P hP
      rw [pow_succ, pow_mul]
      exact hpow_q (ih hP)
  have hf_eq : f.comp g = ∑ m ∈ f.support, (C (f.coeff m) * X ^ m).comp g := by
    conv_lhs => rw [as_sum_support_C_mul_X_pow f]
    exact sum_comp _ _ _
  change f.comp g ∈ qLinearizedSubmodule R q
  rw [hf_eq]
  refine Submodule.sum_mem (qLinearizedSubmodule R q) fun m hm ↦ ?_
  obtain ⟨i, rfl⟩ := hf m (mem_support_iff.mp hm)
  rw [mul_comp, C_comp, pow_comp, X_comp]
  exact (hpow_qi i hg).C_mul _

private lemma isQLinearized_iterComp_of_pow_add {q : ℕ} (hq0 : q ≠ 0)
    (hadd : ∀ P Q : R[X], (P + Q) ^ q = P ^ q + Q ^ q) {f : R[X]}
    (hf : f.IsQLinearized q) (k : ℕ) :
    (Polynomial.iterComp f k).IsQLinearized q := by
  induction k with
  | zero => exact IsQLinearized.X q
  | succ k ih => exact isQLinearized_comp_of_pow_add hq0 hadd hf ih

private lemma exists_compositionalInverse_iterComp_of_pow_add [Finite R] {q : ℕ} (hq0 : q ≠ 0)
    (hadd : ∀ P Q : R[X], (P + Q) ^ q = P ^ q + Q ^ q) {f : R[X]}
    (hfq : f.IsQLinearized q) (hf : f.IsPermutation) :
    ∃ g : R[X], g.IsQLinearized q ∧ g.IsPermutation ∧
      FiniteField.IsCompositionalInverse f g ∧ FiniteField.IsCompositionalInverse g f := by
  let σ : Equiv.Perm R := hf.toEquiv
  have hpos : 0 < orderOf σ := orderOf_pos_iff.mpr (isOfFinOrder_of_finite σ)
  let g : R[X] := Polynomial.iterComp f (orderOf σ - 1)
  have hfg : FiniteField.IsCompositionalInverse f g := fun x ↦ by
    have hsucc : (orderOf σ - 1).succ = orderOf σ := by omega
    change (Polynomial.iterComp f (orderOf σ - 1)).eval (f.eval x) = x
    rw [eval_iterComp, ← Function.iterate_succ_apply, hsucc]
    change ((σ ^ orderOf σ : Equiv.Perm R) x) = x
    rw [pow_orderOf_eq_one, Equiv.Perm.one_apply]
  exact ⟨g, isQLinearized_iterComp_of_pow_add hq0 hadd hfq _, hf.iterComp _, hfg, hfg.symm⟩

/-- Over a commutative semiring $R$ of exponential characteristic $q$, the composition of two
$q$-linearized polynomials is $q$-linearized. -/
theorem IsQLinearized.comp_of_expChar {q : ℕ} [ExpChar R q] {f g : R[X]}
    (hf : f.IsQLinearized q) (hg : g.IsQLinearized q) :
    (f.comp g).IsQLinearized q := by
  have : ExpChar R[X] q := by
    rcases ‹ExpChar R q› with _ | @⟨_, hprime, hchar⟩
    · exact .zero
    · have : Fact q.Prime := ⟨hprime⟩
      exact .prime hprime
  exact isQLinearized_comp_of_pow_add (expChar_ne_zero R q) (fun P Q ↦ add_pow_expChar P Q q) hf hg

/-- Over a commutative semiring $R$ of exponential characteristic $p$, the composition of two
$p^m$-linearized polynomials is $p^m$-linearized. -/
theorem IsQLinearized.comp_of_expChar_pow {p : ℕ} [ExpChar R p] {m : ℕ} {f g : R[X]}
    (hf : f.IsQLinearized (p ^ m)) (hg : g.IsQLinearized (p ^ m)) :
    (f.comp g).IsQLinearized (p ^ m) := by
  have : ExpChar R[X] p := by
    rcases ‹ExpChar R p› with _ | @⟨_, hprime, hchar⟩
    · exact .zero
    · have : Fact p.Prime := ⟨hprime⟩
      exact .prime hprime
  exact isQLinearized_comp_of_pow_add (expChar_pow_pos R p m).ne'
    (fun P Q ↦ add_pow_expChar_pow P Q p m) hf hg

/-- Over a commutative semiring $R$ of exponential characteristic $q$, every compositional iterate
`iterComp f k` of a $q$-linearized polynomial $f$ is $q$-linearized. -/
theorem IsQLinearized.iterComp {q : ℕ} [ExpChar R q] {f : R[X]}
    (hf : f.IsQLinearized q) (k : ℕ) :
    (Polynomial.iterComp f k).IsQLinearized q := by
  induction k with
  | zero => exact IsQLinearized.X q
  | succ k ih => exact hf.comp_of_expChar ih

/-- Over a commutative semiring $R$ of exponential characteristic $p$, every compositional iterate
`iterComp f k` of a $p^m$-linearized polynomial $f$ is $p^m$-linearized. -/
theorem IsQLinearized.iterComp_pow {p : ℕ} [ExpChar R p] {m : ℕ} {f : R[X]}
    (hf : f.IsQLinearized (p ^ m)) (k : ℕ) :
    (Polynomial.iterComp f k).IsQLinearized (p ^ m) := by
  induction k with
  | zero => exact IsQLinearized.X (p ^ m)
  | succ k ih => exact hf.comp_of_expChar_pow ih

/-- Over a finite commutative semiring $R$ of exponential characteristic $q$, every $q$-linearized
permutation polynomial $f \in R[X]$ admits a $q$-linearized two-sided compositional inverse in
$R[X]$, witnessed by `iterComp f (orderOf hf.toEquiv - 1)`. -/
theorem IsQLinearized.exists_isQLinearized_compositionalInverse [Finite R] {q : ℕ} [ExpChar R q]
    {f : R[X]} (hfq : f.IsQLinearized q) (hf : f.IsPermutation) :
    ∃ g : R[X], g.IsQLinearized q ∧ g.IsPermutation ∧
      FiniteField.IsCompositionalInverse f g ∧ FiniteField.IsCompositionalInverse g f := by
  have : ExpChar R[X] q := by
    rcases ‹ExpChar R q› with _ | @⟨_, hprime, hchar⟩
    · exact .zero
    · have : Fact q.Prime := ⟨hprime⟩
      exact .prime hprime
  exact exists_compositionalInverse_iterComp_of_pow_add (expChar_ne_zero R q)
    (fun P Q ↦ add_pow_expChar P Q q) hfq hf

/-- Over a finite commutative semiring $R$ of exponential characteristic $p$, every
$p^m$-linearized permutation polynomial $f \in R[X]$ admits a $p^m$-linearized two-sided
compositional inverse in $R[X]$. -/
theorem IsQLinearized.exists_isQLinearized_pow_compositionalInverse [Finite R] {p : ℕ}
    [ExpChar R p] {m : ℕ} {f : R[X]} (hfq : f.IsQLinearized (p ^ m)) (hf : f.IsPermutation) :
    ∃ g : R[X], g.IsQLinearized (p ^ m) ∧ g.IsPermutation ∧
      FiniteField.IsCompositionalInverse f g ∧ FiniteField.IsCompositionalInverse g f := by
  have : ExpChar R[X] p := by
    rcases ‹ExpChar R p› with _ | @⟨_, hprime, hchar⟩
    · exact .zero
    · have : Fact p.Prime := ⟨hprime⟩
      exact .prime hprime
  exact exists_compositionalInverse_iterComp_of_pow_add (expChar_pow_pos R p m).ne'
    (fun P Q ↦ add_pow_expChar_pow P Q p m) hfq hf

end IterCompCommSemiring

section IterCompOreAlgebra

variable {F A : Type*} [Field F] [Finite F] [CommRing A] [Algebra F A]

/-- Over any commutative $F$-algebra $A$ for a finite field $F$, the composition of two
$|F|$-linearized polynomials in $A[X]$ is $|F|$-linearized. -/
theorem IsQLinearized.comp_algebra {f g : A[X]}
    (hf : f.IsQLinearized (Nat.card F)) (hg : g.IsQLinearized (Nat.card F)) :
    (f.comp g).IsQLinearized (Nat.card F) := by
  let _ : Fintype F := Fintype.ofFinite F
  refine isQLinearized_comp_of_pow_add (zero_lt_one.trans Finite.one_lt_card).ne' (fun P Q ↦ ?_)
    hf hg
  simpa only [FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card] using
    map_add (FiniteField.frobeniusAlgHom F A[X]) P Q

/-- Over any commutative $F$-algebra $A$ for a finite field $F$, every compositional iterate
`iterComp f k` of a $|F|$-linearized polynomial $f \in A[X]$ is $|F|$-linearized. -/
theorem IsQLinearized.iterComp_natCard {f : A[X]}
    (hf : f.IsQLinearized (Nat.card F)) (k : ℕ) :
    (Polynomial.iterComp f k).IsQLinearized (Nat.card F) := by
  induction k with
  | zero => exact IsQLinearized.X (Nat.card F)
  | succ k ih => exact hf.comp_algebra ih

/-- Over any finite commutative $F$-algebra $A$ for a finite field $F$, every $|F|$-linearized
permutation polynomial $f \in A[X]$ admits a $|F|$-linearized two-sided compositional inverse in
$A[X]$. -/
theorem IsQLinearized.exists_isQLinearized_natCard_compositionalInverse [Finite A] {f : A[X]}
    (hfq : f.IsQLinearized (Nat.card F)) (hf : f.IsPermutation) :
    ∃ g : A[X], g.IsQLinearized (Nat.card F) ∧ g.IsPermutation ∧
      FiniteField.IsCompositionalInverse f g ∧ FiniteField.IsCompositionalInverse g f := by
  let _ : Fintype F := Fintype.ofFinite F
  refine exists_compositionalInverse_iterComp_of_pow_add (zero_lt_one.trans Finite.one_lt_card).ne'
    (fun P Q ↦ ?_) hfq hf
  simpa only [FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card] using
    map_add (FiniteField.frobeniusAlgHom F A[X]) P Q

end IterCompOreAlgebra

end Polynomial

/-! ### 5. Concrete Positive and Negative Witnesses on `ZMod 5` -/

namespace FiniteField

section Witnesses

/-- Non-degenerate positive witness on `ZMod 5`: the nonlinear cubic monomial $X^3 \in
(\mathbb{Z}/5\mathbb{Z})[X]$ is its own compositional inverse since $(x^3)^3 = x^9 = x$ for every
$x \in \mathbb{Z}/5\mathbb{Z}$. -/
theorem isCompositionalInverse_X_pow_three_zmod_five :
    IsCompositionalInverse (X ^ 3 : (ZMod 5)[X]) (X ^ 3) := by
  intro x
  simp only [eval_pow, eval_X]
  revert x
  decide

/-- Primality fact for `5` used by the `ZMod 5` benchmark witnesses. -/
local instance instFactPrimeFiveCompInv : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Concrete evaluation of `Polynomial.IsPermutation.compInv` on `ZMod 5`: the canonical reduced
compositional inverse of $X^3 \in (\mathbb{Z}/5\mathbb{Z})[X]$ equals $X^3$. -/
theorem compInv_X_pow_three_zmod_five :
    isCompositionalInverse_X_pow_three_zmod_five.isPermutation_left.compInv =
      (X ^ 3 : (ZMod 5)[X]) :=
  (Polynomial.IsPermutation.eq_compInv_of_isCompositionalInverse_of_natDegree_lt _
    isCompositionalInverse_X_pow_three_zmod_five
    (by rw [natDegree_X_pow, Nat.card_zmod]; omega)).symm

/-- Non-degenerate negative witness on `ZMod 5`: the quadratic monomial $X^2 \in
(\mathbb{Z}/5\mathbb{Z})[X]$ admits no compositional inverse because $(-1)^2 = 1^2$ with
$-1 \neq 1$ in $\mathbb{Z}/5\mathbb{Z}$. -/
theorem not_exists_isCompositionalInverse_X_sq_zmod_five :
    ¬ ∃ g : (ZMod 5)[X], IsCompositionalInverse (X ^ 2 : (ZMod 5)[X]) g := by
  rintro ⟨g, hg⟩
  have hperm := hg.isPermutation_left
  have heq : (X ^ 2 : (ZMod 5)[X]).eval 4 = (X ^ 2 : (ZMod 5)[X]).eval 1 := by
    simp only [eval_pow, eval_X]
    decide
  have h41 : (4 : ZMod 5) = 1 := hperm.1 heq
  exact absurd h41 (by decide)

end Witnesses

end FiniteField
