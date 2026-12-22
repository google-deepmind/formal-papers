module

public import Mathlib.Data.Matrix.Mul
public import TauCeti.Algebra.OreExtension.SkewPolynomial

/-!
# $\sigma$-Derivations, Skew Polynomial Basis, Universal Property, and Extensions

This module develops $\sigma$-derivations, the free left-module basis and universal mapping
property of Mathlib's skew polynomial ring `SkewPolynomial R`, and general skew polynomial
extension predicates, building directly on `TauCeti.SigmaDerivation` and
`TauCeti.OreExtension.skewPolynomialEquiv`:

- `SkewPolynomial.IsSkewDerivation`, inner derivations `SkewPolynomial.innerSkewDerivation`
  ($r \mapsto \sigma(r) - r$) and `SkewPolynomial.adSkewDerivation`
  ($r \mapsto a r - \sigma(r) a$), non-centrality characterization
  `SkewPolynomial.adSkewDerivation_id_ne_zero_iff`, and bridge
  `TauCeti.SigmaDerivation.isSkewDerivation`.
- `SkewPolynomial.X_mul_C`, `SkewPolynomial.toFinsuppLinearEquiv`, `SkewPolynomial.leftBasis`,
  and `SkewPolynomial.lift` (`SkewPolynomial.lift_unique`).
- `SkewPolynomial.skewMonomialEval`, `SkewPolynomial.IsSkewPolynomialExtension`
  (`.IsDerivationType`, `.IsEndomorphismType`), the shifted-generator theorem
  `SkewPolynomial.isSkewPolynomialExtension_cRingHom_X_add_C`, and domain-authentic `[Nontrivial]`
  witnesses separating derivation type and endomorphism type on $\mathbb{Z} \times \mathbb{Z}$
  and $M_2(\mathbb{Z})$.

## Main declarations

* `SkewPolynomial.IsSkewDerivation`, `SkewPolynomial.innerSkewDerivation`,
  `SkewPolynomial.adSkewDerivation`, `SkewPolynomial.adSkewDerivation_id_ne_zero_iff`,
  `TauCeti.SigmaDerivation.isSkewDerivation`
* `SkewPolynomial.X_mul_C`, `SkewPolynomial.toFinsuppLinearEquiv`, `SkewPolynomial.leftBasis`,
  `SkewPolynomial.lift`, `SkewPolynomial.lift_unique`
* `SkewPolynomial.skewMonomialEval`, `SkewPolynomial.IsSkewPolynomialExtension`,
  `SkewPolynomial.IsSkewPolynomialExtension.IsDerivationType`,
  `SkewPolynomial.IsSkewPolynomialExtension.IsEndomorphismType`,
  `SkewPolynomial.isEndomorphismType_cRingHom_X`,
  `SkewPolynomial.isSkewPolynomialExtension_cRingHom_X`,
  `SkewPolynomial.bijective_skewMonomialEval_cRingHom_X_add_C`,
  `SkewPolynomial.isSkewPolynomialExtension_cRingHom_X_add_C`,
  `SkewPolynomial.isDerivationType_cRingHom_X_add_C`,
  `SkewPolynomial.adSkewDerivation_ne_zero_iff_of_eq_id`,
  `SkewPolynomial.exists_isEndomorphismType_and_not_isDerivationType_intProd`,
  `SkewPolynomial.exists_isDerivationType_and_not_isEndomorphismType_matrix`

## References

* Masood Aryapoor, *Skew analysis over quaternions. I*, arXiv:2211.07006 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

section SkewDerivationsOnSemirings

namespace SkewPolynomial

variable {R : Type*} [Semiring R]

/-- Let $R$ be a semiring and $\sigma : R \to R$ a ring endomorphism. An additive monoid
homomorphism $\delta : R \to R$ is a $\sigma$-derivation if
$\delta(r s) = \sigma(r)\delta(s) + \delta(r)s$ for all $r, s \in R$. -/
def IsSkewDerivation (σ : R →+* R) (δ : R →+ R) : Prop :=
  ∀ r s : R, δ (r * s) = σ r * δ s + δ r * s

/-- Definitional equation for `SkewPolynomial.IsSkewDerivation`. -/
theorem isSkewDerivation_def (σ : R →+* R) (δ : R →+ R) :
    IsSkewDerivation σ δ = ∀ r s : R, δ (r * s) = σ r * δ s + δ r * s :=
  rfl

/-- Pointwise Leibniz-law characterization of `SkewPolynomial.IsSkewDerivation`. -/
@[grind =]
theorem isSkewDerivation_iff (σ : R →+* R) (δ : R →+ R) :
    IsSkewDerivation σ δ ↔ ∀ r s : R, δ (r * s) = σ r * δ s + δ r * s :=
  Iff.rfl

/-- The zero additive homomorphism is a $\sigma$-derivation for any ring endomorphism $\sigma$. -/
theorem IsSkewDerivation.zero (σ : R →+* R) : IsSkewDerivation σ (0 : R →+ R) := by
  intro r s
  simp

end SkewPolynomial

/-- Every bundled $k$-linear `TauCeti.SigmaDerivation` over a commutative semiring $k$ satisfies
`SkewPolynomial.IsSkewDerivation` when viewed as an additive monoid homomorphism. -/
theorem TauCeti.SigmaDerivation.isSkewDerivation {k R : Type*} [CommSemiring k] [Semiring R]
    [Algebra k R] {σ : R →ₐ[k] R} (δ : TauCeti.SigmaDerivation σ) :
    SkewPolynomial.IsSkewDerivation σ.toRingHom δ.toLinearMap.toAddMonoidHom :=
  δ.leibniz

end SkewDerivationsOnSemirings

section SkewDerivationsOnRings

namespace SkewPolynomial

variable {R : Type*} [Ring R]

/-- Any $\sigma$-derivation $\delta : R \to R$ on a ring maps $1$ to $0$. -/
theorem IsSkewDerivation.map_one {σ : R →+* R} {δ : R →+ R} (hδ : IsSkewDerivation σ δ) :
    δ 1 = 0 := by
  have h := hδ 1 1
  rw [mul_one, σ.map_one, one_mul, mul_one] at h
  exact left_eq_add.mp h

/-- The inner $\sigma$-derivation $r \mapsto \sigma(r) - r$ associated to $\sigma : R \to R$. -/
def innerSkewDerivation (σ : R →+* R) : R →+ R where
  toFun r := σ r - r
  map_zero' := by simp
  map_add' r s := by simp only [map_add]; abel

/-- Definitional equation for `SkewPolynomial.innerSkewDerivation`. -/
theorem innerSkewDerivation_def (σ : R →+* R) :
    (innerSkewDerivation σ : R → R) = fun r ↦ σ r - r :=
  rfl

/-- Evaluation of `SkewPolynomial.innerSkewDerivation` at $r \in R$. -/
@[simp, grind =]
theorem innerSkewDerivation_apply (σ : R →+* R) (r : R) :
    innerSkewDerivation σ r = σ r - r :=
  rfl

/-- For any ring endomorphism $\sigma : R \to R$, the map $r \mapsto \sigma(r) - r$ is a
$\sigma$-derivation. -/
theorem isSkewDerivation_innerSkewDerivation (σ : R →+* R) :
    IsSkewDerivation σ (innerSkewDerivation σ) := by
  intro r s
  simp only [innerSkewDerivation_apply, map_mul, mul_sub, sub_mul]
  abel

/-- For a ring endomorphism $\sigma : R \to R$ and element $a \in R$, the twisted inner
$\sigma$-derivation sending $r \mapsto a r - \sigma(r) a$. -/
def adSkewDerivation (σ : R →+* R) (a : R) : R →+ R where
  toFun r := a * r - σ r * a
  map_zero' := by simp
  map_add' r s := by simp only [mul_add, map_add, add_mul]; abel

/-- Definitional equation for `SkewPolynomial.adSkewDerivation`. -/
theorem adSkewDerivation_def (σ : R →+* R) (a : R) :
    (adSkewDerivation σ a : R → R) = fun r ↦ a * r - σ r * a :=
  rfl

/-- Evaluation of `SkewPolynomial.adSkewDerivation` at $r \in R$. -/
@[simp, grind =]
theorem adSkewDerivation_apply (σ : R →+* R) (a r : R) :
    adSkewDerivation σ a r = a * r - σ r * a :=
  rfl

/-- For any ring endomorphism $\sigma : R \to R$ and $a \in R$, the twisted inner derivation
`SkewPolynomial.adSkewDerivation` ($r \mapsto a r - \sigma(r) a$) is a $\sigma$-derivation. -/
theorem isSkewDerivation_adSkewDerivation (σ : R →+* R) (a : R) :
    IsSkewDerivation σ (adSkewDerivation σ a) := by
  intro r s
  simp only [adSkewDerivation_apply, map_mul, mul_sub, sub_mul, mul_assoc]
  abel

/-- For an element $a$ of a ring $R$, the inner derivation `SkewPolynomial.adSkewDerivation`
associated to `RingHom.id` on $R$ and $a$ is nonzero if and only if $a$ is non-central
($a r \neq r a$ for some $r \in R$). -/
theorem adSkewDerivation_id_ne_zero_iff (a : R) :
    adSkewDerivation (RingHom.id R) a ≠ 0 ↔ ∃ r : R, a * r ≠ r * a := by
  refine ⟨fun h ↦ ?_, fun ⟨r, hr⟩ h0 ↦ hr ?_⟩
  · by_contra hc
    refine h (DFunLike.ext _ _ fun r ↦ ?_)
    have hr : a * r = r * a := not_ne_iff.mp (forall_not_of_not_exists hc r)
    rw [adSkewDerivation_apply, RingHom.id_apply, AddMonoidHom.zero_apply, sub_eq_zero, hr]
  · have hr0 := DFunLike.congr_fun h0 r
    rwa [adSkewDerivation_apply, RingHom.id_apply, AddMonoidHom.zero_apply, sub_eq_zero] at hr0

/-- Positive non-vacuity witness for `SkewPolynomial.IsSkewDerivation` on
$\mathbb{Z} \times \mathbb{Z}$. -/
example : ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R) (σ : R →+* R) (δ : R →+ R),
      IsSkewDerivation σ δ := by
  let σ : ℤ × ℤ →+* ℤ × ℤ := (RingEquiv.prodComm : ℤ × ℤ ≃+* ℤ × ℤ).toRingHom
  exact ⟨ℤ × ℤ, inferInstance, inferInstance, σ, innerSkewDerivation σ,
    isSkewDerivation_innerSkewDerivation σ⟩

/-- Negative non-tautology witness for `SkewPolynomial.IsSkewDerivation` on $\mathbb{Z}$. -/
example : ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R) (σ : R →+* R) (δ : R →+ R),
      ¬ IsSkewDerivation σ δ :=
  ⟨ℤ, inferInstance, inferInstance, RingHom.id ℤ, AddMonoidHom.id ℤ,
    fun h ↦ one_ne_zero h.map_one⟩

end SkewPolynomial

end SkewDerivationsOnRings

section SkewPolynomialBasis

namespace SkewPolynomial

variable {R : Type*} [Semiring R]

variable (R) in
/-- The linear equivalence $R[X; \varphi] \simeq_R (\mathbb{N} \to_0 R)$ sending a skew polynomial
to its coefficient function. -/
noncomputable def toFinsuppLinearEquiv : SkewPolynomial R ≃ₗ[R] (ℕ →₀ R) :=
  (SkewMonoidAlgebra.coeffLinearEquiv (k := R) (G := Multiplicative ℕ) (S := R)).trans
    (Finsupp.domLCongr Multiplicative.toAdd)

/-- Evaluation of `SkewPolynomial.toFinsuppLinearEquiv` at degree $m \in \mathbb{N}$. -/
@[simp, grind =]
theorem toFinsuppLinearEquiv_apply (f : SkewPolynomial R) (m : ℕ) :
    toFinsuppLinearEquiv R f m = f.coeff m :=
  rfl

private lemma toFinsuppLinearEquiv_symm_single (m : ℕ) (r : R) :
    (toFinsuppLinearEquiv R).symm (Finsupp.single m r) = monomial m r := by
  simp [toFinsuppLinearEquiv, SkewMonoidAlgebra.coeffLinearEquiv, monomial_def]

/-- Evaluation of the inverse of `SkewPolynomial.toFinsuppLinearEquiv` as a monomial sum. -/
@[simp, grind =]
theorem toFinsuppLinearEquiv_symm_apply (f : ℕ →₀ R) :
    (toFinsuppLinearEquiv R).symm f = f.sum fun m r ↦ monomial m r := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ hf₁ hf₂ =>
    rw [map_add, hf₁, hf₂, Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp)]
  | single m r =>
    rw [toFinsuppLinearEquiv_symm_single, Finsupp.sum_single_index (by simp)]

variable (R) in
/-- The monomial powers $\{X^m\}_{m \in \mathbb{N}}$ form a free left $R$-module basis of
`SkewPolynomial` $R$. -/
noncomputable def leftBasis : Module.Basis ℕ R (SkewPolynomial R) :=
  Module.Basis.ofRepr (toFinsuppLinearEquiv R)

/-- Coordinate representation of $f$ in `SkewPolynomial.leftBasis` at $m \in \mathbb{N}$. -/
@[simp, grind =]
theorem leftBasis_repr_apply (f : SkewPolynomial R) (m : ℕ) :
    (leftBasis R).repr f m = f.coeff m :=
  rfl

end SkewPolynomial

end SkewPolynomialBasis

section SkewPolynomialUniversal

namespace SkewPolynomial

variable {R S : Type*} [Semiring R] [MulSemiringAction (Multiplicative ℕ) R] [Semiring S]

/-- In `SkewPolynomial` $R$, the indeterminate `SkewPolynomial.X` satisfies the commutation law
$X C(r) = C(\varphi(r)) X$ for all $r \in R$. -/
theorem X_mul_C (r : R) : (X : SkewPolynomial R) * C r = C (φ r) * X := by
  rw [← monomial_zero_left, X_mul_monomial, zero_add, C_mul_X_eq_monomial]

/-- In `SkewPolynomial` $R$, the indeterminate `SkewPolynomial.X` and constant ring homomorphism
`SkewPolynomial.CRingHom` satisfy $X \cdot C(r) = C(\varphi(r)) \cdot X$ for all $r \in R$. -/
theorem X_mul_cRingHom (r : R) :
    (X : SkewPolynomial R) * CRingHom r = CRingHom (φ r) * X :=
  X_mul_C r

/-- The $m$-th basis vector of `SkewPolynomial.leftBasis` is $X^m$. -/
@[simp, grind =]
theorem leftBasis_apply (m : ℕ) :
    leftBasis R m = (X : SkewPolynomial R) ^ m := by
  change (toFinsuppLinearEquiv R).symm (Finsupp.single m 1) = (X : SkewPolynomial R) ^ m
  rw [toFinsuppLinearEquiv_symm_single, X_pow_eq_monomial]

private lemma pow_mul_map_comm {g : R →+* S} {y : S}
    (hy : ∀ r : R, y * g r = g (φ r) * y) (m : ℕ) (r : R) :
    y ^ m * g r = g ((φ^[m]) r) * y ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, hy, mul_assoc, ← pow_succ',
      Function.iterate_succ_apply']

/-- The universal ring homomorphism $\tilde{g} : R[X; \varphi] \to S$ extending $g : R \to S$
by sending $X \mapsto y$, given $y g(r) = g(\varphi(r)) y$ for all $r \in R$, constructed via
`SkewMonoidAlgebra.liftNCRingHom`. -/
noncomputable def lift (g : R →+* S) (y : S) (hy : ∀ r : R, y * g r = g (φ r) * y) :
    SkewPolynomial R →+* S :=
  SkewMonoidAlgebra.liftNCRingHom g (powersHom S y) (by
    intro r m
    have hm : m • r = (φ^[Multiplicative.toAdd m]) r :=
      (φ_iterate_apply (Multiplicative.toAdd m) r).symm
    rw [hm]
    exact (pow_mul_map_comm hy (Multiplicative.toAdd m) r).symm)

/-- Evaluation of `SkewPolynomial.lift` on `SkewPolynomial.monomial` $m\; r$. -/
@[simp, grind =]
theorem lift_monomial (g : R →+* S) (y : S)
    (hy : ∀ r : R, y * g r = g (φ r) * y) (m : ℕ) (r : R) :
    lift g y hy (monomial m r) = g r * y ^ m := by
  change SkewMonoidAlgebra.liftNC (g : R →+ S) (powersHom S y)
      (SkewMonoidAlgebra.single (Multiplicative.ofAdd m) r) = g r * y ^ m
  rw [SkewMonoidAlgebra.liftNC_single, powersHom_apply]
  rfl

/-- Evaluation of `SkewPolynomial.lift` on a constant polynomial `SkewPolynomial.C` $r$. -/
@[simp, grind =]
theorem lift_C (g : R →+* S) (y : S)
    (hy : ∀ r : R, y * g r = g (φ r) * y) (r : R) :
    lift g y hy (C r) = g r := by
  rw [← monomial_zero_left, lift_monomial, pow_zero, mul_one]

/-- Evaluation of `SkewPolynomial.lift` on `SkewPolynomial.CRingHom` $r$. -/
@[simp, grind =]
theorem lift_cRingHom (g : R →+* S) (y : S)
    (hy : ∀ r : R, y * g r = g (φ r) * y) (r : R) :
    lift g y hy (CRingHom r) = g r :=
  lift_C g y hy r

/-- Evaluation of `SkewPolynomial.lift` at the indeterminate `SkewPolynomial.X`. -/
@[simp, grind =]
theorem lift_X (g : R →+* S) (y : S)
    (hy : ∀ r : R, y * g r = g (φ r) * y) :
    lift g y hy X = y := by
  rw [← monomial_one_one_eq_X, lift_monomial, map_one, pow_one, one_mul]

/-- Uniqueness of the universal homomorphism from `SkewPolynomial` $R$: any ring homomorphism
$\psi : R[X; \varphi] \to S$ satisfying $\psi(C(r)) = g(r)$ and $\psi(X) = y$ is equal to
`SkewPolynomial.lift` applied to $(g, y)$. -/
theorem lift_unique {g : R →+* S} {y : S} (hy : ∀ r : R, y * g r = g (φ r) * y)
    (ψ : SkewPolynomial R →+* S) (hC : ∀ r : R, ψ (C r) = g r) (hX : ψ X = y) :
    ψ = lift g y hy := by
  ext f
  induction f using SkewMonoidAlgebra.induction_on with
  | zero => simp
  | add p q hp hq => simp [hp, hq]
  | single m r =>
    have hmon : SkewMonoidAlgebra.single m r = monomial (Multiplicative.toAdd m) r := rfl
    rw [hmon, ← C_mul_X_pow_eq_monomial, map_mul, map_pow, hC, hX,
      C_mul_X_pow_eq_monomial, lift_monomial]

private lemma coeff_C_mul (r : R) (p : SkewPolynomial R) (k : ℕ) :
    (C r * p).coeff k = r * p.coeff k := by
  induction p using SkewMonoidAlgebra.induction_on with
  | zero => simp
  | add p q hp hq => rw [mul_add, coeff_add, coeff_add, hp, hq, mul_add]
  | single m s =>
    have hm : SkewMonoidAlgebra.single m s = monomial (Multiplicative.toAdd m) s := rfl
    rw [hm, C_mul_monomial, coeff_monomial, coeff_monomial]
    split_ifs <;> simp

private lemma coeff_X_mul_succ (p : SkewPolynomial R) (k : ℕ) :
    (X * p).coeff (k + 1) = φ (p.coeff k) := by
  induction p using SkewMonoidAlgebra.induction_on with
  | zero => simp
  | add p q hp hq => rw [mul_add, coeff_add, coeff_add, hp, hq, map_add]
  | single m s =>
    have hm : SkewMonoidAlgebra.single m s = monomial (Multiplicative.toAdd m) s := rfl
    rw [hm, X_mul_monomial, coeff_monomial, coeff_monomial]
    split_ifs with h1 h2 <;> first | rfl | omega | simp

private lemma coeff_X_add_C_pow_of_lt (a : R) {m k : ℕ} (h : m < k) :
    ((X + C a : SkewPolynomial R) ^ m).coeff k = 0 := by
  induction m generalizing k with
  | zero => rw [pow_zero, coeff_one, ite_eq_right (Nat.ne_of_gt h)]
  | succ m ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
    rw [pow_succ', add_mul, coeff_add, coeff_X_mul_succ, coeff_C_mul,
      ih (Nat.lt_of_succ_lt_succ h), ih (Nat.lt_succ_of_lt (Nat.lt_of_succ_lt_succ h)),
      map_zero, mul_zero, add_zero]

private lemma coeff_X_add_C_pow_self (a : R) (m : ℕ) :
    ((X + C a : SkewPolynomial R) ^ m).coeff m = 1 := by
  induction m with
  | zero => rw [pow_zero, coeff_one_zero]
  | succ m ih =>
    rw [pow_succ', add_mul, coeff_add, coeff_X_mul_succ, coeff_C_mul, ih,
      coeff_X_add_C_pow_of_lt a (Nat.lt_succ_self m), map_one, mul_zero, add_zero]

end SkewPolynomial

end SkewPolynomialUniversal

section SkewPolynomialExtensions

namespace SkewPolynomial

variable {R A : Type*} [Semiring R] [Semiring A]

/-- The additive evaluation map $(\mathbb{N} \to_0 R) \to A$ sending a finitely supported sequence
$(r_m)_{m \in \mathbb{N}}$ to $\sum_{m \in \mathbb{N}} \iota(r_m) x^m$. -/
noncomputable def skewMonomialEval (ι : R →+* A) (x : A) : (ℕ →₀ R) →+ A where
  toFun f := f.sum fun m r ↦ ι r * x ^ m
  map_zero' := Finsupp.sum_zero_index
  map_add' _ _ := Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_mul])

/-- Definitional equation for `SkewPolynomial.skewMonomialEval`. -/
theorem skewMonomialEval_def (ι : R →+* A) (x : A) :
    (skewMonomialEval ι x : (ℕ →₀ R) → A) = fun f ↦ f.sum fun m r ↦ ι r * x ^ m :=
  rfl

/-- Evaluation of `SkewPolynomial.skewMonomialEval` as a finitely supported sum. -/
theorem skewMonomialEval_apply (ι : R →+* A) (x : A) (f : ℕ →₀ R) :
    skewMonomialEval ι x f = f.sum fun m r ↦ ι r * x ^ m :=
  rfl

/-- Evaluation of `SkewPolynomial.skewMonomialEval` on `Finsupp.single` $m\; r$. -/
@[simp, grind =]
theorem skewMonomialEval_single (ι : R →+* A) (x : A) (m : ℕ) (r : R) :
    skewMonomialEval ι x (Finsupp.single m r) = ι r * x ^ m := by
  rw [skewMonomialEval_apply, Finsupp.sum_single_index (by simp)]

/-- Given a ring homomorphism $\iota : R \to A$, element $x \in A$, ring endomorphism
$\sigma : R \to R$, and additive map $\delta : R \to R$, `IsSkewPolynomialExtension` holds if
$\delta$ is a $\sigma$-derivation, `SkewPolynomial.skewMonomialEval` at $(\iota, x)$ is bijective,
and $x \iota(r) = \iota(\sigma(r)) x + \iota(\delta(r))$ for all $r \in R$. -/
def IsSkewPolynomialExtension (ι : R →+* A) (x : A) (σ : R →+* R) (δ : R →+ R) : Prop :=
  IsSkewDerivation σ δ ∧
    Function.Bijective (skewMonomialEval ι x) ∧
    ∀ r : R, x * ι r = ι (σ r) * x + ι (δ r)

/-- Definitional equation for `SkewPolynomial.IsSkewPolynomialExtension`. -/
theorem isSkewPolynomialExtension_def (ι : R →+* A) (x : A) (σ : R →+* R) (δ : R →+ R) :
    IsSkewPolynomialExtension ι x σ δ =
      (IsSkewDerivation σ δ ∧
        Function.Bijective (skewMonomialEval ι x) ∧
        ∀ r : R, x * ι r = ι (σ r) * x + ι (δ r)) :=
  rfl

/-- Unpacked conjunction characterizing `SkewPolynomial.IsSkewPolynomialExtension`. -/
@[grind =]
theorem isSkewPolynomialExtension_iff
    (ι : R →+* A) (x : A) (σ : R →+* R) (δ : R →+ R) :
    IsSkewPolynomialExtension ι x σ δ ↔
      IsSkewDerivation σ δ ∧
        Function.Bijective (skewMonomialEval ι x) ∧
        ∀ r : R, x * ι r = ι (σ r) * x + ι (δ r) :=
  Iff.rfl

/-- `IsSkewPolynomialExtension.IsDerivationType` holds if $(\iota, x, \sigma, \delta)$ is a skew
polynomial extension and $\sigma = \mathrm{id}_R$. -/
def IsSkewPolynomialExtension.IsDerivationType
    (ι : R →+* A) (x : A) (σ : R →+* R) (δ : R →+ R) : Prop :=
  IsSkewPolynomialExtension ι x σ δ ∧ σ = RingHom.id R

/-- Definitional equation for `SkewPolynomial.IsSkewPolynomialExtension.IsDerivationType`. -/
theorem IsSkewPolynomialExtension.isDerivationType_def
    (ι : R →+* A) (x : A) (σ : R →+* R) (δ : R →+ R) :
    IsSkewPolynomialExtension.IsDerivationType ι x σ δ =
      (IsSkewPolynomialExtension ι x σ δ ∧ σ = RingHom.id R) :=
  rfl

/-- Characterization of `SkewPolynomial.IsSkewPolynomialExtension.IsDerivationType`. -/
@[grind =]
theorem IsSkewPolynomialExtension.isDerivationType_iff
    (ι : R →+* A) (x : A) (σ : R →+* R) (δ : R →+ R) :
    IsSkewPolynomialExtension.IsDerivationType ι x σ δ ↔
      IsSkewPolynomialExtension ι x σ δ ∧ σ = RingHom.id R :=
  Iff.rfl

/-- `IsSkewPolynomialExtension.IsEndomorphismType` holds if $(\iota, x, \sigma, \delta)$ is a skew
polynomial extension and $\delta = 0$. -/
def IsSkewPolynomialExtension.IsEndomorphismType
    (ι : R →+* A) (x : A) (σ : R →+* R) (δ : R →+ R) : Prop :=
  IsSkewPolynomialExtension ι x σ δ ∧ δ = 0

/-- Definitional equation for `SkewPolynomial.IsSkewPolynomialExtension.IsEndomorphismType`. -/
theorem IsSkewPolynomialExtension.isEndomorphismType_def
    (ι : R →+* A) (x : A) (σ : R →+* R) (δ : R →+ R) :
    IsSkewPolynomialExtension.IsEndomorphismType ι x σ δ =
      (IsSkewPolynomialExtension ι x σ δ ∧ δ = 0) :=
  rfl

/-- Characterization of `SkewPolynomial.IsSkewPolynomialExtension.IsEndomorphismType`. -/
@[grind =]
theorem IsSkewPolynomialExtension.isEndomorphismType_iff
    (ι : R →+* A) (x : A) (σ : R →+* R) (δ : R →+ R) :
    IsSkewPolynomialExtension.IsEndomorphismType ι x σ δ ↔
      IsSkewPolynomialExtension ι x σ δ ∧ δ = 0 :=
  Iff.rfl

variable [MulSemiringAction (Multiplicative ℕ) R]

private lemma skewMonomialEval_cRingHom_X_eq (f : ℕ →₀ R) :
    skewMonomialEval (CRingHom (R := R)) (X : SkewPolynomial R) f =
      (toFinsuppLinearEquiv R).symm f := by
  dsimp [skewMonomialEval]
  rw [toFinsuppLinearEquiv_symm_apply]
  refine Finsupp.sum_congr fun m _ ↦ ?_
  rw [CRingHom_eq_C, C_mul_X_pow_eq_monomial]

/-- Mathlib's `SkewPolynomial` $R$ equipped with `SkewPolynomial.CRingHom`, `SkewPolynomial.X`,
`SkewPolynomial.φ`, and $0$ is a skew polynomial extension of endomorphism type. -/
theorem isEndomorphismType_cRingHom_X :
    IsSkewPolynomialExtension.IsEndomorphismType
      (CRingHom (R := R)) (X : SkewPolynomial R) (φ (R := R)) (0 : R →+ R) := by
  refine ⟨⟨IsSkewDerivation.zero _, ?_, fun r ↦ ?_⟩, rfl⟩
  · have heq : ⇑(skewMonomialEval (CRingHom (R := R)) (X : SkewPolynomial R)) =
        ⇑(toFinsuppLinearEquiv R).symm := funext skewMonomialEval_cRingHom_X_eq
    rw [heq]
    exact (toFinsuppLinearEquiv R).symm.bijective
  · rw [AddMonoidHom.zero_apply, map_zero, add_zero, X_mul_cRingHom]

/-- Mathlib's `SkewPolynomial` $R$ equipped with `SkewPolynomial.CRingHom`, `SkewPolynomial.X`,
`SkewPolynomial.φ`, and $0$ satisfies `SkewPolynomial.IsSkewPolynomialExtension`. -/
theorem isSkewPolynomialExtension_cRingHom_X :
    IsSkewPolynomialExtension
      (CRingHom (R := R)) (X : SkewPolynomial R) (φ (R := R)) (0 : R →+ R) :=
  isEndomorphismType_cRingHom_X.1

end SkewPolynomial

end SkewPolynomialExtensions

section SkewPolynomialShiftedExtensions

namespace SkewPolynomial

variable {R : Type*} [Ring R] [MulSemiringAction (Multiplicative ℕ) R]

/-- Monomial evaluation at $X + C(a)$ on `SkewPolynomial` $R$ is bijective for every $a \in R$. -/
theorem bijective_skewMonomialEval_cRingHom_X_add_C (a : R) :
    Function.Bijective (skewMonomialEval (CRingHom (R := R)) (X + C a : SkewPolynomial R)) := by
  let E := skewMonomialEval (CRingHom (R := R)) (X + C a : SkewPolynomial R)
  refine ⟨(injective_iff_map_eq_zero E).mpr fun f hf ↦ ?_, fun p ↦ ?_⟩
  · by_contra hf0
    have hne : f.support.Nonempty := Finsupp.support_nonempty_iff.mpr hf0
    have hM := Finset.max'_mem f.support hne
    have hcoeff : (E f).coeff (f.support.max' hne) = f (f.support.max' hne) := by
      rw [← toFinsuppLinearEquiv_apply, skewMonomialEval_apply, Finsupp.sum, map_sum,
        sum_apply, Finset.sum_eq_single (f.support.max' hne)]
      · rw [toFinsuppLinearEquiv_apply, CRingHom_eq_C, coeff_C_mul,
          coeff_X_add_C_pow_self, mul_one]
      · intro m hm hmM
        rw [toFinsuppLinearEquiv_apply, CRingHom_eq_C, coeff_C_mul,
          coeff_X_add_C_pow_of_lt a (lt_of_le_of_ne (Finset.le_max' f.support m hm) hmM), mul_zero]
      · exact fun hnot ↦ absurd hM hnot
    rw [hf, coeff_zero] at hcoeff
    exact (Finsupp.mem_support_iff.mp hM) hcoeff.symm
  · rw [← AddMonoidHom.mem_range]
    have hmon : ∀ n : ℕ, ∀ r : R, monomial n r ∈ E.range := fun n ↦
      Nat.strong_induction_on n fun n ih r ↦ by
        let q := monomial n r - E (Finsupp.single n r)
        have hq_supp : ∀ m ∈ q.support, m < n := fun m hm ↦ by
          by_contra hge
          refine (mem_support_iff.mp hm) ?_
          dsimp [q, E]
          rw [skewMonomialEval_single, CRingHom_eq_C, coeff_sub, coeff_C_mul, coeff_monomial]
          rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hlt
          · rw [ite_eq_left rfl, coeff_X_add_C_pow_self, mul_one, sub_self]
          · rw [ite_eq_right (Nat.ne_of_gt hlt), coeff_X_add_C_pow_of_lt a hlt,
              mul_zero, sub_zero]
        have hq_eq : ∑ m ∈ q.support, monomial m (q.coeff m) = q := by
          rw [← sum_eq_of_subset _ (fun _ ↦ monomial_zero_right _) (Finset.Subset.refl _),
            sum_monomial]
        have hq_mem : q ∈ E.range := by
          rw [← hq_eq]
          exact sum_mem fun m hm ↦ ih m (hq_supp m hm) (q.coeff m)
        rw [(sub_add_cancel (monomial n r) (E (Finsupp.single n r))).symm]
        exact E.range.add_mem hq_mem ⟨Finsupp.single n r, rfl⟩
    induction p using SkewMonoidAlgebra.induction_on with
    | zero => exact E.range.zero_mem
    | add p₁ p₂ hp₁ hp₂ => exact E.range.add_mem hp₁ hp₂
    | single m r => exact hmon (Multiplicative.toAdd m) r

/-- Shifting `SkewPolynomial.X` by `SkewPolynomial.C` applied to $a \in R$ in `SkewPolynomial` $R$
yields a skew polynomial extension with twisted inner $\sigma$-derivation
`SkewPolynomial.adSkewDerivation` for `SkewPolynomial.φ` and $a$. -/
theorem isSkewPolynomialExtension_cRingHom_X_add_C (a : R) :
    IsSkewPolynomialExtension (CRingHom (R := R)) (X + C a : SkewPolynomial R) (φ (R := R))
      (adSkewDerivation (φ (R := R)) a) := by
  refine ⟨isSkewDerivation_adSkewDerivation _ a,
    bijective_skewMonomialEval_cRingHom_X_add_C a, fun r ↦ ?_⟩
  simp only [CRingHom_eq_C, adSkewDerivation_apply, add_mul, mul_add, X_mul_C, ← C_mul, C_sub]
  abel

/-- When `SkewPolynomial.φ` equals `RingHom.id` on $R$, shifting `SkewPolynomial.X` by
`SkewPolynomial.C` applied to $a \in R$ in `SkewPolynomial` $R$ yields a skew polynomial extension
of derivation type with inner derivation $r \mapsto a r - r a$. -/
theorem isDerivationType_cRingHom_X_add_C (a : R) (hφ : (φ (R := R)) = RingHom.id R) :
    IsSkewPolynomialExtension.IsDerivationType (CRingHom (R := R)) (X + C a : SkewPolynomial R)
      (φ (R := R)) (adSkewDerivation (φ (R := R)) a) :=
  ⟨isSkewPolynomialExtension_cRingHom_X_add_C a, hφ⟩

/-- When `SkewPolynomial.φ` equals `RingHom.id` on a ring $R$, the twisted inner derivation
`SkewPolynomial.adSkewDerivation` associated to `SkewPolynomial.φ` and $a \in R$ is nonzero if and
only if $a$ is non-central ($a r \neq r a$ for some $r \in R$). -/
theorem adSkewDerivation_ne_zero_iff_of_eq_id (a : R) (hφ : (φ (R := R)) = RingHom.id R) :
    adSkewDerivation (φ (R := R)) a ≠ 0 ↔ ∃ r : R, a * r ≠ r * a := by
  rw [hφ]
  exact adSkewDerivation_id_ne_zero_iff a

end SkewPolynomial

end SkewPolynomialShiftedExtensions

section Witnesses

namespace SkewPolynomial

/-- Concrete witness separating `IsEndomorphismType` from `IsDerivationType` on the nontrivial
ring $\mathbb{Z} \times \mathbb{Z}$ with coordinate swap $\sigma(u, v) = (v, u)$:
`SkewPolynomial (ℤ × ℤ)` is an endomorphism-type skew polynomial extension that is neither of
derivation type ($\sigma \neq \mathrm{id}$) nor commutative ($X C(1, 0) \neq C(1, 0) X$). -/
theorem exists_isEndomorphismType_and_not_isDerivationType_intProd :
    ∃ (_ : MulSemiringAction (Multiplicative ℕ) (ℤ × ℤ)),
      IsSkewPolynomialExtension.IsEndomorphismType
        (CRingHom (R := ℤ × ℤ)) (X : SkewPolynomial (ℤ × ℤ)) (φ (R := ℤ × ℤ)) (0 : ℤ × ℤ →+ ℤ × ℤ) ∧
      ¬ IsSkewPolynomialExtension.IsDerivationType
        (CRingHom (R := ℤ × ℤ)) (X : SkewPolynomial (ℤ × ℤ)) (φ (R := ℤ × ℤ))
          (0 : ℤ × ℤ →+ ℤ × ℤ) ∧
      (X : SkewPolynomial (ℤ × ℤ)) * C (1, 0) ≠ C (1, 0) * (X : SkewPolynomial (ℤ × ℤ)) := by
  let σ : ℤ × ℤ →+* ℤ × ℤ := (RingEquiv.prodComm (R := ℤ) (S := ℤ)).toRingHom
  let _ : MulSemiringAction (Multiplicative ℕ) (ℤ × ℤ) := σ.powersMulSemiringAction
  have hφ : (φ (R := ℤ × ℤ)) (1, 0) = (0, 1) := by
    change (Multiplicative.ofAdd 1 : Multiplicative ℕ) • ((1 : ℤ), (0 : ℤ)) = (0, 1)
    rw [RingHom.powersMulSemiringAction_smul]
    rfl
  refine ⟨σ.powersMulSemiringAction, isEndomorphismType_cRingHom_X, fun hder ↦ ?_, fun hcomm ↦ ?_⟩
  · have h10 := congr_arg (fun f : ℤ × ℤ →+* ℤ × ℤ ↦ f (1, 0)) hder.2
    rw [hφ, RingHom.id_apply] at h10
    exact zero_ne_one (congr_arg Prod.fst h10)
  · rw [X_mul_C, hφ] at hcomm
    have hcoeff := congr_arg (fun p : SkewPolynomial (ℤ × ℤ) ↦ p.coeff 1) hcomm
    simp only [C_mul_X_eq_monomial, coeff_monomial, ↓reduceIte] at hcoeff
    exact zero_ne_one (congr_arg Prod.fst hcoeff)

/-- Concrete witness separating `IsDerivationType` from `IsEndomorphismType` on the nontrivial
matrix ring $M_2(\mathbb{Z})$ with trivial action $\sigma = \mathrm{id}$ and $a = E_{01}$:
shifting $X$ to $X + C(E_{01})$ yields a derivation-type skew polynomial extension with nonzero
inner derivation ($\delta(E_{11}) = E_{01} \neq 0$) that is not of endomorphism type. -/
theorem exists_isDerivationType_and_not_isEndomorphismType_matrix :
    ∃ (_ : MulSemiringAction (Multiplicative ℕ) (Matrix (Fin 2) (Fin 2) ℤ))
      (a : Matrix (Fin 2) (Fin 2) ℤ),
      IsSkewPolynomialExtension.IsDerivationType
        (CRingHom (R := Matrix (Fin 2) (Fin 2) ℤ))
        (X + C a : SkewPolynomial (Matrix (Fin 2) (Fin 2) ℤ))
        (φ (R := Matrix (Fin 2) (Fin 2) ℤ))
        (adSkewDerivation (φ (R := Matrix (Fin 2) (Fin 2) ℤ)) a) ∧
      ¬ IsSkewPolynomialExtension.IsEndomorphismType
        (CRingHom (R := Matrix (Fin 2) (Fin 2) ℤ))
        (X + C a : SkewPolynomial (Matrix (Fin 2) (Fin 2) ℤ))
        (φ (R := Matrix (Fin 2) (Fin 2) ℤ))
        (adSkewDerivation (φ (R := Matrix (Fin 2) (Fin 2) ℤ)) a) ∧
      adSkewDerivation (φ (R := Matrix (Fin 2) (Fin 2) ℤ)) a ≠ 0 := by
  let _ : MulSemiringAction (Multiplicative ℕ) (Matrix (Fin 2) (Fin 2) ℤ) :=
    (RingHom.id (Matrix (Fin 2) (Fin 2) ℤ)).powersMulSemiringAction
  have hφ : (φ (R := Matrix (Fin 2) (Fin 2) ℤ)) = RingHom.id (Matrix (Fin 2) (Fin 2) ℤ) := by
    ext M i j
    change ((Multiplicative.ofAdd 1 : Multiplicative ℕ) • M) i j = M i j
    rw [RingHom.powersMulSemiringAction_smul]
    rfl
  let a : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let b : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0
  have hne : adSkewDerivation (φ (R := Matrix (Fin 2) (Fin 2) ℤ)) a ≠ 0 := by
    rw [adSkewDerivation_ne_zero_iff_of_eq_id a hφ]
    refine ⟨b, fun hcomm ↦ ?_⟩
    have h01 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 1) hcomm
    simp [a, b, Matrix.mul_apply] at h01
  exact ⟨(RingHom.id (Matrix (Fin 2) (Fin 2) ℤ)).powersMulSemiringAction, a,
    isDerivationType_cRingHom_X_add_C a hφ, fun hendo ↦ hne hendo.2, hne⟩

end SkewPolynomial

end Witnesses
