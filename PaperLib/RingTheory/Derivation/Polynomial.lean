module

public import PaperLib.RingTheory.Derivation.Prime

/-!
# Differential Polynomial Rings, Universal Jet Algebras, and Vanishing Ideals

This module develops Ritt's free commutative differential polynomial algebras over differential
base extensions, universal differential evaluation, total-degree and jet-iteration calculus,
vanishing differential ideals, non-surjectivity and non-local-nilpotency obstructions, and concrete
separation witnesses over `ℚ`:

- **Jet derivations (`differentialX`, `coeffDerivation`, `differentialDeriv`,
  `differentialPolyDeriv`)**: unique `k`-derivation sending `C r ↦ C (d r)` and
  `X (i, n) ↦ X (i, n + 1)` above `differentialX R i = X (i, 0)`.
- **Evaluation & vanishing ideals (`differentialEval₂Hom`, `differentialAeval`,
  `vanishingDifferentialIdeal`)**: universal jet evaluation and vanishing kernels.
- **Degree bounds, universal properties & obstructions**: monomial/`pderiv` formulas, `totalDegree`
  bounds, `∃!` universal morphisms, differential-prime vanishing ideals, and non-surjectivity.

## Main declarations

- `MvPolynomial.differentialX`, `MvPolynomial.coeffDerivation`, `MvPolynomial.differentialDeriv`,
  `MvPolynomial.differentialPolyDeriv`: primary differential indeterminates and canonical jet
  derivations on `MvPolynomial (ι × ℕ) R`.
- `MvPolynomial.differentialEval₂Hom`, `MvPolynomial.differentialAeval`,
  `MvPolynomial.vanishingDifferentialIdeal`: differential evaluation morphisms and vanishing
  differential ideals.
- `MvPolynomial.differentialPolyDeriv_monomial`, `MvPolynomial.differentialDeriv_monomial`,
  `MvPolynomial.differentialPolyDeriv_eq_coeffDerivation_add_sum_vars_pderiv`,
  `MvPolynomial.totalDegree_differentialPolyDeriv_le`,
  `MvPolynomial.iterate_differentialPolyDeriv_C`, `MvPolynomial.iterate_differentialPolyDeriv_X`,
  `MvPolynomial.iterate_differentialPolyDeriv_differentialX`: monomial action, `pderiv` expansion,
  degree stability, and iterated jet formulas.
- `MvPolynomial.differentialEval₂Hom_differentialPolyDeriv`,
  `MvPolynomial.existsUnique_differential_ringHom`,
  `MvPolynomial.differentialAeval_differentialDeriv`,
  `MvPolynomial.existsUnique_differential_algHom`: intertwining and universal properties.
- `MvPolynomial.isDifferential_vanishingDifferentialIdeal`,
  `MvPolynomial.isDifferentialPrime_vanishingDifferentialIdeal`,
  `MvPolynomial.isPrimeDifferential_vanishingDifferentialIdeal`,
  `MvPolynomial.isKeigherSpecial_vanishingDifferentialIdeal`: differential prime, prime
  differential, and Keigher special properties of vanishing differential ideals.
- `MvPolynomial.not_surjective_differentialDeriv`,
  `MvPolynomial.not_forall_exists_iterate_differentialDeriv_eq_zero`: non-surjectivity and
  non-local-nilpotency of canonical jet derivations.
-/

@[expose] public section

namespace MvPolynomial

/-! ### Primary differential indeterminates and canonical jet derivations -/

section ExplicitRingDefs

/-- The $i$-th primary differential indeterminate $Y_i := X_{i, 0}$ in `MvPolynomial (ι × ℕ) R`. -/
noncomputable def differentialX (R : Type*) [CommSemiring R] {ι : Type*} (i : ι) :
    MvPolynomial (ι × ℕ) R :=
  MvPolynomial.X (i, 0)

/-- Definitional unfolding of `MvPolynomial.differentialX`. -/
theorem differentialX_def (R : Type*) [CommSemiring R] {ι : Type*} (i : ι) :
    differentialX R i = MvPolynomial.X (i, 0) :=
  rfl

/-- The relative differential-polynomial $R$-derivation
$D_{\iota, 0} : R\{Y_\iota\} \to R\{Y_\iota\}$ on `MvPolynomial (ι × ℕ) R`, vanishing on constants
from $R$ and shifting every jet variable $X_{i, n} \mapsto X_{i, n + 1}$. -/
noncomputable def differentialDeriv (R ι : Type*) [CommSemiring R] :
    Derivation R (MvPolynomial (ι × ℕ) R) (MvPolynomial (ι × ℕ) R) :=
  mkDerivation R fun p : ι × ℕ ↦ X (p.1, p.2 + 1)

/-- Definitional unfolding of `MvPolynomial.differentialDeriv` via `MvPolynomial.mkDerivation`. -/
theorem differentialDeriv_def (R ι : Type*) [CommSemiring R] :
    differentialDeriv R ι = mkDerivation R fun p : ι × ℕ ↦ X (p.1, p.2 + 1) :=
  rfl

/-- `MvPolynomial.differentialDeriv` vanishes on constants $C(r)$ ($r \in R$). -/
@[grind =]
theorem differentialDeriv_C (R ι : Type*) [CommSemiring R] (r : R) :
    differentialDeriv R ι (C r) = 0 :=
  derivation_C (differentialDeriv R ι) r

/-- `MvPolynomial.differentialDeriv` shifts jet variables $X_{i, n} \mapsto X_{i, n + 1}$. -/
@[simp, grind =]
theorem differentialDeriv_X (R ι : Type*) [CommSemiring R] (p : ι × ℕ) :
    differentialDeriv R ι (X p) = X (p.1, p.2 + 1) :=
  mkDerivation_X R (fun q : ι × ℕ ↦ X (q.1, q.2 + 1)) p

/-- `MvPolynomial.differentialDeriv` sends `differentialX R i` to $X_{i, 1}$. -/
@[simp]
theorem differentialDeriv_differentialX (R : Type*) [CommSemiring R] {ι : Type*} (i : ι) :
    differentialDeriv R ι (differentialX R i) = X (i, 1) :=
  differentialDeriv_X R ι (i, 0)

/-- Any $R$-derivation on `MvPolynomial (ι × ℕ) R` sending every $X_{i, n}$ to $X_{i, n + 1}$
equals `MvPolynomial.differentialDeriv R ι`. -/
theorem eq_differentialDeriv_of_X {R ι : Type*} [CommSemiring R]
    {D : Derivation R (MvPolynomial (ι × ℕ) R) (MvPolynomial (ι × ℕ) R)}
    (hX : ∀ p : ι × ℕ, D (X p) = X (p.1, p.2 + 1)) :
    D = differentialDeriv R ι :=
  derivation_ext fun p ↦ (hX p).trans (differentialDeriv_X R ι p).symm

end ExplicitRingDefs

section CoeffAndTwistedDeriv

variable {k R : Type*} [CommSemiring k] [CommSemiring R] [Algebra k R]

/-- The coefficient $k$-derivation $d_{\mathrm{coeff}}$ on `MvPolynomial σ R` induced by a
$k$-derivation $d : R \to R$, sending `monomial s r` to `monomial s (d r)` and vanishing on every
variable `X i`. -/
noncomputable def coeffDerivation (σ : Type*) (d : Derivation k R R) :
    Derivation k (MvPolynomial σ R) (MvPolynomial σ R) where
  toLinearMap :=
    (Finsupp.lsum k fun s : σ →₀ ℕ ↦ (monomial s).restrictScalars k ∘ₗ d.toLinearMap) ∘ₗ
      (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap.restrictScalars k
  map_one_eq_zero' := by
    have h0 : ((Finsupp.lsum k fun s : σ →₀ ℕ ↦ (monomial s).restrictScalars k ∘ₗ d.toLinearMap) ∘ₗ
        (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap.restrictScalars k)
        (monomial 0 (1 : R)) = monomial 0 (d 1) := sum_monomial_eq (by simp)
    rw [← C_1, C_apply, h0, d.map_one_eq_zero, monomial_zero]
  leibniz' P Q := by
    have hmon : ∀ (s : σ →₀ ℕ) (r : R),
        ((Finsupp.lsum k fun u : σ →₀ ℕ ↦ (monomial u).restrictScalars k ∘ₗ d.toLinearMap) ∘ₗ
          (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap.restrictScalars k) (monomial s r) =
          monomial s (d r) := fun _ _ ↦ sum_monomial_eq (by simp)
    induction P using MvPolynomial.induction_on' with
    | add P₁ P₂ h₁ h₂ =>
      simp only [add_mul, map_add, h₁, h₂, add_smul, smul_add]
      abel
    | monomial s₁ r₁ =>
      induction Q using MvPolynomial.induction_on' with
      | add Q₁ Q₂ hQ₁ hQ₂ =>
        simp only [mul_add, map_add, hQ₁, hQ₂, add_smul, smul_add]
        abel
      | monomial s₂ r₂ =>
        simp only [monomial_mul_monomial, hmon, d.leibniz, smul_eq_mul, map_add]
        rw [add_comm s₂ s₁, mul_comm r₂ (d r₁), add_comm]

/-- Underlying $k$-linear map characterization of `MvPolynomial.coeffDerivation`. -/
theorem coeffDerivation_def (σ : Type*) (d : Derivation k R R) :
    (coeffDerivation σ d).toLinearMap =
      (Finsupp.lsum k fun s : σ →₀ ℕ ↦ (monomial s).restrictScalars k ∘ₗ d.toLinearMap) ∘ₗ
        (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap.restrictScalars k :=
  rfl

/-- `MvPolynomial.coeffDerivation` applies $d$ to the coefficient of `monomial s r`. -/
@[simp, grind =]
theorem coeffDerivation_monomial (σ : Type*) (d : Derivation k R R) (s : σ →₀ ℕ) (r : R) :
    coeffDerivation σ d (monomial s r) = monomial s (d r) :=
  sum_monomial_eq (by simp)

/-- `MvPolynomial.coeffDerivation` maps constants $C(r)$ to $C(d(r))$. -/
@[simp, grind =]
theorem coeffDerivation_C (σ : Type*) (d : Derivation k R R) (r : R) :
    coeffDerivation σ d (C r) = C (d r) :=
  coeffDerivation_monomial σ d 0 r

/-- `MvPolynomial.coeffDerivation` vanishes on every variable $X_i$. -/
@[simp, grind =]
theorem coeffDerivation_X (σ : Type*) (d : Derivation k R R) (i : σ) :
    coeffDerivation σ d (X i) = 0 := by
  rw [X, coeffDerivation_monomial, d.map_one_eq_zero, monomial_zero]

/-- Coefficient-by-coefficient formula for `MvPolynomial.coeffDerivation`. -/
@[simp]
theorem coeff_coeffDerivation {σ : Type*} (d : Derivation k R R) (P : MvPolynomial σ R)
    (s : σ →₀ ℕ) :
    (coeffDerivation σ d P).coeff s = d (P.coeff s) := by
  induction P using MvPolynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, FunLike.coe_add, Pi.add_apply, h₁, h₂]
  | monomial u r =>
    classical
    simp only [coeffDerivation_monomial, coeff_monomial]
    split_ifs <;> simp

@[simp]
theorem constantCoeff_coeffDerivation {σ : Type*} (d : Derivation k R R) (P : MvPolynomial σ R) :
    constantCoeff (coeffDerivation σ d P) = d (constantCoeff P) := by
  rw [constantCoeff_eq, constantCoeff_eq, coeff_coeffDerivation]

/-- Applying `MvPolynomial.coeffDerivation` never increases total degree. -/
theorem totalDegree_coeffDerivation_le {σ : Type*} (d : Derivation k R R) (P : MvPolynomial σ R) :
    (coeffDerivation σ d P).totalDegree ≤ P.totalDegree := by
  classical
  refine totalDegree_le_of_support_subset fun s hs ↦ ?_
  rw [mem_support_iff] at hs ⊢
  rw [coeff_coeffDerivation] at hs
  exact fun h0 ↦ hs (by rw [h0, map_zero])

/-- The canonical differential-polynomial $k$-derivation
$D_{\iota, d} : R\{Y_\iota\} \to R\{Y_\iota\}$ on `MvPolynomial (ι × ℕ) R` associated to
$d : R \to R$, combining `coeffDerivation` with `(differentialDeriv R ι).restrictScalars k`. -/
noncomputable def differentialPolyDeriv (ι : Type*) (d : Derivation k R R) :
    Derivation k (MvPolynomial (ι × ℕ) R) (MvPolynomial (ι × ℕ) R) :=
  coeffDerivation (ι × ℕ) d + (differentialDeriv R ι).restrictScalars k

/-- Definitional decomposition of `MvPolynomial.differentialPolyDeriv`. -/
theorem differentialPolyDeriv_def (ι : Type*) (d : Derivation k R R) :
    differentialPolyDeriv ι d =
      coeffDerivation (ι × ℕ) d + (differentialDeriv R ι).restrictScalars k :=
  rfl

/-- `MvPolynomial.differentialPolyDeriv` maps constants $C(r)$ to $C(d(r))$. -/
@[simp, grind =]
theorem differentialPolyDeriv_C (ι : Type*) (d : Derivation k R R) (r : R) :
    differentialPolyDeriv ι d (C r) = C (d r) := by
  rw [differentialPolyDeriv_def, add_apply, coeffDerivation_C,
    Derivation.restrictScalars_apply, differentialDeriv_C, add_zero]

/-- `MvPolynomial.differentialPolyDeriv` shifts jet variables $X_{i, n} \mapsto X_{i, n + 1}$. -/
@[simp, grind =]
theorem differentialPolyDeriv_X (ι : Type*) (d : Derivation k R R) (p : ι × ℕ) :
    differentialPolyDeriv ι d (X p) = X (p.1, p.2 + 1) := by
  rw [differentialPolyDeriv_def, add_apply, coeffDerivation_X,
    Derivation.restrictScalars_apply, differentialDeriv_X, zero_add]

/-- `MvPolynomial.differentialPolyDeriv` sends `differentialX R i` to $X_{i, 1}$. -/
@[simp]
theorem differentialPolyDeriv_differentialX {ι : Type*} (d : Derivation k R R) (i : ι) :
    differentialPolyDeriv ι d (differentialX R i) = X (i, 1) :=
  differentialPolyDeriv_X ι d (i, 0)

/-- Any $k$-derivation on `MvPolynomial (ι × ℕ) R` sending $C(r) \mapsto C(d(r))$ and
$X_{i, n} \mapsto X_{i, n + 1}$ equals `MvPolynomial.differentialPolyDeriv ι d`. -/
theorem eq_differentialPolyDeriv_of_C_of_X {ι : Type*} {d : Derivation k R R}
    {D : Derivation k (MvPolynomial (ι × ℕ) R) (MvPolynomial (ι × ℕ) R)}
    (hC : ∀ r : R, D (C r) = C (d r)) (hX : ∀ p : ι × ℕ, D (X p) = X (p.1, p.2 + 1)) :
    D = differentialPolyDeriv ι d := by
  refine Derivation.ext fun P ↦ ?_
  induction P using MvPolynomial.induction_on with
  | C r => rw [hC, differentialPolyDeriv_C]
  | add P₁ P₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
  | mul_X P p ih =>
    rw [D.leibniz, (differentialPolyDeriv ι d).leibniz, ih, hX, differentialPolyDeriv_X]

/-- Existence and uniqueness of the canonical differential-polynomial $k$-derivation on
`MvPolynomial (ι × ℕ) R` extending $d : R \to R$ on constants and shifting jet variables. -/
theorem existsUnique_differentialPolyDeriv (ι : Type*) (d : Derivation k R R) :
    ∃! D : Derivation k (MvPolynomial (ι × ℕ) R) (MvPolynomial (ι × ℕ) R),
      (∀ r : R, D (C r) = C (d r)) ∧ ∀ p : ι × ℕ, D (X p) = X (p.1, p.2 + 1) :=
  ⟨differentialPolyDeriv ι d, ⟨differentialPolyDeriv_C ι d, differentialPolyDeriv_X ι d⟩,
    fun _ ⟨hC, hX⟩ ↦ eq_differentialPolyDeriv_of_C_of_X hC hX⟩

end CoeffAndTwistedDeriv

section ZeroBridge

/-- When $k = R$ and $d = 0$, `MvPolynomial.differentialPolyDeriv` specializes to
`MvPolynomial.differentialDeriv R ι`. -/
@[simp]
theorem differentialPolyDeriv_zero {R : Type*} [CommSemiring R] (ι : Type*) :
    differentialPolyDeriv ι (0 : Derivation R R R) = differentialDeriv R ι := by
  ext p
  rw [differentialPolyDeriv_X, differentialDeriv_X]

end ZeroBridge

/-! ### Differential evaluation morphisms and vanishing differential ideals -/

section Evaluation

variable {R S ι : Type*} [CommSemiring R] [CommSemiring S]

/-- Differential semiring evaluation
$\mathrm{ev}^{\mathrm{diff}}_{f, \delta, y} : R\{Y_\iota\} \to S$ along $f : R \to S$, a self-map
$\delta : S \to S$, and $y : \iota \to S$, sending $C(r) \mapsto f(r)$ and
$X_{i, n} \mapsto \delta^n(y_i)$. -/
noncomputable def differentialEval₂Hom (f : R →+* S) (δ : S → S) (y : ι → S) :
    MvPolynomial (ι × ℕ) R →+* S :=
  eval₂Hom f fun p : ι × ℕ ↦ δ^[p.2] (y p.1)

/-- Definitional unfolding of `MvPolynomial.differentialEval₂Hom`. -/
theorem differentialEval₂Hom_def (f : R →+* S) (δ : S → S) (y : ι → S) :
    differentialEval₂Hom f δ y = eval₂Hom f fun p : ι × ℕ ↦ δ^[p.2] (y p.1) :=
  rfl

/-- `MvPolynomial.differentialEval₂Hom` maps constants $C(r)$ to $f(r)$. -/
@[simp, grind =]
theorem differentialEval₂Hom_C (f : R →+* S) (δ : S → S) (y : ι → S) (r : R) :
    differentialEval₂Hom f δ y (C r) = f r :=
  eval₂Hom_C f _ r

/-- `MvPolynomial.differentialEval₂Hom` evaluates $X_{i, n}$ at $\delta^n(y_i)$. -/
@[simp, grind =]
theorem differentialEval₂Hom_X (f : R →+* S) (δ : S → S) (y : ι → S) (p : ι × ℕ) :
    differentialEval₂Hom f δ y (X p) = δ^[p.2] (y p.1) :=
  eval₂Hom_X' f _ p

/-- Evaluating `MvPolynomial.differentialEval₂Hom` at `differentialX R i` recovers $y_i$. -/
@[simp]
theorem differentialEval₂Hom_differentialX (f : R →+* S) (δ : S → S) (y : ι → S) (i : ι) :
    differentialEval₂Hom f δ y (differentialX R i) = y i :=
  differentialEval₂Hom_X f δ y (i, 0)

/-- Uniqueness of `MvPolynomial.differentialEval₂Hom` from its values on $C(r)$ and $X_{i, n}$. -/
theorem eq_differentialEval₂Hom_of_C_of_X {f : R →+* S} {δ : S → S} {y : ι → S}
    {Φ : MvPolynomial (ι × ℕ) R →+* S}
    (hC : ∀ r : R, Φ (C r) = f r) (hX : ∀ p : ι × ℕ, Φ (X p) = δ^[p.2] (y p.1)) :
    Φ = differentialEval₂Hom f δ y :=
  MvPolynomial.ringHom_ext (fun r ↦ (hC r).trans (differentialEval₂Hom_C f δ y r).symm)
    fun p ↦ (hX p).trans (differentialEval₂Hom_X f δ y p).symm

/-- Relative $R$-algebra differential evaluation
$\mathrm{aev}^{\mathrm{diff}}_{\delta, y} : R\{Y_\iota\} \to_R S$ into a commutative $R$-algebra $S$
equipped with an $R$-derivation $\delta : S \to S$, sending $X_{i, n} \mapsto \delta^n(y_i)$. -/
noncomputable def differentialAeval [Algebra R S] (δ : Derivation R S S) (y : ι → S) :
    MvPolynomial (ι × ℕ) R →ₐ[R] S :=
  aeval fun p : ι × ℕ ↦ (⇑δ)^[p.2] (y p.1)

/-- Definitional unfolding of `MvPolynomial.differentialAeval`. -/
theorem differentialAeval_def [Algebra R S] (δ : Derivation R S S) (y : ι → S) :
    differentialAeval δ y = aeval fun p : ι × ℕ ↦ (⇑δ)^[p.2] (y p.1) :=
  rfl

/-- `MvPolynomial.differentialAeval` evaluates $X_{i, n}$ at $\delta^n(y_i)$. -/
@[simp, grind =]
theorem differentialAeval_X [Algebra R S] (δ : Derivation R S S) (y : ι → S) (p : ι × ℕ) :
    differentialAeval δ y (X p) = (⇑δ)^[p.2] (y p.1) :=
  aeval_X _ p

/-- Evaluating `MvPolynomial.differentialAeval` at `differentialX R i` recovers $y_i$. -/
@[simp]
theorem differentialAeval_differentialX [Algebra R S] (δ : Derivation R S S) (y : ι → S) (i : ι) :
    differentialAeval δ y (differentialX R i) = y i :=
  differentialAeval_X δ y (i, 0)

/-- `MvPolynomial.differentialAeval` maps $C(r)$ via `algebraMap R S`. -/
@[grind =]
theorem differentialAeval_C [Algebra R S] (δ : Derivation R S S) (y : ι → S) (r : R) :
    differentialAeval δ y (C r) = algebraMap R S r :=
  aeval_C _ r

/-- Function-level bridge between `differentialAeval` and `differentialEval₂Hom`. -/
theorem coe_differentialAeval [Algebra R S] (δ : Derivation R S S) (y : ι → S) :
    ⇑(differentialAeval δ y) = ⇑(differentialEval₂Hom (algebraMap R S) δ y) :=
  rfl

/-- Underlying `RingHom` bridge between `differentialAeval` and `differentialEval₂Hom`. -/
theorem differentialAeval_toRingHom [Algebra R S] (δ : Derivation R S S) (y : ι → S) :
    (differentialAeval δ y).toRingHom = differentialEval₂Hom (algebraMap R S) δ y :=
  rfl

/-- The vanishing differential ideal
$I^{\mathrm{diff}}_\delta(y) := \ker(\mathrm{aev}^{\mathrm{diff}}_{\delta, y})$ of a family
$y : \iota \to S$ in `MvPolynomial (ι × ℕ) R` with respect to $\delta : S \to S$. -/
noncomputable def vanishingDifferentialIdeal [Algebra R S] (δ : Derivation R S S) (y : ι → S) :
    Ideal (MvPolynomial (ι × ℕ) R) :=
  RingHom.ker (differentialAeval δ y).toRingHom

/-- Definitional unfolding of `MvPolynomial.vanishingDifferentialIdeal`. -/
theorem vanishingDifferentialIdeal_def [Algebra R S] (δ : Derivation R S S) (y : ι → S) :
    vanishingDifferentialIdeal δ y = RingHom.ker (differentialAeval δ y).toRingHom :=
  rfl

/-- Membership in `vanishingDifferentialIdeal δ y` means `differentialAeval δ y P = 0`. -/
@[simp, grind =]
theorem mem_vanishingDifferentialIdeal_iff [Algebra R S] {δ : Derivation R S S} {y : ι → S}
    {P : MvPolynomial (ι × ℕ) R} :
    P ∈ vanishingDifferentialIdeal δ y ↔ differentialAeval δ y P = 0 :=
  RingHom.mem_ker

end Evaluation

/-! ### Monomial action, partial-derivative expansion, total degree, and iterated jets -/

section RelativeMonomialAndDegree

variable {R ι : Type*} [CommSemiring R]

/-- Explicit action of `MvPolynomial.differentialDeriv` on a monomial `monomial s r`:
$D_{\iota, 0}(C(r) X^s) = r \cdot \sum_{(i, n)} s_{i, n} X^{s - e_{i, n}} X_{i, n + 1}$. -/
theorem differentialDeriv_monomial (s : (ι × ℕ) →₀ ℕ) (r : R) :
    differentialDeriv R ι (monomial s r) =
      r • s.sum fun p e ↦ monomial (s - Finsupp.single p 1) (e : R) * X (p.1, p.2 + 1) := by
  rw [differentialDeriv_def, mkDerivation_monomial]
  rfl

/-- Intrinsic partial-derivative expansion of `MvPolynomial.differentialDeriv` over `P.vars`:
$D_{\iota, 0}(P) = \sum_{(i, n) \in \mathrm{vars}(P)} X_{i, n + 1}\, \partial_{i, n}(P)$. -/
theorem differentialDeriv_eq_sum_vars_pderiv (P : MvPolynomial (ι × ℕ) R) :
    differentialDeriv R ι P = ∑ p ∈ P.vars, X (p.1, p.2 + 1) * pderiv p P := by
  let D : Derivation R (MvPolynomial (ι × ℕ) R) (MvPolynomial (ι × ℕ) R) :=
    ∑ p ∈ P.vars, (X (p.1, p.2 + 1) : MvPolynomial (ι × ℕ) R) • pderiv p
  have hD : ∀ Q : MvPolynomial (ι × ℕ) R,
      D Q = ∑ p ∈ P.vars, X (p.1, p.2 + 1) * pderiv p Q := fun Q ↦ by
    change (D : MvPolynomial (ι × ℕ) R →ₗ[R] MvPolynomial (ι × ℕ) R) Q = _
    rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
    rfl
  refine (derivation_eq_of_forall_mem_vars fun q hq ↦ ?_).trans (hD P)
  classical
  rw [differentialDeriv_X, hD]
  simp only [pderiv_X, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hq,
    ↓reduceIte]

private lemma totalDegree_differentialDeriv_monomial_le (s : (ι × ℕ) →₀ ℕ) (r : R) :
    (differentialDeriv R ι (monomial s r)).totalDegree ≤ s.sum fun _ e ↦ e := by
  rw [differentialDeriv_monomial, Finsupp.smul_sum, Finsupp.sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun p hp ↦ ?_)
  have hle : Finsupp.single p 1 ≤ s :=
    Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp))
  have hrw : r • (monomial (s - Finsupp.single p 1) (s p : R) * X (p.1, p.2 + 1)) =
      monomial (s - Finsupp.single p 1 + Finsupp.single (p.1, p.2 + 1) 1) (r * (s p : R)) := by
    rw [X, monomial_mul_monomial, mul_one, smul_monomial, smul_eq_mul]
  rw [hrw]
  refine (totalDegree_monomial_le _ _).trans ?_
  change (s - Finsupp.single p 1 + Finsupp.single (p.1, p.2 + 1) 1).sum (fun _ e ↦ e) ≤
    s.sum fun _ e ↦ e
  have hsum₁ : (s - Finsupp.single p 1 + Finsupp.single (p.1, p.2 + 1) 1).sum (fun _ e ↦ e) =
      (s - Finsupp.single p 1).sum (fun _ e ↦ e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
  have hsum₂ : s.sum (fun _ e ↦ e) = (s - Finsupp.single p 1).sum (fun _ e ↦ e) + 1 := by
    conv_lhs => rw [← tsub_add_cancel_of_le hle]
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
  omega

/-- Applying `MvPolynomial.differentialDeriv` never increases total degree:
$\deg(D_{\iota, 0}(P)) \le \deg(P)$. -/
theorem totalDegree_differentialDeriv_le (P : MvPolynomial (ι × ℕ) R) :
    (differentialDeriv R ι P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  exact (totalDegree_differentialDeriv_monomial_le s (P.coeff s)).trans (le_totalDegree hs)

end RelativeMonomialAndDegree

section TwistedMonomialDegreeAndIterates

variable {k R ι : Type*} [CommSemiring k] [CommSemiring R] [Algebra k R]

/-- Explicit action of `MvPolynomial.differentialPolyDeriv` on a monomial `monomial s r`, summing
`monomial s (d r)` with the jet-shifted Leibniz sum over the support of $s$. -/
theorem differentialPolyDeriv_monomial (ι : Type*) (d : Derivation k R R)
    (s : (ι × ℕ) →₀ ℕ) (r : R) :
    differentialPolyDeriv ι d (monomial s r) =
      monomial s (d r) +
        r • s.sum fun p e ↦ monomial (s - Finsupp.single p 1) (e : R) * X (p.1, p.2 + 1) := by
  rw [differentialPolyDeriv_def, add_apply, coeffDerivation_monomial,
    Derivation.restrictScalars_apply, differentialDeriv_monomial]

/-- Intrinsic partial-derivative expansion of `MvPolynomial.differentialPolyDeriv`:
$D_{\iota, d}(P) = d_{\mathrm{coeff}}(P) + \sum_{(i, n) \in \mathrm{vars}(P)} X_{i, n + 1}\,
\partial_{i, n}(P)$. -/
theorem differentialPolyDeriv_eq_coeffDerivation_add_sum_vars_pderiv (ι : Type*)
    (d : Derivation k R R) (P : MvPolynomial (ι × ℕ) R) :
    differentialPolyDeriv ι d P =
      coeffDerivation (ι × ℕ) d P + ∑ p ∈ P.vars, X (p.1, p.2 + 1) * pderiv p P := by
  rw [differentialPolyDeriv_def, add_apply, Derivation.restrictScalars_apply,
    differentialDeriv_eq_sum_vars_pderiv]

/-- Applying `MvPolynomial.differentialPolyDeriv` never increases total degree:
$\deg(D_{\iota, d}(P)) \le \deg(P)$. -/
theorem totalDegree_differentialPolyDeriv_le (ι : Type*) (d : Derivation k R R)
    (P : MvPolynomial (ι × ℕ) R) :
    (differentialPolyDeriv ι d P).totalDegree ≤ P.totalDegree := by
  rw [differentialPolyDeriv_def, add_apply, Derivation.restrictScalars_apply]
  exact (totalDegree_add _ _).trans
    (max_le (totalDegree_coeffDerivation_le d P) (totalDegree_differentialDeriv_le P))

/-- Iterating `MvPolynomial.differentialPolyDeriv` preserves total degree bounds. -/
theorem totalDegree_iterate_differentialPolyDeriv_le (ι : Type*) (d : Derivation k R R)
    (m : ℕ) (P : MvPolynomial (ι × ℕ) R) :
    ((⇑(differentialPolyDeriv ι d))^[m] P).totalDegree ≤ P.totalDegree := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact (totalDegree_differentialPolyDeriv_le ι d _).trans ih

/-- Iterating `MvPolynomial.differentialPolyDeriv` $m$ times on $C(r)$ yields $C(d^m(r))$. -/
@[simp]
theorem iterate_differentialPolyDeriv_C (ι : Type*) (d : Derivation k R R) (m : ℕ) (r : R) :
    (⇑(differentialPolyDeriv ι d))^[m] (C r) = C ((⇑d)^[m] r) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, differentialPolyDeriv_C, Function.iterate_succ_apply']

/-- Iterating `MvPolynomial.differentialPolyDeriv` $m$ times shifts jet order by $m$:
$D_{\iota, d}^m(X_{i, n}) = X_{i, n + m}$. -/
@[simp]
theorem iterate_differentialPolyDeriv_X (ι : Type*) (d : Derivation k R R) (m : ℕ) (p : ι × ℕ) :
    (⇑(differentialPolyDeriv ι d))^[m] (X p) = X (p.1, p.2 + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, differentialPolyDeriv_X, Nat.add_assoc]

/-- Every jet variable $X_{i, m}$ is the $m$-th iterate of `MvPolynomial.differentialPolyDeriv` on
`differentialX R i`: $D_{\iota, d}^m(Y_i) = X_{i, m}$. -/
@[simp]
theorem iterate_differentialPolyDeriv_differentialX {ι : Type*} (d : Derivation k R R) (m : ℕ)
    (i : ι) :
    (⇑(differentialPolyDeriv ι d))^[m] (differentialX R i) = X (i, m) := by
  rw [differentialX_def, iterate_differentialPolyDeriv_X, Nat.zero_add]

end TwistedMonomialDegreeAndIterates

section RelativeIterates

/-- Iterating `MvPolynomial.differentialDeriv` preserves total degree bounds. -/
theorem totalDegree_iterate_differentialDeriv_le (R ι : Type*) [CommSemiring R]
    (m : ℕ) (P : MvPolynomial (ι × ℕ) R) :
    ((⇑(differentialDeriv R ι))^[m] P).totalDegree ≤ P.totalDegree := by
  rw [← differentialPolyDeriv_zero ι]
  exact totalDegree_iterate_differentialPolyDeriv_le ι (0 : Derivation R R R) m P

/-- Iterating `MvPolynomial.differentialDeriv` $m$ times shifts jet order by $m$:
$D_{\iota, 0}^m(X_{i, n}) = X_{i, n + m}$. -/
@[simp]
theorem iterate_differentialDeriv_X (R ι : Type*) [CommSemiring R] (m : ℕ) (p : ι × ℕ) :
    (⇑(differentialDeriv R ι))^[m] (X p) = X (p.1, p.2 + m) := by
  rw [← differentialPolyDeriv_zero ι, iterate_differentialPolyDeriv_X]

/-- Every jet variable $X_{i, m}$ is the $m$-th iterate of `MvPolynomial.differentialDeriv` on
`differentialX R i`: $D_{\iota, 0}^m(Y_i) = X_{i, m}$. -/
@[simp]
theorem iterate_differentialDeriv_differentialX (R : Type*) [CommSemiring R] {ι : Type*} (m : ℕ)
    (i : ι) :
    (⇑(differentialDeriv R ι))^[m] (differentialX R i) = X (i, m) := by
  rw [← differentialPolyDeriv_zero ι, iterate_differentialPolyDeriv_differentialX]

end RelativeIterates

/-! ### Intertwining and universal property of differential polynomial rings -/

section UniversalProperty

variable {k R S ι : Type*} [CommSemiring k] [CommSemiring R] [Algebra k R] [CommSemiring S]

/-- When $f : R \to S$ intertwines $f \circ d = \delta \circ f$ for a $k$-derivation
$\delta : S \to S$, `MvPolynomial.differentialEval₂Hom f δ y` intertwines
`differentialPolyDeriv ι d` with $\delta$. -/
theorem differentialEval₂Hom_differentialPolyDeriv [Algebra k S]
    {d : Derivation k R R} {δ : Derivation k S S} {f : R →+* S}
    (hf : ∀ r : R, f (d r) = δ (f r)) (y : ι → S) (P : MvPolynomial (ι × ℕ) R) :
    differentialEval₂Hom f δ y (differentialPolyDeriv ι d P) =
      δ (differentialEval₂Hom f δ y P) := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [differentialPolyDeriv_C, differentialEval₂Hom_C, differentialEval₂Hom_C, hf]
  | add P₁ P₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
  | mul_X P p ih =>
    rw [(differentialPolyDeriv ι d).leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      ih, differentialPolyDeriv_X, differentialEval₂Hom_X, differentialEval₂Hom_X,
      Function.iterate_succ_apply', map_mul, δ.leibniz, smul_eq_mul, smul_eq_mul,
      differentialEval₂Hom_X]

/-- Iterated intertwining of `MvPolynomial.differentialEval₂Hom` with
`(differentialPolyDeriv ι d)^[m]`. -/
theorem differentialEval₂Hom_iterate_differentialPolyDeriv [Algebra k S]
    {d : Derivation k R R} {δ : Derivation k S S} {f : R →+* S}
    (hf : ∀ r : R, f (d r) = δ (f r)) (y : ι → S) (m : ℕ) (P : MvPolynomial (ι × ℕ) R) :
    differentialEval₂Hom f δ y ((⇑(differentialPolyDeriv ι d))^[m] P) =
      (⇑δ)^[m] (differentialEval₂Hom f δ y P) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      differentialEval₂Hom_differentialPolyDeriv hf, ih]

/-- Uniqueness of differential semiring evaluation: any $\Phi : R\{Y_\iota\} \to S$ agreeing with
$f$ on constants, mapping $Y_i \mapsto y_i$, and intertwining `differentialPolyDeriv ι d` with
$\delta$ equals `differentialEval₂Hom f δ y`. -/
theorem eq_differentialEval₂Hom_of_intertwine {d : Derivation k R R} {δ : S → S}
    {f : R →+* S} {y : ι → S} {Φ : MvPolynomial (ι × ℕ) R →+* S}
    (hC : ∀ r : R, Φ (C r) = f r) (hY : ∀ i : ι, Φ (differentialX R i) = y i)
    (hD : ∀ P : MvPolynomial (ι × ℕ) R, Φ (differentialPolyDeriv ι d P) = δ (Φ P)) :
    Φ = differentialEval₂Hom f δ y := by
  have hiter : ∀ (m : ℕ) (P : MvPolynomial (ι × ℕ) R),
      Φ ((⇑(differentialPolyDeriv ι d))^[m] P) = δ^[m] (Φ P) := fun m P ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hD, ih]
  refine eq_differentialEval₂Hom_of_C_of_X hC fun ⟨i, n⟩ ↦ ?_
  rw [← iterate_differentialPolyDeriv_differentialX d n i, hiter, hY]

/-- Universal property of the differential polynomial semiring over a twisted differential base:
given $d : R \to R$, $\delta : S \to S$, $f : R \to S$ with $f \circ d = \delta \circ f$, and
$y : \iota \to S$, there exists a unique semiring homomorphism $\Phi : R\{Y_\iota\} \to S$
extending $f$, sending $Y_i \mapsto y_i$, and intertwining $D_{\iota, d}$ with $\delta$. -/
theorem existsUnique_differential_ringHom [Algebra k S]
    {d : Derivation k R R} {δ : Derivation k S S} {f : R →+* S}
    (hf : ∀ r : R, f (d r) = δ (f r)) (y : ι → S) :
    ∃! Φ : MvPolynomial (ι × ℕ) R →+* S,
      (∀ r : R, Φ (C r) = f r) ∧
        (∀ i : ι, Φ (differentialX R i) = y i) ∧
        ∀ P : MvPolynomial (ι × ℕ) R, Φ (differentialPolyDeriv ι d P) = δ (Φ P) :=
  ⟨differentialEval₂Hom f δ y,
    ⟨differentialEval₂Hom_C f δ y, differentialEval₂Hom_differentialX f δ y,
      differentialEval₂Hom_differentialPolyDeriv hf y⟩,
    fun _ ⟨hC, hY, hD⟩ ↦ eq_differentialEval₂Hom_of_intertwine hC hY hD⟩

end UniversalProperty

section RelativeUniversalProperty

variable {R S ι : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]

/-- `MvPolynomial.differentialAeval δ y` intertwines `differentialDeriv R ι` with $\delta$. -/
@[simp]
theorem differentialAeval_differentialDeriv (δ : Derivation R S S) (y : ι → S)
    (P : MvPolynomial (ι × ℕ) R) :
    differentialAeval δ y (differentialDeriv R ι P) = δ (differentialAeval δ y P) := by
  have hf : ∀ r : R, algebraMap R S ((0 : Derivation R R R) r) = δ (algebraMap R S r) := fun r ↦ by
    rw [zero_apply, map_zero, δ.map_algebraMap]
  rw [← differentialPolyDeriv_zero ι]
  exact differentialEval₂Hom_differentialPolyDeriv hf y P

/-- Iterated intertwining of `differentialAeval` with `(differentialDeriv R ι)^[m]`. -/
theorem differentialAeval_iterate_differentialDeriv (δ : Derivation R S S) (y : ι → S)
    (m : ℕ) (P : MvPolynomial (ι × ℕ) R) :
    differentialAeval δ y ((⇑(differentialDeriv R ι))^[m] P) =
      (⇑δ)^[m] (differentialAeval δ y P) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      differentialAeval_differentialDeriv, ih]

/-- Uniqueness of relative $R$-algebra differential evaluation: any $\Psi : R\{Y_\iota\} \to_R S$
sending $Y_i \mapsto y_i$ and intertwining `differentialDeriv R ι` with $\delta$ equals
`MvPolynomial.differentialAeval δ y`. -/
theorem eq_differentialAeval_of_intertwine {δ : Derivation R S S} {y : ι → S}
    {Ψ : MvPolynomial (ι × ℕ) R →ₐ[R] S}
    (hY : ∀ i : ι, Ψ (differentialX R i) = y i)
    (hD : ∀ P : MvPolynomial (ι × ℕ) R, Ψ (differentialDeriv R ι P) = δ (Ψ P)) :
    Ψ = differentialAeval δ y := by
  apply AlgHom.toRingHom_injective
  change Ψ.toRingHom = (differentialAeval δ y).toRingHom
  rw [differentialAeval_toRingHom]
  refine eq_differentialEval₂Hom_of_intertwine (d := (0 : Derivation R R R)) (fun r ↦ ?_) hY
    fun P ↦ ?_
  · exact algHom_C Ψ r
  · rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, differentialPolyDeriv_zero]
    exact hD P

/-- Relative $R$-algebra universal property of the differential polynomial semiring: for every
$R$-derivation $\delta : S \to S$ and family $y : \iota \to S$, there exists a unique $R$-algebra
homomorphism $\Psi : R\{Y_\iota\} \to_R S$ sending $Y_i \mapsto y_i$ and intertwining
`differentialDeriv R ι` with $\delta$. -/
theorem existsUnique_differential_algHom (δ : Derivation R S S) (y : ι → S) :
    ∃! Ψ : MvPolynomial (ι × ℕ) R →ₐ[R] S,
      (∀ i : ι, Ψ (differentialX R i) = y i) ∧
        ∀ P : MvPolynomial (ι × ℕ) R, Ψ (differentialDeriv R ι P) = δ (Ψ P) :=
  ⟨differentialAeval δ y,
    ⟨differentialAeval_differentialX δ y, differentialAeval_differentialDeriv δ y⟩,
    fun _ ⟨hY, hD⟩ ↦ eq_differentialAeval_of_intertwine hY hD⟩

end RelativeUniversalProperty

/-! ### Vanishing differential ideals, primality, and radicality -/

section TwistedVanishingKer

/-- For any twisted differential evaluation `differentialEval₂Hom f δ y` intertwining
$f \circ d = \delta \circ f$, its kernel is a `(differentialPolyDeriv ι d)`-differential ideal. -/
theorem isDifferential_ker_differentialEval₂Hom {k R S ι : Type*} [CommSemiring k]
    [CommSemiring R] [Algebra k R] [CommSemiring S] [Algebra k S]
    {d : Derivation k R R} {δ : Derivation k S S} {f : R →+* S}
    (hf : ∀ r : R, f (d r) = δ (f r)) (y : ι → S) :
    (RingHom.ker (differentialEval₂Hom f δ y)).IsDifferential (differentialPolyDeriv ι d) := by
  rw [Ideal.isDifferential_iff]
  intro P hP
  rw [RingHom.mem_ker] at hP ⊢
  rw [differentialEval₂Hom_differentialPolyDeriv hf, hP, map_zero]

end TwistedVanishingKer

section VanishingIdeals

variable {R S ι : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]

/-- `MvPolynomial.vanishingDifferentialIdeal δ y` is a `(differentialDeriv R ι)`-differential
ideal of `MvPolynomial (ι × ℕ) R`. -/
theorem isDifferential_vanishingDifferentialIdeal (δ : Derivation R S S) (y : ι → S) :
    (vanishingDifferentialIdeal δ y).IsDifferential (differentialDeriv R ι) := by
  rw [Ideal.isDifferential_iff]
  intro P hP
  rw [mem_vanishingDifferentialIdeal_iff] at hP ⊢
  rw [differentialAeval_differentialDeriv, hP, map_zero]

/-- The differential core of `vanishingDifferentialIdeal δ y` equals itself. -/
@[simp]
theorem differentialCore_vanishingDifferentialIdeal (δ : Derivation R S S) (y : ι → S) :
    (vanishingDifferentialIdeal δ y).differentialCore (differentialDeriv R ι) =
      vanishingDifferentialIdeal δ y :=
  Ideal.differentialCore_eq_self_iff.mpr (isDifferential_vanishingDifferentialIdeal δ y)

/-- `Ideal.differentialSpan (differentialDeriv R ι) s` lies in `vanishingDifferentialIdeal δ y` if
and only if every generator in $s$ vanishes at $y$. -/
theorem differentialSpan_le_vanishingDifferentialIdeal_iff (δ : Derivation R S S) (y : ι → S)
    (s : Set (MvPolynomial (ι × ℕ) R)) :
    Ideal.differentialSpan (differentialDeriv R ι) s ≤ vanishingDifferentialIdeal δ y ↔
      s ⊆ vanishingDifferentialIdeal δ y :=
  Ideal.differentialSpan_le_iff (isDifferential_vanishingDifferentialIdeal δ y)

/-- Over a domain $S$, `MvPolynomial.vanishingDifferentialIdeal δ y` is a prime ideal (hence a
differential prime ideal of `(MvPolynomial (ι × ℕ) R, differentialDeriv R ι)`). -/
theorem isPrime_vanishingDifferentialIdeal [IsDomain S] (δ : Derivation R S S) (y : ι → S) :
    (vanishingDifferentialIdeal δ y).IsPrime := by
  rw [vanishingDifferentialIdeal_def]
  exact RingHom.ker_isPrime (differentialAeval δ y).toRingHom

/-- Over a domain $S$, `MvPolynomial.vanishingDifferentialIdeal δ y` is a radical ideal. -/
theorem isRadical_vanishingDifferentialIdeal [IsDomain S] (δ : Derivation R S S) (y : ι → S) :
    (vanishingDifferentialIdeal δ y).IsRadical :=
  (isPrime_vanishingDifferentialIdeal δ y).isRadical

/-- Over a domain $S$, `vanishingDifferentialIdeal δ y` equals its own radical. -/
@[simp]
theorem radical_vanishingDifferentialIdeal [IsDomain S] (δ : Derivation R S S) (y : ι → S) :
    (vanishingDifferentialIdeal δ y).radical = vanishingDifferentialIdeal δ y :=
  (isRadical_vanishingDifferentialIdeal δ y).radical

/-- Over a domain $S$, `vanishingDifferentialIdeal δ y` is a differential prime ideal of
`(MvPolynomial (ι × ℕ) R, differentialDeriv R ι)`. -/
theorem isDifferentialPrime_vanishingDifferentialIdeal [IsDomain S] (δ : Derivation R S S)
    (y : ι → S) :
    (vanishingDifferentialIdeal δ y).IsDifferentialPrime (differentialDeriv R ι) :=
  Ideal.isDifferentialPrime_iff.mpr
    ⟨isPrime_vanishingDifferentialIdeal δ y, isDifferential_vanishingDifferentialIdeal δ y⟩

/-- Over a domain $S$, `vanishingDifferentialIdeal δ y` is a prime differential ideal. -/
theorem isPrimeDifferential_vanishingDifferentialIdeal [IsDomain S] (δ : Derivation R S S)
    (y : ι → S) :
    (vanishingDifferentialIdeal δ y).IsPrimeDifferential (differentialDeriv R ι) :=
  (isDifferentialPrime_vanishingDifferentialIdeal δ y).isPrimeDifferential

/-- Over a domain $S$, `vanishingDifferentialIdeal δ y` is a Keigher special differential ideal. -/
theorem isKeigherSpecial_vanishingDifferentialIdeal [IsDomain S] (δ : Derivation R S S)
    (y : ι → S) :
    (vanishingDifferentialIdeal δ y).IsKeigherSpecial (differentialDeriv R ι) :=
  (isDifferentialPrime_vanishingDifferentialIdeal δ y).isKeigherSpecial

/-- Over a domain $S$, the Keigher $\sharp$-closure of `vanishingDifferentialIdeal δ y` equals
itself. -/
@[simp]
theorem keigherClosure_vanishingDifferentialIdeal [IsDomain S] (δ : Derivation R S S)
    (y : ι → S) :
    (vanishingDifferentialIdeal δ y).keigherClosure (differentialDeriv R ι) =
      vanishingDifferentialIdeal δ y :=
  (isDifferentialPrime_vanishingDifferentialIdeal δ y).keigherClosure_eq_self

end VanishingIdeals

/-! ### Non-surjectivity and non-local-nilpotency of canonical jet derivations -/

section RelativeNonSurjectivity

variable {R ι : Type*} [CommSemiring R]

/-- The constant coefficient of `differentialDeriv R ι P` vanishes for all $P$. -/
@[simp]
theorem constantCoeff_differentialDeriv (P : MvPolynomial (ι × ℕ) R) :
    constantCoeff (differentialDeriv R ι P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P₁ P₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, add_zero]
  | mul_X P p _ =>
    rw [(differentialDeriv R ι).leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      differentialDeriv_X, constantCoeff_X, constantCoeff_X, mul_zero, zero_mul, add_zero]

/-- Over a nontrivial commutative semiring $R$, $1 \notin \mathrm{im}(D_{\iota, 0})$. -/
theorem one_notMem_range_differentialDeriv [Nontrivial R] :
    (1 : MvPolynomial (ι × ℕ) R) ∉ Set.range (differentialDeriv R ι) := by
  rintro ⟨P, hP⟩
  have hc := congrArg constantCoeff hP
  rw [constantCoeff_differentialDeriv, map_one] at hc
  exact zero_ne_one hc

/-- Over a nontrivial commutative semiring $R$, `differentialDeriv R ι` is not surjective. -/
theorem not_surjective_differentialDeriv [Nontrivial R] :
    ¬ Function.Surjective (differentialDeriv R ι) :=
  fun hsurj ↦ one_notMem_range_differentialDeriv (hsurj 1)

/-- Over a nontrivial commutative semiring $R$, no iterate of `differentialDeriv R ι` kills
`differentialX R i₀`. -/
theorem iterate_differentialDeriv_differentialX_ne_zero [Nontrivial R] (i₀ : ι) (m : ℕ) :
    (⇑(differentialDeriv R ι))^[m] (differentialX R i₀) ≠ 0 := by
  rw [iterate_differentialDeriv_differentialX]
  exact X_ne_zero (i₀, m)

/-- Over a nontrivial commutative semiring $R$ and nonempty $\iota$,
`MvPolynomial.differentialDeriv R ι` is not locally nilpotent. -/
theorem not_forall_exists_iterate_differentialDeriv_eq_zero [Nontrivial R] [Nonempty ι] :
    ¬ ∀ P : MvPolynomial (ι × ℕ) R, ∃ m : ℕ, (⇑(differentialDeriv R ι))^[m] P = 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  intro hnil
  obtain ⟨m, hm⟩ := hnil (differentialX R i₀)
  exact iterate_differentialDeriv_differentialX_ne_zero i₀ m hm

end RelativeNonSurjectivity

section TwistedConstantCoeffAndNonNilpotency

variable {k R ι : Type*} [CommSemiring k] [CommSemiring R] [Algebra k R]

/-- Constant coefficients intertwine `differentialPolyDeriv ι d` with $d : R \to R$. -/
@[simp]
theorem constantCoeff_differentialPolyDeriv (ι : Type*) (d : Derivation k R R)
    (P : MvPolynomial (ι × ℕ) R) :
    constantCoeff (differentialPolyDeriv ι d P) = d (constantCoeff P) := by
  rw [differentialPolyDeriv_def, add_apply, Derivation.restrictScalars_apply, map_add,
    constantCoeff_coeffDerivation, constantCoeff_differentialDeriv, add_zero]

/-- Over a nontrivial commutative semiring $R$, no iterate of `differentialPolyDeriv ι d` kills
`differentialX R i₀`. -/
theorem iterate_differentialPolyDeriv_differentialX_ne_zero [Nontrivial R]
    (d : Derivation k R R) (i₀ : ι) (m : ℕ) :
    (⇑(differentialPolyDeriv ι d))^[m] (differentialX R i₀) ≠ 0 := by
  rw [iterate_differentialPolyDeriv_differentialX]
  exact X_ne_zero (i₀, m)

/-- Over a nontrivial commutative semiring $R$ and nonempty $\iota$,
`MvPolynomial.differentialPolyDeriv ι d` is not locally nilpotent. -/
theorem not_forall_exists_iterate_differentialPolyDeriv_eq_zero [Nontrivial R] [Nonempty ι]
    (d : Derivation k R R) :
    ¬ ∀ P : MvPolynomial (ι × ℕ) R, ∃ m : ℕ, (⇑(differentialPolyDeriv ι d))^[m] P = 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  intro hnil
  obtain ⟨m, hm⟩ := hnil (differentialX R i₀)
  exact iterate_differentialPolyDeriv_differentialX_ne_zero d i₀ m hm

end TwistedConstantCoeffAndNonNilpotency

/-! ### Concrete separation and non-vacuity witnesses over `ℚ` -/

section ConcreteWitnesses

/-- Evaluating `MvPolynomial (Unit × ℕ) ℚ` into `(Polynomial ℚ, Polynomial.derivative')` at
$y = t$ (`Polynomial.X`) annihilates $X_{(), 1} - 1$ because $\frac{d}{dt}(t) = 1$. -/
theorem sub_one_mem_vanishingDifferentialIdeal_unit_rat :
    (X ((), 1) - 1 : MvPolynomial (Unit × ℕ) ℚ) ∈
      vanishingDifferentialIdeal
        (Polynomial.derivative' : Derivation ℚ (Polynomial ℚ) (Polynomial ℚ))
        (fun _ : Unit ↦ Polynomial.X) := by
  rw [mem_vanishingDifferentialIdeal_iff, map_sub, map_one, differentialAeval_X]
  simp

/-- Evaluating `MvPolynomial (Unit × ℕ) ℚ` into `(Polynomial ℚ, Polynomial.derivative')` at
$y = t$ (`Polynomial.X`) does not annihilate $X_{(), 1} - Y_{()}$ because $1 - t \ne 0$ in
$\mathbb{Q}[t]$. -/
theorem sub_differentialX_notMem_vanishingDifferentialIdeal_unit_rat :
    (X ((), 1) - differentialX ℚ () : MvPolynomial (Unit × ℕ) ℚ) ∉
      vanishingDifferentialIdeal
        (Polynomial.derivative' : Derivation ℚ (Polynomial ℚ) (Polynomial ℚ))
        (fun _ : Unit ↦ Polynomial.X) := by
  rw [mem_vanishingDifferentialIdeal_iff, map_sub, differentialAeval_X,
    differentialAeval_differentialX]
  intro h
  have hc := congrArg (Polynomial.eval (0 : ℚ)) h
  simp at hc

/-- The vanishing differential ideal of $y = t$ in `MvPolynomial (Unit × ℕ) ℚ` is nonzero. -/
theorem vanishingDifferentialIdeal_unit_rat_ne_bot :
    vanishingDifferentialIdeal
        (Polynomial.derivative' : Derivation ℚ (Polynomial ℚ) (Polynomial ℚ))
        (fun _ : Unit ↦ Polynomial.X) ≠ ⊥ := by
  intro hbot
  have hmem := sub_one_mem_vanishingDifferentialIdeal_unit_rat
  rw [hbot, Ideal.mem_bot] at hmem
  have hc := congrArg constantCoeff hmem
  simp at hc

/-- The vanishing differential ideal of $y = t$ in `MvPolynomial (Unit × ℕ) ℚ` is proper. -/
theorem vanishingDifferentialIdeal_unit_rat_ne_top :
    vanishingDifferentialIdeal
        (Polynomial.derivative' : Derivation ℚ (Polynomial ℚ) (Polynomial ℚ))
        (fun _ : Unit ↦ Polynomial.X) ≠ ⊤ :=
  (isPrime_vanishingDifferentialIdeal
    (Polynomial.derivative' : Derivation ℚ (Polynomial ℚ) (Polynomial ℚ))
    (fun _ : Unit ↦ Polynomial.X)).ne_top

/-- Multi-variable witness on `MvPolynomial (Fin 2 × ℕ) ℚ`: evaluating into
`(Polynomial ℚ, Polynomial.derivative')` at $y = (t, t^2)$ annihilates $X_{1, 1} - 2 Y_0$ because
$\frac{d}{dt}(t^2) = 2 t$. -/
theorem quadJetRel_mem_vanishingDifferentialIdeal_fin_two_rat :
    (X (1, 1) - C 2 * differentialX ℚ 0 : MvPolynomial (Fin 2 × ℕ) ℚ) ∈
      vanishingDifferentialIdeal
        (Polynomial.derivative' : Derivation ℚ (Polynomial ℚ) (Polynomial ℚ))
        ![Polynomial.X, Polynomial.X ^ 2] := by
  rw [mem_vanishingDifferentialIdeal_iff, map_sub, map_mul, differentialAeval_X,
    differentialAeval_C, differentialAeval_differentialX]
  simp only [Function.iterate_one, Matrix.cons_val_one, Matrix.cons_val_zero,
    Polynomial.derivative'_apply, Polynomial.derivative_X_pow, Nat.cast_ofNat, Nat.add_one_sub_one,
    pow_one, Polynomial.algebraMap_eq, Polynomial.C_ofNat]
  ring

/-- Multi-variable non-membership witness on `MvPolynomial (Fin 2 × ℕ) ℚ`: evaluating into
`(Polynomial ℚ, Polynomial.derivative')` at $y = (t, t^2)$ does not annihilate $X_{1, 1} - Y_1$
because $2 t - t^2 \ne 0$ in $\mathbb{Q}[t]$. -/
theorem linearSub_notMem_vanishingDifferentialIdeal_fin_two_rat :
    (X (1, 1) - differentialX ℚ 1 : MvPolynomial (Fin 2 × ℕ) ℚ) ∉
      vanishingDifferentialIdeal
        (Polynomial.derivative' : Derivation ℚ (Polynomial ℚ) (Polynomial ℚ))
        ![Polynomial.X, Polynomial.X ^ 2] := by
  rw [mem_vanishingDifferentialIdeal_iff, map_sub, differentialAeval_X,
    differentialAeval_differentialX]
  intro h
  have hc := congrArg (Polynomial.eval (1 : ℚ)) h
  norm_num [Function.iterate_one] at hc

/-- Nonzero base-derivation witness on `MvPolynomial (Fin 2 × ℕ) (Polynomial ℚ)` over
$d = \frac{d}{dt}$: differentiating $C(t) Y_0$ via `differentialPolyDeriv` produces both the
coefficient-derivative term $Y_0$ and the jet-shifted term $C(t) X_{0, 1}$. -/
theorem differentialPolyDeriv_twisted_poly_rat :
    differentialPolyDeriv (Fin 2)
        (Polynomial.derivative' : Derivation ℚ (Polynomial ℚ) (Polynomial ℚ))
        (C Polynomial.X * differentialX (Polynomial ℚ) 0) =
      differentialX (Polynomial ℚ) 0 + C Polynomial.X * X (0, 1) := by
  rw [(differentialPolyDeriv (Fin 2)
      (Polynomial.derivative' : Derivation ℚ (Polynomial ℚ) (Polynomial ℚ))).leibniz,
    smul_eq_mul, smul_eq_mul, differentialPolyDeriv_C, differentialPolyDeriv_differentialX,
    Polynomial.derivative'_apply, Polynomial.derivative_X, map_one, mul_one, add_comm]

end ConcreteWitnesses

end MvPolynomial
