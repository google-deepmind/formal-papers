module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Darboux Polynomials, Exponential Factors, and Darboux First Integrals

General $n$-dimensional definitions for Darboux integrability theory of polynomial vector fields on
`MvPolynomial σ R` and real differential systems on `σ → ℝ` (`Fintype σ`):

- `PaperLib.MvPolynomial.vectorFieldDeriv`: the formal derivation
  $\mathcal{X} = \sum_i X_i \partial_i$ determined by a polynomial vector field
  $X : \sigma \to R[\sigma]$.
- `PaperLib.MvPolynomial.IsDarbouxPoly`, `PaperLib.MvPolynomial.IsPolyFirstIntegral`,
  `PaperLib.MvPolynomial.IsExpFactor`: Darboux polynomials $\mathcal{X}(f) = K f$ with polynomial
  cofactor $K$, polynomial first integrals $\mathcal{X}(f) = 0$, and algebraic exponential factors
  $(g, h, L)$ satisfying $h \ne 0$, $\mathrm{IsRelPrime}\ g\ h$, and
  $\mathcal{X}(g) h - g \mathcal{X}(h) = L h^2$ (valid for polynomial vector fields of arbitrary
  degree).
- `PaperLib.MvPolynomial.hasFDerivAt_eval`: explicit Fréchet derivative of multivariate polynomial
  evaluation over a nontrivially normed field.
- Real differentiable counterparts on subsets/loci and along ODE trajectories:
  `PaperLib.Dynamics.realPolyVectorField`, `PaperLib.Dynamics.IsPolyVectorFieldTrajectory`,
  `PaperLib.Dynamics.darbouxFactorPow`, `PaperLib.Dynamics.expFactorVal`,
  `PaperLib.Dynamics.darbouxFunction`, `PaperLib.Dynamics.expFactorVal_hasFDerivAt`,
  `PaperLib.Dynamics.darbouxFactorPow_hasFDerivAt`,
  `PaperLib.Dynamics.darbouxFunction_hasFDerivAt`, and
  `PaperLib.Dynamics.IsPolyVectorFieldFirstIntegralOn`.

## Main declarations

- `PaperLib.MvPolynomial.vectorFieldDeriv`, `PaperLib.MvPolynomial.vectorFieldDeriv_def`,
  `PaperLib.MvPolynomial.vectorFieldDeriv_apply`, `PaperLib.MvPolynomial.vectorFieldDeriv_X`,
  `PaperLib.MvPolynomial.vectorFieldDeriv_C`, `PaperLib.MvPolynomial.vectorFieldDeriv_one`,
  `PaperLib.MvPolynomial.vectorFieldDeriv_mul`, `PaperLib.MvPolynomial.vectorFieldDeriv_pow`,
  `PaperLib.MvPolynomial.eval_vectorFieldDeriv`: polynomial vector-field derivation and Leibniz
  API.
- `PaperLib.MvPolynomial.IsDarbouxPoly`, `PaperLib.MvPolynomial.isDarbouxPoly_def`,
  `PaperLib.MvPolynomial.isDarbouxPoly_iff`, `PaperLib.MvPolynomial.IsPolyFirstIntegral`,
  `PaperLib.MvPolynomial.isPolyFirstIntegral_def`,
  `PaperLib.MvPolynomial.isPolyFirstIntegral_iff`: algebraic Darboux polynomials and polynomial
  first integrals.
- `PaperLib.MvPolynomial.IsExpFactor`, `PaperLib.MvPolynomial.isExpFactor_def`,
  `PaperLib.MvPolynomial.isExpFactor_iff`, `PaperLib.MvPolynomial.IsExpFactor.relPrime`,
  `PaperLib.MvPolynomial.IsExpFactor.ne_zero`,
  `PaperLib.MvPolynomial.IsExpFactor.deriv_eq`, `PaperLib.MvPolynomial.isExpFactor_one_iff`:
  algebraic exponential factors $E = \exp(g / h)$ with polynomial cofactor $L$.
- `PaperLib.MvPolynomial.hasFDerivAt_eval`: Fréchet derivative of multivariate polynomial
  evaluation in terms of formal partial derivatives `MvPolynomial.pderiv`.
- `PaperLib.Dynamics.realPolyVectorField`, `PaperLib.Dynamics.realPolyVectorField_def`,
  `PaperLib.Dynamics.realPolyVectorField_apply`, `PaperLib.Dynamics.IsPolyVectorFieldTrajectory`,
  `PaperLib.Dynamics.darbouxFactorPow`, `PaperLib.Dynamics.expFactorVal`,
  `PaperLib.Dynamics.darbouxFunction`, `PaperLib.Dynamics.darbouxFunction_def`,
  `PaperLib.Dynamics.darbouxFunction_apply`, `PaperLib.Dynamics.expFactorVal_hasFDerivAt`,
  `PaperLib.Dynamics.darbouxFactorPow_hasFDerivAt`,
  `PaperLib.Dynamics.darbouxFunction_hasFDerivAt`,
  `PaperLib.Dynamics.IsPolyVectorFieldFirstIntegralOn`: real evaluation of polynomial vector
  fields, Darboux functions $\prod |f_i|^{\lambda_i} \prod \exp(g_j / h_j)^{\mu_j}$, exact
  directional-derivative formulas along trajectories and points, and first integrals.

## References

- J. Llibre and X. Zhang, *Darboux theory of integrability in $\mathbb{C}^n$ taking into account
  the multiplicity*, J. Differential Equations (2009), DOI `10.1016/j.jde.2008.07.020`.
- M. J. Prelle and M. F. Singer, *Elementary first integrals of differential equations*,
  Trans. Amer. Math. Soc. (1983), DOI `10.1090/s0002-9947-1983-0704611-x`.
- F. Dumortier, J. Llibre, and J. C. Artés, *Qualitative Theory of Planar Differential Systems*,
  Universitext, Springer (2006), DOI `10.1007/978-3-540-32902-2`.
* Jia Jiao, Shuangling Yang, Qingjian Zhou, Kaiyin Huang, *On a simple model for describing
  convection of the rotating fluid: integrability, bifurcations and global dynamics*,
  arXiv:2102.06549 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

section CommRing

variable {R σ : Type*} [CommRing R] [Fintype σ]

/-- The formal derivation $\mathcal{X}(f) = \sum_{i \in \sigma} X_i \frac{\partial f}{\partial x_i}$
on `MvPolynomial σ R` induced by a polynomial vector field `X : σ → MvPolynomial σ R`. -/
noncomputable def vectorFieldDeriv (X : σ → _root_.MvPolynomial σ R) :
    Derivation R (_root_.MvPolynomial σ R) (_root_.MvPolynomial σ R) :=
  ∑ i : σ, X i • pderiv i

lemma vectorFieldDeriv_def (X : σ → _root_.MvPolynomial σ R) :
    vectorFieldDeriv X = ∑ i : σ, X i • pderiv i := by
  rfl

lemma vectorFieldDeriv_apply (X : σ → _root_.MvPolynomial σ R) (f : _root_.MvPolynomial σ R) :
    vectorFieldDeriv X f = ∑ i : σ, X i * pderiv i f := by
  have hlin : (↑(∑ i : σ, X i • pderiv i :
      Derivation R (_root_.MvPolynomial σ R) (_root_.MvPolynomial σ R)) :
      _root_.MvPolynomial σ R →ₗ[R] _root_.MvPolynomial σ R) =
      ∑ i : σ, (↑(X i • pderiv i :
        Derivation R (_root_.MvPolynomial σ R) (_root_.MvPolynomial σ R)) :
        _root_.MvPolynomial σ R →ₗ[R] _root_.MvPolynomial σ R) :=
    Derivation.coe_sum_linearMap Finset.univ (fun i ↦ X i • pderiv i)
  have happ := congrArg (fun L : _root_.MvPolynomial σ R →ₗ[R] _root_.MvPolynomial σ R ↦ L f) hlin
  rw [LinearMap.sum_apply] at happ
  refine happ.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  change (X i • pderiv i) f = X i * pderiv i f
  simp [smul_eq_mul]

@[simp]
lemma vectorFieldDeriv_X (X : σ → _root_.MvPolynomial σ R) (j : σ) :
    vectorFieldDeriv X (_root_.MvPolynomial.X j) = X j := by
  classical
  rw [vectorFieldDeriv_apply]
  refine (Finset.sum_eq_single j (fun i _ hi ↦ ?_) (fun hj ↦ ?_)).trans ?_
  · rw [pderiv_X_of_ne hi.symm, mul_zero]
  · exact False.elim (hj (Finset.mem_univ j))
  · rw [pderiv_X_self, mul_one]

lemma vectorFieldDeriv_C (X : σ → _root_.MvPolynomial σ R) (c : R) :
    vectorFieldDeriv X (C c) = 0 :=
  (vectorFieldDeriv X).map_algebraMap c

lemma vectorFieldDeriv_one (X : σ → _root_.MvPolynomial σ R) :
    vectorFieldDeriv X 1 = 0 :=
  (vectorFieldDeriv X).map_one_eq_zero

lemma vectorFieldDeriv_mul (X : σ → _root_.MvPolynomial σ R)
    (f g : _root_.MvPolynomial σ R) :
    vectorFieldDeriv X (f * g) = vectorFieldDeriv X f * g + f * vectorFieldDeriv X g := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_comm, mul_comm g]

lemma vectorFieldDeriv_pow (X : σ → _root_.MvPolynomial σ R) (f : _root_.MvPolynomial σ R)
    (n : ℕ) :
    vectorFieldDeriv X (f ^ n) = C (n : R) * (f ^ (n - 1) * vectorFieldDeriv X f) := by
  rw [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, C_eq_natCast]

@[simp]
lemma vectorFieldDeriv_zero :
    vectorFieldDeriv (0 : σ → _root_.MvPolynomial σ R) = 0 := by
  ext f
  simp [vectorFieldDeriv_apply]

lemma vectorFieldDeriv_add (X Y : σ → _root_.MvPolynomial σ R) :
    vectorFieldDeriv (X + Y) = vectorFieldDeriv X + vectorFieldDeriv Y := by
  ext f
  simp [vectorFieldDeriv_apply, add_mul, Finset.sum_add_distrib]

lemma vectorFieldDeriv_neg (X : σ → _root_.MvPolynomial σ R) :
    vectorFieldDeriv (-X) = -vectorFieldDeriv X := by
  ext f
  simp [vectorFieldDeriv_apply, Finset.sum_neg_distrib]

lemma vectorFieldDeriv_sub (X Y : σ → _root_.MvPolynomial σ R) :
    vectorFieldDeriv (X - Y) = vectorFieldDeriv X - vectorFieldDeriv Y := by
  ext f
  simp [vectorFieldDeriv_apply, sub_mul, Finset.sum_sub_distrib]

lemma vectorFieldDeriv_smul (c : _root_.MvPolynomial σ R) (X : σ → _root_.MvPolynomial σ R) :
    vectorFieldDeriv (fun i ↦ c * X i) = c • vectorFieldDeriv X := by
  ext f
  simp [vectorFieldDeriv_apply, Finset.mul_sum, mul_assoc]

/-- Evaluating $\mathcal{X}(f)$ at a point $x \in R^\sigma$. -/
lemma eval_vectorFieldDeriv (X : σ → _root_.MvPolynomial σ R) (f : _root_.MvPolynomial σ R)
    (x : σ → R) :
    eval x (vectorFieldDeriv X f) = ∑ i : σ, eval x (X i) * eval x (pderiv i f) := by
  simp [vectorFieldDeriv_apply]

/-- A polynomial $f \in R[\sigma]$ is a *Darboux polynomial* of `X` with polynomial cofactor `K`
if $\mathcal{X}(f) = K f$. Nonzeroness ($f \ne 0$), nonconstancy ($0 < f.\mathrm{totalDegree}$),
irreducibility, and cofactor degree bounds are intentionally omitted so they can be added at
theorem call sites. -/
def IsDarbouxPoly (X : σ → _root_.MvPolynomial σ R) (f K : _root_.MvPolynomial σ R) : Prop :=
  vectorFieldDeriv X f = K * f

lemma isDarbouxPoly_def (X : σ → _root_.MvPolynomial σ R) (f K : _root_.MvPolynomial σ R) :
    IsDarbouxPoly X f K = (vectorFieldDeriv X f = K * f) := by
  rfl

@[simp, grind =]
lemma isDarbouxPoly_iff (X : σ → _root_.MvPolynomial σ R) (f K : _root_.MvPolynomial σ R) :
    IsDarbouxPoly X f K ↔ vectorFieldDeriv X f = K * f :=
  Iff.rfl

/-- Equivalence transfer for `IsDarbouxPoly` when scaling the vector field by `c`. -/
lemma isDarbouxPoly_smul_iff {c : _root_.MvPolynomial σ R} (X : σ → _root_.MvPolynomial σ R)
    (f K : _root_.MvPolynomial σ R) :
    IsDarbouxPoly (fun i ↦ c * X i) f (c * K) ↔
      c * vectorFieldDeriv X f = c * (K * f) := by
  simp [vectorFieldDeriv_apply, Finset.mul_sum, mul_assoc]

/-- A polynomial $f \in R[\sigma]$ is a *polynomial first integral* of `X` if
$\mathcal{X}(f) = 0$. Nonzeroness ($f \ne 0$) and nonconstancy ($0 < f.\mathrm{totalDegree}$) are
intentionally omitted so they can be added at theorem call sites. -/
def IsPolyFirstIntegral (X : σ → _root_.MvPolynomial σ R) (f : _root_.MvPolynomial σ R) : Prop :=
  vectorFieldDeriv X f = 0

lemma isPolyFirstIntegral_def (X : σ → _root_.MvPolynomial σ R) (f : _root_.MvPolynomial σ R) :
    IsPolyFirstIntegral X f = (vectorFieldDeriv X f = 0) := by
  rfl

@[simp, grind =]
lemma isPolyFirstIntegral_iff (X : σ → _root_.MvPolynomial σ R) (f : _root_.MvPolynomial σ R) :
    IsPolyFirstIntegral X f ↔ vectorFieldDeriv X f = 0 :=
  Iff.rfl

/-- Every polynomial first integral is a Darboux polynomial with cofactor `0`. -/
lemma isPolyFirstIntegral_iff_isDarbouxPoly_zero (X : σ → _root_.MvPolynomial σ R)
    (f : _root_.MvPolynomial σ R) :
    IsPolyFirstIntegral X f ↔ IsDarbouxPoly X f 0 := by
  simp

/-- An algebraic *exponential factor* $\exp(g / h)$ of `X` with cofactor `L`: $g$ and $h$ are
relatively prime in $R[\sigma]$, $h \ne 0$, and the quotient-rule identity
$\mathcal{X}(g) h - g \mathcal{X}(h) = L h^2$ holds. Consistent with `IsDarbouxPoly` and
`IsPolyFirstIntegral`, cofactor degree bounds (such as `L.totalDegree ≤ d - 1` where
$d = \max_i \deg X_i$) and nonconstancy of $g / h$ (e.g. `¬ ∃ c : R, g = C c * h` or
`0 < (g + h).totalDegree`) are intentionally omitted so `IsExpFactor` applies to polynomial vector
fields of arbitrary degree and side conditions can be added at theorem call sites. -/
def IsExpFactor (X : σ → _root_.MvPolynomial σ R) (g h L : _root_.MvPolynomial σ R) : Prop :=
  IsRelPrime g h ∧ h ≠ 0 ∧
    vectorFieldDeriv X g * h - g * vectorFieldDeriv X h = L * h ^ 2

lemma isExpFactor_def (X : σ → _root_.MvPolynomial σ R) (g h L : _root_.MvPolynomial σ R) :
    IsExpFactor X g h L =
      (IsRelPrime g h ∧ h ≠ 0 ∧
        vectorFieldDeriv X g * h - g * vectorFieldDeriv X h = L * h ^ 2) := by
  rfl

@[grind =]
lemma isExpFactor_iff (X : σ → _root_.MvPolynomial σ R) (g h L : _root_.MvPolynomial σ R) :
    IsExpFactor X g h L ↔
      IsRelPrime g h ∧ h ≠ 0 ∧
        vectorFieldDeriv X g * h - g * vectorFieldDeriv X h = L * h ^ 2 :=
  Iff.rfl

lemma IsExpFactor.relPrime {X : σ → _root_.MvPolynomial σ R} {g h L : _root_.MvPolynomial σ R}
    (hExp : IsExpFactor X g h L) : IsRelPrime g h :=
  hExp.1

lemma IsExpFactor.ne_zero {X : σ → _root_.MvPolynomial σ R} {g h L : _root_.MvPolynomial σ R}
    (hExp : IsExpFactor X g h L) : h ≠ 0 :=
  hExp.2.1

lemma IsExpFactor.deriv_eq {X : σ → _root_.MvPolynomial σ R} {g h L : _root_.MvPolynomial σ R}
    (hExp : IsExpFactor X g h L) :
    vectorFieldDeriv X g * h - g * vectorFieldDeriv X h = L * h ^ 2 :=
  hExp.2.2

/-- Over a nontrivial commutative ring, a polynomial exponential factor `exp(g / 1)` simplifies
to `vectorFieldDeriv X g = L`. -/
lemma isExpFactor_one_iff [Nontrivial R] (X : σ → _root_.MvPolynomial σ R)
    (g L : _root_.MvPolynomial σ R) :
    IsExpFactor X g 1 L ↔ vectorFieldDeriv X g = L := by
  simp [isExpFactor_iff, isRelPrime_one_right]

end CommRing

section NormedField

/-- Explicit Fréchet derivative of multivariate polynomial evaluation `y ↦ eval y p` at
`x : σ → 𝕜` in terms of formal partial derivatives `MvPolynomial.pderiv`. -/
theorem hasFDerivAt_eval {𝕜 σ : Type*} [NontriviallyNormedField 𝕜] [Fintype σ]
    (p : _root_.MvPolynomial σ 𝕜) (x : σ → 𝕜) :
    HasFDerivAt (fun y : σ → 𝕜 ↦ _root_.MvPolynomial.eval y p)
      (∑ j : σ, _root_.MvPolynomial.eval x (_root_.MvPolynomial.pderiv j p) •
        (ContinuousLinearMap.proj j : (σ → 𝕜) →L[𝕜] 𝕜)) x := by
  classical
  induction p using _root_.MvPolynomial.induction_on with
  | C a =>
    have h0 : (∑ j : σ, _root_.MvPolynomial.eval x (_root_.MvPolynomial.pderiv j (C a)) •
        (ContinuousLinearMap.proj j : (σ → 𝕜) →L[𝕜] 𝕜)) = 0 := by
      simp
    have hfun : (fun y : σ → 𝕜 ↦ _root_.MvPolynomial.eval y (C a)) = fun _ ↦ a :=
      funext fun y ↦ eval_C a
    rw [h0, hfun]
    exact hasFDerivAt_const a x
  | add p q hp hq =>
    have hsum :
        (∑ j : σ, _root_.MvPolynomial.eval x (_root_.MvPolynomial.pderiv j (p + q)) •
            (ContinuousLinearMap.proj j : (σ → 𝕜) →L[𝕜] 𝕜)) =
          (∑ j : σ, _root_.MvPolynomial.eval x (_root_.MvPolynomial.pderiv j p) •
            (ContinuousLinearMap.proj j : (σ → 𝕜) →L[𝕜] 𝕜)) +
            (∑ j : σ, _root_.MvPolynomial.eval x (_root_.MvPolynomial.pderiv j q) •
              (ContinuousLinearMap.proj j : (σ → 𝕜) →L[𝕜] 𝕜)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [add_smul]
    have hfun : (fun y : σ → 𝕜 ↦ _root_.MvPolynomial.eval y (p + q)) =
        (fun y : σ → 𝕜 ↦ _root_.MvPolynomial.eval y p) +
          (fun y : σ → 𝕜 ↦ _root_.MvPolynomial.eval y q) :=
      funext fun y ↦ eval_add
    rw [hsum, hfun]
    exact hp.add hq
  | mul_X p j hp =>
    have hX : HasFDerivAt (fun y : σ → 𝕜 ↦ y j)
        (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : σ ↦ 𝕜) j) x :=
      (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : σ ↦ 𝕜) j).hasFDerivAt
    have hmul := hp.mul hX
    have heq :
        (∑ i : σ, _root_.MvPolynomial.eval x (_root_.MvPolynomial.pderiv i (p * X j)) •
            (ContinuousLinearMap.proj i : (σ → 𝕜) →L[𝕜] 𝕜)) =
          _root_.MvPolynomial.eval x p • ContinuousLinearMap.proj j +
            x j • ∑ i : σ, _root_.MvPolynomial.eval x (_root_.MvPolynomial.pderiv i p) •
              (ContinuousLinearMap.proj i : (σ → 𝕜) →L[𝕜] 𝕜) := by
      ext v
      simp only [_root_.sum_apply, _root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
      have hpd : ∀ i : σ, _root_.MvPolynomial.eval x (_root_.MvPolynomial.pderiv i (p * X j)) =
          _root_.MvPolynomial.eval x p * (if j = i then 1 else 0) +
            x j * _root_.MvPolynomial.eval x (_root_.MvPolynomial.pderiv i p) := by
        intro i
        rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
          eval_X, pderiv_X, Pi.single_apply]
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji]
      simp_rw [hpd]
      calc
        ∑ i : σ, (_root_.MvPolynomial.eval x p * (if j = i then 1 else 0) +
            x j * _root_.MvPolynomial.eval x (_root_.MvPolynomial.pderiv i p)) * v i
          = (∑ i : σ, if j = i then _root_.MvPolynomial.eval x p * v i else 0) +
              ∑ i : σ, x j *
                (_root_.MvPolynomial.eval x (_root_.MvPolynomial.pderiv i p) * v i) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs <;> ring
        _ = _root_.MvPolynomial.eval x p * v j +
              ∑ i : σ, x j *
                (_root_.MvPolynomial.eval x (_root_.MvPolynomial.pderiv i p) * v i) := by
            simp
    have hfun : (fun y : σ → 𝕜 ↦ _root_.MvPolynomial.eval y (p * X j)) =
        (fun y : σ → 𝕜 ↦ _root_.MvPolynomial.eval y p) * (fun y : σ → 𝕜 ↦ y j) :=
      funext fun y ↦ by simp
    rw [heq, hfun]
    exact hmul

end NormedField

end PaperLib.MvPolynomial

namespace PaperLib.Dynamics

section RealDarboux

open _root_.MvPolynomial PaperLib.MvPolynomial

variable {σ : Type*}

/-- The real polynomial vector field $x \mapsto (X_i(x))_{i \in \sigma}$ on `σ → ℝ`. -/
noncomputable def realPolyVectorField (X : σ → _root_.MvPolynomial σ ℝ) (x : σ → ℝ) : σ → ℝ :=
  fun i ↦ _root_.MvPolynomial.eval x (X i)

lemma realPolyVectorField_def (X : σ → _root_.MvPolynomial σ ℝ) (x : σ → ℝ) :
    realPolyVectorField X x = fun i ↦ _root_.MvPolynomial.eval x (X i) := by
  rfl

@[simp, grind =]
lemma realPolyVectorField_apply (X : σ → _root_.MvPolynomial σ ℝ) (x : σ → ℝ) (i : σ) :
    realPolyVectorField X x i = _root_.MvPolynomial.eval x (X i) := by
  rfl

/-- An integral curve $\gamma : \mathbb{R} \to \mathbb{R}^\sigma$ of the polynomial vector field
`X` on a set `I : Set ℝ`: at every $t \in I$, $\gamma'(t) = X(\gamma(t))$. -/
def IsPolyVectorFieldTrajectory (X : σ → _root_.MvPolynomial σ ℝ) (γ : ℝ → σ → ℝ)
    (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt γ (realPolyVectorField X (γ t)) t

lemma isPolyVectorFieldTrajectory_def (X : σ → _root_.MvPolynomial σ ℝ) (γ : ℝ → σ → ℝ)
    (I : Set ℝ) :
    IsPolyVectorFieldTrajectory X γ I =
      (∀ t ∈ I, HasDerivAt γ (realPolyVectorField X (γ t)) t) := by
  rfl

@[grind =]
lemma isPolyVectorFieldTrajectory_iff (X : σ → _root_.MvPolynomial σ ℝ) (γ : ℝ → σ → ℝ)
    (I : Set ℝ) :
    IsPolyVectorFieldTrajectory X γ I ↔
      ∀ t ∈ I, HasDerivAt γ (realPolyVectorField X (γ t)) t :=
  Iff.rfl

/-- Real Darboux factor power $|f(x)|^\lambda$ on `σ → ℝ`. -/
noncomputable def darbouxFactorPow (f : _root_.MvPolynomial σ ℝ) (lam : ℝ) (x : σ → ℝ) : ℝ :=
  |_root_.MvPolynomial.eval x f| ^ lam

lemma darbouxFactorPow_def (f : _root_.MvPolynomial σ ℝ) (lam : ℝ) (x : σ → ℝ) :
    darbouxFactorPow f lam x = |_root_.MvPolynomial.eval x f| ^ lam := by
  rfl

@[simp]
lemma darbouxFactorPow_apply (f : _root_.MvPolynomial σ ℝ) (lam : ℝ) (x : σ → ℝ) :
    darbouxFactorPow f lam x = |_root_.MvPolynomial.eval x f| ^ lam := by
  rfl

/-- Real exponential factor $\exp(g(x) / h(x))^\mu$ on `σ → ℝ`. -/
noncomputable def expFactorVal (g h : _root_.MvPolynomial σ ℝ) (mu : ℝ) (x : σ → ℝ) : ℝ :=
  (Real.exp (_root_.MvPolynomial.eval x g / _root_.MvPolynomial.eval x h)) ^ mu

lemma expFactorVal_def (g h : _root_.MvPolynomial σ ℝ) (mu : ℝ) (x : σ → ℝ) :
    expFactorVal g h mu x =
      (Real.exp (_root_.MvPolynomial.eval x g / _root_.MvPolynomial.eval x h)) ^ mu := by
  rfl

@[simp]
lemma expFactorVal_apply (g h : _root_.MvPolynomial σ ℝ) (mu : ℝ) (x : σ → ℝ) :
    expFactorVal g h mu x =
      (Real.exp (_root_.MvPolynomial.eval x g / _root_.MvPolynomial.eval x h)) ^ mu := by
  rfl

/-- A real Darboux-type function
$G(x) = \prod_{i \in \iota} |f_i(x)|^{\lambda_i} \prod_{j \in \kappa} \exp(g_j(x) / h_j(x))^{\mu_j}$
for finite collections of polynomials `(f, lam)` and `(g, h, mu)`. -/
noncomputable def darbouxFunction {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → _root_.MvPolynomial σ ℝ) (lam : ι → ℝ)
    (g h : κ → _root_.MvPolynomial σ ℝ) (mu : κ → ℝ) (x : σ → ℝ) : ℝ :=
  (∏ i : ι, darbouxFactorPow (f i) (lam i) x) *
    (∏ j : κ, expFactorVal (g j) (h j) (mu j) x)

lemma darbouxFunction_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → _root_.MvPolynomial σ ℝ) (lam : ι → ℝ)
    (g h : κ → _root_.MvPolynomial σ ℝ) (mu : κ → ℝ) (x : σ → ℝ) :
    darbouxFunction f lam g h mu x =
      (∏ i : ι, darbouxFactorPow (f i) (lam i) x) *
        (∏ j : κ, expFactorVal (g j) (h j) (mu j) x) := by
  rfl

@[simp]
lemma darbouxFunction_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → _root_.MvPolynomial σ ℝ) (lam : ι → ℝ)
    (g h : κ → _root_.MvPolynomial σ ℝ) (mu : κ → ℝ) (x : σ → ℝ) :
    darbouxFunction f lam g h mu x =
      (∏ i : ι, |_root_.MvPolynomial.eval x (f i)| ^ lam i) *
        (∏ j : κ,
          (Real.exp (_root_.MvPolynomial.eval x (g j) / _root_.MvPolynomial.eval x (h j))) ^
            mu j) := by
  rfl

/-- A function $G : (\sigma \to \mathbb{R}) \to \mathbb{R}$ satisfies the differential *first
integral* condition for `X` on a subset $U \subseteq \mathbb{R}^\sigma$ if it is Fréchet
differentiable at every $x \in U$ and its directional derivative along $X(x)$ vanishes at every
$x \in U$. Openness of $U$ (`IsOpen U`) and nonconstancy of $G$ on $U$ are intentionally omitted
so they can be added at theorem call sites. -/
def IsPolyVectorFieldFirstIntegralOn (X : σ → _root_.MvPolynomial σ ℝ) (G : (σ → ℝ) → ℝ)
    (U : Set (σ → ℝ)) : Prop :=
  ∀ x ∈ U, ∃ L : (σ → ℝ) →L[ℝ] ℝ,
    HasFDerivAt G L x ∧ L (realPolyVectorField X x) = 0

lemma isPolyVectorFieldFirstIntegralOn_def (X : σ → _root_.MvPolynomial σ ℝ)
    (G : (σ → ℝ) → ℝ) (U : Set (σ → ℝ)) :
    IsPolyVectorFieldFirstIntegralOn X G U =
      (∀ x ∈ U, ∃ L : (σ → ℝ) →L[ℝ] ℝ,
        HasFDerivAt G L x ∧ L (realPolyVectorField X x) = 0) := by
  rfl

@[grind =]
lemma isPolyVectorFieldFirstIntegralOn_iff (X : σ → _root_.MvPolynomial σ ℝ)
    (G : (σ → ℝ) → ℝ) (U : Set (σ → ℝ)) :
    IsPolyVectorFieldFirstIntegralOn X G U ↔
      ∀ x ∈ U, ∃ L : (σ → ℝ) →L[ℝ] ℝ,
        HasFDerivAt G L x ∧ L (realPolyVectorField X x) = 0 :=
  Iff.rfl

private lemma hasFDerivAt_eval_apply_vectorField [Fintype σ]
    (X : σ → _root_.MvPolynomial σ ℝ) (p : _root_.MvPolynomial σ ℝ) (x : σ → ℝ) :
    (∑ j : σ, _root_.MvPolynomial.eval x (_root_.MvPolynomial.pderiv j p) •
      (ContinuousLinearMap.proj j : (σ → ℝ) →L[ℝ] ℝ)) (realPolyVectorField X x) =
      _root_.MvPolynomial.eval x (PaperLib.MvPolynomial.vectorFieldDeriv X p) := by
  simp [realPolyVectorField_apply, eval_vectorFieldDeriv, mul_comm]

/-- At every point `x` where `eval x f ≠ 0`, `darbouxFactorPow f lam` has an explicit Fréchet
derivative whose evaluation on `realPolyVectorField X x` equals
`lam * (eval x (vectorFieldDeriv X f) / eval x f) * darbouxFactorPow f lam x`. -/
lemma darbouxFactorPow_hasFDerivAt [Fintype σ] (X : σ → _root_.MvPolynomial σ ℝ)
    {f : _root_.MvPolynomial σ ℝ} (lam : ℝ) {x : σ → ℝ}
    (hfx : _root_.MvPolynomial.eval x f ≠ 0) :
    ∃ L : (σ → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (darbouxFactorPow f lam) L x ∧
        L (realPolyVectorField X x) =
          lam * (_root_.MvPolynomial.eval x (PaperLib.MvPolynomial.vectorFieldDeriv X f) /
            _root_.MvPolynomial.eval x f) * darbouxFactorPow f lam x := by
  let Df : (σ → ℝ) →L[ℝ] ℝ :=
    ∑ j : σ, _root_.MvPolynomial.eval x (_root_.MvPolynomial.pderiv j f) •
      (ContinuousLinearMap.proj j : (σ → ℝ) →L[ℝ] ℝ)
  have hf : HasFDerivAt (fun y ↦ _root_.MvPolynomial.eval y f) Df x :=
    PaperLib.MvPolynomial.hasFDerivAt_eval f x
  have hpos : 0 < |_root_.MvPolynomial.eval x f| := abs_pos.mpr hfx
  have hlog_ev : (fun t : ℝ ↦ |t| ^ lam) =ᶠ[nhds (_root_.MvPolynomial.eval x f)]
      fun t ↦ Real.exp (lam * Real.log |t|) := by
    filter_upwards [eventually_ne_nhds hfx] with t ht
    rw [Real.rpow_def_of_pos (abs_pos.mpr ht), mul_comm]
  have hlog_abs : HasDerivAt (fun t : ℝ ↦ Real.log |t|) (_root_.MvPolynomial.eval x f)⁻¹
      (_root_.MvPolynomial.eval x f) := by
    rcases lt_or_gt_of_ne hfx with hneg | hpos'
    · have hev : (fun t : ℝ ↦ Real.log |t|) =ᶠ[nhds (_root_.MvPolynomial.eval x f)]
          fun t ↦ Real.log (-t) := by
        filter_upwards [eventually_lt_nhds hneg] with t ht
        rw [abs_of_neg ht]
      have hd := (Real.hasDerivAt_log (neg_ne_zero.mpr hfx)).comp
        (_root_.MvPolynomial.eval x f) (hasDerivAt_id (_root_.MvPolynomial.eval x f)).neg
      have hinv : (-_root_.MvPolynomial.eval x f)⁻¹ * (-1) =
          (_root_.MvPolynomial.eval x f)⁻¹ := by
        field_simp [hfx]
      exact (hd.congr_of_eventuallyEq hev).congr_deriv hinv
    · have hev : (fun t : ℝ ↦ Real.log |t|) =ᶠ[nhds (_root_.MvPolynomial.eval x f)]
          Real.log := by
        filter_upwards [eventually_gt_nhds hpos'] with t ht
        rw [abs_of_pos ht]
      exact (Real.hasDerivAt_log hfx).congr_of_eventuallyEq hev
  have hlin : HasDerivAt (fun t : ℝ ↦ lam * Real.log |t|)
      (lam * (_root_.MvPolynomial.eval x f)⁻¹) (_root_.MvPolynomial.eval x f) :=
    hlog_abs.const_mul lam
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (lam * Real.log |t|))
      (Real.exp (lam * Real.log |_root_.MvPolynomial.eval x f|) *
        (lam * (_root_.MvPolynomial.eval x f)⁻¹))
      (_root_.MvPolynomial.eval x f) :=
    hlin.exp
  have hpow_at : HasDerivAt (fun t : ℝ ↦ |t| ^ lam)
      (|_root_.MvPolynomial.eval x f| ^ lam * (lam * (_root_.MvPolynomial.eval x f)⁻¹))
      (_root_.MvPolynomial.eval x f) := by
    refine (hexp.congr_of_eventuallyEq hlog_ev).congr_deriv ?_
    rw [Real.rpow_def_of_pos hpos, mul_comm lam]
  have hcomp := hpow_at.comp_hasFDerivAt x hf
  change HasFDerivAt (darbouxFactorPow f lam)
      ((|_root_.MvPolynomial.eval x f| ^ lam *
        (lam * (_root_.MvPolynomial.eval x f)⁻¹)) • Df) x at hcomp
  refine ⟨_, hcomp, ?_⟩
  simp only [_root_.smul_apply, smul_eq_mul, Df,
    hasFDerivAt_eval_apply_vectorField X f x, darbouxFactorPow_apply]
  ring

/-- At every point `x` where `eval x h ≠ 0`, `expFactorVal g h mu` has an explicit Fréchet
derivative whose evaluation on `realPolyVectorField X x` equals
`mu * (eval x (vectorFieldDeriv X g * h - g * vectorFieldDeriv X h) / (eval x h)^2) *`
`expFactorVal g h mu x`. -/
lemma expFactorVal_hasFDerivAt [Fintype σ] (X : σ → _root_.MvPolynomial σ ℝ)
    {g h : _root_.MvPolynomial σ ℝ} (mu : ℝ) {x : σ → ℝ}
    (hhx : _root_.MvPolynomial.eval x h ≠ 0) :
    ∃ L : (σ → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (expFactorVal g h mu) L x ∧
        L (realPolyVectorField X x) =
          mu * (_root_.MvPolynomial.eval x (PaperLib.MvPolynomial.vectorFieldDeriv X g * h -
            g * PaperLib.MvPolynomial.vectorFieldDeriv X h) /
            (_root_.MvPolynomial.eval x h) ^ 2) *
            expFactorVal g h mu x := by
  let Dg : (σ → ℝ) →L[ℝ] ℝ :=
    ∑ j : σ, _root_.MvPolynomial.eval x (_root_.MvPolynomial.pderiv j g) •
      (ContinuousLinearMap.proj j : (σ → ℝ) →L[ℝ] ℝ)
  let Dh : (σ → ℝ) →L[ℝ] ℝ :=
    ∑ j : σ, _root_.MvPolynomial.eval x (_root_.MvPolynomial.pderiv j h) •
      (ContinuousLinearMap.proj j : (σ → ℝ) →L[ℝ] ℝ)
  have hg : HasFDerivAt (fun y ↦ _root_.MvPolynomial.eval y g) Dg x :=
    PaperLib.MvPolynomial.hasFDerivAt_eval g x
  have hh : HasFDerivAt (fun y ↦ _root_.MvPolynomial.eval y h) Dh x :=
    PaperLib.MvPolynomial.hasFDerivAt_eval h x
  have hinv : HasFDerivAt (fun y ↦ (_root_.MvPolynomial.eval y h)⁻¹)
      ((-(_root_.MvPolynomial.eval x h ^ 2)⁻¹) • Dh) x :=
    (hasDerivAt_inv hhx).comp_hasFDerivAt x hh
  have hdiv : HasFDerivAt (fun y ↦ _root_.MvPolynomial.eval y g / _root_.MvPolynomial.eval y h)
      (_root_.MvPolynomial.eval x g • ((-(_root_.MvPolynomial.eval x h ^ 2)⁻¹) • Dh) +
        (_root_.MvPolynomial.eval x h)⁻¹ • Dg) x := by
    simpa [div_eq_mul_inv] using hg.fun_mul hinv
  have hscaled := hdiv.const_smul mu
  have hexp := hscaled.exp
  have hcongr :
      (fun y ↦ Real.exp ((mu • fun z ↦
        _root_.MvPolynomial.eval z g / _root_.MvPolynomial.eval z h) y)) =
      expFactorVal g h mu := by
    ext y
    simp [expFactorVal_apply, ← Real.exp_mul, mul_comm]
  rw [hcongr] at hexp
  refine ⟨_, hexp, ?_⟩
  simp only [_root_.smul_apply, _root_.add_apply, smul_eq_mul, Dg, Dh,
    hasFDerivAt_eval_apply_vectorField X g x, hasFDerivAt_eval_apply_vectorField X h x,
    expFactorVal_apply, ← Real.exp_mul, Pi.smul_apply]
  rw [map_sub, map_mul, map_mul]
  field_simp [hhx]
  ring

/-- Along `realPolyVectorField X x`, at any point `x` where all `f i` and `h j` are nonzero,
the logarithmic directional derivative of `darbouxFunction f lam g h mu` equals
$\sum_i \lambda_i \frac{\mathcal{X}(f_i)(x)}{f_i(x)} +
\sum_j \mu_j \frac{(\mathcal{X}(g_j) h_j - g_j \mathcal{X}(h_j))(x)}{h_j(x)^2}$
times the value of `darbouxFunction` at `x`. -/
lemma darbouxFunction_hasFDerivAt [Fintype σ] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : σ → _root_.MvPolynomial σ ℝ)
    (f : ι → _root_.MvPolynomial σ ℝ) (lam : ι → ℝ)
    (g h : κ → _root_.MvPolynomial σ ℝ) (mu : κ → ℝ) {x : σ → ℝ}
    (hf : ∀ i : ι, _root_.MvPolynomial.eval x (f i) ≠ 0)
    (hh : ∀ j : κ, _root_.MvPolynomial.eval x (h j) ≠ 0) :
    ∃ L : (σ → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (darbouxFunction f lam g h mu) L x ∧
        L (realPolyVectorField X x) =
          (∑ i : ι, lam i * (_root_.MvPolynomial.eval x
              (PaperLib.MvPolynomial.vectorFieldDeriv X (f i)) /
              _root_.MvPolynomial.eval x (f i)) +
            ∑ j : κ, mu j * (_root_.MvPolynomial.eval x
              (PaperLib.MvPolynomial.vectorFieldDeriv X (g j) * h j -
                g j * PaperLib.MvPolynomial.vectorFieldDeriv X (h j)) /
              (_root_.MvPolynomial.eval x (h j)) ^ 2)) *
            darbouxFunction f lam g h mu x := by
  classical
  have hdfEx : ∀ i : ι, ∃ L : (σ → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (darbouxFactorPow (f i) (lam i)) L x ∧
        L (realPolyVectorField X x) =
          lam i * (_root_.MvPolynomial.eval x
            (PaperLib.MvPolynomial.vectorFieldDeriv X (f i)) /
            _root_.MvPolynomial.eval x (f i)) * darbouxFactorPow (f i) (lam i) x :=
    fun i ↦ darbouxFactorPow_hasFDerivAt X (lam i) (hf i)
  have hdgEx : ∀ j : κ, ∃ L : (σ → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (expFactorVal (g j) (h j) (mu j)) L x ∧
        L (realPolyVectorField X x) =
          mu j * (_root_.MvPolynomial.eval x
            (PaperLib.MvPolynomial.vectorFieldDeriv X (g j) * h j -
              g j * PaperLib.MvPolynomial.vectorFieldDeriv X (h j)) /
            (_root_.MvPolynomial.eval x (h j)) ^ 2) *
            expFactorVal (g j) (h j) (mu j) x :=
    fun j ↦ expFactorVal_hasFDerivAt X (mu j) (hh j)
  choose df hdf hdf_eval using hdfEx
  choose dg hdg hdg_eval using hdgEx
  have hprodF : HasFDerivAt (fun y ↦ ∏ i : ι, darbouxFactorPow (f i) (lam i) y)
      (∑ i ∈ Finset.univ,
        (∏ i' ∈ Finset.univ.erase i, darbouxFactorPow (f i') (lam i') x) • df i) x :=
    HasFDerivAt.finsetProd (u := Finset.univ) fun i _ ↦ hdf i
  have hprodE : HasFDerivAt (fun y ↦ ∏ j : κ, expFactorVal (g j) (h j) (mu j) y)
      (∑ j ∈ Finset.univ,
        (∏ j' ∈ Finset.univ.erase j, expFactorVal (g j') (h j') (mu j') x) • dg j) x :=
    HasFDerivAt.finsetProd (u := Finset.univ) fun j _ ↦ hdg j
  have htot := hprodF.fun_mul hprodE
  refine ⟨_, htot, ?_⟩
  simp only [_root_.add_apply, _root_.smul_apply, _root_.sum_apply, smul_eq_mul,
    darbouxFunction_def]
  have hF_eval : (∑ i : ι, (∏ i' ∈ Finset.univ.erase i, darbouxFactorPow (f i') (lam i') x) *
      df i (realPolyVectorField X x)) =
      (∑ i : ι, lam i * (_root_.MvPolynomial.eval x
        (PaperLib.MvPolynomial.vectorFieldDeriv X (f i)) /
        _root_.MvPolynomial.eval x (f i))) * (∏ i : ι, darbouxFactorPow (f i) (lam i) x) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hdf_eval i]
    have hsplit : darbouxFactorPow (f i) (lam i) x *
        (∏ i' ∈ Finset.univ.erase i, darbouxFactorPow (f i') (lam i') x) =
        ∏ i' : ι, darbouxFactorPow (f i') (lam i') x :=
      Finset.mul_prod_erase Finset.univ (fun i' ↦ darbouxFactorPow (f i') (lam i') x)
        (Finset.mem_univ i)
    calc
      (∏ i' ∈ Finset.univ.erase i, darbouxFactorPow (f i') (lam i') x) *
          (lam i * (_root_.MvPolynomial.eval x
            (PaperLib.MvPolynomial.vectorFieldDeriv X (f i)) /
            _root_.MvPolynomial.eval x (f i)) * darbouxFactorPow (f i) (lam i) x)
        = (lam i * (_root_.MvPolynomial.eval x
            (PaperLib.MvPolynomial.vectorFieldDeriv X (f i)) /
            _root_.MvPolynomial.eval x (f i))) *
            (darbouxFactorPow (f i) (lam i) x *
              (∏ i' ∈ Finset.univ.erase i, darbouxFactorPow (f i') (lam i') x)) := by ring
      _ = (lam i * (_root_.MvPolynomial.eval x
            (PaperLib.MvPolynomial.vectorFieldDeriv X (f i)) /
            _root_.MvPolynomial.eval x (f i))) *
            ∏ i' : ι, darbouxFactorPow (f i') (lam i') x := by
        rw [hsplit]
  have hE_eval : (∑ j : κ, (∏ j' ∈ Finset.univ.erase j, expFactorVal (g j') (h j') (mu j') x) *
      dg j (realPolyVectorField X x)) =
      (∑ j : κ, mu j * (_root_.MvPolynomial.eval x
        (PaperLib.MvPolynomial.vectorFieldDeriv X (g j) * h j -
          g j * PaperLib.MvPolynomial.vectorFieldDeriv X (h j)) /
        (_root_.MvPolynomial.eval x (h j)) ^ 2)) *
        (∏ j : κ, expFactorVal (g j) (h j) (mu j) x) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hdg_eval j]
    have hsplit : expFactorVal (g j) (h j) (mu j) x *
        (∏ j' ∈ Finset.univ.erase j, expFactorVal (g j') (h j') (mu j') x) =
        ∏ j' : κ, expFactorVal (g j') (h j') (mu j') x :=
      Finset.mul_prod_erase Finset.univ (fun j' ↦ expFactorVal (g j') (h j') (mu j') x)
        (Finset.mem_univ j)
    calc
      (∏ j' ∈ Finset.univ.erase j, expFactorVal (g j') (h j') (mu j') x) *
          (mu j * (_root_.MvPolynomial.eval x
            (PaperLib.MvPolynomial.vectorFieldDeriv X (g j) * h j -
              g j * PaperLib.MvPolynomial.vectorFieldDeriv X (h j)) /
            (_root_.MvPolynomial.eval x (h j)) ^ 2) *
            expFactorVal (g j) (h j) (mu j) x)
        = (mu j * (_root_.MvPolynomial.eval x
            (PaperLib.MvPolynomial.vectorFieldDeriv X (g j) * h j -
              g j * PaperLib.MvPolynomial.vectorFieldDeriv X (h j)) /
            (_root_.MvPolynomial.eval x (h j)) ^ 2)) *
            (expFactorVal (g j) (h j) (mu j) x *
              (∏ j' ∈ Finset.univ.erase j, expFactorVal (g j') (h j') (mu j') x)) := by ring
      _ = (mu j * (_root_.MvPolynomial.eval x
            (PaperLib.MvPolynomial.vectorFieldDeriv X (g j) * h j -
              g j * PaperLib.MvPolynomial.vectorFieldDeriv X (h j)) /
            (_root_.MvPolynomial.eval x (h j)) ^ 2)) *
            ∏ j' : κ, expFactorVal (g j') (h j') (mu j') x := by
        rw [hsplit]
  rw [hF_eval, hE_eval]
  ring

end RealDarboux

end PaperLib.Dynamics
