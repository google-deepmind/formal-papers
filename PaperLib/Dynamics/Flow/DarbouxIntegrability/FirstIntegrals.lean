module

public import PaperLib.Dynamics.Flow.AutonomousIntegrability.Defs
public import PaperLib.Dynamics.Flow.DarbouxIntegrability.Algebraic
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Real Polynomial Vector Fields, Orbital Derivatives, and Darboux First Integrals

Differential, analytic, and dynamical bridge under standard Lean axioms connecting multivariate
polynomial vector fields `Fin n → MvPolynomial (Fin n) ℝ` and algebraic derivations
`MvPolynomial.mkDerivation` to real-analytic vector fields on Euclidean space
`EuclideanSpace ℝ (Fin n)`, integral curves, analytic first integrals, complete integrability, Lie
bracket persistence, and Darboux rational first integrals from dependent cofactors.

## Main declarations

* `PaperLib.MvPolynomial.evalEuclidean`, `PaperLib.MvPolynomial.evalEuclidean_def`,
  `PaperLib.MvPolynomial.evalEuclidean_injective`,
  `PaperLib.MvPolynomial.evalEuclidean_eq_zero_iff`, `PaperLib.MvPolynomial.realPolyVecField`,
  `PaperLib.MvPolynomial.realPolyVecField_def`,
  `PaperLib.MvPolynomial.realPolyVecField_eq_zero_iff`: canonical evaluation of
  `MvPolynomial (Fin n) ℝ` and associated polynomial vector fields on `EuclideanSpace ℝ (Fin n)`.
* `PaperLib.Dynamics.IsIntegralCurveIn`, `PaperLib.Dynamics.isIntegralCurveIn_def`,
  `PaperLib.Dynamics.isIntegralCurveIn_iff`, `PaperLib.Dynamics.IsAnalyticFirstIntegralOn`,
  `PaperLib.Dynamics.isAnalyticFirstIntegralOn_def`,
  `PaperLib.Dynamics.isAnalyticFirstIntegralOn_iff`,
  `PaperLib.Dynamics.not_exists_forall_mem_eq_iff`,
  `PaperLib.Dynamics.isAnalyticFirstIntegralOn_iff_exists_ne`,
  `PaperLib.Dynamics.IsCompletelyIntegrable`, `PaperLib.Dynamics.isCompletelyIntegrable_def`,
  `PaperLib.Dynamics.isCompletelyIntegrable_iff`: integral curves in open domains, analytic first
  integrals, and analytic Darboux–Jacobi complete integrability on `EuclideanSpace ℝ (Fin n)`.
* `PaperLib.MvPolynomial.analyticOnNhd_evalEuclidean`,
  `PaperLib.MvPolynomial.contDiff_evalEuclidean`,
  `PaperLib.MvPolynomial.differentiable_evalEuclidean`,
  `PaperLib.MvPolynomial.continuous_evalEuclidean`,
  `PaperLib.MvPolynomial.analyticOnNhd_realPolyVecField`,
  `PaperLib.MvPolynomial.contDiff_realPolyVecField`,
  `PaperLib.MvPolynomial.differentiable_realPolyVecField`,
  `PaperLib.MvPolynomial.continuous_realPolyVecField`,
  `PaperLib.MvPolynomial.hasFDerivAt_evalEuclidean`, `PaperLib.MvPolynomial.fderiv_evalEuclidean`,
  `PaperLib.MvPolynomial.fderiv_evalEuclidean_apply`,
  `PaperLib.MvPolynomial.fderiv_evalEuclidean_apply_realPolyVecField`,
  `PaperLib.MvPolynomial.fderiv_realPolyVecField_apply`,
  `PaperLib.MvPolynomial.realPolyVecField_polyLieBracket_apply`,
  `PaperLib.MvPolynomial.realPolyVecField_polyLieBracket`: real-analyticity and smoothness of
  polynomial evaluations and vector fields, compatibility of directional Fréchet derivatives with
  `MvPolynomial.mkDerivation`, and compatibility of `PaperLib.MvPolynomial.polyLieBracket` with
  `VectorField.lieBracket`.
* `PaperLib.Dynamics.eq_of_isIntegralCurveIn_of_fderiv_eq_zero`,
  `PaperLib.Dynamics.forall_isIntegralCurveIn_eq_iff_fderiv_eq_zero`,
  `PaperLib.Dynamics.isAnalyticFirstIntegralOn_iff_fderiv_eq_zero`,
  `PaperLib.Dynamics.IsAnalyticFirstIntegralOn.of_fderiv_eq_zero`,
  `PaperLib.Dynamics.IsAnalyticFirstIntegralOn.fderiv_eq_zero`,
  `PaperLib.Dynamics.IsFirstIntegralOn.isAnalyticFirstIntegralOn`,
  `PaperLib.Dynamics.IsAnalyticFirstIntegralOn.isFirstIntegralOn`,
  `PaperLib.Dynamics.isAnalyticFirstIntegralOn_iff_isFirstIntegralOn`,
  `PaperLib.Dynamics.IsCompletelyIntegrableOn.isCompletelyIntegrable`,
  `PaperLib.Dynamics.IsCompletelyIntegrableOn.isCompletelyIntegrable_univ`,
  `PaperLib.Dynamics.IsCompletelyIntegrable.exists_isCompletelyIntegrableOn`,
  `PaperLib.MvPolynomial.isAnalyticFirstIntegralOn_realPolyVecField_iff`: orbital-derivative
  characterization of constancy along integral curves, bridges to
  `PaperLib.Dynamics.IsFirstIntegralOn` and `PaperLib.Dynamics.IsCompletelyIntegrableOn`, and
  analytic first integrals via local Picard–Lindelöf existence and the mean value theorem.
* `PaperLib.Dynamics.differentiableOn_fderiv_apply`,
  `PaperLib.Dynamics.schwarz_commutator_lieBracket`,
  `PaperLib.Dynamics.IsAnalyticFirstIntegralOn.lieBracket`,
  `PaperLib.MvPolynomial.isAnalyticFirstIntegralOn_realPolyVecField_polyLieBracket`: Schwarz
  second-order commutator identity for orbital derivatives and persistence of common analytic first
  integrals under `VectorField.lieBracket` and `PaperLib.MvPolynomial.polyLieBracket`.
* `PaperLib.MvPolynomial.nonvanishingLocus`, `PaperLib.MvPolynomial.isOpen_nonvanishingLocus`,
  `PaperLib.MvPolynomial.dense_nonvanishingLocus`, `PaperLib.MvPolynomial.ratEval`,
  `PaperLib.MvPolynomial.analyticOnNhd_ratEval`, `PaperLib.MvPolynomial.fderiv_ratEval_apply`,
  `PaperLib.MvPolynomial.fderiv_ratEval_apply_realPolyVecField`,
  `PaperLib.MvPolynomial.IsRationalFirstIntegral`,
  `PaperLib.MvPolynomial.isRationalFirstIntegral_iff`,
  `PaperLib.MvPolynomial.IsRationalFirstIntegral.isFirstIntegralOn`,
  `PaperLib.MvPolynomial.isRationalFirstIntegral_iff_isFirstIntegralOn`,
  `PaperLib.MvPolynomial.mkDerivation_pow_mul_sub_eq_zero_of_dependent_hasCofactor`,
  `PaperLib.MvPolynomial.isRationalFirstIntegral_pow_of_dependent_hasCofactor`,
  `PaperLib.MvPolynomial.isRationalFirstIntegral_pow_of_dependent_hasCofactor_not_const`,
  `PaperLib.MvPolynomial.darboux_dependent_cofactor_rational_integral`: open density of principal
  nonvanishing loci, real-analyticity and Wronskian orbital-derivative formula for rational maps,
  algebraic criterion for rational first integrals, and the Darboux dependent-cofactor rational
  first integral theorem.
* `PaperLib.MvPolynomial.axialRotationalField`,
  `PaperLib.MvPolynomial.isCompletelyIntegrableOn_axialRotationalField`,
  `PaperLib.MvPolynomial.isCompletelyIntegrable_axialRotationalField`,
  `PaperLib.MvPolynomial.isRationalFirstIntegral_planarWeightedNode`,
  `PaperLib.MvPolynomial.isAnalyticFirstIntegralOn_so3_polyLieBracket`: general 3D axial-rotational
  complete integrability lemma and non-degenerate rational and non-abelian $\mathfrak{so}(3)$
  explicit examples.

## References

* J. Llibre and X. Zhang, *Rational first integrals in the Darboux theory of integrability in
  $\mathbb{C}^n$*, Bull. Sci. Math. (2007), `doi:10.1016/j.bulsci.2007.12.001`.
* M. F. Singer, *Liouvillian first integrals of differential equations*, Trans. Amer. Math. Soc.
  (1992), `doi:10.1090/s0002-9947-1992-1062869-x`.
* X. Zhang, *Integrability of Dynamical Systems: Algebra and Analysis*, Developments in
  Mathematics, Springer (2017), `doi:10.1007/978-981-10-4226-3`.
* Supriyo Jana, *Characterization and dynamics of certain classes of polynomial vector fields on
  the torus*, arXiv:2401.07843 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Topology ContDiff

/-! ### 1. Polynomial Evaluation and Associated Real Vector Fields on Euclidean Space -/

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

section EvalEuclidean

variable {n : ℕ}

/-- Canonical evaluation of a real multivariate polynomial `f : MvPolynomial (Fin n) ℝ` at a point
`x : EuclideanSpace ℝ (Fin n)`. -/
noncomputable def evalEuclidean (f : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  _root_.MvPolynomial.eval x.ofLp f

theorem evalEuclidean_def (f : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    evalEuclidean f x = _root_.MvPolynomial.eval x.ofLp f := by rfl

@[simp, grind =] theorem evalEuclidean_zero (x : EuclideanSpace ℝ (Fin n)) :
    evalEuclidean (0 : MvPolynomial (Fin n) ℝ) x = 0 := by simp [evalEuclidean_def]

@[simp, grind =] theorem evalEuclidean_one (x : EuclideanSpace ℝ (Fin n)) :
    evalEuclidean (1 : MvPolynomial (Fin n) ℝ) x = 1 := by simp [evalEuclidean_def]

@[simp, grind =] theorem evalEuclidean_C (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    evalEuclidean (C c : MvPolynomial (Fin n) ℝ) x = c := by simp [evalEuclidean_def]

@[simp, grind =] theorem evalEuclidean_X (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    evalEuclidean (X i : MvPolynomial (Fin n) ℝ) x = x i := by simp [evalEuclidean_def]

@[simp, grind =] theorem evalEuclidean_add (f g : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    evalEuclidean (f + g) x = evalEuclidean f x + evalEuclidean g x := by simp [evalEuclidean_def]

@[simp, grind =] theorem evalEuclidean_sub (f g : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    evalEuclidean (f - g) x = evalEuclidean f x - evalEuclidean g x := by simp [evalEuclidean_def]

@[simp, grind =] theorem evalEuclidean_neg (f : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    evalEuclidean (-f) x = -evalEuclidean f x := by simp [evalEuclidean_def]

@[simp, grind =] theorem evalEuclidean_mul (f g : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    evalEuclidean (f * g) x = evalEuclidean f x * evalEuclidean g x := by simp [evalEuclidean_def]

@[simp, grind =] theorem evalEuclidean_pow (f : MvPolynomial (Fin n) ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    evalEuclidean (f ^ k) x = evalEuclidean f x ^ k := by simp [evalEuclidean_def]

@[simp, grind =] theorem evalEuclidean_smul (c : ℝ) (f : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    evalEuclidean (c • f) x = c * evalEuclidean f x := by
  rw [Algebra.smul_def, algebraMap_eq, evalEuclidean_mul, evalEuclidean_C]

@[simp, grind =] theorem evalEuclidean_natCast (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    evalEuclidean (k : MvPolynomial (Fin n) ℝ) x = k := by simp [evalEuclidean_def]

@[simp, grind =] theorem evalEuclidean_intCast (k : ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    evalEuclidean (k : MvPolynomial (Fin n) ℝ) x = k := by simp [evalEuclidean_def]

@[simp] theorem evalEuclidean_ofNat (k : ℕ) [k.AtLeastTwo]
    (x : EuclideanSpace ℝ (Fin n)) :
    evalEuclidean (ofNat(k) : MvPolynomial (Fin n) ℝ) x = ofNat(k) := by simp [evalEuclidean_def]

@[simp, grind =] theorem evalEuclidean_sum {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    evalEuclidean (∑ i ∈ s, f i) x = ∑ i ∈ s, evalEuclidean (f i) x := by simp [evalEuclidean_def]

/-- Polynomial evaluation on `EuclideanSpace ℝ (Fin n)` is injective. -/
theorem evalEuclidean_injective : Function.Injective (evalEuclidean (n := n)) := fun _ _ h ↦
  _root_.MvPolynomial.funext fun y ↦ by
    simpa [evalEuclidean_def] using congr_fun h (WithLp.toLp 2 y)

/-- A real multivariate polynomial vanishes everywhere on `EuclideanSpace ℝ (Fin n)` if and only if
it is the zero polynomial. -/
theorem evalEuclidean_eq_zero_iff {f : MvPolynomial (Fin n) ℝ} :
    (∀ x : EuclideanSpace ℝ (Fin n), evalEuclidean f x = 0) ↔ f = 0 := by
  refine ⟨fun h ↦ evalEuclidean_injective ?_, ?_⟩
  · ext x
    simp [h x]
  · rintro rfl x
    simp

/-- The polynomial evaluation map `evalEuclidean f` is the zero function if and only if `f = 0`. -/
@[simp]
theorem evalEuclidean_fun_eq_zero_iff {f : MvPolynomial (Fin n) ℝ} :
    evalEuclidean f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ evalEuclidean_injective ?_, ?_⟩
  · ext x
    simpa using congr_fun h x
  · rintro rfl
    ext x
    simp

/-- The real vector field `v_χ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` associated to
a polynomial vector field `χ : Fin n → MvPolynomial (Fin n) ℝ`. -/
noncomputable def realPolyVecField (χ : Fin n → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ evalEuclidean (χ i) x

theorem realPolyVecField_def (χ : Fin n → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    realPolyVecField χ x = WithLp.toLp 2 fun i ↦ evalEuclidean (χ i) x := by rfl

@[simp, grind =] theorem realPolyVecField_ofLp_apply (χ : Fin n → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (realPolyVecField χ x).ofLp i = evalEuclidean (χ i) x := by rfl

@[simp, grind =] theorem realPolyVecField_zero :
    realPolyVecField (0 : Fin n → MvPolynomial (Fin n) ℝ) = 0 := by ext x i; simp

@[simp, grind =] theorem realPolyVecField_add (χ₁ χ₂ : Fin n → MvPolynomial (Fin n) ℝ) :
    realPolyVecField (χ₁ + χ₂) = realPolyVecField χ₁ + realPolyVecField χ₂ := by ext x i; simp

@[simp, grind =] theorem realPolyVecField_neg (χ : Fin n → MvPolynomial (Fin n) ℝ) :
    realPolyVecField (-χ) = -realPolyVecField χ := by ext x i; simp

@[simp, grind =] theorem realPolyVecField_sub (χ₁ χ₂ : Fin n → MvPolynomial (Fin n) ℝ) :
    realPolyVecField (χ₁ - χ₂) = realPolyVecField χ₁ - realPolyVecField χ₂ := by ext x i; simp

@[simp, grind =] theorem realPolyVecField_smul (c : ℝ) (χ : Fin n → MvPolynomial (Fin n) ℝ) :
    realPolyVecField (c • χ) = c • realPolyVecField χ := by ext x i; simp

/-- `realPolyVecField χ x` vanishes if and only if every coordinate polynomial `χ i` vanishes at
`x`. -/
@[grind =] theorem realPolyVecField_eq_zero_iff {χ : Fin n → MvPolynomial (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    realPolyVecField χ x = 0 ↔ ∀ i : Fin n, evalEuclidean (χ i) x = 0 := by simp [PiLp.ext_iff]

end EvalEuclidean

end PaperLib.MvPolynomial

/-! ### 2. Integral Curves, Analytic First Integrals, and Complete Integrability -/

namespace PaperLib.Dynamics

section Defs

variable {n : ℕ}

/-- `IsIntegralCurveIn v U I γ` asserts that `γ : ℝ → EuclideanSpace ℝ (Fin n)` is an integral
curve of `v` in `U` on `I`: `I` is an open convex subset of `ℝ`, `γ` maps `I` into `U`, and
`HasDerivAt γ (v (γ t)) t` holds for every `t ∈ I`. -/
def IsIntegralCurveIn (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) (I : Set ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsOpen I ∧ Convex ℝ I ∧ Set.MapsTo γ I U ∧ ∀ t ∈ I, HasDerivAt γ (v (γ t)) t

theorem isIntegralCurveIn_def (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) (I : Set ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsIntegralCurveIn v U I γ ↔
      IsOpen I ∧ Convex ℝ I ∧ Set.MapsTo γ I U ∧ ∀ t ∈ I, HasDerivAt γ (v (γ t)) t :=
  Iff.rfl

@[grind =]
theorem isIntegralCurveIn_iff {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsIntegralCurveIn v U I γ ↔
      IsOpen I ∧ Convex ℝ I ∧ Set.MapsTo γ I U ∧ ∀ t ∈ I, HasDerivAt γ (v (γ t)) t :=
  Iff.rfl

namespace IsIntegralCurveIn

variable {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {U V : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}

/-- The time domain `I` of an integral curve in `U` is open. -/
theorem isOpen (h : IsIntegralCurveIn v U I γ) : IsOpen I := h.1

/-- The time domain `I` of an integral curve in `U` is convex. -/
theorem convex (h : IsIntegralCurveIn v U I γ) : Convex ℝ I := h.2.1

/-- An integral curve in `U` maps its time domain `I` into `U`. -/
theorem mapsTo (h : IsIntegralCurveIn v U I γ) : Set.MapsTo γ I U := h.2.2.1

/-- At every `t ∈ I`, an integral curve `γ` satisfies `HasDerivAt γ (v (γ t)) t`. -/
theorem hasDerivAt (h : IsIntegralCurveIn v U I γ) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt γ (v (γ t)) t := h.2.2.2 t ht

/-- Monotonicity of `IsIntegralCurveIn` in the ambient domain `U`. -/
theorem mono_set (h : IsIntegralCurveIn v U I γ) (hUV : U ⊆ V) : IsIntegralCurveIn v V I γ :=
  ⟨h.1, h.2.1, h.2.2.1.mono_right hUV, h.2.2.2⟩

end IsIntegralCurveIn

/-- `IsAnalyticFirstIntegralOn v U H` asserts that `H : EuclideanSpace ℝ (Fin n) → ℝ` is a
real-analytic first integral of `v` on `U`: `H` is real-analytic on neighborhoods of `U`, `H` is
non-constant on `U`, and `H ∘ γ` is constant on `I` for every integral curve `γ` of `v` in `U`. -/
def IsAnalyticFirstIntegralOn (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) (H : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  AnalyticOnNhd ℝ H U ∧ (¬ ∃ c : ℝ, ∀ x ∈ U, H x = c) ∧
    ∀ (I : Set ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)),
      IsIntegralCurveIn v U I γ → ∀ s ∈ I, ∀ t ∈ I, H (γ s) = H (γ t)

theorem isAnalyticFirstIntegralOn_def (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) (H : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsAnalyticFirstIntegralOn v U H ↔
      AnalyticOnNhd ℝ H U ∧ (¬ ∃ c : ℝ, ∀ x ∈ U, H x = c) ∧
        ∀ (I : Set ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)),
          IsIntegralCurveIn v U I γ → ∀ s ∈ I, ∀ t ∈ I, H (γ s) = H (γ t) :=
  Iff.rfl

@[grind =]
theorem isAnalyticFirstIntegralOn_iff {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} {H : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsAnalyticFirstIntegralOn v U H ↔
      AnalyticOnNhd ℝ H U ∧ (¬ ∃ c : ℝ, ∀ x ∈ U, H x = c) ∧
        ∀ (I : Set ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)),
          IsIntegralCurveIn v U I γ → ∀ s ∈ I, ∀ t ∈ I, H (γ s) = H (γ t) :=
  Iff.rfl

/-- Equivalence between non-constancy of `H : EuclideanSpace ℝ (Fin n) → ℝ` on `U` and the
existence of two points in `U` at which `H` takes distinct values. -/
theorem not_exists_forall_mem_eq_iff {U : Set (EuclideanSpace ℝ (Fin n))}
    {H : EuclideanSpace ℝ (Fin n) → ℝ} :
    (¬ ∃ c : ℝ, ∀ x ∈ U, H x = c) ↔ ∃ x ∈ U, ∃ y ∈ U, H x ≠ H y := by
  constructor
  · intro hnc
    have hne : U.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact hnc ⟨0, by simp [hempty]⟩
    obtain ⟨x, hx⟩ := hne
    by_contra! hall
    exact hnc ⟨H x, fun y hy ↦ (hall x hx y hy).symm⟩
  · rintro ⟨x, hx, y, hy, hxy⟩ ⟨c, hc⟩
    exact hxy ((hc x hx).trans (hc y hy).symm)

/-- Reformulation of `IsAnalyticFirstIntegralOn` using the two-point non-constancy witness
`∃ x ∈ U, ∃ y ∈ U, H x ≠ H y`. -/
theorem isAnalyticFirstIntegralOn_iff_exists_ne
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} {H : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsAnalyticFirstIntegralOn v U H ↔
      AnalyticOnNhd ℝ H U ∧ (∃ x ∈ U, ∃ y ∈ U, H x ≠ H y) ∧
        ∀ (I : Set ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)),
          IsIntegralCurveIn v U I γ → ∀ s ∈ I, ∀ t ∈ I, H (γ s) = H (γ t) := by
  rw [isAnalyticFirstIntegralOn_iff, not_exists_forall_mem_eq_iff]

namespace IsAnalyticFirstIntegralOn

variable {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {U : Set (EuclideanSpace ℝ (Fin n))} {H : EuclideanSpace ℝ (Fin n) → ℝ}

/-- An analytic first integral on `U` is real-analytic on neighborhoods of `U`. -/
theorem analyticOnNhd (h : IsAnalyticFirstIntegralOn v U H) : AnalyticOnNhd ℝ H U := h.1

/-- An analytic first integral on `U` is non-constant on `U`. -/
theorem not_const (h : IsAnalyticFirstIntegralOn v U H) : ¬ ∃ c : ℝ, ∀ x ∈ U, H x = c := h.2.1

/-- An analytic first integral on `U` takes at least two distinct values on `U`. -/
theorem exists_ne (h : IsAnalyticFirstIntegralOn v U H) : ∃ x ∈ U, ∃ y ∈ U, H x ≠ H y :=
  not_exists_forall_mem_eq_iff.mp h.2.1

/-- The domain `U` of any analytic first integral is nonempty. -/
theorem nonempty (h : IsAnalyticFirstIntegralOn v U H) : U.Nonempty :=
  let ⟨x, hx, _⟩ := h.exists_ne; ⟨x, hx⟩

/-- An analytic first integral is constant along every integral curve of `v` in `U`. -/
theorem eq_along_integralCurve (h : IsAnalyticFirstIntegralOn v U H)
    {I : Set ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : IsIntegralCurveIn v U I γ)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) : H (γ s) = H (γ t) :=
  h.2.2 I γ hγ s hs t ht

end IsAnalyticFirstIntegralOn

/-- Analytic Darboux–Jacobi complete integrability of a vector field
`v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)`: `1 ≤ n` and there exist a dense open set
`U ⊆ EuclideanSpace ℝ (Fin n)` and `n - 1` analytic first integrals `H k` of `v` on `U` whose
Fréchet derivatives `fderiv ℝ (H k) x` are `ℝ`-linearly independent at every `x ∈ U`. -/
def IsCompletelyIntegrable (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  1 ≤ n ∧ ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ Dense U ∧
    ∃ H : Fin (n - 1) → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ k, IsAnalyticFirstIntegralOn v U (H k)) ∧
      ∀ x ∈ U, LinearIndependent ℝ fun k ↦ fderiv ℝ (H k) x

theorem isCompletelyIntegrable_def (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsCompletelyIntegrable v ↔
      1 ≤ n ∧ ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ Dense U ∧
        ∃ H : Fin (n - 1) → EuclideanSpace ℝ (Fin n) → ℝ,
          (∀ k, IsAnalyticFirstIntegralOn v U (H k)) ∧
          ∀ x ∈ U, LinearIndependent ℝ fun k ↦ fderiv ℝ (H k) x :=
  Iff.rfl

@[grind =]
theorem isCompletelyIntegrable_iff {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsCompletelyIntegrable v ↔
      1 ≤ n ∧ ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ Dense U ∧
        ∃ H : Fin (n - 1) → EuclideanSpace ℝ (Fin n) → ℝ,
          (∀ k, IsAnalyticFirstIntegralOn v U (H k)) ∧
          ∀ x ∈ U, LinearIndependent ℝ fun k ↦ fderiv ℝ (H k) x :=
  Iff.rfl

/-- Every completely integrable vector field lives on a Euclidean space of dimension `1 ≤ n`. -/
theorem IsCompletelyIntegrable.one_le {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h : IsCompletelyIntegrable v) : 1 ≤ n := h.1

end Defs

end PaperLib.Dynamics

/-! ### 3. Real-Analyticity and Compatibility of Derivations and Lie Brackets -/

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

section AnalyticAndCompatibility

variable {n : ℕ}

/-- Every real multivariate polynomial evaluation map `evalEuclidean f` is real-analytic on all of
`EuclideanSpace ℝ (Fin n)`. -/
theorem analyticOnNhd_evalEuclidean (f : MvPolynomial (Fin n) ℝ) :
    AnalyticOnNhd ℝ (evalEuclidean f) Set.univ := by
  induction f using _root_.MvPolynomial.induction_on with
  | C a =>
    have hfun : evalEuclidean (C a : MvPolynomial (Fin n) ℝ) = fun _ ↦ a := by
      ext x
      simp
    rw [hfun]
    exact analyticOnNhd_const
  | add p q hp hq =>
    have hfun : evalEuclidean (p + q) = evalEuclidean p + evalEuclidean q := by
      ext x
      simp
    rw [hfun]
    exact hp.add hq
  | mul_X p i hp =>
    have hfun : evalEuclidean (p * X i) =
        fun x ↦ evalEuclidean p x * (EuclideanSpace.proj (𝕜 := ℝ) i) x := by
      ext x
      simp
    rw [hfun]
    exact hp.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).analyticOnNhd Set.univ)

/-- Every real multivariate polynomial evaluation map `evalEuclidean f` is `C^m` for all smoothness
orders `m : WithTop ℕ∞` (including `C^∞` and `C^ω`). -/
@[fun_prop]
theorem contDiff_evalEuclidean {m : WithTop ℕ∞} (f : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ m (evalEuclidean f) :=
  (analyticOnNhd_evalEuclidean f).contDiff

/-- Every real multivariate polynomial evaluation map `evalEuclidean f` is differentiable on
`EuclideanSpace ℝ (Fin n)`. -/
@[fun_prop]
theorem differentiable_evalEuclidean (f : MvPolynomial (Fin n) ℝ) :
    Differentiable ℝ (evalEuclidean f) :=
  (contDiff_evalEuclidean (m := 1) f).differentiable one_ne_zero

/-- Every real multivariate polynomial evaluation map `evalEuclidean f` is continuous on
`EuclideanSpace ℝ (Fin n)`. -/
@[fun_prop]
theorem continuous_evalEuclidean (f : MvPolynomial (Fin n) ℝ) :
    Continuous (evalEuclidean f) :=
  (contDiff_evalEuclidean (m := 0) f).continuous

/-- For any polynomial vector field `χ`, the associated real vector field `realPolyVecField χ` is
real-analytic on all of `EuclideanSpace ℝ (Fin n)`. -/
theorem analyticOnNhd_realPolyVecField (χ : Fin n → MvPolynomial (Fin n) ℝ) :
    AnalyticOnNhd ℝ (realPolyVecField χ) Set.univ := by
  have hpi : AnalyticOnNhd ℝ (fun x : EuclideanSpace ℝ (Fin n) ↦ fun i ↦ evalEuclidean (χ i) x)
      Set.univ :=
    AnalyticOnNhd.pi fun i ↦ analyticOnNhd_evalEuclidean (χ i)
  exact ((EuclideanSpace.equiv (Fin n) ℝ).symm : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))
    |>.comp_analyticOnNhd hpi

/-- For any polynomial vector field `χ`, `realPolyVecField χ` is `C^m` for all smoothness orders
`m : WithTop ℕ∞` (including `C^∞` and `C^ω`). -/
@[fun_prop]
theorem contDiff_realPolyVecField {m : WithTop ℕ∞} (χ : Fin n → MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ m (realPolyVecField χ) :=
  (analyticOnNhd_realPolyVecField χ).contDiff

/-- For any polynomial vector field `χ`, `realPolyVecField χ` is differentiable on
`EuclideanSpace ℝ (Fin n)`. -/
@[fun_prop]
theorem differentiable_realPolyVecField (χ : Fin n → MvPolynomial (Fin n) ℝ) :
    Differentiable ℝ (realPolyVecField χ) :=
  (contDiff_realPolyVecField (m := 1) χ).differentiable one_ne_zero

/-- For any polynomial vector field `χ`, `realPolyVecField χ` is continuous on
`EuclideanSpace ℝ (Fin n)`. -/
@[fun_prop]
theorem continuous_realPolyVecField (χ : Fin n → MvPolynomial (Fin n) ℝ) :
    Continuous (realPolyVecField χ) :=
  (contDiff_realPolyVecField (m := 0) χ).continuous

/-- Explicit Fréchet derivative of `evalEuclidean f` at `x : EuclideanSpace ℝ (Fin n)` in terms of
coordinate partial derivatives `MvPolynomial.pderiv`. -/
theorem hasFDerivAt_evalEuclidean (f : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (evalEuclidean f)
      (∑ i : Fin n, evalEuclidean (pderiv i f) x • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  induction f using _root_.MvPolynomial.induction_on with
  | C a =>
    have hfun : evalEuclidean (C a : MvPolynomial (Fin n) ℝ) = fun _ ↦ a := by
      ext y
      simp
    rw [hfun]
    simpa [pderiv_C] using hasFDerivAt_const a x
  | add p q hp hq =>
    have hfun : evalEuclidean (p + q) = fun y ↦ evalEuclidean p y + evalEuclidean q y := by
      ext y
      simp
    rw [hfun]
    convert hp.add hq using 1
    ext w
    simp [map_add, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have hfun : evalEuclidean (p * X j) =
        fun y ↦ evalEuclidean p y * (EuclideanSpace.proj (𝕜 := ℝ) j) y := by
      ext y
      simp
    rw [hfun]
    convert hp.mul (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt using 1
    ext w
    simp only [sum_apply, smul_apply, add_apply, EuclideanSpace.coe_proj, smul_eq_mul,
      pderiv_mul, evalEuclidean_add, evalEuclidean_mul, evalEuclidean_X, pderiv_X, Pi.single_apply]
    have hsplit :
        ∑ i : Fin n,
            (evalEuclidean (pderiv i p) x * x j +
              evalEuclidean p x * evalEuclidean (if j = i then 1 else 0) x) * w i =
          x j * (∑ i : Fin n, evalEuclidean (pderiv i p) x * w i) +
            ∑ i : Fin n, if j = i then evalEuclidean p x * w i else 0 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp <;> ring
    rw [hsplit, Finset.sum_ite_eq]
    simp [add_comm, mul_comm]

/-- Coordinate expansion of `fderiv ℝ (evalEuclidean f) x` in the standard dual basis
`EuclideanSpace.proj i`. -/
theorem fderiv_evalEuclidean (f : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (evalEuclidean f) x =
      ∑ i : Fin n, evalEuclidean (pderiv i f) x • EuclideanSpace.proj (𝕜 := ℝ) i :=
  (hasFDerivAt_evalEuclidean f x).fderiv

/-- Applying `fderiv ℝ (evalEuclidean f) x` to a tangent vector `w : EuclideanSpace ℝ (Fin n)`
computes `∑ i, w i * evalEuclidean (pderiv i f) x`. -/
theorem fderiv_evalEuclidean_apply (f : MvPolynomial (Fin n) ℝ)
    (x w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (evalEuclidean f) x w = ∑ i : Fin n, w i * evalEuclidean (pderiv i f) x := by
  rw [fderiv_evalEuclidean]
  simp [mul_comm]

/-- Directional Fréchet derivative compatibility: differentiating `evalEuclidean f` at `x` along
`realPolyVecField χ x` equals evaluating the algebraic derivation `mkDerivation ℝ χ f` at `x`. -/
theorem fderiv_evalEuclidean_apply_realPolyVecField (χ : Fin n → MvPolynomial (Fin n) ℝ)
    (f : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (evalEuclidean f) x (realPolyVecField χ x) =
      evalEuclidean (mkDerivation ℝ χ f) x := by
  rw [fderiv_evalEuclidean_apply, mkDerivation_apply_eq_sum_pderiv, evalEuclidean_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- Componentwise formula for the Fréchet derivative of `realPolyVecField χ` at `x` applied to `w`.
-/
theorem fderiv_realPolyVecField_apply (χ : Fin n → MvPolynomial (Fin n) ℝ)
    (x w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (realPolyVecField χ) x w =
      WithLp.toLp 2 fun i ↦ fderiv ℝ (evalEuclidean (χ i)) x w := by
  have hpi : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ fun i ↦ evalEuclidean (χ i) y)
      (ContinuousLinearMap.pi fun i ↦ fderiv ℝ (evalEuclidean (χ i)) x) x :=
    hasFDerivAt_pi.mpr fun i ↦ (differentiable_evalEuclidean (χ i) x).hasFDerivAt
  have hlp : HasFDerivAt (realPolyVecField χ)
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.pi fun i ↦ fderiv ℝ (evalEuclidean (χ i)) x) x :=
    (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp x hpi
  rw [hlp.fderiv]
  rfl

/-- Pointwise compatibility of `realPolyVecField` with `polyLieBracket` and the analytic vector
field Lie bracket `VectorField.lieBracket`. -/
theorem realPolyVecField_polyLieBracket_apply (χ₁ χ₂ : Fin n → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    realPolyVecField (polyLieBracket χ₁ χ₂) x =
      VectorField.lieBracket ℝ (realPolyVecField χ₁) (realPolyVecField χ₂) x := by
  ext i
  rw [VectorField.lieBracket, PiLp.sub_apply, fderiv_realPolyVecField_apply,
    fderiv_realPolyVecField_apply]
  simp only [fderiv_evalEuclidean_apply_realPolyVecField,
    realPolyVecField_ofLp_apply, polyLieBracket_apply, evalEuclidean_sub]

/-- Compatibility of `realPolyVecField` with `polyLieBracket` and `VectorField.lieBracket`. -/
@[simp, grind =]
theorem realPolyVecField_polyLieBracket (χ₁ χ₂ : Fin n → MvPolynomial (Fin n) ℝ) :
    realPolyVecField (polyLieBracket χ₁ χ₂) =
      VectorField.lieBracket ℝ (realPolyVecField χ₁) (realPolyVecField χ₂) := by
  ext x i
  rw [realPolyVecField_polyLieBracket_apply]

end AnalyticAndCompatibility

end PaperLib.MvPolynomial

/-! ### 4. Orbital Derivative Characterization of First Integrals -/

namespace PaperLib.Dynamics

section OrbitalDerivative

variable {n : ℕ}

/-- If `H` is differentiable on an open set `U` and `fderiv ℝ H x (v x) = 0` for all `x ∈ U`, then
`H ∘ γ` is constant along every integral curve `γ` of `v` in `U`. -/
theorem eq_of_isIntegralCurveIn_of_fderiv_eq_zero
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} {H : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : IsOpen U) (hH : DifferentiableOn ℝ H U)
    (hderiv : ∀ x ∈ U, fderiv ℝ H x (v x) = 0)
    {I : Set ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : IsIntegralCurveIn v U I γ)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    H (γ s) = H (γ t) := by
  have hcomp : ∀ τ ∈ I, HasDerivAt (H ∘ γ) 0 τ := by
    intro τ hτ
    have hγτ : γ τ ∈ U := hγ.mapsTo hτ
    have hHτ : HasFDerivAt H (fderiv ℝ H (γ τ)) (γ τ) :=
      ((hH (γ τ) hγτ).differentiableAt (hU.mem_nhds hγτ)).hasFDerivAt
    simpa [hderiv (γ τ) hγτ] using hHτ.comp_hasDerivAt τ (hγ.hasDerivAt hτ)
  exact hγ.isOpen.is_const_of_deriv_eq_zero hγ.convex.isPreconnected
    (fun τ hτ ↦ (hcomp τ hτ).differentiableAt.differentiableWithinAt)
    (fun τ hτ ↦ (hcomp τ hτ).deriv) hs ht

/-- **Orbital Derivative Characterization of Constancy Along Integral Curves**: for an open set
`U ⊆ EuclideanSpace ℝ (Fin n)`, a `C^1` vector field `v` on `U`, and a function `H` differentiable
on `U`, `H ∘ γ` is constant along every integral curve `γ` of `v` in `U` if and only if
`fderiv ℝ H x (v x) = 0` for all `x ∈ U`. -/
theorem forall_isIntegralCurveIn_eq_iff_fderiv_eq_zero
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} {H : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 1 v U) (hH : DifferentiableOn ℝ H U) :
    (∀ (I : Set ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)),
      IsIntegralCurveIn v U I γ → ∀ s ∈ I, ∀ t ∈ I, H (γ s) = H (γ t)) ↔
      ∀ x ∈ U, fderiv ℝ H x (v x) = 0 := by
  refine ⟨fun hconst x hx ↦ ?_,
    fun hderiv I γ hγ s hs t ht ↦ eq_of_isIntegralCurveIn_of_fderiv_eq_zero hU hH hderiv hγ hs ht⟩
  have hvx : ContDiffAt ℝ 1 v x := hv.contDiffAt (hU.mem_nhds hx)
  obtain ⟨γ, hγ0, ε, hε, hγ_deriv⟩ :=
    hvx.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (0 - ε) (0 + ε) := by simp [hε]
  have hγ_cont : ContinuousAt γ 0 := (hγ_deriv 0 h0_mem).continuousAt
  have hpre : γ ⁻¹' U ∈ 𝓝 (0 : ℝ) := hγ_cont.preimage_mem_nhds (by simpa [hγ0] using hU.mem_nhds hx)
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.mem_nhds_iff.mp hpre
  let δ : ℝ := min ε δ₁
  have hδ : 0 < δ := lt_min hε hδ₁
  let I : Set ℝ := Set.Ioo (-δ) δ
  have hI_curve : IsIntegralCurveIn v U I γ := by
    refine ⟨isOpen_Ioo, convex_Ioo (-δ) δ, ?_, fun t ht ↦ ?_⟩
    · intro t ht
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [ht.1, min_le_right ε δ₁], by linarith [ht.2, min_le_right ε δ₁]⟩
    · apply hγ_deriv t
      exact ⟨by linarith [ht.1, min_le_left ε δ₁], by linarith [ht.2, min_le_left ε δ₁]⟩
  have h0I : (0 : ℝ) ∈ I := by simp [I, hδ]
  have hev : H ∘ γ =ᶠ[𝓝 0] fun _ ↦ H x := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ] with t ht
    simpa [Function.comp_apply, hγ0] using hconst I γ hI_curve t ht 0 h0I
  have hcomp0 : HasDerivAt (H ∘ γ) 0 0 := (hasDerivAt_const 0 (H x)).congr_of_eventuallyEq hev
  have hHx : HasFDerivAt H (fderiv ℝ H x) x :=
    ((hH x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  have hγ0_deriv : HasDerivAt γ (v x) 0 := by simpa [hγ0] using hγ_deriv 0 h0_mem
  have hchain : HasDerivAt (H ∘ γ) (fderiv ℝ H x (v x)) 0 :=
    hHx.comp_hasDerivAt_of_eq 0 hγ0_deriv hγ0.symm
  exact hchain.unique hcomp0

/-- Constructor for `IsAnalyticFirstIntegralOn` from vanishing orbital derivative on an open set
`U`. -/
theorem IsAnalyticFirstIntegralOn.of_fderiv_eq_zero
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} {H : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : IsOpen U) (hH : AnalyticOnNhd ℝ H U) (hnc : ¬ ∃ c : ℝ, ∀ x ∈ U, H x = c)
    (hderiv : ∀ x ∈ U, fderiv ℝ H x (v x) = 0) :
    IsAnalyticFirstIntegralOn v U H := by
  have hH_diff : DifferentiableOn ℝ H U :=
    (hH.contDiffOn_of_completeSpace (n := 1)).differentiableOn one_ne_zero
  exact ⟨hH, hnc, fun I γ hγ s hs t ht ↦
    eq_of_isIntegralCurveIn_of_fderiv_eq_zero hU hH_diff hderiv hγ hs ht⟩

/-- **Orbital Derivative Characterization of Analytic First Integrals**: on an open set `U` for a
`C^1` vector field `v`, `H` is an analytic first integral of `v` on `U` if and only if `H` is
real-analytic on `U`, non-constant on `U`, and satisfies `fderiv ℝ H x (v x) = 0` for all `x ∈ U`.
-/
theorem isAnalyticFirstIntegralOn_iff_fderiv_eq_zero
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} {H : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 1 v U) :
    IsAnalyticFirstIntegralOn v U H ↔
      AnalyticOnNhd ℝ H U ∧ (¬ ∃ c : ℝ, ∀ x ∈ U, H x = c) ∧
        ∀ x ∈ U, fderiv ℝ H x (v x) = 0 := by
  refine ⟨fun h ↦ ?_,
    fun ⟨hH, hnc, hderiv⟩ ↦ IsAnalyticFirstIntegralOn.of_fderiv_eq_zero hU hH hnc hderiv⟩
  obtain ⟨hH, hnc, hconst⟩ := isAnalyticFirstIntegralOn_iff.mp h
  have hH_diff : DifferentiableOn ℝ H U :=
    (hH.contDiffOn_of_completeSpace (n := 1)).differentiableOn one_ne_zero
  exact ⟨hH, hnc, (forall_isIntegralCurveIn_eq_iff_fderiv_eq_zero hU hv hH_diff).mp hconst⟩

/-- An analytic first integral `H` of a `C^1` vector field `v` on an open set `U` has vanishing
orbital derivative `fderiv ℝ H x (v x) = 0` at every `x ∈ U`. -/
theorem IsAnalyticFirstIntegralOn.fderiv_eq_zero
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} {H : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsAnalyticFirstIntegralOn v U H) (hU : IsOpen U) (hv : ContDiffOn ℝ 1 v U)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    fderiv ℝ H x (v x) = 0 :=
  ((isAnalyticFirstIntegralOn_iff_fderiv_eq_zero hU hv).mp h).2.2 x hx

/-- Every `C^ω` (`k = ⊤`) first integral in the sense of `IsFirstIntegralOn` on a nonempty open
set `U` is an analytic first integral in the sense of `IsAnalyticFirstIntegralOn`. -/
theorem IsFirstIntegralOn.isAnalyticFirstIntegralOn
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} {H : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : IsOpen U) (hUne : U.Nonempty) (h : IsFirstIntegralOn ⊤ v H U) :
    IsAnalyticFirstIntegralOn v U H :=
  IsAnalyticFirstIntegralOn.of_fderiv_eq_zero hU (h.analyticOnNhd hU)
    (h.not_const hU hUne) fun _ hx ↦ h.fderiv_eq_zero hx

/-- On a preconnected open set `U` for a `C^1` vector field `v`, every analytic first integral in
the sense of `IsAnalyticFirstIntegralOn` is a `C^ω` first integral in the sense of
`IsFirstIntegralOn ⊤`. -/
theorem IsAnalyticFirstIntegralOn.isFirstIntegralOn
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} {H : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hv : ContDiffOn ℝ 1 v U)
    (h : IsAnalyticFirstIntegralOn v U H) :
    IsFirstIntegralOn ⊤ v H U := by
  refine ⟨le_top, h.analyticOnNhd.contDiffOn_of_completeSpace, ?_,
    fun _ hx ↦ h.fderiv_eq_zero hU hv hx⟩
  intro V hVU hVo ⟨z₀, hz₀⟩
  by_contra! hconst
  have hev : H =ᶠ[𝓝 z₀] fun _ ↦ H z₀ :=
    Filter.eventuallyEq_of_mem (hVo.mem_nhds hz₀) fun y hy ↦ hconst y hy z₀ hz₀
  have heq : Set.EqOn H (fun _ ↦ H z₀) U :=
    h.analyticOnNhd.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hUc (hVU hz₀) hev
  exact h.not_const ⟨H z₀, fun x hx ↦ heq hx⟩

/-- On a nonempty preconnected open set `U` for a `C^1` vector field `v`,
`IsAnalyticFirstIntegralOn v U H` coincides with `IsFirstIntegralOn ⊤ v H U`. -/
theorem isAnalyticFirstIntegralOn_iff_isFirstIntegralOn
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} {H : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hUne : U.Nonempty) (hv : ContDiffOn ℝ 1 v U) :
    IsAnalyticFirstIntegralOn v U H ↔ IsFirstIntegralOn ⊤ v H U :=
  ⟨fun h ↦ h.isFirstIntegralOn hU hUc hv, fun h ↦ h.isAnalyticFirstIntegralOn hU hUne⟩

/-- Every `C^ω` completely integrable system in the sense of `IsCompletelyIntegrableOn ⊤` on a
dense open set `U ⊆ EuclideanSpace ℝ (Fin n)` with `1 ≤ n` is completely integrable in the sense
of `IsCompletelyIntegrable`. -/
theorem IsCompletelyIntegrableOn.isCompletelyIntegrable
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (hn : 1 ≤ n) (hU : IsOpen U) (hU_dense : Dense U)
    (h : IsCompletelyIntegrableOn ⊤ v U) :
    IsCompletelyIntegrable v := by
  obtain ⟨H, hfi, hind⟩ := h
  obtain ⟨W, hWo, hWU, hWclosure, hWli⟩ := hind.isDenselyIndependentOn hU
  have hW_dense : Dense W := by
    rw [dense_iff_closure_eq]
    exact Set.eq_univ_of_univ_subset <|
      hU_dense.closure_eq.symm.subset.trans ((closure_mono hWclosure).trans closure_closure.subset)
  have hW_ne : W.Nonempty := hW_dense.nonempty
  let e : Fin (n - 1) ≃ Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1) :=
    finCongr (by rw [finrank_euclideanSpace_fin])
  refine ⟨hn, W, hWo, hW_dense, fun k ↦ H (e k), ?_, ?_⟩
  · intro k
    exact ((hfi (e k)).mono hWU).isAnalyticFirstIntegralOn hWo hW_ne
  · intro x hx
    exact (hWli x hx).comp e e.injective

/-- Every globally `C^ω` completely integrable system on `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`) is
completely integrable in the sense of `IsCompletelyIntegrable`. -/
theorem IsCompletelyIntegrableOn.isCompletelyIntegrable_univ
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hn : 1 ≤ n) (h : IsCompletelyIntegrableOn ⊤ v Set.univ) :
    IsCompletelyIntegrable v :=
  h.isCompletelyIntegrable hn isOpen_univ dense_univ

/-- For a globally `C^1` vector field `v` on `EuclideanSpace ℝ (Fin n)`, analytic complete
integrability `IsCompletelyIntegrable v` implies `IsCompletelyIntegrableOn ⊤ v U` on some dense
open set `U`. -/
theorem IsCompletelyIntegrable.exists_isCompletelyIntegrableOn
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv : ContDiffOn ℝ 1 v Set.univ) (h : IsCompletelyIntegrable v) :
    ∃ U : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen U ∧ Dense U ∧ IsCompletelyIntegrableOn ⊤ v U := by
  obtain ⟨_, U, hUo, hUdense, H, hfi, hli⟩ := h
  refine ⟨U, hUo, hUdense, ?_⟩
  let e : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1) ≃ Fin (n - 1) :=
    finCongr (by rw [finrank_euclideanSpace_fin])
  refine ⟨fun j ↦ H (e j), fun j ↦ ?_, U, isFullMeasureOpenOn_self hUo, fun x hx ↦
    (hli x hx).comp e e.injective⟩
  exact ⟨le_top, (hfi (e j)).analyticOnNhd.contDiffOn_of_completeSpace,
    isLocallyNonconstantOn_of_fderiv_ne_zero_dense subset_closure
      fun x hx ↦ (hli x hx).ne_zero (e j),
    fun _ hx ↦ (hfi (e j)).fderiv_eq_zero hUo (hv.mono (Set.subset_univ _)) hx⟩

end OrbitalDerivative

end PaperLib.Dynamics

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

/-- Orbital-derivative characterization of `PaperLib.Dynamics.IsAnalyticFirstIntegralOn` for the
polynomial vector field `realPolyVecField χ` on any open set `U ⊆ EuclideanSpace ℝ (Fin n)`. -/
theorem isAnalyticFirstIntegralOn_realPolyVecField_iff {n : ℕ}
    {χ : Fin n → MvPolynomial (Fin n) ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {H : EuclideanSpace ℝ (Fin n) → ℝ} (hU : IsOpen U) :
    PaperLib.Dynamics.IsAnalyticFirstIntegralOn (realPolyVecField χ) U H ↔
      AnalyticOnNhd ℝ H U ∧ (¬ ∃ c : ℝ, ∀ x ∈ U, H x = c) ∧
        ∀ x ∈ U, fderiv ℝ H x (realPolyVecField χ x) = 0 :=
  PaperLib.Dynamics.isAnalyticFirstIntegralOn_iff_fderiv_eq_zero hU
    (contDiff_realPolyVecField χ).contDiffOn

end PaperLib.MvPolynomial

/-! ### 5. Schwarz Commutator Identity and Lie Persistence of Analytic First Integrals -/

namespace PaperLib.Dynamics

section LiePersistence

variable {n : ℕ}

/-- If `U` is open, `v` is `C^1` on `U`, and `H` is `C^2` on `U`, then the orbital derivative
`y ↦ fderiv ℝ H y (v y)` is differentiable on `U`. -/
theorem differentiableOn_fderiv_apply
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} {H : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 1 v U) (hH : ContDiffOn ℝ 2 H U) :
    DifferentiableOn ℝ (fun y ↦ fderiv ℝ H y (v y)) U := by
  intro x hx
  have hmem : U ∈ 𝓝 x := hU.mem_nhds hx
  have hdH : DifferentiableAt ℝ (fderiv ℝ H) x :=
    ((hH.contDiffAt hmem).fderiv_right (le_rfl : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
      one_ne_zero
  have hdv : DifferentiableAt ℝ v x := (hv.contDiffAt hmem).differentiableAt one_ne_zero
  exact (hdH.clm_apply hdv).differentiableWithinAt

/-- **Schwarz Commutator Identity for Orbital Derivatives**: on an open set `U`, if `v, w` are
`C^1` on `U` and `H` is `C^2` on `U`, then `φ y = fderiv ℝ H y (v y)` and `ψ y = fderiv ℝ H y (w y)`
are differentiable on `U` and satisfy
`fderiv ℝ H x (VectorField.lieBracket ℝ v w x) = fderiv ℝ ψ x (v x) - fderiv ℝ φ x (w x)` for every
`x ∈ U`. -/
theorem schwarz_commutator_lieBracket
    {v w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} {H : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 1 v U) (hw : ContDiffOn ℝ 1 w U)
    (hH : ContDiffOn ℝ 2 H U) :
    DifferentiableOn ℝ (fun y ↦ fderiv ℝ H y (v y)) U ∧
      DifferentiableOn ℝ (fun y ↦ fderiv ℝ H y (w y)) U ∧
      ∀ x ∈ U,
        fderiv ℝ H x (VectorField.lieBracket ℝ v w x) =
          fderiv ℝ (fun y ↦ fderiv ℝ H y (w y)) x (v x) -
            fderiv ℝ (fun y ↦ fderiv ℝ H y (v y)) x (w x) := by
  refine ⟨differentiableOn_fderiv_apply hU hv hH, differentiableOn_fderiv_apply hU hw hH, ?_⟩
  intro x hx
  have hmem : U ∈ 𝓝 x := hU.mem_nhds hx
  have hHx : ContDiffAt ℝ 2 H x := hH.contDiffAt hmem
  have hsymm : IsSymmSndFDerivAt ℝ H x := hHx.isSymmSndFDerivAt (by simp)
  exact VectorField.fderiv_apply_lieBracket_of_isSymmSndFDerivAt hHx hsymm
    ((hv.contDiffAt hmem).differentiableAt one_ne_zero)
    ((hw.contDiffAt hmem).differentiableAt one_ne_zero)

/-- **Lie Persistence of Analytic First Integrals**: if `U` is open, `v, w` are `C^2` on `U`, and
`H` is a common analytic first integral of `v` and `w` on `U`, then `H` is an analytic first
integral of `VectorField.lieBracket ℝ v w` on `U`. -/
theorem IsAnalyticFirstIntegralOn.lieBracket
    {v w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} {H : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 2 v U) (hw : ContDiffOn ℝ 2 w U)
    (hHv : IsAnalyticFirstIntegralOn v U H) (hHw : IsAnalyticFirstIntegralOn w U H) :
    IsAnalyticFirstIntegralOn (VectorField.lieBracket ℝ v w) U H := by
  have hv1 : ContDiffOn ℝ 1 v U := hv.of_le one_le_two
  have hw1 : ContDiffOn ℝ 1 w U := hw.of_le one_le_two
  have hvw1 : ContDiffOn ℝ 1 (VectorField.lieBracket ℝ v w) U := by
    intro x hx
    have hmem : U ∈ 𝓝 x := hU.mem_nhds hx
    exact ((hv.contDiffAt hmem).lieBracket_vectorField (hw.contDiffAt hmem)
      (le_rfl : (1 : WithTop ℕ∞) + 1 ≤ 2)).contDiffWithinAt
  have hH2 : ContDiffOn ℝ 2 H U := hHv.analyticOnNhd.contDiffOn_of_completeSpace
  have hcomm := (schwarz_commutator_lieBracket hU hv1 hw1 hH2).2.2
  refine (isAnalyticFirstIntegralOn_iff_fderiv_eq_zero hU hvw1).mpr
    ⟨hHv.analyticOnNhd, hHv.not_const, fun x hx ↦ ?_⟩
  have hmem : U ∈ 𝓝 x := hU.mem_nhds hx
  have hφ_eq : (fun y ↦ fderiv ℝ H y (v y)) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hmem] with y hy
    exact hHv.fderiv_eq_zero hU hv1 hy
  have hψ_eq : (fun y ↦ fderiv ℝ H y (w y)) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hmem] with y hy
    exact hHw.fderiv_eq_zero hU hw1 hy
  rw [hcomm x hx, hψ_eq.fderiv_eq, hφ_eq.fderiv_eq]
  simp

end LiePersistence

end PaperLib.Dynamics

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

/-- Every common analytic first integral of `realPolyVecField χ₁` and `realPolyVecField χ₂` on an
open set `U ⊆ EuclideanSpace ℝ (Fin n)` is also an analytic first integral of
`realPolyVecField (polyLieBracket χ₁ χ₂)` on `U`. -/
theorem isAnalyticFirstIntegralOn_realPolyVecField_polyLieBracket {n : ℕ}
    {χ₁ χ₂ : Fin n → MvPolynomial (Fin n) ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {H : EuclideanSpace ℝ (Fin n) → ℝ} (hU : IsOpen U)
    (h₁ : PaperLib.Dynamics.IsAnalyticFirstIntegralOn (realPolyVecField χ₁) U H)
    (h₂ : PaperLib.Dynamics.IsAnalyticFirstIntegralOn (realPolyVecField χ₂) U H) :
    PaperLib.Dynamics.IsAnalyticFirstIntegralOn (realPolyVecField (polyLieBracket χ₁ χ₂)) U H := by
  rw [realPolyVecField_polyLieBracket]
  exact PaperLib.Dynamics.IsAnalyticFirstIntegralOn.lieBracket hU
    (contDiff_realPolyVecField χ₁).contDiffOn
    (contDiff_realPolyVecField χ₂).contDiffOn h₁ h₂

end PaperLib.MvPolynomial

/-! ### 6. Principal Nonvanishing Locus and Darboux Rational First Integrals -/

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

section RationalFirstIntegrals

variable {n : ℕ}

/-- The principal nonvanishing locus `U_D = {x ∈ EuclideanSpace ℝ (Fin n) | evalEuclidean D x ≠ 0}`
of a polynomial `D : MvPolynomial (Fin n) ℝ`. -/
def nonvanishingLocus (D : MvPolynomial (Fin n) ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | evalEuclidean D x ≠ 0}

theorem nonvanishingLocus_def (D : MvPolynomial (Fin n) ℝ) :
    nonvanishingLocus D = {x | evalEuclidean D x ≠ 0} := by rfl

@[simp, grind =]
theorem mem_nonvanishingLocus_iff {D : MvPolynomial (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ nonvanishingLocus D ↔ evalEuclidean D x ≠ 0 :=
  Iff.rfl

@[simp, grind =] theorem nonvanishingLocus_zero :
    nonvanishingLocus (0 : MvPolynomial (Fin n) ℝ) = ∅ := by ext x; simp

@[simp, grind =] theorem nonvanishingLocus_one :
    nonvanishingLocus (1 : MvPolynomial (Fin n) ℝ) = Set.univ := by ext x; simp

/-- The nonvanishing locus of a product is the intersection of the nonvanishing loci. -/
theorem nonvanishingLocus_mul (D₁ D₂ : MvPolynomial (Fin n) ℝ) :
    nonvanishingLocus (D₁ * D₂) = nonvanishingLocus D₁ ∩ nonvanishingLocus D₂ := by
  ext x
  simp

/-- For `k ≠ 0`, the nonvanishing locus of `D ^ k` coincides with that of `D`. -/
theorem nonvanishingLocus_pow (D : MvPolynomial (Fin n) ℝ) {k : ℕ} (hk : k ≠ 0) :
    nonvanishingLocus (D ^ k) = nonvanishingLocus D := by
  ext x
  simp [pow_ne_zero_iff hk]

/-- For every polynomial `D`, its principal nonvanishing locus `nonvanishingLocus D` is open in
`EuclideanSpace ℝ (Fin n)`. -/
theorem isOpen_nonvanishingLocus (D : MvPolynomial (Fin n) ℝ) :
    IsOpen (nonvanishingLocus D) :=
  isOpen_ne_fun (continuous_evalEuclidean D) continuous_const

/-- For every nonzero polynomial `D ≠ 0`, its principal nonvanishing locus `nonvanishingLocus D` is
dense in `EuclideanSpace ℝ (Fin n)`. -/
theorem dense_nonvanishingLocus {D : MvPolynomial (Fin n) ℝ} (hD : D ≠ 0) :
    Dense (nonvanishingLocus D) := by
  rw [Metric.dense_iff]
  intro x₀ r hr
  by_contra! hvan
  have hcont : Continuous (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous
  have hnhds : (WithLp.toLp 2) ⁻¹' Metric.ball x₀ r ∈ 𝓝 x₀.ofLp :=
    hcont.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let s : Fin n → Set ℝ := fun i ↦ Set.Ioo (x₀ i - δ) (x₀ i + δ)
  have hs_inf : ∀ i : Fin n, (s i).Infinite := fun i ↦ Set.Ioo_infinite (by linarith)
  refine hD (_root_.MvPolynomial.funext_set s hs_inf fun y hy ↦ ?_)
  have hy_ball : y ∈ Metric.ball x₀.ofLp δ := by
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    intro i
    have hyi : y i ∈ Set.Ioo (x₀ i - δ) (x₀ i + δ) := hy i (Set.mem_univ i)
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hyi.1], by linarith [hyi.2]⟩
  have htoLp : WithLp.toLp 2 y ∈ Metric.ball x₀ r := hball hy_ball
  have hnot : WithLp.toLp 2 y ∉ nonvanishingLocus D := fun hmem ↦
    Set.eq_empty_iff_forall_notMem.mp hvan (WithLp.toLp 2 y) ⟨htoLp, hmem⟩
  rw [mem_nonvanishingLocus_iff, not_not] at hnot
  simpa [evalEuclidean_def] using hnot

/-- Pointwise evaluation `H_{N, D}(x) = N(x) / D(x)` of a formal rational function `N / D` on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def ratEval (N D : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  evalEuclidean N x / evalEuclidean D x

theorem ratEval_def (N D : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ratEval N D x = evalEuclidean N x / evalEuclidean D x := by rfl

@[simp, grind =]
theorem ratEval_apply (N D : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ratEval N D x = evalEuclidean N x / evalEuclidean D x := by rfl

@[simp, grind =] theorem ratEval_zero_left (D : MvPolynomial (Fin n) ℝ) :
    ratEval (0 : MvPolynomial (Fin n) ℝ) D = 0 := by ext x; simp

/-- The rational evaluation map `ratEval N D` is real-analytic on neighborhoods of the principal
nonvanishing locus `nonvanishingLocus D`. -/
theorem analyticOnNhd_ratEval (N D : MvPolynomial (Fin n) ℝ) :
    AnalyticOnNhd ℝ (ratEval N D) (nonvanishingLocus D) :=
  ((analyticOnNhd_evalEuclidean N).mono (Set.subset_univ _)).div
    ((analyticOnNhd_evalEuclidean D).mono (Set.subset_univ _)) fun _ hx ↦ hx

/-- Quotient-rule directional Fréchet derivative of `ratEval N D` at `x ∈ nonvanishingLocus D`. -/
theorem fderiv_ratEval_apply (N D : MvPolynomial (Fin n) ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonvanishingLocus D) (w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (ratEval N D) x w =
      (fderiv ℝ (evalEuclidean N) x w * evalEuclidean D x -
          evalEuclidean N x * fderiv ℝ (evalEuclidean D) x w) /
        evalEuclidean D x ^ 2 := by
  have hfun : ratEval N D = evalEuclidean N * fun y ↦ (evalEuclidean D y)⁻¹ := by
    ext y
    simp [div_eq_mul_inv]
  have hN : HasFDerivAt (evalEuclidean N) (fderiv ℝ (evalEuclidean N) x) x :=
    (differentiable_evalEuclidean N x).hasFDerivAt
  have hD : HasFDerivAt (evalEuclidean D) (fderiv ℝ (evalEuclidean D) x) x :=
    (differentiable_evalEuclidean D x).hasFDerivAt
  have hinv : HasFDerivAt (fun y ↦ (evalEuclidean D y)⁻¹)
      ((-ContinuousLinearMap.mulLeftRight ℝ ℝ (evalEuclidean D x)⁻¹ (evalEuclidean D x)⁻¹).comp
        (fderiv ℝ (evalEuclidean D) x)) x :=
    (hasFDerivAt_inv' (𝕜 := ℝ) hx).comp x hD
  have hprod := hN.mul hinv
  rw [← hfun] at hprod
  rw [hprod.fderiv]
  have hD0 : evalEuclidean D x ≠ 0 := hx
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.mulLeftRight_apply, smul_eq_mul]
  field_simp
  ring

/-- Quotient-rule orbital derivative of `ratEval N D` along `realPolyVecField χ` at
`x ∈ nonvanishingLocus D` in terms of the polynomial Wronskian
`mkDerivation ℝ χ N * D - N * mkDerivation ℝ χ D`. -/
theorem fderiv_ratEval_apply_realPolyVecField (χ : Fin n → MvPolynomial (Fin n) ℝ)
    (N D : MvPolynomial (Fin n) ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonvanishingLocus D) :
    fderiv ℝ (ratEval N D) x (realPolyVecField χ x) =
      evalEuclidean (mkDerivation ℝ χ N * D - N * mkDerivation ℝ χ D) x /
        evalEuclidean D x ^ 2 := by
  rw [fderiv_ratEval_apply N D hx, fderiv_evalEuclidean_apply_realPolyVecField,
    fderiv_evalEuclidean_apply_realPolyVecField]
  simp

/-- `IsRationalFirstIntegral χ N D` asserts that `D ≠ 0` and the rational function `ratEval N D` is
an analytic first integral of `realPolyVecField χ` on the dense open set `nonvanishingLocus D`. -/
def IsRationalFirstIntegral (χ : Fin n → MvPolynomial (Fin n) ℝ)
    (N D : MvPolynomial (Fin n) ℝ) : Prop :=
  D ≠ 0 ∧ PaperLib.Dynamics.IsAnalyticFirstIntegralOn (realPolyVecField χ) (nonvanishingLocus D)
    (ratEval N D)

theorem isRationalFirstIntegral_def (χ : Fin n → MvPolynomial (Fin n) ℝ)
    (N D : MvPolynomial (Fin n) ℝ) :
    IsRationalFirstIntegral χ N D ↔
      D ≠ 0 ∧ PaperLib.Dynamics.IsAnalyticFirstIntegralOn (realPolyVecField χ)
        (nonvanishingLocus D) (ratEval N D) :=
  Iff.rfl

/-- Every rational first integral `N / D` has nonzero denominator `D ≠ 0`. -/
theorem IsRationalFirstIntegral.ne_zero {χ : Fin n → MvPolynomial (Fin n) ℝ}
    {N D : MvPolynomial (Fin n) ℝ} (h : IsRationalFirstIntegral χ N D) : D ≠ 0 :=
  h.1

/-- Every rational first integral `N / D` defines an analytic first integral on
`nonvanishingLocus D`. -/
theorem IsRationalFirstIntegral.isAnalyticFirstIntegralOn {χ : Fin n → MvPolynomial (Fin n) ℝ}
    {N D : MvPolynomial (Fin n) ℝ} (h : IsRationalFirstIntegral χ N D) :
    PaperLib.Dynamics.IsAnalyticFirstIntegralOn (realPolyVecField χ) (nonvanishingLocus D)
      (ratEval N D) :=
  h.2

private lemma exists_forall_ratEval_eq_iff {N D : MvPolynomial (Fin n) ℝ} (hD : D ≠ 0) :
    (∃ c : ℝ, ∀ x ∈ nonvanishingLocus D, ratEval N D x = c) ↔ ∃ c : ℝ, N = C c * D := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, sub_eq_zero.mp ?_⟩
    rw [← evalEuclidean_eq_zero_iff]
    have hzero_on : ∀ x ∈ nonvanishingLocus D, evalEuclidean (N - C c * D) x = 0 := by
      intro x hx
      have hdiv : evalEuclidean N x = c * evalEuclidean D x := (div_eq_iff hx).mp (hc x hx)
      simp [hdiv]
    have heq : evalEuclidean (N - C c * D) = fun _ ↦ (0 : ℝ) :=
      Continuous.ext_on (dense_nonvanishingLocus hD) (continuous_evalEuclidean _) continuous_const
        hzero_on
    exact fun x ↦ congr_fun heq x
  · rintro ⟨c, rfl⟩
    refine ⟨c, fun x hx ↦ ?_⟩
    rw [ratEval_apply, evalEuclidean_mul, evalEuclidean_C, mul_div_cancel_right₀ c hx]

/-- **Algebraic Criterion for Rational First Integrals**: for `D ≠ 0`, `ratEval N D` is a rational
first integral of `χ` on `nonvanishingLocus D` if and only if
`mkDerivation ℝ χ N * D - N * mkDerivation ℝ χ D = 0` and `N` is not a scalar multiple `C c * D` of
`D`. -/
theorem isRationalFirstIntegral_iff {χ : Fin n → MvPolynomial (Fin n) ℝ}
    {N D : MvPolynomial (Fin n) ℝ} (hD : D ≠ 0) :
    IsRationalFirstIntegral χ N D ↔
      mkDerivation ℝ χ N * D - N * mkDerivation ℝ χ D = 0 ∧ ¬ ∃ c : ℝ, N = C c * D := by
  rw [isRationalFirstIntegral_def,
    isAnalyticFirstIntegralOn_realPolyVecField_iff (isOpen_nonvanishingLocus D)]
  have han : AnalyticOnNhd ℝ (ratEval N D) (nonvanishingLocus D) := analyticOnNhd_ratEval N D
  rw [exists_forall_ratEval_eq_iff hD]
  let P : MvPolynomial (Fin n) ℝ := mkDerivation ℝ χ N * D - N * mkDerivation ℝ χ D
  have hderiv_iff :
      (∀ x ∈ nonvanishingLocus D, fderiv ℝ (ratEval N D) x (realPolyVecField χ x) = 0) ↔ P = 0 := by
    constructor
    · intro hzero
      rw [← evalEuclidean_eq_zero_iff]
      have hP_on : ∀ x ∈ nonvanishingLocus D, evalEuclidean P x = 0 := by
        intro x hx
        have hsq : evalEuclidean D x ^ 2 ≠ 0 := pow_ne_zero 2 hx
        have hq := hzero x hx
        rw [fderiv_ratEval_apply_realPolyVecField χ N D hx, div_eq_zero_iff] at hq
        exact hq.resolve_right hsq
      have heq : evalEuclidean P = fun _ ↦ (0 : ℝ) :=
        Continuous.ext_on (dense_nonvanishingLocus hD) (continuous_evalEuclidean P)
          continuous_const hP_on
      exact fun x ↦ congr_fun heq x
    · intro hP0 x hx
      rw [fderiv_ratEval_apply_realPolyVecField χ N D hx]
      change evalEuclidean P x / evalEuclidean D x ^ 2 = 0
      simp [hP0]
  rw [hderiv_iff]
  exact ⟨fun ⟨_, _, hnc, hP⟩ ↦ ⟨hP, hnc⟩, fun ⟨hP, hnc⟩ ↦ ⟨hD, han, hnc, hP⟩⟩

/-- Every rational first integral `N / D` defines a `C^ω` first integral in the sense of
`PaperLib.Dynamics.IsFirstIntegralOn ⊤` on `nonvanishingLocus D`. -/
theorem IsRationalFirstIntegral.isFirstIntegralOn {χ : Fin n → MvPolynomial (Fin n) ℝ}
    {N D : MvPolynomial (Fin n) ℝ} (h : IsRationalFirstIntegral χ N D) :
    PaperLib.Dynamics.IsFirstIntegralOn ⊤ (realPolyVecField χ) (ratEval N D)
      (nonvanishingLocus D) := by
  refine ⟨le_top, (analyticOnNhd_ratEval N D).contDiffOn_of_completeSpace, ?_,
    fun _ hx ↦ h.isAnalyticFirstIntegralOn.fderiv_eq_zero (isOpen_nonvanishingLocus D)
      (contDiff_realPolyVecField χ).contDiffOn hx⟩
  intro V hVU hVo ⟨z₀, hz₀⟩
  by_contra! hconst
  have hN_eq : N = C (ratEval N D z₀) * D := by
    have hev : evalEuclidean (N - C (ratEval N D z₀) * D) =ᶠ[𝓝 z₀] fun _ ↦ (0 : ℝ) := by
      refine Filter.eventuallyEq_of_mem (hVo.mem_nhds hz₀) fun y hy ↦ ?_
      have hyD : evalEuclidean D y ≠ 0 := hVU hy
      have hyval : ratEval N D y = ratEval N D z₀ := hconst y hy z₀ hz₀
      have hmul : evalEuclidean N y = ratEval N D z₀ * evalEuclidean D y :=
        (div_eq_iff hyD).mp hyval
      simp [hmul]
    have heq : Set.EqOn (evalEuclidean (N - C (ratEval N D z₀) * D)) (fun _ ↦ (0 : ℝ))
        Set.univ :=
      (analyticOnNhd_evalEuclidean _).eqOn_of_preconnected_of_eventuallyEq
        analyticOnNhd_const isPreconnected_univ (Set.mem_univ z₀) hev
    exact sub_eq_zero.mp (evalEuclidean_eq_zero_iff.mp fun x ↦ heq (Set.mem_univ x))
  exact ((isRationalFirstIntegral_iff h.ne_zero).mp h).2 ⟨ratEval N D z₀, hN_eq⟩

/-- Equivalence between `IsRationalFirstIntegral χ N D` and `D ≠ 0` paired with
`PaperLib.Dynamics.IsFirstIntegralOn ⊤` on `nonvanishingLocus D`. -/
theorem isRationalFirstIntegral_iff_isFirstIntegralOn {χ : Fin n → MvPolynomial (Fin n) ℝ}
    {N D : MvPolynomial (Fin n) ℝ} :
    IsRationalFirstIntegral χ N D ↔
      D ≠ 0 ∧ PaperLib.Dynamics.IsFirstIntegralOn ⊤ (realPolyVecField χ) (ratEval N D)
        (nonvanishingLocus D) :=
  ⟨fun h ↦ ⟨h.ne_zero, h.isFirstIntegralOn⟩, fun ⟨hD, hfi⟩ ↦
    ⟨hD, hfi.isAnalyticFirstIntegralOn (isOpen_nonvanishingLocus D)
      (dense_nonvanishingLocus hD).nonempty⟩⟩

end RationalFirstIntegrals

/-! ### 7. Darboux Rational First Integral from Dependent Cofactors -/

section DependentCofactors

/-- Over any commutative ring `R`, if `f` has cofactor `p * K` and `g` has cofactor `q * K` under
`χ`, then the Wronskian `D_χ(f ^ q) * g ^ p - f ^ q * D_χ(g ^ p)` vanishes identically. -/
theorem mkDerivation_pow_mul_sub_eq_zero_of_dependent_hasCofactor
    {R : Type*} [CommRing R] {σ : Type*} {χ : σ → MvPolynomial σ R}
    {f g K : MvPolynomial σ R} {p q : ℕ}
    (hf : HasCofactor χ f ((p : MvPolynomial σ R) * K))
    (hg : HasCofactor χ g ((q : MvPolynomial σ R) * K)) :
    mkDerivation R χ (f ^ q) * g ^ p - f ^ q * mkDerivation R χ (g ^ p) = 0 := by
  have hfq : mkDerivation R χ (f ^ q) =
      ((q : MvPolynomial σ R) * ((p : MvPolynomial σ R) * K)) * f ^ q :=
    hasCofactor_iff.mp (hf.pow q)
  have hgp : mkDerivation R χ (g ^ p) =
      ((p : MvPolynomial σ R) * ((q : MvPolynomial σ R) * K)) * g ^ p :=
    hasCofactor_iff.mp (hg.pow p)
  rw [hfq, hgp]
  ring

/-- **Darboux Dependent Cofactor Theorem** (algebraic non-proportionality form): if `f` has cofactor
`p * K` and `g ≠ 0` has cofactor `q * K` with respect to `χ`, and `f ^ q` is not a real scalar
multiple `C c * g ^ p`, then `f ^ q / g ^ p` is a rational first integral of `χ` on the dense open
set `nonvanishingLocus (g ^ p)`. -/
theorem isRationalFirstIntegral_pow_of_dependent_hasCofactor {n : ℕ}
    {χ : Fin n → MvPolynomial (Fin n) ℝ} {f g K : MvPolynomial (Fin n) ℝ} {p q : ℕ}
    (hf : HasCofactor χ f ((p : MvPolynomial (Fin n) ℝ) * K))
    (hg : HasCofactor χ g ((q : MvPolynomial (Fin n) ℝ) * K))
    (hg0 : g ≠ 0) (hnc : ¬ ∃ c : ℝ, f ^ q = C c * g ^ p) :
    IsRationalFirstIntegral χ (f ^ q) (g ^ p) :=
  (isRationalFirstIntegral_iff (pow_ne_zero p hg0)).mpr
    ⟨mkDerivation_pow_mul_sub_eq_zero_of_dependent_hasCofactor hf hg, hnc⟩

/-- **Darboux Dependent Cofactor Theorem** (pointwise non-constancy form): if `f` has cofactor
`p * K`, `g ≠ 0` has cofactor `q * K`, and `ratEval (f ^ q) (g ^ p)` is non-constant on
`nonvanishingLocus (g ^ p)`, then `f ^ q / g ^ p` is a rational first integral of `χ`. -/
theorem isRationalFirstIntegral_pow_of_dependent_hasCofactor_not_const {n : ℕ}
    {χ : Fin n → MvPolynomial (Fin n) ℝ} {f g K : MvPolynomial (Fin n) ℝ} {p q : ℕ}
    (hf : HasCofactor χ f ((p : MvPolynomial (Fin n) ℝ) * K))
    (hg : HasCofactor χ g ((q : MvPolynomial (Fin n) ℝ) * K))
    (hg0 : g ≠ 0)
    (hnc : ¬ ∃ c : ℝ, ∀ x ∈ nonvanishingLocus (g ^ p), ratEval (f ^ q) (g ^ p) x = c) :
    IsRationalFirstIntegral χ (f ^ q) (g ^ p) := by
  rw [exists_forall_ratEval_eq_iff (pow_ne_zero p hg0)] at hnc
  exact isRationalFirstIntegral_pow_of_dependent_hasCofactor hf hg hg0 hnc

/-- Full combined statement of the **Darboux Rational First Integral Theorem from Dependent
Cofactors**: if `HasCofactor χ f (p * K)`, `HasCofactor χ g (q * K)`, and `g ≠ 0`, then
`g ^ p ≠ 0`, the polynomial Wronskian of `f ^ q` and `g ^ p` vanishes, and non-proportionality
implies `IsRationalFirstIntegral χ (f ^ q) (g ^ p)`. -/
theorem darboux_dependent_cofactor_rational_integral {n : ℕ}
    {χ : Fin n → MvPolynomial (Fin n) ℝ} {f g K : MvPolynomial (Fin n) ℝ} {p q : ℕ}
    (hf : HasCofactor χ f ((p : MvPolynomial (Fin n) ℝ) * K))
    (hg : HasCofactor χ g ((q : MvPolynomial (Fin n) ℝ) * K))
    (hg0 : g ≠ 0) :
    g ^ p ≠ 0 ∧
      mkDerivation ℝ χ (f ^ q) * g ^ p - f ^ q * mkDerivation ℝ χ (g ^ p) = 0 ∧
      ((¬ ∃ c : ℝ, f ^ q = C c * g ^ p) → IsRationalFirstIntegral χ (f ^ q) (g ^ p)) :=
  ⟨pow_ne_zero p hg0, mkDerivation_pow_mul_sub_eq_zero_of_dependent_hasCofactor hf hg,
    isRationalFirstIntegral_pow_of_dependent_hasCofactor hf hg hg0⟩

end DependentCofactors

/-! ### 8. Complete-Integrability Infrastructure and Non-Degenerate Benchmark Witnesses -/

section Benchmarks

/-- The spatial axial-rotational polynomial vector field `(A * x₁, -A * x₀, 0)` on `ℝ³` modulated by
an arbitrary polynomial `A : MvPolynomial (Fin 3) ℝ`. -/
noncomputable def axialRotationalField (A : MvPolynomial (Fin 3) ℝ) :
    Fin 3 → MvPolynomial (Fin 3) ℝ :=
  ![A * X 1, -A * X 0, 0]

theorem axialRotationalField_def (A : MvPolynomial (Fin 3) ℝ) :
    axialRotationalField A = ![A * X 1, -A * X 0, 0] := by rfl

@[simp, grind =] theorem axialRotationalField_zero (A : MvPolynomial (Fin 3) ℝ) :
    axialRotationalField A 0 = A * X 1 := by rfl

@[simp, grind =] theorem axialRotationalField_one (A : MvPolynomial (Fin 3) ℝ) :
    axialRotationalField A 1 = -A * X 0 := by rfl

@[simp, grind =] theorem axialRotationalField_two (A : MvPolynomial (Fin 3) ℝ) :
    axialRotationalField A 2 = 0 := by rfl

private lemma cylRadiusSq_ne_zero :
    (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 3) ℝ) ≠ 0 := by
  intro h0
  have hev := congr_arg (eval ![1, 0, 0]) h0
  norm_num at hev

/-- For every polynomial `A : MvPolynomial (Fin 3) ℝ`, the spatial axial-rotational vector field
`realPolyVecField ![A * X 1, -A * X 0, 0]` on `EuclideanSpace ℝ (Fin 3)` is `C^ω` completely
integrable in the sense of `PaperLib.Dynamics.IsCompletelyIntegrableOn ⊤` on
`nonvanishingLocus (X 0 ^ 2 + X 1 ^ 2)`. -/
theorem isCompletelyIntegrableOn_axialRotationalField (A : MvPolynomial (Fin 3) ℝ) :
    PaperLib.Dynamics.IsCompletelyIntegrableOn ⊤
      (realPolyVecField ![A * X 1, -A * X 0, 0])
      (nonvanishingLocus (X 0 ^ 2 + X 1 ^ 2)) := by
  let D : MvPolynomial (Fin 3) ℝ := X 0 ^ 2 + X 1 ^ 2
  let U : Set (EuclideanSpace ℝ (Fin 3)) := nonvanishingLocus D
  have hU_open : IsOpen U := isOpen_nonvanishingLocus D
  let e : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1) ≃ Fin 2 :=
    finCongr (by rw [finrank_euclideanSpace_fin])
  let H : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1) →
      EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun j ↦ (![evalEuclidean D, evalEuclidean (X 2)] : Fin 2 → _) (e j)
  have hli : ∀ x ∈ U, LinearIndependent ℝ fun k : Fin 2 ↦
      fderiv ℝ ((![evalEuclidean D, evalEuclidean (X 2)] : Fin 2 → _) k) x := by
    intro x hx
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h_e2 := DFunLike.congr_fun hc (!₂[(0 : ℝ), 0, 1])
    have hH0_e2 : fderiv ℝ (evalEuclidean D) x (!₂[(0 : ℝ), 0, 1]) = 0 := by
      rw [fderiv_evalEuclidean_apply, Fin.sum_univ_three]
      simp [D]
    have hH1_e2 : fderiv ℝ (evalEuclidean (X 2 : MvPolynomial (Fin 3) ℝ)) x
        (!₂[(0 : ℝ), 0, 1]) = 1 := by
      rw [fderiv_evalEuclidean_apply, Fin.sum_univ_three]
      simp [pderiv_X]
    have hc1 : c 1 = 0 := by
      simpa [Fin.sum_univ_two, hH0_e2, hH1_e2] using h_e2
    have h_rad := DFunLike.congr_fun hc (!₂[x 0, x 1, 0])
    have hH0_rad : fderiv ℝ (evalEuclidean D) x (!₂[x 0, x 1, 0]) =
        2 * (x 0 ^ 2 + x 1 ^ 2) := by
      have hp0 : pderiv (0 : Fin 3) D = 2 * X 0 := by
        simp only [D, pow_two, map_add, Derivation.leibniz, smul_eq_mul, pderiv_X_self,
          pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0)]
        ring
      have hp1 : pderiv (1 : Fin 3) D = 2 * X 1 := by
        simp only [D, pow_two, map_add, Derivation.leibniz, smul_eq_mul, pderiv_X_self,
          pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1)]
        ring
      have h20 : (![x 0, x 1, 0] : Fin 3 → ℝ) 2 = 0 := rfl
      rw [fderiv_evalEuclidean_apply, Fin.sum_univ_three, hp0, hp1]
      change (![x 0, x 1, 0] : Fin 3 → ℝ) 0 * evalEuclidean (2 * X 0) x +
          (![x 0, x 1, 0] : Fin 3 → ℝ) 1 * evalEuclidean (2 * X 1) x +
          (![x 0, x 1, 0] : Fin 3 → ℝ) 2 * evalEuclidean (pderiv 2 D) x =
        2 * (x 0 ^ 2 + x 1 ^ 2)
      rw [h20]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, evalEuclidean_mul,
        evalEuclidean_ofNat, evalEuclidean_X, zero_mul, add_zero]
      ring
    have hH1_rad : fderiv ℝ (evalEuclidean (X 2 : MvPolynomial (Fin 3) ℝ)) x
        (!₂[x 0, x 1, 0]) = 0 := by
      rw [fderiv_evalEuclidean_apply, Fin.sum_univ_three]
      have h20 : (![x 0, x 1, 0] : Fin 3 → ℝ) 2 = 0 := rfl
      simp [pderiv_X, h20]
    have hx_ne : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by simpa [U, D] using hx
    have hc0 : c 0 = 0 := by
      have hmul : c 0 * (2 * (x 0 ^ 2 + x 1 ^ 2)) = 0 := by
        simpa [Fin.sum_univ_two, hc1, hH0_rad, hH1_rad] using h_rad
      exact (mul_eq_zero.mp hmul).resolve_right (mul_ne_zero two_ne_zero hx_ne)
    intro k
    fin_cases k
    · exact hc0
    · exact hc1
  refine ⟨H, fun j ↦ ?_, U, PaperLib.Dynamics.isFullMeasureOpenOn_self hU_open, fun x hx ↦
    (hli x hx).comp e e.injective⟩
  have hfi : ∀ k : Fin 2, PaperLib.Dynamics.IsFirstIntegralOn ⊤
      (realPolyVecField ![A * X 1, -A * X 0, 0])
      ((![evalEuclidean D, evalEuclidean (X 2)] : Fin 2 → _) k) U := by
    intro k
    refine ⟨le_top, ?_, ?_, ?_⟩
    · fin_cases k <;>
        exact ((analyticOnNhd_evalEuclidean _).contDiffOn_of_completeSpace).mono (Set.subset_univ _)
    · exact PaperLib.Dynamics.isLocallyNonconstantOn_of_fderiv_ne_zero_dense subset_closure
        fun x hx ↦ (hli x hx).ne_zero k
    · intro x _
      fin_cases k
      · dsimp
        rw [fderiv_evalEuclidean_apply_realPolyVecField]
        have hder : mkDerivation ℝ ![A * X 1, -A * X 0, 0] D = 0 := by
          simp only [D, pow_two, map_add, Derivation.leibniz, smul_eq_mul, mkDerivation_X,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
        rw [hder, evalEuclidean_zero]
      · dsimp
        rw [fderiv_evalEuclidean_apply_realPolyVecField]
        simp
  exact hfi (e j)

/-- For every polynomial `A : MvPolynomial (Fin 3) ℝ`, the spatial axial-rotational vector field
`realPolyVecField ![A * X 1, -A * X 0, 0]` on `EuclideanSpace ℝ (Fin 3)` is completely integrable,
witnessed by the analytic first integrals `x₀² + x₁²` and `x₂` on the dense open complement
`nonvanishingLocus (X 0 ^ 2 + X 1 ^ 2)` of the `x₂`-axis. -/
theorem isCompletelyIntegrable_axialRotationalField (A : MvPolynomial (Fin 3) ℝ) :
    PaperLib.Dynamics.IsCompletelyIntegrable (realPolyVecField ![A * X 1, -A * X 0, 0]) :=
  (isCompletelyIntegrableOn_axialRotationalField A).isCompletelyIntegrable (by decide)
    (isOpen_nonvanishingLocus _) (dense_nonvanishingLocus cylRadiusSq_ne_zero)

/-- Concrete Darboux rational first integral witness: for the planar weighted node
`![X 0, (2 : ℝ) • X 1]`, the rational function `X 0 ^ 2 / X 1` is a rational first integral on the
dense open set `nonvanishingLocus (X 1)`, derived directly from dependent cofactors `1` and `2`. -/
theorem isRationalFirstIntegral_planarWeightedNode :
    IsRationalFirstIntegral (![X 0, (2 : ℝ) • X 1] : Fin 2 → MvPolynomial (Fin 2) ℝ)
      (X 0 ^ 2) (X 1) := by
  let χ : Fin 2 → MvPolynomial (Fin 2) ℝ := ![X 0, (2 : ℝ) • X 1]
  have hf : HasCofactor χ (X 0) (((1 : ℕ) : MvPolynomial (Fin 2) ℝ) * 1) := by
    rw [hasCofactor_iff, mkDerivation_X]
    simp [χ]
  have hg : HasCofactor χ (X 1) (((2 : ℕ) : MvPolynomial (Fin 2) ℝ) * 1) := by
    rw [hasCofactor_iff, mkDerivation_X]
    simp [χ, Algebra.smul_def, algebraMap_eq, map_ofNat]
  have hg0 : (X 1 : MvPolynomial (Fin 2) ℝ) ≠ 0 := by
    intro h0
    have hev := congr_arg (eval ![0, 1]) h0
    norm_num at hev
  have hnc : ¬ ∃ c : ℝ, (X 0 : MvPolynomial (Fin 2) ℝ) ^ 2 = C c * (X 1) ^ 1 := by
    rintro ⟨c, hc⟩
    have hev := congr_arg (eval ![1, 0]) hc
    norm_num at hev
  simpa using isRationalFirstIntegral_pow_of_dependent_hasCofactor hf hg hg0 hnc

/-- Non-abelian $\mathfrak{so}(3)$ Lie-persistence benchmark witness: the two non-commuting spatial
rotation generators `χ₁ = ![-X 1, X 0, 0]` and `χ₂ = ![0, -X 2, X 1]` have nonzero polynomial Lie
bracket `polyLieBracket χ₁ χ₂ ≠ 0`, and their common analytic first integral
`evalEuclidean (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2)` persists as an analytic first integral of
`realPolyVecField (polyLieBracket χ₁ χ₂)` on `Set.univ`. -/
theorem isAnalyticFirstIntegralOn_so3_polyLieBracket :
    polyLieBracket (![-X 1, X 0, 0] : Fin 3 → MvPolynomial (Fin 3) ℝ) ![0, -X 2, X 1] ≠ 0 ∧
      PaperLib.Dynamics.IsAnalyticFirstIntegralOn
        (realPolyVecField (polyLieBracket (![-X 1, X 0, 0] : Fin 3 → MvPolynomial (Fin 3) ℝ)
          ![0, -X 2, X 1]))
        Set.univ (evalEuclidean (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2)) := by
  let χ₁ : Fin 3 → MvPolynomial (Fin 3) ℝ := ![-X 1, X 0, 0]
  let χ₂ : Fin 3 → MvPolynomial (Fin 3) ℝ := ![0, -X 2, X 1]
  let R2 : MvPolynomial (Fin 3) ℝ := X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2
  have hnc : ¬ ∃ c : ℝ, ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 3))),
      evalEuclidean R2 x = c := by
    rw [PaperLib.Dynamics.not_exists_forall_mem_eq_iff]
    exact ⟨0, Set.mem_univ _, !₂[(1 : ℝ), 0, 0], Set.mem_univ _, by simp [R2]⟩
  have hne : polyLieBracket χ₁ χ₂ ≠ 0 := by
    intro h0
    have h00 := congr_arg (eval ![0, 0, 1]) (congr_fun h0 0)
    simp [χ₁, χ₂, polyLieBracket_apply] at h00
  have h₁ : PaperLib.Dynamics.IsAnalyticFirstIntegralOn (realPolyVecField χ₁) Set.univ
      (evalEuclidean R2) := by
    rw [isAnalyticFirstIntegralOn_realPolyVecField_iff isOpen_univ]
    refine ⟨analyticOnNhd_evalEuclidean R2, hnc, fun x _ ↦ ?_⟩
    rw [fderiv_evalEuclidean_apply_realPolyVecField]
    have hder : mkDerivation ℝ χ₁ R2 = 0 := by
      have hχ₁2 : χ₁ 2 = 0 := rfl
      simp only [R2, pow_two, map_add, Derivation.leibniz, smul_eq_mul, mkDerivation_X, hχ₁2]
      simp only [χ₁, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hder, evalEuclidean_zero]
  have h₂ : PaperLib.Dynamics.IsAnalyticFirstIntegralOn (realPolyVecField χ₂) Set.univ
      (evalEuclidean R2) := by
    rw [isAnalyticFirstIntegralOn_realPolyVecField_iff isOpen_univ]
    refine ⟨analyticOnNhd_evalEuclidean R2, hnc, fun x _ ↦ ?_⟩
    rw [fderiv_evalEuclidean_apply_realPolyVecField]
    have hder : mkDerivation ℝ χ₂ R2 = 0 := by
      have hχ₂2 : χ₂ 2 = X 1 := rfl
      simp only [R2, pow_two, map_add, Derivation.leibniz, smul_eq_mul, mkDerivation_X, hχ₂2]
      simp only [χ₂, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hder, evalEuclidean_zero]
  exact ⟨hne, isAnalyticFirstIntegralOn_realPolyVecField_polyLieBracket isOpen_univ h₁ h₂⟩

end Benchmarks

end PaperLib.MvPolynomial
